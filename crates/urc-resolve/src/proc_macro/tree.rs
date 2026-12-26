//! Tokens the way procedural macros see them: groups, one-character punctuation, identifiers
//! and literals.

use std::rc::Rc;
use urc_span::{DiagCtxt, Span, Symbol, SyntaxContext, kw};
use urc_syntax::token::{AttrStyle, Delim, LitKind, Token, TokenKind, token_text};

pub(super) type Stream = Rc<Vec<Tree>>;

/// `tight` says that the next token stood right after this one in source. It only matters for
/// text: macros don't see it, and trees they made don't have it.
#[derive(Clone)]
pub(super) enum Tree {
    Group {
        delim: Delim,
        stream: Stream,
        open: Span,
        close: Span,
        /// Of invisible delimiters, the kind of fragment (see [`Token::open_fragment`]).
        fragment: Symbol,
        /// Whether something stands right after the opening and the closing delimiter.
        tight: (bool, bool),
    },
    Punct {
        ch: char,
        joint: bool,
        tight: bool,
        span: Span,
    },
    Ident {
        name: Symbol,
        raw: bool,
        tight: bool,
        span: Span,
    },
    Literal(Literal),
    /// Macros get the attribute it stands for.
    Doc(Token),
}

#[derive(Clone, Copy)]
pub(super) struct Literal {
    pub kind: LitKind,
    pub text: Symbol,
    /// Empty if there is none.
    pub suffix: Symbol,
    pub tight: bool,
    pub span: Span,
}

pub(super) fn from_tokens(tokens: &[Token]) -> Vec<Tree> {
    trees(tokens, &mut 0, None)
}

fn is_punctuation(token: &Token) -> bool {
    !token.is_ident()
        && !matches!(
            token.kind,
            TokenKind::Open(_)
                | TokenKind::Close(_)
                | TokenKind::Lifetime
                | TokenKind::RawLifetime
                | TokenKind::Literal(_)
                | TokenKind::DocComment(..)
                | TokenKind::Eof
        )
}

/// The attribute that a doc comment stands for.
pub(super) fn doc_attribute(token: &Token) -> Vec<Tree> {
    let inner = match token.kind {
        TokenKind::DocComment(AttrStyle::Inner, _) => "!",
        _ => "",
    };
    let source = format!("#{inner}[doc = {:?}]", token.sym.as_str());
    let mut tokens = urc_syntax::tokenize(&source, 0, &DiagCtxt::buffered());
    for part in &mut tokens {
        part.span = token.span;
        part.joint = false;
    }
    from_tokens(&tokens)
}

/// Replaces the doc comments among trees, but not in groups.
pub(super) fn expand_docs(trees: &mut Vec<Tree>) {
    if trees.iter().any(|tree| matches!(tree, Tree::Doc(_))) {
        *trees = std::mem::take(trees)
            .into_iter()
            .flat_map(|tree| match tree {
                Tree::Doc(token) => doc_attribute(&token),
                tree => vec![tree],
            })
            .collect();
    }
}

/// The tokens of trees, for printing them: their text could be read as other tokens.
pub(super) fn to_tokens(trees: &[Tree], out: &mut Vec<Token>) {
    let mut trees = trees.iter().peekable();
    while let Some(tree) = trees.next() {
        let first = out.len();
        let joint = match tree {
            Tree::Group {
                delim,
                stream,
                open,
                close,
                fragment,
                tight,
            } => {
                let mark = |kind, span| Token {
                    sym: *fragment,
                    ..Token::new(kind, span)
                };
                let mut token = mark(TokenKind::Open(*delim), *open);
                token.joint = tight.0;
                out.push(token);
                to_tokens(stream, out);
                out.push(mark(TokenKind::Close(*delim), *close));
                tight.1
            }
            Tree::Punct { ch: '\'', span, .. } => {
                if let Some(Tree::Ident {
                    name, raw, tight, ..
                }) = trees.next_if(|tree| matches!(tree, Tree::Ident { .. }))
                {
                    let mut token = Token::ident(Symbol::intern(&format!("'{name}")), *span);
                    token.kind = match raw {
                        true => TokenKind::RawLifetime,
                        false => TokenKind::Lifetime,
                    };
                    out.push(token);
                    *tight
                } else {
                    out.push(Token::new(TokenKind::SingleQuote, *span));
                    false
                }
            }
            Tree::Punct {
                ch,
                joint,
                tight,
                span,
            } => {
                let mut text = ch.to_string();
                let (mut joint, mut tight) = (*joint, *tight);
                while joint
                    && let Some(Tree::Punct {
                        ch,
                        joint: j,
                        tight: t,
                        ..
                    }) = trees.next_if(|tree| match tree {
                        Tree::Punct { ch, .. } => {
                            *ch != '\'' && !(text.ends_with('/') && matches!(ch, '/' | '*'))
                        }
                        _ => false,
                    })
                {
                    text.push(*ch);
                    (joint, tight) = (*j, *t);
                }
                let mut tokens = urc_syntax::tokenize(&text, 0, &DiagCtxt::buffered());
                tokens.pop();
                tokens.iter_mut().for_each(|token| token.span = *span);
                out.append(&mut tokens);
                joint || tight
            }
            Tree::Ident {
                name,
                raw,
                tight,
                span,
            } => {
                let mut token = Token::ident(*name, *span);
                if *raw {
                    token.kind = TokenKind::RawIdent;
                }
                out.push(token);
                *tight
            }
            Tree::Literal(literal) => {
                let mut token = Token::new(TokenKind::Literal(literal.kind), literal.span);
                (token.sym, token.suffix) = (literal.text, literal.suffix);
                out.push(token);
                literal.tight
            }
            Tree::Doc(token) => {
                out.push(*token);
                token.joint
            }
        };
        if out.len() > first
            && let Some(last) = out.last_mut()
        {
            last.joint = joint;
        }
    }
}

/// The trees up to the end or, in a group, its closing delimiter, whose span goes to `close`.
fn trees(
    tokens: &[Token],
    position: &mut usize,
    mut close: Option<(&mut Span, &mut bool)>,
) -> Vec<Tree> {
    let mut children = Vec::new();
    while let Some(token) = tokens.get(*position) {
        *position += 1;
        let span = token.span;
        match token.kind {
            TokenKind::Eof => break,
            TokenKind::Close(_) if close.is_some() => {
                let (close, tight) = close.take().unwrap();
                (*close, *tight) = (span, token.joint);
                break;
            }
            TokenKind::Open(delim) => {
                let (mut close, mut tight) = (span, false);
                let end = Some((&mut close, &mut tight));
                let stream = Rc::new(trees(tokens, position, end));
                children.push(Tree::Group {
                    delim,
                    stream,
                    open: span,
                    close,
                    fragment: token.sym,
                    tight: (token.joint, tight),
                });
            }
            TokenKind::Ident | TokenKind::RawIdent => children.push(Tree::Ident {
                name: token.sym,
                raw: token.kind == TokenKind::RawIdent,
                tight: token.joint,
                span,
            }),
            TokenKind::Lifetime | TokenKind::RawLifetime => {
                children.push(Tree::Punct {
                    ch: '\'',
                    joint: true,
                    tight: true,
                    span,
                });
                children.push(Tree::Ident {
                    name: Symbol::intern(token.sym.as_str().trim_start_matches('\'')),
                    raw: token.kind == TokenKind::RawLifetime,
                    tight: token.joint,
                    span,
                });
            }
            TokenKind::Literal(LitKind::Bool) => children.push(Tree::Ident {
                name: token.sym,
                raw: false,
                tight: token.joint,
                span,
            }),
            TokenKind::Literal(kind) => children.push(Tree::Literal(Literal {
                kind,
                text: match kind {
                    LitKind::Err => Symbol::intern(&token_text(token)),
                    _ => token.sym,
                },
                suffix: token.suffix,
                tight: token.joint,
                span,
            })),
            TokenKind::DocComment(..) => children.push(Tree::Doc(*token)),
            _ => {
                let text = token_text(token);
                let mut chars = text.chars().peekable();
                let before_more = token.joint && tokens.get(*position).is_some_and(is_punctuation);
                while let Some(ch) = chars.next() {
                    let inside = chars.peek().is_some();
                    children.push(Tree::Punct {
                        ch,
                        joint: inside || before_more,
                        tight: inside || token.joint,
                        span,
                    });
                }
            }
        }
    }
    children
}

/// Trees as source text, which the lexer turns into tokens again.
#[derive(Default)]
pub(super) struct Source {
    pub text: String,
    /// The invisible delimiters, which have no text.
    pub groups: Vec<(usize, Token)>,
    /// Where each identifier and literal starts, its context, whether it is `$crate`.
    pub names: Vec<(usize, SyntaxContext, bool)>,
}

/// Whether what follows a name or literal can't become part of it.
fn stays_apart(next: Option<&Tree>, except: &str) -> bool {
    match next {
        Some(Tree::Punct { ch, .. }) => !except.contains(*ch),
        Some(Tree::Group { delim, .. }) => *delim != Delim::Invisible,
        _ => false,
    }
}

impl Source {
    pub fn new(trees: &[Tree]) -> Result<Source, String> {
        let mut source = Source::default();
        source.push(trees, 0)?;
        Ok(source)
    }

    fn push(&mut self, trees: &[Tree], depth: usize) -> Result<(), String> {
        if depth > 256 {
            return Err("procedural macro output nesting exceeds 256 groups".into());
        }
        for (index, tree) in trees.iter().enumerate() {
            let next = trees.get(index + 1);
            match tree {
                Tree::Group {
                    delim,
                    stream,
                    fragment,
                    ..
                } => {
                    let (open, close) = match delim {
                        Delim::Invisible => ("", " "),
                        Delim::Paren => ("(", ") "),
                        Delim::Brace => ("{\n", "}\n"),
                        Delim::Bracket => ("[", "] "),
                    };
                    let invisible = *delim == Delim::Invisible;
                    let mark = |kind| Token {
                        sym: *fragment,
                        ..Token::new(kind, Span::DUMMY)
                    };
                    if invisible {
                        let start = (self.text.len(), mark(TokenKind::Open(*delim)));
                        self.groups.push(start);
                    }
                    self.text.push_str(open);
                    self.push(stream, depth + 1)?;
                    if invisible {
                        let end = (self.text.len(), mark(TokenKind::Close(*delim)));
                        self.groups.push(end);
                    }
                    self.text.push_str(close);
                }
                Tree::Punct {
                    ch, joint, tight, ..
                } => {
                    self.text.push(*ch);
                    let beside = *tight
                        && match next {
                            Some(Tree::Ident { .. }) => true,
                            Some(Tree::Group { delim, .. }) => *delim != Delim::Invisible,
                            _ => false,
                        };
                    if !joint && !beside {
                        self.text.push(if *ch == ';' { '\n' } else { ' ' });
                    }
                }
                Tree::Ident {
                    name,
                    raw,
                    tight,
                    span,
                } => {
                    let dollar_crate = *name == kw::DollarCrate;
                    self.names.push((self.text.len(), span.ctxt, dollar_crate));
                    if *raw {
                        self.text.push_str("r#");
                    }
                    self.text.push_str(name.as_str());
                    if !(*tight && stays_apart(next, "'#\"")) {
                        self.text.push(' ');
                    }
                }
                Tree::Literal(literal) => {
                    // Names inside a format string resolve where the string is from.
                    let origin = (self.text.len(), literal.span.ctxt, false);
                    self.names.push(origin);
                    self.text.push_str(&literal.to_string());
                    if !(literal.tight && stays_apart(next, ".'#")) {
                        self.text.push(' ');
                    }
                }
                Tree::Doc(token) => self.push(&doc_attribute(token), depth)?,
            }
        }
        Ok(())
    }
}

impl std::fmt::Display for Literal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (text, suffix) = (self.text.as_str(), self.suffix.as_str());
        let hashes = |count: u8| "#".repeat(count as usize);
        match self.kind {
            LitKind::Byte => write!(f, "b'{text}'")?,
            LitKind::Char => write!(f, "'{text}'")?,
            LitKind::Str => write!(f, "\"{text}\"")?,
            LitKind::StrRaw(n) => write!(f, "r{0}\"{text}\"{0}", hashes(n))?,
            LitKind::ByteStr => write!(f, "b\"{text}\"")?,
            LitKind::ByteStrRaw(n) => write!(f, "br{0}\"{text}\"{0}", hashes(n))?,
            LitKind::CStr => write!(f, "c\"{text}\"")?,
            LitKind::CStrRaw(n) => write!(f, "cr{0}\"{text}\"{0}", hashes(n))?,
            LitKind::Bool | LitKind::Integer | LitKind::Float | LitKind::Err => {
                f.write_str(text)?
            }
        }
        f.write_str(suffix)
    }
}
