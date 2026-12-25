//! The text of tokens, as `stringify!` and `TokenStream::to_string` give it: what stood next
//! to each other in source stays so, and lines are broken where rustc breaks them
//! (`rustc_ast_pretty`).
use urc_span::kw;
use urc_syntax::token::{CommentKind, Delim, Token, TokenKind, token_text};

/// Width of a line, and what even one that is indented far gets.
const MARGIN: isize = 78;
const MIN_SPACE: isize = 60;
const INDENT: isize = 4;
/// More than fits on any line.
const NEVER_FITS: isize = 0xffff;

enum Part {
    Text(String),
    /// Spaces, or a new line that is indented by `offset` more than its box.
    Break {
        blank: isize,
        offset: isize,
    },
    /// All breaks of a consistent box become new lines, if it doesn't fit on one.
    Begin {
        indent: isize,
        consistent: bool,
    },
    End,
}

pub fn tokens_to_string(tokens: &[Token]) -> String {
    let mut printer = Printer { parts: Vec::new() };
    printer.trees(tokens, &mut 0);
    layout(&printer.parts)
}

struct Printer {
    parts: Vec<Part>,
}

impl Printer {
    fn text(&mut self, token: &Token) {
        self.parts.push(Part::Text(token_text(token)));
    }

    fn space(&mut self) {
        self.parts.push(Part::Break {
            blank: 1,
            offset: 0,
        });
    }

    fn begin(&mut self, indent: isize, consistent: bool) {
        self.parts.push(Part::Begin { indent, consistent });
    }

    /// Up to the end or the delimiter that closes the group.
    fn trees(&mut self, tokens: &[Token], position: &mut usize) {
        while let Some(token) = tokens.get(*position) {
            if matches!(token.kind, TokenKind::Close(_) | TokenKind::Eof) {
                return;
            }
            *position += 1;
            let joint = match token.kind {
                TokenKind::Open(delim) => {
                    self.group(token, delim, tokens, position);
                    // Of the closing delimiter.
                    tokens.get(*position - 1).is_some_and(|token| token.joint)
                }
                TokenKind::DocComment(..) => {
                    self.text(token);
                    self.parts.push(Part::Break {
                        blank: NEVER_FITS,
                        offset: 0,
                    });
                    token.joint
                }
                _ => {
                    self.text(token);
                    token.joint
                }
            };
            let Some(next) = tokens.get(*position) else {
                return;
            };
            if matches!(next.kind, TokenKind::Close(_) | TokenKind::Eof) {
                return;
            }
            let space = if joint {
                // Substituted for macro variables that were written side by side.
                token.is_ident() && next.is_ident()
            } else {
                space_between(token, next)
            };
            if space {
                self.space();
            }
        }
    }

    fn group(&mut self, open: &Token, delim: Delim, tokens: &[Token], position: &mut usize) {
        let empty = matches!(
            tokens.get(*position).map(|token| token.kind),
            Some(TokenKind::Close(_) | TokenKind::Eof) | None
        );
        let brace = delim == Delim::Brace;
        let spaces = brace && !open.joint && !empty;
        if brace {
            self.begin(INDENT, true);
        }
        if delim != Delim::Invisible {
            self.text(open);
        }
        if spaces {
            self.space();
        }
        self.begin(0, false);
        self.trees(tokens, position);
        self.parts.push(Part::End);
        if spaces {
            // After a doc comment, there is a new line already.
            let last = self.parts.iter_mut().rev();
            match last.skip_while(|part| matches!(part, Part::End)).next() {
                Some(Part::Break { blank, offset }) if *blank == NEVER_FITS => *offset -= INDENT,
                _ => self.parts.push(Part::Break {
                    blank: 1,
                    offset: -INDENT,
                }),
            }
        }
        if let Some(close) = tokens.get(*position) {
            *position += 1;
            if delim != Delim::Invisible {
                self.text(close);
            }
        }
        if brace {
            self.parts.push(Part::End);
        }
    }
}

/// Whether tokens that didn't stand next to each other get a space. A group is its opening
/// delimiter, also as the first of the two.
fn space_between(first: &Token, second: &Token) -> bool {
    use TokenKind::*;
    let punctuation = |token: &Token| {
        !token.is_ident()
            && !matches!(
                token.kind,
                Open(_) | Close(_) | Lifetime | RawLifetime | Literal(_) | DocComment(..) | Eof
            )
    };
    let name = first.kind == RawIdent || first.is_ident() && !first.sym.is_reserved(true);
    match (first.kind, second.kind) {
        (DocComment(_, CommentKind::Line), _) => false,
        (Dot, _) if !punctuation(second) => false,
        (Dollar, _) if second.is_ident() => false,
        (_, Comma | Semi | Dot) if !punctuation(first) => false,
        (Ident | RawIdent, Not) if name => false,
        (Ident | RawIdent, Open(Delim::Paren)) => {
            !(name || [kw::Fn, kw::SelfUpper, kw::Pub].contains(&first.sym))
        }
        (Pound, Open(Delim::Bracket)) => false,
        _ => true,
    }
}

/// How much has to fit on the line for each part to stay on it.
fn sizes(parts: &[Part]) -> Vec<isize> {
    let mut sizes = vec![0; parts.len()];
    // Boxes and breaks whose size isn't known yet, and the ends of boxes.
    let mut open: Vec<usize> = Vec::new();
    let mut total = 0;
    let settle = |open: &mut Vec<usize>, sizes: &mut [isize], total: isize| {
        let mut depth = 0;
        while let Some(&index) = open.last() {
            match parts[index] {
                Part::Begin { .. } if depth == 0 => break,
                Part::Begin { .. } => depth -= 1,
                Part::End => depth += 1,
                _ => {}
            }
            open.pop();
            sizes[index] += total;
            if depth == 0 && matches!(parts[index], Part::Break { .. }) {
                break;
            }
        }
    };
    for (index, part) in parts.iter().enumerate() {
        match part {
            Part::Text(text) => total += text.len() as isize,
            Part::Break { blank, .. } => {
                settle(&mut open, &mut sizes, total);
                sizes[index] = -total;
                open.push(index);
                total += blank;
            }
            Part::Begin { .. } => {
                sizes[index] = -total;
                open.push(index);
            }
            Part::End => open.push(index),
        }
    }
    settle(&mut open, &mut sizes, total);
    // A box around everything that is left.
    for index in open {
        sizes[index] += total;
    }
    sizes
}

fn layout(parts: &[Part]) -> String {
    let mut out = String::new();
    // Of the boxes: the indentation outside and whether it is consistent, unless it fits.
    let mut boxes: Vec<Option<(isize, bool)>> = Vec::new();
    let (mut space, mut indentation, mut pending) = (MARGIN, 0, 0);
    for (part, size) in parts.iter().zip(sizes(parts)) {
        match *part {
            Part::Text(ref text) => {
                out.extend(std::iter::repeat_n(' ', pending as usize));
                pending = 0;
                out.push_str(text);
                space -= text.len() as isize;
            }
            Part::Begin { indent, consistent } => {
                if size > space {
                    boxes.push(Some((indentation, consistent)));
                    indentation += indent;
                } else {
                    boxes.push(None);
                }
            }
            Part::End => {
                if let Some(Some((outside, _))) = boxes.pop() {
                    indentation = outside;
                }
            }
            Part::Break { blank, offset } => {
                let fits = match boxes.last() {
                    Some(None) => true,
                    Some(Some((_, true))) => false,
                    Some(Some((_, false))) | None => size <= space,
                };
                if fits {
                    pending += blank;
                    space -= blank;
                } else {
                    out.push('\n');
                    pending = indentation + offset;
                    space = (MARGIN - pending).max(MIN_SPACE);
                }
            }
        }
    }
    out
}
