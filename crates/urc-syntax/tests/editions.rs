use urc_span::{DiagCtxt, Edition, Span, Symbol, source_map};
use urc_syntax::{
    Parser,
    token::{Token, TokenKind},
};

#[test]
fn forwarded_lookahead_uses_its_own_source_edition() {
    let modern = source_map().add_file("modern.rs".into(), None, "marker await r#async".into());
    modern.edition.set(Edition::E2021).unwrap();
    let legacy = source_map().add_file("legacy.rs".into(), None, "async".into());
    legacy.edition.set(Edition::E2015).unwrap();
    let mut raw = Token::ident(
        Symbol::intern("async"),
        Span::new(modern.start + 13, modern.end()),
    );
    raw.kind = TokenKind::RawIdent;
    let tokens = [
        Token::ident(
            Symbol::intern("marker"),
            Span::new(modern.start, modern.start + 6),
        ),
        Token::ident(
            Symbol::intern("async"),
            Span::new(legacy.start, legacy.end()),
        ),
        Token::ident(
            Symbol::intern("await"),
            Span::new(modern.start + 7, modern.start + 12),
        ),
        raw,
    ];
    let diagnostics = DiagCtxt::buffered();
    let mut parser = Parser::new(&tokens, Edition::E2021, &diagnostics);
    assert!(parser.check_ident());
    assert!(
        parser.ident_ahead(1),
        "a forwarded 2015 keyword remains an identifier"
    );
    assert!(!parser.ident_ahead(2), "a 2021 keyword remains reserved");
    assert!(
        parser.ident_ahead(3),
        "raw identifiers are edition-independent"
    );
    parser.bump();
    assert!(parser.check_ident());
    parser.bump();
    assert!(!parser.check_ident());
    parser.bump();
    assert!(parser.check_ident());
}

#[test]
fn forced_core_keywords_parse_as_builtin_expressions_and_types() {
    let diagnostics = DiagCtxt::buffered();
    let tokens = urc_syntax::tokenize("k#offset_of(Pair, high)", 1, &diagnostics);
    let mut parser = Parser::new(&tokens, Edition::E2024, &diagnostics);
    assert!(matches!(parser.parse_expr(), Ok(expression)
        if matches!(expression.kind, urc_syntax::ast::ExprKind::OffsetOf(..))));

    let tokens = urc_syntax::tokenize("k#pattern_type(*const u8 is !null)", 1, &diagnostics);
    let mut parser = Parser::new(&tokens, Edition::E2024, &diagnostics);
    assert!(
        matches!(parser.parse_ty(), Ok(ty) if matches!(ty.kind, urc_syntax::ast::TyKind::Pat(..)))
    );
    assert!(!diagnostics.has_errors());
}
