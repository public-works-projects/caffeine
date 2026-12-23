//! Keep proof replay and optional statement advice on the same grammar.
use super::{Document, Error, Parser, Sites, lexer::lex, scalar, snapshots, specs};

pub fn parse(source: &str) -> Result<Document, Error> {
    read(source, Mode::Proofs)
}

pub(crate) fn statements(source: &str, sites: &mut Sites) -> Result<Document, Error> {
    read(source, Mode::Statements(sites))
}

enum Mode<'a> {
    Proofs,
    Statements(&'a mut Sites),
}

fn read<'a>(source: &'a str, mode: Mode<'a>) -> Result<Document, Error> {
    let (sites, statements_only) = match mode {
        Mode::Proofs => (None, false),
        Mode::Statements(sites) => (Some(sites), true),
    };
    let tokens = lex(source)?;
    let lossless_snapshot =
        snapshots::candidate(&tokens) && caffeine_discovery::snapshot::reopen(source).is_ok();
    let mut parser = Parser {
        sites,
        source,
        tokens,
        index: 0,
        depth: 0,
        parens: 0,
        snapshot_preamble: lossless_snapshot,
        document: Document::default(),
        scalars: scalar::Scalars::default(),
    };
    specs::read_file(&mut parser)?;
    if lossless_snapshot {
        snapshots::attach(&mut parser.document, source);
        if parser.document.snapshot.is_none() {
            return Err(parser
                .pos()
                .error("snapshot requires an anonymous spec without proof lines"));
        }
    }
    parser.document.synthetic_decls = parser.scalars.declare(&mut parser.document.decls);
    crate::elaborate::prepare(&mut parser.document, statements_only)?;
    parser.document.source_index.finish(source);
    Ok(parser.document)
}
