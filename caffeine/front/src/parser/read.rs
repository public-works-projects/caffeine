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
    let ordering = !lossless_snapshot && tokens.iter().any(|token| {
        matches!(token.kind, super::Kind::Word(name) if caffeine_kernel::syntax::ordering::reserved(name))
    });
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
    let bundle = if ordering {
        caffeine_kernel::syntax::ordering::laws::declarations()
    } else {
        Vec::new()
    };
    crate::elaborate::prepare(&mut parser.document, statements_only, &bundle)?;
    if ordering {
        parser.document.add_ordering(bundle);
    }
    parser.document.source_index.finish(source);
    Ok(parser.document)
}

impl Document {
    pub(crate) fn has_ordering(&self) -> bool {
        caffeine_kernel::syntax::ordering::split(&self.decls).is_some()
    }

    pub(crate) fn authored(&self) -> &[caffeine_kernel::syntax::Decl] {
        caffeine_kernel::syntax::ordering::split(&self.decls).map_or(&self.decls, |(_, rest)| rest)
    }

    fn add_ordering(&mut self, mut builtins: Vec<caffeine_kernel::syntax::Decl>) {
        // Only merge identical synthetic ranks. Do not remove user declarations.
        let previous = self.decls.len();
        self.decls.retain(|decl| !builtins[..2].contains(decl));
        self.synthetic_decls += builtins.len();
        self.synthetic_decls -= previous - self.decls.len();
        builtins.append(&mut self.decls);
        self.decls = builtins;
    }
}
