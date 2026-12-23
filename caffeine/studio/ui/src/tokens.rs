//! Semantic tokens for the source editor. The worker classifies; this file
//! only maps its kind names onto names the highlight theme styles.

use std::{ops::Range, rc::Rc};

use anyhow::{Result, anyhow};
use gpui_kit::{
    App, Context, Entity, HighlightStyle, SharedString, Task, Window,
    component::input::{
        DocumentRangeSemanticTokensProvider, EditorState, FoldRange, HighlightStyleResolver,
        InputEdit, InputHighlighter, InputHighlighterFactory, Rope,
    },
};
use lsp_types::{SemanticToken, SemanticTokenType, SemanticTokens, SemanticTokensLegend};
use serde::Deserialize;

use crate::{
    document::Document,
    module::{Ask, Module},
};

/// The worker's kinds and the highlight-theme name each is painted with.
const LEGEND: &[(&str, &str)] = &[
    ("keyword", "keyword"),
    ("boolean", "boolean"),
    ("number", "number"),
    ("string", "string"),
    ("comment", "comment"),
    ("sort", "type"),
    ("function", "function"),
    ("constructor", "constructor"),
    ("spec", "title"),
    ("parameter", "variable.special"),
    ("label", "property"),
    // No theme name means "error"; the theme paints this one in its danger colour.
    ("invalid", "punctuation.special"),
];

/// Zero-based; `start` and `length` count Unicode scalar values, which is the
/// unit the editor reads `lsp_types::Position::character` in.
#[derive(Deserialize)]
struct Token {
    line: u32,
    start: u32,
    length: u32,
    kind: String,
}

#[derive(Deserialize)]
struct Reply {
    tokens: Vec<Token>,
}

struct WorkerTokens {
    checker: Rc<Module>,
    /// Says which checker is to read the text, and so whose words count.
    /// A text that is no document is the language's own.
    document: Option<Entity<Document>>,
}

impl DocumentRangeSemanticTokensProvider for WorkerTokens {
    fn legend(&self) -> SemanticTokensLegend {
        SemanticTokensLegend {
            token_types: LEGEND
                .iter()
                .map(|&(_, name)| SemanticTokenType::new(name))
                .collect(),
            token_modifiers: Vec::new(),
        }
    }

    /// The editor asks for the whole document after each change and drops the
    /// task of an older request, so a stale reply is never painted.
    fn semantic_tokens(
        &self,
        text: &Rope,
        _: Range<usize>,
        _: &mut Window,
        cx: &mut App,
    ) -> Task<Result<SemanticTokens>> {
        let steps = (self.document.as_ref()).is_some_and(|document| document.read(cx).steps());
        let ask = match steps {
            true => Ask::StepsTokens,
            false => Ask::Tokens,
        };
        let reply = self.checker.request(ask, &text.to_string());
        cx.spawn(async move |_| {
            let json = reply.await?.map_err(|message| anyhow!(message))?;
            let reply: Reply = serde_json::from_str(&json)?;
            Ok(SemanticTokens {
                result_id: None,
                data: encode(&reply.tokens),
            })
        })
    }
}

/// LSP delta encoding; the worker sends tokens in source order.
fn encode(tokens: &[Token]) -> Vec<SemanticToken> {
    let (mut line, mut start) = (0, 0);
    let mut data = Vec::with_capacity(tokens.len());
    for token in tokens {
        let Some(token_type) = LEGEND.iter().position(|&(kind, _)| kind == token.kind) else {
            continue;
        };
        let delta_line = token.line - line;
        let delta_start = if delta_line == 0 {
            token.start - start
        } else {
            token.start
        };
        data.push(SemanticToken {
            delta_line,
            delta_start,
            length: token.length,
            token_type: token_type as u32,
            token_modifiers_bitset: 0,
        });
        (line, start) = (token.line, token.start);
    }
    data
}

/// The editor composes semantic tokens only over a syntax highlighter's runs,
/// and none is built for the web. This one styles nothing.
struct Unstyled;

impl InputHighlighter for Unstyled {
    fn language(&self) -> SharedString {
        "caffeine".into()
    }

    fn update(
        &mut self,
        _: Option<InputEdit>,
        _: &Rope,
        _: bool,
        _: &mut Window,
        _: &mut Context<EditorState>,
    ) {
    }

    fn styles(
        &self,
        range: &Range<usize>,
        _: &dyn HighlightStyleResolver,
    ) -> Vec<(Range<usize>, HighlightStyle)> {
        vec![(range.clone(), HighlightStyle::default())]
    }

    fn fold_ranges(&self, _: &Rope) -> Vec<FoldRange> {
        Vec::new()
    }
}

/// Paint `editor` with the worker's tokens.
pub fn install(
    editor: &mut EditorState,
    checker: Rc<Module>,
    document: Option<Entity<Document>>,
    cx: &mut Context<EditorState>,
) {
    let unstyled: InputHighlighterFactory = Rc::new(|_| Some(Box::new(Unstyled)));
    editor.set_highlighter_factory(unstyled, cx);
    editor.lsp_mut().semantic_tokens_provider = Some(Rc::new(WorkerTokens { checker, document }));
}
