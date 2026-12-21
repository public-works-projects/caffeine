use caffeine_kernel::syntax::{Case, DeclKind, Error, Expr, Param, Proof, ProofKind, Use};

use super::{
    Kind, Parser, Slot, Token,
    edits::{indent_before, line_start},
};

impl Parser<'_> {
    pub(super) fn theorem_proof(
        &mut self,
        theorem: &str,
        params: &[Param],
        requires: &[(String, Expr)],
        show: Token<'_>,
    ) -> Result<Proof, Error> {
        if !self.at(Kind::Word("induction")) {
            let (indent, own_line) = indent_before(self.source, show.start);
            let default_indent = if own_line {
                indent.to_owned()
            } else {
                format!("{indent}    ")
            };
            return self.close_proof(theorem, None, default_indent);
        }

        let start = self.bump();
        self.require_continuation(start.indent)?;
        let var = self.name("an induction parameter")?;
        let generalizing = requires
            .iter()
            .filter(|(_, formula)| mentions(formula, &var))
            .map(|(name, _)| name.clone())
            .collect();
        self.require_continuation(start.indent)?;
        self.expect(Kind::Symbol("{"), "`{` before induction arms")?;
        let sort = params
            .iter()
            .find(|param| param.name == var)
            .map(|param| param.sort.as_str());
        let mut cases = vec![self.arm(theorem, sort)?];
        while !self.eat(Kind::Symbol("}")) {
            cases.push(self.arm(theorem, sort)?);
        }
        Ok(Proof {
            pos: start.pos,
            kind: ProofKind::Induction {
                var,
                generalizing,
                cases,
            },
        })
    }

    fn arm(&mut self, theorem: &str, sort: Option<&str>) -> Result<Case, Error> {
        let start = self.current();
        let constructor = self.name("a constructor name in an induction arm")?;
        let fields = if self.continuing(start.indent) && self.at(Kind::Symbol("(")) {
            self.arguments(|p| p.name("an induction field name"))?
        } else {
            Vec::new()
        };
        let hypotheses = if self.continuing(start.indent) && self.eat(Kind::Word("with")) {
            self.comma_list(start.indent, |p| {
                p.require_continuation(start.indent)?;
                p.name("an induction hypothesis name")
            })?
        } else {
            self.default_hypotheses(sort, &constructor)
        };
        self.require_continuation(start.indent)?;
        self.expect(Kind::Symbol("{"), "`{` before induction arm proof")?;
        let (indent, _) = indent_before(self.source, start.start);
        let proof =
            self.close_proof(theorem, Some(constructor.clone()), format!("{indent}    "))?;
        self.expect(Kind::Symbol("}"), "`}` after induction arm proof")?;
        Ok(Case {
            pos: start.pos,
            constructor,
            fields,
            hypotheses,
            proof,
        })
    }

    fn default_hypotheses(&self, sort: Option<&str>, constructor: &str) -> Vec<String> {
        let Some(sort) = sort else { return Vec::new() };
        let fields = self
            .document
            .decls
            .iter()
            .find_map(|decl| match &decl.kind {
                DeclKind::Data(constructors) if decl.name == sort => constructors
                    .iter()
                    .find(|item| item.name == constructor)
                    .map(|item| &item.fields),
                _ => None,
            });
        let count = fields.map_or(0, |fields| {
            fields.iter().filter(|field| *field == sort).count()
        });
        (0..count).map(|index| format!("$ih.{index}")).collect()
    }

    fn close_proof(
        &mut self,
        theorem: &str,
        case: Option<String>,
        fallback_indent: String,
    ) -> Result<Proof, Error> {
        let start = self.current();
        let mut uses = Vec::new();
        while self.at(Kind::Word("use")) {
            let indent = self.current().indent;
            uses.push(self.use_line()?);
            self.statement_break(indent)?;
        }
        let stop = self.current();
        let complete = self.eat(Kind::Word("close"));
        if !self.at(Kind::Symbol("}")) {
            return Err(self.expected(if complete {
                "`}` after `close`"
            } else {
                "`use`, `close`, or `}`"
            }));
        }
        let (stop_indent, own_line) = indent_before(self.source, stop.start);
        let (first_indent, first_own_line) = indent_before(self.source, start.start);
        let indent = if complete && own_line {
            stop_indent.to_owned()
        } else if !uses.is_empty() && first_own_line {
            first_indent.to_owned()
        } else {
            fallback_indent
        };
        let insert = if own_line {
            line_start(self.source, stop.start)
        } else {
            stop.start
        };
        self.document.slots.push(Slot {
            theorem: theorem.into(),
            case,
            insert,
            indent,
            complete,
            body_start: start.start,
            body_end: if complete { stop.end } else { stop.start },
        });
        Ok(Proof {
            pos: start.pos,
            kind: ProofKind::Close { uses, complete },
        })
    }

    fn use_line(&mut self) -> Result<Use, Error> {
        let start = self.bump();
        self.require_continuation(start.indent)?;
        let name = self.name("an instance source")?;
        let args = if self.continuing(start.indent) && self.at(Kind::Symbol("(")) {
            self.arguments(|p| p.expr(start.indent))?
        } else {
            Vec::new()
        };
        let witnesses = if self.continuing(start.indent) && self.eat(Kind::Word("with")) {
            self.comma_list(start.indent, |p| {
                p.require_continuation(start.indent)?;
                p.name("a witness name")
            })?
        } else {
            Vec::new()
        };
        Ok(Use {
            pos: start.pos,
            name,
            args,
            witnesses,
        })
    }
}

fn mentions(expr: &Expr, name: &str) -> bool {
    match expr {
        Expr::Name(symbol) => symbol == name,
        Expr::App(_, args) => args.iter().any(|arg| mentions(arg, name)),
        Expr::Eq(a, b) | Expr::Or(a, b) | Expr::Imp(a, b) => mentions(a, name) || mentions(b, name),
        Expr::Forall(param, body) => param.name != name && mentions(body, name),
        Expr::False => false,
    }
}
