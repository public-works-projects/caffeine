use super::super::{Quant, declarations::integer, division, mixed, name, real, word};
use super::{Binder, Expr, Head, Id, new_head, tokens::Tokens};

impl Tokens<'_> {
    pub(super) fn expression(&mut self, scope: &[Binder], minimum: u8) -> Result<Expr, String> {
        if self.depth >= 128 {
            return Err("snapshot expression nesting limit exceeded".into());
        }
        self.depth += 1;
        let expression = self.expression_at(scope, minimum);
        self.depth -= 1;
        expression
    }

    fn expression_at(&mut self, scope: &[Binder], minimum: u8) -> Result<Expr, String> {
        let mut left = self.prefix(scope)?;
        while let Some((token, power)) = self.peek().and_then(operator) {
            if power < minimum {
                break;
            }
            self.operators += 1;
            if self.operators > 256 {
                return Err("snapshot operator limit exceeded".into());
            }
            self.next()?;
            left = self.infix(left, token, power, scope)?;
        }
        Ok(left)
    }

    fn infix(
        &mut self,
        left: Expr,
        token: &str,
        power: u8,
        scope: &[Binder],
    ) -> Result<Expr, String> {
        let right_power = if token == "implies" { power } else { power + 1 };
        let right = self.expression(scope, right_power)?;
        if token == "!=" {
            return Ok(Expr::app("not", vec![Expr::app("=", vec![left, right])]));
        }
        let mut values = vec![left, right];
        if matches!(token, "or" | "and" | "+" | "*") {
            while self.eat(token) {
                values.push(self.expression(scope, right_power)?);
            }
        }
        let head = if token == "implies" { "=>" } else { token };
        Ok(Expr::app(head, values))
    }

    fn prefix(&mut self, scope: &[Binder]) -> Result<Expr, String> {
        let token = self.next()?;
        if let Some(head) = division::source_head(token)
            .or_else(|| mixed::by_source(token).map(|rank| rank.internal))
            .or_else(|| (token == real::SURFACE_QUOTIENT).then_some(real::QUOTIENT))
            .or_else(|| word::by_source(token).map(|rank| rank.internal))
        {
            self.need("(")?;
            return Ok(Expr::app(head, self.arguments(scope)?));
        }
        match token {
            "word" => self.word_literal(),
            "(" => {
                let child = self.expression(scope, 0)?;
                self.need(")")?;
                Ok(child)
            }
            "not" => Ok(Expr::app("not", vec![self.expression(scope, 5)?])),
            "if" => {
                let condition = self.expression(scope, 0)?;
                self.need("then")?;
                let yes = self.expression(scope, 0)?;
                self.need("else")?;
                let no = self.expression(scope, 0)?;
                Ok(Expr::app("ite", vec![condition, yes, no]))
            }
            word @ ("forall" | "exists") => self.quantifier(scope, word == "forall"),
            atom if real::spelling(atom) => Ok(Expr::app(
                real::source_literal(atom, &mut self.rational)?,
                vec![],
            )),
            atom if name(atom) || integer(atom) || matches!(atom, "true" | "false") => {
                if let Some(index) = scope.iter().rev().position(|binder| binder.name == atom) {
                    Ok(Expr::Bound(index))
                } else {
                    let args = if self.eat("(") {
                        self.arguments(scope)?
                    } else {
                        Vec::new()
                    };
                    Ok(Expr::app(atom, args))
                }
            }
            invalid => Err(format!(
                "invalid snapshot expression starting with '{invalid}'"
            )),
        }
    }

    fn word_literal(&mut self) -> Result<Expr, String> {
        self.need("(")?;
        let width = word::Width::parse(self.next()?)?;
        self.need(",")?;
        let literal = word::Literal::read(width, self.next()?)?;
        self.need(")")?;
        Ok(Expr::app(literal.head(), vec![]))
    }

    fn arguments(&mut self, scope: &[Binder]) -> Result<Vec<Expr>, String> {
        if self.eat(")") {
            return Ok(Vec::new());
        }
        let arguments = self.comma_expressions(scope)?;
        self.need(")")?;
        Ok(arguments)
    }

    pub(super) fn comma_expressions(&mut self, scope: &[Binder]) -> Result<Vec<Expr>, String> {
        let mut terms = vec![self.expression(scope, 0)?];
        while self.eat(",") {
            terms.push(self.expression(scope, 0)?);
        }
        Ok(terms)
    }

    fn quantifier(&mut self, parents: &[Binder], universal: bool) -> Result<Expr, String> {
        let binders = self.binders()?;
        let mut scope = parents.to_vec();
        scope.extend(binders.iter().cloned());
        let mut head = new_head(universal, binders);
        self.metadata(&scope, &mut head)?;
        self.need(".")?;
        let body = self.expression(&scope, 0)?;
        Ok(Expr::Quant(Box::new(Quant { head, body })))
    }

    pub(super) fn metadata(&mut self, scope: &[Binder], head: &mut Head) -> Result<(), String> {
        let mut explicit_weight = false;
        while self.eat("@") {
            let key = self.next()?;
            self.need("(")?;
            match key {
                "qid" if head.qid.is_none() => head.qid = Some(self.identifier()?),
                "skid" if head.skid.is_none() => head.skid = Some(self.identifier()?),
                "weight" if !explicit_weight => {
                    head.weight = self
                        .next()?
                        .parse()
                        .map_err(|_| "invalid quantifier weight")?;
                    explicit_weight = true;
                }
                "trigger" => {
                    head.patterns.push(self.arguments(scope)?);
                    continue;
                }
                "no_pattern" => head.no_patterns.push(self.expression(scope, 0)?),
                _ => return Err(format!("invalid or duplicate quantifier attribute '{key}'")),
            }
            self.need(")")?;
        }
        Ok(())
    }

    fn identifier(&mut self) -> Result<Id, String> {
        let token = self.next()?;
        if let Some(number) = token.strip_prefix('#') {
            number
                .parse()
                .map(Id::Number)
                .map_err(|_| "invalid numeric quantifier identifier".into())
        } else if name(token) {
            Ok(Id::Name(token.into()))
        } else if token.starts_with('"') {
            serde_json::from_str(token)
                .map(Id::Name)
                .map_err(|_| "invalid snapshot identifier string".into())
        } else {
            Err("invalid quantifier identifier".into())
        }
    }
}

fn operator(token: &str) -> Option<(&str, u8)> {
    let power = match token {
        "implies" => 2,
        "or" => 3,
        "and" => 4,
        "=" | "!=" | "<" | "<=" | ">" | ">=" => 6,
        "+" => 7,
        "*" => 8,
        _ => return None,
    };
    Some((token, power))
}
