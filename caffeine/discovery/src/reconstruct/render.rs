//! Source spelling for the deductions found by search.
use super::application::Step;
use caffeine_kernel::syntax::Expr;

const PROOF_LINE_WIDTH: usize = 80;

pub(super) fn render_application(name: &str, steps: &[Step<'_>], arguments: &[String]) -> String {
    debug_assert_eq!(steps.len(), arguments.len());
    let mut result = name.to_owned();
    let mut start = 0;
    while start < steps.len() {
        let end = if matches!(steps[start], Step::Specialize(_)) {
            start
                + steps[start..]
                    .iter()
                    .take_while(|step| matches!(step, Step::Specialize(_)))
                    .count()
        } else {
            start + 1
        };
        append_group(&mut result, &arguments[start..end]);
        start = end;
    }
    result
}

pub(super) fn append_group(output: &mut String, arguments: &[String]) {
    let compact = arguments.join(", ");
    let column = output.rsplit('\n').next().unwrap_or_default().len();
    if !compact.contains('\n') && column + compact.len() + 2 <= PROOF_LINE_WIDTH {
        output.push('(');
        output.push_str(&compact);
        output.push(')');
        return;
    }

    output.push_str("(\n");
    for (index, arg) in arguments.iter().enumerate() {
        let mut lines = arg.lines().peekable();
        while let Some(line) = lines.next() {
            output.push_str("    ");
            output.push_str(line);
            if lines.peek().is_none() && index + 1 < arguments.len() {
                output.push(',');
            }
            output.push('\n');
        }
    }
    output.push(')');
}

pub(super) fn render_term(term: &Expr) -> Option<String> {
    match term {
        Expr::Name(name) => Some(name.clone()),
        Expr::App(name, args) if args.is_empty() => Some(name.clone()),
        Expr::App(name, args) => {
            let rendered = args.iter().map(render_term).collect::<Option<Vec<_>>>()?;
            Some(format!("{name}({})", rendered.join(", ")))
        }
        _ => None,
    }
}
