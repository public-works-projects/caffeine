//! R-ARITH-06. Check the borrowed trees together before lowering allocates
//! argument vectors. Typed accounting still debits the actual Core nodes.
use super::{Expr, Pos, UseError};
use crate::core::{EXPRESSION_DEPTH, EXPRESSION_NODES};

pub(super) fn preflight(
    expressions: [&Expr; 3],
    mut remaining: usize,
    pos: Pos,
) -> Result<(), UseError> {
    // Bound copied symbol bytes separately, using the normalizer's 32-byte units.
    let mut bytes = 32 * EXPRESSION_NODES;
    for expr in expressions {
        visit(expr, &mut remaining, &mut bytes, 0, pos)?;
    }
    Ok(())
}

fn visit(
    expr: &Expr,
    nodes: &mut usize,
    bytes: &mut usize,
    depth: usize,
    pos: Pos,
) -> Result<(), UseError> {
    if depth >= EXPRESSION_DEPTH {
        return Err(UseError::Limit);
    }
    *nodes = nodes.checked_sub(1).ok_or(UseError::Limit)?;
    if let Expr::Name(name) | Expr::App(name, _) = expr {
        *bytes = bytes.checked_sub(name.len()).ok_or(UseError::Limit)?;
    }
    match expr {
        Expr::App(_, args) => {
            if args.len() > *nodes {
                return Err(UseError::Limit);
            }
            for arg in args {
                visit(arg, nodes, bytes, depth + 1, pos)?;
            }
        }
        Expr::Eq(a, b) | Expr::Imp(a, b) | Expr::Or(a, b) => {
            visit(a, nodes, bytes, depth + 1, pos)?;
            visit(b, nodes, bytes, depth + 1, pos)?;
        }
        Expr::Forall(..) => return Err(pos.error("Euclidean working must be ground").into()),
        Expr::False | Expr::Name(_) => {}
    }
    Ok(())
}
