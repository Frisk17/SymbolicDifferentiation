module
public import Lean.Meta
import Lean.Elab
import Lean
import Std

public
inductive AExpr where
  | lit : Nat → AExpr
  | var : String → AExpr
  | neg : AExpr → AExpr
  | add : AExpr → AExpr → AExpr
  | mul : AExpr → AExpr → AExpr
  | sin : AExpr → AExpr
  | cos : AExpr → AExpr

public
section
declare_syntax_cat expr

syntax ident : expr
syntax num : expr
syntax:50 "-" expr:50 : expr
syntax:40 expr:40 " * " expr:41 : expr
syntax:30 expr:30 " + " expr:31 : expr
syntax "(" expr ")" : expr
syntax "sin(" expr ")" : expr
syntax "cos(" expr ")" : expr

syntax(name := expr) "[[ " expr " ]]" : term

open Lean Lean.Meta Lean.Elab Lean.Elab.Term PrettyPrinter Delaborator SubExpr
in
section
meta partial def elabExprAux : Syntax → TermElabM Expr := fun stx => do
    match stx with
    | `(expr| $x:ident) =>
      mkAppM ``AExpr.var #[mkStrLit x.getId.toString]
    | `(expr| $n:num) =>
      mkAppM ``AExpr.lit #[mkNatLit n.getNat]
    | `(expr| -$e:expr) =>
      let e ← elabExprAux e
      mkAppM ``AExpr.neg #[e]
    | `(expr| $e0:expr + $e1:expr) =>
      let e0 ← elabExprAux e0
      let e1 ← elabExprAux e1
      mkAppM ``AExpr.add #[e0, e1]
    | `(expr| $e0:expr * $e1:expr) =>
      let e0 ← elabExprAux e0
      let e1 ← elabExprAux e1
      mkAppM ``AExpr.mul #[e0, e1]
    | `(expr| ($e:expr)) =>
      elabExprAux e
    | `(expr| sin($e:expr)) =>
      let e ← elabExprAux e
      mkAppM ``AExpr.sin #[e]
    | `(expr| cos($e:expr)) =>
      let e ← elabExprAux e
      mkAppM ``AExpr.cos #[e]
    | _ => throwUnsupportedSyntax

@[term_elab expr]
meta def elabExpr : TermElab := fun stx _ => do
  match stx with
  | `(term| [[ $e:expr ]]) => elabExprAux e
  | _ => throwUnsupportedSyntax

end

end

namespace AExpr

open Std.Format in
instance instRepr : Repr AExpr where
  reprPrec := repr
  where repr expr prec :=
    match expr with
    | .lit n => .text s!"{n}"
    | .var v => .text s!"{v}"
    | .cos e => .text "cos" ++ .paren (repr e prec)
    | .sin e => .text "sin" ++ .paren (repr e prec)
    | .add e0 e1 =>
      let f := repr e0 1 ++ " + " ++ repr e1 1
      if prec > 1 then
        .paren f
      else
        f
    | .mul e0 e1 =>
      let f := repr e0 2 ++ " * " ++ repr e1 2
      if prec > 2 then
        .paren f
      else
        f
    | .neg e => "-" ++ repr e 3

def diff (e : AExpr) (x : String) : AExpr :=
  match e with
  | lit _ => lit 0
  | var y =>
    if x = y then lit 1
    else lit 0
  | neg e => neg (diff e x)
  | add e0 e1 => add (diff e0 x) (diff e1 x)
  | mul e0 e1 => add (mul (diff e0 x) e1) (mul e0 (diff e1 x))
  | sin e => mul (cos e) (diff e x)
  | cos e => mul (neg (sin e)) (diff e x)

#eval diff [[ x*x*x*x ]] "x"
end AExpr

