-- Paul Zhang

-- Prerequisite definitions
inductive BinaryTree : Type
| leaf : BinaryTree
| node : Int → BinaryTree → BinaryTree → BinaryTree

def height : BinaryTree → Nat
| .leaf => 0
| .node _ bt1 bt2 => 1 + max (height bt1) (height bt2)

inductive perfect : BinaryTree → Nat → Prop
| leaf : perfect .leaf 0
| node : perfect bt1 n → perfect bt2 n → perfect (.node z bt1 bt2) (n+1)

inductive complete : BinaryTree → Nat → Prop
| leaf : complete .leaf 0
| right : perfect bt1 n → complete bt2 n → complete (.node z bt1 bt2) (n+1)
| left : complete bt1 (n+1) → perfect bt2 n → complete (.node z bt1 bt2) (n+2)

inductive Context : Type
| hole : Context
| node_left : Int → Context → BinaryTree → Context
| node_right : Int → BinaryTree → Context → Context

def plug : Context → BinaryTree → BinaryTree
| .hole, bt => bt
| .node_left z ctx bt_right, bt => .node z (plug ctx bt) bt_right
| .node_right z bt_left ctx, bt => .node z bt_left (plug ctx bt)

-- Exercise 7

inductive reduce : BinaryTree → BinaryTree → Prop
| two_children (c : Context) (z1 z2 z3 : Int) :
  reduce
    (plug c (.node z1 (.node z2 .leaf .leaf) (.node z3 .leaf .leaf)))
    (plug c (.node z1 (.node (z2+z3) .leaf .leaf) .leaf))
| one_child (c : Context) (z1 z2 : Int) :
  reduce
    (plug c (.node z1 (.node z2 .leaf .leaf) .leaf))
    (plug c (.node (z1+z2) .leaf .leaf))

theorem complete_preservation (c: complete bt n) :
  bt = .leaf ∨
  (∃ z, bt = .node z .leaf .leaf) ∨
  (∃ bt', reduce bt bt' ∧ complete bt' n) ∨
  (∃ bt', reduce bt bt' ∧ n > 1 ∧ perfect bt' (n-1)) :=
    match bt with
    | .leaf => sorry
    | .node z bt1 bt2 =>
      match c with
      | .right _ _ => sorry
      | .left comp perf =>
        let ih := complete_preservation comp
        match ih with
        | .inl bt1_is_leaf => sorry
        -- Subcase 1
        | .inr (.inl ⟨z1, bt1_is_one_node⟩) => sorry
        -- Subcase 2
        | .inr (.inr (.inl ⟨bt1', reduce', comp'⟩)) => sorry
        -- Subcase 3
        | .inr (.inr (.inr ⟨bt1', reduce', n_gt_1, perf'⟩)) => sorry

-- Sorry, couldn't figure out the subcases in Lean on time! Here's a prose proof
-- of each subcase:
--
-- Subcase 1:
-- Since bt1 = (.node z .leaf .leaf), we have bt = (.node z1 (.node z .leaf
-- .leaf). bt' is thus (.node (z1+z) .leaf .leaf), which is complete by
-- definition. This satisfies the third case of the theorem.

-- Subcase 2:
-- We have bt1' = (.node z1 _ _) which implies bt' = (.node z bt1' bt2). We have
-- (complete bt1' (n+1)) by induction and (perfect bt2 n) by inversion on
-- (complete bt (n+2)). Thus, by the complete.left rule we have (complete bt'
-- (n+2)). This satisfies the third case of the theorem.

-- Subcase 3:
-- We have bt1' = (.node z1 _ _) which implies bt' = (.node z bt1' bt2). We have
-- (perfect bt1' n) by induction and (perfect bt2 n) by inversion on (complete
-- bt (n+2)). Thus by the perfect.node rule we have (perfect bt' (n+2)). Note
-- that n+2 > 1 since n > 0. This satisfies the fourth case of the theorem.

-- Exercise 8

inductive Expr
| z (z : Int)
| nil
| cons (e1 e2 : Expr)
| add (e1 e2 : Expr)
| mul (e1 e2 : Expr)
| car (e : Expr)
| cdr (e : Expr)
| var (name : String )
| let (name : String) (e1 e2 : Expr)
| bool (b : Bool)
| eq (e1 e2 : Expr)
| not (e : Expr)
| if (condition body body_else : Expr)

inductive Value
| z (z : Int)
| nil
| cons (v1 v2 : Value)
| bool (b: Bool)
deriving DecidableEq, Nonempty

inductive EvalCtx
| hole
| cons_l (E : EvalCtx) (e : Expr)
| cons_r (v : Value) (E : EvalCtx)
| add_l (E : EvalCtx) (e : Expr)
| add_r (v : Value) (E : EvalCtx)
| mul_l (E : EvalCtx) (e : Expr)
| mul_r (v : Value) (E : EvalCtx)
| car (E : EvalCtx)
| cdr (E : EvalCtx)
| let (x : Expr) (E: EvalCtx) (e : Expr)
| eq_l (E : EvalCtx) (e : Expr)
| eq_r (v : Value) (E : EvalCtx)
| not (E : EvalCtx)
| if_cond (condition : EvalCtx) (body body_else : Expr)

def value_to_expr : Value → Expr
| .z z => .z z
| .nil => .nil
| .cons v1 v2 => .cons (value_to_expr v1) (value_to_expr v2)
| .bool b => .bool b

-- Only defining for `Bool` related stuff so I don't take forever :)
def plug_eval : EvalCtx → Expr → Expr
| .hole, expr => expr
| .eq_l E e, expr => .eq (plug_eval E expr) e
| .eq_r v E, expr => .eq (value_to_expr v) (plug_eval E expr)
| .not E, expr => .not (plug_eval E expr)
| .if_cond E body body_else, expr => .if (plug_eval E expr) body body_else
| .cons_l _ _, _ => sorry
| .cons_r _ _, _ => sorry
| .add_l _ _, _ => sorry
| .add_r _ _, _ => sorry
| .mul_l _ _, _ => sorry
| .mul_r _ _, _ => sorry
| .car _, _ => sorry
| .cdr _, _ => sorry
| .let _ _ _, _ => sorry

def step (E : EvalCtx) (e : Expr) : EvalCtx × Expr :=
  match e with
  | .eq (.z n1) (.z n2) => (E, .bool (n1 == n2))
  | .eq .nil .nil => (E, .bool true)
  | .eq (.bool b1) (.bool b2) => (E, .bool (b1 == b2))
  | .eq (.cons e1 e2) (.cons e3 e4) => (E, .if (.eq e1 e3) (.eq e2 e4) (.bool false))
  | .eq (.z z) e2 => (.eq_r (.z z) E, e2)
  | .eq .nil e2 => (.eq_r .nil E, e2)
  | .eq (.bool b) e2 => (.eq_r (.bool b) E, e2)
  | .eq e1 e2 => (.eq_l E e2, e1)
  | .not (.bool b) => (E, .bool (!b))
  | .if (.bool true) body _ => (E, body)
  | .if (.bool false) _ body_else => (E, body_else)
  | .z _ => sorry
  | .nil => sorry
  | .cons _ _ => sorry
  | .add _ _ => sorry
  | .mul _ _ => sorry
  | .car _ => sorry
  | .cdr _ => sorry
  | .var _ => sorry
  | .let _ _ _ => sorry
  | .bool _ => sorry
  | .not _ => sorry
  | .if _ _ _ => sorry


-- Exercise 9

def size : Expr → Nat
| .z _ => 0
| .nil => 0
| .cons e1 e2 => size e1 + size e2
| .add e1 e2 => 1 + size e1 + size e2
| .mul e1 e2 => 1 + size e1 + size e2
| .car e => 1 + size e
| .cdr e => 1 + size e
| .var _ => 0
| .let _ e1 e2 => 1 + size e1 + size e2
| .bool _ => 0
| .eq e1 e2 => 1 + size e1 + size e2
| .not e => 1 + size e
| .if condition body body_else => 1 + size condition + size body + size body_else

theorem size_value_is_0 (v : Value) : size (value_to_expr v) = 0 :=
  match v with
  | .z _ => rfl
  | .nil => rfl
  | .bool _ => rfl
  | .cons v1 v2 => Nat.add_eq_zero.mpr ⟨size_value_is_0 v1, size_value_is_0 v2⟩
