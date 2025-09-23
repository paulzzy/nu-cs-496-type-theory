-- Paul Zhang

-- Prerequisite definitions
inductive binary_tree : Type
| leaf : binary_tree
| node : Int → binary_tree → binary_tree → binary_tree

def height : binary_tree → Nat
| .leaf => 0
| .node _ bt1 bt2 => 1 + max (height bt1) (height bt2)

inductive perfect : binary_tree → Nat → Prop
| leaf : perfect .leaf 0
| node : perfect bt1 n → perfect bt2 n → perfect (.node z bt1 bt2) (n+1)

inductive complete : binary_tree → Nat → Prop
| leaf : complete .leaf 0
| right : perfect bt1 n → complete bt2 n → complete (.node z bt1 bt2) (n+1)
| left : complete bt1 (n+1) → perfect bt2 n → complete (.node z bt1 bt2) (n+2)

inductive context : Type
| hole : context
| node_left : Int → context → binary_tree → context
| node_right : Int → binary_tree → context → context

def plug : context → binary_tree → binary_tree
| .hole, bt => bt
| .node_left z ctx bt_right, bt => .node z (plug ctx bt) bt_right
| .node_right z bt_left ctx, bt => .node z bt_left (plug ctx bt)

theorem perfect_bt_n_implies_complete_bt_n (p : perfect bt n) : complete bt n := by
  induction p
  case leaf => exact .leaf
  case node bt1 n' bt2 z perf1 perf2 ih1 ih2 => exact .right perf1 ih2

-- Exercise 5
def perf_bt: binary_tree := .leaf
def example_ctx: context := .node_left 0 .hole (.node 0 .leaf .leaf)

theorem plug_example_ctx_perf_bt_is_not_perf
  (p: perfect (plug example_ctx perf_bt) n) : False := by
    cases p with
    | node perf1 perf2 =>
      cases perf1
      cases perf2

-- Exercise 6
theorem complete_ctx_bt_implies_complete_bt
  (c : complete (plug ctx bt) n) : ∃ n', complete bt n' := by
    induction ctx generalizing n
    case hole => exact ⟨n, c⟩
    case node_left z' ctx' bt' ih =>
      cases c with
      | left comp perf => exact ih comp
      | right perf comp => exact ih (perfect_bt_n_implies_complete_bt_n perf)
    case node_right z' ctx' bt' ih =>
      cases c with
      | left comp perf => exact ih (perfect_bt_n_implies_complete_bt_n perf)
      | right perf comp => exact ih comp
