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

-- Exercise 1
-- Idiomatically I would use `simp`, but wanted to show my work with `calc` here :)
theorem perfect_bt_n_implies_height_n (p : perfect bt n) : height bt = n := by
  induction p
  -- Goal is `0 = 0`, since `height .leaf := 0` and `n := 0`
  -- `ih1`, `ih2` are the inductive hypotheses
  case leaf => rfl
  case node bt1 n' bt2 z perf1 perf2 ih1 ih2 =>
    calc
      height (.node z bt1 bt2) = 1 + max (height bt1) (height bt2) := by rfl
      _ = 1 + max n' n' := by rw [ih1, ih2]
      _ = 1 + n' := by rw [Nat.max_self]
      _ = n' + 1 := by rw [Nat.add_comm]

-- Exercise 2
theorem complete_bt_n_implies_height_n (c : complete bt n) : height bt = n := by
  induction c
  case leaf => rfl
  case right bt1 n' bt2 z perf comp ih =>
    calc
      height (.node z bt1 bt2) = 1 + max (height bt1) (height bt2) := by rfl
      _ = 1 + max n' n' := by rw [perfect_bt_n_implies_height_n perf, ih]
      _ = 1 + n' := by rw [Nat.max_self]
      _ = n' + 1 := by rw [Nat.add_comm]
  case left bt1 n' bt2 z comp perf ih =>
    calc
      height (.node z bt1 bt2) = 1 + max (height bt1) (height bt2) := by rfl
      _ = 1 + max (n'+1) n' := by rw [perfect_bt_n_implies_height_n perf, ih]
      _ = 1 + (n'+1) := by rw [Nat.max_eq_left (Nat.le_succ n')]
      _ = n' + 2 := by rw [Nat.add_comm]

-- Exercise 3
theorem perfect_bt_n_implies_complete_bt_n (p : perfect bt n) : complete bt n := by
  induction p
  case leaf => exact .leaf
  case node bt1 n' bt2 z perf1 perf2 ih1 ih2 => exact .right perf1 ih2

-- Exercise 4
def a_smollest_boi : binary_tree := .node 0 (.node 0 .leaf .leaf) .leaf

theorem a_smollest_boi_is_complete : complete a_smollest_boi 2 := by
  exact .left (.right .leaf .leaf) .leaf
