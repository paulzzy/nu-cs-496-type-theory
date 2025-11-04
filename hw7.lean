-- Paul Zhang

-- Exercise 30

inductive Ty
| nat
| fn (τ_in τ_out: Ty)
| record (fields : List (String × Ty))
| real
| int

infixr:50 " ⇒ " => Ty.fn

-- producer <: consumer
inductive Subtyping : Ty → Ty → Prop
| nat : Subtyping .nat .nat
| int : Subtyping .int .int
| real : Subtyping .real .real
| fn :
  Subtyping τ2_in τ1_in →
  Subtyping τ1_out τ2_out →
  Subtyping (τ1_in ⇒ τ1_out) (τ2_in ⇒ τ2_out)
| rec_empty :
  Subtyping (.record []) (.record [])
| rec_width :
  Subtyping (.record fields1) (.record fields2) →
  Subtyping (.record ((label, τ) :: fields1)) (.record fields2)
| rec_depth :
  Subtyping τ1 τ2 →
  Subtyping (.record fields1) (.record fields2) →
  Subtyping (.record ((label, τ1) :: fields1)) (.record ((label, τ2) :: fields2))

infixl:50 " <: " => Subtyping

-- Why does this make sense? Just look at the proof. :)
theorem exercise_30 (h : .int <: .real) :
  ((.real ⇒ .int) <: (.int ⇒ .real)) ∧
  ((.int ⇒ .int) <: (.int ⇒ .real)) ∧
  ((.real ⇒ .int) <: (.int ⇒ .int)) ∧
  ((.real ⇒ .int) <: (.real ⇒ .real)) ∧
  ((.real ⇒ .real) <: (.int ⇒ .real)):=
    ⟨.fn h h, .fn .int h, .fn h .int, .fn .real h, .fn h .real⟩

-- Exercise 31

theorem subtyping_is_reflexive (τ : Ty) : τ <: τ :=
  match τ with
  | .nat => .nat
  | .real => .real
  | .int => .int
  | .fn τ_in τ_out => .fn (subtyping_is_reflexive τ_in) (subtyping_is_reflexive τ_out)
  | .record fields =>
    match fields with
    | [] => .rec_empty
    | (label, τ) :: rest =>
      .rec_depth
        (subtyping_is_reflexive τ)
        (subtyping_is_reflexive (.record rest))

theorem subtyping_is_transitive (h1 : τ1 <: τ2) (h2 : τ2 <: τ3) :
  τ1 <: τ3 :=
    match h1 with
    | .nat => h2
    | .int => h2
    | .real => h2
    | .fn h1_in h1_out =>
      match h2 with
      | .fn h2_in h2_out =>
        .fn
          (subtyping_is_transitive h2_in h1_in)
          (subtyping_is_transitive h1_out h2_out)
    | .rec_empty => h2
    | .rec_width h_fields =>
      match h2 with
      | .rec_empty => .rec_width h_fields
      | .rec_width h_fields' =>
        .rec_width (subtyping_is_transitive h_fields (.rec_width h_fields'))
      | .rec_depth h_τ h_fields' =>
      .rec_width (subtyping_is_transitive h_fields (.rec_depth h_τ h_fields'))
    | .rec_depth h_τ h_fields =>
      match h2 with
      | .rec_width h_fields' =>
        .rec_width (subtyping_is_transitive h_fields h_fields')
      | .rec_depth h_τ' h_fields' =>
        .rec_depth
          (subtyping_is_transitive h_τ h_τ')
          (subtyping_is_transitive h_fields h_fields')

theorem subtyping_is_a_preorder (τ : Ty) (h1 : τ1 <: τ2) (h2 : τ2 <: τ3) :
  τ <: τ ∧ τ1 <: τ3 :=
    ⟨subtyping_is_reflexive τ, subtyping_is_transitive h1 h2⟩
