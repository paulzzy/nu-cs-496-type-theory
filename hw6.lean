-- Paul Zhang

inductive Ty
| nat
| fn (τ_in τ_out: Ty)

infixr:50 " ⇒ " => Ty.fn

def Env := List Ty

inductive Lookup : Env → Ty → Type
| zero : Lookup (τ :: Γ) τ
| succ : Lookup Γ τ → Lookup (τ' :: Γ) τ

infixl:50 " ∋ " => Lookup

inductive Typing : Env → Ty → Type
| zero : Typing Γ .nat
| succ : Typing Γ .nat → Typing Γ .nat
| var : Γ ∋ τ → Typing Γ τ
| fn : Typing (τ_in :: Γ) τ_out → Typing Γ (τ_in ⇒ τ_out)
| app : Typing Γ (τ_in ⇒ τ_out) → Typing Γ τ_in → Typing Γ τ_out
| recursor : Typing Γ .nat → Typing Γ τ → Typing (.nat :: τ :: Γ) τ → Typing Γ τ
| fix : Typing Γ (τ ⇒ τ) → Typing Γ τ
| if0 : Typing Γ .nat → Typing Γ τ → Typing (.nat :: Γ) τ → Typing Γ τ

infixl:50 " ⊢ " => Typing

inductive Value : {Γ : Env} → {τ : Ty} → (Γ ⊢ τ) → Prop where
| zero : Value .zero
| succ : Value v → Value (.succ v)
| fn : Value (.fn body)

-- Produces map from variables to variables
def extend_vars (ρ : ∀ {τ}, Γ ∋ τ → Δ ∋ τ) (var : (τ_new :: Γ) ∋ τ) :
  (τ_new :: Δ) ∋ τ :=
    match var with
    | .zero => .zero
    | .succ x => .succ (ρ x)

-- Increments de Bruijn index for each free variable to make space for a new
-- bound variable
def rename (ρ : ∀ {τ}, Γ ∋ τ → Δ ∋ τ) (t : Γ ⊢ τ) : Δ ⊢ τ :=
    match t with
    | .zero => .zero
    | .succ t' => .succ (rename ρ t')
    | .var x => .var (ρ x)
    | .app fn t' => .app (rename ρ fn) (rename ρ t')

    -- Binders
    | .fn body => .fn (rename (extend_vars ρ) body)
    | .recursor nat_scrutinee zero_case succ_case =>
      .recursor
        (rename ρ nat_scrutinee)
        (rename ρ zero_case)
        (rename (extend_vars (extend_vars ρ)) succ_case)
    | .fix fn => .fix (rename ρ fn)
    | .if0 cond then_case else_case =>
      .if0
        (rename ρ cond)
        (rename ρ then_case)
        (rename (extend_vars ρ) else_case)

-- Produces map from variables to terms
def extend_subst (σ : ∀ {τ}, Γ ∋ τ → Δ ⊢ τ) (var : (τ_new :: Γ) ∋ τ) :
    (τ_new :: Δ) ⊢ τ :=
      match var with
      | .zero => .var .zero
      -- An old variable `x` is substituted using `σ`, then the resulting term's
      -- free variables are shifted by 1 using `rename` to account for the new
      -- binder.
      | .succ x => rename (.succ) (σ x)

def subst (σ : ∀ {τ}, Γ ∋ τ → Δ ⊢ τ) (t : Γ ⊢ τ) : Δ ⊢ τ :=
  match t with
  | .zero => .zero
  | .var x => σ x
  | .succ t' => .succ (subst σ t')
  | .app fn a => .app (subst σ fn) (subst σ a)

  -- Binders
  | .fn body => .fn (subst (extend_subst σ) body)
  | .recursor nat_scrutinee zero_case succ_case =>
    .recursor
      (subst σ nat_scrutinee)
      (subst σ zero_case)
      (subst (extend_subst (extend_subst σ)) succ_case)
  | .fix fn => .fix (subst σ fn)
  | .if0 condition then_case else_case =>
    .if0
      (subst σ condition)
      (subst σ then_case)
      (subst (extend_subst σ) else_case)

-- Substitutes just the outermost variable
def subst_single (body : (τ_in :: Γ) ⊢ τ_out) (arg : Γ ⊢ τ_in) : Γ ⊢ τ_out :=
  let σ := fun {τ_var} (var : (τ_in :: Γ) ∋ τ_var) =>
    match var with
    | .zero => arg
    | .succ x => .var x
  subst σ body

notation:65 body "[:=" arg "] " => subst_single body arg

def subst_double
  (body : (τ_in1 :: τ_in2 :: Γ) ⊢ τ_out) (arg1 : Γ ⊢ τ_in1) (arg2 : Γ ⊢ τ_in2) :
    Γ ⊢ τ_out :=
    let σ := (fun {τ_var} var =>
      match var with
      | .zero => arg1
      | .succ .zero => arg2
      | .succ (.succ x) => .var x)
    subst σ body

inductive Reduce : {Γ : Env} → {τ : Ty} → (Γ ⊢ τ) → (Γ ⊢ τ) → Prop

-- Beta rules
| beta :
  Value v →
  Reduce (.app (.fn body) v) (body[:=v])
| rec_zero :
  Reduce (.recursor .zero zero_case _succ_case) zero_case
| rec_succ :
  Value v →
  Reduce (.recursor (.succ v) z s) (subst_double s v (.recursor v z s))
| fix : Reduce (.fix fn) (.app fn (.fix fn))
| if0_zero : Reduce (.if0 .zero then_case _else_case) then_case
| if0_succ :
  Value pred →
  Reduce (.if0 (.succ pred) then_case else_case) (else_case[:=pred])

-- Xi rules (replaces `plug`'s job?)
| succ :
  Reduce t t' →
  Reduce (.succ t) (.succ t')
| app_l :
  Reduce fn fn' →
  Reduce (.app fn body) (.app fn' body)
| app_r :
  Value fn →
  Reduce body body' →
  Reduce (.app fn body) (.app fn body')
| recursor :
  Reduce nat_scrutinee nat_scrutinee' →
  Reduce
    (.recursor nat_scrutinee zero_case succ_case)
    (.recursor nat_scrutinee' zero_case succ_case)
| fix_cong : Reduce fn fn' → Reduce (.fix fn) (.fix fn')
| if0_cong :
  Reduce condition condition' →
  Reduce
    (.if0 condition then_case else_case)
    (.if0 condition' then_case else_case)

inductive Progress {τ : Ty} (t : [] ⊢ τ) : Prop where
| step : ∀ {t'}, Reduce t t' → Progress t
| done : Value t → Progress t

theorem canonical_forms {τ : Ty} {v : [] ⊢ τ} (h_v : Value v) :
  match τ with
  | .nat => (v = .zero) ∨ (∃ v', v = .succ v')
  | .fn _ _ => ∃ body, v = .fn body :=
  match v, h_v with
  | .zero, .zero => Or.inl rfl
  | .succ v', .succ _ => Or.inr ⟨v', rfl⟩
  | .fn body, .fn => Exists.intro body rfl

theorem progress {τ : Ty} (t : [] ⊢ τ) : Progress t :=
  match t with
  | .zero => .done .zero
  | .fn body => .done .fn
  | .var x => nomatch x
  | .succ t' =>
    match progress t' with
    | .step h_reduce => .step (.succ h_reduce)
    | .done h_v => .done (.succ h_v)
  | .app fn body =>
    match progress fn with
    | .step h_reduce => .step (.app_l h_reduce)
    | .done h_v =>
      match progress body with
      | .step h_reduce => .step (.app_r h_v h_reduce)
      | .done h_v_body =>
        let ⟨body, h_f_eq_fn⟩ := canonical_forms h_v
        h_f_eq_fn ▸ .step (.beta h_v_body)
  | .recursor nat_scrutinee zero_case _succ_case =>
    match progress nat_scrutinee with
    | .step h_reduce => .step (.recursor h_reduce)
    | .done h_v =>
      match canonical_forms h_v with
      | .inl h_n_is_zero => h_n_is_zero ▸ .step .rec_zero
      | .inr ⟨v, h_n_is_succ⟩ =>
        h_n_is_succ ▸ .step (.rec_succ (match h_n_is_succ ▸ h_v with | .succ h => h))

  -- Just for fun
  | .fix fn =>
    match progress fn with
    | .step h_reduce => .step (.fix_cong h_reduce)
    | .done _h_v => .step .fix
  | .if0 condition then_case e3 =>
    match progress condition with
    | .step h_reduce => .step (.if0_cong h_reduce)
    | .done h_v =>
      match canonical_forms h_v with
      | .inl h_cond_is_zero => h_cond_is_zero ▸ .step .if0_zero
      | .inr ⟨v, h_condition_is_succ⟩ =>
        h_condition_is_succ ▸
          .step (.if0_succ (match h_condition_is_succ ▸ h_v with | .succ h => h))

-- Preservation comes for free in the type signature of `Reduce`!
theorem safety {τ : Ty} (t : [] ⊢ τ) : Value t ∨ ∃ t', Reduce t t' :=
  match progress t with
  | .done h => .inl h
  | .step h => .inr ⟨_, h⟩

-- Exercises 18, 19

def add : Γ ⊢ (.nat ⇒ .nat ⇒ .nat) :=
  .fn (
    .fn (
      .recursor
        (.var (.succ .zero))
        (.var .zero)
        (.succ (.var (.succ .zero)))
    )
  )

def multiply : Γ ⊢ (.nat ⇒ .nat ⇒ .nat) :=
  .fn (
    .fn (
      .recursor
        (.var (.succ .zero))
        .zero
        (
          .app
            (.app add (.var (.succ (.succ .zero))))
            (.var (.succ .zero))
        )
    )
  )

-- Base: 0! = 1
-- Recursive: factorial(n) = n * factorial(n-1)
--   factorial(1) = (.succ .zero) * (.succ .zero)
def factorial : Γ ⊢ (.nat ⇒ .nat) :=
  .fn (
    .recursor
      (.var .zero)
      (.succ .zero)
      (
        .app
          (.app multiply (.succ (.var .zero)))
          (.var (.succ .zero))
      )
  )

-- Exercise 25

inductive Normalizes : (Γ ⊢ τ) → Prop where
| value : Value v → Normalizes v
| step : Reduce t t' → Normalizes t' → Normalizes t

-- The textbook calls this `SN`
def Reducible (t : [] ⊢ τ) : Prop :=
  match τ with
  | .nat =>
    Normalizes t
  | .fn τ_in _τ_out =>
    Normalizes t ∧ (∀ (arg : [] ⊢ τ_in), Reducible arg → Reducible (.app t arg))

inductive ValEnv : Env → Type where
| nil : ValEnv []
| cons : (v : [] ⊢ τ) → ValEnv Γ → ValEnv (τ :: Γ)

def lookup_val (γ : ValEnv Γ) : (Γ ∋ τ) → [] ⊢ τ
| .zero =>
  let .cons v _ := γ
  v
| .succ x =>
  let .cons _ rest := γ
  lookup_val rest x

inductive Satisfies : ValEnv Γ → Prop where
| nil : Satisfies .nil
| cons :
  Satisfies γ →
  Reducible v →
  Satisfies (.cons v γ)

-- Assumed by the textbook. Won't work with fix.
theorem reduce_is_deterministic (h1 : Reduce t a) (h2 : Reduce t b) : a = b :=
  match h1 with
  -- Beta rules
  | .beta h_v a =>
    match h2 with
    | .beta _ => rfl
    | .app_l h_reduce_fn => False.elim (value_cannot_reduce _ .fn h_reduce_fn)
    | .app_r h_v_fn h_reduce_body => False.elim (value_cannot_reduce _ h_v h_reduce_body)
  | .rec_zero =>
    match h2 with
    | .rec_zero => rfl
    | .recursor h_reduce_scrut => False.elim (value_cannot_reduce _ .zero h_reduce_scrut)
  | .rec_succ h_v =>
    match h2 with
    | .rec_succ _ => rfl
    | .recursor h_reduce_scrut =>
      False.elim (value_cannot_reduce _ (.succ h_v) h_reduce_scrut)
  | .fix =>
    match h2 with
    | .fix => rfl
    | .fix_cong h_reduce_fn =>
      -- Fix breaks determinism :(
      sorry
  | .if0_zero =>
    match h2 with
    | .if0_zero => rfl
    | .if0_cong h_red_cond => False.elim (value_cannot_reduce _ .zero h_red_cond)
  | .if0_succ h_v =>
    match h2 with
    | .if0_succ _ => rfl
    | .if0_cong h_red_cond =>
      False.elim (value_cannot_reduce _ (.succ h_v) h_red_cond)
  | .succ h_red_t =>
    match h2 with
    | .succ h_red_t' => congrArg .succ (reduce_is_deterministic h_red_t h_red_t')
  | .app_l h_reduce_fn =>
    match h2 with
    | .app_l h_reduce_fn' =>
      congrArg (fun fn' => .app fn' body) (reduce_is_deterministic h_reduce_fn h_reduce_fn')
    | .app_r h_v_fn _ =>
      False.elim (value_cannot_reduce _ h_v_fn h_reduce_fn)
    | .beta _ =>
      False.elim (value_cannot_reduce _ .fn h_reduce_fn)
  | .app_r h_v_fn h_reduce_body =>
    match h2 with
    | .app_r _ h_reduce_body' =>
      congrArg (.app fn) (reduce_is_deterministic h_reduce_body h_reduce_body')
    | .app_l h_reduce_fn =>
      False.elim (value_cannot_reduce _ h_v_fn h_reduce_fn)
    | .beta h_v_body =>
      False.elim (value_cannot_reduce _ h_v_body h_reduce_body)
  | .recursor h_reduce_scrut =>
    match h2 with
    | .recursor h_reduce_scrut' =>
      congrArg (fun n' => .recursor n' zero_case succ_case) (reduce_is_deterministic h_reduce_scrut h_reduce_scrut')
    | .rec_zero =>
      False.elim (value_cannot_reduce _ .zero h_reduce_scrut)
    | .rec_succ h_v =>
      False.elim (value_cannot_reduce _ (.succ h_v) h_reduce_scrut)
  | .fix_cong h_reduce_fn =>
    match h2 with
    | .fix_cong h_reduce_fn' =>
      congrArg .fix (reduce_is_deterministic h_reduce_fn h_reduce_fn')
    | .fix =>
      -- Fix breaks determinism :(
      sorry
  | .if0_cong h_red_cond =>
    match h2 with
    | .if0_cong h_red_cond' =>
      congrArg (fun c' => .if0 c' then_case else_case) (reduce_is_deterministic h_red_cond h_red_cond')
    | .if0_zero =>
      False.elim (value_cannot_reduce _ .zero h_red_cond)
    | .if0_succ h_v =>
      False.elim (value_cannot_reduce _ (.succ h_v) h_red_cond)

theorem value_cannot_reduce (v : Γ ⊢ τ) (h_val : Value v) (h_red : Reduce v t') :
  False :=
    match v, h_val with
    | .zero, .zero =>
      nomatch h_red
    | .fn body, .fn =>
      nomatch h_red
    | .succ v', .succ h_val_v' =>
      match h_red with
      | .succ h_red_inner =>
        value_cannot_reduce v' h_val_v' h_red_inner

theorem normalizes_reduces_to_normalizes :
  Reduce h_reduce t' → Normalizes h_reduce → Normalizes t' :=
    fun h_reduce h_norm =>
    match h_norm with
    | .value (v := v) h_v =>
        False.elim (value_cannot_reduce v h_v h_reduce)
    | .step h_reduce' h_norm' =>
        let eq := (reduce_is_deterministic h_reduce' h_reduce).symm
        eq ▸ h_norm'

theorem conversion {τ : Ty} (t t' : [] ⊢ τ) (h_reduce : Reduce t t') :
  (Reducible t ↔ Reducible t') := by
    induction τ with
    | nat =>
      exact Iff.intro
        (fun h_norm1 => normalizes_reduces_to_normalizes h_reduce h_norm1)
        (fun h_norm2 => Normalizes.step h_reduce h_norm2)
    | fn τ_in τ_out ih_τ_in ih_τ_out =>
      exact Iff.intro
        (fun h_reduce1 =>
          And.intro
            (normalizes_reduces_to_normalizes h_reduce h_reduce1.1)
            (fun arg h_arg =>
              (ih_τ_out _ _ (.app_l h_reduce)).mp (h_reduce1.2 arg h_arg)
            )
        )
        (fun h_reduce2 =>
          And.intro
            (Normalizes.step h_reduce h_reduce2.1)
            (fun arg h_arg =>
              (ih_τ_out _ _ (.app_l h_reduce)).mpr (h_reduce2.2 arg h_arg)
            )
        )

-- I've seen this called the fundamental theorem or soundness theorem
theorem every_typed_term_is_good (t : Γ ⊢ τ) :
  ∀ (γ : ValEnv Γ),
    Satisfies γ →
    Reducible (subst (lookup_val γ) t) :=
      match t with
      | .zero => fun γ h_sat => Normalizes.value Value.zero
      | .app fn arg =>
        fun γ h_sat =>
          let fn_subst := subst (lookup_val γ) fn
          let arg_subst := subst (lookup_val γ) arg
          have h_reduce_fn : Reducible fn_subst := every_typed_term_is_good fn γ h_sat
          have h_reduce_arg : Reducible arg_subst := every_typed_term_is_good arg γ h_sat
          h_reduce_fn.right arg_subst h_reduce_arg
      | .var x => sorry
      | .succ t' => sorry
      | .fn body => sorry
      /- EXERCISE 25 -/
      | .recursor nat_scrutinee zero_case succ_case =>
        fun γ h_sat =>
          let nat' := subst (lookup_val γ) nat_scrutinee
          let zero_case' := subst (lookup_val γ) zero_case
          let succ_case' := subst (extend_subst (extend_subst (lookup_val γ))) succ_case
          let rec_term := fun t => Typing.recursor t zero_case' succ_case'

          let ih_nat : Normalizes nat' := every_typed_term_is_good nat_scrutinee γ h_sat
          let ih_zero : Reducible zero_case' := every_typed_term_is_good zero_case γ h_sat
          let ih_succ (γ' : ValEnv (.nat :: τ :: Γ)) (h_sat' : Satisfies γ') : Reducible (subst (lookup_val γ') succ_case) :=
            every_typed_term_is_good succ_case γ' h_sat'

          let rec prove_value (v : [] ⊢ .nat) (h_v_val : Value v) :
            Reducible (rec_term v) :=
              match canonical_forms h_v_val with
              | .inl h_zero_rfl => -- Case 1: v_val = .zero
                h_zero_rfl ▸
                let h_red : Reduce (rec_term .zero) zero_case' := .rec_zero
                -- By conversion, Reducible (rec_term .zero) ← Reducible zero'
                (conversion (rec_term .zero) zero_case' h_red).mpr ih_zero
              | .inr ⟨v_pred, h_succ_rfl⟩ =>
                h_succ_rfl ▸
                -- Goal: Reducible (rec_term (.succ v_pred))
                let h_v_pred := (match h_succ_rfl ▸ h_v_val with | .succ h => h)
                let rec_term_v_pred := rec_term v_pred
                let t' := subst_double succ_case' v_pred rec_term_v_pred

                let h_reduce : Reduce (rec_term (.succ v_pred)) t' := .rec_succ h_v_pred

                -- Proving Reducible t'
                (conversion (rec_term (.succ v_pred)) t' h_reduce).mpr
                  (
                    let h_red_v_pred : Reducible v_pred := Normalizes.value h_v_pred
                    let h_red_rec_term : Reducible rec_term_v_pred := prove_value v_pred h_v_pred
                    let γ' := .cons v_pred (.cons rec_term_v_pred γ)
                    let h_sat_γ' : Satisfies γ' := .cons (.cons h_sat h_red_rec_term) h_red_v_pred
                    let ih_proof : Reducible (subst (lookup_val γ') succ_case) :=
                      ih_succ γ' h_sat_γ'
                    -- Unfortunately I couldn't quite figure this out. It's true
                    -- because the order of substitution does not matter, since
                    -- all contained terms are closed, but I'm not sure how to
                    -- express that in Lean. It would probably require changing
                    -- how I represent ValEnv
                    have h_subst_lemma : t' = (subst (lookup_val γ') succ_case) :=
                      sorry
                    h_subst_lemma ▸ ih_proof
                  )

            let value_case_term : ∀ (v : [] ⊢ .nat), Value v → Reducible (rec_term v) :=
              fun (v_term : [] ⊢ .nat) (h_v_proof : Value v_term) =>
                prove_value v_term h_v_proof

            let step_case_term : ∀ (n n' : [] ⊢ .nat), Reduce n n' → Normalizes n' → Reducible (rec_term n') → Reducible (rec_term n) :=
              fun n n' h_red _h_norm_n' h_ih_red_n' =>
                let h_rec_reduce : Reduce (rec_term n) (rec_term n') := .recursor h_red
                (conversion (rec_term n) (rec_term n') h_rec_reduce).mpr h_ih_red_n'

            Normalizes.rec
              (motive := fun n _ => Reducible (rec_term n)) @value_case_term @step_case_term
              ih_nat
      /- EXERCISE 28 -/
      | .fix fn =>
        fun γ h_sat =>
          let fn' := subst (lookup_val γ) fn
          have h_reduce_fn : Reducible fn' := every_typed_term_is_good fn γ h_sat

          -- Reducible fn' gives:
          -- 1. Normalizes fn'
          -- 2. ∀ arg, Reducible arg → Reducible (.app fn' arg)

          -- Fix reduction rule gives:
          -- (.fix fn') → (.app fn' (.fix fn'))

          -- To prove Reducible (.fix fn'), we need to prove it normalizes
          -- By the conversion theorem, we need:
          --   Reducible (.app fn' (.fix fn'))
          -- From (2), this requires: Reducible (.fix fn')

          -- But this is circular--we're trying to prove Reducible (.fix fn') by
          -- assuming Reducible (.fix fn'), which is impossible! The
          -- normalization proof breaks here, womp womp.

          sorry
      | .if0 condition then_case else_case => sorry

/- EXERCISE 26 -/

-- fix (fun "add" (a b) (if0 b a (+ 1 ("add" "pred" a))))
--
-- Ends up a bit more verbose than `add`, but `fix` is more familiar to me and
-- thus easier to implement than using `recursor`. Also, `fix` is more
-- general/expressive than `recursor`, which also means `fix` is not guaranteed
-- to terminate.
def add_fix_if0 : Γ ⊢ (.nat ⇒ .nat ⇒ .nat) :=
  .fix (
    .fn (
      .fn (
        .fn (
          .if0
            (.var (.succ .zero))
            (.var .zero)
            (
              -- Context is `pred :: a :: b :: add :: Γ`
              .succ (
                .app
                  (.app
                    (.var (.succ (.succ (.succ .zero))))
                    (.var .zero)
                  )
                  (.var (.succ .zero))
              )
            )
        )
      )
    )
  )

/- 🎬 START CLASS NOTES

-- γ ⊧ Γ
-- SN τ v → γ ⊧ Γ → γ[x:v] ⊧ Γ[x:τ]
inductive SemanticRule : SN → ValEnv → Env
| umm : SN τ v fun γ h_sat =>

-- mass subst theorem: if Γ ⊢ e : τ and γ ⊧ Γ, then · ⊢ e[γ] : τ

-- main worker lemma: if Γ ⊢ e : τ and γ ⊧ Γ then SN τ e[γ]
-- cases on e:
-- case e = z => by inversion, τ = nat, SN .nat .zero (goal)
--   (despite Γ, we know z types in an empty environment bc of typing rules)
-- case e = .succ e' => τ = nat, induction on e':
--   TyRule Γ e' .nat by inversion, SN .nat e'γ by induction
--   Normalizes e'γ → Normalizes (.succ e')γ by (possibly multiple) replacements, one for each Normalizes.step
--     basically like context replacement for Normalizes
--   proves SN .nat (.succ e'γ)
-- case e = x => by inversion, TyRule Γ x τ
--   ∃ v, xγ = v by mass subst and SN τ v
--   proves SN τ xγ
-- case e = .app e1 e2 => TyRule Γ e1 (.fn τ2 τ), TyRule Γ e2 τ2 by inversion
--   SN (.fn τ2 τ) e1γ, SN τ2 e2γ by induction
--   by inversion on SN.fn, SN τ (.app e1γ e2γ)
-- case e = .fn name τx e' => τ = τx → τ', TyRule (.extend Γ name τx) e' τ' by inversion
--   goal: SN (.fn τx τ') (.fn name τx e')γ
--     same as SN (.fn τx τ') (.fn name τx e'γ) assuming x not in γ without loss of generality
--     Normalizes e since functions are values
--     subgoal: TyRule .empty (.fn name τx e'γ) (.fn τx τ') by mass subst
--   goal: ∀ e_arg, SN τx e_arg → SN τ' (.app eγ e_arg)
--     goal: SN τ' (.app eγ e_arg) since the previous stuff is given
--     Normalizes e_arg from SN
--     SN τx v_arg
--     subgoal: γ[x=v_arg] ⊧ Γ [x:τx] by SemanticRule
--     now we can do induction on e' with γ[x=v_arg]:
--       SN τ' (e'γ)[x=v_arg] (equiv to e'γ[x=v_arg]) → SN τ' (.app eγ v_arg)
--       backwards step to SN τ' (.app eγ e_arg)

-- trying to prove: if TyRule .empty e τ, then Normalizes e
theorem conversion
  (h_e1 : TyRule .empty e1 τ) (h_reduce : Reduce e1 e2) :
    (SN τ e2 → SN τ e1) ∧ (SN τ e1 → SN τ e2) :=
      match τ with
      | .nat =>
        SN .nat e1 ∧ Normalizes e1 -- becuase e1 is nat and e1 is a value so it Terminates
        SN .nat e2 ∧ Normalizes e2 -- because e2 is nat by preservation and e2 Terminates
          -- e2 terminates:
          -- case 1: e1 is a value, but contradiction because e1 → e2
          -- case 2: use Terminates.step on e1 → e3
          --   requires if e1 → e2 and e1 → e3 then e2 = e3
      | .fn τ1 τ2 =>
        -- Goal 1: Terminates e
        -- Goal 2: · ⊢ e : τ1 → τ2
        -- Goal 2: the forall e_arg thing
          -- let e_arg be given, assume SN τ1 e_arg, goal SN τ2 (.app e1 e_arg)
          -- use induction for this case
          -- Inventory of facts:
            -- · ⊢ (.app e1 e_arg) : τ2
            -- (.app e1 e_arg) → (.app e2 e_arg) by replacement
            -- e1 has type τ1 → τ2
            -- by app TyRule, (.app e1 e_arg) has type τ2
            -- want SN τ2 (.app e1 e_arg)
          -- from induction:
          -- SN τ2 (.app e2 e_arg) → SN τ2 (.app e1 e_arg) and
          -- SN τ2 (.app e1 e_arg) → SN τ2 (.app e2 e_arg)

🛑 END CLASS NOTES -/
