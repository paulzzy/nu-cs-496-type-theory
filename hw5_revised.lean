-- Paul Zhang

-- Exercises 16, 17, 21

-- More or less a translation of the DeBruijn chapter of Programming Language
-- Foundations in Agda :)

-- Also, this entire thing type checks with no sorry's. Hooray!

inductive Ty
| nat
| fn (τ_in τ_out: Ty)
| sum (τ1 τ2 : Ty)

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
| inl : Typing Γ τ1 → Typing Γ (.sum τ1 τ2)
| inr : Typing Γ τ2 → Typing Γ (.sum τ1 τ2)
| match_ : Typing Γ (.sum τ1 τ2) → Typing (τ1 :: Γ) τ → Typing (τ2 :: Γ) τ → Typing Γ τ
| recursor : Typing Γ .nat → Typing Γ τ → Typing (.nat :: τ :: Γ) τ → Typing Γ τ

infixl:50 " ⊢ " => Typing

inductive Value : {Γ : Env} → {τ : Ty} → (Γ ⊢ τ) → Prop where
| zero : Value .zero
| succ : Value v → Value (.succ v)
| fn : Value (.fn body)
| inl : Value v → Value (.inl v)
| inr : Value v → Value (.inr v)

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
    | .inl t' => .inl (rename ρ t')
    | .inr t' => .inr (rename ρ t')

    -- Binders
    | .fn body => .fn (rename (extend_vars ρ) body)
    | .match_ scrutinee body1 body2 =>
      .match_
        (rename ρ scrutinee)
        (rename (extend_vars ρ) body1)
        (rename (extend_vars ρ) body2)
    | .recursor nat_scrutinee zero_case succ_case =>
      .recursor
        (rename ρ nat_scrutinee)
        (rename ρ zero_case)
        (rename (extend_vars (extend_vars ρ)) succ_case)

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
  | .inl t' => .inl (subst σ t')
  | .inr t' => .inr (subst σ t')

  -- Binders
  | .fn body => .fn (subst (extend_subst σ) body)
  | .match_ s body1 body2 =>
    .match_ (subst σ s) (subst (extend_subst σ) body1) (subst (extend_subst σ) body2)
  | .recursor nat_scrutinee zero_case succ_case =>
    .recursor
      (subst σ nat_scrutinee)
      (subst σ zero_case)
      (subst (extend_subst (extend_subst σ)) succ_case)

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
| match_inl :
  Value v →
  Reduce (.match_ (.inl v) body1 body2) (body1[:=v])
| match_inr :
  Value v →
  Reduce (.match_ (.inr v) body1 body2) (body2[:=v])
| rec_zero :
  Reduce (.recursor .zero zero_case _succ_case) zero_case
| rec_succ :
  Value v →
  Reduce
    (.recursor (.succ v) zero_case succ_case)
    (subst_double succ_case v (.recursor v zero_case succ_case))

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
| inl :
  Reduce t t' →
  Reduce (.inl t) (.inl t')
| inr :
  Reduce t t' →
  Reduce (.inr t) (.inr t')
| match_ :
  Reduce scrutinee scrutinee' →
  Reduce (.match_ scrutinee body1 body2) (.match_ scrutinee' body1 body2)
| recursor :
  Reduce nat_scrutinee nat_scrutinee' →
  Reduce
    (.recursor nat_scrutinee zero_case succ_case)
    (.recursor nat_scrutinee' zero_case succ_case)

inductive Progress {τ : Ty} (t : [] ⊢ τ) : Prop where
| step : ∀ {t'}, Reduce t t' → Progress t
| done : Value t → Progress t

theorem canonical_forms {τ : Ty} {v : [] ⊢ τ} (h_v : Value v) :
  match τ with
  | .nat => (v = .zero) ∨ (∃ v', v = .succ v')
  | .fn _ _ => ∃ body, v = .fn body
  | .sum _ _ => (∃ v', v = .inl v') ∨ (∃ v', v = .inr v') :=
  match v, h_v with
  | .zero, .zero => Or.inl rfl
  | .succ v', .succ _ => Or.inr ⟨v', rfl⟩
  | .fn body, .fn => Exists.intro body rfl
  | .inl v', .inl _ => Or.inl ⟨v', rfl⟩
  | .inr v', .inr _ => Or.inr ⟨v', rfl⟩

theorem progress {τ : Ty} (t : [] ⊢ τ) : Progress t :=
  match t with
  | .zero => .done .zero
  | .fn body => .done .fn
  | .var x => nomatch x
  | .succ t' =>
    match progress t' with
    | .step h_reduce => .step (.succ h_reduce)
    | .done h_v => .done (.succ h_v)
  | .inl t' =>
    match progress t' with
    | .step h_reduce => .step (.inl h_reduce)
    | .done h_v => .done (.inl h_v)
  | .inr t' =>
    match progress t' with
    | .step h_reduce => .step (.inr h_reduce)
    | .done h_v => .done (.inr h_v)
  | .app fn body =>
    match progress fn with
    | .step h_reduce => .step (.app_l h_reduce)
    | .done h_v =>
      match progress body with
      | .step h_reduce => .step (.app_r h_v h_reduce)
      | .done h_v_body =>
        let ⟨body, h_f_eq_fn⟩ := canonical_forms h_v
        h_f_eq_fn ▸ .step (.beta h_v_body)
  | .match_ scrutinee body1 _body2 =>
    match progress scrutinee with
    | .step h_reduce => .step (.match_ h_reduce)
    | .done h_v =>
      match canonical_forms h_v with
      | .inl ⟨v, h_s_eq_inl⟩ =>
        h_s_eq_inl ▸ .step (.match_inl (match h_s_eq_inl ▸ h_v with | .inl h => h))
      | .inr ⟨v, h_s_eq_inr⟩ =>
        h_s_eq_inr ▸ .step (.match_inr (match h_s_eq_inr ▸ h_v with | .inr h => h))
  | .recursor nat_scrutinee zero_case _succ_case =>
    match progress nat_scrutinee with
    | .step h_reduce => .step (.recursor h_reduce)
    | .done h_v =>
      match canonical_forms h_v with
      | .inl h_n_is_zero => h_n_is_zero ▸ .step .rec_zero
      | .inr ⟨v, h_n_is_succ⟩ =>
        h_n_is_succ ▸ .step (.rec_succ (match h_n_is_succ ▸ h_v with | .succ h => h))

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
