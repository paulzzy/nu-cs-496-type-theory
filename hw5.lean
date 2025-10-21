-- Exercises 16, 17, 21

inductive Ty
| nat
| fn (input output: Ty)
| sum (τ1 τ2 : Ty)

inductive Expr
| var (name : String)
| zero
| succ (e : Expr)
| fn (name : String) (τ: Ty) (e: Expr)
| app (e1 e2 : Expr)
| inl (e : Expr)
| inr (e : Expr)
| match_ (e : Expr) (name1 : String) (e1 : Expr) (name2 : String) (e2 : Expr)
| recursor (e e_zero : Expr) (name_pred name_rec : String) (e_succ : Expr)

inductive Value : Expr → Prop
| zero : Value .zero
| succ : Value e → Value (.succ e)
| fn : Value (.fn x τ e)
| inl : Value e → Value (.inl e)
| inr : Value e → Value (.inr e)

inductive EvalCtx
| hole
| succ (E : EvalCtx)
| app_l (v : Expr) (h_v : Value v) (E: EvalCtx)
| app_r (E : EvalCtx) (e : Expr)
| inl (E : EvalCtx)
| inr (E : EvalCtx)
| match_ (E : EvalCtx) (name1 : String) (e1 : Expr) (name2 : String) (e2 : Expr)
| recursor (E : EvalCtx) (e_zero : Expr) (name_pred name_rec : String) (e_succ : Expr)

inductive Env
| empty
| extend (Γ : Env) (name : String) (τ : Ty)

def plug (E : EvalCtx) (e : Expr) : Expr :=
  match E with
  | .hole => e
  | .succ E' => (.succ (plug E' e))
  | .app_l v _ E' => (.app v (plug E' e))
  | .app_r E' e' => (.app (plug E' e) e')
  | .inl E' => (.inl (plug E' e))
  | .inr E' => (.inr (plug E' e))
  | .match_ E' name1 e1 name2 e2 => .match_ (plug E' e) name1 e1 name2 e2
  | .recursor E' e_zero name_pred name_rec e_succ =>
    .recursor (plug E' e) e_zero name_pred name_rec e_succ

def subst (e1 : Expr) (name : String) (e2 : Expr) : Expr :=
  match e1 with
  | .var name' =>
    if name' = name then
      e2
    else
      .var name'
  | .zero => .zero
  | .succ e' => .succ (subst e' name e2)
  | .fn name' τ e' =>
    if name' = name then
      .fn name' τ e'
    else
      .fn name' τ (subst e' name e2)
  | .app e1' e2' => .app (subst e1' name e2) (subst e2' name e2)
  | .inl e' => (.inl (subst e' name e2))
  | .inr e' => (.inr (subst e' name e2))
  | .match_ e' name1 e1' name2 e2' =>
    let e1_subst := if name1 = name then e1' else subst e1' name e2
    let e2_subst := if name2 = name then e2' else subst e2' name e2
    .match_ (subst e' name e2) name1 e1_subst name2 e2_subst
  | .recursor e_nat e_zero name_pred name_rec e_succ =>
    let e_nat_subst := subst e_nat name e2
    let e_zero_subst := subst e_zero name e2
    let e_succ_subst :=
      if name_pred = name ∨ name_rec = name then
        e_succ
      else
        subst e_succ name e2
    .recursor e_nat_subst e_zero_subst name_pred name_rec e_succ_subst

inductive Reduce : Expr → Expr → Prop
| beta :
  Value v →
  Reduce
    (plug E (.app (.fn name τ e) v))
    (plug E (subst e name v))
| match_inl :
  Value v →
  Reduce
    (plug E (.match_ (.inl v) name1 e1 name2 e2))
    (plug E (subst e1 name1 v))
| match_inr :
  Value v →
  Reduce
    (plug E (.match_ (.inr v) name1 e1 name2 e2))
    (plug E (subst e2 name2 v))
| rec_zero :
  Reduce
    (plug E (.recursor .zero e_zero name_pred name_rec e_succ))
    (plug E e_zero)
| rec_succ :
  Value v →
  Reduce
    (plug E (.recursor (.succ v) e_zero name_pred name_rec e_succ))
    (plug E (
      subst
        (subst e_succ name_pred v)
        name_rec
        (.recursor v e_zero name_pred name_rec e_succ)
    ))

def lookup (Γ : Env) (name : String) : Option Ty :=
  match Γ with
  | .empty => none
  | .extend rest current_name τ =>
    if name = current_name then
      some τ
    else
      lookup rest name

inductive TyRule : Env → Expr → Ty → Prop
| zero : TyRule Γ .zero .nat
| succ :
  TyRule Γ e .nat →
  TyRule Γ (.succ e) .nat
| var :
  lookup Γ name = some τ →
  TyRule Γ (.var name) τ
| fn :
  TyRule (.extend Γ name τ1) e τ2 →
  TyRule Γ (.fn name τ1 e) (.fn τ1 τ2)
| app :
  TyRule Γ e1 (.fn τ2 τ) → TyRule Γ e2 τ2 →
  TyRule Γ (.app e1 e2) τ
| inl :
  TyRule Γ e τ1 →
  TyRule Γ (.inl e) (.sum τ1 τ2)
| inr :
  TyRule Γ e τ2 →
  TyRule Γ (.inr e) (.sum τ1 τ2)
| match_ :
  TyRule Γ e (.sum τ1 τ2) →
  TyRule (.extend Γ name1 τ1) e1 τ →
  TyRule (.extend Γ name2 τ2) e2 τ →
  TyRule Γ (.match_ e name1 e1 name2 e2) τ
| recursor :
  TyRule Γ e .nat →
  TyRule Γ e_zero τ →
  TyRule (.extend (.extend Γ name_rec τ) name_pred .nat) e_succ τ →
  TyRule Γ (.recursor e e_zero name_pred name_rec e_succ) τ

theorem replacement (h : TyRule (.empty) (plug E e) τ) :
  ∃ τe, TyRule (.empty) e τe ∧
  ∀ e_new, TyRule (.empty) e_new τe → TyRule (.empty) (plug E e_new) τ :=
    match E with
    | .hole => ⟨τ, ⟨h, (fun _ h_e_new => h_e_new)⟩⟩
    | .succ _ =>
      match h with
      | .succ h' =>
        match replacement h' with
        | Exists.intro τe h_replacement =>
          match h_replacement with
          | ⟨h_e, h_e_new_fn⟩ =>
            Exists.intro τe (⟨h_e, (fun e_new h_e_new => .succ (h_e_new_fn e_new h_e_new))⟩)
    | .app_l _ _ _ =>
      match h with
      | .app h_v h_E' =>
        match replacement h_E' with
        | Exists.intro τe h_replacement =>
          match h_replacement with
          | ⟨h_e, h_e_new_fn⟩ =>
            Exists.intro τe (⟨h_e, (fun e_new h_e_new => .app h_v (h_e_new_fn e_new h_e_new))⟩)
    | .app_r _ _ =>
      match h with
      | .app h_E' h_e' =>
        let ih_result := replacement h_E'
        match ih_result with
        | Exists.intro τe h_replacement =>
          match h_replacement with
          | ⟨h_e, h_e_new_fn⟩ =>
            Exists.intro τe (⟨h_e, (fun e_new h_e_new => .app (h_e_new_fn e_new h_e_new) h_e')⟩)
    | .inl _ =>
      match h with
      | .inl h' =>
        match replacement h' with
        | Exists.intro τe h_replacement =>
          match h_replacement with
          | ⟨h_e, h_e_new_fn⟩ =>
            Exists.intro τe (⟨h_e, (fun e_new h_e_new => .inl (h_e_new_fn e_new h_e_new))⟩)
    | .inr _ =>
      match h with
      | .inr h' =>
        match replacement h' with
        | Exists.intro τe h_replacement =>
          match h_replacement with
          | ⟨h_e, h_e_new_fn⟩ =>
            Exists.intro τe (⟨h_e, (fun e_new h_e_new => .inr (h_e_new_fn e_new h_e_new))⟩)
    | .match_ _ _ _ _ _ =>
      match h with
      | .match_ h_E' h_e1 h_e2 =>
        match replacement h_E' with
        | Exists.intro τe h_replacement =>
          match h_replacement with
          | ⟨h_e, h_e_new_fn⟩ =>
            Exists.intro τe (⟨h_e, (fun e_new h_e_new => .match_ (h_e_new_fn e_new h_e_new) h_e1 h_e2)⟩)
    | .recursor _ _ _ _ _ =>
      match h with
      | .recursor h_e h_e_zero h_e_succ =>
      match replacement h_e with
      | Exists.intro τe h_replacement =>
        match h_replacement with
        | ⟨h_e', h_e_new_fn⟩ =>
          Exists.intro τe (⟨h_e', (fun e_new h_e_new => .recursor (h_e_new_fn e_new h_e_new) h_e_zero h_e_succ)⟩)

theorem weakening (h : TyRule Γ e τ_e) (n : String) (τn : Ty) :
  TyRule (.extend Γ n τn) e τ_e := by
    sorry

theorem substitution
  (h_e1 : TyRule Γ e1 τ1)
  (h_e2 : TyRule (.extend Γ name τ1) e2 τ2) :
    TyRule Γ (subst e2 name e1) τ2 :=
      match h_e2 with
      | .zero => .zero
      | .succ ih => (substitution h_e1 ih).succ
      | .var (name := name') h' =>
        if h_eq : name = name' then
          let h_subst : subst (.var name') name e1 = e1 := if_pos h_eq.symm
          let h'_rw := h_eq ▸ h'
          let h_lookup_eval := if_pos rfl
          let h_some_eq := h_lookup_eval.symm.trans h'_rw
          let h_τ_eq : τ1 = τ2 := Option.some.inj (h_lookup_eval.symm.trans h'_rw)
          let h_e1_rw := h_τ_eq▸ h_e1
          h_subst.symm ▸ h_e1_rw
        else
          let h_subst : subst (.var name') name e1 = .var name' := if_neg (Ne.symm h_eq)
          let h_lookup_eval : lookup (.extend Γ name τ1) name' = lookup Γ name' := if_neg (Ne.symm h_eq)
          let h_lookup_final := h_lookup_eval.symm.trans h'
          let h_var : TyRule Γ (.var name') τ2 := .var h_lookup_final
        h_subst.symm ▸ h_var
      | .fn (name := name') (τ1 := τ_in) (e := e_body) (τ2 := τ_out) ih =>
        let h_subst: TyRule Γ (subst (.fn name' τ_in e_body) name e1) (τ_in.fn τ_out) :=
          if h_eq : name = name' then
            sorry
          else
            sorry
        h_subst
      | .app h_fn h_e2' => (substitution h_e1 h_fn).app (substitution h_e1 h_e2')
      | .inl ih => (substitution h_e1 ih).inl
      | .inr ih => (substitution h_e1 ih).inr
      | .match_ (name1 := name1) (name2 := name2) (τ1 := τ_s1) (τ2 := τ_s2) h_scrutinee h_e1_body h_e2_body =>
        let h_subst := substitution h_e1 h_scrutinee
        sorry
      | .recursor (e := e_inital) (e_zero := e_zero) (name_rec := name_rec) (name_pred := name_pred) (e_succ := e_succ)
        h_e h_e_zero h_e_succ =>
          let h_e_subst := substitution h_e1 h_e
          let h_e_zero_subst := substitution h_e1 h_e_zero
          let h_e_succ_subst :=
            if h_capture : name_pred = name ∨ name_rec = name then
              sorry
            else
              sorry
          h_e_subst.recursor h_e_zero_subst h_e_succ_subst

theorem preservation (h_e1 : TyRule (.empty) e1 τ) :
  ∀ e2, Reduce e1 e2 → TyRule (.empty) e2 τ :=
    fun _e2 h_reduce =>
      match h_reduce with
      | .beta (name := name) (v := v) (e := e_body) _h_v =>
        let ⟨_τe, ⟨h_redex, h_plug_fn⟩⟩ := replacement h_e1
        match h_redex with
        | .app h_fn h_arg =>
          match h_fn with
          | .fn h_body =>
            let h_subst := substitution h_arg h_body
            h_plug_fn (subst e_body name v) h_subst
      | .match_inl (v := v) (name1 := name1) (e1 := e1_body) _h_v =>
        let ⟨_τe, ⟨h_redex, h_plug_fn⟩⟩ := replacement h_e1
        match h_redex with
        | .match_ h_scrutinee h_body1 _h_body2 =>
          match h_scrutinee with
          | .inl h_v_tyrule =>
            let h_subst := substitution h_v_tyrule h_body1
            h_plug_fn (subst e1_body name1 v) h_subst
      | .match_inr (v := v) (name2 := name2) (e2 := e2_body) _h_v =>
        let ⟨_τe, ⟨h_redex, h_plug_fn⟩⟩ := replacement h_e1
        match h_redex with
        | .match_ h_scrutinee _h_body1 h_body2 =>
          match h_scrutinee with
          | .inr h_v_typing =>
            let h_subst := substitution h_v_typing h_body2
            h_plug_fn (subst e2_body name2 v) h_subst
      | .rec_zero (E := E) (e_zero := e_zero) =>
        let ⟨_τe, ⟨h_redex, h_plug_fn⟩⟩ := replacement h_e1
        match h_redex with
        | .recursor _h_e_nat h_e_zero _h_e_succ =>
            h_plug_fn e_zero h_e_zero
      | .rec_succ (v := v) (e_zero := e_zero) (name_pred := name_pred) (name_rec := name_rec) (e_succ := e_succ) _h_v =>
        let ⟨τe, ⟨h_redex, h_plug_fn⟩⟩ := replacement h_e1
        match h_redex with
        | .recursor h_e_nat h_e_zero h_e_succ =>
          match h_e_nat with
          | .succ h_v_typing =>
            let h_v_typing_w : TyRule (.extend .empty name_rec τe) v .nat :=
              weakening h_v_typing name_rec τe
            let h_subst1 : TyRule (.extend .empty name_rec τe) (subst e_succ name_pred v) τe :=
              substitution h_v_typing_w h_e_succ
            let h_rec_v : TyRule .empty (.recursor v e_zero name_pred name_rec e_succ) τe :=
                .recursor h_v_typing h_e_zero h_e_succ
            let h_subst2 : TyRule .empty (subst (subst e_succ name_pred v) name_rec (.recursor v e_zero name_pred name_rec e_succ)) τe :=
              substitution h_rec_v h_subst1
            h_plug_fn (subst (subst e_succ name_pred v) name_rec (.recursor v e_zero name_pred name_rec e_succ)) h_subst2


theorem canonical_forms (h_v : Value v) (h : TyRule .empty v τ) :
  match τ with
  | .nat => v = .zero ∨ ∃ v_1, v = .succ v_1
  | .fn τ1 _τ2 => ∃ name e, v = .fn name τ1 e
  | .sum _τ1 _τ2 => (∃ v_1, v = .inl v_1) ∨ (∃ v_2, v = .inr v_2) :=
    match v with
    | .zero =>
      match h with
      | .zero => Or.inl rfl
    | .succ _ =>
      match h with
      | .succ (e := e) h_e => Or.inr (Exists.intro e rfl)
    | .fn _ _ _ =>
      match h with
      | .fn (e := e) (name := name) h_e => Exists.intro name (Exists.intro e rfl)
    | .inl _ =>
      match h with
      | .inl (e := e) h_e => Or.inl (Exists.intro e rfl)
    | .inr _ =>
      match h with
      | .inr (e := e) h_e => Or.inr (Exists.intro e rfl)

theorem progress (h : TyRule (.empty) e1 τ) :
  Value e1 ∨ ∃ e2, Reduce e1 e2 :=
    match h with
    | .zero => Or.inl .zero
    | .succ h' =>
      match progress h' with
      | Or.inl h_value => Or.inl (.succ h_value)
      | Or.inr ⟨e2, reduce⟩ =>
        let h_succ_reduce := match reduce with
        | .beta (E := E) h_v => .beta h_v (E := .succ E)
        | .match_inl (E := E) h_v => .match_inl h_v (E := .succ E)
        | .match_inr (E := E) h_v => .match_inr h_v (E := .succ E)
        | .rec_zero (E := E) => .rec_zero (E := .succ E)
        | .rec_succ (E := E) h_v => .rec_succ h_v (E := .succ E)
        Or.inr (Exists.intro (.succ e2) h_succ_reduce)
    | .var h' => nomatch h'
    | .fn _h' => Or.inl .fn
    | .app (e1 := e_fn) (e2 := e_arg) h_fn h_e2 =>
      match progress h_fn, progress h_e2 with
      | Or.inl h_fn_value, Or.inl h_e2_value =>
        match canonical_forms h_fn_value h_fn with
        | Exists.intro name (Exists.intro e_body h_eq) =>
          Or.inr (
            Exists.intro
              (subst e_body name e_arg)
              (h_eq ▸ (.beta h_e2_value (E := .hole)))
          )
      | Or.inl h_fn_value, Or.inr h_e2_reduce =>
        match h_e2_reduce with
        | ⟨e_arg_new, h_reduce_arg⟩ =>
          let h_app_l_reduce : Reduce (e_fn.app e_arg) (e_fn.app e_arg_new) :=
            match h_reduce_arg with
            | .beta (E := E) h_v => .beta h_v (E := .app_l e_fn h_fn_value E)
            | .match_inl (E := E) h_v => .match_inl h_v (E := .app_l e_fn h_fn_value E)
            | .match_inr (E := E) h_v => .match_inr h_v (E := .app_l e_fn h_fn_value E)
            | .rec_zero (E := E) => .rec_zero (E := .app_l e_fn h_fn_value E)
            | .rec_succ (E := E) h_v => .rec_succ h_v (E := .app_l e_fn h_fn_value E)
          Or.inr (Exists.intro (e_fn.app e_arg_new) h_app_l_reduce)
      | Or.inr ⟨e_fn', h_reduce_fn⟩, _ =>
        let h_app_r_reduce : Reduce (e_fn.app e_arg) (e_fn'.app e_arg) :=
          match h_reduce_fn with
          | .beta (E := E) h_v => .beta h_v (E := .app_r E e_arg)
          | .match_inl (E := E) h_v => .match_inl h_v (E := .app_r E e_arg)
          | .match_inr (E := E) h_v => .match_inr h_v (E := .app_r E e_arg)
          | .rec_zero (E := E) => .rec_zero (E := .app_r E e_arg)
          | .rec_succ (E := E) h_v => .rec_succ h_v (E := .app_r E e_arg)
        Or.inr (Exists.intro (e_fn'.app e_arg) h_app_r_reduce)
    | .inr h' =>
      match progress h' with
      | Or.inl h_value => Or.inl (.inr h_value)
      | Or.inr ⟨e2, reduce⟩ =>
        let h_inr_reduce := match reduce with
        | .beta (E := E) h_v => .beta h_v (E := .inr E)
        | .match_inl (E := E) h_v => .match_inl h_v (E := .inr E)
        | .match_inr (E := E) h_v => .match_inr h_v (E := .inr E)
        | .rec_zero (E := E) => .rec_zero (E := .inr E)
        | .rec_succ (E := E) h_v => .rec_succ h_v (E := .inr E)
        Or.inr (Exists.intro (.inr e2) h_inr_reduce)
    | .inl h' => match progress h' with
      | Or.inl h_value => Or.inl (.inl h_value)
      | Or.inr ⟨e2, reduce⟩ =>
        let h_inr_reduce := match reduce with
        | .beta (E := E) h_v => .beta h_v (E := .inl E)
        | .match_inl (E := E) h_v => .match_inl h_v (E := .inl E)
        | .match_inr (E := E) h_v => .match_inr h_v (E := .inl E)
        | .rec_zero (E := E) => .rec_zero (E := .inl E)
        | .rec_succ (E := E) h_v => .rec_succ h_v (E := .inl E)
        Or.inr (Exists.intro (.inl e2) h_inr_reduce)
    | .match_ (e := e_scrutinee) (name1 := name1) (e1 := e1_body) (name2 := name2) (e2 := e2_body)
      h_scrutinee h_e1 h_e2 =>
        match progress h_scrutinee with
        | Or.inl h_value =>
          match canonical_forms h_value h_scrutinee with
          | Or.inl ⟨v_1, h_eq_inl⟩ =>
            match h_eq_inl ▸ h_value with
            | .inl h_v1 =>
              Or.inr (
                Exists.intro
                  (subst e1_body name1 v_1)
                  (h_eq_inl ▸ .match_inl h_v1 (E := .hole))
              )
          | Or.inr ⟨v_2, h_eq_inr⟩ =>
            match h_eq_inr ▸ h_value with
            | .inr h_v2 =>
              Or.inr (
                Exists.intro
                  (subst e2_body name2 v_2)
                  (h_eq_inr ▸ .match_inr h_v2 (E := .hole))
              )
        | Or.inr ⟨e_new, reduce⟩ =>
          let h_match_reduce := match reduce with
            | .beta (E := E) h_v => .beta h_v (E := .match_ E name1 e1_body name2 e2_body)
            | .match_inl (E := E) h_v => .match_inl h_v (E := .match_ E name1 e1_body name2 e2_body)
            | .match_inr (E := E) h_v => .match_inr h_v (E := .match_ E name1 e1_body name2 e2_body)
            | .rec_zero (E := E) => .rec_zero (E := .match_ E name1 e1_body name2 e2_body)
            | .rec_succ (E := E) h_v => .rec_succ h_v (E := .match_ E name1 e1_body name2 e2_body)
          Or.inr (
            Exists.intro
              (.match_ e_new name1 e1_body name2 e2_body)
              h_match_reduce
          )
    | .recursor (e := e_nat) (e_zero := e_zero) (name_pred := name_pred) (name_rec := name_rec) (e_succ := e_succ)
      h_e h_e_zero h_e_succ =>
      match progress h_e with
      | Or.inl h_value =>
        match canonical_forms h_value h_e with
        | Or.inl h_zero_eq =>
          Or.inr (
            Exists.intro
              e_zero
              (h_zero_eq ▸ .rec_zero (E := .hole))
          )
        | Or.inr ⟨v, h_succ_eq⟩ =>
          let h_v_val : Value v := match h_succ_eq ▸ h_value with | .succ h => h
          Or.inr (
            Exists.intro
              (subst (subst e_succ name_pred v) name_rec (.recursor v e_zero name_pred name_rec e_succ))
              (h_succ_eq ▸ .rec_succ h_v_val (E := .hole))
          )
      | Or.inr ⟨e_new, reduce⟩ =>
        let h_rec_reduce := match reduce with
          | .beta (E := E) h_v => .beta h_v (E := .recursor E e_zero name_pred name_rec e_succ)
          | .match_inl (E := E) h_v => .match_inl h_v (E := .recursor E e_zero name_pred name_rec e_succ)
          | .match_inr (E := E) h_v => .match_inr h_v (E := .recursor E e_zero name_pred name_rec e_succ)
          | .rec_zero (E := E) => .rec_zero (E := .recursor E e_zero name_pred name_rec e_succ)
          | .rec_succ (E := E) h_v => .rec_succ h_v (E := .recursor E e_zero name_pred name_rec e_succ)
        Or.inr (
          Exists.intro
            (.recursor e_new e_zero name_pred name_rec e_succ)
            h_rec_reduce
        )

theorem safety (h : TyRule (.empty) e1 τ) :
  (∀ e2, Reduce e1 e2 → TyRule (.empty) e2 τ) ∧
  (Value e1 ∨ ∃ e2, Reduce e1 e2) :=
    ⟨preservation h, progress h⟩

-- Exercises 18, 19

def add : Expr := (
  .fn "n" .nat (
    .fn "m" .nat (
      .recursor
        (.var "n")
        (.var "m")
        "pred"
        "result"
        (.succ (.var "result"))
    )
  )
)

def multiply : Expr := (
  .fn "n" .nat (
    .fn "m" .nat (
      .recursor
        (.var "n")
        (.zero)
        "pred"
        "result"
        (.app (.app add (.var "m")) (.var "result"))
    )
  )
)

-- Base: 0! = 1
-- Recursive: factorial(n) = n * factorial(n-1)
--   factorial(1) = (.succ .zero) * (.succ .zero)
def factorial : Expr := (
  .fn "n" .nat (
    .recursor
      (.var "n")
      (.succ .zero)
      "pred"
      "result"
      (.app (.app multiply (.succ (.var "pred"))) (.var "result"))
  )
)
