module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.Syntax

/-!
# Syntactic Commutation, Category, and Eliminator Substitution Laws (`sec_syn.tex`)

This module formalizes the index lemmas, weakening–substitution interaction laws, categorical
substitution laws, and `Nat`-eliminator motive identities from Section 2 of
Jason Z. S. Hu, *"Normalization by Evaluation with Substitutions as Operations"*
(`arXiv:2610.21131v1`), under standard Lean axioms.

## Main declarations

* `wkQN_lt`, `wkQN_eq`, `wkQN_gt`, `wkQN_shift_lt`, `wkQN_shift_eq`, `wkQN_shift_gt`:
  index action of iterated binder lifting on weakenings.
* `substQN_lt`, `substQN_eq`, `substQN_gt`: index action of iterated lifting on substitutions.
* `Exp.wk_wkQN_shift_subst_substQN`, `Exp.subst_subst`, `Exp.wk_subst`, `Exp.subst_wk`:
  commutation and associativity laws.
* `substComp_id_left`, `substComp_id_right`, `substComp_assoc`: categorical laws.
* `recStepMotiveSubst`: step-branch motive substitution for `elimN`.

## Source correspondence

* Index and commutation laws: `\label{lem:qn-index}` (`wkQN_lt`, `wkQN_eq`, `wkQN_gt`,
  `wkQN_shift_lt`, `wkQN_shift_eq`, `wkQN_shift_gt`), `\label{lem:qn-subst-index}`
  (`substQN_lt`, `substQN_eq`, `substQN_gt`), `\label{lem:wk-subst-comm}`
  (`Exp.wk_wkQN_shift_subst_substQN`), `\label{lem:subst-q-comp}` (`substQ_comp`),
  `\label{lem:subst-assoc}` (`Exp.subst_subst`), `\label{lem:q-wk-comm}` (`substQ_substWk`),
  `\label{lem:wk-subst-interact}` (`Exp.wk_subst`, `Exp.subst_wk`), `\label{lem:shift-ext}`
  (`substComp_shift_ext`), `\label{lem:ext-comp}` (`substComp_ext`), `\label{lem:q-ext}`
  (`Exp.subst_substQ_substSingle`), `\label{lem:q-ext-gen}` (`Exp.subst_substQ_ext_wk`),
  `\label{lem:subst-cat}` (`substComp_id_left`, `substComp_id_right`, `substComp_assoc`),
  `\label{lem:subst-ext-comm}` (`Exp.subst_ext_comm`), `\label{lem:subst-ext-eta}`
  (`subst_ext_eta`).

## Formalization Notes

* In `arXiv:2610.21131v1` (`sec_syn.tex:418, 424`, `\label{lem:qn-index}` items (2) and (b)),
  the boundary hypothesis `x = n` is omitted in the displayed equations `q^n(φ)(x) = φ(0) + x`
  and `q^n(⇑)(x) = x + 1` (whereas the proof at `sec_syn.tex:431, 438` and
  `\label{lem:qn-subst-index}`(2) at `sec_syn.tex:451` treat `x = n`). See
  `wkQN_eq_printed_counterexample`, `wkQN_eq`, and `wkQN_shift_eq`, as well as
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Index Action and Commutation Laws -/

/-- If `x < n`, then `q^n(φ)(x) = x`. -/
theorem wkQN_lt (n : ℕ) (φ : Wk) {x : ℕ} (h : x < n) : wkQN n φ x = x := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    cases x with
    | zero => rfl
    | succ x =>
      simp [ih (Nat.lt_of_succ_lt_succ h)]

/-- Action of `q^n(φ)` on indices `x ≥ n`: `q^n(φ)(x) = φ(x - n) + n`. -/
theorem wkQN_ge (n : ℕ) (φ : Wk) {x : ℕ} (h : n ≤ x) : wkQN n φ x = φ (x - n) + n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    cases x with
    | zero => omega
    | succ x =>
      have hnx : n ≤ x := Nat.le_of_succ_le_succ h
      simp [ih hnx, Nat.add_assoc]

/-- `q^n(φ)(n) = φ(0) + n`. -/
theorem wkQN_eq (n : ℕ) (φ : Wk) : wkQN n φ n = φ 0 + n := by
  simpa using wkQN_ge n φ (le_refl n)

/-- Witness showing that `q^n(φ)(x) = φ(0) + x` and `q^n(⇑)(x) = x + 1` do not hold for
arbitrary `x < n` (at `n = 1, x = 0, φ = ⇑`), confirming the boundary condition `x = n`. -/
theorem wkQN_eq_printed_counterexample :
    wkQN 1 wkShift 0 ≠ wkShift 0 + 0 ∧ wkQN 1 wkShift 0 ≠ 0 + 1 := by
  decide

/-- If `x > n`, then `q^n(φ)(x) = φ(x - n) + n`. -/
theorem wkQN_gt (n : ℕ) (φ : Wk) {x : ℕ} (h : n < x) : wkQN n φ x = φ (x - n) + n :=
  wkQN_ge n φ (Nat.le_of_lt h)

/-- If `x < n`, then `q^n(⇑)(x) = x`. -/
theorem wkQN_shift_lt (n : ℕ) {x : ℕ} (h : x < n) : wkQN n wkShift x = x :=
  wkQN_lt n wkShift h

/-- Action of `q^n(⇑)` on indices `x ≥ n`: `q^n(⇑)(x) = x + 1`. -/
theorem wkQN_shift_ge (n : ℕ) {x : ℕ} (h : n ≤ x) : wkQN n wkShift x = x + 1 := by
  rw [wkQN_ge n wkShift h, wkShift_apply]
  omega

/-- `q^n(⇑)(n) = n + 1`. -/
theorem wkQN_shift_eq (n : ℕ) : wkQN n wkShift n = n + 1 :=
  wkQN_shift_ge n (le_refl n)

/-- If `x > n`, then `q^n(⇑)(x) = x + 1`. -/
theorem wkQN_shift_gt (n : ℕ) {x : ℕ} (h : n < x) : wkQN n wkShift x = x + 1 :=
  wkQN_shift_ge n (Nat.le_of_lt h)

/-- Composition of `n`-fold shift with `q^n(⇑)` equals `(n+1)`-fold shift. -/
theorem wkComp_wkShiftN_wkQN_shift (n : ℕ) :
    wkComp (wkShiftN n) (wkQN n wkShift) = wkShiftN (n + 1) := by
  funext x
  have hge : n ≤ x + n := Nat.le_add_left n x
  simp [wkQN_shift_ge n hge, Nat.add_assoc]

/-- If `x < n`, then `q^n(σ)(x) = x`. -/
theorem substQN_lt (n : ℕ) (σ : Subst) {x : ℕ} (h : x < n) :
    substQN n σ x = Exp.var x := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    cases x with
    | zero => rfl
    | succ x =>
      simp [ih (Nat.lt_of_succ_lt_succ h)]

/-- Action of `q^n(σ)` on indices `x ≥ n`: `q^n(σ)(x) = σ(x - n)[⇑^n]`. -/
theorem substQN_ge (n : ℕ) (σ : Subst) {x : ℕ} (h : n ≤ x) :
    substQN n σ x = (σ (x - n)).wk (wkShiftN n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    cases x with
    | zero => omega
    | succ x =>
      have hnx : n ≤ x := Nat.le_of_succ_le_succ h
      simp [ih hnx, Exp.wk_wk]

/-- `q^n(σ)(n) = σ(0)[⇑^n]`. -/
theorem substQN_eq (n : ℕ) (σ : Subst) :
    substQN n σ n = (σ 0).wk (wkShiftN n) := by
  simpa using substQN_ge n σ (le_refl n)

/-- If `x > n`, then `q^n(σ)(x) = σ(x - n)[⇑^n]`. -/
theorem substQN_gt (n : ℕ) (σ : Subst) {x : ℕ} (h : n < x) :
    substQN n σ x = (σ (x - n)).wk (wkShiftN n) :=
  substQN_ge n σ (Nat.le_of_lt h)

/-- Generalized weakening–substitution commutation
`(t[q^n(⇑)])[q^{1+n}(σ)] = t[q^n(σ)][q^n(⇑)]`. -/
theorem Exp.wk_wkQN_shift_subst_substQN (t : Exp) (n : ℕ) (σ : Subst) :
    (t.wk (wkQN n wkShift)).subst (substQN (n + 1) σ) =
      (t.subst (substQN n σ)).wk (wkQN n wkShift) := by
  induction t generalizing n σ with
  | var x =>
    by_cases hlt : x < n
    · have hlt' : x < n + 1 := Nat.lt_succ_of_lt hlt
      rw [Exp.wk_var, wkQN_shift_lt n hlt, Exp.subst_var, substQN_lt (n + 1) σ hlt',
        Exp.subst_var, substQN_lt n σ hlt, Exp.wk_var, wkQN_shift_lt n hlt]
    · have hge : n ≤ x := Nat.le_of_not_lt hlt
      have hge' : n + 1 ≤ x + 1 := Nat.succ_le_succ hge
      rw [Exp.wk_var, wkQN_shift_ge n hge, Exp.subst_var, substQN_ge (n + 1) σ hge',
        Exp.subst_var, substQN_ge n σ hge, Exp.wk_wk, wkComp_wkShiftN_wkQN_shift]
      simp
  | ty i => rfl
  | nat => rfl
  | pi S T ihS ihT =>
    simp only [Exp.wk_pi, Exp.subst_pi]
    congr 1
    · exact ihS n σ
    · exact ihT (n + 1) σ
  | ze => rfl
  | su t iht =>
    simp only [Exp.wk_su, Exp.subst_su]
    congr 1
    exact iht n σ
  | elimN T z s t ihT ihz ihs iht =>
    simp only [Exp.wk_elimN, Exp.subst_elimN]
    congr 1
    · exact ihT (n + 1) σ
    · exact ihz n σ
    · exact ihs (n + 2) σ
    · exact iht n σ
  | lam t iht =>
    simp only [Exp.wk_lam, Exp.subst_lam]
    congr 1
    exact iht (n + 1) σ
  | app r s ihr ihs =>
    simp only [Exp.wk_app, Exp.subst_app]
    congr 1
    · exact ihr n σ
    · exact ihs n σ

/-- Single-shift commutation with lifted substitution: `(t[⇑])[q(σ)] = t[σ][⇑]`. -/
theorem Exp.wk_shift_subst_q (t : Exp) (σ : Subst) :
    (t.wk wkShift).subst (substQ σ) = (t.subst σ).wk wkShift :=
  t.wk_wkQN_shift_subst_substQN 0 σ

/-- `q(σ) ∘ q(τ) = q(σ ∘ τ)`. -/
theorem substQ_comp (σ τ : Subst) :
    substComp (substQ σ) (substQ τ) = substQ (substComp σ τ) := by
  funext x
  cases x with
  | zero => rfl
  | succ x =>
    simp [Exp.wk_shift_subst_q]

/-- Iterated `q^n` distributes over substitution composition. -/
theorem substQN_comp (n : ℕ) (σ τ : Subst) :
    substComp (substQN n σ) (substQN n τ) = substQN n (substComp σ τ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [substQ_comp, ih]

/-- `t[σ][τ] = t[σ ∘ τ]`. -/
theorem Exp.subst_subst (t : Exp) (σ τ : Subst) :
    (t.subst σ).subst τ = t.subst (substComp σ τ) := by
  induction t generalizing σ τ with
  | var x => rfl
  | ty i => rfl
  | nat => rfl
  | pi S T ihS ihT => simp [ihS, ihT, substQ_comp]
  | ze => rfl
  | su t iht => simp [iht]
  | elimN T z s t ihT ihz ihs iht => simp [ihT, ihz, ihs, iht, substQ_comp]
  | lam t iht => simp [iht, substQ_comp]
  | app r s ihr ihs => simp [ihr, ihs]

/-- Pointwise weakening of a substitution equals composition with `ι(φ)`. -/
theorem substWk_eq_substComp (σ : Subst) (φ : Wk) :
    substWk σ φ = substComp σ (wkToSubst φ) := by
  funext x
  exact (σ x).wk_eq_subst_wkToSubst φ

/-- `q(σ[φ]) = q(σ)[q(φ)]`. -/
theorem substQ_substWk (σ : Subst) (φ : Wk) :
    substQ (substWk σ φ) = substWk (substQ σ) (wkQ φ) := by
  rw [substWk_eq_substComp, ← substQ_comp, ← wkToSubst_q, ← substWk_eq_substComp]

/-- `(t[φ])[σ] = t[ι(φ) ∘ σ]`. -/
theorem Exp.wk_subst (t : Exp) (φ : Wk) (σ : Subst) :
    (t.wk φ).subst σ = t.subst (substComp (wkToSubst φ) σ) := by
  rw [t.wk_eq_subst_wkToSubst φ, t.subst_subst]

/-- `(t[σ])[φ] = t[σ[φ]]`. -/
theorem Exp.subst_wk (t : Exp) (σ : Subst) (φ : Wk) :
    (t.subst σ).wk φ = t.subst (substWk σ φ) := by
  rw [(t.subst σ).wk_eq_subst_wkToSubst φ, t.subst_subst, ← substWk_eq_substComp]

/-- `⇑ ∘ (σ, s/x) = σ`. -/
@[simp]
theorem substComp_shift_ext (σ : Subst) (s : Exp) :
    substComp (wkToSubst wkShift) (substExt σ s) = σ := by
  funext x
  rfl

/-- `(σ, s/x) ∘ τ = (σ ∘ τ, s[τ]/x)`. -/
theorem substComp_ext (σ τ : Subst) (s : Exp) :
    substComp (substExt σ s) τ = substExt (substComp σ τ) (s.subst τ) := by
  funext x
  cases x <;> rfl

/-- Decomposition of `q(σ)` as `(σ[⇑], x_0/x)`. -/
theorem substQ_eq_substExt (σ : Subst) :
    substQ σ = substExt (substWk σ wkShift) (Exp.var 0) := by
  funext x
  cases x <;> rfl

/-- Left identity `id ∘ σ = σ`. -/
@[simp]
theorem substComp_id_left (σ : Subst) : substComp substId σ = σ := rfl

/-- Right identity `σ ∘ id = σ`. -/
@[simp]
theorem substComp_id_right (σ : Subst) : substComp σ substId = σ := by
  funext x
  exact (σ x).subst_id

/-- Associativity `(σ ∘ τ) ∘ δ = σ ∘ (τ ∘ δ)`. -/
theorem substComp_assoc (σ τ δ : Subst) :
    substComp (substComp σ τ) δ = substComp σ (substComp τ δ) := by
  funext x
  exact (σ x).subst_subst τ δ

/-- Composition of a lifted substitution with a single substitution:
`q(σ) ∘ (id, s/x) = (σ, s/x)`. -/
@[simp]
theorem substComp_substQ_substSingle (σ : Subst) (s : Exp) :
    substComp (substQ σ) (substSingle s) = substExt σ s := by
  rw [substQ_eq_substExt, substSingle_def, substComp_ext, substWk_eq_substComp,
    substComp_assoc, substComp_shift_ext, substComp_id_right]
  rfl

/-- `t[q(σ)][id, s/x] = t[σ, s/x]`. -/
theorem Exp.subst_substQ_substSingle (t : Exp) (σ : Subst) (s : Exp) :
    (t.subst (substQ σ)).subst (substSingle s) = t.subst (substExt σ s) := by
  rw [t.subst_subst, substComp_substQ_substSingle]

/-- Composition of a lifted substitution with an extended weakening:
`q(σ) ∘ (φ, s/x) = (σ[φ], s/x)`. -/
theorem substComp_substQ_ext_wk (σ : Subst) (φ : Wk) (s : Exp) :
    substComp (substQ σ) (substExt (wkToSubst φ) s) = substExt (substWk σ φ) s := by
  rw [substQ_eq_substExt, substComp_ext, substWk_eq_substComp,
    substComp_assoc, substComp_shift_ext, ← substWk_eq_substComp]
  rfl

/-- `t[q(σ)][φ, s/x] = t[σ[φ], s/x]`. -/
theorem Exp.subst_substQ_ext_wk (t : Exp) (σ : Subst) (φ : Wk) (s : Exp) :
    (t.subst (substQ σ)).subst (substExt (wkToSubst φ) s) =
      t.subst (substExt (substWk σ φ) s) := by
  rw [t.subst_subst, substComp_substQ_ext_wk]

/-- More general composition `q(σ) ∘ (τ, s/x) = (σ ∘ τ, s/x)`. -/
@[simp]
theorem substComp_substQ_substExt (σ τ : Subst) (s : Exp) :
    substComp (substQ σ) (substExt τ s) = substExt (substComp σ τ) s := by
  rw [substQ_eq_substExt, substComp_ext, substWk_eq_substComp,
    substComp_assoc, substComp_shift_ext]
  rfl

/-- Applying `q(σ)` then `(τ, s/x)` to `t` equals applying `(σ ∘ τ, s/x)`. -/
theorem Exp.subst_substQ_substExt (t : Exp) (σ τ : Subst) (s : Exp) :
    (t.subst (substQ σ)).subst (substExt τ s) = t.subst (substExt (substComp σ τ) s) := by
  rw [t.subst_subst, substComp_substQ_substExt]

/-- `t[q(σ)][s[σ]/x] = t[s/x][σ]`. -/
theorem Exp.subst_ext_comm (t : Exp) (σ : Subst) (s : Exp) :
    (t.subst (substQ σ)).subst (substSingle (s.subst σ)) =
      (t.subst (substSingle s)).subst σ := by
  rw [t.subst_substQ_substSingle, t.subst_subst, substSingle_def, substComp_ext, substComp_id_left]

/-- Commutation of single substitution with weakening: `t[q(φ)][s[φ]/x] = t[s/x][φ]`. -/
theorem Exp.wk_substSingle_comm (t : Exp) (φ : Wk) (s : Exp) :
    (t.wk (wkQ φ)).subst (substSingle (s.wk φ)) = (t.subst (substSingle s)).wk φ := by
  rw [t.wk_eq_subst_wkToSubst (wkQ φ), s.wk_eq_subst_wkToSubst φ,
    (t.subst (substSingle s)).wk_eq_subst_wkToSubst φ, wkToSubst_q, t.subst_ext_comm]

/-- `σ = (⇑ ∘ σ, x_0[σ]/x)`. -/
theorem subst_ext_eta (σ : Subst) :
    σ = substExt (substComp (wkToSubst wkShift) σ) ((Exp.var 0).subst σ) := by
  funext x
  cases x <;> rfl

/-- `(⇑, x_0/x) = id`. -/
@[simp]
theorem substExt_shift_var_zero :
    substExt (wkToSubst wkShift) (Exp.var 0) = substId := by
  funext x
  cases x <;> rfl

/-- Applying `[⇑, x_0/x]` to `(t[q(⇑)])[x_0/x]` simplifies to `t`. -/
theorem Exp.wk_wkQ_shift_substSingle_var_zero (t : Exp) :
    (t.wk (wkQ wkShift)).subst (substSingle (Exp.var 0)) = t := by
  rw [t.wk_eq_subst_wkToSubst (wkQ wkShift), wkToSubst_q,
    t.subst_substQ_substSingle, substExt_shift_var_zero, t.subst_id]

/-! ## Auxiliary Substitution Identities for the `Nat` Eliminator -/

/-- The motive substitution `(⇑ ∘ ⇑, su(x_1)/x)` appearing in the step premise of `N-E`. -/
@[expose] def recStepMotiveSubst : Subst :=
  substExt (wkToSubst (wkComp wkShift wkShift)) (Exp.su (Exp.var 1))

/-- Definitional equation for `recStepMotiveSubst`. -/
theorem recStepMotiveSubst_def :
    recStepMotiveSubst = substExt (wkToSubst (wkComp wkShift wkShift)) (Exp.su (Exp.var 1)) :=
  rfl

/-- Commutation of `recStepMotiveSubst` with `q(σ)`:
`q(σ) ∘ (⇑ ∘ ⇑, su(x_1)/x) = (⇑ ∘ ⇑, su(x_1)/x) ∘ q^2(σ)`. -/
theorem substComp_substQ_recStepMotiveSubst (σ : Subst) :
    substComp (substQ σ) recStepMotiveSubst =
      substComp recStepMotiveSubst (substQ (substQ σ)) := by
  funext x
  cases x with
  | zero => rfl
  | succ x =>
    simp [recStepMotiveSubst_def, Exp.wk_subst, ← Exp.wk_eq_subst_wkToSubst, Exp.wk_wk]

/-- Expression-level commutation of `recStepMotiveSubst` with `q(σ)`. -/
theorem Exp.subst_substQ_recStepMotiveSubst (T : Exp) (σ : Subst) :
    (T.subst (substQ σ)).subst recStepMotiveSubst =
      (T.subst recStepMotiveSubst).subst (substQ (substQ σ)) := by
  rw [T.subst_subst, substComp_substQ_recStepMotiveSubst, ← T.subst_subst]

/-- Expression-level commutation of `recStepMotiveSubst` with `q(φ)`. -/
theorem Exp.wk_wkQ_recStepMotiveSubst (T : Exp) (φ : Wk) :
    (T.wk (wkQ φ)).subst recStepMotiveSubst =
      (T.subst recStepMotiveSubst).wk (wkQ (wkQ φ)) := by
  rw [T.wk_eq_subst_wkToSubst (wkQ φ), wkToSubst_q,
    T.subst_substQ_recStepMotiveSubst, ← wkToSubst_q, ← wkToSubst_q,
    ← (T.subst recStepMotiveSubst).wk_eq_subst_wkToSubst]

/-- Instantiating the step motive `T[⇑ ∘ ⇑, su(x_1)/x]` at `[t/x, e/y]` yields `T[su(t)/x]`. -/
theorem Exp.subst_recStepMotiveSubst_substDouble (T t e : Exp) :
    (T.subst recStepMotiveSubst).subst (substDouble t e) =
      T.subst (substSingle (Exp.su t)) := by
  rw [T.subst_subst]
  congr 1
  funext x
  cases x <;> rfl

/-- Commutation of double substitution `[t/x, e/y]` with `q^2(σ)`. -/
theorem Exp.subst_substQ_substQ_substDouble (s : Exp) (σ : Subst) (t e : Exp) :
    (s.subst (substQ (substQ σ))).subst (substDouble (t.subst σ) (e.subst σ)) =
      (s.subst (substDouble t e)).subst σ := by
  rw [s.subst_subst, s.subst_subst]
  congr 1
  funext x
  cases x with
  | zero => rfl
  | succ x =>
    cases x with
    | zero =>
      simp [substDouble_def]
    | succ x =>
      simp [substDouble_def, Exp.wk_subst]

/-- Commutation of double substitution `[t/x, e/y]` with `q^2(φ)`. -/
theorem Exp.wk_wkQ_wkQ_substDouble (s : Exp) (φ : Wk) (t e : Exp) :
    (s.wk (wkQ (wkQ φ))).subst (substDouble (t.wk φ) (e.wk φ)) =
      (s.subst (substDouble t e)).wk φ := by
  rw [s.wk_eq_subst_wkToSubst (wkQ (wkQ φ)), t.wk_eq_subst_wkToSubst φ,
    e.wk_eq_subst_wkToSubst φ, (s.subst (substDouble t e)).wk_eq_subst_wkToSubst φ,
    wkToSubst_q, wkToSubst_q, s.subst_substQ_substQ_substDouble]

end Papers.arxiv_2610_21131
