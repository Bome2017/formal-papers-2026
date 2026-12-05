module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.Rules

/-!
# Same-Motive `Rec-Cong` System and Untyped Parallel `β`-Reduction

This module defines the literal printed judgment system (`CtxWfSameMotive`, `TypingSameMotive`,
`SubtypingSameMotive`, `TermEqSameMotive`) where `Rec-Cong` restricts both sides to share the
identical syntactic motive `T`, together with free-variable tagging, motive erasure, and parallel
`β`-reduction used in `SameMotiveCounterexample.lean` for the erratum in `sec_rules.tex:322–329`.

## Main declarations

* `CtxWfSameMotive`, `TypingSameMotive`, `SubtypingSameMotive`, `TermEqSameMotive`: the literal
  printed judgment system where `Rec-Cong` requires identical syntactic motives on both sides.
* `hasFreeVar`, `wkPred`, `eraseMotives`, `eraseSubst`, `expSize`, `ParBeta`: syntactic motive
  erasure and parallel `β`-reduction infrastructure with Church–Rosser (`ParBeta.diamond`).

## Source correspondence

* Literal printed `Rec-Cong` rule variant: `sec_rules.tex:322–329`.

## Formalization Notes

* Supports `sameMotive_soundness_counterexample` in `SameMotiveCounterexample.lean`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Literal Same-Motive `Rec-Cong` Judgment System -/

mutual

/-- Context well-formedness in the literal judgment system where `Rec-Cong` restricts both sides
to share the identical syntactic motive `T`. -/
inductive CtxWfSameMotive : Ctx → Prop where
  /-- Empty context `⊢ ·`. -/
  | emp : CtxWfSameMotive []
  /-- Extended context `⊢ Γ, x : S` from `⊢ Γ` and `Γ ⊢ S : Ty_i`. -/
  | ext {Γ : Ctx} {S : Exp} {i : ℕ} :
      CtxWfSameMotive Γ → TypingSameMotive Γ S (.ty i) → CtxWfSameMotive (S :: Γ)

/-- Term typing in the literal judgment system where `Rec-Cong` restricts both sides to share the
identical syntactic motive `T`. -/
inductive TypingSameMotive : Ctx → Exp → Exp → Prop where
  /-- Universe formation `Γ ⊢ Ty_i : Ty_{i+1}`. -/
  | uWf {Γ : Ctx} (i : ℕ) : CtxWfSameMotive Γ → TypingSameMotive Γ (.ty i) (.ty (i + 1))
  /-- Natural-number type formation `Γ ⊢ Nat : Ty_0`. -/
  | nWf {Γ : Ctx} : CtxWfSameMotive Γ → TypingSameMotive Γ .nat (.ty 0)
  /-- Dependent product formation `Γ ⊢ Π(x:S). T : Ty_i`. -/
  | piWf {Γ : Ctx} {S T : Exp} {i : ℕ} :
      TypingSameMotive Γ S (.ty i) → TypingSameMotive (S :: Γ) T (.ty i) →
      TypingSameMotive Γ (.pi S T) (.ty i)
  /-- Variable typing `Γ ⊢ x_k : T`. -/
  | var {Γ : Ctx} {x : ℕ} {T : Exp} :
      CtxWfSameMotive Γ → CtxLookup x T Γ → TypingSameMotive Γ (.var x) T
  /-- Zero introduction `Γ ⊢ ze : Nat`. -/
  | zeI {Γ : Ctx} : CtxWfSameMotive Γ → TypingSameMotive Γ .ze .nat
  /-- Successor introduction `Γ ⊢ su(t) : Nat`. -/
  | suI {Γ : Ctx} {t : Exp} : TypingSameMotive Γ t .nat → TypingSameMotive Γ (.su t) .nat
  /-- Lambda introduction `Γ ⊢ λ x. t : Π(x:S). T`. -/
  | lamI {Γ : Ctx} {S t T : Exp} {i : ℕ} :
      TypingSameMotive Γ S (.ty i) → TypingSameMotive (S :: Γ) t T →
      TypingSameMotive Γ (.lam t) (.pi S T)
  /-- Application `Γ ⊢ r s : T[s/x]`. -/
  | lamE {Γ : Ctx} {S T r s : Exp} {i : ℕ} :
      TypingSameMotive Γ S (.ty i) → TypingSameMotive (S :: Γ) T (.ty i) →
      TypingSameMotive Γ r (.pi S T) → TypingSameMotive Γ s S →
      TypingSameMotive Γ (.app r s) (T.subst (substSingle s))
  /-- Natural-number recursion `Γ ⊢ elim_N(x.T, z, x y.s, t) : T[t/x]`. -/
  | nE {Γ : Ctx} {T z s t : Exp} {i : ℕ} :
      TypingSameMotive (.nat :: Γ) T (.ty i) → TypingSameMotive Γ z (T.subst (substSingle .ze)) →
      TypingSameMotive (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) →
      TypingSameMotive Γ t .nat → TypingSameMotive Γ (.elimN T z s t) (T.subst (substSingle t))
  /-- Subtyping subsumption `Γ ⊢ t : T`. -/
  | subsump {Γ : Ctx} {t S T : Exp} {i : ℕ} :
      TypingSameMotive Γ T (.ty i) → TypingSameMotive Γ t S → SubtypingSameMotive Γ S T →
      TypingSameMotive Γ t T

/-- Subtyping in the literal judgment system where `Rec-Cong` restricts both sides to share the
identical syntactic motive `T`. -/
inductive SubtypingSameMotive : Ctx → Exp → Exp → Prop where
  /-- Universe cumulativity `Γ ⊢ Ty_i ≲ Ty_j` for `i ≤ j`. -/
  | subUniv {Γ : Ctx} {i j : ℕ} :
      CtxWfSameMotive Γ → i ≤ j → SubtypingSameMotive Γ (.ty i) (.ty j)
  /-- Transitivity of subtyping. -/
  | subTrans {Γ : Ctx} {S T U : Exp} :
      SubtypingSameMotive Γ S T → SubtypingSameMotive Γ T U → SubtypingSameMotive Γ S U
  /-- Subtyping from type equality. -/
  | subEq {Γ : Ctx} {S T : Exp} {i : ℕ} :
      TypingSameMotive Γ T (.ty i) → TermEqSameMotive Γ S T (.ty i) → SubtypingSameMotive Γ S T
  /-- Covariant-invariant `Π`-type subtyping. -/
  | subPi {Γ : Ctx} {S S' T T' : Exp} {i : ℕ} :
      TypingSameMotive Γ S (.ty i) → TypingSameMotive Γ S' (.ty i) →
      TermEqSameMotive Γ S S' (.ty i) → TypingSameMotive (S :: Γ) T (.ty i) →
      TypingSameMotive (S' :: Γ) T' (.ty i) → SubtypingSameMotive (S :: Γ) T T' →
      SubtypingSameMotive Γ (.pi S T) (.pi S' T')

/-- Judgmental term equality in the literal judgment system where `recCong` restricts both sides
to share the identical syntactic motive `T`. -/
inductive TermEqSameMotive : Ctx → Exp → Exp → Exp → Prop where
  /-- Symmetry of term equality. -/
  | tmSym {Γ : Ctx} {t t' T : Exp} : TermEqSameMotive Γ t t' T → TermEqSameMotive Γ t' t T
  /-- Transitivity of term equality. -/
  | tmTrans {Γ : Ctx} {t t' t'' T : Exp} :
      TermEqSameMotive Γ t t' T → TermEqSameMotive Γ t' t'' T → TermEqSameMotive Γ t t'' T
  /-- Subtyping subsumption for term equality. -/
  | tmSubsump {Γ : Ctx} {t t' S T : Exp} {i : ℕ} :
      TypingSameMotive Γ T (.ty i) → TermEqSameMotive Γ t t' S → SubtypingSameMotive Γ S T →
      TermEqSameMotive Γ t t' T
  /-- Variable congruence. -/
  | varCong {Γ : Ctx} {x : ℕ} {T : Exp} :
      CtxWfSameMotive Γ → CtxLookup x T Γ → TermEqSameMotive Γ (.var x) (.var x) T
  /-- Universe congruence. -/
  | uCong {Γ : Ctx} (i : ℕ) : CtxWfSameMotive Γ → TermEqSameMotive Γ (.ty i) (.ty i) (.ty (i + 1))
  /-- Natural-number type congruence. -/
  | nCong {Γ : Ctx} : CtxWfSameMotive Γ → TermEqSameMotive Γ .nat .nat (.ty 0)
  /-- Dependent product congruence. -/
  | piCong {Γ : Ctx} {S S' T T' : Exp} {i : ℕ} :
      TermEqSameMotive Γ S S' (.ty i) → TermEqSameMotive (S :: Γ) T T' (.ty i) →
      TermEqSameMotive Γ (.pi S T) (.pi S' T') (.ty i)
  /-- Zero congruence. -/
  | zeCong {Γ : Ctx} : CtxWfSameMotive Γ → TermEqSameMotive Γ .ze .ze .nat
  /-- Successor congruence. -/
  | suCong {Γ : Ctx} {t t' : Exp} :
      TermEqSameMotive Γ t t' .nat → TermEqSameMotive Γ (.su t) (.su t') .nat
  /-- Lambda congruence. -/
  | lamCong {Γ : Ctx} {S t t' T : Exp} {i : ℕ} :
      TypingSameMotive Γ S (.ty i) → TermEqSameMotive (S :: Γ) t t' T →
      TermEqSameMotive Γ (.lam t) (.lam t') (.pi S T)
  /-- Application congruence. -/
  | appCong {Γ : Ctx} {S T r r' s s' : Exp} :
      TermEqSameMotive Γ r r' (.pi S T) → TermEqSameMotive Γ s s' S →
      TermEqSameMotive Γ (.app r s) (.app r' s') (T.subst (substSingle s))
  /-- Literal printed `Rec-Cong` requiring identical syntactic motives `T` on both sides. -/
  | recCong {Γ : Ctx} {T z z' s s' t t' : Exp} {i : ℕ} :
      TermEqSameMotive (.nat :: Γ) T T (.ty i) →
      TermEqSameMotive Γ z z' (T.subst (substSingle .ze)) →
      TermEqSameMotive (T :: .nat :: Γ) s s' (T.subst recStepMotiveSubst) →
      TermEqSameMotive Γ t t' .nat →
      TermEqSameMotive Γ (.elimN T z s t) (.elimN T z' s' t') (T.subst (substSingle t))
  /-- Function `Π-β` equality. -/
  | piBeta {Γ : Ctx} {S T t s : Exp} {i : ℕ} :
      TypingSameMotive Γ S (.ty i) → TypingSameMotive (S :: Γ) T (.ty i) →
      TypingSameMotive (S :: Γ) t T → TypingSameMotive Γ s S →
      TermEqSameMotive Γ (.app (.lam t) s) (t.subst (substSingle s)) (T.subst (substSingle s))
  /-- Zero `N-β-Ze` equality. -/
  | nBetaZe {Γ : Ctx} {T z s : Exp} {i : ℕ} :
      TypingSameMotive (.nat :: Γ) T (.ty i) → TypingSameMotive Γ z (T.subst (substSingle .ze)) →
      TypingSameMotive (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) →
      TermEqSameMotive Γ (.elimN T z s .ze) z (T.subst (substSingle .ze))
  /-- Successor `N-β-Su` equality. -/
  | nBetaSu {Γ : Ctx} {T z s t : Exp} {i : ℕ} :
      TypingSameMotive (.nat :: Γ) T (.ty i) → TypingSameMotive Γ z (T.subst (substSingle .ze)) →
      TypingSameMotive (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) →
      TypingSameMotive Γ t .nat →
      TermEqSameMotive Γ (.elimN T z s (.su t))
        (s.subst (substDouble t (.elimN T z s t))) (T.subst (substSingle (.su t)))
  /-- Function `Π-η` equality. -/
  | piEta {Γ : Ctx} {S T t : Exp} {i : ℕ} :
      TypingSameMotive Γ S (.ty i) → TypingSameMotive (S :: Γ) T (.ty i) →
      TypingSameMotive Γ t (.pi S T) →
      TermEqSameMotive Γ t (.lam (.app (t.wk wkShift) (.var 0))) (.pi S T)

end

/-! ## Free-Variable Tagging, Motive Erasure, and Parallel `β`-Reduction -/

/-- Decides whether de Bruijn index `k` occurs free in expression `e`. -/
@[expose] def hasFreeVar : ℕ → Exp → Bool
  | k, .var x => decide (x = k)
  | _, .ty _ | _, .nat | _, .ze => false
  | k, .pi S T => hasFreeVar k S || hasFreeVar (k + 1) T
  | k, .su t => hasFreeVar k t
  | k, .elimN T z s t =>
      hasFreeVar (k + 1) T || hasFreeVar k z || hasFreeVar (k + 2) s || hasFreeVar k t
  | k, .lam t => hasFreeVar (k + 1) t
  | k, .app r s => hasFreeVar k r || hasFreeVar k s

@[simp] theorem hasFreeVar_var (k x : ℕ) : hasFreeVar k (.var x) = decide (x = k) := rfl
@[simp] theorem hasFreeVar_ty (k i : ℕ) : hasFreeVar k (.ty i) = false := rfl
@[simp] theorem hasFreeVar_nat (k : ℕ) : hasFreeVar k .nat = false := rfl
@[simp] theorem hasFreeVar_ze (k : ℕ) : hasFreeVar k .ze = false := rfl
@[simp] theorem hasFreeVar_pi (k : ℕ) (S T : Exp) :
    hasFreeVar k (.pi S T) = (hasFreeVar k S || hasFreeVar (k + 1) T) := rfl
@[simp] theorem hasFreeVar_su (k : ℕ) (t : Exp) :
    hasFreeVar k (.su t) = hasFreeVar k t := rfl
@[simp] theorem hasFreeVar_elimN (k : ℕ) (T z s t : Exp) :
    hasFreeVar k (.elimN T z s t) =
      (hasFreeVar (k + 1) T || hasFreeVar k z || hasFreeVar (k + 2) s || hasFreeVar k t) := rfl
@[simp] theorem hasFreeVar_lam (k : ℕ) (t : Exp) :
    hasFreeVar k (.lam t) = hasFreeVar (k + 1) t := rfl
@[simp] theorem hasFreeVar_app (k : ℕ) (r s : Exp) :
    hasFreeVar k (.app r s) = (hasFreeVar k r || hasFreeVar k s) := rfl

/-- Lifted weakening `q^n(φ)` preserves occurrences of bound variables `k < n`. -/
theorem hasFreeVar_wk_wkQN {e : Exp} {n k : ℕ} (φ : Wk) (hk : k < n) :
    hasFreeVar k (e.wk (wkQN n φ)) = hasFreeVar k e := by
  induction e generalizing n k with
  | var x =>
    by_cases hx : x < n
    · simp [wkQN_lt n φ hx]
    · have hge : n ≤ x := Nat.le_of_not_lt hx
      simp [wkQN_ge n φ hge, show φ (x - n) + n ≠ k by omega, show x ≠ k by omega]
  | ty _ | nat | ze => rfl
  | pi _ _ ihS ihT => simp [ihS hk, ← wkQN_succ, ihT (Nat.succ_lt_succ hk)]
  | su _ iht => simp [iht hk]
  | elimN _ _ _ _ ihT ihz ihs iht =>
    simp only [Exp.wk_elimN, hasFreeVar_elimN, ihz hk, iht hk]
    rw [← wkQN_succ n φ, ihT (Nat.succ_lt_succ hk),
      ← wkQN_succ (n + 1) φ, ihs (Nat.add_lt_add_right hk 2)]
  | lam _ iht => simp [← wkQN_succ, iht (Nat.succ_lt_succ hk)]
  | app _ _ ihr ihs => simp [ihr hk, ihs hk]

/-- Shifting a block of `n` indices above `m` leaves indices `m ≤ k < m + n` free-variable-free. -/
theorem hasFreeVar_wk_wkQN_shiftN_false {e : Exp} {m n k : ℕ}
    (hmk : m ≤ k) (hkn : k < m + n) : hasFreeVar k (e.wk (wkQN m (wkShiftN n))) = false := by
  induction e generalizing m k with
  | var x =>
    by_cases hx : x < m
    · simp [wkQN_lt m (wkShiftN n) hx, show x ≠ k by omega]
    · simp [wkQN_ge m (wkShiftN n) (Nat.le_of_not_lt hx),
        show x - m + n + m ≠ k by omega]
  | ty _ | nat | ze => rfl
  | pi _ _ ihS ihT =>
    simp [ihS hmk hkn, ← wkQN_succ, ihT (Nat.succ_le_succ hmk) (by omega)]
  | su _ iht => simp [iht hmk hkn]
  | elimN _ _ _ _ ihT ihz ihs iht =>
    simp only [Exp.wk_elimN, hasFreeVar_elimN, ihz hmk hkn, iht hmk hkn]
    rw [← wkQN_succ m (wkShiftN n), ihT (Nat.succ_le_succ hmk) (by omega),
      ← wkQN_succ (m + 1) (wkShiftN n), ihs (by omega) (by omega)]; rfl
  | lam _ iht => simp [← wkQN_succ, iht (Nat.succ_le_succ hmk) (by omega)]
  | app _ _ ihr ihs => simp [ihr hmk hkn, ihs hmk hkn]

private theorem hasFreeVar_subst_substQN {e : Exp} {n k : ℕ} (σ : Subst) (hk : k < n) :
    hasFreeVar k (e.subst (substQN n σ)) = hasFreeVar k e := by
  induction e generalizing n k with
  | var x =>
    by_cases hx : x < n
    · simp [substQN_lt n σ hx]
    · simpa [substQN_ge n σ (Nat.le_of_not_lt hx), show x ≠ k by omega] using
        hasFreeVar_wk_wkQN_shiftN_false (e := σ (x - n)) (Nat.zero_le k) (by omega)
  | ty _ | nat | ze => rfl
  | pi _ _ ihS ihT => simp [ihS hk, ← substQN_succ, ihT (Nat.succ_lt_succ hk)]
  | su _ iht => simp [iht hk]
  | elimN _ _ _ _ ihT ihz ihs iht =>
    simp only [Exp.subst_elimN, hasFreeVar_elimN, ihz hk, iht hk]
    rw [← substQN_succ n σ, ihT (Nat.succ_lt_succ hk),
      ← substQN_succ (n + 1) σ, ihs (Nat.add_lt_add_right hk 2)]
  | lam _ iht => simp [← substQN_succ, iht (Nat.succ_lt_succ hk)]
  | app _ _ ihr ihs => simp [ihr hk, ihs hk]

private theorem wkQ_congr_ne {k : ℕ} {φ ψ : Wk} (h : ∀ x, x ≠ k → φ x = ψ x) :
    ∀ y, y ≠ k + 1 → wkQ φ y = wkQ ψ y
  | 0, _ => rfl
  | x + 1, hy => congrArg (· + 1) (h x (fun hx => hy (by omega)))

private theorem wk_congr_of_not_hasFreeVar {e : Exp} {k : ℕ} {φ ψ : Wk}
    (he : hasFreeVar k e = false) (hφψ : ∀ x, x ≠ k → φ x = ψ x) : e.wk φ = e.wk ψ := by
  induction e generalizing k φ ψ with
  | var x => exact congrArg Exp.var (hφψ x (by simpa using he))
  | ty _ | nat | ze => rfl
  | pi _ _ ihS ihT =>
    simp only [hasFreeVar_pi, Bool.or_eq_false_iff] at he
    simp [ihS he.1 hφψ, ihT he.2 (wkQ_congr_ne hφψ)]
  | su _ iht => exact congrArg Exp.su (iht he hφψ)
  | lam _ iht => exact congrArg Exp.lam (iht he (wkQ_congr_ne hφψ))
  | app _ _ ihr ihs =>
    simp only [hasFreeVar_app, Bool.or_eq_false_iff] at he; simp [ihr he.1 hφψ, ihs he.2 hφψ]
  | elimN _ _ _ _ ihT ihz ihs iht =>
    simp only [hasFreeVar_elimN, Bool.or_eq_false_iff] at he
    simp [ihT he.1.1.1 (wkQ_congr_ne hφψ), ihz he.1.1.2 hφψ,
      ihs he.1.2 (wkQ_congr_ne (wkQ_congr_ne hφψ)), iht he.2 hφψ]

/-- Predecessor renaming collapsing indices `x + 1 ↦ x` and fixing `0`. -/
@[expose] def wkPred : Wk | 0 => 0 | x + 1 => x

/-- Left-shift `wkShift` is injective on expressions. -/
theorem exp_wk_shift_inj {e₁ e₂ : Exp} (h : e₁.wk wkShift = e₂.wk wkShift) : e₁ = e₂ := by
  have hcomp : wkComp wkShift wkPred = wkId := by funext x; rfl
  simpa [Exp.wk_wk, hcomp] using congrArg (·.wk wkPred) h

/-- Unshifting and re-shifting an expression with no free variable `0` recovers the expression. -/
theorem wk_wkPred_wkShift {r : Exp} (hr : hasFreeVar 0 r = false) :
    (r.wk wkPred).wk wkShift = r :=
  (r.wk_wk wkPred wkShift).trans <|
    (wk_congr_of_not_hasFreeVar (φ := wkComp wkPred wkShift) (ψ := wkId) hr
      (fun | 0, h => absurd rfl h | _ + 1, _ => rfl)).trans r.wk_id

/-- Motive erasure replacing every `elim_N` motive by `.var 0` (when `0` occurs free) or `.nat`,
matching same-motive `Rec-Cong` conversion. -/
@[expose] def eraseMotives : Exp → Exp
  | .var x => .var x | .ty i => .ty i | .nat => .nat | .ze => .ze
  | .pi S T => .pi (eraseMotives S) (eraseMotives T)
  | .su t => .su (eraseMotives t) | .lam t => .lam (eraseMotives t)
  | .elimN T z s t =>
      .elimN (if hasFreeVar 0 T then .var 0 else .nat)
        (eraseMotives z) (eraseMotives s) (eraseMotives t)
  | .app r s => .app (eraseMotives r) (eraseMotives s)

@[simp] theorem eraseMotives_var (x : ℕ) : eraseMotives (.var x) = .var x := rfl
@[simp] theorem eraseMotives_ty (i : ℕ) : eraseMotives (.ty i) = .ty i := rfl
@[simp] theorem eraseMotives_nat : eraseMotives .nat = .nat := rfl
@[simp] theorem eraseMotives_ze : eraseMotives .ze = .ze := rfl
@[simp] theorem eraseMotives_pi (S T : Exp) :
    eraseMotives (.pi S T) = .pi (eraseMotives S) (eraseMotives T) := rfl
@[simp] theorem eraseMotives_su (t : Exp) : eraseMotives (.su t) = .su (eraseMotives t) := rfl
@[simp] theorem eraseMotives_lam (t : Exp) : eraseMotives (.lam t) = .lam (eraseMotives t) := rfl
@[simp] theorem eraseMotives_elimN (T z s t : Exp) :
    eraseMotives (.elimN T z s t) =
      .elimN (if hasFreeVar 0 T then .var 0 else .nat)
        (eraseMotives z) (eraseMotives s) (eraseMotives t) := rfl
@[simp] theorem eraseMotives_app (r s : Exp) :
    eraseMotives (.app r s) = .app (eraseMotives r) (eraseMotives s) := rfl

/-- Pointwise motive erasure on a substitution. -/
@[expose] def eraseSubst (σ : Subst) : Subst := fun x => eraseMotives (σ x)

/-- Motive erasure commutes with arbitrary weakenings. -/
theorem eraseMotives_wk (e : Exp) (φ : Wk) :
    eraseMotives (e.wk φ) = (eraseMotives e).wk φ := by
  induction e generalizing φ with
  | var _ | ty _ | nat | ze => rfl
  | pi _ _ ihS ihT => simp [ihS, ihT]
  | su _ iht | lam _ iht => simp [iht]
  | app _ _ ihr ihs => simp [ihr, ihs]
  | elimN T _ _ _ _ ihz ihs iht =>
    have hfv : hasFreeVar 0 (T.wk (wkQ φ)) = hasFreeVar 0 T :=
      hasFreeVar_wk_wkQN (e := T) (n := 1) φ Nat.zero_lt_one
    cases h : hasFreeVar 0 T <;> simp [hfv, h, ihz, ihs, iht]

private theorem eraseSubst_substQ (σ : Subst) :
    eraseSubst (substQ σ) = substQ (eraseSubst σ) := by
  funext x; cases x with | zero => rfl | succ x => exact eraseMotives_wk (σ x) wkShift

/-- Motive erasure commutes with arbitrary substitutions. -/
theorem eraseMotives_subst (e : Exp) (σ : Subst) :
    eraseMotives (e.subst σ) = (eraseMotives e).subst (eraseSubst σ) := by
  induction e generalizing σ with
  | var _ | ty _ | nat | ze => rfl
  | pi _ _ ihS ihT => simp [ihS, ihT, eraseSubst_substQ]
  | su _ iht => simp [iht]
  | lam _ iht => simp [iht, eraseSubst_substQ]
  | app _ _ ihr ihs => simp [ihr, ihs]
  | elimN T _ _ _ _ ihz ihs iht =>
    have hfv : hasFreeVar 0 (T.subst (substQ σ)) = hasFreeVar 0 T :=
      hasFreeVar_subst_substQN (e := T) (n := 1) σ Nat.zero_lt_one
    cases h : hasFreeVar 0 T <;> simp [hfv, h, ihz, ihs, iht, eraseSubst_substQ]

/-- Motive erasure on a single substitution. -/
theorem eraseSubst_substSingle (a : Exp) :
    eraseSubst (substSingle a) = substSingle (eraseMotives a) := by funext x; cases x <;> rfl

/-- Motive erasure on a double substitution. -/
theorem eraseSubst_substDouble (a b : Exp) :
    eraseSubst (substDouble a b) = substDouble (eraseMotives a) (eraseMotives b) := by
  funext x; rcases x with _ | _ | x <;> rfl

/-- Structural AST size of an expression, invariant under weakening. -/
@[expose] def expSize : Exp → ℕ
  | .var _ | .ty _ | .nat | .ze => 1
  | .pi S T | .app S T => 1 + expSize S + expSize T
  | .su t | .lam t => 1 + expSize t
  | .elimN T z s t => 1 + expSize T + expSize z + expSize s + expSize t

@[simp] theorem expSize_var (x : ℕ) : expSize (.var x) = 1 := rfl
@[simp] theorem expSize_ty (i : ℕ) : expSize (.ty i) = 1 := rfl
@[simp] theorem expSize_nat : expSize .nat = 1 := rfl
@[simp] theorem expSize_ze : expSize .ze = 1 := rfl
@[simp] theorem expSize_pi (S T : Exp) :
    expSize (.pi S T) = 1 + expSize S + expSize T := rfl
@[simp] theorem expSize_app (r s : Exp) :
    expSize (.app r s) = 1 + expSize r + expSize s := rfl
@[simp] theorem expSize_su (t : Exp) : expSize (.su t) = 1 + expSize t := rfl
@[simp] theorem expSize_lam (t : Exp) : expSize (.lam t) = 1 + expSize t := rfl
@[simp] theorem expSize_elimN (T z s t : Exp) :
    expSize (.elimN T z s t) = 1 + expSize T + expSize z + expSize s + expSize t := rfl

/-- Weakening preserves AST size `expSize`. -/
theorem expSize_wk (e : Exp) (φ : Wk) : expSize (e.wk φ) = expSize e := by
  induction e generalizing φ <;> simp [*]

/-- Shifting commutes with lifted weakenings `q(φ)`. -/
theorem wkComp_shift_wkQ (φ : Wk) : wkComp wkShift (wkQ φ) = wkComp φ wkShift := by
  funext x; rfl

/-- Single substitution cancels a leading `wkShift`. -/
theorem wk_shift_substSingle (f a : Exp) : (f.wk wkShift).subst (substSingle a) = f := by
  have h : substComp (wkToSubst wkShift) (substSingle a) = substId := by funext x; rfl
  rw [f.wk_subst, h, f.subst_id]

/-- Untyped parallel `β`-reduction on `Exp` covering `Π-β`, `N-β-Ze`, and `N-β-Su`. -/
inductive ParBeta : Exp → Exp → Prop where
  /-- Reflexivity on variables. -/
  | var (x : ℕ) : ParBeta (.var x) (.var x)
  /-- Reflexivity on universes. -/
  | ty (i : ℕ) : ParBeta (.ty i) (.ty i)
  /-- Reflexivity on `Nat`. -/
  | nat : ParBeta .nat .nat
  /-- Reflexivity on `ze`. -/
  | ze : ParBeta .ze .ze
  /-- Congruence for `Π`-types. -/
  | pi {S S' T T'} : ParBeta S S' → ParBeta T T' → ParBeta (.pi S T) (.pi S' T')
  /-- Congruence for `su`. -/
  | su {t t'} : ParBeta t t' → ParBeta (.su t) (.su t')
  /-- Congruence for `elim_N`. -/
  | elimN {T T' z z' s s' t t'} :
      ParBeta T T' → ParBeta z z' → ParBeta s s' → ParBeta t t' →
      ParBeta (.elimN T z s t) (.elimN T' z' s' t')
  /-- Congruence for `λ`. -/
  | lam {t t'} : ParBeta t t' → ParBeta (.lam t) (.lam t')
  /-- Congruence for application. -/
  | app {r r' s s'} : ParBeta r r' → ParBeta s s' → ParBeta (.app r s) (.app r' s')
  /-- Parallel `Π-β` contraction. -/
  | beta {b b' a a'} :
      ParBeta b b' → ParBeta a a' → ParBeta (.app (.lam b) a) (b'.subst (substSingle a'))
  /-- Parallel `N-β-Ze` contraction. -/
  | nBetaZe {T z z' s} : ParBeta z z' → ParBeta (.elimN T z s .ze) z'
  /-- Parallel `N-β-Su` contraction. -/
  | nBetaSu {T T' z z' s s' u u'} :
      ParBeta T T' → ParBeta z z' → ParBeta s s' → ParBeta u u' →
      ParBeta (.elimN T z s (.su u)) (s'.subst (substDouble u' (.elimN T' z' s' u')))

/-- Reflexivity of parallel `β`-reduction. -/
theorem ParBeta.refl : ∀ e : Exp, ParBeta e e
  | .var x => .var x | .ty i => .ty i | .nat => .nat | .ze => .ze
  | .pi S T => .pi (.refl S) (.refl T) | .su t => .su (.refl t) | .lam t => .lam (.refl t)
  | .elimN T z s t => .elimN (.refl T) (.refl z) (.refl s) (.refl t)
  | .app r s => .app (.refl r) (.refl s)

/-- Weakening preserves parallel `β`-reduction. -/
theorem ParBeta.wk {a b : Exp} (h : ParBeta a b) (φ : Wk) :
    ParBeta (a.wk φ) (b.wk φ) := by
  induction h generalizing φ with
  | var x => exact .var (φ x) | ty i => exact .ty i | nat => exact .nat | ze => exact .ze
  | pi _ _ ihS ihT => exact .pi (ihS φ) (ihT (wkQ φ))
  | su _ iht => exact .su (iht φ) | lam _ iht => exact .lam (iht (wkQ φ))
  | elimN _ _ _ _ ihT ihz ihs iht =>
    exact .elimN (ihT (wkQ φ)) (ihz φ) (ihs (wkQ (wkQ φ))) (iht φ)
  | app _ _ ihr ihs => exact .app (ihr φ) (ihs φ)
  | @beta _ b' _ a' _ _ ihb iha =>
    rw [← b'.wk_substSingle_comm φ a']; exact .beta (ihb (wkQ φ)) (iha φ)
  | nBetaZe _ ihz => exact .nBetaZe (ihz φ)
  | @nBetaSu _ T' _ z' _ s' _ u' _ _ _ _ ihT ihz ihs ihu =>
    rw [← s'.wk_wkQ_wkQ_substDouble φ u' (.elimN T' z' s' u')]
    exact .nBetaSu (ihT (wkQ φ)) (ihz φ) (ihs (wkQ (wkQ φ))) (ihu φ)

private theorem parBeta_substQ {σ τ : Subst} (h : ∀ x, ParBeta (σ x) (τ x)) :
    ∀ x, ParBeta (substQ σ x) (substQ τ x)
  | 0 => .var 0 | x + 1 => (h x).wk wkShift

/-- Pointwise parallel `β`-reduction on substitutions lifts to arbitrary expressions. -/
theorem ParBeta.subst {a b : Exp} (h : ParBeta a b) {σ τ : Subst}
    (hστ : ∀ x, ParBeta (σ x) (τ x)) : ParBeta (a.subst σ) (b.subst τ) := by
  induction h generalizing σ τ with
  | var x => exact hστ x | ty i => exact .ty i | nat => exact .nat | ze => exact .ze
  | pi _ _ ihS ihT => exact .pi (ihS hστ) (ihT (parBeta_substQ hστ))
  | su _ iht => exact .su (iht hστ) | lam _ iht => exact .lam (iht (parBeta_substQ hστ))
  | elimN _ _ _ _ ihT ihz ihs iht =>
    exact .elimN (ihT (parBeta_substQ hστ)) (ihz hστ)
      (ihs (parBeta_substQ (parBeta_substQ hστ))) (iht hστ)
  | app _ _ ihr ihs => exact .app (ihr hστ) (ihs hστ)
  | @beta _ b' _ a' _ _ ihb iha =>
    rw [← b'.subst_ext_comm τ a']; exact .beta (ihb (parBeta_substQ hστ)) (iha hστ)
  | nBetaZe _ ihz => exact .nBetaZe (ihz hστ)
  | @nBetaSu _ T' _ z' _ s' _ u' _ _ _ _ ihT ihz ihs ihu =>
    rw [← s'.subst_substQ_substQ_substDouble τ u' (.elimN T' z' s' u')]
    exact .nBetaSu (ihT (parBeta_substQ hστ)) (ihz hστ)
      (ihs (parBeta_substQ (parBeta_substQ hστ))) (ihu hστ)

private theorem ParBeta.substSingle_congr {b b' a a' : Exp}
    (hb : ParBeta b b') (ha : ParBeta a a') :
    ParBeta (b.subst (substSingle a)) (b'.subst (substSingle a')) :=
  hb.subst (fun | 0 => ha | x + 1 => .var x)

private theorem ParBeta.substDouble_congr {s s' a a' b b' : Exp}
    (hs : ParBeta s s') (ha : ParBeta a a') (hb : ParBeta b b') :
    ParBeta (s.subst (substDouble a b)) (s'.subst (substDouble a' b')) :=
  hs.subst (fun | 0 => hb | 1 => ha | x + 2 => .var x)

/-- Inversion of parallel `β`-reduction across a weakening `e[φ]`. -/
theorem ParBeta.wk_inv : ∀ (e : Exp) (φ : Wk) {e' : Exp},
    ParBeta (e.wk φ) e' → ∃ d : Exp, ParBeta e d ∧ e' = d.wk φ
  | .var x, _, _, .var _ => ⟨.var x, .var x, rfl⟩
  | .ty i, _, _, .ty _ => ⟨.ty i, .ty i, rfl⟩
  | .nat, _, _, .nat => ⟨.nat, .nat, rfl⟩
  | .ze, _, _, .ze => ⟨.ze, .ze, rfl⟩
  | .pi S T, φ, _, .pi hS hT => by
    rcases ParBeta.wk_inv S φ hS with ⟨S', hS', rfl⟩
    rcases ParBeta.wk_inv T (wkQ φ) hT with ⟨T', hT', rfl⟩
    exact ⟨.pi S' T', .pi hS' hT', rfl⟩
  | .su t, φ, _, .su ht => by
    rcases ParBeta.wk_inv t φ ht with ⟨t', ht', rfl⟩; exact ⟨.su t', .su ht', rfl⟩
  | .lam t, φ, _, .lam ht => by
    rcases ParBeta.wk_inv t (wkQ φ) ht with ⟨t', ht', rfl⟩; exact ⟨.lam t', .lam ht', rfl⟩
  | .elimN T z s t, φ, _, h => by
    generalize hEq : (Exp.elimN T z s t).wk φ = ew at h
    cases h with
    | elimN hT hz hs ht =>
      injection hEq with e1 e2 e3 e4; subst e1 e2 e3 e4
      rcases ParBeta.wk_inv T (wkQ φ) hT with ⟨T', hT', rfl⟩
      rcases ParBeta.wk_inv z φ hz with ⟨z', hz', rfl⟩
      rcases ParBeta.wk_inv s (wkQ (wkQ φ)) hs with ⟨s', hs', rfl⟩
      rcases ParBeta.wk_inv t φ ht with ⟨t', ht', rfl⟩
      exact ⟨.elimN T' z' s' t', .elimN hT' hz' hs' ht', rfl⟩
    | nBetaZe hz =>
      injection hEq with _ e2 _ e4; subst e2
      cases t with
      | ze => rcases ParBeta.wk_inv z φ hz with ⟨z', hz', rfl⟩; exact ⟨z', .nBetaZe hz', rfl⟩
      | _ => nomatch e4
    | nBetaSu hT hz hs hu =>
      injection hEq with e1 e2 e3 e4; subst e1 e2 e3
      cases t with
      | su u =>
        injection e4 with e4; subst e4
        rcases ParBeta.wk_inv T (wkQ φ) hT with ⟨T', hT', rfl⟩
        rcases ParBeta.wk_inv z φ hz with ⟨z', hz', rfl⟩
        rcases ParBeta.wk_inv s (wkQ (wkQ φ)) hs with ⟨s', hs', rfl⟩
        rcases ParBeta.wk_inv u φ hu with ⟨u', hu', rfl⟩
        exact ⟨s'.subst (substDouble u' (.elimN T' z' s' u')),
          .nBetaSu hT' hz' hs' hu', s'.wk_wkQ_wkQ_substDouble φ u' (.elimN T' z' s' u')⟩
      | _ => nomatch e4
    | _ => nomatch hEq
  | .app r a, φ, _, h => by
    generalize hEq : (Exp.app r a).wk φ = ew at h
    cases h with
    | app hr ha =>
      injection hEq with e1 e2; subst e1 e2
      rcases ParBeta.wk_inv r φ hr with ⟨r', hr', rfl⟩
      rcases ParBeta.wk_inv a φ ha with ⟨a', ha', rfl⟩
      exact ⟨.app r' a', .app hr' ha', rfl⟩
    | beta hb ha =>
      injection hEq with e1 e2; subst e2
      cases r with
      | lam b =>
        injection e1 with e1; subst e1
        rcases ParBeta.wk_inv b (wkQ φ) hb with ⟨b', hb', rfl⟩
        rcases ParBeta.wk_inv a φ ha with ⟨a', ha', rfl⟩
        exact ⟨b'.subst (substSingle a'), .beta hb' ha', b'.wk_substSingle_comm φ a'⟩
      | _ => nomatch e1
    | _ => nomatch hEq

private def completeDevBeta : Exp → Exp
  | .var x => .var x | .ty i => .ty i | .nat => .nat | .ze => .ze
  | .pi S T => .pi (completeDevBeta S) (completeDevBeta T)
  | .su t => .su (completeDevBeta t) | .lam t => .lam (completeDevBeta t)
  | .elimN _ z _ .ze => completeDevBeta z
  | .elimN T z s (.su u) =>
      let s' := completeDevBeta s; let u' := completeDevBeta u
      s'.subst (substDouble u' (.elimN (completeDevBeta T) (completeDevBeta z) s' u'))
  | .elimN T z s t =>
      .elimN (completeDevBeta T) (completeDevBeta z) (completeDevBeta s) (completeDevBeta t)
  | .app (.lam b) a => (completeDevBeta b).subst (substSingle (completeDevBeta a))
  | .app r s => .app (completeDevBeta r) (completeDevBeta s)

private theorem ParBeta.completeDev : ∀ {e e' : Exp},
    ParBeta e e' → ParBeta e' (completeDevBeta e) := by
  intro e; induction e with
  | var x => intro _ h; cases h; exact .var x
  | ty i => intro _ h; cases h; exact .ty i
  | nat => intro _ h; cases h; exact .nat
  | ze => intro _ h; cases h; exact .ze
  | pi _ _ ihS ihT => intro _ h; cases h with | pi hS hT => exact .pi (ihS hS) (ihT hT)
  | su _ iht => intro _ h; cases h with | su ht => exact .su (iht ht)
  | lam _ iht => intro _ h; cases h with | lam ht => exact .lam (iht ht)
  | elimN _ _ _ t ihT ihz ihs iht =>
    intro _ h; cases t with
    | ze =>
      simp only [completeDevBeta]
      cases h with
      | elimN _ hz _ ht => cases ht; exact .nBetaZe (ihz hz)
      | nBetaZe hz => exact ihz hz
    | su u =>
      simp only [completeDevBeta]
      have ihu : ∀ {u'}, ParBeta u u' → ParBeta u' (completeDevBeta u) :=
        fun hu' => by cases iht (.su hu'); assumption
      cases h with
      | elimN hT hz hs ht =>
        cases ht with | su hu => exact .nBetaSu (ihT hT) (ihz hz) (ihs hs) (ihu hu)
      | nBetaSu hT hz hs hu =>
        exact ParBeta.substDouble_congr (ihs hs) (ihu hu)
          (.elimN (ihT hT) (ihz hz) (ihs hs) (ihu hu))
    | _ =>
      cases h with
      | elimN hT hz hs ht =>
        simpa [completeDevBeta] using ParBeta.elimN (ihT hT) (ihz hz) (ihs hs) (iht ht)
  | app r _ ihr iha =>
    intro _ h; cases r with
    | lam b =>
      simp only [completeDevBeta]
      have ihb : ∀ {b'}, ParBeta b b' → ParBeta b' (completeDevBeta b) :=
        fun hb' => by cases ihr (.lam hb'); assumption
      cases h with
      | app hr ha => cases hr with | lam hb => exact .beta (ihb hb) (iha ha)
      | beta hb ha => exact ParBeta.substSingle_congr (ihb hb) (iha ha)
    | _ => cases h with | app hr ha => simpa [completeDevBeta] using ParBeta.app (ihr hr) (iha ha)

/-- Diamond property of parallel `β`-reduction via complete development. -/
theorem ParBeta.diamond {m n p : Exp} (h1 : ParBeta m n) (h2 : ParBeta m p) :
    ∃ q : Exp, ParBeta n q ∧ ParBeta p q :=
  ⟨completeDevBeta m, h1.completeDev, h2.completeDev⟩

end Papers.arxiv_2610_21131
