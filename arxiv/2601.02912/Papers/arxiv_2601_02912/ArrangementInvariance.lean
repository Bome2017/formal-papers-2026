module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Cao, Houshan Fu, "Characteristic
   quasi-polynomials of truncated arrangements", arXiv:2601.02912,
   https://arxiv.org/abs/2601.02912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02912.CharacteristicQuasiPolynomial

/-!
# Arrangement Reindexing, Unimodular Invariance, and Column Reduction

Formalizes row/column reindexing invariance, Lemma 3.1, and zero-column
dimension reduction to $(B^\star, A^\star)$ (`Manuscript.tex`, lines 592--637) for Ying Cao and
Houshan Fu, *Characteristic quasi-polynomials of truncated arrangements* (`arXiv:2601.02912v1`).

All proofs rely solely on standard Lean axioms inside `namespace Papers.arxiv_2601_02912`.

## Main declarations

* `stackRows`: row-stacked matrix `[B; A] : Matrix (Fin (l + m)) (Fin n) ℤ`, with
  `intRank_stackRows_eq_subRank_univ`.
* `intRank_reindex`, `invFactor_reindex`, `maxInvFactor_reindex`, `intRank_rowReindex`,
  `invFactor_rowReindex`, `intRank_snocCol_rowReindex`, `invFactor_snocCol_rowReindex`,
  `mem_modSubgroup_rowReindex_iff`: rank, invariant factor, and solvability invariance under
  row/column reindexing.
* `truncComplementModMulUnitEquiv`, `truncComplementCard_mul_unit`, `lcmPeriod_mul_unit`,
  `thresholdQ0_mul_unit`, `charQuasiPoly_mul_unit`, `constituentPoly_mul_unit` (`\label{Invariant}`,
  Lemma 3.1): full invariance under `U : GL (Fin n) ℤ`.
* `truncCols`, `exists_colReduced_system`: unimodular reduction to full-column-rank matrices
  `(BStar, AStar)` of width `s = intRank (stackRows B A)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02912

open Finset Matrix Polynomial

/-! ### 1. Row-Stacked Matrices, Permutations, and Reindexing Invariance -/

section Reindexing

/-- Vertically stack `B : Matrix (Fin l) (Fin n) ℤ` above `A : Matrix (Fin m) (Fin n) ℤ`
indexed by `Fin (l + m)`. -/
def stackRows {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin (l + m)) (Fin n) ℤ :=
  (Matrix.fromRows B A).reindex finSumFinEquiv (Equiv.refl (Fin n))

/-- Definitional equation for `stackRows`. -/
theorem stackRows_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    stackRows B A = (Matrix.fromRows B A).reindex finSumFinEquiv (Equiv.refl (Fin n)) := by
  rfl

/-- Evaluation of `stackRows B A` on top rows (`Sum.inl i`). -/
@[grind =]
theorem stackRows_apply_inl {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin l) (j : Fin n) :
    stackRows B A (finSumFinEquiv (Sum.inl i)) j = B i j := by
  rw [stackRows_def]
  simp

/-- Evaluation of `stackRows B A` on bottom rows (`Sum.inr i`). -/
@[grind =]
theorem stackRows_apply_inr {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    stackRows B A (finSumFinEquiv (Sum.inr i)) j = A i j := by
  rw [stackRows_def]
  simp

/-- Right multiplication distributes over `stackRows`. -/
theorem stackRows_mul {l m n k : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (M : Matrix (Fin n) (Fin k) ℤ) :
    stackRows (B * M) (A * M) = stackRows B A * M := by
  ext r c
  cases hr : finSumFinEquiv.symm r with
  | inl i₁ =>
    have hr' : r = finSumFinEquiv (Sum.inl i₁) := by rw [← hr, Equiv.apply_symm_apply]
    subst hr'; simp only [stackRows_apply_inl, Matrix.mul_apply]
  | inr i₂ =>
    have hr' : r = finSumFinEquiv (Sum.inr i₂) := by rw [← hr, Equiv.apply_symm_apply]
    subst hr'; simp only [stackRows_apply_inr, Matrix.mul_apply]

/-- Permutation unimodular matrix associated with `σ : Equiv.Perm (Fin m)`. -/
private def permGL {m : ℕ} (σ : Equiv.Perm (Fin m)) : GL (Fin m) ℤ where
  val := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  inv := Matrix.of fun i j ↦ if σ i = j then 1 else 0
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single (σ.symm i)]
      · simp
      · intro r _ hr
        rw [ite_eq_right]
        intro h; exact hr (by subst h; simp)
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [ite_eq_right hij]
      exact Finset.sum_eq_zero fun r _ ↦ by
        split_ifs with h1 h2
        · exact False.elim (hij (h1.trans h2))
        · rfl
        · rfl
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ (σ i) fun r ↦ if r = σ j then (1 : ℤ) else 0]
    simp

private lemma permGL_val_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
    (permGL σ : Matrix (Fin m) (Fin m) ℤ) i j = if i = σ j then 1 else 0 := rfl

private lemma permGL_mul_reindex_eq {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (M : Matrix (Fin m) (Fin n) ℤ) :
    (permGL σ : Matrix (Fin m) (Fin m) ℤ) * M * (permGL τ⁻¹ : Matrix (Fin n) (Fin n) ℤ) =
      M.reindex σ τ := by
  ext i j
  simp only [Matrix.mul_apply, permGL_val_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  have hlhs : ∀ k : Fin n,
      (∑ r : Fin m, if i = σ r then M r k else 0) = M (σ.symm i) k := fun k ↦ by
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro r _ hr
      rw [ite_eq_right]
      intro h; exact hr (by subst h; simp)
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [hlhs]
  rw [Finset.sum_eq_single (τ.symm j)]
  · simp
  · intro k _ hk
    rw [ite_eq_right]
    intro h; exact hk (by simpa [Equiv.Perm.inv_def] using h)
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Reindexing rows and columns preserves `intRank`. -/
theorem intRank_reindex {m₁ m₂ n₁ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂)
    (M : Matrix (Fin m₁) (Fin n₁) ℤ) : intRank (M.reindex e₁ e₂) = intRank M := by
  have hm : m₁ = m₂ := by simpa using Fintype.card_congr e₁
  have hn : n₁ = n₂ := by simpa using Fintype.card_congr e₂
  subst hm; subst hn
  rw [← permGL_mul_reindex_eq e₁ e₂ M, intRank_unit_mul_unit]

/-- Reindexing rows and columns preserves all Smith normal form invariant factors. -/
theorem invFactor_reindex {m₁ m₂ n₁ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂)
    (M : Matrix (Fin m₁) (Fin n₁) ℤ) (i : ℕ) :
    invFactor (M.reindex e₁ e₂) i = invFactor M i := by
  have hm : m₁ = m₂ := by simpa using Fintype.card_congr e₁
  have hn : n₁ = n₂ := by simpa using Fintype.card_congr e₂
  subst hm; subst hn
  rw [← permGL_mul_reindex_eq e₁ e₂ M, invFactor_unit_mul_unit]

/-- Reindexing rows and columns preserves `maxInvFactor`. -/
theorem maxInvFactor_reindex {m₁ m₂ n₁ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂)
    (M : Matrix (Fin m₁) (Fin n₁) ℤ) :
    maxInvFactor (M.reindex e₁ e₂) = maxInvFactor M := by
  rw [maxInvFactor_def, maxInvFactor_def, intRank_reindex, invFactor_reindex]

/-- Row-reindexing equivalence preserves `intRank`. -/
theorem intRank_rowReindex {m₁ m₂ n : ℕ} {e : Fin m₁ ≃ Fin m₂}
    {M₁ : Matrix (Fin m₁) (Fin n) ℤ} {M₂ : Matrix (Fin m₂) (Fin n) ℤ}
    (hM : ∀ i k, M₂ (e i) k = M₁ i k) : intRank M₂ = intRank M₁ := by
  have heq : M₂ = M₁.reindex e (Equiv.refl (Fin n)) := by
    ext i k; simpa [Matrix.reindex_apply] using hM (e.symm i) k
  rw [heq, intRank_reindex]

/-- Row-reindexing equivalence preserves every invariant factor. -/
theorem invFactor_rowReindex {m₁ m₂ n : ℕ} {e : Fin m₁ ≃ Fin m₂}
    {M₁ : Matrix (Fin m₁) (Fin n) ℤ} {M₂ : Matrix (Fin m₂) (Fin n) ℤ}
    (hM : ∀ i k, M₂ (e i) k = M₁ i k) (j : ℕ) : invFactor M₂ j = invFactor M₁ j := by
  have heq : M₂ = M₁.reindex e (Equiv.refl (Fin n)) := by
    ext i k; simpa [Matrix.reindex_apply] using hM (e.symm i) k
  rw [heq, invFactor_reindex]

/-- Row-reindexing equivalence preserves `maxInvFactor`. -/
theorem maxInvFactor_rowReindex {m₁ m₂ n : ℕ} {e : Fin m₁ ≃ Fin m₂}
    {M₁ : Matrix (Fin m₁) (Fin n) ℤ} {M₂ : Matrix (Fin m₂) (Fin n) ℤ}
    (hM : ∀ i k, M₂ (e i) k = M₁ i k) : maxInvFactor M₂ = maxInvFactor M₁ := by
  simp [maxInvFactor_def, intRank_rowReindex hM, invFactor_rowReindex hM]

/-- Row-reindexing equivalence on `(M, c)` preserves `intRank (snocCol M c)`. -/
theorem intRank_snocCol_rowReindex {m₁ m₂ n : ℕ} {e : Fin m₁ ≃ Fin m₂}
    {M₁ : Matrix (Fin m₁) (Fin n) ℤ} {M₂ : Matrix (Fin m₂) (Fin n) ℤ}
    {c₁ : Fin m₁ → ℤ} {c₂ : Fin m₂ → ℤ}
    (hM : ∀ i k, M₂ (e i) k = M₁ i k) (hc : ∀ i, c₂ (e i) = c₁ i) :
    intRank (snocCol M₂ c₂) = intRank (snocCol M₁ c₁) := by
  refine intRank_rowReindex (e := e) fun i k ↦ ?_
  refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
  · simp [hc]
  · simp [hM]

/-- Row-reindexing equivalence on `(M, c)` preserves `invFactor (snocCol M c)`. -/
theorem invFactor_snocCol_rowReindex {m₁ m₂ n : ℕ} {e : Fin m₁ ≃ Fin m₂}
    {M₁ : Matrix (Fin m₁) (Fin n) ℤ} {M₂ : Matrix (Fin m₂) (Fin n) ℤ}
    {c₁ : Fin m₁ → ℤ} {c₂ : Fin m₂ → ℤ}
    (hM : ∀ i k, M₂ (e i) k = M₁ i k) (hc : ∀ i, c₂ (e i) = c₁ i) (j : ℕ) :
    invFactor (snocCol M₂ c₂) j = invFactor (snocCol M₁ c₁) j := by
  refine invFactor_rowReindex (e := e) (fun i k ↦ ?_) j
  refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
  · simp [hc]
  · simp [hM]

/-- Row-reindexing equivalence on `(M, c)` preserves `maxInvFactor (snocCol M c)`. -/
theorem maxInvFactor_snocCol_rowReindex {m₁ m₂ n : ℕ} {e : Fin m₁ ≃ Fin m₂}
    {M₁ : Matrix (Fin m₁) (Fin n) ℤ} {M₂ : Matrix (Fin m₂) (Fin n) ℤ}
    {c₁ : Fin m₁ → ℤ} {c₂ : Fin m₂ → ℤ}
    (hM : ∀ i k, M₂ (e i) k = M₁ i k) (hc : ∀ i, c₂ (e i) = c₁ i) :
    maxInvFactor (snocCol M₂ c₂) = maxInvFactor (snocCol M₁ c₁) := by
  simp [maxInvFactor_def, intRank_snocCol_rowReindex hM hc, invFactor_snocCol_rowReindex hM hc]

/-- Row-reindexing equivalence preserves `modSolSet q M c`. -/
theorem modSolSet_rowReindex {m₁ m₂ n : ℕ} (q : ℕ) {e : Fin m₁ ≃ Fin m₂}
    {M₁ : Matrix (Fin m₁) (Fin n) ℤ} {M₂ : Matrix (Fin m₂) (Fin n) ℤ}
    {c₁ : Fin m₁ → ℤ} {c₂ : Fin m₂ → ℤ}
    (hM : ∀ i k, M₂ (e i) k = M₁ i k) (hc : ∀ i, c₂ (e i) = c₁ i) :
    modSolSet q M₂ c₂ = modSolSet q M₁ c₁ := by
  ext x
  simp only [mem_modSolSet_iff, funext_iff, Matrix.modMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Int.coe_castRingHom, Matrix.intCastVecHom_apply]
  constructor
  · intro hx i
    have h := hx (e i)
    simp_rw [hM, hc] at h
    exact h
  · intro hx j
    have h := hx (e.symm j)
    have hM' : ∀ k, M₂ j k = M₁ (e.symm j) k := fun k ↦ by simpa using hM (e.symm j) k
    have hc' : c₂ j = c₁ (e.symm j) := by simpa using hc (e.symm j)
    simp_rw [hM', hc']
    exact h

/-- Row-reindexing equivalence preserves modulo-`q` column-space membership. -/
theorem mem_modSubgroup_rowReindex_iff {m₁ m₂ n : ℕ} (q : ℕ) {e : Fin m₁ ≃ Fin m₂}
    {M₁ : Matrix (Fin m₁) (Fin n) ℤ} {M₂ : Matrix (Fin m₂) (Fin n) ℤ}
    {c₁ : Fin m₁ → ℤ} {c₂ : Fin m₂ → ℤ}
    (hM : ∀ i k, M₂ (e i) k = M₁ i k) (hc : ∀ i, c₂ (e i) = c₁ i) :
    Matrix.intCastVecHom (Fin m₂) q c₂ ∈ Matrix.modSubgroup q M₂ ↔
      Matrix.intCastVecHom (Fin m₁) q c₁ ∈ Matrix.modSubgroup q M₁ := by
  rw [← modSolSet_nonempty_iff, ← modSolSet_nonempty_iff, modSolSet_rowReindex q hM hc]

/-- Row-reindexing equivalence preserves real solvability `(realSolSet M c).Nonempty`. -/
theorem realSolSet_nonempty_rowReindex_iff {m₁ m₂ n : ℕ} {e : Fin m₁ ≃ Fin m₂}
    {M₁ : Matrix (Fin m₁) (Fin n) ℤ} {M₂ : Matrix (Fin m₂) (Fin n) ℤ}
    {c₁ : Fin m₁ → ℤ} {c₂ : Fin m₂ → ℤ}
    (hM : ∀ i k, M₂ (e i) k = M₁ i k) (hc : ∀ i, c₂ (e i) = c₁ i) :
    (realSolSet M₂ c₂).Nonempty ↔ (realSolSet M₁ c₁).Nonempty := by
  rw [realSolSet_nonempty_iff_intRank_snocCol_eq, realSolSet_nonempty_iff_intRank_snocCol_eq,
    intRank_snocCol_rowReindex hM hc, intRank_rowReindex hM]

/-- `intRank (stackRows B A)` coincides with `subRank B A Finset.univ`. -/
theorem intRank_stackRows_eq_subRank_univ {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    intRank (stackRows B A) = subRank B A Finset.univ := by
  rw [← intRank_truncMatrix_eq_subRank]
  let iso := Finset.univ.orderIsoOfFin (rfl : (Finset.univ : Finset (Fin m)).card = _)
  let e₀ : Fin m ≃ Fin (Finset.univ : Finset (Fin m)).card :=
    { toFun := fun i ↦ iso.symm ⟨i, Finset.mem_univ i⟩
      invFun := fun k ↦ (iso k : Fin m)
      left_inv := fun i ↦ congrArg Subtype.val (iso.apply_symm_apply ⟨i, Finset.mem_univ i⟩)
      right_inv := fun k ↦ iso.symm_apply_apply k }
  let e : Fin (l + m) ≃ Fin (l + (Finset.univ : Finset (Fin m)).card) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) e₀).trans finSumFinEquiv)
  refine (intRank_rowReindex (e := e) fun i k ↦ ?_).symm
  cases hi : finSumFinEquiv.symm i with
  | inl i₁ =>
    have hi' : i = finSumFinEquiv (Sum.inl i₁) := by rw [← hi, Equiv.apply_symm_apply]
    have he : finSumFinEquiv.symm (e (finSumFinEquiv (Sum.inl i₁))) = Sum.inl i₁ := by
      simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.refl_apply]
    rw [hi', truncMatrix_apply, stackRows_apply_inl, he]
  | inr i₂ =>
    have hi' : i = finSumFinEquiv (Sum.inr i₂) := by rw [← hi, Equiv.apply_symm_apply]
    have he : finSumFinEquiv.symm (e (finSumFinEquiv (Sum.inr i₂))) = Sum.inr (e₀ i₂) := by
      simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inr]
    rw [hi', truncMatrix_apply, stackRows_apply_inr, he]
    dsimp only
    congr 1
    exact congrArg Subtype.val (iso.apply_symm_apply ⟨i₂, Finset.mem_univ i₂⟩)

end Reindexing

/-! ### 2. Unimodular Right-Action Invariance: Lemma 3.1 -/

section UnimodularInvariance

@[simp]
theorem truncMatrix_mul_unit {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (U : GL (Fin n) ℤ) (J : Finset (Fin m)) :
    truncMatrix (B * (U : Matrix (Fin n) (Fin n) ℤ))
      (A * (U : Matrix (Fin n) (Fin n) ℤ)) J =
      truncMatrix B A J * (U : Matrix (Fin n) (Fin n) ℤ) := by
  ext i k
  simp only [truncMatrix_apply, Matrix.mul_apply]
  cases finSumFinEquiv.symm i with
  | inl i₁ => simp
  | inr i₂ => simp

@[simp]
theorem subRank_mul_unit {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (U : GL (Fin n) ℤ) (J : Finset (Fin m)) :
    subRank (B * (U : Matrix (Fin n) (Fin n) ℤ))
      (A * (U : Matrix (Fin n) (Fin n) ℤ)) J = subRank B A J := by
  rw [← intRank_truncMatrix_eq_subRank, ← intRank_truncMatrix_eq_subRank, truncMatrix_mul_unit]
  simpa using intRank_unit_mul_unit (1 : GL (Fin (l + J.card)) ℤ) (truncMatrix B A J) U

theorem isCentralSubset_mul_unit_iff {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (U : GL (Fin n) ℤ) (J : Finset (Fin m)) :
    IsCentralSubset (B * (U : Matrix (Fin n) (Fin n) ℤ)) b
      (A * (U : Matrix (Fin n) (Fin n) ℤ)) a J ↔ IsCentralSubset B b A a J := by
  have hrank : intRank (truncMatrix B A J * (U : Matrix (Fin n) (Fin n) ℤ)) =
      intRank (truncMatrix B A J) := by
    simpa using intRank_unit_mul_unit (1 : GL (Fin (l + J.card)) ℤ) (truncMatrix B A J) U
  rw [isCentralSubset_iff_intRank_truncAugMatrix_eq,
    isCentralSubset_iff_intRank_truncAugMatrix_eq, truncAugMatrix_def, truncAugMatrix_def,
    truncMatrix_mul_unit, intRank_snocCol_mul_unit, hrank]

@[simp]
theorem dJFactor_mul_unit {l m n : ℕ} (q : ℕ) (B : Matrix (Fin l) (Fin n) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (U : GL (Fin n) ℤ) (J : Finset (Fin m)) :
    dJFactor q (B * (U : Matrix (Fin n) (Fin n) ℤ))
      (A * (U : Matrix (Fin n) (Fin n) ℤ)) J = dJFactor q B A J := by
  simp only [dJFactor_def, truncMatrix_mul_unit]
  have hrank : intRank (truncMatrix (B * (U : Matrix (Fin n) (Fin n) ℤ))
      (A * (U : Matrix (Fin n) (Fin n) ℤ)) J) = intRank (truncMatrix B A J) := by
    rw [truncMatrix_mul_unit]
    simpa using intRank_unit_mul_unit (1 : GL (Fin (l + J.card)) ℤ) (truncMatrix B A J) U
  have hinv : ∀ j : ℕ,
      invFactor (truncMatrix B A J * (U : Matrix (Fin n) (Fin n) ℤ)) j =
        invFactor (truncMatrix B A J) j := fun j ↦ by
    simpa using invFactor_unit_mul_unit (1 : GL (Fin (l + J.card)) ℤ) (truncMatrix B A J) U j
  rw [Fin.prod_univ_eq_prod_range (fun j ↦ q.gcd (invFactor _ j).natAbs),
    Fin.prod_univ_eq_prod_range (fun j ↦ q.gcd (invFactor (truncMatrix B A J) j).natAbs),
    hrank]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [hinv j]

@[simp]
theorem tildeDJ_mul_unit {l m n : ℕ} (q : ℕ) (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (U : GL (Fin n) ℤ) (J : Finset (Fin m)) :
    tildeDJ q (B * (U : Matrix (Fin n) (Fin n) ℤ)) b
      (A * (U : Matrix (Fin n) (Fin n) ℤ)) a J = tildeDJ q B b A a J := by
  classical
  have hinvM : ∀ j : ℕ, invFactor (truncMatrix (B * (U : Matrix (Fin n) (Fin n) ℤ))
      (A * (U : Matrix (Fin n) (Fin n) ℤ)) J) j = invFactor (truncMatrix B A J) j := fun j ↦ by
    rw [truncMatrix_mul_unit]
    simpa using invFactor_unit_mul_unit (1 : GL (Fin (l + J.card)) ℤ) (truncMatrix B A J) U j
  have hrankA : intRank (truncAugMatrix (B * (U : Matrix (Fin n) (Fin n) ℤ)) b
      (A * (U : Matrix (Fin n) (Fin n) ℤ)) a J) = intRank (truncAugMatrix B b A a J) := by
    rw [truncAugMatrix_def, truncAugMatrix_def, truncMatrix_mul_unit, intRank_snocCol_mul_unit]
  have hinvA : ∀ j : ℕ, invFactor (truncAugMatrix (B * (U : Matrix (Fin n) (Fin n) ℤ)) b
      (A * (U : Matrix (Fin n) (Fin n) ℤ)) a J) j = invFactor (truncAugMatrix B b A a J) j := by
    intro j
    rw [truncAugMatrix_def, truncAugMatrix_def, truncMatrix_mul_unit, invFactor_snocCol_mul_unit]
  simp only [tildeDJ_def, hrankA, hinvM, hinvA, dJFactor_mul_unit]

@[simp]
theorem lcmPeriod_mul_unit {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (U : GL (Fin n) ℤ) :
    lcmPeriod (B * (U : Matrix (Fin n) (Fin n) ℤ)) b
      (A * (U : Matrix (Fin n) (Fin n) ℤ)) a = lcmPeriod B b A a := by
  classical
  simp only [lcmPeriod_def, isCentralSubset_mul_unit_iff, truncMatrix_mul_unit]
  refine Finset.lcm_congr rfl fun J _ ↦ ?_
  simpa using congrArg Int.natAbs
    (maxInvFactor_unit_mul_unit (1 : GL (Fin (l + J.card)) ℤ) (truncMatrix B A J) U)

@[simp]
theorem thresholdQ0_mul_unit {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (U : GL (Fin n) ℤ) :
    thresholdQ0 (B * (U : Matrix (Fin n) (Fin n) ℤ)) b
      (A * (U : Matrix (Fin n) (Fin n) ℤ)) a = thresholdQ0 B b A a := by
  classical
  simp only [thresholdQ0_def, isCentralSubset_mul_unit_iff]
  refine Finset.sup_congr rfl fun J _ ↦ ?_
  rw [truncAugMatrix_def, truncAugMatrix_def, truncMatrix_mul_unit]
  simp [maxInvFactor_def]

@[simp]
theorem charQuasiPoly_mul_unit {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (U : GL (Fin n) ℤ) (q : ℕ) :
    charQuasiPoly (B * (U : Matrix (Fin n) (Fin n) ℤ)) b
      (A * (U : Matrix (Fin n) (Fin n) ℤ)) a q = charQuasiPoly B b A a q := by
  classical
  simp only [charQuasiPoly_def, isCentralSubset_mul_unit_iff, tildeDJ_mul_unit, subRank_mul_unit]

@[simp]
theorem constituentPoly_mul_unit {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (U : GL (Fin n) ℤ) (k : ℕ) :
    constituentPoly (B * (U : Matrix (Fin n) (Fin n) ℤ)) b
      (A * (U : Matrix (Fin n) (Fin n) ℤ)) a k = constituentPoly B b A a k := by
  classical
  simp only [constituentPoly_def, isCentralSubset_mul_unit_iff, tildeDJ_mul_unit, subRank_mul_unit]

@[simp]
theorem truncCharPoly_mul_unit {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (U : GL (Fin n) ℤ) :
    truncCharPoly (B * (U : Matrix (Fin n) (Fin n) ℤ)) b
      (A * (U : Matrix (Fin n) (Fin n) ℤ)) a = truncCharPoly B b A a := by
  classical
  simp only [truncCharPoly_def, isCentralSubset_mul_unit_iff, subRank_mul_unit]

private lemma modMulVec_row_apply {m n : ℕ} (q : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (x : Fin n → ZMod q) (i : Fin m) :
    Matrix.modMulVec q A x i = ∑ k : Fin n, (A i k : ZMod q) * x k := rfl

/-- Explicit bijection `truncComplementMod q (B * U) b (A * U) a ≃ truncComplementMod q B b A a`
for unimodular `U : GL (Fin n) ℤ`. -/
def truncComplementModMulUnitEquiv {l m n : ℕ} (q : ℕ)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (U : GL (Fin n) ℤ) :
    truncComplementMod q (B * (U : Matrix (Fin n) (Fin n) ℤ)) b
      (A * (U : Matrix (Fin n) (Fin n) ℤ)) a ≃ truncComplementMod q B b A a where
  toFun x := ⟨Matrix.modMulVec q (U : Matrix (Fin n) (Fin n) ℤ) x.1, by
    have hx := (mem_truncComplementMod_iff _ _ _ _ _ x.1).mp x.2
    rw [mem_truncComplementMod_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · have hB := hx.1
      rwa [← AddMonoidHom.comp_apply, ← Matrix.modMulVec_mul]
    · have hAi := hx.2 i
      rw [← modMulVec_row_apply, ← AddMonoidHom.comp_apply, ← Matrix.modMulVec_mul]
      exact hAi⟩
  invFun y := ⟨Matrix.modMulVec q (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) y.1, by
    have hy := (mem_truncComplementMod_iff _ _ _ _ _ y.1).mp y.2
    rw [mem_truncComplementMod_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [← AddMonoidHom.comp_apply, ← Matrix.modMulVec_mul, Matrix.mul_assoc,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      exact hy.1
    · rw [← modMulVec_row_apply, ← AddMonoidHom.comp_apply, ← Matrix.modMulVec_mul,
        Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      exact hy.2 i⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    rw [← AddMonoidHom.comp_apply, ← Matrix.modMulVec_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.modMulVec_one, AddMonoidHom.id_apply]
  right_inv y := Subtype.ext <| by
    dsimp only
    rw [← AddMonoidHom.comp_apply, ← Matrix.modMulVec_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.modMulVec_one, AddMonoidHom.id_apply]

/-- **Lemma 3.1:** unimodular coordinate change `U ∈ GL_n(ℤ)` preserves the
cardinality of the truncated modular complement for all `q : ℕ`. -/
@[simp]
theorem truncComplementCard_mul_unit {l m n : ℕ} (q : ℕ)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (U : GL (Fin n) ℤ) :
    truncComplementCard q (B * (U : Matrix (Fin n) (Fin n) ℤ)) b
      (A * (U : Matrix (Fin n) (Fin n) ℤ)) a = truncComplementCard q B b A a := by
  rw [truncComplementCard_def, truncComplementCard_def]
  exact Nat.card_congr (truncComplementModMulUnitEquiv q B b A a U)

end UnimodularInvariance

/-! ### 3. Column-Zero Padding and Dimension Reduction `(B^⋆, A^⋆)` (`lines 614--637`) -/

section ColumnReduction

/-- Restrict an `m × n` integer matrix to its first `s ≤ n` columns. -/
def truncCols {m n s : ℕ} (hs : s ≤ n) (M : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin m) (Fin s) ℤ :=
  M.submatrix id (Fin.castLE hs)

/-- Definitional equation for `truncCols`. -/
theorem truncCols_def {m n s : ℕ} (hs : s ≤ n) (M : Matrix (Fin m) (Fin n) ℤ) :
    truncCols hs M = M.submatrix id (Fin.castLE hs) := by
  rfl

/-- Entrywise evaluation of `truncCols`. -/
@[simp, grind =]
theorem truncCols_apply {m n s : ℕ} (hs : s ≤ n) (M : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) (j : Fin s) :
    truncCols hs M i j = M i (Fin.castLE hs j) := by
  rfl

private def extendDiagOne {s n : ℕ} (M : Matrix (Fin s) (Fin s) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if hi : (i : ℕ) < s then
      if hj : (j : ℕ) < s then M ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if i = j then 1 else 0

private lemma extendDiagOne_one {s n : ℕ} :
    extendDiagOne (1 : Matrix (Fin s) (Fin s) ℤ) = (1 : Matrix (Fin n) (Fin n) ℤ) := by
  ext i j
  simp only [extendDiagOne, Matrix.of_apply, Matrix.one_apply]
  split_ifs with hi hj <;> simp_all [Fin.ext_iff]

private lemma extendDiagOne_mul {s n : ℕ} (hs : s ≤ n) (A B : Matrix (Fin s) (Fin s) ℤ) :
    extendDiagOne (n := n) A * extendDiagOne (n := n) B = extendDiagOne (n := n) (A * B) := by
  ext i j
  simp only [extendDiagOne, Matrix.mul_apply, Matrix.of_apply]
  by_cases hi : (i : ℕ) < s <;> by_cases hj : (j : ℕ) < s
  · simp only [hi, hj, ↓reduceDIte]
    refine (Finset.sum_of_injOn (Fin.castLE hs)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).symm
    · intro x _ hx
      have hxs : ¬ (x : ℕ) < s := fun hlt ↦ hx ⟨⟨x, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [hxs]
    · intro y _; simp [y.isLt]
  · simp only [hi, hj, ↓reduceDIte]
    exact Finset.sum_eq_zero fun x _ ↦ by by_cases hx : (x : ℕ) < s <;> simp [hx]
  · simp only [hi, hj, ↓reduceDIte]
    rw [ite_eq_right]
    · refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hix : i = x
      · have hnx : ¬ (x : ℕ) < s := fun hlt ↦ hi (hix ▸ hlt)
        have hxj : x ≠ j := fun heq ↦ hi (hix ▸ heq ▸ hj)
        simp [hnx, hxj]
      · simp [hix]
    · intro h; exact False.elim (hi (h ▸ hj))
  · simp only [hi, hj, ↓reduceDIte]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro x _ hxi; by_cases hx : (x : ℕ) < s <;> simp [hx, hxi.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))

private def extendGL {s n : ℕ} (hs : s ≤ n) (Q : GL (Fin s) ℤ) : GL (Fin n) ℤ where
  val := extendDiagOne Q.val
  inv := extendDiagOne (↑Q⁻¹ : Matrix (Fin s) (Fin s) ℤ)
  val_inv := by
    rw [extendDiagOne_mul hs, ← Units.val_mul, mul_inv_cancel, Units.val_one, extendDiagOne_one]
  inv_val := by
    rw [extendDiagOne_mul hs, ← Units.val_mul, inv_mul_cancel, Units.val_one, extendDiagOne_one]

private lemma invFactor_truncCols_core {k n s : ℕ} (hs : s ≤ n)
    (M : Matrix (Fin k) (Fin n) ℤ) (hz : ∀ (i : Fin k) (j : Fin n), s ≤ (j : ℕ) → M i j = 0) :
    intRank (truncCols hs M) = intRank M ∧
      ∀ i : ℕ, invFactor (truncCols hs M) i = invFactor M i := by
  let M₀ := truncCols hs M
  obtain ⟨P, Q₀, hSNF₀⟩ := exists_rect_snf_invFactor M₀
  let Q := extendGL hs Q₀
  have hSNF : (P : Matrix (Fin k) (Fin k) ℤ) * M * (Q : Matrix (Fin n) (Fin n) ℤ) =
      Matrix.rectDiagonal k n (fun i : Fin (intRank M₀) ↦ invFactor M₀ i) := by
    ext i j
    rw [Matrix.mul_apply]
    have hmul_sum : (∑ x : Fin n, ((P : Matrix (Fin k) (Fin k) ℤ) * M) i x *
          (Q : Matrix (Fin n) (Fin n) ℤ) x j) =
        ∑ x : Fin s, ((P : Matrix (Fin k) (Fin k) ℤ) * M₀) i x *
          (Q : Matrix (Fin n) (Fin n) ℤ) (Fin.castLE hs x) j := by
      refine (Finset.sum_of_injOn (Fin.castLE hs)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).symm
      · intro x _ hx
        have hxs : s ≤ (x : ℕ) := Nat.le_of_not_lt fun hlt ↦
          hx ⟨⟨x, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        have hPM : ((P : Matrix (Fin k) (Fin k) ℤ) * M) i x = 0 := by
          simp [Matrix.mul_apply, hz _ x hxs]
        simp [hPM]
      · intro x _; congr 1
    rw [hmul_sum]
    by_cases hj : (j : ℕ) < s
    · have hleft : (∑ x : Fin s, ((P : Matrix (Fin k) (Fin k) ℤ) * M₀) i x *
          (Q : Matrix (Fin n) (Fin n) ℤ) (Fin.castLE hs x) j) =
          ((P : Matrix (Fin k) (Fin k) ℤ) * M₀ * (Q₀ : Matrix (Fin s) (Fin s) ℤ))
            i ⟨j, hj⟩ := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun x _ ↦ by
          simp [Q, extendGL, extendDiagOne, x.isLt, hj]
      rw [hleft, hSNF₀]
      simp only [Matrix.rectDiagonal_def, Matrix.of_apply]
    · have hzero : (∑ x : Fin s, ((P : Matrix (Fin k) (Fin k) ℤ) * M₀) i x *
          (Q : Matrix (Fin n) (Fin n) ℤ) (Fin.castLE hs x) j) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [Q, extendGL, extendDiagOne, x.isLt, hj]
      rw [hzero, Matrix.rectDiagonal_def, Matrix.of_apply, dite_eq_right]
      rintro ⟨_, hlt⟩
      have := intRank_le_right M₀
      omega
  have huniq := invFactor_eq_of_rect_snf M (intRank_le_left M₀)
    ((intRank_le_right M₀).trans hs) P Q (fun i ↦ invFactor_pos M₀ i.isLt)
    (fun _ _ hij ↦ invFactor_dvd M₀ hij) hSNF
  refine ⟨huniq.1, fun i ↦ ?_⟩
  by_cases hi : i < intRank M₀
  · exact huniq.2 ⟨i, hi⟩
  · rw [invFactor_eq_zero_of_ge M₀ (Nat.le_of_not_lt hi),
      invFactor_eq_zero_of_ge M (huniq.1 ▸ Nat.le_of_not_lt hi)]

/-- Truncating trailing zero columns (`s ≤ j`) preserves `intRank`. -/
theorem intRank_truncCols_eq {k n s : ℕ} (hs : s ≤ n) (M : Matrix (Fin k) (Fin n) ℤ)
    (hz : ∀ (i : Fin k) (j : Fin n), s ≤ (j : ℕ) → M i j = 0) :
    intRank (truncCols hs M) = intRank M :=
  (invFactor_truncCols_core hs M hz).1

/-- Truncating trailing zero columns (`s ≤ j`) preserves all invariant factors. -/
theorem invFactor_truncCols_eq {k n s : ℕ} (hs : s ≤ n) (M : Matrix (Fin k) (Fin n) ℤ)
    (hz : ∀ (i : Fin k) (j : Fin n), s ≤ (j : ℕ) → M i j = 0) (i : ℕ) :
    invFactor (truncCols hs M) i = invFactor M i :=
  (invFactor_truncCols_core hs M hz).2 i

/-- Truncating trailing zero columns preserves `maxInvFactor`. -/
theorem maxInvFactor_truncCols_eq {k n s : ℕ} (hs : s ≤ n) (M : Matrix (Fin k) (Fin n) ℤ)
    (hz : ∀ (i : Fin k) (j : Fin n), s ≤ (j : ℕ) → M i j = 0) :
    maxInvFactor (truncCols hs M) = maxInvFactor M := by
  simp [maxInvFactor_def, intRank_truncCols_eq hs M hz, invFactor_truncCols_eq hs M hz]

private lemma invFactor_snocCol_truncCols_core {k n s : ℕ} (hs : s ≤ n)
    (M : Matrix (Fin k) (Fin n) ℤ) (c : Fin k → ℤ)
    (hz : ∀ (i : Fin k) (j : Fin n), s ≤ (j : ℕ) → M i j = 0) :
    intRank (snocCol (truncCols hs M) c) = intRank (snocCol M c) ∧
      ∀ r : ℕ, invFactor (snocCol (truncCols hs M) c) r = invFactor (snocCol M c) r := by
  by_cases hsn : s = n
  · subst hsn
    have hM : truncCols (le_refl s) M = M := by ext i j; simp
    rw [hM]; exact ⟨rfl, fun _ ↦ rfl⟩
  · have hlt : s < n := lt_of_le_of_ne hs hsn
    let piv : Fin (n + 1) := ⟨s, Nat.lt_succ_of_lt hlt⟩
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap piv (Fin.last n)
    let N : Matrix (Fin k) (Fin (n + 1)) ℤ := (snocCol M c).reindex (Equiv.refl (Fin k)) σ
    have hσ_symm : σ.symm = σ := Equiv.swap_inv _ _
    have hN_zero : ∀ (i : Fin k) (j : Fin (n + 1)), s + 1 ≤ (j : ℕ) → N i j = 0 := by
      intro i j hj
      change snocCol M c i (σ.symm j) = 0
      rw [hσ_symm]
      by_cases hjn : j = Fin.last n
      · subst hjn
        rw [Equiv.swap_apply_right]
        change snocCol M c i (Fin.castSucc ⟨s, hlt⟩) = 0
        rw [snocCol_apply_castSucc]
        exact hz i ⟨s, hlt⟩ le_rfl
      · have hjlt : (j : ℕ) < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt)
          (fun h ↦ hjn (Fin.ext h))
        have hjne : j ≠ piv := fun h ↦ by have := congrArg Fin.val h; dsimp [piv] at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hjne hjn]
        change snocCol M c i (Fin.castSucc ⟨j, hjlt⟩) = 0
        rw [snocCol_apply_castSucc]
        exact hz i ⟨j, hjlt⟩ (by dsimp; omega)
    have hN_trunc : truncCols (Nat.succ_le_succ hs) N = snocCol (truncCols hs M) c := by
      ext i j
      rw [truncCols_apply]
      change snocCol M c i (σ.symm (Fin.castLE (Nat.succ_le_succ hs) j)) = _
      rw [hσ_symm]
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · have hcast : Fin.castLE (Nat.succ_le_succ hs) (Fin.last s) = piv := Fin.ext rfl
        rw [hcast, Equiv.swap_apply_left, snocCol_apply_last, snocCol_apply_last]
      · have hjn : Fin.castLE (Nat.succ_le_succ hs) (Fin.castSucc j₀) ≠ Fin.last n := by
          simp [Fin.ext_iff]; omega
        have hjp : Fin.castLE (Nat.succ_le_succ hs) (Fin.castSucc j₀) ≠ piv := by
          simp [Fin.ext_iff, piv, j₀.isLt.ne]
        rw [Equiv.swap_apply_of_ne_of_ne hjp hjn]
        change snocCol M c i (Fin.castSucc (Fin.castLE hs j₀)) = _
        rw [snocCol_apply_castSucc, snocCol_apply_castSucc, truncCols_apply]
    refine ⟨?_, fun r ↦ ?_⟩
    · rw [← hN_trunc, intRank_truncCols_eq (Nat.succ_le_succ hs) N hN_zero, intRank_reindex]
    · rw [← hN_trunc, invFactor_truncCols_eq (Nat.succ_le_succ hs) N hN_zero, invFactor_reindex]

/-- Truncating trailing zero columns preserves `intRank (snocCol M c)`. -/
theorem intRank_snocCol_truncCols_eq {k n s : ℕ} (hs : s ≤ n) (M : Matrix (Fin k) (Fin n) ℤ)
    (c : Fin k → ℤ) (hz : ∀ (i : Fin k) (j : Fin n), s ≤ (j : ℕ) → M i j = 0) :
    intRank (snocCol (truncCols hs M) c) = intRank (snocCol M c) :=
  (invFactor_snocCol_truncCols_core hs M c hz).1

/-- Truncating trailing zero columns preserves `invFactor (snocCol M c)`. -/
theorem invFactor_snocCol_truncCols_eq {k n s : ℕ} (hs : s ≤ n) (M : Matrix (Fin k) (Fin n) ℤ)
    (c : Fin k → ℤ) (hz : ∀ (i : Fin k) (j : Fin n), s ≤ (j : ℕ) → M i j = 0) (r : ℕ) :
    invFactor (snocCol (truncCols hs M) c) r = invFactor (snocCol M c) r :=
  (invFactor_snocCol_truncCols_core hs M c hz).2 r

/-- Truncating trailing zero columns preserves real solvability `(realSolSet M c).Nonempty`. -/
theorem realSolSet_nonempty_truncCols_iff {k n s : ℕ} (hs : s ≤ n)
    (M : Matrix (Fin k) (Fin n) ℤ) (c : Fin k → ℤ)
    (hz : ∀ (i : Fin k) (j : Fin n), s ≤ (j : ℕ) → M i j = 0) :
    (realSolSet (truncCols hs M) c).Nonempty ↔ (realSolSet M c).Nonempty := by
  rw [realSolSet_nonempty_iff_intRank_snocCol_eq, realSolSet_nonempty_iff_intRank_snocCol_eq,
    intRank_snocCol_truncCols_eq hs M c hz, intRank_truncCols_eq hs M hz]

/-- Truncating trailing zero columns preserves `modSubgroup q M`. -/
theorem mem_modSubgroup_truncCols_iff {k n s : ℕ} (q : ℕ) (hs : s ≤ n)
    (M : Matrix (Fin k) (Fin n) ℤ) (c : Fin k → ℤ)
    (hz : ∀ (i : Fin k) (j : Fin n), s ≤ (j : ℕ) → M i j = 0) :
    Matrix.intCastVecHom (Fin k) q c ∈ Matrix.modSubgroup q (truncCols hs M) ↔
      Matrix.intCastVecHom (Fin k) q c ∈ Matrix.modSubgroup q M := by
  simp only [Matrix.mem_modSubgroup_iff, funext_iff, Matrix.modMulVec_apply, Matrix.mulVec,
    dotProduct, Matrix.map_apply, Int.coe_castRingHom, truncCols_apply]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j ↦ if hj : (j : ℕ) < s then x ⟨j, hj⟩ else 0, fun i ↦ ?_⟩
    rw [← hx i]
    refine (Finset.sum_of_injOn (Fin.castLE hs)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).symm
    · intro j _ hj
      have hge : s ≤ (j : ℕ) := Nat.le_of_not_lt fun hlt ↦
        hj ⟨⟨j, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [hz i j hge]
    · intro j _; simp [j.isLt]
  · rintro ⟨x, hx⟩
    refine ⟨fun j ↦ x (Fin.castLE hs j), fun i ↦ ?_⟩
    rw [← hx i]
    refine Finset.sum_of_injOn (Fin.castLE hs)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun _ _ ↦ Finset.mem_univ _) ?_ fun _ _ ↦ rfl
    intro j _ hj
    have hge : s ≤ (j : ℕ) := Nat.le_of_not_lt fun hlt ↦
      hj ⟨⟨j, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [hz i j hge]

private def truncComplementModOfZeroColsEquiv {l m n s q : ℕ} (hs : s ≤ n)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hzB : ∀ (i : Fin l) (j : Fin n), s ≤ (j : ℕ) → B i j = 0)
    (hzA : ∀ (i : Fin m) (j : Fin n), s ≤ (j : ℕ) → A i j = 0) :
    truncComplementMod q B b A a ≃
      truncComplementMod q (truncCols hs B) b (truncCols hs A) a × (Fin (n - s) → ZMod q) := by
  have hsumB : ∀ (x : Fin n → ZMod q) (i : Fin l),
      (∑ k : Fin n, (B i k : ZMod q) * x k) =
        ∑ k : Fin s, (truncCols hs B i k : ZMod q) * x (Fin.castLE hs k) := fun x i ↦ by
    refine (Finset.sum_of_injOn (Fin.castLE hs)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun _ _ ↦ Finset.mem_univ _) ?_ (fun _ _ ↦ rfl)).symm
    intro k _ hk
    have hge : s ≤ (k : ℕ) := Nat.le_of_not_lt fun hlt ↦
      hk ⟨⟨k, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [hzB i k hge]
  have hsumA : ∀ (x : Fin n → ZMod q) (i : Fin m),
      (∑ k : Fin n, (A i k : ZMod q) * x k) =
        ∑ k : Fin s, (truncCols hs A i k : ZMod q) * x (Fin.castLE hs k) := fun x i ↦ by
    refine (Finset.sum_of_injOn (Fin.castLE hs)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun _ _ ↦ Finset.mem_univ _) ?_ (fun _ _ ↦ rfl)).symm
    intro k _ hk
    have hge : s ≤ (k : ℕ) := Nat.le_of_not_lt fun hlt ↦
      hk ⟨⟨k, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [hzA i k hge]
  let combine : (Fin s → ZMod q) → (Fin (n - s) → ZMod q) → (Fin n → ZMod q) :=
    fun x y k ↦ if hk : (k : ℕ) < s then x ⟨k, hk⟩ else y ⟨k - s, by omega⟩
  have hcomb_left : ∀ x y k, combine x y (Fin.castLE hs k) = x k := fun x y k ↦ by
    simp [combine, k.isLt]
  have hcomb_right : ∀ x y (r : Fin (n - s)), combine x y ⟨s + r.val, by omega⟩ = y r := by
    intro x y r
    have hnot : ¬ (s + r.val < s) := by omega
    simp [combine, hnot]
  exact
    { toFun := fun ⟨x, hx⟩ ↦
        (⟨fun k ↦ x (Fin.castLE hs k), by
          rw [mem_truncComplementMod_iff] at hx ⊢
          refine ⟨funext fun i ↦ ?_, fun i ↦ ?_⟩
          · have hi := congrFun hx.1 i
            simpa [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct, hsumB x i] using hi
          · simpa [hsumA x i] using hx.2 i⟩,
          fun r ↦ x ⟨s + r.val, by omega⟩)
      invFun := fun ⟨⟨x, hx⟩, y⟩ ↦
        ⟨combine x y, by
          rw [mem_truncComplementMod_iff] at hx ⊢
          refine ⟨funext fun i ↦ ?_, fun i ↦ ?_⟩
          · have hi := congrFun hx.1 i
            rw [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct]
            simp_rw [Matrix.map_apply, Int.coe_castRingHom]
            rw [hsumB (combine x y) i]
            simpa [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct, hcomb_left] using hi
          · rw [hsumA (combine x y) i]
            simpa [hcomb_left] using hx.2 i⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| funext fun k ↦ by
        dsimp only [combine]
        split_ifs with hk
        · rfl
        · congr 1; ext; dsimp only; omega
      right_inv := fun ⟨⟨x, hx⟩, y⟩ ↦ Prod.ext (Subtype.ext <| funext fun k ↦ hcomb_left x y k)
        (funext fun r ↦ hcomb_right x y r) }

/-- **Column-dimension reduction (`Manuscript.tex`, lines 614--637):** for any `(B, b, A, a)`,
letting `s := intRank (stackRows B A)` (`hs : s ≤ n`), there exist
`BStar : Matrix (Fin l) (Fin s) ℤ` and `AStar : Matrix (Fin m) (Fin s) ℤ` with
`intRank (stackRows BStar AStar) = s`, preserving `subRank`, `IsCentralSubset`, `dJFactor`,
`tildeDJ`, `lcmPeriod`, `thresholdQ0`, and scaling `truncComplementCard`, `charQuasiPoly`, and
`constituentPoly` by `q^(n - s)` / `X^(n - s)`. -/
theorem exists_colReduced_system {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) :
    let s := intRank (stackRows B A)
    s ≤ n ∧ ∃ (BStar : Matrix (Fin l) (Fin s) ℤ) (AStar : Matrix (Fin m) (Fin s) ℤ),
      intRank (stackRows BStar AStar) = s ∧
      (∀ J, subRank BStar AStar J = subRank B A J) ∧
      (∀ J, IsCentralSubset BStar b AStar a J ↔ IsCentralSubset B b A a J) ∧
      (∀ q J, dJFactor q BStar AStar J = dJFactor q B A J) ∧
      (∀ q J, tildeDJ q BStar b AStar a J = tildeDJ q B b A a J) ∧
      lcmPeriod BStar b AStar a = lcmPeriod B b A a ∧
      thresholdQ0 BStar b AStar a = thresholdQ0 B b A a ∧
      (∀ q : ℕ, 0 < q →
        truncComplementCard q B b A a =
          truncComplementCard q BStar b AStar a * q ^ (n - s)) ∧
      (∀ q : ℕ, charQuasiPoly B b A a q =
        charQuasiPoly BStar b AStar a q * (q : ℤ) ^ (n - s)) ∧
      (∀ k : ℕ, constituentPoly B b A a k =
        constituentPoly BStar b AStar a k * Polynomial.X ^ (n - s)) := by
  intro s
  have hs : s ≤ n := intRank_le_right (stackRows B A)
  obtain ⟨P, U, hSNF⟩ := exists_rect_snf_invFactor (stackRows B A)
  have hmul : stackRows B A * (U : Matrix (Fin n) (Fin n) ℤ) =
      (↑P⁻¹ : Matrix (Fin (l + m)) (Fin (l + m)) ℤ) *
        Matrix.rectDiagonal (l + m) n
          (fun i : Fin s ↦ invFactor (stackRows B A) i) := by
    rw [← hSNF, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mul]
  have hzero_stack : ∀ (i : Fin (l + m)) (j : Fin n), s ≤ (j : ℕ) →
      (stackRows B A * (U : Matrix (Fin n) (Fin n) ℤ)) i j = 0 := by
    intro i j hj
    rw [hmul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : (r : ℕ) ≠ (j : ℕ) ∨ ¬ (r : ℕ) < s := by
      by_cases hrs : (r : ℕ) < s
      · left; omega
      · right; exact hrs
    have hdiag_zero : (Matrix.rectDiagonal (l + m) n
        (fun i : Fin s ↦ invFactor (stackRows B A) i)) r j = 0 := by
      rw [Matrix.rectDiagonal_def, Matrix.of_apply, dite_eq_right]
      rintro ⟨h1, h2⟩
      rcases hne with hne | hnot
      · exact hne h1
      · exact hnot h2
    rw [hdiag_zero, mul_zero]
  let BU := B * (U : Matrix (Fin n) (Fin n) ℤ)
  let AU := A * (U : Matrix (Fin n) (Fin n) ℤ)
  have hzB : ∀ (i : Fin l) (j : Fin n), s ≤ (j : ℕ) → BU i j = 0 := fun i j hj ↦ by
    have h := hzero_stack (finSumFinEquiv (Sum.inl i)) j hj
    rwa [← stackRows_mul, stackRows_apply_inl] at h
  have hzA : ∀ (i : Fin m) (j : Fin n), s ≤ (j : ℕ) → AU i j = 0 := fun i j hj ↦ by
    have h := hzero_stack (finSumFinEquiv (Sum.inr i)) j hj
    rwa [← stackRows_mul, stackRows_apply_inr] at h
  let BStar := truncCols hs BU
  let AStar := truncCols hs AU
  have hstack_trunc : stackRows BStar AStar = truncCols hs (stackRows BU AU) := by
    ext r j
    cases hr : finSumFinEquiv.symm r with
    | inl i₁ =>
      have hr' : r = finSumFinEquiv (Sum.inl i₁) := by rw [← hr, Equiv.apply_symm_apply]
      subst hr'
      rw [stackRows_apply_inl, truncCols_apply, stackRows_apply_inl]
      rfl
    | inr i₂ =>
      have hr' : r = finSumFinEquiv (Sum.inr i₂) := by rw [← hr, Equiv.apply_symm_apply]
      subst hr'
      rw [stackRows_apply_inr, truncCols_apply, stackRows_apply_inr]
      rfl
  have hstack_zero : ∀ (r : Fin (l + m)) (j : Fin n), s ≤ (j : ℕ) →
      (stackRows BU AU) r j = 0 := fun r j hj ↦ by
    cases hr : finSumFinEquiv.symm r with
    | inl i₁ =>
      have hr' : r = finSumFinEquiv (Sum.inl i₁) := by rw [← hr, Equiv.apply_symm_apply]
      subst hr'; rw [stackRows_apply_inl]; exact hzB i₁ j hj
    | inr i₂ =>
      have hr' : r = finSumFinEquiv (Sum.inr i₂) := by rw [← hr, Equiv.apply_symm_apply]
      subst hr'; rw [stackRows_apply_inr]; exact hzA i₂ j hj
  have hrank_stack : intRank (stackRows BStar AStar) = s := by
    rw [hstack_trunc, intRank_truncCols_eq hs _ hstack_zero, stackRows_mul]
    simpa using intRank_unit_mul_unit (1 : GL (Fin (l + m)) ℤ) (stackRows B A) U
  have htrunc_eq : ∀ J : Finset (Fin m),
      truncMatrix BStar AStar J = truncCols hs (truncMatrix BU AU J) := fun J ↦ by
    ext i j
    simp only [truncCols_apply, truncMatrix_apply]
    cases finSumFinEquiv.symm i <;> rfl
  have htrunc_zero : ∀ (J : Finset (Fin m)) (i : Fin (l + J.card)) (j : Fin n), s ≤ (j : ℕ) →
      truncMatrix BU AU J i j = 0 := fun J i j hj ↦ by
    simp only [truncMatrix_apply]
    cases finSumFinEquiv.symm i with
    | inl i₁ => exact hzB i₁ j hj
    | inr i₂ => exact hzA (J.orderEmbOfFin rfl i₂) j hj
  have hsubRank : ∀ J, subRank BStar AStar J = subRank B A J := fun J ↦ by
    rw [← intRank_truncMatrix_eq_subRank, htrunc_eq J,
      intRank_truncCols_eq hs _ (htrunc_zero J), intRank_truncMatrix_eq_subRank,
      subRank_mul_unit]
  have hcent : ∀ J, IsCentralSubset BStar b AStar a J ↔ IsCentralSubset B b A a J := fun J ↦ by
    rw [isCentralSubset_iff_intRank_truncAugMatrix_eq, truncAugMatrix_def, htrunc_eq J,
      intRank_snocCol_truncCols_eq hs _ _ (htrunc_zero J),
      intRank_truncCols_eq hs _ (htrunc_zero J),
      ← truncAugMatrix_def, ← isCentralSubset_iff_intRank_truncAugMatrix_eq,
      isCentralSubset_mul_unit_iff]
  have hdJ : ∀ q J, dJFactor q BStar AStar J = dJFactor q B A J := fun q J ↦ by
    have hrank : intRank (truncCols hs (truncMatrix BU AU J)) = intRank (truncMatrix BU AU J) :=
      intRank_truncCols_eq hs _ (htrunc_zero J)
    have hinv : ∀ j : ℕ, invFactor (truncCols hs (truncMatrix BU AU J)) j =
        invFactor (truncMatrix BU AU J) j := fun j ↦
      invFactor_truncCols_eq hs _ (htrunc_zero J) j
    have hdJ_BU : dJFactor q BU AU J = dJFactor q B A J := dJFactor_mul_unit q B A U J
    rw [← hdJ_BU, dJFactor_def, dJFactor_def, htrunc_eq J,
      Fin.prod_univ_eq_prod_range (fun j ↦ q.gcd (invFactor _ j).natAbs),
      Fin.prod_univ_eq_prod_range (fun j ↦ q.gcd (invFactor (truncMatrix BU AU J) j).natAbs),
      hrank]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [hinv j]
  have htilde : ∀ q J, tildeDJ q BStar b AStar a J = tildeDJ q B b A a J := fun q J ↦ by
    classical
    have htilde_BU : tildeDJ q BU b AU a J = tildeDJ q B b A a J := tildeDJ_mul_unit q B b A a U J
    have hdJ_BU : dJFactor q BU AU J = dJFactor q B A J := dJFactor_mul_unit q B A U J
    rw [← htilde_BU, tildeDJ_def, tildeDJ_def, hdJ q J, hdJ_BU]
    simp only [truncAugMatrix_def, htrunc_eq J,
      intRank_snocCol_truncCols_eq hs _ _ (htrunc_zero J),
      invFactor_truncCols_eq hs _ (htrunc_zero J),
      invFactor_snocCol_truncCols_eq hs _ _ (htrunc_zero J)]
  have hcent_BU : ∀ J, IsCentralSubset BU b AU a J ↔ IsCentralSubset B b A a J :=
    fun J ↦ isCentralSubset_mul_unit_iff B b A a U J
  have hlcm : lcmPeriod BStar b AStar a = lcmPeriod B b A a := by
    classical
    rw [← lcmPeriod_mul_unit B b A a U, lcmPeriod_def, lcmPeriod_def]
    have hfilt : (Finset.univ.filter (IsCentralSubset BStar b AStar a)) =
        Finset.univ.filter (IsCentralSubset BU b AU a) := by
      ext J; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcent J, hcent_BU J]
    rw [hfilt]
    refine Finset.lcm_congr rfl fun J _ ↦ ?_
    rw [htrunc_eq J, maxInvFactor_truncCols_eq hs _ (htrunc_zero J)]
  have hq0 : thresholdQ0 BStar b AStar a = thresholdQ0 B b A a := by
    classical
    rw [← thresholdQ0_mul_unit B b A a U, thresholdQ0_def, thresholdQ0_def]
    have hfilt : (Finset.univ.filter fun J ↦ ¬ IsCentralSubset BStar b AStar a J) =
        Finset.univ.filter fun J ↦ ¬ IsCentralSubset BU b AU a J := by
      ext J; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcent J, hcent_BU J]
    rw [hfilt]
    refine Finset.sup_congr rfl fun J _ ↦ ?_
    rw [truncAugMatrix_def, truncAugMatrix_def, htrunc_eq J,
      maxInvFactor_def, maxInvFactor_def,
      intRank_snocCol_truncCols_eq hs _ _ (htrunc_zero J),
      invFactor_snocCol_truncCols_eq hs _ _ (htrunc_zero J)]
  refine ⟨hs, BStar, AStar, hrank_stack, hsubRank, hcent, hdJ, htilde, hlcm, hq0,
    fun q hq ↦ ?_, fun q ↦ ?_, fun k ↦ ?_⟩
  · have : NeZero q := ⟨hq.ne'⟩
    rw [← truncComplementCard_mul_unit q B b A a U,
      truncComplementCard_def, truncComplementCard_def,
      Nat.card_congr (truncComplementModOfZeroColsEquiv hs BU b AU a hzB hzA),
      Nat.card_prod, Nat.card_fun, Nat.card_zmod q, Nat.card_fin]
  · classical
    rw [charQuasiPoly_def, charQuasiPoly_def]
    have hfilt : Finset.univ.filter (IsCentralSubset B b A a) =
        Finset.univ.filter (IsCentralSubset BStar b AStar a) := by
      ext J; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcent J]
    rw [hfilt, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hJle : subRank B A J ≤ s := by
      rw [show s = subRank B A Finset.univ from intRank_stackRows_eq_subRank_univ B A]
      exact subRank_mono B A (Finset.subset_univ J)
    have hpow : (q : ℤ) ^ (n - subRank B A J) = (q : ℤ) ^ (s - subRank BStar AStar J) *
        (q : ℤ) ^ (n - s) := by
      rw [hsubRank J, ← pow_add, Nat.add_comm (s - subRank B A J),
        Nat.sub_add_sub_cancel hs hJle]
    rw [htilde q J, hpow]; ring
  · classical
    rw [constituentPoly_def, constituentPoly_def]
    have hfilt : Finset.univ.filter (IsCentralSubset B b A a) =
        Finset.univ.filter (IsCentralSubset BStar b AStar a) := by
      ext J; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcent J]
    rw [hfilt, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hJle : subRank B A J ≤ s := by
      rw [show s = subRank B A Finset.univ from intRank_stackRows_eq_subRank_univ B A]
      exact subRank_mono B A (Finset.subset_univ J)
    have hpow : Polynomial.X ^ (n - subRank B A J) =
        Polynomial.X ^ (s - subRank BStar AStar J) * (Polynomial.X : Polynomial ℤ) ^ (n - s) := by
      rw [hsubRank J, ← pow_add, Nat.add_comm (s - subRank B A J),
        Nat.sub_add_sub_cancel hs hJle]
    rw [htilde k J, hpow]; ring

end ColumnReduction

end Papers.arxiv_2601_02912
