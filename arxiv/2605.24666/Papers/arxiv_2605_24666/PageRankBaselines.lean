module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyukpyo Hong, Qin Li, Matthew J. Colbrook,
   Hanbaek Lyu, "Finding Koopman Invariant Subspaces via Personalized PageRank",
   arXiv:2605.24666, https://arxiv.org/abs/2605.24666. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24666.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Auxiliary Block-Triangular PageRank and Multi-Seed PPR Baselines

Closed-form auxiliary PageRank/Personalized PageRank (PPR) separation gaps and baseline bounds on
the block-lower-triangular reference chain `P^{(0)} = zeroTopRightAndRenorm hN P`, formalized
under standard Lean axioms:

1. **Closed-form auxiliary gaps**: block-lower-triangular inversion of `(I - α P^{(0)})⁻¹`,
   effective seed weights `effectiveSeedWeight`, closed-form standard PR gap
   `prGap_zeroTopRight_eq`, vanishing bottom-block PPR mass
   `multiSeedPprVec_zeroTopRight_bottom_eq_zero`, and closed-form PPR gap `pprGap_zeroTopRight_eq`.
2. **Standard PR and multi-seed PPR baselines**: bottom-block leakage upper bound
   `prVec_zeroTopRight_bottom_le`, top-block lower bound `prVec_zeroTopRight_top_ge`,
   auxiliary PR gap lower bound `prGap_zeroTopRight_ge`, and top-block PPR identity
   `multiSeedPprVec_zeroTopRight_top_eq`.

## Source correspondence

- `neurips_2026_ver-for-arXiv-3.tex` (`arXiv:2605.24666`), Section
  `\label{sec:lemmas}` and Appendix `\label{sec:detection_proofs}`:
  - `\label{lem:gaps-closed-form}`: `dampedResolvent_zeroTopRight_blocks`,
    `one_le_effectiveSeedWeight`, `prGap_zeroTopRight_eq`,
    `multiSeedPprVec_zeroTopRight_bottom_eq_zero`, `pprGap_zeroTopRight_eq`.
  - `\label{lem:pagerank-combined}`: `prVec_zeroTopRight_bottom_le`, `prVec_zeroTopRight_top_ge`,
    `prGap_zeroTopRight_ge`.
  - `\label{lem:ppr-combined}`: `multiSeedPprVec_zeroTopRight_top_eq`,
    `multiSeedPprVec_zeroTopRight_bottom_eq_zero`, `pprGap_zeroTopRight_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function
open scoped ComplexOrder Matrix NNReal

namespace Papers.arxiv_2605_24666

/-! ### Block-Matrix and Operator-Norm Helpers -/

section Helpers

private lemma sum_fin_split {A : Type*} [AddCommMonoid A] {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (f : Fin Ntilde → A) :
    ∑ k : Fin Ntilde, f k =
      (∑ i : Fin N, f (i.castLE hN)) + (∑ j : Fin (Ntilde - N), f ⟨N + j.val, by omega⟩) := by
  rw [← Equiv.sum_comp (finCongr (Nat.add_sub_cancel' hN)) f, Fin.sum_univ_add]; rfl

private lemma castLE_ne_add {N Ntilde : ℕ} (hN : N ≤ Ntilde) (i : Fin N)
    (j : Fin (Ntilde - N)) : i.castLE hN ≠ ⟨N + j.val, by omega⟩ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castLE] at hv
  omega

private lemma topLeftBlock_one {R : Type*} [Zero R] [One R] {N Ntilde : ℕ} (hN : N ≤ Ntilde) :
    topLeftBlock hN (1 : Matrix (Fin Ntilde) (Fin Ntilde) R) = 1 := by
  ext i j
  simp [topLeftBlock_apply, Matrix.one_apply, Fin.ext_iff]

private lemma bottomRightBlock_one {R : Type*} [Zero R] [One R] {N Ntilde : ℕ}
    (hN : N ≤ Ntilde) :
    bottomRightBlock hN (1 : Matrix (Fin Ntilde) (Fin Ntilde) R) = 1 := by
  ext i j
  simp [bottomRightBlock_apply, Matrix.one_apply, Fin.ext_iff]

private lemma bottomLeftBlock_one {R : Type*} [Zero R] [One R] {N Ntilde : ℕ}
    (hN : N ≤ Ntilde) :
    bottomLeftBlock hN (1 : Matrix (Fin Ntilde) (Fin Ntilde) R) = 0 := by
  ext i j
  simp [bottomLeftBlock_apply, (castLE_ne_add hN j i).symm]

private lemma topLeftBlock_sub {R : Type*} [Sub R] {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (A B : Matrix (Fin Ntilde) (Fin Ntilde) R) :
    topLeftBlock hN (A - B) = topLeftBlock hN A - topLeftBlock hN B := rfl

private lemma bottomLeftBlock_sub {R : Type*} [Sub R] {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (A B : Matrix (Fin Ntilde) (Fin Ntilde) R) :
    bottomLeftBlock hN (A - B) = bottomLeftBlock hN A - bottomLeftBlock hN B := rfl

private lemma bottomRightBlock_sub {R : Type*} [Sub R] {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (A B : Matrix (Fin Ntilde) (Fin Ntilde) R) :
    bottomRightBlock hN (A - B) = bottomRightBlock hN A - bottomRightBlock hN B := rfl

private lemma topLeftBlock_smul {R : Type*} [SMul ℝ R] {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (c : ℝ) (A : Matrix (Fin Ntilde) (Fin Ntilde) R) :
    topLeftBlock hN (c • A) = c • topLeftBlock hN A := rfl

private lemma bottomLeftBlock_smul {R : Type*} [SMul ℝ R] {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (c : ℝ) (A : Matrix (Fin Ntilde) (Fin Ntilde) R) :
    bottomLeftBlock hN (c • A) = c • bottomLeftBlock hN A := rfl

private lemma bottomRightBlock_smul {R : Type*} [SMul ℝ R] {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (c : ℝ) (A : Matrix (Fin Ntilde) (Fin Ntilde) R) :
    bottomRightBlock hN (c • A) = c • bottomRightBlock hN A := rfl

private lemma topLeftBlock_mul_of_topRight_eq_zero {R : Type*} [NonUnitalNonAssocSemiring R]
    {N Ntilde : ℕ} (hN : N ≤ Ntilde) {A B : Matrix (Fin Ntilde) (Fin Ntilde) R}
    (hA : topRightBlock hN A = 0) :
    topLeftBlock hN (A * B) = topLeftBlock hN A * topLeftBlock hN B := by
  ext i j
  simp only [topLeftBlock_apply, Matrix.mul_apply, sum_fin_split hN]
  have hzero : ∑ k : Fin (Ntilde - N),
      A (i.castLE hN) ⟨N + k.val, by omega⟩ * B ⟨N + k.val, by omega⟩ (j.castLE hN) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      have hik : A (i.castLE hN) ⟨N + k.val, by omega⟩ = 0 := by
        simpa [topRightBlock_apply] using congrFun (congrFun hA i) k
      rw [hik, zero_mul]
  rw [hzero, add_zero]

private lemma bottomLeftBlock_mul {R : Type*} [NonUnitalNonAssocSemiring R]
    {N Ntilde : ℕ} (hN : N ≤ Ntilde) (A B : Matrix (Fin Ntilde) (Fin Ntilde) R) :
    bottomLeftBlock hN (A * B) =
      bottomLeftBlock hN A * topLeftBlock hN B + bottomRightBlock hN A * bottomLeftBlock hN B := by
  ext i j
  simp only [bottomLeftBlock_apply, Matrix.mul_apply, Matrix.add_apply, topLeftBlock_apply,
    bottomRightBlock_apply, sum_fin_split hN]

private lemma bottomRightBlock_mul_of_topRight_eq_zero {R : Type*} [NonUnitalNonAssocSemiring R]
    {N Ntilde : ℕ} (hN : N ≤ Ntilde) {A B : Matrix (Fin Ntilde) (Fin Ntilde) R}
    (hB : topRightBlock hN B = 0) :
    bottomRightBlock hN (A * B) = bottomRightBlock hN A * bottomRightBlock hN B := by
  ext i j
  simp only [bottomRightBlock_apply, Matrix.mul_apply, sum_fin_split hN]
  have hzero : ∑ k : Fin N,
      A ⟨N + i.val, by omega⟩ (k.castLE hN) * B (k.castLE hN) ⟨N + j.val, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      have hkj : B (k.castLE hN) ⟨N + j.val, by omega⟩ = 0 := by
        simpa [topRightBlock_apply] using congrFun (congrFun hB k) j
      rw [hkj, mul_zero]
  rw [hzero, zero_add]

open scoped Matrix.Norms.Operator in
/-- Each absolute row sum is bounded above by the `L^∞` operator norm. -/
lemma rowSumAbs_le_linfty_opNorm {𝕜 m n : Type*} [SeminormedAddCommGroup 𝕜]
    [Fintype m] [Fintype n] (A : Matrix m n 𝕜) (i : m) : rowSumAbs A i ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hi : ∑ j : n, ‖A i j‖₊ ≤ Finset.univ.sup fun a : m ↦ ∑ b : n, ‖A a b‖₊ :=
    Finset.le_sup (f := fun a : m ↦ ∑ b : n, ‖A a b‖₊) (Finset.mem_univ i)
  have hi' : ((∑ j : n, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤
      ((Finset.univ.sup fun a : m ↦ ∑ b : n, ‖A a b‖₊ : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.mpr hi
  simpa [coe_nnNorm, rowSumAbs_def] using hi'

open scoped Matrix.Norms.Operator in
/-- Uniform bound on absolute row sums implies an `L^∞` operator-norm bound. -/
lemma linfty_opNorm_le_of_rowSumAbs_le {𝕜 m n : Type*} [SeminormedAddCommGroup 𝕜]
    [Fintype m] [Fintype n] {A : Matrix m n 𝕜} {r : ℝ} (hr : 0 ≤ r)
    (hrow : ∀ i : m, rowSumAbs A i ≤ r) : ‖A‖ ≤ r := by
  calc
    ‖A‖ = ((Finset.univ.sup fun a : m ↦ ∑ b : n, ‖A a b‖₊ : ℝ≥0) : ℝ) :=
      Matrix.linfty_opNorm_def A
    _ ≤ ((⟨r, hr⟩ : ℝ≥0) : ℝ) := by
      refine NNReal.coe_le_coe.mpr (Finset.sup_le fun a _ ↦ ?_)
      have ha : ((∑ b : n, ‖A a b‖₊ : ℝ≥0) : ℝ) ≤ ((⟨r, hr⟩ : ℝ≥0) : ℝ) := by
        simpa [coe_nnNorm, rowSumAbs_def] using hrow a
      exact NNReal.coe_le_coe.mp ha
    _ = r := rfl

open scoped Matrix.Norms.Operator in
/-- Row-stochastic matrices have `L^∞` operator norm at most `1`. -/
lemma linfty_opNorm_le_one_of_mem_rowStochastic {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ (Fin n)) : ‖Q‖ ≤ 1 :=
  linfty_opNorm_le_of_rowSumAbs_le zero_le_one fun i ↦ by
    have hnn : ∀ a b, 0 ≤ Q a b := fun a b ↦ Matrix.nonneg_of_mem_rowStochastic hQ
    simpa [rowSumAbs_def, Real.norm_of_nonneg (hnn _ _)] using
      (Matrix.sum_row_of_mem_rowStochastic hQ i).le

open scoped Matrix.Norms.Operator in
/-- The bottom-right block of a row-stochastic matrix has `L^∞` operator norm at most `1`. -/
lemma linfty_opNorm_bottomRightBlock_le_one {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde)) :
    ‖bottomRightBlock hN P‖ ≤ 1 := by
  refine linfty_opNorm_le_of_rowSumAbs_le zero_le_one fun i ↦ ?_
  have hnn : ∀ a b, 0 ≤ P a b := fun a b ↦ Matrix.nonneg_of_mem_rowStochastic hP
  simp only [rowSumAbs_def, bottomRightBlock_apply, Real.norm_of_nonneg (hnn _ _)]
  calc
    ∑ j : Fin (Ntilde - N), P ⟨N + i.val, by omega⟩ ⟨N + j.val, by omega⟩
        ≤ (∑ k : Fin N, P ⟨N + i.val, by omega⟩ (k.castLE hN)) +
            (∑ j : Fin (Ntilde - N), P ⟨N + i.val, by omega⟩ ⟨N + j.val, by omega⟩) :=
          le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ hnn _ _)
    _ = ∑ l : Fin Ntilde, P ⟨N + i.val, by omega⟩ l := (sum_fin_split hN _).symm
    _ = 1 := Matrix.sum_row_of_mem_rowStochastic hP ⟨N + i.val, by omega⟩

private lemma inf'_const_mul {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {c : ℝ} (hc : 0 < c)
    (f : ι → ℝ) : s.inf' hs (fun i ↦ c * f i) = c * s.inf' hs f := by
  refine le_antisymm ?_ (Finset.le_inf' hs _ fun i hi ↦
    mul_le_mul_of_nonneg_left (Finset.inf'_le f hi) hc.le)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' hs f
  calc
    s.inf' hs (fun j ↦ c * f j) ≤ c * f i := Finset.inf'_le (fun j ↦ c * f j) hi
    _ = c * s.inf' hs f := by rw [hmin]

private lemma sup'_const_mul {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {c : ℝ} (hc : 0 < c)
    (f : ι → ℝ) : s.sup' hs (fun i ↦ c * f i) = c * s.sup' hs f := by
  refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hc.le) ?_
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  calc
    c * s.sup' hs f = c * f i := by rw [hmax]
    _ ≤ s.sup' hs (fun j ↦ c * f j) := Finset.le_sup' (fun j ↦ c * f j) hi

end Helpers

/-! ### 1. Closed-Form Auxiliary Gaps -/

section ClosedFormGaps

private lemma topRightBlock_pow_zeroTopRight_eq_zero {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ) :
    ∀ k : ℕ, topRightBlock hN ((zeroTopRightAndRenorm hN P) ^ k) = 0
  | 0 => by
    ext i j
    simp [topRightBlock_apply, castLE_ne_add hN i j]
  | k + 1 => by
    have ih := topRightBlock_pow_zeroTopRight_eq_zero hN P k
    ext i j
    rw [pow_succ', topRightBlock_apply, Matrix.mul_apply, sum_fin_split hN]
    have h1 : ∑ u : Fin N,
        zeroTopRightAndRenorm hN P (i.castLE hN) (u.castLE hN) *
          ((zeroTopRightAndRenorm hN P) ^ k) (u.castLE hN) ⟨N + j.val, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by
        have hu : ((zeroTopRightAndRenorm hN P) ^ k)
            (u.castLE hN) ⟨N + j.val, by omega⟩ = 0 := by
          simpa [topRightBlock_apply] using congrFun (congrFun ih u) j
        rw [hu, mul_zero]
    have h2 : ∑ w : Fin (Ntilde - N),
        zeroTopRightAndRenorm hN P (i.castLE hN) ⟨N + w.val, by omega⟩ *
          ((zeroTopRightAndRenorm hN P) ^ k) ⟨N + w.val, by omega⟩
            ⟨N + j.val, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun w _ ↦ by
        have hw : zeroTopRightAndRenorm hN P (i.castLE hN) ⟨N + w.val, by omega⟩ = 0 := by
          simp
        rw [hw, zero_mul]
    rw [h1, h2, add_zero, Matrix.zero_apply]

open scoped Matrix.Norms.Operator in
/-- Block-lower-triangular inversion of `(I - α P^{(0)})⁻¹` for `P^{(0)} = zeroTopRightAndRenorm`.
-/
theorem dampedResolvent_zeroTopRight_blocks {N Ntilde : ℕ} (hN_lt : N < Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let P0 := zeroTopRightAndRenorm hN_lt.le P
    let R11 := dampedResolvent (topLeftBlock hN_lt.le P0) α
    let R22 := dampedResolvent (bottomRightBlock hN_lt.le P0) α
    topLeftBlock hN_lt.le (dampedResolvent P0 α) = R11 ∧
      topRightBlock hN_lt.le (dampedResolvent P0 α) = 0 ∧
      bottomLeftBlock hN_lt.le (dampedResolvent P0 α) =
        α • (R22 * bottomLeftBlock hN_lt.le P0 * R11) ∧
      bottomRightBlock hN_lt.le (dampedResolvent P0 α) = R22 := by
  intro P0 R11 R22
  have hP0_sto : P0 ∈ Matrix.rowStochastic ℝ (Fin Ntilde) :=
    zeroTopRightAndRenorm_mem_rowStochastic hN_lt.le hP hpos
  have hP11_sto : topLeftBlock hN_lt.le P0 ∈ Matrix.rowStochastic ℝ (Fin N) :=
    topLeftBlock_zeroTopRightAndRenorm_mem_rowStochastic hN_lt.le hP hpos
  have hP0_norm : ‖P0‖ ≤ 1 := linfty_opNorm_le_one_of_mem_rowStochastic hP0_sto
  have hP11_norm : ‖topLeftBlock hN_lt.le P0‖ ≤ 1 :=
    linfty_opNorm_le_one_of_mem_rowStochastic hP11_sto
  have hP22_norm : ‖bottomRightBlock hN_lt.le P0‖ ≤ 1 := by
    rw [bottomRightBlock_zeroTopRightAndRenorm]
    exact linfty_opNorm_bottomRightBlock_le_one hN_lt.le hP
  have hTR : topRightBlock hN_lt.le (dampedResolvent P0 α) = 0 := by
    ext i j
    rw [topRightBlock_apply, dampedResolvent_eq_tsum hP0_norm hα0.le (by linarith)]
    have hterm : ∀ k : ℕ, α ^ k * (P0 ^ k) (i.castLE hN_lt.le) ⟨N + j.val, by omega⟩ = 0 :=
      fun k ↦ by
        have hk : (P0 ^ k) (i.castLE hN_lt.le) ⟨N + j.val, by omega⟩ = 0 := by
          simpa [topRightBlock_apply] using
            congrFun (congrFun (topRightBlock_pow_zeroTopRight_eq_zero hN_lt.le P k) i) j
        rw [hk, mul_zero]
    simp [hterm]
  have hu0 : IsUnit (1 - α • P0) :=
    isUnit_one_sub_smul_of_linfty_opNorm_le hP0_norm hα0.le (by linarith)
  have hu11 : IsUnit (1 - α • topLeftBlock hN_lt.le P0) :=
    isUnit_one_sub_smul_of_linfty_opNorm_le hP11_norm hα0.le (by linarith)
  have hu22 : IsUnit (1 - α • bottomRightBlock hN_lt.le P0) :=
    isUnit_one_sub_smul_of_linfty_opNorm_le hP22_norm hα0.le (by linarith)
  have hdet0 : IsUnit (1 - α • P0).det := (Matrix.isUnit_iff_isUnit_det _).mp hu0
  have hdet11 : IsUnit (1 - α • topLeftBlock hN_lt.le P0).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu11
  have hdet22 : IsUnit (1 - α • bottomRightBlock hN_lt.le P0).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu22
  have hmul0 : (1 - α • P0) * dampedResolvent P0 α = 1 :=
    Matrix.mul_nonsing_inv _ hdet0
  have hTR1 : topRightBlock hN_lt.le (1 - α • P0) = 0 := by
    ext i j
    have hij : (1 : Matrix (Fin Ntilde) (Fin Ntilde) ℝ)
        (i.castLE hN_lt.le) ⟨N + j.val, by omega⟩ = 0 := by
      simp [castLE_ne_add hN_lt.le i j]
    have hpij : P0 (i.castLE hN_lt.le) ⟨N + j.val, by omega⟩ = 0 := by
      dsimp only [P0]
      simp
    rw [topRightBlock_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hij, hpij,
      mul_zero, sub_zero, Matrix.zero_apply]
  have hTL : topLeftBlock hN_lt.le (dampedResolvent P0 α) = R11 := by
    have h1 : (1 - α • topLeftBlock hN_lt.le P0) *
        topLeftBlock hN_lt.le (dampedResolvent P0 α) = 1 := by
      calc
        (1 - α • topLeftBlock hN_lt.le P0) * topLeftBlock hN_lt.le (dampedResolvent P0 α)
            = topLeftBlock hN_lt.le (1 - α • P0) *
                topLeftBlock hN_lt.le (dampedResolvent P0 α) := by
              rw [topLeftBlock_sub, topLeftBlock_one, topLeftBlock_smul]
        _ = topLeftBlock hN_lt.le ((1 - α • P0) * dampedResolvent P0 α) :=
              (topLeftBlock_mul_of_topRight_eq_zero hN_lt.le hTR1).symm
        _ = topLeftBlock hN_lt.le 1 := by rw [hmul0]
        _ = 1 := topLeftBlock_one hN_lt.le
    calc
      topLeftBlock hN_lt.le (dampedResolvent P0 α)
          = 1 * topLeftBlock hN_lt.le (dampedResolvent P0 α) := (Matrix.one_mul _).symm
      _ = ((1 - α • topLeftBlock hN_lt.le P0)⁻¹ * (1 - α • topLeftBlock hN_lt.le P0)) *
            topLeftBlock hN_lt.le (dampedResolvent P0 α) := by
          rw [Matrix.nonsing_inv_mul _ hdet11]
      _ = R11 * ((1 - α • topLeftBlock hN_lt.le P0) *
            topLeftBlock hN_lt.le (dampedResolvent P0 α)) := by
          rw [← dampedResolvent_def, Matrix.mul_assoc]
      _ = R11 := by rw [h1, Matrix.mul_one]
  have hBR : bottomRightBlock hN_lt.le (dampedResolvent P0 α) = R22 := by
    have h1 : (1 - α • bottomRightBlock hN_lt.le P0) *
        bottomRightBlock hN_lt.le (dampedResolvent P0 α) = 1 := by
      calc
        (1 - α • bottomRightBlock hN_lt.le P0) *
            bottomRightBlock hN_lt.le (dampedResolvent P0 α)
            = bottomRightBlock hN_lt.le (1 - α • P0) *
                bottomRightBlock hN_lt.le (dampedResolvent P0 α) := by
              rw [bottomRightBlock_sub, bottomRightBlock_one, bottomRightBlock_smul]
        _ = bottomRightBlock hN_lt.le ((1 - α • P0) * dampedResolvent P0 α) :=
              (bottomRightBlock_mul_of_topRight_eq_zero hN_lt.le hTR).symm
        _ = bottomRightBlock hN_lt.le 1 := by rw [hmul0]
        _ = 1 := bottomRightBlock_one hN_lt.le
    calc
      bottomRightBlock hN_lt.le (dampedResolvent P0 α)
          = 1 * bottomRightBlock hN_lt.le (dampedResolvent P0 α) := (Matrix.one_mul _).symm
      _ = ((1 - α • bottomRightBlock hN_lt.le P0)⁻¹ *
            (1 - α • bottomRightBlock hN_lt.le P0)) *
            bottomRightBlock hN_lt.le (dampedResolvent P0 α) := by
          rw [Matrix.nonsing_inv_mul _ hdet22]
      _ = R22 * ((1 - α • bottomRightBlock hN_lt.le P0) *
            bottomRightBlock hN_lt.le (dampedResolvent P0 α)) := by
          rw [← dampedResolvent_def, Matrix.mul_assoc]
      _ = R22 := by rw [h1, Matrix.mul_one]
  have hBL : bottomLeftBlock hN_lt.le (dampedResolvent P0 α) =
      α • (R22 * bottomLeftBlock hN_lt.le P0 * R11) := by
    have h0 : (-α • bottomLeftBlock hN_lt.le P0) * R11 +
        (1 - α • bottomRightBlock hN_lt.le P0) *
          bottomLeftBlock hN_lt.le (dampedResolvent P0 α) = 0 := by
      have hbl1 : bottomLeftBlock hN_lt.le (1 - α • P0) =
          -α • bottomLeftBlock hN_lt.le P0 := by
        rw [bottomLeftBlock_sub, bottomLeftBlock_one, bottomLeftBlock_smul, zero_sub, neg_smul]
      calc
        (-α • bottomLeftBlock hN_lt.le P0) * R11 +
            (1 - α • bottomRightBlock hN_lt.le P0) *
              bottomLeftBlock hN_lt.le (dampedResolvent P0 α)
            = bottomLeftBlock hN_lt.le (1 - α • P0) *
                topLeftBlock hN_lt.le (dampedResolvent P0 α) +
              bottomRightBlock hN_lt.le (1 - α • P0) *
                bottomLeftBlock hN_lt.le (dampedResolvent P0 α) := by
              rw [hbl1, hTL, bottomRightBlock_sub, bottomRightBlock_one, bottomRightBlock_smul]
        _ = bottomLeftBlock hN_lt.le ((1 - α • P0) * dampedResolvent P0 α) :=
              (bottomLeftBlock_mul hN_lt.le _ _).symm
        _ = bottomLeftBlock hN_lt.le 1 := by rw [hmul0]
        _ = 0 := bottomLeftBlock_one hN_lt.le
    have h1 : (1 - α • bottomRightBlock hN_lt.le P0) *
        bottomLeftBlock hN_lt.le (dampedResolvent P0 α) =
        α • (bottomLeftBlock hN_lt.le P0 * R11) := by
      have hneg : (-α • bottomLeftBlock hN_lt.le P0) * R11 =
          -(α • (bottomLeftBlock hN_lt.le P0 * R11)) := by
        rw [neg_smul, Matrix.neg_mul, Matrix.smul_mul]
      rw [hneg] at h0
      exact eq_of_sub_eq_zero (by simpa [sub_eq_neg_add] using h0)
    calc
      bottomLeftBlock hN_lt.le (dampedResolvent P0 α)
          = 1 * bottomLeftBlock hN_lt.le (dampedResolvent P0 α) := (Matrix.one_mul _).symm
      _ = ((1 - α • bottomRightBlock hN_lt.le P0)⁻¹ *
            (1 - α • bottomRightBlock hN_lt.le P0)) *
            bottomLeftBlock hN_lt.le (dampedResolvent P0 α) := by
          rw [Matrix.nonsing_inv_mul _ hdet22]
      _ = R22 * ((1 - α • bottomRightBlock hN_lt.le P0) *
            bottomLeftBlock hN_lt.le (dampedResolvent P0 α)) := by
          rw [← dampedResolvent_def, Matrix.mul_assoc]
      _ = R22 * (α • (bottomLeftBlock hN_lt.le P0 * R11)) := by rw [h1]
      _ = α • (R22 * bottomLeftBlock hN_lt.le P0 * R11) := by
          rw [Matrix.mul_smul, Matrix.mul_assoc]
  exact ⟨hTL, hTR, hBL, hBR⟩

/-- Effective seed weight `s_v^{\mathrm{eff}} = 1 + α ∑_{w > N} [R_{22} P^{21,(0)}]_{w v}`
for `v : Fin N`. -/
noncomputable def effectiveSeedWeight {N Ntilde : ℕ} (hN_lt : N < Ntilde)
    (P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ) (α : ℝ) (v : Fin N) : ℝ :=
  1 + α * ∑ w : Fin (Ntilde - N),
    (dampedResolvent (bottomRightBlock hN_lt.le (zeroTopRightAndRenorm hN_lt.le P)) α *
      bottomLeftBlock hN_lt.le (zeroTopRightAndRenorm hN_lt.le P)) w v

/-- Definitional unfolding of `effectiveSeedWeight`. -/
lemma effectiveSeedWeight_def {N Ntilde : ℕ} (hN_lt : N < Ntilde)
    (P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ) (α : ℝ) (v : Fin N) :
    effectiveSeedWeight hN_lt P α v =
      1 + α * ∑ w : Fin (Ntilde - N),
        (dampedResolvent (bottomRightBlock hN_lt.le (zeroTopRightAndRenorm hN_lt.le P)) α *
          bottomLeftBlock hN_lt.le (zeroTopRightAndRenorm hN_lt.le P)) w v := rfl

open scoped Matrix.Norms.Operator in
/-- Every effective seed weight satisfies `1 ≤ effectiveSeedWeight hN_lt P α v`. -/
theorem one_le_effectiveSeedWeight {N Ntilde : ℕ} (hN_lt : N < Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (v : Fin N) :
    1 ≤ effectiveSeedWeight hN_lt P α v := by
  rw [effectiveSeedWeight_def]
  refine le_add_of_nonneg_right (mul_nonneg hα0 (Finset.sum_nonneg fun w _ ↦ ?_))
  rw [Matrix.mul_apply]
  refine Finset.sum_nonneg fun u _ ↦ mul_nonneg ?_ ?_
  · have hP22_nn : ∀ a b,
        0 ≤ bottomRightBlock hN_lt.le (zeroTopRightAndRenorm hN_lt.le P) a b := fun a b ↦ by
      rw [bottomRightBlock_zeroTopRightAndRenorm, bottomRightBlock_apply]
      exact Matrix.nonneg_of_mem_rowStochastic hP
    have hP22_norm : ‖bottomRightBlock hN_lt.le (zeroTopRightAndRenorm hN_lt.le P)‖ ≤ 1 := by
      rw [bottomRightBlock_zeroTopRightAndRenorm]
      exact linfty_opNorm_bottomRightBlock_le_one hN_lt.le hP
    exact dampedResolvent_nonneg hP22_nn hP22_norm hα0 (by linarith) w u
  · rw [bottomLeftBlock_zeroTopRightAndRenorm, bottomLeftBlock_apply]
    exact Matrix.nonneg_of_mem_rowStochastic hP

private lemma prVec_zeroTopRight_top_eq {N Ntilde : ℕ} (hN_lt : N < Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (i : Fin N) :
    let P0 := zeroTopRightAndRenorm hN_lt.le P
    let R11 := dampedResolvent (topLeftBlock hN_lt.le P0) α
    prVec P0 α (i.castLE hN_lt.le) =
      ((1 - α) / Ntilde) * ∑ v : Fin N, effectiveSeedWeight hN_lt P α v * R11 v i := by
  intro P0 R11
  obtain ⟨hTL, _, hBL, _⟩ := dampedResolvent_zeroTopRight_blocks hN_lt hP hpos hα0 hα1
  rw [prVec_def, pprVec_apply]
  simp only [prPrefVec_apply]
  rw [← Finset.mul_sum, ← mul_assoc, ← div_eq_mul_inv, sum_fin_split hN_lt.le]
  congr 1
  have htop : ∑ v : Fin N, dampedResolvent P0 α (v.castLE hN_lt.le) (i.castLE hN_lt.le) =
      ∑ v : Fin N, R11 v i :=
    Finset.sum_congr rfl fun v _ ↦ by
      simpa [topLeftBlock_apply] using congrFun (congrFun hTL v) i
  have hbot : ∑ w : Fin (Ntilde - N),
      dampedResolvent P0 α ⟨N + w.val, by omega⟩ (i.castLE hN_lt.le) =
      ∑ v : Fin N,
        (α * ∑ w : Fin (Ntilde - N),
          (dampedResolvent (bottomRightBlock hN_lt.le P0) α * bottomLeftBlock hN_lt.le P0) w v) *
          R11 v i := by
    have hstep : ∑ w : Fin (Ntilde - N),
        dampedResolvent P0 α ⟨N + w.val, by omega⟩ (i.castLE hN_lt.le) =
        ∑ w : Fin (Ntilde - N),
          α * ∑ v : Fin N,
            (dampedResolvent (bottomRightBlock hN_lt.le P0) α * bottomLeftBlock hN_lt.le P0) w v *
              R11 v i := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hw : dampedResolvent P0 α ⟨N + w.val, by omega⟩ (i.castLE hN_lt.le) =
          α * (dampedResolvent (bottomRightBlock hN_lt.le P0) α *
            bottomLeftBlock hN_lt.le P0 * R11) w i := by
        dsimp only [P0, R11]
        simpa [bottomLeftBlock_apply, Matrix.smul_apply, smul_eq_mul] using
          congrFun (congrFun hBL w) i
      rw [hw, Matrix.mul_apply]
    rw [hstep, ← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_mul, ← mul_assoc]
  rw [htop, hbot, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [effectiveSeedWeight_def]
  ring

private lemma prVec_zeroTopRight_bottom_eq {N Ntilde : ℕ} (hN_lt : N < Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (j : Fin (Ntilde - N)) :
    let P0 := zeroTopRightAndRenorm hN_lt.le P
    let R22 := dampedResolvent (bottomRightBlock hN_lt.le P0) α
    prVec P0 α ⟨N + j.val, by omega⟩ =
      ((1 - α) / Ntilde) * ∑ w : Fin (Ntilde - N), R22 w j := by
  intro P0 R22
  obtain ⟨_, hTR, _, hBR⟩ := dampedResolvent_zeroTopRight_blocks hN_lt hP hpos hα0 hα1
  rw [prVec_def, pprVec_apply]
  simp only [prPrefVec_apply]
  rw [← Finset.mul_sum, ← mul_assoc, ← div_eq_mul_inv, sum_fin_split hN_lt.le]
  congr 1
  have htop : ∑ v : Fin N, dampedResolvent P0 α (v.castLE hN_lt.le) ⟨N + j.val, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by
      simpa [topRightBlock_apply] using congrFun (congrFun hTR v) j
  have hbot : ∑ w : Fin (Ntilde - N),
      dampedResolvent P0 α ⟨N + w.val, by omega⟩ ⟨N + j.val, by omega⟩ =
      ∑ w : Fin (Ntilde - N), R22 w j :=
    Finset.sum_congr rfl fun w _ ↦ by
      dsimp only [P0, R22]
      simpa [bottomRightBlock_apply] using congrFun (congrFun hBR w) j
  rw [htop, hbot, zero_add]

private lemma vecGap_eq_sub {N Ntilde : ℕ} (hN_pos : 0 < N) (hN_lt : N < Ntilde)
    (π : Fin Ntilde → ℝ) :
    vecGap hN_pos hN_lt π =
      (Finset.univ.inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
          fun i : Fin N ↦ π (i.castLE hN_lt.le)) -
        (Finset.univ.sup' ⟨⟨0, Nat.sub_pos_of_lt hN_lt⟩, Finset.mem_univ _⟩
          fun j : Fin (Ntilde - N) ↦ π ⟨N + j.val, by omega⟩) := by
  refine le_antisymm ?_ ((le_vecGap_iff hN_pos hN_lt π _).mpr fun i j ↦
    sub_le_sub (Finset.inf'_le (fun i : Fin N ↦ π (i.castLE hN_lt.le)) (Finset.mem_univ i))
      (Finset.le_sup' (fun j : Fin (Ntilde - N) ↦ π ⟨N + j.val, by omega⟩) (Finset.mem_univ j)))
  rw [le_sub_iff_add_le]
  refine Finset.le_inf' _ _ fun i _ ↦ ?_
  rw [add_comm, ← le_sub_iff_add_le]
  exact Finset.sup'_le _ _ fun j _ ↦
    by linarith [(le_vecGap_iff hN_pos hN_lt π (vecGap hN_pos hN_lt π)).mp le_rfl i j]

/-- Lifting a seed set from `Fin N` into `Fin Ntilde` preserves cardinality. -/
lemma card_liftSeed {N Ntilde : ℕ} (hN : N ≤ Ntilde) (S : Finset (Fin N)) :
    (liftSeed hN S).card = S.card := by
  symm
  refine Finset.card_bij (fun (i : Fin N) _ ↦ i.castLE hN)
    (fun i hi ↦ (mem_liftSeed hN S _).mpr ⟨i, hi, rfl⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.castLE_injective hN h)
    (fun x hx ↦ ?_)
  obtain ⟨i, hi, hix⟩ := (mem_liftSeed hN S x).mp hx
  exact ⟨i, hi, hix⟩

/-- Closed-form expression for the auxiliary standard PageRank gap `prGap` on `P^{(0)}`. -/
theorem prGap_zeroTopRight_eq {N Ntilde : ℕ} (hN_pos : 0 < N) (hN_lt : N < Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let P0 := zeroTopRightAndRenorm hN_lt.le P
    let R11 := dampedResolvent (topLeftBlock hN_lt.le P0) α
    let R22 := dampedResolvent (bottomRightBlock hN_lt.le P0) α
    prGap N Ntilde hN_pos hN_lt P0 α =
      ((1 - α) / Ntilde) *
        ((Finset.univ.inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
            fun i : Fin N ↦ ∑ v : Fin N, effectiveSeedWeight hN_lt P α v * R11 v i) -
          (Finset.univ.sup' ⟨⟨0, Nat.sub_pos_of_lt hN_lt⟩, Finset.mem_univ _⟩
            fun j : Fin (Ntilde - N) ↦ ∑ w : Fin (Ntilde - N), R22 w j)) := by
  intro P0 R11 R22
  have hc : 0 < (1 - α) / Ntilde := div_pos (by linarith) (Nat.cast_pos.mpr (by omega))
  rw [prGap_def, vecGap_eq_sub]
  have hmin : (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
      (fun i : Fin N ↦ prVec P0 α (i.castLE hN_lt.le)) =
      ((1 - α) / Ntilde) *
        (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
          (fun i : Fin N ↦ ∑ v : Fin N, effectiveSeedWeight hN_lt P α v * R11 v i) := by
    have hfun : (fun i : Fin N ↦ prVec P0 α (i.castLE hN_lt.le)) =
        fun i : Fin N ↦
          ((1 - α) / Ntilde) * ∑ v : Fin N, effectiveSeedWeight hN_lt P α v * R11 v i :=
      funext (prVec_zeroTopRight_top_eq hN_lt hP hpos hα0 hα1)
    rw [hfun]
    exact inf'_const_mul Finset.univ ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ hc _
  have hmax : (Finset.univ : Finset (Fin (Ntilde - N))).sup'
      ⟨⟨0, Nat.sub_pos_of_lt hN_lt⟩, Finset.mem_univ _⟩
      (fun j : Fin (Ntilde - N) ↦ prVec P0 α ⟨N + j.val, by omega⟩) =
      ((1 - α) / Ntilde) *
        (Finset.univ : Finset (Fin (Ntilde - N))).sup'
          ⟨⟨0, Nat.sub_pos_of_lt hN_lt⟩, Finset.mem_univ _⟩
          (fun j : Fin (Ntilde - N) ↦ ∑ w : Fin (Ntilde - N), R22 w j) := by
    have hfun : (fun j : Fin (Ntilde - N) ↦ prVec P0 α ⟨N + j.val, by omega⟩) =
        fun j : Fin (Ntilde - N) ↦ ((1 - α) / Ntilde) * ∑ w : Fin (Ntilde - N), R22 w j :=
      funext (prVec_zeroTopRight_bottom_eq hN_lt hP hpos hα0 hα1)
    rw [hfun]
    exact sup'_const_mul Finset.univ
      ⟨⟨0, Nat.sub_pos_of_lt hN_lt⟩, Finset.mem_univ _⟩ hc _
  rw [hmin, hmax, ← mul_sub]

private lemma multiSeedPprVec_zeroTopRight_top_eq_aux {N Ntilde : ℕ} (hN_lt : N < Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le))
    (S : Finset (Fin N)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (i : Fin N) :
    let P0 := zeroTopRightAndRenorm hN_lt.le P
    let R11 := dampedResolvent (topLeftBlock hN_lt.le P0) α
    multiSeedPprVec P0 (liftSeed hN_lt.le S) α (i.castLE hN_lt.le) =
      (1 - α) * (S.card : ℝ)⁻¹ * ∑ v ∈ S, R11 v i := by
  intro P0 R11
  obtain ⟨hTL, _, _, _⟩ := dampedResolvent_zeroTopRight_blocks hN_lt hP hpos hα0 hα1
  rw [multiSeedPprVec_def, pprVec_apply, sum_fin_split hN_lt.le]
  have htop : ∑ v : Fin N,
      seedPrefVec (liftSeed hN_lt.le S) (v.castLE hN_lt.le) *
        dampedResolvent P0 α (v.castLE hN_lt.le) (i.castLE hN_lt.le) =
      (S.card : ℝ)⁻¹ * ∑ v ∈ S, R11 v i := by
    have hterm : ∀ v : Fin N,
        seedPrefVec (liftSeed hN_lt.le S) (v.castLE hN_lt.le) *
          dampedResolvent P0 α (v.castLE hN_lt.le) (i.castLE hN_lt.le) =
        if v ∈ S then (S.card : ℝ)⁻¹ * R11 v i else 0 := fun v ↦ by
      have hv_mem : v.castLE hN_lt.le ∈ liftSeed hN_lt.le S ↔ v ∈ S := by
        simp [mem_liftSeed, (Fin.castLE_injective hN_lt.le).eq_iff]
      have hcard : (liftSeed hN_lt.le S).card = S.card := card_liftSeed hN_lt.le S
      have hR : dampedResolvent P0 α (v.castLE hN_lt.le) (i.castLE hN_lt.le) = R11 v i := by
        simpa [topLeftBlock_apply] using congrFun (congrFun hTL v) i
      simp only [seedPrefVec_apply, hv_mem, hcard, hR]
      split_ifs <;> ring
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.mul_sum]
  have hbot : ∑ w : Fin (Ntilde - N),
      seedPrefVec (liftSeed hN_lt.le S) ⟨N + w.val, by omega⟩ *
        dampedResolvent P0 α ⟨N + w.val, by omega⟩ (i.castLE hN_lt.le) = 0 :=
    Finset.sum_eq_zero fun w _ ↦ by
      have hw : ⟨N + w.val, by omega⟩ ∉ liftSeed hN_lt.le S := by
        rw [mem_liftSeed]
        rintro ⟨v, _, hv⟩
        exact castLE_ne_add hN_lt.le v w hv
      simp [seedPrefVec_apply, hw]
  rw [htop, hbot, add_zero, ← mul_assoc]

/-- Top-block coordinates of the multi-seed PPR vector on `P^{(0)}`. -/
theorem multiSeedPprVec_zeroTopRight_top_eq {N Ntilde : ℕ} (hN_lt : N < Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le))
    (S : Finset (Fin N)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (i : Fin N) :
    let P0 := zeroTopRightAndRenorm hN_lt.le P
    let R11 := dampedResolvent (topLeftBlock hN_lt.le P0) α
    multiSeedPprVec P0 (liftSeed hN_lt.le S) α (i.castLE hN_lt.le) =
      ((1 - α) / S.card) * ∑ v ∈ S, R11 v i := by
  intro P0 R11
  rw [multiSeedPprVec_zeroTopRight_top_eq_aux hN_lt hP hpos S hα0 hα1 i, div_eq_mul_inv]

/-- Vanishing bottom-block coordinates of the multi-seed PPR vector on `P^{(0)}`. -/
theorem multiSeedPprVec_zeroTopRight_bottom_eq_zero {N Ntilde : ℕ} (hN_lt : N < Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le))
    (S : Finset (Fin N)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (j : Fin (Ntilde - N)) :
    multiSeedPprVec (zeroTopRightAndRenorm hN_lt.le P) (liftSeed hN_lt.le S) α
      ⟨N + j.val, by omega⟩ = 0 := by
  obtain ⟨_, hTR, _, _⟩ := dampedResolvent_zeroTopRight_blocks hN_lt hP hpos hα0 hα1
  rw [multiSeedPprVec_def, pprVec_apply, sum_fin_split hN_lt.le]
  have htop : ∑ v : Fin N,
      seedPrefVec (liftSeed hN_lt.le S) (v.castLE hN_lt.le) *
        dampedResolvent (zeroTopRightAndRenorm hN_lt.le P) α
          (v.castLE hN_lt.le) ⟨N + j.val, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by
      have hv : dampedResolvent (zeroTopRightAndRenorm hN_lt.le P) α
          (v.castLE hN_lt.le) ⟨N + j.val, by omega⟩ = 0 := by
        simpa [topRightBlock_apply] using congrFun (congrFun hTR v) j
      rw [hv, mul_zero]
  have hbot : ∑ w : Fin (Ntilde - N),
      seedPrefVec (liftSeed hN_lt.le S) ⟨N + w.val, by omega⟩ *
        dampedResolvent (zeroTopRightAndRenorm hN_lt.le P) α
          ⟨N + w.val, by omega⟩ ⟨N + j.val, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun w _ ↦ by
      have hw : ⟨N + w.val, by omega⟩ ∉ liftSeed hN_lt.le S := by
        rw [mem_liftSeed]
        rintro ⟨v, _, hv⟩
        exact castLE_ne_add hN_lt.le v w hv
      simp [seedPrefVec_apply, hw]
  rw [htop, hbot, add_zero, mul_zero]

private lemma multiSeedPprVec_zeroTopRight_top_eq_of_nonempty {N Ntilde : ℕ} (hN_lt : N < Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le))
    (S : Finset (Fin N)) (hS : S.Nonempty) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (i : Fin N) :
    let P0 := zeroTopRightAndRenorm hN_lt.le P
    let R11 := dampedResolvent (topLeftBlock hN_lt.le P0) α
    multiSeedPprVec P0 (liftSeed hN_lt.le S) α (i.castLE hN_lt.le) =
      ((1 - α) / S.card) * ∑ v ∈ S, R11 v i := by
  intro P0 R11
  have hcard_ne : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS.card_pos).ne'
  rw [multiSeedPprVec_zeroTopRight_top_eq_aux hN_lt hP hpos S hα0 hα1 i]
  field_simp [hcard_ne]
  dsimp only [P0, R11]

/-- Closed-form expression for the auxiliary multi-seed PPR gap `pprGap` on `P^{(0)}`. -/
theorem pprGap_zeroTopRight_eq {N Ntilde : ℕ} (hN_pos : 0 < N) (hN_lt : N < Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le))
    (S : Finset (Fin N)) (hS : S.Nonempty) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let P0 := zeroTopRightAndRenorm hN_lt.le P
    let R11 := dampedResolvent (topLeftBlock hN_lt.le P0) α
    pprGap N Ntilde hN_pos hN_lt P0 (liftSeed hN_lt.le S) α =
      Finset.univ.inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
        fun i : Fin N ↦ ((1 - α) / S.card) * ∑ v ∈ S, R11 v i := by
  intro P0 R11
  rw [pprGap_def, vecGap_eq_sub]
  have hbot_fun : (fun j : Fin (Ntilde - N) ↦
      multiSeedPprVec P0 (liftSeed hN_lt.le S) α ⟨N + j.val, by omega⟩) = fun _ ↦ 0 :=
    funext (multiSeedPprVec_zeroTopRight_bottom_eq_zero hN_lt hP hpos S hα0 hα1)
  have hbot : (Finset.univ : Finset (Fin (Ntilde - N))).sup'
      ⟨⟨0, Nat.sub_pos_of_lt hN_lt⟩, Finset.mem_univ _⟩
      (fun j : Fin (Ntilde - N) ↦
        multiSeedPprVec P0 (liftSeed hN_lt.le S) α ⟨N + j.val, by omega⟩) = 0 := by
    rw [hbot_fun]
    exact Finset.sup'_const _ 0
  have htop_fun : (fun i : Fin N ↦
      multiSeedPprVec P0 (liftSeed hN_lt.le S) α (i.castLE hN_lt.le)) =
      fun i : Fin N ↦ ((1 - α) / S.card) * ∑ v ∈ S, R11 v i :=
    funext (multiSeedPprVec_zeroTopRight_top_eq_of_nonempty hN_lt hP hpos S hS hα0 hα1)
  rw [hbot, sub_zero, htop_fun]

end ClosedFormGaps

/-! ### 2. Standard PR and Multi-Seed PPR Baselines -/

section Baselines

open scoped Matrix.Norms.Operator in
/-- Upper bound on bottom-block standard PageRank mass on `P^{(0)}`. -/
theorem prVec_zeroTopRight_bottom_le {N Ntilde : ℕ} (hN_lt : N < Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (j : Fin (Ntilde - N)) :
    let P0 := zeroTopRightAndRenorm hN_lt.le P
    let η := couplingEta hN_lt.le P
    prVec P0 α ⟨N + j.val, by omega⟩ ≤
      (1 - α) * (Ntilde - N) / (Ntilde * (1 - α + α * η)) := by
  intro P0 η
  let P22 := bottomRightBlock hN_lt.le P0
  let R22 := dampedResolvent P22 α
  have hP22_eq : P22 = bottomRightBlock hN_lt.le P :=
    bottomRightBlock_zeroTopRightAndRenorm hN_lt.le P
  have hP22_nn : ∀ a b, 0 ≤ P22 a b := fun a b ↦ by
    rw [hP22_eq, bottomRightBlock_apply]
    exact Matrix.nonneg_of_mem_rowStochastic hP
  have hP22_norm : ‖P22‖ ≤ 1 := by
    rw [hP22_eq]
    exact linfty_opNorm_bottomRightBlock_le_one hN_lt.le hP
  have hαr : α * ‖P22‖ < 1 := by nlinarith
  have hR22_nn : ∀ a b, 0 ≤ R22 a b :=
    dampedResolvent_nonneg (r := ‖P22‖) hP22_nn le_rfl hα0.le hαr
  have hR22_row : ∀ w : Fin (Ntilde - N),
      ∑ u : Fin (Ntilde - N), R22 w u ≤ (1 - α + α * η)⁻¹ := fun w ↦ by
    have hrow := rowSumAbs_dampedResolvent_le (norm_nonneg P22)
      (fun a ↦ rowSumAbs_le_linfty_opNorm P22 a) hα0.le hαr w
    have hsum : rowSumAbs R22 w = ∑ u : Fin (Ntilde - N), R22 w u :=
      Finset.sum_congr rfl fun u _ ↦ Real.norm_of_nonneg (hR22_nn w u)
    have hden : 1 - α * ‖P22‖ = 1 - α + α * η := by
      have hη : η = 1 - ‖P22‖ := by
        dsimp only [η]
        rw [couplingEta_def, hP22_eq]
      rw [hη]
      ring
    rwa [hsum, hden] at hrow
  have hcol_le : ∑ w : Fin (Ntilde - N), R22 w j ≤
      ((Ntilde - N : ℕ) : ℝ) * (1 - α + α * η)⁻¹ := by
    calc
      ∑ w : Fin (Ntilde - N), R22 w j
          ≤ ∑ w : Fin (Ntilde - N), ∑ u : Fin (Ntilde - N), R22 w u :=
        Finset.sum_le_sum fun w _ ↦
          Finset.single_le_sum (fun u _ ↦ hR22_nn w u) (Finset.mem_univ j)
      _ ≤ ∑ _w : Fin (Ntilde - N), (1 - α + α * η)⁻¹ :=
        Finset.sum_le_sum fun w _ ↦ hR22_row w
      _ = ((Ntilde - N : ℕ) : ℝ) * (1 - α + α * η)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [prVec_zeroTopRight_bottom_eq hN_lt hP hpos hα0 hα1 j]
  have hpref_nn : 0 ≤ (1 - α) / Ntilde := div_nonneg (by linarith) (Nat.cast_nonneg _)
  calc
    ((1 - α) / Ntilde) * ∑ w : Fin (Ntilde - N), R22 w j
        ≤ ((1 - α) / Ntilde) * (((Ntilde - N : ℕ) : ℝ) * (1 - α + α * η)⁻¹) :=
      mul_le_mul_of_nonneg_left hcol_le hpref_nn
    _ = (1 - α) * (Ntilde - N) / (Ntilde * (1 - α + α * η)) := by
      rw [← div_eq_mul_inv, div_mul_div_comm, Nat.cast_sub hN_lt.le]

open scoped Matrix.Norms.Operator in
/-- Lower bound on top-block standard PageRank mass on `P^{(0)}`. -/
theorem prVec_zeroTopRight_top_ge {N Ntilde : ℕ} (hN_pos : 0 < N) (hN_lt : N < Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (i : Fin N) :
    let P0 := zeroTopRightAndRenorm hN_lt.le P
    let qAlpha := prVec (topLeftBlock hN_lt.le P0) α
    let qMin := Finset.univ.inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ qAlpha
    (N : ℝ) / Ntilde * qMin ≤ prVec P0 α (i.castLE hN_lt.le) := by
  intro P0 qAlpha qMin
  let P11 := topLeftBlock hN_lt.le P0
  let R11 := dampedResolvent P11 α
  have hP11_sto : P11 ∈ Matrix.rowStochastic ℝ (Fin N) :=
    topLeftBlock_zeroTopRightAndRenorm_mem_rowStochastic hN_lt.le hP hpos
  have hP11_nn : ∀ a b, 0 ≤ P11 a b := fun a b ↦ Matrix.nonneg_of_mem_rowStochastic hP11_sto
  have hP11_norm : ‖P11‖ ≤ 1 := linfty_opNorm_le_one_of_mem_rowStochastic hP11_sto
  have hR11_nn : ∀ a b, 0 ≤ R11 a b :=
    dampedResolvent_nonneg hP11_nn hP11_norm hα0.le (by linarith)
  have hsum_le : ∑ v : Fin N, R11 v i ≤
      ∑ v : Fin N, effectiveSeedWeight hN_lt P α v * R11 v i := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hw := one_le_effectiveSeedWeight hN_lt hP hα0.le hα1 v
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (hR11_nn v i)
  have hq_eq : qAlpha i = ((1 - α) / N) * ∑ v : Fin N, R11 v i := by
    rw [show qAlpha i = prVec P11 α i from rfl, prVec_def, pprVec_apply]
    simp only [prPrefVec_apply]
    rw [← Finset.mul_sum, ← mul_assoc, ← div_eq_mul_inv]
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
  have hstep : (N : ℝ) / Ntilde * qAlpha i ≤ prVec P0 α (i.castLE hN_lt.le) := by
    rw [prVec_zeroTopRight_top_eq hN_lt hP hpos hα0 hα1 i, hq_eq]
    have hmul : (N : ℝ) / Ntilde * (((1 - α) / N) * ∑ v : Fin N, R11 v i) =
        ((1 - α) / Ntilde) * ∑ v : Fin N, R11 v i := by
      field_simp [hN_ne]
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hsum_le (div_nonneg (by linarith) (Nat.cast_nonneg _))
  have hqMin_le : qMin ≤ qAlpha i := Finset.inf'_le qAlpha (Finset.mem_univ i)
  calc
    (N : ℝ) / Ntilde * qMin ≤ (N : ℝ) / Ntilde * qAlpha i :=
      mul_le_mul_of_nonneg_left hqMin_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ ≤ prVec P0 α (i.castLE hN_lt.le) := hstep

open scoped Matrix.Norms.Operator in
/-- Lower bound on the auxiliary standard PageRank gap `prGap` on `P^{(0)}`. -/
theorem prGap_zeroTopRight_ge {N Ntilde : ℕ} (hN_pos : 0 < N) (hN_lt : N < Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let P0 := zeroTopRightAndRenorm hN_lt.le P
    let qAlpha := prVec (topLeftBlock hN_lt.le P0) α
    let qMin := Finset.univ.inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ qAlpha
    let η := couplingEta hN_lt.le P
    (N : ℝ) / Ntilde * qMin - (1 - α) * (Ntilde - N) / (Ntilde * (1 - α + α * η)) ≤
      prGap N Ntilde hN_pos hN_lt P0 α := by
  intro P0 qAlpha qMin η
  rw [prGap_def, le_vecGap_iff]
  intro i j
  have hi := prVec_zeroTopRight_top_ge hN_pos hN_lt hP hpos hα0 hα1 i
  have hj := prVec_zeroTopRight_bottom_le hN_lt hP hpos hα0 hα1 j
  linarith

end Baselines


end Papers.arxiv_2605_24666
