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

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Papers.arxiv_2605_24666.ErrorBoundsAndBlockStructure
public import Papers.arxiv_2605_24666.PageRankBaselines

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Koopman Invariant Subspace Detection via Personalized PageRank

Row-normalization and resolvent perturbation stability bounds together with the main Koopman
invariant subspace detection guarantees for standard PageRank and multi-seed Personalized PageRank
(PPR), formalized under standard Lean axioms:

1. **Perturbation stability**: row-normalization `L^∞` operator-norm stability
   `linfty_opNorm_rowNorm_sub_le` (and one-sided positive-row variant
   `linfty_opNorm_rowNorm_sub_le_of_pos_left`), resolvent `ℓ¹` perturbation bound
   `l1Norm_pprVec_sub_le`, exact `‖P - P^{(0)}‖_∞ = 2 ‖P^{12}‖_∞` identity
   `linfty_opNorm_sub_zeroTopRight_eq`, and shared `ℓ¹` perturbation bound
   `l1Norm_pprVec_sub_zeroTopRight_le`.
2. **Abstract detection and Koopman invariant subspace detection**: abstract gap criterion
   `vecGap_pos_of_linfty_opNorm_topRight_lt`, block reachability `IsReachableInBlock` with
   walk equivalence `isReachableInBlock_iff_exists_pos_walk`, mixing-based standard PR detection
   `pr_detection_of_mixing`, reachability-based multi-seed PPR detection
   `ppr_detection_of_reachable`, and exact Koopman invariant subspace specializations
   `ppr_detection_of_invariant_subspace` and `ppr_detection_of_invariant_subspace_eq_pop`.

## Source correspondence

- `neurips_2026_ver-for-arXiv-3.tex` (`arXiv:2605.24666`), Sections
  `\label{subsec:block-theory}`, and Appendix `\label{sec:detection_proofs}`–
  `\label{sec:proofs-detection}`:
  - `\label{lem:row-norm-perturbation}`: `linfty_opNorm_rowNorm_sub_le`,
    `linfty_opNorm_rowNorm_sub_le_of_pos_left`.
  - `\label{lem:pagerank-perturbation}`: `l1Norm_pprVec_sub_le`.
  - `\label{lem:pr-ppr-perturbation}`: `linfty_opNorm_sub_zeroTopRight_eq`,
    `l1Norm_pprVec_sub_zeroTopRight_le`.
  - `\label{lem:abstract-detection}`: `vecGap_pos_of_linfty_opNorm_topRight_lt`.
  - `\label{thm:detection}`: `pr_detection_of_mixing`, `ppr_detection_of_reachable`,
    `ppr_detection_of_invariant_subspace`, `ppr_detection_of_invariant_subspace_eq_pop`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2605_24666

private lemma sum_fin_split {A : Type*} [AddCommMonoid A] {N Ntilde : ℕ} (hN : N ≤ Ntilde)
    (f : Fin Ntilde → A) :
    ∑ l : Fin Ntilde, f l =
      (∑ i : Fin N, f (i.castLE hN)) + ∑ j : Fin (Ntilde - N), f ⟨N + j.val, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr (Nat.add_sub_cancel' hN)), Fin.sum_univ_add]
  rfl

private lemma inf'_const_mul {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {c : ℝ} (hc : 0 < c)
    (f : ι → ℝ) : s.inf' hs (fun i ↦ c * f i) = c * s.inf' hs f := by
  refine le_antisymm ?_ (Finset.le_inf' hs _ fun i hi ↦
    mul_le_mul_of_nonneg_left (Finset.inf'_le f hi) hc.le)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' hs f
  calc
    s.inf' hs (fun j ↦ c * f j) ≤ c * f i := Finset.inf'_le (fun j ↦ c * f j) hi
    _ = c * s.inf' hs f := by rw [hmin]

/-! ### 1. Perturbation Bounds for Row Normalization and Resolvents -/

section PerturbationBounds

private lemma abs_rowSumAbs_sub_le {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) 𝕜) (i : Fin n) :
    |rowSumAbs A i - rowSumAbs B i| ≤ rowSumAbs (A - B) i := by
  have hsub : rowSumAbs A i - rowSumAbs B i = ∑ j : Fin n, (‖A i j‖ - ‖B i j‖) := by
    simp only [rowSumAbs_def, Finset.sum_sub_distrib]
  rw [hsub]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ ↦ abs_norm_sub_norm_le (A i j) (B i j))

private lemma rowSumAbs_rowNorm_sub_le_of_pos {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) 𝕜) {i : Fin n} (hrA_pos : 0 < rowSumAbs A i)
    (hrB_pos : 0 < rowSumAbs B i) :
    rowSumAbs (rowNorm A - rowNorm B) i ≤ (2 / rowSumAbs A i) * rowSumAbs (A - B) i := by
  set rA := rowSumAbs A i
  set rB := rowSumAbs B i
  set δ := rowSumAbs (A - B) i
  have hr_diff : |rA - rB| ≤ δ := abs_rowSumAbs_sub_le A B i
  simp only [rowSumAbs_def, Matrix.sub_apply, Real.norm_eq_abs]
  have hterm : ∀ j : Fin n,
      |rowNorm A i j - rowNorm B i j| ≤
        ‖A i j - B i j‖ / rA + ‖B i j‖ * δ / (rA * rB) := fun j ↦ by
    have hid : rowNorm A i j - rowNorm B i j =
        (‖A i j‖ - ‖B i j‖) / rA + ‖B i j‖ * (rB - rA) / (rA * rB) := by
      simp only [rowNorm_apply]
      change ‖A i j‖ / rA - ‖B i j‖ / rB = _
      field_simp [hrA_pos.ne', hrB_pos.ne']
      ring
    rw [hid]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hrA_pos]
      exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) hrA_pos.le
    · rw [abs_div, abs_mul, abs_of_nonneg (norm_nonneg _),
        abs_of_pos (mul_pos hrA_pos hrB_pos), abs_sub_comm]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr_diff (norm_nonneg _))
        (mul_pos hrA_pos hrB_pos).le
  calc
    ∑ j : Fin n, |rowNorm A i j - rowNorm B i j|
        ≤ ∑ j : Fin n, (‖A i j - B i j‖ / rA + ‖B i j‖ * δ / (rA * rB)) :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (∑ j : Fin n, ‖A i j - B i j‖) / rA +
          (∑ j : Fin n, ‖B i j‖) * δ / (rA * rB) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul]
    _ = δ / rA + rB * δ / (rA * rB) := rfl
    _ = (2 / rA) * δ := by
      field_simp [hrA_pos.ne', hrB_pos.ne']
      ring

private lemma rowSumAbs_rowNorm_sub_le_of_zero {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) 𝕜) {i : Fin n} (hrA_pos : 0 < rowSumAbs A i)
    (hrB0 : rowSumAbs B i = 0) :
    rowSumAbs (rowNorm A - rowNorm B) i ≤ (2 / rowSumAbs A i) * rowSumAbs (A - B) i := by
  set rA := rowSumAbs A i
  set δ := rowSumAbs (A - B) i
  have hB0 : ∀ j : Fin n, ‖B i j‖ = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ norm_nonneg (B i k)).mp hrB0 j (Finset.mem_univ j)
  have hsum1 : rowSumAbs (rowNorm A - rowNorm B) i = 1 := by
    simp only [rowSumAbs_def, Matrix.sub_apply, Real.norm_eq_abs]
    have hterm : ∀ j : Fin n, |rowNorm A i j - rowNorm B i j| = rowNorm A i j := fun j ↦ by
      rw [rowNorm_apply, rowNorm_apply, hB0 j, zero_div, sub_zero,
        abs_of_nonneg (div_nonneg (norm_nonneg _) hrA_pos.le)]
    simp_rw [hterm]
    exact sum_rowNorm_eq_one A hrA_pos
  have hrA_le_δ : rA ≤ δ := by
    have hr_diff : |rA - rowSumAbs B i| ≤ δ := abs_rowSumAbs_sub_le A B i
    rwa [hrB0, sub_zero, abs_of_pos hrA_pos] at hr_diff
  rw [hsum1]
  have hδ_nn : 0 ≤ δ := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  calc
    (1 : ℝ) = rA / rA := (div_self hrA_pos.ne').symm
    _ ≤ δ / rA := div_le_div_of_nonneg_right hrA_le_δ hrA_pos.le
    _ ≤ (2 * δ) / rA := div_le_div_of_nonneg_right (by linarith) hrA_pos.le
    _ = (2 / rA) * δ := by ring

open scoped Matrix.Norms.Operator in
private lemma linfty_opNorm_rowNorm_sub_le_of_row_bound {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]
    {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) 𝕜)
    (hA : ∀ i : Fin n, 0 < rowSumAbs A i)
    (hrow : ∀ i : Fin n, rowSumAbs (rowNorm A - rowNorm B) i ≤
      (2 / rowSumAbs A i) * rowSumAbs (A - B) i) :
    let rMin := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (rowSumAbs A)
    ‖rowNorm A - rowNorm B‖ ≤ (2 / rMin) * ‖A - B‖ := by
  intro rMin
  have hrMin_pos : 0 < rMin :=
    (Finset.lt_inf'_iff ⟨⟨0, hn⟩, Finset.mem_univ _⟩).mpr fun i _ ↦ hA i
  refine linfty_opNorm_le_of_rowSumAbs_le
    (mul_nonneg (div_nonneg zero_le_two hrMin_pos.le) (norm_nonneg _)) fun i ↦ ?_
  have hrMin_le : rMin ≤ rowSumAbs A i := Finset.inf'_le (rowSumAbs A) (Finset.mem_univ i)
  have hδ_le : rowSumAbs (A - B) i ≤ ‖A - B‖ := rowSumAbs_le_linfty_opNorm (A - B) i
  have hδ_nn : 0 ≤ rowSumAbs (A - B) i := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  calc
    rowSumAbs (rowNorm A - rowNorm B) i
        ≤ (2 / rowSumAbs A i) * rowSumAbs (A - B) i := hrow i
    _ ≤ (2 / rMin) * rowSumAbs (A - B) i :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_two hrMin_pos hrMin_le) hδ_nn
    _ ≤ (2 / rMin) * ‖A - B‖ :=
      mul_le_mul_of_nonneg_left hδ_le (div_nonneg zero_le_two hrMin_pos.le)

open scoped Matrix.Norms.Operator in
/-- Stability of row normalization under `L^∞` operator-norm perturbations when the reference
matrix has strictly positive absolute row sums. -/
theorem linfty_opNorm_rowNorm_sub_le_of_pos_left {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]
    {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) 𝕜)
    (hA : ∀ i : Fin n, 0 < rowSumAbs A i) :
    let rMin := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (rowSumAbs A)
    ‖rowNorm A - rowNorm B‖ ≤ (2 / rMin) * ‖A - B‖ :=
  linfty_opNorm_rowNorm_sub_le_of_row_bound hn A B hA fun i ↦ by
    by_cases hrB0 : rowSumAbs B i = 0
    · exact rowSumAbs_rowNorm_sub_le_of_zero A B (hA i) hrB0
    · exact rowSumAbs_rowNorm_sub_le_of_pos A B (hA i)
        (lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (Ne.symm hrB0))

open scoped Matrix.Norms.Operator in
/-- Stability of row normalization under `L^∞` operator-norm perturbations when both matrices have
strictly positive absolute row sums. -/
theorem linfty_opNorm_rowNorm_sub_le {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]
    {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) 𝕜)
    (hA : ∀ i : Fin n, 0 < rowSumAbs A i) (hB : ∀ i : Fin n, 0 < rowSumAbs B i) :
    let rMin := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (rowSumAbs A)
    ‖rowNorm A - rowNorm B‖ ≤ (2 / rMin) * ‖A - B‖ :=
  linfty_opNorm_rowNorm_sub_le_of_row_bound hn A B hA fun i ↦
    rowSumAbs_rowNorm_sub_le_of_pos A B (hA i) (hB i)

open scoped Matrix.Norms.Operator in
private lemma l1Norm_vecMul_le {m n : ℕ} (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.l1Norm (v ᵥ* A) ≤ Matrix.l1Norm v * ‖A‖ := by
  calc
    Matrix.l1Norm (v ᵥ* A) = ∑ j : Fin n, |∑ i : Fin m, v i * A i j| := by
      simp only [Matrix.l1Norm_def, Matrix.vecMul, dotProduct]
    _ ≤ ∑ j : Fin n, ∑ i : Fin m, |v i * A i j| :=
      Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |v i| * rowSumAbs A i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [abs_mul, ← Finset.mul_sum, rowSumAbs_def, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin m, |v i| * ‖A‖ :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (rowSumAbs_le_linfty_opNorm A i) (abs_nonneg _)
    _ = Matrix.l1Norm v * ‖A‖ := by
      rw [← Finset.sum_mul, Matrix.l1Norm_def]

open scoped Matrix.Norms.Operator in
/-- Resolvent `ℓ¹` perturbation bound for PageRank and Personalized PageRank vectors. -/
theorem l1Norm_pprVec_sub_le {n : ℕ} {S S' : Matrix (Fin n) (Fin n) ℝ}
    (hS : ‖S‖ ≤ 1) (hS' : ‖S'‖ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {s : Fin n → ℝ} (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : ∑ i, s i = 1) :
    Matrix.l1Norm (pprVec S s α - pprVec S' s α) ≤ (α / (1 - α)) * ‖S - S'‖ := by
  have hu : IsUnit (1 - α • S) := isUnit_one_sub_smul_of_linfty_opNorm_le hS hα0 (by linarith)
  have hu' : IsUnit (1 - α • S') := isUnit_one_sub_smul_of_linfty_opNorm_le hS' hα0 (by linarith)
  have hdet : IsUnit (1 - α • S).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hdet' : IsUnit (1 - α • S').det := (Matrix.isUnit_iff_isUnit_det _).mp hu'
  have hres_diff : dampedResolvent S' α - dampedResolvent S α =
      α • (dampedResolvent S α * (S' - S) * dampedResolvent S' α) := by
    set A : Matrix (Fin n) (Fin n) ℝ := 1 - α • S
    set B : Matrix (Fin n) (Fin n) ℝ := 1 - α • S'
    have hAB : A - B = α • (S' - S) := by
      dsimp only [A, B]
      rw [sub_sub_sub_cancel_left, ← smul_sub]
    have hinv : B⁻¹ - A⁻¹ = A⁻¹ * (A - B) * B⁻¹ := by
      calc
        B⁻¹ - A⁻¹ = 1 * B⁻¹ - A⁻¹ * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (A⁻¹ * A) * B⁻¹ - A⁻¹ * (B * B⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet']
        _ = A⁻¹ * (A - B) * B⁻¹ := by noncomm_ring
    rw [dampedResolvent_def, dampedResolvent_def]
    change B⁻¹ - A⁻¹ = α • (A⁻¹ * (S' - S) * B⁻¹)
    rw [hinv, hAB, Matrix.mul_smul, Matrix.smul_mul]
  have hppr_diff : pprVec S' s α - pprVec S s α =
      α • ((pprVec S s α ᵥ* (S' - S)) ᵥ* dampedResolvent S' α) := by
    rw [pprVec_def, pprVec_def, ← smul_sub, ← Matrix.vecMul_sub, hres_diff,
      Matrix.vecMul_smul, smul_comm]
    congr 1
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← Matrix.smul_vecMul,
      ← Matrix.smul_vecMul, ← pprVec_def]
  have hR_norm : ‖dampedResolvent S α‖ ≤ (1 - α)⁻¹ := by
    have h := linfty_opNorm_dampedResolvent_le zero_le_one
      (fun i ↦ (rowSumAbs_le_linfty_opNorm S i).trans hS) hα0 (by linarith)
    simpa only [mul_one] using h
  have hR'_norm : ‖dampedResolvent S' α‖ ≤ (1 - α)⁻¹ := by
    have h := linfty_opNorm_dampedResolvent_le zero_le_one
      (fun i ↦ (rowSumAbs_le_linfty_opNorm S' i).trans hS') hα0 (by linarith)
    simpa only [mul_one] using h
  have hs_l1 : Matrix.l1Norm s = 1 :=
    (Matrix.l1Norm_eq_sum_of_nonneg hs_nn).trans hs_sum
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hppr_l1 : Matrix.l1Norm (pprVec S s α) ≤ 1 := by
    rw [pprVec_def, Matrix.l1Norm_smul, abs_of_pos h1α_pos]
    calc
      (1 - α) * Matrix.l1Norm (s ᵥ* dampedResolvent S α)
          ≤ (1 - α) * (Matrix.l1Norm s * ‖dampedResolvent S α‖) :=
        mul_le_mul_of_nonneg_left (l1Norm_vecMul_le s (dampedResolvent S α)) h1α_pos.le
      _ ≤ (1 - α) * (1 * (1 - α)⁻¹) := by
        rw [hs_l1]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hR_norm zero_le_one) h1α_pos.le
      _ = 1 := by rw [one_mul, mul_inv_cancel₀ h1α_pos.ne']
  rw [Matrix.l1Norm_sub_comm, hppr_diff, Matrix.l1Norm_smul, abs_of_nonneg hα0]
  calc
    α * Matrix.l1Norm ((pprVec S s α ᵥ* (S' - S)) ᵥ* dampedResolvent S' α)
        ≤ α * (Matrix.l1Norm (pprVec S s α ᵥ* (S' - S)) * ‖dampedResolvent S' α‖) :=
      mul_le_mul_of_nonneg_left (l1Norm_vecMul_le _ _) hα0
    _ ≤ α * ((Matrix.l1Norm (pprVec S s α) * ‖S' - S‖) * (1 - α)⁻¹) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hR'_norm (norm_nonneg _)
        (mul_nonneg (Matrix.l1Norm_nonneg _) (norm_nonneg _))) hα0
      exact l1Norm_vecMul_le _ _
    _ ≤ α * ((1 * ‖S' - S‖) * (1 - α)⁻¹) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hppr_l1 (norm_nonneg _)) (inv_nonneg.mpr h1α_pos.le)) hα0
    _ = (α / (1 - α)) * ‖S - S'‖ := by
      rw [norm_sub_rev S' S]
      ring

open scoped Matrix.Norms.Operator in
private lemma rowSumAbs_sub_zeroTopRight_of_lt {N Ntilde : ℕ} (hN_lt : N < Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le))
    (i : Fin N) :
    rowSumAbs (P - zeroTopRightAndRenorm hN_lt.le P) (i.castLE hN_lt.le) =
      2 * rowSumAbs (topRightBlock hN_lt.le P) i := by
  let P0 := zeroTopRightAndRenorm hN_lt.le P
  let A := ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le)
  let B := ∑ k : Fin (Ntilde - N), P (i.castLE hN_lt.le) ⟨N + k.val, by omega⟩
  have hnn : ∀ a b, 0 ≤ P a b := fun a b ↦ Matrix.nonneg_of_mem_rowStochastic hP
  have hA_pos : 0 < A := hpos i
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ hnn _ _
  have hAB : A + B = 1 := by
    have hsum := Matrix.sum_row_of_mem_rowStochastic hP (i.castLE hN_lt.le)
    rwa [sum_fin_split hN_lt.le] at hsum
  rw [rowSumAbs_def, sum_fin_split hN_lt.le]
  have htop : ∑ j : Fin N,
      ‖(P - P0) (i.castLE hN_lt.le) (j.castLE hN_lt.le)‖ = B := by
    have hterm : ∀ j : Fin N,
        ‖(P - P0) (i.castLE hN_lt.le) (j.castLE hN_lt.le)‖ =
          P (i.castLE hN_lt.le) (j.castLE hN_lt.le) * (B / A) := fun j ↦ by
      have hp0 : P0 (i.castLE hN_lt.le) (j.castLE hN_lt.le) =
          P (i.castLE hN_lt.le) (j.castLE hN_lt.le) / A := by
        simp [P0, zeroTopRightAndRenorm_apply, i.isLt, j.isLt, A]
      have hdiff : (P - P0) (i.castLE hN_lt.le) (j.castLE hN_lt.le) =
          -(P (i.castLE hN_lt.le) (j.castLE hN_lt.le) * (B / A)) := by
        rw [Matrix.sub_apply, hp0]
        have hB1 : B = 1 - A := by linarith
        rw [hB1]
        field_simp [hA_pos.ne']
        ring
      rw [hdiff, norm_neg, Real.norm_of_nonneg
        (mul_nonneg (hnn _ _) (div_nonneg hB_nn hA_pos.le))]
    simp_rw [hterm, ← Finset.sum_mul]
    change A * (B / A) = B
    exact mul_div_cancel₀ B hA_pos.ne'
  have hbot : ∑ k : Fin (Ntilde - N),
      ‖(P - P0) (i.castLE hN_lt.le) ⟨N + k.val, by omega⟩‖ = B := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hp0 : P0 (i.castLE hN_lt.le) ⟨N + k.val, by omega⟩ = 0 := by
      simp [P0, zeroTopRightAndRenorm_apply, i.isLt]
    rw [Matrix.sub_apply, hp0, sub_zero, Real.norm_of_nonneg (hnn _ _)]
  have hB_eq : B = rowSumAbs (topRightBlock hN_lt.le P) i := by
    simp [B, rowSumAbs_def, topRightBlock_apply, Real.norm_of_nonneg (hnn _ _)]
  rw [htop, hbot, ← two_mul, hB_eq]

open scoped Matrix.Norms.Operator in
/-- Exact `L^∞` operator-norm identity `‖P - P^{(0)}‖_∞ = 2 ‖P^{12}‖_∞`. -/
theorem linfty_opNorm_sub_zeroTopRight_eq {N Ntilde : ℕ} (hN_lt : N < Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le)) :
    ‖P - zeroTopRightAndRenorm hN_lt.le P‖ = 2 * ‖topRightBlock hN_lt.le P‖ := by
  let P0 := zeroTopRightAndRenorm hN_lt.le P
  refine le_antisymm ?_ ?_
  · refine linfty_opNorm_le_of_rowSumAbs_le (mul_nonneg zero_le_two (norm_nonneg _)) fun i ↦ ?_
    by_cases hi : i.val < N
    · have hi' : (⟨i.val, hi⟩ : Fin N).castLE hN_lt.le = i := Fin.ext rfl
      rw [← hi', rowSumAbs_sub_zeroTopRight_of_lt hN_lt hP hpos ⟨i.val, hi⟩]
      exact mul_le_mul_of_nonneg_left
        (rowSumAbs_le_linfty_opNorm (topRightBlock hN_lt.le P) ⟨i.val, hi⟩) zero_le_two
    · have hzero : rowSumAbs (P - P0) i = 0 := by
        simp only [rowSumAbs_def, Matrix.sub_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by
          have hp0 : P0 i j = P i j := by simp [P0, zeroTopRightAndRenorm_apply, hi]
          rw [hp0, sub_self, norm_zero]
      rw [hzero]
      exact mul_nonneg zero_le_two (norm_nonneg _)
  · have hhalf : ‖topRightBlock hN_lt.le P‖ ≤ ‖P - P0‖ / 2 := by
      refine linfty_opNorm_le_of_rowSumAbs_le (div_nonneg (norm_nonneg _) zero_le_two) fun i ↦ ?_
      have hrow := rowSumAbs_sub_zeroTopRight_of_lt hN_lt hP hpos i
      have hle := rowSumAbs_le_linfty_opNorm (P - P0) (i.castLE hN_lt.le)
      linarith
    linarith

open scoped Matrix.Norms.Operator in
/-- Shared `ℓ¹` perturbation bound `‖π_s - π_s^{(0)}‖_1 ≤ (2 α / (1 - α)) ‖P^{12}‖_∞`. -/
theorem l1Norm_pprVec_sub_zeroTopRight_le {N Ntilde : ℕ} (hN_lt : N < Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le))
    {s : Fin Ntilde → ℝ} (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : ∑ i, s i = 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Matrix.l1Norm (pprVec P s α - pprVec (zeroTopRightAndRenorm hN_lt.le P) s α) ≤
      (2 * α / (1 - α)) * ‖topRightBlock hN_lt.le P‖ := by
  let P0 := zeroTopRightAndRenorm hN_lt.le P
  have hP0_sto : P0 ∈ Matrix.rowStochastic ℝ (Fin Ntilde) :=
    zeroTopRightAndRenorm_mem_rowStochastic hN_lt.le hP hpos
  have h1 := l1Norm_pprVec_sub_le (linfty_opNorm_le_one_of_mem_rowStochastic hP)
    (linfty_opNorm_le_one_of_mem_rowStochastic hP0_sto) hα0 hα1 hs_nn hs_sum
  rw [linfty_opNorm_sub_zeroTopRight_eq hN_lt hP hpos] at h1
  calc
    Matrix.l1Norm (pprVec P s α - pprVec P0 s α)
        ≤ (α / (1 - α)) * (2 * ‖topRightBlock hN_lt.le P‖) := h1
    _ = (2 * α / (1 - α)) * ‖topRightBlock hN_lt.le P‖ := by ring

end PerturbationBounds

/-! ### 2. Abstract Detection and Koopman Invariant Subspace Detection -/

section Detection

open scoped Matrix.Norms.Operator in
/-- Abstract detection criterion: positivity of the auxiliary separation gap on `P^{(0)}` and
`‖P^{12}‖_∞ < ((1 - α) / (4 α)) * Δ^{(0)}_s` imply positivity of the separation gap on `P`. -/
theorem vecGap_pos_of_linfty_opNorm_topRight_lt {N Ntilde : ℕ} (hN_pos : 0 < N)
    (hN_lt : N < Ntilde) {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le))
    {s : Fin Ntilde → ℝ} (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : ∑ i, s i = 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hgap : 0 < vecGap hN_pos hN_lt (pprVec (zeroTopRightAndRenorm hN_lt.le P) s α))
    (hlt : ‖topRightBlock hN_lt.le P‖ <
      ((1 - α) / (4 * α)) *
        vecGap hN_pos hN_lt (pprVec (zeroTopRightAndRenorm hN_lt.le P) s α)) :
    0 < vecGap hN_pos hN_lt (pprVec P s α) := by
  let P0 := zeroTopRightAndRenorm hN_lt.le P
  let π := pprVec P s α
  let π0 := pprVec P0 s α
  let Δ := vecGap hN_pos hN_lt π0
  have hl1 : Matrix.l1Norm (π - π0) ≤ (2 * α / (1 - α)) * ‖topRightBlock hN_lt.le P‖ :=
    l1Norm_pprVec_sub_zeroTopRight_le hN_lt hP hpos hs_nn hs_sum hα0.le hα1
  have hdiv : ‖topRightBlock hN_lt.le P‖ / Δ < (1 - α) / (4 * α) :=
    (div_lt_iff₀ hgap).mpr hlt
  have hcoeff_pos : 0 < 2 * α / (1 - α) := div_pos (by linarith) (by linarith)
  have hl1_lt : Matrix.l1Norm (π - π0) < Δ / 2 := by
    calc
      Matrix.l1Norm (π - π0)
          ≤ (2 * α / (1 - α)) * ‖topRightBlock hN_lt.le P‖ := hl1
      _ = (2 * α / (1 - α)) * ((‖topRightBlock hN_lt.le P‖ / Δ) * Δ) := by
        rw [div_mul_cancel₀ _ hgap.ne']
      _ < (2 * α / (1 - α)) * (((1 - α) / (4 * α)) * Δ) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hdiv hgap) hcoeff_pos
      _ = Δ / 2 := by
        field_simp [hα0.ne', (sub_ne_zero.mpr hα1.ne')]
        ring
  rw [vecGap_pos_iff]
  intro i j
  have hΔij : Δ ≤ π0 (i.castLE hN_lt.le) - π0 ⟨N + j.val, by omega⟩ :=
    (le_vecGap_iff hN_pos hN_lt π0 Δ).mp le_rfl i j
  have hcoord : ∀ k : Fin Ntilde, |π k - π0 k| ≤ Matrix.l1Norm (π - π0) := fun k ↦ by
    rw [Matrix.l1Norm_def]
    exact Finset.single_le_sum (f := fun m ↦ |(π - π0) m|)
      (fun m _ ↦ abs_nonneg _) (Finset.mem_univ k)
  have hi_abs := abs_le.mp (hcoord (i.castLE hN_lt.le))
  have hj_abs := abs_le.mp (hcoord ⟨N + j.val, by omega⟩)
  linarith

/-- Reachability within the top-left `N × N` block: `i` is reachable from `v` in `Q` if some
matrix power `(Q ^ k) v i` is strictly positive. -/
def IsReachableInBlock {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (v i : Fin N) : Prop :=
  ∃ k : ℕ, 0 < (Q ^ k) v i

/-- Definitional unfolding of `IsReachableInBlock`. -/
lemma isReachableInBlock_def {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (v i : Fin N) :
    IsReachableInBlock Q v i ↔ ∃ k : ℕ, 0 < (Q ^ k) v i := Iff.rfl

/-- Equivalence between `IsReachableInBlock Q v i` and existence of a directed walk from `v` to
`i` in the positive-entry support digraph `Q.supportDigraph`. -/
theorem isReachableInBlock_iff_exists_pos_walk {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : ∀ a b, 0 ≤ Q a b) (v i : Fin N) :
    IsReachableInBlock Q v i ↔
      Nonempty (TauCeti.ArrowWalk Q.supportDigraph.AdjHom v i) := by
  rw [isReachableInBlock_def, ← Matrix.reflTransGen_supportDigraph_iff_exists_pow_pos hQ v i,
    Digraph.nonempty_arrowWalk_iff_reflTransGen]

open scoped Matrix.Norms.Operator in
/-- Standard PageRank detection under the internal-block mixing condition. -/
theorem pr_detection_of_mixing {N Ntilde : ℕ} (hN_pos : 0 < N) (hN_lt : N < Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hle : ‖topRightBlock hN_lt.le P‖ <
      ((1 - α) * N / (4 * α * Ntilde)) *
        (Finset.univ.inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
          (prVec (topLeftBlock hN_lt.le (zeroTopRightAndRenorm hN_lt.le P)) α) -
          (Ntilde - N) * (1 - α) / (N * (1 - α + α * couplingEta hN_lt.le P)))) :
    0 < prGap N Ntilde hN_pos hN_lt P α := by
  let P0 := zeroTopRightAndRenorm hN_lt.le P
  let qAlpha := prVec (topLeftBlock hN_lt.le P0) α
  let qMin := Finset.univ.inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ qAlpha
  let η := couplingEta hN_lt.le P
  let lb := (N : ℝ) / Ntilde * qMin - (1 - α) * (Ntilde - N) / (Ntilde * (1 - α + α * η))
  have hP22_norm : ‖bottomRightBlock hN_lt.le P‖ ≤ 1 :=
    linfty_opNorm_bottomRightBlock_le_one hN_lt.le hP
  have hden_pos : 0 < 1 - α + α * η := by
    have hη_eq : 1 - α + α * η = 1 - α * ‖bottomRightBlock hN_lt.le P‖ := by
      dsimp only [η]
      rw [couplingEta_def]
      ring
    rw [hη_eq]
    nlinarith [norm_nonneg (bottomRightBlock hN_lt.le P)]
  have hN_pos_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hNtilde_pos_r : (0 : ℝ) < Ntilde := Nat.cast_pos.mpr (by omega)
  have hmix : ((Ntilde - N : ℕ) : ℝ) * (1 - α) / (N * (1 - α + α * η)) < qMin := by
    have hpref_pos : 0 < (1 - α) * N / (4 * α * Ntilde) :=
      div_pos (mul_pos (sub_pos.mpr hα1) hN_pos_r)
        (mul_pos (mul_pos (by norm_num) hα0) hNtilde_pos_r)
    have hprod_pos : 0 < ((1 - α) * N / (4 * α * Ntilde)) *
        (qMin - (Ntilde - N) * (1 - α) / (N * (1 - α + α * η))) :=
      (norm_nonneg (topRightBlock hN_lt.le P)).trans_lt hle
    have hsub_pos : 0 < qMin - (Ntilde - N) * (1 - α) / (N * (1 - α + α * η)) :=
      pos_of_mul_pos_right hprod_pos hpref_pos.le
    rw [Nat.cast_sub hN_lt.le]
    exact sub_pos.mp hsub_pos
  have hlb_eq : lb = ((N : ℝ) / Ntilde) *
      (qMin - ((Ntilde - N : ℕ) : ℝ) * (1 - α) / (N * (1 - α + α * η))) := by
    simp only [lb]
    rw [Nat.cast_sub hN_lt.le]
    field_simp [hN_pos_r.ne', hNtilde_pos_r.ne', hden_pos.ne']
  have hlb_pos : 0 < lb := by
    rw [hlb_eq]
    exact mul_pos (div_pos hN_pos_r hNtilde_pos_r) (sub_pos.mpr hmix)
  have hgap0 : 0 < prGap N Ntilde hN_pos hN_lt P0 α :=
    hlb_pos.trans_le (prGap_zeroTopRight_ge hN_pos hN_lt hP hpos hα0 hα1)
  have hle0 : ‖topRightBlock hN_lt.le P‖ <
      ((1 - α) / (4 * α)) * prGap N Ntilde hN_pos hN_lt P0 α := by
    have hrhs_eq : ((1 - α) * N / (4 * α * Ntilde)) *
        (qMin - (Ntilde - N) * (1 - α) / (N * (1 - α + α * η))) =
        ((1 - α) / (4 * α)) * lb := by
      rw [hlb_eq, Nat.cast_sub hN_lt.le]
      field_simp [hN_pos_r.ne', hNtilde_pos_r.ne', hα0.ne', hden_pos.ne']
    calc
      ‖topRightBlock hN_lt.le P‖
          < ((1 - α) * N / (4 * α * Ntilde)) *
              (qMin - (Ntilde - N) * (1 - α) / (N * (1 - α + α * η))) := hle
      _ = ((1 - α) / (4 * α)) * lb := hrhs_eq
      _ ≤ ((1 - α) / (4 * α)) * prGap N Ntilde hN_pos hN_lt P0 α :=
        mul_le_mul_of_nonneg_left (prGap_zeroTopRight_ge hN_pos hN_lt hP hpos hα0 hα1)
          (div_nonneg (by linarith) (by linarith))
  have hs_nn : ∀ i : Fin Ntilde, 0 ≤ prPrefVec Ntilde i := fun _ ↦
    inv_nonneg.mpr (Nat.cast_nonneg _)
  have hs_sum : ∑ i : Fin Ntilde, prPrefVec Ntilde i = 1 := by
    simp [prPrefVec_apply, hNtilde_pos_r.ne']
  exact vecGap_pos_of_linfty_opNorm_topRight_lt hN_pos hN_lt hP hpos hs_nn hs_sum hα0 hα1
    hgap0 hle0

open scoped Matrix.Norms.Operator in
/-- Multi-seed Personalized PageRank detection under block reachability from `S`. -/
theorem ppr_detection_of_reachable {N Ntilde : ℕ} (hN_pos : 0 < N) (hN_lt : N < Ntilde)
    {P : Matrix (Fin Ntilde) (Fin Ntilde) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde))
    (hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le))
    (S : Finset (Fin N)) (hS : S.Nonempty) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hreach : ∀ i : Fin N,
      ∃ v ∈ S,
        IsReachableInBlock (topLeftBlock hN_lt.le (zeroTopRightAndRenorm hN_lt.le P)) v i) :
    let P0 := zeroTopRightAndRenorm hN_lt.le P
    let R11 := dampedResolvent (topLeftBlock hN_lt.le P0) α
    0 < pprGap N Ntilde hN_pos hN_lt P0 (liftSeed hN_lt.le S) α ∧
      (‖topRightBlock hN_lt.le P‖ <
        ((1 - α) ^ 2 / (4 * α * S.card)) *
          (Finset.univ.inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
            fun i : Fin N ↦ ∑ v ∈ S, R11 v i) →
        0 < pprGap N Ntilde hN_pos hN_lt P (liftSeed hN_lt.le S) α) := by
  intro P0 R11
  let P11 := topLeftBlock hN_lt.le P0
  have hP11_sto : P11 ∈ Matrix.rowStochastic ℝ (Fin N) :=
    topLeftBlock_zeroTopRightAndRenorm_mem_rowStochastic hN_lt.le hP hpos
  have hP11_nn : ∀ a b, 0 ≤ P11 a b := fun a b ↦ Matrix.nonneg_of_mem_rowStochastic hP11_sto
  have hP11_norm : ‖P11‖ ≤ 1 := linfty_opNorm_le_one_of_mem_rowStochastic hP11_sto
  have hR11_nn : ∀ a b, 0 ≤ R11 a b :=
    dampedResolvent_nonneg hP11_nn hP11_norm hα0.le (by linarith)
  have hpow_nn : ∀ (k : ℕ) (a b : Fin N), 0 ≤ (P11 ^ k) a b := fun k a b ↦ by
    induction k generalizing a b with
    | zero => by_cases hab : a = b <;> simp [hab]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih a l) (hP11_nn l b)
  have hinf_pos : 0 < Finset.univ.inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
      (fun i : Fin N ↦ ∑ v ∈ S, R11 v i) := by
    rw [Finset.lt_inf'_iff ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩]
    intro i _
    obtain ⟨v, hvS, k, hk⟩ := hreach i
    have hsum_tsum : Summable (fun m : ℕ ↦ α ^ m * (P11 ^ m) v i) :=
      summable_pow_mul_damped hP11_norm hα0.le (by linarith) v i
    have hR_pos : 0 < R11 v i := by
      rw [show R11 v i = dampedResolvent P11 α v i from rfl,
        dampedResolvent_eq_tsum hP11_norm hα0.le (by linarith) v i]
      exact hsum_tsum.tsum_pos (fun m ↦ mul_nonneg (pow_nonneg hα0.le m) (hpow_nn m v i))
        k (mul_pos (pow_pos hα0 k) hk)
    exact hR_pos.trans_le (Finset.single_le_sum (fun u _ ↦ hR11_nn u i) hvS)
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hpref_pos : 0 < (1 - α) / S.card := div_pos (by linarith) hcard_pos
  have hgap0_eq : pprGap N Ntilde hN_pos hN_lt P0 (liftSeed hN_lt.le S) α =
      ((1 - α) / S.card) *
        Finset.univ.inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
          (fun i : Fin N ↦ ∑ v ∈ S, R11 v i) := by
    rw [pprGap_zeroTopRight_eq hN_pos hN_lt hP hpos S hS hα0 hα1]
    exact inf'_const_mul Finset.univ ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ hpref_pos _
  have hgap0_pos : 0 < pprGap N Ntilde hN_pos hN_lt P0 (liftSeed hN_lt.le S) α := by
    rw [hgap0_eq]
    exact mul_pos hpref_pos hinf_pos
  refine ⟨hgap0_pos, fun hle ↦ ?_⟩
  have hle0 : ‖topRightBlock hN_lt.le P‖ <
      ((1 - α) / (4 * α)) * pprGap N Ntilde hN_pos hN_lt P0 (liftSeed hN_lt.le S) α := by
    rw [hgap0_eq]
    have hrhs : ((1 - α) ^ 2 / (4 * α * S.card)) *
        (Finset.univ.inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
          fun i : Fin N ↦ ∑ v ∈ S, R11 v i) =
        ((1 - α) / (4 * α)) * (((1 - α) / S.card) *
          Finset.univ.inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
            (fun i : Fin N ↦ ∑ v ∈ S, R11 v i)) := by
      ring
    rwa [← hrhs]
  have hs_nn : ∀ i : Fin Ntilde, 0 ≤ seedPrefVec (liftSeed hN_lt.le S) i := fun i ↦ by
    rw [seedPrefVec_apply]
    split_ifs <;> positivity
  have hs_sum : ∑ i : Fin Ntilde, seedPrefVec (liftSeed hN_lt.le S) i = 1 := by
    have hcard_map : ((liftSeed hN_lt.le S).card : ℝ) = S.card := by
      rw [card_liftSeed hN_lt.le S]
    simp only [seedPrefVec_apply, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, hcard_map]
    exact mul_inv_cancel₀ hcard_pos.ne'
  exact vecGap_pos_of_linfty_opNorm_topRight_lt hN_pos hN_lt hP hpos hs_nn hs_sum hα0 hα1
    hgap0_pos hle0

open scoped Matrix.Norms.Operator in
/-- Exact Koopman invariant subspace specialization of multi-seed PPR detection. -/
theorem ppr_detection_of_invariant_subspace {M : Type*} {N Ntilde M_samp : ℕ} (hN_pos : 0 < N)
    (hN_lt : N < Ntilde) (ψ : Fin Ntilde → M → ℂ) (F : M → M) (x : Fin M_samp → M)
    (hX : Function.Injective (evalMatrix ψ x).mulVec)
    (hrow : ∀ i : Fin Ntilde, 0 < rowSumAbs (edmdMatrix ψ F x)ᵀ i)
    (hinv : ∀ j : Fin N, ∃ c : Fin N → ℂ,
      ∀ z : M, ψ (j.castLE hN_lt.le) (F z) = ∑ i : Fin N, c i * ψ (i.castLE hN_lt.le) z)
    (S : Finset (Fin N)) (hS : S.Nonempty) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hreach : ∀ i : Fin N,
      ∃ v ∈ S,
        IsReachableInBlock
          (topLeftBlock hN_lt.le (zeroTopRightAndRenorm hN_lt.le (rowNorm (edmdMatrix ψ F x)ᵀ)))
          v i) :
    let P := rowNorm (edmdMatrix ψ F x)ᵀ
    topRightBlock hN_lt.le P = 0 ∧
      multiSeedPprVec P (liftSeed hN_lt.le S) α =
        multiSeedPprVec (zeroTopRightAndRenorm hN_lt.le P) (liftSeed hN_lt.le S) α ∧
      (∀ j : Fin (Ntilde - N),
        multiSeedPprVec P (liftSeed hN_lt.le S) α ⟨N + j.val, by omega⟩ = 0) ∧
      0 < pprGap N Ntilde hN_pos hN_lt P (liftSeed hN_lt.le S) α := by
  intro P
  have hBL : bottomLeftBlock hN_lt.le (edmdMatrix ψ F x) = 0 :=
    bottomLeftBlock_edmdMatrix_eq_zero_of_invariant hN_lt.le ψ F x hX hinv
  have hTR : topRightBlock hN_lt.le P = 0 := by
    ext i j
    have hij : edmdMatrix ψ F x ⟨N + j.val, by omega⟩ (i.castLE hN_lt.le) = 0 := by
      simpa [bottomLeftBlock_apply] using congrFun (congrFun hBL j) i
    dsimp only [P]
    rw [topRightBlock_apply, rowNorm_apply, Matrix.transpose_apply, hij, norm_zero, zero_div,
      Matrix.zero_apply]
  have hP_sto : P ∈ Matrix.rowStochastic ℝ (Fin Ntilde) :=
    rowNorm_mem_rowStochastic (edmdMatrix ψ F x)ᵀ hrow
  have htop_sum : ∀ i : Fin N,
      ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le) = 1 := fun i ↦ by
    have hsum := Matrix.sum_row_of_mem_rowStochastic hP_sto (i.castLE hN_lt.le)
    rw [sum_fin_split hN_lt.le] at hsum
    have hbot : ∑ k : Fin (Ntilde - N), P (i.castLE hN_lt.le) ⟨N + k.val, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        simpa [topRightBlock_apply] using congrFun (congrFun hTR i) k
    rw [hbot, add_zero] at hsum
    exact hsum
  have hpos : ∀ i : Fin N,
      0 < ∑ j : Fin N, P (i.castLE hN_lt.le) (j.castLE hN_lt.le) := fun i ↦ by
    rw [htop_sum i]
    exact zero_lt_one
  have hP0_eq : zeroTopRightAndRenorm hN_lt.le P = P := by
    ext a b
    rw [zeroTopRightAndRenorm_apply]
    split_ifs with ha hb
    · have ha_sum : ∑ k : Fin N, P a (k.castLE hN_lt.le) = 1 := by
        simpa using htop_sum ⟨a.val, ha⟩
      rw [ha_sum, div_one]
    · have hb_eq : (⟨N + (b.val - N), by omega⟩ : Fin Ntilde) = b :=
        Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hb))
      have hp0 : P ((⟨a.val, ha⟩ : Fin N).castLE hN_lt.le)
          ⟨N + (b.val - N), by omega⟩ = 0 := by
        simpa [topRightBlock_apply] using congrFun (congrFun hTR ⟨a.val, ha⟩) ⟨b.val - N, by omega⟩
      have ha_eq : (⟨a.val, ha⟩ : Fin N).castLE hN_lt.le = a := Fin.ext rfl
      rw [ha_eq, hb_eq] at hp0
      exact hp0.symm
    · rfl
  have hppr_eq : multiSeedPprVec P (liftSeed hN_lt.le S) α =
      multiSeedPprVec (zeroTopRightAndRenorm hN_lt.le P) (liftSeed hN_lt.le S) α := by
    rw [hP0_eq]
  have hppr_bot : ∀ j : Fin (Ntilde - N),
      multiSeedPprVec P (liftSeed hN_lt.le S) α ⟨N + j.val, by omega⟩ = 0 := fun j ↦ by
    rw [hppr_eq]
    exact multiSeedPprVec_zeroTopRight_bottom_eq_zero hN_lt hP_sto hpos S hα0 hα1 j
  have hgap_pos : 0 < pprGap N Ntilde hN_pos hN_lt P (liftSeed hN_lt.le S) α := by
    have hgap0 := (ppr_detection_of_reachable hN_pos hN_lt hP_sto hpos S hS hα0 hα1 hreach).1
    rwa [hP0_eq] at hgap0
  exact ⟨hTR, hppr_eq, hppr_bot, hgap_pos⟩

open MeasureTheory in
open scoped ENNReal Matrix.Norms.Operator in
/-- Full exact Koopman invariant subspace specialization of multi-seed PPR detection, also proving
that the recomputed restricted EDMD matrix coincides with the population-level Koopman matrix
`popEdmdMatrix`. -/
theorem ppr_detection_of_invariant_subspace_eq_pop {M : Type*} [MeasurableSpace M]
    {μ : Measure M} {N Ntilde M_samp : ℕ} (hN_pos : 0 < N) (hN_lt : N < Ntilde)
    (ψ : Fin Ntilde → M → ℂ) (hψ_mem : ∀ i : Fin N, MemLp (ψ (i.castLE hN_lt.le)) 2 μ)
    (F : M → M) (hF : Measurable F) {C : ℝ≥0∞} (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ)
    (x : Fin M_samp → M) (hX : Function.Injective (evalMatrix ψ x).mulVec)
    (hlin : LinearIndependent ℂ (fun i : Fin N ↦ (hψ_mem i).toLp (ψ (i.castLE hN_lt.le))))
    (hrow : ∀ i : Fin Ntilde, 0 < rowSumAbs (edmdMatrix ψ F x)ᵀ i)
    (hinv : ∀ j : Fin N, ∃ c : Fin N → ℂ,
      ∀ z : M, ψ (j.castLE hN_lt.le) (F z) = ∑ i : Fin N, c i * ψ (i.castLE hN_lt.le) z)
    (S : Finset (Fin N)) (hS : S.Nonempty) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hreach : ∀ i : Fin N,
      ∃ v ∈ S,
        IsReachableInBlock
          (topLeftBlock hN_lt.le (zeroTopRightAndRenorm hN_lt.le (rowNorm (edmdMatrix ψ F x)ᵀ)))
          v i) :
    let P := rowNorm (edmdMatrix ψ F x)ᵀ
    let ψ_sub : Fin N → M → ℂ := fun i ↦ ψ (i.castLE hN_lt.le)
    topRightBlock hN_lt.le P = 0 ∧
      multiSeedPprVec P (liftSeed hN_lt.le S) α =
        multiSeedPprVec (zeroTopRightAndRenorm hN_lt.le P) (liftSeed hN_lt.le S) α ∧
      (∀ j : Fin (Ntilde - N),
        multiSeedPprVec P (liftSeed hN_lt.le S) α ⟨N + j.val, by omega⟩ = 0) ∧
      0 < pprGap N Ntilde hN_pos hN_lt P (liftSeed hN_lt.le S) α ∧
      edmdMatrix ψ_sub F x =
        popEdmdMatrix μ (fun i : Fin N ↦ (hψ_mem i).toLp (ψ_sub i))
          (koopmanOp F hF hC hmap) := by
  intro P ψ_sub
  obtain ⟨hTR, hppr_eq, hppr_bot, hgap_pos⟩ :=
    ppr_detection_of_invariant_subspace hN_pos hN_lt ψ F x hX hrow hinv S hS hα0 hα1 hreach
  have hX_sub : Function.Injective (evalMatrix ψ_sub x).mulVec :=
    injective_mulVec_evalMatrix_sub hN_lt.le ψ x hX
  have hpop := edmdMatrix_eq_popEdmdMatrix_of_invariant ψ_sub hψ_mem F hF hC hmap x hX_sub hlin hinv
  exact ⟨hTR, hppr_eq, hppr_bot, hgap_pos, hpop⟩

end Detection

end Papers.arxiv_2605_24666

