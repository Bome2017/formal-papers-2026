module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Friedland, Assaf Naor, Pierre Youssef,
   "On the Banach--Mazur radius of $\ell_\infty^n$", arXiv:2608.21112,
   https://arxiv.org/abs/2608.21112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21112.Compactness
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Determinant Maximizer and Operator-Norm Bounds

This module formalizes the determinant-maximizer analysis from Section 3 of Friedland, Naor, and
Youssef (`arXiv:2608.21112`, equations (6), (8), and (16)–(21)):

* existence of a positive definite determinant maximizer $A_t$ over the compact feasible set
  $\Lambda_{\mathbf{X}} + t\,\mathrm{conv}\,\Sigma_{\mathbf{X}}$
  (`exists_det_maximizer_feasibleSet`),
* refinement of its rank-one representation to strictly positive weights summing to $1$ and nonzero
  vectors (`exists_pos_rep_of_isMaxOn_det`),
* first-order optimality identities for the quadratic forms of $A_t^{-1}$ on the representation
  vectors and the John-type trace identity $\alpha^2 = n - t\|A_t^{-1/2}\|_{\mathbf{X} \to
  \ell_2^n}^2$ (`detMaximizer_optimality_identities`),
* Sherman–Morrison rank-one downdate bounds yielding
  $\|A_t^{-1/2}\|_{\mathbf{X} \to \ell_2^n} \le \sqrt{2n} / \sqrt{\sqrt{4t + t^2} + t} \le
  \sqrt{n} / t^{1/4}$ (`invSqrtOpNorm_detMaximizer_le`, `invSqrtOpNorm_detMaximizer_le_rpow`),
* the resulting upper bound on $\kappa_{\mathbf{X}}(t)$ (`kappaParam_le_of_pos`).
-/

public section

open scoped BigOperators RealInnerProductSpace Matrix
open Set Filter Topology

namespace Papers.arxiv_2608_21112

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem posSemidef_finset_sum_local {ι : Type*} (s : Finset ι)
    {f : ι → Matrix (Fin n) (Fin n) ℝ} (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem isUnit_of_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hA.det_pos.ne')

private theorem dotProduct_inv_pos_of_ne_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ A⁻¹ *ᵥ v := by
  simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.1 hA.inv).2 hv

private theorem dotProduct_inv_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ A⁻¹ *ᵥ v := by
  simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.1 hA.inv.posSemidef).2 v

private theorem det_add_smul_vecMulVec {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (c : ℝ) (x : Fin n → ℝ) :
    (A + c • Matrix.vecMulVec x x).det = A.det * (1 + c * (x ⬝ᵥ A⁻¹ *ᵥ x)) := by
  have hsmul : c • Matrix.vecMulVec x x = Matrix.vecMulVec (c • x) x := by
    ext a b; simp [Matrix.vecMulVec_apply, mul_assoc]
  rw [hsmul, Matrix.det_add_vecMulVec hA, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

section ExistenceAndRepresentation

/-- For $n > 0$ and $t > 0$, there exists a positive definite matrix in
$\Lambda_{\mathbf{X}} + t\,\mathrm{conv}\,\Sigma_{\mathbf{X}}$ maximizing the determinant. -/
theorem exists_det_maximizer_feasibleSet (hn : 0 < n) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {t : ℝ} (ht : 0 < t) :
    ∃ A ∈ feasibleSet e t, A.PosDef ∧ IsMaxOn Matrix.det (feasibleSet e t) A := by
  obtain ⟨A₀, hA₀_pd, hA₀_mem⟩ := exists_posDef_mem_feasibleSet hn e ht.le
  obtain ⟨A, hA_mem, hA_max⟩ :=
    (isCompact_feasibleSet e t).exists_isMaxOn ⟨A₀, hA₀_mem⟩
      (continuous_id.matrix_det.continuousOn)
  have hA_psd : A.PosSemidef := posSemidef_of_mem_feasibleSet e ht.le hA_mem
  have hA_det_pos : 0 < A.det := lt_of_lt_of_le hA₀_pd.det_pos (hA_max hA₀_mem)
  exact ⟨A, hA_mem, (posDef_iff_det_ne_zero_of_posSemidef hA_psd).2 hA_det_pos.ne', hA_max⟩

/-- Every positive definite determinant maximizer over
$\Lambda_{\mathbf{X}} + t\,\mathrm{conv}\,\Sigma_{\mathbf{X}}$ admits a rank-one representation
with strictly positive weights summing to $1$ and nonzero vectors in the $\Lambda_{\mathbf{X}}$
component. -/
theorem exists_pos_rep_of_isMaxOn_det (hn : 0 < n) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {t : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} (hmem : A ∈ feasibleSet e t)
    (hPD : A.PosDef) (hmax : IsMaxOn Matrix.det (feasibleSet e t) A) :
    ∃ (s : Fin n → ℝ) (x : Fin n → Fin n → ℝ)
      (m : ℕ) (lam : Fin m → ℝ) (y : Fin m → Fin n → ℝ),
      (∀ i, 0 < s i) ∧ (∑ i : Fin n, s i = 1) ∧ (∀ i, x i ∈ coordUnitBall e ∧ x i ≠ 0) ∧
      (∀ j, 0 < lam j) ∧ (∑ j : Fin m, lam j = 1) ∧ (∀ j, y j ∈ coordUnitBall e) ∧
      A = (∑ i : Fin n, s i • Matrix.vecMulVec (x i) (x i)) +
          t • (∑ j : Fin m, lam j • Matrix.vecMulVec (y j) (y j)) := by
  obtain ⟨B, hB_lam, C, hC_conv, hA_eq⟩ := (mem_feasibleSet_iff e t A).1 hmem
  obtain ⟨s₀, x₀, hs₀, hx₀, hsum₀, hB_eq⟩ := (mem_lambdaSet_iff e B).1 hB_lam
  obtain ⟨m, lam, y, hlam_pos, hlam_sum, hy_ball, hC_eq⟩ :=
    (mem_convexHull_sigmaSet_iff e C).1 hC_conv
  have hA_unit : IsUnit A := isUnit_of_posDef hPD
  let s₁ : Fin n → ℝ := fun i ↦ if x₀ i = 0 then 0 else s₀ i
  have hs₁_nn : ∀ i, 0 ≤ s₁ i := fun i ↦ by dsimp [s₁]; split_ifs <;> [exact le_rfl; exact hs₀ i]
  have hsum₁_le : ∑ i : Fin n, s₁ i ≤ 1 :=
    (Finset.sum_le_sum fun i _ ↦ by dsimp [s₁]; split_ifs <;> [exact hs₀ i; exact le_rfl]).trans
      hsum₀
  have hB₁_eq : B = ∑ i : Fin n, s₁ i • Matrix.vecMulVec (x₀ i) (x₀ i) := by
    rw [hB_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [s₁]; split_ifs with hx0
    · ext a b; simp [hx0]
    · rfl
  have hx₀_ne : ∀ i, 0 < s₁ i → x₀ i ≠ 0 := fun i hsi hx0 ↦ by
    have : s₁ i = 0 := by simp [s₁, hx0]
    linarith
  let S : ℝ := ∑ i : Fin n, s₁ i
  have hS_pos : 0 < S := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hs₁_nn i) fun hS0 ↦ ?_
    have hs₁_zero : ∀ i : Fin n, s₁ i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hs₁_nn j).1 hS0.symm i (Finset.mem_univ i)
    have hB0 : B = 0 := by rw [hB₁_eq]; simp [hs₁_zero]
    obtain ⟨v, hv_ball, hv_ne⟩ := exists_nonzero_mem_coordUnitBall hn e
    have hv_lam : Matrix.vecMulVec v v ∈ lambdaSet e := by
      rw [mem_lambdaSet_iff]
      let i0 : Fin n := ⟨0, hn⟩
      refine ⟨Pi.single i0 (1 : ℝ), fun _ ↦ v, fun i ↦ ?_, fun _ ↦ hv_ball, by simp, ?_⟩
      · by_cases hi : i = i0
        · subst hi; simp
        · simp [Pi.single_eq_of_ne hi]
      · rw [Finset.sum_eq_single i0]
        · simp
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ i0) h
    have hmem' : A + Matrix.vecMulVec v v ∈ feasibleSet e t :=
      (mem_feasibleSet_iff e t _).2
        ⟨Matrix.vecMulVec v v, hv_lam, C, hC_conv, by rw [hA_eq, hB0, zero_add, add_comm]⟩
    have hdet_gt : A.det < (A + Matrix.vecMulVec v v).det := by
      rw [Matrix.det_add_vecMulVec hA_unit]
      nlinarith [hPD.det_pos, dotProduct_inv_pos_of_ne_zero hPD hv_ne]
    exact absurd (hmax hmem') (not_le_of_gt hdet_gt)
  obtain ⟨i₀, hi₀_pos⟩ : ∃ i₀ : Fin n, 0 < s₁ i₀ := by
    by_contra hno; push Not at hno
    have : S = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hno i) (hs₁_nn i)
    linarith
  have hS_eq : S = 1 := by
    refine le_antisymm hsum₁_le ?_
    by_contra hlt
    have hcoef_pos : 0 < S⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hS_pos).2 (lt_of_not_ge hlt))
    have hB'_lam : S⁻¹ • B ∈ lambdaSet e := by
      rw [mem_lambdaSet_iff]
      refine ⟨fun i ↦ S⁻¹ * s₁ i, x₀, fun i ↦ mul_nonneg (inv_nonneg.2 hS_pos.le) (hs₁_nn i),
        hx₀, ?_, ?_⟩
      · rw [← Finset.mul_sum]; exact le_of_eq (inv_mul_cancel₀ hS_pos.ne')
      · rw [hB₁_eq, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
    have hA'_mem : S⁻¹ • B + t • C ∈ feasibleSet e t :=
      (mem_feasibleSet_iff e t _).2 ⟨S⁻¹ • B, hB'_lam, C, hC_conv, rfl⟩
    let c : ℝ := (S⁻¹ - 1) * s₁ i₀
    have hc_pos : 0 < c := mul_pos hcoef_pos hi₀_pos
    let R : Matrix (Fin n) (Fin n) ℝ :=
      ∑ i ∈ Finset.univ.erase i₀, ((S⁻¹ - 1) * s₁ i) • Matrix.vecMulVec (x₀ i) (x₀ i)
    have hdecomp : S⁻¹ • B + t • C = (A + c • Matrix.vecMulVec (x₀ i₀) (x₀ i₀)) + R := by
      have hBsplit : (S⁻¹ - 1) • B = c • Matrix.vecMulVec (x₀ i₀) (x₀ i₀) + R := by
        rw [hB₁_eq, Finset.smul_sum]
        simp_rw [smul_smul]
        exact (Finset.add_sum_erase Finset.univ
          (fun i ↦ ((S⁻¹ - 1) * s₁ i) • Matrix.vecMulVec (x₀ i) (x₀ i))
          (Finset.mem_univ i₀)).symm
      have hSinvB : S⁻¹ • B = B + (S⁻¹ - 1) • B := by rw [sub_smul, one_smul, add_sub_cancel]
      rw [hSinvB, hBsplit, hA_eq]; abel
    have hR_psd : R.PosSemidef := posSemidef_finset_sum_local _ fun i _ ↦
      (posSemidef_vecMulVec_self (x₀ i)).smul (mul_nonneg hcoef_pos.le (hs₁_nn i))
    have hmid_psd : (A + c • Matrix.vecMulVec (x₀ i₀) (x₀ i₀)).PosSemidef :=
      hPD.posSemidef.add ((posSemidef_vecMulVec_self (x₀ i₀)).smul hc_pos.le)
    have hdet_le : (A + c • Matrix.vecMulVec (x₀ i₀) (x₀ i₀)).det ≤ (S⁻¹ • B + t • C).det := by
      rw [hdecomp]; exact hmid_psd.det_le_det_add hR_psd
    have hdet_gt : A.det < (A + c • Matrix.vecMulVec (x₀ i₀) (x₀ i₀)).det := by
      rw [det_add_smul_vecMulVec hA_unit]
      have hcq : 0 < c * (x₀ i₀ ⬝ᵥ A⁻¹ *ᵥ x₀ i₀) :=
        mul_pos hc_pos (dotProduct_inv_pos_of_ne_zero hPD (hx₀_ne i₀ hi₀_pos))
      nlinarith [hPD.det_pos]
    exact absurd (hmax hA'_mem) (not_le_of_gt (lt_of_lt_of_le hdet_gt hdet_le))
  let Z : Finset (Fin n) := Finset.univ.filter fun i ↦ s₁ i = 0
  have hi₀_not_Z : i₀ ∉ Z := by simp [Z, hi₀_pos.ne']
  let T : Finset (Fin n) := insert i₀ Z
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := by
    rw [Finset.card_insert_of_notMem hi₀_not_Z, Nat.cast_add, Nat.cast_one]; positivity
  let s : Fin n → ℝ := fun i ↦ if i ∈ T then s₁ i₀ / (T.card : ℝ) else s₁ i
  let x : Fin n → Fin n → ℝ := fun i ↦ if i ∈ T then x₀ i₀ else x₀ i
  have hs_pos : ∀ i, 0 < s i := fun i ↦ by
    dsimp [s]; split_ifs with hi
    · exact div_pos hi₀_pos hT_pos
    · have hne0 : s₁ i ≠ 0 := by simpa [Z] using fun hZ ↦ hi (Finset.mem_insert_of_mem hZ)
      exact lt_of_le_of_ne (hs₁_nn i) hne0.symm
  have hx_prop : ∀ i, x i ∈ coordUnitBall e ∧ x i ≠ 0 := fun i ↦ by
    dsimp [x]; split_ifs with hi
    · exact ⟨hx₀ i₀, hx₀_ne i₀ hi₀_pos⟩
    · have hne0 : s₁ i ≠ 0 := by simpa [Z] using fun hZ ↦ hi (Finset.mem_insert_of_mem hZ)
      exact ⟨hx₀ i, hx₀_ne i (lt_of_le_of_ne (hs₁_nn i) hne0.symm)⟩
  have hs_sum : ∑ i : Fin n, s i = 1 := by
    rw [← Finset.sum_add_sum_compl T s, ← hS_eq]
    dsimp only [S]
    rw [← Finset.sum_add_sum_compl T s₁]
    congr 1
    · have h1 : ∑ i ∈ T, s i = ∑ _i ∈ T, (s₁ i₀ / (T.card : ℝ)) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [s, hi]
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hT_pos.ne',
        Finset.sum_insert hi₀_not_Z,
        Finset.sum_eq_zero fun i hi ↦ (Finset.mem_filter.1 hi).2, add_zero]
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [s, Finset.mem_compl.1 hi]
  have hB_new : ∑ i : Fin n, s i • Matrix.vecMulVec (x i) (x i) = B := by
    rw [hB₁_eq, ← Finset.sum_add_sum_compl T (fun i ↦ s i • Matrix.vecMulVec (x i) (x i)),
      ← Finset.sum_add_sum_compl T (fun i ↦ s₁ i • Matrix.vecMulVec (x₀ i) (x₀ i))]
    congr 1
    · have h1 : ∑ i ∈ T, s i • Matrix.vecMulVec (x i) (x i) =
          ∑ _i ∈ T, (s₁ i₀ / (T.card : ℝ)) • Matrix.vecMulVec (x₀ i₀) (x₀ i₀) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [s, x, hi]
      rw [h1, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_div_cancel₀ _ hT_pos.ne', Finset.sum_insert hi₀_not_Z,
        Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.1 hi).2], add_zero]
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [s, x, Finset.mem_compl.1 hi]
  exact ⟨s, x, m, lam, y, hs_pos, hs_sum, hx_prop, hlam_pos, hlam_sum, hy_ball,
    by rw [hA_eq, hB_new, hC_eq]⟩

end ExistenceAndRepresentation

section FirstOrderOptimality

private theorem hasDerivAt_det_add_smul {A H : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    HasDerivAt (fun h : ℝ ↦ (A + h • H).det) (A.det * (A⁻¹ * H).trace) 0 := by
  have hA_det : IsUnit A.det := isUnit_iff_ne_zero.2 hA.det_pos.ne'
  have hfac : ∀ h : ℝ, (A + h • H).det = A.det * (1 + h • (A⁻¹ * H)).det := fun h ↦ by
    have hmul : A * (1 + h • (A⁻¹ * H)) = A + h • H := by
      rw [mul_add, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv A hA_det, one_mul]
    rw [← hmul, Matrix.det_mul]
  have hderiv : HasDerivAt (fun h : ℝ ↦ A.det * (1 + h • (A⁻¹ * H)).det)
      (A.det * (A⁻¹ * H).trace) 0 :=
    HasDerivAt.const_mul A.det (Matrix.hasDerivAt_det_one_add_smul (A⁻¹ * H))
  simpa only [hfac] using hderiv

private theorem deriv_nonpos_of_max_Icc {f : ℝ → ℝ} {d δ : ℝ} (hδ : 0 < δ)
    (hderiv : HasDerivAt f d 0) (hmax : ∀ h ∈ Icc 0 δ, f h ≤ f 0) :
    d ≤ 0 := by
  have htend : Tendsto (fun h : ℝ ↦ h⁻¹ * (f h - f 0)) (𝓝[>] 0) (𝓝 d) := by
    simpa [smul_eq_mul, zero_add] using hderiv.tendsto_slope_zero_right
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hh.1.le)
    (sub_nonpos.2 (hmax h ⟨hh.1.le, hh.2.le⟩))

private theorem deriv_eq_zero_of_max_Ioo {f : ℝ → ℝ} {d δ : ℝ} (hδ : 0 < δ)
    (hderiv : HasDerivAt f d 0) (hmax : ∀ h ∈ Ioo (-δ) δ, f h ≤ f 0) :
    d = 0 := by
  have hd_le : d ≤ 0 :=
    deriv_nonpos_of_max_Icc (half_pos hδ) hderiv fun h hh ↦
      hmax h ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hneg_deriv : HasDerivAt (fun h : ℝ ↦ f (-h)) (-d) 0 := by
    have h0 : HasDerivAt f d (-(0 : ℝ)) := by simpa using hderiv
    simpa [Function.comp_def] using
      HasDerivAt.comp (0 : ℝ) h0 (HasDerivAt.neg (hasDerivAt_id (0 : ℝ)))
  have hneg_le : -d ≤ 0 :=
    deriv_nonpos_of_max_Icc (half_pos hδ) hneg_deriv fun h hh ↦ by
      simpa using hmax (-h) ⟨by linarith [hh.2], by linarith [hh.1]⟩
  linarith

private theorem trace_inv_mul_sub_vecMulVec (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    (A⁻¹ * (Matrix.vecMulVec u u - Matrix.vecMulVec v v)).trace =
      u ⬝ᵥ A⁻¹ *ᵥ u - v ⬝ᵥ A⁻¹ *ᵥ v := by
  rw [mul_sub, Matrix.trace_sub, trace_mul_vecMulVec, trace_mul_vecMulVec]

/-- First-order optimality identities for a positive definite determinant maximizer $A_t$ over
$\Lambda_{\mathbf{X}} + t\,\mathrm{conv}\,\Sigma_{\mathbf{X}}$:
1. every vector $y_j$ in the $\mathrm{conv}\,\Sigma_{\mathbf{X}}$ component maximizes the quadratic
   form $z \mapsto \langle z, A_t^{-1} z \rangle$ on $B_{\mathbf{X}}$;
2. every vector $x_i$ in the $\Lambda_{\mathbf{X}}$ component has the same value $\alpha^2 > 0$
   for $\langle x_i, A_t^{-1} x_i \rangle$;
3. $\alpha^2 = n - t \|A_t^{-1/2}\|_{\mathbf{X} \to \ell_2^n}^2$. -/
theorem detMaximizer_optimality_identities (hn : 0 < n) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {t : ℝ} (ht : 0 < t) {A : Matrix (Fin n) (Fin n) ℝ} (hPD : A.PosDef)
    (hmax : IsMaxOn Matrix.det (feasibleSet e t) A)
    {s : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    {m : ℕ} {lam : Fin m → ℝ} {y : Fin m → Fin n → ℝ}
    (hs_pos : ∀ i, 0 < s i) (hs_sum : ∑ i : Fin n, s i = 1)
    (hx_ball : ∀ i, x i ∈ coordUnitBall e) (hx_ne : ∀ i, x i ≠ 0)
    (hlam_pos : ∀ j, 0 < lam j) (hlam_sum : ∑ j : Fin m, lam j = 1)
    (hy_ball : ∀ j, y j ∈ coordUnitBall e)
    (hA_eq : A = (∑ i : Fin n, s i • Matrix.vecMulVec (x i) (x i)) +
      t • (∑ j : Fin m, lam j • Matrix.vecMulVec (y j) (y j))) :
    (∀ j : Fin m, y j ⬝ᵥ A⁻¹ *ᵥ y j = invSqrtOpNorm e hPD ^ 2) ∧
    ∃ α : ℝ, 0 < α ∧
      (∀ i : Fin n, x i ⬝ᵥ A⁻¹ *ᵥ x i = α ^ 2) ∧
      α ^ 2 = (n : ℝ) - t * invSqrtOpNorm e hPD ^ 2 := by
  let B : Matrix (Fin n) (Fin n) ℝ := ∑ i : Fin n, s i • Matrix.vecMulVec (x i) (x i)
  let C : Matrix (Fin n) (Fin n) ℝ := ∑ j : Fin m, lam j • Matrix.vecMulVec (y j) (y j)
  have hB_lam : B ∈ lambdaSet e :=
    (mem_lambdaSet_iff e B).2 ⟨s, x, fun i ↦ (hs_pos i).le, hx_ball, hs_sum.le, rfl⟩
  have hC_conv : C ∈ convexHull ℝ (sigmaSet e) :=
    (mem_convexHull_sigmaSet_iff e C).2 ⟨m, lam, y, hlam_pos, hlam_sum, hy_ball, rfl⟩
  have hy_eq : ∀ j : Fin m, y j ⬝ᵥ A⁻¹ *ᵥ y j = invSqrtOpNorm e hPD ^ 2 := by
    intro j
    refine le_antisymm (dotProduct_inv_le_invSqrtOpNorm_sq e hPD (hy_ball j)) ?_
    rw [invSqrtOpNorm_sq_le_iff e hPD (dotProduct_inv_nonneg hPD (y j))]
    intro z hz
    let H : Matrix (Fin n) (Fin n) ℝ :=
      t • (Matrix.vecMulVec z z - Matrix.vecMulVec (y j) (y j))
    have hpath : ∀ h ∈ Icc 0 (lam j), A + h • H ∈ feasibleSet e t := by
      intro h hh
      let C' : Matrix (Fin n) (Fin n) ℝ :=
        C + h • (Matrix.vecMulVec z z - Matrix.vecMulVec (y j) (y j))
      have hC'_conv : C' ∈ convexHull ℝ (sigmaSet e) := by
        rw [convexHull_eq]
        let w : Option (Fin m) → ℝ := fun o ↦ match o with
          | none => h
          | some k => if k = j then lam j - h else lam k
        let p : Option (Fin m) → Matrix (Fin n) (Fin n) ℝ := fun o ↦ match o with
          | none => Matrix.vecMulVec z z
          | some k => Matrix.vecMulVec (y k) (y k)
        have hw0 : ∀ o ∈ (Finset.univ : Finset (Option (Fin m))), 0 ≤ w o := by
          intro o _; cases o with
          | none => exact hh.1
          | some k => dsimp [w]; split_ifs <;> [linarith [hh.2]; exact (hlam_pos k).le]
        have hwsum : ∑ o : Option (Fin m), w o = 1 := by
          rw [Fintype.sum_option]
          have hsub : ∀ k : Fin m,
              (if k = j then lam j - h else lam k) = lam k - (if k = j then h else 0) :=
            fun k ↦ by split_ifs with hk <;> [subst hk; skip] <;> ring
          dsimp [w]; simp_rw [hsub]
          simp only [Finset.sum_sub_distrib, hlam_sum, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
          ring
        refine ⟨Option (Fin m), Finset.univ, w, p, hw0, hwsum, fun o _ ↦ ?_, ?_⟩
        · cases o with
          | none => exact (mem_sigmaSet_iff e _).2 ⟨z, hz, rfl⟩
          | some k => exact (mem_sigmaSet_iff e _).2 ⟨y k, hy_ball k, rfl⟩
        · rw [Finset.centerMass_eq_of_sum_1 _ _ hwsum, Fintype.sum_option]
          have hterm : ∀ k : Fin m,
              w (some k) • p (some k) =
                lam k • Matrix.vecMulVec (y k) (y k) -
                  (if k = j then h • Matrix.vecMulVec (y j) (y j) else 0) := fun k ↦ by
            dsimp [w, p]; split_ifs with hk
            · subst hk; rw [sub_smul]
            · simp
          simp_rw [hterm]
          simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          dsimp [C', C, w, p]; rw [smul_sub]; abel
      exact (mem_feasibleSet_iff e t _).2
        ⟨B, hB_lam, C', hC'_conv, by dsimp [C', H]; rw [hA_eq, smul_add, smul_comm t h, add_assoc]⟩
    have hd_le : A.det * (A⁻¹ * H).trace ≤ 0 :=
      deriv_nonpos_of_max_Icc (hlam_pos j) (hasDerivAt_det_add_smul hPD) fun h hh ↦ by
        simpa using hmax (hpath h hh)
    have htr : (A⁻¹ * H).trace = t * (z ⬝ᵥ A⁻¹ *ᵥ z - y j ⬝ᵥ A⁻¹ *ᵥ y j) := by
      dsimp [H]; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_inv_mul_sub_vecMulVec]
    rw [htr] at hd_le
    have hAt : 0 < A.det * t := mul_pos hPD.det_pos ht
    nlinarith
  have hx_eq_all : ∀ i k : Fin n, x i ⬝ᵥ A⁻¹ *ᵥ x i = x k ⬝ᵥ A⁻¹ *ᵥ x k := by
    intro i k
    by_cases hik : i = k
    · subst hik; rfl
    · let δ : ℝ := min (s i) (s k)
      have hδ : 0 < δ := lt_min (hs_pos i) (hs_pos k)
      let H : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.vecMulVec (x i) (x i) - Matrix.vecMulVec (x k) (x k)
      have hpath : ∀ h ∈ Ioo (-δ) δ, A + h • H ∈ feasibleSet e t := by
        intro h hh
        let s' : Fin n → ℝ := fun r ↦
          s r + (if r = i then h else 0) - (if r = k then h else 0)
        have hs'_nn : ∀ r : Fin n, 0 ≤ s' r := fun r ↦ by
          dsimp [s']
          by_cases hri : r = i
          · subst hri; simp only [↓reduceIte, hik, sub_zero]
            linarith [hh.1, min_le_left (s r) (s k)]
          · by_cases hrk : r = k
            · subst hrk; simp only [hri, ↓reduceIte, add_zero]
              linarith [hh.2, min_le_right (s i) (s r)]
            · simp only [hri, hrk, ↓reduceIte, add_zero, sub_zero]; exact (hs_pos r).le
        have hs'_sum : ∑ r : Fin n, s' r ≤ 1 := by
          dsimp [s']
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, hs_sum]
          linarith
        have hB'_eq : B + h • H = ∑ r : Fin n, s' r • Matrix.vecMulVec (x r) (x r) := by
          have hterm : ∀ r : Fin n,
              s' r • Matrix.vecMulVec (x r) (x r) =
                s r • Matrix.vecMulVec (x r) (x r) +
                  (if r = i then h • Matrix.vecMulVec (x i) (x i) else 0) -
                  (if r = k then h • Matrix.vecMulVec (x k) (x k) else 0) := fun r ↦ by
            dsimp [s']
            by_cases hri : r = i
            · subst hri; simp [hik, add_smul]
            · by_cases hrk : r = k
              · subst hrk; simp [hri, sub_smul]
              · simp [hri, hrk]
          simp_rw [hterm]
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          dsimp [B, H]; rw [smul_sub]; abel
        exact (mem_feasibleSet_iff e t _).2
          ⟨B + h • H, (mem_lambdaSet_iff e _).2 ⟨s', x, hs'_nn, hx_ball, hs'_sum, hB'_eq⟩,
            C, hC_conv, by rw [hA_eq]; abel⟩
      have hd0 : A.det * (A⁻¹ * H).trace = 0 :=
        deriv_eq_zero_of_max_Ioo hδ (hasDerivAt_det_add_smul hPD) fun h hh ↦ by
          simpa using hmax (hpath h hh)
      have htr0 : (A⁻¹ * H).trace = 0 := (mul_eq_zero.1 hd0).resolve_left hPD.det_pos.ne'
      have hsub0 : x i ⬝ᵥ A⁻¹ *ᵥ x i - x k ⬝ᵥ A⁻¹ *ᵥ x k = 0 := by
        simpa [H, trace_inv_mul_sub_vecMulVec] using htr0
      linarith
  let i₀ : Fin n := ⟨0, hn⟩
  let α : ℝ := Real.sqrt (x i₀ ⬝ᵥ A⁻¹ *ᵥ x i₀)
  have hq0_pos : 0 < x i₀ ⬝ᵥ A⁻¹ *ᵥ x i₀ := dotProduct_inv_pos_of_ne_zero hPD (hx_ne i₀)
  have hx_α : ∀ i : Fin n, x i ⬝ᵥ A⁻¹ *ᵥ x i = α ^ 2 := fun i ↦
    (hx_eq_all i i₀).trans (Real.sq_sqrt hq0_pos.le).symm
  have htrace_id : (n : ℝ) = α ^ 2 + t * invSqrtOpNorm e hPD ^ 2 := by
    have htr_lhs : (A⁻¹ * A).trace = (n : ℝ) := by
      rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hPD.det_pos.ne'), Matrix.trace_one,
        Fintype.card_fin]
    have htr_rhs : (A⁻¹ * A).trace = α ^ 2 + t * invSqrtOpNorm e hPD ^ 2 := by
      have hmulA : A⁻¹ * A = A⁻¹ * B + t • (A⁻¹ * C) := by
        calc A⁻¹ * A = A⁻¹ * (B + t • C) := congr_arg (A⁻¹ * ·) hA_eq
          _ = A⁻¹ * B + t • (A⁻¹ * C) := by rw [mul_add, Matrix.mul_smul]
      rw [hmulA, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      dsimp only [B, C]
      rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
      have hsum1 : ∑ i : Fin n, (A⁻¹ * (s i • Matrix.vecMulVec (x i) (x i))).trace = α ^ 2 := by
        simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_vecMulVec, hx_α,
          ← Finset.sum_mul, hs_sum, one_mul]
      have hsum2 : ∑ j : Fin m, (A⁻¹ * (lam j • Matrix.vecMulVec (y j) (y j))).trace =
          invSqrtOpNorm e hPD ^ 2 := by
        simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_vecMulVec, hy_eq,
          ← Finset.sum_mul, hlam_sum, one_mul]
      rw [hsum1, hsum2]
    linarith
  exact ⟨hy_eq, α, Real.sqrt_pos.2 hq0_pos, hx_α, by linarith⟩

end FirstOrderOptimality

section OperatorNormBound

private theorem vecMul_inv_eq_mulVec_of_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (v : Fin n → ℝ) : v ᵥ* A⁻¹ = A⁻¹ *ᵥ v := by
  have hsymm : A⁻¹ᵀ = A⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.inv.isHermitian.eq
  ext j
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hentry : A⁻¹ k j = A⁻¹ j k := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsymm j) k
  rw [hentry, mul_comm]

/-- Sharp operator-norm upper bound for a positive definite determinant maximizer over
$\Lambda_{\mathbf{X}} + t\,\mathrm{conv}\,\Sigma_{\mathbf{X}}$:
$$\|A_t^{-1/2}\|_{\mathbf{X} \to \ell_2^n} \le
  \frac{\sqrt{2n}}{\sqrt{\sqrt{4t + t^2} + t}}.$$ -/
theorem invSqrtOpNorm_detMaximizer_le (hn : 0 < n) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {t : ℝ} (ht : 0 < t) {A : Matrix (Fin n) (Fin n) ℝ} (hmem : A ∈ feasibleSet e t)
    (hPD : A.PosDef) (hmax : IsMaxOn Matrix.det (feasibleSet e t) A) :
    invSqrtOpNorm e hPD ≤
      Real.sqrt (2 * (n : ℝ)) / Real.sqrt (Real.sqrt (4 * t + t ^ 2) + t) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  obtain ⟨s, x, m, lam, y, hs_pos, hs_sum, hx_prop, hlam_pos, hlam_sum, hy_ball, hA_eq⟩ :=
    exists_pos_rep_of_isMaxOn_det hn e hmem hPD hmax
  obtain ⟨_, α, _, hx_α, hα_id⟩ :=
    detMaximizer_optimality_identities hn e ht hPD hmax hs_pos hs_sum
      (fun i ↦ (hx_prop i).1) (fun i ↦ (hx_prop i).2) hlam_pos hlam_sum hy_ball hA_eq
  let u : ℝ := invSqrtOpNorm e hPD ^ 2
  have hu_pos : 0 < u := sq_pos_of_pos (invSqrtOpNorm_pos hn e hPD)
  obtain ⟨i₀, hi₀_le⟩ : ∃ i₀ : Fin n, s i₀ ≤ 1 / (n : ℝ) := by
    by_contra hno; push Not at hno
    have hlt : ∑ _i : Fin n, (1 / (n : ℝ)) < ∑ i : Fin n, s i :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦ hno i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hnpos.ne', hs_sum] at hlt
    exact lt_irrefl 1 hlt
  have hdenom_n_pos : 0 < 1 - α ^ 2 / (n : ℝ) := by
    have : α ^ 2 / (n : ℝ) < 1 := (div_lt_one hnpos).2 (by nlinarith)
    linarith
  have hdenom_le : 1 - α ^ 2 / (n : ℝ) ≤ 1 - s i₀ * α ^ 2 := by
    have h1 : s i₀ * α ^ 2 ≤ (1 / (n : ℝ)) * α ^ 2 :=
      mul_le_mul_of_nonneg_right hi₀_le (sq_nonneg α)
    rw [one_div_mul_eq_div] at h1; linarith
  have hdenom_pos : 0 < 1 - s i₀ * α ^ 2 := lt_of_lt_of_le hdenom_n_pos hdenom_le
  let C : Matrix (Fin n) (Fin n) ℝ := ∑ j : Fin m, lam j • Matrix.vecMulVec (y j) (y j)
  have hC_conv : C ∈ convexHull ℝ (sigmaSet e) :=
    (mem_convexHull_sigmaSet_iff e C).2 ⟨m, lam, y, hlam_pos, hlam_sum, hy_ball, rfl⟩
  let D : Matrix (Fin n) (Fin n) ℝ := A - s i₀ • Matrix.vecMulVec (x i₀) (x i₀)
  have hD_sum : D = (∑ i ∈ Finset.univ.erase i₀, s i • Matrix.vecMulVec (x i) (x i)) + t • C := by
    have hsplit : ∑ i : Fin n, s i • Matrix.vecMulVec (x i) (x i) =
        s i₀ • Matrix.vecMulVec (x i₀) (x i₀) +
          ∑ i ∈ Finset.univ.erase i₀, s i • Matrix.vecMulVec (x i) (x i) :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ s i • Matrix.vecMulVec (x i) (x i))
        (Finset.mem_univ i₀)).symm
    dsimp [D, C]; rw [hA_eq, hsplit]; abel
  have hD_psd : D.PosSemidef := by
    rw [hD_sum]
    exact (posSemidef_finset_sum_local _ fun i _ ↦
      (posSemidef_vecMulVec_self (x i)).smul (hs_pos i).le).add
      ((posSemidef_of_mem_convexHull_sigmaSet e hC_conv).smul ht.le)
  have hD_add : D = A + (-s i₀) • Matrix.vecMulVec (x i₀) (x i₀) := by simp [D, sub_eq_add_neg]
  have hA_unit : IsUnit A := isUnit_of_posDef hPD
  have hD_det_pos : 0 < D.det := by
    have hD_det : D.det = A.det * (1 - s i₀ * α ^ 2) := by
      rw [hD_add, det_add_smul_vecMulVec hA_unit, hx_α i₀]; ring
    rw [hD_det]; exact mul_pos hPD.det_pos hdenom_pos
  have hD_pd : D.PosDef := (posDef_iff_det_ne_zero_of_posSemidef hD_psd).2 hD_det_pos.ne'
  have hD_unit : IsUnit D := isUnit_of_posDef hD_pd
  have hD_max_quad : ∀ v ∈ coordUnitBall e, v ⬝ᵥ D⁻¹ *ᵥ v ≤ x i₀ ⬝ᵥ D⁻¹ *ᵥ x i₀ := by
    intro v hv
    have hmem_v : D + s i₀ • Matrix.vecMulVec v v ∈ feasibleSet e t := by
      let x' : Fin n → Fin n → ℝ := fun i ↦ if i = i₀ then v else x i
      have hx'_ball : ∀ i : Fin n, x' i ∈ coordUnitBall e := fun i ↦ by
        dsimp [x']; split_ifs <;> [exact hv; exact (hx_prop i).1]
      have hB'_eq : (∑ i ∈ Finset.univ.erase i₀, s i • Matrix.vecMulVec (x i) (x i)) +
          s i₀ • Matrix.vecMulVec v v =
          ∑ i : Fin n, s i • Matrix.vecMulVec (x' i) (x' i) := by
        rw [← Finset.sum_erase_add Finset.univ (fun i ↦ s i • Matrix.vecMulVec (x' i) (x' i))
          (Finset.mem_univ i₀)]
        congr 1
        · exact Finset.sum_congr rfl fun i hi ↦ by simp [x', (Finset.mem_erase.1 hi).1]
        · simp [x']
      exact (mem_feasibleSet_iff e t _).2
        ⟨(∑ i ∈ Finset.univ.erase i₀, s i • Matrix.vecMulVec (x i) (x i)) +
          s i₀ • Matrix.vecMulVec v v,
          (mem_lambdaSet_iff e _).2 ⟨s, x', fun i ↦ (hs_pos i).le, hx'_ball, hs_sum.le, hB'_eq⟩,
          C, hC_conv, by rw [hD_sum]; abel⟩
    have hdet_v : (D + s i₀ • Matrix.vecMulVec v v).det =
        D.det * (1 + s i₀ * (v ⬝ᵥ D⁻¹ *ᵥ v)) := det_add_smul_vecMulVec hD_unit (s i₀) v
    have hdet_A : A.det = D.det * (1 + s i₀ * (x i₀ ⬝ᵥ D⁻¹ *ᵥ x i₀)) := by
      have hA_back : A = D + s i₀ • Matrix.vecMulVec (x i₀) (x i₀) := by simp [D]
      conv_lhs => rw [hA_back]
      exact det_add_smul_vecMulVec hD_unit (s i₀) (x i₀)
    have hle : (D + s i₀ • Matrix.vecMulVec v v).det ≤ A.det := hmax hmem_v
    rw [hdet_v, hdet_A] at hle
    have hDs : 0 < D.det * s i₀ := mul_pos hD_det_pos (hs_pos i₀)
    nlinarith
  have hD_inv : D⁻¹ = A⁻¹ + (s i₀ / (1 - s i₀ * α ^ 2)) •
      Matrix.vecMulVec (A⁻¹ *ᵥ x i₀) (A⁻¹ *ᵥ x i₀) := by
    have hsm_den : 1 + (-s i₀) * (x i₀ ⬝ᵥ A⁻¹ *ᵥ x i₀) ≠ 0 := by rw [hx_α i₀]; linarith
    rw [hD_add, Matrix.sherman_morrison_inv_add_smul_vecMulVec hA_unit (-s i₀) hsm_den,
      vecMul_inv_eq_mulVec_of_posDef hPD (x i₀), hx_α i₀, sub_eq_add_neg, ← neg_smul]
    congr 1; ring_nf
  have hD_quad : ∀ v : Fin n → ℝ,
      v ⬝ᵥ D⁻¹ *ᵥ v =
        v ⬝ᵥ A⁻¹ *ᵥ v + (s i₀ / (1 - s i₀ * α ^ 2)) * ((A⁻¹ *ᵥ x i₀) ⬝ᵥ v) ^ 2 := fun v ↦ by
    rw [hD_inv, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, dotProduct_vecMulVec_mulVec]
  have hD_i₀ : x i₀ ⬝ᵥ D⁻¹ *ᵥ x i₀ = α ^ 2 / (1 - s i₀ * α ^ 2) := by
    rw [hD_quad (x i₀), dotProduct_comm (A⁻¹ *ᵥ x i₀) (x i₀), hx_α i₀,
      eq_div_iff hdenom_pos.ne', add_mul, mul_right_comm, div_mul_cancel₀ _ hdenom_pos.ne']
    ring
  have hu_le_frac : u ≤ α ^ 2 / (1 - s i₀ * α ^ 2) := by
    rw [invSqrtOpNorm_sq_le_iff e hPD (div_nonneg (sq_nonneg α) hdenom_pos.le)]
    intro v hv
    have hA_le_D : v ⬝ᵥ A⁻¹ *ᵥ v ≤ v ⬝ᵥ D⁻¹ *ᵥ v := by
      rw [hD_quad v]
      have hnn : 0 ≤ (s i₀ / (1 - s i₀ * α ^ 2)) * ((A⁻¹ *ᵥ x i₀) ⬝ᵥ v) ^ 2 :=
        mul_nonneg (div_nonneg (hs_pos i₀).le hdenom_pos.le) (sq_nonneg _)
      linarith
    exact hA_le_D.trans ((hD_max_quad v hv).trans hD_i₀.le)
  have hu_le_n : u ≤ (n : ℝ) ^ 2 / (t * u) - (n : ℝ) := by
    have h1 : α ^ 2 / (1 - s i₀ * α ^ 2) ≤ α ^ 2 / (1 - α ^ 2 / (n : ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg α) hdenom_n_pos hdenom_le
    have h2 : α ^ 2 / (1 - α ^ 2 / (n : ℝ)) = (n : ℝ) ^ 2 / (t * u) - (n : ℝ) := by
      have htu_ne : t * u ≠ 0 := (mul_pos ht hu_pos).ne'
      have hdn_eq : 1 - α ^ 2 / (n : ℝ) = (t * u) / (n : ℝ) := by
        rw [hα_id]; field_simp [hnpos.ne']; ring
      rw [hdn_eq, hα_id]; field_simp [hnpos.ne', htu_ne]; ring
    exact hu_le_frac.trans (h1.trans h2.le)
  have hquad : t * u ^ 2 + (n : ℝ) * t * u ≤ (n : ℝ) ^ 2 := by
    have htu_pos : 0 < t * u := mul_pos ht hu_pos
    have hmul := mul_le_mul_of_nonneg_right hu_le_n htu_pos.le
    rw [sub_mul, div_mul_cancel₀ _ htu_pos.ne'] at hmul
    nlinarith
  let R : ℝ := Real.sqrt (4 * t + t ^ 2)
  have hR_sq : R ^ 2 = 4 * t + t ^ 2 := Real.sq_sqrt (by positivity)
  have hRt_pos : 0 < R + t := by have : 0 < R := Real.sqrt_pos.2 (by positivity); positivity
  let u₀ : ℝ := 2 * (n : ℝ) / (R + t)
  have hu₀_eq : t * u₀ ^ 2 + (n : ℝ) * t * u₀ = (n : ℝ) ^ 2 := by
    dsimp [u₀]; field_simp [hRt_pos.ne']; nlinarith [hR_sq]
  have hu_le_u₀ : u ≤ u₀ := by
    have hdiff : t * (u - u₀) * (u + u₀ + (n : ℝ)) ≤ 0 := by
      have hfac : t * (u - u₀) * (u + u₀ + (n : ℝ)) =
          (t * u ^ 2 + (n : ℝ) * t * u) - (t * u₀ ^ 2 + (n : ℝ) * t * u₀) := by ring
      rw [hfac, hu₀_eq]; linarith
    have hu₀_pos : 0 < u₀ := div_pos (by positivity) hRt_pos
    nlinarith [mul_pos ht (show 0 < u + u₀ + (n : ℝ) by positivity)]
  calc invSqrtOpNorm e hPD = Real.sqrt u := (Real.sqrt_sq (invSqrtOpNorm_nonneg e hPD)).symm
    _ ≤ Real.sqrt u₀ := Real.sqrt_le_sqrt hu_le_u₀
    _ = Real.sqrt (2 * (n : ℝ)) / Real.sqrt (R + t) := Real.sqrt_div (by positivity) (R + t)

/-- Simplified operator-norm upper bound for a positive definite determinant maximizer:
$$\|A_t^{-1/2}\|_{\mathbf{X} \to \ell_2^n} \le \frac{\sqrt{n}}{t^{1/4}}.$$ -/
theorem invSqrtOpNorm_detMaximizer_le_rpow (hn : 0 < n) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {t : ℝ} (ht : 0 < t) {A : Matrix (Fin n) (Fin n) ℝ} (hmem : A ∈ feasibleSet e t)
    (hPD : A.PosDef) (hmax : IsMaxOn Matrix.det (feasibleSet e t) A) :
    invSqrtOpNorm e hPD ≤ Real.sqrt (n : ℝ) / t ^ ((1 : ℝ) / 4) := by
  have h1 := invSqrtOpNorm_detMaximizer_le hn e ht hmem hPD hmax
  have hsqrt_le : 2 * Real.sqrt t ≤ Real.sqrt (4 * t + t ^ 2) + t := by
    have h4 : 2 * Real.sqrt t = Real.sqrt (4 * t) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h4]
    linarith [Real.sqrt_le_sqrt (show 4 * t ≤ 4 * t + t ^ 2 by nlinarith)]
  have hden_le : Real.sqrt 2 * t ^ ((1 : ℝ) / 4) ≤ Real.sqrt (Real.sqrt (4 * t + t ^ 2) + t) := by
    have hrpow : Real.sqrt (Real.sqrt t) = t ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]; norm_num
    calc Real.sqrt 2 * t ^ ((1 : ℝ) / 4) = Real.sqrt 2 * Real.sqrt (Real.sqrt t) := by rw [hrpow]
      _ = Real.sqrt (2 * Real.sqrt t) := (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _).symm
      _ ≤ Real.sqrt (Real.sqrt (4 * t + t ^ 2) + t) := Real.sqrt_le_sqrt hsqrt_le
  have hden_pos : 0 < Real.sqrt 2 * t ^ ((1 : ℝ) / 4) :=
    mul_pos (Real.sqrt_pos.2 (by norm_num)) (Real.rpow_pos_of_pos ht _)
  calc invSqrtOpNorm e hPD
      ≤ Real.sqrt (2 * (n : ℝ)) / Real.sqrt (Real.sqrt (4 * t + t ^ 2) + t) := h1
    _ ≤ Real.sqrt (2 * (n : ℝ)) / (Real.sqrt 2 * t ^ ((1 : ℝ) / 4)) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hden_pos hden_le
    _ = Real.sqrt (n : ℝ) / t ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (n : ℝ),
          mul_div_mul_left _ _ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']

/-- For $n > 0$ and $t > 0$, $\kappa_{\mathbf{X}}(t) \le \sqrt{n} / t^{1/4}$. -/
theorem kappaParam_le_of_pos (hn : 0 < n) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {t : ℝ} (ht : 0 < t) :
    kappaParam e t ≤ Real.sqrt (n : ℝ) / t ^ ((1 : ℝ) / 4) := by
  obtain ⟨A, hmem, hPD, hmax⟩ := exists_det_maximizer_feasibleSet hn e ht
  exact (kappaParam_le e hPD hmem).trans (invSqrtOpNorm_detMaximizer_le_rpow hn e ht hmem hPD hmax)

end OperatorNormBound

end Papers.arxiv_2608_21112
