module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Bai, Clarice Poon, Jingwei Liang,
   "Adaptive Dimension Reduction for Overlapping Group Sparsity", arXiv:2601.20697 (v1),
   https://arxiv.org/abs/2601.20697. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20697.LiftingProperties
public import PaperLib.Optimization.PrimalDual.ChambollePock

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.RCLike.Basic

/-!
# Primal–Dual Splitting Method and Data Matrix Representation

Formalization of the solver data matrix representation and the Primal–Dual splitting method for
overlapping group LASSO (`main.tex`, Section 5.1; see
`Papers/arxiv_2601_20697/ADMM.lean` for ADMM in Section 5.2, AdaDROPS complexity reduction in
Section 5.4, and the joint non-vacuity witness).

## Main declarations

* **Helpers and data matrix**: `mem_subdifferential_iff_eq_of_hasGradientAt`, `inv_smul_posDef'`,
  `scaled_dataFidelity_convex_and_grad`, `solverDataMatrix`, `toEuclideanLin_solverDataMatrix`,
  `toEuclideanLin_solverDataMatrix_transpose`.
* **Section 5.1 (Primal–Dual splitting method)**: `dualGroupBall`,
  `sup_inner_liftOp_dualGroupBall_eq`, `fenchelConjugate_liftedGroupL12Norm_eq_charIndicator`,
  `fenchelConjugate_charIndicator_dualGroupBall_eq`, `pdSaddleLagrangian`, `IsPdSaddlePoint`,
  `isPdSaddlePoint_iff`, `pdPrimalMatrix`, `pdPrimalMatrix_posDef`, `pdPrimalMatrix_isUnit`,
  `projDualGroupBall`, `projDualGroupBall_eq_proximalMap`,
  `projDualGroupBall_eq_nearestPointProj`, `pdPrimalUpdate`, `pdPrimalUpdate_eq_proximalOp`,
  `pdStep`, `pdIter`, `pdPrimalMatrix_inv_woodbury`, `pdIter_eq_chambollePockIter`,
  `pdIter_tendsto`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.20697v1`,
, Section 5.1): ,
, Sherman–Morrison–Woodbury identity (`main.tex:992-994`), and
convergence (`main.tex:990`).

## Formalization notes

None.
-/

open Filter Finset Set Topology
open scoped Matrix InnerProductSpace RealInnerProductSpace NNReal ComplexOrder

namespace Papers.arxiv_2601_20697

public section

noncomputable section

section InternalHelpers

private lemma tendsto_slope_at_zero_of_hasGradientAt' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {F : H → ℝ} {g x : H}
    (hF : HasGradientAt F g x) (v : H) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (F (x + t • v) - F x)) (𝓝[>] 0) (𝓝 ⟪g, v⟫_ℝ) := by
  have hg : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hcomp := (HasFDerivAt.comp_hasDerivAt 0 (by simpa using hF.hasFDerivAt)
    hg).tendsto_slope_zero_right
  simpa [smul_eq_mul, InnerProductSpace.toDual_apply_apply] using hcomp

private lemma convexOn_secant_le' {H : Type*} [AddCommGroup H] [Module ℝ H] {f : H → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x z : H) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f (x + t • (z - x)) - f x ≤ t * (f z - f x) := by
  have h := hf.2 (Set.mem_univ x) (Set.mem_univ z) (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, show (1 - t) • x + t • z = x + t • (z - x) by module] at h
  linarith

/-- Characterization of the convex subdifferential of a differentiable convex function via its
Fréchet gradient. -/
theorem mem_subdifferential_iff_eq_of_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g x v : H}
    (hf : ConvexOn ℝ Set.univ f) (hgrad : HasGradientAt f g x) :
    v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x ↔ v = g := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply]
  constructor
  · intro hv
    have hle : ∀ d : H, ⟪v, d⟫_ℝ ≤ ⟪g, d⟫_ℝ := fun d ↦ by
      have ht := tendsto_slope_at_zero_of_hasGradientAt' hgrad d
      refine ge_of_tendsto ht ?_
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht0
      have hsub := hv (x + t • d)
      rw [add_sub_cancel_left, real_inner_smul_left, real_inner_comm] at hsub
      have hsub' : t * ⟪v, d⟫_ℝ ≤ f (x + t • d) - f x := by linarith
      simpa [mul_assoc, inv_mul_cancel_left₀ ht0.1.ne'] using
        mul_le_mul_of_nonneg_left hsub' (inv_nonneg.mpr ht0.1.le)
    have hself := hle (v - g)
    rw [← sub_nonpos, ← inner_sub_left, real_inner_self_eq_norm_sq] at hself
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hself (sq_nonneg _))))
  · rintro rfl z
    suffices hle : ⟪v, z - x⟫_ℝ ≤ f z - f x by
      rw [real_inner_comm]
      linarith
    refine le_of_tendsto (tendsto_slope_at_zero_of_hasGradientAt' hgrad (z - x)) ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht0
    simpa [mul_assoc, inv_mul_cancel_left₀ ht0.1.ne'] using
      mul_le_mul_of_nonneg_left (convexOn_secant_le' hf x z ht0.1.le ht0.2)
        (inv_nonneg.mpr ht0.1.le)

/-- Matrix inverse scaling `(c • M)⁻¹ = c⁻¹ • M⁻¹` for positive definite `M` and `c ≠ 0`. -/
theorem inv_smul_posDef' {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ} (hc : c ≠ 0)
    {M : Matrix m m ℝ} (hM : M.PosDef) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)]

/-- Convexity and Fréchet gradient of the scaled data fidelity $\frac{1}{2\lambda}\|Ax - y\|^2$.
-/
theorem scaled_dataFidelity_convex_and_grad {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ ι) :
    ConvexOn ℝ Set.univ (fun z ↦ (1 / lam) * dataFidelity A y z) ∧
      HasGradientAt (fun z ↦ (1 / lam) * dataFidelity A y z)
        ((1 / lam) • A.adjoint (A x - y)) x := by
  refine ⟨by simpa only [smul_eq_mul] using
    (convexOn_dataFidelity A y).smul (by positivity : 0 ≤ 1 / lam), ?_⟩
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact (hasGradientAt_dataFidelity A y x).hasFDerivAt.const_smul (1 / lam)

end InternalHelpers

section DataMatrixRepresentation

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix representation of the data operator $A : \mathbb{R}^n \to \mathbb{R}^m$. -/
def solverDataMatrix (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) : Matrix κ ι ℝ :=
  Matrix.toEuclideanLin.symm (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ)

theorem solverDataMatrix_def (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    solverDataMatrix A =
      Matrix.toEuclideanLin.symm (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) := by rfl

@[simp, grind =]
theorem toEuclideanLin_solverDataMatrix (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin (solverDataMatrix A) x = A x := by
  rw [solverDataMatrix_def]
  exact congrArg (fun f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ ↦ f x)
    (Matrix.toEuclideanLin.apply_symm_apply _)

@[simp, grind =]
theorem toEuclideanLin_solverDataMatrix_transpose [Fintype κ] [DecidableEq κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ κ) :
    Matrix.toEuclideanLin (solverDataMatrix A)ᵀ z = A.adjoint z := by
  rw [show (solverDataMatrix A)ᵀ = (solverDataMatrix A)ᴴ from rfl,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [LinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    toEuclideanLin_solverDataMatrix]

end DataMatrixRepresentation

/-! ### Section 5.1: Primal–Dual Splitting Method -/

section PrimalDualMethod

variable {ι γ κ : Type*}

section DualBallAndConjugate

/-- Dual block unit-ball constraint set
$\Omega = \{ \psi \in \mathbb{R}^p \mid \|\psi_{J_t}\|_2 \le 1, \, t \in \gamma \}$. -/
def dualGroupBall (G : γ → Finset ι) : Set (EuclideanSpace ℝ (LiftedIdx G)) :=
  { psi | ∀ t : γ, ‖liftedBlock G psi t‖ ≤ 1 }

theorem dualGroupBall_def (G : γ → Finset ι) :
    dualGroupBall G = { psi : EuclideanSpace ℝ (LiftedIdx G) |
      ∀ t : γ, ‖liftedBlock G psi t‖ ≤ 1 } := by rfl

@[simp, grind =]
theorem mem_dualGroupBall_iff {G : γ → Finset ι} {psi : EuclideanSpace ℝ (LiftedIdx G)} :
    psi ∈ dualGroupBall G ↔ ∀ t : γ, ‖liftedBlock G psi t‖ ≤ 1 := by rfl

theorem zero_mem_dualGroupBall (G : γ → Finset ι) :
    (0 : EuclideanSpace ℝ (LiftedIdx G)) ∈ dualGroupBall G := by
  intro t; simp

theorem nonempty_dualGroupBall (G : γ → Finset ι) : (dualGroupBall G).Nonempty :=
  ⟨0, zero_mem_dualGroupBall G⟩

theorem convex_dualGroupBall (G : γ → Finset ι) : Convex ℝ (dualGroupBall G) := by
  intro psi₁ h₁ psi₂ h₂ a b ha hb hab t
  rw [liftedBlock_add, liftedBlock_smul, liftedBlock_smul]
  have htri : ‖a • liftedBlock G psi₁ t + b • liftedBlock G psi₂ t‖ ≤
      a * ‖liftedBlock G psi₁ t‖ + b * ‖liftedBlock G psi₂ t‖ :=
    (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  nlinarith [h₁ t, h₂ t]

theorem isClosed_dualGroupBall (G : γ → Finset ι) : IsClosed (dualGroupBall G) := by
  have heq : dualGroupBall G =
      ⋂ t : γ, { psi : EuclideanSpace ℝ (LiftedIdx G) | ‖liftedBlock G psi t‖ ≤ 1 } := by
    ext psi; simp
  rw [heq]
  refine isClosed_iInter fun t ↦ isClosed_le ?_ continuous_const
  have hblk : Continuous fun psi : EuclideanSpace ℝ (LiftedIdx G) ↦ liftedBlock G psi t := by
    simp only [liftedBlock_def]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i : G t ↦ (continuous_apply (⟨t, i⟩ : LiftedIdx G)).comp
        (PiLp.continuous_ofLp 2 _))
  exact hblk.norm

variable [Fintype γ]

private lemma inner_eq_sum_liftedBlock (G : γ → Finset ι)
    (z psi : EuclideanSpace ℝ (LiftedIdx G)) :
    ⟪z, psi⟫_ℝ = ∑ t : γ, ⟪liftedBlock G z t, liftedBlock G psi t⟫_ℝ := by
  have h := (liftedEquiv G).inner_map_map z psi
  rw [PiLp.inner_apply] at h
  simpa only [liftedEquiv_apply] using h.symm

/-- Dual pairing bound $\langle z, \psi \rangle \le \|z\|_{1,2}$ for $\psi \in \Omega$. -/
theorem inner_le_liftedGroupL12Norm_of_mem_dualGroupBall (G : γ → Finset ι)
    (z : EuclideanSpace ℝ (LiftedIdx G)) {psi : EuclideanSpace ℝ (LiftedIdx G)}
    (hpsi : psi ∈ dualGroupBall G) :
    ⟪z, psi⟫_ℝ ≤ liftedGroupL12Norm G z := by
  rw [inner_eq_sum_liftedBlock, liftedGroupL12Norm_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  calc ⟪liftedBlock G z t, liftedBlock G psi t⟫_ℝ
      ≤ ‖liftedBlock G z t‖ * ‖liftedBlock G psi t‖ := real_inner_le_norm _ _
    _ ≤ ‖liftedBlock G z t‖ * 1 :=
        mul_le_mul_of_nonneg_left (hpsi t) (norm_nonneg _)
    _ = ‖liftedBlock G z t‖ := mul_one _

private noncomputable def dualAttainVec (G : γ → Finset ι)
    (z : EuclideanSpace ℝ (LiftedIdx G)) : EuclideanSpace ℝ (LiftedIdx G) :=
  (liftedEquiv G).symm (WithLp.toLp 2 fun t : γ ↦
    if liftedBlock G z t = 0 then 0 else (‖liftedBlock G z t‖⁻¹) • liftedBlock G z t)

private lemma dualAttainVec_mem_dualGroupBall (G : γ → Finset ι)
    (z : EuclideanSpace ℝ (LiftedIdx G)) : dualAttainVec G z ∈ dualGroupBall G := by
  intro t
  have hblk : liftedBlock G (dualAttainVec G z) t =
      if liftedBlock G z t = 0 then 0 else (‖liftedBlock G z t‖⁻¹) • liftedBlock G z t := by
    rw [← liftedEquiv_apply, dualAttainVec, (liftedEquiv G).apply_symm_apply]
  rw [hblk]
  split_ifs with h0
  · simp
  · have hpos : 0 < ‖liftedBlock G z t‖ := norm_pos_iff.mpr h0
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

private lemma inner_dualAttainVec_eq (G : γ → Finset ι) (z : EuclideanSpace ℝ (LiftedIdx G)) :
    ⟪z, dualAttainVec G z⟫_ℝ = liftedGroupL12Norm G z := by
  rw [inner_eq_sum_liftedBlock, liftedGroupL12Norm_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hblk : liftedBlock G (dualAttainVec G z) t =
      if liftedBlock G z t = 0 then 0 else (‖liftedBlock G z t‖⁻¹) • liftedBlock G z t := by
    rw [← liftedEquiv_apply, dualAttainVec, (liftedEquiv G).apply_symm_apply]
  rw [hblk]
  split_ifs with h0
  · simp [h0]
  · have hpos : 0 < ‖liftedBlock G z t‖ := norm_pos_iff.mpr h0
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hpos.ne']

/-- Variational dual representation of the overlapping group norm:
$\sup_{\psi \in \Omega} \langle L x, \psi \rangle = R(x)$. -/
theorem sup_inner_liftOp_dualGroupBall_eq [Fintype ι] [DecidableEq ι] (G : γ → Finset ι)
    {w : γ → ℝ} (hw : ∀ t, 0 ≤ w t) (x : EuclideanSpace ℝ ι) :
    sSup ((fun psi : EuclideanSpace ℝ (LiftedIdx G) ↦ ⟪liftOp G w x, psi⟫_ℝ) ''
        dualGroupBall G) =
      overlappingGroupNorm G w x := by
  rw [overlappingGroupNorm_eq_liftedGroupL12Norm G hw x]
  refine IsGreatest.csSup_eq ⟨⟨dualAttainVec G (liftOp G w x),
    dualAttainVec_mem_dualGroupBall G (liftOp G w x),
    inner_dualAttainVec_eq G (liftOp G w x)⟩, ?_⟩
  rintro _ ⟨psi, hpsi, rfl⟩
  exact inner_le_liftedGroupL12Norm_of_mem_dualGroupBall G (liftOp G w x) hpsi

/-- The Fenchel conjugate of `liftedGroupL12Norm G` is `charIndicator (dualGroupBall G)`. -/
theorem fenchelConjugate_liftedGroupL12Norm_eq_charIndicator (G : γ → Finset ι) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
        (fun z ↦ (liftedGroupL12Norm G z : EReal)) =
      VariationalAnalysis.charIndicator (dualGroupBall G) := by
  ext psi
  by_cases hpsi : psi ∈ dualGroupBall G
  · rw [VariationalAnalysis.charIndicator_of_mem hpsi]
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ (LiftedIdx G))) fun z ↦ ?_
      rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_nonpos]
      linarith [inner_le_liftedGroupL12Norm_of_mem_dualGroupBall G z hpsi]
    · have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
        (fun z ↦ (liftedGroupL12Norm G z : EReal)) 0 psi
      simpa using h0
  · classical
    rw [VariationalAnalysis.charIndicator_of_notMem hpsi]
    rw [mem_dualGroupBall_iff] at hpsi; push Not at hpsi
    obtain ⟨t₀, ht₀⟩ := hpsi
    set r : ℝ := ‖liftedBlock G psi t₀‖
    have hr1 : 1 < r := ht₀
    have hrr : 0 < r * (r - 1) := mul_pos (by linarith) (sub_pos.mpr hr1)
    rw [EReal.eq_top_iff_forall_lt]
    intro a
    set c : ℝ := max 1 ((a + 1) / (r * (r - 1)))
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let z : EuclideanSpace ℝ (LiftedIdx G) :=
      WithLp.toLp 2 fun k : LiftedIdx G ↦ if groupOf k = t₀ then c * psi k else 0
    have hz_t₀ : liftedBlock G z t₀ = c • liftedBlock G psi t₀ := by
      ext ⟨i, hi⟩
      simp [z]
    have hz_ne : ∀ t : γ, t ≠ t₀ → liftedBlock G z t = 0 := fun t ht ↦ by
      ext ⟨i, hi⟩
      simp [z, ht]
    have hinner : ⟪z, psi⟫_ℝ = c * r ^ 2 := by
      rw [inner_eq_sum_liftedBlock, Finset.sum_eq_single t₀]
      · rw [hz_t₀, real_inner_smul_left, real_inner_self_eq_norm_sq]
      · intro t _ ht; simp [hz_ne t ht]
      · intro hmem; exact absurd (Finset.mem_univ t₀) hmem
    have hnorm : liftedGroupL12Norm G z = c * r := by
      rw [liftedGroupL12Norm_def, Finset.sum_eq_single t₀]
      · rw [hz_t₀, norm_smul, Real.norm_of_nonneg hc_pos.le]
      · intro t _ ht; simp [hz_ne t ht]
      · intro hmem; exact absurd (Finset.mem_univ t₀) hmem
    have hdiff_gt : a < ⟪z, psi⟫_ℝ - liftedGroupL12Norm G z := by
      have hdiv : (a + 1) / (r * (r - 1)) ≤ c := le_max_right _ _
      have hmul : a + 1 ≤ c * (r * (r - 1)) := (div_le_iff₀ hrr).mp hdiv
      have hid : ⟪z, psi⟫_ℝ - liftedGroupL12Norm G z = c * (r * (r - 1)) := by
        rw [hinner, hnorm]; ring
      linarith
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z' ↦ (liftedGroupL12Norm G z' : EReal)) z psi
    rw [innerₗ_apply_apply, ← EReal.coe_sub] at hle
    exact (EReal.coe_lt_coe_iff.mpr hdiff_gt).trans_le hle

/-- The Fenchel conjugate of `charIndicator (dualGroupBall G)` is `liftedGroupL12Norm G`. -/
theorem fenchelConjugate_charIndicator_dualGroupBall_eq (G : γ → Finset ι)
    (z : EuclideanSpace ℝ (LiftedIdx G)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
        (VariationalAnalysis.charIndicator (dualGroupBall G)) z =
      (liftedGroupL12Norm G z : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ (LiftedIdx G))) fun psi ↦ ?_
    by_cases hpsi : psi ∈ dualGroupBall G
    · rw [VariationalAnalysis.charIndicator_of_mem hpsi, sub_zero, innerₗ_apply_apply,
        EReal.coe_le_coe_iff, real_inner_comm]
      exact inner_le_liftedGroupL12Norm_of_mem_dualGroupBall G z hpsi
    · rw [VariationalAnalysis.charIndicator_of_notMem hpsi, sub_eq_add_neg, EReal.neg_top,
        EReal.add_bot]
      exact bot_le
  · have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (VariationalAnalysis.charIndicator (dualGroupBall G)) (dualAttainVec G z) z
    rw [VariationalAnalysis.charIndicator_of_mem (dualAttainVec_mem_dualGroupBall G z), sub_zero,
      innerₗ_apply_apply, real_inner_comm, inner_dualAttainVec_eq G z] at hle
    exact hle

end DualBallAndConjugate

section SaddlePointEquivalence

variable [Fintype ι] [DecidableEq ι] [Fintype γ] [Fintype κ]

/-- Primal–dual saddle-point Lagrangian
$\mathcal{L}(x, \psi) = \frac{1}{2\lambda}\|Ax - y\|^2 + \langle L x, \psi \rangle -
\iota_{\Omega}(\psi)$ in `EReal`. -/
def pdSaddleLagrangian (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (x : EuclideanSpace ℝ ι) (psi : EuclideanSpace ℝ (LiftedIdx G)) : EReal :=
  (((1 / lam) * dataFidelity A y x + ⟪liftOp G w x, psi⟫_ℝ : ℝ) : EReal) -
    VariationalAnalysis.charIndicator (dualGroupBall G) psi

theorem pdSaddleLagrangian_def (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (x : EuclideanSpace ℝ ι) (psi : EuclideanSpace ℝ (LiftedIdx G)) :
    pdSaddleLagrangian G w A y lam x psi =
      (((1 / lam) * dataFidelity A y x + ⟪liftOp G w x, psi⟫_ℝ : ℝ) : EReal) -
        VariationalAnalysis.charIndicator (dualGroupBall G) psi := by rfl

/-- Saddle-point predicate for `pdSaddleLagrangian`. -/
def IsPdSaddlePoint (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (xStar : EuclideanSpace ℝ ι) (psiStar : EuclideanSpace ℝ (LiftedIdx G)) : Prop :=
  (∀ psi : EuclideanSpace ℝ (LiftedIdx G),
      pdSaddleLagrangian G w A y lam xStar psi ≤
        pdSaddleLagrangian G w A y lam xStar psiStar) ∧
    (∀ x : EuclideanSpace ℝ ι,
      pdSaddleLagrangian G w A y lam xStar psiStar ≤
        pdSaddleLagrangian G w A y lam x psiStar)

theorem isPdSaddlePoint_def (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (xStar : EuclideanSpace ℝ ι) (psiStar : EuclideanSpace ℝ (LiftedIdx G)) :
    IsPdSaddlePoint G w A y lam xStar psiStar ↔
      (∀ psi : EuclideanSpace ℝ (LiftedIdx G),
          pdSaddleLagrangian G w A y lam xStar psi ≤
            pdSaddleLagrangian G w A y lam xStar psiStar) ∧
        (∀ x : EuclideanSpace ℝ ι,
          pdSaddleLagrangian G w A y lam xStar psiStar ≤
            pdSaddleLagrangian G w A y lam x psiStar) := by rfl

/-- **Saddle-point optimality equivalence**: `(xStar, psiStar)` is a
saddle point of $\frac{1}{2\lambda}\|Ax - y\|^2 + \langle L x, \psi \rangle - \iota_\Omega(\psi)$
if and only if `xStar` minimizes `groupLassoObj G w A y lam`,
$\psi^\star \in \partial \|L x^\star\|_{1,2}$, and
$L^\top \psi^\star = -\frac{1}{\lambda} A^\top (A x^\star - y)$. -/
theorem isPdSaddlePoint_iff (G : γ → Finset ι) {w : γ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam : ℝ} (hlam : 0 < lam)
    (xStar : EuclideanSpace ℝ ι) (psiStar : EuclideanSpace ℝ (LiftedIdx G)) :
    IsPdSaddlePoint G w A y lam xStar psiStar ↔
      IsMinOn (groupLassoObj G w A y lam) Set.univ xStar ∧
        psiStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
          (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w xStar) ∧
        (liftOp G w).adjoint psiStar = lassoCert A y lam xStar := by
  obtain ⟨hF_conv, hF_grad⟩ := scaled_dataFidelity_convex_and_grad A y hlam xStar
  constructor
  · rintro ⟨hMax, hMin⟩
    have hpsi_mem : psiStar ∈ dualGroupBall G := by
      by_contra hnot
      have h0 := hMax 0
      rw [pdSaddleLagrangian_def, pdSaddleLagrangian_def,
        VariationalAnalysis.charIndicator_of_mem (zero_mem_dualGroupBall G),
        VariationalAnalysis.charIndicator_of_notMem hnot, sub_zero, sub_eq_add_neg,
        EReal.neg_top, EReal.add_bot, le_bot_iff] at h0
      exact EReal.coe_ne_bot _ h0
    have hinner_eq : ⟪liftOp G w xStar, psiStar⟫_ℝ = liftedGroupL12Norm G (liftOp G w xStar) := by
      refine le_antisymm
        (inner_le_liftedGroupL12Norm_of_mem_dualGroupBall G (liftOp G w xStar) hpsi_mem) ?_
      have hAtt := hMax (dualAttainVec G (liftOp G w xStar))
      rw [pdSaddleLagrangian_def, pdSaddleLagrangian_def,
        VariationalAnalysis.charIndicator_of_mem (dualAttainVec_mem_dualGroupBall G _),
        VariationalAnalysis.charIndicator_of_mem hpsi_mem, sub_zero, sub_zero,
        EReal.coe_le_coe_iff, inner_dualAttainVec_eq] at hAtt
      linarith
    have hpsi_sub : psiStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
        (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w xStar) := by
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro z
      rw [innerₗ_apply_apply, inner_sub_left, ← hinner_eq, add_sub_cancel]
      exact inner_le_liftedGroupL12Norm_of_mem_dualGroupBall G z hpsi_mem
    have hadj_eq : (liftOp G w).adjoint psiStar = lassoCert A y lam xStar := by
      have hneg_sub : -((liftOp G w).adjoint psiStar) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
            (fun x ↦ (((1 / lam) * dataFidelity A y x : ℝ) : EReal)) xStar := by
        rw [TauCeti.mem_subdifferential_coe_iff]
        intro x
        have hx := hMin x
        rw [pdSaddleLagrangian_def, pdSaddleLagrangian_def,
          VariationalAnalysis.charIndicator_of_mem hpsi_mem, sub_zero, sub_zero,
          EReal.coe_le_coe_iff] at hx
        rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
          map_sub, inner_sub_left]
        linarith
      have hgrad_eq :=
        (mem_subdifferential_iff_eq_of_hasGradientAt hF_conv hF_grad).mp hneg_sub
      rw [lassoCert_def, neg_smul, ← hgrad_eq, neg_neg]
    have hmin_obj : IsMinOn (groupLassoObj G w A y lam) Set.univ xStar :=
      (isMinOn_groupLassoObj_iff_exists_lifted_subgrad G hw A y hlam xStar).mpr
        ⟨psiStar, hpsi_sub, hadj_eq⟩
    exact ⟨hmin_obj, hpsi_sub, hadj_eq⟩
  · rintro ⟨_, hpsi_sub, hadj_eq⟩
    have hpsi_mem : psiStar ∈ dualGroupBall G :=
      ((mem_subdifferential_liftedGroupL12Norm_iff G (liftOp G w xStar) psiStar).mp hpsi_sub).1
    have hinner_eq : ⟪liftOp G w xStar, psiStar⟫_ℝ = liftedGroupL12Norm G (liftOp G w xStar) := by
      refine le_antisymm
        (inner_le_liftedGroupL12Norm_of_mem_dualGroupBall G (liftOp G w xStar) hpsi_mem) ?_
      have h0 := (TauCeti.mem_subdifferential_coe_iff
        (innerₗ (EuclideanSpace ℝ (LiftedIdx G))) (liftedGroupL12Norm G)).mp hpsi_sub 0
      simp only [liftedGroupL12Norm_zero, innerₗ_apply_apply, zero_sub, inner_neg_left] at h0
      linarith
    refine ⟨fun psi ↦ ?_, fun x ↦ ?_⟩
    · by_cases hpsi : psi ∈ dualGroupBall G
      · rw [pdSaddleLagrangian_def, pdSaddleLagrangian_def,
          VariationalAnalysis.charIndicator_of_mem hpsi,
          VariationalAnalysis.charIndicator_of_mem hpsi_mem, sub_zero, sub_zero,
          EReal.coe_le_coe_iff, hinner_eq]
        linarith [inner_le_liftedGroupL12Norm_of_mem_dualGroupBall G (liftOp G w xStar) hpsi]
      · rw [pdSaddleLagrangian_def, VariationalAnalysis.charIndicator_of_notMem hpsi,
          sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
        exact bot_le
    · rw [pdSaddleLagrangian_def, pdSaddleLagrangian_def,
        VariationalAnalysis.charIndicator_of_mem hpsi_mem, sub_zero, sub_zero,
        EReal.coe_le_coe_iff]
      have hgrad_sub : -((liftOp G w).adjoint psiStar) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
            (fun z ↦ (((1 / lam) * dataFidelity A y z : ℝ) : EReal)) xStar := by
        rw [mem_subdifferential_iff_eq_of_hasGradientAt hF_conv hF_grad, hadj_eq, lassoCert_def,
          neg_smul, neg_neg]
      have hx := (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ ι))
        (fun z ↦ (1 / lam) * dataFidelity A y z)).mp hgrad_sub x
      rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
        map_sub, inner_sub_left] at hx
      linarith

end SaddlePointEquivalence

section PrimalDualAlgorithm

/-- Euclidean projection $P_{\Omega}(\psi)$ onto the dual block unit ball $\Omega$, given
blockwise by $\psi_{J_t} \mapsto \min(1, \|\psi_{J_t}\|^{-1}) \psi_{J_t}$. -/
def projDualGroupBall (G : γ → Finset ι) (psi : EuclideanSpace ℝ (LiftedIdx G)) :
    EuclideanSpace ℝ (LiftedIdx G) :=
  WithLp.toLp 2 fun k : LiftedIdx G ↦
    min 1 (‖liftedBlock G psi (groupOf k)‖⁻¹) * psi k

theorem projDualGroupBall_def (G : γ → Finset ι) (psi : EuclideanSpace ℝ (LiftedIdx G)) :
    projDualGroupBall G psi = WithLp.toLp 2 fun k : LiftedIdx G ↦
      min 1 (‖liftedBlock G psi (groupOf k)‖⁻¹) * psi k := by rfl

@[simp, grind =]
theorem liftedBlock_projDualGroupBall (G : γ → Finset ι)
    (psi : EuclideanSpace ℝ (LiftedIdx G)) (t : γ) :
    liftedBlock G (projDualGroupBall G psi) t =
      min 1 (‖liftedBlock G psi t‖⁻¹) • liftedBlock G psi t := by
  ext i
  rw [liftedBlock_apply, projDualGroupBall_def, PiLp.smul_apply, smul_eq_mul, liftedBlock_apply]
  change min 1 (‖liftedBlock G psi (groupOf (G := G) ⟨t, i⟩)‖⁻¹) * psi ⟨t, i⟩ =
    min 1 (‖liftedBlock G psi t‖⁻¹) * psi ⟨t, i⟩
  rw [groupOf_mk]

theorem projDualGroupBall_mem (G : γ → Finset ι) (psi : EuclideanSpace ℝ (LiftedIdx G)) :
    projDualGroupBall G psi ∈ dualGroupBall G := by
  intro t
  rw [liftedBlock_projDualGroupBall, norm_smul]
  have hnn : 0 ≤ min 1 (‖liftedBlock G psi t‖⁻¹) :=
    le_min zero_le_one (inv_nonneg.mpr (norm_nonneg _))
  rw [Real.norm_of_nonneg hnn]
  by_cases h0 : liftedBlock G psi t = 0
  · simp [h0]
  · have hpos : 0 < ‖liftedBlock G psi t‖ := norm_pos_iff.mpr h0
    calc min 1 (‖liftedBlock G psi t‖⁻¹) * ‖liftedBlock G psi t‖
        ≤ ‖liftedBlock G psi t‖⁻¹ * ‖liftedBlock G psi t‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
      _ = 1 := inv_mul_cancel₀ hpos.ne'

section ProjectionEquiv

variable [Fintype γ]

private lemma inner_sub_projDualGroupBall_nonpos (G : γ → Finset ι)
    (psi : EuclideanSpace ℝ (LiftedIdx G))
    {phi : EuclideanSpace ℝ (LiftedIdx G)} (hphi : phi ∈ dualGroupBall G) :
    ⟪psi - projDualGroupBall G psi, phi - projDualGroupBall G psi⟫_ℝ ≤ 0 := by
  rw [inner_eq_sum_liftedBlock]
  refine Finset.sum_nonpos fun t _ ↦ ?_
  rw [liftedBlock_sub, liftedBlock_sub, liftedBlock_projDualGroupBall]
  set u : EuclideanSpace ℝ (G t) := liftedBlock G psi t
  set v : EuclideanSpace ℝ (G t) := liftedBlock G phi t
  by_cases hu : ‖u‖ ≤ 1
  · by_cases hu0 : u = 0
    · simp [hu0]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hmin : min 1 (‖u‖⁻¹) = 1 := min_eq_left ((one_le_inv₀ hu_pos).mpr hu)
      simp [hmin]
  · push Not at hu
    have hu_pos : 0 < ‖u‖ := zero_lt_one.trans hu
    have hinv_lt : ‖u‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu
    have hmin : min 1 (‖u‖⁻¹) = ‖u‖⁻¹ := min_eq_right hinv_lt.le
    rw [hmin, show u - ‖u‖⁻¹ • u = (1 - ‖u‖⁻¹) • u by rw [sub_smul, one_smul],
      real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      sq, inv_mul_cancel_left₀ hu_pos.ne']
    have huv : ⟪u, v⟫_ℝ - ‖u‖ ≤ 0 := by
      have hcs : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
      have hmul : ‖u‖ * ‖v‖ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left (hphi t) hu_pos.le
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hinv_lt.le) huv

/-- Equivalence between `projDualGroupBall G psi` and
`Metric.nearestPointProj (dualGroupBall G) psi`. -/
theorem projDualGroupBall_eq_nearestPointProj (G : γ → Finset ι)
    (psi : EuclideanSpace ℝ (LiftedIdx G)) :
    projDualGroupBall G psi = Metric.nearestPointProj (dualGroupBall G) psi := by
  have hunp : psi ∈ Metric.unpSet (dualGroupBall G) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_dualGroupBall G)
      (isClosed_dualGroupBall G) (convex_dualGroupBall G)]
    exact Set.mem_univ psi
  refine Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_
  rw [Metric.mem_metricProjSet_iff_inner_le_zero (convex_dualGroupBall G)]
  exact ⟨projDualGroupBall_mem G psi, fun phi hphi ↦ inner_sub_projDualGroupBall_nonpos G psi hphi⟩

/-- Equivalence between `projDualGroupBall G psi` and
`VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator (dualGroupBall G)) tau psi`. -/
theorem projDualGroupBall_eq_proximalOp (G : γ → Finset ι) {tau : ℝ≥0} (htau : 0 < tau)
    (psi : EuclideanSpace ℝ (LiftedIdx G)) :
    projDualGroupBall G psi =
      VariationalAnalysis.proximalOp
        (VariationalAnalysis.charIndicator (dualGroupBall G)) tau psi := by
  obtain ⟨z₀, hz₀⟩ := nonempty_dualGroupBall G
  have hφ : VariationalAnalysis.IsProperPotential
      (VariationalAnalysis.charIndicator (dualGroupBall G)) :=
    ⟨VariationalAnalysis.charIndicator_ne_bot _, z₀, by
      simp [VariationalAnalysis.charIndicator_of_mem hz₀]⟩
  have hconv : Convex ℝ { q : EuclideanSpace ℝ (LiftedIdx G) × ℝ |
      VariationalAnalysis.charIndicator (dualGroupBall G) q.1 ≤ q.2 } :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_dualGroupBall G)
  have hlsc : LowerSemicontinuous (VariationalAnalysis.charIndicator (dualGroupBall G)) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr (isClosed_dualGroupBall G)
  refine (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hφ hconv hlsc htau).mpr ?_
  rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  refine ⟨projDualGroupBall_mem G psi, fun phi hphi ↦ ?_⟩
  rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (NNReal.coe_nonneg tau))
    (inner_sub_projDualGroupBall_nonpos G psi hphi)

/-- Equivalence between `projDualGroupBall G psi` and
`TauCeti.proximalMap (VariationalAnalysis.charIndicator (dualGroupBall G)) tau psi`. -/
theorem projDualGroupBall_eq_proximalMap (G : γ → Finset ι) {tau : ℝ≥0} (htau : 0 < tau)
    (psi : EuclideanSpace ℝ (LiftedIdx G)) :
    projDualGroupBall G psi =
      TauCeti.proximalMap (VariationalAnalysis.charIndicator (dualGroupBall G)) tau psi := by
  rw [projDualGroupBall_eq_proximalOp G htau psi, VariationalAnalysis.proximalOp_def,
    TauCeti.proximalMap_def]

end ProjectionEquiv

section PrimalDualLinearSystem

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Primal linear-system matrix $\lambda I_n + \sigma A^\top A \in \mathbb{R}^{n \times n}$
for `algo:primal-dual`. -/
def pdPrimalMatrix
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (lam sigma : ℝ) : Matrix ι ι ℝ :=
  lam • (1 : Matrix ι ι ℝ) + sigma • ((solverDataMatrix A)ᵀ * solverDataMatrix A)

theorem pdPrimalMatrix_def
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (lam sigma : ℝ) :
    pdPrimalMatrix A lam sigma =
      lam • (1 : Matrix ι ι ℝ) + sigma • ((solverDataMatrix A)ᵀ * solverDataMatrix A) := by rfl

theorem pdPrimalMatrix_posDef
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    {lam sigma : ℝ} (hlam : 0 < lam) (hsigma : 0 ≤ sigma) :
    (pdPrimalMatrix A lam sigma).PosDef := by
  rw [pdPrimalMatrix_def]
  exact ((Matrix.PosDef.one (n := ι) (R := ℝ)).smul hlam).add_posSemidef
    ((Matrix.posSemidef_conjTranspose_mul_self (solverDataMatrix A)).smul hsigma)

theorem pdPrimalMatrix_isUnit
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    {lam sigma : ℝ} (hlam : 0 < lam) (hsigma : 0 ≤ sigma) :
    IsUnit (pdPrimalMatrix A lam sigma) :=
  (pdPrimalMatrix_posDef A hlam hsigma).isUnit

/-- **Sherman–Morrison–Woodbury matrix inversion identity** (`main.tex:992-994`):
$(\lambda I_n + \sigma A^\top A)^{-1} = \frac{1}{\lambda} I_n - \frac{1}{\lambda} A^\top
\big(\frac{\lambda}{\sigma} I_m + A A^\top\big)^{-1} A$. -/
theorem pdPrimalMatrix_inv_woodbury [DecidableEq κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    {lam sigma : ℝ} (hlam : 0 < lam) (hsigma : 0 < sigma) :
    (pdPrimalMatrix A lam sigma)⁻¹ =
      (1 / lam) • (1 : Matrix ι ι ℝ) -
        (1 / lam) • ((solverDataMatrix A)ᵀ *
          ((lam / sigma) • (1 : Matrix κ κ ℝ) +
            solverDataMatrix A * (solverDataMatrix A)ᵀ)⁻¹ *
          solverDataMatrix A) := by
  set M := solverDataMatrix A
  set P : Matrix ι ι ℝ := lam • (1 : Matrix ι ι ℝ)
  have hP : P.PosDef := (Matrix.PosDef.one (n := ι) (R := ℝ)).smul hlam
  have hPinv : P⁻¹ = lam⁻¹ • (1 : Matrix ι ι ℝ) := by
    rw [show P = lam • (1 : Matrix ι ι ℝ) from rfl, inv_smul_posDef' hlam.ne' Matrix.PosDef.one,
      Matrix.inv_eq_right_inv (Matrix.mul_one (1 : Matrix ι ι ℝ))]
  have hW := hP.woodbury_inv_add_div_smul_conjTranspose_mul_self zero_lt_one hsigma.le M
  simp only [RCLike.ofReal_real_eq_id, id_eq, div_one, one_smul,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hW
  rw [← pdPrimalMatrix_def, hPinv] at hW
  set C : Matrix κ κ ℝ := (lam / sigma) • (1 : Matrix κ κ ℝ) + M * Mᵀ
  have hC : C.PosDef :=
    ((Matrix.PosDef.one (n := κ) (R := ℝ)).smul (div_pos hlam hsigma)).add_posSemidef
      (Matrix.posSemidef_self_mul_conjTranspose M)
  have hcap_eq : (1 : Matrix κ κ ℝ) + sigma • (M * (lam⁻¹ • (1 : Matrix ι ι ℝ)) * Mᵀ) =
      (sigma / lam) • C := by
    simp only [C, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_add, smul_smul]
    rw [show sigma / lam * (lam / sigma) = 1 by field_simp [hlam.ne', hsigma.ne'], one_smul,
      div_eq_mul_inv, mul_comm sigma lam⁻¹]
  have hcap_inv : ((1 : Matrix κ κ ℝ) + sigma • (M * (lam⁻¹ • (1 : Matrix ι ι ℝ)) * Mᵀ))⁻¹ =
      (lam / sigma) • C⁻¹ := by
    rw [hcap_eq, inv_smul_posDef' (div_pos hsigma hlam).ne' hC, inv_div]
  rw [hW, hcap_inv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, smul_smul, one_div]
  congr 2
  field_simp [hlam.ne', hsigma.ne']

end PrimalDualLinearSystem

section PrimalDualIterates

variable [Fintype ι] [DecidableEq ι] [Fintype γ] [Fintype κ]

/-- Primal update (`algo:primal-dual` Line 2):
$x^{(k+1)} = (\lambda I_n + \sigma A^\top A)^{-1}(\lambda x^{(k)} - \lambda \sigma L^\top \psi^{(k)}
+ \sigma A^\top y)$. -/
def pdPrimalUpdate (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam sigma : ℝ) (x : EuclideanSpace ℝ ι) (psi : EuclideanSpace ℝ (LiftedIdx G)) :
    EuclideanSpace ℝ ι :=
  Matrix.toEuclideanLin (pdPrimalMatrix A lam sigma)⁻¹
    (lam • x - (lam * sigma) • (liftOp G w).adjoint psi + sigma • A.adjoint y)

theorem pdPrimalUpdate_def (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam sigma : ℝ) (x : EuclideanSpace ℝ ι) (psi : EuclideanSpace ℝ (LiftedIdx G)) :
    pdPrimalUpdate G w A y lam sigma x psi =
      Matrix.toEuclideanLin (pdPrimalMatrix A lam sigma)⁻¹
        (lam • x - (lam * sigma) • (liftOp G w).adjoint psi + sigma • A.adjoint y) := by rfl

private lemma toEuclideanLin_pdPrimalMatrix_apply
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (lam sigma : ℝ)
    (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin (pdPrimalMatrix A lam sigma) x =
      lam • x + sigma • A.adjoint (A x) := by
  classical
  rw [pdPrimalMatrix_def, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.toLpLin_mul 2 2 2,
    LinearMap.comp_apply, toEuclideanLin_solverDataMatrix,
    toEuclideanLin_solverDataMatrix_transpose]

omit [Fintype ι] [DecidableEq ι] in
private lemma lowerSemicontinuous_scaled_dataFidelity
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ) :
    LowerSemicontinuous
      (fun z : EuclideanSpace ℝ ι ↦ (((1 / lam) * dataFidelity A y z : ℝ) : EReal)) := by
  have hF_cont : Continuous fun z : EuclideanSpace ℝ ι ↦ (1 / lam) * dataFidelity A y z := by
    simp only [dataFidelity_def]
    fun_prop
  exact (continuous_coe_real_ereal.comp hF_cont).lowerSemicontinuous

/-- Identification of `pdPrimalUpdate` with the exact proximal operator of
$F(x) = \frac{1}{2\lambda}\|A x - y\|^2$ with step size $\sigma$. -/
theorem pdPrimalUpdate_eq_proximalOp (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam sigma : ℝ} (hlam : 0 < lam) (hsigma : 0 < sigma)
    (x : EuclideanSpace ℝ ι) (psi : EuclideanSpace ℝ (LiftedIdx G)) :
    pdPrimalUpdate G w A y lam sigma x psi =
      VariationalAnalysis.proximalOp
        (fun z ↦ (((1 / lam) * dataFidelity A y z : ℝ) : EReal))
        (Real.toNNReal sigma) (x - sigma • (liftOp G w).adjoint psi) := by
  set F : EuclideanSpace ℝ ι → EReal := fun z ↦ (((1 / lam) * dataFidelity A y z : ℝ) : EReal)
  set p : EuclideanSpace ℝ ι := pdPrimalUpdate G w A y lam sigma x psi
  have hF_prop : VariationalAnalysis.IsProperPotential F :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hF_lsc : LowerSemicontinuous F := lowerSemicontinuous_scaled_dataFidelity A y lam
  have hF_conv_on : ConvexOn ℝ Set.univ (fun z ↦ (1 / lam) * dataFidelity A y z) :=
    (scaled_dataFidelity_convex_and_grad A y hlam p).1
  have hF_conv : Convex ℝ { q : EuclideanSpace ℝ ι × ℝ | F q.1 ≤ q.2 } := by
    convert hF_conv_on.convex_epigraph using 1
    ext ⟨z, r⟩; simp only [F, Set.mem_ofPred_eq, Set.mem_univ, true_and, EReal.coe_le_coe_iff]
  have hσ_pos : (0 : ℝ≥0) < Real.toNNReal sigma := Real.toNNReal_pos.mpr hsigma
  refine (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    hF_prop hF_conv hF_lsc hσ_pos).mpr ?_
  rw [mem_subdifferential_iff_eq_of_hasGradientAt hF_conv_on
    (scaled_dataFidelity_convex_and_grad A y hlam p).2]
  have hMdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (pdPrimalMatrix_posDef A hlam hsigma.le).isUnit
  have hsys : lam • p + sigma • A.adjoint (A p) =
      lam • x - (lam * sigma) • (liftOp G w).adjoint psi + sigma • A.adjoint y := by
    rw [← toEuclideanLin_pdPrimalMatrix_apply A lam sigma p]
    change (Matrix.toEuclideanLin (pdPrimalMatrix A lam sigma) ∘ₗ
      Matrix.toEuclideanLin (pdPrimalMatrix A lam sigma)⁻¹) _ = _
    rw [← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hMdet, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hσ_coe : (Real.toNNReal sigma : ℝ) = sigma := Real.coe_toNNReal sigma hsigma.le
  rw [hσ_coe]
  apply smul_right_injective (EuclideanSpace ℝ ι) (mul_ne_zero hlam.ne' hsigma.ne')
  dsimp only
  have hc1 : lam * sigma * sigma⁻¹ = lam := by field_simp [hsigma.ne']
  have hc2 : lam * sigma * (1 / lam) = sigma := by field_simp [hlam.ne']
  rw [smul_smul, hc1, smul_smul, hc2, map_sub]
  have hbal : lam • (x - sigma • (liftOp G w).adjoint psi - p) =
      sigma • (A.adjoint (A p) - A.adjoint y) := by
    rw [← sub_eq_zero]
    calc lam • (x - sigma • (liftOp G w).adjoint psi - p) -
          sigma • (A.adjoint (A p) - A.adjoint y)
        = (lam • x - (lam * sigma) • (liftOp G w).adjoint psi + sigma • A.adjoint y) -
            (lam • p + sigma • A.adjoint (A p)) := by
          simp only [smul_sub, smul_smul]; abel
      _ = 0 := sub_eq_zero.mpr hsys.symm
  exact hbal

theorem pdPrimalUpdate_eq_proximalMap (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam sigma : ℝ} (hlam : 0 < lam) (hsigma : 0 < sigma)
    (x : EuclideanSpace ℝ ι) (psi : EuclideanSpace ℝ (LiftedIdx G)) :
    pdPrimalUpdate G w A y lam sigma x psi =
      TauCeti.proximalMap
        (fun z ↦ (((1 / lam) * dataFidelity A y z : ℝ) : EReal))
        (Real.toNNReal sigma) (x - sigma • (liftOp G w).adjoint psi) := by
  rw [pdPrimalUpdate_eq_proximalOp G w A y hlam hsigma x psi,
    VariationalAnalysis.proximalOp_def, TauCeti.proximalMap_def]

/-- Single step of `algo:primal-dual` (`main.tex:980-984`) returning
$(x^{(k+1)}, \bar{x}^{(k+1)}, \psi^{(k+1)})$. -/
def pdStep (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam sigma tau : ℝ) (x : EuclideanSpace ℝ ι) (psi : EuclideanSpace ℝ (LiftedIdx G)) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ (LiftedIdx G) :=
  let xNew := pdPrimalUpdate G w A y lam sigma x psi
  let xBar := (2 : ℝ) • xNew - x
  let psiNew := projDualGroupBall G (psi + tau • liftOp G w xBar)
  (xNew, xBar, psiNew)

theorem pdStep_def (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam sigma tau : ℝ) (x : EuclideanSpace ℝ ι) (psi : EuclideanSpace ℝ (LiftedIdx G)) :
    pdStep G w A y lam sigma tau x psi =
      let xNew := pdPrimalUpdate G w A y lam sigma x psi
      let xBar := (2 : ℝ) • xNew - x
      let psiNew := projDualGroupBall G (psi + tau • liftOp G w xBar)
      (xNew, xBar, psiNew) := by rfl

/-- Sequence of iterates $(x^{(k)}, \bar{x}^{(k)}, \psi^{(k)})$ generated by `algo:primal-dual`. -/
def pdIter (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam sigma tau : ℝ) (x₀ : EuclideanSpace ℝ ι) (psi₀ : EuclideanSpace ℝ (LiftedIdx G)) :
    ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ (LiftedIdx G)
  | 0 => (x₀, x₀, psi₀)
  | k + 1 =>
    let s := pdIter G w A y lam sigma tau x₀ psi₀ k
    pdStep G w A y lam sigma tau s.1 s.2.2

@[simp, grind =]
theorem pdIter_zero (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam sigma tau : ℝ) (x₀ : EuclideanSpace ℝ ι) (psi₀ : EuclideanSpace ℝ (LiftedIdx G)) :
    pdIter G w A y lam sigma tau x₀ psi₀ 0 = (x₀, x₀, psi₀) := by rfl

@[simp, grind =]
theorem pdIter_succ (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    (lam sigma tau : ℝ) (x₀ : EuclideanSpace ℝ ι) (psi₀ : EuclideanSpace ℝ (LiftedIdx G))
    (k : ℕ) :
    pdIter G w A y lam sigma tau x₀ psi₀ (k + 1) =
      let s := pdIter G w A y lam sigma tau x₀ psi₀ k
      pdStep G w A y lam sigma tau s.1 s.2.2 := by rfl

/-- Exact identification of `(x^{(k)}, \psi^{(k)})` in `pdIter` with
`Optimization.chambollePockIter`. -/
theorem pdIter_eq_chambollePockIter (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam sigma tau : ℝ} (hlam : 0 < lam) (hsigma : 0 < sigma) (htau : 0 < tau)
    (x₀ : EuclideanSpace ℝ ι) (psi₀ : EuclideanSpace ℝ (LiftedIdx G)) (k : ℕ) :
    WithLp.toLp 2 ((pdIter G w A y lam sigma tau x₀ psi₀ k).1,
        (pdIter G w A y lam sigma tau x₀ psi₀ k).2.2) =
      Optimization.chambollePockIter
        (fun z ↦ (((1 / lam) * dataFidelity A y z : ℝ) : EReal))
        (VariationalAnalysis.charIndicator (dualGroupBall G))
        (liftOp G w) sigma tau (WithLp.toLp 2 (x₀, psi₀)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pdIter_succ, Optimization.chambollePockIter_succ, ← ih]
    set s := pdIter G w A y lam sigma tau x₀ psi₀ k
    apply WithLp.ofLp_injective
    apply Prod.ext
    · rw [WithLp.ofLp_toLp, pdStep_def, Optimization.chambollePockStep_apply, WithLp.ofLp_toLp,
        Optimization.chambollePockPrimalStep_apply]
      exact pdPrimalUpdate_eq_proximalOp G w A y hlam hsigma s.1 s.2.2
    · rw [WithLp.ofLp_toLp, pdStep_def, Optimization.chambollePockStep_apply, WithLp.ofLp_toLp,
        Optimization.chambollePockPrimalStep_apply, Optimization.chambollePockDualStep_apply,
        ← pdPrimalUpdate_eq_proximalOp G w A y hlam hsigma s.1 s.2.2]
      exact projDualGroupBall_eq_proximalOp G (Real.toNNReal_pos.mpr htau) _

/-- **Global convergence of Primal–Dual `algo:primal-dual`** (`main.tex:990`): when `w ≥ 0`,
`λ, σ, τ > 0`, $\sigma \tau \|L\|^2 < 1$, and a KKT pair exists, `pdIter` converges to a saddle
point $(x^\star, x^\star, \psi^\star)$ where $x^\star$ minimizes `groupLassoObj G w A y lam`. -/
theorem pdIter_tendsto (G : γ → Finset ι) {w : γ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam sigma tau : ℝ} (hlam : 0 < lam) (hsigma : 0 < sigma) (htau : 0 < tau)
    (hstep : sigma * tau * ‖liftOp G w‖ ^ 2 < 1)
    (hKKT : ∃ (xStar : EuclideanSpace ℝ ι) (psiStar : EuclideanSpace ℝ (LiftedIdx G)),
      psiStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
        (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w xStar) ∧
      (liftOp G w).adjoint psiStar = lassoCert A y lam xStar)
    (x₀ : EuclideanSpace ℝ ι) (psi₀ : EuclideanSpace ℝ (LiftedIdx G)) :
    ∃ (xStar : EuclideanSpace ℝ ι) (psiStar : EuclideanSpace ℝ (LiftedIdx G)),
      Tendsto (pdIter G w A y lam sigma tau x₀ psi₀) atTop (𝓝 (xStar, xStar, psiStar)) ∧
      IsPdSaddlePoint G w A y lam xStar psiStar ∧
      IsMinOn (groupLassoObj G w A y lam) Set.univ xStar ∧
      psiStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
        (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w xStar) ∧
      (liftOp G w).adjoint psiStar = lassoCert A y lam xStar := by
  set F : EuclideanSpace ℝ ι → EReal := fun z ↦ (((1 / lam) * dataFidelity A y z : ℝ) : EReal)
  set G_lift : EuclideanSpace ℝ (LiftedIdx G) → EReal :=
    fun z ↦ (liftedGroupL12Norm G z : EReal)
  have hF_prop : VariationalAnalysis.IsProperPotential F :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hF_conv : Convex ℝ { q : EuclideanSpace ℝ ι × ℝ | F q.1 ≤ q.2 } := by
    convert (scaled_dataFidelity_convex_and_grad A y hlam 0).1.convex_epigraph using 1
    ext ⟨z, r⟩; simp only [F, Set.mem_ofPred_eq, Set.mem_univ, true_and, EReal.coe_le_coe_iff]
  have hF_lsc : LowerSemicontinuous F := lowerSemicontinuous_scaled_dataFidelity A y lam
  have hG_prop : VariationalAnalysis.IsProperPotential G_lift :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hG_conv : Convex ℝ { q : EuclideanSpace ℝ (LiftedIdx G) × ℝ | G_lift q.1 ≤ q.2 } :=
    convex_epigraph_liftedGroupL12Norm G
  have hG_lsc : LowerSemicontinuous G_lift := lowerSemicontinuous_liftedGroupL12Norm G
  have hGStar_eq : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (LiftedIdx G))) G_lift =
      VariationalAnalysis.charIndicator (dualGroupBall G) :=
    fenchelConjugate_liftedGroupL12Norm_eq_charIndicator G
  obtain ⟨xK, psiK, hpsiK, hadjK⟩ := hKKT
  have hminK : IsMinOn (groupLassoObj G w A y lam) Set.univ xK :=
    (isMinOn_groupLassoObj_iff_exists_lifted_subgrad G hw A y hlam xK).mpr ⟨psiK, hpsiK, hadjK⟩
  have hsadK := (isPdSaddlePoint_iff G hw A y hlam xK psiK).mpr ⟨hminK, hpsiK, hadjK⟩
  have hzero : WithLp.toLp 2 (xK, psiK) ∈ MonotoneOperator.zeroSet
      (Optimization.chambollePockKKTOp F
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (LiftedIdx G))) G_lift)
        (liftOp G w)) := by
    refine Optimization.mem_zeroSet_chambollePockKKTOp_of_isSaddlePoint
      (EReal.coe_ne_top _) (EReal.coe_ne_bot _) ?_ ?_ (fun psi ↦ ?_) (fun x ↦ ?_)
    · rw [hGStar_eq, VariationalAnalysis.charIndicator_of_mem (hsadK.1 0 |> fun h ↦ by
        by_contra hnot
        rw [pdSaddleLagrangian_def, pdSaddleLagrangian_def,
          VariationalAnalysis.charIndicator_of_mem (zero_mem_dualGroupBall G),
          VariationalAnalysis.charIndicator_of_notMem hnot, sub_zero, sub_eq_add_neg,
          EReal.neg_top, EReal.add_bot, le_bot_iff] at h
        exact EReal.coe_ne_bot _ h)]
      exact EReal.coe_ne_top _
    · rw [hGStar_eq]
      exact VariationalAnalysis.charIndicator_ne_bot _ _
    · rw [hGStar_eq]
      have h1 := hsadK.1 psi
      simp only [pdSaddleLagrangian_def] at h1
      simpa only [F, ← EReal.coe_add, add_sub_assoc] using h1
    · rw [hGStar_eq]
      have h2 := hsadK.2 x
      simp only [pdSaddleLagrangian_def] at h2
      simpa only [F, ← EReal.coe_add, add_sub_assoc] using h2
  obtain ⟨zStar, hzStar, hlim, _, _, _, _, hDualS, hPrimalS, _⟩ :=
    Optimization.tendsto_chambollePockIter_saddle_and_min hF_prop hF_conv hF_lsc
      hG_prop hG_conv hG_lsc hsigma htau hstep ⟨WithLp.toLp 2 (xK, psiK), hzero⟩
      (WithLp.toLp 2 (x₀, psi₀))
  rw [hGStar_eq] at hlim
  set xStar := zStar.ofLp.1; set psiStar := zStar.ofLp.2
  have hlim_pd : Tendsto (fun k ↦ WithLp.toLp 2 ((pdIter G w A y lam sigma tau x₀ psi₀ k).1,
      (pdIter G w A y lam sigma tau x₀ psi₀ k).2.2)) atTop (𝓝 zStar) :=
    hlim.congr fun k ↦ (pdIter_eq_chambollePockIter G w A y hlam hsigma htau x₀ psi₀ k).symm
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ ι) (EuclideanSpace ℝ (LiftedIdx G))
  have hpair : Tendsto (fun k ↦ ((pdIter G w A y lam sigma tau x₀ psi₀ k).1,
      (pdIter G w A y lam sigma tau x₀ psi₀ k).2.2)) atTop (𝓝 (xStar, psiStar)) :=
    (e.continuous.tendsto zStar).comp hlim_pd
  have hx_lim : Tendsto (fun k ↦ (pdIter G w A y lam sigma tau x₀ psi₀ k).1) atTop (𝓝 xStar) :=
    (continuous_fst.tendsto (xStar, psiStar)).comp hpair
  have hpsi_lim : Tendsto (fun k ↦ (pdIter G w A y lam sigma tau x₀ psi₀ k).2.2) atTop
      (𝓝 psiStar) := by
    have h := (continuous_snd.tendsto (xStar, psiStar)).comp hpair
    exact h
  have hxbar_shift : Tendsto
      (fun k ↦ (pdIter G w A y lam sigma tau x₀ psi₀ (k + 1)).2.1) atTop (𝓝 xStar) := by
    have h2 : Tendsto (fun k ↦ (2 : ℝ) • (pdIter G w A y lam sigma tau x₀ psi₀ (k + 1)).1 -
        (pdIter G w A y lam sigma tau x₀ psi₀ k).1) atTop (𝓝 ((2 : ℝ) • xStar - xStar)) :=
      (tendsto_const_nhds.smul ((tendsto_add_atTop_iff_nat 1).mpr hx_lim)).sub hx_lim
    rw [two_smul, add_sub_cancel_right] at h2
    exact h2.congr fun k ↦ rfl
  have hxbar_lim : Tendsto (fun k ↦ (pdIter G w A y lam sigma tau x₀ psi₀ k).2.1) atTop
      (𝓝 xStar) :=
    (tendsto_add_atTop_iff_nat 1).mp hxbar_shift
  have hsadStar : IsPdSaddlePoint G w A y lam xStar psiStar := by
    refine ⟨fun psi ↦ ?_, fun x ↦ ?_⟩
    · have h1 := hDualS psi
      rw [hGStar_eq] at h1
      simpa only [pdSaddleLagrangian_def, F, ← EReal.coe_add, add_sub_assoc] using h1
    · have h2 := hPrimalS x
      rw [hGStar_eq] at h2
      simpa only [pdSaddleLagrangian_def, F, ← EReal.coe_add, add_sub_assoc] using h2
  obtain ⟨hminStar, hpsiStar, hadjStar⟩ :=
    (isPdSaddlePoint_iff G hw A y hlam xStar psiStar).mp hsadStar
  refine ⟨xStar, psiStar, ?_, hsadStar, hminStar, hpsiStar, hadjStar⟩
  rw [nhds_prod_eq, nhds_prod_eq]
  exact hx_lim.prodMk (hxbar_lim.prodMk hpsi_lim)

end PrimalDualIterates

end PrimalDualAlgorithm

end PrimalDualMethod

end

end

end Papers.arxiv_2601_20697
