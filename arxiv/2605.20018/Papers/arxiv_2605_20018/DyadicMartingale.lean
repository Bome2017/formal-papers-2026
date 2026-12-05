module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José G. Llorente, Artur Nicolau, "The Law
   of the iterated logaritm for smooth functions", arXiv:2605.20018,
   https://arxiv.org/abs/2605.20018. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20018.CubeEstimates
public import Papers.arxiv_2605_20018.DyadicFiltration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Section 4.1 Dyadic Martingale Reduction and Unit-Cube LIL Core

This module formalizes Section 4.1 ("Reduction to the martingale setting") and the unit-cube core
of Section 4.2 of Llorente and Nicolau (*The Law of the Iterated Logarithm for smooth functions*,
`arXiv:2605.20018`, `main.tex`, lines 597–674), together with the Remark 1 analogs for the class
$\mathcal{K}_{\psi,\eta}$:

* Equation `(4.1)` (`defmart`): dyadic cube boundary-limit coefficients `dyadicCubeT`, the
  associated dyadic martingale `dyadicMartingaleT`, and its quadratic variation `dyadicQuadVarT`,
  with `isDyadicMartingaleCoeff_dyadicCubeT` and `martingale_dyadicMartingaleT`.
* Lemma 4.1 (`martpropert`, `(4.2)`): comparison between
  $u(x, y) - \int_y^1 t \Delta u(x, t) \, dt$ and $T_n(x)$ for $2^{-(n+1)} \leq y \leq 2^{-n}$
  in $\mathcal{B}_{\psi,\varepsilon}$ (`abs_u_sub_integral_sub_dyadicMartingaleT_le`) and in
  $\mathcal{K}_{\psi,\eta}$ (`abs_u_sub_integral_sub_dyadicMartingaleT_le_of_inKClass`).
* Lemma 4.2 (`martpropert2`, `(4.3)`–`(4.4)`): increment and quadratic variation bounds in
  $\mathcal{B}_{\psi,\varepsilon}$ (`abs_dyadicMartingaleT_sub_le`, `dyadicQuadVarT_le`) and in
  $\mathcal{K}_{\psi,\eta}$ (`abs_dyadicMartingaleT_sub_le_of_inKClass`,
  `dyadicQuadVarT_le_of_inKClass`).
* Unit-cube LIL core (`ae_limsup_main_on_unitCubeRd` and
  `ae_limsup_main_on_unitCubeRd_of_inKClass`): almost-everywhere `EReal`-valued `limsup` bound on
  `unitCubeRd d` with an explicit positive constant depending only on `d, A` (resp. `d, A, A'`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_20018

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory Interval

/-! ### 1. Dyadic Martingale Definition and Martingale Property (Eq. (4.1)) -/

/-- Dyadic cube martingale coefficient
$T_{n, k} = T_{Q_{n, k}} = \lim_{y \to 0^+} \fint_{Q_{n, k}} T(x, y) \, dx$ (eq. (4.1)). -/
def dyadicCubeT {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (n : ℕ) (k : Fin d → ℤ) : ℝ :=
  cubeLimitT u (fun j ↦ (k j : ℝ) * (2 : ℝ)⁻¹ ^ n) ((2 : ℝ)⁻¹ ^ n)

/-- Definitional equation for `dyadicCubeT`. -/
theorem dyadicCubeT_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (n : ℕ) (k : Fin d → ℤ) :
    dyadicCubeT u n k =
      cubeLimitT u (fun j ↦ (k j : ℝ) * (2 : ℝ)⁻¹ ^ n) ((2 : ℝ)⁻¹ ^ n) := by
  rfl

/-- The dyadic martingale process $T_n(x)$ on $\mathbb{R}^d$ associated to $u$ via eq. (4.1). -/
def dyadicMartingaleT {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
  dyadicStepProcess (dyadicCubeT u)

/-- Definitional equation for `dyadicMartingaleT`. -/
theorem dyadicMartingaleT_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    dyadicMartingaleT u = dyadicStepProcess (dyadicCubeT u) := by
  rfl

/-- Pointwise evaluation of `dyadicMartingaleT`. -/
@[simp]
theorem dyadicMartingaleT_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    dyadicMartingaleT u n x = dyadicCubeT u n (dyadicCellIndex n x) := by
  rw [dyadicMartingaleT_def, dyadicStepProcess_apply]

/-- Explicit quadratic variation $\langle T \rangle_n(x)$ of `dyadicMartingaleT u`. -/
def dyadicQuadVarT {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
  dyadicQuadVar (dyadicCubeT u)

/-- Definitional equation for `dyadicQuadVarT`. -/
theorem dyadicQuadVarT_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    dyadicQuadVarT u = dyadicQuadVar (dyadicCubeT u) := by
  rfl

/-- Pointwise evaluation of `dyadicQuadVarT`. -/
@[simp]
theorem dyadicQuadVarT_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    dyadicQuadVarT u n x = dyadicQuadVar (dyadicCubeT u) n x := by
  rfl

/-- `dyadicQuadVarT u 0 x = 0`. -/
theorem dyadicQuadVarT_zero {d : ℕ} (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dyadicQuadVarT u 0 x = 0 := by
  simp [dyadicQuadVarT_apply]

private lemma nonneg_of_inBClass {d : ℕ} {ψ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (huB : InBClass ψ u)
    {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) : 0 ≤ ψ y := by
  have hB := ((inBClass_iff ψ u).mp huB).2 0 hy
  rw [gradNormHalfSpace_def] at hB
  exact (mul_nonneg hy.1.le (norm_nonneg _)).trans hB

private lemma dyadicCubeT_parent_eq_avg_children {d : ℕ} {ψ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d)) (huB : InBClass ψ u)
    (hψ_int : IntervalIntegrable ψ volume 0 1) (n : ℕ) (k : Fin d → ℤ) :
    dyadicCubeT u n k =
      (2 ^ d : ℝ)⁻¹ * ∑ ε : Fin d → Fin 2,
        dyadicCubeT u (n + 1) (fun j ↦ 2 * k j + (ε j : ℤ)) := by
  let l : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
  have hl : 0 < l := by positivity
  have h2l : 2 * l = (2 : ℝ)⁻¹ ^ n := by simp only [l, pow_succ]; ring
  have h2l1 : 2 * l ≤ 1 := h2l ▸ pow_le_one₀ (by norm_num) (by norm_num)
  have hψ_int_2l : IntervalIntegrable ψ volume 0 (2 * l) :=
    hψ_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le zero_le_one]; exact ⟨by positivity,
      h2l1⟩))
  have havg := cubeLimitT_parent_eq_avg_children hu2 huB
    (fun j ↦ (k j : ℝ) * (2 : ℝ)⁻¹ ^ n) hl h2l1 hψ_int_2l
    (fun y hy ↦ nonneg_of_inBClass huB ⟨hy.1, hy.2.trans h2l1⟩)
  rw [dyadicCubeT_def,
    show cubeLimitT u (fun j ↦ (k j : ℝ) * (2 : ℝ)⁻¹ ^ n) ((2 : ℝ)⁻¹ ^ n) =
      cubeLimitT u (fun j ↦ (k j : ℝ) * (2 : ℝ)⁻¹ ^ n) (2 * l) from congrArg _ h2l.symm,
    havg]
  congr 1
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [dyadicCubeT_def]
  congr 1
  ext j
  push_cast
  rw [← h2l]
  ring

/-- The boundary-limit coefficients `dyadicCubeT u` satisfy the dyadic martingale averaging
condition on every dyadic cube. -/
theorem isDyadicMartingaleCoeff_dyadicCubeT {d : ℕ} {ψ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d)) (huB : InBClass ψ u)
    (hψ_int : IntervalIntegrable ψ volume 0 1) :
    IsDyadicMartingaleCoeff (dyadicCubeT u) :=
  (isDyadicMartingaleCoeff_iff _).mpr fun n k _ ↦
    dyadicCubeT_parent_eq_avg_children hu2 huB hψ_int n k

/-- `dyadicMartingaleT u` is a martingale with respect to `(dyadicFiltration d, unitCubeMeasure d)`.
-/
theorem martingale_dyadicMartingaleT {d : ℕ} {ψ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d)) (huB : InBClass ψ u)
    (hψ_int : IntervalIntegrable ψ volume 0 1) :
    Martingale (dyadicMartingaleT u) (dyadicFiltration d) (unitCubeMeasure d) := by
  rw [dyadicMartingaleT_def]
  exact martingale_dyadicStepProcess (isDyadicMartingaleCoeff_dyadicCubeT hu2 huB hψ_int)

/-! ### 2. Lemma 4.1: Comparison Between `u - ∫ t Δ u` and `dyadicMartingaleT` -/

private lemma abs_mul_partialY_le_of_inBClass {d : ℕ} {ψ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (huB : InBClass ψ u)
    (x : EuclideanSpace ℝ (Fin d)) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    |y * partialY u x y| ≤ ψ y := by
  obtain ⟨h1, hB_all⟩ := (inBClass_iff ψ u).mp huB
  have hdiff_u : DifferentiableAt ℝ u (x, y) :=
    (h1.contDiffAt ((isOpen_upperHalfSpaceRd d).mem_nhds
      (mem_upperHalfSpaceRd.mpr hy.1))).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (liftHalfSpace u)
      ((fderiv ℝ u (x, y)).comp ((halfSpaceEquiv d).symm :
        EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ))
      (halfSpaceEquiv d (x, y)) := by
    have hdiff_u' : DifferentiableAt ℝ u ((halfSpaceEquiv d).symm (halfSpaceEquiv d (x, y))) := by
      simpa using hdiff_u
    simpa [liftHalfSpace_def, Function.comp_def] using
      hdiff_u'.hasFDerivAt.comp (halfSpaceEquiv d (x, y)) (halfSpaceEquiv d).symm.hasFDerivAt
  let v : EuclideanSpace ℝ (Fin (d + 1)) := halfSpaceEquiv d (0, 1)
  have hv_norm : ‖v‖ = 1 := by
    rw [show v = EuclideanSpace.single (Fin.last d) (1 : ℝ) from halfSpaceEquiv_zero_one]
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hval : fderiv ℝ (liftHalfSpace u) (halfSpaceEquiv d (x, y)) v = partialY u x y := by
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, partialY_def]; simp [v]
  have hle_grad : |partialY u x y| ≤ gradNormHalfSpace u x y := by
    rw [← hval, ← Real.norm_eq_abs, gradNormHalfSpace_def]
    simpa [hv_norm] using (fderiv ℝ (liftHalfSpace u) (halfSpaceEquiv d (x, y))).le_opNorm v
  rw [abs_mul, abs_of_pos hy.1]
  exact (mul_le_mul_of_nonneg_left hle_grad hy.1.le).trans (hB_all x hy)

private lemma mem_closedCubeRd_dyadicCellIndex {d : ℕ} (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ closedCubeRd (fun j ↦ (dyadicCellIndex n x j : ℝ) * (2 : ℝ)⁻¹ ^ n)
      ((2 : ℝ)⁻¹ ^ n) := by
  have hmem := mem_dyadicCubeRd_dyadicCellIndex n x
  rw [dyadicCubeRd_def, mem_halfOpenCubeRd] at hmem
  exact mem_closedCubeRd.mpr fun j ↦ ⟨(hmem j).1, (hmem j).2.le⟩

private lemma abs_u_sub_integral_sub_dyadicMartingaleT_le_aux {d : ℕ} {ψ : ℝ → ℝ} {A C₀ : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (huB : InBClass ψ u) (hψ : IsNonincreasingGauge ψ) (hA : HasIntegralAverageBound ψ A)
    {n : ℕ} {x : EuclideanSpace ℝ (Fin d)} {y : ℝ}
    (hy_lo : (2 : ℝ)⁻¹ ^ (n + 1) ≤ y) (hy_hi : y ≤ (2 : ℝ)⁻¹ ^ n)
    (hlim : |dyadicMartingaleT u n x - operatorT u x y| ≤ C₀ * ψ ((2 : ℝ)⁻¹ ^ n)) :
    |u (x, y) - (∫ t in y..1, t * laplacianHalfSpace u x t) - dyadicMartingaleT u n x| ≤
      (C₀ + 2 * A) * ψ ((2 : ℝ)⁻¹ ^ n) := by
  obtain ⟨_, hψ_anti⟩ := (isNonincreasingGauge_iff ψ).mp hψ
  let l : ℝ := (2 : ℝ)⁻¹ ^ n
  have hl : 0 < l := by positivity
  have hl1 : l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hl2_eq : l / 2 = (2 : ℝ)⁻¹ ^ (n + 1) := by simp only [l, pow_succ]; ring
  have hy0 : 0 < y := (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1)).trans_le hy_lo
  have hdoub : ψ (l / 2) ≤ 2 * A * ψ l :=
    (hasDoublingBound_iff ψ A).mp (hasDoublingBound_of_integralAverageBound hψ hA) l ⟨hl, hl1⟩
  have hpart : |y * partialY u x y| ≤ 2 * A * ψ l :=
    (abs_mul_partialY_le_of_inBClass huB x ⟨hy0, hy_hi.trans hl1⟩).trans
      ((hψ_anti ⟨by linarith, by linarith⟩ ⟨hy0, hy_hi.trans hl1⟩ (hl2_eq ▸ hy_lo)).trans hdoub)
  have hid : u (x, y) - (∫ t in y..1, t * laplacianHalfSpace u x t) - dyadicMartingaleT u n x =
      (operatorT u x y - dyadicMartingaleT u n x) + y * partialY u x y := by
    rw [operatorT_def]; ring
  rw [hid]
  calc
    |(operatorT u x y - dyadicMartingaleT u n x) + y * partialY u x y|
        ≤ |dyadicMartingaleT u n x - operatorT u x y| + |y * partialY u x y| := by
          rw [abs_sub_comm]; exact abs_add_le _ _
    _ ≤ C₀ * ψ l + 2 * A * ψ l := add_le_add hlim hpart
    _ = (C₀ + 2 * A) * ψ l := by ring

/-- **Lemma 4.1 (`martpropert`, `(4.2)`)**: for `u ∈ B_{ψ, ε}` and `2^{-(n+1)} ≤ y ≤ 2^{-n}`,
`|u(x, y) - ∫_y^1 t Δ u(x, t) dt - T_n(x)| ≤ C(d, A) * ψ(2^{-n})`. -/
theorem abs_u_sub_integral_sub_dyadicMartingaleT_le {d : ℕ} {ψ ε : ℝ → ℝ} {A : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InBEClass ψ ε u) (hψ : IsNonincreasingGauge ψ) (hε : IsGaugeDominated ε ψ)
    (hA : HasIntegralAverageBound ψ A)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) {y : ℝ}
    (hy_lo : (2 : ℝ)⁻¹ ^ (n + 1) ≤ y) (hy_hi : y ≤ (2 : ℝ)⁻¹ ^ n) :
    |u (x, y) - (∫ t in y..1, t * laplacianHalfSpace u x t) - dyadicMartingaleT u n x| ≤
      (2 * (d : ℝ) * A + 4 * A * (2 * Real.sqrt d + 1) + 2 * A) * ψ ((2 : ℝ)⁻¹ ^ n) := by
  obtain ⟨_, huB, _⟩ := (inBEClass_iff ψ ε u).mp hu
  have hl2 : (2 : ℝ)⁻¹ ^ n / 2 ≤ y := by
    rwa [show (2 : ℝ)⁻¹ ^ n / 2 = (2 : ℝ)⁻¹ ^ (n + 1) by rw [pow_succ]; ring]
  refine abs_u_sub_integral_sub_dyadicMartingaleT_le_aux huB hψ hA hy_lo hy_hi ?_
  rw [dyadicMartingaleT_apply, dyadicCubeT_def]
  exact abs_cubeLimitT_sub_operatorT_le hu hψ hε hA _ (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) hl2 hy_hi (mem_closedCubeRd_dyadicCellIndex n x)

/-- **Lemma 4.1 analog for $\mathcal{K}_{\psi,\eta}$ (Remark 1)**: for `u ∈ K_{ψ, η}` and
`2^{-(n+1)} ≤ y ≤ 2^{-n}`, `|u(x, y) - ∫_y^1 t Δ u(x, t) dt - T_n(x)| ≤ C(d, A, A') * ψ(2^{-n})`.
-/
theorem abs_u_sub_integral_sub_dyadicMartingaleT_le_of_inKClass {d : ℕ} {ψ η : ℝ → ℝ} {A A' : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InKClass ψ η u) (hψ : IsNonincreasingGauge ψ)
    (hA : HasIntegralAverageBound ψ A) (hK : HasKIntegralBound ψ η A')
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) {y : ℝ}
    (hy_lo : (2 : ℝ)⁻¹ ^ (n + 1) ≤ y) (hy_hi : y ≤ (2 : ℝ)⁻¹ ^ n) :
    |u (x, y) - (∫ t in y..1, t * laplacianHalfSpace u x t) - dyadicMartingaleT u n x| ≤
      (2 * (d : ℝ) * A + 2 * A * (2 * Real.sqrt d + 2 + 2 * A') + 2 * A) *
        ψ ((2 : ℝ)⁻¹ ^ n) := by
  obtain ⟨_, huB, _⟩ := (inKClass_iff ψ η u).mp hu
  have hl2 : (2 : ℝ)⁻¹ ^ n / 2 ≤ y := by
    rwa [show (2 : ℝ)⁻¹ ^ n / 2 = (2 : ℝ)⁻¹ ^ (n + 1) by rw [pow_succ]; ring]
  refine abs_u_sub_integral_sub_dyadicMartingaleT_le_aux huB hψ hA hy_lo hy_hi ?_
  rw [dyadicMartingaleT_apply, dyadicCubeT_def]
  exact abs_cubeLimitT_sub_operatorT_le_of_inKClass hu hψ hA hK _ (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) hl2 hy_hi (mem_closedCubeRd_dyadicCellIndex n x)

/-! ### 3. Lemma 4.2: Increment and Quadratic Variation Bounds -/

private lemma children_closedCubeRd_inter_nonempty {d : ℕ} (k : ℕ) (m : Fin d → ℤ)
    (ε₁ ε₂ : Fin d → Fin 2) :
    (closedCubeRd (fun j ↦ ((2 * m j + (ε₁ j : ℤ) : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1))
        ((2 : ℝ)⁻¹ ^ (k + 1)) ∩
      closedCubeRd (fun j ↦ ((2 * m j + (ε₂ j : ℤ) : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1))
        ((2 : ℝ)⁻¹ ^ (k + 1))).Nonempty := by
  let l : ℝ := (2 : ℝ)⁻¹ ^ (k + 1)
  have hl : 0 ≤ l := by positivity
  let c : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun j ↦ ((2 * m j + 1 : ℤ) : ℝ) * l)
  have hmem : ∀ ε : Fin d → Fin 2,
      c ∈ closedCubeRd (fun j ↦ ((2 * m j + (ε j : ℤ) : ℤ) : ℝ) * l) l := fun ε ↦
    mem_closedCubeRd.mpr fun j ↦ by
      have hε0 : (0 : ℝ) ≤ (ε j : ℕ) := Nat.cast_nonneg _
      have hε1 : ((ε j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (ε j).2
      simp only [c, mem_Icc]; push_cast; constructor <;> nlinarith
  exact ⟨c, hmem ε₁, hmem ε₂⟩

private lemma abs_dyadicCubeT_child_sub_parent_le_aux {d : ℕ} {ψ : ℝ → ℝ} {C₀ : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d)) (huB : InBClass ψ u)
    (hψ_int : IntervalIntegrable ψ volume 0 1)
    (hadj : ∀ (a a' : Fin d → ℝ) (l : ℝ), 0 < l → l ≤ 1 →
      (closedCubeRd a l ∩ closedCubeRd a' l).Nonempty →
      |cubeLimitT u a l - cubeLimitT u a' l| ≤ C₀ * ψ l)
    (k : ℕ) (m : Fin d → ℤ) (ε₀ : Fin d → Fin 2) :
    |dyadicCubeT u (k + 1) (fun j ↦ 2 * m j + (ε₀ j : ℤ)) - dyadicCubeT u k m| ≤
      C₀ * ψ ((2 : ℝ)⁻¹ ^ (k + 1)) := by
  have havg := dyadicCubeT_parent_eq_avg_children hu2 huB hψ_int k m
  have hcard : (Fintype.card (Fin d → Fin 2) : ℝ) = (2 ^ d : ℝ) := by simp
  have hdiff : dyadicCubeT u (k + 1) (fun j ↦ 2 * m j + (ε₀ j : ℤ)) - dyadicCubeT u k m =
      (2 ^ d : ℝ)⁻¹ * ∑ ε : Fin d → Fin 2,
        (dyadicCubeT u (k + 1) (fun j ↦ 2 * m j + (ε₀ j : ℤ)) -
          dyadicCubeT u (k + 1) (fun j ↦ 2 * m j + (ε j : ℤ))) := by
    rw [havg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
      mul_sub, inv_mul_cancel_left₀ (by positivity)]
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  calc
    (2 ^ d : ℝ)⁻¹ * |∑ ε : Fin d → Fin 2,
        (dyadicCubeT u (k + 1) (fun j ↦ 2 * m j + (ε₀ j : ℤ)) -
          dyadicCubeT u (k + 1) (fun j ↦ 2 * m j + (ε j : ℤ)))|
        ≤ (2 ^ d : ℝ)⁻¹ * ∑ ε : Fin d → Fin 2,
            |dyadicCubeT u (k + 1) (fun j ↦ 2 * m j + (ε₀ j : ℤ)) -
              dyadicCubeT u (k + 1) (fun j ↦ 2 * m j + (ε j : ℤ))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (2 ^ d : ℝ)⁻¹ * ∑ _ε : Fin d → Fin 2, C₀ * ψ ((2 : ℝ)⁻¹ ^ (k + 1)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ ?_) (by positivity)
          rw [dyadicCubeT_def, dyadicCubeT_def]
          exact hadj _ _ _ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
            (children_closedCubeRd_inter_nonempty k m ε₀ ε)
    _ = C₀ * ψ ((2 : ℝ)⁻¹ ^ (k + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
            inv_mul_cancel_left₀ (by positivity)]

private lemma abs_dyadicMartingaleT_sub_le_aux {d : ℕ} {ψ : ℝ → ℝ} {C₀ : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hchild : ∀ (k : ℕ) (m : Fin d → ℤ) (ε : Fin d → Fin 2),
      |dyadicCubeT u (k + 1) (fun j ↦ 2 * m j + (ε j : ℤ)) - dyadicCubeT u k m| ≤
        C₀ * ψ ((2 : ℝ)⁻¹ ^ (k + 1)))
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    |dyadicMartingaleT u (k + 1) x - dyadicMartingaleT u k x| ≤
      C₀ * ψ ((2 : ℝ)⁻¹ ^ (k + 1)) := by
  have hmem := mem_dyadicCubeRd_dyadicCellIndex k x
  rw [dyadicCubeRd_eq_iUnion_children] at hmem
  obtain ⟨ε₀, hε₀⟩ := mem_iUnion.mp hmem
  rw [dyadicMartingaleT_apply, dyadicMartingaleT_apply, mem_dyadicCubeRd_iff.mp hε₀]
  exact hchild k (dyadicCellIndex k x) ε₀

private lemma dyadicQuadVarT_le_aux {d : ℕ} {ψ : ℝ → ℝ} {A C₀ : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hψ : IsNonincreasingGauge ψ) (hA : HasIntegralAverageBound ψ A)
    (hchild : ∀ (k : ℕ) (m : Fin d → ℤ) (ε : Fin d → Fin 2),
      |dyadicCubeT u (k + 1) (fun j ↦ 2 * m j + (ε j : ℤ)) - dyadicCubeT u k m| ≤
        C₀ * ψ ((2 : ℝ)⁻¹ ^ (k + 1)))
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    dyadicQuadVarT u n x ≤
      (C₀ ^ 2 * (4 * A ^ 2 / Real.log 2)) * squareFunctionPsi ψ ((2 : ℝ)⁻¹ ^ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [squareFunctionPsi_def]
  · have hcard : (Fintype.card (Fin d → Fin 2) : ℝ) = (2 ^ d : ℝ) := by simp
    have hsum_le : dyadicQuadVarT u n x ≤
        C₀ ^ 2 * ∑ k ∈ Finset.range n, ψ ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 := by
      rw [dyadicQuadVarT_apply, dyadicQuadVar_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      calc
        (2 ^ d : ℝ)⁻¹ * ∑ ε : Fin d → Fin 2,
            (dyadicCubeT u (k + 1) (fun j ↦ 2 * dyadicCellIndex k x j + (ε j : ℤ)) -
              dyadicCubeT u k (dyadicCellIndex k x)) ^ 2
            ≤ (2 ^ d : ℝ)⁻¹ * ∑ _ε : Fin d → Fin 2, (C₀ * ψ ((2 : ℝ)⁻¹ ^ (k + 1))) ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ ?_) (by positivity)
              simpa [sq_abs] using
                pow_le_pow_left₀ (abs_nonneg _) (hchild k (dyadicCellIndex k x) ε) 2
        _ = C₀ ^ 2 * ψ ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
                inv_mul_cancel_left₀ (by positivity), mul_pow]
    have hreindex : ∑ k ∈ Finset.range n, ψ ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 =
        ∑ j ∈ Finset.Icc 1 n, ψ ((2 : ℝ)⁻¹ ^ j) ^ 2 := by
      refine Finset.sum_nbij (· + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_coe, Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    calc
      dyadicQuadVarT u n x
          ≤ C₀ ^ 2 * ∑ j ∈ Finset.Icc 1 n, ψ ((2 : ℝ)⁻¹ ^ j) ^ 2 := hreindex ▸ hsum_le
      _ ≤ C₀ ^ 2 * ((4 * A ^ 2 / Real.log 2) * squareFunctionPsi ψ ((2 : ℝ)⁻¹ ^ n)) :=
            mul_le_mul_of_nonneg_left
              (sum_sq_dyadic_le_const_mul_squareFunctionPsi hψ hA hn) (sq_nonneg C₀)
      _ = (C₀ ^ 2 * (4 * A ^ 2 / Real.log 2)) * squareFunctionPsi ψ ((2 : ℝ)⁻¹ ^ n) := by ring

/-- **Lemma 4.2, part 1 (`martpropert2`, `(4.3)`)**: increment bound for `dyadicMartingaleT u`
when `u ∈ B_{ψ, ε}`. -/
theorem abs_dyadicMartingaleT_sub_le {d : ℕ} {ψ ε : ℝ → ℝ} {A : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InBEClass ψ ε u) (hψ : IsNonincreasingGauge ψ) (hε : IsGaugeDominated ε ψ)
    (hA : HasIntegralAverageBound ψ A)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    |dyadicMartingaleT u (k + 1) x - dyadicMartingaleT u k x| ≤
      (2 * (2 * (d : ℝ) * A + 4 * A * (2 * Real.sqrt d + 1))) * ψ ((2 : ℝ)⁻¹ ^ (k + 1)) := by
  obtain ⟨h3, huB, _⟩ := (inBEClass_iff ψ ε u).mp hu
  have hψ_int := (((hasIntegralAverageBound_iff ψ A).mp hA).2 1 ⟨zero_lt_one, le_rfl⟩).1
  exact abs_dyadicMartingaleT_sub_le_aux
    (abs_dyadicCubeT_child_sub_parent_le_aux (h3.of_le (by norm_num)) huB hψ_int
      (fun a a' _ hl hl1 hne ↦ abs_cubeLimitT_sub_cubeLimitT_le hu hψ hε hA a a' hl hl1 hne))
    k x

/-- **Lemma 4.2, part 2 (`martpropert2`, `(4.4)`)**: quadratic variation bound for
`dyadicMartingaleT u` when `u ∈ B_{ψ, ε}`. -/
theorem dyadicQuadVarT_le {d : ℕ} {ψ ε : ℝ → ℝ} {A : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InBEClass ψ ε u) (hψ : IsNonincreasingGauge ψ) (hε : IsGaugeDominated ε ψ)
    (hA : HasIntegralAverageBound ψ A)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    dyadicQuadVarT u n x ≤
      ((2 * (2 * (d : ℝ) * A + 4 * A * (2 * Real.sqrt d + 1))) ^ 2 *
        (4 * A ^ 2 / Real.log 2)) * squareFunctionPsi ψ ((2 : ℝ)⁻¹ ^ n) := by
  obtain ⟨h3, huB, _⟩ := (inBEClass_iff ψ ε u).mp hu
  have hψ_int := (((hasIntegralAverageBound_iff ψ A).mp hA).2 1 ⟨zero_lt_one, le_rfl⟩).1
  exact dyadicQuadVarT_le_aux hψ hA
    (abs_dyadicCubeT_child_sub_parent_le_aux (h3.of_le (by norm_num)) huB hψ_int
      (fun a a' _ hl hl1 hne ↦ abs_cubeLimitT_sub_cubeLimitT_le hu hψ hε hA a a' hl hl1 hne))
    n x

/-- **Lemma 4.2, part 1 analog for $\mathcal{K}_{\psi,\eta}$ (Remark 1)**: increment bound for
`dyadicMartingaleT u` when `u ∈ K_{ψ, η}`. -/
theorem abs_dyadicMartingaleT_sub_le_of_inKClass {d : ℕ} {ψ η : ℝ → ℝ} {A A' : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InKClass ψ η u) (hψ : IsNonincreasingGauge ψ)
    (hA : HasIntegralAverageBound ψ A) (hK : HasKIntegralBound ψ η A')
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    |dyadicMartingaleT u (k + 1) x - dyadicMartingaleT u k x| ≤
      (2 * (2 * (d : ℝ) * A + 2 * A * (2 * Real.sqrt d + 2 + 2 * A'))) *
        ψ ((2 : ℝ)⁻¹ ^ (k + 1)) := by
  obtain ⟨hu2, huB, _⟩ := (inKClass_iff ψ η u).mp hu
  have hψ_int := (((hasIntegralAverageBound_iff ψ A).mp hA).2 1 ⟨zero_lt_one, le_rfl⟩).1
  exact abs_dyadicMartingaleT_sub_le_aux
    (abs_dyadicCubeT_child_sub_parent_le_aux hu2 huB hψ_int
      (fun a a' _ hl hl1 hne ↦
        abs_cubeLimitT_sub_cubeLimitT_le_of_inKClass hu hψ hA hK a a' hl hl1 hne))
    k x

/-- **Lemma 4.2, part 2 analog for $\mathcal{K}_{\psi,\eta}$ (Remark 1)**: quadratic variation
bound for `dyadicMartingaleT u` when `u ∈ K_{ψ, η}`. -/
theorem dyadicQuadVarT_le_of_inKClass {d : ℕ} {ψ η : ℝ → ℝ} {A A' : ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InKClass ψ η u) (hψ : IsNonincreasingGauge ψ)
    (hA : HasIntegralAverageBound ψ A) (hK : HasKIntegralBound ψ η A')
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    dyadicQuadVarT u n x ≤
      ((2 * (2 * (d : ℝ) * A + 2 * A * (2 * Real.sqrt d + 2 + 2 * A'))) ^ 2 *
        (4 * A ^ 2 / Real.log 2)) * squareFunctionPsi ψ ((2 : ℝ)⁻¹ ^ n) := by
  obtain ⟨hu2, huB, _⟩ := (inKClass_iff ψ η u).mp hu
  have hψ_int := (((hasIntegralAverageBound_iff ψ A).mp hA).2 1 ⟨zero_lt_one, le_rfl⟩).1
  exact dyadicQuadVarT_le_aux hψ hA
    (abs_dyadicCubeT_child_sub_parent_le_aux hu2 huB hψ_int
      (fun a a' _ hl hl1 hne ↦
        abs_cubeLimitT_sub_cubeLimitT_le_of_inKClass hu hψ hA hK a a' hl hl1 hne))
    n x

/-! ### 4. Unit-Cube LIL Core (Section 4.2 and Remark 1) -/

private lemma exists_dyadic_scale {N : ℕ} {y : ℝ} (hy0 : 0 < y)
    (hyN : y ≤ (2 : ℝ)⁻¹ ^ N) :
    ∃ n : ℕ, N ≤ n ∧ (2 : ℝ)⁻¹ ^ (n + 1) ≤ y ∧ y ≤ (2 : ℝ)⁻¹ ^ n := by
  classical
  have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ m < y := exists_pow_lt_of_lt_one hy0 (by norm_num)
  let k : ℕ := Nat.find hex
  have hk_lt : (2 : ℝ)⁻¹ ^ k < y := Nat.find_spec hex
  have hNk : N < k := by
    by_contra hle; push Not at hle
    have hpow : (2 : ℝ)⁻¹ ^ N ≤ (2 : ℝ)⁻¹ ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    linarith
  refine ⟨k - 1, by omega, ?_, not_lt.mp (Nat.find_min hex (by omega))⟩
  rw [show k - 1 + 1 = k by omega]
  exact hk_lt.le

private lemma squareFunctionPsi_antitone {ψ : ℝ → ℝ} (hψ : IsNonincreasingGauge ψ)
    {y z : ℝ} (hy0 : 0 < y) (hyz : y ≤ z) (hz1 : z ≤ 1) :
    squareFunctionPsi ψ z ≤ squareFunctionPsi ψ y := by
  obtain ⟨hψ_pos, hψ_anti⟩ := (isNonincreasingGauge_iff ψ).mp hψ
  have hint_fn : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun t ↦ ψ t ^ 2 / t) volume a b := by
    intro a b ha hab hb
    have h1 : IntervalIntegrable (fun t ↦ ψ t ^ 2) volume a b := by
      refine AntitoneOn.intervalIntegrable fun r hr s hs hrs ↦ ?_
      rw [uIcc_of_le hab] at hr hs
      exact pow_le_pow_left₀ (hψ_pos s ⟨ha.trans_le hs.1, hs.2.trans hb⟩).le
        (hψ_anti ⟨ha.trans_le hr.1, hr.2.trans hb⟩ ⟨ha.trans_le hs.1, hs.2.trans hb⟩ hrs) 2
    have h2 : ContinuousOn (fun t : ℝ ↦ t⁻¹) [[a, b]] := by
      rw [uIcc_of_le hab]
      exact continuousOn_inv₀.mono fun t ht ↦ (ha.trans_le ht.1).ne'
    simpa [div_eq_mul_inv, mul_comm] using h1.continuousOn_smul h2
  have hsplit : squareFunctionPsi ψ y =
      (∫ t in y..z, ψ t ^ 2 / t) + squareFunctionPsi ψ z := by
    rw [squareFunctionPsi_def, squareFunctionPsi_def]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hint_fn hy0 hyz hz1) (hint_fn (hy0.trans_le hyz) hz1 le_rfl)).symm
  have hnonneg : 0 ≤ ∫ t in y..z, ψ t ^ 2 / t :=
    intervalIntegral.integral_nonneg hyz fun t ht ↦
      div_nonneg (sq_nonneg _) (hy0.trans_le ht.1).le
  linarith

private lemma one_lt_log_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) :
    1 < Real.log (Real.log x) := by
  have hpow : (Real.exp (Real.exp 1)) ^ 18 < (16 : ℝ) ^ 18 := by
    calc
      (Real.exp (Real.exp 1)) ^ 18 < (Real.exp (49 / 18 : ℝ)) ^ 18 :=
        pow_lt_pow_left₀ (Real.exp_lt_exp.mpr (lt_trans Real.exp_one_lt_d9 (by norm_num)))
          (Real.exp_pos _).le (by norm_num)
      _ = (Real.exp 1) ^ 49 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      _ < (27183 / 10000 : ℝ) ^ 49 :=
        pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos _).le
          (by norm_num)
      _ < (16 : ℝ) ^ 18 := by norm_num
  have h16 : Real.exp (Real.exp 1) < x :=
    ((pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp hpow).trans_le hx
  have hexp : Real.exp 1 < Real.log x := (Real.lt_log_iff_exp_lt (by linarith)).mpr h16
  exact (Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos (1 : ℝ)])).mpr hexp

private lemma sqrt_qv_log_log_le_sqrt_mul {V P M : ℝ}
    (hV16 : 16 ≤ V) (hP16 : 16 ≤ P) (hM1 : 1 ≤ M) (hMP : M ≤ P) (hVle : V ≤ M * P) :
    Real.sqrt (V * Real.log (Real.log V)) ≤
      Real.sqrt (2 * M) * Real.sqrt (P * Real.log (Real.log P)) := by
  have hP0 : 0 < P := by linarith
  have hV0 : 0 < V := by linarith
  have hM0 : 0 < M := by linarith
  have hlog2_lt1 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have hllP : 1 < Real.log (Real.log P) := one_lt_log_log_of_sixteen_le hP16
  have hllV : 1 < Real.log (Real.log V) := one_lt_log_log_of_sixteen_le hV16
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
  have hlogV_pos : 0 < Real.log V := Real.log_pos (by linarith)
  have hlogV_le : Real.log V ≤ 2 * Real.log P := by
    calc
      Real.log V ≤ Real.log (M * P) := Real.log_le_log hV0 hVle
      _ = Real.log M + Real.log P := Real.log_mul hM0.ne' hP0.ne'
      _ ≤ 2 * Real.log P := by linarith [Real.log_le_log hM0 hMP]
  have hllV_le : Real.log (Real.log V) ≤ 2 * Real.log (Real.log P) := by
    calc
      Real.log (Real.log V) ≤ Real.log (2 * Real.log P) := Real.log_le_log hlogV_pos hlogV_le
      _ = Real.log 2 + Real.log (Real.log P) := Real.log_mul (by norm_num) hlogP_pos.ne'
      _ ≤ 2 * Real.log (Real.log P) := by linarith
  have hprod : V * Real.log (Real.log V) ≤ (2 * M) * (P * Real.log (Real.log P)) := by
    calc
      V * Real.log (Real.log V) ≤ (M * P) * (2 * Real.log (Real.log P)) :=
        mul_le_mul hVle hllV_le (by linarith) (by positivity)
      _ = (2 * M) * (P * Real.log (Real.log P)) := by ring
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt hprod

private lemma ae_eventually_abs_le_dyadicMartingale_on_unitCubeRd {d : ℕ}
    {c : ℕ → (Fin d → ℤ) → ℝ} (hc : IsDyadicMartingaleCoeff c) :
    ∀ᵐ x ∂volume, x ∈ unitCubeRd d →
      (∀ B : ℝ, ∃ n : ℕ, B < dyadicQuadVar c n x) →
      ∀ᶠ n in atTop, |dyadicStepProcess c n x| ≤
        lilUpperBoundConst (Real.sqrt (2 ^ d)) *
          Real.sqrt (dyadicQuadVar c n x * Real.log (Real.log (dyadicQuadVar c n x))) := by
  rw [← ae_restrict_iff' (measurableSet_unitCubeRd d), ← unitCubeMeasure_def]
  have := isProbabilityMeasure_unitCubeMeasure d
  have hqv := ae_all_iff.mpr (predictableQuadVariation_dyadicStepProcess_ae_eq c)
  have hlil :=
    Martingale.ae_eventually_abs_le_and_limsup_div_sqrt_predictableQuadVariation_le
      (martingale_dyadicStepProcess hc)
      (memLp_dyadicStepProcess c) (isPredictablyStepBounded_dyadicStepProcess c)
  filter_upwards [hqv, hlil] with x hqx hx hdiv
  have hres := (hx fun B ↦ by obtain ⟨n, hn⟩ := hdiv B; exact ⟨n, (hqx n).symm ▸ hn⟩).1
  simpa only [hqx] using hres

private lemma ae_limsup_main_on_unitCubeRd_aux {d : ℕ} {ψ : ℝ → ℝ} {A C₁ C₂ : ℝ}
    (hψ : IsNonincreasingGauge ψ) (hA : HasIntegralAverageBound ψ A) (hC₁ : 0 ≤ C₁)
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu2 : ContDiffOn ℝ 2 u (UpperHalfSpaceRd d)) (huB : InBClass ψ u)
    (h41 : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) {y : ℝ},
      (2 : ℝ)⁻¹ ^ (n + 1) ≤ y → y ≤ (2 : ℝ)⁻¹ ^ n →
      |u (x, y) - (∫ t in y..1, t * laplacianHalfSpace u x t) - dyadicMartingaleT u n x| ≤
        C₁ * ψ ((2 : ℝ)⁻¹ ^ n))
    (h42 : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      dyadicQuadVarT u n x ≤ C₂ * squareFunctionPsi ψ ((2 : ℝ)⁻¹ ^ n)) :
    ∀ᵐ x ∂volume, x ∈ unitCubeRd d →
      Filter.limsup (fun y ↦
        ((|u (x, y) - ∫ t in y..1, t * laplacianHalfSpace u x t| /
          Real.sqrt (squareFunctionPsi ψ y *
            Real.log (Real.log (squareFunctionPsi ψ y))) : ℝ) : EReal)) (𝓝[>] 0) ≤
        ((lilUpperBoundConst (Real.sqrt (2 ^ d)) * Real.sqrt (2 * max C₂ 1) + 1 : ℝ) : EReal) := by
  obtain ⟨hψ_pos, hψ_anti⟩ := (isNonincreasingGauge_iff ψ).mp hψ
  obtain ⟨hA_pos, hA_avg⟩ := (hasIntegralAverageBound_iff ψ A).mp hA
  have hc : IsDyadicMartingaleCoeff (dyadicCubeT u) :=
    isDyadicMartingaleCoeff_dyadicCubeT hu2 huB (hA_avg 1 ⟨zero_lt_one, le_rfl⟩).1
  let K : ℝ := lilUpperBoundConst (Real.sqrt (2 ^ d))
  let M : ℝ := max C₂ 1
  let D : ℝ → ℝ := fun y ↦
    Real.sqrt (squareFunctionPsi ψ y * Real.log (Real.log (squareFunctionPsi ψ y)))
  have hM1 : 1 ≤ M := le_max_right C₂ 1
  have hK_ge5 : 5 ≤ K := by
    simp only [K, lilUpperBoundConst_def]; linarith [Real.sqrt_nonneg ((2 : ℝ) ^ d)]
  have hsqrt2M_ge1 : 1 ≤ Real.sqrt (2 * M) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hPsi_atTop := tendsto_squareFunctionPsi_atTop hψ
  have hll_atTop : Tendsto (fun y ↦ Real.log (Real.log (squareFunctionPsi ψ y))) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hPsi_atTop)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B_err : ℝ := C₁ * (2 * A / Real.sqrt (Real.log 2))
  have hev_y : ∀ᶠ y in 𝓝[>] (0 : ℝ),
      y ∈ Ioc (0 : ℝ) (1 / 2) ∧ max 16 M ≤ squareFunctionPsi ψ y ∧
        B_err ^ 2 ≤ Real.log (Real.log (squareFunctionPsi ψ y)) := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      hPsi_atTop.eventually (eventually_ge_atTop (max 16 M)),
      hll_atTop.eventually (eventually_ge_atTop (B_err ^ 2))] with y hy hP hll
    exact ⟨hy, hP, hll⟩
  have herr_le : ∀ {y : ℝ} {n : ℕ}, y ∈ Ioc (0 : ℝ) (1 / 2) → y ≤ (2 : ℝ)⁻¹ ^ n →
      max 16 M ≤ squareFunctionPsi ψ y →
      B_err ^ 2 ≤ Real.log (Real.log (squareFunctionPsi ψ y)) →
      C₁ * ψ ((2 : ℝ)⁻¹ ^ n) ≤ D y := by
    intro y n hy hyn hP_big hll_big
    have hP_pos : 0 < squareFunctionPsi ψ y := by linarith [le_max_left (16 : ℝ) M]
    have hy1 : y ∈ Ioc (0 : ℝ) 1 := ⟨hy.1, by linarith [hy.2]⟩
    have hψ_le : ψ ((2 : ℝ)⁻¹ ^ n) ≤ ψ y :=
      hψ_anti hy1 ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩ hyn
    have hsq_bound := squareFunctionPsi_ge_const_mul_sq hψ hA hy
    have hψ_sqrt : ψ y ≤ (2 * A / Real.sqrt (Real.log 2)) * Real.sqrt (squareFunctionPsi ψ y) := by
      have hsq : ψ y ^ 2 ≤ (4 * A ^ 2 / Real.log 2) * squareFunctionPsi ψ y := by
        rw [div_mul_eq_mul_div] at hsq_bound
        have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * A ^ 2)).mp hsq_bound
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
        linarith
      have hrew : (2 * A / Real.sqrt (Real.log 2)) * Real.sqrt (squareFunctionPsi ψ y) =
          Real.sqrt ((4 * A ^ 2 / Real.log 2) * squareFunctionPsi ψ y) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
          show (4 : ℝ) * A ^ 2 = (2 * A) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rw [hrew, ← Real.sqrt_sq (hψ_pos y hy1).le]
      exact Real.sqrt_le_sqrt hsq
    have hB_le_sqrt : B_err ≤ Real.sqrt (Real.log (Real.log (squareFunctionPsi ψ y))) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ B_err)]
      exact Real.sqrt_le_sqrt hll_big
    calc
      C₁ * ψ ((2 : ℝ)⁻¹ ^ n) ≤ C₁ * ψ y := mul_le_mul_of_nonneg_left hψ_le hC₁
      _ ≤ B_err * Real.sqrt (squareFunctionPsi ψ y) := by
            have := mul_le_mul_of_nonneg_left hψ_sqrt hC₁
            dsimp only [B_err]; linarith
      _ ≤ Real.sqrt (Real.log (Real.log (squareFunctionPsi ψ y))) *
            Real.sqrt (squareFunctionPsi ψ y) :=
            mul_le_mul_of_nonneg_right hB_le_sqrt (Real.sqrt_nonneg _)
      _ = D y := by dsimp only [D]; rw [mul_comm, ← Real.sqrt_mul hP_pos.le]
  filter_upwards [ae_tendsto_of_bddAbove_dyadicQuadVar_on_unitCubeRd hc,
    ae_eventually_abs_le_dyadicMartingale_on_unitCubeRd hc] with x hconv hlil hxQ
  refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le _ fun _ ↦ bot_le) ?_
  have hev_mart : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∃ n : ℕ,
      (2 : ℝ)⁻¹ ^ (n + 1) ≤ y ∧ y ≤ (2 : ℝ)⁻¹ ^ n ∧
        |dyadicMartingaleT u n x| ≤ K * Real.sqrt (2 * M) * D y := by
    by_cases hbdd : ∃ B : ℝ, ∀ n : ℕ, dyadicQuadVarT u n x ≤ B
    · obtain ⟨_, B_T, hBT⟩ := hconv hxQ hbdd
      filter_upwards [hev_y, hPsi_atTop.eventually (eventually_ge_atTop (B_T ^ 2))]
        with y ⟨hy, hP_big, _⟩ hP_BT
      obtain ⟨n, _, hy_lo, hy_hi⟩ :=
        exists_dyadic_scale hy.1 (by linarith [hy.2] : y ≤ (2 : ℝ)⁻¹ ^ 0)
      have hP16 : 16 ≤ squareFunctionPsi ψ y := (le_max_left 16 M).trans hP_big
      have hll1 : 1 < Real.log (Real.log (squareFunctionPsi ψ y)) :=
        one_lt_log_log_of_sixteen_le hP16
      have hBT_le_D : |dyadicMartingaleT u n x| ≤ D y := by
        have h1 : B_T ≤ Real.sqrt (squareFunctionPsi ψ y) := by
          rw [← Real.sqrt_sq ((abs_nonneg _).trans (hBT 0))]
          exact Real.sqrt_le_sqrt hP_BT
        exact (hBT n).trans (h1.trans (Real.sqrt_le_sqrt
          (le_mul_of_one_le_right (by linarith) hll1.le)))
      exact ⟨n, hy_lo, hy_hi, hBT_le_D.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _)
        (by nlinarith))⟩
    · push Not at hbdd
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlil hxQ hbdd)
      obtain ⟨N₂, hN₂⟩ := hbdd 16
      have hev_N : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ≤ (2 : ℝ)⁻¹ ^ max N₁ N₂ := by
        filter_upwards [Ioc_mem_nhdsGT (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ max N₁ N₂)]
          with _ hy
        exact hy.2
      filter_upwards [hev_y, hev_N] with y ⟨hy, hP_big, _⟩ hyN
      obtain ⟨n, hNn, hy_lo, hy_hi⟩ := exists_dyadic_scale hy.1 hyN
      have hVn_ge16 : 16 ≤ dyadicQuadVarT u n x :=
        hN₂.le.trans (monotone_dyadicQuadVar (dyadicCubeT u) x (le_trans (le_max_right N₁ N₂) hNn))
      have hPsi_nonneg : 0 ≤ squareFunctionPsi ψ ((2 : ℝ)⁻¹ ^ n) := by
        rw [squareFunctionPsi_def]
        exact intervalIntegral.integral_nonneg (pow_le_one₀ (by norm_num) (by norm_num))
          fun t ht ↦ div_nonneg (sq_nonneg _)
            ((by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n).trans_le ht.1).le
      have hVn_le : dyadicQuadVarT u n x ≤ M * squareFunctionPsi ψ y :=
        (h42 n x).trans ((mul_le_mul_of_nonneg_right (le_max_left C₂ 1) hPsi_nonneg).trans
          (mul_le_mul_of_nonneg_left
            (squareFunctionPsi_antitone hψ hy.1 hy_hi (pow_le_one₀ (by norm_num) (by norm_num)))
            (by linarith)))
      refine ⟨n, hy_lo, hy_hi, ?_⟩
      have h1 := hN₁ n (le_trans (le_max_left N₁ N₂) hNn)
      have h2 := sqrt_qv_log_log_le_sqrt_mul hVn_ge16 ((le_max_left 16 M).trans hP_big)
        hM1 ((le_max_right 16 M).trans hP_big) hVn_le
      calc
        |dyadicMartingaleT u n x|
            ≤ K * Real.sqrt (dyadicQuadVarT u n x *
                Real.log (Real.log (dyadicQuadVarT u n x))) := h1
        _ ≤ K * (Real.sqrt (2 * M) * D y) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = K * Real.sqrt (2 * M) * D y := by ring
  filter_upwards [hev_y, hev_mart] with y ⟨hy, hP_big, hll_big⟩ ⟨n, hy_lo, hy_hi, hT_le⟩
  have hP16 : 16 ≤ squareFunctionPsi ψ y := (le_max_left 16 M).trans hP_big
  have hden_pos : 0 < D y :=
    Real.sqrt_pos.mpr
      (mul_pos (by linarith) (zero_lt_one.trans (one_lt_log_log_of_sixteen_le hP16)))
  have htri : |u (x, y) - ∫ t in y..1, t * laplacianHalfSpace u x t| ≤
      |u (x, y) - (∫ t in y..1, t * laplacianHalfSpace u x t) - dyadicMartingaleT u n x| +
        |dyadicMartingaleT u n x| := by
    simpa using abs_add_le
      (u (x, y) - (∫ t in y..1, t * laplacianHalfSpace u x t) - dyadicMartingaleT u n x)
      (dyadicMartingaleT u n x)
  have hnum : |u (x, y) - ∫ t in y..1, t * laplacianHalfSpace u x t| ≤
      (K * Real.sqrt (2 * M) + 1) * D y := by
    have herr := (h41 n x hy_lo hy_hi).trans (herr_le hy hy_hi hP_big hll_big)
    linarith [htri.trans (add_le_add herr hT_le)]
  exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hden_pos).mpr hnum)

/-- **Unit-cube LIL core (Section 4.2, Theorem 1.1 on `unitCubeRd d`)**: there exists a constant
`C > 0` depending only on `d` and `A` (independent of `u`) such that for every `u ∈ B_{ψ, ε}` and
Lebesgue-a.e. `x ∈ [0, 1)^d`,
`limsup_{y → 0⁺} |u(x, y) - ∫_y^1 t Δ u(x, t) dt| / √(Ψ(y) log log Ψ(y)) ≤ C` in `EReal`. -/
theorem ae_limsup_main_on_unitCubeRd {d : ℕ} {ψ ε : ℝ → ℝ} {A : ℝ}
    (hψ : IsNonincreasingGauge ψ) (hε : IsGaugeDominated ε ψ)
    (hA : HasIntegralAverageBound ψ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ, InBEClass ψ ε u →
      ∀ᵐ x ∂volume, x ∈ unitCubeRd d →
        Filter.limsup (fun y ↦
          ((|u (x, y) - ∫ t in y..1, t * laplacianHalfSpace u x t| /
            Real.sqrt (squareFunctionPsi ψ y *
              Real.log (Real.log (squareFunctionPsi ψ y))) : ℝ) : EReal)) (𝓝[>] 0) ≤
          (C : EReal) := by
  obtain ⟨hA_pos, _⟩ := (hasIntegralAverageBound_iff ψ A).mp hA
  let C₁ : ℝ := 2 * (d : ℝ) * A + 4 * A * (2 * Real.sqrt d + 1) + 2 * A
  let C₂ : ℝ := (2 * (2 * (d : ℝ) * A + 4 * A * (2 * Real.sqrt d + 1))) ^ 2 *
    (4 * A ^ 2 / Real.log 2)
  refine ⟨lilUpperBoundConst (Real.sqrt (2 ^ d)) * Real.sqrt (2 * max C₂ 1) + 1, ?_, ?_⟩
  · linarith [mul_nonneg (lilUpperBoundConst_pos (Real.sqrt_nonneg ((2 : ℝ) ^ d))).le
      (Real.sqrt_nonneg (2 * max C₂ 1))]
  · intro u hu
    obtain ⟨h3, huB, _⟩ := (inBEClass_iff ψ ε u).mp hu
    exact ae_limsup_main_on_unitCubeRd_aux hψ hA (by positivity : 0 ≤ C₁)
      (h3.of_le (by norm_num)) huB
      (fun n x _ hy_lo hy_hi ↦
        abs_u_sub_integral_sub_dyadicMartingaleT_le hu hψ hε hA n x hy_lo hy_hi)
      (fun n x ↦ dyadicQuadVarT_le hu hψ hε hA n x)

/-- **Unit-cube LIL core for $\mathcal{K}_{\psi,\eta}$ (Remark 1 on `unitCubeRd d`)**: there exists
a constant `C > 0` depending only on `d, A, A'` (independent of `u`) such that for every
`u ∈ K_{ψ, η}` and Lebesgue-a.e. `x ∈ [0, 1)^d`,
`limsup_{y → 0⁺} |u(x, y) - ∫_y^1 t Δ u(x, t) dt| / √(Ψ(y) log log Ψ(y)) ≤ C` in `EReal`. -/
theorem ae_limsup_main_on_unitCubeRd_of_inKClass {d : ℕ} {ψ η : ℝ → ℝ} {A A' : ℝ}
    (hψ : IsNonincreasingGauge ψ) (hA : HasIntegralAverageBound ψ A)
    (hK : HasKIntegralBound ψ η A') :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ, InKClass ψ η u →
      ∀ᵐ x ∂volume, x ∈ unitCubeRd d →
        Filter.limsup (fun y ↦
          ((|u (x, y) - ∫ t in y..1, t * laplacianHalfSpace u x t| /
            Real.sqrt (squareFunctionPsi ψ y *
              Real.log (Real.log (squareFunctionPsi ψ y))) : ℝ) : EReal)) (𝓝[>] 0) ≤
          (C : EReal) := by
  obtain ⟨hA_pos, _⟩ := (hasIntegralAverageBound_iff ψ A).mp hA
  obtain ⟨hA'_pos, _⟩ := (hasKIntegralBound_iff ψ η A').mp hK
  let C₁ : ℝ := 2 * (d : ℝ) * A + 2 * A * (2 * Real.sqrt d + 2 + 2 * A') + 2 * A
  let C₂ : ℝ := (2 * (2 * (d : ℝ) * A + 2 * A * (2 * Real.sqrt d + 2 + 2 * A'))) ^ 2 *
    (4 * A ^ 2 / Real.log 2)
  refine ⟨lilUpperBoundConst (Real.sqrt (2 ^ d)) * Real.sqrt (2 * max C₂ 1) + 1, ?_, ?_⟩
  · linarith [mul_nonneg (lilUpperBoundConst_pos (Real.sqrt_nonneg ((2 : ℝ) ^ d))).le
      (Real.sqrt_nonneg (2 * max C₂ 1))]
  · intro u hu
    obtain ⟨hu2, huB, _⟩ := (inKClass_iff ψ η u).mp hu
    exact ae_limsup_main_on_unitCubeRd_aux hψ hA (by positivity : 0 ≤ C₁)
      hu2 huB
      (fun n x _ hy_lo hy_hi ↦
        abs_u_sub_integral_sub_dyadicMartingaleT_le_of_inKClass hu hψ hA hK n x hy_lo hy_hi)
      (fun n x ↦ dyadicQuadVarT_le_of_inKClass hu hψ hA hK n x)

end Papers.arxiv_2605_20018

end
