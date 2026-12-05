module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae Won Yoon, Chul Woo Lee, Jae won Lee,
   "Intrinsic Finite-Step Characterizations of Discrete General Helices", arXiv:2609.00673,
   https://arxiv.org/abs/2609.00673. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00673.LinearSubspace
public import Papers.arxiv_2609_00673.PlanarBranch
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Turning-Angle Bounds, Torsion Realizability, Codimension, and Closing Obstruction

Formalization of the remaining results of Section 4.2 of `arXiv:2609.00673` under standard Lean
axioms: sharp turning-angle bounds and converse realizability, realizability of prescribed torsion
angles via an angular intersection, the smooth embedding and generic codimension $n - 3$ on the
helical parameter domain, edge-length independence of helicity, and the impossibility of closed
non-orthogonal discrete general helices.

## Main declarations

- `Papers.«arxiv-2609.00673».turningAngle_le_two_mul_of_phaseParametrization`,
  `Papers.«arxiv-2609.00673».turningAngle_le_two_mul_arccos_of_conservedFrameVec`,
  `Papers.«arxiv-2609.00673».turningAngle_le_two_mul_arccos_of_helicalDirection`,
  `Papers.«arxiv-2609.00673».exists_helix_of_turningAngle_and_alpha`,
  `Papers.«arxiv-2609.00673».phaseParametrization_const_lower_endpoint`,
  `Papers.«arxiv-2609.00673».branch_overlap_of_const_turningAngle_lower_endpoint`:
  sharp turning-angle bound $\theta_i \le 2\alpha$, converse realizability for every
  $\alpha \in [\frac{1}{2}\max_i\theta_i, \pi/2)$, and the lower-endpoint branch-overlap case.
- `Papers.«arxiv-2609.00673».exists_phaseParametrization_of_torsionAngle_iff`,
  `Papers.«arxiv-2609.00673».exists_helix_of_torsionAngle_iff`:
  realizability of prescribed torsion angles $\phi$ if and only if
  $\bigcap_i \{\psi \in \mathbb{R}/2\pi\mathbb{Z} :
    \cos((-1)^i\psi + \beta_i) > 0\} \neq \varnothing$.
- `Papers.«arxiv-2609.00673».helicalParamDomain`,
  `Papers.«arxiv-2609.00673».helicalParamMap`,
  `Papers.«arxiv-2609.00673».helicalParamInv`,
  `Papers.«arxiv-2609.00673».isOpen_helicalParamDomain`,
  `Papers.«arxiv-2609.00673».helicalParamDomain_nonempty`,
  `Papers.«arxiv-2609.00673».contDiff_helicalParamMap`,
  `Papers.«arxiv-2609.00673».helicalParamMap_injOn`,
  `Papers.«arxiv-2609.00673».contDiffAt_helicalParamInv`,
  `Papers.«arxiv-2609.00673».fderiv_helicalParamMap_injective`,
  `Papers.«arxiv-2609.00673».finrank_range_fderiv_helicalParamMap`,
  `Papers.«arxiv-2609.00673».codimension_range_fderiv_helicalParamMap`,
  `Papers.«arxiv-2609.00673».helicalParamMap_realizes_helix`:
  openness, nonemptiness, smoothness, injectivity with smooth inverse, immersion rank $n$,
  codimension $n - 3$, and helix realization on the generic helical parameter domain.
- `Papers.«arxiv-2609.00673».hasHelicalDirection_reedgePolygon`,
  `Papers.«arxiv-2609.00673».isDiscreteGeneralHelix_reedgePolygon`,
  `Papers.«arxiv-2609.00673».isNonOrthogonalDiscreteGeneralHelix_reedgePolygon`:
  edge-length independence of discrete general helicity under positive edge-length rescaling.
- `Papers.«arxiv-2609.00673».inner_endpoint_sub_start_pos`,
  `Papers.«arxiv-2609.00673».not_closed_of_isNonOrthogonalDiscreteGeneralHelix`:
  strictly positive net axis displacement and impossibility of closed non-orthogonal discrete
  general helices.

## Source correspondence

- Section 4.2 (`arXiv:2609.00673`):
  - `\label{cor:turning-bound}`:
    `turningAngle_le_two_mul_of_phaseParametrization`,
    `turningAngle_le_two_mul_arccos_of_conservedFrameVec`,
    `turningAngle_le_two_mul_arccos_of_helicalDirection`,
    `exists_helix_of_turningAngle_and_alpha`,
    `phaseParametrization_const_lower_endpoint`,
    `branch_overlap_of_const_turningAngle_lower_endpoint`
  - `\label{prop:torsion-realizability}`:
    `exists_phaseParametrization_of_torsionAngle_iff`,
    `exists_helix_of_torsionAngle_iff`
  - `\label{rem:codimension}`:
    `contDiff_torsionPhaseOffset`, `contDiff_linearSubspaceVecA`,
    `contDiff_linearSubspaceVecB`, `helicalParamDomain`, `helicalParamMap`, `helicalParamInv`,
    `isOpen_helicalParamDomain`, `helicalParamDomain_nonempty`, `contDiff_helicalParamMap`,
    `helicalParamInv_helicalParamMap`, `helicalParamMap_injOn`, `contDiffAt_helicalParamInv`,
    `fderiv_helicalParamMap_injective`, `finrank_range_fderiv_helicalParamMap`,
    `codimension_range_fderiv_helicalParamMap`, `helicalParamMap_realizes_helix`
  - `\label{rem:length-independence}`:
    `hasHelicalDirection_reedgePolygon`, `isDiscreteGeneralHelix_reedgePolygon`,
    `isNonOrthogonalDiscreteGeneralHelix_reedgePolygon`
  - `\label{rem:no-closed}`:
    `inner_endpoint_sub_start_pos`, `not_closed_of_isNonOrthogonalDiscreteGeneralHelix`

-/

@[expose] public section

open scoped EuclideanSpace Real RealInnerProductSpace

namespace Papers.arxiv_2609_00673

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section TurningAngleBound

private lemma cos_eq_one_iff_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    Real.cos x = 1 ↔ x = 0 := by
  constructor
  · intro hcos
    rcases le_or_gt 0 x with hnonneg | hneg
    · exact Real.injOn_cos ⟨hnonneg, by linarith [hx.2, Real.pi_pos]⟩
        ⟨le_rfl, Real.pi_pos.le⟩ (hcos.trans Real.cos_zero.symm)
    · have hmem : -x ∈ Set.Icc 0 π := ⟨neg_nonneg.mpr hneg.le, by linarith [hx.1, Real.pi_pos]⟩
      have h0 : -x = 0 := Real.injOn_cos hmem ⟨le_rfl, Real.pi_pos.le⟩
        (by rw [Real.cos_neg, hcos, Real.cos_zero])
      linarith
  · rintro rfl
    exact Real.cos_zero

private lemma standardFrame_isRightHanded :
    InnerProductGeometry.IsRightHandedFrame3
      (WithLp.toLp 2 ![1, 0, 0] : ℝ³)
      (WithLp.toLp 2 ![0, 1, 0] : ℝ³)
      (WithLp.toLp 2 ![0, 0, 1] : ℝ³) := by
  rw [InnerProductGeometry.isRightHandedFrame3_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsq : ‖(WithLp.toLp 2 ![1, 0, 0] : ℝ³)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0, 0] : ℝ³)]
  · have hsq : ‖(WithLp.toLp 2 ![0, 1, 0] : ℝ³)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 1, 0] : ℝ³)]
  · rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    norm_num [Fin.sum_univ_three, dotProduct]
  · ext k
    fin_cases k <;> simp [InnerProductGeometry.cross3_apply_zero,
      InnerProductGeometry.cross3_apply_one, InnerProductGeometry.cross3_apply_two]

/-- **Turning-angle range and sharpness (phase form)**: under `IsPhaseParametrization θ φ α ψ`
with $\theta_i \in (0, \pi)$, every turning angle satisfies $\theta_i \le 2\alpha$, with equality
if and only if $\psi_i = 0$. -/
theorem turningAngle_le_two_mul_of_phaseParametrization {n : ℕ}
    {θ : Fin (n - 1) → ℝ} (hθ : ∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π)
    {φ : Fin (n - 2) → ℝ} {α : ℝ} {ψ : Fin (n - 1) → ℝ}
    (hp : IsPhaseParametrization θ φ α ψ) (i : Fin (n - 1)) :
    θ i ≤ 2 * α ∧ (θ i = 2 * α ↔ ψ i = 0) := by
  have hα_pos : 0 < α := hp.1.1
  have hα_lt : α < π / 2 := hp.1.2
  have hα_mem : α ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [Real.pi_pos], hα_lt⟩
  have hθi_mem : θ i / 2 ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [(hθ i).1, Real.pi_pos], div_lt_div_of_pos_right (hθ i).2 two_pos⟩
  have htan_α_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
  have htan_le : Real.tan (θ i / 2) ≤ Real.tan α := by
    rw [hp.2.2.1 i]
    exact mul_le_of_le_one_right htan_α_pos.le (Real.cos_le_one (ψ i))
  have hhalf_le : θ i / 2 ≤ α :=
    (Real.strictMonoOn_tan.le_iff_le hθi_mem hα_mem).mp htan_le
  refine ⟨by linarith, ?_⟩
  have htan_iff : θ i = 2 * α ↔ Real.tan (θ i / 2) = Real.tan α := by
    constructor
    · intro heq
      rw [heq]
      ring_nf
    · intro heq
      have hhalf : θ i / 2 = α := Real.strictMonoOn_tan.injOn hθi_mem hα_mem heq
      linarith
  rw [htan_iff, hp.2.2.1 i]
  constructor
  · intro hmul
    have hcos : Real.cos (ψ i) = 1 :=
      mul_left_cancel₀ htan_α_pos.ne' (hmul.trans (mul_one (Real.tan α)).symm)
    exact (cos_eq_one_iff_of_mem_Ioo (hp.2.1 i)).mp hcos
  · intro hψ
    rw [hψ, Real.cos_zero, mul_one]

/-- **Turning-angle range and sharpness (conserved-vector form)**: for a Frenet polygonal curve
with unit direction $U$, positive constant $c > 0$, $\alpha = \arccos c$, and binormal coefficient
$y_i$ satisfying $Q_i(y) = c^{-1} U$, one has $\theta_i \le 2\alpha$, with equality if and only
if $y_i = 0$. -/
theorem turningAngle_le_two_mul_arccos_of_conservedFrameVec {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) {U : ℝ³} (hU : ‖U‖ = 1) {c : ℝ} (hc_pos : 0 < c)
    {y : Fin (n - 1) → ℝ} {i : Fin (n - 1)} (hy : conservedFrameVec P y i = c⁻¹ • U) :
    let α := Real.arccos c
    turningAngle P i ≤ 2 * α ∧ (turningAngle P i = 2 * α ↔ y i = 0) := by
  intro α
  have hq : 1 + halfTurningTan P i ^ 2 + y i ^ 2 = c⁻¹ ^ 2 := by
    rw [← norm_sq_conservedFrameVec hP y i, hy, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hc_pos, hU, mul_one]
  have hx_pos : 0 < halfTurningTan P i := halfTurningTan_pos hP i
  have hcinv_gt : 1 < c⁻¹ ^ 2 := by nlinarith [sq_pos_of_pos hx_pos, sq_nonneg (y i)]
  have hc_lt_one : c < 1 := by
    have hc_inv_gt_one : 1 < c⁻¹ := by nlinarith [inv_pos.mpr hc_pos]
    exact (one_lt_inv₀ hc_pos).mp hc_inv_gt_one
  have hα_pos : 0 < α := Real.arccos_pos.mpr hc_lt_one
  have hα_lt : α < π / 2 := Real.arccos_lt_pi_div_two.mpr hc_pos
  have hα_mem : α ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [Real.pi_pos], hα_lt⟩
  have hθ_mem := turningAngle_mem_Ioo hP i
  have hhalf_mem : turningAngle P i / 2 ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [hθ_mem.1, Real.pi_pos], div_lt_div_of_pos_right hθ_mem.2 two_pos⟩
  have hcos_α : Real.cos α = c := Real.cos_arccos (by linarith) hc_lt_one.le
  have hsin_sq : Real.sin α ^ 2 = 1 - c ^ 2 := by
    have htrig := Real.sin_sq_add_cos_sq α
    rw [hcos_α] at htrig
    linarith
  have htan_sq : Real.tan α ^ 2 = c⁻¹ ^ 2 - 1 := by
    rw [Real.tan_eq_sin_div_cos, div_pow, hsin_sq, hcos_α]
    field_simp [hc_pos.ne']
  have hsum_sq : halfTurningTan P i ^ 2 + y i ^ 2 = Real.tan α ^ 2 := by linarith
  have htan_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
  have htan_le : halfTurningTan P i ≤ Real.tan α := by
    have hsq_le : halfTurningTan P i ^ 2 ≤ Real.tan α ^ 2 := by nlinarith [sq_nonneg (y i)]
    nlinarith
  have hhalf_le : turningAngle P i / 2 ≤ α := by
    change Real.tan (turningAngle P i / 2) ≤ Real.tan α at htan_le
    exact (Real.strictMonoOn_tan.le_iff_le hhalf_mem hα_mem).mp htan_le
  refine ⟨by linarith, ?_⟩
  have heq_tan : turningAngle P i = 2 * α ↔ halfTurningTan P i = Real.tan α := by
    constructor
    · intro h
      rw [halfTurningTan_def, h]
      ring_nf
    · intro h
      change Real.tan (turningAngle P i / 2) = Real.tan α at h
      have hh : turningAngle P i / 2 = α := Real.strictMonoOn_tan.injOn hhalf_mem hα_mem h
      linarith
  rw [heq_tan]
  constructor
  · intro h
    have hy_sq : y i ^ 2 = 0 := by nlinarith [h]
    exact sq_eq_zero_iff.mp hy_sq
  · intro hy0
    have hsq : halfTurningTan P i ^ 2 = Real.tan α ^ 2 := by rw [hy0] at hsum_sq; linarith
    nlinarith

/-- **Turning-angle range and sharpness (helical-direction form)**: for a Frenet polygonal curve
with $n \ge 2$ and positive oriented helical direction $(U, c)$ with $\alpha = \arccos c$ and
$y_i = c^{-1} \langle U, B_i \rangle$, every turning angle satisfies $\theta_i \le 2\alpha$, with
equality if and only if $y_i = 0$. -/
theorem turningAngle_le_two_mul_arccos_of_helicalDirection {n : ℕ} (hn : 2 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) {U : ℝ³} (hU : ‖U‖ = 1) {c : ℝ}
    (hc_pos : 0 < c) (hc : ∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = c) (i : Fin (n - 1)) :
    let y : Fin (n - 1) → ℝ := fun m => c⁻¹ * ⟪U, discreteBinormal P m⟫
    let α := Real.arccos c
    turningAngle P i ≤ 2 * α ∧ (turningAngle P i = 2 * α ↔ y i = 0) := by
  intro y α
  have hconst := (helicalDirection_eq_smul_conservedVector hn hP hc_pos.ne' hc).1
  exact turningAngle_le_two_mul_arccos_of_conservedFrameVec hP hU hc_pos (hconst i)

/-- **Converse turning-angle realizability (`\label{cor:turning-bound}`)**: for $n \ge 3$, given
arbitrary turning angles $\theta_i \in (0, \pi)$ and any
$\alpha \in [\frac{1}{2}\max_i \theta_i, \pi/2)$, there exist nonvanishing torsion angles
$\phi_j \in (-\pi, \pi] \setminus \{0\}$, phases $\psi_i$, a Frenet polygonal curve $P$, and a
unit vector $U$ realizing $(\theta, \phi)$ as a non-orthogonal discrete general helix with
$\langle T_k, U \rangle = \cos\alpha$. -/
theorem exists_helix_of_turningAngle_and_alpha {n : ℕ} (hn : 3 ≤ n)
    {θ : Fin (n - 1) → ℝ} (hθ : ∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π)
    {α : ℝ}
    (hα : α ∈ Set.Ico ((1 / 2) * Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ θ) (π / 2)) :
    ∃ (φ : Fin (n - 2) → ℝ) (ψ : Fin (n - 1) → ℝ),
      (∀ j : Fin (n - 2), φ j ∈ Set.Ioc (-π) π ∧ φ j ≠ 0) ∧
      IsPhaseParametrization θ φ α ψ ∧
      ∃ (P : Fin (n + 1) → ℝ³) (U : ℝ³),
        IsFrenetPolygonalCurve P ∧ turningAngle P = θ ∧ torsionAngle P = φ ∧
        IsNonOrthogonalDiscreteGeneralHelix P ∧
        ‖U‖ = 1 ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = Real.cos α := by
  have hn1 : 0 < n - 1 := by omega
  have h0_le : θ ⟨0, hn1⟩ ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ θ :=
    Finset.le_sup' θ (Finset.mem_univ ⟨0, hn1⟩)
  have hα_pos : 0 < α := by linarith [(hθ ⟨0, hn1⟩).1, hα.1]
  have hα_lt : α < π / 2 := hα.2
  have hα_mem : α ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [Real.pi_pos], hα_lt⟩
  have htan_α_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
  have hratio : ∀ i : Fin (n - 1),
      0 < Real.tan (θ i / 2) / Real.tan α ∧ Real.tan (θ i / 2) / Real.tan α ≤ 1 := by
    intro i
    have hi_le : θ i ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ θ :=
      Finset.le_sup' θ (Finset.mem_univ i)
    have hhalf_le : θ i / 2 ≤ α := by linarith [hα.1]
    have hθi_mem : θ i / 2 ∈ Set.Ioo (-(π / 2)) (π / 2) :=
      ⟨by linarith [(hθ i).1, Real.pi_pos], div_lt_div_of_pos_right (hθ i).2 two_pos⟩
    have htan_pos : 0 < Real.tan (θ i / 2) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos (hθ i).1)
        (div_lt_div_of_pos_right (hθ i).2 two_pos)
    have htan_le : Real.tan (θ i / 2) ≤ Real.tan α :=
      (Real.strictMonoOn_tan.le_iff_le hθi_mem hα_mem).mpr hhalf_le
    exact ⟨div_pos htan_pos htan_α_pos, (div_le_one htan_α_pos).mpr htan_le⟩
  let ψ : Fin (n - 1) → ℝ := fun i => Real.arccos (Real.tan (θ i / 2) / Real.tan α)
  have hψ_bounds : ∀ i : Fin (n - 1), 0 ≤ ψ i ∧ ψ i < π / 2 := fun i =>
    ⟨Real.arccos_nonneg _, Real.arccos_lt_pi_div_two.mpr (hratio i).1⟩
  have hψ_mem : ∀ i : Fin (n - 1), ψ i ∈ Set.Ioo (-(π / 2)) (π / 2) := fun i =>
    ⟨by linarith [(hψ_bounds i).1, Real.pi_pos], (hψ_bounds i).2⟩
  have hcos_ψ : ∀ i : Fin (n - 1), Real.tan (θ i / 2) = Real.tan α * Real.cos (ψ i) := by
    intro i
    have hcos := Real.cos_arccos (by linarith [(hratio i).1]) (hratio i).2
    change Real.cos (ψ i) = Real.tan (θ i / 2) / Real.tan α at hcos
    rw [hcos, mul_div_cancel₀ _ htan_α_pos.ne']
  let φ : Fin (n - 2) → ℝ := fun j => π - ψ (prevFrameIdx j) - ψ (currFrameIdx j)
  have hφ_bounds : ∀ j : Fin (n - 2), φ j ∈ Set.Ioc (-π) π ∧ φ j ≠ 0 := by
    intro j
    have hp := hψ_bounds (prevFrameIdx j)
    have hc := hψ_bounds (currFrameIdx j)
    have hpos : 0 < φ j := by dsimp [φ]; linarith
    have hle : φ j ≤ π := by dsimp [φ]; linarith
    exact ⟨⟨by linarith [Real.pi_pos], hle⟩, hpos.ne'⟩
  have hparam : IsPhaseParametrization θ φ α ψ :=
    ⟨⟨hα_pos, hα_lt⟩, hψ_mem, hcos_ψ, fun _ => rfl⟩
  let T₁ : ℝ³ := WithLp.toLp 2 ![1, 0, 0]
  let N₁ : ℝ³ := WithLp.toLp 2 ![0, 1, 0]
  let B₁ : ℝ³ := WithLp.toLp 2 ![0, 0, 1]
  let P := reconstructPolygon 0 (fun _ => 1) T₁ N₁ B₁ θ φ
  obtain ⟨hP, -, -, hturn, htor, -, -, -⟩ :=
    exists_polygon_of_frenetData (by omega) 0 (fun _ => one_pos) standardFrame_isRightHanded
      hθ (fun j => (hφ_bounds j).1)
  let y : Fin (n - 1) → ℝ := fun i => Real.tan α * Real.sin (ψ i)
  have hy_compat : IsCompatibleBinormalCoeffs P y := by
    rw [isCompatibleBinormalCoeffs_def]
    intro j
    have hcos_φ : Real.cos (torsionAngle P j) =
        -Real.cos (ψ (prevFrameIdx j) + ψ (currFrameIdx j)) := by
      rw [htor]
      dsimp [φ]
      rw [show π - ψ (prevFrameIdx j) - ψ (currFrameIdx j) =
        π - (ψ (prevFrameIdx j) + ψ (currFrameIdx j)) by ring, Real.cos_pi_sub]
    have hsin_φ : Real.sin (torsionAngle P j) =
        Real.sin (ψ (prevFrameIdx j) + ψ (currFrameIdx j)) := by
      rw [htor]
      dsimp [φ]
      rw [show π - ψ (prevFrameIdx j) - ψ (currFrameIdx j) =
        π - (ψ (prevFrameIdx j) + ψ (currFrameIdx j)) by ring, Real.sin_pi_sub]
    have hx_prev : halfTurningTan P (prevFrameIdx j) =
        Real.tan α * Real.cos (ψ (prevFrameIdx j)) := by
      rw [halfTurningTan_def, hturn, hcos_ψ]
    have hx_curr : halfTurningTan P (currFrameIdx j) =
        Real.tan α * Real.cos (ψ (currFrameIdx j)) := by
      rw [halfTurningTan_def, hturn, hcos_ψ]
    rw [hx_prev, hx_curr, hcos_φ, hsin_φ]
    dsimp [y]
    have hsc := Real.sin_sq_add_cos_sq (ψ (currFrameIdx j))
    rw [Real.cos_add, Real.sin_add]
    refine ⟨?_, ?_⟩
    · linear_combination Real.tan α * Real.cos (ψ (prevFrameIdx j)) * hsc
    · linear_combination -Real.tan α * Real.sin (ψ (prevFrameIdx j)) * hsc
  obtain ⟨Q, hQ⟩ :=
    (isCompatibleBinormalCoeffs_iff_const_conservedFrameVec (by omega) hP y).mp hy_compat
  have hnorm_Q_sq : ‖Q‖ ^ 2 = (Real.cos α)⁻¹ ^ 2 := by
    let i0 : Fin (n - 1) := ⟨0, hn1⟩
    rw [← hQ i0, norm_sq_conservedFrameVec hP y i0, halfTurningTan_def, hturn, hcos_ψ i0]
    dsimp [y]
    have hsc1 : Real.sin (ψ i0) ^ 2 + Real.cos (ψ i0) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hsc2 : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    have hcos_α_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos_α_pos.ne']
    linear_combination Real.sin α ^ 2 * hsc1 + hsc2
  have hcos_α_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
  have hnorm_Q : ‖Q‖ = (Real.cos α)⁻¹ := by
    have hinv_pos : 0 < (Real.cos α)⁻¹ := inv_pos.mpr hcos_α_pos
    nlinarith [norm_nonneg Q]
  have hQinv : ‖Q‖⁻¹ = Real.cos α := by rw [hnorm_Q, inv_inv]
  obtain ⟨hUnorm, -, hT⟩ := hasHelicalDirection_normalized_conservedVector (by omega) hP hQ
  have hT' : ∀ k : Fin n, ⟪unitEdgeTangent P k, ‖Q‖⁻¹ • Q⟫ = Real.cos α :=
    fun k => (hT k).trans hQinv
  refine ⟨φ, ψ, hφ_bounds, hparam, P, ‖Q‖⁻¹ • Q, hP, hturn, htor,
    ⟨‖Q‖⁻¹ • Q, hUnorm, Real.cos α, hcos_α_pos.ne', hT'⟩, hUnorm, hT'⟩

/-- **Lower-endpoint all-equal case (phase form)**: when all turning angles equal $\theta_0$ and
$\alpha = \theta_0 / 2$, every phase parametrization has $\psi_i = 0$ for all $i$, forcing
$\phi_j = \pi$ for all $j$. -/
theorem phaseParametrization_const_lower_endpoint {n : ℕ}
    {θ : Fin (n - 1) → ℝ} {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 π)
    (hθ : ∀ i : Fin (n - 1), θ i = θ₀)
    {φ : Fin (n - 2) → ℝ} (hφ : ∀ j : Fin (n - 2), φ j ∈ Set.Ioc (-π) π)
    {ψ : Fin (n - 1) → ℝ}
    (hp : IsPhaseParametrization θ φ (θ₀ / 2) ψ) :
    (∀ i : Fin (n - 1), ψ i = 0) ∧ (∀ j : Fin (n - 2), φ j = π) := by
  have hθ_mem : ∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π := fun i => (hθ i).symm ▸ hθ₀
  have hψ0 : ∀ i : Fin (n - 1), ψ i = 0 := fun i =>
    (turningAngle_le_two_mul_of_phaseParametrization hθ_mem hp i).2.mp
      (by rw [hθ i]; ring)
  refine ⟨hψ0, fun j => ?_⟩
  have hang := hp.2.2.2 j
  rw [hψ0 (prevFrameIdx j), hψ0 (currFrameIdx j), sub_zero, sub_zero] at hang
  rw [← Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr (hφ j), hang, Real.Angle.toReal_pi]

/-- **Lower-endpoint all-equal case (polygon & branch-overlap form)**: when all turning angles of
a Frenet polygonal curve equal $\theta_0$ ($n \ge 3$) and a phase parametrization attains the lower
endpoint $\alpha = \theta_0 / 2$, every phase vanishes, every torsion angle equals $\pi$, and the
curve lies on the alternating planar overlap locus characterized by `branch_overlap_iff`. -/
theorem branch_overlap_of_const_turningAngle_lower_endpoint {n : ℕ} (hn : 3 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) {θ₀ : ℝ}
    (hθ : ∀ i : Fin (n - 1), turningAngle P i = θ₀)
    {ψ : Fin (n - 1) → ℝ}
    (hp : IsPhaseParametrization (turningAngle P) (torsionAngle P) (θ₀ / 2) ψ) :
    (∀ i : Fin (n - 1), ψ i = 0) ∧
      (∀ j : Fin (n - 2), torsionAngle P j = π) ∧
      ((∃ U₀ : ℝ³, ‖U₀‖ = 1 ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U₀⟫ = 0) ∧
        IsNonOrthogonalDiscreteGeneralHelix P) ∧
      (∀ k : Fin n, unitEdgeTangent P k =
        if Even k.1 then unitEdgeTangent P ⟨0, by omega⟩
        else unitEdgeTangent P ⟨1, by omega⟩) ∧
      (Set.range (unitEdgeTangent P)).ncard = 2 := by
  have hθ₀ : θ₀ ∈ Set.Ioo 0 π := by
    rw [← hθ ⟨0, by omega⟩]
    exact turningAngle_mem_Ioo hP ⟨0, by omega⟩
  obtain ⟨hψ0, hpi⟩ :=
    phaseParametrization_const_lower_endpoint hθ₀ hθ (torsionAngle_mem_Ioc P) hp
  have hnon : IsNonOrthogonalDiscreteGeneralHelix P :=
    (isNonOrthogonalDiscreteGeneralHelix_iff_exists_phaseParametrization hn hP).mpr ⟨_, _, hp⟩
  have hover :=
    (branch_overlap_iff_isNonOrthogonal_and_all_torsionAngle_eq_pi hn hP).mpr ⟨hnon, hpi⟩
  have hb := branch_overlap_iff hn hP
  exact ⟨hψ0, hpi, hover, hb.2.2.1.mp hover, hb.2.2.2.mp hover⟩

end TurningAngleBound

section TorsionRealizability

private lemma angle_zsmul_coe :
    ∀ (k : ℕ) (x : ℝ), (((-1 : ℝ) ^ k * x : ℝ) : Real.Angle) = ((-1 : ℤ) ^ k) • (x : Real.Angle)
  | 0, x => by simp
  | k + 1, x => by
    rw [show (-1 : ℝ) ^ (k + 1) * x = -((-1 : ℝ) ^ k * x) by ring, Real.Angle.coe_neg,
      angle_zsmul_coe k x, pow_succ, mul_neg_one, neg_zsmul]

private lemma mem_Ioo_pi_div_two_of_cos_pos {x : ℝ} (habs : |x| ≤ π) (hcos : 0 < Real.cos x) :
    x ∈ Set.Ioo (-(π / 2)) (π / 2) := by
  rcases abs_le.mp habs with ⟨hm, hp⟩
  by_contra hnot
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
  rcases hnot with h1 | h2
  · have hcn : Real.cos x ≤ 0 := by
      have : Real.cos (-x) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
      simpa [Real.cos_neg] using this
    linarith
  · have hcn : Real.cos x ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le h2 (by linarith [Real.pi_pos])
    linarith

/-- **Realizability of prescribed torsion angles (`\label{prop:torsion-realizability}`, phase
form)**: for $n \ge 3$ and any torsion angles $\phi : \mathrm{Fin}(n - 2) \to \mathbb{R}$, there
exist turning angles $\theta_i \in (0, \pi)$ admitting a phase parametrization with $\phi$ if and
only if $\bigcap_{i} \{\psi \in \mathbb{R}/2\pi\mathbb{Z} : \cos((-1)^i \psi + \beta_i) > 0\}$
is nonempty. -/
theorem exists_phaseParametrization_of_torsionAngle_iff {n : ℕ} (hn : 3 ≤ n)
    (φ : Fin (n - 2) → ℝ) :
    (∃ θ : Fin (n - 1) → ℝ,
        (∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π) ∧
        ∃ α ψ, IsPhaseParametrization θ φ α ψ) ↔
      (⋂ i : Fin (n - 1),
        {ψ : Real.Angle |
          0 < Real.Angle.cos
            (((-1 : ℤ) ^ i.1) • ψ + (torsionPhaseOffset φ i : Real.Angle))}).Nonempty := by
  have hn1 : 0 < n - 1 := by omega
  constructor
  · rintro ⟨θ, -, α, ψ, hp⟩
    refine ⟨(ψ ⟨0, hn1⟩ : Real.Angle), Set.mem_iInter.mpr fun i => ?_⟩
    change 0 < Real.Angle.cos
      (((-1 : ℤ) ^ i.1) • (ψ ⟨0, hn1⟩ : Real.Angle) + (torsionPhaseOffset φ i : Real.Angle))
    rw [← angle_zsmul_coe, ← Real.Angle.coe_add,
      ← phase_eq_angle_alt_add_offset hn1 hp.2.2.2 i, Real.Angle.cos_coe]
    exact Real.cos_pos_of_mem_Ioo (hp.2.1 i)
  · rintro ⟨ψ₀, hψ₀⟩
    have hcos_pos : ∀ i : Fin (n - 1),
        0 < Real.Angle.cos (((-1 : ℤ) ^ i.1) • ψ₀ + (torsionPhaseOffset φ i : Real.Angle)) :=
      fun i => Set.mem_iInter.mp hψ₀ i
    let a : Fin (n - 1) → Real.Angle :=
      fun i => ((-1 : ℤ) ^ i.1) • ψ₀ + (torsionPhaseOffset φ i : Real.Angle)
    let ψ : Fin (n - 1) → ℝ := fun i => (a i).toReal
    have hψ_mem : ∀ i : Fin (n - 1), ψ i ∈ Set.Ioo (-(π / 2)) (π / 2) := fun i => by
      refine mem_Ioo_pi_div_two_of_cos_pos (Real.Angle.abs_toReal_le_pi (a i)) ?_
      rw [← Real.Angle.cos_coe, show (ψ i : Real.Angle) = a i from Real.Angle.coe_toReal (a i)]
      exact hcos_pos i
    have hcos_ψ_pos : ∀ i : Fin (n - 1), 0 < Real.cos (ψ i) := fun i =>
      Real.cos_pos_of_mem_Ioo (hψ_mem i)
    let θ : Fin (n - 1) → ℝ := fun i => 2 * Real.arctan (Real.cos (ψ i))
    have hθ_mem : ∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π := fun i =>
      ⟨mul_pos two_pos (Real.arctan_pos.mpr (hcos_ψ_pos i)),
        by linarith [Real.arctan_lt_pi_div_two (Real.cos (ψ i))]⟩
    have hα_mem : π / 4 ∈ Set.Ioo 0 (π / 2) :=
      ⟨div_pos Real.pi_pos (by norm_num), by linarith [Real.pi_pos]⟩
    have htan_eq : ∀ i : Fin (n - 1),
        Real.tan (θ i / 2) = Real.tan (π / 4) * Real.cos (ψ i) := fun i => by
      dsimp [θ]
      rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan, Real.tan_pi_div_four, one_mul]
    have hφ_eq : ∀ j : Fin (n - 2),
        (φ j : Real.Angle) = ((π - ψ (prevFrameIdx j) - ψ (currFrameIdx j) : ℝ) : Real.Angle) := by
      intro j
      have hp_ang : (ψ (prevFrameIdx j) : Real.Angle) = a (prevFrameIdx j) :=
        Real.Angle.coe_toReal _
      have hc_ang : (ψ (currFrameIdx j) : Real.Angle) = a (currFrameIdx j) :=
        Real.Angle.coe_toReal _
      rw [Real.Angle.coe_sub, Real.Angle.coe_sub, hp_ang, hc_ang]
      dsimp only [a]
      have hsucc := congrArg ((↑) : ℝ → Real.Angle) (torsionPhaseOffset_succ φ j)
      simp only [Real.Angle.coe_sub] at hsucc
      rw [hsucc]
      have hzpow : ((-1 : ℤ) ^ (currFrameIdx j).1) • ψ₀ =
          -(((-1 : ℤ) ^ (prevFrameIdx j).1) • ψ₀) := by
        rw [currFrameIdx_val, prevFrameIdx_val, pow_succ, mul_neg_one, neg_zsmul]
      rw [hzpow]
      abel
    exact ⟨θ, hθ_mem, π / 4, ψ, hα_mem, hψ_mem, htan_eq, hφ_eq⟩

/-- **Realizability of prescribed torsion angles (`\label{prop:torsion-realizability}`, polygon
form)**: for $n \ge 3$ and torsion angles $\phi_j \in (-\pi, \pi]$, there exist turning angles
$\theta_i \in (0, \pi)$ and a Frenet polygonal curve $P$ with turning angles $\theta$ and torsion
angles $\phi$ that is a non-orthogonal discrete general helix if and only if
$\bigcap_{i} \{\psi \in \mathbb{R}/2\pi\mathbb{Z} : \cos((-1)^i \psi + \beta_i) > 0\}$
is nonempty. -/
theorem exists_helix_of_torsionAngle_iff {n : ℕ} (hn : 3 ≤ n)
    {φ : Fin (n - 2) → ℝ} (hφ : ∀ j : Fin (n - 2), φ j ∈ Set.Ioc (-π) π) :
    (∃ θ : Fin (n - 1) → ℝ,
        (∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π) ∧
        ∃ P : Fin (n + 1) → ℝ³,
          IsFrenetPolygonalCurve P ∧ turningAngle P = θ ∧ torsionAngle P = φ ∧
            IsNonOrthogonalDiscreteGeneralHelix P) ↔
      (⋂ i : Fin (n - 1),
        {ψ : Real.Angle |
          0 < Real.Angle.cos
            (((-1 : ℤ) ^ i.1) • ψ + (torsionPhaseOffset φ i : Real.Angle))}).Nonempty := by
  have hequiv :
      (∃ θ : Fin (n - 1) → ℝ,
          (∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π) ∧
          ∃ P : Fin (n + 1) → ℝ³,
            IsFrenetPolygonalCurve P ∧ turningAngle P = θ ∧ torsionAngle P = φ ∧
              IsNonOrthogonalDiscreteGeneralHelix P) ↔
        (∃ θ : Fin (n - 1) → ℝ,
          (∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π) ∧
          ∃ α ψ, IsPhaseParametrization θ φ α ψ) :=
    exists_congr fun _ => and_congr_right fun hθ =>
      exists_frenet_helix_iff_exists_phaseParametrization hn hθ hφ
  exact hequiv.trans (exists_phaseParametrization_of_torsionAngle_iff hn φ)

end TorsionRealizability

section GenericCodimension

private lemma contDiff_torsionPhaseOffset_aux {n : ℕ} :
    ∀ (m : ℕ) (hm : m < n - 1),
      ContDiff ℝ ⊤ (fun φ : Fin (n - 2) → ℝ => torsionPhaseOffset φ ⟨m, hm⟩)
  | 0, hm => by
    have hfun : (fun φ : Fin (n - 2) → ℝ => torsionPhaseOffset φ ⟨0, hm⟩) = fun _ => 0 := by
      ext φ
      exact torsionPhaseOffset_zero hm φ
    rw [hfun]
    exact contDiff_const
  | m + 1, hm => by
    have hm0 : m < n - 1 := Nat.lt_of_succ_lt hm
    let j : Fin (n - 2) := ⟨m, by omega⟩
    have hfun : (fun φ : Fin (n - 2) → ℝ => torsionPhaseOffset φ ⟨m + 1, hm⟩) =
        fun φ => π - φ j - torsionPhaseOffset φ ⟨m, hm0⟩ := by
      ext φ
      exact torsionPhaseOffset_succ φ j
    rw [hfun]
    exact (contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin (n - 2) => ℝ) j)).sub
      (contDiff_torsionPhaseOffset_aux m hm0)

/-- For every index $i$, the recursive torsion phase offset $\phi \mapsto \beta_i(\phi)$ is
smooth ($C^\infty$). -/
theorem contDiff_torsionPhaseOffset {n : ℕ} (i : Fin (n - 1)) :
    ContDiff ℝ ⊤ (fun φ : Fin (n - 2) → ℝ => torsionPhaseOffset φ i) := by
  simpa using contDiff_torsionPhaseOffset_aux i.1 i.2

/-- For every index $i$, $\phi \mapsto a_i(\phi) = \cos(\beta_i(\phi))$ is smooth ($C^\infty$). -/
theorem contDiff_linearSubspaceVecA {n : ℕ} (i : Fin (n - 1)) :
    ContDiff ℝ ⊤ (fun φ : Fin (n - 2) → ℝ => linearSubspaceVecA φ i) := by
  have hfun : (fun φ : Fin (n - 2) → ℝ => linearSubspaceVecA φ i) =
      fun φ => Real.cos (torsionPhaseOffset φ i) := by
    ext φ
    exact linearSubspaceVecA_def φ i
  rw [hfun]
  exact Real.contDiff_cos.comp (contDiff_torsionPhaseOffset i)

/-- For every index $i$, $\phi \mapsto b_i(\phi) = -(-1)^i \sin(\beta_i(\phi))$ is smooth
($C^\infty$). -/
theorem contDiff_linearSubspaceVecB {n : ℕ} (i : Fin (n - 1)) :
    ContDiff ℝ ⊤ (fun φ : Fin (n - 2) → ℝ => linearSubspaceVecB φ i) := by
  have hfun : (fun φ : Fin (n - 2) → ℝ => linearSubspaceVecB φ i) =
      fun φ => -(-1 : ℝ) ^ i.1 * Real.sin (torsionPhaseOffset φ i) := by
    ext φ
    exact linearSubspaceVecB_def φ i
  rw [hfun]
  exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_torsionPhaseOffset i))

/-- The open parameter domain
$\mathcal{D} = \{(\phi, u, v) \in ((-\pi, 0) \cup (0, \pi))^{n-2} \times \mathbb{R}^2 :
  u > 0,\, u a_i(\phi) + v b_i(\phi) > 0\}$. -/
def helicalParamDomain (n : ℕ) : Set ((Fin (n - 2) → ℝ) × ℝ × ℝ) :=
  {p | (∀ j : Fin (n - 2), p.1 j ∈ Set.Ioo (-π) 0 ∪ Set.Ioo 0 π) ∧
    0 < p.2.1 ∧
    ∀ i : Fin (n - 1),
      0 < p.2.1 * linearSubspaceVecA p.1 i + p.2.2 * linearSubspaceVecB p.1 i}

/-- Definitional unfolding of `helicalParamDomain`. -/
lemma helicalParamDomain_def (n : ℕ) :
    helicalParamDomain n =
      {p : (Fin (n - 2) → ℝ) × ℝ × ℝ |
        (∀ j : Fin (n - 2), p.1 j ∈ Set.Ioo (-π) 0 ∪ Set.Ioo 0 π) ∧
        0 < p.2.1 ∧
        ∀ i : Fin (n - 1),
          0 < p.2.1 * linearSubspaceVecA p.1 i + p.2.2 * linearSubspaceVecB p.1 i} :=
  rfl

/-- Membership characterization for `helicalParamDomain`. -/
lemma mem_helicalParamDomain_iff {n : ℕ} (p : (Fin (n - 2) → ℝ) × ℝ × ℝ) :
    p ∈ helicalParamDomain n ↔
      (∀ j : Fin (n - 2), p.1 j ∈ Set.Ioo (-π) 0 ∪ Set.Ioo 0 π) ∧
      0 < p.2.1 ∧
      ∀ i : Fin (n - 1),
        0 < p.2.1 * linearSubspaceVecA p.1 i + p.2.2 * linearSubspaceVecB p.1 i :=
  Iff.rfl

/-- The smooth parametrization map $\Xi : \mathcal{D} \to \mathbb{R}^{2n-3}$ sending
$(\phi, u, v) \mapsto (2\arctan(u a_i(\phi) + v b_i(\phi)), \phi)$. -/
noncomputable def helicalParamMap (n : ℕ) :
    (Fin (n - 2) → ℝ) × ℝ × ℝ → (Fin (n - 1) → ℝ) × (Fin (n - 2) → ℝ) :=
  fun p =>
    (fun i =>
        2 * Real.arctan (p.2.1 * linearSubspaceVecA p.1 i + p.2.2 * linearSubspaceVecB p.1 i),
     p.1)

/-- Definitional unfolding of `helicalParamMap`. -/
lemma helicalParamMap_def (n : ℕ) (p : (Fin (n - 2) → ℝ) × ℝ × ℝ) :
    helicalParamMap n p =
      (fun i =>
          2 * Real.arctan (p.2.1 * linearSubspaceVecA p.1 i + p.2.2 * linearSubspaceVecB p.1 i),
       p.1) :=
  rfl

/-- Explicit left-inverse map on the image of `helicalParamMap` for $n \ge 3$:
$(\theta, \phi) \mapsto
  (\phi, \tan(\theta_0/2), (\tan(\theta_1/2) - \tan(\theta_0/2) a_1(\phi)) / b_1(\phi))$. -/
noncomputable def helicalParamInv (n : ℕ) :
    (Fin (n - 1) → ℝ) × (Fin (n - 2) → ℝ) → (Fin (n - 2) → ℝ) × ℝ × ℝ :=
  fun q =>
    if h : 1 < n - 1 then
      let u := Real.tan (q.1 ⟨0, Nat.zero_lt_of_lt h⟩ / 2)
      let x₁ := Real.tan (q.1 ⟨1, h⟩ / 2)
      (q.2, u, (x₁ - u * linearSubspaceVecA q.2 ⟨1, h⟩) / linearSubspaceVecB q.2 ⟨1, h⟩)
    else
      (q.2, 0, 0)

/-- Definitional unfolding of `helicalParamInv`. -/
lemma helicalParamInv_def (n : ℕ) (q : (Fin (n - 1) → ℝ) × (Fin (n - 2) → ℝ)) :
    helicalParamInv n q =
      if h : 1 < n - 1 then
        let u := Real.tan (q.1 ⟨0, Nat.zero_lt_of_lt h⟩ / 2)
        let x₁ := Real.tan (q.1 ⟨1, h⟩ / 2)
        (q.2, u, (x₁ - u * linearSubspaceVecA q.2 ⟨1, h⟩) / linearSubspaceVecB q.2 ⟨1, h⟩)
      else
        (q.2, 0, 0) :=
  rfl

/-- Explicit formula for `helicalParamInv` when $n \ge 3$. -/
lemma helicalParamInv_eq_of_le {n : ℕ} (hn : 3 ≤ n)
    (q : (Fin (n - 1) → ℝ) × (Fin (n - 2) → ℝ)) :
    helicalParamInv n q =
      (q.2, Real.tan (q.1 ⟨0, by omega⟩ / 2),
        (Real.tan (q.1 ⟨1, by omega⟩ / 2) -
            Real.tan (q.1 ⟨0, by omega⟩ / 2) * linearSubspaceVecA q.2 ⟨1, by omega⟩) /
          linearSubspaceVecB q.2 ⟨1, by omega⟩) := by
  have h : 1 < n - 1 := by omega
  simp [helicalParamInv, h]

private lemma contDiff_helicalCoord {n : ℕ} (i : Fin (n - 1)) :
    ContDiff ℝ ⊤ (fun p : (Fin (n - 2) → ℝ) × ℝ × ℝ =>
      p.2.1 * linearSubspaceVecA p.1 i + p.2.2 * linearSubspaceVecB p.1 i) :=
  ((contDiff_fst.comp contDiff_snd).mul ((contDiff_linearSubspaceVecA i).comp contDiff_fst)).add
    ((contDiff_snd.comp contDiff_snd).mul ((contDiff_linearSubspaceVecB i).comp contDiff_fst))

/-- The generic helical parameter domain `helicalParamDomain n` is open. -/
theorem isOpen_helicalParamDomain (n : ℕ) : IsOpen (helicalParamDomain n) := by
  have hset : helicalParamDomain n =
      (⋂ j : Fin (n - 2),
        (fun p : (Fin (n - 2) → ℝ) × ℝ × ℝ => p.1 j) ⁻¹' (Set.Ioo (-π) 0 ∪ Set.Ioo 0 π)) ∩
      ((fun p : (Fin (n - 2) → ℝ) × ℝ × ℝ => p.2.1) ⁻¹' Set.Ioi 0) ∩
      (⋂ i : Fin (n - 1),
        (fun p : (Fin (n - 2) → ℝ) × ℝ × ℝ =>
          p.2.1 * linearSubspaceVecA p.1 i + p.2.2 * linearSubspaceVecB p.1 i) ⁻¹' Set.Ioi 0) := by
    ext p
    simp [mem_helicalParamDomain_iff, Set.mem_iInter, and_assoc]
  rw [hset]
  refine ((isOpen_iInter_of_finite fun j => ?_).inter ?_).inter
    (isOpen_iInter_of_finite fun i => ?_)
  · exact (isOpen_Ioo.union isOpen_Ioo).preimage ((continuous_apply j).comp continuous_fst)
  · exact isOpen_Ioi.preimage (continuous_fst.comp continuous_snd)
  · exact isOpen_Ioi.preimage (contDiff_helicalCoord i).continuous

private lemma torsionPhaseOffset_pi_div_two {n : ℕ} :
    ∀ (m : ℕ) (hm : m < n - 1),
      torsionPhaseOffset (fun _ : Fin (n - 2) => π / 2) ⟨m, hm⟩ =
        if Even m then 0 else π / 2
  | 0, hm => by simp [torsionPhaseOffset_zero hm]
  | m + 1, hm => by
    have hm0 : m < n - 1 := Nat.lt_of_succ_lt hm
    let j : Fin (n - 2) := ⟨m, by omega⟩
    have hsucc : torsionPhaseOffset (fun _ : Fin (n - 2) => π / 2) ⟨m + 1, hm⟩ =
        π - π / 2 - torsionPhaseOffset (fun _ : Fin (n - 2) => π / 2) ⟨m, hm0⟩ :=
      torsionPhaseOffset_succ (fun _ => π / 2) j
    rw [hsucc, torsionPhaseOffset_pi_div_two m hm0]
    by_cases hev : Even m
    · have hev1 : ¬ Even (m + 1) := Nat.even_add_one.not.mpr (not_not.mpr hev)
      rw [ite_eq_left_iff.mpr (fun h => absurd hev h),
        ite_eq_right_iff.mpr (fun h => absurd h hev1)]
      ring
    · have hev1 : Even (m + 1) := Nat.even_add_one.mpr hev
      rw [ite_eq_right_iff.mpr (fun h => absurd h hev),
        ite_eq_left_iff.mpr (fun h => absurd hev1 h)]
      ring

/-- The generic helical parameter domain `helicalParamDomain n` is nonempty for all $n$, witnessed
by constant quarter-turn torsion angles $\phi_j = \pi/2$ and $(u, v) = (1, 1)$. -/
theorem helicalParamDomain_nonempty (n : ℕ) : (helicalParamDomain n).Nonempty := by
  refine ⟨(fun _ => π / 2, 1, 1), fun _ => Or.inr ⟨half_pos Real.pi_pos, by linarith [Real.pi_pos]⟩,
    one_pos, fun i => ?_⟩
  rw [linearSubspaceVecA_def, linearSubspaceVecB_def, torsionPhaseOffset_pi_div_two i.1 i.2]
  by_cases hev : Even i.1
  · rw [ite_eq_left_iff.mpr (fun h => absurd hev h)]
    simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hev),
      (Nat.not_even_iff_odd.mp hev).neg_one_pow]
    simp

/-- The helical parametrization map `helicalParamMap n` is smooth ($C^\infty$) everywhere. -/
theorem contDiff_helicalParamMap (n : ℕ) : ContDiff ℝ ⊤ (helicalParamMap n) := by
  rw [funext (helicalParamMap_def n)]
  refine ContDiff.prodMk (contDiff_pi' fun i => ?_) contDiff_fst
  exact contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_helicalCoord i))

private lemma linearSubspaceVecB_one_eq_sin {n : ℕ} (hn : 3 ≤ n) (φ : Fin (n - 2) → ℝ) :
    linearSubspaceVecB φ ⟨1, by omega⟩ = Real.sin (φ ⟨0, by omega⟩) := by
  let j0 : Fin (n - 2) := ⟨0, by omega⟩
  have hj_curr : currFrameIdx j0 = ⟨1, by omega⟩ := rfl
  have hj_prev : prevFrameIdx j0 = ⟨0, by omega⟩ := rfl
  rw [linearSubspaceVecB_def, ← hj_curr, torsionPhaseOffset_succ φ j0, hj_prev,
    torsionPhaseOffset_zero (by omega), sub_zero, Real.sin_pi_sub, currFrameIdx_val]
  dsimp only [j0]
  simp

private lemma sin_ne_zero_of_mem_Ioo_union {x : ℝ} (hx : x ∈ Set.Ioo (-π) 0 ∪ Set.Ioo 0 π) :
    Real.sin x ≠ 0 := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hpos : 0 < Real.sin (-x) := Real.sin_pos_of_mem_Ioo ⟨neg_pos.mpr h2, by linarith⟩
    rw [Real.sin_neg] at hpos
    linarith
  · exact (Real.sin_pos_of_mem_Ioo ⟨h1, h2⟩).ne'

/-- On `helicalParamDomain n` for $n \ge 3$, `helicalParamInv n` recovers every point $p$ from
`helicalParamMap n p`. -/
theorem helicalParamInv_helicalParamMap {n : ℕ} (hn : 3 ≤ n)
    {p : (Fin (n - 2) → ℝ) × ℝ × ℝ} (hp : p ∈ helicalParamDomain n) :
    helicalParamInv n (helicalParamMap n p) = p := by
  rcases p with ⟨φ, u, v⟩
  rw [mem_helicalParamDomain_iff] at hp
  rcases hp with ⟨hφ, -, -⟩
  rw [helicalParamInv_eq_of_le hn]
  dsimp only [helicalParamMap]
  have hx0 : (helicalParamMap n (φ, u, v)).1 ⟨0, by omega⟩ / 2 = Real.arctan u := by
    dsimp [helicalParamMap]
    rw [mul_div_cancel_left₀ _ two_ne_zero, linearSubspaceVecA_zero (by omega),
      linearSubspaceVecB_zero (by omega), mul_one, mul_zero, add_zero]
  have hx1 : (helicalParamMap n (φ, u, v)).1 ⟨1, by omega⟩ / 2 =
      Real.arctan (u * linearSubspaceVecA φ ⟨1, by omega⟩ +
        v * linearSubspaceVecB φ ⟨1, by omega⟩) := by
    dsimp [helicalParamMap]
    rw [mul_div_cancel_left₀ _ two_ne_zero]
  change (φ, Real.tan ((helicalParamMap n (φ, u, v)).1 ⟨0, by omega⟩ / 2),
      (Real.tan ((helicalParamMap n (φ, u, v)).1 ⟨1, by omega⟩ / 2) -
          Real.tan ((helicalParamMap n (φ, u, v)).1 ⟨0, by omega⟩ / 2) *
            linearSubspaceVecA φ ⟨1, by omega⟩) /
        linearSubspaceVecB φ ⟨1, by omega⟩) = (φ, u, v)
  rw [hx0, hx1, Real.tan_arctan, Real.tan_arctan]
  have hb1 : linearSubspaceVecB φ ⟨1, by omega⟩ ≠ 0 := by
    rw [linearSubspaceVecB_one_eq_sin hn]
    exact sin_ne_zero_of_mem_Ioo_union (hφ ⟨0, by omega⟩)
  ext <;> simp [hb1]

/-- For $n \ge 3$, `helicalParamMap n` is injective on `helicalParamDomain n`. -/
theorem helicalParamMap_injOn {n : ℕ} (hn : 3 ≤ n) :
    Set.InjOn (helicalParamMap n) (helicalParamDomain n) := by
  intro p₁ hp₁ p₂ hp₂ heq
  have h := congrArg (helicalParamInv n) heq
  rwa [helicalParamInv_helicalParamMap hn hp₁, helicalParamInv_helicalParamMap hn hp₂] at h

/-- For $n \ge 3$, the explicit inverse `helicalParamInv n` is smooth ($C^\infty$) at
`helicalParamMap n p` for every $p \in \mathcal{D}$. -/
theorem contDiffAt_helicalParamInv {n : ℕ} (hn : 3 ≤ n)
    {p : (Fin (n - 2) → ℝ) × ℝ × ℝ} (hp : p ∈ helicalParamDomain n) :
    ContDiffAt ℝ ⊤ (helicalParamInv n) (helicalParamMap n p) := by
  have hfun : helicalParamInv n = fun q : (Fin (n - 1) → ℝ) × (Fin (n - 2) → ℝ) =>
      (q.2, Real.tan (q.1 ⟨0, by omega⟩ / 2),
        (Real.tan (q.1 ⟨1, by omega⟩ / 2) -
            Real.tan (q.1 ⟨0, by omega⟩ / 2) * linearSubspaceVecA q.2 ⟨1, by omega⟩) /
          linearSubspaceVecB q.2 ⟨1, by omega⟩) := by
    funext q
    exact helicalParamInv_eq_of_le hn q
  rw [hfun]
  let q0 := helicalParamMap n p
  have hu_cd : ContDiffAt ℝ ⊤ (fun q : (Fin (n - 1) → ℝ) × (Fin (n - 2) → ℝ) =>
      Real.tan (q.1 ⟨0, by omega⟩ / 2)) q0 := by
    have hcos0 : Real.cos (q0.1 ⟨0, by omega⟩ / 2) ≠ 0 := by
      have heq : q0.1 ⟨0, by omega⟩ / 2 =
          Real.arctan (p.2.1 * linearSubspaceVecA p.1 ⟨0, by omega⟩ +
            p.2.2 * linearSubspaceVecB p.1 ⟨0, by omega⟩) := by
        dsimp [q0, helicalParamMap]
        rw [mul_div_cancel_left₀ _ two_ne_zero]
      rw [heq]
      exact (Real.cos_arctan_pos _).ne'
    have htan0 : ContDiffAt ℝ ⊤ Real.tan (q0.1 ⟨0, by omega⟩ / 2) :=
      Real.contDiffAt_tan.mpr hcos0
    have harg0 : ContDiff ℝ ⊤ (fun q : (Fin (n - 1) → ℝ) × (Fin (n - 2) → ℝ) =>
        q.1 ⟨0, by omega⟩ / 2) :=
      ((contDiff_apply ℝ (fun _ : Fin (n - 1) => ℝ) ⟨0, by omega⟩).comp contDiff_fst).div_const 2
    exact ContDiffAt.fun_comp (g := Real.tan) q0 htan0 harg0.contDiffAt
  have hx1_cd : ContDiffAt ℝ ⊤ (fun q : (Fin (n - 1) → ℝ) × (Fin (n - 2) → ℝ) =>
      Real.tan (q.1 ⟨1, by omega⟩ / 2)) q0 := by
    have hcos1 : Real.cos (q0.1 ⟨1, by omega⟩ / 2) ≠ 0 := by
      have heq : q0.1 ⟨1, by omega⟩ / 2 =
          Real.arctan (p.2.1 * linearSubspaceVecA p.1 ⟨1, by omega⟩ +
            p.2.2 * linearSubspaceVecB p.1 ⟨1, by omega⟩) := by
        dsimp [q0, helicalParamMap]
        rw [mul_div_cancel_left₀ _ two_ne_zero]
      rw [heq]
      exact (Real.cos_arctan_pos _).ne'
    have htan1 : ContDiffAt ℝ ⊤ Real.tan (q0.1 ⟨1, by omega⟩ / 2) :=
      Real.contDiffAt_tan.mpr hcos1
    have harg1 : ContDiff ℝ ⊤ (fun q : (Fin (n - 1) → ℝ) × (Fin (n - 2) → ℝ) =>
        q.1 ⟨1, by omega⟩ / 2) :=
      ((contDiff_apply ℝ (fun _ : Fin (n - 1) => ℝ) ⟨1, by omega⟩).comp contDiff_fst).div_const 2
    exact ContDiffAt.fun_comp (g := Real.tan) q0 htan1 harg1.contDiffAt
  have ha1_cd : ContDiffAt ℝ ⊤ (fun q : (Fin (n - 1) → ℝ) × (Fin (n - 2) → ℝ) =>
      linearSubspaceVecA q.2 ⟨1, by omega⟩) q0 :=
    ((contDiff_linearSubspaceVecA ⟨1, by omega⟩).comp contDiff_snd).contDiffAt
  have hb1_cd : ContDiffAt ℝ ⊤ (fun q : (Fin (n - 1) → ℝ) × (Fin (n - 2) → ℝ) =>
      linearSubspaceVecB q.2 ⟨1, by omega⟩) q0 :=
    ((contDiff_linearSubspaceVecB ⟨1, by omega⟩).comp contDiff_snd).contDiffAt
  have hb1_ne : linearSubspaceVecB q0.2 ⟨1, by omega⟩ ≠ 0 := by
    have hq2 : q0.2 = p.1 := rfl
    rw [hq2, linearSubspaceVecB_one_eq_sin hn]
    exact sin_ne_zero_of_mem_Ioo_union ((mem_helicalParamDomain_iff p).mp hp |>.1 ⟨0, by omega⟩)
  exact contDiff_snd.contDiffAt.prodMk
    (hu_cd.prodMk ((hx1_cd.sub (hu_cd.mul ha1_cd)).div hb1_cd hb1_ne))

/-- For $n \ge 3$ and $p \in \mathcal{D}$, the Fréchet derivative of `helicalParamMap n` at $p$
is injective (i.e., `helicalParamMap n` is a smooth immersion on `helicalParamDomain n`). -/
theorem fderiv_helicalParamMap_injective {n : ℕ} (hn : 3 ≤ n)
    {p : (Fin (n - 2) → ℝ) × ℝ × ℝ} (hp : p ∈ helicalParamDomain n) :
    Function.Injective (fderiv ℝ (helicalParamMap n) p) := by
  have hev : (fun p' => helicalParamInv n (helicalParamMap n p')) =ᶠ[nhds p] (fun p' => p') := by
    filter_upwards [(isOpen_helicalParamDomain n).mem_nhds hp] with p' hp'
    exact helicalParamInv_helicalParamMap hn hp'
  have hf : DifferentiableAt ℝ (helicalParamMap n) p :=
    (contDiff_helicalParamMap n).contDiffAt.differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (helicalParamInv n) (helicalParamMap n p) :=
    (contDiffAt_helicalParamInv hn hp).differentiableAt (by simp)
  have hcomp : (fderiv ℝ (helicalParamInv n) (helicalParamMap n p)).comp
      (fderiv ℝ (helicalParamMap n) p) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp p hg hf]
    change fderiv ℝ (fun p' => helicalParamInv n (helicalParamMap n p')) p =
      ContinuousLinearMap.id ℝ _
    rw [hev.fderiv_eq, fderiv_fun_id]
  intro v₁ v₂ hv
  have h1 := congrArg (fun L => L v₁) hcomp
  have h2 := congrArg (fun L => L v₂) hcomp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  rw [← h1, ← h2, hv]

/-- For $n \ge 3$ and $p \in \mathcal{D}$, the tangent image of `helicalParamMap n` at $p$ has
dimension $n$. -/
theorem finrank_range_fderiv_helicalParamMap {n : ℕ} (hn : 3 ≤ n)
    {p : (Fin (n - 2) → ℝ) × ℝ × ℝ} (hp : p ∈ helicalParamDomain n) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (helicalParamMap n) p).toLinearMap) = n := by
  have hinj : Function.Injective (fderiv ℝ (helicalParamMap n) p).toLinearMap :=
    fderiv_helicalParamMap_injective hn hp
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_fin_fun, Module.finrank_self]
  omega

/-- **Generic codimension (`\label{rem:codimension}`)**: for $n \ge 3$ and $p \in \mathcal{D}$,
the codimension of the $n$-dimensional tangent space of `helicalParamMap n` inside the
$(2n - 3)$-dimensional Frenet-angle space equals $n - 3$. -/
theorem codimension_range_fderiv_helicalParamMap {n : ℕ} (hn : 3 ≤ n)
    {p : (Fin (n - 2) → ℝ) × ℝ × ℝ} (hp : p ∈ helicalParamDomain n) :
    Module.finrank ℝ ((Fin (n - 1) → ℝ) × (Fin (n - 2) → ℝ)) -
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (helicalParamMap n) p).toLinearMap) = n - 3 := by
  rw [finrank_range_fderiv_helicalParamMap hn hp, Module.finrank_prod, Module.finrank_fin_fun,
    Module.finrank_fin_fun]
  omega

/-- Every point $p \in \mathcal{D}$ maps under `helicalParamMap n` ($n \ge 3$) to valid Frenet
data $(\theta, \phi)$ realized by a non-orthogonal discrete general helix. -/
theorem helicalParamMap_realizes_helix {n : ℕ} (hn : 3 ≤ n)
    {p : (Fin (n - 2) → ℝ) × ℝ × ℝ} (hp : p ∈ helicalParamDomain n) :
    let θ := (helicalParamMap n p).1
    let φ := (helicalParamMap n p).2
    (∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π) ∧
      (∀ j : Fin (n - 2), φ j ∈ Set.Ioc (-π) π ∧ φ j ≠ 0) ∧
      ∃ P : Fin (n + 1) → ℝ³,
        IsFrenetPolygonalCurve P ∧ turningAngle P = θ ∧ torsionAngle P = φ ∧
          IsNonOrthogonalDiscreteGeneralHelix P := by
  intro θ φ
  rcases (mem_helicalParamDomain_iff p).mp hp with ⟨hφ_dom, -, hx_pos⟩
  have hθ_mem : ∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π := fun i => by
    have hlt := Real.arctan_lt_pi_div_two
      (p.2.1 * linearSubspaceVecA p.1 i + p.2.2 * linearSubspaceVecB p.1 i)
    dsimp [θ, helicalParamMap]
    exact ⟨mul_pos two_pos (Real.arctan_pos.mpr (hx_pos i)), by linarith⟩
  have hφ_mem : ∀ j : Fin (n - 2), φ j ∈ Set.Ioc (-π) π ∧ φ j ≠ 0 := fun j => by
    dsimp [φ, helicalParamMap]
    rcases hφ_dom j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨h1, by linarith [Real.pi_pos]⟩, h2.ne⟩
    · exact ⟨⟨by linarith [Real.pi_pos], h2.le⟩, h1.ne'⟩
  have hspan : (fun i => Real.tan (θ i / 2)) ∈
      Submodule.span ℝ {linearSubspaceVecA φ, linearSubspaceVecB φ} := by
    rw [Submodule.mem_span_pair]
    refine ⟨p.2.1, p.2.2, ?_⟩
    ext i
    dsimp [θ, φ, helicalParamMap]
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]
  exact ⟨hθ_mem, hφ_mem,
    (exists_frenet_helix_iff_mem_span_linearSubspace hn hθ_mem (fun j => (hφ_mem j).1)).mpr hspan⟩

end GenericCodimension

section EdgeLengthIndependenceAndNoClosed

/-- **Edge-length independence (helical direction)**: rescaling a polygon with nonzero edges by
positive edge lengths preserves every helical direction $U$. -/
theorem hasHelicalDirection_reedgePolygon {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : HasNonzeroEdges P) {ℓ : Fin n → ℝ} (hℓ : ∀ k : Fin n, 0 < ℓ k) (U : ℝ³) :
    HasHelicalDirection (reedgePolygon P ℓ) U ↔ HasHelicalDirection P U := by
  simp only [hasHelicalDirection_def, unitEdgeTangent_reedgePolygon hP hℓ]

/-- **Edge-length independence (discrete general helix)**: rescaling a polygon with nonzero edges
by positive edge lengths preserves `IsDiscreteGeneralHelix`. -/
theorem isDiscreteGeneralHelix_reedgePolygon {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : HasNonzeroEdges P) {ℓ : Fin n → ℝ} (hℓ : ∀ k : Fin n, 0 < ℓ k) :
    IsDiscreteGeneralHelix (reedgePolygon P ℓ) ↔ IsDiscreteGeneralHelix P := by
  simp only [isDiscreteGeneralHelix_def, hasHelicalDirection_reedgePolygon hP hℓ]

/-- **Edge-length independence (non-orthogonal discrete general helix)**: rescaling a polygon with
nonzero edges by positive edge lengths preserves `IsNonOrthogonalDiscreteGeneralHelix`. -/
theorem isNonOrthogonalDiscreteGeneralHelix_reedgePolygon {n : ℕ} {P : Fin (n + 1) → ℝ³}
    (hP : HasNonzeroEdges P) {ℓ : Fin n → ℝ} (hℓ : ∀ k : Fin n, 0 < ℓ k) :
    IsNonOrthogonalDiscreteGeneralHelix (reedgePolygon P ℓ) ↔
      IsNonOrthogonalDiscreteGeneralHelix P := by
  simp only [isNonOrthogonalDiscreteGeneralHelix_def, unitEdgeTangent_reedgePolygon hP hℓ]

private lemma vertex_sub_start_eq_sum {n : ℕ} (P : Fin (n + 1) → ℝ³) :
    ∀ (m : ℕ) (hm : m ≤ n),
      P ⟨m, Nat.lt_succ_of_le hm⟩ - P 0 =
        ∑ k : Fin m, edgeVec P ⟨k.1, Nat.lt_of_lt_of_le k.isLt hm⟩
  | 0, _ => by simp
  | m + 1, hm => by
    have hm0 : m ≤ n := Nat.le_of_succ_le hm
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc]
    rw [← vertex_sub_start_eq_sum P m hm0]
    change P ⟨m + 1, Nat.lt_succ_of_le hm⟩ - P 0 =
      (P ⟨m, Nat.lt_succ_of_le hm0⟩ - P 0) +
        edgeVec P (⟨m, hm⟩ : Fin n)
    rw [edgeVec_def]
    have h1 : (⟨m, hm⟩ : Fin n).succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
    have h2 : (⟨m, hm⟩ : Fin n).castSucc = ⟨m, Nat.lt_succ_of_le hm0⟩ := rfl
    rw [h1, h2]
    abel

/-- **Positive axial displacement (`\label{rem:no-closed}`)**: for $n > 0$ and a polygon $P$ with
nonzero edges having positive oriented helical direction $(U, c)$ ($c > 0$), the endpoint-to-start
displacement projects strictly positively onto $U$:
$\langle P_n - P_0, U \rangle = c \sum_k \ell_k > 0$. -/
theorem inner_endpoint_sub_start_pos {n : ℕ} (hn : 0 < n) {P : Fin (n + 1) → ℝ³}
    (hP : HasNonzeroEdges P) {U : ℝ³} {c : ℝ} (hc_pos : 0 < c)
    (hc : ∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = c) :
    ⟪P ⟨n, Nat.lt_succ_self n⟩ - P 0, U⟫ = c * ∑ k : Fin n, edgeLength P k ∧
      0 < ⟪P ⟨n, Nat.lt_succ_self n⟩ - P 0, U⟫ := by
  have hdisp : P ⟨n, Nat.lt_succ_self n⟩ - P 0 = ∑ k : Fin n, edgeVec P k := by
    simpa using vertex_sub_start_eq_sum P n le_rfl
  have hinner : ⟪P ⟨n, Nat.lt_succ_self n⟩ - P 0, U⟫ = c * ∑ k : Fin n, edgeLength P k := by
    rw [hdisp, sum_inner]
    calc ∑ k : Fin n, ⟪edgeVec P k, U⟫
        = ∑ k : Fin n, ⟪edgeLength P k • unitEdgeTangent P k, U⟫ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [edgeVec_eq_edgeLength_smul_unitEdgeTangent]
      _ = ∑ k : Fin n, edgeLength P k * c := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [real_inner_smul_left, hc k]
      _ = (∑ k : Fin n, edgeLength P k) * c := (Finset.sum_mul _ _ _).symm
      _ = c * ∑ k : Fin n, edgeLength P k := mul_comm _ _
  have hsum_pos : 0 < ∑ k : Fin n, edgeLength P k :=
    Finset.sum_pos (fun k _ => edgeLength_pos hP k) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact ⟨hinner, hinner ▸ mul_pos hc_pos hsum_pos⟩

/-- **No closed non-orthogonal helices (`\label{rem:no-closed}`)**: for $n > 0$, a polygonal curve
with nonzero edges that is a non-orthogonal discrete general helix cannot close ($P_n \neq P_0$). -/
theorem not_closed_of_isNonOrthogonalDiscreteGeneralHelix {n : ℕ} (hn : 0 < n)
    {P : Fin (n + 1) → ℝ³} (hP : HasNonzeroEdges P)
    (hhel : IsNonOrthogonalDiscreteGeneralHelix P) :
    P ⟨n, Nat.lt_succ_self n⟩ ≠ P 0 := by
  obtain ⟨U, -, c, hc_pos, hc⟩ :=
    exists_positive_helical_direction_of_isNonOrthogonalDiscreteGeneralHelix hhel
  have hpos := (inner_endpoint_sub_start_pos hn hP hc_pos hc).2
  intro hclosed
  rw [hclosed, sub_self, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

end EdgeLengthIndependenceAndNoClosed

end Papers.arxiv_2609_00673
