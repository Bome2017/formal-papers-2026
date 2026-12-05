module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zefeng Chen, Riccardo Demattè, Walter
   Boscheri, Stephen Millmore, "A Structure- and Pressure-Positivity-Preserving Semi-implicit
   IMEX Finite Volume Scheme for Ideal MHD at All Acoustic Mach and Alfvén Mach Numbers with
   Generic Equation of State", arXiv:2608.15837, https://arxiv.org/abs/2608.15837. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15837.Defs
public import Papers.arxiv_2608_15837.EOSAndWaves
public import Papers.arxiv_2608_15837.SchemeDefs
public import Papers.arxiv_2608_15837.PressureWellPosedness
public import Papers.arxiv_2608_15837.SemiImplicitSteps
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Global Pressure Positivity, Exact Energy Conservation, and Clipping Contrast (§3.5)

Formalization of the discrete pressure-positivity, strict positivity, energy-conservation, and
clipping-contrast results from §3.5 (`main.tex`, lines 1694–1858) of `arXiv:2608.15837`:

1. **Global discrete positivity bound (`thm:pos_global`, `eq:pos_global_bound`, lines 1695–1732)**:
   `pressure_global_min_bound_sharp`, `pressure_global_min_bound`, uniform-EOS and `Grid2D` /
   `IsAugmentedPressureEq` specializations (`pressureMatrix_global_min_bound`,
   `augmentedPressureEq_global_min_bound`).
2. **Case-1 discrepancy on the unconditional `M → ∞` limit (`main.tex`, lines 1705, 1731)**:
   - Counterexample `exists_unmodified_pressure_not_tendsto_pEps`: on a `2×2` periodic ideal-gas
     grid whose unmodified solution satisfies `p ≥ 2 > pEps = 1`, `min_i p_i = 2` identically for
     all `M > 0`, refuting the unconditional claim `min_i p_i → pEps`.
   - Sharp repairs: `pressure_min_eventually_ge_sub` (`liminf_{M→∞} min_i p_i ≥ pEps` holds
     unconditionally), `pressure_min_tendsto_pEps_of_eventually_floored` (convergence to `pEps`
     holds whenever the solution eventually floors), and `pressure_min_tendsto_pEps_of_sum_lt`
     (explicit threshold `∑ b < ∑ V(pEps)` guaranteeing flooring and `min_i p_i → pEps`).
3. **Strict positivity by choice of `M` (`cor:pos_strict`, `eq:pos_Mchoice`, lines 1734–1744)**:
   `pressure_strict_pos_of_slope_ge` and `pressureMatrix_strict_pos_of_slope_ge`.
4. **Exact discrete total-energy conservation (`thm:conservation`, `eq:Udef_VP`,
   `eq:energy_conservation`, lines 1760–1813)**: `isAugmentedPressureEq_iff_pressureMatrix`
   and global conservation `global_discrete_energy_conservation` /
   `global_discrete_energy_conservation_impermeable` for periodic and impermeable reflective walls.
5. **Contrast with a-posteriori clipping (`prop:pos_clip`, lines 1842–1857)** and **joint
   non-vacuity witnesses** on concrete `2×2` ideal-gas and nonlinear Redlich–Kwong systems.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
inside `namespace Papers.arxiv_2608_15837`.
-/

public section

namespace Papers.arxiv_2608_15837

open scoped Matrix Topology

/-! ## 1. Global Discrete Positivity Bound and Asymptotic Repairs (`thm:pos_global`) -/

section GlobalPositivityBound

private lemma mulVec_nonpos_at_argmin {ι : Type*} [Fintype ι] {T : Matrix ι ι ℝ}
    (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0) {p : ι → ℝ} {iStar : ι}
    (hmin : ∀ j, p iStar ≤ p j) :
    (T *ᵥ p) iStar ≤ 0 := by
  classical
  have hrow : ∑ j : ι, T iStar j = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hT1 iStar
  have heq : (T *ᵥ p) iStar = ∑ j : ι, T iStar j * (p j - p iStar) := by
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hrow, zero_mul, sub_zero]
  rw [heq]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  by_cases hj : j = iStar
  · subst hj; simp
  · exact mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos (Ne.symm hj))
      (sub_nonneg.mpr (hmin j))

/-- Sharp positive-part global discrete lower bound (`thm:pos_global`, `eq:pos_global_bound`):
`pEps - max 0 (max_i V_i(pEps) - b_min) / M ≤ min_i p_i` whenever `T` is a Z-matrix annihilating
the all-ones vector and `0 < M`. -/
theorem pressure_global_min_bound_sharp {ι : Type*} [Fintype ι] [Nonempty ι]
    {T : Matrix ι ι ℝ} (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (V : ι → ℝ → ℝ) {pEps M : ℝ} (hM : 0 < M) {b p : ι → ℝ}
    (hsol : pressureResidual V pEps M T b p = 0) :
    let bMin := Finset.univ.inf' Finset.univ_nonempty b
    let vpEpsMax := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ V i pEps)
    pEps - max 0 (vpEpsMax - bMin) / M ≤ Finset.univ.inf' Finset.univ_nonempty p := by
  intro bMin vpEpsMax
  obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty p
  have hmin : ∀ j, p iStar ≤ p j := fun j ↦ by
    rw [← hiStar]
    exact Finset.inf'_le p (Finset.mem_univ j)
  have hTp : (T *ᵥ p) iStar ≤ 0 := mulVec_nonpos_at_argmin hZ hT1 hmin
  have hres : vMod (V iStar) pEps M (p iStar) + (T *ᵥ p) iStar - b iStar = 0 := by
    have h := congrFun hsol iStar
    rw [pressureResidual_def] at h
    dsimp only at h
    exact h
  have hbStar : bMin ≤ b iStar := Finset.inf'_le b (Finset.mem_univ iStar)
  have hvMod : bMin ≤ vMod (V iStar) pEps M (p iStar) := by linarith
  by_cases hp : pEps ≤ p iStar
  · have hpos_div : 0 ≤ max 0 (vpEpsMax - bMin) / M := div_nonneg (le_max_left _ _) hM.le
    linarith [hiStar]
  · have hlt : p iStar < pEps := lt_of_not_ge hp
    rw [vMod_apply, ite_eq_right hp] at hvMod
    have hVp : V iStar pEps ≤ vpEpsMax :=
      Finset.le_sup' (fun i ↦ V i pEps) (Finset.mem_univ iStar)
    have hmul : M * (pEps - p iStar) ≤ max 0 (vpEpsMax - bMin) := by
      have h1 : M * (pEps - p iStar) ≤ vpEpsMax - bMin := by linarith
      exact h1.trans (le_max_right _ _)
    have hdiv : pEps - p iStar ≤ max 0 (vpEpsMax - bMin) / M :=
      (le_div_iff₀' hM).mpr hmul
    linarith [hiStar]

/-- Pointwise consequence of `pressure_global_min_bound_sharp` for every cell `i`. -/
theorem pressure_global_min_bound_sharp_forall {ι : Type*} [Fintype ι] [Nonempty ι]
    {T : Matrix ι ι ℝ} (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (V : ι → ℝ → ℝ) {pEps M : ℝ} (hM : 0 < M) {b p : ι → ℝ}
    (hsol : pressureResidual V pEps M T b p = 0) (i : ι) :
    let bMin := Finset.univ.inf' Finset.univ_nonempty b
    let vpEpsMax := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ V j pEps)
    pEps - max 0 (vpEpsMax - bMin) / M ≤ p i :=
  (pressure_global_min_bound_sharp hZ hT1 V hM hsol).trans (Finset.inf'_le p (Finset.mem_univ i))

/-- Global discrete positivity lower bound matching `eq:pos_global_bound` (`thm:pos_global`,
lines 1700–1703): `pEps - |b_min - max_i V_i(pEps)| / M ≤ min_i p_i`. -/
theorem pressure_global_min_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {T : Matrix ι ι ℝ} (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (V : ι → ℝ → ℝ) {pEps M : ℝ} (hM : 0 < M) {b p : ι → ℝ}
    (hsol : pressureResidual V pEps M T b p = 0) :
    let bMin := Finset.univ.inf' Finset.univ_nonempty b
    let vpEpsMax := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ V i pEps)
    pEps - |bMin - vpEpsMax| / M ≤ Finset.univ.inf' Finset.univ_nonempty p := by
  intro bMin vpEpsMax
  have hsharp := pressure_global_min_bound_sharp hZ hT1 V hM hsol
  have hle : max 0 (vpEpsMax - bMin) ≤ |bMin - vpEpsMax| := by
    refine max_le (abs_nonneg _) ?_
    rw [← neg_sub bMin vpEpsMax]
    exact neg_le_abs _
  have hdiv : max 0 (vpEpsMax - bMin) / M ≤ |bMin - vpEpsMax| / M :=
    div_le_div_of_nonneg_right hle hM.le
  linarith

/-- Uniform-EOS version of `thm:pos_global` (`eq:pos_global_bound`) when `V i = V₀` is independent
of cell index `i` (such as ideal gas). -/
theorem pressure_global_min_bound_uniform {ι : Type*} [Fintype ι] [Nonempty ι]
    {T : Matrix ι ι ℝ} (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (V₀ : ℝ → ℝ) {pEps M : ℝ} (hM : 0 < M) {b p : ι → ℝ}
    (hsol : pressureResidual (fun _ ↦ V₀) pEps M T b p = 0) :
    let bMin := Finset.univ.inf' Finset.univ_nonempty b
    pEps - |bMin - V₀ pEps| / M ≤ Finset.univ.inf' Finset.univ_nonempty p := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun _ : ι ↦ V₀ pEps) = V₀ pEps :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : ι ↦ V₀ pEps) Finset.univ_nonempty.choose_spec)
  have h := pressure_global_min_bound hZ hT1 (fun _ ↦ V₀) hM hsol
  simpa only [hsup] using h

/-- `Grid2D` specialization of the sharp positive-part positivity bound (`thm:pos_global`). -/
theorem pressureMatrix_global_min_bound_sharp (G : Grid2D) {wxFace wyFace : G.CellIdx → ℝ}
    (hwx : ∀ f, 0 ≤ wxFace f) (hwy : ∀ f, 0 ≤ wyFace f)
    (V : G.CellIdx → ℝ → ℝ) {pEps M : ℝ} (hM : 0 < M) {b p : G.CellIdx → ℝ}
    (hsol : pressureResidual V pEps M (pressureMatrix G wxFace wyFace) b p = 0) :
    let bMin := Finset.univ.inf' G.univ_cellIdx_nonempty b
    let vpEpsMax := Finset.univ.sup' G.univ_cellIdx_nonempty (fun c ↦ V c pEps)
    pEps - max 0 (vpEpsMax - bMin) / M ≤ Finset.univ.inf' G.univ_cellIdx_nonempty p :=
  have : Nonempty G.CellIdx := G.cellIdx_nonempty
  pressure_global_min_bound_sharp (pressureMatrix_isZMatrix hwx hwy)
    (pressureMatrix_mulVec_ones G wxFace wyFace) V hM hsol

/-- `Grid2D` specialization of `eq:pos_global_bound` (`thm:pos_global`, lines 1700–1703). -/
theorem pressureMatrix_global_min_bound (G : Grid2D) {wxFace wyFace : G.CellIdx → ℝ}
    (hwx : ∀ f, 0 ≤ wxFace f) (hwy : ∀ f, 0 ≤ wyFace f)
    (V : G.CellIdx → ℝ → ℝ) {pEps M : ℝ} (hM : 0 < M) {b p : G.CellIdx → ℝ}
    (hsol : pressureResidual V pEps M (pressureMatrix G wxFace wyFace) b p = 0) :
    let bMin := Finset.univ.inf' G.univ_cellIdx_nonempty b
    let vpEpsMax := Finset.univ.sup' G.univ_cellIdx_nonempty (fun c ↦ V c pEps)
    pEps - |bMin - vpEpsMax| / M ≤ Finset.univ.inf' G.univ_cellIdx_nonempty p :=
  have : Nonempty G.CellIdx := G.cellIdx_nonempty
  pressure_global_min_bound (pressureMatrix_isZMatrix hwx hwy)
    (pressureMatrix_mulVec_ones G wxFace wyFace) V hM hsol

/-- Matrix-residual equivalence for the fully discrete augmented pressure wave system
`IsAugmentedPressureEq` (`eq:fd_pressurefirst`, `eq:fd_pressuresecond`). -/
theorem isAugmentedPressureEq_iff_pressureMatrix (G : Grid2D) (V : G.CellIdx → ℝ → ℝ)
    (pEps M : ℝ) (hFaceX hFaceY kFaceX kFaceY rhs p : G.CellIdx → ℝ) :
    IsAugmentedPressureEq G V pEps M hFaceX hFaceY kFaceX kFaceY rhs p ↔
      pressureResidual V pEps M
        (pressureMatrix G (xFaceWeight G hFaceX kFaceX) (yFaceWeight G hFaceY kFaceY))
        rhs p = 0 := by
  rw [isAugmentedPressureEq_iff]
  constructor
  · intro h
    ext c
    have hc := h c
    have hT := pressureMatrix_mulVec_eq_neg_discreteLaplacian G hFaceX hFaceY kFaceX kFaceY p c
    rw [pressureResidual_def]
    dsimp only
    rw [hT]
    simp only [Pi.zero_apply]
    linarith
  · intro h c
    have hc := congrFun h c
    have hT := pressureMatrix_mulVec_eq_neg_discreteLaplacian G hFaceX hFaceY kFaceX kFaceY p c
    rw [pressureResidual_def] at hc
    dsimp only at hc
    rw [hT] at hc
    simp only [Pi.zero_apply] at hc
    linarith

/-- Global discrete pressure positivity bound applied directly to `IsAugmentedPressureEq`. -/
theorem augmentedPressureEq_global_min_bound (G : Grid2D) (V : G.CellIdx → ℝ → ℝ)
    {pEps M : ℝ} (hM : 0 < M) {hFaceX hFaceY kFaceX kFaceY rhs p : G.CellIdx → ℝ}
    (hhx : ∀ f, 0 ≤ hFaceX f) (hhy : ∀ f, 0 ≤ hFaceY f)
    (hkx : ∀ f, 0 ≤ kFaceX f) (hky : ∀ f, 0 ≤ kFaceY f)
    (hsol : IsAugmentedPressureEq G V pEps M hFaceX hFaceY kFaceX kFaceY rhs p) :
    let bMin := Finset.univ.inf' G.univ_cellIdx_nonempty rhs
    let vpEpsMax := Finset.univ.sup' G.univ_cellIdx_nonempty (fun c ↦ V c pEps)
    pEps - |bMin - vpEpsMax| / M ≤ Finset.univ.inf' G.univ_cellIdx_nonempty p :=
  pressureMatrix_global_min_bound G
    (fun f ↦ xFaceWeight_nonneg (hhx f) (hkx f))
    (fun f ↦ yFaceWeight_nonneg (hhy f) (hky f))
    V hM ((isAugmentedPressureEq_iff_pressureMatrix G V pEps M hFaceX hFaceY kFaceX kFaceY rhs p).mp
      hsol)

/-- **Case-1 counterexample (`thm:pos_global`, `main.tex:1705, 1731`)**: on a `2×2` periodic
ideal-gas grid whose unmodified system already admits the uniform solution `p ≡ 2 > 1 = pEps`,
the unique modified solution for every `M > 0` equals `2`, so `min_i p_i` does NOT tend to
`pEps = 1` as `M → ∞`. -/
theorem exists_unmodified_pressure_not_tendsto_pEps :
    ∃ (G : Grid2D) (V : G.CellIdx → ℝ → ℝ) (pEps α₀ : ℝ) (wx wy b : G.CellIdx → ℝ)
      (p : ℝ → G.CellIdx → ℝ),
      1 < G.Nx ∧ 1 < G.Ny ∧ 0 < pEps ∧ 0 < α₀ ∧
      (∀ f, 0 < wx f) ∧ (∀ f, 0 < wy f) ∧
      (∃ γ : ℝ, 1 < γ ∧ ∀ c q, V c q = q / (γ - 1)) ∧
      (∀ c, ContinuousOn (V c) (Set.Ici pEps)) ∧
      (∀ c, ∀ x ≥ pEps, ∀ y ≥ pEps, x ≤ y → α₀ * (y - x) ≤ V c y - V c x) ∧
      (∀ M > 0, (pressureMatrix G wx wy).PosSemidef ∧
        pressureResidual V pEps M (pressureMatrix G wx wy) b (p M) = 0 ∧
        ∀ q, pressureResidual V pEps M (pressureMatrix G wx wy) b q = 0 → q = p M) ∧
      (∀ M > 0, Finset.univ.inf' G.univ_cellIdx_nonempty (p M) = 2) ∧
      ¬ Filter.Tendsto (fun M ↦ Finset.univ.inf' G.univ_cellIdx_nonempty (p M))
        Filter.atTop (𝓝 pEps) := by
  let G : Grid2D :=
    { Nx := 2, Ny := 2, nx_pos := by norm_num, ny_pos := by norm_num,
      dx := 1, dy := 1, dt := 1, dx_pos := one_pos, dy_pos := one_pos, dt_pos := one_pos,
      bc := .periodic }
  let γ : ℝ := 5 / 3
  let V : G.CellIdx → ℝ → ℝ := fun _ q ↦ q / (γ - 1)
  let pEps : ℝ := 1
  let wx : G.CellIdx → ℝ := fun _ ↦ 2
  let wy : G.CellIdx → ℝ := fun _ ↦ 2
  let b : G.CellIdx → ℝ := fun _ ↦ 3
  let pConst : G.CellIdx → ℝ := fun _ ↦ 2
  let p : ℝ → G.CellIdx → ℝ := fun _ ↦ pConst
  have hT_psd : (pressureMatrix G wx wy).PosSemidef :=
    pressureMatrix_posSemidef (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hT2 : pressureMatrix G wx wy *ᵥ pConst = 0 := by
    have heq : pConst = (2 : ℝ) • (fun _ : G.CellIdx ↦ (1 : ℝ)) := by ext _; simp [pConst]
    rw [heq, Matrix.mulVec_smul, pressureMatrix_mulVec_ones, smul_zero]
  have hsol_const : ∀ M : ℝ, pressureResidual V pEps M (pressureMatrix G wx wy) b pConst = 0 := by
    intro M
    ext c
    have hTc : (pressureMatrix G wx wy *ᵥ pConst) c = 0 := congrFun hT2 c
    rw [pressureResidual_apply, hTc]
    norm_num [V, γ, pConst, pEps, b]
  have hVcont : ∀ c, ContinuousOn (V c) (Set.Ici pEps) := fun _ ↦ by
    dsimp [V, γ]; fun_prop
  have hVmono : ∀ c, ∀ x ≥ pEps, ∀ y ≥ pEps, x ≤ y →
      (3 / 2 : ℝ) * (y - x) ≤ V c y - V c x := fun _ x _ y _ _ ↦ by
    dsimp [V, γ]
    rw [show (5 / 3 - 1 : ℝ) = 2 / 3 by norm_num]
    linarith
  refine ⟨G, V, pEps, 3 / 2, wx, wy, b, p, by norm_num, by norm_num, one_pos, by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, ⟨γ, by norm_num, fun _ _ ↦ rfl⟩,
    hVcont, hVmono, fun M hM ↦ ?_, fun _ _ ↦ ?_, ?_⟩
  · refine ⟨hT_psd, hsol_const M, fun q hq ↦ ?_⟩
    obtain ⟨u, _, huniq⟩ := existsUnique_pressureSolution hM (by norm_num : (0 : ℝ) < 3 / 2)
      hVcont hVmono hT_psd b
    exact (huniq q hq).trans (huniq pConst (hsol_const M)).symm
  · exact le_antisymm
      (Finset.inf'_le pConst (G.univ_cellIdx_nonempty.choose_spec))
      (Finset.le_inf' G.univ_cellIdx_nonempty pConst fun _ _ ↦ le_rfl)
  · intro hlim
    have h2 : Filter.Tendsto (fun _ : ℝ ↦ (2 : ℝ)) Filter.atTop (𝓝 pEps) :=
      hlim.congr' (Filter.eventually_atTop.2 ⟨1, fun M _ ↦ by
        dsimp [p]
        exact le_antisymm
          (Finset.inf'_le pConst G.univ_cellIdx_nonempty.choose_spec)
          (Finset.le_inf' G.univ_cellIdx_nonempty pConst fun _ _ ↦ le_rfl)⟩)
    have h21 : (2 : ℝ) = pEps := tendsto_nhds_unique tendsto_const_nhds h2
    norm_num [pEps] at h21

/-- **Sharp repair (a) for `thm:pos_global` (`liminf ≥ pEps`)**: without assuming the solution
floors, for every `ε > 0` eventually `pEps - ε ≤ min_i p_i(M)` as `M → ∞`. -/
theorem pressure_min_eventually_ge_sub {ι : Type*} [Fintype ι] [Nonempty ι]
    {T : Matrix ι ι ℝ} (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (V : ι → ℝ → ℝ) (pEps : ℝ) (b : ι → ℝ) {p : ℝ → ι → ℝ}
    (hsol : ∀ᶠ M in Filter.atTop, 0 < M ∧ pressureResidual V pEps M T b (p M) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in Filter.atTop, pEps - ε ≤ Finset.univ.inf' Finset.univ_nonempty (p M) := by
  let bMin := Finset.univ.inf' Finset.univ_nonempty b
  let vpEpsMax := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ V i pEps)
  let M₀ : ℝ := (max 0 (vpEpsMax - bMin) + 1) / ε
  have hM₀_pos : 0 < M₀ := div_pos (by positivity) hε
  filter_upwards [hsol, Filter.eventually_ge_atTop M₀] with M ⟨hM, hres⟩ hge
  have hbound := pressure_global_min_bound_sharp hZ hT1 V hM hres
  have hdiv : max 0 (vpEpsMax - bMin) / M ≤ ε := by
    rw [div_le_iff₀ hM]
    have h1 : max 0 (vpEpsMax - bMin) ≤ M₀ * ε := by
      dsimp [M₀]
      rw [div_mul_cancel₀ _ hε.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_right hge hε.le
    nlinarith
  linarith

/-- **Sharp repair (b) for `thm:pos_global`**: whenever the solution eventually reaches or drops
below the floor (`∀ᶠ M, min_i p_i(M) ≤ pEps`), `min_i p_i(M) → pEps` as `M → ∞`. -/
theorem pressure_min_tendsto_pEps_of_eventually_floored {ι : Type*} [Fintype ι] [Nonempty ι]
    {T : Matrix ι ι ℝ} (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (V : ι → ℝ → ℝ) (pEps : ℝ) (b : ι → ℝ) {p : ℝ → ι → ℝ}
    (hsol : ∀ᶠ M in Filter.atTop, 0 < M ∧ pressureResidual V pEps M T b (p M) = 0)
    (hfloor : ∀ᶠ M in Filter.atTop, Finset.univ.inf' Finset.univ_nonempty (p M) ≤ pEps) :
    Filter.Tendsto (fun M ↦ Finset.univ.inf' Finset.univ_nonempty (p M))
      Filter.atTop (𝓝 pEps) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := (pressure_min_eventually_ge_sub hZ hT1 V pEps b hsol (half_pos hε)).and hfloor
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun M hMN ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := hN M hMN
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Energy-deficit criterion forcing pressure flooring: if `T` has zero column sums, each `V i` is
nondecreasing above `pEps`, and `∑ b_i < ∑ V_i(pEps)`, then any solution `p` satisfies
`min_i p_i < pEps`. -/
theorem pressure_min_lt_pEps_of_sum_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    {T : Matrix ι ι ℝ} (hcol : ∀ j, ∑ i : ι, T i j = 0)
    {V : ι → ℝ → ℝ} {pEps M : ℝ}
    (hV : ∀ i, ∀ q ≥ pEps, V i pEps ≤ V i q) {b p : ι → ℝ}
    (hsum_lt : ∑ i : ι, b i < ∑ i : ι, V i pEps)
    (hsol : pressureResidual V pEps M T b p = 0) :
    Finset.univ.inf' Finset.univ_nonempty p < pEps := by
  by_contra hnot
  have hge : ∀ i, pEps ≤ p i := fun i ↦
    (not_lt.mp hnot).trans (Finset.inf'_le p (Finset.mem_univ i))
  have hsum_T : ∑ i : ι, (T *ᵥ p) i = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.sum_mul, hcol j, zero_mul]
  have hsum_eq : ∑ i : ι, V i (p i) = ∑ i : ι, b i := by
    have hVsum : ∑ i : ι, (V i (p i) + (T *ᵥ p) i) = ∑ i : ι, b i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := congrFun hsol i
      rw [pressureResidual_apply, ite_eq_left (hge i)] at hi
      simp only [Pi.zero_apply] at hi
      linarith
    rw [Finset.sum_add_distrib, hsum_T, add_zero] at hVsum
    exact hVsum
  have hsum_le : ∑ i : ι, V i pEps ≤ ∑ i : ι, V i (p i) :=
    Finset.sum_le_sum fun i _ ↦ hV i (p i) (hge i)
  linarith

/-- Sufficient data-level repair of the `M → ∞` limit (`thm:pos_global`): when `T` has zero
column sums, `V` is nondecreasing above `pEps`, and `∑ b_i < ∑ V_i(pEps)`, then
`min_i p_i(M) → pEps` as `M → ∞`. -/
theorem pressure_min_tendsto_pEps_of_sum_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    {T : Matrix ι ι ℝ} (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (hcol : ∀ j, ∑ i : ι, T i j = 0)
    {V : ι → ℝ → ℝ} (pEps : ℝ)
    (hV : ∀ i, ∀ q ≥ pEps, V i pEps ≤ V i q) {b : ι → ℝ}
    (hsum_lt : ∑ i : ι, b i < ∑ i : ι, V i pEps)
    {p : ℝ → ι → ℝ}
    (hsol : ∀ᶠ M in Filter.atTop, 0 < M ∧ pressureResidual V pEps M T b (p M) = 0) :
    Filter.Tendsto (fun M ↦ Finset.univ.inf' Finset.univ_nonempty (p M))
      Filter.atTop (𝓝 pEps) :=
  pressure_min_tendsto_pEps_of_eventually_floored hZ hT1 V pEps b hsol <|
    hsol.mono fun _ ⟨_, hres⟩ ↦ (pressure_min_lt_pEps_of_sum_lt hcol hV hsum_lt hres).le

end GlobalPositivityBound

/-! ## 2. Strict Positivity by Choice of `M` (`cor:pos_strict`) -/

section StrictPositivityChoice

/-- Strict pressure positivity by prior choice of `M` (`cor:pos_strict`, `eq:pos_Mchoice`,
lines 1734–1744): for `θ ∈ (0, 1)` and `0 < pEps`, choosing
`M ≥ max 0 (max_i V_i(pEps) - b_min) / ((1 - θ) * pEps)` ensures `min_i p_i ≥ θ * pEps > 0`. -/
theorem pressure_strict_pos_of_slope_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    {T : Matrix ι ι ℝ} (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (V : ι → ℝ → ℝ) {pEps θ M : ℝ} (hpEps : 0 < pEps) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hM : 0 < M)
    {b p : ι → ℝ}
    (hM_choice : max 0 (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ V i pEps) -
      Finset.univ.inf' Finset.univ_nonempty b) / ((1 - θ) * pEps) ≤ M)
    (hsol : pressureResidual V pEps M T b p = 0) :
    0 < θ * pEps ∧ θ * pEps ≤ Finset.univ.inf' Finset.univ_nonempty p ∧ ∀ i, θ * pEps ≤ p i := by
  have hθp_pos : 0 < θ * pEps := mul_pos hθ0 hpEps
  have h1mθ_pos : 0 < (1 - θ) * pEps := mul_pos (sub_pos.mpr hθ1) hpEps
  let bMin := Finset.univ.inf' Finset.univ_nonempty b
  let vpEpsMax := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ V i pEps)
  have hbound := pressure_global_min_bound_sharp hZ hT1 V hM hsol
  have hdiv : max 0 (vpEpsMax - bMin) / M ≤ (1 - θ) * pEps := by
    rw [div_le_iff₀ hM]
    have h' := (div_le_iff₀ h1mθ_pos).mp hM_choice
    rw [mul_comm] at h'
    exact h'
  have hmin : θ * pEps ≤ Finset.univ.inf' Finset.univ_nonempty p := by
    have h1 : θ * pEps = pEps - (1 - θ) * pEps := by ring
    linarith
  exact ⟨hθp_pos, hmin, fun i ↦ hmin.trans (Finset.inf'_le p (Finset.mem_univ i))⟩

/-- `Grid2D` specialization of `cor:pos_strict` (`eq:pos_Mchoice`). -/
theorem pressureMatrix_strict_pos_of_slope_ge (G : Grid2D) {wxFace wyFace : G.CellIdx → ℝ}
    (hwx : ∀ f, 0 ≤ wxFace f) (hwy : ∀ f, 0 ≤ wyFace f)
    (V : G.CellIdx → ℝ → ℝ) {pEps θ M : ℝ} (hpEps : 0 < pEps) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hM : 0 < M) {b p : G.CellIdx → ℝ}
    (hM_choice : max 0 (Finset.univ.sup' G.univ_cellIdx_nonempty (fun c ↦ V c pEps) -
      Finset.univ.inf' G.univ_cellIdx_nonempty b) / ((1 - θ) * pEps) ≤ M)
    (hsol : pressureResidual V pEps M (pressureMatrix G wxFace wyFace) b p = 0) :
    0 < θ * pEps ∧ θ * pEps ≤ Finset.univ.inf' G.univ_cellIdx_nonempty p ∧
      ∀ c, θ * pEps ≤ p c :=
  have : Nonempty G.CellIdx := G.cellIdx_nonempty
  pressure_strict_pos_of_slope_ge (pressureMatrix_isZMatrix hwx hwy)
    (pressureMatrix_mulVec_ones G wxFace wyFace) V hpEps hθ0 hθ1 hM hM_choice hsol

end StrictPositivityChoice

/-! ## 3. Exact Discrete Energy Conservation (`thm:conservation`) -/

section EnergyConservation

/-- **Exact discrete energy conservation (`thm:conservation`, `eq:Udef_VP`,
`eq:energy_conservation`, lines 1760–1813)**: under periodic boundaries or impermeable reflective
walls where the numerical wall energy fluxes vanish, if `p1` solves the matrix modified pressure
system `V_mod(p) + T *ᵥ p = rhs` associated with Steps 1–7 prior to divergence-free CT
correction, total discrete energy is conserved globally. -/
theorem global_discrete_energy_conservation (G : Grid2D) (V : G.CellIdx → ℝ → ℝ) (pEps M : ℝ)
    (E0 EStar E2 rho1 mu1 mv1 mw1 p1 Bx1 By1 Bz1 : G.CellIdx → ℝ)
    (fxAdvFace : G.CellIdx → ℝ) (fxAdvWall : Fin G.Ny → ℝ)
    (fyAdvFace : G.CellIdx → ℝ) (fyAdvWall : Fin G.Nx → ℝ)
    (fxMagFace : G.CellIdx → ℝ) (fxMagWall : Fin G.Ny → ℝ)
    (fyMagFace : G.CellIdx → ℝ) (fyMagWall : Fin G.Nx → ℝ)
    (fxPressFace : G.CellIdx → ℝ) (fxPressWall : Fin G.Ny → ℝ)
    (fyPressFace : G.CellIdx → ℝ) (fyPressWall : Fin G.Nx → ℝ)
    (hFaceX hFaceY kFaceX kFaceY : G.CellIdx → ℝ)
    (h1 : ∀ c, EStar c = advectiveEnergyStep G E0 fxAdvFace fxAdvWall fyAdvFace fyAdvWall c)
    (h3 : ∀ c, E2 c = magneticEnergyStep G EStar fxMagFace fxMagWall fyMagFace fyMagWall c)
    (h6 : pressureResidual V pEps M
      (pressureMatrix G (xFaceWeight G hFaceX kFaceX) (yFaceWeight G hFaceY kFaceY))
      (pressureRHS G E2 rho1 mu1 mv1 mw1 Bx1 By1 Bz1
        fxPressFace fxPressWall fyPressFace fyPressWall) p1 = 0)
    (hbcWall : G.bc = .periodic ∨
      (∀ j : Fin G.Ny,
        fxAdvWall j = 0 ∧ fxAdvFace (⟨G.Nx - 1, Nat.sub_lt G.nx_pos Nat.one_pos⟩, j) = 0 ∧
        fxMagWall j = 0 ∧ fxMagFace (⟨G.Nx - 1, Nat.sub_lt G.nx_pos Nat.one_pos⟩, j) = 0 ∧
        fxPressWall j = 0 ∧ fxPressFace (⟨G.Nx - 1, Nat.sub_lt G.nx_pos Nat.one_pos⟩, j) = 0) ∧
      (∀ i : Fin G.Nx,
        fyAdvWall i = 0 ∧ fyAdvFace (i, ⟨G.Ny - 1, Nat.sub_lt G.ny_pos Nat.one_pos⟩) = 0 ∧
        fyMagWall i = 0 ∧ fyMagFace (i, ⟨G.Ny - 1, Nat.sub_lt G.ny_pos Nat.one_pos⟩) = 0 ∧
        fyPressWall i = 0 ∧ fyPressFace (i, ⟨G.Ny - 1, Nat.sub_lt G.ny_pos Nat.one_pos⟩) = 0)) :
    ∑ c : G.CellIdx,
        (vMod (V c) pEps M (p1 c) +
          kineticEnergy_of_momentum (rho1 c) (mu1 c) (mv1 c) (mw1 c) +
          magneticEnergy (Bx1 c) (By1 c) (Bz1 c)) * (G.dx * G.dy) =
      ∑ c : G.CellIdx, E0 c * (G.dx * G.dy) := by
  have h6_aug := (isAugmentedPressureEq_iff_pressureMatrix G V pEps M hFaceX hFaceY kFaceX kFaceY
    (pressureRHS G E2 rho1 mu1 mv1 mw1 Bx1 By1 Bz1
      fxPressFace fxPressWall fyPressFace fyPressWall) p1).mpr h6
  simpa only [stepTotalEnergy_apply, stepInternalEnergy_apply] using
    sum_stepTotalEnergy_eq_sum_initial G V pEps M E0 EStar E2 rho1 mu1 mv1 mw1 p1 Bx1 By1 Bz1
      fxAdvFace fxAdvWall fyAdvFace fyAdvWall fxMagFace fxMagWall fyMagFace fyMagWall
      fxPressFace fxPressWall fyPressFace fyPressWall hFaceX hFaceY kFaceX kFaceY
      h1 h3 h6_aug hbcWall

/-- Impermeable-wall specialization of `thm:conservation` deriving zero boundary fluxes directly
from the physical normal flux formulas (`advectiveEnergyFlux`, `pressureEnergyFlux`,
`magneticEnergyFlux`) under `u · n = 0` and `B · n = 0` at every domain wall (`main.tex`,
lines 1805–1812). -/
theorem global_discrete_energy_conservation_impermeable
    (G : Grid2D) (V : G.CellIdx → ℝ → ℝ) (pEps M : ℝ)
    (E0 EStar E2 rho1 mu1 mv1 mw1 p1 Bx1 By1 Bz1 : G.CellIdx → ℝ)
    (fxAdvFace fyAdvFace fxMagFace fyMagFace fxPressFace fyPressFace : G.CellIdx → ℝ)
    (fxAdvWall fxMagWall fxPressWall : Fin G.Ny → ℝ)
    (fyAdvWall fyMagWall fyPressWall : Fin G.Nx → ℝ)
    (hFaceX hFaceY kFaceX kFaceY : G.CellIdx → ℝ)
    (kWallXLeft kWallXRight hWallXLeft hWallXRight rhoWallXLeft rhoWallXRight : Fin G.Ny → ℝ)
    (uWallXLeft vWallXLeft wWallXLeft BxWallXLeft ByWallXLeft BzWallXLeft : Fin G.Ny → ℝ)
    (uWallXRight vWallXRight wWallXRight BxWallXRight ByWallXRight BzWallXRight : Fin G.Ny → ℝ)
    (kWallYBot kWallYTop hWallYBot hWallYTop rhoWallYBot rhoWallYTop : Fin G.Nx → ℝ)
    (uWallYBot vWallYBot wWallYBot BxWallYBot ByWallYBot BzWallYBot : Fin G.Nx → ℝ)
    (uWallYTop vWallYTop wWallYTop BxWallYTop ByWallYTop BzWallYTop : Fin G.Nx → ℝ)
    (hImpX : ∀ j : Fin G.Ny,
      uWallXLeft j = 0 ∧ BxWallXLeft j = 0 ∧ uWallXRight j = 0 ∧ BxWallXRight j = 0)
    (hImpY : ∀ i : Fin G.Nx,
      vWallYBot i = 0 ∧ ByWallYBot i = 0 ∧ vWallYTop i = 0 ∧ ByWallYTop i = 0)
    (hLxAdv : G.bc = .reflective → ∀ j : Fin G.Ny,
      fxAdvWall j = advectiveEnergyFlux (kWallXLeft j) (uWallXLeft j))
    (hLxMag : G.bc = .reflective → ∀ j : Fin G.Ny,
      fxMagWall j = magneticEnergyFlux (uWallXLeft j) (vWallXLeft j) (wWallXLeft j)
        (BxWallXLeft j) (ByWallXLeft j) (BzWallXLeft j) (uWallXLeft j) (BxWallXLeft j))
    (hLxPress : G.bc = .reflective → ∀ j : Fin G.Ny,
      fxPressWall j = pressureEnergyFlux (hWallXLeft j) (rhoWallXLeft j) (uWallXLeft j))
    (hRxAdv : G.bc = .reflective → ∀ j : Fin G.Ny,
      fxAdvFace (⟨G.Nx - 1, Nat.sub_lt G.nx_pos Nat.one_pos⟩, j) =
        advectiveEnergyFlux (kWallXRight j) (uWallXRight j))
    (hRxMag : G.bc = .reflective → ∀ j : Fin G.Ny,
      fxMagFace (⟨G.Nx - 1, Nat.sub_lt G.nx_pos Nat.one_pos⟩, j) =
        magneticEnergyFlux (uWallXRight j) (vWallXRight j) (wWallXRight j)
          (BxWallXRight j) (ByWallXRight j) (BzWallXRight j) (uWallXRight j) (BxWallXRight j))
    (hRxPress : G.bc = .reflective → ∀ j : Fin G.Ny,
      fxPressFace (⟨G.Nx - 1, Nat.sub_lt G.nx_pos Nat.one_pos⟩, j) =
        pressureEnergyFlux (hWallXRight j) (rhoWallXRight j) (uWallXRight j))
    (hLyAdv : G.bc = .reflective → ∀ i : Fin G.Nx,
      fyAdvWall i = advectiveEnergyFlux (kWallYBot i) (vWallYBot i))
    (hLyMag : G.bc = .reflective → ∀ i : Fin G.Nx,
      fyMagWall i = magneticEnergyFlux (uWallYBot i) (vWallYBot i) (wWallYBot i)
        (BxWallYBot i) (ByWallYBot i) (BzWallYBot i) (vWallYBot i) (ByWallYBot i))
    (hLyPress : G.bc = .reflective → ∀ i : Fin G.Nx,
      fyPressWall i = pressureEnergyFlux (hWallYBot i) (rhoWallYBot i) (vWallYBot i))
    (hRyAdv : G.bc = .reflective → ∀ i : Fin G.Nx,
      fyAdvFace (i, ⟨G.Ny - 1, Nat.sub_lt G.ny_pos Nat.one_pos⟩) =
        advectiveEnergyFlux (kWallYTop i) (vWallYTop i))
    (hRyMag : G.bc = .reflective → ∀ i : Fin G.Nx,
      fyMagFace (i, ⟨G.Ny - 1, Nat.sub_lt G.ny_pos Nat.one_pos⟩) =
        magneticEnergyFlux (uWallYTop i) (vWallYTop i) (wWallYTop i)
          (BxWallYTop i) (ByWallYTop i) (BzWallYTop i) (vWallYTop i) (ByWallYTop i))
    (hRyPress : G.bc = .reflective → ∀ i : Fin G.Nx,
      fyPressFace (i, ⟨G.Ny - 1, Nat.sub_lt G.ny_pos Nat.one_pos⟩) =
        pressureEnergyFlux (hWallYTop i) (rhoWallYTop i) (vWallYTop i))
    (h1 : ∀ c, EStar c = advectiveEnergyStep G E0 fxAdvFace fxAdvWall fyAdvFace fyAdvWall c)
    (h3 : ∀ c, E2 c = magneticEnergyStep G EStar fxMagFace fxMagWall fyMagFace fyMagWall c)
    (h6 : pressureResidual V pEps M
      (pressureMatrix G (xFaceWeight G hFaceX kFaceX) (yFaceWeight G hFaceY kFaceY))
      (pressureRHS G E2 rho1 mu1 mv1 mw1 Bx1 By1 Bz1
        fxPressFace fxPressWall fyPressFace fyPressWall) p1 = 0) :
    ∑ c : G.CellIdx,
        (vMod (V c) pEps M (p1 c) +
          kineticEnergy_of_momentum (rho1 c) (mu1 c) (mv1 c) (mw1 c) +
          magneticEnergy (Bx1 c) (By1 c) (Bz1 c)) * (G.dx * G.dy) =
      ∑ c : G.CellIdx, E0 c * (G.dx * G.dy) := by
  have hwall : G.bc = .periodic ∨
      (∀ j : Fin G.Ny,
        fxAdvWall j = 0 ∧ fxAdvFace (⟨G.Nx - 1, Nat.sub_lt G.nx_pos Nat.one_pos⟩, j) = 0 ∧
        fxMagWall j = 0 ∧ fxMagFace (⟨G.Nx - 1, Nat.sub_lt G.nx_pos Nat.one_pos⟩, j) = 0 ∧
        fxPressWall j = 0 ∧ fxPressFace (⟨G.Nx - 1, Nat.sub_lt G.nx_pos Nat.one_pos⟩, j) = 0) ∧
      (∀ i : Fin G.Nx,
        fyAdvWall i = 0 ∧ fyAdvFace (i, ⟨G.Ny - 1, Nat.sub_lt G.ny_pos Nat.one_pos⟩) = 0 ∧
        fyMagWall i = 0 ∧ fyMagFace (i, ⟨G.Ny - 1, Nat.sub_lt G.ny_pos Nat.one_pos⟩) = 0 ∧
        fyPressWall i = 0 ∧ fyPressFace (i, ⟨G.Ny - 1, Nat.sub_lt G.ny_pos Nat.one_pos⟩) = 0) := by
    cases hbc : G.bc
    · exact Or.inl rfl
    · right
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · rcases hImpX j with ⟨huL, hBL, huR, hBR⟩
        have fL := physicalEnergyFluxes_eq_zero_of_impermeable (kWallXLeft j) (hWallXLeft j)
          (rhoWallXLeft j) (uWallXLeft j) (vWallXLeft j) (wWallXLeft j) (BxWallXLeft j)
          (ByWallXLeft j) (BzWallXLeft j) huL hBL
        have fR := physicalEnergyFluxes_eq_zero_of_impermeable (kWallXRight j) (hWallXRight j)
          (rhoWallXRight j) (uWallXRight j) (vWallXRight j) (wWallXRight j) (BxWallXRight j)
          (ByWallXRight j) (BzWallXRight j) huR hBR
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hLxAdv hbc j]; exact fL.1
        · rw [hRxAdv hbc j]; exact fR.1
        · rw [hLxMag hbc j]; exact fL.2.2
        · rw [hRxMag hbc j]; exact fR.2.2
        · rw [hLxPress hbc j]; exact fL.2.1
        · rw [hRxPress hbc j]; exact fR.2.1
      · rcases hImpY i with ⟨hvB, hBB, hvT, hBT⟩
        have fB := physicalEnergyFluxes_eq_zero_of_impermeable (kWallYBot i) (hWallYBot i)
          (rhoWallYBot i) (uWallYBot i) (vWallYBot i) (wWallYBot i) (BxWallYBot i)
          (ByWallYBot i) (BzWallYBot i) hvB hBB
        have fT := physicalEnergyFluxes_eq_zero_of_impermeable (kWallYTop i) (hWallYTop i)
          (rhoWallYTop i) (uWallYTop i) (vWallYTop i) (wWallYTop i) (BxWallYTop i)
          (ByWallYTop i) (BzWallYTop i) hvT hBT
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hLyAdv hbc i]; exact fB.1
        · rw [hRyAdv hbc i]; exact fT.1
        · rw [hLyMag hbc i]; exact fB.2.2
        · rw [hRyMag hbc i]; exact fT.2.2
        · rw [hLyPress hbc i]; exact fB.2.1
        · rw [hRyPress hbc i]; exact fT.2.1
  exact global_discrete_energy_conservation G V pEps M E0 EStar E2 rho1 mu1 mv1 mw1 p1
    Bx1 By1 Bz1 fxAdvFace fxAdvWall fyAdvFace fyAdvWall fxMagFace fxMagWall fyMagFace fyMagWall
    fxPressFace fxPressWall fyPressFace fyPressWall hFaceX hFaceY kFaceX kFaceY h1 h3 h6 hwall

end EnergyConservation

/-! ## 4. Contrast with A-Posteriori Clipping (`prop:pos_clip`) & Non-Vacuity Witnesses -/

section ClippingContrastAndWitnesses

/-- Set `C = {i | pOld i < pEps}` of cells touched by a-posteriori clipping `p ↦ max p pEps`
(`prop:pos_clip`, line 1846). -/
noncomputable def clippedCells {ι : Type*} [Fintype ι] (pOld : ι → ℝ) (pEps : ℝ) : Finset ι :=
  Finset.univ.filter (fun i ↦ pOld i < pEps)

/-- Definitional unfolding of `clippedCells`. -/
theorem clippedCells_def {ι : Type*} [Fintype ι] (pOld : ι → ℝ) (pEps : ℝ) :
    clippedCells pOld pEps = Finset.univ.filter (fun i ↦ pOld i < pEps) := (rfl)

/-- Membership characterization for `clippedCells`. -/
@[simp, grind =]
theorem mem_clippedCells {ι : Type*} [Fintype ι] (pOld : ι → ℝ) (pEps : ℝ) (i : ι) :
    i ∈ clippedCells pOld pEps ↔ pOld i < pEps := by
  simp [clippedCells]

/-- Spurious internal energy injection `ΔE_clip = ∑_i (V_i(max pOld_i pEps) - V_i(pOld_i))`
under a-posteriori clipping (`prop:pos_clip`, lines 1844–1849). -/
def clippingEnergyError {ι : Type*} [Fintype ι] (V : ι → ℝ → ℝ) (pEps : ℝ)
    (pOld : ι → ℝ) : ℝ :=
  ∑ i : ι, (V i (max (pOld i) pEps) - V i (pOld i))

/-- Definitional unfolding of `clippingEnergyError`. -/
theorem clippingEnergyError_def {ι : Type*} [Fintype ι] (V : ι → ℝ → ℝ) (pEps : ℝ)
    (pOld : ι → ℝ) :
    clippingEnergyError V pEps pOld =
      ∑ i : ι, (V i (max (pOld i) pEps) - V i (pOld i)) := (rfl)

/-- Sum representation `ΔE_clip = ∑_{i ∈ C} (V_i(pEps) - V_i(pOld_i))` (`prop:pos_clip`). -/
@[simp, grind =]
theorem clippingEnergyError_eq_sum_clippedCells {ι : Type*} [Fintype ι] (V : ι → ℝ → ℝ)
    (pEps : ℝ) (pOld : ι → ℝ) :
    clippingEnergyError V pEps pOld =
      ∑ i ∈ clippedCells pOld pEps, (V i pEps - V i (pOld i)) := by
  classical
  rw [clippingEnergyError_def, clippedCells_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hlt : pOld i < pEps
  · simp [hlt, max_eq_right hlt.le]
  · have hge : pEps ≤ pOld i := not_lt.mp hlt
    simp [hlt, max_eq_left hge]

/-- Nonnegativity of `clippingEnergyError` when each `V i` is nondecreasing below `pEps`. -/
theorem clippingEnergyError_nonneg {ι : Type*} [Fintype ι] {V : ι → ℝ → ℝ} {pEps : ℝ}
    (hV : ∀ i, MonotoneOn (V i) (Set.Iic pEps)) (pOld : ι → ℝ) :
    0 ≤ clippingEnergyError V pEps pOld := by
  rw [clippingEnergyError_eq_sum_clippedCells]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  have hlt : pOld i < pEps := (mem_clippedCells pOld pEps i).mp hi
  exact sub_nonneg.mpr ((hV i) hlt.le le_rfl hlt.le)

/-- **Strict positivity of a-posteriori clipping energy error (`prop:pos_clip`, lines
1844–1857)**: if `V i` is strictly increasing on `(-∞, pEps]` and at least one cell satisfies
`pOld i < pEps`, then `ΔE_clip > 0` (in contrast to `ΔE = 0` from `thm:conservation`). -/
theorem clippingEnergyError_pos {ι : Type*} [Fintype ι] {V : ι → ℝ → ℝ} {pEps : ℝ}
    (hV : ∀ i, StrictMonoOn (V i) (Set.Iic pEps)) {pOld : ι → ℝ}
    (hne : (clippedCells pOld pEps).Nonempty) :
    0 < clippingEnergyError V pEps pOld := by
  rw [clippingEnergyError_eq_sum_clippedCells]
  refine Finset.sum_pos (fun i hi ↦ ?_) hne
  have hlt : pOld i < pEps := (mem_clippedCells pOld pEps i).mp hi
  exact sub_pos.mpr ((hV i) hlt.le le_rfl hlt)

/-- Auxiliary sqrt-temperature `(√T ≥ s₀)` satisfying `rkPressure R b a0 (s^2) vsp = p` on
the monotone high-temperature Redlich–Kwong branch (`s ≥ s₀ > 0`). -/
noncomputable def rkSqrtTempOfPressure (R b a0 vsp s0 p : ℝ) : ℝ :=
  sInf { s : ℝ | s0 ≤ s ∧ p ≤ rkPressure R b a0 (s ^ 2) vsp }

/-- Definitional unfolding of `rkSqrtTempOfPressure`. -/
theorem rkSqrtTempOfPressure_def (R b a0 vsp s0 p : ℝ) :
    rkSqrtTempOfPressure R b a0 vsp s0 p =
      sInf { s : ℝ | s0 ≤ s ∧ p ≤ rkPressure R b a0 (s ^ 2) vsp } := (rfl)

/-- Lower bound `s0 ≤ rkSqrtTempOfPressure R b a0 vsp s0 p` when the target set is nonempty. -/
private lemma rkSqrtTempOfPressure_bounds {R b a0 vsp s0 p : ℝ}
    (hs0 : 0 < s0) (hR : 0 < R) (hb : 0 < b) (hvsp : b < vsp) (ha0 : 0 ≤ a0)
    (hp : rkPressure R b a0 (s0 ^ 2) vsp ≤ p) :
    s0 ≤ rkSqrtTempOfPressure R b a0 vsp s0 p ∧
      rkPressure R b a0 (rkSqrtTempOfPressure R b a0 vsp s0 p ^ 2) vsp = p := by
  let A : ℝ := R / (vsp - b)
  let B : ℝ := a0 / (vsp * (vsp + b))
  have hA : 0 < A := div_pos hR (sub_pos.mpr hvsp)
  have hvsp_pos : 0 < vsp := hb.trans hvsp
  have hB : 0 ≤ B := div_nonneg ha0 (mul_pos hvsp_pos (by linarith)).le
  let f : ℝ → ℝ := fun s ↦ A * s ^ 2 - B / s
  have hf_eq : ∀ s : ℝ, 0 ≤ s → rkPressure R b a0 (s ^ 2) vsp = f s := fun s hs ↦ by
    simp only [rkPressure_apply, rkAttraction_apply, Real.sqrt_sq hs, f, A, B]
    ring
  have hf_diff : ∀ {s₁ s₂ : ℝ}, 0 < s₁ → 0 < s₂ →
      f s₂ - f s₁ = (s₂ - s₁) * (A * (s₁ + s₂) + B / (s₁ * s₂)) := by
    intro s₁ s₂ hs₁ hs₂
    dsimp [f]
    field_simp [hs₁.ne', hs₂.ne']
    ring
  have hf_mono : StrictMonoOn f (Set.Ioi 0) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    have hs₁' : 0 < s₁ := hs₁
    have hs₂' : 0 < s₂ := hs₂
    rw [← sub_pos, hf_diff hs₁' hs₂']
    exact mul_pos (sub_pos.mpr hlt)
      (add_pos_of_pos_of_nonneg (mul_pos hA (add_pos hs₁' hs₂'))
        (div_nonneg hB (mul_pos hs₁' hs₂').le))
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by
    refine ContinuousOn.sub (by fun_prop) (ContinuousOn.div continuousOn_const continuousOn_id
      fun s hs ↦ ne_of_gt hs)
  let S : Set ℝ := { s : ℝ | s0 ≤ s ∧ p ≤ rkPressure R b a0 (s ^ 2) vsp }
  have hbdd : BddBelow S := ⟨s0, fun _ hs ↦ hs.1⟩
  have hf0_eq : rkPressure R b a0 (s0 ^ 2) vsp = f s0 := hf_eq s0 hs0.le
  have hne : S.Nonempty := by
    let sMax : ℝ := s0 + |p - f s0| / (2 * A * s0)
    have hs0_le : s0 ≤ sMax := le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (by positivity))
    have hsMax_pos : 0 < sMax := hs0.trans_le hs0_le
    have hdiff : 2 * A * s0 * (sMax - s0) ≤ f sMax - f s0 := by
      rw [hf_diff hs0 hsMax_pos, mul_comm (2 * A * s0) (sMax - s0)]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hs0_le)
      have hsum : 2 * A * s0 ≤ A * (s0 + sMax) := by nlinarith
      have hBn : 0 ≤ B / (s0 * sMax) := div_nonneg hB (mul_pos hs0 hsMax_pos).le
      linarith
    have hlin : |p - f s0| ≤ f sMax - f s0 := by
      calc |p - f s0| = 2 * A * s0 * (sMax - s0) := by
            dsimp [sMax]
            have h2As0 : 2 * A * s0 ≠ 0 := by positivity
            field_simp [h2As0]
            ring
        _ ≤ f sMax - f s0 := hdiff
    have hp_le : p ≤ rkPressure R b a0 (sMax ^ 2) vsp := by
      rw [hf_eq sMax hsMax_pos.le]
      linarith [le_abs_self (p - f s0)]
    exact ⟨sMax, hs0_le, hp_le⟩
  set sStar : ℝ := sInf S
  have hs0_le_star : s0 ≤ sStar := le_csInf hne fun _ hs ↦ hs.1
  have hsStar_pos : 0 < sStar := hs0.trans_le hs0_le_star
  have hnot_lt : ¬ f sStar < p := by
    intro hlt
    have hcontAt : ContinuousWithinAt f (Set.Ioi 0) sStar :=
      hf_cont sStar hsStar_pos
    have hnhds : ∀ᶠ s in 𝓝[Set.Ioi 0] sStar, f s < p := hcontAt.eventually (Iio_mem_nhds hlt)
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
    have hex : ∃ s ∈ S, s < sStar + δ := by
      by_contra hall
      push Not at hall
      exact absurd (le_csInf hne hall) (by linarith)
    obtain ⟨s, ⟨hs0_s, hps⟩, hlt_s⟩ := hex
    have hs_pos : 0 < s := hs0.trans_le hs0_s
    have hs_le : sStar ≤ s := csInf_le hbdd ⟨hs0_s, hps⟩
    have hdist : dist s sStar < δ := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have hflt := hδ ⟨Metric.mem_ball.mpr hdist, hs_pos⟩
    rw [hf_eq s hs_pos.le] at hps
    exact hflt.not_ge hps
  have hnot_gt : ¬ p < f sStar := by
    intro hgt
    have hs0_lt_star : s0 < sStar := by
      rcases eq_or_lt_of_le hs0_le_star with heq | hlt
      · exfalso
        rw [← heq, ← hf0_eq] at hgt
        linarith
      · exact hlt
    have hcontAt : ContinuousWithinAt f (Set.Ioi 0) sStar :=
      hf_cont sStar hsStar_pos
    have hnhds : ∀ᶠ s in 𝓝[Set.Ioi 0] sStar, p < f s := hcontAt.eventually (Ioi_mem_nhds hgt)
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
    let δ' : ℝ := min (δ / 2) (sStar - s0)
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (sub_pos.mpr hs0_lt_star)
    let s : ℝ := sStar - δ'
    have hs0_s : s0 ≤ s := by dsimp [s]; linarith [min_le_right (δ / 2) (sStar - s0)]
    have hs_pos : 0 < s := hs0.trans_le hs0_s
    have hdist : dist s sStar < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by dsimp [s]; linarith)]
      have h1 : δ' ≤ δ / 2 := min_le_left _ _
      dsimp [s]; linarith
    have hfgt : p < f s := hδ ⟨Metric.mem_ball.mpr hdist, hs_pos⟩
    have hs_mem : s ∈ S := ⟨hs0_s, by rw [hf_eq s hs_pos.le]; exact hfgt.le⟩
    have hle := csInf_le hbdd hs_mem
    dsimp [s] at hle
    linarith
  have hdef : rkSqrtTempOfPressure R b a0 vsp s0 p = sStar := rfl
  refine ⟨hs0_le_star, ?_⟩
  rw [hdef, hf_eq sStar hsStar_pos.le]
  exact le_antisymm (not_lt.mp hnot_gt) (not_lt.mp hnot_lt)

/-- Redlich–Kwong volumetric internal energy law `V_RK(p) = ρ e(T(p), 1/ρ)` computed along the
high-temperature monotone Redlich–Kwong branch (`s ≥ s0 > 0`). -/
noncomputable def rkInternalEnergyDensity (R c_v b a0 ρ s0 p : ℝ) : ℝ :=
  ρ * rkInternalEnergy c_v b a0 ((rkSqrtTempOfPressure R b a0 (1 / ρ) s0 p) ^ 2) (1 / ρ)

/-- Definitional unfolding of `rkInternalEnergyDensity`. -/
theorem rkInternalEnergyDensity_def (R c_v b a0 ρ s0 p : ℝ) :
    rkInternalEnergyDensity R c_v b a0 ρ s0 p =
      ρ * rkInternalEnergy c_v b a0 ((rkSqrtTempOfPressure R b a0 (1 / ρ) s0 p) ^ 2) (1 / ρ) :=
  (rfl)

private lemma rkSqrtTempOfPressure_lipschitz {R b a0 vsp s0 pEps : ℝ}
    (hs0 : 0 < s0) (hR : 0 < R) (hb : 0 < b) (hvsp : b < vsp) (ha0 : 0 ≤ a0)
    (hpEps : rkPressure R b a0 (s0 ^ 2) vsp ≤ pEps)
    {p₁ p₂ : ℝ} (hp₁ : pEps ≤ p₁) (hp₂ : pEps ≤ p₂) :
    let s := rkSqrtTempOfPressure R b a0 vsp s0
    let A := R / (vsp - b)
    (p₁ ≤ p₂ → s p₁ ≤ s p₂ ∧ 2 * A * s0 * (s p₂ - s p₁) ≤ p₂ - p₁) ∧
      |s p₂ - s p₁| ≤ |p₂ - p₁| / (2 * A * s0) := by
  intro s A
  have hA : 0 < A := div_pos hR (sub_pos.mpr hvsp)
  have hvsp_pos : 0 < vsp := hb.trans hvsp
  have hB_nn : 0 ≤ a0 / (vsp * (vsp + b)) := div_nonneg ha0 (mul_pos hvsp_pos (by linarith)).le
  have hbound : ∀ {q₁ q₂ : ℝ}, pEps ≤ q₁ → pEps ≤ q₂ → q₁ ≤ q₂ →
      s q₁ ≤ s q₂ ∧ 2 * A * s0 * (s q₂ - s q₁) ≤ q₂ - q₁ := by
    intro q₁ q₂ hq₁ hq₂ hq
    obtain ⟨hs₁, hf₁⟩ := rkSqrtTempOfPressure_bounds hs0 hR hb hvsp ha0 (hpEps.trans hq₁)
    obtain ⟨hs₂, hf₂⟩ := rkSqrtTempOfPressure_bounds hs0 hR hb hvsp ha0 (hpEps.trans hq₂)
    have hs₁_pos : 0 < s q₁ := hs0.trans_le hs₁
    have hs₂_pos : 0 < s q₂ := hs0.trans_le hs₂
    have hpow₁ : rkPressure R b a0 (s q₁ ^ 2) vsp =
        A * s q₁ ^ 2 - (a0 / (vsp * (vsp + b))) / s q₁ := by
      simp only [rkPressure_apply, rkAttraction_apply, Real.sqrt_sq hs₁_pos.le, A]
      ring
    have hpow₂ : rkPressure R b a0 (s q₂ ^ 2) vsp =
        A * s q₂ ^ 2 - (a0 / (vsp * (vsp + b))) / s q₂ := by
      simp only [rkPressure_apply, rkAttraction_apply, Real.sqrt_sq hs₂_pos.le, A]
      ring
    have hdiff : q₂ - q₁ =
        (s q₂ - s q₁) * (A * (s q₁ + s q₂) + (a0 / (vsp * (vsp + b))) / (s q₁ * s q₂)) := by
      calc q₂ - q₁
          = rkPressure R b a0 (s q₂ ^ 2) vsp - rkPressure R b a0 (s q₁ ^ 2) vsp := by
              rw [hf₁, hf₂]
        _ = (A * s q₂ ^ 2 - (a0 / (vsp * (vsp + b))) / s q₂) -
              (A * s q₁ ^ 2 - (a0 / (vsp * (vsp + b))) / s q₁) := by rw [hpow₁, hpow₂]
        _ = (s q₂ - s q₁) * (A * (s q₁ + s q₂) + (a0 / (vsp * (vsp + b))) / (s q₁ * s q₂)) := by
              field_simp [hs₁_pos.ne', hs₂_pos.ne']
              ring
    have hfac_pos :
        0 < A * (s q₁ + s q₂) + (a0 / (vsp * (vsp + b))) / (s q₁ * s q₂) :=
      add_pos_of_pos_of_nonneg (mul_pos hA (add_pos hs₁_pos hs₂_pos))
        (div_nonneg hB_nn (mul_pos hs₁_pos hs₂_pos).le)
    have hs_le : s q₁ ≤ s q₂ := by
      by_contra hnot
      have hneg : s q₂ - s q₁ < 0 := sub_neg.mpr (lt_of_not_ge hnot)
      have hq_neg : q₂ - q₁ < 0 := by rw [hdiff]; exact mul_neg_of_neg_of_pos hneg hfac_pos
      linarith
    refine ⟨hs_le, ?_⟩
    rw [hdiff, mul_comm (2 * A * s0) (s q₂ - s q₁)]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hs_le)
    have h1 : 2 * A * s0 ≤ A * (s q₁ + s q₂) := by nlinarith
    have h2 : 0 ≤ (a0 / (vsp * (vsp + b))) / (s q₁ * s q₂) :=
      div_nonneg hB_nn (mul_pos hs₁_pos hs₂_pos).le
    linarith
  refine ⟨fun hle ↦ hbound hp₁ hp₂ hle, ?_⟩
  rcases le_total p₁ p₂ with hle | hle
  · obtain ⟨hs_le, hmul⟩ := hbound hp₁ hp₂ hle
    rw [abs_of_nonneg (sub_nonneg.mpr hs_le), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (le_div_iff₀' (by positivity)).mpr hmul
  · obtain ⟨hs_le, hmul⟩ := hbound hp₂ hp₁ hle
    rw [abs_sub_comm (s p₂), abs_sub_comm p₂ p₁,
      abs_of_nonneg (sub_nonneg.mpr hs_le), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (le_div_iff₀' (by positivity)).mpr hmul

/-- Continuity and uniform strong monotonicity (`equ:alpha0`) of the nonlinear Redlich–Kwong
volumetric internal energy `rkInternalEnergyDensity` on `[pEps, ∞)`. -/
theorem rkInternalEnergyDensity_continuousOn_and_strongMonotone
    {R c_v b a0 ρ s0 pEps : ℝ}
    (hs0 : 0 < s0) (hR : 0 < R) (hcv : 0 < c_v) (hb : 0 < b) (hρ : 0 < ρ)
    (hvsp : b < 1 / ρ) (ha0 : 0 ≤ a0)
    (hpEps : rkPressure R b a0 (s0 ^ 2) (1 / ρ) ≤ pEps) :
    let vsp : ℝ := 1 / ρ
    let A : ℝ := R / (vsp - b)
    let B : ℝ := a0 / (vsp * (vsp + b))
    let α₀ : ℝ := ρ * c_v / (A + B / (2 * s0 ^ 3))
    0 < α₀ ∧
      ContinuousOn (rkInternalEnergyDensity R c_v b a0 ρ s0) (Set.Ici pEps) ∧
      ∀ p₁ ≥ pEps, ∀ p₂ ≥ pEps, p₁ ≤ p₂ →
        α₀ * (p₂ - p₁) ≤ rkInternalEnergyDensity R c_v b a0 ρ s0 p₂ -
          rkInternalEnergyDensity R c_v b a0 ρ s0 p₁ := by
  intro vsp A B α₀
  have hA : 0 < A := div_pos hR (sub_pos.mpr hvsp)
  have hvsp_pos : 0 < vsp := hb.trans hvsp
  have hB : 0 ≤ B := div_nonneg ha0 (mul_pos hvsp_pos (by linarith)).le
  have hden : 0 < A + B / (2 * s0 ^ 3) := by positivity
  have hα₀_pos : 0 < α₀ := div_pos (mul_pos hρ hcv) hden
  let K : ℝ := -((3 / 2 : ℝ) * (a0 / b) * Real.log (vsp / (vsp + b)))
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    have hratio_pos : 0 < vsp / (vsp + b) := div_pos hvsp_pos (by linarith)
    have hratio_le : vsp / (vsp + b) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hlog_le : Real.log (vsp / (vsp + b)) ≤ 0 := Real.log_nonpos hratio_pos.le hratio_le
    nlinarith [div_nonneg ha0 hb.le]
  have he_eq : ∀ s : ℝ, 0 < s →
      rkInternalEnergy c_v b a0 (s ^ 2) vsp = c_v * s ^ 2 - K / s := fun s hs ↦ by
    rw [rkInternalEnergy_eq (sq_pos_of_pos hs), rkAttraction_apply, Real.sqrt_sq hs.le]
    dsimp [K]
    ring
  have hs_cont : ContinuousOn (rkSqrtTempOfPressure R b a0 vsp s0) (Set.Ici pEps) := by
    rw [Metric.continuousOn_iff]
    intro p₁ hp₁ ε hε
    refine ⟨(2 * A * s0) * ε, mul_pos (by positivity) hε, fun p₂ hp₂ hdist ↦ ?_⟩
    have hlip : |rkSqrtTempOfPressure R b a0 vsp s0 p₂ -
          rkSqrtTempOfPressure R b a0 vsp s0 p₁| ≤ |p₂ - p₁| / (2 * A * s0) :=
      (rkSqrtTempOfPressure_lipschitz hs0 hR hb hvsp ha0 hpEps hp₁ hp₂).2
    rw [Real.dist_eq] at hdist ⊢
    have hne : 2 * A * s0 ≠ 0 := by positivity
    calc |rkSqrtTempOfPressure R b a0 vsp s0 p₂ - rkSqrtTempOfPressure R b a0 vsp s0 p₁|
        ≤ |p₂ - p₁| / (2 * A * s0) := hlip
      _ < ((2 * A * s0) * ε) / (2 * A * s0) := div_lt_div_of_pos_right hdist (by positivity)
      _ = ε := by field_simp [hne]
  have hV_eq : Set.EqOn (rkInternalEnergyDensity R c_v b a0 ρ s0)
      (fun p ↦ ρ * (c_v * rkSqrtTempOfPressure R b a0 vsp s0 p ^ 2 -
        K / rkSqrtTempOfPressure R b a0 vsp s0 p)) (Set.Ici pEps) := fun p hp ↦ by
    have hs_ge := (rkSqrtTempOfPressure_bounds hs0 hR hb hvsp ha0 (hpEps.trans hp)).1
    rw [rkInternalEnergyDensity_def, he_eq _ (hs0.trans_le hs_ge)]
  have hV_cont : ContinuousOn (rkInternalEnergyDensity R c_v b a0 ρ s0) (Set.Ici pEps) := by
    refine ContinuousOn.congr ?_ hV_eq
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub (by fun_prop) ?_)
    refine ContinuousOn.div continuousOn_const hs_cont fun p hp ↦ ?_
    exact ne_of_gt (hs0.trans_le (rkSqrtTempOfPressure_bounds hs0 hR hb hvsp ha0
      (hpEps.trans hp)).1)
  refine ⟨hα₀_pos, hV_cont, fun p₁ hp₁ p₂ hp₂ hp₁₂ ↦ ?_⟩
  obtain ⟨hs₁, hf₁⟩ := rkSqrtTempOfPressure_bounds hs0 hR hb hvsp ha0 (hpEps.trans hp₁)
  obtain ⟨hs₂, hf₂⟩ := rkSqrtTempOfPressure_bounds hs0 hR hb hvsp ha0 (hpEps.trans hp₂)
  have hs₁_pos : 0 < rkSqrtTempOfPressure R b a0 vsp s0 p₁ := hs0.trans_le hs₁
  have hs₂_pos : 0 < rkSqrtTempOfPressure R b a0 vsp s0 p₂ := hs0.trans_le hs₂
  have hs_le := ((rkSqrtTempOfPressure_lipschitz hs0 hR hb hvsp ha0 hpEps hp₁ hp₂).1 hp₁₂).1
  set s₁ := rkSqrtTempOfPressure R b a0 vsp s0 p₁
  set s₂ := rkSqrtTempOfPressure R b a0 vsp s0 p₂
  have hpow₁ : rkPressure R b a0 (s₁ ^ 2) vsp = A * s₁ ^ 2 - B / s₁ := by
    simp only [rkPressure_apply, rkAttraction_apply, Real.sqrt_sq hs₁_pos.le, A, B, vsp]
    ring
  have hpow₂ : rkPressure R b a0 (s₂ ^ 2) vsp = A * s₂ ^ 2 - B / s₂ := by
    simp only [rkPressure_apply, rkAttraction_apply, Real.sqrt_sq hs₂_pos.le, A, B, vsp]
    ring
  have hp_diff : p₂ - p₁ = (s₂ - s₁) * (A * (s₁ + s₂) + B / (s₁ * s₂)) := by
    rw [← hf₁, ← hf₂, hpow₁, hpow₂]
    field_simp [hs₁_pos.ne', hs₂_pos.ne']
    ring
  have hB_le : B / (s₁ * s₂) ≤ B / (2 * s0 ^ 3) * (s₁ + s₂) := by
    have hs₁₂ : s0 ^ 2 ≤ s₁ * s₂ := by nlinarith
    have hdiv1 : B / (s₁ * s₂) ≤ B / s0 ^ 2 :=
      div_le_div_of_nonneg_left hB (sq_pos_of_pos hs0) hs₁₂
    have hdiv2 : B / s0 ^ 2 = B / (2 * s0 ^ 3) * (2 * s0) := by
      field_simp [hs0.ne']
    have hdiv3 : B / (2 * s0 ^ 3) * (2 * s0) ≤ B / (2 * s0 ^ 3) * (s₁ + s₂) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hp_upper : p₂ - p₁ ≤ (A + B / (2 * s0 ^ 3)) * (s₂ ^ 2 - s₁ ^ 2) := by
    calc p₂ - p₁ = (s₂ - s₁) * (A * (s₁ + s₂) + B / (s₁ * s₂)) := hp_diff
      _ ≤ (s₂ - s₁) * (A * (s₁ + s₂) + B / (2 * s0 ^ 3) * (s₁ + s₂)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hB_le) (sub_nonneg.mpr hs_le)
      _ = (A + B / (2 * s0 ^ 3)) * (s₂ ^ 2 - s₁ ^ 2) := by ring
  have he_lower : ρ * c_v * (s₂ ^ 2 - s₁ ^ 2) ≤
      rkInternalEnergyDensity R c_v b a0 ρ s0 p₂ -
        rkInternalEnergyDensity R c_v b a0 ρ s0 p₁ := by
    rw [hV_eq hp₁, hV_eq hp₂]
    have hinv_le : 0 ≤ K / s₁ - K / s₂ := by
      rw [sub_nonneg]
      exact div_le_div_of_nonneg_left hK_nonneg hs₁_pos hs_le
    nlinarith
  have hmul_eq : α₀ * (p₂ - p₁) = ρ * c_v * ((p₂ - p₁) / (A + B / (2 * s0 ^ 3))) := by
    dsimp [α₀]; ring
  rw [hmul_eq]
  have hdiv_le : (p₂ - p₁) / (A + B / (2 * s0 ^ 3)) ≤ s₂ ^ 2 - s₁ ^ 2 :=
    (div_le_iff₀ hden).mpr (by linarith)
  exact (mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans he_lower

/-- **Joint non-vacuity witness (ideal gas)**: concrete `2×2` periodic ideal-gas pressure system
jointly satisfying existence/uniqueness, `thm:pos_global`, `cor:pos_strict` (`θ = 1/2`),
global discrete energy conservation (`thm:conservation`), and strictly positive clipping energy
error (`prop:pos_clip`). -/
theorem witness_2x2_idealGas_positivity_and_conservation :
    ∃ (G : Grid2D) (V : G.CellIdx → ℝ → ℝ) (γ pEps θ M : ℝ)
      (hFaceX hFaceY kFaceX kFaceY E0 EStar E2 rho1 mu1 mv1 mw1 Bx1 By1 Bz1
        fxAdvFace fyAdvFace fxMagFace fyMagFace fxPressFace fyPressFace p1 pOld : G.CellIdx → ℝ)
      (fxAdvWall fxMagWall fxPressWall : Fin G.Ny → ℝ)
      (fyAdvWall fyMagWall fyPressWall : Fin G.Nx → ℝ),
      G.Nx = 2 ∧ G.Ny = 2 ∧ G.bc = .periodic ∧
      1 < γ ∧ (∀ c q, V c q = q / (γ - 1)) ∧
      0 < pEps ∧ θ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < M ∧
      (∀ f, 0 < hFaceX f ∧ 0 < hFaceY f ∧ 0 ≤ kFaceX f ∧ 0 ≤ kFaceY f) ∧
      (∀ f, 0 < xFaceWeight G hFaceX kFaceX f ∧ 0 < yFaceWeight G hFaceY kFaceY f) ∧
      (∀ c, 0 < rho1 c) ∧
      (∀ c, EStar c = advectiveEnergyStep G E0 fxAdvFace fxAdvWall fyAdvFace fyAdvWall c) ∧
      (∀ c, E2 c = magneticEnergyStep G EStar fxMagFace fxMagWall fyMagFace fyMagWall c) ∧
      pressureResidual V pEps M
        (pressureMatrix G (xFaceWeight G hFaceX kFaceX) (yFaceWeight G hFaceY kFaceY))
        (pressureRHS G E2 rho1 mu1 mv1 mw1 Bx1 By1 Bz1
          fxPressFace fxPressWall fyPressFace fyPressWall) p1 = 0 ∧
      (∀ c, pEps ≤ E0 c) ∧
      (Finset.univ.inf' G.univ_cellIdx_nonempty p1 < pEps) ∧
      θ * pEps ≤ Finset.univ.inf' G.univ_cellIdx_nonempty p1 ∧
      (∑ c : G.CellIdx,
          (vMod (V c) pEps M (p1 c) +
            kineticEnergy_of_momentum (rho1 c) (mu1 c) (mv1 c) (mw1 c) +
            magneticEnergy (Bx1 c) (By1 c) (Bz1 c)) * (G.dx * G.dy) =
        ∑ c : G.CellIdx, E0 c * (G.dx * G.dy)) ∧
      (clippedCells pOld pEps).Nonempty ∧
      0 < clippingEnergyError V pEps pOld := by
  let G : Grid2D :=
    { Nx := 2, Ny := 2, nx_pos := by norm_num, ny_pos := by norm_num,
      dx := 1, dy := 1, dt := 1, dx_pos := one_pos, dy_pos := one_pos, dt_pos := one_pos,
      bc := .periodic }
  let γ : ℝ := 5 / 3
  let V : G.CellIdx → ℝ → ℝ := fun _ q ↦ q / (γ - 1)
  let pEps : ℝ := 1
  let θ : ℝ := 1 / 2
  let M : ℝ := 4
  let hF : G.CellIdx → ℝ := fun _ ↦ 1
  let kF : G.CellIdx → ℝ := fun _ ↦ 0
  let E0 : G.CellIdx → ℝ := fun _ ↦ 1
  let zeroF : G.CellIdx → ℝ := fun _ ↦ 0
  let rho1 : G.CellIdx → ℝ := fun _ ↦ 1
  let p1 : G.CellIdx → ℝ := fun _ ↦ 7 / 8
  let pOld : G.CellIdx → ℝ := fun _ ↦ 1 / 2
  let T := pressureMatrix G (xFaceWeight G hF kF) (yFaceWeight G hF kF)
  have hT1 : T *ᵥ p1 = 0 := by
    have heq : p1 = (7 / 8 : ℝ) • (fun _ : G.CellIdx ↦ (1 : ℝ)) := by ext _; simp [p1]
    rw [heq, Matrix.mulVec_smul, pressureMatrix_mulVec_ones, smul_zero]
  have h1 : ∀ c, E0 c = advectiveEnergyStep G E0 zeroF (fun _ ↦ 0) zeroF (fun _ ↦ 0) c := by
    intro c; simp [G, E0, zeroF]
  have h3 : ∀ c, E0 c = magneticEnergyStep G E0 zeroF (fun _ ↦ 0) zeroF (fun _ ↦ 0) c := by
    intro c; simp [G, E0, zeroF]
  have h6 : pressureResidual V pEps M T
      (pressureRHS G E0 rho1 zeroF zeroF zeroF zeroF zeroF zeroF
        zeroF (fun _ ↦ 0) zeroF (fun _ ↦ 0)) p1 = 0 := by
    ext c
    have hTc : (T *ᵥ p1) c = 0 := congrFun hT1 c
    rw [pressureResidual_apply, pressureRHS_apply, hTc]
    norm_num [V, γ, pEps, M, p1, E0, zeroF, rho1]
  have hcons := global_discrete_energy_conservation G V pEps M E0 E0 E0 rho1 zeroF zeroF zeroF
    p1 zeroF zeroF zeroF zeroF (fun _ ↦ 0) zeroF (fun _ ↦ 0) zeroF (fun _ ↦ 0) zeroF (fun _ ↦ 0)
    zeroF (fun _ ↦ 0) zeroF (fun _ ↦ 0) hF hF kF kF h1 h3 h6 (Or.inl rfl)
  have hmin : Finset.univ.inf' G.univ_cellIdx_nonempty p1 = 7 / 8 :=
    le_antisymm (Finset.inf'_le p1 G.univ_cellIdx_nonempty.choose_spec)
      (Finset.le_inf' G.univ_cellIdx_nonempty p1 fun _ _ ↦ le_rfl)
  have hV_mono : ∀ c, StrictMonoOn (V c) (Set.Iic pEps) := fun _ x _ y _ hlt ↦ by
    dsimp [V, γ]
    exact div_lt_div_of_pos_right hlt (by norm_num [γ])
  have hne : (clippedCells pOld pEps).Nonempty := by
    obtain ⟨c0, _⟩ := G.univ_cellIdx_nonempty
    exact ⟨c0, (mem_clippedCells pOld pEps c0).mpr (by norm_num [pOld, pEps])⟩
  have hwt_pos : ∀ f, 0 < xFaceWeight G hF kF f ∧ 0 < yFaceWeight G hF kF f := fun _ ↦
    ⟨by simp [xFaceWeight_apply, G, hF, kF],
      by simp [yFaceWeight_apply, G, hF, kF]⟩
  refine ⟨G, V, γ, pEps, θ, M, hF, hF, kF, kF, E0, E0, E0, rho1, zeroF, zeroF, zeroF,
    zeroF, zeroF, zeroF, zeroF, zeroF, zeroF, zeroF, zeroF, zeroF, p1, pOld,
    fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
    rfl, rfl, rfl, by norm_num, fun _ _ ↦ rfl,
    one_pos, ⟨by norm_num, by norm_num⟩, by norm_num,
    fun _ ↦ ⟨one_pos, one_pos, le_rfl, le_rfl⟩, hwt_pos, fun _ ↦ one_pos,
    h1, h3, h6, fun _ ↦ le_rfl,
    by rw [hmin]; norm_num [pEps], by rw [hmin]; norm_num [θ, pEps], hcons, hne,
    clippingEnergyError_pos hV_mono hne⟩

/-- **Joint non-vacuity witness (nonlinear Redlich–Kwong EOS)**: concrete `2×2` periodic
Redlich–Kwong (`a₀ = 1 > 0`, `R = 2`, `cᵥ = 1`, `b = 1`, `ρ = 1/2`) modified pressure system
exhibiting unique solvability (`existsUnique_pressureSolution`), global lower bound
(`thm:pos_global`), `M`-selection strict positivity (`cor:pos_strict` with `θ = 1/2`), and
genuine flooring `min_i p_i < pEps`. -/
theorem witness_2x2_redlichKwong_positivity :
    ∃ (G : Grid2D) (V : G.CellIdx → ℝ → ℝ) (R cv bcov a0 ρ s0 pEps θ M α₀ : ℝ)
      (wx wy b p : G.CellIdx → ℝ),
      G.Nx = 2 ∧ G.Ny = 2 ∧
      0 < R ∧ 0 < cv ∧ 0 < bcov ∧ 0 < a0 ∧ 0 < ρ ∧ bcov < 1 / ρ ∧ 0 < s0 ∧
      rkPressure R bcov a0 (s0 ^ 2) (1 / ρ) ≤ pEps ∧
      (∀ c, V c = rkInternalEnergyDensity R cv bcov a0 ρ s0) ∧
      0 < pEps ∧ θ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < M ∧ 0 < α₀ ∧
      (∀ c, ContinuousOn (V c) (Set.Ici pEps)) ∧
      (∀ c, ∀ x ≥ pEps, ∀ y ≥ pEps, x ≤ y → α₀ * (y - x) ≤ V c y - V c x) ∧
      (∀ f, 0 < wx f) ∧ (∀ f, 0 < wy f) ∧
      max 0 (Finset.univ.sup' G.univ_cellIdx_nonempty (fun c ↦ V c pEps) -
        Finset.univ.inf' G.univ_cellIdx_nonempty b) / ((1 - θ) * pEps) ≤ M ∧
      pressureResidual V pEps M (pressureMatrix G wx wy) b p = 0 ∧
      (∀ q, pressureResidual V pEps M (pressureMatrix G wx wy) b q = 0 → q = p) ∧
      Finset.univ.inf' G.univ_cellIdx_nonempty p < pEps ∧
      0 < θ * pEps ∧ θ * pEps ≤ Finset.univ.inf' G.univ_cellIdx_nonempty p := by
  let G : Grid2D :=
    { Nx := 2, Ny := 2, nx_pos := by norm_num, ny_pos := by norm_num,
      dx := 1, dy := 1, dt := 1, dx_pos := one_pos, dy_pos := one_pos, dt_pos := one_pos,
      bc := .periodic }
  let R : ℝ := 2
  let cv : ℝ := 1
  let bcov : ℝ := 1
  let a0 : ℝ := 1
  let ρ : ℝ := 1 / 2
  let s0 : ℝ := 1 / 2
  let pEps : ℝ := 1
  let θ : ℝ := 1 / 2
  have hp0 : rkPressure R bcov a0 (s0 ^ 2) (1 / ρ) ≤ pEps := by
    have hsqrt : Real.sqrt (s0 ^ 2) = s0 := Real.sqrt_sq (by norm_num [s0])
    simp only [rkPressure_apply, rkAttraction_apply, hsqrt]
    norm_num [R, bcov, a0, ρ, s0, pEps]
  have hrk := rkInternalEnergyDensity_continuousOn_and_strongMonotone
    (by norm_num : (0 : ℝ) < s0) (by norm_num : (0 : ℝ) < R) (by norm_num : (0 : ℝ) < cv)
    (by norm_num : (0 : ℝ) < bcov) (by norm_num : (0 : ℝ) < ρ) (by norm_num [ρ, bcov])
    (by norm_num : (0 : ℝ) ≤ a0) hp0
  obtain ⟨hα₀_pos, hV_cont, hV_mono⟩ := hrk
  let V₀ := rkInternalEnergyDensity R cv bcov a0 ρ s0
  let V : G.CellIdx → ℝ → ℝ := fun _ ↦ V₀
  let wx : G.CellIdx → ℝ := fun _ ↦ 1
  let wy : G.CellIdx → ℝ := fun _ ↦ 1
  let b : G.CellIdx → ℝ := fun _ ↦ V₀ pEps - 1
  let M : ℝ := 4
  have hM_choice : max 0 (Finset.univ.sup' G.univ_cellIdx_nonempty (fun c ↦ V c pEps) -
      Finset.univ.inf' G.univ_cellIdx_nonempty b) / ((1 - θ) * pEps) ≤ M := by
    have hsup : Finset.univ.sup' G.univ_cellIdx_nonempty (fun c : G.CellIdx ↦ V c pEps) =
        V₀ pEps :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (fun c : G.CellIdx ↦ V c pEps) G.univ_cellIdx_nonempty.choose_spec)
    have hinf : Finset.univ.inf' G.univ_cellIdx_nonempty b = V₀ pEps - 1 :=
      le_antisymm (Finset.inf'_le b G.univ_cellIdx_nonempty.choose_spec)
        (Finset.le_inf' G.univ_cellIdx_nonempty b fun _ _ ↦ le_rfl)
    rw [hsup, hinf]
    norm_num [θ, pEps, M]
  have hT_psd := pressureMatrix_posSemidef (G := G) (wxFace := wx) (wyFace := wy)
    (fun _ : G.CellIdx ↦ by norm_num) (fun _ : G.CellIdx ↦ by norm_num)
  obtain ⟨p, hsol, huniq⟩ := existsUnique_pressureSolution (by norm_num : (0 : ℝ) < M) hα₀_pos
    (fun _ ↦ hV_cont) (fun _ ↦ hV_mono) hT_psd b
  have hsum_lt : ∑ c : G.CellIdx, b c < ∑ c : G.CellIdx, V c pEps :=
    Finset.sum_lt_sum (fun c _ ↦ by dsimp [b, V]; linarith)
      ⟨G.univ_cellIdx_nonempty.choose, G.univ_cellIdx_nonempty.choose_spec, by
        dsimp [b, V]; linarith⟩
  have : Nonempty G.CellIdx := G.cellIdx_nonempty
  have hlt_pEps := pressure_min_lt_pEps_of_sum_lt (pressureMatrix_colSum_zero G wx wy)
    (fun _ q hq ↦ by
      have hm := hV_mono pEps le_rfl q hq hq
      linarith)
    hsum_lt hsol
  obtain ⟨hθp_pos, hθp_le, _⟩ := pressureMatrix_strict_pos_of_slope_ge G
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) V one_pos (by norm_num) (by norm_num)
    (by norm_num) hM_choice hsol
  refine ⟨G, V, R, cv, bcov, a0, ρ, s0, pEps, θ, M, _, wx, wy, b, p,
    rfl, rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [ρ, bcov], by norm_num, hp0, fun _ ↦ rfl,
    one_pos, ⟨by norm_num, by norm_num⟩, by norm_num, hα₀_pos,
    fun _ ↦ hV_cont, fun _ ↦ hV_mono, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    hM_choice, hsol, huniq, hlt_pEps, hθp_pos, hθp_le⟩

end ClippingContrastAndWitnesses

end Papers.arxiv_2608_15837
