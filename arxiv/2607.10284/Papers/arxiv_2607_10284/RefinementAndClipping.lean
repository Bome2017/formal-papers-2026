module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sing-Yun Wu, Sheng Yun Wu, I-Min Chiang,
   Tai-Yue Li, "Rank-Refined Quantum-Behaved Particle Swarm Optimization for Quantum Molecular
   Generation", arXiv:2607.10284, https://arxiv.org/abs/2607.10284. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Papers.arxiv_2607_10284.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sobol Box Rescaling, Fitness-Guided Refinement, and Box-Clipping Geometry

This module establishes the geometric and measure-theoretic properties of:
1. Sobol box initialization `x_i^0 = ℓ + s_i ⊙ (u - ℓ)` (Section 3.2, Eq. (6), lines 108–117),
2. the fitness-guided attractor `m̃^t` with threshold-gated validity and uniqueness elites
   (Section 3.4, Eqs. (10)–(11), lines 165–197), and
3. coordinatewise box clipping onto the feasible parameter domain `Ω` (Section 3.4, line 197),
from `arXiv:2607.10284` (`main.tex`). All results hold
unconditionally under standard Lean axioms.

## Main results

* `ParamBox.convex_toSet`, `sobolRescale_mem_box`, `sobolRescale_bijOn`,
  `sobolRescale_coord_uniform_law`: convexity of `Ω`, bijectivity of Eq. (6) from `[0, 1]^D`
  onto `Ω`, and exact pushforward of `U(0, 1)` to `U(ℓ_d, u_d)`.
* `guidedAttractor_mem_convexHull`, `guidedAttractor_mem_box`,
  `guidedAttractor_of_neither_active`, `guidedAttractor_indep_xV_of_lt`,
  `guidedAttractor_indep_xU_of_lt`, `paperRefinementConfig_primary_weight_bounds`:
  convex-hull invariance, exact four-regime gating, independence from below-threshold elites,
  and `[0.70, 1]` dominance of `m_RR^t` under the paper's experimental weights.
* `boxClip_mem`, `boxClip_eq_self_of_mem`, `boxClip_lipschitzWith`,
  `boxClip_variational_ineq`, `boxClip_nearest_point`: non-expansiveness (`1`-Lipschitz) and
  exact Euclidean metric projection characterization of box clipping onto `Ω`.
-/

public section

namespace Papers.arxiv_2607_10284

open scoped BigOperators RealInnerProductSpace

/-! ### Convexity of `ParamBox` and Sobol Rescaling (Section 3.2, Eq. 6) -/

/-- Every rectangular parameter box `B.toSet` is convex in `EuclideanSpace ℝ (Fin D)`. -/
theorem ParamBox.convex_toSet {D : ℕ} (B : ParamBox D) : Convex ℝ B.toSet := by
  intro x hx y hy a b ha hb hab
  rw [ParamBox.mem_toSet, ParamBox.mem_iff] at hx hy ⊢
  intro d
  obtain ⟨hxl, hxu⟩ := hx d
  obtain ⟨hyl, hyu⟩ := hy d
  change B.lower d ≤ a * x d + b * y d ∧ a * x d + b * y d ≤ B.upper d
  constructor
  · calc
      B.lower d = (a + b) * B.lower d := by rw [hab, one_mul]
      _ = a * B.lower d + b * B.lower d := add_mul a b (B.lower d)
      _ ≤ a * x d + b * y d :=
        add_le_add (mul_le_mul_of_nonneg_left hxl ha) (mul_le_mul_of_nonneg_left hyl hb)
  · calc
      a * x d + b * y d ≤ a * B.upper d + b * B.upper d :=
        add_le_add (mul_le_mul_of_nonneg_left hxu ha) (mul_le_mul_of_nonneg_left hyu hb)
      _ = (a + b) * B.upper d := (add_mul a b (B.upper d)).symm
      _ = B.upper d := by rw [hab, one_mul]

/-- Any unit-cube point `s ∈ [0, 1]^D` is mapped by `sobolRescale B` into the parameter box `B`
(`main.tex`, Section 3.2, Eq. (6)). -/
theorem sobolRescale_mem_box {D : ℕ} (B : ParamBox D) {s : EuclideanSpace ℝ (Fin D)}
    (hs : ∀ d : Fin D, s d ∈ Set.Icc (0 : ℝ) 1) :
    B.mem (sobolRescale B s) := by
  rw [ParamBox.mem_iff]
  intro d
  rw [sobolRescale_apply]
  have hle : 0 ≤ B.upper d - B.lower d := sub_nonneg.mpr (B.lower_le d)
  have hsd := hs d
  constructor <;> nlinarith [hsd.1, hsd.2]

/-- Coordinatewise exact distance scaling of `sobolRescale`. -/
theorem sobolRescale_coord_abs_sub {D : ℕ} (B : ParamBox D)
    (s₁ s₂ : EuclideanSpace ℝ (Fin D)) (d : Fin D) :
    |sobolRescale B s₁ d - sobolRescale B s₂ d| =
      (B.upper d - B.lower d) * |s₁ d - s₂ d| := by
  rw [sobolRescale_apply, sobolRescale_apply]
  have hsub :
      B.lower d + s₁ d * (B.upper d - B.lower d) -
        (B.lower d + s₂ d * (B.upper d - B.lower d)) =
      (B.upper d - B.lower d) * (s₁ d - s₂ d) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (B.lower_le d))]

/-- When every box coordinate is non-degenerate (`ℓ_d < u_d`), `sobolRescale B` is a bijection
from the unit cube `[0, 1]^D` onto `B.toSet` (`main.tex`, Section 3.2, Eq. (6)). -/
theorem sobolRescale_bijOn {D : ℕ} (B : ParamBox D) (hstrict : ∀ d : Fin D, B.lower d < B.upper d) :
    Set.BijOn (sobolRescale B) {s : EuclideanSpace ℝ (Fin D) | ∀ d, s d ∈ Set.Icc (0 : ℝ) 1}
      B.toSet := by
  refine ⟨fun s hs ↦ (ParamBox.mem_toSet B).mpr (sobolRescale_mem_box B hs), ?_, ?_⟩
  · intro s₁ _ s₂ _ heq
    ext d
    have hd : sobolRescale B s₁ d = sobolRescale B s₂ d := by rw [heq]
    rw [sobolRescale_apply, sobolRescale_apply] at hd
    have hpos : 0 < B.upper d - B.lower d := sub_pos.mpr (hstrict d)
    nlinarith
  · intro x hx
    rw [ParamBox.mem_toSet, ParamBox.mem_iff] at hx
    let s : EuclideanSpace ℝ (Fin D) :=
      (EuclideanSpace.equiv (Fin D) ℝ).symm
        (fun d ↦ (x d - B.lower d) / (B.upper d - B.lower d))
    refine ⟨s, ?_, ?_⟩
    · intro d
      have hpos : 0 < B.upper d - B.lower d := sub_pos.mpr (hstrict d)
      have hxd := hx d
      change (x d - B.lower d) / (B.upper d - B.lower d) ∈ Set.Icc (0 : ℝ) 1
      constructor
      · exact div_nonneg (sub_nonneg.mpr hxd.1) hpos.le
      · exact (div_le_one hpos).mpr (sub_le_sub_right hxd.2 (B.lower d))
    · ext d
      rw [sobolRescale_apply]
      have hne : B.upper d - B.lower d ≠ 0 := ne_of_gt (sub_pos.mpr (hstrict d))
      change B.lower d + (x d - B.lower d) / (B.upper d - B.lower d) * (B.upper d - B.lower d) =
        x d
      field_simp [hne]
      ring

/-- Coordinatewise law preservation under Sobol affine rescaling: pushing `U(0, 1)` forward by
`s ↦ ℓ_d + s * (u_d - ℓ_d)` yields `U(ℓ_d, u_d)` whenever `ℓ_d < u_d`. -/
theorem sobolRescale_coord_uniform_law {D : ℕ} (B : ParamBox D) {d : Fin D}
    (hlt : B.lower d < B.upper d) :
    (TauCeti.Probability.uniformMeasure 0 1).map
        (fun s : ℝ ↦ B.lower d + s * (B.upper d - B.lower d)) =
      TauCeti.Probability.uniformMeasure (B.lower d) (B.upper d) := by
  have hfun : (fun s : ℝ ↦ B.lower d + s * (B.upper d - B.lower d)) =
      (fun s : ℝ ↦ B.lower d + (B.upper d - B.lower d) * s) := by
    funext s
    ring
  rw [hfun]
  exact TauCeti.Probability.map_uniformMeasure_affine hlt

/-! ### Fitness-Guided Refinement Attractor (Section 3.4, Eqs. 10–11) -/

/-- Convex-hull membership of the fitness-guided attractor: for any threshold values `uV`, `vU`,
`m̃^t ∈ convexHull ℝ {m_RR^t, x_V^t, x_U^t}` (`main.tex`, Section 3.4, Eq. (10)). -/
theorem guidedAttractor_mem_convexHull {D : ℕ} (cfg : RefinementConfig)
    (mRR xV xU : EuclideanSpace ℝ (Fin D)) (uV vU : ℝ) :
    guidedAttractor cfg mRR xV xU uV vU ∈ convexHull ℝ ({mRR, xV, xU} : Set _) := by
  let w : Fin 3 → ℝ :=
    ![cfg.wRR, validityIndicator cfg.τU uV * cfg.wV, uniquenessIndicator cfg.τV vU * cfg.wU]
  let z : Fin 3 → EuclideanSpace ℝ (Fin D) := ![mRR, xV, xU]
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact cfg.wRR_pos.le
    · exact mul_nonneg (validityIndicator_nonneg _ _) cfg.wV_nonneg
    · exact mul_nonneg (uniquenessIndicator_nonneg _ _) cfg.wU_nonneg
  have hwsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = guidedAttractorDenom cfg uV vU := by
    rw [Fin.sum_univ_three, guidedAttractorDenom_eq]
    rfl
  have hcm : Finset.univ.centerMass w z = guidedAttractor cfg mRR xV xU uV vU := by
    rw [Finset.centerMass, hwsum, guidedAttractor_eq, Fin.sum_univ_three]
    rfl
  rw [← hcm]
  refine Finset.centerMass_mem_convexHull Finset.univ hw0 ?_ ?_
  · rw [hwsum]
    exact guidedAttractorDenom_pos cfg uV vU
  · intro i _
    fin_cases i <;> simp [z]

/-- Box invariance of `guidedAttractor`: if `m_RR^t`, `x_V^t`, and `x_U^t` all lie in `B`, then
`m̃^t` also lies in `B` (`main.tex`, Section 3.4, Eq. (10)). -/
theorem guidedAttractor_mem_box {D : ℕ} (B : ParamBox D) (cfg : RefinementConfig)
    {mRR xV xU : EuclideanSpace ℝ (Fin D)} (hm : B.mem mRR) (hV : B.mem xV) (hU : B.mem xU)
    (uV vU : ℝ) :
    B.mem (guidedAttractor cfg mRR xV xU uV vU) := by
  have hsub : ({mRR, xV, xU} : Set (EuclideanSpace ℝ (Fin D))) ⊆ B.toSet := by
    intro x hx
    rw [ParamBox.mem_toSet]
    rcases hx with rfl | rfl | rfl
    · exact hm
    · exact hV
    · exact hU
  exact (ParamBox.mem_toSet B).mp
    ((convexHull_min hsub B.convex_toSet) (guidedAttractor_mem_convexHull cfg mRR xV xU uV vU))

/-- Exact fallback when neither auxiliary elite clears its complementary threshold:
`m̃^t = m_RR^t` (`main.tex`, Section 3.4, Eqs. (10)–(11)). -/
theorem guidedAttractor_of_neither_active {D : ℕ} (cfg : RefinementConfig)
    (mRR xV xU : EuclideanSpace ℝ (Fin D)) {uV vU : ℝ}
    (hu : uV < cfg.τU) (hv : vU < cfg.τV) :
    guidedAttractor cfg mRR xV xU uV vU = mRR := by
  rw [guidedAttractor_eq, guidedAttractorDenom_eq,
    validityIndicator_of_lt hu, uniquenessIndicator_of_lt hv]
  have hne : cfg.wRR ≠ 0 := ne_of_gt cfg.wRR_pos
  simp [hne]

/-- Mode-collapse guard (`main.tex`, Section 3.4, line 197): when `U(x_V^t) < τ_U`, the guided
attractor is completely independent of the validity elite `x_V^t`. -/
theorem guidedAttractor_indep_xV_of_lt {D : ℕ} (cfg : RefinementConfig)
    (mRR xV xV' xU : EuclideanSpace ℝ (Fin D)) {uV : ℝ} (hu : uV < cfg.τU) (vU : ℝ) :
    guidedAttractor cfg mRR xV xU uV vU = guidedAttractor cfg mRR xV' xU uV vU := by
  rw [guidedAttractor_eq, guidedAttractor_eq, validityIndicator_of_lt hu]
  simp

/-- Invalid-elite guard (`main.tex`, Section 3.4, line 197): when `V(x_U^t) < τ_V`, the guided
attractor is completely independent of the uniqueness elite `x_U^t`. -/
theorem guidedAttractor_indep_xU_of_lt {D : ℕ} (cfg : RefinementConfig)
    (mRR xV xU xU' : EuclideanSpace ℝ (Fin D)) (uV : ℝ) {vU : ℝ} (hv : vU < cfg.τV) :
    guidedAttractor cfg mRR xV xU uV vU = guidedAttractor cfg mRR xV xU' uV vU := by
  rw [guidedAttractor_eq, guidedAttractor_eq, uniquenessIndicator_of_lt hv]
  simp

/-- Exact closed form when only the validity-oriented elite is active (`U(x_V) ≥ τ_U`,
`V(x_U) < τ_V`). -/
theorem guidedAttractor_of_only_V_active {D : ℕ} (cfg : RefinementConfig)
    (mRR xV xU : EuclideanSpace ℝ (Fin D)) {uV vU : ℝ}
    (hu : cfg.τU ≤ uV) (hv : vU < cfg.τV) :
    guidedAttractor cfg mRR xV xU uV vU =
      (cfg.wRR + cfg.wV)⁻¹ • (cfg.wRR • mRR + cfg.wV • xV) := by
  rw [guidedAttractor_eq, guidedAttractorDenom_eq,
    validityIndicator_of_ge hu, uniquenessIndicator_of_lt hv]
  simp

/-- Exact closed form when only the uniqueness-oriented elite is active (`U(x_V) < τ_U`,
`V(x_U) ≥ τ_V`). -/
theorem guidedAttractor_of_only_U_active {D : ℕ} (cfg : RefinementConfig)
    (mRR xV xU : EuclideanSpace ℝ (Fin D)) {uV vU : ℝ}
    (hu : uV < cfg.τU) (hv : cfg.τV ≤ vU) :
    guidedAttractor cfg mRR xV xU uV vU =
      (cfg.wRR + cfg.wU)⁻¹ • (cfg.wRR • mRR + cfg.wU • xU) := by
  rw [guidedAttractor_eq, guidedAttractorDenom_eq,
    validityIndicator_of_lt hu, uniquenessIndicator_of_ge hv]
  simp

/-- Exact closed form when both auxiliary elites are active (`U(x_V) ≥ τ_U`, `V(x_U) ≥ τ_V`). -/
theorem guidedAttractor_of_both_active {D : ℕ} (cfg : RefinementConfig)
    (mRR xV xU : EuclideanSpace ℝ (Fin D)) {uV vU : ℝ}
    (hu : cfg.τU ≤ uV) (hv : cfg.τV ≤ vU) :
    guidedAttractor cfg mRR xV xU uV vU =
      (cfg.wRR + cfg.wV + cfg.wU)⁻¹ • (cfg.wRR • mRR + cfg.wV • xV + cfg.wU • xU) := by
  rw [guidedAttractor_eq, guidedAttractorDenom_eq,
    validityIndicator_of_ge hu, uniquenessIndicator_of_ge hv]
  simp

/-- Under the paper's refinement weights (`w_RR = 0.70`, `w_V = w_U = 0.15`, `τ_U = τ_V = 0.5`;
`main.tex`, line 197), when both elites activate the denominator equals `1` and `m̃^t` is an
unnormalized convex combination `0.70 • m_RR + 0.15 • x_V + 0.15 • x_U`. -/
theorem paperRefinementConfig_of_both_active {D : ℕ}
    (mRR xV xU : EuclideanSpace ℝ (Fin D)) {uV vU : ℝ}
    (hu : (1 / 2 : ℝ) ≤ uV) (hv : (1 / 2 : ℝ) ≤ vU) :
    guidedAttractor paperRefinementConfig mRR xV xU uV vU =
      (7 / 10 : ℝ) • mRR + (3 / 20 : ℝ) • xV + (3 / 20 : ℝ) • xU := by
  have hu' : paperRefinementConfig.τU ≤ uV := by
    rw [paperRefinementConfig_τU]
    exact hu
  have hv' : paperRefinementConfig.τV ≤ vU := by
    rw [paperRefinementConfig_τV]
    exact hv
  rw [guidedAttractor_of_both_active paperRefinementConfig mRR xV xU hu' hv',
    paperRefinementConfig_wRR, paperRefinementConfig_wV, paperRefinementConfig_wU]
  norm_num

/-- Dominance of the RR mean-best under the paper's experimental weights (`main.tex`, line 197):
for all `(uV, vU)`, the normalized weight on `m_RR^t` lies in `[0.70, 1]`. -/
theorem paperRefinementConfig_primary_weight_bounds (uV vU : ℝ) :
    (7 / 10 : ℝ) ≤ paperRefinementConfig.wRR / guidedAttractorDenom paperRefinementConfig uV vU ∧
    paperRefinementConfig.wRR / guidedAttractorDenom paperRefinementConfig uV vU ≤ 1 := by
  have hpos : 0 < guidedAttractorDenom paperRefinementConfig uV vU :=
    guidedAttractorDenom_pos paperRefinementConfig uV vU
  have hge : paperRefinementConfig.wRR ≤ guidedAttractorDenom paperRefinementConfig uV vU := by
    rw [guidedAttractorDenom_eq]
    have h1 : 0 ≤ validityIndicator paperRefinementConfig.τU uV * paperRefinementConfig.wV :=
      mul_nonneg (validityIndicator_nonneg _ _) paperRefinementConfig.wV_nonneg
    have h2 : 0 ≤ uniquenessIndicator paperRefinementConfig.τV vU * paperRefinementConfig.wU :=
      mul_nonneg (uniquenessIndicator_nonneg _ _) paperRefinementConfig.wU_nonneg
    linarith
  have hle : guidedAttractorDenom paperRefinementConfig uV vU ≤ 1 := by
    rw [guidedAttractorDenom_eq]
    have h1 : validityIndicator paperRefinementConfig.τU uV * paperRefinementConfig.wV ≤
        paperRefinementConfig.wV := by
      have hi := validityIndicator_le_one paperRefinementConfig.τU uV
      have hw := paperRefinementConfig.wV_nonneg
      nlinarith
    have h2 : uniquenessIndicator paperRefinementConfig.τV vU * paperRefinementConfig.wU ≤
        paperRefinementConfig.wU := by
      have hi := uniquenessIndicator_le_one paperRefinementConfig.τV vU
      have hw := paperRefinementConfig.wU_nonneg
      nlinarith
    have hwsum : paperRefinementConfig.wRR + paperRefinementConfig.wV +
        paperRefinementConfig.wU = 1 := by
      rw [paperRefinementConfig_wRR, paperRefinementConfig_wV, paperRefinementConfig_wU]
      norm_num
    linarith
  constructor
  · rw [le_div_iff₀ hpos, paperRefinementConfig_wRR]
    nlinarith
  · exact (div_le_one hpos).mpr hge

/-! ### Box-Clipping Projection Geometry (Section 3.4, line 197) -/

/-- Every clipped vector `boxClip B x` lies inside the feasible box `B`. -/
theorem boxClip_mem {D : ℕ} (B : ParamBox D) (x : EuclideanSpace ℝ (Fin D)) :
    B.mem (boxClip B x) := by
  rw [ParamBox.mem_iff]
  intro d
  rw [boxClip_apply]
  exact (Set.projIcc (B.lower d) (B.upper d) (B.lower_le d) (x d)).property

/-- Points already in `B` are fixed by `boxClip B`. -/
theorem boxClip_eq_self_of_mem {D : ℕ} (B : ParamBox D) {x : EuclideanSpace ℝ (Fin D)}
    (hx : B.mem x) :
    boxClip B x = x := by
  rw [ParamBox.mem_iff] at hx
  ext d
  rw [boxClip_apply, Set.projIcc_of_mem (B.lower_le d) (hx d)]

/-- Box clipping is idempotent: `boxClip B (boxClip B x) = boxClip B x`. -/
theorem boxClip_idem {D : ℕ} (B : ParamBox D) (x : EuclideanSpace ℝ (Fin D)) :
    boxClip B (boxClip B x) = boxClip B x :=
  boxClip_eq_self_of_mem B (boxClip_mem B x)

/-- Box clipping is `1`-Lipschitz (non-expansive) in `EuclideanSpace ℝ (Fin D)`. -/
theorem boxClip_lipschitzWith {D : ℕ} (B : ParamBox D) :
    LipschitzWith 1 (boxClip B) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  refine Finset.sum_le_sum fun d _ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, boxClip_apply, boxClip_apply]
  have habs :
      |(Set.projIcc (B.lower d) (B.upper d) (B.lower_le d) (x d) : ℝ) -
        (Set.projIcc (B.lower d) (B.upper d) (B.lower_le d) (y d) : ℝ)| ≤ |x d - y d| := by
    have hlip := (LipschitzWith.projIcc (B.lower_le d)).dist_le_mul (x d) (y d)
    simpa [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] using hlip
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Projection variational inequality for `boxClip B`: for every `x ∈ ℝ^D` and every feasible
`y ∈ B`, `inner ℝ (x - boxClip B x) (y - boxClip B x) ≤ 0`. -/
theorem boxClip_variational_ineq {D : ℕ} (B : ParamBox D) (x : EuclideanSpace ℝ (Fin D))
    {y : EuclideanSpace ℝ (Fin D)} (hy : B.mem y) :
    inner ℝ (x - boxClip B x) (y - boxClip B x) ≤ 0 := by
  rw [ParamBox.mem_iff] at hy
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun d _ ↦ ?_
  change (y d - boxClip B x d) * (x d - boxClip B x d) ≤ 0
  rw [boxClip_apply]
  have hyd := hy d
  by_cases hlow : x d ≤ B.lower d
  · rw [Set.projIcc_of_le_left (B.lower_le d) hlow]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyd.1) (sub_nonpos.mpr hlow)
  · by_cases hhigh : B.upper d ≤ x d
    · rw [Set.projIcc_of_right_le (B.lower_le d) hhigh]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hyd.2) (sub_nonneg.mpr hhigh)
    · have hmem : x d ∈ Set.Icc (B.lower d) (B.upper d) := ⟨le_of_not_ge hlow, le_of_not_ge hhigh⟩
      rw [Set.projIcc_of_mem (B.lower_le d) hmem]
      simp

/-- Nearest-point optimality: `boxClip B x` is the closest point in `B` to `x` in Euclidean norm
(`main.tex`, Section 3.4, line 197). -/
theorem boxClip_nearest_point {D : ℕ} (B : ParamBox D) (x : EuclideanSpace ℝ (Fin D))
    {y : EuclideanSpace ℝ (Fin D)} (hy : B.mem y) :
    ‖x - boxClip B x‖ ≤ ‖x - y‖ := by
  have hsq : ‖x - boxClip B x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hsplit : x - y = (x - boxClip B x) - (y - boxClip B x) := by abel
    have hexp : ‖x - y‖ ^ 2 =
        ‖x - boxClip B x‖ ^ 2 - 2 * inner ℝ (x - boxClip B x) (y - boxClip B x) +
          ‖y - boxClip B x‖ ^ 2 := by
      rw [hsplit, norm_sub_sq_real]
    have hvi := boxClip_variational_ineq B x hy
    have hnn : 0 ≤ ‖y - boxClip B x‖ ^ 2 := sq_nonneg _
    linarith
  nlinarith [norm_nonneg (x - boxClip B x), norm_nonneg (x - y)]

end Papers.arxiv_2607_10284

end
