module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Hegde, Jon Cockayne, Chris. J. Oates,
   "Extrapolating from Regularised Solutions for Solving Ill-Conditioned Linear Systems in
   Machine Learning", arXiv:2606.30328 (v1), https://arxiv.org/abs/2606.30328. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30328.SpectralNugget
public import Papers.arxiv_2606_30328.PolynomialExtrapolation
public import Papers.arxiv_2606_30328.ParametricDifferentiation
public import Papers.arxiv_2606_30328.ErrorBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Adaptive Nugget Selection (`\eqref{eq: criterion}`), Scaling Regimes, and Geometric Designs

For `arXiv:2606.30328v1` (*Extrapolating from Regularised Solutions for Solving Ill-Conditioned
Linear Systems in Machine Learning* by Disha Hegde, Jon Cockayne, and Chris. J. Oates), this
module formalizes the adaptive nugget-selection criterion `\eqref{eq: criterion}` (Section 2.4),
existence and uniqueness of the positive solution `h_star > 0`, well-conditioned
`\eqref{eq: hstar well}` and ill-conditioned `\eqref{eq: hstar ill}` scaling bounds,
risk-averseness under finite-sample minimum-eigenvalue underestimation (`02_methodology.tex:183-188`
& Figure 2), the geometric reference grid `geomGrid` (`03_package.tex:12`) and default `m = 1`
linear extrapolation (`λ(0; Σ_ref) = 3`), the condition-number variant `autonugget-cond`
(`A1_moreplots.tex:85-88`), and concrete intended-domain instantiations on squared-exponential
kernel Gram matrices. All proofs are verified under standard Lean axioms.
-/

open Filter Topology
open scoped Polynomial

namespace Papers.arxiv_2606_30328

@[expose] public section

/-! ### 1. Adaptive Nugget-Selection Criterion (`\eqref{eq: criterion}`, Section 2.4) -/

section CriterionExistenceUniqueness

/-- Left-hand side `κ(A + h σ_min I) / h^n` of the nugget-selection criterion
`\eqref{eq: criterion}`. -/
noncomputable def nuggetCriterionLhs {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (σ_min : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber / h ^ n

/-- Definitional formula for `nuggetCriterionLhs`. -/
theorem nuggetCriterionLhs_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (σ_min : ℝ) (n : ℕ) (h : ℝ) :
    nuggetCriterionLhs A σ_min n h =
      (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber / h ^ n :=
  rfl

/-- Right-hand side `((1 + λ(0; Σ_ref)) / λ(0; Σ_ref)) * (σ_max^n / (λ_min(A)^n * ε_MP))`
of the nugget-selection criterion `\eqref{eq: criterion}`. -/
noncomputable def nuggetCriterionRhs {d n : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (p : Fin n → ℝ[X]) (σ_ref : Fin n → ℝ) (σ_max ε_MP : ℝ) : ℝ :=
  ((1 + lebesgueFn p σ_ref 0) / lebesgueFn p σ_ref 0) *
    (σ_max ^ n / (hA.isHermitian.minEigenvalue ^ n * ε_MP))

/-- Definitional formula for `nuggetCriterionRhs`. -/
theorem nuggetCriterionRhs_def {d n : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (p : Fin n → ℝ[X]) (σ_ref : Fin n → ℝ) (σ_max ε_MP : ℝ) :
    nuggetCriterionRhs hA p σ_ref σ_max ε_MP =
      ((1 + lebesgueFn p σ_ref 0) / lebesgueFn p σ_ref 0) *
        (σ_max ^ n / (hA.isHermitian.minEigenvalue ^ n * ε_MP)) :=
  rfl

/-- Balancing equivalence (`02_methodology.tex:160-168`): equating the extrapolation error bound
and the numerical error bound is equivalent to `\eqref{eq: criterion}` when `b ≠ 0`, `h > 0`,
`λ(0; Σ_ref) > 0`, and `ε_MP > 0`. -/
theorem error_balance_iff_nuggetCriterion {d n : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {b : Fin d → ℝ} (hb : b ≠ 0)
    (p : Fin n → ℝ[X]) (σ_ref : Fin n → ℝ) {σ_min σ_max ε_MP h : ℝ}
    (hleb : 0 < lebesgueFn p σ_ref 0) (hε : 0 < ε_MP) (hh : 0 < h) :
    (1 + lebesgueFn p σ_ref 0) * σ_max ^ n *
        hA.isHermitian.minEigenvalue⁻¹ ^ (n + 1) * ‖WithLp.toLp 2 b‖ * h ^ n =
      lebesgueFn p σ_ref 0 * ε_MP *
        (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber *
        hA.isHermitian.minEigenvalue⁻¹ * ‖WithLp.toLp 2 b‖ ↔
      nuggetCriterionLhs A σ_min n h = nuggetCriterionRhs hA p σ_ref σ_max ε_MP := by
  have hb2 : ‖WithLp.toLp 2 b‖ ≠ 0 := by
    intro h0
    apply hb
    ext i
    have hi := norm_le_pi_norm b i
    have hpi : ‖b‖ ≤ 0 := (pi_norm_le_euclideanSpace_norm b).trans h0.le
    exact norm_le_zero_iff.mp (hi.trans hpi)
  have hmin_ne : hA.isHermitian.minEigenvalue ≠ 0 := hA.minEigenvalue_pos.ne'
  have hleb_ne : lebesgueFn p σ_ref 0 ≠ 0 := hleb.ne'
  have hε_ne : ε_MP ≠ 0 := hε.ne'
  have hh_ne : h ^ n ≠ 0 := (pow_pos hh n).ne'
  rw [nuggetCriterionLhs_def, nuggetCriterionRhs_def, pow_succ, inv_pow]
  constructor
  · intro hbal
    field_simp [hh_ne, hleb_ne, hmin_ne, hε_ne]
    have hbal' :
        (1 + lebesgueFn p σ_ref 0) * σ_max ^ n *
          ((hA.isHermitian.minEigenvalue ^ n)⁻¹ * hA.isHermitian.minEigenvalue⁻¹) *
          h ^ n * ‖WithLp.toLp 2 b‖ =
        lebesgueFn p σ_ref 0 * ε_MP *
          (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber *
          hA.isHermitian.minEigenvalue⁻¹ * ‖WithLp.toLp 2 b‖ := by
      simpa [pow_succ, inv_pow, mul_right_comm] using hbal
    have hcancel := mul_right_cancel₀ hb2 hbal'
    have hcancel' :
        (1 + lebesgueFn p σ_ref 0) * σ_max ^ n * (hA.isHermitian.minEigenvalue ^ n)⁻¹ *
          h ^ n * hA.isHermitian.minEigenvalue⁻¹ =
        lebesgueFn p σ_ref 0 * ε_MP *
          (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber *
          hA.isHermitian.minEigenvalue⁻¹ := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hcancel
    have hcancel2 := mul_right_cancel₀ (inv_ne_zero hmin_ne) hcancel'
    have hmul := congrArg (fun x ↦ x * hA.isHermitian.minEigenvalue ^ n) hcancel2
    have hpow_ne : hA.isHermitian.minEigenvalue ^ n ≠ 0 := pow_ne_zero n hmin_ne
    calc
      (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber *
          lebesgueFn p σ_ref 0 * hA.isHermitian.minEigenvalue ^ n * ε_MP
          = (lebesgueFn p σ_ref 0 * ε_MP *
              (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber) *
              hA.isHermitian.minEigenvalue ^ n := by ring
      _ = ((1 + lebesgueFn p σ_ref 0) * σ_max ^ n *
            (hA.isHermitian.minEigenvalue ^ n)⁻¹ * h ^ n) *
            hA.isHermitian.minEigenvalue ^ n := hmul.symm
      _ = h ^ n * (1 + lebesgueFn p σ_ref 0) * σ_max ^ n := by
            field_simp [hpow_ne]
  · intro hcrit
    have hpow_ne : hA.isHermitian.minEigenvalue ^ n ≠ 0 := pow_ne_zero n hmin_ne
    have h1 :
        (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber *
          (lebesgueFn p σ_ref 0 * (hA.isHermitian.minEigenvalue ^ n * ε_MP)) =
        (1 + lebesgueFn p σ_ref 0) * σ_max ^ n * h ^ n := by
      field_simp [hh_ne, hleb_ne, hmin_ne, hε_ne] at hcrit
      linear_combination hcrit
    calc
      (1 + lebesgueFn p σ_ref 0) * σ_max ^ n *
          ((hA.isHermitian.minEigenvalue ^ n)⁻¹ * hA.isHermitian.minEigenvalue⁻¹) *
          ‖WithLp.toLp 2 b‖ * h ^ n
          = ((1 + lebesgueFn p σ_ref 0) * σ_max ^ n * h ^ n) *
              ((hA.isHermitian.minEigenvalue ^ n)⁻¹ * hA.isHermitian.minEigenvalue⁻¹ *
                ‖WithLp.toLp 2 b‖) := by ring
      _ = ((A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber *
            (lebesgueFn p σ_ref 0 * (hA.isHermitian.minEigenvalue ^ n * ε_MP))) *
            ((hA.isHermitian.minEigenvalue ^ n)⁻¹ * hA.isHermitian.minEigenvalue⁻¹ *
              ‖WithLp.toLp 2 b‖) := by rw [← h1]
      _ = lebesgueFn p σ_ref 0 * ε_MP *
            (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber *
            hA.isHermitian.minEigenvalue⁻¹ * ‖WithLp.toLp 2 b‖ := by
            field_simp [hpow_ne]

/-- Closed-form spectral representation of `nuggetCriterionLhs` for positive definite `A`,
`σ_min ≥ 0`, and `h > 0`. -/
theorem nuggetCriterionLhs_eq {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {σ_min h : ℝ} (n : ℕ)
    (hσ_min : 0 ≤ σ_min) (hh : 0 < h) :
    nuggetCriterionLhs A σ_min n h =
      (hA.isHermitian.maxEigenvalue + h * σ_min) /
        ((hA.isHermitian.minEigenvalue + h * σ_min) * h ^ n) := by
  rw [nuggetCriterionLhs_def, l2CondNumber_add_smul_one hA (mul_nonneg hh.le hσ_min),
    div_div]

/-- Continuity of `nuggetCriterionLhs A σ_min n` on `(0, ∞)`. -/
theorem continuousOn_nuggetCriterionLhs {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {σ_min : ℝ} (hσ_min : 0 ≤ σ_min)
    (n : ℕ) :
    ContinuousOn (nuggetCriterionLhs A σ_min n) (Set.Ioi 0) := by
  have heq : Set.EqOn (nuggetCriterionLhs A σ_min n)
      (fun h ↦ (hA.isHermitian.maxEigenvalue + h * σ_min) /
        ((hA.isHermitian.minEigenvalue + h * σ_min) * h ^ n)) (Set.Ioi 0) := fun h hh ↦
    nuggetCriterionLhs_eq hA n hσ_min hh
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun h hh ↦ ?_
  have h1 : 0 < hA.isHermitian.minEigenvalue + h * σ_min :=
    add_pos_of_pos_of_nonneg hA.minEigenvalue_pos (mul_nonneg (Set.mem_Ioi.mp hh).le hσ_min)
  exact mul_ne_zero h1.ne' (pow_pos hh n).ne'

/-- Strict antitonicity of `nuggetCriterionLhs A σ_min n` on `(0, ∞)` for `n ≥ 1` and
`σ_min ≥ 0` (`02_methodology.tex:169`). -/
theorem strictAntiOn_nuggetCriterionLhs {d n : ℕ} [NeZero d] [NeZero n]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {σ_min : ℝ} (hσ_min : 0 ≤ σ_min) :
    StrictAntiOn (nuggetCriterionLhs A σ_min n) (Set.Ioi 0) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  rw [nuggetCriterionLhs_def, nuggetCriterionLhs_def]
  have hκ_le :
      (A + (h₂ * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber ≤
        (A + (h₁ * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber :=
    l2CondNumber_add_smul_one_le_of_le hA (mul_nonneg (Set.mem_Ioi.mp hh₁).le hσ_min)
      (mul_le_mul_of_nonneg_right hlt.le hσ_min)
  have hκ_pos :
      0 < (A + (h₁ * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber :=
    lt_of_lt_of_le zero_lt_one
      (one_le_l2CondNumber_add_smul_one hA (mul_nonneg (Set.mem_Ioi.mp hh₁).le hσ_min))
  have hpow_lt : h₁ ^ n < h₂ ^ n :=
    pow_lt_pow_left₀ hlt (Set.mem_Ioi.mp hh₁).le (NeZero.ne n)
  calc
    (A + (h₂ * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber / h₂ ^ n
        ≤ (A + (h₁ * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber / h₂ ^ n :=
          div_le_div_of_nonneg_right hκ_le (pow_nonneg (Set.mem_Ioi.mp hh₂).le n)
    _ < (A + (h₁ * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber / h₁ ^ n :=
          div_lt_div_of_pos_left hκ_pos (pow_pos hh₁ n) hpow_lt

/-- Divergence to `+∞` as `h → 0⁺` (`02_methodology.tex:169`). -/
theorem tendsto_nuggetCriterionLhs_nhdsWithin_zero {d n : ℕ} [NeZero d] [NeZero n]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {σ_min : ℝ} (hσ_min : 0 ≤ σ_min) :
    Tendsto (nuggetCriterionLhs A σ_min n) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro B
  let M : ℝ := max B 1
  have hpow_nhds : Tendsto (fun h : ℝ ↦ h ^ n) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow (NeZero.ne n)] using (continuous_pow n).tendsto (0 : ℝ)
  have hinv_tendsto : Tendsto (fun h : ℝ ↦ (h ^ n)⁻¹) (𝓝[>] 0) atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hpow_nhds.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun h hh ↦ pow_pos hh n))
  filter_upwards [eventually_nhdsWithin_of_forall fun _ hh ↦ hh,
    hinv_tendsto.eventually_gt_atTop M] with h hh hinv_gt
  have hκ_ge :
      1 ≤ (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber :=
    one_le_l2CondNumber_add_smul_one hA (mul_nonneg hh.le hσ_min)
  rw [nuggetCriterionLhs_def, div_eq_mul_inv]
  calc
    B ≤ M := le_max_left B 1
    _ ≤ (h ^ n)⁻¹ := hinv_gt.le
    _ = 1 * (h ^ n)⁻¹ := (one_mul _).symm
    _ ≤ (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber * (h ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_right hκ_ge (inv_nonneg.mpr (pow_nonneg hh.le n))

/-- Decay to `0` as `h → +∞` (`02_methodology.tex:169`). -/
theorem tendsto_nuggetCriterionLhs_atTop {d n : ℕ} [NeZero d] [NeZero n]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {σ_min : ℝ} (hσ_min : 0 ≤ σ_min) :
    Tendsto (nuggetCriterionLhs A σ_min n) atTop (𝓝 0) := by
  have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hupper : Tendsto (fun h : ℝ ↦ A.l2CondNumber * (h ^ n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop (NeZero.ne n)).inv_tendsto_atTop.const_mul A.l2CondNumber
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    rw [nuggetCriterionLhs_def]
    have hκ_nn :
        0 ≤ (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber :=
      le_trans zero_le_one (one_le_l2CondNumber_add_smul_one hA (mul_nonneg hh.le hσ_min))
    exact div_nonneg hκ_nn (pow_nonneg hh.le n)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    rw [nuggetCriterionLhs_def, div_eq_mul_inv]
    have hκ_le :
        (A + (h * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber ≤ A.l2CondNumber := by
      simpa using l2CondNumber_add_smul_one_le_of_le hA le_rfl (mul_nonneg hh.le hσ_min)
    exact mul_le_mul_of_nonneg_right hκ_le (inv_nonneg.mpr (pow_nonneg hh.le n))

/-- **Existence and uniqueness of `h_star > 0` solving `\eqref{eq: criterion}`**
(`02_methodology.tex:169`): for any positive definite `A`, `n ≥ 1`, `σ_min ≥ 0`, and `C > 0`,
there exists a unique `h_star > 0` such that `κ(A + h_star σ_min I) / h_star^n = C`. -/
theorem existsUnique_nuggetCriterion {d n : ℕ} [NeZero d] [NeZero n]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {σ_min C : ℝ}
    (hσ_min : 0 ≤ σ_min) (hC : 0 < C) :
    ∃! h_star : ℝ, 0 < h_star ∧ nuggetCriterionLhs A σ_min n h_star = C := by
  have hlim0 :=
    (tendsto_nuggetCriterionLhs_nhdsWithin_zero (n := n) hA hσ_min).eventually_gt_atTop C
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hlim0)
  let a : ℝ := δ₀ / 2
  have ha_pos : 0 < a := half_pos hδ₀_pos
  have ha_gt : C < nuggetCriterionLhs A σ_min n a := by
    refine hδ₀ ?_ ha_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]
    exact half_lt_self hδ₀_pos
  have hlimTop := (tendsto_nuggetCriterionLhs_atTop (n := n) hA hσ_min).eventually_lt_const hC
  obtain ⟨B, hB⟩ := eventually_atTop.mp hlimTop
  let b : ℝ := max (a + 1) B
  have hab : a ≤ b := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  have hb_lt : nuggetCriterionLhs A σ_min n b < C := hB b (le_max_right _ _)
  have hcont_ab : ContinuousOn (nuggetCriterionLhs A σ_min n) (Set.Icc a b) :=
    (continuousOn_nuggetCriterionLhs hA hσ_min n).mono
      fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
  obtain ⟨h_star, hh_mem, hh_eq⟩ :=
    intermediate_value_Icc' hab hcont_ab ⟨hb_lt.le, ha_gt.le⟩
  have hh_pos : 0 < h_star := lt_of_lt_of_le ha_pos hh_mem.1
  refine ⟨h_star, ⟨hh_pos, hh_eq⟩, fun h' ⟨hh'_pos, hh'_eq⟩ ↦ ?_⟩
  exact (strictAntiOn_nuggetCriterionLhs (n := n) hA hσ_min).injOn hh'_pos hh_pos
    (hh'_eq.trans hh_eq.symm)

/-- The unique positive solution `h_star > 0` to `\eqref{eq: criterion}`. -/
noncomputable def optimalNuggetScale {d n : ℕ} [NeZero d] [NeZero n]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (σ_min C : ℝ)
    (hσ_min : 0 ≤ σ_min) (hC : 0 < C) : ℝ :=
  (existsUnique_nuggetCriterion (n := n) hA hσ_min hC).choose

/-- `optimalNuggetScale` is strictly positive. -/
theorem optimalNuggetScale_pos {d n : ℕ} [NeZero d] [NeZero n]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (σ_min C : ℝ)
    (hσ_min : 0 ≤ σ_min) (hC : 0 < C) :
    0 < optimalNuggetScale (n := n) hA σ_min C hσ_min hC :=
  (existsUnique_nuggetCriterion (n := n) hA hσ_min hC).choose_spec.1.1

/-- `optimalNuggetScale` solves `\eqref{eq: criterion}`. -/
theorem optimalNuggetScale_spec {d n : ℕ} [NeZero d] [NeZero n]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (σ_min C : ℝ)
    (hσ_min : 0 ≤ σ_min) (hC : 0 < C) :
    nuggetCriterionLhs A σ_min n (optimalNuggetScale (n := n) hA σ_min C hσ_min hC) = C :=
  (existsUnique_nuggetCriterion (n := n) hA hσ_min hC).choose_spec.1.2

/-- Uniqueness characterization of `optimalNuggetScale`. -/
theorem optimalNuggetScale_unique {d n : ℕ} [NeZero d] [NeZero n]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (σ_min C h : ℝ)
    (hσ_min : 0 ≤ σ_min) (hC : 0 < C) (hh : 0 < h)
    (heq : nuggetCriterionLhs A σ_min n h = C) :
    h = optimalNuggetScale (n := n) hA σ_min C hσ_min hC :=
  (existsUnique_nuggetCriterion (n := n) hA hσ_min hC).choose_spec.2 h ⟨hh, heq⟩

/-- Antitonicity of `optimalNuggetScale` with respect to the right-hand side `C`:
smaller `C` requires a larger nugget scale `h_star`. -/
theorem optimalNuggetScale_le_of_le {d n : ℕ} [NeZero d] [NeZero n]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {σ_min C₁ C₂ : ℝ}
    (hσ_min : 0 ≤ σ_min) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hle : C₁ ≤ C₂) :
    optimalNuggetScale (n := n) hA σ_min C₂ hσ_min hC₂ ≤
      optimalNuggetScale (n := n) hA σ_min C₁ hσ_min hC₁ := by
  by_contra hgt
  push Not at hgt
  have h1 := optimalNuggetScale_spec (n := n) hA σ_min C₁ hσ_min hC₁
  have h2 := optimalNuggetScale_spec (n := n) hA σ_min C₂ hσ_min hC₂
  have hlt := strictAntiOn_nuggetCriterionLhs (n := n) hA hσ_min
    (optimalNuggetScale_pos (n := n) hA σ_min C₁ hσ_min hC₁)
    (optimalNuggetScale_pos (n := n) hA σ_min C₂ hσ_min hC₂) hgt
  linarith

end CriterionExistenceUniqueness

/-! ### 2. Well-Conditioned (`\eqref{eq: hstar well}`), Ill-Conditioned (`\eqref{eq: hstar ill}`),
and Risk-Averse Eigenvalue Estimation Bounds -/

section ScalingAndRiskAverseness

/-- **Well-conditioned scaling bounds (`\eqref{eq: hstar well}`, `02_methodology.tex:170-173`)**:
any `h_star > 0` satisfying `\eqref{eq: criterion}` satisfies the two-sided explicit bounds
`((λ(0)/(1 + λ(0))) * ε_MP)^(1/n) * (λ_min(A)/σ_max) ≤ h_star` and
`h_star ≤ ((λ(0)/(1 + λ(0))) * ε_MP * κ(A))^(1/n) * (λ_min(A)/σ_max)`. -/
theorem hstar_well_conditioned_bounds {d n : ℕ} [NeZero d] [NeZero n]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (p : Fin n → ℝ[X]) (σ_ref : Fin n → ℝ) {σ_min σ_max ε_MP h_star : ℝ}
    (hσ_min : 0 ≤ σ_min) (hσ_max : 0 < σ_max)
    (hleb : 0 < lebesgueFn p σ_ref 0) (hε : 0 < ε_MP) (hh : 0 < h_star)
    (hcrit : nuggetCriterionLhs A σ_min n h_star = nuggetCriterionRhs hA p σ_ref σ_max ε_MP) :
    ((lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) * ε_MP) ^ ((n : ℝ)⁻¹) *
        (hA.isHermitian.minEigenvalue / σ_max) ≤ h_star ∧
      h_star ≤
        ((lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) * ε_MP * A.l2CondNumber) ^
          ((n : ℝ)⁻¹) * (hA.isHermitian.minEigenvalue / σ_max) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  set m_eig : ℝ := hA.isHermitian.minEigenvalue
  have hmin_pos : 0 < m_eig := hA.minEigenvalue_pos
  have hκ_ge1 :
      1 ≤ (A + (h_star * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber :=
    one_le_l2CondNumber_add_smul_one hA (mul_nonneg hh.le hσ_min)
  have hκ_leA :
      (A + (h_star * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber ≤ A.l2CondNumber := by
    simpa using l2CondNumber_add_smul_one_le_of_le hA le_rfl (mul_nonneg hh.le hσ_min)
  have hκ_A_pos : 0 < A.l2CondNumber := lt_of_lt_of_le zero_lt_one (hκ_ge1.trans hκ_leA)
  have hpow_eq :
      h_star ^ n =
        (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) * ε_MP *
          (A + (h_star * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber *
          (m_eig / σ_max) ^ n := by
    rw [nuggetCriterionLhs_def, nuggetCriterionRhs_def] at hcrit
    have h1L : 0 < 1 + lebesgueFn p σ_ref 0 := by linarith
    have h1L_ne : 1 + lebesgueFn p σ_ref 0 ≠ 0 := h1L.ne'
    have hleb_ne : lebesgueFn p σ_ref 0 ≠ 0 := hleb.ne'
    have hσ_ne : σ_max ^ n ≠ 0 := (pow_pos hσ_max n).ne'
    have hh_ne : h_star ^ n ≠ 0 := (pow_pos hh n).ne'
    have hmin_ne : m_eig ^ n ≠ 0 := (pow_pos hmin_pos n).ne'
    have hε_ne : ε_MP ≠ 0 := hε.ne'
    have hmul := congrArg (fun x : ℝ ↦ x * h_star ^ n *
      (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) *
      (m_eig ^ n * ε_MP / σ_max ^ n)) hcrit
    have hL :
        (A + (h_star * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber / h_star ^ n *
          h_star ^ n * (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) *
          (m_eig ^ n * ε_MP / σ_max ^ n) =
        (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) * ε_MP *
          (A + (h_star * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber *
          (m_eig / σ_max) ^ n := by
      rw [div_pow]
      field_simp [h1L_ne, hleb_ne, hσ_ne, hh_ne, hmin_ne, hε_ne]
    have hR :
        ((1 + lebesgueFn p σ_ref 0) / lebesgueFn p σ_ref 0) *
          (σ_max ^ n / (hA.isHermitian.minEigenvalue ^ n * ε_MP)) *
          h_star ^ n * (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) *
          (m_eig ^ n * ε_MP / σ_max ^ n) = h_star ^ n := by
      change ((1 + lebesgueFn p σ_ref 0) / lebesgueFn p σ_ref 0) *
          (σ_max ^ n / (m_eig ^ n * ε_MP)) *
          h_star ^ n * (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) *
          (m_eig ^ n * ε_MP / σ_max ^ n) = h_star ^ n
      field_simp [h1L_ne, hleb_ne, hσ_ne, hh_ne, hmin_ne, hε_ne]
    exact (hL.symm.trans (hmul.trans hR)).symm
  have hpow_lower :
      ((lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) * ε_MP) *
        (m_eig / σ_max) ^ n ≤ h_star ^ n := by
    rw [hpow_eq]
    have hfac_nn : 0 ≤ (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) * ε_MP := by
      positivity
    have hratio_nn : 0 ≤ (m_eig / σ_max) ^ n := by positivity
    calc
      (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) * ε_MP *
          (m_eig / σ_max) ^ n
          = (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) * ε_MP * 1 *
              (m_eig / σ_max) ^ n := by ring
      _ ≤ (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) * ε_MP *
            (A + (h_star * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber *
            (m_eig / σ_max) ^ n := by
            gcongr
  have hpow_upper :
      h_star ^ n ≤
        ((lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) * ε_MP * A.l2CondNumber) *
          (m_eig / σ_max) ^ n := by
    rw [hpow_eq]
    have hfac_nn : 0 ≤ (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) * ε_MP := by
      positivity
    have hratio_nn : 0 ≤ (m_eig / σ_max) ^ n := by positivity
    gcongr
  have h1L : 0 < 1 + lebesgueFn p σ_ref 0 := by linarith
  have hbase1_nn : 0 ≤ (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) * ε_MP := by positivity
  have hbase2_nn :
      0 ≤ (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) * ε_MP * A.l2CondNumber := by
    positivity
  have hratio_nn : 0 ≤ m_eig / σ_max := by positivity
  constructor
  · have hr1 := Real.rpow_le_rpow (by positivity) hpow_lower (inv_nonneg.mpr hn_pos.le)
    rw [Real.mul_rpow hbase1_nn (by positivity),
      Real.pow_rpow_inv_natCast hratio_nn (NeZero.ne n),
      Real.pow_rpow_inv_natCast hh.le (NeZero.ne n)] at hr1
    exact hr1
  · have hr2 := Real.rpow_le_rpow (pow_nonneg hh.le n) hpow_upper (inv_nonneg.mpr hn_pos.le)
    rw [Real.mul_rpow hbase2_nn (by positivity),
      Real.pow_rpow_inv_natCast hratio_nn (NeZero.ne n),
      Real.pow_rpow_inv_natCast hh.le (NeZero.ne n)] at hr2
    exact hr2

/-- **Ill-conditioned / near-singular scaling bounds (`\eqref{eq: hstar ill}`,
`02_methodology.tex:175-178`)**:
when `λ_min(A) ≤ h_star * σ_min ≤ λ_max(A)` (the near-singular regime where the nugget dominates
`λ_min(A)` while staying below `λ_max(A)`), `κ(A + h_star σ_min I)` satisfies
`λ_max(A) / (2 h_star σ_min) ≤ κ(A + h_star σ_min I) ≤ 2 λ_max(A) / (h_star σ_min)`, yielding
two-sided `ε_MP^(1 / (n + 1))` scaling bounds for `h_star`. -/
theorem hstar_ill_conditioned_bounds {d n : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (p : Fin n → ℝ[X]) (σ_ref : Fin n → ℝ) {σ_min σ_max ε_MP h_star : ℝ}
    (hσ_min : 0 < σ_min) (hσ_max : 0 < σ_max)
    (hleb : 0 < lebesgueFn p σ_ref 0) (hε : 0 < ε_MP) (hh : 0 < h_star)
    (hreg_lo : hA.isHermitian.minEigenvalue ≤ h_star * σ_min)
    (hreg_hi : h_star * σ_min ≤ hA.isHermitian.maxEigenvalue)
    (hcrit : nuggetCriterionLhs A σ_min n h_star = nuggetCriterionRhs hA p σ_ref σ_max ε_MP) :
    (((lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) *
        (hA.isHermitian.maxEigenvalue / (2 * σ_min)) *
        (hA.isHermitian.minEigenvalue / σ_max) ^ n) * ε_MP) ^ (((n : ℝ) + 1)⁻¹) ≤ h_star ∧
      h_star ≤
        (((lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) *
            (2 * hA.isHermitian.maxEigenvalue / σ_min) *
            (hA.isHermitian.minEigenvalue / σ_max) ^ n) * ε_MP) ^ (((n : ℝ) + 1)⁻¹) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set m_eig : ℝ := hA.isHermitian.minEigenvalue
  set M_eig : ℝ := hA.isHermitian.maxEigenvalue
  have hmin_pos : 0 < m_eig := hA.minEigenvalue_pos
  have hmax_pos : 0 < M_eig :=
    lt_of_lt_of_le hmin_pos (hreg_lo.trans hreg_hi)
  have hκ_eq := l2CondNumber_add_smul_one hA (mul_nonneg hh.le hσ_min.le)
  have hκ_lo :
      M_eig / (2 * (h_star * σ_min)) ≤
        (A + (h_star * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber := by
    rw [hκ_eq]
    have hden_pos : 0 < m_eig + h_star * σ_min := by linarith
    have hden_le : m_eig + h_star * σ_min ≤ 2 * (h_star * σ_min) := by
      linarith
    calc
      M_eig / (2 * (h_star * σ_min))
          ≤ (M_eig + h_star * σ_min) / (2 * (h_star * σ_min)) := by
            gcongr; linarith
      _ ≤ (M_eig + h_star * σ_min) /
            (m_eig + h_star * σ_min) := by
            exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hκ_hi :
      (A + (h_star * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber ≤
        2 * M_eig / (h_star * σ_min) := by
    rw [hκ_eq]
    have hhs_pos : 0 < h_star * σ_min := mul_pos hh hσ_min
    have hden_ge : h_star * σ_min ≤ m_eig + h_star * σ_min := by linarith
    calc
      (M_eig + h_star * σ_min) /
          (m_eig + h_star * σ_min)
          ≤ (M_eig + h_star * σ_min) / (h_star * σ_min) :=
            div_le_div_of_nonneg_left (by positivity) hhs_pos hden_ge
      _ ≤ (2 * M_eig) / (h_star * σ_min) := by
            gcongr; linarith
  have hpow_eq :
      h_star ^ (n + 1) =
        (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) *
          ((A + (h_star * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber * h_star) *
          (m_eig / σ_max) ^ n * ε_MP := by
    rw [nuggetCriterionLhs_def, nuggetCriterionRhs_def] at hcrit
    have h1L : 0 < 1 + lebesgueFn p σ_ref 0 := by linarith
    have h1L_ne : 1 + lebesgueFn p σ_ref 0 ≠ 0 := h1L.ne'
    have hleb_ne : lebesgueFn p σ_ref 0 ≠ 0 := hleb.ne'
    have hσ_ne : σ_max ^ n ≠ 0 := (pow_pos hσ_max n).ne'
    have hh_ne : h_star ^ n ≠ 0 := (pow_pos hh n).ne'
    have hmin_ne : m_eig ^ n ≠ 0 := (pow_pos hmin_pos n).ne'
    have hε_ne : ε_MP ≠ 0 := hε.ne'
    have hmul := congrArg (fun x : ℝ ↦ x * h_star ^ (n + 1) *
      (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) *
      (m_eig ^ n * ε_MP / σ_max ^ n)) hcrit
    have hL :
        (A + (h_star * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber / h_star ^ n *
          h_star ^ (n + 1) * (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) *
          (m_eig ^ n * ε_MP / σ_max ^ n) =
        (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) *
          ((A + (h_star * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber * h_star) *
          (m_eig / σ_max) ^ n * ε_MP := by
      rw [pow_succ, div_pow]
      field_simp [h1L_ne, hleb_ne, hσ_ne, hh_ne, hmin_ne, hε_ne]
    have hR :
        ((1 + lebesgueFn p σ_ref 0) / lebesgueFn p σ_ref 0) *
          (σ_max ^ n / (hA.isHermitian.minEigenvalue ^ n * ε_MP)) *
          h_star ^ (n + 1) * (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) *
          (m_eig ^ n * ε_MP / σ_max ^ n) = h_star ^ (n + 1) := by
      change ((1 + lebesgueFn p σ_ref 0) / lebesgueFn p σ_ref 0) *
          (σ_max ^ n / (m_eig ^ n * ε_MP)) *
          h_star ^ (n + 1) * (lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) *
          (m_eig ^ n * ε_MP / σ_max ^ n) = h_star ^ (n + 1)
      field_simp [h1L_ne, hleb_ne, hσ_ne, hh_ne, hmin_ne, hε_ne]
    exact (hL.symm.trans (hmul.trans hR)).symm
  have hκh_lo :
      M_eig / (2 * σ_min) ≤
        (A + (h_star * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber * h_star := by
    have h1 := mul_le_mul_of_nonneg_right hκ_lo hh.le
    have hh_ne : h_star ≠ 0 := hh.ne'
    have hσ_ne : σ_min ≠ 0 := hσ_min.ne'
    calc
      M_eig / (2 * σ_min)
          = (M_eig / (2 * (h_star * σ_min))) * h_star := by
            field_simp [hh_ne, hσ_ne]
      _ ≤ (A + (h_star * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber * h_star := h1
  have hκh_hi :
      (A + (h_star * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber * h_star ≤
        2 * M_eig / σ_min := by
    have h1 := mul_le_mul_of_nonneg_right hκ_hi hh.le
    have hh_ne : h_star ≠ 0 := hh.ne'
    have hσ_ne : σ_min ≠ 0 := hσ_min.ne'
    calc
      (A + (h_star * σ_min) • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber * h_star
          ≤ (2 * M_eig / (h_star * σ_min)) * h_star := h1
      _ = 2 * M_eig / σ_min := by field_simp [hh_ne, hσ_ne]
  have h1L : 0 < 1 + lebesgueFn p σ_ref 0 := by linarith
  have hpow_lo :
      ((lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) *
          (M_eig / (2 * σ_min)) *
          (m_eig / σ_max) ^ n) * ε_MP ≤ h_star ^ (n + 1) := by
    rw [hpow_eq]
    gcongr
  have hpow_hi :
      h_star ^ (n + 1) ≤
        ((lebesgueFn p σ_ref 0 / (1 + lebesgueFn p σ_ref 0)) *
            (2 * M_eig / σ_min) *
            (m_eig / σ_max) ^ n) * ε_MP := by
    rw [hpow_eq]
    gcongr
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
  constructor
  · have hr1 := Real.rpow_le_rpow (by positivity) hpow_lo (inv_nonneg.mpr hn1_pos.le)
    nth_rw 2 [← hcast] at hr1
    rw [Real.pow_rpow_inv_natCast hh.le (Nat.succ_ne_zero n)] at hr1
    exact hr1
  · have hr2 := Real.rpow_le_rpow (pow_nonneg hh.le (n + 1)) hpow_hi (inv_nonneg.mpr hn1_pos.le)
    nth_rw 1 [← hcast] at hr2
    rw [Real.pow_rpow_inv_natCast hh.le (Nat.succ_ne_zero n)] at hr2
    exact hr2

/-- **Risk-averseness of the finite-sample minimum-eigenvalue approximation
(`02_methodology.tex:183-188` & Figure 2 caption)**:
approximating `λ_min(A)⁻¹ = sup_{‖v‖₂ = 1} ‖A v‖₂⁻¹` by the finite-sample maximum
`inv_lam_est = sup'_{v ∈ V} ‖A v‖₂⁻¹` satisfies `inv_lam_est ≤ λ_min(A)⁻¹`. Substituting
`inv_lam_est` into `\eqref{eq: criterion}` lowers the RHS `C_est ≤ C_true` and therefore
produces a **larger** (risk-averse) nugget scale `h_star_true ≤ h_star_est`. -/
theorem riskAverse_nuggetScale_of_finite_sample {d n : ℕ} [NeZero d] [NeZero n]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : V.Nonempty)
    (hv : ∀ v ∈ V, ‖v‖ = 1)
    (p : Fin n → ℝ[X]) (σ_ref : Fin n → ℝ) {σ_min σ_max ε_MP : ℝ}
    (hσ_min : 0 ≤ σ_min) (hσ_max : 0 < σ_max)
    (hleb : 0 < lebesgueFn p σ_ref 0) (hε : 0 < ε_MP) :
    let inv_lam_est : ℝ := V.sup' hV fun v ↦ ‖A.toEuclideanLin v‖⁻¹
    let C_true : ℝ :=
      ((1 + lebesgueFn p σ_ref 0) / lebesgueFn p σ_ref 0) *
        (σ_max ^ n * hA.isHermitian.minEigenvalue⁻¹ ^ n / ε_MP)
    let C_est : ℝ :=
      ((1 + lebesgueFn p σ_ref 0) / lebesgueFn p σ_ref 0) *
        (σ_max ^ n * inv_lam_est ^ n / ε_MP)
    0 < C_est ∧ C_est ≤ C_true ∧
      optimalNuggetScale (n := n) hA σ_min C_true hσ_min
          (by
            have hmin_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
            positivity) ≤
        optimalNuggetScale (n := n) hA σ_min C_est hσ_min
          (by
            obtain ⟨v₀, hv₀⟩ := hV
            have hAv₀_pos : 0 < ‖A.toEuclideanLin v₀‖ := by
              have hlow := hA.posSemidef.eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin v₀
              rw [← Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last, hv v₀ hv₀,
                mul_one] at hlow
              exact lt_of_lt_of_le hA.minEigenvalue_pos hlow
            have hinv_pos : 0 < inv_lam_est :=
              lt_of_lt_of_le (inv_pos.mpr hAv₀_pos)
                (Finset.le_sup' (fun v ↦ ‖A.toEuclideanLin v‖⁻¹) hv₀)
            positivity) := by
  intro inv_lam_est C_true C_est
  have hinv_le : inv_lam_est ≤ hA.isHermitian.minEigenvalue⁻¹ :=
    sup'_inv_norm_toEuclideanLin_le_inv_minEigenvalue hA hV hv
  obtain ⟨v₀, hv₀⟩ := hV
  have hAv₀_pos : 0 < ‖A.toEuclideanLin v₀‖ := by
    have hlow := hA.posSemidef.eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin v₀
    rw [← Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last, hv v₀ hv₀, mul_one] at hlow
    exact lt_of_lt_of_le hA.minEigenvalue_pos hlow
  have hinv_pos : 0 < inv_lam_est :=
    lt_of_lt_of_le (inv_pos.mpr hAv₀_pos)
      (Finset.le_sup' (fun v ↦ ‖A.toEuclideanLin v‖⁻¹) hv₀)
  have hC_est_pos : 0 < C_est := by
    dsimp only [C_est]
    positivity
  have hC_true_pos : 0 < C_true := by
    dsimp only [C_true]
    have hmin_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
    positivity
  have hC_le : C_est ≤ C_true := by
    dsimp only [C_est, C_true]
    have hpow_le : inv_lam_est ^ n ≤ hA.isHermitian.minEigenvalue⁻¹ ^ n :=
      pow_le_pow_left₀ hinv_pos.le hinv_le n
    gcongr
  exact ⟨hC_est_pos, hC_le,
    optimalNuggetScale_le_of_le (n := n) hA hσ_min hC_est_pos hC_true_pos hC_le⟩

end ScalingAndRiskAverseness

/-! ### 3. Geometric Reference Grid (`03_package.tex:12`), Default `m = 1` Linear Extrapolation,
and `autonugget-cond` (`A1_moreplots.tex:85-88`) -/

section GeometricGridAndPackage

/-- The default geometric reference design `Σ_ref = {2^j σ_min : 0 ≤ j ≤ m}` of cardinality
`m + 1` (`03_package.tex:12`, citing Liem, Lü & Shih 1995). -/
def geomGrid (σ_min : ℝ) (m : ℕ) : Fin (m + 1) → ℝ :=
  fun j ↦ (2 : ℝ) ^ (j : ℕ) * σ_min

/-- Definitional formula for `geomGrid`. -/
theorem geomGrid_def (σ_min : ℝ) (m : ℕ) (j : Fin (m + 1)) :
    geomGrid σ_min m j = (2 : ℝ) ^ (j : ℕ) * σ_min :=
  rfl

/-- For `σ_min > 0`, `geomGrid σ_min m` is strictly increasing. -/
theorem geomGrid_strictMono {σ_min : ℝ} (hσ_min : 0 < σ_min) (m : ℕ) :
    StrictMono (geomGrid σ_min m) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right
    (pow_lt_pow_right₀ (by norm_num) hij) hσ_min

/-- For `σ_min > 0`, `geomGrid σ_min m` is `P_m`-unisolvent
(`IsUnisolvent (monomialBasis (m + 1))`). -/
theorem isUnisolvent_geomGrid {σ_min : ℝ} (hσ_min : 0 < σ_min) (m : ℕ) :
    IsUnisolvent (monomialBasis (m + 1)) (geomGrid σ_min m) :=
  isUnisolvent_monomialBasis_iff.mpr (geomGrid_strictMono hσ_min m).injective

/-- Every node of `geomGrid σ_min m` (`σ_min ≥ 0`) lies in `[0, 2^m * σ_min]`. -/
theorem geomGrid_mem_Icc {σ_min : ℝ} (hσ_min : 0 ≤ σ_min) (m : ℕ) (j : Fin (m + 1)) :
    geomGrid σ_min m j ∈ Set.Icc 0 ((2 : ℝ) ^ m * σ_min) := by
  refine ⟨mul_nonneg (by positivity) hσ_min, ?_⟩
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp j.isLt)) hσ_min

/-- The Lebesgue constant at `0` of `geomGrid σ_min m` is independent of `σ_min > 0`. -/
theorem lebesgueFn_geomGrid_zero_eq {σ_min : ℝ} (hσ_min : 0 < σ_min) (m : ℕ) :
    lebesgueFn (monomialBasis (m + 1)) (geomGrid σ_min m) 0 =
      lebesgueFn (monomialBasis (m + 1)) (geomGrid 1 m) 0 := by
  have hsmul : geomGrid σ_min m = σ_min • geomGrid 1 m := by
    ext j
    simp [geomGrid_def, mul_comm]
  rw [hsmul]
  exact lebesgueFn_smul_zero (isDilationInvariant_monomialBasis (m + 1))
    (isUnisolvent_geomGrid zero_lt_one m) hσ_min

/-- **Default `m = 1` (`n = 2` linear solves) Lagrange polynomials and Lebesgue constant**:
for `geomGrid σ_min 1 = ![σ_min, 2 σ_min]` (`σ_min > 0`), `ℓ_0(0) = 2`, `ℓ_1(0) = -1`, and
`λ(0; Σ_ref) = 3` (`03_package.tex:12` & `04_experiments.tex:58`). -/
theorem geomGrid_one_lagrange_and_lebesgue {σ_min : ℝ} (hσ_min : 0 < σ_min) :
    (lagrangeElem (monomialBasis 2) (geomGrid σ_min 1) 0).eval 0 = 2 ∧
    (lagrangeElem (monomialBasis 2) (geomGrid σ_min 1) 1).eval 0 = -1 ∧
    lebesgueFn (monomialBasis 2) (geomGrid σ_min 1) 0 = 3 := by
  have huni := isUnisolvent_geomGrid hσ_min 1
  have hσ_ne : σ_min ≠ 0 := hσ_min.ne'
  have hvdm : basisVdm (monomialBasis 2) (geomGrid σ_min 1) = σ_min := by
    rw [basisVdm_def, Matrix.det_fin_two]
    simp [basisVandermonde_apply, geomGrid_def]
    ring
  have hl0 : (lagrangeElem (monomialBasis 2) (geomGrid σ_min 1) 0).eval 0 = 2 := by
    rw [eval_lagrangeElem_eq_vdm_div huni 0 0, hvdm, basisVdm_def, Matrix.det_fin_two]
    simp [basisVandermonde_apply, geomGrid_def]
    field_simp [hσ_ne]
  have hl1 : (lagrangeElem (monomialBasis 2) (geomGrid σ_min 1) 1).eval 0 = -1 := by
    rw [eval_lagrangeElem_eq_vdm_div huni 1 0, hvdm, basisVdm_def, Matrix.det_fin_two]
    simp [basisVandermonde_apply, geomGrid_def]
    field_simp [hσ_ne]
  refine ⟨hl0, hl1, ?_⟩
  rw [lebesgueFn_def, Fin.sum_univ_two, hl0, hl1]
  norm_num

/-- **Default `m = 1` linear Richardson extrapolation formula**:
for `h > 0` and `σ_min > 0`, the two-point linear extrapolation estimator on
`h • geomGrid σ_min 1 = ![h σ_min, 2 h σ_min]` is `2 • x(h σ_min) - x(2 h σ_min)`. -/
theorem extrapEstimator_geomGrid_one {d : ℕ} (f : ℝ → Fin d → ℝ)
    {σ_min h : ℝ} (hσ_min : 0 < σ_min) (hh : 0 < h) :
    extrapEstimator (monomialBasis 2) (h • geomGrid σ_min 1) f =
      (2 : ℝ) • f (h * σ_min) - f (2 * h * σ_min) := by
  have hsmul : h • geomGrid σ_min 1 = geomGrid (h * σ_min) 1 := by
    ext j
    simp [geomGrid_def, mul_left_comm]
  rw [hsmul, extrapEstimator_def]
  have huni := isUnisolvent_geomGrid (mul_pos hh hσ_min) 1
  obtain ⟨hl0, hl1, _⟩ := geomGrid_one_lagrange_and_lebesgue (mul_pos hh hσ_min)
  ext k
  rw [vecPolyInterp_def, polyInterp_eq_sum_smul_lagrangeElem huni,
    Polynomial.eval_finsetSum, Fin.sum_univ_two]
  simp only [Fin.isValue, Polynomial.eval_smul, smul_eq_mul, hl0, hl1, geomGrid_def,
    Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, mul_assoc, Pi.sub_apply, Pi.smul_apply]
  ring

/-- The feasible set `{σ ≥ 0 | κ(A + σ I) ≤ κ_max}` for the `autonugget-cond` threshold
selection strategy (`A1_moreplots.tex:85-88`, default `κ_max = 10^8`). -/
def autoNuggetCondSet {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (κ_max : ℝ) : Set ℝ :=
  {σ : ℝ | 0 ≤ σ ∧ (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber ≤ κ_max}

/-- Optimal `autonugget-cond` nugget `inf {σ ≥ 0 | κ(A + σ I) ≤ κ_max}`. -/
noncomputable def autoNuggetCond {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (κ_max : ℝ) : ℝ :=
  sInf (autoNuggetCondSet A κ_max)

/-- For any positive definite `A` and `κ_max > 1`, `autoNuggetCondSet A κ_max` is nonempty and
`autoNuggetCond A κ_max` achieves `(A + σ_cond I).l2CondNumber ≤ κ_max`. -/
theorem autoNuggetCond_spec {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {κ_max : ℝ} (hκ : 1 < κ_max) :
    0 ≤ autoNuggetCond A κ_max ∧
      (A + autoNuggetCond A κ_max • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber ≤ κ_max := by
  have hmin_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  have hmax_ge : hA.isHermitian.minEigenvalue ≤ hA.isHermitian.maxEigenvalue := by
    have i₀ : Fin d := ⟨0, NeZero.pos d⟩
    exact (hA.isHermitian.minEigenvalue_le_eigenvalues i₀).trans
      (hA.isHermitian.eigenvalues_le_maxEigenvalue i₀)
  let σ₀ : ℝ := max 0 ((hA.isHermitian.maxEigenvalue - κ_max * hA.isHermitian.minEigenvalue) /
    (κ_max - 1))
  have hκ1_pos : 0 < κ_max - 1 := sub_pos.mpr hκ
  have hσ₀_nn : 0 ≤ σ₀ := le_max_left _ _
  have hσ₀_mem : σ₀ ∈ autoNuggetCondSet A κ_max := by
    refine ⟨hσ₀_nn, ?_⟩
    rw [l2CondNumber_add_smul_one hA hσ₀_nn, div_le_iff₀ (by linarith)]
    have hge : (hA.isHermitian.maxEigenvalue - κ_max * hA.isHermitian.minEigenvalue) /
        (κ_max - 1) ≤ σ₀ := le_max_right _ _
    rw [div_le_iff₀ hκ1_pos] at hge
    linarith
  have hbdd : BddBelow (autoNuggetCondSet A κ_max) := ⟨0, fun _ hσ ↦ hσ.1⟩
  have hne : (autoNuggetCondSet A κ_max).Nonempty := ⟨σ₀, hσ₀_mem⟩
  have hcond_nn : 0 ≤ autoNuggetCond A κ_max := le_csInf hne fun _ hσ ↦ hσ.1
  refine ⟨hcond_nn, ?_⟩
  rw [l2CondNumber_add_smul_one hA hcond_nn, div_le_iff₀ (by linarith)]
  have hle_all :
      ∀ σ ∈ autoNuggetCondSet A κ_max,
        (hA.isHermitian.maxEigenvalue - κ_max * hA.isHermitian.minEigenvalue) /
          (κ_max - 1) ≤ σ := by
    intro σ hσ
    have h1 := hσ.2
    have hσ_pos : 0 < hA.isHermitian.minEigenvalue + σ := add_pos_of_pos_of_nonneg hmin_pos hσ.1
    rw [l2CondNumber_add_smul_one hA hσ.1, div_le_iff₀ hσ_pos] at h1
    rw [div_le_iff₀ hκ1_pos]
    linarith
  have hle_sInf :
      (hA.isHermitian.maxEigenvalue - κ_max * hA.isHermitian.minEigenvalue) / (κ_max - 1) ≤
        autoNuggetCond A κ_max :=
    le_csInf hne hle_all
  rw [div_le_iff₀ hκ1_pos] at hle_sInf
  linarith

end GeometricGridAndPackage

/-! ### 4. Concrete Intended-Domain Instantiation on Squared-Exponential Kernel Matrices -/

section ConcreteKernelInstantiation

/-- Concrete two-point squared-exponential kernel Gram matrix `sqExpGramMatrix ![0, 1] ℓ`
(`04_experiments.tex:29-30`), verifying joint non-vacuity of positive definiteness,
`extrapErrorBound`, `numErrorBound`, `existsUnique_nuggetCriterion`, and `m = 1` linear
extrapolation on the paper's actual kernel matrices. -/
theorem sqExpGramMatrix_two_point_pipeline {ℓ : ℝ} (hℓ : ℓ ≠ 0) (b : Fin 2 → ℝ)
    {σ_min ε_MP h : ℝ} (hσ_min : 0 < σ_min) (hε : 0 < ε_MP) (hh0 : 0 < h) :
    let A := sqExpGramMatrix (![(0 : ℝ), 1]) ℓ
    ∃ hA : A.PosDef,
      (∃! h_star : ℝ, 0 < h_star ∧ nuggetCriterionLhs A σ_min 2 h_star =
        nuggetCriterionRhs hA (monomialBasis 2) (geomGrid σ_min 1) (2 * σ_min) ε_MP) ∧
      ‖tikhonovSol A b 0 -
          ((2 : ℝ) • tikhonovSol A b (h * σ_min) - tikhonovSol A b (2 * h * σ_min))‖ ≤
        4 * (2 * σ_min) ^ 2 * hA.isHermitian.minEigenvalue⁻¹ ^ 3 * ‖WithLp.toLp 2 b‖ * h ^ 2 := by
  intro A
  have hz_inj : Function.Injective (![(0 : ℝ), 1]) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hA : A.PosDef := posDef_sqExpGramMatrix_of_finiteDimensional hz_inj hℓ
  obtain ⟨_, _, hleb3⟩ := geomGrid_one_lagrange_and_lebesgue hσ_min
  have hC_pos :
      0 < nuggetCriterionRhs hA (monomialBasis 2) (geomGrid σ_min 1) (2 * σ_min) ε_MP := by
    rw [nuggetCriterionRhs_def, hleb3]
    have hmin_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
    have hfac : (0 : ℝ) < (1 + 3) / 3 := by norm_num
    positivity
  refine ⟨hA, existsUnique_nuggetCriterion (n := 2) hA hσ_min.le hC_pos, ?_⟩
  have hσ_mem : ∀ j : Fin 2, geomGrid σ_min 1 j ∈ Set.Icc 0 (2 * σ_min) := fun j ↦ by
    simpa [pow_one] using geomGrid_mem_Icc hσ_min.le 1 j
  have hbd := extrapErrorBound_of_bound hA b (by positivity) hσ_mem
    (isUnisolvent_geomGrid hσ_min 1) hh0
  rw [extrapEstimator_geomGrid_one (tikhonovSol A b) hσ_min hh0, hleb3] at hbd
  rw [tikhonovSol_zero]
  have h4 : ((1 : ℝ) + 3) = 4 := by norm_num
  simpa [h4, inv_pow] using hbd

end ConcreteKernelInstantiation

end

end Papers.arxiv_2606_30328
