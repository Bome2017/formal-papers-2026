module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Catanzaro, Remco van der Hofstad,
   Diego Garlaschelli, "Clustering without geometry in sparse networks with independent edges",
   arXiv:2603.13159, https://arxiv.org/abs/2603.13159v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13159.Model
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Average Local Clustering Coefficient and Extension to Stable Weights

Formalizes Main Text equations (8)–(10) and Supplementary Information Sections III and V
(`Computation of Average Clustering Coefficient`, lines 736–775, and
`Extension to stable weights`, lines 968–990) of Catanzaro–van der Hofstad–Garlaschelli
(`arXiv:2603.13159`).

## Main declarations

* `localClusteringCoeff_eq_one_sub_degenerateFraction_mul`: exact finite-graph identity relating
  the zero-padded average local clustering coefficient (`C_{k < 2} ≡ 0`) to the active-vertex
  average (`C_{k < 2}` undefined) via `C = (1 - r_{0/1}) C_{active}`.
* `hubClusteringAsymptotic`, `reducedDegreeTailDensity`, `hubClusteringIntegral`: hub plateau
  approximation `barC_H(a) = 2 Γ(1 - α) (log a / a^2)`, asymptotic reduced-degree density
  `P(a) = Γ(1 - α) / (a^2 √n)`, and hub regime integral `∫_{a^*}^∞ P(a) (barC_H(a) - 1) da`.
* `hubClusteringIntegral_eq`, `tendsto_hubClusteringIntegral_zero`: exact evaluation of the hub
  integral (eq. (772)) and its `O(n^{-1/2}) → 0` vanishing for every crossover `a^* > 0`.
* `avgClusteringRegimeActive`, `avgClusteringRegimeZeroPadded`,
  `tendsto_avgClusteringRegimeActive`, `tendsto_avgClusteringRegimeZeroPadded`: large-`n` limits
  `1` (when `C_{k < 2}` is excluded) and `1 - r_{0/1}` (when `C_{k < 2} ≡ 0`) of equation (10).
* `stablePosTailConst`, `stableTailCoeff`, `stableMatchedScale`, `stableMatchedShift`: Nolan's
  `k = 0` one-sided `α`-stable tail amplitude, Pareto tail-matching scale `γ`, and positive
  support shift `δ = γ tan(π α / 2)` (equations (975)–(982)).
* `stableTailCoeff_matched_eq`, `stableMatchedScale_div_cos_eq_Gamma_one_sub`,
  `tendsto_tailMatchedSuccessProb_diff`: exact matching of the `α`-stable tail density to
  `α w^{-(α + 1)}`, the reflection identity `γ^α / cos(π α / 2) = Γ(1 - α)`, and asymptotic
  invariance of the scaled neighbor connection probability `(n / w^α) |q_w^{stable} - q_w^{Pareto}|`
  converging to `0`.

## Source correspondence

* Main text equations (8)–(10) (lines 247–270) and Supplementary Information Sections III & V
  (lines 736–775 and 968–990) in `draft_short.tex`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Topology
open MeasureTheory Real Set Filter SimpleGraph ProbabilityTheory

namespace Papers.arxiv_2603_13159

/-! ### Finite-Graph Relation Between Zero-Padded and Active Average Clustering -/

/-- Exact finite-graph decomposition relating the zero-padded average local clustering coefficient
(`C_{k < 2} ≡ 0`) to `localClusteringCoeffActive` (`C_{k < 2}` excluded): whenever `0 < n` and
at least one vertex has degree `> 1`,
`G.localClusteringCoeff = (1 - degenerateFraction G) * localClusteringCoeffActive G`. -/
theorem localClusteringCoeff_eq_one_sub_degenerateFraction_mul {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hact : (Finset.univ.filter fun v : Fin n ↦ 1 < G.degree v).Nonempty) :
    G.localClusteringCoeff = (1 - degenerateFraction G) * localClusteringCoeffActive G := by
  have hn : 0 < n := Fin.pos hact.choose
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcard_pos : (0 : ℝ) < ((Finset.univ.filter fun v : Fin n ↦ 1 < G.degree v).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hact)
  have hsum : (∑ v : Fin n, G.vertexClusteringCoeff v) =
      ∑ v : Fin n, if 1 < G.degree v then G.vertexClusteringCoeff v else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · rfl
    · exact G.vertexClusteringCoeff_eq_zero_of_degree_le_one (Nat.not_lt.mp hv)
  have hpart : (Finset.univ.filter fun v : Fin n ↦ 1 < G.degree v).card +
      degreeCount G 0 + degreeCount G 1 = n := by
    have hdisj01 : Disjoint (Finset.univ.filter fun v : Fin n ↦ G.degree v = 0)
        (Finset.univ.filter fun v : Fin n ↦ G.degree v = 1) := by
      rw [Finset.disjoint_filter]
      intro v _ h0 h1
      omega
    have hunion01 : (Finset.univ.filter fun v : Fin n ↦ G.degree v = 0) ∪
        (Finset.univ.filter fun v : Fin n ↦ G.degree v = 1) =
        Finset.univ.filter (fun v : Fin n ↦ ¬ 1 < G.degree v) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun v ↦ 1 < G.degree v)
    rw [Finset.card_univ, Fintype.card_fin] at htot
    rw [degreeCount_def, degreeCount_def]
    convert htot using 1
    rw [add_assoc, ← Finset.card_union_of_disjoint hdisj01, hunion01]
  have hpartR : (((Finset.univ.filter fun v : Fin n ↦ 1 < G.degree v).card : ℝ) +
      (degreeCount G 0 : ℝ) + (degreeCount G 1 : ℝ)) = (n : ℝ) := by
    exact_mod_cast hpart
  have hfrac : 1 - degenerateFraction G =
      ((Finset.univ.filter fun v : Fin n ↦ 1 < G.degree v).card : ℝ) / (n : ℝ) := by
    rw [degenerateFraction_def, isolatedFraction_def, degreeOneFraction_def]
    field_simp [hn_pos.ne']
    linarith
  rw [localClusteringCoeff_def, Fintype.card_fin, hsum, hfrac, localClusteringCoeffActive_def]
  field_simp [hn_pos.ne', hcard_pos.ne']

/-! ### Section III: Hub Integral and Average Clustering Coefficient -/

/-- Asymptotic hub clustering function `barC_H(a) = 2 Γ(1 - α) (log a / a^2)` (eq. (8)). -/
noncomputable def hubClusteringAsymptotic (α a : ℝ) : ℝ :=
  2 * Real.Gamma (1 - α) * (Real.log a / a ^ 2)

theorem hubClusteringAsymptotic_def (α a : ℝ) :
    hubClusteringAsymptotic α a = 2 * Real.Gamma (1 - α) * (Real.log a / a ^ 2) := rfl

/-- Asymptotic tail density `P(a) = Γ(1 - α) / (a^2 √n)` of the reduced degree `a = k / √n`
(Supplementary Information eq. (750)). -/
noncomputable def reducedDegreeTailDensity (n : ℕ) (α a : ℝ) : ℝ :=
  Real.Gamma (1 - α) / (a ^ 2 * Real.sqrt n)

theorem reducedDegreeTailDensity_def (n : ℕ) (α a : ℝ) :
    reducedDegreeTailDensity n α a = Real.Gamma (1 - α) / (a ^ 2 * Real.sqrt n) := rfl

/-- Hub contribution `∫_{a^*}^∞ P(a) (barC_H(a) - 1) da` to the average clustering coefficient
above a crossover `a^* > 0` (Supplementary Information eqs. (763)–(771)). -/
noncomputable def hubClusteringIntegral (n : ℕ) (α aStar : ℝ) : ℝ :=
  ∫ a in Ioi aStar, reducedDegreeTailDensity n α a * (hubClusteringAsymptotic α a - 1)

theorem hubClusteringIntegral_def (n : ℕ) (α aStar : ℝ) :
    hubClusteringIntegral n α aStar =
      ∫ a in Ioi aStar, reducedDegreeTailDensity n α a * (hubClusteringAsymptotic α a - 1) := rfl

private lemma tendsto_log_div_pow_three_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x ^ (3 : ℕ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    simp
  have h2 : Tendsto (fun x : ℝ ↦ (x ^ (2 : ℕ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  have hmul := h1.mul h2
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  field_simp [hx.ne']

private lemma tendsto_inv_pow_three_atTop :
    Tendsto (fun x : ℝ ↦ (x ^ (3 : ℕ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))

private lemma integrableOn_log_div_pow_four_Ioi {aStar : ℝ} (ha : 0 < aStar) :
    IntegrableOn (fun a : ℝ ↦ Real.log a / a ^ (4 : ℕ)) (Ioi aStar) := by
  let C : ℝ := 1 + aStar⁻¹ ^ 2
  have hdom : IntegrableOn (fun a : ℝ ↦ C * a ^ (-(3 : ℝ))) (Ioi aStar) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ha).const_mul C
  have hmeas : Measurable (fun a : ℝ ↦ Real.log a / a ^ (4 : ℕ)) :=
    Real.measurable_log.div (measurable_id.pow_const 4)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦ ?_)
  have hx0 : 0 < x := ha.trans hx
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hx0 4)]
  have hlog_le : |Real.log x| ≤ C * x := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
      rw [Real.log_inv] at h1
      have hinv_le : x⁻¹ ≤ aStar⁻¹ := (inv_le_inv₀ hx0 ha).mpr hx.le
      have ha_le : aStar⁻¹ ≤ aStar⁻¹ ^ 2 * x := by
        calc aStar⁻¹ = aStar⁻¹ ^ 2 * aStar := by field_simp [ha.ne']
          _ ≤ aStar⁻¹ ^ 2 * x := mul_le_mul_of_nonneg_left hx.le (sq_nonneg _)
      dsimp [C]
      nlinarith [hx0.le]
    · have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
      dsimp [C]
      nlinarith [sq_nonneg aStar⁻¹, hx0.le]
  have hpow3 : x ^ (-(3 : ℝ)) = (x ^ (3 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hx0.le, ← Real.rpow_natCast x 3, Nat.cast_ofNat]
  rw [hpow3, div_le_iff₀ (pow_pos hx0 4)]
  calc |Real.log x| ≤ C * x := hlog_le
    _ = C * (x ^ (3 : ℕ))⁻¹ * x ^ (4 : ℕ) := by field_simp [hx0.ne']

private lemma integral_log_div_pow_four_Ioi {aStar : ℝ} (ha : 0 < aStar) :
    ∫ a in Ioi aStar, Real.log a / a ^ (4 : ℕ) =
      (3 * Real.log aStar + 1) / (9 * aStar ^ (3 : ℕ)) := by
  let F : ℝ → ℝ := fun a ↦ -((3 * Real.log a + 1) / (9 * a ^ (3 : ℕ)))
  have hderiv : ∀ x ∈ Ioi aStar, HasDerivAt F (Real.log x / x ^ (4 : ℕ)) x := by
    intro x hx
    have hx0 : 0 < x := ha.trans hx
    have hnum : HasDerivAt (fun t : ℝ ↦ 3 * Real.log t + 1) (3 * x⁻¹) x := by
      simpa using ((Real.hasDerivAt_log hx0.ne').const_mul 3).add_const 1
    have hden : HasDerivAt (fun t : ℝ ↦ 9 * t ^ (3 : ℕ)) (9 * (3 * x ^ 2)) x := by
      simpa using ((hasDerivAt_pow 3 x).const_mul 9)
    have hquot := (hnum.div hden (by positivity)).neg
    convert hquot using 1
    field_simp [hx0.ne']
    ring
  have hcont : ContinuousWithinAt F (Ici aStar) aStar := by
    refine ContinuousAt.continuousWithinAt ?_
    dsimp [F]
    have hden_ne : 9 * aStar ^ (3 : ℕ) ≠ 0 := by positivity
    exact (((Real.continuousAt_log ha.ne').const_mul 3).add continuousAt_const |>.div
      ((continuousAt_id.pow 3).const_mul 9) hden_ne).neg
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ ↦
        -((1 / 3 : ℝ) * (Real.log a / a ^ (3 : ℕ)) + (1 / 9 : ℝ) * (a ^ (3 : ℕ))⁻¹))
        atTop (𝓝 (-((1 / 3 : ℝ) * 0 + (1 / 9 : ℝ) * 0))) :=
      ((tendsto_log_div_pow_three_atTop.const_mul (1 / 3 : ℝ)).add
        (tendsto_inv_pow_three_atTop.const_mul (1 / 9 : ℝ))).neg
    simp only [mul_zero, add_zero, neg_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha0
    dsimp [F]
    field_simp [ha0.ne']
    ring
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_log_div_pow_four_Ioi ha) htend
  dsimp [F] at hres
  linarith

private lemma integral_inv_pow_two_Ioi {aStar : ℝ} (ha : 0 < aStar) :
    ∫ a in Ioi aStar, (a ^ (2 : ℕ))⁻¹ = aStar⁻¹ := by
  have heq : EqOn (fun a : ℝ ↦ (a ^ (2 : ℕ))⁻¹) (fun a : ℝ ↦ a ^ (-(2 : ℝ))) (Ioi aStar) := by
    intro a ha'
    dsimp only
    rw [Real.rpow_neg (ha.trans ha').le, ← Real.rpow_natCast a 2, Nat.cast_ofNat]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_Ioi_rpow_of_lt (by norm_num) ha,
    show -(2 : ℝ) + 1 = -1 by ring, Real.rpow_neg_one]
  ring

/-- Exact closed-form evaluation of the hub clustering integral (Supplementary Information
eq. (772)): for every `n > 0`, `α ∈ ℝ`, and crossover `a^* > 0`,
`hubClusteringIntegral n α a^* =
(Γ(1 - α) / √n) * (6 Γ(1 - α) log a^* + 2 Γ(1 - α) - 9 (a^*)^2) / (9 (a^*)^3)`. -/
theorem hubClusteringIntegral_eq {n : ℕ} (hn : 0 < n) (α : ℝ) {aStar : ℝ} (ha : 0 < aStar) :
    hubClusteringIntegral n α aStar =
      (Real.Gamma (1 - α) / Real.sqrt n) *
        ((6 * Real.Gamma (1 - α) * Real.log aStar + 2 * Real.Gamma (1 - α) - 9 * aStar ^ 2) /
          (9 * aStar ^ 3)) := by
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hint2 : IntegrableOn (fun a : ℝ ↦ (a ^ (2 : ℕ))⁻¹) (Ioi aStar) := by
    have heq : EqOn (fun a : ℝ ↦ (a ^ (2 : ℕ))⁻¹) (fun a : ℝ ↦ a ^ (-(2 : ℝ))) (Ioi aStar) := by
      intro a ha'
      dsimp only
      rw [Real.rpow_neg (ha.trans ha').le, ← Real.rpow_natCast a 2, Nat.cast_ofNat]
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num) ha).congr_fun heq.symm measurableSet_Ioi
  have hrewrite : hubClusteringIntegral n α aStar =
      (Real.Gamma (1 - α) / Real.sqrt n) *
        ∫ a in Ioi aStar,
          (2 * Real.Gamma (1 - α) * (Real.log a / a ^ (4 : ℕ)) - (a ^ (2 : ℕ))⁻¹) := by
    rw [hubClusteringIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun a ha' ↦ ?_
    have ha0 : 0 < a := ha.trans ha'
    rw [reducedDegreeTailDensity_def, hubClusteringAsymptotic_def]
    field_simp [ha0.ne', hsqrt.ne']
  rw [hrewrite, integral_sub ((integrableOn_log_div_pow_four_Ioi ha).const_mul _) hint2,
    integral_const_mul, integral_log_div_pow_four_Ioi ha, integral_inv_pow_two_Ioi ha]
  field_simp [ha.ne']
  ring

/-- Vanishing of the hub clustering integral as `n → ∞` for any fixed crossover `a^* > 0`
(Supplementary Information eq. (773)). -/
theorem tendsto_hubClusteringIntegral_zero (α : ℝ) {aStar : ℝ} (ha : 0 < aStar) :
    Tendsto (fun n : ℕ ↦ hubClusteringIntegral n α aStar) atTop (𝓝 0) := by
  let c : ℝ := Real.Gamma (1 - α) *
    ((6 * Real.Gamma (1 - α) * Real.log aStar + 2 * Real.Gamma (1 - α) - 9 * aStar ^ 2) /
      (9 * aStar ^ 3))
  have hlim : Tendsto (fun n : ℕ ↦ c * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul c
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [hubClusteringIntegral_eq hn α ha]
  dsimp [c]
  ring

/-- Average clustering regime approximation `1 + ∫_{a^*}^∞ P(a)(barC_H(a) - 1) da` when vertices
of degree `< 2` are excluded (Supplementary Information eq. (764)). -/
noncomputable def avgClusteringRegimeActive (n : ℕ) (α aStar : ℝ) : ℝ :=
  1 + hubClusteringIntegral n α aStar

theorem avgClusteringRegimeActive_def (n : ℕ) (α aStar : ℝ) :
    avgClusteringRegimeActive n α aStar = 1 + hubClusteringIntegral n α aStar := rfl

/-- Average clustering regime approximation `1 - r_{0/1} + ∫_{a^*}^∞ P(a)(barC_H(a) - 1) da`
when vertices of degree `< 2` are assigned `C_v ≡ 0` (Supplementary Information eq. (765)). -/
noncomputable def avgClusteringRegimeZeroPadded (n : ℕ) (α aStar r01 : ℝ) : ℝ :=
  1 - r01 + hubClusteringIntegral n α aStar

theorem avgClusteringRegimeZeroPadded_def (n : ℕ) (α aStar r01 : ℝ) :
    avgClusteringRegimeZeroPadded n α aStar r01 =
      1 - r01 + hubClusteringIntegral n α aStar := rfl

/-- In the active convention (`C_{k < 2}` excluded), the regime integral converges to `1` as
`n → ∞` independently of the crossover `a^* > 0` (Main Text eq. (10), first branch). -/
theorem tendsto_avgClusteringRegimeActive (α : ℝ) {aStar : ℝ} (ha : 0 < aStar) :
    Tendsto (fun n : ℕ ↦ avgClusteringRegimeActive n α aStar) atTop (𝓝 1) := by
  simpa [avgClusteringRegimeActive] using
    tendsto_const_nhds.add (tendsto_hubClusteringIntegral_zero α ha)

/-- In the zero-padded convention (`C_{k < 2} ≡ 0`), the regime integral converges to `1 - r_{0/1}`
as `n → ∞` independently of the crossover `a^* > 0` (Main Text eq. (10), second branch). -/
theorem tendsto_avgClusteringRegimeZeroPadded (α : ℝ) {aStar : ℝ} (ha : 0 < aStar) (r01 : ℝ) :
    Tendsto (fun n : ℕ ↦ avgClusteringRegimeZeroPadded n α aStar r01) atTop (𝓝 (1 - r01)) := by
  simpa [avgClusteringRegimeZeroPadded] using
    tendsto_const_nhds.add (tendsto_hubClusteringIntegral_zero α ha)

/-! ### Section V: Extension to One-Sided `α`-Stable Weights -/

/-- Nolan's `k = 0` stable tail constant `c_α = (Γ(α) / π) sin(π α / 2)` (eq. (978)). -/
noncomputable def stablePosTailConst (α : ℝ) : ℝ :=
  (Real.Gamma α / Real.pi) * Real.sin (Real.pi * α / 2)

theorem stablePosTailConst_def (α : ℝ) :
    stablePosTailConst α = (Real.Gamma α / Real.pi) * Real.sin (Real.pi * α / 2) := rfl

lemma stablePosTailConst_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < stablePosTailConst α := by
  rw [stablePosTailConst_def]
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hsin : 0 < Real.sin (Real.pi * α / 2) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    nlinarith [Real.pi_pos]
  positivity

/-- Leading power-law tail amplitude `α γ^α (1 + β) c_α` of an `α`-stable density in Nolan's
`k = 0` parametrization (Supplementary Information eq. (975)). -/
noncomputable def stableTailCoeff (α γ β : ℝ) : ℝ :=
  α * γ ^ α * (1 + β) * stablePosTailConst α

theorem stableTailCoeff_def (α γ β : ℝ) :
    stableTailCoeff α γ β = α * γ ^ α * (1 + β) * stablePosTailConst α := rfl

/-- Pareto tail-matching scale parameter `γ = [π / (2 Γ(α) sin(π α / 2))]^{1 / α}`
(Supplementary Information eq. (982)). -/
noncomputable def stableMatchedScale (α : ℝ) : ℝ :=
  (Real.pi / (2 * Real.Gamma α * Real.sin (Real.pi * α / 2))) ^ (1 / α)

theorem stableMatchedScale_def (α : ℝ) :
    stableMatchedScale α =
      (Real.pi / (2 * Real.Gamma α * Real.sin (Real.pi * α / 2))) ^ (1 / α) := rfl

lemma stableMatchedScale_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < stableMatchedScale α := by
  rw [stableMatchedScale_def]
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hsin : 0 < Real.sin (Real.pi * α / 2) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    nlinarith [Real.pi_pos]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Positive-support location shift `δ = γ tan(π α / 2)` for `β = 1` in Nolan's `k = 0`
parametrization (Supplementary Information eq. (980)). -/
noncomputable def stableMatchedShift (α : ℝ) : ℝ :=
  stableMatchedScale α * Real.tan (Real.pi * α / 2)

theorem stableMatchedShift_def (α : ℝ) :
    stableMatchedShift α = stableMatchedScale α * Real.tan (Real.pi * α / 2) := rfl

lemma stableMatchedShift_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < stableMatchedShift α := by
  rw [stableMatchedShift_def]
  have htan : 0 < Real.tan (Real.pi * α / 2) := by
    refine Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) ?_
    nlinarith [Real.pi_pos]
  exact mul_pos (stableMatchedScale_pos hα0 hα1) htan

/-- Exact Pareto tail matching (Supplementary Information eq. (982)): setting `β = 1` and
`γ = stableMatchedScale α` makes the `α`-stable tail amplitude `α γ^α (1 + β) c_α` equal to `α`. -/
theorem stableTailCoeff_matched_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    stableTailCoeff α (stableMatchedScale α) 1 = α := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hsin : 0 < Real.sin (Real.pi * α / 2) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    nlinarith [Real.pi_pos]
  have hbase : 0 ≤ Real.pi / (2 * Real.Gamma α * Real.sin (Real.pi * α / 2)) := by positivity
  rw [stableTailCoeff_def, stableMatchedScale_def, stablePosTailConst_def,
    ← Real.rpow_mul hbase, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hsin' : Real.sin (α * Real.pi / 2) ≠ 0 := by rw [mul_comm]; exact hsin.ne'
  field_simp [hG.ne', hsin', Real.pi_pos.ne']
  norm_num

/-- Identity connecting the matched `α`-stable scale `γ` to the Laplace exponent constant
`Γ(1 - α)`: `γ^α / cos(π α / 2) = Γ(1 - α)` for `0 < α < 1`. -/
theorem stableMatchedScale_div_cos_eq_Gamma_one_sub {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    stableMatchedScale α ^ α / Real.cos (Real.pi * α / 2) = Real.Gamma (1 - α) := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hsin : 0 < Real.sin (Real.pi * α / 2) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    nlinarith [Real.pi_pos]
  have hcos : 0 < Real.cos (Real.pi * α / 2) := by
    refine Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hrefl : Real.Gamma α * Real.Gamma (1 - α) = Real.pi / Real.sin (Real.pi * α) :=
    Real.Gamma_mul_Gamma_one_sub α
  have hsin_double : Real.sin (Real.pi * α) =
      2 * Real.sin (Real.pi * α / 2) * Real.cos (Real.pi * α / 2) := by
    conv_lhs => rw [show Real.pi * α = 2 * (Real.pi * α / 2) by ring]
    rw [Real.sin_two_mul]
  have hsin_pa : 0 < Real.sin (Real.pi * α) := by
    rw [hsin_double]
    positivity
  have hbase : 0 ≤ Real.pi / (2 * Real.Gamma α * Real.sin (Real.pi * α / 2)) := by positivity
  rw [stableMatchedScale_def, ← Real.rpow_mul hbase, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hGamma1m : Real.Gamma (1 - α) =
      Real.pi / (Real.Gamma α * (2 * Real.sin (Real.pi * α / 2) *
        Real.cos (Real.pi * α / 2))) := by
    rw [← hsin_double, eq_div_iff (mul_ne_zero hG.ne' hsin_pa.ne')]
    have hmul : Real.Gamma (1 - α) * (Real.Gamma α * Real.sin (Real.pi * α)) =
        (Real.Gamma α * Real.Gamma (1 - α)) * Real.sin (Real.pi * α) := by ring
    rw [hmul, hrefl, div_mul_cancel₀ _ hsin_pa.ne']
  rw [hGamma1m]
  have hsin' : Real.sin (α * Real.pi / 2) ≠ 0 := by rw [mul_comm]; exact hsin.ne'
  have hcos' : Real.cos (α * Real.pi / 2) ≠ 0 := by rw [mul_comm]; exact hcos.ne'
  have hsin_comm : Real.sin (Real.pi * α / 2) = Real.sin (α * Real.pi / 2) := by ring_nf
  have hcos_comm : Real.cos (Real.pi * α / 2) = Real.cos (α * Real.pi / 2) := by ring_nf
  rw [hsin_comm, hcos_comm]
  field_simp [hG.ne', hsin', hcos', Real.pi_pos.ne']

/-- Conditional neighbor connection probability `∫_1^∞ (1 - exp(-w s δ_n)) ρ(s) ds` for a general
weight density `ρ` supported on `[1, ∞)`. -/
noncomputable def generalSuccessProb (ρ : ℝ → ℝ) (n : ℕ) (α w : ℝ) : ℝ :=
  ∫ s in Ioi (1 : ℝ), (1 - Real.exp (-(w * s * msmScale n α))) * ρ s

theorem generalSuccessProb_def (ρ : ℝ → ℝ) (n : ℕ) (α w : ℝ) :
    generalSuccessProb ρ n α w =
      ∫ s in Ioi (1 : ℝ), (1 - Real.exp (-(w * s * msmScale n α))) * ρ s := rfl

private lemma one_sub_exp_neg_le_self (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

private lemma one_sub_exp_neg_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - Real.exp (-x) := by
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]

private lemma successProb_le_const_mul {n : ℕ} {α w : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hn : 0 < n) (hw : 0 < w) :
    successProb n α w ≤ (α / (1 - α) + 1) * (w ^ α / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let u : ℝ := (w * msmScale n α)⁻¹
  have hwd : 0 < w * msmScale n α := mul_pos hw (msmScale_pos hn α)
  have hu : 0 < u := inv_pos.mpr hwd
  have hwd_pow : (w * msmScale n α) ^ α = w ^ α / (n : ℝ) := by
    rw [Real.mul_rpow hw.le (msmScale_nonneg n α), msmScale_def, ← Real.rpow_mul hn_pos.le]
    have hexp : -(1 / α) * α = -1 := by field_simp [hα0.ne']
    rw [hexp, Real.rpow_neg_one, div_eq_mul_inv]
  have hu_pow : u ^ (-α) = w ^ α / (n : ℝ) := by
    dsimp [u]
    rw [Real.inv_rpow hwd.le, ← Real.rpow_neg hwd.le, neg_neg, hwd_pow]
  have hint := integrableOn_successProb_integrand (n := n) hα0 hw.le
  by_cases hu1 : u ≤ 1
  · calc successProb n α w
        ≤ ∫ s in Ioi (1 : ℝ), paretoPDFReal 1 α s := by
          refine setIntegral_mono_on hint (integrableOn_paretoPDFReal_Ioi hα0)
            measurableSet_Ioi fun s hs ↦ ?_
          exact mul_le_of_le_one_left (paretoPDFReal_nonneg zero_le_one hα0.le s)
            (by linarith [Real.exp_pos (-(w * s * msmScale n α))])
      _ = 1 := integral_paretoPDFReal_Ioi hα0
      _ ≤ (α / (1 - α) + 1) * (w ^ α / (n : ℝ)) := by
          have hu_neg : 1 ≤ u ^ (-α) := by
            have : u ^ α ≤ 1 := Real.rpow_le_one hu.le hu1 hα0.le
            rw [Real.rpow_neg hu.le]
            exact (one_le_inv₀ (Real.rpow_pos_of_pos hu α)).mpr this
          rw [hu_pow] at hu_neg
          have hpos1 : 0 ≤ α / (1 - α) := div_nonneg hα0.le (by linarith)
          nlinarith
  · push Not at hu1
    have hunion : Ioc (1 : ℝ) u ∪ Ioi u = Ioi (1 : ℝ) := Ioc_union_Ioi_eq_Ioi hu1.le
    rw [successProb_def, ← hunion,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set (hunion ▸ Set.subset_union_left))
        (hint.mono_set (hunion ▸ Set.subset_union_right))]
    have h1 : (∫ s in Ioc (1 : ℝ) u,
        (1 - Real.exp (-(w * s * msmScale n α))) * paretoPDFReal 1 α s) ≤
        (α / (1 - α)) * (w ^ α / (n : ℝ)) := by
      have hdom : IntegrableOn (fun s : ℝ ↦ (w * msmScale n α * α) * s ^ (-α)) (Ioc (1 : ℝ) u) :=
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α)).1).const_mul _
      calc (∫ s in Ioc (1 : ℝ) u,
            (1 - Real.exp (-(w * s * msmScale n α))) * paretoPDFReal 1 α s)
          ≤ ∫ s in Ioc (1 : ℝ) u, (w * msmScale n α * α) * s ^ (-α) := by
            refine setIntegral_mono_on (hint.mono_set (hunion ▸ Set.subset_union_left))
              hdom measurableSet_Ioc fun s hs ↦ ?_
            have hs0 : 0 < s := zero_lt_one.trans hs.1
            rw [paretoPDFReal, ite_eq_left hs.1.le, one_rpow, mul_one]
            calc (1 - Real.exp (-(w * s * msmScale n α))) * (α * s ^ (-(α + 1)))
                ≤ (w * s * msmScale n α) * (α * s ^ (-(α + 1))) :=
                  mul_le_mul_of_nonneg_right (one_sub_exp_neg_le_self _) (by positivity)
              _ = (w * msmScale n α * α) * (s ^ (1 : ℝ) * s ^ (-(α + 1))) := by
                  rw [Real.rpow_one]; ring
              _ = (w * msmScale n α * α) * s ^ (-α) := by
                  rw [← Real.rpow_add hs0]; congr 2; ring
        _ = (w * msmScale n α * α) * ((u ^ (1 - α) - 1) / (1 - α)) := by
            rw [integral_const_mul, ← intervalIntegral.integral_of_le hu1.le,
              integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring, Real.one_rpow]
        _ ≤ (w * msmScale n α * α) * (u ^ (1 - α) / (1 - α)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by linarith)
        _ = (α / (1 - α)) * (u⁻¹ * u ^ (1 - α)) := by
            have : w * msmScale n α = u⁻¹ := by dsimp [u]; rw [inv_inv]
            rw [this]; ring
        _ = (α / (1 - α)) * (w ^ α / (n : ℝ)) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hu, show (-1 : ℝ) + (1 - α) = -α by ring,
              hu_pow]
    have h2 : (∫ s in Ioi u,
        (1 - Real.exp (-(w * s * msmScale n α))) * paretoPDFReal 1 α s) ≤
        w ^ α / (n : ℝ) := by
      have hdom : IntegrableOn (fun s : ℝ ↦ α * s ^ (-(α + 1))) (Ioi u) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) hu).const_mul α
      calc (∫ s in Ioi u,
            (1 - Real.exp (-(w * s * msmScale n α))) * paretoPDFReal 1 α s)
          ≤ ∫ s in Ioi u, α * s ^ (-(α + 1)) := by
            refine setIntegral_mono_on (hint.mono_set (hunion ▸ Set.subset_union_right))
              hdom measurableSet_Ioi fun s hs ↦ ?_
            have hs1 : 1 ≤ s := hu1.le.trans hs.le
            rw [paretoPDFReal, ite_eq_left hs1, one_rpow, mul_one]
            exact mul_le_of_le_one_left (by positivity)
              (by linarith [Real.exp_pos (-(w * s * msmScale n α))])
        _ = u ^ (-α) := by
            rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hu,
              show -(α + 1) + 1 = -α by ring]
            field_simp [hα0.ne']
        _ = w ^ α / (n : ℝ) := hu_pow
    linarith

/-- Asymptotic tail-matching invariance (Supplementary Information Section V): if a weight
density `ρ` supported on `[1, ∞)` is integrable on `(1, ∞)` and matches the Pareto tail
`ρ(s) / (α s^{-(α + 1)}) → 1` as `s → ∞` (eqs. (975) and (982)), then for every `w > 0`,
`((n : ℝ) / w^α) |generalSuccessProb ρ n α w - successProb n α w| → 0` as `n → ∞`. -/
theorem tendsto_tailMatchedSuccessProb_diff {ρ : ℝ → ℝ} {α w : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hw : 0 < w)
    (hρ_int : IntegrableOn ρ (Ioi (1 : ℝ)))
    (hρ_tail : Tendsto (fun s : ℝ ↦ ρ s / paretoPDFReal 1 α s) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / w ^ α) * |generalSuccessProb ρ n α w - successProb n α w|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : ℝ := α / (1 - α) + 1
  have hK : 0 < K := by have : 0 < α / (1 - α) := div_pos hα0 (by linarith); linarith
  let η : ℝ := ε / (2 * K)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hρ_tail η hη
  let M : ℝ := max 1 M₀
  have hM1 : 1 ≤ M := le_max_left 1 M₀
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have htail_bound : ∀ s ∈ Ioi M, |ρ s - paretoPDFReal 1 α s| ≤ η * paretoPDFReal 1 α s := by
    intro s hs
    have hs1 : 1 ≤ s := hM1.trans hs.le
    have hpdf : 0 < paretoPDFReal 1 α s := paretoPDFReal_pos zero_lt_one hα0 hs1
    have hdist := hM₀ s ((le_max_right 1 M₀).trans hs.le)
    rw [Real.dist_eq, abs_lt] at hdist
    have hsub : |ρ s / paretoPDFReal 1 α s - 1| ≤ η := abs_le.mpr ⟨hdist.1.le, hdist.2.le⟩
    rw [div_sub_one hpdf.ne', abs_div, abs_of_pos hpdf, div_le_iff₀ hpdf] at hsub
    exact hsub
  let C_loc : ℝ := ∫ s in Ioc (1 : ℝ) M, (‖ρ s‖ + paretoPDFReal 1 α s)
  have hC_loc_nn : 0 ≤ C_loc := setIntegral_nonneg measurableSet_Ioc fun s hs ↦
    add_nonneg (norm_nonneg _) (paretoPDFReal_nonneg zero_le_one hα0.le s)
  let A : ℝ := w ^ (1 - α) * M * C_loc
  have hA_nn : 0 ≤ A := mul_nonneg (mul_nonneg (Real.rpow_nonneg hw.le _) hM_pos.le) hC_loc_nn
  have h_loc_tendsto : Tendsto (fun n : ℕ ↦ A * (n : ℝ) ^ (-(1 / α - 1))) atTop (𝓝 0) := by
    have h1α : 0 < 1 / α - 1 := by rw [sub_pos, one_lt_div hα0]; exact hα1
    simpa using ((tendsto_rpow_neg_atTop h1α).comp tendsto_natCast_atTop_atTop).const_mul A
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp h_loc_tendsto (ε / 2) (half_pos hε)
  refine ⟨max N₁ 1, fun n hn ↦ ?_⟩
  have hn_pos_nat : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₁ 1).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hw_pos : 0 < w ^ α := Real.rpow_pos_of_pos hw α
  have hint_ρ : IntegrableOn (fun s ↦ (1 - Real.exp (-(w * s * msmScale n α))) * ρ s)
      (Ioi (1 : ℝ)) := by
    refine hρ_int.bdd_mul (c := 1) (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hw.le (zero_le_one.trans hs.le))
        (msmScale_nonneg n α)))]
    linarith [Real.exp_pos (-(w * s * msmScale n α))]
  have hint_p := integrableOn_successProb_integrand (n := n) hα0 hw.le
  have hdiff_int : generalSuccessProb ρ n α w - successProb n α w =
      ∫ s in Ioi (1 : ℝ),
        (1 - Real.exp (-(w * s * msmScale n α))) * (ρ s - paretoPDFReal 1 α s) := by
    rw [generalSuccessProb_def, successProb_def, ← integral_sub hint_ρ hint_p]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  have hunion : Ioc (1 : ℝ) M ∪ Ioi M = Ioi (1 : ℝ) := Ioc_union_Ioi_eq_Ioi hM1
  have hint_diff : IntegrableOn
      (fun s ↦ (1 - Real.exp (-(w * s * msmScale n α))) * (ρ s - paretoPDFReal 1 α s))
      (Ioi (1 : ℝ)) := by
    refine (hint_ρ.sub hint_p).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    exact (mul_sub (1 - Real.exp (-(w * s * msmScale n α))) (ρ s) (paretoPDFReal 1 α s)).symm
  have hint_abs_diff : IntegrableOn
      (fun s ↦ (1 - Real.exp (-(w * s * msmScale n α))) * |ρ s - paretoPDFReal 1 α s|)
      (Ioi (1 : ℝ)) := by
    have hnorm : IntegrableOn
        (fun s ↦ ‖(1 - Real.exp (-(w * s * msmScale n α))) * (ρ s - paretoPDFReal 1 α s)‖)
        (Ioi (1 : ℝ)) := hint_diff.norm
    refine hnorm.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hw.le
        (zero_le_one.trans hs.le)) (msmScale_nonneg n α)))]
  have habs_le : |generalSuccessProb ρ n α w - successProb n α w| ≤
      (∫ s in Ioc (1 : ℝ) M,
        (1 - Real.exp (-(w * s * msmScale n α))) * |ρ s - paretoPDFReal 1 α s|) +
      (∫ s in Ioi M,
        (1 - Real.exp (-(w * s * msmScale n α))) * |ρ s - paretoPDFReal 1 α s|) := by
    rw [hdiff_int]
    calc |∫ s in Ioi (1 : ℝ),
            (1 - Real.exp (-(w * s * msmScale n α))) * (ρ s - paretoPDFReal 1 α s)|
        ≤ ∫ s in Ioi (1 : ℝ),
            ‖(1 - Real.exp (-(w * s * msmScale n α))) * (ρ s - paretoPDFReal 1 α s)‖ := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm
              (fun s ↦ (1 - Real.exp (-(w * s * msmScale n α))) * (ρ s - paretoPDFReal 1 α s)))
      _ = ∫ s in Ioi (1 : ℝ),
            (1 - Real.exp (-(w * s * msmScale n α))) * |ρ s - paretoPDFReal 1 α s| := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (one_sub_exp_neg_nonneg
              (mul_nonneg (mul_nonneg hw.le (zero_le_one.trans hs.le)) (msmScale_nonneg n α)))]
      _ = (∫ s in Ioc (1 : ℝ) M,
            (1 - Real.exp (-(w * s * msmScale n α))) * |ρ s - paretoPDFReal 1 α s|) +
          (∫ s in Ioi M,
            (1 - Real.exp (-(w * s * msmScale n α))) * |ρ s - paretoPDFReal 1 α s|) := by
          rw [← hunion]
          exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hint_abs_diff.mono_set (hunion ▸ Set.subset_union_left))
            (hint_abs_diff.mono_set (hunion ▸ Set.subset_union_right))
  have h_loc_le : (∫ s in Ioc (1 : ℝ) M,
      (1 - Real.exp (-(w * s * msmScale n α))) * |ρ s - paretoPDFReal 1 α s|) ≤
      (w * M * msmScale n α) * C_loc := by
    have hdom_all : IntegrableOn (fun s : ℝ ↦ ‖ρ s‖ + paretoPDFReal 1 α s) (Ioi (1 : ℝ)) :=
      hρ_int.norm.add (integrableOn_paretoPDFReal_Ioi hα0)
    have hdom : IntegrableOn (fun s : ℝ ↦ (w * M * msmScale n α) * (‖ρ s‖ + paretoPDFReal 1 α s))
        (Ioc (1 : ℝ) M) :=
      (hdom_all.mono_set (hunion ▸ Set.subset_union_left)).const_mul _
    calc (∫ s in Ioc (1 : ℝ) M,
          (1 - Real.exp (-(w * s * msmScale n α))) * |ρ s - paretoPDFReal 1 α s|)
        ≤ ∫ s in Ioc (1 : ℝ) M, (w * M * msmScale n α) * (‖ρ s‖ + paretoPDFReal 1 α s) := by
          refine setIntegral_mono_on (hint_abs_diff.mono_set (hunion ▸ Set.subset_union_left))
            hdom measurableSet_Ioc fun s hs ↦ ?_
          have h1 : 1 - Real.exp (-(w * s * msmScale n α)) ≤ w * M * msmScale n α := by
            calc 1 - Real.exp (-(w * s * msmScale n α))
                ≤ w * s * msmScale n α := one_sub_exp_neg_le_self _
              _ ≤ w * M * msmScale n α := by
                have h_ord : w * s ≤ w * M := mul_le_mul_of_nonneg_left hs.2 hw.le
                exact mul_le_mul_of_nonneg_right h_ord (msmScale_nonneg n α)
          have h2 : |ρ s - paretoPDFReal 1 α s| ≤ ‖ρ s‖ + paretoPDFReal 1 α s := by
            rw [← Real.norm_eq_abs]
            calc ‖ρ s - paretoPDFReal 1 α s‖
                ≤ ‖ρ s‖ + ‖paretoPDFReal 1 α s‖ := norm_sub_le _ _
              _ = ‖ρ s‖ + paretoPDFReal 1 α s := by
                rw [Real.norm_of_nonneg (paretoPDFReal_nonneg zero_le_one hα0.le s)]
          have hwm_nn : 0 ≤ w * M * msmScale n α :=
            mul_nonneg (mul_nonneg hw.le hM_pos.le) (msmScale_nonneg n α)
          exact mul_le_mul h1 h2 (abs_nonneg _) hwm_nn
      _ = (w * M * msmScale n α) * C_loc := integral_const_mul _ _
  have h_tail_le : (∫ s in Ioi M,
      (1 - Real.exp (-(w * s * msmScale n α))) * |ρ s - paretoPDFReal 1 α s|) ≤
      η * successProb n α w := by
    calc (∫ s in Ioi M,
          (1 - Real.exp (-(w * s * msmScale n α))) * |ρ s - paretoPDFReal 1 α s|)
        ≤ ∫ s in Ioi M,
            η * ((1 - Real.exp (-(w * s * msmScale n α))) * paretoPDFReal 1 α s) := by
          refine setIntegral_mono_on (hint_abs_diff.mono_set (hunion ▸ Set.subset_union_right))
            ((hint_p.mono_set (hunion ▸ Set.subset_union_right)).const_mul η)
            measurableSet_Ioi fun s hs ↦ ?_
          have hnn : 0 ≤ 1 - Real.exp (-(w * s * msmScale n α)) :=
            one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hw.le
              (zero_le_one.trans (hM1.trans hs.le))) (msmScale_nonneg n α))
          calc (1 - Real.exp (-(w * s * msmScale n α))) * |ρ s - paretoPDFReal 1 α s|
              ≤ (1 - Real.exp (-(w * s * msmScale n α))) * (η * paretoPDFReal 1 α s) :=
                mul_le_mul_of_nonneg_left (htail_bound s hs) hnn
            _ = η * ((1 - Real.exp (-(w * s * msmScale n α))) * paretoPDFReal 1 α s) := by ring
      _ = η * ∫ s in Ioi M, (1 - Real.exp (-(w * s * msmScale n α))) * paretoPDFReal 1 α s :=
          integral_const_mul _ _
      _ ≤ η * successProb n α w := by
          refine mul_le_mul_of_nonneg_left ?_ hη.le
          rw [successProb_def]
          exact setIntegral_mono_set hint_p
            ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦
              mul_nonneg (one_sub_exp_neg_nonneg (mul_nonneg (mul_nonneg hw.le
                (zero_le_one.trans hs.le)) (msmScale_nonneg n α)))
                (paretoPDFReal_nonneg zero_le_one hα0.le s)))
            (ae_of_all _ fun _ hs ↦ Ioi_subset_Ioi hM1 hs)
  have hscaled_loc : ((n : ℝ) / w ^ α) * ((w * M * msmScale n α) * C_loc) =
      A * (n : ℝ) ^ (-(1 / α - 1)) := by
    rw [msmScale_def]
    have hw_div : w / w ^ α = w ^ (1 - α) := by
      conv_lhs => lhs; rw [← Real.rpow_one w]
      rw [← Real.rpow_sub hw]
    have hn_mul : (n : ℝ) * (n : ℝ) ^ (-(1 / α)) = (n : ℝ) ^ (-(1 / α - 1)) := by
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      congr 2
      ring
    calc ((n : ℝ) / w ^ α) * ((w * M * (n : ℝ) ^ (-(1 / α))) * C_loc)
        = ((w / w ^ α) * M * C_loc) * ((n : ℝ) * (n : ℝ) ^ (-(1 / α))) := by ring
      _ = A * (n : ℝ) ^ (-(1 / α - 1)) := by rw [hw_div, hn_mul]
  have hscaled_tail : ((n : ℝ) / w ^ α) * (η * successProb n α w) ≤ ε / 2 := by
    have hsp := successProb_le_const_mul hα0 hα1 hn_pos_nat hw
    calc ((n : ℝ) / w ^ α) * (η * successProb n α w)
        ≤ ((n : ℝ) / w ^ α) * (η * (K * (w ^ α / (n : ℝ)))) := by
          gcongr
      _ = η * K := by field_simp [hn_pos.ne', hw_pos.ne']
      _ = ε / 2 := by dsimp [η]; field_simp [hK.ne']
  have hdist1 := hN₁ n ((le_max_left N₁ 1).trans hn)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hA_nn (Real.rpow_nonneg hn_pos.le _))] at hdist1
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (div_nonneg hn_pos.le hw_pos.le) (abs_nonneg _))]
  calc ((n : ℝ) / w ^ α) * |generalSuccessProb ρ n α w - successProb n α w|
      ≤ ((n : ℝ) / w ^ α) * ((w * M * msmScale n α) * C_loc + η * successProb n α w) :=
        mul_le_mul_of_nonneg_left (habs_le.trans (add_le_add h_loc_le h_tail_le))
          (div_nonneg hn_pos.le hw_pos.le)
    _ = A * (n : ℝ) ^ (-(1 / α - 1)) + ((n : ℝ) / w ^ α) * (η * successProb n α w) := by
        rw [mul_add, hscaled_loc]
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hdist1 hscaled_tail
    _ = ε := add_halves ε

end Papers.arxiv_2603_13159
