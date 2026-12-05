module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Zamolodtchikov, "A Minimax Theory of
   Nonparametric Regression Under Covariate Shift", arXiv:2603.05897v1,
   https://arxiv.org/abs/2603.05897. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import Papers.arxiv_2603_05897.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer Function Properties, Integrability Index Bounds, and Boundary Example

Formalization under standard Lean axioms of transfer-function properties, lower bounds on
`integrabilityIndex` via moments and Rényi divergence, one-dimensional coordinate helpers, and the
power-tail / log-Pareto boundary example from Section 4.1 and Appendices A.4 and C of Petr
Zamolodtchikov's preprint *A Minimax Theory of Nonparametric Regression Under Covariate Shift*
(`arXiv:2603.05897v1`).

## Main declarations

* `Papers.«arxiv-2603.05897».InLocalMassClass.mono`: parameter monotonicity of local-mass class.
* `Papers.«arxiv-2603.05897».transferFn_rpow_inv_mono`,
  `Papers.«arxiv-2603.05897».transferFn_toReal_rpow_inv_mono`,
  `Papers.«arxiv-2603.05897».transferFn_log_convex`,
  `Papers.«arxiv-2603.05897».transferFn_toReal_log_convex`: monotonicity of $\mathcal{T}^{1/\gamma}$
  and log-convexity of $\mathcal{T}(P, Q, \gamma)$.
* `Papers.«arxiv-2603.05897».measure_localDensity_le_mul_transferFn`,
  `Papers.«arxiv-2603.05897».measureReal_localDensity_le_mul_transferFn`: Markov sublevel bound.
* `Papers.«arxiv-2603.05897».le_integrabilityIndex_of_moment_lt_top`,
  `Papers.«arxiv-2603.05897».le_integrabilityIndex_of_integrable_norm_rpow`,
  `Papers.«arxiv-2603.05897».integrabilityIndex_mul_le_of_renyiDiv_lt_top`: moment and Rényi
  lower bounds on `integrabilityIndex`.
* `Papers.«arxiv-2603.05897».coord0Equiv`, `Papers.«arxiv-2603.05897».lintegral_coord0`,
  `Papers.«arxiv-2603.05897».isProbabilityMeasure_coord0_Ioi`,
  `Papers.«arxiv-2603.05897».transferFn_coord0_Ioi`,
  `Papers.«arxiv-2603.05897».measureReal_closedBall_coord0_Ici`,
  `Papers.«arxiv-2603.05897».support_coord0_Ici`,
  `Papers.«arxiv-2603.05897».lintegral_Ioi_eq_top_of_rpow_neg_one_le`,
  `Papers.«arxiv-2603.05897».integrabilityIndex_eq_ofReal_of_crit`: one-dimensional integration
  and integrability-index characterization helpers.
* `Papers.«arxiv-2603.05897».powerTailMeasure`, `Papers.«arxiv-2603.05897».logParetoMeasure`,
  `Papers.«arxiv-2603.05897».integrabilityIndex_powerTail_logPareto`: boundary pair ($c \le 1$
  vs $c > 1$ at $\gamma^*$).

## Source correspondence

From `main.tex`: Section 4.1 (`\label{lem.moments.gamma}`,
`\label{lem.renyi.to.gamma}`, `\label{lem.ratio.bound.main.text}`), Appendix A.4
(`\label{app.lower.bound}`), and Appendix C (`\label{lem.ratio.bound}`,
`\label{lem.pseudo.moment}`).

## Source notes

* `\label{lem.ratio.bound}` (ii): writes $\mathcal{T}(P, Q, \gamma)^\gamma$ instead of
  $\mathcal{T}(P, Q, \gamma)^{1/\gamma}$; formalized here with $1/\gamma$.
* `\label{lem.renyi.to.gamma}`: writes $D_\alpha(P, Q) < \infty$ without $1 < \alpha$ instead
  of $D_\alpha(Q \Vert P) < \infty$ ($1 < \alpha$); formalized with $Q \Vert P$ and $1 < \alpha$.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2603_05897

private lemma rpow_inv_rpow {x y : ℝ} (hx : 0 ≤ x) : (x⁻¹) ^ y = x ^ (-y) := by
  rw [Real.inv_rpow hx, ← Real.rpow_neg hx]

/-! ### 1. Transfer function structural properties and Markov inequality -/

section StructuralProperties

/-- Monotonicity of `InLocalMassClass D θ P` in `D` and `θ`. -/
theorem InLocalMassClass.mono {d : ℕ} {D D' θ θ' : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hD : D ≤ D') (hθ : θ ≤ θ') : InLocalMassClass D' θ' P := by
  rcases hP with ⟨hprob, hDpos, hθpos, p, hpm, hpb, hwith, hsupp, hball⟩
  refine ⟨hprob, hDpos.trans_le hD, hθpos.trans_le hθ, p, hpm,
    fun x ↦ ⟨(hpb x).1, (hpb x).2.trans hD⟩, hwith, hsupp, fun x hx r hr ↦ ?_⟩
  rcases hball x hx r hr with ⟨hlo, hhi⟩
  have hpr : 0 ≤ p x * r ^ d := mul_nonneg (hpb x).1 (pow_nonneg hr.1.le d)
  refine ⟨le_trans ?_ hlo, hhi.trans ?_⟩
  · rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (inv_anti₀ hθpos hθ) hpr
  · rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hθ hpr

/-- For a probability measure `Q` and `0 ≤ γ ≤ s` (`0 < s`),
`transferFn P Q γ ≤ transferFn P Q s ^ (γ / s)`. -/
theorem transferFn_le_rpow_div {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure Q] {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 < s) (hγs : γ ≤ s) :
    transferFn P Q γ ≤ transferFn P Q s ^ (γ / s) := by
  rcases hγ.eq_or_lt with rfl | hγ_pos; · simp
  rcases hγs.eq_or_lt with rfl | hγs_lt; · simp [div_self hs.ne']
  let p : ℝ := s / γ; let q : ℝ := p / (p - 1)
  have hp_gt : 1 < p := (one_lt_div hγ_pos).mpr hγs_lt
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp_gt, by
    have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp_gt.ne'; dsimp [q]; field_simp; ring⟩
  have hmeas : AEMeasurable (fun x ↦ (P.rnDeriv volume x)⁻¹ ^ γ) Q :=
    ((Measure.measurable_rnDeriv P volume).inv.pow_const γ).aemeasurable
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq Q hpq hmeas
    (aemeasurable_const (α := EuclideanSpace ℝ (Fin d)) (b := (1 : ℝ≥0∞)))
  have hpow : (∫⁻ x, ((P.rnDeriv volume x)⁻¹ ^ γ) ^ p ∂Q) = transferFn P Q s := by
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.rpow_mul]; congr 1; dsimp [p]; field_simp [hγ_pos.ne']
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one, ← transferFn_def] at hholder
  rw [hpow] at hholder; simpa [p] using hholder

/-- Monotonicity of `γ ↦ transferFn P Q γ ^ (1 / γ)` on `(0, ∞)`. -/
theorem transferFn_rpow_inv_mono {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure Q] {γ s : ℝ} (hγ : 0 < γ) (hγs : γ ≤ s) :
    transferFn P Q γ ^ (1 / γ) ≤ transferFn P Q s ^ (1 / s) := by
  have hs : 0 < s := hγ.trans_le hγs
  calc transferFn P Q γ ^ (1 / γ) ≤ (transferFn P Q s ^ (γ / s)) ^ (1 / γ) :=
        ENNReal.rpow_le_rpow (transferFn_le_rpow_div P Q hγ.le hs hγs) (by positivity)
    _ = transferFn P Q s ^ (1 / s) := by
        rw [← ENNReal.rpow_mul]; congr 1; field_simp [hγ.ne', hs.ne']

/-- Real-valued monotonicity of `γ ↦ (transferFn P Q γ).toReal ^ (1 / γ)` on `(0, s]`. -/
theorem transferFn_toReal_rpow_inv_mono {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure Q] {γ s : ℝ} (hγ : 0 < γ) (hγs : γ ≤ s)
    (hfin : transferFn P Q s < ⊤) :
    (transferFn P Q γ).toReal ^ (1 / γ) ≤ (transferFn P Q s).toReal ^ (1 / s) := by
  have hs : 0 < s := hγ.trans_le hγs; rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow]
  exact ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin.ne)
    (transferFn_rpow_inv_mono P Q hγ hγs)

/-- Log-convexity of `γ ↦ transferFn P Q γ` on `[0, ∞)`. -/
theorem transferFn_log_convex {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    {γ₁ γ₂ t : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    transferFn P Q (t * γ₁ + (1 - t) * γ₂) ≤
      transferFn P Q γ₁ ^ t * transferFn P Q γ₂ ^ (1 - t) := by
  have hm₁ : AEMeasurable (fun x ↦ (P.rnDeriv volume x)⁻¹ ^ γ₁) Q :=
    ((Measure.measurable_rnDeriv P volume).inv.pow_const γ₁).aemeasurable
  have hm₂ : AEMeasurable (fun x ↦ (P.rnDeriv volume x)⁻¹ ^ γ₂) Q :=
    ((Measure.measurable_rnDeriv P volume).inv.pow_const γ₂).aemeasurable
  refine le_trans (le_of_eq (lintegral_congr fun x ↦ ?_))
    (ENNReal.lintegral_mul_norm_pow_le hm₁ hm₂ ht.1 (sub_nonneg.mpr ht.2) (by ring))
  rw [ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg ht.1 hγ₁) (mul_nonneg (sub_nonneg.mpr ht.2) hγ₂),
    mul_comm t γ₁, mul_comm (1 - t) γ₂, ENNReal.rpow_mul, ENNReal.rpow_mul]

/-- Real-valued log-convexity of `γ ↦ (transferFn P Q γ).toReal` on `[0, ∞)`. -/
theorem transferFn_toReal_log_convex {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    {γ₁ γ₂ t : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hfin₁ : transferFn P Q γ₁ < ⊤) (hfin₂ : transferFn P Q γ₂ < ⊤) :
    (transferFn P Q (t * γ₁ + (1 - t) * γ₂)).toReal ≤
      (transferFn P Q γ₁).toReal ^ t * (transferFn P Q γ₂).toReal ^ (1 - t) := by
  have hprod_ne : transferFn P Q γ₁ ^ t * transferFn P Q γ₂ ^ (1 - t) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ht.1 hfin₁.ne)
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr ht.2) hfin₂.ne)
  simpa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using
    ENNReal.toReal_mono hprod_ne (transferFn_log_convex P Q hγ₁ hγ₂ ht)

/-- Markov's inequality for `transferFn`. -/
theorem measure_localDensity_le_mul_transferFn {d : ℕ} {D θ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hQ : Q ≪ volume) {t γ : ℝ} (ht : 0 < t) (hγ : 0 ≤ γ) :
    Q {x | localDensity hP x ≤ t} ≤ ENNReal.ofReal t ^ γ * transferFn P Q γ := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | localDensity hP x ≤ t}
  have hS_meas : MeasurableSet S := measurableSet_le (measurable_localDensity hP) measurable_const
  have ht_pos : 0 < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht
  have hsub : (ENNReal.ofReal t)⁻¹ ^ γ * Q S ≤ transferFn P Q γ := by
    rw [transferFn_eq_lintegral_localDensity hP hQ γ]
    calc (ENNReal.ofReal t)⁻¹ ^ γ * Q S = ∫⁻ _ in S, (ENNReal.ofReal t)⁻¹ ^ γ ∂Q := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in S, (ENNReal.ofReal (localDensity hP x))⁻¹ ^ γ ∂Q := setLIntegral_mono' hS_meas
          fun x hx ↦ ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hx)) hγ
      _ ≤ ∫⁻ x, (ENNReal.ofReal (localDensity hP x))⁻¹ ^ γ ∂Q := setLIntegral_le_lintegral _ _
  calc Q S = (ENNReal.ofReal t ^ γ * (ENNReal.ofReal t)⁻¹ ^ γ) * Q S := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hγ,
          ENNReal.mul_inv_cancel ht_pos.ne' ENNReal.ofReal_ne_top, ENNReal.one_rpow, one_mul]
    _ = ENNReal.ofReal t ^ γ * ((ENNReal.ofReal t)⁻¹ ^ γ * Q S) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal t ^ γ * transferFn P Q γ := mul_le_mul_right hsub _

/-- Real-valued Markov bound for `transferFn` when `transferFn P Q γ < ⊤`. -/
theorem measureReal_localDensity_le_mul_transferFn {d : ℕ} {D θ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hQ : Q ≪ volume) {t γ : ℝ} (ht : 0 < t) (hγ : 0 ≤ γ) (hfin : transferFn P Q γ < ⊤) :
    Q.real {x | localDensity hP x ≤ t} ≤ t ^ γ * (transferFn P Q γ).toReal := by
  have hrhs_ne : ENNReal.ofReal t ^ γ * transferFn P Q γ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg' (ENNReal.ofReal_pos.mpr ht)
      ENNReal.ofReal_ne_top) hfin.ne
  simpa [MeasureTheory.measureReal_def, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal ht.le] using
    ENNReal.toReal_mono hrhs_ne (measure_localDensity_le_mul_transferFn hP hQ ht hγ)

end StructuralProperties

/-! ### 2. Lower bounds on `integrabilityIndex` via moments and Rényi divergence -/

section IntegrabilityLowerBounds

/-- In dimension `d = 0`, `transferFn Q Q γ = 1` for any `HasLebesgueDensity 0 Q`. -/
theorem transferFn_self_eq_one_of_dim_zero {Q : Measure (EuclideanSpace ℝ (Fin 0))}
    (hQ : HasLebesgueDensity 0 Q) (γ : ℝ) : transferFn Q Q γ = 1 := by
  have _hQ_prob := hQ.isProbabilityMeasure
  have hQ_eq : Q = volume := by
    rw [volume_euclideanSpace_eq_dirac (Fin 0)]; ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · simp [Set.eq_univ_of_forall fun y ↦ by rwa [Subsingleton.elim y x]]
  rw [hQ_eq, transferFn_def]
  calc ∫⁻ x : EuclideanSpace ℝ (Fin 0), (volume.rnDeriv volume x)⁻¹ ^ γ ∂volume
      = ∫⁻ _ : EuclideanSpace ℝ (Fin 0), (1 : ℝ≥0∞) ∂volume :=
        lintegral_congr_ae ((Measure.rnDeriv_self volume).mono fun x hx ↦ by
          dsimp only; rw [hx, inv_one, ENNReal.one_rpow])
    _ = 1 := by simp [volume_euclideanSpace_eq_dirac]

/-- In dimension `d = 0`, `integrabilityIndex Q Q = ⊤` for any `HasLebesgueDensity 0 Q`. -/
theorem integrabilityIndex_eq_top_of_dim_zero {Q : Measure (EuclideanSpace ℝ (Fin 0))}
    (hQ : HasLebesgueDensity 0 Q) : integrabilityIndex Q Q = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_)
  rcases ENNReal.lt_iff_exists_coe.mp hb with ⟨c, rfl, _⟩
  exact lt_integrabilityIndex_iff.mpr ⟨c + 1,
    (transferFn_self_eq_one_of_dim_zero hQ ((c + 1 : ℝ≥0) : ℝ)) ▸ ENNReal.one_lt_top,
    ENNReal.coe_lt_coe.mpr (lt_add_one c)⟩

/-- Integrability of `x ↦ (1 + ‖x‖ ^ (ρ + ε)) ^ (-d / ρ)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem lintegral_one_add_norm_rpow_lt_top {d : ℕ} (hd : 0 < d) {ρ ε : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((1 + ‖x‖ ^ (ρ + ε)) ^ (-(d : ℝ) / ρ)) ∂volume < ⊤ := by
  let s : ℝ := ρ + ε; let e : ℝ := (d : ℝ) / ρ; let r : ℝ := s * e
  have hs_pos : 0 < s := add_pos hρ hε
  have hd_lt_r : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < r := by
    rw [finrank_euclideanSpace_fin]
    have h1 : 1 < s / ρ := (one_lt_div hρ).mpr (by linarith)
    nlinarith [show (0 : ℝ) < d from Nat.cast_pos.mpr hd, show e = (d : ℝ) / ρ from rfl,
      show r = (d : ℝ) * (s / ρ) by dsimp [r, e]; ring]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      (1 + ‖x‖ ^ s) ^ (-e) ≤ (2 : ℝ) ^ r * (1 + ‖x‖) ^ (-r) := fun x ↦ by
    have h1x : 1 + ‖x‖ ≤ 2 * max 1 ‖x‖ := by
      rcases le_total ‖x‖ 1 with hx | hx
      · rw [max_eq_left hx]; linarith
      · rw [max_eq_right hx]; linarith
    have hmax : (max 1 ‖x‖) ^ s ≤ 1 + ‖x‖ ^ s := by
      rcases le_total ‖x‖ 1 with hx | hx
      · rw [max_eq_left hx, Real.one_rpow]; linarith [Real.rpow_nonneg (norm_nonneg x) s]
      · rw [max_eq_right hx]; linarith
    have hpow_le : (1 + ‖x‖) ^ s ≤ (2 : ℝ) ^ s * (1 + ‖x‖ ^ s) :=
      calc (1 + ‖x‖) ^ s ≤ (2 * max 1 ‖x‖) ^ s := Real.rpow_le_rpow (by positivity) h1x hs_pos.le
        _ = (2 : ℝ) ^ s * (max 1 ‖x‖) ^ s :=
            Real.mul_rpow zero_le_two (le_trans zero_le_one (le_max_left _ _))
        _ ≤ (2 : ℝ) ^ s * (1 + ‖x‖ ^ s) := mul_le_mul_of_nonneg_left hmax (by positivity)
    have hbase : (2 : ℝ) ^ (-s) * (1 + ‖x‖) ^ s ≤ 1 + ‖x‖ ^ s := by
      calc (2 : ℝ) ^ (-s) * (1 + ‖x‖) ^ s ≤ (2 : ℝ) ^ (-s) * ((2 : ℝ) ^ s * (1 + ‖x‖ ^ s)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = 1 + ‖x‖ ^ s := by
            rw [← mul_assoc, ← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero, one_mul]
    calc (1 + ‖x‖ ^ s) ^ (-e) ≤ ((2 : ℝ) ^ (-s) * (1 + ‖x‖) ^ s) ^ (-e) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hbase (neg_nonpos.mpr (by positivity))
      _ = ((2 : ℝ) ^ (-s)) ^ (-e) * ((1 + ‖x‖) ^ s) ^ (-e) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ r * (1 + ‖x‖) ^ (-r) := by
          rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul (by positivity)]
          simp [r, neg_mul, mul_neg]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖ ^ s) ^ (-e)) :=
    (measurable_const.add (continuous_norm.measurable.pow_const s)).pow_const (-e)
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖ ^ s) ^ (-e)) volume :=
    ((integrable_one_add_norm hd_lt_r).const_mul ((2 : ℝ) ^ r)).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt x)
  calc ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + ‖x‖ ^ s) ^ (-(d : ℝ) / ρ)) ∂volume
      = ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + ‖x‖ ^ s) ^ (-e)) ∂volume := by
        simp [e, neg_div]
    _ = ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin d), (1 + ‖x‖ ^ s) ^ (-e) ∂volume) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Under `HasLebesgueDensity d Q` and finite moment of order `ρ + ε`,
`transferFn Q Q (ρ / (ρ + d)) < ⊤`. -/
theorem transferFn_self_lt_top_of_moment_lt_top {d : ℕ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} (hQ : HasLebesgueDensity d Q)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hmom : ∫⁻ x, ENNReal.ofReal (1 + ‖x‖ ^ (ρ + ε)) ∂Q < ⊤) :
    transferFn Q Q (ρ / (ρ + d)) < ⊤ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.cast_zero, add_zero, div_self hρ.ne']
    exact (transferFn_self_eq_one_of_dim_zero hQ 1).symm ▸ ENNReal.one_lt_top
  · rcases exists_density_of_hasLebesgueDensity hQ with ⟨q, hq_meas, hq_nn, hq_eq⟩
    let γ : ℝ := ρ / (ρ + d); let τ : ℝ := (d : ℝ) / (ρ + d)
    have hρd_pos : 0 < ρ + d := by positivity
    have hτ_pos : 0 < τ := div_pos (Nat.cast_pos.mpr hd) hρd_pos
    have hτ_lt : τ < 1 := (div_lt_one hρd_pos).mpr (by linarith)
    have h1τ : 1 - τ = γ := by dsimp [τ, γ]; field_simp; ring
    let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun x ↦ ENNReal.ofReal (1 + ‖x‖ ^ (ρ + ε)) * ENNReal.ofReal (q x)
    let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun x ↦ ENNReal.ofReal ((1 + ‖x‖ ^ (ρ + ε)) ^ (-(d : ℝ) / ρ))
    have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ (ρ + ε)) :=
      measurable_const.add (continuous_norm.measurable.pow_const (ρ + ε))
    have hm2 : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖ ^ (ρ + ε)) ^ (-(d : ℝ) / ρ) :=
      hm1.pow_const (-(d : ℝ) / ρ)
    have hT_eq : transferFn Q Q γ = ∫⁻ x, f x ^ τ * g x ^ (1 - τ) ∂volume := by
      rw [transferFn_eq_lintegral_withDensity_ofReal hq_meas hq_eq hq_meas hq_eq γ]
      refine lintegral_congr fun x ↦ ?_; have h1x_pos : 0 < 1 + ‖x‖ ^ (ρ + ε) := by positivity
      have hprod_pow : g x ^ (1 - τ) = ENNReal.ofReal (1 + ‖x‖ ^ (ρ + ε)) ^ (-τ) := by
        dsimp [g]; rw [← ENNReal.ofReal_rpow_of_pos h1x_pos, ← ENNReal.rpow_mul, h1τ]
        congr 2; dsimp [γ, τ]; field_simp [hρ.ne', hρd_pos.ne']
      rw [hprod_pow, ENNReal.mul_rpow_of_nonneg _ _ hτ_pos.le, mul_assoc,
        mul_comm (ENNReal.ofReal (q x) ^ τ), ← mul_assoc,
        ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr h1x_pos).ne' ENNReal.ofReal_ne_top,
        add_neg_cancel, ENNReal.rpow_zero, one_mul]
      rcases (hq_nn x).eq_or_lt with hq0 | hq_pos
      · simp [← hq0, ENNReal.zero_rpow_of_pos hτ_pos]
      · have hqx_ne : ENNReal.ofReal (q x) ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
        rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg]
        nth_rw 1 [← ENNReal.rpow_one (ENNReal.ofReal (q x))]
        rw [← ENNReal.rpow_add _ _ hqx_ne ENNReal.ofReal_ne_top, ← sub_eq_add_neg, ← h1τ,
          sub_sub_cancel]
    have hf_int : ∫⁻ x, f x ∂volume = ∫⁻ x, ENNReal.ofReal (1 + ‖x‖ ^ (ρ + ε)) ∂Q := by
      rw [hq_eq, lintegral_withDensity_eq_lintegral_mul volume
        (f := fun x ↦ ENNReal.ofReal (q x)) (g := fun x ↦ ENNReal.ofReal (1 + ‖x‖ ^ (ρ + ε)))
        (ENNReal.measurable_ofReal.comp hq_meas) (ENNReal.measurable_ofReal.comp hm1)]
      exact lintegral_congr fun x ↦ mul_comm _ _
    have hT_le : transferFn Q Q γ ≤ (∫⁻ x, f x ∂volume) ^ τ * (∫⁻ x, g x ∂volume) ^ (1 - τ) := by
      rw [hT_eq]
      exact ENNReal.lintegral_mul_norm_pow_le (μ := volume)
        ((ENNReal.measurable_ofReal.comp hm1).mul
          (ENNReal.measurable_ofReal.comp hq_meas)).aemeasurable
        (ENNReal.measurable_ofReal.comp hm2).aemeasurable hτ_pos.le (sub_pos.mpr hτ_lt).le (by ring)
    refine hT_le.trans_lt (ENNReal.mul_lt_top ?_ ?_)
    · rw [hf_int]; exact ENNReal.rpow_lt_top_of_nonneg hτ_pos.le hmom.ne
    · exact ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hτ_lt.le)
        (lintegral_one_add_norm_rpow_lt_top hd hρ hε).ne

/-- Lower bound `ENNReal.ofReal (ρ / (ρ + d)) ≤ integrabilityIndex Q Q` from finite generalized
moment of order `ρ + ε`. -/
theorem le_integrabilityIndex_of_moment_lt_top {d : ℕ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} (hQ : HasLebesgueDensity d Q)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hmom : ∫⁻ x, ENNReal.ofReal (1 + ‖x‖ ^ (ρ + ε)) ∂Q < ⊤) :
    ENNReal.ofReal (ρ / (ρ + d)) ≤ integrabilityIndex Q Q := by
  let γ : ℝ≥0 := ⟨ρ / (ρ + d), by positivity⟩
  have hle : (γ : ℝ≥0∞) ≤ integrabilityIndex Q Q := by
    rw [integrabilityIndex_def]
    exact le_iSup₂ (f := fun (g : ℝ≥0) (_ : transferFn Q Q (g : ℝ) < ⊤) ↦ (g : ℝ≥0∞)) γ
      (transferFn_self_lt_top_of_moment_lt_top hQ hρ hε hmom)
  rw [← show (γ : ℝ) = ρ / (ρ + d) from rfl, ENNReal.ofReal_coe_nnreal]; exact hle

/-- Equivalence between `Integrable (fun x ↦ ‖x‖ ^ r) Q` and
`∫⁻ x, ENNReal.ofReal (1 + ‖x‖ ^ r) ∂Q < ⊤` for finite measures `Q`. -/
theorem integrable_norm_rpow_iff_lintegral_lt_top {d : ℕ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure Q] {r : ℝ} (_hr : 0 ≤ r) :
    Integrable (fun x ↦ ‖x‖ ^ r) Q ↔ ∫⁻ x, ENNReal.ofReal (1 + ‖x‖ ^ r) ∂Q < ⊤ := by
  constructor
  · intro hint
    have hint' : Integrable (fun x ↦ 1 + ‖x‖ ^ r) Q := (integrable_const (1 : ℝ)).add hint
    have hnn : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ 1 + ‖x‖ ^ r :=
      fun x ↦ add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg x) r)
    rw [(ofReal_integral_eq_lintegral_ofReal hint' (Eventually.of_forall hnn)).symm]
    exact ENNReal.ofReal_lt_top
  · intro hfin
    refine ⟨(continuous_norm.measurable.pow_const r).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    exact lt_of_le_of_lt (lintegral_mono fun x ↦ by
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) r)]
      exact ENNReal.ofReal_le_ofReal (by linarith)) hfin

/-- Lower bound `ENNReal.ofReal (ρ / (ρ + d)) ≤ integrabilityIndex Q Q` from
`Integrable (fun x ↦ ‖x‖ ^ (ρ + ε)) Q`. -/
theorem le_integrabilityIndex_of_integrable_norm_rpow {d : ℕ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} (hQ : HasLebesgueDensity d Q)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hint : Integrable (fun x ↦ ‖x‖ ^ (ρ + ε)) Q) :
    ENNReal.ofReal (ρ / (ρ + d)) ≤ integrabilityIndex Q Q := by
  have _hQ_prob := hQ.isProbabilityMeasure
  exact le_integrabilityIndex_of_moment_lt_top hQ hρ hε
    ((integrable_norm_rpow_iff_lintegral_lt_top (by positivity)).mp hint)

private lemma integrabilityIndex_mul_le_of_renyiDiv_lt_top_aux {d : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (hα : 1 < α) (hdiv : InformationTheory.renyiDiv (ENNReal.ofReal α) Q P < ⊤) :
    integrabilityIndex P P * ENNReal.ofReal ((α - 1) / α) ≤ integrabilityIndex P Q := by
  have hα₀ : 0 < α := zero_lt_one.trans hα; have hα_sub : 0 < α - 1 := sub_pos.mpr hα
  have hhell_lt : InformationTheory.hellingerIntegral α Q P < ⊤ := by
    rw [InformationTheory.renyiDiv_ofReal hα₀ hα.ne' Q P] at hdiv; by_contra! hnot
    rw [top_le_iff.mp hnot, ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hα_sub)] at hdiv
    simp at hdiv
  have hQP : Q ≪ P := by
    by_contra hnot; rw [InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hα hnot] at hhell_lt
    exact (lt_irrefl ⊤) hhell_lt
  rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac hα hQP] at hhell_lt
  let c : ℝ := (α - 1) / α; let β : ℝ := α / (α - 1)
  have hc_pos : 0 < c := div_pos hα_sub hα₀
  have hpq : α.HolderConjugate β :=
    Real.holderConjugate_iff.mpr ⟨hα, by dsimp [β]; field_simp; ring⟩
  have hstep : ∀ s : ℝ≥0, transferFn P P (s : ℝ) < ⊤ →
      (s : ℝ≥0∞) * ENNReal.ofReal c ≤ integrabilityIndex P Q := fun s hs_fin ↦ by
    let γ : ℝ≥0 := ⟨(s : ℝ) * c, mul_nonneg s.coe_nonneg hc_pos.le⟩
    have hγ_fin : transferFn P Q (γ : ℝ) < ⊤ := by
      have hmp : AEMeasurable (fun x ↦ (P.rnDeriv volume x)⁻¹ ^ (γ : ℝ)) P :=
        ((Measure.measurable_rnDeriv P volume).inv.pow_const (γ : ℝ)).aemeasurable
      have hdecomp : Q.HaveLebesgueDecomposition P :=
        Measure.haveLebesgueDecomposition_of_sigmaFinite Q P
      rw [transferFn_def, ← @MeasureTheory.lintegral_rnDeriv_mul _ _ Q P hdecomp hQP _ hmp]
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq
        (Measure.measurable_rnDeriv Q P).aemeasurable hmp
      have hpow : (∫⁻ x, ((P.rnDeriv volume x)⁻¹ ^ (γ : ℝ)) ^ β ∂P) = transferFn P P (s : ℝ) := by
        refine lintegral_congr fun x ↦ ?_; rw [← ENNReal.rpow_mul]; congr 1
        change ((s : ℝ) * c) * β = (s : ℝ); dsimp [c, β]; field_simp [hα₀.ne', hα_sub.ne']
      rw [hpow] at hholder
      exact hholder.trans_lt (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hhell_lt.ne)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hs_fin.ne))
    have hcoe : (s : ℝ≥0∞) * ENNReal.ofReal c = (γ : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul s.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal]; rfl
    rw [hcoe, integrabilityIndex_def]
    exact le_iSup₂ (f := fun (g : ℝ≥0) (_ : transferFn P Q (g : ℝ) < ⊤) ↦ (g : ℝ≥0∞)) γ hγ_fin
  rw [integrabilityIndex_def, ENNReal.iSup_mul]; refine iSup_le fun s ↦ ?_
  rw [ENNReal.iSup_mul]; exact iSup_le fun hs_fin ↦ hstep s hs_fin

/-- Lower bound `integrabilityIndex P P * ENNReal.ofReal ((α - 1) / α) ≤ integrabilityIndex P Q`
from `D_α(Q ‖ P) < ⊤` with `1 < α`. -/
theorem integrabilityIndex_mul_le_of_renyiDiv_lt_top {d : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} (hP : HasLebesgueDensity d P)
    (hQ : HasLebesgueDensity d Q) {α : ℝ} (hα : 1 < α)
    (hdiv : InformationTheory.renyiDiv (ENNReal.ofReal α) Q P < ⊤) :
    integrabilityIndex P P * ENNReal.ofReal ((α - 1) / α) ≤ integrabilityIndex P Q :=
  @integrabilityIndex_mul_le_of_renyiDiv_lt_top_aux d P Q hP.isProbabilityMeasure
    hQ.isProbabilityMeasure α hα hdiv

end IntegrabilityLowerBounds

/-! ### 3. One-dimensional coordinate integration, tail-divergence, and local mass helpers -/

section OneDimHelpers

/-- Measurable equivalence identifying `EuclideanSpace ℝ (Fin 1)` with `ℝ` via coordinate `0`. -/
@[expose] noncomputable def coord0Equiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

/-- Definitional unfolding of `coord0Equiv` as evaluation at index `0`. -/
lemma coord0Equiv_apply (x : EuclideanSpace ℝ (Fin 1)) : coord0Equiv x = x 0 := rfl

/-- `coord0Equiv` preserves Lebesgue volume on `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
lemma volume_preserving_coord0Equiv : MeasurePreserving coord0Equiv volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

/-- Change-of-variables formula for Lebesgue integrals of `x ↦ f (x 0)` on
`EuclideanSpace ℝ (Fin 1)`. -/
lemma lintegral_coord0 (f : ℝ → ℝ≥0∞) :
    (∫⁻ x : EuclideanSpace ℝ (Fin 1), f (x 0) ∂volume) = ∫⁻ t : ℝ, f t ∂volume := by
  simpa [coord0Equiv_apply, Function.comp_def] using
    volume_preserving_coord0Equiv.lintegral_comp_emb coord0Equiv.measurableEmbedding f

/-- Probability-measure criterion for a 1D density supported on `[c, ∞)`. -/
lemma isProbabilityMeasure_coord0_Ioi {c : ℝ} {P : Measure (EuclideanSpace ℝ (Fin 1))}
    (f : ℝ → ℝ) (hP : P = volume.withDensity
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (if c ≤ x 0 then f (x 0) else 0)))
    (hf_nn : ∀ t, c < t → 0 ≤ f t) (hf_int : IntegrableOn f (Set.Ioi c))
    (hf_one : ∫ t in Set.Ioi c, f t = 1) : IsProbabilityMeasure P := by
  rw [hP]; refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_coord0 (fun t ↦ ENNReal.ofReal (if c ≤ t then f t else 0))]
  have hsplit : (∫⁻ t : ℝ, ENNReal.ofReal (if c ≤ t then f t else 0) ∂volume) =
      ∫⁻ t in Set.Ici c, ENNReal.ofReal (f t) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ici]
    exact lintegral_congr fun t ↦ by by_cases ht : c ≤ t <;> simp [ht]
  rw [hsplit, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn), hf_one, ENNReal.ofReal_one]

/-- Transfer-function formula on `[c, ∞)` in terms of 1D density ratios. -/
lemma transferFn_coord0_Ioi {c : ℝ} {p q : ℝ → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ t, c ≤ t → 0 < p t) (hq_nn : ∀ t, c ≤ t → 0 ≤ q t) (γ : ℝ) :
    transferFn
      (volume.withDensity (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (if c ≤ x 0 then p (x 0) else 0)))
      (volume.withDensity (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (if c ≤ x 0 then q (x 0) else 0))) γ =
      ∫⁻ t in Set.Ioi c, ENNReal.ofReal (q t * (p t)⁻¹ ^ γ) ∂volume := by
  have hpm : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ if c ≤ x 0 then p (x 0) else 0) :=
    Measurable.ite (measurableSet_le measurable_const coord0Equiv.measurable)
      (hp_meas.comp coord0Equiv.measurable) measurable_const
  have hqm : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ if c ≤ x 0 then q (x 0) else 0) :=
    Measurable.ite (measurableSet_le measurable_const coord0Equiv.measurable)
      (hq_meas.comp coord0Equiv.measurable) measurable_const
  rw [transferFn_eq_lintegral_withDensity_ofReal hpm rfl hqm rfl γ,
    lintegral_coord0 (fun t ↦ ENNReal.ofReal (if c ≤ t then q t else 0) *
      (ENNReal.ofReal (if c ≤ t then p t else 0))⁻¹ ^ γ)]
  have hind : (∫⁻ t : ℝ, ENNReal.ofReal (if c ≤ t then q t else 0) *
      (ENNReal.ofReal (if c ≤ t then p t else 0))⁻¹ ^ γ ∂volume) =
      ∫⁻ t in Set.Ici c, ENNReal.ofReal (q t * (p t)⁻¹ ^ γ) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ici]; refine lintegral_congr fun t ↦ ?_
    by_cases ht : c ≤ t
    · rw [Set.indicator_of_mem (by simpa using ht),
        ite_eq_left_iff.mpr (fun h ↦ absurd ht h), ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
        ← ENNReal.ofReal_inv_of_pos (hp_pos t ht),
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (hp_pos t ht)), ← ENNReal.ofReal_mul (hq_nn t ht)]
    · simp [ht]
  rw [hind, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]

/-- Preimage description of a 1D closed ball under `coord0Equiv`. -/
lemma closedBall_coord0_preimage (x : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    Metric.closedBall x r = coord0Equiv ⁻¹' Set.Icc (x 0 - r) (x 0 + r) := by
  ext y
  simp only [Metric.mem_closedBall, dist_eq_norm, Set.mem_preimage, Set.mem_Icc, coord0Equiv_apply]
  have hnorm : ‖y - x‖ = |y 0 - x 0| := by
    rw [PiLp.norm_eq_of_L2]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  rw [hnorm, abs_sub_le_iff]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Real closed-ball mass of a 1D density supported on `[0, ∞)`. -/
lemma measureReal_closedBall_coord0_Ici {g : ℝ → ℝ}
    (hg_nn : ∀ t, 0 ≤ t → 0 ≤ g t) (x : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (_hx : 0 ≤ x 0)
    (_hr : 0 < r) (hg_cont : ContinuousOn g (Set.Icc (max 0 (x 0 - r)) (x 0 + r))) :
    (volume.withDensity (fun y : EuclideanSpace ℝ (Fin 1) ↦
      ENNReal.ofReal (if 0 ≤ y 0 then g (y 0) else 0))).real (Metric.closedBall x r) =
      ∫ t in Set.Icc (max 0 (x 0 - r)) (x 0 + r), g t := by
  let f : ℝ → ℝ := fun t ↦ if 0 ≤ t then g t else 0
  have hf_nn : ∀ t, 0 ≤ f t := fun t ↦ by
    dsimp [f]; split_ifs with ht <;> [exact hg_nn t ht; exact le_rfl]
  have hsub_eq : Set.Icc (x 0 - r) (x 0 + r) ∩ Set.Ici 0 = Set.Icc (max 0 (x 0 - r)) (x 0 + r) := by
    ext t; simp [Set.mem_Icc, Set.mem_Ici, max_le_iff]; tauto
  have hf_eq_ind : f = (Set.Ici (0 : ℝ)).indicator g := by
    ext t; by_cases ht : 0 ≤ t <;> simp [f, ht]
  have hf_int : IntegrableOn f (Set.Icc (x 0 - r) (x 0 + r)) := by
    rw [hf_eq_ind, integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet, Set.inter_comm,
      hsub_eq]
    exact hg_cont.integrableOn_Icc
  rw [MeasureTheory.measureReal_def, withDensity_apply _ measurableSet_closedBall,
    closedBall_coord0_preimage x r]
  have hcomp := volume_preserving_coord0Equiv.setLIntegral_comp_preimage_emb
    coord0Equiv.measurableEmbedding (fun t ↦ ENNReal.ofReal (f t)) (Set.Icc (x 0 - r) (x 0 + r))
  change (∫⁻ y in coord0Equiv ⁻¹' Set.Icc (x 0 - r) (x 0 + r),
      ENNReal.ofReal (f (coord0Equiv y)) ∂volume).toReal = _
  rw [hcomp, ← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn),
    ENNReal.toReal_ofReal (integral_nonneg hf_nn), hf_eq_ind,
    setIntegral_indicator measurableSet_Ici, hsub_eq]

/-- Support characterization `{x | c ≤ x 0}` for a 1D density positive on intervals
in `[c, ∞)`. -/
lemma support_coord0_Ici {c : ℝ} (g : ℝ → ℝ) (hg_zero : ∀ t < c, g t = 0)
    (hg_pos_on : ∀ a b, c ≤ a → a < b → ∃ m > 0, ∀ t ∈ Set.Icc a b, m ≤ g t) :
    (volume.withDensity (fun y : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (g (y 0)))).support =
      {x : EuclideanSpace ℝ (Fin 1) | c ≤ x 0} := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | c ≤ x 0}
  have hS_closed : IsClosed S := isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)
  refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
  · refine Measure.support_subset_of_isClosed hS_closed ?_
    rw [mem_ae_iff, withDensity_apply _ hS_closed.measurableSet.compl]
    exact setLIntegral_eq_zero hS_closed.measurableSet.compl fun y hy ↦ by
      simp [hg_zero (y 0) (by simpa [S] using hy)]
  · rw [Measure.mem_support_iff_forall]; intro U hU
    rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hsub⟩
    set r : ℝ := min (δ / 2) 1; have hr_pos : 0 < r := lt_min (half_pos hδ) zero_lt_one
    obtain ⟨m, hm_pos, hm_le⟩ := hg_pos_on (x 0) (x 0 + r) hx (by linarith)
    refine lt_of_lt_of_le ?_ (measure_mono ((Metric.closedBall_subset_ball
      ((min_le_left (δ / 2) 1).trans_lt (half_lt_self hδ))).trans hsub))
    rw [withDensity_apply _ measurableSet_closedBall, closedBall_coord0_preimage x r]
    have hcomp := volume_preserving_coord0Equiv.setLIntegral_comp_preimage_emb
      coord0Equiv.measurableEmbedding (fun t ↦ ENNReal.ofReal (g t)) (Set.Icc (x 0 - r) (x 0 + r))
    change _ < ∫⁻ y in coord0Equiv ⁻¹' Set.Icc (x 0 - r) (x 0 + r),
      ENNReal.ofReal (g (coord0Equiv y)) ∂volume
    rw [hcomp]
    have hlow : ENNReal.ofReal m * ENNReal.ofReal r ≤
        ∫⁻ t in Set.Icc (x 0 - r) (x 0 + r), ENNReal.ofReal (g t) ∂volume :=
      calc ENNReal.ofReal m * ENNReal.ofReal r
          = ∫⁻ _ in Set.Icc (x 0) (x 0 + r), ENNReal.ofReal m ∂volume := by
            rw [setLIntegral_const, Real.volume_Icc]; congr 2; ring
        _ ≤ ∫⁻ t in Set.Icc (x 0) (x 0 + r), ENNReal.ofReal (g t) ∂volume :=
            setLIntegral_mono' measurableSet_Icc fun t ht ↦ ENNReal.ofReal_le_ofReal (hm_le t ht)
        _ ≤ ∫⁻ t in Set.Icc (x 0 - r) (x 0 + r), ENNReal.ofReal (g t) ∂volume :=
            lintegral_mono_set (Set.Icc_subset_Icc (by linarith) le_rfl)
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm_pos).ne'
      (ENNReal.ofReal_pos.mpr hr_pos).ne') hlow

/-- Tail-divergence criterion: any measurable `g` dominating `K * t⁻¹` on `(a, ∞)` (`a ≥ 0`,
`K > 0`) has infinite Lebesgue integral on `(a, ∞)`. -/
lemma lintegral_Ioi_eq_top_of_rpow_neg_one_le {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_low : ∀ t ∈ Set.Ioi a, K * t ^ (-1 : ℝ) ≤ g t) :
    ∫⁻ t in Set.Ioi a, ENNReal.ofReal (g t) ∂volume = ⊤ := by
  by_contra! hfin
  have hfin_lt : ∫⁻ t in Set.Ioi a, ENNReal.ofReal (g t) ∂volume < ⊤ := lt_top_iff_ne_top.mpr hfin
  have hinv_int : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Set.Ioi a) := by
    refine ⟨(measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hrhs : (ENNReal.ofReal K)⁻¹ * ∫⁻ t in Set.Ioi a, ENNReal.ofReal (g t) ∂volume =
        ∫⁻ t in Set.Ioi a, (ENNReal.ofReal K)⁻¹ * ENNReal.ofReal (g t) ∂volume :=
      (lintegral_const_mul (ENNReal.ofReal K)⁻¹ (ENNReal.measurable_ofReal.comp hg_meas)).symm
    have hle : ∫⁻ t in Set.Ioi a, ‖t ^ (-1 : ℝ)‖ₑ ∂volume ≤
        (ENNReal.ofReal K)⁻¹ * ∫⁻ t in Set.Ioi a, ENNReal.ofReal (g t) ∂volume := by
      rw [hrhs]; refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_le_of_lt ha ht
      rw [Real.eNorm_of_nonneg (by positivity), ← ENNReal.ofReal_inv_of_pos hK,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hK.le)]
      exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hK).mpr (by linarith [hg_low t ht]))
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top
      (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hK).ne')) hfin_lt)
  exact not_integrableOn_Ioi_rpow_of_neg_one_le le_rfl hinv_int

/-- Exact threshold characterization of `integrabilityIndex P Q = ENNReal.ofReal c` when
`transferFn P Q c = ⊤` and `transferFn P Q γ < ⊤` for all `γ < c`. -/
lemma integrabilityIndex_eq_ofReal_of_crit {d : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q] {c : ℝ} (hc : 0 ≤ c)
    (htop : transferFn P Q c = ⊤) (hlt : ∀ γ : ℝ≥0, (γ : ℝ) < c → transferFn P Q (γ : ℝ) < ⊤) :
    integrabilityIndex P Q = ENNReal.ofReal c := by
  refine le_antisymm (integrabilityIndex_le_of_transferFn_eq_top hc htop)
    (le_of_forall_lt fun x hx ↦ ?_)
  rcases ENNReal.lt_iff_exists_coe.mp hx with ⟨γ, rfl, hγ_lt⟩
  rcases hc.eq_or_lt with rfl | hc_pos; · simp at hγ_lt
  have hγ_real : (γ : ℝ) < c := by
    rw [← ENNReal.ofReal_coe_nnreal] at hγ_lt; exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp hγ_lt
  let γ' : ℝ≥0 := ⟨((γ : ℝ) + c) / 2, by positivity⟩
  have hγ_lt' : (γ : ℝ≥0) < γ' := by change (γ : ℝ) < ((γ : ℝ) + c) / 2; linarith
  have hγ'_lt_c : (γ' : ℝ) < c := by change ((γ : ℝ) + c) / 2 < c; linarith
  refine lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hγ_lt') ?_; rw [integrabilityIndex_def]
  exact le_iSup₂ (f := fun (g : ℝ≥0) (_ : transferFn P Q (g : ℝ) < ⊤) ↦ (g : ℝ≥0∞)) γ'
    (hlt γ' hγ'_lt_c)

end OneDimHelpers

/-! ### 4. Power-tail and log-Pareto example (`c ≤ 1` vs `c > 1` at `γ*`) -/

section LogParetoExample

/-- Normalized power-tail density `p(x) = a * 2^a * x^{-(a+1)} 1_{x ≥ 2}` on `ℝ`. -/
@[expose] noncomputable def powerTailDensity (a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if 2 ≤ x 0 then a * (2 : ℝ) ^ a * (x 0) ^ (-(a + 1)) else 0

/-- Definitional unfolding of `powerTailDensity`. -/
lemma powerTailDensity_def (a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    powerTailDensity a x = if 2 ≤ x 0 then a * (2 : ℝ) ^ a * (x 0) ^ (-(a + 1)) else 0 := rfl

/-- Power-tail probability measure on `EuclideanSpace ℝ (Fin 1)` supported on `[2, ∞)`. -/
@[expose] noncomputable def powerTailMeasure (a : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (powerTailDensity a x))

/-- Definitional unfolding of `powerTailMeasure`. -/
lemma powerTailMeasure_def (a : ℝ) :
    powerTailMeasure a = volume.withDensity (fun x ↦ ENNReal.ofReal (powerTailDensity a x)) := rfl

/-- `powerTailMeasure a` is a probability measure for `a > 0`. -/
theorem isProbabilityMeasure_powerTailMeasure {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (powerTailMeasure a) := by
  refine isProbabilityMeasure_coord0_Ioi (c := 2) (fun t ↦ a * (2 : ℝ) ^ a * t ^ (-(a + 1)))
    (by simp only [powerTailMeasure_def, powerTailDensity_def]) (fun t ht ↦ by positivity)
    ((integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _) ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by norm_num)]
  have hpow : (2 : ℝ) ^ (-(a + 1) + 1) = ((2 : ℝ) ^ a)⁻¹ := by
    rw [show -(a + 1) + 1 = -a by ring, Real.rpow_neg zero_le_two]
  rw [hpow, show -(a + 1) + 1 = -a by ring]; field_simp [ha.ne']

/-- `powerTailMeasure a` has a Lebesgue density for `a > 0`. -/
theorem hasLebesgueDensity_powerTailMeasure {a : ℝ} (ha : 0 < a) :
    HasLebesgueDensity 1 (powerTailMeasure a) :=
  ⟨isProbabilityMeasure_powerTailMeasure ha, withDensity_absolutelyContinuous _ _⟩

/-- Normalization constant `∫_{Ioi 2} t^{-(b+1)} (log t)^{-c} dt` for the log-Pareto density. -/
noncomputable def logParetoConst (b c : ℝ) : ℝ :=
  ∫ t in Set.Ioi (2 : ℝ), t ^ (-(b + 1)) * (Real.log t) ^ (-c)

/-- Integrability of `t ↦ t^s * (log t)^{-c}` on `(2, ∞)` for `s < -1` and `0 ≤ c`. -/
lemma integrableOn_rpow_mul_log_rpow_Ioi {s c : ℝ} (hs : s < -1) (hc : 0 ≤ c) :
    IntegrableOn (fun t : ℝ ↦ t ^ s * (Real.log t) ^ (-c)) (Set.Ioi 2) := by
  refine ((integrableOn_Ioi_rpow_of_lt hs (by norm_num)).const_mul ((Real.log 2) ^ (-c))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hlog_le : (Real.log t) ^ (-c) ≤ (Real.log 2) ^ (-c) :=
    Real.rpow_le_rpow_of_nonpos (Real.log_pos one_lt_two)
      (Real.log_le_log zero_lt_two (ht : 2 < t).le) (neg_nonpos.mpr hc)
  have ht_nn : 0 ≤ t ^ s := Real.rpow_nonneg (by linarith [ht.out]) s
  have hlog_nn : 0 ≤ (Real.log t) ^ (-c) :=
    Real.rpow_nonneg (Real.log_pos (by linarith [ht.out])).le (-c)
  rw [Real.norm_of_nonneg (mul_nonneg ht_nn hlog_nn), mul_comm ((Real.log 2) ^ (-c))]
  exact mul_le_mul_of_nonneg_left hlog_le ht_nn

/-- Strict positivity of `logParetoConst b c` for `b > 0` and `c ≥ 0`. -/
theorem logParetoConst_pos {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) : 0 < logParetoConst b c := by
  let f : ℝ → ℝ := fun t ↦ t ^ (-(b + 1)) * (Real.log t) ^ (-c)
  have hf_int : IntegrableOn f (Set.Ioi 2) := integrableOn_rpow_mul_log_rpow_Ioi (by linarith) hc
  let m : ℝ := (3 : ℝ) ^ (-(b + 1)) * (Real.log 3) ^ (-c)
  have hm_pos : 0 < m := mul_pos (by positivity)
    (Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) (-c))
  have hsub : Set.Ioc (2 : ℝ) 3 ⊆ Set.Ioi 2 := fun _ ht ↦ ht.1
  have hle_ioc : m ≤ ∫ t in Set.Ioc (2 : ℝ) 3, f t := by
    rw [← show ∫ _ in Set.Ioc (2 : ℝ) 3, m = m by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num)]; norm_num]
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hf_int.mono_set hsub)
      measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 ≤ t := by linarith [ht.1]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by linarith))
      (Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith [ht.1]))
        (Real.log_le_log (by linarith [ht.1]) ht.2) (neg_nonpos.mpr hc))
      (Real.rpow_nonneg (Real.log_pos (by linarith [ht.1])).le _) (by positivity)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 2)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [ht.out]) _)
        (Real.rpow_nonneg (Real.log_pos (by linarith [ht.out])).le _)
  exact hm_pos.trans_le (hle_ioc.trans (setIntegral_mono_set hf_int hnn hsub.eventuallySubset))

/-- Normalized log-Pareto density `q(x) ∝ x^{-(b+1)} (log x)^{-c} 1_{x ≥ 2}` on `ℝ`. -/
@[expose] noncomputable def logParetoDensity (b c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if 2 ≤ x 0 then (logParetoConst b c)⁻¹ * (x 0) ^ (-(b + 1)) * (Real.log (x 0)) ^ (-c) else 0

/-- Definitional unfolding of `logParetoDensity`. -/
lemma logParetoDensity_def (b c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    logParetoDensity b c x =
      if 2 ≤ x 0 then (logParetoConst b c)⁻¹ * (x 0) ^ (-(b + 1)) * (Real.log (x 0)) ^ (-c)
      else 0 := rfl

/-- Log-Pareto probability measure on `EuclideanSpace ℝ (Fin 1)` supported on `[2, ∞)`. -/
@[expose] noncomputable def logParetoMeasure (b c : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (logParetoDensity b c x))

/-- Definitional unfolding of `logParetoMeasure`. -/
lemma logParetoMeasure_def (b c : ℝ) :
    logParetoMeasure b c = volume.withDensity (fun x ↦ ENNReal.ofReal (logParetoDensity b c x)) :=
  rfl

/-- `logParetoMeasure b c` is a probability measure for `b > 0` and `c ≥ 0`. -/
theorem isProbabilityMeasure_logParetoMeasure {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    IsProbabilityMeasure (logParetoMeasure b c) := by
  have hZ : 0 < logParetoConst b c := logParetoConst_pos hb hc
  have hmul : (fun t : ℝ ↦ (logParetoConst b c)⁻¹ * t ^ (-(b + 1)) * (Real.log t) ^ (-c)) =
      fun t ↦ (logParetoConst b c)⁻¹ * (t ^ (-(b + 1)) * (Real.log t) ^ (-c)) := by ext; ring
  refine isProbabilityMeasure_coord0_Ioi (c := 2)
    (fun t ↦ (logParetoConst b c)⁻¹ * t ^ (-(b + 1)) * (Real.log t) ^ (-c))
    (by simp only [logParetoMeasure_def, logParetoDensity_def])
    (fun t ht ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr hZ.le) (by positivity))
      (Real.rpow_nonneg (Real.log_pos (by linarith)).le _))
    (by rw [hmul]; exact (integrableOn_rpow_mul_log_rpow_Ioi (by linarith) hc).const_mul _) ?_
  rw [hmul, integral_const_mul]; exact inv_mul_cancel₀ hZ.ne'

/-- `logParetoMeasure b c` has a Lebesgue density for `b > 0` and `c ≥ 0`. -/
theorem hasLebesgueDensity_logParetoMeasure {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    HasLebesgueDensity 1 (logParetoMeasure b c) :=
  ⟨isProbabilityMeasure_logParetoMeasure hb hc, withDensity_absolutelyContinuous _ _⟩

private lemma transferFn_powerTail_logPareto_eq {a b c γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) :
    transferFn (powerTailMeasure a) (logParetoMeasure b c) γ =
      ENNReal.ofReal ((logParetoConst b c)⁻¹ * (a * (2 : ℝ) ^ a) ^ (-γ)) *
        ∫⁻ t in Set.Ioi (2 : ℝ),
          ENNReal.ofReal (t ^ (γ * (a + 1) - (b + 1)) * (Real.log t) ^ (-c)) ∂volume := by
  have hZ_pos : 0 < logParetoConst b c := logParetoConst_pos hb hc
  let K : ℝ := (logParetoConst b c)⁻¹ * (a * (2 : ℝ) ^ a) ^ (-γ)
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  let p : ℝ → ℝ := fun t ↦ a * (2 : ℝ) ^ a * t ^ (-(a + 1))
  let q : ℝ → ℝ := fun t ↦ (logParetoConst b c)⁻¹ * t ^ (-(b + 1)) * (Real.log t) ^ (-c)
  rw [powerTailMeasure_def, logParetoMeasure_def]
  simp only [powerTailDensity_def, logParetoDensity_def]
  rw [transferFn_coord0_Ioi (c := 2) (p := p) (q := q) (by fun_prop) (by fun_prop)
    (fun t ht ↦ by dsimp [p]; positivity)
    (fun t ht ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr hZ_pos.le) (by positivity))
      (Real.rpow_nonneg (Real.log_pos (by linarith)).le _)) γ]
  have hm : Measurable fun t : ℝ ↦ t ^ (γ * (a + 1) - (b + 1)) * (Real.log t) ^ (-c) := by fun_prop
  rw [show ENNReal.ofReal K * ∫⁻ t in Set.Ioi (2 : ℝ),
        ENNReal.ofReal (t ^ (γ * (a + 1) - (b + 1)) * (Real.log t) ^ (-c)) ∂volume =
      ∫⁻ t in Set.Ioi (2 : ℝ), ENNReal.ofReal K *
        ENNReal.ofReal (t ^ (γ * (a + 1) - (b + 1)) * (Real.log t) ^ (-c)) ∂volume
      from (lintegral_const_mul (ENNReal.ofReal K) (ENNReal.measurable_ofReal.comp hm)).symm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := by linarith [ht.out]
  have hp_val : (p t)⁻¹ ^ γ = (a * (2 : ℝ) ^ a) ^ (-γ) * t ^ (γ * (a + 1)) := by
    dsimp [p]; rw [mul_inv, Real.mul_rpow (by positivity) (by positivity),
      rpow_inv_rpow (by positivity), rpow_inv_rpow (by positivity), ← Real.rpow_mul ht_pos.le]
    congr 2; ring
  rw [← ENNReal.ofReal_mul hK_nn, hp_val]; congr 1
  rw [show q t * ((a * (2 : ℝ) ^ a) ^ (-γ) * t ^ (γ * (a + 1))) =
      K * ((t ^ (-(b + 1)) * t ^ (γ * (a + 1))) * (Real.log t) ^ (-c)) by dsimp [q, K]; ring,
    ← Real.rpow_add ht_pos]; congr 3; ring

/-- For `0 ≤ γ < b / (a + 1)`, `transferFn (powerTailMeasure a) (logParetoMeasure b c) γ < ⊤`. -/
theorem transferFn_powerTail_logPareto_lt_top_of_lt {a b c γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hγ : γ < b / (a + 1)) :
    transferFn (powerTailMeasure a) (logParetoMeasure b c) γ < ⊤ := by
  rw [transferFn_powerTail_logPareto_eq ha hb hc]
  have hs : γ * (a + 1) - (b + 1) < -1 := by linarith [(lt_div_iff₀ (by positivity)).mp hγ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_mul_log_rpow_Ioi hs hc)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [ht.out]) _)
        (Real.rpow_nonneg (Real.log_pos (by linarith [ht.out])).le _))]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- At `γ* = b / (a + 1)` with `c > 1`, `transferFn < ⊤`. -/
theorem transferFn_powerTail_logPareto_crit_lt_top {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 1 < c) :
    transferFn (powerTailMeasure a) (logParetoMeasure b c) (b / (a + 1)) < ⊤ := by
  rw [transferFn_powerTail_logPareto_eq ha hb (zero_le_one.trans hc.le),
    show (b / (a + 1)) * (a + 1) - (b + 1) = -1 by field_simp [show a + 1 ≠ 0 by positivity]; ring]
  simp_rw [Real.rpow_neg_one]; have h1c : 1 - c ≠ 0 := (sub_lt_zero.mpr hc).ne
  have hderiv : ∀ t ∈ Set.Ici (2 : ℝ),
      HasDerivAt (fun u ↦ (Real.log u) ^ (1 - c) / (1 - c)) (t⁻¹ * (Real.log t) ^ (-c)) t :=
    fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [Set.mem_Ici.mp ht]
      have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [Set.mem_Ici.mp ht])
      refine (((Real.hasDerivAt_log ht_pos.ne').rpow_const (p := 1 - c)
        (Or.inl hlog_pos.ne')).div_const (1 - c)).congr_deriv ?_
      rw [show (1 - c) - 1 = -c by ring]; field_simp [h1c]
  have hnn : ∀ t ∈ Set.Ioi (2 : ℝ), 0 ≤ t⁻¹ * (Real.log t) ^ (-c) := fun t ht ↦
    mul_nonneg (inv_nonneg.mpr (by linarith [Set.mem_Ioi.mp ht]))
      (Real.rpow_nonneg (Real.log_pos (by linarith [Set.mem_Ioi.mp ht])).le _)
  have htend : Tendsto (fun u ↦ (Real.log u) ^ (1 - c) / (1 - c)) atTop (𝓝 (0 / (1 - c))) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < c - 1)).congr
      (fun u ↦ by rw [show -(c - 1) = 1 - c by ring])).comp Real.tendsto_log_atTop |>.div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend)
    (ae_restrict_of_forall_mem measurableSet_Ioi hnn)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- At `γ* = b / (a + 1)` with `0 ≤ c ≤ 1`, `transferFn = ⊤`. -/
theorem transferFn_powerTail_logPareto_crit_eq_top {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    transferFn (powerTailMeasure a) (logParetoMeasure b c) (b / (a + 1)) = ⊤ := by
  rw [transferFn_powerTail_logPareto_eq ha hb hc₀,
    show (b / (a + 1)) * (a + 1) - (b + 1) = -1 by field_simp [show a + 1 ≠ 0 by positivity]; ring]
  simp_rw [Real.rpow_neg_one]; have hZ := logParetoConst_pos hb hc₀
  have hK_ne : ENNReal.ofReal ((logParetoConst b c)⁻¹ * (a * (2 : ℝ) ^ a) ^ (-(b / (a + 1)))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  suffices htop : ∫⁻ t in Set.Ioi (2 : ℝ), ENNReal.ofReal (t⁻¹ * (Real.log t) ^ (-c)) ∂volume = ⊤ by
    rw [htop, ENNReal.mul_top hK_ne]
  refine eq_top_iff.mpr (le_of_forall_lt fun B hB ↦ ?_)
  rcases ENNReal.lt_iff_exists_coe.mp hB with ⟨B₀, rfl, _⟩
  have hlog3 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
  obtain ⟨M, hMB, hM3⟩ := (((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop
    ((B₀ : ℝ) + Real.log (Real.log 3))).and (eventually_ge_atTop (3 : ℝ))).exists
  dsimp only [Function.comp_def] at hMB
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹ * (Real.log t)⁻¹) (Set.Icc 3 M) :=
    (continuousOn_inv₀.mono fun t ht ↦ Set.mem_compl_singleton_iff.mpr (by
        linarith [Set.mem_Icc.mp ht])).mul
      ((Real.continuousOn_log.mono fun t ht ↦ Set.mem_compl_singleton_iff.mpr (by
        linarith [Set.mem_Icc.mp ht])).inv₀ fun t ht ↦
          (Real.log_pos (by linarith [Set.mem_Icc.mp ht])).ne')
  have hint_ioc := hcont.intervalIntegrable_of_Icc (μ := volume) hM3
  have heval : ∫ t in Set.Ioc (3 : ℝ) M, t⁻¹ * (Real.log t)⁻¹ =
      Real.log (Real.log M) - Real.log (Real.log 3) := by
    rw [← intervalIntegral.integral_of_le hM3]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ Real.log (Real.log u))
      (fun t ht ↦ ?_) hint_ioc
    rw [Set.uIcc_of_le hM3] at ht; have ht3 : (3 : ℝ) ≤ t := (Set.mem_Icc.mp ht).1
    simpa [div_eq_mul_inv] using
      Real.hasDerivAt_log_log (x := t) (by linarith) (by linarith) (by linarith)
  calc ((B₀ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (B₀ : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ < ENNReal.ofReal (Real.log (Real.log M) - Real.log (Real.log 3)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith [B₀.coe_nonneg])).mpr (by linarith)
    _ = ∫⁻ t in Set.Ioc (3 : ℝ) M, ENNReal.ofReal (t⁻¹ * (Real.log t)⁻¹) ∂volume := by
        rw [← heval, ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM3).mp hint_ioc)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ mul_nonneg
            (inv_nonneg.mpr (by linarith [ht.1]))
            (inv_nonneg.mpr (Real.log_pos (by linarith [ht.1])).le))]
    _ ≤ ∫⁻ t in Set.Ioc (3 : ℝ) M, ENNReal.ofReal (t⁻¹ * (Real.log t) ^ (-c)) ∂volume := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
        have hpow_le := Real.rpow_le_rpow_of_exponent_le
          (hlog3.le.trans (Real.log_le_log (by norm_num) ht.1.le)) (by linarith : (-1 : ℝ) ≤ -c)
        rw [Real.rpow_neg_one] at hpow_le
        exact mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr (by linarith [ht.1]))
    _ ≤ ∫⁻ t in Set.Ioi (2 : ℝ), ENNReal.ofReal (t⁻¹ * (Real.log t) ^ (-c)) ∂volume :=
        lintegral_mono_set fun _ ht ↦ lt_trans (by norm_num) (Set.mem_Ioc.mp ht).1

/-- For `γ > b / (a + 1)`, `transferFn (powerTailMeasure a) (logParetoMeasure b c) γ = ⊤`. -/
theorem transferFn_powerTail_logPareto_eq_top_of_gt {a b c γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hγ : b / (a + 1) < γ) :
    transferFn (powerTailMeasure a) (logParetoMeasure b c) γ = ⊤ := by
  rw [transferFn_powerTail_logPareto_eq ha hb hc]; have hZ := logParetoConst_pos hb hc
  have hK_ne : ENNReal.ofReal ((logParetoConst b c)⁻¹ * (a * (2 : ℝ) ^ a) ^ (-γ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let s : ℝ := γ * (a + 1) - (b + 1); let δ : ℝ := s + 1
  have hδ : 0 < δ := by dsimp [δ, s]; linarith [(div_lt_iff₀ (by positivity)).mp hγ]
  let ε : ℝ := δ / (2 * (c + 1)); have hε : 0 < ε := by positivity
  suffices htop : ∫⁻ t in Set.Ioi (2 : ℝ),
      ENNReal.ofReal (t ^ s * (Real.log t) ^ (-c)) ∂volume = ⊤ by rw [htop, ENNReal.mul_top hK_ne]
  by_contra! hfin
  have hfin_3 : ∫⁻ t in Set.Ioi (3 : ℝ),
      ENNReal.ofReal (t ^ s * (Real.log t) ^ (-c)) ∂volume < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_set (Set.Ioi_subset_Ioi (by norm_num)))
      (lt_top_iff_ne_top.mpr hfin)
  have htop_3 : ∫⁻ t in Set.Ioi (3 : ℝ),
      ENNReal.ofReal (t ^ s * (Real.log t) ^ (-c)) ∂volume = ⊤ := by
    refine lintegral_Ioi_eq_top_of_rpow_neg_one_le (by norm_num) (by positivity : 0 < ε ^ c)
      (by fun_prop) fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.out]
    have ht1 : 1 ≤ t := by linarith [ht.out]
    have hlog_pow : ε ^ c * t ^ (-(c * ε)) ≤ (Real.log t) ^ (-c) := by
      have heq : ε ^ c * t ^ (-(c * ε)) = (t ^ ε / ε) ^ (-c) := by
        rw [Real.div_rpow (by positivity) hε.le, Real.rpow_neg (by positivity),
          Real.rpow_neg hε.le, div_eq_mul_inv, inv_inv, ← Real.rpow_neg ht_pos.le,
          ← Real.rpow_mul ht_pos.le, show ε * -c = -(c * ε) by ring, mul_comm]
      rw [heq]; exact Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith [ht.out]))
        (Real.log_le_rpow_div ht_pos.le hε) (neg_nonpos.mpr hc)
    have hexp_ge : -1 ≤ s - c * ε := by
      have hc1 : 0 < c + 1 := add_pos_of_nonneg_of_pos hc zero_lt_one
      have hdiv : c / (c + 1) ≤ 1 := (div_le_one hc1).mpr (by linarith)
      have hc_le : c * ε ≤ δ / 2 :=
        calc c * ε = (c / (c + 1)) * (δ / 2) := by dsimp [ε]; field_simp [hc1.ne']
          _ ≤ 1 * (δ / 2) := mul_le_mul_of_nonneg_right hdiv (by positivity)
          _ = δ / 2 := one_mul _
      dsimp [δ] at hc_le; linarith
    calc ε ^ c * t ^ (-1 : ℝ) ≤ ε ^ c * t ^ (s - c * ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hexp_ge)
            (Real.rpow_nonneg hε.le c)
      _ = t ^ s * (ε ^ c * t ^ (-(c * ε))) := by rw [sub_eq_add_neg, Real.rpow_add ht_pos]; ring
      _ ≤ t ^ s * (Real.log t) ^ (-c) := mul_le_mul_of_nonneg_left hlog_pow (by positivity)
  exact hfin_3.ne htop_3

/-- Exact integrability index of `(powerTailMeasure a, logParetoMeasure b c)`. -/
theorem integrabilityIndex_powerTail_logPareto {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) :
    integrabilityIndex (powerTailMeasure a) (logParetoMeasure b c) =
      ENNReal.ofReal (b / (a + 1)) := by
  have _hQ := isProbabilityMeasure_logParetoMeasure hb hc
  by_cases hc1 : c ≤ 1
  · exact integrabilityIndex_eq_ofReal_of_crit (by positivity)
      (transferFn_powerTail_logPareto_crit_eq_top ha hb hc hc1)
      fun γ hγ ↦ transferFn_powerTail_logPareto_lt_top_of_lt ha hb hc hγ
  · refine le_antisymm ?_ (le_of_forall_lt fun x hx ↦ ?_)
    · rw [← not_lt]; intro hgt
      obtain ⟨γ, hfin, hlt⟩ := (ofReal_lt_integrabilityIndex_iff (by positivity)).mp hgt
      exact (transferFn_powerTail_logPareto_eq_top_of_gt ha hb hc hlt).not_lt hfin
    · rcases ENNReal.lt_iff_exists_coe.mp hx with ⟨γ, rfl, hγ_lt⟩
      have hγ_real : (γ : ℝ) < b / (a + 1) := by
        rw [← ENNReal.ofReal_coe_nnreal] at hγ_lt
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hγ_lt
      let γ' : ℝ≥0 := ⟨((γ : ℝ) + b / (a + 1)) / 2, by positivity⟩
      have hγ'_val : (γ' : ℝ) = ((γ : ℝ) + b / (a + 1)) / 2 := rfl
      have hγ'_fin : transferFn (powerTailMeasure a) (logParetoMeasure b c) (γ' : ℝ) < ⊤ :=
        transferFn_powerTail_logPareto_lt_top_of_lt ha hb hc (by linarith)
      refine lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (show (γ : ℝ) < (γ' : ℝ) by linarith)) ?_
      rw [integrabilityIndex_def]
      exact le_iSup₂ (f := fun (g : ℝ≥0) (_ :
        transferFn (powerTailMeasure a) (logParetoMeasure b c) (g : ℝ) < ⊤) ↦ (g : ℝ≥0∞))
        γ' hγ'_fin

end LogParetoExample

end Papers.arxiv_2603_05897
