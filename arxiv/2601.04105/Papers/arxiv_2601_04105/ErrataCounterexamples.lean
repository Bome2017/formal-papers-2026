module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Khoulane, Aziz El Ghazouani,
   M'hamed El Omari, "Time Reparametrization and Chaotic Dynamics in Conformable
   $C_0$-Semigroups", arXiv:2601.04105, https://arxiv.org/abs/2601.04105. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04105.ConformableLebesgue
public import Papers.arxiv_2601_04105.ConformableChaos
public import Papers.arxiv_2601_04105.ConformableTranslationGenerator
public import PaperLib.Dynamics.LinearDynamics.Chaos.Devaney

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

/-!
# Explicit Counterexamples for Source Discrepancies in `arXiv:2601.04105`

Formalizes genuine-carrier counterexamples and repairs for the four verified discrepancies in
Khoulane, El Ghazouani, and El Omari (`arXiv:2601.04105`, `Confshyon.tex`), all proved strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Erratum 1 (`Confshyon.tex:442-455`, Proposition 2)**:
   the unscaled pullback $(U f)(s) = f(s^{1/\alpha})$ fails to be an isometry whenever
   $\alpha \in (0, 1)$, as $\|U f\|_{L^p(0, T^\alpha)} = \alpha^{1/p} \|f\|_{p,\alpha}$.
   Witnessed on $L^{1, 1/2}(0, 1)$ by $f \equiv 1$, where $\|U f\|_{L^1(0,1)} = 1 \ne 2 = \|f\|$.
2. **Erratum 2 (`Confshyon.tex:963-977`, Theorem 9)**:
   connectedness of the open set $V \subset \sigma_p(A)$ (or totality on a connected component
   intersecting $i\mathbb{R}$) cannot be omitted from the conformable Desch–Schappacher–Webb
   criterion. On $X = \ell^1 \times \ell^1$ with $A = (B - 2 I) \oplus B$ and
   $V = B(-2, 1/2) \cup B(0, 1/2)$, every hypothesis of Theorem 9 holds except
   connectedness of $V$, yet $S(t) = \exp((t^\alpha/\alpha) A)$ is neither $\alpha$-hypercyclic
   nor $\alpha$-chaotic.
3. **Erratum 3 (`Confshyon.tex:1057-1066`, Proposition 10)**:
   the conformable translation family $\mathcal{T}_\alpha(t) f(x) = f((x^\alpha + t)^{1/\alpha})$
   on $L^{p,\alpha}(\mathbb{R}_+)$ is a contraction rather than a strict isometry for $t > 0$,
   and for $\alpha \in (0, 1)$ satisfies the classical semigroup law rather than the
   $\alpha$-semigroup law.
4. **Erratum 4 (`Confshyon.tex:1128-1148`, Proposition 11)**:
   for $\alpha \in (0, 1)$, the generator $\mathcal{G}_\alpha$ of $\mathcal{T}_\alpha$ acts on
   smooth compactly supported functions as $\alpha^{-1} \partial_x^\alpha$ rather than
   $\partial_x^\alpha$, witnessed for $\alpha = 1/2, p = 1$ by a smooth bump on $(0, \infty)$.

## Main declarations

* `erratum1_prop_isometry_counterexample`, `erratum1_no_unscaled_isometry_of_lt_one`
* `erratum2_dsw_alpha_disconnected_counterexample`
* `erratum3_semigroup_isometry_counterexample`,
  `erratum3_not_conformableSemigroup_half`
* `erratum4_generator_conf_translation_counterexample`
* `desch_schappacher_webb_alpha_nonvacuity`

## Source correspondence

* `Confshyon.tex` (`arXiv:2601.04105`):
  * L442–455 (Proposition 2): Erratum 1.
  * L963–977 (Theorem 9): Erratum 2.
  * L1057–1066 (Proposition 10): Erratum 3.
  * L1128–1148 (Proposition 11): Erratum 4.

## Formalization notes

See `Papers/arxiv-2601.04105/README.md` (`## Formalization Notes`) for full collegial
documentation of all four statement discrepancies.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2601_04105

/-! ### 1. Erratum 1: Unscaled Pullback `prop:isometry` (`Confshyon.tex:442-455`) -/

section Erratum1PropIsometry

/-- **Erratum 1 (`Confshyon.tex:442-455`, Proposition 2)**: for $T = 1$,
$\alpha = 1/2 \in (0, 1)$, and $p = 1$, the constant function $f \equiv 1$ in $L^{1, 1/2}(0, 1)$
satisfies $\|U f\|_{L^1(0, 1)} = 1$ while $\|f\|_{1, 1/2} = 2$, so the unscaled pullback
$(Uf)(s) = f(s^{1/\alpha})$ is not an isometry. -/
theorem erratum1_prop_isometry_counterexample :
    ∃ f : ConformableLp ℂ 1 (1 / 2) (Set.Ioo 0 1),
      (f : ℝ → ℂ) =ᵐ[conformableMeasure (1 / 2) (Set.Ioo 0 1)] (fun _ ↦ (1 : ℂ)) ∧
        ‖conformableLpIntervalUnscaled zero_lt_one (half_pos zero_lt_one) 1
          ENNReal.one_ne_top f‖ = 1 ∧
        ‖f‖ = 2 ∧
        ‖conformableLpIntervalUnscaled zero_lt_one (half_pos zero_lt_one) 1
          ENNReal.one_ne_top f‖ ≠ ‖f‖ := by
  let hT : (0 : ℝ) < 1 := zero_lt_one
  let hα : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  let hp : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
  have hpow : (1 : ℝ) ^ (1 / 2 : ℝ) = 1 := by norm_num
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) ((1 : ℝ) ^ (1 / 2 : ℝ)))) := by
    rw [hpow]
    exact MeasureTheory.isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; norm_num)
  let g : MeasureTheory.Lp ℂ 1 (volume.restrict (Set.Ioo (0 : ℝ) ((1 : ℝ) ^ (1 / 2 : ℝ)))) :=
    (memLp_const (1 : ℂ)).toLp _
  let U := conformableLpIntervalUnscaled hT hα 1 hp
  let U₀ := conformableLpIntervalIsometry hT hα 1 hp
  let f : ConformableLp ℂ 1 (1 / 2) (Set.Ioo 0 1) := U.symm g
  have hUf : U f = g := U.apply_symm_apply g
  have hg_norm : ‖g‖ = 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae (memLp_const (1 : ℂ)).coeFn_toLp,
      eLpNorm_const (c := (1 : ℂ)) (p := 1) (by norm_num) (by norm_num),
      Measure.restrict_apply_univ, hpow, Real.volume_Ioo]
    norm_num
  have hf_norm : ‖f‖ = 2 := by
    have hnorm := norm_conformableLpIntervalUnscaled hT hα 1 hp f
    rw [hUf, hg_norm, ENNReal.toReal_one, div_one, Real.rpow_one] at hnorm
    linarith
  refine ⟨f, ?_, by rw [hUf, hg_norm], hf_norm,
    fun heq ↦ by rw [hUf, hg_norm, hf_norm] at heq; norm_num at heq⟩
  · have hf_eq : f = U₀.symm ((2 : ℂ) • g) := by
      change U₀.symm (((algebraMap ℝ ℂ ((1 / 2 : ℝ) ^ (1 / (1 : ℝ≥0∞).toReal)))⁻¹) • g) =
        U₀.symm ((2 : ℂ) • g)
      congr 1
      norm_num
    have hae_symm := conformableLpIntervalIsometry_symm_ae_eq hT hα 1 hp ((2 : ℂ) • g)
    have hg_ae : (g : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) ((1 : ℝ) ^ (1 / 2 : ℝ)))]
        fun _ ↦ (1 : ℂ) :=
      (memLp_const (1 : ℂ)).coeFn_toLp
    have hqmp : QuasiMeasurePreserving (fun t : ℝ ↦ t ^ (1 / 2 : ℝ))
        (conformableMeasure (1 / 2) (Set.Ioo 0 1))
        (volume.restrict (Set.Ioo (0 : ℝ) ((1 : ℝ) ^ (1 / 2 : ℝ)))) := by
      have hmp : MeasurePreserving (fun t : ℝ ↦ t ^ (1 / 2 : ℝ))
          (conformableMeasure (1 / 2) (Set.Ioo 0 1))
          ((ENNReal.ofReal (1 / 2 : ℝ)⁻¹) •
            volume.restrict (Set.Ioo (0 : ℝ) ((1 : ℝ) ^ (1 / 2 : ℝ)))) :=
        ⟨measurable_id.pow_const _, map_rpow_conformableMeasure_Ioo hT hα⟩
      refine ⟨(measurable_id.pow_const _).aemeasurable,
        hmp.quasiMeasurePreserving.absolutelyContinuous.trans
          (Measure.AbsolutelyContinuous.mk fun _ _ hs0 ↦ ?_)⟩
      simp only [smul_apply, smul_eq_mul, mul_eq_zero]
      exact Or.inr hs0
    have hcomp := hqmp.ae_eq_comp hg_ae
    have h2g := Lp.coeFn_smul (2 : ℂ) g
    have h2g_comp := hqmp.ae_eq_comp h2g
    rw [hf_eq]
    filter_upwards [hae_symm, hcomp, h2g_comp] with t ht1 ht2 ht3
    dsimp only [Function.comp_apply] at ht2 ht3
    rw [ht1, ht3, Pi.smul_apply, ht2, Complex.real_smul, smul_eq_mul]
    norm_num

/-- General obstruction for Proposition 2: for every $T > 0$, $\alpha \in (0, 1)$, and
$1 \le p < \infty$, no nonzero $f \in L^{p,\alpha}(0, T)$ satisfies
$\|U f\|_{L^p} = \|f\|_{p,\alpha}$. -/
theorem erratum1_no_unscaled_isometry_of_lt_one {T α : ℝ} (hT : 0 < T) (hα : 0 < α)
    (hα1 : α < 1) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {f : ConformableLp ℂ p α (Set.Ioo 0 T)} (hf : f ≠ 0) :
    ‖conformableLpIntervalUnscaled hT hα p hp f‖ ≠ ‖f‖ := by
  rw [norm_conformableLpIntervalUnscaled]
  intro heq
  have hp_pos : 0 < 1 / p.toReal := by
    have hp1 : (1 : ℝ) ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
    positivity
  have hlt : α ^ (1 / p.toReal) < 1 := Real.rpow_lt_one hα.le hα1 hp_pos
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hmul_lt : α ^ (1 / p.toReal) * ‖f‖ < 1 * ‖f‖ := mul_lt_mul_of_pos_right hlt hf_pos
  rw [one_mul, heq] at hmul_lt
  exact lt_irrefl _ hmul_lt

end Erratum1PropIsometry

/-! ### 2. Erratum 2: Missing Connectedness in `thm:DSW-alpha` (`Confshyon.tex:963-977`) -/

section Erratum2DSWAlpha

private noncomputable def lp1UnitVec (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 1 :=
  lp.single (E := fun _ : ℕ ↦ ℂ) 1 n 1

private lemma lp1UnitVec_norm (n : ℕ) : ‖lp1UnitVec n‖ = 1 := by
  simp [lp1UnitVec, lp.norm_single zero_lt_one]

private noncomputable def shiftGeomVec (μ : ℂ) : lp (fun _ : ℕ ↦ ℂ) 1 := by
  classical
  exact if hμ : ‖μ‖ < 1 then
    ⟨show PreLp (fun _ : ℕ ↦ ℂ) from fun n : ℕ ↦ μ ^ n, by
      change Memℓp (fun n : ℕ ↦ μ ^ n) 1
      rw [memℓp_gen_iff (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one, norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg μ) hμ⟩
  else 0

private lemma shiftGeomVec_apply {μ : ℂ} (hμ : ‖μ‖ < 1) (n : ℕ) :
    shiftGeomVec μ n = μ ^ n := by
  simp [shiftGeomVec, hμ]

private lemma shiftGeomVec_ne_zero {μ : ℂ} (hμ : ‖μ‖ < 1) : shiftGeomVec μ ≠ 0 := by
  intro h0
  have h := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 1 ↦ v 0) h0
  simp [shiftGeomVec_apply hμ] at h

private lemma lpOneBackwardShift_shiftGeomVec {μ : ℂ} (hμ : ‖μ‖ < 1) :
    Dynamics.lpOneBackwardShift (shiftGeomVec μ) = μ • shiftGeomVec μ := by
  ext n
  simp only [Dynamics.lpOneBackwardShift_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    shiftGeomVec_apply hμ, pow_succ']

private lemma hasSum_lpOne_basis (z : lp (fun _ : ℕ ↦ ℂ) 1) :
    HasSum (fun n : ℕ ↦ z n • lp1UnitVec n) z := by
  refine (lp.hasSum_single ENNReal.one_ne_top z).congr_fun fun n ↦ ?_
  ext k
  by_cases hk : k = n <;> simp [lp1UnitVec, lp.single_apply, hk]

private lemma dual_apply_shiftGeomVec (ψ : (lp (fun _ : ℕ ↦ ℂ) 1) →L[ℂ] ℂ) {μ : ℂ}
    (hμ : ‖μ‖ < 1) :
    ψ (shiftGeomVec μ) = ∑' n : ℕ, ψ (lp1UnitVec n) * μ ^ n := by
  have hhas : HasSum (fun n : ℕ ↦ μ ^ n • lp1UnitVec n) (shiftGeomVec μ) := by
    refine (hasSum_lpOne_basis (shiftGeomVec μ)).congr_fun fun n ↦ ?_
    rw [shiftGeomVec_apply hμ n]
  rw [← (hhas.map ψ ψ.continuous).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Function.comp_apply, map_smul, smul_eq_mul, mul_comm]

private lemma analyticOnNhd_dual_shiftGeomVec (ψ : (lp (fun _ : ℕ ↦ ℂ) 1) →L[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun μ : ℂ ↦ ψ (shiftGeomVec μ)) (Metric.ball (0 : ℂ) 1) := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n ↦ ψ (lp1UnitVec n)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound ‖ψ‖ fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
    calc ‖ψ (lp1UnitVec n)‖ ≤ ‖ψ‖ * ‖lp1UnitVec n‖ := ψ.le_opNorm _
      _ = ‖ψ‖ := by rw [lp1UnitVec_norm, mul_one]
  have hp_pos : 0 < p.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr zero_lt_one) hrad
  have hball_sub : Metric.ball (0 : ℂ) 1 ⊆ Metric.eball (0 : ℂ) p.radius := fun μ hμ ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hμ
    rw [Metric.mem_eball, edist_zero_right]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hμ : (‖μ‖₊ : ℝ≥0∞) < (1 : ℝ≥0)) hrad
  have heq : EqOn p.sum (fun μ : ℂ ↦ ψ (shiftGeomVec μ)) (Metric.ball (0 : ℂ) 1) :=
    fun μ hμ ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hμ
      dsimp only
      rw [dual_apply_shiftGeomVec ψ hμ]
      refine tsum_congr fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  exact AnalyticOnNhd.congr Metric.isOpen_ball
    ((p.hasFPowerSeriesOnBall hp_pos).analyticOnNhd.mono hball_sub) heq

private lemma dual_eq_zero_of_ball_shiftGeomVec
    (ψ : (lp (fun _ : ℕ ↦ ℂ) 1) →L[ℂ] ℂ)
    (hψ : ∀ μ ∈ Metric.ball (0 : ℂ) (1 / 2), ψ (shiftGeomVec μ) = 0) :
    ψ = 0 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n ↦ ψ (lp1UnitVec n)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound ‖ψ‖ fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
    calc ‖ψ (lp1UnitVec n)‖ ≤ ‖ψ‖ * ‖lp1UnitVec n‖ := ψ.le_opNorm _
      _ = ‖ψ‖ := by rw [lp1UnitVec_norm, mul_one]
  have hp_pos : 0 < p.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr zero_lt_one) hrad
  have hp_zero : EqOn p.sum 0 (Metric.ball (0 : ℂ) (1 / 2)) := fun μ hμ ↦ by
    have hμ_lt : ‖μ‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hμ
    have hμ1 : ‖μ‖ < 1 := by linarith
    calc p.sum μ = ∑' n : ℕ, ψ (lp1UnitVec n) * μ ^ n :=
          tsum_congr fun n ↦ by
            rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
      _ = ψ (shiftGeomVec μ) := (dual_apply_shiftGeomVec ψ hμ1).symm
      _ = 0 := hψ μ hμ
  have hev : p.sum =ᶠ[𝓝 (0 : ℂ)] 0 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) (by norm_num)) hp_zero
  have hp0 : HasFPowerSeriesAt 0 p 0 :=
    ((p.hasFPowerSeriesOnBall hp_pos).hasFPowerSeriesAt).congr hev
  have hcoeff :=
    congrFun ((FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp hp0.eq_zero)
  ext z
  rw [zero_apply, ← ((hasSum_lpOne_basis z).map ψ ψ.continuous).tsum_eq]
  simp [Function.comp_apply, map_smul, hcoeff]

private lemma exp_prodMap {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (T₁ T₂ : Y →L[ℂ] Y) :
    NormedSpace.exp (T₁.prodMap T₂) = (NormedSpace.exp T₁).prodMap (NormedSpace.exp T₂) := by
  let L₁ : (Y →L[ℂ] Y) →L[ℂ] (Y × Y →L[ℂ] Y × Y) :=
    (ContinuousLinearMap.prodMapL ℂ Y Y Y Y).comp (ContinuousLinearMap.inl ℂ _ _)
  let L₂ : (Y →L[ℂ] Y) →L[ℂ] (Y × Y →L[ℂ] Y × Y) :=
    (ContinuousLinearMap.prodMapL ℂ Y Y Y Y).comp (ContinuousLinearMap.inr ℂ _ _)
  have hL : ∀ A₁ A₂ : Y →L[ℂ] Y, L₁ A₁ + L₂ A₂ = A₁.prodMap A₂ := fun A₁ A₂ ↦
    ContinuousLinearMap.ext fun p ↦ Prod.ext (by simp [L₁, L₂]) (by simp [L₁, L₂])
  have hpow : ∀ n : ℕ, (T₁.prodMap T₂) ^ n = (T₁ ^ n).prodMap (T₂ ^ n) := by
    intro n
    induction n with
    | zero => refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_ <;> rfl
    | succ n ih =>
      rw [pow_succ, pow_succ, pow_succ, ih]
      refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_ <;> rfl
  have h₁ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T₁).mapL L₁
  have h₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T₂).mapL L₂
  have hsum : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹) • (T₁.prodMap T₂) ^ n)
      ((NormedSpace.exp T₁).prodMap (NormedSpace.exp T₂)) := by
    rw [← hL (NormedSpace.exp T₁) (NormedSpace.exp T₂)]
    refine (h₁.add h₂).congr_fun fun n ↦ ?_
    rw [map_smul, map_smul, ← smul_add, hL, ← hpow]
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (T₁.prodMap T₂)).unique hsum

private lemma exp_restrictScalars {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X] (T : X →L[ℂ] X) :
    (NormedSpace.exp T).restrictScalars ℝ = NormedSpace.exp (T.restrictScalars ℝ) := by
  have hpow : ∀ n : ℕ, (T ^ n).restrictScalars ℝ = (T.restrictScalars ℝ) ^ n := by
    intro n
    induction n with
    | zero => refine ContinuousLinearMap.ext fun _ ↦ rfl
    | succ n ih =>
      rw [pow_succ, pow_succ]
      refine ContinuousLinearMap.ext fun x ↦ ?_
      change (T ^ n) (T x) = ((T.restrictScalars ℝ) ^ n) (T.restrictScalars ℝ x)
      rw [← ih]
      rfl
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change NormedSpace.exp T x = NormedSpace.exp (T.restrictScalars ℝ) x
  have h₁ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T).mapL
    (ContinuousLinearMap.apply ℂ X x)
  have h₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (T.restrictScalars ℝ)).mapL
    (ContinuousLinearMap.apply ℝ X x)
  have h₁' : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹ • (T.restrictScalars ℝ) ^ n) x)
      (NormedSpace.exp T x) := by
    refine h₁.congr_fun fun n ↦ ?_
    simp only [ContinuousLinearMap.apply_apply, smul_apply]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← hpow n]
    exact (algebraMap_smul ℂ ((Nat.factorial n : ℝ)⁻¹) ((T ^ n) x)).symm
  exact h₁'.unique h₂

/-- **Erratum 2 (`Confshyon.tex:963-977`, Theorem 9)**: connectedness of the open
set $V \subset \sigma_p(A)$ cannot be omitted from the conformable Desch–Schappacher–Webb
criterion. On the separable complex Banach space $X = \ell^1(\mathbb{N}, \mathbb{C}) \times
\ell^1(\mathbb{N}, \mathbb{C})$, for every $\alpha > 0$ there exist a complex-linear
$C_0$-$\alpha$-semigroup $S$, a disconnected open set $V = B(-2, 1/2) \cup B(0, 1/2)$ meeting
$i\mathbb{R}$ at $0$, and an eigenvector family $x_\lambda \in D(\mathcal{A}) \setminus \{0\}$
whose dual pairings $\lambda \mapsto \langle \phi, x_\lambda \rangle$ are analytic on $V$ and
separate $X^*$, yet $S$ is neither $\alpha$-hypercyclic nor $\alpha$-chaotic. -/
theorem erratum2_dsw_alpha_disconnected_counterexample {α : ℝ} (hα : 0 < α) :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 1) ∧
    ∃ (S : ConformableC0Semigroup ℂ α (lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 1))
      (V : Set ℂ) (x : ℂ → lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 1),
      IsOpen V ∧
        (V ∩ {z : ℂ | z.re = 0}).Nonempty ∧
        (∀ lam ∈ V, ∃ hx : x lam ∈ (alphaGenerator S.toConformableSemigroup).domain,
          x lam ≠ 0 ∧ alphaGenerator S.toConformableSemigroup ⟨x lam, hx⟩ = lam • x lam) ∧
        (∀ phi : (lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 1) →L[ℂ] ℂ,
          AnalyticOnNhd ℂ (fun lam ↦ phi (x lam)) V) ∧
        (∀ phi : (lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 1) →L[ℂ] ℂ,
          (∀ lam ∈ V, phi (x lam) = 0) → phi = 0) ∧
        ¬ IsAlphaHypercyclic S ∧ ¬ IsAlphaChaotic S := by
  let X := lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 1
  let Y := lp (fun _ : ℕ ↦ ℂ) 1
  have hY_sep : TopologicalSpace.SeparableSpace Y := Dynamics.separableSpace_lpOne
  have hX_sep : TopologicalSpace.SeparableSpace X := inferInstance
  refine ⟨hX_sep, ?_⟩
  let B : Y →L[ℂ] Y := Dynamics.lpOneBackwardShift
  let A₁ : Y →L[ℂ] Y := B - (2 : ℂ) • ContinuousLinearMap.id ℂ Y
  let A : X →L[ℂ] X := A₁.prodMap B
  let +nondep : NormedAlgebra ℚ (X →L[ℂ] X) := .restrictScalars ℚ ℂ _
  let S : ConformableC0Semigroup ℂ α X :=
    { toFun := fun t ↦ NormedSpace.exp ((conformableClock α (t : ℝ) : ℂ) • A)
      map_zero' := by
        change NormedSpace.exp ((conformableClock α 0 : ℂ) • A) = _
        rw [conformableClock_zero hα]
        simp [ContinuousLinearMap.one_def]
      map_conformable_add' := fun r q ↦ by
        have hrq : (0 : ℝ) ≤ (r : ℝ) + (q : ℝ) := add_nonneg r.2 q.2
        have hc : conformableClock α ((conformableAdd α r q : ℝ≥0) : ℝ) =
            conformableClock α ((conformablePow α r : ℝ≥0) : ℝ) +
              conformableClock α ((conformablePow α q : ℝ≥0) : ℝ) := by
          rw [conformableClock_apply, conformableClock_apply, conformableClock_apply,
            coe_conformableAdd, coe_conformablePow, coe_conformablePow,
            ← Real.rpow_mul hrq, ← Real.rpow_mul (NNReal.coe_nonneg r),
            ← Real.rpow_mul (NNReal.coe_nonneg q),
            one_div_mul_cancel hα.ne', Real.rpow_one, Real.rpow_one, Real.rpow_one, add_div]
        have hcomm : Commute
            ((conformableClock α ((conformablePow α r : ℝ≥0) : ℝ) : ℂ) • A)
            ((conformableClock α ((conformablePow α q : ℝ≥0) : ℝ) : ℂ) • A) :=
          (Commute.refl A).smul_left _ |>.smul_right _
        rw [hc, Complex.ofReal_add, add_smul, NormedSpace.exp_add_of_commute hcomm,
          ContinuousLinearMap.mul_def]
      continuousAt_zero' := fun y ↦ by
        have hcoe : Continuous fun t : ℝ≥0 ↦ (t : ℝ) := NNReal.continuous_coe
        have hclock : Continuous fun t : ℝ≥0 ↦ conformableClock α (t : ℝ) :=
          ((continuous_id.rpow_const fun _ ↦ Or.inr hα.le).comp hcoe).div_const α
        have hexp : Continuous fun t : ℝ≥0 ↦
            NormedSpace.exp ((conformableClock α (t : ℝ) : ℂ) • A) y := by
          fun_prop
        simpa [conformableClock_zero hα] using hexp.continuousAt }
  let V₁ : Set ℂ := Metric.ball (-2 : ℂ) (1 / 2)
  let V₂ : Set ℂ := Metric.ball (0 : ℂ) (1 / 2)
  let V : Set ℂ := V₁ ∪ V₂
  let x : ℂ → X := fun lam ↦ if lam.re < -1 then (shiftGeomVec (lam + 2), 0)
    else (0, shiftGeomVec lam)
  have hV₁_re : ∀ lam ∈ V₁, lam.re < -1 := fun lam hlam ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hlam
    have hre : |lam.re - (-2 : ℝ)| ≤ ‖lam - (-2 : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (lam - (-2 : ℂ))
    linarith [abs_le.mp (hre.trans hlam.le)]
  have hV₂_re : ∀ lam ∈ V₂, ¬ (lam.re < -1) := fun lam hlam ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hlam
    have hre : |lam.re| ≤ ‖lam‖ := Complex.abs_re_le_norm lam
    linarith [abs_le.mp (hre.trans hlam.le)]
  have hU_cl : S.restrictScalars ℝ = ofClassicalSemigroup hα
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)) := by
    refine ConformableC0Semigroup.ext fun t ↦ ContinuousLinearMap.ext fun y ↦ ?_
    have h1 : (S.restrictScalars ℝ) t y =
        (NormedSpace.exp ((conformableClock α (t : ℝ) : ℂ) • A)) y := by
      rw [ConformableC0Semigroup.restrictScalars_apply]
      rfl
    have h2 : ofClassicalSemigroup hα
        (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)) t y =
        NormedSpace.exp ((conformableClock α (t : ℝ)) • A.restrictScalars ℝ) y := by
      let s : ℝ≥0 := ⟨conformableClock α (t : ℝ), conformableClock_nonneg hα (NNReal.coe_nonneg t)⟩
      have hof : ofClassicalSemigroup hα
          (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)) t =
          TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ) s :=
        ofClassicalSemigroup_apply hα _ t
      rw [hof, TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply_apply]
      rfl
    rw [h1, h2]
    have hsm : (((conformableClock α (t : ℝ) : ℂ) • A)).restrictScalars ℝ =
        (conformableClock α (t : ℝ)) • A.restrictScalars ℝ := by
      refine ContinuousLinearMap.ext fun z ↦ ?_
      change ((conformableClock α (t : ℝ) : ℂ) • A) z =
        (conformableClock α (t : ℝ)) • A z
      rw [smul_apply]
      exact algebraMap_smul ℂ (conformableClock α (t : ℝ)) (A z)
    rw [← hsm, ← exp_restrictScalars]
    rfl
  have hgen_eq : alphaGenerator S.toConformableSemigroup = (A : X →ₗ[ℂ] X).toPMap ⊤ := by
    let U := toClassicalSemigroup hα (S.restrictScalars ℝ)
    have hU_C : U.IsComplexLinear := toClassicalSemigroup_restrictScalars_isComplexLinear hα S
    have hU_cl' : U = TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
        (A.restrictScalars ℝ) := by
      dsimp only [U]
      rw [hU_cl, toClassicalSemigroup_ofClassicalSemigroup]
    have hU_gen : U.generator = ((A : X →ₗ[ℂ] X).toPMap ⊤).restrictScalars ℝ := by
      rw [hU_cl', TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_generator]
      ext z <;> simp
    rw [alphaGenerator_eq_complexGenerator hα S]
    exact U.complexGenerator_eq_of_generator_eq_restrictScalars hU_C hU_gen
  have hnot_hyp : ¬ IsAlphaHypercyclic S := by
    have hbound : ∀ (t : ℝ≥0) (y : X), ‖(S t y).1‖ ≤ ‖y.1‖ := fun t ⟨y₁, y₂⟩ ↦ by
      let s : ℝ := conformableClock α (t : ℝ)
      have hs : 0 ≤ s := conformableClock_nonneg hα t.2
      have hsA : (s : ℂ) • A = ((s : ℂ) • A₁).prodMap ((s : ℂ) • B) :=
        ContinuousLinearMap.ext fun p ↦ Prod.ext rfl rfl
      have hexpA : S t (y₁, y₂) =
          (NormedSpace.exp ((s : ℂ) • A₁) y₁, NormedSpace.exp ((s : ℂ) • B) y₂) := by
        change (NormedSpace.exp ((s : ℂ) • A)) (y₁, y₂) = _
        rw [hsA, exp_prodMap]
        rfl
      rw [hexpA]
      dsimp only
      let +nondep : NormedAlgebra ℚ (Y →L[ℂ] Y) := .restrictScalars ℚ ℂ _
      have hsplit : (s : ℂ) • A₁ =
          (s : ℂ) • B + ((-2 * s : ℝ) : ℂ) • ContinuousLinearMap.id ℂ Y := by
        refine ContinuousLinearMap.ext fun u ↦ ?_
        simp only [A₁, smul_apply, sub_apply, ContinuousLinearMap.id_apply, add_apply]
        push_cast
        module
      have hcomm : Commute ((s : ℂ) • B)
          (((-2 * s : ℝ) : ℂ) • ContinuousLinearMap.id ℂ Y) := by
        rw [← ContinuousLinearMap.one_def]
        exact ((Commute.one_right B).smul_left _).smul_right _
      have hexp_id :
          NormedSpace.exp (((-2 * s : ℝ) : ℂ) • ContinuousLinearMap.id ℂ Y) =
            Real.exp (-2 * s) • ContinuousLinearMap.id ℂ Y := by
        refine ContinuousLinearMap.ext fun u ↦ ?_
        have hx : (((-2 * s : ℝ) : ℂ) • ContinuousLinearMap.id ℂ Y) u =
            ((-2 * s : ℝ) : ℂ) • u := rfl
        have hexp : NormedSpace.exp ((-2 * s : ℝ) : ℂ) = ((Real.exp (-2 * s) : ℝ) : ℂ) :=
          RCLike.exp_ofReal (𝕜 := ℂ) (-2 * s)
        rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ hx, hexp, smul_apply,
          ContinuousLinearMap.id_apply]
        exact algebraMap_smul ℂ (Real.exp (-2 * s)) u
      have hnB : ‖NormedSpace.exp ((s : ℂ) • B)‖ ≤ Real.exp s := by
        have hle := TauCeti.norm_exp_smul_le (𝕜 := ℂ) (𝔸 := Y →L[ℂ] Y)
          ContinuousLinearMap.norm_id_le B (s : ℂ)
        have hnorm_sB : ‖B‖ * ‖(s : ℂ)‖ ≤ s := by
          rw [Complex.norm_real, Real.norm_of_nonneg hs]
          simpa using mul_le_mul_of_nonneg_right Dynamics.opNorm_lpOneBackwardShift_le_one hs
        exact hle.trans (Real.exp_le_exp.mpr hnorm_sB)
      have hn_exp : ‖NormedSpace.exp ((s : ℂ) • A₁)‖ ≤ Real.exp (-s) := by
        rw [hsplit, NormedSpace.exp_add_of_commute hcomm, hexp_id]
        calc ‖NormedSpace.exp ((s : ℂ) • B) *
                (Real.exp (-2 * s) • ContinuousLinearMap.id ℂ Y)‖
            ≤ ‖NormedSpace.exp ((s : ℂ) • B)‖ *
                ‖Real.exp (-2 * s) • ContinuousLinearMap.id ℂ Y‖ := norm_mul_le _ _
          _ ≤ Real.exp s * Real.exp (-2 * s) := by
                refine mul_le_mul hnB ?_ (norm_nonneg _) (Real.exp_pos s).le
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                exact mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_id_le
          _ = Real.exp (-s) := by
                rw [← Real.exp_add]
                ring_nf
      calc ‖NormedSpace.exp ((s : ℂ) • A₁) y₁‖
          ≤ ‖NormedSpace.exp ((s : ℂ) • A₁)‖ * ‖y₁‖ := ContinuousLinearMap.le_opNorm _ y₁
        _ ≤ Real.exp (-s) * ‖y₁‖ := mul_le_mul_of_nonneg_right hn_exp (norm_nonneg _)
        _ ≤ 1 * ‖y₁‖ :=
              mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith)) (norm_nonneg _)
        _ = ‖y₁‖ := one_mul _
    intro hyp
    obtain ⟨y, hy⟩ := (isAlphaHypercyclic_iff S).mp hyp
    rw [isAlphaHypercyclicVector_iff, alphaOrbit_def] at hy
    obtain ⟨_, ht_mem, t, rfl⟩ :=
      (hy.inter_open_nonempty (Metric.ball ((‖y.1‖ + 1 : ℂ) • lp1UnitVec 0, 0) (1 / 2))
        Metric.isOpen_ball ⟨_, Metric.mem_ball_self (by norm_num)⟩)
    rw [Metric.mem_ball, dist_eq_norm] at ht_mem
    let z : X := ((‖y.1‖ + 1 : ℂ) • lp1UnitVec 0, 0)
    have hfst : ‖(S t y).1 - z.1‖ ≤ ‖S t y - z‖ := le_max_left _ _
    have hdiff : ‖z.1‖ - ‖(S t y).1‖ ≤ ‖(S t y).1 - z.1‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le z.1 (S t y).1
    have hz1 : ‖z.1‖ = ‖y.1‖ + 1 := by
      change ‖(‖y.1‖ + 1 : ℂ) • lp1UnitVec 0‖ = ‖y.1‖ + 1
      rw [norm_smul, lp1UnitVec_norm, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hlt := (hdiff.trans hfst).trans_lt ht_mem
    linarith [hbound t y]
  refine ⟨S, V, x, Metric.isOpen_ball.union Metric.isOpen_ball,
    ⟨0, Or.inr (Metric.mem_ball_self (by norm_num)), rfl⟩, ?_, ?_, ?_, hnot_hyp,
    fun hc ↦ hnot_hyp ((isAlphaChaotic_iff S).mp hc).1⟩
  · intro lam hlam
    have hx_dom : x lam ∈ (alphaGenerator S.toConformableSemigroup).domain := by
      rw [hgen_eq]; trivial
    have hgen_app : alphaGenerator S.toConformableSemigroup ⟨x lam, hx_dom⟩ = A (x lam) := by
      revert hx_dom
      rw [hgen_eq]
      intro _
      rfl
    refine ⟨hx_dom, ?_, ?_⟩
    · rcases hlam with h1 | h2
      · have hre := hV₁_re lam h1
        have hlt1 : ‖lam + 2‖ < 1 := by
          rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at h1
          linarith
        intro h0
        exact shiftGeomVec_ne_zero hlt1 (by
          have hp := congrArg Prod.fst h0
          simpa [x, hre] using hp)
      · have hre := hV₂_re lam h2
        have hlt1 : ‖lam‖ < 1 := by
          rw [Metric.mem_ball, dist_zero_right] at h2
          linarith
        intro h0
        exact shiftGeomVec_ne_zero hlt1 (by
          have hp := congrArg Prod.snd h0
          simpa [x, hre] using hp)
    · rw [hgen_app]
      rcases hlam with h1 | h2
      · have hre := hV₁_re lam h1
        have hlt1 : ‖lam + 2‖ < 1 := by
          rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at h1
          linarith
        have hx_eq : x lam = (shiftGeomVec (lam + 2), 0) := ite_eq_left_iff.mpr fun h ↦ absurd hre h
        rw [hx_eq]
        refine Prod.ext (lp.ext ?_) (lp.ext ?_)
        · ext n
          have hB := congrArg (fun v : Y ↦ v n) (lpOneBackwardShift_shiftGeomVec hlt1)
          change B (shiftGeomVec (lam + 2)) n - (2 : ℂ) * shiftGeomVec (lam + 2) n =
            lam * shiftGeomVec (lam + 2) n
          rw [hB]
          change (lam + 2) * shiftGeomVec (lam + 2) n - (2 : ℂ) * shiftGeomVec (lam + 2) n =
            lam * shiftGeomVec (lam + 2) n
          ring
        · ext n
          change B 0 n = lam * (0 : Y) n
          simp
      · have hre := hV₂_re lam h2
        have hlt1 : ‖lam‖ < 1 := by
          rw [Metric.mem_ball, dist_zero_right] at h2
          linarith
        have hx_eq : x lam = (0, shiftGeomVec lam) := ite_eq_right_iff.mpr fun h ↦ absurd h hre
        rw [hx_eq]
        refine Prod.ext (lp.ext ?_) (lp.ext ?_)
        · ext n
          change A₁ 0 n = lam * (0 : Y) n
          simp
        · ext n
          have hB := congrArg (fun v : Y ↦ v n) (lpOneBackwardShift_shiftGeomVec hlt1)
          change B (shiftGeomVec lam) n = lam * shiftGeomVec lam n
          exact hB
  · intro phi lam hlam
    let phi₁ : Y →L[ℂ] ℂ := phi.comp (ContinuousLinearMap.inl ℂ Y Y)
    let phi₂ : Y →L[ℂ] ℂ := phi.comp (ContinuousLinearMap.inr ℂ Y Y)
    rcases hlam with h1 | h2
    · have hmem : lam + 2 ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at h1
        linarith
      have hg_an : AnalyticAt ℂ (fun μ : ℂ ↦ μ + 2) lam :=
        analyticAt_id.add analyticAt_const
      have ha₁ : AnalyticAt ℂ (fun μ : ℂ ↦ phi₁ (shiftGeomVec (μ + 2))) lam :=
        (analyticOnNhd_dual_shiftGeomVec phi₁ (lam + 2) hmem).comp_of_eq hg_an rfl
      have hev : (fun μ : ℂ ↦ phi (x μ)) =ᶠ[𝓝 lam] fun μ : ℂ ↦ phi₁ (shiftGeomVec (μ + 2)) := by
        have hopen : IsOpen {μ : ℂ | μ.re < -1} :=
          isOpen_lt Complex.continuous_re continuous_const
        filter_upwards [hopen.mem_nhds (hV₁_re lam h1)] with μ (hμ : μ.re < -1)
        simp only [x, ite_eq_left_iff.mpr (fun h ↦ absurd hμ h), phi₁,
          ContinuousLinearMap.comp_apply]
        rfl
      exact ha₁.congr hev.symm
    · have hmem : lam ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right] at h2 ⊢
        linarith
      have ha₂ : AnalyticAt ℂ (fun μ : ℂ ↦ phi₂ (shiftGeomVec μ)) lam :=
        analyticOnNhd_dual_shiftGeomVec phi₂ lam hmem
      have hev : (fun μ : ℂ ↦ phi (x μ)) =ᶠ[𝓝 lam] fun μ : ℂ ↦ phi₂ (shiftGeomVec μ) := by
        have hopen : IsOpen {μ : ℂ | -1 < μ.re} :=
          isOpen_lt continuous_const Complex.continuous_re
        have hgt : -1 < lam.re := by
          rw [Metric.mem_ball, dist_zero_right] at h2
          linarith [abs_le.mp (Complex.abs_re_le_norm lam |>.trans h2.le)]
        filter_upwards [hopen.mem_nhds hgt] with μ (hμ : -1 < μ.re)
        simp only [x, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hμ.le)), phi₂,
          ContinuousLinearMap.comp_apply]
        rfl
      exact ha₂.congr hev.symm
  · intro phi hphi
    let phi₁ : Y →L[ℂ] ℂ := phi.comp (ContinuousLinearMap.inl ℂ Y Y)
    let phi₂ : Y →L[ℂ] ℂ := phi.comp (ContinuousLinearMap.inr ℂ Y Y)
    have hphi₁ : phi₁ = 0 := by
      refine dual_eq_zero_of_ball_shiftGeomVec phi₁ fun μ hμ ↦ ?_
      have hμ2 : μ - 2 ∈ V₁ := by
        simpa [V₁, Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left] using hμ
      have hre : (μ - 2).re < -1 := hV₁_re (μ - 2) hμ2
      have hv := hphi (μ - 2) (Or.inl hμ2)
      simp only [x, ite_eq_left_iff.mpr (fun h ↦ absurd hre h), sub_add_cancel] at hv
      exact hv
    have hphi₂ : phi₂ = 0 := by
      refine dual_eq_zero_of_ball_shiftGeomVec phi₂ fun μ hμ ↦ ?_
      have hμV : μ ∈ V₂ := hμ
      have hre : ¬ (μ.re < -1) := hV₂_re μ hμV
      have hv := hphi μ (Or.inr hμV)
      simp only [x, ite_eq_right_iff.mpr (fun h ↦ absurd h hre)] at hv
      exact hv
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    have huv : (u, v) =
        ContinuousLinearMap.inl ℂ Y Y u + ContinuousLinearMap.inr ℂ Y Y v :=
      Prod.ext (add_zero u).symm (zero_add v).symm
    rw [huv, map_add, zero_apply]
    have h1 := congrArg (fun f : Y →L[ℂ] ℂ ↦ f u) hphi₁
    have h2 := congrArg (fun f : Y →L[ℂ] ℂ ↦ f v) hphi₂
    simp only [phi₁, phi₂, ContinuousLinearMap.comp_apply, zero_apply] at h1 h2
    rw [h1, h2, add_zero]

end Erratum2DSWAlpha

/-! ### 3. Erratum 3: Strict Isometry and $\alpha$-Semigroup Law in `prop:semigroup_isometry` -/

section Erratum3SemigroupIsometry

private lemma memLp_indicator_Ioo (a b : ℝ) :
    MemLp ((Set.Ioo a b).indicator (fun _ : ℝ ↦ (1 : ℂ))) 1 (volume.restrict (Set.Ioi (0 : ℝ))) :=
  (memLp_indicator_const (μ := volume) 1 measurableSet_Ioo.nullMeasurableSet (1 : ℂ)
    (Or.inr (by rw [Real.volume_Ioo]; simp))).mono_measure Measure.restrict_le_self

private lemma norm_indicator_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ‖(memLp_indicator_Ioo a b).toLp _‖ = b - a := by
  have hsub : Set.Ioo a b ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ ha.trans_lt hx.1
  have hne : volume.restrict (Set.Ioo a b) ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun μ : Measure ℝ ↦ μ (Set.Ioo a b)) h0
    simp only [Measure.restrict_apply_self, Real.volume_Ioo, FunLike.coe_zero,
      Pi.zero_apply, ENNReal.ofReal_eq_zero] at h
    linarith
  rw [Lp.norm_def, eLpNorm_congr_ae (memLp_indicator_Ioo a b).coeFn_toLp,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
    Measure.restrict_restrict_of_subset hsub,
    eLpNorm_const (c := (1 : ℂ)) (p := 1) (by norm_num) hne,
    Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_one, div_one, ENNReal.rpow_one,
    eNorm_one, one_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]

/-- **Erratum 3a (`Confshyon.tex:1057-1066`, Proposition 10)**: for
$\alpha = 1/2$, $p = 1$, and $t = 1$, the conformable translation operator
$\mathcal{T}_{1/2}(1)$ on $L^{1, 1/2}(\mathbb{R}_+)$ kills $f = U_1^{-1}(\mathbf{1}_{(0, 1)})$,
so $\|\mathcal{T}_{1/2}(1) f\|_{1, 1/2} = 0 \ne 1 = \|f\|_{1, 1/2}$: $\mathcal{T}_\alpha(t)$ is
a contraction rather than a strict isometry for $t > 0$. -/
theorem erratum3_semigroup_isometry_counterexample :
    ∃ f : ConformableLp ℂ 1 (1 / 2) (Set.Ioi 0),
      ‖f‖ = 1 ∧
        conformableTranslationOp (half_pos zero_lt_one) 1 ENNReal.one_ne_top 1 f = 0 ∧
        ‖conformableTranslationOp (half_pos zero_lt_one) 1 ENNReal.one_ne_top 1 f‖ ≠ ‖f‖ := by
  let hα : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  let hp : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
  let U := conformableLpIsometry hα 1 hp
  let g : LpHalfLine 1 := (memLp_indicator_Ioo 0 1).toLp _
  let f : ConformableLp ℂ 1 (1 / 2) (Set.Ioi 0) := U.symm g
  have hnorm_f : ‖f‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_indicator_Ioo le_rfl zero_lt_one, sub_zero]
  have hshift0 : classicalLeftTranslationOp 1 hp 1 g = 0 := by
    refine Lp.ext ?_
    have hae := classicalLeftTranslationOp_ae_eq 1 hp 1 g
    have hg_ae : (g : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        (Set.Ioo 0 1).indicator (fun _ : ℝ ↦ (1 : ℂ)) :=
      (memLp_indicator_Ioo 0 1).coeFn_toLp
    have hmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ ξ + 1) (volume.restrict (Set.Ioi (0 : ℝ)))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine ⟨(measurable_id.add_const 1).aemeasurable, ?_⟩
      have h1 := (measurePreserving_add_right volume (1 : ℝ)).restrict_preimage_emb
        (measurableEmbedding_addRight (1 : ℝ)) (Set.Ioi (1 : ℝ))
      have hpre : (fun ξ : ℝ ↦ ξ + 1) ⁻¹' Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) := by ext ξ; simp
      rw [hpre] at h1
      rw [h1.map_eq]
      exact (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl))
    have hcomp := hmp.ae_eq_comp hg_ae
    filter_upwards [hae, hcomp, Lp.coeFn_zero ℂ 1 (volume.restrict (Set.Ioi (0 : ℝ))),
      ae_restrict_mem measurableSet_Ioi] with ξ h1 h2 h3 (hξ : 0 < ξ)
    dsimp only [Function.comp_apply] at h2
    simp only [NNReal.coe_one] at h1
    rw [h1, h2, h3, Set.indicator_of_notMem
      (by simp only [Set.mem_Ioo, not_and, not_lt]; intro _; linarith)]
    rfl
  have hTf0 : conformableTranslationOp hα 1 hp 1 f = 0 := by
    apply U.injective
    rw [conformableLpIsometry_conj_conformableTranslation, hshift0, map_zero]
  refine ⟨f, hnorm_f, hTf0, ?_⟩
  rw [hTf0, norm_zero, hnorm_f]
  norm_num

/-- **Erratum 3b (`Confshyon.tex:1064-1065`, Proposition 10)**: for
$\alpha = 1/2 \in (0, 1)$ and $p = 1$, $\mathcal{T}_{1/2}$ does not satisfy the
$\alpha$-semigroup composition law $S((r + q)^{1/\alpha}) = S(r^{1/\alpha}) S(q^{1/\alpha})$,
and therefore does not form a $C_0$-$\alpha$-semigroup (it is instead a classical
$C_0$-semigroup under `conformableTranslationSemigroup`). -/
theorem erratum3_not_conformableSemigroup_half :
    (∃ f : ConformableLp ℂ 1 (1 / 2) (Set.Ioi 0),
      conformableTranslationOp (half_pos zero_lt_one) 1 ENNReal.one_ne_top
          (conformableAdd (1 / 2) 1 1) f ≠
        conformableTranslationOp (half_pos zero_lt_one) 1 ENNReal.one_ne_top
            (conformablePow (1 / 2) 1)
          (conformableTranslationOp (half_pos zero_lt_one) 1 ENNReal.one_ne_top
            (conformablePow (1 / 2) 1) f)) ∧
      ¬ ∃ S : ConformableC0Semigroup ℂ (1 / 2) (ConformableLp ℂ 1 (1 / 2) (Set.Ioi 0)),
        ∀ t : ℝ≥0,
          S t = conformableTranslationOp (half_pos zero_lt_one) 1 ENNReal.one_ne_top t := by
  let hα : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  let hp : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
  let U := conformableLpIsometry hα 1 hp
  let g : LpHalfLine 1 := (memLp_indicator_Ioo 2 3).toLp _
  let f : ConformableLp ℂ 1 (1 / 2) (Set.Ioi 0) := U.symm g
  have hadd_eq : conformableAdd (1 / 2 : ℝ) 1 1 = 4 := by
    ext
    simp only [coe_conformableAdd, NNReal.coe_one, NNReal.coe_ofNat]
    norm_num
  have hpow_eq : conformablePow (1 / 2 : ℝ) 1 = 1 := by
    ext
    simp only [coe_conformablePow, NNReal.coe_one]
    norm_num
  have h4 : conformableTranslationOp hα 1 hp 4 f = 0 := by
    apply U.injective
    rw [conformableLpIsometry_conj_conformableTranslation, map_zero]
    refine Lp.ext ?_
    have hae := classicalLeftTranslationOp_ae_eq 1 hp 4 g
    have hg_ae : (g : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        (Set.Ioo 2 3).indicator (fun _ : ℝ ↦ (1 : ℂ)) :=
      (memLp_indicator_Ioo 2 3).coeFn_toLp
    have hmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ ξ + (4 : ℝ))
        (volume.restrict (Set.Ioi (0 : ℝ))) (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine ⟨(measurable_id.add_const 4).aemeasurable, ?_⟩
      have h1 := (measurePreserving_add_right volume (4 : ℝ)).restrict_preimage_emb
        (measurableEmbedding_addRight (4 : ℝ)) (Set.Ioi (4 : ℝ))
      have hpre : (fun ξ : ℝ ↦ ξ + (4 : ℝ)) ⁻¹' Set.Ioi (4 : ℝ) = Set.Ioi (0 : ℝ) := by ext ξ; simp
      rw [hpre] at h1
      rw [h1.map_eq]
      exact (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono (Set.Ioi_subset_Ioi (by norm_num)) le_rfl))
    have hcomp := hmp.ae_eq_comp hg_ae
    filter_upwards [hae, hcomp, Lp.coeFn_zero ℂ 1 (volume.restrict (Set.Ioi (0 : ℝ))),
      ae_restrict_mem measurableSet_Ioi] with ξ h1 h2 h3 (hξ : 0 < ξ)
    dsimp only [Function.comp_apply] at h2
    simp only [NNReal.coe_ofNat] at h1
    rw [h1, h2, h3, Set.indicator_of_notMem
      (by simp only [Set.mem_Ioo, not_and, not_lt]; intro _; linarith)]
    rfl
  have h2_norm : ‖conformableTranslationOp hα 1 hp 1
      (conformableTranslationOp hα 1 hp 1 f)‖ = 1 := by
    have hcomp_op : conformableTranslationOp hα 1 hp 1
        (conformableTranslationOp hα 1 hp 1 f) =
        conformableTranslationOp hα 1 hp 2 f := by
      rw [← ContinuousLinearMap.comp_apply, ← conformableTranslationOp_add]
      norm_num
    rw [hcomp_op]
    let g01 : LpHalfLine 1 := (memLp_indicator_Ioo 0 1).toLp _
    have hU2 : U (conformableTranslationOp hα 1 hp 2 f) = g01 := by
      rw [conformableLpIsometry_conj_conformableTranslation]
      refine Lp.ext ?_
      have hae := classicalLeftTranslationOp_ae_eq 1 hp 2 g
      have hg_ae : (g : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
          (Set.Ioo 2 3).indicator (fun _ : ℝ ↦ (1 : ℂ)) :=
        (memLp_indicator_Ioo 2 3).coeFn_toLp
      have hmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ ξ + (2 : ℝ))
          (volume.restrict (Set.Ioi (0 : ℝ))) (volume.restrict (Set.Ioi (0 : ℝ))) := by
        refine ⟨(measurable_id.add_const 2).aemeasurable, ?_⟩
        have h1 := (measurePreserving_add_right volume (2 : ℝ)).restrict_preimage_emb
          (measurableEmbedding_addRight (2 : ℝ)) (Set.Ioi (2 : ℝ))
        have hpre : (fun ξ : ℝ ↦ ξ + (2 : ℝ)) ⁻¹' Set.Ioi (2 : ℝ) = Set.Ioi (0 : ℝ) := by
          ext ξ; simp
        rw [hpre] at h1
        rw [h1.map_eq]
        exact (Measure.absolutelyContinuous_of_le
          (Measure.restrict_mono (Set.Ioi_subset_Ioi (by norm_num)) le_rfl))
      have hcomp := hmp.ae_eq_comp hg_ae
      have h01_ae : (g01 : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
          (Set.Ioo 0 1).indicator (fun _ : ℝ ↦ (1 : ℂ)) :=
        (memLp_indicator_Ioo 0 1).coeFn_toLp
      filter_upwards [hae, hcomp, h01_ae, ae_restrict_mem measurableSet_Ioi] with ξ h1 h2 h3
        (hξ : 0 < ξ)
      dsimp only [Function.comp_apply] at h2
      simp only [NNReal.coe_ofNat] at h1
      rw [h1, h2, h3]
      by_cases hξ1 : ξ < 1
      · have hm1 : ξ + 2 ∈ Set.Ioo (2 : ℝ) 3 := ⟨by linarith, by linarith⟩
        have hm2 : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hξ, hξ1⟩
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
      · have hm1 : ξ + 2 ∉ Set.Ioo (2 : ℝ) 3 := by
          simp only [Set.mem_Ioo, not_and, not_lt]; intro _; linarith
        have hm2 : ξ ∉ Set.Ioo (0 : ℝ) 1 := by
          simp only [Set.mem_Ioo, not_and, not_lt]; intro _; exact not_lt.mp hξ1
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    rw [← U.norm_map, hU2, norm_indicator_Ioo le_rfl zero_lt_one, sub_zero]
  have hne : conformableTranslationOp hα 1 hp (conformableAdd (1 / 2) 1 1) f ≠
      conformableTranslationOp hα 1 hp (conformablePow (1 / 2) 1)
        (conformableTranslationOp hα 1 hp (conformablePow (1 / 2) 1) f) := by
    rw [hadd_eq, hpow_eq, h4]
    intro heq
    have hn := congrArg norm heq
    rw [norm_zero, h2_norm] at hn
    norm_num at hn
  refine ⟨⟨f, hne⟩, ?_⟩
  rintro ⟨S, hS⟩
  have hlaw := S.toConformableSemigroup.map_conformable_add_apply 1 1 f
  change S (conformableAdd (1 / 2) 1 1) f =
    S (conformablePow (1 / 2) 1) (S (conformablePow (1 / 2) 1) f) at hlaw
  simp only [hS] at hlaw
  exact hne hlaw

end Erratum3SemigroupIsometry

/-! ### 4. Erratum 4: Missing $\alpha^{-1}$ Factor in `prop:generator_conf_translation` -/

section Erratum4GeneratorConfTranslation

/-- **Erratum 4 (`Confshyon.tex:1128-1148`, Proposition 11)**: for
$\alpha = 1/2$ and $p = 1$, there exists a smooth function $u \in C^1((0, \infty); \mathbb{C})$
compactly supported inside $(0, \infty)$ whose $L^{1, 1/2}(\mathbb{R}_+)$ class $f$ lies in
$D(\mathcal{G}_{1/2})$ with $\mathcal{G}_{1/2} f = 2\,\partial_x^{1/2} u$ a.e. and
$\mathcal{G}_{1/2} f \ne \partial_x^{1/2} u$ (both almost everywhere with respect to
$d\mu_{1/2}$ and as elements of $L^{1, 1/2}(\mathbb{R}_+)$). -/
theorem erratum4_generator_conf_translation_counterexample :
    ∃ (u : ℝ → ℂ)
      (hu_c1 : ContDiffOn ℝ 1 u (Set.Ioi (0 : ℝ)))
      (hu_supp : HasCompactSupport u)
      (hu_tsupp : tsupport u ⊆ Set.Ioi (0 : ℝ))
      (hf : (memLp_conformableMeasure_of_contDiffOn 1 ENNReal.one_ne_top
          hu_c1 hu_supp hu_tsupp).toLp u ∈
        (conformableTranslationSemigroup (half_pos zero_lt_one) 1
          ENNReal.one_ne_top).generator.domain),
      ((conformableTranslationSemigroup (half_pos zero_lt_one) 1 ENNReal.one_ne_top).generator
          ⟨(memLp_conformableMeasure_of_contDiffOn 1 ENNReal.one_ne_top
            hu_c1 hu_supp hu_tsupp).toLp u, hf⟩ =ᵐ[
          conformableMeasure (1 / 2) (Set.Ioi 0)]
          fun x : ℝ ↦ (2 : ℝ) • conformableDeriv (1 / 2) u x) ∧
        ¬ ((conformableTranslationSemigroup (half_pos zero_lt_one) 1 ENNReal.one_ne_top).generator
          ⟨(memLp_conformableMeasure_of_contDiffOn 1 ENNReal.one_ne_top
            hu_c1 hu_supp hu_tsupp).toLp u, hf⟩ =ᵐ[
          conformableMeasure (1 / 2) (Set.Ioi 0)]
          conformableDeriv (1 / 2) u) ∧
        (conformableTranslationSemigroup (half_pos zero_lt_one) 1 ENNReal.one_ne_top).generator
          ⟨(memLp_conformableMeasure_of_contDiffOn 1 ENNReal.one_ne_top
            hu_c1 hu_supp hu_tsupp).toLp u, hf⟩ ≠
          (memLp_conformableDeriv_of_contDiffOn (α := 1 / 2) 1 ENNReal.one_ne_top
            hu_c1 hu_supp hu_tsupp).toLp
            (conformableDeriv (1 / 2) u) := by
  let hα : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  let hp : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
  let b : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let u : ℝ → ℂ := fun x ↦ (b x : ℂ)
  have hu_c : ContDiff ℝ 1 u := Complex.ofRealCLM.contDiff.comp (b.contDiff (n := 1))
  have hu_c1 : ContDiffOn ℝ 1 u (Set.Ioi (0 : ℝ)) := hu_c.contDiffOn
  have hu_tsupp_eq : tsupport u ⊆ Metric.closedBall (2 : ℝ) 1 := by
    have hsub : Function.support u ⊆ Function.support b := fun x hx ↦ by
      simp only [Function.mem_support, u, Complex.ofReal_ne_zero] at hx ⊢
      exact hx
    exact (closure_mono hsub).trans (by rw [← tsupport, b.tsupport_eq])
  have hu_tsupp : tsupport u ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx
    have hx' := hu_tsupp_eq hx
    rw [Real.closedBall_eq_Icc] at hx'
    norm_num at hx'
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx'.1
  have hu_supp : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (2 : ℝ) 1) fun x hx ↦
      subset_closure hx |> hu_tsupp_eq
  let f : ConformableLp ℂ 1 (1 / 2) (Set.Ioi 0) :=
    (memLp_conformableMeasure_of_contDiffOn 1 hp hu_c1 hu_supp hu_tsupp).toLp u
  let d_unscaled : ConformableLp ℂ 1 (1 / 2) (Set.Ioi 0) :=
    (memLp_conformableDeriv_of_contDiffOn (α := 1 / 2) 1 hp hu_c1 hu_supp hu_tsupp).toLp
      (conformableDeriv (1 / 2) u)
  obtain ⟨hf, hae⟩ :=
    conformableTranslation_generator_of_contDiffOn hα 1 hp hu_c1 hu_supp hu_tsupp
  have hae2 : (conformableTranslationSemigroup hα 1 hp).generator ⟨f, hf⟩ =ᵐ[
      conformableMeasure (1 / 2) (Set.Ioi 0)]
      fun x : ℝ ↦ (2 : ℝ) • conformableDeriv (1 / 2) u x := by
    filter_upwards [hae] with x hx
    simpa [show ((1 / 2 : ℝ)⁻¹) = (2 : ℝ) by norm_num] using hx
  have hnot_ae : ¬ ((conformableTranslationSemigroup hα 1 hp).generator ⟨f, hf⟩ =ᵐ[
      conformableMeasure (1 / 2) (Set.Ioi 0)]
      conformableDeriv (1 / 2) u) := by
    intro heq
    have hzero_mu : conformableDeriv (1 / 2) u =ᵐ[conformableMeasure (1 / 2) (Set.Ioi 0)] 0 := by
      filter_upwards [hae2, heq] with x hx2 hx1
      have h21 : (2 : ℝ) • conformableDeriv (1 / 2) u x = conformableDeriv (1 / 2) u x :=
        hx2.symm.trans hx1
      rw [two_smul, add_eq_left] at h21
      exact h21
    have hzero_vol : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        conformableDeriv (1 / 2) u x = 0 := by
      have hzero_mu' : ∀ᵐ x ∂(conformableMeasure (1 / 2) (Set.Ioi 0)),
          conformableDeriv (1 / 2) u x = 0 := hzero_mu
      have hmeas : Measurable fun ξ : ℝ ↦ ENNReal.ofReal (ξ ^ ((1 / 2 : ℝ) - 1)) :=
        ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
      rw [conformableMeasure_def, ae_withDensity_iff hmeas] at hzero_mu'
      filter_upwards [hzero_mu', ae_restrict_mem measurableSet_Ioi] with x hx (hx0 : 0 < x)
      have hw : ENNReal.ofReal (x ^ ((1 / 2 : ℝ) - 1)) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact Real.rpow_pos_of_pos hx0 _
      exact hx hw
    have hderiv_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioo (2 : ℝ) 3)), deriv u x = 0 := by
      have hsub_set : Set.Ioo (2 : ℝ) 3 ⊆ Set.Ioi (0 : ℝ) :=
        Set.Ioo_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2))
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_set hzero_vol,
        ae_restrict_mem measurableSet_Ioo] with x hx1 hx2
      have hx0 : 0 < x := lt_trans (by norm_num) hx2.1
      rw [conformableDeriv_complex_eq_of_contDiffOn hx0 hu_c1] at hx1
      have hpow_ne : (x ^ (1 - (1 / 2 : ℝ)) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
      exact (mul_eq_zero.mp hx1).resolve_left (Complex.ofReal_ne_zero.mpr hpow_ne)
    have hint0 : ∫ x in (2 : ℝ)..3, deriv u x = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 3),
        integral_Ioc_eq_integral_Ioo]
      exact integral_eq_zero_of_ae hderiv_ae
    have hint1 : ∫ x in (2 : ℝ)..3, deriv u x = u 3 - u 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
      · intro x _
        exact (hu_c.differentiable (by simp) x).hasDerivAt
      · exact (hu_c.continuous_deriv le_rfl).intervalIntegrable _ _
    have hu2 : u 2 = 1 := by
      dsimp only [u]
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
      simp
    have hu3 : u 3 = 0 := by
      dsimp only [u]
      rw [b.zero_of_le_dist (by norm_num [b, Real.dist_eq])]
      simp
    rw [hint1, hu3, hu2, zero_sub] at hint0
    norm_num at hint0
  refine ⟨u, hu_c1, hu_supp, hu_tsupp, hf, hae2, hnot_ae, fun heq ↦ hnot_ae ?_⟩
  have hae_du :=
    (memLp_conformableDeriv_of_contDiffOn (α := 1 / 2) 1 hp hu_c1 hu_supp hu_tsupp).coeFn_toLp
  filter_upwards [hae_du] with x hx
  have hx' : ((conformableTranslationSemigroup hα 1 hp).generator ⟨f, hf⟩ : ℝ → ℂ) x =
      (d_unscaled : ℝ → ℂ) x := by
    rw [heq]
  exact hx'.trans hx

end Erratum4GeneratorConfTranslation

/-! ### 5. Joint-Hypothesis Non-Vacuity for Desch–Schappacher–Webb Criteria -/

section DeschSchappacherWebbNonvacuity

/-- Joint-hypothesis non-vacuity witness for `desch_schappacher_webb_alpha` and
`desch_schappacher_webb_classical`: on the nontrivial separable complex Banach space
$X = \ell^1(\mathbb{N}, \mathbb{C})$, for every $\alpha > 0$, the scaled backward shift
semigroup $S(t) = \exp((t^\alpha / \alpha) (2 B))$, connected open disk $V = B(0, 2)$, and
analytic eigenvector family $x_\lambda = ((\lambda / 2)^n)_{n \ge 0}$ satisfy every hypothesis
of `desch_schappacher_webb_alpha` (and of `desch_schappacher_webb_classical` via its classical
reparametrization), yielding that $S$ is $\alpha$-chaotic, $\alpha$-hypercyclic, and
$\alpha$-topologically transitive. -/
theorem desch_schappacher_webb_alpha_nonvacuity {α : ℝ} (hα : 0 < α) :
    Nontrivial (lp (fun _ : ℕ ↦ ℂ) 1) ∧
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 1) ∧
    ∃ (S : ConformableC0Semigroup ℂ α (lp (fun _ : ℕ ↦ ℂ) 1))
      (V : Set ℂ) (x : ℂ → lp (fun _ : ℕ ↦ ℂ) 1),
      IsOpen V ∧
        IsPreconnected V ∧
        (V ∩ {z : ℂ | z.re = 0}).Nonempty ∧
        (∀ lam ∈ V, ∃ hx : x lam ∈ (alphaGenerator S.toConformableSemigroup).domain,
          x lam ≠ 0 ∧ alphaGenerator S.toConformableSemigroup ⟨x lam, hx⟩ = lam • x lam) ∧
        (∀ phi : (lp (fun _ : ℕ ↦ ℂ) 1) →L[ℂ] ℂ, AnalyticOnNhd ℂ (fun lam ↦ phi (x lam)) V) ∧
        (∀ phi : (lp (fun _ : ℕ ↦ ℂ) 1) →L[ℂ] ℂ, (∀ lam ∈ V, phi (x lam) = 0) → phi = 0) ∧
        IsAlphaChaotic S ∧
        IsAlphaHypercyclic S ∧
        IsAlphaTopologicallyTransitive S := by
  let X := lp (fun _ : ℕ ↦ ℂ) 1
  have hX_nontriv : Nontrivial X :=
    ⟨⟨lp1UnitVec 0, 0, fun h ↦ by
      have hn := congrArg norm h
      rw [lp1UnitVec_norm, norm_zero] at hn
      norm_num at hn⟩⟩
  have hX_sep : TopologicalSpace.SeparableSpace X := Dynamics.separableSpace_lpOne
  refine ⟨hX_nontriv, hX_sep, ?_⟩
  let B : X →L[ℂ] X := Dynamics.lpOneBackwardShift
  let A : X →L[ℂ] X := (2 : ℂ) • B
  let +nondep : NormedAlgebra ℚ (X →L[ℂ] X) := .restrictScalars ℚ ℂ _
  let S : ConformableC0Semigroup ℂ α X :=
    { toFun := fun t ↦ NormedSpace.exp ((conformableClock α (t : ℝ) : ℂ) • A)
      map_zero' := by
        change NormedSpace.exp ((conformableClock α 0 : ℂ) • A) = _
        rw [conformableClock_zero hα]
        simp [ContinuousLinearMap.one_def]
      map_conformable_add' := fun r q ↦ by
        have hrq : (0 : ℝ) ≤ (r : ℝ) + (q : ℝ) := add_nonneg r.2 q.2
        have hc : conformableClock α ((conformableAdd α r q : ℝ≥0) : ℝ) =
            conformableClock α ((conformablePow α r : ℝ≥0) : ℝ) +
              conformableClock α ((conformablePow α q : ℝ≥0) : ℝ) := by
          rw [conformableClock_apply, conformableClock_apply, conformableClock_apply,
            coe_conformableAdd, coe_conformablePow, coe_conformablePow,
            ← Real.rpow_mul hrq, ← Real.rpow_mul (NNReal.coe_nonneg r),
            ← Real.rpow_mul (NNReal.coe_nonneg q),
            one_div_mul_cancel hα.ne', Real.rpow_one, Real.rpow_one, Real.rpow_one, add_div]
        have hcomm : Commute
            ((conformableClock α ((conformablePow α r : ℝ≥0) : ℝ) : ℂ) • A)
            ((conformableClock α ((conformablePow α q : ℝ≥0) : ℝ) : ℂ) • A) :=
          (Commute.refl A).smul_left _ |>.smul_right _
        rw [hc, Complex.ofReal_add, add_smul, NormedSpace.exp_add_of_commute hcomm,
          ContinuousLinearMap.mul_def]
      continuousAt_zero' := fun y ↦ by
        have hcoe : Continuous fun t : ℝ≥0 ↦ (t : ℝ) := NNReal.continuous_coe
        have hclock : Continuous fun t : ℝ≥0 ↦ conformableClock α (t : ℝ) :=
          ((continuous_id.rpow_const fun _ ↦ Or.inr hα.le).comp hcoe).div_const α
        have hexp : Continuous fun t : ℝ≥0 ↦
            NormedSpace.exp ((conformableClock α (t : ℝ) : ℂ) • A) y := by
          fun_prop
        simpa [conformableClock_zero hα] using hexp.continuousAt }
  have hU_cl : S.restrictScalars ℝ = ofClassicalSemigroup hα
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)) := by
    refine ConformableC0Semigroup.ext fun t ↦ ContinuousLinearMap.ext fun y ↦ ?_
    have h1 : (S.restrictScalars ℝ) t y =
        (NormedSpace.exp ((conformableClock α (t : ℝ) : ℂ) • A)) y := by
      rw [ConformableC0Semigroup.restrictScalars_apply]
      rfl
    have h2 : ofClassicalSemigroup hα
        (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)) t y =
        NormedSpace.exp ((conformableClock α (t : ℝ)) • A.restrictScalars ℝ) y := by
      let s : ℝ≥0 := ⟨conformableClock α (t : ℝ), conformableClock_nonneg hα (NNReal.coe_nonneg t)⟩
      have hof : ofClassicalSemigroup hα
          (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)) t =
          TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ) s :=
        ofClassicalSemigroup_apply hα _ t
      rw [hof, TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply_apply]
      rfl
    rw [h1, h2]
    have hsm : (((conformableClock α (t : ℝ) : ℂ) • A)).restrictScalars ℝ =
        (conformableClock α (t : ℝ)) • A.restrictScalars ℝ := by
      refine ContinuousLinearMap.ext fun z ↦ ?_
      change ((conformableClock α (t : ℝ) : ℂ) • A) z =
        (conformableClock α (t : ℝ)) • A z
      rw [smul_apply]
      exact algebraMap_smul ℂ (conformableClock α (t : ℝ)) (A z)
    rw [← hsm, ← exp_restrictScalars]
    rfl
  have hgen_eq : alphaGenerator S.toConformableSemigroup = (A : X →ₗ[ℂ] X).toPMap ⊤ := by
    let U := toClassicalSemigroup hα (S.restrictScalars ℝ)
    have hU_C : U.IsComplexLinear := toClassicalSemigroup_restrictScalars_isComplexLinear hα S
    have hU_cl' : U = TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
        (A.restrictScalars ℝ) := by
      dsimp only [U]
      rw [hU_cl, toClassicalSemigroup_ofClassicalSemigroup]
    have hU_gen : U.generator = ((A : X →ₗ[ℂ] X).toPMap ⊤).restrictScalars ℝ := by
      rw [hU_cl', TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_generator]
      ext z <;> simp
    rw [alphaGenerator_eq_complexGenerator hα S]
    exact U.complexGenerator_eq_of_generator_eq_restrictScalars hU_C hU_gen
  let V : Set ℂ := Metric.ball (0 : ℂ) 2
  let x : ℂ → X := fun lam ↦ shiftGeomVec (lam / 2)
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hV_conn : IsPreconnected V := (convex_ball (0 : ℂ) 2).isPreconnected
  have hV_im : (V ∩ {z : ℂ | z.re = 0}).Nonempty :=
    ⟨0, Metric.mem_ball_self (by norm_num), rfl⟩
  have hhalf_lt : ∀ lam ∈ V, ‖lam / 2‖ < 1 := fun lam hlam ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hlam
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hx_eig : ∀ lam ∈ V, ∃ hx : x lam ∈ (alphaGenerator S.toConformableSemigroup).domain,
      x lam ≠ 0 ∧ alphaGenerator S.toConformableSemigroup ⟨x lam, hx⟩ = lam • x lam := by
    intro lam hlam
    have hlt1 : ‖lam / 2‖ < 1 := hhalf_lt lam hlam
    have hx_dom : x lam ∈ (alphaGenerator S.toConformableSemigroup).domain := by
      rw [hgen_eq]; trivial
    have hgen_app : alphaGenerator S.toConformableSemigroup ⟨x lam, hx_dom⟩ = A (x lam) := by
      revert hx_dom
      rw [hgen_eq]
      intro _
      rfl
    refine ⟨hx_dom, shiftGeomVec_ne_zero hlt1, ?_⟩
    rw [hgen_app]
    change ((2 : ℂ) • B) (shiftGeomVec (lam / 2)) = lam • shiftGeomVec (lam / 2)
    rw [smul_apply, lpOneBackwardShift_shiftGeomVec hlt1, smul_smul,
      mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  have hx_an : ∀ phi : X →L[ℂ] ℂ, AnalyticOnNhd ℂ (fun lam ↦ phi (x lam)) V := by
    intro phi lam hlam
    have hmem : lam / 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hhalf_lt lam hlam
    have hg_an : AnalyticAt ℂ (fun μ : ℂ ↦ μ / 2) lam := by
      have hfn : (fun μ : ℂ ↦ μ / 2) = fun μ : ℂ ↦ μ * (2 : ℂ)⁻¹ :=
        funext fun μ ↦ div_eq_mul_inv μ 2
      rw [hfn]
      exact analyticAt_id.mul analyticAt_const
    exact (analyticOnNhd_dual_shiftGeomVec phi (lam / 2) hmem).comp_of_eq hg_an rfl
  have hx_tot : ∀ phi : X →L[ℂ] ℂ, (∀ lam ∈ V, phi (x lam) = 0) → phi = 0 := by
    intro phi hphi
    refine dual_eq_zero_of_ball_shiftGeomVec phi fun μ hμ ↦ ?_
    have hμ_lt : ‖μ‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hμ
    have h2μ : (2 : ℂ) * μ ∈ V := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_ofNat]
      linarith
    have hv := hphi ((2 : ℂ) * μ) h2μ
    have hdiv : ((2 : ℂ) * μ) / 2 = μ := mul_div_cancel_left₀ μ (by norm_num : (2 : ℂ) ≠ 0)
    simpa [x, hdiv] using hv
  exact ⟨S, V, x, hV_open, hV_conn, hV_im, hx_eig, hx_an, hx_tot,
    desch_schappacher_webb_alpha hα S hV_open hV_conn hV_im x hx_eig hx_an hx_tot,
    desch_schappacher_webb_alpha_isAlphaHypercyclic hα S hV_open hV_conn hV_im x hx_eig hx_an
      hx_tot,
    desch_schappacher_webb_alpha_isAlphaTopologicallyTransitive hα S hV_open hV_conn hV_im x
      hx_eig hx_an hx_tot⟩

end DeschSchappacherWebbNonvacuity

end Papers.arxiv_2601_04105
