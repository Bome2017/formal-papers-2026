module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola F. Zaugg, Lech A. Grzelak, "The
   VIX-Derived Volatility Model: A VIX-first Joint SPX-VIX Framework", arXiv:2608.01479 (v1),
   https://arxiv.org/abs/2608.01479v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01479.Defs
public import Papers.arxiv_2608_01479.PolynomialMoments
public import Papers.arxiv_2608_01479.PolynomialConsistency
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Terminal Curve Epsilon-Approximation and Brennan–Schwartz Dynamics

Formalizes the piecewise-linear terminal curve `\epsilon`-approximation lemma and the
Brennan–Schwartz mean-reverting lognormal example (`arXiv:2608.01479v1`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2608_01479.piecewiseTerminalCurve`,
  `Papers.arxiv_2608_01479.piecewiseTerminalCurve_conds_i_ii`,
  `Papers.arxiv_2608_01479.exists_backward_poly_of_isPolynomialSemigroup`,
  `Papers.arxiv_2608_01479.lem_epsilon`
* `Papers.arxiv_2608_01479.brennanSchwartzB01`,
  `Papers.arxiv_2608_01479.brennanSchwartzB11`,
  `Papers.arxiv_2608_01479.brennanSchwartzB22`,
  `Papers.arxiv_2608_01479.brennanSchwartzB12`,
  `Papers.arxiv_2608_01479.brennanSchwartzB02`,
  `Papers.arxiv_2608_01479.brennanSchwartz_condExp_moments`,
  `Papers.arxiv_2608_01479.brennanSchwartz_consistent`

## Source correspondence

* `main_after_refactor.tex` (`arXiv:2608.01479v1`):
  * Section 2.4 (`lem:epsilon`, lines 491–500) & Appendix B.1 (`app:proof_epsilon`, lines 892–909).
  * Section 2.4 (`ex:brennan-schwartz`, lines 501–534).

## Formalization Notes

None in `lem:epsilon`, Appendix B.1, or `ex:brennan-schwartz`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal Topology ENNReal Matrix

namespace Papers.arxiv_2608_01479

section PrivateHelpers

private lemma polynomial_contDiff (q : Polynomial ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ q.eval x) := by
  rw [show (fun x : ℝ ↦ q.eval x) = fun x ↦ ∑ i ∈ Finset.range (q.natDegree + 1),
    q.coeff i * x ^ i from funext Polynomial.eval_eq_sum_range]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)


private lemma eLpNorm_intervalIntegral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    {g : ℝ → Ω → ℝ}
    (hg_prod : AEStronglyMeasurable (fun p : ℝ × Ω ↦ g p.1 p.2)
      ((volume.restrict (Ioc a b)).prod P))
    (hg_slice : ∀ᵐ ω ∂P, AEMeasurable (fun u ↦ ‖g u ω‖ₑ) (volume.restrict (Ioc a b)))
    (hg_bound : ∀ u ∈ Ioc a b, eLpNorm (g u) 2 P ≤ ENNReal.ofReal M) :
    eLpNorm (fun ω ↦ ∫ u in a..b, g u ω) 2 P ≤ ENNReal.ofReal (M * (b - a)) := by
  let μa : Measure ℝ := volume.restrict (Ioc a b)
  have _ : IsFiniteMeasure μa :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have ⟨g', hg'_sm, hg'_ae⟩ := hg_prod
  have hg_u_asm : ∀ᵐ u ∂μa, AEStronglyMeasurable (g u) P :=
    (Measure.ae_ae_of_ae_prod hg'_ae).mono fun u hu ↦
      ⟨fun ω ↦ g' (u, ω), hg'_sm.comp_measurable measurable_prodMk_left, hu⟩
  have hg_int_asm : AEStronglyMeasurable (fun ω ↦ ∫ u in a..b, g u ω) P := by
    simpa only [intervalIntegral.integral_of_le hab, Prod.fst_swap, Prod.snd_swap] using
      AEStronglyMeasurable.integral_prod_right' (AEStronglyMeasurable.prod_swap hg_prod)
  have hcs : ∀ᵐ ω ∂P, ‖∫ u in a..b, g u ω‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (b - a) * ∫⁻ u, ‖g u ω‖ₑ ^ (2 : ℝ) ∂μa := by
    filter_upwards [hg_slice] with ω hω
    rw [intervalIntegral.integral_of_le hab]
    have h1 := eNorm_integral_le_lintegral_eNorm (μ := μa) (fun u ↦ g u ω)
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μa Real.HolderConjugate.two_two
      (aemeasurable_const : AEMeasurable (fun _ : ℝ ↦ (1 : ℝ≥0∞)) μa) hω
    simp only [μa, Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Ioc, one_div] at h2
    have h12 := ENNReal.rpow_le_rpow (h1.trans h2) (by positivity : (0 : ℝ) ≤ 2)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_one] at h12
  have hlint : ∫⁻ ω, ‖∫ u in a..b, g u ω‖ₑ ^ (2 : ℝ) ∂P ≤
      ENNReal.ofReal (b - a) ^ (2 : ℝ) * ENNReal.ofReal M ^ (2 : ℝ) := by
    calc ∫⁻ ω, ‖∫ u in a..b, g u ω‖ₑ ^ (2 : ℝ) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (b - a) * ∫⁻ u, ‖g u ω‖ₑ ^ (2 : ℝ) ∂μa ∂P :=
            lintegral_mono_ae hcs
      _ = ENNReal.ofReal (b - a) * ∫⁻ ω, ∫⁻ u, ‖g u ω‖ₑ ^ (2 : ℝ) ∂μa ∂P :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (b - a) * ∫⁻ u, ∫⁻ ω, ‖g u ω‖ₑ ^ (2 : ℝ) ∂P ∂μa := by
            congr 1; exact (lintegral_lintegral_swap (hg_prod.aemeasurable.eNorm.pow_const 2)).symm
      _ ≤ ENNReal.ofReal (b - a) * ∫⁻ _ : ℝ, ENNReal.ofReal M ^ (2 : ℝ) ∂μa := by
            refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) zero_le
            filter_upwards [ae_restrict_mem measurableSet_Ioc, hg_u_asm] with u hu hu_asm
            have hle := hg_bound u hu
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.coe_ne_top hu_asm,
              ENNReal.toReal_ofNat, one_div] at hle
            have hp := ENNReal.rpow_le_rpow hle (by positivity : (0 : ℝ) ≤ 2)
            rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one] at hp
      _ = ENNReal.ofReal (b - a) ^ (2 : ℝ) * ENNReal.ofReal M ^ (2 : ℝ) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
            simp only [ENNReal.rpow_two]; ring
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.coe_ne_top hg_int_asm,
    ENNReal.toReal_ofNat, one_div]
  calc (∫⁻ ω, ‖∫ u in a..b, g u ω‖ₑ ^ (2 : ℝ) ∂P) ^ (2 : ℝ)⁻¹
      ≤ (ENNReal.ofReal (b - a) ^ (2 : ℝ) * ENNReal.ofReal M ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow hlint (by positivity)
    _ = ENNReal.ofReal (b - a) * ENNReal.ofReal M := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_one]
    _ = ENNReal.ofReal (M * (b - a)) := by rw [mul_comm, ← ENNReal.ofReal_mul hM]

end PrivateHelpers

/-! ### 3. Piecewise-Linear Terminal Curve `ε`-Approximation (`lem:epsilon`) -/

section EpsilonApproximation

/-- Piecewise-linear terminal curve on `[T_F, T_F + \Theta]` switching on `[T_F, T_F + \delta]`
from `q` at `T_F` to `p` on `[T_F + \delta, T_F + \Theta]`. -/
def piecewiseTerminalCurve (p q : Polynomial ℝ) (TF δ t x : ℝ) : ℝ :=
  let w : ℝ := min 1 (max 0 ((t - TF) / δ))
  (1 - w) * q.eval x + w * p.eval x

/-- Function-level unfolding of `piecewiseTerminalCurve`. -/
lemma piecewiseTerminalCurve_def (p q : Polynomial ℝ) (TF δ : ℝ) :
    piecewiseTerminalCurve p q TF δ = fun t x ↦
      let w : ℝ := min 1 (max 0 ((t - TF) / δ))
      (1 - w) * q.eval x + w * p.eval x := by rfl

/-- Pointwise evaluation of `piecewiseTerminalCurve`. -/
@[simp, grind =]
lemma piecewiseTerminalCurve_apply (p q : Polynomial ℝ) (TF δ t x : ℝ) :
    piecewiseTerminalCurve p q TF δ t x =
      (1 - min 1 (max 0 ((t - TF) / δ))) * q.eval x +
        min 1 (max 0 ((t - TF) / δ)) * p.eval x := by rfl

/-- At `t = T_F`, `piecewiseTerminalCurve` evaluates to `q`. -/
lemma piecewiseTerminalCurve_left (p q : Polynomial ℝ) (TF δ x : ℝ) :
    piecewiseTerminalCurve p q TF δ TF x = q.eval x := by simp [piecewiseTerminalCurve_apply]

/-- For `t ≥ T_F + \delta` (`\delta > 0`), `piecewiseTerminalCurve` evaluates to `p`. -/
lemma piecewiseTerminalCurve_right (p q : Polynomial ℝ) {TF δ t : ℝ} (hδ : 0 < δ)
    (ht : TF + δ ≤ t) (x : ℝ) : piecewiseTerminalCurve p q TF δ t x = p.eval x := by
  rw [piecewiseTerminalCurve_apply, min_eq_left (le_max_of_le_right ((one_le_div hδ).mpr
    (by linarith)))]; ring

/-- On `(T_F, T_F + \delta)`, `piecewiseTerminalCurve` equals the Appendix B.1 interpolation. -/
lemma piecewiseTerminalCurve_mid (p q : Polynomial ℝ) {TF δ t : ℝ} (hδ : 0 < δ)
    (ht₁ : TF ≤ t) (ht₂ : t ≤ TF + δ) (x : ℝ) :
    piecewiseTerminalCurve p q TF δ t x =
      ((TF + δ - t) / δ) * q.eval x + ((t - TF) / δ) * p.eval x := by
  rw [piecewiseTerminalCurve_apply, max_eq_right (div_nonneg (sub_nonneg.mpr ht₁) hδ.le),
    min_eq_right ((div_le_one hδ).mpr (by linarith)),
    show 1 - (t - TF) / δ = (TF + δ - t) / δ by field_simp [hδ.ne']; ring]

/-- `piecewiseTerminalCurve` satisfies Conditions (i) and (ii) of `IsConsistentTerminalCurve`. -/
theorem piecewiseTerminalCurve_conds_i_ii {Q : ℝ → ℝ → Kernel ℝ ℝ}
    {Θ TF δ : ℝ} (hΘ : 0 < Θ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ Θ) {μ σ : ℝ → ℝ → ℝ}
    (p q : Polynomial ℝ) (hq_rel : ∀ x : ℝ, q.eval x =
      horizonExpectation Q (fun _ y ↦ p.eval y) Θ TF x - Θ * (2 * x * μ TF x + σ TF x ^ 2)) :
    0 < Θ ∧ (∀ t ∈ Icc TF (TF + Θ), ContDiff ℝ (⊤ : ℕ∞) (piecewiseTerminalCurve p q TF δ t)) ∧
    ContinuousOn (Function.uncurry (piecewiseTerminalCurve p q TF δ)) (Icc TF (TF + Θ) ×ˢ univ) ∧
    (∀ x : ℝ, HasVDVBackwardRelation Q Θ μ σ (piecewiseTerminalCurve p q TF δ) TF x) := by
  refine ⟨hΘ, fun t _ ↦ ?_, ?_, fun x ↦ ?_⟩
  · rw [show piecewiseTerminalCurve p q TF δ t = fun x ↦
        (1 - min 1 (max 0 ((t - TF) / δ))) * q.eval x +
          min 1 (max 0 ((t - TF) / δ)) * p.eval x from
      funext (piecewiseTerminalCurve_apply p q TF δ t)]
    exact (contDiff_const.mul (polynomial_contDiff q)).add
      (contDiff_const.mul (polynomial_contDiff p))
  · have hcont : Continuous (Function.uncurry (piecewiseTerminalCurve p q TF δ)) := by
      rw [show Function.uncurry (piecewiseTerminalCurve p q TF δ) = fun z : ℝ × ℝ ↦
          (1 - min 1 (max 0 ((z.1 - TF) / δ))) * q.eval z.2 +
            min 1 (max 0 ((z.1 - TF) / δ)) * p.eval z.2 from
        funext fun ⟨t, x⟩ ↦ piecewiseTerminalCurve_apply p q TF δ t x]
      have hw : Continuous fun z : ℝ × ℝ ↦ min 1 (max 0 ((z.1 - TF) / δ)) :=
        continuous_const.min (continuous_const.max
          ((continuous_fst.sub continuous_const).div_const δ))
      exact ((continuous_const.sub hw).mul (q.continuous.comp continuous_snd)).add
        (hw.mul (p.continuous.comp continuous_snd))
    exact hcont.continuousOn
  · rw [hasVDVBackwardRelation_iff, piecewiseTerminalCurve_left, hq_rel x,
      horizonExpectation_apply, horizonExpectation_apply,
      show piecewiseTerminalCurve p q TF δ (TF + Θ) = p.eval from
        funext (piecewiseTerminalCurve_right p q hδ_pos (by linarith))]

/-- For a polynomial Markov semigroup of degree `m ≥ 2` with polynomial diffusion coefficients,
the backward response `q` at `T_F` for any `p ∈ \mathcal{P}_m` is itself a polynomial in
`\mathcal{P}_m` (`app:proof_epsilon`, lines 894 and 907). -/
theorem exists_backward_poly_of_isPolynomialSemigroup {Q : ℝ → ℝ → Kernel ℝ ℝ}
    {t₀ TF Θ : ℝ} {m : ℕ} (hm : 2 ≤ m) (ht₀ : t₀ ≤ TF) (hΘ : 0 < Θ)
    (hpoly : IsPolynomialSemigroup Q t₀ m) {m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ} {μ σ : ℝ → ℝ → ℝ}
    (hcoeff : IsPolynomialDiffusionCoeffs m₀ m₁ a₀ a₁ a₂ μ σ)
    {p : Polynomial ℝ} (hp : p ∈ Polynomial.degreeLE ℝ (m : WithBot ℕ)) :
    ∃ q ∈ Polynomial.degreeLE ℝ (m : WithBot ℕ), ∀ x : ℝ, q.eval x =
      horizonExpectation Q (fun _ y ↦ p.eval y) Θ TF x - Θ * (2 * x * μ TF x + σ TF x ^ 2) := by
  have hp_deg : p.natDegree ≤ m :=
    Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp)
  obtain ⟨r, hr_deg, hr_eq⟩ := (isPolynomialSemigroup_iff.mp hpoly) TF (TF + Θ) ht₀
    (by linarith) m le_rfl p hp_deg
  let g : Polynomial ℝ :=
    Polynomial.C (Θ * a₀ TF) + Polynomial.C (Θ * (2 * m₀ TF + a₁ TF)) * Polynomial.X +
      Polynomial.C (Θ * (2 * m₁ TF + a₂ TF)) * Polynomial.X ^ 2
  have hg_deg : g.natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C _).le.trans
        (by omega)) (Polynomial.natDegree_mul_le.trans
          (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega))))
      (Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_pow_le _)))
  refine ⟨r - g, Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_natDegree.trans
    (WithBot.coe_le_coe.mpr ((Polynomial.natDegree_sub_le r g).trans
      (max_le hr_deg (hg_deg.trans hm))))), fun x ↦ ?_⟩
  obtain ⟨hμ, hσ⟩ := isPolynomialDiffusionCoeffs_iff.mp hcoeff
  rw [Polynomial.eval_sub, ← hr_eq x, horizonExpectation_apply, hμ TF x, hσ TF x]
  simp only [g, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]; ring

/-- **Lemma `lem:epsilon` (Appendix B.1, lines 892–909)**: given `p` consistent at `T_F` and its
backward response `q`, `\delta = \min(\Theta, \varepsilon / (2(M + 1)))` yields `\psi` fulfilling
Conditions (i)–(ii) with
`‖\Theta X_{T_F}^2 - E[\int_{T_F}^{T_F+\Theta} \psi_u(X_u)\,du \mid \mathcal{F}_{T_F}]‖_2`
strictly below `\varepsilon`. -/
theorem lem_epsilon {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : ℝ → ℝ → Kernel ℝ ℝ} {Θ ε M : ℝ} (hΘ : 0 < Θ) (hε : 0 < ε) (hM : 0 ≤ M)
    {μ σ : ℝ → ℝ → ℝ} (p q : Polynomial ℝ) (X : ℝ≥0 → Ω → ℝ) (TF : ℝ≥0)
    (hq_rel : ∀ x : ℝ, q.eval x =
      horizonExpectation Q (fun _ y ↦ p.eval y) Θ (TF : ℝ) x -
        Θ * (2 * x * μ (TF : ℝ) x + σ (TF : ℝ) x ^ 2))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_sm : AEStronglyMeasurable (fun z : ℝ × Ω ↦ X z.1.toNNReal z.2)
      ((volume.restrict (Ioc (TF : ℝ) ((TF : ℝ) + Θ))).prod P))
    (hp_bdd : ∀ u ∈ Ioc (TF : ℝ) ((TF : ℝ) + Θ),
      eLpNorm (fun ω ↦ p.eval (X u.toNNReal ω)) 2 P ≤ ENNReal.ofReal M)
    (hq_bdd : ∀ u ∈ Ioc (TF : ℝ) ((TF : ℝ) + Θ),
      eLpNorm (fun ω ↦ q.eval (X u.toNNReal ω)) 2 P ≤ ENNReal.ofReal M)
    (hcons : (fun ω ↦ Θ * X TF ω ^ 2) =ᵐ[P]
      P[fun ω' ↦ ∫ u in (TF : ℝ)..((TF : ℝ) + Θ), p.eval (X u.toNNReal ω') | ℱ TF]) :
    let δ : ℝ := min Θ (ε / (2 * (M + 1)))
    let ψ : ℝ → ℝ → ℝ := piecewiseTerminalCurve p q (TF : ℝ) δ
    0 < δ ∧ δ ≤ Θ ∧ (∀ t ∈ Icc (TF : ℝ) ((TF : ℝ) + Θ), ContDiff ℝ (⊤ : ℕ∞) (ψ t)) ∧
    ContinuousOn (Function.uncurry ψ) (Icc (TF : ℝ) ((TF : ℝ) + Θ) ×ˢ univ) ∧
    (∀ x : ℝ, HasVDVBackwardRelation Q Θ μ σ ψ (TF : ℝ) x) ∧
    eLpNorm (fun ω ↦ Θ * X TF ω ^ 2 -
      P[fun ω' ↦ ∫ u in (TF : ℝ)..((TF : ℝ) + Θ), ψ u (X u.toNNReal ω') | ℱ TF] ω) 2 P <
      ENNReal.ofReal ε := by
  intro δ ψ
  have hδ_pos : 0 < δ := lt_min hΘ (div_pos hε (by positivity))
  have hδ_le : δ ≤ Θ := min_le_left _ _
  obtain ⟨_, hcd, hcont_on, hrel⟩ :=
    piecewiseTerminalCurve_conds_i_ii hΘ hδ_pos hδ_le p q hq_rel
  refine ⟨hδ_pos, hδ_le, hcd, hcont_on, hrel, ?_⟩
  let Ip : Ω → ℝ := fun ω' ↦ ∫ u in (TF : ℝ)..((TF : ℝ) + Θ), p.eval (X u.toNNReal ω')
  let Iψ : Ω → ℝ := fun ω' ↦ ∫ u in (TF : ℝ)..((TF : ℝ) + Θ), ψ u (X u.toNNReal ω')
  let g : ℝ → Ω → ℝ := fun u ω' ↦ p.eval (X u.toNNReal ω') - ψ u (X u.toNNReal ω')
  have hp_pm : AEStronglyMeasurable (fun z : ℝ × Ω ↦ p.eval (X z.1.toNNReal z.2))
      ((volume.restrict (Ioc (TF : ℝ) ((TF : ℝ) + Θ))).prod P) :=
    p.continuous.comp_aestronglyMeasurable hX_sm
  have hq_pm : AEStronglyMeasurable (fun z : ℝ × Ω ↦ q.eval (X z.1.toNNReal z.2))
      ((volume.restrict (Ioc (TF : ℝ) ((TF : ℝ) + Θ))).prod P) :=
    q.continuous.comp_aestronglyMeasurable hX_sm
  have hw_c : Continuous fun u : ℝ ↦ min 1 (max 0 ((u - (TF : ℝ)) / δ)) :=
    continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const δ))
  have hw_pm : AEStronglyMeasurable (fun z : ℝ × Ω ↦ min 1 (max 0 ((z.1 - (TF : ℝ)) / δ)))
      ((volume.restrict (Ioc (TF : ℝ) ((TF : ℝ) + Θ))).prod P) :=
    (hw_c.measurable.comp measurable_fst).aestronglyMeasurable
  have hψ_pm : AEStronglyMeasurable (fun z : ℝ × Ω ↦ ψ z.1 (X z.1.toNNReal z.2))
      ((volume.restrict (Ioc (TF : ℝ) ((TF : ℝ) + Θ))).prod P) := by
    rw [show (fun z : ℝ × Ω ↦ ψ z.1 (X z.1.toNNReal z.2)) =
        ((fun _ ↦ (1 : ℝ)) - fun z : ℝ × Ω ↦ min 1 (max 0 ((z.1 - (TF : ℝ)) / δ))) *
          (fun z : ℝ × Ω ↦ q.eval (X z.1.toNNReal z.2)) +
        (fun z : ℝ × Ω ↦ min 1 (max 0 ((z.1 - (TF : ℝ)) / δ))) *
          (fun z : ℝ × Ω ↦ p.eval (X z.1.toNNReal z.2)) from
      funext fun z ↦ piecewiseTerminalCurve_apply p q (TF : ℝ) δ z.1 (X z.1.toNNReal z.2)]
    exact ((aestronglyMeasurable_const.sub hw_pm).mul hq_pm).add (hw_pm.mul hp_pm)
  have hc_both : ∀ ω, Continuous (fun t ↦ X t ω) →
      Continuous (fun u : ℝ ↦ p.eval (X u.toNNReal ω)) ∧
      Continuous (fun u : ℝ ↦ ψ u (X u.toNNReal ω)) := fun ω hcX ↦ by
    have hp_c := p.continuous.comp (hcX.comp continuous_real_toNNReal)
    refine ⟨hp_c, ?_⟩
    rw [show (fun u : ℝ ↦ ψ u (X u.toNNReal ω)) = fun u ↦
        (1 - min 1 (max 0 ((u - (TF : ℝ)) / δ))) * q.eval (X u.toNNReal ω) +
          min 1 (max 0 ((u - (TF : ℝ)) / δ)) * p.eval (X u.toNNReal ω) from
      funext fun u ↦ piecewiseTerminalCurve_apply p q (TF : ℝ) δ u _]
    exact ((continuous_const.sub hw_c).mul
      (q.continuous.comp (hcX.comp continuous_real_toNNReal))).add (hw_c.mul hp_c)
  have hIp_norm : eLpNorm Ip 2 P ≤ ENNReal.ofReal (M * Θ) :=
    (eLpNorm_intervalIntegral_le (le_add_of_nonneg_right hΘ.le) hM hp_pm
      (hX_cont.mono fun ω hcX ↦ (hc_both ω hcX).1.measurable.eNorm.aemeasurable)
      hp_bdd).trans_eq (by rw [add_sub_cancel_left])
  have hIp_int : Integrable Ip P :=
    MemLp.integrable one_le_two (hIp_norm.trans_lt ENNReal.ofReal_lt_top)
  have hIp_Iψ :
      (fun ω' ↦ Ip ω' - Iψ ω') =ᵐ[P] fun ω' ↦ ∫ u in (TF : ℝ)..((TF : ℝ) + δ), g u ω' := by
    filter_upwards [hX_cont] with ω' hcX
    obtain ⟨hc_p, hc_ψ⟩ := hc_both ω' hcX
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc_p.intervalIntegrable (TF : ℝ) ((TF : ℝ) + δ))
      (hc_p.intervalIntegrable ((TF : ℝ) + δ) ((TF : ℝ) + Θ))
    have hsψ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc_ψ.intervalIntegrable (TF : ℝ) ((TF : ℝ) + δ))
      (hc_ψ.intervalIntegrable ((TF : ℝ) + δ) ((TF : ℝ) + Θ))
    have htail : ∫ u in ((TF : ℝ) + δ)..((TF : ℝ) + Θ), ψ u (X u.toNNReal ω') =
        ∫ u in ((TF : ℝ) + δ)..((TF : ℝ) + Θ), p.eval (X u.toNNReal ω') :=
      intervalIntegral.integral_congr fun u hu ↦
        piecewiseTerminalCurve_right p q hδ_pos
          (uIcc_of_le (by linarith : (TF : ℝ) + δ ≤ (TF : ℝ) + Θ) ▸ hu).1 _
    dsimp only [Ip, Iψ, g]
    rw [← hsp, ← hsψ, htail, add_sub_add_right_eq_sub, ← intervalIntegral.integral_sub (μ := volume)
      (hc_p.intervalIntegrable (TF : ℝ) ((TF : ℝ) + δ))
      (hc_ψ.intervalIntegrable (TF : ℝ) ((TF : ℝ) + δ))]
  have hg_bdd : ∀ u ∈ Ioc (TF : ℝ) ((TF : ℝ) + δ), eLpNorm (g u) 2 P ≤ ENNReal.ofReal (2 * M) :=
    fun u hu ↦ by
      have huΘ : u ∈ Ioc (TF : ℝ) ((TF : ℝ) + Θ) := ⟨hu.1, hu.2.trans (by linarith)⟩
      let w : ℝ := min 1 (max 0 ((u - (TF : ℝ)) / δ))
      have hw0 : 0 ≤ 1 - w := sub_nonneg.mpr (min_le_left _ _)
      have hw1 : 1 - w ≤ 1 := sub_le_self _ (le_min zero_le_one (le_max_left _ _))
      have hg_eq : g u = (1 - w) • fun ω ↦ p.eval (X u.toNNReal ω) - q.eval (X u.toNNReal ω) :=
        funext fun ω ↦ by
          simp only [g, ψ, piecewiseTerminalCurve_apply, Pi.smul_apply, smul_eq_mul, w]; ring
      rw [hg_eq, eLpNorm_const_smul]
      calc ‖1 - w‖ₑ * eLpNorm (fun ω ↦ p.eval (X u.toNNReal ω) - q.eval (X u.toNNReal ω)) 2 P
          ≤ 1 * (eLpNorm (fun ω ↦ p.eval (X u.toNNReal ω)) 2 P +
              eLpNorm (fun ω ↦ q.eval (X u.toNNReal ω)) 2 P) := by
            refine mul_le_mul' ?_ (eLpNorm_sub_le one_le_two)
            rw [Real.eNorm_eq_ofReal hw0]; exact ENNReal.ofReal_le_one.mpr hw1
        _ ≤ 1 * (ENNReal.ofReal M + ENNReal.ofReal M) :=
            mul_le_mul_of_nonneg_left (add_le_add (hp_bdd u huΘ) (hq_bdd u huΘ)) zero_le
        _ = ENNReal.ofReal (2 * M) := by rw [one_mul, ← ENNReal.ofReal_add hM hM, two_mul]
  have hdiff_norm : eLpNorm (Ip - Iψ) 2 P ≤ ENNReal.ofReal (2 * M * δ) := by
    change eLpNorm (fun ω' ↦ Ip ω' - Iψ ω') 2 P ≤ ENNReal.ofReal (2 * M * δ)
    rw [eLpNorm_congr_ae hIp_Iψ]
    exact (eLpNorm_intervalIntegral_le (le_add_of_nonneg_right hδ_pos.le) (by positivity)
      ((hp_pm.sub hψ_pm).mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Ioc_subset_Ioc_right (by linarith)) le_rfl) le_rfl))
      (hX_cont.mono fun ω hcX ↦
        ((hc_both ω hcX).1.sub (hc_both ω hcX).2).measurable.eNorm.aemeasurable)
      hg_bdd).trans_eq (by rw [add_sub_cancel_left])
  have hIψ_int : Integrable Iψ P := by
    rw [show Iψ = Ip - (Ip - Iψ) from funext fun _ ↦ by simp]
    exact hIp_int.sub (MemLp.integrable one_le_two (hdiff_norm.trans_lt ENNReal.ofReal_lt_top))
  have hsub_ae : (fun ω ↦ Θ * X TF ω ^ 2 - P[Iψ | ℱ TF] ω) =ᵐ[P] P[Ip - Iψ | ℱ TF] := by
    filter_upwards [hcons, condExp_sub hIp_int hIψ_int (ℱ TF)] with ω h1 h2
    have h2' : P[Ip - Iψ | ℱ TF] ω = P[Ip | ℱ TF] ω - P[Iψ | ℱ TF] ω := h2
    rw [h2', ← h1]
  have hlt : 2 * M * δ < ε := by
    have hmul : 2 * M * δ ≤ 2 * M * (ε / (2 * (M + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have hlt2 : 2 * M * (ε / (2 * (M + 1))) < ε := by
      rw [show 2 * M * (ε / (2 * (M + 1))) = (M / (M + 1)) * ε by field_simp]
      exact mul_lt_of_lt_one_left hε ((div_lt_one (by linarith)).mpr (by linarith))
    exact hmul.trans_lt hlt2
  calc eLpNorm (fun ω ↦ Θ * X TF ω ^ 2 - P[Iψ | ℱ TF] ω) 2 P
      = eLpNorm (P[Ip - Iψ | ℱ TF]) 2 P := eLpNorm_congr_ae hsub_ae
    _ ≤ eLpNorm (Ip - Iψ) 2 P := eLpNorm_condExp_le_eLpNorm (Ip - Iψ) one_le_two
    _ ≤ ENNReal.ofReal (2 * M * δ) := hdiff_norm
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hlt

end EpsilonApproximation

/-! ### 4. Brennan–Schwartz Dynamics (`ex:brennan-schwartz`) -/

section BrennanSchwartz

/-- First-moment constant term `b(\tau; 0, 1) = \theta(1 - e^{-k\tau})`. -/
def brennanSchwartzB01 (θ k τ : ℝ) : ℝ := θ * (1 - Real.exp (-k * τ))

/-- Function-level unfolding of `brennanSchwartzB01`. -/
lemma brennanSchwartzB01_def (θ k : ℝ) :
    brennanSchwartzB01 θ k = fun τ ↦ θ * (1 - Real.exp (-k * τ)) := by rfl

/-- Pointwise evaluation of `brennanSchwartzB01`. -/
@[simp, grind =] lemma brennanSchwartzB01_apply (θ k τ : ℝ) :
    brennanSchwartzB01 θ k τ = θ * (1 - Real.exp (-k * τ)) := by rfl

/-- First-moment linear coefficient `b(\tau; 1, 1) = e^{-k\tau}`. -/
def brennanSchwartzB11 (k τ : ℝ) : ℝ := Real.exp (-k * τ)

/-- Function-level unfolding of `brennanSchwartzB11`. -/
lemma brennanSchwartzB11_def (k : ℝ) : brennanSchwartzB11 k = fun τ ↦ Real.exp (-k * τ) := by rfl

/-- Pointwise evaluation of `brennanSchwartzB11`. -/
@[simp, grind =] lemma brennanSchwartzB11_apply (k τ : ℝ) :
    brennanSchwartzB11 k τ = Real.exp (-k * τ) := by rfl

/-- Second-moment quadratic coefficient `b(\tau; 2, 2) = e^{-(2k - \sigma^2)\tau}`. -/
def brennanSchwartzB22 (k σ τ : ℝ) : ℝ := Real.exp (-(2 * k - σ ^ 2) * τ)

/-- Function-level unfolding of `brennanSchwartzB22`. -/
lemma brennanSchwartzB22_def (k σ : ℝ) :
    brennanSchwartzB22 k σ = fun τ ↦ Real.exp (-(2 * k - σ ^ 2) * τ) := by rfl

/-- Pointwise evaluation of `brennanSchwartzB22`. -/
@[simp, grind =] lemma brennanSchwartzB22_apply (k σ τ : ℝ) :
    brennanSchwartzB22 k σ τ = Real.exp (-(2 * k - σ ^ 2) * τ) := by rfl

/-- Second-moment linear coefficient
`b(\tau; 1, 2) = \frac{2k\theta}{k - \sigma^2}(e^{-k\tau} - e^{-(2k - \sigma^2)\tau})`. -/
def brennanSchwartzB12 (θ k σ τ : ℝ) : ℝ :=
  (2 * k * θ / (k - σ ^ 2)) * (Real.exp (-k * τ) - Real.exp (-(2 * k - σ ^ 2) * τ))

/-- Function-level unfolding of `brennanSchwartzB12`. -/
lemma brennanSchwartzB12_def (θ k σ : ℝ) : brennanSchwartzB12 θ k σ = fun τ ↦
    (2 * k * θ / (k - σ ^ 2)) * (Real.exp (-k * τ) - Real.exp (-(2 * k - σ ^ 2) * τ)) := by rfl

/-- Pointwise evaluation of `brennanSchwartzB12`. -/
@[simp, grind =] lemma brennanSchwartzB12_apply (θ k σ τ : ℝ) : brennanSchwartzB12 θ k σ τ =
    (2 * k * θ / (k - σ ^ 2)) * (Real.exp (-k * τ) - Real.exp (-(2 * k - σ ^ 2) * τ)) := by rfl

/-- Second-moment constant coefficient `b(\tau; 0, 2)` (`main_after_refactor.tex`, line 517). -/
def brennanSchwartzB02 (θ k σ τ : ℝ) : ℝ :=
  θ ^ 2 * (2 * k / (2 * k - σ ^ 2) - (2 * k / (k - σ ^ 2)) * Real.exp (-k * τ) +
    (2 * k ^ 2 / ((k - σ ^ 2) * (2 * k - σ ^ 2))) * Real.exp (-(2 * k - σ ^ 2) * τ))

/-- Function-level unfolding of `brennanSchwartzB02`. -/
lemma brennanSchwartzB02_def (θ k σ : ℝ) : brennanSchwartzB02 θ k σ = fun τ ↦
    θ ^ 2 * (2 * k / (2 * k - σ ^ 2) - (2 * k / (k - σ ^ 2)) * Real.exp (-k * τ) +
      (2 * k ^ 2 / ((k - σ ^ 2) * (2 * k - σ ^ 2))) * Real.exp (-(2 * k - σ ^ 2) * τ)) := by rfl

/-- Pointwise evaluation of `brennanSchwartzB02`. -/
@[simp, grind =] lemma brennanSchwartzB02_apply (θ k σ τ : ℝ) : brennanSchwartzB02 θ k σ τ =
    θ ^ 2 * (2 * k / (2 * k - σ ^ 2) - (2 * k / (k - σ ^ 2)) * Real.exp (-k * τ) +
      (2 * k ^ 2 / ((k - σ ^ 2) * (2 * k - σ ^ 2))) * Real.exp (-(2 * k - σ ^ 2) * τ)) := by rfl

/-- **Brennan–Schwartz conditional first and second moments** (`ex:brennan-schwartz`, L511–518):
derived from Itô's formula (`isItoProcess_condExp_moment`) and state-transition uniqueness
(`polyMomentMatrixODE_eq_polyTransitionMatrix`) for
`dX_t = k(\theta - X_t)\,dt + \sigma X_t\,dW_t` (`k \ne \sigma^2`, `2k \ne \sigma^2`). -/
theorem brennanSchwartz_condExp_moments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    {k θ σ : ℝ} (hk_s : k ≠ σ ^ 2) (h2k_s : 2 * k ≠ σ ^ 2)
    (hX : IsItoProcess ℱ W P X (fun s ω ↦ k * (θ - X s ω)) (fun s ω ↦ σ * X s ω))
    (hB1 : BrownianIntegrable ℱ P (fun s ω ↦ σ * X s ω))
    (hB2 : BrownianIntegrable ℱ P (fun s ω ↦ 2 * X s ω * (σ * X s ω)))
    {t u : ℝ≥0} (htu : t ≤ u) (hX_int : ∀ s ∈ Icc t u, Integrable (X s) P)
    (hX2_int : ∀ s ∈ Icc t u, Integrable (fun ω ↦ X s ω ^ 2) P)
    (hX_prod : Integrable (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2)
      ((volume.restrict (Ioc (t : ℝ) (u : ℝ))).prod P))
    (hX2_prod : Integrable (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2 ^ 2)
      ((volume.restrict (Ioc (t : ℝ) (u : ℝ))).prod P)) :
    (P[X u | ℱ t] =ᵐ[P] fun ω ↦
      brennanSchwartzB11 k ((u : ℝ) - t) * X t ω + brennanSchwartzB01 θ k ((u : ℝ) - t)) ∧
    (P[fun ω ↦ X u ω ^ 2 | ℱ t] =ᵐ[P] fun ω ↦
      brennanSchwartzB22 k σ ((u : ℝ) - t) * X t ω ^ 2 +
        brennanSchwartzB12 θ k σ ((u : ℝ) - t) * X t ω +
        brennanSchwartzB02 θ k σ ((u : ℝ) - t)) := by
  let Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun r ↦ Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => brennanSchwartzB01 θ k (r - t)
    | 0, 2 => brennanSchwartzB02 θ k σ (r - t)
    | 1, 1 => brennanSchwartzB11 k (r - t)
    | 1, 2 => brennanSchwartzB12 θ k σ (r - t)
    | 2, 2 => brennanSchwartzB22 k σ (r - t)
    | _, _ => 0
  have hks : k - σ ^ 2 ≠ 0 := sub_ne_zero.mpr hk_s
  have h2ks : 2 * k - σ ^ 2 ≠ 0 := sub_ne_zero.mpr h2k_s
  have hcoeff : IsPolynomialDiffusionCoeffs (fun _ ↦ k * θ) (fun _ ↦ -k) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ σ ^ 2) (fun _ x ↦ k * (θ - x)) (fun _ x ↦ σ * x) :=
    isPolynomialDiffusionCoeffs_iff.mpr ⟨fun _ _ ↦ by ring, fun _ _ ↦ by ring⟩
  have hΦ_init : Φ t = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> first
      | (simp [Φ]; done)
      | (change brennanSchwartzB02 θ k σ ((t : ℝ) - (t : ℝ)) = 0
         simp only [sub_self, brennanSchwartzB02_apply, mul_zero, Real.exp_zero, mul_one]
         field_simp [hks, h2ks]; ring)
  have hΦ_cont : ∀ i j : Fin 3, ContinuousOn (fun s ↦ Φ s i j) (Icc (t : ℝ) (u : ℝ)) := by
    intro i j; fin_cases i <;> fin_cases j <;>
      dsimp [Φ] <;> simp only [brennanSchwartzB01, brennanSchwartzB11, brennanSchwartzB02,
        brennanSchwartzB12, brennanSchwartzB22] <;>
      first | exact continuousOn_const | fun_prop
  have hΦ_ode : ∀ s ∈ Ioo (t : ℝ) (u : ℝ), ∀ i j : Fin 3,
      HasDerivAt (fun r ↦ Φ r i j) ((Φ s * polyGeneratorMatrix (fun _ ↦ k * θ) (fun _ ↦ -k)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ σ ^ 2) s) i j) s := by
    intro s _ i j
    have he1 : HasDerivAt (fun r ↦ Real.exp (-k * (r - t)))
        ((-k) * Real.exp (-k * (s - t))) s := by
      convert (((hasDerivAt_id' s).sub_const (t : ℝ)).const_mul (-k)).exp using 1; ring
    have he2 : HasDerivAt (fun r ↦ Real.exp (-(2 * k - σ ^ 2) * (r - t)))
        ((-(2 * k - σ ^ 2)) * Real.exp (-(2 * k - σ ^ 2) * (s - t))) s := by
      convert (((hasDerivAt_id' s).sub_const (t : ℝ)).const_mul (-(2 * k - σ ^ 2))).exp using 1
      ring
    have hd01 : HasDerivAt (fun r ↦ brennanSchwartzB01 θ k (r - t))
        (k * θ + brennanSchwartzB01 θ k (s - t) * (-k)) s := by
      simp_rw [brennanSchwartzB01_apply]
      convert (he1.const_sub 1).const_mul θ using 1; ring
    have hd11 : HasDerivAt (fun r ↦ brennanSchwartzB11 k (r - t))
        (brennanSchwartzB11 k (s - t) * (-k)) s := by
      simp_rw [brennanSchwartzB11_apply]; convert he1 using 1; ring
    have hd22 : HasDerivAt (fun r ↦ brennanSchwartzB22 k σ (r - t))
        (brennanSchwartzB22 k σ (s - t) * (2 * -k + σ ^ 2)) s := by
      simp_rw [brennanSchwartzB22_apply]; convert he2 using 1; ring
    have hd12 : HasDerivAt (fun r ↦ brennanSchwartzB12 θ k σ (r - t))
        (brennanSchwartzB11 k (s - t) * (2 * (k * θ)) +
          brennanSchwartzB12 θ k σ (s - t) * (2 * -k + σ ^ 2)) s := by
      simp_rw [brennanSchwartzB12_apply, brennanSchwartzB11_apply]
      convert (he1.sub he2).const_mul (2 * k * θ / (k - σ ^ 2)) using 1
      field_simp [hks]; ring
    have hd02 : HasDerivAt (fun r ↦ brennanSchwartzB02 θ k σ (r - t))
        (brennanSchwartzB01 θ k (s - t) * (2 * (k * θ)) +
          brennanSchwartzB02 θ k σ (s - t) * (2 * -k + σ ^ 2)) s := by
      simp_rw [brennanSchwartzB02_apply, brennanSchwartzB01_apply]
      convert ((((he1.const_mul (2 * k / (k - σ ^ 2))).const_sub
        (2 * k / (2 * k - σ ^ 2))).add (he2.const_mul
        (2 * k ^ 2 / ((k - σ ^ 2) * (2 * k - σ ^ 2))))).const_mul (θ ^ 2)) using 1
      have h2ks' : k * 2 - σ ^ 2 ≠ 0 := by rwa [mul_comm]
      field_simp [hks, h2ks, h2ks']; ring
    fin_cases i <;> fin_cases j <;>
      simp only [Φ, Matrix.mul_apply, Fin.sum_univ_three, polyGeneratorMatrix_apply,
        Matrix.of_apply]
    · simpa using hasDerivAt_const s (1 : ℝ)
    · simpa using hd01
    · simpa using hd02
    · simpa using hasDerivAt_const s (0 : ℝ)
    · simpa using hd11
    · simpa using hd12
    · simpa using hasDerivAt_const s (0 : ℝ)
    · simpa using hasDerivAt_const s (0 : ℝ)
    · simpa using hd22
  have hΦ_eq := polyMomentMatrixODE_eq_polyTransitionMatrix (NNReal.coe_le_coe.mpr htu)
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    hΦ_init hΦ_cont hΦ_ode u ⟨NNReal.coe_le_coe.mpr htu, le_rfl⟩
  have hmom := isItoProcess_condExp_moment hX hcoeff htu continuousOn_const
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const hB1 hB2 hX_int
    hX2_int hX_prod hX2_prod htu le_rfl
  rw [← hΦ_eq] at hmom
  exact ⟨hmom.1.mono fun ω hω ↦ by simpa [Φ, add_comm] using hω,
    hmom.2.mono fun ω hω ↦ by simpa [Φ, add_comm, add_left_comm, add_assoc] using hω⟩

/-- **Brennan–Schwartz `3 × 3` consistency system** (`ex:brennan-schwartz`, lines 520–533):
explicit quadratic polynomial `p(x) = a₀ + a₁ x + a₂ x^2` solving the `3 × 3` system and
establishing `IsConsistentVDV ℱ P t₀ \Theta X (fun _ x ↦ p.eval x)`. -/
theorem brennanSchwartz_consistent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    {k θ σ Θ : ℝ} (hk_s : k ≠ σ ^ 2) (h2k_s : 2 * k ≠ σ ^ 2) (hΘ : 0 < Θ)
    (hX : IsItoProcess ℱ W P X (fun s ω ↦ k * (θ - X s ω)) (fun s ω ↦ σ * X s ω))
    (hB1 : BrownianIntegrable ℱ P (fun s ω ↦ σ * X s ω))
    (hB2 : BrownianIntegrable ℱ P (fun s ω ↦ 2 * X s ω * (σ * X s ω)))
    (hX_int : ∀ s : ℝ≥0, Integrable (X s) P) (hX2_int : ∀ s : ℝ≥0, Integrable (fun ω ↦ X s ω ^ 2) P)
    (hX_prod : ∀ t : ℝ≥0, Integrable (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2)
      ((volume.restrict (Ioc (t : ℝ) ((t : ℝ) + Θ))).prod P))
    (hX2_prod : ∀ t : ℝ≥0, Integrable (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2 ^ 2)
      ((volume.restrict (Ioc (t : ℝ) ((t : ℝ) + Θ))).prod P)) (t₀ : ℝ≥0) :
    let b01 : ℝ := ∫ τ in (0 : ℝ)..Θ, brennanSchwartzB01 θ k τ
    let b11 : ℝ := ∫ τ in (0 : ℝ)..Θ, brennanSchwartzB11 k τ
    let b02 : ℝ := ∫ τ in (0 : ℝ)..Θ, brennanSchwartzB02 θ k σ τ
    let b12 : ℝ := ∫ τ in (0 : ℝ)..Θ, brennanSchwartzB12 θ k σ τ
    let b22 : ℝ := ∫ τ in (0 : ℝ)..Θ, brennanSchwartzB22 k σ τ
    let a₂ : ℝ := Θ / b22
    let a₁ : ℝ := -(a₂ * b12) / b11
    let a₀ : ℝ := -(a₂ * b02 + a₁ * b01) / Θ
    let p : Polynomial ℝ :=
      Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2
    0 < b11 ∧ 0 < b22 ∧
    Θ = a₂ * b22 ∧ 0 = a₂ * b12 + a₁ * b11 ∧ 0 = a₂ * b02 + a₁ * b01 + a₀ * Θ ∧
    IsConsistentVDV ℱ P t₀ Θ X (fun _ x ↦ p.eval x) := by
  intro b01 b11 b02 b12 b22 a₂ a₁ a₀ p
  have hb11_pos : 0 < b11 := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Θ)
    (fun _ _ ↦ Real.exp_pos _) hΘ
  have hb22_pos : 0 < b22 := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Θ)
    (fun _ _ ↦ Real.exp_pos _) hΘ
  have hsys2 : Θ = a₂ * b22 := by dsimp [a₂]; field_simp [hb22_pos.ne']
  have hsys1 : 0 = a₂ * b12 + a₁ * b11 := by dsimp [a₁]; field_simp [hb11_pos.ne']; ring
  have hsys0 : 0 = a₂ * b02 + a₁ * b01 + a₀ * Θ := by dsimp [a₀]; field_simp [hΘ.ne']; ring
  refine ⟨hb11_pos, hb22_pos, hsys2, hsys1, hsys0, isConsistentVDV_iff.mpr ⟨hΘ, fun t _ ↦ ?_⟩⟩
  have := (hX.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  let b : ℝ → ℕ → ℕ → ℝ := fun u l m ↦ match l, m with
    | 0, 0 => 1
    | 0, 1 => brennanSchwartzB01 θ k (u - (t : ℝ))
    | 0, 2 => brennanSchwartzB02 θ k σ (u - (t : ℝ))
    | 1, 1 => brennanSchwartzB11 k (u - (t : ℝ))
    | 1, 2 => brennanSchwartzB12 θ k σ (u - (t : ℝ))
    | 2, 2 => brennanSchwartzB22 k σ (u - (t : ℝ))
    | _, _ => 0
  have hb_cont : ∀ l m : ℕ, l ≤ m → m ≤ 2 →
      ContinuousOn (fun u ↦ b u l m) (Icc (t : ℝ) ((t : ℝ) + Θ)) := fun l m _ _ ↦ by
    interval_cases m <;> interval_cases l <;>
      dsimp [b] <;> simp only [brennanSchwartzB01, brennanSchwartzB11, brennanSchwartzB02,
        brennanSchwartzB12, brennanSchwartzB22] <;> first | exact continuousOn_const | fun_prop
  have hshift : ∀ f : ℝ → ℝ,
      ∫ u in (t : ℝ)..((t : ℝ) + Θ), f (u - (t : ℝ)) = ∫ τ in (0 : ℝ)..Θ, f τ := fun f ↦ by
    simpa only [sub_self, add_sub_cancel_left] using
      intervalIntegral.integral_comp_sub_right f (t : ℝ) (a := (t : ℝ)) (b := (t : ℝ) + Θ)
  have hA01 : momentMatrix b t Θ 2 ⟨0, by decide⟩ ⟨1, by decide⟩ = b01 := by
    simp only [momentMatrix_apply, Nat.zero_le, ↓reduceIte, b]; exact hshift _
  have hA11 : momentMatrix b t Θ 2 ⟨1, by decide⟩ ⟨1, by decide⟩ = b11 := by
    simp only [momentMatrix_apply, le_refl, ↓reduceIte, b]; exact hshift _
  have hA02 : momentMatrix b t Θ 2 ⟨0, by decide⟩ ⟨2, by decide⟩ = b02 := by
    simp only [momentMatrix_apply, Nat.zero_le, ↓reduceIte, b]; exact hshift _
  have hA12 : momentMatrix b t Θ 2 ⟨1, by decide⟩ ⟨2, by decide⟩ = b12 := by
    simp only [momentMatrix_apply, Nat.one_le_ofNat, ↓reduceIte, b]; exact hshift _
  have hA22 : momentMatrix b t Θ 2 ⟨2, by decide⟩ ⟨2, by decide⟩ = b22 := by
    simp only [momentMatrix_apply, le_refl, ↓reduceIte, b]; exact hshift _
  have hXt_int : ∀ l ≤ 2, Integrable (fun ω ↦ X t ω ^ l) P := fun l _ ↦ by
    interval_cases l; · simp
    · simpa using hX_int t
    · exact hX2_int t
  have hXt_prod : ∀ m ≤ 2, Integrable (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2 ^ m)
      ((volume.restrict (Ioc (t : ℝ) ((t : ℝ) + Θ))).prod P) := fun m _ ↦ by
    interval_cases m; · simp
    · simpa using hX_prod t
    · exact hX2_prod t
  have hce : ∀ u ∈ Ioc (t : ℝ) ((t : ℝ) + Θ), ∀ m ≤ 2,
      P[fun ω ↦ X u.toNNReal ω ^ m | ℱ t] =ᵐ[P]
        fun ω ↦ ∑ l ∈ Finset.range (m + 1), b u l m * X t ω ^ l := fun u hu m _ ↦ by
    have htu := (Real.le_toNNReal_iff_coe_le (t.coe_nonneg.trans hu.1.le)).mpr hu.1.le
    have hcoe := Real.coe_toNNReal u (t.coe_nonneg.trans hu.1.le)
    have hu2 : (u.toNNReal : ℝ) ≤ (t : ℝ) + Θ := by linarith [hcoe, hu.2]
    interval_cases m
    · filter_upwards [EventuallyEq.of_eq (condExp_const (ℱ.le t) (1 : ℝ) (μ := P))] with ω h0
      simp [b, h0]
    · have h1 := (brennanSchwartz_condExp_moments hk_s h2k_s hX hB1 hB2 htu
        (fun s _ ↦ hX_int s) (fun s _ ↦ hX2_int s)
        ((hX_prod t).mono_measure (Measure.prod_mono
          (Measure.restrict_mono (Ioc_subset_Ioc_right hu2) le_rfl) le_rfl))
        ((hX2_prod t).mono_measure (Measure.prod_mono
          (Measure.restrict_mono (Ioc_subset_Ioc_right hu2) le_rfl) le_rfl))).1
      simp_rw [pow_one]
      filter_upwards [h1] with ω hω
      rw [hω]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, b, hcoe]; ring
    · have h2 := (brennanSchwartz_condExp_moments hk_s h2k_s hX hB1 hB2 htu
        (fun s _ ↦ hX_int s) (fun s _ ↦ hX2_int s)
        ((hX_prod t).mono_measure (Measure.prod_mono
          (Measure.restrict_mono (Ioc_subset_Ioc_right hu2) le_rfl) le_rfl))
        ((hX2_prod t).mono_measure (Measure.prod_mono
          (Measure.restrict_mono (Ioc_subset_Ioc_right hu2) le_rfl) le_rfl))).2
      filter_upwards [h2] with ω hω
      rw [hω]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, b, hcoe]; ring
  have hthm := polyLinearSystem_condExp X (m := 2) le_rfl rfl hΘ hb_cont (fun _ _ ↦ rfl)
    (fun _ _ ↦ Real.exp_pos _) (fun _ _ ↦ Real.exp_pos _)
    (hX.isStronglyPredictable_X.stronglyAdapted t) hXt_int hXt_prod hce
  have hp_eq : Polynomial.C (-(momentMatrix b t Θ 2 ⟨0, by decide⟩ ⟨2, by decide⟩ *
      (Θ / momentMatrix b t Θ 2 ⟨2, by decide⟩ ⟨2, by decide⟩) +
      momentMatrix b t Θ 2 ⟨0, by decide⟩ ⟨1, by decide⟩ *
      (-(momentMatrix b t Θ 2 ⟨1, by decide⟩ ⟨2, by decide⟩ *
      (Θ / momentMatrix b t Θ 2 ⟨2, by decide⟩ ⟨2, by decide⟩)) /
      momentMatrix b t Θ 2 ⟨1, by decide⟩ ⟨1, by decide⟩)) / Θ) +
    Polynomial.C (-(momentMatrix b t Θ 2 ⟨1, by decide⟩ ⟨2, by decide⟩ *
      (Θ / momentMatrix b t Θ 2 ⟨2, by decide⟩ ⟨2, by decide⟩)) /
      momentMatrix b t Θ 2 ⟨1, by decide⟩ ⟨1, by decide⟩) * Polynomial.X +
    Polynomial.C (Θ / momentMatrix b t Θ 2 ⟨2, by decide⟩ ⟨2, by decide⟩) * Polynomial.X ^ 2 =
      p := by
    rw [hA01, hA11, hA02, hA12, hA22]; dsimp only [p, a₀, a₁, a₂]; ring_nf
  dsimp only at hthm; rw [hp_eq] at hthm
  have hfav : forwardAvgVariance Θ (fun u ω' ↦ p.eval (X u ω')) t =
      Θ⁻¹ • (fun ω' ↦ ∫ u in (t : ℝ)..((t : ℝ) + Θ), p.eval (X u.toNNReal ω')) := by
    ext ω'; simp only [forwardAvgVariance_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfav]
  filter_upwards [condExp_smul (𝕜 := ℝ) Θ⁻¹
      (fun ω' ↦ ∫ u in (t : ℝ)..((t : ℝ) + Θ), p.eval (X u.toNNReal ω')) (ℱ t),
    hthm] with ω hsm hω
  rw [hsm, Pi.smul_apply, smul_eq_mul, ← hω]; field_simp [hΘ.ne']

end BrennanSchwartz


end Papers.arxiv_2608_01479

end
