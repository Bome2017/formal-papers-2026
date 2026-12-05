module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22742.BiasedInvariance
public import Papers.arxiv_2604_22742.CarberyWright1D
public import Papers.arxiv_2604_22742.CarberyWrightLoc
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Multilinear.Bonami
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Gaussian Carbery–Wright Inequality, Biased Invariance, and Hypercube Anti-Concentration

This module proves:

1. **Gaussian Carbery–Wright anti-concentration** (`carbery_wright_gaussian`): for any degree-`k`
   (`1 ≤ k`) multilinear polynomial `Q` on `ℝ^n` with `E[Q(G)^2] > 0` and any `α > 0`,
   `Pr[|Q(G)| ≤ α] ≤ cwGaussConst k * (α / √E[Q(G)^2])^(1 / k)`.
2. **Biased Invariance Principle** (`biased_invariance_principle`): combining
   `biased_regular_cdf_bounds` (`BiasedInvariance.lean`) with `carbery_wright_gaussian` yields
   `|Pr_{x ~ μ_p}[Q(x) ≤ u] - Pr_{G ~ N(0, I)}[Q(G) ≤ u]| ≤ C(λ, k) * ε^(1 / (3k + 1))`.
3. **Corollary B.2** (`hypercube_anticoncentration`, `s.ptfs-low-degree-concentration.tex:59-67`):
   for `ε`-regular degree-`k` multilinear `Q` with `Var(Q) = 1`, `p ∈ [λ, 1 - λ]`, `α > 0`,
   `Pr_{x ~ μ_p}[|Q(x) - u| ≤ α] ≤ C(λ, k) * (α^(1 / k) + ε^(1 / (3k + 1)))`.
-/

public section

open scoped BigOperators ENNReal Topology RealInnerProductSpace
open MeasureTheory ProbabilityTheory Cslib.BitString Set Filter

namespace Papers.arxiv_2604_22742

/-! ### Stage 4D: Gaussian Carbery–Wright Inequality via Localization + Prékopa–Leindler -/

/-- `gaussianPDF 0 1` is log-concave in the sense of `TauCeti.LogConcave`. -/
private theorem logConcave_gaussianPDF_std : TauCeti.LogConcave (gaussianPDF 0 1) := by
  have heq : gaussianPDF 0 1 =
      (fun _ : ℝ => ENNReal.ofReal (√(2 * Real.pi))⁻¹) *
        (fun x : ℝ => ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))) := by
    ext x
    simp only [Pi.mul_apply, gaussianPDF_def, gaussianPDFReal_def, NNReal.coe_one, mul_one,
      sub_zero, Real.norm_eq_abs, sq_abs]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; congr 1; congr 1; ring
  rw [heq]
  exact (TauCeti.logConcave_const _).mul
    (TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm (by norm_num))

/-- `gaussianReal 0 1` has the Prékopa–Leindler property at every weight `θ ∈ [0, 1]`. -/
private theorem hasPrekopaLeindler_gaussianReal_std {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (gaussianReal 0 1).HasPrekopaLeindler θ := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  exact (TauCeti.Real.hasPrekopaLeindler_volume hθ0 hθ1).withDensity hθ0 hθ1
    (measurable_gaussianPDF 0 1) logConcave_gaussianPDF_std

/-- Splitting `Measure.pi` on `Fin (m + 1)` into `(gaussianReal 0 1).prod (Measure.pi ...)` via
`Fin.cons`. -/
private theorem measurePreserving_finCons_gaussianReal (m : ℕ) :
    MeasurePreserving (fun p : ℝ × (Fin m → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2)
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m => gaussianReal 0 1))
      (Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1) := by
  have hmeas : Measurable (fun p : ℝ × (Fin m → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
    rw [measurable_pi_iff]
    intro i
    refine Fin.cases ?_ (fun r => ?_) i
    · simpa using measurable_fst
    · change Measurable ((fun f : Fin m → ℝ => f r) ∘ Prod.snd)
      exact (measurable_pi_apply r).comp measurable_snd
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq (μ := fun _ : Fin (m + 1) => gaussianReal 0 1) fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : ℝ × (Fin m → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) ⁻¹' Set.univ.pi s =
      s 0 ×ˢ Set.univ.pi (fun r : Fin m => s r.succ) := by
    ext ⟨t, y⟩
    simp only [mem_preimage, Set.mem_univ_pi, mem_prod]
    constructor
    · intro h; exact ⟨by simpa using h 0, fun r => by simpa using h r.succ⟩
    · rintro ⟨h0, hsuc⟩ i; refine Fin.cases (by simpa using h0) (fun r => by simpa using hsuc r) i
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_succ]

/-- Factored 1D reduction for Subcase 2 of `carbery_wright_gaussian_l1`: given a compact convex
tube `K` mapped under a measure-preserving linear coordinate change `Ψ` whose 1D slices are
approximated within `ε_gap / 4` by a degree-`≤ k` polynomial `p`, deduce the 1D Carbery–Wright
bound `(lam - ε_gap)^k * (L₁ - ε_gap) ≤ cw1dConst k * (α + ε_gap)`. -/
private theorem carbery_wright_gaussian_l1_1d_step {m k : ℕ} (hk : 1 ≤ k)
    {α ε_gap lam L₁ : ℝ} (hα : 0 < α) (hε0 : 0 < ε_gap)
    (hlam_sub : 0 < lam - ε_gap) (hL1_sub : 0 < L₁ - ε_gap)
    {Q : (Fin (m + 1) → ℝ) → ℝ} (hQ_cont : Continuous Q)
    (hQ_int : Integrable (fun x => |Q x|) (Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1))
    {K : Set (Fin (m + 1) → ℝ)} (hK_meas : MeasurableSet K) (hKconv : Convex ℝ K)
    (hK_pos_enn : 0 < (Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1) K)
    (hK_Q_gt : (L₁ - ε_gap / 2) *
        (Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1).real K <
      ∫ x in K, |Q x| ∂(Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1))
    (hK_A_gt : (lam - ε_gap / 2) *
        (Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1).real K <
      (Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1).real (K ∩ {x | |Q x| ≤ α}))
    (Ψ_lin : ℝ × (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) (hΨ_cont : Continuous Ψ_lin)
    (hΨ_mp : MeasurePreserving Ψ_lin
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m => gaussianReal 0 1))
      (Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1))
    (p : Polynomial ℝ) (hp_deg : p.natDegree ≤ k)
    (happrox : ∀ (t : ℝ) (y : Fin m → ℝ), (t, y) ∈ Ψ_lin ⁻¹' K →
      |Q (Ψ_lin (t, y)) - p.eval t| ≤ ε_gap / 4) :
    (lam - ε_gap) ^ k * (L₁ - ε_gap) ≤ cw1dConst k * (α + ε_gap) := by
  let γ : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1
  let ν : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 1
  let A : Set (Fin (m + 1) → ℝ) := {x | |Q x| ≤ α}
  have hAm : MeasurableSet A := measurableSet_le hQ_cont.abs.measurable measurable_const
  let S : Set (ℝ × (Fin m → ℝ)) := Ψ_lin ⁻¹' K
  have hS_meas : MeasurableSet S := hK_meas.preimage hΨ_cont.measurable
  have hS_conv : Convex ℝ S := hKconv.linear_preimage Ψ_lin
  let Z : ℝ≥0∞ := γ K
  have hZ0 : Z ≠ 0 := hK_pos_enn.ne'
  have hZtop : Z ≠ ⊤ := measure_ne_top γ K
  have hZ_inv_ne_top : Z⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hZ0
  let f : ℝ → ℝ≥0∞ := fun t => Z⁻¹ * (gaussianPDF 0 1 t * ν (Prod.mk t ⁻¹' S))
  have hslice_meas : Measurable (fun t : ℝ => ν (Prod.mk t ⁻¹' S)) :=
    measurable_measure_prodMk_left hS_meas
  have hfm : Measurable f :=
    measurable_const.mul ((measurable_gaussianPDF 0 1).mul hslice_meas)
  have hν_PL : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ := fun θ h0 h1 =>
    Measure.HasPrekopaLeindler.pi fun _ => hasPrekopaLeindler_gaussianReal_std h0 h1
  have hflc : TauCeti.LogConcave f :=
    (TauCeti.logConcave_const _).mul
      (logConcave_gaussianPDF_std.mul (hS_conv.logConcave_measure_preimage_prodMk hν_PL hS_meas))
  have hf_Mlt : (⨆ t, f t) < ⊤ := by
    refine lt_of_le_of_lt (iSup_le fun t => ?_)
      (ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hK_pos_enn)
        (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := (√(2 * Real.pi))⁻¹))
          ENNReal.one_lt_top))
    have hpdf : gaussianPDF 0 1 t ≤ ENNReal.ofReal (√(2 * Real.pi))⁻¹ := by
      simp only [gaussianPDF_def, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : Real.exp (-(t ^ 2) / 2) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
      nlinarith [inv_nonneg.2 (Real.sqrt_nonneg (2 * Real.pi))]
    have hν1 : ν (Prod.mk t ⁻¹' S) ≤ 1 := prob_le_one
    dsimp only [f]
    gcongr
  have hf_int1 : ∫⁻ t, f t = 1 := by
    have hZ_eq : Z = ∫⁻ t, gaussianPDF 0 1 t * ν (Prod.mk t ⁻¹' S) := by
      have h1 : Z = ((gaussianReal 0 1).prod ν) S :=
        (hΨ_mp.measure_preimage hK_meas.nullMeasurableSet).symm
      rw [h1, Measure.prod_apply hS_meas, gaussianReal_of_var_ne_zero 0 one_ne_zero,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hslice_meas]
      rfl
    dsimp only [f]
    rw [lintegral_const_mul' Z⁻¹ _ hZ_inv_ne_top, ← hZ_eq]
    exact ENNReal.inv_mul_cancel hZ0 hZtop
  let Ap : Set ℝ := {t : ℝ | |p.eval t| ≤ α + ε_gap}
  have hApm : MeasurableSet Ap :=
    measurableSet_le ((Polynomial.continuous p).abs.measurable) measurable_const
  have hAp_ge : ENNReal.ofReal (lam - ε_gap) ≤ ∫⁻ t in Ap, f t := by
    have hsub_S : S ∩ (Ψ_lin ⁻¹' A) ⊆ S ∩ (Ap ×ˢ Set.univ) := by
      rintro ⟨t, y⟩ ⟨hSxy, hAxy⟩
      refine ⟨hSxy, ?_, mem_univ _⟩
      have h1 := happrox t y hSxy
      have h2 : |Q (Ψ_lin (t, y))| ≤ α := hAxy
      have h3 : |p.eval t| ≤ |Q (Ψ_lin (t, y))| + |Q (Ψ_lin (t, y)) - p.eval t| := by
        have := abs_sub_abs_le_abs_sub (p.eval t) (Q (Ψ_lin (t, y)))
        rw [abs_sub_comm] at this; linarith
      change |p.eval t| ≤ α + ε_gap
      linarith
    have hmeas_Ap : γ (K ∩ A) ≤ ∫⁻ t in Ap, gaussianPDF 0 1 t * ν (Prod.mk t ⁻¹' S) := by
      have h1 : γ (K ∩ A) = ((gaussianReal 0 1).prod ν) (S ∩ Ψ_lin ⁻¹' A) :=
        (hΨ_mp.measure_preimage (hK_meas.inter hAm).nullMeasurableSet).symm
      have h2 : ((gaussianReal 0 1).prod ν) (S ∩ (Ap ×ˢ Set.univ)) =
          ∫⁻ t in Ap, gaussianPDF 0 1 t * ν (Prod.mk t ⁻¹' S) := by
        rw [Measure.prod_apply (hS_meas.inter (hApm.prod MeasurableSet.univ)),
          gaussianReal_of_var_ne_zero 0 one_ne_zero,
          lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
            (measurable_measure_prodMk_left (hS_meas.inter (hApm.prod MeasurableSet.univ))),
          ← lintegral_indicator hApm]
        refine lintegral_congr fun t => ?_
        by_cases ht : t ∈ Ap
        · rw [Set.indicator_of_mem ht]
          simp only [Pi.mul_apply]
          have hslice : Prod.mk t ⁻¹' (S ∩ (Ap ×ˢ Set.univ)) = Prod.mk t ⁻¹' S := by
            ext y; simp [ht]
          rw [hslice]
        · rw [Set.indicator_of_notMem ht]
          simp only [Pi.mul_apply]
          have hemp : Prod.mk t ⁻¹' (S ∩ (Ap ×ˢ Set.univ)) = ∅ := by ext y; simp [ht]
          rw [hemp, measure_empty, mul_zero]
      exact h1.le.trans ((measure_mono hsub_S).trans h2.le)
    have hlam0_enn : ENNReal.ofReal (lam - ε_gap) * Z ≤ γ (K ∩ A) := by
      have hK_pos : 0 < γ.real K := ENNReal.toReal_pos hK_pos_enn.ne' (measure_ne_top γ K)
      have h1 : (lam - ε_gap) * γ.real K ≤ γ.real (K ∩ A) := by nlinarith
      have h2 := ENNReal.ofReal_le_ofReal h1
      rw [ENNReal.ofReal_mul hlam_sub.le, Measure.real, Measure.real,
        ENNReal.ofReal_toReal hZtop, ENNReal.ofReal_toReal (measure_ne_top γ _)] at h2
      exact h2
    calc ENNReal.ofReal (lam - ε_gap)
        = Z⁻¹ * (ENNReal.ofReal (lam - ε_gap) * Z) := by
          rw [← mul_assoc, mul_comm Z⁻¹, mul_assoc, ENNReal.inv_mul_cancel hZ0 hZtop, mul_one]
      _ ≤ Z⁻¹ * γ (K ∩ A) := by gcongr
      _ ≤ Z⁻¹ * ∫⁻ t in Ap, gaussianPDF 0 1 t * ν (Prod.mk t ⁻¹' S) := by gcongr
      _ = ∫⁻ t in Ap, f t := by
          dsimp only [f]
          rw [lintegral_const_mul' Z⁻¹ _ hZ_inv_ne_top]
  have hFub_S (g : ℝ → ℝ≥0∞) (hgm : Measurable g) :
      ∫⁻ z in S, g z.1 ∂((gaussianReal 0 1).prod ν) =
        ∫⁻ t, g t * (gaussianPDF 0 1 t * ν (Prod.mk t ⁻¹' S)) := by
    have hmeas_ind : Measurable (S.indicator fun z : ℝ × (Fin m → ℝ) => g z.1) :=
      (hgm.comp measurable_fst).indicator hS_meas
    rw [← lintegral_indicator hS_meas, lintegral_prod _ hmeas_ind.aemeasurable,
      gaussianReal_of_var_ne_zero 0 one_ne_zero]
    have hinner (t : ℝ) :
        ∫⁻ y, S.indicator (fun z : ℝ × (Fin m → ℝ) => g z.1) (t, y) ∂ν =
          g t * ν (Prod.mk t ⁻¹' S) := by
      have hind : (fun y : Fin m → ℝ => S.indicator (fun z => g z.1) (t, y)) =
          (Prod.mk t ⁻¹' S).indicator (fun _ => g t) := by
        ext y; by_cases hy : (t, y) ∈ S <;> simp [hy]
      rw [hind, lintegral_indicator (hS_meas.preimage measurable_prodMk_left), setLIntegral_const]
    simp_rw [hinner]
    have hmul_meas : Measurable (fun t : ℝ => g t * ν (Prod.mk t ⁻¹' S)) := hgm.mul hslice_meas
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hmul_meas]
    refine lintegral_congr fun t => ?_; simp only [Pi.mul_apply]; ring
  have hQ_pull : ∫⁻ x in K, ENNReal.ofReal |Q x| ∂γ =
      ∫⁻ z in S, ENNReal.ofReal |Q (Ψ_lin z)| ∂((gaussianReal 0 1).prod ν) := by
    have hmeasQ : Measurable (fun x => ENNReal.ofReal |Q x|) :=
      ENNReal.measurable_ofReal.comp hQ_cont.abs.measurable
    dsimp only [γ]
    rw [← lintegral_indicator hK_meas, ← lintegral_indicator hS_meas, ← hΨ_mp.map_eq,
      lintegral_map (hmeasQ.indicator hK_meas) hΨ_cont.measurable]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ S
    · have hzK : Ψ_lin z ∈ K := hz
      simp [hz, hzK]
    · have hzK : Ψ_lin z ∉ K := hz
      simp [hz, hzK]
  have hQ_K_lt_top : ∫⁻ x in K, ENNReal.ofReal |Q x| ∂γ < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hQ_int.integrableOn
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hL1_ge : ENNReal.ofReal (L₁ - ε_gap) ≤ ∫⁻ t, ENNReal.ofReal |p.eval t| * f t := by
    have h1 : ENNReal.ofReal (L₁ - ε_gap / 2) * Z ≤ ∫⁻ x in K, ENNReal.ofReal |Q x| ∂γ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hQ_int.integrableOn
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
      have hlt := ENNReal.ofReal_le_ofReal hK_Q_gt.le
      rwa [ENNReal.ofReal_mul (by linarith), Measure.real, ENNReal.ofReal_toReal hZtop] at hlt
    have h2 : ∫⁻ z in S, ENNReal.ofReal |Q (Ψ_lin z)| ∂((gaussianReal 0 1).prod ν) ≤
        (∫⁻ t, ENNReal.ofReal |p.eval t| * (gaussianPDF 0 1 t * ν (Prod.mk t ⁻¹' S))) +
          ENNReal.ofReal (ε_gap / 4) * Z := by
      have hpt : ∀ z ∈ S, ENNReal.ofReal |Q (Ψ_lin z)| ≤
          ENNReal.ofReal |p.eval z.1| + ENNReal.ofReal (ε_gap / 4) := fun z hz => by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have ha := happrox z.1 z.2 hz
        have := abs_sub_abs_le_abs_sub (Q (Ψ_lin z)) (p.eval z.1)
        linarith
      have hstep := setLIntegral_mono' (μ := (gaussianReal 0 1).prod ν) hS_meas hpt
      have hadd : ∫⁻ z in S, (ENNReal.ofReal |p.eval z.1| + ENNReal.ofReal (ε_gap / 4))
            ∂((gaussianReal 0 1).prod ν) =
          (∫⁻ z in S, ENNReal.ofReal |p.eval z.1| ∂((gaussianReal 0 1).prod ν)) +
            ENNReal.ofReal (ε_gap / 4) * Z := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const,
          hΨ_mp.measure_preimage hK_meas.nullMeasurableSet]
      rw [hadd, hFub_S (fun t => ENNReal.ofReal |p.eval t|)
        (ENNReal.measurable_ofReal.comp (Polynomial.continuous p).abs.measurable)] at hstep
      exact hstep
    have h3 : ENNReal.ofReal (L₁ - ε_gap / 2) ≤
        (∫⁻ t, ENNReal.ofReal |p.eval t| * f t) + ENNReal.ofReal (ε_gap / 4) := by
      calc ENNReal.ofReal (L₁ - ε_gap / 2)
          = Z⁻¹ * (ENNReal.ofReal (L₁ - ε_gap / 2) * Z) := by
            rw [← mul_assoc, mul_comm Z⁻¹, mul_assoc, ENNReal.inv_mul_cancel hZ0 hZtop, mul_one]
        _ ≤ Z⁻¹ * ∫⁻ x in K, ENNReal.ofReal |Q x| ∂γ := by gcongr
        _ = Z⁻¹ * ∫⁻ z in S, ENNReal.ofReal |Q (Ψ_lin z)| ∂((gaussianReal 0 1).prod ν) := by
            rw [hQ_pull]
        _ ≤ Z⁻¹ * ((∫⁻ t, ENNReal.ofReal |p.eval t| * (gaussianPDF 0 1 t * ν (Prod.mk t ⁻¹' S))) +
              ENNReal.ofReal (ε_gap / 4) * Z) := by gcongr
        _ = (∫⁻ t, ENNReal.ofReal |p.eval t| * f t) + ENNReal.ofReal (ε_gap / 4) := by
            rw [mul_add, ← lintegral_const_mul' Z⁻¹ _ hZ_inv_ne_top]
            congr 1
            · refine lintegral_congr fun t => ?_; simp only [f]; ring
            · rw [← mul_assoc, mul_comm Z⁻¹, mul_assoc, ENNReal.inv_mul_cancel hZ0 hZtop, mul_one]
    have hc1_ge : ENNReal.ofReal (L₁ - ε_gap) + ENNReal.ofReal (ε_gap / 4) ≤
        ENNReal.ofReal (L₁ - ε_gap / 2) := by
      rw [← ENNReal.ofReal_add hL1_sub.le (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (hc1_ge.trans h3)
  have hE_ne_top : ∫⁻ t, ENNReal.ofReal |p.eval t| * f t ≠ ⊤ := by
    have h2 : ∫⁻ t, ENNReal.ofReal |p.eval t| * (gaussianPDF 0 1 t * ν (Prod.mk t ⁻¹' S)) ≤
        (∫⁻ x in K, ENNReal.ofReal |Q x| ∂γ) + ENNReal.ofReal (ε_gap / 4) * Z := by
      rw [← hFub_S (fun t => ENNReal.ofReal |p.eval t|)
        (ENNReal.measurable_ofReal.comp (Polynomial.continuous p).abs.measurable), hQ_pull]
      have hpt : ∀ z ∈ S, ENNReal.ofReal |p.eval z.1| ≤
          ENNReal.ofReal |Q (Ψ_lin z)| + ENNReal.ofReal (ε_gap / 4) := fun z hz => by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have ha := happrox z.1 z.2 hz
        have := abs_sub_abs_le_abs_sub (p.eval z.1) (Q (Ψ_lin z))
        rw [abs_sub_comm] at this; linarith
      have hstep := setLIntegral_mono' (μ := (gaussianReal 0 1).prod ν) hS_meas hpt
      rw [lintegral_add_right _ measurable_const, setLIntegral_const,
        hΨ_mp.measure_preimage hK_meas.nullMeasurableSet] at hstep
      exact hstep
    have h3 : ∫⁻ t, ENNReal.ofReal |p.eval t| * f t ≤
        Z⁻¹ * ((∫⁻ x in K, ENNReal.ofReal |Q x| ∂γ) + ENNReal.ofReal (ε_gap / 4) * Z) := by
      have heq : ∫⁻ t, ENNReal.ofReal |p.eval t| * f t =
          Z⁻¹ * ∫⁻ t, ENNReal.ofReal |p.eval t| * (gaussianPDF 0 1 t * ν (Prod.mk t ⁻¹' S)) := by
        rw [← lintegral_const_mul' Z⁻¹ _ hZ_inv_ne_top]
        refine lintegral_congr fun t => ?_; simp only [f]; ring
      rw [heq]; gcongr
    refine ne_of_lt (lt_of_le_of_lt h3 ?_)
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hK_pos_enn)
      (ENNReal.add_lt_top.2 ⟨hQ_K_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hZtop)⟩)
  have hcw := carbery_wright_1d_logConcave (p := p) (f := f) hk hp_deg hfm hflc hf_int1 hf_Mlt
    (add_pos hα hε0)
  have hμ_ge : lam - ε_gap ≤ (∫⁻ t in Ap, f t).toReal := by
    have h1 := ENNReal.toReal_mono
      (lt_of_le_of_lt ((setLIntegral_le_lintegral Ap f).trans hf_int1.le)
        ENNReal.one_lt_top).ne hAp_ge
    rwa [ENNReal.toReal_ofReal hlam_sub.le] at h1
  have hE_ge : L₁ - ε_gap ≤ (∫⁻ t, ENNReal.ofReal |p.eval t| * f t).toReal := by
    have h1 := ENNReal.toReal_mono hE_ne_top hL1_ge
    rwa [ENNReal.toReal_ofReal hL1_sub.le] at h1
  exact (mul_le_mul (pow_le_pow_left₀ hlam_sub.le hμ_ge k) hE_ge hL1_sub.le
    (pow_nonneg ENNReal.toReal_nonneg k)).trans hcw

/-- **Gaussian Carbery–Wright `L¹` inequality**: for every `n`, degree `k ≥ 1`, multilinear
polynomial `Q(x) = multilinearEval c x` of degree `≤ k`, and `α > 0`,
`γ_n.real {x | |Q x| ≤ α}^k * (∫ x, |Q x| ∂γ_n) ≤ cw1dConst k * α`. -/
theorem carbery_wright_gaussian_l1 {n k : ℕ} (hk : 1 ≤ k) (c : Finset (Fin n) → ℝ)
    (hdeg : ∀ S : Finset (Fin n), k < S.card → c S = 0) {α : ℝ} (hα : 0 < α) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
        {x : Fin n → ℝ | |multilinearEval c x| ≤ α} ^ k *
      (∫ x, |multilinearEval c x| ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ≤
      cw1dConst k * α := by
  let γ := Measure.pi fun _ : Fin n => gaussianReal 0 1
  let Q : (Fin n → ℝ) → ℝ := multilinearEval c
  let A : Set (Fin n → ℝ) := {x | |Q x| ≤ α}
  have hQ_cont : Continuous Q := continuous_multilinearEval c
  have hAm : MeasurableSet A := measurableSet_le hQ_cont.abs.measurable measurable_const
  have hQ_int : Integrable (fun x => |Q x|) γ := by
    simpa only [pow_one] using
      integrable_abs_multilinearEval_pow (fun _ : Fin n => gaussianReal 0 1)
        (fun _ => hasInvarianceMoments_gaussianReal.memLp_four) c (j := 1) (by norm_num)
  have hcw1 : 1 ≤ cw1dConst k := by
    have hpdf_int : ∫⁻ t, gaussianPDF 0 1 t = 1 := by
      have h := measure_univ (μ := gaussianReal 0 1)
      rwa [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    have hpdf_M : (⨆ t, gaussianPDF 0 1 t) < ⊤ := by
      refine lt_of_le_of_lt (iSup_le fun t => ?_)
        (ENNReal.ofReal_lt_top (r := (√(2 * Real.pi * (1 : NNReal)))⁻¹))
      rw [gaussianPDF_def]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [gaussianPDFReal_def]
      have hexp : Real.exp (-(t - 0) ^ 2 / (2 * (1 : NNReal))) ≤ 1 :=
        Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _))
          (by positivity))
      exact mul_le_of_le_one_right (by positivity) hexp
    have hcw := carbery_wright_1d_logConcave (p := Polynomial.C 1) hk
      (by simp) (measurable_gaussianPDF 0 1) logConcave_gaussianPDF_std hpdf_int hpdf_M zero_lt_one
    have hset : {t : ℝ | |(Polynomial.C (1 : ℝ)).eval t| ≤ 1} = Set.univ := by ext t; simp
    rw [hset, Measure.restrict_univ] at hcw
    simpa only [Polynomial.eval_C, abs_one, ENNReal.ofReal_one, one_mul, hpdf_int,
      ENNReal.toReal_one, one_pow, mul_one] using hcw
  -- Case `n = 0`: `Q` is constant.
  rcases n with _ | m
  · let x₀ : Fin 0 → ℝ := Fin.elim0
    have hconst : ∀ x : Fin 0 → ℝ, Q x = Q x₀ := fun x => congrArg Q (Subsingleton.elim x x₀)
    have hI : ∫ x, |Q x| ∂γ = |Q x₀| := by
      simp_rw [hconst]; simp [γ]
    change γ.real A ^ k * ∫ x, |Q x| ∂γ ≤ cw1dConst k * α
    rw [hI]
    by_cases hle : |Q x₀| ≤ α
    · have hprob_le : γ.real A ≤ 1 := by simp [γ]
      have hpow : γ.real A ^ k ≤ 1 := pow_le_one₀ measureReal_nonneg hprob_le
      nlinarith [abs_nonneg (Q x₀)]
    · have hemp : A = ∅ := by ext x; simp [A, hconst x, hle]
      rw [hemp, measureReal_empty, zero_pow (by omega), zero_mul]
      exact mul_nonneg (cw1dConst_pos k).le hα.le
  -- Case `n = m + 1 ≥ 1`: proof by contradiction via localization.
  by_contra hgt
  push Not at hgt
  let lam : ℝ := γ.real A
  let L₁ : ℝ := ∫ x, |Q x| ∂γ
  have hgt' : cw1dConst k * α < lam ^ k * L₁ := hgt
  have hlam_nn : 0 ≤ lam := measureReal_nonneg
  have hlam_le1 : lam ≤ 1 := by simp [lam, γ]
  have hL1_nn : 0 ≤ L₁ := integral_nonneg fun _ => abs_nonneg _
  have hlam_pos : 0 < lam := by
    rcases eq_or_lt_of_le hlam_nn with h0 | hp
    · rw [← h0, zero_pow (by omega), zero_mul] at hgt'
      linarith [mul_pos (cw1dConst_pos k) hα]
    · exact hp
  have hL1_pos : 0 < L₁ := by
    rcases eq_or_lt_of_le hL1_nn with h0 | hp
    · rw [← h0, mul_zero] at hgt'; linarith [mul_pos (cw1dConst_pos k) hα]
    · exact hp
  -- Pick a small positive gap `ε_gap` preserving the strict inequality.
  have htend_gap : Tendsto
      (fun e : ℝ => (lam - e) ^ k * (L₁ - e) - cw1dConst k * (α + e))
      (𝓝[>] (0 : ℝ)) (𝓝 ((lam - 0) ^ k * (L₁ - 0) - cw1dConst k * (α + 0))) := by
    refine (((tendsto_const_nhds.sub continuousWithinAt_id).pow k).mul
      (tendsto_const_nhds.sub continuousWithinAt_id)).sub
      (tendsto_const_nhds.mul (tendsto_const_nhds.add continuousWithinAt_id))
  simp only [sub_zero, add_zero] at htend_gap
  have hev_gap := htend_gap.eventually (Ioi_mem_nhds (sub_pos.2 hgt'))
  obtain ⟨ε_gap, ⟨hε0, hε_small⟩, hgap_pos⟩ :=
    (Filter.eventually_and.2 ⟨Ioo_mem_nhdsGT (lt_min hlam_pos hL1_pos), hev_gap⟩).exists
  have hlam_sub : 0 < lam - ε_gap := sub_pos.2 (lt_of_lt_of_le hε_small (min_le_left _ _))
  have hL1_sub : 0 < L₁ - ε_gap := sub_pos.2 (lt_of_lt_of_le hε_small (min_le_right _ _))
  have hgap_strict : cw1dConst k * (α + ε_gap) < (lam - ε_gap) ^ k * (L₁ - ε_gap) :=
    sub_pos.1 hgap_pos
  -- Define `g₁ = |Q| - (L₁ - ε_gap / 2)` and `g₂ = 1_A - (lam - ε_gap / 2)`.
  let c₁ : ℝ := L₁ - ε_gap / 2
  let lam₀ : ℝ := lam - ε_gap / 2
  let g₁ : (Fin (m + 1) → ℝ) → ℝ := fun x => |Q x| - c₁
  let g₂ : (Fin (m + 1) → ℝ) → ℝ := fun x => A.indicator (fun _ => (1 : ℝ)) x - lam₀
  have hg1_int : Integrable g₁ γ := hQ_int.sub (integrable_const c₁)
  have hg2_int : Integrable g₂ γ :=
    ((integrable_const (1 : ℝ)).indicator hAm).sub (integrable_const lam₀)
  have hg1_val : ∫ x, g₁ x ∂γ = ε_gap / 2 := by
    simp only [g₁, integral_sub hQ_int (integrable_const c₁), integral_const, probReal_univ,
      smul_eq_mul, one_mul, c₁, L₁]; ring
  have hg2_val : ∫ x, g₂ x ∂γ = ε_gap / 2 := by
    dsimp only [g₂]
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator hAm) (integrable_const lam₀),
      integral_indicator hAm, setIntegral_const, integral_const, probReal_univ,
      smul_eq_mul, smul_eq_mul, mul_one, one_mul]
    dsimp only [lam₀, lam]; ring
  -- Truncate to a compact convex box `K₀ = [-R, R]^{m+1}` preserving `∫ g₁ > 0` and `∫ g₂ > 0`.
  let Box (N : ℕ) : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun _ => Icc (-(N : ℝ)) (N : ℝ)
  have hBox_tend (g : (Fin (m + 1) → ℝ) → ℝ) (hg : Integrable g γ) :
      Tendsto (fun N : ℕ => ∫ x in Box N, g x ∂γ) atTop (𝓝 (∫ x, g x ∂γ)) := by
    have heq (N : ℕ) : ∫ x in Box N, g x ∂γ = ∫ x, (Box N).indicator g x ∂γ :=
      (integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).symm
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
      (fun N => (hg.indicator
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).aestronglyMeasurable)
      hg.norm
      (fun N => Filter.Eventually.of_forall fun x => by by_cases hx : x ∈ Box N <;> simp [hx])
      (Filter.Eventually.of_forall fun x => ?_)
    let M : ℕ := Nat.ceil (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun i : Fin (m + 1) => |x i|)
    have hev : ∀ᶠ N in atTop, (Box N).indicator g x = g x := by
      filter_upwards [Filter.eventually_ge_atTop M] with N hN
      refine Set.indicator_of_mem (fun i _ => ?_) g
      have h1 : |x i| ≤ Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun j => |x j|) :=
        Finset.le_sup' (fun j => |x j|) (Finset.mem_univ i)
      have h2 : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h3 : |x i| ≤ (N : ℝ) := h1.trans ((Nat.le_ceil _).trans h2)
      exact abs_le.1 h3
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  obtain ⟨N₀, hN0_ge1, hN0_g1, hN0_g2⟩ :=
    (Filter.eventually_and.2 ⟨Filter.eventually_ge_atTop 1,
      Filter.eventually_and.2
        ⟨(hBox_tend g₁ hg1_int).eventually (Ioi_mem_nhds (by rw [hg1_val]; positivity)),
         (hBox_tend g₂ hg2_int).eventually (Ioi_mem_nhds (by rw [hg2_val]; positivity))⟩⟩).exists
  let R : ℝ := (N₀ : ℝ)
  have hR1 : 1 ≤ R := by dsimp only [R]; exact_mod_cast hN0_ge1
  let K₀ : Set (Fin (m + 1) → ℝ) := Box N₀
  have hK0comp : IsCompact K₀ := isCompact_univ_pi fun _ => isCompact_Icc
  have hK0conv : Convex ℝ K₀ := convex_pi fun _ _ => convex_Icc _ _
  -- Get Lipschitz constant of `Q` on `[-(R + 1), R + 1]^{m + 1}`.
  obtain ⟨Lip, hLip1, hLip_bound⟩ := multilinearEval_lipschitz_on_box c (R := R + 1) (by linarith)
  let δ : ℝ := min 1 (ε_gap / (4 * Lip))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  let η : ℝ := δ ^ 2 / (2 * ((m + 1 : ℕ) : ℝ))
  have hη_pos : 0 < η := by positivity
  -- Localize to `K ⊆ K₀` with all 2D projection areas `≤ η`.
  obtain ⟨K, hKsub, hKcomp, hKconv, hK_g1, hK_g2, hK_proj⟩ :=
    gaussian_localize_small_projections hg1_int hg2_int hK0comp hK0conv hN0_g1 hN0_g2 hη_pos
  have hK_meas : MeasurableSet K := hKcomp.measurableSet
  have hK_pos_enn : 0 < γ K := by
    by_contra h0
    have heq : γ K = 0 := nonpos_iff_eq_zero.1 (le_of_not_gt h0)
    rw [Measure.restrict_eq_zero.2 heq, integral_zero_measure] at hK_g1
    linarith
  have hK_pos : 0 < γ.real K := ENNReal.toReal_pos hK_pos_enn.ne' (measure_ne_top γ K)
  have hK_ne : K.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hK_pos_enn
  -- Unpack `∫_K |Q| > c₁ * γ.real K` and `γ.real (K ∩ A) > lam₀ * γ.real K`.
  have hK_Q_gt : c₁ * γ.real K < ∫ x in K, |Q x| ∂γ := by
    have hsub := integral_sub (hQ_int.integrableOn (s := K))
      ((integrable_const c₁).integrableOn (s := K))
    rw [setIntegral_const, smul_eq_mul] at hsub
    dsimp only [g₁] at hK_g1; linarith
  have hK_A_gt : lam₀ * γ.real K < γ.real (K ∩ A) := by
    have hsub := integral_sub
      (((integrable_const (1 : ℝ) (μ := γ)).indicator hAm).integrableOn (s := K))
      ((integrable_const lam₀ (μ := γ)).integrableOn (s := K))
    rw [setIntegral_indicator hAm, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      mul_one] at hsub
    dsimp only [g₂] at hK_g2; linarith
  -- Maximize squared Euclidean distance `‖v - u‖²` on `K ×ˢ K`.
  let distSq : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ :=
    fun p => ∑ i : Fin (m + 1), (p.2 i - p.1 i) ^ 2
  have hdistSq_cont : Continuous distSq := by
    have : distSq = fun p => ∑ i : Fin (m + 1), (p.2 i - p.1 i) ^ 2 := rfl
    rw [this]; fun_prop
  obtain ⟨⟨u, v⟩, ⟨huK, hvK⟩, hmax⟩ := (hKcomp.prod hKcomp).exists_isMaxOn (hK_ne.prod hK_ne)
    hdistSq_cont.continuousOn
  let D : ℝ := √(distSq (u, v))
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  by_cases hD_small : D ≤ δ
  · -- Subcase 1: `diam(K) ≤ δ`, so `|Q|` varies by at most `ε_gap / 4` on `K`.
    have hKA_ne : (K ∩ A).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, measureReal_empty] at hK_A_gt
      have hlam0_pos : 0 < lam₀ := by dsimp only [lam₀]; linarith
      nlinarith
    obtain ⟨x₀, hx0K, hx0A⟩ := hKA_ne
    have hQ_le (x : Fin (m + 1) → ℝ) (hx : x ∈ K) : |Q x| ≤ α + ε_gap / 4 := by
      have hxR (i : Fin (m + 1)) : |x i| ≤ R + 1 := by
        have h1 := hKsub hx i (mem_univ i)
        rw [abs_le]; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hx0R (i : Fin (m + 1)) : |x₀ i| ≤ R + 1 := by
        have h1 := hKsub hx0K i (mem_univ i)
        rw [abs_le]; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hd_le : √(∑ i : Fin (m + 1), (x i - x₀ i) ^ 2) ≤ D :=
        Real.sqrt_le_sqrt (hmax (⟨hx0K, hx⟩ : (x₀, x) ∈ K ×ˢ K))
      have hdiff : |Q x - Q x₀| ≤ ε_gap / 4 := by
        calc |Q x - Q x₀| ≤ Lip * √(∑ i : Fin (m + 1), (x i - x₀ i) ^ 2) :=
              hLip_bound x x₀ hxR hx0R
          _ ≤ Lip * δ := mul_le_mul_of_nonneg_left (hd_le.trans hD_small) (by linarith)
          _ ≤ Lip * (ε_gap / (4 * Lip)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
          _ = ε_gap / 4 := by field_simp [(by linarith : Lip ≠ 0)]
      have htri : |Q x| ≤ |Q x₀| + |Q x - Q x₀| := by
        have h1 := abs_add_le (Q x - Q x₀) (Q x₀)
        rw [sub_add_cancel] at h1; linarith
      have hx0_le : |Q x₀| ≤ α := hx0A
      linarith
    have hint_le : ∫ x in K, |Q x| ∂γ ≤ (α + ε_gap / 4) * γ.real K := by
      calc ∫ x in K, |Q x| ∂γ
          ≤ ∫ _x in K, (α + ε_gap / 4) ∂γ :=
            setIntegral_mono_on hQ_int.integrableOn (integrable_const _).integrableOn hK_meas hQ_le
        _ = (α + ε_gap / 4) * γ.real K := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hlam_pow : (lam - ε_gap) ^ k ≤ 1 := pow_le_one₀ hlam_sub.le (by linarith)
    have hL1_gt : α + ε_gap < L₁ - ε_gap := by
      have h1 : α + ε_gap ≤ cw1dConst k * (α + ε_gap) :=
        le_mul_of_one_le_left (by positivity) hcw1
      have h2 : (lam - ε_gap) ^ k * (L₁ - ε_gap) ≤ L₁ - ε_gap :=
        mul_le_of_le_one_left hL1_sub.le hlam_pow
      linarith
    dsimp only [c₁] at hK_Q_gt
    nlinarith
  · -- Subcase 2: `D > δ`. Project onto `e₀ = (v - u) / D` and apply 1D Carbery–Wright!
    push Not at hD_small
    have hD_pos : 0 < D := lt_trans hδ_pos hD_small
    have hD_sq : D ^ 2 = ∑ i : Fin (m + 1), (v i - u i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    let e0_fun : Fin (m + 1) → ℝ := fun i => (v i - u i) / D
    let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 e0_fun
    have he0_norm : ‖e₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin (m + 1), ‖e0_fun i‖ ^ 2 = 1 := by
        simp only [Real.norm_eq_abs, sq_abs, e0_fun, div_pow, ← Finset.sum_div]
        rw [← hD_sq]
        exact div_self (sq_pos_of_pos hD_pos).ne'
      simp only [e₀, hsum, Real.sqrt_one]
    -- Every `w ∈ K` lies within `δ` of the line `u + ℝ e₀` (Lagrange's identity + 2D areas).
    have htube (w : Fin (m + 1) → ℝ) (hwK : w ∈ K) :
        let t : ℝ := ∑ i : Fin (m + 1), (w i - u i) * e0_fun i
        √(∑ i : Fin (m + 1), (w i - (u i + t * e0_fun i)) ^ 2) ≤ δ := by
      intro t
      let a : Fin (m + 1) → ℝ := fun i => v i - u i
      let b : Fin (m + 1) → ℝ := fun i => w i - u i
      have ha_sq : ∑ i : Fin (m + 1), a i ^ 2 = D ^ 2 := hD_sq.symm
      have hlag : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (a i * b j - a j * b i) ^ 2 =
          2 * (D ^ 2 * ∑ i : Fin (m + 1), (w i - (u i + t * e0_fun i)) ^ 2) := by
        have hdot : ∑ i : Fin (m + 1), a i * b i = D * t := by
          simp only [t, e0_fun, a, b, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          field_simp [hD_pos.ne']
        have hperp : ∑ i : Fin (m + 1), (w i - (u i + t * e0_fun i)) ^ 2 =
            (∑ i : Fin (m + 1), b i ^ 2) - t ^ 2 := by
          have hexp (i : Fin (m + 1)) : (w i - (u i + t * e0_fun i)) ^ 2 =
              b i ^ 2 - 2 * t * (b i * e0_fun i) + t ^ 2 * e0_fun i ^ 2 := by
            dsimp only [b]; ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have he0_sq : ∑ i : Fin (m + 1), e0_fun i ^ 2 = 1 := by
            simp only [e0_fun, div_pow, ← Finset.sum_div]
            rw [← hD_sq]
            exact div_self (sq_pos_of_pos hD_pos).ne'
          rw [he0_sq, mul_one]
          have ht_eq : ∑ i : Fin (m + 1), b i * e0_fun i = t := rfl
          rw [ht_eq]; ring
        rw [hperp]
        have hident : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (a i * b j - a j * b i) ^ 2 =
            2 * ((∑ i : Fin (m + 1), a i ^ 2) * (∑ j : Fin (m + 1), b j ^ 2) -
              (∑ i : Fin (m + 1), a i * b i) ^ 2) := by
          have hexp (i j : Fin (m + 1)) : (a i * b j - a j * b i) ^ 2 =
              a i ^ 2 * b j ^ 2 - 2 * (a i * b i) * (a j * b j) + a j ^ 2 * b i ^ 2 := by ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have h1 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), a i ^ 2 * b j ^ 2 =
              (∑ i : Fin (m + 1), a i ^ 2) * (∑ j : Fin (m + 1), b j ^ 2) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          have h2 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), 2 * (a i * b i) * (a j * b j) =
              2 * (∑ i : Fin (m + 1), a i * b i) ^ 2 := by
            simp_rw [show ∀ i j, 2 * (a i * b i) * (a j * b j) =
              2 * ((a i * b i) * (a j * b j)) by intro i j; ring,
              ← Finset.mul_sum, ← Finset.sum_mul, sq]
          have h3 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), a j ^ 2 * b i ^ 2 =
              (∑ i : Fin (m + 1), a i ^ 2) * (∑ j : Fin (m + 1), b j ^ 2) := by
            rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rw [h1, h2, h3]; ring
        rw [hident, ha_sq, hdot]; ring
      have hpair_le (i j : Fin (m + 1)) : |a i * b j - a j * b i| ≤ 2 * η := by
        by_cases hij : i = j
        · subst hij; simp only [sub_self, abs_zero]; positivity
        · let Pij : Set (ℝ × ℝ) := (fun x : Fin (m + 1) → ℝ => (x i, x j)) '' K
          have hPconv : Convex ℝ Pij :=
            hKconv.linear_image ((LinearMap.proj i).prod (LinearMap.proj j))
          have hPfin : volume Pij ≠ ⊤ :=
            (hKcomp.image ((continuous_apply i).prodMk (continuous_apply j))).measure_lt_top.ne
          have htri := triangle_area_le_of_convex hPconv hPfin
            ⟨u, huK, rfl⟩ ⟨v, hvK, rfl⟩ ⟨w, hwK, rfl⟩
          have harea := hK_proj i j hij
          dsimp only [a, b, Pij] at htri harea ⊢
          linarith
      have hsum_le : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (a i * b j - a j * b i) ^ 2 ≤
          (((m + 1 : ℕ) : ℝ) ^ 2) * (2 * η) ^ 2 := by
        calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (a i * b j - a j * b i) ^ 2
            ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1), (2 * η) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hpair_le i j) 2
          _ = (((m + 1 : ℕ) : ℝ) ^ 2) * (2 * η) ^ 2 := by
              simp [sq, mul_assoc]
      rw [hlag] at hsum_le
      have hperp_sq : ∑ i : Fin (m + 1), (w i - (u i + t * e0_fun i)) ^ 2 ≤ δ ^ 2 := by
        have h2 : (((m + 1 : ℕ) : ℝ) ^ 2) * (2 * η) ^ 2 = δ ^ 4 := by
          dsimp only [η]
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hm1]
        have h3 : δ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hδ_pos.le hD_small.le 2
        have h4 : δ ^ 4 ≤ 2 * (D ^ 2 * δ ^ 2) := by
          have hsq : δ ^ 4 ≤ D ^ 2 * δ ^ 2 := by
            calc δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
              _ ≤ D ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg δ)
          have hnn : 0 ≤ D ^ 2 * δ ^ 2 := mul_nonneg (sq_nonneg D) (sq_nonneg δ)
          linarith
        have h5 : 2 * (D ^ 2 * ∑ i : Fin (m + 1), (w i - (u i + t * e0_fun i)) ^ 2) ≤
            2 * (D ^ 2 * δ ^ 2) := (hsum_le.trans_eq h2).trans h4
        have h2D : 0 < 2 * D ^ 2 := mul_pos two_pos (sq_pos_of_pos hD_pos)
        exact le_of_mul_le_mul_left (by linarith : (2 * D ^ 2) *
          (∑ i : Fin (m + 1), (w i - (u i + t * e0_fun i)) ^ 2) ≤ (2 * D ^ 2) * δ ^ 2) h2D
      rw [← Real.sqrt_sq hδ_pos.le]
      exact Real.sqrt_le_sqrt hperp_sq
    -- Extend `e₀` to an orthonormal basis `b` with `b 0 = e₀` and split `γ` into `t × y`.
    let v0 : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := fun i => if i = 0 then e₀ else 0
    have hv0_orth : Orthonormal ℝ (({0} : Set (Fin (m + 1))).domRestrict v0) := by
      refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hne => ?_⟩
      · have hi0 : i = 0 := mem_singleton_iff.1 hi
        simp [v0, hi0, he0_norm]
      · exact absurd (Subtype.ext
          ((mem_singleton_iff.1 hi).trans (mem_singleton_iff.1 hj).symm)) hne
    obtain ⟨b, hb0⟩ := hv0_orth.exists_orthonormalBasis_extension_of_card_eq
      ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)).trans (Fintype.card_fin (m + 1)).symm)
    have hb_zero : b 0 = e₀ := by simpa [v0] using hb0 0 (mem_singleton 0)
    -- Orthonormal coordinate map `Ψ (t, y) = ofLp (t • b 0 + ∑ r, y r • b r.succ)`.
    let Ψ_lin : ℝ × (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
      { toFun := fun p => WithLp.ofLp (p.1 • b 0 + ∑ r : Fin m, p.2 r • b r.succ)
        map_add' := fun p q => by
          ext i; simp [add_smul, Finset.sum_add_distrib]; ring
        map_smul' := fun s p => by
          have h : (s • p).1 • b 0 + ∑ r : Fin m, (s • p).2 r • b r.succ =
              s • (p.1 • b 0 + ∑ r : Fin m, p.2 r • b r.succ) := by
            simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, smul_add,
              smul_smul, Finset.smul_sum]
          change WithLp.ofLp ((s • p).1 • b 0 + ∑ r : Fin m, (s • p).2 r • b r.succ) =
            s • WithLp.ofLp (p.1 • b 0 + ∑ r : Fin m, p.2 r • b r.succ)
          rw [h]; rfl }
    have hΨ_cont : Continuous Ψ_lin := by
      have : (Ψ_lin : ℝ × (Fin m → ℝ) → Fin (m + 1) → ℝ) =
          fun p i => p.1 * (b 0).ofLp i + ∑ r : Fin m, p.2 r * (b r.succ).ofLp i := by
        ext p i; simp [Ψ_lin]
      rw [this]; refine continuous_pi fun i => ?_; fun_prop
    let ν : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 1
    have hΨ_mp : MeasurePreserving Ψ_lin ((gaussianReal 0 1).prod ν) γ := by
      have h1 : (Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1).map
          (fun x => WithLp.ofLp (∑ i : Fin (m + 1), x i • b i)) = γ := by
        have hstd := stdGaussian_eq_map_pi_orthonormalBasis b
        have hpi := map_pi_eq_stdGaussian (ι := Fin (m + 1))
        have hmeas_sum : Measurable (fun x : Fin (m + 1) → ℝ => ∑ i, x i • b i) := by
          have : Continuous (fun x : Fin (m + 1) → ℝ => ∑ i, x i • b i) := by fun_prop
          exact this.measurable
        have hmeas_ofLp : Measurable (WithLp.ofLp (p := 2) (V := Fin (m + 1) → ℝ)) :=
          (PiLp.continuous_ofLp 2 (fun _ : Fin (m + 1) => ℝ)).measurable
        have hmeas_toLp : Measurable (WithLp.toLp 2 :
            (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin (m + 1))) :=
          (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).measurable
        calc (Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1).map
              (fun x => WithLp.ofLp (∑ i : Fin (m + 1), x i • b i))
            = ((Measure.pi fun _ => gaussianReal 0 1).map (fun x => ∑ i, x i • b i)).map
                WithLp.ofLp := (Measure.map_map hmeas_ofLp hmeas_sum).symm
          _ = ((Measure.pi fun _ => gaussianReal 0 1).map (WithLp.toLp 2)).map WithLp.ofLp := by
              rw [← hstd, hpi]
          _ = γ := by
              rw [Measure.map_map hmeas_ofLp hmeas_toLp]
              have hid : (WithLp.ofLp (p := 2) (V := Fin (m + 1) → ℝ)) ∘ WithLp.toLp 2 = id :=
                funext fun _ => rfl
              rw [hid, Measure.map_id]
      have hcomp : (Ψ_lin : ℝ × (Fin m → ℝ) → Fin (m + 1) → ℝ) =
          (fun x => WithLp.ofLp (∑ i : Fin (m + 1), x i • b i)) ∘
          (fun p : ℝ × (Fin m → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
        ext ⟨t, y⟩ i
        simp [Ψ_lin, Fin.sum_univ_succ]
      refine ⟨hΨ_cont.measurable, ?_⟩
      have hcons := measurePreserving_finCons_gaussianReal m
      have hmeas_sum' : Measurable (fun x : Fin (m + 1) → ℝ => WithLp.ofLp (∑ i, x i • b i)) := by
        have : Continuous (fun x : Fin (m + 1) → ℝ => WithLp.ofLp (∑ i, x i • b i)) :=
          (PiLp.continuous_ofLp 2 _).comp (by fun_prop)
        exact this.measurable
      rw [hcomp, ← Measure.map_map hmeas_sum' hcons.measurable, hcons.map_eq, h1]
    -- Define the 1D polynomial `p(t) = Q(u_⊥ + t • e₀)` of degree `≤ k`.
    let u0_dot : ℝ := ∑ i : Fin (m + 1), u i * e0_fun i
    let u_perp : Fin (m + 1) → ℝ := fun i => u i - u0_dot * e0_fun i
    obtain ⟨p, hp_deg, hp_eval⟩ := exists_poly_multilinear_line c hdeg u_perp e0_fun
    -- Every `(t, y) ∈ S := Ψ_lin ⁻¹' K` has `|Q (Ψ_lin (t, y)) - p.eval t| ≤ ε_gap / 4`.
    let S : Set (ℝ × (Fin m → ℝ)) := Ψ_lin ⁻¹' K
    have hS_meas : MeasurableSet S := hK_meas.preimage hΨ_cont.measurable
    have hS_conv : Convex ℝ S := hKconv.linear_preimage Ψ_lin
    have happrox (t : ℝ) (y : Fin m → ℝ) (hmem : (t, y) ∈ S) :
        |Q (Ψ_lin (t, y)) - p.eval t| ≤ ε_gap / 4 := by
      let w : Fin (m + 1) → ℝ := Ψ_lin (t, y)
      have hwK : w ∈ K := hmem
      have hinner_w : ∑ i : Fin (m + 1), w i * e0_fun i = t := by
        have h1 : ⟪WithLp.toLp 2 w, b 0⟫ = t := by
          have hw_eq : WithLp.toLp 2 w = t • b 0 + ∑ r : Fin m, y r • b r.succ := by
            simp [w, Ψ_lin]
          rw [hw_eq, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
            b.orthonormal.1 0, sum_inner]
          have h0 : ∑ r : Fin m, ⟪y r • b r.succ, b 0⟫ = 0 :=
            Finset.sum_eq_zero fun r _ => by
              rw [inner_smul_left, b.orthonormal.2 (Fin.succ_ne_zero r)]; simp
          simp [h0]
        rw [hb_zero, EuclideanSpace.inner_eq_star_dotProduct] at h1
        simpa [dotProduct, e₀, mul_comm] using h1
      let t_rel : ℝ := ∑ i : Fin (m + 1), (w i - u i) * e0_fun i
      have ht_rel_eq : t_rel = t - u0_dot := by
        simp only [t_rel, u0_dot, sub_mul, Finset.sum_sub_distrib, hinner_w]
      have hline_eq (i : Fin (m + 1)) : u_perp i + t * e0_fun i = u i + t_rel * e0_fun i := by
        dsimp only [u_perp]; rw [ht_rel_eq]; ring
      have hdist_le : √(∑ i : Fin (m + 1), (w i - (u_perp i + t * e0_fun i)) ^ 2) ≤ δ := by
        simp_rw [hline_eq]; exact htube w hwK
      have hwR (i : Fin (m + 1)) : |w i| ≤ R + 1 := by
        have h1 := hKsub hwK i (mem_univ i); rw [abs_le]
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hlineR (i : Fin (m + 1)) : |u_perp i + t * e0_fun i| ≤ R + 1 := by
        have hcoord : |w i - (u_perp i + t * e0_fun i)| ≤ δ := by
          have h1 : (w i - (u_perp i + t * e0_fun i)) ^ 2 ≤
              ∑ j : Fin (m + 1), (w j - (u_perp j + t * e0_fun j)) ^ 2 :=
            Finset.single_le_sum
              (f := fun j : Fin (m + 1) => (w j - (u_perp j + t * e0_fun j)) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          have h2 := (Real.sqrt_le_sqrt h1).trans hdist_le
          rwa [Real.sqrt_sq_eq_abs] at h2
        have h1 := hKsub hwK i (mem_univ i)
        have hδ1 : δ ≤ 1 := min_le_left _ _
        rw [abs_le] at hcoord ⊢
        exact ⟨by linarith [h1.1, hcoord.2], by linarith [h1.2, hcoord.1]⟩
      rw [hp_eval t]
      calc |Q w - Q (fun i => u_perp i + t * e0_fun i)|
          ≤ Lip * √(∑ i : Fin (m + 1), (w i - (u_perp i + t * e0_fun i)) ^ 2) :=
            hLip_bound w _ hwR hlineR
        _ ≤ Lip * δ := mul_le_mul_of_nonneg_left hdist_le (by linarith)
        _ ≤ Lip * (ε_gap / (4 * Lip)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
        _ = ε_gap / 4 := by field_simp [(by linarith : Lip ≠ 0)]
    -- Conclude by the factored 1D Carbery–Wright reduction!
    have hprod := carbery_wright_gaussian_l1_1d_step hk hα hε0 hlam_sub hL1_sub hQ_cont hQ_int
      hK_meas hKconv hK_pos_enn hK_Q_gt hK_A_gt Ψ_lin hΨ_cont hΨ_mp p hp_deg happrox
    linarith

/-! ### Stage 4E & Stage 5: Gaussian Carbery–Wright, Biased Invariance, and Corollary B.2 -/

/-- Explicit constant for the Gaussian Carbery–Wright anti-concentration inequality (`k ≥ 1`). -/
noncomputable def cwGaussConst (k : ℕ) : ℝ :=
  (3 * (3 : ℝ) ^ k * cw1dConst k) ^ ((k : ℝ)⁻¹)

theorem cwGaussConst_pos (k : ℕ) : 0 < cwGaussConst k :=
  Real.rpow_pos_of_pos (by have := cw1dConst_pos k; positivity) _

/-- **Gaussian Carbery–Wright anti-concentration inequality**: for any degree-`k` (`1 ≤ k`)
multilinear polynomial `Q` on `ℝ^n` with `∑ S, c S ^ 2 > 0` and any `α > 0`,
`Pr_{G ~ N(0, I)}[|Q(G)| ≤ α] ≤ cwGaussConst k * (α / √(∑ S, c S ^ 2))^(1 / k)`. -/
theorem carbery_wright_gaussian {n k : ℕ} (hk : 1 ≤ k) (c : Finset (Fin n) → ℝ)
    (hdeg : ∀ S : Finset (Fin n), k < S.card → c S = 0)
    (hpos : 0 < ∑ S : Finset (Fin n), c S ^ 2) {α : ℝ} (hα : 0 < α) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
        {x : Fin n → ℝ | |multilinearEval c x| ≤ α} ≤
      cwGaussConst k * (α / √(∑ S : Finset (Fin n), c S ^ 2)) ^ ((k : ℝ)⁻¹) := by
  have hl1 := integral_abs_multilinearEval_ge_of_sq c hdeg
  have hcw := carbery_wright_gaussian_l1 hk c hdeg hα
  set p := (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
    {x : Fin n → ℝ | |multilinearEval c x| ≤ α}
  set σ := √(∑ S : Finset (Fin n), c S ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.2 hpos
  have hp_nn : 0 ≤ p := measureReal_nonneg
  have hpow_le : p ^ k ≤ 3 * (3 : ℝ) ^ k * cw1dConst k * (α / σ) := by
    have h1 : p ^ k * ((1 / (3 * (3 : ℝ) ^ k)) * σ) ≤ cw1dConst k * α :=
      (mul_le_mul_of_nonneg_left hl1 (pow_nonneg hp_nn k)).trans hcw
    have h2 : (0 : ℝ) < 3 * (3 : ℝ) ^ k := by positivity
    rw [mul_div_assoc', le_div_iff₀ hσ_pos]
    have h3 : p ^ k * ((1 / (3 * (3 : ℝ) ^ k)) * σ) * (3 * (3 : ℝ) ^ k) = p ^ k * σ := by
      field_simp [h2.ne']
    nlinarith
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hrpow := Real.rpow_le_rpow (pow_nonneg hp_nn k) hpow_le (inv_nonneg.2 hk_posR.le)
  rw [← Real.rpow_natCast p k, ← Real.rpow_mul hp_nn, mul_inv_cancel₀ hk_posR.ne',
    Real.rpow_one, Real.mul_rpow (by have := cw1dConst_pos k; positivity) (by positivity)] at hrpow
  exact hrpow

/-- Shifted Gaussian Carbery–Wright bound: if `Var(Q) = ∑_{S ≠ ∅} c S ^ 2 ≥ 1`, then for every
`u : ℝ` and `α > 0`, `Pr[|Q(G) - u| ≤ α] ≤ cwGaussConst k * α ^ (1 / k)`. -/
theorem carbery_wright_gaussian_shift {n k : ℕ} (hk : 1 ≤ k) (c : Finset (Fin n) → ℝ)
    (hdeg : ∀ S : Finset (Fin n), k < S.card → c S = 0)
    (hvar : 1 ≤ ∑ S ∈ Finset.univ.erase ∅, c S ^ 2) (u : ℝ) {α : ℝ} (hα : 0 < α) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
        {x : Fin n → ℝ | |multilinearEval c x - u| ≤ α} ≤
      cwGaussConst k * α ^ ((k : ℝ)⁻¹) := by
  let c' : Finset (Fin n) → ℝ := Function.update c ∅ (c ∅ - u)
  have hdeg' : ∀ S : Finset (Fin n), k < S.card → c' S = 0 := fun S hS => by
    have hne : S ≠ ∅ := by intro h; rw [h] at hS; simp at hS
    simp only [c', Function.update_of_ne hne]; exact hdeg S hS
  have heval' (x : Fin n → ℝ) : multilinearEval c' x = multilinearEval c x - u := by
    rw [multilinearEval_def, multilinearEval_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
    have hrest : ∑ S ∈ Finset.univ.erase ∅, c' S * ∏ i ∈ S, x i =
        ∑ S ∈ Finset.univ.erase ∅, c S * ∏ i ∈ S, x i :=
      Finset.sum_congr rfl fun S hS => by
        simp [c', Function.update_of_ne (Finset.ne_of_mem_erase hS)]
    rw [hrest]; simp [c']
  have hsq_ge1 : 1 ≤ ∑ S : Finset (Fin n), c' S ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
    have hrest : ∑ S ∈ Finset.univ.erase ∅, c' S ^ 2 = ∑ S ∈ Finset.univ.erase ∅, c S ^ 2 :=
      Finset.sum_congr rfl fun S hS => by
        simp [c', Function.update_of_ne (Finset.ne_of_mem_erase hS)]
    rw [hrest]; linarith [sq_nonneg (c' ∅)]
  have h1 := carbery_wright_gaussian hk c' hdeg' (lt_of_lt_of_le zero_lt_one hsq_ge1) hα
  simp_rw [heval'] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (cwGaussConst_pos k).le)
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  exact div_le_self hα.le (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hsq_ge1)

/-- **Biased Invariance Principle**: for `p ∈ [λ, 1 - λ]`, `ε`-regular degree-`k` (`1 ≤ k`)
multilinear `Q` with `Var(Q) = 1`, the `p`-biased and Gaussian CDFs differ by at most
`C(λ, k) * ε ^ (1 / (3k + 1))` (uniformly in `u : ℝ`). -/
theorem biased_invariance_principle {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} {p : ℝ}, lam ≤ p → p ≤ 1 - lam →
        ∀ (c : Finset (Fin n) → ℝ),
          (∀ S : Finset (Fin n), k < S.card → c S = 0) →
          ∑ S with S ≠ ∅, c S ^ 2 = 1 →
          ∀ {ε : ℝ}, 0 < ε →
            (∑ i : Fin n, multilinearInfluence c i ^ 2 ≤
              ε ^ 2 * (∑ i : Fin n, multilinearInfluence c i) ^ 2) →
            ∀ u : ℝ,
              |(Measure.pi fun _ : Fin n => biasedChiMeasure p).real
                  {x | multilinearEval c x ≤ u} -
                (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
                  {x | multilinearEval c x ≤ u}| ≤
                C * ε ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹) := by
  obtain ⟨K_invar, hK_pos, hcdf⟩ :=
    biased_regular_cdf_bounds (lam := lam / 2) (by linarith) (by linarith) k
  let C : ℝ := cwGaussConst k + K_invar
  have hC_pos : 0 < C := add_pos (cwGaussConst_pos k) hK_pos
  refine ⟨C, hC_pos, fun {n p} hp_lo hp_hi c hdeg hvar {ε} hε hreg u => ?_⟩
  have hvar_erase : 1 ≤ ∑ S ∈ Finset.univ.erase ∅, c S ^ 2 := by
    have heq : Finset.univ.erase (∅ : Finset (Fin n)) = Finset.univ.filter (· ≠ ∅) := by
      ext S; simp [Finset.mem_erase]
    rw [heq, hvar]
  let η : ℝ := ε ^ ((k : ℝ) / ((3 * k + 1 : ℕ) : ℝ))
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hε _
  have hcdfs := hcdf (p := p) (by linarith) (by linarith) c hdeg hvar hε.le hreg u hη_pos
  have hη_exp1 : η ^ ((k : ℝ)⁻¹) = ε ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹) := by
    dsimp only [η]
    rw [← Real.rpow_mul hε.le]
    congr 1
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp [hk_ne]
  have hη_exp2 : ε / η ^ 3 = ε ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹) := by
    calc ε / η ^ 3
        = ε ^ (1 : ℝ) / (ε ^ ((k : ℝ) / ((3 * k + 1 : ℕ) : ℝ))) ^ ((3 : ℕ) : ℝ) := by
          dsimp only [η]; rw [Real.rpow_one, Real.rpow_natCast]
      _ = ε ^ (1 : ℝ) / ε ^ (((k : ℝ) / ((3 * k + 1 : ℕ) : ℝ)) * ((3 : ℕ) : ℝ)) := by
          rw [← Real.rpow_mul hε.le]
      _ = ε ^ (1 - ((k : ℝ) / ((3 * k + 1 : ℕ) : ℝ)) * ((3 : ℕ) : ℝ)) := (Real.rpow_sub hε _ _).symm
      _ = ε ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹) := by
          congr 1
          have hden : ((3 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast; field_simp [hden]; ring
  let γ := Measure.pi fun _ : Fin n => gaussianReal 0 1
  have hQ_cont : Continuous (multilinearEval c) := continuous_multilinearEval c
  have hband_hi : γ.real {x | multilinearEval c x ≤ u + η} - γ.real {x | multilinearEval c x ≤ u} ≤
      cwGaussConst k * η ^ ((k : ℝ)⁻¹) := by
    have hsub : {x | multilinearEval c x ≤ u + η} \ {x | multilinearEval c x ≤ u} ⊆
        {x | |multilinearEval c x - u| ≤ η} := by
      intro x hx; simp only [Set.mem_sdiff, mem_ofPred_eq, not_le] at hx ⊢
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hdiff : γ.real {x | multilinearEval c x ≤ u + η} - γ.real {x | multilinearEval c x ≤ u} =
        γ.real ({x | multilinearEval c x ≤ u + η} \ {x | multilinearEval c x ≤ u}) := by
      symm
      exact measureReal_sdiff (fun x hx => by simp only [mem_ofPred_eq] at hx ⊢; linarith)
        (measurableSet_le hQ_cont.measurable measurable_const)
    rw [hdiff]
    exact (measureReal_mono hsub (measure_ne_top γ _)).trans
      (carbery_wright_gaussian_shift hk c hdeg hvar_erase u hη_pos)
  have hband_lo : γ.real {x | multilinearEval c x ≤ u} - γ.real {x | multilinearEval c x ≤ u - η} ≤
      cwGaussConst k * η ^ ((k : ℝ)⁻¹) := by
    have hsub : {x | multilinearEval c x ≤ u} \ {x | multilinearEval c x ≤ u - η} ⊆
        {x | |multilinearEval c x - u| ≤ η} := by
      intro x hx; simp only [Set.mem_sdiff, mem_ofPred_eq, not_le] at hx ⊢
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hdiff : γ.real {x | multilinearEval c x ≤ u} - γ.real {x | multilinearEval c x ≤ u - η} =
        γ.real ({x | multilinearEval c x ≤ u} \ {x | multilinearEval c x ≤ u - η}) := by
      symm
      exact measureReal_sdiff (fun x hx => by simp only [mem_ofPred_eq] at hx ⊢; linarith)
        (measurableSet_le hQ_cont.measurable measurable_const)
    rw [hdiff]
    exact (measureReal_mono hsub (measure_ne_top γ _)).trans
      (carbery_wright_gaussian_shift hk c hdeg hvar_erase u hη_pos)
  have hK_err : K_invar * ε / η ^ 3 = K_invar * ε ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹) := by
    rw [mul_div_assoc, hη_exp2]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := hcdfs.2
    dsimp only [C]
    rw [← hη_exp1, hK_err] at *
    linarith
  · have h1 := hcdfs.1
    dsimp only [C]
    rw [← hη_exp1, hK_err] at *
    linarith

/-- **Corollary B.2** (*Hypercube Anti-Concentration*, `s.ptfs-low-degree-concentration.tex:59-67`):
for `p ∈ [λ, 1 - λ]`, `ε`-regular degree-`k` (`1 ≤ k`) multilinear `Q` with `Var(Q) = 1`,
any center `u : ℝ`, and any `α > 0`,
`Pr_{x ~ μ_p}[|Q(x) - u| ≤ α] ≤ C(λ, k) * (α^(1 / k) + ε^(1 / (3k + 1)))`. -/
theorem hypercube_anticoncentration {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} {p : ℝ}, lam ≤ p → p ≤ 1 - lam →
        ∀ (c : Finset (Fin n) → ℝ),
          (∀ S : Finset (Fin n), k < S.card → c S = 0) →
          ∑ S with S ≠ ∅, c S ^ 2 = 1 →
          ∀ {ε : ℝ}, 0 < ε →
            (∑ i : Fin n, multilinearInfluence c i ^ 2 ≤
              ε ^ 2 * (∑ i : Fin n, multilinearInfluence c i) ^ 2) →
            ∀ (u : ℝ) {α : ℝ}, 0 < α →
              (Measure.pi fun _ : Fin n => biasedChiMeasure p).real
                  {x | |multilinearEval c x - u| ≤ α} ≤
                C * (α ^ ((k : ℝ)⁻¹) + ε ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹)) := by
  obtain ⟨C₁, hC1_pos, hinv⟩ := biased_invariance_principle hlam hlam1 hk
  let C : ℝ := 2 * C₁ + 2 * cwGaussConst k
  have hC_pos : 0 < C := by have := cwGaussConst_pos k; positivity
  refine ⟨C, hC_pos, fun {n p} hp_lo hp_hi c hdeg hvar {ε} hε hreg u {α} hα => ?_⟩
  let μ := Measure.pi fun _ : Fin n => biasedChiMeasure p
  let γ := Measure.pi fun _ : Fin n => gaussianReal 0 1
  have hp0 : 0 < p := lt_of_lt_of_le hlam hp_lo
  have hp1 : p < 1 := lt_of_le_of_lt hp_hi (by linarith)
  have := isProbabilityMeasure_biasedChiMeasure hp0.le hp1.le
  have hvar_erase : 1 ≤ ∑ S ∈ Finset.univ.erase ∅, c S ^ 2 := by
    have heq : Finset.univ.erase (∅ : Finset (Fin n)) = Finset.univ.filter (· ≠ ∅) := by
      ext S; simp [Finset.mem_erase]
    rw [heq, hvar]
  have hQ_cont : Continuous (multilinearEval c) := continuous_multilinearEval c
  -- `{|Q - u| ≤ α} ⊆ {Q ≤ u + α} \ {Q ≤ u - 2α}` so we avoid strict-inequality edge cases!
  have hsub_μ : {x : Fin n → ℝ | |multilinearEval c x - u| ≤ α} ⊆
      {x | multilinearEval c x ≤ u + α} \ {x | multilinearEval c x ≤ u - 2 * α} := by
    intro x hx
    simp only [mem_ofPred_eq, Set.mem_sdiff, not_le] at hx ⊢
    rw [abs_le] at hx
    exact ⟨by linarith, by linarith⟩
  have hdiff_μ :
      μ.real ({x | multilinearEval c x ≤ u + α} \ {x | multilinearEval c x ≤ u - 2 * α}) =
      μ.real {x | multilinearEval c x ≤ u + α} - μ.real {x | multilinearEval c x ≤ u - 2 * α} :=
    measureReal_sdiff (fun x hx => by simp only [mem_ofPred_eq] at hx ⊢; linarith)
      (measurableSet_le hQ_cont.measurable measurable_const)
  have hdiff_γ :
      γ.real ({x | multilinearEval c x ≤ u + α} \ {x | multilinearEval c x ≤ u - 2 * α}) =
      γ.real {x | multilinearEval c x ≤ u + α} - γ.real {x | multilinearEval c x ≤ u - 2 * α} :=
    measureReal_sdiff (fun x hx => by simp only [mem_ofPred_eq] at hx ⊢; linarith)
      (measurableSet_le hQ_cont.measurable measurable_const)
  have hsub_γ : {x : Fin n → ℝ | multilinearEval c x ≤ u + α} \
      {x | multilinearEval c x ≤ u - 2 * α} ⊆
      {x | |multilinearEval c x - u| ≤ 2 * α} := by
    intro x hx; simp only [Set.mem_sdiff, mem_ofPred_eq, not_le] at hx ⊢
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have h1 := hinv hp_lo hp_hi c hdeg hvar hε hreg (u + α)
  have h2 := hinv hp_lo hp_hi c hdeg hvar hε hreg (u - 2 * α)
  rw [abs_le] at h1 h2
  have hγ_cw : γ.real {x | |multilinearEval c x - u| ≤ 2 * α} ≤
      2 * cwGaussConst k * α ^ ((k : ℝ)⁻¹) := by
    have hcw := carbery_wright_gaussian_shift hk c hdeg hvar_erase u (by positivity : 0 < 2 * α)
    rw [Real.mul_rpow (by norm_num) hα.le] at hcw
    have h2pow : (2 : ℝ) ^ ((k : ℝ)⁻¹) ≤ 2 := by
      calc (2 : ℝ) ^ ((k : ℝ)⁻¹) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (inv_le_one_of_one_le₀ (by exact_mod_cast hk))
        _ = 2 := Real.rpow_one 2
    calc γ.real {x | |multilinearEval c x - u| ≤ 2 * α}
        ≤ cwGaussConst k * ((2 : ℝ) ^ ((k : ℝ)⁻¹) * α ^ ((k : ℝ)⁻¹)) := hcw
      _ ≤ cwGaussConst k * (2 * α ^ ((k : ℝ)⁻¹)) := by
          gcongr; exact (cwGaussConst_pos k).le
      _ = 2 * cwGaussConst k * α ^ ((k : ℝ)⁻¹) := by ring
  have hμ_le : μ.real {x | |multilinearEval c x - u| ≤ α} ≤
      μ.real {x | multilinearEval c x ≤ u + α} - μ.real {x | multilinearEval c x ≤ u - 2 * α} := by
    rw [← hdiff_μ]
    exact measureReal_mono hsub_μ (measure_ne_top μ _)
  have hγ_le :
      γ.real {x | multilinearEval c x ≤ u + α} - γ.real {x | multilinearEval c x ≤ u - 2 * α} ≤
      2 * cwGaussConst k * α ^ ((k : ℝ)⁻¹) := by
    rw [← hdiff_γ]
    exact (measureReal_mono hsub_γ (measure_ne_top γ _)).trans hγ_cw
  have hpow1_nn : 0 ≤ α ^ ((k : ℝ)⁻¹) := by positivity
  have hpow2_nn : 0 ≤ ε ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹) := by positivity
  dsimp only [C]
  nlinarith [cwGaussConst_pos k]

end Papers.arxiv_2604_22742

