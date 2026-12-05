module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.LinearResponse
public import Papers.arxiv_2605_10507.NEMD.ErrorAndSynthetic

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Green–Kubo Truncation and Statistical Error (§5.1.1)

This module formalizes Section 5.1.1 (`\label{sec:time_GK}`, lines 1261–1337) of
`arXiv:2605.10507` (`noneq_review.tex`) under standard Lean axioms:

* Empirical Green–Kubo estimator `gkEstimator` (`\label{eq:green_kubo_estimator}`, L1273) and its
  expectation `gkEstimator_expectation_eq`.
* Exponential truncation bias bounds `gk_truncation_bias_le` and
  `gkEstimator_truncation_bias_le` (`\label{eq:truncation_bias}`, L1316).
* Diffusion carré du champ `gkCarreDuChamp`, Poisson–Itô trajectory decomposition
  `gk_poisson_ito_ae_eq` (L1324–1325), and stationary carré du champ identity
  `integral_gkCarreDuChamp_eq_two_mul_integral_mul` (L1336).
* Single-trajectory second-moment scaling `gk_single_traj_second_moment_limit` (L1330–1336) and
  linear-in-horizon empirical variance scaling `gk_estimator_var_limit`
  (`\label{eq:var_green_kubo}`, L1320).

## Main declarations

* `Papers.«arxiv-2605.10507».gkEstimator`, `Papers.«arxiv-2605.10507».gkEstimator_expectation_eq`,
  `Papers.«arxiv-2605.10507».gk_truncation_bias_le`,
  `Papers.«arxiv-2605.10507».gkEstimator_truncation_bias_le`,
  `Papers.«arxiv-2605.10507».gkCarreDuChamp`, `Papers.«arxiv-2605.10507».gk_poisson_ito_ae_eq`,
  `Papers.«arxiv-2605.10507».integral_gkCarreDuChamp_eq_two_mul_integral_mul`,
  `Papers.«arxiv-2605.10507».gk_single_traj_second_moment_limit`,
  `Papers.«arxiv-2605.10507».gkEstimator_memLp_two`,
  `Papers.«arxiv-2605.10507».gk_estimator_var_limit`.

## Source correspondence

* `noneq_review.tex` §5.1.1 (`\label{sec:time_GK}`, L1261–1337): `gkEstimator`,
  `gkEstimator_expectation_eq`, `gk_truncation_bias_le`, `gkEstimator_truncation_bias_le`,
  `gkCarreDuChamp`, `gk_poisson_ito_ae_eq`, `integral_gkCarreDuChamp_eq_two_mul_integral_mul`,
  `gk_single_traj_second_moment_limit`, `gkEstimator_memLp_two`, `gk_estimator_var_limit`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology Asymptotics Matrix InnerProductSpace

namespace Papers.arxiv_2605_10507

section GreenKuboError

/-- Empirical Green–Kubo estimator
$\widehat{\alpha}_{K,T} = \frac{1}{K} \sum_{k=1}^K \int_0^T R(x_t^k) S(x_0^k)\,\mathrm{d}t$
over $K$ trajectory realizations up to finite integration horizon $T$. -/
noncomputable def gkEstimator {E : Type*} (K : ℕ) (T : ℝ) (R S : E → ℝ)
    (x : Fin K → ℝ → E) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ t in (0 : ℝ)..T, R (x k t) * S (x k 0)

lemma gkEstimator_def {E : Type*} (K : ℕ) (T : ℝ) (R S : E → ℝ) :
    gkEstimator K T R S = fun x ↦
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ t in (0 : ℝ)..T, R (x k t) * S (x k 0) := by
  ext x; rw [gkEstimator]

@[simp, grind =]
lemma gkEstimator_apply {E : Type*} (K : ℕ) (T : ℝ) (R S : E → ℝ) (x : Fin K → ℝ → E) :
    gkEstimator K T R S x =
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ t in (0 : ℝ)..T, R (x k t) * S (x k 0) := by
  rw [gkEstimator]

private lemma integral_exp_neg_mul_Ioi {κ : ℝ} (hκ : 0 < κ) (T : ℝ) :
    ∫ t in Set.Ioi T, Real.exp (-κ * t) = Real.exp (-κ * T) / κ := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-κ * t)) (Set.Ioi T) :=
    (exp_neg_integrableOn_Ioi T hκ).congr_fun (fun _ _ ↦ by ring_nf) measurableSet_Ioi
  have hderiv : ∀ t ∈ Set.Ioi T,
      HasDerivAt (fun x : ℝ ↦ -κ⁻¹ * Real.exp (-κ * x)) (Real.exp (-κ * t)) t := fun t _ ↦ by
    have h := ((hasDerivAt_id t).const_mul (-κ)).exp.const_mul (-κ⁻¹)
    exact h.congr_deriv (by
      have hκ_ne : κ ≠ 0 := hκ.ne'
      simp only [id_eq, mul_one]
      field_simp [hκ_ne])
  have hcont : ContinuousWithinAt (fun x : ℝ ↦ -κ⁻¹ * Real.exp (-κ * x)) (Set.Ici T) T :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      |>.continuousWithinAt
  have hlim : Tendsto (fun x : ℝ ↦ -κ⁻¹ * Real.exp (-κ * x)) atTop (𝓝 0) := by
    have he : Tendsto (fun x : ℝ ↦ Real.exp (-κ * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
    simpa [mul_zero] using he.const_mul (-κ⁻¹)
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  rw [hval]
  ring

private lemma tendsto_finsetSum {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert j s hj ih =>
    have h1 := hf j (Finset.mem_insert_self j s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert hj] using h1.add h2

/-- Expectation of `gkEstimator` over $K > 0$ realizations whose two-time equilibrium correlation
equals $\langle s, e^{t \mathcal{L}_0} r \rangle_{L^2(\pi)}$ for $t \in (0, T]$. -/
theorem gkEstimator_expectation_eq {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (π : Measure E) [IsFiniteMeasure π] (P : Measure Ω) [SFinite P]
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    (r s : zeroMeanL2 π) {K : ℕ} (hK : 0 < K) {T : ℝ} (hT : 0 ≤ T)
    (R S : E → ℝ) (X : Fin K → ℝ → Ω → E)
    (hint : ∀ k : Fin K,
      Integrable (fun p : ℝ × Ω ↦ R (X k p.1 p.2) * S (X k 0 p.2))
        ((volume.restrict (Set.Ioc 0 T)).prod P))
    (hcorr : ∀ k : Fin K, ∀ t ∈ Set.Ioc 0 T,
      ∫ ω, R (X k t ω) * S (X k 0 ω) ∂P =
        ⟪(s : Lp ℝ 2 π), ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ) :
    Integrable (fun ω ↦ gkEstimator K T R S (fun k t ↦ X k t ω)) P ∧
      ∫ ω, gkEstimator K T R S (fun k t ↦ X k t ω) ∂P =
        ∫ t in Set.Ioc 0 T,
          ⟪(s : Lp ℝ 2 π), ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ := by
  have hk_int (k : Fin K) :
      Integrable (fun ω ↦ ∫ t in (0 : ℝ)..T, R (X k t ω) * S (X k 0 ω)) P := by
    simp_rw [intervalIntegral.integral_of_le hT]
    exact (hint k).integral_prod_right
  have hk_eq (k : Fin K) :
      ∫ ω, (∫ t in (0 : ℝ)..T, R (X k t ω) * S (X k 0 ω)) ∂P =
        ∫ t in Set.Ioc 0 T,
          ⟪(s : Lp ℝ 2 π), ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ := by
    simp_rw [intervalIntegral.integral_of_le hT]
    rw [← integral_prod_symm _ (hint k), integral_prod _ (hint k)]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hcorr k t ht
  have hest_int : Integrable (fun ω ↦ gkEstimator K T R S (fun k t ↦ X k t ω)) P := by
    simp_rw [gkEstimator_apply]
    exact (integrable_finsetSum Finset.univ fun k _ ↦ hk_int k).const_mul (K : ℝ)⁻¹
  refine ⟨hest_int, ?_⟩
  simp_rw [gkEstimator_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hk_int k]
  simp_rw [hk_eq]
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hK_ne]

/-- Exponential truncation bias bound for the Green–Kubo semigroup correlation integral:
under $\|e^{t \mathcal{L}_0}\| \le C e^{-\kappa t}$ on $L^2_0(\pi)$ with $\kappa > 0$,
truncating $\int_0^{+\infty} \langle s, e^{t \mathcal{L}_0} r \rangle\,\mathrm{d}t$ at $T \ge 0$
incurs an error at most $(C / \kappa) \|r\|_{L^2(\pi)} \|s\|_{L^2(\pi)} e^{-\kappa T}$. -/
theorem gk_truncation_bias_le {E : Type*} [MeasurableSpace E] (π : Measure E) [IsFiniteMeasure π]
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C)
    (r s : zeroMeanL2 π) {T : ℝ} (hT : 0 ≤ T) :
    |(∫ t in Set.Ioc 0 T,
          ⟪(s : Lp ℝ 2 π), ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ) -
        ∫ t in Set.Ioi (0 : ℝ),
          ⟪(s : Lp ℝ 2 π), ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ| ≤
      (C / κ) * ‖(r : Lp ℝ 2 π)‖ * ‖(s : Lp ℝ 2 π)‖ * Real.exp (-κ * T) := by
  let f : ℝ → ℝ := fun t ↦
    ⟪(s : Lp ℝ 2 π), ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ
  have hf_int : IntegrableOn f (Set.Ioi 0) :=
    (greenKubo_semigroup_eq_resolvent π T₀ hκ hb (s : Lp ℝ 2 π) r).2.1
  have hsplit : (∫ t in Set.Ioc 0 T, f t) + (∫ t in Set.Ioi T, f t) =
      ∫ t in Set.Ioi (0 : ℝ), f t := by
    have hunion : Set.Ioc (0 : ℝ) T ∪ Set.Ioi T = Set.Ioi 0 := by
      ext t; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]; constructor
      · rintro (⟨ht, _⟩ | ht) <;> linarith
      · intro ht; by_cases htT : t ≤ T
        · exact Or.inl ⟨ht, htT⟩
        · exact Or.inr (lt_of_not_ge htT)
    rw [← hunion] at hf_int ⊢
    exact (setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hf_int.mono_set Set.subset_union_left) (hf_int.mono_set Set.subset_union_right)).symm
  have hdiff : |(∫ t in Set.Ioc 0 T, f t) - ∫ t in Set.Ioi (0 : ℝ), f t| =
      |∫ t in Set.Ioi T, f t| := by
    rw [← hsplit]; ring_nf; exact abs_neg _
  have hbd : ∀ t ∈ Set.Ioi T, |f t| ≤ (‖(s : Lp ℝ 2 π)‖ * (C * ‖(r : Lp ℝ 2 π)‖)) *
      Real.exp (-κ * t) := fun t ht ↦ by
    have hcs : |f t| ≤ ‖(s : Lp ℝ 2 π)‖ * ‖((T₀.realOperator t r : zeroMeanL2 π) :
        Lp ℝ 2 π)‖ := abs_real_inner_le_norm _ _
    have hop : ‖T₀.realOperator t r‖ ≤ C * Real.exp (-κ * t) * ‖r‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hb.bound t (hT.trans ht.le)) (norm_nonneg _))
    have hrr : ‖(r : Lp ℝ 2 π)‖ = ‖r‖ := rfl
    calc |f t| ≤ ‖(s : Lp ℝ 2 π)‖ * ‖T₀.realOperator t r‖ := hcs
      _ ≤ ‖(s : Lp ℝ 2 π)‖ * (C * Real.exp (-κ * t) * ‖r‖) :=
          mul_le_mul_of_nonneg_left hop (norm_nonneg _)
      _ = ‖(s : Lp ℝ 2 π)‖ * (C * ‖(r : Lp ℝ 2 π)‖) * Real.exp (-κ * t) := by rw [hrr]; ring
  have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-κ * t)) (Set.Ioi T) :=
    (exp_neg_integrableOn_Ioi T hκ).congr_fun (fun _ _ ↦ by ring_nf) measurableSet_Ioi
  rw [hdiff]
  have hf_int_T : IntegrableOn f (Set.Ioi T) := hf_int.mono_set (Set.Ioi_subset_Ioi hT)
  calc |∫ t in Set.Ioi T, f t|
      ≤ ∫ t in Set.Ioi T, |f t| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Set.Ioi T,
          (‖(s : Lp ℝ 2 π)‖ * (C * ‖(r : Lp ℝ 2 π)‖)) * Real.exp (-κ * t) :=
        setIntegral_mono_on hf_int_T.abs (hexp_int.const_mul _) measurableSet_Ioi hbd
    _ = ‖(s : Lp ℝ 2 π)‖ * (C * ‖(r : Lp ℝ 2 π)‖) * (Real.exp (-κ * T) / κ) := by
        rw [integral_const_mul, integral_exp_neg_mul_Ioi hκ T]
    _ = (C / κ) * ‖(r : Lp ℝ 2 π)‖ * ‖(s : Lp ℝ 2 π)‖ * Real.exp (-κ * T) := by ring

/-- Exponential truncation bias of the empirical estimator `gkEstimator` relative to the exact
transport coefficient $\alpha = \langle s, -\mathcal{L}_0^{-1} r \rangle_{L^2(\pi)}$. -/
theorem gkEstimator_truncation_bias_le {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (π : Measure E) [IsFiniteMeasure π] (P : Measure Ω) [SFinite P]
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C)
    (r s : zeroMeanL2 π) {K : ℕ} (hK : 0 < K) {T : ℝ} (hT : 0 ≤ T)
    (R S : E → ℝ) (X : Fin K → ℝ → Ω → E)
    (hint : ∀ k : Fin K,
      Integrable (fun p : ℝ × Ω ↦ R (X k p.1 p.2) * S (X k 0 p.2))
        ((volume.restrict (Set.Ioc 0 T)).prod P))
    (hcorr : ∀ k : Fin K, ∀ t ∈ Set.Ioc 0 T,
      ∫ ω, R (X k t ω) * S (X k 0 ω) ∂P =
        ⟪(s : Lp ℝ 2 π), ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ) :
    |(∫ ω, gkEstimator K T R S (fun k t ↦ X k t ω) ∂P) -
        ⟪(s : Lp ℝ 2 π),
          ((-generatorInverse T₀ hκ hb r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ| ≤
      (C / κ) * ‖(r : Lp ℝ 2 π)‖ * ‖(s : Lp ℝ 2 π)‖ * Real.exp (-κ * T) := by
  rw [(gkEstimator_expectation_eq π P T₀ r s hK hT R S X hint hcorr).2]
  have hres := (greenKubo_semigroup_eq_resolvent π T₀ hκ hb (s : Lp ℝ 2 π) r).2.2.1
  have hinv_eq : (-generatorInverse T₀ hκ hb r : zeroMeanL2 π) =
      T₀.resolvent hb 0 (neg_lt_zero.mpr hκ) r := by
    rw [generatorInverse_apply_eq_neg_integral, neg_neg,
      T₀.resolvent_apply hb 0 (neg_lt_zero.mpr hκ) r]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp
  rw [hinv_eq, ← hres]
  exact gk_truncation_bias_le π T₀ hκ hb r s hT

/-- Diffusion carré du champ $\Gamma_{\mathcal{R}}(x) = |\sigma(x)^\top \nabla \mathcal{R}(x)|^2$
associated with volatility matrix $\sigma$ and Poisson solution $\mathcal{R}$. -/
noncomputable def gkCarreDuChamp {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (ℛ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  nemdSqNorm ((σ x)ᵀ.mulVec (nemdGrad ℛ x))

lemma gkCarreDuChamp_def {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (ℛ : (Fin d → ℝ) → ℝ) :
    gkCarreDuChamp σ ℛ = fun x ↦ nemdSqNorm ((σ x)ᵀ.mulVec (nemdGrad ℛ x)) := by
  ext x; rw [gkCarreDuChamp]

@[simp, grind =]
lemma gkCarreDuChamp_apply {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (ℛ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    gkCarreDuChamp σ ℛ x = nemdSqNorm ((σ x)ᵀ.mulVec (nemdGrad ℛ x)) := by
  rw [gkCarreDuChamp]

/-- Almost-sure Itô–Poisson decomposition of the scaled Green–Kubo trajectory integral:
when $-\mathcal{L}_0 \mathcal{R} = R$ and $\mathcal{R} \circ X$ is an Itô process,
$T^{-1/2} \int_0^T R(X_t) S(X_0)\,\mathrm{d}t$ decomposes into the boundary increment
$T^{-1/2} S(X_0)(\mathcal{R}(X_0) - \mathcal{R}(X_T))$ plus the scaled stochastic integral
$T^{-1/2} S(X_0) \sum_{k=1}^m \int_0^T (\sigma(X_s)^\top \nabla \mathcal{R}(X_s))_k\,
\mathrm{d}W_s^k$. -/
theorem gk_poisson_ito_ae_eq {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    {X : ℝ≥0 → Ω → Fin d → ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {R S ℛ : (Fin d → ℝ) → ℝ} {T : ℝ} (hT : 0 < T)
    (hpoisson : ∀ x,
      -multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ x = R x)
    (hℛ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ ℛ (X s ω)) (fun ω ↦ ℛ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X s ω))
      (fun k s ω ↦ ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) k)) :
    ∀ᵐ ω ∂P,
      (Real.sqrt T)⁻¹ * ∫ t in (0 : ℝ)..T, R (X t.toNNReal ω) * S (X 0 ω) =
        S (X 0 ω) / Real.sqrt T * (ℛ (X 0 ω) - ℛ (X T.toNNReal ω)) +
          S (X 0 ω) / Real.sqrt T * ∑ k : Fin m,
            (hW k).itoIntegral
              (fun s ω' ↦ ((σ (X s ω'))ᵀ.mulVec (nemdGrad ℛ (X s ω'))) k)
              T.toNNReal ω := by
  have ht_nn : 0 ≤ T := hT.le
  have ha_prod : Integrable (Function.uncurry fun s ω ↦
      multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X s ω))
      ((timeMeasure T.toNNReal).prod P) :=
    (hℛ_ito.brownianIntegrable_drift.memLp_timeMeasure T.toNNReal).integrable one_le_two
  filter_upwards [hℛ_ito.ae_eq T.toNNReal, ha_prod.prod_left_ae] with ω hω _
  have hdrift : ∫ s in Set.Ioc 0 T.toNNReal,
      multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X s ω) ∂nnvolume =
      -∫ s in (0 : ℝ)..T, R (X s.toNNReal ω) := by
    have heq : (fun s : ℝ≥0 ↦
        multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X s ω)) =
        fun s ↦ -R (X s ω) := by
      ext s; linarith [hpoisson (X s ω)]
    rw [heq, integral_Ioc_nnvolume_eq_intervalIntegral ht_nn, intervalIntegral.integral_neg]
  have hR_int_eq : ∫ s in (0 : ℝ)..T, R (X s.toNNReal ω) =
      ℛ (X 0 ω) - ℛ (X T.toNNReal ω) + ∑ k : Fin m,
        (hW k).itoIntegral
          (fun s ω' ↦ ((σ (X s ω'))ᵀ.mulVec (nemdGrad ℛ (X s ω'))) k) T.toNNReal ω := by
    linarith [hω, hdrift]
  rw [intervalIntegral.integral_mul_const, hR_int_eq]
  ring

private lemma isStronglyPredictable_const_init {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ 0] ξ) :
    IsStronglyPredictable ℱ (fun _ : ℝ≥0 ↦ ξ) :=
  StronglyAdapted.isStronglyPredictable_of_continuous
    (fun _ ↦ hξ.mono (ℱ.mono zero_le)) (fun _ ↦ continuous_const)

private lemma isStronglyPredictable_mul_init {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {ξ : Ω → ℝ} {H : ℝ≥0 → Ω → ℝ}
    (hξ : StronglyMeasurable[ℱ 0] ξ) (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun s ω ↦ ξ ω * H s ω) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change StronglyMeasurable (fun p : ℝ≥0 × Ω ↦
    Function.uncurry (fun _ : ℝ≥0 ↦ ξ) p * Function.uncurry H p)
  exact (isStronglyPredictable_const_init hξ).mul hH

private lemma itoIntegral_bdd_mul_zero_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ 0] ξ)
    {M : ℝ} (hM0 : 0 ≤ M) (hbdd : ∀ ω, |ξ ω| ≤ M) (t : ℝ≥0) :
    BrownianIntegrable ℱ P (fun s ω ↦ ξ ω * H s ω) ∧
      hW.itoIntegral (fun s ω ↦ ξ ω * H s ω) t =ᵐ[P] fun ω ↦ ξ ω * hW.itoIntegral H t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ ξ ω * H s ω) :=
    isStronglyPredictable_mul_init hξ hH.isStronglyPredictable
  have hξH : BrownianIntegrable ℱ P (fun s ω ↦ ξ ω * H s ω) := by
    refine ⟨hpred, fun S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    refine ((hH.memLp_timeMeasure S).norm.const_mul M).mono'
      (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbdd p.2) (abs_nonneg _)
  refine ⟨hξH, ?_⟩
  obtain ⟨n, τ, a, C, -, hτ, ha, hb, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  let ca (m j : ℕ) (ω : Ω) : ℝ := ξ ω * a m j ω
  have hca (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (τ m j)] (ca m j) := by
    let _ : MeasurableSpace Ω := ℱ (τ m j)
    exact (hξ.mono (ℱ.mono zero_le)).mul (ha m j hj)
  have ha₂ (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 P :=
    MemLp.of_bound ((ha m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m)
      (.of_forall fun ω ↦ hb m j hj ω)
  have hca₂ (m j : ℕ) (hj : j < n m) : MemLp (ca m j) 2 P :=
    MemLp.of_bound ((hca m j hj).mono (ℱ.le _)).aestronglyMeasurable (M * max (C m) 0)
      (.of_forall fun ω ↦ by
        dsimp only [ca]
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hbdd ω)
          ((Real.norm_eq_abs _ ▸ hb m j hj ω).trans (le_max_left _ _))
          (abs_nonneg _) hM0)
  have hsh_eq (m : ℕ) (u : ℝ≥0) (ω : Ω) :
      simpleHolding (τ m) (n m) (ca m) u ω = ξ ω * simpleHolding (τ m) (n m) (a m) u ω := by
    simp only [simpleHolding_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hu : u ∈ Set.Ioc (τ m j) (τ m (j + 1)) <;> simp [hu, ca]
  have hsg_eq (m : ℕ) (ω : Ω) :
      simpleGains (τ m) (n m) (ca m) W t ω = ξ ω * simpleGains (τ m) (n m) (a m) W t ω := by
    simp only [simpleGains_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [ca]; ring
  have hM_ca (m : ℕ) : MemLp (simpleGains (τ m) (n m) (ca m) W t) 2 P :=
    hW.memLp_simpleGains (hτ m).monotoneOn (hca m) (hca₂ m) t
  have hI1 : MemLp (hW.itoIntegral (fun s ω ↦ ξ ω * H s ω) t) 2 P :=
    hW.memLp_itoIntegral hc hξH t
  have hI2 : MemLp (fun ω ↦ ξ ω * hW.itoIntegral H t ω) 2 P := by
    refine ((hW.memLp_itoIntegral hc hH t).norm.const_mul M).mono'
      (((hξ.mono (ℱ.le 0)).aestronglyMeasurable).mul
        (hW.memLp_itoIntegral hc hH t).aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbdd ω) (abs_nonneg _)
  have herr_ca : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ m) (n m) (ca m) p.1 p.2 - ξ p.2 * H p.1 p.2) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have hle (m : ℕ) : eLpNorm
        (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (ca m) p.1 p.2 - ξ p.2 * H p.1 p.2) 2
          ((timeMeasure t).prod P) ≤
        ‖M‖ₑ * eLpNorm (fun p : ℝ≥0 × Ω ↦
          simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2 ((timeMeasure t).prod P) := by
      rw [← eLpNorm_const_smul M]
      have hsm_sh : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦
          simpleHolding (τ m) (n m) (ca m) p.1 p.2 - ξ p.2 * H p.1 p.2)
          ((timeMeasure t).prod P) := by
        have h1 : IsStronglyPredictable ℱ (simpleHolding (τ m) (n m) (ca m)) :=
          isStronglyPredictable_simpleHolding (hca m)
        exact ((h1.mono ℱ.predictable_le_prod).aestronglyMeasurable).sub
          (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
      refine eLpNorm_mono hsm_sh fun p ↦ ?_
      dsimp only [Pi.smul_apply, smul_eq_mul]
      rw [hsh_eq, ← mul_sub, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hM0]
      exact mul_le_mul_of_nonneg_right (hbdd p.2) (abs_nonneg _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul (herr t) (Or.inr eNorm_ne_top))
      (fun _ ↦ zero_le) hle
  have ht1 : Tendsto (fun m ↦ eLpNorm (simpleGains (τ m) (n m) (ca m) W t -
      hW.itoIntegral (fun s ω ↦ ξ ω * H s ω) t) 2 P) atTop (𝓝 0) :=
    (hW.isBrownianItoIntegral_itoIntegral hc hξH).tendsto_simpleGains t n τ ca
      (fun m ↦ (hτ m).monotoneOn) hca hca₂ herr_ca
  have ht2 : Tendsto (fun m ↦ eLpNorm (simpleGains (τ m) (n m) (ca m) W t -
      fun ω ↦ ξ ω * hW.itoIntegral H t ω) 2 P) atTop (𝓝 0) := by
    have hle (m : ℕ) : eLpNorm (simpleGains (τ m) (n m) (ca m) W t -
        fun ω ↦ ξ ω * hW.itoIntegral H t ω) 2 P ≤
        ‖M‖ₑ * eLpNorm (simpleGains (τ m) (n m) (a m) W t - hW.itoIntegral H t) 2 P := by
      rw [← eLpNorm_const_smul M]
      refine eLpNorm_mono ((hM_ca m).sub hI2).aestronglyMeasurable fun ω ↦ ?_
      dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsg_eq, ← mul_sub, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hM0]
      exact mul_le_mul_of_nonneg_right (hbdd ω) (abs_nonneg _)
    have hbase := (hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t n τ a
      (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr t)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul hbase (Or.inr eNorm_ne_top))
      (fun _ ↦ zero_le) hle
  have hLp_eq : hI1.toLp _ = hI2.toLp _ :=
    tendsto_nhds_unique
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hM_ca _ hI1).mpr ht1)
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hM_ca _ hI2).mpr ht2)
  have hcoe : (hI1.toLp _ : Ω → ℝ) =ᵐ[P] (hI2.toLp _ : Ω → ℝ) := by rw [hLp_eq]
  exact hI1.coeFn_toLp.symm.trans (hcoe.trans hI2.coeFn_toLp)

private lemma itoIntegral_mul_zero_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ 0] ξ)
    (hξH : BrownianIntegrable ℱ P (fun s ω ↦ ξ ω * H s ω)) (t : ℝ≥0) :
    hW.itoIntegral (fun s ω ↦ ξ ω * H s ω) t =ᵐ[P] fun ω ↦ ξ ω * hW.itoIntegral H t ω := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let A (N : ℕ) : Set Ω := {ω | |ξ ω| ≤ (N : ℝ)}
  have hA_meas (N : ℕ) : MeasurableSet[ℱ 0] (A N) :=
    measurableSet_le hξ.norm.measurable measurable_const
  let ξN (N : ℕ) : Ω → ℝ := (A N).indicator ξ
  have hξN_sm (N : ℕ) : StronglyMeasurable[ℱ 0] (ξN N) := hξ.indicator (hA_meas N)
  have hξN_bdd (N : ℕ) (ω : Ω) : |ξN N ω| ≤ (N : ℝ) := by
    dsimp only [ξN]
    by_cases hω : ω ∈ A N
    · rw [Set.indicator_of_mem hω]; exact hω
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact Nat.cast_nonneg N
  let σ (N : ℕ) : Ω → WithTop ℝ≥0 := fun ω ↦ if ω ∈ A N then ⊤ else (0 : WithTop ℝ≥0)
  have hσ (N : ℕ) : IsStoppingTime ℱ (σ N) := fun r ↦ by
    have heq : {ω | σ N ω ≤ (r : WithTop ℝ≥0)} = (A N)ᶜ := by
      ext ω; simp only [σ, Set.mem_ofPred_eq, Set.mem_compl_iff]
      by_cases hω : ω ∈ A N
      · rw [ite_eq_left hω]
        exact ⟨fun h ↦ absurd (eq_top_iff.mpr h) (WithTop.coe_ne_top (a := r)),
          fun h ↦ absurd hω h⟩
      · rw [ite_eq_right hω]
        exact ⟨fun _ ↦ hω, fun _ ↦ zero_le⟩
    rw [heq]
    exact (ℱ.mono zero_le _ (hA_meas N)).compl
  have hN_eq (N : ℕ) :
      ∀ᵐ ω ∂P, ω ∈ A N →
        hW.itoIntegral (fun s ω' ↦ ξ ω' * H s ω') t ω = ξ ω * hW.itoIntegral H t ω := by
    let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ ξ ω * H s ω
    have hstop := (hW.stoppedProcess_itoIntegral_indist hc hξH (hσ N)).ae_eq_eval t
    have hbdd_N := itoIntegral_bdd_mul_zero_ae_eq hW hc hH (hξN_sm N)
      (Nat.cast_nonneg N) (hξN_bdd N) t
    have hcongr := (hW.itoIntegral_congr_indist hc (hξH.ite_le (hσ N))
      hbdd_N.1.isStronglyPredictable fun S ↦ by
        rw [timeMeasure_eq_nnvolume_restrict]
        have hae_u : ∀ᵐ p : ℝ≥0 × Ω ∂((nnvolume.restrict (Set.Ioc 0 S)).prod P),
            p.1 ∈ Set.Ioc (0 : ℝ≥0) S := by
          have hs_meas : MeasurableSet {p : ℝ≥0 × Ω | p.1 ∈ Set.Ioc (0 : ℝ≥0) S} :=
            measurableSet_Ioc.preimage measurable_fst
          rw [Measure.ae_prod_iff_ae_ae hs_meas]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := S))]
            with u hu
          exact ae_of_all P fun _ ↦ hu
        filter_upwards [hae_u] with ⟨u, ω⟩ hu
        dsimp only [Function.uncurry, G, σ, ξN]
        by_cases hω : ω ∈ A N
        · simp only [ite_eq_left hω, ite_eq_left le_top, Set.indicator_of_mem hω]
        · have hu_not : ¬ ((u : WithTop ℝ≥0) ≤ (0 : WithTop ℝ≥0)) := by
            change ¬ ((u : WithTop ℝ≥0) ≤ ((0 : ℝ≥0) : WithTop ℝ≥0))
            rw [WithTop.coe_le_coe]; exact not_le.mpr hu.1
          simp only [ite_eq_right hω, ite_eq_right hu_not, Set.indicator_of_notMem hω,
            zero_mul]).ae_eq_eval t
    filter_upwards [hstop, hcongr, hbdd_N.2] with ω hs hc_eq hb_eq hωA
    have hsp : stoppedProcess (hW.itoIntegral G) (σ N) t ω = hW.itoIntegral G t ω :=
      stoppedProcess_eq_of_le (by dsimp only [σ]; rw [ite_eq_left hωA]; exact le_top)
    have hξ_eq : ξN N ω = ξ ω := Set.indicator_of_mem hωA ξ
    rw [← hsp, hs]
    exact (hc_eq.trans hb_eq).trans (by rw [hξ_eq])
  filter_upwards [ae_all_iff.mpr hN_eq] with ω hω
  exact hω ⌈|ξ ω|⌉₊ (Nat.le_ceil |ξ ω|)

/-- Stationary carré du champ identity
$\int \Gamma_{\mathcal{R}}\,\mathrm{d}\pi = 2 \int R \mathcal{R}\,\mathrm{d}\pi$
proved directly from the multi-Brownian Itô integration-by-parts formula on the stationary
equilibrium process. -/
theorem integral_gkCarreDuChamp_eq_two_mul_integral_mul {d m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → Fin d → ℝ} {π : Measure (Fin d → ℝ)}
    (hlaw : ∀ t : ℝ≥0, HasLaw (X t) π P)
    {b : (Fin d → ℝ) → Fin d → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {R ℛ : (Fin d → ℝ) → ℝ} (hR_lp : MemLp R 2 π) (hℛ_lp : MemLp ℛ 2 π)
    (hΓ_int : Integrable (gkCarreDuChamp σ ℛ) π)
    (hpoisson : ∀ x,
      -multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ x = R x)
    (hℛ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ ℛ (X s ω)) (fun ω ↦ ℛ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X s ω))
      (fun k s ω ↦ ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) k)) :
    ∫ x, gkCarreDuChamp σ ℛ x ∂π = 2 * ∫ x, R x * ℛ x ∂π := by
  have hibp := hℛ_ito.integral_mul_sub_eq hW_cont hW_orth hℛ_ito 1
  have hlhs0 : (∫ ω, ℛ (X 1 ω) * ℛ (X 1 ω) ∂P) - ∫ ω, ℛ (X 0 ω) * ℛ (X 0 ω) ∂P = 0 := by
    have hsq_aesm : AEStronglyMeasurable (fun x ↦ ℛ x * ℛ x) π :=
      (hℛ_lp.integrable_mul hℛ_lp).aestronglyMeasurable
    have h1 : ∫ ω, ℛ (X 1 ω) * ℛ (X 1 ω) ∂P = ∫ x, ℛ x * ℛ x ∂π :=
      (hlaw 1).integral_comp hsq_aesm
    have h0 : ∫ ω, ℛ (X 0 ω) * ℛ (X 0 ω) ∂P = ∫ x, ℛ x * ℛ x ∂π :=
      (hlaw 0).integral_comp hsq_aesm
    rw [h1, h0, sub_self]
  have hint_ibp := hℛ_ito.integrable_ibp_integrand hW_cont hℛ_ito 1
  rw [hlhs0, integral_prod _ hint_ibp] at hibp
  have hconst_s (s : ℝ≥0) :
      ∫ ω, (ℛ (X s ω) * multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X s ω) +
          ℛ (X s ω) * multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X s ω) +
          ∑ k : Fin m, ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) k *
            ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) k) ∂P =
        ∫ x, gkCarreDuChamp σ ℛ x ∂π - 2 * ∫ x, R x * ℛ x ∂π := by
    let ψ : (Fin d → ℝ) → ℝ := fun x ↦ gkCarreDuChamp σ ℛ x - 2 * (R x * ℛ x)
    have hRℛ_int : Integrable (fun x ↦ R x * ℛ x) π := hR_lp.integrable_mul hℛ_lp
    have hψ_int : Integrable ψ π := hΓ_int.sub (hRℛ_int.const_mul 2)
    have hpt (ω : Ω) :
        ℛ (X s ω) * multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X s ω) +
          ℛ (X s ω) * multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X s ω) +
          ∑ k : Fin m, ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) k *
            ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) k = ψ (X s ω) := by
      have hp : multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X s ω) = -R (X s ω) := by
        linarith [hpoisson (X s ω)]
      rw [hp]
      simp only [ψ, gkCarreDuChamp_apply, nemdSqNorm_apply, sq]
      ring
    simp_rw [hpt]
    have hcomp : ∫ ω, ψ (X s ω) ∂P = ∫ x, ψ x ∂π :=
      (hlaw s).integral_comp hψ_int.aestronglyMeasurable
    rw [hcomp]
    dsimp only [ψ]
    rw [integral_sub hΓ_int (hRℛ_int.const_mul 2), integral_const_mul]
  simp_rw [hconst_s] at hibp
  have hvol1 : (timeMeasure (1 : ℝ≥0)).real Set.univ = 1 := by
    rw [Measure.real, timeMeasure_eq_nnvolume_restrict, Measure.restrict_apply_univ,
      nnvolume_Ioc, tsub_zero, ENNReal.coe_one, ENNReal.toReal_one]
  rw [integral_const, hvol1, one_smul] at hibp
  linarith

private lemma memLp_four_sq {E : Type*} [MeasurableSpace E] {μ : Measure E} {f : E → ℝ}
    (hf : MemLp f 4 μ) : MemLp (fun x ↦ (f x) ^ 2) 2 μ := by
  have hsm : AEStronglyMeasurable (fun x ↦ (f x) ^ 2) μ := hf.aestronglyMeasurable.pow 2
  refine (memLp_two_iff_integrable_sq hsm).mpr ?_
  have h4 := hf.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  refine h4.congr (.of_forall fun x ↦ ?_)
  dsimp only
  have hsq : |f x| ^ 4 = ((f x) ^ 2) ^ 2 := by
    calc |f x| ^ 4 = (|f x| ^ 2) ^ 2 := by ring
      _ = ((f x) ^ 2) ^ 2 := by rw [sq_abs]
  rw [Real.norm_eq_abs, hsq]

private lemma stronglyMeasurable_comp_init {E Ω : Type*} [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {X₀ : Ω → E} {S : E → ℝ}
    (hS : Measurable S) (hX₀ : Measurable[ℱ 0] X₀) :
    StronglyMeasurable[ℱ 0] (fun ω ↦ S (X₀ ω)) := by
  let _ : MeasurableSpace Ω := ℱ 0
  exact (hS.comp hX₀).stronglyMeasurable

private lemma gk_diff_sq_memLp {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    {X : ℝ≥0 → Ω → Fin d → ℝ} {π : Measure (Fin d → ℝ)}
    (hlaw : ∀ t : ℝ≥0, HasLaw (X t) π P)
    {b : (Fin d → ℝ) → Fin d → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {ℛ : (Fin d → ℝ) → ℝ} (hℛ_lp4 : MemLp ℛ 4 π)
    (hℛ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ ℛ (X s ω)) (fun ω ↦ ℛ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X s ω))
      (fun k s ω ↦ ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) k)) (t : ℝ≥0) :
    MemLp (fun ω ↦ (ℛ (X 0 ω) - ℛ (X t ω)) ^ 2) 2 P := by
  have hsum_lp : MemLp (fun ω ↦ 2 * (ℛ (X 0 ω)) ^ 2 + 2 * (ℛ (X t ω)) ^ 2) 2 P :=
    (((hlaw 0).memLp_comp (memLp_four_sq hℛ_lp4)).const_mul 2).add
      (((hlaw t).memLp_comp (memLp_four_sq hℛ_lp4)).const_mul 2)
  refine hsum_lp.mono'
    ((((hℛ_ito.memLp_X 0).sub (hℛ_ito.memLp_X t)).aestronglyMeasurable).pow 2)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (ℛ (X 0 ω) + ℛ (X t ω))]

private lemma gk_scaled_diff_brownianIntegrable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    {X : ℝ≥0 → Ω → Fin d → ℝ} {π : Measure (Fin d → ℝ)}
    (hlaw : ∀ t : ℝ≥0, HasLaw (X t) π P)
    (hX0_meas : Measurable[ℱ 0] (X 0))
    {b : (Fin d → ℝ) → Fin d → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {S ℛ : (Fin d → ℝ) → ℝ} (hS_meas : Measurable S)
    (hS_lp4 : MemLp S 4 π) (hΓ_lp : MemLp (gkCarreDuChamp σ ℛ) 2 π)
    (hℛ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ ℛ (X s ω)) (fun ω ↦ ℛ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X s ω))
      (fun k s ω ↦ ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) k)) (k : Fin m) :
    BrownianIntegrable ℱ P
      (fun s ω ↦ S (X 0 ω) * ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) k) := by
  let ξ : Ω → ℝ := fun ω ↦ S (X 0 ω)
  have hξ_sm0 : StronglyMeasurable[ℱ 0] ξ := stronglyMeasurable_comp_init hS_meas hX0_meas
  have hξ2_lp : MemLp (fun ω ↦ (ξ ω) ^ 2) 2 P := (hlaw 0).memLp_comp (memLp_four_sq hS_lp4)
  have hΓ_P_lp (t : ℝ≥0) : MemLp (fun ω ↦ gkCarreDuChamp σ ℛ (X t ω)) 2 P :=
    (hlaw t).memLp_comp hΓ_lp
  let g (s : ℝ≥0) (ω : Ω) : ℝ := ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) k
  let sg (s : ℝ≥0) (ω : Ω) : ℝ := ξ ω * g s ω
  have hpred := isStronglyPredictable_mul_init hξ_sm0
    (hℛ_ito.brownianIntegrable_diff k).isStronglyPredictable
  refine ⟨hpred, fun S_hor ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hm : AEStronglyMeasurable (Function.uncurry sg) ((timeMeasure S_hor).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ⟨hm.pow 2, ?_⟩
  rw [HasFiniteIntegral]
  have hprod_eq : ∫⁻ a : ℝ≥0 × Ω, ‖(Function.uncurry sg a) ^ 2‖ₑ ∂((timeMeasure S_hor).prod P) =
      ∫⁻ s, ∫⁻ ω, ‖(sg s ω) ^ 2‖ₑ ∂P ∂(timeMeasure S_hor) :=
    lintegral_prod (fun p : ℝ≥0 × Ω ↦ ‖(Function.uncurry sg p) ^ 2‖ₑ) (hm.pow 2).eNorm
  rw [hprod_eq]
  let B_val : ℝ := ∫ x, (S x) ^ 4 ∂π + ∫ x, (gkCarreDuChamp σ ℛ x) ^ 2 ∂π
  have hle_tot : ∫⁻ s, ∫⁻ ω, ‖(sg s ω) ^ 2‖ₑ ∂P ∂(timeMeasure S_hor) ≤
      ENNReal.ofReal B_val * (timeMeasure S_hor) Set.univ := by
    rw [← lintegral_const]
    refine lintegral_mono fun s ↦ ?_
    have hg_le (ω : Ω) : (g s ω) ^ 2 ≤ gkCarreDuChamp σ ℛ (X s ω) := by
      simp only [gkCarreDuChamp_apply, nemdSqNorm_apply, g]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have hpt (ω : Ω) : (sg s ω) ^ 2 ≤
        (1 / 2 : ℝ) * ((ξ ω) ^ 2) ^ 2 + (1 / 2 : ℝ) * (gkCarreDuChamp σ ℛ (X s ω)) ^ 2 := by
      have h1 : (sg s ω) ^ 2 ≤ (ξ ω) ^ 2 * gkCarreDuChamp σ ℛ (X s ω) := by
        dsimp only [sg]; rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (hg_le ω) (sq_nonneg _)
      nlinarith [sq_nonneg ((ξ ω) ^ 2 - gkCarreDuChamp σ ℛ (X s ω))]
    have hint_rhs : Integrable (fun ω ↦
        (1 / 2 : ℝ) * ((ξ ω) ^ 2) ^ 2 + (1 / 2 : ℝ) * (gkCarreDuChamp σ ℛ (X s ω)) ^ 2) P :=
      (hξ2_lp.integrable_sq.const_mul _).add ((hΓ_P_lp s).integrable_sq.const_mul _)
    have hint_lhs : Integrable (fun ω ↦ (sg s ω) ^ 2) P := by
      have hsm_s : AEStronglyMeasurable (sg s) P :=
        ((hξ_sm0.mono (ℱ.le 0)).aestronglyMeasurable).mul
          ((((hℛ_ito.brownianIntegrable_diff k).isStronglyPredictable.stronglyAdapted s).mono
            (ℱ.le s)).aestronglyMeasurable)
      exact hint_rhs.mono' (hsm_s.pow 2) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
    have hint_le : ∫ ω, (sg s ω) ^ 2 ∂P ≤ B_val := by
      have h1 := integral_mono hint_lhs hint_rhs hpt
      rw [integral_add (hξ2_lp.integrable_sq.const_mul _) ((hΓ_P_lp s).integrable_sq.const_mul _),
        integral_const_mul, integral_const_mul] at h1
      have hS4_eq : ∫ ω, ((ξ ω) ^ 2) ^ 2 ∂P = ∫ x, (S x) ^ 4 ∂π := by
        have heq : (fun ω ↦ ((ξ ω) ^ 2) ^ 2) = fun ω ↦ (S (X 0 ω)) ^ 4 := by ext ω; ring
        rw [heq]
        exact (hlaw 0).integral_comp (f := fun x ↦ (S x) ^ 4) (hS_lp4.aestronglyMeasurable.pow 4)
      have hΓ2_eq : ∫ ω, (gkCarreDuChamp σ ℛ (X s ω)) ^ 2 ∂P =
          ∫ x, (gkCarreDuChamp σ ℛ x) ^ 2 ∂π :=
        (hlaw s).integral_comp (f := fun x ↦ (gkCarreDuChamp σ ℛ x) ^ 2)
          (hΓ_lp.aestronglyMeasurable.pow 2)
      rw [hS4_eq, hΓ2_eq] at h1
      have hnn1 : 0 ≤ ∫ x, (S x) ^ 4 ∂π := integral_nonneg fun _ ↦ by positivity
      have hnn2 : 0 ≤ ∫ x, (gkCarreDuChamp σ ℛ x) ^ 2 ∂π := integral_nonneg fun _ ↦ sq_nonneg _
      dsimp only [B_val]; linarith
    calc ∫⁻ ω, ‖(sg s ω) ^ 2‖ₑ ∂P
        = ENNReal.ofReal (∫ ω, (sg s ω) ^ 2 ∂P) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_lhs (.of_forall fun _ ↦ sq_nonneg _)]
          exact lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
      _ ≤ ENNReal.ofReal B_val := ENNReal.ofReal_le_ofReal hint_le
  exact hle_tot.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

private lemma gk_traj_memLp_and_mean_le {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X : ℝ≥0 → Ω → Fin d → ℝ} {π : Measure (Fin d → ℝ)} [IsProbabilityMeasure π]
    (hlaw : ∀ t : ℝ≥0, HasLaw (X t) π P)
    (hX0_meas : Measurable[ℱ 0] (X 0))
    {b : (Fin d → ℝ) → Fin d → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {R S ℛ : (Fin d → ℝ) → ℝ} (hS_meas : Measurable S)
    (hS_lp4 : MemLp S 4 π) (hℛ_lp4 : MemLp ℛ 4 π)
    (hΓ_lp : MemLp (gkCarreDuChamp σ ℛ) 2 π)
    (hpoisson : ∀ x,
      -multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ x = R x)
    (hℛ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ ℛ (X s ω)) (fun ω ↦ ℛ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X s ω))
      (fun k s ω ↦ ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) k))
    {T : ℝ} (hT : 0 < T) :
    MemLp (fun ω ↦ ∫ t in (0 : ℝ)..T, R (X t.toNNReal ω) * S (X 0 ω)) 2 P ∧
      |∫ ω, (∫ t in (0 : ℝ)..T, R (X t.toNNReal ω) * S (X 0 ω)) ∂P| ≤
        2 * (∫ x, (S x) ^ 2 ∂π + ∫ x, (ℛ x) ^ 2 ∂π) := by
  have hS_lp2 : MemLp S 2 π := hS_lp4.mono_exponent (by norm_num)
  have hℛ_lp2 : MemLp ℛ 2 π := hℛ_lp4.mono_exponent (by norm_num)
  let ξ : Ω → ℝ := fun ω ↦ S (X 0 ω)
  have hξ_sm0 : StronglyMeasurable[ℱ 0] ξ := stronglyMeasurable_comp_init hS_meas hX0_meas
  have hξ2_lp : MemLp (fun ω ↦ (ξ ω) ^ 2) 2 P := (hlaw 0).memLp_comp (memLp_four_sq hS_lp4)
  let g (j : Fin m) (s : ℝ≥0) (ω : Ω) : ℝ := ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) j
  let sg (j : Fin m) (s : ℝ≥0) (ω : Ω) : ℝ := ξ ω * g j s ω
  have hsg_bi (j : Fin m) : BrownianIntegrable ℱ P (sg j) :=
    gk_scaled_diff_brownianIntegrable hlaw hX0_meas hS_meas hS_lp4 hΓ_lp hℛ_ito j
  let B0 (ω : Ω) : ℝ := ξ ω * (ℛ (X 0 ω) - ℛ (X T.toNNReal ω))
  let M0 (ω : Ω) : ℝ := ∑ j : Fin m, (hW j).itoIntegral (sg j) T.toNNReal ω
  have hae_Y : (fun ω ↦ ∫ t in (0 : ℝ)..T, R (X t.toNNReal ω) * S (X 0 ω)) =ᵐ[P]
      fun ω ↦ B0 ω + M0 ω := by
    filter_upwards [gk_poisson_ito_ae_eq (S := S) hT hpoisson hℛ_ito,
      ae_all_iff.mpr fun j : Fin m ↦
        itoIntegral_mul_zero_ae_eq (hW j) (hW_cont j)
          (hℛ_ito.brownianIntegrable_diff j) hξ_sm0 (hsg_bi j) T.toNNReal] with ω h1 h2
    have hsqrt_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    have hm0 : ξ ω * (∑ j : Fin m, (hW j).itoIntegral (g j) T.toNNReal ω) = M0 ω := by
      dsimp only [M0]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (h2 j).symm
    have hmul := congrArg (fun z : ℝ ↦ Real.sqrt T * z) h1
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul] at hmul
    have hrhs : Real.sqrt T * (S (X 0 ω) / Real.sqrt T *
          (ℛ (X 0 ω) - ℛ (X T.toNNReal ω)) +
          S (X 0 ω) / Real.sqrt T *
            ∑ j : Fin m, (hW j).itoIntegral (g j) T.toNNReal ω) = B0 ω + M0 ω := by
      dsimp only [B0, ξ] at hm0 ⊢
      rw [← hm0]; field_simp [hsqrt_ne]
    exact hmul.trans hrhs
  have hB0_lp : MemLp B0 2 P := by
    have hdiff_lp2 := gk_diff_sq_memLp hlaw hℛ_lp4 hℛ_ito T.toNNReal
    have hsm : AEStronglyMeasurable B0 P :=
      ((hξ_sm0.mono (ℱ.le 0)).aestronglyMeasurable).mul
        ((hℛ_ito.memLp_X 0).sub (hℛ_ito.memLp_X T.toNNReal)).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq hsm).mpr
      ((hξ2_lp.integrable_mul hdiff_lp2).congr (.of_forall fun _ ↦ by dsimp [B0]; ring))
  have hM0_lp : MemLp M0 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦
      (hW j).memLp_itoIntegral (hW_cont j) (hsg_bi j) T.toNNReal
  have hY_lp : MemLp (fun ω ↦ ∫ t in (0 : ℝ)..T, R (X t.toNNReal ω) * S (X 0 ω)) 2 P :=
    (hB0_lp.add hM0_lp).ae_eq hae_Y.symm
  have hM0_zero : ∫ ω, M0 ω ∂P = 0 := by
    dsimp only [M0]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      ((hW j).memLp_itoIntegral (hW_cont j) (hsg_bi j) T.toNNReal).integrable one_le_two]
    exact Finset.sum_eq_zero fun j _ ↦
      (hW j).integral_itoIntegral_eq_zero (hW_cont j) (hsg_bi j) T.toNNReal
  have hmean_eq : ∫ ω, (∫ t in (0 : ℝ)..T, R (X t.toNNReal ω) * S (X 0 ω)) ∂P =
      ∫ ω, B0 ω ∂P := by
    rw [integral_congr_ae hae_Y,
      integral_add (hB0_lp.integrable one_le_two) (hM0_lp.integrable one_le_two),
      hM0_zero, add_zero]
  have hB0_abs_le : |∫ ω, B0 ω ∂P| ≤ 2 * (∫ x, (S x) ^ 2 ∂π + ∫ x, (ℛ x) ^ 2 ∂π) := by
    have hpt_abs (ω : Ω) : |B0 ω| ≤
        (S (X 0 ω)) ^ 2 + (1 / 2 : ℝ) * (ℛ (X 0 ω)) ^ 2 +
          (1 / 2 : ℝ) * (ℛ (X T.toNNReal ω)) ^ 2 := by
      dsimp only [B0, ξ]
      rw [abs_mul]
      have hsub : |ℛ (X 0 ω) - ℛ (X T.toNNReal ω)| ≤
          |ℛ (X 0 ω)| + |ℛ (X T.toNNReal ω)| := abs_sub _ _
      have hm := mul_le_mul_of_nonneg_left hsub (abs_nonneg (S (X 0 ω)))
      nlinarith [sq_nonneg (|S (X 0 ω)| - |ℛ (X 0 ω)|),
        sq_nonneg (|S (X 0 ω)| - |ℛ (X T.toNNReal ω)|),
        sq_abs (S (X 0 ω)), sq_abs (ℛ (X 0 ω)), sq_abs (ℛ (X T.toNNReal ω))]
    have hiS : Integrable (fun ω ↦ (S (X 0 ω)) ^ 2) P := ((hlaw 0).memLp_comp hS_lp2).integrable_sq
    have hiR0 : Integrable (fun ω ↦ (ℛ (X 0 ω)) ^ 2) P := ((hlaw 0).memLp_comp hℛ_lp2).integrable_sq
    have hiRT : Integrable (fun ω ↦ (ℛ (X T.toNNReal ω)) ^ 2) P :=
      ((hlaw T.toNNReal).memLp_comp hℛ_lp2).integrable_sq
    have hrhs : Integrable (fun ω ↦
        (S (X 0 ω)) ^ 2 + (1 / 2 : ℝ) * (ℛ (X 0 ω)) ^ 2 +
          (1 / 2 : ℝ) * (ℛ (X T.toNNReal ω)) ^ 2) P :=
      (hiS.add (hiR0.const_mul _)).add (hiRT.const_mul _)
    have hS_int : ∫ ω, (S (X 0 ω)) ^ 2 ∂P = ∫ x, (S x) ^ 2 ∂π :=
      (hlaw 0).integral_comp (f := fun x ↦ (S x) ^ 2) (hS_lp2.aestronglyMeasurable.pow 2)
    have hR0_int : ∫ ω, (ℛ (X 0 ω)) ^ 2 ∂P = ∫ x, (ℛ x) ^ 2 ∂π :=
      (hlaw 0).integral_comp (f := fun x ↦ (ℛ x) ^ 2) (hℛ_lp2.aestronglyMeasurable.pow 2)
    have hRT_int : ∫ ω, (ℛ (X T.toNNReal ω)) ^ 2 ∂P = ∫ x, (ℛ x) ^ 2 ∂π :=
      (hlaw T.toNNReal).integral_comp (f := fun x ↦ (ℛ x) ^ 2) (hℛ_lp2.aestronglyMeasurable.pow 2)
    have hrhs_val : ∫ ω, ((S (X 0 ω)) ^ 2 + (1 / 2 : ℝ) * (ℛ (X 0 ω)) ^ 2 +
          (1 / 2 : ℝ) * (ℛ (X T.toNNReal ω)) ^ 2) ∂P =
        ∫ x, (S x) ^ 2 ∂π + ∫ x, (ℛ x) ^ 2 ∂π := by
      rw [integral_add (f := fun ω ↦ (S (X 0 ω)) ^ 2 + (1 / 2 : ℝ) * (ℛ (X 0 ω)) ^ 2)
          (g := fun ω ↦ (1 / 2 : ℝ) * (ℛ (X T.toNNReal ω)) ^ 2)
          (hiS.add (hiR0.const_mul _)) (hiRT.const_mul _),
        integral_add hiS (hiR0.const_mul _), integral_const_mul, integral_const_mul,
        hS_int, hR0_int, hRT_int]
      ring
    have hnn1 : 0 ≤ ∫ x, (S x) ^ 2 ∂π := integral_nonneg fun _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∫ x, (ℛ x) ^ 2 ∂π := integral_nonneg fun _ ↦ sq_nonneg _
    calc |∫ ω, B0 ω ∂P|
        ≤ ∫ ω, |B0 ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, ((S (X 0 ω)) ^ 2 + (1 / 2 : ℝ) * (ℛ (X 0 ω)) ^ 2 +
            (1 / 2 : ℝ) * (ℛ (X T.toNNReal ω)) ^ 2) ∂P :=
          integral_mono (hB0_lp.integrable one_le_two).abs hrhs hpt_abs
      _ = ∫ x, (S x) ^ 2 ∂π + ∫ x, (ℛ x) ^ 2 ∂π := hrhs_val
      _ ≤ 2 * (∫ x, (S x) ^ 2 ∂π + ∫ x, (ℛ x) ^ 2 ∂π) := by linarith
  exact ⟨hY_lp, hmean_eq ▸ hB0_abs_le⟩

/-- Single-trajectory Green–Kubo second-moment scaling limit:
for a stationary diffusion $X$ with law $\pi$, Poisson solution $-\mathcal{L}_0 \mathcal{R} = R$,
and exponentially decaying $L^2_0(\pi)$ semigroup $T_0$,
$$\lim_{T \to +\infty} \frac{1}{T}\,\mathbb{E}\!\left[\left(\int_0^T R(X_t) S(X_0)\,\mathrm{d}t
\right)^2\right] = \|S\|_{L^2(\pi)}^2 \int \Gamma_{\mathcal{R}}\,\mathrm{d}\pi
= 2 \|S\|_{L^2(\pi)}^2 \int R \mathcal{R}\,\mathrm{d}\pi.$$ -/
theorem gk_single_traj_second_moment_limit {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → Fin d → ℝ} {π : Measure (Fin d → ℝ)} [IsProbabilityMeasure π]
    (hlaw : ∀ t : ℝ≥0, HasLaw (X t) π P)
    (hX0_meas : Measurable[ℱ 0] (X 0))
    {b : (Fin d → ℝ) → Fin d → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {R S ℛ : (Fin d → ℝ) → ℝ} (hS_meas : Measurable S)
    (hR_lp : MemLp R 2 π) (hS_lp4 : MemLp S 4 π) (hℛ_lp4 : MemLp ℛ 4 π)
    (hΓ_lp : MemLp (gkCarreDuChamp σ ℛ) 2 π)
    (hpoisson : ∀ x,
      -multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ x = R x)
    (hℛ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ ℛ (X s ω)) (fun ω ↦ ℛ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X s ω))
      (fun k s ω ↦ ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) k))
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C)
    (s2_lp : Lp ℝ 2 π) (γ_c : zeroMeanL2 π)
    (hcorr_Γ : ∀ t : ℝ, 0 ≤ t →
      ∫ ω, (S (X 0 ω)) ^ 2 * centeringProj π (gkCarreDuChamp σ ℛ) (X t.toNNReal ω) ∂P =
        ⟪s2_lp, ((T₀.realOperator t γ_c : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ * ∫ ω, (∫ t in (0 : ℝ)..T, R (X t.toNNReal ω) * S (X 0 ω)) ^ 2 ∂P)
      atTop (𝓝 ((∫ x, (S x) ^ 2 ∂π) * ∫ x, gkCarreDuChamp σ ℛ x ∂π)) ∧
      (∫ x, (S x) ^ 2 ∂π) * ∫ x, gkCarreDuChamp σ ℛ x ∂π =
        2 * (∫ x, (S x) ^ 2 ∂π) * ∫ x, R x * ℛ x ∂π := by
  have hℛ_lp2 : MemLp ℛ 2 π := hℛ_lp4.mono_exponent (by norm_num)
  have hS_lp2 : MemLp S 2 π := hS_lp4.mono_exponent (by norm_num)
  have hΓ_id := integral_gkCarreDuChamp_eq_two_mul_integral_mul hW_cont hW_orth hlaw hR_lp hℛ_lp2
    (hΓ_lp.integrable one_le_two) hpoisson hℛ_ito
  refine ⟨?_, by rw [hΓ_id]; ring⟩
  let ξ : Ω → ℝ := fun ω ↦ S (X 0 ω)
  have hξ_sm0 : StronglyMeasurable[ℱ 0] ξ := stronglyMeasurable_comp_init hS_meas hX0_meas
  have hξ2_lp : MemLp (fun ω ↦ (ξ ω) ^ 2) 2 P := (hlaw 0).memLp_comp (memLp_four_sq hS_lp4)
  have hℛ2_lp (t : ℝ≥0) : MemLp (fun ω ↦ (ℛ (X t ω)) ^ 2) 2 P :=
    (hlaw t).memLp_comp (memLp_four_sq hℛ_lp4)
  have hΓ_P_lp (t : ℝ≥0) : MemLp (fun ω ↦ gkCarreDuChamp σ ℛ (X t ω)) 2 P :=
    (hlaw t).memLp_comp hΓ_lp
  let g (k : Fin m) (s : ℝ≥0) (ω : Ω) : ℝ := ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) k
  let sg (k : Fin m) (s : ℝ≥0) (ω : Ω) : ℝ := ξ ω * g k s ω
  have hsg_bi (k : Fin m) : BrownianIntegrable ℱ P (sg k) :=
    gk_scaled_diff_brownianIntegrable hlaw hX0_meas hS_meas hS_lp4 hΓ_lp hℛ_ito k
  let B_term (T : ℝ) (ω : Ω) : ℝ := ξ ω / Real.sqrt T * (ℛ (X 0 ω) - ℛ (X T.toNNReal ω))
  let M_term (T : ℝ) (ω : Ω) : ℝ :=
    (Real.sqrt T)⁻¹ * ∑ k : Fin m, (hW k).itoIntegral (sg k) T.toNNReal ω
  have hB_lp (T : ℝ) : MemLp (B_term T) 2 P := by
    have hdiff_lp2 := gk_diff_sq_memLp hlaw hℛ_lp4 hℛ_ito T.toNNReal
    have hsm : AEStronglyMeasurable (B_term T) P :=
      ((((hξ_sm0.mono (ℱ.le 0)).aestronglyMeasurable).mul_const (Real.sqrt T)⁻¹).mul
        ((hℛ_ito.memLp_X 0).sub (hℛ_ito.memLp_X T.toNNReal)).aestronglyMeasurable).congr
        (.of_forall fun _ ↦ by
          dsimp only [Pi.mul_apply, Pi.sub_apply, B_term]; rw [div_eq_mul_inv])
    exact (memLp_two_iff_integrable_sq hsm).mpr
      (((hξ2_lp.integrable_mul hdiff_lp2).const_mul ((Real.sqrt T)⁻¹ ^ 2)).congr
        (.of_forall fun _ ↦ by
          dsimp only [Pi.mul_apply, Pi.sub_apply, B_term]; rw [div_eq_mul_inv]; ring))
  have hM_lp (T : ℝ) : MemLp (M_term T) 2 P :=
    (memLp_finsetSum Finset.univ fun k _ ↦
      (hW k).memLp_itoIntegral (hW_cont k) (hsg_bi k) T.toNNReal).const_mul (Real.sqrt T)⁻¹
  have hB_lim : Tendsto (fun T : ℝ ↦ ∫ ω, (B_term T ω) ^ 2 ∂P) atTop (𝓝 0) := by
    let C_B : ℝ := 2 * ∫ x, (S x) ^ 4 ∂π + 8 * ∫ x, (ℛ x) ^ 4 ∂π
    have hCB_div : Tendsto (fun T : ℝ ↦ C_B / T) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul C_B
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCB_div
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hpt (ω : Ω) : (ξ ω) ^ 2 * (ℛ (X 0 ω) - ℛ (X T.toNNReal ω)) ^ 2 ≤
        2 * (S (X 0 ω)) ^ 4 + 4 * (ℛ (X 0 ω)) ^ 4 + 4 * (ℛ (X T.toNNReal ω)) ^ 4 := by
      have h1 : (ℛ (X 0 ω) - ℛ (X T.toNNReal ω)) ^ 2 ≤
          2 * (ℛ (X 0 ω)) ^ 2 + 2 * (ℛ (X T.toNNReal ω)) ^ 2 := by
        nlinarith [sq_nonneg (ℛ (X 0 ω) + ℛ (X T.toNNReal ω))]
      have h2 : (ξ ω) ^ 2 * (ℛ (X 0 ω) - ℛ (X T.toNNReal ω)) ^ 2 ≤
          2 * ((S (X 0 ω)) ^ 2 * (ℛ (X 0 ω)) ^ 2) +
            2 * ((S (X 0 ω)) ^ 2 * (ℛ (X T.toNNReal ω)) ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left h1 (sq_nonneg (ξ ω))
        dsimp only [ξ] at hm; linarith
      nlinarith [sq_nonneg ((S (X 0 ω)) ^ 2 - (ℛ (X 0 ω)) ^ 2),
        sq_nonneg ((S (X 0 ω)) ^ 2 - (ℛ (X T.toNNReal ω)) ^ 2)]
    have hS4_int : Integrable (fun ω ↦ (S (X 0 ω)) ^ 4) P := by
      simpa [← pow_mul] using hξ2_lp.integrable_sq
    have hR0_int : Integrable (fun ω ↦ (ℛ (X 0 ω)) ^ 4) P := by
      simpa [← pow_mul] using (hℛ2_lp 0).integrable_sq
    have hRT_int : Integrable (fun ω ↦ (ℛ (X T.toNNReal ω)) ^ 4) P := by
      simpa [← pow_mul] using (hℛ2_lp T.toNNReal).integrable_sq
    have hrhs_int : Integrable (fun ω ↦
        2 * (S (X 0 ω)) ^ 4 + 4 * (ℛ (X 0 ω)) ^ 4 + 4 * (ℛ (X T.toNNReal ω)) ^ 4) P :=
      ((hS4_int.const_mul 2).add (hR0_int.const_mul 4)).add (hRT_int.const_mul 4)
    have hlhs_int : Integrable (fun ω ↦ (ξ ω) ^ 2 * (ℛ (X 0 ω) - ℛ (X T.toNNReal ω)) ^ 2) P :=
      hrhs_int.mono'
        (((hξ_sm0.mono (ℱ.le 0)).aestronglyMeasurable.pow 2).mul
          ((((hℛ_ito.memLp_X 0).sub (hℛ_ito.memLp_X T.toNNReal)).aestronglyMeasurable).pow 2))
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hpt ω)
    have hS4_eq : ∫ ω, (S (X 0 ω)) ^ 4 ∂P = ∫ x, (S x) ^ 4 ∂π :=
      (hlaw 0).integral_comp (f := fun x ↦ (S x) ^ 4) (hS_lp4.aestronglyMeasurable.pow 4)
    have hR0_eq : ∫ ω, (ℛ (X 0 ω)) ^ 4 ∂P = ∫ x, (ℛ x) ^ 4 ∂π :=
      (hlaw 0).integral_comp (f := fun x ↦ (ℛ x) ^ 4) (hℛ_lp4.aestronglyMeasurable.pow 4)
    have hRT_eq : ∫ ω, (ℛ (X T.toNNReal ω)) ^ 4 ∂P = ∫ x, (ℛ x) ^ 4 ∂π :=
      (hlaw T.toNNReal).integral_comp (f := fun x ↦ (ℛ x) ^ 4) (hℛ_lp4.aestronglyMeasurable.pow 4)
    have hint_le : ∫ ω, (ξ ω) ^ 2 * (ℛ (X 0 ω) - ℛ (X T.toNNReal ω)) ^ 2 ∂P ≤ C_B := by
      have hm := integral_mono hlhs_int hrhs_int hpt
      rw [integral_add (f := fun ω ↦ 2 * (S (X 0 ω)) ^ 4 + 4 * (ℛ (X 0 ω)) ^ 4)
          (g := fun ω ↦ 4 * (ℛ (X T.toNNReal ω)) ^ 4)
          ((hS4_int.const_mul 2).add (hR0_int.const_mul 4)) (hRT_int.const_mul 4),
        integral_add (hS4_int.const_mul 2) (hR0_int.const_mul 4),
        integral_const_mul, integral_const_mul, integral_const_mul,
        hS4_eq, hR0_eq, hRT_eq] at hm
      dsimp only [C_B]; linarith
    have hrew : (fun ω ↦ (B_term T ω) ^ 2) =
        fun ω ↦ T⁻¹ * ((ξ ω) ^ 2 * (ℛ (X 0 ω) - ℛ (X T.toNNReal ω)) ^ 2) := by
      ext ω; dsimp only [B_term]
      rw [div_eq_mul_inv, mul_assoc, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hT.le]; ring
    rw [hrew, integral_const_mul, div_eq_inv_mul _ T]
    exact mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hT.le)
  let v_lim : ℝ := (∫ x, (S x) ^ 2 ∂π) * ∫ x, gkCarreDuChamp σ ℛ x ∂π
  have hM_lim : Tendsto (fun T : ℝ ↦ ∫ ω, (M_term T ω) ^ 2 ∂P) atTop (𝓝 v_lim) := by
    have hrem_lim : Tendsto (fun T : ℝ ↦
        T⁻¹ * ∫ t in Set.Ioc 0 T,
          ⟪s2_lp, ((T₀.realOperator t γ_c : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ)
        atTop (𝓝 0) := by
      let K_bd : ℝ := (max C 0 / κ) * ‖s2_lp‖ * ‖(γ_c : Lp ℝ 2 π)‖
      have hbd_zero : Tendsto (fun T : ℝ ↦ K_bd / T) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul K_bd
      refine squeeze_zero_norm' ?_ hbd_zero
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      let f_corr : ℝ → ℝ := fun t ↦
        ⟪s2_lp, ((T₀.realOperator t γ_c : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ
      have hf_int : IntegrableOn f_corr (Set.Ioi 0) :=
        (greenKubo_semigroup_eq_resolvent π T₀ hκ hb s2_lp γ_c).2.1
      have hf_T : IntegrableOn f_corr (Set.Ioc 0 T) :=
        hf_int.mono_set Set.Ioc_subset_Ioi_self
      have hexp_T : IntegrableOn (fun t : ℝ ↦ Real.exp (-κ * t)) (Set.Ioc 0 T) :=
        (exp_neg_integrableOn_Ioi 0 hκ).mono_set Set.Ioc_subset_Ioi_self
      have hpt : ∀ t ∈ Set.Ioc 0 T, |f_corr t| ≤
          (max C 0 * ‖s2_lp‖ * ‖(γ_c : Lp ℝ 2 π)‖) * Real.exp (-κ * t) := fun t ht ↦ by
        have hop : ‖T₀.realOperator t γ_c‖ ≤ C * Real.exp (-κ * t) * ‖γ_c‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hb.bound t ht.1.le) (norm_nonneg _))
        calc |f_corr t|
            ≤ ‖s2_lp‖ * ‖((T₀.realOperator t γ_c : zeroMeanL2 π) : Lp ℝ 2 π)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖s2_lp‖ * (C * Real.exp (-κ * t) * ‖γ_c‖) :=
              mul_le_mul_of_nonneg_left hop (norm_nonneg _)
          _ ≤ ‖s2_lp‖ * (max C 0 * Real.exp (-κ * t) * ‖(γ_c : Lp ℝ 2 π)‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
                  (norm_nonneg _))
                (norm_nonneg _)
          _ = (max C 0 * ‖s2_lp‖ * ‖(γ_c : Lp ℝ 2 π)‖) * Real.exp (-κ * t) := by ring
      have hexp_le : ∫ t in Set.Ioc 0 T, Real.exp (-κ * t) ≤ κ⁻¹ := by
        calc ∫ t in Set.Ioc 0 T, Real.exp (-κ * t)
            ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-κ * t) :=
              setIntegral_mono_set (exp_neg_integrableOn_Ioi 0 hκ)
                (.of_forall fun _ ↦ (Real.exp_pos _).le) (.of_forall fun _ ht ↦ ht.1)
          _ = κ⁻¹ := by
              rw [integral_exp_neg_mul_Ioi hκ 0]; simp [div_eq_mul_inv]
      have hint_abs : |∫ t in Set.Ioc 0 T, f_corr t| ≤ K_bd := by
        calc |∫ t in Set.Ioc 0 T, f_corr t|
            ≤ ∫ t in Set.Ioc 0 T, |f_corr t| := abs_integral_le_integral_abs
          _ ≤ ∫ t in Set.Ioc 0 T,
                (max C 0 * ‖s2_lp‖ * ‖(γ_c : Lp ℝ 2 π)‖) * Real.exp (-κ * t) :=
              setIntegral_mono_on hf_T.abs (hexp_T.const_mul _) measurableSet_Ioc hpt
          _ = (max C 0 * ‖s2_lp‖ * ‖(γ_c : Lp ℝ 2 π)‖) *
                ∫ t in Set.Ioc 0 T, Real.exp (-κ * t) := integral_const_mul _ _
          _ ≤ (max C 0 * ‖s2_lp‖ * ‖(γ_c : Lp ℝ 2 π)‖) * κ⁻¹ :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = K_bd := by dsimp only [K_bd]; ring
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hT), div_eq_inv_mul _ T]
      exact mul_le_mul_of_nonneg_left hint_abs (inv_nonneg.mpr hT.le)
    have hadd_lim : Tendsto (fun T : ℝ ↦ v_lim + T⁻¹ * ∫ t in Set.Ioc 0 T,
          ⟪s2_lp, ((T₀.realOperator t γ_c : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ)
        atTop (𝓝 v_lim) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := v_lim)).add hrem_lim
    refine hadd_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hrew : (fun ω ↦ (M_term T ω) ^ 2) =
        fun ω ↦ T⁻¹ * (∑ k : Fin m, (hW k).itoIntegral (sg k) T.toNNReal ω) ^ 2 := by
      ext ω; dsimp only [M_term]
      rw [mul_pow, inv_pow, Real.sq_sqrt hT.le]
    rw [hrew, integral_const_mul,
      integral_sum_itoIntegral_sq hW_cont hW_orth hsg_bi T.toNNReal]
    have hsum_int : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ k : Fin m, (sg k p.1 p.2) ^ 2)
        ((timeMeasure T.toNNReal).prod P) :=
      integrable_finsetSum Finset.univ fun k _ ↦
        ((hsg_bi k).memLp_timeMeasure T.toNNReal).integrable_sq
    rw [integral_prod _ hsum_int, timeMeasure_eq_nnvolume_restrict,
      integral_Ioc_nnvolume_eq_intervalIntegral hT.le, intervalIntegral.integral_of_le hT.le]
    have hpt_t : ∀ t ∈ Set.Ioc 0 T,
        ∫ ω, (∑ k : Fin m, (sg k t.toNNReal ω) ^ 2) ∂P =
          v_lim + ⟪s2_lp, ((T₀.realOperator t γ_c : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ := by
      intro t ht
      have hsum_eq (ω : Ω) : (∑ k : Fin m, (sg k t.toNNReal ω) ^ 2) =
          (ξ ω) ^ 2 * (∫ x, gkCarreDuChamp σ ℛ x ∂π) +
            (ξ ω) ^ 2 * centeringProj π (gkCarreDuChamp σ ℛ) (X t.toNNReal ω) := by
        have h1 : (∑ k : Fin m, (sg k t.toNNReal ω) ^ 2) =
            (ξ ω) ^ 2 * gkCarreDuChamp σ ℛ (X t.toNNReal ω) := by
          simp only [sg, mul_pow, ← Finset.mul_sum, gkCarreDuChamp_apply, nemdSqNorm_apply, g]
        rw [h1, centeringProj_apply]; ring
      simp_rw [hsum_eq]
      have hi1 : Integrable (fun ω ↦ (ξ ω) ^ 2 * ∫ x, gkCarreDuChamp σ ℛ x ∂π) P :=
        (hξ2_lp.integrable one_le_two).mul_const _
      have hi2 : Integrable
          (fun ω ↦ (ξ ω) ^ 2 * centeringProj π (gkCarreDuChamp σ ℛ) (X t.toNNReal ω)) P :=
        hξ2_lp.integrable_mul
          ((hΓ_P_lp t.toNNReal).sub (memLp_const (∫ x, gkCarreDuChamp σ ℛ x ∂π)))
      have hS2_eq : ∫ ω, (ξ ω) ^ 2 ∂P = ∫ x, (S x) ^ 2 ∂π :=
        (hlaw 0).integral_comp (f := fun x ↦ (S x) ^ 2) (hS_lp2.aestronglyMeasurable.pow 2)
      rw [integral_add hi1 hi2, integral_mul_const, hS2_eq, hcorr_Γ t ht.1.le]
    rw [setIntegral_congr_fun measurableSet_Ioc hpt_t,
      integral_add (integrableOn_const (hs := by simp))
        ((greenKubo_semigroup_eq_resolvent π T₀ hκ hb s2_lp γ_c).2.1.mono_set
          Set.Ioc_subset_Ioi_self),
      setIntegral_const, Real.volume_real_Ioc_of_le hT.le, sub_zero, smul_eq_mul,
      mul_add, inv_mul_cancel_left₀ hT.ne']
  have hcross_lim : Tendsto (fun T : ℝ ↦ ∫ ω, B_term T ω * M_term T ω ∂P) atTop (𝓝 0) := by
    have hprod_lim : Tendsto (fun T : ℝ ↦
        Real.sqrt (∫ ω, (B_term T ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (M_term T ω) ^ 2 ∂P))
        atTop (𝓝 (Real.sqrt 0 * Real.sqrt v_lim)) :=
      ((Real.continuous_sqrt.tendsto 0).comp hB_lim).mul
        ((Real.continuous_sqrt.tendsto v_lim).comp hM_lim)
    simp only [Real.sqrt_zero, zero_mul] at hprod_lim
    refine squeeze_zero_norm (fun T ↦ ?_) hprod_lim
    rw [Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm ((hB_lp T).toLp (B_term T)) ((hM_lp T).toLp (M_term T))
    have hinner : ⟪(hB_lp T).toLp (B_term T), (hM_lp T).toLp (M_term T)⟫_ℝ =
        ∫ ω, B_term T ω * M_term T ω ∂P := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hB_lp T).coeFn_toLp, (hM_lp T).coeFn_toLp] with ω h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hnorm_sq {f : Ω → ℝ} (hf : MemLp f 2 P) :
        ‖hf.toLp f‖ = Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
      have hsq : ‖hf.toLp f‖ ^ 2 = ∫ ω, (f ω) ^ 2 ∂P := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp] with ω hω
        rw [hω, RCLike.inner_apply, conj_trivial, sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rwa [hinner, hnorm_sq (hB_lp T), hnorm_sq (hM_lp T)] at hcs
  have hsum_lim : Tendsto (fun T : ℝ ↦
      (∫ ω, (B_term T ω) ^ 2 ∂P) + 2 * (∫ ω, B_term T ω * M_term T ω ∂P) +
        ∫ ω, (M_term T ω) ^ 2 ∂P) atTop (𝓝 v_lim) := by
    simpa using (hB_lim.add (hcross_lim.const_mul 2)).add hM_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hae_ito := gk_poisson_ito_ae_eq (S := S) hT hpoisson hℛ_ito
  have hae_pull : ∀ᵐ ω ∂P,
      ξ ω / Real.sqrt T * (∑ k : Fin m, (hW k).itoIntegral (g k) T.toNNReal ω) = M_term T ω := by
    filter_upwards [ae_all_iff.mpr fun k : Fin m ↦
      itoIntegral_mul_zero_ae_eq (hW k) (hW_cont k) (hℛ_ito.brownianIntegrable_diff k)
        hξ_sm0 (hsg_bi k) T.toNNReal] with ω hω
    dsimp only [M_term]
    have hsum_eq : ∑ k : Fin m, (hW k).itoIntegral (sg k) T.toNNReal ω =
        ξ ω * ∑ k : Fin m, (hW k).itoIntegral (g k) T.toNNReal ω := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ hω k
    rw [hsum_eq]; ring
  have hae_sq : ∀ᵐ ω ∂P,
      T⁻¹ * (∫ t in (0 : ℝ)..T, R (X t.toNNReal ω) * S (X 0 ω)) ^ 2 =
        ((B_term T ω) ^ 2 + 2 * (B_term T ω * M_term T ω)) + (M_term T ω) ^ 2 := by
    filter_upwards [hae_ito, hae_pull] with ω h1 h2
    have hcomb : (Real.sqrt T)⁻¹ * ∫ t in (0 : ℝ)..T, R (X t.toNNReal ω) * S (X 0 ω) =
        B_term T ω + M_term T ω := by
      dsimp only [B_term, ξ] at h2 ⊢; linarith
    have hsq := congrArg (fun z : ℝ ↦ z ^ 2) hcomb
    rw [mul_pow, inv_pow, Real.sq_sqrt hT.le] at hsq
    linarith
  have hi1 : Integrable (fun ω ↦ (B_term T ω) ^ 2) P := (hB_lp T).integrable_sq
  have hi2 : Integrable (fun ω ↦ 2 * (B_term T ω * M_term T ω)) P :=
    ((hB_lp T).integrable_mul (hM_lp T)).const_mul 2
  have hi3 : Integrable (fun ω ↦ (M_term T ω) ^ 2) P := (hM_lp T).integrable_sq
  symm
  rw [← integral_const_mul, integral_congr_ae hae_sq,
    integral_add (f := fun ω ↦ (B_term T ω) ^ 2 + 2 * (B_term T ω * M_term T ω))
      (g := fun ω ↦ (M_term T ω) ^ 2) (hi1.add hi2) hi3,
    integral_add hi1 hi2, integral_const_mul]

/-- Square-integrability of the empirical Green–Kubo estimator `gkEstimator` at finite horizon
$T > 0$ when each trajectory satisfies the Poisson–Itô hypotheses. -/
theorem gkEstimator_memLp_two {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {K : ℕ} {ℱ : Fin K → Filtration ℝ≥0 mΩ} {W : Fin K → Fin m → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k j, IsFilteredPreBrownianReal (ℱ k) (W k j) P}
    (hW_cont : ∀ k j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k j t ω))
    {X : Fin K → ℝ≥0 → Ω → Fin d → ℝ} {π : Measure (Fin d → ℝ)} [IsProbabilityMeasure π]
    (hlaw : ∀ k t, HasLaw (X k t) π P)
    (hX0_meas : ∀ k, Measurable[ℱ k 0] (X k 0))
    {b : (Fin d → ℝ) → Fin d → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {R S ℛ : (Fin d → ℝ) → ℝ} (hS_meas : Measurable S)
    (hS_lp4 : MemLp S 4 π) (hℛ_lp4 : MemLp ℛ 4 π)
    (hΓ_lp : MemLp (gkCarreDuChamp σ ℛ) 2 π)
    (hpoisson : ∀ x,
      -multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ x = R x)
    (hℛ_ito : ∀ k : Fin K,
      IsMultiItoProcess (ℱ k) (W k) P (hW k) (fun s ω ↦ ℛ (X k s ω)) (fun ω ↦ ℛ (X k 0 ω))
        (fun s ω ↦ multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X k s ω))
        (fun j s ω ↦ ((σ (X k s ω))ᵀ.mulVec (nemdGrad ℛ (X k s ω))) j))
    {T : ℝ} (hT : 0 < T) :
    MemLp (fun ω ↦ gkEstimator K T R S (fun k t ↦ X k t.toNNReal ω)) 2 P := by
  simp only [gkEstimator_apply, Real.toNNReal_zero]
  exact (memLp_finsetSum Finset.univ fun k _ ↦
    (gk_traj_memLp_and_mean_le (hW_cont k) (hlaw k) (hX0_meas k) hS_meas hS_lp4 hℛ_lp4 hΓ_lp
      hpoisson (hℛ_ito k) hT).1).const_mul (K : ℝ)⁻¹

/-- Linear-in-$T$ asymptotic variance scaling of the empirical Green–Kubo estimator `gkEstimator`
across $K > 0$ pairwise independent equilibrium trajectories:
$$\lim_{T \to +\infty} \frac{1}{T}\,\mathrm{Var}(\widehat{\alpha}_{K,T})
= \frac{2}{K}\,\|S\|_{L^2(\pi)}^2
\langle r, -\mathcal{L}_0^{-1} r \rangle_{L^2(\pi)}.$$ -/
theorem gk_estimator_var_limit {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {K : ℕ} (hK : 0 < K)
    {ℱ : Fin K → Filtration ℝ≥0 mΩ} {W : Fin K → Fin m → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k j, IsFilteredPreBrownianReal (ℱ k) (W k j) P}
    (hW_cont : ∀ k j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k j t ω))
    (hW_orth : ∀ k, IsCrossOrthogonalBrownian (ℱ k) (W k) P (hW k))
    {X : Fin K → ℝ≥0 → Ω → Fin d → ℝ} {π : Measure (Fin d → ℝ)} [IsProbabilityMeasure π]
    (hlaw : ∀ k t, HasLaw (X k t) π P)
    (hX0_meas : ∀ k, Measurable[ℱ k 0] (X k 0))
    {b : (Fin d → ℝ) → Fin d → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {R S ℛ : (Fin d → ℝ) → ℝ} (hS_meas : Measurable S)
    (hR_lp : MemLp R 2 π) (hS_lp4 : MemLp S 4 π) (hℛ_lp4 : MemLp ℛ 4 π)
    (hΓ_lp : MemLp (gkCarreDuChamp σ ℛ) 2 π)
    (hpoisson : ∀ x,
      -multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ x = R x)
    (hℛ_ito : ∀ k : Fin K,
      IsMultiItoProcess (ℱ k) (W k) P (hW k) (fun s ω ↦ ℛ (X k s ω)) (fun ω ↦ ℛ (X k 0 ω))
        (fun s ω ↦ multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X k s ω))
        (fun j s ω ↦ ((σ (X k s ω))ᵀ.mulVec (nemdGrad ℛ (X k s ω))) j))
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C)
    (r : zeroMeanL2 π)
    (hr_ae : ((r : Lp ℝ 2 π) : (Fin d → ℝ) → ℝ) =ᵐ[π] R)
    (hℛ_ae : (((-generatorInverse T₀ hκ hb r : zeroMeanL2 π) : Lp ℝ 2 π) :
      (Fin d → ℝ) → ℝ) =ᵐ[π] ℛ)
    (s2_lp : Lp ℝ 2 π) (γ_c : zeroMeanL2 π)
    (hcorr_Γ : ∀ k : Fin K, ∀ t : ℝ, 0 ≤ t →
      ∫ ω, (S (X k 0 ω)) ^ 2 * centeringProj π (gkCarreDuChamp σ ℛ) (X k t.toNNReal ω) ∂P =
        ⟪s2_lp, ((T₀.realOperator t γ_c : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ)
    (hind : ∀ T : ℝ, 0 < T → Set.Pairwise (Set.univ : Set (Fin K)) fun i j ↦
      (fun ω ↦ ∫ t in (0 : ℝ)..T, R (X i t.toNNReal ω) * S (X i 0 ω)) ⟂ᵢ[P]
        (fun ω ↦ ∫ t in (0 : ℝ)..T, R (X j t.toNNReal ω) * S (X j 0 ω))) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ * variance (fun ω ↦ gkEstimator K T R S (fun k t ↦ X k t.toNNReal ω)) P)
      atTop (𝓝 ((2 / (K : ℝ)) * (∫ x, (S x) ^ 2 ∂π) *
        ⟪(r : Lp ℝ 2 π),
          ((-generatorInverse T₀ hκ hb r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ)) := by
  let Y (k : Fin K) (T : ℝ) (ω : Ω) : ℝ :=
    ∫ t in (0 : ℝ)..T, R (X k t.toNNReal ω) * S (X k 0 ω)
  have hinner_eq : ∫ x, R x * ℛ x ∂π =
      ⟪(r : Lp ℝ 2 π),
        ((-generatorInverse T₀ hκ hb r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hr_ae, hℛ_ae] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  let v_single : ℝ := 2 * (∫ x, (S x) ^ 2 ∂π) *
    ⟪(r : Lp ℝ 2 π), ((-generatorInverse T₀ hκ hb r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ
  have hY_mem (k : Fin K) {T : ℝ} (hT : 0 < T) :
      MemLp (Y k T) 2 P ∧
        |∫ ω, Y k T ω ∂P| ≤ 2 * (∫ x, (S x) ^ 2 ∂π + ∫ x, (ℛ x) ^ 2 ∂π) :=
    gk_traj_memLp_and_mean_le (hW_cont k) (hlaw k) (hX0_meas k) hS_meas hS_lp4 hℛ_lp4 hΓ_lp
      hpoisson (hℛ_ito k) hT
  have hk_var (k : Fin K) :
      Tendsto (fun T : ℝ ↦ T⁻¹ * variance (Y k T) P) atTop (𝓝 v_single) := by
    obtain ⟨h2_lim, h2_eq⟩ := gk_single_traj_second_moment_limit (hW_cont k) (hW_orth k)
      (hlaw k) (hX0_meas k) hS_meas hR_lp hS_lp4 hℛ_lp4 hΓ_lp hpoisson (hℛ_ito k)
      T₀ hκ hb s2_lp γ_c (hcorr_Γ k)
    rw [h2_eq, hinner_eq] at h2_lim
    have hmean_sq_lim : Tendsto (fun T : ℝ ↦ T⁻¹ * (∫ ω, Y k T ω ∂P) ^ 2) atTop (𝓝 0) := by
      let M_mean : ℝ := (2 * (∫ x, (S x) ^ 2 ∂π + ∫ x, (ℛ x) ^ 2 ∂π)) ^ 2
      have h0 : Tendsto (fun T : ℝ ↦ M_mean / T) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul M_mean
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (eventually_gt_atTop (0 : ℝ) |>.mono fun T hT ↦
          mul_nonneg (inv_nonneg.mpr hT.le) (sq_nonneg _)) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [div_eq_inv_mul _ T]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
      rw [← sq_abs (∫ ω, Y k T ω ∂P)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hY_mem k hT).2 2
    have hsub_lim : Tendsto (fun T : ℝ ↦
        T⁻¹ * (∫ ω, (Y k T ω) ^ 2 ∂P) - T⁻¹ * (∫ ω, Y k T ω ∂P) ^ 2)
        atTop (𝓝 v_single) := by
      simpa only [sub_zero] using h2_lim.sub hmean_sq_lim
    refine hsub_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [variance_eq_sub (hY_mem k hT).1, mul_sub]
    rfl
  have hsum_lim : Tendsto (fun T : ℝ ↦
      ((K : ℝ)⁻¹) ^ 2 * ∑ k : Fin K, (T⁻¹ * variance (Y k T) P))
      atTop (𝓝 (((K : ℝ)⁻¹) ^ 2 * ∑ _ : Fin K, v_single)) :=
    (tendsto_finsetSum Finset.univ fun k _ ↦ hk_var k).const_mul (((K : ℝ)⁻¹) ^ 2)
  have htarget_eq : ((K : ℝ)⁻¹) ^ 2 * (∑ _ : Fin K, v_single) =
      (2 / (K : ℝ)) * (∫ x, (S x) ^ 2 ∂π) *
        ⟪(r : Lp ℝ 2 π),
          ((-generatorInverse T₀ hκ hb r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ := by
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, v_single]
    field_simp [hK_ne]
  rw [htarget_eq] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hest_fn : (fun ω ↦ gkEstimator K T R S (fun k t ↦ X k t.toNNReal ω)) =
      (K : ℝ)⁻¹ • ∑ k : Fin K, Y k T := by
    ext ω; simp [gkEstimator_apply, Y, Finset.sum_apply, smul_eq_mul]
  rw [hest_fn, variance_smul,
    IndepFun.variance_sum (fun k _ ↦ (hY_mem k hT).1)
      (fun i _ j _ hij ↦ hind T hT (Set.mem_univ i) (Set.mem_univ j) hij),
    ← Finset.mul_sum]
  ring

end GreenKuboError

end Papers.arxiv_2605_10507
