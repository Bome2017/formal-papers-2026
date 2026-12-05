module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13972.BrascampLiebDefs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Brascamp–Lieb Inequality via Heat-Flow Monotonicity (§4.2)

Proves the **geometric Brascamp–Lieb inequality** (`C_BL ≤ 1` whenever `B_k B_kᵀ = I_{r_k}` and
`∑_k u_k B_kᵀ B_k = I_n`) unconditionally under standard Lean axioms by heat-flow monotonicity on
`C_c^+` data (`geometric_brascampLieb_cc_pos`) followed by `L^1` approximation and Fatou's lemma.

## Main results

* `Papers.arxiv_2608_13972.geometric_brascampLieb_bound`: for a geometric BL-datum
  (`B_k B_kᵀ = 1` and `∑ u_k B_kᵀ B_k = 1`, `u_k ≥ 0`), `IsBrascampLiebBound B_lin u 1`.
-/

public section

namespace Papers.arxiv_2608_13972

open MeasureTheory Filter Topology Real Finset Matrix TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Convolution Laplacian ContDiff

section HeatFlowCc

private noncomputable def heatFlowG {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ) (p : Fin m → ℝ)
    (f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin m, p k * Real.log ((heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x))

private noncomputable def heatFlowF {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ) (p : Fin m → ℝ)
    (f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (heatFlowG B p f t x)

private noncomputable def heatFlowDtF {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ) (p : Fin m → ℝ)
    (f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  heatFlowF B p f t x *
    ∑ k : Fin m,
      p k * (Δ (heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x) /
        (heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x))

private lemma heatFlowF_pos {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ) (p : Fin m → ℝ)
    (f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : 0 < heatFlowF B p f t x :=
  Real.exp_pos _

private lemma heatFlowF_eq_prod {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ} {p : Fin m → ℝ}
    {f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ}
    (hf_cont : ∀ k, Continuous (f k)) (hf_nn : ∀ k y, 0 ≤ f k y)
    (hf_cs : ∀ k, HasCompactSupport (f k)) (hf_int_pos : ∀ k, 0 < ∫ y, f k y)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    heatFlowF B p f t x =
      ∏ k : Fin m, ((heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x)) ^ (p k) := by
  simp only [heatFlowF, heatFlowG, Real.exp_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hpos := heatKernel_conv_pos ht (hf_cont k) (hf_nn k) (hf_cs k) (hf_int_pos k)
    (rectToEuclideanCLM (B k) x)
  rw [Real.rpow_def_of_pos hpos, mul_comm]

private lemma heatFlowF_gauss {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ} {p : Fin m → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hframe : ∑ k : Fin m, p k • ((B k)ᵀ * B k) = 1)
    {f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ} {R : ℝ}
    (hf_cont : ∀ k, Continuous (f k)) (hf_nn : ∀ k y, 0 ≤ f k y)
    (hf_cs : ∀ k, HasCompactSupport (f k)) (hf_supp : ∀ k y, R < ‖y‖ → f k y = 0)
    (hf_int_pos : ∀ k, 0 < ∫ y, f k y)
    {t₁ t₂ : ℝ} (ht1 : 0 < t₁) :
    ∃ C > 0, ∀ t ∈ Set.Icc t₁ t₂, ∀ x : EuclideanSpace ℝ (Fin n),
      heatFlowF B p f t x ≤ C * exp (-‖x‖ ^ 2 / (8 * t₂)) := by
  let Ck (k : Fin m) : ℝ :=
    (4 * π * t₁) ^ (-(r k : ℝ) / 2) * exp (R ^ 2 / (4 * t₁)) * (∫ y, f k y)
  have hCk_pos : ∀ k, 0 < Ck k := fun k => by
    dsimp only [Ck]; have := hf_int_pos k; positivity
  refine ⟨∏ k : Fin m, (Ck k) ^ (p k),
    Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (hCk_pos k) _,
    fun t ht x => ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ht1 ht.1
  rw [heatFlowF_eq_prod hf_cont hf_nn hf_cs hf_int_pos ht_pos x]
  have hfactor : ∀ k : Fin m,
      ((heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x)) ^ (p k) ≤
        (Ck k) ^ (p k) * exp (-(p k * ‖rectToEuclideanCLM (B k) x‖ ^ 2) / (8 * t₂)) := fun k => by
    have h1 := heatKernel_conv_gaussian_bound ht_pos (hf_cont k) (hf_nn k) (hf_supp k)
      (rectToEuclideanCLM (B k) x)
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin (r k))) = r k := by
      simp
    rw [hfr] at h1
    have hpow_le : (4 * π * t) ^ (-(r k : ℝ) / 2) ≤ (4 * π * t₁) ^ (-(r k : ℝ) / 2) := by
      have hneg : -(r k : ℝ) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (r k)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left ht.1 (by positivity)) hneg
    have hexpR : exp (R ^ 2 / (4 * t)) ≤ exp (R ^ 2 / (4 * t₁)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (sq_nonneg R) (by positivity)
        (by linarith [ht.1]))
    have hexpx : exp (-‖rectToEuclideanCLM (B k) x‖ ^ 2 / (8 * t)) ≤
        exp (-‖rectToEuclideanCLM (B k) x‖ ^ 2 / (8 * t₂)) := by
      refine Real.exp_le_exp.mpr ?_
      have hle : ‖rectToEuclideanCLM (B k) x‖ ^ 2 / (8 * t₂) ≤
          ‖rectToEuclideanCLM (B k) x‖ ^ 2 / (8 * t) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [ht.2])
      rw [neg_div, neg_div]
      linarith
    have hpos_u := heatKernel_conv_pos ht_pos (hf_cont k) (hf_nn k) (hf_cs k) (hf_int_pos k)
      (rectToEuclideanCLM (B k) x)
    have hle_u : (heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x) ≤
        Ck k * exp (-‖rectToEuclideanCLM (B k) x‖ ^ 2 / (8 * t₂)) := by
      calc (heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x)
          ≤ (4 * π * t) ^ (-(r k : ℝ) / 2) * exp (R ^ 2 / (4 * t)) * (∫ y, f k y) *
              exp (-‖rectToEuclideanCLM (B k) x‖ ^ 2 / (8 * t)) := h1
        _ ≤ Ck k * exp (-‖rectToEuclideanCLM (B k) x‖ ^ 2 / (8 * t₂)) := by
          dsimp only [Ck]
          have hA : (4 * π * t) ^ (-(r k : ℝ) / 2) * exp (R ^ 2 / (4 * t)) ≤
              (4 * π * t₁) ^ (-(r k : ℝ) / 2) * exp (R ^ 2 / (4 * t₁)) :=
            mul_le_mul hpow_le hexpR (Real.exp_pos _).le (by positivity)
          have hB : (4 * π * t) ^ (-(r k : ℝ) / 2) * exp (R ^ 2 / (4 * t)) * (∫ y, f k y) ≤
              (4 * π * t₁) ^ (-(r k : ℝ) / 2) * exp (R ^ 2 / (4 * t₁)) * (∫ y, f k y) :=
            mul_le_mul_of_nonneg_right hA (hf_int_pos k).le
          exact mul_le_mul hB hexpx (Real.exp_pos _).le
            (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (hf_int_pos k).le)
    calc ((heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x)) ^ (p k)
        ≤ (Ck k * exp (-‖rectToEuclideanCLM (B k) x‖ ^ 2 / (8 * t₂))) ^ (p k) :=
          Real.rpow_le_rpow hpos_u.le hle_u (hp k)
      _ = (Ck k) ^ (p k) * (exp (-‖rectToEuclideanCLM (B k) x‖ ^ 2 / (8 * t₂))) ^ (p k) :=
          Real.mul_rpow (hCk_pos k).le (Real.exp_pos _).le
      _ = (Ck k) ^ (p k) * exp (-(p k * ‖rectToEuclideanCLM (B k) x‖ ^ 2) / (8 * t₂)) := by
          rw [← Real.exp_mul]; congr 2; ring
  calc ∏ k : Fin m, ((heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x)) ^ (p k)
      ≤ ∏ k : Fin m,
          ((Ck k) ^ (p k) * exp (-(p k * ‖rectToEuclideanCLM (B k) x‖ ^ 2) / (8 * t₂))) :=
        Finset.prod_le_prod₀
          (fun k _ => Real.rpow_nonneg
            (heatKernel_conv_pos ht_pos (hf_cont k) (hf_nn k) (hf_cs k) (hf_int_pos k) _).le _)
          fun k _ => hfactor k
    _ = (∏ k : Fin m, (Ck k) ^ (p k)) *
          exp (∑ k : Fin m, -(p k * ‖rectToEuclideanCLM (B k) x‖ ^ 2) / (8 * t₂)) := by
        rw [Finset.prod_mul_distrib, Real.exp_sum]
    _ = (∏ k : Fin m, (Ck k) ^ (p k)) * exp (-‖x‖ ^ 2 / (8 * t₂)) := by
        congr 2
        have hsum : ∑ k : Fin m, -(p k * ‖rectToEuclideanCLM (B k) x‖ ^ 2) / (8 * t₂) =
            -(∑ k : Fin m, p k * ‖rectToEuclideanCLM (B k) x‖ ^ 2) / (8 * t₂) := by
          simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
        rw [hsum, geometric_sum_norm_sq hframe x]

private lemma heatFlowF_contDiff {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ) (p : Fin m → ℝ)
    {f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ} {Mk : Fin m → ℝ}
    (hf_cont : ∀ k, Continuous (f k)) (hf_nn : ∀ k y, 0 ≤ f k y)
    (hf_cs : ∀ k, HasCompactSupport (f k)) (hf_int_pos : ∀ k, 0 < ∫ y, f k y)
    (hMk_ae : ∀ k, ∀ᵐ y, ‖f k y‖ ≤ Mk k) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (heatFlowF B p f t) := by
  refine Real.contDiff_exp.comp (ContDiff.sum fun k _ => ContDiff.mul contDiff_const ?_)
  have hu_c2 : ContDiff ℝ 2 (fun x => (heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x)) :=
    ((contDiff_heatKernel_convolution ht (hMk_ae k)).of_le (by simp)).comp
      (rectToEuclideanCLM (B k)).contDiff
  exact hu_c2.log fun x =>
    ne_of_gt (heatKernel_conv_pos ht (hf_cont k) (hf_nn k) (hf_cs k) (hf_int_pos k) _)

private lemma heatFlowF_integrable {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ} {p : Fin m → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hframe : ∑ k : Fin m, p k • ((B k)ᵀ * B k) = 1)
    {f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ} {R : ℝ} {Mk : Fin m → ℝ}
    (hf_cont : ∀ k, Continuous (f k)) (hf_nn : ∀ k y, 0 ≤ f k y)
    (hf_cs : ∀ k, HasCompactSupport (f k)) (hf_supp : ∀ k y, R < ‖y‖ → f k y = 0)
    (hf_int_pos : ∀ k, 0 < ∫ y, f k y) (hMk_ae : ∀ k, ∀ᵐ y, ‖f k y‖ ≤ Mk k)
    {t : ℝ} (ht : 0 < t) :
    Integrable (heatFlowF B p f t) := by
  obtain ⟨C, hC, hbd⟩ :=
    heatFlowF_gauss hp hframe hf_cont hf_nn hf_cs hf_supp hf_int_pos (t₂ := t) ht
  have hint_dom := (integrable_poly_mul_exp_neg_sq (n := n) (c := 1 / (8 * t))
    (by positivity)).const_mul C
  have hF_m := (heatFlowF_contDiff B p hf_cont hf_nn hf_cs hf_int_pos hMk_ae ht).continuous
  refine hint_dom.mono' hF_m.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (heatFlowF_pos B p f t x)]
  calc heatFlowF B p f t x ≤ C * exp (-‖x‖ ^ 2 / (8 * t)) := hbd t ⟨le_rfl, le_rfl⟩ x
    _ ≤ C * ((1 + ‖x‖ ^ 2) * exp (-(1 / (8 * t)) * ‖x‖ ^ 2)) := by
      rw [show -(1 / (8 * t)) * ‖x‖ ^ 2 = -‖x‖ ^ 2 / (8 * t) by ring]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith [sq_nonneg ‖x‖])) hC.le

private lemma heatFlowF_hasDerivAt_time {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ} {p : Fin m → ℝ}
    {f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ} {Mk : Fin m → ℝ}
    (hf_cont : ∀ k, Continuous (f k)) (hf_nn : ∀ k y, 0 ≤ f k y)
    (hf_cs : ∀ k, HasCompactSupport (f k)) (hf_int_pos : ∀ k, 0 < ∫ y, f k y)
    (hMk_ae : ∀ k, ∀ᵐ y, ‖f k y‖ ≤ Mk k)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s => heatFlowF B p f s x) (heatFlowDtF B p f t x) t := by
  have hg_deriv : HasDerivAt (fun s => heatFlowG B p f s x)
      (∑ k : Fin m, p k * (Δ (heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x) /
        (heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x))) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hu_d : HasDerivAt (fun s => (heatKernel s ⋆ f k) (rectToEuclideanCLM (B k) x))
        (Δ (heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x)) t :=
      hasDerivAt_heatKernel_convolution ht (hMk_ae k) (rectToEuclideanCLM (B k) x)
    have hpos := heatKernel_conv_pos ht (hf_cont k) (hf_nn k) (hf_cs k) (hf_int_pos k)
      (rectToEuclideanCLM (B k) x)
    have hlog : HasDerivAt (fun s => Real.log ((heatKernel s ⋆ f k) (rectToEuclideanCLM (B k) x)))
        (Δ (heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x) /
          (heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x)) t := by
      simpa [div_eq_mul_inv, mul_comm] using hu_d.log (ne_of_gt hpos)
    exact hlog.const_mul (p k)
  simpa [heatFlowF, heatFlowDtF] using hg_deriv.exp

private lemma heatFlowDtF_abs_ratio_le {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ} {p : Fin m → ℝ}
    (hp : ∀ k, 0 ≤ p k) (horth : ∀ k, B k * (B k)ᵀ = 1)
    {f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ} {R : ℝ} (hR0 : 0 ≤ R)
    (hf_cont : ∀ k, Continuous (f k)) (hf_nn : ∀ k y, 0 ≤ f k y)
    (hf_cs : ∀ k, HasCompactSupport (f k)) (hf_supp : ∀ k y, R < ‖y‖ → f k y = 0)
    (hf_int_pos : ∀ k, 0 < ∫ y, f k y)
    {t₀ τ : ℝ} (ht₀ : 0 < t₀) (hτ : t₀ ≤ τ) (x : EuclideanSpace ℝ (Fin n)) :
    |∑ k : Fin m, p k * (Δ (heatKernel τ ⋆ f k) (rectToEuclideanCLM (B k) x) /
        (heatKernel τ ⋆ f k) (rectToEuclideanCLM (B k) x))| ≤
      (∑ k : Fin m, p k * (2 / (4 * t₀ ^ 2) + (r k : ℝ) / (2 * t₀) +
        2 * R ^ 2 / (4 * t₀ ^ 2))) * (1 + ‖x‖ ^ 2) := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le ht₀ hτ
  calc |∑ k : Fin m, p k * (Δ (heatKernel τ ⋆ f k) (rectToEuclideanCLM (B k) x) /
          (heatKernel τ ⋆ f k) (rectToEuclideanCLM (B k) x))|
      ≤ ∑ k : Fin m, |p k * (Δ (heatKernel τ ⋆ f k) (rectToEuclideanCLM (B k) x) /
          (heatKernel τ ⋆ f k) (rectToEuclideanCLM (B k) x))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin m, p k *
          (2 / (4 * t₀ ^ 2) + (r k : ℝ) / (2 * t₀) + 2 * R ^ 2 / (4 * t₀ ^ 2)) *
            (1 + ‖x‖ ^ 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hpos := heatKernel_conv_pos hτ_pos (hf_cont k) (hf_nn k) (hf_cs k) (hf_int_pos k)
          (rectToEuclideanCLM (B k) x)
        rw [abs_mul, abs_of_nonneg (hp k), abs_div, abs_of_pos hpos]
        have h3 := (heatKernel_conv_deriv_ratio_bounds hτ_pos (hf_cont k) (hf_nn k)
          (hf_supp k) (rectToEuclideanCLM (B k) x) 0).2.2
        have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin (r k))) = r k := by simp
        rw [hfr] at h3
        have hdiv : |Δ (heatKernel τ ⋆ f k) (rectToEuclideanCLM (B k) x)| /
            (heatKernel τ ⋆ f k) (rectToEuclideanCLM (B k) x) ≤
            (‖rectToEuclideanCLM (B k) x‖ + R) ^ 2 / (4 * τ ^ 2) + (r k : ℝ) / (2 * τ) :=
          (div_le_iff₀ hpos).mpr h3
        have hBx : ‖rectToEuclideanCLM (B k) x‖ ≤ ‖x‖ := coisometry_norm_le (horth k) x
        have hsq : (‖rectToEuclideanCLM (B k) x‖ + R) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * R ^ 2 := by
          have h1 : ‖rectToEuclideanCLM (B k) x‖ + R ≤ ‖x‖ + R := by linarith
          have h2 : (‖rectToEuclideanCLM (B k) x‖ + R) ^ 2 ≤ (‖x‖ + R) ^ 2 :=
            pow_le_pow_left₀ (by linarith [norm_nonneg (rectToEuclideanCLM (B k) x)]) h1 2
          nlinarith [sq_nonneg (‖x‖ - R)]
        have ht_sq : t₀ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ ht₀.le hτ 2
        have hterm1 : (‖rectToEuclideanCLM (B k) x‖ + R) ^ 2 / (4 * τ ^ 2) ≤
            (2 * ‖x‖ ^ 2 + 2 * R ^ 2) / (4 * t₀ ^ 2) :=
          (div_le_div_of_nonneg_right hsq (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
        have hterm2 : (r k : ℝ) / (2 * τ) ≤ (r k : ℝ) / (2 * t₀) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
        have hcomb : |Δ (heatKernel τ ⋆ f k) (rectToEuclideanCLM (B k) x)| /
            (heatKernel τ ⋆ f k) (rectToEuclideanCLM (B k) x) ≤
            (2 / (4 * t₀ ^ 2) + (r k : ℝ) / (2 * t₀) + 2 * R ^ 2 / (4 * t₀ ^ 2)) *
              (1 + ‖x‖ ^ 2) := by
          have hsplit : (2 * ‖x‖ ^ 2 + 2 * R ^ 2) / (4 * t₀ ^ 2) =
              (2 / (4 * t₀ ^ 2)) * ‖x‖ ^ 2 + 2 * R ^ 2 / (4 * t₀ ^ 2) := by ring
          nlinarith [sq_nonneg ‖x‖,
            show 0 ≤ 2 / (4 * t₀ ^ 2) by positivity,
            show 0 ≤ (r k : ℝ) / (2 * t₀) by positivity,
            show 0 ≤ 2 * R ^ 2 / (4 * t₀ ^ 2) by positivity]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hcomb (hp k)
    _ = _ := by rw [← Finset.sum_mul]

private lemma heatFlowDtF_aestronglyMeasurable {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ) (p : Fin m → ℝ)
    {f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ} {Mk : Fin m → ℝ}
    (hf_cont : ∀ k, Continuous (f k)) (hf_nn : ∀ k y, 0 ≤ f k y)
    (hf_cs : ∀ k, HasCompactSupport (f k)) (hf_int_pos : ∀ k, 0 < ∫ y, f k y)
    (hMk_ae : ∀ k, ∀ᵐ y, ‖f k y‖ ≤ Mk k) {t : ℝ} (ht : 0 < t) :
    AEStronglyMeasurable (heatFlowDtF B p f t) := by
  have hF_m := (heatFlowF_contDiff B p hf_cont hf_nn hf_cs hf_int_pos hMk_ae ht).continuous
  refine hF_m.aestronglyMeasurable.mul
    (Finset.aestronglyMeasurable_fun_sum _ fun k _ => Continuous.aestronglyMeasurable ?_)
  have hΔ_cont : Continuous (fun x => Δ (heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x)) :=
    (((contDiff_heatKernel_convolution ht (hMk_ae k)).of_le (by simp)).continuous_laplacian).comp
      (rectToEuclideanCLM (B k)).continuous
  have hu_cont : Continuous (fun x => (heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x)) :=
    ((contDiff_heatKernel_convolution ht (hMk_ae k)).continuous).comp
      (rectToEuclideanCLM (B k)).continuous
  exact continuous_const.mul (hΔ_cont.div hu_cont fun x =>
    ne_of_gt (heatKernel_conv_pos ht (hf_cont k) (hf_nn k) (hf_cs k) (hf_int_pos k) _))

private lemma heatFlowF_hasDerivAt_Q {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ} {p : Fin m → ℝ}
    (hp : ∀ k, 0 ≤ p k) (horth : ∀ k, B k * (B k)ᵀ = 1)
    (hframe : ∑ k : Fin m, p k • ((B k)ᵀ * B k) = 1)
    {f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ} {R : ℝ} {Mk : Fin m → ℝ}
    (hR0 : 0 ≤ R) (hf_cont : ∀ k, Continuous (f k)) (hf_nn : ∀ k y, 0 ≤ f k y)
    (hf_cs : ∀ k, HasCompactSupport (f k)) (hf_supp : ∀ k y, R < ‖y‖ → f k y = 0)
    (hf_int_pos : ∀ k, 0 < ∫ y, f k y) (hMk_ae : ∀ k, ∀ᵐ y, ‖f k y‖ ≤ Mk k)
    {t : ℝ} (ht_pos : 0 < t) :
    HasDerivAt (fun s => ∫ x : EuclideanSpace ℝ (Fin n), heatFlowF B p f s x)
      (∫ x : EuclideanSpace ℝ (Fin n), heatFlowDtF B p f t x) t := by
  let s := Set.Ioo (t / 2) (2 * t)
  have hs_nhds : s ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨C, hC, hbdF⟩ := heatFlowF_gauss hp hframe hf_cont hf_nn hf_cs hf_supp hf_int_pos
    (t₁ := t / 2) (t₂ := 2 * t) (by linarith)
  let K_lap : ℝ := ∑ k : Fin m, p k * (2 / (4 * (t / 2) ^ 2) + (r k : ℝ) / (2 * (t / 2)) +
    2 * R ^ 2 / (4 * (t / 2) ^ 2))
  let bound : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => (C * K_lap) * ((1 + ‖x‖ ^ 2) * exp (-(1 / (8 * (2 * t))) * ‖x‖ ^ 2))
  have hbound_int : Integrable bound :=
    (integrable_poly_mul_exp_neg_sq (n := n) (c := 1 / (8 * (2 * t))) (by positivity)).const_mul
      (C * K_lap)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := heatFlowF B p f) (F' := heatFlowDtF B p f)
    hs_nhds
    (Filter.eventually_of_mem hs_nhds fun τ hτ =>
      (heatFlowF_contDiff B p hf_cont hf_nn hf_cs hf_int_pos hMk_ae
        (by linarith [hτ.1])).continuous.aestronglyMeasurable)
    (heatFlowF_integrable hp hframe hf_cont hf_nn hf_cs hf_supp hf_int_pos hMk_ae ht_pos)
    (heatFlowDtF_aestronglyMeasurable B p hf_cont hf_nn hf_cs hf_int_pos hMk_ae ht_pos)
    (Filter.Eventually.of_forall fun x τ hτ => by
      have hτ_icc : τ ∈ Set.Icc (t / 2) (2 * t) := ⟨hτ.1.le, hτ.2.le⟩
      rw [Real.norm_eq_abs, heatFlowDtF, abs_mul, abs_of_pos (heatFlowF_pos B p f τ x)]
      have hsum_le := heatFlowDtF_abs_ratio_le hp horth hR0 hf_cont hf_nn hf_cs hf_supp hf_int_pos
        (t₀ := t / 2) (by linarith) hτ.1.le x
      calc heatFlowF B p f τ x *
            |∑ k : Fin m, p k * (Δ (heatKernel τ ⋆ f k) (rectToEuclideanCLM (B k) x) /
              (heatKernel τ ⋆ f k) (rectToEuclideanCLM (B k) x))|
          ≤ (C * exp (-‖x‖ ^ 2 / (8 * (2 * t)))) * (K_lap * (1 + ‖x‖ ^ 2)) :=
            mul_le_mul (hbdF τ hτ_icc x) hsum_le (abs_nonneg _) (by positivity)
        _ = bound x := by
            dsimp only [bound]
            rw [show -‖x‖ ^ 2 / (8 * (2 * t)) = -(1 / (8 * (2 * t))) * ‖x‖ ^ 2 by ring]
            ring)
    hbound_int
    (Filter.Eventually.of_forall fun x τ hτ =>
      heatFlowF_hasDerivAt_time hf_cont hf_nn hf_cs hf_int_pos hMk_ae (by linarith [hτ.1]) x)
  exact hres.2

private lemma heatFlowF_pointwise_ge_laplacian {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ} {p : Fin m → ℝ}
    (hp : ∀ k, 0 ≤ p k) (horth : ∀ k, B k * (B k)ᵀ = 1)
    (hframe : ∑ k : Fin m, p k • ((B k)ᵀ * B k) = 1)
    {f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ} {Mk : Fin m → ℝ}
    (hf_cont : ∀ k, Continuous (f k)) (hf_nn : ∀ k y, 0 ≤ f k y)
    (hf_cs : ∀ k, HasCompactSupport (f k)) (hf_int_pos : ∀ k, 0 < ∫ y, f k y)
    (hMk_ae : ∀ k, ∀ᵐ y, ‖f k y‖ ≤ Mk k)
    {t : ℝ} (ht_pos : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (heatFlowF B p f t) x ≤ heatFlowDtF B p f t x := by
  let Bmap (k : Fin m) := rectToEuclideanCLM (B k)
  let u (k : Fin m) := heatKernel t ⋆ f k
  have hu_pos : ∀ k y, 0 < u k y := fun k y =>
    heatKernel_conv_pos ht_pos (hf_cont k) (hf_nn k) (hf_cs k) (hf_int_pos k) y
  let v (k : Fin m) : EuclideanSpace ℝ (Fin (r k)) :=
    (u k (Bmap k x))⁻¹ • gradient (u k) (Bmap k x)
  let w : EuclideanSpace ℝ (Fin n) := ∑ j : Fin m, p j • rectToEuclideanCLM (B j)ᵀ (v j)
  have hterm_c2 : ∀ k : Fin m,
      ContDiffAt ℝ 2 (fun y => p k * Real.log (u k (Bmap k y))) x := fun k =>
    contDiffAt_const.mul
      (((((contDiff_heatKernel_convolution ht_pos (hMk_ae k)).of_le (by simp)).contDiffAt).comp
        x (Bmap k).contDiff.contDiffAt).log (ne_of_gt (hu_pos k _)))
  have hg_c2 : ContDiffAt ℝ 2 (heatFlowG B p f t) x :=
    ContDiffAt.sum fun k _ => hterm_c2 k
  have hΔF : Δ (heatFlowF B p f t) x =
      heatFlowF B p f t x * ‖gradient (heatFlowG B p f t) x‖ ^ 2 +
        heatFlowF B p f t x * Δ (heatFlowG B p f t) x := by
    have h1 := ContDiffAt.laplacian_comp (F := Real.exp) (q := heatFlowG B p f t) (x := x)
      Real.contDiff_exp.contDiffAt hg_c2
    simp only [Real.deriv_exp, Function.comp_def] at h1
    exact h1
  have hgrad_g : gradient (heatFlowG B p f t) x = w := by
    have hterm : ∀ k : Fin m,
        gradient (fun y => p k * Real.log (u k (Bmap k y))) x =
          p k • rectToEuclideanCLM (B k)ᵀ (v k) := fun k => by
      have hu_d : DifferentiableAt ℝ (u k) (Bmap k x) :=
        ((contDiff_heatKernel_convolution ht_pos (hMk_ae k)).differentiable (by simp)) _
      have hcomp_d : DifferentiableAt ℝ (u k ∘ Bmap k) x :=
        hu_d.comp x (Bmap k).differentiableAt
      apply ext_inner_right ℝ
      intro z
      rw [gradient, InnerProductSpace.toDual_symm_apply]
      have hlog_d : HasFDerivAt (fun y => p k * Real.log (u k (Bmap k y)))
          ((p k * (u k (Bmap k x))⁻¹) • fderiv ℝ (u k ∘ Bmap k) x) x := by
        have h1 := (Real.hasDerivAt_log (ne_of_gt (hu_pos k _))).comp_hasFDerivAt
          x hcomp_d.hasFDerivAt
        simpa [smul_smul] using h1.const_mul (p k)
      rw [hlog_d.fderiv, smul_apply, smul_eq_mul]
      dsimp only [v]
      rw [real_inner_smul_left, map_smul, real_inner_smul_left,
        ← gradient_comp_rectToEuclideanCLM (B k) hu_d, gradient,
          InnerProductSpace.toDual_symm_apply]
      ring
    apply ext_inner_right ℝ
    intro z
    rw [gradient, InnerProductSpace.toDual_symm_apply]
    have hsum_d : HasFDerivAt (heatFlowG B p f t)
        (∑ k : Fin m, fderiv ℝ (fun y => p k * Real.log (u k (Bmap k y))) x) x :=
      HasFDerivAt.fun_sum fun k _ => ((hterm_c2 k).differentiableAt (by norm_num)).hasFDerivAt
    rw [hsum_d.fderiv, sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hterm k, gradient, InnerProductSpace.toDual_symm_apply]
  have hΔ_g : Δ (heatFlowG B p f t) x =
      ∑ k : Fin m, p k * (Δ (u k) (Bmap k x) / u k (Bmap k x) - ‖v k‖ ^ 2) := by
    have hΔ_sum : Δ (heatFlowG B p f t) x =
        ∑ k : Fin m, Δ (fun y => p k * Real.log (u k (Bmap k y))) x := by
      let en := EuclideanSpace.basisFun (Fin n) ℝ
      rw [laplacian_eq_sum_fderiv_fderiv_apply en ((hg_c2.fderiv_right (m :=
        1) (by norm_num)).differentiableAt (by norm_num))]
      have hEach : ∀ k : Fin m,
          Δ (fun y => p k * Real.log (u k (Bmap k y))) x =
            ∑ i : Fin n, fderiv ℝ (fun y =>
              fderiv ℝ (fun z => p k * Real.log (u k (Bmap k z))) y (en i)) x (en i) :=
        fun k => laplacian_eq_sum_fderiv_fderiv_apply en
          (((hterm_c2 k).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      simp_rw [hEach]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfg : ∀ᶠ y in 𝓝 x,
          fderiv ℝ (heatFlowG B p f t) y (en i) =
            ∑ k : Fin m, fderiv ℝ (fun z => p k * Real.log (u k (Bmap k z))) y (en i) := by
        have hev : ∀ k : Fin m, ∀ᶠ y in 𝓝 x,
            DifferentiableAt ℝ (fun z => p k * Real.log (u k (Bmap k z))) y := fun k =>
          ((hterm_c2 k).eventually (by decide : (2 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞))).mono
            fun y hy => hy.differentiableAt (by norm_num)
        rw [← Filter.eventually_all] at hev
        filter_upwards [hev] with y hy
        change fderiv ℝ (fun z => ∑ k : Fin m, p k * Real.log (u k (Bmap k z))) y (en i) = _
        rw [(HasFDerivAt.fun_sum fun k _ => (hy k).hasFDerivAt).fderiv, sum_apply]
      have hD2 : HasFDerivAt
          (fun y => ∑ k : Fin m, fderiv ℝ (fun z => p k * Real.log (u k (Bmap k z))) y (en i))
          (∑ k : Fin m,
            fderiv ℝ (fun y => fderiv ℝ (fun z => p k * Real.log (u k (Bmap k z))) y (en i)) x)
          x :=
        HasFDerivAt.fun_sum fun k _ =>
          ((ContinuousLinearMap.apply ℝ ℝ (en i)).differentiableAt.comp x
            (((hterm_c2 k).fderiv_right (m := 1) (by norm_num)).differentiableAt
              (by norm_num))).hasFDerivAt
      rw [(hD2.congr_of_eventuallyEq hfg).fderiv, sum_apply]
    rw [hΔ_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hlog_c2 : ContDiffAt ℝ 2 (fun y => Real.log (u k (Bmap k y))) x :=
      ((((contDiff_heatKernel_convolution ht_pos (hMk_ae k)).of_le (by simp)).contDiffAt).comp
        x (Bmap k).contDiff.contDiffAt).log (ne_of_gt (hu_pos k _))
    have hsmul : Δ (fun y => p k * Real.log (u k (Bmap k y))) x =
        p k * Δ (fun y => Real.log (u k (Bmap k y))) x := by
      have h1 := ContDiffAt.laplacian_fun_mul (f := fun _ => p k)
        (g := fun y => Real.log (u k (Bmap k y))) contDiffAt_const hlog_c2
      have hgrad0 : gradient (fun _ : EuclideanSpace ℝ (Fin n) => p k) x = 0 := by
        rw [gradient, fderiv_const_apply]; simp
      have hlap0 : Δ (fun _ : EuclideanSpace ℝ (Fin n) => p k) x = 0 := by
        rw [InnerProductSpace.laplacian_const]; rfl
      simpa [hgrad0, hlap0] using h1
    rw [hsmul]
    congr 1
    have hu_c2 : ContDiffAt ℝ 2 (u k ∘ Bmap k) x :=
      (((contDiff_heatKernel_convolution ht_pos (hMk_ae k)).of_le (by simp)).contDiffAt).comp
        x (Bmap k).contDiff.contDiffAt
    have hlog_comp := ContDiffAt.laplacian_comp (F := Real.log) (q := u k ∘ Bmap k) (x := x)
      (ContDiffAt.log contDiffAt_id (ne_of_gt (hu_pos k _))) hu_c2
    have hderiv2_log : deriv (deriv Real.log) (u k (Bmap k x)) = -(u k (Bmap k x))⁻¹ ^ 2 := by
      have hev : ∀ᶠ a in 𝓝 (u k (Bmap k x)), deriv Real.log a = a⁻¹ :=
        Filter.eventually_of_mem (Ioi_mem_nhds (hu_pos k _)) fun a ha =>
          (Real.hasDerivAt_log (ne_of_gt ha)).deriv
      have hd := (hasDerivAt_inv (ne_of_gt (hu_pos k _))).congr_of_eventuallyEq hev
      rw [hd.deriv]; ring
    have hderiv1_log : deriv Real.log (u k (Bmap k x)) = (u k (Bmap k x))⁻¹ :=
      (Real.hasDerivAt_log (ne_of_gt (hu_pos k _))).deriv
    have hgrad_norm : ‖gradient (u k ∘ Bmap k) x‖ = ‖gradient (u k) (Bmap k x)‖ := by
      rw [gradient_comp_rectToEuclideanCLM (B k)
        ((contDiff_heatKernel_convolution ht_pos (hMk_ae k)).differentiable (by simp) _),
        coisometry_norm_transpose (horth k)]
    have hlap_comp : Δ (u k ∘ Bmap k) x = Δ (u k) (Bmap k x) :=
      laplacian_comp_coisometry (horth k)
        (((contDiff_heatKernel_convolution ht_pos (hMk_ae k)).of_le (by simp)).contDiffAt)
    have hv_norm : ‖v k‖ ^ 2 = (u k (Bmap k x))⁻¹ ^ 2 * ‖gradient (u k) (Bmap k x)‖ ^ 2 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hu_pos k _).le), mul_pow]
    change Δ (Real.log ∘ (u k ∘ Bmap k)) x = _
    rw [hlog_comp]
    simp only [Function.comp_apply]
    rw [hderiv2_log, hderiv1_log, hgrad_norm, hlap_comp, hv_norm]
    ring
  have hpoint : heatFlowDtF B p f t x = Δ (heatFlowF B p f t) x +
      heatFlowF B p f t x * ∑ k : Fin m, p k * ‖v k - Bmap k w‖ ^ 2 := by
    rw [hΔF, hgrad_g, hΔ_g]
    have hsplit : ∑ k : Fin m, p k * (Δ (u k) (Bmap k x) / u k (Bmap k x) - ‖v k‖ ^ 2) =
        (∑ k : Fin m, p k * (Δ (u k) (Bmap k x) / u k (Bmap k x))) -
          ∑ k : Fin m, p k * ‖v k‖ ^ 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, ← geometric_norm_sq_sub_sum hframe v]
    dsimp only [heatFlowDtF, w, u, Bmap]
    ring
  rw [hpoint]
  have hnn : 0 ≤ heatFlowF B p f t x * ∑ k : Fin m, p k * ‖v k - Bmap k w‖ ^ 2 :=
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (sq_nonneg _))
  linarith

private lemma heatFlowF_coord_deriv_bounds {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ} {p : Fin m → ℝ}
    (hp : ∀ k, 0 ≤ p k) (horth : ∀ k, B k * (B k)ᵀ = 1)
    {f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ} {R : ℝ} {Mk : Fin m → ℝ}
    (hR1 : 1 ≤ R) (hf_cont : ∀ k, Continuous (f k)) (hf_nn : ∀ k y, 0 ≤ f k y)
    (hf_cs : ∀ k, HasCompactSupport (f k)) (hf_supp : ∀ k y, R < ‖y‖ → f k y = 0)
    (hf_int_pos : ∀ k, 0 < ∫ y, f k y) (hMk_ae : ∀ k, ∀ᵐ y, ‖f k y‖ ≤ Mk k)
    {t : ℝ} (ht_pos : 0 < t) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    let ei := EuclideanSpace.basisFun (Fin n) ℝ i
    |fderiv ℝ (heatFlowF B p f t) x ei| ≤
      heatFlowF B p f t x * (∑ k : Fin m, p k * ((‖x‖ + R) / (2 * t))) ∧
    |fderiv ℝ (fun y => fderiv ℝ (heatFlowF B p f t) y ei) x ei| ≤
      heatFlowF B p f t x * ((∑ k : Fin m, p k * ((‖x‖ + R) / (2 * t))) ^ 2 +
        ∑ k : Fin m, p k * (((‖x‖ + R) / (2 * t)) ^ 2 + 1 / (2 * t) +
          ((‖x‖ + R) / (2 * t)) ^ 2)) := by
  intro ei
  let Bmap (k : Fin m) := rectToEuclideanCLM (B k)
  let u (k : Fin m) := heatKernel t ⋆ f k
  have hu_pos : ∀ k y, 0 < u k y := fun k y =>
    heatKernel_conv_pos ht_pos (hf_cont k) (hf_nn k) (hf_cs k) (hf_int_pos k) y
  have hei_norm : ‖ei‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i
  have hB_ei : ∀ k, ‖Bmap k ei‖ ≤ 1 := fun k => by
    simpa [hei_norm] using coisometry_norm_le (horth k) ei
  have hdg : ∀ y : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (heatFlowG B p f t) y ei =
        ∑ k : Fin m, p k * (fderiv ℝ (u k) (Bmap k y) (Bmap k ei) / u k (Bmap k y)) := fun y => by
    have hsum_d : HasFDerivAt (heatFlowG B p f t)
        (∑ k : Fin m, (p k * (u k (Bmap k y))⁻¹) •
          ((fderiv ℝ (u k) (Bmap k y)).comp (Bmap k))) y :=
      HasFDerivAt.fun_sum fun k _ => by
        have hu_d : HasFDerivAt (u k) (fderiv ℝ (u k) (Bmap k y)) (Bmap k y) :=
          ((contDiff_heatKernel_convolution ht_pos (hMk_ae k)).differentiable
            (by simp) _).hasFDerivAt
        have h1 := (Real.hasDerivAt_log (ne_of_gt (hu_pos k _))).comp_hasFDerivAt
          y (hu_d.comp y (Bmap k).hasFDerivAt)
        simpa [smul_smul] using h1.const_mul (p k)
    rw [hsum_d.fderiv, sum_apply]
    refine Finset.sum_congr rfl fun k _ => by
      simp [smul_apply, ContinuousLinearMap.comp_apply, div_eq_mul_inv]; ring
  have hdF : ∀ y : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (heatFlowF B p f t) y ei =
        heatFlowF B p f t y * fderiv ℝ (heatFlowG B p f t) y ei := fun y => by
    have hg_c2 : ContDiff ℝ 2 (heatFlowG B p f t) :=
      ContDiff.sum fun k _ => ContDiff.mul contDiff_const
        ((((contDiff_heatKernel_convolution ht_pos (hMk_ae k)).of_le (by simp)).comp
          (Bmap k).contDiff).log fun z => ne_of_gt (hu_pos k _))
    have hg_d := hg_c2.differentiable (by norm_num) y
    change fderiv ℝ (fun z => Real.exp (heatFlowG B p f t z)) y ei = _
    rw [(hg_d.hasFDerivAt.exp).fderiv, smul_apply, smul_eq_mul]
    rfl
  have h1_ratio : ∀ k, |fderiv ℝ (u k) (Bmap k x) (Bmap k ei)| / u k (Bmap k x) ≤
      (‖x‖ + R) / (2 * t) := fun k => by
    have hb := (heatKernel_conv_deriv_ratio_bounds ht_pos (hf_cont k) (hf_nn k) (hf_supp k)
      (Bmap k x) (Bmap k ei)).1
    have h1 := (div_le_iff₀ (hu_pos k _)).mpr hb
    have h2 : (‖Bmap k x‖ + R) * ‖Bmap k ei‖ ≤ ‖x‖ + R := by
      have hBx : ‖Bmap k x‖ + R ≤ ‖x‖ + R := by linarith [coisometry_norm_le (horth k) x]
      calc (‖Bmap k x‖ + R) * ‖Bmap k ei‖
          ≤ (‖x‖ + R) * 1 :=
            mul_le_mul hBx (hB_ei k) (norm_nonneg _) (by linarith [norm_nonneg x])
        _ = ‖x‖ + R := mul_one _
    exact h1.trans (div_le_div_of_nonneg_right h2 (by positivity))
  have hdg_bd : |fderiv ℝ (heatFlowG B p f t) x ei| ≤
      ∑ k : Fin m, p k * ((‖x‖ + R) / (2 * t)) := by
    rw [hdg x]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (hp k), abs_div, abs_of_pos (hu_pos k _)]
    exact mul_le_mul_of_nonneg_left (h1_ratio k) (hp k)
  refine ⟨?_, ?_⟩
  · rw [hdF x, abs_mul, abs_of_pos (heatFlowF_pos B p f t x)]
    exact mul_le_mul_of_nonneg_left hdg_bd (heatFlowF_pos B p f t x).le
  · have hdg2 : fderiv ℝ (fun y => fderiv ℝ (heatFlowG B p f t) y ei) x ei =
        ∑ k : Fin m, p k *
          (fderiv ℝ (fun z => fderiv ℝ (u k) z (Bmap k ei)) (Bmap k x) (Bmap k ei) /
              u k (Bmap k x) -
            (fderiv ℝ (u k) (Bmap k x) (Bmap k ei) / u k (Bmap k x)) ^ 2) := by
      have hfn_eq : (fun y => fderiv ℝ (heatFlowG B p f t) y ei) = fun y =>
          ∑ k : Fin m, p k * (fderiv ℝ (u k) (Bmap k y) (Bmap k ei) * (u k (Bmap k y))⁻¹) := by
        ext y; simp_rw [hdg y, div_eq_mul_inv]
      rw [hfn_eq]
      have hterm_d : ∀ k : Fin m,
          HasFDerivAt
            (fun y => p k * (fderiv ℝ (u k) (Bmap k y) (Bmap k ei) * (u k (Bmap k y))⁻¹))
            (p k •
              (fderiv ℝ (u k) (Bmap k x) (Bmap k ei) •
                  ((-(u k (Bmap k x) ^ 2)⁻¹) • ((fderiv ℝ (u k) (Bmap k x)).comp (Bmap k))) +
                (u k (Bmap k x))⁻¹ •
                  ((fderiv ℝ (fun z => fderiv ℝ (u k) z (Bmap k ei)) (Bmap k x)).comp (Bmap k))))
            x := fun k => by
        have hu_c2 : ContDiff ℝ 2 (u k) :=
          (contDiff_heatKernel_convolution ht_pos (hMk_ae k)).of_le (by simp)
        have hnum : HasFDerivAt (fun y => fderiv ℝ (u k) (Bmap k y) (Bmap k ei))
            ((fderiv ℝ (fun z => fderiv ℝ (u k) z (Bmap k ei)) (Bmap k x)).comp (Bmap k)) x := by
          have hd1 : DifferentiableAt ℝ (fun z => fderiv ℝ (u k) z (Bmap k ei)) (Bmap k x) :=
            (ContinuousLinearMap.apply ℝ ℝ (Bmap k ei)).differentiableAt.comp (Bmap k x)
              ((hu_c2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (Bmap k x))
          exact hd1.hasFDerivAt.comp x (Bmap k).hasFDerivAt
        have hden : HasFDerivAt (fun y => u k (Bmap k y))
            ((fderiv ℝ (u k) (Bmap k x)).comp (Bmap k)) x :=
          (hu_c2.differentiable (by norm_num) (Bmap k x)).hasFDerivAt.comp x (Bmap k).hasFDerivAt
        have hinv := (hasDerivAt_inv (ne_of_gt (hu_pos k _))).comp_hasFDerivAt x hden
        have hmul : HasFDerivAt
            (fun y => fderiv ℝ (u k) (Bmap k y) (Bmap k ei) * (u k (Bmap k y))⁻¹) _ x :=
          hnum.mul hinv
        exact hmul.const_mul (p k)
      rw [(HasFDerivAt.fun_sum fun k _ => hterm_d k).fderiv, sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      have hne : u k (Bmap k x) ≠ 0 := ne_of_gt (hu_pos k _)
      field_simp [hne]
      ring
    have hdF2 : fderiv ℝ (fun y => fderiv ℝ (heatFlowF B p f t) y ei) x ei =
        heatFlowF B p f t x * ((fderiv ℝ (heatFlowG B p f t) x ei) ^ 2 +
          fderiv ℝ (fun y => fderiv ℝ (heatFlowG B p f t) y ei) x ei) := by
      have hfn_eq : (fun y => fderiv ℝ (heatFlowF B p f t) y ei) =
          fun y => heatFlowF B p f t y * fderiv ℝ (heatFlowG B p f t) y ei :=
        funext hdF
      rw [hfn_eq]
      have hF_d : HasFDerivAt (heatFlowF B p f t) (fderiv ℝ (heatFlowF B p f t) x) x :=
        ((heatFlowF_contDiff B p hf_cont hf_nn hf_cs hf_int_pos hMk_ae ht_pos).differentiable
          (by norm_num) x).hasFDerivAt
      have hg_d1 : DifferentiableAt ℝ (fun y => fderiv ℝ (heatFlowG B p f t) y ei) x := by
        have hg_c2 : ContDiff ℝ 2 (heatFlowG B p f t) :=
          ContDiff.sum fun k _ => ContDiff.mul contDiff_const
            ((((contDiff_heatKernel_convolution ht_pos (hMk_ae k)).of_le (by simp)).comp
              (Bmap k).contDiff).log fun z => ne_of_gt (hu_pos k _))
        exact (ContinuousLinearMap.apply ℝ ℝ ei).differentiableAt.comp x
          ((hg_c2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
      have hmul : HasFDerivAt
          (fun y => heatFlowF B p f t y * fderiv ℝ (heatFlowG B p f t) y ei) _ x :=
        hF_d.mul hg_d1.hasFDerivAt
      rw [hmul.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hdF x]
      ring
    rw [hdF2, abs_mul, abs_of_pos (heatFlowF_pos B p f t x)]
    refine mul_le_mul_of_nonneg_left ?_ (heatFlowF_pos B p f t x).le
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdg_bd 2
    · rw [hdg2]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, abs_of_nonneg (hp k)]
      refine mul_le_mul_of_nonneg_left ?_ (hp k)
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_pos (hu_pos k _)]
        have hb2 := (heatKernel_conv_deriv_ratio_bounds ht_pos (hf_cont k) (hf_nn k)
          (hf_supp k) (Bmap k x) (Bmap k ei)).2.1
        have h1 := (div_le_iff₀ (hu_pos k _)).mpr hb2
        have h2 : (‖Bmap k x‖ + R) * ‖Bmap k ei‖ / (2 * t) ≤ (‖x‖ + R) / (2 * t) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hBx : ‖Bmap k x‖ + R ≤ ‖x‖ + R := by linarith [coisometry_norm_le (horth k) x]
          calc (‖Bmap k x‖ + R) * ‖Bmap k ei‖
              ≤ (‖x‖ + R) * 1 :=
                mul_le_mul hBx (hB_ei k) (norm_nonneg _) (by linarith [norm_nonneg x])
            _ = ‖x‖ + R := mul_one _
        have hsq1 : ((‖Bmap k x‖ + R) * ‖Bmap k ei‖ / (2 * t)) ^ 2 ≤
            ((‖x‖ + R) / (2 * t)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
        have hsq2 : ‖Bmap k ei‖ ^ 2 / (2 * t) ≤ 1 / (2 * t) :=
          div_le_div_of_nonneg_right
            (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hB_ei k) 2) (by positivity)
        linarith
      · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_div, abs_of_pos (hu_pos k _)]
        exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (hu_pos k _).le) (h1_ratio k) 2

private lemma heatFlowF_integral_dtF_nonneg {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ} {p : Fin m → ℝ}
    (hp : ∀ k, 0 ≤ p k) (horth : ∀ k, B k * (B k)ᵀ = 1)
    (hframe : ∑ k : Fin m, p k • ((B k)ᵀ * B k) = 1)
    {f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ} {R : ℝ} {Mk : Fin m → ℝ}
    (hR1 : 1 ≤ R) (hf_cont : ∀ k, Continuous (f k)) (hf_nn : ∀ k y, 0 ≤ f k y)
    (hf_cs : ∀ k, HasCompactSupport (f k)) (hf_supp : ∀ k y, R < ‖y‖ → f k y = 0)
    (hf_int_pos : ∀ k, 0 < ∫ y, f k y) (hMk_ae : ∀ k, ∀ᵐ y, ‖f k y‖ ≤ Mk k)
    {t : ℝ} (ht_pos : 0 < t) :
    0 ≤ ∫ x : EuclideanSpace ℝ (Fin n), heatFlowDtF B p f t x := by
  have hF_c2 := heatFlowF_contDiff B p hf_cont hf_nn hf_cs hf_int_pos hMk_ae ht_pos
  obtain ⟨C, hC, hbdF⟩ :=
    heatFlowF_gauss hp hframe hf_cont hf_nn hf_cs hf_supp hf_int_pos (t₂ := t) ht_pos
  have hF_bd : ∀ x, heatFlowF B p f t x ≤ C * exp (-‖x‖ ^ 2 / (8 * t)) :=
    fun x => hbdF t ⟨le_rfl, le_rfl⟩ x
  have hcoord := fun i x =>
    heatFlowF_coord_deriv_bounds hp horth hR1 hf_cont hf_nn hf_cs hf_supp hf_int_pos hMk_ae
      ht_pos i x
  let P : ℝ := ∑ k : Fin m, p k
  let en := EuclideanSpace.basisFun (Fin n) ℝ
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun k _ => hp k
  have hii_int : ∀ i : Fin n,
      Integrable (fun x => fderiv ℝ (fun y => fderiv ℝ (heatFlowF B p f t) y (en i)) x (en i)) :=
    fun i => by
      let K2 : ℝ := C * (((P / (2 * t)) ^ 2 + 2 * P / (4 * t ^ 2)) * (2 + 2 * R ^ 2) + P / (2 * t))
      have hint_dom := (integrable_poly_mul_exp_neg_sq (n := n) (c := 1 / (8 * t))
        (by positivity)).const_mul K2
      have hcont : Continuous
          (fun x => fderiv ℝ (fun y => fderiv ℝ (heatFlowF B p f t) y (en i)) x (en i)) := by
        have h1 : Continuous (fderiv ℝ (fderiv ℝ (heatFlowF B p f t))) :=
          (hF_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
        have hEq : (fun x => fderiv ℝ (fun y => fderiv ℝ (heatFlowF B p f t) y (en i)) x (en i)) =
            fun x => fderiv ℝ (fderiv ℝ (heatFlowF B p f t)) x (en i) (en i) := by
          ext x
          have hd := (hF_c2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
          have hclm : HasFDerivAt (fun y => fderiv ℝ (heatFlowF B p f t) y (en i))
              ((ContinuousLinearMap.apply ℝ ℝ (en i)).comp
                (fderiv ℝ (fderiv ℝ (heatFlowF B p f t)) x)) x :=
            (ContinuousLinearMap.apply ℝ ℝ (en i)).hasFDerivAt.comp x hd.hasFDerivAt
          rw [hclm.fderiv]; rfl
        rw [hEq]
        exact (((ContinuousLinearMap.apply ℝ ℝ (en i)).compL ℝ _ _ _
          (ContinuousLinearMap.apply ℝ _ (en i))).continuous).comp h1
      refine hint_dom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      have hbd2 := (hcoord i x).2
      have hsum1 : ∑ k : Fin m, p k * ((‖x‖ + R) / (2 * t)) = P * ((‖x‖ + R) / (2 * t)) := by
        rw [← Finset.sum_mul]
      have hsum2 : ∑ k : Fin m, p k * (((‖x‖ + R) / (2 * t)) ^ 2 + 1 / (2 * t) +
          ((‖x‖ + R) / (2 * t)) ^ 2) = P * (2 * ((‖x‖ + R) / (2 * t)) ^ 2 + 1 / (2 * t)) := by
        rw [← Finset.sum_mul]; ring
      rw [hsum1, hsum2] at hbd2
      have hsq_xR : (‖x‖ + R) ^ 2 ≤ (2 + 2 * R ^ 2) * (1 + ‖x‖ ^ 2) := by
        have h1 : (‖x‖ + R) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * R ^ 2 := by nlinarith [sq_nonneg (‖x‖ - R)]
        nlinarith [sq_nonneg ‖x‖, sq_nonneg R]
      have hpoly : (P * ((‖x‖ + R) / (2 * t))) ^ 2 +
          P * (2 * ((‖x‖ + R) / (2 * t)) ^ 2 + 1 / (2 * t)) ≤
          (((P / (2 * t)) ^ 2 + 2 * P / (4 * t ^ 2)) * (2 + 2 * R ^ 2) + P / (2 * t)) *
            (1 + ‖x‖ ^ 2) := by
        have hrew : (P * ((‖x‖ + R) / (2 * t))) ^ 2 +
            P * (2 * ((‖x‖ + R) / (2 * t)) ^ 2 + 1 / (2 * t)) =
            ((P / (2 * t)) ^ 2 + 2 * P / (4 * t ^ 2)) * (‖x‖ + R) ^ 2 + P / (2 * t) := by
          field_simp [ne_of_gt ht_pos]; ring
        rw [hrew]
        have hc1 : 0 ≤ (P / (2 * t)) ^ 2 + 2 * P / (4 * t ^ 2) := by positivity
        have hc2 : 0 ≤ P / (2 * t) := by positivity
        nlinarith [sq_nonneg ‖x‖]
      calc |fderiv ℝ (fun y => fderiv ℝ (heatFlowF B p f t) y (en i)) x (en i)|
          ≤ heatFlowF B p f t x * ((P * ((‖x‖ + R) / (2 * t))) ^ 2 +
              P * (2 * ((‖x‖ + R) / (2 * t)) ^ 2 + 1 / (2 * t))) := hbd2
        _ ≤ (C * exp (-‖x‖ ^ 2 / (8 * t))) *
              ((((P / (2 * t)) ^ 2 + 2 * P / (4 * t ^ 2)) * (2 + 2 * R ^ 2) + P / (2 * t)) *
                (1 + ‖x‖ ^ 2)) :=
            mul_le_mul (hF_bd x) hpoly (by positivity) (by positivity)
        _ = K2 * ((1 + ‖x‖ ^ 2) * exp (-(1 / (8 * t)) * ‖x‖ ^ 2)) := by
            dsimp only [K2]; rw [show -‖x‖ ^ 2 / (8 * t) = -(1 / (8 * t)) * ‖x‖ ^ 2 by ring]; ring
  have hdecay : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin n)),
      Tendsto (fun s : ℝ => fderiv ℝ (heatFlowF B p f t) (x + s • en i) (en i)) atBot (𝓝 0) ∧
      Tendsto (fun s : ℝ => fderiv ℝ (heatFlowF B p f t) (x + s • en i) (en i)) atTop (𝓝 0) :=
    fun i x => by
      let K1 : ℝ := C * (P * R / (2 * t))
      have hbound_s : ∀ s : ℝ, ‖fderiv ℝ (heatFlowF B p f t) (x + s • en i) (en i)‖ ≤
          K1 * ((1 + ‖x + s • en i‖) * exp (-(1 / (8 * t)) * ‖x + s • en i‖ ^ 2)) := fun s => by
        rw [Real.norm_eq_abs]
        have h1 := (hcoord i (x + s • en i)).1
        have hsum1 : ∑ k : Fin m, p k * ((‖x + s • en i‖ + R) / (2 * t)) =
            P * ((‖x + s • en i‖ + R) / (2 * t)) := by rw [← Finset.sum_mul]
        rw [hsum1] at h1
        have hlin : P * ((‖x + s • en i‖ + R) / (2 * t)) ≤
            (P * R / (2 * t)) * (1 + ‖x + s • en i‖) := by
          have hle : ‖x + s • en i‖ + R ≤ R * (1 + ‖x + s • en i‖) := by
            nlinarith [norm_nonneg (x + s • en i)]
          exact (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hle (by positivity : 0 ≤ 2 * t)) hP0).trans_eq (by ring)
        calc |fderiv ℝ (heatFlowF B p f t) (x + s • en i) (en i)|
            ≤ (C * exp (-‖x + s • en i‖ ^ 2 / (8 * t))) *
                ((P * R / (2 * t)) * (1 + ‖x + s • en i‖)) :=
              h1.trans (mul_le_mul (hF_bd _) hlin (by positivity) (by positivity))
          _ = K1 * ((1 + ‖x + s • en i‖) * exp (-(1 / (8 * t)) * ‖x + s • en i‖ ^ 2)) := by
              dsimp only [K1]
              rw [show -‖x + s • en i‖ ^ 2 / (8 * t) = -(1 / (8 * t)) * ‖x + s • en i‖ ^ 2 by ring]
              ring
      have hlim := tendsto_poly_exp_neg_sq_line (c := 1 / (8 * t)) (by positivity) x
        (en i) (en.orthonormal.1 i)
      exact ⟨squeeze_zero_norm hbound_s (by simpa using hlim.1.const_mul K1),
        squeeze_zero_norm hbound_s (by simpa using hlim.2.const_mul K1)⟩
  have hΔ_zero : ∫ x : EuclideanSpace ℝ (Fin n), Δ (heatFlowF B p f t) x = 0 :=
    integral_laplacian_eq_zero hF_c2 hii_int hdecay
  have hΔ_int : Integrable (Δ (heatFlowF B p f t)) := by
    have hlap : Δ (heatFlowF B p f t) = fun x =>
        ∑ i : Fin n, fderiv ℝ (fun y => fderiv ℝ (heatFlowF B p f t) y (en i)) x (en i) :=
      funext fun x => laplacian_eq_sum_fderiv_fderiv_apply en
        ((hF_c2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
    rw [hlap]
    exact integrable_finsetSum _ fun i _ => hii_int i
  have hdtF_int : Integrable (heatFlowDtF B p f t) := by
    let K_lap : ℝ := ∑ k : Fin m, p k * (2 / (4 * t ^ 2) + (r k : ℝ) / (2 * t) +
      2 * R ^ 2 / (4 * t ^ 2))
    refine ((integrable_poly_mul_exp_neg_sq (n := n) (c := 1 / (8 * t))
      (by positivity)).const_mul (C * K_lap)).mono'
      (heatFlowDtF_aestronglyMeasurable B p hf_cont hf_nn hf_cs hf_int_pos hMk_ae ht_pos)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, heatFlowDtF, abs_mul, abs_of_pos (heatFlowF_pos B p f t x)]
    have hsum_le := heatFlowDtF_abs_ratio_le hp horth (by linarith) hf_cont hf_nn hf_cs hf_supp
      hf_int_pos ht_pos le_rfl x
    calc heatFlowF B p f t x *
          |∑ k : Fin m, p k * (Δ (heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x) /
            (heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) x))|
        ≤ (C * exp (-‖x‖ ^ 2 / (8 * t))) * (K_lap * (1 + ‖x‖ ^ 2)) :=
          mul_le_mul (hF_bd x) hsum_le (abs_nonneg _) (by positivity)
      _ = (C * K_lap) * ((1 + ‖x‖ ^ 2) * exp (-(1 / (8 * t)) * ‖x‖ ^ 2)) := by
          rw [show -‖x‖ ^ 2 / (8 * t) = -(1 / (8 * t)) * ‖x‖ ^ 2 by ring]
          ring
  calc (0 : ℝ) = ∫ x, Δ (heatFlowF B p f t) x := hΔ_zero.symm
    _ ≤ ∫ x, heatFlowDtF B p f t x :=
      integral_mono hΔ_int hdtF_int fun x =>
        heatFlowF_pointwise_ge_laplacian hp horth hframe hf_cont hf_nn hf_cs hf_int_pos hMk_ae
          ht_pos x

private lemma heatFlowF_scaled_eq {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ} {p : Fin m → ℝ}
    (horth : ∀ k, B k * (B k)ᵀ = 1) (hframe : ∑ k : Fin m, p k • ((B k)ᵀ * B k) = 1)
    {f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ}
    (hf_cont : ∀ k, Continuous (f k)) (hf_nn : ∀ k y, 0 ≤ f k y)
    (hf_cs : ∀ k, HasCompactSupport (f k)) (hf_int_pos : ∀ k, 0 < ∫ y, f k y)
    {t : ℝ} (ht : 0 < t) (ξ : EuclideanSpace ℝ (Fin n)) :
    (√t) ^ n * heatFlowF B p f t (√t • ξ) =
      ∏ k : Fin m, (∫ y : EuclideanSpace ℝ (Fin (r k)),
        heatKernel 1 (rectToEuclideanCLM (B k) ξ - (√t)⁻¹ • y) * f k y) ^ (p k) := by
  have hst : 0 < √t := Real.sqrt_pos.mpr ht
  rw [heatFlowF_eq_prod hf_cont hf_nn hf_cs hf_int_pos ht]
  have hscale : ∀ k : Fin m,
      (heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) (√t • ξ)) =
        (√t)⁻¹ ^ r k * ∫ y : EuclideanSpace ℝ (Fin (r k)),
          heatKernel 1 (rectToEuclideanCLM (B k) ξ - (√t)⁻¹ • y) * f k y := fun k => by
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub_left_eq_self
      (fun z => heatKernel t z * f k (rectToEuclideanCLM (B k) (√t • ξ) - z))
      volume (rectToEuclideanCLM (B k) (√t • ξ))]
    simp_rw [sub_sub_cancel]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [heatKernel_eq_mul_heatKernel_one_smul ht.le,
      show Module.finrank ℝ (EuclideanSpace ℝ (Fin (r k))) = r k by simp,
      map_smul, smul_sub, inv_smul_smul₀ (ne_of_gt hst)]
    ring
  have hprod_pow : (√t) ^ n * ∏ k : Fin m, ((√t)⁻¹ ^ r k) ^ (p k) = 1 := by
    have h1 : ∀ k : Fin m, ((√t)⁻¹ ^ r k) ^ (p k) = (√t) ^ (-(p k * (r k : ℝ))) := fun k => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hst.le),
        Real.inv_rpow hst.le, ← Real.rpow_neg hst.le]
      congr 1; ring
    simp_rw [h1, ← Real.rpow_sum_of_pos hst, ← Real.rpow_natCast, ← Real.rpow_add hst]
    have hsum : (n : ℝ) + ∑ k : Fin m, -(p k * (r k : ℝ)) = 0 := by
      rw [Finset.sum_neg_distrib, geometric_sum_rank horth hframe]; ring
    rw [hsum, Real.rpow_zero]
  have hint_nn : ∀ k : Fin m,
      0 ≤ ∫ y : EuclideanSpace ℝ (Fin (r k)),
        heatKernel 1 (rectToEuclideanCLM (B k) ξ - (√t)⁻¹ • y) * f k y := fun k =>
    integral_nonneg fun y => mul_nonneg (heatKernel_pos zero_lt_one _).le (hf_nn k y)
  calc (√t) ^ n * ∏ k : Fin m, ((heatKernel t ⋆ f k) (rectToEuclideanCLM (B k) (√t • ξ))) ^ (p k)
      = (√t) ^ n * ∏ k : Fin m, (((√t)⁻¹ ^ r k) ^ (p k) *
          (∫ y, heatKernel 1 (rectToEuclideanCLM (B k) ξ - (√t)⁻¹ • y) * f k y) ^ (p k)) := by
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [hscale k, Real.mul_rpow (by positivity) (hint_nn k)]
    _ = ((√t) ^ n * ∏ k : Fin m, ((√t)⁻¹ ^ r k) ^ (p k)) *
          ∏ k : Fin m, (∫ y, heatKernel 1 (rectToEuclideanCLM (B k) ξ - (√t)⁻¹ • y) * f k y) ^
            (p k) := by
        rw [Finset.prod_mul_distrib, mul_assoc]
    _ = _ := by rw [hprod_pow, one_mul]

private lemma heatFlowF_tendsto_top {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ} {p : Fin m → ℝ}
    (hp : ∀ k, 0 ≤ p k) (horth : ∀ k, B k * (B k)ᵀ = 1)
    (hframe : ∑ k : Fin m, p k • ((B k)ᵀ * B k) = 1)
    {f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ} {R : ℝ} {Mk : Fin m → ℝ}
    (hf_cont : ∀ k, Continuous (f k)) (hf_nn : ∀ k y, 0 ≤ f k y)
    (hf_cs : ∀ k, HasCompactSupport (f k)) (hf_supp : ∀ k y, R < ‖y‖ → f k y = 0)
    (hf_int_pos : ∀ k, 0 < ∫ y, f k y) (hMk_ae : ∀ k, ∀ᵐ y, ‖f k y‖ ≤ Mk k) :
    Tendsto (fun t => ∫ x : EuclideanSpace ℝ (Fin n), heatFlowF B p f t x) atTop
      (𝓝 (∏ k : Fin m, (∫ y, f k y) ^ (p k))) := by
  let Bmap (k : Fin m) := rectToEuclideanCLM (B k)
  let H (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
    ∏ k : Fin m, (∫ y : EuclideanSpace ℝ (Fin (r k)),
      heatKernel 1 (Bmap k ξ - (√t)⁻¹ • y) * f k y) ^ (p k)
  have hQ_eq_H : ∀ {t : ℝ}, 0 < t →
      ∫ x : EuclideanSpace ℝ (Fin n), heatFlowF B p f t x = ∫ ξ, H t ξ := fun {t} ht => by
    have hst : 0 < √t := Real.sqrt_pos.mpr ht
    have hsub := Measure.integral_comp_smul_of_nonneg (μ :=
      (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (heatFlowF B p f t) (√t) (hR := hst.le)
    have hfrn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    rw [hfrn, smul_eq_mul] at hsub
    have hQ_rew : ∫ x, heatFlowF B p f t x = (√t) ^ n * ∫ ξ, heatFlowF B p f t (√t • ξ) := by
      have hne : (√t) ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hst)
      rw [hsub]; field_simp [hne]
    rw [hQ_rew, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    exact heatFlowF_scaled_eq horth hframe hf_cont hf_nn hf_cs hf_int_pos ht ξ
  let Hlim (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
    (∏ k : Fin m, (∫ y, f k y) ^ (p k)) * heatKernel 1 ξ
  have hlim_int : ∫ ξ, Hlim ξ = ∏ k : Fin m, (∫ y, f k y) ^ (p k) := by
    dsimp only [Hlim]
    rw [integral_const_mul, integral_heatKernel zero_lt_one, mul_one]
  have hHlim_eq : ∀ ξ : EuclideanSpace ℝ (Fin n),
      Hlim ξ = ∏ k : Fin m, (heatKernel 1 (rectToEuclideanCLM (B k) ξ) * ∫ y, f k y) ^ (p k) :=
    fun ξ => by
      dsimp only [Hlim]
      have hprod_K : ∏ k : Fin m, (heatKernel 1 (rectToEuclideanCLM (B k) ξ)) ^ (p k) =
          heatKernel 1 ξ := by
        simp_rw [heatKernel_apply, show ∀ d : ℕ,
          Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d by intro d; simp]
        have hfac : ∀ k : Fin m,
            ((4 * π * 1) ^ (-(r k : ℝ) / 2) *
              exp (-‖rectToEuclideanCLM (B k) ξ‖ ^ 2 / (4 * 1))) ^ (p k) =
              (4 * π * 1) ^ (-(p k * (r k : ℝ)) / 2) *
                exp (-(p k * ‖rectToEuclideanCLM (B k) ξ‖ ^ 2) / (4 * 1)) := fun k => by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
            ← Real.rpow_mul (by positivity), ← Real.exp_mul]
          congr 2 <;> ring
        simp_rw [hfac, Finset.prod_mul_distrib,
          ← Real.rpow_sum_of_pos (by positivity : 0 < 4 * π * 1), ← Real.exp_sum]
        congr 2
        · simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div,
            geometric_sum_rank horth hframe]
        · simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div,
            geometric_sum_norm_sq hframe ξ]
      rw [← hprod_K, mul_comm, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ =>
        (Real.mul_rpow (heatKernel_pos zero_lt_one _).le (hf_int_pos k).le).symm
  let Cdom : ℝ := ∏ k : Fin m,
    ((4 * π * 1) ^ (-(r k : ℝ) / 2) * exp (R ^ 2 / 4) * (∫ y, f k y)) ^ (p k)
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ => Cdom * exp (-‖ξ‖ ^ 2 / 8)
  have hbound_int : Integrable bound := by
    have h1 := (integrable_poly_mul_exp_neg_sq (n := n) (c := 1 / 8) (by positivity)).const_mul Cdom
    refine h1.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun ξ => ?_)
    have hCdom_nn : 0 ≤ Cdom := Finset.prod_nonneg fun k _ =>
      Real.rpow_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (hf_int_pos k).le) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hCdom_nn (Real.exp_pos _).le),
      show -(1 / 8 : ℝ) * ‖ξ‖ ^ 2 = -‖ξ‖ ^ 2 / 8 by ring]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith [sq_nonneg ‖ξ‖])) hCdom_nn
  have hH_meas : ∀ᶠ t : ℝ in atTop, AEStronglyMeasurable (H t) volume := by
    refine Filter.eventually_of_mem (Filter.Ici_mem_atTop (1 : ℝ)) fun t ht => ?_
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hEq_H : H t = fun ξ => (√t) ^ n * heatFlowF B p f t (√t • ξ) :=
      funext fun ξ =>
        (heatFlowF_scaled_eq horth hframe hf_cont hf_nn hf_cs hf_int_pos ht_pos ξ).symm
    rw [hEq_H]
    have hc1 : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) => √t • ξ) :=
      (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin n) => √t).smul continuous_id
    have hc2 : Continuous (heatFlowF B p f t) :=
      (heatFlowF_contDiff B p hf_cont hf_nn hf_cs hf_int_pos hMk_ae ht_pos).continuous
    have hc3 : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (√t) ^ n * heatFlowF B p f t (√t • ξ)) :=
      (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin n) => (√t) ^ n).mul
        (hc2.comp hc1)
    exact hc3.aestronglyMeasurable
  have hH_bd : ∀ᶠ t : ℝ in atTop, ∀ᵐ ξ : EuclideanSpace ℝ (Fin n), ‖H t ξ‖ ≤ bound ξ := by
    refine Filter.eventually_of_mem (Filter.Ici_mem_atTop (1 : ℝ)) fun t ht =>
      Filter.Eventually.of_forall fun ξ => ?_
    have hst1 : 1 ≤ √t := Real.one_le_sqrt.mpr ht
    have hst_inv : (√t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hst1
    have hH_nn : 0 ≤ H t ξ := Finset.prod_nonneg fun k _ =>
      Real.rpow_nonneg (integral_nonneg fun y =>
        mul_nonneg (heatKernel_pos zero_lt_one _).le (hf_nn k y)) _
    rw [Real.norm_eq_abs, abs_of_nonneg hH_nn]
    have hfac : ∀ k : Fin m,
        (∫ y, heatKernel 1 (Bmap k ξ - (√t)⁻¹ • y) * f k y) ^ (p k) ≤
          ((4 * π * 1) ^ (-(r k : ℝ) / 2) * exp (R ^ 2 / 4) * (∫ y, f k y)) ^ (p k) *
            exp (-(p k * ‖Bmap k ξ‖ ^ 2) / 8) := fun k => by
      have hf_int : Integrable (f k) := (hf_cont k).integrable_of_hasCompactSupport (hf_cs k)
      have hinner_le : ∫ y, heatKernel 1 (Bmap k ξ - (√t)⁻¹ • y) * f k y ≤
          ((4 * π * 1) ^ (-(r k : ℝ) / 2) * exp (R ^ 2 / 4) * exp (-‖Bmap k ξ‖ ^ 2 / 8)) *
            ∫ y, f k y := by
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun y =>
            mul_nonneg (heatKernel_pos zero_lt_one _).le (hf_nn k y))
          (hf_int.const_mul _) (Filter.Eventually.of_forall fun y => ?_)
        by_cases hR : R < ‖y‖
        · simp [hf_supp k y hR]
        · push Not at hR
          refine mul_le_mul_of_nonneg_right ?_ (hf_nn k y)
          rw [heatKernel_apply, show Module.finrank ℝ (EuclideanSpace ℝ (Fin (r k))) = r k by simp,
            mul_assoc ((4 * π * 1) ^ _), ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hsy : ‖(√t)⁻¹ • y‖ ≤ R := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
            exact (mul_le_mul hst_inv hR (norm_nonneg y) zero_le_one).trans_eq (one_mul R)
          have htri : ‖Bmap k ξ‖ ≤ ‖Bmap k ξ - (√t)⁻¹ • y‖ + R := by
            have := norm_add_le (Bmap k ξ - (√t)⁻¹ • y) ((√t)⁻¹ • y)
            rw [sub_add_cancel] at this; linarith
          have hsq : ‖Bmap k ξ‖ ^ 2 ≤ 2 * ‖Bmap k ξ - (√t)⁻¹ • y‖ ^ 2 + 2 * R ^ 2 := by
            have h2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
            nlinarith [sq_nonneg (‖Bmap k ξ - (√t)⁻¹ • y‖ - R)]
          linarith
      have hrew : ((4 * π * 1) ^ (-(r k : ℝ) / 2) * exp (R ^ 2 / 4) * exp (-‖Bmap k ξ‖ ^ 2 / 8)) *
            ∫ y, f k y = ((4 * π * 1) ^ (-(r k : ℝ) / 2) * exp (R ^ 2 / 4) * ∫ y, f k y) *
            exp (-‖Bmap k ξ‖ ^ 2 / 8) := by ring
      rw [hrew] at hinner_le
      calc (∫ y, heatKernel 1 (Bmap k ξ - (√t)⁻¹ • y) * f k y) ^ (p k)
          ≤ (((4 * π * 1) ^ (-(r k : ℝ) / 2) * exp (R ^ 2 / 4) * ∫ y, f k y) *
              exp (-‖Bmap k ξ‖ ^ 2 / 8)) ^ (p k) :=
            Real.rpow_le_rpow (integral_nonneg fun y =>
              mul_nonneg (heatKernel_pos zero_lt_one _).le (hf_nn k y)) hinner_le (hp k)
        _ = ((4 * π * 1) ^ (-(r k : ℝ) / 2) * exp (R ^ 2 / 4) * ∫ y, f k y) ^ (p k) *
              (exp (-‖Bmap k ξ‖ ^ 2 / 8)) ^ (p k) :=
            Real.mul_rpow (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
              (hf_int_pos k).le) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_mul]; congr 2; ring
    calc H t ξ
        ≤ ∏ k : Fin m, (((4 * π * 1) ^ (-(r k : ℝ) / 2) * exp (R ^ 2 / 4) * (∫ y, f k y)) ^
            (p k) * exp (-(p k * ‖Bmap k ξ‖ ^ 2) / 8)) :=
          Finset.prod_le_prod₀ (fun k _ => Real.rpow_nonneg (integral_nonneg fun y =>
            mul_nonneg (heatKernel_pos zero_lt_one _).le (hf_nn k y)) _) fun k _ => hfac k
      _ = Cdom * exp (∑ k : Fin m, -(p k * ‖Bmap k ξ‖ ^ 2) / 8) := by
          rw [Finset.prod_mul_distrib, Real.exp_sum]
      _ = bound ξ := by
          dsimp only [bound, Bmap]; congr 2
          simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div,
            geometric_sum_norm_sq hframe ξ]
  have hH_pt : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n), Tendsto (fun t => H t ξ) atTop (𝓝 (Hlim ξ)) := by
    refine Filter.Eventually.of_forall fun ξ => ?_
    rw [hHlim_eq ξ]
    refine tendsto_finsetProd _ fun k _ => ?_
    have hinner : Tendsto (fun t : ℝ => ∫ y, heatKernel 1 (Bmap k ξ - (√t)⁻¹ • y) * f k y)
        atTop (𝓝 (heatKernel 1 (Bmap k ξ) * ∫ y, f k y)) := by
      rw [← integral_const_mul]
      have hf_int : Integrable (f k) := (hf_cont k).integrable_of_hasCompactSupport (hf_cs k)
      have hmeas_y : ∀ t : ℝ, AEStronglyMeasurable
          (fun y : EuclideanSpace ℝ (Fin (r k)) => heatKernel 1 (Bmap k ξ - (√t)⁻¹ • y) * f k y)
          volume := fun t => by
        have hlin : Continuous (fun y : EuclideanSpace ℝ (Fin (r k)) => Bmap k ξ - (√t)⁻¹ • y) :=
          continuous_const.sub
            ((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin (r k)) => (√t)⁻¹).smul
              continuous_id)
        exact (((contDiff_heatKernel 1 (k := 0)).continuous.comp hlin).mul
          (hf_cont k)).aestronglyMeasurable
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y => (4 * π * 1) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin (r k))) : ℝ) / 2) *
          f k y)
        (Filter.Eventually.of_forall hmeas_y)
        (Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_pos zero_lt_one _).le
            (hf_nn k y))]
          exact mul_le_mul_of_nonneg_right (heatKernel_le zero_lt_one _) (hf_nn k y))
        (hf_int.const_mul _) (Filter.Eventually.of_forall fun y => ?_)
      have hinv0 : Tendsto (fun t : ℝ => (√t)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
      have harg : Tendsto (fun t : ℝ => Bmap k ξ - (√t)⁻¹ • y) atTop (𝓝 (Bmap k ξ)) := by
        simpa using tendsto_const_nhds.sub (hinv0.smul_const y)
      exact (((contDiff_heatKernel 1 (k := 0)).continuous.tendsto _).comp harg).mul_const (f k y)
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (mul_pos
      (heatKernel_pos zero_lt_one _) (hf_int_pos k))))).tendsto.comp hinner
  have hH_lim : Tendsto (fun t => ∫ ξ, H t ξ) atTop (𝓝 (∫ ξ, Hlim ξ)) :=
    tendsto_integral_filter_of_dominated_convergence bound hH_meas hH_bd hbound_int hH_pt
  rw [← hlim_int]
  exact hH_lim.congr' (Filter.eventually_of_mem (Filter.Ioi_mem_atTop 0) fun t ht =>
    (hQ_eq_H ht).symm)

/-- Geometric Brascamp–Lieb inequality for compactly supported continuous positive-integral data:
for `B_k B_kᵀ = 1`, `∑ p_k B_kᵀ B_k = 1`, `p_k ≥ 0`, and `f_k ∈ C_c^+` with `∫ f_k > 0`,
`∫ x, ∏ k, (f_k (B_k x))^{p_k} ≤ ∏ k, (∫ f_k)^{p_k}`. -/
private lemma geometric_brascampLieb_cc_pos {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ} {p : Fin m → ℝ}
    (hp : ∀ k, 0 ≤ p k) (horth : ∀ k, B k * (B k)ᵀ = 1)
    (hframe : ∑ k : Fin m, p k • ((B k)ᵀ * B k) = 1)
    (f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ)
    (hf_cont : ∀ k, Continuous (f k))
    (hf_nn : ∀ k y, 0 ≤ f k y)
    (hf_cs : ∀ k, HasCompactSupport (f k))
    (hf_int_pos : ∀ k, 0 < ∫ y, f k y) :
    ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ∏ k : Fin m, ENNReal.ofReal (f k (rectToEuclideanCLM (B k) x)) ^ (p k) ≤
      ∏ k : Fin m, ENNReal.ofReal (∫ y, f k y) ^ (p k) := by
  have hrad : ∀ k : Fin m, ∃ Rk : ℝ, 1 ≤ Rk ∧ ∀ y, Rk < ‖y‖ → f k y = 0 := fun k => by
    obtain ⟨Rk, hRk⟩ := (hf_cs k).isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (r k)))
    refine ⟨max 1 Rk, le_max_left _ _, fun y hy => ?_⟩
    by_contra hne
    have hmem := hRk (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith [le_max_right 1 Rk]
  choose Rk hRk1 hRk_supp using hrad
  let R : ℝ := 1 + ∑ k : Fin m, Rk k
  have hR1 : 1 ≤ R := by
    have hsum : 0 ≤ ∑ k : Fin m, Rk k := Finset.sum_nonneg fun k _ => by linarith [hRk1 k]
    linarith
  have hf_supp : ∀ k y, R < ‖y‖ → f k y = 0 := fun k y hy => by
    have h1 : Rk k ≤ ∑ j : Fin m, Rk j :=
      Finset.single_le_sum (f := Rk) (fun j _ => by linarith [hRk1 j]) (Finset.mem_univ k)
    exact hRk_supp k y (by linarith)
  have hM_ex : ∀ k : Fin m, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ y, ‖f k y‖ ≤ Mk := fun k => by
    obtain ⟨Mk, hMk⟩ := (hf_cont k).bounded_above_of_compact_support (hf_cs k)
    exact ⟨max Mk 0, le_max_right _ _, fun y => (hMk y).trans (le_max_left _ _)⟩
  choose Mk _ hMk_le using hM_ex
  have hMk_ae : ∀ k, ∀ᵐ y, ‖f k y‖ ≤ Mk k := fun k => Filter.Eventually.of_forall (hMk_le k)
  let Q (t : ℝ) : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), heatFlowF B p f t x
  have hQ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt Q (∫ x, heatFlowDtF B p f t x) t := fun t ht =>
    heatFlowF_hasDerivAt_Q hp horth hframe (by linarith) hf_cont hf_nn hf_cs hf_supp hf_int_pos
      hMk_ae ht
  have hQ_mono : MonotoneOn Q (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => (hQ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht =>
        (hQ_deriv t (by simpa [interior_Ioi] using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht_pos : 0 < t := by simpa [interior_Ioi] using ht
        rw [(hQ_deriv t ht_pos).deriv]
        exact heatFlowF_integral_dtF_nonneg hp horth hframe hR1 hf_cont hf_nn hf_cs hf_supp
          hf_int_pos hMk_ae ht_pos)
  have hQ_tendsto_top :=
    heatFlowF_tendsto_top hp horth hframe hf_cont hf_nn hf_cs hf_supp hf_int_pos hMk_ae
  have hQ_le : ∀ {t : ℝ}, 0 < t → Q t ≤ ∏ k : Fin m, (∫ y, f k y) ^ (p k) := fun {t} ht => by
    refine ge_of_tendsto hQ_tendsto_top ?_
    filter_upwards [Filter.Ici_mem_atTop t] with s hs
    exact hQ_mono ht (lt_of_lt_of_le ht hs) hs
  let seq (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hseq_pos : ∀ j : ℕ, 0 < seq j := fun j => by dsimp only [seq]; positivity
  have hseq_nhds : Tendsto seq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall hseq_pos⟩
  have hpt_lim : ∀ x : EuclideanSpace ℝ (Fin n),
      Tendsto (fun j : ℕ => ENNReal.ofReal (heatFlowF B p f (seq j) x)) atTop
        (𝓝 (∏ k : Fin m, ENNReal.ofReal (f k (rectToEuclideanCLM (B k) x)) ^ (p k))) :=
    fun x => by
      have hR_lim : Tendsto (fun j : ℕ => heatFlowF B p f (seq j) x) atTop
          (𝓝 (∏ k : Fin m, (f k (rectToEuclideanCLM (B k) x)) ^ (p k))) := by
        rw [show (fun j : ℕ => heatFlowF B p f (seq j) x) = fun j : ℕ =>
            ∏ k : Fin m, ((heatKernel (seq j) ⋆ f k) (rectToEuclideanCLM (B k) x)) ^ (p k) from
          funext fun j => heatFlowF_eq_prod hf_cont hf_nn hf_cs hf_int_pos (hseq_pos j) x]
        refine tendsto_finsetProd _ fun k _ => ?_
        have hu_lim : Tendsto
            (fun j : ℕ => (heatKernel (seq j) ⋆ f k) (rectToEuclideanCLM (B k) x)) atTop
            (𝓝 (f k (rectToEuclideanCLM (B k) x))) :=
          (tendsto_heatKernel_convolution (g := f k) (hf_cont k).aestronglyMeasurable
            (hMk_ae k) (hf_cont k).continuousAt (x₀ := rectToEuclideanCLM (B k) x)).comp
            (hseq_nhds.prodMk tendsto_const_nhds)
        by_cases hpk : p k = 0
        · simp [hpk]
        · exact ((Real.continuous_rpow_const (hp k)).tendsto _).comp hu_lim
      have hofReal : ENNReal.ofReal (∏ k : Fin m, (f k (rectToEuclideanCLM (B k) x)) ^ (p k)) =
          ∏ k : Fin m, ENNReal.ofReal (f k (rectToEuclideanCLM (B k) x)) ^ (p k) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun k _ => Real.rpow_nonneg (hf_nn k _) _]
        exact Finset.prod_congr rfl fun k _ =>
          (ENNReal.ofReal_rpow_of_nonneg (hf_nn k _) (hp k)).symm
      rw [← hofReal]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR_lim
  have hfatou := lintegral_liminf_le (u := atTop)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (f := fun (j : ℕ) (x : EuclideanSpace ℝ (Fin n)) => ENNReal.ofReal (heatFlowF B p f (seq j) x))
    fun j => ENNReal.continuous_ofReal.measurable.comp
      (heatFlowF_contDiff B p hf_cont hf_nn hf_cs hf_int_pos hMk_ae
        (hseq_pos j)).continuous.measurable
  have hliminf_lhs : ∀ x : EuclideanSpace ℝ (Fin n),
      liminf (fun j : ℕ => ENNReal.ofReal (heatFlowF B p f (seq j) x)) atTop =
        ∏ k : Fin m, ENNReal.ofReal (f k (rectToEuclideanCLM (B k) x)) ^ (p k) :=
    fun x => (hpt_lim x).liminf_eq
  simp_rw [hliminf_lhs] at hfatou
  refine hfatou.trans ?_
  have hstep_le : ∀ j : ℕ,
      ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (heatFlowF B p f (seq j) x) ≤
        ∏ k : Fin m, ENNReal.ofReal (∫ y, f k y) ^ (p k) := fun j => by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (heatFlowF_integrable hp hframe hf_cont hf_nn hf_cs hf_supp hf_int_pos hMk_ae (hseq_pos j))
      (Filter.Eventually.of_forall fun x => (heatFlowF_pos B p f (seq j) x).le)]
    have hofReal_rhs : ENNReal.ofReal (∏ k : Fin m, (∫ y, f k y) ^ (p k)) =
        ∏ k : Fin m, ENNReal.ofReal (∫ y, f k y) ^ (p k) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun k _ => Real.rpow_nonneg (hf_int_pos k).le _]
      refine Finset.prod_congr rfl fun k _ =>
        (ENNReal.ofReal_rpow_of_nonneg (hf_int_pos k).le (hp k)).symm
    rw [← hofReal_rhs]
    exact ENNReal.ofReal_le_ofReal (hQ_le (hseq_pos j))
  exact Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hstep_le)

end HeatFlowCc

/-! ### Extension from `C_c^+` to all measurable nonnegative functions -/

section GeometricGeneral

private lemma exists_cc_approx_subseq {m : ℕ} {r : Fin m → ℕ}
    (g : (k : Fin m) → ℕ → EuclideanSpace ℝ (Fin (r k)) → ℝ)
    (f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ)
    (hg_meas : ∀ k j, AEStronglyMeasurable (g k j) volume)
    (hf_meas : ∀ k, AEStronglyMeasurable (f k) volume)
    (hlim : ∀ k, Tendsto (fun j : ℕ => ∫⁻ y, ‖g k j y - f k y‖ₑ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : Fin m,
      ∀ᵐ y : EuclideanSpace ℝ (Fin (r k)),
        Tendsto (fun j : ℕ => g k (φ j) y) atTop (𝓝 (f k y)) := by
  suffices h : ∀ (l : List (Fin m)), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k ∈ l, ∀ᵐ y : EuclideanSpace ℝ (Fin (r k)),
        Tendsto (fun j : ℕ => g k (φ j) y) atTop (𝓝 (f k y)) by
    obtain ⟨φ, hφ, hall⟩ := h (List.finRange m)
    exact ⟨φ, hφ, fun k => hall k (List.mem_finRange k)⟩
  intro l
  induction l with
  | nil => exact ⟨id, strictMono_id, fun _ h => by cases h⟩
  | cons k ks ih =>
    obtain ⟨φ₁, hφ₁, hks⟩ := ih
    have hlim_k : Tendsto (fun j : ℕ => ∫⁻ y, ‖g k (φ₁ j) y - f k y‖ₑ) atTop (𝓝 0) :=
      (hlim k).comp hφ₁.tendsto_atTop
    have hmeas_k : ∀ j : ℕ, AEMeasurable (fun y => ‖g k (φ₁ j) y - f k y‖ₑ) volume :=
      fun j => ((hg_meas k (φ₁ j)).sub (hf_meas k)).eNorm
    obtain ⟨φ₂, hφ₂, hk_ae⟩ :=
      exists_strictMono_ae_tendsto_zero_of_tendsto_lintegral hmeas_k hlim_k
    refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun k' hk' => ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hmem
    · filter_upwards [hk_ae] with y hy
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h1 : Tendsto (ENNReal.toReal ∘ fun j : ℕ => ‖g k' (φ₁ (φ₂ j)) y - f k' y‖ₑ)
          atTop (𝓝 0) := by
        simpa using (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hy
      simpa [Function.comp_def, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
        using h1
    · filter_upwards [hks k' hmem] with y hy
      exact hy.comp hφ₂.tendsto_atTop

private lemma geometric_brascampLieb_euclidean {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ} {p : Fin m → ℝ}
    (hp : ∀ k, 0 ≤ p k) (horth : ∀ k, B k * (B k)ᵀ = 1)
    (hframe : ∑ k : Fin m, p k • ((B k)ᵀ * B k) = 1)
    (f : (k : Fin m) → EuclideanSpace ℝ (Fin (r k)) → ℝ≥0)
    (hf : ∀ k, Measurable (f k)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ∏ k : Fin m, ((f k (rectToEuclideanCLM (B k) x) : ℝ≥0∞)) ^ (p k) ≤
      ∏ k : Fin m, (∫⁻ y : EuclideanSpace ℝ (Fin (r k)), (f k y : ℝ≥0∞)) ^ (p k) := by
  let Bmap (k : Fin m) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (r k)) :=
    rectToEuclideanCLM (B k)
  have hqmp : ∀ k : Fin m, QuasiMeasurePreserving (Bmap k) volume volume := fun k => by
    have hsurj : Function.Surjective (Matrix.mulVecLin (B k)) := fun y =>
      ⟨(B k)ᵀ *ᵥ y, by simp [Matrix.mulVec_mulVec, horth k]⟩
    have hcomp := (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin (r k))).symm.quasiMeasurePreserving.comp
      (surjective_linearMap_quasiMeasurePreserving (Matrix.mulVecLin (B k)) hsurj)).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).quasiMeasurePreserving)
    have hEq : (((MeasurableEquiv.toLp 2 (Fin (r k) → ℝ)).symm.symm ∘ (Matrix.mulVecLin (B k))) ∘
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm) = (Bmap k : _ → _) := by
      ext x i; simp [Bmap, rectToEuclideanCLM_apply]
    rwa [hEq] at hcomp
  by_cases hzero : ∃ k : Fin m, 0 < p k ∧ ∫⁻ y, (f k y : ℝ≥0∞) = 0
  · obtain ⟨k₀, hpk₀, hint₀⟩ := hzero
    have hcomp0 : ∀ᵐ x : EuclideanSpace ℝ (Fin n), (f k₀ (Bmap k₀ x) : ℝ≥0∞) = 0 :=
      (hqmp k₀).ae ((lintegral_eq_zero_iff
        (ENNReal.continuous_coe.measurable.comp (hf k₀))).mp hint₀)
    have hlhs0 : ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ∏ k : Fin m, ((f k (Bmap k x) : ℝ≥0∞)) ^ (p k) = 0 := by
      have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) =>
          ∏ k : Fin m, ((f k (Bmap k x) : ℝ≥0∞)) ^ (p k)) volume :=
        (Finset.measurable_prod _ fun k _ =>
          ((ENNReal.continuous_coe.measurable.comp (hf k)).comp
            (Bmap k).continuous.measurable).pow_const (p k)).aemeasurable
      rw [lintegral_eq_zero_iff' hmeas]
      filter_upwards [hcomp0] with x hx
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [hx, ENNReal.zero_rpow_of_pos hpk₀])
    rw [hlhs0]; exact zero_le
  push Not at hzero
  by_cases htop : ∃ k : Fin m, 0 < p k ∧ ∫⁻ y, (f k y : ℝ≥0∞) = ⊤
  · obtain ⟨k₀, hpk₀, hint₀⟩ := htop
    have hrhs_top : ∏ k : Fin m, (∫⁻ y : EuclideanSpace ℝ (Fin (r k)), (f k y : ℝ≥0∞)) ^ (p k) =
      ⊤ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), hint₀,
        ENNReal.top_rpow_of_pos hpk₀, ENNReal.top_mul]
      rw [ne_eq, Finset.prod_eq_zero_iff]
      push Not; intro k _
      by_cases hpk : p k = 0
      · simp [hpk]
      · have hpos := lt_of_le_of_ne (hp k) (Ne.symm hpk)
        rw [ne_eq, ENNReal.rpow_eq_zero_iff]; push Not
        exact ⟨fun h => (hzero k hpos h).elim, fun _ => hpos.le⟩
    rw [hrhs_top]; exact le_top
  push Not at htop
  let bump (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ := max 0 (1 - ‖y‖)
  have hbump_cont : ∀ d, Continuous (bump d) := fun d => by dsimp only [bump]; fun_prop
  have hbump_nn : ∀ d y, 0 ≤ bump d y := fun _ _ => le_max_left _ _
  have hbump_cs : ∀ d, HasCompactSupport (bump d) := fun d =>
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hlt; push Not at hlt; exact hy (max_eq_left (by linarith))
  have hbump_pos : ∀ d, 0 < ∫ y, bump d y := fun d =>
    (hbump_cont d).integral_pos_of_hasCompactSupport_nonneg_ne_zero (hbump_cs d) (hbump_nn d)
      (x := 0) (by simp [bump])
  let fR (k : Fin m) (y : EuclideanSpace ℝ (Fin (r k))) : ℝ :=
    if p k = 0 then bump (r k) y else (f k y : ℝ)
  have hfR_nn : ∀ k y, 0 ≤ fR k y := fun k y => by
    dsimp only [fR]; split_ifs
    · exact hbump_nn _ _
    · exact NNReal.coe_nonneg _
  have hfR_int : ∀ k, Integrable (fR k) := fun k => by
    dsimp only [fR]; split_ifs with hpk
    · exact (hbump_cont _).integrable_of_hasCompactSupport (hbump_cs _)
    · have hpos := lt_of_le_of_ne (hp k) (Ne.symm hpk)
      have hlt_top : ∫⁻ y, ‖(f k y : ℝ)‖ₑ < ⊤ := by
        simpa [Real.eNorm_eq_ofReal (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal] using
          lt_top_iff_ne_top.mpr (htop k hpos)
      exact ⟨(NNReal.continuous_coe.measurable.comp (hf k)).aestronglyMeasurable, hlt_top⟩
  have hfR_int_pos : ∀ k, 0 < ∫ y, fR k y := fun k => by
    dsimp only [fR]; split_ifs with hpk
    · exact hbump_pos _
    · have hpos := lt_of_le_of_ne (hp k) (Ne.symm hpk)
      have hne0 := hzero k hpos
      have h1 := ofReal_integral_eq_lintegral_ofReal (by
          have : Integrable (fun y => (f k y : ℝ)) := by simpa [fR, hpk] using hfR_int k
          exact this)
        (Filter.Eventually.of_forall fun y => NNReal.coe_nonneg (f k y))
      simp only [ENNReal.ofReal_coe_nnreal] at h1
      by_contra hle
      push Not at hle
      have h0 : ENNReal.ofReal (∫ y, (f k y : ℝ)) = 0 := ENNReal.ofReal_eq_zero.mpr hle
      exact hne0 (h1.symm.trans h0)
  have happrox : ∀ (k : Fin m) (j : ℕ), ∃ gk : EuclideanSpace ℝ (Fin (r k)) → ℝ,
      Continuous gk ∧ (∀ y, 0 ≤ gk y) ∧ HasCompactSupport gk ∧ (0 < ∫ y, gk y) ∧
      ∫⁻ y, ‖gk y - fR k y‖ₑ ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := fun k j => by
    let δ : ℝ := min (1 / ((j : ℝ) + 1)) ((∫ y, fR k y) / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith [hfR_int_pos k])
    obtain ⟨h, hh_cs, hh_le, hh_cont, _⟩ :=
      (hfR_int k).exists_hasCompactSupport_lintegral_sub_le (ε := ENNReal.ofReal δ)
        (ne_of_gt (ENNReal.ofReal_pos.mpr hδ_pos))
    let gk : EuclideanSpace ℝ (Fin (r k)) → ℝ := fun y => max 0 (h y)
    have hgk_cont : Continuous gk := continuous_const.max hh_cont
    have hgk_nn : ∀ y, 0 ≤ gk y := fun y => le_max_left _ _
    have hgk_cs : HasCompactSupport gk :=
      HasCompactSupport.of_support_subset_isCompact hh_cs fun y hy =>
        subset_tsupport h fun h0 => hy (by simp [gk, h0])
    have hdiff_le : ∀ y, ‖gk y - fR k y‖ₑ ≤ ‖fR k y - h y‖ₑ := fun y => by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have hf0 := hfR_nn k y
      dsimp only [gk]
      by_cases hh0 : 0 ≤ h y
      · rw [max_eq_right hh0, abs_sub_comm]
      · push Not at hh0
        rw [max_eq_left hh0.le, zero_sub, abs_neg, abs_of_nonneg hf0, abs_of_nonneg (by linarith)]
        linarith
    have hlint_le : ∫⁻ y, ‖gk y - fR k y‖ₑ ≤ ENNReal.ofReal δ :=
      (lintegral_mono hdiff_le).trans hh_le
    have hgk_int : Integrable gk := hgk_cont.integrable_of_hasCompactSupport hgk_cs
    have hsub_int : ∫ y, ‖gk y - fR k y‖ ≤ δ := by
      have h1 := ofReal_integral_eq_lintegral_ofReal (hgk_int.sub (hfR_int k)).norm
        (Filter.Eventually.of_forall fun y => norm_nonneg _)
      simp only [Pi.sub_apply, ofReal_norm] at h1
      exact (ENNReal.ofReal_le_ofReal_iff hδ_pos.le).mp (h1.trans_le hlint_le)
    have hpos_int : 0 < ∫ y, gk y := by
      have htri : |(∫ y, gk y) - (∫ y, fR k y)| ≤ ∫ y, ‖gk y - fR k y‖ := by
        rw [← integral_sub hgk_int (hfR_int k), ← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
      have h2 := (abs_le.mp htri).1
      linarith [min_le_right (1 / ((j : ℝ) + 1)) ((∫ y, fR k y) / 2), hfR_int_pos k]
    exact ⟨gk, hgk_cont, hgk_nn, hgk_cs, hpos_int,
      hlint_le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩
  choose g hg_cont hg_nn hg_cs hg_pos hg_le using happrox
  have hlim_zero : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [Function.comp_def] using h1
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := exists_cc_approx_subseq g fR
    (fun k j => (hg_cont k j).aestronglyMeasurable)
    (fun k => (hfR_int k).aestronglyMeasurable)
    (fun k => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_zero
      (fun _ => zero_le) (hg_le k))
  have hae_x : ∀ᵐ x : EuclideanSpace ℝ (Fin n), ∀ k : Fin m,
      Tendsto (fun j : ℕ => g k (φ j) (Bmap k x)) atTop (𝓝 (fR k (Bmap k x))) := by
    rw [Filter.eventually_all]
    exact fun k => (hqmp k).ae (hφ_ae k)
  have hfatou := lintegral_liminf_le (u := atTop)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (f := fun (j : ℕ) (x : EuclideanSpace ℝ (Fin n)) =>
      ∏ k : Fin m, ENNReal.ofReal (g k (φ j) (Bmap k x)) ^ (p k))
    fun j => Finset.measurable_prod _ fun k _ =>
      ((ENNReal.continuous_ofReal.measurable.comp (hg_cont k (φ j)).measurable).comp
        (Bmap k).continuous.measurable).pow_const (p k)
  have hlhs_eq : ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ∏ k : Fin m, ((f k (Bmap k x) : ℝ≥0∞)) ^ (p k) =
      ∫⁻ x : EuclideanSpace ℝ (Fin n),
        liminf (fun j : ℕ => ∏ k : Fin m, ENNReal.ofReal (g k (φ j) (Bmap k x)) ^ (p k)) atTop := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_x] with x hx
    symm
    have hlim_x : Tendsto
        (fun j : ℕ => ∏ k : Fin m, ENNReal.ofReal (g k (φ j) (Bmap k x)) ^ (p k)) atTop
        (𝓝 (∏ k : Fin m, ((f k (Bmap k x) : ℝ≥0∞)) ^ (p k))) := by
      refine ENNReal.tendsto_finsetProd_of_ne_top _ (fun k _ => ?_) (fun k _ =>
        ENNReal.rpow_ne_top_of_nonneg (hp k) ENNReal.coe_ne_top)
      by_cases hpk : p k = 0
      · simp [hpk]
      · have hEq_fR : fR k (Bmap k x) = (f k (Bmap k x) : ℝ) := by simp [fR, hpk]
        have h1 : Tendsto (fun j : ℕ => ENNReal.ofReal (g k (φ j) (Bmap k x))) atTop
            (𝓝 (f k (Bmap k x) : ℝ≥0∞)) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← hEq_fR]
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx k)
        exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp h1
    exact hlim_x.liminf_eq
  rw [hlhs_eq]
  refine hfatou.trans ?_
  have hrhs_lim : Tendsto
      (fun j : ℕ => ∏ k : Fin m, ENNReal.ofReal (∫ y, g k (φ j) y) ^ (p k)) atTop
      (𝓝 (∏ k : Fin m, (∫⁻ y : EuclideanSpace ℝ (Fin (r k)), (f k y : ℝ≥0∞)) ^ (p k))) := by
    refine ENNReal.tendsto_finsetProd_of_ne_top _ (fun k _ => ?_) (fun k _ => ?_)
    · by_cases hpk : p k = 0
      · simp [hpk]
      · have hint_lim : Tendsto (fun j : ℕ => ∫ y, g k (φ j) y) atTop (𝓝 (∫ y, fR k y)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
          have hgk_int : Integrable (g k (φ j)) :=
            (hg_cont k (φ j)).integrable_of_hasCompactSupport (hg_cs k (φ j))
          rw [← integral_sub hgk_int (hfR_int k)]
          refine (norm_integral_le_integral_norm _).trans ?_
          have h1 := ofReal_integral_eq_lintegral_ofReal (hgk_int.sub (hfR_int k)).norm
            (Filter.Eventually.of_forall fun y => norm_nonneg _)
          simp only [Pi.sub_apply, ofReal_norm] at h1
          exact (ENNReal.ofReal_le_ofReal_iff
            (by positivity : (0 : ℝ) ≤ 1 / ((φ j : ℝ) + 1))).mp (h1.trans_le (hg_le k (φ j)))
        have hEq_int : ENNReal.ofReal (∫ y, fR k y) =
            ∫⁻ y : EuclideanSpace ℝ (Fin (r k)), (f k y : ℝ≥0∞) := by
          have h1 := ofReal_integral_eq_lintegral_ofReal (hfR_int k)
            (Filter.Eventually.of_forall (hfR_nn k))
          rw [h1]
          refine lintegral_congr fun y => ?_
          simp [fR, hpk]
        have h2 : Tendsto (fun j : ℕ => ENNReal.ofReal (∫ y, g k (φ j) y)) atTop
            (𝓝 (∫⁻ y : EuclideanSpace ℝ (Fin (r k)), (f k y : ℝ≥0∞))) := by
          rw [← hEq_int]
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hint_lim
        exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp h2
    · by_cases hpk : p k = 0
      · simp [hpk]
      · exact ENNReal.rpow_ne_top_of_nonneg (hp k) (htop k (lt_of_le_of_ne (hp k) (Ne.symm hpk)))
  have hle_j : ∀ j : ℕ,
      ∫⁻ x : EuclideanSpace ℝ (Fin n),
          ∏ k : Fin m, ENNReal.ofReal (g k (φ j) (Bmap k x)) ^ (p k) ≤
        ∏ k : Fin m, ENNReal.ofReal (∫ y, g k (φ j) y) ^ (p k) := fun j =>
    geometric_brascampLieb_cc_pos hp horth hframe (fun k => g k (φ j))
      (fun k => hg_cont k (φ j)) (fun k => hg_nn k (φ j))
      (fun k => hg_cs k (φ j)) (fun k => hg_pos k (φ j))
  calc liminf (fun j : ℕ => ∫⁻ x : EuclideanSpace ℝ (Fin n),
          ∏ k : Fin m, ENNReal.ofReal (g k (φ j) (Bmap k x)) ^ (p k)) atTop
      ≤ liminf (fun j : ℕ => ∏ k : Fin m, ENNReal.ofReal (∫ y, g k (φ j) y) ^ (p k)) atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall hle_j)
    _ = ∏ k : Fin m, (∫⁻ y : EuclideanSpace ℝ (Fin (r k)), (f k y : ℝ≥0∞)) ^ (p k) :=
        hrhs_lim.liminf_eq

/-- **Geometric Brascamp–Lieb inequality**: if `B_k B_kᵀ = I_{r_k}` for all `k` and
`∑_k p_k B_kᵀ B_k = I_n` with `p_k ≥ 0`, then `C_BL ≤ 1`, i.e.,
`IsBrascampLiebBound (fun k => Matrix.mulVecLin (B k)) p 1`. -/
theorem geometric_brascampLieb_bound {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → Matrix (Fin (r k)) (Fin n) ℝ} {p : Fin m → ℝ}
    (hp : ∀ k, 0 ≤ p k) (horth : ∀ k, B k * (B k)ᵀ = 1)
    (hframe : ∑ k : Fin m, p k • ((B k)ᵀ * B k) = 1) :
    IsBrascampLiebBound (fun k => Matrix.mulVecLin (B k)) p 1 := by
  intro f hf; rw [one_mul]
  let fE (k : Fin m) (y : EuclideanSpace ℝ (Fin (r k))) : ℝ≥0 :=
    f k ((MeasurableEquiv.toLp 2 (Fin (r k) → ℝ)).symm y)
  have hmain := geometric_brascampLieb_euclidean hp horth hframe fE fun k =>
    (hf k).comp (MeasurableEquiv.toLp 2 (Fin (r k) → ℝ)).symm.measurable
  have hlhs : ∫⁻ x : Fin n → ℝ, ∏ k : Fin m, ((f k (B k *ᵥ x) : ℝ≥0∞)) ^ (p k) =
      ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ∏ k : Fin m, ((fE k (rectToEuclideanCLM (B k) x) : ℝ≥0∞)) ^ (p k) := by
    rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
      (fun x : Fin n → ℝ => ∏ k : Fin m, ((f k (B k *ᵥ x) : ℝ≥0∞)) ^ (p k))]
    exact lintegral_congr fun x => Finset.prod_congr rfl fun k _ => by simp [fE]
  have hrhs : ∀ k : Fin m, ∫⁻ y : Fin (r k) → ℝ, (f k y : ℝ≥0∞) =
      ∫⁻ y : EuclideanSpace ℝ (Fin (r k)), (fE k y : ℝ≥0∞) := fun k =>
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (r k))).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin (r k) → ℝ)).symm.measurableEmbedding
      (fun y : Fin (r k) → ℝ => (f k y : ℝ≥0∞))).symm
  dsimp only [Matrix.mulVecLin_apply]; rw [hlhs]; simp_rw [hrhs]; exact hmain

end GeometricGeneral

end Papers.arxiv_2608_13972
