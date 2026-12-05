module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Thomas Cass, Samuel Crew,
   "Topological Recursion and Quantum Path Signatures", arXiv:2608.02861 (v1),
   https://arxiv.org/abs/2608.02861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Complex
public import Papers.arxiv_2608_02861.NCSeries
public import Papers.arxiv_2608_02861.PathSignature

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Non-Commutative Laplace Transform and Signature Functionals

This module formalizes Definitions `def:ev` and `def:nc-laplace` and Proposition `prop:inversion`
from Section 3 (`\label{sec:nc-laplace}`) of Aniceto, Cass, and Crew, "Topological Recursion and
Quantum Path Signatures" (`arXiv:2608.02861v1`):

- Smooth path evaluation `SmoothPath`, `evSeries`, and absolute summability
  (`summable_norm_evSeries`, `summable_evSeries`) on paths of finite $1$-variation.
- Linear independence of iterated integrals on smooth paths and coefficient correspondence
  (`evSeries_eq_zero_of_forall_smoothPath`).
- Space of signature functionals `SigFunctional`, the evaluation isomorphism `evEquiv`, the bare
  non-commutative Laplace transform `bareLaplace` ($\mathcal{L}_B$), and the $\mu$-directional
  Laplace transform `dirLaplace` ($\mathcal{L}_\mu(F) = \mathcal{L}_B(F)\,\hat{x}_\mu$).
- Signature formal series `sigSeries` ($E_\gamma(s,t)$), its controlled differential equation
  (`hasDerivAt_sigSeries`), and its duality pairing with `wordPairing` (`wordPairing_sigSeries`).

## Main declarations

- `Papers.«arxiv-2608.02861».SmoothPath`, `Papers.«arxiv-2608.02861».evSeries`,
  `Papers.«arxiv-2608.02861».evSeries_one`,
  `Papers.«arxiv-2608.02861».summable_norm_evSeries`, `Papers.«arxiv-2608.02861».summable_evSeries`
- `Papers.«arxiv-2608.02861».evSeries_eq_zero_of_forall_smoothPath`,
  `Papers.«arxiv-2608.02861».evLinear`, `Papers.«arxiv-2608.02861».evLinear_injective`
- `Papers.«arxiv-2608.02861».SigFunctional`, `Papers.«arxiv-2608.02861».evEquiv`,
  `Papers.«arxiv-2608.02861».bareLaplace`, `Papers.«arxiv-2608.02861».dirLaplace`,
  `Papers.«arxiv-2608.02861».dirLaplace_one`, `Papers.«arxiv-2608.02861».dirLaplace_injective`,
  `Papers.«arxiv-2608.02861».range_dirLaplace`
- `Papers.«arxiv-2608.02861».sigSeries`, `Papers.«arxiv-2608.02861».hasDerivAt_sigSeries`,
  `Papers.«arxiv-2608.02861».wordPairing_sigSeries`
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped BigOperators ContDiff NNReal Topology

namespace Papers.arxiv_2608_02861

section EvalAndSummability

variable {d : ℕ}

/-- Smooth path $\gamma : \mathbb{R} \to \mathbb{R}^d$ (`ContDiff ℝ ∞`). -/
def SmoothPath (d : ℕ) : Type := {γ : ℝ → EuclideanSpace ℝ (Fin d) // ContDiff ℝ ∞ γ}

theorem SmoothPath.contDiff_one (γ : SmoothPath d) : ContDiff ℝ 1 γ.1 := γ.2.of_le (by simp)

/-- Evaluation map $\mathrm{ev}_\gamma(\Omega)_{s,t} = \sum_w \Omega_w S^w_{s,t}(\gamma)$
pairing a formal power series against the path signature. -/
noncomputable def evSeries (Ω : NCSeries d) (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (s t : ℝ) : ℂ :=
  ∑' w : List (Fin d), wordCoeff Ω w * (pathSig γ s t w : ℂ)

theorem evSeries_def (Ω : NCSeries d) (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    evSeries Ω γ s t = ∑' w : List (Fin d), wordCoeff Ω w * (pathSig γ s t w : ℂ) := rfl

lemma sigma_fin_ext {α : ℕ → Type*} {n m : ℕ} (h : n = m)
    {f : α n} {g : α m} (hfg : h ▸ f = g) : (⟨n, f⟩ : Σ k, α k) = ⟨m, g⟩ := by
  subst h; subst hfg; rfl

private lemma fin_cast_apply {α : Type*} {n m : ℕ} (h : n = m) (f : Fin n → α) (i : Fin m) :
    (h ▸ f) i = f ⟨i.1, h ▸ i.2⟩ := by
  subst h; rfl

/-- Equivalence between length-indexed words `(Σ n : ℕ, (Fin n → Fin d))` and `List (Fin d)`. -/
def listSigmaEquiv (d : ℕ) : (Σ n : ℕ, (Fin n → Fin d)) ≃ List (Fin d) where
  toFun p := List.ofFn p.2
  invFun w := ⟨w.length, fun i ↦ w.get i⟩
  left_inv p := sigma_fin_ext List.length_ofFn (by ext i; rw [fin_cast_apply]; simp)
  right_inv _ := List.ofFn_getElem

@[simp] theorem listSigmaEquiv_apply (d : ℕ) (p : Σ n : ℕ, (Fin n → Fin d)) :
    listSigmaEquiv d p = List.ofFn p.2 := rfl

lemma summable_exp_bound (d : ℕ) (C R : ℝ) :
    Summable (fun w : List (Fin d) ↦ C * (R ^ w.length / (w.length.factorial : ℝ))) := by
  rw [← (listSigmaEquiv d).summable_iff]
  have hsum_sigma : Summable (fun p : Σ n : ℕ, (Fin n → Fin d) ↦
      |C| * (|R| ^ (listSigmaEquiv d p).length / ((listSigmaEquiv d p).length.factorial : ℝ))) := by
    refine (summable_sigma_of_nonneg (fun _ ↦ by positivity)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    have hlen : ∀ (n : ℕ) (f : Fin n → Fin d), (List.ofFn f).length = n :=
      fun _ _ ↦ List.length_ofFn
    have hinner : ∀ n : ℕ, (∑' _f : Fin n → Fin d,
        |C| * (|R| ^ (List.ofFn _f).length / ((List.ofFn _f).length.factorial : ℝ))) =
        |C| * (((d : ℝ) * |R|) ^ n / (n.factorial : ℝ)) := fun n ↦ by
      simp_rw [hlen n, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_pow]; ring
    simp_rw [listSigmaEquiv_apply, hinner]
    exact (Real.summable_pow_div_factorial ((d : ℝ) * |R|)).mul_left |C|
  refine hsum_sigma.of_norm_bounded fun p ↦ ?_
  change |C * (R ^ (listSigmaEquiv d p).length / ((listSigmaEquiv d p).length.factorial : ℝ))| ≤ _
  rw [abs_mul, abs_div, abs_pow, Nat.abs_cast]

lemma abs_pathSig_le_factorial_any {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiff ℝ 1 γ) (s t : ℝ) (w : List (Fin d)) :
    |pathSig γ s t w| ≤
      (∫ u in min s t..max s t, ‖deriv γ u‖) ^ w.length / (w.length.factorial : ℝ) := by
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, max_eq_right hst, ← oneVar_eq_integral_norm_deriv hγ hst]
    exact abs_pathSig_le_factorial hγ hst w
  · rw [min_eq_right hts, max_eq_left hts]
    have hneg1 : ContDiff ℝ 1 (Neg.neg : ℝ → ℝ) := contDiff_neg
    have hγ' : ContDiff ℝ 1 (γ ∘ Neg.neg) := hγ.comp hneg1
    have hcomp : pathSig (γ ∘ Neg.neg) (-s) (-t) w = pathSig γ s t w := by
      simpa using pathSig_comp hγ hneg1 (-s) (-t) w
    rw [← hcomp]
    refine (abs_pathSig_le_factorial hγ' (neg_le_neg hts) w).trans_eq ?_
    rw [oneVar_eq_integral_norm_deriv hγ' (neg_le_neg hts)]
    have hderiv : ∀ u, ‖deriv (γ ∘ Neg.neg) u‖ = ‖deriv γ (-u)‖ := fun u ↦ by
      have hd : HasDerivAt (γ ∘ Neg.neg) ((-1 : ℝ) • deriv γ (-u)) u :=
        (hγ.differentiable one_ne_zero (-u)).hasDerivAt.scomp u (hasDerivAt_neg u)
      rw [hd.deriv, neg_one_smul, norm_neg]
    simp_rw [hderiv]
    rw [intervalIntegral.integral_comp_neg (fun x ↦ ‖deriv γ x‖), neg_neg, neg_neg]

/-- Absolute summability of the evaluation series `evSeries Ω γ s t` for any series `Ω` of
exponential growth and any $C^1$ path $\gamma$. -/
theorem summable_norm_evSeries {Ω : NCSeries d} (hΩ : HasExpGrowth Ω)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ) (s t : ℝ) :
    Summable (fun w : List (Fin d) ↦ ‖wordCoeff Ω w * (pathSig γ s t w : ℂ)‖) := by
  rcases hΩ with ⟨C, hC, r, hr, hb⟩
  let V := ∫ u in min s t..max s t, ‖deriv γ u‖
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg inf_le_sup fun x _ ↦ norm_nonneg _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun w ↦ ?_)
    (summable_exp_bound d C (r * V))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖wordCoeff Ω w‖ * |pathSig γ s t w|
      ≤ (C * r ^ w.length) * (V ^ w.length / (w.length.factorial : ℝ)) :=
        mul_le_mul (hb w) (abs_pathSig_le_factorial_any hγ s t w) (abs_nonneg _) (by positivity)
    _ = C * ((r * V) ^ w.length / (w.length.factorial : ℝ)) := by rw [mul_pow]; ring

/-- Summability of the evaluation series `evSeries Ω γ s t` for any series `Ω` of exponential
growth and any $C^1$ path $\gamma$. -/
theorem summable_evSeries {Ω : NCSeries d} (hΩ : HasExpGrowth Ω)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ) (s t : ℝ) :
    Summable (fun w : List (Fin d) ↦ wordCoeff Ω w * (pathSig γ s t w : ℂ)) :=
  (summable_norm_evSeries hΩ hγ s t).of_norm

@[simp] theorem evSeries_zero (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    evSeries (0 : NCSeries d) γ s t = 0 := by simp [evSeries]

theorem evSeries_add {f g : NCSeries d} (hf : HasExpGrowth f) (hg : HasExpGrowth g)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ) (s t : ℝ) :
    evSeries (f + g) γ s t = evSeries f γ s t + evSeries g γ s t := by
  simp only [evSeries, add_wordCoeff, add_mul]
  exact (summable_evSeries hf hγ s t).tsum_add (summable_evSeries hg hγ s t)

theorem evSeries_smul (c : ℂ) (Ω : NCSeries d) (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    evSeries (c • Ω) γ s t = c * evSeries Ω γ s t := by
  simp only [evSeries, smul_wordCoeff, mul_assoc, tsum_mul_left]

theorem evSeries_sub {f g : NCSeries d} (hf : HasExpGrowth f) (hg : HasExpGrowth g)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ) (s t : ℝ) :
    evSeries (f - g) γ s t = evSeries f γ s t - evSeries g γ s t := by
  rw [sub_eq_add_neg, evSeries_add hf (hasExpGrowth_neg hg) hγ,
    show evSeries (-g) γ s t = -evSeries g γ s t from by
      simpa using evSeries_smul (-1 : ℂ) g γ s t, sub_eq_add_neg]

@[simp] theorem evSeries_ncWord (I : List (Fin d)) (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    evSeries (ncWord I) γ s t = (pathSig γ s t I : ℂ) := by simp [evSeries]

/-- Evaluation sends the unit $1 \in \mathbb{C}\langle\langle\hat{x}\rangle\rangle$
to the constant unit functional $1$. -/
@[simp] theorem evSeries_one (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    evSeries (1 : NCSeries d) γ s t = 1 := by
  rw [← ncWord_nil, evSeries_ncWord, pathSig_nil, Complex.ofReal_one]

end EvalAndSummability

section InversionAndLaplace

variable {d : ℕ}

private lemma evSeries_eq_tsum_homog {Ω : NCSeries d} (hΩ : HasExpGrowth Ω)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ) (s t : ℝ) :
    evSeries Ω γ s t = ∑' n : ℕ, ∑ f : Fin n → Fin d,
      wordCoeff Ω (List.ofFn f) * (pathSig γ s t (List.ofFn f) : ℂ) := by
  rw [evSeries, ← (listSigmaEquiv d).tsum_eq]
  have hs := (listSigmaEquiv d).summable_iff.mpr (summable_evSeries hΩ hγ s t)
  exact (hs.tsum_sigma' fun _ ↦ Summable.of_finite).trans (tsum_congr fun n ↦ tsum_fintype _)

private lemma homog_sum_eq_zero_of_forall_smoothPath {Ω : NCSeries d} (hΩ : HasExpGrowth Ω)
    (hev : ∀ (γ : SmoothPath d) (s t : ℝ), s ≤ t → evSeries Ω γ.1 s t = 0)
    (γ : SmoothPath d) {s t : ℝ} (hst : s ≤ t) (n : ℕ) :
    (∑ f : Fin n → Fin d, wordCoeff Ω (List.ofFn f) * (pathSig γ.1 s t (List.ofFn f) : ℂ)) = 0 := by
  let a : ℕ → ℂ := fun k ↦
    ∑ f : Fin k → Fin d, wordCoeff Ω (List.ofFn f) * (pathSig γ.1 s t (List.ofFn f) : ℂ)
  rcases hΩ with ⟨C, hC, r, hr, hb⟩
  let V := oneVar γ.1 s t; have hV : 0 ≤ V := oneVar_nonneg γ.contDiff_one hst
  let R := (d : ℝ) * r * V
  have ha_bound : ∀ k : ℕ, ‖a k‖ ≤ C * (R ^ k / (k.factorial : ℝ)) := fun k ↦ by
    calc ‖a k‖ ≤ ∑ f : Fin k → Fin d,
          ‖wordCoeff Ω (List.ofFn f) * (pathSig γ.1 s t (List.ofFn f) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _f : Fin k → Fin d, C * (r ^ k * (V ^ k / (k.factorial : ℝ))) :=
          Finset.sum_le_sum fun f _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h1 : ‖wordCoeff Ω (List.ofFn f)‖ ≤ C * r ^ k := by
              simpa [List.length_ofFn] using hb (List.ofFn f)
            have h2 : |pathSig γ.1 s t (List.ofFn f)| ≤
                V ^ k / (k.factorial : ℝ) := by
              simpa [List.length_ofFn] using
                abs_pathSig_le_factorial γ.contDiff_one hst (List.ofFn f)
            calc ‖wordCoeff Ω (List.ofFn f)‖ * |pathSig γ.1 s t (List.ofFn f)|
                ≤ (C * r ^ k) * (V ^ k / (k.factorial : ℝ)) :=
                  mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              _ = C * (r ^ k * (V ^ k / (k.factorial : ℝ))) := by ring
      _ = C * (R ^ k / (k.factorial : ℝ)) := by simp [R, mul_pow]; ring
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hrad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm p fun r' ↦
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((Real.summable_pow_div_factorial (R * (r' : ℝ))).mul_left C)
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact (mul_le_mul_of_nonneg_right (ha_bound k) (by positivity)).trans_eq (by rw [mul_pow]; ring)
  have hp : HasFPowerSeriesAt (FormalMultilinearSeries.ofScalarsSum a) p (0 : ℂ) :=
    (p.hasFPowerSeriesOnBall (hrad ▸ ENNReal.zero_lt_top)).hasFPowerSeriesAt
  have hreal : ∀ c : ℝ, FormalMultilinearSeries.ofScalarsSum a (c : ℂ) = 0 := fun c ↦ by
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    let γc : SmoothPath d := ⟨fun u ↦ c • γ.1 u, γ.2.const_smul c⟩
    have h0 := hev γc s t hst
    rw [evSeries_eq_tsum_homog ⟨C, hC, r, hr, hb⟩ γc.contDiff_one s t] at h0
    have hterm : ∀ k : ℕ, (∑ f : Fin k → Fin d,
        wordCoeff Ω (List.ofFn f) * (pathSig γc.1 s t (List.ofFn f) : ℂ)) =
        a k • (c : ℂ) ^ k := fun k ↦ by
      rw [smul_eq_mul, mul_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ ↦ by
        rw [pathSig_const_smul γ.contDiff_one c s t (List.ofFn f), List.length_ofFn]
        push_cast; ring
    simpa [hterm] using h0
  have htend_z :
      Tendsto (fun k : ℕ ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat)
      (Filter.Eventually.of_forall fun k ↦
        Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr (by positivity)))
  have hreal_k :
      ∀ k : ℕ, FormalMultilinearSeries.ofScalarsSum a ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 :=
    fun k ↦ hreal (1 / ((k : ℝ) + 1))
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), FormalMultilinearSeries.ofScalarsSum a z = 0 :=
    htend_z.frequently (Filter.Eventually.of_forall hreal_k).frequently
  have han : AnalyticAt ℂ (FormalMultilinearSeries.ofScalarsSum a) (0 : ℂ) := ⟨p, hp⟩
  have hp0 : p = 0 :=
    hp.locally_zero_iff.mp (han.frequently_zero_iff_eventually_zero.mp hfreq)
  exact congrFun ((FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).mp hp0) n

private noncomputable def stepBump (n : ℕ) (k : Fin n) (u : ℝ) : ℝ :=
  smoothStep ((n : ℝ) * u - (k : ℝ))

private lemma contDiff_stepBump (n : ℕ) (k : Fin n) : ContDiff ℝ ∞ (stepBump n k) :=
  contDiff_smoothStep.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private lemma deriv_stepBump_eq_zero_of_le (n : ℕ) (k : Fin n) {u : ℝ}
    (hu : u ≤ (k : ℝ) / n) : deriv (stepBump n k) u = 0 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos k)
  have heq : Set.EqOn (stepBump n k) 0 (Set.Iic ((k : ℝ) / n)) := fun y hy ↦ by
    have := mul_le_mul_of_nonneg_left hy hn.le; rw [mul_div_cancel₀ _ hn.ne'] at this
    exact smoothStep_of_nonpos (by linarith)
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Iic (a := (k : ℝ) / n) u hu)
    ((contDiff_stepBump n k).differentiable (by simp) u).hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const u _ 0).congr heq (heq hu))

private lemma deriv_stepBump_eq_zero_of_ge (n : ℕ) (k : Fin n) {u : ℝ}
    (hu : ((k : ℝ) + 1) / n ≤ u) : deriv (stepBump n k) u = 0 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos k)
  have heq : Set.EqOn (stepBump n k) 1 (Set.Ici (((k : ℝ) + 1) / n)) := fun y hy ↦ by
    have := mul_le_mul_of_nonneg_left hy hn.le; rw [mul_div_cancel₀ _ hn.ne'] at this
    exact smoothStep_of_one_le (by linarith)
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ici (a := ((k : ℝ) + 1) / n) u hu)
    ((contDiff_stepBump n k).differentiable (by simp) u).hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const u _ 1).congr heq (heq hu))

private lemma mem_Ioo_of_deriv_stepBump_ne_zero (n : ℕ) (k : Fin n) {u : ℝ}
    (h : deriv (stepBump n k) u ≠ 0) : (k : ℝ) / n < u ∧ u < ((k : ℝ) + 1) / n := by
  by_contra hnot; rw [not_and_or, not_lt, not_lt] at hnot
  exact hnot.elim (fun hle ↦ h (deriv_stepBump_eq_zero_of_le n k hle))
    (fun hge ↦ h (deriv_stepBump_eq_zero_of_ge n k hge))

private lemma integral_deriv_stepBump (n : ℕ) (k : Fin n) :
    (∫ u : ℝ, deriv (stepBump n k) u) = 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos k)
  let a : ℝ := (k : ℝ) / n; let b : ℝ := ((k : ℝ) + 1) / n
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hn.le
  have hcompl : ∀ u ∉ Set.Ioc a b, deriv (stepBump n k) u = 0 := fun u hu ↦ by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
    exact hu.elim (deriv_stepBump_eq_zero_of_le n k)
      (fun h ↦ deriv_stepBump_eq_zero_of_ge n k h.le)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ ((contDiff_stepBump n k).differentiable (by simp) u).hasDerivAt)
      (((contDiff_stepBump n k).continuous_deriv (by simp)).intervalIntegrable a b)]
  have ha_val : stepBump n k a = 0 := by
    dsimp [stepBump, a]; rw [mul_div_cancel₀ _ hn.ne', sub_self, smoothStep_of_nonpos le_rfl]
  have hb_val : stepBump n k b = 1 := by
    dsimp [stepBump, b]
    rw [mul_div_cancel₀ _ hn.ne', add_sub_cancel_left, smoothStep_of_one_le le_rfl]
  rw [hb_val, ha_val, sub_zero]

private noncomputable def subsetBasisPath (I : List (Fin d))
    (S : Finset (Fin I.length)) : SmoothPath d where
  val u := ∑ k ∈ S, stepBump I.length k u • EuclideanSpace.single I[k.1] (1 : ℝ)
  property := ContDiff.sum fun k _ ↦ (contDiff_stepBump I.length k).smul contDiff_const

private lemma deriv_subsetBasisPath (I : List (Fin d)) (S : Finset (Fin I.length))
    (u : ℝ) (μ : Fin d) :
    deriv (subsetBasisPath I S).1 u μ =
      ∑ k ∈ S, deriv (stepBump I.length k) u * if I[k.1] = μ then 1 else 0 := by
  have hd : HasDerivAt (subsetBasisPath I S).1
      (∑ k ∈ S, deriv (stepBump I.length k) u •
        EuclideanSpace.single I[k.1] (1 : ℝ)) u :=
    HasDerivAt.fun_sum fun k _ ↦
      ((contDiff_stepBump I.length k).differentiable (by simp) u).hasDerivAt.smul_const _
  rw [hd.deriv, ← coordProj_apply μ, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, coordProj_apply, PiLp.single_apply]
  congr 1; exact if_congr eq_comm rfl rfl

private lemma alternating_subset_indicator_eq (n : ℕ) (σ : Fin n → Fin n) :
    (∑ S : Finset (Fin n),
      if ∀ j : Fin n, σ j ∈ S then (-1 : ℝ) ^ (n - S.card) else 0) =
      if Function.Surjective σ then 1 else 0 := by
  by_cases hsurj : Function.Surjective σ
  · rw [ite_eq_left hsurj, Finset.sum_eq_single Finset.univ]
    · simp
    · intro S _ hS
      have hnot : ¬ ∀ j : Fin n, σ j ∈ S := fun hall ↦ hS <| by
        ext k; simp only [Finset.mem_univ, iff_true]; obtain ⟨j, rfl⟩ := hsurj k; exact hall j
      simp [hnot]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hsurj]
    obtain ⟨k₀, hk₀⟩ := not_forall.mp hsurj
    push Not at hk₀
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n)))
      (fun S ↦ k₀ ∈ S)]
    have hiff : ∀ S : Finset (Fin n), (∀ j, σ j ∈ insert k₀ S) ↔ (∀ j, σ j ∈ S) := fun S ↦
      forall_congr' fun j ↦ by rw [Finset.mem_insert, or_iff_right (hk₀ j)]
    have hbij : Finset.sum ((Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ k₀ ∉ S))
        (fun S ↦ if ∀ j, σ j ∈ insert k₀ S then
          (-1 : ℝ) ^ (n - (insert k₀ S).card) else 0) =
        Finset.sum ((Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ k₀ ∈ S))
          (fun S ↦ if ∀ j, σ j ∈ S then (-1 : ℝ) ^ (n - S.card) else 0) :=
      Finset.sum_nbij (insert k₀) (fun _ _ ↦ by simp) (fun S₁ h₁ S₂ h₂ h ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        rw [← Finset.erase_insert h₁, ← Finset.erase_insert h₂, h])
        (fun S hS ↦ ⟨S.erase k₀, by simp, Finset.insert_erase (by simpa using hS)⟩)
        (fun _ _ ↦ rfl)
    rw [← hbij, add_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    by_cases hall : ∀ j, σ j ∈ S
    · rw [ite_eq_left ((hiff S).mpr hall), ite_eq_left hall]
      have hcard : (insert k₀ S).card = S.card + 1 := Finset.card_insert_of_notMem hS
      have hle : S.card + 1 ≤ n := by simpa [hcard] using Finset.card_le_univ (insert k₀ S)
      rw [hcard, show n - S.card = (n - (S.card + 1)) + 1 by omega, pow_succ]; ring
    · obtain ⟨j₀, hj₀⟩ := not_forall.mp hall
      have hnot : ¬ ∀ j, σ j ∈ insert k₀ S :=
        fun h ↦ hj₀ (Finset.mem_of_mem_insert_of_ne (h j₀) (hk₀ j₀))
      rw [ite_eq_right hnot, ite_eq_right hall, add_zero]

private lemma strictMono_of_stepBump_prod_ne_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ simplexSet n 0 1) {σ : Fin n → Fin n} (hbij : Function.Bijective σ)
    (hprod : (∏ j : Fin n, deriv (stepBump n (σ j)) (x j)) ≠ 0) :
    StrictMono σ := by
  intro j₁ j₂ hj
  have h1 := (mem_Ioo_of_deriv_stepBump_ne_zero n (σ j₁)
    (Finset.prod_ne_zero_iff.mp hprod j₁ (Finset.mem_univ j₁))).1
  have h2 := (mem_Ioo_of_deriv_stepBump_ne_zero n (σ j₂)
    (Finset.prod_ne_zero_iff.mp hprod j₂ (Finset.mem_univ j₂))).2
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos j₁)
  have hlt_nat : (σ j₁).1 < (σ j₂).1 + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp (h1.trans ((hx.2 hj).trans h2))
  exact lt_of_le_of_ne (by omega) fun heq : σ j₁ = σ j₂ ↦ hj.ne (hbij.injective heq)

private lemma strictMono_fin_eq_id {n : ℕ} {σ : Fin n → Fin n} (hσ : StrictMono σ) :
    σ = id := by
  have hge : ∀ i : ℕ, ∀ hi : i < n, i ≤ (σ ⟨i, hi⟩).1 := by
    intro i; induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      cases i with
      | zero => exact Nat.zero_le _
      | succ m =>
        have h1 : m ≤ (σ ⟨m, by omega⟩).1 := ih m (Nat.lt_succ_self m) (by omega)
        have h2 : (σ ⟨m, by omega⟩).1 < (σ ⟨m + 1, hi⟩).1 :=
          hσ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
        omega
  have hle : ∀ d' : ℕ, ∀ i : ℕ, ∀ hi : i < n, n - 1 - i = d' → (σ ⟨i, hi⟩).1 ≤ i := by
    intro d'; induction d' with
    | zero => intro i hi hk; have := (σ ⟨i, hi⟩).2; omega
    | succ d' ih =>
      intro i hi hk
      have hi1 : i + 1 < n := by omega
      have h1 : (σ ⟨i + 1, hi1⟩).1 ≤ i + 1 := ih (i + 1) hi1 (by omega)
      have h2 : (σ ⟨i, hi⟩).1 < (σ ⟨i + 1, hi1⟩).1 :=
        hσ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
      omega
  ext k; exact Nat.le_antisymm (hle (n - 1 - k.1) k.1 k.2 rfl) (hge k.1 k.2)

private lemma setIntegral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (T : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ T, IntegrableOn (f i) s μ) :
    (∫ x in s, ∑ i ∈ T, f i x ∂μ) = ∑ i ∈ T, ∫ x in s, f i x ∂μ := by
  classical
  suffices h : IntegrableOn (fun x ↦ ∑ i ∈ T, f i x) s μ ∧
      (∫ x in s, ∑ i ∈ T, f i x ∂μ) = ∑ i ∈ T, ∫ x in s, f i x ∂μ from h.2
  induction T using Finset.induction_on with
  | empty => exact ⟨integrable_zero _ _ _, by simp⟩
  | insert a T ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a T)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, (integral_add ha_int hs_int).trans (congrArg _ hs_eq)⟩

private lemma alternating_sum_pathSig_subsetBasisPath (I : List (Fin d))
    (f : Fin I.length → Fin d) :
    (∑ S : Finset (Fin I.length),
      (-1 : ℝ) ^ (I.length - S.card) *
        pathSig (subsetBasisPath I S).1 0 1 (List.ofFn f)) =
      if List.ofFn f = I then 1 else 0 := by
  let n := I.length
  have hcast : ∀ (S : Finset (Fin n)) (m : ℕ) (hm : m = n) (g : Fin m → Fin d)
      (hg : ∀ j : Fin m, g j = f ⟨j.1, hm ▸ j.2⟩),
      (∫ x in simplexSet m 0 1, ∏ k : Fin m, deriv (subsetBasisPath I S).1 (x k) (g k)) =
        ∫ x in simplexSet n 0 1, ∏ j : Fin n, deriv (subsetBasisPath I S).1 (x j) (f j) := by
    rintro S _ rfl g hg
    refine setIntegral_congr_fun (measurableSet_simplexSet n 0 1) fun x _ ↦ ?_
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hg j]
  have hsig : ∀ S : Finset (Fin n),
      pathSig (subsetBasisPath I S).1 0 1 (List.ofFn f) =
        ∫ x in simplexSet n 0 1,
          ∏ j : Fin n, deriv (subsetBasisPath I S).1 (x j) (f j) := fun S ↦ by
    rw [pathSig_eq_simplexIntegral (subsetBasisPath I S).contDiff_one zero_le_one (List.ofFn f)]
    exact hcast S (List.ofFn f).length List.length_ofFn (fun k ↦ (List.ofFn f).get k)
      (fun j ↦ List.getElem_ofFn j.isLt)
  simp_rw [hsig, ← integral_const_mul]
  have hint : ∀ S : Finset (Fin n),
      IntegrableOn (fun x : Fin n → ℝ ↦
        (-1 : ℝ) ^ (n - S.card) * ∏ j : Fin n, deriv (subsetBasisPath I S).1 (x j) (f j))
        (simplexSet n 0 1) := fun S ↦
    ((continuous_const.mul (continuous_finsetProd _ fun j _ ↦
      (continuous_coord_deriv (subsetBasisPath I S).contDiff_one (f j)).comp
        (continuous_apply j))).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
      (fun x hx j _ ↦ ⟨(hx.1 j).1.le, (hx.1 j).2.le⟩)
  rw [← setIntegral_finset_sum_real Finset.univ
    (fun S (x : Fin n → ℝ) ↦
      (-1 : ℝ) ^ (n - S.card) * ∏ j : Fin n, deriv (subsetBasisPath I S).1 (x j) (f j))
    fun S _ ↦ hint S]
  let g : Fin n → Fin n → (Fin n → ℝ) → ℝ := fun j k x ↦
    deriv (stepBump n k) (x j) * if I[k.1] = f j then 1 else 0
  have hpoint : ∀ x ∈ simplexSet n 0 1,
      (∑ S : Finset (Fin n),
        (-1 : ℝ) ^ (n - S.card) * ∏ j : Fin n, deriv (subsetBasisPath I S).1 (x j) (f j)) =
        if List.ofFn f = I then ∏ j : Fin n, deriv (stepBump n j) (x j) else 0 := by
    intro x hx
    have hexp : ∀ S : Finset (Fin n),
        (∏ j : Fin n, deriv (subsetBasisPath I S).1 (x j) (f j)) =
          ∑ σ : Fin n → Fin n, if ∀ j, σ j ∈ S then ∏ j, g j (σ j) x else 0 := fun S ↦ by
      have hfac : ∀ j : Fin n, deriv (subsetBasisPath I S).1 (x j) (f j) =
          ∑ k : Fin n, if k ∈ S then g j k x else 0 := fun j ↦ by
        rw [deriv_subsetBasisPath I S (x j) (f j), ← Finset.sum_filter]
        simp [g, n]
      simp_rw [hfac]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hall : ∀ j, σ j ∈ S
      · rw [ite_eq_left hall]
        exact Finset.prod_congr rfl fun j _ ↦ ite_eq_left (hall j)
      · rw [ite_eq_right hall]
        obtain ⟨j₀, hj₀⟩ := not_forall.mp hall
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)
    simp_rw [hexp, Finset.mul_sum]; rw [Finset.sum_comm]
    have hswap : ∀ σ : Fin n → Fin n,
        (∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) *
          if ∀ j, σ j ∈ S then ∏ j, g j (σ j) x else 0) =
          (if Function.Surjective σ then 1 else 0) * ∏ j, g j (σ j) x := fun σ ↦ by
      have ht : ∀ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) *
          (if ∀ j, σ j ∈ S then ∏ j, g j (σ j) x else 0) =
          (if ∀ j, σ j ∈ S then (-1 : ℝ) ^ (n - S.card) else 0) * ∏ j, g j (σ j) x :=
        fun S ↦ by split_ifs <;> simp
      simp_rw [ht, ← Finset.sum_mul, alternating_subset_indicator_eq]
    simp_rw [hswap]
    rw [Finset.sum_eq_single (id : Fin n → Fin n)]
    · rw [ite_eq_left Function.surjective_id, one_mul]
      by_cases hI : List.ofFn f = I
      · rw [ite_eq_left hI]
        exact Finset.prod_congr rfl fun j _ ↦ by
          have hj : I[j.1] = f j := by
            have h := congrArg (·[j.1]?) hI
            simpa [n] using h.symm
          simp [g, hj]
      · rw [ite_eq_right hI]
        obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, I[j.1] ≠ f j := by
          by_contra hall; push Not at hall
          exact hI (List.ext_getElem (by simp) fun j h1 h2 ↦ by
            simpa using (hall ⟨j, h2⟩).symm)
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [g, hj₀])
    · intro σ _ hσ
      by_cases hsurj : Function.Surjective σ
      · rw [ite_eq_left hsurj, one_mul]
        by_contra hnz
        have hbij : Function.Bijective σ := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
        refine hσ (strictMono_fin_eq_id (strictMono_of_stepBump_prod_ne_zero hx hbij fun hz ↦ ?_))
        obtain ⟨j₀, hj₀_mem, hj₀⟩ := Finset.prod_eq_zero_iff.mp hz
        exact hnz (Finset.prod_eq_zero hj₀_mem (by simp [g, hj₀]))
      · simp [hsurj]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rw [setIntegral_congr_fun (measurableSet_simplexSet n 0 1) hpoint]
  by_cases hI : List.ofFn f = I
  · simp only [ite_eq_left hI]
    have hcompl : ∀ x ∉ simplexSet n 0 1, (∏ j : Fin n, deriv (stepBump n j) (x j)) = 0 := by
      intro x hx; by_contra hnz; apply hx
      have hb : ∀ j : Fin n, (j : ℝ) / n < x j ∧ x j < ((j : ℝ) + 1) / n := fun j ↦
        mem_Ioo_of_deriv_stepBump_ne_zero n j (Finset.prod_ne_zero_iff.mp hnz j (Finset.mem_univ j))
      refine ⟨fun j ↦ ⟨(by positivity : (0 : ℝ) ≤ (j : ℝ) / n).trans_lt (hb j).1,
        (hb j).2.trans_le ((div_le_one (Nat.cast_pos.mpr (Fin.pos j))).mpr
          (by exact_mod_cast (j.2 : j.1 + 1 ≤ n)))⟩, fun j₁ j₂ hj ↦ ?_⟩
      exact ((hb j₁).2.trans_le (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt hj : ((j₁ : ℕ) + 1 : ℝ) ≤ (j₂ : ℕ))
        (Nat.cast_pos.mpr (Fin.pos j₁)).le)).trans (hb j₂).1
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      MeasureTheory.integral_fintype_prod_volume_eq_prod]
    simp [integral_deriv_stepBump]
  · simp [hI]

/-- Injectivity of the evaluation map on `NCSeriesExp`: if `evSeries Ω γ.1 s t = 0` for all
smooth paths `γ : SmoothPath d` and `s ≤ t`, then `Ω = 0`. -/
theorem evSeries_eq_zero_of_forall_smoothPath {Ω : NCSeries d} (hΩ : HasExpGrowth Ω)
    (hev : ∀ (γ : SmoothPath d) (s t : ℝ), s ≤ t → evSeries Ω γ.1 s t = 0) :
    Ω = 0 := by
  ext I; rw [zero_wordCoeff]; let n := I.length
  have hsum_alt : (∑ S : Finset (Fin n), (-1 : ℂ) ^ (n - S.card) *
      ∑ f : Fin n → Fin d, wordCoeff Ω (List.ofFn f) *
        (pathSig (subsetBasisPath I S).1 0 1 (List.ofFn f) : ℂ)) = 0 :=
    Finset.sum_eq_zero fun S _ ↦ by
      rw [homog_sum_eq_zero_of_forall_smoothPath hΩ hev (subsetBasisPath I S) zero_le_one n,
        mul_zero]
  have hswap : (∑ S : Finset (Fin n), (-1 : ℂ) ^ (n - S.card) *
      ∑ f : Fin n → Fin d, wordCoeff Ω (List.ofFn f) *
        (pathSig (subsetBasisPath I S).1 0 1 (List.ofFn f) : ℂ)) =
      ∑ f : Fin n → Fin d, wordCoeff Ω (List.ofFn f) *
        ((∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) *
          pathSig (subsetBasisPath I S).1 0 1 (List.ofFn f) : ℝ) : ℂ) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ ↦ by ring
  rw [hswap] at hsum_alt
  have hsub : ∀ f : Fin n → Fin d,
      (∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) *
        pathSig (subsetBasisPath I S).1 0 1 (List.ofFn f)) =
        if List.ofFn f = I then 1 else 0 :=
    alternating_sum_pathSig_subsetBasisPath I
  simp_rw [hsub] at hsum_alt
  let f₀ : Fin n → Fin d := fun j ↦ I[j.1]
  have hf₀ : List.ofFn f₀ = I := List.ofFn_getElem
  have hI : wordCoeff Ω (List.ofFn f₀) = 0 := by
    rw [← hsum_alt, Finset.sum_eq_single f₀]
    · simp [hf₀]
    · intro f _ hf
      have hne : List.ofFn f ≠ I := fun h ↦ hf <| funext fun j ↦ by
        have hj : (List.ofFn f)[j.1] = I[j.1] := by simp [h]
        simpa [f₀] using hj
      simp [hne]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rwa [hf₀] at hI

/-- Linear evaluation map sending `NCSeriesExp d` into path functionals. -/
noncomputable def evLinear (d : ℕ) :
    NCSeriesExp d →ₗ[ℂ] (SmoothPath d → ℝ → ℝ → ℂ) where
  toFun Ω γ s t := evSeries Ω.1 γ.1 s t
  map_add' Ω₁ Ω₂ := by
    ext γ s t
    change evSeries (Ω₁.1 + Ω₂.1) γ.1 s t = evSeries Ω₁.1 γ.1 s t + evSeries Ω₂.1 γ.1 s t
    exact evSeries_add Ω₁.2 Ω₂.2 γ.contDiff_one s t
  map_smul' c Ω := by
    ext γ s t
    change evSeries (c • Ω.1) γ.1 s t = c * evSeries Ω.1 γ.1 s t
    exact evSeries_smul c Ω.1 γ.1 s t

theorem evLinear_injective (d : ℕ) : Function.Injective (evLinear d) := by
  intro Ω₁ Ω₂ h
  refine sub_eq_zero.mp (Subtype.ext <| evSeries_eq_zero_of_forall_smoothPath (Ω₁ - Ω₂).2
    fun γ s t _ ↦ ?_)
  have h12 : evSeries Ω₁.1 γ.1 s t = evSeries Ω₂.1 γ.1 s t :=
    congrFun (congrFun (congrFun h γ) s) t
  exact (evSeries_sub Ω₁.2 Ω₂.2 γ.contDiff_one s t).trans (sub_eq_zero.mpr h12)

/-- Space $\mathcal{S}$ of signature functionals on smooth paths, realized as the range of
`evLinear d`. -/
def SigFunctional (d : ℕ) : Type := LinearMap.range (evLinear d)

noncomputable instance : AddCommGroup (SigFunctional d) :=
  inferInstanceAs (AddCommGroup (LinearMap.range (evLinear d)))

noncomputable instance : Module ℂ (SigFunctional d) :=
  inferInstanceAs (Module ℂ (LinearMap.range (evLinear d)))

instance : FunLike (SigFunctional d) (SmoothPath d) (ℝ → ℝ → ℂ) where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext h

@[ext] theorem SigFunctional.ext {f g : SigFunctional d} (h : ∀ γ s t, f γ s t = g γ s t) :
    f = g := DFunLike.ext f g fun γ ↦ funext fun s ↦ funext fun t ↦ h γ s t

@[simp] theorem SigFunctional.coe_add (f g : SigFunctional d) (γ : SmoothPath d) (s t : ℝ) :
    (f + g) γ s t = f γ s t + g γ s t := rfl
@[simp] theorem SigFunctional.coe_smul (c : ℂ) (f : SigFunctional d) (γ : SmoothPath d)
    (s t : ℝ) : (c • f) γ s t = c * f γ s t := rfl
@[simp] theorem SigFunctional.coe_zero (γ : SmoothPath d) (s t : ℝ) :
    (0 : SigFunctional d) γ s t = 0 := rfl

/-- Linear isomorphism $\mathrm{ev} : \mathbb{C}\langle\langle\hat{x}\rangle\rangle_{\exp}
\xrightarrow{\sim} \mathcal{S}$ between exponential-growth formal series and signature
functionals. -/
noncomputable def evEquiv {d : ℕ} : NCSeriesExp d ≃ₗ[ℂ] SigFunctional d :=
  LinearEquiv.ofInjective (evLinear d) (evLinear_injective d)

@[simp] theorem evEquiv_apply (Ω : NCSeriesExp d) (γ : SmoothPath d) (s t : ℝ) :
    evEquiv Ω γ s t = evSeries Ω.1 γ.1 s t := rfl

/-- Evaluation isomorphism sends $1 \in \mathbb{C}\langle\langle\hat{x}\rangle\rangle_{\exp}$
to the constant unit functional $1$. -/
theorem evEquiv_one (γ : SmoothPath d) (s t : ℝ) :
    evEquiv (1 : NCSeriesExp d) γ s t = 1 := by simp

@[simp] theorem evEquiv_symm_apply (F : SigFunctional d) (γ : SmoothPath d) (s t : ℝ) :
    evSeries (evEquiv.symm F).1 γ.1 s t = F γ s t :=
  congrFun (congrFun (congrFun (congrArg DFunLike.coe (LinearEquiv.apply_symm_apply evEquiv F))
    γ) s) t

/-- Bare non-commutative Laplace transform $\mathcal{L}_B : \mathcal{S} \xrightarrow{\sim}
\mathbb{C}\langle\langle\hat{x}\rangle\rangle_{\exp}$, inverse to evaluation. -/
noncomputable def bareLaplace {d : ℕ} : SigFunctional d ≃ₗ[ℂ] NCSeriesExp d := evEquiv.symm

theorem bareLaplace_def : (bareLaplace (d := d)) = evEquiv.symm := rfl

@[simp] theorem evSeries_bareLaplace (F : SigFunctional d) (γ : SmoothPath d) (s t : ℝ) :
    evSeries (bareLaplace F).1 γ.1 s t = F γ s t := evEquiv_symm_apply F γ s t

@[simp] theorem bareLaplace_evEquiv (Ω : NCSeriesExp d) :
    bareLaplace (evEquiv Ω) = Ω := evEquiv.symm_apply_apply Ω

/-- Directional non-commutative Laplace transform
$\mathcal{L}_\mu(F) = \mathcal{L}_B(F)\,\hat{x}_\mu$. -/
noncomputable def dirLaplace (μ : Fin d) (F : SigFunctional d) : NCSeriesExp d :=
  bareLaplace F * ncVarExp μ

theorem dirLaplace_def (μ : Fin d) (F : SigFunctional d) :
    dirLaplace μ F = bareLaplace F * ncVarExp μ := rfl

/-- The $\mu$-directional Laplace transform sends the constant unit functional $1$ to the
single letter $\hat{x}_\mu$: $\mathcal{L}_\mu(1) = \hat{x}_\mu$. -/
@[simp] theorem dirLaplace_one (μ : Fin d) :
    dirLaplace μ (evEquiv (1 : NCSeriesExp d)) = ncVarExp μ := by
  rw [dirLaplace_def, bareLaplace_evEquiv, one_mul]

@[simp] theorem dirLaplace_zero (μ : Fin d) :
    dirLaplace μ (0 : SigFunctional d) = 0 := by
  rw [dirLaplace_def, map_zero, zero_mul]

theorem dirLaplace_add (μ : Fin d) (F G : SigFunctional d) :
    dirLaplace μ (F + G) = dirLaplace μ F + dirLaplace μ G := by
  rw [dirLaplace_def, dirLaplace_def, dirLaplace_def, map_add, add_mul]

theorem dirLaplace_smul (μ : Fin d) (c : ℂ) (F : SigFunctional d) :
    dirLaplace μ (c • F) = c • dirLaplace μ F := by
  rw [dirLaplace_def, dirLaplace_def, map_smul, smul_mul_assoc]

/-- Signature element $E_\gamma(s, t) = \sum_I S^I_{s,t}(\gamma)\,\hat{x}_I$ in `NCSeries d`. -/
noncomputable def sigSeries (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s t : ℝ) : NCSeries d :=
  ofWordCoeff (fun w ↦ (pathSig γ s t w : ℂ))

@[simp] theorem sigSeries_coeff (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s t : ℝ)
    (w : List (Fin d)) : wordCoeff (sigSeries γ s t) w = (pathSig γ s t w : ℂ) := by
  simp [sigSeries]

lemma mul_sum_ncVar_coeff (E : NCSeries d) (c : Fin d → ℂ) (w : List (Fin d)) :
    wordCoeff (E * ∑ μ : Fin d, c μ • ncVar μ) w =
      match w.reverse with
      | [] => 0
      | μ :: u => wordCoeff E u.reverse * c μ := by
  rw [mul_wordCoeff, List.wordConv_def, List.sum_map_wordSplits]
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u μ _ =>
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [Finset.sum_eq_single ⟨u.length, by simp⟩]
    · have htake : (u ++ [μ]).take u.length = u := by simp
      have hdrop : (u ++ [μ]).drop u.length = [μ] := by simp
      rw [htake, hdrop, finset_sum_wordCoeff]; simp only [smul_wordCoeff, ncVar_wordCoeff]
      rw [Finset.sum_eq_single μ (fun ν _ hν ↦ by simp [List.cons.injEq, hν.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
    · intro i _ hi
      have hne : i.1 ≠ u.length := fun h ↦ hi (Fin.ext h)
      have hdrop_len : ((u ++ [μ]).drop i.1).length = (u ++ [μ]).length - i.1 := List.length_drop
      have hu_len : (u ++ [μ]).length = u.length + 1 := by simp
      have hlen_drop : ((u ++ [μ]).drop i.1).length ≠ 1 := by omega
      have hsum0 : wordCoeff (∑ ν : Fin d, c ν • ncVar ν) ((u ++ [μ]).drop i.1) = 0 := by
        rw [finset_sum_wordCoeff]
        refine Finset.sum_eq_zero fun ν _ ↦ ?_
        have hne_list : (u ++ [μ]).drop i.1 ≠ [ν] := fun h ↦
          hlen_drop (by rw [h, List.length_singleton])
        simp [hne_list]
      rw [hsum0, mul_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim

@[simp] lemma mul_ncVar_append_coeff (Ω : NCSeries d) (K : List (Fin d)) (μ : Fin d) :
    wordCoeff (Ω * ncVar μ) (K ++ [μ]) = wordCoeff Ω K := by
  have h1 : Ω * ncVar μ = Ω * ∑ ν : Fin d, (if ν = μ then (1 : ℂ) else 0) • ncVar ν := by
    congr 1
    rw [Finset.sum_eq_single μ (fun ν _ hν ↦ by rw [ite_eq_right hν, zero_smul])
      (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl, one_smul]
  rw [h1, mul_sum_ncVar_coeff]; simp

lemma eq_append_of_mul_ncVar_ne_zero {Ω : NCSeries d} {μ : Fin d} {w : List (Fin d)}
    (hw : wordCoeff (Ω * ncVar μ) w ≠ 0) : ∃ K : List (Fin d), w = K ++ [μ] := by
  rw [mul_wordCoeff, List.wordConv_def, List.sum_map_wordSplits] at hw
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have hdrop : w.drop i.1 = [μ] := by
    by_contra h
    exact hi (by simp [h])
  exact ⟨w.take i.1, by rw [← hdrop, List.take_append_drop]⟩

/-- Injectivity of the $\mu$-directional non-commutative Laplace transform $\mathcal{L}_\mu$. -/
theorem dirLaplace_injective (μ : Fin d) : Function.Injective (dirLaplace (d := d) μ) := by
  intro F₁ F₂ h
  apply bareLaplace.injective
  apply NCSeriesExp.ext
  ext K
  have hK := congrArg (fun Ω : NCSeriesExp d ↦ wordCoeff Ω.1 (K ++ [μ])) h
  simpa [dirLaplace_def, NCSeriesExp.coe_mul] using hK

/-- The range of the $\mu$-directional Laplace transform $\mathcal{L}_\mu$ is the space
$\mathbb{C}\langle\langle\hat{x}\rangle\rangle_{\exp}\,\hat{x}_\mu$ of exponential-growth series
supported on words ending in $\mu$. -/
theorem range_dirLaplace (μ : Fin d) :
    Set.range (dirLaplace (d := d) μ) =
      {Ω : NCSeriesExp d | ∀ w, (∀ K, w ≠ K ++ [μ]) → wordCoeff Ω.1 w = 0} := by
  ext Ψ
  constructor
  · rintro ⟨F, rfl⟩ w hw
    by_contra hnz
    rw [dirLaplace_def, NCSeriesExp.coe_mul, ncVarExp_coe] at hnz
    obtain ⟨K, hK⟩ := eq_append_of_mul_ncVar_ne_zero hnz
    exact hw K hK
  · intro hΨ
    let Ω : NCSeries d := ofWordCoeff (fun K ↦ wordCoeff Ψ.1 (K ++ [μ]))
    have hΩ : HasExpGrowth Ω := by
      rcases Ψ.2 with ⟨C, hC, r, hr, hb⟩
      refine ⟨C * r, mul_pos hC hr, r, hr, fun K ↦ ?_⟩
      simp only [Ω, wordCoeff_ofWordCoeff]
      exact (hb (K ++ [μ])).trans_eq (by simp [List.length_append, pow_succ]; ring)
    let Ωexp : NCSeriesExp d := ⟨Ω, hΩ⟩
    refine ⟨evEquiv Ωexp, ?_⟩
    apply NCSeriesExp.ext
    ext w
    rw [dirLaplace_def, bareLaplace_evEquiv, NCSeriesExp.coe_mul, ncVarExp_coe]
    change wordCoeff (Ω * ncVar μ) w = wordCoeff Ψ.1 w
    by_cases hw : ∃ K : List (Fin d), w = K ++ [μ]
    · obtain ⟨K, rfl⟩ := hw
      simp [Ω]
    · push Not at hw
      have hlhs : wordCoeff (Ω * ncVar μ) w = 0 := by
        by_contra hnz
        obtain ⟨K, hK⟩ := eq_append_of_mul_ncVar_ne_zero hnz
        exact hw K hK
      rw [hlhs, hΨ w hw]

/-- Controlled differential equation $\mathrm{d}E_\gamma = E_\gamma \sum_\mu \hat{x}_\mu
\,\dot{\gamma}^\mu(t)$ satisfied coefficientwise by `sigSeries`. -/
theorem hasDerivAt_sigSeries {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (s t : ℝ) (w : List (Fin d)) :
    HasDerivAt (fun r ↦ wordCoeff (sigSeries γ s r) w)
      (wordCoeff (sigSeries γ s t * ∑ μ : Fin d, (deriv γ t μ : ℂ) • ncVar μ) w) t := by
  rw [mul_sum_ncVar_coeff]
  induction w using List.reverseRecOn with
  | nil => simpa using hasDerivAt_const t (1 : ℂ)
  | append_singleton u μ _ =>
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.reverse_reverse, sigSeries_coeff]
    exact (hasDerivAt_pathSig_append hγ s t u μ).ofReal_comp.congr_deriv (Complex.ofReal_mul _ _)

/-- Duality between `wordPairing` and `sigSeries`:
$\langle \Omega, E_\gamma(s, t) \rangle = \mathrm{ev}_\gamma(\Omega)_{s,t}$. -/
theorem wordPairing_sigSeries (Ω : NCSeries d) (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (s t : ℝ) : wordPairing Ω (sigSeries γ s t) = evSeries Ω γ s t := by
  simp [wordPairing_def, evSeries_def]

end InversionAndLaplace

end Papers.arxiv_2608_02861
