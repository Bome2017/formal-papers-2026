module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harekrushna Sahu, Pratik Jawanpuria, Pranay
   Sharma, "FedSEA: Achieving Benefit of Parallelization in Federated Online Learning",
   arXiv:2604.19336 (v1), https://arxiv.org/abs/2604.19336v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2604_19336.Algorithm
public import Papers.arxiv_2604_19336.IntermediateLemmas
public import Papers.arxiv_2604_19336.StronglyConvexVirtualRegret

import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2604_19336.StochasticPreliminaries
import TauCeti.Analysis.Convex.Strong

/-!
# Smooth Strongly Convex Regret Bounds for FedSEA

Formalizes the logarithmic expected cumulative regret analysis of `FedSEA` in the smooth strongly
convex setting (Section 3.3 and Section 4.3 of the source paper), establishing:

* `Papers.arxiv_2604_19336.initial_error_bounded_domain`: $T$-independent $\mathcal{O}(D^2)$
  bound on the initial-phase penalty over a bounded convex domain of diameter $D$ (Remark 6).
* `Papers.arxiv_2604_19336.regret_bound_stronglyConvex`: overall $\mathcal{O}(\log T)$ network
  expected regret bound under $\mu$-strong convexity on $\mathcal{X}$
  (`\label{theorem 2}`, Equation `(11)`).
* `Papers.arxiv_2604_19336.regret_bound_stronglyConvex_bounded_domain`: bounded-domain corollary
  replacing the initial distance and early-round penalty by an explicit $T$-independent $D^2$
  term (Theorem 2 + Remark 6).
* `Papers.arxiv_2604_19336.linear_speedup_stronglyConvex` and
  `Papers.arxiv_2604_19336.linear_speedup_stronglyConvex_bounded_domain`:
  $\mathcal{O}(\log T / M)$ linear speedup under mild worst-case temporal heterogeneity (Remark 4).
* `Papers.arxiv_2604_19336.regret_bound_stronglyConvex_static_dist`: stationary-distribution
  specialization eliminating the worst-case temporal heterogeneity $K_{\max}^2$ (Remark 1).

## Source correspondence

Corresponds to Section 3.3 (`\label{theorem 2}`, Equation `(11)`, Remarks 1, 4, and 6) and
Section 4.3 of `main.tex` (`arXiv:2604.19336v1`).

## Formalization Notes

See `README.md#formalization-notes` for the shifted step-size initialization
$\eta_t = \frac{2}{\mu(t + s + 1)}$ ensuring $\eta_t \le \frac{1}{4L(\tau - 1)}$ from round $0$.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_19336

section StronglyConvexRegret

private lemma harmonic_sum_le_one_add_log_aux {N : ℕ} (hN : 1 ≤ N) :
    ∑ t ∈ Finset.range N, (1 : ℝ) / ((t : ℝ) + 1) ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
    have h1 : (1 : ℝ) - (((k : ℝ) + 1) / (k : ℝ))⁻¹ = 1 / ((k : ℝ) + 1) := by
      field_simp [hk_pos.ne', hk1_pos.ne']
      ring
    have h2 : Real.log (((k : ℝ) + 1) / (k : ℝ)) = Real.log ((k : ℝ) + 1) - Real.log k :=
      Real.log_div hk1_pos.ne' hk_pos.ne'
    rw [h1, h2] at hlog
    push_cast
    linarith

private lemma inv_sq_sum_succ_le_two_sub_aux (n : ℕ) :
    ∑ t ∈ Finset.range (n + 1), (1 : ℝ) / ((t : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero =>
    norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hdiff : (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
      rw [div_sub_div _ _ hk1.ne' hk2.ne', div_le_div_iff₀ (sq_pos_of_pos hk2)
        (mul_pos hk1 hk2)]
      nlinarith
    have hcast1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
    have hcast2 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [hcast1, hcast2]
    linarith

private lemma inv_sq_sum_le_two_aux (N : ℕ) :
    ∑ t ∈ Finset.range N, (1 : ℝ) / ((t : ℝ) + 1) ^ 2 ≤ 2 := by
  cases N with
  | zero =>
    norm_num
  | succ n =>
    have h := inv_sq_sum_succ_le_two_sub_aux n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ξ]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma mu_le_lipschitz_of_ne {L μ : ℝ} {X : Set E} {fLoc : E → ℝ} {gLoc : E → E}
    (hstrong : StrongConvexOn X μ fLoc) (hsmooth : TauCeti.HasLipschitzGrad L fLoc gLoc)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) : μ ≤ L := by
  have hlow : fLoc x + ⟪gLoc x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ fLoc y := by
    simpa using hstrong.add_add_le_of_hasFDerivWithinAt hx hy
      ((hsmooth.hasFDerivAt x).hasFDerivWithinAt)
  have hupp := hsmooth.apply_le_add_inner_add_div_norm_sq x y
  have hsq : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy.symm)
  nlinarith

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- **Bounded-domain bound on the initial-phase accumulated penalty:**
when the convex domain `X` has diameter `D` (`∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D`), iterates stay in
`X` over rounds `t < T`, and `x_t^* ∈ X` minimizes `f_t` globally for each `t`, decomposing
`f_t(x_t) - f_t(x^*) = (f_t(x_t) - f_t(x_t^*)) + (f_t(x_t^*) - f_t(x^*)) ≤ (L / 2) * D ^ 2`
bounds `earlyRoundPenaltyStronglyConvex` against `xStar` by a `T`-independent multiple of
`D ^ 2`. -/
theorem initial_error_bounded_domain {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (Dist : ℕ → Fin M → ProbabilityMeasure Ξ) (η : ℕ → ℝ) (τ : ℕ) (x₁ : E)
    {L μ : ℝ} (hμ : 0 < μ)
    (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (Dist t m))
        (expectedLocalGrad gradF (Dist t m)))
    {X : Set E} (hX_conv : Convex ℝ X)
    (s T : ℕ)
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF η τ x₁ (fun k j (ω' : ℕ × Fin M → Ξ) ↦ ω' (k, j)) t m ω ∈ X)
    {D : ℝ} (hX_diam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    (xStar : E) (xTimeStar : ℕ → E) (hxTimeStar_mem : ∀ t, xTimeStar t ∈ X)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (Dist t m)))
      Set.univ (xTimeStar t)) :
    earlyRoundPenaltyStronglyConvex f gradF Dist η τ x₁ L μ s T xStar ≤
      (8 * L ^ 2 / μ * (1 + Real.log (thresholdTimeStronglyConvex L μ τ)) +
        288 * L ^ 4 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3) * D ^ 2 := by
  have hL : 0 ≤ L := (hsmooth 0 0).nonneg
  let N₀ := thresholdTimeStronglyConvex L μ τ
  let S := (Finset.range T).filter (fun t ↦ t + s + 1 < N₀)
  have hlogN₀_nn : 0 ≤ 1 + Real.log N₀ := by
    rcases Nat.eq_zero_or_pos N₀ with h0 | hpos
    · simp [N₀, h0]
    · have h1N : (1 : ℝ) ≤ N₀ := by exact_mod_cast hpos
      linarith [Real.log_nonneg h1N]
  have hrhs_nn : 0 ≤ (8 * L ^ 2 / μ * (1 + Real.log N₀) +
      288 * L ^ 4 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3) * D ^ 2 := by
    positivity
  rw [earlyRoundPenaltyStronglyConvex_def]
  dsimp only
  rcases Finset.eq_empty_or_nonempty S with hS_emp | hS_ne
  · change ∑ t ∈ S, _ ≤ _
    rw [hS_emp, Finset.sum_empty]
    exact hrhs_nn
  · obtain ⟨t_mem, ht_mem⟩ := hS_ne
    rw [Finset.mem_filter, Finset.mem_range] at ht_mem
    have hN₀_ge : 1 ≤ N₀ := by omega
    have hS_sub : S ⊆ Finset.range N₀ := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht
      rw [Finset.mem_range]
      omega
    let P := seaProductMeasure M Dist
    let xClient := fedSeaClientIter gradF η τ x₁ (fun t m (ω : ℕ × Fin M → Ξ) ↦ ω (t, m))
    let xVirtual := fedSeaVirtualIter xClient
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (Dist t m))
    have hinst_le : ∀ t < T, ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P ≤
        (L / 2) * D ^ 2 := by
      intro t ht
      have hpt : ∀ ω, fGlobal t (xVirtual t ω) - fGlobal t xStar ≤ (L / 2) * D ^ 2 := by
        intro ω
        have hv_mem : xVirtual t ω ∈ X :=
          fedSeaVirtualIter_mem_of_mem hX_conv (fun m ↦ hx_mem t ht m ω)
        have hnorm : ‖xVirtual t ω - xTimeStar t‖ ≤ D :=
          hX_diam (xVirtual t ω) hv_mem (xTimeStar t) (hxTimeStar_mem t)
        have hsmooth_g := hasLipschitzGrad_expectedGlobalLoss (hsmooth t)
        have hquad := hsmooth_g.sub_le_half_mul_norm_sub_sq_of_isMin (hxTimeStar t) (xVirtual t ω)
        have hmin_le : fGlobal t (xTimeStar t) - fGlobal t xStar ≤ 0 :=
          sub_nonpos.mpr (hxTimeStar t (Set.mem_univ xStar))
        have hsq : ‖xVirtual t ω - xTimeStar t‖ ^ 2 ≤ D ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (xVirtual t ω - xTimeStar t)]) hnorm
        linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ L / 2)]
      by_cases hint : Integrable (fun ω ↦ fGlobal t (xVirtual t ω) - fGlobal t xStar) P
      · calc ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P
            ≤ ∫ _ω : ℕ × Fin M → Ξ, (L / 2) * D ^ 2 ∂P :=
              integral_mono hint (integrable_const _) hpt
          _ = (L / 2) * D ^ 2 := by
              rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      · rw [integral_undef hint]
        positivity
    have hterm_le : ∀ t ∈ S, (8 * L / (μ * ((t : ℝ) + s + 1)) +
          288 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / (μ ^ 3 * ((t : ℝ) + s + 1) ^ 2)) *
          ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P ≤
        (4 * L ^ 2 / μ * D ^ 2) * ((1 : ℝ) / ((t : ℝ) + 1)) +
          (144 * L ^ 4 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3 * D ^ 2) *
            ((1 : ℝ) / ((t : ℝ) + 1) ^ 2) := by
      intro t ht
      have htT : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      have hpos1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      have hle1 : (t : ℝ) + 1 ≤ (t : ℝ) + s + 1 := by linarith
      have hinv1 : (1 : ℝ) / ((t : ℝ) + s + 1) ≤ 1 / ((t : ℝ) + 1) :=
        one_div_le_one_div_of_le hpos1 hle1
      have hinv2 : (1 : ℝ) / ((t : ℝ) + s + 1) ^ 2 ≤ 1 / ((t : ℝ) + 1) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hpos1) (by nlinarith)
      have hcoeff_nn : 0 ≤ 8 * L / (μ * ((t : ℝ) + s + 1)) +
          288 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / (μ ^ 3 * ((t : ℝ) + s + 1) ^ 2) := by positivity
      have hcoeff_le : 8 * L / (μ * ((t : ℝ) + s + 1)) +
            288 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / (μ ^ 3 * ((t : ℝ) + s + 1) ^ 2) ≤
          (8 * L / μ) * (1 / ((t : ℝ) + 1)) +
            (288 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3) * (1 / ((t : ℝ) + 1) ^ 2) := by
        have hden1 : (t : ℝ) + s + 1 ≠ 0 := by positivity
        have ha : 8 * L / (μ * ((t : ℝ) + s + 1)) ≤ (8 * L / μ) * (1 / ((t : ℝ) + 1)) := by
          calc 8 * L / (μ * ((t : ℝ) + s + 1))
              = (8 * L / μ) * (1 / ((t : ℝ) + s + 1)) := by
                  field_simp [hμ.ne', hden1]
            _ ≤ (8 * L / μ) * (1 / ((t : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left hinv1 (by positivity)
        have hb : 288 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / (μ ^ 3 * ((t : ℝ) + s + 1) ^ 2) ≤
            (288 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3) * (1 / ((t : ℝ) + 1) ^ 2) := by
          calc 288 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / (μ ^ 3 * ((t : ℝ) + s + 1) ^ 2)
              = (288 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3) *
                  (1 / ((t : ℝ) + s + 1) ^ 2) := by
                  field_simp [hμ.ne', hden1]
            _ ≤ (288 * L ^ 3 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3) * (1 / ((t : ℝ) + 1) ^ 2) :=
                  mul_le_mul_of_nonneg_left hinv2 (by positivity)
        linarith
      have hstep1 := mul_le_mul_of_nonneg_left (hinst_le t htT) hcoeff_nn
      have hstep2 := mul_le_mul_of_nonneg_right hcoeff_le (by positivity : 0 ≤ (L / 2) * D ^ 2)
      exact (hstep1.trans hstep2).trans_eq (by ring)
    have hsum1 : ∑ t ∈ S, ((4 * L ^ 2 / μ * D ^ 2) * ((1 : ℝ) / ((t : ℝ) + 1)) +
          (144 * L ^ 4 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3 * D ^ 2) *
            ((1 : ℝ) / ((t : ℝ) + 1) ^ 2)) ≤
        (4 * L ^ 2 / μ * D ^ 2) * ∑ t ∈ Finset.range N₀, (1 : ℝ) / ((t : ℝ) + 1) +
          (144 * L ^ 4 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3 * D ^ 2) *
            ∑ t ∈ Finset.range N₀, (1 : ℝ) / ((t : ℝ) + 1) ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hs1 : ∑ t ∈ S, (1 : ℝ) / ((t : ℝ) + 1) ≤
          ∑ t ∈ Finset.range N₀, (1 : ℝ) / ((t : ℝ) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity
      have hs2 : ∑ t ∈ S, (1 : ℝ) / ((t : ℝ) + 1) ^ 2 ≤
          ∑ t ∈ Finset.range N₀, (1 : ℝ) / ((t : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity
      exact add_le_add
        (mul_le_mul_of_nonneg_left hs1 (by positivity))
        (mul_le_mul_of_nonneg_left hs2 (by positivity))
    have hharm := mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log_aux hN₀_ge)
      (by positivity : 0 ≤ 4 * L ^ 2 / μ * D ^ 2)
    have hinvsq := mul_le_mul_of_nonneg_left (inv_sq_sum_le_two_aux N₀)
      (by positivity : 0 ≤ 144 * L ^ 4 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3 * D ^ 2)
    have h4to8 : (4 * L ^ 2 / μ * D ^ 2) * (1 + Real.log N₀) ≤
        (8 * L ^ 2 / μ * (1 + Real.log N₀)) * D ^ 2 := by
      have heq1 : (4 * L ^ 2 / μ * D ^ 2) * (1 + Real.log N₀) =
          4 * (L ^ 2 / μ * (1 + Real.log N₀) * D ^ 2) := by ring
      have heq2 : (8 * L ^ 2 / μ * (1 + Real.log N₀)) * D ^ 2 =
          8 * (L ^ 2 / μ * (1 + Real.log N₀) * D ^ 2) := by ring
      have hnn : 0 ≤ L ^ 2 / μ * (1 + Real.log N₀) * D ^ 2 := by positivity
      linarith
    have h144to288 : (144 * L ^ 4 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3 * D ^ 2) * 2 =
        (288 * L ^ 4 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3) * D ^ 2 := by ring
    have hmain := (Finset.sum_le_sum hterm_le).trans hsum1
    linarith

/-- **Expected cumulative network regret bound in the smooth strongly convex case:**
with shifted decaying step sizes `η_t = 2 / (μ * (t + s + 1))` satisfying
`8 * L * (τ - 1) ≤ μ * (s + 1)`, under `μ`-strong convexity on `X` with iterates remaining in `X`
over rounds `t < T`, the expected network regret over `T ≥ 1` rounds satisfies
`E[R_T] ≤ (20 * σ_max^2 / (M * μ) + 8 * L * K_max^2 / μ) * (1 + log T)` plus `O(L^2 τ^2 / μ^3)`
drift, `(μ * s / 2) * ‖x_1 - x^*‖^2`, and `E_{1:t_0-1}` evaluated against `xStar`. -/
theorem regret_bound_stronglyConvex {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (τ : ℕ) (x₁ : E)
    {L μ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hτ : 1 ≤ τ) (hμ : 0 < μ) {X : Set E}
    (hstrong : ∀ t m, StrongConvexOn X μ (expectedLocalLoss f (D t m)))
    (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    (s : ℕ) (hs : 8 * L * ((τ : ℝ) - 1) ≤ μ * ((s : ℝ) + 1))
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF (fun k : ℕ ↦ 2 / (μ * ((k : ℝ) + (s : ℝ) + 1))) τ x₁
        (fun k j (ω' : ℕ × Fin M → Ξ) ↦ ω' (k, j)) t m ω ∈ X)
    (xStar : E) (hxStar : xStar ∈ X) (xTimeStar : ℕ → E)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
      Set.univ (xTimeStar t)) :
    let η : ℕ → ℝ := fun t : ℕ ↦ 2 / (μ * ((t : ℝ) + (s : ℝ) + 1))
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
    let gradLocal := fun t m ↦ expectedLocalGrad gradF (D t m)
    expectedRegret (seaProductMeasure M D) fGlobal
        (fedSeaClientIter gradF η τ x₁ fun t m ω ↦ ω (t, m)) xStar T ≤
      (20 * maxGradVarianceSq σ T / (M * μ) +
        8 * L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T / μ) * (1 + Real.log T) +
      (208 * L ^ 2 * ((τ : ℝ) - 1) / μ ^ 3) * maxGradVarianceSq σ T +
      (1512 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
        (maxSpatialHeterogeneitySq gradLocal (fun t ↦ expectedGlobalGrad (gradLocal t)) X T +
          L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T) +
      (μ * (s : ℝ) / 2) * ‖x₁ - xStar‖ ^ 2 +
      earlyRoundPenaltyStronglyConvex f gradF D η τ x₁ L μ s T xStar := by
  intro η fGlobal gradLocal
  let P := seaProductMeasure M D
  let xClient := fedSeaClientIter gradF η τ x₁ fun t m (ω : ℕ × Fin M → Ξ) ↦ ω (t, m)
  let xVirtual := fedSeaVirtualIter xClient
  let gradGlobal := fun t ↦ expectedGlobalGrad (gradLocal t)
  have hL : 0 ≤ L := (hsmooth 0 0).nonneg
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hτ)
  have hτ1_sq : ((τ : ℝ) - 1) ^ 2 ≤ (τ : ℝ) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  have hlog_nn : 0 ≤ 1 + Real.log T := by
    have h1T : (1 : ℝ) ≤ T := by exact_mod_cast hT
    linarith [Real.log_nonneg h1T]
  have hσ_nn := maxGradVarianceSq_nonneg σ T
  have hζ_nn := maxSpatialHeterogeneitySq_nonneg gradLocal gradGlobal X T
  have hK_nn := maxTemporalHeterogeneitySq_nonneg fGlobal xStar xTimeStar T
  by_cases hX_ne : ∃ x ∈ X, ∃ y ∈ X, x ≠ y
  · rcases hX_ne with ⟨x, hx, y, hy, hxy⟩
    have hμL : μ ≤ L :=
      mu_le_lipschitz_of_ne (hstrong 0 ⟨0, NeZero.pos M⟩) (hsmooth 0 ⟨0, NeZero.pos M⟩) hx hy hxy
    have hL_le : L ≤ L ^ 2 / μ := by
      rw [le_div_iff₀ hμ]
      nlinarith
    have hreg := regret_decomposition f gradF D σ η τ x₁ hgradF hgradF_memLp hvar hsmooth xStar T
    have hvirt := virtual_regret_stronglyConvex f gradF D σ τ x₁ hT hτ hμ hstrong hsmooth
      hgradF hgradF_memLp hvar hX_bdd hX_conv s hs hx_mem xStar hxStar xTimeStar hxTimeStar
    have hce_sh := sum_consensusError_shifted_le f gradF D σ τ x₁ hτ hμ hsmooth
      hgradF hgradF_memLp hvar hX_bdd hX_conv s hs T hx_mem
    have hm := mul_le_mul_of_nonneg_left hce_sh (by positivity : 0 ≤ L / 2)
    have hce_tot : (L / 2) * ∑ t ∈ Finset.range T, ∫ ω, consensusError xClient xVirtual t ω ∂P ≤
        (16 * L ^ 2 * ((τ : ℝ) - 1) / μ ^ 3) * maxGradVarianceSq σ T +
        (32 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
          (maxSpatialHeterogeneitySq gradLocal gradGlobal X T +
            L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T) := by
      have h1 : (L / 2) * ((32 * ((τ : ℝ) - 1) / μ ^ 2) * maxGradVarianceSq σ T) ≤
          (16 * L ^ 2 * ((τ : ℝ) - 1) / μ ^ 3) * maxGradVarianceSq σ T := by
        calc (L / 2) * ((32 * ((τ : ℝ) - 1) / μ ^ 2) * maxGradVarianceSq σ T)
            = (16 * ((τ : ℝ) - 1) / μ ^ 2 * maxGradVarianceSq σ T) * L := by ring
          _ ≤ (16 * ((τ : ℝ) - 1) / μ ^ 2 * maxGradVarianceSq σ T) * (L ^ 2 / μ) :=
              mul_le_mul_of_nonneg_left hL_le (by positivity)
          _ = (16 * L ^ 2 * ((τ : ℝ) - 1) / μ ^ 3) * maxGradVarianceSq σ T := by ring
      have h2 : (L / 2) * ((64 * ((τ : ℝ) - 1) ^ 2 / μ ^ 2) *
            maxSpatialHeterogeneitySq gradLocal gradGlobal X T) ≤
          (32 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
            (maxSpatialHeterogeneitySq gradLocal gradGlobal X T +
              L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T) := by
        have h32 : (L / 2) * ((64 * ((τ : ℝ) - 1) ^ 2 / μ ^ 2) *
              maxSpatialHeterogeneitySq gradLocal gradGlobal X T) ≤
            (32 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
              maxSpatialHeterogeneitySq gradLocal gradGlobal X T := by
          calc (L / 2) * ((64 * ((τ : ℝ) - 1) ^ 2 / μ ^ 2) *
                maxSpatialHeterogeneitySq gradLocal gradGlobal X T)
              = (32 * ((τ : ℝ) - 1) ^ 2 / μ ^ 2 *
                  maxSpatialHeterogeneitySq gradLocal gradGlobal X T) * L := by ring
            _ ≤ (32 * ((τ : ℝ) - 1) ^ 2 / μ ^ 2 *
                  maxSpatialHeterogeneitySq gradLocal gradGlobal X T) * (L ^ 2 / μ) :=
                mul_le_mul_of_nonneg_left hL_le (by positivity)
            _ = (32 * L ^ 2 / μ ^ 3 *
                  maxSpatialHeterogeneitySq gradLocal gradGlobal X T) * ((τ : ℝ) - 1) ^ 2 := by
                ring
            _ ≤ (32 * L ^ 2 / μ ^ 3 *
                  maxSpatialHeterogeneitySq gradLocal gradGlobal X T) * (τ : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hτ1_sq (by positivity)
            _ = (32 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
                  maxSpatialHeterogeneitySq gradLocal gradGlobal X T := by ring
        have hK_extra : 0 ≤ (32 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
            (L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T) := by positivity
        have hdist : (32 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
              (maxSpatialHeterogeneitySq gradLocal gradGlobal X T +
                L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T) =
            (32 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
              maxSpatialHeterogeneitySq gradLocal gradGlobal X T +
            (32 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
              (L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T) := by ring
        linarith
      rw [mul_add] at hm
      linarith
    have hrhs_eq :
        ((20 * maxGradVarianceSq σ T / (M * μ) +
            8 * L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T / μ) * (1 + Real.log T) +
          (192 * L ^ 2 * ((τ : ℝ) - 1) / μ ^ 3) * maxGradVarianceSq σ T +
          (1480 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
            (maxSpatialHeterogeneitySq gradLocal gradGlobal X T +
              L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T) +
          (μ * (s : ℝ) / 2) * ‖x₁ - xStar‖ ^ 2 +
          earlyRoundPenaltyStronglyConvex f gradF D η τ x₁ L μ s T xStar) +
        ((16 * L ^ 2 * ((τ : ℝ) - 1) / μ ^ 3) * maxGradVarianceSq σ T +
          (32 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
            (maxSpatialHeterogeneitySq gradLocal gradGlobal X T +
              L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T)) =
        (20 * maxGradVarianceSq σ T / (M * μ) +
          8 * L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T / μ) * (1 + Real.log T) +
        (208 * L ^ 2 * ((τ : ℝ) - 1) / μ ^ 3) * maxGradVarianceSq σ T +
        (1512 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
          (maxSpatialHeterogeneitySq gradLocal gradGlobal X T +
            L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T) +
        (μ * (s : ℝ) / 2) * ‖x₁ - xStar‖ ^ 2 +
        earlyRoundPenaltyStronglyConvex f gradF D η τ x₁ L μ s T xStar := by
      ring
    linarith
  · push Not at hX_ne
    have hreg_zero : expectedRegret P fGlobal xClient xStar T = 0 := by
      rw [expectedRegret_def]
      have hsum0 : ∑ t ∈ Finset.range T, ∑ m : Fin M,
          (∫ ω, fGlobal t (xClient t m ω) ∂P - fGlobal t xStar) = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun m _ ↦ ?_
        have hx_eq : (fun ω ↦ fGlobal t (xClient t m ω)) = fun _ ↦ fGlobal t xStar := by
          funext ω
          rw [hX_ne (xClient t m ω) (hx_mem t (Finset.mem_range.mp ht) m ω) xStar hxStar]
        rw [hx_eq, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
          sub_self]
      rw [hsum0, mul_zero]
    have hearly_zero : earlyRoundPenaltyStronglyConvex f gradF D η τ x₁ L μ s T xStar = 0 := by
      rw [earlyRoundPenaltyStronglyConvex_def]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have htT : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      have hfn : (fun ω : ℕ × Fin M → Ξ ↦ fGlobal t (xVirtual t ω) - fGlobal t xStar) =
          fun _ ↦ 0 := funext fun ω ↦ by
        have hv : xVirtual t ω = xStar :=
          hX_ne _ (fedSeaVirtualIter_mem_of_mem hX_conv fun m ↦ hx_mem t htT m ω) xStar hxStar
        rw [hv, sub_self]
      change _ * ∫ ω : ℕ × Fin M → Ξ, (fGlobal t (xVirtual t ω) - fGlobal t xStar) ∂P = 0
      rw [hfn, integral_zero, mul_zero]
    rw [hreg_zero, hearly_zero]
    positivity

/-- **Bounded-domain strongly convex regret bound:**
when the convex domain `X` has diameter `D_X` and `x_t^* ∈ X` for all `t`, both the initial
comparator distance `‖x₁ - x^*‖ ^ 2` and the initial-phase penalty `E_{1:t_0-1}` are bounded by
an explicit `T`-independent multiple of `D_X ^ 2`. -/
theorem regret_bound_stronglyConvex_bounded_domain {M : ℕ} [NeZero M] (f : E → Ξ → ℝ)
    (gradF : E → Ξ → E) (Dist : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ)
    (τ : ℕ) (x₁ : E) {L μ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hτ : 1 ≤ τ) (hμ : 0 < μ) {X : Set E}
    (hstrong : ∀ t m, StrongConvexOn X μ (expectedLocalLoss f (Dist t m)))
    (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (Dist t m))
        (expectedLocalGrad gradF (Dist t m)))
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (Dist t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (Dist t m) x‖ ^ 2 ∂(Dist t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    {D_X : ℝ} (hX_diam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_X)
    (s : ℕ) (hs : 8 * L * ((τ : ℝ) - 1) ≤ μ * ((s : ℝ) + 1))
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF (fun k : ℕ ↦ 2 / (μ * ((k : ℝ) + (s : ℝ) + 1))) τ x₁
        (fun k j (ω' : ℕ × Fin M → Ξ) ↦ ω' (k, j)) t m ω ∈ X)
    (xStar : E) (hxStar : xStar ∈ X)
    (xTimeStar : ℕ → E) (hxTimeStar_mem : ∀ t, xTimeStar t ∈ X)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (Dist t m)))
      Set.univ (xTimeStar t)) :
    let η : ℕ → ℝ := fun t : ℕ ↦ 2 / (μ * ((t : ℝ) + (s : ℝ) + 1))
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (Dist t m))
    let gradLocal := fun t m ↦ expectedLocalGrad gradF (Dist t m)
    expectedRegret (seaProductMeasure M Dist) fGlobal
        (fedSeaClientIter gradF η τ x₁ fun t m ω ↦ ω (t, m)) xStar T ≤
      (20 * maxGradVarianceSq σ T / (M * μ) +
        8 * L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T / μ) * (1 + Real.log T) +
      (208 * L ^ 2 * ((τ : ℝ) - 1) / μ ^ 3) * maxGradVarianceSq σ T +
      (1512 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
        (maxSpatialHeterogeneitySq gradLocal (fun t ↦ expectedGlobalGrad (gradLocal t)) X T +
          L * maxTemporalHeterogeneitySq fGlobal xStar xTimeStar T) +
      (μ * (s : ℝ) / 2 +
        8 * L ^ 2 / μ * (1 + Real.log (thresholdTimeStronglyConvex L μ τ)) +
        288 * L ^ 4 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3) * D_X ^ 2 := by
  intro η fGlobal gradLocal
  have hmain := regret_bound_stronglyConvex f gradF Dist σ τ x₁ hT hτ hμ hstrong hsmooth
    hgradF hgradF_memLp hvar hX_bdd hX_conv s hs hx_mem xStar hxStar xTimeStar hxTimeStar
  have hearly := initial_error_bounded_domain f gradF Dist η τ x₁ hμ hsmooth hX_conv
    s T hx_mem hX_diam xStar xTimeStar hxTimeStar_mem hxTimeStar
  obtain ⟨ξ₀⟩ : Nonempty Ξ := Measure.nonempty_of_neZero (Dist 0 ⟨0, NeZero.pos M⟩ : Measure Ξ)
  have hx₁_mem : x₁ ∈ X := hx_mem 0 hT ⟨0, NeZero.pos M⟩ (fun _ ↦ ξ₀)
  have hnorm : ‖x₁ - xStar‖ ≤ D_X := hX_diam x₁ hx₁_mem xStar hxStar
  have hsq : ‖x₁ - xStar‖ ^ 2 ≤ D_X ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (x₁ - xStar)]) hnorm
  have hdist : (μ * (s : ℝ) / 2) * ‖x₁ - xStar‖ ^ 2 ≤ (μ * (s : ℝ) / 2) * D_X ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  dsimp only at hmain ⊢
  linarith

/-- **Benefit of parallelization (linear speedup) in the smooth strongly convex case:**
when worst-case temporal heterogeneity is mild (`L * K_max^2 ≤ σ_max^2 / M`), the logarithmic
leading term reduces to `(28 * σ_max^2 / (M * μ)) * (1 + log T)`. -/
theorem linear_speedup_stronglyConvex {M : ℕ} [NeZero M] (f : E → Ξ → ℝ) (gradF : E → Ξ → E)
    (D : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ) (τ : ℕ) (x₁ : E)
    {L μ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hτ : 1 ≤ τ) (hμ : 0 < μ) {X : Set E}
    (hstrong : ∀ t m, StrongConvexOn X μ (expectedLocalLoss f (D t m)))
    (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    (s : ℕ) (hs : 8 * L * ((τ : ℝ) - 1) ≤ μ * ((s : ℝ) + 1))
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF (fun k : ℕ ↦ 2 / (μ * ((k : ℝ) + (s : ℝ) + 1))) τ x₁
        (fun k j (ω' : ℕ × Fin M → Ξ) ↦ ω' (k, j)) t m ω ∈ X)
    (xStar : E) (hxStar : xStar ∈ X) (xTimeStar : ℕ → E)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
      Set.univ (xTimeStar t))
    (hmild : L * maxTemporalHeterogeneitySq
      (fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m)))
      xStar xTimeStar T ≤ maxGradVarianceSq σ T / M) :
    let η : ℕ → ℝ := fun t : ℕ ↦ 2 / (μ * ((t : ℝ) + (s : ℝ) + 1))
    let fG := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
    let gL := fun t m ↦ expectedLocalGrad gradF (D t m)
    expectedRegret (seaProductMeasure M D) fG
        (fedSeaClientIter gradF η τ x₁ fun t m ω ↦ ω (t, m)) xStar T ≤
      (28 * maxGradVarianceSq σ T / (M * μ)) * (1 + Real.log T) +
      (208 * L ^ 2 * ((τ : ℝ) - 1) / μ ^ 3) * maxGradVarianceSq σ T +
      (1512 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
        (maxSpatialHeterogeneitySq gL (fun t ↦ expectedGlobalGrad (gL t)) X T +
          L * maxTemporalHeterogeneitySq fG xStar xTimeStar T) +
      (μ * (s : ℝ) / 2) * ‖x₁ - xStar‖ ^ 2 +
      earlyRoundPenaltyStronglyConvex f gradF D η τ x₁ L μ s T xStar := by
  intro η fG gL
  have hreg := regret_bound_stronglyConvex f gradF D σ τ x₁ hT hτ hμ hstrong hsmooth
    hgradF hgradF_memLp hvar hX_bdd hX_conv s hs hx_mem xStar hxStar xTimeStar hxTimeStar
  have hlog_nn : 0 ≤ 1 + Real.log T := by
    have h1T : (1 : ℝ) ≤ T := by exact_mod_cast hT
    linarith [Real.log_nonneg h1T]
  have hlead : 20 * maxGradVarianceSq σ T / (M * μ) +
        8 * L * maxTemporalHeterogeneitySq fG xStar xTimeStar T / μ ≤
      28 * maxGradVarianceSq σ T / (M * μ) := by
    have h1 : 8 * L * maxTemporalHeterogeneitySq fG xStar xTimeStar T / μ ≤
        8 * (maxGradVarianceSq σ T / M) / μ := by
      have h1a : 8 * (L * maxTemporalHeterogeneitySq fG xStar xTimeStar T) / μ ≤
          8 * (maxGradVarianceSq σ T / M) / μ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmild (by norm_num)) hμ.le
      refine h1a.trans_eq' ?_
      ring
    have h2 : 20 * maxGradVarianceSq σ T / (M * μ) + 8 * (maxGradVarianceSq σ T / M) / μ =
        28 * maxGradVarianceSq σ T / (M * μ) := by ring
    linarith
  have hlead_mul := mul_le_mul_of_nonneg_right hlead hlog_nn
  linarith

/-- **Bounded-domain linear speedup in the smooth strongly convex case:**
combines `linear_speedup_stronglyConvex` with `initial_error_bounded_domain` over a bounded
convex domain of diameter `D_X`. -/
theorem linear_speedup_stronglyConvex_bounded_domain {M : ℕ} [NeZero M] (f : E → Ξ → ℝ)
    (gradF : E → Ξ → E) (Dist : ℕ → Fin M → ProbabilityMeasure Ξ) (σ : ℕ → Fin M → ℝ)
    (τ : ℕ) (x₁ : E) {L μ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hτ : 1 ≤ τ) (hμ : 0 < μ) {X : Set E}
    (hstrong : ∀ t m, StrongConvexOn X μ (expectedLocalLoss f (Dist t m)))
    (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (Dist t m))
        (expectedLocalGrad gradF (Dist t m)))
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (Dist t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (Dist t m) x‖ ^ 2 ∂(Dist t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    {D_X : ℝ} (hX_diam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_X)
    (s : ℕ) (hs : 8 * L * ((τ : ℝ) - 1) ≤ μ * ((s : ℝ) + 1))
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF (fun k : ℕ ↦ 2 / (μ * ((k : ℝ) + (s : ℝ) + 1))) τ x₁
        (fun k j (ω' : ℕ × Fin M → Ξ) ↦ ω' (k, j)) t m ω ∈ X)
    (xStar : E) (hxStar : xStar ∈ X)
    (xTimeStar : ℕ → E) (hxTimeStar_mem : ∀ t, xTimeStar t ∈ X)
    (hxTimeStar : ∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (Dist t m)))
      Set.univ (xTimeStar t))
    (hmild : L * maxTemporalHeterogeneitySq
      (fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (Dist t m)))
      xStar xTimeStar T ≤ maxGradVarianceSq σ T / M) :
    let η : ℕ → ℝ := fun t : ℕ ↦ 2 / (μ * ((t : ℝ) + (s : ℝ) + 1))
    let fGl := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (Dist t m))
    let gLoc := fun t m ↦ expectedLocalGrad gradF (Dist t m)
    expectedRegret (seaProductMeasure M Dist) fGl
        (fedSeaClientIter gradF η τ x₁ fun t m ω ↦ ω (t, m)) xStar T ≤
      (28 * maxGradVarianceSq σ T / (M * μ)) * (1 + Real.log T) +
      (208 * L ^ 2 * ((τ : ℝ) - 1) / μ ^ 3) * maxGradVarianceSq σ T +
      (1512 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
        (maxSpatialHeterogeneitySq gLoc (fun t ↦ expectedGlobalGrad (gLoc t)) X T +
          L * maxTemporalHeterogeneitySq fGl xStar xTimeStar T) +
      (μ * (s : ℝ) / 2 +
        8 * L ^ 2 / μ * (1 + Real.log (thresholdTimeStronglyConvex L μ τ)) +
        288 * L ^ 4 * ((τ : ℝ) - 1) ^ 2 / μ ^ 3) * D_X ^ 2 := by
  intro η fGl gLoc
  have hlin := linear_speedup_stronglyConvex f gradF Dist σ τ x₁ hT hτ hμ hstrong hsmooth
    hgradF hgradF_memLp hvar hX_bdd hX_conv s hs hx_mem xStar hxStar xTimeStar hxTimeStar hmild
  have hearly := initial_error_bounded_domain f gradF Dist η τ x₁ hμ hsmooth hX_conv
    s T hx_mem hX_diam xStar xTimeStar hxTimeStar_mem hxTimeStar
  obtain ⟨ξ₀⟩ : Nonempty Ξ := Measure.nonempty_of_neZero (Dist 0 ⟨0, NeZero.pos M⟩ : Measure Ξ)
  have hx₁_mem : x₁ ∈ X := hx_mem 0 hT ⟨0, NeZero.pos M⟩ (fun _ ↦ ξ₀)
  have hnorm : ‖x₁ - xStar‖ ≤ D_X := hX_diam x₁ hx₁_mem xStar hxStar
  have hsq : ‖x₁ - xStar‖ ^ 2 ≤ D_X ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (x₁ - xStar)]) hnorm
  have hdist : (μ * (s : ℝ) / 2) * ‖x₁ - xStar‖ ^ 2 ≤ (μ * (s : ℝ) / 2) * D_X ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  dsimp only at hlin ⊢
  linarith

/-- **Stationary-distribution specialization in the smooth strongly convex case:**
when client data distributions are time-invariant (`D t m = D 0 m`) and `xStar` is a global
minimizer of the stationary loss, the worst-case temporal heterogeneity `K_max^2` vanishes
identically. -/
theorem regret_bound_stronglyConvex_static_dist {M : ℕ} [NeZero M] (f : E → Ξ → ℝ)
    (gradF : E → Ξ → E) (D : ℕ → Fin M → ProbabilityMeasure Ξ)
    (hD_stat : ∀ t m, D t m = D 0 m) (σ : ℕ → Fin M → ℝ) (τ : ℕ) (x₁ : E)
    {L μ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hτ : 1 ≤ τ) (hμ : 0 < μ) {X : Set E}
    (hstrong : ∀ t m, StrongConvexOn X μ (expectedLocalLoss f (D t m)))
    (hsmooth : ∀ t m,
      TauCeti.HasLipschitzGrad L (expectedLocalLoss f (D t m)) (expectedLocalGrad gradF (D t m)))
    (hgradF : StronglyMeasurable (Function.uncurry gradF))
    (hgradF_memLp : ∀ t m x, MemLp (gradF x) 2 (D t m : Measure Ξ))
    (hvar : ∀ t m x,
      ∫ y, ‖gradF x y - expectedLocalGrad gradF (D t m) x‖ ^ 2 ∂(D t m : Measure Ξ) ≤
        (σ t m) ^ 2)
    (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X)
    (s : ℕ) (hs : 8 * L * ((τ : ℝ) - 1) ≤ μ * ((s : ℝ) + 1))
    (hx_mem : ∀ t < T, ∀ m (ω : ℕ × Fin M → Ξ),
      fedSeaClientIter gradF (fun k : ℕ ↦ 2 / (μ * ((k : ℝ) + (s : ℝ) + 1))) τ x₁
        (fun k j (ω' : ℕ × Fin M → Ξ) ↦ ω' (k, j)) t m ω ∈ X)
    (xStar : E) (hxStar : xStar ∈ X)
    (hxStar_min : IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D 0 m)))
      Set.univ xStar) :
    let η : ℕ → ℝ := fun t : ℕ ↦ 2 / (μ * ((t : ℝ) + (s : ℝ) + 1))
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D t m))
    let gradLocal := fun t m ↦ expectedLocalGrad gradF (D t m)
    expectedRegret (seaProductMeasure M D) fGlobal
        (fedSeaClientIter gradF η τ x₁ fun t m ω ↦ ω (t, m)) xStar T ≤
      (20 * maxGradVarianceSq σ T / (M * μ)) * (1 + Real.log T) +
      (208 * L ^ 2 * ((τ : ℝ) - 1) / μ ^ 3) * maxGradVarianceSq σ T +
      (1512 * L ^ 2 * (τ : ℝ) ^ 2 / μ ^ 3) *
        maxSpatialHeterogeneitySq gradLocal
          (fun t ↦ expectedGlobalGrad (gradLocal t)) X T +
      (μ * (s : ℝ) / 2) * ‖x₁ - xStar‖ ^ 2 +
      earlyRoundPenaltyStronglyConvex f gradF D η τ x₁ L μ s T xStar := by
  intro η fGlobal gradLocal
  have hxTimeStar : ∀ t, IsMinOn (fGlobal t) Set.univ xStar := by
    intro t
    simpa [fGlobal, expectedGlobalLoss_def, hD_stat t] using hxStar_min
  have hK0 : maxTemporalHeterogeneitySq fGlobal xStar (fun _ ↦ xStar) T = 0 := by
    refine le_antisymm ?_ (maxTemporalHeterogeneitySq_nonneg fGlobal xStar (fun _ ↦ xStar) T)
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact le_rfl
    · rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
      simp [temporalHeterogeneitySq_def]
  have hmain := regret_bound_stronglyConvex f gradF D σ τ x₁ hT hτ hμ hstrong hsmooth
    hgradF hgradF_memLp hvar hX_bdd hX_conv s hs hx_mem xStar hxStar (fun _ ↦ xStar) hxTimeStar
  dsimp only at hmain ⊢
  rw [hK0] at hmain
  simpa [mul_zero, zero_div, add_zero] using hmain

end StronglyConvexRegret

end Papers.arxiv_2604_19336
