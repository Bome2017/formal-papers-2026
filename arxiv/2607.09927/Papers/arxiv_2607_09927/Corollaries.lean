module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krit Grover, "A λ-Resonance Theorem for
   Constrained QAOA: Spectral Structure and Recurrence Bounds", arXiv:2607.09927,
   https://arxiv.org/abs/2607.09927, DOI: https://doi.org/10.1088/2058-9565/aebe5b. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2607_09927.Resonance

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Corollaries of the λ-Resonance Theorem and Non-Vacuity Witnesses

Formalizes Section 3.5 (Corollaries 1–4) plus the shift-invariance / `β = 0` remarks and
disjoint one-hot uniform-baseline formula of Krit Grover, *A λ-Resonance Theorem for Constrained
QAOA: Spectral Structure and Recurrence Bounds* (`arXiv:2607.09927`):

* **Corollary 1 (`cor:width`, `eq:widthbound`)** — Resonance width lower bound via Bernstein's
  inequality and local quadratic peak expansion `F(λ* + Δ) = F(λ*) - (1/2) κ Δ² + O(Δ³)` with
  `κ ∈ [0, Ω_max²]`.
* **Corollary 2 (`cor:revivals`, `eq:partialrevival`)** — Exact revivals when `γ_k Δ ∈ 2πℤ` for
  all `k`, and partial revivals bounded by `v_max ∑_{k ∉ S} dist(γ_k Δ, 2πℤ)`.
* **Corollary 3 (`cor:vmax`)** — Linear degradation in `v_max`, one-hot specialization
  `v_max = ∑_j C(|G_j|, 2)`, monotonicity in constraint groups, and uniform feasible fraction
  `|ℱ| / 2^n = ∏_j (|G_j| + 1) / 2^{|G_j|}` (`main.tex:908`).
* **Corollary 4 (`cor:limits`)** — At `γ = 0`, `M(β)|+⟩^{⊗ n} = exp(-i n β)|+⟩^{⊗ n}` and
  `F(λ) = |ℱ| / 2^n` identically.
* **Remarks & Witnesses** — Objective shift invariance, `β = 0` uniform baseline, and concrete
  non-degenerate joint non-vacuity witnesses (`n = 2`, one-hot `v_max = 1`, `p = 1` and `p = 2`).

## Main definitions

* `Papers.arxiv_2607_09927.phaseBudget` — phase budget `Ω_max = v_max * ∑_k |γ_k|`.
* `Papers.arxiv_2607_09927.peakCurvature` — curvature `κ = ∑_ω ω² Re[A_ω exp(-i ω λ*)]`.

## Main results

* `Papers.arxiv_2607_09927.resonance_lipschitz` — `|F(λ + Δ) - F(λ)| ≤ Ω_max |Δ|` (Cor. 1).
* `Papers.arxiv_2607_09927.resonance_width_lower_bound` — `|Δ| ≥ δ / Ω_max` (Cor. 1).
* `Papers.arxiv_2607_09927.peakCurvature_mem_Icc` — `κ ∈ [0, Ω_max²]` at a local peak (Cor. 1).
* `Papers.arxiv_2607_09927.resonance_local_quadratic_bound` — explicit cubic Taylor bound.
* `Papers.arxiv_2607_09927.resonance_local_quadratic_isBigO` — `O(Δ³)` peak expansion (Cor. 1).
* `Papers.arxiv_2607_09927.exact_revival` — exact revivals (Cor. 2(i)).
* `Papers.arxiv_2607_09927.partial_revival` — partial revivals (Cor. 2(ii)).
* `Papers.arxiv_2607_09927.width_bound_oneHot` — one-hot width scaling (Cor. 3).
* `Papers.arxiv_2607_09927.card_feasibleSet_oneHot_div_pow` — disjoint one-hot uniform fraction.
* `Papers.arxiv_2607_09927.feasibleFraction_gamma_zero` — `γ = 0` uniform limit (Cor. 4).
-/

public section

namespace Papers.arxiv_2607_09927

open Asymptotics Complex Filter Function MeasureTheory Topology

/-! ### Real-valued trigonometric sum derivative helpers -/

private lemma hasDerivAt_re_trigSum (Ω : Finset ℝ) (A : ℝ → ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (trigSum Ω A x).re)
      (trigSum Ω (fun ω ↦ (-I * (ω : ℂ)) * A ω) t).re t := by
  have hC : HasDerivAt (trigSum Ω A) (trigSum Ω (fun ω ↦ (-I * (ω : ℂ)) * A ω) t) (t : ℂ) := by
    rw [trigSum_eq_sum]
    exact hasDerivAt_trigSum Ω A t
  have hR := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hC.comp_ofReal
  simpa [Function.comp_def, Complex.reCLM_apply] using hR

private lemma iteratedDeriv_trigSum_one (Ω : Finset ℝ) (A : ℝ → ℂ) (z : ℂ) :
    iteratedDeriv 1 (trigSum Ω A) z = trigSum Ω (fun ω ↦ (-I * (ω : ℂ)) * A ω) z := by
  rw [iteratedDeriv_one, deriv_trigSum]

private lemma iteratedDeriv_trigSum_two (Ω : Finset ℝ) (A : ℝ → ℂ) (z : ℂ) :
    iteratedDeriv 2 (trigSum Ω A) z =
      trigSum Ω (fun ω ↦ (-I * (ω : ℂ)) * ((-I * (ω : ℂ)) * A ω)) z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (trigSum Ω A) = trigSum Ω (fun ω ↦ (-I * (ω : ℂ)) * A ω) :=
    funext fun w ↦ deriv_trigSum Ω A w
  rw [hfun, deriv_trigSum]

private lemma iteratedDeriv_trigSum_three (Ω : Finset ℝ) (A : ℝ → ℂ) (z : ℂ) :
    iteratedDeriv 3 (trigSum Ω A) z =
      trigSum Ω (fun ω ↦ (-I * (ω : ℂ)) * ((-I * (ω : ℂ)) * ((-I * (ω : ℂ)) * A ω))) z := by
  rw [iteratedDeriv_succ]
  have hfun : iteratedDeriv 2 (trigSum Ω A) =
      trigSum Ω (fun ω ↦ (-I * (ω : ℂ)) * ((-I * (ω : ℂ)) * A ω)) :=
    funext fun w ↦ iteratedDeriv_trigSum_two Ω A w
  rw [hfun, deriv_trigSum]

private lemma second_deriv_nonpos_of_isLocalMax {f f' : ℝ → ℝ} {f'' a : ℝ}
    (hmax : IsLocalMax f a) (hf1 : ∀ x, HasDerivAt f (f' x) x) (hf2 : HasDerivAt f' f'' a) :
    f'' ≤ 0 := by
  have hf'a : f' a = 0 := (hf1 a).deriv.symm.trans hmax.deriv_eq_zero
  by_contra hlt
  push Not at hlt
  have hslope := hasDerivAt_iff_tendsto_slope.mp hf2
  have hpos_slope : ∀ᶠ x in 𝓝[≠] a, 0 < (x - a)⁻¹ * (f' x - f' a) := by
    have hlt_nhds : Set.Ioi (0 : ℝ) ∈ 𝓝 f'' := Ioi_mem_nhds hlt
    filter_upwards [hslope.eventually hlt_nhds] with x hx
    simpa [slope_def_field, hf'a, div_eq_inv_mul] using hx
  rw [eventually_nhdsWithin_iff] at hpos_slope
  have hcomb : ∀ᶠ x in 𝓝 a, f x ≤ f a ∧ (x ≠ a → 0 < (x - a)⁻¹ * (f' x - f' a)) :=
    hmax.and hpos_slope
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hcomb
  have hlt_ab : a < a + δ / 2 := by linarith
  have hcont : ContinuousOn f (Set.Icc a (a + δ / 2)) :=
    fun x _ ↦ (hf1 x).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo a (a + δ / 2), HasDerivAt f (f' x) x := fun x _ ↦ hf1 x
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt_ab hcont hderiv
  have hc_dist : dist c a < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hc_mem.1])]
    linarith [hc_mem.2]
  have hc_pos : 0 < (c - a)⁻¹ * (f' c - f' a) :=
    (hball hc_dist).2 (ne_of_gt hc_mem.1)
  have hf'c_pos : 0 < f' c := by
    have hca : 0 < c - a := by linarith [hc_mem.1]
    rw [hf'a, sub_zero] at hc_pos
    have := mul_pos hca hc_pos
    rwa [mul_inv_cancel_left₀ hca.ne'] at this
  have hright_dist : dist (a + δ / 2) a < δ := by
    rw [Real.dist_eq, show a + δ / 2 - a = δ / 2 by ring, abs_of_pos (by linarith)]
    linarith
  have hfa_ge : f (a + δ / 2) ≤ f a := (hball hright_dist).1
  have hslope_nonpos : (f (a + δ / 2) - f a) / (a + δ / 2 - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

private lemma taylor_quadratic_bound_nonneg {f f' f'' f''' : ℝ → ℝ} {a M : ℝ}
    (hf1 : ∀ x, HasDerivAt f (f' x) x) (hf2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hf3 : ∀ x, HasDerivAt f'' (f''' x) x) (hM : ∀ x, |f''' x| ≤ M) (hf'a : f' a = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    |f (a + t) - (f a + (1 / 2) * f'' a * t ^ 2)| ≤ M / 6 * t ^ 3 := by
  -- Smooth `g` with `g 0 = g' 0 = g'' 0 = 0` and `g''' ≥ 0` satisfies `0 ≤ g t` for `t ≥ 0`
  have hmono3 : ∀ {g g' g'' g''' : ℝ → ℝ},
      (∀ x, HasDerivAt g (g' x) x) → (∀ x, HasDerivAt g' (g'' x) x) →
      (∀ x, HasDerivAt g'' (g''' x) x) → (∀ x, 0 ≤ g''' x) →
      g 0 = 0 → g' 0 = 0 → g'' 0 = 0 → 0 ≤ g t := by
    intro g g' g'' g''' hg1 hg2 hg3 hpos h0 h1 h2
    have h2_nn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ g'' x := by
      have hm : MonotoneOn g'' (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ ↦ (hg3 x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hg3 x).differentiableAt.differentiableWithinAt)
          (fun x _ ↦ by rw [(hg3 x).deriv]; exact hpos x)
      intro x hx
      simpa [h2] using hm (Set.mem_Ici.mpr le_rfl) hx hx
    have h1_nn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ g' x := by
      have hm : MonotoneOn g' (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ ↦ (hg2 x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hg2 x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by rw [(hg2 x).deriv]; exact h2_nn x (interior_subset hx))
      intro x hx
      simpa [h1] using hm (Set.mem_Ici.mpr le_rfl) hx hx
    have hm : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hg1 x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hg1 x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by rw [(hg1 x).deriv]; exact h1_nn x (interior_subset hx))
    simpa [h0] using hm (Set.mem_Ici.mpr le_rfl) ht ht
  have hshift : ∀ (h h' : ℝ → ℝ), (∀ x, HasDerivAt h (h' x) x) →
      ∀ x, HasDerivAt (fun s ↦ h (a + s)) (h' (a + x)) x := by
    intro h h' hh x
    have hs : HasDerivAt (fun s : ℝ ↦ a + s) 1 x := by
      simpa using (hasDerivAt_id x).const_add a
    simpa [Function.comp_def] using (hh (a + x)).comp x hs
  have hupper : 0 ≤ M / 6 * t ^ 3 - (f (a + t) - (f a + (1 / 2) * f'' a * t ^ 2)) := by
    refine hmono3
      (g := fun s ↦ M / 6 * s ^ 3 - (f (a + s) - (f a + (1 / 2) * f'' a * s ^ 2)))
      (g' := fun s ↦ M / 2 * s ^ 2 - (f' (a + s) - f'' a * s))
      (g'' := fun s ↦ M * s - (f'' (a + s) - f'' a))
      (g''' := fun s ↦ M - f''' (a + s)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x
      have h1 : HasDerivAt (fun s : ℝ ↦ M / 6 * s ^ 3) (M / 2 * x ^ 2) x := by
        convert ((hasDerivAt_pow 3 x).const_mul (M / 6)) using 1; ring
      have h2 : HasDerivAt (fun s : ℝ ↦ f a + (1 / 2) * f'' a * s ^ 2) (f'' a * x) x := by
        convert (((hasDerivAt_pow 2 x).const_mul ((1 / 2) * f'' a)).const_add (f a)) using 1; ring
      exact h1.sub ((hshift f f' hf1 x).sub h2)
    · intro x
      have h1 : HasDerivAt (fun s : ℝ ↦ M / 2 * s ^ 2) (M * x) x := by
        convert ((hasDerivAt_pow 2 x).const_mul (M / 2)) using 1; ring
      have h2 : HasDerivAt (fun s : ℝ ↦ f'' a * s) (f'' a) x := by
        simpa using (hasDerivAt_id x).const_mul (f'' a)
      exact h1.sub ((hshift f' f'' hf2 x).sub h2)
    · intro x
      have h1 : HasDerivAt (fun s : ℝ ↦ M * s) M x := by
        simpa using (hasDerivAt_id x).const_mul M
      exact h1.sub ((hshift f'' f''' hf3 x).sub_const (f'' a))
    · intro x
      have hx := le_of_abs_le (hM (a + x))
      linarith
    · simp
    · simp [hf'a]
    · simp
  have hlower : 0 ≤ M / 6 * t ^ 3 + (f (a + t) - (f a + (1 / 2) * f'' a * t ^ 2)) := by
    refine hmono3
      (g := fun s ↦ M / 6 * s ^ 3 + (f (a + s) - (f a + (1 / 2) * f'' a * s ^ 2)))
      (g' := fun s ↦ M / 2 * s ^ 2 + (f' (a + s) - f'' a * s))
      (g'' := fun s ↦ M * s + (f'' (a + s) - f'' a))
      (g''' := fun s ↦ M + f''' (a + s)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x
      have h1 : HasDerivAt (fun s : ℝ ↦ M / 6 * s ^ 3) (M / 2 * x ^ 2) x := by
        convert ((hasDerivAt_pow 3 x).const_mul (M / 6)) using 1; ring
      have h2 : HasDerivAt (fun s : ℝ ↦ f a + (1 / 2) * f'' a * s ^ 2) (f'' a * x) x := by
        convert (((hasDerivAt_pow 2 x).const_mul ((1 / 2) * f'' a)).const_add (f a)) using 1; ring
      exact h1.add ((hshift f f' hf1 x).sub h2)
    · intro x
      have h1 : HasDerivAt (fun s : ℝ ↦ M / 2 * s ^ 2) (M * x) x := by
        convert ((hasDerivAt_pow 2 x).const_mul (M / 2)) using 1; ring
      have h2 : HasDerivAt (fun s : ℝ ↦ f'' a * s) (f'' a) x := by
        simpa using (hasDerivAt_id x).const_mul (f'' a)
      exact h1.add ((hshift f' f'' hf2 x).sub h2)
    · intro x
      have h1 : HasDerivAt (fun s : ℝ ↦ M * s) M x := by
        simpa using (hasDerivAt_id x).const_mul M
      exact h1.add ((hshift f'' f''' hf3 x).sub_const (f'' a))
    · intro x
      have hx := (abs_le.mp (hM (a + x))).1
      linarith
    · simp
    · simp [hf'a]
    · simp
  rw [abs_le]
  constructor <;> linarith

private lemma taylor_quadratic_bound {f f' f'' f''' : ℝ → ℝ} {a M : ℝ}
    (hf1 : ∀ x, HasDerivAt f (f' x) x) (hf2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hf3 : ∀ x, HasDerivAt f'' (f''' x) x) (hM : ∀ x, |f''' x| ≤ M) (hf'a : f' a = 0)
    (t : ℝ) :
    |f (a + t) - (f a + (1 / 2) * f'' a * t ^ 2)| ≤ M / 6 * |t| ^ 3 := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    exact taylor_quadratic_bound_nonneg hf1 hf2 hf3 hM hf'a ht
  · push Not at ht
    have hneg : 0 ≤ -t := by linarith
    have hcomp : ∀ (h h' : ℝ → ℝ), (∀ x, HasDerivAt h (h' x) x) →
        ∀ x, HasDerivAt (fun s ↦ h (-s)) (-h' (-x)) x := by
      intro h h' hh x
      have hnegd : HasDerivAt (fun s : ℝ ↦ -s) (-1) x := (hasDerivAt_id x).neg
      simpa [Function.comp_def] using (hh (-x)).comp x hnegd
    have hb := taylor_quadratic_bound_nonneg
      (f := fun s ↦ f (-s)) (f' := fun s ↦ -f' (-s)) (f'' := fun s ↦ f'' (-s))
      (f''' := fun s ↦ -f''' (-s)) (a := -a) (M := M)
      (hcomp f f' hf1)
      (fun x ↦ by
        have hfun : (-fun s : ℝ ↦ f' (-s)) = fun s ↦ -f' (-s) := rfl
        rw [← hfun]
        simpa using (hcomp f' f'' hf2 x).neg)
      (hcomp f'' f''' hf3)
      (fun x ↦ by simpa [abs_neg] using hM (-x))
      (by simp [hf'a]) hneg
    have harg : -(-a + -t) = a + t := by ring
    have hsq : (-t) ^ 2 = t ^ 2 := by ring
    rw [abs_of_neg ht]
    simpa [harg, hsq] using hb

/-! ### Section 3.5: Corollary 1 (Resonance width and local quadratic shape) -/

/-- The trained phase budget `Ω_max = v_max * ∑_k |γ_k|` (Corollary 1, `cor:width`). -/
def phaseBudget {n p : ℕ} (γ : Fin p → ℝ) (v : Bitstring n → ℕ) : ℝ :=
  (vMax v : ℝ) * ∑ k : Fin p, |γ k|

/-- Non-negativity of `phaseBudget`. -/
theorem phaseBudget_nonneg {n p : ℕ} (γ : Fin p → ℝ) (v : Bitstring n → ℕ) :
    0 ≤ phaseBudget γ v := by
  unfold phaseBudget
  have h1 : (0 : ℝ) ≤ (vMax v : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ ∑ k : Fin p, |γ k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  exact mul_nonneg h1 h2

/-- Curvature `κ = ∑_{ω ∈ Ω} ω² Re[A_ω exp (-I ω λ*)]` of `F` at `lamStar` (Corollary 1). -/
noncomputable def peakCurvature {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lamStar : ℝ) : ℝ :=
  ∑ ω ∈ freqLattice γ (vMax v),
    ω ^ 2 * (resonanceCoeff β γ C v ω * Complex.exp (-I * (ω : ℂ) * (lamStar : ℂ))).re

private lemma feasibleFraction_eq_re_trigSum {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) :
    feasibleFraction β γ C v =
      fun lam : ℝ ↦ (trigSum (freqLattice γ (vMax v)) (resonanceCoeff β γ C v) lam).re := by
  ext lam
  rw [← feasibleFraction_eq_trigSum, Complex.ofReal_re]

private lemma isExponentialType_feasibleTrigSum {n p : ℕ} (β γ : Fin p → ℝ)
    (C : Bitstring n → ℝ) (v : Bitstring n → ℕ) :
    IsExponentialType (trigSum (freqLattice γ (vMax v)) (resonanceCoeff β γ C v))
      (phaseBudget γ v) := by
  refine isExponentialType_trigSum (freqLattice γ (vMax v)) (resonanceCoeff β γ C v)
    (phaseBudget_nonneg γ v) fun ω hω ↦ abs_le_phaseBudget_of_mem_freqLattice hω

private lemma norm_feasibleTrigSum_le_one {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) :
    ‖trigSum (freqLattice γ (vMax v)) (resonanceCoeff β γ C v) (lam : ℂ)‖ ≤ 1 := by
  rw [← feasibleFraction_eq_trigSum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (feasibleFraction_nonneg β γ C v lam)]
  exact feasibleFraction_le_one β γ C v lam

/-- `F` is differentiable everywhere with derivative `(T'(λ)).re`. -/
theorem hasDerivAt_feasibleFraction {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) :
    HasDerivAt (feasibleFraction β γ C v)
      (iteratedDeriv 1 (trigSum (freqLattice γ (vMax v)) (resonanceCoeff β γ C v)) lam).re lam := by
  rw [feasibleFraction_eq_re_trigSum, iteratedDeriv_trigSum_one]
  exact hasDerivAt_re_trigSum _ _ lam

/-- Bernstein's inequality on `F'`: `|F'(λ)| ≤ Ω_max` everywhere (Corollary 1, `cor:width`). -/
theorem feasibleFraction_deriv_bound {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) :
    |deriv (feasibleFraction β γ C v) lam| ≤ phaseBudget γ v := by
  rw [(hasDerivAt_feasibleFraction β γ C v lam).deriv]
  calc |(iteratedDeriv 1 (trigSum (freqLattice γ (vMax v)) (resonanceCoeff β γ C v)) lam).re|
      ≤ ‖iteratedDeriv 1 (trigSum (freqLattice γ (vMax v)) (resonanceCoeff β γ C v)) lam‖ :=
        Complex.abs_re_le_norm _
    _ ≤ phaseBudget γ v ^ 1 * 1 :=
        bernstein_iteratedDeriv_bound (phaseBudget_nonneg γ v)
          (isExponentialType_feasibleTrigSum β γ C v) (norm_feasibleTrigSum_le_one β γ C v) 1 lam
    _ = phaseBudget γ v := by ring

/-- **Corollary 1 (`cor:width`, Lipschitz bound)**: For all `λ, Δ ∈ ℝ`,
`|F(λ + Δ) - F(λ)| ≤ Ω_max |Δ|`. -/
theorem resonance_lipschitz {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam Δ : ℝ) :
    |feasibleFraction β γ C v (lam + Δ) - feasibleFraction β γ C v lam| ≤
      phaseBudget γ v * |Δ| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := feasibleFraction β γ C v) (s := Set.univ) (C := phaseBudget γ v)
    (fun x _ ↦ (hasDerivAt_feasibleFraction β γ C v x).differentiableAt)
    (fun x _ ↦ by simpa [Real.norm_eq_abs] using feasibleFraction_deriv_bound β γ C v x)
    convex_univ (Set.mem_univ lam) (Set.mem_univ (lam + Δ))
  simpa [Real.norm_eq_abs, add_sub_cancel_left] using h

/-- **Corollary 1 (`cor:width`, `eq:widthbound`)**: A feasible-fraction drop of size `δ` requires
detuning `|Δ| ≥ δ / Ω_max` whenever `Ω_max > 0`. -/
theorem resonance_width_lower_bound {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) {lam Δ δ : ℝ} (hB : 0 < phaseBudget γ v)
    (hdrop : δ ≤ |feasibleFraction β γ C v (lam + Δ) - feasibleFraction β γ C v lam|) :
    δ / phaseBudget γ v ≤ |Δ| := by
  have hlip := resonance_lipschitz β γ C v lam Δ
  rw [div_le_iff₀ hB]
  linarith

/-- Stronger width-bound variant: a strictly positive drop `δ > 0` automatically forces
`phaseBudget γ v > 0` and `δ / phaseBudget γ v ≤ |Δ|`. -/
theorem resonance_width_lower_bound_of_pos_drop {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) {lam Δ δ : ℝ} (hδ : 0 < δ)
    (hdrop : δ ≤ |feasibleFraction β γ C v (lam + Δ) - feasibleFraction β γ C v lam|) :
    0 < phaseBudget γ v ∧ δ / phaseBudget γ v ≤ |Δ| := by
  have hlip := resonance_lipschitz β γ C v lam Δ
  have hB : 0 < phaseBudget γ v := by
    by_contra hle
    push Not at hle
    have hB0 : phaseBudget γ v = 0 := le_antisymm hle (phaseBudget_nonneg γ v)
    rw [hB0, zero_mul] at hlip
    linarith
  exact ⟨hB, resonance_width_lower_bound β γ C v hB hdrop⟩

/-- Explicit formula `F''(λ) = -κ(λ)` (`main.tex:579-580`). -/
theorem deriv_deriv_feasibleFraction {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) :
    deriv (deriv (feasibleFraction β γ C v)) lam = -peakCurvature β γ C v lam := by
  have hderiv1 : deriv (feasibleFraction β γ C v) = fun x : ℝ ↦
      (trigSum (freqLattice γ (vMax v))
        (fun ω ↦ (-I * (ω : ℂ)) * resonanceCoeff β γ C v ω) x).re := by
    ext x
    rw [(hasDerivAt_feasibleFraction β γ C v x).deriv, iteratedDeriv_trigSum_one]
  rw [hderiv1]
  have h2 := hasDerivAt_re_trigSum (freqLattice γ (vMax v))
    (fun ω ↦ (-I * (ω : ℂ)) * resonanceCoeff β γ C v ω) lam
  rw [h2.deriv, trigSum_eq_sum]
  unfold peakCurvature
  rw [Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hcoef : (-I * (ω : ℂ)) * ((-I * (ω : ℂ)) * resonanceCoeff β γ C v ω) *
      Complex.exp (-I * (ω : ℂ) * (lam : ℂ)) =
      -((ω ^ 2 : ℝ) : ℂ) *
        (resonanceCoeff β γ C v ω * Complex.exp (-I * (ω : ℂ) * (lam : ℂ))) := by
    have hI : (-I : ℂ) * (-I) = -1 := by simp [Complex.I_mul_I]
    push_cast
    linear_combination
      (ω : ℂ) ^ 2 * resonanceCoeff β γ C v ω * Complex.exp (-I * (ω : ℂ) * (lam : ℂ)) * hI
  rw [hcoef, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]

/-- **Corollary 1 (`cor:width`, curvature range)**: At any local maximum `lamStar` of `F`, the
curvature satisfies `0 ≤ κ ≤ Ω_max²`. -/
theorem peakCurvature_mem_Icc {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) {lamStar : ℝ} (hmax : IsLocalMax (feasibleFraction β γ C v) lamStar) :
    peakCurvature β γ C v lamStar ∈ Set.Icc 0 (phaseBudget γ v ^ 2) := by
  let Ω := freqLattice γ (vMax v)
  let A := resonanceCoeff β γ C v
  let f1 : ℝ → ℝ := fun x ↦ (trigSum Ω (fun ω ↦ (-I * (ω : ℂ)) * A ω) x).re
  let f2 : ℝ → ℝ := fun x ↦
    (trigSum Ω (fun ω ↦ (-I * (ω : ℂ)) * ((-I * (ω : ℂ)) * A ω)) x).re
  have hf1 : ∀ x, HasDerivAt (feasibleFraction β γ C v) (f1 x) x := fun x ↦ by
    simpa [f1, iteratedDeriv_trigSum_one] using hasDerivAt_feasibleFraction β γ C v x
  have hf2 : ∀ x, HasDerivAt f1 (f2 x) x := fun x ↦ hasDerivAt_re_trigSum Ω _ x
  have hf2_eq : f2 lamStar = -peakCurvature β γ C v lamStar := by
    have h1 : deriv (feasibleFraction β γ C v) = f1 := funext fun x ↦ (hf1 x).deriv
    rw [← (hf2 lamStar).deriv, ← h1, deriv_deriv_feasibleFraction]
  have hnonpos : f2 lamStar ≤ 0 := second_deriv_nonpos_of_isLocalMax hmax hf1 (hf2 lamStar)
  have hnonneg : 0 ≤ peakCurvature β γ C v lamStar := by linarith
  have hupper : |f2 lamStar| ≤ phaseBudget γ v ^ 2 := by
    have heq : f2 lamStar = (iteratedDeriv 2 (trigSum Ω A) (lamStar : ℂ)).re := by
      rw [iteratedDeriv_trigSum_two]
    rw [heq]
    calc |(iteratedDeriv 2 (trigSum Ω A) (lamStar : ℂ)).re|
        ≤ ‖iteratedDeriv 2 (trigSum Ω A) (lamStar : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ phaseBudget γ v ^ 2 * 1 :=
          bernstein_iteratedDeriv_bound (phaseBudget_nonneg γ v)
            (isExponentialType_feasibleTrigSum β γ C v) (norm_feasibleTrigSum_le_one β γ C v) 2
            lamStar
      _ = phaseBudget γ v ^ 2 := by ring
  rw [hf2_eq, abs_neg, abs_of_nonneg hnonneg] at hupper
  exact ⟨hnonneg, hupper⟩

/-- **Corollary 1 (`cor:width`, quantitative cubic remainder)**: Near any local maximum `lamStar`
of `F`, `|F(λ* + Δ) - (F(λ*) - (1/2) κ Δ²)| ≤ (Ω_max³ / 6) |Δ|³` for every `Δ ∈ ℝ`. -/
theorem resonance_local_quadratic_bound {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) {lamStar : ℝ} (hmax : IsLocalMax (feasibleFraction β γ C v) lamStar)
    (Δ : ℝ) :
    |feasibleFraction β γ C v (lamStar + Δ) -
        (feasibleFraction β γ C v lamStar -
          (1 / 2) * peakCurvature β γ C v lamStar * Δ ^ 2)| ≤
      phaseBudget γ v ^ 3 / 6 * |Δ| ^ 3 := by
  let Ω := freqLattice γ (vMax v)
  let A := resonanceCoeff β γ C v
  let f1 : ℝ → ℝ := fun x ↦ (trigSum Ω (fun ω ↦ (-I * (ω : ℂ)) * A ω) x).re
  let f2 : ℝ → ℝ := fun x ↦
    (trigSum Ω (fun ω ↦ (-I * (ω : ℂ)) * ((-I * (ω : ℂ)) * A ω)) x).re
  let f3 : ℝ → ℝ := fun x ↦
    (trigSum Ω (fun ω ↦ (-I * (ω : ℂ)) * ((-I * (ω : ℂ)) * ((-I * (ω : ℂ)) * A ω))) x).re
  have hf1 : ∀ x, HasDerivAt (feasibleFraction β γ C v) (f1 x) x := fun x ↦ by
    simpa [f1, iteratedDeriv_trigSum_one] using hasDerivAt_feasibleFraction β γ C v x
  have hf2 : ∀ x, HasDerivAt f1 (f2 x) x := fun x ↦ hasDerivAt_re_trigSum Ω _ x
  have hf3 : ∀ x, HasDerivAt f2 (f3 x) x := fun x ↦ hasDerivAt_re_trigSum Ω _ x
  have hf1_zero : f1 lamStar = 0 := (hf1 lamStar).deriv.symm.trans hmax.deriv_eq_zero
  have hf2_eq : f2 lamStar = -peakCurvature β γ C v lamStar := by
    have h1 : deriv (feasibleFraction β γ C v) = f1 := funext fun x ↦ (hf1 x).deriv
    rw [← (hf2 lamStar).deriv, ← h1, deriv_deriv_feasibleFraction]
  have hf3_bound : ∀ x, |f3 x| ≤ phaseBudget γ v ^ 3 := fun x ↦ by
    have heq : f3 x = (iteratedDeriv 3 (trigSum Ω A) (x : ℂ)).re := by
      rw [iteratedDeriv_trigSum_three]
    rw [heq]
    calc |(iteratedDeriv 3 (trigSum Ω A) (x : ℂ)).re|
        ≤ ‖iteratedDeriv 3 (trigSum Ω A) (x : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ phaseBudget γ v ^ 3 * 1 :=
          bernstein_iteratedDeriv_bound (phaseBudget_nonneg γ v)
            (isExponentialType_feasibleTrigSum β γ C v) (norm_feasibleTrigSum_le_one β γ C v) 3 x
      _ = phaseBudget γ v ^ 3 := by ring
  have h := taylor_quadratic_bound hf1 hf2 hf3 hf3_bound hf1_zero Δ
  rw [hf2_eq] at h
  convert h using 2
  ring

/-- **Corollary 1 (`cor:width`, asymptotic peak shape)**: Near any local maximum `lamStar` of `F`,
`F(λ* + Δ) - (F(λ*) - (1/2) κ Δ²) = O(Δ³)` as `Δ → 0`. -/
theorem resonance_local_quadratic_isBigO {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) {lamStar : ℝ} (hmax : IsLocalMax (feasibleFraction β γ C v) lamStar) :
    (fun Δ : ℝ ↦ feasibleFraction β γ C v (lamStar + Δ) -
        (feasibleFraction β γ C v lamStar -
          (1 / 2) * peakCurvature β γ C v lamStar * Δ ^ 2)) =O[𝓝 (0 : ℝ)]
      (fun Δ : ℝ ↦ Δ ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨phaseBudget γ v ^ 3 / 6, Eventually.of_forall fun Δ ↦ ?_⟩
  simpa [Real.norm_eq_abs, abs_pow] using resonance_local_quadratic_bound β γ C v hmax Δ

/-! ### Section 3.5: Corollary 2 (Exact and partial revivals) -/

/-- The lattice `2πℤ ⊂ ℝ` used in the revival conditions of Corollary 2. -/
noncomputable def twoPiIntSet : Set ℝ :=
  Set.range fun m : ℤ ↦ 2 * Real.pi * (m : ℝ)

private lemma addCircle_coe_add_twoPi_mul_int (x : ℝ) (m : ℤ) :
    ((x + 2 * Real.pi * (m : ℝ) : ℝ) : AddCircle (2 * Real.pi)) =
      (x : AddCircle (2 * Real.pi)) := by
  rw [QuotientAddGroup.eq]
  refine ⟨-m, ?_⟩
  dsimp only
  rw [zsmul_eq_mul]
  push_cast
  ring

/-- **Corollary 2(i) (`cor:revivals`, Exact revivals)**: If `γ_k Δ ∈ 2πℤ` for every `k`, then
`F(λ₀ + Δ) = F(λ₀)` for every `λ₀ ∈ ℝ`. -/
theorem exact_revival {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ) (v : Bitstring n → ℕ)
    {Δ : ℝ} (hΔ : ∀ k : Fin p, ∃ m : ℤ, γ k * Δ = 2 * Real.pi * (m : ℝ)) (lam₀ : ℝ) :
    feasibleFraction β γ C v (lam₀ + Δ) = feasibleFraction β γ C v lam₀ := by
  have htor := (torus_representation β γ C v).2.2
  rw [htor (lam₀ + Δ), htor lam₀]
  congr 1
  ext k
  obtain ⟨m, hm⟩ := hΔ k
  have hmul : γ k * (lam₀ + Δ) = γ k * lam₀ + 2 * Real.pi * (m : ℝ) := by
    linarith [mul_add (γ k) lam₀ Δ]
  rw [hmul, addCircle_coe_add_twoPi_mul_int]

private lemma torus_slice_eq_trigSum {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (θ : Fin p → ℝ) (k : Fin p) :
    let Ωk : Finset ℝ := (Finset.Icc (-(vMax v : ℤ)) (vMax v : ℤ)).image (Int.cast : ℤ → ℝ)
    let Ak : ℝ → ℂ := fun ω ↦
      ∑ m ∈ (latticeBox p (vMax v)).filter (fun m ↦ (m k : ℝ) = ω),
        latticeCoeff β γ C v m *
          ∏ j ∈ Finset.univ.erase k, Complex.exp (-I * (m j : ℂ) * (θ j : ℂ))
    ∀ t : ℝ, (torusFeasibleFractionRaw β γ C v (Function.update θ k t) : ℂ) =
      trigSum Ωk Ak t := by
  classical
  intro Ωk Ak t
  rw [torusFeasibleFractionRaw_eq_sum, trigSum_eq_sum]
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := latticeBox p (vMax v)) (t := Ωk) (g := fun m : Fin p → ℤ ↦ (m k : ℝ))
    (fun m hm ↦ by
      refine Finset.mem_image.mpr ⟨m k, ?_, rfl⟩
      rw [mem_latticeBox] at hm
      exact Finset.mem_Icc.mpr (abs_le.mp (hm k)))
    (fun m ↦ latticeCoeff β γ C v m *
      ∏ j : Fin p, Complex.exp (-I * (m j : ℂ) * ((Function.update θ k t j : ℝ) : ℂ)))
  rw [← hfiber]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : (m k : ℝ) = ω := (Finset.mem_filter.mp hm).2
  have hprod : ∏ j : Fin p,
      Complex.exp (-I * (m j : ℂ) * ((Function.update θ k t j : ℝ) : ℂ)) =
      (∏ j ∈ Finset.univ.erase k, Complex.exp (-I * (m j : ℂ) * (θ j : ℂ))) *
        Complex.exp (-I * (ω : ℂ) * (t : ℂ)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    · rw [Function.update_self]
      have hmkC : (m k : ℂ) = (ω : ℂ) := by exact_mod_cast hmk
      rw [hmkC]
  rw [hprod, ← mul_assoc]

/-- Per-coordinate Bernstein bound on the torus lift: fixing all coordinates except `k`,
`|∂G/∂θ_k| ≤ v_max` everywhere (`main.tex:611-614`). -/
theorem torus_coord_deriv_bound {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (θ : Fin p → ℝ) (k : Fin p) (t : ℝ) :
    |deriv (fun s : ℝ ↦ torusFeasibleFractionRaw β γ C v (Function.update θ k s)) t| ≤
      (vMax v : ℝ) := by
  let Ωk : Finset ℝ := (Finset.Icc (-(vMax v : ℤ)) (vMax v : ℤ)).image (Int.cast : ℤ → ℝ)
  let Ak : ℝ → ℂ := fun ω ↦
    ∑ m ∈ (latticeBox p (vMax v)).filter (fun m ↦ (m k : ℝ) = ω),
      latticeCoeff β γ C v m *
        ∏ j ∈ Finset.univ.erase k, Complex.exp (-I * (m j : ℂ) * (θ j : ℂ))
  have hslice : ∀ s : ℝ,
      (torusFeasibleFractionRaw β γ C v (Function.update θ k s) : ℂ) = trigSum Ωk Ak s :=
    torus_slice_eq_trigSum β γ C v θ k
  have hfun : (fun s : ℝ ↦ torusFeasibleFractionRaw β γ C v (Function.update θ k s)) =
      fun s : ℝ ↦ (trigSum Ωk Ak s).re := by
    ext s
    rw [← hslice s, Complex.ofReal_re]
  rw [hfun, (hasDerivAt_re_trigSum Ωk Ak t).deriv]
  have hexp : IsExponentialType (trigSum Ωk Ak) (vMax v : ℝ) := by
    refine isExponentialType_trigSum Ωk Ak (Nat.cast_nonneg _) fun ω hω ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hω
    have hj_abs : |j| ≤ (vMax v : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hj)
    have : (|j| : ℝ) ≤ (vMax v : ℝ) := by exact_mod_cast hj_abs
    simpa [Int.cast_abs] using this
  have hbd : ∀ x : ℝ, ‖trigSum Ωk Ak (x : ℂ)‖ ≤ 1 := fun x ↦ by
    rw [← hslice x, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (torusFeasibleFractionRaw_mem_Icc β γ C v _).1]
    exact (torusFeasibleFractionRaw_mem_Icc β γ C v _).2
  have hd := bernstein_deriv_bound (Nat.cast_nonneg (vMax v)) hexp hbd t
  rw [deriv_trigSum] at hd
  exact (Complex.abs_re_le_norm _).trans (by simpa using hd)

private lemma torus_coord_lipschitz {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (θ : Fin p → ℝ) (k : Fin p) (s t : ℝ) :
    |torusFeasibleFractionRaw β γ C v (Function.update θ k t) -
        torusFeasibleFractionRaw β γ C v (Function.update θ k s)| ≤
      (vMax v : ℝ) * |t - s| := by
  let Ωk : Finset ℝ := (Finset.Icc (-(vMax v : ℤ)) (vMax v : ℤ)).image (Int.cast : ℤ → ℝ)
  let Ak : ℝ → ℂ := fun ω ↦
    ∑ m ∈ (latticeBox p (vMax v)).filter (fun m ↦ (m k : ℝ) = ω),
      latticeCoeff β γ C v m *
        ∏ j ∈ Finset.univ.erase k, Complex.exp (-I * (m j : ℂ) * (θ j : ℂ))
  have hdiff : ∀ x : ℝ,
      DifferentiableAt ℝ
        (fun u : ℝ ↦ torusFeasibleFractionRaw β γ C v (Function.update θ k u)) x := by
    intro x
    have hfun : (fun u : ℝ ↦ torusFeasibleFractionRaw β γ C v (Function.update θ k u)) =
        fun u : ℝ ↦ (trigSum Ωk Ak u).re := by
      ext u
      rw [← torus_slice_eq_trigSum β γ C v θ k u, Complex.ofReal_re]
    rw [hfun]
    exact (hasDerivAt_re_trigSum Ωk Ak x).differentiableAt
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun u : ℝ ↦ torusFeasibleFractionRaw β γ C v (Function.update θ k u))
    (s := Set.univ) (C := (vMax v : ℝ))
    (fun x _ ↦ hdiff x)
    (fun x _ ↦ by simpa [Real.norm_eq_abs] using torus_coord_deriv_bound β γ C v θ k x)
    convex_univ (Set.mem_univ s) (Set.mem_univ t)
  simpa [Real.norm_eq_abs] using h

private lemma exists_closest_twoPiInt (x : ℝ) :
    ∃ m : ℤ, |x - 2 * Real.pi * (m : ℝ)| = Metric.infDist x twoPiIntSet := by
  let m₀ : ℤ := round (x / (2 * Real.pi))
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hm₀_half : |x / (2 * Real.pi) - (m₀ : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have hm₀_pi : |x - 2 * Real.pi * (m₀ : ℝ)| ≤ Real.pi := by
    calc |x - 2 * Real.pi * (m₀ : ℝ)|
        = |(2 * Real.pi) * (x / (2 * Real.pi) - (m₀ : ℝ))| := by
          congr 1; field_simp [h2pi.ne']
      _ = (2 * Real.pi) * |x / (2 * Real.pi) - (m₀ : ℝ)| := by
          rw [abs_mul, abs_of_pos h2pi]
      _ ≤ (2 * Real.pi) * (1 / 2) := by gcongr
      _ = Real.pi := by ring
  have hmin : ∀ m : ℤ, |x - 2 * Real.pi * (m₀ : ℝ)| ≤ |x - 2 * Real.pi * (m : ℝ)| := by
    intro m
    by_cases heq : m = m₀
    · rw [heq]
    · have hdiff_int : (1 : ℤ) ≤ |m - m₀| := by
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
      have hdiff_real : (1 : ℝ) ≤ |(m : ℝ) - (m₀ : ℝ)| := by
        have : ((1 : ℤ) : ℝ) ≤ (|m - m₀| : ℝ) := by exact_mod_cast hdiff_int
        simpa [Int.cast_abs] using this
      have hsep : 2 * Real.pi ≤ |2 * Real.pi * (m : ℝ) - 2 * Real.pi * (m₀ : ℝ)| := by
        have hfac : 2 * Real.pi * (m : ℝ) - 2 * Real.pi * (m₀ : ℝ) =
            2 * Real.pi * ((m : ℝ) - (m₀ : ℝ)) := by ring
        rw [hfac, abs_mul, abs_of_pos h2pi]
        nlinarith
      have htri : |2 * Real.pi * (m : ℝ) - 2 * Real.pi * (m₀ : ℝ)| ≤
          |x - 2 * Real.pi * (m₀ : ℝ)| + |x - 2 * Real.pi * (m : ℝ)| := by
        calc |2 * Real.pi * (m : ℝ) - 2 * Real.pi * (m₀ : ℝ)|
            = |(x - 2 * Real.pi * (m₀ : ℝ)) - (x - 2 * Real.pi * (m : ℝ))| := by
              congr 1; ring
          _ ≤ |x - 2 * Real.pi * (m₀ : ℝ)| + |x - 2 * Real.pi * (m : ℝ)| := abs_sub _ _
      linarith
  refine ⟨m₀, le_antisymm ?_ ?_⟩
  · have : Nonempty ↑twoPiIntSet := ⟨⟨0, 0, by simp⟩⟩
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun ⟨y, m, hm⟩ ↦ ?_
    dsimp only
    rw [← hm, Real.dist_eq]
    exact hmin m
  · have hmem : 2 * Real.pi * (m₀ : ℝ) ∈ twoPiIntSet := ⟨m₀, rfl⟩
    simpa [Real.dist_eq] using Metric.infDist_le_dist_of_mem (x := x) hmem

private lemma torus_lipschitz_l1 {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (θ δ : Fin p → ℝ) :
    |torusFeasibleFractionRaw β γ C v (fun k ↦ θ k + δ k) -
        torusFeasibleFractionRaw β γ C v θ| ≤
      (vMax v : ℝ) * ∑ k : Fin p, |δ k| := by
  let step : ℕ → Fin p → ℝ := fun j k ↦ if k.1 < j then θ k + δ k else θ k
  have hstep_bound : ∀ j : ℕ, j ≤ p →
      |torusFeasibleFractionRaw β γ C v (step j) -
          torusFeasibleFractionRaw β γ C v (step 0)| ≤
        (vMax v : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ k.1 < j), |δ k| := by
    intro j hj
    induction j with
    | zero => simp [step]
    | succ j ih =>
      have hj_lt : j < p := Nat.lt_of_succ_le hj
      let k₀ : Fin p := ⟨j, hj_lt⟩
      have hupd : step (j + 1) = Function.update (step j) k₀ (θ k₀ + δ k₀) := by
        ext k
        by_cases hk : k = k₀
        · subst hk
          simp [step, k₀]
        · rw [Function.update_of_ne hk]
          have hne : k.1 ≠ j := fun h ↦ hk (Fin.ext h)
          have hiff : k.1 < j + 1 ↔ k.1 < j := by omega
          simp [step, hiff]
      have hstepj_k₀ : step j k₀ = θ k₀ := by simp [step, k₀]
      have hcoord : |torusFeasibleFractionRaw β γ C v (step (j + 1)) -
          torusFeasibleFractionRaw β γ C v (step j)| ≤ (vMax v : ℝ) * |δ k₀| := by
        have h1 := torus_coord_lipschitz β γ C v (step j) k₀ (θ k₀) (θ k₀ + δ k₀)
        have hself : Function.update (step j) k₀ (θ k₀) = step j := by
          rw [← hstepj_k₀, Function.update_eq_self]
        rw [← hupd, hself] at h1
        simpa [add_sub_cancel_left] using h1
      have hfilt : Finset.univ.filter (fun k : Fin p ↦ k.1 < j + 1) =
          insert k₀ (Finset.univ.filter (fun k : Fin p ↦ k.1 < j)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, k₀]
        omega
      have hk₀_not : k₀ ∉ Finset.univ.filter (fun k : Fin p ↦ k.1 < j) := by
        simp [k₀]
      rw [hfilt, Finset.sum_insert hk₀_not, mul_add]
      calc |torusFeasibleFractionRaw β γ C v (step (j + 1)) -
              torusFeasibleFractionRaw β γ C v (step 0)|
          = |(torusFeasibleFractionRaw β γ C v (step (j + 1)) -
                torusFeasibleFractionRaw β γ C v (step j)) +
              (torusFeasibleFractionRaw β γ C v (step j) -
                torusFeasibleFractionRaw β γ C v (step 0))| := by
            congr 1; ring
        _ ≤ |torusFeasibleFractionRaw β γ C v (step (j + 1)) -
                torusFeasibleFractionRaw β γ C v (step j)| +
              |torusFeasibleFractionRaw β γ C v (step j) -
                torusFeasibleFractionRaw β γ C v (step 0)| := abs_add_le _ _
        _ ≤ (vMax v : ℝ) * |δ k₀| +
              (vMax v : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ k.1 < j), |δ k| :=
            add_le_add hcoord (ih (Nat.le_of_succ_le hj))
  have hstep_p : step p = fun k ↦ θ k + δ k := by
    ext k; simp [step, k.2]
  have hstep_0 : step 0 = θ := by
    ext k; simp [step]
  have hfilt_p : Finset.univ.filter (fun k : Fin p ↦ k.1 < p) = Finset.univ := by
    ext k; simp
  simpa [hstep_p, hstep_0, hfilt_p] using hstep_bound p le_rfl

/-- **Corollary 2(ii) (`cor:revivals`, `eq:partialrevival`, Partial revivals)**: If
`γ_k Δ ∈ 2πℤ` for every `k ∈ S`, then
`|F(λ₀ + Δ) - F(λ₀)| ≤ v_max * ∑_{k ∉ S} dist(γ_k Δ, 2πℤ)`. -/
theorem partial_revival {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ) (v : Bitstring n → ℕ)
    (S : Finset (Fin p)) {Δ : ℝ}
    (hS : ∀ k ∈ S, ∃ m : ℤ, γ k * Δ = 2 * Real.pi * (m : ℝ)) (lam₀ : ℝ) :
    |feasibleFraction β γ C v (lam₀ + Δ) - feasibleFraction β γ C v lam₀| ≤
      (vMax v : ℝ) * ∑ k ∈ Sᶜ, Metric.infDist (γ k * Δ) twoPiIntSet := by
  classical
  choose m hm using fun k : Fin p ↦ exists_closest_twoPiInt (γ k * Δ)
  let δ : Fin p → ℝ := fun k ↦ γ k * Δ - 2 * Real.pi * (m k : ℝ)
  have hshift : feasibleFraction β γ C v (lam₀ + Δ) =
      torusFeasibleFractionRaw β γ C v (fun k ↦ γ k * lam₀ + δ k) := by
    rw [(torus_representation β γ C v).2.2 (lam₀ + Δ), ← torusFeasibleFraction_coe]
    congr 1
    ext k
    have heq : γ k * (lam₀ + Δ) = (γ k * lam₀ + δ k) + 2 * Real.pi * (m k : ℝ) := by
      dsimp only [δ]; ring
    rw [heq, addCircle_coe_add_twoPi_mul_int]
  rw [hshift, feasibleFraction_eq_torusFeasibleFractionRaw]
  have hlip := torus_lipschitz_l1 β γ C v (fun k ↦ γ k * lam₀) δ
  have hsum : ∑ k : Fin p, |δ k| = ∑ k ∈ Sᶜ, Metric.infDist (γ k * Δ) twoPiIntSet := by
    rw [← Finset.sum_add_sum_compl S]
    have hS0 : ∑ k ∈ S, |δ k| = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [hm k]
      obtain ⟨r, hr⟩ := hS k hk
      exact Metric.infDist_zero_of_mem ⟨r, hr.symm⟩
    rw [hS0, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ hm k
  rwa [hsum] at hlip

/-- Dominant-layer near-revival specialization (Corollary 2 prose, `main.tex:597-599`): stepping by
`Δ = 2π j / γ_{k₀}` gives `|F(λ₀ + Δ) - F(λ₀)| ≤ v_max * ∑_{k ≠ k₀} dist(γ_k Δ, 2πℤ)`. -/
theorem dominant_layer_near_revival {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (k₀ : Fin p) (hk₀ : γ k₀ ≠ 0) (j : ℤ) (lam₀ : ℝ) :
    |feasibleFraction β γ C v (lam₀ + 2 * Real.pi * (j : ℝ) / γ k₀) -
        feasibleFraction β γ C v lam₀| ≤
      (vMax v : ℝ) *
        ∑ k ∈ ({k₀} : Finset (Fin p))ᶜ,
          Metric.infDist (γ k * (2 * Real.pi * (j : ℝ) / γ k₀)) twoPiIntSet := by
  refine partial_revival β γ C v {k₀} (fun k hk ↦ ?_) lam₀
  rw [Finset.mem_singleton] at hk
  subst hk
  exact ⟨j, by field_simp [hk₀]⟩

/-! ### Section 3.5: Corollary 3 (Instance-size scaling and one-hot formulas) -/

/-- **Corollary 3 (`cor:vmax`, one-hot width bound)**: For one-hot constraint groups `G`,
`v_max = ∑_j C(|G_j|, 2)` and the minimum-width guarantee shrinks inversely in
`∑_j C(|G_j|, 2)`. -/
theorem width_bound_oneHot {n r p : ℕ} (G : Fin r → Finset (Fin n))
    (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    {lam Δ δ : ℝ} (hB : 0 < (∑ j : Fin r, ((G j).card.choose 2 : ℝ)) * ∑ k : Fin p, |γ k|)
    (hdrop : δ ≤ |feasibleFraction β γ C (oneHotViolation G) (lam + Δ) -
      feasibleFraction β γ C (oneHotViolation G) lam|) :
    δ / ((∑ j : Fin r, ((G j).card.choose 2 : ℝ)) * ∑ k : Fin p, |γ k|) ≤ |Δ| := by
  have hbudget : phaseBudget γ (oneHotViolation G) =
      (∑ j : Fin r, ((G j).card.choose 2 : ℝ)) * ∑ k : Fin p, |γ k| := by
    unfold phaseBudget
    rw [vMax_oneHotViolation G]
    push_cast
    rfl
  rw [← hbudget] at hB ⊢
  exact resonance_width_lower_bound β γ C (oneHotViolation G) hB hdrop

/-- **Corollary 3 (`cor:vmax`, one-hot partial-revival bound)**: For one-hot constraint groups `G`,
the partial-revival error scales linearly in `∑_j C(|G_j|, 2)`. -/
theorem partial_revival_oneHot {n r p : ℕ} (G : Fin r → Finset (Fin n))
    (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (S : Finset (Fin p)) {Δ : ℝ}
    (hS : ∀ k ∈ S, ∃ m : ℤ, γ k * Δ = 2 * Real.pi * (m : ℝ)) (lam₀ : ℝ) :
    |feasibleFraction β γ C (oneHotViolation G) (lam₀ + Δ) -
        feasibleFraction β γ C (oneHotViolation G) lam₀| ≤
      (∑ j : Fin r, ((G j).card.choose 2 : ℝ)) *
        ∑ k ∈ Sᶜ, Metric.infDist (γ k * Δ) twoPiIntSet := by
  have h := partial_revival β γ C (oneHotViolation G) S hS lam₀
  rw [vMax_oneHotViolation G] at h
  simpa using h

/-- Adding an extra constraint group `H` with `|H| ≥ 2` strictly increases `v_max`
for one-hot penalties (Corollary 3, `main.tex:633`). -/
theorem vMax_oneHot_strict_mono_add_group {n r : ℕ} (G : Fin r → Finset (Fin n))
    (H : Finset (Fin n)) (hHcard : 2 ≤ H.card) :
    vMax (oneHotViolation G) < vMax (oneHotViolation (Fin.snoc G H)) := by
  rw [vMax_oneHotViolation G, vMax_oneHotViolation _, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hpos : 0 < H.card.choose 2 := Nat.choose_pos hHcard
  omega

/-- Uniform-sampling feasible fraction for pairwise-disjoint one-hot constraint groups
(`main.tex:908`): `|ℱ| / 2^n = ∏_j (|G_j| + 1) / 2^{|G_j|}`. -/
theorem card_feasibleSet_oneHot_div_pow {n r : ℕ} (G : Fin r → Finset (Fin n))
    (hdisj : Pairwise (Disjoint on G)) :
    ((feasibleSet (oneHotViolation G)).card : ℝ) / (2 ^ n : ℝ) =
      ∏ j : Fin r, (((G j).card + 1 : ℝ) / (2 ^ (G j).card : ℝ)) := by
  rw [card_feasibleSet_oneHotViolation G hdisj]
  have hcard_union : (Finset.univ.biUnion G).card = ∑ j : Fin r, (G j).card :=
    Finset.card_biUnion fun i _ j _ hij ↦ hdisj hij
  have hcard_compl : (Finset.univ \ Finset.univ.biUnion G).card + ∑ j : Fin r, (G j).card = n := by
    rw [← hcard_union, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hsub : n - ∑ j : Fin r, (G j).card = (Finset.univ \ Finset.univ.biUnion G).card := by omega
  have hpow : (2 : ℝ) ^ n =
      (2 : ℝ) ^ (Finset.univ \ Finset.univ.biUnion G).card *
        ∏ j : Fin r, (2 : ℝ) ^ (G j).card := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add, hcard_compl]
  rw [hsub, hpow, Finset.prod_div_distrib]
  push_cast
  have hrem_ne : (2 : ℝ) ^ (Finset.univ \ Finset.univ.biUnion G).card ≠ 0 := by positivity
  have hprod_ne : (∏ j : Fin r, (2 : ℝ) ^ (G j).card) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  field_simp [hrem_ne, hprod_ne]

/-! ### Section 3.5: Corollary 4 (Limits and training-independence) & Section 2.3 remarks -/

/-- `|+⟩^{⊗ n}` is an eigenstate of the transverse-field mixer `M(β)` with eigenvalue
`exp(-i n β)` (`main.tex:651-652`). -/
theorem mixer_apply_plusState (n : ℕ) (β : ℝ) :
    applyMatrix (mixer n β) (plusState n) =
      Complex.exp (-I * (n : ℂ) * (β : ℂ)) • plusState n := by
  ext x
  rw [applyMatrix_ofLp, PiLp.smul_apply, smul_eq_mul, plusState_ofLp]
  simp_rw [plusState_ofLp, ← Finset.sum_mul]
  congr 1
  have hterm : ∀ y : Bitstring n,
      mixer n β x y =
        ∏ i : Fin n, if x i = y i then Complex.cos (β : ℂ) else -I * Complex.sin (β : ℂ) := by
    intro y
    rw [mixer_apply, hammingDist_comm]
    let d : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ y i
    have hd_card : d.card = hammingDist x y := rfl
    have hc_card : dᶜ.card = n - hammingDist x y := by
      have := Finset.card_compl d
      simpa [Fintype.card_fin, hd_card] using this
    rw [← Finset.prod_mul_prod_compl d]
    have hp1 : ∏ i ∈ d, (if x i = y i then Complex.cos (β : ℂ) else -I * Complex.sin (β : ℂ)) =
        (-I * Complex.sin (β : ℂ)) ^ hammingDist x y := by
      rw [← hd_card, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : x i ≠ y i := (Finset.mem_filter.mp hi).2
      simp [hne]
    have hp2 : ∏ i ∈ dᶜ, (if x i = y i then Complex.cos (β : ℂ) else -I * Complex.sin (β : ℂ)) =
        (Complex.cos (β : ℂ)) ^ (n - hammingDist x y) := by
      rw [← hc_card, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have heq : x i = y i := by
        simpa [d, Finset.mem_compl, Finset.mem_filter] using hi
      simp [heq]
    rw [hp1, hp2, mul_comm]
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun i b ↦ if x i = b then Complex.cos (β : ℂ) else -I * Complex.sin (β : ℂ))]
  have hfactor : ∀ i : Fin n,
      ∑ b : Bool, (if x i = b then Complex.cos (β : ℂ) else -I * Complex.sin (β : ℂ)) =
        Complex.exp (-I * (β : ℂ)) := by
    intro i
    have h := Complex.exp_mul_I (-(β : ℂ))
    simp only [Complex.cos_neg, Complex.sin_neg] at h
    have harg : -(β : ℂ) * I = -I * (β : ℂ) := by ring
    rw [harg] at h
    cases hxi : x i
    · simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
      rw [h]; ring
    · simp only [Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte]
      rw [h]; ring
  simp_rw [hfactor]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma applyMatrix_smul {n : ℕ} (M : Matrix (Bitstring n) (Bitstring n) ℂ) (c : ℂ)
    (ψ : EuclideanSpace ℂ (Bitstring n)) :
    applyMatrix M (c • ψ) = c • applyMatrix M ψ := by
  ext x
  simp only [applyMatrix_ofLp, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ by ring

private lemma phaseSeparator_zero {n : ℕ} (H : Bitstring n → ℝ) :
    phaseSeparator 0 H = (1 : Matrix (Bitstring n) (Bitstring n) ℂ) := by
  rw [phaseSeparator_eq_diagonal]
  ext x y
  simp [Matrix.diagonal_apply, Matrix.one_apply]

private lemma applyMatrix_one {n : ℕ} (ψ : EuclideanSpace ℂ (Bitstring n)) :
    applyMatrix (1 : Matrix (Bitstring n) (Bitstring n) ℂ) ψ = ψ := by
  ext x
  simp [applyMatrix_ofLp, Matrix.one_apply]

/-- At `γ = 0`, the prepared QAOA state equals `|+⟩^{⊗ n}` up to the global phase
`exp(-i n ∑_k β_k)` (`main.tex:650-653`). -/
theorem qaoaState_gamma_zero {n : ℕ} :
    ∀ (p : ℕ) (β : Fin p → ℝ) (C : Bitstring n → ℝ) (v : Bitstring n → ℕ) (lam : ℝ),
      qaoaState β (0 : Fin p → ℝ) C v lam =
        Complex.exp (-I * (n : ℂ) * ∑ k : Fin p, (β k : ℂ)) • plusState n
  | 0, β, C, v, lam => by
    rw [qaoaState_zero]
    simp
  | p + 1, β, C, v, lam => by
    rw [qaoaState_succ]
    have hzero : (fun k : Fin p ↦ (0 : Fin (p + 1) → ℝ) k.castSucc) = (0 : Fin p → ℝ) := rfl
    rw [hzero, qaoaState_gamma_zero p (fun k ↦ β k.castSucc) C v lam]
    simp only [Pi.zero_apply, phaseSeparator_zero, applyMatrix_one, applyMatrix_smul,
      mixer_apply_plusState, smul_smul, ← Complex.exp_add, Fin.sum_univ_castSucc]
    congr 2
    ring

/-- **Corollary 4 (`cor:limits`, `γ = 0` uniform limit)**: At `γ = 0`, the feasible fraction is
identically the uniform-sampling baseline `|ℱ| / 2^n`, independent of `λ` and `β`. -/
theorem feasibleFraction_gamma_zero {n p : ℕ} (β : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) :
    feasibleFraction β (0 : Fin p → ℝ) C v lam = ((feasibleSet v).card : ℝ) / (2 ^ n : ℝ) := by
  rw [feasibleFraction_eq_measureProb, qaoaState_gamma_zero, Cslib.Quantum.measureProb_smul]
  have hnorm : ‖Complex.exp (-I * (n : ℂ) * ∑ k : Fin p, (β k : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-I * (n : ℂ) * ∑ k : Fin p, (β k : ℂ)).re = 0 := by
      have hcast : (∑ k : Fin p, (β k : ℂ)) = ((∑ k : Fin p, β k : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]
      simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  rw [hnorm, one_pow, one_mul]
  unfold Cslib.Quantum.measureProb
  simp only [plusState_ofLp, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n),
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Adding a constant `c` to the objective `C` changes `|ψ(λ)⟩` only by a global phase and leaves
`F(λ)` unchanged (`main.tex:157-159`). -/
theorem feasibleFraction_add_const_objective {n p : ℕ} (β γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (c lam : ℝ) :
    feasibleFraction β γ (fun x ↦ C x + c) v lam = feasibleFraction β γ C v lam := by
  have hstate : ∀ (q : ℕ) (β' γ' : Fin q → ℝ),
      qaoaState β' γ' (fun x ↦ C x + c) v lam =
        Complex.exp (-I * (c : ℂ) * ∑ k : Fin q, (γ' k : ℂ)) • qaoaState β' γ' C v lam := by
    intro q
    induction q with
    | zero =>
      intro β' γ'
      simp [qaoaState_zero]
    | succ q ih =>
      intro β' γ'
      rw [qaoaState_succ, qaoaState_succ, ih]
      have hps : ∀ ψ : EuclideanSpace ℂ (Bitstring n),
          applyMatrix (phaseSeparator (γ' (Fin.last q)) (penalizedCost (fun x ↦ C x + c) v lam)) ψ =
            Complex.exp (-I * (γ' (Fin.last q) : ℂ) * (c : ℂ)) •
              applyMatrix (phaseSeparator (γ' (Fin.last q)) (penalizedCost C v lam)) ψ := by
        intro ψ
        ext x
        simp only [applyMatrix_ofLp, phaseSeparator_eq_diagonal, Matrix.diagonal_apply, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
          penalizedCost_apply]
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [applyMatrix_smul, hps, applyMatrix_smul, applyMatrix_smul, smul_smul, ← Complex.exp_add,
        Fin.sum_univ_castSucc]
      congr 2
      ring
  rw [feasibleFraction_eq_measureProb, feasibleFraction_eq_measureProb, hstate p β γ,
    Cslib.Quantum.measureProb_smul]
  have hnorm : ‖Complex.exp (-I * (c : ℂ) * ∑ k : Fin p, (γ k : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-I * (c : ℂ) * ∑ k : Fin p, (γ k : ℂ)).re = 0 := by
      have hcast : (∑ k : Fin p, (γ k : ℂ)) = ((∑ k : Fin p, γ k : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]
      simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  rw [hnorm, one_pow, one_mul]

/-- At `β = 0`, every mixer is the identity so only diagonal phases act on `|+⟩^{⊗ n}` and
`F(λ) = |ℱ| / 2^n` identically. -/
theorem feasibleFraction_beta_zero {n p : ℕ} (γ : Fin p → ℝ) (C : Bitstring n → ℝ)
    (v : Bitstring n → ℕ) (lam : ℝ) :
    feasibleFraction (0 : Fin p → ℝ) γ C v lam = ((feasibleSet v).card : ℝ) / (2 ^ n : ℝ) := by
  have hmixer0 : mixer n 0 = (1 : Matrix (Bitstring n) (Bitstring n) ℂ) := by
    ext x y
    rw [mixer_apply, Complex.ofReal_zero, Complex.cos_zero, Complex.sin_zero]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hpos : 0 < hammingDist y x := hammingDist_pos.mpr (Ne.symm hxy)
      simp [hxy, zero_pow hpos.ne']
  have hamp : ∀ (q : ℕ) (γ' : Fin q → ℝ) (x : Bitstring n),
      ‖(qaoaState (0 : Fin q → ℝ) γ' C v lam).ofLp x‖ = (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
    intro q
    induction q with
    | zero =>
      intro γ' x
      rw [qaoaState_zero, plusState_ofLp, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    | succ q ih =>
      intro γ' x
      rw [qaoaState_succ]
      have hzero : (fun k : Fin q ↦ (0 : Fin (q + 1) → ℝ) k.castSucc) = (0 : Fin q → ℝ) := rfl
      rw [hzero, Pi.zero_apply, hmixer0, applyMatrix_one, applyMatrix_ofLp,
        phaseSeparator_eq_diagonal]
      simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, norm_mul]
      have hunit : ‖Complex.exp (-I * (γ' (Fin.last q) : ℂ) *
          (penalizedCost C v lam x : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        simp [Complex.mul_re]
      rw [hunit, one_mul]
      exact ih (fun k ↦ γ' k.castSucc) x
  rw [feasibleFraction_eq_sum]
  simp_rw [hamp p γ, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
  simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-! ### Non-degenerate joint non-vacuity witnesses -/

/-- Concrete 2-qubit one-hot family with one group `{0, 1}` (`v_max = 1`, `|ℱ| = 3`). -/
def witnessOneHotGroup : Fin 1 → Finset (Fin 2) := fun _ ↦ Finset.univ

/-- Concrete 2-qubit depth-1 witness demonstrating joint non-vacuity of `vMax_oneHotViolation`,
`coeff_structure_lattice` (injective frequency lattice), `resonance_width_lower_bound_of_pos_drop`
(strictly positive drop `|F(π) - F(0)| = 1/4` with `phaseBudget = 1 > 0`), and
`peakCurvature_mem_Icc` / `resonance_local_quadratic_bound` (non-constant local peak `lamStar`). -/
theorem witness_depth1_nonvacuous :
    let v := oneHotViolation witnessOneHotGroup
    let β : Fin 1 → ℝ := fun _ ↦ Real.pi / 4
    let γ : Fin 1 → ℝ := fun _ ↦ 1
    let C : Bitstring 2 → ℝ := fun _ ↦ 0
    Pairwise (Disjoint on witnessOneHotGroup) ∧
    vMax v = 1 ∧
    (feasibleSet v).card = 3 ∧
    phaseBudget γ v = 1 ∧
    Set.InjOn (fun m : Fin 1 → ℤ ↦ ∑ k : Fin 1, γ k * (m k : ℝ))
      (latticeBox 1 (vMax v) : Set (Fin 1 → ℤ)) ∧
    feasibleFraction β γ C v 0 = 3 / 4 ∧
    feasibleFraction β γ C v Real.pi = 1 / 2 ∧
    ∃ lamStar : ℝ, IsLocalMax (feasibleFraction β γ C v) lamStar := by
  intro v β γ C
  have hdisj : Pairwise (Disjoint on witnessOneHotGroup) := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  have hvmax : vMax v = 1 := by
    rw [vMax_oneHotViolation witnessOneHotGroup]
    simp [witnessOneHotGroup]
  have hcard : (feasibleSet v).card = 3 := by
    rw [card_feasibleSet_oneHotViolation witnessOneHotGroup hdisj]
    simp [witnessOneHotGroup]
  have hbudget : phaseBudget γ v = 1 := by
    simp [phaseBudget, hvmax, γ]
  have hinj : Set.InjOn (fun m : Fin 1 → ℤ ↦ ∑ k : Fin 1, γ k * (m k : ℝ))
      (latticeBox 1 (vMax v) : Set (Fin 1 → ℤ)) := by
    intro m₁ _ m₂ _ heq
    ext k
    fin_cases k
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, γ, one_mul] at heq
    exact_mod_cast heq
  -- Explicit evaluation of `F(0) = 3/4` and `F(π) = 1/2`
  have hF0 : feasibleFraction β γ C v 0 = 3 / 4 := by
    have hst : qaoaState β γ C v 0 =
        Complex.exp (-I * (2 : ℂ) * (Real.pi / 4 : ℂ)) • plusState 2 := by
      rw [qaoaState_succ, qaoaState_zero]
      have hpen : penalizedCost C v 0 = fun _ ↦ 0 := by
        ext x; simp [penalizedCost_apply, C]
      rw [hpen]
      have hps : phaseSeparator (γ (Fin.last 0)) (fun _ : Bitstring 2 ↦ (0 : ℝ)) = 1 := by
        rw [phaseSeparator_eq_diagonal]
        ext x y; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [hps, applyMatrix_one]
      simpa [β] using mixer_apply_plusState 2 (Real.pi / 4)
    rw [feasibleFraction_eq_measureProb, hst, Cslib.Quantum.measureProb_smul]
    have hnorm : ‖Complex.exp (-I * (2 : ℂ) * (Real.pi / 4 : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    rw [hnorm, one_pow, one_mul]
    unfold Cslib.Quantum.measureProb
    simp only [plusState_ofLp, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 2),
      Finset.sum_const, nsmul_eq_mul, hcard]
    norm_num
  have hFpi : feasibleFraction β γ C v Real.pi = 1 / 2 := by
    -- Only `allTrue := fun _ ↦ true` is infeasible (`v allTrue = 1`), so `F(π) = 1 - |⟨11|ψ(π)⟩|²`
    let allTrue : Bitstring 2 := fun _ ↦ true
    have hall_not : allTrue ∉ feasibleSet v := by
      rw [mem_feasibleSet]
      have hv_all : v allTrue = 1 := by
        change oneHotViolation witnessOneHotGroup allTrue = 1
        rw [oneHotViolation_eq_sum_choose]
        simp [witnessOneHotGroup, allTrue]
      omega
    have hcompl_eq : (feasibleSet v)ᶜ = {allTrue} := by
      have hsub : {allTrue} ⊆ (feasibleSet v)ᶜ :=
        Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hall_not)
      have hcard_c : (feasibleSet v)ᶜ.card = 1 := by
        have := Finset.card_compl (feasibleSet v)
        rw [hcard] at this
        simpa using this
      exact (Finset.eq_of_subset_of_card_le hsub (by simp [hcard_c])).symm
    have hsum_univ : Cslib.Quantum.measureProb (qaoaState β γ C v Real.pi) (feasibleSet v) +
        Cslib.Quantum.measureProb (qaoaState β γ C v Real.pi) (feasibleSet v)ᶜ = 1 := by
      have hadd : Cslib.Quantum.measureProb (qaoaState β γ C v Real.pi) (feasibleSet v) +
          Cslib.Quantum.measureProb (qaoaState β γ C v Real.pi) (feasibleSet v)ᶜ =
          Cslib.Quantum.measureProb (qaoaState β γ C v Real.pi) Finset.univ := by
        unfold Cslib.Quantum.measureProb
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      rw [hadd, Cslib.Quantum.measureProb_univ, norm_qaoaState, one_pow]
    have hFpi_eq : feasibleFraction β γ C v Real.pi =
        1 - ‖(qaoaState β γ C v Real.pi).ofLp allTrue‖ ^ 2 := by
      rw [feasibleFraction_eq_measureProb]
      rw [hcompl_eq] at hsum_univ
      unfold Cslib.Quantum.measureProb at hsum_univ
      simp only [Finset.sum_singleton] at hsum_univ
      unfold Cslib.Quantum.measureProb
      linarith
    rw [hFpi_eq]
    -- Compute `⟨11|ψ(π)⟩ = (-1 - I) / 2`
    have hamp : (qaoaState β γ C v Real.pi).ofLp allTrue = (-1 - I) / 2 := by
      rw [qaoaState_succ, qaoaState_zero, applyMatrix_ofLp]
      have hph : ∀ x : Bitstring 2,
          (applyMatrix (phaseSeparator (γ (Fin.last 0)) (penalizedCost C v Real.pi))
            (plusState 2)).ofLp x =
            (if x = allTrue then (-1 : ℂ) else 1) * (2 : ℂ)⁻¹ := by
        intro x
        rw [applyMatrix_ofLp, phaseSeparator_eq_diagonal]
        simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, plusState_ofLp, penalizedCost_apply, γ, C, zero_add, one_mul]
        have hsq : Real.sqrt ((2 : ℝ) ^ 2) = 2 := Real.sqrt_sq (by norm_num)
        rw [hsq]
        by_cases hx : x = allTrue
        · subst hx
          have hv1 : v allTrue = 1 := by
            change oneHotViolation witnessOneHotGroup allTrue = 1
            rw [oneHotViolation_eq_sum_choose]; simp [witnessOneHotGroup, allTrue]
          simp only [↓reduceIte, hv1, Nat.cast_one, mul_one, Complex.ofReal_ofNat,
            Complex.ofReal_one]
          congr 1
          have harg : -I * (Real.pi : ℂ) = -(Real.pi * I) := by ring
          rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
          norm_num
        · have hx_mem : x ∈ feasibleSet v := by
            by_contra hnot
            have : x ∈ (feasibleSet v)ᶜ := Finset.mem_compl.mpr hnot
            rw [hcompl_eq, Finset.mem_singleton] at this
            exact hx this
          have hv0 : v x = 0 := mem_feasibleSet.mp hx_mem
          simp [hx, hv0]
      simp_rw [hph, mixer_apply]
      have hcos : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) / 2 := by
        rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
        push_cast; rfl
      have hsin : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) / 2 := by
        rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
        push_cast; rfl
      have hsum_all : ∑ x : Bitstring 2,
          (Complex.cos ((Real.pi / 4 : ℝ) : ℂ)) ^ (2 - hammingDist x allTrue) *
            (-I * Complex.sin ((Real.pi / 4 : ℝ) : ℂ)) ^ hammingDist x allTrue *
            ((if x = allTrue then (-1 : ℂ) else 1) * (2 : ℂ)⁻¹) =
          (-1 - I) / 2 := by
        let f : Bitstring 2 → ℂ := fun x ↦
          (Complex.cos ((Real.pi / 4 : ℝ) : ℂ)) ^ (2 - hammingDist x allTrue) *
            (-I * Complex.sin ((Real.pi / 4 : ℝ) : ℂ)) ^ hammingDist x allTrue *
            ((if x = allTrue then (-1 : ℂ) else 1) * (2 : ℂ)⁻¹)
        change ∑ x : Bitstring 2, f x = (-1 - I) / 2
        let b00 : Bitstring 2 := ![false, false]
        let b01 : Bitstring 2 := ![false, true]
        let b10 : Bitstring 2 := ![true, false]
        let b11 : Bitstring 2 := allTrue
        have huniv : (Finset.univ : Finset (Bitstring 2)) = {b00, b01, b10, b11} := by
          ext x
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          cases hx0 : x 0 <;> cases hx1 : x 1
          · left; ext i; fin_cases i <;> simp [b00, hx0, hx1]
          · right; left; ext i; fin_cases i <;> simp [b01, hx0, hx1]
          · right; right; left; ext i; fin_cases i <;> simp [b10, hx0, hx1]
          · right; right; right; ext i; fin_cases i <;> simp [b11, allTrue, hx0, hx1]
        have hne01 : b00 ≠ b01 := by intro h; have := congr_fun h 1; simp [b00, b01] at this
        have hne02 : b00 ≠ b10 := by intro h; have := congr_fun h 0; simp [b00, b10] at this
        have hne03 : b00 ≠ allTrue := by intro h; have := congr_fun h 0; simp [b00, allTrue] at this
        have hne12 : b01 ≠ b10 := by intro h; have := congr_fun h 0; simp [b01, b10] at this
        have hne13 : b01 ≠ allTrue := by intro h; have := congr_fun h 0; simp [b01, allTrue] at this
        have hne23 : b10 ≠ allTrue := by intro h; have := congr_fun h 1; simp [b10, allTrue] at this
        rw [huniv, Finset.sum_insert (by simp [hne01, hne02, hne03, b11]),
          Finset.sum_insert (by simp [hne12, hne13, b11]),
          Finset.sum_insert (by simp [hne23, b11]), Finset.sum_singleton]
        have hd00 : hammingDist b00 allTrue = 2 := by
          rw [hammingDist]; decide
        have hd01 : hammingDist b01 allTrue = 1 := by
          rw [hammingDist]; decide
        have hd10 : hammingDist b10 allTrue = 1 := by
          rw [hammingDist]; decide
        have hd11 : hammingDist b11 allTrue = 0 := hammingDist_self _
        have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        simp only [f, hd00, hd01, hd10, hd11, hne03, hne13, hne23, b11, ↓reduceIte, hcos, hsin,
          pow_zero, pow_one, mul_pow, neg_sq, Complex.I_sq]
        linear_combination (-(1 + I) / 4) * hsq2
      simpa [β] using hsum_all
    rw [hamp]
    have hnorm_sq : ‖((-1 - I) / 2 : ℂ)‖ ^ 2 = 1 / 2 := by
      rw [norm_div, Complex.norm_ofNat, div_pow]
      have hnum : ‖(-1 - I : ℂ)‖ ^ 2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        norm_num
      rw [hnum]
      norm_num
    rw [hnorm_sq]
    norm_num
  have hmax_ex : ∃ lamStar : ℝ, IsLocalMax (feasibleFraction β γ C v) lamStar := by
    have hcont : Continuous (feasibleFraction β γ C v) := by
      have hC : Continuous (fun lam : ℝ ↦ (feasibleFraction β γ C v lam : ℂ)) := by
        simp_rw [feasibleFraction_eq_trigSum]
        exact (differentiable_trigSum _ _).continuous.comp Complex.continuous_ofReal
      exact (Complex.continuous_re.comp hC).congr fun lam ↦ by simp
    have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
    have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
      ⟨0, le_rfl, by positivity⟩
    obtain ⟨lamStar, _, hmax_on⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
    refine ⟨lamStar, ?_⟩
    have hglobal : ∀ lam : ℝ, feasibleFraction β γ C v lam ≤ feasibleFraction β γ C v lamStar := by
      intro lam
      let m : ℤ := ⌊lam / (2 * Real.pi)⌋
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hshift_eq : feasibleFraction β γ C v (lam - 2 * Real.pi * (m : ℝ)) =
          feasibleFraction β γ C v lam := by
        have hrev := exact_revival β γ C v (Δ := 2 * Real.pi * (m : ℝ))
          (fun k ↦ ⟨m, by simp [γ]⟩) (lam - 2 * Real.pi * (m : ℝ))
        simpa [sub_add_cancel] using hrev.symm
      rw [← hshift_eq]
      refine hmax_on ⟨?_, ?_⟩
      · have hfl : (m : ℝ) ≤ lam / (2 * Real.pi) := Int.floor_le _
        have hmul := mul_le_mul_of_nonneg_left hfl h2pi.le
        rw [mul_div_cancel₀ _ h2pi.ne'] at hmul
        linarith
      · have hlt : lam / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul := mul_lt_mul_of_pos_left hlt h2pi
        rw [mul_div_cancel₀ _ h2pi.ne'] at hmul
        linarith
    exact Filter.Eventually.of_forall hglobal
  exact ⟨hdisj, hvmax, hcard, hbudget, hinj, hF0, hFpi, hmax_ex⟩

/-- Concrete depth-2 witness demonstrating joint non-vacuity of Corollary 2(ii) (`partial_revival`)
with nontrivial exact-revival subset `S = {0}` and nontrivial residual layer `1 ∈ Sᶜ`. -/
theorem witness_depth2_partial_revival_nonvacuous :
    let v := oneHotViolation witnessOneHotGroup
    let β : Fin 2 → ℝ := ![Real.pi / 4, Real.pi / 4]
    let γ : Fin 2 → ℝ := ![2, 1]
    let C : Bitstring 2 → ℝ := fun _ ↦ 0
    let S : Finset (Fin 2) := {0}
    (∀ k ∈ S, ∃ m : ℤ, γ k * Real.pi = 2 * Real.pi * (m : ℝ)) ∧
    Metric.infDist (γ 1 * Real.pi) twoPiIntSet = Real.pi ∧
    ∀ lam₀ : ℝ,
      |feasibleFraction β γ C v (lam₀ + Real.pi) - feasibleFraction β γ C v lam₀| ≤ Real.pi := by
  intro v β γ C S
  have hS : ∀ k ∈ S, ∃ m : ℤ, γ k * Real.pi = 2 * Real.pi * (m : ℝ) := by
    intro k hk
    rw [Finset.mem_singleton] at hk
    subst hk
    exact ⟨1, by simp [γ]⟩
  have hdist : Metric.infDist (γ 1 * Real.pi) twoPiIntSet = Real.pi := by
    have hg1 : γ 1 * Real.pi = Real.pi := by simp [γ]
    rw [hg1]
    refine le_antisymm ?_ ?_
    · have h0 : (0 : ℝ) ∈ twoPiIntSet := ⟨0, by simp⟩
      have h := Metric.infDist_le_dist_of_mem (x := Real.pi) h0
      simpa [Real.dist_eq, abs_of_pos Real.pi_pos] using h
    · have : Nonempty ↑twoPiIntSet := ⟨⟨0, 0, by simp⟩⟩
      rw [Metric.infDist_eq_iInf]
      refine le_ciInf fun ⟨y, m, hm⟩ ↦ ?_
      dsimp only
      rw [← hm, Real.dist_eq]
      have hpi : 0 < Real.pi := Real.pi_pos
      have habs : (1 : ℝ) ≤ |1 - 2 * (m : ℝ)| := by
        have hint : (1 : ℤ) ≤ |1 - 2 * m| := by
          rcases le_or_gt m 0 with hm0 | hm0
          · rw [abs_of_pos (by omega)]; omega
          · rw [abs_of_neg (by omega)]; omega
        have : ((1 : ℤ) : ℝ) ≤ (|1 - 2 * m| : ℝ) := by exact_mod_cast hint
        simpa [Int.cast_abs] using this
      have hfac : Real.pi - 2 * Real.pi * (m : ℝ) = Real.pi * (1 - 2 * (m : ℝ)) := by ring
      rw [hfac, abs_mul, abs_of_pos hpi]
      nlinarith
  have hvmax : vMax v = 1 := by
    rw [vMax_oneHotViolation witnessOneHotGroup]
    simp [witnessOneHotGroup]
  refine ⟨hS, hdist, fun lam₀ ↦ ?_⟩
  have hpr := partial_revival β γ C v S hS lam₀
  have hcompl : Sᶜ = ({1} : Finset (Fin 2)) := by decide
  rw [hvmax, hcompl, Finset.sum_singleton, hdist] at hpr
  simpa using hpr

end Papers.arxiv_2607_09927
