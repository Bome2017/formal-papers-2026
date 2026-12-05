module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinzhang Cheng, "DASH: A Dimensionality
   Reduction Method for Large-scale Convex MIQP with Applications in Subset Portfolio
   Selection", arXiv:2606.20141, https://arxiv.org/abs/2606.20141. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20141.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Papers.arxiv_2606_20141.Berge
import Papers.arxiv_2606_20141.Subproblem

/-!
# Continuity of Primal and Dual Solutions (Theorem 2)

This module formalizes **Theorem 2 (`theo2`, Section 3.2 & Appendix A.2)** of `arXiv:2606.20141`:
under positive definiteness of `regCov cov δ t` (which holds on all of `𝒯` when `cov.PosDef`,
and on `{t ∈ 𝒯 | t ≺ 1}` when `cov.PosSemidef`) and Assumption 1 (`NonDegenerateFeasible`),
1. The unique minimizer `x*(t)` and minimum value `f*(t)` of `(P1.4.1)` are continuous.
2. The unique optimal dual variables `λ*(t)` and `ν*(t)` are continuous.

The primal continuity proof uses Proposition 2 (`proposition2_uhc_iff_seq_subseq`),
Proposition 3 (`proposition3_lhc_converse`), and Berge's Minimum Theorem (`berge_minimum_at`)
on a locally large compact box truncation `X(t) ∩ [-R, R]^p`. Dual continuity is derived directly
from KKT stationarity and complementary slackness at an inactive coordinate in `supp(t) \ ℐ(x*)`.
We also establish compactness of `simplexSlice p k` and existence of a uniform box radius `M₀`
containing `x*(t)` across all `t ∈ 𝒯`.

## Main results

- `Papers.arxiv_2606_20141.simplexSlice_isCompact`
- `Papers.arxiv_2606_20141.continuousAt_optimalPrimal_and_valueFun`
- `Papers.arxiv_2606_20141.continuousAt_optimalDual`
- `Papers.arxiv_2606_20141.theorem2_continuity`
- `Papers.arxiv_2606_20141.theorem2_continuity_lt_one`
- `Papers.arxiv_2606_20141.exists_uniform_box_bound`
-/

public section

open Filter Matrix Set Topology
open scoped BigOperators

namespace Papers.arxiv_2606_20141

/-- The hypercube `boxDomain p R = [-R, R]^p` is compact. -/
theorem boxDomain_isCompact (p : ℕ) (R : ℝ) : IsCompact (boxDomain p R) := by
  have heq : boxDomain p R = Set.univ.pi fun _ : Fin p ↦ Set.Icc (-R) R := by
    ext x
    simp only [mem_boxDomain_iff, Set.mem_univ_pi, Set.mem_Icc]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The attention polytope `simplexSlice p k` is compact. -/
theorem simplexSlice_isCompact (p k : ℕ) : IsCompact (simplexSlice p k) := by
  have heq : simplexSlice p k =
      (Set.univ.pi fun _ : Fin p ↦ Set.Icc (0 : ℝ) 1) ∩
      {t : Fin p → ℝ | ∑ i : Fin p, t i = (k : ℝ)} := by
    ext t
    simp only [mem_simplexSlice_iff, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc,
      Set.mem_ofPred_eq]
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_eq (by fun_prop) continuous_const)

/-- Explicit continuous perturbation curve through a non-degenerate feasible point `x₀ ∈ X(t₀)`. -/
private theorem exists_local_feasible_curve {p : ℕ} {l u t₀ x₀ : Fin p → ℝ}
    (hlu : ∀ i, l i < 0 ∧ 0 < u i) (hx₀ : x₀ ∈ feasibleSet l u t₀)
    (hnd : NonDegenerateAt l u t₀ x₀) :
    ∃ xCurve : (Fin p → ℝ) → (Fin p → ℝ),
      (∀ t i, t₀ i = 0 → xCurve t i = x₀ i) ∧
      Tendsto xCurve (𝓝 t₀) (𝓝 x₀) ∧
      ∀ᶠ t in 𝓝 t₀, xCurve t ∈ feasibleSet l u t := by
  classical
  obtain ⟨j₀, hj₀t, hj₀notI⟩ := nonDegenerateAt_iff.mp hnd
  have hx₀' := mem_feasibleSet_iff.mp hx₀
  have hj₀l : l j₀ < t₀ j₀ * x₀ j₀ :=
    lt_of_le_of_ne (hx₀'.1 j₀).1 fun h ↦ hj₀notI (mem_activeBoxSet_iff.mpr (Or.inl (by linarith)))
  have hj₀u : t₀ j₀ * x₀ j₀ < u j₀ :=
    lt_of_le_of_ne (hx₀'.1 j₀).2 fun h ↦ hj₀notI (mem_activeBoxSet_iff.mpr (Or.inr (by linarith)))
  let Z : Finset (Fin p) := Finset.univ.filter fun i ↦ t₀ i = 0
  let err : (Fin p → ℝ) → ℝ := fun t ↦ ∑ i ∈ Z, t i * x₀ i
  let xCurve : (Fin p → ℝ) → (Fin p → ℝ) := fun t i ↦
    if t₀ i = 0 then x₀ i
    else if i = j₀ then (t₀ j₀ * x₀ j₀ - err t) / t j₀
    else (t₀ i * x₀ i) / t i
  have herr_cont : Continuous err := by
    dsimp only [err]
    fun_prop
  have herr0 : err t₀ = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have h0 : t₀ i = 0 := (Finset.mem_filter.mp hi).2
    simp [h0]
  have hxCurve_zero : ∀ t i, t₀ i = 0 → xCurve t i = x₀ i := fun t i h0 ↦ by
    simp [xCurve, h0]
  have hxCurve_lim : Tendsto xCurve (𝓝 t₀) (𝓝 x₀) := by
    rw [tendsto_pi_nhds]
    intro i
    by_cases h0 : t₀ i = 0
    · have hconst : (fun t ↦ xCurve t i) = fun _ ↦ x₀ i := funext fun t ↦ hxCurve_zero t i h0
      rw [hconst]
      exact tendsto_const_nhds
    · by_cases hij : i = j₀
      · subst hij
        have hfn : (fun t ↦ xCurve t i) = fun t ↦ (t₀ i * x₀ i - err t) / t i :=
          funext fun t ↦ by simp [xCurve, h0]
        rw [hfn]
        have hlim : Tendsto (fun t ↦ (t₀ i * x₀ i - err t) / t i) (𝓝 t₀)
            (𝓝 ((t₀ i * x₀ i - err t₀) / t₀ i)) :=
          (tendsto_const_nhds.sub herr_cont.continuousAt).div (continuous_apply i).continuousAt h0
        have heq : (t₀ i * x₀ i - err t₀) / t₀ i = x₀ i := by
          rw [herr0, sub_zero, mul_div_cancel_left₀ _ h0]
        rwa [heq] at hlim
      · have hfn : (fun t ↦ xCurve t i) = fun t ↦ (t₀ i * x₀ i) / t i :=
          funext fun t ↦ by simp [xCurve, h0, hij]
        rw [hfn]
        have hlim : Tendsto (fun t ↦ (t₀ i * x₀ i) / t i) (𝓝 t₀) (𝓝 ((t₀ i * x₀ i) / t₀ i)) :=
          tendsto_const_nhds.div (continuous_apply i).continuousAt h0
        have heq : (t₀ i * x₀ i) / t₀ i = x₀ i := mul_div_cancel_left₀ _ h0
        rwa [heq] at hlim
  have hfeas_ev : ∀ᶠ t in 𝓝 t₀, xCurve t ∈ feasibleSet l u t := by
    have hsupp_ne : ∀ᶠ t in 𝓝 t₀, ∀ i : Fin p, t₀ i ≠ 0 → t i ≠ 0 := by
      rw [Filter.eventually_all]
      intro i
      by_cases h0 : t₀ i = 0
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h0 h
      · filter_upwards [(continuous_apply i).continuousAt.eventually_ne h0] with t ht _
        exact ht
    have hzero_box : ∀ᶠ t in 𝓝 t₀, ∀ i : Fin p, t₀ i = 0 → l i ≤ t i * x₀ i ∧ t i * x₀ i ≤ u i := by
      rw [Filter.eventually_all]
      intro i
      by_cases h0 : t₀ i = 0
      · have hcont_mul : Tendsto (fun t : Fin p → ℝ ↦ t i * x₀ i) (𝓝 t₀) (𝓝 0) := by
          have h1 : Tendsto (fun t : Fin p → ℝ ↦ t i * x₀ i) (𝓝 t₀) (𝓝 (t₀ i * x₀ i)) :=
            ((continuous_apply i).mul continuous_const).continuousAt
          rwa [h0, zero_mul] at h1
        have h1 := hcont_mul.eventually (Ioi_mem_nhds (hlu i).1)
        have h2 := hcont_mul.eventually (Iio_mem_nhds (hlu i).2)
        filter_upwards [h1, h2] with t ht1 ht2 _
        exact ⟨le_of_lt ht1, le_of_lt ht2⟩
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h h0
    have hj₀_box : ∀ᶠ t in 𝓝 t₀, l j₀ ≤ t₀ j₀ * x₀ j₀ - err t ∧ t₀ j₀ * x₀ j₀ - err t ≤ u j₀ := by
      have hcont_j : Tendsto (fun t : Fin p → ℝ ↦ t₀ j₀ * x₀ j₀ - err t) (𝓝 t₀)
          (𝓝 (t₀ j₀ * x₀ j₀)) := by
        have h1 : Tendsto (fun t : Fin p → ℝ ↦ t₀ j₀ * x₀ j₀ - err t) (𝓝 t₀)
            (𝓝 (t₀ j₀ * x₀ j₀ - err t₀)) :=
          tendsto_const_nhds.sub herr_cont.continuousAt
        rwa [herr0, sub_zero] at h1
      have h1 := hcont_j.eventually (Ioi_mem_nhds hj₀l)
      have h2 := hcont_j.eventually (Iio_mem_nhds hj₀u)
      filter_upwards [h1, h2] with t ht1 ht2
      exact ⟨le_of_lt ht1, le_of_lt ht2⟩
    filter_upwards [hsupp_ne, hzero_box, hj₀_box] with t hne_t hzb hjb
    rw [mem_feasibleSet_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases h0 : t₀ i = 0
      · rw [hxCurve_zero t i h0]
        exact hzb i h0
      · have hti : t i ≠ 0 := hne_t i h0
        by_cases hij : i = j₀
        · subst hij
          have hval : t i * xCurve t i = t₀ i * x₀ i - err t := by
            simp only [xCurve, h0, ↓reduceIte]
            exact mul_div_cancel₀ _ hti
          rw [hval]
          exact hjb
        · have hval : t i * xCurve t i = t₀ i * x₀ i := by
            simp only [xCurve, h0, hij, ↓reduceIte]
            exact mul_div_cancel₀ _ hti
          rw [hval]
          exact hx₀'.1 i
    · have hsum_split : ∑ i : Fin p, t i * xCurve t i =
          (∑ i ∈ Z, t i * xCurve t i) + ∑ i ∈ Finset.univ.filter (fun i ↦ t₀ i ≠ 0),
            t i * xCurve t i :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ t₀ i = 0) _).symm
      have hZ_sum : ∑ i ∈ Z, t i * xCurve t i = err t := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hxCurve_zero t i (Finset.mem_filter.mp hi).2]
      let NZ : Finset (Fin p) := Finset.univ.filter fun i ↦ t₀ i ≠ 0
      have hj₀_NZ : j₀ ∈ NZ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀t⟩
      have hNZ_sum : ∑ i ∈ NZ, t i * xCurve t i =
          (∑ i ∈ NZ, t₀ i * x₀ i) - err t := by
        rw [← Finset.add_sum_erase _ _ hj₀_NZ, ← Finset.add_sum_erase _ _ hj₀_NZ]
        have hj₀_term : t j₀ * xCurve t j₀ = t₀ j₀ * x₀ j₀ - err t := by
          have hj₀_ne : t₀ j₀ ≠ 0 := hj₀t
          have htj₀ : t j₀ ≠ 0 := hne_t j₀ hj₀_ne
          simp only [xCurve, hj₀_ne, ↓reduceIte]
          exact mul_div_cancel₀ _ htj₀
        have hrest : ∑ i ∈ NZ.erase j₀, t i * xCurve t i =
            ∑ i ∈ NZ.erase j₀, t₀ i * x₀ i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne_j : i ≠ j₀ := Finset.ne_of_mem_erase hi
          have h0 : t₀ i ≠ 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
          have hti : t i ≠ 0 := hne_t i h0
          simp only [xCurve, h0, hne_j, ↓reduceIte]
          exact mul_div_cancel₀ _ hti
        rw [hj₀_term, hrest]
        ring
      have hNZ_eq1 : ∑ i ∈ NZ, t₀ i * x₀ i = 1 := by
        rw [← hx₀'.2, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ t₀ i = 0)]
        have hZ0 : ∑ i ∈ Finset.univ.filter (fun i ↦ t₀ i = 0), t₀ i * x₀ i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          simp [(Finset.mem_filter.mp hi).2]
        rw [hZ0, zero_add]
      rw [hsum_split, hZ_sum]
      change err t + ∑ i ∈ NZ, t i * xCurve t i = 1
      rw [hNZ_sum, hNZ_eq1]
      ring
  exact ⟨xCurve, hxCurve_zero, hxCurve_lim, hfeas_ev⟩

/-- **Theorem 2(1) (pointwise in `ℝ^p`)**: At any `t₀` where `regCov cov δ t₀` is positive
definite, `X(t₀)` is nonempty, and Assumption 1 holds, both `optimalPrimal` and `valueFun`
are continuous at `t₀` in `ℝ^p`, and `X(t)` remains nonempty and non-degenerate at `x*(t)`
in a neighborhood of `t₀`. -/
theorem continuousAt_optimalPrimal_and_valueFun {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ} {t₀ : Fin p → ℝ}
    (hcov : cov.IsHermitian) (hpd : (regCov cov δ t₀).PosDef)
    (hlu : ∀ i, l i < 0 ∧ 0 < u i) (hne : (feasibleSet l u t₀).Nonempty)
    (hnd : NonDegenerateFeasible l u t₀) :
    ContinuousAt (optimalPrimal cov μ l u δ) t₀ ∧
      ContinuousAt (valueFun cov μ l u δ) t₀ ∧
      (∀ᶠ t in 𝓝 t₀, (feasibleSet l u t).Nonempty ∧
        NonDegenerateAt l u t (optimalPrimal cov μ l u δ t)) := by
  have hopt₀ := optimalPrimal_isMinOn (μ := μ) hpd hne
  set x₀ := optimalPrimal cov μ l u δ t₀
  -- Step 1: Uniform local quadratic coercivity around t₀
  obtain ⟨c, hc, hpd_ev⟩ := regCov_posDef_eventually hcov hpd
  -- Step 2: Continuous local feasible curve through x₀
  obtain ⟨xCurve, _, hxCurve_lim, hxCurve_feas⟩ :=
    exists_local_feasible_curve hlu hopt₀.1 (nonDegenerateFeasible_iff.mp hnd x₀ hopt₀.1)
  -- Step 3: Choose a box radius R strictly containing all local minimizers and all support bounds
  let Bmax : ℝ := ∑ i : Fin p, |μ i| * (‖t₀‖ + 1)
  let Mval : ℝ := |relaxedObj cov μ δ t₀ x₀| + 1
  let suppBound : ℝ := ∑ i : Fin p, if t₀ i = 0 then 0 else max |l i| |u i| / |t₀ i|
  let R : ℝ := max (max (‖x₀‖ + 2) (suppBound + 1))
    (max (2 * Bmax / c + 1) (Real.sqrt (2 * Mval / c + 1) + 1))
  have hR_pos : 0 < R :=
    lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hR_supp : ∀ i : Fin p, t₀ i ≠ 0 → max |l i| |u i| / |t₀ i| < R := fun i hi ↦ by
    have hle : max |l i| |u i| / |t₀ i| ≤ suppBound := by
      let f_sb : Fin p → ℝ := fun j ↦ if t₀ j = 0 then (0 : ℝ) else max |l j| |u j| / |t₀ j|
      have hterm : f_sb i ≤ ∑ j : Fin p, f_sb j :=
        Finset.single_le_sum (fun j _ ↦ by
          dsimp only [f_sb]
          split_ifs
          · exact le_rfl
          · positivity) (Finset.mem_univ i)
      simpa [f_sb, hi, suppBound] using hterm
    have hlt : suppBound < suppBound + 1 := by linarith
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hlt (le_trans (le_max_right _ _) (le_max_left _ _)))
  -- Truncated correspondence X_R(t) = X(t) ∩ [-R, R]^p
  let XR : (Fin p → ℝ) → Set (Fin p → ℝ) := fun t ↦ feasibleSet l u t ∩ boxDomain p R
  have hXR_comp : ∀ t, IsCompact (XR t) := fun t ↦
    (boxDomain_isCompact p R).inter_left (feasibleSet_isClosed l u t)
  have hxCurve_in_box : ∀ᶠ t in 𝓝 t₀, xCurve t ∈ boxDomain p R := by
    have hball : ∀ᶠ t in 𝓝 t₀, ‖xCurve t‖ < ‖x₀‖ + 1 :=
      (hxCurve_lim.norm).eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hball] with t ht
    rw [mem_boxDomain_iff]
    intro i
    have hi : |xCurve t i| ≤ ‖xCurve t‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (xCurve t) i
    have hR1 : ‖x₀‖ + 2 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
    exact abs_le.mp (by linarith)
  have hXR_ne_ev : ∀ᶠ t in 𝓝 t₀, (XR t).Nonempty := by
    filter_upwards [hxCurve_feas, hxCurve_in_box] with t hf hb
    exact ⟨xCurve t, hf, hb⟩
  have hXR_ne₀ : (XR t₀).Nonempty := hXR_ne_ev.self_of_nhds
  -- Step 4: Upper hemicontinuity of XR at t₀ via Proposition 2
  have hXR_UHC : UpperHemicontinuousAt XR t₀ := by
    rw [proposition2_uhc_iff_seq_subseq (hXR_comp t₀)]
    intro seq xseq hseq hxseq
    obtain ⟨x, hxBox, φ, hφ_mono, hxlim⟩ :=
      (boxDomain_isCompact p R).isSeqCompact (fun n ↦ (hxseq n).2)
    refine ⟨φ, x, hφ_mono, ⟨?_, hxBox⟩, hxlim⟩
    rw [mem_feasibleSet_iff]
    have hseq_sub : Tendsto (seq ∘ φ) atTop (𝓝 t₀) := hseq.comp hφ_mono.tendsto_atTop
    refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩
    · have hmul : Tendsto (fun k ↦ seq (φ k) i * xseq (φ k) i) atTop (𝓝 (t₀ i * x i)) :=
        ((continuous_apply i).tendsto t₀ |>.comp hseq_sub).mul
          ((continuous_apply i).tendsto x |>.comp hxlim)
      exact ge_of_tendsto hmul (Filter.Eventually.of_forall fun k ↦
        ((mem_feasibleSet_iff.mp (hxseq (φ k)).1).1 i).1)
    · have hmul : Tendsto (fun k ↦ seq (φ k) i * xseq (φ k) i) atTop (𝓝 (t₀ i * x i)) :=
        ((continuous_apply i).tendsto t₀ |>.comp hseq_sub).mul
          ((continuous_apply i).tendsto x |>.comp hxlim)
      exact le_of_tendsto hmul (Filter.Eventually.of_forall fun k ↦
        ((mem_feasibleSet_iff.mp (hxseq (φ k)).1).1 i).2)
    · have hcont_sum : Continuous fun z : (Fin p → ℝ) × (Fin p → ℝ) ↦ ∑ i : Fin p, z.1 i * z.2 i :=
        by fun_prop
      have hsum : Tendsto (fun k ↦ ∑ i : Fin p, seq (φ k) i * xseq (φ k) i) atTop
          (𝓝 (∑ i : Fin p, t₀ i * x i)) :=
        (hcont_sum.tendsto (t₀, x)).comp (hseq_sub.prodMk_nhds hxlim)
      have hconst : (fun k ↦ ∑ i : Fin p, seq (φ k) i * xseq (φ k) i) = fun _ ↦ (1 : ℝ) :=
        funext fun k ↦ (mem_feasibleSet_iff.mp (hxseq (φ k)).1).2
      rw [hconst] at hsum
      exact tendsto_nhds_unique hsum tendsto_const_nhds
  -- Step 5: Lower hemicontinuity of XR at t₀ via Proposition 3
  have hXR_LHC : LowerHemicontinuousAt XR t₀ := by
    apply proposition3_lhc_converse
    intro x ⟨hxF, hxB⟩ seq hseq
    obtain ⟨xc, hxc_zero, hxc_lim, hxc_feas⟩ :=
      exists_local_feasible_curve hlu hxF (nonDegenerateFeasible_iff.mp hnd x hxF)
    have hxc_box : ∀ᶠ t in 𝓝 t₀, xc t ∈ boxDomain p R := by
      have hper : ∀ i : Fin p, ∀ᶠ t in 𝓝 t₀, -R ≤ xc t i ∧ xc t i ≤ R := by
        intro i
        by_cases h0 : t₀ i = 0
        · exact Filter.Eventually.of_forall fun t ↦ by
            rw [hxc_zero t i h0]
            exact (mem_boxDomain_iff.mp hxB) i
        · have hxi_lt : |x i| < R := by
            have hbx := (mem_feasibleSet_iff.mp hxF).1 i
            have habs_tx : |t₀ i * x i| ≤ max |l i| |u i| := by
              rw [abs_le]
              constructor
              · linarith [neg_abs_le (l i), le_max_left |l i| |u i|]
              · linarith [le_abs_self (u i), le_max_right |l i| |u i|]
            have hdiv : |x i| ≤ max |l i| |u i| / |t₀ i| := by
              rw [le_div_iff₀ (abs_pos.mpr h0), mul_comm, ← abs_mul]
              exact habs_tx
            exact lt_of_le_of_lt hdiv (hR_supp i h0)
          have hlim_i : Tendsto (fun t ↦ xc t i) (𝓝 t₀) (𝓝 (x i)) :=
            (continuous_apply i).tendsto x |>.comp hxc_lim
          have h1 := hlim_i.eventually (Ioi_mem_nhds (abs_lt.mp hxi_lt).1)
          have h2 := hlim_i.eventually (Iio_mem_nhds (abs_lt.mp hxi_lt).2)
          filter_upwards [h1, h2] with t ht1 ht2
          exact ⟨le_of_lt ht1, le_of_lt ht2⟩
      filter_upwards [Filter.eventually_all.mpr hper] with t ht
      exact mem_boxDomain_iff.mpr ht
    have hev_in : ∀ᶠ n in atTop, xc (seq n) ∈ XR (seq n) :=
      hseq.eventually (hxc_feas.and hxc_box)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_in
    refine ⟨fun k ↦ k + N, fun k ↦ xc (seq (k + N)),
      strictMono_id.add_const N, fun k ↦ hN (k + N) (Nat.le_add_left N k), ?_⟩
    exact hxc_lim.comp (hseq.comp (tendsto_add_atTop_nat N))
  -- Step 6: Apply Berge's Minimum Theorem (`berge_minimum_at`) to `XR`
  have hberge := berge_minimum_at
    (f := relaxedObj cov μ δ) (X := XR) (t₀ := t₀)
    (fun _ _ ↦ (relaxedObj_continuous cov μ δ).continuousAt)
    (Filter.Eventually.of_forall fun t ↦
      ((relaxedObj_continuous cov μ δ).comp (continuous_const.prodMk continuous_id)).continuousOn)
    (hXR_comp t₀) hXR_ne₀
    (hXR_ne_ev.mono fun t hne_t ↦ ⟨hXR_comp t, hne_t⟩)
    hXR_UHC hXR_LHC
  -- Step 7: Show `XR` has the exact same minimum and unique minimizer as `feasibleSet` near `t₀`
  have hball_t : ∀ᶠ t in 𝓝 t₀, ‖t‖ < ‖t₀‖ + 1 :=
    continuous_norm.continuousAt.eventually (Iio_mem_nhds (by linarith))
  have hval_curve_ev : ∀ᶠ t in 𝓝 t₀, relaxedObj cov μ δ t (xCurve t) < Mval := by
    have hlim_obj : Tendsto (fun t ↦ relaxedObj cov μ δ t (xCurve t)) (𝓝 t₀)
        (𝓝 (relaxedObj cov μ δ t₀ x₀)) :=
      (relaxedObj_continuous cov μ δ).continuousAt.tendsto.comp
        (tendsto_id.prodMk_nhds hxCurve_lim)
    exact hlim_obj.eventually (Iio_mem_nhds (by
      have := le_abs_self (relaxedObj cov μ δ t₀ x₀)
      dsimp only [Mval]; linarith))
  have hagree : ∀ᶠ t in 𝓝 t₀,
      (feasibleSet l u t).Nonempty ∧
      correspondenceMin (relaxedObj cov μ δ) XR t = valueFun cov μ l u δ t ∧
      correspondenceArgmin (relaxedObj cov μ δ) XR t = {optimalPrimal cov μ l u δ t} := by
    filter_upwards [hpd_ev, hxCurve_feas, hxCurve_in_box, hball_t, hval_curve_ev] with
        t ⟨hpd_t, hlb_t⟩ hxc_f hxc_b ht_norm hxc_val
    have hne_t : (feasibleSet l u t).Nonempty := ⟨xCurve t, hxc_f⟩
    have hopt_t := optimalPrimal_isMinOn (μ := μ) hpd_t hne_t
    set xstar := optimalPrimal cov μ l u δ t
    -- Show xstar ∈ boxDomain p R by coercivity
    have hxstar_box : xstar ∈ boxDomain p R := by
      by_contra hnot
      have hgtR : R < ‖xstar‖ := by
        rw [mem_boxDomain_iff] at hnot
        push Not at hnot
        obtain ⟨i, hi⟩ := hnot
        have habs : R < |xstar i| := by
          by_cases hneg : xstar i < -R
          · rw [abs_of_neg (by linarith)]; linarith
          · have hpos : R < xstar i := hi (not_lt.mp hneg)
            rw [abs_of_pos (by linarith)]; exact hpos
        exact lt_of_lt_of_le habs (by simpa [Real.norm_eq_abs] using norm_le_pi_norm xstar i)
      have hnorm_sq : ‖xstar‖ ^ 2 ≤ ∑ i : Fin p, xstar i ^ 2 := by
        by_cases hp : p = 0
        · subst hp
          have h0 : xstar = 0 := Subsingleton.elim xstar 0
          simp [h0]
        · have hne_u : (Finset.univ : Finset (Fin p)).Nonempty :=
            Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hp⟩⟩
          obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne_u (fun j ↦ ‖xstar j‖₊)
          have hnorm_eq : ‖xstar‖ = |xstar i| := by
            rw [Pi.norm_def, ← Finset.sup'_eq_sup hne_u, hi]
            simp [Real.norm_eq_abs]
          rw [hnorm_eq, sq_abs]
          exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hlin_le : dotProduct μ (diagOp t *ᵥ xstar) ≤ Bmax * ‖xstar‖ := by
        calc dotProduct μ (diagOp t *ᵥ xstar)
            = ∑ i : Fin p, (μ i * t i) * xstar i := by
              simp only [dotProduct, diagOp_mulVec]
              refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
          _ ≤ ∑ i : Fin p, (|μ i| * (‖t₀‖ + 1)) * ‖xstar‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hti_le : |t i| ≤ ‖t₀‖ + 1 := by
                have := norm_le_pi_norm t i
                rw [Real.norm_eq_abs] at this
                linarith
              have hxi_le : |xstar i| ≤ ‖xstar‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm xstar i
              calc (μ i * t i) * xstar i
                  ≤ |(μ i * t i) * xstar i| := le_abs_self _
                _ = |μ i| * |t i| * |xstar i| := by rw [abs_mul, abs_mul]
                _ ≤ |μ i| * (‖t₀‖ + 1) * ‖xstar‖ := by gcongr
          _ = Bmax * ‖xstar‖ := by rw [← Finset.sum_mul]
      have hquad : c * ‖xstar‖ ^ 2 ≤ dotProduct xstar (regCov cov δ t *ᵥ xstar) :=
        le_trans (mul_le_mul_of_nonneg_left hnorm_sq (le_of_lt hc)) (hlb_t xstar)
      have hR1 : 2 * Bmax / c < ‖xstar‖ :=
        lt_of_le_of_lt
          (le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))) hgtR
      have hR2 : Real.sqrt (2 * Mval / c + 1) < ‖xstar‖ :=
        lt_of_le_of_lt
          (le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))) hgtR
      have hB_le : Bmax * ‖xstar‖ ≤ (c / 2) * ‖xstar‖ ^ 2 := by
        have h2B : 2 * Bmax < ‖xstar‖ * c := (div_lt_iff₀ hc).mp hR1
        nlinarith [norm_nonneg xstar]
      have hsq_gt : 2 * Mval / c + 1 < ‖xstar‖ ^ 2 := by
        have hnn : 0 ≤ 2 * Mval / c + 1 := by positivity
        rw [← Real.sq_sqrt hnn]
        nlinarith [Real.sqrt_nonneg (2 * Mval / c + 1)]
      have hM_lt : Mval < (c / 2) * ‖xstar‖ ^ 2 := by
        have hdiv : 2 * Mval / c < ‖xstar‖ ^ 2 := by linarith
        have := (div_lt_iff₀ hc).mp hdiv
        linarith
      have hobj_gt : Mval < relaxedObj cov μ δ t xstar := by
        rw [relaxedObj_formula]
        linarith
      have hle_curve := hopt_t.2.2 (xCurve t) hxc_f
      linarith
    have hxstar_XR : xstar ∈ XR t := ⟨hopt_t.1, hxstar_box⟩
    have hmin_eq : correspondenceMin (relaxedObj cov μ δ) XR t = valueFun cov μ l u δ t := by
      rw [correspondenceMin_eq_sInf, ← hopt_t.2.1]
      apply le_antisymm
      · exact csInf_le ⟨relaxedObj cov μ δ t xstar,
            by rintro _ ⟨y, hy, rfl⟩; exact hopt_t.2.2 y hy.1⟩
          (Set.mem_image_of_mem _ hxstar_XR)
      · exact le_csInf ((Set.nonempty_of_mem hxstar_XR).image _)
          (by rintro _ ⟨y, hy, rfl⟩; exact hopt_t.2.2 y hy.1)
    refine ⟨hne_t, hmin_eq, ?_⟩
    ext y
    rw [mem_correspondenceArgmin_iff, Set.mem_singleton_iff, hmin_eq]
    constructor
    · rintro ⟨⟨hyF, _⟩, hyeq⟩
      obtain ⟨u, _, hu_uniq⟩ := existsUnique_minimizer_of_posDef (μ := μ) hpd_t hne_t
      have h1 : y = u := hu_uniq y (mem_argminSet_iff.mpr ⟨hyF, hyeq⟩)
      have h2 : xstar = u := hu_uniq xstar (mem_argminSet_iff.mpr ⟨hopt_t.1, hopt_t.2.1⟩)
      rw [h1, h2]
    · rintro rfl
      exact ⟨⟨hopt_t.1, hxstar_box⟩, hopt_t.2.1⟩
  have hval_cont : ContinuousAt (valueFun cov μ l u δ) t₀ :=
    hberge.1.congr (hagree.mono fun t ht ↦ ht.2.1)
  have hprimal_cont : ContinuousAt (optimalPrimal cov μ l u δ) t₀ := by
    rw [← upperHemicontinuousAt_singleton_iff, upperHemicontinuousAt_iff_forall_isOpen]
    intro U hU hxU
    have h0 : correspondenceArgmin (relaxedObj cov μ δ) XR t₀ = {optimalPrimal cov μ l u δ t₀} :=
      hagree.self_of_nhds.2.2
    have hsub : correspondenceArgmin (relaxedObj cov μ δ) XR t₀ ⊆ U := by
      rw [h0]; exact hxU
    filter_upwards [hberge.2.forall_isOpen U hU hsub, hagree] with t htU ht
    rw [← ht.2.2]
    exact htU
  -- Step 8: Non-degeneracy at x*(t) propagates to a neighborhood of t₀
  have hnd_ev : ∀ᶠ t in 𝓝 t₀,
      (feasibleSet l u t).Nonempty ∧ NonDegenerateAt l u t (optimalPrimal cov μ l u δ t) := by
    obtain ⟨j₀, hj₀t, hj₀notI⟩ :=
      nonDegenerateAt_iff.mp (nonDegenerateFeasible_iff.mp hnd x₀ hopt₀.1)
    have hj₀_bounds := (mem_feasibleSet_iff.mp hopt₀.1).1 j₀
    have hj₀l : l j₀ < t₀ j₀ * x₀ j₀ :=
      lt_of_le_of_ne hj₀_bounds.1 fun h ↦ hj₀notI (mem_activeBoxSet_iff.mpr (Or.inl (by linarith)))
    have hj₀u : t₀ j₀ * x₀ j₀ < u j₀ :=
      lt_of_le_of_ne hj₀_bounds.2 fun h ↦ hj₀notI (mem_activeBoxSet_iff.mpr (Or.inr (by linarith)))
    have hcont_mul : ContinuousAt (fun t ↦ t j₀ * optimalPrimal cov μ l u δ t j₀) t₀ :=
      (continuous_apply j₀).continuousAt.mul
        ((continuous_apply j₀).continuousAt.comp hprimal_cont)
    have ht_ne : ∀ᶠ t in 𝓝 t₀, t j₀ ≠ 0 := (continuous_apply j₀).continuousAt.eventually_ne hj₀t
    have hl_lt : ∀ᶠ t in 𝓝 t₀, l j₀ < t j₀ * optimalPrimal cov μ l u δ t j₀ :=
      hcont_mul.eventually (Ioi_mem_nhds hj₀l)
    have hu_lt : ∀ᶠ t in 𝓝 t₀, t j₀ * optimalPrimal cov μ l u δ t j₀ < u j₀ :=
      hcont_mul.eventually (Iio_mem_nhds hj₀u)
    filter_upwards [hagree, ht_ne, hl_lt, hu_lt] with t ht htne hlt1 hlt2
    refine ⟨ht.1, nonDegenerateAt_iff.mpr ⟨j₀, htne, ?_⟩⟩
    intro hmem
    rcases mem_activeBoxSet_iff.mp hmem with h1 | h2 <;> linarith
  exact ⟨hprimal_cont, hval_cont, hnd_ev⟩

/-- **Theorem 2(2) (pointwise in `ℝ^p`)**: At any `t₀` where `regCov cov δ t₀` is positive
definite, `X(t₀)` is nonempty, and Assumption 1 holds, both optimal dual multipliers
`λ*(t)` (`optimalDualIneq`) and `ν*(t)` (`optimalDualEq`) are continuous at `t₀` in `ℝ^p`. -/
theorem continuousAt_optimalDual {p : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ} {t₀ : Fin p → ℝ}
    (hcov : cov.IsHermitian) (hpd : (regCov cov δ t₀).PosDef)
    (hlu : ∀ i, l i < 0 ∧ 0 < u i) (hne : (feasibleSet l u t₀).Nonempty)
    (hnd : NonDegenerateFeasible l u t₀) :
    ContinuousAt (optimalDualIneq cov μ l u δ) t₀ ∧
      ContinuousAt (optimalDualEq cov μ l u δ) t₀ := by
  have hprimal := continuousAt_optimalPrimal_and_valueFun (μ := μ) hcov hpd hlu hne hnd
  have hprimal_cont : ContinuousAt (optimalPrimal cov μ l u δ) t₀ := hprimal.1
  have hnd_ev := hprimal.2.2
  obtain ⟨_, _, hpd_ev⟩ := regCov_posDef_eventually hcov hpd
  have hopt₀ := optimalPrimal_isMinOn (μ := μ) hpd hne
  set x₀ := optimalPrimal cov μ l u δ t₀
  have hkkt_ev : ∀ᶠ t in 𝓝 t₀,
      IsKKTPoint cov μ l u δ t (optimalPrimal cov μ l u δ t)
        (optimalDualIneq cov μ l u δ t) (optimalDualEq cov μ l u δ t) := by
    filter_upwards [hpd_ev, hnd_ev] with t ⟨hpd_t, _⟩ ⟨hne_t, hnd_t⟩
    exact (existsUnique_kkt_optimal hpd_t hlu hne_t hnd_t).1
  have hcont_mv : ∀ i : Fin p,
      ContinuousAt (fun t ↦ (regCov cov δ t *ᵥ optimalPrimal cov μ l u δ t) i) t₀ := by
    intro i
    have hexp : (fun t ↦ (regCov cov δ t *ᵥ optimalPrimal cov μ l u δ t) i) =
        fun t ↦ t i * (∑ j : Fin p, cov i j * (t j * optimalPrimal cov μ l u δ t j)) +
          δ * (1 - t i ^ 2) * optimalPrimal cov μ l u δ t i :=
      funext fun t ↦ regCov_mulVec_apply cov δ t (optimalPrimal cov μ l u δ t) i
    rw [hexp]
    have hcont_pair : Continuous fun z : (Fin p → ℝ) × (Fin p → ℝ) ↦
        z.1 i * (∑ j : Fin p, cov i j * (z.1 j * z.2 j)) +
          δ * (1 - z.1 i ^ 2) * z.2 i := by fun_prop
    exact (hcont_pair.tendsto (t₀, optimalPrimal cov μ l u δ t₀)).comp
      (tendsto_id.prodMk_nhds hprimal_cont)
  -- Step 1: Continuity of ν*(t) via an inactive coordinate j₀ ∈ supp(t₀) \ ℐ(x₀)
  obtain ⟨j₀, hj₀t, hj₀notI⟩ :=
    nonDegenerateAt_iff.mp (nonDegenerateFeasible_iff.mp hnd x₀ hopt₀.1)
  have hj₀_bounds := (mem_feasibleSet_iff.mp hopt₀.1).1 j₀
  have hj₀l : l j₀ < t₀ j₀ * x₀ j₀ :=
    lt_of_le_of_ne hj₀_bounds.1 fun h ↦ hj₀notI (mem_activeBoxSet_iff.mpr (Or.inl (by linarith)))
  have hj₀u : t₀ j₀ * x₀ j₀ < u j₀ :=
    lt_of_le_of_ne hj₀_bounds.2 fun h ↦ hj₀notI (mem_activeBoxSet_iff.mpr (Or.inr (by linarith)))
  have hcont_mul_j₀ : ContinuousAt (fun t ↦ t j₀ * optimalPrimal cov μ l u δ t j₀) t₀ :=
    (continuous_apply j₀).continuousAt.mul ((continuous_apply j₀).continuousAt.comp hprimal_cont)
  have hnu_ev : ∀ᶠ t in 𝓝 t₀,
      optimalDualEq cov μ l u δ t =
        μ j₀ - 2 * (regCov cov δ t *ᵥ optimalPrimal cov μ l u δ t) j₀ / t j₀ := by
    filter_upwards [hkkt_ev, (continuous_apply j₀).continuousAt.eventually_ne hj₀t,
      hcont_mul_j₀.eventually (Ioi_mem_nhds hj₀l),
      hcont_mul_j₀.eventually (Iio_mem_nhds hj₀u)] with t hkkt htne hlt1 hlt2
    have hstat := isKKTPoint_stationarity_coord hkkt j₀
    rw [isKKTPoint_lam_inl_eq_zero hkkt hlt1, isKKTPoint_lam_inr_eq_zero hkkt hlt2] at hstat
    have hmv := regCov_mulVec_apply cov δ t (optimalPrimal cov μ l u δ t) j₀
    field_simp [htne]
    linarith [hstat, hmv]
  have hnu_cont : ContinuousAt (optimalDualEq cov μ l u δ) t₀ := by
    have hrhs : ContinuousAt
        (fun t ↦ μ j₀ - 2 * (regCov cov δ t *ᵥ optimalPrimal cov μ l u δ t) j₀ / t j₀) t₀ :=
      continuousAt_const.sub
        ((continuousAt_const.mul (hcont_mv j₀)).div (continuous_apply j₀).continuousAt hj₀t)
    exact hrhs.congr (hnu_ev.mono fun t ht ↦ ht.symm)
  -- Step 2: Coordinatewise continuity of λ*(t)
  refine ⟨continuousAt_pi.mpr fun a ↦ ?_, hnu_cont⟩
  cases a with
  | inl i =>
    have hcont_mul_i : ContinuousAt (fun t ↦ t i * optimalPrimal cov μ l u δ t i) t₀ :=
      (continuous_apply i).continuousAt.mul ((continuous_apply i).continuousAt.comp hprimal_cont)
    by_cases hlt : l i < t₀ i * x₀ i
    · have hzero : ∀ᶠ t in 𝓝 t₀, optimalDualIneq cov μ l u δ t (Sum.inl i) = 0 := by
        filter_upwards [hkkt_ev, hcont_mul_i.eventually (Ioi_mem_nhds hlt)] with t hkkt ht
        exact isKKTPoint_lam_inl_eq_zero hkkt ht
      exact continuousAt_const.congr (hzero.mono fun t ht ↦ ht.symm)
    · have hlow : t₀ i * x₀ i = l i :=
        le_antisymm (not_lt.mp hlt) ((mem_feasibleSet_iff.mp hopt₀.1).1 i).1
      have hti : t₀ i ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hlow
        linarith [(hlu i).1]
      have hu_lt : t₀ i * x₀ i < u i := by linarith [(hlu i).1, (hlu i).2]
      have hformula : ∀ᶠ t in 𝓝 t₀,
          optimalDualIneq cov μ l u δ t (Sum.inl i) =
            2 * (regCov cov δ t *ᵥ optimalPrimal cov μ l u δ t) i / t i -
              μ i + optimalDualEq cov μ l u δ t := by
        filter_upwards [hkkt_ev, (continuous_apply i).continuousAt.eventually_ne hti,
          hcont_mul_i.eventually (Iio_mem_nhds hu_lt)] with t hkkt htne htu
        have hstat := isKKTPoint_stationarity_coord hkkt i
        rw [isKKTPoint_lam_inr_eq_zero hkkt htu] at hstat
        have hmv := regCov_mulVec_apply cov δ t (optimalPrimal cov μ l u δ t) i
        field_simp [htne]
        linarith
      have hrhs : ContinuousAt
          (fun t ↦ 2 * (regCov cov δ t *ᵥ optimalPrimal cov μ l u δ t) i / t i -
            μ i + optimalDualEq cov μ l u δ t) t₀ :=
        (((continuousAt_const.mul (hcont_mv i)).div
          (continuous_apply i).continuousAt hti).sub continuousAt_const).add hnu_cont
      exact hrhs.congr (hformula.mono fun t ht ↦ ht.symm)
  | inr i =>
    have hcont_mul_i : ContinuousAt (fun t ↦ t i * optimalPrimal cov μ l u δ t i) t₀ :=
      (continuous_apply i).continuousAt.mul ((continuous_apply i).continuousAt.comp hprimal_cont)
    by_cases hlt : t₀ i * x₀ i < u i
    · have hzero : ∀ᶠ t in 𝓝 t₀, optimalDualIneq cov μ l u δ t (Sum.inr i) = 0 := by
        filter_upwards [hkkt_ev, hcont_mul_i.eventually (Iio_mem_nhds hlt)] with t hkkt ht
        exact isKKTPoint_lam_inr_eq_zero hkkt ht
      exact continuousAt_const.congr (hzero.mono fun t ht ↦ ht.symm)
    · have hup : t₀ i * x₀ i = u i :=
        le_antisymm ((mem_feasibleSet_iff.mp hopt₀.1).1 i).2 (not_lt.mp hlt)
      have hti : t₀ i ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hup
        linarith [(hlu i).2]
      have hl_lt : l i < t₀ i * x₀ i := by linarith [(hlu i).1, (hlu i).2]
      have hformula : ∀ᶠ t in 𝓝 t₀,
          optimalDualIneq cov μ l u δ t (Sum.inr i) =
            μ i - optimalDualEq cov μ l u δ t -
              2 * (regCov cov δ t *ᵥ optimalPrimal cov μ l u δ t) i / t i := by
        filter_upwards [hkkt_ev, (continuous_apply i).continuousAt.eventually_ne hti,
          hcont_mul_i.eventually (Ioi_mem_nhds hl_lt)] with t hkkt htne htl
        have hstat := isKKTPoint_stationarity_coord hkkt i
        rw [isKKTPoint_lam_inl_eq_zero hkkt htl] at hstat
        have hmv := regCov_mulVec_apply cov δ t (optimalPrimal cov μ l u δ t) i
        field_simp [htne]
        linarith
      have hrhs : ContinuousAt
          (fun t ↦ μ i - optimalDualEq cov μ l u δ t -
            2 * (regCov cov δ t *ᵥ optimalPrimal cov μ l u δ t) i / t i) t₀ :=
        (continuousAt_const.sub hnu_cont).sub
          ((continuousAt_const.mul (hcont_mv i)).div (continuous_apply i).continuousAt hti)
      exact hrhs.congr (hformula.mono fun t ht ↦ ht.symm)

/-- **Theorem 2 (`theo2`, positive-definite `Σ` case)**: When `cov` is positive definite,
`δ > 0`, `l < 0 < u`, and `X(t)` is nonempty and non-degenerate (Assumption 1) for all `t ∈ 𝒯`,
1. `x*(t)` and `f*(t)` are continuous on `𝒯`.
2. `λ*(t)` and `ν*(t)` are continuous on `𝒯`. -/
theorem theorem2_continuity {p k : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ}
    (hcov : cov.PosDef) (hδ : 0 < δ) (hlu : ∀ i, l i < 0 ∧ 0 < u i)
    (hne : ∀ t ∈ simplexSlice p k, (feasibleSet l u t).Nonempty)
    (hnd : ∀ t ∈ simplexSlice p k, NonDegenerateFeasible l u t) :
    ContinuousOn (optimalPrimal cov μ l u δ) (simplexSlice p k) ∧
      ContinuousOn (valueFun cov μ l u δ) (simplexSlice p k) ∧
      ContinuousOn (optimalDualIneq cov μ l u δ) (simplexSlice p k) ∧
      ContinuousOn (optimalDualEq cov μ l u δ) (simplexSlice p k) := by
  have hpt : ∀ t ∈ simplexSlice p k,
      ContinuousAt (optimalPrimal cov μ l u δ) t ∧
      ContinuousAt (valueFun cov μ l u δ) t ∧
      ContinuousAt (optimalDualIneq cov μ l u δ) t ∧
      ContinuousAt (optimalDualEq cov μ l u δ) t := by
    intro t ht
    have hpd := regCov_posDef_of_posDef hcov hδ (mem_simplexSlice_iff.mp ht).1
    have hp := continuousAt_optimalPrimal_and_valueFun (μ := μ) hcov.isHermitian hpd hlu
      (hne t ht) (hnd t ht)
    have hd := continuousAt_optimalDual (μ := μ) hcov.isHermitian hpd hlu (hne t ht) (hnd t ht)
    exact ⟨hp.1, hp.2.1, hd.1, hd.2⟩
  exact ⟨fun t ht ↦ (hpt t ht).1.continuousWithinAt,
    fun t ht ↦ (hpt t ht).2.1.continuousWithinAt,
    fun t ht ↦ (hpt t ht).2.2.1.continuousWithinAt,
    fun t ht ↦ (hpt t ht).2.2.2.continuousWithinAt⟩

/-- **Theorem 2 (`theo2`, `t ≺ 1` case for PSD `Σ`)**: When `cov` is positive semidefinite,
`δ > 0`, `l < 0 < u`, and `X(t)` is nonempty and non-degenerate on `{t ∈ 𝒯 | t ≺ 1}`,
all four solution maps `(x*, f*, λ*, ν*)` are continuous on `{t ∈ 𝒯 | t ≺ 1}`. -/
theorem theorem2_continuity_lt_one {p k : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ}
    (hcov : cov.PosSemidef) (hδ : 0 < δ) (hlu : ∀ i, l i < 0 ∧ 0 < u i)
    (hne : ∀ t ∈ {t ∈ simplexSlice p k | ∀ i, t i < 1}, (feasibleSet l u t).Nonempty)
    (hnd : ∀ t ∈ {t ∈ simplexSlice p k | ∀ i, t i < 1}, NonDegenerateFeasible l u t) :
    ContinuousOn (optimalPrimal cov μ l u δ) {t ∈ simplexSlice p k | ∀ i, t i < 1} ∧
      ContinuousOn (valueFun cov μ l u δ) {t ∈ simplexSlice p k | ∀ i, t i < 1} ∧
      ContinuousOn (optimalDualIneq cov μ l u δ) {t ∈ simplexSlice p k | ∀ i, t i < 1} ∧
      ContinuousOn (optimalDualEq cov μ l u δ) {t ∈ simplexSlice p k | ∀ i, t i < 1} := by
  let S := {t ∈ simplexSlice p k | ∀ i, t i < 1}
  have hpt : ∀ t ∈ S,
      ContinuousAt (optimalPrimal cov μ l u δ) t ∧
      ContinuousAt (valueFun cov μ l u δ) t ∧
      ContinuousAt (optimalDualIneq cov μ l u δ) t ∧
      ContinuousAt (optimalDualEq cov μ l u δ) t := by
    intro t ht
    have hpd := regCov_posDef_of_lt_one hcov hδ fun i ↦
      ⟨((mem_simplexSlice_iff.mp ht.1).1 i).1, ht.2 i⟩
    have hp := continuousAt_optimalPrimal_and_valueFun (μ := μ) hcov.isHermitian hpd hlu
      (hne t ht) (hnd t ht)
    have hd := continuousAt_optimalDual (μ := μ) hcov.isHermitian hpd hlu (hne t ht) (hnd t ht)
    exact ⟨hp.1, hp.2.1, hd.1, hd.2⟩
  exact ⟨fun t ht ↦ (hpt t ht).1.continuousWithinAt,
    fun t ht ↦ (hpt t ht).2.1.continuousWithinAt,
    fun t ht ↦ (hpt t ht).2.2.1.continuousWithinAt,
    fun t ht ↦ (hpt t ht).2.2.2.continuousWithinAt⟩

/-- **Uniform box-domain containment (Section 3.1, line 122)**: Under the hypotheses of
Theorem 2 with positive definite `cov`, there exists a finite radius `M₀ > 0` such that
`x*(t) ∈ [-M, M]^p` strictly for all `M > M₀` and all `t ∈ 𝒯`. -/
theorem exists_uniform_box_bound {p k : ℕ} {cov : Matrix (Fin p) (Fin p) ℝ}
    {μ l u : Fin p → ℝ} {δ : ℝ}
    (hcov : cov.PosDef) (hδ : 0 < δ) (hlu : ∀ i, l i < 0 ∧ 0 < u i)
    (hne : ∀ t ∈ simplexSlice p k, (feasibleSet l u t).Nonempty)
    (hnd : ∀ t ∈ simplexSlice p k, NonDegenerateFeasible l u t) :
    ∃ M₀ > 0, ∀ M > M₀, ∀ t ∈ simplexSlice p k, optimalPrimal cov μ l u δ t ∈ boxDomain p M := by
  by_cases hT : (simplexSlice p k).Nonempty
  · have hcont := (theorem2_continuity (μ := μ) hcov hδ hlu hne hnd).1
    have hnorm : ContinuousOn (fun t ↦ ‖optimalPrimal cov μ l u δ t‖) (simplexSlice p k) :=
      continuous_norm.comp_continuousOn hcont
    obtain ⟨t_max, _, ht_max⟩ := (simplexSlice_isCompact p k).exists_isMaxOn hT hnorm
    refine ⟨‖optimalPrimal cov μ l u δ t_max‖ + 1, by positivity, fun M hM t ht ↦ ?_⟩
    rw [mem_boxDomain_iff]
    intro i
    have hi : |optimalPrimal cov μ l u δ t i| ≤ ‖optimalPrimal cov μ l u δ t‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (optimalPrimal cov μ l u δ t) i
    have hle : ‖optimalPrimal cov μ l u δ t‖ ≤ ‖optimalPrimal cov μ l u δ t_max‖ := ht_max ht
    exact abs_le.mp (by linarith)
  · rw [Set.not_nonempty_iff_eq_empty] at hT
    exact ⟨1, zero_lt_one, fun _ _ t ht ↦ by simp [hT] at ht⟩

end Papers.arxiv_2606_20141
