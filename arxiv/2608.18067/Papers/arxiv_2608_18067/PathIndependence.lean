module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Overman, "Planning Against Learning
   in Rank-1 Games", arXiv:2608.18067, https://arxiv.org/abs/2608.18067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2608_18067.Curvature

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Path-Independent Rank-One Games

Formalizes Appendix A.2 (`app:pathind`, `main.tex:779-839`) of William Overman,
*"Planning Against Learning in Rank-1 Games"* (`arXiv:2608.18067`):

- **Theorem `thm:pathind`**: 4-way equivalence on `domD T` of path independence, vanishing
  strategic curvature on `interior (domD T)`, `∇g(z) ∈ span {u}`, and scalar factorization
  `g(z) = ḡ(uᵀ z)`, plus the exact terminal-value reduction `eq:pathind-value` and optimality
  of constant strategies `x(t) = q* / T`.
- **Corollary `cor:vconstant`**: column-independent rank-one component `v = c 1`, exact value
  formula `eq:vconstant`, and global concavity of the terminal objective.
- **Corollary `cor:onedim`**: one-dimensional centered learner state `B P = u wᵀ`.
-/

public section

open Finset Matrix MeasureTheory Set
open Cslib.GameTheory Cslib.GameTheory.PredictionMarket

namespace Papers.arxiv_2608_18067

section PathIndependence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem continuous_sum_fn_pi {α β : Type*} [TopologicalSpace α] (s : Finset β)
    (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert b s hbs ih =>
    have h1 : Continuous (f b) := hf b (Finset.mem_insert_self b s)
    have h2 : Continuous (fun a ↦ ∑ c ∈ s, f c a) :=
      ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    have h12 : Continuous (fun a ↦ f b a + ∑ c ∈ s, f c a) := h1.add h2
    simpa [Finset.sum_insert hbs] using h12

/-- Exact characterization of the interior of `domD T` for any `T : ℝ` and nonempty `ι`. -/
theorem interior_domD_eq [Nonempty ι] (T : ℝ) :
    interior (domD (ι := ι) T) = {z | (∀ i, 0 < z i) ∧ ∑ i, z i < T} := by
  ext z
  constructor
  · intro hz
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
    obtain ⟨r, hr_pos, hball⟩ := hz
    constructor
    · intro i
      classical
      let z' : ι → ℝ := z - (r / 2) • Pi.single i 1
      have hdist : dist z' z < r := by
        rw [dist_pi_lt_iff hr_pos]
        intro k
        simp only [z', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq]
        by_cases hk : k = i
        · subst hk; simp [abs_of_pos (half_pos hr_pos)]; linarith
        · simp [Pi.single_eq_of_ne hk, hr_pos]
      have hmem := (mem_domD_iff.1 (hball hdist)).1 i
      simp only [z', Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hmem
      linarith
    · classical
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      let z' : ι → ℝ := z + (r / 2) • Pi.single i₀ 1
      have hdist : dist z' z < r := by
        rw [dist_pi_lt_iff hr_pos]
        intro k
        simp only [z', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq]
        by_cases hk : k = i₀
        · subst hk; simp [abs_of_pos (half_pos hr_pos)]; linarith
        · simp [Pi.single_eq_of_ne hk, hr_pos]
      have hsum := (mem_domD_iff.1 (hball hdist)).2
      simp only [z', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        mul_one] at hsum
      linarith
  · rintro ⟨hpos, hsum⟩
    have hopen : IsOpen {w : ι → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i < T} := by
      have h1 : IsOpen {w : ι → ℝ | ∀ i, 0 < w i} := by
        simpa only [Set.ofPred_forall] using
          isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
      have h2 : IsOpen {w : ι → ℝ | ∑ i, w i < T} :=
        isOpen_lt (continuous_sum_fn_pi Finset.univ _ fun i _ ↦ continuous_apply i) continuous_const
      exact h1.inter h2
    have hsub : {w : ι → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i < T} ⊆ domD T :=
      fun _ hw ↦ mem_domD_iff.2 ⟨fun i ↦ (hw.1 i).le, hw.2.le⟩
    exact interior_maximal hsub hopen ⟨hpos, hsum⟩

/-- Continuous bump supported on `[0, 1]` with integral `1`. -/
private def smoothBump (s : ℝ) : ℝ := max 0 (6 * s * (1 - s))

/-- Smooth `C¹` monotone ramp `φ(t) = ∫_0^t max(0, 6 s (1 - s)) ds` with `φ = 0` on `(-∞, 0]`
and `φ = 1` on `[1, ∞)`. -/
private noncomputable def smoothRamp (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, smoothBump s

private theorem continuous_smoothBump : Continuous smoothBump :=
  continuous_const.max
    ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))

private theorem hasDerivAt_smoothRamp (t : ℝ) : HasDerivAt smoothRamp (smoothBump t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_smoothBump.intervalIntegrable 0 t)
    (continuous_smoothBump.stronglyMeasurableAtFilter volume (nhds t))
    continuous_smoothBump.continuousAt

private theorem contDiff_smoothRamp : ContDiff ℝ 1 smoothRamp := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothRamp t).differentiableAt, ?_⟩
  have hd : deriv smoothRamp = smoothBump := funext fun t ↦ (hasDerivAt_smoothRamp t).deriv
  rw [hd]
  exact continuous_smoothBump

private theorem smoothRamp_eq_zero_of_le {t : ℝ} (ht : t ≤ 0) : smoothRamp t = 0 := by
  rw [smoothRamp]
  have hcongr : EqOn smoothBump (fun _ ↦ (0 : ℝ)) (uIcc 0 t) := fun s hs ↦ by
    rw [Set.uIcc_of_ge ht] at hs
    exact max_eq_left (by nlinarith [hs.2])
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

private theorem smoothRamp_one : smoothRamp 1 = 1 := by
  rw [smoothRamp]
  have hcongr : EqOn smoothBump (fun s ↦ 6 * s * (1 - s)) (uIcc 0 1) := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact max_eq_right (by nlinarith [hs.1, hs.2])
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ 3 * r ^ 2 - 2 * r ^ 3) (6 * s * (1 - s)) s := fun s _ ↦ by
    convert ((hasDerivAt_pow 2 s).const_mul 3).sub ((hasDerivAt_pow 3 s).const_mul 2) using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.mul continuous_id).mul
      (continuous_const.sub continuous_id)).intervalIntegrable 0 1)
  norm_num at h
  exact h

private theorem smoothRamp_eq_one_of_ge {t : ℝ} (ht : 1 ≤ t) : smoothRamp t = 1 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (continuous_smoothBump.intervalIntegrable (μ := volume) 0 1)
    (continuous_smoothBump.intervalIntegrable (μ := volume) 1 t)
  have htail : ∫ s in (1 : ℝ)..t, smoothBump s = 0 := by
    have hcongr : EqOn smoothBump (fun _ ↦ (0 : ℝ)) (uIcc 1 t) := fun s hs ↦ by
      rw [Set.uIcc_of_le ht] at hs
      exact max_eq_left (by nlinarith [hs.1])
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  rw [smoothRamp, ← hsplit, htail, add_zero]
  exact smoothRamp_one

private theorem smoothRamp_mem_Icc (t : ℝ) : smoothRamp t ∈ Icc (0 : ℝ) 1 := by
  by_cases h0 : t ≤ 0
  · rw [smoothRamp_eq_zero_of_le h0]; exact ⟨le_refl 0, zero_le_one⟩
  · by_cases h1 : 1 ≤ t
    · rw [smoothRamp_eq_one_of_ge h1]; exact ⟨zero_le_one, le_refl 1⟩
    · push Not at h0 h1
      have hge0 : 0 ≤ smoothRamp t :=
        intervalIntegral.integral_nonneg h0.le fun _ _ ↦ le_max_left _ _
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (continuous_smoothBump.intervalIntegrable (μ := volume) 0 t)
        (continuous_smoothBump.intervalIntegrable (μ := volume) t 1)
      have htail : 0 ≤ ∫ s in t..1, smoothBump s :=
        intervalIntegral.integral_nonneg h1.le fun _ _ ↦ le_max_left _ _
      have hle1 : smoothRamp t ≤ 1 := by
        rw [← smoothRamp_one, smoothRamp, smoothRamp, ← hsplit]
        linarith
      exact ⟨hge0, hle1⟩

/-- Line integral along a `C¹` two-segment corner `z → z + δ e_i → z + δ e_i + δ e_j`
parametrized via `smoothRamp`. -/
private theorem lineIntegral_smoothCorner [Nonempty κ] [DecidableEq ι] (η : ℝ)
    (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) (z : ι → ℝ) (i j : ι) (δ : ℝ) :
    let γ : ℝ → ι → ℝ := fun t ↦
      z + (δ * smoothRamp (2 * t)) • Pi.single i 1 + (δ * smoothRamp (2 * t - 1)) • Pi.single j 1
    ContDiff ℝ 1 γ ∧ γ 0 = z ∧ γ 1 = z + δ • Pi.single i 1 + δ • Pi.single j 1 ∧
    (∫ t in (0 : ℝ)..1, rankOneField η B h₀ v (γ t) * (u ⬝ᵥ deriv γ t)) =
      u i * (∫ s in (0 : ℝ)..δ, rankOneField η B h₀ v (z + s • Pi.single i 1)) +
      u j * (∫ t in (0 : ℝ)..δ,
        rankOneField η B h₀ v (z + δ • Pi.single i 1 + t • Pi.single j 1)) := by
  intro γ
  have hcd : ContDiff ℝ 1 γ :=
    (contDiff_const.add ((contDiff_const.mul (contDiff_smoothRamp.comp
      (contDiff_const.mul contDiff_id))).smul contDiff_const)).add
      ((contDiff_const.mul (contDiff_smoothRamp.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const))).smul contDiff_const)
  have h0 : γ 0 = z := by
    simp only [γ, mul_zero, zero_sub, smoothRamp_eq_zero_of_le (le_refl 0),
      smoothRamp_eq_zero_of_le (by norm_num : (-1 : ℝ) ≤ 0), zero_smul, add_zero]
  have h1 : γ 1 = z + δ • Pi.single i 1 + δ • Pi.single j 1 := by
    simp only [γ, mul_one, smoothRamp_eq_one_of_ge (by norm_num : (1 : ℝ) ≤ 2),
      smoothRamp_eq_one_of_ge (by norm_num : (1 : ℝ) ≤ 2 - 1)]
  have hderiv_γ (t : ℝ) :
      HasDerivAt γ
        ((δ * (smoothBump (2 * t) * 2)) • Pi.single i 1 +
          (δ * (smoothBump (2 * t - 1) * 2)) • Pi.single j 1) t := by
    have h1' : HasDerivAt (fun s ↦ δ * smoothRamp (2 * s)) (δ * (smoothBump (2 * t) * 2)) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul 2
      exact ((hasDerivAt_smoothRamp (2 * t)).comp t ha).const_mul δ
    have h2' : HasDerivAt (fun s ↦ δ * smoothRamp (2 * s - 1))
        (δ * (smoothBump (2 * t - 1) * 2)) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul 2).sub_const 1
      exact ((hasDerivAt_smoothRamp (2 * t - 1)).comp t ha).const_mul δ
    exact ((h1'.smul_const (Pi.single i (1 : ℝ))).const_add z).add
      (h2'.smul_const (Pi.single j (1 : ℝ)))
  have hcont_i : Continuous (fun t ↦ rankOneField η B h₀ v (γ t) * (u ⬝ᵥ deriv γ t)) := by
    have hd := (contDiff_one_iff_deriv.1 hcd).2
    refine ((continuous_rankOneField η B h₀ v).comp hcd.continuous).mul ?_
    simp only [dotProduct]
    exact continuous_sum_fn_pi Finset.univ _ fun k _ ↦
      continuous_const.mul ((continuous_apply k).comp hd)
  refine ⟨hcd, h0, h1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_i.intervalIntegrable 0 (1 / 2)) (hcont_i.intervalIntegrable (1 / 2) 1)]
  congr 1
  · let F₁ (s : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, rankOneField η B h₀ v (z + r • Pi.single i 1)
    have hcg₁ : Continuous (fun r : ℝ ↦ rankOneField η B h₀ v (z + r • Pi.single i 1)) :=
      (continuous_rankOneField η B h₀ v).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hF₁ (s : ℝ) : HasDerivAt F₁ (rankOneField η B h₀ v (z + s • Pi.single i 1)) s :=
      intervalIntegral.integral_hasDerivAt_right (hcg₁.intervalIntegrable 0 s)
        (hcg₁.stronglyMeasurableAtFilter volume (nhds s)) hcg₁.continuousAt
    have hcomp₁ : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun s ↦ u i * F₁ (δ * smoothRamp (2 * s)))
          (rankOneField η B h₀ v (γ t) * (u ⬝ᵥ deriv γ t)) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have h2t1 : 2 * t - 1 ≤ 0 := by linarith [ht.2]
      have hsr0 : smoothRamp (2 * t - 1) = 0 := smoothRamp_eq_zero_of_le h2t1
      have hsb0 : smoothBump (2 * t - 1) = 0 := max_eq_left (by nlinarith)
      have hγt : γ t = z + (δ * smoothRamp (2 * t)) • Pi.single i 1 := by
        simp [γ, hsr0]
      have hdγ : deriv γ t = (δ * (smoothBump (2 * t) * 2)) • Pi.single i 1 := by
        rw [(hderiv_γ t).deriv]; simp [hsb0]
      have ha : HasDerivAt (fun s : ℝ ↦ δ * smoothRamp (2 * s))
          (δ * (smoothBump (2 * t) * 2)) t := by
        have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul 2
        exact ((hasDerivAt_smoothRamp (2 * t)).comp t h2).const_mul δ
      have h : HasDerivAt (fun s ↦ u i * F₁ (δ * smoothRamp (2 * s)))
          (u i * (rankOneField η B h₀ v (z + (δ * smoothRamp (2 * t)) • Pi.single i 1) *
            (δ * (smoothBump (2 * t) * 2)))) t := by
        simpa only [Function.comp_def] using
          ((hF₁ (δ * smoothRamp (2 * t))).comp t ha).const_mul (u i)
      rw [hγt, hdγ, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
      refine h.congr_deriv ?_
      ring
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp₁
      (hcont_i.intervalIntegrable 0 (1 / 2))
    rw [hval]
    have h0' : smoothRamp (2 * (0 : ℝ)) = 0 := by
      rw [mul_zero]; exact smoothRamp_eq_zero_of_le (le_refl 0)
    have h1' : smoothRamp (2 * (1 / 2 : ℝ)) = 1 := by
      norm_num; exact smoothRamp_one
    rw [h0', h1', mul_zero, mul_one]
    simp [F₁]
  · let F₂ (s : ℝ) : ℝ :=
      ∫ r in (0 : ℝ)..s, rankOneField η B h₀ v (z + δ • Pi.single i 1 + r • Pi.single j 1)
    have hcg₂ : Continuous (fun r : ℝ ↦
        rankOneField η B h₀ v (z + δ • Pi.single i 1 + r • Pi.single j 1)) :=
      (continuous_rankOneField η B h₀ v).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hF₂ (s : ℝ) : HasDerivAt F₂
        (rankOneField η B h₀ v (z + δ • Pi.single i 1 + s • Pi.single j 1)) s :=
      intervalIntegral.integral_hasDerivAt_right (hcg₂.intervalIntegrable 0 s)
        (hcg₂.stronglyMeasurableAtFilter volume (nhds s)) hcg₂.continuousAt
    have hcomp₂ : ∀ t ∈ uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun s ↦ u j * F₂ (δ * smoothRamp (2 * s - 1)))
          (rankOneField η B h₀ v (γ t) * (u ⬝ᵥ deriv γ t)) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have h2t : 1 ≤ 2 * t := by linarith [ht.1]
      have hsr1 : smoothRamp (2 * t) = 1 := smoothRamp_eq_one_of_ge h2t
      have hsb0 : smoothBump (2 * t) = 0 := max_eq_left (by nlinarith)
      have hγt : γ t = z + δ • Pi.single i 1 + (δ * smoothRamp (2 * t - 1)) • Pi.single j 1 := by
        simp [γ, hsr1]
      have hdγ : deriv γ t = (δ * (smoothBump (2 * t - 1) * 2)) • Pi.single j 1 := by
        rw [(hderiv_γ t).deriv]; simp [hsb0]
      have ha : HasDerivAt (fun s : ℝ ↦ δ * smoothRamp (2 * s - 1))
          (δ * (smoothBump (2 * t - 1) * 2)) t := by
        have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
          simpa only [mul_one] using ((hasDerivAt_id' t).const_mul 2).sub_const 1
        exact ((hasDerivAt_smoothRamp (2 * t - 1)).comp t h2).const_mul δ
      have h : HasDerivAt (fun s ↦ u j * F₂ (δ * smoothRamp (2 * s - 1)))
          (u j * (rankOneField η B h₀ v
              (z + δ • Pi.single i 1 + (δ * smoothRamp (2 * t - 1)) • Pi.single j 1) *
            (δ * (smoothBump (2 * t - 1) * 2)))) t := by
        simpa only [Function.comp_def] using
          ((hF₂ (δ * smoothRamp (2 * t - 1))).comp t ha).const_mul (u j)
      rw [hγt, hdγ, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
      refine h.congr_deriv ?_
      ring
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp₂
      (hcont_i.intervalIntegrable (1 / 2) 1)
    rw [hval]
    have h0' : smoothRamp (2 * (1 / 2 : ℝ) - 1) = 0 := by
      norm_num; exact smoothRamp_eq_zero_of_le (le_refl 0)
    have h1' : smoothRamp (2 * (1 : ℝ) - 1) = 1 := by
      norm_num; exact smoothRamp_one
    rw [h0', h1', mul_zero, mul_one]
    simp [F₂]

/-- Given `g(z) = gBar (u ⬝ᵥ z)` on `domD T` (`0 ≤ T`), construct a globally `C¹` antiderivative `G`
whose derivative equals `gBar (u ⬝ᵥ z) = g(z)` for every `z ∈ domD T`. -/
private theorem exists_antideriv_of_factor [Nonempty κ] {T : ℝ} (hT : 0 ≤ T)
    (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (u : ι → ℝ) (v : κ → ℝ)
    {gBar : ℝ → ℝ} (hg : ∀ z ∈ domD T, rankOneField η B h₀ v z = gBar (u ⬝ᵥ z)) :
    ∃ G : ℝ → ℝ, (∀ s : ℝ, DifferentiableAt ℝ G s) ∧
      Continuous (deriv G) ∧
      ∀ z ∈ domD T, HasDerivAt G (rankOneField η B h₀ v z) (u ⬝ᵥ z) := by
  have hne : (domD (ι := ι) T).Nonempty := ⟨0, zero_mem_domD hT⟩
  have hcont_u : Continuous (fun z : ι → ℝ ↦ u ⬝ᵥ z) := by
    simp only [dotProduct]
    exact continuous_sum_fn_pi Finset.univ _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  obtain ⟨zMin, hzMin_mem, hzMin_le⟩ :=
    (isCompact_domD (ι := ι) T).exists_isMinOn hne hcont_u.continuousOn
  obtain ⟨zMax, hzMax_mem, hzMax_ge⟩ :=
    (isCompact_domD (ι := ι) T).exists_isMaxOn hne hcont_u.continuousOn
  set m := u ⬝ᵥ zMin
  set M := u ⬝ᵥ zMax
  have hmM : m ≤ M := hzMin_le hzMax_mem
  by_cases hEq : m = M
  · refine ⟨fun s ↦ rankOneField η B h₀ v zMin * s,
      fun s ↦ ((hasDerivAt_id' s).const_mul _).differentiableAt, ?_, fun z hz ↦ ?_⟩
    · have hd : deriv (fun s ↦ rankOneField η B h₀ v zMin * s) =
          fun _ ↦ rankOneField η B h₀ v zMin :=
        funext fun s ↦ by
          have h := ((hasDerivAt_id' s).const_mul (rankOneField η B h₀ v zMin)).deriv
          simpa only [mul_one] using h
      rw [hd]; exact continuous_const
    · have hzu : u ⬝ᵥ z = u ⬝ᵥ zMin :=
        le_antisymm (by change u ⬝ᵥ z ≤ m; rw [hEq]; exact hzMax_ge hz) (hzMin_le hz)
      have hgz : rankOneField η B h₀ v z = rankOneField η B h₀ v zMin := by
        rw [hg z hz, hg zMin hzMin_mem, hzu]
      rw [hgz]
      simpa only [mul_one] using (hasDerivAt_id' (u ⬝ᵥ z)).const_mul (rankOneField η B h₀ v zMin)
  · have hlt : m < M := lt_of_le_of_ne hmM hEq
    have hpos : 0 < M - m := sub_pos.2 hlt
    let clamp (s : ℝ) : ℝ := max m (min M s)
    let pt (s : ℝ) : ι → ℝ :=
      ((M - clamp s) / (M - m)) • zMin + ((clamp s - m) / (M - m)) • zMax
    have hpt_mem (s : ℝ) : pt s ∈ domD T := by
      have hc1 : m ≤ clamp s := le_max_left _ _
      have hc2 : clamp s ≤ M := max_le hmM (min_le_left _ _)
      refine convex_domD T hzMin_mem hzMax_mem (div_nonneg (by linarith) hpos.le)
        (div_nonneg (by linarith) hpos.le) ?_
      field_simp [hpos.ne']
      ring
    have hpt_dot (s : ℝ) : u ⬝ᵥ pt s = clamp s := by
      simp only [pt, dotProduct_add, dotProduct_smul, smul_eq_mul]
      change ((M - clamp s) / (M - m)) * m + ((clamp s - m) / (M - m)) * M = clamp s
      field_simp [hpos.ne']
      ring
    let f : ℝ → ℝ := fun s ↦ rankOneField η B h₀ v (pt s)
    have hf_cont : Continuous f := by
      have hclamp : Continuous clamp :=
        continuous_const.max (continuous_const.min continuous_id)
      have hpt_cont : Continuous pt :=
        (((continuous_const.sub hclamp).div_const _).smul continuous_const).add
          (((hclamp.sub continuous_const).div_const _).smul continuous_const)
      exact (continuous_rankOneField η B h₀ v).comp hpt_cont
    let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, f r
    have hG_deriv (s : ℝ) : HasDerivAt G (f s) s :=
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 s)
        (hf_cont.stronglyMeasurableAtFilter volume (nhds s)) hf_cont.continuousAt
    refine ⟨G, fun s ↦ (hG_deriv s).differentiableAt, ?_, fun z hz ↦ ?_⟩
    · have hd : deriv G = f := funext fun s ↦ (hG_deriv s).deriv
      rw [hd]; exact hf_cont
    · have hcl : clamp (u ⬝ᵥ z) = u ⬝ᵥ z := by
        dsimp only [clamp]
        rw [min_eq_right (hzMax_ge hz), max_eq_right (hzMin_le hz)]
      have hfeq : f (u ⬝ᵥ z) = rankOneField η B h₀ v z := by
        rw [hg z hz]
        dsimp only [f]
        rw [hg (pt (u ⬝ᵥ z)) (hpt_mem _), hpt_dot, hcl]
      rw [← hfeq]
      exact hG_deriv (u ⬝ᵥ z)

/-- **Theorem `thm:pathind` (Path-independent rank-one games, 4-way equivalence)**
(`main.tex:781-789`): for `u ≠ 0` and `η, T > 0`, on `domD T`, the four conditions are equivalent:
(i) `∫_γ g(z) uᵀ dz` over `C¹` paths in `domD T` depends only on endpoints;
(ii) `Ω(z) = 0` on `interior (domD T)`;
(iii) `∇g(z) ∈ span {u}` on `interior (domD T)`;
(iv) `∃ ḡ : ℝ → ℝ, ∀ z ∈ domD T, g(z) = ḡ(uᵀ z)`. -/
theorem pathInd_tfae [Nonempty ι] [Nonempty κ] {η T : ℝ} (hη : 0 < η) (hT : 0 < T)
    (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) {u : ι → ℝ} (hu : u ≠ 0) (v : κ → ℝ) :
    List.TFAE [
      (∀ γ₁ γ₂ : ℝ → ι → ℝ, ContDiff ℝ 1 γ₁ → ContDiff ℝ 1 γ₂ →
        MapsTo γ₁ (Icc 0 1) (domD T) → MapsTo γ₂ (Icc 0 1) (domD T) →
        γ₁ 0 = γ₂ 0 → γ₁ 1 = γ₂ 1 →
        (∫ t in (0 : ℝ)..1, rankOneField η B h₀ v (γ₁ t) * (u ⬝ᵥ deriv γ₁ t)) =
          ∫ t in (0 : ℝ)..1, rankOneField η B h₀ v (γ₂ t) * (u ⬝ᵥ deriv γ₂ t)),
      (∀ z ∈ interior (domD T), strategicCurvature η B h₀ u v z = 0),
      (∀ z ∈ interior (domD T), gradRankOneField η B h₀ v z ∈ Submodule.span ℝ {u}),
      (∃ gBar : ℝ → ℝ, ∀ z ∈ domD T, rankOneField η B h₀ v z = gBar (u ⬝ᵥ z))
    ] := by
  classical
  tfae_have 1 → 2 := by
    intro hpath z hz
    ext i j
    rw [Matrix.zero_apply]
    by_contra hne
    have hz_int : (∀ k, 0 < z k) ∧ ∑ k, z k < T := by rwa [interior_domD_eq T] at hz
    have hcont_Ω := continuous_strategicCurvature_entry η B h₀ u v i j
    have hpos_eps : 0 < |strategicCurvature η B h₀ u v z i j| / 2 :=
      half_pos (abs_pos.2 hne)
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.1 hcont_Ω.continuousAt _ hpos_eps
    set δ : ℝ := min (r / 2) ((T - ∑ k, z k) / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by linarith [hz_int.2])
    set ei : ι → ℝ := Pi.single i 1
    set ej : ι → ℝ := Pi.single j 1
    have hbox_mem : ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (0 : ℝ) δ, z + s • ei + t • ej ∈ domD T := by
      intro s hs t ht
      refine mem_domD_iff.2 ⟨fun k ↦ ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hi_nn : 0 ≤ s * ei k :=
          mul_nonneg hs.1 (by dsimp [ei]; by_cases hk : k = i <;> simp [hk])
        have hj_nn : 0 ≤ t * ej k :=
          mul_nonneg ht.1 (by dsimp [ej]; by_cases hk : k = j <;> simp [hk])
        linarith [hz_int.1 k]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        have hsum_ei : ∑ k : ι, ei k = 1 := by simp [ei]
        have hsum_ej : ∑ k : ι, ej k = 1 := by simp [ej]
        rw [hsum_ei, hsum_ej, mul_one, mul_one]
        have hδ_le : δ ≤ (T - ∑ k, z k) / 4 := min_le_right _ _
        linarith [hs.2, ht.2]
    obtain ⟨hcd1, h10, h11, hI1⟩ := lineIntegral_smoothCorner η B h₀ u v z i j δ
    obtain ⟨hcd2, h20, h21, hI2⟩ := lineIntegral_smoothCorner η B h₀ u v z j i δ
    let γ₁ : ℝ → ι → ℝ := fun t ↦
      z + (δ * smoothRamp (2 * t)) • Pi.single i 1 + (δ * smoothRamp (2 * t - 1)) • Pi.single j 1
    let γ₂ : ℝ → ι → ℝ := fun t ↦
      z + (δ * smoothRamp (2 * t)) • Pi.single j 1 + (δ * smoothRamp (2 * t - 1)) • Pi.single i 1
    have hmaps1 : MapsTo γ₁ (Icc 0 1) (domD T) := fun t _ ↦
      hbox_mem _ ⟨mul_nonneg hδ_pos.le (smoothRamp_mem_Icc _).1,
          by nlinarith [(smoothRamp_mem_Icc (2 * t)).2]⟩
        _ ⟨mul_nonneg hδ_pos.le (smoothRamp_mem_Icc _).1,
          by nlinarith [(smoothRamp_mem_Icc (2 * t - 1)).2]⟩
    have hmaps2 : MapsTo γ₂ (Icc 0 1) (domD T) := fun t _ ↦ by
      have hcomm : γ₂ t = z + (δ * smoothRamp (2 * t - 1)) • ei +
          (δ * smoothRamp (2 * t)) • ej := by simp only [γ₂, ei, ej]; abel
      rw [hcomm]
      exact hbox_mem _ ⟨mul_nonneg hδ_pos.le (smoothRamp_mem_Icc _).1,
          by nlinarith [(smoothRamp_mem_Icc (2 * t - 1)).2]⟩
        _ ⟨mul_nonneg hδ_pos.le (smoothRamp_mem_Icc _).1,
          by nlinarith [(smoothRamp_mem_Icc (2 * t)).2]⟩
    have heq_0 : γ₁ 0 = γ₂ 0 := h10.trans h20.symm
    have heq_1 : γ₁ 1 = γ₂ 1 := by
      change (fun t ↦ z + (δ * smoothRamp (2 * t)) • Pi.single i 1 +
          (δ * smoothRamp (2 * t - 1)) • Pi.single j 1) 1 =
        (fun t ↦ z + (δ * smoothRamp (2 * t)) • Pi.single j 1 +
          (δ * smoothRamp (2 * t - 1)) • Pi.single i 1) 1
      rw [h11, h21]; abel
    have heq_int := hpath γ₁ γ₂ hcd1 hcd2 hmaps1 hmaps2 heq_0 heq_1
    let A : Matrix ι κ ℝ := Matrix.vecMulVec u v - B
    have hAB : IsRankOneFactorization A B u v := by
      rw [isRankOneFactorization_iff]; simp [A]
    have hswap := adjacent_swap_identity hη hAB h₀ z i j hδ_pos.le hδ_pos.le
    have hswap_zero : swapDiff η A B h₀ z i j δ δ = 0 := by
      rw [swapDiff_eq,
        pureBlockReward_rankOne hη hAB h₀ z i δ,
        pureBlockReward_rankOne hη hAB h₀ (z + δ • Pi.single i 1) j δ,
        pureBlockReward_rankOne hη hAB h₀ z j δ,
        pureBlockReward_rankOne hη hAB h₀ (z + δ • Pi.single j 1) i δ]
      have hcomm : z + δ • Pi.single i (1 : ℝ) + δ • Pi.single j 1 =
          z + δ • Pi.single j 1 + δ • Pi.single i 1 := by abel
      rw [hcomm]
      linarith [heq_int, hI1, hI2]
    rw [hswap_zero] at hswap
    have hbox_dist : ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (0 : ℝ) δ,
        dist (z + s • ei + t • ej) z < r := by
      intro s hs t ht
      rw [dist_pi_lt_iff hr_pos]
      intro k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq]
      have hsub_z : z k + s * ei k + t * ej k - z k = s * ei k + t * ej k := by ring
      rw [hsub_z]
      have hδr : δ ≤ r / 2 := min_le_left _ _
      by_cases hki : k = i <;> by_cases hkj : k = j
      · subst hki; subst hkj
        exact absurd (strategicCurvature_diag η B h₀ u v z k) hne
      · subst hki
        simp [ei, ej, Pi.single_eq_of_ne hkj, abs_of_nonneg hs.1]
        linarith [hs.2]
      · subst hkj
        simp [ei, ej, Pi.single_eq_of_ne hki, abs_of_nonneg ht.1]
        linarith [ht.2]
      · simp [ei, ej, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, hr_pos]
    have hcont_Ω_prod : Continuous (Function.uncurry fun s t : ℝ ↦
        strategicCurvature η B h₀ u v (z + s • ei + t • ej) i j) :=
      hcont_Ω.comp ((continuous_const.add (continuous_fst.smul continuous_const)).add
        (continuous_snd.smul continuous_const))
    have hcont_Ω_slice (s : ℝ) : Continuous (fun t : ℝ ↦
        strategicCurvature η B h₀ u v (z + s • ei + t • ej) i j) :=
      hcont_Ω_prod.comp (continuous_const.prodMk continuous_id)
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hle : ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (0 : ℝ) δ,
          strategicCurvature η B h₀ u v (z + s • ei + t • ej) i j ≤
            strategicCurvature η B h₀ u v z i j / 2 := by
        intro s hs t ht
        have hd := hr_ball (hbox_dist s hs t ht)
        rw [Real.dist_eq, abs_of_neg hneg] at hd
        linarith [(abs_lt.1 hd).2]
      have hint_le : (∫ s in (0 : ℝ)..δ, ∫ t in (0 : ℝ)..δ,
          strategicCurvature η B h₀ u v (z + s • ei + t • ej) i j) ≤
          δ ^ 2 * (strategicCurvature η B h₀ u v z i j / 2) := by
        have h1 : ∀ s ∈ Icc (0 : ℝ) δ,
            (∫ t in (0 : ℝ)..δ, strategicCurvature η B h₀ u v (z + s • ei + t • ej) i j) ≤
              δ * (strategicCurvature η B h₀ u v z i j / 2) := fun s hs ↦ by
          have h := intervalIntegral.integral_mono_on hδ_pos.le
            ((hcont_Ω_slice s).intervalIntegrable (μ := volume) 0 δ) intervalIntegrable_const
            (fun t ht ↦ hle s hs t ht)
          simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
          linarith
        have hco : Continuous (fun s ↦ ∫ t in (0 : ℝ)..δ,
            strategicCurvature η B h₀ u v (z + s • ei + t • ej) i j) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_Ω_prod 0 δ
        have h := intervalIntegral.integral_mono_on hδ_pos.le
          (hco.intervalIntegrable (μ := volume) 0 δ) intervalIntegrable_const h1
        simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
        linarith [show δ * (δ * (strategicCurvature η B h₀ u v z i j / 2)) =
          δ ^ 2 * (strategicCurvature η B h₀ u v z i j / 2) by ring]
      have hneg_sq : δ ^ 2 * (strategicCurvature η B h₀ u v z i j / 2) < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_pos hδ_pos) (by linarith)
      linarith [hswap, hint_le, hneg_sq]
    · have hge : ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (0 : ℝ) δ,
          strategicCurvature η B h₀ u v z i j / 2 ≤
            strategicCurvature η B h₀ u v (z + s • ei + t • ej) i j := by
        intro s hs t ht
        have hd := hr_ball (hbox_dist s hs t ht)
        rw [Real.dist_eq, abs_of_pos hpos] at hd
        linarith [(abs_lt.1 hd).1]
      have hint_ge : δ ^ 2 * (strategicCurvature η B h₀ u v z i j / 2) ≤
          (∫ s in (0 : ℝ)..δ, ∫ t in (0 : ℝ)..δ,
            strategicCurvature η B h₀ u v (z + s • ei + t • ej) i j) := by
        have h1 : ∀ s ∈ Icc (0 : ℝ) δ,
            δ * (strategicCurvature η B h₀ u v z i j / 2) ≤
              (∫ t in (0 : ℝ)..δ, strategicCurvature η B h₀ u v (z + s • ei + t • ej) i j) :=
          fun s hs ↦ by
            have h := intervalIntegral.integral_mono_on hδ_pos.le intervalIntegrable_const
              ((hcont_Ω_slice s).intervalIntegrable (μ := volume) 0 δ) (fun t ht ↦ hge s hs t ht)
            simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
            linarith
        have hco : Continuous (fun s ↦ ∫ t in (0 : ℝ)..δ,
            strategicCurvature η B h₀ u v (z + s • ei + t • ej) i j) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_Ω_prod 0 δ
        have h := intervalIntegral.integral_mono_on hδ_pos.le intervalIntegrable_const
          (hco.intervalIntegrable (μ := volume) 0 δ) h1
        simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
        linarith [show δ * (δ * (strategicCurvature η B h₀ u v z i j / 2)) =
          δ ^ 2 * (strategicCurvature η B h₀ u v z i j / 2) by ring]
      have hpos_sq : 0 < δ ^ 2 * (strategicCurvature η B h₀ u v z i j / 2) :=
        mul_pos (sq_pos_of_pos hδ_pos) (half_pos hpos)
      linarith [hswap, hint_ge, hpos_sq]
  tfae_have 2 → 3 := by
    intro hΩ z hz
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
    rw [Submodule.mem_span_singleton]
    refine ⟨gradRankOneField η B h₀ v z k / u k, ?_⟩
    funext i
    have h0 := congrFun (congrFun (hΩ z hz) i) k
    rw [Matrix.zero_apply, strategicCurvature_apply] at h0
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_comm, eq_div_iff hk]
    linarith
  tfae_have 3 → 4 := by
    intro hspan
    have hint_eq : ∀ z₁ ∈ interior (domD T), ∀ z₂ ∈ interior (domD T),
        u ⬝ᵥ z₁ = u ⬝ᵥ z₂ → rankOneField η B h₀ v z₁ = rankOneField η B h₀ v z₂ := by
      intro z₁ hz₁ z₂ hz₂ hdot
      let φ (t : ℝ) : ℝ := rankOneField η B h₀ v (z₁ + t • (z₂ - z₁))
      have hconv : Convex ℝ (interior (domD (ι := ι) T)) := (convex_domD T).interior
      have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ 0 t := by
        intro t ht
        have hpt : z₁ + t • (z₂ - z₁) ∈ interior (domD T) := by
          have heq : z₁ + t • (z₂ - z₁) = (1 - t) • z₁ + t • z₂ := by
            ext i; simp; ring
          rw [heq]
          exact hconv hz₁ hz₂ (by linarith [ht.2]) ht.1 (by ring)
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hspan _ hpt)
        have hd := hasDerivAt_rankOneField_line η B h₀ v z₁ (z₂ - z₁) t
        have hzero : (z₂ - z₁) ⬝ᵥ gradRankOneField η B h₀ v (z₁ + t • (z₂ - z₁)) = 0 := by
          rw [← hc, dotProduct_smul, smul_eq_mul, dotProduct_comm, dotProduct_sub, hdot, sub_self,
            mul_zero]
        simpa only [φ, hzero] using hd
      have hftc : φ 1 - φ 0 = 0 := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hderiv t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
          intervalIntegrable_const
        simpa only [intervalIntegral.integral_zero] using h.symm
      have hφ1 : φ 1 = rankOneField η B h₀ v z₂ := by simp [φ]
      have hφ0 : φ 0 = rankOneField η B h₀ v z₁ := by simp [φ]
      linarith
    let zInt : ι → ℝ := fun _ ↦ T / (2 * (Fintype.card ι : ℝ))
    have hzInt : zInt ∈ interior (domD T) := by
      rw [interior_domD_eq T]
      have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
      refine ⟨fun _ ↦ by positivity, ?_⟩
      simp only [zInt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard.ne']
      linarith
    have hdom_eq : ∀ z₁ ∈ domD T, ∀ z₂ ∈ domD T,
        u ⬝ᵥ z₁ = u ⬝ᵥ z₂ → rankOneField η B h₀ v z₁ = rankOneField η B h₀ v z₂ := by
      intro z₁ hz₁ z₂ hz₂ hdot
      have hseq : ∀ n : ℕ,
          rankOneField η B h₀ v ((1 - (1 / ((n : ℝ) + 2))) • z₁ + (1 / ((n : ℝ) + 2)) • zInt) =
            rankOneField η B h₀ v
              ((1 - (1 / ((n : ℝ) + 2))) • z₂ + (1 / ((n : ℝ) + 2)) • zInt) := by
        intro n
        set lam : ℝ := 1 / ((n : ℝ) + 2)
        have hlam0 : 0 < lam := by positivity
        have hlam1 : lam < 1 := by rw [div_lt_one (by positivity)]; linarith
        have hmem_int : ∀ z ∈ domD T, (1 - lam) • z + lam • zInt ∈ interior (domD T) := by
          intro z hz
          rw [interior_domD_eq T]
          have hzi : (∀ k, 0 < zInt k) ∧ ∑ k, zInt k < T := by
            rwa [interior_domD_eq T] at hzInt
          refine ⟨fun i ↦ ?_, ?_⟩
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            nlinarith [(mem_domD_iff.1 hz).1 i, hzi.1 i]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum]
            nlinarith [(mem_domD_iff.1 hz).2, hzi.2]
        refine hint_eq _ (hmem_int z₁ hz₁) _ (hmem_int z₂ hz₂) ?_
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hdot]
      have hlim (z : ι → ℝ) : Filter.Tendsto
          (fun n : ℕ ↦ rankOneField η B h₀ v
            ((1 - (1 / ((n : ℝ) + 2))) • z + (1 / ((n : ℝ) + 2)) • zInt))
          Filter.atTop (nhds (rankOneField η B h₀ v z)) := by
        have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
          have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (Filter.tendsto_add_atTop_nat 1)
          refine h.congr fun n ↦ ?_
          simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
          ring
        have hpt : Filter.Tendsto
            (fun n : ℕ ↦ (1 - (1 / ((n : ℝ) + 2))) • z + (1 / ((n : ℝ) + 2)) • zInt)
            Filter.atTop (nhds z) := by
          have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).smul_const z
          have h2 := hinv.smul_const zInt
          simpa only [sub_zero, one_smul, zero_smul, add_zero] using h1.add h2
        exact ((continuous_rankOneField η B h₀ v).tendsto z).comp hpt
      exact tendsto_nhds_unique (hlim z₁) ((hlim z₂).congr fun n ↦ (hseq n).symm)
    refine ⟨fun s ↦ if h : ∃ z ∈ domD T, u ⬝ᵥ z = s then rankOneField η B h₀ v h.choose else 0,
      fun z hz ↦ ?_⟩
    have hex : ∃ w ∈ domD T, u ⬝ᵥ w = u ⬝ᵥ z := ⟨z, hz, rfl⟩
    dsimp only
    rw [dite_eq_left hex]
    exact hdom_eq z hz hex.choose hex.choose_spec.1 hex.choose_spec.2.symm
  tfae_have 4 → 1 := by
    rintro ⟨gBar, hg⟩ γ₁ γ₂ hcd1 hcd2 hm1 hm2 h0 h1
    obtain ⟨G, _, _, hG_deriv⟩ := exists_antideriv_of_factor hT.le η B h₀ u v hg
    have heval (γ : ℝ → ι → ℝ) (hcd : ContDiff ℝ 1 γ) (hm : MapsTo γ (Icc 0 1) (domD T)) :
        (∫ t in (0 : ℝ)..1, rankOneField η B h₀ v (γ t) * (u ⬝ᵥ deriv γ t)) =
          G (u ⬝ᵥ γ 1) - G (u ⬝ᵥ γ 0) := by
      have hd_dot (t : ℝ) : HasDerivAt (fun s ↦ u ⬝ᵥ γ s) (u ⬝ᵥ deriv γ t) t := by
        have hγd : HasDerivAt γ (deriv γ t) t :=
          (hcd.differentiable (by norm_num)).differentiableAt.hasDerivAt
        have hdot_eq : (fun z : ι → ℝ ↦ u ⬝ᵥ z) = (dotCLM u) :=
          funext fun z ↦ by simp [dotCLM_apply, dotProduct_comm]
        have hdot : HasFDerivAt (fun z : ι → ℝ ↦ u ⬝ᵥ z) (dotCLM u) (γ t) := by
          rw [hdot_eq]; exact (dotCLM u).hasFDerivAt
        simpa only [Function.comp_def, dotCLM_apply, dotProduct_comm] using
          hdot.comp_hasDerivAt t hγd
      have hderiv (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
          HasDerivAt (fun s ↦ G (u ⬝ᵥ γ s))
            (rankOneField η B h₀ v (γ t) * (u ⬝ᵥ deriv γ t)) t := by
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact (hG_deriv (γ t) (hm ht)).comp t (hd_dot t)
      have hcont : Continuous (fun t ↦ rankOneField η B h₀ v (γ t) * (u ⬝ᵥ deriv γ t)) := by
        have hd := (contDiff_one_iff_deriv.1 hcd).2
        refine ((continuous_rankOneField η B h₀ v).comp hcd.continuous).mul ?_
        simp only [dotProduct]
        exact continuous_sum_fn_pi Finset.univ _ fun k _ ↦
          continuous_const.mul ((continuous_apply k).comp hd)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    rw [heval γ₁ hcd1 hm1, heval γ₂ hcd2 hm2, h0, h1]
  tfae_finish

/-- **Theorem `thm:pathind` (Value reduction `eq:pathind-value` and constant-strategy optimality)**
(`main.tex:790-802`): whenever `g(z) = ḡ(uᵀ z)` on `domD T` and `G' = ḡ` on `uᵀ '' domD T`,
every admissible strategy earns `Φ_η(h⁰) - Φ_η(h⁰ + Bᵀ q) + G(uᵀ q) - G(0)` (where `q = z_x(T)`),
the maximum over `q ∈ T Δ_ι` is attained, equals `R*_cont = R*_const`, and is achieved by the
constant strategy `q* / T`. -/
theorem pathInd_optContValue_eq [Nonempty ι] [Nonempty κ] {η T : ℝ} (hη : 0 < η) (hT : 0 < T)
    {A B : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} (hAB : IsRankOneFactorization A B u v)
    (h₀ : κ → ℝ) {gBar G : ℝ → ℝ}
    (hg : ∀ z ∈ domD T, rankOneField η B h₀ v z = gBar (u ⬝ᵥ z))
    (hG : ∀ z ∈ domD T, HasDerivAt G (gBar (u ⬝ᵥ z)) (u ⬝ᵥ z)) :
    let obj (q : ι → ℝ) : ℝ :=
      logPartition η h₀ - logPartition η (h₀ + Bᵀ *ᵥ q) + G (u ⬝ᵥ q) - G 0
    (∀ x : ℝ → ι → ℝ, IsAdmissibleStrategy T x →
      contReward η h₀ T A B x = obj (cumPlay x T)) ∧
    IsGreatest (obj '' scaledSimplex T) (optContValue η h₀ T A B) ∧
    optConstValue η h₀ T A B = optContValue η h₀ T A B ∧
    ∃ qStar ∈ scaledSimplex T,
      IsAdmissibleStrategy T (constStrategy (T⁻¹ • qStar)) ∧
      contReward η h₀ T A B (constStrategy (T⁻¹ • qStar)) = optContValue η h₀ T A B := by
  intro obj
  have hval_adm : ∀ x : ℝ → ι → ℝ, IsAdmissibleStrategy T x →
      contReward η h₀ T A B x = obj (cumPlay x T) := by
    intro x hx
    rw [rankOne_decomposition_field hη hT.le hAB h₀ hx]
    set Mv : ℝ := ∑ j : κ, |v j|
    have hMv_nn : 0 ≤ Mv := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hg_bound : ∀ z ∈ domD T, |gBar (u ⬝ᵥ z)| ≤ Mv := by
      intro z hz
      rw [← hg z hz, rankOneField_eq, stateStrategy_eq, dotProduct]
      calc |∑ j : κ, v j * softmax η (h₀ + Bᵀ *ᵥ z) j|
          ≤ ∑ j : κ, |v j * softmax η (h₀ + Bᵀ *ᵥ z) j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : κ, |v j| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (softmax_nonneg η _ j)]
            exact mul_le_of_le_one_right (abs_nonneg _) (softmax_le_one η _ j)
    have hI_conv : Convex ℝ ((fun z : ι → ℝ ↦ u ⬝ᵥ z) '' domD T) := by
      let L : (ι → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun z ↦ u ⬝ᵥ z
          map_add' := fun x y ↦ dotProduct_add u x y
          map_smul' := fun c x ↦ by simp [dotProduct_smul] }
      exact (convex_domD T).linear_image L
    have hG_lip : LipschitzOnWith Mv.toNNReal G ((fun z : ι → ℝ ↦ u ⬝ᵥ z) '' domD T) := by
      refine hI_conv.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := gBar) ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact (hG z hz).hasDerivWithinAt
      · rintro _ ⟨z, hz, rfl⟩
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hMv_nn, Real.norm_eq_abs]
        exact hg_bound z hz
    have hdot_lip : LipschitzWith (∑ i : ι, |u i|).toNNReal (fun z : ι → ℝ ↦ u ⬝ᵥ z) := by
      have hunn : 0 ≤ ∑ i : ι, |u i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      rw [lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal _ hunn]
      intro z₁ z₂
      rw [Real.dist_eq, ← dotProduct_sub]
      calc |∑ i : ι, u i * (z₁ i - z₂ i)|
          ≤ ∑ i : ι, |u i * (z₁ i - z₂ i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : ι, |u i| * |z₁ i - z₂ i| := by simp_rw [abs_mul]
        _ ≤ ∑ i : ι, |u i| * dist z₁ z₂ := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (by rw [← Real.dist_eq]; exact dist_le_pi_dist z₁ z₂ i)
              (abs_nonneg _)
        _ = (∑ i : ι, |u i|) * dist z₁ z₂ := by rw [← Finset.sum_mul]
    have hcomp_lip : LipschitzOnWith (Mv.toNNReal * ((∑ i : ι, |u i|).toNNReal * 1))
        (fun t : ℝ ↦ G (u ⬝ᵥ cumPlay x t)) (uIcc (0 : ℝ) T) := by
      rw [Set.uIcc_of_le hT.le]
      have hinner : LipschitzOnWith ((∑ i : ι, |u i|).toNNReal * 1)
          (fun t : ℝ ↦ u ⬝ᵥ cumPlay x t) (Icc (0 : ℝ) T) :=
        hdot_lip.comp_lipschitzOnWith (lipschitzOnWith_cumPlay hx)
      exact hG_lip.comp hinner fun t ht ↦ ⟨cumPlay x t, cumPlay_mem_domD hx ht.1 ht.2, rfl⟩
    have hac : AbsolutelyContinuousOnInterval (fun t ↦ G (u ⬝ᵥ cumPlay x t)) 0 T :=
      hcomp_lip.absolutelyContinuousOnInterval
    have hae_deriv : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) T →
        deriv (fun s ↦ G (u ⬝ᵥ cumPlay x s)) t =
          (u ⬝ᵥ x t) * rankOneField η B h₀ v (cumPlay x t) := by
      filter_upwards [ae_hasDerivAt_cumPlay hT.le hx] with t ht htmem
      have htm : t ∈ Icc (0 : ℝ) T := by
        rw [uIoc_of_le hT.le] at htmem; exact ⟨htmem.1.le, htmem.2⟩
      have hcum_d : HasDerivAt (cumPlay x) (x t) t := ht (uIoc_subset_uIcc htmem)
      have hdot_d : HasDerivAt (fun s ↦ u ⬝ᵥ cumPlay x s) (u ⬝ᵥ x t) t := by
        have hdot_eq : (fun z : ι → ℝ ↦ u ⬝ᵥ z) = (dotCLM u) :=
          funext fun z ↦ by simp [dotCLM_apply, dotProduct_comm]
        have hdot : HasFDerivAt (fun z : ι → ℝ ↦ u ⬝ᵥ z) (dotCLM u) (cumPlay x t) := by
          rw [hdot_eq]; exact (dotCLM u).hasFDerivAt
        simpa only [Function.comp_def, dotCLM_apply, dotProduct_comm] using
          hdot.comp_hasDerivAt t hcum_d
      have hGd : HasDerivAt (fun s ↦ G (u ⬝ᵥ cumPlay x s))
          (gBar (u ⬝ᵥ cumPlay x t) * (u ⬝ᵥ x t)) t :=
        (hG (cumPlay x t) (cumPlay_mem_domD hx htm.1 htm.2)).comp t hdot_d
      rw [hGd.deriv, hg (cumPlay x t) (cumPlay_mem_domD hx htm.1 htm.2), mul_comm]
    have hint_eq : (∫ t in (0 : ℝ)..T, (u ⬝ᵥ x t) * rankOneField η B h₀ v (cumPlay x t)) =
        G (u ⬝ᵥ cumPlay x T) - G 0 := by
      rw [← intervalIntegral.integral_congr_ae hae_deriv]
      simpa only [cumPlay_zero, dotProduct_zero] using hac.integral_deriv_eq_sub
    rw [hint_eq]
    dsimp only [obj]
    ring
  have hconst_reach : ∀ q ∈ scaledSimplex T,
      IsAdmissibleStrategy T (constStrategy (T⁻¹ • q)) ∧
      contReward η h₀ T A B (constStrategy (T⁻¹ • q)) = obj q := by
    intro q hq
    have hadm : IsAdmissibleStrategy T (constStrategy (T⁻¹ • q)) :=
      isAdmissibleStrategy_constStrategy (inv_smul_isMixedStrategy hT hq)
    refine ⟨hadm, ?_⟩
    rw [hval_adm _ hadm, cumPlay_constStrategy, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
  have hcont_obj : ContinuousOn obj (scaledSimplex T) := by
    have hcont_G_on : ContinuousOn (fun q : ι → ℝ ↦ G (u ⬝ᵥ q)) (scaledSimplex T) := by
      have hG_cont_I : ContinuousOn G ((fun z : ι → ℝ ↦ u ⬝ᵥ z) '' domD T) := by
        rintro _ ⟨z, hz, rfl⟩
        exact (hG z hz).continuousAt.continuousWithinAt
      have hdot_cont : Continuous (fun q : ι → ℝ ↦ u ⬝ᵥ q) := by
        simp only [dotProduct]
        exact continuous_sum_fn_pi Finset.univ _ fun i _ ↦ continuous_const.mul (continuous_apply i)
      exact hG_cont_I.comp hdot_cont.continuousOn fun q hq ↦
        ⟨q, scaledSimplex_subset_domD T hq, rfl⟩
    have hcont_phi : Continuous (fun q : ι → ℝ ↦ logPartition η (h₀ + Bᵀ *ᵥ q)) :=
      (continuous_logPartition η).comp (continuous_affineState B h₀)
    exact ((continuousOn_const.sub hcont_phi.continuousOn).add hcont_G_on).sub continuousOn_const
  obtain ⟨qStar, hqStar_mem, hqStar_max⟩ :=
    (isCompact_scaledSimplex (ι := ι) T).exists_isMaxOn (nonempty_scaledSimplex hT.le) hcont_obj
  have hopt_eq : optContValue η h₀ T A B = obj qStar := by
    apply le_antisymm
    · refine optContValue_le η h₀ T A B fun x hx ↦ ?_
      rw [hval_adm x hx]
      exact hqStar_max (cumPlay_end_mem_scaledSimplex hT.le hx)
    · have hreach := hconst_reach qStar hqStar_mem
      rw [← hreach.2]
      exact contReward_le_optContValue hT.le η h₀ A B hreach.1
  have hconst_eq : optConstValue η h₀ T A B = optContValue η h₀ T A B := by
    apply le_antisymm (optConstValue_le_optContValue hT.le η h₀ A B)
    rw [hopt_eq, ← (hconst_reach qStar hqStar_mem).2]
    exact constReward_le_optConstValue hT.le η h₀ A B (inv_smul_isMixedStrategy hT hqStar_mem)
  refine ⟨hval_adm, ⟨⟨qStar, hqStar_mem, hopt_eq.symm⟩, ?_⟩, hconst_eq,
    qStar, hqStar_mem, (hconst_reach qStar hqStar_mem).1,
    (hconst_reach qStar hqStar_mem).2.trans hopt_eq.symm⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [hopt_eq]
  exact hqStar_max hq

/-- **Corollary `cor:vconstant` (Column-independent rank-one component)** (`eq:vconstant`,
`main.tex:810-822`): if `v = fun _ ↦ c`, then `g(z) = c`, the value reduces to maximizing
`Φ_η(h⁰) - Φ_η(h⁰ + Bᵀ q) + c (uᵀ q)` over `q ∈ T Δ_ι`, and that objective is globally concave. -/
theorem cor_vconstant [Nonempty ι] [Nonempty κ] {η T : ℝ} (hη : 0 < η) (hT : 0 < T)
    {A B : Matrix ι κ ℝ} {u : ι → ℝ} {c : ℝ}
    (hAB : IsRankOneFactorization A B u (fun _ ↦ c)) (h₀ : κ → ℝ) :
    let obj (q : ι → ℝ) : ℝ :=
      logPartition η h₀ - logPartition η (h₀ + Bᵀ *ᵥ q) + c * (u ⬝ᵥ q)
    (∀ z : ι → ℝ, rankOneField η B h₀ (fun _ ↦ c) z = c) ∧
    IsGreatest (obj '' scaledSimplex T) (optContValue η h₀ T A B) ∧
    ConcaveOn ℝ (Set.univ : Set (ι → ℝ)) obj := by
  intro obj
  have hg : ∀ z : ι → ℝ, rankOneField η B h₀ (fun _ ↦ c) z = c := fun z ↦ by
    rw [rankOneField_eq, dotProduct, ← Finset.mul_sum, stateStrategy_eq, sum_softmax, mul_one]
  have hpath := pathInd_optContValue_eq hη hT hAB h₀ (gBar := fun _ ↦ c) (G := fun s ↦ c * s)
    (fun z _ ↦ hg z) (fun z _ ↦ by simpa only [mul_one] using (hasDerivAt_id' (u ⬝ᵥ z)).const_mul c)
  have hobj_eq : (fun q : ι → ℝ ↦
      logPartition η h₀ - logPartition η (h₀ + Bᵀ *ᵥ q) + c * (u ⬝ᵥ q) - c * 0) = obj := by
    funext q; simp [obj]
  refine ⟨hg, ?_, ?_⟩
  · simpa only [hobj_eq] using hpath.2.1
  · refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ ?_⟩
    have haff : h₀ + Bᵀ *ᵥ (a • q₁ + b • q₂) =
        a • (h₀ + Bᵀ *ᵥ q₁) + b • (h₀ + Bᵀ *ᵥ q₂) := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_smul]
      linear_combination (h₀ j) * hab.symm
    have hconv := (convexOn_logPartition (κ := κ) hη).2 (Set.mem_univ (h₀ + Bᵀ *ᵥ q₁))
      (Set.mem_univ (h₀ + Bᵀ *ᵥ q₂)) ha hb hab
    simp only [obj, smul_eq_mul, haff, dotProduct_add, dotProduct_smul] at hconv ⊢
    have hlin : a * logPartition η h₀ + b * logPartition η h₀ = logPartition η h₀ := by
      rw [← add_mul, hab, one_mul]
    linarith

end PathIndependence

/-- Centering projection `P = I_m - (1 / m) 1 1ᵀ` (`cor:onedim`, `main.tex:826`). -/
noncomputable def centeringProj (κ : Type*) [Fintype κ] [DecidableEq κ] : Matrix κ κ ℝ :=
  (1 : Matrix κ κ ℝ) - Matrix.of fun _ _ ↦ (Fintype.card κ : ℝ)⁻¹

/-- Entry formula for `centeringProj`. -/
theorem centeringProj_apply (κ : Type*) [Fintype κ] [DecidableEq κ] (j k : κ) :
    centeringProj κ j k = (if j = k then 1 else 0) - (Fintype.card κ : ℝ)⁻¹ := by
  rw [centeringProj, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]

section OneDimState

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Corollary `cor:onedim` (One-dimensional learner state)** (`main.tex:824-839`):
if `B * P = u wᵀ`, then `g(z)` depends only on `uᵀ z`, so `thm:pathind` applies (including
vanishing curvature and constant-strategy optimality). -/
theorem cor_onedim [Nonempty ι] [Nonempty κ] [DecidableEq κ] {η T : ℝ} (hη : 0 < η) (hT : 0 < T)
    {A B : Matrix ι κ ℝ} {u : ι → ℝ} {v w : κ → ℝ} (hAB : IsRankOneFactorization A B u v)
    (h₀ : κ → ℝ) (hBP : B * centeringProj κ = Matrix.vecMulVec u w) :
    let gBar (s : ℝ) : ℝ := v ⬝ᵥ softmax η (centeringProj κ *ᵥ h₀ + s • w)
    (∀ z : ι → ℝ, rankOneField η B h₀ v z = gBar (u ⬝ᵥ z)) ∧
    (∀ z : ι → ℝ, strategicCurvature η B h₀ u v z = 0) ∧
    optConstValue η h₀ T A B = optContValue η h₀ T A B := by
  classical
  intro gBar
  have hP_symm : (centeringProj κ)ᵀ = centeringProj κ := by
    ext j k
    simp [centeringProj, Matrix.one_apply, eq_comm]
  have hcentered (z : ι → ℝ) :
      centeringProj κ *ᵥ (h₀ + Bᵀ *ᵥ z) = centeringProj κ *ᵥ h₀ + (u ⬝ᵥ z) • w := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
    have hmat : centeringProj κ * Bᵀ = Matrix.vecMulVec w u := by
      calc centeringProj κ * Bᵀ = (centeringProj κ)ᵀ * Bᵀ := by rw [hP_symm]
        _ = (B * centeringProj κ)ᵀ := (Matrix.transpose_mul B (centeringProj κ)).symm
        _ = (Matrix.vecMulVec u w)ᵀ := by rw [hBP]
        _ = Matrix.vecMulVec w u := by ext j i; simp [Matrix.vecMulVec_apply, mul_comm]
    rw [hmat]
    congr 1
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsoft_center (h : κ → ℝ) : softmax η h = softmax η (centeringProj κ *ᵥ h) := by
    set avg : ℝ := (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, h k
    have hdiff : centeringProj κ *ᵥ h = fun j ↦ h j + (-avg) := by
      funext j
      rw [centeringProj, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ← Finset.mul_sum, avg]
      ring
    rw [hdiff, softmax_add_const]
  have hg : ∀ z : ι → ℝ, rankOneField η B h₀ v z = gBar (u ⬝ᵥ z) := fun z ↦ by
    rw [rankOneField_eq, stateStrategy_eq, hsoft_center, hcentered]
  have hgBar_cd : ContDiff ℝ 1 gBar := by
    rw [contDiff_one_iff_deriv]
    have hderiv (s : ℝ) : HasDerivAt gBar
        (∑ j : κ, v j * (η * (softmax η (centeringProj κ *ᵥ h₀ + s • w) j * w j -
          softmax η (centeringProj κ *ᵥ h₀ + s • w) j *
            (w ⬝ᵥ softmax η (centeringProj κ *ᵥ h₀ + s • w))))) s := by
      have hline : HasDerivAt (fun t : ℝ ↦ centeringProj κ *ᵥ h₀ + t • w) w s := by
        simpa only [one_smul] using ((hasDerivAt_id' s).smul_const w).const_add _
      have hterm (j : κ) :
          HasDerivAt (fun t : ℝ ↦ v j * softmax η (centeringProj κ *ᵥ h₀ + t • w) j)
          (v j * (η * (softmax η (centeringProj κ *ᵥ h₀ + s • w) j * w j -
            softmax η (centeringProj κ *ᵥ h₀ + s • w) j *
              (w ⬝ᵥ softmax η (centeringProj κ *ᵥ h₀ + s • w))))) s := by
        have hs := (hasFDerivAt_softmax_coord η (centeringProj κ *ᵥ h₀ + s • w) j).comp_hasDerivAt s
          hline
        simpa only [Function.comp_def, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
          dotCLM_apply, smul_eq_mul] using hs.const_mul (v j)
      simpa only [gBar, dotProduct, Finset.sum_fn] using HasDerivAt.fun_sum fun j _ ↦ hterm j
    refine ⟨fun s ↦ (hderiv s).differentiableAt, ?_⟩
    have hd : deriv gBar = fun s ↦
        ∑ j : κ, v j * (η * (softmax η (centeringProj κ *ᵥ h₀ + s • w) j * w j -
          softmax η (centeringProj κ *ᵥ h₀ + s • w) j *
            (w ⬝ᵥ softmax η (centeringProj κ *ᵥ h₀ + s • w)))) :=
      funext fun s ↦ (hderiv s).deriv
    rw [hd]
    have hsm : Continuous (fun s : ℝ ↦ softmax η (centeringProj κ *ᵥ h₀ + s • w)) :=
      (continuous_softmax η).comp (continuous_const.add (continuous_id.smul continuous_const))
    have hdot : Continuous (fun s : ℝ ↦ w ⬝ᵥ softmax η (centeringProj κ *ᵥ h₀ + s • w)) := by
      simp only [dotProduct]
      exact continuous_sum_fn_pi Finset.univ _ fun k _ ↦
        continuous_const.mul ((continuous_apply k).comp hsm)
    refine continuous_sum_fn_pi Finset.univ _ fun j _ ↦ ?_
    have hj := (continuous_apply j).comp hsm
    exact continuous_const.mul (continuous_const.mul ((hj.mul continuous_const).sub (hj.mul hdot)))
  have hcurv : ∀ z : ι → ℝ, strategicCurvature η B h₀ u v z = 0 := by
    intro z
    have hgrad : gradRankOneField η B h₀ v z = deriv gBar (u ⬝ᵥ z) • u := by
      have h1 := hasFDerivAt_rankOneField η B h₀ v z
      have h2 : HasFDerivAt (fun x : ι → ℝ ↦ gBar (u ⬝ᵥ x))
          (dotCLM (deriv gBar (u ⬝ᵥ z) • u)) z := by
        have hgd :=
          ((hgBar_cd.differentiable (by norm_num)).differentiableAt (x := u ⬝ᵥ z)).hasDerivAt
        have hdot_eq : (fun x : ι → ℝ ↦ u ⬝ᵥ x) = (dotCLM u) :=
          funext fun x ↦ by simp [dotCLM_apply, dotProduct_comm]
        have hdot : HasFDerivAt (fun x : ι → ℝ ↦ u ⬝ᵥ x) (dotCLM u) z := by
          rw [hdot_eq]; exact (dotCLM u).hasFDerivAt
        have hcomp := hgd.comp_hasFDerivAt z hdot
        refine hcomp.congr_fderiv ?_
        ext x
        simp [dotCLM_apply, dotProduct_smul, dotProduct_comm, smul_eq_mul, mul_comm]
      have hfun : rankOneField η B h₀ v = fun x ↦ gBar (u ⬝ᵥ x) := funext hg
      rw [hfun] at h1
      have huniq := h1.unique h2
      funext i
      have hi := congrFun (congrArg DFunLike.coe huniq) (Pi.single i 1)
      simpa only [dotCLM_apply, single_dotProduct, one_mul] using hi
    ext i j
    rw [strategicCurvature_apply, hgrad, Matrix.zero_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, gBar r
  have hG : ∀ z ∈ domD T, HasDerivAt G (gBar (u ⬝ᵥ z)) (u ⬝ᵥ z) := fun z _ ↦
    intervalIntegral.integral_hasDerivAt_right (hgBar_cd.continuous.intervalIntegrable 0 _)
      (hgBar_cd.continuous.stronglyMeasurableAtFilter volume (nhds _))
      hgBar_cd.continuous.continuousAt
  exact ⟨hg, hcurv, (pathInd_optContValue_eq hη hT hAB h₀ (fun z _ ↦ hg z) hG).2.2.1⟩

end OneDimState

end Papers.arxiv_2608_18067
