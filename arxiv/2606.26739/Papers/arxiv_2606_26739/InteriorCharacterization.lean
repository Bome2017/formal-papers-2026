module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abigail Langbridge, Martin Corless, Robert
   Shorten, "Sinkhorn-Knopp balancing with generalised martingale-type constraints",
   arXiv:2606.26739, https://arxiv.org/abs/2606.26739. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26739.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Interior and Boundary Optimiser Characterisations

Necessary and sufficient conditions for boundary vanishing and interior exponential scaling
characterisations of minimisers of weighted Kullback-Leibler divergence under linear equality
constraints.

## Main declarations

- `weightedKL_three_point`: exact three-point Bregman identity for weighted vector KL divergence.
- `boundary_zero_of_isMinOn_weightedKL`, `pos_of_isMinOn_weightedKL`: Lemma 1,
  showing that any zero coordinate of a minimiser over `C ∩ ℝ^ι_+` vanishes across the entire
  feasible set.
- `genOT_boundary_zero_of_isMinOn`: Corollary 1, boundary-zero propagation
  for the generalised constrained regularised OT problem.
- `isMinOn_weightedKL_iff_exists_scaling`: Lemma 2, interior multiplier
  characterisation `x^*_i = (∏_l d_l^{a^l_i / γ_i}) \tilde{x}_i`.
- `isMinOn_singleConstraint_weightedKL_iff`, `existsUnique_singleStep_root_of_pos`,
  `existsUnique_slackStep_root`: single-constraint projection characterisation and
  existence/uniqueness of positive step multipliers.

## Source correspondence

- `arxiv.tex` (`arXiv:2606.26739`): Section 4 (`\label{sec:propmin}`,
  Lemma 1 `\label{lem:lem1}`, Corollary 1 `\label{cor:cor1}`, Lemma 2 `\label{lem:lem2}`) and
  Section 5 (Lemma `\label{lem:lembasic}`, Remark `\label{rem:f(c) = 0}`).

## Formalization Notes

- Lemma 2 (`\label{lem:lem2}`, line 1121) requires `x ∈ NonnegOrthant ι` rather than arbitrary
  `x ∈ ℝ^q`; see `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset Matrix Optimization Real Set

namespace Papers.arxiv_2606_26739

/-! ### Three-point identity and differentiability of weighted KL -/

section WeightedKLCalculus

variable {ι : Type*} [Fintype ι]

/-- Scalar three-point identity for `klDivergenceScalar` when `0 ≤ a`, `0 < b`, and `0 < c`. -/
theorem klDivergenceScalar_three_point {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    klDivergenceScalar a c =
      klDivergenceScalar a b + klDivergenceScalar b c + Real.log (b / c) * (a - b) := by
  rw [klDivergenceScalar_def, klDivergenceScalar_def, klDivergenceScalar_def]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp; ring
  · have hdiv : a / c = (a / b) * (b / c) := by field_simp [hb.ne', hc.ne']
    rw [hdiv, Real.log_mul (div_pos ha_pos hb).ne' (div_pos hb hc).ne']
    ring

/-- Weighted three-point Bregman identity for `weightedKL γ`. -/
theorem weightedKL_three_point (γ : ι → ℝ) {x y w : ι → ℝ}
    (hx : x ∈ NonnegOrthant ι) (hy : y ∈ PosOrthant ι) (hw : w ∈ PosOrthant ι) :
    weightedKL γ x y =
      weightedKL γ x w + weightedKL γ w y +
        ∑ i : ι, γ i * Real.log (w i / y i) * (x i - w i) := by
  rw [weightedKL_def, weightedKL_def, weightedKL_def, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [klDivergenceScalar_three_point (hx i) (hw i) (hy i)]
  ring

/-- Derivative of `u ↦ klDivergenceScalar u b` at `u > 0` for `b > 0` is `log (u / b)`. -/
theorem hasDerivAt_klDivergenceScalar_left {u b : ℝ} (hu : 0 < u) (hb : 0 < b) :
    HasDerivAt (fun z : ℝ ↦ klDivergenceScalar z b) (Real.log (u / b)) u := by
  have hev : (fun z : ℝ ↦ klDivergenceScalar z b) =ᶠ[nhds u]
      fun z : ℝ ↦ z * (Real.log z - Real.log b) + b - z := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with z hz
    rw [klDivergenceScalar_def, Real.log_div hz.ne' hb.ne']
  have hm : HasDerivAt (fun z : ℝ ↦ z * (Real.log z - Real.log b))
      (1 * (Real.log u - Real.log b) + u * (u⁻¹ - 0)) u :=
    (hasDerivAt_id u).mul
      ((Real.hasDerivAt_log hu.ne').sub (hasDerivAt_const u (Real.log b)))
  have h1 : HasDerivAt (fun z : ℝ ↦ z * (Real.log z - Real.log b) + b - z)
      (1 * (Real.log u - Real.log b) + u * (u⁻¹ - 0) - 1) u :=
    (hm.add_const b).sub (hasDerivAt_id u)
  have hval : 1 * (Real.log u - Real.log b) + u * (u⁻¹ - 0) - 1 = Real.log (u / b) := by
    rw [Real.log_div hu.ne' hb.ne', sub_zero, mul_inv_cancel₀ hu.ne']
    ring
  rw [hval] at h1
  exact h1.congr_of_eventuallyEq hev

/-- Directional derivative of `t ↦ weightedKL γ ((1 - t) • w + t • z) y` at `t = 0` when
`w ∈ PosOrthant ι` and `y ∈ PosOrthant ι`. -/
theorem hasDerivAt_weightedKL_line (γ : ι → ℝ) {w z y : ι → ℝ}
    (hw : w ∈ PosOrthant ι) (hy : y ∈ PosOrthant ι) :
    HasDerivAt (fun t : ℝ ↦ weightedKL γ ((1 - t) • w + t • z) y)
      (∑ i : ι, γ i * Real.log (w i / y i) * (z i - w i)) 0 := by
  simp only [weightedKL_def]
  have hterm : ∀ i : ι,
      HasDerivAt (fun t : ℝ ↦ γ i * klDivergenceScalar (((1 - t) • w + t • z) i) (y i))
        (γ i * Real.log (w i / y i) * (z i - w i)) 0 := by
    intro i
    have hlin : HasDerivAt (fun t : ℝ ↦ ((1 - t) • w + t • z) i) (z i - w i) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * w i + t * z i)
          ((0 - 1) * w i + 1 * z i) 0 :=
        HasDerivAt.add
          (HasDerivAt.mul_const
            (HasDerivAt.sub (hasDerivAt_const (0 : ℝ) (1 : ℝ)) (hasDerivAt_id (0 : ℝ))) (w i))
          (HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) (z i))
      have heq : (fun t : ℝ ↦ ((1 - t) • w + t • z) i) =
          fun t : ℝ ↦ (1 - t) * w i + t * z i := by
        ext t; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq]
      convert h1 using 1
      ring
    have h0 : ((1 - (0 : ℝ)) • w + (0 : ℝ) • z) i = w i := by
      simp [Pi.add_apply]
    have hkl : HasDerivAt (fun u : ℝ ↦ klDivergenceScalar u (y i))
        (Real.log (((1 - (0 : ℝ)) • w + (0 : ℝ) • z) i / y i))
        (((1 - (0 : ℝ)) • w + (0 : ℝ) • z) i) := by
      rw [h0]; exact hasDerivAt_klDivergenceScalar_left (hw i) (hy i)
    have hcomp : HasDerivAt (fun t : ℝ ↦ γ i * klDivergenceScalar (((1 - t) • w + t • z) i) (y i))
        (γ i * (Real.log (w i / y i) * (z i - w i))) 0 := by
      have hc := (hkl.comp (0 : ℝ) hlin).const_mul (γ i)
      rw [h0] at hc
      exact hc
    have hmul : γ i * (Real.log (w i / y i) * (z i - w i)) =
        γ i * Real.log (w i / y i) * (z i - w i) := by ring
    rwa [hmul] at hcomp
  exact HasDerivAt.fun_sum fun i _ ↦ hterm i

end WeightedKLCalculus

/-! ### Lemma 1 and Corollary 1: Boundary-zero propagation -/

section Lemma1AndCor1

variable {ι : Type*} [Fintype ι]

private lemma single_ge_sum_of_nonpos {α : Type*} {s : Finset α}
    {f : α → ℝ} (hf : ∀ x ∈ s, f x ≤ 0) {a : α} (ha : a ∈ s) :
    ∑ x ∈ s, f x ≤ f a := by
  classical
  rw [← Finset.add_sum_erase s f ha]
  have hle : ∑ x ∈ s.erase a, f x ≤ 0 :=
    Finset.sum_nonpos fun x hx ↦ hf x (Finset.mem_of_mem_erase hx)
  linarith

private lemma continuousOn_sum_finset {α : Type*} (s : Finset α)
    {f : α → ℝ → ℝ} {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Lemma 1**: If `C` is convex and `xstar` minimises `weightedKL γ · xtilde`
over `C ∩ NonnegOrthant ι` (with `xtilde > 0` and `γ > 0`), then `xstar i = 0` implies `x i = 0`
for every `x ∈ C ∩ NonnegOrthant ι`. -/
theorem boundary_zero_of_isMinOn_weightedKL {C : Set (ι → ℝ)} (hC : Convex ℝ C)
    {xtilde γ xstar : ι → ℝ} (hxtilde : xtilde ∈ PosOrthant ι) (hγ : ∀ i, 0 < γ i)
    (hxstar_mem : xstar ∈ C ∩ NonnegOrthant ι)
    (hxstar_min : IsMinOn (fun x ↦ weightedKL γ x xtilde) (C ∩ NonnegOrthant ι) xstar)
    {i₀ : ι} (hi₀ : xstar i₀ = 0) :
    ∀ x ∈ C ∩ NonnegOrthant ι, x i₀ = 0 := by
  classical
  intro x hx
  by_contra hxi₀_ne
  have hxi₀_pos : 0 < x i₀ := lt_of_le_of_ne (hx.2 i₀) (Ne.symm hxi₀_ne)
  let I₁ : Finset ι := Finset.univ.filter fun j ↦ 0 < xstar j
  let I₂ : Finset ι := Finset.univ.filter fun j ↦ xstar j = 0 ∧ 0 < x j
  have hi₀_mem_I₂ : i₀ ∈ I₂ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀, hxi₀_pos⟩
  have hB_exists : ∀ j ∈ I₁, ∃ B : ℝ, ∀ t ∈ Ioc (0 : ℝ) (1 / 2),
      klDivergenceScalar (((1 - t) • xstar + t • x) j) (xtilde j) -
        klDivergenceScalar (xstar j) (xtilde j) ≤ t * B := by
    intro j hj
    have hxj_pos : 0 < xstar j := (Finset.mem_filter.mp hj).2
    let lo : ℝ := (1 / 2) * xstar j
    let hi : ℝ := max (xstar j) (x j)
    have hlo_pos : 0 < lo := by positivity
    refine ⟨max (Real.log (hi / xtilde j) * (x j - xstar j))
      (Real.log (lo / xtilde j) * (x j - xstar j)), fun t ht ↦ ?_⟩
    let g : ℝ → ℝ := fun s ↦ klDivergenceScalar ((1 - s) * xstar j + s * x j) (xtilde j)
    have hseg : ∀ s ∈ Icc (0 : ℝ) t, lo ≤ (1 - s) * xstar j + s * x j ∧
        (1 - s) * xstar j + s * x j ≤ hi := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1
      have hs1 : s ≤ 1 / 2 := hs.2.trans ht.2
      have h1s : 1 / 2 ≤ 1 - s := by linarith
      refine ⟨?_, ?_⟩
      · calc lo = (1 / 2) * xstar j := rfl
          _ ≤ (1 - s) * xstar j := mul_le_mul_of_nonneg_right h1s hxj_pos.le
          _ ≤ (1 - s) * xstar j + s * x j :=
            le_add_of_nonneg_right (mul_nonneg hs0 (hx.2 j))
      · calc (1 - s) * xstar j + s * x j
            ≤ (1 - s) * hi + s * hi := add_le_add
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hs0)
          _ = hi := by ring
    have hderiv : ∀ s ∈ Ioo (0 : ℝ) t,
        HasDerivAt g (Real.log (((1 - s) * xstar j + s * x j) / xtilde j) * (x j - xstar j)) s := by
      intro s hs
      have hpos_s : 0 < (1 - s) * xstar j + s * x j :=
        lt_of_lt_of_le hlo_pos (hseg s ⟨hs.1.le, hs.2.le⟩).1
      have hlin1 : HasDerivAt (fun r : ℝ ↦ (1 - r) * xstar j) (-xstar j) s := by
        simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const (xstar j)
      have hlin2 : HasDerivAt (fun r : ℝ ↦ r * x j) (x j) s := by
        simpa using (hasDerivAt_id s).mul_const (x j)
      have hlin : HasDerivAt (fun r : ℝ ↦ (1 - r) * xstar j + r * x j) (x j - xstar j) s := by
        have hsum := hlin1.add hlin2
        have hval : -xstar j + x j = x j - xstar j := by ring
        rwa [hval] at hsum
      exact (hasDerivAt_klDivergenceScalar_left hpos_s (hxtilde j)).comp s hlin
    have hcont : ContinuousOn g (Icc (0 : ℝ) t) := by
      have hkl_cont : ContinuousOn (fun u : ℝ ↦ klDivergenceScalar u (xtilde j)) (Ioi 0) :=
        continuousOn_klDivergenceScalar.comp (continuousOn_id.prodMk continuousOn_const)
          fun u (hu : 0 < u) ↦ ⟨hu.le, hxtilde j⟩
      exact hkl_cont.comp (by fun_prop) fun s hs ↦ lt_of_lt_of_le hlo_pos (hseg s hs).1
    obtain ⟨s, hs, hmvt⟩ := exists_hasDerivAt_eq_slope g
      (fun s ↦ Real.log (((1 - s) * xstar j + s * x j) / xtilde j) * (x j - xstar j))
      ht.1 hcont hderiv
    have hgt : g t - g 0 =
        t * (Real.log (((1 - s) * xstar j + s * x j) / xtilde j) * (x j - xstar j)) := by
      have ht_ne : t ≠ 0 := ht.1.ne'
      have h1 := (eq_div_iff (sub_ne_zero.mpr ht_ne)).mp hmvt
      linarith
    have hbound : Real.log (((1 - s) * xstar j + s * x j) / xtilde j) * (x j - xstar j) ≤
        max (Real.log (hi / xtilde j) * (x j - xstar j))
          (Real.log (lo / xtilde j) * (x j - xstar j)) := by
      have hbounds_s := hseg s ⟨hs.1.le, hs.2.le⟩
      rcases le_or_gt 0 (x j - xstar j) with hdiff | hdiff
      · refine le_trans ?_ (le_max_left _ _)
        refine mul_le_mul_of_nonneg_right ?_ hdiff
        exact Real.log_le_log (div_pos (lt_of_lt_of_le hlo_pos hbounds_s.1) (hxtilde j))
          (div_le_div_of_nonneg_right hbounds_s.2 (hxtilde j).le)
      · refine le_trans ?_ (le_max_right _ _)
        refine mul_le_mul_of_nonpos_right ?_ hdiff.le
        exact Real.log_le_log (div_pos hlo_pos (hxtilde j))
          (div_le_div_of_nonneg_right hbounds_s.1 (hxtilde j).le)
    have hyj : ((1 - t) • xstar + t • x) j = (1 - t) * xstar j + t * x j := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hgt' : klDivergenceScalar (((1 - t) • xstar + t • x) j) (xtilde j) -
        klDivergenceScalar (xstar j) (xtilde j) = g t - g 0 := by
      simp [g, hyj]
    rw [hgt', hgt]
    exact mul_le_mul_of_nonneg_left hbound ht.1.le
  let B : ι → ℝ := fun j ↦ if h : j ∈ I₁ then (hB_exists j h).choose else 0
  have hB : ∀ j ∈ I₁, ∀ t ∈ Ioc (0 : ℝ) (1 / 2),
      klDivergenceScalar (((1 - t) • xstar + t • x) j) (xtilde j) -
        klDivergenceScalar (xstar j) (xtilde j) ≤ t * B j := by
    intro j hj
    simp only [B, dite_eq_left hj]
    exact (hB_exists j hj).choose_spec
  let M₁ : ℝ := ∑ j ∈ I₁, γ j * B j
  let K₀ : ℝ := (|M₁| + 1) / (γ i₀ * x i₀) + 1
  let r_min : ℝ := I₂.inf' ⟨i₀, hi₀_mem_I₂⟩ fun j ↦ xtilde j / x j
  have hr_min_pos : 0 < r_min := by
    rw [Finset.lt_inf'_iff ⟨i₀, hi₀_mem_I₂⟩]
    intro j hj
    exact div_pos (hxtilde j) (Finset.mem_filter.mp hj).2.2
  let t : ℝ := min (1 / 2) (min r_min ((xtilde i₀ * Real.exp (-K₀)) / x i₀))
  have ht_pos : 0 < t := lt_min (by norm_num)
    (lt_min hr_min_pos (div_pos (mul_pos (hxtilde i₀) (Real.exp_pos _)) hxi₀_pos))
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_rmin : t ≤ r_min := (min_le_right _ _).trans (min_le_left _ _)
  have ht_i₀ : t ≤ (xtilde i₀ * Real.exp (-K₀)) / x i₀ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hy_mem : (1 - t) • xstar + t • x ∈ C ∩ NonnegOrthant ι :=
    (hC.inter (convex_nonnegOrthant ι)) hxstar_mem hx (by linarith) ht_pos.le (by ring)
  have hmin_le : 0 ≤ weightedKL γ ((1 - t) • xstar + t • x) xtilde - weightedKL γ xstar xtilde :=
    sub_nonneg.mpr (hxstar_min hy_mem)
  have hdiff_sum : weightedKL γ ((1 - t) • xstar + t • x) xtilde - weightedKL γ xstar xtilde =
      (∑ j ∈ I₁, γ j * (klDivergenceScalar (((1 - t) • xstar + t • x) j) (xtilde j) -
        klDivergenceScalar (xstar j) (xtilde j))) +
      (∑ j ∈ I₂, γ j * (klDivergenceScalar (((1 - t) • xstar + t • x) j) (xtilde j) -
        klDivergenceScalar (xstar j) (xtilde j))) := by
    rw [weightedKL_def, weightedKL_def, ← Finset.sum_sub_distrib]
    have hsplit : ∀ j ∈ (Finset.univ : Finset ι),
        γ j * klDivergenceScalar (((1 - t) • xstar + t • x) j) (xtilde j) -
          γ j * klDivergenceScalar (xstar j) (xtilde j) =
        (if j ∈ I₁ then γ j * (klDivergenceScalar (((1 - t) • xstar + t • x) j) (xtilde j) -
          klDivergenceScalar (xstar j) (xtilde j)) else 0) +
        (if j ∈ I₂ then γ j * (klDivergenceScalar (((1 - t) • xstar + t • x) j) (xtilde j) -
          klDivergenceScalar (xstar j) (xtilde j)) else 0) := by
      intro j _
      have hxstar_j := hxstar_mem.2 j
      have hx_j := hx.2 j
      by_cases hj1 : 0 < xstar j
      · have hm1 : j ∈ I₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩
        have hm2 : j ∉ I₂ := fun h ↦ hj1.ne' (Finset.mem_filter.mp h).2.1
        simp only [hm1, hm2, ↓reduceIte, add_zero]; ring
      · have hj0 : xstar j = 0 := le_antisymm (not_lt.mp hj1) hxstar_j
        have hm1 : j ∉ I₁ := fun h ↦ hj1 (Finset.mem_filter.mp h).2
        by_cases hxj_pos : 0 < x j
        · have hm2 : j ∈ I₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0, hxj_pos⟩
          simp only [hm1, hm2, ↓reduceIte, zero_add]; ring
        · have hxj0 : x j = 0 := le_antisymm (not_lt.mp hxj_pos) hx_j
          have hm2 : j ∉ I₂ := fun h ↦ hxj_pos (Finset.mem_filter.mp h).2.2
          have hyj0 : ((1 - t) • xstar + t • x) j = 0 := by
            simp [Pi.add_apply, Pi.smul_apply, hj0, hxj0]
          simp [hm1, hm2, hj0, hyj0]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter]
    congr 1
    · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext j; simp [I₁]
    · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext j; simp [I₂]
  have hI₁_le : (∑ j ∈ I₁, γ j * (klDivergenceScalar (((1 - t) • xstar + t • x) j) (xtilde j) -
      klDivergenceScalar (xstar j) (xtilde j))) ≤ t * M₁ := by
    dsimp [M₁]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    calc γ j * (klDivergenceScalar (((1 - t) • xstar + t • x) j) (xtilde j) -
          klDivergenceScalar (xstar j) (xtilde j))
        ≤ γ j * (t * B j) :=
          mul_le_mul_of_nonneg_left (hB j hj t ⟨ht_pos, ht_half⟩) (hγ j).le
      _ = t * (γ j * B j) := by ring
  have hI₂_term : ∀ j ∈ I₂,
      γ j * (klDivergenceScalar (((1 - t) • xstar + t • x) j) (xtilde j) -
        klDivergenceScalar (xstar j) (xtilde j)) =
      t * (γ j * x j * (Real.log ((t * x j) / xtilde j) - 1)) := by
    intro j hj
    obtain ⟨_, hxj0, _⟩ := Finset.mem_filter.mp hj
    have hyj : ((1 - t) • xstar + t • x) j = t * x j := by
      simp [Pi.add_apply, Pi.smul_apply, hxj0, smul_eq_mul]
    rw [hyj, hxj0, klDivergenceScalar_zero_left, klDivergenceScalar_def]
    ring
  have hI₂_nonpos : ∀ j ∈ I₂, γ j * x j * (Real.log ((t * x j) / xtilde j) - 1) ≤ 0 := by
    intro j hj
    obtain ⟨_, _, hxj_pos⟩ := Finset.mem_filter.mp hj
    have hle_r : t ≤ xtilde j / x j := ht_rmin.trans (Finset.inf'_le _ hj)
    have hdiv_le : (t * x j) / xtilde j ≤ 1 := by
      rw [div_le_one (hxtilde j)]
      exact (le_div_iff₀ hxj_pos).mp hle_r
    have hlog_le : Real.log ((t * x j) / xtilde j) ≤ 0 :=
      Real.log_nonpos (div_nonneg (mul_nonneg ht_pos.le hxj_pos.le) (hxtilde j).le) hdiv_le
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hγ j).le hxj_pos.le) (by linarith)
  have hI₂_i₀ : γ i₀ * x i₀ * (Real.log ((t * x i₀) / xtilde i₀) - 1) ≤ -(|M₁| + 1) := by
    have hdiv_le : (t * x i₀) / xtilde i₀ ≤ Real.exp (-K₀) := by
      rw [div_le_iff₀ (hxtilde i₀)]
      have hmul := (le_div_iff₀ hxi₀_pos).mp ht_i₀
      linarith
    have hlog_le : Real.log ((t * x i₀) / xtilde i₀) ≤ -K₀ := by
      calc Real.log ((t * x i₀) / xtilde i₀)
          ≤ Real.log (Real.exp (-K₀)) :=
            Real.log_le_log (div_pos (mul_pos ht_pos hxi₀_pos) (hxtilde i₀)) hdiv_le
        _ = -K₀ := Real.log_exp (-K₀)
    have hγx_pos : 0 < γ i₀ * x i₀ := mul_pos (hγ i₀) hxi₀_pos
    have hK_eq : γ i₀ * x i₀ * (-K₀ - 1) ≤ -(|M₁| + 1) := by
      dsimp [K₀]
      have hγ0 : γ i₀ ≠ 0 := (hγ i₀).ne'
      have hx0 : x i₀ ≠ 0 := hxi₀_pos.ne'
      have hmul : γ i₀ * x i₀ * (-((|M₁| + 1) / (γ i₀ * x i₀) + 1) - 1) =
          -(|M₁| + 1) - 2 * (γ i₀ * x i₀) := by
        field_simp [hγ0, hx0]; ring
      linarith
    exact (mul_le_mul_of_nonneg_left (by linarith) hγx_pos.le).trans hK_eq
  have hI₂_sum_le : (∑ j ∈ I₂, γ j * (klDivergenceScalar (((1 - t) • xstar + t • x) j) (xtilde j) -
      klDivergenceScalar (xstar j) (xtilde j))) ≤ t * (-(|M₁| + 1)) := by
    rw [Finset.sum_congr rfl hI₂_term, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
    exact (single_ge_sum_of_nonpos hI₂_nonpos hi₀_mem_I₂).trans hI₂_i₀
  have htotal_neg :
      weightedKL γ ((1 - t) • xstar + t • x) xtilde - weightedKL γ xstar xtilde < 0 := by
    calc weightedKL γ ((1 - t) • xstar + t • x) xtilde - weightedKL γ xstar xtilde
        ≤ t * M₁ + t * (-(|M₁| + 1)) := by linarith
      _ = t * (M₁ - |M₁| - 1) := by ring
      _ ≤ t * (-1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self M₁]) ht_pos.le
      _ < 0 := by linarith
  linarith

/-- Contrapositive of Lemma 1: if some feasible point `x ∈ C ∩ NonnegOrthant ι` has `0 < x i`,
then any minimiser `xstar` also satisfies `0 < xstar i`. -/
theorem pos_of_isMinOn_weightedKL {C : Set (ι → ℝ)} (hC : Convex ℝ C)
    {xtilde γ xstar : ι → ℝ} (hxtilde : xtilde ∈ PosOrthant ι) (hγ : ∀ i, 0 < γ i)
    (hxstar_mem : xstar ∈ C ∩ NonnegOrthant ι)
    (hxstar_min : IsMinOn (fun x ↦ weightedKL γ x xtilde) (C ∩ NonnegOrthant ι) xstar)
    {i : ι} (hex : ∃ x ∈ C ∩ NonnegOrthant ι, 0 < x i) :
    0 < xstar i := by
  obtain ⟨x, hx, hxi⟩ := hex
  refine lt_of_le_of_ne (hxstar_mem.2 i) fun h0 ↦ ?_
  exact hxi.ne'
    (boundary_zero_of_isMinOn_weightedKL hC hxtilde hγ hxstar_mem hxstar_min h0.symm x hx)

/-- **Corollary 1**: If `Tstar` minimises the generalised constrained
regularised OT problem over `GenOTFeasibleSet Z a btilde N₁` and `Tstar i j = 0` for some
`(i, j) ∈ Z`, then `T i j = 0` for every feasible `T ∈ GenOTFeasibleSet Z a btilde N₁`. -/
theorem genOT_boundary_zero_of_isMinOn {ι' κ' : Type*} {N N₁ : ℕ} (hN : N₁ ≤ N)
    {Z : Finset (ι' × κ')} {K : Matrix ι' κ' ℝ} (hK : ∀ p ∈ Z, 0 < K p.1 p.2)
    {a : Fin N → Matrix ι' κ' ℝ} {btilde γ : Fin N → ℝ}
    (ha_nonneg : ∀ l : Fin N₁, ∀ p ∈ Z, 0 ≤ a (Fin.castLE hN l) p.1 p.2)
    (hbtilde_pos : ∀ l : Fin N₁, 0 < btilde (Fin.castLE hN l))
    (hγ_pos : ∀ l : Fin N₁, 0 < γ (Fin.castLE hN l))
    {Tstar : Matrix ι' κ' ℝ} (hTstar_mem : Tstar ∈ GenOTFeasibleSet Z a btilde N₁)
    (hTstar_min : IsMinOn (genOTObj Z K a btilde γ N₁) (GenOTFeasibleSet Z a btilde N₁) Tstar)
    {p₀ : Z} (hp₀ : Tstar p₀.1.1 p₀.1.2 = 0) :
    ∀ T ∈ GenOTFeasibleSet Z a btilde N₁, T p₀.1.1 p₀.1.2 = 0 := by
  classical
  let V := {p // p ∈ Z} ⊕ Fin N₁
  let embed : Matrix ι' κ' ℝ × (Fin N₁ → ℝ) → (V → ℝ) := fun q ↦
    Sum.elim (fun p : Z ↦ q.1 p.1.1 p.1.2) q.2
  let proj : (V → ℝ) → Matrix ι' κ' ℝ × (Fin N₁ → ℝ) := fun v ↦
    (Matrix.of fun i j ↦ if h : (i, j) ∈ Z then v (Sum.inl ⟨(i, j), h⟩) else 0,
     fun l ↦ v (Sum.inr l))
  let C : Set (V → ℝ) :=
    {v | (∀ l : Fin N₁,
        (∑ p : Z, a (Fin.castLE hN l) p.1.1 p.1.2 * v (Sum.inl p)) - v (Sum.inr l) = 0) ∧
      (∀ l : Fin N, N₁ ≤ l.val →
        ∑ p : Z, a l p.1.1 p.1.2 * v (Sum.inl p) = btilde l)}
  have hC : Convex ℝ C := by
    intro v₁ hv₁ v₂ hv₂ c₁ c₂ _ _ hc
    refine ⟨fun l ↦ ?_, fun l hl ↦ ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := hv₁.1 l
      have h2 := hv₂.1 l
      calc (∑ p : Z,
            a (Fin.castLE hN l) p.1.1 p.1.2 * (c₁ * v₁ (Sum.inl p) + c₂ * v₂ (Sum.inl p))) -
            (c₁ * v₁ (Sum.inr l) + c₂ * v₂ (Sum.inr l))
          = c₁ * ((∑ p : Z, a (Fin.castLE hN l) p.1.1 p.1.2 * v₁ (Sum.inl p)) - v₁ (Sum.inr l)) +
            c₂ * ((∑ p : Z, a (Fin.castLE hN l) p.1.1 p.1.2 * v₂ (Sum.inl p)) -
              v₂ (Sum.inr l)) := by
              rw [mul_sub, mul_sub]
              have hs : (∑ p : Z, a (Fin.castLE hN l) p.1.1 p.1.2 *
                  (c₁ * v₁ (Sum.inl p) + c₂ * v₂ (Sum.inl p))) =
                  c₁ * (∑ p : Z, a (Fin.castLE hN l) p.1.1 p.1.2 * v₁ (Sum.inl p)) +
                  c₂ * (∑ p : Z, a (Fin.castLE hN l) p.1.1 p.1.2 * v₂ (Sum.inl p)) := by
                simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun p _ ↦ by ring
              rw [hs]
              ring
        _ = 0 := by rw [h1, h2]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ p : Z, a l p.1.1 p.1.2 * (c₁ * v₁ (Sum.inl p) + c₂ * v₂ (Sum.inl p))
          = c₁ * (∑ p : Z, a l p.1.1 p.1.2 * v₁ (Sum.inl p)) +
            c₂ * (∑ p : Z, a l p.1.1 p.1.2 * v₂ (Sum.inl p)) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p _ ↦ by ring
        _ = c₁ * btilde l + c₂ * btilde l := by rw [hv₁.2 l hl, hv₂.2 l hl]
        _ = btilde l := by linear_combination btilde l * hc
  let xtilde : V → ℝ := Sum.elim (fun p : Z ↦ K p.1.1 p.1.2) (fun l ↦ btilde (Fin.castLE hN l))
  let γ_vec : V → ℝ := Sum.elim (fun _ : Z ↦ 1) (fun l ↦ γ (Fin.castLE hN l))
  have hxtilde_pos : xtilde ∈ PosOrthant V := by
    rintro (p | l)
    · exact hK p.1 p.2
    · exact hbtilde_pos l
  have hγ_vec_pos : ∀ v : V, 0 < γ_vec v := by
    rintro (p | l)
    · exact zero_lt_one
    · exact hγ_pos l
  have hweighted_eq : ∀ q : Matrix ι' κ' ℝ × (Fin N₁ → ℝ),
      weightedKL γ_vec (embed q) xtilde = genOTSlackObj Z K btilde γ hN q.1 q.2 := by
    intro q
    rw [weightedKL_def, Fintype.sum_sum_type, genOTSlackObj_def, matrixKL_def]
    congr 1
    rw [← Finset.sum_attach Z]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [γ_vec, embed, xtilde, Sum.elim_inl]
    exact one_mul _
  have h_embed_mem : ∀ q ∈ GenOTSlackFeasibleSet Z a btilde hN, embed q ∈ C ∩ NonnegOrthant V := by
    intro q hq
    refine ⟨⟨fun l ↦ ?_, fun l hl ↦ ?_⟩, ?_⟩
    · have h1 := hq.2.2.1 l
      rw [← Finset.sum_attach Z] at h1
      exact h1
    · have h2 := hq.2.2.2 l hl
      rw [← Finset.sum_attach Z] at h2
      exact h2
    · rintro (p | l)
      · exact hq.1.1 p.1.1 p.1.2
      · exact hq.2.1 l
  have h_proj_mem : ∀ v ∈ C ∩ NonnegOrthant V, proj v ∈ GenOTSlackFeasibleSet Z a btilde hN := by
    intro v hv
    refine ⟨⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩, fun l ↦ hv.2 (Sum.inr l), ⟨fun l ↦ ?_, fun l hl ↦ ?_⟩⟩
    · dsimp [proj]; split_ifs with h
      · exact hv.2 (Sum.inl ⟨(i, j), h⟩)
      · exact le_rfl
    · simp [proj, hij]
    · have h1 := hv.1.1 l
      rw [← Finset.sum_attach Z]
      simpa [proj] using h1
    · have h2 := hv.1.2 l hl
      rw [← Finset.sum_attach Z]
      simpa [proj] using h2
  have h_embed_proj : ∀ v : V → ℝ, embed (proj v) = v := by
    intro v; ext x; cases x <;> simp [embed, proj]
  let bstar : Fin N₁ → ℝ := fun l ↦ ∑ p ∈ Z, a (Fin.castLE hN l) p.1 p.2 * Tstar p.1 p.2
  have hbstar_nonneg : ∀ l : Fin N₁, 0 ≤ bstar l := fun l ↦
    Finset.sum_nonneg fun p hp ↦ mul_nonneg (ha_nonneg l p hp) (hTstar_mem.1.1 p.1 p.2)
  have hqstar_mem : (Tstar, bstar) ∈ GenOTSlackFeasibleSet Z a btilde hN :=
    ⟨hTstar_mem.1, hbstar_nonneg, fun l ↦ sub_self _, hTstar_mem.2⟩
  have hqstar_min : IsMinOn (fun q ↦ genOTSlackObj Z K btilde γ hN q.1 q.2)
      (GenOTSlackFeasibleSet Z a btilde hN) (Tstar, bstar) :=
    (isMinOn_genOTObj_iff_slack hN ha_nonneg Tstar).mp hTstar_min
  have hvstar_min : IsMinOn (fun v ↦ weightedKL γ_vec v xtilde)
      (C ∩ NonnegOrthant V) (embed (Tstar, bstar)) := by
    intro v hv
    have h1 := hqstar_min (h_proj_mem v hv)
    change genOTSlackObj Z K btilde γ hN (Tstar, bstar).1 (Tstar, bstar).2 ≤
      genOTSlackObj Z K btilde γ hN (proj v).1 (proj v).2 at h1
    rw [← hweighted_eq (proj v), h_embed_proj v, ← hweighted_eq (Tstar, bstar)] at h1
    exact h1
  intro T hT
  let b : Fin N₁ → ℝ := fun l ↦ ∑ p ∈ Z, a (Fin.castLE hN l) p.1 p.2 * T p.1 p.2
  have hb_nonneg : ∀ l : Fin N₁, 0 ≤ b l := fun l ↦
    Finset.sum_nonneg fun p hp ↦ mul_nonneg (ha_nonneg l p hp) (hT.1.1 p.1 p.2)
  have hq_mem : (T, b) ∈ GenOTSlackFeasibleSet Z a btilde hN :=
    ⟨hT.1, hb_nonneg, fun l ↦ sub_self _, hT.2⟩
  have hp₀' : embed (Tstar, bstar) (Sum.inl p₀) = 0 := hp₀
  have hres := boundary_zero_of_isMinOn_weightedKL hC hxtilde_pos hγ_vec_pos
    (h_embed_mem (Tstar, bstar) hqstar_mem) hvstar_min hp₀'
    (embed (T, b)) (h_embed_mem (T, b) hq_mem)
  simpa [embed] using hres

end Lemma1AndCor1

/-! ### Lemma 2 and Single-Constraint Projection -/

section InteriorScaling

variable {ι : Type*} [Fintype ι]

/-- **Lemma 2**: Under interior coordinate feasibility in `NonnegOrthant ι`,
`xstar ∈ NonnegOrthant ι` minimises `weightedKL γ · xtilde` subject to `∑_i a^l_i x_i = \tilde{b}^l`
if and only if there exist positive scalars `d_1, ..., d_N > 0` such that
`xstar i = (∏_l d_l^{a^l_i / γ_i}) * xtilde i` and `∑_i a^l_i xstar i = \tilde{b}^l`. -/
theorem isMinOn_weightedKL_iff_exists_scaling {N : ℕ} {xtilde γ : ι → ℝ}
    (hxtilde : xtilde ∈ PosOrthant ι) (hγ : ∀ i, 0 < γ i)
    (a : Fin N → ι → ℝ) (btilde : Fin N → ℝ)
    (hint : ∀ i : ι, ∃ x ∈ NonnegOrthant ι,
      (∀ l : Fin N, ∑ j : ι, a l j * x j = btilde l) ∧ 0 < x i)
    {xstar : ι → ℝ} (hxstar_nonneg : xstar ∈ NonnegOrthant ι) :
    (IsMinOn (fun x ↦ weightedKL γ x xtilde)
        (NonnegOrthant ι ∩ {x | ∀ l : Fin N, ∑ j : ι, a l j * x j = btilde l}) xstar ∧
      ∀ l : Fin N, ∑ j : ι, a l j * xstar j = btilde l) ↔
    (∃ d : Fin N → ℝ, (∀ l : Fin N, 0 < d l) ∧
      (∀ i : ι, xstar i = (∏ l : Fin N, (d l) ^ (a l i / γ i)) * xtilde i) ∧
      (∀ l : Fin N, ∑ j : ι, a l j * xstar j = btilde l)) := by
  classical
  let S : Set (ι → ℝ) := {x | ∀ l : Fin N, ∑ j : ι, a l j * x j = btilde l}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy u v _ _ huv l
    calc ∑ j : ι, a l j * (u • x + v • y) j
        = u * (∑ j : ι, a l j * x j) + v * (∑ j : ι, a l j * y j) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = u * btilde l + v * btilde l := by rw [hx l, hy l]
      _ = btilde l := by linear_combination btilde l * huv
  constructor
  · rintro ⟨hmin, hfeas⟩
    have hxstar_pos : xstar ∈ PosOrthant ι := fun i ↦ by
      obtain ⟨x, hx0, hAx, hxi⟩ := hint i
      have hmin' : IsMinOn (fun x ↦ weightedKL γ x xtilde) (S ∩ NonnegOrthant ι) xstar := by
        simpa [Set.inter_comm] using hmin
      exact pos_of_isMinOn_weightedKL hS_conv hxtilde hγ ⟨hfeas, hxstar_nonneg⟩ hmin'
        ⟨x, ⟨hAx, hx0⟩, hxi⟩
    let A : (ι → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
      { toFun := fun v l ↦ ∑ i : ι, a l i * v i
        map_add' := fun u v ↦ by
          ext l; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ by
          ext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring }
    let φ : Module.Dual ℝ (ι → ℝ) :=
      { toFun := fun v ↦ ∑ i : ι, γ i * Real.log (xstar i / xtilde i) * v i
        map_add' := fun u v ↦ by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring }
    have hφ_ker : φ ∈ (LinearMap.ker A).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have h_open : IsOpen {t : ℝ | xstar + t • v ∈ PosOrthant ι} := by
        have heq : {t : ℝ | xstar + t • v ∈ PosOrthant ι} =
            ⋂ i : ι, {t : ℝ | 0 < xstar i + t * v i} := by
          ext t; simp [mem_posOrthant_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [heq]
        exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (by fun_prop)
      have h0_mem : (0 : ℝ) ∈ {t : ℝ | xstar + t • v ∈ PosOrthant ι} := by
        simpa using hxstar_pos
      have hloc : IsLocalMin (fun t : ℝ ↦ weightedKL γ (xstar + t • v) xtilde) 0 := by
        refine Filter.Eventually.mono (h_open.mem_nhds h0_mem) fun t ht ↦ ?_
        have hmem : xstar + t • v ∈ NonnegOrthant ι ∩ S := by
          refine ⟨posOrthant_subset_nonnegOrthant ι ht, fun l ↦ ?_⟩
          have hAv : (A v) l = 0 := congrFun hv l
          calc ∑ j : ι, a l j * (xstar + t • v) j
              = (∑ j : ι, a l j * xstar j) + t * (A v) l := by
                simp only [A, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = btilde l := by rw [hfeas l, hAv]; ring
        simpa using hmin hmem
      have hderiv0 : HasDerivAt (fun t : ℝ ↦ weightedKL γ (xstar + t • v) xtilde) (φ v) 0 := by
        have hline := hasDerivAt_weightedKL_line γ hxstar_pos hxtilde (z := xstar + v)
        have heq : (fun t : ℝ ↦ weightedKL γ ((1 - t) • xstar + t • (xstar + v)) xtilde) =
            fun t : ℝ ↦ weightedKL γ (xstar + t • v) xtilde := by
          ext t; congr 1; ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [heq] at hline
        convert hline using 1
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      exact hloc.hasDerivAt_eq_zero hderiv0
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ_ker
    obtain ⟨α, hα⟩ := hφ_ker
    refine ⟨fun l ↦ Real.exp (α (Pi.single l 1)),
      fun l ↦ Real.exp_pos (α (Pi.single l 1)), fun i ↦ ?_, hfeas⟩
    have hcomp := LinearMap.congr_fun hα (Pi.single i 1)
    simp only [LinearMap.dualMap_apply, φ, A, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hcomp
    have hvec : (fun l : Fin N ↦ a l i) = ∑ l : Fin N, a l i • Pi.single l (1 : ℝ) := by
      ext l'
      simp [Pi.single_apply]
    have hα_expand : α (fun l : Fin N ↦ a l i) = ∑ l : Fin N, α (Pi.single l 1) * a l i := by
      rw [hvec, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hlog : Real.log (xstar i / xtilde i) =
        ∑ l : Fin N, α (Pi.single l 1) * (a l i / γ i) := by
      have hγi : γ i ≠ 0 := (hγ i).ne'
      calc Real.log (xstar i / xtilde i)
          = (γ i * Real.log (xstar i / xtilde i)) / γ i := by field_simp [hγi]
        _ = (α (fun l : Fin N ↦ a l i)) / γ i := by rw [← hcomp]
        _ = (∑ l : Fin N, α (Pi.single l 1) * a l i) / γ i := by rw [hα_expand]
        _ = ∑ l : Fin N, α (Pi.single l 1) * (a l i / γ i) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hexp : xstar i / xtilde i =
        ∏ l : Fin N, (Real.exp (α (Pi.single l 1))) ^ (a l i / γ i) := by
      rw [← Real.exp_log (div_pos (hxstar_pos i) (hxtilde i)), hlog, Real.exp_sum]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    exact (div_eq_iff (hxtilde i).ne').mp hexp
  · rintro ⟨d, hd_pos, hform, hfeas⟩
    have hxstar_pos : xstar ∈ PosOrthant ι := fun i ↦ by
      rw [hform i]
      exact mul_pos (Finset.prod_pos fun l _ ↦ Real.rpow_pos_of_pos (hd_pos l) _) (hxtilde i)
    refine ⟨fun x hx ↦ ?_, hfeas⟩
    have hlog_eq : ∀ i : ι, γ i * Real.log (xstar i / xtilde i) =
        ∑ l : Fin N, Real.log (d l) * a l i := by
      intro i
      rw [hform i, mul_div_cancel_right₀ _ (hxtilde i).ne',
        Real.log_prod (s := Finset.univ) (f := fun l : Fin N ↦ (d l) ^ (a l i / γ i))
          (fun l _ ↦ (Real.rpow_pos_of_pos (hd_pos l) _).ne'),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Real.log_rpow (hd_pos l)]
      have hγi : γ i ≠ 0 := (hγ i).ne'
      field_simp [hγi]
    have h3pt := weightedKL_three_point γ hx.1 hxtilde hxstar_pos
    have hnonneg : 0 ≤ weightedKL γ x xstar :=
      weightedKL_nonneg (fun i ↦ (hγ i).le) hx.1 hxstar_pos
    have horth : ∑ i : ι, γ i * Real.log (xstar i / xtilde i) * (x i - xstar i) = 0 := by
      simp_rw [hlog_eq, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hsub : ∑ i : ι, Real.log (d l) * a l i * (x i - xstar i) =
          Real.log (d l) * ((∑ i : ι, a l i * x i) - (∑ i : ι, a l i * xstar i)) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsub, hx.2 l, hfeas l, sub_self, mul_zero]
    change weightedKL γ xstar xtilde ≤ weightedKL γ x xtilde
    linarith

/-- **Lemma `lem:lembasic`**: Single-constraint KL projection characterisation (`N = 1`).
For `xhat ∈ PosOrthant ι` and `γ > 0`, `xstar ∈ NonnegOrthant ι` minimises `weightedKL γ · xhat`
subject to `∑_i a_i x_i = btilde` if and only if there exists `c > 0` such that
`xstar i = c ^ (a i / γ i) * xhat i` and `∑_i a_i xhat_i c ^ (a_i / γ_i) = btilde`. -/
theorem isMinOn_singleConstraint_weightedKL_iff {xhat γ : ι → ℝ}
    (hxhat : xhat ∈ PosOrthant ι) (hγ : ∀ i, 0 < γ i)
    (a : ι → ℝ) (btilde : ℝ)
    (hint : ∃ x ∈ PosOrthant ι, ∑ i : ι, a i * x i = btilde)
    {xstar : ι → ℝ} (hxstar_nonneg : xstar ∈ NonnegOrthant ι) :
    (IsMinOn (fun x ↦ weightedKL γ x xhat)
        (NonnegOrthant ι ∩ {x | ∑ i : ι, a i * x i = btilde}) xstar ∧
      ∑ i : ι, a i * xstar i = btilde) ↔
    (∃ c : ℝ, 0 < c ∧
      (∀ i : ι, xstar i = c ^ (a i / γ i) * xhat i) ∧
      ∑ i : ι, a i * xhat i * c ^ (a i / γ i) = btilde) := by
  obtain ⟨x₀, hx₀_pos, hx₀_eq⟩ := hint
  have h2 := isMinOn_weightedKL_iff_exists_scaling (N := 1) hxhat hγ
    (fun _ ↦ a) (fun _ ↦ btilde)
    (fun i ↦ ⟨x₀, posOrthant_subset_nonnegOrthant ι hx₀_pos, fun _ ↦ hx₀_eq, hx₀_pos i⟩)
    hxstar_nonneg
  simp only [Fin.forall_fin_one, Fin.prod_univ_one] at h2
  rw [h2]
  constructor
  · rintro ⟨d, hd0, hform, hfeas⟩
    refine ⟨d 0, hd0, hform, ?_⟩
    calc ∑ i : ι, a i * xhat i * (d 0) ^ (a i / γ i)
        = ∑ i : ι, a i * xstar i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hform i]; ring
      _ = btilde := hfeas
  · rintro ⟨c, hc0, hform, hsum⟩
    refine ⟨fun _ ↦ c, hc0, hform, ?_⟩
    calc ∑ i : ι, a i * xstar i
        = ∑ i : ι, a i * xhat i * c ^ (a i / γ i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hform i]; ring
      _ = btilde := hsum

/-! ### Existence and uniqueness of positive 1D scaling multipliers -/

/-- **Remark `rem:f(c) = 0` (hard constraint case)**: When `a_i > 0`, `γ_i > 0`, `xhat_i > 0`,
`btilde > 0`, and `Nonempty ι`, there exists a unique `c > 0` solving
`∑ i, a i * xhat i * c ^ (a i / γ i) = btilde`. -/
theorem existsUnique_singleStep_root_of_pos [Nonempty ι] {a γ xhat : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hγ : ∀ i, 0 < γ i) (hxhat : ∀ i, 0 < xhat i)
    {btilde : ℝ} (hbtilde : 0 < btilde) :
    ∃! c : ℝ, 0 < c ∧ ∑ i : ι, a i * xhat i * c ^ (a i / γ i) = btilde := by
  let f : ℝ → ℝ := fun c ↦ ∑ i : ι, a i * xhat i * c ^ (a i / γ i)
  have hf_cont : ContinuousOn f (Ioi 0) :=
    continuousOn_sum_finset Finset.univ fun i _ ↦
      continuousOn_const.mul (ContinuousOn.rpow continuousOn_id continuousOn_const
        fun _ hc ↦ Or.inl (ne_of_gt hc))
  have hf_strictMono : StrictMonoOn f (Ioi 0) := by
    intro c₁ hc₁ c₂ hc₂ hlt
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    refine mul_lt_mul_of_pos_left ?_ (mul_pos (ha i) (hxhat i))
    exact Real.rpow_lt_rpow hc₁.le hlt (div_pos (ha i) (hγ i))
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let p₀ : ℝ := a i₀ / γ i₀
  have hp₀ : 0 < p₀ := div_pos (ha i₀) (hγ i₀)
  let c_hi : ℝ := max 2 ((btilde / (a i₀ * xhat i₀) + 1) ^ p₀⁻¹)
  have hc_hi_pos : 0 < c_hi := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hf_hi : btilde ≤ f c_hi := by
    have hax_pos : 0 < a i₀ * xhat i₀ := mul_pos (ha i₀) (hxhat i₀)
    have hbase_pos : 0 < btilde / (a i₀ * xhat i₀) + 1 := by positivity
    have hterm : btilde ≤ a i₀ * xhat i₀ * c_hi ^ (a i₀ / γ i₀) := by
      have hc_ge : (btilde / (a i₀ * xhat i₀) + 1) ^ p₀⁻¹ ≤ c_hi := le_max_right _ _
      have hrpow : btilde / (a i₀ * xhat i₀) + 1 ≤ c_hi ^ p₀ := by
        calc btilde / (a i₀ * xhat i₀) + 1
            = ((btilde / (a i₀ * xhat i₀) + 1) ^ p₀⁻¹) ^ p₀ := by
              rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ hp₀.ne', Real.rpow_one]
          _ ≤ c_hi ^ p₀ := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hc_ge hp₀.le
      have ha0 : a i₀ ≠ 0 := (ha i₀).ne'
      have hx0 : xhat i₀ ≠ 0 := (hxhat i₀).ne'
      calc btilde ≤ a i₀ * xhat i₀ * (btilde / (a i₀ * xhat i₀) + 1) := by
            field_simp [ha0, hx0]; linarith
        _ ≤ a i₀ * xhat i₀ * c_hi ^ p₀ := mul_le_mul_of_nonneg_left hrpow hax_pos.le
    exact hterm.trans (Finset.single_le_sum (f := fun i ↦ a i * xhat i * c_hi ^ (a i / γ i))
      (fun i _ ↦ mul_nonneg (mul_nonneg (ha i).le (hxhat i).le)
        (Real.rpow_nonneg hc_hi_pos.le _)) (Finset.mem_univ i₀))
  let S_tot : ℝ := ∑ i : ι, a i * xhat i
  have hS_pos : 0 < S_tot :=
    Finset.sum_pos (fun i _ ↦ mul_pos (ha i) (hxhat i)) Finset.univ_nonempty
  let q_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ a i / γ i
  have hq_pos : 0 < q_min := by
    rw [Finset.lt_inf'_iff Finset.univ_nonempty]
    intro i _; exact div_pos (ha i) (hγ i)
  let c_lo : ℝ := min (1 / 2) ((btilde / (2 * S_tot)) ^ q_min⁻¹)
  have hc_lo_pos : 0 < c_lo := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hc_lo_le_one : c_lo ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hf_lo : f c_lo ≤ btilde := by
    have hrpow_le : ∀ i : ι, c_lo ^ (a i / γ i) ≤ c_lo ^ q_min := fun i ↦
      Real.rpow_le_rpow_of_exponent_ge hc_lo_pos hc_lo_le_one
        (Finset.inf'_le (fun j ↦ a j / γ j) (Finset.mem_univ i))
    have hc_lo_q : c_lo ^ q_min ≤ btilde / (2 * S_tot) := by
      have hbase_pos : 0 < btilde / (2 * S_tot) := by positivity
      calc c_lo ^ q_min
          ≤ ((btilde / (2 * S_tot)) ^ q_min⁻¹) ^ q_min :=
            Real.rpow_le_rpow hc_lo_pos.le (min_le_right _ _) hq_pos.le
        _ = btilde / (2 * S_tot) := by
            rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ hq_pos.ne', Real.rpow_one]
    calc f c_lo ≤ ∑ i : ι, a i * xhat i * (btilde / (2 * S_tot)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left ((hrpow_le i).trans hc_lo_q)
            (mul_nonneg (ha i).le (hxhat i).le)
      _ = S_tot * (btilde / (2 * S_tot)) := by rw [← Finset.sum_mul]
      _ = btilde / 2 := by field_simp [hS_pos.ne']
      _ ≤ btilde := by linarith
  have hc_le : c_lo ≤ c_hi :=
    hc_lo_le_one.trans ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
  obtain ⟨c, hc_mem, hfc⟩ := intermediate_value_Icc hc_le
    (hf_cont.mono fun x hx ↦ lt_of_lt_of_le hc_lo_pos hx.1) ⟨hf_lo, hf_hi⟩
  refine ⟨c, ⟨lt_of_lt_of_le hc_lo_pos hc_mem.1, hfc⟩, ?_⟩
  rintro c' ⟨hc'0, hfc'⟩
  exact hf_strictMono.injOn hc'0 (lt_of_lt_of_le hc_lo_pos hc_mem.1) (hfc'.trans hfc.symm)

/-- **Slack-step root existence & uniqueness**: When `a_i ≥ 0` with at
least one `a_{i₀} > 0`, `γ_i > 0`, `xhat_i > 0`, `bhat > 0`, and `γ_s > 0`, there exists a unique
`c > 0` solving `∑ i, a i * xhat i * c ^ (a i / γ i) - bhat * c ^ (-1 / γ_s) = 0`. -/
theorem existsUnique_slackStep_root {a γ xhat : ι → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_pos : ∃ i₀ : ι, 0 < a i₀)
    (hγ : ∀ i, 0 < γ i) (hxhat : ∀ i, 0 < xhat i)
    {bhat γ_s : ℝ} (hbhat : 0 < bhat) (hγ_s : 0 < γ_s) :
    ∃! c : ℝ, 0 < c ∧
      (∑ i : ι, a i * xhat i * c ^ (a i / γ i)) - bhat * c ^ (-1 / γ_s) = 0 := by
  let g : ℝ → ℝ := fun c ↦ (∑ i : ι, a i * xhat i * c ^ (a i / γ i)) - bhat * c ^ (-1 / γ_s)
  have hg_cont : ContinuousOn g (Ioi 0) :=
    (continuousOn_sum_finset Finset.univ fun i _ ↦
      continuousOn_const.mul (ContinuousOn.rpow continuousOn_id continuousOn_const
        fun _ hc ↦ Or.inl (ne_of_gt hc))).sub
      (continuousOn_const.mul (ContinuousOn.rpow continuousOn_id continuousOn_const
        fun _ hc ↦ Or.inl (ne_of_gt hc)))
  obtain ⟨i₀, hai₀⟩ := ha_pos
  have hg_strictMono : StrictMonoOn g (Ioi 0) := by
    intro c₁ hc₁ c₂ hc₂ hlt
    have hsum_le : (∑ i : ι, a i * xhat i * c₁ ^ (a i / γ i)) ≤
        ∑ i : ι, a i * xhat i * c₂ ^ (a i / γ i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ha_nonneg i) (hxhat i).le)
      exact Real.rpow_le_rpow hc₁.le hlt.le (div_nonneg (ha_nonneg i) (hγ i).le)
    have hneg_lt : -(bhat * c₁ ^ (-1 / γ_s)) < -(bhat * c₂ ^ (-1 / γ_s)) := by
      rw [neg_lt_neg_iff]
      refine mul_lt_mul_of_pos_left ?_ hbhat
      exact Real.rpow_lt_rpow_of_neg hc₁ hlt (div_neg_of_neg_of_pos (by norm_num) hγ_s)
    dsimp [g]
    linarith
  let S_tot : ℝ := ∑ i : ι, a i * xhat i
  have hS_pos : 0 < S_tot :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (ha_nonneg i) (hxhat i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos hai₀ (hxhat i₀)⟩
  let c_lo : ℝ := min (1 / 2) ((bhat / (S_tot + 1)) ^ γ_s)
  have hc_lo_pos : 0 < c_lo := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hc_lo_le_one : c_lo ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hg_lo : g c_lo ≤ 0 := by
    have hsum_le : (∑ i : ι, a i * xhat i * c_lo ^ (a i / γ i)) ≤ S_tot := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hr : c_lo ^ (a i / γ i) ≤ 1 :=
        Real.rpow_le_one hc_lo_pos.le hc_lo_le_one (div_nonneg (ha_nonneg i) (hγ i).le)
      nlinarith [mul_nonneg (ha_nonneg i) (hxhat i).le]
    have hterm_ge : S_tot + 1 ≤ bhat * c_lo ^ (-1 / γ_s) := by
      have hbase_pos : 0 < bhat / (S_tot + 1) := by positivity
      have h1 : c_lo ≤ (bhat / (S_tot + 1)) ^ γ_s := min_le_right _ _
      have hr : ((bhat / (S_tot + 1)) ^ γ_s) ^ (-1 / γ_s) ≤ c_lo ^ (-1 / γ_s) :=
        Real.rpow_le_rpow_of_nonpos hc_lo_pos h1
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hγ_s.le)
      have hsimp : ((bhat / (S_tot + 1)) ^ γ_s) ^ (-1 / γ_s) = (S_tot + 1) / bhat := by
        rw [← Real.rpow_mul hbase_pos.le, mul_div_cancel₀ (-1 : ℝ) hγ_s.ne',
          Real.rpow_neg_one, inv_div]
      rw [hsimp] at hr
      calc S_tot + 1 = bhat * ((S_tot + 1) / bhat) := by field_simp [hbhat.ne']
        _ ≤ bhat * c_lo ^ (-1 / γ_s) := mul_le_mul_of_nonneg_left hr hbhat.le
    dsimp [g]
    linarith
  let p₀ : ℝ := a i₀ / γ i₀
  have hp₀ : 0 < p₀ := div_pos hai₀ (hγ i₀)
  let c_hi : ℝ := max 2 (((bhat + 1) / (a i₀ * xhat i₀)) ^ p₀⁻¹)
  have hc_hi_ge_one : 1 ≤ c_hi := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  have hc_hi_pos : 0 < c_hi := lt_of_lt_of_le zero_lt_one hc_hi_ge_one
  have hg_hi : 0 ≤ g c_hi := by
    have hax_pos : 0 < a i₀ * xhat i₀ := mul_pos hai₀ (hxhat i₀)
    have hbase_pos : 0 < (bhat + 1) / (a i₀ * xhat i₀) := by positivity
    have h1 : ((bhat + 1) / (a i₀ * xhat i₀)) ^ p₀⁻¹ ≤ c_hi := le_max_right _ _
    have hr : (bhat + 1) / (a i₀ * xhat i₀) ≤ c_hi ^ p₀ := by
      calc (bhat + 1) / (a i₀ * xhat i₀)
          = (((bhat + 1) / (a i₀ * xhat i₀)) ^ p₀⁻¹) ^ p₀ := by
            rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ hp₀.ne', Real.rpow_one]
        _ ≤ c_hi ^ p₀ := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) h1 hp₀.le
    have ha0 : a i₀ ≠ 0 := hai₀.ne'
    have hx0 : xhat i₀ ≠ 0 := (hxhat i₀).ne'
    have hsum_ge : bhat + 1 ≤ ∑ i : ι, a i * xhat i * c_hi ^ (a i / γ i) := by
      calc bhat + 1 = a i₀ * xhat i₀ * ((bhat + 1) / (a i₀ * xhat i₀)) := by
            field_simp [ha0, hx0]
        _ ≤ a i₀ * xhat i₀ * c_hi ^ (a i₀ / γ i₀) := mul_le_mul_of_nonneg_left hr hax_pos.le
        _ ≤ ∑ i : ι, a i * xhat i * c_hi ^ (a i / γ i) :=
            Finset.single_le_sum (f := fun i ↦ a i * xhat i * c_hi ^ (a i / γ i))
              (fun i _ ↦ mul_nonneg (mul_nonneg (ha_nonneg i) (hxhat i).le)
                (Real.rpow_nonneg hc_hi_pos.le _))
              (Finset.mem_univ i₀)
    have hslack_le : bhat * c_hi ^ (-1 / γ_s) ≤ bhat := by
      have hr1 : c_hi ^ (-1 / γ_s) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hc_hi_ge_one
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hγ_s.le)
      nlinarith
    dsimp [g]
    linarith
  have hc_le : c_lo ≤ c_hi := hc_lo_le_one.trans hc_hi_ge_one
  obtain ⟨c, hc_mem, hgc⟩ := intermediate_value_Icc hc_le
    (hg_cont.mono fun x hx ↦ lt_of_lt_of_le hc_lo_pos hx.1) ⟨hg_lo, hg_hi⟩
  refine ⟨c, ⟨lt_of_lt_of_le hc_lo_pos hc_mem.1, hgc⟩, ?_⟩
  rintro c' ⟨hc'0, hgc'⟩
  exact hg_strictMono.injOn hc'0 (lt_of_lt_of_le hc_lo_pos hc_mem.1) (hgc'.trans hgc.symm)

end InteriorScaling

end Papers.arxiv_2606_26739
