module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Trung Hieu, "A connectedness result for
   convex polynomial multi-objective optimization without boundedness", arXiv:2610.01029,
   https://arxiv.org/abs/2610.01029. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Papers.arxiv_2610_01029.Defs
public import Papers.arxiv_2610_01029.RecessionAndFrankWolfe

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Scalarization Identity and Bicriteria Connectedness

This module formalizes the scalarization identity (`\label{eq:scalar}`) and all of Section 3
(`\label{sec:bi}`, the bicriteria case `m = 2`) of `arXiv:2610.01029`:

- **Scalarization identity (`\label{eq:scalar}`)**: `weakParetoSet_eq_iUnion_scalarSolutionMap`,
  proved via Sion's minimax quantifier swap
  (`Optimization.forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn`),
  and its specialization `bicriteriaUnion_Icc_eq_weakParetoSet` (`W_{[0,1]} = Sol^w(K, (u, v))`).
- **Segment lemma (`\label{lm:segment}`)**: `lm_segment_nonempty` and `lm_segment_bound`,
  establishing nonemptiness of hierarchical minimizers `z^* ∈ argmin_{W_0} v`,
  `w^* ∈ argmin_{W_1} u` and the uniform bounds `v(x_t) ≤ v(z^*)`, `u(x_t) ≤ u(w^*)` for
  `t ∈ (0, 1)`.
- **Nondegenerate bicriteria connectedness (`\label{lm:Kc}`, `\label{prop:nondeg}`)**:
  compactness of `K_c = {x ∈ K | u(x) ≤ c ∧ v(x) ≤ c}` when `D = {0}` and connectedness of
  `W_{[0,1]}`.
- **Degenerate dimensional reduction (`\label{prop:deg}`, `\label{eq:Wdeg}`)**:
  homeomorphisms `W_{[0,1]} ≃ₜ W'_{[0,1]} × [0, ∞)` (when `J^c ≠ ∅`) and
  `W_{[0,1]} ≃ₜ W'_{[0,1]} × ℝ` (when `J^c = ∅`).
- **Bicriteria connectedness theorem (`\label{prop:bi}`)**: induction on the ambient dimension `n`.

## Main declarations

- `Papers.«arxiv-2610.01029».weakParetoSet_eq_iUnion_scalarSolutionMap`
- `Papers.«arxiv-2610.01029».pairObj`
- `Papers.«arxiv-2610.01029».bicriteriaUnion_Icc_eq_weakParetoSet`
- `Papers.«arxiv-2610.01029».lm_segment_nonempty`
- `Papers.«arxiv-2610.01029».lm_segment_bound`
- `Papers.«arxiv-2610.01029».bicriteriaSublevel`
- `Papers.«arxiv-2610.01029».lm_Kc`
- `Papers.«arxiv-2610.01029».prop_nondeg`
- `Papers.«arxiv-2610.01029».prop_deg_nonempty`
- `Papers.«arxiv-2610.01029».prop_deg_empty`
- `Papers.«arxiv-2610.01029».prop_bi`

## Source correspondence

- `\label{eq:scalar}` (`connected.tex:132-134`): `weakParetoSet_eq_iUnion_scalarSolutionMap`.
- `\label{lm:segment}` (`connected.tex:243-250`): `lm_segment_nonempty`, `lm_segment_bound`.
- `\label{lm:Kc}` (`connected.tex:282-284`): `lm_Kc`.
- `\label{prop:nondeg}` (`connected.tex:299-301`): `prop_nondeg`.
- `\label{prop:deg}`, `\label{eq:Wdeg}` (`connected.tex:382-392`): `prop_deg_nonempty`,
  `prop_deg_empty`.
- `\label{prop:bi}` (`connected.tex:511-514`): `prop_bi`.
-/

@[expose] public section

namespace Papers.arxiv_2610_01029

open Set Filter Topology MvPolynomial

/-! ### Scalarization Identity (`\label{eq:scalar}`) -/

section Scalarization

variable {n m s : ℕ}

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {ι : Type*} [Fintype ι]
    {g : ι → α → ℝ} (hg : ∀ i, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i, g i x) := by
  classical
  suffices h : ∀ S : Finset ι, Continuous (fun x ↦ ∑ i ∈ S, g i x) from h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a S ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a S, g i x) = fun x ↦ g a x + ∑ i ∈ S, g i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hg a).add ih

/-- **Equation `\label{eq:scalar}`**: For convex `K ⊆ Fin n → ℝ` and convex polynomials
`f_1, …, f_m`, the weak Pareto solution set `Sol^w(K, f)` equals `⋃ ξ ∈ Λ, Θ(ξ)`. -/
theorem weakParetoSet_eq_iUnion_scalarSolutionMap {K : Set (Fin n → ℝ)} (hK : Convex ℝ K)
    {f : Fin m → MvPolynomial (Fin n) ℝ} (hf : ∀ i, IsConvexPoly (f i)) :
    Multiobjective.weakParetoSet K (fun x i ↦ polyEval (f i) x) =
      ⋃ ξ ∈ effectiveDomain K f, scalarSolutionMap K f ξ := by
  ext xStar
  simp only [Multiobjective.mem_weakParetoSet_iff, Multiobjective.isWeaklyEfficient_iff,
    mem_iUnion, mem_effectiveDomain_iff, mem_scalarSolutionMap_iff, exists_prop]
  constructor
  · rintro ⟨hxStarK, hno⟩
    have hm : 0 < m := by
      by_contra hm0
      have h0 : m = 0 := by omega
      subst h0
      exact hno xStar hxStarK (fun i ↦ Fin.elim0 i)
    let L : (Fin n → ℝ) → (Fin m → ℝ) → ℝ :=
      fun x ξ ↦ ∑ i, ξ i * (polyEval (f i) x - polyEval (f i) xStar)
    have hY_ne : (Multiobjective.stdSimplexSet m).Nonempty :=
      (Multiobjective.stdSimplexSet_nonempty_iff).mpr hm
    have hY_conv : Convex ℝ (Multiobjective.stdSimplexSet m) :=
      Multiobjective.convex_stdSimplexSet m
    have hY_comp : IsCompact (Multiobjective.stdSimplexSet m) :=
      Multiobjective.isCompact_stdSimplexSet m
    have hcont_x : ∀ ξ ∈ Multiobjective.stdSimplexSet m, ContinuousOn (fun x ↦ L x ξ) K := by
      intro ξ _
      exact (continuous_sum_univ fun i ↦
        continuous_const.mul ((continuous_polyEval (f i)).sub continuous_const)).continuousOn
    have hconv_x : ∀ ξ ∈ Multiobjective.stdSimplexSet m, ConvexOn ℝ K (fun x ↦ L x ξ) := by
      intro ξ hξ
      refine ⟨hK, fun x hx y hy a b ha hb hab ↦ ?_⟩
      simp only [L, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hfi : polyEval (f i) (a • x + b • y) ≤
          a * polyEval (f i) x + b * polyEval (f i) y :=
        (hf i).2 (mem_univ x) (mem_univ y) ha hb hab
      have hξi : 0 ≤ ξ i := hξ.1 i
      have hlin : polyEval (f i) (a • x + b • y) - polyEval (f i) xStar ≤
          a * (polyEval (f i) x - polyEval (f i) xStar) +
            b * (polyEval (f i) y - polyEval (f i) xStar) := by
        calc polyEval (f i) (a • x + b • y) - polyEval (f i) xStar
            ≤ a * polyEval (f i) x + b * polyEval (f i) y - (a + b) * polyEval (f i) xStar := by
              rw [hab, one_mul]; linarith
          _ = a * (polyEval (f i) x - polyEval (f i) xStar) +
                b * (polyEval (f i) y - polyEval (f i) xStar) := by ring
      calc ξ i * (polyEval (f i) (a • x + b • y) - polyEval (f i) xStar)
          ≤ ξ i * (a * (polyEval (f i) x - polyEval (f i) xStar) +
              b * (polyEval (f i) y - polyEval (f i) xStar)) :=
            mul_le_mul_of_nonneg_left hlin hξi
        _ = a * (ξ i * (polyEval (f i) x - polyEval (f i) xStar)) +
              b * (ξ i * (polyEval (f i) y - polyEval (f i) xStar)) := by ring
    have hcont_y : ∀ x ∈ K, ContinuousOn (fun ξ ↦ L x ξ) (Multiobjective.stdSimplexSet m) := by
      intro x _
      exact (continuous_sum_univ fun i ↦
        (continuous_apply i).mul continuous_const).continuousOn
    have hconc_y : ∀ x ∈ K, ConcaveOn ℝ (Multiobjective.stdSimplexSet m) (fun ξ ↦ L x ξ) := by
      intro x _
      refine ⟨hY_conv, fun ξ₁ _ ξ₂ _ a b _ _ _ ↦ ?_⟩
      simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact le_of_eq (by ring)
    have hex_forall : ∀ x ∈ K, ∃ ξ ∈ Multiobjective.stdSimplexSet m, 0 ≤ L x ξ := by
      intro x hxK
      have hnot_all : ¬ ∀ i : Fin m, polyEval (f i) x < polyEval (f i) xStar :=
        fun hall ↦ hno x hxK hall
      push Not at hnot_all
      obtain ⟨i₀, hi₀⟩ := hnot_all
      refine ⟨Pi.single i₀ (1 : ℝ), ?_, ?_⟩
      · rw [Multiobjective.mem_stdSimplexSet_iff]
        refine ⟨fun i ↦ ?_, by simp⟩
        by_cases hi : i = i₀ <;> simp [hi]
      · simp only [L]
        rw [Finset.sum_eq_single i₀]
        · simp; linarith
        · intro i _ hi
          simp [Pi.single_eq_of_ne hi]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    obtain ⟨ξ, hξ_mem, hξ_ge⟩ :=
      (Optimization.forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn
        hY_ne hY_conv hY_comp hcont_x hconv_x hcont_y hconc_y).mp hex_forall
    have hmin : IsMinOn (polyEval (weightedPoly ξ f)) K xStar := by
      intro x hxK
      have h0 := hξ_ge x hxK
      have hsum1 : ∑ i : Fin m, ξ i = 1 := hξ_mem.2
      have hdiff : L x ξ =
          polyEval (weightedPoly ξ f) x - polyEval (weightedPoly ξ f) xStar := by
        simp only [L, polyEval_weightedPoly, Multiobjective.weightedObj_apply, mul_sub,
          Finset.sum_sub_distrib]
      rw [hdiff] at h0
      exact sub_nonneg.mp h0
    exact ⟨ξ, ⟨hξ_mem, ⟨xStar, hxStarK, hmin⟩⟩, hxStarK, hmin⟩
  · rintro ⟨ξ, ⟨hξ_mem, _⟩, hxStarK, hmin⟩
    have hpos : ∃ i₀ : Fin m, 0 < ξ i₀ := by
      by_contra hnp
      push Not at hnp
      have hsum_le : ∑ i : Fin m, ξ i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hnp i
      linarith [hξ_mem.2]
    have hmin' : IsMinOn (Multiobjective.weightedObj ξ (fun x i ↦ polyEval (f i) x)) K xStar := by
      intro x hxK
      simpa only [polyEval_weightedPoly] using hmin hxK
    exact Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj hxStarK hξ_mem.1 hpos hmin'

/-- Two-element objective tuple `![u, v]` for bicriteria problems (`\label{sec:bi}`). -/
def pairObj (u v : MvPolynomial (Fin n) ℝ) : Fin 2 → MvPolynomial (Fin n) ℝ :=
  ![u, v]

@[simp]
theorem pairObj_zero (u v : MvPolynomial (Fin n) ℝ) : pairObj u v 0 = u := rfl

@[simp]
theorem pairObj_one (u v : MvPolynomial (Fin n) ℝ) : pairObj u v 1 = v := rfl

/-- Identification `W_{[0,1]} = Sol^w(K, (u, v))` (`connected.tex:227`). -/
theorem bicriteriaUnion_Icc_eq_weakParetoSet {K : Set (Fin n → ℝ)} (hK : Convex ℝ K)
    {u v : MvPolynomial (Fin n) ℝ} (hu : IsConvexPoly u) (hv : IsConvexPoly v) :
    bicriteriaUnion K u v (Set.Icc 0 1) =
      Multiobjective.weakParetoSet K (fun x i ↦ polyEval (pairObj u v i) x) := by
  have hpair : ∀ i : Fin 2, IsConvexPoly (pairObj u v i) := by
    intro i; fin_cases i <;> assumption
  rw [weakParetoSet_eq_iUnion_scalarSolutionMap hK hpair]
  ext x
  simp only [mem_bicriteriaUnion_iff, mem_iUnion, mem_effectiveDomain_iff, exists_prop]
  constructor
  · rintro ⟨t, ht, hx⟩
    let ξ : Fin 2 → ℝ := ![1 - t, t]
    have hξ_mem : ξ ∈ Multiobjective.stdSimplexSet 2 := by
      rw [Multiobjective.mem_stdSimplexSet_iff]
      refine ⟨fun i ↦ ?_, by simp [ξ, Fin.sum_univ_two]⟩
      fin_cases i
      · simp [ξ, ht.2]
      · simp [ξ, ht.1]
    have hw_eq : weightedPoly ξ (pairObj u v) = bicriteriaPoly u v t := by
      rw [weightedPoly_def, bicriteriaPoly_def]
      simp [Fin.sum_univ_two, ξ]
    have hx_sol : x ∈ scalarSolutionMap K (pairObj u v) ξ := by
      rw [scalarSolutionMap_def, hw_eq]
      exact hx
    exact ⟨ξ, ⟨hξ_mem, ⟨x, hx_sol⟩⟩, hx_sol⟩
  · rintro ⟨ξ, ⟨hξ_mem, _⟩, hx⟩
    have hsum : ξ 0 + ξ 1 = 1 := by simpa [Fin.sum_univ_two] using hξ_mem.2
    refine ⟨ξ 1, ⟨hξ_mem.1 1, by linarith [hξ_mem.1 0]⟩, ?_⟩
    have hw_eq : bicriteriaPoly u v (ξ 1) = weightedPoly ξ (pairObj u v) := by
      have h0 : 1 - ξ 1 = ξ 0 := by linarith
      rw [weightedPoly_def, bicriteriaPoly_def]
      simp [Fin.sum_univ_two, h0]
    rw [bicriteriaSlice_def, hw_eq]
    exact hx

end Scalarization

/-! ### Segment Lemma (`\label{lm:segment}`) -/

section SegmentLemma

variable {n s : ℕ}

/-- **Lemma `\label{lm:segment}(i)`**: When `u, v` are convex polynomials bounded from below on a
nonempty convex polynomial constraint set `K`, `W_0 = argmin_K u` and `W_1 = argmin_K v` are
nonempty, `v` attains its minimum over `W_0` at some `z^*`, and `u` attains its minimum over `W_1`
at some `w^*`. -/
theorem lm_segment_nonempty {g : Fin s → MvPolynomial (Fin n) ℝ}
    (hg : ∀ j, IsConvexPoly (g j)) (hK : (polyConstraintSet g).Nonempty)
    {u v : MvPolynomial (Fin n) ℝ} (hu : IsConvexPoly u) (hv : IsConvexPoly v)
    (hbdd_u : BddBelow (polyEval u '' polyConstraintSet g))
    (hbdd_v : BddBelow (polyEval v '' polyConstraintSet g)) :
    (bicriteriaSlice (polyConstraintSet g) u v 0).Nonempty ∧
    (bicriteriaSlice (polyConstraintSet g) u v 1).Nonempty ∧
    (argminSet (bicriteriaSlice (polyConstraintSet g) u v 0) (polyEval v)).Nonempty ∧
    (argminSet (bicriteriaSlice (polyConstraintSet g) u v 1) (polyEval u)).Nonempty := by
  let K := polyConstraintSet g
  have hW0_ne : (bicriteriaSlice K u v 0).Nonempty := by
    rw [bicriteriaSlice_zero]
    exact thm_FW n hg hK hu hbdd_u
  have hW1_ne : (bicriteriaSlice K u v 1).Nonempty := by
    rw [bicriteriaSlice_one]
    exact thm_FW n hg hK hv hbdd_v
  obtain ⟨x₀, hx₀⟩ := hW0_ne
  rw [bicriteriaSlice_zero] at hx₀
  let g₀ : Fin (s + 1) → MvPolynomial (Fin n) ℝ := Fin.snoc g (u - C (polyEval u x₀))
  have hW0_sys : bicriteriaSlice K u v 0 = polyConstraintSet g₀ := by
    ext x
    simp only [bicriteriaSlice_zero, mem_argminSet_iff, mem_polyConstraintSet_iff]
    constructor
    · rintro ⟨hxK, hmin⟩ j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp only [g₀, Fin.snoc_last, polyEval_sub, polyEval_C, sub_nonpos]
        exact hmin hx₀.1
      · simp only [g₀, Fin.snoc_castSucc]
        exact hxK k
    · intro hall
      refine ⟨fun k ↦ ?_, fun y hy ↦ ?_⟩
      · simpa [g₀] using hall k.castSucc
      · have hle : polyEval u x ≤ polyEval u x₀ := by
          simpa [g₀, Fin.snoc_last, polyEval_sub, polyEval_C, sub_nonpos] using hall (Fin.last s)
        exact hle.trans (hx₀.2 hy)
  have hg0 : ∀ j : Fin (s + 1), IsConvexPoly (g₀ j) := by
    intro j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simpa [g₀] using hu.sub_C (polyEval u x₀)
    · simpa [g₀] using hg k
  have hW0_ne' : (polyConstraintSet g₀).Nonempty := by
    rw [← hW0_sys, bicriteriaSlice_zero]
    exact ⟨x₀, hx₀⟩
  have hW0_sub : polyConstraintSet g₀ ⊆ K := by
    rw [← hW0_sys, bicriteriaSlice_zero]
    exact argminSet_subset K (polyEval u)
  have hbdd_v0 : BddBelow (polyEval v '' polyConstraintSet g₀) :=
    hbdd_v.mono (Set.image_mono hW0_sub)
  obtain ⟨zStar, hzStar_mem, hzStar_min⟩ := thm_FW n hg0 hW0_ne' hv hbdd_v0
  have hzStar : zStar ∈ argminSet (bicriteriaSlice K u v 0) (polyEval v) := by
    rw [hW0_sys]; exact ⟨hzStar_mem, hzStar_min⟩
  obtain ⟨x₁, hx₁⟩ := hW1_ne
  rw [bicriteriaSlice_one] at hx₁
  let g₁ : Fin (s + 1) → MvPolynomial (Fin n) ℝ := Fin.snoc g (v - C (polyEval v x₁))
  have hW1_sys : bicriteriaSlice K u v 1 = polyConstraintSet g₁ := by
    ext x
    simp only [bicriteriaSlice_one, mem_argminSet_iff, mem_polyConstraintSet_iff]
    constructor
    · rintro ⟨hxK, hmin⟩ j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp only [g₁, Fin.snoc_last, polyEval_sub, polyEval_C, sub_nonpos]
        exact hmin hx₁.1
      · simp only [g₁, Fin.snoc_castSucc]
        exact hxK k
    · intro hall
      refine ⟨fun k ↦ ?_, fun y hy ↦ ?_⟩
      · simpa [g₁] using hall k.castSucc
      · have hle : polyEval v x ≤ polyEval v x₁ := by
          simpa [g₁, Fin.snoc_last, polyEval_sub, polyEval_C, sub_nonpos] using hall (Fin.last s)
        exact hle.trans (hx₁.2 hy)
  have hg1 : ∀ j : Fin (s + 1), IsConvexPoly (g₁ j) := by
    intro j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simpa [g₁] using hv.sub_C (polyEval v x₁)
    · simpa [g₁] using hg k
  have hW1_ne' : (polyConstraintSet g₁).Nonempty := by
    rw [← hW1_sys, bicriteriaSlice_one]
    exact ⟨x₁, hx₁⟩
  have hW1_sub : polyConstraintSet g₁ ⊆ K := by
    rw [← hW1_sys, bicriteriaSlice_one]
    exact argminSet_subset K (polyEval v)
  have hbdd_u1 : BddBelow (polyEval u '' polyConstraintSet g₁) :=
    hbdd_u.mono (Set.image_mono hW1_sub)
  obtain ⟨wStar, hwStar_mem, hwStar_min⟩ := thm_FW n hg1 hW1_ne' hu hbdd_u1
  have hwStar : wStar ∈ argminSet (bicriteriaSlice K u v 1) (polyEval u) := by
    rw [hW1_sys]; exact ⟨hwStar_mem, hwStar_min⟩
  exact ⟨⟨x₀, by rwa [bicriteriaSlice_zero]⟩, ⟨x₁, by rwa [bicriteriaSlice_one]⟩,
    ⟨zStar, hzStar⟩, ⟨wStar, hwStar⟩⟩

/-- **Lemma `\label{lm:segment}(ii)`**: For every `t ∈ (0, 1)` and `x_t ∈ W_t`,
`v(x_t) ≤ v(z^*)` and `u(x_t) ≤ u(w^*)`. -/
theorem lm_segment_bound {K : Set (Fin n → ℝ)} {u v : MvPolynomial (Fin n) ℝ}
    {zStar wStar : Fin n → ℝ}
    (hzStar : zStar ∈ argminSet (bicriteriaSlice K u v 0) (polyEval v))
    (hwStar : wStar ∈ argminSet (bicriteriaSlice K u v 1) (polyEval u))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {xt : Fin n → ℝ} (hxt : xt ∈ bicriteriaSlice K u v t) :
    polyEval v xt ≤ polyEval v zStar ∧ polyEval u xt ≤ polyEval u wStar := by
  have hzW0 : zStar ∈ argminSet K (polyEval u) := by
    simpa only [bicriteriaSlice_zero] using hzStar.1
  have hwW1 : wStar ∈ argminSet K (polyEval v) := by
    simpa only [bicriteriaSlice_one] using hwStar.1
  constructor
  · have hpt := hxt.2 hzW0.1
    simp only [mem_ofPred_eq, polyEval_bicriteriaPoly] at hpt
    have hu_le : polyEval u zStar ≤ polyEval u xt := hzW0.2 hxt.1
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hmul1 : 0 ≤ (1 - t) * (polyEval u xt - polyEval u zStar) :=
      mul_nonneg h1t (sub_nonneg.mpr hu_le)
    have hmul2 : t * (polyEval v xt - polyEval v zStar) ≤ 0 := by linarith
    have hsub : polyEval v xt - polyEval v zStar ≤ 0 :=
      nonpos_of_mul_nonpos_right hmul2 ht.1
    linarith
  · have hpt := hxt.2 hwW1.1
    simp only [mem_ofPred_eq, polyEval_bicriteriaPoly] at hpt
    have hv_le : polyEval v wStar ≤ polyEval v xt := hwW1.2 hxt.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hmul1 : 0 ≤ t * (polyEval v xt - polyEval v wStar) :=
      mul_nonneg ht.1.le (sub_nonneg.mpr hv_le)
    have hmul2 : (1 - t) * (polyEval u xt - polyEval u wStar) ≤ 0 := by linarith
    have hsub : polyEval u xt - polyEval u wStar ≤ 0 :=
      nonpos_of_mul_nonpos_right hmul2 h1t
    linarith

end SegmentLemma

/-! ### Nondegenerate Bicriteria Case `D = {0}` (`\label{subs:nondeg}`) -/

section NondegenerateBicriteria

variable {n s : ℕ}

/-- The truncated feasible sublevel set `K_c = {x ∈ K | u(x) ≤ c ∧ v(x) ≤ c}`
(`\label{subs:nondeg}`). -/
def bicriteriaSublevel (K : Set (Fin n → ℝ)) (u v : MvPolynomial (Fin n) ℝ) (c : ℝ) :
    Set (Fin n → ℝ) :=
  {x ∈ K | polyEval u x ≤ c ∧ polyEval v x ≤ c}

@[simp]
theorem mem_bicriteriaSublevel_iff {K : Set (Fin n → ℝ)} {u v : MvPolynomial (Fin n) ℝ}
    {c : ℝ} {x : Fin n → ℝ} :
    x ∈ bicriteriaSublevel K u v c ↔ x ∈ K ∧ polyEval u x ≤ c ∧ polyEval v x ≤ c :=
  Iff.rfl

/-- **Lemma `\label{lm:Kc}`**: When `D = {0}`, `K_c` is compact for every `c ∈ ℝ`. -/
theorem lm_Kc {g : Fin s → MvPolynomial (Fin n) ℝ}
    (hg : ∀ j, IsConvexPoly (g j))
    {u v : MvPolynomial (Fin n) ℝ} (hu : IsConvexPoly u) (hv : IsConvexPoly v)
    (hbdd_u : BddBelow (polyEval u '' polyConstraintSet g))
    (hbdd_v : BddBelow (polyEval v '' polyConstraintSet g))
    (hD : commonConstancyCone (polyConstraintSet g) u v = ⊥) (c : ℝ) :
    IsCompact (bicriteriaSublevel (polyConstraintSet g) u v c) := by
  let K := polyConstraintSet g
  let Kc := bicriteriaSublevel K u v c
  by_cases hKc_ne : Kc.Nonempty
  · have hKc_closed : IsClosed Kc := by
      have heq : Kc = K ∩ ({x | polyEval u x ≤ c} ∩ {x | polyEval v x ≤ c}) := by
        ext x
        simp only [Kc, mem_bicriteriaSublevel_iff, mem_inter_iff, mem_ofPred_eq]
      rw [heq]
      exact (isClosed_polyConstraintSet g).inter
        ((isClosed_le (continuous_polyEval u) continuous_const).inter
          (isClosed_le (continuous_polyEval v) continuous_const))
    have hKc_conv : Convex ℝ Kc := by
      have heq : Kc = K ∩ ({x | polyEval u x ≤ c} ∩ {x | polyEval v x ≤ c}) := by
        ext x
        simp only [Kc, mem_bicriteriaSublevel_iff, mem_inter_iff, mem_ofPred_eq]
      rw [heq]
      refine (convex_polyConstraintSet hg).inter (Convex.inter ?_ ?_)
      · simpa only [mem_univ, true_and] using hu.convex_le c
      · simpa only [mem_univ, true_and] using hv.convex_le c
    have hKc_bdd : Bornology.IsBounded Kc := by
      by_contra hunbdd
      obtain ⟨d, hd_ne, hdKc⟩ :=
        exists_ne_zero_mem_recessionCone_of_not_isBounded hKc_conv hKc_closed hKc_ne hunbdd
      obtain ⟨x₀, hx₀⟩ := hKc_ne
      have hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • d ∈ Kc :=
        fun t ht ↦ Set.mem_recessionCone.mp hdKc x₀ hx₀ t ht
      obtain ⟨Mu, hMu⟩ := hbdd_u
      obtain ⟨Mv, hMv⟩ := hbdd_v
      have hu_const : ∀ (x : Fin n → ℝ) (σ : ℝ), polyEval u (x + σ • d) = polyEval u x :=
        ((cor_dicho hu ⟨x₀, Mu, fun t ht ↦ hMu ⟨x₀ + t • d, (hray t ht).1, rfl⟩⟩).resolve_right
          fun ⟨hall, _⟩ ↦ by
            obtain ⟨t, htgt, ht0⟩ :=
              ((hall x₀).eventually (eventually_gt_atTop c)).and
                (eventually_ge_atTop (0 : ℝ)) |>.exists
            linarith [(hray t ht0).2.1]).1
      have hv_const : ∀ (x : Fin n → ℝ) (σ : ℝ), polyEval v (x + σ • d) = polyEval v x :=
        ((cor_dicho hv ⟨x₀, Mv, fun t ht ↦ hMv ⟨x₀ + t • d, (hray t ht).1, rfl⟩⟩).resolve_right
          fun ⟨hall, _⟩ ↦ by
            obtain ⟨t, htgt, ht0⟩ :=
              ((hall x₀).eventually (eventually_gt_atTop c)).and
                (eventually_ge_atTop (0 : ℝ)) |>.exists
            linarith [(hray t ht0).2.2]).1
      have hdK : d ∈ Set.recessionCone ℝ K := by
        rw [Set.mem_recessionCone]
        intro x hx t ht
        let c' := max c (max (polyEval u x) (polyEval v x))
        let Kc' := bicriteriaSublevel K u v c'
        have hKc'_closed : IsClosed Kc' := by
          have heq : Kc' = K ∩ ({y | polyEval u y ≤ c'} ∩ {y | polyEval v y ≤ c'}) := by
            ext y
            simp only [Kc', mem_bicriteriaSublevel_iff, mem_inter_iff, mem_ofPred_eq]
          rw [heq]
          exact (isClosed_polyConstraintSet g).inter
            ((isClosed_le (continuous_polyEval u) continuous_const).inter
              (isClosed_le (continuous_polyEval v) continuous_const))
        have hKc'_conv : Convex ℝ Kc' := by
          have heq : Kc' = K ∩ ({y | polyEval u y ≤ c'} ∩ {y | polyEval v y ≤ c'}) := by
            ext y
            simp only [Kc', mem_bicriteriaSublevel_iff, mem_inter_iff, mem_ofPred_eq]
          rw [heq]
          refine (convex_polyConstraintSet hg).inter (Convex.inter ?_ ?_)
          · simpa only [mem_univ, true_and] using hu.convex_le c'
          · simpa only [mem_univ, true_and] using hv.convex_le c'
        have hx_mem : x ∈ Kc' :=
          ⟨hx, le_trans (le_max_left _ _) (le_max_right _ _),
            le_trans (le_max_right _ _) (le_max_right _ _)⟩
        have hlim_eps : Tendsto (fun m : ℕ ↦
            (1 - ((m : ℝ) + 1)⁻¹) • x + ((m : ℝ) + 1)⁻¹ • x₀ + t • d) atTop (𝓝 (x + t • d)) := by
          have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h1 : Tendsto (fun m : ℕ ↦ 1 - ((m : ℝ) + 1)⁻¹) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub hinv
          rw [sub_zero] at h1
          have h2 : Tendsto (fun m : ℕ ↦
              (1 - ((m : ℝ) + 1)⁻¹) • x + ((m : ℝ) + 1)⁻¹ • x₀) atTop
              (𝓝 ((1 : ℝ) • x + (0 : ℝ) • x₀)) :=
            (h1.smul tendsto_const_nhds).add (hinv.smul tendsto_const_nhds)
          rw [one_smul, zero_smul, add_zero] at h2
          exact h2.add tendsto_const_nhds
        refine (hKc'_closed.mem_of_tendsto hlim_eps (Eventually.of_forall fun m ↦ ?_)).1
        let ε : ℝ := ((m : ℝ) + 1)⁻¹
        have hε_pos : 0 < ε := by positivity
        have hε_le : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
        have hray_m : x₀ + (t / ε) • d ∈ Kc' := by
          have hm0 := hray (t / ε) (div_nonneg ht hε_pos.le)
          exact ⟨hm0.1, hm0.2.1.trans (le_max_left _ _), hm0.2.2.trans (le_max_left _ _)⟩
        have hcomb := hKc'_conv hx_mem hray_m (sub_nonneg.mpr hε_le) hε_pos.le (sub_add_cancel 1 ε)
        have heq : (1 - ε) • x + ε • (x₀ + (t / ε) • d) =
            (1 - ε) • x + ε • x₀ + t • d := by
          rw [smul_add, smul_smul, mul_div_cancel₀ _ hε_pos.ne', ← add_assoc]
        rwa [heq] at hcomb
      have hdD : d ∈ commonConstancyCone K u v :=
        (mem_commonConstancyCone_iff).mpr ⟨hdK, hu_const, hv_const⟩
      rw [hD, Submodule.mem_bot] at hdD
      exact hd_ne hdD
    exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hKc_closed, hKc_bdd⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKc_ne
    change IsCompact Kc
    rw [hKc_ne]
    exact isCompact_empty

/-- Upper hemicontinuity projection step for compact `C`: if `W_{[0,1]} ⊆ A ∪ B` and
`W_{[0,1]} ∩ (A ∩ B) = ∅` with `B` closed, then `{t ∈ [0,1] | W_t ⊆ A}` is open in `[0,1]`. -/
private lemma isOpen_bicriteriaSlice_subset_of_isClosed {C : Set (Fin n → ℝ)}
    (hC_comp : IsCompact C) {u v : MvPolynomial (Fin n) ℝ}
    {A B : Set (Fin n → ℝ)} (hB : IsClosed B)
    (hW_sub : bicriteriaUnion C u v (Set.Icc 0 1) ⊆ A ∪ B)
    (hW_not_both : ∀ x ∈ bicriteriaUnion C u v (Set.Icc 0 1), ¬ (x ∈ A ∧ x ∈ B)) :
    IsOpen {t : Set.Icc (0 : ℝ) 1 | bicriteriaSlice C u v t.1 ⊆ A} := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC_comp
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let G : Set (Set.Icc (0 : ℝ) 1 × C) :=
    {p : Set.Icc (0 : ℝ) 1 × C | p.2.1 ∈ B} ∩
      ⋂ y : C, {p : Set.Icc (0 : ℝ) 1 × C |
        polyEval (bicriteriaPoly u v p.1.1) p.2.1 ≤
          polyEval (bicriteriaPoly u v p.1.1) y.1}
  have hG_closed : IsClosed G := by
    refine (hB.preimage (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_iInter fun y ↦ isClosed_le ?_ ?_)
    · simp only [polyEval_bicriteriaPoly]
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_polyEval u).comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_polyEval v).comp (continuous_subtype_val.comp continuous_snd)))
    · simp only [polyEval_bicriteriaPoly]
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have hmemG : ∀ (t : Set.Icc (0 : ℝ) 1) (x : C),
      (t, x) ∈ G ↔ x.1 ∈ B ∧ x.1 ∈ bicriteriaSlice C u v t.1 := by
    intro t x
    simp only [G, mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_bicriteriaSlice_iff,
      x.2, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun y hyC ↦ h2 ⟨y, hyC⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun (y : C) ↦ h2 y.2⟩⟩
  have hproj_closed : IsClosed (Prod.fst '' G) :=
    (hG_closed.isCompact.image continuous_fst).isClosed
  have hT_eq : {t : Set.Icc (0 : ℝ) 1 | bicriteriaSlice C u v t.1 ⊆ A} = (Prod.fst '' G)ᶜ := by
    ext t
    simp only [mem_ofPred_eq, mem_compl_iff, mem_image]
    constructor
    · rintro ht ⟨⟨t', x⟩, hpG, rfl⟩
      obtain ⟨hxB, hxsl⟩ := (hmemG t' x).mp hpG
      have hwx : x.1 ∈ bicriteriaUnion C u v (Set.Icc 0 1) :=
        mem_bicriteriaUnion_iff.mpr ⟨t'.1, t'.2, hxsl⟩
      exact hW_not_both x.1 hwx ⟨ht hxsl, hxB⟩
    · intro hno x hxsl
      have hwx : x ∈ bicriteriaUnion C u v (Set.Icc 0 1) :=
        mem_bicriteriaUnion_iff.mpr ⟨t.1, t.2, hxsl⟩
      rcases hW_sub hwx with hxA | hxB
      · exact hxA
      · exact False.elim (hno ⟨(t, ⟨x, hxsl.1⟩), (hmemG t ⟨x, hxsl.1⟩).mpr ⟨hxB, hxsl⟩, rfl⟩)
  rw [hT_eq]
  exact hproj_closed.isOpen_compl

/-- Warburton's connectedness lemma for the bicriteria scalarization union over a nonempty
compact convex set `C ⊆ Fin n → ℝ`. -/
private lemma isConnected_bicriteriaUnion_of_isCompact_of_convex {C : Set (Fin n → ℝ)}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (hC_ne : C.Nonempty)
    {u v : MvPolynomial (Fin n) ℝ} (hu : IsConvexPoly u) (hv : IsConvexPoly v) :
    IsConnected (bicriteriaUnion C u v (Set.Icc 0 1)) := by
  obtain ⟨W, hW_def⟩ : ∃ W, W = bicriteriaUnion C u v (Set.Icc 0 1) := ⟨_, rfl⟩
  rw [← hW_def]
  have hslice_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (bicriteriaSlice C u v t).Nonempty := by
    intro t _
    obtain ⟨x, hxC, hmin⟩ :=
      hC_comp.exists_isMinOn hC_ne (continuous_polyEval (bicriteriaPoly u v t)).continuousOn
    exact ⟨x, hxC, hmin⟩
  have hslice_preconn : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPreconnected (bicriteriaSlice C u v t) := by
    intro t ht
    have hconv_pt : ConvexOn ℝ C (polyEval (bicriteriaPoly u v t)) :=
      (isConvexPoly_bicriteriaPoly hu hv ht).subset (subset_univ C) hC_conv
    exact (convex_argminSet hC_conv hconv_pt).isPreconnected
  have hW_ne : W.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hslice_ne 0 ⟨le_rfl, zero_le_one⟩
    rw [hW_def]
    exact ⟨x₀, mem_bicriteriaUnion_iff.mpr ⟨0, ⟨le_rfl, zero_le_one⟩, hx₀⟩⟩
  refine ⟨hW_ne, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro F₀ F₁ hF₀ hF₁ hW_sub hdisj
  have hW_not_both : ∀ x ∈ W, ¬ (x ∈ F₀ ∧ x ∈ F₁) := by
    intro x hxW ⟨hx0, hx1⟩
    have hmem : x ∈ W ∩ (F₀ ∩ F₁) := ⟨hxW, hx0, hx1⟩
    rw [hdisj] at hmem
    exact hmem
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : Set.Icc (0 : ℝ) 1 → Prop,
      ∀ t, P₀ t ↔ bicriteriaSlice C u v t.1 ⊆ F₀ := ⟨_, fun _ ↦ Iff.rfl⟩
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : Set.Icc (0 : ℝ) 1 → Prop,
      ∀ t, P₁ t ↔ bicriteriaSlice C u v t.1 ⊆ F₁ := ⟨_, fun _ ↦ Iff.rfl⟩
  let T₀ : Set (Set.Icc (0 : ℝ) 1) := {t | P₀ t}
  let T₁ : Set (Set.Icc (0 : ℝ) 1) := {t | P₁ t}
  have hcover : ∀ t : Set.Icc (0 : ℝ) 1, t ∈ T₀ ∨ t ∈ T₁ := by
    intro t
    change P₀ t ∨ P₁ t
    rw [hP₀, hP₁]
    have hsub_F : bicriteriaSlice C u v t.1 ⊆ F₀ ∪ F₁ := by
      intro x hx
      apply hW_sub
      rw [hW_def]
      exact mem_bicriteriaUnion_iff.mpr ⟨t.1, t.2, hx⟩
    have hdisj_F : bicriteriaSlice C u v t.1 ∩ (F₀ ∩ F₁) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x ⟨hx, hx0, hx1⟩
      have hwx : x ∈ W := hW_def ▸ mem_bicriteriaUnion_iff.mpr ⟨t.1, t.2, hx⟩
      exact hW_not_both x hwx ⟨hx0, hx1⟩
    exact isPreconnected_iff_subset_of_disjoint_closed.mp (hslice_preconn t.1 t.2)
      F₀ F₁ hF₀ hF₁ hsub_F hdisj_F
  have hdisj_T : Disjoint T₀ T₁ := by
    rw [Set.disjoint_left]
    intro t ht₀ ht₁
    change P₀ t at ht₀
    change P₁ t at ht₁
    rw [hP₀] at ht₀
    rw [hP₁] at ht₁
    obtain ⟨x, hx⟩ := hslice_ne t.1 t.2
    have hwx : x ∈ W := hW_def ▸ mem_bicriteriaUnion_iff.mpr ⟨t.1, t.2, hx⟩
    exact hW_not_both x hwx ⟨ht₀ hx, ht₁ hx⟩
  have hW_sub' : bicriteriaUnion C u v (Set.Icc 0 1) ⊆ F₀ ∪ F₁ := hW_def ▸ hW_sub
  have hW_not_both' : ∀ x ∈ bicriteriaUnion C u v (Set.Icc 0 1), ¬ (x ∈ F₀ ∧ x ∈ F₁) :=
    hW_def ▸ hW_not_both
  have hT₀_eq : T₀ = {t : Set.Icc (0 : ℝ) 1 | bicriteriaSlice C u v t.1 ⊆ F₀} := by
    ext t; exact hP₀ t
  have hT₁_eq : T₁ = {t : Set.Icc (0 : ℝ) 1 | bicriteriaSlice C u v t.1 ⊆ F₁} := by
    ext t; exact hP₁ t
  have hT₀_open : IsOpen T₀ := by
    rw [hT₀_eq]
    exact isOpen_bicriteriaSlice_subset_of_isClosed hC_comp hF₁ hW_sub' hW_not_both'
  have hT₁_open : IsOpen T₁ := by
    rw [hT₁_eq]
    exact isOpen_bicriteriaSlice_subset_of_isClosed hC_comp hF₀
      (fun x hx ↦ (hW_sub' hx).symm)
      (fun x hx ⟨h1, h0⟩ ↦ hW_not_both' x hx ⟨h0, h1⟩)
  have hT₀_compl : T₀ = T₁ᶜ := by
    ext t
    exact ⟨fun ht0 ht1 ↦ Set.disjoint_left.mp hdisj_T ht0 ht1,
      fun hnot1 ↦ (hcover t).resolve_right hnot1⟩
  have hT₁_compl : T₁ = T₀ᶜ := by
    ext t
    exact ⟨fun ht1 ht0 ↦ Set.disjoint_left.mp hdisj_T ht0 ht1,
      fun hnot0 ↦ (hcover t).resolve_left hnot0⟩
  have hT₀_closed : IsClosed T₀ := by
    rw [hT₀_compl]; exact hT₁_open.isClosed_compl
  have hT₁_closed : IsClosed T₁ := by
    rw [hT₁_compl]; exact hT₀_open.isClosed_compl
  have huniv_conn : IsPreconnected (Set.univ : Set (Set.Icc (0 : ℝ) 1)) :=
    (isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)).isPreconnected_univ
  have hdisj_univ : Disjoint (Set.univ : Set (Set.Icc (0 : ℝ) 1)) (T₀ ∩ T₁) :=
    Set.disjoint_left.mpr fun t _ ⟨ht0, ht1⟩ ↦ Set.disjoint_left.mp hdisj_T ht0 ht1
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp huniv_conn T₀ T₁ hT₀_closed hT₁_closed
      (fun t _ ↦ hcover t) (Set.disjoint_iff_inter_eq_empty.mp hdisj_univ) with hsub0 | hsub1
  · left
    intro x hx
    rw [hW_def] at hx
    obtain ⟨t, ht, hxsl⟩ := mem_bicriteriaUnion_iff.mp hx
    have ht0 : P₀ ⟨t, ht⟩ := hsub0 (mem_univ (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1))
    exact (hP₀ ⟨t, ht⟩).mp ht0 hxsl
  · right
    intro x hx
    rw [hW_def] at hx
    obtain ⟨t, ht, hxsl⟩ := mem_bicriteriaUnion_iff.mp hx
    have ht1 : P₁ ⟨t, ht⟩ := hsub1 (mem_univ (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1))
    exact (hP₁ ⟨t, ht⟩).mp ht1 hxsl

/-- **Proposition `\label{prop:nondeg}`**: Assume `D = {0}`. Then `W_{[0,1]}` is connected. -/
theorem prop_nondeg {g : Fin s → MvPolynomial (Fin n) ℝ}
    (hg : ∀ j, IsConvexPoly (g j)) (hK : (polyConstraintSet g).Nonempty)
    {u v : MvPolynomial (Fin n) ℝ} (hu : IsConvexPoly u) (hv : IsConvexPoly v)
    (hbdd_u : BddBelow (polyEval u '' polyConstraintSet g))
    (hbdd_v : BddBelow (polyEval v '' polyConstraintSet g))
    (hD : commonConstancyCone (polyConstraintSet g) u v = ⊥) :
    IsConnected (bicriteriaUnion (polyConstraintSet g) u v (Set.Icc 0 1)) := by
  let K := polyConstraintSet g
  obtain ⟨_, _, ⟨zStar, hzStar⟩, ⟨wStar, hwStar⟩⟩ :=
    lm_segment_nonempty hg hK hu hv hbdd_u hbdd_v
  let c : ℝ := max (polyEval u wStar) (polyEval v zStar)
  let Kc := bicriteriaSublevel K u v c
  have hKc_comp : IsCompact Kc := lm_Kc hg hu hv hbdd_u hbdd_v hD c
  have hKc_conv : Convex ℝ Kc := by
    have heq : Kc = K ∩ ({x | polyEval u x ≤ c} ∩ {x | polyEval v x ≤ c}) := by
      ext x
      simp only [Kc, mem_bicriteriaSublevel_iff, mem_inter_iff, mem_ofPred_eq]
    rw [heq]
    refine (convex_polyConstraintSet hg).inter (Convex.inter ?_ ?_)
    · simpa only [mem_univ, true_and] using hu.convex_le c
    · simpa only [mem_univ, true_and] using hv.convex_le c
  have hzW0 : zStar ∈ argminSet K (polyEval u) := by
    simpa only [bicriteriaSlice_zero] using hzStar.1
  have hwW1 : wStar ∈ argminSet K (polyEval v) := by
    simpa only [bicriteriaSlice_one] using hwStar.1
  have hzKc : zStar ∈ Kc :=
    ⟨hzW0.1, (hzW0.2 hwW1.1).trans (le_max_left _ _), le_max_right _ _⟩
  have hwKc : wStar ∈ Kc :=
    ⟨hwW1.1, le_max_left _ _, (hwW1.2 hzW0.1).trans (le_max_right _ _)⟩
  have hWtilde_conn : IsConnected (bicriteriaUnion Kc u v (Set.Icc 0 1)) :=
    isConnected_bicriteriaUnion_of_isCompact_of_convex hKc_comp hKc_conv ⟨zStar, hzKc⟩ hu hv
  have hslice_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      bicriteriaSlice Kc u v t ⊆ bicriteriaSlice K u v t := by
    intro t ht x hx
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · refine ⟨hx.1.1, fun y hyK ↦ ?_⟩
      have hxz := hx.2 hzKc
      have hzy : polyEval u zStar ≤ polyEval u y := hzW0.2 hyK
      simp only [mem_ofPred_eq, polyEval_bicriteriaPoly, sub_zero, one_mul, zero_mul,
        add_zero] at hxz ⊢
      exact hxz.trans hzy
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · refine ⟨hx.1.1, fun y hyK ↦ ?_⟩
        have hxw := hx.2 hwKc
        have hwy : polyEval v wStar ≤ polyEval v y := hwW1.2 hyK
        simp only [mem_ofPred_eq, polyEval_bicriteriaPoly, sub_self, zero_mul, one_mul,
          zero_add] at hxw ⊢
        exact hxw.trans hwy
      · obtain ⟨xt, hxt⟩ := thm_FW n hg hK (isConvexPoly_bicriteriaPoly hu hv ht)
          (by
            obtain ⟨Mu, hMu⟩ := hbdd_u
            obtain ⟨Mv, hMv⟩ := hbdd_v
            refine ⟨(1 - t) * Mu + t * Mv, ?_⟩
            rintro _ ⟨y, hyK, rfl⟩
            simp only [polyEval_bicriteriaPoly]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (hMu ⟨y, hyK, rfl⟩) (sub_nonneg.mpr ht.2))
              (mul_le_mul_of_nonneg_left (hMv ⟨y, hyK, rfl⟩) ht.1))
        have hbnd := lm_segment_bound hzStar hwStar ⟨ht0, ht1⟩ hxt
        have hxt_Kc : xt ∈ Kc :=
          ⟨hxt.1, hbnd.2.trans (le_max_left _ _), hbnd.1.trans (le_max_right _ _)⟩
        exact ⟨hx.1.1, fun y hyK ↦ (hx.2 hxt_Kc).trans (hxt.2 hyK)⟩
  have hopen_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      bicriteriaSlice K u v t ⊆ bicriteriaSlice Kc u v t := by
    intro t ht x hx
    have hbnd := lm_segment_bound hzStar hwStar ht hx
    refine ⟨⟨hx.1, hbnd.2.trans (le_max_left _ _), hbnd.1.trans (le_max_right _ _)⟩,
      fun y hyKc ↦ hx.2 hyKc.1⟩
  have hunion_eq : bicriteriaUnion K u v (Set.Icc 0 1) =
      (bicriteriaUnion Kc u v (Set.Icc 0 1) ∪ bicriteriaSlice K u v 0) ∪
        bicriteriaSlice K u v 1 := by
    ext x
    simp only [mem_bicriteriaUnion_iff, mem_union, mem_Icc]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, hx⟩
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · exact Or.inl (Or.inr hx)
      · rcases eq_or_lt_of_le ht1 with rfl | ht1'
        · exact Or.inr hx
        · exact Or.inl (Or.inl ⟨t, ⟨ht0, ht1⟩, hopen_eq t ⟨ht0', ht1'⟩ hx⟩)
    · rintro ((⟨t, ht, hx⟩ | hx0) | hx1)
      · exact ⟨t, ht, hslice_sub t ht hx⟩
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, hx0⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, hx1⟩
  have hW0_conn : IsConnected (bicriteriaSlice K u v 0) := by
    rw [bicriteriaSlice_zero]
    exact ⟨⟨zStar, hzW0⟩, (convex_argminSet (convex_polyConstraintSet hg)
      (hu.subset (subset_univ K) (convex_polyConstraintSet hg))).isPreconnected⟩
  have hW1_conn : IsConnected (bicriteriaSlice K u v 1) := by
    rw [bicriteriaSlice_one]
    exact ⟨⟨wStar, hwW1⟩, (convex_argminSet (convex_polyConstraintSet hg)
      (hv.subset (subset_univ K) (convex_polyConstraintSet hg))).isPreconnected⟩
  have hz_tilde : zStar ∈ bicriteriaUnion Kc u v (Set.Icc 0 1) := by
    refine mem_bicriteriaUnion_iff.mpr ⟨0, ⟨le_rfl, zero_le_one⟩, hzKc, fun y hyKc ↦ ?_⟩
    simpa using hzW0.2 hyKc.1
  have hw_tilde : wStar ∈ bicriteriaUnion Kc u v (Set.Icc 0 1) := by
    refine mem_bicriteriaUnion_iff.mpr ⟨1, ⟨zero_le_one, le_rfl⟩, hwKc, fun y hyKc ↦ ?_⟩
    simpa using hwW1.2 hyKc.1
  have h1 : IsConnected (bicriteriaUnion Kc u v (Set.Icc 0 1) ∪ bicriteriaSlice K u v 0) :=
    hWtilde_conn.union ⟨zStar, hz_tilde, by simpa only [bicriteriaSlice_zero] using hzW0⟩ hW0_conn
  rw [hunion_eq]
  exact h1.union ⟨wStar, Or.inl hw_tilde, by simpa only [bicriteriaSlice_one] using hwW1⟩ hW1_conn

end NondegenerateBicriteria

/-! ### Degenerate Reduction (`\label{prop:deg}`) and Induction (`\label{prop:bi}`) -/

section DegenerateAndInduction

variable {n s : ℕ}

/-- **Proposition `\label{prop:deg}` (`J^c ≠ ∅` case)**: When `d ∈ D \ {0}` and `J^c ≠ ∅`,
`W_{[0,1]}` is homeomorphic to `W'_{[0,1]} × [0, ∞)`. -/
theorem prop_deg_nonempty {g : Fin s → MvPolynomial (Fin n) ℝ}
    {u v : MvPolynomial (Fin n) ℝ} {d : Fin n → ℝ} (hd_ne : d ≠ 0)
    (hu_const : ∀ (x : Fin n → ℝ) (σ : ℝ), polyEval u (x + σ • d) = polyEval u x)
    (hv_const : ∀ (x : Fin n → ℝ) (σ : ℝ), polyEval v (x + σ • d) = polyEval v x)
    (sd : SplitData g d) (hne : sd.activeIdx.Nonempty) :
    let e := orthHyperplaneEquiv hd_ne
    let L : (Fin (n - 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (orthHyperplane d).subtype ∘ₗ e.symm.toLinearMap
    let eIdx : Fin sd.constIdx.card ≃ sd.constIdx := sd.constIdx.equivFin.symm
    let g' : Fin sd.constIdx.card → MvPolynomial (Fin (n - 1)) ℝ :=
      fun r ↦ restrictPoly L (g (eIdx r).1)
    Nonempty ((bicriteriaUnion (polyConstraintSet g) u v (Set.Icc 0 1)) ≃ₜ
      (bicriteriaUnion (polyConstraintSet g') (restrictPoly L u) (restrictPoly L v)
        (Set.Icc 0 1) ×ˢ Set.Ici (0 : ℝ))) := by
  intro e L eIdx g'
  let u' := restrictPoly L u
  let v' := restrictPoly L v
  let K := polyConstraintSet g
  let K' := polyConstraintSet g'
  let W := bicriteriaUnion K u v (Set.Icc 0 1)
  let W' := bicriteriaUnion K' u' v' (Set.Icc 0 1)
  have hpt_const : ∀ (t : ℝ) (x : Fin n → ℝ) (σ : ℝ),
      polyEval (bicriteriaPoly u v t) (x + σ • d) = polyEval (bicriteriaPoly u v t) x := by
    intro t x σ; simp [hu_const x σ, hv_const x σ]
  have hK'_mem : ∀ y : Fin (n - 1) → ℝ, y ∈ K' ↔ L y ∈ sd.sliceSet := by
    intro y
    rw [SplitData.sliceSet_def, SplitData.relaxedSet_def]
    simp only [K', mem_polyConstraintSet_iff, g', polyEval_restrictPoly,
      mem_inter_iff, mem_ofPred_eq, SetLike.mem_coe]
    refine ⟨fun hy ↦ ⟨fun j hj ↦ ?_, (e.symm y).2⟩, fun ⟨hz, _⟩ r ↦ hz (eIdx r).1 (eIdx r).2⟩
    simpa [L, eIdx.apply_symm_apply] using hy (eIdx.symm ⟨j, hj⟩)
  have hslice_iff : ∀ (t : ℝ) (y : Fin (n - 1) → ℝ),
      y ∈ bicriteriaSlice K' u' v' t ↔ L y ∈ bicriteriaSlice sd.relaxedSet u v t := by
    intro t y
    simp only [mem_bicriteriaSlice_iff, hK'_mem, u', v', polyEval_bicriteriaPoly,
      polyEval_restrictPoly, IsMinOn, IsMinFilter, Filter.eventually_principal]
    refine ⟨fun ⟨hyK', hmin⟩ ↦ ⟨hyK'.1, fun x hxJ ↦ ?_⟩,
      fun ⟨hyK', hmin⟩ ↦ ⟨⟨hyK', (e.symm y).2⟩, fun w hwK' ↦ hmin (L w) hwK'.1⟩⟩
    have hproj := (sd.mem_relaxedSet_iff_orthProj_mem hd_ne x).mp hxJ
    let w : Fin (n - 1) → ℝ := e ⟨orthProj d x, hproj.2⟩
    have hLw : L w = orthProj d x := by simp [w, L]
    have hmin_w := hmin w (by rwa [hLw])
    have hx_eq : x = L w + dirCoord d x • d := by
      rw [hLw]; exact (orthProj_add_dirCoord_smul d x).symm
    rw [hx_eq, hu_const (L w) (dirCoord d x), hv_const (L w) (dirCoord d x)]
    exact hmin_w
  have hto_mem : ∀ x : W,
      (e ⟨orthProj d x.1, orthProj_mem_orthHyperplane hd_ne x.1⟩,
        dirCoord d x.1 - sd.threshold hne (orthProj d x.1)) ∈ W' ×ˢ Set.Ici (0 : ℝ) := by
    intro x
    refine Set.mk_mem_prod ?_ ?_
    · obtain ⟨t, ht, hxt⟩ := mem_bicriteriaUnion_iff.mp x.2
      rw [mem_bicriteriaUnion_iff]
      refine ⟨t, ht, (hslice_iff t _).mpr ?_⟩
      have hL : L (e ⟨orthProj d x.1, orthProj_mem_orthHyperplane hd_ne x.1⟩) = orthProj d x.1 := by
        simp [L]
      rw [hL]
      have hxtJ : x.1 ∈ bicriteriaSlice sd.relaxedSet u v t := by
        rw [bicriteriaSlice_def, sd.argminSet_eq_argminSet_relaxedSet_inter (hpt_const t)] at hxt
        exact hxt.1
      refine ⟨((sd.mem_relaxedSet_iff_orthProj_mem hd_ne x.1).mp hxtJ.1).1, fun z hzJ ↦ ?_⟩
      have hx_eq : x.1 = orthProj d x.1 + dirCoord d x.1 • d :=
        (orthProj_add_dirCoord_smul d x.1).symm
      have hmin := hxtJ.2 hzJ
      rw [hx_eq, hpt_const t] at hmin
      exact hmin
    · obtain ⟨t, ht, hxt⟩ := mem_bicriteriaUnion_iff.mp x.2
      rw [Set.mem_Ici, sub_nonneg, ← sd.add_smul_mem_polyConstraintSet_iff hne
        ((sd.mem_relaxedSet_iff_orthProj_mem hd_ne x.1).mp (sd.subset_relaxedSet hxt.1)).1]
      rw [orthProj_add_dirCoord_smul d x.1]
      exact hxt.1
  have hinv_mem : ∀ p : W' ×ˢ Set.Ici (0 : ℝ),
      L p.1.1 + (sd.threshold hne (L p.1.1) + p.1.2) • d ∈ W := by
    intro p
    obtain ⟨t, ht, hpy⟩ := mem_bicriteriaUnion_iff.mp p.2.1
    have hp_rho : 0 ≤ p.1.2 := p.2.2
    have hLyJ : L p.1.1 ∈ sd.sliceSet := (hK'_mem p.1.1).mp hpy.1
    have hmemK : L p.1.1 + (sd.threshold hne (L p.1.1) + p.1.2) • d ∈ K :=
      (sd.add_smul_mem_polyConstraintSet_iff hne hLyJ.1 _).mpr (by linarith)
    have hLy_slice : L p.1.1 ∈ bicriteriaSlice sd.relaxedSet u v t := (hslice_iff t p.1.1).mp hpy
    rw [mem_bicriteriaUnion_iff]
    refine ⟨t, ht, hmemK, fun z hzK ↦ ?_⟩
    rw [hpt_const t]
    exact hLy_slice.2 (sd.subset_relaxedSet hzK)
  refine ⟨{
    toFun := fun x ↦
      ⟨(e ⟨orthProj d x.1, orthProj_mem_orthHyperplane hd_ne x.1⟩,
        dirCoord d x.1 - sd.threshold hne (orthProj d x.1)), hto_mem x⟩
    invFun := fun p ↦
      ⟨L p.1.1 + (sd.threshold hne (L p.1.1) + p.1.2) • d, hinv_mem p⟩
    left_inv := fun x ↦ by
      apply Subtype.ext
      have hL : L (e ⟨orthProj d x.1, orthProj_mem_orthHyperplane hd_ne x.1⟩) = orthProj d x.1 := by
        simp [L]
      dsimp only
      rw [hL, add_sub_cancel]
      exact orthProj_add_dirCoord_smul d x.1
    right_inv := fun p ↦ by
      apply Subtype.ext
      apply Prod.ext
      · have hproj : orthProj d (L p.1.1 + (sd.threshold hne (L p.1.1) + p.1.2) • d) = L p.1.1 := by
          rw [orthProj_add_smul hd_ne]
          exact orthProj_eq_self (e.symm p.1.1).2
        apply e.symm.injective
        apply Subtype.ext
        simpa [L] using hproj
      · have hproj : orthProj d (L p.1.1 + (sd.threshold hne (L p.1.1) + p.1.2) • d) = L p.1.1 := by
          rw [orthProj_add_smul hd_ne]
          exact orthProj_eq_self (e.symm p.1.1).2
        have hzero : dirCoord d (L p.1.1) = 0 := dirCoord_eq_zero (e.symm p.1.1).2
        dsimp only
        rw [dirCoord_add_smul hd_ne, hproj, hzero]
        ring
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact (orthHyperplaneHomeomorph hd_ne).continuous.comp
          (Continuous.subtype_mk ((continuous_orthProj d).comp continuous_subtype_val) _)
      · exact ((continuous_dirCoord d).comp continuous_subtype_val).sub
          ((sd.continuous_threshold hne).comp ((continuous_orthProj d).comp continuous_subtype_val))
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      have hL_cont : Continuous L := L.continuous_of_finiteDimensional
      have h1 : Continuous (fun p : W' ×ˢ Set.Ici (0 : ℝ) ↦ L p.1.1) :=
        hL_cont.comp (continuous_fst.comp continuous_subtype_val)
      have h2 : Continuous (fun p : W' ×ˢ Set.Ici (0 : ℝ) ↦
          sd.threshold hne (L p.1.1) + p.1.2) :=
        ((sd.continuous_threshold hne).comp h1).add (continuous_snd.comp continuous_subtype_val)
      exact h1.add (h2.smul continuous_const)
  }⟩

/-- **Proposition `\label{prop:deg}` (`J^c = ∅` case)**: When `d ∈ D \ {0}` and `J^c = ∅`,
`W_{[0,1]}` is homeomorphic to `W'_{[0,1]} × ℝ`. -/
theorem prop_deg_empty {g : Fin s → MvPolynomial (Fin n) ℝ}
    {u v : MvPolynomial (Fin n) ℝ} {d : Fin n → ℝ} (hd_ne : d ≠ 0)
    (hu_const : ∀ (x : Fin n → ℝ) (σ : ℝ), polyEval u (x + σ • d) = polyEval u x)
    (hv_const : ∀ (x : Fin n → ℝ) (σ : ℝ), polyEval v (x + σ • d) = polyEval v x)
    (sd : SplitData g d) (hempty : sd.activeIdx = ∅) :
    let e := orthHyperplaneEquiv hd_ne
    let L : (Fin (n - 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (orthHyperplane d).subtype ∘ₗ e.symm.toLinearMap
    let eIdx : Fin sd.constIdx.card ≃ sd.constIdx := sd.constIdx.equivFin.symm
    let g' : Fin sd.constIdx.card → MvPolynomial (Fin (n - 1)) ℝ :=
      fun r ↦ restrictPoly L (g (eIdx r).1)
    Nonempty ((bicriteriaUnion (polyConstraintSet g) u v (Set.Icc 0 1)) ≃ₜ
      (bicriteriaUnion (polyConstraintSet g') (restrictPoly L u) (restrictPoly L v)
        (Set.Icc 0 1) ×ˢ (Set.univ : Set ℝ))) := by
  intro e L eIdx g'
  let u' := restrictPoly L u
  let v' := restrictPoly L v
  let K := polyConstraintSet g
  let K' := polyConstraintSet g'
  let W := bicriteriaUnion K u v (Set.Icc 0 1)
  let W' := bicriteriaUnion K' u' v' (Set.Icc 0 1)
  have hK_eq_KJ : K = sd.relaxedSet :=
    sd.polyConstraintSet_eq_relaxedSet_of_activeIdx_eq_empty hempty
  have hpt_const : ∀ (t : ℝ) (x : Fin n → ℝ) (σ : ℝ),
      polyEval (bicriteriaPoly u v t) (x + σ • d) = polyEval (bicriteriaPoly u v t) x := by
    intro t x σ; simp [hu_const x σ, hv_const x σ]
  have hK'_mem : ∀ y : Fin (n - 1) → ℝ, y ∈ K' ↔ L y ∈ sd.sliceSet := by
    intro y
    rw [SplitData.sliceSet_def, SplitData.relaxedSet_def]
    simp only [K', mem_polyConstraintSet_iff, g', polyEval_restrictPoly,
      mem_inter_iff, mem_ofPred_eq, SetLike.mem_coe]
    refine ⟨fun hy ↦ ⟨fun j hj ↦ ?_, (e.symm y).2⟩, fun ⟨hz, _⟩ r ↦ hz (eIdx r).1 (eIdx r).2⟩
    simpa [L, eIdx.apply_symm_apply] using hy (eIdx.symm ⟨j, hj⟩)
  have hslice_iff : ∀ (t : ℝ) (y : Fin (n - 1) → ℝ),
      y ∈ bicriteriaSlice K' u' v' t ↔ L y ∈ bicriteriaSlice sd.relaxedSet u v t := by
    intro t y
    simp only [mem_bicriteriaSlice_iff, hK'_mem, u', v', polyEval_bicriteriaPoly,
      polyEval_restrictPoly, IsMinOn, IsMinFilter, Filter.eventually_principal]
    refine ⟨fun ⟨hyK', hmin⟩ ↦ ⟨hyK'.1, fun x hxJ ↦ ?_⟩,
      fun ⟨hyK', hmin⟩ ↦ ⟨⟨hyK', (e.symm y).2⟩, fun w hwK' ↦ hmin (L w) hwK'.1⟩⟩
    have hproj := (sd.mem_relaxedSet_iff_orthProj_mem hd_ne x).mp hxJ
    let w : Fin (n - 1) → ℝ := e ⟨orthProj d x, hproj.2⟩
    have hLw : L w = orthProj d x := by simp [w, L]
    have hmin_w := hmin w (by rwa [hLw])
    have hx_eq : x = L w + dirCoord d x • d := by
      rw [hLw]; exact (orthProj_add_dirCoord_smul d x).symm
    rw [hx_eq, hu_const (L w) (dirCoord d x), hv_const (L w) (dirCoord d x)]
    exact hmin_w
  have hto_mem : ∀ x : W,
      (e ⟨orthProj d x.1, orthProj_mem_orthHyperplane hd_ne x.1⟩, dirCoord d x.1) ∈
        W' ×ˢ (Set.univ : Set ℝ) := by
    intro x
    refine Set.mk_mem_prod ?_ (Set.mem_univ _)
    obtain ⟨t, ht, hxt⟩ := mem_bicriteriaUnion_iff.mp x.2
    rw [mem_bicriteriaUnion_iff]
    refine ⟨t, ht, (hslice_iff t _).mpr ?_⟩
    have hL : L (e ⟨orthProj d x.1, orthProj_mem_orthHyperplane hd_ne x.1⟩) = orthProj d x.1 := by
      simp [L]
    rw [hL]
    have hxtJ : x.1 ∈ bicriteriaSlice sd.relaxedSet u v t := by rwa [← hK_eq_KJ]
    refine ⟨((sd.mem_relaxedSet_iff_orthProj_mem hd_ne x.1).mp hxtJ.1).1, fun z hzJ ↦ ?_⟩
    have hx_eq : x.1 = orthProj d x.1 + dirCoord d x.1 • d :=
      (orthProj_add_dirCoord_smul d x.1).symm
    have hmin := hxtJ.2 hzJ
    rw [hx_eq, hpt_const t] at hmin
    exact hmin
  have hinv_mem : ∀ p : W' ×ˢ (Set.univ : Set ℝ), L p.1.1 + p.1.2 • d ∈ W := by
    intro p
    obtain ⟨t, ht, hpy⟩ := mem_bicriteriaUnion_iff.mp p.2.1
    have hLyJ : L p.1.1 ∈ sd.sliceSet := (hK'_mem p.1.1).mp hpy.1
    have hmemK : L p.1.1 + p.1.2 • d ∈ K := by
      rw [hK_eq_KJ, sd.mem_relaxedSet_add_smul_iff]
      exact hLyJ.1
    have hLy_slice : L p.1.1 ∈ bicriteriaSlice sd.relaxedSet u v t := (hslice_iff t p.1.1).mp hpy
    rw [mem_bicriteriaUnion_iff]
    refine ⟨t, ht, hmemK, fun z hzK ↦ ?_⟩
    rw [hpt_const t]
    exact hLy_slice.2 (hK_eq_KJ ▸ hzK)
  refine ⟨{
    toFun := fun x ↦
      ⟨(e ⟨orthProj d x.1, orthProj_mem_orthHyperplane hd_ne x.1⟩, dirCoord d x.1), hto_mem x⟩
    invFun := fun p ↦ ⟨L p.1.1 + p.1.2 • d, hinv_mem p⟩
    left_inv := fun x ↦ by
      apply Subtype.ext
      have hL : L (e ⟨orthProj d x.1, orthProj_mem_orthHyperplane hd_ne x.1⟩) = orthProj d x.1 := by
        simp [L]
      dsimp only
      rw [hL]
      exact orthProj_add_dirCoord_smul d x.1
    right_inv := fun p ↦ by
      apply Subtype.ext
      apply Prod.ext
      · have hproj : orthProj d (L p.1.1 + p.1.2 • d) = L p.1.1 := by
          rw [orthProj_add_smul hd_ne]
          exact orthProj_eq_self (e.symm p.1.1).2
        apply e.symm.injective
        apply Subtype.ext
        simpa [L] using hproj
      · have hzero : dirCoord d (L p.1.1) = 0 := dirCoord_eq_zero (e.symm p.1.1).2
        dsimp only
        rw [dirCoord_add_smul hd_ne, hzero, zero_add]
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact (orthHyperplaneHomeomorph hd_ne).continuous.comp
          (Continuous.subtype_mk ((continuous_orthProj d).comp continuous_subtype_val) _)
      · exact (continuous_dirCoord d).comp continuous_subtype_val
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      have hL_cont : Continuous L := L.continuous_of_finiteDimensional
      exact (hL_cont.comp (continuous_fst.comp continuous_subtype_val)).add
        ((continuous_snd.comp continuous_subtype_val).smul continuous_const)
  }⟩

/-- **Proposition `\label{prop:bi}`**: Let `u, v` be convex polynomials bounded from below on a
nonempty convex polynomial constraint set `K`. Then `W_{[0,1]}` is connected. -/
theorem prop_bi : ∀ (n : ℕ) {s : ℕ} {g : Fin s → MvPolynomial (Fin n) ℝ}
    (_hg : ∀ j, IsConvexPoly (g j)) (_hK : (polyConstraintSet g).Nonempty)
    {u v : MvPolynomial (Fin n) ℝ} (_hu : IsConvexPoly u) (_hv : IsConvexPoly v)
    (_hbdd_u : BddBelow (polyEval u '' polyConstraintSet g))
    (_hbdd_v : BddBelow (polyEval v '' polyConstraintSet g)),
    IsConnected (bicriteriaUnion (polyConstraintSet g) u v (Set.Icc 0 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s g hg hK u v hu hv hbdd_u hbdd_v
    by_cases hD : commonConstancyCone (polyConstraintSet g) u v = ⊥
    · exact prop_nondeg hg hK hu hv hbdd_u hbdd_v hD
    · have hex : ∃ d : Fin n → ℝ, d ≠ 0 ∧ d ∈ commonConstancyCone (polyConstraintSet g) u v := by
        by_contra hall
        push Not at hall
        apply hD
        rw [eq_bot_iff]
        intro d hd
        by_cases hd0 : d = 0
        · exact hd0
        · exact False.elim (hall d hd0 hd)
      obtain ⟨d, hd_ne, hd_mem⟩ := hex
      rw [mem_commonConstancyCone_iff] at hd_mem
      obtain ⟨hdK, hu_const, hv_const⟩ := hd_mem
      have hn1 : 1 ≤ n := (finrank_orthHyperplane hd_ne).1
      let sd := mkSplitData hg hK hdK
      let e := orthHyperplaneEquiv hd_ne
      let L : (Fin (n - 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
        (orthHyperplane d).subtype ∘ₗ e.symm.toLinearMap
      let eIdx : Fin sd.constIdx.card ≃ sd.constIdx := sd.constIdx.equivFin.symm
      let g' : Fin sd.constIdx.card → MvPolynomial (Fin (n - 1)) ℝ :=
        fun r ↦ restrictPoly L (g (eIdx r).1)
      let u' := restrictPoly L u
      let v' := restrictPoly L v
      have hg' : ∀ r, IsConvexPoly (g' r) := fun r ↦ (hg (eIdx r).1).restrictPoly L
      have hu' : IsConvexPoly u' := hu.restrictPoly L
      have hv' : IsConvexPoly v' := hv.restrictPoly L
      have hK'_eq : polyConstraintSet g' = e '' (Subtype.val ⁻¹' sd.sliceSet) := by
        ext y
        rw [SplitData.sliceSet_def, SplitData.relaxedSet_def]
        simp only [mem_polyConstraintSet_iff, g', polyEval_restrictPoly, mem_image, mem_preimage,
          mem_inter_iff, mem_ofPred_eq, SetLike.mem_coe]
        constructor
        · intro hy
          refine ⟨e.symm y, ⟨fun j hj ↦ ?_, (e.symm y).2⟩, e.apply_symm_apply y⟩
          simpa [L, eIdx.apply_symm_apply] using hy (eIdx.symm ⟨j, hj⟩)
        · rintro ⟨z, ⟨hz1, _⟩, rfl⟩ r
          simpa [L, e.symm_apply_apply] using hz1 (eIdx r).1 (eIdx r).2
      have hK'_ne : (polyConstraintSet g').Nonempty := by
        obtain ⟨z₀, hz₀⟩ := sd.sliceSet_nonempty hd_ne hK
        rw [hK'_eq]
        exact ⟨e ⟨z₀, hz₀.2⟩, ⟨z₀, hz₀.2⟩, hz₀, rfl⟩
      have hbdd_u' : BddBelow (polyEval u' '' polyConstraintSet g') := by
        obtain ⟨M, hM⟩ := (sd.bddBelow_relaxedSet_iff hu_const).mpr hbdd_u
        refine ⟨M, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        rw [hK'_eq] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        simpa [u', L, e.symm_apply_apply] using hM ⟨z.1, hz.1, rfl⟩
      have hbdd_v' : BddBelow (polyEval v' '' polyConstraintSet g') := by
        obtain ⟨M, hM⟩ := (sd.bddBelow_relaxedSet_iff hv_const).mpr hbdd_v
        refine ⟨M, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        rw [hK'_eq] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        simpa [v', L, e.symm_apply_apply] using hM ⟨z.1, hz.1, rfl⟩
      have hW'_conn : IsConnected (bicriteriaUnion (polyConstraintSet g') u' v' (Set.Icc 0 1)) :=
        ih (n - 1) (by omega) hg' hK'_ne hu' hv' hbdd_u' hbdd_v'
      by_cases hact : sd.activeIdx.Nonempty
      · obtain ⟨φ⟩ := prop_deg_nonempty hd_ne hu_const hv_const sd hact
        have hprod := isConnected_prod_Ici_iff.mpr hW'_conn
        rw [isConnected_iff_connectedSpace] at hprod ⊢
        exact (homeomorph_isConnected_iff φ).mpr hprod
      · rw [Finset.not_nonempty_iff_eq_empty] at hact
        obtain ⟨φ⟩ := prop_deg_empty hd_ne hu_const hv_const sd hact
        have hprod := isConnected_prod_univ_real_iff.mpr hW'_conn
        rw [isConnected_iff_connectedSpace] at hprod ⊢
        exact (homeomorph_isConnected_iff φ).mpr hprod

end DegenerateAndInduction

end Papers.arxiv_2610_01029
