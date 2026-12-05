module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Souza, Wagner da Rocha, Carlile
   Lavor, "A Rank-Count Theory for the Combinatorial Discretizable Distance Geometry Problem",
   arXiv:2607.27213, https://arxiv.org/abs/2607.27213. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27213.Defs
public import Papers.arxiv_2607_27213.GeneratorsAndViolations
public import Papers.arxiv_2607_27213.Lateration
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Papers.arxiv_2607_27213.AnalyticLateration
import Papers.arxiv_2607_27213.AnalyticZeroNull
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.WithLp
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Basic

/-!
# Block Admissibility, Zero-Violation Preservation, and the Rank-Count Theorem

This module formalizes the remaining definitions and main theorems of Section 6 (`results.tex`)
from Souza, da Rocha, and Lavor (`arXiv:2607.27213`):

- `Papers.arxiv_2607_27213.block_admissibility`: Lemma .
- `Papers.arxiv_2607_27213.zero_violation_preservation`: Lemma .
- `Papers.arxiv_2607_27213.IsMirrorSeparated`: Definition .
- `Papers.arxiv_2607_27213.mirrorDiscrepancy`,
  `Papers.arxiv_2607_27213.analyticOnNhd_mirrorDiscrepancy`,
  `Papers.arxiv_2607_27213.mirrorSeparation_failureSet_subset_iUnion`,
  `Papers.arxiv_2607_27213.measure_mirrorSeparation_failureSet_eq_zero`,
  `Papers.arxiv_2607_27213.measure_mirrorSeparation_failureSet_eq_zero_of_isOpen`,
  `Papers.arxiv_2607_27213.measure_mirrorSeparation_failureSet_eq_zero_linear`:
  Remark .
- `Papers.arxiv_2607_27213.constrainedSolutionSet_eq_coset`,
  `Papers.arxiv_2607_27213.rank_count_theorem`: Theorem .

## Source correspondence

- `results.tex` Section 6: Lemmas ,
  , Definition ,
  Remark , and Theorem .
-/

public section

namespace Papers.arxiv_2607_27213

/-! ### Block admissibility -/

private def maskIndicator {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (S : Finset (Fin n)) :
    ↥(constrainedBranches K G U) → ZMod 2 :=
  fun q ↦ if q.1 ∈ S then 1 else 0

private lemma maskIndicator_apply {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (S : Finset (Fin n)) (q : ↥(constrainedBranches K G U)) :
    maskIndicator S q = if q.1 ∈ S then 1 else 0 :=
  rfl

private lemma pred_not_mem_block_of_not_mem {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    {C S : Finset (Fin n)} (hC : C ∈ predecessorCliques K G U)
    (hS_ge : ∀ q ∈ S, (generatorRoots K G U C).min' (generatorRoots_nonempty hC) ≤ q)
    (hcompat : IsMirrorCompatible K G U S C)
    {i u : Fin n} (hiL : i ∈ relevantVertices K G U) (hiS : i ∉ S) (hu : u ∈ U i) :
    u ∉ S := by
  intro huS
  let r := (generatorRoots K G U C).min' (generatorRoots_nonempty hC)
  have hr_mem : r ∈ generatorRoots K G U C := Finset.min'_mem _ _
  have hUr : U r = C := (mem_generatorRoots.mp hr_mem).2
  by_cases hiC : i ∈ C
  · have hir : i < r := mem_pred_lt hU (hUr ▸ hiC)
    have hui : u < i := mem_pred_lt hU hu
    have hur : r ≤ u := hS_ge u huS
    exact not_le_of_gt (hui.trans hir) hur
  · have he : s(u, i) ∈ activeEdges K G U := discretization_edge_mem_activeEdges hU hiL hu
    have hui : u ≠ i := ne_of_lt (mem_pred_lt hU hu)
    have hpair : s(u, i).toFinset = {u, i} := by
      ext z
      simp [Sym2.mem_toFinset]
    have hinter : s(u, i).toFinset ∩ S = {u} := by
      ext z
      simp only [hpair, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · rfl
        · exact absurd hz hiS
      · rintro rfl
        exact ⟨Or.inl rfl, huS⟩
    have hsdiff : s(u, i).toFinset \ S = {i} := by
      ext z
      simp only [hpair, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · exact absurd huS hz
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hiS⟩
    have hcross : (s(u, i).toFinset ∩ S).card = 1 := by
      rw [hinter, Finset.card_singleton]
    have hsub := hcompat.sdiff_subset he hcross
    rw [hsdiff, Finset.singleton_subset_iff] at hsub
    exact hiC hsub

private lemma pred_mem_or_mem_clique {K n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    {C S : Finset (Fin n)} (hcompat : IsMirrorCompatible K G U S C)
    {i u : Fin n} (hiL : i ∈ relevantVertices K G U) (hiS : i ∈ S) (hu : u ∈ U i) :
    u ∈ S ∨ u ∈ C := by
  by_cases huS : u ∈ S
  · exact Or.inl huS
  · refine Or.inr ?_
    have he : s(u, i) ∈ activeEdges K G U := discretization_edge_mem_activeEdges hU hiL hu
    have hpair : s(u, i).toFinset = {u, i} := by
      ext z
      simp [Sym2.mem_toFinset]
    have hinter : s(u, i).toFinset ∩ S = {i} := by
      ext z
      simp only [hpair, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · exact absurd hz huS
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hiS⟩
    have hsdiff : s(u, i).toFinset \ S = {u} := by
      ext z
      simp only [hpair, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · rfl
        · exact absurd hiS hz
      · rintro rfl
        exact ⟨Or.inl rfl, huS⟩
    have hcross : (s(u, i).toFinset ∩ S).card = 1 := by
      rw [hinter, Finset.card_singleton]
    have hsub := hcompat.sdiff_subset he hcross
    rw [hsdiff, Finset.singleton_subset_iff] at hsub
    exact hsub

/-- Block admissibility: given a mirror-compatible block
`(S, C)` with `S ⊆ B_c ∩ {r(C), ..., n}` and `Disjoint S C`, reflecting the vertices in `S`
across the affine hull `H_C = aff {x_c(s) : c ∈ C}` yields the active-subsystem coordinates of
the shifted branch code `s_c + 1_S` and preserves all active edge lengths in `F`. -/
theorem block_admissibility {K n : ℕ} (hK : 1 ≤ K) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    {x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K)} {d : Sym2 (Fin n) → ℝ}
    (hnd : IsNondegenerateParams hK hU x₀ d)
    {C : Finset (Fin n)} (hC : C ∈ predecessorCliques K G U)
    {S : Finset (Fin n)} (hS_sub : S ⊆ constrainedBranches K G U)
    (hS_ge : ∀ q ∈ S, (generatorRoots K G U C).min' (generatorRoots_nonempty hC) ≤ q)
    (hS_disj : Disjoint S C) (hcompat : IsMirrorCompatible K G U S C)
    (s : ↥(branchVertices K n) → ZMod 2) :
    let rC := (generatorRoots K G U C).min' (generatorRoots_nonempty hC)
    let hrC : K ≤ rC.val := (mem_constrainedBranches.mp
      (generatorRoots_subset_constrainedBranches K G U C (Finset.min'_mem _ _))).2
    let pC : Fin K → EuclideanSpace ℝ (Fin K) :=
      fun j ↦ branchEmbedding hK hU x₀ d s (predEnum hU hrC j)
    let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K)) := affineSpan ℝ (Set.range pC)
    let RC := @EuclideanGeometry.reflection ℝ (EuclideanSpace ℝ (Fin K))
      (EuclideanSpace ℝ (Fin K)) _ _ _ _ _ H
      ⟨⟨pC ⟨0, hK⟩, subset_affineSpan ℝ _ (Set.mem_range_self _)⟩⟩ inferInstance
    let s' := s + extendZero K G U (fun q ↦ if q.1 ∈ S then (1 : ZMod 2) else 0)
    (∀ i ∈ relevantVertices K G U,
      branchEmbedding hK hU x₀ d s' i =
        if i ∈ S then RC (branchEmbedding hK hU x₀ d s i) else branchEmbedding hK hU x₀ d s i) ∧
    (∀ e ∈ activeEdges K G U, ∀ a b, e = s(a, b) →
      dist (branchEmbedding hK hU x₀ d s' a) (branchEmbedding hK hU x₀ d s' b) =
        dist (branchEmbedding hK hU x₀ d s a) (branchEmbedding hK hU x₀ d s b)) := by
  intro rC hrC pC H RC s'
  let instH : Nonempty H := ⟨⟨pC ⟨0, hK⟩, subset_affineSpan ℝ _ (Set.mem_range_self _)⟩⟩
  have hHC_range : Set.range pC =
      (fun c : Fin n ↦ branchEmbedding hK hU x₀ d s c) '' (C : Set (Fin n)) := by
    have hUr : U rC = C := (mem_generatorRoots.mp (Finset.min'_mem _ _)).2
    rw [Set.range_comp' (fun c ↦ branchEmbedding hK hU x₀ d s c) (predEnum hU hrC),
      range_predEnum hU hrC, hUr]
  have hC_mem_H : ∀ c ∈ C, branchEmbedding hK hU x₀ d s c ∈ H := by
    intro c hc
    have hmem : branchEmbedding hK hU x₀ d s c ∈ Set.range pC := by
      rw [hHC_range]
      exact ⟨c, hc, rfl⟩
    exact subset_affineSpan ℝ _ hmem
  have hRC_fix_C : ∀ c ∈ C, RC (branchEmbedding hK hU x₀ d s c) =
      branchEmbedding hK hU x₀ d s c := by
    intro c hc
    exact (EuclideanGeometry.reflection_eq_self_iff _).mpr (hC_mem_H c hc)
  have hfinH : Module.finrank ℝ H.direction = K - 1 :=
    (branchEmbedding_pred_affineIndependent hnd s hrC).2
  have hdet_RC : LinearMap.det RC.linear.toLinearMap = -1 :=
    det_reflection_hyperplane hK H hfinH
  have hcoords : ∀ i ∈ relevantVertices K G U,
      branchEmbedding hK hU x₀ d s' i =
        if i ∈ S then RC (branchEmbedding hK hU x₀ d s i)
        else branchEmbedding hK hU x₀ d s i := by
    intro i hiL
    suffices hstrong : ∀ m (hm : m < n) (i : Fin n), i.val = m → i ∈ relevantVertices K G U →
        branchEmbedding hK hU x₀ d s' i =
          if i ∈ S then RC (branchEmbedding hK hU x₀ d s i)
          else branchEmbedding hK hU x₀ d s i from
      hstrong i.val i.isLt i rfl hiL
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm i hival hiL'
      by_cases hiK : i.val < K
      · have hiS : i ∉ S := fun hiS ↦
          not_lt_of_ge (mem_constrainedBranches.mp (hS_sub hiS)).2 hiK
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hiS),
          branchEmbedding_seed hK hU x₀ d s' hiK,
          branchEmbedding_seed hK hU x₀ d s hiK]
      · have hi : K ≤ i.val := Nat.le_of_not_lt hiK
        have hiBc : i ∈ constrainedBranches K G U := mem_constrainedBranches.mpr ⟨hiL', hi⟩
        have hs'_succ := branchEmbedding_succ hK hU x₀ d s' hi
        have hs_succ := branchEmbedding_succ hK hU x₀ d s hi
        by_cases hiS : i ∈ S
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hiS h), hs'_succ, hs_succ]
          have hp_eq : (fun j ↦ branchEmbedding hK hU x₀ d s' (predEnum hU hi j)) =
              RC ∘ (fun j ↦ branchEmbedding hK hU x₀ d s (predEnum hU hi j)) := by
            funext j
            let u := predEnum hU hi j
            have hu_mem : u ∈ U i := predEnum_mem hU hi j
            have hu_lt : u.val < m := hival ▸ predEnum_lt hU hi j
            have huL : u ∈ relevantVertices K G U := relevantVertices_backward_closed hU hiL' hu_mem
            have hIH := ih u.val hu_lt u.isLt u rfl huL
            rw [Function.comp_apply, hIH]
            rcases pred_mem_or_mem_clique hU hcompat hiL' hiS hu_mem with huS | huC
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd huS h)]
            · rw [ite_eq_right_iff.mpr fun huS' ↦
                absurd huS' (Finset.disjoint_right.mp hS_disj huC)]
              exact (hRC_fix_C u huC).symm
          have hs'_bit : s' ⟨i, mem_branchVertices.mpr hi⟩ =
              s ⟨i, mem_branchVertices.mpr hi⟩ + 1 := by
            change s ⟨i, mem_branchVertices.mpr hi⟩ +
                extendZero K G U (fun q ↦ if q.1 ∈ S then (1 : ZMod 2) else 0)
                  ⟨i, mem_branchVertices.mpr hi⟩ =
              s ⟨i, mem_branchVertices.mpr hi⟩ + 1
            rw [extendZero_apply_of_mem _ hiBc]
            simp [hiS]
          rw [hp_eq, hs'_bit]
          rcases (isNondegenerateParams_def hK hU x₀ d).mp hnd s i hi with ⟨a, b, hab, hsph⟩
          obtain ⟨hp_ind, ha_not, _, _⟩ := affineIndependent_of_two_mem_sphereInter hK hab hsph
          have ha_mem : a ∈ sphereInter
              (fun j ↦ branchEmbedding hK hU x₀ d s (predEnum hU hi j))
              (fun j ↦ d s(predEnum hU hi j, i)) := by
            rw [hsph]
            exact Set.mem_insert a {b}
          exact laterate_affineIsometry_neg hK hp_ind ⟨a, ha_not, ha_mem⟩ RC hdet_RC _
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hiS), hs'_succ, hs_succ]
          have hp_eq : (fun j ↦ branchEmbedding hK hU x₀ d s' (predEnum hU hi j)) =
              fun j ↦ branchEmbedding hK hU x₀ d s (predEnum hU hi j) := by
            funext j
            let u := predEnum hU hi j
            have hu_mem : u ∈ U i := predEnum_mem hU hi j
            have hu_lt : u.val < m := hival ▸ predEnum_lt hU hi j
            have huL : u ∈ relevantVertices K G U := relevantVertices_backward_closed hU hiL' hu_mem
            have hIH := ih u.val hu_lt u.isLt u rfl huL
            have hu_notS : u ∉ S :=
              pred_not_mem_block_of_not_mem hU hC hS_ge hcompat hiL' hiS hu_mem
            rw [hIH, ite_eq_right_iff.mpr (fun h ↦ absurd h hu_notS)]
          have hs'_bit : s' ⟨i, mem_branchVertices.mpr hi⟩ =
              s ⟨i, mem_branchVertices.mpr hi⟩ := by
            change s ⟨i, mem_branchVertices.mpr hi⟩ +
                extendZero K G U (fun q ↦ if q.1 ∈ S then (1 : ZMod 2) else 0)
                  ⟨i, mem_branchVertices.mpr hi⟩ =
              s ⟨i, mem_branchVertices.mpr hi⟩
            rw [extendZero_apply_of_mem _ hiBc]
            simp [hiS]
          rw [hp_eq, hs'_bit]
  refine ⟨hcoords, ?_⟩
  intro e he a b hab
  have ha_mem : a ∈ e := hab ▸ Sym2.mem_iff.mpr (Or.inl rfl)
  have hb_mem : b ∈ e := hab ▸ Sym2.mem_iff.mpr (Or.inr rfl)
  have haL : a ∈ relevantVertices K G U := activeEdges_endpoints_mem he ha_mem
  have hbL : b ∈ relevantVertices K G U := activeEdges_endpoints_mem he hb_mem
  rw [hcoords a haL, hcoords b hbL]
  have heG : e ∈ G.edgeFinset := activeEdges_subset_edgeFinset G U hU he
  have hnotdiag : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeFinset heG
  have hab_ne : a ≠ b := by
    rw [hab] at hnotdiag
    simpa [Sym2.IsDiag] using hnotdiag
  have hpair : e.toFinset = {a, b} := by
    ext z
    rw [hab]
    simp [Sym2.mem_toFinset]
  by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
  · simp only [haS, hbS, ↓reduceIte]
    exact RC.dist_map _ _
  · simp only [haS, hbS, ↓reduceIte]
    have hinter : e.toFinset ∩ S = {a} := by
      ext z
      simp only [hpair, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · rfl
        · exact absurd hz hbS
      · rintro rfl
        exact ⟨Or.inl rfl, haS⟩
    have hsdiff : e.toFinset \ S = {b} := by
      ext z
      simp only [hpair, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · exact absurd haS hz
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hbS⟩
    have hcross : (e.toFinset ∩ S).card = 1 := by
      rw [hinter, Finset.card_singleton]
    have hbC : b ∈ C := by
      have hsub := hcompat.sdiff_subset he hcross
      rwa [hsdiff, Finset.singleton_subset_iff] at hsub
    conv_lhs => rw [← hRC_fix_C b hbC]
    exact RC.dist_map _ _
  · simp only [haS, hbS, ↓reduceIte]
    have hinter : e.toFinset ∩ S = {b} := by
      ext z
      simp only [hpair, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · exact absurd hz haS
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hbS⟩
    have hsdiff : e.toFinset \ S = {a} := by
      ext z
      simp only [hpair, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · rfl
        · exact absurd hbS hz
      · rintro rfl
        exact ⟨Or.inl rfl, haS⟩
    have hcross : (e.toFinset ∩ S).card = 1 := by
      rw [hinter, Finset.card_singleton]
    have haC : a ∈ C := by
      have hsub := hcompat.sdiff_subset he hcross
      rwa [hsdiff, Finset.singleton_subset_iff] at hsub
    conv_lhs => rw [← hRC_fix_C a haC]
    exact RC.dist_map _ _
  · simp only [haS, hbS, ↓reduceIte]

/-! ### Zero-violation preservation -/

/-- When mirror cliques are ordered by first root `r(C₁) < r(C₂)`, the later selected block
support `S_{C₂}` is disjoint from the earlier mirror clique `C₁`. -/
theorem disjoint_selectedBlockSupport_of_root_lt {K n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    (α : GenIndex K G U → ZMod 2) {C₁ C₂ : Finset (Fin n)}
    (hC₁ : C₁ ∈ predecessorCliques K G U) (hC₂ : C₂ ∈ predecessorCliques K G U)
    (hlt : (generatorRoots K G U C₁).min' (generatorRoots_nonempty hC₁) <
      (generatorRoots K G U C₂).min' (generatorRoots_nonempty hC₂)) :
    Disjoint (selectedBlockSupport K G U α C₂) C₁ := by
  rw [Finset.disjoint_left]
  intro x hx hxC₁
  let r₁ := (generatorRoots K G U C₁).min' (generatorRoots_nonempty hC₁)
  let r₂ := (generatorRoots K G U C₂).min' (generatorRoots_nonempty hC₂)
  have hUr₁ : U r₁ = C₁ := (mem_generatorRoots.mp (Finset.min'_mem _ _)).2
  have hxr₁ : x < r₁ := mem_pred_lt hU (hUr₁ ▸ hxC₁)
  have hr₂x : r₂ ≤ x := selectedBlockSupport_ge_firstRoot α
    (fun q hq hUq ↦ Finset.min'_le _ q (mem_generatorRoots.mpr ⟨hq, hUq⟩)) hx
  exact not_le_of_gt (hxr₁.trans hlt) hr₂x

/-- Zero-violation preservation: for any `α ∈ ker V` and `sc ∈ Ξ_F`,
the shifted constrained code `sc + M α` also lies in `Ξ_F`. -/
theorem zero_violation_preservation {K n : ℕ} {hK : 1 ≤ K} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)} {hU : IsCombinatorialDDGPOrder K G U}
    {x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K)} {d : Sym2 (Fin n) → ℝ}
    (hnd : IsNondegenerateParams hK hU x₀ d)
    {α : GenIndex K G U → ZMod 2} (hα : α ∈ LinearMap.ker (violationMap K G U))
    {sc : ↥(constrainedBranches K G U) → ZMod 2}
    (hsc : sc ∈ constrainedSolutionSet hK hU x₀ d) :
    sc + maskMap K G U α ∈ constrainedSolutionSet hK hU x₀ d := by
  have hblock : ∀ T : Finset (Finset (Fin n)), T ⊆ predecessorCliques K G U →
      sc + ∑ C ∈ T,
          (fun q : ↥(constrainedBranches K G U) ↦
            if q.1 ∈ selectedBlockSupport K G U α C then (1 : ZMod 2) else 0) ∈
        constrainedSolutionSet hK hU x₀ d := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simpa using hsc
    | insert C T hCT ih =>
      intro hsub
      have hC : C ∈ predecessorCliques K G U := hsub (Finset.mem_insert_self C T)
      have hTsub : T ⊆ predecessorCliques K G U :=
        (Finset.subset_insert C T).trans hsub
      have hprev := ih hTsub
      let sc₀ := sc + ∑ C' ∈ T,
        (fun q : ↥(constrainedBranches K G U) ↦
          if q.1 ∈ selectedBlockSupport K G U α C' then (1 : ZMod 2) else 0)
      let S := selectedBlockSupport K G U α C
      have hS_sub : S ⊆ constrainedBranches K G U :=
        selectedBlockSupport_subset_constrainedBranches α C
      have hS_ge : ∀ q ∈ S, (generatorRoots K G U C).min' (generatorRoots_nonempty hC) ≤ q :=
        fun q hq ↦ selectedBlockSupport_ge_firstRoot α
          (fun w hw hUw ↦ Finset.min'_le _ w (mem_generatorRoots.mpr ⟨hw, hUw⟩)) hq
      have hS_disj : Disjoint S C := selectedBlockSupport_disjoint_clique hU α C
      have hcompat : IsMirrorCompatible K G U S C :=
        kernel_induced_mirrorCompatible hU hα
      let s := extendZero K G U sc₀
      have hadm := (block_admissibility hK hU hnd hC hS_sub hS_ge hS_disj hcompat s).2
      let s' := s + extendZero K G U (fun q ↦ if q.1 ∈ S then (1 : ZMod 2) else 0)
      have hres : restrictToConstrained K G U s' =
          sc + ∑ C' ∈ insert C T,
            (fun q : ↥(constrainedBranches K G U) ↦
              if q.1 ∈ selectedBlockSupport K G U α C' then (1 : ZMod 2) else 0) := by
        ext q
        rw [restrictToConstrained_apply]
        dsimp only [s', s]
        rw [Pi.add_apply, extendZero_apply_of_mem sc₀ q.2,
          extendZero_apply_of_mem (fun q ↦ if q.1 ∈ S then (1 : ZMod 2) else 0) q.2]
        simp only [sc₀, S, Pi.add_apply, Finset.sum_apply, Finset.sum_insert hCT, Subtype.eta]
        abel
      rw [mem_constrainedSolutionSet_iff_of_restrict hres]
      intro e he a b hab
      rw [hadm e he a b hab]
      have hprev_eq :=
        (mem_constrainedSolutionSet_iff_of_restrict
          (restrictToConstrained_extendZero K G U sc₀)).mp hprev
      exact hprev_eq e he a b hab
  have hfull := hblock (predecessorCliques K G U) Finset.Subset.rfl
  rwa [sum_selectedBlockSupport_mask K G U α] at hfull

/-! ### Mirror separation, genericity, and the Rank-Count Theorem -/

/-- A nondegenerate parameter choice is mirror-separated (Definition ) if
every constrained branch shift `h ∉ K_F` changes the squared distance of at least one active edge
`e ∈ F` for every full branch code `s`. -/
def IsMirrorSeparated {K n : ℕ} (hK : 1 ≤ K) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K))
    (d : Sym2 (Fin n) → ℝ) : Prop :=
  ∀ h : ↥(constrainedBranches K G U) → ZMod 2,
    h ∉ feasibleShiftSpace K G U →
    ∀ s : ↥(branchVertices K n) → ZMod 2,
      ∃ e ∈ activeEdges K G U, ∃ a b, e = s(a, b) ∧
        dist (branchEmbedding hK hU x₀ d (s + extendZero K G U h) a)
            (branchEmbedding hK hU x₀ d (s + extendZero K G U h) b) ^ 2 ≠
          dist (branchEmbedding hK hU x₀ d s a)
            (branchEmbedding hK hU x₀ d s b) ^ 2

theorem isMirrorSeparated_iff {K n : ℕ} {hK : 1 ≤ K} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)} {hU : IsCombinatorialDDGPOrder K G U}
    {x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K)} {d : Sym2 (Fin n) → ℝ} :
    IsMirrorSeparated hK hU x₀ d ↔
      ∀ h : ↥(constrainedBranches K G U) → ZMod 2,
        h ∉ feasibleShiftSpace K G U →
        ∀ s : ↥(branchVertices K n) → ZMod 2,
          ∃ e ∈ activeEdges K G U, ∃ a b, e = s(a, b) ∧
            dist (branchEmbedding hK hU x₀ d (s + extendZero K G U h) a)
                (branchEmbedding hK hU x₀ d (s + extendZero K G U h) b) ^ 2 ≠
              dist (branchEmbedding hK hU x₀ d s a)
                (branchEmbedding hK hU x₀ d s b) ^ 2 := by
  unfold IsMirrorSeparated
  rfl

/-- Active-edge squared-distance discrepancy `Δ_{h, e}(θ; s)` appearing in Remark
. -/
noncomputable def mirrorDiscrepancy {K n : ℕ} (hK : 1 ≤ K) {G : SimpleGraph (Fin n)}
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K))
    (d : Sym2 (Fin n) → ℝ)
    (h : ↥(branchVertices K n) → ZMod 2)
    (s : ↥(branchVertices K n) → ZMod 2) (e : Sym2 (Fin n)) : ℝ :=
  e.lift ⟨fun a b ↦
    dist (branchEmbedding hK hU x₀ d (s + h) a) (branchEmbedding hK hU x₀ d (s + h) b) ^ 2 -
      dist (branchEmbedding hK hU x₀ d s a) (branchEmbedding hK hU x₀ d s b) ^ 2,
    fun a b ↦ by
      dsimp only
      rw [dist_comm (branchEmbedding hK hU x₀ d (s + h) a) _,
        dist_comm (branchEmbedding hK hU x₀ d s a) _]⟩

@[simp]
theorem mirrorDiscrepancy_mk {K n : ℕ} (hK : 1 ≤ K) {G : SimpleGraph (Fin n)}
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K))
    (d : Sym2 (Fin n) → ℝ) (h s : ↥(branchVertices K n) → ZMod 2) (a b : Fin n) :
    mirrorDiscrepancy hK hU x₀ d h s s(a, b) =
      dist (branchEmbedding hK hU x₀ d (s + h) a) (branchEmbedding hK hU x₀ d (s + h) b) ^ 2 -
        dist (branchEmbedding hK hU x₀ d s a) (branchEmbedding hK hU x₀ d s b) ^ 2 := by
  unfold mirrorDiscrepancy
  rfl

theorem not_isMirrorSeparated_iff_exists_discrepancy_zero {K n : ℕ} {hK : 1 ≤ K}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)}
    {hU : IsCombinatorialDDGPOrder K G U}
    {x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K)} {d : Sym2 (Fin n) → ℝ} :
    ¬ IsMirrorSeparated hK hU x₀ d ↔
      ∃ h : ↥(constrainedBranches K G U) → ZMod 2,
        h ∉ feasibleShiftSpace K G U ∧
        ∃ s : ↥(branchVertices K n) → ZMod 2,
          ∀ e ∈ activeEdges K G U, mirrorDiscrepancy hK hU x₀ d (extendZero K G U h) s e = 0 := by
  rw [isMirrorSeparated_iff]
  push Not
  constructor
  · rintro ⟨h, hh, s, hforall⟩
    refine ⟨h, hh, s, fun e he ↦ ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [mirrorDiscrepancy_mk, sub_eq_zero]
      exact hforall s(a, b) he a b rfl
  · rintro ⟨h, hh, s, hforall⟩
    refine ⟨h, hh, s, fun e he a b hab ↦ ?_⟩
    have h0 := hforall e he
    rw [hab, mirrorDiscrepancy_mk, sub_eq_zero] at h0
    exact h0

private lemma analyticOnNhd_dist_sq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : ℕ} {Θ : Set P} {u v : P → EuclideanSpace ℝ (Fin K)}
    (hu : AnalyticOnNhd ℝ u Θ) (hv : AnalyticOnNhd ℝ v Θ) :
    AnalyticOnNhd ℝ (fun θ ↦ dist (u θ) (v θ) ^ 2) Θ := by
  have hfun : (fun θ ↦ dist (u θ) (v θ) ^ 2) =
      fun θ ↦ ∑ k : Fin K, ((u θ).ofLp k - (v θ).ofLp k) ^ 2 := by
    funext θ
    rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  rw [hfun]
  intro θ₀ hθ₀
  have hofLp : AnalyticOn ℝ (WithLp.ofLp : EuclideanSpace ℝ (Fin K) → Fin K → ℝ) Set.univ :=
    PiLp.analyticOn_ofLp 2 Set.univ
  have hofLp_u : AnalyticAt ℝ WithLp.ofLp (u θ₀) :=
    analyticOn_univ.mp hofLp (u θ₀) (Set.mem_univ _)
  have hofLp_v : AnalyticAt ℝ WithLp.ofLp (v θ₀) :=
    analyticOn_univ.mp hofLp (v θ₀) (Set.mem_univ _)
  have hu_coord : ∀ k : Fin K, AnalyticAt ℝ (fun θ ↦ (u θ).ofLp k) θ₀ :=
    fun k ↦ analyticAt_pi_iff.mp (hofLp_u.comp (hu θ₀ hθ₀)) k
  have hv_coord : ∀ k : Fin K, AnalyticAt ℝ (fun θ ↦ (v θ).ofLp k) θ₀ :=
    fun k ↦ analyticAt_pi_iff.mp (hofLp_v.comp (hv θ₀ hθ₀)) k
  exact Finset.analyticAt_fun_sum Finset.univ fun k _ ↦
    ((hu_coord k).sub (hv_coord k)).pow 2

/-- For any real-analytic family `(x₀, d)` on an open nondegenerate parameter locus `Θ`, every
active-edge squared-distance discrepancy `θ ↦ mirrorDiscrepancy hK hU (x₀ θ) (d θ) h s e` is
real-analytic on `Θ`. -/
theorem analyticOnNhd_mirrorDiscrepancy {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K n : ℕ} (hK : 1 ≤ K) {G : SimpleGraph (Fin n)} {U : Fin n → Finset (Fin n)}
    (hU : IsCombinatorialDDGPOrder K G U) {Θ : Set P} (hΘ : IsOpen Θ)
    {x₀ : P → {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K)}
    {d : P → Sym2 (Fin n) → ℝ}
    (hx₀ : ∀ i, AnalyticOnNhd ℝ (fun θ ↦ x₀ θ i) Θ)
    (hd : ∀ e, AnalyticOnNhd ℝ (fun θ ↦ d θ e) Θ)
    (hnd : ∀ θ ∈ Θ, IsNondegenerateParams hK hU (x₀ θ) (d θ))
    (h s : ↥(branchVertices K n) → ZMod 2) (e : Sym2 (Fin n)) :
    AnalyticOnNhd ℝ (fun θ ↦ mirrorDiscrepancy hK hU (x₀ θ) (d θ) h s e) Θ := by
  induction e using Sym2.ind with
  | _ a b =>
    have hfun : (fun θ ↦ mirrorDiscrepancy hK hU (x₀ θ) (d θ) h s s(a, b)) =
        fun θ ↦
          dist (branchEmbedding hK hU (x₀ θ) (d θ) (s + h) a)
              (branchEmbedding hK hU (x₀ θ) (d θ) (s + h) b) ^ 2 -
            dist (branchEmbedding hK hU (x₀ θ) (d θ) s a)
              (branchEmbedding hK hU (x₀ θ) (d θ) s b) ^ 2 :=
      funext fun θ ↦ mirrorDiscrepancy_mk hK hU (x₀ θ) (d θ) h s a b
    rw [hfun]
    have h1 := analyticOnNhd_dist_sq
      (analyticOnNhd_branchEmbedding hK hU hΘ hx₀ hd hnd (s + h) a)
      (analyticOnNhd_branchEmbedding hK hU hΘ hx₀ hd hnd (s + h) b)
    have h2 := analyticOnNhd_dist_sq
      (analyticOnNhd_branchEmbedding hK hU hΘ hx₀ hd hnd s a)
      (analyticOnNhd_branchEmbedding hK hU hΘ hx₀ hd hnd s b)
    exact h1.sub h2

/-- Finite-union containment for the mirror-separation failure locus
(Remark ): the parameters in `Θ` where mirror separation
fails are contained in the finite union, over all disallowed shifts `h ∉ K_F` and full branch codes
`s`, of the common zero sets of all active-edge discrepancies. -/
theorem mirrorSeparation_failureSet_subset_iUnion {P : Type*}
    {K n : ℕ} (hK : 1 ≤ K) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : P → {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K))
    (d : P → Sym2 (Fin n) → ℝ) (Θ : Set P) :
    {θ ∈ Θ | ¬ IsMirrorSeparated hK hU (x₀ θ) (d θ)} ⊆
      ⋃ (hs : {h : ↥(constrainedBranches K G U) → ZMod 2 // h ∉ feasibleShiftSpace K G U} ×
          (↥(branchVertices K n) → ZMod 2)),
        Θ ∩ ⋂ e ∈ activeEdges K G U,
          {θ | mirrorDiscrepancy hK hU (x₀ θ) (d θ) (extendZero K G U hs.1.1) hs.2 e = 0} := by
  intro θ ⟨hθ, hnot⟩
  rw [not_isMirrorSeparated_iff_exists_discrepancy_zero] at hnot
  rcases hnot with ⟨h, hh, s, hzero⟩
  refine Set.mem_iUnion.mpr ⟨(⟨h, hh⟩, s), hθ, ?_⟩
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  exact hzero

private lemma measure_mirrorSeparation_failureSet_eq_zero_of_null {P : Type*} [MeasurableSpace P]
    (μ : MeasureTheory.Measure P)
    {K n : ℕ} (hK : 1 ≤ K) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : P → {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K))
    (d : P → Sym2 (Fin n) → ℝ) (Θ : Set P)
    (hnull : ∀ h : ↥(constrainedBranches K G U) → ZMod 2,
      h ∉ feasibleShiftSpace K G U →
      ∀ s : ↥(branchVertices K n) → ZMod 2,
        ∃ e ∈ activeEdges K G U,
          μ (Θ ∩ {θ | mirrorDiscrepancy hK hU (x₀ θ) (d θ) (extendZero K G U h) s e = 0}) = 0) :
    μ {θ ∈ Θ | ¬ IsMirrorSeparated hK hU (x₀ θ) (d θ)} = 0 := by
  classical
  refine MeasureTheory.measure_mono_null
    (mirrorSeparation_failureSet_subset_iUnion hK hU x₀ d Θ)
    (MeasureTheory.measure_iUnion_null fun hs ↦ ?_)
  rcases hnull hs.1.1 hs.1.2 hs.2 with ⟨e, he, he0⟩
  refine MeasureTheory.measure_mono_null ?_ he0
  intro θ ⟨hθ, hinter⟩
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hinter
  exact ⟨hθ, hinter e he⟩

/-- Genericity of mirror separation on a preconnected open nondegenerate locus
(Remark ): if `(x₀, d)` depends real-analytically on
`θ ∈ Θ` and for every disallowed shift `h ∉ K_F` and branch code `s` at least one active-edge
discrepancy `Δ_{h, e}(·; s)` is not identically zero on `Θ`, then mirror separation fails on a
Lebesgue measure-zero subset of `Θ`. -/
theorem measure_mirrorSeparation_failureSet_eq_zero {p K n : ℕ} (hK : 1 ≤ K)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : EuclideanSpace ℝ (Fin p) → {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K))
    (d : EuclideanSpace ℝ (Fin p) → Sym2 (Fin n) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (hΘ_open : IsOpen Θ)
    (hΘ_conn : IsPreconnected Θ)
    (hx₀ : ∀ i, AnalyticOnNhd ℝ (fun θ ↦ x₀ θ i) Θ)
    (hd : ∀ e, AnalyticOnNhd ℝ (fun θ ↦ d θ e) Θ)
    (hnd : ∀ θ ∈ Θ, IsNondegenerateParams hK hU (x₀ θ) (d θ))
    (hnonzero : ∀ h : ↥(constrainedBranches K G U) → ZMod 2,
      h ∉ feasibleShiftSpace K G U →
      ∀ s : ↥(branchVertices K n) → ZMod 2,
        ∃ e ∈ activeEdges K G U, ∃ θ ∈ Θ,
          mirrorDiscrepancy hK hU (x₀ θ) (d θ) (extendZero K G U h) s e ≠ 0) :
    MeasureTheory.volume {θ ∈ Θ | ¬ IsMirrorSeparated hK hU (x₀ θ) (d θ)} = 0 := by
  refine measure_mirrorSeparation_failureSet_eq_zero_of_null
    MeasureTheory.volume hK hU x₀ d Θ fun h hh s ↦ ?_
  rcases hnonzero h hh s with ⟨e, he, θ₀, hθ₀, hne⟩
  refine ⟨e, he, ?_⟩
  have han := analyticOnNhd_mirrorDiscrepancy hK hU hΘ_open hx₀ hd hnd (extendZero K G U h) s e
  exact volume_zeroSet_eq_zero_of_analyticOnNhd hΘ_open hΘ_conn han ⟨θ₀, hθ₀, hne⟩

/-- Genericity of mirror separation on an arbitrary open nondegenerate locus
(Remark ): if `(x₀, d)` depends real-analytically on
`θ ∈ Θ` and on every connected component `connectedComponentIn Θ θ₀` each disallowed shift
`h ∉ K_F` and branch code `s` has a non-identically-zero active-edge discrepancy, then mirror
separation fails on a Lebesgue measure-zero subset of `Θ`. -/
theorem measure_mirrorSeparation_failureSet_eq_zero_of_isOpen {p K n : ℕ} (hK : 1 ≤ K)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : EuclideanSpace ℝ (Fin p) → {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K))
    (d : EuclideanSpace ℝ (Fin p) → Sym2 (Fin n) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (hΘ_open : IsOpen Θ)
    (hx₀ : ∀ i, AnalyticOnNhd ℝ (fun θ ↦ x₀ θ i) Θ)
    (hd : ∀ e, AnalyticOnNhd ℝ (fun θ ↦ d θ e) Θ)
    (hnd : ∀ θ ∈ Θ, IsNondegenerateParams hK hU (x₀ θ) (d θ))
    (hnonzero : ∀ θ₀ ∈ Θ,
      ∀ h : ↥(constrainedBranches K G U) → ZMod 2,
        h ∉ feasibleShiftSpace K G U →
        ∀ s : ↥(branchVertices K n) → ZMod 2,
          ∃ e ∈ activeEdges K G U, ∃ θ ∈ connectedComponentIn Θ θ₀,
            mirrorDiscrepancy hK hU (x₀ θ) (d θ) (extendZero K G U h) s e ≠ 0) :
    MeasureTheory.volume {θ ∈ Θ | ¬ IsMirrorSeparated hK hU (x₀ θ) (d θ)} = 0 := by
  obtain ⟨D, hD_count, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin p))
  have hcover : {θ ∈ Θ | ¬ IsMirrorSeparated hK hU (x₀ θ) (d θ)} =
      ⋃ q ∈ D ∩ Θ,
        {θ ∈ connectedComponentIn Θ q | ¬ IsMirrorSeparated hK hU (x₀ θ) (d θ)} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    constructor
    · rintro ⟨hθ, hnot⟩
      have hC_open : IsOpen (connectedComponentIn Θ θ) := hΘ_open.connectedComponentIn
      have hC_ne : (connectedComponentIn Θ θ).Nonempty := ⟨θ, mem_connectedComponentIn hθ⟩
      obtain ⟨q, hqC, hqD⟩ := hD_dense.inter_open_nonempty _ hC_open hC_ne
      have hqΘ : q ∈ Θ := connectedComponentIn_subset Θ θ hqC
      have hθCq : θ ∈ connectedComponentIn Θ q := by
        rw [← connectedComponentIn_eq hqC]
        exact mem_connectedComponentIn hθ
      exact ⟨q, ⟨hqD, hqΘ⟩, hθCq, hnot⟩
    · rintro ⟨q, ⟨_, _⟩, hθC, hnot⟩
      exact ⟨connectedComponentIn_subset Θ q hθC, hnot⟩
  rw [hcover, MeasureTheory.measure_biUnion_null_iff (hD_count.mono Set.inter_subset_left)]
  intro q hq
  have hC_open : IsOpen (connectedComponentIn Θ q) := hΘ_open.connectedComponentIn
  have hC_conn : IsPreconnected (connectedComponentIn Θ q) := isPreconnected_connectedComponentIn
  have hC_sub : connectedComponentIn Θ q ⊆ Θ := connectedComponentIn_subset Θ q
  exact measure_mirrorSeparation_failureSet_eq_zero hK hU x₀ d (connectedComponentIn Θ q)
    hC_open hC_conn (fun i ↦ (hx₀ i).mono hC_sub) (fun e ↦ (hd e).mono hC_sub)
    (fun θ hθ ↦ hnd θ (hC_sub hθ)) (hnonzero q hq.2)

/-- Genericity of mirror separation for a continuous-linear Euclidean parameterization `(x₀, d)`
on a preconnected open nondegenerate locus `Θ`
(Remark ). -/
theorem measure_mirrorSeparation_failureSet_eq_zero_linear {p K n : ℕ} (hK : 1 ≤ K)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} (hU : IsCombinatorialDDGPOrder K G U)
    (x₀ : EuclideanSpace ℝ (Fin p) →L[ℝ]
      ({i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K)))
    (d : EuclideanSpace ℝ (Fin p) →L[ℝ] (Sym2 (Fin n) → ℝ))
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (hΘ_open : IsOpen Θ)
    (hΘ_conn : IsPreconnected Θ)
    (hnd : ∀ θ ∈ Θ, IsNondegenerateParams hK hU (x₀ θ) (d θ))
    (hnonzero : ∀ h : ↥(constrainedBranches K G U) → ZMod 2,
      h ∉ feasibleShiftSpace K G U →
      ∀ s : ↥(branchVertices K n) → ZMod 2,
        ∃ e ∈ activeEdges K G U, ∃ θ ∈ Θ,
          mirrorDiscrepancy hK hU (x₀ θ) (d θ) (extendZero K G U h) s e ≠ 0) :
    MeasureTheory.volume {θ ∈ Θ | ¬ IsMirrorSeparated hK hU (x₀ θ) (d θ)} = 0 := by
  have hx₀ : ∀ i, AnalyticOnNhd ℝ (fun θ ↦ x₀ θ i) Θ := fun i ↦
    ((ContinuousLinearMap.proj i).comp x₀).analyticOnNhd Θ
  have hd : ∀ e, AnalyticOnNhd ℝ (fun θ ↦ d θ e) Θ := fun e ↦
    ((ContinuousLinearMap.proj e).comp d).analyticOnNhd Θ
  exact measure_mirrorSeparation_failureSet_eq_zero hK hU (fun θ ↦ x₀ θ) (fun θ ↦ d θ) Θ
    hΘ_open hΘ_conn hx₀ hd hnd hnonzero

/-- Coset characterization in Theorem : for `K ≥ 2`, nondegenerate
mirror-separated parameters, and any reference realization `s* ∈ Ξ`, the constrained solution set
equals the affine coset `s*_c + K_F = s*_c + M(ker V)`. -/
theorem constrainedSolutionSet_eq_coset {K n : ℕ} (hK2 : 2 ≤ K) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U : Fin n → Finset (Fin n)} {hU : IsCombinatorialDDGPOrder K G U}
    {x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K)} {d : Sym2 (Fin n) → ℝ}
    (hnd : IsNondegenerateParams (by lia : 1 ≤ K) hU x₀ d)
    (hsep : IsMirrorSeparated (by lia : 1 ≤ K) hU x₀ d)
    {sStar : ↥(branchVertices K n) → ZMod 2}
    (hsStar : sStar ∈ fullSolutionSet (by lia : 1 ≤ K) hU x₀ d) :
    constrainedSolutionSet (by lia : 1 ≤ K) hU x₀ d =
      {sc | ∃ k ∈ feasibleShiftSpace K G U, sc = restrictToConstrained K G U sStar + k} := by
  have hK1 : 1 ≤ K := by lia
  have hne : (fullSolutionSet hK1 hU x₀ d).Nonempty := ⟨sStar, hsStar⟩
  have hsStar_c : restrictToConstrained K G U sStar ∈ constrainedSolutionSet hK1 hU x₀ d :=
    (mem_fullSolutionSet_iff hnd hne sStar).mp hsStar
  ext sc
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hsc
    let h := sc - restrictToConstrained K G U sStar
    have hh_mem : h ∈ feasibleShiftSpace K G U := by
      by_contra hh_not
      rcases hsep h hh_not sStar with ⟨e, he, a, b, hab, hdiff⟩
      let sTilde := sStar + extendZero K G U h
      have hres : restrictToConstrained K G U sTilde = sc := by
        ext q
        rw [restrictToConstrained_apply]
        dsimp only [sTilde]
        rw [Pi.add_apply, extendZero_apply_of_mem h q.2,
          ← restrictToConstrained_apply K G U sStar q]
        simp only [h, Pi.sub_apply, Subtype.eta]
        abel
      have hsTilde_F := (mem_constrainedSolutionSet_iff_of_restrict hres).mp hsc
      have hsStar_F := (mem_constrainedSolutionSet_iff_of_restrict rfl).mp hsStar_c
      have hd1 : dist (branchEmbedding hK1 hU x₀ d sTilde a)
          (branchEmbedding hK1 hU x₀ d sTilde b) = d e := hsTilde_F e he a b hab
      have hd2 : dist (branchEmbedding hK1 hU x₀ d sStar a)
          (branchEmbedding hK1 hU x₀ d sStar b) = d e := hsStar_F e he a b hab
      apply hdiff
      change dist (branchEmbedding hK1 hU x₀ d sTilde a)
          (branchEmbedding hK1 hU x₀ d sTilde b) ^ 2 =
        dist (branchEmbedding hK1 hU x₀ d sStar a)
          (branchEmbedding hK1 hU x₀ d sStar b) ^ 2
      rw [hd1, hd2]
    refine ⟨h, hh_mem, ?_⟩
    ext q
    simp only [h, Pi.add_apply, Pi.sub_apply]
    abel
  · rintro ⟨k, hk, rfl⟩
    rw [mem_feasibleShiftSpace] at hk
    rcases hk with ⟨α, hα, rfl⟩
    exact zero_violation_preservation hnd hα hsStar_c

/-- Rank-Count Theorem: for `K ≥ 2`, nondegenerate mirror-separated
parameters, and nonempty full solution set `Ξ`, the number of feasible full branch codes is
`2 ^ (f + rank [M; V] - rank V)`. -/
theorem rank_count_theorem {K n : ℕ} (hK2 : 2 ≤ K) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U : Fin n → Finset (Fin n)} {hU : IsCombinatorialDDGPOrder K G U}
    {x₀ : {i : Fin n // i.val < K} → EuclideanSpace ℝ (Fin K)} {d : Sym2 (Fin n) → ℝ}
    (hnd : IsNondegenerateParams (by lia : 1 ≤ K) hU x₀ d)
    (hsep : IsMirrorSeparated (by lia : 1 ≤ K) hU x₀ d)
    (hne : (fullSolutionSet (by lia : 1 ≤ K) hU x₀ d).Nonempty) :
    Nat.card (fullSolutionSet (by lia : 1 ≤ K) hU x₀ d) =
      2 ^ (freeBranchCount K G U +
        (Matrix.fromRows (maskMatrix K G U) (violationMatrix K G U)).rank -
          (violationMatrix K G U).rank) := by
  have hK1 : 1 ≤ K := by lia
  rcases hne with ⟨sStar, hsStar⟩
  have hne' : (fullSolutionSet hK1 hU x₀ d).Nonempty := ⟨sStar, hsStar⟩
  have hcoset := constrainedSolutionSet_eq_coset hK2 hnd hsep hsStar
  have hcard_F : Nat.card (constrainedSolutionSet hK1 hU x₀ d) =
      2 ^ Module.finrank (ZMod 2) (feasibleShiftSpace K G U) := by
    rw [hcoset]
    exact natCard_coset_feasibleShiftSpace K G U (restrictToConstrained K G U sStar)
  rw [natCard_fullSolutionSet hnd hne', hcard_F, branchShiftSpace_finrank_eq, ← pow_add]
  have hle := rank_violation_le_rank_fromRows K G U
  rw [Nat.add_sub_assoc hle]

end Papers.arxiv_2607_27213
