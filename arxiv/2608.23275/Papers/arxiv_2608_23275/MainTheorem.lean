module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Wu, Stefan Grünewald, "On the maximum
   size of 2-weakly compatible split systems", arXiv:2608.23275,
   https://arxiv.org/abs/2608.23275. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23275.EdgeBound
public import Papers.arxiv_2608_23275.Recurrence

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Main Theorem: Upper Bound $O(n^{5/2})$ for $2$-Weakly Compatible Split Systems

This module combines the split-digraph edge bound (`EdgeBound`) and the general recurrence
(`Recurrence`) to formalize Theorem 1 of Wu and Grünewald
(`arXiv:2608.23275v1`) under standard Lean axioms:

* `Papers.arxiv_2608_23275.arcCount_splitDigraph_le_five_halves_add_all`: extension of the
  split-digraph arc bound `#E ≤ (5 / 2) * #V + (25 / 24) * (#X)^2` from `6 ≤ #X` to all nonempty
  finite sets `X`.
* `Papers.arxiv_2608_23275.maxTwoWeaklyCompatibleCard`: the extremal function `M_2(n)` giving
  the maximum cardinality of a `2`-weakly compatible split system on an `n`-element set.
* `Papers.arxiv_2608_23275.card_le_maxTwoWeaklyCompatibleCard`,
  `Papers.arxiv_2608_23275.exists_splitSystem_card_eq_maxTwoWeaklyCompatibleCard`: basic
  extremal characterization of `M_2(n)` for arbitrary finite ambient sets of size `n`.
* `Papers.arxiv_2608_23275.card_le_const_mul_rpow_five_halves`,
  `Papers.arxiv_2608_23275.maxTwoWeaklyCompatibleCard_le_const_mul_rpow_five_halves`,
  `Papers.arxiv_2608_23275.isBigO_maxTwoWeaklyCompatibleCard`,
  `Papers.arxiv_2608_23275.isBigO_twoWeaklyCompatible_card`: Theorem 1,
  showing that the maximum size of a `2`-weakly compatible split system on `n` taxa is
  `O(n ^ (5 / 2))`.

## Source correspondence

`2-wc_0726.tex`:

* Section 1, Theorem 1 (, L60–62) and Section 4 (L371):
  `arcCount_splitDigraph_le_five_halves_add_all`, `card_le_const_mul_rpow_five_halves`,
  `maxTwoWeaklyCompatibleCard_le_const_mul_rpow_five_halves`,
  `isBigO_maxTwoWeaklyCompatibleCard`, `isBigO_twoWeaklyCompatible_card`.
* Section 5 (`M_2(n)`, L450): `maxTwoWeaklyCompatibleCard`,
  `card_le_maxTwoWeaklyCompatibleCard`, `exists_splitSystem_card_eq_maxTwoWeaklyCompatibleCard`.
-/

open Finset

namespace Papers.arxiv_2608_23275

public section

section AllSizesEdgeBound

variable {α : Type*} [DecidableEq α]

/-- Every split system `S` on a finite set `X` with `r ∈ X` satisfies
`2 * arcCount ≤ (#X - 1) * #V`. -/
private lemma two_mul_arcCount_le_card_sub_one_mul_vertexCard {X : Finset α} {r : α} (hr : r ∈ X)
    (S : SplitSystem X) :
    2 * (splitDigraph r S).arcCount ≤ (#X - 1) * #(splitVertexSet r S) := by
  calc 2 * (splitDigraph r S).arcCount
      = ∑ A ∈ splitVertexSet r S, deg r S A := (sum_deg_eq_two_mul_arcCount hr S).symm
    _ ≤ ∑ _A ∈ splitVertexSet r S, (#X - 1) :=
        Finset.sum_le_sum fun A hA ↦ deg_le_card_sub_one hr S hA
    _ = (#X - 1) * #(splitVertexSet r S) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Extension of the split-digraph arc bound from `6 ≤ #X` to all nonempty finite sets `X`:
for every `2`-weakly compatible split system `S` on `X` and every root `r ∈ X`,
`#E ≤ (5 / 2) * #V + (25 / 24) * (#X)^2`. -/
theorem arcCount_splitDigraph_le_five_halves_add_all {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible) :
    ((splitDigraph r S).arcCount : ℝ) ≤
      (5 / 2 : ℝ) * (#(splitVertexSet r S) : ℝ) + (25 / 24 : ℝ) * (#X : ℝ) ^ 2 := by
  by_cases h6 : 6 ≤ #X
  · exact arcCount_splitDigraph_le_five_halves_add hr hS h6
  · have hdeg : (2 * (splitDigraph r S).arcCount : ℝ) ≤
        ((#X - 1 : ℕ) : ℝ) * (#(splitVertexSet r S) : ℝ) := by
      exact_mod_cast two_mul_arcCount_le_card_sub_one_mul_vertexCard hr S
    have hX5 : (#X - 1 : ℕ) ≤ 5 := by omega
    have hX5R : ((#X - 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast hX5
    have hVnn : (0 : ℝ) ≤ (#(splitVertexSet r S) : ℝ) := Nat.cast_nonneg _
    have h5 : (2 * (splitDigraph r S).arcCount : ℝ) ≤ 5 * (#(splitVertexSet r S) : ℝ) :=
      hdeg.trans (mul_le_mul_of_nonneg_right hX5R hVnn)
    have hquad : (0 : ℝ) ≤ (25 / 24 : ℝ) * (#X : ℝ) ^ 2 := by positivity
    linarith

end AllSizesEdgeBound

section ExtremalFunction

private lemma split_transport_restrict_comm {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X Y : Finset α} {Z : Finset β} (hY : Y ⊆ X) (e : ↥X ≃ ↥Z)
    (W : Finset β) (hW : W = (X.attach.filter (fun x ↦ x.1 ∈ Y)).image (fun x ↦ (e x).1))
    (hWZ : W ⊆ Z)
    (eY : ↥Y ≃ ↥W)
    (heY : ∀ y : ↥Y, (eY y).1 = (e ⟨y.1, hY y.2⟩).1)
    (s : Split X) :
    (s.restrict hY).transport eY = (s.transport e).restrict hWZ := by
  rcases s.isSplit with ⟨A, hA, hs⟩
  have hs' : s = Split.ofSubset X A hA := Split.ext (hs.trans (Split.parts_ofSubset X A hA).symm)
  rw [hs', Split.restrict_ofSubset, Split.transport_ofSubset, Split.transport_ofSubset,
    Split.restrict_ofSubset]
  congr 1
  ext z
  simp only [mem_image, mem_filter, mem_attach, mem_inter, true_and, Subtype.exists]
  constructor
  · rintro ⟨a, haY, ⟨haA, _⟩, rfl⟩
    refine ⟨⟨a, hY haY, haA, (heY ⟨a, haY⟩).symm⟩, ?_⟩
    rw [heY ⟨a, haY⟩]
    rw [hW]
    exact mem_image.mpr ⟨⟨a, hY haY⟩, mem_filter.mpr ⟨mem_attach _ _, haY⟩, rfl⟩
  · rintro ⟨⟨a, haX, haA, rfl⟩, hzW⟩
    rw [hW, mem_image] at hzW
    rcases hzW with ⟨⟨b, hbX⟩, hbF, hbe⟩
    have hbY : b ∈ Y := (mem_filter.mp hbF).2
    have hba : (⟨b, hbX⟩ : ↥X) = ⟨a, haX⟩ := e.injective (Subtype.ext hbe)
    have haY : a ∈ Y := by rwa [← Subtype.mk.inj hba]
    exact ⟨a, haY, ⟨haA, haY⟩, heY ⟨a, haY⟩⟩

private lemma split_transport_comp {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {X : Finset α} {Y : Finset β} {Z : Finset γ}
    (e₁ : ↥X ≃ ↥Y) (e₂ : ↥Y ≃ ↥Z) (s : Split X) :
    (s.transport e₁).transport e₂ = s.transport (e₁.trans e₂) := by
  rcases s.isSplit with ⟨A, hA, hs⟩
  have hs' : s = Split.ofSubset X A hA := Split.ext (hs.trans (Split.parts_ofSubset X A hA).symm)
  rw [hs', Split.transport_ofSubset, Split.transport_ofSubset, Split.transport_ofSubset]
  congr 1
  ext z
  simp only [mem_image, mem_filter, mem_attach, true_and, Subtype.exists, Equiv.trans_apply]
  constructor
  · rintro ⟨y, hyY, ⟨x, hxX, hxA, hxy⟩, rfl⟩
    have hy_eq : (⟨y, hyY⟩ : ↥Y) = e₁ ⟨x, hxX⟩ := Subtype.ext hxy.symm
    exact ⟨x, hxX, hxA, by rw [hy_eq]⟩
  · rintro ⟨x, hxX, hxA, rfl⟩
    exact ⟨(e₁ ⟨x, hxX⟩).1, (e₁ ⟨x, hxX⟩).2, ⟨x, hxX, hxA, rfl⟩, rfl⟩

/-- Transporting a `k`-weakly compatible split system along a label bijection preserves
`k`-weak compatibility. -/
theorem splitSystem_mapEquiv_isKWeaklyCompatible {α β : Type*} [DecidableEq α] [DecidableEq β]
    {k : ℕ} {X : Finset α} {Y : Finset β} (e : ↥X ≃ ↥Y) {S : SplitSystem X}
    (hS : S.IsKWeaklyCompatible k) :
    (SplitSystem.mapEquiv e S).IsKWeaklyCompatible k := by
  rw [SplitSystem.isKWeaklyCompatible_def] at hS ⊢
  rintro ⟨W, hWY, f, hinc⟩
  let Z : Finset α := (Y.attach.filter (fun y ↦ y.1 ∈ W)).image (fun y ↦ (e.symm y).1)
  have hZX : Z ⊆ X := by
    intro x hx
    rcases mem_image.mp hx with ⟨y, _, rfl⟩
    exact (e.symm y).2
  have hmemZ : ∀ w : ↥W, (e.symm ⟨w.1, hWY w.2⟩).1 ∈ Z := fun w ↦
    mem_image.mpr ⟨⟨w.1, hWY w.2⟩, mem_filter.mpr ⟨mem_attach _ _, w.2⟩, rfl⟩
  have hmemW : ∀ z : ↥Z, (e ⟨z.1, hZX z.2⟩).1 ∈ W := fun z ↦ by
    rcases mem_image.mp z.2 with ⟨y, hyF, hyz⟩
    have hy_eq : y = e ⟨z.1, hZX z.2⟩ := by
      have : e.symm y = ⟨z.1, hZX z.2⟩ := Subtype.ext hyz
      exact (Equiv.symm_apply_eq e).mp this
    rw [← hy_eq]
    exact (mem_filter.mp hyF).2
  let eW : ↥W ≃ ↥Z :=
    { toFun := fun w ↦ ⟨(e.symm ⟨w.1, hWY w.2⟩).1, hmemZ w⟩
      invFun := fun z ↦ ⟨(e ⟨z.1, hZX z.2⟩).1, hmemW z⟩
      left_inv := fun w ↦ Subtype.ext (by simp)
      right_inv := fun z ↦ Subtype.ext (by simp) }
  apply hS
  refine ⟨Z, hZX, f.trans eW, ?_⟩
  intro t ht
  rw [SplitSystem.mem_mapEquiv, Split.mapEquiv_symm_apply] at ht
  let t' : Split W := t.transport eW.symm
  have ht'_mem : t' ∈ SplitSystem.mapEquiv f (kWeakForbidden k) := by
    rw [SplitSystem.mem_mapEquiv, Split.mapEquiv_symm_apply]
    have hcomp : t'.transport f.symm = t.transport (f.trans eW).symm := by
      dsimp only [t']
      rw [split_transport_comp]
      rfl
    rwa [hcomp]
  have ht'_res : t' ∈ (SplitSystem.mapEquiv e S).restrict hWY := hinc ht'_mem
  rw [SplitSystem.mem_restrict] at ht'_res
  rcases ht'_res with ⟨s', hs', hs'res⟩
  rw [SplitSystem.mem_mapEquiv, Split.mapEquiv_symm_apply] at hs'
  rw [SplitSystem.mem_restrict]
  refine ⟨s'.transport e.symm, hs', ?_⟩
  have hcomm := split_transport_restrict_comm hWY e.symm Z rfl hZX eW (fun _ ↦ rfl) s'
  calc (s'.transport e.symm).restrict hZX
      = (s'.restrict hWY).transport eW := hcomm.symm
    _ = t'.transport eW := by rw [hs'res]
    _ = t := Split.transport_symm_transport eW.symm t

/-- Transporting a `2`-weakly compatible split system along a label bijection preserves
`2`-weak compatibility. -/
theorem splitSystem_mapEquiv_isTwoWeaklyCompatible {α β : Type*} [DecidableEq α]
    [DecidableEq β] {X : Finset α} {Y : Finset β} (e : ↥X ≃ ↥Y) {S : SplitSystem X}
    (hS : S.IsTwoWeaklyCompatible) :
    (SplitSystem.mapEquiv e S).IsTwoWeaklyCompatible := by
  rw [SplitSystem.isTwoWeaklyCompatible_def] at hS ⊢
  exact splitSystem_mapEquiv_isKWeaklyCompatible e hS

/-- The maximum cardinality `M_2(n)` of a `2`-weakly compatible split system on an `n`-element
set, computed canonically over `Fin n`. -/
noncomputable def maxTwoWeaklyCompatibleCard (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (SplitSystem (Finset.univ : Finset (Fin n)))).filter
    SplitSystem.IsTwoWeaklyCompatible).sup Finset.card

/-- Definitional characterization of `maxTwoWeaklyCompatibleCard` under any decidability
instance for `SplitSystem.IsTwoWeaklyCompatible`. -/
lemma maxTwoWeaklyCompatibleCard_def (n : ℕ)
    [DecidablePred (SplitSystem.IsTwoWeaklyCompatible (X := (Finset.univ : Finset (Fin n))))] :
    maxTwoWeaklyCompatibleCard n =
      ((Finset.univ : Finset (SplitSystem (Finset.univ : Finset (Fin n)))).filter
        SplitSystem.IsTwoWeaklyCompatible).sup Finset.card := by
  dsimp only [maxTwoWeaklyCompatibleCard]
  congr 1
  ext S
  simp

/-- Every `2`-weakly compatible split system on any `n`-element finite set `X` has cardinality
at most `maxTwoWeaklyCompatibleCard n`. -/
theorem card_le_maxTwoWeaklyCompatibleCard {α : Type*} [DecidableEq α] {X : Finset α}
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible) {n : ℕ} (hn : #X = n) :
    #S ≤ maxTwoWeaklyCompatibleCard n := by
  classical
  have hcard : Fintype.card ↥X = n := by simpa [Fintype.card_coe] using hn
  let e₁ : ↥X ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let e₂ : Fin n ≃ ↥(Finset.univ : Finset (Fin n)) := (Equiv.subtypeUnivEquiv mem_univ).symm
  let e : ↥X ≃ ↥(Finset.univ : Finset (Fin n)) := e₁.trans e₂
  let S' : SplitSystem (Finset.univ : Finset (Fin n)) := SplitSystem.mapEquiv e S
  have hS' : S'.IsTwoWeaklyCompatible := splitSystem_mapEquiv_isTwoWeaklyCompatible e hS
  have hcardS' : #S' = #S := by
    dsimp only [S']
    rw [SplitSystem.mapEquiv_def, Finset.card_map]
  rw [← hcardS', maxTwoWeaklyCompatibleCard_def]
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ S', hS'⟩)

/-- For every `n : ℕ`, `maxTwoWeaklyCompatibleCard n` is attained by some `2`-weakly compatible
split system on `Fin n`. -/
theorem exists_splitSystem_card_eq_maxTwoWeaklyCompatibleCard (n : ℕ) :
    ∃ S : SplitSystem (Finset.univ : Finset (Fin n)),
      S.IsTwoWeaklyCompatible ∧ #S = maxTwoWeaklyCompatibleCard n := by
  classical
  let F : Finset (SplitSystem (Finset.univ : Finset (Fin n))) :=
    (Finset.univ : Finset (SplitSystem (Finset.univ : Finset (Fin n)))).filter
      SplitSystem.IsTwoWeaklyCompatible
  have hempty : (∅ : SplitSystem (Finset.univ : Finset (Fin n))).IsTwoWeaklyCompatible :=
    SplitSystem.isTwoWeaklyCompatible_of_forall_size_le_two ∅
      (fun _ hs ↦ absurd hs (notMem_empty _))
  have hFne : F.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ ∅, hempty⟩⟩
  obtain ⟨S, hSF, hsup⟩ := Finset.exists_mem_eq_sup F hFne Finset.card
  refine ⟨S, (mem_filter.mp hSF).2, ?_⟩
  rw [maxTwoWeaklyCompatibleCard_def]
  exact hsup.symm

end ExtremalFunction

section MainTheorem

/-- **Theorem 1**, uniform explicit-constant form: there exists `C > 0`
such that every `2`-weakly compatible split system `S` on any nonempty finite set `X` satisfies
`#S ≤ C * (#X) ^ (5 / 2)`. -/
theorem card_le_const_mul_rpow_five_halves :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [DecidableEq α] {X : Finset α} (S : SplitSystem X),
        X.Nonempty → S.IsTwoWeaklyCompatible →
        (#S : ℝ) ≤ C * (#X : ℝ) ^ (5 / 2 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := card_le_const_mul_rpow_of_arcCount_bound
    (c := (25 / 24 : ℝ)) (k := (5 / 2 : ℝ)) (l := (2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun {α} _ {X} S hX hS ↦ ?_⟩
  refine hbound hX S fun Y hY r hr ↦ ?_
  have h := arcCount_splitDigraph_le_five_halves_add_all hr (hS.restrict hY)
  have hpow : (#Y : ℝ) ^ (2 : ℝ) = (#Y : ℝ) ^ (2 : ℕ) := Real.rpow_two (#Y : ℝ)
  rw [hpow]
  exact h

/-- **Theorem 1**, explicit-constant form for `M_2(n)`: there exists `C > 0`
such that `M_2(n) ≤ C * n ^ (5 / 2)` for all `1 ≤ n`. -/
theorem maxTwoWeaklyCompatibleCard_le_const_mul_rpow_five_halves :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n →
        (maxTwoWeaklyCompatibleCard n : ℝ) ≤ C * (n : ℝ) ^ (5 / 2 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := card_le_const_mul_rpow_five_halves
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := exists_splitSystem_card_eq_maxTwoWeaklyCompatibleCard n
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hle := hbound S hne hS
  rw [hcard, Finset.card_univ, Fintype.card_fin] at hle
  exact hle

/-- **Theorem 1**: the maximum size `M_2(n)` of a `2`-weakly compatible
split system on an `n`-element set is `O(n ^ (5 / 2))`. -/
theorem isBigO_maxTwoWeaklyCompatibleCard :
    (fun n : ℕ ↦ (maxTwoWeaklyCompatibleCard n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (5 / 2 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := maxTwoWeaklyCompatibleCard_le_const_mul_rpow_five_halves
  refine Asymptotics.IsBigO.of_bound C ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact hC n hn

/-- **Theorem 1**, family form: for any sequence of `n`-element finite sets
`X n` and `2`-weakly compatible split systems `S n` on `X n`, `#(S n) = O(n ^ (5 / 2))`. -/
theorem isBigO_twoWeaklyCompatible_card {α : Type*} [DecidableEq α]
    (X : ℕ → Finset α) (hcard : ∀ n, #(X n) = n)
    (S : (n : ℕ) → SplitSystem (X n))
    (hS : ∀ n, (S n).IsTwoWeaklyCompatible) :
    (fun n : ℕ ↦ (#(S n) : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (5 / 2 : ℝ)) := by
  refine isBigO_card_splitSystem (c := (25 / 24 : ℝ)) (k := (5 / 2 : ℝ)) (l := (2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) X hcard S fun n Y hY r hr ↦ ?_
  have h := arcCount_splitDigraph_le_five_halves_add_all hr ((hS n).restrict hY)
  have hpow : (#Y : ℝ) ^ (2 : ℝ) = (#Y : ℝ) ^ (2 : ℕ) := Real.rpow_two (#Y : ℝ)
  rw [hpow]
  exact h

end MainTheorem

end

end Papers.arxiv_2608_23275
