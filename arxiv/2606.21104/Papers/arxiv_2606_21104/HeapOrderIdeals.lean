module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harrison Gimenez, "On the Weak Right Order
   of a Right-Angled Coxeter System", arXiv:2606.21104, https://arxiv.org/abs/2606.21104.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Coxeter.FullyCommutative

/-!
# Labeled Heaps and Order Ideals for Fully Commutative Elements

This module formalizes Section 2 (through the uniqueness of labeled order ideals in weak right
intervals) of Harrison Gimenez, *"On the Weak Right Order of Right-Angled Coxeter Systems"*
(`arXiv:2606.21104`), stated on the canonical Coxeter-system and labeled-heap carriers of
`TauCeti` and `PaperLib`.

## Main declarations

* `Papers.arxiv_2606_21104.IsRightAngledCoxeterSystem`: predicate expressing that a Coxeter
  system has a right-angled Coxeter matrix (`M i j ∈ {2, 0}` for `i ≠ j`).
* `Papers.arxiv_2606_21104.isRightDescent_iff_exists_isMax_heap`,
  `Papers.arxiv_2606_21104.exists_isMax_heapIso_mul_simple`,
  `Papers.arxiv_2606_21104.ne_label_of_isMax_ne`,
  `Papers.arxiv_2606_21104.heapIso_mul_simple_of_isMax`,
  `Papers.arxiv_2606_21104.eq_iff_nonempty_heapIso`: right-descent and maximal-vertex removal
  properties for `cs.heap w`.
* `Papers.arxiv_2606_21104.isLeftDescent_iff_exists_isMin_heap`,
  `Papers.arxiv_2606_21104.exists_isMin_heapIso_simple_mul`,
  `Papers.arxiv_2606_21104.ne_label_of_isMin_ne`,
  `Papers.arxiv_2606_21104.heapIso_simple_mul_of_isMin`: dual left-descent and minimal-vertex
  removal properties for `cs.heap w`.
* `Papers.arxiv_2606_21104.existsUnique_rightWeakLE_heapIso_subheap`,
  `Papers.arxiv_2606_21104.idealElement`: unique weak-right-order prefix corresponding to a
  labeled order ideal of `cs.heap w`.
* `Papers.arxiv_2606_21104.comparable_of_heap_label_eq`: comparability of distinct same-labeled
  vertices in `cs.heap w`.
* `Papers.arxiv_2606_21104.rightWeakLE_iff_exists_isLowerSet_heapIso`: characterization of
  the weak right interval `[1, w]` via labeled order ideals.
* `Papers.arxiv_2606_21104.IsCoveringChainAt`,
  `Papers.arxiv_2606_21104.maxCoveringChainLen`,
  `Papers.arxiv_2606_21104.IsMaxCoveringChainAt`,
  `Papers.arxiv_2606_21104.unique_isLowerSet_heapIso_of_rightWeakLE`: covering chains defined
  at a vertex and uniqueness of the labeled order ideal realizing `x ≤_R w`.

## Source correspondence

* Section 1 (`arXiv:2606.21104`, lines 206–273): `IsRightAngledCoxeterSystem`,
  `CoxeterSystem.HartRowleyConjecture`, `CoxeterSystem.HasAncestorProperty`,
  `CoxeterSystem.IsFullyCommutative`.
* Definitions 2.1–2.5 & Theorems 2.6–2.7:
  reused directly from `PaperLib.GroupTheory.Coxeter.FullyCommutative` (`LabeledHeap.Heap`,
  `LabeledHeap.HeapHom`, `LabeledHeap.HeapIso`, `CoxeterMatrix.wordHeap`, `CoxeterSystem.heap`,
  `CoxeterSystem.IsFullyCommutative.wordHeap_iso`,
  `CoxeterSystem.IsFullyCommutative.of_leftWeakLE_or_rightWeakLE`).
* Proposition 2.8: `isRightDescent_iff_exists_isMax_heap`,
  `exists_isMax_heapIso_mul_simple`, `ne_label_of_isMax_ne`,
  `heapIso_mul_simple_of_isMax`, `eq_iff_nonempty_heapIso`.
* Proposition 2.9: `isLeftDescent_iff_exists_isMin_heap`,
  `exists_isMin_heapIso_simple_mul`, `ne_label_of_isMin_ne`,
  `heapIso_simple_mul_of_isMin`.
* Proposition 2.10: `existsUnique_rightWeakLE_heapIso_subheap`,
  `idealElement`.
* Proposition 2.11: `comparable_of_heap_label_eq`.
* Proposition 2.12: `rightWeakLE_iff_exists_isLowerSet_heapIso`.
* Definitions 2.13–2.15 & Proposition 2.16 (`arXiv:2606.21104`, lines 442–469): `CovBy`,
  `IsCoveringChainAt`, `maxCoveringChainLen`,
  `IsMaxCoveringChainAt`, `unique_isLowerSet_heapIso_of_rightWeakLE` (excluding the length-0
  empty chain preserves `maxCoveringChainLen q ≥ 1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_21104

open CoxeterMatrix CoxeterSystem LabeledHeap

/-- A Coxeter system `cs : CoxeterSystem M W` is *right-angled* if its Coxeter matrix `M` is
right-angled (`M i j = 2` or `M i j = 0` for all `i ≠ j`). -/
def IsRightAngledCoxeterSystem {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (_cs : CoxeterSystem M W) : Prop :=
  M.IsRightAngled

theorem isRightAngledCoxeterSystem_def {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : IsRightAngledCoxeterSystem cs = M.IsRightAngled := (rfl)

@[simp, grind =]
theorem isRightAngledCoxeterSystem_iff {B W : Type*} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} : IsRightAngledCoxeterSystem cs ↔ M.IsRightAngled := Iff.rfl

section HeapOrderIdeals

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-! ### Auxiliary word-heap, weak-order, and descent lemmas -/

private lemma rightWeakLE_mul_simple_of_isRightDescent {w : W} {s : B}
    (hs : cs.IsRightDescent w s) : cs.RightWeakLE (w * cs.simple s) w := by
  have hlen := cs.isRightDescent_iff.mp hs
  have hmul : (w * cs.simple s)⁻¹ * w = cs.simple s := by
    rw [mul_inv_rev, cs.inv_simple, mul_assoc, inv_mul_cancel, mul_one]
  rw [cs.rightWeakLE_iff, hmul, cs.length_simple]
  omega

private lemma leftWeakLE_simple_mul_of_isLeftDescent {w : W} {s : B}
    (hs : cs.IsLeftDescent w s) : cs.LeftWeakLE (cs.simple s * w) w := by
  have hlen := cs.isLeftDescent_iff.mp hs
  have hmul : w * (cs.simple s * w)⁻¹ = cs.simple s := by
    rw [mul_inv_rev, cs.inv_simple, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [cs.leftWeakLE_iff, hmul, cs.length_simple]
  omega

private lemma exists_isMax_of_finite {P : Type*} [PartialOrder P] [Finite P] [Nonempty P] :
    ∃ q : P, IsMax q := by
  classical
  cases nonempty_fintype P
  obtain ⟨q, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun x : P ↦ (Finset.univ.filter fun z : P ↦ z ≤ x).card) Finset.univ_nonempty
  refine ⟨q, fun y hqy ↦ ?_⟩
  have hsub : (Finset.univ.filter fun z : P ↦ z ≤ q) ⊆
      (Finset.univ.filter fun z : P ↦ z ≤ y) := fun z hz ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.trans hqy⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (hmax y (Finset.mem_univ y))
  have hy_mem : y ∈ (Finset.univ.filter fun z : P ↦ z ≤ q) :=
    heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  exact (Finset.mem_filter.mp hy_mem).2

private lemma exists_isReduced_concat_of_isRightDescent {w : W} {s : B}
    (hs : cs.IsRightDescent w s) :
    ∃ pre : List B, cs.IsReduced (pre ++ [s]) ∧ cs.wordProd (pre ++ [s]) = w := by
  obtain ⟨pre, hpre, hprod⟩ := cs.exists_isReduced (w * cs.simple s)
  have hlen : cs.length (w * cs.simple s) + 1 = cs.length w := cs.isRightDescent_iff.mp hs
  have hprod' : cs.wordProd (pre ++ [s]) = w := by
    rw [cs.wordProd_append, cs.wordProd_singleton, ← hprod, mul_assoc, cs.simple_mul_simple_self,
      mul_one]
  refine ⟨pre, ?_, hprod'⟩
  rw [CoxeterSystem.IsReduced, hprod', List.length_append, List.length_singleton, ← hpre.eq,
    ← hprod, hlen]

private lemma exists_isReduced_cons_of_isLeftDescent {w : W} {s : B}
    (hs : cs.IsLeftDescent w s) :
    ∃ suf : List B, cs.IsReduced (s :: suf) ∧ cs.wordProd (s :: suf) = w := by
  obtain ⟨suf, hsuf, hprod⟩ := cs.exists_isReduced (cs.simple s * w)
  have hlen : cs.length (cs.simple s * w) + 1 = cs.length w := cs.isLeftDescent_iff.mp hs
  have hprod' : cs.wordProd (s :: suf) = w := by
    rw [cs.wordProd_cons, ← hprod, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
  refine ⟨suf, ?_, hprod'⟩
  rw [CoxeterSystem.IsReduced, hprod', List.length_cons, ← hsuf.eq, ← hprod, hlen]

private lemma exists_word_concat_of_exists_isMax_wordHeap {ω : List B} {s : B}
    (hex : ∃ q : M.wordHeap ω, IsMax q ∧ (M.wordHeap ω).label q = s) :
    ∃ pre : List B, M.CommEquivalent ω (pre ++ [s]) := by
  classical
  obtain ⟨q₀, hq₀_max, hq₀_lab⟩ := hex
  have hne : (Finset.univ.filter fun i : Fin ω.length ↦ ω[i] = s).Nonempty :=
    ⟨q₀.pos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀_lab⟩⟩
  let j := (Finset.univ.filter fun i : Fin ω.length ↦ ω[i] = s).max' hne
  have hj_mem := Finset.max'_mem (Finset.univ.filter fun i : Fin ω.length ↦ ω[i] = s) hne
  have hj_lab : ω[j] = s := (Finset.mem_filter.mp hj_mem).2
  have hcomm_suf : ∀ a ∈ ω.drop (j.1 + 1), M s a = 2 := by
    intro a ha
    rw [List.mem_iff_getElem] at ha
    obtain ⟨t, ht_lt, rfl⟩ := ha
    rw [List.length_drop] at ht_lt
    have hk_lt : j.1 + 1 + t < ω.length := by omega
    have hq₀_le : (q₀.pos : ℕ) ≤ (j : ℕ) :=
      Finset.le_max' _ q₀.pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀_lab⟩)
    let k : M.wordHeap ω := WordPos.ofFin ⟨j.1 + 1 + t, hk_lt⟩
    have hq₀k := M.eq_two_of_isMax_of_pos_lt (q := q₀) (k := k) hq₀_max (by dsimp [k]; omega)
    have hk_eq : (M.wordHeap ω).label k = ω[j.1 + 1 + t] := M.wordHeap_label ω k
    rw [hk_eq, hq₀_lab] at hq₀k
    simpa [List.getElem_drop] using hq₀k
  have hsplit : ω = ω.take j.1 ++ [s] ++ ω.drop (j.1 + 1) := by
    have h1 := List.take_append_drop j.1 ω
    have h2 : ω.drop j.1 = ω[j.1] :: ω.drop (j.1 + 1) := List.drop_eq_getElem_cons j.isLt
    have hj_lab' : ω[j.1] = s := hj_lab
    rw [h2, hj_lab'] at h1
    simpa [List.append_assoc] using h1.symm
  refine ⟨ω.take j.1 ++ ω.drop (j.1 + 1), ?_⟩
  conv_lhs => rw [hsplit]
  exact CommEquivalent.bubble_right (ω.take j.1) (ω.drop (j.1 + 1)) s hcomm_suf

private lemma exists_word_cons_of_exists_isMin_wordHeap {ω : List B} {s : B}
    (hex : ∃ p : M.wordHeap ω, IsMin p ∧ (M.wordHeap ω).label p = s) :
    ∃ suf : List B, M.CommEquivalent ω (s :: suf) := by
  classical
  obtain ⟨p₀, hp₀_min, hp₀_lab⟩ := hex
  have hne : (Finset.univ.filter fun i : Fin ω.length ↦ ω[i] = s).Nonempty :=
    ⟨p₀.pos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀_lab⟩⟩
  let j := (Finset.univ.filter fun i : Fin ω.length ↦ ω[i] = s).min' hne
  have hj_mem := Finset.min'_mem (Finset.univ.filter fun i : Fin ω.length ↦ ω[i] = s) hne
  have hj_lab : ω[j] = s := (Finset.mem_filter.mp hj_mem).2
  have hcomm_pre : ∀ a ∈ ω.take j.1, M a s = 2 := by
    intro a ha
    rw [List.mem_iff_getElem] at ha
    obtain ⟨t, ht_lt, rfl⟩ := ha
    rw [List.length_take] at ht_lt
    have hk_lt : t < ω.length := by omega
    have hle_p₀ : (j : ℕ) ≤ (p₀.pos : ℕ) :=
      Finset.min'_le _ p₀.pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀_lab⟩)
    let k : M.wordHeap ω := WordPos.ofFin ⟨t, hk_lt⟩
    have hkp := M.eq_two_of_isMin_of_pos_gt (p := p₀) (k := k) hp₀_min (by dsimp [k]; omega)
    have hk_eq : (M.wordHeap ω).label k = ω[t] := M.wordHeap_label ω k
    rw [hk_eq, hp₀_lab] at hkp
    simpa [List.getElem_take] using hkp
  have hsplit : ω = ω.take j.1 ++ [s] ++ ω.drop (j.1 + 1) := by
    have h1 := List.take_append_drop j.1 ω
    have h2 : ω.drop j.1 = ω[j.1] :: ω.drop (j.1 + 1) := List.drop_eq_getElem_cons j.isLt
    have hj_lab' : ω[j.1] = s := hj_lab
    rw [h2, hj_lab'] at h1
    simpa [List.append_assoc] using h1.symm
  refine ⟨ω.take j.1 ++ ω.drop (j.1 + 1), ?_⟩
  have hbub := CommEquivalent.bubble_left (M := M) (ω.take j.1) (ω.drop (j.1 + 1)) s hcomm_pre
  rw [← hsplit] at hbub
  simpa [List.append_assoc] using hbub

/-! ### Maximal vertices of `H(w)` and right descents -/

/-- For a fully commutative element `w`, `s` is a right descent of `w` if and only if
`cs.heap w` has a maximal vertex with label `s`. -/
theorem isRightDescent_iff_exists_isMax_heap {w : W} (hw : cs.IsFullyCommutative w) (s : B) :
    cs.IsRightDescent w s ↔ ∃ q : cs.heap w, IsMax q ∧ (cs.heap w).label q = s := by
  refine ⟨fun hs ↦ ?_, fun ⟨q, hq_max, hq_lab⟩ ↦ ?_⟩
  · obtain ⟨pre, hred, hprod⟩ := exists_isReduced_concat_of_isRightDescent hs
    obtain ⟨e⟩ := hw.heapIsoWordHeap hred hprod
    refine ⟨e.symm (M.wordHeapSnocMax pre s),
      e.symm.isMax_iff.mpr (M.isMax_wordHeapSnocMax pre s), ?_⟩
    rw [e.symm_label_apply, M.wordHeapSnocMax_label]
  · obtain ⟨ω, hred, hprod⟩ := cs.exists_isReduced w
    obtain ⟨e⟩ := hw.heapIsoWordHeap hred hprod.symm
    obtain ⟨pre, hcomm⟩ := exists_word_concat_of_exists_isMax_wordHeap
      ⟨e q, e.isMax_iff.mpr hq_max, by rw [e.label_apply, hq_lab]⟩
    have hred' : cs.IsReduced (pre ++ [s]) := (hcomm.isReduced_iff cs).mp hred
    have hprod' : cs.wordProd (pre ++ [s]) = w := (hcomm.wordProd_eq cs).symm.trans hprod.symm
    have hpre_red : cs.IsReduced pre := by simpa using hred'.take pre.length
    have hlen' : cs.length (cs.wordProd (pre ++ [s])) = pre.length + 1 := by
      rw [hred'.eq, List.length_append, List.length_singleton]
    rw [cs.isRightDescent_iff, ← hprod', hlen', cs.wordProd_append, cs.wordProd_singleton,
      mul_assoc, cs.simple_mul_simple_self, mul_one, hpre_red.eq]

/-- If `s` is a right descent of a fully commutative element `w`, then `w * cs.simple s` is
fully commutative and its heap is isomorphic to `cs.heap w` with a maximal `s`-labeled vertex
removed. -/
theorem exists_isMax_heapIso_mul_simple {w : W} (hw : cs.IsFullyCommutative w) {s : B}
    (hs : cs.IsRightDescent w s) :
    cs.IsFullyCommutative (w * cs.simple s) ∧
      ∃ q : cs.heap w, IsMax q ∧ (cs.heap w).label q = s ∧
        Nonempty (HeapIso (cs.heap (w * cs.simple s)) ((cs.heap w).subheap {q}ᶜ)) := by
  have hle : cs.RightWeakLE (w * cs.simple s) w := rightWeakLE_mul_simple_of_isRightDescent hs
  have hfc : cs.IsFullyCommutative (w * cs.simple s) := hw.of_rightWeakLE hle
  obtain ⟨pre, hred, hprod⟩ := exists_isReduced_concat_of_isRightDescent hs
  have hpre_red : cs.IsReduced pre := by simpa using hred.take pre.length
  have hpre_prod : cs.wordProd pre = w * cs.simple s := by
    rw [← hprod, cs.wordProd_append, cs.wordProd_singleton, mul_assoc, cs.simple_mul_simple_self,
      mul_one]
  obtain ⟨e₁⟩ := hw.heapIsoWordHeap hred hprod
  obtain ⟨e₂⟩ := hfc.heapIsoWordHeap hpre_red hpre_prod
  let q₀ := M.wordHeapSnocMax pre s
  let q : cs.heap w := e₁.symm q₀
  have hq_max : IsMax q := e₁.symm.isMax_iff.mpr (M.isMax_wordHeapSnocMax pre s)
  have hq_lab : (cs.heap w).label q = s := by
    rw [e₁.symm_label_apply, M.wordHeapSnocMax_label]
  have hsub : HeapIso ((M.wordHeap (pre ++ [s])).subheap {q₀}ᶜ) ((cs.heap w).subheap {q}ᶜ) :=
    e₁.symm.restrictSubheap {q₀}ᶜ {q}ᶜ fun x ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, q]
      exact ⟨fun h heq ↦ h (e₁.symm.toOrderIso.injective heq), fun h heq ↦ h (congrArg e₁.symm heq)⟩
  refine ⟨hfc, q, hq_max, hq_lab, ⟨(e₂.trans (M.wordHeapSnocSubheapIso pre s).symm).trans hsub⟩⟩

/-- Distinct maximal vertices of `cs.heap w` have distinct labels. -/
theorem ne_label_of_isMax_ne {w : W} (hw : cs.IsFullyCommutative w) {q₁ q₂ : cs.heap w}
    (hq₁ : IsMax q₁) (hq₂ : IsMax q₂) (hne : q₁ ≠ q₂) :
    (cs.heap w).label q₁ ≠ (cs.heap w).label q₂ := by
  intro hlab
  set r := (cs.heap w).label q₁
  have hr_desc : cs.IsRightDescent w r :=
    (isRightDescent_iff_exists_isMax_heap hw r).mpr ⟨q₁, hq₁, rfl⟩
  obtain ⟨_, q₃, hq₃_max, _, ⟨e⟩⟩ := exists_isMax_heapIso_mul_simple hw hr_desc
  have hq₁_eq : q₁ = q₃ := by
    by_contra h13
    have hq₁_mem : q₁ ∈ ({q₃}ᶜ : Set (cs.heap w)) := h13
    let hq₁_sub : (cs.heap w).subheap {q₃}ᶜ := ⟨q₁, hq₁_mem⟩
    have hmax_sub : IsMax hq₁_sub := fun y hy ↦ hq₁ hy
    have hr_desc' : cs.IsRightDescent (w * cs.simple r) r := by
      refine (isRightDescent_iff_exists_isMax_heap
        (hw.of_rightWeakLE (rightWeakLE_mul_simple_of_isRightDescent hr_desc)) r).mpr ?_
      refine ⟨e.symm hq₁_sub, e.symm.isMax_iff.mpr hmax_sub, ?_⟩
      rw [e.symm_label_apply, Heap.subheap_label]
    have hlen1 := cs.isRightDescent_iff.mp hr_desc
    have hlen2 := cs.isRightDescent_iff.mp hr_desc'
    rw [mul_assoc, cs.simple_mul_simple_self, mul_one] at hlen2
    omega
  subst hq₁_eq
  have hq₂_mem : q₂ ∈ ({q₁}ᶜ : Set (cs.heap w)) := Ne.symm hne
  let hq₂_sub : (cs.heap w).subheap {q₁}ᶜ := ⟨q₂, hq₂_mem⟩
  have hq₂_max_sub : IsMax hq₂_sub := fun y hy ↦ hq₂ hy
  have hr_desc₂ : cs.IsRightDescent (w * cs.simple r) r := by
    refine (isRightDescent_iff_exists_isMax_heap
      (hw.of_rightWeakLE (rightWeakLE_mul_simple_of_isRightDescent hr_desc)) r).mpr ?_
    refine ⟨e.symm hq₂_sub, e.symm.isMax_iff.mpr hq₂_max_sub, ?_⟩
    rw [e.symm_label_apply, Heap.subheap_label]
    exact hlab.symm
  have hlen1 := cs.isRightDescent_iff.mp hr_desc
  have hlen2 := cs.isRightDescent_iff.mp hr_desc₂
  rw [mul_assoc, cs.simple_mul_simple_self, mul_one] at hlen2
  omega

/-- If `q` is a maximal vertex of `cs.heap w` with label `s`, then `w * cs.simple s` is fully
commutative and `cs.heap (w * cs.simple s)` is isomorphic to `(cs.heap w).subheap {q}ᶜ`. -/
theorem heapIso_mul_simple_of_isMax {w : W} (hw : cs.IsFullyCommutative w) {q : cs.heap w}
    (hq : IsMax q) :
    cs.IsFullyCommutative (w * cs.simple ((cs.heap w).label q)) ∧
      Nonempty (HeapIso (cs.heap (w * cs.simple ((cs.heap w).label q)))
        ((cs.heap w).subheap {q}ᶜ)) := by
  set s := (cs.heap w).label q
  have hs : cs.IsRightDescent w s := (isRightDescent_iff_exists_isMax_heap hw s).mpr ⟨q, hq, rfl⟩
  obtain ⟨hfc, q₁, hq₁_max, hq₁_lab, hiso⟩ := exists_isMax_heapIso_mul_simple hw hs
  have heq : q = q₁ := by
    by_contra hne
    exact ne_label_of_isMax_ne hw hq hq₁_max hne hq₁_lab.symm
  exact ⟨hfc, heq ▸ hiso⟩

/-- Two fully commutative elements are equal if and only if their labeled heaps are
isomorphic. -/
theorem eq_iff_nonempty_heapIso {x y : W} (hx : cs.IsFullyCommutative x)
    (hy : cs.IsFullyCommutative y) :
    x = y ↔ Nonempty (HeapIso (cs.heap x) (cs.heap y)) := by
  refine ⟨fun h ↦ h ▸ ⟨HeapIso.refl (cs.heap x)⟩, fun ⟨e⟩ ↦ ?_⟩
  suffices H : ∀ (n : ℕ) (x y : W), cs.length x = n → cs.IsFullyCommutative x →
      cs.IsFullyCommutative y → Nonempty (HeapIso (cs.heap x) (cs.heap y)) → x = y from
    H (cs.length x) x y rfl hx hy ⟨e⟩
  intro n
  induction n with
  | zero =>
    intro x y hlen _ _ ⟨e⟩
    have hx1 : x = 1 := cs.length_eq_zero_iff.mp hlen
    have hy_card : Fintype.card (cs.heap y) = 0 := by
      rw [← e.card_eq, cs.card_heap, hlen]
    rw [cs.card_heap] at hy_card
    exact hx1.trans (cs.length_eq_zero_iff.mp hy_card).symm
  | succ n ih =>
    intro x y hlen hx hy ⟨e⟩
    have hcard : 0 < Fintype.card (cs.heap x) := by rw [cs.card_heap, hlen]; omega
    have : Nonempty (cs.heap x) := Fintype.card_pos_iff.mp hcard
    obtain ⟨q, hq_max⟩ := exists_isMax_of_finite (P := cs.heap x)
    set s := (cs.heap x).label q
    have heq_max : IsMax (e q) := e.isMax_iff.mpr hq_max
    have heq_lab : (cs.heap y).label (e q) = s := e.label_apply q
    obtain ⟨hxs_fc, ⟨exs⟩⟩ := heapIso_mul_simple_of_isMax hx hq_max
    obtain ⟨hys_fc, ⟨eys⟩⟩ := heapIso_mul_simple_of_isMax hy heq_max
    rw [heq_lab] at hys_fc eys
    have hsub_iso : HeapIso ((cs.heap x).subheap {q}ᶜ) ((cs.heap y).subheap {e q}ᶜ) :=
      e.restrictSubheap {q}ᶜ {e q}ᶜ fun z ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact ⟨fun h heq ↦ h (e.toOrderIso.injective heq), fun h heq ↦ h (congrArg e heq)⟩
    have hs_desc : cs.IsRightDescent x s :=
      (isRightDescent_iff_exists_isMax_heap hx s).mpr ⟨q, hq_max, rfl⟩
    have hxs_len : cs.length (x * cs.simple s) = n := by
      have := cs.isRightDescent_iff.mp hs_desc; omega
    have hmul_eq : x * cs.simple s = y * cs.simple s :=
      ih (x * cs.simple s) (y * cs.simple s) hxs_len hxs_fc hys_fc
        ⟨(exs.trans hsub_iso).trans eys.symm⟩
    exact mul_right_cancel hmul_eq

/-! ### Proposition 2.9: Minimal vertices of `H(w)` and left descents -/

/-- For a fully commutative element `w`, `s` is a left descent of `w` if and only if `cs.heap w`
has a minimal vertex with label `s`. -/
theorem isLeftDescent_iff_exists_isMin_heap {w : W} (hw : cs.IsFullyCommutative w) (s : B) :
    cs.IsLeftDescent w s ↔ ∃ p : cs.heap w, IsMin p ∧ (cs.heap w).label p = s := by
  refine ⟨fun hs ↦ ?_, fun ⟨p, hp_min, hp_lab⟩ ↦ ?_⟩
  · obtain ⟨suf, hred, hprod⟩ := exists_isReduced_cons_of_isLeftDescent hs
    obtain ⟨e⟩ := hw.heapIsoWordHeap hred hprod
    refine ⟨e.symm (M.wordHeapConsMin s suf),
      e.symm.isMin_iff.mpr (M.isMin_wordHeapConsMin s suf), ?_⟩
    rw [e.symm_label_apply, M.wordHeapConsMin_label]
  · obtain ⟨ω, hred, hprod⟩ := cs.exists_isReduced w
    obtain ⟨e⟩ := hw.heapIsoWordHeap hred hprod.symm
    obtain ⟨suf, hcomm⟩ := exists_word_cons_of_exists_isMin_wordHeap
      ⟨e p, e.isMin_iff.mpr hp_min, by rw [e.label_apply, hp_lab]⟩
    have hred' : cs.IsReduced (s :: suf) := (hcomm.isReduced_iff cs).mp hred
    have hprod' : cs.wordProd (s :: suf) = w := (hcomm.wordProd_eq cs).symm.trans hprod.symm
    have hsuf_red : cs.IsReduced suf := hred'.drop 1
    have hlen' : cs.length (cs.wordProd (s :: suf)) = suf.length + 1 := by
      rw [hred'.eq, List.length_cons]
    rw [cs.isLeftDescent_iff, ← hprod', hlen', cs.wordProd_cons, ← mul_assoc,
      cs.simple_mul_simple_self, one_mul, hsuf_red.eq]

/-- If `s` is a left descent of a fully commutative element `w`, then `cs.simple s * w` is
fully commutative and its heap is isomorphic to `cs.heap w` with a minimal `s`-labeled vertex
removed. -/
theorem exists_isMin_heapIso_simple_mul {w : W} (hw : cs.IsFullyCommutative w) {s : B}
    (hs : cs.IsLeftDescent w s) :
    cs.IsFullyCommutative (cs.simple s * w) ∧
      ∃ p : cs.heap w, IsMin p ∧ (cs.heap w).label p = s ∧
        Nonempty (HeapIso (cs.heap (cs.simple s * w)) ((cs.heap w).subheap {p}ᶜ)) := by
  have hle : cs.LeftWeakLE (cs.simple s * w) w := leftWeakLE_simple_mul_of_isLeftDescent hs
  have hfc : cs.IsFullyCommutative (cs.simple s * w) := hw.of_leftWeakLE hle
  obtain ⟨suf, hred, hprod⟩ := exists_isReduced_cons_of_isLeftDescent hs
  have hsuf_red : cs.IsReduced suf := hred.drop 1
  have hsuf_prod : cs.wordProd suf = cs.simple s * w := by
    rw [← hprod, cs.wordProd_cons, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
  obtain ⟨e₁⟩ := hw.heapIsoWordHeap hred hprod
  obtain ⟨e₂⟩ := hfc.heapIsoWordHeap hsuf_red hsuf_prod
  let p₀ := M.wordHeapConsMin s suf
  let p : cs.heap w := e₁.symm p₀
  have hp_min : IsMin p := e₁.symm.isMin_iff.mpr (M.isMin_wordHeapConsMin s suf)
  have hp_lab : (cs.heap w).label p = s := by
    rw [e₁.symm_label_apply, M.wordHeapConsMin_label]
  have hsub : HeapIso ((M.wordHeap (s :: suf)).subheap {p₀}ᶜ) ((cs.heap w).subheap {p}ᶜ) :=
    e₁.symm.restrictSubheap {p₀}ᶜ {p}ᶜ fun x ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, p]
      exact ⟨fun h heq ↦ h (e₁.symm.toOrderIso.injective heq), fun h heq ↦ h (congrArg e₁.symm heq)⟩
  refine ⟨hfc, p, hp_min, hp_lab, ⟨(e₂.trans (M.wordHeapConsSubheapIso s suf).symm).trans hsub⟩⟩

/-- Distinct minimal vertices of `cs.heap w` have distinct labels. -/
theorem ne_label_of_isMin_ne {w : W} (hw : cs.IsFullyCommutative w) {p₁ p₂ : cs.heap w}
    (hp₁ : IsMin p₁) (hp₂ : IsMin p₂) (hne : p₁ ≠ p₂) :
    (cs.heap w).label p₁ ≠ (cs.heap w).label p₂ := by
  intro hlab
  set r := (cs.heap w).label p₁
  have hr_desc : cs.IsLeftDescent w r :=
    (isLeftDescent_iff_exists_isMin_heap hw r).mpr ⟨p₁, hp₁, rfl⟩
  obtain ⟨_, p₃, hp₃_min, _, ⟨e⟩⟩ := exists_isMin_heapIso_simple_mul hw hr_desc
  have hp₁_eq : p₁ = p₃ := by
    by_contra h13
    have hp₁_mem : p₁ ∈ ({p₃}ᶜ : Set (cs.heap w)) := h13
    let hp₁_sub : (cs.heap w).subheap {p₃}ᶜ := ⟨p₁, hp₁_mem⟩
    have hmin_sub : IsMin hp₁_sub := fun y hy ↦ hp₁ hy
    have hr_desc' : cs.IsLeftDescent (cs.simple r * w) r := by
      refine (isLeftDescent_iff_exists_isMin_heap
        (hw.of_leftWeakLE (leftWeakLE_simple_mul_of_isLeftDescent hr_desc)) r).mpr ?_
      refine ⟨e.symm hp₁_sub, e.symm.isMin_iff.mpr hmin_sub, ?_⟩
      rw [e.symm_label_apply, Heap.subheap_label]
    have hlen1 := cs.isLeftDescent_iff.mp hr_desc
    have hlen2 := cs.isLeftDescent_iff.mp hr_desc'
    rw [← mul_assoc, cs.simple_mul_simple_self, one_mul] at hlen2
    omega
  subst hp₁_eq
  have hp₂_mem : p₂ ∈ ({p₁}ᶜ : Set (cs.heap w)) := Ne.symm hne
  let hp₂_sub : (cs.heap w).subheap {p₁}ᶜ := ⟨p₂, hp₂_mem⟩
  have hp₂_min_sub : IsMin hp₂_sub := fun y hy ↦ hp₂ hy
  have hr_desc₂ : cs.IsLeftDescent (cs.simple r * w) r := by
    refine (isLeftDescent_iff_exists_isMin_heap
      (hw.of_leftWeakLE (leftWeakLE_simple_mul_of_isLeftDescent hr_desc)) r).mpr ?_
    refine ⟨e.symm hp₂_sub, e.symm.isMin_iff.mpr hp₂_min_sub, ?_⟩
    rw [e.symm_label_apply, Heap.subheap_label]
    exact hlab.symm
  have hlen1 := cs.isLeftDescent_iff.mp hr_desc
  have hlen2 := cs.isLeftDescent_iff.mp hr_desc₂
  rw [← mul_assoc, cs.simple_mul_simple_self, one_mul] at hlen2
  omega

/-- If `p` is a minimal vertex of `cs.heap w` with label `s`, then `cs.simple s * w` is fully
commutative and `cs.heap (cs.simple s * w)` is isomorphic to `(cs.heap w).subheap {p}ᶜ`. -/
theorem heapIso_simple_mul_of_isMin {w : W} (hw : cs.IsFullyCommutative w) {p : cs.heap w}
    (hp : IsMin p) :
    cs.IsFullyCommutative (cs.simple ((cs.heap w).label p) * w) ∧
      Nonempty (HeapIso (cs.heap (cs.simple ((cs.heap w).label p) * w))
        ((cs.heap w).subheap {p}ᶜ)) := by
  set s := (cs.heap w).label p
  have hs : cs.IsLeftDescent w s := (isLeftDescent_iff_exists_isMin_heap hw s).mpr ⟨p, hp, rfl⟩
  obtain ⟨hfc, p₁, hp₁_min, hp₁_lab, hiso⟩ := exists_isMin_heapIso_simple_mul hw hs
  have heq : p = p₁ := by
    by_contra hne
    exact ne_label_of_isMin_ne hw hp hp₁_min hne hp₁_lab.symm
  exact ⟨hfc, heq ▸ hiso⟩

/-! ### Propositions 2.10–2.12: Labeled order ideals and weak right order intervals -/

/-- Every labeled order ideal `I` of `cs.heap w` (for `w` fully commutative) is realized by a
unique `x ≤_R w`. -/
theorem existsUnique_rightWeakLE_heapIso_subheap {w : W} (hw : cs.IsFullyCommutative w)
    {I : Set (cs.heap w)} (hI : IsLowerSet I) :
    ∃! x : W, cs.RightWeakLE x w ∧ cs.IsFullyCommutative x ∧
      Nonempty (HeapIso (cs.heap x) ((cs.heap w).subheap I)) := by
  classical
  suffices H : ∀ (n : ℕ) (w : W) (hw : cs.IsFullyCommutative w) (I : Set (cs.heap w)),
      IsLowerSet I → (Finset.univ.filter fun q : cs.heap w ↦ q ∉ I).card = n →
      ∃ x : W, cs.RightWeakLE x w ∧ cs.IsFullyCommutative x ∧
        Nonempty (HeapIso (cs.heap x) ((cs.heap w).subheap I)) by
    obtain ⟨x, hx⟩ := H (Finset.univ.filter fun q : cs.heap w ↦ q ∉ I).card w hw I hI rfl
    refine ⟨x, hx, fun y hy ↦ ?_⟩
    obtain ⟨ex⟩ := hx.2.2
    obtain ⟨ey⟩ := hy.2.2
    exact (eq_iff_nonempty_heapIso hy.2.1 hx.2.1).mpr ⟨ey.trans ex.symm⟩
  intro n
  induction n with
  | zero =>
    intro w hw I _ hcard
    have hI_univ : I = Set.univ := by
      ext q; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      by_contra hq
      have hpos : 0 < (Finset.univ.filter fun z : cs.heap w ↦ z ∉ I).card :=
        Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
      omega
    subst hI_univ
    exact ⟨w, cs.rightWeakLE_refl w, hw, ⟨(Heap.subheapUnivIso (cs.heap w)).symm⟩⟩
  | succ n ih =>
    intro w hw I hI hcard
    have hne : (Finset.univ.filter fun q : cs.heap w ↦ q ∉ I).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨q₀, hq₀_mem⟩ := hne
    have hq₀_not_I : q₀ ∉ I := (Finset.mem_filter.mp hq₀_mem).2
    have : Nonempty {q : cs.heap w // q ∉ I} := ⟨⟨q₀, hq₀_not_I⟩⟩
    obtain ⟨⟨q, hq_not_I⟩, hq_sub_max⟩ := exists_isMax_of_finite (P := {q : cs.heap w // q ∉ I})
    have hq_max : IsMax q := by
      intro y hqy
      by_cases hyI : y ∈ I
      · exact False.elim (hq_not_I (hI hqy hyI))
      · exact hq_sub_max (b := ⟨y, hyI⟩) hqy
    set s := (cs.heap w).label q
    have hs_desc : cs.IsRightDescent w s :=
      (isRightDescent_iff_exists_isMax_heap hw s).mpr ⟨q, hq_max, rfl⟩
    obtain ⟨hws_fc, ⟨ews⟩⟩ := heapIso_mul_simple_of_isMax hw hq_max
    let I' : Set (cs.heap (w * cs.simple s)) :=
      {z : cs.heap (w * cs.simple s) | (ews z).1 ∈ I}
    have hI' : IsLowerSet I' := fun a b hab hb ↦ hI (ews.le_iff_le.mpr hab) hb
    have hI_sub : I ⊆ ({q}ᶜ : Set (cs.heap w)) := fun z hz hzq ↦ hq_not_I (hzq ▸ hz)
    let J_sub : Set ((cs.heap w).subheap {q}ᶜ) := {y | y.1 ∈ I}
    have hJ_iso : HeapIso ((cs.heap w).subheap I) (((cs.heap w).subheap {q}ᶜ).subheap J_sub) := by
      have himg : Subtype.val '' J_sub = I := by
        ext z; refine ⟨?_, fun hz ↦ ⟨⟨z, hI_sub hz⟩, hz, rfl⟩⟩
        rintro ⟨y, hy, rfl⟩; exact hy
      exact (HeapIso.subheapCongr himg.symm).trans ((cs.heap w).subheapSubheapIso {q}ᶜ J_sub).symm
    have hrest : HeapIso ((cs.heap (w * cs.simple s)).subheap I')
        (((cs.heap w).subheap {q}ᶜ).subheap J_sub) :=
      ews.restrictSubheap I' J_sub fun _ ↦ Iff.rfl
    have hcard_eq : (Finset.univ.filter fun z : cs.heap (w * cs.simple s) ↦ z ∉ I').card + 1 =
        (Finset.univ.filter fun z : cs.heap w ↦ z ∉ I).card := by
      let f : {z : cs.heap (w * cs.simple s) // z ∉ I'} →
          {z : cs.heap w // z ∉ I ∧ z ≠ q} := fun z ↦
        ⟨(ews z.1).1, z.2, (ews z.1).2⟩
      have hf_bij : Function.Bijective f := by
        refine ⟨fun a b hab ↦ ?_, fun ⟨y, hyI, hyq⟩ ↦ ?_⟩
        · have hval : (ews a.1).1 = (ews b.1).1 :=
            congrArg (fun x : {z : cs.heap w // z ∉ I ∧ z ≠ q} ↦ x.1) hab
          exact Subtype.ext (ews.toOrderIso.injective (Subtype.ext hval))
        · let y_sub : (cs.heap w).subheap {q}ᶜ := ⟨y, hyq⟩
          have hy_apply : ews (ews.symm y_sub) = y_sub := ews.apply_symm_apply y_sub
          have hy_not_I' : ews.symm y_sub ∉ I' := by
            change (ews (ews.symm y_sub)).1 ∉ I
            rw [hy_apply]; exact hyI
          refine ⟨⟨ews.symm y_sub, hy_not_I'⟩, Subtype.ext ?_⟩
          change (ews (ews.symm y_sub)).1 = y
          rw [hy_apply]
      have hcard1 : (Finset.univ.filter fun z : cs.heap (w * cs.simple s) ↦ z ∉ I').card =
          (Finset.univ.filter fun z : cs.heap w ↦ z ∉ I ∧ z ≠ q).card := by
        simpa [Fintype.card_subtype] using Fintype.card_congr (Equiv.ofBijective f hf_bij)
      have hsplit_fin : (Finset.univ.filter fun z : cs.heap w ↦ z ∉ I) =
          insert q (Finset.univ.filter fun z : cs.heap w ↦ z ∉ I ∧ z ≠ q) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hzq : z = q
        · subst hzq; simp [hq_not_I]
        · simp [hzq]
      rw [hcard1, hsplit_fin, Finset.card_insert_of_notMem]
      simp
    obtain ⟨x, hx_le, hx_fc, ⟨ex⟩⟩ := ih (w * cs.simple s) hws_fc I' hI' (by omega)
    exact ⟨x, hx_le.trans (rightWeakLE_mul_simple_of_isRightDescent hs_desc), hx_fc,
      ⟨(ex.trans hrest).trans hJ_iso.symm⟩⟩

/-- The unique prefix `x ≤_R w` corresponding to a labeled order ideal `I` of `cs.heap w`. -/
noncomputable def idealElement {w : W} (hw : cs.IsFullyCommutative w)
    (I : Set (cs.heap w)) (hI : IsLowerSet I) : W :=
  (existsUnique_rightWeakLE_heapIso_subheap hw hI).choose

theorem idealElement_spec {w : W} (hw : cs.IsFullyCommutative w)
    (I : Set (cs.heap w)) (hI : IsLowerSet I) :
    cs.RightWeakLE (idealElement hw I hI) w ∧ cs.IsFullyCommutative (idealElement hw I hI) ∧
      Nonempty (HeapIso (cs.heap (idealElement hw I hI)) ((cs.heap w).subheap I)) :=
  (existsUnique_rightWeakLE_heapIso_subheap hw hI).choose_spec.1

theorem idealElement_rightWeakLE {w : W} (hw : cs.IsFullyCommutative w)
    (I : Set (cs.heap w)) (hI : IsLowerSet I) :
    cs.RightWeakLE (idealElement hw I hI) w :=
  (idealElement_spec hw I hI).1

theorem idealElement_isFullyCommutative {w : W} (hw : cs.IsFullyCommutative w)
    (I : Set (cs.heap w)) (hI : IsLowerSet I) :
    cs.IsFullyCommutative (idealElement hw I hI) :=
  (idealElement_spec hw I hI).2.1

theorem idealElement_heapIso {w : W} (hw : cs.IsFullyCommutative w)
    (I : Set (cs.heap w)) (hI : IsLowerSet I) :
    Nonempty (HeapIso (cs.heap (idealElement hw I hI)) ((cs.heap w).subheap I)) :=
  (idealElement_spec hw I hI).2.2

theorem idealElement_unique {w : W} (hw : cs.IsFullyCommutative w)
    {I : Set (cs.heap w)} (hI : IsLowerSet I) {x : W}
    (hx_le : cs.RightWeakLE x w) (hx_fc : cs.IsFullyCommutative x)
    (hx_iso : Nonempty (HeapIso (cs.heap x) ((cs.heap w).subheap I))) :
    x = idealElement hw I hI :=
  (existsUnique_rightWeakLE_heapIso_subheap hw hI).choose_spec.2 x ⟨hx_le, hx_fc, hx_iso⟩

/-- Distinct vertices of `cs.heap w` with the same label are comparable. -/
theorem comparable_of_heap_label_eq {w : W} (hw : cs.IsFullyCommutative w)
    {q₁ q₂ : cs.heap w} (hne : q₁ ≠ q₂)
    (hlab : (cs.heap w).label q₁ = (cs.heap w).label q₂) :
    q₁ ≤ q₂ ∨ q₂ ≤ q₁ := by
  by_contra hnot
  push Not at hnot
  have hJ : IsLowerSet (Set.Iic q₁ ∪ Set.Iic q₂) :=
    fun _ _ hab h ↦ h.imp (fun h1 ↦ hab.trans h1) (fun h2 ↦ hab.trans h2)
  set x := idealElement hw (Set.Iic q₁ ∪ Set.Iic q₂) hJ
  have hx_fc : cs.IsFullyCommutative x := idealElement_isFullyCommutative hw _ hJ
  obtain ⟨e⟩ := idealElement_heapIso hw (Set.Iic q₁ ∪ Set.Iic q₂) hJ
  have hq₁_mem : q₁ ∈ Set.Iic q₁ ∪ Set.Iic q₂ := Or.inl (le_refl q₁)
  have hq₂_mem : q₂ ∈ Set.Iic q₁ ∪ Set.Iic q₂ := Or.inr (le_refl q₂)
  let p₁ : (cs.heap w).subheap (Set.Iic q₁ ∪ Set.Iic q₂) := ⟨q₁, hq₁_mem⟩
  let p₂ : (cs.heap w).subheap (Set.Iic q₁ ∪ Set.Iic q₂) := ⟨q₂, hq₂_mem⟩
  have hp₁_max : IsMax p₁ := by
    rintro ⟨y, hy | hy⟩ hle
    · exact (le_antisymm hy hle).le
    · exact False.elim (hnot.1 (le_trans hle hy))
  have hp₂_max : IsMax p₂ := by
    rintro ⟨y, hy | hy⟩ hle
    · exact False.elim (hnot.2 (le_trans hle hy))
    · exact (le_antisymm hy hle).le
  have hep_ne : e.symm p₁ ≠ e.symm p₂ := fun heq ↦
    hne (congrArg Subtype.val (e.symm.toOrderIso.injective heq))
  have hep_lab : (cs.heap x).label (e.symm p₁) = (cs.heap x).label (e.symm p₂) := by
    rw [e.symm_label_apply, e.symm_label_apply, Heap.subheap_label, Heap.subheap_label]
    exact hlab
  exact ne_label_of_isMax_ne hx_fc (e.symm.isMax_iff.mpr hp₁_max)
    (e.symm.isMax_iff.mpr hp₂_max) hep_ne hep_lab

/-- For fully commutative `w`, `x ≤_R w` if and only if `x` is fully commutative and `cs.heap x`
is isomorphic to a labeled order ideal of `cs.heap w`. -/
theorem rightWeakLE_iff_exists_isLowerSet_heapIso {w : W} (hw : cs.IsFullyCommutative w)
    (x : W) :
    cs.RightWeakLE x w ↔ cs.IsFullyCommutative x ∧
      ∃ I : Set (cs.heap w), IsLowerSet I ∧
        Nonempty (HeapIso (cs.heap x) ((cs.heap w).subheap I)) := by
  refine ⟨fun hxw ↦ ⟨hw.of_rightWeakLE hxw, ?_⟩, fun ⟨hx_fc, I, hI, ⟨e⟩⟩ ↦ ?_⟩
  · suffices H : ∀ (n : ℕ) (x w : W), cs.length w - cs.length x = n →
        cs.IsFullyCommutative w → cs.RightWeakLE x w →
        ∃ I : Set (cs.heap w), IsLowerSet I ∧
          Nonempty (HeapIso (cs.heap x) ((cs.heap w).subheap I)) from
      H (cs.length w - cs.length x) x w rfl hw hxw
    intro n
    induction n with
    | zero =>
      intro x w hdiff hw hxw
      have hlen_le : cs.length x ≤ cs.length w := hxw.length_le
      have hlen_eq : cs.length x = cs.length w := by omega
      have hsum := cs.rightWeakLE_iff.mp hxw
      have hxw_eq : x = w := inv_mul_eq_one.mp (cs.length_eq_zero_iff.mp (by omega))
      subst hxw_eq
      exact ⟨Set.univ, isLowerSet_univ, ⟨(Heap.subheapUnivIso (cs.heap x)).symm⟩⟩
    | succ n ih =>
      intro x w hdiff hw hxw
      have hlen_le : cs.length x ≤ cs.length w := hxw.length_le
      have hne : x⁻¹ * w ≠ 1 := fun h ↦ by
        have : x = w := inv_mul_eq_one.mp h; subst this; omega
      obtain ⟨s, hs⟩ := cs.exists_rightDescent_of_ne_one hne
      have hws_desc : cs.IsRightDescent w s := by
        rw [cs.isRightDescent_iff]
        have hsum := cs.rightWeakLE_iff.mp hxw
        have h1 := cs.isRightDescent_iff.mp hs
        have htri1 : cs.length (w * cs.simple s) ≤
            cs.length x + cs.length (x⁻¹ * w * cs.simple s) := by
          simpa [mul_assoc] using cs.length_mul_le x (x⁻¹ * w * cs.simple s)
        have htri2 : cs.length w ≤ cs.length (w * cs.simple s) + 1 := by
          have := cs.length_mul_le (w * cs.simple s) (cs.simple s)
          rw [mul_assoc, cs.simple_mul_simple_self, mul_one, cs.length_simple] at this
          exact this
        omega
      have hx_ws : cs.RightWeakLE x (w * cs.simple s) := by
        rw [cs.rightWeakLE_iff] at hxw ⊢
        have h1 := cs.isRightDescent_iff.mp hs
        have h2 := cs.isRightDescent_iff.mp hws_desc
        have hassoc : x⁻¹ * (w * cs.simple s) = x⁻¹ * w * cs.simple s := by group
        rw [hassoc]
        omega
      obtain ⟨hws_fc, q, hq_max, _, ⟨ews⟩⟩ := exists_isMax_heapIso_mul_simple hw hws_desc
      have hws_len := cs.isRightDescent_iff.mp hws_desc
      obtain ⟨I', hI', ⟨ex⟩⟩ := ih x (w * cs.simple s) (by omega) hws_fc hx_ws
      let I : Set (cs.heap w) := Subtype.val '' (ews '' I')
      have hI_compl : IsLowerSet ({q}ᶜ : Set (cs.heap w)) := hq_max.isLowerSet_compl_singleton
      have hI : IsLowerSet I := by
        rintro a b hab ⟨y, ⟨z, hzI', rfl⟩, rfl⟩
        have hb_ne : b ≠ q := fun hbq ↦ hI_compl (hbq ▸ hab) (ews z).2 rfl
        have hle_sub : (⟨b, hb_ne⟩ : (cs.heap w).subheap {q}ᶜ) ≤ ews z := hab
        refine ⟨⟨b, hb_ne⟩, ⟨ews.symm ⟨b, hb_ne⟩, ?_, ews.apply_symm_apply _⟩, rfl⟩
        exact hI' (by simpa using ews.symm.le_iff_le.mpr hle_sub) hzI'
      have hsub_iso : HeapIso (((cs.heap w).subheap {q}ᶜ).subheap (ews '' I'))
          ((cs.heap w).subheap I) :=
        (cs.heap w).subheapSubheapIso {q}ᶜ (ews '' I')
      have hrest : HeapIso ((cs.heap (w * cs.simple s)).subheap I')
          (((cs.heap w).subheap {q}ᶜ).subheap (ews '' I')) :=
        ews.restrictSubheap I' (ews '' I') fun z ↦
          ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨w', hw', heq⟩ ↦ ews.toOrderIso.injective heq ▸ hw'⟩
      exact ⟨I, hI, ⟨(ex.trans hrest).trans hsub_iso⟩⟩
  · obtain ⟨e₀⟩ := idealElement_heapIso hw I hI
    have heq : x = idealElement hw I hI :=
      (eq_iff_nonempty_heapIso hx_fc (idealElement_isFullyCommutative hw I hI)).mpr
        ⟨e.trans e₀.symm⟩
    rw [heq]
    exact idealElement_rightWeakLE hw I hI

/-! ### Definitions 2.13–2.15 & Proposition 2.16: Covering chains and ideal uniqueness -/

/-- A *covering chain defined at `q`* in a partial order `P` is a nonempty list `l : List P`
whose consecutive entries satisfy the covering relation (`· ⋖ ·`, `CovBy`) and whose last entry is
`q` (`l.getLast? = some q`). Its length is `l.length`; the minimal covering chain defined at `q`
is `[q]`, of length `1`. -/
def IsCoveringChainAt {P : Type*} [PartialOrder P] (q : P) (l : List P) : Prop :=
  l.IsChain (· ⋖ ·) ∧ l.getLast? = some q

theorem isCoveringChainAt_def {P : Type*} [PartialOrder P] (q : P) (l : List P) :
    IsCoveringChainAt q l = (l.IsChain (· ⋖ ·) ∧ l.getLast? = some q) := (rfl)

@[simp, grind =]
theorem isCoveringChainAt_iff {P : Type*} [PartialOrder P] {q : P} {l : List P} :
    IsCoveringChainAt q l ↔ l.IsChain (· ⋖ ·) ∧ l.getLast? = some q := Iff.rfl

/-- Maximum length of a covering chain defined at `q` in a partial order `P`. -/
noncomputable def maxCoveringChainLen {P : Type*} [PartialOrder P] (q : P) : ℕ :=
  sSup {n : ℕ | ∃ l : List P, IsCoveringChainAt q l ∧ l.length = n}

theorem maxCoveringChainLen_def {P : Type*} [PartialOrder P] (q : P) :
    maxCoveringChainLen q =
      sSup {n : ℕ | ∃ l : List P, IsCoveringChainAt q l ∧ l.length = n} := (rfl)

/-- A covering chain defined at `q` of maximal length (among covering chains defined at `q`). -/
def IsMaxCoveringChainAt {P : Type*} [PartialOrder P] (q : P) (l : List P) : Prop :=
  IsCoveringChainAt q l ∧ l.length = maxCoveringChainLen q

theorem isMaxCoveringChainAt_def {P : Type*} [PartialOrder P] (q : P) (l : List P) :
    IsMaxCoveringChainAt q l =
      (IsCoveringChainAt q l ∧ l.length = maxCoveringChainLen q) := (rfl)

@[simp, grind =]
theorem isMaxCoveringChainAt_iff {P : Type*} [PartialOrder P] {q : P} {l : List P} :
    IsMaxCoveringChainAt q l ↔
      IsCoveringChainAt q l ∧ l.length = maxCoveringChainLen q := Iff.rfl

private lemma isChain_map_rel {α β : Type*} {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (f : α → β) (hf : ∀ {a b}, r₁ a b → r₂ (f a) (f b)) {l : List α} (hl : l.IsChain r₁) :
    (l.map f).IsChain r₂ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.map_cons, List.isChain_cons_cons] at hl ⊢
      exact ⟨hf hl.1, ih hl.2⟩

private lemma isChain_covBy_lt {P : Type*} [PartialOrder P] {l : List P}
    (hl : l.IsChain (· ⋖ ·)) : l.IsChain (· < ·) := by
  simpa using isChain_map_rel id (fun h ↦ h.lt) hl

private lemma isChain_lt_le_of_mem {P : Type*} [PartialOrder P] :
    ∀ (m : List P) (x : P), (x :: m).IsChain (· < ·) → ∀ y ∈ x :: m, x ≤ y
  | [], x, _, y, hy => by simp only [List.mem_singleton] at hy; exact hy ▸ le_rfl
  | c :: m, x, hx, y, hy => by
    rw [List.isChain_cons_cons] at hx
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact le_rfl
    · exact hx.1.le.trans (isChain_lt_le_of_mem m c hx.2 y hy')

private lemma isChain_lt_nodup {P : Type*} [PartialOrder P] {l : List P}
    (hl : l.IsChain (· < ·)) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.isChain_cons_cons] at hl
      rw [List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih hl.2⟩
      exact not_lt_of_ge (isChain_lt_le_of_mem l b hl.2 a hmem) hl.1

private lemma isChain_le_of_mem_of_getLast {P : Type*} [PartialOrder P] {l : List P}
    (hl : l.IsChain (· < ·)) {q : P} (hlast : l.getLast? = some q) {x : P} (hx : x ∈ l) :
    x ≤ q := by
  induction l generalizing x with
  | nil => simp at hx
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      simp only [List.mem_singleton] at hx
      subst hlast hx; exact le_rfl
    | cons b l =>
      rw [List.isChain_cons_cons] at hl
      simp only [List.getLast?_cons_cons] at hlast
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hl.1.le.trans (ih hl.2 hlast List.mem_cons_self)
      · exact ih hl.2 hlast hx'

private lemma maxCoveringChainLen_set_bddAbove {P : Type*} [PartialOrder P] [Finite P]
    (q : P) :
    BddAbove {n : ℕ | ∃ l : List P, IsCoveringChainAt q l ∧ l.length = n} := by
  cases nonempty_fintype P
  refine ⟨Fintype.card P, ?_⟩
  rintro n ⟨l, hl, rfl⟩
  exact (isChain_lt_nodup (isChain_covBy_lt (isCoveringChainAt_iff.mp hl).1)).length_le_card

private lemma maxCoveringChainLen_set_nonempty {P : Type*} [PartialOrder P] (q : P) :
    {n : ℕ | ∃ l : List P, IsCoveringChainAt q l ∧ l.length = n}.Nonempty :=
  ⟨1, [q], isCoveringChainAt_iff.mpr ⟨List.isChain_singleton q, rfl⟩, rfl⟩

/-- Every element `q` of a finite partial order `P` admits a maximal covering chain defined at
`q`. -/
theorem exists_isMaxCoveringChainAt {P : Type*} [PartialOrder P] [Finite P] (q : P) :
    ∃ l : List P, IsMaxCoveringChainAt q l := by
  obtain ⟨l, hl, hlen⟩ := Nat.sSup_mem
    (maxCoveringChainLen_set_nonempty q) (maxCoveringChainLen_set_bddAbove q)
  rw [← maxCoveringChainLen_def] at hlen
  exact ⟨l, isMaxCoveringChainAt_iff.mpr ⟨hl, hlen⟩⟩

/-- If `b` covers `a` (`a ⋖ b`) in a finite partial order `P`, then
`maxCoveringChainLen a < maxCoveringChainLen b`. -/
theorem maxCoveringChainLen_lt_of_covBy {P : Type*} [PartialOrder P] [Finite P] {a b : P}
    (hab : a ⋖ b) : maxCoveringChainLen a < maxCoveringChainLen b := by
  obtain ⟨l, hl⟩ := exists_isMaxCoveringChainAt a
  rw [isMaxCoveringChainAt_iff, isCoveringChainAt_iff] at hl
  have hchain' : (l ++ [b]).IsChain (· ⋖ ·) := by
    rw [List.isChain_append]
    refine ⟨hl.1.1, List.isChain_singleton b, fun x hx y hy ↦ ?_⟩
    rw [hl.1.2, Option.mem_some_iff] at hx
    rw [List.head?_singleton, Option.mem_some_iff] at hy
    subst hx hy
    exact hab
  have hlast' : (l ++ [b]).getLast? = some b := by simp
  have hmem' : (l ++ [b]).length ∈
      {n : ℕ | ∃ l' : List P, IsCoveringChainAt b l' ∧ l'.length = n} :=
    ⟨l ++ [b], isCoveringChainAt_iff.mpr ⟨hchain', hlast'⟩, rfl⟩
  have hle := le_csSup (maxCoveringChainLen_set_bddAbove b) hmem'
  rw [← maxCoveringChainLen_def, List.length_append, List.length_singleton, hl.2] at hle
  omega

/-- Strict monotonicity of `maxCoveringChainLen` on a finite partial order `P`. -/
theorem maxCoveringChainLen_lt_of_lt {P : Type*} [PartialOrder P] [Finite P] {p q : P}
    (hpq : p < q) : maxCoveringChainLen p < maxCoveringChainLen q := by
  classical
  cases nonempty_fintype P
  suffices H : ∀ (k : ℕ) (p q : P),
      (Finset.univ.filter fun x : P ↦ p ≤ x ∧ x ≤ q).card = k → p < q →
      maxCoveringChainLen p < maxCoveringChainLen q from
    H (Finset.univ.filter fun x : P ↦ p ≤ x ∧ x ≤ q).card p q rfl hpq
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p q hk hpq
    let S := {x : P // p ≤ x ∧ x < q}
    have : Nonempty S := ⟨⟨p, le_rfl, hpq⟩⟩
    obtain ⟨⟨z, hpz, hzq⟩, hz_max⟩ := exists_isMax_of_finite (P := S)
    have hz_cov : z ⋖ q := by
      refine ⟨hzq, fun c hzc hcq ↦ ?_⟩
      have hc_mem : p ≤ c ∧ c < q := ⟨hpz.trans hzc.le, hcq⟩
      have hle := hz_max (b := ⟨c, hc_mem⟩) hzc.le
      exact not_lt_of_ge hle hzc
    have hzq_len : maxCoveringChainLen z < maxCoveringChainLen q :=
      maxCoveringChainLen_lt_of_covBy hz_cov
    rcases eq_or_lt_of_le hpz with rfl | hpz_lt
    · exact hzq_len
    · have hsub_le : (Finset.univ.filter fun x : P ↦ p ≤ x ∧ x ≤ z) ⊆
          (Finset.univ.filter fun x : P ↦ p ≤ x ∧ x ≤ q) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, hx.2.trans hzq.le⟩
      have hnot_le : ¬ (Finset.univ.filter fun x : P ↦ p ≤ x ∧ x ≤ q) ⊆
          (Finset.univ.filter fun x : P ↦ p ≤ x ∧ x ≤ z) := by
        intro hrev
        have hmem := hrev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq.le, le_rfl⟩)
        exact not_lt_of_ge (Finset.mem_filter.mp hmem).2.2 hzq
      have hcard_lt : (Finset.univ.filter fun x : P ↦ p ≤ x ∧ x ≤ z).card < k :=
        hk ▸ Finset.card_lt_card (lt_of_le_not_ge hsub_le hnot_le)
      exact (ih _ hcard_lt p z rfl hpz_lt).trans hzq_len

/-- Maximal covering chain lengths in the subheap on a lower set `I` of a finite heap `H` agree
with those in `H`. -/
theorem maxCoveringChainLen_subheap_eq {α : Type*} {H : Heap α} [Finite H]
    {I : Set H} (hI : IsLowerSet I) (q : H.subheap I) :
    maxCoveringChainLen q = maxCoveringChainLen (q.1 : H) := by
  have : Finite (H.subheap I) := Subtype.finite
  apply le_antisymm
  · obtain ⟨l, hl⟩ := exists_isMaxCoveringChainAt q
    rw [isMaxCoveringChainAt_iff, isCoveringChainAt_iff] at hl
    let f : H.subheap I → H := Subtype.val
    have hchain' : (l.map f).IsChain (· ⋖ ·) :=
      isChain_map_rel f (fun h ↦ hI.subheap_covBy_iff.mp h) hl.1.1
    have hlast' : (l.map f).getLast? = some (f q) := by
      rw [List.getLast?_map, hl.1.2]; rfl
    have hmem' : (l.map f).length ∈
        {n : ℕ | ∃ l' : List H, IsCoveringChainAt (f q) l' ∧ l'.length = n} :=
      ⟨l.map f, isCoveringChainAt_iff.mpr ⟨hchain', hlast'⟩, rfl⟩
    have hle := le_csSup (maxCoveringChainLen_set_bddAbove (f q)) hmem'
    rw [← maxCoveringChainLen_def, List.length_map, hl.2] at hle
    exact hle
  · obtain ⟨l, hl⟩ := exists_isMaxCoveringChainAt (q.1 : H)
    rw [isMaxCoveringChainAt_iff, isCoveringChainAt_iff] at hl
    have hmem_I : ∀ x ∈ l, x ∈ I := fun x hx ↦
      hI (isChain_le_of_mem_of_getLast (isChain_covBy_lt hl.1.1) hl.1.2 hx) q.2
    let f : H.subheap I → H := Subtype.val
    let l' : List (H.subheap I) := l.pmap (fun x hx ↦ (⟨x, hx⟩ : H.subheap I)) hmem_I
    have hmap : l'.map f = l := by
      change (l.pmap (fun x hx ↦ (⟨x, hx⟩ : {x // x ∈ I})) hmem_I).map Subtype.val = l
      rw [List.map_pmap]
      exact (List.pmap_eq_map hmem_I).trans (List.map_id l)
    have hchain' : l'.IsChain (· ⋖ ·) := by
      suffices G : ∀ (m : List (H.subheap I)), (m.map f).IsChain (· ⋖ ·) →
          m.IsChain (· ⋖ ·) from G l' (hmap ▸ hl.1.1)
      intro m hm
      induction m with
      | nil => simp
      | cons a m ihm =>
        cases m with
        | nil => simp
        | cons b m =>
          simp only [List.map_cons, List.isChain_cons_cons] at hm ⊢
          exact ⟨hI.subheap_covBy_iff.mpr hm.1, ihm hm.2⟩
    have hlast' : l'.getLast? = some q := by
      have hgl := congrArg List.getLast? hmap
      rw [List.getLast?_map, hl.1.2] at hgl
      rcases hq' : l'.getLast? with - | r
      · simp [hq'] at hgl
      · rw [hq', Option.map_some, Option.some.injEq] at hgl
        exact congrArg some (Subtype.ext hgl)
    have hmem' : l'.length ∈
        {n : ℕ | ∃ m : List (H.subheap I), IsCoveringChainAt q m ∧ m.length = n} :=
      ⟨l', isCoveringChainAt_iff.mpr ⟨hchain', hlast'⟩, rfl⟩
    have hle := le_csSup (maxCoveringChainLen_set_bddAbove q) hmem'
    rw [← maxCoveringChainLen_def, ← List.length_map (f := f), hmap, hl.2] at hle
    exact hle

/-- Heap isomorphisms preserve `maxCoveringChainLen`. -/
theorem maxCoveringChainLen_heapIso {α : Type*} {H₁ : Heap α} {H₂ : Heap α}
    [Finite H₁] [Finite H₂] (e : HeapIso H₁ H₂) (q : H₁) :
    maxCoveringChainLen (e q) = maxCoveringChainLen q := by
  apply le_antisymm
  · obtain ⟨l, hl⟩ := exists_isMaxCoveringChainAt (e q)
    rw [isMaxCoveringChainAt_iff, isCoveringChainAt_iff] at hl
    have hchain' : (l.map e.symm).IsChain (· ⋖ ·) :=
      isChain_map_rel e.symm (fun h ↦ e.symm.covBy_iff.mpr h) hl.1.1
    have hlast' : (l.map e.symm).getLast? = some q := by
      rw [List.getLast?_map, hl.1.2]; simp
    have hmem' : (l.map e.symm).length ∈
        {n : ℕ | ∃ l' : List H₁, IsCoveringChainAt q l' ∧ l'.length = n} :=
      ⟨l.map e.symm, isCoveringChainAt_iff.mpr ⟨hchain', hlast'⟩, rfl⟩
    have hle := le_csSup (maxCoveringChainLen_set_bddAbove q) hmem'
    rw [← maxCoveringChainLen_def, List.length_map, hl.2] at hle
    exact hle
  · obtain ⟨l, hl⟩ := exists_isMaxCoveringChainAt q
    rw [isMaxCoveringChainAt_iff, isCoveringChainAt_iff] at hl
    have hchain' : (l.map e).IsChain (· ⋖ ·) :=
      isChain_map_rel e (fun h ↦ e.covBy_iff.mpr h) hl.1.1
    have hlast' : (l.map e).getLast? = some (e q) := by
      rw [List.getLast?_map, hl.1.2]; rfl
    have hmem' : (l.map e).length ∈
        {n : ℕ | ∃ l' : List H₂, IsCoveringChainAt (e q) l' ∧ l'.length = n} :=
      ⟨l.map e, isCoveringChainAt_iff.mpr ⟨hchain', hlast'⟩, rfl⟩
    have hle := le_csSup (maxCoveringChainLen_set_bddAbove (e q)) hmem'
    rw [← maxCoveringChainLen_def, List.length_map, hl.2] at hle
    exact hle

/-- If `cs.RightWeakLE x w` with `w` fully commutative, then `x` is fully commutative and there
exists a unique labeled order ideal `I` of `cs.heap w` such that `cs.heap x` is isomorphic to
`(cs.heap w).subheap I`. -/
theorem unique_isLowerSet_heapIso_of_rightWeakLE {w : W} (hw : cs.IsFullyCommutative w)
    {x : W} (hxw : cs.RightWeakLE x w) :
    cs.IsFullyCommutative x ∧
      ∃! I : Set (cs.heap w), IsLowerSet I ∧
        Nonempty (HeapIso (cs.heap x) ((cs.heap w).subheap I)) := by
  classical
  obtain ⟨hx_fc, I, hI, ⟨eI⟩⟩ := (rightWeakLE_iff_exists_isLowerSet_heapIso hw x).mp hxw
  refine ⟨hx_fc, I, ⟨hI, ⟨eI⟩⟩, fun J ⟨hJ, ⟨eJ⟩⟩ ↦ ?_⟩
  by_contra hIJ
  have hsub_or : ¬ I ⊆ J ∨ ¬ J ⊆ I := by
    by_contra hboth; push Not at hboth; exact hIJ (Set.Subset.antisymm hboth.2 hboth.1)
  suffices H : ∀ {A B_set : Set (cs.heap w)}, IsLowerSet A → IsLowerSet B_set →
      HeapIso (cs.heap x) ((cs.heap w).subheap A) →
      HeapIso (cs.heap x) ((cs.heap w).subheap B_set) →
      ¬ A ⊆ B_set → False from
    hsub_or.elim (H hI hJ eI eJ) (H hJ hI eJ eI)
  intro A B_set hA hB eA eB hnot_sub
  rw [Set.not_subset] at hnot_sub
  obtain ⟨q₀, hq₀A, hq₀B⟩ := hnot_sub
  have : Nonempty {q : cs.heap w // q ∈ A ∧ q ∉ B_set} := ⟨⟨q₀, hq₀A, hq₀B⟩⟩
  obtain ⟨⟨qA, hqA_in_A, hqA_not_B⟩, _⟩ :=
    exists_isMax_of_finite (P := {q : cs.heap w // q ∈ A ∧ q ∉ B_set})
  have : Finite ((cs.heap w).subheap A) := Subtype.finite
  have : Finite ((cs.heap w).subheap B_set) := Subtype.finite
  let φ : HeapIso ((cs.heap w).subheap A) ((cs.heap w).subheap B_set) := eA.symm.trans eB
  let qB_sub : (cs.heap w).subheap B_set := φ ⟨qA, hqA_in_A⟩
  have hlab_eq : (cs.heap w).label qA = (cs.heap w).label qB_sub.1 :=
    (φ.label_apply ⟨qA, hqA_in_A⟩).symm
  have hne_q : qA ≠ qB_sub.1 := fun heq ↦ hqA_not_B (heq ▸ qB_sub.2)
  have hlt_q : qB_sub.1 < qA := by
    rcases comparable_of_heap_label_eq hw hne_q hlab_eq with hle | hle
    · exact False.elim (hqA_not_B (hB hle qB_sub.2))
    · exact lt_of_le_of_ne hle (Ne.symm hne_q)
  have hlenA : maxCoveringChainLen (⟨qA, hqA_in_A⟩ : (cs.heap w).subheap A) =
      maxCoveringChainLen qA :=
    maxCoveringChainLen_subheap_eq hA ⟨qA, hqA_in_A⟩
  have hlenB : maxCoveringChainLen qB_sub = maxCoveringChainLen qB_sub.1 :=
    maxCoveringChainLen_subheap_eq hB qB_sub
  have hlen_iso : maxCoveringChainLen qB_sub =
      maxCoveringChainLen (⟨qA, hqA_in_A⟩ : (cs.heap w).subheap A) :=
    maxCoveringChainLen_heapIso φ ⟨qA, hqA_in_A⟩
  have hlt_len := maxCoveringChainLen_lt_of_lt hlt_q
  omega

end HeapOrderIdeals

end Papers.arxiv_2606_21104
