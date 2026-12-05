module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kratsch, "A faster polynomial-space
   algorithm for Hamiltonian cycle parameterized by treedepth", arXiv:2603.24492v1,
   https://arxiv.org/abs/2603.24492v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2603_24492.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.Hall.Finite

/-!
# Bipartite Partial Cycle Covers and the `2 ^ p` Matching Correspondence

This module formalizes the combinatorial cancellation argument of Section 5
(`\label{section:applications}`, `main.tex:640-661`) of Stefan Kratsch, *"A faster
polynomial-space algorithm for Hamiltonian cycle parameterized by treedepth"* (`arXiv:2603.24492`):

* Every ordered pair of consistent matchings forms a partial cycle cover
  (`IsConsistentMatchingPair.isPartialCycleCover`).
* In a bipartite graph `G`, every partial cycle cover `C` with `p` cycles corresponds to exactly
  `2 ^ p` ordered pairs `(M₁, M₂)` of consistent matchings with `M₁ ∪ M₂ = C`
  (`exists_consistentMatchingPair_of_isBipartite`, `card_consistentMatchingPairs_with_union_eq`,
  `card_consistentMatchingPairs_eq_sum_two_pow`).
* Counting `|ℳ_{W, ℓ}|` modulo `2 ^ (k + 1)` yields zero false positives when `𝒞_{k, ℓ} = ∅`
  (`two_pow_dvd_card_consistentMatchingPairs_of_empty`) and detects any unique-weight solution
  `C* ∈ 𝒞_{k, ℓ}` (`not_two_pow_dvd_card_consistentMatchingPairs_of_unique_weight`).
-/

public section

namespace Papers.arxiv_2603_24492

open Finset

/-! ### Part 1: Bipartite partial cycle covers and the `2 ^ p` matching correspondence -/

section BipartiteCycleCovers

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The union of two consistent matchings in `G` is a partial cycle cover in `G`. -/
theorem IsConsistentMatchingPair.isPartialCycleCover {M₁ M₂ : Finset (Sym2 V)}
    (h : IsConsistentMatchingPair G M₁ M₂) : IsPartialCycleCover G (M₁ ∪ M₂) := by
  refine ⟨union_subset h.1.1 h.2.1.1, fun v => ?_⟩
  rw [edgeDeg_union_disjoint h.2.2.1]
  by_cases hv : v ∈ edgeVerts M₁
  · have hv₂ : v ∈ edgeVerts M₂ := h.2.2.2 ▸ hv
    rw [edgeDeg_eq_one_of_isMatching h.1 hv, edgeDeg_eq_one_of_isMatching h.2.1 hv₂]
    exact Or.inr rfl
  · have hv₂ : v ∉ edgeVerts M₂ := h.2.2.2 ▸ hv
    rw [edgeDeg_eq_zero_iff.mpr hv, edgeDeg_eq_zero_iff.mpr hv₂]
    exact Or.inl rfl

theorem IsConsistentMatchingPair.edgeVerts_union_eq {M₁ M₂ : Finset (Sym2 V)}
    (h : IsConsistentMatchingPair G M₁ M₂) : edgeVerts (M₁ ∪ M₂) = edgeVerts M₁ := by
  rw [edgeVerts_union, h.2.2.2, Finset.union_idempotent]

theorem IsConsistentMatchingPair.card_edgeVerts_union {M₁ M₂ : Finset (Sym2 V)}
    (h : IsConsistentMatchingPair G M₁ M₂) : (edgeVerts (M₁ ∪ M₂)).card = 2 * M₁.card := by
  rw [h.edgeVerts_union_eq, (isMatchingEdgeSet_iff_card_edgeVerts h.1.1).mp h.1]

/-- For a partial cycle cover `C` in a bipartite graph `G`, there exists at least one ordered
pair `(M₁, M₂)` of consistent matchings with `M₁ ∪ M₂ = C` (proved via Hall's Marriage Theorem). -/
theorem exists_consistentMatchingPair_of_isBipartite (hBip : G.IsBipartite)
    {C : Finset (Sym2 V)} (hC : IsPartialCycleCover G C) :
    ∃ M₁ M₂ : Finset (Sym2 V), IsConsistentMatchingPair G M₁ M₂ ∧ M₁ ∪ M₂ = C := by
  classical
  obtain ⟨A, B, hAB⟩ := hBip.exists_isBipartiteWith
  let AC : Finset V := (edgeVerts C).filter fun v => v ∈ A
  let BC : Finset V := (edgeVerts C).filter fun v => v ∈ B
  have hdisjAB : Disjoint AC BC := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    exact Set.disjoint_left.mp hAB.1 (mem_filter.mp hvA).2 (mem_filter.mp hvB).2
  have hedge_AB : ∀ {a b : V}, s(a, b) ∈ C → (a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A) := fun h =>
    hAB.2 (SimpleGraph.mem_edgeFinset.mp (hC.1 h))
  have hunionAB : AC ∪ BC = edgeVerts C := by
    ext v
    simp only [AC, BC, mem_union, mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      obtain ⟨e, heC, hve⟩ := mem_edgeVerts.mp hv
      induction e using Sym2.ind with
      | _ x y =>
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · rcases hedge_AB heC with ⟨hxA, _⟩ | ⟨hxB, _⟩
          · exact Or.inl ⟨hv, hxA⟩
          · exact Or.inr ⟨hv, hxB⟩
        · rcases hedge_AB heC with ⟨_, hyB⟩ | ⟨_, hyA⟩
          · exact Or.inr ⟨hv, hyB⟩
          · exact Or.inl ⟨hv, hyA⟩
  have hdeg_two : ∀ v ∈ edgeVerts C, edgeDeg C v = 2 := fun v hv => by
    rcases hC.2 v with h0 | h2
    · exact False.elim (edgeDeg_eq_zero_iff.mp h0 hv)
    · exact h2
  let nbrsA : V → Finset V := fun a => BC.filter fun b => s(a, b) ∈ C
  let nbrsB : V → Finset V := fun b => AC.filter fun a => s(a, b) ∈ C
  have hcard_nbrsA : ∀ a ∈ AC, (nbrsA a).card = 2 := by
    intro a ha
    have haV : a ∈ edgeVerts C := (mem_filter.mp ha).1
    have haA : a ∈ A := (mem_filter.mp ha).2
    have hbij : (C.filter fun e => a ∈ e) = (nbrsA a).image fun b => s(a, b) := by
      ext e
      simp only [mem_filter, mem_image, nbrsA, BC]
      constructor
      · intro ⟨heC, hae⟩
        induction e using Sym2.ind with
        | _ x y =>
          rcases Sym2.mem_iff.mp hae with rfl | rfl
          · have hyB : y ∈ B := (hedge_AB heC).elim And.right fun h =>
              False.elim (Set.disjoint_left.mp hAB.1 haA h.1)
            exact ⟨y, ⟨⟨mem_edgeVerts.mpr ⟨s(a, y), heC, Sym2.mem_mk_right a y⟩, hyB⟩, heC⟩, rfl⟩
          · have hxB : x ∈ B := (hedge_AB heC).elim (fun h =>
              False.elim (Set.disjoint_left.mp hAB.1 haA h.2)) And.left
            refine ⟨x, ⟨⟨mem_edgeVerts.mpr ⟨s(x, a), heC, Sym2.mem_mk_left x a⟩, hxB⟩, ?_⟩,
              Sym2.eq_swap⟩
            rwa [Sym2.eq_swap]
      · rintro ⟨b, ⟨_, hab⟩, rfl⟩
        exact ⟨hab, Sym2.mem_mk_left a b⟩
    have hinj : Set.InjOn (fun b => s(a, b)) (nbrsA a) := by
      intro b₁ _ b₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨rfl, h⟩
      · exact h
      · exact h
    have hdeg := hdeg_two a haV
    rw [edgeDeg_eq_card_filter, hbij, card_image_of_injOn hinj] at hdeg
    exact hdeg
  have hcard_nbrsB : ∀ b ∈ BC, (nbrsB b).card = 2 := by
    intro b hb
    have hbV : b ∈ edgeVerts C := (mem_filter.mp hb).1
    have hbB : b ∈ B := (mem_filter.mp hb).2
    have hbij : (C.filter fun e => b ∈ e) = (nbrsB b).image fun a => s(a, b) := by
      ext e
      simp only [mem_filter, mem_image, nbrsB, AC]
      constructor
      · intro ⟨heC, hbe⟩
        induction e using Sym2.ind with
        | _ x y =>
          rcases Sym2.mem_iff.mp hbe with rfl | rfl
          · have hyA : y ∈ A := (hedge_AB heC).elim (fun h =>
              False.elim (Set.disjoint_left.mp hAB.1 h.1 hbB)) And.right
            refine ⟨y, ⟨⟨mem_edgeVerts.mpr ⟨s(b, y), heC, Sym2.mem_mk_right b y⟩, hyA⟩, ?_⟩,
              Sym2.eq_swap⟩
            rwa [Sym2.eq_swap]
          · have hxA : x ∈ A := (hedge_AB heC).elim And.left fun h =>
              False.elim (Set.disjoint_left.mp hAB.1 h.2 hbB)
            exact ⟨x, ⟨⟨mem_edgeVerts.mpr ⟨s(x, b), heC, Sym2.mem_mk_left x b⟩, hxA⟩, heC⟩, rfl⟩
      · rintro ⟨a, ⟨_, hab⟩, rfl⟩
        exact ⟨hab, Sym2.mem_mk_right a b⟩
    have hinj : Set.InjOn (fun a => s(a, b)) (nbrsB b) := by
      intro a₁ _ a₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, rfl⟩
      · exact h
      · exact h
    have hdeg := hdeg_two b hbV
    rw [edgeDeg_eq_card_filter, hbij, card_image_of_injOn hinj] at hdeg
    exact hdeg
  have hhall : ∀ s : Finset {a // a ∈ AC}, s.card ≤ (s.biUnion fun a => nbrsA a.1).card := by
    intro s
    let T := s.biUnion fun a => nbrsA a.1
    have hleft : ∑ a ∈ s, (T.filter fun b => s(a.1, b) ∈ C).card = 2 * s.card := by
      have hcongr : ∑ a ∈ s, (T.filter fun b => s(a.1, b) ∈ C).card = ∑ _a ∈ s, 2 := by
        refine sum_congr rfl fun a ha => ?_
        have hfilt : (T.filter fun b => s(a.1, b) ∈ C) = nbrsA a.1 := by
          ext b
          simp only [mem_filter, T, mem_biUnion, nbrsA]
          constructor
          · rintro ⟨⟨a', _, hb'⟩, hab⟩
            exact ⟨hb'.1, hab⟩
          · intro hb
            exact ⟨⟨a, ha, hb⟩, hb.2⟩
        rw [hfilt, hcard_nbrsA a.1 a.2]
      rw [hcongr]
      simp [Nat.mul_comm]
    have hswap : ∑ a ∈ s, (T.filter fun b => s(a.1, b) ∈ C).card =
        ∑ b ∈ T, (s.filter fun a => s(a.1, b) ∈ C).card := by
      simp only [card_eq_sum_ones, sum_filter]
      exact sum_comm
    have hright : ∑ b ∈ T, (s.filter fun a => s(a.1, b) ∈ C).card ≤ 2 * T.card := by
      calc ∑ b ∈ T, (s.filter fun a => s(a.1, b) ∈ C).card
          ≤ ∑ _b ∈ T, 2 := by
            refine sum_le_sum fun b hb => ?_
            have hbBC : b ∈ BC := by
              obtain ⟨a, _, hba⟩ := mem_biUnion.mp hb
              exact (mem_filter.mp hba).1
            rw [← hcard_nbrsB b hbBC]
            have hsub : (s.filter fun a => s(a.1, b) ∈ C).image Subtype.val ⊆ nbrsB b := by
              intro a ha
              obtain ⟨⟨a', ha'AC⟩, ha'f, rfl⟩ := mem_image.mp ha
              exact mem_filter.mpr ⟨ha'AC, (mem_filter.mp ha'f).2⟩
            calc (s.filter fun a => s(a.1, b) ∈ C).card
                = ((s.filter fun a => s(a.1, b) ∈ C).image Subtype.val).card :=
                  (card_image_of_injective _ Subtype.val_injective).symm
              _ ≤ (nbrsB b).card := card_le_card hsub
        _ = 2 * T.card := by simp [Nat.mul_comm]
    change s.card ≤ T.card
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun a : {a // a ∈ AC} => nbrsA a.1)).mp
      hhall
  have hcard_AC_BC : AC.card = BC.card := by
    have h1 : ∑ a ∈ AC, (nbrsA a).card = 2 * AC.card := by
      rw [sum_congr rfl fun a ha => hcard_nbrsA a ha]
      simp [Nat.mul_comm]
    have h2 : ∑ b ∈ BC, (nbrsB b).card = 2 * BC.card := by
      rw [sum_congr rfl fun b hb => hcard_nbrsB b hb]
      simp [Nat.mul_comm]
    have h3 : ∑ a ∈ AC, (nbrsA a).card = ∑ b ∈ BC, (nbrsB b).card := by
      simp only [nbrsA, nbrsB, card_eq_sum_ones, sum_filter]
      exact sum_comm
    omega
  have himg_eq : Finset.univ.image f = BC := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro b hb
      obtain ⟨a, _, rfl⟩ := mem_image.mp hb
      exact (mem_filter.mp (hf_mem a)).1
    · rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_coe, hcard_AC_BC]
  let M₁ : Finset (Sym2 V) := Finset.univ.image fun a : {a // a ∈ AC} => s(a.1, f a)
  let M₂ : Finset (Sym2 V) := C \ M₁
  have hM₁_sub : M₁ ⊆ C := by
    intro e he
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    exact (mem_filter.mp (hf_mem a)).2
  have hdisj12 : Disjoint M₁ M₂ := disjoint_sdiff
  have hunion12 : M₁ ∪ M₂ = C := union_sdiff_of_subset hM₁_sub
  have hdegM₁ : ∀ v ∈ edgeVerts C, edgeDeg M₁ v = 1 := by
    intro v hv
    rw [← hunionAB, mem_union] at hv
    rcases hv with hvA | hvB
    · have hfilt : (M₁.filter fun e => v ∈ e) = {s(v, f ⟨v, hvA⟩)} := by
        ext e
        simp only [mem_filter, mem_singleton, M₁, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨⟨a, rfl⟩, hve⟩
          rcases Sym2.mem_iff.mp hve with rfl | hvf
          · rfl
          · exfalso
            have hfaBC : f a ∈ BC := (mem_filter.mp (hf_mem a)).1
            exact Finset.disjoint_left.mp hdisjAB hvA (hvf ▸ hfaBC)
        · rintro rfl
          exact ⟨⟨⟨v, hvA⟩, rfl⟩, Sym2.mem_mk_left _ _⟩
      rw [edgeDeg_eq_card_filter, hfilt, card_singleton]
    · have hv_img : v ∈ Finset.univ.image f := himg_eq ▸ hvB
      obtain ⟨a₀, _, ha₀⟩ := mem_image.mp hv_img
      have hfilt : (M₁.filter fun e => v ∈ e) = {s(a₀.1, v)} := by
        ext e
        simp only [mem_filter, mem_singleton, M₁, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨⟨a, rfl⟩, hve⟩
          rcases Sym2.mem_iff.mp hve with hva | hvf
          · exfalso
            exact Finset.disjoint_left.mp hdisjAB (hva ▸ a.2) hvB
          · have haeq : a = a₀ := hf_inj (hvf.symm.trans ha₀.symm)
            subst haeq
            rw [ha₀]
        · rintro rfl
          exact ⟨⟨a₀, by rw [ha₀]⟩, Sym2.mem_mk_right _ _⟩
      rw [edgeDeg_eq_card_filter, hfilt, card_singleton]
  have hdegM₁_out : ∀ v ∉ edgeVerts C, edgeDeg M₁ v = 0 := fun v hv =>
    edgeDeg_eq_zero_iff.mpr fun h => hv (by
      obtain ⟨e, he, hve⟩ := mem_edgeVerts.mp h
      exact mem_edgeVerts.mpr ⟨e, hM₁_sub he, hve⟩)
  have hdegM₂ : ∀ v ∈ edgeVerts C, edgeDeg M₂ v = 1 := by
    intro v hv
    have hsum : edgeDeg C v = edgeDeg M₁ v + edgeDeg M₂ v := by
      rw [← hunion12, edgeDeg_union_disjoint hdisj12]
    have h2 := hdeg_two v hv
    have h1 := hdegM₁ v hv
    omega
  have hdegM₂_out : ∀ v ∉ edgeVerts C, edgeDeg M₂ v = 0 := fun v hv =>
    edgeDeg_eq_zero_iff.mpr fun h => hv (by
      obtain ⟨e, he, hve⟩ := mem_edgeVerts.mp h
      exact mem_edgeVerts.mpr ⟨e, (sdiff_subset : M₂ ⊆ C) he, hve⟩)
  have hM₁_match : IsMatchingEdgeSet G M₁ := by
    rw [isMatchingEdgeSet_iff_edgeDeg (hM₁_sub.trans hC.1)]
    intro v
    by_cases hv : v ∈ edgeVerts C
    · rw [hdegM₁ v hv]
    · rw [hdegM₁_out v hv]; omega
  have hM₂_match : IsMatchingEdgeSet G M₂ := by
    rw [isMatchingEdgeSet_iff_edgeDeg ((sdiff_subset : M₂ ⊆ C).trans hC.1)]
    intro v
    by_cases hv : v ∈ edgeVerts C
    · rw [hdegM₂ v hv]
    · rw [hdegM₂_out v hv]; omega
  have hverts1 : edgeVerts M₁ = edgeVerts C := by
    ext v
    by_cases hv : v ∈ edgeVerts C
    · have h1 := hdegM₁ v hv
      have hv1 : v ∈ edgeVerts M₁ := by
        by_contra h
        have := edgeDeg_eq_zero_iff.mpr h
        omega
      simp [hv, hv1]
    · have h0 := hdegM₁_out v hv
      simp [hv, edgeDeg_eq_zero_iff.mp h0]
  have hverts2 : edgeVerts M₂ = edgeVerts C := by
    ext v
    by_cases hv : v ∈ edgeVerts C
    · have h1 := hdegM₂ v hv
      have hv2 : v ∈ edgeVerts M₂ := by
        by_contra h
        have := edgeDeg_eq_zero_iff.mpr h
        omega
      simp [hv, hv2]
    · have h0 := hdegM₂_out v hv
      simp [hv, edgeDeg_eq_zero_iff.mp h0]
  exact ⟨M₁, M₂, ⟨hM₁_match, hM₂_match, hdisj12, hverts1.trans hverts2.symm⟩, hunion12⟩

omit [Fintype V] in
theorem edge_endpoints_same_component {C : Finset (Sym2 V)}
    {e : Sym2 V} (heC : e ∈ C) {x y : V}
    (hx : x ∈ e) (hy : y ∈ e) :
    (coverGraph C).connectedComponentMk ⟨x, mem_edgeVerts.mpr ⟨e, heC, hx⟩⟩ =
      (coverGraph C).connectedComponentMk ⟨y, mem_edgeVerts.mpr ⟨e, heC, hy⟩⟩ := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · have heq : s(x, y) = e := by
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
        · exact absurd rfl hxy
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hxy
    have hadj : (coverGraph C).Adj ⟨x, mem_edgeVerts.mpr ⟨e, heC, hx⟩⟩
        ⟨y, mem_edgeVerts.mpr ⟨e, heC, hy⟩⟩ := by
      rw [coverGraph_adj]
      exact ⟨heq.symm ▸ heC, hxy⟩
    exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable

private theorem pair_symm_diff_constant_on_component {C M₁ M₂ M₁' M₂' : Finset (Sym2 V)}
    (h12 : IsConsistentMatchingPair G M₁ M₂) (hu12 : M₁ ∪ M₂ = C)
    (h12' : IsConsistentMatchingPair G M₁' M₂') (hu12' : M₁' ∪ M₂' = C) :
    ∀ {u v : edgeVerts C}, (coverGraph C).Reachable u v →
      ∀ {e₁ e₂ : Sym2 V}, e₁ ∈ C → e₂ ∈ C → u.1 ∈ e₁ → v.1 ∈ e₂ →
        (decide (e₁ ∈ M₁) == decide (e₁ ∈ M₁')) = (decide (e₂ ∈ M₁) == decide (e₂ ∈ M₁')) := by
  have hsame_vert : ∀ (w : V) {e₁ e₂ : Sym2 V}, e₁ ∈ C → e₂ ∈ C → w ∈ e₁ → w ∈ e₂ →
      (decide (e₁ ∈ M₁) == decide (e₁ ∈ M₁')) = (decide (e₂ ∈ M₁) == decide (e₂ ∈ M₁')) := by
    intro w e₁ e₂ he₁ he₂ hw₁ hw₂
    by_cases heq : e₁ = e₂
    · subst heq; rfl
    · have hne1 : decide (e₁ ∈ M₁) ≠ decide (e₂ ∈ M₁) := by
        intro h
        by_cases hm : e₁ ∈ M₁
        · have hm2 : e₂ ∈ M₁ := by simpa [hm] using h.symm
          exact h12.1.2 e₁ hm e₂ hm2 heq w hw₁ hw₂
        · have hm2 : e₂ ∉ M₁ := by simpa [hm] using h.symm
          have h1M2 : e₁ ∈ M₂ := (mem_union.mp (hu12.symm ▸ he₁)).resolve_left hm
          have h2M2 : e₂ ∈ M₂ := (mem_union.mp (hu12.symm ▸ he₂)).resolve_left hm2
          exact h12.2.1.2 e₁ h1M2 e₂ h2M2 heq w hw₁ hw₂
      have hne2 : decide (e₁ ∈ M₁') ≠ decide (e₂ ∈ M₁') := by
        intro h
        by_cases hm : e₁ ∈ M₁'
        · have hm2 : e₂ ∈ M₁' := by simpa [hm] using h.symm
          exact h12'.1.2 e₁ hm e₂ hm2 heq w hw₁ hw₂
        · have hm2 : e₂ ∉ M₁' := by simpa [hm] using h.symm
          have h1M2 : e₁ ∈ M₂' := (mem_union.mp (hu12'.symm ▸ he₁)).resolve_left hm
          have h2M2 : e₂ ∈ M₂' := (mem_union.mp (hu12'.symm ▸ he₂)).resolve_left hm2
          exact h12'.2.1.2 e₁ h1M2 e₂ h2M2 heq w hw₁ hw₂
      cases hb1 : decide (e₁ ∈ M₁) <;> cases hb2 : decide (e₂ ∈ M₁) <;>
        cases hc1 : decide (e₁ ∈ M₁') <;> cases hc2 : decide (e₂ ∈ M₁') <;>
        simp_all
  intro u v hreach
  obtain ⟨p⟩ := hreach
  induction p with
  | @nil w =>
    intro e₁ e₂ he₁ he₂ hu₁ hu₂
    exact hsame_vert w.1 he₁ he₂ hu₁ hu₂
  | @cons a b c hab p ih =>
    intro e₁ e₂ he₁ he₂ ha₁ hc₂
    have heab : s(a.1, b.1) ∈ C := (coverGraph_adj.mp hab).1
    have hstep1 := hsame_vert a.1 he₁ heab ha₁ (Sym2.mem_mk_left a.1 b.1)
    have hstep2 := ih heab he₂ (Sym2.mem_mk_right a.1 b.1) hc₂
    exact hstep1.trans hstep2

/-- For a bipartite graph `G` and any partial cycle cover `C` of `G`, the number of ordered pairs
`(M₁, M₂)` of consistent matchings with `M₁ ∪ M₂ = C` equals `2 ^ p`, where `p` is the number of
cycles (connected components on `V(C)`) in `C` (`main.tex:645`). -/
theorem card_consistentMatchingPairs_with_union_eq (hBip : G.IsBipartite)
    {C : Finset (Sym2 V)} (hC : IsPartialCycleCover G C) :
    ((C.powerset ×ˢ C.powerset).filter fun p =>
        IsConsistentMatchingPair G p.1 p.2 ∧ p.1 ∪ p.2 = C).card =
      2 ^ partialCycleCoverNumCycles C := by
  classical
  obtain ⟨M₁₀, M₂₀, hcons0, hunion0⟩ := exists_consistentMatchingPair_of_isBipartite hBip hC
  let Comp := (coverGraph C).ConnectedComponent
  let _instFinComp : Fintype Comp := Fintype.ofFinite Comp
  have hedge_ex : ∀ e ∈ C, ∃ v : V, v ∈ e := fun e he => by
    have hne : e.toFinset.Nonempty := by
      rw [← Finset.card_pos, card_toFinset_of_mem_edgeFinset (hC.1 he)]; omega
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, Sym2.mem_toFinset.mp hv⟩
  let compOfEdge (e : Sym2 V) (he : e ∈ C) : Comp :=
    (coverGraph C).connectedComponentMk
      ⟨(hedge_ex e he).choose, mem_edgeVerts.mpr ⟨e, he, (hedge_ex e he).choose_spec⟩⟩
  have hcompOfEdge_eq : ∀ {e : Sym2 V} (he : e ∈ C) {v : V} (hv : v ∈ e),
      compOfEdge e he = (coverGraph C).connectedComponentMk ⟨v, mem_edgeVerts.mpr ⟨e, he, hv⟩⟩ := by
    intro e he v hv
    exact edge_endpoints_same_component he (hedge_ex e he).choose_spec hv
  let flipPair (σ : Comp → Bool) : Finset (Sym2 V) × Finset (Sym2 V) :=
    let A := C.filter fun e => ∃ he : e ∈ C, xor (decide (e ∈ M₁₀)) (σ (compOfEdge e he)) = true
    (A, C \ A)
  let S := (C.powerset ×ˢ C.powerset).filter fun p =>
    IsConsistentMatchingPair G p.1 p.2 ∧ p.1 ∪ p.2 = C
  have hcard_fn : (Finset.univ : Finset (Comp → Bool)).card = 2 ^ partialCycleCoverNumCycles C := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, partialCycleCoverNumCycles_eq,
      Nat.card_eq_fintype_card]
  rw [← hcard_fn]
  refine Finset.card_bij (fun σ _ => flipPair σ) ?_ ?_ ?_ |>.symm
  · intro σ _
    set A := C.filter fun e => ∃ he : e ∈ C, xor (decide (e ∈ M₁₀)) (σ (compOfEdge e he)) = true
    have hAsub : A ⊆ C := filter_subset _ _
    have hBsub : C \ A ⊆ C := sdiff_subset
    have hdisj : Disjoint A (C \ A) := disjoint_sdiff
    have hunion : A ∪ (C \ A) = C := union_sdiff_of_subset hAsub
    have hA_match : IsMatchingEdgeSet G A := by
      refine ⟨hAsub.trans hC.1, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ => ?_⟩
      obtain ⟨he₁C, _, hx1⟩ := mem_filter.mp he₁
      obtain ⟨he₂C, _, hx2⟩ := mem_filter.mp he₂
      have hc_eq : compOfEdge e₁ he₁C = compOfEdge e₂ he₂C :=
        (hcompOfEdge_eq he₁C hv₁).trans (hcompOfEdge_eq he₂C hv₂).symm
      rw [hc_eq] at hx1
      have hsame_dec : decide (e₁ ∈ M₁₀) = decide (e₂ ∈ M₁₀) := by
        cases h1 : decide (e₁ ∈ M₁₀) <;> cases h2 : decide (e₂ ∈ M₁₀) <;>
          cases hs : σ (compOfEdge e₂ he₂C) <;> simp_all
      by_cases hm : e₁ ∈ M₁₀
      · have hm2 : e₂ ∈ M₁₀ := by simpa [hm] using hsame_dec.symm
        exact hcons0.1.2 e₁ hm e₂ hm2 hne v hv₁ hv₂
      · have hm2 : e₂ ∉ M₁₀ := by simpa [hm] using hsame_dec.symm
        have h1M2 : e₁ ∈ M₂₀ := (mem_union.mp (hunion0.symm ▸ he₁C)).resolve_left hm
        have h2M2 : e₂ ∈ M₂₀ := (mem_union.mp (hunion0.symm ▸ he₂C)).resolve_left hm2
        exact hcons0.2.1.2 e₁ h1M2 e₂ h2M2 hne v hv₁ hv₂
    have hB_match : IsMatchingEdgeSet G (C \ A) := by
      refine ⟨hBsub.trans hC.1, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ => ?_⟩
      obtain ⟨he₁C, hnA1⟩ := mem_sdiff.mp he₁
      obtain ⟨he₂C, hnA2⟩ := mem_sdiff.mp he₂
      have hx1 : xor (decide (e₁ ∈ M₁₀)) (σ (compOfEdge e₁ he₁C)) = false := by
        cases hx : xor (decide (e₁ ∈ M₁₀)) (σ (compOfEdge e₁ he₁C))
        · rfl
        · exact False.elim (hnA1 (mem_filter.mpr ⟨he₁C, he₁C, hx⟩))
      have hx2 : xor (decide (e₂ ∈ M₁₀)) (σ (compOfEdge e₂ he₂C)) = false := by
        cases hx : xor (decide (e₂ ∈ M₁₀)) (σ (compOfEdge e₂ he₂C))
        · rfl
        · exact False.elim (hnA2 (mem_filter.mpr ⟨he₂C, he₂C, hx⟩))
      have hc_eq : compOfEdge e₁ he₁C = compOfEdge e₂ he₂C :=
        (hcompOfEdge_eq he₁C hv₁).trans (hcompOfEdge_eq he₂C hv₂).symm
      rw [hc_eq] at hx1
      have hsame_dec : decide (e₁ ∈ M₁₀) = decide (e₂ ∈ M₁₀) := by
        cases h1 : decide (e₁ ∈ M₁₀) <;> cases h2 : decide (e₂ ∈ M₁₀) <;>
          cases hs : σ (compOfEdge e₂ he₂C) <;> simp_all
      by_cases hm : e₁ ∈ M₁₀
      · have hm2 : e₂ ∈ M₁₀ := by simpa [hm] using hsame_dec.symm
        exact hcons0.1.2 e₁ hm e₂ hm2 hne v hv₁ hv₂
      · have hm2 : e₂ ∉ M₁₀ := by simpa [hm] using hsame_dec.symm
        have h1M2 : e₁ ∈ M₂₀ := (mem_union.mp (hunion0.symm ▸ he₁C)).resolve_left hm
        have h2M2 : e₂ ∈ M₂₀ := (mem_union.mp (hunion0.symm ▸ he₂C)).resolve_left hm2
        exact hcons0.2.1.2 e₁ h1M2 e₂ h2M2 hne v hv₁ hv₂
    have hverts : edgeVerts A = edgeVerts (C \ A) := by
      have hdeg_le1 : ∀ v, edgeDeg A v ≤ 1 := (isMatchingEdgeSet_iff_edgeDeg hA_match.1).mp hA_match
      have hdeg_le2 : ∀ v, edgeDeg (C \ A) v ≤ 1 :=
        (isMatchingEdgeSet_iff_edgeDeg hB_match.1).mp hB_match
      ext v
      have hsum : edgeDeg C v = edgeDeg A v + edgeDeg (C \ A) v := by
        conv_lhs => rw [← hunion]
        exact edgeDeg_union_disjoint hdisj v
      have hle1 := hdeg_le1 v
      have hle2 := hdeg_le2 v
      rcases hC.2 v with h0 | h2
      · have hA0 : edgeDeg A v = 0 := by omega
        have hB0 : edgeDeg (C \ A) v = 0 := by omega
        simp [edgeDeg_eq_zero_iff.mp hA0, edgeDeg_eq_zero_iff.mp hB0]
      · have hA1 : edgeDeg A v ≠ 0 := by omega
        have hB1 : edgeDeg (C \ A) v ≠ 0 := by omega
        have hvA : v ∈ edgeVerts A := by by_contra h; exact hA1 (edgeDeg_eq_zero_iff.mpr h)
        have hvB : v ∈ edgeVerts (C \ A) := by by_contra h; exact hB1 (edgeDeg_eq_zero_iff.mpr h)
        simp [hvA, hvB]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hAsub, mem_powerset.mpr hBsub⟩,
      ⟨hA_match, hB_match, hdisj, hverts⟩, hunion⟩
  · intro σ₁ _ σ₂ _ heq
    have hAeq : (flipPair σ₁).1 = (flipPair σ₂).1 := (Prod.mk.inj heq).1
    funext K
    obtain ⟨v, rfl⟩ := K.exists_rep
    obtain ⟨e, heC, hve⟩ := mem_edgeVerts.mp v.2
    have hc : compOfEdge e heC = (coverGraph C).connectedComponentMk v := hcompOfEdge_eq heC hve
    have hiff : e ∈ (flipPair σ₁).1 ↔ e ∈ (flipPair σ₂).1 := by rw [hAeq]
    simp only [flipPair, mem_filter, heC, true_and, exists_true_left, hc] at hiff
    cases hm : decide (e ∈ M₁₀) <;>
      cases h1 : σ₁ ((coverGraph C).connectedComponentMk v) <;>
      cases h2 : σ₂ ((coverGraph C).connectedComponentMk v) <;>
      first | exact h1.trans h2.symm | simp_all
  · rintro ⟨M₁, M₂⟩ hp
    obtain ⟨_, hcons, hunion⟩ := mem_filter.mp hp
    let σ : Comp → Bool := fun K =>
      let v : edgeVerts C := K.exists_rep.choose
      let e : Sym2 V := (mem_edgeVerts.mp v.2).choose
      xor (decide (e ∈ M₁₀)) (decide (e ∈ M₁))
    refine ⟨σ, mem_univ σ, ?_⟩
    have hAeq : (flipPair σ).1 = M₁ := by
      ext e
      simp only [flipPair, mem_filter]
      constructor
      · rintro ⟨heC, _, hx⟩
        let K := compOfEdge e heC
        let v : edgeVerts C := K.exists_rep.choose
        have hvK : (coverGraph C).connectedComponentMk v = K := K.exists_rep.choose_spec
        let e₀ : Sym2 V := (mem_edgeVerts.mp v.2).choose
        have he₀C : e₀ ∈ C := (mem_edgeVerts.mp v.2).choose_spec.1
        have hve₀ : v.1 ∈ e₀ := (mem_edgeVerts.mp v.2).choose_spec.2
        have hreach : (coverGraph C).Reachable v
            ⟨(hedge_ex e heC).choose, mem_edgeVerts.mpr ⟨e, heC, (hedge_ex e heC).choose_spec⟩⟩ :=
          SimpleGraph.ConnectedComponent.eq.mp hvK
        have hconst := pair_symm_diff_constant_on_component hcons0 hunion0 hcons hunion
          hreach he₀C heC hve₀ (hedge_ex e heC).choose_spec
        have hσ_def : σ K = xor (decide (e₀ ∈ M₁₀)) (decide (e₀ ∈ M₁)) := rfl
        change xor (decide (e ∈ M₁₀)) (σ K) = true at hx
        rw [hσ_def] at hx
        cases h1 : decide (e ∈ M₁₀) <;> cases h2 : decide (e ∈ M₁) <;>
          cases h3 : decide (e₀ ∈ M₁₀) <;> cases h4 : decide (e₀ ∈ M₁) <;> simp_all
      · intro heM₁
        have heC : e ∈ C := hunion ▸ mem_union_left M₂ heM₁
        refine ⟨heC, heC, ?_⟩
        let K := compOfEdge e heC
        let v : edgeVerts C := K.exists_rep.choose
        have hvK : (coverGraph C).connectedComponentMk v = K := K.exists_rep.choose_spec
        let e₀ : Sym2 V := (mem_edgeVerts.mp v.2).choose
        have he₀C : e₀ ∈ C := (mem_edgeVerts.mp v.2).choose_spec.1
        have hve₀ : v.1 ∈ e₀ := (mem_edgeVerts.mp v.2).choose_spec.2
        have hreach : (coverGraph C).Reachable v
            ⟨(hedge_ex e heC).choose, mem_edgeVerts.mpr ⟨e, heC, (hedge_ex e heC).choose_spec⟩⟩ :=
          SimpleGraph.ConnectedComponent.eq.mp hvK
        have hconst := pair_symm_diff_constant_on_component hcons0 hunion0 hcons hunion
          hreach he₀C heC hve₀ (hedge_ex e heC).choose_spec
        have hσ_def : σ K = xor (decide (e₀ ∈ M₁₀)) (decide (e₀ ∈ M₁)) := rfl
        change xor (decide (e ∈ M₁₀)) (σ K) = true
        rw [hσ_def]
        cases h1 : decide (e ∈ M₁₀) <;> cases h2 : decide (e ∈ M₁) <;>
          cases h3 : decide (e₀ ∈ M₁₀) <;> cases h4 : decide (e₀ ∈ M₁) <;> simp_all
    have hBeq : C \ M₁ = M₂ := by
      rw [← hunion, Finset.union_sdiff_cancel_left hcons.2.2.1]
    exact Prod.ext hAeq (by rw [show (flipPair σ).2 = C \ (flipPair σ).1 from rfl, hAeq, hBeq])

/-- For a bipartite graph `G`, `|ℳ_{W, ℓ}|` equals the sum of `2 ^ p(C)` over all partial cycle
covers `C` of `G` on `ℓ` vertices with total edge weight `W` (`main.tex:645-651`). -/
theorem card_consistentMatchingPairs_eq_sum_two_pow (hBip : G.IsBipartite)
    (w : Sym2 V → ℕ) (W ℓ : ℕ) :
    (consistentMatchingPairs G w W ℓ).card =
      ∑ C ∈ (G.edgeFinset.powerset.filter fun C =>
          IsPartialCycleCover G C ∧ (edgeVerts C).card = ℓ ∧ edgeWeight w C = W),
        2 ^ partialCycleCoverNumCycles C := by
  classical
  let covers := G.edgeFinset.powerset.filter fun C =>
    IsPartialCycleCover G C ∧ (edgeVerts C).card = ℓ ∧ edgeWeight w C = W
  have hmaps : ∀ p ∈ consistentMatchingPairs G w W ℓ, p.1 ∪ p.2 ∈ covers := by
    rintro ⟨M₁, M₂⟩ hp
    obtain ⟨hcons, h1, _, hw⟩ := mem_consistentMatchingPairs.mp hp
    have hcov := hcons.isPartialCycleCover
    exact mem_filter.mpr ⟨mem_powerset.mpr hcov.1, hcov, by rw [hcons.card_edgeVerts_union, h1], hw⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun C hCmem => ?_
  obtain ⟨_, hCcov, hCcard, hCw⟩ := mem_filter.mp hCmem
  rw [← card_consistentMatchingPairs_with_union_eq hBip hCcov]
  congr 1
  ext ⟨M₁, M₂⟩
  simp only [mem_filter, mem_consistentMatchingPairs, mem_product, mem_powerset]
  constructor
  · rintro ⟨⟨hcons, _, _, _⟩, hunion⟩
    have h1sub : M₁ ⊆ C := hunion ▸ subset_union_left
    have h2sub : M₂ ⊆ C := hunion ▸ subset_union_right
    exact ⟨⟨h1sub, h2sub⟩, hcons, hunion⟩
  · rintro ⟨_, hcons, hunion⟩
    have hc1 : 2 * M₁.card = ℓ := by
      rw [← hcons.card_edgeVerts_union, hunion, hCcard]
    have hc2 : 2 * M₂.card = ℓ := by
      rw [← (isMatchingEdgeSet_iff_card_edgeVerts hcons.2.1.1).mp hcons.2.1,
        ← hcons.2.2.2, ← hcons.edgeVerts_union_eq, hunion, hCcard]
    exact ⟨⟨hcons, hc1, hc2, hunion.symm ▸ hCw⟩, hunion⟩

/-- **Zero false positives** (`main.tex:653`): if a bipartite graph `G` has no partial cycle cover
with at most `k` cycles on `ℓ` vertices, then `2 ^ (k + 1) ∣ |ℳ_{W, ℓ}|` for every weight function
`w` and target weight `W`. -/
theorem two_pow_dvd_card_consistentMatchingPairs_of_empty (hBip : G.IsBipartite)
    {k ℓ : ℕ} (hempty : partialCycleCovers G k ℓ = ∅) (w : Sym2 V → ℕ) (W : ℕ) :
    2 ^ (k + 1) ∣ (consistentMatchingPairs G w W ℓ).card := by
  rw [card_consistentMatchingPairs_eq_sum_two_pow hBip w W ℓ]
  refine Finset.dvd_sum fun C hC => ?_
  obtain ⟨_, hCcov, hCcard, _⟩ := mem_filter.mp hC
  have hnotmem : C ∉ partialCycleCovers G k ℓ := by simp [hempty]
  rw [mem_partialCycleCovers] at hnotmem
  have hgt : k + 1 ≤ partialCycleCoverNumCycles C := by
    by_contra hle
    exact hnotmem ⟨hCcov, by omega, hCcard⟩
  exact Nat.pow_dvd_pow 2 hgt

/-- **Unique minimum weight detection** (`main.tex:655-660`): if `G` is bipartite and `C*` is the
unique partial cycle cover in `𝒞_{k, ℓ}` having total weight `W = w(C*)` (for instance, the unique
minimum-weight element of `𝒞_{k, ℓ}`), then `2 ^ (k + 1) ∤ |ℳ_{W, ℓ}|`. -/
theorem not_two_pow_dvd_card_consistentMatchingPairs_of_unique_weight (hBip : G.IsBipartite)
    {k ℓ : ℕ} (w : Sym2 V → ℕ) {Cstar : Finset (Sym2 V)}
    (hmem : Cstar ∈ partialCycleCovers G k ℓ)
    (huniq : ∀ C ∈ partialCycleCovers G k ℓ, edgeWeight w C = edgeWeight w Cstar → C = Cstar) :
    ¬(2 ^ (k + 1) ∣ (consistentMatchingPairs G w (edgeWeight w Cstar) ℓ).card) := by
  classical
  rw [card_consistentMatchingPairs_eq_sum_two_pow hBip w (edgeWeight w Cstar) ℓ]
  obtain ⟨hCcov, hCnum, hCcard⟩ := mem_partialCycleCovers.mp hmem
  let covers := G.edgeFinset.powerset.filter fun C =>
    IsPartialCycleCover G C ∧ (edgeVerts C).card = ℓ ∧ edgeWeight w C = edgeWeight w Cstar
  have hstar_mem : Cstar ∈ covers :=
    mem_filter.mpr ⟨mem_powerset.mpr hCcov.1, hCcov, hCcard, rfl⟩
  rw [← Finset.add_sum_erase covers (fun C => 2 ^ partialCycleCoverNumCycles C) hstar_mem]
  have hdvd_rest : 2 ^ (k + 1) ∣ ∑ C ∈ covers.erase Cstar, 2 ^ partialCycleCoverNumCycles C := by
    refine Finset.dvd_sum fun C hC => ?_
    obtain ⟨hne, hCmem⟩ := mem_erase.mp hC
    obtain ⟨_, hcov, hcard, hwt⟩ := mem_filter.mp hCmem
    have hgt : k + 1 ≤ partialCycleCoverNumCycles C := by
      by_contra hle
      have hC_in : C ∈ partialCycleCovers G k ℓ :=
        mem_partialCycleCovers.mpr ⟨hcov, by omega, hcard⟩
      exact hne (huniq C hC_in hwt)
    exact Nat.pow_dvd_pow 2 hgt
  intro hdvd_total
  have hdvd_star : 2 ^ (k + 1) ∣ 2 ^ partialCycleCoverNumCycles Cstar :=
    (Nat.dvd_add_left hdvd_rest).mp hdvd_total
  have hpos : 0 < 2 ^ partialCycleCoverNumCycles Cstar := Nat.two_pow_pos _
  have hle : 2 ^ (k + 1) ≤ 2 ^ partialCycleCoverNumCycles Cstar := Nat.le_of_dvd hpos hdvd_star
  have hlt : 2 ^ partialCycleCoverNumCycles Cstar < 2 ^ (k + 1) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  omega

omit [Fintype V] in
/-- Every partial cycle cover `C` has at most `|V(C)|` cycles, hence at most `|V|` cycles. -/
theorem partialCycleCoverNumCycles_le_card_edgeVerts (C : Finset (Sym2 V)) :
    partialCycleCoverNumCycles C ≤ (edgeVerts C).card := by
  rw [partialCycleCoverNumCycles_eq]
  have hsurj : Function.Surjective (coverGraph C).connectedComponentMk := fun K => K.exists_rep
  have hle := Nat.card_le_card_of_surjective _ hsurj
  simpa [Nat.card_eq_fintype_card] using hle

theorem partialCycleCoverNumCycles_le_card (C : Finset (Sym2 V)) :
    partialCycleCoverNumCycles C ≤ Fintype.card V :=
  (partialCycleCoverNumCycles_le_card_edgeVerts C).trans (card_le_univ _)

/-- Every `C ∈ 𝒞_{k, ℓ}` has total edge weight at most `ℓ * N` when all edge weights are `≤ N`. -/
theorem edgeWeight_le_mul_of_mem_partialCycleCovers {k ℓ N : ℕ} {w : Sym2 V → ℕ}
    (hw : ∀ e ∈ G.edgeFinset, w e ≤ N) {C : Finset (Sym2 V)}
    (hC : C ∈ partialCycleCovers G k ℓ) : edgeWeight w C ≤ ℓ * N := by
  obtain ⟨hcov, _, hcard⟩ := mem_partialCycleCovers.mp hC
  rw [edgeWeight_eq_sum]
  calc ∑ e ∈ C, w e
      ≤ ∑ _e ∈ C, N := sum_le_sum fun e he => hw e (hcov.1 he)
    _ = C.card * N := by simp
    _ = ℓ * N := by rw [card_eq_card_edgeVerts_of_isPartialCycleCover hcov, hcard]

end BipartiteCycleCovers

/-- Clamping `k` to `min k |V|` does not change `𝒞_{k, ℓ}`. -/
theorem partialCycleCovers_min_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k ℓ : ℕ) :
    partialCycleCovers G (min k (Fintype.card V)) ℓ = partialCycleCovers G k ℓ := by
  ext C
  simp only [mem_partialCycleCovers, le_min_iff]
  exact ⟨fun ⟨h1, ⟨h2, _⟩, h3⟩ => ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, ⟨h2, partialCycleCoverNumCycles_le_card C⟩, h3⟩⟩

end Papers.arxiv_2603_24492
