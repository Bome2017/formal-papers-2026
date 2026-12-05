module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Wu, Yong Lu, "A Proof of the
   Chen--Raspaud Conjecture", arXiv:2608.15257, https://arxiv.org/abs/2608.15257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_15257/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Star-or-Triangle Constraint Graphs and Weighted Pair-Cover Inequality

This module formalizes the structural characterization of graphs with no two vertex-disjoint edges
and the weighted pair-cover cardinality inequality from Section 3 of Qi Wu and Yong Lu,
*A Proof of the Chen--Raspaud Conjecture* (`arXiv:2608.15257`).

## Main declarations

- `empty_or_star_or_triangle_of_no_disjoint_edges`: a simple graph with no pair of vertex-disjoint
  edges has no edges, has all edges incident to a common star center, or consists of the three
  edges of a triangle.
- `exists_star_center_or_triangle_of_no_disjoint_edges`: over a nonempty vertex type, merging the
  edgeless case into the star case yields a star center or a triangle.
- `pairCover_weighted_card_bound`: additive form of the weighted pair-cover cardinality bound for
  proper subsets covering all pairs of a finite ground set.
- `pairCover_weighted_sub_card_bound`: subtraction form of the weighted pair-cover cardinality
  bound together with non-underflow of the lower bound.

## Source correspondence

- Section 3, constraint-graph star-or-triangle observation (lines
  417--424) and two-element block-incidence graph observation (lines 535--536):
  `empty_or_star_or_triangle_of_no_disjoint_edges`,
  `exists_star_center_or_triangle_of_no_disjoint_edges`.
- Section 3, Lemma 3.2 (, equations ,
  , , ):
  `pairCover_weighted_card_bound`, `pairCover_weighted_sub_card_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15257

section StarOrTriangle

/-- In any simple graph with no pair of vertex-disjoint edges, either the graph has no edges,
all edges are incident to a common star center, or the edge set is a triangle on three distinct
vertices. -/
theorem empty_or_star_or_triangle_of_no_disjoint_edges {ι : Type*} (G : SimpleGraph ι)
    (hdisj : ∀ a b c d : ι, G.Adj a b → G.Adj c d → a = c ∨ a = d ∨ b = c ∨ b = d) :
    (∀ u v, ¬ G.Adj u v) ∨
      (∃ c : ι, ∀ u v, G.Adj u v → u = c ∨ v = c) ∨
      (∃ a b c : ι, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ∀ u v, G.Adj u v ↔ s(u, v) = s(a, b) ∨ s(u, v) = s(a, c) ∨ s(u, v) = s(b, c)) := by
  by_cases hemp : ∀ u v, ¬ G.Adj u v
  · exact Or.inl hemp
  push Not at hemp
  rcases hemp with ⟨a, b, hab⟩
  by_cases hstar_b : ∀ u v, G.Adj u v → u = b ∨ v = b
  · exact Or.inr (Or.inl ⟨b, hstar_b⟩)
  push Not at hstar_b
  rcases hstar_b with ⟨x, y, hxy, hxb, hyb⟩
  have hxy_a : x = a ∨ y = a := by
    rcases hdisj a b x y hab hxy with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hxb rfl)
    · exact False.elim (hyb rfl)
  obtain ⟨c, hac, hcb⟩ : ∃ c : ι, G.Adj a c ∧ c ≠ b := by
    rcases hxy_a with rfl | rfl
    · exact ⟨y, hxy, hyb⟩
    · exact ⟨x, hxy.symm, hxb⟩
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hac_ne : a ≠ c := G.ne_of_adj hac
  have hbc_ne : b ≠ c := hcb.symm
  by_cases hstar_a : ∀ u v, G.Adj u v → u = a ∨ v = a
  · exact Or.inr (Or.inl ⟨a, hstar_a⟩)
  push Not at hstar_a
  rcases hstar_a with ⟨p, q, hpq, hpa, hqa⟩
  have hpq_b : p = b ∨ q = b := by
    rcases hdisj a b p q hab hpq with rfl | rfl | rfl | rfl
    · exact False.elim (hpa rfl)
    · exact False.elim (hqa rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hpq_c : p = c ∨ q = c := by
    rcases hdisj a c p q hac hpq with rfl | rfl | rfl | rfl
    · exact False.elim (hpa rfl)
    · exact False.elim (hqa rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hbc : G.Adj b c := by
    rcases hpq_b with rfl | rfl <;> rcases hpq_c with rfl | rfl
    · exact False.elim (hbc_ne rfl)
    · exact hpq
    · exact hpq.symm
    · exact False.elim (hbc_ne rfl)
  refine Or.inr (Or.inr ⟨a, b, c, hab_ne, hac_ne, hbc_ne, fun u v ↦ ⟨fun huv ↦ ?_, ?_⟩⟩)
  · by_cases hua : u = a
    · subst hua
      rcases hdisj u v b c huv hbc with hab' | hac' | rfl | rfl
      · exact False.elim (hab_ne hab')
      · exact False.elim (hac_ne hac')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · by_cases hva : v = a
      · subst hva
        rcases hdisj u v b c huv hbc with rfl | rfl | hab' | hac'
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact False.elim (hab_ne hab')
        · exact False.elim (hac_ne hac')
      · have hub : u = b ∨ v = b := by
          rcases hdisj u v a b huv hab with rfl | rfl | rfl | rfl
          · exact False.elim (hua rfl)
          · exact Or.inl rfl
          · exact False.elim (hva rfl)
          · exact Or.inr rfl
        have huc : u = c ∨ v = c := by
          rcases hdisj u v a c huv hac with rfl | rfl | rfl | rfl
          · exact False.elim (hua rfl)
          · exact Or.inl rfl
          · exact False.elim (hva rfl)
          · exact Or.inr rfl
        right; right
        rcases hub with rfl | rfl <;> rcases huc with rfl | rfl
        · exact False.elim (hbc_ne rfl)
        · rfl
        · exact Sym2.eq_swap
        · exact False.elim (hbc_ne rfl)
  · rintro (h | h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm
    · exact hac
    · exact hac.symm
    · exact hbc
    · exact hbc.symm

/-- In a simple graph on a nonempty vertex type with no pair of vertex-disjoint edges, either all
edges are incident to a common star center or the edge set is a triangle on three distinct
vertices. -/
theorem exists_star_center_or_triangle_of_no_disjoint_edges {ι : Type*} [Nonempty ι]
    (G : SimpleGraph ι)
    (hdisj : ∀ a b c d : ι, G.Adj a b → G.Adj c d → a = c ∨ a = d ∨ b = c ∨ b = d) :
    (∃ c : ι, ∀ u v, G.Adj u v → u = c ∨ v = c) ∨
      (∃ a b c : ι, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ∀ u v, G.Adj u v ↔ s(u, v) = s(a, b) ∨ s(u, v) = s(a, c) ∨ s(u, v) = s(b, c)) := by
  obtain ⟨c₀⟩ := ‹Nonempty ι›
  rcases empty_or_star_or_triangle_of_no_disjoint_edges G hdisj with hemp | hstar | htri
  · exact Or.inl ⟨c₀, fun u v huv ↦ False.elim (hemp u v huv)⟩
  · exact Or.inl hstar
  · exact Or.inr htri

end StarOrTriangle

section PairCover

private lemma sum_card_blocks_eq_sum_card_filter {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {N : ℕ}
    (B : Fin N → Finset Ω) (S : Finset (Fin N)) :
    ∑ i ∈ S, (B i).card = ∑ x : Ω, (S.filter fun i ↦ x ∈ B i).card := by
  have hB : ∀ i, (B i).card = ∑ x : Ω, if x ∈ B i then 1 else 0 := fun i ↦ by
    have hflt : Finset.univ.filter (fun x : Ω ↦ x ∈ B i) = B i := by
      ext x
      simp
    conv_lhs => rw [← hflt]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [hB, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private lemma sum_card_blocks_eq_two_mul_card_add {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {N : ℕ}
    (B : Fin N → Finset Ω)
    (hI_ge : ∀ x : Ω, 2 ≤ (Finset.univ.filter fun i ↦ x ∈ B i).card) :
    ∑ i, (B i).card =
      2 * Fintype.card Ω + ∑ x : Ω, ((Finset.univ.filter fun i ↦ x ∈ B i).card - 2) := by
  have h1 : ∑ i, (B i).card = ∑ x : Ω, (Finset.univ.filter fun i ↦ x ∈ B i).card :=
    sum_card_blocks_eq_sum_card_filter B Finset.univ
  have h2 :
      ∑ x : Ω, (Finset.univ.filter fun i ↦ x ∈ B i).card =
        ∑ x : Ω, (2 + ((Finset.univ.filter fun i ↦ x ∈ B i).card - 2)) :=
    Finset.sum_congr rfl fun x _ ↦ by
      have hx := hI_ge x
      omega
  rw [h1, h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega

private lemma card_sdiff_le_two_mul_sub_two {α : Type*} [DecidableEq α] (A T : Finset α)
    (hge2 : 2 ≤ A.card) (h2 : A.card = 2 → A ⊆ T) (h3 : A.card = 3 → (A ∩ T).Nonempty) :
    (A \ T).card ≤ 2 * (A.card - 2) := by
  by_cases hc2 : A.card = 2
  · have hsub : A \ T = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (h2 hc2)
    simp [hsub]
  · by_cases hc3 : A.card = 3
    · have hpos : 0 < (A ∩ T).card := Finset.card_pos.mpr (h3 hc3)
      have hadd : (A \ T).card + (A ∩ T).card = A.card := Finset.card_sdiff_add_card_inter A T
      omega
    · have hle : (A \ T).card ≤ A.card := Finset.card_le_card Finset.sdiff_subset
      omega

private lemma pairCover_bound_of_three_set {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {N s : ℕ}
    (B : Fin N → Finset Ω) (ε : Fin N → ℕ) (hε : ∀ i, ε i ≤ 1)
    (hlow : ∀ i, s + ε i ≤ (B i).card)
    (hI_ge : ∀ x : Ω, 2 ≤ (Finset.univ.filter fun i ↦ x ∈ B i).card)
    (T : Finset (Fin N)) (hT_card : T.card = 3)
    (hT_sdiff : ∀ x : Ω,
      ((Finset.univ.filter fun i ↦ x ∈ B i) \ T).card ≤
        2 * ((Finset.univ.filter fun i ↦ x ∈ B i).card - 2)) :
    4 * Fintype.card Ω + ∑ i, (s + ε i) ≤ 2 * ∑ i, (B i).card + 3 * (s + 1) := by
  let I : Ω → Finset (Fin N) := fun x ↦ Finset.univ.filter fun i ↦ x ∈ B i
  let e : ℕ := ∑ x : Ω, ((I x).card - 2)
  have hsum_B : ∑ i, (B i).card = 2 * Fintype.card Ω + e :=
    sum_card_blocks_eq_two_mul_card_add B hI_ge
  have hsplit : ∑ i, (s + ε i) = ∑ i ∈ T, (s + ε i) + ∑ i ∈ Tᶜ, (s + ε i) :=
    (Finset.sum_add_sum_compl T _).symm
  have hT_ub : ∑ i ∈ T, (s + ε i) ≤ 3 * (s + 1) := by
    calc
      ∑ i ∈ T, (s + ε i) ≤ ∑ _i ∈ T, (s + 1) :=
        Finset.sum_le_sum fun i _ ↦ Nat.add_le_add_left (hε i) s
      _ = 3 * (s + 1) := by rw [Finset.sum_const, hT_card, smul_eq_mul]
  have hTc_lb : ∑ i ∈ Tᶜ, (s + ε i) ≤ ∑ i ∈ Tᶜ, (B i).card :=
    Finset.sum_le_sum fun i _ ↦ hlow i
  have hTc_eq : ∑ i ∈ Tᶜ, (B i).card = ∑ x : Ω, (I x \ T).card := by
    rw [sum_card_blocks_eq_sum_card_filter B Tᶜ]
    refine Finset.sum_congr rfl fun x _ ↦ congrArg Finset.card ?_
    ext i
    simp [I, and_comm]
  have hTc_ub : ∑ x : Ω, (I x \ T).card ≤ 2 * e := by
    calc
      ∑ x : Ω, (I x \ T).card ≤ ∑ x : Ω, 2 * ((I x).card - 2) :=
        Finset.sum_le_sum fun x _ ↦ hT_sdiff x
      _ = 2 * e := (Finset.mul_sum Finset.univ (fun x ↦ (I x).card - 2) 2).symm
  omega

private lemma pairCover_bound_of_large_star {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {N s : ℕ}
    (hs : 1 ≤ s) (B : Fin N → Finset Ω) (hcov : ∀ x y : Ω, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)
    (ε : Fin N → ℕ) (hε : ∀ i, ε i ≤ 1)
    (hsize : ∀ i, s + ε i ≤ (B i).card ∧ (B i).card + s + 1 ≤ Fintype.card Ω + ε i)
    (hI_ge : ∀ x : Ω, 2 ≤ (Finset.univ.filter fun i ↦ x ∈ B i).card)
    (c : Fin N)
    (hcenter : ∀ u v : Fin N,
      u ≠ v → (∃ x : Ω, (Finset.univ.filter fun i ↦ x ∈ B i) = {u, v}) → u = c ∨ v = c)
    (L : Finset (Fin N))
    (hL_def : L = Finset.univ.filter fun l ↦
      c ≠ l ∧ ∃ x : Ω, (Finset.univ.filter fun i ↦ x ∈ B i) = {c, l})
    (hr : 3 ≤ L.card) :
    4 * Fintype.card Ω + ∑ i, (s + ε i) ≤ 2 * ∑ i, (B i).card + 3 * (s + 1) := by
  let I : Ω → Finset (Fin N) := fun x ↦ Finset.univ.filter fun i ↦ x ∈ B i
  let e : ℕ := ∑ x : Ω, ((I x).card - 2)
  have hsum_B : ∑ i, (B i).card = 2 * Fintype.card Ω + e :=
    sum_card_blocks_eq_two_mul_card_add B hI_ge
  have hcL : c ∉ L := by simp [hL_def]
  let O : Finset (Fin N) := (insert c L)ᶜ
  -- Partition sum of weights across {c}, L, O
  have hsum_weights :
      ∑ i, (s + ε i) = (s + ε c) + ∑ i ∈ L, (s + ε i) + ∑ i ∈ O, (s + ε i) := by
    have h1 := (Finset.sum_add_sum_compl (insert c L) fun i ↦ s + ε i).symm
    rw [h1, Finset.sum_insert hcL, add_assoc]
  have hL_weights : ∑ i ∈ L, (s + ε i) ≤ L.card * (s + 1) := by
    calc
      ∑ i ∈ L, (s + ε i) ≤ ∑ _i ∈ L, (s + 1) :=
        Finset.sum_le_sum fun i _ ↦ Nat.add_le_add_left (hε i) s
      _ = L.card * (s + 1) := by rw [Finset.sum_const, smul_eq_mul]
  let D_O : ℕ := ∑ i ∈ O, (B i).card
  have hO_weights : ∑ i ∈ O, (s + ε i) ≤ D_O :=
    Finset.sum_le_sum fun i _ ↦ (hsize i).1
  have hDO_eq : D_O = ∑ x : Ω, (I x ∩ O).card := by
    dsimp only [D_O]
    rw [sum_card_blocks_eq_sum_card_filter B O]
    refine Finset.sum_congr rfl fun x _ ↦ congrArg Finset.card ?_
    ext i
    simp [I, and_comm]
  -- Decomposition of I x across {c}, L, O
  have hI_card_split : ∀ x : Ω, (I x).card = (I x ∩ insert c L).card + (I x ∩ O).card := by
    intro x
    have hsdiff : I x \ insert c L = I x ∩ O := Finset.sdiff_eq_inter_compl (I x) (insert c L)
    have hadd := (Finset.card_sdiff_add_card_inter (I x) (insert c L)).symm
    rw [hsdiff, add_comm] at hadd
    exact hadd
  -- Points outside B c contain all of L
  have hL_sub_of_notMem : ∀ x ∈ (B c)ᶜ, L ⊆ I x := by
    intro x hx l hl
    have hxc : x ∉ B c := Finset.mem_compl.mp hx
    rw [hL_def, Finset.mem_filter] at hl
    rcases hl with ⟨-, -, y, hy⟩
    have hyc : y ∈ B c := by
      have hcy : c ∈ ({i | y ∈ B i} : Finset (Fin N)) := by
        rw [hy]
        exact Finset.mem_insert_self c {l}
      simpa using hcy
    have hxy : x ≠ y := fun h ↦ hxc (h ▸ hyc)
    obtain ⟨k, hkx, hky⟩ := hcov x y hxy
    have hkI : k ∈ ({i | y ∈ B i} : Finset (Fin N)) := by simpa using hky
    rw [hy, Finset.mem_insert, Finset.mem_singleton] at hkI
    rcases hkI with rfl | rfl
    · exact False.elim (hxc hkx)
    · simpa [I] using hkx
  have h_out_card : ∀ x ∈ (B c)ᶜ, (I x).card = L.card + (I x ∩ O).card := by
    intro x hx
    have hxc : c ∉ I x := by
      have hxc' : x ∉ B c := Finset.mem_compl.mp hx
      simpa [I] using hxc'
    have hinter : I x ∩ insert c L = L := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hiI, rfl | hiL⟩
        · exact False.elim (hxc hiI)
        · exact hiL
      · intro hiL
        exact ⟨hL_sub_of_notMem x hx hiL, Or.inr hiL⟩
    rw [hI_card_split x, hinter]
  have h_in_card : ∀ x ∈ B c, (I x).card = 1 + (I x ∩ L).card + (I x ∩ O).card := by
    intro x hx
    have hcx : c ∈ I x := by simpa [I] using hx
    have hc_not_inter : c ∉ I x ∩ L := fun h ↦ hcL (Finset.mem_inter.mp h).2
    have hinter : I x ∩ insert c L = insert c (I x ∩ L) := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hiI, rfl | hiL⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hiI, hiL⟩
      · rintro (rfl | ⟨hiI, hiL⟩)
        · exact ⟨hcx, Or.inl rfl⟩
        · exact ⟨hiI, Or.inr hiL⟩
    rw [hI_card_split x, hinter, Finset.card_insert_of_notMem hc_not_inter,
      add_comm (I x ∩ L).card 1, add_assoc]
  -- Two-element I x have I x ∩ O = ∅
  have h_two_O : ∀ x : Ω, (I x).card = 2 → (I x ∩ O).card = 0 := by
    intro x hx2
    obtain ⟨u, v, huv, hx_eq⟩ := Finset.card_eq_two.mp hx2
    have hsub : I x ⊆ insert c L := by
      rcases hcenter u v huv ⟨x, hx_eq⟩ with rfl | rfl
      · have hvL : v ∈ L := by
          rw [hL_def, Finset.mem_filter]
          exact ⟨Finset.mem_univ v, huv, x, hx_eq⟩
        intro i hi
        rw [hx_eq, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hvL
      · have huL : u ∈ L := by
          rw [hL_def, Finset.mem_filter]
          refine ⟨Finset.mem_univ u, huv.symm, x, ?_⟩
          rw [Finset.pair_comm]
          exact hx_eq
        intro i hi
        rw [hx_eq, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact Finset.mem_insert_of_mem huL
        · exact Finset.mem_insert_self _ _
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rcases Finset.mem_inter.mp hi with ⟨hiI, hiO⟩
    exact (Finset.mem_compl.mp hiO) (hsub hiI)
  -- Split sums over Ω into (B c)ᶜ, Ω₂, and Ω₁
  let Ω₂ : Finset Ω := (B c).filter fun x ↦ (I x).card = 2
  let Ω₁ : Finset Ω := (B c).filter fun x ↦ ¬ (I x).card = 2
  let n₀ : ℕ := ((B c)ᶜ).card
  let n₁ : ℕ := Ω₁.card
  let L₁ : ℕ := ∑ x ∈ Ω₁, (I x ∩ L).card
  have hDO_split : D_O = (∑ x ∈ Ω₁, (I x ∩ O).card) + ∑ x ∈ (B c)ᶜ, (I x ∩ O).card := by
    rw [hDO_eq, ← Finset.sum_add_sum_compl (B c) fun x ↦ (I x ∩ O).card,
      ← Finset.sum_filter_add_sum_filter_not (B c) (fun x ↦ (I x).card = 2)]
    have hz : ∑ x ∈ Ω₂, (I x ∩ O).card = 0 :=
      Finset.sum_eq_zero fun x hx ↦ h_two_O x (Finset.mem_filter.mp hx).2
    change (∑ x ∈ Ω₂, (I x ∩ O).card + ∑ x ∈ Ω₁, (I x ∩ O).card) +
        ∑ x ∈ (B c)ᶜ, (I x ∩ O).card = _
    rw [hz, zero_add]
  have he_out :
      ∑ x ∈ (B c)ᶜ, ((I x).card - 2) = n₀ * (L.card - 2) + ∑ x ∈ (B c)ᶜ, (I x ∩ O).card := by
    have hcongr : ∑ x ∈ (B c)ᶜ, ((I x).card - 2) =
        ∑ x ∈ (B c)ᶜ, ((L.card - 2) + (I x ∩ O).card) :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hc := h_out_card x hx
        omega
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have he_two : ∑ x ∈ Ω₂, ((I x).card - 2) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have h2 := (Finset.mem_filter.mp hx).2
      omega
  have he_one : (∑ x ∈ Ω₁, ((I x).card - 2)) + n₁ = L₁ + ∑ x ∈ Ω₁, (I x ∩ O).card := by
    have h1 : (∑ x ∈ Ω₁, ((I x).card - 2)) + ∑ _x ∈ Ω₁, 1 =
        ∑ x ∈ Ω₁, (((I x).card - 2) + 1) := (Finset.sum_add_distrib).symm
    have h2 : ∑ x ∈ Ω₁, (((I x).card - 2) + 1) =
        ∑ x ∈ Ω₁, ((I x ∩ L).card + (I x ∩ O).card) :=
      Finset.sum_congr rfl fun x hx ↦ by
        rcases Finset.mem_filter.mp hx with ⟨hxB, hxne2⟩
        have hxge2 : 2 ≤ (I x).card := hI_ge x
        have hxc := h_in_card x hxB
        omega
    have hn1 : ∑ _x ∈ Ω₁, 1 = n₁ := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    rw [← hn1, h1, h2, Finset.sum_add_distrib]
  have hn1_le : 2 * n₁ ≤ L₁ + ∑ x ∈ Ω₁, (I x ∩ O).card := by
    calc
      2 * n₁ = ∑ _x ∈ Ω₁, 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Ω₁, ((I x ∩ L).card + (I x ∩ O).card) :=
        Finset.sum_le_sum fun x hx ↦ by
          rcases Finset.mem_filter.mp hx with ⟨hxB, hxne2⟩
          have hxge2 : 2 ≤ (I x).card := hI_ge x
          have hxc := h_in_card x hxB
          omega
      _ = L₁ + ∑ x ∈ Ω₁, (I x ∩ O).card := Finset.sum_add_distrib
  have he_total : e + n₁ = n₀ * (L.card - 2) + L₁ + D_O := by
    have he_split : e = (∑ x ∈ Ω₂, ((I x).card - 2) + ∑ x ∈ Ω₁, ((I x).card - 2)) +
        ∑ x ∈ (B c)ᶜ, ((I x).card - 2) := by
      dsimp only [e]
      rw [← Finset.sum_add_sum_compl (B c) fun x ↦ (I x).card - 2,
        ← Finset.sum_filter_add_sum_filter_not (B c) (fun x ↦ (I x).card = 2)]
    omega
  -- Apply upper size bound at c to get n₀ + ε c ≥ s + 1
  have hn0_card : (B c).card + n₀ = Fintype.card Ω := by
    simp [n₀]
  have hc_ub := (hsize c).2
  have hc_eps := hε c
  have hs_le_2n0 : s + 1 ≤ 2 * n₀ := by omega
  have hmul_n0 : (s + 1) * (L.card - 2) ≤ (2 * n₀) * (L.card - 2) :=
    Nat.mul_le_mul_right (L.card - 2) hs_le_2n0
  have hmul_2n0_eq : (2 * n₀) * (L.card - 2) = 2 * (n₀ * (L.card - 2)) :=
    Nat.mul_assoc 2 n₀ (L.card - 2)
  have hL_expand : L.card * (s + 1) = (s + 1) * (L.card - 2) + 2 * (s + 1) := by
    have hL_eq : L.card = (L.card - 2) + 2 := by omega
    conv_lhs => rw [hL_eq]
    rw [Nat.add_mul, Nat.mul_comm (L.card - 2) (s + 1)]
  omega

/-- Weighted pair-cover cardinality bound (additive form): if proper subsets `B₁, …, B_N` of a
finite ground set `Ω` with `|Ω| ≥ 2` cover every unordered pair of distinct points of `Ω` and
satisfy `s + εᵢ ≤ |Bᵢ| ≤ |Ω| - s - 1 + εᵢ` with `s ≥ 1` and `εᵢ ∈ {0, 1}`, then
`4 |Ω| + ∑ᵢ (s + εᵢ) ≤ 2 ∑ᵢ |Bᵢ| + 3 (s + 1)`. -/
theorem pairCover_weighted_card_bound {Ω : Type*} [Fintype Ω] {N s : ℕ}
    (hv : 2 ≤ Fintype.card Ω) (hs : 1 ≤ s)
    {B : Fin N → Finset Ω} (hproper : ∀ i, B i ⊂ Finset.univ)
    (hcov : ∀ x y : Ω, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)
    {ε : Fin N → ℕ} (hε : ∀ i, ε i ≤ 1)
    (hsize : ∀ i, s + ε i ≤ (B i).card ∧ (B i).card + s + 1 ≤ Fintype.card Ω + ε i) :
    4 * Fintype.card Ω + ∑ i, (s + ε i) ≤ 2 * ∑ i, (B i).card + 3 * (s + 1) := by
  classical
  let I : Ω → Finset (Fin N) := fun x ↦ Finset.univ.filter fun i ↦ x ∈ B i
  have hno_univ : ∀ i : Fin N, ∃ x : Ω, i ∉ I x := by
    intro i
    obtain ⟨x, -, hxB⟩ := Finset.exists_of_ssubset (hproper i)
    exact ⟨x, by simpa [I] using hxB⟩
  have hI_inter : ∀ x y : Ω, x ≠ y → (I x ∩ I y).Nonempty := by
    intro x y hxy
    obtain ⟨i, hx, hy⟩ := hcov x y hxy
    exact ⟨i, Finset.mem_inter.mpr ⟨by simpa [I] using hx, by simpa [I] using hy⟩⟩
  have hI_ge : ∀ x : Ω, 2 ≤ (I x).card := by
    intro x
    obtain ⟨y, hxy⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
    obtain ⟨i₀, hi₀⟩ := hI_inter x y hxy.symm
    have hpos : 1 ≤ (I x).card := Finset.card_pos.mpr ⟨i₀, (Finset.mem_inter.mp hi₀).1⟩
    by_contra hlt
    have hc1 : (I x).card = 1 := by omega
    obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨z, hzi⟩ := hno_univ i
    by_cases hzx : z = x
    · subst hzx
      exact hzi (by simp [hi_eq])
    · obtain ⟨j, hj⟩ := hI_inter x z (Ne.symm hzx)
      rcases Finset.mem_inter.mp hj with ⟨hjx, hjz⟩
      rw [hi_eq, Finset.mem_singleton] at hjx
      exact hzi (hjx ▸ hjz)
  -- Establish N ≥ 3
  obtain ⟨x₀, -⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card Ω)
  have hN_ge2 : 2 ≤ N := by
    have h1 := hI_ge x₀
    have h2 : (I x₀).card ≤ N := by
      simpa using Finset.card_le_univ (I x₀)
    omega
  have hN : 3 ≤ N := by
    by_contra hlt3
    have hN2 : N = 2 := by omega
    have hI_all : ∀ x : Ω, I x = Finset.univ := fun x ↦
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hN2, hI_ge x])
    let i₀ : Fin N := ⟨0, by omega⟩
    obtain ⟨z, hzi⟩ := hno_univ i₀
    exact hzi (by simp [hI_all z])
  -- Construct simple graph G of two-element incidence patterns on Fin N
  let G : SimpleGraph (Fin N) :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ x : Ω, I x = {u, v}
      symm := ⟨fun u v ⟨hne, x, hx⟩ ↦ ⟨hne.symm, x, by rw [Finset.pair_comm]; exact hx⟩⟩
      loopless := ⟨fun u ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hG_disj : ∀ a b c d : Fin N, G.Adj a b → G.Adj c d → a = c ∨ a = d ∨ b = c ∨ b = d := by
    rintro a b c d ⟨-, x, hx⟩ ⟨-, y, hy⟩
    by_cases hxy : x = y
    · subst hxy
      have ha : a ∈ ({c, d} : Finset (Fin N)) := by
        rw [← hy, hx]
        exact Finset.mem_insert_self a {b}
      rw [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · obtain ⟨k, hk⟩ := hI_inter x y hxy
      rcases Finset.mem_inter.mp hk with ⟨hkx, hky⟩
      rw [hx, Finset.mem_insert, Finset.mem_singleton] at hkx
      rw [hy, Finset.mem_insert, Finset.mem_singleton] at hky
      rcases hkx with rfl | rfl <;> rcases hky with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have hmeet_of_edge : ∀ (T : Finset (Fin N)) (u v : Fin N),
      u ∈ T → v ∈ T → G.Adj u v → ∀ x : Ω, (I x ∩ T).Nonempty := by
    rintro T u v huT hvT ⟨-, y, hy⟩ x
    by_cases hxy : x = y
    · subst hxy
      exact ⟨u, Finset.mem_inter.mpr ⟨by simp [hy], huT⟩⟩
    · obtain ⟨k, hk⟩ := hI_inter x y hxy
      rcases Finset.mem_inter.mp hk with ⟨hkx, hky⟩
      rw [hy, Finset.mem_insert, Finset.mem_singleton] at hky
      rcases hky with rfl | rfl
      · exact ⟨k, Finset.mem_inter.mpr ⟨hkx, huT⟩⟩
      · exact ⟨k, Finset.mem_inter.mpr ⟨hkx, hvT⟩⟩
  rcases @exists_star_center_or_triangle_of_no_disjoint_edges
      (Fin N) ⟨⟨0, by omega⟩⟩ G hG_disj with
    ⟨c, hstar⟩ | ⟨a, b, c, hab, hac, hbc, htri⟩
  · -- Star case with center c
    let L : Finset (Fin N) := Finset.univ.filter fun l ↦ G.Adj c l
    have hcL : c ∉ L := fun h ↦ G.loopless.irrefl c (Finset.mem_filter.mp h).2
    have h2_sub_star : ∀ x : Ω, (I x).card = 2 → I x ⊆ insert c L := by
      intro x hx2
      obtain ⟨u, v, huv, hx_eq⟩ := Finset.card_eq_two.mp hx2
      have hadj : G.Adj u v := ⟨huv, x, hx_eq⟩
      rcases hstar u v hadj with rfl | rfl
      · have hvL : v ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj⟩
        intro i hi
        rw [hx_eq, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hvL
      · have huL : u ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj.symm⟩
        intro i hi
        rw [hx_eq, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact Finset.mem_insert_of_mem huL
        · exact Finset.mem_insert_self _ _
    by_cases hr : 3 ≤ L.card
    · exact pairCover_bound_of_large_star hs B hcov ε hε hsize hI_ge c
        (fun u v huv hex ↦ hstar u v ⟨huv, hex⟩) L rfl hr
    · by_cases hL2 : L.card = 2
      · let T : Finset (Fin N) := insert c L
        have hT_card : T.card = 3 := by rw [Finset.card_insert_of_notMem hcL, hL2]
        obtain ⟨l₁, hl₁⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
        have hadj₁ : G.Adj c l₁ := (Finset.mem_filter.mp hl₁).2
        refine pairCover_bound_of_three_set B ε hε (fun i ↦ (hsize i).1) hI_ge T hT_card fun x ↦
          card_sdiff_le_two_mul_sub_two (I x) T (hI_ge x) (h2_sub_star x) fun _ ↦
            hmeet_of_edge T c l₁ (Finset.mem_insert_self c L) (Finset.mem_insert_of_mem hl₁)
              hadj₁ x
      · by_cases hL1 : L.card = 1
        · obtain ⟨l₁, hl₁_eq⟩ := Finset.card_eq_one.mp hL1
          have hl₁ : l₁ ∈ L := by simp [hl₁_eq]
          have hadj₁ : G.Adj c l₁ := (Finset.mem_filter.mp hl₁).2
          have hcl₁ : c ≠ l₁ := hadj₁.1
          have hpair_card : ({c, l₁} : Finset (Fin N)).card = 2 := Finset.card_pair hcl₁
          have hsdiff_pos : 0 < (Finset.univ \ ({c, l₁} : Finset (Fin N))).card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
              hpair_card]
            omega
          obtain ⟨d, hd⟩ := Finset.card_pos.mp hsdiff_pos
          have hd_not : d ∉ ({c, l₁} : Finset (Fin N)) := (Finset.mem_sdiff.mp hd).2
          let T : Finset (Fin N) := insert d {c, l₁}
          have hT_card : T.card = 3 := by
            rw [Finset.card_insert_of_notMem hd_not, hpair_card]
          have hsub_T : insert c L ⊆ T := by
            rw [hl₁_eq]
            exact Finset.subset_insert d {c, l₁}
          refine pairCover_bound_of_three_set B ε hε (fun i ↦ (hsize i).1) hI_ge T hT_card fun x ↦
            card_sdiff_le_two_mul_sub_two (I x) T (hI_ge x)
              (fun hx2 ↦ (h2_sub_star x hx2).trans hsub_T) fun _ ↦
                hmeet_of_edge T c l₁ (hsub_T (Finset.mem_insert_self c L))
                  (hsub_T (Finset.mem_insert_of_mem hl₁)) hadj₁ x
        · have hL0 : L.card = 0 := by omega
          have hL_empty : L = ∅ := Finset.card_eq_zero.mp hL0
          have hno2 : ∀ x : Ω, (I x).card ≠ 2 := by
            intro x hx2
            have hsub := h2_sub_star x hx2
            rw [hL_empty] at hsub
            have hle1 : (I x).card ≤ 1 := by
              simpa using Finset.card_le_card hsub
            omega
          by_cases hex3 : ∃ x : Ω, (I x).card = 3
          · obtain ⟨x₁, hx₁⟩ := hex3
            refine pairCover_bound_of_three_set B ε hε (fun i ↦ (hsize i).1) hI_ge (I x₁) hx₁
              fun x ↦ card_sdiff_le_two_mul_sub_two (I x) (I x₁) (hI_ge x)
                (fun hx2 ↦ False.elim (hno2 x hx2)) fun _ ↦ ?_
            by_cases hxx₁ : x = x₁
            · subst hxx₁
              rw [Finset.inter_self]
              exact Finset.card_pos.mp (by omega)
            · exact hI_inter x x₁ hxx₁
          · push Not at hex3
            have hN_card : 3 ≤ (Finset.univ : Finset (Fin N)).card := by simpa using hN
            obtain ⟨T, -, hT_card⟩ := Finset.exists_subset_card_eq hN_card
            exact pairCover_bound_of_three_set B ε hε (fun i ↦ (hsize i).1) hI_ge T hT_card fun x ↦
              card_sdiff_le_two_mul_sub_two (I x) T (hI_ge x)
                (fun hx2 ↦ False.elim (hno2 x hx2))
                (fun hx3 ↦ False.elim (hex3 x hx3))
  · -- Triangle case on {a, b, c}
    let T : Finset (Fin N) := {a, b, c}
    have hbc_mem : a ∉ ({b, c} : Finset (Fin N)) := by simp [hab, hac]
    have hT_card : T.card = 3 := by
      rw [Finset.card_insert_of_notMem hbc_mem, Finset.card_pair hbc]
    have hadj_ab : G.Adj a b := (htri a b).mpr (Or.inl rfl)
    refine pairCover_bound_of_three_set B ε hε (fun i ↦ (hsize i).1) hI_ge T hT_card fun x ↦
      card_sdiff_le_two_mul_sub_two (I x) T (hI_ge x) (fun hx2 ↦ ?_) fun _ ↦
        hmeet_of_edge T a b (by simp [T]) (by simp [T]) hadj_ab x
    obtain ⟨u, v, huv, hx_eq⟩ := Finset.card_eq_two.mp hx2
    have hsym := (htri u v).mp ⟨huv, x, hx_eq⟩
    intro i hi
    rw [hx_eq, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hsym with h | h | h <;> rw [Sym2.eq_iff] at h <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hi with rfl | rfl <;> simp [T]

/-- Weighted pair-cover cardinality bound (subtraction form): under the hypotheses of the weighted
pair-cover bound, `3 (s + 1) ≤ 4 |Ω|` and `4 |Ω| - 3 (s + 1) ≤ ∑ᵢ (2 |Bᵢ| - s - εᵢ)`. -/
theorem pairCover_weighted_sub_card_bound {Ω : Type*} [Fintype Ω] {N s : ℕ}
    (hv : 2 ≤ Fintype.card Ω) (hs : 1 ≤ s)
    {B : Fin N → Finset Ω} (hproper : ∀ i, B i ⊂ Finset.univ)
    (hcov : ∀ x y : Ω, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)
    {ε : Fin N → ℕ} (hε : ∀ i, ε i ≤ 1)
    (hsize : ∀ i, s + ε i ≤ (B i).card ∧ (B i).card + s + 1 ≤ Fintype.card Ω + ε i) :
    3 * (s + 1) ≤ 4 * Fintype.card Ω ∧
      4 * Fintype.card Ω - 3 * (s + 1) ≤ ∑ i, (2 * (B i).card - s - ε i) := by
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card Ω)
  obtain ⟨i₀, -⟩ := hcov x y hxy
  have hi₀_lb := (hsize i₀).1
  have hi₀_ub := (hsize i₀).2
  have hmain := pairCover_weighted_card_bound hv hs hproper hcov hε hsize
  have hsub_sum :
      (∑ i, (2 * (B i).card - s - ε i)) + ∑ i, (s + ε i) = 2 * ∑ i, (B i).card := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := (hsize i).1
    omega
  exact ⟨by omega, by omega⟩

end PairCover

end Papers.arxiv_2608_15257
