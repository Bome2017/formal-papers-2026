module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Lozano, Shahla Nasserasr, Thomas
   Wall, "Claw-free cubic graphs and zero forcing", arXiv:2607.12890v1,
   https://arxiv.org/abs/2607.12890v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2607_12890.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Henning–Löwenstein Unit Partition and Parity of Triangle Units (`arXiv:2607.12890v1`)

Formalization of the Henning–Löwenstein triangle/diamond vertex-set partition of connected
claw-free cubic graphs distinct from $K_4$, Proposition 2.1 (even order and even number $T$ of
triangle units), and structural characterizations of the extreme cases $T = 0$ (diamond necklaces
$N_D$) and $D = 0, T = 2$ (triangular prism $C_3 \Box K_2$), yielding $|V(G)| \ge 12$ for every
other connected diamond-free claw-free cubic graph.

## Main declarations

- **Henning–Löwenstein Unit Partition**: `exists_unique_unit_mem`, `pairwiseDisjoint_units`,
  `biUnion_units_eq_univ`, `card_eq_three_mul_add_four_mul`.
- **Proposition 2.1**: `even_card_of_cubic`, `even_triangleUnitCount`.
- **Extreme unit counts**: `exists_iso_diamondNecklace_of_triangleUnitCount_eq_zero`,
  `isDiamondFree_of_diamondUnitCount_eq_zero`,
  `exists_iso_prismC3K2_of_diamondUnitCount_eq_zero_of_triangleUnitCount_eq_two`,
  `twelve_le_card_of_isDiamondFree_of_ne_prismC3K2`.

## Source correspondence

Corresponds to Section 1 (line 118) and Section 2.1 (lines 456–470) of
`ClawFreeCubic-Lozano-Nasserasr-Wall.tex`:
- Henning–Löwenstein unit decomposition (`118`): `exists_unique_unit_mem`,
  `pairwiseDisjoint_units`, `biUnion_units_eq_univ`, `card_eq_three_mul_add_four_mul`.
- Proposition 2.1 (`462–466`): `even_card_of_cubic`, `even_triangleUnitCount`.
- Extreme cases $T = 0$ and $D = 0$ (`129–131`, `456–460`):
  `exists_iso_diamondNecklace_of_triangleUnitCount_eq_zero`,
  `isDiamondFree_of_diamondUnitCount_eq_zero`,
  `exists_iso_prismC3K2_of_diamondUnitCount_eq_zero_of_triangleUnitCount_eq_two`,
  `twelve_le_card_of_isDiamondFree_of_ne_prismC3K2`.

## Formalization Notes

The exclusion $G \not\cong K_4$ for the unique unit decomposition is stated explicitly as a
hypothesis (see `K4Counterexample.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2607_12890

open SimpleGraph

section LocalStructure

variable {V : Type*} {G : SimpleGraph V}

/-- In a claw-free graph, among any three distinct neighbors of `v`, at least two are adjacent. -/
private lemma exists_adj_of_isClawFree (hclaw : G.IsClawFree) {v x y z : V}
    (hx : G.Adj v x) (hy : G.Adj v y) (hz : G.Adj v z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    G.Adj x y ∨ G.Adj x z ∨ G.Adj y z := by
  classical
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  let t : Finset V := {x, y, z}
  have hsub : (t : Set V) ⊆ G.neighborSet v := by
    intro u hu
    simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hind : G.IsIndepSet (t : Set V) := by
    intro a ha b hb hab hadj
    simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact hab rfl | exact h1 hadj | exact h2 hadj | exact h3 hadj |
        exact h1 hadj.symm | exact h2 hadj.symm | exact h3 hadj.symm
  exact hclaw v hsub ⟨hind, by simp [t, hxy, hxz, hyz]⟩

/-- Every injective endofunction on a finite type has a positive period at any starting point. -/
private lemma exists_iterate_eq_self_of_injective {α : Type*} [Finite α]
    {f : α → α} (hf : Function.Injective f) (x₀ : α) :
    ∃ k : ℕ, 1 ≤ k ∧ f^[k] x₀ = x₀ := by
  classical
  have := Fintype.ofFinite α
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩
  let p : Equiv.Perm α := Equiv.ofBijective f hbij
  have hpow : p ^ Fintype.card (Equiv.Perm α) = 1 := pow_card_eq_one
  refine ⟨Fintype.card (Equiv.Perm α), Fintype.card_pos_iff.mpr ⟨p⟩, ?_⟩
  have hiter : ∀ k : ℕ, (p ^ k) x₀ = f^[k] x₀ := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']; rfl
  rw [← hiter, hpow, Equiv.Perm.coe_one, id_eq]

/-- A nonempty neighbor-closed subset of a connected graph equals `Finset.univ`. -/
private lemma eq_univ_of_closed_neighbors [Fintype V] (hconn : G.Connected) {S : Finset V}
    {v : V} (hv : v ∈ S) (hclosed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S) :
    S = Finset.univ := by
  ext w
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨p⟩ := hconn v w
  revert hv
  induction p with
  | nil => exact id
  | @cons a b c hab _ ih => intro ha; exact ih (hclosed a ha b hab)

/-- In a 3-regular graph, any three pairwise distinct neighbors of `u` form `G.neighborFinset u`. -/
private lemma neighborFinset_eq_triple [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {u a b c : V}
    (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    G.neighborFinset u = {a, b, c} := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl | rfl <;> assumption
  · rw [card_neighborFinset_eq_degree, hcubic u, Finset.card_insert_of_notMem,
      Finset.card_pair hbc]
    simp [hab, hac]

/-- A finite connected 3-regular graph not isomorphic to `K₄` contains no 4-clique. -/
private lemma not_four_clique_of_not_iso_top_four [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {v x y z : V}
    (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (havx : G.Adj v x) (havy : G.Adj v y) (havz : G.Adj v z)
    (haxy : G.Adj x y) (haxz : G.Adj x z) (hayz : G.Adj y z) : False := by
  classical
  let S : Finset V := {v, x, y, z}
  have hNv := neighborFinset_eq_triple hcubic havx havy havz hxy hxz hyz
  have hNx := neighborFinset_eq_triple hcubic havx.symm haxy haxz hvy hvz hyz
  have hNy := neighborFinset_eq_triple hcubic havy.symm haxy.symm hayz hvx hvz hxz
  have hNz := neighborFinset_eq_triple hcubic havz.symm haxz.symm hayz.symm hvx hvy hxy
  have hclosed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S := by
    intro u hu w huw
    rw [← mem_neighborFinset] at huw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with hu_v | hu_x | hu_y | hu_z
    · rw [hu_v, hNv] at huw; simp only [Finset.mem_insert, Finset.mem_singleton] at huw
      rcases huw with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rw [hu_x, hNx] at huw; simp only [Finset.mem_insert, Finset.mem_singleton] at huw
      rcases huw with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rw [hu_y, hNy] at huw; simp only [Finset.mem_insert, Finset.mem_singleton] at huw
      rcases huw with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rw [hu_z, hNz] at huw; simp only [Finset.mem_insert, Finset.mem_singleton] at huw
      rcases huw with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  have huniv : S = Finset.univ := eq_univ_of_closed_neighbors hconn (v := v) (by simp [S]) hclosed
  have hcard : Fintype.card V = 4 := by
    rw [← Finset.card_univ, ← huniv]; simp [S, hvx, hvy, hvz, hxy, hxz, hyz]
  let f : Fin 4 → V := ![v, x, y, z]
  have hinj : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩
  refine hnk4.false
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := by
        intro i j
        simp only [Equiv.ofBijective_apply, top_adj]
        fin_cases i <;> fin_cases j <;>
          simp [f, havx, havx.symm, havy, havy.symm, havz, havz.symm, haxy, haxy.symm,
            haxz, haxz.symm, hayz, hayz.symm] }

/-- Four vertices `a, b, c, d` with `a, b` nonadjacent tips and `c, d` adjacent hubs form a
diamond unit. -/
private lemma diamondUnit_of_four [DecidableEq V] {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hnab : ¬ G.Adj a b) (hca : G.Adj c a) (hcb : G.Adj c b) (hcd' : G.Adj c d)
    (hda : G.Adj d a) (hdb : G.Adj d b) :
    IsDiamondUnit G {a, b, c, d} := by
  classical
  have hn_ba : ¬ G.Adj b a := fun h ↦ hnab h.symm
  let g : Fin 4 → ({a, b, c, d} : Finset V)
    | 0 => ⟨a, by simp⟩
    | 1 => ⟨c, by simp⟩
    | 2 => ⟨d, by simp⟩
    | 3 => ⟨b, by simp⟩
  have hinj : Function.Injective g := by
    intro i j hij
    have hval : (g i).1 = (g j).1 := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  have hcard : Fintype.card ({a, b, c, d} : Finset V) = 4 := by
    rw [Fintype.card_coe]; simp [hab, hac, had, hbc, hbd, hcd]
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, by simp [hcard]⟩
  exact ⟨{ toEquiv := Equiv.ofBijective g hbij
           map_rel_iff' := by
             intro i j
             simp only [Equiv.ofBijective_apply, induce_adj, diamondGraph_adj]
             fin_cases i <;> fin_cases j <;>
               simp [g, hcd', hcd'.symm, hnab, hn_ba, hca, hca.symm,
                 hcb, hcb.symm, hda, hda.symm, hdb, hdb.symm] }⟩

/-- Structural decomposition of a diamond unit `d` containing `v` into tip vs. hub cases. -/
private lemma mem_diamondUnit_structure [DecidableEq V] {d : Finset V} {v : V}
    (hd : IsDiamondUnit G d) (hv : v ∈ d) :
    (∃ a b c : V, d = {v, a, b, c} ∧
        v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ G.Adj c a ∧ G.Adj c b ∧ ¬ G.Adj v c) ∨
      (∃ a b c : V, d = {v, a, b, c} ∧
        v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj b a ∧ G.Adj b c ∧ ¬ G.Adj a c) := by
  obtain ⟨e⟩ := hd
  obtain ⟨i, hi_eq⟩ : ∃ i : Fin 4, e i = ⟨v, hv⟩ := ⟨e.symm ⟨v, hv⟩, e.apply_symm_apply _⟩
  have hi : (e i).1 = v := congrArg Subtype.val hi_eq
  have hd_eq : d = {(e 0).1, (e 1).1, (e 2).1, (e 3).1} := by
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨j, hj_eq⟩ : ∃ j : Fin 4, e j = ⟨w, hw⟩ := ⟨e.symm ⟨w, hw⟩, e.apply_symm_apply _⟩
      have hj : (e j).1 = w := congrArg Subtype.val hj_eq
      fin_cases j <;> simp [← hj]
    · rcases hw with rfl | rfl | rfl | rfl <;> exact Subtype.prop _
  have hadj : ∀ p q : Fin 4, SimpleGraph.diamondGraph.Adj p q ↔ G.Adj (e p).1 (e q).1 :=
    fun p q ↦ e.map_adj_iff.symm
  have hinj : ∀ p q : Fin 4, (e p).1 = (e q).1 ↔ p = q := fun p q ↦
    ⟨fun h ↦ e.injective (Subtype.ext h), fun h ↦ by rw [h]⟩
  have hvi : v = (e i).1 := hi.symm
  fin_cases i
  · exact Or.inl ⟨(e 1).1, (e 2).1, (e 3).1,
      hd_eq.trans (congrArg (fun x ↦ ({x, (e 1).1, (e 2).1, (e 3).1} : Finset V)) hi),
      by rw [hvi]; exact mt (hinj 0 1).mp (by decide),
      by rw [hvi]; exact mt (hinj 0 2).mp (by decide),
      by rw [hvi]; exact mt (hinj 0 3).mp (by decide),
      mt (hinj 1 2).mp (by decide), mt (hinj 1 3).mp (by decide), mt (hinj 2 3).mp (by decide),
      by rw [hvi]; exact (hadj 0 1).mp (by decide),
      by rw [hvi]; exact (hadj 0 2).mp (by decide),
      (hadj 1 2).mp (by decide), (hadj 3 1).mp (by decide), (hadj 3 2).mp (by decide),
      by rw [hvi]; exact mt (hadj 0 3).mpr (by decide)⟩
  · have hperm : ({(e 0).1, (e 1).1, (e 2).1, (e 3).1} : Finset V) =
        {(e 1).1, (e 0).1, (e 2).1, (e 3).1} := by
      ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact Or.inr ⟨(e 0).1, (e 2).1, (e 3).1,
      hd_eq.trans (hperm.trans
        (congrArg (fun x ↦ ({x, (e 0).1, (e 2).1, (e 3).1} : Finset V)) hi)),
      by rw [hvi]; exact mt (hinj 1 0).mp (by decide),
      by rw [hvi]; exact mt (hinj 1 2).mp (by decide),
      by rw [hvi]; exact mt (hinj 1 3).mp (by decide),
      mt (hinj 0 2).mp (by decide), mt (hinj 0 3).mp (by decide), mt (hinj 2 3).mp (by decide),
      by rw [hvi]; exact (hadj 1 0).mp (by decide),
      by rw [hvi]; exact (hadj 1 2).mp (by decide),
      by rw [hvi]; exact (hadj 1 3).mp (by decide),
      (hadj 2 0).mp (by decide), (hadj 2 3).mp (by decide),
      mt (hadj 0 3).mpr (by decide)⟩
  · have hperm : ({(e 0).1, (e 1).1, (e 2).1, (e 3).1} : Finset V) =
        {(e 2).1, (e 0).1, (e 1).1, (e 3).1} := by
      ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact Or.inr ⟨(e 0).1, (e 1).1, (e 3).1,
      hd_eq.trans (hperm.trans
        (congrArg (fun x ↦ ({x, (e 0).1, (e 1).1, (e 3).1} : Finset V)) hi)),
      by rw [hvi]; exact mt (hinj 2 0).mp (by decide),
      by rw [hvi]; exact mt (hinj 2 1).mp (by decide),
      by rw [hvi]; exact mt (hinj 2 3).mp (by decide),
      mt (hinj 0 1).mp (by decide), mt (hinj 0 3).mp (by decide), mt (hinj 1 3).mp (by decide),
      by rw [hvi]; exact (hadj 2 0).mp (by decide),
      by rw [hvi]; exact (hadj 2 1).mp (by decide),
      by rw [hvi]; exact (hadj 2 3).mp (by decide),
      (hadj 1 0).mp (by decide), (hadj 1 3).mp (by decide),
      mt (hadj 0 3).mpr (by decide)⟩
  · have hperm : ({(e 0).1, (e 1).1, (e 2).1, (e 3).1} : Finset V) =
        {(e 3).1, (e 1).1, (e 2).1, (e 0).1} := by
      ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact Or.inl ⟨(e 1).1, (e 2).1, (e 0).1,
      hd_eq.trans (hperm.trans
        (congrArg (fun x ↦ ({x, (e 1).1, (e 2).1, (e 0).1} : Finset V)) hi)),
      by rw [hvi]; exact mt (hinj 3 1).mp (by decide),
      by rw [hvi]; exact mt (hinj 3 2).mp (by decide),
      by rw [hvi]; exact mt (hinj 3 0).mp (by decide),
      mt (hinj 1 2).mp (by decide), mt (hinj 1 0).mp (by decide), mt (hinj 2 0).mp (by decide),
      by rw [hvi]; exact (hadj 3 1).mp (by decide),
      by rw [hvi]; exact (hadj 3 2).mp (by decide),
      (hadj 1 2).mp (by decide), (hadj 0 1).mp (by decide), (hadj 0 2).mp (by decide),
      by rw [hvi]; exact mt (hadj 3 0).mpr (by decide)⟩

/-- Structural decomposition of a triangle unit `t` containing `v`. -/
private lemma mem_triangleUnit_structure [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {t : Finset V} {v : V}
    (ht : IsTriangleUnit G t) (hv : v ∈ t) :
    ∃ a b : V, t = {v, a, b} ∧ v ≠ a ∧ v ≠ b ∧ a ≠ b ∧
      G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧
      ∀ w : V, w ≠ v → w ≠ a → w ≠ b → ¬ (G.Adj w a ∧ G.Adj w b) := by
  obtain ⟨hcl, hnodiam⟩ := ht
  obtain ⟨u, w, z, huw, huz, hwz, rfl⟩ := Finset.card_eq_three.mp hcl.card_eq
  have hcl' := hcl.isClique
  have h1 : G.Adj u w := hcl' (by simp) (by simp) huw
  have h2 : G.Adj u z := hcl' (by simp) (by simp) huz
  have h3 : G.Adj w z := hcl' (by simp) (by simp) hwz
  suffices hgen : ∀ x y : V, v ≠ x → v ≠ y → x ≠ y →
      {u, w, z} = ({v, x, y} : Finset V) →
      G.Adj v x → G.Adj v y → G.Adj x y →
      ∃ a b : V, ({u, w, z} : Finset V) = {v, a, b} ∧ v ≠ a ∧ v ≠ b ∧ a ≠ b ∧
        G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧
        ∀ q : V, q ≠ v → q ≠ a → q ≠ b → ¬ (G.Adj q a ∧ G.Adj q b) by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hgen w z huw huz hwz rfl h1 h2 h3
    · refine hgen u z huw.symm hwz huz (by ext q; simp; tauto) h1.symm h3 h2
    · refine hgen u w huz.symm hwz.symm huw (by ext q; simp; tauto) h2.symm h3.symm h1
  intro a b hva hvb hab heq hav hbv hab'
  refine ⟨a, b, heq, hva, hvb, hab, hav, hbv, hab', fun q hqv hqa hqb ⟨hqa', hqb'⟩ ↦ ?_⟩
  by_cases hqv' : G.Adj v q
  · exact not_four_clique_of_not_iso_top_four hconn hcubic hnk4 hva hvb hqv.symm hab
      hqa.symm hqb.symm hav hbv hqv' hab' hqa'.symm hqb'.symm
  · have hdiam : IsDiamondUnit G {v, q, a, b} :=
      diamondUnit_of_four hqv.symm hva hvb hqa hqb hab hqv' hav.symm hqa'.symm hab' hbv.symm
        hqb'.symm
    refine hnodiam {v, q, a, b} hdiam ?_
    rw [heq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto

/-- When `G.neighborFinset v = {a, b, c}` has two edges `G.Adj a b` and `G.Adj c a`,
`{v, a, b, c}` is the unique unit containing `v`. -/
private lemma exists_unique_unit_of_two_edges [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {v a b c : V}
    (hNv : G.neighborFinset v = {a, b, c})
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hav : G.Adj v a) (hbv : G.Adj v b) (hcv : G.Adj v c)
    (hab' : G.Adj a b) (hca : G.Adj c a) :
    ∃! u : Finset V, v ∈ u ∧ (IsTriangleUnit G u ∨ IsDiamondUnit G u) := by
  have hncb : ¬ G.Adj c b := fun hcb ↦
    not_four_clique_of_not_iso_top_four hconn hcubic hnk4 hva hvb hvc hab hac hbc
      hav hbv hcv hab' hca.symm hcb.symm
  have hdiam0 : IsDiamondUnit G {b, c, v, a} :=
    diamondUnit_of_four hbc hvb.symm hab.symm hvc.symm hac.symm hva (fun h ↦ hncb h.symm)
      hbv hcv hav hab' hca.symm
  have hdiam : IsDiamondUnit G {v, a, b, c} := by
    have heq : ({b, c, v, a} : Finset V) = {v, a, b, c} := by
      ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rwa [heq] at hdiam0
  have hNa : G.neighborFinset a = {v, b, c} :=
    neighborFinset_eq_triple hcubic hav.symm hab' hca.symm hvb hvc hbc
  refine ⟨{v, a, b, c}, ⟨by simp, Or.inr hdiam⟩, fun u' ⟨hv', hu'⟩ ↦ ?_⟩
  rcases hu' with htri' | hdiam'
  · obtain ⟨p, q, hu'_eq, _, _, _, hvp, hvq, _, _⟩ :=
      mem_triangleUnit_structure hconn hcubic hnk4 htri' hv'
    refine absurd (fun x hx ↦ ?_) (htri'.2 {v, a, b, c} hdiam)
    rw [hu'_eq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with hx_v | hx_p | hx_q
    · exact Or.inl hx_v
    · have hp : p ∈ ({a, b, c} : Finset V) := by rw [← hNv, mem_neighborFinset]; exact hvp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp_a | hp_b | hp_c
      · exact Or.inr (Or.inl (hx_p.trans hp_a))
      · exact Or.inr (Or.inr (Or.inl (hx_p.trans hp_b)))
      · exact Or.inr (Or.inr (Or.inr (hx_p.trans hp_c)))
    · have hq : q ∈ ({a, b, c} : Finset V) := by rw [← hNv, mem_neighborFinset]; exact hvq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with hq_a | hq_b | hq_c
      · exact Or.inr (Or.inl (hx_q.trans hq_a))
      · exact Or.inr (Or.inr (Or.inl (hx_q.trans hq_b)))
      · exact Or.inr (Or.inr (Or.inr (hx_q.trans hq_c)))
  · rcases mem_diamondUnit_structure hdiam' hv' with
      ⟨p, q, w, _, _, _, hvw, hpq, _, _, hvp, hvq, hpq', hwp, hwq, _⟩ |
      ⟨p, q, r, hu'_eq, _, _, _, hpq, hpr, hqr, hvp, hvq, hvr, _, _, _⟩
    · exfalso
      have hp : p ∈ ({a, b, c} : Finset V) := by rw [← hNv, mem_neighborFinset]; exact hvp
      have hq : q ∈ ({a, b, c} : Finset V) := by rw [← hNv, mem_neighborFinset]; exact hvq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      have hcases : (p = a ∧ q = b) ∨ (p = b ∧ q = a) ∨ (p = a ∧ q = c) ∨ (p = c ∧ q = a) := by
        rcases hp with hp_a | hp_b | hp_c <;> rcases hq with hq_a | hq_b | hq_c
        · exact absurd (hp_a.trans hq_a.symm) (G.ne_of_adj hpq')
        · exact Or.inl ⟨hp_a, hq_b⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hp_a, hq_c⟩))
        · exact Or.inr (Or.inl ⟨hp_b, hq_a⟩)
        · exact absurd (hp_b.trans hq_b.symm) (G.ne_of_adj hpq')
        · exact absurd (hp_b ▸ hq_c ▸ hpq'.symm) hncb
        · exact Or.inr (Or.inr (Or.inr ⟨hp_c, hq_a⟩))
        · exact absurd (hp_c ▸ hq_b ▸ hpq') hncb
        · exact absurd (hp_c.trans hq_c.symm) (G.ne_of_adj hpq')
      have hwa : G.Adj w a := by
        rcases hcases with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> assumption
      have hw_mem : w ∈ G.neighborFinset a := (mem_neighborFinset G a w).mpr hwa.symm
      rw [hNa] at hw_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
      rcases hw_mem with hw_v | hw_b | hw_c
      · exact hvw hw_v.symm
      · rcases hcases with ⟨_, hq_b⟩ | ⟨hp_b, _⟩ | ⟨_, hq_c⟩ | ⟨hp_c, _⟩
        · exact G.ne_of_adj hwq (hw_b.trans hq_b.symm)
        · exact G.ne_of_adj hwp (hw_b.trans hp_b.symm)
        · exact hncb (hq_c ▸ hw_b ▸ hwq.symm)
        · exact hncb (hp_c ▸ hw_b ▸ hwp.symm)
      · rcases hcases with ⟨_, hq_b⟩ | ⟨hp_b, _⟩ | ⟨_, hq_c⟩ | ⟨hp_c, _⟩
        · exact hncb (hw_c ▸ hq_b ▸ hwq)
        · exact hncb (hw_c ▸ hp_b ▸ hwp)
        · exact G.ne_of_adj hwq (hw_c.trans hq_c.symm)
        · exact G.ne_of_adj hwp (hw_c.trans hp_c.symm)
    · have hp : p ∈ ({a, b, c} : Finset V) := by rw [← hNv, mem_neighborFinset]; exact hvp
      have hq : q ∈ ({a, b, c} : Finset V) := by rw [← hNv, mem_neighborFinset]; exact hvq
      have hr : r ∈ ({a, b, c} : Finset V) := by rw [← hNv, mem_neighborFinset]; exact hvr
      have hpqr : ({p, q, r} : Finset V) = {a, b, c} := by
        refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · simp [hpq, hpr, hqr, hab, hac, hbc]
      rw [hu'_eq]
      calc ({v, p, q, r} : Finset V) = insert v {p, q, r} := rfl
        _ = insert v {a, b, c} := by rw [hpqr]
        _ = {v, a, b, c} := rfl

/-- When `G.neighborFinset v = {a, b, c}` has a unique edge `G.Adj a b`, `v` belongs to a unique
triangle or diamond unit. -/
private lemma exists_unique_unit_of_one_edge [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {v a b c : V}
    (hNv : G.neighborFinset v = {a, b, c})
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hav : G.Adj v a) (hbv : G.Adj v b)
    (hab' : G.Adj a b) (hnca : ¬ G.Adj c a) (hncb : ¬ G.Adj c b) :
    ∃! u : Finset V, v ∈ u ∧ (IsTriangleUnit G u ∨ IsDiamondUnit G u) := by
  have pair_eq : ∀ p q : V, G.Adj v p → G.Adj v q → G.Adj p q →
      ({p, q} : Finset V) = {a, b} := by
    intro p q hvp hvq hpq
    have hp : p ∈ ({a, b, c} : Finset V) := by rw [← hNv, mem_neighborFinset]; exact hvp
    have hq : q ∈ ({a, b, c} : Finset V) := by rw [← hNv, mem_neighborFinset]; exact hvq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact absurd hpq (G.loopless.irrefl _)
    · rfl
    · exact absurd hpq.symm hnca
    · exact Finset.pair_comm p q
    · exact absurd hpq (G.loopless.irrefl _)
    · exact absurd hpq.symm hncb
    · exact absurd hpq hnca
    · exact absurd hpq hncb
    · exact absurd hpq (G.loopless.irrefl _)
  have no_hub : ∀ p q r : V, p ≠ q → p ≠ r → q ≠ r →
      G.Adj v p → G.Adj v q → G.Adj v r → G.Adj q p → G.Adj q r → False := by
    intro p q r hpq hpr hqr hvp hvq hvr hqp hqr'
    have h1 := pair_eq q p hvq hvp hqp
    have h2 := pair_eq q r hvq hvr hqr'
    have hq_ab : q ∈ ({a, b} : Finset V) := by rw [← h1]; simp
    have hp_ab : p ∈ ({a, b} : Finset V) := by rw [← h1]; simp
    have hr_ab : r ∈ ({a, b} : Finset V) := by rw [← h2]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq_ab hp_ab hr_ab
    rcases hq_ab with rfl | rfl <;> rcases hp_ab with rfl | rfl <;>
      rcases hr_ab with rfl | rfl <;> first | exact hpq rfl | exact hqr rfl | exact hpr rfl
  by_cases hw : ∃ w : V, w ≠ v ∧ w ≠ a ∧ w ≠ b ∧ G.Adj w a ∧ G.Adj w b
  · obtain ⟨w, hwv, hwa, hwb, hwa', hwb'⟩ := hw
    have hnvw : ¬ G.Adj v w := fun hvw ↦
      not_four_clique_of_not_iso_top_four hconn hcubic hnk4 hva hvb hwv.symm hab hwa.symm hwb.symm
        hav hbv hvw hab' hwa'.symm hwb'.symm
    have hdiam : IsDiamondUnit G {v, w, a, b} :=
      diamondUnit_of_four hwv.symm hva hvb hwa hwb hab hnvw hav.symm hwa'.symm hab' hbv.symm
        hwb'.symm
    have hNa : G.neighborFinset a = {v, b, w} :=
      neighborFinset_eq_triple hcubic hav.symm hab' hwa'.symm hvb hwv.symm hwb.symm
    refine ⟨{v, w, a, b}, ⟨by simp, Or.inr hdiam⟩, fun u' ⟨hv', hu'⟩ ↦ ?_⟩
    rcases hu' with htri' | hdiam'
    · obtain ⟨p, q, rfl, _, _, _, hvp, hvq, hpq, _⟩ :=
        mem_triangleUnit_structure hconn hcubic hnk4 htri' hv'
      have hpq_eq := pair_eq p q hvp hvq hpq
      refine absurd (fun x hx ↦ ?_) (htri'.2 {v, w, a, b} hdiam)
      have hx' : x ∈ insert v ({p, q} : Finset V) := hx
      rw [hpq_eq] at hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢; tauto
    · rcases mem_diamondUnit_structure hdiam' hv' with
        ⟨p, q, w', hu'_eq, _, _, hw'v, _, hw'p, hw'q, hvp, hvq, hpq, hw'p', hw'q', _⟩ |
        ⟨p, q, r, _, _, _, _, hpq, hpr, hqr, hvp, hvq, hvr, hqp, hqr', _⟩
      · have hpq_eq := pair_eq p q hvp hvq hpq
        have hp_ab : p ∈ ({a, b} : Finset V) := by rw [← hpq_eq]; simp
        have hq_ab : q ∈ ({a, b} : Finset V) := by rw [← hpq_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_ab hq_ab
        have hw'a : G.Adj w' a := by
          rcases hp_ab with rfl | rfl <;> rcases hq_ab with rfl | rfl <;>
            first | exact (G.loopless.irrefl _ hpq).elim | exact hw'p' | exact hw'q'
        have hw'_mem : w' ∈ G.neighborFinset a := (mem_neighborFinset G a w').mpr hw'a.symm
        rw [hNa] at hw'_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw'_mem
        rcases hw'_mem with rfl | rfl | rfl
        · exact (hw'v rfl).elim
        · exfalso
          rcases hp_ab with rfl | rfl <;> rcases hq_ab with rfl | rfl <;>
            first | exact (G.loopless.irrefl _ hpq).elim | exact hw'p rfl | exact hw'q rfl
        · rw [hu'_eq]
          rcases hp_ab with hp_a | hp_b <;> rcases hq_ab with hq_a | hq_b
          · exact (G.ne_of_adj hpq (hp_a.trans hq_a.symm)).elim
          · rw [hp_a, hq_b]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · rw [hp_b, hq_a]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · exact (G.ne_of_adj hpq (hp_b.trans hq_b.symm)).elim
      · exact (no_hub p q r hpq hpr hqr hvp hvq hvr hqp hqr').elim
  · have htri : IsTriangleUnit G {v, a, b} := by
      refine ⟨⟨fun x hx y hy hxy ↦ ?_, ?_⟩, fun d hd hsub ↦ ?_⟩
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact (hxy rfl).elim | exact hav | exact hbv | exact hav.symm |
            exact hab' | exact hbv.symm | exact hab'.symm
      · simp [hva, hvb, hab]
      · rcases mem_diamondUnit_structure hd (hsub (Finset.mem_insert_self v {a, b})) with
          ⟨p, q, w, _, _, _, hwv, _, hwp, hwq, hvp, hvq, hpq, hwp', hwq', _⟩ |
          ⟨p, q, r, _, _, _, _, hpq, hpr, hqr, hvp, hvq, hvr, hqp, hqr', _⟩
        · have hpq_eq := pair_eq p q hvp hvq hpq
          have hp_ab : p ∈ ({a, b} : Finset V) := by rw [← hpq_eq]; simp
          have hq_ab : q ∈ ({a, b} : Finset V) := by rw [← hpq_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp_ab hq_ab
          rcases hp_ab with hp_a | hp_b <;> rcases hq_ab with hq_a | hq_b
          · exact G.ne_of_adj hpq (hp_a.trans hq_a.symm)
          · exact hw ⟨w, hwv.symm, hp_a ▸ hwp.symm, hq_b ▸ hwq.symm, hp_a ▸ hwp', hq_b ▸ hwq'⟩
          · exact hw ⟨w, hwv.symm, hq_a ▸ hwq.symm, hp_b ▸ hwp.symm, hq_a ▸ hwq', hp_b ▸ hwp'⟩
          · exact G.ne_of_adj hpq (hp_b.trans hq_b.symm)
        · exact no_hub p q r hpq hpr hqr hvp hvq hvr hqp hqr'
    refine ⟨{v, a, b}, ⟨by simp, Or.inl htri⟩, fun u' ⟨hv', hu'⟩ ↦ ?_⟩
    rcases hu' with htri' | hdiam'
    · obtain ⟨p, q, hu'_eq, _, _, _, hvp, hvq, hpq, _⟩ :=
        mem_triangleUnit_structure hconn hcubic hnk4 htri' hv'
      calc u' = insert v {p, q} := hu'_eq
        _ = insert v {a, b} := by rw [pair_eq p q hvp hvq hpq]
        _ = {v, a, b} := rfl
    · exfalso
      rcases mem_diamondUnit_structure hdiam' hv' with
        ⟨p, q, w, _, _, _, hwv, _, hwp, hwq, hvp, hvq, hpq, hwp', hwq', _⟩ |
        ⟨p, q, r, _, _, _, _, hpq, hpr, hqr, hvp, hvq, hvr, hqp, hqr', _⟩
      · have hpq_eq := pair_eq p q hvp hvq hpq
        have hp_ab : p ∈ ({a, b} : Finset V) := by rw [← hpq_eq]; simp
        have hq_ab : q ∈ ({a, b} : Finset V) := by rw [← hpq_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_ab hq_ab
        rcases hp_ab with hp_a | hp_b <;> rcases hq_ab with hq_a | hq_b
        · exact G.ne_of_adj hpq (hp_a.trans hq_a.symm)
        · exact hw ⟨w, hwv.symm, hp_a ▸ hwp.symm, hq_b ▸ hwq.symm, hp_a ▸ hwp', hq_b ▸ hwq'⟩
        · exact hw ⟨w, hwv.symm, hq_a ▸ hwq.symm, hp_b ▸ hwp.symm, hq_a ▸ hwq', hp_b ▸ hwp'⟩
        · exact G.ne_of_adj hpq (hp_b.trans hq_b.symm)
      · exact no_hub p q r hpq hpr hqr hvp hvq hvr hqp hqr'

end LocalStructure

section UnitPartitionAndProp21

variable {V : Type*} {G : SimpleGraph V}

/-- **Henning–Löwenstein Unit Partition (existence and uniqueness)**: in any finite connected
claw-free cubic graph `G` not isomorphic to $K_4$, every vertex belongs to a unique triangle unit
or diamond unit. -/
theorem exists_unique_unit_mem [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (v : V) :
    ∃! u : Finset V, v ∈ u ∧ (IsTriangleUnit G u ∨ IsDiamondUnit G u) := by
  classical
  have hcardN : (G.neighborFinset v).card = 3 := by
    rw [card_neighborFinset_eq_degree, hcubic v]
  obtain ⟨x, y, z, hxy, hxz, hyz, hNv⟩ := Finset.card_eq_three.mp hcardN
  have hx : G.Adj v x := (mem_neighborFinset G v x).mp (by rw [hNv]; simp)
  have hy : G.Adj v y := (mem_neighborFinset G v y).mp (by rw [hNv]; simp)
  have hz : G.Adj v z := (mem_neighborFinset G v z).mp (by rw [hNv]; simp)
  have handle_edge : ∀ a b c : V, G.neighborFinset v = {a, b, c} →
      a ≠ b → a ≠ c → b ≠ c → G.Adj v a → G.Adj v b → G.Adj v c → G.Adj a b →
      ∃! u : Finset V, v ∈ u ∧ (IsTriangleUnit G u ∨ IsDiamondUnit G u) := by
    intro a b c hN hab hac hbc hav hbv hcv hab'
    by_cases hca : G.Adj c a
    · exact exists_unique_unit_of_two_edges hconn hcubic hnk4 hN
        (G.ne_of_adj hav) (G.ne_of_adj hbv) (G.ne_of_adj hcv) hab hac hbc hav hbv hcv hab' hca
    · by_cases hcb : G.Adj c b
      · have hN' : G.neighborFinset v = {b, a, c} := by
          rw [hN]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact exists_unique_unit_of_two_edges hconn hcubic hnk4 hN'
          (G.ne_of_adj hbv) (G.ne_of_adj hav) (G.ne_of_adj hcv) hab.symm hbc hac
          hbv hav hcv hab'.symm hcb
      · exact exists_unique_unit_of_one_edge hconn hcubic hnk4 hN
          (G.ne_of_adj hav) (G.ne_of_adj hbv) hab hac hbc hav hbv hab' hca hcb
  rcases exists_adj_of_isClawFree hclaw hx hy hz hxy hxz hyz with hadj | hadj | hadj
  · exact handle_edge x y z hNv hxy hxz hyz hx hy hz hadj
  · refine handle_edge x z y ?_ hxz hxy hyz.symm hx hz hy hadj
    rw [hNv]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine handle_edge y z x ?_ hyz hxy.symm hxz.symm hy hz hx hadj
    rw [hNv]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- **Henning–Löwenstein Unit Partition (pairwise disjointness)**: distinct triangle or diamond
units in a finite connected claw-free cubic graph `G ≇ K₄` are pairwise disjoint. -/
theorem pairwiseDisjoint_units [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) :
    ((triangleUnits G ∪ diamondUnits G : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint
      id := by
  intro u₁ hu₁ u₂ hu₂ hne
  change Disjoint u₁ u₂
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  apply hne
  simp only [Finset.mem_coe, Finset.mem_union,
    mem_triangleUnits_iff, mem_diamondUnits_iff] at hu₁ hu₂
  obtain ⟨u, _, huniq⟩ := exists_unique_unit_mem hconn hclaw hcubic hnk4 v
  exact (huniq u₁ ⟨hv₁, hu₁⟩).trans (huniq u₂ ⟨hv₂, hu₂⟩).symm

/-- **Henning–Löwenstein Unit Partition (covering)**: the triangle units and diamond units of a
finite connected claw-free cubic graph `G ≇ K₄` cover `Finset.univ`. -/
theorem biUnion_units_eq_univ [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) :
    (triangleUnits G).biUnion id ∪ (diamondUnits G).biUnion id = Finset.univ := by
  ext v
  simp only [Finset.mem_union, Finset.mem_biUnion, id_eq, mem_triangleUnits_iff,
    mem_diamondUnits_iff, Finset.mem_univ, iff_true]
  obtain ⟨u, ⟨hv, hu⟩, _⟩ := exists_unique_unit_mem hconn hclaw hcubic hnk4 v
  rcases hu with htri | hdiam
  · exact Or.inl ⟨u, htri, hv⟩
  · exact Or.inr ⟨u, hdiam, hv⟩

/-- **Henning–Löwenstein Unit Partition (vertex count formula)**: for any finite connected
claw-free cubic graph `G ≇ K₄`, $|V(G)| = 3T + 4D$. -/
theorem card_eq_three_mul_add_four_mul [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) :
    Fintype.card V = 3 * triangleUnitCount G + 4 * diamondUnitCount G := by
  classical
  have hdisj_sets : Disjoint (triangleUnits G) (diamondUnits G) := by
    rw [Finset.disjoint_left]
    intro u htri hdiam
    have h3 := ((mem_triangleUnits_iff G u).mp htri).card_eq
    have h4 := ((mem_diamondUnits_iff G u).mp hdiam).card_eq
    omega
  have hunion : (triangleUnits G ∪ diamondUnits G).biUnion id = Finset.univ := by
    rw [Finset.union_biUnion, biUnion_units_eq_univ hconn hclaw hcubic hnk4]
  have hcardV : Fintype.card V = ((triangleUnits G ∪ diamondUnits G).biUnion id).card := by
    rw [hunion, Finset.card_univ]
  rw [hcardV, Finset.card_biUnion (pairwiseDisjoint_units hconn hclaw hcubic hnk4),
    Finset.sum_union hdisj_sets, triangleUnitCount_def, diamondUnitCount_def]
  have hsumT : ∑ u ∈ triangleUnits G, (id u).card = 3 * (triangleUnits G).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun u hu ↦ ((mem_triangleUnits_iff G u).mp hu).card_eq
  have hsumD : ∑ u ∈ diamondUnits G, (id u).card = 4 * (diamondUnits G).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun u hu ↦ ((mem_diamondUnits_iff G u).mp hu).card_eq
  rw [hsumT, hsumD]

/-- **Proposition 2.1 (even order)**: every finite cubic graph has an even number of vertices,
via the handshaking lemma $3|V(G)| = 2|E(G)|$. -/
theorem even_card_of_cubic [Fintype V] [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) : Even (Fintype.card V) := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    simp [hcubic.degree_eq, mul_comm]
  rw [hdeg] at hsum
  exact ⟨G.edgeFinset.card - Fintype.card V, by omega⟩

/-- **Proposition 2.1 (line 462)**: every finite connected claw-free cubic graph `G ≇ K₄` has an
even number $T$ of triangle units. -/
theorem even_triangleUnitCount [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) :
    Even (triangleUnitCount G) := by
  obtain ⟨k, hk⟩ := even_card_of_cubic hcubic
  have hcard := card_eq_three_mul_add_four_mul hconn hclaw hcubic hnk4
  exact ⟨k - triangleUnitCount G - 2 * diamondUnitCount G, by omega⟩

end UnitPartitionAndProp21

section ExtremeUnitCounts

variable {V : Type*} {G : SimpleGraph V}

/-- **Diamond-free unit count characterization**: if a finite connected claw-free cubic graph
`G ≇ K₄` has $D = 0$ diamond units, then `G` is diamond-free and $|V(G)| = 3T$. -/
theorem isDiamondFree_of_diamondUnitCount_eq_zero [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (hD : diamondUnitCount G = 0) :
    IsDiamondFree G ∧ Fintype.card V = 3 * triangleUnitCount G := by
  classical
  refine ⟨⟨fun f ↦ ?_⟩, ?_⟩
  · let s : Finset V := Finset.univ.map f.toEmbedding
    have hcard : Fintype.card s = 4 := by
      rw [Fintype.card_coe, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    let g : Fin 4 → s := fun i ↦ ⟨f i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    have hinj : Function.Injective g := fun i j h ↦ f.injective (congrArg Subtype.val h)
    have hbij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, by simp [hcard]⟩
    have hdiam : IsDiamondUnit G s :=
      ⟨{ toEquiv := Equiv.ofBijective g hbij, map_rel_iff' := fun {i j} ↦ f.map_adj_iff }⟩
    have hmem : s ∈ diamondUnits G := (mem_diamondUnits_iff G s).mpr hdiam
    rw [diamondUnitCount_def, Finset.card_eq_zero] at hD
    rw [hD] at hmem
    exact Finset.notMem_empty s hmem
  · have hcard := card_eq_three_mul_add_four_mul hconn hclaw hcubic hnk4
    omega

/-- **Triangular prism characterization ($D = 0, T = 2$)**: a finite connected claw-free cubic
graph `G ≇ K₄` with $D = 0$ and $T = 2$ is isomorphic to the triangular prism $C_3 \Box K_2$. -/
theorem exists_iso_prismC3K2_of_diamondUnitCount_eq_zero_of_triangleUnitCount_eq_two
    [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (hD : diamondUnitCount G = 0) (hT : triangleUnitCount G = 2) :
    Nonempty (G ≃g prismC3K2) := by
  classical
  rw [triangleUnitCount_def] at hT
  obtain ⟨T₀, T₁, hneT, hT_eq⟩ := Finset.card_eq_two.mp hT
  have hT₀_mem : IsTriangleUnit G T₀ := (mem_triangleUnits_iff G T₀).mp (by rw [hT_eq]; simp)
  have hT₁_mem : IsTriangleUnit G T₁ := (mem_triangleUnits_iff G T₁).mp (by rw [hT_eq]; simp)
  have hdisj : Disjoint T₀ T₁ :=
    pairwiseDisjoint_units hconn hclaw hcubic hnk4 (by simp [hT_eq]) (by simp [hT_eq]) hneT
  have hD_empty : diamondUnits G = ∅ :=
    Finset.card_eq_zero.mp (by simpa [diamondUnitCount_def] using hD)
  have huniv : T₀ ∪ T₁ = Finset.univ := by
    have hbi := biUnion_units_eq_univ hconn hclaw hcubic hnk4
    rw [hT_eq, hD_empty] at hbi
    simpa using hbi
  obtain ⟨x₀, x₁, x₂, hx01, hx02, hx12, hT₀_tri⟩ := Finset.card_eq_three.mp hT₀_mem.card_eq
  have hx_adj01 : G.Adj x₀ x₁ :=
    hT₀_mem.1.isClique (by rw [hT₀_tri]; simp) (by rw [hT₀_tri]; simp) hx01
  have hx_adj02 : G.Adj x₀ x₂ :=
    hT₀_mem.1.isClique (by rw [hT₀_tri]; simp) (by rw [hT₀_tri]; simp) hx02
  have hx_adj12 : G.Adj x₁ x₂ :=
    hT₀_mem.1.isClique (by rw [hT₀_tri]; simp) (by rw [hT₀_tri]; simp) hx12
  have exists_match : ∀ x ∈ T₀, ∃! y ∈ T₁, G.Adj x y := by
    intro x hx
    have hx_cases : x = x₀ ∨ x = x₁ ∨ x = x₂ := by
      rw [hT₀_tri] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; exact hx
    obtain ⟨a, b, hxab_eq, _, _, hab, hadja, hadjb⟩ :
        ∃ a b : V, T₀ = {x, a, b} ∧ x ≠ a ∧ x ≠ b ∧ a ≠ b ∧ G.Adj x a ∧ G.Adj x b := by
      rcases hx_cases with rfl | rfl | rfl
      · exact ⟨x₁, x₂, hT₀_tri, hx01, hx02, hx12, hx_adj01, hx_adj02⟩
      · exact ⟨x₀, x₂, by rw [hT₀_tri]; ext q; simp; tauto, hx01.symm, hx12, hx02,
          hx_adj01.symm, hx_adj12⟩
      · exact ⟨x₀, x₁, by rw [hT₀_tri]; ext q; simp; tauto, hx02.symm, hx12.symm, hx01,
          hx_adj02.symm, hx_adj12.symm⟩
    have hrem_card : (G.neighborFinset x \ {a, b}).card = 1 := by
      have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset x := by
        intro q hq; rw [mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hcubic x,
        Finset.card_pair hab]
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hrem_card
    have hy_mem : y ∈ G.neighborFinset x \ {a, b} := by rw [hy_eq]; simp
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at hy_mem
    have hy_not_T₀ : y ∉ T₀ := by
      rw [hxab_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl)
      · exact G.loopless.irrefl y hy_mem.1
      · exact hy_mem.2 (Or.inl rfl)
      · exact hy_mem.2 (Or.inr rfl)
    have hy_T₁ : y ∈ T₁ := by
      have hy_u : y ∈ T₀ ∪ T₁ := by rw [huniv]; exact Finset.mem_univ y
      exact (Finset.mem_union.mp hy_u).resolve_left hy_not_T₀
    refine ⟨y, ⟨hy_T₁, hy_mem.1⟩, fun y' ⟨hy'1, hy'adj⟩ ↦ ?_⟩
    have hy'_not_T₀ : y' ∉ T₀ := Finset.disjoint_right.mp hdisj hy'1
    have hy'_mem : y' ∈ G.neighborFinset x \ {a, b} := by
      rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨hy'adj, ?_⟩
      rintro (rfl | rfl) <;> apply hy'_not_T₀ <;> rw [hxab_eq] <;> simp
    rw [hy_eq, Finset.mem_singleton] at hy'_mem
    exact hy'_mem
  choose f hf_mem hf_uniq using exists_match
  have hx₀ : x₀ ∈ T₀ := by rw [hT₀_tri]; simp
  have hx₁ : x₁ ∈ T₀ := by rw [hT₀_tri]; simp
  have hx₂ : x₂ ∈ T₀ := by rw [hT₀_tri]; simp
  let y₀ := f x₀ hx₀
  let y₁ := f x₁ hx₁
  let y₂ := f x₂ hx₂
  have hy_inj : ∀ {u w : V} (hu : u ∈ T₀) (hw : w ∈ T₀), f u hu = f w hw → u = w := by
    intro u w hu hw heq
    have hfu_T₁ : f u hu ∈ T₁ := (hf_mem u hu).1
    have hrem : (G.neighborFinset (f u hu) \ T₁).card ≤ 1 := by
      have hsub : T₁ \ {f u hu} ⊆ G.neighborFinset (f u hu) := by
        intro q hq
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]
        exact hT₁_mem.1.isClique hfu_T₁ hq.1 (Ne.symm hq.2)
      have hdiff_sub : G.neighborFinset (f u hu) \ T₁ ⊆
          G.neighborFinset (f u hu) \ (T₁ \ {f u hu}) :=
        Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.sdiff_subset
      have hcard_le := Finset.card_le_card hdiff_sub
      rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hcubic (f u hu),
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hfu_T₁),
        hT₁_mem.card_eq, Finset.card_singleton] at hcard_le
      omega
    have hu_in : u ∈ G.neighborFinset (f u hu) \ T₁ := Finset.mem_sdiff.mpr
      ⟨(mem_neighborFinset G _ _).mpr (hf_mem u hu).2.symm, Finset.disjoint_left.mp hdisj hu⟩
    have hw_in : w ∈ G.neighborFinset (f u hu) \ T₁ := Finset.mem_sdiff.mpr
      ⟨(mem_neighborFinset G _ _).mpr (heq ▸ (hf_mem w hw).2.symm),
        Finset.disjoint_left.mp hdisj hw⟩
    exact Finset.card_le_one.mp hrem u hu_in w hw_in
  have hy01 : y₀ ≠ y₁ := fun h ↦ hx01 (hy_inj hx₀ hx₁ h)
  have hy02 : y₀ ≠ y₂ := fun h ↦ hx02 (hy_inj hx₀ hx₂ h)
  have hy12 : y₁ ≠ y₂ := fun h ↦ hx12 (hy_inj hx₁ hx₂ h)
  have hy_adj01 : G.Adj y₀ y₁ := hT₁_mem.1.isClique (hf_mem x₀ hx₀).1 (hf_mem x₁ hx₁).1 hy01
  have hy_adj02 : G.Adj y₀ y₂ := hT₁_mem.1.isClique (hf_mem x₀ hx₀).1 (hf_mem x₂ hx₂).1 hy02
  have hy_adj12 : G.Adj y₁ y₂ := hT₁_mem.1.isClique (hf_mem x₁ hx₁).1 (hf_mem x₂ hx₂).1 hy12
  let vx : Fin 3 → V := ![x₀, x₁, x₂]
  let vy : Fin 3 → V := ![y₀, y₁, y₂]
  have hvx_T₀ : ∀ i : Fin 3, vx i ∈ T₀ := fun i ↦ by
    fin_cases i <;> simp [vx, hx₀, hx₁, hx₂]
  have hvy_T₁ : ∀ j : Fin 3, vy j ∈ T₁ := fun j ↦ by
    fin_cases j <;> simp [vy, y₀, y₁, y₂, (hf_mem x₀ hx₀).1, (hf_mem x₁ hx₁).1, (hf_mem x₂ hx₂).1]
  have hxy_disj : ∀ i j : Fin 3, vx i ≠ vy j := fun i j heq ↦
    Finset.disjoint_left.mp hdisj (hvx_T₀ i) (heq ▸ hvy_T₁ j)
  let φ : Fin 3 × Fin 2 → V := fun p ↦ if p.2.val = 0 then vx p.1 else vy p.1
  have hinj : Function.Injective φ := by
    intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
    fin_cases b₁ <;> fin_cases b₂
    · simp only [φ, ↓reduceIte] at heq
      have hi : i₁ = i₂ := by
        fin_cases i₁ <;> fin_cases i₂ <;> simp only [vx] at heq <;>
          first | rfl | exact absurd heq hx01 | exact absurd heq hx02 | exact absurd heq hx12 |
            exact absurd heq.symm hx01 | exact absurd heq.symm hx02 | exact absurd heq.symm hx12
      subst hi; rfl
    · simp only [φ, ↓reduceIte, Nat.one_ne_zero] at heq
      exact absurd heq (hxy_disj i₁ i₂)
    · simp only [φ, ↓reduceIte, Nat.one_ne_zero] at heq
      exact absurd heq.symm (hxy_disj i₂ i₁)
    · simp only [φ, ↓reduceIte, Nat.one_ne_zero] at heq
      have hi : i₁ = i₂ := by
        fin_cases i₁ <;> fin_cases i₂ <;> simp only [vy] at heq <;>
          first | rfl | exact absurd heq hy01 | exact absurd heq hy02 | exact absurd heq hy12 |
            exact absurd heq.symm hy01 | exact absurd heq.symm hy02 | exact absurd heq.symm hy12
      subst hi; rfl
  have hcardV : Fintype.card V = 6 := by
    have := card_eq_three_mul_add_four_mul hconn hclaw hcubic hnk4
    rw [triangleUnitCount_def] at this; omega
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by simp [hcardV]⟩
  have hmatch : ∀ i j : Fin 3, G.Adj (vx i) (vy j) ↔ i = j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [vx, vy, y₀, y₁, y₂, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Fin.reduceFinMk, Fin.reduceEq, iff_true, iff_false]
    · exact (hf_mem x₀ hx₀).2
    · exact fun h ↦ hy01 (hf_uniq x₀ hx₀ y₁ ⟨(hf_mem x₁ hx₁).1, h⟩).symm
    · exact fun h ↦ hy02 (hf_uniq x₀ hx₀ y₂ ⟨(hf_mem x₂ hx₂).1, h⟩).symm
    · exact fun h ↦ hy01.symm (hf_uniq x₁ hx₁ y₀ ⟨(hf_mem x₀ hx₀).1, h⟩).symm
    · exact (hf_mem x₁ hx₁).2
    · exact fun h ↦ hy12 (hf_uniq x₁ hx₁ y₂ ⟨(hf_mem x₂ hx₂).1, h⟩).symm
    · exact fun h ↦ hy02.symm (hf_uniq x₂ hx₂ y₀ ⟨(hf_mem x₀ hx₀).1, h⟩).symm
    · exact fun h ↦ hy12.symm (hf_uniq x₂ hx₂ y₁ ⟨(hf_mem x₁ hx₁).1, h⟩).symm
    · exact (hf_mem x₂ hx₂).2
  have hfin2_01 : ((0 : Fin 2) = (1 : Fin 2)) ↔ False := by decide
  have hfin2_10 : ((1 : Fin 2) = (0 : Fin 2)) ↔ False := by decide
  let iso : prismC3K2 ≃g G :=
    { toEquiv := Equiv.ofBijective φ hbij
      map_rel_iff' := by
        rintro ⟨i, b⟩ ⟨j, c⟩
        simp only [Equiv.ofBijective_apply, prismC3K2_adj]
        fin_cases b <;> fin_cases c
        · simp only [φ, ↓reduceIte, ne_eq, not_true_eq_false, false_and, or_false, and_true]
          fin_cases i <;> fin_cases j <;>
            simp [vx, hx_adj01, hx_adj01.symm, hx_adj02, hx_adj02.symm, hx_adj12, hx_adj12.symm]
        · simp only [φ, ↓reduceIte, Nat.one_ne_zero, ne_eq, Fin.mk.injEq, Nat.zero_ne_one,
            not_false_eq_true, and_false, true_and, false_or]
          exact hmatch i j
        · simp only [φ, ↓reduceIte, Nat.one_ne_zero, ne_eq, Fin.mk.injEq,
            not_false_eq_true, and_false, true_and, false_or]
          rw [adj_comm, eq_comm]
          exact hmatch j i
        · simp only [φ, ↓reduceIte, Nat.one_ne_zero, ne_eq, not_true_eq_false, false_and,
            or_false, and_true]
          fin_cases i <;> fin_cases j <;>
            simp [vy, hy_adj01, hy_adj01.symm, hy_adj02, hy_adj02.symm, hy_adj12, hy_adj12.symm] }
  exact ⟨iso.symm⟩

/-- **Lower bound on order for diamond-free graphs other than $C_3 \Box K_2$**: if `G` is a
finite connected diamond-free claw-free cubic graph not isomorphic to $K_4$ or $C_3 \Box K_2$,
then $T \ge 4$ is even and $|V(G)| \ge 12$. -/
theorem twelve_le_card_of_isDiamondFree_of_ne_prismC3K2
    [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (hfree : IsDiamondFree G) (hnprism : IsEmpty (G ≃g prismC3K2)) :
    12 ≤ Fintype.card V := by
  have hD : diamondUnitCount G = 0 := diamondUnitCount_eq_zero_of_isDiamondFree hfree
  have hcard : Fintype.card V = 3 * triangleUnitCount G :=
    (isDiamondFree_of_diamondUnitCount_eq_zero hconn hclaw hcubic hnk4 hD).2
  obtain ⟨k, hk⟩ := even_triangleUnitCount hconn hclaw hcubic hnk4
  have hT_ne_zero : triangleUnitCount G ≠ 0 := by
    intro hT0
    have h0 : Fintype.card V = 0 := by omega
    have : Nonempty V := hconn.nonempty
    exact Fintype.card_ne_zero h0
  have hT_ne_two : triangleUnitCount G ≠ 2 := by
    intro hT2
    obtain ⟨e⟩ := exists_iso_prismC3K2_of_diamondUnitCount_eq_zero_of_triangleUnitCount_eq_two
      hconn hclaw hcubic hnk4 hD hT2
    exact hnprism.false e
  omega

/-- **Diamond necklace characterization ($T = 0$)**: if a finite connected claw-free cubic
graph `G ≇ K₄` has $T = 0$ triangle units, then $D \ge 2$ and $G \cong N_D$. -/
theorem exists_iso_diamondNecklace_of_triangleUnitCount_eq_zero
    [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (hT : triangleUnitCount G = 0) :
    2 ≤ diamondUnitCount G ∧ Nonempty (G ≃g diamondNecklace (diamondUnitCount G)) := by
  classical
  have hT_empty : triangleUnits G = ∅ :=
    Finset.card_eq_zero.mp (by simpa [triangleUnitCount_def] using hT)
  have hex_unit : ∀ v : V, ∃! d ∈ diamondUnits G, v ∈ d := by
    intro v
    obtain ⟨u, ⟨hv, hu⟩, huniq⟩ := exists_unique_unit_mem hconn hclaw hcubic hnk4 v
    have hnot_tri : ¬ IsTriangleUnit G u := by
      intro htri
      have hmem : u ∈ triangleUnits G := (mem_triangleUnits_iff G u).mpr htri
      rw [hT_empty] at hmem; exact Finset.notMem_empty u hmem
    refine ⟨u, ⟨(mem_diamondUnits_iff G u).mpr (hu.resolve_left hnot_tri), hv⟩,
      fun d ⟨hd, hvd⟩ ↦ huniq d ⟨hvd, Or.inr ((mem_diamondUnits_iff G d).mp hd)⟩⟩
  obtain ⟨unitOf, mem_unitOf, eq_unitOf⟩ :
      ∃ f : V → diamondUnits G,
        (∀ v : V, v ∈ (f v).1) ∧ (∀ {d : diamondUnits G} {v : V}, v ∈ d.1 → f v = d) :=
    ⟨fun v ↦ ⟨Classical.choose (hex_unit v), (Classical.choose_spec (hex_unit v)).1.1⟩,
      fun v ↦ (Classical.choose_spec (hex_unit v)).1.2,
      fun {d} {v} hv ↦ Subtype.ext ((Classical.choose_spec (hex_unit v)).2 d.1 ⟨d.2, hv⟩).symm⟩
  obtain ⟨isoOf, _⟩ :
      ∃ f : (d : diamondUnits G) → SimpleGraph.diamondGraph ≃g G.induce (d.1 : Set V),
        ∀ _ : diamondUnits G, True :=
    ⟨fun d ↦ Classical.choice ((isDiamondUnit_iff G d.1).mp ((mem_diamondUnits_iff G d.1).mp d.2)),
      fun _ ↦ trivial⟩
  let tipA : diamondUnits G → V := fun d ↦ (isoOf d 0).1
  let tipB : diamondUnits G → V := fun d ↦ (isoOf d 3).1
  let hubC : diamondUnits G → V := fun d ↦ (isoOf d 1).1
  let hubD : diamondUnits G → V := fun d ↦ (isoOf d 2).1
  have hadj_iso : ∀ (d : diamondUnits G) (p q : Fin 4),
      SimpleGraph.diamondGraph.Adj p q ↔ G.Adj (isoOf d p).1 (isoOf d q).1 :=
    fun d p q ↦ (isoOf d).map_adj_iff.symm
  have hinj_iso : ∀ (d : diamondUnits G) (p q : Fin 4),
      (isoOf d p).1 = (isoOf d q).1 ↔ p = q := fun d p q ↦
    ⟨fun h ↦ (isoOf d).injective (Subtype.ext h), fun h ↦ by rw [h]⟩
  have hne_iso : ∀ (d : diamondUnits G) (p q : Fin 4), p ≠ q → (isoOf d p).1 ≠ (isoOf d q).1 :=
    fun d p q hpq h ↦ hpq ((hinj_iso d p q).mp h)
  have hmem_d : ∀ (d : diamondUnits G) (p : Fin 4), (isoOf d p).1 ∈ d.1 :=
    fun d p ↦ (isoOf d p).2
  have hd_four : ∀ d : diamondUnits G, d.1 = {tipA d, tipB d, hubC d, hubD d} := by
    intro d; ext w
    simp only [tipA, tipB, hubC, hubD, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨j, hj⟩ : ∃ j : Fin 4, isoOf d j = ⟨w, hw⟩ :=
        ⟨(isoOf d).symm ⟨w, hw⟩, (isoOf d).apply_symm_apply _⟩
      have hjv : (isoOf d j).1 = w := congrArg Subtype.val hj
      fin_cases j <;> simp [← hjv]
    · rcases hw with rfl | rfl | rfl | rfl <;> exact hmem_d d _
  have hNC : ∀ d : diamondUnits G, G.neighborFinset (hubC d) = {tipA d, tipB d, hubD d} := by
    intro d
    refine neighborFinset_eq_triple hcubic ((hadj_iso d 1 0).mp (by decide))
      ((hadj_iso d 1 3).mp (by decide)) ((hadj_iso d 1 2).mp (by decide))
      (hne_iso d 0 3 (by decide)) (hne_iso d 0 2 (by decide)) (hne_iso d 3 2 (by decide))
  have hND : ∀ d : diamondUnits G, G.neighborFinset (hubD d) = {tipA d, tipB d, hubC d} := by
    intro d
    refine neighborFinset_eq_triple hcubic ((hadj_iso d 2 0).mp (by decide))
      ((hadj_iso d 2 3).mp (by decide)) ((hadj_iso d 2 1).mp (by decide))
      (hne_iso d 0 3 (by decide)) (hne_iso d 0 1 (by decide)) (hne_iso d 3 1 (by decide))
  have hex_ext : ∀ (d : diamondUnits G) (p : Fin 4),
      G.Adj (isoOf d p).1 (hubC d) → G.Adj (isoOf d p).1 (hubD d) →
      ∃! w : V, G.Adj (isoOf d p).1 w ∧ w ≠ hubC d ∧ w ≠ hubD d := by
    intro d p hC hD_adj
    have hsub : ({hubC d, hubD d} : Finset V) ⊆ G.neighborFinset (isoOf d p).1 := by
      intro q hq; rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have hcard1 : (G.neighborFinset (isoOf d p).1 \ {hubC d, hubD d}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hcubic _,
        Finset.card_pair (hne_iso d 1 2 (by decide))]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨w, ?_, fun w' hw' ↦ ?_⟩
    · have hm : w ∈ G.neighborFinset (isoOf d p).1 \ {hubC d, hubD d} := by rw [hw]; simp
      rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
        at hm
      exact ⟨hm.1, hm.2.1, hm.2.2⟩
    · have hm' : w' ∈ G.neighborFinset (isoOf d p).1 \ {hubC d, hubD d} := by
        rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hw'.1, hw'.2.1, hw'.2.2⟩
      rw [hw, Finset.mem_singleton] at hm'
      exact hm'
  have hex_extA : ∀ d : diamondUnits G,
      ∃! w : V, G.Adj (tipA d) w ∧ w ≠ hubC d ∧ w ≠ hubD d := fun d ↦
    hex_ext d 0 ((hadj_iso d 0 1).mp (by decide)) ((hadj_iso d 0 2).mp (by decide))
  have hex_extB : ∀ d : diamondUnits G,
      ∃! w : V, G.Adj (tipB d) w ∧ w ≠ hubC d ∧ w ≠ hubD d := fun d ↦
    hex_ext d 3 ((hadj_iso d 3 1).mp (by decide)) ((hadj_iso d 3 2).mp (by decide))
  obtain ⟨extA, hextA_spec, hextA_uniq⟩ :
      ∃ f : diamondUnits G → V,
        (∀ d, G.Adj (tipA d) (f d) ∧ f d ≠ hubC d ∧ f d ≠ hubD d) ∧
        (∀ d w, G.Adj (tipA d) w → w ≠ hubC d → w ≠ hubD d → w = f d) :=
    ⟨fun d ↦ Classical.choose (hex_extA d),
      fun d ↦ (Classical.choose_spec (hex_extA d)).1,
      fun d w h1 h2 h3 ↦ (Classical.choose_spec (hex_extA d)).2 w ⟨h1, h2, h3⟩⟩
  obtain ⟨extB, hextB_spec, hextB_uniq⟩ :
      ∃ f : diamondUnits G → V,
        (∀ d, G.Adj (tipB d) (f d) ∧ f d ≠ hubC d ∧ f d ≠ hubD d) ∧
        (∀ d w, G.Adj (tipB d) w → w ≠ hubC d → w ≠ hubD d → w = f d) :=
    ⟨fun d ↦ Classical.choose (hex_extB d),
      fun d ↦ (Classical.choose_spec (hex_extB d)).1,
      fun d w h1 h2 h3 ↦ (Classical.choose_spec (hex_extB d)).2 w ⟨h1, h2, h3⟩⟩
  have hextA_notMem : ∀ d : diamondUnits G, extA d ∉ d.1 := by
    intro d hm; rw [hd_four d] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · exact G.loopless.irrefl _ (h ▸ (hextA_spec d).1)
    · have hadj03 : G.Adj (isoOf d 0).1 (isoOf d 3).1 := by
        have h1 : G.Adj (tipA d) (extA d) := (hextA_spec d).1
        rw [h] at h1; exact h1
      exact (hadj_iso d 0 3).not.mp (by decide) hadj03
    · exact (hextA_spec d).2.1 h
    · exact (hextA_spec d).2.2 h
  have hextB_notMem : ∀ d : diamondUnits G, extB d ∉ d.1 := by
    intro d hm; rw [hd_four d] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · have hadj30 : G.Adj (isoOf d 3).1 (isoOf d 0).1 := by
        have h1 : G.Adj (tipB d) (extB d) := (hextB_spec d).1
        rw [h] at h1; exact h1
      exact (hadj_iso d 3 0).not.mp (by decide) hadj30
    · exact G.loopless.irrefl _ (h ▸ (hextB_spec d).1)
    · exact (hextB_spec d).2.1 h
    · exact (hextB_spec d).2.2 h
  let entryTip : diamondUnits G × Bool → V := fun s ↦ if s.2 then tipA s.1 else tipB s.1
  let exitTip : diamondUnits G × Bool → V := fun s ↦ if s.2 then tipB s.1 else tipA s.1
  let nextVert : diamondUnits G × Bool → V := fun s ↦ if s.2 then extB s.1 else extA s.1
  let prevVert : diamondUnits G × Bool → V := fun s ↦ if s.2 then extA s.1 else extB s.1
  have hentry_mem : ∀ s, entryTip s ∈ s.1.1 := by
    rintro ⟨d, false | true⟩ <;> simp [entryTip, tipA, tipB, hmem_d]
  have hexit_mem : ∀ s, exitTip s ∈ s.1.1 := by
    rintro ⟨d, false | true⟩ <;> simp [exitTip, tipA, tipB, hmem_d]
  have hentry_ne_exit : ∀ s, entryTip s ≠ exitTip s := by
    rintro ⟨d, false | true⟩ <;> simp [entryTip, exitTip, tipA, tipB, hinj_iso]
  have hnext_adj : ∀ s, G.Adj (exitTip s) (nextVert s) := by
    rintro ⟨d, false | true⟩ <;> simp [exitTip, nextVert, (hextA_spec d).1, (hextB_spec d).1]
  have hnext_notMem : ∀ s, nextVert s ∉ s.1.1 := by
    rintro ⟨d, false | true⟩ <;> simp [nextVert, hextA_notMem d, hextB_notMem d]
  have hprev_uniq : ∀ (s : diamondUnits G × Bool) (w : V),
      G.Adj (entryTip s) w → w ∉ s.1.1 → w = prevVert s := by
    rintro ⟨d, false | true⟩ w hadj hw
    · exact hextB_uniq d w hadj (fun h ↦ hw (h ▸ hmem_d d 1)) (fun h ↦ hw (h ▸ hmem_d d 2))
    · exact hextA_uniq d w hadj (fun h ↦ hw (h ▸ hmem_d d 1)) (fun h ↦ hw (h ▸ hmem_d d 2))
  have hnext_uniq : ∀ (s : diamondUnits G × Bool) (w : V),
      G.Adj (exitTip s) w → w ∉ s.1.1 → w = nextVert s := by
    rintro ⟨d, false | true⟩ w hadj hw
    · exact hextA_uniq d w hadj (fun h ↦ hw (h ▸ hmem_d d 1)) (fun h ↦ hw (h ▸ hmem_d d 2))
    · exact hextB_uniq d w hadj (fun h ↦ hw (h ▸ hmem_d d 1)) (fun h ↦ hw (h ▸ hmem_d d 2))
  have hnext_is_tip : ∀ s,
      nextVert s = tipB (unitOf (nextVert s)) ∨ nextVert s = tipA (unitOf (nextVert s)) := by
    intro s
    let d' := unitOf (nextVert s)
    have hm : nextVert s ∈ d'.1 := mem_unitOf (nextVert s)
    rw [hd_four d'] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · exact Or.inr h
    · exact Or.inl h
    · exfalso
      have hex_in : exitTip s ∈ G.neighborFinset (hubC d') :=
        (mem_neighborFinset G _ _).mpr (h ▸ (hnext_adj s).symm)
      rw [hNC d'] at hex_in
      have hex_d' : exitTip s ∈ d'.1 := by
        rw [hd_four d']; simp only [Finset.mem_insert, Finset.mem_singleton] at hex_in ⊢; tauto
      have hs_eq : s.1 = d' := (eq_unitOf (hexit_mem s)).symm.trans (eq_unitOf hex_d')
      have hmem_s : nextVert s ∈ s.1.1 := by rw [hs_eq]; exact mem_unitOf (nextVert s)
      exact hnext_notMem s hmem_s
    · exfalso
      have hex_in : exitTip s ∈ G.neighborFinset (hubD d') :=
        (mem_neighborFinset G _ _).mpr (h ▸ (hnext_adj s).symm)
      rw [hND d'] at hex_in
      have hex_d' : exitTip s ∈ d'.1 := by
        rw [hd_four d']; simp only [Finset.mem_insert, Finset.mem_singleton] at hex_in ⊢; tauto
      have hs_eq : s.1 = d' := (eq_unitOf (hexit_mem s)).symm.trans (eq_unitOf hex_d')
      have hmem_s : nextVert s ∈ s.1.1 := by rw [hs_eq]; exact mem_unitOf (nextVert s)
      exact hnext_notMem s hmem_s
  let step : diamondUnits G × Bool → diamondUnits G × Bool := fun s ↦
    let d' := unitOf (nextVert s)
    (d', if nextVert s = tipB d' then false else true)
  have hentry_step : ∀ s, entryTip (step s) = nextVert s := by
    intro s; dsimp [step, entryTip]
    by_cases h : nextVert s = tipB (unitOf (nextVert s))
    · have h1 : (if nextVert s = tipB (unitOf (nextVert s)) then false else true) = false :=
        ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)
      rw [h1]; exact h.symm
    · have h1 : (if nextVert s = tipB (unitOf (nextVert s)) then false else true) = true :=
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)
      rw [h1]; exact ((hnext_is_tip s).resolve_left h).symm
  have hstep_ne : ∀ s, (step s).1 ≠ s.1 := by
    intro s heq
    have hm : entryTip (step s) ∈ (step s).1.1 := hentry_mem (step s)
    rw [hentry_step, heq] at hm
    exact hnext_notMem s hm
  have hprev_step : ∀ s, prevVert (step s) = exitTip s := by
    intro s
    refine (hprev_uniq (step s) (exitTip s) ?_ ?_).symm
    · rw [hentry_step]; exact (hnext_adj s).symm
    · intro hm; exact hstep_ne s ((eq_unitOf hm).symm.trans (eq_unitOf (hexit_mem s)))
  have hstep_inj : Function.Injective step := by
    intro s₁ s₂ heq
    have hex_eq : exitTip s₁ = exitTip s₂ := by rw [← hprev_step s₁, ← hprev_step s₂, heq]
    have hd_eq : s₁.1 = s₂.1 := by
      rw [← eq_unitOf (hexit_mem s₁), ← eq_unitOf (hexit_mem s₂), hex_eq]
    rcases s₁ with ⟨d₁, b₁⟩; rcases s₂ with ⟨d₂, b₂⟩; dsimp at hd_eq; subst hd_eq; congr 1
    cases b₁ <;> cases b₂ <;> simp only [exitTip] at hex_eq <;>
      first | rfl | exact absurd hex_eq (by simp [tipA, tipB, hinj_iso])
  obtain ⟨v₀⟩ := hconn.nonempty
  let s₀ : diamondUnits G × Bool := (unitOf v₀, false)
  let seq : ℕ → diamondUnits G × Bool := fun k ↦ step^[k] s₀
  have hseq_succ : ∀ k, seq (k + 1) = step (seq k) := fun k ↦ Function.iterate_succ_apply' step k s₀
  have hex_period : ∃ k : ℕ, 1 ≤ k ∧ seq k = s₀ :=
    exists_iterate_eq_self_of_injective hstep_inj s₀
  let m : ℕ := Nat.find hex_period
  have hm_pos : 1 ≤ m := (Nat.find_spec hex_period).1
  have hm_eq : seq m = s₀ := (Nat.find_spec hex_period).2
  have hm_min : ∀ k : ℕ, 1 ≤ k → k < m → seq k ≠ s₀ :=
    fun k hk1 hkm h ↦ Nat.find_min hex_period hkm ⟨hk1, h⟩
  have hseq_add_m : ∀ k : ℕ, seq (k + m) = seq k := by
    intro k; induction k with
    | zero => rw [Nat.zero_add]; exact hm_eq
    | succ k ih => rw [Nat.succ_add, hseq_succ, ih, ← hseq_succ]
  have hseq_mod : ∀ k : ℕ, seq (k % m) = seq k := by
    intro k
    suffices ∀ q r : ℕ, seq (m * q + r) = seq r by
      conv_rhs => rw [← Nat.div_add_mod k m]
      exact (this (k / m) (k % m)).symm
    intro q r; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Nat.add_right_comm, hseq_add_m, ih]
  have hstep_cancel : ∀ k a b : ℕ, seq (a + k) = seq (b + k) → seq a = seq b := by
    intro k; induction k with
    | zero => intro a b h; simpa using h
    | succ k ih =>
      intro a b h; apply ih a b; apply hstep_inj
      simpa [← Nat.add_assoc, hseq_succ] using h
  have hseq_inj : ∀ i j : ℕ, i < m → j < m → seq i = seq j → i = j := by
    intro i j hi hj heq
    by_cases hij : i ≤ j
    · by_contra hne
      have hdiff : seq (j - i) = s₀ :=
        hstep_cancel i (j - i) 0 (by simpa [Nat.sub_add_cancel hij] using heq.symm)
      exact hm_min (j - i) (by omega) (by omega) hdiff
    · by_contra hne
      have hji : j ≤ i := by omega
      have hdiff : seq (i - j) = s₀ :=
        hstep_cancel j (i - j) 0 (by simpa [Nat.sub_add_cancel hji] using heq)
      exact hm_min (i - j) (by omega) (by omega) hdiff
  have hopp_tips : ∀ s₁ s₂ : diamondUnits G × Bool,
      s₁.1 = s₂.1 → s₁.2 ≠ s₂.2 → entryTip s₂ = exitTip s₁ := by
    rintro ⟨d₁, false | true⟩ ⟨d₂, false | true⟩ hd hfl <;>
      first | exact absurd rfl hfl | (dsimp at hd; subst hd; rfl)
  have hunit_inj : ∀ i j : ℕ, i < m → j < m → (seq i).1 = (seq j).1 → i = j := by
    suffices haux : ∀ d i j : ℕ,
        j - i ≤ d → i ≤ j → i < m → j < m → (seq i).1 = (seq j).1 → i = j by
      intro i j hi hj heq
      by_cases hij : i ≤ j
      · exact haux (j - i) i j le_rfl hij hi hj heq
      · exact (haux (i - j) j i le_rfl (by omega) hj hi heq.symm).symm
    intro d; induction d with
    | zero => intro i j hle hij _ _ _; omega
    | succ d ih =>
      intro i j hle hij hi hj heq
      by_cases hfl : (seq i).2 = (seq j).2
      · exact hseq_inj i j hi hj (Prod.ext heq hfl)
      · exfalso
        have hij_lt : i < j :=
          Nat.lt_of_le_of_ne hij (fun h_eq ↦ hfl (congrArg (fun n ↦ (seq n).2) h_eq))
        have hent : entryTip (seq j) = exitTip (seq i) := hopp_tips (seq i) (seq j) heq hfl
        have hstep_j : seq j = step (seq (j - 1)) := by
          have hj1 : j - 1 + 1 = j := by omega
          conv_lhs => rw [← hj1]
          exact hseq_succ (j - 1)
        have hnext_j : nextVert (seq (j - 1)) = exitTip (seq i) := by
          rw [← hentry_step (seq (j - 1)), ← hstep_j, hent]
        have hnot_in_i : exitTip (seq (j - 1)) ∉ (seq i).1.1 := by
          intro hm_in
          have hd_eq : (seq (j - 1)).1 = (seq i).1 :=
            (eq_unitOf (hexit_mem (seq (j - 1)))).symm.trans (eq_unitOf hm_in)
          exact hnext_notMem (seq (j - 1)) (by rw [hnext_j, hd_eq]; exact hexit_mem (seq i))
        have hex_eq : exitTip (seq (j - 1)) = entryTip (seq (i + 1)) := by
          rw [hseq_succ, hentry_step]
          exact hnext_uniq (seq i) (exitTip (seq (j - 1)))
            (by rw [← hnext_j]; exact (hnext_adj (seq (j - 1))).symm) hnot_in_i
        have hd_eq' : (seq (i + 1)).1 = (seq (j - 1)).1 := by
          rw [← eq_unitOf (hentry_mem (seq (i + 1))), ← eq_unitOf (hexit_mem (seq (j - 1))), hex_eq]
        by_cases h1 : i + 1 = j - 1
        · rw [h1] at hex_eq; exact hentry_ne_exit (seq (j - 1)) hex_eq.symm
        · by_cases h2 : i + 1 < j - 1
          · exact h1 (ih (i + 1) (j - 1) (by omega) (by omega) (by omega) (by omega) hd_eq')
          · have hji1 : j = i + 1 := by omega
            rw [hji1, hseq_succ] at heq; exact hstep_ne (seq i) heq.symm
  have hm_ge_two : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    have h01 : seq 1 = seq 0 := by rw [← hm1]; exact hm_eq
    rw [hseq_succ] at h01
    exact hstep_ne (seq 0) (congrArg Prod.fst h01)
  let S : Finset V := (Finset.range m).biUnion fun k ↦ (seq k).1.1
  have hstep_prev_mod : ∀ k : ℕ, k < m → step (seq ((k + m - 1) % m)) = seq k := by
    intro k hkm
    rw [← hseq_succ, ← hseq_mod ((k + m - 1) % m + 1)]
    have hmod_eq : ((k + m - 1) % m + 1) % m = k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : k + m - 1 + 1 = k + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hkm]
    rw [hmod_eq]
  have hS_closed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S := by
    intro u hu w huw
    simp only [S, Finset.mem_biUnion, Finset.mem_range] at hu ⊢
    obtain ⟨k, hkm, huk⟩ := hu
    rw [hd_four (seq k).1] at huk
    simp only [Finset.mem_insert, Finset.mem_singleton] at huk
    have mem_of_in_k : ∀ z ∈ (seq k).1.1, ∃ r < m, z ∈ (seq r).1.1 := fun z hz ↦ ⟨k, hkm, hz⟩
    rcases huk with rfl | rfl | rfl | rfl
    · by_cases hwc : w = hubC (seq k).1
      · exact mem_of_in_k w (hwc ▸ hmem_d (seq k).1 1)
      · by_cases hwd : w = hubD (seq k).1
        · exact mem_of_in_k w (hwd ▸ hmem_d (seq k).1 2)
        · have hw_ext : w = extA (seq k).1 := hextA_uniq (seq k).1 w huw hwc hwd
          rcases hfl : (seq k).2 with _ | _
          · refine ⟨(k + 1) % m, Nat.mod_lt _ (by omega), ?_⟩
            have hnext_k : nextVert (seq k) = extA (seq k).1 := by simp [nextVert, hfl]
            rw [hw_ext, ← hnext_k, ← hentry_step (seq k), ← hseq_succ, ← hseq_mod (k + 1)]
            exact hentry_mem _
          · refine ⟨(k + m - 1) % m, Nat.mod_lt _ (by omega), ?_⟩
            have hprev_k : prevVert (seq k) = extA (seq k).1 := by simp [prevVert, hfl]
            rw [hw_ext, ← hprev_k, ← hstep_prev_mod k hkm, hprev_step]
            exact hexit_mem _
    · by_cases hwc : w = hubC (seq k).1
      · exact mem_of_in_k w (hwc ▸ hmem_d (seq k).1 1)
      · by_cases hwd : w = hubD (seq k).1
        · exact mem_of_in_k w (hwd ▸ hmem_d (seq k).1 2)
        · have hw_ext : w = extB (seq k).1 := hextB_uniq (seq k).1 w huw hwc hwd
          rcases hfl : (seq k).2 with _ | _
          · refine ⟨(k + m - 1) % m, Nat.mod_lt _ (by omega), ?_⟩
            have hprev_k : prevVert (seq k) = extB (seq k).1 := by simp [prevVert, hfl]
            rw [hw_ext, ← hprev_k, ← hstep_prev_mod k hkm, hprev_step]
            exact hexit_mem _
          · refine ⟨(k + 1) % m, Nat.mod_lt _ (by omega), ?_⟩
            have hnext_k : nextVert (seq k) = extB (seq k).1 := by simp [nextVert, hfl]
            rw [hw_ext, ← hnext_k, ← hentry_step (seq k), ← hseq_succ, ← hseq_mod (k + 1)]
            exact hentry_mem _
    · have hw_in : w ∈ G.neighborFinset (hubC (seq k).1) := (mem_neighborFinset G _ _).mpr huw
      rw [hNC] at hw_in; refine mem_of_in_k w ?_
      rw [hd_four]; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in ⊢; tauto
    · have hw_in : w ∈ G.neighborFinset (hubD (seq k).1) := (mem_neighborFinset G _ _).mpr huw
      rw [hND] at hw_in; refine mem_of_in_k w ?_
      rw [hd_four]; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in ⊢; tauto
  have hS_univ : S = Finset.univ := eq_univ_of_closed_neighbors hconn
    (Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), mem_unitOf v₀⟩) hS_closed
  have hm_eq_D : m = diamondUnitCount G := by
    rw [diamondUnitCount_def, ← Finset.card_fin m]
    refine Finset.card_bij (fun (k : Fin m) _ ↦ (seq k.val).1.1)
      (fun k _ ↦ (seq k.val).1.2)
      (fun k₁ _ k₂ _ heq ↦ Fin.ext (hunit_inj k₁.val k₂.val k₁.isLt k₂.isLt (Subtype.ext heq)))
      (fun d hd ↦ ?_)
    obtain ⟨w, hwd⟩ := Finset.card_pos.mp
      (by rw [((mem_diamondUnits_iff G d).mp hd).card_eq]; omega)
    have hwS : w ∈ S := by rw [hS_univ]; exact Finset.mem_univ w
    simp only [S, Finset.mem_biUnion, Finset.mem_range] at hwS
    obtain ⟨k, hkm, hwk⟩ := hwS
    refine ⟨⟨k, hkm⟩, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val ((eq_unitOf hwk).symm.trans (eq_unitOf (d := ⟨d, hd⟩) hwd))
  let ψ : Fin m × Fin 4 → V := fun p ↦
    match p.2 with
    | 0 => exitTip (seq p.1.val)
    | 1 => entryTip (seq p.1.val)
    | 2 => hubC (seq p.1.val).1
    | 3 => hubD (seq p.1.val).1
  have hψ_mem : ∀ (k : Fin m) (j : Fin 4), ψ (k, j) ∈ (seq k.val).1.1 := by
    intro k j; fin_cases j
    · exact hexit_mem (seq k.val)
    · exact hentry_mem (seq k.val)
    · exact hmem_d (seq k.val).1 1
    · exact hmem_d (seq k.val).1 2
  have hψ_inj : Function.Injective ψ := by
    intro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ heq
    have hk_eq : k₁ = k₂ := by
      have hu1 := eq_unitOf (hψ_mem k₁ j₁)
      have hu2 := eq_unitOf (hψ_mem k₂ j₂)
      rw [heq] at hu1
      exact Fin.ext (hunit_inj k₁.val k₂.val k₁.isLt k₂.isLt (hu1.symm.trans hu2))
    subst hk_eq; congr 1
    rcases hfl : (seq k₁.val).2 with _ | _ <;>
      fin_cases j₁ <;> fin_cases j₂ <;>
      simp only [ψ, exitTip, entryTip, tipA, tipB, hubC, hubD, hfl, Bool.false_eq_true,
        ↓reduceIte, hinj_iso, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq] at heq ⊢
  have hcard_prod : Fintype.card (Fin m × Fin 4) = Fintype.card V := by
    have hcardV := card_eq_three_mul_add_four_mul hconn hclaw hcubic hnk4
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard_prod⟩
  have hadj_same_k : ∀ (k : Fin m) (j₁ j₂ : Fin 4),
      G.Adj (ψ (k, j₁)) (ψ (k, j₂)) ↔
        (j₁ ≠ j₂ ∧ ¬ (j₁ = 0 ∧ j₂ = 1 ∨ j₁ = 1 ∧ j₂ = 0)) := by
    intro k j₁ j₂
    rcases hfl : (seq k.val).2 with _ | _ <;>
      fin_cases j₁ <;> fin_cases j₂ <;>
      simp only [ψ, exitTip, entryTip, tipA, tipB, hubC, hubD, hfl, Bool.false_eq_true,
        ↓reduceIte, ← hadj_iso, diamondGraph_adj, ne_eq, not_true_eq_false,
        and_false, or_self, not_false_eq_true, and_self, and_true, true_or, or_true,
        Fin.reduceEq, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk]
  have hiso : Nonempty (diamondNecklace m ≃g G) :=
    ⟨{ toEquiv := Equiv.ofBijective ψ hψ_bij
       map_rel_iff' := by
         rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
         simp only [Equiv.ofBijective_apply, diamondNecklace_adj]
         by_cases hk : k₁ = k₂
         · subst hk
           simp only [ne_eq, not_true_eq_false, false_and, or_false, true_and]
           rw [← ne_eq]
           exact hadj_same_k k₁ j₁ j₂
         · simp only [hk, ne_eq, not_false_eq_true, false_and, true_and, false_or]
           refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
           · have hnot_in_1 : ψ (k₂, j₂) ∉ (seq k₁.val).1.1 := fun hm_in ↦ hk (Fin.ext
               (hunit_inj k₂.val k₁.val k₂.isLt k₁.isLt
                 ((eq_unitOf (hψ_mem k₂ j₂)).symm.trans (eq_unitOf hm_in))).symm)
             have hj1_tip : j₁ = 0 ∨ j₁ = 1 := by
               fin_cases j₁
               · exact Or.inl rfl
               · exact Or.inr rfl
               · exfalso
                 have hw_in : ψ (k₂, j₂) ∈ G.neighborFinset (hubC (seq k₁.val).1) :=
                   (mem_neighborFinset G _ _).mpr hadj
                 rw [hNC] at hw_in; apply hnot_in_1
                 rw [hd_four]; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in ⊢; tauto
               · exfalso
                 have hw_in : ψ (k₂, j₂) ∈ G.neighborFinset (hubD (seq k₁.val).1) :=
                   (mem_neighborFinset G _ _).mpr hadj
                 rw [hND] at hw_in; apply hnot_in_1
                 rw [hd_four]; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in ⊢; tauto
             rcases hj1_tip with rfl | rfl
             · left
               let k1_next : Fin m := ⟨(k₁.val + 1) % m, Nat.mod_lt _ (by omega)⟩
               have hp_eq : (k₂, j₂) = (k1_next, 1) := hψ_inj ((hnext_uniq (seq k₁.val) (ψ (k₂, j₂))
                 hadj hnot_in_1).trans (by
                   simp only [ψ, k1_next]; rw [hseq_mod (k₁.val + 1), hseq_succ, hentry_step]))
               exact ⟨congrArg (fun p : Fin m × Fin 4 ↦ p.1.val) hp_eq, rfl,
                 congrArg Prod.snd hp_eq⟩
             · right
               let k1_prev : Fin m := ⟨(k₁.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
               have hp_eq : (k₂, j₂) = (k1_prev, 0) := hψ_inj ((hprev_uniq (seq k₁.val) (ψ (k₂, j₂))
                 hadj hnot_in_1).trans (by
                   simp only [ψ]; rw [← hstep_prev_mod k₁.val k₁.isLt, hprev_step]))
               have hk2_val : k₂.val = (k₁.val + m - 1) % m :=
                 congrArg (fun p : Fin m × Fin 4 ↦ p.1.val) hp_eq
               have hk1_val : k₁.val = (k₂.val + 1) % m := by
                 have hk1_lt := k₁.isLt
                 by_cases hk1_zero : k₁.val = 0
                 · have hk2_m1 : k₂.val = m - 1 := by
                     rw [hk2_val, hk1_zero, zero_add, Nat.mod_eq_of_lt (by omega)]
                   rw [hk1_zero, hk2_m1, Nat.sub_add_cancel (by omega), Nat.mod_self]
                 · have hk2_sub : k₂.val = k₁.val - 1 := by
                     rw [hk2_val]
                     have : k₁.val + m - 1 = (k₁.val - 1) + m := by omega
                     rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                   rw [hk2_sub, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hk1_lt]
               exact ⟨hk1_val, congrArg Prod.snd hp_eq, rfl⟩
           · rcases h with ⟨hk2, rfl, rfl⟩ | ⟨hk1, rfl, rfl⟩
             · have hk2_eq : k₂ = ⟨(k₁.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext hk2
               rw [hk2_eq]; simp only [ψ]
               rw [hseq_mod (k₁.val + 1), hseq_succ, hentry_step]
               exact hnext_adj (seq k₁.val)
             · have hk1_eq : k₁ = ⟨(k₂.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext hk1
               rw [hk1_eq]; simp only [ψ]
               rw [hseq_mod (k₂.val + 1), hseq_succ, hentry_step]
               exact (hnext_adj (seq k₂.val)).symm }⟩
  refine ⟨by omega, ?_⟩
  rw [← hm_eq_D]
  obtain ⟨e⟩ := hiso
  exact ⟨e.symm⟩

end ExtremeUnitCounts

end Papers.arxiv_2607_12890
