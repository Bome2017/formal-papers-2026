module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Wu, Yong Lu, "A Proof of the
   Chen--Raspaud Conjecture", arXiv:2608.15257, https://arxiv.org/abs/2608.15257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_15257/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Kneser Colorings, Thread Compatibility, and Klostermeyer--Zhang's Path Criterion

This module formalizes Kneser `(a : b)`-colorings, odd-girth monotonicity under graph
homomorphisms, `t`-compatibility, and Klostermeyer--Zhang's path-extension criterion from
Sections 1 and 2 of Qi Wu and Yong Lu,
*A Proof of the Chen--Raspaud Conjecture* (`arXiv:2608.15257`).

## Main declarations

- **Kneser colorings & odd girth**: `nonempty_hom_kneserGraph_iff`, `hom_eoddGirth_le`,
  `hom_oddGirth_le`, `nonempty_hom_kneserGraph_of_isBipartite`.
- **Thread compatibility & Klostermeyer--Zhang criterion**: `IsThreadCompatible`,
  `isThreadCompatible_def`, `isThreadCompatible_iff`, `isThreadCompatible_iff_of_odd`,
  `isThreadCompatible_iff_of_even`, `isThreadCompatible_symm`, `isThreadCompatible_comm`,
  `isThreadCompatible_zero_iff`, `isThreadCompatible_one_iff`, `isThreadCompatible_one_iff_adj`,
  `isThreadCompatible_of_two_mul_le`, `isThreadCompatible_add_two`,
  `exists_adj_kneserGraph_and_isThreadCompatible_iff`,
  `pathGraph_hom_kneserGraph_iff_isThreadCompatible`,
  `walk_isPath_exists_kneserGraph_coloring_iff_isThreadCompatible`,
  `walk_isThreadCompatible_of_hom_kneserGraph`,
  `walk_isCycle_exists_kneserGraph_coloring_iff_isThreadCompatible`,
  `nonempty_hom_kneserGraph_cycleGraph`.

## Source correspondence

Corresponds to `A_Proof_of_the_Chen__Raspaud_Conjecture.tex`:
- Section 1 (pp. 1--3, lines 75--100, 151--158): `(a : b)`-colorings via Kneser homomorphisms
  (`nonempty_hom_kneserGraph_iff`) and odd-girth monotonicity under homomorphisms
  (`hom_eoddGirth_le`, `hom_oddGirth_le`).
- , ,  (lines 192--208):
  `t`-compatibility (`IsThreadCompatible`), Klostermeyer--Zhang's path-coloring criterion
  (`pathGraph_hom_kneserGraph_iff_isThreadCompatible`,
  `walk_isPath_exists_kneserGraph_coloring_iff_isThreadCompatible`), and cycle colorability
  (`nonempty_hom_kneserGraph_cycleGraph`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15257

open SimpleGraph

/-! ### 1. Kneser `(a : b)`-Colorings and Odd-Girth Monotonicity -/

section KneserColoringAndOddGirth

/-- For `1 ≤ b`, a simple graph `G` admits a homomorphism to the Kneser graph `KG(Fin a, b)` (an
`(a : b)`-coloring) if and only if its vertices can be assigned `b`-element subsets of `Fin a` so
that adjacent vertices receive disjoint sets. -/
theorem nonempty_hom_kneserGraph_iff {V : Type*} (G : SimpleGraph V) {a b : ℕ} (hb : 1 ≤ b) :
    Nonempty (G →g kneserGraph (Fin a) b) ↔
      ∃ c : V → Finset (Fin a),
        (∀ v, (c v).card = b) ∧ ∀ ⦃u v⦄, G.Adj u v → Disjoint (c u) (c v) := by
  refine ⟨fun ⟨f⟩ ↦ ⟨fun v ↦ (f v).1, fun v ↦ (f v).2, fun u v hadj ↦
    (kneserGraph_adj_iff_disjoint hb (f u) (f v)).mp (f.map_rel hadj)⟩, ?_⟩
  rintro ⟨c, hcard, hdisj⟩
  exact ⟨{ toFun := fun v ↦ ⟨c v, hcard v⟩
           map_rel' := fun hadj ↦ (kneserGraph_adj_iff_disjoint hb _ _).mpr (hdisj hadj) }⟩

/-- A graph homomorphism `f : G →g H` cannot increase the extended odd girth:
`H.eoddGirth ≤ G.eoddGirth`. -/
theorem hom_eoddGirth_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    H.eoddGirth ≤ G.eoddGirth := by
  rw [le_eoddGirth]
  intro u w _ hodd
  have hodd_map : Odd (w.map f).length := by rwa [w.length_map f]
  simpa [w.length_map f] using (w.map f).eoddGirth_le_length_of_odd hodd_map

/-- A graph homomorphism `f : G →g H` from a nonbipartite graph `G` satisfies
`H.oddGirth ≤ G.oddGirth`. -/
theorem hom_oddGirth_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hG : ¬ G.IsBipartite) : H.oddGirth ≤ G.oddGirth := by
  rw [oddGirth_def, oddGirth_def]
  exact ENat.toNat_le_toNat (hom_eoddGirth_le f) (eoddGirth_ne_top.mpr hG)

private lemma exists_adj_kneserGraph_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    ∃ S₀ S₁ : {s : Finset (Fin (2 * k + 1)) // s.card = k},
      (kneserGraph (Fin (2 * k + 1)) k).Adj S₀ S₁ := by
  let emb₀ : Fin k ↪ Fin (2 * k + 1) :=
    ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let emb₁ : Fin k ↪ Fin (2 * k + 1) :=
    ⟨fun i ↦ ⟨k + i.1, by omega⟩, fun a b h ↦ by
      have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)⟩
  let S₀ : {s : Finset (Fin (2 * k + 1)) // s.card = k} := ⟨Finset.univ.map emb₀, by simp⟩
  let S₁ : {s : Finset (Fin (2 * k + 1)) // s.card = k} := ⟨Finset.univ.map emb₁, by simp⟩
  refine ⟨S₀, S₁, (kneserGraph_adj_iff_disjoint hk S₀ S₁).mpr ?_⟩
  refine Finset.disjoint_left.mpr fun x hx₀ hx₁ ↦ ?_
  obtain ⟨i₀, -, rfl⟩ := Finset.mem_map.mp hx₀
  obtain ⟨i₁, -, h₁⟩ := Finset.mem_map.mp hx₁
  have hi₀ : i₀.1 < k := i₀.isLt
  have hv : k + i₁.1 = i₀.1 := congrArg Fin.val h₁
  omega

/-- Every bipartite simple graph admits a `(2k + 1 : k)`-coloring whenever `1 ≤ k`. -/
theorem nonempty_hom_kneserGraph_of_isBipartite {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (hb : G.IsBipartite) :
    Nonempty (G →g kneserGraph (Fin (2 * k + 1)) k) := by
  obtain ⟨col⟩ := hb
  obtain ⟨S₀, S₁, hadj₀₁⟩ := exists_adj_kneserGraph_two_mul_add_one hk
  refine ⟨{ toFun := fun v ↦ if col v = 0 then S₀ else S₁
            map_rel' := fun {u v} hadj ↦ ?_ }⟩
  have hne : col u ≠ col v := col.valid hadj
  by_cases hu : col u = 0
  · have hv : col v ≠ 0 := fun hv ↦ hne (hu.trans hv.symm)
    simpa [hu, hv] using hadj₀₁
  · have hv : col v = 0 := by
      have hul := (col u).isLt
      have hvl := (col v).isLt
      omega
    simpa [hu, hv] using hadj₀₁.symm

end KneserColoringAndOddGirth

/-! ### 2. Thread Compatibility and Klostermeyer--Zhang's Lemma -/

section ThreadCompatibility

/-- Two `k`-element colors `S, X ⊆ Fin (2 * k + 1)` are **`t`-compatible** if
`|S ∩ X| ≤ (t - 1) / 2` when `t` is odd, and `k ≤ |S ∩ X| + t / 2` when `t` is even. -/
def IsThreadCompatible (k t : ℕ) (S X : {s : Finset (Fin (2 * k + 1)) // s.card = k}) : Prop :=
  if Odd t then (S.1 ∩ X.1).card ≤ (t - 1) / 2 else k ≤ (S.1 ∩ X.1).card + t / 2

/-- Definitional expansion of `IsThreadCompatible`. -/
theorem isThreadCompatible_def (k t : ℕ) (S X : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    IsThreadCompatible k t S X =
      if Odd t then (S.1 ∩ X.1).card ≤ (t - 1) / 2 else k ≤ (S.1 ∩ X.1).card + t / 2 := by
  rfl

@[simp, grind =]
theorem isThreadCompatible_iff {k t : ℕ}
    {S X : {s : Finset (Fin (2 * k + 1)) // s.card = k}} :
    IsThreadCompatible k t S X ↔
      if Odd t then (S.1 ∩ X.1).card ≤ (t - 1) / 2 else k ≤ (S.1 ∩ X.1).card + t / 2 := by
  rfl

/-- Odd-length specialization of `IsThreadCompatible`. -/
theorem isThreadCompatible_iff_of_odd {k t : ℕ} (ht : Odd t)
    {S X : {s : Finset (Fin (2 * k + 1)) // s.card = k}} :
    IsThreadCompatible k t S X ↔ (S.1 ∩ X.1).card ≤ (t - 1) / 2 := by
  simp [ht]

/-- Even-length specialization of `IsThreadCompatible`. -/
theorem isThreadCompatible_iff_of_even {k t : ℕ} (ht : Even t)
    {S X : {s : Finset (Fin (2 * k + 1)) // s.card = k}} :
    IsThreadCompatible k t S X ↔ k ≤ (S.1 ∩ X.1).card + t / 2 := by
  simp [Nat.not_odd_iff_even.mpr ht]

/-- Symmetry of `IsThreadCompatible` in the two endpoint colors. -/
theorem isThreadCompatible_symm {k t : ℕ}
    {S X : {s : Finset (Fin (2 * k + 1)) // s.card = k}}
    (h : IsThreadCompatible k t S X) : IsThreadCompatible k t X S := by
  simpa [Finset.inter_comm] using h

/-- Commutativity equivalence for `IsThreadCompatible`. -/
theorem isThreadCompatible_comm {k t : ℕ}
    {S X : {s : Finset (Fin (2 * k + 1)) // s.card = k}} :
    IsThreadCompatible k t S X ↔ IsThreadCompatible k t X S :=
  ⟨isThreadCompatible_symm, isThreadCompatible_symm⟩

/-- Two colors are `0`-compatible if and only if they are equal. -/
theorem isThreadCompatible_zero_iff {k : ℕ}
    {S X : {s : Finset (Fin (2 * k + 1)) // s.card = k}} :
    IsThreadCompatible k 0 S X ↔ S = X := by
  rw [isThreadCompatible_iff]
  simp only [Nat.not_odd_zero, ↓reduceIte, Nat.zero_div, add_zero]
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by subst h; simp [S.2]⟩
  have hsub : S.1 ⊆ X.1 := by
    have heq := Finset.eq_of_subset_of_card_le (s := S.1 ∩ X.1) (t := S.1)
      Finset.inter_subset_left (by rw [S.2]; exact h)
    exact heq ▸ Finset.inter_subset_right
  exact Finset.eq_of_subset_of_card_le hsub (by rw [S.2, X.2])

/-- Two colors are `1`-compatible if and only if their underlying `Finset`s are disjoint. -/
theorem isThreadCompatible_one_iff {k : ℕ}
    {S X : {s : Finset (Fin (2 * k + 1)) // s.card = k}} :
    IsThreadCompatible k 1 S X ↔ Disjoint S.1 X.1 := by
  rw [isThreadCompatible_iff_of_odd odd_one]
  simp [Finset.disjoint_iff_inter_eq_empty]

/-- For `1 ≤ k`, `1`-compatibility coincides with adjacency in `kneserGraph (Fin (2 * k + 1)) k`. -/
theorem isThreadCompatible_one_iff_adj {k : ℕ} (hk : 1 ≤ k)
    {S X : {s : Finset (Fin (2 * k + 1)) // s.card = k}} :
    IsThreadCompatible k 1 S X ↔ (kneserGraph (Fin (2 * k + 1)) k).Adj S X := by
  rw [isThreadCompatible_one_iff, kneserGraph_adj_iff_disjoint hk]

/-- Every pair of `k`-element colors is `t`-compatible whenever `2 * k ≤ t`. -/
theorem isThreadCompatible_of_two_mul_le {k t : ℕ} (ht : 2 * k ≤ t)
    (S X : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    IsThreadCompatible k t S X := by
  rw [isThreadCompatible_iff]
  split_ifs with hodd
  · obtain ⟨q, rfl⟩ := hodd
    have hcard : (S.1 ∩ X.1).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq S.2
    omega
  · omega

/-- Increasing the path length by `2` preserves `IsThreadCompatible`. -/
theorem isThreadCompatible_add_two {k t : ℕ}
    {S X : {s : Finset (Fin (2 * k + 1)) // s.card = k}}
    (h : IsThreadCompatible k t S X) : IsThreadCompatible k (t + 2) S X := by
  have hpar : Odd (t + 2) ↔ Odd t := by
    rw [Nat.odd_add]; simp
  rw [isThreadCompatible_iff] at h ⊢
  by_cases hodd : Odd t
  · have hodd2 : Odd (t + 2) := hpar.mpr hodd
    simp only [hodd, hodd2, ↓reduceIte] at h ⊢
    omega
  · have hodd2 : ¬ Odd (t + 2) := mt hpar.mp hodd
    simp only [hodd, hodd2, ↓reduceIte] at h ⊢
    omega

private lemma erase_compl_kneser_adj {k : ℕ} (hk : 1 ≤ k)
    (S : {s : Finset (Fin (2 * k + 1)) // s.card = k}) {z : Fin (2 * k + 1)} (hz : z ∈ S.1ᶜ) :
    ∃ Y : {s : Finset (Fin (2 * k + 1)) // s.card = k},
      Y.1 = S.1ᶜ.erase z ∧ (kneserGraph (Fin (2 * k + 1)) k).Adj S Y := by
  have hcard_compl : S.1ᶜ.card = k + 1 := by
    rw [Finset.card_compl, Fintype.card_fin, S.2]; omega
  have hcard_erase : (S.1ᶜ.erase z).card = k := by
    rw [Finset.card_erase_of_mem hz, hcard_compl]; omega
  let Y : {s : Finset (Fin (2 * k + 1)) // s.card = k} := ⟨S.1ᶜ.erase z, hcard_erase⟩
  have hdisj : Disjoint S.1 Y.1 :=
    Disjoint.mono_right (Finset.erase_subset z S.1ᶜ) disjoint_compl_right
  exact ⟨Y, rfl, (kneserGraph_adj_iff_disjoint hk S Y).mpr hdisj⟩

/-- **One-step Kneser-neighborhood recursion for `IsThreadCompatible`**: for `1 ≤ k`, `S` has a
Kneser neighbor `Y` that is `t`-compatible with `X` if and only if `S` and `X` are
`(t + 1)`-compatible. -/
theorem exists_adj_kneserGraph_and_isThreadCompatible_iff {k t : ℕ} (hk : 1 ≤ k)
    (S X : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    (∃ Y, (kneserGraph (Fin (2 * k + 1)) k).Adj S Y ∧ IsThreadCompatible k t Y X) ↔
      IsThreadCompatible k (t + 1) S X := by
  constructor
  · rintro ⟨Y, hadj, hYX⟩
    have hdisj : Disjoint S.1 Y.1 := (kneserGraph_adj_iff_disjoint hk S Y).mp hadj
    have hdisj_inter : Disjoint (S.1 ∩ X.1) (Y.1 ∩ X.1) :=
      hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
    have hinter_union : (S.1 ∪ Y.1) ∩ X.1 = (S.1 ∩ X.1) ∪ (Y.1 ∩ X.1) :=
      Finset.union_inter_distrib_right S.1 Y.1 X.1
    have hsum_inter : ((S.1 ∪ Y.1) ∩ X.1).card = (S.1 ∩ X.1).card + (Y.1 ∩ X.1).card := by
      rw [hinter_union, Finset.card_union_of_disjoint hdisj_inter]
    have hupper : (S.1 ∩ X.1).card + (Y.1 ∩ X.1).card ≤ k := by
      rw [← hsum_inter]
      exact (Finset.card_le_card Finset.inter_subset_right).trans_eq X.2
    have hlower : k ≤ (S.1 ∩ X.1).card + (Y.1 ∩ X.1).card + 1 := by
      have hie := Finset.card_union_add_card_inter (S.1 ∪ Y.1) X.1
      have hSY : (S.1 ∪ Y.1).card = 2 * k := by
        rw [Finset.card_union_of_disjoint hdisj, S.2, Y.2]; omega
      have huniv : ((S.1 ∪ Y.1) ∪ X.1).card ≤ 2 * k + 1 :=
        ((S.1 ∪ Y.1) ∪ X.1).card_le_univ.trans_eq (Fintype.card_fin _)
      omega
    rw [isThreadCompatible_iff] at hYX ⊢
    by_cases hodd : Odd t
    · obtain ⟨q, rfl⟩ := hodd
      have hodd' : Odd (2 * q + 1) := ⟨q, rfl⟩
      have hnotodd : ¬ Odd (2 * q + 1 + 1) :=
        Nat.not_odd_iff_even.mpr ⟨q + 1, by omega⟩
      simp only [hodd', hnotodd, ↓reduceIte] at hYX ⊢
      omega
    · have hodd1 : Odd (t + 1) := (Nat.not_odd_iff_even.mp hodd).add_one
      simp only [hodd, ↓reduceIte, hodd1] at hYX ⊢
      omega
  · intro hSX
    have hpart : (S.1 ∩ X.1).card + (S.1ᶜ ∩ X.1).card = k := by
      have hu : (S.1 ∩ X.1) ∪ (S.1ᶜ ∩ X.1) = X.1 := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have hd : Disjoint (S.1 ∩ X.1) (S.1ᶜ ∩ X.1) :=
        disjoint_compl_right.mono Finset.inter_subset_left Finset.inter_subset_left
      rw [← Finset.card_union_of_disjoint hd, hu, X.2]
    have hex_outside : ∃ z, z ∈ S.1ᶜ ∧ z ∉ X.1 := by
      have hcard_u : (S.1 ∪ X.1).card ≤ 2 * k :=
        (Finset.card_union_le S.1 X.1).trans_eq (by rw [S.2, X.2]; omega)
      have hpos : 0 < (S.1 ∪ X.1)ᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_compl, Finset.mem_union, not_or] at hz
      exact ⟨z, Finset.mem_compl.mpr hz.1, hz.2⟩
    rw [isThreadCompatible_iff] at hSX
    by_cases hodd : Odd t
    · obtain ⟨q, rfl⟩ := hodd
      have hnotodd : ¬ Odd (2 * q + 1 + 1) :=
        Nat.not_odd_iff_even.mpr ⟨q + 1, by omega⟩
      simp only [hnotodd, ↓reduceIte] at hSX
      by_cases hm : (S.1ᶜ ∩ X.1).card = 0
      · obtain ⟨z, hzS, hzX⟩ := hex_outside
        obtain ⟨Y, hYval, hadj⟩ := erase_compl_kneser_adj hk S hzS
        refine ⟨Y, hadj, ?_⟩
        rw [isThreadCompatible_iff_of_odd ⟨q, rfl⟩, hYval]
        have heq : S.1ᶜ.erase z ∩ X.1 = S.1ᶜ ∩ X.1 := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_erase, ne_eq, Finset.mem_compl]
          exact ⟨fun ⟨⟨_, hxS⟩, hxX⟩ ↦ ⟨hxS, hxX⟩,
            fun ⟨hxS, hxX⟩ ↦ ⟨⟨fun hxz ↦ hzX (hxz ▸ hxX), hxS⟩, hxX⟩⟩
        rw [heq, hm]
        exact Nat.zero_le _
      · obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hm)
        have hzS : z ∈ S.1ᶜ := (Finset.mem_inter.mp hz).1
        obtain ⟨Y, hYval, hadj⟩ := erase_compl_kneser_adj hk S hzS
        refine ⟨Y, hadj, ?_⟩
        rw [isThreadCompatible_iff_of_odd ⟨q, rfl⟩, hYval]
        have heq : S.1ᶜ.erase z ∩ X.1 = (S.1ᶜ ∩ X.1).erase z := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_erase, ne_eq, Finset.mem_compl]
          tauto
        rw [heq, Finset.card_erase_of_mem hz]
        omega
    · have hodd1 : Odd (t + 1) := (Nat.not_odd_iff_even.mp hodd).add_one
      simp only [hodd1, ↓reduceIte] at hSX
      obtain ⟨z, hzS, hzX⟩ := hex_outside
      obtain ⟨Y, hYval, hadj⟩ := erase_compl_kneser_adj hk S hzS
      refine ⟨Y, hadj, ?_⟩
      rw [isThreadCompatible_iff]
      simp only [hodd, ↓reduceIte, hYval]
      have heq : S.1ᶜ.erase z ∩ X.1 = S.1ᶜ ∩ X.1 := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase, ne_eq, Finset.mem_compl]
        exact ⟨fun ⟨⟨_, hxS⟩, hxX⟩ ↦ ⟨hxS, hxX⟩,
          fun ⟨hxS, hxX⟩ ↦ ⟨⟨fun hxz ↦ hzX (hxz ▸ hxX), hxS⟩, hxX⟩⟩
      rw [heq]
      omega

/-- **Klostermeyer--Zhang path-coloring criterion** (`pathGraph` form): for `1 ≤ k`, two prescribed
endpoint colors `S` and `X` extend to a homomorphism
`pathGraph (t + 1) →g kneserGraph (Fin (2 * k + 1)) k` sending `0 ↦ S` and `Fin.last t ↦ X` if and
only if `IsThreadCompatible k t S X`. -/
theorem pathGraph_hom_kneserGraph_iff_isThreadCompatible {k t : ℕ} (hk : 1 ≤ k)
    (S X : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    (∃ c : pathGraph (t + 1) →g kneserGraph (Fin (2 * k + 1)) k,
      c 0 = S ∧ c (Fin.last t) = X) ↔ IsThreadCompatible k t S X := by
  induction t generalizing S with
  | zero =>
    rw [isThreadCompatible_zero_iff]
    refine ⟨fun ⟨c, hc0, hcl⟩ ↦ ?_, fun hSX ↦ ?_⟩
    · have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      exact hc0.symm.trans (h0 ▸ hcl)
    · subst hSX
      refine ⟨{ toFun := fun _ ↦ S
                map_rel' := fun {u v} hadj ↦ ?_ }, rfl, rfl⟩
      rw [pathGraph_adj] at hadj
      omega
  | succ t ih =>
    rw [← exists_adj_kneserGraph_and_isThreadCompatible_iff hk S X]
    constructor
    · rintro ⟨c, hc0, hcl⟩
      let shift : pathGraph (t + 1) →g pathGraph (t + 2) :=
        { toFun := Fin.succ
          map_rel' := fun {u v} hadj ↦ by
            rw [pathGraph_adj] at hadj ⊢
            simp only [Fin.val_succ]
            omega }
      have hadj01 : (pathGraph (t + 2)).Adj 0 ((0 : Fin (t + 1)).succ) := by
        rw [pathGraph_adj]; left; rfl
      refine ⟨c ((0 : Fin (t + 1)).succ), hc0 ▸ c.map_rel hadj01, (ih _).mp ?_⟩
      refine ⟨c.comp shift, rfl, ?_⟩
      simpa [shift, Fin.succ_last] using hcl
    · rintro ⟨Y, hadjSY, hYX⟩
      obtain ⟨c', hc'0, hc'l⟩ := (ih Y).mpr hYX
      have hrel : ∀ {u v : Fin (t + 2)}, (pathGraph (t + 2)).Adj u v →
          (kneserGraph (Fin (2 * k + 1)) k).Adj (Fin.cases S c' u) (Fin.cases S c' v) := by
        intro u v
        refine Fin.cases ?_ (fun i ↦ ?_) u
        · refine Fin.cases ?_ (fun j ↦ ?_) v
          · intro hadj
            exact absurd hadj ((pathGraph (t + 2)).loopless.irrefl 0)
          · intro hadj
            rw [pathGraph_adj] at hadj
            change 0 + 1 = j.val + 1 ∨ (j.val + 1) + 1 = 0 at hadj
            have hj : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            subst hj
            rw [Fin.cases_zero, Fin.cases_succ, hc'0]
            exact hadjSY
        · refine Fin.cases ?_ (fun j ↦ ?_) v
          · intro hadj
            rw [pathGraph_adj] at hadj
            change (i.val + 1) + 1 = 0 ∨ 0 + 1 = i.val + 1 at hadj
            have hi : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            subst hi
            rw [Fin.cases_succ, Fin.cases_zero, hc'0]
            exact hadjSY.symm
          · intro hadj
            rw [Fin.cases_succ, Fin.cases_succ]
            apply c'.map_rel
            rw [pathGraph_adj] at hadj ⊢
            simp only [Fin.val_succ] at hadj
            omega
      refine ⟨{ toFun := Fin.cases S c', map_rel' := hrel }, by simp, ?_⟩
      change Fin.cases S c' (Fin.last (t + 1)) = X
      rw [← Fin.succ_last t, Fin.cases_succ, hc'l]

/-- **Klostermeyer--Zhang Lemma 2.3** (walk-subgraph form): for any simple path `p : G.Walk u v`
and `1 ≤ k`, two prescribed endpoint colors `S` and `X` extend to a `(2k + 1 : k)`-coloring of
`p.toSubgraph` if and only if `IsThreadCompatible k p.length S X`. -/
theorem walk_isPath_exists_kneserGraph_coloring_iff_isThreadCompatible {V : Type*}
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsPath) {k : ℕ} (hk : 1 ≤ k)
    {S X : {s : Finset (Fin (2 * k + 1)) // s.card = k}} :
    (∃ c : p.toSubgraph.coe →g kneserGraph (Fin (2 * k + 1)) k,
      c ⟨u, p.mem_verts_toSubgraph.mpr p.start_mem_support⟩ = S ∧
        c ⟨v, p.mem_verts_toSubgraph.mpr p.end_mem_support⟩ = X) ↔
      IsThreadCompatible k p.length S X := by
  classical
  let e : pathGraph (p.length + 1) ≃g p.toSubgraph.coe := hp.pathGraphIsoToSubgraph
  have he0 : e 0 = ⟨u, p.mem_verts_toSubgraph.mpr p.start_mem_support⟩ := by
    apply Subtype.ext
    change p.support[(0 : Fin (p.length + 1)).1] = u
    rw [Walk.support_getElem_eq_getVert, Fin.val_zero, Walk.getVert_zero]
  have hel : e (Fin.last p.length) = ⟨v, p.mem_verts_toSubgraph.mpr p.end_mem_support⟩ := by
    apply Subtype.ext
    change p.support[(Fin.last p.length).1] = v
    rw [Walk.support_getElem_eq_getVert, Fin.val_last, Walk.getVert_length]
  rw [← pathGraph_hom_kneserGraph_iff_isThreadCompatible hk S X]
  constructor
  · rintro ⟨c, hcu, hcv⟩
    exact ⟨c.comp e.toHom, by simpa [he0] using hcu, by simpa [hel] using hcv⟩
  · rintro ⟨c', hc'0, hc'l⟩
    refine ⟨c'.comp e.symm.toHom, ?_, ?_⟩
    · rw [← he0]; simpa using hc'0
    · rw [← hel]; simpa using hc'l

/-- Along any walk `w : G.Walk u v` (open or closed), every `(2k + 1 : k)`-coloring `c` of `G`
assigns `w.length`-compatible colors to the endpoints `u` and `v` (`1 ≤ k`). -/
theorem walk_isThreadCompatible_of_hom_kneserGraph {V : Type*} {G : SimpleGraph V}
    {u v : V} (w : G.Walk u v) {k : ℕ} (hk : 1 ≤ k)
    (c : G →g kneserGraph (Fin (2 * k + 1)) k) :
    IsThreadCompatible k w.length (c u) (c v) := by
  induction w with
  | nil => rw [Walk.length_nil, isThreadCompatible_zero_iff]
  | cons hadj q ih =>
    rw [Walk.length_cons, ← exists_adj_kneserGraph_and_isThreadCompatible_iff hk]
    exact ⟨c _, c.map_rel hadj, ih⟩

/-- For any simple cycle `c : G.Walk v v` and `1 ≤ k`, a prescribed color `S` at `v` extends to a
`(2k + 1 : k)`-coloring of `c.toSubgraph` if and only if `IsThreadCompatible k c.length S S`. -/
theorem walk_isCycle_exists_kneserGraph_coloring_iff_isThreadCompatible {V : Type*}
    {G : SimpleGraph V} {v : V} {c : G.Walk v v} (hc : c.IsCycle) {k : ℕ} (hk : 1 ≤ k)
    {S : {s : Finset (Fin (2 * k + 1)) // s.card = k}} :
    (∃ col : c.toSubgraph.coe →g kneserGraph (Fin (2 * k + 1)) k,
      col ⟨v, c.mem_verts_toSubgraph.mpr c.start_mem_support⟩ = S) ↔
      IsThreadCompatible k c.length S S := by
  constructor
  · rintro ⟨col, hcol⟩
    have hlen : c.mapToSubgraph.length = c.length := by
      have hm := congrArg Walk.length c.map_mapToSubgraph_hom
      rwa [Walk.length_map] at hm
    have hcompat := walk_isThreadCompatible_of_hom_kneserGraph c.mapToSubgraph hk col
    simpa [hlen, hcol] using hcompat
  · intro hSS
    cases c with
    | nil => cases hc.ne_nil rfl
    | @cons _ y _ hadj q =>
      have hq : q.IsPath := Walk.IsPath.mk' (by simpa using hc.support_nodup)
      rw [Walk.length_cons] at hSS
      obtain ⟨Y, hadjSY, hYS⟩ :=
        (exists_adj_kneserGraph_and_isThreadCompatible_iff hk S S).mpr hSS
      obtain ⟨col_q, hcol_y, hcol_v⟩ :=
        (walk_isPath_exists_kneserGraph_coloring_iff_isThreadCompatible hq hk).mpr hYS
      have hverts : ∀ x, x ∈ (Walk.cons hadj q).toSubgraph.verts → x ∈ q.toSubgraph.verts := by
        intro x hx
        rw [Walk.mem_verts_toSubgraph] at hx ⊢
        rw [Walk.support_cons, List.mem_cons] at hx
        exact hx.elim (fun hxv ↦ hxv ▸ q.end_mem_support) id
      refine ⟨{ toFun := fun x ↦ col_q ⟨x.1, hverts x.1 x.2⟩
                map_rel' := fun {a b} hab ↦ ?_ }, ?_⟩
      · change ((G.subgraphOfAdj hadj ⊔ q.toSubgraph).Adj a.1 b.1) at hab
        rw [Subgraph.sup_adj] at hab
        rcases hab with hab_edge | hab_q
        · rw [subgraphOfAdj_adj, Sym2.eq_iff] at hab_edge
          rcases hab_edge with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have ha' : (⟨a.1, hverts a.1 a.2⟩ : q.toSubgraph.verts) =
                ⟨v, q.mem_verts_toSubgraph.mpr q.end_mem_support⟩ := Subtype.ext ha.symm
            have hb' : (⟨b.1, hverts b.1 b.2⟩ : q.toSubgraph.verts) =
                ⟨y, q.mem_verts_toSubgraph.mpr q.start_mem_support⟩ := Subtype.ext hb.symm
            rw [ha', hb', hcol_v, hcol_y]
            exact hadjSY
          · have ha' : (⟨a.1, hverts a.1 a.2⟩ : q.toSubgraph.verts) =
                ⟨y, q.mem_verts_toSubgraph.mpr q.start_mem_support⟩ := Subtype.ext hb.symm
            have hb' : (⟨b.1, hverts b.1 b.2⟩ : q.toSubgraph.verts) =
                ⟨v, q.mem_verts_toSubgraph.mpr q.end_mem_support⟩ := Subtype.ext ha.symm
            rw [ha', hb', hcol_y, hcol_v]
            exact hadjSY.symm
        · exact col_q.map_rel hab_q
      · exact hcol_v

/-- For `1 ≤ k`, the cycle graph `cycleGraph n` admits a `(2k + 1 : k)`-coloring whenever `n` is
even or `2 * k + 1 ≤ n`. -/
theorem nonempty_hom_kneserGraph_cycleGraph {k n : ℕ} (hk : 1 ≤ k)
    (hn : Even n ∨ 2 * k + 1 ≤ n) :
    Nonempty (cycleGraph n →g kneserGraph (Fin (2 * k + 1)) k) := by
  rcases hn with heven | hge
  · exact nonempty_hom_kneserGraph_of_isBipartite hk (IsBipartite.cycleGraph_of_even heven)
  · obtain ⟨S, X, hadjSX⟩ := exists_adj_kneserGraph_two_mul_add_one hk
    have hn_eq : n - 1 + 1 = n := by omega
    have hcompat : IsThreadCompatible k (n - 1) S X :=
      isThreadCompatible_of_two_mul_le (by omega) S X
    obtain ⟨c, hc0, hcl⟩ :=
      (pathGraph_hom_kneserGraph_iff_isThreadCompatible hk S X).mpr hcompat
    rw [← hn_eq]
    refine ⟨{ toFun := c
              map_rel' := fun {u v} hadj ↦ ?_ }⟩
    have key {a b : Fin (n - 1 + 1)} (h : (a - b).val = 1) :
        (kneserGraph (Fin (2 * k + 1)) k).Adj (c a) (c b) := by
      rcases Nat.lt_or_ge a.val b.val with hlt | hle
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at h
        have ha_lt := a.isLt
        have hb_lt := b.isLt
        have ha : a = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        have hb : b = Fin.last (n - 1) := Fin.ext (by simp only [Fin.val_last]; omega)
        subst ha hb
        simpa [hc0, hcl] using hadjSX
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr hle)] at h
        have hp : (pathGraph (n - 1 + 1)).Adj a b := by
          rw [pathGraph_adj]; right; omega
        exact c.map_rel hp
    rcases cycleGraph_adj'.mp hadj with huv | hvu
    · exact key huv
    · exact (key hvu).symm

end ThreadCompatibility

end Papers.arxiv_2608_15257
