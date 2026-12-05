module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Thi Thu Hien, Thanh Vu, "Associated
   primes of powers of closed neighborhood ideals and diameters of graphs", arXiv:2604.23428,
   https://arxiv.org/abs/2604.23428. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Depth.Grade
public import PaperLib.RingTheory.StanleyReisner.ClosedNeighborhood
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.Depth.Basic
public import Papers.arxiv_2604_23428.ExtremeGraphAssoc
public import Papers.arxiv_2604_23428.ClosedNeighborhoodDiam

import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Fintype.Card

/-!
# Connected-Component Decomposition for Closed Neighborhood Ideals (`arXiv:2604.23428`)

Formalizes the connected-component decomposition for maximal homogeneous associated primes of
powers of closed neighborhood ideals and its diameter and depth-zero consequences from
*Associated primes of powers of closed neighborhood ideals and diameters of graphs*
(`arXiv:2604.23428`, Ha Thi Thu Hien and Thanh Vu), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- Connected-component decomposition: `MvPolynomial.idealOfVars V k` is an associated prime of
  `MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t` if and only if there exist positive
  integers `a c` summing to `t + Fintype.card G.ConnectedComponent - 1` such that
  `MvPolynomial.idealOfVars c k` is an associated prime of
  `MvPolynomial c k ⧸ c.toSimpleGraph.closedNeighborhoodIdeal k ^ (a c)` for every component `c`.
- Connectedness when `t = 2` and `G` has no isolated vertices.
- Component diameter bound `c.toSimpleGraph.diam ≤ 7 * t - 8` for every connected component `c`
  of `G` when `t ≥ 2`.
- Depth-zero equivalence: `Ideal.depth` at `MvPolynomial.idealOfVars V k` equals `0` on
  `MvPolynomial V k ⧸ I` (and in particular on `S ⧸ G.closedNeighborhoodIdeal k ^ t`) if and only
  if `MvPolynomial.idealOfVars V k` is an associated prime.
- Disconnected `t = 3` witness with no isolated vertices (disjoint union of two copies of
  `extremeUnitGraph`).

## Main declarations

Inside `namespace Papers.arxiv_2604_23428`:

- `idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal_pow_iff_components`
- `connected_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal_sq_of_no_isolated`
- `component_diam_le_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal`
- `idealOfVars_depth_eq_zero_iff_mem_associatedPrimes`
- `closedNeighborhoodIdeal_pow_depth_eq_zero_iff_mem_associatedPrimes`
- `exists_disconnected_no_isolated_closedNeighborhoodIdeal_cube`

## Source correspondence

- `asspowersneighborhoodideals.tex` (`arXiv:2604.23428`), Section 1 (connected-component
  decomposition, depth-zero characterization, and disconnected `t ≥ 3` / diameter remark at
  L298--300):
  - `idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal_pow_iff_components`
  - `connected_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal_sq_of_no_isolated`
  - `component_diam_le_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal`
  - `idealOfVars_depth_eq_zero_iff_mem_associatedPrimes`
  - `closedNeighborhoodIdeal_pow_depth_eq_zero_iff_mem_associatedPrimes`
  - `exists_disconnected_no_isolated_closedNeighborhoodIdeal_cube`

## Formalization notes

None in this module. See `Papers/arxiv_2604_23428/README.md` for formalization notes.
-/

public section

namespace Papers.arxiv_2604_23428

open SimpleGraph

/-! ### 1. Connected-Component Decomposition and Disconnected Diameter Bound -/

section ComponentDecomposition

private noncomputable def compRestrict {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) (α : V →₀ ℕ) : c →₀ ℕ :=
  Finsupp.comapDomain Subtype.val α Subtype.val_injective.injOn

private lemma compRestrict_apply {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) (α : V →₀ ℕ) (x : c) :
    compRestrict c α x = α x.1 :=
  Finsupp.comapDomain_apply Subtype.val α Subtype.val_injective.injOn x

private lemma compRestrict_single_add_of_mem {V : Type*} {G : SimpleGraph V}
    {v : V} {c : G.ConnectedComponent} (hv : v ∈ c) (α : V →₀ ℕ) :
    compRestrict c (Finsupp.single v 1 + α) = Finsupp.single ⟨v, hv⟩ 1 + compRestrict c α := by
  classical
  ext x
  simp only [compRestrict_apply, Finsupp.add_apply, Finsupp.single_apply, Subtype.ext_iff]

private lemma compRestrict_single_add_of_notMem {V : Type*} {G : SimpleGraph V}
    {v : V} {c : G.ConnectedComponent} (hv : v ∉ c) (α : V →₀ ℕ) :
    compRestrict c (Finsupp.single v 1 + α) = compRestrict c α := by
  classical
  ext x
  have hne : v ≠ x.1 := fun h ↦ hv (h ▸ x.2)
  simp [compRestrict_apply, Finsupp.add_apply, hne]

private noncomputable def compAssemble {V : Type*} {G : SimpleGraph V}
    [Fintype G.ConnectedComponent] (β : ∀ c : G.ConnectedComponent, c →₀ ℕ) : V →₀ ℕ :=
  ∑ c : G.ConnectedComponent, (β c).mapDomain Subtype.val

private lemma mapDomain_val_apply {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) (x : c →₀ ℕ) (a : c) :
    (x.mapDomain Subtype.val) a.1 = x a :=
  Finsupp.mapDomain_apply' Set.univ x (Set.subset_univ _) Subtype.val_injective.injOn
    (Set.mem_univ a)

private lemma compAssemble_apply {V : Type*} {G : SimpleGraph V} [Fintype G.ConnectedComponent]
    (β : ∀ c : G.ConnectedComponent, c →₀ ℕ) (v : V) :
    compAssemble β v = β (G.connectedComponentMk v) ⟨v, rfl⟩ := by
  dsimp only [compAssemble]
  rw [Finset.sum_apply', Finset.sum_eq_single (G.connectedComponentMk v)]
  · exact mapDomain_val_apply _ (β (G.connectedComponentMk v)) ⟨v, rfl⟩
  · intro c _ hc
    refine Finsupp.mapDomain_of_notMem_range (β c) v ?_
    rintro ⟨⟨w, hwc⟩, rfl⟩
    exact hc ((c.mem_supp_iff w).mp hwc).symm
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

private lemma compRestrict_compAssemble {V : Type*} {G : SimpleGraph V}
    [Fintype G.ConnectedComponent]
    (β : ∀ c : G.ConnectedComponent, c →₀ ℕ) (c : G.ConnectedComponent) :
    compRestrict c (compAssemble β) = β c := by
  ext x
  obtain ⟨v, hv⟩ := x
  rw [compRestrict_apply, compAssemble_apply]
  have hc : G.connectedComponentMk v = c := (c.mem_supp_iff v).mp hv
  subst hc
  rfl

private lemma compAssemble_compRestrict {V : Type*} {G : SimpleGraph V}
    [Fintype G.ConnectedComponent] (α : V →₀ ℕ) :
    compAssemble (G := G) (fun c ↦ compRestrict c α) = α := by
  ext v
  rw [compAssemble_apply, compRestrict_apply]

private lemma monomial_mem_pow_of_single_add_mem_pow_succ
    {V k : Type*} [Field k] {I : Ideal (MvPolynomial V k)}
    (hI : MvPolynomial.IsMonomialIdeal I) {m : ℕ} {β : V →₀ ℕ} {x : V}
    (h : MvPolynomial.monomial (Finsupp.single x 1 + β) (1 : k) ∈ I ^ (m + 1)) :
    MvPolynomial.monomial β (1 : k) ∈ I ^ m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  rw [← MvPolynomial.mem_monomialUpperSet_iff, hI.mem_monomialUpperSet_pow_iff] at h ⊢
  obtain ⟨f, hf, hfle⟩ := h
  have hex : ∃ j₀ : Fin (m + 1),
      ∀ y : V, (∑ j ∈ Finset.univ.erase j₀, f j) y ≤ β y := by
    by_cases hpos : ∃ j₁ : Fin (m + 1), 1 ≤ f j₁ x
    · obtain ⟨j₁, hj₁⟩ := hpos
      refine ⟨j₁, fun y ↦ ?_⟩
      have hsum_er :
          (∑ j ∈ Finset.univ.erase j₁, f j) y + f j₁ y = (∑ j : Fin (m + 1), f j) y := by
        rw [Finset.sum_apply', Finset.sum_apply',
          Finset.sum_erase_add Finset.univ (fun j ↦ f j y) (Finset.mem_univ j₁)]
      have hle_y := hfle y
      rw [Finsupp.add_apply, Finsupp.single_apply] at hle_y
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte] at hle_y
        omega
      · simp only [hxy, ↓reduceIte, zero_add] at hle_y
        omega
    · push Not at hpos
      let j₀ : Fin (m + 1) := ⟨0, by omega⟩
      refine ⟨j₀, fun y ↦ ?_⟩
      have hle_er :
          (∑ j ∈ Finset.univ.erase j₀, f j) y ≤ (∑ j : Fin (m + 1), f j) y := by
        rw [Finset.sum_apply', Finset.sum_apply']
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun _ _ _ ↦ Nat.zero_le _
      have hle_y := hfle y
      rw [Finsupp.add_apply, Finsupp.single_apply] at hle_y
      by_cases hxy : x = y
      · subst hxy
        have hzero : (∑ j ∈ Finset.univ.erase j₀, f j) x = 0 := by
          rw [Finset.sum_apply']
          exact Finset.sum_eq_zero fun j _ ↦ by have := hpos j; omega
        omega
      · simp only [hxy, ↓reduceIte, zero_add] at hle_y
        exact hle_er.trans hle_y
  obtain ⟨j₀, hj₀⟩ := hex
  have hcard : Fintype.card (Finset.univ.erase j₀) = m := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin,
      Nat.add_sub_cancel]
  let e : Fin m ≃ Finset.univ.erase j₀ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun r ↦ f (e r).1, fun r ↦ hf (e r).1, fun y ↦ ?_⟩
  have hsum_eq : (∑ r : Fin m, f (e r).1) y = (∑ j ∈ Finset.univ.erase j₀, f j) y := by
    rw [Finset.sum_apply', Finset.sum_apply']
    exact (Equiv.sum_comp e (fun j : Finset.univ.erase j₀ ↦ f j.1 y)).trans
      (Finset.sum_attach (Finset.univ.erase j₀) (fun j ↦ f j y))
  exact hsum_eq.le.trans (hj₀ y)

private lemma monomial_mem_closedNeighborhoodIdeal_pow_iff_components
    {V k : Type*} [Field k] [Finite V] {G : SimpleGraph V}
    [Fintype G.ConnectedComponent] (α : V →₀ ℕ) (m : ℕ) :
    MvPolynomial.monomial α (1 : k) ∈ G.closedNeighborhoodIdeal k ^ m ↔
      ∃ d : G.ConnectedComponent → ℕ,
        ∑ c, d c = m ∧
        ∀ c, MvPolynomial.monomial (compRestrict c α) (1 : k) ∈
          c.toSimpleGraph.closedNeighborhoodIdeal k ^ (d c) := by
  classical
  have hmonG := G.isMonomialIdeal_closedNeighborhoodIdeal k
  have hmonC (c : G.ConnectedComponent) :=
    c.toSimpleGraph.isMonomialIdeal_closedNeighborhoodIdeal k
  refine ⟨fun hm ↦ ?_, fun ⟨d, hd, hcomp⟩ ↦ ?_⟩
  · rw [← MvPolynomial.mem_monomialUpperSet_iff, hmonG.mem_monomialUpperSet_pow_iff] at hm
    obtain ⟨f, hf, hfle⟩ := hm
    choose v hv using fun j : Fin m ↦ mem_monomialUpperSet_closedNeighborhoodIdeal_iff.mp (hf j)
    let compOf : Fin m → G.ConnectedComponent := fun j ↦ G.connectedComponentMk (v j)
    let S : G.ConnectedComponent → Finset (Fin m) :=
      fun c ↦ Finset.univ.filter fun j ↦ compOf j = c
    let d : G.ConnectedComponent → ℕ := fun c ↦ (S c).card
    refine ⟨d, ?_, fun c ↦ ?_⟩
    · simpa [d, S] using
        (Finset.card_eq_sum_card_fiberwise (f := compOf) (s := Finset.univ) (t := Finset.univ)
          fun _ _ ↦ Finset.mem_univ _).symm
    · rw [← MvPolynomial.mem_monomialUpperSet_iff, (hmonC c).mem_monomialUpperSet_pow_iff]
      let e_c : Fin (d c) ≃ S c := (Fintype.equivFinOfCardEq (Fintype.card_coe (S c))).symm
      refine ⟨fun r ↦ compRestrict c (f (e_c r).1), fun r ↦ ?_, fun y ↦ ?_⟩
      · have hj_mem : (e_c r).1 ∈ S c := (e_c r).2
        have hj_eq : G.connectedComponentMk (v (e_c r).1) = c :=
          (Finset.mem_filter.mp hj_mem).2
        have hv_c : v (e_c r).1 ∈ c := (c.mem_supp_iff (v (e_c r).1)).mpr hj_eq
        refine mem_monomialUpperSet_closedNeighborhoodIdeal_iff.mpr ⟨⟨v (e_c r).1, hv_c⟩, ?_⟩
        intro y hy
        rw [compRestrict_apply]
        apply hv (e_c r).1 y.1
        rcases hy with rfl | hadj
        · exact G.self_mem_closedNeighborSet _
        · exact Or.inr ((c.toSimpleGraph_adj hv_c y.2).mp hadj)
      · rw [compRestrict_apply, Finset.sum_apply']
        have hsum1 :
            ∑ r : Fin (d c), compRestrict c (f (e_c r).1) y =
              ∑ j ∈ S c, f j y.1 := by
          simp only [compRestrict_apply]
          exact (Equiv.sum_comp e_c (fun j : S c ↦ f j.1 y.1)).trans
            (Finset.sum_attach (S c) (fun j ↦ f j y.1))
        have hsum2 : ∑ j ∈ S c, f j y.1 ≤ (∑ j : Fin m, f j) y.1 := by
          rw [Finset.sum_apply']
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Nat.zero_le _
        exact (hsum1.le.trans hsum2).trans (hfle y.1)
  · rw [← MvPolynomial.mem_monomialUpperSet_iff, hmonG.mem_monomialUpperSet_pow_iff]
    have hex_c (c : G.ConnectedComponent) :
        ∃ f_c : Fin (d c) → (c →₀ ℕ),
          (∀ r : Fin (d c), ∃ u : c,
            ∀ y ∈ c.toSimpleGraph.closedNeighborSet u, 1 ≤ f_c r y) ∧
          ∑ r : Fin (d c), f_c r ≤ compRestrict c α := by
      have hc := hcomp c
      rw [← MvPolynomial.mem_monomialUpperSet_iff, (hmonC c).mem_monomialUpperSet_pow_iff] at hc
      obtain ⟨f_c, hf_c, hle_c⟩ := hc
      exact ⟨f_c, fun r ↦ mem_monomialUpperSet_closedNeighborhoodIdeal_iff.mp (hf_c r), hle_c⟩
    choose f_c hf_c hle_c using hex_c
    have hcard : Fintype.card (Σ c : G.ConnectedComponent, Fin (d c)) = m := by
      simp only [Fintype.card_sigma, Fintype.card_fin, hd]
    let e : Fin m ≃ Σ c : G.ConnectedComponent, Fin (d c) :=
      (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨fun j ↦ (f_c (e j).1 (e j).2).mapDomain Subtype.val, fun j ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨u, hu⟩ := hf_c (e j).1 (e j).2
      refine mem_monomialUpperSet_closedNeighborhoodIdeal_iff.mpr ⟨u.1, fun w hw ↦ ?_⟩
      have hwc : w ∈ (e j).1 := by
        rcases hw with rfl | hadj
        · exact u.2
        · exact (e j).1.mem_supp_of_adj_mem_supp u.2 hadj
      have hy_mem : (⟨w, hwc⟩ : (e j).1) ∈ (e j).1.toSimpleGraph.closedNeighborSet u := by
        rcases hw with rfl | hadj
        · exact (e j).1.toSimpleGraph.self_mem_closedNeighborSet u
        · exact Or.inr (((e j).1.toSimpleGraph_adj u.2 hwc).mpr hadj)
      have hmap :
          ((f_c (e j).1 (e j).2).mapDomain Subtype.val) w = f_c (e j).1 (e j).2 ⟨w, hwc⟩ :=
        mapDomain_val_apply (e j).1 (f_c (e j).1 (e j).2) ⟨w, hwc⟩
      exact hmap ▸ hu ⟨w, hwc⟩ hy_mem
    · rw [Finset.sum_apply']
      have hsum1 :
          ∑ j : Fin m, ((f_c (e j).1 (e j).2).mapDomain Subtype.val) w =
            ∑ c : G.ConnectedComponent,
              ∑ r : Fin (d c), ((f_c c r).mapDomain Subtype.val) w := by
        rw [Equiv.sum_comp e (fun p : Σ c, Fin (d c) ↦ ((f_c p.1 p.2).mapDomain Subtype.val) w),
          Fintype.sum_sigma]
      rw [hsum1, Finset.sum_eq_single (G.connectedComponentMk w)]
      · have hterm :
            ∑ r : Fin (d (G.connectedComponentMk w)),
              ((f_c (G.connectedComponentMk w) r).mapDomain Subtype.val) w =
              (∑ r : Fin (d (G.connectedComponentMk w)), f_c (G.connectedComponentMk w) r)
                ⟨w, rfl⟩ := by
          rw [Finset.sum_apply']
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          exact mapDomain_val_apply (G.connectedComponentMk w)
            (f_c (G.connectedComponentMk w) r) ⟨w, rfl⟩
        rw [hterm]
        exact (hle_c (G.connectedComponentMk w) ⟨w, rfl⟩).trans_eq
          (compRestrict_apply (G.connectedComponentMk w) α ⟨w, rfl⟩)
      · intro c _ hc
        exact Finset.sum_eq_zero fun r _ ↦ by
          refine Finsupp.mapDomain_of_notMem_range (f_c c r) w ?_
          rintro ⟨⟨z, hzc⟩, rfl⟩
          exact hc ((c.mem_supp_iff z).mp hzc).symm
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))

/-- **Connected-component decomposition (`\cite[Theorem 1.1]{NV}`)**: for a finite simple graph `G`
on a nonempty vertex type `V`, field `k`, and integer `t ≥ 1`, `MvPolynomial.idealOfVars V k` is
an associated prime of `MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t` if and only if there
exist positive integers `a c` indexed by the connected components `c` of `G` with
`∑ c, a c + 1 = t + Fintype.card G.ConnectedComponent` such that `MvPolynomial.idealOfVars c k` is
an associated prime of `MvPolynomial c k ⧸ c.toSimpleGraph.closedNeighborhoodIdeal k ^ (a c)` for
every component `c`. -/
theorem idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal_pow_iff_components
    {V k : Type*} [Field k] [Finite V] [Nonempty V] {G : SimpleGraph V}
    [Fintype G.ConnectedComponent] {t : ℕ} (ht : 1 ≤ t) :
    MvPolynomial.idealOfVars V k ∈
        associatedPrimes (MvPolynomial V k)
          (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t) ↔
      ∃ a : G.ConnectedComponent → ℕ,
        (∀ c, 1 ≤ a c) ∧
        (∑ c, a c) + 1 = t + Fintype.card G.ConnectedComponent ∧
        ∀ c : G.ConnectedComponent, MvPolynomial.idealOfVars c k ∈
          associatedPrimes (MvPolynomial c k)
            (MvPolynomial c k ⧸ c.toSimpleGraph.closedNeighborhoodIdeal k ^ (a c)) := by
  classical
  have _ := ht
  have hJ_sqf := G.isSquarefreeMonomialIdeal_closedNeighborhoodIdeal k
  have hC_sqf (c : G.ConnectedComponent) :=
    c.toSimpleGraph.isSquarefreeMonomialIdeal_closedNeighborhoodIdeal k
  refine ⟨fun hm ↦ ?_, fun ⟨a, ha1, hsum, hass⟩ ↦ ?_⟩
  · obtain ⟨α, _, hcol⟩ :=
      (closedNeighborhood_idealOfVars_mem_associatedPrimes_pow_iff hJ_sqf t).mp hm
    obtain ⟨hnot, hX⟩ :=
      (SimpleGraph.colon_singleton_monomial_eq_idealOfVars_iff
        (hJ_sqf.isMonomialIdeal.pow t)).mp hcol
    have hex_not (c₀ : G.ConnectedComponent) :
        ∃ m : ℕ, MvPolynomial.monomial (compRestrict c₀ α) (1 : k) ∉
          c₀.toSimpleGraph.closedNeighborhoodIdeal k ^ m := by
      refine ⟨t, fun hmem ↦ hnot ?_⟩
      refine (monomial_mem_closedNeighborhoodIdeal_pow_iff_components α t).mpr
        ⟨fun c ↦ if c = c₀ then t else 0, ?_, fun c ↦ ?_⟩
      · simp
      · dsimp only
        split_ifs with hc
        · subst hc; exact hmem
        · rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    let a : G.ConnectedComponent → ℕ := fun c ↦ Nat.find (hex_not c)
    have ha_not (c : G.ConnectedComponent) :
        MvPolynomial.monomial (compRestrict c α) (1 : k) ∉
          c.toSimpleGraph.closedNeighborhoodIdeal k ^ (a c) :=
      Nat.find_spec (hex_not c)
    have ha1 (c : G.ConnectedComponent) : 1 ≤ a c := by
      by_contra h0
      have ha0 : a c = 0 := by omega
      have htop : MvPolynomial.monomial (compRestrict c α) (1 : k) ∈
          c.toSimpleGraph.closedNeighborhoodIdeal k ^ (a c) := by
        rw [ha0, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      exact ha_not c htop
    have ha_prev (c : G.ConnectedComponent) :
        MvPolynomial.monomial (compRestrict c α) (1 : k) ∈
          c.toSimpleGraph.closedNeighborhoodIdeal k ^ (a c - 1) := by
      by_contra hnot_prev
      have hlt : a c - 1 < a c := by have := ha1 c; omega
      exact Nat.find_min (hex_not c) hlt hnot_prev
    have ha_le_of_mem {c : G.ConnectedComponent} {m : ℕ}
        (hm_in : MvPolynomial.monomial (compRestrict c α) (1 : k) ∈
          c.toSimpleGraph.closedNeighborhoodIdeal k ^ m) :
        m ≤ a c - 1 := by
      by_contra hgt
      have hle : a c ≤ m := by omega
      exact ha_not c (Ideal.pow_le_pow_right hle hm_in)
    have hpred_lt_t : ∑ c : G.ConnectedComponent, (a c - 1) < t := by
      by_contra hge
      have hle : t ≤ ∑ c : G.ConnectedComponent, (a c - 1) := by omega
      have hmem_sum :
          MvPolynomial.monomial α (1 : k) ∈
            G.closedNeighborhoodIdeal k ^ (∑ c : G.ConnectedComponent, (a c - 1)) :=
        (monomial_mem_closedNeighborhoodIdeal_pow_iff_components α _).mpr
          ⟨fun c ↦ a c - 1, rfl, ha_prev⟩
      exact hnot (Ideal.pow_le_pow_right hle hmem_sum)
    have hX_comp (c : G.ConnectedComponent) (x : c) :
        MvPolynomial.X x * MvPolynomial.monomial (compRestrict c α) (1 : k) ∈
          c.toSimpleGraph.closedNeighborhoodIdeal k ^ (a c) := by
      have hx_mem := hX x.1
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        monomial_mem_closedNeighborhoodIdeal_pow_iff_components] at hx_mem
      obtain ⟨d, hd, hcomp⟩ := hx_mem
      have hd_other : ∀ c' ∈ Finset.univ.erase c, d c' ≤ a c' - 1 := by
        intro c' hc'
        have hne : c' ≠ c := Finset.ne_of_mem_erase hc'
        have hxc : G.connectedComponentMk x.1 = c := (c.mem_supp_iff x.1).mp x.2
        have hx_notin : x.1 ∉ c' := fun h ↦ hne (((c'.mem_supp_iff x.1).mp h).symm.trans hxc)
        have hmem_c' := hcomp c'
        rw [compRestrict_single_add_of_notMem hx_notin] at hmem_c'
        exact ha_le_of_mem hmem_c'
      have hsum_er :
          d c + ∑ c' ∈ Finset.univ.erase c, d c' = t := by
        rw [Finset.add_sum_erase Finset.univ d (Finset.mem_univ c), hd]
      have hsum_pred :
          (a c - 1) + ∑ c' ∈ Finset.univ.erase c, (a c' - 1) =
            ∑ c' : G.ConnectedComponent, (a c' - 1) :=
        Finset.add_sum_erase Finset.univ (fun c' ↦ a c' - 1) (Finset.mem_univ c)
      have hle_er :
          ∑ c' ∈ Finset.univ.erase c, d c' ≤ ∑ c' ∈ Finset.univ.erase c, (a c' - 1) :=
        Finset.sum_le_sum hd_other
      have hac_le : a c ≤ d c := by
        have := ha1 c
        omega
      have hmem_c := hcomp c
      rw [compRestrict_single_add_of_mem x.2] at hmem_c
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      exact Ideal.pow_le_pow_right hac_le hmem_c
    have hcol_c (c : G.ConnectedComponent) :
        (c.toSimpleGraph.closedNeighborhoodIdeal k ^ (a c)).colon
            ({MvPolynomial.monomial (compRestrict c α) (1 : k)} : Set (MvPolynomial c k)) =
          MvPolynomial.idealOfVars c k :=
      (SimpleGraph.colon_singleton_monomial_eq_idealOfVars_iff
        ((hC_sqf c).isMonomialIdeal.pow (a c))).mpr ⟨ha_not c, hX_comp c⟩
    have hass_c (c : G.ConnectedComponent) :
        MvPolynomial.idealOfVars c k ∈
          associatedPrimes (MvPolynomial c k)
            (MvPolynomial c k ⧸ c.toSimpleGraph.closedNeighborhoodIdeal k ^ (a c)) := by
      refine (closedNeighborhood_idealOfVars_mem_associatedPrimes_pow_iff
        (hC_sqf c) (a c)).mpr ⟨compRestrict c α, fun x ↦ ?_, hcol_c c⟩
      have hcol_coord :
          (c.toSimpleGraph.closedNeighborhoodIdeal k ^ (a c)).colon
              ({MvPolynomial.monomial (compRestrict c α) (1 : k)} : Set (MvPolynomial c k)) =
            MvPolynomial.coordVarIdeal k (Set.univ : Set c) := by
        rw [hcol_c c, MvPolynomial.coordVarIdeal_univ]
      have hlt_ideg :=
        MvPolynomial.IsMonomialIdeal.lt_iDegree_of_colon_monomial_eq_coordVarIdeal
          hcol_coord (Set.mem_univ x)
      exact lt_of_lt_of_le hlt_ideg ((hC_sqf c).iDegree_pow_le (a c) x)
    have ht_le : t ≤ (∑ c : G.ConnectedComponent, (a c - 1)) + 1 := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      let c₀ := G.connectedComponentMk v₀
      let x₀ : c₀ := ⟨v₀, rfl⟩
      have hx₀_mem := hX v₀
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        monomial_mem_closedNeighborhoodIdeal_pow_iff_components] at hx₀_mem
      obtain ⟨d, hd, hcomp⟩ := hx₀_mem
      have hd_c₀ : d c₀ ≤ a c₀ := by
        by_contra hgt
        have hle : a c₀ + 1 ≤ d c₀ := by omega
        have hmem_succ :
            MvPolynomial.monomial (Finsupp.single x₀ 1 + compRestrict c₀ α) (1 : k) ∈
              c₀.toSimpleGraph.closedNeighborhoodIdeal k ^ (a c₀ + 1) := by
          have hm0 := Ideal.pow_le_pow_right hle (hcomp c₀)
          rwa [compRestrict_single_add_of_mem rfl] at hm0
        exact ha_not c₀
          (monomial_mem_pow_of_single_add_mem_pow_succ (hC_sqf c₀).isMonomialIdeal hmem_succ)
      have hd_other : ∀ c ∈ Finset.univ.erase c₀, d c ≤ a c - 1 := by
        intro c hc
        have hne : c ≠ c₀ := Finset.ne_of_mem_erase hc
        have hv₀_notin : v₀ ∉ c := fun h ↦ hne ((c.mem_supp_iff v₀).mp h).symm
        have hmem_c := hcomp c
        rw [compRestrict_single_add_of_notMem hv₀_notin] at hmem_c
        exact ha_le_of_mem hmem_c
      have hsum_d : d c₀ + ∑ c ∈ Finset.univ.erase c₀, d c = t := by
        rw [Finset.add_sum_erase Finset.univ d (Finset.mem_univ c₀), hd]
      have hsum_pred :
          (a c₀ - 1) + ∑ c ∈ Finset.univ.erase c₀, (a c - 1) =
            ∑ c : G.ConnectedComponent, (a c - 1) :=
        Finset.add_sum_erase Finset.univ (fun c ↦ a c - 1) (Finset.mem_univ c₀)
      have hle_er :
          ∑ c ∈ Finset.univ.erase c₀, d c ≤ ∑ c ∈ Finset.univ.erase c₀, (a c - 1) :=
        Finset.sum_le_sum hd_other
      have := ha1 c₀
      omega
    have hsum_a :
        (∑ c : G.ConnectedComponent, a c) =
          (∑ c : G.ConnectedComponent, (a c - 1)) + Fintype.card G.ConnectedComponent := by
      have h1 :
          ∑ c : G.ConnectedComponent, a c =
            ∑ c : G.ConnectedComponent, ((a c - 1) + 1) :=
        Finset.sum_congr rfl fun c _ ↦ by have := ha1 c; omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    exact ⟨a, ha1, by omega, hass_c⟩
  · have hex_c (c : G.ConnectedComponent) :
        ∃ α_c : c →₀ ℕ,
          (∀ x : c, α_c x < a c) ∧
          MvPolynomial.monomial α_c (1 : k) ∉
            c.toSimpleGraph.closedNeighborhoodIdeal k ^ (a c) ∧
          ∀ x : c, MvPolynomial.X x * MvPolynomial.monomial α_c (1 : k) ∈
            c.toSimpleGraph.closedNeighborhoodIdeal k ^ (a c) := by
      obtain ⟨α_c, hlt_c, hcol_c⟩ :=
        (closedNeighborhood_idealOfVars_mem_associatedPrimes_pow_iff
          (hC_sqf c) (a c)).mp (hass c)
      obtain ⟨hnot_c, hX_c⟩ :=
        (SimpleGraph.colon_singleton_monomial_eq_idealOfVars_iff
          ((hC_sqf c).isMonomialIdeal.pow (a c))).mp hcol_c
      exact ⟨α_c, hlt_c, hnot_c, hX_c⟩
    choose α_c hlt_c hnot_c hX_c using hex_c
    have hprev_c (c : G.ConnectedComponent) :
        MvPolynomial.monomial (α_c c) (1 : k) ∈
          c.toSimpleGraph.closedNeighborhoodIdeal k ^ (a c - 1) := by
      have _ : Nonempty c := c.connected_toSimpleGraph.nonempty
      obtain ⟨x₀⟩ := ‹Nonempty c›
      have hx₀ := hX_c c x₀
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul] at hx₀
      have hm_succ : (a c - 1) + 1 = a c := by have := ha1 c; omega
      rw [← hm_succ] at hx₀
      exact monomial_mem_pow_of_single_add_mem_pow_succ (hC_sqf c).isMonomialIdeal hx₀
    let α : V →₀ ℕ := compAssemble α_c
    have hα_comp (c : G.ConnectedComponent) : compRestrict c α = α_c c :=
      compRestrict_compAssemble α_c c
    have hac_le_t (c : G.ConnectedComponent) : a c ≤ t := by
      have hcard_pos : 1 ≤ Fintype.card G.ConnectedComponent := by
        obtain ⟨v₀⟩ := ‹Nonempty V›
        exact Fintype.card_pos_iff.mpr ⟨G.connectedComponentMk v₀⟩
      have hsum_er :
          a c + ∑ c' ∈ Finset.univ.erase c, a c' = ∑ c' : G.ConnectedComponent, a c' :=
        Finset.add_sum_erase Finset.univ a (Finset.mem_univ c)
      have her_ge : Fintype.card G.ConnectedComponent - 1 ≤ ∑ c' ∈ Finset.univ.erase c, a c' := by
        have h1 :
            ∑ _c' ∈ Finset.univ.erase c, 1 ≤ ∑ c' ∈ Finset.univ.erase c, a c' :=
          Finset.sum_le_sum fun c' _ ↦ ha1 c'
        simpa [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ] using h1
      omega
    refine (closedNeighborhood_idealOfVars_mem_associatedPrimes_pow_iff hJ_sqf t).mpr
      ⟨α, fun v ↦ ?_, ?_⟩
    · rw [compAssemble_apply]
      exact lt_of_lt_of_le (hlt_c (G.connectedComponentMk v) ⟨v, rfl⟩)
        (hac_le_t (G.connectedComponentMk v))
    · refine (SimpleGraph.colon_singleton_monomial_eq_idealOfVars_iff
        (hJ_sqf.isMonomialIdeal.pow t)).mpr ⟨fun hmem ↦ ?_, fun v ↦ ?_⟩
      · rw [monomial_mem_closedNeighborhoodIdeal_pow_iff_components] at hmem
        obtain ⟨d, hd, hcomp⟩ := hmem
        have hd_lt : ∀ c : G.ConnectedComponent, d c + 1 ≤ a c := by
          intro c
          by_contra hge
          have hle : a c ≤ d c := by omega
          have hm_c := hcomp c
          rw [hα_comp c] at hm_c
          exact hnot_c c (Ideal.pow_le_pow_right hle hm_c)
        have hsum_lt :
            t + Fintype.card G.ConnectedComponent ≤ ∑ c : G.ConnectedComponent, a c := by
          have h1 :
              ∑ c : G.ConnectedComponent, (d c + 1) ≤ ∑ c : G.ConnectedComponent, a c :=
            Finset.sum_le_sum fun c _ ↦ hd_lt c
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
            hd] at h1
          exact h1
        omega
      · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
          monomial_mem_closedNeighborhoodIdeal_pow_iff_components]
        let c₀ := G.connectedComponentMk v
        let x₀ : c₀ := ⟨v, rfl⟩
        refine ⟨fun c ↦ if c = c₀ then a c₀ else a c - 1, ?_, fun c ↦ ?_⟩
        · have h1 :
              ∑ c : G.ConnectedComponent, (if c = c₀ then a c₀ else a c - 1) =
                a c₀ + ∑ c ∈ Finset.univ.erase c₀, (a c - 1) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀), ite_eq_left rfl]
            refine congrArg (a c₀ + ·) (Finset.sum_congr rfl fun c hc ↦ ?_)
            rw [ite_eq_right (Finset.ne_of_mem_erase hc)]
          have h2 :
              ∑ c : G.ConnectedComponent, a c =
                a c₀ + ∑ c ∈ Finset.univ.erase c₀, a c :=
            (Finset.add_sum_erase Finset.univ a (Finset.mem_univ c₀)).symm
          have h3 :
              (∑ c ∈ Finset.univ.erase c₀, (a c - 1)) +
                  (Fintype.card G.ConnectedComponent - 1) =
                ∑ c ∈ Finset.univ.erase c₀, a c := by
            have h4 :
                ∑ c ∈ Finset.univ.erase c₀, a c =
                  ∑ c ∈ Finset.univ.erase c₀, ((a c - 1) + 1) :=
              Finset.sum_congr rfl fun c _ ↦ by have := ha1 c; omega
            rw [h4, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, smul_eq_mul,
              mul_one]
          have hcard_pos : 1 ≤ Fintype.card G.ConnectedComponent :=
            Fintype.card_pos_iff.mpr ⟨c₀⟩
          dsimp only
          omega
        · dsimp only
          split_ifs with hc
          · subst hc
            rw [compRestrict_single_add_of_mem rfl, hα_comp c₀]
            simpa [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul] using hX_c c₀ x₀
          · have hv_notin : v ∉ c := fun h ↦ hc ((c.mem_supp_iff v).mp h).symm
            rw [compRestrict_single_add_of_notMem hv_notin, hα_comp c]
            exact hprev_c c

/-- If `G` is a finite simple graph on a nonempty vertex type `V` with no isolated vertices and
`MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2`, then `G` is connected. -/
theorem connected_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal_sq_of_no_isolated
    {V k : Type*} [Field k] [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hm : MvPolynomial.idealOfVars V k ∈
      associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2)) :
    G.Connected := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  obtain ⟨a, ha1, hsum, hass⟩ :=
    (idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal_pow_iff_components
      (by omega : 1 ≤ 2)).mp hm
  have ha2 : ∀ c : G.ConnectedComponent, 2 ≤ a c := by
    intro c
    have h1 := ha1 c
    by_contra hlt
    have hac1 : a c = 1 := by omega
    have _ : Nonempty c := c.connected_toSimpleGraph.nonempty
    have hc_noiso : ∀ x : c, ∃ y : c, c.toSimpleGraph.Adj x y := by
      intro x
      obtain ⟨w, hadj⟩ := hnoiso x.1
      have hwc : w ∈ c := c.mem_supp_of_adj_mem_supp x.2 hadj
      exact ⟨⟨w, hwc⟩, (c.toSimpleGraph_adj x.2 hwc).mpr hadj⟩
    have hass_c := hass c
    rw [hac1, pow_one] at hass_c
    exact notMem_associatedPrimes_closedNeighborhoodIdeal_of_no_isolated k hc_noiso hass_c
  have hsum_ge : 2 * Fintype.card G.ConnectedComponent ≤ ∑ c : G.ConnectedComponent, a c := by
    have h1 := Finset.sum_le_sum fun (c : G.ConnectedComponent) (_ : c ∈ Finset.univ) ↦ ha2 c
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] using h1
  have hcard_le : Fintype.card G.ConnectedComponent ≤ 1 := by omega
  have _ : Subsingleton G.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp hcard_le
  refine Connected.mk fun u v ↦ ?_
  exact ConnectedComponent.exact (Subsingleton.elim _ _)

/-- If `G` is a finite simple graph (possibly disconnected), `t ≥ 2`, and
`MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t`, then every connected component `c` of `G`
satisfies `c.toSimpleGraph.diam ≤ 7 * t - 8`. -/
theorem component_diam_le_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal
    {V k : Type*} [Field k] [Finite V] {G : SimpleGraph V}
    {t : ℕ} (ht : 2 ≤ t)
    (hm : MvPolynomial.idealOfVars V k ∈
      associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t))
    (c : G.ConnectedComponent) :
    c.toSimpleGraph.diam ≤ 7 * t - 8 := by
  classical
  have _ : Nonempty V := ⟨c.out⟩
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  obtain ⟨a, ha1, hsum, hass⟩ :=
    (idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal_pow_iff_components
      (by omega : 1 ≤ t)).mp hm
  have hac_le_t : a c ≤ t := by
    have hcard_pos : 1 ≤ Fintype.card G.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨c⟩
    have hsum_er :
        a c + ∑ c' ∈ Finset.univ.erase c, a c' = ∑ c' : G.ConnectedComponent, a c' :=
      Finset.add_sum_erase Finset.univ a (Finset.mem_univ c)
    have her_ge : Fintype.card G.ConnectedComponent - 1 ≤ ∑ c' ∈ Finset.univ.erase c, a c' := by
      have h1 :
          ∑ _c' ∈ Finset.univ.erase c, 1 ≤ ∑ c' ∈ Finset.univ.erase c, a c' :=
        Finset.sum_le_sum fun c' _ ↦ ha1 c'
      simpa [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ] using h1
    omega
  rcases eq_or_lt_of_le (ha1 c) with hac1 | hac2
  · have hsub : Subsingleton c := by
      refine ⟨fun x y ↦ ?_⟩
      by_contra hne
      have _ : Nonempty c := ⟨x⟩
      have _ : Nontrivial c := ⟨⟨x, y, hne⟩⟩
      have hass_c := hass c
      rw [← hac1, pow_one] at hass_c
      exact notMem_associatedPrimes_closedNeighborhoodIdeal_of_no_isolated k
        c.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial hass_c
    have hediam0 : c.toSimpleGraph.ediam = 0 := by
      refine le_antisymm ?_ bot_le
      refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
      rw [Subsingleton.elim x y, SimpleGraph.edist_self]
    have hdiam0 : c.toSimpleGraph.diam = 0 := congrArg ENat.toNat hediam0
    omega
  · have hdiam_c :=
      diam_le_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal
        c.connected_toSimpleGraph hac2 (hass c)
    omega

private lemma isMaximal_idealOfVars (V k : Type*) [Field k] :
    (MvPolynomial.idealOfVars V k).IsMaximal := by
  have hker : MvPolynomial.idealOfVars V k =
      RingHom.ker (MvPolynomial.eval (0 : V → k)) := by
    ext p
    rw [RingHom.mem_ker, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
      ← pow_one (MvPolynomial.idealOfVars V k), MvPolynomial.mem_pow_idealOfVars_iff']
    simp [Finsupp.degree_eq_zero_iff]
  rw [hker]
  exact RingHom.ker_isMaximal_of_surjective (MvPolynomial.eval (0 : V → k))
    fun c ↦ ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩

/-- Over a field `k` and finite variable type `V`, the grade (`Ideal.depth`) of `S ⧸ I` at the
homogeneous maximal ideal `MvPolynomial.idealOfVars V k` is `0` if and only if
`MvPolynomial.idealOfVars V k` is an associated prime of `S ⧸ I`. -/
theorem idealOfVars_depth_eq_zero_iff_mem_associatedPrimes
    {V k : Type*} [Field k] [Finite V] (I : Ideal (MvPolynomial V k)) :
    (MvPolynomial.idealOfVars V k).depth
        (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I)) = 0 ↔
      MvPolynomial.idealOfVars V k ∈
        associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I) := by
  rw [Ideal.depth_eq_zero_iff_exists_associatedPrimes]
  refine ⟨fun ⟨p, hp, hle⟩ ↦ ?_, fun hm ↦ ⟨_, hm, le_rfl⟩⟩
  have hmax : (MvPolynomial.idealOfVars V k).IsMaximal := isMaximal_idealOfVars V k
  have heq : MvPolynomial.idealOfVars V k = p := hmax.eq_of_le hp.isPrime.ne_top hle
  rwa [heq]

/-- Over a field `k` and finite vertex type `V`, `Ideal.depth` at `MvPolynomial.idealOfVars V k`
of `MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t` is `0` if and only if
`MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t`. -/
theorem closedNeighborhoodIdeal_pow_depth_eq_zero_iff_mem_associatedPrimes
    {V k : Type*} [Field k] [Finite V] (G : SimpleGraph V) (t : ℕ) :
    (MvPolynomial.idealOfVars V k).depth
        (ModuleCat.of (MvPolynomial V k)
          (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t)) = 0 ↔
      MvPolynomial.idealOfVars V k ∈
        associatedPrimes (MvPolynomial V k)
          (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t) :=
  idealOfVars_depth_eq_zero_iff_mem_associatedPrimes (G.closedNeighborhoodIdeal k ^ t)

/-- Disconnected `t = 3` witness with no isolated vertices (`asspowersneighborhoodideals.tex:298`):
the disjoint union of two copies of `extremeUnitGraph` on `Bool × Fin 12` is disconnected, has no
isolated vertices, and has `MvPolynomial.idealOfVars (Bool × Fin 12) ℚ` as an associated prime
of `MvPolynomial (Bool × Fin 12) ℚ ⧸ G.closedNeighborhoodIdeal ℚ ^ 3`. -/
theorem exists_disconnected_no_isolated_closedNeighborhoodIdeal_cube :
    ∃ (G : SimpleGraph (Bool × Fin 12)),
      ¬ G.Connected ∧
      (∀ v : Bool × Fin 12, ∃ w : Bool × Fin 12, G.Adj v w) ∧
      MvPolynomial.idealOfVars (Bool × Fin 12) ℚ ∈
        associatedPrimes (MvPolynomial (Bool × Fin 12) ℚ)
          (MvPolynomial (Bool × Fin 12) ℚ ⧸ G.closedNeighborhoodIdeal ℚ ^ 3) := by
  classical
  let G : SimpleGraph (Bool × Fin 12) :=
    { Adj := fun u v ↦ u.1 = v.1 ∧ extremeUnitGraph.Adj u.2 v.2
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ ⟨_, h⟩ ↦ extremeUnitGraph.loopless.irrefl _ h⟩ }
  let embed (b : Bool) : extremeUnitGraph →g G :=
    { toFun := fun j ↦ (b, j), map_rel' := fun hadj ↦ ⟨rfl, hadj⟩ }
  have hwalk_fst : ∀ {u v : Bool × Fin 12}, G.Walk u v → u.1 = v.1 := fun p ↦ by
    induction p with | nil => rfl | cons hadj _ ih => exact hadj.1.trans ih
  have hdisconn : ¬ G.Connected := fun hconn ↦
    Bool.false_ne_true (hwalk_fst (hconn.preconnected (false, 0) (true, 0)).some)
  have hnoiso : ∀ v : Bool × Fin 12, ∃ w : Bool × Fin 12, G.Adj v w := fun v ↦
    let ⟨w, hw⟩ := extremeUnitGraph_connected.preconnected.exists_adj_of_nontrivial v.2
    ⟨(v.1, w), rfl, hw⟩
  have hcomp_iso (c : G.ConnectedComponent) : c.toSimpleGraph ≃g extremeUnitGraph := by
    have _ : Nonempty c := c.connected_toSimpleGraph.nonempty
    let v₀ : Bool × Fin 12 := Quot.out c
    have hv₀ : G.connectedComponentMk v₀ = c := Quot.out_eq c
    have hmem_fst : ∀ x : c, x.1.1 = v₀.1 := fun x ↦
      hwalk_fst (ConnectedComponent.eq.mp (((c.mem_supp_iff x.1).mp x.2).trans hv₀.symm)).some
    have hinv_mem (i : Fin 12) : (v₀.1, i) ∈ c := by
      have hreach : G.Reachable (v₀.1, i) v₀ :=
        ⟨(extremeUnitGraph_connected.preconnected i v₀.2).some.map (embed v₀.1)⟩
      exact (c.mem_supp_iff (v₀.1, i)).mpr ((ConnectedComponent.eq.mpr hreach).trans hv₀)
    refine
      { toFun := fun x ↦ x.1.2, invFun := fun i ↦ ⟨(v₀.1, i), hinv_mem i⟩,
        left_inv := fun x ↦ Subtype.ext (Prod.ext (hmem_fst x).symm rfl),
        right_inv := fun _ ↦ rfl,
        map_rel_iff' := fun {x y} ↦ by
          change extremeUnitGraph.Adj x.1.2 y.1.2 ↔ c.toSimpleGraph.Adj x y
          rw [c.toSimpleGraph_adj x.2 y.2]
          exact ⟨fun h ↦ show G.Adj x.1 y.1 from ⟨(hmem_fst x).trans (hmem_fst y).symm, h⟩,
            fun h ↦ h.2⟩ }
  have hcard : Fintype.card G.ConnectedComponent = 2 := by
    let e : G.ConnectedComponent ≃ Bool :=
      { toFun := ConnectedComponent.lift (fun v ↦ v.1) fun _ _ p _ ↦ hwalk_fst p
        invFun := fun b ↦ G.connectedComponentMk (b, 0)
        left_inv := ConnectedComponent.ind fun v ↦ ConnectedComponent.eq.mpr
          ⟨(extremeUnitGraph_connected.preconnected 0 v.2).some.map (embed v.1)⟩
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_bool]
  refine ⟨G, hdisconn, hnoiso, ?_⟩
  refine (idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal_pow_iff_components
    (G := G) (by decide : 1 ≤ 3)).mpr ⟨fun _ ↦ 2, fun _ ↦ Nat.le_succ 1, ?_, fun c ↦ ?_⟩
  · simp [hcard]
  · exact ((hcomp_iso c).isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_pow_iff ℚ 2).mpr
      extremeUnitGraph_associatedPrimes_witness.2.2

end ComponentDecomposition

end Papers.arxiv_2604_23428
