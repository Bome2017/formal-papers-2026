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

public import PaperLib.RingTheory.ReesAlgebra.BrodmannStability
public import PaperLib.RingTheory.StanleyReisner.ClosedNeighborhood
public import Papers.arxiv_2604_23428.Defs
public import Papers.arxiv_2604_23428.ExtremalGraphs

import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Papers.arxiv_2604_23428.ExtremeGraphAssoc

/-!
# Closed Neighborhood Ideal Diameter Bound and Stability Index (`arXiv:2604.23428`)

Formalizes the disjoint closed-neighborhood extraction, sharp diameter bound, and Brodmann
stability-index lower bounds for closed neighborhood ideals from *Associated primes of powers of
closed neighborhood ideals and diameters of graphs* (`arXiv:2604.23428`, Ha Thi Thu Hien and
Thanh Vu), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Disjoint closed-neighborhood extraction from graph diameter: at least `G.diam / 3 + 1` vertices
  with pairwise disjoint closed neighborhoods in any connected graph `G`.
- Main diameter bound and sharpness: for every field `k` and `t ≥ 2`, every finite connected
  graph `G` with `idealOfVars V k ∈ associatedPrimes _ (_ ⧸ G.closedNeighborhoodIdeal k ^ t)`
  satisfies `G.diam ≤ 7 * t - 8`, and this bound is unconditionally sharp (`extremeGraph (t - 1)`
  and on `Fin ((t - 1) * 12)`).
- Arbitrarily large associated-prime stability index: for `t ≥ 1`, `idealOfVars` is not an
  associated prime of `S / NI(G_t)^t`, hence
  `t + 1 ≤ ((extremeGraph t).closedNeighborhoodIdeal k).assocPrimesStabilityIndex` and
  `t ≤ ((extremeGraph t).closedNeighborhoodIdeal k).assocPrimesStabilityIndex`, yielding finite
  connected graphs of arbitrarily large closed-neighborhood stability index.

## Main declarations

Inside `namespace Papers.arxiv_2604_23428`:

- `exists_card_pairwise_disjoint_closedNeighborSet_of_diam`
- `diam_le_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal`
- `diam_le_and_sharp_of_closedNeighborhoodIdeal`
- `closedNeighborhoodIdeal_diam_le_and_sharp`
- `extremeUnitGraph_associatedPrimes_witness`
- `notMem_associatedPrimes_closedNeighborhoodIdeal_of_no_isolated`
- `idealOfVars_notMem_associatedPrimes_extremeGraph_closedNeighborhoodIdeal_pow`
- `succ_le_assocPrimesStabilityIndex_closedNeighborhoodIdeal_extremeGraph`
- `le_assocPrimesStabilityIndex_closedNeighborhoodIdeal_extremeGraph`
- `exists_le_assocPrimesStabilityIndex_closedNeighborhoodIdeal`

## Source correspondence

- `asspowersneighborhoodideals.tex` (`arXiv:2604.23428`), Sections 1 and 2:
  - `\label{lem_disjoint_ind}` (Section 2):
    `exists_card_pairwise_disjoint_closedNeighborSet_of_diam`.
  - `\label{thm_diam}` (Section 1 and Section 2):
    `diam_le_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal`,
    `diam_le_and_sharp_of_closedNeighborhoodIdeal`,
    `closedNeighborhoodIdeal_diam_le_and_sharp`.
  - Section 2 remark on Brodmann stability index (L535--539):
    `notMem_associatedPrimes_closedNeighborhoodIdeal_of_no_isolated`,
    `idealOfVars_notMem_associatedPrimes_extremeGraph_closedNeighborhoodIdeal_pow`,
    `succ_le_assocPrimesStabilityIndex_closedNeighborhoodIdeal_extremeGraph`,
    `le_assocPrimesStabilityIndex_closedNeighborhoodIdeal_extremeGraph`,
    `exists_le_assocPrimesStabilityIndex_closedNeighborhoodIdeal`.

## Formalization notes

In `asspowersneighborhoodideals.tex`, the proof of `\label{thm_diam}` invokes
`\label{lem_disjoint_ind}` on components of `G[W]` directly (which can share `G`-neighbors
outside `W`). Here `diam_le_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal` decomposes
`W` into connected components of the distance-at-most-2 graph `H` on `W`. See
`Papers/arxiv_2604_23428/README.md` for further formalization notes.
-/

public section

namespace Papers.arxiv_2604_23428

open SimpleGraph

/-! ### 1. Pairwise Disjoint Closed Neighborhoods from Diameter -/

section DisjointNeighborhoods

private lemma dist_getVert_eq_sub_of_length_eq_dist {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.length = G.dist u v) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ p.length) : G.dist (p.getVert i) (p.getVert j) = j - i := by
  let q := (p.drop i).take (j - i)
  have hsub : q.IsSubwalk p := (Walk.isSubwalk_take _ _).trans (Walk.isSubwalk_drop _ _)
  have hdist := SimpleGraph.length_eq_dist_of_subwalk hp hsub
  have hlen : q.length = j - i := by simp only [q, Walk.take_length, Walk.drop_length]; omega
  have hend : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
  exact hend ▸ hdist.symm.trans hlen

private lemma disjoint_closedNeighborSet_of_three_le_dist {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {x y : V} (hxy : 3 ≤ G.dist x y) :
    Disjoint (G.closedNeighborSet x) (G.closedNeighborSet y) := by
  rw [Set.disjoint_left]
  intro z hzx hzy
  have hdxz : G.dist x z ≤ 1 := by
    rcases hzx with rfl | hadj <;> [simp; exact le_of_eq (dist_eq_one_iff_adj.mpr hadj)]
  have hdzy : G.dist z y ≤ 1 := by
    rcases hzy with rfl | hadj <;> [simp; exact le_of_eq (dist_eq_one_iff_adj.mpr hadj.symm)]
  have htri : G.dist x y ≤ G.dist x z + G.dist z y := hG.dist_triangle
  omega

/-- Every connected simple graph `G` admits `G.diam / 3 + 1` vertices whose closed
neighborhoods in `G` are pairwise disjoint. -/
theorem exists_card_pairwise_disjoint_closedNeighborSet_of_diam
    {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    ∃ S : Finset V, S.card = G.diam / 3 + 1 ∧
      Set.Pairwise (S : Set V) fun u v ↦
        Disjoint (G.closedNeighborSet u) (G.closedNeighborSet v) := by
  classical
  have _ : Nonempty V := hG.nonempty
  obtain ⟨u₀, v₀, huv₀⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := (hG u₀ v₀).exists_walk_length_eq_dist
  have hplen : p.length = G.diam := hp.trans huv₀
  let f : Fin (G.diam / 3 + 1) → V := fun m ↦ p.getVert (3 * m.val)
  have hdist_ge {m₁ m₂ : Fin (G.diam / 3 + 1)} (hne : m₁ ≠ m₂) :
      3 ≤ G.dist (f m₁) (f m₂) := by
    have hm1_le : 3 * m₁.val ≤ p.length := by have := m₁.isLt; omega
    have hm2_le : 3 * m₂.val ≤ p.length := by have := m₂.isLt; omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · rw [dist_getVert_eq_sub_of_length_eq_dist hp (by omega) hm2_le]
      omega
    · rw [SimpleGraph.dist_comm, dist_getVert_eq_sub_of_length_eq_dist hp (by omega) hm1_le]
      omega
  have hinj : Function.Injective f := by
    intro m₁ m₂ heq
    by_contra hne
    have hd := hdist_ge hne
    rw [heq, SimpleGraph.dist_self] at hd
    omega
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro u hu v hv huv
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
    obtain ⟨m₁, rfl⟩ := hu
    obtain ⟨m₂, rfl⟩ := hv
    have hm_ne : m₁ ≠ m₂ := fun h ↦ huv (congrArg f h)
    exact disjoint_closedNeighborSet_of_three_le_dist hG (hdist_ge hm_ne)

end DisjointNeighborhoods

/-! ### 2. Diameter Upper Bound, Sharpness, and Stability Index -/

section MainTheorem

private lemma closedNeighborSet_indicator_eq_ite {V : Type*} [Finite V] (G : SimpleGraph V)
    (v w : V) [Decidable (w ∈ G.closedNeighborSet v)] :
    (((G.closedNeighborSet v).toFinite.toFinset).sum fun z ↦ Finsupp.single z (1 : ℕ)) w =
      if w ∈ G.closedNeighborSet v then 1 else 0 := by
  classical
  rw [Finset.sum_apply']
  by_cases hw : w ∈ G.closedNeighborSet v
  · have hmem : w ∈ (G.closedNeighborSet v).toFinite.toFinset :=
      (Set.Finite.mem_toFinset _).mpr hw
    rw [Finset.sum_eq_single w (fun z _ hzw ↦ Finsupp.single_eq_of_ne hzw.symm)
      (fun hnot ↦ False.elim (hnot hmem)), Finsupp.single_eq_same, ite_eq_left hw]
  · rw [Finset.sum_eq_zero fun z hz ↦ Finsupp.single_eq_of_ne fun hwz : w = z ↦
      hw (hwz ▸ (Set.Finite.mem_toFinset _).mp hz), ite_eq_right hw]

private lemma setClosedNeighborSet_good_steps {V : Type*} (k : Type*) [Field k] [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {t : ℕ} (ht : 2 ≤ t) {α : V →₀ ℕ}
    (hnot : MvPolynomial.monomial α (1 : k) ∉ G.closedNeighborhoodIdeal k ^ t)
    (hX : ∀ v : V, MvPolynomial.X v * MvPolynomial.monomial α (1 : k) ∈
      G.closedNeighborhoodIdeal k ^ t) :
    let U : Set V := (α.support : Set V)
    let W : Set V := {w : V | G.closedNeighborSet w ⊆ U}
    W.Nonempty ∧ G.setClosedNeighborSet W = U ∧ G.setClosedNeighborSet U = Set.univ := by
  classical
  intro U W
  have hmon := G.isMonomialIdeal_closedNeighborhoodIdeal k
  have hU_ne : U.Nonempty := by
    by_contra hU_empty
    rw [Set.not_nonempty_iff_eq_empty] at hU_empty
    have hα0 : α = 0 := Finsupp.support_eq_empty.mp (Finset.coe_eq_empty.mp hU_empty)
    obtain ⟨v₀⟩ := hG.nonempty
    have hv₀ := hX v₀
    rw [hα0, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_zero,
      ← MvPolynomial.mem_monomialUpperSet_iff, hmon.mem_monomialUpperSet_pow_iff] at hv₀
    obtain ⟨g, hg, hgle⟩ := hv₀
    have hge1 (j : Fin t) : 1 ≤ g j v₀ := by
      obtain ⟨w, hw⟩ := mem_monomialUpperSet_closedNeighborhoodIdeal_iff.mp (hg j)
      have hw1 : 1 ≤ g j w := hw w (G.self_mem_closedNeighborSet w)
      have hwg : g j w ≤ (Finsupp.single v₀ 1) w := by
        have h1 : g j w ≤ (∑ i, g i) w := by
          rw [Finset.sum_apply']
          exact Finset.single_le_sum (f := fun i ↦ g i w) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j)
        exact h1.trans (hgle w)
      have hwv : w = v₀ := by
        by_contra hne; rw [Finsupp.single_apply, ite_eq_right (Ne.symm hne)] at hwg; omega
      exact hwv ▸ hw1
    have h01 : (⟨0, by omega⟩ : Fin t) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hle1 : g ⟨0, by omega⟩ v₀ + g ⟨1, by omega⟩ v₀ ≤ ∑ j : Fin t, g j v₀ :=
      (Finset.sum_pair h01 (f := fun j ↦ g j v₀)).symm.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _)
    have hle2 := hgle v₀
    rw [Finset.sum_apply', Finsupp.single_eq_same] at hle2
    have := hge1 ⟨0, by omega⟩; have := hge1 ⟨1, by omega⟩; omega
  have hcover_step (z : V) :
      ∃ v₀ : V, z ∈ G.closedNeighborSet v₀ ∧ ∀ w ∈ G.closedNeighborSet v₀, w ≠ z → w ∈ U := by
    have hzX := hX z
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      ← MvPolynomial.mem_monomialUpperSet_iff, hmon.mem_monomialUpperSet_pow_iff] at hzX
    obtain ⟨g, hg, hgle⟩ := hzX
    choose v_of hv_of using
      fun j : Fin t ↦ mem_monomialUpperSet_closedNeighborhoodIdeal_iff.mp (hg j)
    let γ : Fin t → V →₀ ℕ := fun j ↦
      (G.closedNeighborSet (v_of j)).toFinite.toFinset.sum fun y ↦ Finsupp.single y 1
    have hγ_mem (j : Fin t) :
        γ j ∈ MvPolynomial.monomialUpperSet (G.closedNeighborhoodIdeal k) := by
      rw [MvPolynomial.mem_monomialUpperSet_iff, ← MvPolynomial.squarefreeMonomial_eq_monomial]
      exact G.squarefreeMonomial_closedNeighborSet_mem_closedNeighborhoodIdeal k (v_of j)
    have hγ_le (j : Fin t) : γ j ≤ g j := fun w ↦ by
      rw [closedNeighborSet_indicator_eq_ite]
      split_ifs with hw <;> [exact hv_of j w hw; exact Nat.zero_le _]
    have hz_in : ∃ j : Fin t, z ∈ G.closedNeighborSet (v_of j) := by
      by_contra! hno
      apply hnot
      rw [← MvPolynomial.mem_monomialUpperSet_iff, hmon.mem_monomialUpperSet_pow_iff]
      refine ⟨γ, hγ_mem, fun w ↦ ?_⟩
      have hw_sum : (∑ j, γ j) w ≤ (∑ j, g j) w := by
        rw [Finset.sum_apply', Finset.sum_apply']
        exact Finset.sum_le_sum fun j _ ↦ hγ_le j w
      have hle_w := hw_sum.trans (hgle w)
      by_cases hwz : w = z
      · subst hwz
        have hzero : (∑ j, γ j) w = 0 := by
          rw [Finset.sum_apply']
          exact Finset.sum_eq_zero fun j _ ↦ by
            rw [closedNeighborSet_indicator_eq_ite, ite_eq_right (hno j)]
        rw [hzero]; exact Nat.zero_le _
      · rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hwz), zero_add] at hle_w
        exact hle_w
    obtain ⟨j₀, hj₀⟩ := hz_in
    refine ⟨v_of j₀, hj₀, fun w hw hne ↦ ?_⟩
    have h1 : 1 ≤ γ j₀ w := by rw [closedNeighborSet_indicator_eq_ite, ite_eq_left hw]
    have h2 : γ j₀ w ≤ (∑ j, g j) w := by
      have h4 : g j₀ w ≤ (∑ j, g j) w := by
        rw [Finset.sum_apply']
        exact Finset.single_le_sum (f := fun i ↦ g i w) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j₀)
      exact (hγ_le j₀ w).trans h4
    have h5 := h2.trans (hgle w)
    rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hne), zero_add] at h5
    exact Finsupp.mem_support_iff.mpr (by omega)
  obtain ⟨u₀, hu₀⟩ := hU_ne
  obtain ⟨w₀, _, hw₀_sub⟩ := hcover_step u₀
  have hW_ne : W.Nonempty := ⟨w₀, fun x hx ↦
    if hxu : x = u₀ then hxu ▸ hu₀ else hw₀_sub x hx hxu⟩
  have hstep1_eq : G.setClosedNeighborSet W = U := by
    ext x
    rw [G.setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂]
    refine ⟨fun ⟨w, hwW, hxw⟩ ↦ hwW hxw, fun hxU ↦ ?_⟩
    obtain ⟨w, hxw, hw_sub⟩ := hcover_step x
    exact ⟨w, fun y hy ↦ if hyx : y = x then hyx ▸ hxU else hw_sub y hy hyx, hxw⟩
  have hstep2_eq : G.setClosedNeighborSet U = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro v
    rw [G.setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂]
    by_cases hvU : v ∈ U
    · exact ⟨v, hvU, G.self_mem_closedNeighborSet v⟩
    · obtain ⟨v₀, hv₀_mem, hv₀_sub⟩ := hcover_step v
      by_cases hv₀v : v₀ = v
      · have _ : Nontrivial V := ⟨⟨u₀, v, fun heq ↦ hvU (heq ▸ hu₀)⟩⟩
        obtain ⟨u, hu_adj⟩ := hG.preconnected.exists_adj_of_nontrivial v
        exact ⟨u, hv₀_sub u (hv₀v ▸ Or.inr hu_adj) (G.ne_of_adj hu_adj).symm, Or.inr hu_adj.symm⟩
      · exact ⟨v₀, hv₀_sub v₀ (G.self_mem_closedNeighborSet v₀) hv₀v, hv₀_mem⟩
  exact ⟨hW_ne, hstep1_eq, hstep2_eq⟩

/-- **Diameter bound from maximal homogeneous associated primes of `NI(G)^t`.** If `G` is a
finite connected simple graph, `t ≥ 2`, and `MvPolynomial.idealOfVars V k` is an associated
prime of `MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t`, then `G.diam ≤ 7 * t - 8`. -/
theorem diam_le_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal
    {V k : Type*} [Field k] [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {t : ℕ} (ht : 2 ≤ t)
    (hm : MvPolynomial.idealOfVars V k ∈
      associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t)) :
    G.diam ≤ 7 * t - 8 := by
  classical
  have hJ_sqf : MvPolynomial.IsSquarefreeMonomialIdeal (G.closedNeighborhoodIdeal k) :=
    G.isSquarefreeMonomialIdeal_closedNeighborhoodIdeal k
  obtain ⟨α, _, hcol⟩ :=
    (closedNeighborhood_idealOfVars_mem_associatedPrimes_pow_iff hJ_sqf t).mp hm
  obtain ⟨hnot, hX⟩ :=
    (SimpleGraph.colon_singleton_monomial_eq_idealOfVars_iff
      (hJ_sqf.isMonomialIdeal.pow t)).mp hcol
  let U : Set V := (α.support : Set V)
  let W : Set V := {w : V | G.closedNeighborSet w ⊆ U}
  obtain ⟨hW_ne, hNW, hNU⟩ := setClosedNeighborSet_good_steps k hG ht hnot hX
  let H : SimpleGraph W :=
    { Adj := fun u v ↦ u ≠ v ∧ G.dist u.1 v.1 ≤ 2
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, SimpleGraph.dist_comm.symm ▸ h.2⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let ι := H.ConnectedComponent
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Fintype ι := Fintype.ofFinite ι
  let a : ι → ℕ := fun C ↦ C.toSimpleGraph.diam
  let V_cov : ι → Set V := fun C ↦
    G.setClosedNeighborSet (G.setClosedNeighborSet (Subtype.val '' C.supp))
  have hcov : ∀ v : V, ∃ C : ι, v ∈ V_cov C := fun v ↦ by
    have hv_NU : v ∈ G.setClosedNeighborSet U := hNU.symm ▸ Set.mem_univ v
    rw [G.setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂] at hv_NU
    obtain ⟨u, huU, hvu⟩ := hv_NU
    have hu_NW : u ∈ G.setClosedNeighborSet W := hNW.symm ▸ huU
    rw [G.setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂] at hu_NW
    obtain ⟨w, hwW, huw⟩ := hu_NW
    refine ⟨H.connectedComponentMk ⟨w, hwW⟩, ?_⟩
    dsimp only [V_cov]
    rw [G.setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂]
    refine ⟨u, ?_, hvu⟩
    rw [G.setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂]
    exact ⟨w, ⟨⟨w, hwW⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩, huw⟩
  have hdist_comp (C : ι) :
      ∀ x ∈ (Subtype.val '' C.supp : Set V), ∀ y ∈ (Subtype.val '' C.supp : Set V),
        G.dist x y ≤ 2 * a C := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hC_conn : C.toSimpleGraph.Connected := C.connected_toSimpleGraph
    have _ : Nonempty C := hC_conn.nonempty
    obtain ⟨p, hp⟩ := (hC_conn ⟨x, hx⟩ ⟨y, hy⟩).exists_walk_length_eq_dist
    have hwalk_le : ∀ {u v : C} (q : C.toSimpleGraph.Walk u v),
        G.dist u.1.1 v.1.1 ≤ 2 * q.length := by
      intro u v q
      induction q with
      | nil => simp
      | @cons u w v hadj rest ih =>
        have hstep : G.dist u.1.1 w.1.1 ≤ 2 := ((C.toSimpleGraph_adj u.2 w.2).mp hadj).2
        have htri : G.dist u.1.1 v.1.1 ≤ G.dist u.1.1 w.1.1 + G.dist w.1.1 v.1.1 := hG.dist_triangle
        simp only [Walk.length_cons]; omega
    have hdiam_le : C.toSimpleGraph.dist ⟨x, hx⟩ ⟨y, hy⟩ ≤ a C :=
      SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hC_conn)
    have hle : G.dist x.1 y.1 ≤ 2 * p.length := hwalk_le p
    rw [hp] at hle; omega
  have hdiam_cov : G.diam ≤ (∑ C : ι, (2 * a C + 4)) + (Fintype.card ι - 1) :=
    diam_le_sum_add_of_cover hG V_cov hcov (fun C ↦ 2 * a C + 4)
      fun C x hx y hy ↦ dist_mem_setClosedNeighborSet_two_le hG (hdist_comp C) hx hy
  have hpick (C : ι) : ∃ fC : Fin (a C / 2 + 1) → C,
      ∀ m₁ m₂ : Fin (a C / 2 + 1), m₁ ≠ m₂ → 2 ≤ C.toSimpleGraph.dist (fC m₁) (fC m₂) := by
    have hC_conn := C.connected_toSimpleGraph
    have _ : Nonempty C := hC_conn.nonempty
    obtain ⟨u₀, v₀, huv₀⟩ := C.toSimpleGraph.exists_dist_eq_diam
    obtain ⟨p, hp⟩ := (hC_conn u₀ v₀).exists_walk_length_eq_dist
    have hplen : p.length = a C := hp.trans huv₀
    refine ⟨fun m ↦ p.getVert (2 * m.val), fun m₁ m₂ hne ↦ ?_⟩
    have hm1_le : 2 * m₁.val ≤ p.length := by have := m₁.isLt; omega
    have hm2_le : 2 * m₂.val ≤ p.length := by have := m₂.isLt; omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · rw [dist_getVert_eq_sub_of_length_eq_dist hp (by omega) hm2_le]; omega
    · rw [SimpleGraph.dist_comm, dist_getVert_eq_sub_of_length_eq_dist hp (by omega) hm1_le]; omega
  choose fC hfC using hpick
  let g : (Σ C : ι, Fin (a C / 2 + 1)) → W := fun ⟨C, m⟩ ↦ (fC C m).1
  have hg_dist {x y : Σ C : ι, Fin (a C / 2 + 1)} (hne : x ≠ y) :
      3 ≤ G.dist (g x).1 (g y).1 := by
    rcases x with ⟨C₁, m₁⟩; rcases y with ⟨C₂, m₂⟩
    have hnot_adj : g ⟨C₁, m₁⟩ ≠ g ⟨C₂, m₂⟩ ∧ ¬ H.Adj (g ⟨C₁, m₁⟩) (g ⟨C₂, m₂⟩) := by
      by_cases hC : C₁ = C₂
      · subst hC
        have h2 := hfC C₁ m₁ m₂ fun h ↦ hne (by subst h; rfl)
        have hne_sub : fC C₁ m₁ ≠ fC C₁ m₂ := fun heq ↦ by
          rw [heq, SimpleGraph.dist_self] at h2; omega
        refine ⟨fun heq ↦ hne_sub (Subtype.ext heq), fun hadjH ↦ ?_⟩
        have hadjC := (C₁.toSimpleGraph_adj (fC C₁ m₁).2 (fC C₁ m₂).2).mpr hadjH
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadjC] at h2; omega
      · have h1 : H.connectedComponentMk (g ⟨C₁, m₁⟩) = C₁ := (C₁.mem_supp_iff _).mp (fC C₁ m₁).2
        have h2 : H.connectedComponentMk (g ⟨C₂, m₂⟩) = C₂ := (C₂.mem_supp_iff _).mp (fC C₂ m₂).2
        exact ⟨fun heq ↦ hC (h1.symm.trans ((congrArg H.connectedComponentMk heq).trans h2)),
          fun hadjH ↦ hC (h1.symm.trans ((ConnectedComponent.sound hadjH.reachable).trans h2))⟩
    by_contra! hle2
    exact hnot_adj.2 ⟨hnot_adj.1, by omega⟩
  have hsum_le_pred : ∑ C : ι, (a C / 2 + 1) ≤ t - 1 := by
    by_contra! hgt
    have hle_card : t ≤ Fintype.card (Σ C : ι, Fin (a C / 2 + 1)) := by
      simp only [Fintype.card_sigma, Fintype.card_fin]; omega
    let e := (Fintype.equivFin (Σ C : ι, Fin (a C / 2 + 1))).symm
    let idx : Fin t → (Σ C : ι, Fin (a C / 2 + 1)) := fun j ↦ e (Fin.castLE hle_card j)
    have hidx_inj : Function.Injective idx := e.injective.comp (Fin.castLE_injective hle_card)
    let γ : Fin t → V →₀ ℕ := fun j ↦
      (G.closedNeighborSet (g (idx j)).1).toFinite.toFinset.sum fun z ↦ Finsupp.single z 1
    have hγ_mem (j : Fin t) :
        γ j ∈ MvPolynomial.monomialUpperSet (G.closedNeighborhoodIdeal k) := by
      rw [MvPolynomial.mem_monomialUpperSet_iff, ← MvPolynomial.squarefreeMonomial_eq_monomial]
      exact G.squarefreeMonomial_closedNeighborSet_mem_closedNeighborhoodIdeal k (g (idx j)).1
    have hsum_le_α : ∑ j : Fin t, γ j ≤ α := fun w ↦ by
      rw [Finset.sum_apply']
      by_cases hex : ∃ j : Fin t, w ∈ G.closedNeighborSet (g (idx j)).1
      · obtain ⟨j₀, hj₀⟩ := hex
        have hsingle : ∑ j : Fin t, γ j w = 1 := by
          rw [Finset.sum_eq_single j₀]
          · rw [closedNeighborSet_indicator_eq_ite, ite_eq_left hj₀]
          · intro j _ hjne
            rw [closedNeighborSet_indicator_eq_ite, ite_eq_right]
            intro hj
            exact Set.disjoint_left.mp (disjoint_closedNeighborSet_of_three_le_dist hG
              (hg_dist (fun heq ↦ hjne (hidx_inj heq)))) hj hj₀
          · intro hnot_mem; exact False.elim (hnot_mem (Finset.mem_univ j₀))
        have hwα := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ((g (idx j₀)).2 hj₀))
        omega
      · push Not at hex
        have hzero : ∑ j : Fin t, γ j w = 0 := Finset.sum_eq_zero fun j _ ↦ by
          rw [closedNeighborSet_indicator_eq_ite, ite_eq_right (hex j)]
        rw [hzero]; exact Nat.zero_le _
    apply hnot
    rw [← MvPolynomial.mem_monomialUpperSet_iff,
      hJ_sqf.isMonomialIdeal.mem_monomialUpperSet_pow_iff]
    exact ⟨γ, hγ_mem, hsum_le_α⟩
  have hr_ge : 1 ≤ Fintype.card ι :=
    let ⟨w₀, hw₀⟩ := hW_ne; Fintype.card_pos_iff.mpr ⟨H.connectedComponentMk ⟨w₀, hw₀⟩⟩
  have hr_le : Fintype.card ι ≤ ∑ C : ι, (a C / 2 + 1) := by
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
      Finset.sum_le_sum fun (C : ι) (_ : C ∈ Finset.univ) ↦ (by omega : 1 ≤ a C / 2 + 1)
  have hsum_diam : ∑ C : ι, (2 * a C + 4) ≤ 4 * (∑ C : ι, (a C / 2 + 1)) + 2 * Fintype.card ι := by
    refine (Finset.sum_le_sum fun (C : ι) (_ : C ∈ Finset.univ) ↦
      (by omega : 2 * a C + 4 ≤ 4 * (a C / 2 + 1) + 2)).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm (Fintype.card ι) 2]
  omega

/-- **Main diameter bound and sharpness**: for any field `k`, `t ≥ 2`, and finite connected simple
graph `G` such that `MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t`, one has `G.diam ≤ 7 * t - 8`, and this
bound is attained by a finite connected simple graph. -/
theorem diam_le_and_sharp_of_closedNeighborhoodIdeal
    {V k : Type*} [Field k] [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {t : ℕ} (ht : 2 ≤ t)
    (hm : MvPolynomial.idealOfVars V k ∈
      associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t)) :
    G.diam ≤ 7 * t - 8 ∧
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
        H.Connected ∧
          MvPolynomial.idealOfVars (Fin n) k ∈
            associatedPrimes (MvPolynomial (Fin n) k)
              (MvPolynomial (Fin n) k ⧸ H.closedNeighborhoodIdeal k ^ t) ∧
          H.diam = 7 * t - 8 := by
  refine ⟨diam_le_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal hG ht hm, ?_⟩
  let m := t - 1
  have hm1 : 1 ≤ m := by omega
  have hm_succ : m + 1 = t := by omega
  obtain ⟨hdiam, hassoc⟩ :=
    idealOfVars_mem_associatedPrimes_extremeGraph_closedNeighborhoodIdeal k hm1
  rw [hm_succ] at hassoc
  let e : Fin m × Fin 12 ≃ Fin (m * 12) := finProdFinEquiv
  let φ : extremeGraph m ≃g (extremeGraph m).map e.toEmbedding :=
    SimpleGraph.Iso.map e (extremeGraph m)
  refine ⟨m * 12, (extremeGraph m).map e.toEmbedding, ?_, ?_, ?_⟩
  · exact φ.connected_iff.mp (extremeGraph_connected hm1)
  · exact (φ.isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_pow_iff k t).mp hassoc
  · have hediam : ((extremeGraph m).map e.toEmbedding).ediam = (extremeGraph m).ediam := by
      refine le_antisymm ?_ ?_
      · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
        rw [← φ.apply_symm_apply u, ← φ.apply_symm_apply v, φ.edist_eq]
        exact SimpleGraph.edist_le_ediam
      · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
        rw [← φ.edist_eq u v]
        exact SimpleGraph.edist_le_ediam
    have hdiam_eq : ((extremeGraph m).map e.toEmbedding).diam = (extremeGraph m).diam :=
      congrArg ENat.toNat hediam
    rw [hdiam_eq, hdiam]
    omega

universe u_v u_k in
/-- **Main diameter bound and sharpness (Theorem 1.2)**: for every field `k` and integer `t ≥ 2`,
every finite connected simple graph `G` with `MvPolynomial.idealOfVars V k` an associated
prime of `MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t` satisfies `G.diam ≤ 7 * t - 8`,
and this bound is unconditionally sharp (attained by `extremeGraph (t - 1)` and on
`Fin ((t - 1) * 12)`). -/
theorem closedNeighborhoodIdeal_diam_le_and_sharp
    (k : Type u_k) [Field k] {t : ℕ} (ht : 2 ≤ t) :
    (∀ {V : Type u_v} [Finite V] {G : SimpleGraph V}, G.Connected →
      MvPolynomial.idealOfVars V k ∈
        associatedPrimes (MvPolynomial V k)
          (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t) →
      G.diam ≤ 7 * t - 8) ∧
    (extremeGraph (t - 1)).Connected ∧
    MvPolynomial.idealOfVars (Fin (t - 1) × Fin 12) k ∈
      associatedPrimes (MvPolynomial (Fin (t - 1) × Fin 12) k)
        (MvPolynomial (Fin (t - 1) × Fin 12) k ⧸
          (extremeGraph (t - 1)).closedNeighborhoodIdeal k ^ t) ∧
    (extremeGraph (t - 1)).diam = 7 * t - 8 ∧
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      H.Connected ∧
        MvPolynomial.idealOfVars (Fin n) k ∈
          associatedPrimes (MvPolynomial (Fin n) k)
            (MvPolynomial (Fin n) k ⧸ H.closedNeighborhoodIdeal k ^ t) ∧
        H.diam = 7 * t - 8 := by
  let m := t - 1
  have hm1 : 1 ≤ m := by omega
  have hm_succ : m + 1 = t := by omega
  obtain ⟨hdiam, hassoc⟩ :=
    idealOfVars_mem_associatedPrimes_extremeGraph_closedNeighborhoodIdeal k hm1
  rw [hm_succ] at hassoc
  have hconn := extremeGraph_connected hm1
  refine ⟨fun hG hm ↦ diam_le_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal hG ht hm,
    hconn, hassoc, ?_, (diam_le_and_sharp_of_closedNeighborhoodIdeal hconn ht hassoc).2⟩
  dsimp only [m] at hdiam
  omega

/-- Concrete non-vacuity sanity check over `ℚ`: `extremeUnitGraph` is connected, has diameter `6`,
and has `MvPolynomial.idealOfVars (Fin 12) ℚ` in
`associatedPrimes _ (_ ⧸ extremeUnitGraph.closedNeighborhoodIdeal ℚ ^ 2)`. -/
theorem extremeUnitGraph_associatedPrimes_witness :
    extremeUnitGraph.Connected ∧ extremeUnitGraph.diam = 6 ∧
      MvPolynomial.idealOfVars (Fin 12) ℚ ∈
        associatedPrimes (MvPolynomial (Fin 12) ℚ)
          (MvPolynomial (Fin 12) ℚ ⧸ extremeUnitGraph.closedNeighborhoodIdeal ℚ ^ 2) := by
  refine ⟨extremeUnitGraph_connected, extremeUnitGraph_diam, ?_⟩
  have h1 := (idealOfVars_mem_associatedPrimes_extremeGraph_closedNeighborhoodIdeal ℚ
    (t := 1) le_rfl).2
  let e : Fin 1 × Fin 12 ≃ Fin 12 :=
    { toFun := Prod.snd
      invFun := fun c ↦ (0, c)
      left_inv := fun ⟨i, c⟩ ↦ by fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  let φ : extremeGraph 1 ≃g extremeUnitGraph :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        rw [extremeGraph_adj_iff]
        have hu1 : u.1 = 0 := Fin.eq_zero u.1
        have hv1 : v.1 = 0 := Fin.eq_zero v.1
        simp [e, hu1, hv1] }
  exact (φ.isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_pow_iff ℚ 2).mp h1

/-- If `G` is a finite graph on a nonempty vertex type `V` with no isolated vertices, then
`MvPolynomial.idealOfVars V k` is not an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k`. -/
theorem notMem_associatedPrimes_closedNeighborhoodIdeal_of_no_isolated
    {V : Type*} (k : Type*) [Field k] [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    MvPolynomial.idealOfVars V k ∉
      associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k) := by
  classical
  intro hm
  rw [← pow_one (G.closedNeighborhoodIdeal k)] at hm
  obtain ⟨α, hlt, hcol⟩ := (closedNeighborhood_idealOfVars_mem_associatedPrimes_pow_iff
    (G.isSquarefreeMonomialIdeal_closedNeighborhoodIdeal k) 1).mp hm
  have hα0 : α = 0 := Finsupp.ext fun v ↦ by
    simp only [Finsupp.coe_zero, Pi.zero_apply]; have := hlt v; omega
  rw [hα0, pow_one] at hcol
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hv₀ : MvPolynomial.X v₀ ∈ G.closedNeighborhoodIdeal k := by
    have hmem : MvPolynomial.X v₀ ∈ (G.closedNeighborhoodIdeal k).colon
        ({MvPolynomial.monomial (0 : V →₀ ℕ) (1 : k)} : Set (MvPolynomial V k)) :=
      hcol ▸ Ideal.subset_span ⟨v₀, rfl⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hmem
    simpa using hmem
  rw [MvPolynomial.X, ← MvPolynomial.mem_monomialUpperSet_iff,
    mem_monomialUpperSet_closedNeighborhoodIdeal_iff] at hv₀
  obtain ⟨u, hu⟩ := hv₀
  have hu_eq : u = v₀ := by
    have h1 := hu u (G.self_mem_closedNeighborSet u)
    by_contra hne; rw [Finsupp.single_apply, ite_eq_right (Ne.symm hne)] at h1; omega
  obtain ⟨w, hw⟩ := hnoiso v₀
  have h1 := hu w (hu_eq ▸ Or.inr hw)
  rw [Finsupp.single_apply, ite_eq_right (Ne.symm (G.ne_of_adj hw).symm)] at h1
  omega

/-- For every `t ≥ 1` and field `k`, `MvPolynomial.idealOfVars (Fin t × Fin 12) k` is not an
associated prime of `MvPolynomial _ k ⧸ (extremeGraph t).closedNeighborhoodIdeal k ^ t`. -/
theorem idealOfVars_notMem_associatedPrimes_extremeGraph_closedNeighborhoodIdeal_pow
    (k : Type*) [Field k] {t : ℕ} (ht : 1 ≤ t) :
    MvPolynomial.idealOfVars (Fin t × Fin 12) k ∉
      associatedPrimes (MvPolynomial (Fin t × Fin 12) k)
        (MvPolynomial (Fin t × Fin 12) k ⧸
          (extremeGraph t).closedNeighborhoodIdeal k ^ t) := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [pow_one]
    have _ : Nonempty (Fin 1 × Fin 12) := ⟨(0, 0)⟩
    have _ : Nontrivial (Fin 1 × Fin 12) := ⟨⟨(0, 0), (0, 1), by decide⟩⟩
    exact notMem_associatedPrimes_closedNeighborhoodIdeal_of_no_isolated k
      (extremeGraph_connected ht).preconnected.exists_adj_of_nontrivial
  · intro hm
    have hle := diam_le_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal
      (extremeGraph_connected ht) ht2 hm
    rw [extremeGraph_diam ht] at hle
    omega

/-- For every `t ≥ 1` and field `k`, the associated-primes stability index of
`(extremeGraph t).closedNeighborhoodIdeal k` is at least `t + 1` (witnessing arbitrarily large
stability indices for closed neighborhood ideals). -/
theorem succ_le_assocPrimesStabilityIndex_closedNeighborhoodIdeal_extremeGraph
    (k : Type*) [Field k] {t : ℕ} (ht : 1 ≤ t) :
    t + 1 ≤ ((extremeGraph t).closedNeighborhoodIdeal k).assocPrimesStabilityIndex := by
  refine Ideal.succ_le_assocPrimesStabilityIndex_of_associatedPrimes_pow_ne
    (Nat.le_succ t) ?_
  intro heq
  have hmem := (idealOfVars_mem_associatedPrimes_extremeGraph_closedNeighborhoodIdeal k ht).2
  rw [← heq] at hmem
  exact idealOfVars_notMem_associatedPrimes_extremeGraph_closedNeighborhoodIdeal_pow k ht hmem

/-- For every `t ≥ 1` and field `k`, the associated-primes stability index of
`(extremeGraph t).closedNeighborhoodIdeal k` is at least `t`. -/
theorem le_assocPrimesStabilityIndex_closedNeighborhoodIdeal_extremeGraph
    (k : Type*) [Field k] {t : ℕ} (ht : 1 ≤ t) :
    t ≤ ((extremeGraph t).closedNeighborhoodIdeal k).assocPrimesStabilityIndex :=
  (Nat.le_succ t).trans
    (succ_le_assocPrimesStabilityIndex_closedNeighborhoodIdeal_extremeGraph k ht)

/-- For every field `k` and every natural number `N`, there exists a finite connected simple graph
on `Fin n` whose closed neighborhood ideal over `k` has associated-primes stability index at least
`N`. -/
theorem exists_le_assocPrimesStabilityIndex_closedNeighborhoodIdeal
    (k : Type*) [Field k] (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected ∧ N ≤ (G.closedNeighborhoodIdeal k).assocPrimesStabilityIndex := by
  let t := max N 1
  have ht : 1 ≤ t := le_max_right N 1
  let e : Fin t × Fin 12 ≃ Fin (t * 12) := finProdFinEquiv
  let φ : extremeGraph t ≃g (extremeGraph t).map e.toEmbedding :=
    SimpleGraph.Iso.map e (extremeGraph t)
  refine ⟨t * 12, (extremeGraph t).map e.toEmbedding,
    φ.connected_iff.mp (extremeGraph_connected ht), ?_⟩
  have hnot :
      MvPolynomial.idealOfVars (Fin (t * 12)) k ∉
        associatedPrimes (MvPolynomial (Fin (t * 12)) k)
          (MvPolynomial (Fin (t * 12)) k ⧸
            ((extremeGraph t).map e.toEmbedding).closedNeighborhoodIdeal k ^ t) :=
    (φ.isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_pow_iff k t).not.mp
      (idealOfVars_notMem_associatedPrimes_extremeGraph_closedNeighborhoodIdeal_pow k ht)
  have hmem :
      MvPolynomial.idealOfVars (Fin (t * 12)) k ∈
        associatedPrimes (MvPolynomial (Fin (t * 12)) k)
          (MvPolynomial (Fin (t * 12)) k ⧸
            ((extremeGraph t).map e.toEmbedding).closedNeighborhoodIdeal k ^ (t + 1)) :=
    (φ.isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_pow_iff k (t + 1)).mp
      (idealOfVars_mem_associatedPrimes_extremeGraph_closedNeighborhoodIdeal k ht).2
  have hne :
      associatedPrimes (MvPolynomial (Fin (t * 12)) k)
          (MvPolynomial (Fin (t * 12)) k ⧸
            ((extremeGraph t).map e.toEmbedding).closedNeighborhoodIdeal k ^ t) ≠
        associatedPrimes (MvPolynomial (Fin (t * 12)) k)
          (MvPolynomial (Fin (t * 12)) k ⧸
            ((extremeGraph t).map e.toEmbedding).closedNeighborhoodIdeal k ^ (t + 1)) :=
    fun heq ↦ hnot (heq ▸ hmem)
  have hstab :=
    Ideal.succ_le_assocPrimesStabilityIndex_of_associatedPrimes_pow_ne (Nat.le_succ t) hne
  exact (le_max_left N 1).trans ((Nat.le_succ t).trans hstab)

end MainTheorem

end Papers.arxiv_2604_23428
