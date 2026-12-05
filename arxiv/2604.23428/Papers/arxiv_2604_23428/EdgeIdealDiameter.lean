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

public import Papers.arxiv_2604_23428.Defs
public import Papers.arxiv_2604_23428.ExtremalGraphs
public import Papers.arxiv_2604_23428.EdgeIdealCloneMatching
public import Papers.arxiv_2604_23428.EdgeIdealGallaiEdmonds
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic

import PaperLib.Combinatorics.VertexSpan.Metric
import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Edge Ideal Associated Primes and Diameter Bounds (`arXiv:2604.23428`)

Proves the sharp diameter bound `G.diam ≤ 4 * t - 5` for a finite connected simple graph `G`
whose homogeneous maximal ideal is an associated prime of `S / I(G)^t` (`t ≥ 2`), together
with the `edgeIdealExtremeGraph (t - 1)` sharpness family (*Associated primes of powers of
closed neighborhood ideals and diameters of graphs*, `arXiv:2604.23428`, Ha Thi Thu Hien and
Thanh Vu). Every ingredient is proved under standard Lean axioms via the clone-graph reduction in
`Papers.arxiv_2604_23428.EdgeIdealCloneMatching` and
`Papers.arxiv_2604_23428.EdgeIdealGallaiEdmonds` (`asspowersneighborhoodideals.tex`).

## Main declarations

Inside `namespace Papers.arxiv_2604_23428`:

- `non_bipartite_diam_le_card_sub_two`
- `diam_le_of_idealOfVars_mem_associatedPrimes_edgeIdeal`
- `idealOfVars_mem_associatedPrimes_edgeIdealExtremeGraph`
- `diam_le_and_sharp_of_edgeIdeal`
- `edgeIdealExtremeUnitGraph_associatedPrimes_witness`

## Source correspondence

- `asspowersneighborhoodideals.tex` (`arXiv:2604.23428`), Section 2 (Theorem 2.7 at L543--567
  and cited background from Hien–Lam–Trung and Lam–Trung).

## Formalization notes

In the proof of Theorem 2.7 (`asspowersneighborhoodideals.tex`, L552 and L554), line 552 states
`diam(V_i) ≤ diam(U_i) + 1` (using `diam(U_i) + 2` in line 557) and line 554 states
`dist_G(V_i, V_j) ≤ s - 1`; here `diam_le_of_idealOfVars_mem_associatedPrimes_edgeIdeal` uses
the sharp `+ 2` bound `dist_mem_setClosedNeighborSet_le` and the component-covering bound
`diam_le_sum_add_of_cover`. See `Papers/arxiv_2604_23428/README.md`.
-/

public section

namespace Papers.arxiv_2604_23428

open SimpleGraph

/-! ### 3. Non-Bipartite Diameter Bound and Upper Bound for Edge Ideals -/

private lemma finsupp_sum_apply' {V ι : Type*} (f : ι → V →₀ ℕ) (S : Finset ι) (u : V) :
    (∑ x ∈ S, f x) u = ∑ x ∈ S, f x u := map_sum (Finsupp.applyAddHom u) f S

private lemma X_mul_monomial_eq {V k : Type*} [CommSemiring k] (u : V) (α : V →₀ ℕ) :
    MvPolynomial.X u * MvPolynomial.monomial α (1 : k) =
      MvPolynomial.monomial (Finsupp.single u 1 + α) (1 : k) := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

private lemma single_pair_sum_le {V ι : Type*} {e : ι → V × V} {j : ι} {S : Finset ι}
    (hj : j ∈ S) {α : V →₀ ℕ}
    (hle : ∑ i ∈ S, (Finsupp.single (e i).1 1 + Finsupp.single (e i).2 1) ≤ α) :
    Finsupp.single (e j).1 1 + Finsupp.single (e j).2 1 ≤ α :=
  (Finset.single_le_sum (f := fun i ↦ Finsupp.single (e i).1 1 + Finsupp.single (e i).2 1)
    (fun _ _ ↦ zero_le) hj).trans hle

private lemma walk_dist_getVert_le {V' : Type*} {K : SimpleGraph V'} (hconn : K.Connected)
    {a b : V'} (q : K.Walk a b) (k : ℕ) (hk : k ≤ q.length) :
    K.dist a (q.getVert k) ≤ k ∧ K.dist (q.getVert k) b ≤ q.length - k := by
  induction q generalizing k with
  | nil => obtain rfl : k = 0 := Nat.le_zero.mp hk; simp
  | @cons x y z hadj q' ih => cases k with
    | zero => exact ⟨by simp [SimpleGraph.dist_self], SimpleGraph.dist_le (Walk.cons hadj q')⟩
    | succ k' =>
      simp only [Walk.length_cons] at hk ⊢; obtain ⟨h1, h2⟩ := ih k' (by omega)
      rw [Walk.getVert_cons_succ]; have hxy : K.dist x y = 1 := dist_eq_one_iff_adj.mpr hadj
      have := hconn.dist_triangle (u := x) (v := y) (w := q'.getVert k'); omega

/-- Any finite connected non-bipartite simple graph on `N` vertices satisfies `3 ≤ N` and
has diameter at most `N - 2`. -/
theorem non_bipartite_diam_le_card_sub_two {V' : Type*} [Fintype V'] {K : SimpleGraph V'}
    (hconn : K.Connected) (hnb : ¬ K.IsBipartite) :
    3 ≤ Fintype.card V' ∧ K.diam ≤ Fintype.card V' - 2 := by
  classical
  have h3 : 3 ≤ Fintype.card V' := by
    by_contra! hlt; have hle : Fintype.card V' ≤ 2 := (by omega); let e := Fintype.equivFin V'
    exact hnb ⟨Coloring.mk (fun v ↦ Fin.castLE hle (e v)) fun {x y} hxy heq ↦
      K.ne_of_adj hxy (e.injective (Fin.ext (by simpa using congrArg Fin.val heq)))⟩
  refine ⟨h3, ?_⟩; have _ : Nonempty V' := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, v, huv⟩ := K.exists_dist_eq_diam
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist u v
  have hdiam_le : K.diam ≤ Fintype.card V' - 1 := by
    rw [← huv, ← hp_len]; have := p.length_support; have := Finset.card_le_univ p.support.toFinset
    rw [List.toFinset_card_of_nodup hp_path.support_nodup] at this; omega
  by_contra! hgt
  have hmem_supp : ∀ w : V', w ∈ p.support := fun w ↦ List.mem_toFinset.mp
    ((Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hp_path.support_nodup,
      p.length_support, hp_len, huv]; omega)) ▸ Finset.mem_univ w)
  let idx (w : V') : ℕ := p.support.idxOf w
  have hidx_le : ∀ w : V', idx w ≤ p.length := fun w ↦ by
    have := List.idxOf_lt_length_of_mem (hmem_supp w); rw [p.length_support] at this
    dsimp [idx]; omega
  have hidx_vert : ∀ w : V', p.getVert (idx w) = w :=
    fun w ↦ Walk.getVert_support_idxOf p (hmem_supp w)
  refine hnb ⟨Coloring.mk (fun w ↦ ⟨idx w % 2, Nat.mod_lt _ (by decide)⟩) fun {x y} hxy heq ↦ ?_⟩
  have hmod : idx x % 2 = idx y % 2 := congrArg Fin.val heq
  have hne_idx : idx x ≠ idx y := fun h ↦
    K.ne_of_adj hxy (by rw [← hidx_vert x, h, hidx_vert y])
  have hstep : ∀ {a b : V'}, K.Adj a b → idx a ≤ idx b → idx b ≤ idx a + 1 := fun {a b} hab _ ↦ by
    have ha1 := hidx_vert a ▸ (walk_dist_getVert_le hconn p (idx a) (hidx_le a)).1
    have hb2 := hidx_vert b ▸ (walk_dist_getVert_le hconn p (idx b) (hidx_le b)).2
    have hdist_ab : K.dist a b = 1 := dist_eq_one_iff_adj.mpr hab
    have := hconn.dist_triangle (u := u) (v := a) (w := v)
    have := hconn.dist_triangle (u := a) (v := b) (w := v); have := hidx_le b; omega
  rcases le_total (idx x) (idx y) with hle | hle <;>
    have := hstep (by first | exact hxy | exact hxy.symm) hle <;> omega

/-- If `G` is a finite connected simple graph, `t ≥ 2`, and the homogeneous maximal ideal
`MvPolynomial.idealOfVars V k` is an associated prime of `MvPolynomial V k ⧸ G.edgeIdeal k ^ t`,
then `G.diam ≤ 4 * t - 5`. -/
theorem diam_le_of_idealOfVars_mem_associatedPrimes_edgeIdeal {V k : Type*} [Field k] [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {t : ℕ} (ht : 2 ≤ t)
    (hass : MvPolynomial.idealOfVars V k ∈
      associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ G.edgeIdeal k ^ t)) :
    G.diam ≤ 4 * t - 5 := by
  classical
  have hsq := edgeIdeal_isSquarefreeMonomialIdeal (R := k) G
  rw [← MvPolynomial.coordVarIdeal_univ k (ι := V), hsq.isAssociatedPrime_coordVarIdeal_pow_iff t
    Set.univ, MvPolynomial.coordVarIdeal_univ] at hass
  obtain ⟨α, _, hcol⟩ := hass
  have hnot : MvPolynomial.monomial α (1 : k) ∉ G.edgeIdeal k ^ t := fun hmem ↦
    (Ideal.ne_top_iff_one _).mp (MvPolynomial.isPrime_idealOfVars V k).ne_top
      (hcol ▸ Submodule.mem_colon_singleton.mpr (by simpa using hmem))
  have hcolon : ∀ v : V, MvPolynomial.X v * MvPolynomial.monomial α (1 : k) ∈ G.edgeIdeal k ^ t :=
    fun v ↦ Submodule.mem_colon_singleton.mp (hcol ▸ by
      rw [← MvPolynomial.coordVarIdeal_univ, MvPolynomial.coordVarIdeal_def]
      exact Ideal.subset_span ⟨v, Set.mem_univ v, rfl⟩)
  have hdom := edgeIdeal_colon_setClosedNeighborSet_eq_univ hnot hcolon
  let G_U := G.induce (α.support : Set V); let ι := G_U.ConnectedComponent
  have : Fintype ι := Fintype.ofFinite ι
  let B : ι → Set V := fun i ↦ G.setClosedNeighborSet (Subtype.val '' i.supp)
  have hB_cov : ∀ v : V, ∃ i : ι, v ∈ B i := fun v ↦ by
    rcases (G.mem_setClosedNeighborSet _ v).mp (hdom ▸ Set.mem_univ v) with hvU | ⟨u, huU, huv⟩
    exacts [⟨G_U.connectedComponentMk ⟨v, hvU⟩, (G.mem_setClosedNeighborSet _ v).mpr
      (Or.inl ⟨⟨v, hvU⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩)⟩,
      ⟨G_U.connectedComponentMk ⟨u, huU⟩, (G.mem_setClosedNeighborSet _ v).mpr
        (Or.inr ⟨u, ⟨⟨u, huU⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩, huv⟩)⟩]
  have hD : ∀ i : ι, ∀ x ∈ B i, ∀ y ∈ B i, G.dist x y ≤ Nat.card i := fun i x hx y hy ↦ by
    have : Fintype i := Fintype.ofFinite i
    have hconn_i := i.connected_toSimpleGraph; have _ : Nonempty i := hconn_i.nonempty
    obtain ⟨h3_i, hdiam⟩ := non_bipartite_diam_le_card_sub_two hconn_i
      (not_isBipartite_component_of_edgeIdeal_colon hnot hcolon i)
    have hcard_eq : Fintype.card i = Nat.card i := (Nat.card_eq_fintype_card).symm
    have hU_dist : ∀ a ∈ Subtype.val '' i.supp, ∀ b ∈ Subtype.val '' i.supp,
        G.dist a b ≤ Nat.card i - 2 := by
      rintro a ⟨⟨a', haU⟩, ha_supp, rfl⟩ b ⟨⟨b', hbU⟩, hb_supp, rfl⟩
      let hom : i.toSimpleGraph →g G := ⟨fun z ↦ z.1.1, fun h ↦ h⟩
      exact (hom.dist_le (hconn_i ⟨⟨a', haU⟩, ha_supp⟩ ⟨⟨b', hbU⟩, hb_supp⟩)).trans
        ((SimpleGraph.dist_le_diam (connected_iff_ediam_ne_top.mp hconn_i)).trans
          (hcard_eq ▸ hdiam))
    have hbound := dist_mem_setClosedNeighborSet_le hG hU_dist hx hy; omega
  have hdiam_cov := diam_le_sum_add_of_cover hG B hB_cov (fun i ↦ Nat.card i) hD
  obtain ⟨hsum, hcard⟩ : (∑ i : ι, Nat.card i) ≤ 3 * (t - 1) ∧ Fintype.card ι ≤ t - 1 :=
    sum_card_components_le_of_edgeIdeal_colon hnot hcolon
  omega

/-! ### 4. Sharpness Construction and Concrete Witness -/

private lemma finsupp_sum_single_one_apply {ι : Type*} [DecidableEq ι] (U : Finset ι) (u : ι) :
    (∑ x ∈ U, Finsupp.single x (1 : ℕ)) u = if u ∈ U then 1 else 0 := by
  rw [finsupp_sum_apply']; simp [Finsupp.single_apply]

private lemma colon_singleton_monomial_le_idealOfVars {V k : Type*} [Field k]
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I) {α : V →₀ ℕ}
    (hnot : MvPolynomial.monomial α (1 : k) ∉ I) :
    I.colon ({MvPolynomial.monomial α (1 : k)} : Set (MvPolynomial V k)) ≤
      MvPolynomial.idealOfVars V k := fun f hf ↦ by
  rw [← MvPolynomial.coordVarIdeal_univ, MvPolynomial.mem_coordVarIdeal_iff]; intro β hβ
  have hβ_mem := (hI.isMonomialIdeal_colon_singleton_monomial α).mem_iff.mp hf β hβ
  by_contra! hzero
  have hβ0 : β = 0 := Finsupp.ext fun v ↦ by simpa using hzero v (Set.mem_univ v)
  exact hnot (by simpa [hβ0, Submodule.mem_colon_singleton] using hβ_mem)

private lemma endpoints_mem_of_sum_le_indicator {V : Type*} {n : ℕ} {U : Finset V}
    {e : Fin n → V × V} (hle : (∑ j : Fin n,
      (Finsupp.single (e j).1 1 + Finsupp.single (e j).2 1)) ≤ ∑ u ∈ U, Finsupp.single u 1)
    (j : Fin n) : (e j).1 ∈ U ∧ (e j).2 ∈ U := by
  classical
  have ht := single_pair_sum_le (Finset.mem_univ j) hle
  have go : ∀ {x : V}, 1 ≤ (Finsupp.single (e j).1 1 + Finsupp.single (e j).2 1 : V →₀ ℕ) x →
      x ∈ U := fun {x} h₂ ↦ by
    by_contra hx; have h₁ := h₂.trans (ht x); rw [finsupp_sum_single_one_apply] at h₁
    simp [hx] at h₁
  exact ⟨go (by simp), go (by simp)⟩

private lemma two_mul_card_le_card_of_sum_le_indicator {V : Type*}
    {n : ℕ} {U W : Finset V} {e : Fin n → V × V}
    (hle : (∑ j : Fin n, (Finsupp.single (e j).1 1 + Finsupp.single (e j).2 1)) ≤
      ∑ u ∈ U, Finsupp.single u 1)
    {s : Finset (Fin n)} (hjs : ∀ j ∈ s, (e j).1 ∈ W ∧ (e j).2 ∈ W) : 2 * s.card ≤ W.card := by
  classical
  let β : V →₀ ℕ := ∑ j : Fin n, (Finsupp.single (e j).1 1 + Finsupp.single (e j).2 1)
  have hsum_le : ∑ v ∈ W, β v ≤ W.card :=
    (Finset.sum_le_sum fun v _ ↦ show β v ≤ 1 from (hle v).trans (by
      rw [finsupp_sum_single_one_apply]; split_ifs <;> omega)).trans (by simp)
  have hsum_ge : 2 * s.card ≤ ∑ v ∈ W, β v := calc
    2 * s.card = ∑ _j ∈ s, (1 + 1) := by simp [mul_comm]
    _ = ∑ j ∈ s, ∑ v ∈ W, ((Finsupp.single (e j).1 (1 : ℕ) +
          Finsupp.single (e j).2 1 : V →₀ ℕ) v) := Finset.sum_congr rfl fun j hj ↦ by
        simp [Finset.sum_add_distrib, Finsupp.single_apply, (hjs j hj).1, (hjs j hj).2]
    _ = ∑ v ∈ W, ∑ j ∈ s, ((Finsupp.single (e j).1 (1 : ℕ) +
          Finsupp.single (e j).2 1 : V →₀ ℕ) v) := Finset.sum_comm
    _ ≤ ∑ v ∈ W, β v := Finset.sum_le_sum fun v _ ↦ by
        dsimp [β]; rw [finsupp_sum_apply']
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ s)
  omega

private lemma prod_triangle_edge_mem_edgeIdeal_pow {k : Type*} [Field k] {m : ℕ}
    (s : Finset (Fin m)) : MvPolynomial.monomial
      (∑ j ∈ s, (Finsupp.single (j, (1 : Fin 5)) 1 + Finsupp.single (j, (2 : Fin 5)) 1))
      (1 : k) ∈ (edgeIdealExtremeGraph m).edgeIdeal k ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    rw [Finset.card_insert_of_notMem hjs, Finset.sum_insert hjs, pow_succ', ← mul_one (1 : k),
      ← MvPolynomial.monomial_mul_monomial]
    exact Ideal.mul_mem_mul (single_pair_mem_edgeIdeal
      (Or.inl ⟨rfl, (by decide : edgeIdealExtremeUnitGraph.Adj 1 2)⟩)) ih

private lemma extremeUnit_cover (c : Fin 5) :
    ∃ a₁ b₁ a₂ b₂ : Fin 5, edgeIdealExtremeUnitGraph.Adj a₁ b₁ ∧
      edgeIdealExtremeUnitGraph.Adj a₂ b₂ ∧
      ∀ d : Fin 5, (if a₁ = d then 1 else 0) + (if b₁ = d then 1 else 0) +
        ((if a₂ = d then 1 else 0) + (if b₂ = d then 1 else 0)) ≤
        (if c = d then 1 else 0) + (if d ∈ ({1, 2, 3} : Finset (Fin 5)) then 1 else 0) := by
  fin_cases c
  exacts [⟨0, 1, 2, 3, by decide, by decide, fun d ↦ by fin_cases d <;> decide⟩,
    ⟨1, 2, 1, 3, by decide, by decide, fun d ↦ by fin_cases d <;> decide⟩,
    ⟨2, 1, 2, 3, by decide, by decide, fun d ↦ by fin_cases d <;> decide⟩,
    ⟨3, 1, 3, 2, by decide, by decide, fun d ↦ by fin_cases d <;> decide⟩,
    ⟨1, 2, 3, 4, by decide, by decide, fun d ↦ by fin_cases d <;> decide⟩]

/-- For every `m ≥ 1`, the homogeneous maximal ideal of `k[Fin m × Fin 5]` is an associated prime
of `k[Fin m × Fin 5] / I(edgeIdealExtremeGraph m)^(m + 1)`. -/
theorem idealOfVars_mem_associatedPrimes_edgeIdealExtremeGraph (k : Type*) [Field k]
    {m : ℕ} (hm : 1 ≤ m) :
    MvPolynomial.idealOfVars (Fin m × Fin 5) k ∈
      associatedPrimes (MvPolynomial (Fin m × Fin 5) k)
        (MvPolynomial (Fin m × Fin 5) k ⧸ (edgeIdealExtremeGraph m).edgeIdeal k ^ (m + 1)) := by
  classical
  let G := edgeIdealExtremeGraph m
  let U : Finset (Fin m × Fin 5) := Finset.univ ×ˢ ({1, 2, 3} : Finset (Fin 5))
  let α : (Fin m × Fin 5) →₀ ℕ := ∑ u ∈ U, Finsupp.single u 1
  have hα_app : ∀ u, α u = if u ∈ U then 1 else 0 := finsupp_sum_single_one_apply U
  have hnot : MvPolynomial.monomial α (1 : k) ∉ G.edgeIdeal k ^ (m + 1) := fun hmem ↦ by
    obtain ⟨e, hadj, hle⟩ := monomial_mem_edgeIdeal_pow_iff.mp hmem
    have h_in_U := endpoints_mem_of_sum_le_indicator hle
    have hsame_copy : ∀ j : Fin (m + 1), (e j).1.1 = (e j).2.1 := fun j ↦ by
      rcases (edgeIdealExtremeGraph_adj_iff m (e j).1 (e j).2).mp (hadj j) with
        ⟨h, _⟩ | ⟨_, h4, _⟩ | ⟨_, h4, _⟩
      · exact h
      · have := (Finset.mem_product.mp (h_in_U j).1).2; simp [h4] at this
      · have := (Finset.mem_product.mp (h_in_U j).2).2; simp [h4] at this
    obtain ⟨j₁, j₂, hj_ne, hj_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j : Fin (m + 1) ↦ (e j).1.1) (by simp)
    let W : Finset (Fin m × Fin 5) := {(e j₁).1.1} ×ˢ ({1, 2, 3} : Finset (Fin 5))
    have h4 := two_mul_card_le_card_of_sum_le_indicator hle (s := {j₁, j₂}) (W := W) fun j hj ↦ by
      have hjf : (e j).1.1 = (e j₁).1.1 := (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ rfl)
        (fun h ↦ (Finset.mem_singleton.mp h) ▸ hj_eq.symm)
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hjf, (Finset.mem_product.mp
        (h_in_U j).1).2⟩, Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr
        ((hsame_copy j).symm.trans hjf), (Finset.mem_product.mp (h_in_U j).2).2⟩⟩
    rw [Finset.card_pair hj_ne] at h4; have hW : W.card = 3 := (by simp [W]); omega
  have hcol : (G.edgeIdeal k ^ (m + 1)).colon ({MvPolynomial.monomial α (1 : k)} :
      Set (MvPolynomial (Fin m × Fin 5) k)) = MvPolynomial.coordVarIdeal k Set.univ := by
    refine le_antisymm ?_ ?_
    · rw [MvPolynomial.coordVarIdeal_univ]; exact colon_singleton_monomial_le_idealOfVars
        ((edgeIdeal_isSquarefreeMonomialIdeal G).isMonomialIdeal.pow (m + 1)) hnot
    · rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨⟨i, c⟩, -, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X_mul_monomial_eq]
      obtain ⟨a₁, b₁, a₂, b₂, h₁, h₂, hcov⟩ := extremeUnit_cover c
      let β_copy : (Fin m × Fin 5) →₀ ℕ := (Finsupp.single (i, a₁) 1 + Finsupp.single (i, b₁) 1) +
        (Finsupp.single (i, a₂) 1 + Finsupp.single (i, b₂) 1)
      let β_other : (Fin m × Fin 5) →₀ ℕ := ∑ j ∈ Finset.univ.erase i,
        (Finsupp.single (j, (1 : Fin 5)) 1 + Finsupp.single (j, (2 : Fin 5)) 1)
      have hprod_mem : MvPolynomial.monomial (β_copy + β_other) (1 : k) ∈
          G.edgeIdeal k ^ (m + 1) := by
        rw [show m + 1 = 2 + (m - 1) by omega, pow_add, ← mul_one (1 : k),
          ← MvPolynomial.monomial_mul_monomial]
        refine Ideal.mul_mem_mul ?_ ((show (Finset.univ.erase i : Finset (Fin m)).card =
          m - 1 by simp) ▸ prod_triangle_edge_mem_edgeIdeal_pow (Finset.univ.erase i))
        rw [← mul_one (1 : k), ← MvPolynomial.monomial_mul_monomial, pow_two]
        exact Ideal.mul_mem_mul (single_pair_mem_edgeIdeal (Or.inl ⟨rfl, h₁⟩))
          (single_pair_mem_edgeIdeal (Or.inl ⟨rfl, h₂⟩))
      refine MvPolynomial.monomial_one_mem_of_le (fun ⟨j, d⟩ ↦ ?_) hprod_mem
      have hne_fst : ∀ {a b : Fin m} {x y : Fin 5}, a ≠ b →
          (Finsupp.single (a, x) (1 : ℕ)) (b, y) = 0 := fun h ↦ by simp [Prod.mk.injEq, h]
      simp only [Finsupp.add_apply, hα_app, U, Finset.mem_product, Finset.mem_univ, true_and]
      by_cases hji : j = i
      · subst hji; dsimp only [β_other]
        rw [finsupp_sum_apply', Finset.sum_eq_zero (fun x hx ↦ by
          simp [hne_fst (Finset.mem_erase.mp hx).1]), add_zero]
        simpa only [β_copy, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq,
          true_and] using hcov d
      · dsimp only [β_copy, β_other]
        rw [finsupp_sum_apply', Finset.sum_eq_single j (fun x _ hxj ↦ by simp [hne_fst hxj])
          (fun h ↦ by simp [hji] at h), hne_fst (Ne.symm hji), zero_add]
        simp only [Finsupp.add_apply, hne_fst (Ne.symm hji), zero_add, Finsupp.single_apply,
          Prod.mk.injEq, true_and]
        fin_cases d <;> decide
  rw [← MvPolynomial.coordVarIdeal_univ k (ι := Fin m × Fin 5),
    (edgeIdeal_isSquarefreeMonomialIdeal G).isAssociatedPrime_coordVarIdeal_pow_iff (m + 1)
      Set.univ]
  exact ⟨α, fun u _ ↦ (by by_cases hu : u ∈ U <;> simp [hα_app, hu]; omega), hcol⟩

private lemma map_renameEquiv_idealOfVars {V W : Type*} (R : Type*) [CommSemiring R] (e : V ≃ W) :
    (MvPolynomial.idealOfVars V R).map (MvPolynomial.renameEquiv R e).toRingHom =
      MvPolynomial.idealOfVars W R := by
  rw [MvPolynomial.idealOfVars, MvPolynomial.idealOfVars, Ideal.map_span]
  congr 1; ext p; simp only [Set.mem_image, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨e v, by simp⟩
  · rintro ⟨w, rfl⟩
    exact ⟨MvPolynomial.X (e.symm w), ⟨e.symm w, rfl⟩, by simp⟩

private lemma iso_map_edgeIdeal {V W : Type*} (R : Type*) [CommSemiring R]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (G.edgeIdeal R).map (MvPolynomial.renameEquiv R e.toEquiv).toRingHom = H.edgeIdeal R := by
  rw [SimpleGraph.edgeIdeal_def, SimpleGraph.edgeIdeal_def, Ideal.map_span]
  congr 1; ext p; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
    exact ⟨e u, e v, e.map_adj_iff.mpr huv, by simp⟩
  · rintro ⟨u', v', huv', rfl⟩
    refine ⟨MvPolynomial.X (e.symm u') * MvPolynomial.X (e.symm v'),
      ⟨e.symm u', e.symm v', e.symm.map_adj_iff.mpr huv', rfl⟩, ?_⟩
    simp

private lemma map_ringEquiv_eq_comap_symm {A B : Type*} [CommSemiring A] [CommSemiring B]
    (φ : A ≃+* B) (J : Ideal A) : J.map φ.toRingHom = J.comap φ.symm.toRingHom :=
  (Ideal.comap_symm φ).symm

private lemma map_ringEquiv_mem_associatedPrimes_iff {A B : Type*} [CommRing A] [CommRing B]
    (φ : A ≃+* B) {I : Ideal A} {P : Ideal A} :
    P.map φ.toRingHom ∈ associatedPrimes B (B ⧸ I.map φ.toRingHom) ↔
      P ∈ associatedPrimes A (A ⧸ I) := by
  rw [← Ideal.ideal_associatedPrimes_eq_quotient, ← Ideal.ideal_associatedPrimes_eq_quotient]
  change (I.map φ.toRingHom).IsAssociatedPrime (P.map φ.toRingHom) ↔ I.IsAssociatedPrime P
  rw [Submodule.isAssociatedPrime_def, Submodule.isAssociatedPrime_def]
  have hp_iff : (P.map φ.toRingHom).IsPrime ↔ P.IsPrime := by
    rw [map_ringEquiv_eq_comap_symm φ P]
    exact ⟨fun h ↦ by simpa [Ideal.comap_comap] using h.comap φ.toRingHom,
      fun h ↦ h.comap φ.symm.toRingHom⟩
  refine and_congr hp_iff ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    refine ⟨φ.symm y, ?_⟩
    have hcol : (I.map φ.toRingHom).colon {y} = (I.colon {φ.symm y}).map φ.toRingHom := by
      conv_lhs => rw [← φ.apply_symm_apply y, ← Ideal.colon_span (S := {φ (φ.symm y)})]
      rw [← Ideal.colon_span (S := {φ.symm y}),
        Ideal.map_ringEquiv_colon_set φ I (Ideal.span {φ.symm y}), Ideal.map_span,
        Set.image_singleton]
      rfl
    have hrad : ((I.colon {φ.symm y}).map φ.toRingHom).radical =
        (I.colon {φ.symm y}).radical.map φ.toRingHom := by
      rw [map_ringEquiv_eq_comap_symm φ, map_ringEquiv_eq_comap_symm φ, Ideal.comap_radical]
    rw [hcol, hrad] at hy
    have hinj := congrArg (Ideal.map φ.symm.toRingHom) hy
    simpa only [RingEquiv.toRingHom_eq_coe, Ideal.map_map, RingEquiv.symm_comp,
      Ideal.map_id] using hinj
  · rintro ⟨x, rfl⟩
    refine ⟨φ x, ?_⟩
    have hcol : (I.map φ.toRingHom).colon {φ x} = (I.colon {x}).map φ.toRingHom := by
      rw [← Ideal.colon_span (S := {φ x}), ← Ideal.colon_span (S := {x}),
        Ideal.map_ringEquiv_colon_set φ I (Ideal.span {x}), Ideal.map_span, Set.image_singleton]
      rfl
    rw [hcol, map_ringEquiv_eq_comap_symm φ, map_ringEquiv_eq_comap_symm φ, Ideal.comap_radical]

private lemma iso_isAssociatedPrime_idealOfVars_edgeIdeal_pow_iff
    {V W : Type*} (k : Type*) [Field k] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (t : ℕ) :
    MvPolynomial.idealOfVars V k ∈
        associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ G.edgeIdeal k ^ t) ↔
      MvPolynomial.idealOfVars W k ∈
        associatedPrimes (MvPolynomial W k) (MvPolynomial W k ⧸ H.edgeIdeal k ^ t) := by
  let φ : MvPolynomial V k ≃+* MvPolynomial W k :=
    (MvPolynomial.renameEquiv k e.toEquiv).toRingEquiv
  have hI : (G.edgeIdeal k ^ t).map φ.toRingHom = H.edgeIdeal k ^ t := by
    rw [Ideal.map_pow]
    exact congrArg (· ^ t) (iso_map_edgeIdeal k e)
  have hP : (MvPolynomial.idealOfVars V k).map φ.toRingHom = MvPolynomial.idealOfVars W k :=
    map_renameEquiv_idealOfVars k e.toEquiv
  rw [← hI, ← hP]
  exact (map_ringEquiv_mem_associatedPrimes_iff φ).symm

universe u_v u_k in
/-- Sharp diameter bound for connected finite simple graphs whose homogeneous maximal ideal is an
associated prime of `k[V] / I(G)^t` (`t ≥ 2`), together with the extremal family
`edgeIdealExtremeGraph (t - 1)` attaining `diam = 4 * t - 5` (both on `Fin (t - 1) × Fin 5` and
on `Fin ((t - 1) * 5)`). -/
theorem diam_le_and_sharp_of_edgeIdeal (k : Type u_k) [Field k] {t : ℕ} (ht : 2 ≤ t) :
    (∀ {V : Type u_v} [Finite V] {G : SimpleGraph V}, G.Connected →
      MvPolynomial.idealOfVars V k ∈
        associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ G.edgeIdeal k ^ t) →
      G.diam ≤ 4 * t - 5) ∧ (edgeIdealExtremeGraph (t - 1)).Connected ∧
    MvPolynomial.idealOfVars (Fin (t - 1) × Fin 5) k ∈
      associatedPrimes (MvPolynomial (Fin (t - 1) × Fin 5) k)
        (MvPolynomial (Fin (t - 1) × Fin 5) k ⧸
          (edgeIdealExtremeGraph (t - 1)).edgeIdeal k ^ t) ∧
    (edgeIdealExtremeGraph (t - 1)).diam = 4 * t - 5 ∧
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      H.Connected ∧
        MvPolynomial.idealOfVars (Fin n) k ∈
          associatedPrimes (MvPolynomial (Fin n) k)
            (MvPolynomial (Fin n) k ⧸ H.edgeIdeal k ^ t) ∧
        H.diam = 4 * t - 5 := by
  have hm : 1 ≤ t - 1 := (by omega); have hpow : (t - 1) + 1 = t := (by omega)
  have hconn : (edgeIdealExtremeGraph (t - 1)).Connected := edgeIdealExtremeGraph_connected hm
  have hass : MvPolynomial.idealOfVars (Fin (t - 1) × Fin 5) k ∈
      associatedPrimes (MvPolynomial (Fin (t - 1) × Fin 5) k)
        (MvPolynomial (Fin (t - 1) × Fin 5) k ⧸
          (edgeIdealExtremeGraph (t - 1)).edgeIdeal k ^ t) :=
    hpow ▸ idealOfVars_mem_associatedPrimes_edgeIdealExtremeGraph k hm
  have hdiam : (edgeIdealExtremeGraph (t - 1)).diam = 4 * t - 5 := by
    rw [edgeIdealExtremeGraph_diam hm]; omega
  let e := SimpleGraph.Iso.map finProdFinEquiv (edgeIdealExtremeGraph (t - 1))
  exact ⟨fun hG hassG ↦ diam_le_of_idealOfVars_mem_associatedPrimes_edgeIdeal hG ht hassG,
    hconn, hass, hdiam,
    (t - 1) * 5, (edgeIdealExtremeGraph (t - 1)).map finProdFinEquiv.toEmbedding,
    hconn.map (f := e.toHom) e.surjective,
    (iso_isAssociatedPrime_idealOfVars_edgeIdeal_pow_iff k e t).mp hass,
    (_root_.SimpleGraph.Iso.diam_eq e).trans hdiam⟩

/-- Concrete `t = 2` non-vacuity witness on the 5-vertex building block
`edgeIdealExtremeUnitGraph`: it is connected, has diameter `3`, and `idealOfVars (Fin 5) k` is
an associated prime of `k[Fin 5] / I(edgeIdealExtremeUnitGraph)^2`. -/
theorem edgeIdealExtremeUnitGraph_associatedPrimes_witness (k : Type*) [Field k] :
    edgeIdealExtremeUnitGraph.Connected ∧ edgeIdealExtremeUnitGraph.diam = 3 ∧
    MvPolynomial.idealOfVars (Fin 5) k ∈ associatedPrimes (MvPolynomial (Fin 5) k)
      (MvPolynomial (Fin 5) k ⧸ edgeIdealExtremeUnitGraph.edgeIdeal k ^ 2) := by
  classical
  refine ⟨edgeIdealExtremeUnitGraph_connected, edgeIdealExtremeUnitGraph_diam, ?_⟩
  have hsq := edgeIdeal_isSquarefreeMonomialIdeal (R := k) edgeIdealExtremeUnitGraph
  rw [hsq.isAssociatedPrime_idealOfVars_sq_iff]
  let U : Finset (Fin 5) := {1, 2, 3}; refine ⟨U, le_antisymm ?_ ?_⟩
  · rw [MvPolynomial.squarefreeMonomial_eq_monomial]
    refine colon_singleton_monomial_le_idealOfVars (hsq.isMonomialIdeal.pow 2) fun hmem ↦ ?_
    obtain ⟨e, _, hle⟩ := monomial_mem_edgeIdeal_pow_iff.mp hmem
    have h4 := two_mul_card_le_card_of_sum_le_indicator hle (s := Finset.univ) (W := U)
      fun j _ ↦ endpoints_mem_of_sum_le_indicator hle j
    have hU3 : U.card = 3 := (by decide); simp at h4; omega
  · rw [← MvPolynomial.coordVarIdeal_univ, MvPolynomial.coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨c, -, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul,
      MvPolynomial.squarefreeMonomial_eq_monomial, X_mul_monomial_eq]
    obtain ⟨a₁, b₁, a₂, b₂, h₁, h₂, hcov⟩ := extremeUnit_cover c
    have hmem : MvPolynomial.monomial ((Finsupp.single a₁ 1 + Finsupp.single b₁ 1) +
        (Finsupp.single a₂ 1 + Finsupp.single b₂ 1)) (1 : k) ∈
        edgeIdealExtremeUnitGraph.edgeIdeal k ^ 2 := by
      rw [← mul_one (1 : k), ← MvPolynomial.monomial_mul_monomial, pow_two]
      exact Ideal.mul_mem_mul (single_pair_mem_edgeIdeal h₁) (single_pair_mem_edgeIdeal h₂)
    exact MvPolynomial.monomial_one_mem_of_le (fun d ↦ by
      simpa only [Finsupp.add_apply, Finsupp.single_apply, finsupp_sum_single_one_apply] using
        hcov d) hmem

end Papers.arxiv_2604_23428
