module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myriam AbiHabib, Ayman Badawi, "The
   $n$-total graph of an integral domain", arXiv:2601.10845, https://arxiv.org/abs/2601.10845.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PseudoCographsPolar.Cograph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2601_10845.Defs
import Mathlib.Algebra.Ring.GeomSum

/-!
# Structural Properties of $n$-Total Graphs over Prime-Ideal Unions and Graph Metric Helpers

Section 1 structural properties of the $n$-total graph `n-TG(R)` over a union of prime ideals
(connectivity of `n-TG(D)`, characterization of when `n-TG(D)` is complete, and cross-edges
between `D` and `R \ D`), together with extended diameter, extended girth, and small-cycle
utilities for disjoint sums, complete graphs, and complete bipartite graphs.

## Main declarations

* `Papers.arxiv_2601_10845.nTotalGraph_induce_idealUnion_connected`,
  `Papers.arxiv_2601_10845.nTotalGraph_induce_idealUnion_eq_top_iff_isIdeal`,
  `Papers.arxiv_2601_10845.nTotalGraph_not_adj_of_ideal_union_eq_ideal`,
  `Papers.arxiv_2601_10845.exists_adj_mem_notMem_of_odd`,
  `Papers.arxiv_2601_10845.exists_adj_mem_notMem_of_pow_eq_neg_one`: connectivity,
  completeness, and cross-edge properties between `D` and `R \ D`.
* `Papers.arxiv_2601_10845.iso_ediam_eq`, `Papers.arxiv_2601_10845.ediam_sum_eq_top`,
  `Papers.arxiv_2601_10845.connected_sigmaSum_iff`,
  `Papers.arxiv_2601_10845.ediam_sigmaSum_eq_top`,
  `Papers.arxiv_2601_10845.ediam_sigmaSum_of_unique`,
  `Papers.arxiv_2601_10845.egirth_sum`, `Papers.arxiv_2601_10845.egirth_sigmaSum`,
  `Papers.arxiv_2601_10845.egirth_completeGraph_of_card_le_two`,
  `Papers.arxiv_2601_10845.egirth_completeBipartiteGraph_eq_top`,
  `Papers.arxiv_2601_10845.egirth_completeBipartiteGraph_eq_four`,
  `Papers.arxiv_2601_10845.ediam_completeBipartiteGraph_eq_one`,
  `Papers.arxiv_2601_10845.ediam_completeBipartiteGraph_eq_two`: extended diameter and
  extended girth helpers.
* `Papers.arxiv_2601_10845.isCycle_of_three`, `Papers.arxiv_2601_10845.isCycle_of_four`:
  3-cycle and 4-cycle constructors.
-/

public section

namespace Papers.arxiv_2601_10845

open SimpleGraph

section IdealUnionStructure

variable {R ι : Type*} [CommRing R]

/-- If `D` is a nonempty union of ideals and `1 ≤ n`, then the induced subgraph `n-TG(D)` is
always connected (every vertex in `D` is reachable from `0`). -/
theorem nTotalGraph_induce_idealUnion_connected [Nonempty ι] (P : ι → Ideal R) {n : ℕ}
    (hn : 1 ≤ n) :
    ((nTotalGraph R (⋃ i, (P i : Set R)) n).induce (⋃ i, (P i : Set R))).Connected := by
  set D : Set R := ⋃ i, (P i : Set R)
  have h0 : (0 : R) ∈ D := Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, (P _).zero_mem⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨0, h0⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; exact Reachable.rfl
  · refine Adj.reachable ?_
    rw [nTotalGraph_induce_adj]
    refine ⟨Ne.symm hx0, ?_⟩
    rw [zero_pow (by omega), zero_add]
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, Ideal.pow_mem_of_mem (P i) hxi n hn⟩

private lemma exists_mem_pair_of_not_ideal [Finite ι] [Nonempty ι] (P : ι → Ideal R)
    (hP : ∀ i, (P i).IsPrime)
    (hnot : ¬ ∃ I : Ideal R, (I : Set R) = ⋃ i, (P i : Set R)) {n : ℕ} (hn : 1 ≤ n) :
    ∃ x ∈ ⋃ i, (P i : Set R), ∃ y ∈ ⋃ i, (P i : Set R),
      x ≠ y ∧ x ^ n + y ^ n ∉ ⋃ i, (P i : Set R) ∧
      ∀ u : Rˣ, x + (u : R) * y ∉ ⋃ i, (P i : Set R) := by
  classical
  have hfin : Fintype ι := Fintype.ofFinite ι
  let maxS : Finset ι := Finset.univ.filter fun i ↦ ∀ j, P i ≤ P j → P j ≤ P i
  have hcov : ∀ j : ι, ∃ i ∈ maxS, P j ≤ P i := by
    intro j
    have hex : (Finset.univ.filter fun i ↦ P j ≤ P i).Nonempty :=
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩⟩
    obtain ⟨i, hi_mem, hi_max⟩ :=
      Finset.exists_max_image (Finset.univ.filter fun i ↦ P j ≤ P i)
        (fun i ↦ (Finset.univ.filter fun k ↦ P k ≤ P i).card) hex
    have hji : P j ≤ P i := (Finset.mem_filter.mp hi_mem).2
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun k hik ↦ ?_⟩, hji⟩
    by_contra hkni
    have hk_mem : k ∈ Finset.univ.filter fun i ↦ P j ≤ P i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hji.trans hik⟩
    have hsub : (Finset.univ.filter fun m ↦ P m ≤ P i) ⊂
        (Finset.univ.filter fun m ↦ P m ≤ P k) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩, ?_⟩
        simp [hkni]
      · intro m hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, (Finset.mem_filter.mp hm).2.trans hik⟩
    exact (Finset.card_lt_card hsub).not_ge (hi_max k hk_mem)
  let A := {I : Ideal R // I ∈ Set.range (fun i : maxS ↦ P i.1)}
  have hA_fin : Finite A := (Set.finite_range (fun i : maxS ↦ P i.1)).to_subtype
  have hUnion : (⋃ i, (P i : Set R)) = ⋃ a : A, (a.1 : Set R) := by
    ext z
    constructor
    · intro hz
      rw [Set.mem_iUnion] at hz ⊢
      obtain ⟨j, hj⟩ := hz
      obtain ⟨i, hiS, hji⟩ := hcov j
      exact ⟨⟨P i, ⟨⟨i, hiS⟩, rfl⟩⟩, hji hj⟩
    · intro hz
      rw [Set.mem_iUnion] at hz ⊢
      obtain ⟨⟨I, ⟨⟨i, _⟩, rfl⟩⟩, hzI⟩ := hz
      exact ⟨i, hzI⟩
  have hA_prime : ∀ a : A, a.1.IsPrime := by
    rintro ⟨I, ⟨i, _⟩, rfl⟩; exact hP i
  have hA_incomp : Pairwise (fun a b : A ↦ ¬ a.1 ≤ b.1) := by
    rintro ⟨Ia, ⟨ia, hia⟩, rfl⟩ ⟨Ib, ⟨ib, _⟩, rfl⟩ hne hle
    have hge : P ib ≤ P ia := (Finset.mem_filter.mp hia).2 ib hle
    exact hne (Subtype.ext (le_antisymm hle hge))
  have hA_nontriv : Nontrivial A := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    obtain ⟨i₀, hi₀, _⟩ := hcov (Classical.arbitrary ι)
    let a₀ : A := ⟨P i₀, ⟨i₀, hi₀⟩, rfl⟩
    apply hnot
    refine ⟨P i₀, Set.Subset.antisymm (fun z hz ↦ Set.mem_iUnion.mpr ⟨i₀, hz⟩) ?_⟩
    intro z hz
    rw [hUnion, Set.mem_iUnion] at hz
    obtain ⟨a, ha⟩ := hz
    rwa [Subsingleton.elim a a₀] at ha
  let a₀ : A := Classical.arbitrary A
  obtain ⟨x, hx0, hx_other⟩ :=
    exists_mem_notMem_iUnion_of_pairwise_incomparable (fun a : A ↦ a.1) hA_prime hA_incomp a₀
  obtain ⟨y, hy_other, hy0⟩ :=
    exists_mem_iInter_notMem_of_pairwise_incomparable (fun a : A ↦ a.1) hA_prime hA_incomp a₀
  obtain ⟨a₁, ha₁⟩ := exists_ne a₀
  have hxD : x ∈ ⋃ i, (P i : Set R) := by
    rw [hUnion]; exact Set.mem_iUnion.mpr ⟨a₀, hx0⟩
  have hyD : y ∈ ⋃ i, (P i : Set R) := by
    rw [hUnion]; exact Set.mem_iUnion.mpr ⟨a₁, hy_other a₁ ha₁⟩
  refine ⟨x, hxD, y, hyD, fun hxy ↦ hy0 (hxy ▸ hx0), ?_, fun u ↦ ?_⟩
  · rw [hUnion, Set.mem_iUnion]
    rintro ⟨a, ha⟩
    by_cases ha0 : a = a₀
    · subst ha0
      have hx0n : x ^ n ∈ a₀.1 := Ideal.pow_mem_of_mem a₀.1 hx0 n hn
      have hy0n : y ^ n ∈ a₀.1 := by
        simpa using a₀.1.sub_mem ha hx0n
      exact hy0 ((hA_prime a₀).mem_of_pow_mem n hy0n)
    · have hya : y ^ n ∈ a.1 := Ideal.pow_mem_of_mem a.1 (hy_other a ha0) n hn
      have hxa : x ^ n ∈ a.1 := by
        simpa using a.1.sub_mem ha hya
      exact hx_other a ha0 ((hA_prime a).mem_of_pow_mem n hxa)
  · rw [hUnion, Set.mem_iUnion]
    rintro ⟨a, ha⟩
    by_cases ha0 : a = a₀
    · subst ha0
      have huy : (u : R) * y ∈ a₀.1 := by
        simpa using a₀.1.sub_mem ha hx0
      have hy_mem : y ∈ a₀.1 := by
        have := a₀.1.mul_mem_left (u⁻¹ : Rˣ) huy
        simpa [← mul_assoc] using this
      exact hy0 hy_mem
    · have huy : (u : R) * y ∈ a.1 := a.1.mul_mem_left (u : R) (hy_other a ha0)
      have hx_mem : x ∈ a.1 := by
        simpa using a.1.sub_mem ha huy
      exact hx_other a ha0 hx_mem

/-- For a finite nonempty union `D` of prime ideals and `1 ≤ n`, the induced subgraph
`n-TG(D)` is complete iff `D` is an ideal of `R`. -/
theorem nTotalGraph_induce_idealUnion_eq_top_iff_isIdeal [Finite ι] [Nonempty ι] (P : ι → Ideal R)
    (hP : ∀ i, (P i).IsPrime) {n : ℕ} (hn : 1 ≤ n) :
    (nTotalGraph R (⋃ i, (P i : Set R)) n).induce (⋃ i, (P i : Set R)) = ⊤ ↔
      ∃ I : Ideal R, (I : Set R) = ⋃ i, (P i : Set R) := by
  constructor
  · intro htop
    by_contra hnot
    obtain ⟨x, hxD, y, hyD, hne, hnot_adj, _⟩ := exists_mem_pair_of_not_ideal P hP hnot hn
    have hadj : ((nTotalGraph R (⋃ i, (P i : Set R)) n).induce (⋃ i, (P i : Set R))).Adj
        ⟨x, hxD⟩ ⟨y, hyD⟩ := by
      rw [htop, top_adj]
      exact fun h ↦ hne (congrArg Subtype.val h)
    rw [nTotalGraph_induce_adj] at hadj
    exact hnot_adj hadj.2
  · rintro ⟨I, hI⟩
    ext ⟨x, hx⟩ ⟨y, hy⟩
    rw [top_adj, nTotalGraph_induce_adj, ne_eq, ← Subtype.ext_iff]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
    dsimp only
    rw [← hI] at hx hy ⊢
    exact SetLike.mem_coe.mpr
      (I.add_mem (Ideal.pow_mem_of_mem I (SetLike.mem_coe.mp hx) n hn)
        (Ideal.pow_mem_of_mem I (SetLike.mem_coe.mp hy) n hn))

/-- If a union `D` of prime ideals is an ideal of `R` and `1 ≤ n`, then no edge of `n-TG(R)`
crosses between `D` and `R \ D`. -/
theorem nTotalGraph_not_adj_of_ideal_union_eq_ideal (P : ι → Ideal R) (hP : ∀ i, (P i).IsPrime)
    {I : Ideal R} (hI : (I : Set R) = ⋃ i, (P i : Set R)) {n : ℕ} (hn : 1 ≤ n)
    {x y : R} (hx : x ∈ ⋃ i, (P i : Set R)) (hy : y ∉ ⋃ i, (P i : Set R)) :
    ¬ (nTotalGraph R (⋃ i, (P i : Set R)) n).Adj x y := by
  intro hadj
  rw [nTotalGraph_adj] at hadj
  have hxI : x ∈ I := by rwa [← SetLike.mem_coe, hI]
  have hsumI : x ^ n + y ^ n ∈ I := by
    rw [← SetLike.mem_coe, hI]
    exact hadj.2
  have hyn : y ^ n ∈ I := by simpa using I.sub_mem hsumI (Ideal.pow_mem_of_mem I hxI n hn)
  rw [← SetLike.mem_coe, hI, Set.mem_iUnion] at hyn
  obtain ⟨i, hyi⟩ := hyn
  exact hy (Set.mem_iUnion.mpr ⟨i, (hP i).mem_of_pow_mem n hyi⟩)

/-- If `D` is a finite union of prime ideals that is not an ideal and `n` is odd, then there is
an edge in `n-TG(R)` between `D` and `R \ D`. -/
theorem exists_adj_mem_notMem_of_odd [Finite ι] [Nonempty ι] (P : ι → Ideal R)
    (hP : ∀ i, (P i).IsPrime) (hnot : ¬ ∃ I : Ideal R, (I : Set R) = ⋃ i, (P i : Set R))
    {n : ℕ} (hn : Odd n) :
    ∃ x ∈ ⋃ i, (P i : Set R), ∃ y ∉ ⋃ i, (P i : Set R),
      (nTotalGraph R (⋃ i, (P i : Set R)) n).Adj x y := by
  have hn1 : 1 ≤ n := by
    obtain ⟨k, hk⟩ := hn
    omega
  obtain ⟨x, hxD, y, hyD, _, _, hunit⟩ := exists_mem_pair_of_not_ideal P hP hnot hn1
  have hr : x - y ∉ ⋃ i, (P i : Set R) := by
    have := hunit (-1 : Rˣ)
    simpa [sub_eq_add_neg] using this
  refine ⟨y, hyD, x - y, hr, ?_⟩
  rw [nTotalGraph_adj]
  refine ⟨fun h ↦ hr (h ▸ hyD), ?_⟩
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxD
  have hdvd : y + (x - y) ∣ y ^ n + (x - y) ^ n := hn.add_dvd_pow_add_pow y (x - y)
  have hmem : x ∣ y ^ n + (x - y) ^ n := by simpa using hdvd
  obtain ⟨q, hq⟩ := hmem
  exact Set.mem_iUnion.mpr ⟨i, hq ▸ (P i).mul_mem_right q hxi⟩

/-- If `D` is a finite union of prime ideals that is not an ideal, `1 ≤ n`, and `u ^ n = -1` for
some `u : R`, then there is an edge in `n-TG(R)` between `D` and `R \ D`. -/
theorem exists_adj_mem_notMem_of_pow_eq_neg_one [Finite ι] [Nonempty ι] (P : ι → Ideal R)
    (hP : ∀ i, (P i).IsPrime) (hnot : ¬ ∃ I : Ideal R, (I : Set R) = ⋃ i, (P i : Set R))
    {n : ℕ} (hn : 1 ≤ n) {u : R} (hu : u ^ n = -1) :
    ∃ x ∈ ⋃ i, (P i : Set R), ∃ y ∉ ⋃ i, (P i : Set R),
      (nTotalGraph R (⋃ i, (P i : Set R)) n).Adj x y := by
  let uUnit : Rˣ :=
    { val := u
      inv := -u ^ (n - 1)
      val_inv := by
        calc
          u * -u ^ (n - 1) = -(u * u ^ (n - 1)) := mul_neg _ _
          _ = -u ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
          _ = 1 := by rw [hu, neg_neg]
      inv_val := by
        calc
          -u ^ (n - 1) * u = -(u ^ (n - 1) * u) := neg_mul _ _
          _ = -u ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
          _ = 1 := by rw [hu, neg_neg] }
  obtain ⟨x, hxD, y, hyD, _, _, hunit⟩ := exists_mem_pair_of_not_ideal P hP hnot hn
  have hr : x + u * y ∉ ⋃ i, (P i : Set R) := hunit uUnit
  refine ⟨y, hyD, x + u * y, hr, ?_⟩
  rw [nTotalGraph_adj]
  refine ⟨fun h ↦ hr (h ▸ hyD), ?_⟩
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxD
  have hdvd : (x + u * y) - u * y ∣ (x + u * y) ^ n - (u * y) ^ n :=
    sub_dvd_pow_sub_pow (x + u * y) (u * y) n
  have hsub : (x + u * y) ^ n - (u * y) ^ n = y ^ n + (x + u * y) ^ n := by
    rw [mul_pow, hu, neg_one_mul, sub_neg_eq_add, add_comm]
  rw [add_sub_cancel_right, hsub] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  exact Set.mem_iUnion.mpr ⟨i, hq ▸ (P i).mul_mem_right q hxi⟩

end IdealUnionStructure

section GraphMetricAndGirth

variable {V W ι : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphism preserves extended diameter. -/
theorem iso_ediam_eq (e : G ≃g H) : G.ediam = H.ediam := by
  simp only [ediam_eq_iSup_iSup_edist]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun u v ↦ ?_
    rw [← e.edist_eq u v]
    exact edist_le_ediam
  · refine iSup₂_le fun u v ↦ ?_
    rw [← e.symm.edist_eq u v]
    exact edist_le_ediam

/-- A disjoint sum of two nonempty graphs has extended diameter `⊤`. -/
theorem ediam_sum_eq_top [Nonempty V] [Nonempty W] : (G ⊕g H).ediam = ⊤ :=
  ediam_eq_top_of_not_connected not_connected_sum

/-- An indexed disjoint sum `sigmaSum K` over nonempty vertex fibers is connected iff `ι` is
subsingleton and the fiber graph is connected. -/
theorem connected_sigmaSum_iff [Nonempty ι] {V : ι → Type*} [∀ i, Nonempty (V i)]
    (K : ∀ i, SimpleGraph (V i)) :
    (sigmaSum K).Connected ↔ Subsingleton ι ∧ ∀ i, (K i).Connected := by
  constructor
  · intro hc
    have hsub : Subsingleton ι := by
      refine ⟨fun i j ↦ ?_⟩
      by_contra hne
      obtain ⟨u⟩ := ‹∀ k, Nonempty (V k)› i
      obtain ⟨v⟩ := ‹∀ k, Nonempty (V k)› j
      obtain ⟨w⟩ := hc ⟨i, u⟩ ⟨j, v⟩
      have hfirst : ∀ {a b : Σ k, V k}, (sigmaSum K).Walk a b → a.1 = b.1 := by
        intro a b p
        induction p with
        | nil => rfl
        | cons hadj _ ih =>
          rw [sigmaSum_adj] at hadj
          exact hadj.1.trans ih
      exact hne (hfirst w)
    refine ⟨hsub, fun i ↦ ?_⟩
    rw [connected_iff_exists_forall_reachable]
    obtain ⟨v₀⟩ := ‹∀ k, Nonempty (V k)› i
    refine ⟨v₀, fun v ↦ ?_⟩
    obtain ⟨w⟩ := hc ⟨i, v₀⟩ ⟨i, v⟩
    have hmap : ∀ {a b : Σ k, V k}, (sigmaSum K).Walk a b →
        ∀ (ha : a.1 = i) (hb : b.1 = i), (K i).Walk (ha ▸ a.2) (hb ▸ b.2) := by
      intro a b p
      induction p with
      | nil => intro ha hb; subst ha; exact Walk.nil
      | @cons a c b hadj rest ih =>
        intro ha hb
        have hac : a.1 = c.1 := (sigmaSum_adj.mp hadj).1
        have hc_eq : c.1 = i := hac.symm.trans ha
        have hstep : (K i).Adj (ha ▸ a.2) (hc_eq ▸ c.2) := by
          rcases a with ⟨ja, va⟩
          rcases c with ⟨jc, vc⟩
          dsimp only at ha hc_eq hac
          subst ja; subst jc
          exact (sigmaSum_adj_mk_same.mp hadj)
        exact Walk.cons hstep (ih hc_eq hb)
    exact ⟨hmap w rfl rfl⟩
  · rintro ⟨hsub, hK⟩
    rw [connected_iff_exists_forall_reachable]
    let i₀ : ι := Classical.arbitrary ι
    obtain ⟨v₀⟩ := ‹∀ k, Nonempty (V k)› i₀
    refine ⟨⟨i₀, v₀⟩, fun ⟨i, v⟩ ↦ ?_⟩
    obtain rfl : i = i₀ := Subsingleton.elim i i₀
    obtain ⟨w⟩ := (hK i₀) v₀ v
    exact ⟨w.map (Embedding.sigmaSumIn i₀).toHom⟩

/-- Disjoint sum of nonempty graphs over a nontrivial index type has extended diameter `⊤`. -/
theorem ediam_sigmaSum_eq_top [Nontrivial ι] {V : ι → Type*} [∀ i, Nonempty (V i)]
    (K : ∀ i, SimpleGraph (V i)) : (sigmaSum K).ediam = ⊤ := by
  have : Nonempty (Σ i, V i) := ⟨⟨Classical.arbitrary ι, Classical.arbitrary _⟩⟩
  apply ediam_eq_top_of_not_connected
  rw [connected_sigmaSum_iff]
  intro ⟨hsub, _⟩
  exact false_of_nontrivial_of_subsingleton ι

/-- Disjoint sum over a `Unique` index type has the same extended diameter as its single fiber. -/
theorem ediam_sigmaSum_of_unique [Unique ι] {V : ι → Type*} (K : ∀ i, SimpleGraph (V i)) :
    (sigmaSum K).ediam = (K default).ediam := by
  let e : K default ≃g sigmaSum K :=
    { toFun := fun v ↦ ⟨default, v⟩
      invFun := fun x ↦ (Unique.eq_default x.1) ▸ x.2
      left_inv := fun v ↦ rfl
      right_inv := fun ⟨i, v⟩ ↦ by
        obtain rfl : i = default := Subsingleton.elim i default
        rfl
      map_rel_iff' := by intro u v; simp }
  exact iso_ediam_eq e.symm

private lemma exists_walk_sumInl_aux {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V ⊕ W} (w : (G ⊕g H).Walk x y) :
    ∀ {a b : V}, x = .inl a → y = .inl b →
      ∃ w' : G.Walk a b, w'.length = w.length ∧
        w'.edges.map (Sym2.map (Embedding.sumInl (G := G) (H := H)).toHom) = w.edges ∧
        w'.support.map (Embedding.sumInl (G := G) (H := H)).toHom = w.support := by
  induction w with
  | nil =>
    intro a b hx hy
    obtain rfl : a = b := Sum.inl.inj (hx.symm.trans hy)
    exact ⟨.nil, rfl, rfl, by simp [hx]⟩
  | @cons u z v hadj rest ih =>
    intro a b hx hy
    subst hx
    rcases z with c | c
    · obtain ⟨w', hlen, hed, hsup⟩ := ih rfl hy
      refine ⟨.cons (sum_adj_inl.mp hadj) w', by simpa using hlen, ?_, ?_⟩
      · simp only [Walk.edges_cons, List.map_cons, List.cons.injEq]
        exact ⟨rfl, hed⟩
      · simp only [Walk.support_cons, List.map_cons, List.cons.injEq]
        exact ⟨rfl, hsup⟩
    · exact False.elim (not_adj_sum_inl_inr _ _ hadj)

private lemma exists_cycle_sumInl {G : SimpleGraph V} {H : SimpleGraph W}
    {a : V} {w : (G ⊕g H).Walk (.inl a) (.inl a)} (hw : w.IsCycle) :
    ∃ w' : G.Walk a a, w'.IsCycle ∧ w'.length = w.length := by
  obtain ⟨w', hlen, hed, hsup⟩ := exists_walk_sumInl_aux w rfl rfl
  refine ⟨w', { edges_nodup := ?_, ne_nil := ?_, support_nodup := ?_ }, hlen⟩
  · have hnd : (w'.edges.map (Sym2.map (Embedding.sumInl (G := G) (H := H)).toHom)).Nodup := by
      rw [hed]; exact hw.edges_nodup
    exact List.Nodup.of_map _ hnd
  · intro hnil
    apply hw.ne_nil
    have h0 : w.length = 0 := by rw [← hlen, hnil, Walk.length_nil]
    cases w with
    | nil => rfl
    | cons => simp at h0
  · have hnd : (w'.support.tail.map (Embedding.sumInl (G := G) (H := H)).toHom).Nodup := by
      rw [List.map_tail, hsup]; exact hw.support_nodup
    exact List.Nodup.of_map _ hnd

/-- The extended girth of a disjoint sum `G ⊕g H` is `min G.egirth H.egirth`. -/
theorem egirth_sum (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).egirth = min G.egirth H.egirth := by
  refine le_antisymm ?_ ?_
  · rw [le_min_iff]
    constructor
    · rw [le_egirth]
      intro a w hw
      have hmap := hw.map (f := (Embedding.sumInl (G := G) (H := H)).toHom)
        (Embedding.sumInl (G := G) (H := H)).injective
      have hle := hmap.egirth_le_length
      rwa [Walk.length_map] at hle
    · rw [le_egirth]
      intro a w hw
      have hmap := hw.map (f := (Embedding.sumInr (G := G) (H := H)).toHom)
        (Embedding.sumInr (G := G) (H := H)).injective
      have hle := hmap.egirth_le_length
      rwa [Walk.length_map] at hle
  · rw [le_egirth]
    intro a w hw
    cases a with
    | inl a =>
      obtain ⟨w', hc, hl⟩ := exists_cycle_sumInl hw
      exact (min_le_left _ _).trans (hl ▸ hc.egirth_le_length)
    | inr a =>
      have hw' : (w.map (Iso.sumComm (G := G) (H := H)).toHom).IsCycle :=
        hw.map (f := (Iso.sumComm (G := G) (H := H)).toHom)
          (Iso.sumComm (G := G) (H := H)).injective
      obtain ⟨w', hc, hl⟩ := exists_cycle_sumInl hw'
      have hl' : w'.length = w.length := hl.trans (Walk.length_map _ _)
      exact (min_le_right _ _).trans (hl' ▸ hc.egirth_le_length)

private lemma exists_walk_sigmaSum_aux {ι : Type*} {V : ι → Type*} {K : ∀ i, SimpleGraph (V i)}
    {x y : Σ k, V k} (w : (sigmaSum K).Walk x y) :
    ∀ {i : ι} {a b : V i}, x = ⟨i, a⟩ → y = ⟨i, b⟩ →
      ∃ w' : (K i).Walk a b, w'.length = w.length ∧
        w'.edges.map (Sym2.map (Embedding.sigmaSumIn (K := K) i).toHom) = w.edges ∧
        w'.support.map (Embedding.sigmaSumIn (K := K) i).toHom = w.support := by
  induction w with
  | nil =>
    intro i a b hx hy
    obtain rfl : a = b := eq_of_heq (Sigma.mk.inj_iff.mp (hx.symm.trans hy)).2
    exact ⟨.nil, rfl, rfl, by simp [hx]⟩
  | @cons u z v hadj rest ih =>
    intro i a b hx hy
    subst hx
    rcases z with ⟨j, c⟩
    have hij : i = j := (sigmaSum_adj.mp hadj).1
    subst hij
    obtain ⟨w', hlen, hed, hsup⟩ := ih rfl hy
    refine ⟨.cons (sigmaSum_adj_mk_same.mp hadj) w', by simpa using hlen, ?_, ?_⟩
    · simp only [Walk.edges_cons, List.map_cons, List.cons.injEq]
      exact ⟨rfl, hed⟩
    · simp only [Walk.support_cons, List.map_cons, List.cons.injEq]
      exact ⟨rfl, hsup⟩

private lemma exists_cycle_sigmaSum {ι : Type*} {V : ι → Type*} {K : ∀ i, SimpleGraph (V i)}
    {i : ι} {a : V i} {w : (sigmaSum K).Walk ⟨i, a⟩ ⟨i, a⟩} (hw : w.IsCycle) :
    ∃ w' : (K i).Walk a a, w'.IsCycle ∧ w'.length = w.length := by
  obtain ⟨w', hlen, hed, hsup⟩ := exists_walk_sigmaSum_aux w rfl rfl
  refine ⟨w', { edges_nodup := ?_, ne_nil := ?_, support_nodup := ?_ }, hlen⟩
  · have hnd : (w'.edges.map (Sym2.map (Embedding.sigmaSumIn (K := K) i).toHom)).Nodup := by
      rw [hed]; exact hw.edges_nodup
    exact List.Nodup.of_map _ hnd
  · intro hnil
    apply hw.ne_nil
    have h0 : w.length = 0 := by rw [← hlen, hnil, Walk.length_nil]
    cases w with
    | nil => rfl
    | cons => simp at h0
  · have hnd : (w'.support.tail.map (Embedding.sigmaSumIn (K := K) i).toHom).Nodup := by
      rw [List.map_tail, hsup]; exact hw.support_nodup
    exact List.Nodup.of_map _ hnd

/-- The extended girth of an indexed disjoint sum `sigmaSum K` is `⨅ i, (K i).egirth`. -/
theorem egirth_sigmaSum {V : ι → Type*} (K : ∀ i, SimpleGraph (V i)) :
    (sigmaSum K).egirth = ⨅ i, (K i).egirth := by
  refine le_antisymm ?_ ?_
  · rw [le_iInf_iff]
    intro i
    rw [le_egirth]
    intro a w hw
    have hmap := hw.map (f := (Embedding.sigmaSumIn (K := K) i).toHom)
      (Embedding.sigmaSumIn (K := K) i).injective
    have hle := hmap.egirth_le_length
    rwa [Walk.length_map] at hle
  · rw [le_egirth]
    rintro ⟨i, a⟩ w hw
    obtain ⟨w', hc, hl⟩ := exists_cycle_sigmaSum hw
    exact (iInf_le (fun j ↦ (K j).egirth) i).trans (hl ▸ hc.egirth_le_length)

/-- A complete graph on at most `2` vertices is acyclic and has extended girth `⊤`. -/
theorem egirth_completeGraph_of_card_le_two {α : Type*} [Fintype α] (h : Fintype.card α ≤ 2) :
    (completeGraph α).egirth = ⊤ := by
  classical
  rw [egirth_eq_top]
  intro a w hw
  have hlen : 3 ≤ w.length := hw.three_le_length
  have hnodup : w.support.tail.Nodup := hw.support_nodup
  have hlen_sup : w.support.tail.length = w.length := by simp [Walk.length_support]
  have hcard : w.support.tail.length ≤ Fintype.card α := by
    have hsub : w.support.tail.toFinset ⊆ Finset.univ := Finset.subset_univ _
    calc
      w.support.tail.length = w.support.tail.toFinset.card :=
        (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ Finset.univ.card := Finset.card_le_card hsub
      _ = Fintype.card α := Finset.card_univ
  omega

private lemma completeBipartiteGraph_walk_length_even {V W : Type*} :
    ∀ {x y : V ⊕ W} (w : (completeBipartiteGraph V W).Walk x y),
      (x.isLeft = y.isLeft → Even w.length) ∧ (x.isLeft ≠ y.isLeft → Odd w.length)
  | _, _, .nil => ⟨fun _ ↦ ⟨0, rfl⟩, fun h ↦ absurd rfl h⟩
  | x, y, @Walk.cons _ _ _ z _ hadj rest => by
    have ih := completeBipartiteGraph_walk_length_even rest
    have hflip : x.isLeft ≠ z.isLeft := by
      cases x <;> cases z <;> simp at hadj ⊢
    constructor
    · intro hxy
      have hzy : z.isLeft ≠ y.isLeft := fun h ↦ hflip (hxy.trans h.symm)
      obtain ⟨k, hk⟩ := ih.2 hzy
      exact ⟨k + 1, by simp [Walk.length_cons, hk]; omega⟩
    · intro hxy
      have hzy : z.isLeft = y.isLeft := by
        cases h1 : x.isLeft <;> cases h2 : z.isLeft <;> cases h3 : y.isLeft <;> simp_all
      obtain ⟨k, hk⟩ := ih.1 hzy
      exact ⟨k, by simp [Walk.length_cons, hk]; omega⟩

private lemma isAcyclic_completeBipartiteGraph_of_subsingleton_left {V W : Type*}
    [Subsingleton V] : (completeBipartiteGraph V W).IsAcyclic := by
  intro a w hw
  have hlen : 3 ≤ w.length := hw.three_le_length
  rcases a with v | w0
  · have h1 : (completeBipartiteGraph V W).Adj (.inl v) (w.getVert 1) := by
      simpa using w.adj_getVert_succ (by omega : 0 < w.length)
    have h2 : (completeBipartiteGraph V W).Adj (w.getVert 1) (w.getVert 2) :=
      w.adj_getVert_succ (by omega : 1 < w.length)
    have hv2 : w.getVert 2 = .inl v := by
      cases hgv1 : w.getVert 1 <;> rw [hgv1] at h1 h2
      · simp at h1
      · cases hgv2 : w.getVert 2 <;> rw [hgv2] at h2
        · exact congrArg Sum.inl (Subsingleton.elim _ _)
        · simp at h2
    have hcontra := (hw.getVert_endpoint_iff (by omega : 2 ≤ w.length)).mp (by simpa using hv2)
    omega
  · have hw_even : Even w.length := (completeBipartiteGraph_walk_length_even w).1 rfl
    have hlen4 : 4 ≤ w.length := by
      obtain ⟨k, hk⟩ := hw_even
      omega
    have h1 : (completeBipartiteGraph V W).Adj (.inr w0) (w.getVert 1) := by
      simpa using w.adj_getVert_succ (by omega : 0 < w.length)
    have h2 : (completeBipartiteGraph V W).Adj (w.getVert 1) (w.getVert 2) :=
      w.adj_getVert_succ (by omega : 1 < w.length)
    have h3 : (completeBipartiteGraph V W).Adj (w.getVert 2) (w.getVert 3) :=
      w.adj_getVert_succ (by omega : 2 < w.length)
    have hv13 : w.getVert 1 = w.getVert 3 := by
      cases hgv1 : w.getVert 1 <;> rw [hgv1] at h1 h2
      · cases hgv2 : w.getVert 2 <;> rw [hgv2] at h2 h3
        · simp at h2
        · cases hgv3 : w.getVert 3 <;> rw [hgv3] at h3
          · exact congrArg Sum.inl (Subsingleton.elim _ _)
          · simp at h3
      · simp at h1
    have h13 := hw.getVert_injOn (by simp; omega) (by simp; omega) hv13
    omega

/-- `completeBipartiteGraph V W` has extended girth `⊤` when either part is a subsingleton. -/
theorem egirth_completeBipartiteGraph_eq_top {V W : Type*}
    (h : Subsingleton V ∨ Subsingleton W) :
    (completeBipartiteGraph V W).egirth = ⊤ := by
  rw [egirth_eq_top]
  rcases h with _ | _
  · exact isAcyclic_completeBipartiteGraph_of_subsingleton_left
  · let e : completeBipartiteGraph V W ≃g completeBipartiteGraph W V :=
      { toEquiv := Equiv.sumComm V W
        map_rel_iff' := by
          intro x y
          cases x <;> cases y <;> simp }
    intro a w hw
    exact isAcyclic_completeBipartiteGraph_of_subsingleton_left _
      (hw.map (f := e.toHom) e.injective)

/-- `completeBipartiteGraph V W` has extended girth `4` when both parts are nontrivial. -/
theorem egirth_completeBipartiteGraph_eq_four {V W : Type*} [Nontrivial V] [Nontrivial W] :
    (completeBipartiteGraph V W).egirth = 4 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v₁, v₂, hv⟩ := exists_pair_ne V
    obtain ⟨w₁, w₂, hw⟩ := exists_pair_ne W
    let p : (completeBipartiteGraph V W).Walk (.inl v₁) (.inl v₁) :=
      Walk.cons (v := .inr w₁) (by simp) <|
        Walk.cons (v := .inl v₂) (by simp) <|
        Walk.cons (v := .inr w₂) (by simp) <|
        Walk.cons (v := .inl v₁) (by simp) .nil
    have hp : p.IsCycle :=
      { edges_nodup := by aesop
        ne_nil := by aesop
        support_nodup := by aesop }
    simpa [p] using hp.egirth_le_length
  · rw [le_egirth]
    intro a w hw
    have hlen : 3 ≤ w.length := hw.three_le_length
    have heven : Even w.length := (completeBipartiteGraph_walk_length_even w).1 rfl
    obtain ⟨k, hk⟩ := heven
    exact_mod_cast (by omega : 4 ≤ w.length)

/-- `completeBipartiteGraph V W` with unique parts has extended diameter `1`. -/
theorem ediam_completeBipartiteGraph_eq_one {V W : Type*} [Unique V] [Unique W] :
    (completeBipartiteGraph V W).ediam = 1 := by
  have : Nontrivial (V ⊕ W) := ⟨⟨.inl default, .inr default, by simp⟩⟩
  rw [ediam_eq_one]
  ext x y
  rcases x with v | w <;> rcases y with v' | w'
  · simp [Subsingleton.elim v v']
  · simp
  · simp
  · simp [Subsingleton.elim w w']

/-- `completeBipartiteGraph V W` with nonempty parts and at least one nontrivial part has
extended diameter `2`. -/
theorem ediam_completeBipartiteGraph_eq_two {V W : Type*} [Nonempty V] [Nonempty W]
    (h : Nontrivial V ∨ Nontrivial W) :
    (completeBipartiteGraph V W).ediam = 2 := by
  refine le_antisymm ?_ ?_
  · refine ediam_le_of_edist_le fun x y ↦ ?_
    rcases x with v | w <;> rcases y with v' | w'
    · by_cases hvv : v = v'
      · subst hvv; simp
      · let w₀ : W := Classical.arbitrary W
        let hp : (completeBipartiteGraph V W).Walk (.inl v) (.inl v') :=
          Walk.cons (v := .inr w₀) (by simp) (Walk.cons (v := .inl v') (by simp) .nil)
        exact (edist_le hp).trans_eq (by simp [hp])
    · exact (edist_eq_one_iff_adj.mpr (by simp)).le.trans (by decide)
    · exact (edist_eq_one_iff_adj.mpr (by simp)).le.trans (by decide)
    · by_cases hww : w = w'
      · subst hww; simp
      · let v₀ : V := Classical.arbitrary V
        let hp : (completeBipartiteGraph V W).Walk (.inr w) (.inr w') :=
          Walk.cons (v := .inl v₀) (by simp) (Walk.cons (v := .inr w') (by simp) .nil)
        exact (edist_le hp).trans_eq (by simp [hp])
  · rcases h with _ | _
    · obtain ⟨v₁, v₂, hv⟩ := exists_pair_ne V
      have hne : (.inl v₁ : V ⊕ W) ≠ .inl v₂ := by simp [hv]
      have hnadj : ¬ (completeBipartiteGraph V W).Adj (.inl v₁) (.inl v₂) := by simp
      have h2 : 2 ≤ (completeBipartiteGraph V W).edist (.inl v₁) (.inl v₂) := by
        by_contra! hlt
        rw [show (2 : ℕ∞) = 1 + 1 from rfl] at hlt
        have hle1 : (completeBipartiteGraph V W).edist (.inl v₁) (.inl v₂) ≤ 1 :=
          Order.le_of_lt_add_one hlt
        rw [edist_le_one_iff_adj_or_eq] at hle1
        exact hle1.elim hnadj hne
      exact h2.trans edist_le_ediam
    · obtain ⟨w₁, w₂, hw⟩ := exists_pair_ne W
      have hne : (.inr w₁ : V ⊕ W) ≠ .inr w₂ := by simp [hw]
      have hnadj : ¬ (completeBipartiteGraph V W).Adj (.inr w₁) (.inr w₂) := by simp
      have h2 : 2 ≤ (completeBipartiteGraph V W).edist (.inr w₁) (.inr w₂) := by
        by_contra! hlt
        rw [show (2 : ℕ∞) = 1 + 1 from rfl] at hlt
        have hle1 : (completeBipartiteGraph V W).edist (.inr w₁) (.inr w₂) ≤ 1 :=
          Order.le_of_lt_add_one hlt
        rw [edist_le_one_iff_adj_or_eq] at hle1
        exact hle1.elim hnadj hne
      exact h2.trans edist_le_ediam

/-- Three pairwise adjacent vertices form a 3-cycle. -/
theorem isCycle_of_three {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    (Walk.cons huv (Walk.cons hvw (Walk.cons hwu .nil))).IsCycle := by
  have hne_uv : u ≠ v := huv.ne
  have hne_vw : v ≠ w := hvw.ne
  have hne_wu : w ≠ u := hwu.ne
  refine
    { edges_nodup := ?_
      ne_nil := by simp
      support_nodup := ?_ }
  · simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil, and_true]
    tauto
  · simp [hne_vw, hne_wu, hne_uv.symm]

/-- Four cyclically adjacent vertices with distinct opposite vertices form a 4-cycle. -/
theorem isCycle_of_four {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    (Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda .nil)))).IsCycle := by
  have hne_ab : a ≠ b := hab.ne
  have hne_bc : b ≠ c := hbc.ne
  have hne_cd : c ≠ d := hcd.ne
  have hne_da : d ≠ a := hda.ne
  refine
    { edges_nodup := ?_
      ne_nil := by simp
      support_nodup := ?_ }
  · simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil, and_true]
    tauto
  · simp [hne_bc, hbd, hne_ab.symm, hne_cd, hac.symm, hne_da]

end GraphMetricAndGirth

end Papers.arxiv_2601_10845
