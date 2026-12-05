module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jun Qing, "The 2-Domination Number and the
Upper Median Degree: A Proof of Graffiti.pc Conjecture 387", arXiv:2607.27246 (v1),
https://arxiv.org/abs/2607.27246. Original paper copyright (c) 2026 Jun Qing, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See Papers/arxiv_2607_27246/README.md.
-/

public import PaperLib.Combinatorics.Domination.MultiDomination

import Papers.arxiv_2607_27246.PolynomialLemma

/-!
# The 2-Domination Number and the Upper Median Degree (Graffiti.pc Conjecture 387)

This module proves the upper bound

$$\gamma_2(G) \le |V(G)| - m(G) + 1$$

for every nonempty finite simple graph `G`, where $\gamma_2(G)$ (`G.multiDominationNumber 2`) is
the `2`-domination number and $m(G)$ (`G.upperMedianDegree`) is the upper median of the
nondecreasing degree sequence of `G`. This resolves Graffiti.pc Conjecture 387 in the stronger
unconditional form that requires no connectedness assumption on `G`.

The argument passes to the complement graph $F = \overline{G}$, sets $t = n - 1 - m(G)$ when
$m(G) \ge 1$, partitions $V(G)$ into the set $H$ of vertices of $F$-degree at most $t$ and its
complement $B = V(G) \setminus H$, and splits on whether $|B| \le t + 1$ or $|B| \ge t + 2$. In
the latter regime, extending each nonneighborhood $N_F(x) \cap B$ ($x \in H$) to a $t$-subset
$A_x \subseteq B$ produces $|H| \ge |B| \ge t + 2$ monic nodal polynomials of degree at most $t$,
from which an inclusion-minimal linearly dependent subfamily $C \subseteq H$ and a complementary
subset $Y \subseteq B$ containing $\bigcap_{x \in C} A_x$ assemble a `2`-dominating set
$D = C \cup Y$ of exact cardinality $t + 2 = n - m(G) + 1$.

We also establish sharpness across all structural regimes: on every nontrivial complete graph $K_n$
($n \ge 2$), on the infinite family of disconnected graphs $K_2 \oplus K_n$ ($n \ge 2$, including
$K_2 \oplus K_2$ of order `4`), and on the connected non-complete `6`-vertex `3`-sun split graph
`Papers.arxiv_2607_27246.threeSunGraph`, which lies strictly in the polynomial regime
$|B| \ge t + 2$.

## Main declarations

* `Papers.arxiv_2607_27246.exists_isMultiDominatingSet_two_card_eq`: when
  `1 ≤ G.upperMedianDegree`, `G` admits a `2`-dominating `Finset` of exact cardinality
  `Fintype.card V - G.upperMedianDegree + 1`.
* `Papers.arxiv_2607_27246.exists_isMultiDominatingSet_two_card_le`: every nonempty finite simple
  graph `G` admits a `2`-dominating `Finset` of cardinality at most
  `Fintype.card V - G.upperMedianDegree + 1`.
* `Papers.arxiv_2607_27246.multiDominationNumber_two_le_card_sub_upperMedianDegree_add_one`: main
  inequality `G.multiDominationNumber 2 ≤ Fintype.card V - G.upperMedianDegree + 1` for every
  nonempty finite simple graph `G`.
* `Papers.arxiv_2607_27246.multiDominationNumber_two_add_upperMedianDegree_le_card_add_one`:
  additive form `G.multiDominationNumber 2 + G.upperMedianDegree ≤ Fintype.card V + 1`.
* `Connected.multiDominationNumber_two_le_card_sub_upperMedianDegree_add_one`:
  specialization to finite connected simple graphs (Graffiti.pc Conjecture 387 as originally
  formulated).
* `Papers.arxiv_2607_27246.multiDominationNumber_two_top_eq_card_sub_upperMedianDegree_add_one`:
  sharpness on complete graphs `⊤` for `[Nontrivial V]` (`2 ≤ Fintype.card V`), accompanied by
  strictness on `1`-vertex graphs
  (`Papers.arxiv_2607_27246.multiDominationNumber_two_lt_of_unique`).
* `Papers.arxiv_2607_27246.upperMedianDegree_sum_top_fin_two_top`,
  `Papers.arxiv_2607_27246.multiDominationNumber_two_sum_top_fin_two_top_eq`,
  `Papers.arxiv_2607_27246.multiDominationNumber_two_sum_top_fin_two_eq`: sharpness on disconnected
  graphs $K_2 \oplus K_V$ (`[Nontrivial V]`) and $K_2 \oplus K_2$.
* `Papers.arxiv_2607_27246.threeSunGraph`, `Papers.arxiv_2607_27246.connected_threeSunGraph`,
  `Papers.arxiv_2607_27246.upperMedianDegree_threeSunGraph`,
  `Papers.arxiv_2607_27246.card_relDegree_lt_upperMedianDegree_threeSunGraph`,
  `Papers.arxiv_2607_27246.multiDominationNumber_two_threeSunGraph`,
  `Papers.arxiv_2607_27246.multiDominationNumber_two_threeSunGraph_eq`: connected non-complete
  `6`-vertex witness exercising the polynomial case $|B| \ge t + 2$ and attaining equality.

## Source correspondence

* Theorem 1 (`\label{thm:main}`):
  `Papers.arxiv_2607_27246.multiDominationNumber_two_le_card_sub_upperMedianDegree_add_one`,
  `Papers.arxiv_2607_27246.multiDominationNumber_two_add_upperMedianDegree_le_card_add_one`, backed
  by the explicit `Finset` constructions
  `Papers.arxiv_2607_27246.exists_isMultiDominatingSet_two_card_eq` and
  `Papers.arxiv_2607_27246.exists_isMultiDominatingSet_two_card_le`.
* Conjecture 387 (`\label{eq:conjecture}`) and Remark 4 (connectedness unnecessary, sharpness
  without connectedness):
  `Connected.multiDominationNumber_two_le_card_sub_upperMedianDegree_add_one`,
  `Papers.arxiv_2607_27246.multiDominationNumber_two_sum_top_fin_two_top_eq`,
  `Papers.arxiv_2607_27246.multiDominationNumber_two_sum_top_fin_two_eq`.
* Remark 3 (sharpness on $K_n$ for $n \ge 2$):
  `Papers.arxiv_2607_27246.multiDominationNumber_two_top_eq_card_sub_upperMedianDegree_add_one`,
  `Papers.arxiv_2607_27246.multiDominationNumber_two_lt_of_unique`.
-/

public section

namespace Papers.arxiv_2607_27246

open Finset SimpleGraph

/-! ### 1. Proof of the Upper Bound via Complement Degrees and Nodal Polynomials -/

section MainBound

private lemma relDegree_add_relDegree_compl_univ {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x : V) :
    G.relDegree x Finset.univ + Gᶜ.relDegree x Finset.univ = Fintype.card V - 1 := by
  classical
  have h_erase : ∀ K : SimpleGraph V,
      K.relDegree x (Finset.univ.erase x) = K.relDegree x Finset.univ := fun K ↦ by
    rw [K.relDegree_eq_card_filter, K.relDegree_eq_card_filter]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(K.ne_of_adj h).symm, h⟩⟩
  have hsum := G.relDegree_add_relDegree_compl_of_notMem (Finset.notMem_erase x Finset.univ)
  rw [h_erase G, h_erase Gᶜ, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at hsum
  exact hsum

private lemma isMultiDominatingSet_two_of_relDegree_compl_le {V : Type*} (G : SimpleGraph V)
    {D : Finset V} {t : ℕ} (hcard : D.card = t + 2)
    (hcompl : ∀ v, v ∉ D → Gᶜ.relDegree v D ≤ t) :
    G.IsMultiDominatingSet 2 (D : Set V) := by
  rw [G.isMultiDominatingSet_coe_iff_relDegree]
  intro v hv
  have hsum := G.relDegree_add_relDegree_compl_of_notMem hv
  have hle := hcompl v hv
  omega

private lemma exists_isMultiDominatingSet_two_of_large_bad {V : Type*} [Fintype V]
    (G : SimpleGraph V) {H B : Finset V} {t : ℕ}
    (hHB : Disjoint H B) (hpart : ∀ v, v ∉ H → v ∈ B)
    (hH_deg : ∀ x ∈ H, Gᶜ.relDegree x Finset.univ ≤ t)
    (htB : t + 2 ≤ B.card) (hBH : B.card ≤ H.card) :
    ∃ D : Finset V, G.IsMultiDominatingSet 2 (D : Set V) ∧ D.card = t + 2 := by
  classical
  have hexA : ∀ x ∈ H, ∃ u : Finset V, B.filter (Gᶜ.Adj x) ⊆ u ∧ u ⊆ B ∧ u.card = t := by
    intro x hx
    refine Finset.exists_subsuperset_card_eq (Finset.filter_subset (Gᶜ.Adj x) B) ?_ (by omega)
    rw [← Gᶜ.relDegree_eq_card_filter x B]
    exact (Gᶜ.relDegree_mono x (Finset.subset_univ B)).trans (hH_deg x hx)
  let A : V → Finset V := fun x ↦ if hx : x ∈ H then (hexA x hx).choose else ∅
  have hNB_sub : ∀ x ∈ H, B.filter (Gᶜ.Adj x) ⊆ A x := fun x hx ↦ by
    simp only [A, hx, ↓reduceDIte]
    exact (hexA x hx).choose_spec.1
  have hAB : ∀ x ∈ H, A x ⊆ B := fun x hx ↦ by
    simp only [A, hx, ↓reduceDIte]
    exact (hexA x hx).choose_spec.2.1
  have hAt : ∀ x ∈ H, (A x).card = t := fun x hx ↦ by
    simp only [A, hx, ↓reduceDIte]
    exact (hexA x hx).choose_spec.2.2
  let a : V → ℝ := fun z ↦ ((Fintype.equivFin V z : ℕ) : ℝ)
  have ha : Set.InjOn a (B : Set V) :=
    (Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin V).injective)).injOn
  let p : V → Polynomial ℝ := fun x ↦ nodalPoly a (A x)
  have hdeg : ∀ x ∈ H, p x ∈ Polynomial.degreeLE ℝ t := fun x hx ↦
    hAt x hx ▸ nodalPoly_mem_degreeLE a (A x)
  have hdep : ¬ LinearIndepOn ℝ p (H : Set V) :=
    not_linearIndepOn_of_mem_degreeLE (by omega) hdeg
  obtain ⟨C, hCH, hmin⟩ := exists_finset_subset_isMinimalLinearDep hdep
  obtain ⟨P, -, hPB, hr_bounds, hmult, hP_card⟩ :=
    nodalPoly_minimalLinearDep_finset_bounds ha
      (fun x hx ↦ hAB x (hCH hx)) (fun x hx ↦ hAt x (hCH hx)) hmin
  obtain ⟨Y, hPY, hYB, hY_card⟩ :=
    Finset.exists_subsuperset_card_eq hPB hP_card (by omega)
  let D : Finset V := C ∪ Y
  have hCY : Disjoint C Y := hHB.mono hCH hYB
  have hD_card : D.card = t + 2 := by
    rw [Finset.card_union_of_disjoint hCY, hY_card]
    omega
  refine ⟨D, isMultiDominatingSet_two_of_relDegree_compl_le G hD_card ?_, hD_card⟩
  intro v hvD
  by_cases hvH : v ∈ H
  · exact (Gᶜ.relDegree_mono v (Finset.subset_univ D)).trans (hH_deg v hvH)
  · have hvB : v ∈ B := hpart v hvH
    have hvY : v ∉ Y := fun hvY ↦ hvD (Finset.mem_union_right C hvY)
    have hvP : v ∉ P := fun hvP ↦ hvY (hPY hvP)
    have hrel_C : Gᶜ.relDegree v C ≤ C.card - 2 := by
      rw [Gᶜ.relDegree_eq_card_filter v C, ← Set.ncard_coe_finset]
      have hsub : ((C.filter (Gᶜ.Adj v) : Finset V) : Set V) ⊆ {x ∈ (C : Set V) | v ∈ A x} := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        exact ⟨hx.1, hNB_sub x (hCH hx.1) (Finset.mem_filter.mpr ⟨hvB, hx.2.symm⟩)⟩
      have hfin : {x ∈ (C : Set V) | v ∈ A x}.Finite :=
        C.finite_toSet.subset fun _ hx ↦ hx.1
      exact (Set.ncard_le_ncard hsub hfin).trans (hmult v hvB hvP)
    have hrel_Y : Gᶜ.relDegree v Y ≤ t + 2 - C.card :=
      (Gᶜ.relDegree_le_card v Y).trans_eq hY_card
    have hrel_D : Gᶜ.relDegree v D = Gᶜ.relDegree v C + Gᶜ.relDegree v Y :=
      Gᶜ.relDegree_union_of_disjoint v hCY
    omega

/-- For every nonempty finite simple graph `G` with `1 ≤ G.upperMedianDegree`, there exists a
`2`-dominating `Finset` of exact cardinality `Fintype.card V - G.upperMedianDegree + 1`. -/
theorem exists_isMultiDominatingSet_two_card_eq {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hm : 1 ≤ G.upperMedianDegree) :
    ∃ D : Finset V,
      G.IsMultiDominatingSet 2 (D : Set V) ∧
        D.card = Fintype.card V - G.upperMedianDegree + 1 := by
  classical
  have hm_lt : G.upperMedianDegree < Fintype.card V := G.upperMedianDegree_lt_card
  set t : ℕ := Fintype.card V - 1 - G.upperMedianDegree
  have ht_add : t + 2 = Fintype.card V - G.upperMedianDegree + 1 := by omega
  set H : Finset V := Finset.univ.filter fun x ↦ Gᶜ.relDegree x Finset.univ ≤ t
  set B : Finset V := Finset.univ \ H
  have hH_iff : ∀ x : V,
      Gᶜ.relDegree x Finset.univ ≤ t ↔ G.upperMedianDegree ≤ G.relDegree x Finset.univ := by
    intro x
    have hsum := relDegree_add_relDegree_compl_univ G x
    omega
  have hH_eq : H = Finset.univ.filter fun x ↦ G.upperMedianDegree ≤ G.relDegree x Finset.univ :=
    Finset.filter_congr fun x _ ↦ hH_iff x
  have hB_eq : B = Finset.univ.filter fun x ↦ G.relDegree x Finset.univ < G.upperMedianDegree := by
    ext x
    simp only [B, hH_eq, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_le]
  have hH_card : Fintype.card V - Fintype.card V / 2 ≤ H.card := by
    rw [hH_eq]
    exact G.sub_div_two_le_card_upperMedianDegree_le_relDegree
  have hB_card : B.card ≤ Fintype.card V / 2 := by
    rw [hB_eq]
    exact G.card_relDegree_lt_upperMedianDegree_le
  rcases lt_or_ge B.card (t + 2) with hB_lt | hB_ge
  · obtain ⟨D, hBD, hD_card⟩ :=
      Finset.exists_superset_card_eq (s := B) (n := t + 2) (by omega) (by omega)
    refine ⟨D, isMultiDominatingSet_two_of_relDegree_compl_le G hD_card ?_, ht_add ▸ hD_card⟩
    intro v hvD
    have hvB : v ∉ B := fun hvB ↦ hvD (hBD hvB)
    have hvH : v ∈ H := by
      by_contra hvH
      exact hvB (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvH⟩)
    exact (Gᶜ.relDegree_mono v (Finset.subset_univ D)).trans (Finset.mem_filter.mp hvH).2
  · have hBH : B.card ≤ H.card := by omega
    obtain ⟨D, hD_dom, hD_card⟩ :=
      exists_isMultiDominatingSet_two_of_large_bad G Finset.disjoint_sdiff
        (fun v hvH ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvH⟩)
        (fun x hx ↦ (Finset.mem_filter.mp hx).2) hB_ge hBH
    exact ⟨D, hD_dom, ht_add ▸ hD_card⟩

/-- For every nonempty finite simple graph `G`, there exists a `2`-dominating `Finset` of
cardinality at most `Fintype.card V - G.upperMedianDegree + 1`. -/
theorem exists_isMultiDominatingSet_two_card_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ D : Finset V,
      G.IsMultiDominatingSet 2 (D : Set V) ∧
        D.card ≤ Fintype.card V - G.upperMedianDegree + 1 := by
  rcases Nat.eq_zero_or_pos G.upperMedianDegree with hm0 | hm_pos
  · refine ⟨Finset.univ, ?_, ?_⟩
    · simp
    · simp [hm0]
  · obtain ⟨D, hD, hcard⟩ := exists_isMultiDominatingSet_two_card_eq G hm_pos
    exact ⟨D, hD, hcard.le⟩

/-- For every nonempty finite simple graph `G`, the `2`-domination number is at most
`Fintype.card V - G.upperMedianDegree + 1` (resolving Graffiti.pc Conjecture 387 without
assuming connectedness). -/
theorem multiDominationNumber_two_le_card_sub_upperMedianDegree_add_one
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.multiDominationNumber 2 ≤ Fintype.card V - G.upperMedianDegree + 1 := by
  obtain ⟨D, hD, hcard⟩ := exists_isMultiDominatingSet_two_card_le G
  exact (G.multiDominationNumber_le_of_isMultiDominatingSet hD).trans hcard

/-- Subtraction-free additive form of
`multiDominationNumber_two_le_card_sub_upperMedianDegree_add_one`: for every nonempty finite
simple graph `G`, `G.multiDominationNumber 2 + G.upperMedianDegree ≤ Fintype.card V + 1`. -/
theorem multiDominationNumber_two_add_upperMedianDegree_le_card_add_one
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.multiDominationNumber 2 + G.upperMedianDegree ≤ Fintype.card V + 1 := by
  have hle := multiDominationNumber_two_le_card_sub_upperMedianDegree_add_one G
  have hlt := G.upperMedianDegree_lt_card
  omega

/-- Original connected-graph formulation of Graffiti.pc Conjecture 387: for every finite connected
simple graph `G`, `G.multiDominationNumber 2 ≤ Fintype.card V - G.upperMedianDegree + 1`. -/
theorem Connected.multiDominationNumber_two_le_card_sub_upperMedianDegree_add_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    G.multiDominationNumber 2 ≤ Fintype.card V - G.upperMedianDegree + 1 := by
  have : Nonempty V := hG.nonempty
  exact Papers.arxiv_2607_27246.multiDominationNumber_two_le_card_sub_upperMedianDegree_add_one G

end MainBound

/-! ### 2. Sharpness on Complete Graphs, Disconnected Graphs, and the Polynomial Regime -/

section Sharpness

/-- For every nontrivial finite vertex type (`2 ≤ Fintype.card V`), the complete graph `⊤` attains
equality in `multiDominationNumber_two_le_card_sub_upperMedianDegree_add_one`:
`γ₂(K_V) = 2 = |V| - m(K_V) + 1`. -/
theorem multiDominationNumber_two_top_eq_card_sub_upperMedianDegree_add_one
    {V : Type*} [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).multiDominationNumber 2 =
      Fintype.card V - (⊤ : SimpleGraph V).upperMedianDegree + 1 := by
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  rw [multiDominationNumber_top_two_of_nontrivial, upperMedianDegree_top]
  omega

/-- On any `1`-vertex graph (`[Unique V]`), the upper bound
`Fintype.card V - G.upperMedianDegree + 1` equals `2` while `G.multiDominationNumber 2 = 1`,
showing that the hypothesis `2 ≤ Fintype.card V` (`[Nontrivial V]`) for sharpness on complete
graphs is necessary. -/
theorem multiDominationNumber_two_lt_of_unique {V : Type*} [Fintype V] [Unique V]
    (G : SimpleGraph V) :
    G.multiDominationNumber 2 < Fintype.card V - G.upperMedianDegree + 1 := by
  have hcard : Fintype.card V = 1 := Fintype.card_unique
  have hm : G.upperMedianDegree < 1 := hcard ▸ G.upperMedianDegree_lt_card
  have hle : G.multiDominationNumber 2 ≤ 1 := hcard ▸ G.multiDominationNumber_le_card 2
  omega

/-- For every nontrivial finite vertex type `V` (`2 ≤ Fintype.card V`), the disconnected graph
$K_2 \oplus K_V$ has upper median degree `Fintype.card V - 1`. -/
theorem upperMedianDegree_sum_top_fin_two_top {V : Type*} [Fintype V] [Nontrivial V] :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph V)).upperMedianDegree =
      Fintype.card V - 1 := by
  classical
  let G := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph V)
  have hcardV : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hcardSum : Fintype.card (Fin 2 ⊕ V) = 2 + Fintype.card V := by simp
  have hdeg_inl : ∀ u : Fin 2, G.relDegree (.inl u) Finset.univ = 1 := by
    intro u
    rw [relDegree_univ_eq_ncard_neighborSet, neighborSet_sum_inl,
      Set.ncard_image_of_injective _ Sum.inl_injective, ← relDegree_univ_eq_ncard_neighborSet,
      relDegree_univ]
    simp
  have hdeg_inr : ∀ v : V, G.relDegree (.inr v) Finset.univ = Fintype.card V - 1 := by
    intro v
    rw [relDegree_univ_eq_ncard_neighborSet, neighborSet_sum_inr,
      Set.ncard_image_of_injective _ Sum.inr_injective, ← relDegree_univ_eq_ncard_neighborSet,
      relDegree_univ]
    simp
  rw [G.upperMedianDegree_eq_sortedDegreeSeq]
  refine le_antisymm (Nat.le_of_lt_succ ?_) ?_
  · rw [sortedDegreeSeq_lt_iff_card_relDegree_lt]
    have hall : (Finset.univ.filter fun x : Fin 2 ⊕ V ↦
        G.relDegree x Finset.univ < Fintype.card V - 1 + 1) = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun x ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      rcases x with u | v
      · rw [hdeg_inl u]; omega
      · rw [hdeg_inr v]; omega
    rw [hall, Finset.card_univ]
    exact Fin.is_lt _
  · rw [le_sortedDegreeSeq_iff_card_relDegree_lt]
    have hsub : (Finset.univ.filter fun x : Fin 2 ⊕ V ↦
        G.relDegree x Finset.univ < Fintype.card V - 1) ⊆
        (Finset.univ : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      rintro (u | v) hx
      · simp
      · rw [Finset.mem_filter] at hx
        have hlt := hx.2
        rw [hdeg_inr v] at hlt
        exact absurd hlt (lt_irrefl _)
    have hle : #(Finset.univ.filter fun x : Fin 2 ⊕ V ↦
        G.relDegree x Finset.univ < Fintype.card V - 1) ≤ 2 :=
      (Finset.card_le_card hsub).trans_eq (by simp)
    dsimp only
    omega

/-- For every nontrivial finite vertex type `V` (`2 ≤ Fintype.card V`), the disjoint sum
$K_2 \oplus K_V$ is disconnected and attains equality
`γ₂(K_2 ⊕ K_V) = 4 = |Fin 2 ⊕ V| - m(K_2 ⊕ K_V) + 1`. -/
theorem multiDominationNumber_two_sum_top_fin_two_top_eq {V : Type*} [Fintype V] [Nontrivial V] :
    ¬ ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph V)).Connected ∧
      ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph V)).multiDominationNumber 2 =
        Fintype.card (Fin 2 ⊕ V) -
          ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph V)).upperMedianDegree + 1 := by
  refine ⟨not_connected_sum, ?_⟩
  have hcardV : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hcardSum : Fintype.card (Fin 2 ⊕ V) = 2 + Fintype.card V := by simp
  rw [multiDominationNumber_sum, multiDominationNumber_top_two_of_nontrivial,
    multiDominationNumber_top_two_of_nontrivial, upperMedianDegree_sum_top_fin_two_top, hcardSum]
  omega

/-- Concrete disconnected `4`-vertex witness $K_2 \oplus K_2$: it is disconnected, has
`upperMedianDegree = 1` and `multiDominationNumber 2 = 4`, and attains equality `4 = 4 - 1 + 1`. -/
theorem multiDominationNumber_two_sum_top_fin_two_eq :
    let G := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
    ¬ G.Connected ∧ G.upperMedianDegree = 1 ∧ G.multiDominationNumber 2 = 4 ∧
      G.multiDominationNumber 2 = Fintype.card (Fin 2 ⊕ Fin 2) - G.upperMedianDegree + 1 := by
  refine ⟨not_connected_sum, upperMedianDegree_sum_top_fin_two,
    multiDominationNumber_sum_top_fin_two_two,
    (multiDominationNumber_two_sum_top_fin_two_top_eq (V := Fin 2)).2⟩

/-- The `6`-vertex `3`-sun split graph on `Fin 6`: vertices `{0, 1, 2}` form an independent set,
vertices `{3, 4, 5}` form a clique, and `u ∈ {0, 1, 2}` is adjacent to `v ∈ {3, 4, 5}` precisely
when `u.val + 3 ≠ v.val`. Its complement is the corona $K_3 \circ K_1$ (a triangle on `{0, 1, 2}`
with pendant matching `{0, 3}`, `{1, 4}`, `{2, 5}`). -/
def threeSunGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ¬ (u.val < 3 ∧ v.val < 3) ∧ u.val + 3 ≠ v.val ∧ v.val + 3 ≠ u.val
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨h1, h2⟩ ↦ h.2.1 ⟨h2, h1⟩, h.2.2.2, h.2.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma threeSunGraph_def :
    threeSunGraph =
      { Adj := fun u v ↦
          u ≠ v ∧ ¬ (u.val < 3 ∧ v.val < 3) ∧ u.val + 3 ≠ v.val ∧ v.val + 3 ≠ u.val
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨h1, h2⟩ ↦ h.2.1 ⟨h2, h1⟩, h.2.2.2, h.2.2.1⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

@[simp, grind =]
theorem threeSunGraph_adj (u v : Fin 6) :
    threeSunGraph.Adj u v ↔
      u ≠ v ∧ ¬ (u.val < 3 ∧ v.val < 3) ∧ u.val + 3 ≠ v.val ∧ v.val + 3 ≠ u.val := by
  rfl

/-- Decidable adjacency on `threeSunGraph`. -/
instance instDecidableRelThreeSunGraphAdj : DecidableRel threeSunGraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ ¬ (u.val < 3 ∧ v.val < 3) ∧ u.val + 3 ≠ v.val ∧ v.val + 3 ≠ u.val))

/-- The `3`-sun graph `threeSunGraph` is connected. -/
theorem connected_threeSunGraph : threeSunGraph.Connected := by
  refine Connected.mk ?_
  intro u v
  have hreach : ∀ w : Fin 6, threeSunGraph.Reachable 5 w := by
    intro w
    fin_cases w
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : threeSunGraph.Adj 5 3)).trans
        (Adj.reachable (by decide : threeSunGraph.Adj 3 2))
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Reachable.refl 5
  exact (hreach u).symm.trans (hreach v)

/-- The `3`-sun graph `threeSunGraph` has degree sequence `(2, 2, 2, 4, 4, 4)` and upper median
degree `4`. -/
theorem upperMedianDegree_threeSunGraph : threeSunGraph.upperMedianDegree = 4 := by
  rw [threeSunGraph.upperMedianDegree_eq_sortedDegreeSeq]
  refine le_antisymm (Nat.le_of_lt_succ ?_) ?_
  · rw [sortedDegreeSeq_lt_iff]
    decide
  · rw [le_sortedDegreeSeq_iff]
    decide

/-- On `threeSunGraph`, exactly `3` vertices (`{0, 1, 2}`) have degree strictly below
`threeSunGraph.upperMedianDegree = 4`, so `|B| = 3 ≥ 6 - 4 + 1 = t + 2`, placing `threeSunGraph`
strictly inside the nodal-polynomial regime of the proof. -/
theorem card_relDegree_lt_upperMedianDegree_threeSunGraph :
    #{v : Fin 6 | threeSunGraph.relDegree v Finset.univ < threeSunGraph.upperMedianDegree} = 3 := by
  rw [upperMedianDegree_threeSunGraph]
  simp_rw [relDegree_univ]
  decide

/-- The `2`-domination number of `threeSunGraph` is `3` (witnessed by the clique `{3, 4, 5}`). -/
theorem multiDominationNumber_two_threeSunGraph :
    threeSunGraph.multiDominationNumber 2 = 3 := by
  refine le_antisymm ?_ ?_
  · have hdom :
        threeSunGraph.IsMultiDominatingSet 2 (({3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) :=
      by decide
    exact (threeSunGraph.multiDominationNumber_le_of_isMultiDominatingSet hdom).trans_eq (by decide)
  · obtain ⟨D, hD, hcard⟩ :=
      threeSunGraph.exists_isMultiDominatingSet_card_eq_multiDominationNumber 2
    rw [← hcard]
    by_contra hlt
    have hnone : ∀ S : Finset (Fin 6), S.card ≤ 2 →
        ¬ threeSunGraph.IsMultiDominatingSet 2 (S : Set (Fin 6)) := by decide
    exact hnone D (by omega) hD

/-- The connected non-complete `6`-vertex graph `threeSunGraph` satisfies the polynomial-regime
threshold `Fintype.card (Fin 6) - threeSunGraph.upperMedianDegree + 1 ≤ |B|` (`3 ≤ 3`) and attains
equality `γ₂(threeSunGraph) = 3 = 6 - 4 + 1`. -/
theorem multiDominationNumber_two_threeSunGraph_eq :
    threeSunGraph.Connected ∧
      Fintype.card (Fin 6) - threeSunGraph.upperMedianDegree + 1 ≤
        #{v : Fin 6 | threeSunGraph.relDegree v Finset.univ < threeSunGraph.upperMedianDegree} ∧
      threeSunGraph.multiDominationNumber 2 =
        Fintype.card (Fin 6) - threeSunGraph.upperMedianDegree + 1 := by
  refine ⟨connected_threeSunGraph, ?_, ?_⟩
  · rw [card_relDegree_lt_upperMedianDegree_threeSunGraph, upperMedianDegree_threeSunGraph]
    simp
  · rw [multiDominationNumber_two_threeSunGraph, upperMedianDegree_threeSunGraph]
    simp

end Sharpness

end Papers.arxiv_2607_27246

end
