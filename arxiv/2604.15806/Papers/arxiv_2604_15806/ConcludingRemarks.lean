module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ping Hu, Ting Lan, "On the Turán number of
   double stars", arXiv:2604.15806, https://arxiv.org/abs/2604.15806. Original paper copyright
   (c) 2026 Ping Hu, Ting Lan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15806.Defs
import PaperLib.Combinatorics.Ramsey.DoubleStar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boundary Remainder Extremality and General High-Edge Constructions for Double Stars

This module formalizes Section 5 (Concluding remarks) of Ping Hu and Ting Lan, *On the Turán
number of double stars*, `arXiv:2604.15806`, under standard Lean axioms:

1. **Exact Turán number and extremal uniqueness at boundary remainders**:
   for $1 \le a < b$ and $n = p(a + b + 1) + q \ge a + b + 1$ with $q \in \{0, 1, a + b\}$,
   $\mathrm{ex}(n, S_{a,b}) = p \binom{a+b+1}{2} + \binom{q}{2}$ and $p K_{a+b+1} \cup K_q$ is
   the unique extremal graph up to isomorphism, together with the $a = 0$ boundary counterexample
   on $C_4$.
2. **General $S_{a,b}$-free construction $H$**: for $a \ge 3$,
   sufficiently large $b \ge 2a^3$, and all $a - 1$ remainders
   $b - 2a + 3 \le q \le b - a + 1$, an explicit connected $S_{a,b}$-free graph
   `generalGraphH a b q` on $n = a + b + 1 + q$ vertices satisfying all five prescribed degree
   and induced-subgraph properties, $\Delta(H) = b + 1$, and strictly more edges than both the
   near $b$-regular graph and $K_{a+b+1} \cup K_q$ via positivity of the concave quadratic gap
   $f(q) = (a - 2)q(b - q + 2) - (a - 1)a(a + b) + aq - 2(a - 1)$.

## Source correspondence (`main0417.tex`)

* Section 5, Concluding remarks (`\label{sec:conclu}`, `main0417.tex:1047–1228`):
  - `\label{thm:general}` (`thm_general_extremalNumber`, `thm_general_unique`, `thm_general`):
    exact value $\mathrm{ex}(n, S_{a,b}) = p \binom{a+b+1}{2} + \binom{q}{2}$ and isomorphism
    uniqueness of $p K_{a+b+1} \cup K_q$ for $q \in \{0, 1, a + b\}$.
  - Figure `\label{fig:H general}` (`generalGraphH`, `degreeOn_v2_generalGraphH_lt`,
    `degreeOn_v2_generalGraphH_last`, `degree_generalGraphH_top`, `generalGraphHInduceMidIso`,
    `degree_generalMidGraph_lt`, `degree_generalMidGraph_last`, `degreeOn_v1_generalGraphH_bot`,
    `generalGraphHInduceV2Iso`, `connected_generalGraphH`, `maxDegree_generalGraphH`,
    `free_doubleStar_generalGraphH`, `lt_card_edgeFinset_generalGraphH_near_regular`,
    `generalGapPoly_pos`, `lt_card_edgeFinset_generalGraphH_cliquePlusClique`,
    `max_lt_extremalNumber_doubleStar_of_generalGraphH`).

## Formalization Notes

* `\label{thm:general}` invokes Lemma `\label{lem:maxdegree}` part (ii) to bound connected
  components of order at least $a + b + 2$ by maximum degree $a + b - 1$, which requires
  $a \ge 1$. For $a = 0, b = 2, n = 4$ ($p = 1, q = 1$), $C_4$ is extremal $S_{0,2}$-free with
  $4 > \binom{3}{2} + \binom{1}{2} = 3$ edges and is not isomorphic to $K_3 \cup K_1$
  (`thm_general_counterexample_a_zero`).
-/

public section

namespace Papers.arxiv_2604_15806

open SimpleGraph Finset

/-! ### 1. Exact Turán Number and Uniqueness at Boundary Remainders -/

private lemma two_mul_choose_two_add (x : ℕ) : 2 * x.choose 2 + x = x * x := by
  rw [Nat.choose_two_right]; cases x with
  | zero => simp
  | succ m =>
    have h := Nat.even_iff.mp (mul_comm m (m + 1) ▸ Nat.even_mul_succ_self m)
    have hdiv : 2 * ((m + 1) * m / 2) = (m + 1) * m := by omega
    simp only [Nat.add_sub_cancel]; nlinarith only [hdiv]

private lemma doubleStar_ne_bot (a b : ℕ) : doubleStar a b ≠ ⊥ := fun h ↦ by
  have hadj : (doubleStar a b).Adj (.inl none) (.inr none) := by simp
  rw [h] at hadj; exact hadj

private lemma free_doubleStar_of_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) {a b : ℕ}
    (hcard : Fintype.card V ≤ a + b + 1) : (doubleStar a b).Free G := fun ⟨f⟩ ↦ by
  have hle := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hle; omega

private lemma sum_degrees_le_card_mul_maxDegree {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : 2 * #H.edgeFinset ≤ Fintype.card W * H.maxDegree := by
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hle : ∑ v : W, H.degree v ≤ Fintype.card W * H.maxDegree := by
    simpa using sum_le_sum (s := Finset.univ) fun v _ ↦ H.degree_le_maxDegree v
  omega

private lemma card_edgeFinset_eq_sum_connectedComponent {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c]
    [∀ c : G.ConnectedComponent, DecidableRel c.toSimpleGraph.Adj] :
    #G.edgeFinset = ∑ c : G.ConnectedComponent, #c.toSimpleGraph.edgeFinset := by
  classical
  have hdeg_eq : ∀ (c : G.ConnectedComponent) (x : c), c.toSimpleGraph.degree x = G.degree x.1 := by
    intro c x
    rw [← c.toSimpleGraph.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have himg : (c.toSimpleGraph.neighborFinset x).map (Function.Embedding.subtype _) =
        G.neighborFinset x.1 := by
      ext w; simp only [mem_map, Function.Embedding.subtype_apply, Subtype.exists,
        mem_neighborFinset]
      exact ⟨fun ⟨y, _, hadj, hwy⟩ ↦ hwy ▸ hadj, fun hadj ↦
        ⟨w, (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans x.2, hadj, rfl⟩⟩
    rw [← himg, card_map]
  have hsum_deg : ∑ v : V, G.degree v =
      ∑ c : G.ConnectedComponent, ∑ x : c, c.toSimpleGraph.degree x := by
    rw [Fintype.sum_equiv G.verticesEquivSigmaConnectedComponent (fun v ↦ G.degree v)
      (fun p ↦ G.degree p.2.1) (fun _ ↦ rfl), Fintype.sum_sigma]
    exact sum_congr rfl fun c _ ↦ sum_congr rfl fun x _ ↦ (hdeg_eq c x).symm
  have h2G := G.sum_degrees_eq_twice_card_edges
  have h2c : ∑ c : G.ConnectedComponent, ∑ x : c, c.toSimpleGraph.degree x =
      2 * ∑ c : G.ConnectedComponent, #c.toSimpleGraph.edgeFinset := by
    rw [mul_sum]; exact sum_congr rfl fun c _ ↦ c.toSimpleGraph.sum_degrees_eq_twice_card_edges
  omega

private lemma card_filter_lt_le_one_of_isExtremal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (hG : G.IsExtremal (doubleStar a b).Free)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c]
    (hle : ∀ c : G.ConnectedComponent, Fintype.card c ≤ a + b + 1)
    (htop : ∀ c : G.ConnectedComponent, c.toSimpleGraph = ⊤) :
    (Finset.univ.filter fun c : G.ConnectedComponent ↦ Fintype.card c < a + b + 1).card ≤ 1 := by
  classical
  by_contra hgt
  obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := one_lt_card.mp (by omega : 1 <
    (Finset.univ.filter fun c : G.ConnectedComponent ↦ Fintype.card c < a + b + 1).card)
  have hc₁_lt : Fintype.card c₁ < a + b + 1 := (mem_filter.mp hc₁).2
  have hc₂_lt : Fintype.card c₂ < a + b + 1 := (mem_filter.mp hc₂).2
  have hc₁_pos : 1 ≤ Fintype.card c₁ :=
    @Fintype.card_pos _ _ ⟨⟨c₁.nonempty_supp.some, c₁.nonempty_supp.some_mem⟩⟩
  have hc₂_pos : 1 ≤ Fintype.card c₂ :=
    @Fintype.card_pos _ _ ⟨⟨c₂.nonempty_supp.some, c₂.nonempty_supp.some_mem⟩⟩
  let n₁ := if Fintype.card c₁ + Fintype.card c₂ ≤ a + b + 1 then
      Fintype.card c₁ + Fintype.card c₂ else a + b + 1
  let n₂ := if Fintype.card c₁ + Fintype.card c₂ ≤ a + b + 1 then 0
      else Fintype.card c₁ + Fintype.card c₂ - (a + b + 1)
  let ns' : G.ConnectedComponent → ℕ := fun c ↦
    if c = c₁ then n₁ else if c = c₂ then n₂ else Fintype.card c
  have hns'_le : ∀ c, ns' c ≤ a + b + 1 := fun c ↦ by
    dsimp only [ns', n₁, n₂]; split_ifs <;> have := hle c <;> omega
  have hpair_sum : n₁ + n₂ = Fintype.card c₁ + Fintype.card c₂ := by
    dsimp only [n₁, n₂]; split_ifs <;> omega
  have hpair_gt : (Fintype.card c₁).choose 2 + (Fintype.card c₂).choose 2 <
      n₁.choose 2 + n₂.choose 2 := by
    dsimp only [n₁, n₂]; split_ifs
    · simpa using lem_n1n2_sum hc₁_pos hc₂_pos
    · have hsp := lem_n1n2_split (n := a + b + 2) (n₁ := Fintype.card c₁) (n₂ := Fintype.card c₂)
        (by omega) (by omega) (by omega)
      simpa [show a + b + 2 - 1 = a + b + 1 by omega,
        show Fintype.card c₁ + Fintype.card c₂ + 1 - (a + b + 2) =
          Fintype.card c₁ + Fintype.card c₂ - (a + b + 1) by omega] using hsp
  let R : Finset G.ConnectedComponent := (Finset.univ.erase c₁).erase c₂
  have hc₁_R : c₁ ∉ R := fun h ↦ (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have hc₂_R : c₂ ∉ R := fun h ↦ (mem_erase.mp h).1 rfl
  have huniv_eq : insert c₁ (insert c₂ R) = Finset.univ := by
    ext c; simp only [R, mem_insert, mem_erase, mem_univ, and_true]; tauto
  have hsum_split : ∀ f : G.ConnectedComponent → ℕ,
      ∑ c : G.ConnectedComponent, f c = f c₁ + f c₂ + ∑ c ∈ R, f c := fun f ↦ by
    rw [← huniv_eq, sum_insert (by simp [hne, hc₁_R]), sum_insert hc₂_R, add_assoc]
  have hRest_eq : ∀ c ∈ R, ns' c = Fintype.card c := fun c hc ↦ by
    simp [ns', (mem_erase.mp (mem_erase.mp hc).2).1, (mem_erase.mp hc).1]
  have hcomp_card : ∑ c : G.ConnectedComponent, Fintype.card c = Fintype.card V := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr G.verticesEquivSigmaConnectedComponent.symm
  have hcard_ns' : Fintype.card (Σ c, Fin (ns' c)) = Fintype.card V := by
    rw [card_cliqueUnion_verts, hsum_split, ← hcomp_card, hsum_split, sum_congr rfl hRest_eq]
    have hns1 : ns' c₁ = n₁ := by simp [ns']
    have hns2 : ns' c₂ = n₂ := by simp [ns', hne.symm]
    omega
  let eqv := Fintype.equivOfCardEq hcard_ns'
  let isoG' : cliqueUnion ns' ≃g (cliqueUnion ns').map eqv.toEmbedding :=
    Iso.map eqv (cliqueUnion ns')
  have hle_ext := hG.2 ((free_congr .refl isoG').mp (free_doubleStar_cliqueUnion hns'_le))
  have hG'_edges : #((cliqueUnion ns').map eqv.toEmbedding).edgeFinset =
      ∑ c : G.ConnectedComponent, (ns' c).choose 2 := by
    rw [← isoG'.card_edgeFinset_eq, card_edgeFinset_cliqueUnion]
  have hG_edges : #G.edgeFinset = ∑ c : G.ConnectedComponent, (Fintype.card c).choose 2 := by
    rw [card_edgeFinset_eq_sum_connectedComponent G]
    refine sum_congr rfl fun c _ ↦ ?_
    have hc_eq : #c.toSimpleGraph.edgeFinset = #(⊤ : SimpleGraph c).edgeFinset := by
      congr 1; ext e; simp [htop c]
    rw [hc_eq, card_edgeFinset_top_eq_card_choose_two]
  rw [hG_edges, hsum_split, hG'_edges, hsum_split,
    sum_congr rfl fun c hc ↦ congrArg (·.choose 2) (hRest_eq c hc),
    show ns' c₁ = n₁ by simp [ns'], show ns' c₂ = n₂ by simp [ns', hne.symm]] at hle_ext
  omega

private lemma iso_cliquePlusClique_of_components {V : Type*} [Fintype V] {G : SimpleGraph V}
    {m p q : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = p * m + q) (hq : q < m)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c]
    (hle : ∀ c : G.ConnectedComponent, Fintype.card c ≤ m)
    (htop : ∀ c : G.ConnectedComponent, c.toSimpleGraph = ⊤)
    (hrem_le : (Finset.univ.filter fun c : G.ConnectedComponent ↦ Fintype.card c < m).card ≤ 1) :
    Nonempty (G ≃g cliquePlusClique p m q) := by
  classical
  have hadj_iff : ∀ u v : V,
      G.Adj u v ↔ u ≠ v ∧ G.connectedComponentMk u = G.connectedComponentMk v := fun u v ↦ by
    refine ⟨fun huv ↦ ⟨huv.ne, ConnectedComponent.connectedComponentMk_eq_of_adj huv⟩,
      fun ⟨hne, heq⟩ ↦ ?_⟩
    have hvmem : v ∈ G.connectedComponentMk u := heq.symm
    have hadj : (G.connectedComponentMk u).toSimpleGraph.Adj ⟨u, rfl⟩ ⟨v, hvmem⟩ := by
      rw [htop (G.connectedComponentMk u)]; exact fun h ↦ hne (congrArg Subtype.val h)
    exact ((G.connectedComponentMk u).toSimpleGraph_adj rfl hvmem).mp hadj
  let fullSet := Finset.univ.filter fun c : G.ConnectedComponent ↦ Fintype.card c = m
  let remSet := Finset.univ.filter fun c : G.ConnectedComponent ↦ Fintype.card c < m
  change remSet.card ≤ 1 at hrem_le
  have hdisj : Disjoint fullSet remSet := Finset.disjoint_left.mpr fun c hf hr ↦ by
    have := (mem_filter.mp hf).2; have := (mem_filter.mp hr).2; omega
  have hunion : fullSet ∪ remSet = Finset.univ := by
    ext c; simp only [fullSet, remSet, mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := hle c; omega
  have hsplit : fullSet.card * m + ∑ c ∈ remSet, Fintype.card c = p * m + q := by
    have hcomp_card : ∑ c : G.ConnectedComponent, Fintype.card c = Fintype.card V :=
      Fintype.card_sigma.symm.trans (Fintype.card_congr G.verticesEquivSigmaConnectedComponent.symm)
    rw [← hcard, ← hcomp_card, ← hunion, sum_union hdisj,
      show ∑ c ∈ fullSet, Fintype.card c = fullSet.card * m from
        (sum_congr rfl fun c hc ↦ (mem_filter.mp hc).2).trans (by simp [fullSet])]
  have hrem_card_eq : ∀ c ∈ remSet, Fintype.card c = q := fun c hc ↦ by
    have hsing : remSet = {c} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc) hrem_le).symm
    rw [hsing, sum_singleton] at hsplit
    have hmod1 : (fullSet.card * m + Fintype.card c) % m = Fintype.card c := by
      rw [mul_comm fullSet.card m, Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_filter.mp hc).2]
    have hmod2 : (p * m + q) % m = q := by rw [mul_comm p m, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
    rw [hsplit, hmod2] at hmod1; exact hmod1.symm
  have hfull_card : fullSet.card = p := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrem_le with h0 | h1
    · rw [card_eq_zero.mp h0, sum_empty, add_zero] at hsplit
      have hdiv1 : fullSet.card * m / m = fullSet.card := Nat.mul_div_cancel _ hm
      have hdiv2 : (p * m + q) / m = p := by
        rw [mul_comm p m, Nat.mul_add_div hm, Nat.div_eq_of_lt hq, add_zero]
      rw [hsplit, hdiv2] at hdiv1; exact hdiv1.symm
    · obtain ⟨c₀, hc₀⟩ := card_eq_one.mp h1
      have hcq := hrem_card_eq c₀ (by rw [hc₀]; exact mem_singleton_self c₀)
      rw [hc₀, sum_singleton, hcq] at hsplit
      exact Nat.eq_of_mul_eq_mul_right hm (by omega)
  let eFull : {c : G.ConnectedComponent // c ∈ fullSet} ≃ Fin p :=
    Fintype.equivFinOfCardEq (by simp [hfull_card])
  let eComp : ∀ c : G.ConnectedComponent, c ≃ Fin (Fintype.card c) := fun c ↦ Fintype.equivFin c
  let toFun : V → (Σ _ : Fin p, Fin m) ⊕ Fin q := fun u ↦
    let c := G.connectedComponentMk u
    if hc : c ∈ fullSet then
      .inl ⟨eFull ⟨c, hc⟩, Fin.cast (mem_filter.mp hc).2 (eComp c ⟨u, rfl⟩)⟩
    else
      .inr (Fin.cast (hrem_card_eq c ((mem_union.mp (hunion.symm ▸ mem_univ c)).resolve_left hc))
        (eComp c ⟨u, rfl⟩))
  have hsub_inj : ∀ {u v : V} (c : G.ConnectedComponent) (hu : u ∈ c) (hv : v ∈ c),
      (eComp c ⟨u, hu⟩).1 = (eComp c ⟨v, hv⟩).1 → u = v := fun c _ _ hval ↦
    congrArg Subtype.val ((eComp c).injective (Fin.ext hval))
  have hinj : Function.Injective toFun := fun u v huv ↦ by
    dsimp only [toFun] at huv
    by_cases hcu : G.connectedComponentMk u ∈ fullSet <;>
      by_cases hcv : G.connectedComponentMk v ∈ fullSet
    · simp only [hcu, hcv, ↓reduceDIte, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq] at huv
      have hc : G.connectedComponentMk u = G.connectedComponentMk v :=
        congrArg Subtype.val (eFull.injective huv.1)
      have hval : (eComp (G.connectedComponentMk u) ⟨u, rfl⟩).1 =
          (eComp (G.connectedComponentMk v) ⟨v, rfl⟩).1 := by simpa using congrArg Fin.val huv.2
      have hvmem : v ∈ G.connectedComponentMk u := hc.symm
      have hsame : (eComp (G.connectedComponentMk v) ⟨v, rfl⟩).1 =
          (eComp (G.connectedComponentMk u) ⟨v, hvmem⟩).1 := by revert hvmem; rw [hc]; intro _; rfl
      exact hsub_inj (G.connectedComponentMk u) rfl hvmem (hval.trans hsame)
    · simp only [hcu, hcv, ↓reduceDIte, reduceCtorEq] at huv
    · simp only [hcu, hcv, ↓reduceDIte, reduceCtorEq] at huv
    · simp only [hcu, hcv, ↓reduceDIte, Sum.inr.injEq] at huv
      have hru := (mem_union.mp (hunion.symm ▸ mem_univ _)).resolve_left hcu
      have hrv := (mem_union.mp (hunion.symm ▸ mem_univ _)).resolve_left hcv
      have hsing := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hru) hrem_le).symm
      have hc : G.connectedComponentMk u = G.connectedComponentMk v :=
        (mem_singleton.mp (hsing ▸ hrv)).symm
      have hval : (eComp (G.connectedComponentMk u) ⟨u, rfl⟩).1 =
          (eComp (G.connectedComponentMk v) ⟨v, rfl⟩).1 := by simpa using congrArg Fin.val huv
      have hvmem : v ∈ G.connectedComponentMk u := hc.symm
      have hsame : (eComp (G.connectedComponentMk v) ⟨v, rfl⟩).1 =
          (eComp (G.connectedComponentMk u) ⟨v, hvmem⟩).1 := by revert hvmem; rw [hc]; intro _; rfl
      exact hsub_inj (G.connectedComponentMk u) rfl hvmem (hval.trans hsame)
  refine ⟨{ toEquiv := Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr
              ⟨hinj, by rw [hcard, card_verts_cliquePlusClique]⟩)
            map_rel_iff' := fun {u v} ↦ ?_ }⟩
  change (cliquePlusClique p m q).Adj (toFun u) (toFun v) ↔ G.Adj u v
  rw [hadj_iff]; dsimp only [toFun]
  by_cases hcu : G.connectedComponentMk u ∈ fullSet <;>
    by_cases hcv : G.connectedComponentMk v ∈ fullSet
  · simp only [hcu, hcv, ↓reduceDIte, cliquePlusClique_adj_inl]
    refine ⟨fun ⟨hne_pair, hi⟩ ↦ ⟨fun h ↦ hne_pair (by subst h; rfl),
      congrArg Subtype.val (eFull.injective hi)⟩, fun ⟨hne_uv, hc⟩ ↦ ⟨fun hpair ↦ hne_uv ?_,
        congrArg eFull (Subtype.ext hc)⟩⟩
    apply hinj; dsimp only [toFun]; simp only [hcu, hcv, ↓reduceDIte]; exact congrArg Sum.inl hpair
  · simp only [hcu, hcv, ↓reduceDIte, not_cliquePlusClique_adj_inl_inr, false_iff, not_and]
    exact fun _ hc ↦ hcv (hc ▸ hcu)
  · simp only [hcu, hcv, ↓reduceDIte, not_cliquePlusClique_adj_inr_inl, false_iff, not_and]
    exact fun _ hc ↦ hcu (hc.symm ▸ hcv)
  · simp only [hcu, hcv, ↓reduceDIte, cliquePlusClique_adj_inr]
    have hru := (mem_union.mp (hunion.symm ▸ mem_univ _)).resolve_left hcu
    have hrv := (mem_union.mp (hunion.symm ▸ mem_univ _)).resolve_left hcv
    have hsing := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hru) hrem_le).symm
    have hc : G.connectedComponentMk u = G.connectedComponentMk v :=
      (mem_singleton.mp (hsing ▸ hrv)).symm
    refine ⟨fun hne_r ↦ ⟨fun h ↦ hne_r (by subst h; rfl), hc⟩, fun ⟨hne_uv, _⟩ hr ↦ hne_uv ?_⟩
    apply hinj; dsimp only [toFun]; simp only [hcu, hcv, ↓reduceDIte]; exact congrArg Sum.inr hr

private lemma nonempty_iso_cliquePlusClique_of_isExtremal {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n a b p q : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hn : a + b + 1 ≤ n) (hcard : Fintype.card V = n) (hpq : n = p * (a + b + 1) + q)
    (hq_bound : q ≤ a + b) (hq : q = 0 ∨ q = 1 ∨ q = a + b)
    (hG : G.IsExtremal (doubleStar a b).Free) :
    Nonempty (G ≃g cliquePlusClique p (a + b + 1) q) := by
  classical
  have hlow_ext := cliquePlusClique_le_extremalNumber_doubleStar (a := a) (b := b)
    (le_rfl : a + b + 1 ≤ a + b + 1) (by omega) hpq
  have hedge_G : p * (a + b + 1).choose 2 + q.choose 2 ≤ #G.edgeFinset := by
    have hex := card_edgeFinset_of_isExtremal_free hG; rw [hcard] at hex; omega
  have htwo_M := two_mul_choose_two_add (a + b + 1)
  have htwo_q := two_mul_choose_two_add q
  have h2low : p * (a + b + 1) * (a + b) + q * (q - 1) ≤ 2 * #G.edgeFinset := by
    have hq_sq : 2 * q.choose 2 = q * (q - 1) := by
      rcases (by omega : q = 0 ∨ 1 ≤ q) with rfl | hq1
      · simp
      · have hsub : q * (q - 1) + q = q * q := by rw [← mul_add_one, Nat.sub_add_cancel hq1]
        omega
    nlinarith only [hedge_G, htwo_M, hq_sq]
  have hmax := (lem_maxdegree hab (by omega : b + 1 ≤ Fintype.card V) hG).2
  have hle_comp : ∀ c : G.ConnectedComponent, Fintype.card c ≤ a + b + 1 := by
    rcases hq with rfl | hq_pos
    · intro c
      have hsum_le : ∑ v : V, G.degree v ≤ n * (a + b) :=
        (sum_le_sum fun v _ ↦ (G.degree_le_maxDegree v).trans hmax).trans (by simp [hcard])
      have hhand := G.sum_degrees_eq_twice_card_edges
      have hn0 : n = p * (a + b + 1) := by omega
      have hsum_eq : ∑ v : V, G.degree v = ∑ _v : V, (a + b) := by
        simp only [sum_const, card_univ, hcard, smul_eq_mul]
        nlinarith only [h2low, hsum_le, hhand, hn0]
      have hdeg_eq : ∀ v : V, G.degree v = a + b := fun v ↦ by_contra fun hne ↦ by
        have := sum_lt_sum (fun w _ ↦ (G.degree_le_maxDegree w).trans hmax)
          ⟨v, mem_univ v, lt_of_le_of_ne ((G.degree_le_maxDegree v).trans hmax) hne⟩
        omega
      have hcomp := (lem_maxdegree_component ha hab hG (hdeg_eq c.nonempty_supp.some)).1
      have hmk : G.connectedComponentMk c.nonempty_supp.some = c :=
        c.nonempty_supp.some_mem
      rw [hmk, Nat.card_eq_fintype_card] at hcomp
      omega
    · intro c₀; by_contra hgt
      have hn₀ : a + b + 2 ≤ Fintype.card c₀ := by omega
      have hc₀_raw := isExtremal_toSimpleGraph_connectedComponent hG c₀
      have hc₀_ext : c₀.toSimpleGraph.IsExtremal (doubleStar a b).Free := by
        convert hc₀_raw
      have hmax₀ := maxDegree_le_of_connected_of_isExtremal_doubleStar ha hab hn₀
        c₀.connected_toSimpleGraph hc₀_ext
      have h2c₀ : 2 * #c₀.toSimpleGraph.edgeFinset ≤ Fintype.card c₀ * (a + b - 1) :=
        (sum_degrees_le_card_mul_maxDegree c₀.toSimpleGraph).trans (Nat.mul_le_mul_left _ hmax₀)
      have h2c_all : ∀ c : G.ConnectedComponent,
          2 * #c.toSimpleGraph.edgeFinset ≤ Fintype.card c * (a + b) := fun c ↦ by
        have hc_raw := isExtremal_toSimpleGraph_connectedComponent hG c
        have hc_ext : c.toSimpleGraph.IsExtremal (doubleStar a b).Free := by
          convert hc_raw
        exact (sum_degrees_le_card_mul_maxDegree c.toSimpleGraph).trans (Nat.mul_le_mul_left _
          (lem_maxdegree_upper hab hc_ext))
      have hcomp_card : ∑ c : G.ConnectedComponent, Fintype.card c = n := by
        rw [← hcard, ← Fintype.card_sigma]
        exact Fintype.card_congr G.verticesEquivSigmaConnectedComponent.symm
      let R := Finset.univ.erase c₀
      have hsplit_e : 2 * #G.edgeFinset =
          2 * #c₀.toSimpleGraph.edgeFinset + ∑ c ∈ R, 2 * #c.toSimpleGraph.edgeFinset := by
        rw [card_edgeFinset_eq_sum_connectedComponent G, mul_sum]
        exact (add_sum_erase Finset.univ
          (fun c : G.ConnectedComponent ↦ 2 * #c.toSimpleGraph.edgeFinset) (mem_univ c₀)).symm
      have hsplit_n : Fintype.card c₀ + ∑ c ∈ R, Fintype.card c = n := by
        rw [← hcomp_card]
        exact add_sum_erase Finset.univ (fun c : G.ConnectedComponent ↦ Fintype.card c)
          (mem_univ c₀)
      have hR_le : ∑ c ∈ R, 2 * #c.toSimpleGraph.edgeFinset ≤
          (∑ c ∈ R, Fintype.card c) * (a + b) :=
        (sum_le_sum fun c _ ↦ h2c_all c).trans (sum_mul _ _ _).symm.le
      have hident : Fintype.card c₀ * (a + b - 1) + Fintype.card c₀ =
          Fintype.card c₀ * (a + b) := by rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
      have hq_id : q * (a + b) = q * (q - 1) + (a + b) := by
        rcases hq_pos with rfl | rfl; · simp
        · symm; rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
      nlinarith only [h2low, hsplit_e, h2c₀, hR_le, hsplit_n, hident, hpq, hq_id, hn₀]
  have htop_comp : ∀ c : G.ConnectedComponent, c.toSimpleGraph = ⊤ := fun c ↦ by
    have hc_raw := isExtremal_toSimpleGraph_connectedComponent hG c
    have hc_ext : c.toSimpleGraph.IsExtremal (doubleStar a b).Free := by
      convert hc_raw
    exact (hc_ext.le_iff_eq (free_doubleStar_of_card_le _ (hle_comp c))).mp le_top
  exact iso_cliquePlusClique_of_components (by omega) (hcard.trans hpq) (by omega)
    hle_comp htop_comp (card_filter_lt_le_one_of_isExtremal hG hle_comp htop_comp)

/-- Exact Turán number $\mathrm{ex}(n, S_{a,b}) = p \binom{a+b+1}{2} + \binom{q}{2}$ for
$1 \le a < b$ and $n = p(a + b + 1) + q \ge a + b + 1$ at boundary remainders
$q \in \{0, 1, a + b\}$. -/
theorem thm_general_extremalNumber {n a b p q : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hn : a + b + 1 ≤ n) (hpq : n = p * (a + b + 1) + q) (hq_bound : q ≤ a + b)
    (hq : q = 0 ∨ q = 1 ∨ q = a + b) :
    extremalNumber n (doubleStar a b) = p * (a + b + 1).choose 2 + q.choose 2 := by
  obtain ⟨G₀, hdec, hG₀⟩ := exists_isExtremal_free (V := Fin n) (doubleStar_ne_bot a b)
  let _ := hdec
  obtain ⟨iso⟩ := nonempty_iso_cliquePlusClique_of_isExtremal ha hab hn
    (Fintype.card_fin n) hpq hq_bound hq hG₀
  have hex := card_edgeFinset_of_isExtremal_free hG₀
  rw [Fintype.card_fin] at hex
  rw [← hex, iso.card_edgeFinset_eq, card_edgeFinset_cliquePlusClique]

/-- Uniqueness up to graph isomorphism of the extremal graph $p K_{a+b+1} \cup K_q$ for
$1 \le a < b$ and $n = p(a + b + 1) + q \ge a + b + 1$ when $q \in \{0, 1, a + b\}$. -/
theorem thm_general_unique {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n a b p q : ℕ} (ha : 1 ≤ a) (hab : a < b) (hn : a + b + 1 ≤ n) (hcard : Fintype.card V = n)
    (hpq : n = p * (a + b + 1) + q) (hq_bound : q ≤ a + b)
    (hq : q = 0 ∨ q = 1 ∨ q = a + b) :
    G.IsExtremal (doubleStar a b).Free ↔ Nonempty (G ≃g cliquePlusClique p (a + b + 1) q) := by
  refine ⟨nonempty_iso_cliquePlusClique_of_isExtremal ha hab hn hcard hpq hq_bound hq,
    fun ⟨e⟩ ↦ ?_⟩
  rw [isExtremal_free_iff, hcard, thm_general_extremalNumber ha hab hn hpq hq_bound hq]
  exact ⟨(free_congr .refl e.symm).mp (free_doubleStar_cliquePlusClique le_rfl (by omega)),
    e.card_edgeFinset_eq.trans (card_edgeFinset_cliquePlusClique p (a + b + 1) q)⟩

/-- Combined exact Turán number and extremal graph uniqueness for $S_{a,b}$ when $1 \le a < b$,
$n = p(a + b + 1) + q \ge a + b + 1$, and $q \in \{0, 1, a + b\}$. -/
theorem thm_general {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n a b p q : ℕ} (ha : 1 ≤ a) (hab : a < b) (hn : a + b + 1 ≤ n) (hcard : Fintype.card V = n)
    (hpq : n = p * (a + b + 1) + q) (hq_bound : q ≤ a + b)
    (hq : q = 0 ∨ q = 1 ∨ q = a + b) :
    extremalNumber n (doubleStar a b) = p * (a + b + 1).choose 2 + q.choose 2 ∧
      (G.IsExtremal (doubleStar a b).Free ↔ Nonempty (G ≃g cliquePlusClique p (a + b + 1) q)) :=
  ⟨thm_general_extremalNumber ha hab hn hpq hq_bound hq,
    thm_general_unique ha hab hn hcard hpq hq_bound hq⟩

/-- Counterexample showing `1 ≤ a` is required in `thm_general`: at `a = 0, b = 2, n = 4`
(`p = 1, q = 1`), `cycleGraph 4` is extremal `(doubleStar 0 2)`-free with `4 > 3` edges and is
not isomorphic to `cliquePlusClique 1 3 1`. -/
theorem thm_general_counterexample_a_zero :
    (cycleGraph 4).IsExtremal (doubleStar 0 2).Free ∧
      1 * (0 + 2 + 1).choose 2 + (1 : ℕ).choose 2 < extremalNumber 4 (doubleStar 0 2) ∧
      ¬ Nonempty (cycleGraph 4 ≃g cliquePlusClique 1 (0 + 2 + 1) 1) := by
  have hext := lem_maxdegree_part_ii_counterexample_a_zero.1
  have hdegC4 : ∀ v : Fin 4, (cycleGraph 4).degree v = 2 := fun v ↦
    cycleGraph_degree_three_le (n := 1) (v := v)
  have hcardC4 : #(cycleGraph 4).edgeFinset = 4 := by
    have hhand := (cycleGraph 4).sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : Fin 4, (cycleGraph 4).degree v = 8 := by simp [hdegC4]
    omega
  have hex_eq : extremalNumber 4 (doubleStar 0 2) = 4 := by
    have h := card_edgeFinset_of_isExtremal_free hext; rw [Fintype.card_fin] at h; omega
  have hchoose : 1 * (0 + 2 + 1).choose 2 + (1 : ℕ).choose 2 = 3 := by decide
  refine ⟨hext, by omega, fun ⟨iso⟩ ↦ ?_⟩
  have hcard_iso := iso.card_edgeFinset_eq
  rw [hcardC4, card_edgeFinset_cliquePlusClique, hchoose] at hcard_iso; omega

/-! ### 2. Explicit General Construction $H$ and Concave Quadratic Edge Gap -/

/-- Explicit threshold $B_0(a) = 2a^3$ above which the general connected $S_{a,b}$-free
construction `generalGraphH a b q` strictly outperforms both the near $b$-regular graph and
$K_{a+b+1} \cup K_q$ across all $b - 2a + 3 \le q \le b - a + 1$. -/
def generalThresholdB (a : ℕ) : ℕ := 2 * a ^ 3

theorem generalThresholdB_def : generalThresholdB = fun a ↦ 2 * a ^ 3 := by rfl

@[simp] theorem generalThresholdB_apply (a : ℕ) : generalThresholdB a = 2 * a ^ 3 := by rfl

/-- Active neighborhood cardinality $s = \lceil (k + 2)(b - k - 1) / (a - 1) \rceil$ in
`generalGraphH a b q`, where $k = b - a - q$ so $k + 2 = b + 2 - a - q$ and
$b - k - 1 = a + q - 1$. -/
def generalActiveCard (a b q : ℕ) : ℕ :=
  ((b + 2 - a - q) * (a + q - 1) + (a - 2)) / (a - 1)

theorem generalActiveCard_def :
    generalActiveCard = fun a b q ↦ ((b + 2 - a - q) * (a + q - 1) + (a - 2)) / (a - 1) := by rfl

@[simp] theorem generalActiveCard_apply (a b q : ℕ) :
    generalActiveCard a b q = ((b + 2 - a - q) * (a + q - 1) + (a - 2)) / (a - 1) := by rfl

/-- Complement degree $d_\ast \in \{r + 1, r + 2\}$ of $v_s$ inside $\{v_1, \dots, v_s\}$, chosen
so $(s - 1)a + d_\ast$ is even, where $r = (k + 2)(b - k - 1) - (s - 1)(a - 1)$. -/
def generalComplDeg (a b q : ℕ) : ℕ :=
  let s := generalActiveCard a b q
  let r := (b + 2 - a - q) * (a + q - 1) - (s - 1) * (a - 1)
  if ((s - 1) * a + (r + 1)) % 2 = 0 then r + 1 else r + 2

theorem generalComplDeg_def : generalComplDeg = fun a b q ↦
    let s := generalActiveCard a b q
    let r := (b + 2 - a - q) * (a + q - 1) - (s - 1) * (a - 1)
    if ((s - 1) * a + (r + 1)) % 2 = 0 then r + 1 else r + 2 := by rfl

theorem generalComplDeg_apply (a b q : ℕ) : generalComplDeg a b q =
    let s := generalActiveCard a b q
    let r := (b + 2 - a - q) * (a + q - 1) - (s - 1) * (a - 1)
    if ((s - 1) * a + (r + 1)) % 2 = 0 then r + 1 else r + 2 := by rfl

/-- Complement-edge relation on $\{v_1, \dots, v_s\}$ obtained from `hararyGraph a (s - 1)` by
deleting $\lfloor d_\ast / 2 \rfloor$ disjoint consecutive cycle edges and joining $v_s$ to the
resulting $d_\ast$ vertices. -/
def generalMidComplRel (a b q : ℕ) (i j : Fin (generalActiveCard a b q)) : Prop :=
  let s := generalActiveCard a b q
  let dStar := generalComplDeg a b q
  let h := dStar / 2
  if hi : i.1 < s - 1 then
    if hj : j.1 < s - 1 then
      (hararyGraph a (s - 1)).Adj ⟨i.1, hi⟩ ⟨j.1, hj⟩ ∧
        ¬ (i.1 < 2 * h ∧ j.1 < 2 * h ∧ i.1 / 2 = j.1 / 2)
    else i.1 < 2 * h ∨ (dStar % 2 = 1 ∧ i.1 = s - 2)
  else if j.1 < s - 1 then j.1 < 2 * h ∨ (dStar % 2 = 1 ∧ j.1 = s - 2) else False

theorem generalMidComplRel_def (a b q : ℕ) : generalMidComplRel a b q = fun i j ↦
    let s := generalActiveCard a b q
    let dStar := generalComplDeg a b q
    let h := dStar / 2
    if hi : i.1 < s - 1 then
      if hj : j.1 < s - 1 then
        (hararyGraph a (s - 1)).Adj ⟨i.1, hi⟩ ⟨j.1, hj⟩ ∧
          ¬ (i.1 < 2 * h ∧ j.1 < 2 * h ∧ i.1 / 2 = j.1 / 2)
      else i.1 < 2 * h ∨ (dStar % 2 = 1 ∧ i.1 = s - 2)
    else if j.1 < s - 1 then j.1 < 2 * h ∨ (dStar % 2 = 1 ∧ j.1 = s - 2) else False := by rfl

/-- Decidability of `generalMidComplRel`. -/
instance instDecidableGeneralMidComplRel (a b q : ℕ)
    (i j : Fin (generalActiveCard a b q)) : Decidable (generalMidComplRel a b q i j) := by
  rw [generalMidComplRel_def]; dsimp only; infer_instance

private lemma generalMidComplRel_symm (a b q : ℕ) (i j : Fin (generalActiveCard a b q)) :
    generalMidComplRel a b q i j → generalMidComplRel a b q j i := by
  rw [generalMidComplRel_def]; dsimp only
  by_cases hi : i.1 < generalActiveCard a b q - 1 <;>
    by_cases hj : j.1 < generalActiveCard a b q - 1
  · simp only [hi, hj, ↓reduceDIte]
    exact fun ⟨hadj, hnot⟩ ↦ ⟨hadj.symm, fun ⟨h1, h2, h3⟩ ↦ hnot ⟨h2, h1, h3.symm⟩⟩
  all_goals simp only [hi, hj, ↓reduceDIte, ↓reduceIte]; exact id

private lemma generalMidComplRel_irrefl (a b q : ℕ) (i : Fin (generalActiveCard a b q)) :
    ¬ generalMidComplRel a b q i i := by
  rw [generalMidComplRel_def]; dsimp only
  by_cases hi : i.1 < generalActiveCard a b q - 1
  · simp only [hi, ↓reduceDIte]; exact fun ⟨hadj, _⟩ ↦ (hararyGraph a _).loopless.irrefl _ hadj
  · simp only [hi, ↓reduceDIte, ↓reduceIte]; exact not_false

/-- Internal graph induced on the active neighborhood $\{v_1, \dots, v_s\}$ in
`generalGraphH a b q`, constructed as the complement of `generalMidComplRel a b q`. -/
def generalMidGraph (a b q : ℕ) : SimpleGraph (Fin (generalActiveCard a b q)) where
  Adj i j := i ≠ j ∧ ¬ generalMidComplRel a b q i j
  symm.symm i j h := ⟨h.1.symm, fun hc ↦ h.2 (generalMidComplRel_symm a b q j i hc)⟩
  loopless.irrefl _ h := h.1 rfl

theorem generalMidGraph_def (a b q : ℕ) :
    (generalMidGraph a b q).Adj = fun i j ↦ i ≠ j ∧ ¬ generalMidComplRel a b q i j := by rfl

/-- Decidable adjacency for `generalMidGraph a b q`. -/
instance instDecidableRelGeneralMidGraphAdj (a b q : ℕ) :
    DecidableRel (generalMidGraph a b q).Adj := by
  rw [generalMidGraph_def]; exact fun _ _ ↦ inferInstance

@[simp] theorem generalMidGraph_adj {a b q : ℕ} {i j : Fin (generalActiveCard a b q)} :
    (generalMidGraph a b q).Adj i j ↔ i ≠ j ∧ ¬ generalMidComplRel a b q i j := by rfl

/-- General connected $S_{a,b}$-free graph $H$ on $n = a + b + 1 + q$ vertices partitioned into
inactive full-degree vertices $\{v_0, v_{s+1}, \dots, v_{b+1}\}$ (`Fin (b + 2 - s)`), active
neighborhood vertices $\{v_1, \dots, v_s\}$ (`Fin s`), and distance-$2$ clique
$V_2 = \{u_1, \dots, u_{b-k-1}\}$ (`Fin (a + q - 1)`). -/
def generalGraphH (a b q : ℕ) :
    SimpleGraph ((Fin (b + 2 - generalActiveCard a b q) ⊕ Fin (generalActiveCard a b q)) ⊕
      Fin (a + q - 1)) where
  Adj u v := match u, v with
    | .inl (.inl x), .inl (.inl y) => x ≠ y
    | .inl (.inl _), .inl (.inr _) | .inl (.inr _), .inl (.inl _) => True
    | .inl (.inl _), .inr _ | .inr _, .inl (.inl _) => False
    | .inl (.inr i), .inl (.inr j) => (generalMidGraph a b q).Adj i j
    | .inl (.inr i), .inr j | .inr j, .inl (.inr i) =>
        ∃ t ∈ Finset.range ((b + 2 - a - q) * (a + q - 1)),
          t / (a - 1) = i.1 ∧ t % (a + q - 1) = j.1
    | .inr j, .inr k => j ≠ k
  symm.symm u v := by
    rcases u with (x | i) | j <;> rcases v with (y | i') | k <;>
      first | exact Ne.symm | simp [SimpleGraph.adj_comm]
  loopless.irrefl u := by rcases u with (x | i) | j <;> simp

theorem generalGraphH_def (a b q : ℕ) :
    (generalGraphH a b q).Adj = fun u v ↦ match u, v with
      | .inl (.inl x), .inl (.inl y) => x ≠ y
      | .inl (.inl _), .inl (.inr _) | .inl (.inr _), .inl (.inl _) => True
      | .inl (.inl _), .inr _ | .inr _, .inl (.inl _) => False
      | .inl (.inr i), .inl (.inr j) => (generalMidGraph a b q).Adj i j
      | .inl (.inr i), .inr j | .inr j, .inl (.inr i) =>
          ∃ t ∈ Finset.range ((b + 2 - a - q) * (a + q - 1)),
            t / (a - 1) = i.1 ∧ t % (a + q - 1) = j.1
      | .inr j, .inr k => j ≠ k := by rfl

/-- Decidable adjacency for `generalGraphH a b q`. -/
instance instDecidableRelGeneralGraphHAdj (a b q : ℕ) :
    DecidableRel (generalGraphH a b q).Adj := by
  rw [generalGraphH_def]; intro u v
  rcases u with (x | i) | j <;> rcases v with (y | i') | k <;> dsimp only <;> infer_instance

@[simp] theorem generalGraphH_adj_inl_inl {a b q : ℕ}
    {x y : Fin (b + 2 - generalActiveCard a b q)} :
    (generalGraphH a b q).Adj (.inl (.inl x)) (.inl (.inl y)) ↔ x ≠ y := by rfl

@[simp] theorem generalGraphH_adj_inl_inl_inl_inr (a b q : ℕ)
    (x : Fin (b + 2 - generalActiveCard a b q)) (i : Fin (generalActiveCard a b q)) :
    (generalGraphH a b q).Adj (.inl (.inl x)) (.inl (.inr i)) := by trivial

@[simp] theorem generalGraphH_adj_inl_inr_inl_inl (a b q : ℕ)
    (i : Fin (generalActiveCard a b q)) (x : Fin (b + 2 - generalActiveCard a b q)) :
    (generalGraphH a b q).Adj (.inl (.inr i)) (.inl (.inl x)) := by trivial

@[simp] theorem not_generalGraphH_adj_inl_inl_inr (a b q : ℕ)
    (x : Fin (b + 2 - generalActiveCard a b q)) (j : Fin (a + q - 1)) :
    ¬ (generalGraphH a b q).Adj (.inl (.inl x)) (.inr j) := id

@[simp] theorem not_generalGraphH_adj_inr_inl_inl (a b q : ℕ)
    (j : Fin (a + q - 1)) (x : Fin (b + 2 - generalActiveCard a b q)) :
    ¬ (generalGraphH a b q).Adj (.inr j) (.inl (.inl x)) := id

@[simp] theorem generalGraphH_adj_inl_inr {a b q : ℕ} {i j : Fin (generalActiveCard a b q)} :
    (generalGraphH a b q).Adj (.inl (.inr i)) (.inl (.inr j)) ↔
      (generalMidGraph a b q).Adj i j := by rfl

@[simp] theorem generalGraphH_adj_inl_inr_inr {a b q : ℕ}
    {i : Fin (generalActiveCard a b q)} {j : Fin (a + q - 1)} :
    (generalGraphH a b q).Adj (.inl (.inr i)) (.inr j) ↔
      ∃ t ∈ Finset.range ((b + 2 - a - q) * (a + q - 1)),
        t / (a - 1) = i.1 ∧ t % (a + q - 1) = j.1 := by rfl

@[simp] theorem generalGraphH_adj_inr_inl_inr {a b q : ℕ}
    {j : Fin (a + q - 1)} {i : Fin (generalActiveCard a b q)} :
    (generalGraphH a b q).Adj (.inr j) (.inl (.inr i)) ↔
      ∃ t ∈ Finset.range ((b + 2 - a - q) * (a + q - 1)),
        t / (a - 1) = i.1 ∧ t % (a + q - 1) = j.1 := by rfl

@[simp] theorem generalGraphH_adj_inr {a b q : ℕ} {j k : Fin (a + q - 1)} :
    (generalGraphH a b q).Adj (.inr j) (.inr k) ↔ j ≠ k := by rfl

/-! ### 3. Parameter Estimates, Bipartite Cross Degrees, and Internal Degrees -/

private lemma param_bounds {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1) :
    2 * a + 5 ≤ generalActiveCard a b q ∧ generalActiveCard a b q ≤ b - a + 2 ∧
      (generalActiveCard a b q - 1) * (a - 1) < (b + 2 - a - q) * (a + q - 1) ∧
      (b + 2 - a - q) * (a + q - 1) ≤ generalActiveCard a b q * (a - 1) ∧
      1 ≤ b + 2 - a - q ∧ b + 2 - a - q ≤ a - 1 ∧ a + 2 ≤ a + q - 1 := by
  rw [generalThresholdB_apply] at hb
  have hb_lin : 6 * a ≤ b ∧ (2 * a + 5) * (a - 1) ≤ 2 * a ^ 3 := by
    obtain ⟨t, rfl⟩ : ∃ t, a = t + 3 := ⟨a - 3, by omega⟩
    rw [show t + 3 - 1 = t + 2 by omega]
    have h1 : 2 * (t + 3) ^ 3 = 6 * (t + 3) + (2 * t ^ 3 + 18 * t ^ 2 + 48 * t + 36) := by ring
    have h2 : 2 * (t + 3) ^ 3 =
        (2 * (t + 3) + 5) * (t + 2) + (2 * t ^ 3 + 16 * t ^ 2 + 39 * t + 32) := by ring
    exact ⟨by omega, by omega⟩
  have hk₁ : 1 ≤ b + 2 - a - q := by omega
  have hE_lo : b - a + 2 ≤ (b + 2 - a - q) * (a + q - 1) :=
    (by omega : b - a + 2 ≤ 1 * (a + q - 1)).trans (Nat.mul_le_mul_right _ hk₁)
  have hE_hi : (b + 2 - a - q) * (a + q - 1) ≤ (a - 1) * (b - a + 2) := by
    let d := a - 1 - (b + 2 - a - q)
    have hle_d : (b + 2 - a - q) * d ≤ d * (b - a + 2) :=
      mul_comm (b + 2 - a - q) d ▸ Nat.mul_le_mul_left d (by omega)
    calc (b + 2 - a - q) * (a + q - 1)
        = (b + 2 - a - q) * (b - a + 2) + (b + 2 - a - q) * d := by
            rw [show a + q - 1 = (b - a + 2) + d by dsimp [d]; omega, mul_add]
      _ ≤ (b + 2 - a - q) * (b - a + 2) + d * (b - a + 2) := Nat.add_le_add_left hle_d _
      _ = (a - 1) * (b - a + 2) := by
            rw [← add_mul, ← show a - 1 = (b + 2 - a - q) + d by dsimp [d]; omega]
  have hs_div := Nat.div_add_mod ((b + 2 - a - q) * (a + q - 1) + (a - 2)) (a - 1)
  rw [← generalActiveCard_apply, mul_comm (a - 1)] at hs_div
  have hs_mod := Nat.mod_lt ((b + 2 - a - q) * (a + q - 1) + (a - 2)) (by omega : 0 < a - 1)
  have hs_mul_ge : (b + 2 - a - q) * (a + q - 1) ≤ generalActiveCard a b q * (a - 1) := by omega
  have hs_pos : 1 ≤ generalActiveCard a b q := by
    by_contra hs0; rw [show generalActiveCard a b q = 0 by omega, zero_mul] at hs_mul_ge; omega
  have hs_mul_lt : (generalActiveCard a b q - 1) * (a - 1) < (b + 2 - a - q) * (a + q - 1) := by
    have h1 : (generalActiveCard a b q - 1) * (a - 1) + (a - 1) =
        generalActiveCard a b q * (a - 1) := by rw [← add_one_mul, Nat.sub_add_cancel hs_pos]
    omega
  have hs_lo : 2 * a + 5 ≤ generalActiveCard a b q := by
    rw [generalActiveCard_apply, Nat.le_div_iff_mul_le (by omega)]; omega
  have hs_hi : generalActiveCard a b q ≤ b - a + 2 := by
    suffices generalActiveCard a b q < b - a + 3 by omega
    rw [generalActiveCard_apply, Nat.div_lt_iff_lt_mul (by omega)]
    have : (b - a + 3) * (a - 1) = (a - 1) * (b - a + 2) + (a - 1) := by ring
    omega
  exact ⟨hs_lo, hs_hi, hs_mul_lt, hs_mul_ge, hk₁, by omega, by omega⟩

private lemma generalComplDeg_spec {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1) :
    let s := generalActiveCard a b q
    let r := (b + 2 - a - q) * (a + q - 1) - (s - 1) * (a - 1)
    (generalComplDeg a b q = r + 1 ∨ generalComplDeg a b q = r + 2) ∧
      2 ≤ generalComplDeg a b q ∧ generalComplDeg a b q ≤ a + 1 ∧
      ((s - 1) * a + generalComplDeg a b q) % 2 = 0 := by
  obtain ⟨hs_lo, _, hs_lt, hs_ge, _, _, _⟩ := param_bounds ha hb hq_lo hq_hi
  have hr_bounds : 1 ≤ (b + 2 - a - q) * (a + q - 1) - (generalActiveCard a b q - 1) * (a - 1) ∧
      (b + 2 - a - q) * (a + q - 1) - (generalActiveCard a b q - 1) * (a - 1) ≤ a - 1 := by
    have : (generalActiveCard a b q - 1) * (a - 1) + (a - 1) =
        generalActiveCard a b q * (a - 1) := by rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  dsimp only; rw [generalComplDeg_apply]; dsimp only
  split_ifs with hp <;> exact ⟨by simp, by omega, by omega, by omega⟩

private lemma mod_inj_of_lt {A m c₁ c₂ : ℕ} (hc₁ : c₁ < m) (hc₂ : c₂ < m)
    (heq : (A + c₁) % m = (A + c₂) % m) : c₁ = c₂ := by
  have hr : A % m < m := Nat.mod_lt A (by omega)
  have hmod : ∀ c < m, (A + c) % m = if A % m + c < m then A % m + c else A % m + c - m := by
    intro c _; rw [← Nat.mod_add_mod]; split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · conv_lhs => rw [show A % m + c = m + (A % m + c - m) by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hmod c₁ hc₁, hmod c₂ hc₂] at heq; split_ifs at heq <;> omega

private lemma card_bip_mid_lt {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1)
    {i : Fin (generalActiveCard a b q)} (hi : i.1 < generalActiveCard a b q - 1) :
    (Finset.univ.filter fun j : Fin (a + q - 1) ↦
      (generalGraphH a b q).Adj (.inl (.inr i)) (.inr j)).card = a - 1 := by
  obtain ⟨_, _, hs_lt, _, _, _, hm_a2⟩ := param_bounds ha hb hq_lo hq_hi
  let emb : Fin (a - 1) ↪ Fin (a + q - 1) :=
    ⟨fun c ↦ ⟨(i.1 * (a - 1) + c.1) % (a + q - 1), Nat.mod_lt _ (by omega)⟩, fun _ _ h ↦
      Fin.ext (mod_inj_of_lt (by omega) (by omega) (congrArg Fin.val h))⟩
  have heq : (Finset.univ.filter fun j : Fin (a + q - 1) ↦
      (generalGraphH a b q).Adj (.inl (.inr i)) (.inr j)) = Finset.univ.map emb := by
    ext j; simp only [mem_filter, mem_univ, true_and, generalGraphH_adj_inl_inr_inr,
      Finset.mem_range, mem_map]
    refine ⟨fun ⟨t, _, ht_div, ht_mod⟩ ↦ ⟨⟨t % (a - 1), Nat.mod_lt t (by omega)⟩, Fin.ext ?_⟩,
      fun ⟨c, hc⟩ ↦ ?_⟩
    · change (i.1 * (a - 1) + t % (a - 1)) % (a + q - 1) = j.1
      rw [show i.1 * (a - 1) + t % (a - 1) = t by rw [← ht_div, mul_comm, Nat.div_add_mod], ht_mod]
    · subst hc; refine ⟨i.1 * (a - 1) + c.1, ?_, ?_, rfl⟩
      · have hstep : i.1 * (a - 1) + c.1 < (i.1 + 1) * (a - 1) := by
          rw [add_one_mul]; have := c.2; omega
        exact (lt_of_lt_of_le hstep (Nat.mul_le_mul_right (a - 1) (by omega))).trans hs_lt
      · rw [mul_comm i.1 (a - 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt c.2, add_zero]
  rw [heq, card_map, card_univ, Fintype.card_fin]

private lemma card_bip_mid_last {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1)
    {i : Fin (generalActiveCard a b q)} (hi : i.1 = generalActiveCard a b q - 1) :
    (Finset.univ.filter fun j : Fin (a + q - 1) ↦
      (generalGraphH a b q).Adj (.inl (.inr i)) (.inr j)).card =
        (b + 2 - a - q) * (a + q - 1) - (generalActiveCard a b q - 1) * (a - 1) := by
  obtain ⟨_, _, hs_lt, hs_ge, _, _, hm_a2⟩ := param_bounds ha hb hq_lo hq_hi
  have hr_le : (b + 2 - a - q) * (a + q - 1) - (generalActiveCard a b q - 1) * (a - 1) ≤ a - 1 := by
    have : (generalActiveCard a b q - 1) * (a - 1) + (a - 1) = generalActiveCard a b q * (a - 1) :=
      by rw [← add_one_mul, Nat.sub_add_cancel (by have := i.2; omega)]
    omega
  generalize hr_eq : (b + 2 - a - q) * (a + q - 1) - (generalActiveCard a b q - 1) * (a - 1) = r
  rw [hr_eq] at hr_le
  let emb : Fin r ↪ Fin (a + q - 1) :=
    ⟨fun c ↦ ⟨((generalActiveCard a b q - 1) * (a - 1) + c.1) % (a + q - 1),
      Nat.mod_lt _ (by omega)⟩,
      fun _ _ h ↦ Fin.ext (mod_inj_of_lt (by omega) (by omega) (congrArg Fin.val h))⟩
  have heq : (Finset.univ.filter fun j : Fin (a + q - 1) ↦
      (generalGraphH a b q).Adj (.inl (.inr i)) (.inr j)) = Finset.univ.map emb := by
    ext j; simp only [mem_filter, mem_univ, true_and, generalGraphH_adj_inl_inr_inr,
      Finset.mem_range, mem_map]
    refine ⟨fun ⟨t, htE, ht_div, ht_mod⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · have ht_eq : (generalActiveCard a b q - 1) * (a - 1) + t % (a - 1) = t := by
        rw [← hi, ← ht_div, mul_comm, Nat.div_add_mod]
      refine ⟨⟨t % (a - 1), by omega⟩, Fin.ext ?_⟩
      change ((generalActiveCard a b q - 1) * (a - 1) + t % (a - 1)) % (a + q - 1) = j.1
      rw [ht_eq, ht_mod]
    · subst hc; refine ⟨(generalActiveCard a b q - 1) * (a - 1) + c.1, by have := c.2; omega,
        by rw [hi, mul_comm (generalActiveCard a b q - 1) (a - 1), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (lt_of_lt_of_le c.2 hr_le), add_zero], rfl⟩
  rw [heq, card_map, card_univ, Fintype.card_fin]

private lemma card_bip_bot {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1) (j : Fin (a + q - 1)) :
    (Finset.univ.filter fun i : Fin (generalActiveCard a b q) ↦
      (generalGraphH a b q).Adj (.inr j) (.inl (.inr i))).card = b + 2 - a - q := by
  obtain ⟨_, _, _, hs_ge, _, _, hm_a2⟩ := param_bounds ha hb hq_lo hq_hi
  have hlt_s : ∀ c : Fin (b + 2 - a - q),
      (c.1 * (a + q - 1) + j.1) / (a - 1) < generalActiveCard a b q := fun c ↦
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (lt_of_lt_of_le
      (lt_of_lt_of_le (by rw [add_one_mul]; have := j.2; omega)
        (Nat.mul_le_mul_right (a + q - 1) (by omega : c.1 + 1 ≤ b + 2 - a - q))) hs_ge)
  let emb : Fin (b + 2 - a - q) ↪ Fin (generalActiveCard a b q) :=
    ⟨fun c ↦ ⟨(c.1 * (a + q - 1) + j.1) / (a - 1), hlt_s c⟩, fun c₁ c₂ h ↦ by
      by_contra hne
      have hval := congrArg Fin.val h
      have hstep_aux : ∀ {x y : ℕ}, x < y →
          (x * (a + q - 1) + j.1) / (a - 1) < (y * (a + q - 1) + j.1) / (a - 1) :=
        fun {x y} hxy ↦ by
        have hm := Nat.mul_le_mul_right (a + q - 1) hxy; rw [Nat.succ_mul] at hm
        have hle := Nat.div_le_div_right (c := a - 1)
          (by omega : (x * (a + q - 1) + j.1) + (a - 1) ≤ y * (a + q - 1) + j.1)
        rw [Nat.add_div_right _ (by omega)] at hle; omega
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact (hstep_aux hlt).ne hval
      · exact (hstep_aux hgt).ne hval.symm⟩
  have heq : (Finset.univ.filter fun i : Fin (generalActiveCard a b q) ↦
      (generalGraphH a b q).Adj (.inr j) (.inl (.inr i))) = Finset.univ.map emb := by
    ext i; simp only [mem_filter, mem_univ, true_and, generalGraphH_adj_inr_inl_inr,
      Finset.mem_range, mem_map]
    refine ⟨fun ⟨t, htE, ht_div, ht_mod⟩ ↦
      ⟨⟨t / (a + q - 1), (Nat.div_lt_iff_lt_mul (by omega)).mpr htE⟩, Fin.ext ?_⟩,
      fun ⟨c, hc⟩ ↦ ?_⟩
    · change ((t / (a + q - 1)) * (a + q - 1) + j.1) / (a - 1) = i.1
      rw [show (t / (a + q - 1)) * (a + q - 1) + j.1 = t by
        rw [← ht_mod, mul_comm, Nat.div_add_mod], ht_div]
    · subst hc; refine ⟨c.1 * (a + q - 1) + j.1,
        lt_of_lt_of_le (by rw [Nat.succ_mul]; have := j.2; omega) (Nat.mul_le_mul_right _ c.2),
        rfl, by rw [mul_comm c.1 (a + q - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]⟩
  rw [heq, card_map, card_univ, Fintype.card_fin]

private lemma hararyGraph_degree_last_of_not_even {a m : ℕ} (ha : 3 ≤ a) (hm : 2 * a + 4 ≤ m)
    (hnot : ¬ Even (a * m)) :
    (hararyGraph a m).degree ⟨m - 1, by omega⟩ = a - 1 ∧
      ∀ x : Fin m, x ≠ ⟨m - 1, by omega⟩ → (hararyGraph a m).degree x = a := by
  have ham_odd : (a * m) % 2 = 1 := by rw [Nat.even_iff] at hnot; omega
  have ha_odd : a % 2 = 1 := by
    rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with h0 | h1
    · rw [Nat.mul_mod, h0] at ham_odd; simp at ham_odd
    · exact h1
  have hm_odd : m % 2 = 1 := by
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h0 | h1
    · rw [Nat.mul_mod, h0] at ham_odd; simp at ham_odd
    · exact h1
  let u₀ : Fin m := ⟨m - 1, by omega⟩
  let A : Finset (Fin m) := Finset.univ.filter fun v : Fin m ↦ v.1 < a / 2
  let B : Finset (Fin m) := Finset.univ.filter fun v : Fin m ↦ m - 1 - a / 2 ≤ v.1 ∧ v.1 < m - 1
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦ by
    have := (mem_filter.mp hvA).2; have := (mem_filter.mp hvB).2; omega
  have hnb : (hararyGraph a m).neighborFinset u₀ = A ∪ B := by
    ext v; simp only [mem_neighborFinset, hararyGraph_adj, A, B, mem_union, mem_filter, mem_univ,
      true_and, u₀]
    by_cases hvu : v.1 = m - 1
    · simp only [hvu, Nat.add_sub_cancel_left, Nat.mod_self, min_self]; omega
    · have hv_lt : v.1 < m - 1 := by have := v.2; omega
      rw [show (m - 1 + m - v.1) % m = m - 1 - v.1 by
            rw [show m - 1 + m - v.1 = m + (m - 1 - v.1) by omega, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by omega),
          show (v.1 + m - (m - 1)) % m = v.1 + 1 by
            rw [show v.1 + m - (m - 1) = v.1 + 1 by omega]; exact Nat.mod_eq_of_lt (by omega),
          or_iff_left (by omega)]; omega
  have hcardA : A.card = a / 2 := by
    let eA : Fin (a / 2) ↪ Fin m :=
      ⟨fun t ↦ ⟨t.1, by have := t.2; omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    have : A = Finset.univ.map eA := by
      ext v; simp only [A, mem_filter, mem_univ, true_and, mem_map]
      exact ⟨fun hv ↦ ⟨⟨v.1, hv⟩, Fin.ext rfl⟩, fun ⟨t, ht⟩ ↦ ht ▸ t.2⟩
    rw [this, card_map, card_univ, Fintype.card_fin]
  have hcardB : B.card = a / 2 := by
    let eB : Fin (a / 2) ↪ Fin m :=
      ⟨fun t ↦ ⟨m - 1 - a / 2 + t.1, by have := t.2; omega⟩,
        fun _ _ h ↦ Fin.ext (by have hv := Fin.mk.inj h; omega)⟩
    have : B = Finset.univ.map eB := by
      ext v; simp only [B, mem_filter, mem_univ, true_and, mem_map]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨v.1 - (m - 1 - a / 2), by omega⟩, Fin.ext ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
      · change m - 1 - a / 2 + (v.1 - (m - 1 - a / 2)) = v.1; omega
      · subst ht; change m - 1 - a / 2 ≤ m - 1 - a / 2 + t.1 ∧ m - 1 - a / 2 + t.1 < m - 1
        have := t.2; omega
    rw [this, card_map, card_univ, Fintype.card_fin]
  have hu₀_deg : (hararyGraph a m).degree u₀ = a - 1 := by
    rw [← card_neighborFinset_eq_degree, hnb, card_union_of_disjoint hdisj, hcardA, hcardB]; omega
  refine ⟨hu₀_deg, fun x hx ↦ ?_⟩
  have hnear := isNearlyRegular_iff_even_or_odd.mp
    (isNearlyRegular_hararyGraph (d := a) (m := m) (by omega))
  rw [Fintype.card_fin, ite_eq_right_iff.mpr fun he ↦ absurd he hnot] at hnear
  refine (hnear.1 x).resolve_right fun hxa1 ↦ ?_
  have hpair : 2 ≤ (Finset.univ.filter (fun v ↦ (hararyGraph a m).degree v + 1 = a)).card := by
    rw [← card_pair hx]
    exact card_le_card (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_univ x, hxa1⟩,
      singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ u₀, by dsimp [u₀] at hu₀_deg ⊢; omega⟩)⟩)
  omega

private lemma hararyGraph_adj_adj_pair {a m x y : ℕ} (ha : 3 ≤ a) (hm : 2 * a + 4 ≤ m)
    (hx : x < m) (hy : y < m) (hne : x ≠ y) (hdiv : x / 2 = y / 2) :
    (hararyGraph a m).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  have hstep : ∀ {u : ℕ} (hu : u + 1 < m), (hararyGraph a m).Adj ⟨u, by omega⟩ ⟨u + 1, hu⟩ :=
    fun {u} hu ↦ by
      rw [hararyGraph_adj]; left
      rw [show (u + m - (u + 1)) % m = m - 1 by
            rw [show u + m - (u + 1) = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega),
          show (u + 1 + m - u) % m = 1 by
            rw [show u + 1 + m - u = m + 1 by omega, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by omega)]; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain rfl : y = x + 1 := by omega
    exact hstep hy
  · obtain rfl : x = y + 1 := by omega
    exact (hstep hx).symm

private lemma card_generalMidComplRel_lt {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1)
    {i : Fin (generalActiveCard a b q)} (hi : i.1 < generalActiveCard a b q - 1) :
    (Finset.univ.filter (generalMidComplRel a b q i)).card = a := by
  obtain ⟨hs_lo, _, _, _, _, _, _⟩ := param_bounds ha hb hq_lo hq_hi
  obtain ⟨_, hd_lo, hd_hi, hparity⟩ := generalComplDeg_spec ha hb hq_lo hq_hi
  have h2h_lt : 2 * (generalComplDeg a b q / 2) < generalActiveCard a b q - 2 := by omega
  let i₀ : Fin (generalActiveCard a b q - 1) := ⟨i.1, hi⟩
  let lastV : Fin (generalActiveCard a b q) := ⟨generalActiveCard a b q - 1, by omega⟩
  let embM : Fin (generalActiveCard a b q - 1) ↪ Fin (generalActiveCard a b q) :=
    ⟨fun x ↦ ⟨x.1, by have := x.2; omega⟩, fun _ _ hx ↦ Fin.ext (Fin.mk.inj hx)⟩
  let S_mid : Finset (Fin (generalActiveCard a b q - 1)) :=
    Finset.univ.filter fun x ↦ (hararyGraph a (generalActiveCard a b q - 1)).Adj i₀ x ∧
      ¬ (i.1 < 2 * (generalComplDeg a b q / 2) ∧ x.1 < 2 * (generalComplDeg a b q / 2) ∧
        i.1 / 2 = x.1 / 2)
  let S_last : Finset (Fin (generalActiveCard a b q)) :=
    if i.1 < 2 * (generalComplDeg a b q / 2) ∨
        (generalComplDeg a b q % 2 = 1 ∧ i.1 = generalActiveCard a b q - 2) then
      {lastV} else ∅
  have hdisj : Disjoint (S_mid.map embM) S_last := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    obtain ⟨x, _, rfl⟩ := mem_map.mp hz1; dsimp only [S_last] at hz2; split_ifs at hz2
    · have hv := congrArg Fin.val (mem_singleton.mp hz2)
      change x.1 = generalActiveCard a b q - 1 at hv; have := x.2; omega
    · exact notMem_empty _ hz2
  have hfilter_eq : Finset.univ.filter (generalMidComplRel a b q i) =
      S_mid.map embM ∪ S_last := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_union, mem_map]
    by_cases hj : j.1 < generalActiveCard a b q - 1
    · have hj_not_last : j ∉ S_last := by
        dsimp only [S_last]; split_ifs
        · simp only [mem_singleton, Fin.ext_iff, lastV]; omega
        · exact notMem_empty j
      rw [or_iff_left hj_not_last, generalMidComplRel_def]
      dsimp only; simp only [hi, hj, ↓reduceDIte]
      exact ⟨fun hcond ↦ ⟨⟨j.1, hj⟩, mem_filter.mpr ⟨mem_univ _, hcond⟩, Fin.ext rfl⟩,
        fun ⟨x, hx, hxj⟩ ↦ hxj ▸ (mem_filter.mp hx).2⟩
    · obtain rfl : j = lastV := Fin.ext (by dsimp [lastV]; have := j.2; omega)
      have hnot_map : ¬ ∃ x ∈ S_mid, embM x = lastV := fun ⟨x, _, hEq⟩ ↦ by
        have hv := congrArg Fin.val hEq
        change x.1 = generalActiveCard a b q - 1 at hv; have := x.2; omega
      rw [or_iff_right hnot_map, generalMidComplRel_def]; dsimp only [S_last]
      simp only [hi, show ¬ lastV.1 < generalActiveCard a b q - 1 by dsimp [lastV]; omega,
        ↓reduceDIte]
      split_ifs with hc
      · exact iff_of_true hc (mem_singleton_self _)
      · exact iff_of_false hc (notMem_empty _)
  have hcard_mid : S_mid.card = (hararyGraph a (generalActiveCard a b q - 1)).degree i₀ -
      if i.1 < 2 * (generalComplDeg a b q / 2) then 1 else 0 := by
    by_cases hlt2h : i.1 < 2 * (generalComplDeg a b q / 2)
    · let mate : Fin (generalActiveCard a b q - 1) :=
        ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by split_ifs <;> omega⟩
      have hmate_adj : (hararyGraph a (generalActiveCard a b q - 1)).Adj i₀ mate :=
        hararyGraph_adj_adj_pair ha (by omega) hi mate.2
          (by dsimp [mate]; split_ifs <;> omega) (by dsimp [mate]; split_ifs <;> omega)
      have hS_eq : S_mid =
          ((hararyGraph a (generalActiveCard a b q - 1)).neighborFinset i₀).erase mate := by
        ext x; simp only [S_mid, mem_filter, mem_univ, true_and, mem_erase, mem_neighborFinset]
        refine ⟨fun ⟨hadj, hnot⟩ ↦ ⟨fun hx ↦ hnot ⟨hlt2h, ?_, ?_⟩, hadj⟩,
          fun ⟨hne, hadj⟩ ↦ ⟨hadj, fun ⟨_, hx2, hdiv⟩ ↦ hne ?_⟩⟩
        · have hxv := congrArg Fin.val hx; dsimp [mate] at hxv; split_ifs at hxv <;> omega
        · have hxv := congrArg Fin.val hx; dsimp [mate] at hxv; split_ifs at hxv <;> omega
        · have hxi : x.1 ≠ i.1 := fun hEq ↦
            (hararyGraph a (generalActiveCard a b q - 1)).loopless.irrefl i₀
              ((Fin.ext (by dsimp [i₀]; exact hEq) : x = i₀) ▸ hadj)
          apply Fin.ext; dsimp [mate]; split_ifs <;> omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt2h h, hS_eq,
        card_erase_of_mem (((hararyGraph a _).mem_neighborFinset i₀ mate).mpr hmate_adj),
        card_neighborFinset_eq_degree]
    · have hS_eq : S_mid = (hararyGraph a (generalActiveCard a b q - 1)).neighborFinset i₀ := by
        ext x; simp only [S_mid, mem_filter, mem_univ, true_and, mem_neighborFinset, hlt2h,
          false_and, not_false_eq_true, and_true]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt2h, hS_eq, card_neighborFinset_eq_degree]; omega
  rw [hfilter_eq, card_union_of_disjoint hdisj, card_map, hcard_mid]
  by_cases heven_am : Even (a * (generalActiveCard a b q - 1))
  · have hreg := isRegularOfDegree_hararyGraph (d := a) (m := generalActiveCard a b q - 1)
      (by omega) heven_am i₀
    have hd_even : generalComplDeg a b q % 2 = 0 := by
      rcases heven_am with ⟨k, hk⟩
      have : ((generalActiveCard a b q - 1) * a) % 2 = 0 := by rw [mul_comm, hk]; omega
      omega
    rw [hreg]; dsimp only [S_last]; split_ifs with hlt2h hc hc'
    · rw [card_singleton]; omega
    · exact absurd (Or.inl hlt2h) hc
    · rcases hc' with h1 | ⟨h2, _⟩; · exact absurd h1 hlt2h
      · omega
    · rw [card_empty]; omega
  · obtain ⟨hlast_deg, hother_deg⟩ := hararyGraph_degree_last_of_not_even ha (by omega) heven_am
    have hd_odd : generalComplDeg a b q % 2 = 1 := by
      rw [Nat.even_iff] at heven_am
      have : ((generalActiveCard a b q - 1) * a) % 2 = 1 := by rw [mul_comm]; omega
      omega
    by_cases him : i.1 = generalActiveCard a b q - 2
    · have hi₀_eq : i₀ = ⟨generalActiveCard a b q - 1 - 1, by omega⟩ :=
        Fin.ext (by dsimp [i₀]; omega)
      rw [hi₀_eq, hlast_deg]; dsimp only [S_last]; split_ifs with hlt2h hc hc'
      · omega
      · omega
      · rw [card_singleton]; omega
      · exact absurd (Or.inr ⟨hd_odd, him⟩) hc'
    · have hi₀_ne : i₀ ≠ ⟨generalActiveCard a b q - 1 - 1, by omega⟩ := fun hEq ↦
        him (by have hv := congrArg Fin.val hEq; dsimp [i₀] at hv; omega)
      rw [hother_deg i₀ hi₀_ne]; dsimp only [S_last]; split_ifs with hlt2h hc hc'
      · rw [card_singleton]; omega
      · exact absurd (Or.inl hlt2h) hc
      · rcases hc' with h1 | ⟨_, h2⟩; · exact absurd h1 hlt2h
        · exact absurd h2 him
      · rw [card_empty]; omega

private lemma card_generalMidComplRel_last {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1)
    {i : Fin (generalActiveCard a b q)} (hi : i.1 = generalActiveCard a b q - 1) :
    (Finset.univ.filter (generalMidComplRel a b q i)).card = generalComplDeg a b q := by
  obtain ⟨hs_lo, _, _, _, _, _, _⟩ := param_bounds ha hb hq_lo hq_hi
  obtain ⟨_, hd_lo, hd_hi, _⟩ := generalComplDeg_spec ha hb hq_lo hq_hi
  have h2h_lt : 2 * (generalComplDeg a b q / 2) < generalActiveCard a b q - 2 := by omega
  let A : Finset (Fin (generalActiveCard a b q)) :=
    Finset.univ.filter fun j ↦ j.1 < 2 * (generalComplDeg a b q / 2)
  let B : Finset (Fin (generalActiveCard a b q)) :=
    if generalComplDeg a b q % 2 = 1 then {⟨generalActiveCard a b q - 2, by omega⟩} else ∅
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun j hjA hjB ↦ by
    have := (mem_filter.mp hjA).2; dsimp only [B] at hjB; split_ifs at hjB
    · have hv := congrArg Fin.val (mem_singleton.mp hjB); dsimp only at hv; omega
    · exact notMem_empty _ hjB
  have hfilter_eq : Finset.univ.filter (generalMidComplRel a b q i) = A ∪ B := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_union, A, B]
    rw [generalMidComplRel_def]; dsimp only
    simp only [show ¬ i.1 < generalActiveCard a b q - 1 by omega, ↓reduceDIte]
    by_cases hj : j.1 < generalActiveCard a b q - 1
    · simp only [hj, ↓reduceIte]; split_ifs with hd1
      · simp only [hd1, true_and, mem_singleton, Fin.ext_iff]
      · simp only [hd1, false_and, or_false, notMem_empty]
    · simp only [hj, ↓reduceIte, false_iff, not_or]; refine ⟨by omega, ?_⟩; split_ifs with hd1
      · simp only [mem_singleton, Fin.ext_iff]; change j.1 ≠ _; omega
      · exact notMem_empty j
  have hcardA : A.card = 2 * (generalComplDeg a b q / 2) := by
    let eA : Fin (2 * (generalComplDeg a b q / 2)) ↪ Fin (generalActiveCard a b q) :=
      ⟨fun t ↦ ⟨t.1, by have := t.2; omega⟩, fun _ _ ht ↦ Fin.ext (Fin.mk.inj ht)⟩
    have : A = Finset.univ.map eA := by
      ext j; simp only [A, mem_filter, mem_univ, true_and, mem_map]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨t, ht⟩ ↦ ht ▸ t.2⟩
    rw [this, card_map, card_univ, Fintype.card_fin]
  rw [hfilter_eq, card_union_of_disjoint hdisj, hcardA]; dsimp only [B]
  split_ifs <;> simp <;> omega

private lemma degree_generalMidGraph_eq_sub (a b q : ℕ) (i : Fin (generalActiveCard a b q)) :
    (generalMidGraph a b q).degree i =
      generalActiveCard a b q - 1 -
        (Finset.univ.filter (generalMidComplRel a b q i)).card := by
  rw [← (generalMidGraph a b q).card_neighborFinset_eq_degree]
  have hsub : Finset.univ.filter (generalMidComplRel a b q i) ⊆ Finset.univ.erase i := fun j hj ↦
    mem_erase.mpr ⟨fun hEq ↦ generalMidComplRel_irrefl a b q i (hEq ▸ (mem_filter.mp hj).2),
      mem_univ j⟩
  have hnb : (generalMidGraph a b q).neighborFinset i =
      (Finset.univ.erase i) \ Finset.univ.filter (generalMidComplRel a b q i) := by
    ext j; simp only [mem_neighborFinset, generalMidGraph_adj, mem_sdiff, mem_erase, mem_univ,
      and_true, mem_filter, ne_comm]; tauto
  rw [hnb, card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]

private lemma degree_eq_sum_three {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (G : SimpleGraph ((A ⊕ B) ⊕ C)) [DecidableRel G.Adj] (v : (A ⊕ B) ⊕ C) :
    G.degree v =
      (Finset.univ.filter fun x : A ↦ G.Adj v (.inl (.inl x))).card +
        (Finset.univ.filter fun y : B ↦ G.Adj v (.inl (.inr y))).card +
        (Finset.univ.filter fun z : C ↦ G.Adj v (.inr z)).card := by
  classical
  have hnb : G.neighborFinset v = Finset.univ.filter (G.Adj v) := by
    ext w; simp [G.mem_neighborFinset]
  rw [← G.card_neighborFinset_eq_degree, hnb, card_eq_sum_ones, sum_filter,
    Fintype.sum_sum_type, Fintype.sum_sum_type]; simp only [← sum_filter, ← card_eq_sum_ones]

private lemma card_filter_ne {n : ℕ} (x : Fin n) :
    (Finset.univ.filter fun y : Fin n ↦ x ≠ y).card = n - 1 := by
  have h : (Finset.univ.filter fun y : Fin n ↦ x ≠ y) = Finset.univ.erase x := by
    ext y; simp [ne_comm]
  simp [h]

private lemma degreeOn_image_eq {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    (G : SimpleGraph V) [DecidableRel G.Adj] {f : α → V} (hf : Function.Injective f) (u : V) :
    degreeOn G (Finset.univ.image f) u = (Finset.univ.filter fun a ↦ G.Adj u (f a)).card := by
  classical
  rw [degreeOn_eq_card_filter]
  have himg : (Finset.univ.image f).filter (G.Adj u) =
      (Finset.univ.filter fun a ↦ G.Adj u (f a)).image f := by
    ext v; simp only [mem_filter, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨⟨a, ha⟩, hadj⟩ ↦ ⟨a, ha ▸ hadj, ha⟩, fun ⟨a, hadj, ha⟩ ↦ ⟨⟨a, ha⟩, ha ▸ hadj⟩⟩
  rw [himg, card_image_of_injective _ hf]

private noncomputable def induceRangeIso {V α : Type*} (G : SimpleGraph V) (H : SimpleGraph α)
    {f : α → V} (hf : Function.Injective f) (hadj : ∀ a b, G.Adj (f a) (f b) ↔ H.Adj a b) :
    G.induce (Set.range f) ≃g H :=
  let e := (Equiv.ofInjective f hf).symm
  { toEquiv := e
    map_rel_iff' := fun {x y} ↦ by
      have hx : f (e x) = x.1 := congrArg Subtype.val (e.symm_apply_apply x)
      have hy : f (e y) = y.1 := congrArg Subtype.val (e.symm_apply_apply y)
      rw [← hadj, hx, hy]; rfl }

/-! ### 4. Structural Properties of `generalGraphH` -/

/-- Vertex count of `generalGraphH a b q` for $a \ge 3$, $b \ge B_0(a)$, and
$b - 2a + 3 \le q \le b - a + 1$. -/
theorem card_verts_generalGraphH {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1) :
    Fintype.card ((Fin (b + 2 - generalActiveCard a b q) ⊕ Fin (generalActiveCard a b q)) ⊕
      Fin (a + q - 1)) = a + b + 1 + q := by
  obtain ⟨_, hs_hi, _, _, _, _, hm_a2⟩ := param_bounds ha hb hq_lo hq_hi
  simp only [Fintype.card_sum, Fintype.card_fin]; omega

/-- First structural property ($i \in \{1, \dots, s - 1\}$): every active vertex $v_i$ with
$i < s - 1$ has exact degree $a - 1$ into $V_2$. -/
theorem degreeOn_v2_generalGraphH_lt {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1)
    {i : Fin (generalActiveCard a b q)} (hi : i.1 < generalActiveCard a b q - 1) :
    degreeOn (generalGraphH a b q) (Finset.univ.image Sum.inr) (.inl (.inr i)) = a - 1 := by
  rw [degreeOn_image_eq _ Sum.inr_injective, card_bip_mid_lt ha hb hq_lo hq_hi hi]

/-- First structural property ($i = s$): the last active vertex $v_s$ has exact degree
$(k + 2)(b - k - 1) - (s - 1)(a - 1)$ into $V_2$, which lies in $[1, a - 1]$. -/
theorem degreeOn_v2_generalGraphH_last {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1)
    {i : Fin (generalActiveCard a b q)} (hi : i.1 = generalActiveCard a b q - 1) :
    degreeOn (generalGraphH a b q) (Finset.univ.image Sum.inr) (.inl (.inr i)) =
      (b + 2 - a - q) * (a + q - 1) - (generalActiveCard a b q - 1) * (a - 1) ∧
    1 ≤ degreeOn (generalGraphH a b q) (Finset.univ.image Sum.inr) (.inl (.inr i)) ∧
    degreeOn (generalGraphH a b q) (Finset.univ.image Sum.inr) (.inl (.inr i)) ≤ a - 1 := by
  obtain ⟨_, _, hs_lt, hs_ge, _, _, _⟩ := param_bounds ha hb hq_lo hq_hi
  have heq : degreeOn (generalGraphH a b q) (Finset.univ.image Sum.inr) (.inl (.inr i)) =
      (b + 2 - a - q) * (a + q - 1) - (generalActiveCard a b q - 1) * (a - 1) := by
    rw [degreeOn_image_eq _ Sum.inr_injective, card_bip_mid_last ha hb hq_lo hq_hi hi]
  have h1 : (generalActiveCard a b q - 1) * (a - 1) + (a - 1) =
      generalActiveCard a b q * (a - 1) := by
    rw [← add_one_mul, Nat.sub_add_cancel (by have := i.2; omega)]
  exact ⟨heq, by omega, by omega⟩

/-- Second structural property: each vertex in $\{v_0, v_{s+1}, \dots, v_{b+1}\}$ has exact
degree $b + 1$ in `generalGraphH a b q`. -/
theorem degree_generalGraphH_top {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1)
    (x : Fin (b + 2 - generalActiveCard a b q)) :
    (generalGraphH a b q).degree (.inl (.inl x)) = b + 1 := by
  obtain ⟨_, hs_hi, _, _, _, _, _⟩ := param_bounds ha hb hq_lo hq_hi
  rw [degree_eq_sum_three]
  have h1 : (Finset.univ.filter fun y ↦
      (generalGraphH a b q).Adj (.inl (.inl x)) (.inl (.inl y))).card =
        b + 2 - generalActiveCard a b q - 1 := by
    simp only [generalGraphH_adj_inl_inl]; exact card_filter_ne x
  have h2 : (Finset.univ.filter fun i ↦
      (generalGraphH a b q).Adj (.inl (.inl x)) (.inl (.inr i))).card =
        generalActiveCard a b q := by simp
  have h3 : (Finset.univ.filter fun j ↦
      (generalGraphH a b q).Adj (.inl (.inl x)) (.inr j)).card = 0 := by simp
  rw [h1, h2, h3]; omega

/-- Induced subgraph isomorphism between $H[\{v_1, \dots, v_s\}]$ and `generalMidGraph a b q`. -/
noncomputable def generalGraphHInduceMidIso (a b q : ℕ) :
    (generalGraphH a b q).induce (Set.range (Sum.inl ∘ Sum.inr)) ≃g generalMidGraph a b q :=
  induceRangeIso (generalGraphH a b q) (generalMidGraph a b q)
    (Sum.inl_injective.comp Sum.inr_injective) fun _ _ ↦ generalGraphH_adj_inl_inr

/-- Third structural property ($i \in \{1, \dots, s - 1\}$): every active vertex $v_i$ with
$i < s - 1$ has degree $s - a - 1$ in $H[\{v_1, \dots, v_s\}]$. -/
theorem degree_generalMidGraph_lt {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1)
    {i : Fin (generalActiveCard a b q)} (hi : i.1 < generalActiveCard a b q - 1) :
    (generalMidGraph a b q).degree i = generalActiveCard a b q - a - 1 := by
  rw [degree_generalMidGraph_eq_sub, card_generalMidComplRel_lt ha hb hq_lo hq_hi hi]; omega

/-- Third structural property ($i = s$): the degree of $v_s$ in $H[\{v_1, \dots, v_s\}]$ is
either $s - 2 - (k + 2)(b - k - 1) + (s - 1)(a - 1)$ or
$s - 3 - (k + 2)(b - k - 1) + (s - 1)(a - 1)$. -/
theorem degree_generalMidGraph_last {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1)
    {i : Fin (generalActiveCard a b q)} (hi : i.1 = generalActiveCard a b q - 1) :
    let s := generalActiveCard a b q
    let r := (b + 2 - a - q) * (a + q - 1) - (s - 1) * (a - 1)
    (generalMidGraph a b q).degree i = s - 2 - r ∨
      (generalMidGraph a b q).degree i = s - 3 - r := by
  obtain ⟨hd_or, _, _, _⟩ := generalComplDeg_spec ha hb hq_lo hq_hi
  dsimp only at hd_or ⊢
  rw [degree_generalMidGraph_eq_sub, card_generalMidComplRel_last ha hb hq_lo hq_hi hi]
  rcases hd_or with h1 | h2
  · left; rw [h1]; omega
  · right; rw [h2]; omega

/-- Fourth structural property: every vertex $u_j \in V_2$ has exact degree
$k + 2 = b + 2 - a - q$ into $V_1$. -/
theorem degreeOn_v1_generalGraphH_bot {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1) (j : Fin (a + q - 1)) :
    degreeOn (generalGraphH a b q) (Finset.univ.image Sum.inl) (.inr j) = b + 2 - a - q := by
  rw [degreeOn_image_eq _ Sum.inl_injective]
  have hsum : (Finset.univ.filter fun x :
      Fin (b + 2 - generalActiveCard a b q) ⊕ Fin (generalActiveCard a b q) ↦
        (generalGraphH a b q).Adj (.inr j) (.inl x)).card =
      (Finset.univ.filter fun i : Fin (generalActiveCard a b q) ↦
        (generalGraphH a b q).Adj (.inr j) (.inl (.inr i))).card := by
    rw [card_eq_sum_ones, sum_filter, Fintype.sum_sum_type]
    simp only [not_generalGraphH_adj_inr_inl_inl, ↓reduceIte, sum_const_zero, zero_add,
      ← sum_filter, ← card_eq_sum_ones]
  rw [hsum, card_bip_bot ha hb hq_lo hq_hi j]

/-- Fifth structural property: the induced subgraph $H[V_2]$ is isomorphic to the complete graph
$K_{b-k-1} = K_{a+q-1}$. -/
noncomputable def generalGraphHInduceV2Iso (a b q : ℕ) :
    (generalGraphH a b q).induce (Set.range Sum.inr) ≃g (⊤ : SimpleGraph (Fin (a + q - 1))) :=
  induceRangeIso (generalGraphH a b q) ⊤ Sum.inr_injective fun _ _ ↦ by simp

/-! ### 5. Vertex Degrees, Connectedness, Maximum Degree, and $S_{a,b}$-Freeness -/

/-- Every active vertex $v_i$ ($i < s - 1$) has exact degree $b$ in `generalGraphH a b q`. -/
theorem degree_generalGraphH_mid_lt {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1)
    {i : Fin (generalActiveCard a b q)} (hi : i.1 < generalActiveCard a b q - 1) :
    (generalGraphH a b q).degree (.inl (.inr i)) = b := by
  obtain ⟨hs_lo, hs_hi, _, _, _, _, _⟩ := param_bounds ha hb hq_lo hq_hi
  rw [degree_eq_sum_three]
  have htop : (Finset.univ.filter fun x ↦
      (generalGraphH a b q).Adj (.inl (.inr i)) (.inl (.inl x))).card =
        b + 2 - generalActiveCard a b q := by simp
  have hmid : (Finset.univ.filter fun j ↦
      (generalGraphH a b q).Adj (.inl (.inr i)) (.inl (.inr j))).card =
        (generalMidGraph a b q).degree i := by
    rw [← (generalMidGraph a b q).card_neighborFinset_eq_degree]; congr 1; ext j
    simp [mem_neighborFinset]
  rw [htop, hmid, degree_generalMidGraph_lt ha hb hq_lo hq_hi hi,
    card_bip_mid_lt ha hb hq_lo hq_hi hi]; omega

/-- The last active vertex $v_s$ has degree either $b$ or $b - 1$ in `generalGraphH a b q`. -/
theorem degree_generalGraphH_mid_last {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1)
    {i : Fin (generalActiveCard a b q)} (hi : i.1 = generalActiveCard a b q - 1) :
    (generalGraphH a b q).degree (.inl (.inr i)) = b ∨
      (generalGraphH a b q).degree (.inl (.inr i)) = b - 1 := by
  obtain ⟨hs_lo, hs_hi, _, _, _, _, _⟩ := param_bounds ha hb hq_lo hq_hi
  have hlast := degreeOn_v2_generalGraphH_last ha hb hq_lo hq_hi hi
  have hr_le := hlast.1 ▸ hlast.2.2
  rw [degree_eq_sum_three]
  have htop : (Finset.univ.filter fun x ↦
      (generalGraphH a b q).Adj (.inl (.inr i)) (.inl (.inl x))).card =
        b + 2 - generalActiveCard a b q := by simp
  have hmid : (Finset.univ.filter fun j ↦
      (generalGraphH a b q).Adj (.inl (.inr i)) (.inl (.inr j))).card =
        (generalMidGraph a b q).degree i := by
    rw [← (generalMidGraph a b q).card_neighborFinset_eq_degree]; congr 1; ext j
    simp [mem_neighborFinset]
  rw [htop, hmid, card_bip_mid_last ha hb hq_lo hq_hi hi]
  rcases degree_generalMidGraph_last ha hb hq_lo hq_hi hi with h1 | h2
  · left; rw [h1]; omega
  · right; rw [h2]; omega

/-- Every vertex $u_j \in V_2$ has exact degree $b$ in `generalGraphH a b q`. -/
theorem degree_generalGraphH_bot {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1) (j : Fin (a + q - 1)) :
    (generalGraphH a b q).degree (.inr j) = b := by
  obtain ⟨_, _, _, _, hk₁, _, hm_a2⟩ := param_bounds ha hb hq_lo hq_hi
  rw [degree_eq_sum_three, card_bip_bot ha hb hq_lo hq_hi j]
  have htop : (Finset.univ.filter fun x ↦ (generalGraphH a b q).Adj (.inr j) (.inl (.inl x))).card =
      0 := by simp
  have hbot : (Finset.univ.filter fun k ↦ (generalGraphH a b q).Adj (.inr j) (.inr k)).card =
      a + q - 1 - 1 := by simp only [generalGraphH_adj_inr]; exact card_filter_ne j
  rw [htop, hbot]; omega

/-- Connectedness of `generalGraphH a b q`. -/
theorem connected_generalGraphH {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1) :
    (generalGraphH a b q).Connected := by
  obtain ⟨_, hs_hi, _, _, hk₁, _, _⟩ := param_bounds ha hb hq_lo hq_hi
  let v₀ : (Fin (b + 2 - generalActiveCard a b q) ⊕ Fin (generalActiveCard a b q)) ⊕
      Fin (a + q - 1) := .inl (.inl ⟨0, by omega⟩)
  have _ : Nonempty _ := ⟨v₀⟩
  have hreach : ∀ w, (generalGraphH a b q).Reachable v₀ w := by
    rintro ((x | i) | j)
    · by_cases hx : x = ⟨0, by omega⟩
      · subst hx; exact Reachable.refl v₀
      · exact (generalGraphH_adj_inl_inl.mpr (Ne.symm hx)).reachable
    · exact (generalGraphH_adj_inl_inl_inl_inr a b q ⟨0, by omega⟩ i).reachable
    · obtain ⟨i₀, hi₀⟩ := card_pos.mp (by rw [card_bip_bot ha hb hq_lo hq_hi j]; omega)
      exact (generalGraphH_adj_inl_inl_inl_inr a b q ⟨0, by omega⟩ i₀).reachable.trans
        ((mem_filter.mp hi₀).2).symm.reachable
  exact Connected.mk fun u w ↦ (hreach u).symm.trans (hreach w)

/-- Maximum degree $\Delta(H) = b + 1$ of `generalGraphH a b q`. -/
theorem maxDegree_generalGraphH {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1) :
    (generalGraphH a b q).maxDegree = b + 1 := by
  obtain ⟨_, hs_hi, _, _, _, _, _⟩ := param_bounds ha hb hq_lo hq_hi
  let v₀ : Fin (b + 2 - generalActiveCard a b q) := ⟨0, by omega⟩
  have _ : Nonempty ((Fin (b + 2 - generalActiveCard a b q) ⊕ Fin (generalActiveCard a b q)) ⊕
      Fin (a + q - 1)) := ⟨.inl (.inl v₀)⟩
  refine le_antisymm ?_ ((degree_generalGraphH_top ha hb hq_lo hq_hi v₀).symm.trans_le
    ((generalGraphH a b q).degree_le_maxDegree (.inl (.inl v₀))))
  obtain ⟨((x | i) | j), hu⟩ := (generalGraphH a b q).exists_maximal_degree_vertex <;> rw [hu]
  · exact (degree_generalGraphH_top ha hb hq_lo hq_hi x).le
  · by_cases hi : i.1 < generalActiveCard a b q - 1
    · exact (degree_generalGraphH_mid_lt ha hb hq_lo hq_hi hi).le.trans (Nat.le_succ b)
    · rcases degree_generalGraphH_mid_last ha hb hq_lo hq_hi (i := i)
        (by have := i.2; omega) with h1 | h2 <;> omega
  · exact (degree_generalGraphH_bot ha hb hq_lo hq_hi j).le.trans (Nat.le_succ b)

/-- `generalGraphH a b q` is `(doubleStar a b)`-free. -/
theorem free_doubleStar_generalGraphH {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1) :
    (doubleStar a b).Free (generalGraphH a b q) := by
  classical
  obtain ⟨_, hs_hi, _, _, _, _, _⟩ := param_bounds ha hb hq_lo hq_hi
  rw [SimpleGraph.Free, doubleStar_isContained_iff_exists_adj_degree_card_union]
  rintro ⟨u, v, hadj, _, hdv, hunion⟩
  have hv_top : ∃ x : Fin (b + 2 - generalActiveCard a b q), v = .inl (.inl x) := by
    rcases v with (x | i) | j
    · exact ⟨x, rfl⟩
    · exfalso; by_cases hi : i.1 < generalActiveCard a b q - 1
      · have := degree_generalGraphH_mid_lt ha hb hq_lo hq_hi hi; omega
      · rcases degree_generalGraphH_mid_last ha hb hq_lo hq_hi (i := i)
          (by have := i.2; omega) with h1 | h2 <;> omega
    · exfalso; have := degree_generalGraphH_bot ha hb hq_lo hq_hi j; omega
  obtain ⟨x, rfl⟩ := hv_top; rcases u with y | j
  · let V₁ : Finset ((Fin (b + 2 - generalActiveCard a b q) ⊕ Fin (generalActiveCard a b q)) ⊕
        Fin (a + q - 1)) := Finset.univ.image Sum.inl
    let V₂ : Finset ((Fin (b + 2 - generalActiveCard a b q) ⊕ Fin (generalActiveCard a b q)) ⊕
        Fin (a + q - 1)) := Finset.univ.image Sum.inr
    have hsub : (generalGraphH a b q).neighborFinset (.inl y) ∪
        (generalGraphH a b q).neighborFinset (.inl (.inl x)) ⊆
          V₁ ∪ ((generalGraphH a b q).neighborFinset (.inl y) ∩ V₂) := fun w hw ↦ by
      rcases w with z | j
      · exact mem_union_left _ (mem_image.mpr ⟨z, mem_univ z, rfl⟩)
      · rcases mem_union.mp hw with hwy | hwx
        · exact mem_union_right _ (mem_inter.mpr ⟨hwy, mem_image.mpr ⟨j, mem_univ j, rfl⟩⟩)
        · exact absurd (((generalGraphH a b q).mem_neighborFinset _ _).mp hwx)
            (not_generalGraphH_adj_inl_inl_inr a b q x j)
    have hV₁_card : V₁.card = b + 2 := by
      rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin]; omega
    have hdeg_v2 : ((generalGraphH a b q).neighborFinset (.inl y) ∩ V₂).card ≤ a - 1 := by
      rw [← degreeOn_apply]; rcases y with x' | i
      · rw [degreeOn_image_eq _ Sum.inr_injective]; simp
      · by_cases hi : i.1 < generalActiveCard a b q - 1
        · exact (degreeOn_v2_generalGraphH_lt ha hb hq_lo hq_hi hi).le
        · exact (degreeOn_v2_generalGraphH_last ha hb hq_lo hq_hi (i := i)
            (by have := i.2; omega)).2.2
    have hcard_le := (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add hV₁_card.le hdeg_v2))
    omega
  · exact absurd hadj (not_generalGraphH_adj_inr_inl_inl a b q j x)

/-! ### 6. Edge-Count Lower Bounds and Positivity of the Concave Quadratic $f(q)$ -/

/-- Degree-sum lower bound $b(a + b + 1 + q) + b + 1 - s \le 2 e(H)$. -/
theorem two_mul_card_edgeFinset_generalGraphH_ge {a b q : ℕ} (ha : 3 ≤ a)
    (hb : generalThresholdB a ≤ b) (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1) :
    b * (a + b + 1 + q) + b + 1 - generalActiveCard a b q ≤
      2 * #(generalGraphH a b q).edgeFinset := by
  obtain ⟨hs_lo, hs_hi, _, _, _, _, hm_a2⟩ := param_bounds ha hb hq_lo hq_hi
  have hhand := (generalGraphH a b q).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hhand
  have htop_sum : ∑ x : Fin (b + 2 - generalActiveCard a b q),
      (generalGraphH a b q).degree (.inl (.inl x)) =
        (b + 2 - generalActiveCard a b q) * (b + 1) :=
    (sum_congr rfl fun x _ ↦ degree_generalGraphH_top ha hb hq_lo hq_hi x).trans (by simp)
  have hbot_sum : ∑ j : Fin (a + q - 1), (generalGraphH a b q).degree (.inr j) =
      (a + q - 1) * b :=
    (sum_congr rfl fun j _ ↦ degree_generalGraphH_bot ha hb hq_lo hq_hi j).trans (by simp)
  let lastI : Fin (generalActiveCard a b q) := ⟨generalActiveCard a b q - 1, by omega⟩
  have hmid_split := (add_sum_erase Finset.univ
    (fun i ↦ (generalGraphH a b q).degree (.inl (.inr i))) (mem_univ lastI)).symm
  have hmid_erase : ∑ i ∈ Finset.univ.erase lastI,
      (generalGraphH a b q).degree (.inl (.inr i)) = (generalActiveCard a b q - 1) * b := by
    have hdeg_er : ∀ i ∈ Finset.univ.erase lastI,
        (generalGraphH a b q).degree (.inl (.inr i)) = b := fun i hi ↦
      degree_generalGraphH_mid_lt ha hb hq_lo hq_hi (by
        have hne : i.1 ≠ generalActiveCard a b q - 1 := fun hEq ↦ (mem_erase.mp hi).1 (Fin.ext hEq)
        have := i.2; omega)
    rw [sum_congr rfl hdeg_er, sum_const, card_erase_of_mem (mem_univ lastI), card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hlast_ge : b - 1 ≤ (generalGraphH a b q).degree (.inl (.inr lastI)) := by
    rcases degree_generalGraphH_mid_last ha hb hq_lo hq_hi (i := lastI) rfl with h1 | h2 <;> omega
  have hlin : (b + 2 - generalActiveCard a b q) * (b + 1) + (b - 1) +
      (generalActiveCard a b q - 1) * b + (a + q - 1) * b =
      b * (a + b + 1 + q) + b + 1 - generalActiveCard a b q := by
    zify [show generalActiveCard a b q ≤ b + 2 by omega, show 1 ≤ b by omega,
      show 1 ≤ generalActiveCard a b q by omega, show 1 ≤ a + q by omega,
      show generalActiveCard a b q ≤ b * (a + b + 1 + q) + b + 1 from
        (by omega : generalActiveCard a b q ≤ b + 1).trans (Nat.le_add_left _ _)]; ring
  linarith only [hhand, htop_sum, hbot_sum, hmid_split, hmid_erase, hlast_ge, hlin]

/-- `generalGraphH a b q` has strictly more edges than the near $b$-regular graph on
$n = a + b + 1 + q$ vertices. -/
theorem lt_card_edgeFinset_generalGraphH_near_regular {a b q : ℕ} (ha : 3 ≤ a)
    (hb : generalThresholdB a ≤ b) (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1) :
    b * (a + b + 1 + q) / 2 < #(generalGraphH a b q).edgeFinset := by
  obtain ⟨_, hs_hi, _, _, _, _, _⟩ := param_bounds ha hb hq_lo hq_hi
  have hge := two_mul_card_edgeFinset_generalGraphH_ge ha hb hq_lo hq_hi; omega

/-- Concave quadratic polynomial $f(q) = (a - 2)q(b - q + 2) - (a - 1)a(a + b) + aq - 2(a - 1)$
governing $2(a - 1)(e(H) - e(K_{a+b+1} \cup K_q))$. -/
def generalGapPoly (a b q : ℤ) : ℤ :=
  (a - 2) * q * (b - q + 2) - (a - 1) * a * (a + b) + a * q - 2 * (a - 1)

theorem generalGapPoly_def : generalGapPoly = fun a b q ↦
    (a - 2) * q * (b - q + 2) - (a - 1) * a * (a + b) + a * q - 2 * (a - 1) := by rfl

@[simp] theorem generalGapPoly_apply (a b q : ℤ) : generalGapPoly a b q =
    (a - 2) * q * (b - q + 2) - (a - 1) * a * (a + b) + a * q - 2 * (a - 1) := by rfl

/-- Strict positivity $f(b - 2a + 3) > 0$ at the left endpoint. -/
theorem generalGapPoly_pos_left {a b : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b) :
    0 < generalGapPoly a b ((b : ℤ) - 2 * a + 3) := by
  rw [generalThresholdB_apply] at hb; rw [generalGapPoly_apply]
  let t : ℤ := (a : ℤ) - 3
  have ht : 0 ≤ t := by omega
  have ha_eq : (a : ℤ) = t + 3 := by omega
  have hb_ge : 2 * (t + 3) ^ 3 ≤ (b : ℤ) := by
    have hz : (2 * a ^ 3 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    rwa [ha_eq] at hz
  rw [ha_eq]
  have hexp : (t + 3 - 2) * ((b : ℤ) - 2 * (t + 3) + 3) *
        ((b : ℤ) - ((b : ℤ) - 2 * (t + 3) + 3) + 2) -
      (t + 3 - 1) * (t + 3) * (t + 3 + (b : ℤ)) +
      (t + 3) * ((b : ℤ) - 2 * (t + 3) + 3) - 2 * (t + 3 - 1) =
      (t + 1) * (t + 2) * ((b : ℤ) - 2 * (t + 3) ^ 3) +
        (2 * t ^ 5 + 24 * t ^ 4 + 107 * t ^ 3 + 222 * t ^ 2 + 207 * t + 62) := by ring
  rw [hexp]
  have h1 : 0 ≤ (t + 1) * (t + 2) * ((b : ℤ) - 2 * (t + 3) ^ 3) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h2 : 0 < 2 * t ^ 5 + 24 * t ^ 4 + 107 * t ^ 3 + 222 * t ^ 2 + 207 * t + 62 := by positivity
  linarith

/-- Strict positivity $f(b - a + 1) > 0$ at the right endpoint. -/
theorem generalGapPoly_pos_right {a b : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b) :
    0 < generalGapPoly a b ((b : ℤ) - a + 1) := by
  rw [generalThresholdB_apply] at hb; rw [generalGapPoly_apply]
  have ha_z : (3 : ℤ) ≤ a := by exact_mod_cast ha
  have hb_z : 2 * (a : ℤ) ^ 3 ≤ b := by exact_mod_cast hb
  rw [show ((a : ℤ) - 2) * ((b : ℤ) - a + 1) * ((b : ℤ) - ((b : ℤ) - a + 1) + 2) -
      ((a : ℤ) - 1) * a * (a + b) + a * ((b : ℤ) - a + 1) - 2 * ((a : ℤ) - 1) =
      ((a : ℤ) - 3) * b + ((b : ℤ) - 2 * (a : ℤ) ^ 3) + 2 * (a : ℤ) ^ 2 by ring]; nlinarith

/-- Concave quadratic positivity $f(q) > 0$ across the entire interval
$b - 2a + 3 \le q \le b - a + 1$. -/
theorem generalGapPoly_pos {a b q : ℕ} (ha : 3 ≤ a) (hb : generalThresholdB a ≤ b)
    (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1) :
    0 < generalGapPoly a b q := by
  obtain ⟨_, hs_hi, _, _, _, _, _⟩ := param_bounds ha hb hq_lo hq_hi
  let q₁ : ℤ := (b : ℤ) - 2 * a + 3; let q₂ : ℤ := (b : ℤ) - a + 1
  have h1 := generalGapPoly_pos_left ha hb; have h2 := generalGapPoly_pos_right ha hb
  have hq1_le : q₁ ≤ q := by dsimp [q₁]; omega
  have hq2_ge : (q : ℤ) ≤ q₂ := by dsimp [q₂]; omega
  have hq_diff : (1 : ℤ) ≤ q₂ - q₁ := by dsimp [q₁, q₂]; omega
  have hconc : (q₂ - q₁) * generalGapPoly a b q =
      (q₂ - q) * generalGapPoly a b q₁ + (q - q₁) * generalGapPoly a b q₂ +
        ((a : ℤ) - 2) * (q₂ - q₁) * (q - q₁) * (q₂ - q) := by simp only [generalGapPoly_apply]; ring
  have hquad_nonneg : 0 ≤ ((a : ℤ) - 2) * (q₂ - q₁) * (q - q₁) * (q₂ - q) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by linarith)) (by linarith)) (by linarith)
  have hlin_pos : 0 < (q₂ - q) * generalGapPoly a b q₁ + (q - q₁) * generalGapPoly a b q₂ := by
    nlinarith
  nlinarith

/-- `generalGraphH a b q` has strictly more edges than $K_{a+b+1} \cup K_q$. -/
theorem lt_card_edgeFinset_generalGraphH_cliquePlusClique {a b q : ℕ} (ha : 3 ≤ a)
    (hb : generalThresholdB a ≤ b) (hq_lo : b - 2 * a + 3 ≤ q) (hq_hi : q ≤ b - a + 1) :
    (a + b + 1).choose 2 + q.choose 2 < #(generalGraphH a b q).edgeFinset := by
  obtain ⟨_, hs_hi, _, _, _, _, _⟩ := param_bounds ha hb hq_lo hq_hi
  have h2e := two_mul_card_edgeFinset_generalGraphH_ge ha hb hq_lo hq_hi
  have hs_le : (a - 1) * generalActiveCard a b q ≤ (b + 2 - a - q) * (a + q - 1) + (a - 2) := by
    rw [generalActiveCard_apply]; exact Nat.mul_div_le _ _
  have hf_pos := generalGapPoly_pos ha hb hq_lo hq_hi
  have h2e_z : ((b : ℤ) * (a + b + 1 + q) + b + 1 - generalActiveCard a b q) ≤
      2 * (#(generalGraphH a b q).edgeFinset : ℤ) := by
    zify [show generalActiveCard a b q ≤ b * (a + b + 1 + q) + b + 1 from
      (by omega : generalActiveCard a b q ≤ b + 1).trans (Nat.le_add_left _ _)] at h2e; exact h2e
  have hs_z : ((a : ℤ) - 1) * generalActiveCard a b q ≤
      ((b : ℤ) + 2 - a - q) * (a + q - 1) + (a - 2) := by
    zify [show 1 ≤ a by omega, show a ≤ b + 2 by omega, show q ≤ b + 2 - a by omega,
      show 1 ≤ a + q by omega, show 2 ≤ a by omega] at hs_le; exact hs_le
  have hch_z : 2 * (((a + b + 1).choose 2 : ℤ) + q.choose 2) =
      ((a : ℤ) + b + 1) * (a + b) + (q : ℤ) * (q - 1) := by
    have hM_z : 2 * ((a + b + 1).choose 2 : ℤ) + (a + b + 1) =
        ((a : ℤ) + b + 1) * (a + b + 1) := by exact_mod_cast two_mul_choose_two_add (a + b + 1)
    have hq_z : 2 * (q.choose 2 : ℤ) + q = (q : ℤ) * q := by exact_mod_cast two_mul_choose_two_add q
    linarith
  have hid : ((a : ℤ) - 1) * ((b : ℤ) * (a + b + 1 + q) + b + 1) -
      (((b : ℤ) + 2 - a - q) * (a + q - 1) + (a - 2)) -
      ((a : ℤ) - 1) * (((a : ℤ) + b + 1) * (a + b) + (q : ℤ) * (q - 1)) =
      generalGapPoly a b q + 1 := by rw [generalGapPoly_apply]; ring
  have hmul_lt : ((a : ℤ) - 1) * (2 * (((a + b + 1).choose 2 : ℤ) + q.choose 2)) <
      ((a : ℤ) - 1) * (2 * (#(generalGraphH a b q).edgeFinset : ℤ)) := by
    have h1 := mul_le_mul_of_nonneg_left h2e_z (by omega : (0 : ℤ) ≤ (a : ℤ) - 1)
    rw [hch_z]; linarith
  have h2_lt := lt_of_mul_lt_mul_left hmul_lt (by omega : (0 : ℤ) ≤ (a : ℤ) - 1); omega

/-- Across all $a - 1$ remainders in $[b - 2a + 3, b - a + 1]$ (`card = a - 1`), the Turán number
$\mathrm{ex}(a + b + 1 + q, S_{a,b})$ strictly exceeds both $e(K_{a+b+1} \cup K_q)$ and the near
$b$-regular edge count $\lfloor b(a + b + 1 + q) / 2 \rfloor$. -/
theorem max_lt_extremalNumber_doubleStar_of_generalGraphH {a b : ℕ} (ha : 3 ≤ a)
    (hb : generalThresholdB a ≤ b) :
    (Finset.Icc (b - 2 * a + 3) (b - a + 1)).card = a - 1 ∧
      ∀ q ∈ Finset.Icc (b - 2 * a + 3) (b - a + 1),
        max ((a + b + 1).choose 2 + q.choose 2) (b * (a + b + 1 + q) / 2) <
          extremalNumber (a + b + 1 + q) (doubleStar a b) := by
  have hb_lin : 2 * a ≤ b := by
    rw [generalThresholdB_apply] at hb; obtain ⟨t, rfl⟩ : ∃ t, a = t + 3 := ⟨a - 3, by omega⟩
    have : 2 * (t + 3) ^ 3 = 2 * (t + 3) + (2 * t ^ 3 + 18 * t ^ 2 + 52 * t + 48) := by ring
    omega
  refine ⟨by rw [Nat.card_Icc]; omega, fun q hq ↦ ?_⟩
  obtain ⟨hq_lo, hq_hi⟩ := mem_Icc.mp hq
  have hle_ext := (card_edgeFinset_le_extremalNumber
    (free_doubleStar_generalGraphH ha hb hq_lo hq_hi)).trans_eq
    (by rw [card_verts_generalGraphH ha hb hq_lo hq_hi])
  exact max_lt
    ((lt_card_edgeFinset_generalGraphH_cliquePlusClique ha hb hq_lo hq_hi).trans_le hle_ext)
    ((lt_card_edgeFinset_generalGraphH_near_regular ha hb hq_lo hq_hi).trans_le hle_ext)

end Papers.arxiv_2604_15806
