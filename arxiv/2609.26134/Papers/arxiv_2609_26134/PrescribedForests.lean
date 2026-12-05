module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "Edges of the uniform random
   forest of $K_n$ are pairwise negatively correlated for every $n$", arXiv:2609.26134 (v1),
   https://arxiv.org/abs/2609.26134. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26134.Defs
public import PaperLib.Combinatorics.Graph.PruferCode
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Prüfer Bijection, Generalized Cayley Formula, and Uniform Spanning Tree Independence

This module establishes the spanning-tree enumeration identities and uniform spanning tree
correlation structure on $K_n$ (`⊤ : SimpleGraph (Fin n)`), proved entirely under standard Lean
axioms:

* Prüfer bijection on `Fin k` (`completeTreePruferEquiv`) for $k \ge 2$, recording the vertex
  degree identity $\deg_T(v) = 1 + \#\{i \mid \mathrm{code}(T)_i = v\}$, Cayley's formula
  `card_completeTreeFinset` ($(completeTreeFinset\ k).card = t(k)$), and the multinomial count
  $\binom{k-2}{d_1 - 1, \dots, d_k - 1}$ of spanning trees with prescribed degree sequence
  (`card_trees_with_degree_seq`, `prod_factorial_mul_card_trees_with_degree_seq`).
* Closed-form evaluation of the tree degree-square sum $g(k) = \sum_T \deg_T(0)^2$ via binomial
  moments of Prüfer code coordinates (`treeDegSqSum_eq_formula`, `cast_treeDegSqSum_eq_zpow`),
  together with the exact quadratic-power factorization
  $\varphi_k(n) = k^{k-4} (\tfrac{29}{2} k^2 - 11 n k + 6 n)$ (`degSqPhi_eq_zpow_mul_parabola`).
* Generalized Cayley formula (`card_trees_superset_forest`,
  `cast_card_trees_superset_forest_eq_zpow`): for any forest $\Phi$ on `Fin k` whose $r \ge 1$
  connected components partition `Fin k` into blocks $S_0, \dots, S_{r-1}$ of sizes $s_i$, the
  number of spanning trees $T \supseteq \Phi$ equals $k^{r-2} \prod_i s_i$ (read as $1$ at
  $r = 1$), proved by contracting components to a tree $\tau$ on `Fin r` with endpoint choices in
  $\prod_i S_i^{\deg_\tau(i)}$ and summing via the multinomial theorem.
* Special cases $t_2(k) = 2 k^{k-3}$, $t_3(k) = 3 k^{k-4}$, and $t_4(k) = 4 k^{k-4}$ for trees
  containing one fixed edge, an adjacent pair, or a disjoint pair (`card_trees_with_edge`,
  `card_trees_with_adj_pair`, `card_trees_with_dis_pair`), general $s$-matching tree counts
  $2^s n^{n-s-2}$ (`card_trees_with_matching`, `cast_card_trees_with_matching_eq_zpow`), and
  joint independence of $s$ mutually vertex-disjoint edges in a uniform spanning tree of $K_n$
  (`ustProb_mem_edgeSet`, `ustProb_adj_pair`, `ustProb_dis_pair`, `ustProb_matching_eq_prod`).
-/

public section

namespace Papers.arxiv_2609_26134

open scoped BigOperators

/-! ### Prüfer bijection on `Fin k`, Cayley's formula, and multinomial degree count -/

private def treeIsoFinSubTwoAddTwo {k : ℕ} (hk : 2 ≤ k) :
    {T : SimpleGraph (Fin k) // T.IsTree} ≃
      {T : SimpleGraph (Fin (k - 2 + 2)) // T.IsTree} where
  toFun T :=
    let e := finCongr (Nat.sub_add_cancel hk).symm
    ⟨e.simpleGraph T.1, (SimpleGraph.Iso.comap e.symm T.1).isTree_iff.mpr T.2⟩
  invFun T :=
    let e := finCongr (Nat.sub_add_cancel hk).symm
    ⟨e.symm.simpleGraph T.1, (SimpleGraph.Iso.comap e T.1).isTree_iff.mpr T.2⟩
  left_inv T := by ext u v; simp [Equiv.simpleGraph_apply]
  right_inv T := by ext u v; simp [Equiv.simpleGraph_apply]

/-- Prüfer bijection between spanning trees on `Fin k` ($k \ge 2$) and words in
`Fin (k - 2) → Fin k`. -/
noncomputable def completeTreePruferEquiv {k : ℕ} (hk : 2 ≤ k) :
    {T : SimpleGraph (Fin k) // T.IsTree} ≃ (Fin (k - 2) → Fin k) :=
  (treeIsoFinSubTwoAddTwo hk).trans
    ((SimpleGraph.pruferEquiv (k - 2)).trans
      (Equiv.arrowCongr (Equiv.refl _) (finCongr (Nat.sub_add_cancel hk))))

@[simp]
theorem completeTreePruferEquiv_add_two {m : ℕ} (hm : 2 ≤ m + 2)
    (T : {T : SimpleGraph (Fin (m + 2)) // T.IsTree}) :
    completeTreePruferEquiv hm T = SimpleGraph.pruferCode T.1 T.2 := by
  rcases T with ⟨T, hT⟩
  have hG : (treeIsoFinSubTwoAddTwo hm ⟨T, hT⟩).1 = T := by
    ext u v; simp [treeIsoFinSubTwoAddTwo, Equiv.simpleGraph_apply]
  funext i
  simp only [completeTreePruferEquiv, Equiv.trans_apply, SimpleGraph.pruferEquiv_apply,
    Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_symm, Equiv.refl_apply]
  have hfin : ∀ x : Fin (m + 2), finCongr (Nat.sub_add_cancel hm) x = x := fun _ ↦ by ext; rfl
  rw [hfin]
  let G := (treeIsoFinSubTwoAddTwo hm ⟨T, hT⟩).1
  let hG_tree := (treeIsoFinSubTwoAddTwo hm ⟨T, hT⟩).2
  change SimpleGraph.pruferCode G hG_tree i = SimpleGraph.pruferCode T hT i
  cases hG; rfl

/-- Under `completeTreePruferEquiv`, every vertex $v$ of a spanning tree $T$ on `Fin k` ($k \ge 2$)
has degree $1$ plus the number of occurrences of $v$ in the Prüfer code of $T$. -/
theorem natCard_neighborSet_eq_one_add_prufer_count {k : ℕ} (hk : 2 ≤ k)
    (T : {T : SimpleGraph (Fin k) // T.IsTree}) (v : Fin k) :
    Nat.card (T.1.neighborSet v) =
      1 + (Finset.univ.filter fun i : Fin (k - 2) ↦ completeTreePruferEquiv hk T i = v).card := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
    SimpleGraph.degree_eq_card_pruferCode_add_one T.1 T.2 v, add_comm]
  congr 2; ext i; simp [completeTreePruferEquiv_add_two]

/-- Bijection between `completeTreeFinset k` ($k \ge 2$) and words `Fin (k - 2) → Fin k`. -/
noncomputable def completeTreeFinsetPruferEquiv {k : ℕ} (hk : 2 ≤ k) :
    {T : SimpleGraph (Fin k) // T ∈ completeTreeFinset k} ≃ (Fin (k - 2) → Fin k) :=
  (Equiv.subtypeEquivRight fun _ ↦ mem_completeTreeFinset_iff).trans (completeTreePruferEquiv hk)

/-- Cayley's formula for all $k \ge 0$: the number of spanning trees on `Fin k` equals
`treeFormula k` ($0$ at $k = 0$, $1$ at $k = 1, 2$, and $k^{k-2}$ for $k \ge 2$). -/
theorem card_completeTreeFinset (k : ℕ) : (completeTreeFinset k).card = treeFormula k := by
  classical
  rcases k with _ | _ | m
  · have hemp : completeTreeFinset 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hT ↦
      IsEmpty.false (mem_completeTreeFinset_iff.mp hT).connected.nonempty.some
    rw [hemp, Finset.card_empty, treeFormula_zero]
  · have hsing : completeTreeFinset 1 = {⊥} := by
      ext T; rw [mem_completeTreeFinset_iff, Finset.mem_singleton]
      exact ⟨fun _ ↦ by ext u v; simp [Subsingleton.elim u v],
        fun h ↦ h ▸ SimpleGraph.IsTree.of_subsingleton⟩
    rw [hsing, Finset.card_singleton, treeFormula_one]
  · rw [treeFormula_of_two_le (by omega), ← Fintype.card_coe,
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_completeTreeFinset_iff),
      SimpleGraph.card_isTree_fin_add_two m]
    rfl

private noncomputable def wordsWithCounts (ι : Type*) [Fintype ι] {α : Type*} [Fintype α]
    (s : Finset α) (e : α → ℕ) : Finset (ι → α) := by
  classical exact Finset.univ.filter fun f : ι → α ↦
    (∀ i : ι, f i ∈ s) ∧ ∀ a ∈ s, (Finset.univ.filter fun i : ι ↦ f i = a).card = e a

private theorem mem_wordsWithCounts_iff {ι : Type*} [Fintype ι] {α : Type*} [Fintype α]
    {s : Finset α} {e : α → ℕ} {f : ι → α} :
    f ∈ wordsWithCounts ι s e ↔
      (∀ i : ι, f i ∈ s) ∧ ∀ a ∈ s,
        (@Finset.filter _ (fun i : ι ↦ f i = a) (Classical.decPred _) Finset.univ).card = e a := by
  unfold wordsWithCounts; simp

private theorem card_wordsWithCounts (ι : Type*) [Fintype ι] {α : Type*} [Fintype α]
    (s : Finset α) (e : α → ℕ) (hsum : ∑ a ∈ s, e a = Fintype.card ι) :
    (wordsWithCounts ι s e).card = Nat.multinomial s e := by
  classical
  induction s using Finset.cons_induction generalizing ι with
  | empty =>
    simp only [Finset.sum_empty] at hsum
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hsum.symm
    have hsing : wordsWithCounts ι ∅ e = {isEmptyElim} := by
      ext f; simp [mem_wordsWithCounts_iff, Subsingleton.elim f isEmptyElim]
    rw [hsing, Finset.card_singleton, Nat.multinomial_empty]
  | cons x s hx ih =>
    rw [Finset.sum_cons] at hsum
    rw [Nat.multinomial_cons hx e]
    let P := (Finset.univ : Finset ι).powersetCard (e x)
    have hmaps : ∀ f ∈ wordsWithCounts ι (s.cons x hx) e,
        (Finset.univ.filter fun i : ι ↦ f i = x) ∈ P := fun f hf ↦ by
      rw [mem_wordsWithCounts_iff] at hf
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.filter_congr_decidable _ _ (Classical.decPred _)]
      exact hf.2 x (Finset.mem_cons_self x s)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ I ∈ P,
        ((wordsWithCounts ι (s.cons x hx) e).filter
          fun f ↦ (Finset.univ.filter fun i : ι ↦ f i = x) = I).card =
          Nat.multinomial s e := by
      intro I hIP
      have hIc : I.card = e x := (Finset.mem_powersetCard.mp hIP).2
      have hcompl_card : ∑ a ∈ s, e a = Fintype.card (Iᶜ : Finset ι) := by
        rw [Fintype.card_coe, Finset.card_compl]; omega
      rw [← ih (Iᶜ : Finset ι) hcompl_card]
      refine Finset.card_bij (fun f _ (j : (Iᶜ : Finset ι)) ↦ f j.1)
        (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ hEq ↦ ?_) (fun g hg ↦ ?_)
      · obtain ⟨hfW, hfI⟩ := Finset.mem_filter.mp hf
        obtain ⟨hf_mem, hf_cnt⟩ := mem_wordsWithCounts_iff.mp hfW
        refine mem_wordsWithCounts_iff.mpr ⟨?_, fun a has ↦ ?_⟩
        · rintro ⟨i, hi⟩
          have hix : f i ≠ x := by
            intro hfx
            have hi_in : i ∈ I := by
              rw [← hfI]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
            exact Finset.mem_compl.mp hi hi_in
          exact (Finset.mem_cons.mp (hf_mem i)).resolve_left hix
        · rw [← hf_cnt a (Finset.mem_cons_of_mem has)]
          refine Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ ?_)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ?_)
          · simpa using hj
          · have hfa : f i = a := by simpa using hi
            have hiI : i ∈ Iᶜ := Finset.mem_compl.mpr fun hi_in ↦ by
              rw [← hfI, Finset.mem_filter] at hi_in
              exact hx ((hi_in.2.symm.trans hfa) ▸ has)
            exact ⟨⟨i, hiI⟩, by simpa using hfa, rfl⟩
      · obtain ⟨_, hf₁I⟩ := Finset.mem_filter.mp hf₁
        obtain ⟨_, hf₂I⟩ := Finset.mem_filter.mp hf₂
        funext i
        by_cases hi : i ∈ I
        · have h1 : f₁ i = x := by rw [← hf₁I, Finset.mem_filter] at hi; exact hi.2
          have h2 : f₂ i = x := by rw [← hf₂I, Finset.mem_filter] at hi; exact hi.2
          exact h1.trans h2.symm
        · exact congr_fun hEq ⟨i, Finset.mem_compl.mpr hi⟩
      · obtain ⟨hg_mem, hg_cnt⟩ := mem_wordsWithCounts_iff.mp hg
        let f : ι → α := fun i ↦ if hi : i ∈ I then x else g ⟨i, Finset.mem_compl.mpr hi⟩
        have hfI : (Finset.univ.filter fun i : ι ↦ f i = x) = I := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          split_ifs with hi
          · simp [hi]
          · simp only [hi, iff_false]; exact fun hgx ↦ hx (hgx ▸ hg_mem _)
        have hfW : f ∈ wordsWithCounts ι (s.cons x hx) e := by
          refine mem_wordsWithCounts_iff.mpr ⟨fun i ↦ ?_, fun a ha ↦ ?_⟩
          · dsimp only [f]; split_ifs
            · exact Finset.mem_cons_self x s
            · exact Finset.mem_cons_of_mem (hg_mem _)
          · rw [← Finset.filter_congr_decidable _ (fun i : ι ↦ f i = a) _]
            rcases Finset.mem_cons.mp ha with rfl | has
            · rw [hfI, hIc]
            · rw [← hg_cnt a has]
              refine Finset.card_bij (fun i hi ↦ ⟨i, ?_⟩) (fun i hi ↦ ?_)
                (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun j hj ↦ ?_)
              · rw [Finset.mem_compl]; intro hiI
                have hfa : f i = a := by simpa using hi
                have hfx : f i = x := by simp [f, hiI]
                exact hx ((hfx.symm.trans hfa) ▸ has)
              · have hfa : f i = a := by simpa using hi
                have hiI : i ∉ I := fun hiI ↦
                  hx (((by simp [f, hiI] : f i = x).symm.trans hfa) ▸ has)
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                simpa [f, hiI] using hfa
              · rcases j with ⟨i, hi⟩
                have hga : g ⟨i, hi⟩ = a := by simpa using hj
                have hiI : i ∉ I := Finset.mem_compl.mp hi
                exact ⟨i, by simp [f, hiI, hga], rfl⟩
        exact ⟨f, Finset.mem_filter.mpr ⟨hfW, hfI⟩,
          by funext ⟨i, hi⟩; simp [f, Finset.mem_compl.mp hi]⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, hsum]

/-- Prüfer's multinomial formula: for $k \ge 2$ and prescribed vertex degrees $d : \mathrm{Fin}\ k
\to \mathbb{N}$ with $d(v) \ge 1$ and $\sum_v d(v) = 2k - 2$, the number of spanning trees on
`Fin k` with degree sequence $d$ equals $\binom{k - 2}{d_0 - 1, \dots, d_{k-1} - 1}$. -/
theorem card_trees_with_degree_seq {k : ℕ} (hk : 2 ≤ k) (d : Fin k → ℕ)
    (hd_pos : ∀ v : Fin k, 1 ≤ d v) (hd_sum : ∑ v : Fin k, d v = 2 * k - 2) :
    ((completeTreeFinset k).filter fun T ↦ ∀ v : Fin k, Nat.card (T.neighborSet v) = d v).card =
      Nat.multinomial Finset.univ (fun v : Fin k ↦ d v - 1) := by
  classical
  have he_sum : ∑ v ∈ (Finset.univ : Finset (Fin k)), (d v - 1) = Fintype.card (Fin (k - 2)) := by
    have hadd : (∑ v : Fin k, (d v - 1)) + ∑ _v : Fin k, 1 = ∑ v : Fin k, d v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hd_pos v)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hd_sum] at hadd
    rw [Fintype.card_fin]; omega
  rw [← card_wordsWithCounts (Fin (k - 2)) Finset.univ (fun v ↦ d v - 1) he_sum]
  let eqv := completeTreeFinsetPruferEquiv hk
  refine Finset.card_bij (fun T hT ↦ eqv ⟨T, (Finset.mem_filter.mp hT).1⟩)
    (fun T hT ↦ ?_) (fun _ _ _ _ hEq ↦ congrArg Subtype.val (eqv.injective hEq)) (fun f hf ↦ ?_)
  · obtain ⟨hTm, hTd⟩ := Finset.mem_filter.mp hT
    refine mem_wordsWithCounts_iff.mpr ⟨fun _ ↦ Finset.mem_univ _, fun v _ ↦ ?_⟩
    have hdeg := natCard_neighborSet_eq_one_add_prufer_count hk
      ⟨T, mem_completeTreeFinset_iff.mp hTm⟩ v
    dsimp only at hdeg; rw [hTd v] at hdeg
    have hfilt : (@Finset.filter _ (fun i : Fin (k - 2) ↦ eqv ⟨T, hTm⟩ i = v)
        (Classical.decPred _) Finset.univ) =
        Finset.univ.filter fun i : Fin (k - 2) ↦
          completeTreePruferEquiv hk ⟨T, mem_completeTreeFinset_iff.mp hTm⟩ i = v := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    rw [hfilt]; omega
  · obtain ⟨_, hf_cnt⟩ := mem_wordsWithCounts_iff.mp hf
    let Tsub := eqv.symm f
    refine ⟨Tsub.1, Finset.mem_filter.mpr ⟨Tsub.2, fun v ↦ ?_⟩, eqv.apply_symm_apply f⟩
    have hdeg := natCard_neighborSet_eq_one_add_prufer_count hk
      ⟨Tsub.1, mem_completeTreeFinset_iff.mp Tsub.2⟩ v
    have hcode : completeTreePruferEquiv hk ⟨Tsub.1, mem_completeTreeFinset_iff.mp Tsub.2⟩ = f :=
      eqv.apply_symm_apply f
    dsimp only at hdeg
    have hfilt : (Finset.univ.filter fun i : Fin (k - 2) ↦
        completeTreePruferEquiv hk ⟨Tsub.1, mem_completeTreeFinset_iff.mp Tsub.2⟩ i = v) =
        @Finset.filter _ (fun i : Fin (k - 2) ↦ f i = v) (Classical.decPred _) Finset.univ := by
      ext i; simp [hcode]
    rw [hfilt, hf_cnt v (Finset.mem_univ v)] at hdeg
    have := hd_pos v; omega

/-- Factorial form of Prüfer's multinomial formula:
$(\prod_v (d(v) - 1)!) \cdot \#\{T \mid \deg_T = d\} = (k - 2)!$. -/
theorem prod_factorial_mul_card_trees_with_degree_seq {k : ℕ} (hk : 2 ≤ k) (d : Fin k → ℕ)
    (hd_pos : ∀ v : Fin k, 1 ≤ d v) (hd_sum : ∑ v : Fin k, d v = 2 * k - 2) :
    (∏ v : Fin k, (d v - 1).factorial) *
      ((completeTreeFinset k).filter
        fun T ↦ ∀ v : Fin k, Nat.card (T.neighborSet v) = d v).card =
      (k - 2).factorial := by
  have he_sum : ∑ v : Fin k, (d v - 1) = k - 2 := by
    have hadd : (∑ v : Fin k, (d v - 1)) + ∑ _v : Fin k, 1 = ∑ v : Fin k, d v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hd_pos v)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hd_sum] at hadd
    omega
  rw [card_trees_with_degree_seq hk d hd_pos hd_sum, Nat.multinomial_spec, he_sum]

/-! ### Tree degree-square sum $g(k)$ and $\varphi_k$ factorization -/

private theorem card_words_fixing_subset {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (A : Finset ι) (v₀ : α) [DecidablePred fun f : ι → α ↦ ∀ i ∈ A, f i = v₀] :
    (Finset.univ.filter fun f : ι → α ↦ ∀ i ∈ A, f i = v₀).card =
      (Fintype.card α) ^ (Fintype.card ι - A.card) := by
  rw [← Fintype.card_coe]
  let φ : {f : ι → α // f ∈ Finset.univ.filter fun f : ι → α ↦ ∀ i ∈ A, f i = v₀} ≃
      ((Aᶜ : Finset ι) → α) :=
    { toFun := fun f x ↦ f.1 x.1
      invFun := fun g ↦ ⟨fun i ↦ if hi : i ∈ A then v₀ else g ⟨i, Finset.mem_compl.mpr hi⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by simp [hi]⟩⟩
      left_inv := fun ⟨f, hf⟩ ↦ by
        ext i; dsimp only; split_ifs with hi
        · exact ((Finset.mem_filter.mp hf).2 i hi).symm
        · rfl
      right_inv := fun g ↦ by
        ext ⟨i, hi⟩; simp [Finset.mem_compl.mp hi] }
  rw [Fintype.card_congr φ, Fintype.card_fun, Fintype.card_coe, Finset.card_compl]

/-- Exact evaluation of $g(k) = \sum_{T} \deg_T(0)^2$ over all spanning trees $T$ on `Fin k`:
$g(0) = g(1) = 0$, $g(2) = 1$, $g(3) = 6$, and
$g(k) = k^{k-2} + 3(k - 2) k^{k-3} + (k - 2)(k - 3) k^{k-4}$ for $k \ge 4$. -/
theorem treeDegSqSum_eq_formula (k : ℕ) : treeDegSqSum k = treeDegSqFormula k := by
  rcases k with _ | _ | m
  · simp
  · simp
  · rw [treeDegSqSum_eq_of_le (by omega)]
    let v₀ : Fin (m + 2) := ⟨0, by omega⟩
    let eqv := completeTreeFinsetPruferEquiv (k := m + 2) (by omega)
    let X : (Fin m → Fin (m + 2)) → ℕ :=
      fun f ↦ (Finset.univ.filter fun i : Fin m ↦ f i = v₀).card
    have hbij : (∑ T ∈ completeTreeFinset (m + 2), (Nat.card (T.neighborSet v₀)) ^ 2) =
        ∑ f : Fin m → Fin (m + 2), (1 + X f) ^ 2 := by
      rw [← Finset.sum_coe_sort (completeTreeFinset (m + 2))]
      refine Fintype.sum_equiv eqv _ _ fun T ↦ ?_
      have hdeg := natCard_neighborSet_eq_one_add_prufer_count (k := m + 2) (by omega)
        ⟨T.1, mem_completeTreeFinset_iff.mp T.2⟩ v₀
      dsimp only at hdeg; rw [hdeg]; rfl
    have hX_sum : ∀ f : Fin m → Fin (m + 2), X f = ∑ i : Fin m, if f i = v₀ then 1 else 0 :=
      fun _ ↦ by simp [X]
    have hexp : (∑ f : Fin m → Fin (m + 2), (1 + X f) ^ 2) =
        (∑ _f : Fin m → Fin (m + 2), 1) + 2 * (∑ f : Fin m → Fin (m + 2), X f) +
          ∑ f : Fin m → Fin (m + 2), (X f) ^ 2 := by
      have hpt : ∀ f : Fin m → Fin (m + 2), (1 + X f) ^ 2 = 1 + 2 * X f + (X f) ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hS0 : (∑ _f : Fin m → Fin (m + 2), (1 : ℕ)) = (m + 2) ^ m := by simp
    rw [hbij, hexp]
    rcases m with _ | _ | r
    · have hX0 : ∀ f : Fin 0 → Fin 2, X f = 0 := fun _ ↦ by simp [X]
      simp [hX0]
    · have hX1 : (∑ f : Fin 1 → Fin 3, X f) = 1 := by
        simp_rw [hX_sum]; rw [Finset.sum_comm]
        simp only [← Finset.card_filter]
        simpa using card_words_fixing_subset ({0} : Finset (Fin 1)) v₀
      have hX2 : (∑ f : Fin 1 → Fin 3, (X f) ^ 2) = 1 := by
        have hsq : ∀ f : Fin 1 → Fin 3, (X f) ^ 2 = X f := fun f ↦ by
          rw [hX_sum, Fin.sum_univ_one]; split_ifs <;> norm_num
        simp_rw [hsq]; exact hX1
      simp [hS0, hX1, hX2]
    · have h1_pt : ∀ i : Fin (r + 2),
          (Finset.univ.filter fun f : Fin (r + 2) → Fin (r + 4) ↦ f i = v₀).card =
            (r + 4) ^ (r + 1) := fun i ↦ by
        simpa using card_words_fixing_subset ({i} : Finset (Fin (r + 2))) v₀
      have hS1 : (∑ f : Fin (r + 2) → Fin (r + 4), X f) = (r + 2) * (r + 4) ^ (r + 1) := by
        simp_rw [hX_sum]; rw [Finset.sum_comm]
        have hinner : ∀ i : Fin (r + 2),
            (∑ f : Fin (r + 2) → Fin (r + 4), if f i = v₀ then 1 else 0) = (r + 4) ^ (r + 1) :=
          fun i ↦ by rw [← h1_pt i, Finset.card_filter]
        simp [hinner]
      have h2_off : ∀ {i j : Fin (r + 2)}, j ≠ i →
          (Finset.univ.filter fun f : Fin (r + 2) → Fin (r + 4) ↦ f i = v₀ ∧ f j = v₀).card =
            (r + 4) ^ r := fun {i j} hji ↦ by
        have hfilt : (Finset.univ.filter fun f : Fin (r + 2) → Fin (r + 4) ↦ f i = v₀ ∧ f j = v₀) =
            Finset.univ.filter fun f ↦ ∀ t ∈ ({i, j} : Finset (Fin (r + 2))), f t = v₀ :=
          Finset.filter_congr fun _ _ ↦ by simp
        rw [hfilt, card_words_fixing_subset, Finset.card_pair hji.symm]
        simp
      have hS2 : (∑ f : Fin (r + 2) → Fin (r + 4), (X f) ^ 2) =
          (r + 2) * (r + 4) ^ (r + 1) + (r + 2) * (r + 1) * (r + 4) ^ r := by
        have hXsq : ∀ f : Fin (r + 2) → Fin (r + 4),
            (X f) ^ 2 = ∑ i : Fin (r + 2), ∑ j : Fin (r + 2),
              if f i = v₀ ∧ f j = v₀ then 1 else 0 := fun f ↦ by
          rw [sq, hX_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp_all
        simp_rw [hXsq]; rw [Finset.sum_comm]
        have hrow : ∀ i : Fin (r + 2),
            (∑ f : Fin (r + 2) → Fin (r + 4), ∑ j : Fin (r + 2),
              if f i = v₀ ∧ f j = v₀ then 1 else 0) =
              (r + 4) ^ (r + 1) + (r + 1) * (r + 4) ^ r := fun i ↦ by
          rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hdiag : (∑ f : Fin (r + 2) → Fin (r + 4), if f i = v₀ ∧ f i = v₀ then 1 else 0) =
              (r + 4) ^ (r + 1) := by simp only [and_self, ← Finset.card_filter, h1_pt i]
          have hoff : (∑ j ∈ Finset.univ.erase i, ∑ f : Fin (r + 2) → Fin (r + 4),
              if f i = v₀ ∧ f j = v₀ then 1 else 0) = (r + 1) * (r + 4) ^ r := by
            have hterm : ∀ j ∈ Finset.univ.erase i,
                (∑ f : Fin (r + 2) → Fin (r + 4), if f i = v₀ ∧ f j = v₀ then 1 else 0) =
                  (r + 4) ^ r := fun j hj ↦ by
              rw [← Finset.card_filter]; exact h2_off (Finset.ne_of_mem_erase hj)
            rw [Finset.sum_congr rfl hterm, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]; rfl
          rw [hdiag, hoff]
        simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_assoc]
      rw [hS0, hS1, hS2, treeDegSqFormula_of_four_le (by omega)]
      have hsub : r + 4 - 2 = r + 2 ∧ r + 4 - 3 = r + 1 ∧ r + 4 - 4 = r := by omega
      rw [hsub.1, hsub.2.1, hsub.2.2]; ring

@[simp]
theorem cast_treeDegSqSum_eq_zpow {k : ℕ} (hk : 1 ≤ k) :
    (treeDegSqSum k : ℝ) =
      (k : ℝ) ^ ((k : ℤ) - 2) + 3 * ((k : ℝ) - 2) * (k : ℝ) ^ ((k : ℤ) - 3) +
        ((k : ℝ) - 2) * ((k : ℝ) - 3) * (k : ℝ) ^ ((k : ℤ) - 4) := by
  rw [treeDegSqSum_eq_formula, cast_treeDegSqFormula_eq_zpow hk]

theorem cast_treeDegSqSum_eq_poly_zpow {k : ℕ} (hk : 1 ≤ k) :
    (treeDegSqSum k : ℝ) =
      (k : ℝ) ^ ((k : ℤ) - 4) * (5 * (k : ℝ) ^ 2 - 11 * (k : ℝ) + 6) := by
  rw [treeDegSqSum_eq_formula, cast_treeDegSqFormula_eq_poly_zpow hk]

/-- Exact quadratic-power decomposition $\varphi_k(n) = k^{k-4} h_n(k)$ for all $k \ge 1$. -/
theorem degSqPhi_eq_zpow_mul_parabola {n k : ℕ} (hk : 1 ≤ k) :
    degSqPhi n k = (k : ℝ) ^ ((k : ℤ) - 4) * degSqParabola n (k : ℝ) := by
  rw [degSqPhi_def, cast_treeDegSqSum_eq_poly_zpow hk, degSqParabola_def]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp2 : (k : ℝ) ^ ((k : ℤ) - 2) = (k : ℝ) ^ ((k : ℤ) - 4) * (k : ℝ) ^ 2 := by
    have he : ((k : ℤ) - 2) = ((k : ℤ) - 4) + (2 : ℕ) := by omega
    rw [he, zpow_add₀ hk0, zpow_natCast]
  rw [hp2]; ring

/-! ### Generalized Cayley formula: spanning trees containing a prescribed forest -/

section PrescribedForest

private noncomputable def blockOf {k r : ℕ} {S : Fin r → Finset (Fin k)}
    (hS_cov : Finset.univ.biUnion S = Finset.univ) (x : Fin k) : Fin r :=
  Classical.choose (by have hx : x ∈ Finset.univ.biUnion S := hS_cov.symm ▸ Finset.mem_univ x
                       simpa using hx)

private theorem mem_blockOf {k r : ℕ} {S : Fin r → Finset (Fin k)}
    (hS_cov : Finset.univ.biUnion S = Finset.univ) (x : Fin k) : x ∈ S (blockOf hS_cov x) :=
  Classical.choose_spec (by have hx : x ∈ Finset.univ.biUnion S := hS_cov.symm ▸ Finset.mem_univ x
                            simpa using hx)

private theorem blockOf_eq_iff {k r : ℕ} {S : Fin r → Finset (Fin k)}
    (hS_disj : Pairwise fun i j : Fin r ↦ Disjoint (S i) (S j))
    (hS_cov : Finset.univ.biUnion S = Finset.univ) {x : Fin k} {i : Fin r} :
    blockOf hS_cov x = i ↔ x ∈ S i :=
  ⟨fun h ↦ h ▸ mem_blockOf hS_cov x, fun hxi ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (hS_disj hne) (mem_blockOf hS_cov x) hxi⟩

private theorem sum_card_blocks {k r : ℕ} {S : Fin r → Finset (Fin k)}
    (hS_disj : Pairwise fun i j : Fin r ↦ Disjoint (S i) (S j))
    (hS_cov : Finset.univ.biUnion S = Finset.univ) : ∑ i : Fin r, (S i).card = k := by
  have hc := Finset.card_biUnion (s := Finset.univ) (t := S) fun _ _ _ _ hij ↦ hS_disj hij
  rw [← hc, hS_cov, Finset.card_univ, Fintype.card_fin]

private theorem reachable_iff_blockOf_eq {k r : ℕ} {S : Fin r → Finset (Fin k)}
    (hS_disj : Pairwise fun i j : Fin r ↦ Disjoint (S i) (S j))
    (hS_cov : Finset.univ.biUnion S = Finset.univ) {Φ : SimpleGraph (Fin k)}
    (hΦ_comp : ∀ u v : Fin k, Φ.Reachable u v ↔ ∃ i : Fin r, u ∈ S i ∧ v ∈ S i)
    (u v : Fin k) : Φ.Reachable u v ↔ blockOf hS_cov u = blockOf hS_cov v := by
  rw [hΦ_comp]
  refine ⟨fun ⟨i, hu, hv⟩ ↦ ?_, fun hEq ↦ ⟨blockOf hS_cov u, mem_blockOf hS_cov u, ?_⟩⟩
  · rw [(blockOf_eq_iff hS_disj hS_cov).mpr hu, (blockOf_eq_iff hS_disj hS_cov).mpr hv]
  · rw [hEq]; exact mem_blockOf hS_cov v

private theorem compCount_forest_eq {k r : ℕ} {S : Fin r → Finset (Fin k)}
    (hS_ne : ∀ i : Fin r, (S i).Nonempty)
    (hS_disj : Pairwise fun i j : Fin r ↦ Disjoint (S i) (S j))
    (hS_cov : Finset.univ.biUnion S = Finset.univ) {Φ : SimpleGraph (Fin k)}
    (hΦ_comp : ∀ u v : Fin k, Φ.Reachable u v ↔ ∃ i : Fin r, u ∈ S i ∧ v ∈ S i) :
    compCount Φ = r := by
  rw [compCount_def]
  let f : Φ.ConnectedComponent → Fin r :=
    SimpleGraph.ConnectedComponent.lift (blockOf hS_cov) fun u v p _ ↦
      (reachable_iff_blockOf_eq hS_disj hS_cov hΦ_comp u v).mp p.reachable
  have hbij : Function.Bijective f :=
    ⟨fun c₁ c₂ hEq ↦ by
      obtain ⟨u, rfl⟩ := c₁.exists_rep; obtain ⟨v, rfl⟩ := c₂.exists_rep
      simp only [f] at hEq
      exact SimpleGraph.ConnectedComponent.sound
        ((reachable_iff_blockOf_eq hS_disj hS_cov hΦ_comp u v).mpr hEq),
     fun i ↦ let ⟨u, hu⟩ := hS_ne i
      ⟨Φ.connectedComponentMk u, by
        simp [f, (blockOf_eq_iff hS_disj hS_cov).mpr hu]⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

private theorem intra_block_adj_iff {k r : ℕ} {S : Fin r → Finset (Fin k)}
    (hS_disj : Pairwise fun i j : Fin r ↦ Disjoint (S i) (S j))
    (hS_cov : Finset.univ.biUnion S = Finset.univ) {Φ T : SimpleGraph (Fin k)}
    (hΦ_comp : ∀ u v : Fin k, Φ.Reachable u v ↔ ∃ i : Fin r, u ∈ S i ∧ v ∈ S i)
    (hT : T.IsTree) (hΦT : Φ ≤ T) {u v : Fin k} :
    T.Adj u v ∧ blockOf hS_cov u = blockOf hS_cov v ↔ Φ.Adj u v := by
  refine ⟨fun ⟨hadj, hblk⟩ ↦ ?_, fun hadj ↦ ⟨hΦT hadj,
    (reachable_iff_blockOf_eq hS_disj hS_cov hΦ_comp u v).mp hadj.reachable⟩⟩
  obtain ⟨p, hp⟩ := ((reachable_iff_blockOf_eq hS_disj hS_cov hΦ_comp u v).mpr hblk).exists_isPath
  have hpath := congrArg SimpleGraph.Walk.edges <| congrArg Subtype.val <|
    (hT.isAcyclic.subsingleton_path u v).elim ⟨p.mapLe hΦT, hp.mapLe hΦT⟩
      (SimpleGraph.Path.singleton hadj)
  simp only [SimpleGraph.Walk.edges_map, SimpleGraph.Hom.coe_ofLE, Sym2.map_id, List.map_id_fun,
    id_eq, SimpleGraph.Path.singleton_coe, SimpleGraph.Walk.edges_cons,
    SimpleGraph.Walk.edges_nil] at hpath
  exact p.adj_of_mem_edges (by simp [hpath])

private theorem cross_block_edge_unique {k r : ℕ} {S : Fin r → Finset (Fin k)}
    (hS_disj : Pairwise fun i j : Fin r ↦ Disjoint (S i) (S j))
    (hS_cov : Finset.univ.biUnion S = Finset.univ) {Φ T : SimpleGraph (Fin k)}
    (hΦ_comp : ∀ u v : Fin k, Φ.Reachable u v ↔ ∃ i : Fin r, u ∈ S i ∧ v ∈ S i)
    (hT : T.IsTree) (hΦT : Φ ≤ T) {i j : Fin r} (hij : i ≠ j)
    {u₁ u₂ v₁ v₂ : Fin k} (hu₁ : u₁ ∈ S i) (hu₂ : u₂ ∈ S i)
    (hv₁ : v₁ ∈ S j) (hv₂ : v₂ ∈ S j) (h₁ : T.Adj u₁ v₁) (h₂ : T.Adj u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨p, hp⟩ := ((hΦ_comp u₁ u₂).mpr ⟨i, hu₁, hu₂⟩).exists_isPath
  obtain ⟨q, hq⟩ := ((hΦ_comp v₁ v₂).mpr ⟨j, hv₁, hv₂⟩).exists_isPath
  have hp_supp : ∀ w ∈ p.support, blockOf hS_cov w = i := fun w hw ↦ by
    obtain ⟨p₀, _, rfl⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hw
    rw [← (reachable_iff_blockOf_eq hS_disj hS_cov hΦ_comp u₁ w).mp p₀.reachable,
      (blockOf_eq_iff hS_disj hS_cov).mpr hu₁]
  have hq_supp : ∀ w ∈ q.support, blockOf hS_cov w = j := fun w hw ↦ by
    obtain ⟨q₀, _, rfl⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hw
    rw [← (reachable_iff_blockOf_eq hS_disj hS_cov hΦ_comp v₁ w).mp q₀.reachable,
      (blockOf_eq_iff hS_disj hS_cov).mpr hv₁]
  let p' := p.mapLe hΦT; let q' := q.mapLe hΦT
  have hu₁_not_q : u₁ ∉ q'.support := fun hmem ↦ by
    simp only [q', SimpleGraph.Walk.support_map, SimpleGraph.Hom.coe_ofLE, List.map_id_fun,
      id_eq] at hmem
    exact hij (((blockOf_eq_iff hS_disj hS_cov).mpr hu₁).symm.trans (hq_supp u₁ hmem))
  have hv₂_not_p : v₂ ∉ p'.support := fun hmem ↦ by
    simp only [p', SimpleGraph.Walk.support_map, SimpleGraph.Hom.coe_ofLE, List.map_id_fun,
      id_eq] at hmem
    exact hij ((hp_supp v₂ hmem).symm.trans ((blockOf_eq_iff hS_disj hS_cov).mpr hv₂))
  have hw₁ : (SimpleGraph.Walk.cons h₁ q').IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff h₁ q').mpr ⟨hq.mapLe hΦT, hu₁_not_q⟩
  have hw₂ : (p'.concat h₂).IsPath := (hp.mapLe hΦT).concat hv₂_not_p h₂
  have hwalk_eq : SimpleGraph.Walk.cons h₁ q' = p'.concat h₂ :=
    Subtype.mk.inj <| (hT.isAcyclic.subsingleton_path u₁ v₂).elim ⟨_, hw₁⟩ ⟨_, hw₂⟩
  have hedge_mem : s(u₁, v₁) ∈ (p'.concat h₂).edges := by rw [← hwalk_eq]; simp
  simp only [SimpleGraph.Walk.edges_concat, p', SimpleGraph.Walk.edges_map,
    SimpleGraph.Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq, List.concat_eq_append,
    List.mem_append, List.mem_singleton] at hedge_mem
  rcases hedge_mem with hp_edge | hsym_eq
  · have hblk := (reachable_iff_blockOf_eq hS_disj hS_cov hΦ_comp u₁ v₁).mp
      (p.adj_of_mem_edges hp_edge).reachable
    rw [(blockOf_eq_iff hS_disj hS_cov).mpr hu₁, (blockOf_eq_iff hS_disj hS_cov).mpr hv₁] at hblk
    exact absurd hblk hij
  · rcases Sym2.eq_iff.mp hsym_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd (((blockOf_eq_iff hS_disj hS_cov).mpr hu₁).symm.trans
        ((blockOf_eq_iff hS_disj hS_cov).mpr hv₂)) hij

private def contractGraph {k r : ℕ} (S : Fin r → Finset (Fin k)) (T : SimpleGraph (Fin k)) :
    SimpleGraph (Fin r) where
  Adj i j := i ≠ j ∧ ∃ u ∈ S i, ∃ v ∈ S j, T.Adj u v
  symm := ⟨fun _ _ ⟨hij, u, hu, v, hv, hadj⟩ ↦ ⟨hij.symm, v, hv, u, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem isTree_contractGraph {k r : ℕ} (hr : 1 ≤ r) {S : Fin r → Finset (Fin k)}
    (hS_ne : ∀ i : Fin r, (S i).Nonempty)
    (hS_disj : Pairwise fun i j : Fin r ↦ Disjoint (S i) (S j))
    (hS_cov : Finset.univ.biUnion S = Finset.univ) {Φ T : SimpleGraph (Fin k)}
    (hΦ_acyc : Φ.IsAcyclic)
    (hΦ_comp : ∀ u v : Fin k, Φ.Reachable u v ↔ ∃ i : Fin r, u ∈ S i ∧ v ∈ S i)
    (hT : T.IsTree) (hΦT : Φ ≤ T) : (contractGraph S T).IsTree := by
  classical
  set τ := contractGraph S T
  have hwalk_lift : ∀ {x y : Fin k}, T.Walk x y →
      τ.Reachable (blockOf hS_cov x) (blockOf hS_cov y) := fun w ↦ by
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b _ hadj _ ih =>
      by_cases hab : blockOf hS_cov a = blockOf hS_cov b
      · rwa [hab]
      · exact (show τ.Adj (blockOf hS_cov a) (blockOf hS_cov b) from
          ⟨hab, a, mem_blockOf hS_cov a, b, mem_blockOf hS_cov b, hadj⟩).reachable.trans ih
  have hconn : τ.Connected := by
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    refine ⟨fun i j ↦ ?_⟩
    obtain ⟨u, hu⟩ := hS_ne i; obtain ⟨v, hv⟩ := hS_ne j
    obtain ⟨w⟩ := hT.connected u v
    have hrw := hwalk_lift w
    rwa [(blockOf_eq_iff hS_disj hS_cov).mpr hu, (blockOf_eq_iff hS_disj hS_cov).mpr hv] at hrw
  rw [SimpleGraph.isTree_iff_connected_and_card]; refine ⟨hconn, ?_⟩
  rw [Nat.card_fin, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have hT_card : T.edgeFinset.card + 1 = k := by simpa using hT.card_edgeFinset
  have hΦ_card : Φ.edgeFinset.card + r = k := by
    rw [← compCount_forest_eq hS_ne hS_disj hS_cov hΦ_comp]
    exact card_edgeFinset_add_compCount hΦ_acyc
  let E_in := T.edgeFinset.filter (· ∈ Φ.edgeSet)
  let E_cross := T.edgeFinset.filter (· ∉ Φ.edgeSet)
  have hpart : E_in.card + E_cross.card = T.edgeFinset.card :=
    Finset.card_filter_add_card_filter_not (· ∈ Φ.edgeSet)
  have hEin_eq : E_in = Φ.edgeFinset := by
    ext e; simp only [E_in, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨SimpleGraph.edgeSet_mono hΦT h, h⟩⟩
  have hEcross_card : E_cross.card = τ.edgeFinset.card := by
    refine Finset.card_bij (fun e _ ↦ Sym2.map (blockOf hS_cov) e)
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_) (fun e he ↦ ?_)
    · rcases e with ⟨u, v⟩
      simp only [E_cross, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet] at he
      exact SimpleGraph.mem_edgeFinset.mpr ⟨fun hblk ↦
        he.2 ((intra_block_adj_iff hS_disj hS_cov hΦ_comp hT hΦT).mp ⟨he.1, hblk⟩),
        u, mem_blockOf hS_cov u, v, mem_blockOf hS_cov v, he.1⟩
    · rcases e₁ with ⟨u₁, v₁⟩; rcases e₂ with ⟨u₂, v₂⟩
      simp only [E_cross, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet] at he₁ he₂
      have hne₁ : blockOf hS_cov u₁ ≠ blockOf hS_cov v₁ := fun hblk ↦
        he₁.2 ((intra_block_adj_iff hS_disj hS_cov hΦ_comp hT hΦT).mp ⟨he₁.1, hblk⟩)
      change s(blockOf hS_cov u₁, blockOf hS_cov v₁) =
        s(blockOf hS_cov u₂, blockOf hS_cov v₂) at hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨hbu, hbv⟩ | ⟨hbu, hbv⟩
      · obtain ⟨rfl, rfl⟩ := cross_block_edge_unique hS_disj hS_cov hΦ_comp hT hΦT hne₁
          (mem_blockOf hS_cov u₁) ((blockOf_eq_iff hS_disj hS_cov).mp hbu.symm)
          (mem_blockOf hS_cov v₁) ((blockOf_eq_iff hS_disj hS_cov).mp hbv.symm) he₁.1 he₂.1
        rfl
      · obtain ⟨rfl, rfl⟩ := cross_block_edge_unique hS_disj hS_cov hΦ_comp hT hΦT hne₁
          (mem_blockOf hS_cov u₁) ((blockOf_eq_iff hS_disj hS_cov).mp hbu.symm)
          (mem_blockOf hS_cov v₁) ((blockOf_eq_iff hS_disj hS_cov).mp hbv.symm) he₁.1 he₂.1.symm
        exact Sym2.eq_swap
    · rcases e with ⟨i, j⟩
      rcases SimpleGraph.mem_edgeFinset.mp he with ⟨hij, u, hu, v, hv, hadj⟩
      have hnΦ : s(u, v) ∉ Φ.edgeSet := fun hΦuv ↦ hij <|
        ((blockOf_eq_iff hS_disj hS_cov).mpr hu).symm.trans <|
          ((reachable_iff_blockOf_eq hS_disj hS_cov hΦ_comp u v).mp hΦuv.reachable).trans
            ((blockOf_eq_iff hS_disj hS_cov).mpr hv)
      exact ⟨s(u, v), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, hnΦ⟩,
        by simp [(blockOf_eq_iff hS_disj hS_cov).mpr hu, (blockOf_eq_iff hS_disj hS_cov).mpr hv]⟩
  rw [hEin_eq, hEcross_card] at hpart; omega

private noncomputable def endpointMap {k r : ℕ} (S : Fin r → Finset (Fin k))
    (T : SimpleGraph (Fin k)) (i : Fin r) (j : (contractGraph S T).neighborSet i) : S i :=
  ⟨Classical.choose j.2.2, (Classical.choose_spec j.2.2).1⟩

private theorem endpointMap_spec {k r : ℕ} (S : Fin r → Finset (Fin k))
    (T : SimpleGraph (Fin k)) (i : Fin r) (j : (contractGraph S T).neighborSet i) :
    ∃ v ∈ S j.1, T.Adj (endpointMap S T i j).1 v :=
  (Classical.choose_spec j.2.2).2

private def expandGraph {k r : ℕ} {S : Fin r → Finset (Fin k)}
    (hS_disj : Pairwise fun i j : Fin r ↦ Disjoint (S i) (S j)) (Φ : SimpleGraph (Fin k))
    (τ : SimpleGraph (Fin r)) (f : ∀ i : Fin r, τ.neighborSet i → S i) : SimpleGraph (Fin k) where
  Adj x y :=
    Φ.Adj x y ∨ ∃ (i j : Fin r) (hij : τ.Adj i j),
      x = (f i ⟨j, hij⟩).1 ∧ y = (f j ⟨i, hij.symm⟩).1
  symm := ⟨fun _ _ h ↦ h.elim (fun hΦ ↦ Or.inl hΦ.symm)
    fun ⟨i, j, hij, hx, hy⟩ ↦ Or.inr ⟨j, i, hij.symm, hy, hx⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with hΦ | ⟨i, j, hij, hx₁, hx₂⟩
    · exact Φ.loopless.irrefl x hΦ
    · exact Finset.disjoint_left.mp (hS_disj hij.ne)
        (hx₁ ▸ (f i ⟨j, hij⟩).2) (hx₂ ▸ (f j ⟨i, hij.symm⟩).2)⟩

private theorem isTree_expandGraph {k r : ℕ} (hr : 1 ≤ r) {S : Fin r → Finset (Fin k)}
    (hS_ne : ∀ i : Fin r, (S i).Nonempty)
    (hS_disj : Pairwise fun i j : Fin r ↦ Disjoint (S i) (S j))
    (hS_cov : Finset.univ.biUnion S = Finset.univ) {Φ : SimpleGraph (Fin k)}
    (hΦ_acyc : Φ.IsAcyclic)
    (hΦ_comp : ∀ u v : Fin k, Φ.Reachable u v ↔ ∃ i : Fin r, u ∈ S i ∧ v ∈ S i)
    (τ : SimpleGraph (Fin r)) (hτ : τ.IsTree) (f : ∀ i : Fin r, τ.neighborSet i → S i) :
    (expandGraph hS_disj Φ τ f).IsTree := by
  classical
  set G := expandGraph hS_disj Φ τ f
  have hΦG : Φ ≤ G := fun _ _ h ↦ Or.inl h
  have hsame : ∀ {i : Fin r} {u v : Fin k}, u ∈ S i → v ∈ S i → G.Reachable u v :=
    fun hu hv ↦ ((hΦ_comp _ _).mpr ⟨_, hu, hv⟩).mono hΦG
  have hwalk : ∀ {i j : Fin r}, τ.Walk i j → ∀ u ∈ S i, ∀ v ∈ S j, G.Reachable u v := fun w ↦ by
    induction w with
    | nil => exact fun _ hu _ hv ↦ hsame hu hv
    | @cons a b _ hadj _ ih =>
      exact fun _ hu _ hv ↦ (hsame hu (f a ⟨b, hadj⟩).2).trans
        (((show G.Adj (f a ⟨b, hadj⟩).1 (f b ⟨a, hadj.symm⟩).1 from
          Or.inr ⟨a, b, hadj, rfl, rfl⟩).reachable).trans
          (ih _ (f b ⟨a, hadj.symm⟩).2 _ hv))
  have hconn : G.Connected := by
    obtain ⟨x₀, _⟩ := hS_ne ⟨0, hr⟩
    have : Nonempty (Fin k) := ⟨x₀⟩
    exact ⟨fun x y ↦ let ⟨w⟩ := hτ.connected (blockOf hS_cov x) (blockOf hS_cov y)
      hwalk w x (mem_blockOf hS_cov x) y (mem_blockOf hS_cov y)⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]; refine ⟨hconn, ?_⟩
  rw [Nat.card_fin, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have hτ_card : τ.edgeFinset.card + 1 = r := by simpa using hτ.card_edgeFinset
  have hΦ_card : Φ.edgeFinset.card + r = k := by
    rw [← compCount_forest_eq hS_ne hS_disj hS_cov hΦ_comp]
    exact card_edgeFinset_add_compCount hΦ_acyc
  let E_in := G.edgeFinset.filter (· ∈ Φ.edgeSet)
  let E_cross := G.edgeFinset.filter (· ∉ Φ.edgeSet)
  have hpart : E_in.card + E_cross.card = G.edgeFinset.card :=
    Finset.card_filter_add_card_filter_not (· ∈ Φ.edgeSet)
  have hEin_eq : E_in = Φ.edgeFinset := by
    ext e; simp only [E_in, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨SimpleGraph.edgeSet_mono hΦG h, h⟩⟩
  have hEcross_card : E_cross.card = τ.edgeFinset.card := by
    refine Finset.card_bij (fun e _ ↦ Sym2.map (blockOf hS_cov) e)
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_) (fun e he ↦ ?_)
    · rcases e with ⟨x, y⟩
      simp only [E_cross, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet] at he
      rcases he.1 with hΦ | ⟨i, j, hij, rfl, rfl⟩
      · exact absurd hΦ he.2
      · change s(blockOf hS_cov (f i ⟨j, hij⟩).1, blockOf hS_cov (f j ⟨i, hij.symm⟩).1) ∈
          τ.edgeFinset
        rw [(blockOf_eq_iff hS_disj hS_cov).mpr (f i ⟨j, hij⟩).2,
          (blockOf_eq_iff hS_disj hS_cov).mpr (f j ⟨i, hij.symm⟩).2]
        exact SimpleGraph.mem_edgeFinset.mpr hij
    · rcases e₁ with ⟨x₁, y₁⟩; rcases e₂ with ⟨x₂, y₂⟩
      simp only [E_cross, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet] at he₁ he₂
      rcases he₁.1 with hΦ | ⟨i₁, j₁, h₁, rfl, rfl⟩; · exact absurd hΦ he₁.2
      rcases he₂.1 with hΦ | ⟨i₂, j₂, h₂, rfl, rfl⟩; · exact absurd hΦ he₂.2
      change s(blockOf hS_cov (f i₁ ⟨j₁, h₁⟩).1, blockOf hS_cov (f j₁ ⟨i₁, h₁.symm⟩).1) =
        s(blockOf hS_cov (f i₂ ⟨j₂, h₂⟩).1, blockOf hS_cov (f j₂ ⟨i₂, h₂.symm⟩).1) at hEq
      rw [(blockOf_eq_iff hS_disj hS_cov).mpr (f i₁ ⟨j₁, h₁⟩).2,
        (blockOf_eq_iff hS_disj hS_cov).mpr (f j₁ ⟨i₁, h₁.symm⟩).2,
        (blockOf_eq_iff hS_disj hS_cov).mpr (f i₂ ⟨j₂, h₂⟩).2,
        (blockOf_eq_iff hS_disj hS_cov).mpr (f j₂ ⟨i₂, h₂.symm⟩).2, Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, Sym2.eq_swap]
    · rcases e with ⟨i, j⟩
      have hij : τ.Adj i j := SimpleGraph.mem_edgeFinset.mp he
      let x := (f i ⟨j, hij⟩).1; let y := (f j ⟨i, hij.symm⟩).1
      have hnΦ : s(x, y) ∉ Φ.edgeSet := fun hΦxy ↦ hij.ne <|
        ((blockOf_eq_iff hS_disj hS_cov).mpr (f i ⟨j, hij⟩).2).symm.trans <|
          ((reachable_iff_blockOf_eq hS_disj hS_cov hΦ_comp x y).mp hΦxy.reachable).trans
            ((blockOf_eq_iff hS_disj hS_cov).mpr (f j ⟨i, hij.symm⟩).2)
      exact ⟨s(x, y), Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr (Or.inr ⟨i, j, hij, rfl, rfl⟩), hnΦ⟩,
        by simp [x, y, (blockOf_eq_iff hS_disj hS_cov).mpr (f i ⟨j, hij⟩).2,
          (blockOf_eq_iff hS_disj hS_cov).mpr (f j ⟨i, hij.symm⟩).2]⟩
  rw [hEin_eq, hEcross_card] at hpart; omega

private noncomputable def treesSupersetEquiv {k r : ℕ} (hr : 1 ≤ r) {S : Fin r → Finset (Fin k)}
    (hS_ne : ∀ i : Fin r, (S i).Nonempty)
    (hS_disj : Pairwise fun i j : Fin r ↦ Disjoint (S i) (S j))
    (hS_cov : Finset.univ.biUnion S = Finset.univ) {Φ : SimpleGraph (Fin k)}
    (hΦ_acyc : Φ.IsAcyclic)
    (hΦ_comp : ∀ u v : Fin k, Φ.Reachable u v ↔ ∃ i : Fin r, u ∈ S i ∧ v ∈ S i) :
    {T : SimpleGraph (Fin k) // T.IsTree ∧ Φ ≤ T} ≃
      Σ τ : {τ : SimpleGraph (Fin r) // τ.IsTree}, ∀ i : Fin r, τ.1.neighborSet i → S i where
  toFun T :=
    ⟨⟨contractGraph S T.1,
        isTree_contractGraph hr hS_ne hS_disj hS_cov hΦ_acyc hΦ_comp T.2.1 T.2.2⟩,
      endpointMap S T.1⟩
  invFun p :=
    ⟨expandGraph hS_disj Φ p.1.1 p.2,
      isTree_expandGraph hr hS_ne hS_disj hS_cov hΦ_acyc hΦ_comp p.1.1 p.1.2 p.2,
      fun _ _ h ↦ Or.inl h⟩
  left_inv := fun ⟨T, hT, hΦT⟩ ↦ by
    ext x y; dsimp only [expandGraph]
    refine ⟨fun h ↦ ?_, fun hTxy ↦ ?_⟩
    · rcases h with hΦ | ⟨i, j, hij, rfl, rfl⟩
      · exact hΦT hΦ
      · obtain ⟨v₁, hv₁, hadj₁⟩ := endpointMap_spec S T i ⟨j, hij⟩
        obtain ⟨u₂, hu₂, hadj₂⟩ := endpointMap_spec S T j ⟨i, hij.symm⟩
        obtain ⟨_, rfl⟩ := cross_block_edge_unique hS_disj hS_cov hΦ_comp hT hΦT hij.1
          (endpointMap S T i ⟨j, hij⟩).2 hu₂ hv₁ (endpointMap S T j ⟨i, hij.symm⟩).2
          hadj₁ hadj₂.symm
        exact hadj₁
    · by_cases hblk : blockOf hS_cov x = blockOf hS_cov y
      · exact Or.inl ((intra_block_adj_iff hS_disj hS_cov hΦ_comp hT hΦT).mp ⟨hTxy, hblk⟩)
      · let i := blockOf hS_cov x; let j := blockOf hS_cov y
        have hx : x ∈ S i := mem_blockOf hS_cov x; have hy : y ∈ S j := mem_blockOf hS_cov y
        have hij : (contractGraph S T).Adj i j := ⟨hblk, x, hx, y, hy, hTxy⟩
        obtain ⟨v₁, hv₁, hadj₁⟩ := endpointMap_spec S T i ⟨j, hij⟩
        obtain ⟨u₂, hu₂, hadj₂⟩ := endpointMap_spec S T j ⟨i, hij.symm⟩
        obtain ⟨hx_eq, _⟩ := cross_block_edge_unique hS_disj hS_cov hΦ_comp hT hΦT hblk
          hx (endpointMap S T i ⟨j, hij⟩).2 hy hv₁ hTxy hadj₁
        obtain ⟨_, hy_eq⟩ := cross_block_edge_unique hS_disj hS_cov hΦ_comp hT hΦT hblk
          hx hu₂ hy (endpointMap S T j ⟨i, hij.symm⟩).2 hTxy hadj₂.symm
        exact Or.inr ⟨i, j, hij, hx_eq, hy_eq⟩
  right_inv := fun ⟨⟨τ, hτ⟩, f⟩ ↦ by
    let G := expandGraph hS_disj Φ τ f
    have hτ_eq : contractGraph S G = τ := by
      ext i j; refine ⟨?_, fun hij ↦
        ⟨hij.ne, (f i ⟨j, hij⟩).1, (f i ⟨j, hij⟩).2, (f j ⟨i, hij.symm⟩).1,
          (f j ⟨i, hij.symm⟩).2, Or.inr ⟨i, j, hij, rfl, rfl⟩⟩⟩
      rintro ⟨hij, u, hu, v, hv, hadj⟩
      rcases hadj with hΦ | ⟨i', j', hij', rfl, rfl⟩
      · exact absurd (((blockOf_eq_iff hS_disj hS_cov).mpr hu).symm.trans <|
          ((reachable_iff_blockOf_eq hS_disj hS_cov hΦ_comp u v).mp hΦ.reachable).trans
            ((blockOf_eq_iff hS_disj hS_cov).mpr hv)) hij
      · have hi := ((blockOf_eq_iff hS_disj hS_cov).mpr (f i' ⟨j', hij'⟩).2).symm.trans
          ((blockOf_eq_iff hS_disj hS_cov).mpr hu)
        have hj := ((blockOf_eq_iff hS_disj hS_cov).mpr (f j' ⟨i', hij'.symm⟩).2).symm.trans
          ((blockOf_eq_iff hS_disj hS_cov).mpr hv)
        rwa [← hi, ← hj]
    refine Sigma.ext (Subtype.ext hτ_eq) ?_
    have hfun : ∀ (τ' : SimpleGraph (Fin r)) (hEq : τ' = τ)
        (g : ∀ i : Fin r, τ'.neighborSet i → S i),
        (∀ (i : Fin r) (j : τ'.neighborSet i), g i j = f i ⟨j.1, hEq ▸ j.2⟩) → HEq g f := by
      rintro τ' rfl g hg; exact heq_of_eq (funext fun i ↦ funext fun j ↦ hg i j)
    refine hfun (contractGraph S G) hτ_eq (endpointMap S G) fun i j ↦ ?_
    obtain ⟨v, hv, hadj⟩ := endpointMap_spec S G i j
    rcases hadj with hΦ | ⟨i', j', hij', hu_eq, hv_eq⟩
    · exact absurd (((blockOf_eq_iff hS_disj hS_cov).mpr (endpointMap S G i j).2).symm.trans <|
        ((reachable_iff_blockOf_eq hS_disj hS_cov hΦ_comp _ v).mp hΦ.reachable).trans
          ((blockOf_eq_iff hS_disj hS_cov).mpr hv)) j.2.1
    · have hi := ((blockOf_eq_iff hS_disj hS_cov).mpr (hu_eq ▸ (f i' ⟨j', hij'⟩).2)).symm.trans
        ((blockOf_eq_iff hS_disj hS_cov).mpr (endpointMap S G i j).2)
      have hj := ((blockOf_eq_iff hS_disj hS_cov).mpr (hv_eq ▸ (f j' ⟨i', hij'.symm⟩).2)).symm.trans
        ((blockOf_eq_iff hS_disj hS_cov).mpr hv)
      subst hi; subst hj; exact Subtype.ext hu_eq

/-- Generalized Cayley formula: for a partition $S_0, \dots, S_{r-1}$ of `Fin k` ($r \ge 1$) into
nonempty blocks and any forest $\Phi$ on `Fin k` whose connected components have vertex sets
$S_0, \dots, S_{r-1}$, the number of spanning trees $T$ on `Fin k` containing $\Phi$ equals $1$
when $r = 1$ and $k^{r-2} \prod_{i=0}^{r-1} |S_i|$ when $r \ge 2$. -/
theorem card_trees_superset_forest {k r : ℕ} (hr : 1 ≤ r) (S : Fin r → Finset (Fin k))
    (hS_ne : ∀ i : Fin r, (S i).Nonempty)
    (hS_disj : Pairwise fun i j : Fin r ↦ Disjoint (S i) (S j))
    (hS_cov : Finset.univ.biUnion S = Finset.univ)
    (Φ : SimpleGraph (Fin k)) (hΦ_acyc : Φ.IsAcyclic)
    (hΦ_comp : ∀ u v : Fin k, Φ.Reachable u v ↔ ∃ i : Fin r, u ∈ S i ∧ v ∈ S i)
    [DecidablePred fun T : SimpleGraph (Fin k) ↦ Φ ≤ T] :
    ((completeTreeFinset k).filter fun T ↦ Φ ≤ T).card =
      if r = 1 then 1 else k ^ (r - 2) * ∏ i : Fin r, (S i).card := by
  classical
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simp only [↓reduceIte]
    have hΦ_tree : Φ.IsTree := by
      obtain ⟨x₀, _⟩ := hS_ne 0
      have : Nonempty (Fin k) := ⟨x₀⟩
      exact ⟨⟨fun u v ↦ (reachable_iff_blockOf_eq hS_disj hS_cov hΦ_comp u v).mpr
        (Subsingleton.elim _ _)⟩, hΦ_acyc⟩
    have hsing : ((completeTreeFinset k).filter fun T ↦ Φ ≤ T) = {Φ} := by
      ext T; simp only [Finset.mem_filter, mem_completeTreeFinset_iff, Finset.mem_singleton]
      refine ⟨fun ⟨hT, hΦT⟩ ↦ ?_, by rintro rfl; exact ⟨hΦ_tree, le_rfl⟩⟩
      have hc1 := hΦ_tree.card_edgeFinset; have hc2 := hT.card_edgeFinset
      have heq := Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hΦT) (by omega)
      ext u v
      rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset,
        ← SimpleGraph.mem_edgeFinset, heq]
    rw [hsing, Finset.card_singleton]
  · have hr_ne : r ≠ 1 := by omega
    simp only [hr_ne, ↓reduceIte]
    have hsub_eq : {T : SimpleGraph (Fin k) // T ∈ (completeTreeFinset k).filter fun T ↦ Φ ≤ T} ≃
        {T : SimpleGraph (Fin k) // T.IsTree ∧ Φ ≤ T} :=
      Equiv.subtypeEquivRight fun T ↦ by simp [mem_completeTreeFinset_iff]
    rw [← Fintype.card_coe, Fintype.card_congr hsub_eq,
      Fintype.card_congr (treesSupersetEquiv hr hS_ne hS_disj hS_cov hΦ_acyc hΦ_comp),
      Fintype.card_sigma]
    have hfib : ∀ τ : {τ : SimpleGraph (Fin r) // τ.IsTree},
        Fintype.card (∀ i : Fin r, τ.1.neighborSet i → S i) =
          ∏ i : Fin r, (S i).card ^ (Nat.card (τ.1.neighborSet i)) := fun τ ↦ by
      rw [Fintype.card_pi]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fintype.card_fun, Fintype.card_coe, ← Nat.card_eq_fintype_card]
    simp_rw [hfib]
    have hsum_finset :
        (∑ τ : {τ : SimpleGraph (Fin r) // τ.IsTree},
          ∏ i : Fin r, (S i).card ^ (Nat.card (τ.1.neighborSet i))) =
        ∑ T ∈ completeTreeFinset r, ∏ i : Fin r, (S i).card ^ (Nat.card (T.neighborSet i)) := by
      rw [← Finset.sum_coe_sort (completeTreeFinset r)]
      exact Fintype.sum_equiv
        (Equiv.subtypeEquivRight fun _ ↦ mem_completeTreeFinset_iff.symm) _ _ fun _ ↦ rfl
    have hdeg_pos : ∀ T ∈ completeTreeFinset r, ∀ i : Fin r, 1 ≤ Nat.card (T.neighborSet i) :=
      fun T hT i ↦ by
        have h := natCard_neighborSet_eq_one_add_prufer_count hr2
          ⟨T, mem_completeTreeFinset_iff.mp hT⟩ i
        dsimp only at h; omega
    have hfactor :
        (∑ T ∈ completeTreeFinset r, ∏ i : Fin r, (S i).card ^ (Nat.card (T.neighborSet i))) =
        (∏ i : Fin r, (S i).card) *
          ∑ T ∈ completeTreeFinset r,
            ∏ i : Fin r, (S i).card ^ (Nat.card (T.neighborSet i) - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [← Nat.sub_add_cancel (hdeg_pos T hT i), pow_succ, mul_comm]
    rw [hsum_finset, hfactor]
    let degSub : SimpleGraph (Fin r) → (Fin r → ℕ) := fun T i ↦ Nat.card (T.neighborSet i) - 1
    have hmaps : ∀ T ∈ completeTreeFinset r,
        degSub T ∈ Finset.piAntidiag (Finset.univ : Finset (Fin r)) (r - 2) := fun T hT ↦ by
      rw [Finset.mem_piAntidiag]; refine ⟨?_, fun i _ ↦ Finset.mem_univ i⟩
      have hcode_sum : (∑ i : Fin r, degSub T i) =
          ∑ i : Fin r, (Finset.univ.filter fun t : Fin (r - 2) ↦
            completeTreePruferEquiv hr2 ⟨T, mem_completeTreeFinset_iff.mp hT⟩ t = i).card := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h := natCard_neighborSet_eq_one_add_prufer_count hr2
          ⟨T, mem_completeTreeFinset_iff.mp hT⟩ i
        dsimp only [degSub] at h ⊢; omega
      rw [hcode_sum]; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; simp
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib_eval : ∀ e ∈ Finset.piAntidiag (Finset.univ : Finset (Fin r)) (r - 2),
        (∑ T ∈ (completeTreeFinset r).filter (fun T ↦ degSub T = e),
          ∏ i : Fin r, (S i).card ^ (Nat.card (T.neighborSet i) - 1)) =
          Nat.multinomial Finset.univ e * ∏ i : Fin r, (S i).card ^ (e i) := fun e he ↦ by
      have he_sum : ∑ i : Fin r, e i = r - 2 := (Finset.mem_piAntidiag.mp he).1
      have hcongr : ∀ T ∈ (completeTreeFinset r).filter (fun T ↦ degSub T = e),
          (∏ i : Fin r, (S i).card ^ (Nat.card (T.neighborSet i) - 1)) =
            ∏ i : Fin r, (S i).card ^ (e i) := fun T hT ↦
        Finset.prod_congr rfl fun i _ ↦ by
          have hi := congr_fun (Finset.mem_filter.mp hT).2 i
          dsimp only [degSub] at hi; rw [hi]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]; congr 1
      have hfilt_eq : ((completeTreeFinset r).filter fun T ↦ degSub T = e) =
          (completeTreeFinset r).filter fun T ↦ ∀ i : Fin r,
            Nat.card (T.neighborSet i) = e i + 1 := by
        ext T; simp only [Finset.mem_filter]
        refine ⟨fun ⟨hT, hTe⟩ ↦ ⟨hT, fun i ↦ ?_⟩, fun ⟨hT, hTd⟩ ↦ ⟨hT, funext fun i ↦ ?_⟩⟩
        · have hi := congr_fun hTe i; have hp := hdeg_pos T hT i
          dsimp only [degSub] at hi; omega
        · dsimp only [degSub]; rw [hTd i]; omega
      have hd_sum : (∑ i : Fin r, (e i + 1)) = 2 * r - 2 := by
        rw [Finset.sum_add_distrib, he_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]; omega
      rw [hfilt_eq, card_trees_with_degree_seq hr2 (fun i ↦ e i + 1) (fun _ ↦ by omega) hd_sum]
      rfl
    have hmult := Finset.sum_pow_eq_sum_piAntidiag (R := ℕ) Finset.univ
      (fun i : Fin r ↦ (S i).card) (r - 2)
    simp only [Nat.cast_id] at hmult
    rw [Finset.sum_congr rfl hfib_eval, ← hmult, sum_card_blocks hS_disj hS_cov, mul_comm]

/-- Uniform real `zpow` form of the generalized Cayley formula, holding uniformly for all $r \ge 1$
including $r = 1$. -/
theorem cast_card_trees_superset_forest_eq_zpow {k r : ℕ} (hr : 1 ≤ r)
    (S : Fin r → Finset (Fin k)) (hS_ne : ∀ i : Fin r, (S i).Nonempty)
    (hS_disj : Pairwise fun i j : Fin r ↦ Disjoint (S i) (S j))
    (hS_cov : Finset.univ.biUnion S = Finset.univ)
    (Φ : SimpleGraph (Fin k)) (hΦ_acyc : Φ.IsAcyclic)
    (hΦ_comp : ∀ u v : Fin k, Φ.Reachable u v ↔ ∃ i : Fin r, u ∈ S i ∧ v ∈ S i)
    [DecidablePred fun T : SimpleGraph (Fin k) ↦ Φ ≤ T] :
    (((completeTreeFinset k).filter fun T ↦ Φ ≤ T).card : ℝ) =
      (k : ℝ) ^ ((r : ℤ) - 2) * ∏ i : Fin r, ((S i).card : ℝ) := by
  rw [card_trees_superset_forest hr S hS_ne hS_disj hS_cov Φ hΦ_acyc hΦ_comp]
  obtain ⟨x₀, _⟩ := hS_ne ⟨0, hr⟩
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr x₀.pos.ne'
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simp only [↓reduceIte, Nat.cast_one, Fin.prod_univ_one]
    have hsum := sum_card_blocks hS_disj hS_cov
    rw [Fin.sum_univ_one] at hsum; rw [hsum]; norm_num
    exact (inv_mul_cancel₀ hk0).symm
  · have hr_ne : r ≠ 1 := by omega
    simp only [hr_ne, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
    have hexp : ((r : ℤ) - 2) = ((r - 2 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]

end PrescribedForest

/-! ### Edge/pair counts $t_2, t_3, t_4$, $s$-matchings, and uniform spanning tree independence -/

/-- Predicate asserting that `M` is a matching in $K_n$: a finite set of pairwise vertex-disjoint
edges of `⊤ : SimpleGraph (Fin n)`. -/
def IsEdgeMatching {n : ℕ} (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag) ∧
    (M : Set (Sym2 (Fin n))).Pairwise fun e f ↦ Disjoint e.toFinset f.toFinset

theorem isEdgeMatching_def {n : ℕ} (M : Finset (Sym2 (Fin n))) :
    IsEdgeMatching M =
      ((∀ e ∈ M, ¬ e.IsDiag) ∧
        (M : Set (Sym2 (Fin n))).Pairwise fun e f ↦ Disjoint e.toFinset f.toFinset) := by
  rfl

@[simp, grind =]
theorem isEdgeMatching_iff {n : ℕ} {M : Finset (Sym2 (Fin n))} :
    IsEdgeMatching M ↔
      (∀ e ∈ M, ¬ e.IsDiag) ∧
        (M : Set (Sym2 (Fin n))).Pairwise fun e f ↦ Disjoint e.toFinset f.toFinset := by
  rfl

theorem IsEdgeMatching.two_mul_card_le {n : ℕ} {M : Finset (Sym2 (Fin n))}
    (hM : IsEdgeMatching M) : 2 * M.card ≤ n := by
  have hbi : (M.biUnion Sym2.toFinset).card = 2 * M.card := by
    rw [Finset.card_biUnion hM.2,
      Finset.sum_congr rfl fun e he ↦ Sym2.card_toFinset_of_not_isDiag _ (hM.1 e he),
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hbi]; exact (Finset.card_le_univ _).trans (by simp)

private noncomputable def extendBySingletons {n t r : ℕ} (B : Fin t → Finset (Fin n))
    (hr : r = t + ((Finset.univ.biUnion B)ᶜ : Finset (Fin n)).card) : Fin r → Finset (Fin n) :=
  let U : Finset (Fin n) := (Finset.univ.biUnion B)ᶜ
  let eqSum : Fin r ≃ Fin t ⊕ Fin U.card := (finCongr hr).trans finSumFinEquiv.symm
  fun i ↦ match eqSum i with
    | Sum.inl a => B a
    | Sum.inr b => {(U.equivFin.symm b).1}

private theorem extendBySingletons_props {n t r : ℕ} (B : Fin t → Finset (Fin n))
    (hB_ne : ∀ a : Fin t, (B a).Nonempty)
    (hB_disj : Pairwise fun a₁ a₂ : Fin t ↦ Disjoint (B a₁) (B a₂))
    (hr : r = t + ((Finset.univ.biUnion B)ᶜ : Finset (Fin n)).card) :
    let S := extendBySingletons B hr
    (∀ i : Fin r, (S i).Nonempty) ∧
      (Pairwise fun i j : Fin r ↦ Disjoint (S i) (S j)) ∧
      Finset.univ.biUnion S = Finset.univ ∧
      (∏ i : Fin r, (S i).card = ∏ a : Fin t, (B a).card) ∧
      (∀ u v : Fin n, (∃ i : Fin r, u ∈ S i ∧ v ∈ S i) ↔
        u = v ∨ ∃ a : Fin t, u ∈ B a ∧ v ∈ B a) := by
  intro S
  let U : Finset (Fin n) := (Finset.univ.biUnion B)ᶜ
  let eqSum : Fin r ≃ Fin t ⊕ Fin U.card := (finCongr hr).trans finSumFinEquiv.symm
  have hS_def : ∀ i : Fin r, S i = match eqSum i with
      | Sum.inl a => B a | Sum.inr b => {(U.equivFin.symm b).1} := fun _ ↦ rfl
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_, ?_, fun u v ↦ ?_⟩
  · rw [hS_def]; rcases eqSum i with a | b
    · exact hB_ne a
    · exact Finset.singleton_nonempty _
  · dsimp only
    have hne := eqSum.injective.ne hij
    rw [hS_def i, hS_def j]
    rcases hi : eqSum i with a₁ | b₁ <;> rcases hj : eqSum j with a₂ | b₂
    · rw [hi, hj] at hne; exact hB_disj fun h ↦ hne (congrArg Sum.inl h)
    · rw [Finset.disjoint_singleton_right]
      have hx := Finset.mem_compl.mp (U.equivFin.symm b₂).2
      rw [Finset.mem_biUnion] at hx; exact fun hm ↦ hx ⟨a₁, Finset.mem_univ _, hm⟩
    · rw [Finset.disjoint_singleton_left]
      have hx := Finset.mem_compl.mp (U.equivFin.symm b₁).2
      rw [Finset.mem_biUnion] at hx; exact fun hm ↦ hx ⟨a₂, Finset.mem_univ _, hm⟩
    · rw [hi, hj] at hne; rw [Finset.disjoint_singleton]
      exact fun h ↦ hne (congrArg Sum.inr (U.equivFin.symm.injective (Subtype.ext h)))
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hx : x ∈ Finset.univ.biUnion B
    · obtain ⟨a, _, hxa⟩ := Finset.mem_biUnion.mp hx
      refine ⟨eqSum.symm (Sum.inl a), ?_⟩
      rw [hS_def, Equiv.apply_symm_apply]; exact hxa
    · let b := U.equivFin ⟨x, Finset.mem_compl.mpr hx⟩
      refine ⟨eqSum.symm (Sum.inr b), ?_⟩
      rw [hS_def, Equiv.apply_symm_apply, Finset.mem_singleton]
      exact (congrArg Subtype.val (U.equivFin.symm_apply_apply ⟨x, Finset.mem_compl.mpr hx⟩)).symm
  · have hp := Fintype.prod_equiv eqSum (fun i ↦ (S i).card)
      (fun s : Fin t ⊕ Fin U.card ↦ match s with | Sum.inl a => (B a).card | Sum.inr _ => 1)
      fun i ↦ by rw [hS_def]; rcases eqSum i with a | b <;> simp
    rw [hp, Fintype.prod_sum_type, Finset.prod_const_one, mul_one]
  · refine ⟨fun ⟨i, hu, hv⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hEq : eqSum i with a | b
      · rw [hS_def, hEq] at hu hv; exact Or.inr ⟨a, hu, hv⟩
      · rw [hS_def, hEq, Finset.mem_singleton] at hu hv; exact Or.inl (hu.trans hv.symm)
    · rcases h with rfl | ⟨a, hu, hv⟩
      · by_cases hx : u ∈ Finset.univ.biUnion B
        · obtain ⟨a, _, hua⟩ := Finset.mem_biUnion.mp hx
          refine ⟨eqSum.symm (Sum.inl a), ?_, ?_⟩ <;>
            (rw [hS_def, Equiv.apply_symm_apply]; exact hua)
        · let b := U.equivFin ⟨u, Finset.mem_compl.mpr hx⟩
          have hb : u ∈ ({(U.equivFin.symm b).1} : Finset (Fin n)) := by
            rw [Finset.mem_singleton]
            exact (congrArg Subtype.val
              (U.equivFin.symm_apply_apply ⟨u, Finset.mem_compl.mpr hx⟩)).symm
          refine ⟨eqSum.symm (Sum.inr b), ?_, ?_⟩ <;>
            (rw [hS_def, Equiv.apply_symm_apply]; exact hb)
      · refine ⟨eqSum.symm (Sum.inl a), ?_, ?_⟩
        · rw [hS_def, Equiv.apply_symm_apply]; exact hu
        · rw [hS_def, Equiv.apply_symm_apply]; exact hv

private theorem matching_forest_acyclic_and_reachable {n : ℕ} {M : Finset (Sym2 (Fin n))}
    (hM : IsEdgeMatching M) :
    let Φ := SimpleGraph.fromEdgeSet (M : Set (Sym2 (Fin n)))
    Φ.IsAcyclic ∧ ∀ u v : Fin n, Φ.Reachable u v ↔ u = v ∨ s(u, v) ∈ M := by
  intro Φ
  have hadj : ∀ u v : Fin n, Φ.Adj u v ↔ s(u, v) ∈ M := fun u v ↦ by
    rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Sym2.mk_isDiag_iff.not.mp (hM.1 _ h)⟩⟩
  have huniq : ∀ {u v₁ v₂ : Fin n}, Φ.Adj u v₁ → Φ.Adj u v₂ → v₁ = v₂ := fun {u v₁ v₂} h₁ h₂ ↦ by
    have hm₁ := (hadj u v₁).mp h₁; have hm₂ := (hadj u v₂).mp h₂
    have heq : s(u, v₁) = s(u, v₂) := by
      by_contra hne
      exact Finset.disjoint_left.mp (hM.2 hm₁ hm₂ hne)
        (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v₁))
        (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v₂))
    exact (Sym2.eq_iff.mp heq).elim (fun h ↦ h.2) (fun h ↦ absurd h.2.symm h₁.ne)
  have hwalk : ∀ {a b : Fin n}, Φ.Walk a b → a = b ∨ s(a, b) ∈ M := by
    intro a b w; induction w with
    | nil => exact Or.inl rfl
    | @cons x y z hxy _ ih =>
      rcases ih with rfl | hyz
      · exact Or.inr ((hadj x y).mp hxy)
      · exact Or.inl (huniq hxy.symm ((hadj y z).mpr hyz))
  refine ⟨fun u c hc ↦ ?_, fun u v ↦ ⟨fun ⟨w⟩ ↦ hwalk w, ?_⟩⟩
  · have hlen : 3 ≤ c.length := hc.three_le_length
    rcases c with _ | ⟨h₁, _ | ⟨h₂, _⟩⟩
    · simp at hlen
    · simp at hlen
    · have hxz := huniq h₁.symm h₂
      subst hxz
      have hnd := hc.edges_nodup
      simp [Sym2.eq_swap] at hnd
  · rintro (rfl | huv); exacts [SimpleGraph.Reachable.refl _, ((hadj u v).mpr huv).reachable]

/-- Generalized Cayley count for an $s$-matching `M` in $K_n$ ($n \ge 1$): the number of spanning
trees on `Fin n` containing every edge of `M` equals $1$ when $n - |M| = 1$ and
$2^{|M|} n^{n - |M| - 2}$ otherwise. -/
theorem card_trees_with_matching_ite {n : ℕ} (hn : 1 ≤ n) {M : Finset (Sym2 (Fin n))}
    (hM : IsEdgeMatching M)
    [DecidablePred fun T : SimpleGraph (Fin n) ↦ ∀ e ∈ M, e ∈ T.edgeSet] :
    ((completeTreeFinset n).filter fun T ↦ ∀ e ∈ M, e ∈ T.edgeSet).card =
      if n - M.card = 1 then 1 else 2 ^ M.card * n ^ (n - M.card - 2) := by
  classical
  let Φ := SimpleGraph.fromEdgeSet (M : Set (Sym2 (Fin n)))
  have hcard_eq : ((completeTreeFinset n).filter fun T ↦ ∀ e ∈ M, e ∈ T.edgeSet).card =
      ((completeTreeFinset n).filter fun T ↦ Φ ≤ T).card := by
    congr 1; ext T; simp only [Finset.mem_filter, Φ, SimpleGraph.fromEdgeSet_le]
    exact and_congr_right fun _ ↦ ⟨fun h e ⟨heM, _⟩ ↦ h e heM, fun h e heM ↦ h ⟨heM, hM.1 e heM⟩⟩
  rw [hcard_eq]
  let s := M.card
  have h2s : 2 * s ≤ n := hM.two_mul_card_le
  let eqM : Fin s ≃ {e // e ∈ M} := M.equivFin.symm
  let B : Fin s → Finset (Fin n) := fun a ↦ (eqM a).1.toFinset
  have hB_ne : ∀ a : Fin s, (B a).Nonempty := fun a ↦ by
    have hsym : ∀ e : Sym2 (Fin n), e.toFinset.Nonempty := by rintro ⟨u, _⟩; exact ⟨u, by simp⟩
    exact hsym (eqM a).1
  have hB_disj : Pairwise fun a₁ a₂ : Fin s ↦ Disjoint (B a₁) (B a₂) := fun a₁ a₂ hne ↦
    hM.2 (eqM a₁).2 (eqM a₂).2 fun hEq ↦ hne (eqM.injective (Subtype.ext hEq))
  have hbi_eq : Finset.univ.biUnion B = M.biUnion Sym2.toFinset := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B]
    exact ⟨fun ⟨a, hxa⟩ ↦ ⟨(eqM a).1, (eqM a).2, hxa⟩,
      fun ⟨e, heM, hxe⟩ ↦ ⟨eqM.symm ⟨e, heM⟩, by simpa using hxe⟩⟩
  have hcompl_card : ((Finset.univ.biUnion B)ᶜ : Finset (Fin n)).card = n - 2 * s := by
    rw [hbi_eq, Finset.card_compl, Fintype.card_fin, Finset.card_biUnion hM.2,
      Finset.sum_congr rfl fun e he ↦ Sym2.card_toFinset_of_not_isDiag _ (hM.1 e he),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hr_eq : n - s = s + ((Finset.univ.biUnion B)ᶜ : Finset (Fin n)).card := by omega
  obtain ⟨hS_ne, hS_disj, hS_cov, hprod, hS_rel⟩ := extendBySingletons_props B hB_ne hB_disj hr_eq
  obtain ⟨hΦ_acyc, hΦ_reach⟩ := matching_forest_acyclic_and_reachable hM
  have hΦ_comp : ∀ u v : Fin n, Φ.Reachable u v ↔
      ∃ i : Fin (n - s), u ∈ extendBySingletons B hr_eq i ∧ v ∈ extendBySingletons B hr_eq i := by
    intro u v; rw [hΦ_reach u v, hS_rel u v]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with rfl | huv
      · exact Or.inl rfl
      · exact Or.inr ⟨eqM.symm ⟨s(u, v), huv⟩, by simp [B]⟩
    · rcases h with rfl | ⟨a, hu, hv⟩
      · exact Or.inl rfl
      · have heM : (eqM a).1 ∈ M := (eqM a).2
        have hmem : ∀ e : Sym2 (Fin n), e ∈ M → u ∈ e.toFinset → v ∈ e.toFinset →
            u = v ∨ s(u, v) ∈ M := by
          rintro ⟨x, y⟩ hexy hux hvy
          simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hux hvy
          rcases hux with rfl | rfl <;> rcases hvy with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr hexy
          · rw [Sym2.eq_swap]; exact Or.inr hexy
          · exact Or.inl rfl
        exact hmem (eqM a).1 heM hu hv
  have hB_prod : ∏ a : Fin s, (B a).card = 2 ^ s := by
    have hc : ∀ a : Fin s, (B a).card = 2 := fun a ↦
      Sym2.card_toFinset_of_not_isDiag _ (hM.1 _ (eqM a).2)
    simp [hc]
  rw [card_trees_superset_forest (by omega) _ hS_ne hS_disj hS_cov Φ hΦ_acyc hΦ_comp, hprod,
    hB_prod, mul_comm]

/-- For $n \ge 3$ and any matching `M` in $K_n$, the number of spanning trees on `Fin n` containing
every edge of `M` equals $2^{|M|} n^{n - |M| - 2}$. -/
theorem card_trees_with_matching {n : ℕ} (hn : 3 ≤ n) {M : Finset (Sym2 (Fin n))}
    (hM : IsEdgeMatching M)
    [DecidablePred fun T : SimpleGraph (Fin n) ↦ ∀ e ∈ M, e ∈ T.edgeSet] :
    ((completeTreeFinset n).filter fun T ↦ ∀ e ∈ M, e ∈ T.edgeSet).card =
      2 ^ M.card * n ^ (n - M.card - 2) := by
  have h2s : 2 * M.card ≤ n := hM.two_mul_card_le
  have hne1 : n - M.card ≠ 1 := by omega
  rw [card_trees_with_matching_ite (by omega) hM, ite_eq_right_iff.mpr fun h ↦ absurd h hne1]

/-- Uniform real `zpow` count $2^{|M|} n^{n - |M| - 2}$ of spanning trees containing an
$s$-matching `M` in $K_n$ for all $n \ge 1$. -/
theorem cast_card_trees_with_matching_eq_zpow {n : ℕ} (hn : 1 ≤ n) {M : Finset (Sym2 (Fin n))}
    (hM : IsEdgeMatching M)
    [DecidablePred fun T : SimpleGraph (Fin n) ↦ ∀ e ∈ M, e ∈ T.edgeSet] :
    (((completeTreeFinset n).filter fun T ↦ ∀ e ∈ M, e ∈ T.edgeSet).card : ℝ) =
      (2 : ℝ) ^ M.card * (n : ℝ) ^ ((n : ℤ) - (M.card : ℤ) - 2) := by
  rw [card_trees_with_matching_ite hn hM]
  have h2s : 2 * M.card ≤ n := hM.two_mul_card_le
  split_ifs with h1
  · have hcases : (n = 1 ∧ M.card = 0) ∨ (n = 2 ∧ M.card = 1) := by omega
    rcases hcases with ⟨rfl, hm0⟩ | ⟨rfl, hm1⟩ <;> [rw [hm0]; rw [hm1]] <;> norm_num
  · have hexp : ((n : ℤ) - (M.card : ℤ) - 2) = ((n - M.card - 2 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]; push_cast; rfl

/-- Count $t_2(k) = 2 k^{k-3}$ of spanning trees on `Fin k` containing one fixed edge $e$ of $K_k$.
-/
theorem card_trees_with_edge {k : ℕ} {e : Sym2 (Fin k)}
    (he : e ∈ (⊤ : SimpleGraph (Fin k)).edgeSet)
    [DecidablePred fun T : SimpleGraph (Fin k) ↦ e ∈ T.edgeSet] :
    ((completeTreeFinset k).filter fun T ↦ e ∈ T.edgeSet).card = treeEdgeFormula k := by
  classical
  have hcard_eq : ((completeTreeFinset k).filter fun T ↦ e ∈ T.edgeSet).card =
      ((completeTreeFinset k).filter
        fun T ↦ ∀ x ∈ ({e} : Finset (Sym2 (Fin k))), x ∈ T.edgeSet).card := by
    congr 1; ext T; simp
  have hk2 : 2 ≤ k := two_le_of_mem_edgeSet_top he
  have hM : IsEdgeMatching ({e} : Finset (Sym2 (Fin k))) :=
    ⟨fun x hx ↦ Finset.mem_singleton.mp hx ▸ mem_edgeSet_top_iff.mp he, by simp⟩
  rw [hcard_eq, card_trees_with_matching_ite (by omega) hM, Finset.card_singleton]
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · simp
  · rw [ite_eq_right_iff.mpr (by omega), treeEdgeFormula_of_three_le hk3]
    have hsub : k - 1 - 2 = k - 3 := by omega
    rw [hsub, pow_one]

/-- Count $t_3(k) = 3 k^{k-4}$ of spanning trees on `Fin k` containing a fixed pair of adjacent
edges $e, f$. -/
theorem card_trees_with_adj_pair {k : ℕ} {e f : Sym2 (Fin k)} (h : IsAdjacentEdgePair e f)
    [DecidablePred fun T : SimpleGraph (Fin k) ↦ e ∈ T.edgeSet ∧ f ∈ T.edgeSet] :
    ((completeTreeFinset k).filter fun T ↦ e ∈ T.edgeSet ∧ f ∈ T.edgeSet).card =
      treeAdjFormula k := by
  classical
  have hk3 : 3 ≤ k := h.three_le
  obtain ⟨_, _, _, u, v, w, huv, huw, hvw, rfl, rfl⟩ := isAdjacentEdgePair_iff.mp h
  let Φ := SimpleGraph.fromEdgeSet ({s(u, v), s(u, w)} : Set (Sym2 (Fin k)))
  have hcard_eq :
      ((completeTreeFinset k).filter fun T ↦ s(u, v) ∈ T.edgeSet ∧ s(u, w) ∈ T.edgeSet).card =
      ((completeTreeFinset k).filter fun T ↦ Φ ≤ T).card := by
    congr 1; ext T; simp only [Finset.mem_filter, Φ, SimpleGraph.fromEdgeSet_le]
    refine and_congr_right fun _ ↦ ⟨fun ⟨h₁, h₂⟩ ed ⟨hed, _⟩ ↦ ?_, fun hle ↦ ⟨?_, ?_⟩⟩
    · rcases hed with rfl | rfl; exacts [h₁, h₂]
    · exact hle ⟨Set.mem_insert _ _, Sym2.mk_isDiag_iff.not.mpr huv⟩
    · exact hle ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), Sym2.mk_isDiag_iff.not.mpr huw⟩
  rw [hcard_eq]
  let B₀ : Finset (Fin k) := {u, v, w}
  have hB₀_card : B₀.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
  let B : Fin 1 → Finset (Fin k) := fun _ ↦ B₀
  have hbi : Finset.univ.biUnion B = B₀ := by ext x; simp [B]
  have hr_eq : k - 2 = 1 + ((Finset.univ.biUnion B)ᶜ : Finset (Fin k)).card := by
    rw [hbi, Finset.card_compl, Fintype.card_fin, hB₀_card]; omega
  obtain ⟨hS_ne, hS_disj, hS_cov, hprod, hS_rel⟩ := extendBySingletons_props B
    (fun _ ↦ ⟨u, by simp [B, B₀]⟩) (fun a₁ a₂ hne ↦ absurd (Subsingleton.elim a₁ a₂) hne) hr_eq
  have hadj : ∀ x y : Fin k, Φ.Adj x y ↔ s(x, y) = s(u, v) ∨ s(x, y) = s(u, w) := fun x y ↦ by
    rw [SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    rcases h with heq | heq <;> intro hxy <;> rw [hxy] at heq
    · exact huv ((Sym2.eq_iff.mp heq).elim (fun h ↦ h.1.symm.trans h.2)
        (fun h ↦ h.2.symm.trans h.1))
    · exact huw ((Sym2.eq_iff.mp heq).elim (fun h ↦ h.1.symm.trans h.2)
        (fun h ↦ h.2.symm.trans h.1))
  have hΦ_acyc : Φ.IsAcyclic := fun _ c hc ↦ by
    have hlen : 3 ≤ c.edges.length := c.length_edges ▸ hc.three_le_length
    have hsub : c.edges.toFinset ⊆ ({s(u, v), s(u, w)} : Finset (Sym2 (Fin k))) := by
      intro ed hed
      have hmem := c.edges_subset_edgeSet (List.mem_toFinset.mp hed)
      rw [SimpleGraph.edgeSet_fromEdgeSet] at hmem
      simpa using hmem.1
    have hcard_le := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [List.toFinset_card_of_nodup hc.edges_nodup] at hcard_le
    omega
  have hΦ_B₀ : ∀ x ∈ B₀, ∀ y ∈ B₀, Φ.Reachable x y := by
    have hu_r : ∀ x ∈ B₀, Φ.Reachable u x := fun x hx ↦ by
      simp only [B₀, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxu | hxv | hxw
      · rw [hxu]
      · rw [hxv]; exact ((hadj u v).mpr (Or.inl rfl)).reachable
      · rw [hxw]; exact ((hadj u w).mpr (Or.inr rfl)).reachable
    exact fun x hx y hy ↦ (hu_r x hx).symm.trans (hu_r y hy)
  have hwalk : ∀ {a b : Fin k}, Φ.Walk a b → a = b ∨ (a ∈ B₀ ∧ b ∈ B₀) := by
    intro a b p; induction p with
    | nil => exact Or.inl rfl
    | @cons x y z hxy _ ih =>
      have hxyB : x ∈ B₀ ∧ y ∈ B₀ := by
        rcases (hadj x y).mp hxy with heq | heq <;>
          rcases Sym2.eq_iff.mp heq with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩ <;>
          simp [B₀, hx_eq, hy_eq]
      rcases ih with rfl | ⟨_, hzB⟩
      · exact Or.inr hxyB
      · exact Or.inr ⟨hxyB.1, hzB⟩
  have hΦ_comp : ∀ x y : Fin k, Φ.Reachable x y ↔
      ∃ i : Fin (k - 2), x ∈ extendBySingletons B hr_eq i ∧ y ∈ extendBySingletons B hr_eq i := by
    intro x y; rw [hS_rel x y]
    refine ⟨fun ⟨p⟩ ↦ (hwalk p).imp id fun h ↦ ⟨0, h.1, h.2⟩, ?_⟩
    rintro (rfl | ⟨_, hx, hy⟩); exacts [SimpleGraph.Reachable.refl _, hΦ_B₀ x hx y hy]
  rw [card_trees_superset_forest (by omega) _ hS_ne hS_disj hS_cov Φ hΦ_acyc hΦ_comp, hprod,
    Fin.prod_univ_one, hB₀_card]
  rcases eq_or_lt_of_le hk3 with rfl | hk4
  · simp
  · rw [ite_eq_right_iff.mpr (by omega), treeAdjFormula_of_four_le hk4]
    have hsub : k - 2 - 2 = k - 4 := by omega
    rw [hsub, mul_comm]

/-- Count $t_4(k) = 4 k^{k-4}$ of spanning trees on `Fin k` containing a fixed pair of
vertex-disjoint edges $e, f$. -/
theorem card_trees_with_dis_pair {k : ℕ} {e f : Sym2 (Fin k)} (h : IsDisjointEdgePair e f)
    [DecidablePred fun T : SimpleGraph (Fin k) ↦ e ∈ T.edgeSet ∧ f ∈ T.edgeSet] :
    ((completeTreeFinset k).filter fun T ↦ e ∈ T.edgeSet ∧ f ∈ T.edgeSet).card =
      treeDisFormula k := by
  classical
  have hcard_eq : ((completeTreeFinset k).filter fun T ↦ e ∈ T.edgeSet ∧ f ∈ T.edgeSet).card =
      ((completeTreeFinset k).filter
        fun T ↦ ∀ x ∈ ({e, f} : Finset (Sym2 (Fin k))), x ∈ T.edgeSet).card := by
    congr 1; ext T; simp
  have hk4 : 4 ≤ k := h.four_le
  have hef : e ≠ f := h.ne
  obtain ⟨he_nd, hf_nd, hdis⟩ := isDisjointEdgePair_iff_disjoint_toFinset.mp h
  have hM : IsEdgeMatching ({e, f} : Finset (Sym2 (Fin k))) := by
    refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hxf
      · exact he_nd
      · exact Finset.mem_singleton.mp hxf ▸ hf_nd
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hdis
      · exact hdis.symm
      · exact absurd rfl hxy
  rw [hcard_eq, card_trees_with_matching (by omega) hM, Finset.card_pair hef,
    treeDisFormula_of_four_le hk4]
  have hsub : k - 2 - 2 = k - 4 := by omega
  rw [hsub]; norm_num

/-- Uniform spanning tree probability $\mathbf{P}(P(T))$ of a property `P` among all spanning trees
of $K_n$. -/
noncomputable def ustProb (n : ℕ) (P : SimpleGraph (Fin n) → Prop) : ℝ := by
  classical exact (((completeTreeFinset n).filter P).card : ℝ) / ((completeTreeFinset n).card : ℝ)

theorem ustProb_def (n : ℕ) (P : SimpleGraph (Fin n) → Prop) [DecidablePred P] :
    ustProb n P =
      (((completeTreeFinset n).filter P).card : ℝ) / ((completeTreeFinset n).card : ℝ) := by
  unfold ustProb
  rw [Finset.filter_congr_decidable (completeTreeFinset n) P _]

/-- Marginal edge probability $\mathbf{P}(e \in T) = 2 / n$ in a uniform spanning tree of $K_n$. -/
theorem ustProb_mem_edgeSet {n : ℕ} {e : Sym2 (Fin n)}
    (he : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet) :
    ustProb n (fun T ↦ e ∈ T.edgeSet) = 2 / (n : ℝ) := by
  classical
  have hn2 : 2 ≤ n := two_le_of_mem_edgeSet_top he
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ustProb_def, card_trees_with_edge he, card_completeTreeFinset,
    cast_treeEdgeFormula_eq_zpow hn2, cast_treeFormula_eq_zpow (by omega)]
  have hexp : (n : ℝ) ^ ((n : ℤ) - 2) = (n : ℝ) ^ ((n : ℤ) - 3) * (n : ℝ) := by
    have h1 : ((n : ℤ) - 2) = ((n : ℤ) - 3) + 1 := by omega
    rw [h1, zpow_add_one₀ hn0]
  have hz0 : (n : ℝ) ^ ((n : ℤ) - 3) ≠ 0 := zpow_ne_zero _ hn0
  rw [hexp]; field_simp

/-- Joint probability $\mathbf{P}(e \in T \wedge f \in T) = 3 / n^2$ for an adjacent edge pair in a
uniform spanning tree of $K_n$, strictly below $(2 / n)^2 = 4 / n^2$ with ratio $3 / 4$. -/
theorem ustProb_adj_pair {n : ℕ} {e f : Sym2 (Fin n)} (h : IsAdjacentEdgePair e f) :
    ustProb n (fun T ↦ e ∈ T.edgeSet ∧ f ∈ T.edgeSet) = 3 / (n : ℝ) ^ 2 ∧
      ustProb n (fun T ↦ e ∈ T.edgeSet ∧ f ∈ T.edgeSet) <
        ustProb n (fun T ↦ e ∈ T.edgeSet) * ustProb n (fun T ↦ f ∈ T.edgeSet) := by
  classical
  have hn3 : 3 ≤ n := h.three_le
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨he_nd, hf_nd, _⟩ := isAdjacentEdgePair_iff.mp h
  have he : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := mem_edgeSet_top_iff.mpr he_nd
  have hf : f ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := mem_edgeSet_top_iff.mpr hf_nd
  have hjoint : ustProb n (fun T ↦ e ∈ T.edgeSet ∧ f ∈ T.edgeSet) = 3 / (n : ℝ) ^ 2 := by
    rw [ustProb_def, card_trees_with_adj_pair h, card_completeTreeFinset,
      cast_treeAdjFormula_eq_zpow hn3, cast_treeFormula_eq_zpow (by omega)]
    have hexp : (n : ℝ) ^ ((n : ℤ) - 2) = (n : ℝ) ^ ((n : ℤ) - 4) * (n : ℝ) ^ 2 := by
      have h2 : ((n : ℤ) - 2) = ((n : ℤ) - 4) + (2 : ℕ) := by omega
      rw [h2, zpow_add₀ hn0, zpow_natCast]
    have hz0 : (n : ℝ) ^ ((n : ℤ) - 4) ≠ 0 := zpow_ne_zero _ hn0
    rw [hexp]; field_simp
  refine ⟨hjoint, ?_⟩
  rw [hjoint, ustProb_mem_edgeSet he, ustProb_mem_edgeSet hf]
  have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_ne_zero hn0
  have hprod : (2 / (n : ℝ)) * (2 / (n : ℝ)) = 4 / (n : ℝ) ^ 2 := by ring
  rw [hprod]; exact div_lt_div_of_pos_right (by norm_num) hsq

/-- Joint probability $\mathbf{P}(e \in T \wedge f \in T) = 4 / n^2 = \mathbf{P}(e \in T)
\mathbf{P}(f \in T)$ (exact independence) for a vertex-disjoint edge pair in a uniform spanning tree
of $K_n$. -/
theorem ustProb_dis_pair {n : ℕ} {e f : Sym2 (Fin n)} (h : IsDisjointEdgePair e f) :
    ustProb n (fun T ↦ e ∈ T.edgeSet ∧ f ∈ T.edgeSet) = 4 / (n : ℝ) ^ 2 ∧
      ustProb n (fun T ↦ e ∈ T.edgeSet ∧ f ∈ T.edgeSet) =
        ustProb n (fun T ↦ e ∈ T.edgeSet) * ustProb n (fun T ↦ f ∈ T.edgeSet) := by
  classical
  have hn4 : 4 ≤ n := h.four_le
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨he_nd, hf_nd, _⟩ := isDisjointEdgePair_iff.mp h
  have he : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := mem_edgeSet_top_iff.mpr he_nd
  have hf : f ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := mem_edgeSet_top_iff.mpr hf_nd
  have hjoint : ustProb n (fun T ↦ e ∈ T.edgeSet ∧ f ∈ T.edgeSet) = 4 / (n : ℝ) ^ 2 := by
    rw [ustProb_def, card_trees_with_dis_pair h, card_completeTreeFinset,
      cast_treeDisFormula_eq_zpow hn4, cast_treeFormula_eq_zpow (by omega)]
    have hexp : (n : ℝ) ^ ((n : ℤ) - 2) = (n : ℝ) ^ ((n : ℤ) - 4) * (n : ℝ) ^ 2 := by
      have h2 : ((n : ℤ) - 2) = ((n : ℤ) - 4) + (2 : ℕ) := by omega
      rw [h2, zpow_add₀ hn0, zpow_natCast]
    have hz0 : (n : ℝ) ^ ((n : ℤ) - 4) ≠ 0 := zpow_ne_zero _ hn0
    rw [hexp]; field_simp
  refine ⟨hjoint, ?_⟩
  rw [hjoint, ustProb_mem_edgeSet he, ustProb_mem_edgeSet hf]; ring

/-- Stark's joint independence theorem for uniform spanning trees of $K_n$ ($n \ge 1$): for any
matching `M` of $s = |M|$ pairwise vertex-disjoint edges of $K_n$, the probability that a uniform
spanning tree contains every edge of `M` equals $(2 / n)^s = \prod_{e \in M} \mathbf{P}(e \in T)$.
-/
theorem ustProb_matching_eq_prod {n : ℕ} (hn : 1 ≤ n) {M : Finset (Sym2 (Fin n))}
    (hM : IsEdgeMatching M) :
    ustProb n (fun T ↦ ∀ e ∈ M, e ∈ T.edgeSet) = (2 / (n : ℝ)) ^ M.card ∧
      ustProb n (fun T ↦ ∀ e ∈ M, e ∈ T.edgeSet) =
        ∏ e ∈ M, ustProb n (fun T ↦ e ∈ T.edgeSet) := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ustProb n (fun T ↦ ∀ e ∈ M, e ∈ T.edgeSet) = (2 / (n : ℝ)) ^ M.card := by
    rw [ustProb_def, cast_card_trees_with_matching_eq_zpow hn hM, card_completeTreeFinset,
      cast_treeFormula_eq_zpow hn]
    have hexp : (n : ℝ) ^ ((n : ℤ) - 2) =
        (n : ℝ) ^ ((n : ℤ) - (M.card : ℤ) - 2) * (n : ℝ) ^ M.card := by
      have hadd : ((n : ℤ) - 2) = ((n : ℤ) - (M.card : ℤ) - 2) + (M.card : ℕ) := by omega
      rw [hadd, zpow_add₀ hn0, zpow_natCast]
    have hz0 : (n : ℝ) ^ ((n : ℤ) - (M.card : ℤ) - 2) ≠ 0 := zpow_ne_zero _ hn0
    rw [hexp, mul_comm ((n : ℝ) ^ ((n : ℤ) - (M.card : ℤ) - 2)),
      mul_div_mul_right ((2 : ℝ) ^ M.card) ((n : ℝ) ^ M.card) hz0, div_pow]
  refine ⟨hpow, ?_⟩
  rw [hpow]
  have hterm : ∀ e ∈ M, ustProb n (fun T ↦ e ∈ T.edgeSet) = 2 / (n : ℝ) := fun e he ↦
    ustProb_mem_edgeSet (mem_edgeSet_top_iff.mpr (hM.1 e he))
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]

end Papers.arxiv_2609_26134
