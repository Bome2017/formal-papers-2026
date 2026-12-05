module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: My Hanh Pham, Thanh Vu, "Contractible
   independence complexes of trees", arXiv:2604.10269, https://arxiv.org/abs/2604.10269.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ForestIndependenceComplex
public import Papers.arxiv_2604_10269.Defs

import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.PartitionFunction

/-!
# Branch-Removal Independence Polynomial Identities

This module formalizes Lemmas 2.1--2.6 of Pham and Vu, *Contractible independence complexes of
trees* (`arXiv:2604.10269`, Section 2), together with uniform step invariance (`MoveStep`) and
reduction-chain invariance (`ReducibleIn`) for the evaluation `I(G; -1)` of the independence
polynomial.
-/

universe u v

namespace Papers.arxiv_2604_10269

open SimpleGraph

public section

/-! ### Lemmas 2.1 and 2.2: Basic Identities and Path Evaluations -/

/-- Lemma 2.1(1): the independence polynomial of a disjoint union of graphs is
the product of their independence polynomials. -/
theorem lemma_techn_disjoint {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    (G₁ ⊕g G₂).independencePolynomial =
      G₁.independencePolynomial * G₂.independencePolynomial :=
  PaperLib.SimpleGraph.independencePolynomial_sum G₁ G₂

/-- Lemma 2.1(2): deletion-contraction identity for the independence polynomial
at a vertex `v`. -/
theorem lemma_techn_vertex {V : Type u} [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype ({v}ᶜ : Set V)] [Fintype ↑(G.setClosedNeighborhood {v})ᶜ] :
    G.independencePolynomial =
      (G.induce ({v}ᶜ : Set V)).independencePolynomial +
        Polynomial.X * (G.induce (G.setClosedNeighborhood {v})ᶜ).independencePolynomial :=
  SimpleGraph.independencePolynomial_eq_delete_add_X_mul_delete_closedNeighbor G v

/-- Lemma 2.2: periodic closed form of `I(P_n; -1)` with period `6`. -/
theorem lemma_paths (n : ℕ) :
    (pathGraph n).independencePolynomial.eval (-1) =
      if n % 6 = 0 ∨ n % 6 = 5 then 1
      else if n % 6 = 1 ∨ n % 6 = 4 then 0
      else -1 :=
  SimpleGraph.eval_neg_one_independencePolynomial_pathGraph n

/-! ### Auxiliary Factorization and Branch-Splitting Helpers -/

private noncomputable def induceSubIso {V : Type u} (G : SimpleGraph V)
    {S A : Set V} (hAS : A ⊆ S) :
    (G.induce S).induce (Subtype.val ⁻¹' A : Set S) ≃g G.induce A where
  toEquiv :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hAS y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

private noncomputable def induceCongrIso {V : Type u} (G : SimpleGraph V)
    {A B : Set V} (hAB : A = B) :
    G.induce A ≃g G.induce B := by
  subst hAB
  exact SimpleGraph.Iso.refl

private lemma eval_neg_one_induce_split {V : Type u} (G : SimpleGraph V)
    {S A : Set V} [Fintype S] [Fintype A] [Fintype ↑(S \ A)]
    (hAS : A ⊆ S) (hnoedge : ∀ a ∈ A, ∀ b ∈ S \ A, ¬ G.Adj a b) :
    (G.induce S).independencePolynomial.eval (-1) =
      (G.induce A).independencePolynomial.eval (-1) *
        (G.induce (S \ A)).independencePolynomial.eval (-1) := by
  classical
  let A' : Set S := Subtype.val ⁻¹' A
  let B' : Set S := Subtype.val ⁻¹' (S \ A)
  have hdisj : Disjoint A' B' := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    exact hxB.2 hxA
  have hunion : A' ∪ B' = Set.univ := by
    ext x
    simp only [A', B', Set.mem_union, Set.mem_preimage, Set.mem_sdiff, Set.mem_univ, iff_true]
    by_cases hx : x.1 ∈ A
    · exact Or.inl hx
    · exact Or.inr ⟨x.2, hx⟩
  have hno : ∀ a ∈ A', ∀ b ∈ B', ¬ (G.induce S).Adj a b := fun a ha b hb =>
    hnoedge a.1 ha b.1 hb
  have hprod := SimpleGraph.independencePolynomial_induce_union_of_disjoint (G.induce S)
    hdisj hunion hno
  have hA := (induceSubIso G hAS).independencePolynomial_eq
  have hB := (induceSubIso G (S := S) (A := S \ A) Set.sdiff_subset).independencePolynomial_eq
  rw [hprod, Polynomial.eval_mul, hA, hB]

private lemma eval_neg_one_induce_split_tailVerts {V : Type u} [Finite V]
    {G : SimpleGraph V} {u : V} (P : PureBranch G u)
    {S : Set V} [Fintype S] [Fintype ↑(S \ P.tailVerts)]
    (hu : u ∉ S) (hPS : P.tailVerts ⊆ S) :
    (G.induce S).independencePolynomial.eval (-1) =
      (pathGraph P.length).independencePolynomial.eval (-1) *
        (G.induce (S \ P.tailVerts)).independencePolynomial.eval (-1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hno : ∀ a ∈ P.tailVerts, ∀ b ∈ S \ P.tailVerts, ¬ G.Adj a b := by
    intro a ha b hb
    apply P.not_adj_tailVerts_outside ha
    rintro (rfl | hbP)
    · exact hu hb.1
    · exact hb.2 hbP
  rw [eval_neg_one_induce_split G hPS hno]
  rcases P.iso_pathGraph_tailVerts with ⟨e⟩
  rw [e.independencePolynomial_eq]

private lemma eval_neg_one_induce_split_tailVerts_erase_first {V : Type u} [Finite V]
    {G : SimpleGraph V} {u : V} (P : PureBranch G u)
    {S : Set V} [Fintype S] [Fintype ↑(S \ (P.tailVerts \ {P.firstVertex}))]
    (hu : u ∉ S) (hf : P.firstVertex ∉ S) (hPS : P.tailVerts \ {P.firstVertex} ⊆ S) :
    (G.induce S).independencePolynomial.eval (-1) =
      (pathGraph (P.length - 1)).independencePolynomial.eval (-1) *
        (G.induce (S \ (P.tailVerts \ {P.firstVertex}))).independencePolynomial.eval (-1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hno : ∀ a ∈ P.tailVerts \ {P.firstVertex},
      ∀ b ∈ S \ (P.tailVerts \ {P.firstVertex}), ¬ G.Adj a b := by
    intro a ha b hb
    apply P.not_adj_tailVerts_outside ha.1
    rintro (rfl | hbP)
    · exact hu hb.1
    · apply hb.2
      refine ⟨hbP, ?_⟩
      rintro rfl
      exact hf hb.1
  rw [eval_neg_one_induce_split G hPS hno]
  rcases P.iso_pathGraph_tailVerts_erase_first with ⟨e⟩
  rw [e.independencePolynomial_eq]

private lemma eval_neg_one_induce_compl_u_of_finset {V : Type u} [Finite V]
    {G : SimpleGraph V} {u : V} (R : Finset (PureBranch G u))
    [Fintype ({u}ᶜ : Set V)] [Fintype ↑(({u}ᶜ : Set V) \ ⋃ P ∈ R, P.tailVerts)] :
    (G.induce ({u}ᶜ : Set V)).independencePolynomial.eval (-1) =
      (∏ P ∈ R, (pathGraph P.length).independencePolynomial.eval (-1)) *
        (G.induce (({u}ᶜ : Set V) \ ⋃ P ∈ R, P.tailVerts)).independencePolynomial.eval (-1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices ∀ [Fintype ↑(({u}ᶜ : Set V) \ ⋃ P ∈ R, P.tailVerts)],
      (G.induce ({u}ᶜ : Set V)).independencePolynomial.eval (-1) =
        (∏ P ∈ R, (pathGraph P.length).independencePolynomial.eval (-1)) *
          (G.induce (({u}ᶜ : Set V) \ ⋃ P ∈ R, P.tailVerts)).independencePolynomial.eval (-1) from
    this
  induction R using Finset.induction_on with
  | empty =>
    intro _
    have hset : ({u}ᶜ : Set V) =
        ({u}ᶜ : Set V) \ ⋃ P ∈ (∅ : Finset (PureBranch G u)), P.tailVerts := by
      ext v; simp
    rw [Finset.prod_empty, one_mul, (induceCongrIso G hset).independencePolynomial_eq]
  | @insert P R hPR ih =>
    intro _
    have hsub : P.tailVerts ⊆ ({u}ᶜ : Set V) \ ⋃ Q ∈ R, Q.tailVerts := by
      intro x hx
      refine ⟨(P.mem_tailVerts_iff.mp hx).2, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro Q hQR hxQ
      have hne : P ≠ Q := fun h => hPR (h ▸ hQR)
      exact Set.disjoint_left.mp (P.disjoint_tailVerts_of_ne hne) hx hxQ
    have hu : u ∉ ({u}ᶜ : Set V) \ ⋃ Q ∈ R, Q.tailVerts := fun h => h.1 rfl
    have hsplit := eval_neg_one_induce_split_tailVerts P hu hsub
    have hset : (({u}ᶜ : Set V) \ ⋃ Q ∈ R, Q.tailVerts) \ P.tailVerts =
        ({u}ᶜ : Set V) \ ⋃ Q ∈ insert P R, Q.tailVerts := by
      ext v
      simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion,
        Finset.mem_insert, not_exists, exists_prop]
      constructor
      · rintro ⟨⟨hvu, hvR⟩, hvP⟩
        refine ⟨hvu, ?_⟩
        rintro Q ⟨rfl | hQR, hvQ⟩
        · exact hvP hvQ
        · exact hvR Q ⟨hQR, hvQ⟩
      · rintro ⟨hvu, hvn⟩
        exact ⟨⟨hvu, fun Q h => hvn Q ⟨Or.inr h.1, h.2⟩⟩, fun hvP => hvn P ⟨Or.inl rfl, hvP⟩⟩
    rw [ih, hsplit, (induceCongrIso G hset).independencePolynomial_eq, Finset.prod_insert hPR]
    ring

private lemma eval_neg_one_induce_compl_closedNeighbor_of_finset {V : Type u} [Finite V]
    {G : SimpleGraph V} {u : V} (R : Finset (PureBranch G u))
    [Fintype ↑(G.setClosedNeighborhood {u})ᶜ]
    [Fintype ↑((G.setClosedNeighborhood {u})ᶜ \ ⋃ P ∈ R, P.tailVerts)] :
    (G.induce (G.setClosedNeighborhood {u})ᶜ).independencePolynomial.eval (-1) =
      (∏ P ∈ R, (pathGraph (P.length - 1)).independencePolynomial.eval (-1)) *
        (G.induce ((G.setClosedNeighborhood {u})ᶜ \
          ⋃ P ∈ R, P.tailVerts)).independencePolynomial.eval (-1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices ∀ [Fintype ↑((G.setClosedNeighborhood {u})ᶜ \ ⋃ P ∈ R, P.tailVerts)],
      (G.induce (G.setClosedNeighborhood {u})ᶜ).independencePolynomial.eval (-1) =
        (∏ P ∈ R, (pathGraph (P.length - 1)).independencePolynomial.eval (-1)) *
          (G.induce ((G.setClosedNeighborhood {u})ᶜ \
            ⋃ P ∈ R, P.tailVerts)).independencePolynomial.eval (-1) from
    this
  induction R using Finset.induction_on with
  | empty =>
    intro _
    have hset : (G.setClosedNeighborhood {u})ᶜ =
        (G.setClosedNeighborhood {u})ᶜ \ ⋃ P ∈ (∅ : Finset (PureBranch G u)), P.tailVerts := by
      ext v; simp
    rw [Finset.prod_empty, one_mul, (induceCongrIso G hset).independencePolynomial_eq]
  | @insert P R hPR ih =>
    intro _
    have hsub : P.tailVerts \ {P.firstVertex} ⊆
        (G.setClosedNeighborhood {u})ᶜ \ ⋃ Q ∈ R, Q.tailVerts := by
      intro x hx
      refine ⟨P.not_mem_closedNeighbor_of_ne_firstVertex hx.1 hx.2, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro Q hQR hxQ
      have hne : P ≠ Q := fun h => hPR (h ▸ hQR)
      exact Set.disjoint_left.mp (P.disjoint_tailVerts_of_ne hne) hx.1 hxQ
    have hu : u ∉ (G.setClosedNeighborhood {u})ᶜ \ ⋃ Q ∈ R, Q.tailVerts := fun h =>
      h.1 (SimpleGraph.mem_setClosedNeighborhood_singleton_iff.mpr (Or.inl rfl))
    have hf : P.firstVertex ∉ (G.setClosedNeighborhood {u})ᶜ \ ⋃ Q ∈ R, Q.tailVerts := fun h =>
      h.1 (SimpleGraph.mem_setClosedNeighborhood_singleton_iff.mpr (Or.inr P.adj_firstVertex))
    have hsplit := eval_neg_one_induce_split_tailVerts_erase_first P hu hf hsub
    have hset : ((G.setClosedNeighborhood {u})ᶜ \ ⋃ Q ∈ R, Q.tailVerts) \
          (P.tailVerts \ {P.firstVertex}) =
        (G.setClosedNeighborhood {u})ᶜ \ ⋃ Q ∈ insert P R, Q.tailVerts := by
      ext v
      simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_insert,
        Set.mem_singleton_iff, not_exists, exists_prop, not_and, not_not]
      constructor
      · rintro ⟨⟨hvN, hvR⟩, hvP⟩
        refine ⟨hvN, ?_⟩
        rintro Q (hQP | hQR) hvQ
        · subst hQP
          have hvf : v = Q.firstVertex := hvP hvQ
          exact hvN (hvf ▸ SimpleGraph.mem_setClosedNeighborhood_singleton_iff.mpr
            (Or.inr Q.adj_firstVertex))
        · exact hvR Q hQR hvQ
      · rintro ⟨hvN, hvn⟩
        exact ⟨⟨hvN, fun Q hQR hvQ => hvn Q (Or.inr hQR) hvQ⟩,
          fun hvP => False.elim (hvn P (Or.inl rfl) hvP)⟩
    rw [ih, hsplit, (induceCongrIso G hset).independencePolynomial_eq, Finset.prod_insert hPR]
    ring

private lemma root_mem_compl_iUnion_tailVerts {V : Type u} {G : SimpleGraph V} {u : V}
    (R : Finset (PureBranch G u)) :
    u ∈ (⋃ P ∈ R, P.tailVerts)ᶜ := by
  simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  intro P _ huP
  exact (P.mem_tailVerts_iff.mp huP).2 rfl

private noncomputable def induceComplRootIso {V : Type u} {G : SimpleGraph V} {u : V}
    (R : Finset (PureBranch G u)) :
    let U : Set V := (⋃ P ∈ R, P.tailVerts)ᶜ
    let u' : U := ⟨u, root_mem_compl_iUnion_tailVerts R⟩
    (G.induce U).induce ({u'}ᶜ : Set U) ≃g
      G.induce (({u}ᶜ : Set V) \ ⋃ P ∈ R, P.tailVerts) := by
  dsimp only
  let U : Set V := (⋃ P ∈ R, P.tailVerts)ᶜ
  let u' : U := ⟨u, root_mem_compl_iUnion_tailVerts R⟩
  refine
    { toEquiv :=
        { toFun := fun x => ⟨x.1.1, fun h => x.2 (Subtype.ext h), x.1.2⟩
          invFun := fun y => ⟨⟨y.1, y.2.2⟩, fun h => y.2.1 (congrArg Subtype.val h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }

private noncomputable def induceComplClosedNeighborIso {V : Type u} {G : SimpleGraph V} {u : V}
    (R : Finset (PureBranch G u)) :
    let U : Set V := (⋃ P ∈ R, P.tailVerts)ᶜ
    let u' : U := ⟨u, root_mem_compl_iUnion_tailVerts R⟩
    (G.induce U).induce ((G.induce U).setClosedNeighborhood {u'})ᶜ ≃g
      G.induce ((G.setClosedNeighborhood {u})ᶜ \ ⋃ P ∈ R, P.tailVerts) := by
  dsimp only
  let U : Set V := (⋃ P ∈ R, P.tailVerts)ᶜ
  let u' : U := ⟨u, root_mem_compl_iUnion_tailVerts R⟩
  refine
    { toEquiv :=
        { toFun := fun x => ⟨x.1.1, fun h => x.2 (by
            rw [SimpleGraph.mem_setClosedNeighborhood_singleton_iff] at h ⊢
            rcases h with hEq | hadj
            · exact Or.inl (Subtype.ext hEq)
            · exact Or.inr hadj), x.1.2⟩
          invFun := fun y => ⟨⟨y.1, y.2.2⟩, fun h => y.2.1 (by
            rw [SimpleGraph.mem_setClosedNeighborhood_singleton_iff] at h ⊢
            rcases h with hEq | hadj
            · exact Or.inl (congrArg Subtype.val hEq)
            · exact Or.inr hadj)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }

private lemma prod_ite_neg_one_one {α : Type*} (R : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (∏ x ∈ R, if p x then (-1 : ℤ) else 1) = (-1 : ℤ) ^ (R.filter p).card := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | @insert a R ha ih =>
    rw [Finset.prod_insert ha, Finset.filter_insert]
    by_cases hp : p a
    · simp only [hp, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1), ih, pow_succ']
    · simp only [hp, ↓reduceIte, one_mul, ih]

private lemma neg_one_pow_eq_ite_odd (m : ℕ) :
    (-1 : ℤ) ^ m = if decide (Odd m) then -1 else 1 := by
  rcases Nat.even_or_odd m with hev | hodd
  · have hnot : ¬ Odd m := Nat.not_odd_iff_even.mpr hev
    simp only [decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, hev.neg_one_pow]
  · simp only [decide_eq_true hodd, ↓reduceIte, hodd.neg_one_pow]

/-! ### Lemmas 2.3--2.6: Pure-Branch Removal Identities -/

/-- Lemma 2.3: if a branching point `u` of `G` has both a pure branch of
type `1` and a pure branch of type `2`, then `I(G; -1) = 0`. -/
theorem lemma_mix_1_2 {V : Type u} [Fintype V] {G : SimpleGraph V} {u : V}
    (P Q : PureBranch G u) (hP : P.branchType = 1) (hQ : Q.branchType = 2) :
    G.independencePolynomial.eval (-1) = 0 := by
  classical
  have hPu : P.tailVerts ⊆ ({u}ᶜ : Set V) := fun _ hx => (P.mem_tailVerts_iff.mp hx).2
  have h1 : (G.induce ({u}ᶜ : Set V)).independencePolynomial.eval (-1) = 0 := by
    rw [eval_neg_one_induce_split_tailVerts P (S := ({u}ᶜ : Set V)) (fun h => h rfl) hPu,
      lemma_paths]
    have hPmod : P.length % 3 = 1 := hP
    have hmod : P.length % 6 = 1 ∨ P.length % 6 = 4 := by omega
    rcases hmod with h | h <;> rw [h] <;> norm_num
  have hQN : Q.tailVerts \ {Q.firstVertex} ⊆ (G.setClosedNeighborhood {u})ᶜ :=
    fun _ hx => Q.not_mem_closedNeighbor_of_ne_firstVertex hx.1 hx.2
  have huN : u ∉ (G.setClosedNeighborhood {u})ᶜ := fun h =>
    h (SimpleGraph.mem_setClosedNeighborhood_singleton_iff.mpr (Or.inl rfl))
  have hfN : Q.firstVertex ∉ (G.setClosedNeighborhood {u})ᶜ := fun h =>
    h (SimpleGraph.mem_setClosedNeighborhood_singleton_iff.mpr (Or.inr Q.adj_firstVertex))
  have h2 : (G.induce (G.setClosedNeighborhood {u})ᶜ).independencePolynomial.eval (-1) = 0 := by
    rw [eval_neg_one_induce_split_tailVerts_erase_first Q huN hfN hQN, lemma_paths]
    have hQmod : Q.length % 3 = 2 := hQ
    have hmod : (Q.length - 1) % 6 = 1 ∨ (Q.length - 1) % 6 = 4 := by omega
    rcases hmod with h | h <;> rw [h] <;> norm_num
  rw [SimpleGraph.eval_neg_one_independencePolynomial_eq_sub G u, h1, h2, sub_self]

/-- Lemma 2.4: removing a finite set `R` of pure branches of type `1`
at a branching point `u` while keeping another pure branch `P₀ ∉ R` of type `1` multiplies
`I(G; -1)` by `(-1)^s`, where `s` is the number of branches in `R` with length `≡ 4 (mod 6)`. -/
theorem lemma_pure_type_1 {V : Type u} [Fintype V] {G : SimpleGraph V} {u : V}
    (P₀ : PureBranch G u) (R : Finset (PureBranch G u))
    (hP₀_notMem : P₀ ∉ R) (hP₀ : P₀.branchType = 1) (hR : ∀ P ∈ R, P.branchType = 1)
    [Fintype ↑(⋃ P ∈ R, P.tailVerts)ᶜ] :
    G.independencePolynomial.eval (-1) =
      (-1 : ℤ) ^ (R.filter fun P => P.length % 6 = 4).card *
        (G.induce (⋃ P ∈ R, P.tailVerts)ᶜ).independencePolynomial.eval (-1) := by
  classical
  have hP₀_path : (pathGraph P₀.length).independencePolynomial.eval (-1) = 0 := by
    rw [lemma_paths]
    have hPmod : P₀.length % 3 = 1 := hP₀
    have hmod : P₀.length % 6 = 1 ∨ P₀.length % 6 = 4 := by omega
    rcases hmod with h | h <;> rw [h] <;> norm_num
  have hGu0 : (G.induce ({u}ᶜ : Set V)).independencePolynomial.eval (-1) = 0 := by
    rw [eval_neg_one_induce_split_tailVerts P₀ (S := ({u}ᶜ : Set V)) (fun h => h rfl)
      (fun _ hx => (P₀.mem_tailVerts_iff.mp hx).2), hP₀_path, zero_mul]
  let U : Set V := (⋃ P ∈ R, P.tailVerts)ᶜ
  let u' : U := ⟨u, root_mem_compl_iUnion_tailVerts R⟩
  have hP₀_sub : P₀.tailVerts ⊆ ({u}ᶜ : Set V) \ ⋃ P ∈ R, P.tailVerts := by
    intro x hx
    refine ⟨(P₀.mem_tailVerts_iff.mp hx).2, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro Q hQR hxQ
    exact Set.disjoint_left.mp (P₀.disjoint_tailVerts_of_ne (fun h => hP₀_notMem (h ▸ hQR))) hx hxQ
  have hHu0 : ((G.induce U).induce ({u'}ᶜ : Set U)).independencePolynomial.eval (-1) = 0 := by
    rw [(induceComplRootIso R).independencePolynomial_eq,
      eval_neg_one_induce_split_tailVerts P₀ (S := ({u}ᶜ : Set V) \ ⋃ P ∈ R, P.tailVerts)
        (fun h => h.1 rfl) hP₀_sub, hP₀_path, zero_mul]
  have hGsub := SimpleGraph.eval_neg_one_independencePolynomial_eq_sub G u
  have hHsub := SimpleGraph.eval_neg_one_independencePolynomial_eq_sub (G.induce U) u'
  rw [hGu0, zero_sub] at hGsub
  rw [hHu0, zero_sub] at hHsub
  have hprod : (∏ P ∈ R, (pathGraph (P.length - 1)).independencePolynomial.eval (-1)) =
      (-1 : ℤ) ^ (R.filter fun P => P.length % 6 = 4).card := by
    rw [← prod_ite_neg_one_one R (fun P => P.length % 6 = 4)]
    refine Finset.prod_congr rfl fun P hPR => ?_
    rw [lemma_paths]
    have hPmod : P.length % 3 = 1 := hR P hPR
    have hpos : 0 < P.length := P.length_pos
    have hmod : P.length % 6 = 1 ∨ P.length % 6 = 4 := by omega
    rcases hmod with h | h
    · have h1 : (P.length - 1) % 6 = 0 := by omega
      rw [h1, h]; norm_num
    · have h1 : (P.length - 1) % 6 = 3 := by omega
      rw [h1, h]; norm_num
  have hN := eval_neg_one_induce_compl_closedNeighbor_of_finset R
  rw [hprod, ← (induceComplClosedNeighborIso R).independencePolynomial_eq] at hN
  rw [hGsub, hHsub, hN]
  ring

/-- Lemma 2.5: removing a finite set `R` of pure branches of type `2`
at a branching point `u` while keeping another pure branch `P₀ ∉ R` of type `2` multiplies
`I(G; -1)` by `(-1)^s`, where `s` is the number of branches in `R` with length `≡ 2 (mod 6)`. -/
theorem lemma_pure_type_2 {V : Type u} [Fintype V] {G : SimpleGraph V} {u : V}
    (P₀ : PureBranch G u) (R : Finset (PureBranch G u))
    (hP₀_notMem : P₀ ∉ R) (hP₀ : P₀.branchType = 2) (hR : ∀ P ∈ R, P.branchType = 2)
    [Fintype ↑(⋃ P ∈ R, P.tailVerts)ᶜ] :
    G.independencePolynomial.eval (-1) =
      (-1 : ℤ) ^ (R.filter fun P => P.length % 6 = 2).card *
        (G.induce (⋃ P ∈ R, P.tailVerts)ᶜ).independencePolynomial.eval (-1) := by
  classical
  have hP₀_path : (pathGraph (P₀.length - 1)).independencePolynomial.eval (-1) = 0 := by
    rw [lemma_paths]
    have hPmod : P₀.length % 3 = 2 := hP₀
    have hmod : (P₀.length - 1) % 6 = 1 ∨ (P₀.length - 1) % 6 = 4 := by omega
    rcases hmod with h | h <;> rw [h] <;> norm_num
  have hP₀N_sub : P₀.tailVerts \ {P₀.firstVertex} ⊆ (G.setClosedNeighborhood {u})ᶜ :=
    fun _ hx => P₀.not_mem_closedNeighbor_of_ne_firstVertex hx.1 hx.2
  have huN : u ∉ (G.setClosedNeighborhood {u})ᶜ := fun h =>
    h (SimpleGraph.mem_setClosedNeighborhood_singleton_iff.mpr (Or.inl rfl))
  have hfN : P₀.firstVertex ∉ (G.setClosedNeighborhood {u})ᶜ := fun h =>
    h (SimpleGraph.mem_setClosedNeighborhood_singleton_iff.mpr (Or.inr P₀.adj_firstVertex))
  have hGN0 : (G.induce (G.setClosedNeighborhood {u})ᶜ).independencePolynomial.eval (-1) = 0 := by
    rw [eval_neg_one_induce_split_tailVerts_erase_first P₀ huN hfN hP₀N_sub, hP₀_path, zero_mul]
  let U : Set V := (⋃ P ∈ R, P.tailVerts)ᶜ
  let u' : U := ⟨u, root_mem_compl_iUnion_tailVerts R⟩
  have hP₀_sub : P₀.tailVerts \ {P₀.firstVertex} ⊆
      (G.setClosedNeighborhood {u})ᶜ \ ⋃ P ∈ R, P.tailVerts := by
    intro x hx
    refine ⟨hP₀N_sub hx, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro Q hQR hxQ
    exact Set.disjoint_left.mp (P₀.disjoint_tailVerts_of_ne (fun h => hP₀_notMem (h ▸ hQR)))
      hx.1 hxQ
  have hHN0 :
      ((G.induce U).induce ((G.induce U).setClosedNeighborhood {u'})ᶜ).independencePolynomial.eval
        (-1) = 0 := by
    rw [(induceComplClosedNeighborIso R).independencePolynomial_eq,
      eval_neg_one_induce_split_tailVerts_erase_first P₀
        (S := (G.setClosedNeighborhood {u})ᶜ \ ⋃ P ∈ R, P.tailVerts)
        (fun h => huN h.1) (fun h => hfN h.1) hP₀_sub, hP₀_path, zero_mul]
  have hGsub := SimpleGraph.eval_neg_one_independencePolynomial_eq_sub G u
  have hHsub := SimpleGraph.eval_neg_one_independencePolynomial_eq_sub (G.induce U) u'
  rw [hGN0, sub_zero] at hGsub
  rw [hHN0, sub_zero] at hHsub
  have hprod : (∏ P ∈ R, (pathGraph P.length).independencePolynomial.eval (-1)) =
      (-1 : ℤ) ^ (R.filter fun P => P.length % 6 = 2).card := by
    rw [← prod_ite_neg_one_one R (fun P => P.length % 6 = 2)]
    refine Finset.prod_congr rfl fun P hPR => ?_
    rw [lemma_paths]
    have hPmod : P.length % 3 = 2 := hR P hPR
    have hmod : P.length % 6 = 2 ∨ P.length % 6 = 5 := by omega
    rcases hmod with h | h <;> rw [h] <;> norm_num
  have hu_eq := eval_neg_one_induce_compl_u_of_finset R
  rw [hprod, ← (induceComplRootIso R).independencePolynomial_eq] at hu_eq
  rw [hGsub, hHsub, hu_eq]

/-- Lemma 2.6: removing a finite set `R` of pure branches of type `0`
at a branching point `u` multiplies `I(G; -1)` by `(-1)^s`, where `s` is the number of branches
in `R` with length `≡ 3 (mod 6)`. -/
theorem lemma_pure_type_3 {V : Type u} [Fintype V] {G : SimpleGraph V} {u : V}
    (R : Finset (PureBranch G u)) (hR : ∀ P ∈ R, P.branchType = 0)
    [Fintype ↑(⋃ P ∈ R, P.tailVerts)ᶜ] :
    G.independencePolynomial.eval (-1) =
      (-1 : ℤ) ^ (R.filter fun P => P.length % 6 = 3).card *
        (G.induce (⋃ P ∈ R, P.tailVerts)ᶜ).independencePolynomial.eval (-1) := by
  classical
  let U : Set V := (⋃ P ∈ R, P.tailVerts)ᶜ
  let u' : U := ⟨u, root_mem_compl_iUnion_tailVerts R⟩
  have hprod1 : (∏ P ∈ R, (pathGraph P.length).independencePolynomial.eval (-1)) =
      (-1 : ℤ) ^ (R.filter fun P => P.length % 6 = 3).card := by
    rw [← prod_ite_neg_one_one R (fun P => P.length % 6 = 3)]
    refine Finset.prod_congr rfl fun P hPR => ?_
    rw [lemma_paths]
    have hPmod : P.length % 3 = 0 := hR P hPR
    have hmod : P.length % 6 = 0 ∨ P.length % 6 = 3 := by omega
    rcases hmod with h | h <;> rw [h] <;> norm_num
  have hprod2 : (∏ P ∈ R, (pathGraph (P.length - 1)).independencePolynomial.eval (-1)) =
      (-1 : ℤ) ^ (R.filter fun P => P.length % 6 = 3).card := by
    rw [← prod_ite_neg_one_one R (fun P => P.length % 6 = 3)]
    refine Finset.prod_congr rfl fun P hPR => ?_
    rw [lemma_paths]
    have hPmod : P.length % 3 = 0 := hR P hPR
    have hpos : 0 < P.length := P.length_pos
    have hmod : P.length % 6 = 0 ∨ P.length % 6 = 3 := by omega
    rcases hmod with h | h
    · have h1 : (P.length - 1) % 6 = 5 := by omega
      rw [h1, h]; norm_num
    · have h1 : (P.length - 1) % 6 = 2 := by omega
      rw [h1, h]; norm_num
  have hu_eq := eval_neg_one_induce_compl_u_of_finset R
  have hN_eq := eval_neg_one_induce_compl_closedNeighbor_of_finset R
  rw [hprod1, ← (induceComplRootIso R).independencePolynomial_eq] at hu_eq
  rw [hprod2, ← (induceComplClosedNeighborIso R).independencePolynomial_eq] at hN_eq
  rw [SimpleGraph.eval_neg_one_independencePolynomial_eq_sub G u,
    SimpleGraph.eval_neg_one_independencePolynomial_eq_sub (G.induce U) u', hu_eq, hN_eq]
  ring

/-- Single-branch form of Lemma 2.6: removing one pure branch `P` of
type `0` multiplies `I(G; -1)` by `-1` if `P.length ≡ 3 (mod 6)` and by `1` otherwise. -/
theorem lemma_pure_type_3_single {V : Type u} [Fintype V] {G : SimpleGraph V} {u : V}
    (P : PureBranch G u) (hP : P.branchType = 0) [Fintype ↑P.tailVertsᶜ] :
    G.independencePolynomial.eval (-1) =
      (if P.length % 6 = 3 then -1 else 1) *
        (G.induce P.tailVertsᶜ).independencePolynomial.eval (-1) := by
  classical
  have h := lemma_pure_type_3 ({P} : Finset (PureBranch G u)) (by simpa using hP)
  have hset : (⋃ Q ∈ ({P} : Finset (PureBranch G u)), Q.tailVerts)ᶜ = P.tailVertsᶜ := by
    ext v; simp
  rw [(induceCongrIso G hset).independencePolynomial_eq] at h
  by_cases h3 : P.length % 6 = 3
  · rw [Finset.filter_singleton] at h
    simp only [h3, ↓reduceIte, Finset.card_singleton, pow_one] at h ⊢
    exact h
  · rw [Finset.filter_singleton] at h
    simp only [h3, ↓reduceIte, Finset.card_empty, pow_zero] at h ⊢
    exact h

/-! ### Uniform Reduction-Move and Reduction-Chain Invariance -/

/-- Each reduction move `MoveStep G S isOdd` multiplies `I(G; -1)` by `-1` if `isOdd` is `true`
and leaves `I(G; -1)` unchanged if `isOdd` is `false`. -/
theorem MoveStep.eval_neg_one_eq {V : Type u} [Fintype V] {G : SimpleGraph V}
    {S : Set V} [Fintype S] {isOdd : Bool} (hM : MoveStep G S isOdd) :
    G.independencePolynomial.eval (-1) =
      (if isOdd then -1 else 1) * (G.induce S).independencePolynomial.eval (-1) := by
  classical
  cases hM with
  | mix12 u P Q hP hQ =>
    have hG0 : G.independencePolynomial.eval (-1) = 0 := lemma_mix_1_2 P Q hP hQ
    have hne : P ≠ Q := by
      intro h
      rw [h, hQ] at hP
      omega
    rcases P.iso_pathGraph_union hne with ⟨e⟩
    have hS0 :
        (G.induce (insert u (P.tailVerts ∪ Q.tailVerts))).independencePolynomial.eval (-1) = 0 := by
      rw [e.independencePolynomial_eq, lemma_paths]
      have hPmod : P.length % 3 = 1 := hP
      have hQmod : Q.length % 3 = 2 := hQ
      have hmod : (P.length + Q.length + 1) % 6 = 1 ∨ (P.length + Q.length + 1) % 6 = 4 := by omega
      rcases hmod with h | h <;> rw [h] <;> norm_num
    simp [hG0, hS0]
  | sameType u c hc P₀ R _ hP₀ hP₀_type htype _ =>
    rcases hc with rfl | rfl
    · rw [lemma_pure_type_1 P₀ R hP₀ hP₀_type htype, neg_one_pow_eq_ite_odd]
      have hcard :
          (R.filter fun P => P.length % 6 = 4).card =
            (R.filter fun P => if (1 : ℕ) = 1 then P.length % 6 = 4 else P.length % 6 = 2).card :=
        congrArg Finset.card (by ext P; rw [Finset.mem_filter, Finset.mem_filter]; simp)
      rw [hcard]
    · rw [lemma_pure_type_2 P₀ R hP₀ hP₀_type htype, neg_one_pow_eq_ite_odd]
      have hcard :
          (R.filter fun P => P.length % 6 = 2).card =
            (R.filter fun P => if (2 : ℕ) = 1 then P.length % 6 = 4 else P.length % 6 = 2).card :=
        congrArg Finset.card (by ext P; rw [Finset.mem_filter, Finset.mem_filter]; simp)
      rw [hcard]
  | type0 u R _ htype =>
    rw [lemma_pure_type_3 R htype, neg_one_pow_eq_ite_odd]

/-- If `G` is reducible to `H` via a reduction sequence with `k` odd moves, then
`I(G; -1) = (-1)^k * I(H; -1)`. -/
theorem ReducibleIn.eval_neg_one_eq {V : Type u} [Fintype V] {W : Type v} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (h : ReducibleIn G H k) :
    G.independencePolynomial.eval (-1) =
      (-1 : ℤ) ^ k * H.independencePolynomial.eval (-1) := by
  suffices ∀ [Fintype V] [Fintype W],
      G.independencePolynomial.eval (-1) = (-1 : ℤ) ^ k * H.independencePolynomial.eval (-1) from
    this
  induction h with
  | of_iso hIso =>
    intro _ _
    rcases hIso with ⟨e⟩
    simp [e.independencePolynomial_eq]
  | @step _ _ _ _ S isOdd k hM _ ih =>
    intro _ _
    classical
    have hstep := hM.eval_neg_one_eq
    rw [hstep, ih]
    cases isOdd <;> simp [pow_succ, mul_comm]

end

end Papers.arxiv_2604_10269
