module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jędrzej Stempin, Santiago Llorens, Felix
   Huber, "Counterexamples to the fractional coloring conjecture for triply efficient shadow
   tomography", arXiv:2608.20113, https://arxiv.org/abs/2608.20113. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndepNum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lexicographic Graph Products and Fractional Chromatic Number

This module formalizes the graph-theoretic foundations from Section 4 of `arXiv:2608.20113`
("Counterexamples to the fractional coloring conjecture for triply efficient shadow tomography"):

* Lexicographic graph products `lexProd` (`eq:lex-adjacency`) and `m`-fold lexicographic powers
  `lexPow` on `Fin m → V`.
* Fractional colorings `IsFractionalColoring` and the fractional chromatic number
  `fractionalChromaticNumber` (`eq:chif-def`), proved to be attained by a minimizing weighting via
  compactness.
* Monotonicity of independence number `SimpleGraph.indepNum` and `fractionalChromaticNumber` under
  graph embeddings / induced subgraphs (`eq:chi_monotone`, Fact (a)).
* Multiplicativity of `SimpleGraph.indepNum` and `fractionalChromaticNumber` under lexicographic
  products and powers (`eq:lex_product_multi`, Fact (b)).
* The universal lower bound `|V| / α(G) ≤ χ_f(G)` and equality for vertex-transitive graphs
  (`eq:vertex-transitive-chif`, Fact (c)).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_20113

open Finset SimpleGraph

/-! ### 1. Lexicographic Products and Powers -/

section LexProduct

variable {U V V' W W' : Type*}

/-- The **lexicographic product** `lexProd G H` (Eq. (8) of `arXiv:2608.20113`): vertices
`(i, j)` and `(k, l)` in `V × W` are adjacent iff `G.Adj i k`, or `i = k` and `H.Adj j l`. -/
def lexProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ H.Adj p.2 q.2)
  symm := ⟨fun _ _ h ↦ h.elim (fun hG ↦ Or.inl hG.symm)
    (fun ⟨heq, hH⟩ ↦ Or.inr ⟨heq.symm, hH.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (G.loopless.irrefl _) (fun ⟨_, hH⟩ ↦ H.loopless.irrefl _ hH)⟩

/-- Adjacency characterization for `lexProd`. -/
@[simp]
theorem lexProd_adj {G : SimpleGraph V} {H : SimpleGraph W} {p q : V × W} :
    (lexProd G H).Adj p q ↔ G.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ H.Adj p.2 q.2) :=
  Iff.rfl

/-- Graph isomorphism congruence for `lexProd`. -/
def lexProdCongr {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e₁ : G ≃g G') (e₂ : H ≃g H') : lexProd G H ≃g lexProd G' H' where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' {p q} := by
    rcases p with ⟨p₁, p₂⟩
    rcases q with ⟨q₁, q₂⟩
    change (G'.Adj (e₁ p₁) (e₁ q₁) ∨ (e₁ p₁ = e₁ q₁ ∧ H'.Adj (e₂ p₂) (e₂ q₂))) ↔
      (G.Adj p₁ q₁ ∨ (p₁ = q₁ ∧ H.Adj p₂ q₂))
    simp only [RelIso.map_rel_iff, e₁.injective.eq_iff]

/-- Graph embedding congruence for `lexProd`. -/
def lexProdEmbeddingCongr {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'}
    (f₁ : G ↪g G') (f₂ : H ↪g H') : lexProd G H ↪g lexProd G' H' where
  toEmbedding := Function.Embedding.prodMap f₁.toEmbedding f₂.toEmbedding
  map_rel_iff' {p q} := by
    rcases p with ⟨p₁, p₂⟩
    rcases q with ⟨q₁, q₂⟩
    change (G'.Adj (f₁ p₁) (f₁ q₁) ∨ (f₁ p₁ = f₁ q₁ ∧ H'.Adj (f₂ p₂) (f₂ q₂))) ↔
      (G.Adj p₁ q₁ ∨ (p₁ = q₁ ∧ H.Adj p₂ q₂))
    simp only [RelEmbedding.map_rel_iff, f₁.injective.eq_iff]

/-- The **`m`-fold lexicographic power** `lexPow G m` on `Fin m → V`: two tuples are adjacent iff
there exists a coordinate `k : Fin m` where they are adjacent in `G` and agree on all earlier
coordinates `j < k`. -/
def lexPow (G : SimpleGraph V) (m : ℕ) : SimpleGraph (Fin m → V) where
  Adj u v := ∃ k : Fin m, (∀ j : Fin m, j < k → u j = v j) ∧ G.Adj (u k) (v k)
  symm := ⟨fun _ _ ⟨k, hlt, hadj⟩ ↦ ⟨k, fun j hj ↦ (hlt j hj).symm, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ G.loopless.irrefl _ hadj⟩

/-- Adjacency characterization for `lexPow`. -/
theorem lexPow_adj {G : SimpleGraph V} {m : ℕ} {u v : Fin m → V} :
    (lexPow G m).Adj u v ↔
      ∃ k : Fin m, (∀ j : Fin m, j < k → u j = v j) ∧ G.Adj (u k) (v k) :=
  Iff.rfl

/-- `lexPow G 0` is isomorphic to the single-vertex edgeless graph `⊥ : SimpleGraph Unit`. -/
def lexPowZeroIso (G : SimpleGraph V) : lexPow G 0 ≃g (⊥ : SimpleGraph Unit) where
  toEquiv := {
    toFun := fun _ ↦ ()
    invFun := fun _ ↦ Fin.elim0
    left_inv := fun u ↦ funext fun i ↦ Fin.elim0 i
    right_inv := fun _ ↦ rfl
  }
  map_rel_iff' {u v} := by
    simp only [bot_adj, false_iff, lexPow_adj, not_exists]
    intro k
    exact Fin.elim0 k

/-- `lexPow G 1` is isomorphic to `G`. -/
def lexPowOneIso (G : SimpleGraph V) : lexPow G 1 ≃g G where
  toEquiv := Equiv.funUnique (Fin 1) V
  map_rel_iff' {u v} := by
    simp only [Equiv.funUnique_apply, lexPow_adj]
    constructor
    · intro h
      exact ⟨0, fun j hj ↦ absurd hj (by omega), h⟩
    · rintro ⟨k, _, hk⟩
      have hk0 : k = 0 := Subsingleton.elim k 0
      simpa [hk0] using hk

/-- Inductive splitting `G^{lex (m + 1)} ≃g G^{lex m} [G]` (`main.tex:427`). -/
def lexPowSuccIso (G : SimpleGraph V) (m : ℕ) :
    lexPow G (m + 1) ≃g lexProd (lexPow G m) G where
  toEquiv := (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ V)).symm.trans (Equiv.prodComm _ _)
  map_rel_iff' {u v} := by
    simp only [Equiv.trans_apply, Equiv.prodComm_apply, Fin.snocEquiv_symm_apply,
      Prod.swap_prod_mk, lexProd_adj, lexPow_adj]
    constructor
    · rintro (⟨k, hlt, hadj⟩ | ⟨hinit, hlast⟩)
      · refine ⟨k.castSucc, fun j hj ↦ ?_, hadj⟩
        have hjlt : j.val < m := lt_trans hj k.isLt
        exact hlt ⟨j.val, hjlt⟩ hj
      · refine ⟨Fin.last m, fun j hj ↦ ?_, hlast⟩
        have hjlt : j.val < m := hj
        exact congrFun hinit ⟨j.val, hjlt⟩
    · rintro ⟨k, hlt, hadj⟩
      by_cases hkm : k.val < m
      · refine Or.inl ⟨⟨k.val, hkm⟩, fun j hj ↦ ?_, hadj⟩
        exact hlt j.castSucc hj
      · have hk : k = Fin.last m := Fin.ext (by
          rw [Fin.val_last]
          have := k.isLt
          omega)
        subst hk
        refine Or.inr ⟨funext fun j ↦ hlt j.castSucc j.isLt, hadj⟩

/-- Evaluation of `lexPowSuccIso` on a tuple `x : Fin (m + 1) → V`. -/
theorem lexPowSuccIso_apply (G : SimpleGraph V) (m : ℕ) (x : Fin (m + 1) → V) :
    lexPowSuccIso G m x = (Fin.init x, x (Fin.last m)) := by
  rfl

/-- Congruence isomorphism `G ≃g H → lexPow G m ≃g lexPow H m`. -/
def lexPowCongr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (m : ℕ) :
    lexPow G m ≃g lexPow H m where
  toEquiv := Equiv.piCongrRight fun _ ↦ e.toEquiv
  map_rel_iff' {u v} := by
    change (∃ k : Fin m, (∀ j < k, e (u j) = e (v j)) ∧ H.Adj (e (u k)) (e (v k))) ↔
      ∃ k : Fin m, (∀ j < k, u j = v j) ∧ G.Adj (u k) (v k)
    simp only [RelIso.map_rel_iff, e.injective.eq_iff]

/-- **Fact (a) for `α` (`eq:chi_monotone`)**: monotonicity of the independence number under
graph embeddings (in particular, induced subgraphs): `α(H) ≤ α(G)`. -/
theorem indepNum_le_of_embedding [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (emb : H ↪g G) :
    H.indepNum ≤ G.indepNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨I, hI⟩ := H.exists_isNIndepSet_indepNum
  have himg : G.IsIndepSet ((I.map emb.toEmbedding : Finset V) : Set V) := by
    intro u hu v hv hne hadj
    simp only [Finset.mem_coe, Finset.mem_map] at hu hv
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    have hab : a ≠ b := fun h ↦ hne (congrArg emb h)
    exact hI.isIndepSet ha hb hab (emb.map_rel_iff.mp hadj)
  have hcard : (I.map emb.toEmbedding).card ≤ G.indepNum := himg.card_le_indepNum
  simpa [hI.card_eq] using hcard

/-- Multiplicativity of the independence number under lexicographic products
(`eq:lex_product_multi`): `α(G [H]) = α(G) * α(H)`. -/
theorem indepNum_lexProd [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (lexProd G H).indepNum = G.indepNum * H.indepNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (lexProd G H).exists_isNIndepSet_indepNum
    have hfst : G.IsIndepSet ((S.image Prod.fst : Finset V) : Set V) := by
      intro u hu v hv huv hadj
      simp only [coe_image, Set.mem_image, mem_coe] at hu hv
      obtain ⟨⟨u', w₁⟩, hp1, rfl⟩ := hu
      obtain ⟨⟨v', w₂⟩, hp2, rfl⟩ := hv
      exact hS.isIndepSet hp1 hp2 (fun heq ↦ huv (congrArg Prod.fst heq)) (Or.inl hadj)
    have hfib (u : V) :
        H.IsIndepSet (((S.filter (fun p ↦ p.1 = u)).image Prod.snd : Finset W) : Set W) := by
      intro w₁ hw₁ w₂ hw₂ hne hadj
      simp only [coe_image, coe_filter, Set.mem_image, Set.mem_ofPred_eq] at hw₁ hw₂
      obtain ⟨⟨u₁, w₁'⟩, ⟨hp1, hu1⟩, rfl⟩ := hw₁
      obtain ⟨⟨u₂, w₂'⟩, ⟨hp2, hu2⟩, rfl⟩ := hw₂
      subst hu1
      subst hu2
      exact hS.isIndepSet hp1 hp2 (fun heq ↦ hne (congrArg Prod.snd heq)) (Or.inr ⟨rfl, hadj⟩)
    have hcard_eq : S.card = ∑ u ∈ S.image Prod.fst, (S.filter (fun p ↦ p.1 = u)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S.image Prod.fst)]
      intro p hp
      exact Finset.mem_image_of_mem _ hp
    have hfib_card (u : V) :
        (S.filter (fun p ↦ p.1 = u)).card ≤ H.indepNum := by
      have hinj : Set.InjOn Prod.snd (S.filter (fun p ↦ p.1 = u) : Set (V × W)) := by
        intro p hp q hq hEq
        simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
        exact Prod.ext (hp.2.trans hq.2.symm) hEq
      rw [← Finset.card_image_of_injOn hinj]
      exact (hfib u).card_le_indepNum
    calc (lexProd G H).indepNum
        = S.card := hS.card_eq.symm
      _ = ∑ u ∈ S.image Prod.fst, (S.filter (fun p ↦ p.1 = u)).card := hcard_eq
      _ ≤ ∑ _u ∈ S.image Prod.fst, H.indepNum :=
          Finset.sum_le_sum fun u _ ↦ hfib_card u
      _ = (S.image Prod.fst).card * H.indepNum := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ G.indepNum * H.indepNum := Nat.mul_le_mul_right _ hfst.card_le_indepNum
  · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨J, hJ⟩ := H.exists_isNIndepSet_indepNum
    have hind : (lexProd G H).IsIndepSet ((I ×ˢ J : Finset (V × W)) : Set (V × W)) := by
      rintro ⟨u₁, w₁⟩ h₁ ⟨u₂, w₂⟩ h₂ hne hadj
      simp only [coe_product, Set.mem_prod, mem_coe] at h₁ h₂
      rcases hadj with hG | ⟨hu, hH⟩
      · exact hI.isIndepSet h₁.1 h₂.1 hG.ne hG
      · exact hJ.isIndepSet h₁.2 h₂.2 (fun hw ↦ hne (Prod.ext hu hw)) hH
    calc G.indepNum * H.indepNum
        = I.card * J.card := by rw [hI.card_eq, hJ.card_eq]
      _ = (I ×ˢ J).card := (Finset.card_product I J).symm
      _ ≤ (lexProd G H).indepNum := hind.card_le_indepNum

/-- Multiplicativity of the independence number under `m`-fold lexicographic powers:
`α(G^{lex m}) = α(G)^m`. -/
theorem indepNum_lexPow [Finite V] (G : SimpleGraph V) (m : ℕ) :
    (lexPow G m).indepNum = G.indepNum ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, (lexPowZeroIso G).indepNum_eq]
    have h1 : 1 ≤ (⊥ : SimpleGraph Unit).indepNum := SimpleGraph.one_le_indepNum
    have h2 : (⊥ : SimpleGraph Unit).indepNum ≤ Nat.card Unit := SimpleGraph.indepNum_le_natCard
    simp only [Nat.card_unique] at h2
    omega
  | succ m ih =>
    rw [pow_succ, (lexPowSuccIso G m).indepNum_eq, indepNum_lexProd, ih]

end LexProduct

/-! ### 2. Fractional Colorings and Fractional Chromatic Number -/

section FractionalColoring

variable {V W : Type*}

/-- Total weight received by vertex `v` under a weighting `w : Finset V → ℝ`. -/
noncomputable def vertexWeight [Fintype V] (w : Finset V → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ I : Finset V, if v ∈ I then w I else 0

/-- Evaluation of `vertexWeight` with any `DecidableEq V` instance. -/
theorem vertexWeight_eq_sum [Fintype V] [DecidableEq V] (w : Finset V → ℝ) (v : V) :
    vertexWeight w v = ∑ I : Finset V, if v ∈ I then w I else 0 := by
  unfold vertexWeight
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  by_cases hv : v ∈ I <;> simp [hv]

/-- A **fractional coloring** of a finite simple graph `G` (Eq. (5) of `arXiv:2608.20113`):
a nonnegative weighting `w : Finset V → ℝ` supported on independent sets of `G` such that every
vertex `v : V` receives total weight at least `1`. -/
def IsFractionalColoring [Fintype V] (G : SimpleGraph V) (w : Finset V → ℝ) : Prop :=
  (∀ I : Finset V, 0 ≤ w I) ∧
  (∀ I : Finset V, w I ≠ 0 → G.IsIndepSet (I : Set V)) ∧
  (∀ v : V, 1 ≤ vertexWeight w v)

/-- The **fractional chromatic number** `χ_f(G)` of a finite simple graph `G`
(Eq. (5) of `arXiv:2608.20113`), defined as the infimum (shown below to be attained as a minimum)
of `∑ I, w I` over all fractional colorings `w` of `G`. -/
noncomputable def fractionalChromaticNumber [Fintype V] (G : SimpleGraph V) : ℝ :=
  sInf {t : ℝ | ∃ w : Finset V → ℝ, IsFractionalColoring G w ∧ ∑ I : Finset V, w I = t}

/-- Every finite graph admits a trivial fractional coloring assigning weight `1` to each singleton
vertex set, with total weight `|V|`. -/
theorem exists_isFractionalColoring_card [Fintype V] (G : SimpleGraph V) :
    ∃ w : Finset V → ℝ, IsFractionalColoring G w ∧ ∑ I : Finset V, w I = Fintype.card V := by
  classical
  let w : Finset V → ℝ := fun I ↦ if I.card = 1 then 1 else 0
  refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro I
    dsimp only [w]
    split_ifs <;> norm_num
  · intro I hI
    dsimp only [w] at hI
    split_ifs at hI with hcard
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
      intro x hx y hy hne
      simp only [coe_singleton, Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hne
    · exact absurd rfl hI
  · intro v
    rw [vertexWeight_eq_sum]
    have hv : (1 : ℝ) = if v ∈ ({v} : Finset V) then w {v} else 0 := by
      simp [w]
    rw [hv]
    exact Finset.single_le_sum (f := fun I : Finset V ↦ if v ∈ I then w I else 0)
      (fun I _ ↦ by dsimp only [w]; split_ifs <;> norm_num) (Finset.mem_univ {v})
  · have hfilt : ∑ I : Finset V, w I =
        ((Finset.univ.filter (fun I : Finset V ↦ I.card = 1)).card : ℝ) := by
      simp [w]
    rw [hfilt]
    congr 1
    refine Finset.card_bij (fun I hI ↦ (Finset.card_eq_one.mp (Finset.mem_filter.mp hI).2).choose)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro I₁ h₁ I₂ h₂ hEq
      have e₁ := (Finset.card_eq_one.mp (Finset.mem_filter.mp h₁).2).choose_spec
      have e₂ := (Finset.card_eq_one.mp (Finset.mem_filter.mp h₂).2).choose_spec
      rw [e₁, e₂, hEq]
    · intro v _
      refine ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton v⟩, ?_⟩
      have hv := (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec
      exact Finset.singleton_injective hv.symm

private lemma fractionalChromaticNumber_bddBelow [Fintype V] (G : SimpleGraph V) :
    BddBelow {t : ℝ | ∃ w : Finset V → ℝ, IsFractionalColoring G w ∧ ∑ I : Finset V, w I = t} :=
  ⟨0, fun _ ⟨_, hw, ht⟩ ↦ ht ▸ Finset.sum_nonneg fun I _ ↦ hw.1 I⟩

private lemma fractionalChromaticNumber_nonempty [Fintype V] (G : SimpleGraph V) :
    {t : ℝ | ∃ w : Finset V → ℝ, IsFractionalColoring G w ∧ ∑ I : Finset V, w I = t}.Nonempty :=
  let ⟨w, hw, hsum⟩ := exists_isFractionalColoring_card G
  ⟨Fintype.card V, w, hw, hsum⟩

/-- Any fractional coloring gives an upper bound on `fractionalChromaticNumber G`. -/
theorem fractionalChromaticNumber_le_of_isFractionalColoring [Fintype V] {G : SimpleGraph V}
    {w : Finset V → ℝ} (hw : IsFractionalColoring G w) :
    fractionalChromaticNumber G ≤ ∑ I : Finset V, w I :=
  csInf_le (fractionalChromaticNumber_bddBelow G) ⟨w, hw, rfl⟩

/-- A lower bound holding for every fractional coloring holds for `fractionalChromaticNumber G`. -/
theorem le_fractionalChromaticNumber [Fintype V] {G : SimpleGraph V} {c : ℝ}
    (hc : ∀ w : Finset V → ℝ, IsFractionalColoring G w → c ≤ ∑ I : Finset V, w I) :
    c ≤ fractionalChromaticNumber G :=
  le_csInf (fractionalChromaticNumber_nonempty G) fun _ ⟨w, hw, ht⟩ ↦ ht ▸ hc w hw

/-- `fractionalChromaticNumber G` is always nonnegative. -/
theorem fractionalChromaticNumber_nonneg [Fintype V] (G : SimpleGraph V) :
    0 ≤ fractionalChromaticNumber G :=
  le_fractionalChromaticNumber fun _ hw ↦ Finset.sum_nonneg fun I _ ↦ hw.1 I

/-- `fractionalChromaticNumber G ≤ |V|`. -/
theorem fractionalChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    fractionalChromaticNumber G ≤ Fintype.card V :=
  let ⟨_, hw, hsum⟩ := exists_isFractionalColoring_card G
  hsum ▸ fractionalChromaticNumber_le_of_isFractionalColoring hw

/-- For an empty graph, `fractionalChromaticNumber G = 0`. -/
theorem fractionalChromaticNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    fractionalChromaticNumber G = 0 :=
  le_antisymm (by simpa [Fintype.card_eq_zero] using fractionalChromaticNumber_le_card G)
    (fractionalChromaticNumber_nonneg G)

/-- For a nonempty graph, `1 ≤ fractionalChromaticNumber G`. -/
theorem one_le_fractionalChromaticNumber [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ fractionalChromaticNumber G := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  refine le_fractionalChromaticNumber fun w hw ↦ ?_
  have hv := hw.2.2 v
  rw [vertexWeight_eq_sum] at hv
  calc (1 : ℝ) ≤ ∑ I : Finset V, if v ∈ I then w I else 0 := hv
    _ ≤ ∑ I : Finset V, w I := Finset.sum_le_sum fun I _ ↦ by
        split_ifs
        · exact le_rfl
        · exact hw.1 I

/-- For a single-vertex graph, `fractionalChromaticNumber G = 1`. -/
theorem fractionalChromaticNumber_of_unique [Fintype V] [Unique V] (G : SimpleGraph V) :
    fractionalChromaticNumber G = 1 :=
  le_antisymm (by simpa [Fintype.card_unique] using fractionalChromaticNumber_le_card G)
    (one_le_fractionalChromaticNumber G)

/-- The infimum defining `fractionalChromaticNumber G` is attained by a minimizing fractional
coloring (`eq:chif-def` minimum). -/
theorem exists_isFractionalColoring_eq_fractionalChromaticNumber [Fintype V] (G : SimpleGraph V) :
    ∃ w : Finset V → ℝ, IsFractionalColoring G w ∧
      ∑ I : Finset V, w I = fractionalChromaticNumber G := by
  classical
  let K : Set (Finset V → ℝ) :=
    Set.pi Set.univ (fun _ : Finset V ↦ Set.Icc (0 : ℝ) (Fintype.card V : ℝ))
  let F : Set (Finset V → ℝ) := {w ∈ K | IsFractionalColoring G w}
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hF_closed : IsClosed F := by
    have hF_eq : F = K ∩ (⋂ I : Finset V, {w | 0 ≤ w I}) ∩
        (⋂ (I : Finset V) (_ : ¬ G.IsIndepSet (I : Set V)), {w | w I = 0}) ∩
        (⋂ v : V, {w | 1 ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V ↦ v ∈ I), w I}) := by
      ext w
      simp only [F, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, IsFractionalColoring,
        vertexWeight_eq_sum, Finset.sum_filter]
      constructor
      · rintro ⟨hwK, h1, h2, h3⟩
        exact ⟨⟨⟨hwK, h1⟩, fun I hnot ↦ by_contra fun hne ↦ hnot (h2 I hne)⟩, h3⟩
      · rintro ⟨⟨⟨hwK, h1⟩, h2⟩, h3⟩
        exact ⟨hwK, h1, fun I hne ↦ by_contra fun hnot ↦ hne (h2 I hnot), h3⟩
    rw [hF_eq]
    refine (((hK_compact.isClosed.inter ?_).inter ?_).inter ?_)
    · exact isClosed_iInter fun I ↦ isClosed_le continuous_const (continuous_apply I)
    · exact isClosed_iInter fun I ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply I) continuous_const
    · exact isClosed_iInter fun v ↦ isClosed_le continuous_const (by fun_prop)
  have hF_compact : IsCompact F := hK_compact.of_isClosed_subset hF_closed fun _ hw ↦ hw.1
  have hF_nonempty : F.Nonempty := by
    obtain ⟨w₀, hw₀, hsum₀⟩ := exists_isFractionalColoring_card G
    refine ⟨w₀, fun I _ ↦ ⟨hw₀.1 I, ?_⟩, hw₀⟩
    calc w₀ I ≤ ∑ J : Finset V, w₀ J :=
          Finset.single_le_sum (fun J _ ↦ hw₀.1 J) (Finset.mem_univ I)
      _ = Fintype.card V := hsum₀
  have hcont : Continuous (fun w : Finset V → ℝ ↦ ∑ I : Finset V, w I) := by fun_prop
  obtain ⟨w_min, hw_min_mem, hw_min_le⟩ :=
    hF_compact.exists_isMinOn hF_nonempty hcont.continuousOn
  refine ⟨w_min, hw_min_mem.2, le_antisymm ?_
    (fractionalChromaticNumber_le_of_isFractionalColoring hw_min_mem.2)⟩
  refine le_fractionalChromaticNumber fun w hw ↦ ?_
  by_cases hle : ∑ I : Finset V, w I ≤ Fintype.card V
  · have hw_mem : w ∈ F := by
      refine ⟨fun I _ ↦ ⟨hw.1 I, ?_⟩, hw⟩
      exact (Finset.single_le_sum (fun J _ ↦ hw.1 J) (Finset.mem_univ I)).trans hle
    exact hw_min_le hw_mem
  · push Not at hle
    obtain ⟨w₀, hw₀, hsum₀⟩ := exists_isFractionalColoring_card G
    have hw₀_mem : w₀ ∈ F := by
      refine ⟨fun I _ ↦ ⟨hw₀.1 I, ?_⟩, hw₀⟩
      exact (Finset.single_le_sum (fun J _ ↦ hw₀.1 J) (Finset.mem_univ I)).trans_eq hsum₀
    exact (hw_min_le hw₀_mem).trans (hsum₀.trans_le hle.le)

/-- **Fact (a) (`eq:chi_monotone`)**: monotonicity of the fractional chromatic number under graph
embeddings (in particular, induced subgraphs). -/
theorem fractionalChromaticNumber_le_of_embedding [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : H ↪g G) :
    fractionalChromaticNumber H ≤ fractionalChromaticNumber G := by
  classical
  refine le_fractionalChromaticNumber fun w hw ↦ ?_
  let pull (I : Finset V) : Finset W := Finset.univ.filter fun u ↦ f u ∈ I
  let w' : Finset W → ℝ := fun J ↦ ∑ I : Finset V, if pull I = J then w I else 0
  have hw' : IsFractionalColoring H w' := by
    refine ⟨?_, ?_, ?_⟩
    · intro J
      exact Finset.sum_nonneg fun I _ ↦ by split_ifs <;> [exact hw.1 I; exact le_rfl]
    · intro J hJ
      have hex : ∃ I : Finset V, pull I = J ∧ w I ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hJ
        exact Finset.sum_eq_zero fun I _ ↦ by
          split_ifs with hEq
          · exact hall I hEq
          · rfl
      obtain ⟨I, rfl, hI⟩ := hex
      have hI_ind := hw.2.1 I hI
      intro u hu v hv hne hadj
      simp only [pull, coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hu hv
      exact hI_ind hu hv (f.injective.ne hne) (f.map_adj_iff.mpr hadj)
    · intro u
      rw [vertexWeight_eq_sum]
      have hsum_eq :
          (∑ J : Finset W, if u ∈ J then w' J else 0) =
            ∑ I : Finset V, if f u ∈ I then w I else 0 := by
        have hstep :
            (∑ J : Finset W, if u ∈ J then w' J else 0) =
              ∑ J : Finset W, ∑ I : Finset V,
                if u ∈ J ∧ pull I = J then w I else 0 := by
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          by_cases hu : u ∈ J
          · simp [hu, w']
          · simp [hu]
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [Finset.sum_eq_single (pull I)]
        · have hmem : u ∈ pull I ↔ f u ∈ I := by simp [pull]
          simp [hmem]
        · intro J _ hJne
          have : ¬ (u ∈ J ∧ pull I = J) := fun h ↦ hJne h.2.symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_eq, ← vertexWeight_eq_sum]
      exact hw.2.2 (f u)
  have htot : ∑ J : Finset W, w' J = ∑ I : Finset V, w I := by
    dsimp only [w']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.sum_eq_single (pull I)]
    · simp
    · intro J _ hJne
      simp [Ne.symm hJne]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact (fractionalChromaticNumber_le_of_isFractionalColoring hw').trans_eq htot

/-- Graph isomorphism invariance of `fractionalChromaticNumber`. -/
theorem fractionalChromaticNumber_eq_of_iso [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    fractionalChromaticNumber G = fractionalChromaticNumber H :=
  le_antisymm (fractionalChromaticNumber_le_of_embedding e.toEmbedding)
    (fractionalChromaticNumber_le_of_embedding e.symm.toEmbedding)

/-- **Fact (b) (`eq:lex_product_multi`)**: multiplicativity of the fractional chromatic number
under lexicographic graph products: `χ_f(G [H]) = χ_f(G) * χ_f(H)`. -/
theorem fractionalChromaticNumber_lexProd [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    fractionalChromaticNumber (lexProd G H) =
      fractionalChromaticNumber G * fractionalChromaticNumber H := by
  classical
  by_cases hV : IsEmpty V
  · have : IsEmpty (V × W) := isEmpty_prod.mpr (Or.inl hV)
    rw [fractionalChromaticNumber_of_isEmpty, fractionalChromaticNumber_of_isEmpty, zero_mul]
  by_cases hW : IsEmpty W
  · have : IsEmpty (V × W) := isEmpty_prod.mpr (Or.inr hW)
    rw [fractionalChromaticNumber_of_isEmpty (lexProd G H),
      fractionalChromaticNumber_of_isEmpty H, mul_zero]
  rw [not_isEmpty_iff] at hV hW
  apply le_antisymm
  · obtain ⟨wG, hwG, hsumG⟩ := exists_isFractionalColoring_eq_fractionalChromaticNumber G
    obtain ⟨wH, hwH, hsumH⟩ := exists_isFractionalColoring_eq_fractionalChromaticNumber H
    let w : Finset (V × W) → ℝ := fun S ↦
      ∑ I : Finset V, ∑ J : Finset W, if I ×ˢ J = S then wG I * wH J else 0
    have hw : IsFractionalColoring (lexProd G H) w := by
      refine ⟨?_, ?_, ?_⟩
      · intro S
        exact Finset.sum_nonneg fun I _ ↦ Finset.sum_nonneg fun J _ ↦ by
          split_ifs
          · exact mul_nonneg (hwG.1 I) (hwH.1 J)
          · exact le_rfl
      · intro S hS
        have hex : ∃ I : Finset V, ∃ J : Finset W, I ×ˢ J = S ∧ wG I ≠ 0 ∧ wH J ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hS
          refine Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun J _ ↦ ?_
          split_ifs with hEq
          · by_cases hI0 : wG I = 0
            · simp [hI0]
            · simp [hall I J hEq hI0]
          · rfl
        obtain ⟨I, J, rfl, hI0, hJ0⟩ := hex
        have hI_ind := hwG.2.1 I hI0
        have hJ_ind := hwH.2.1 J hJ0
        rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hne hadj
        simp only [coe_product, Set.mem_prod, mem_coe] at h₁ h₂
        rcases hadj with hG | ⟨hu, hH⟩
        · exact hI_ind h₁.1 h₂.1 hG.ne hG
        · exact hJ_ind h₁.2 h₂.2 (fun hv ↦ hne (Prod.ext hu hv)) hH
      · rintro ⟨u, v⟩
        rw [vertexWeight_eq_sum]
        have hsum_uv :
            (∑ S : Finset (V × W), if (u, v) ∈ S then w S else 0) =
              (∑ I : Finset V, if u ∈ I then wG I else 0) *
                (∑ J : Finset W, if v ∈ J then wH J else 0) := by
          have h1 :
              (∑ S : Finset (V × W), if (u, v) ∈ S then w S else 0) =
                ∑ S : Finset (V × W), ∑ I : Finset V, ∑ J : Finset W,
                  if (u, v) ∈ S ∧ I ×ˢ J = S then wG I * wH J else 0 := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            by_cases huv : (u, v) ∈ S
            · simp [huv, w]
            · simp [huv]
          rw [h1, Finset.sum_comm]
          have h2 :
              (∑ I : Finset V, ∑ S : Finset (V × W), ∑ J : Finset W,
                if (u, v) ∈ S ∧ I ×ˢ J = S then wG I * wH J else 0) =
                ∑ I : Finset V, ∑ J : Finset W,
                  if (u, v) ∈ I ×ˢ J then wG I * wH J else 0 := by
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun J _ ↦ ?_
            rw [Finset.sum_eq_single (I ×ˢ J)]
            · simp
            · intro S _ hSne
              have : ¬ ((u, v) ∈ S ∧ I ×ˢ J = S) := fun h ↦ hSne h.2.symm
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h2, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
          simp only [Finset.mem_product]
          by_cases hu : u ∈ I <;> by_cases hv : v ∈ J <;> simp [hu, hv]
        rw [hsum_uv, ← vertexWeight_eq_sum, ← vertexWeight_eq_sum]
        have hG1 := hwG.2.2 u
        have hH1 := hwH.2.2 v
        nlinarith
    have htot : ∑ S : Finset (V × W), w S =
        fractionalChromaticNumber G * fractionalChromaticNumber H := by
      rw [← hsumG, ← hsumH, Finset.sum_mul_sum]
      dsimp only [w]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [Finset.sum_eq_single (I ×ˢ J)]
      · simp
      · intro S _ hSne
        simp [Ne.symm hSne]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (fractionalChromaticNumber_le_of_isFractionalColoring hw).trans_eq htot
  · have hH_pos : 0 < fractionalChromaticNumber H :=
      lt_of_lt_of_le zero_lt_one (one_le_fractionalChromaticNumber H)
    refine le_fractionalChromaticNumber fun w hw ↦ ?_
    have hfiber_ge (u : V) :
        fractionalChromaticNumber H ≤
          ∑ S : Finset (V × W), if u ∈ S.image Prod.fst then w S else 0 := by
      let fib (S : Finset (V × W)) : Finset W := (S.filter fun p ↦ p.1 = u).image Prod.snd
      let wH : Finset W → ℝ := fun J ↦
        if J.Nonempty then ∑ S : Finset (V × W), if fib S = J then w S else 0 else 0
      have hwH : IsFractionalColoring H wH := by
        refine ⟨?_, ?_, ?_⟩
        · intro J
          dsimp only [wH]
          split_ifs
          · exact Finset.sum_nonneg fun S _ ↦ by split_ifs <;> [exact hw.1 S; exact le_rfl]
          · exact le_rfl
        · intro J hJ
          dsimp only [wH] at hJ
          split_ifs at hJ with hJne
          · have hex : ∃ S : Finset (V × W), fib S = J ∧ w S ≠ 0 := by
              by_contra hall
              push Not at hall
              apply hJ
              exact Finset.sum_eq_zero fun S _ ↦ by
                split_ifs with hEq
                · exact hall S hEq
                · rfl
            obtain ⟨S, rfl, hS0⟩ := hex
            have hS_ind := hw.2.1 S hS0
            intro v₁ hv₁ v₂ hv₂ hne hadj
            simp only [fib, coe_image, coe_filter, Set.mem_image, Set.mem_ofPred_eq] at hv₁ hv₂
            obtain ⟨⟨u₁, v₁'⟩, ⟨hp1, hu1⟩, rfl⟩ := hv₁
            obtain ⟨⟨u₂, v₂'⟩, ⟨hp2, hu2⟩, rfl⟩ := hv₂
            subst hu1
            subst hu2
            exact hS_ind hp1 hp2 (fun h ↦ hne (congrArg Prod.snd h)) (Or.inr ⟨rfl, hadj⟩)
          · exact absurd rfl hJ
        · intro v
          rw [vertexWeight_eq_sum]
          have hcov :
              (∑ J : Finset W, if v ∈ J then wH J else 0) =
                ∑ S : Finset (V × W), if (u, v) ∈ S then w S else 0 := by
            have h1 :
                (∑ J : Finset W, if v ∈ J then wH J else 0) =
                  ∑ J : Finset W, ∑ S : Finset (V × W),
                    if v ∈ J ∧ fib S = J then w S else 0 := by
              refine Finset.sum_congr rfl fun J _ ↦ ?_
              by_cases hv : v ∈ J
              · have hJne : J.Nonempty := ⟨v, hv⟩
                simp [hv, wH, hJne]
              · simp [hv]
            rw [h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [Finset.sum_eq_single (fib S)]
            · have hmem : v ∈ fib S ↔ (u, v) ∈ S := by
                simp only [fib, Finset.mem_image, Finset.mem_filter, Prod.exists]
                constructor
                · rintro ⟨u', v', ⟨hp, rfl⟩, rfl⟩
                  exact hp
                · intro hp
                  exact ⟨u, v, ⟨hp, rfl⟩, rfl⟩
              simp [hmem]
            · intro J _ hJne
              have : ¬ (v ∈ J ∧ fib S = J) := fun h ↦ hJne h.2.symm
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hcov, ← vertexWeight_eq_sum]
          exact hw.2.2 (u, v)
      have htotH :
          ∑ J : Finset W, wH J =
            ∑ S : Finset (V × W), if u ∈ S.image Prod.fst then w S else 0 := by
        have h1 :
            ∑ J : Finset W, wH J =
              ∑ J : Finset W, ∑ S : Finset (V × W),
                if J.Nonempty ∧ fib S = J then w S else 0 := by
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          by_cases hJne : J.Nonempty <;> simp [wH, hJne]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.sum_eq_single (fib S)]
        · have hne_iff : (fib S).Nonempty ↔ u ∈ S.image Prod.fst := by
            simp only [fib, Finset.image_nonempty, Finset.filter_nonempty_iff,
              Finset.mem_image, Prod.exists]
          simp [hne_iff]
        · intro J _ hJne
          have : ¬ (J.Nonempty ∧ fib S = J) := fun h ↦ hJne h.2.symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact (fractionalChromaticNumber_le_of_isFractionalColoring hwH).trans_eq htotH
    let c := (fractionalChromaticNumber H)⁻¹
    have hc_nonneg : 0 ≤ c := inv_nonneg.mpr hH_pos.le
    let wG : Finset V → ℝ := fun I ↦
      c * ∑ S : Finset (V × W), if S.image Prod.fst = I then w S else 0
    have hwG : IsFractionalColoring G wG := by
      refine ⟨?_, ?_, ?_⟩
      · intro I
        exact mul_nonneg hc_nonneg
          (Finset.sum_nonneg fun S _ ↦ by split_ifs <;> [exact hw.1 S; exact le_rfl])
      · intro I hI
        have hsum_ne : (∑ S : Finset (V × W), if S.image Prod.fst = I then w S else 0) ≠ 0 :=
          fun h ↦ hI (by simp [wG, h])
        have hex : ∃ S : Finset (V × W), S.image Prod.fst = I ∧ w S ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hsum_ne
          exact Finset.sum_eq_zero fun S _ ↦ by
            split_ifs with hEq
            · exact hall S hEq
            · rfl
        obtain ⟨S, rfl, hS0⟩ := hex
        have hS_ind := hw.2.1 S hS0
        intro u₁ hu₁ u₂ hu₂ hne hadj
        simp only [coe_image, Set.mem_image, mem_coe] at hu₁ hu₂
        obtain ⟨⟨u₁', v₁⟩, hp1, rfl⟩ := hu₁
        obtain ⟨⟨u₂', v₂⟩, hp2, rfl⟩ := hu₂
        exact hS_ind hp1 hp2 (fun h ↦ hne (congrArg Prod.fst h)) (Or.inl hadj)
      · intro u
        rw [vertexWeight_eq_sum]
        have hcov :
            (∑ I : Finset V, if u ∈ I then wG I else 0) =
              c * ∑ S : Finset (V × W), if u ∈ S.image Prod.fst then w S else 0 := by
          have h1 :
              (∑ I : Finset V, if u ∈ I then wG I else 0) =
                c * ∑ I : Finset V, ∑ S : Finset (V × W),
                  if u ∈ I ∧ S.image Prod.fst = I then w S else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            by_cases hu : u ∈ I
            · simp [hu, wG]
            · simp [hu]
          rw [h1, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [Finset.sum_eq_single (S.image Prod.fst)]
          · simp
          · intro I _ hIne
            have : ¬ (u ∈ I ∧ S.image Prod.fst = I) := fun h ↦ hIne h.2.symm
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hcov]
        have := mul_le_mul_of_nonneg_left (hfiber_ge u) hc_nonneg
        simpa [c, inv_mul_cancel₀ hH_pos.ne'] using this
    have htotG : ∑ I : Finset V, wG I = c * ∑ S : Finset (V × W), w S := by
      simp only [wG, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.sum_eq_single (S.image Prod.fst)]
      · simp
      · intro I _ hIne
        simp [Ne.symm hIne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hle := (fractionalChromaticNumber_le_of_isFractionalColoring hwG).trans_eq htotG
    have hmul := mul_le_mul_of_nonneg_right hle hH_pos.le
    calc fractionalChromaticNumber G * fractionalChromaticNumber H
        ≤ c * (∑ S : Finset (V × W), w S) * fractionalChromaticNumber H := hmul
      _ = (c * fractionalChromaticNumber H) * ∑ S : Finset (V × W), w S := by ring
      _ = ∑ S : Finset (V × W), w S := by rw [inv_mul_cancel₀ hH_pos.ne', one_mul]

/-- Multiplicativity of `fractionalChromaticNumber` under `m`-fold lexicographic powers:
`χ_f(G^{lex m}) = χ_f(G)^m`. -/
theorem fractionalChromaticNumber_lexPow [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    fractionalChromaticNumber (lexPow G m) = fractionalChromaticNumber G ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, fractionalChromaticNumber_eq_of_iso (lexPowZeroIso G),
      fractionalChromaticNumber_of_unique]
  | succ m ih =>
    rw [pow_succ, fractionalChromaticNumber_eq_of_iso (lexPowSuccIso G m),
      fractionalChromaticNumber_lexProd, ih]

/-- **Fact (c), lower bound (`eq:vertex-transitive-chif`)**: for every nonempty finite graph `G`,
`|V(G)| / α(G) ≤ χ_f(G)`. -/
theorem card_div_indepNum_le_fractionalChromaticNumber [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    (Fintype.card V : ℝ) / (G.indepNum : ℝ) ≤ fractionalChromaticNumber G := by
  classical
  have hα_pos : (0 : ℝ) < (G.indepNum : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one SimpleGraph.one_le_indepNum : 0 < G.indepNum)
  refine le_fractionalChromaticNumber fun w hw ↦ ?_
  rw [div_le_iff₀ hα_pos]
  calc (Fintype.card V : ℝ)
      = ∑ _v : V, (1 : ℝ) := by simp
    _ ≤ ∑ v : V, ∑ I : Finset V, if v ∈ I then w I else 0 :=
        Finset.sum_le_sum fun v _ ↦ by rw [← vertexWeight_eq_sum]; exact hw.2.2 v
    _ = ∑ I : Finset V, ∑ v : V, if v ∈ I then w I else 0 := Finset.sum_comm
    _ = ∑ I : Finset V, (I.card : ℝ) * w I := by
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 2
        refine congrArg Finset.card ?_
        ext v
        simp
    _ ≤ ∑ I : Finset V, (G.indepNum : ℝ) * w I := by
        refine Finset.sum_le_sum fun I _ ↦ ?_
        by_cases hI0 : w I = 0
        · simp [hI0]
        · have hind := hw.2.1 I hI0
          have hle : (I.card : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hind.card_le_indepNum
          exact mul_le_mul_of_nonneg_right hle (hw.1 I)
    _ = (G.indepNum : ℝ) * ∑ I : Finset V, w I := (Finset.mul_sum _ _ _).symm
    _ = (∑ I : Finset V, w I) * (G.indepNum : ℝ) := mul_comm _ _

/-- A simple graph `G` is **vertex-transitive** if its automorphism group acts transitively on
vertices. -/
def IsVertexTransitive (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ σ : G ≃g G, σ u = v

/-- Characterization of vertex transitivity. -/
theorem isVertexTransitive_iff (G : SimpleGraph V) :
    IsVertexTransitive G ↔ ∀ u v : V, ∃ σ : G ≃g G, σ u = v :=
  Iff.rfl

/-- **Fact (c), equality for vertex-transitive graphs (`eq:vertex-transitive-chif`)**:
if `G` is a nonempty finite vertex-transitive graph, then `χ_f(G) = |V(G)| / α(G)`. -/
theorem fractionalChromaticNumber_eq_card_div_indepNum_of_isVertexTransitive
    [Fintype V] [Nonempty V] {G : SimpleGraph V} (hvt : IsVertexTransitive G) :
    fractionalChromaticNumber G = (Fintype.card V : ℝ) / (G.indepNum : ℝ) := by
  classical
  have hAut_fin : Finite (G ≃g G) :=
    Finite.of_injective (fun σ : G ≃g G ↦ (σ : V → V))
      (fun σ τ h ↦ by ext x; exact congrFun h x)
  let _ : Fintype (G ≃g G) := Fintype.ofFinite (G ≃g G)
  apply le_antisymm _ (card_div_indepNum_le_fractionalChromaticNumber G)
  obtain ⟨I₀, hI₀⟩ := G.exists_isNIndepSet_indepNum
  have hα_pos : (0 : ℝ) < (G.indepNum : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one SimpleGraph.one_le_indepNum : 0 < G.indepNum)
  have hAut_pos : (0 : ℝ) < (Fintype.card (G ≃g G) : ℝ) := by
    have : Nonempty (G ≃g G) := ⟨RelIso.refl _⟩
    exact_mod_cast Fintype.card_pos (α := G ≃g G)
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  let act (σ : G ≃g G) : Finset V := I₀.map σ.toEquiv.toEmbedding
  let c : ℝ := (Fintype.card V : ℝ) / ((Fintype.card (G ≃g G) : ℝ) * (G.indepNum : ℝ))
  have hc_nonneg : 0 ≤ c := by positivity
  let w : Finset V → ℝ := fun J ↦
    c * ∑ σ : G ≃g G, if act σ = J then (1 : ℝ) else 0
  have hcount_const (u v : V) :
      (∑ σ : G ≃g G, if u ∈ act σ then (1 : ℝ) else 0) =
        ∑ σ : G ≃g G, if v ∈ act σ then (1 : ℝ) else 0 := by
    obtain ⟨τ, hτ⟩ := hvt u v
    let e : (G ≃g G) ≃ (G ≃g G) := {
      toFun := fun σ ↦ σ.trans τ
      invFun := fun σ ↦ σ.trans τ.symm
      left_inv := fun σ ↦ by ext x; simp
      right_inv := fun σ ↦ by ext x; simp
    }
    refine Fintype.sum_equiv e _ _ fun σ ↦ ?_
    have hmem : u ∈ act σ ↔ v ∈ act (e σ) := by
      simp only [act, e, Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, hτ⟩
      · rintro ⟨x, hx, hEq⟩
        exact ⟨x, hx, τ.injective (hEq.trans hτ.symm)⟩
    simp [hmem]
  have hcount_val (v : V) :
      (∑ σ : G ≃g G, if v ∈ act σ then (1 : ℝ) else 0) =
        (Fintype.card (G ≃g G) : ℝ) * (G.indepNum : ℝ) / (Fintype.card V : ℝ) := by
    have hsum_all :
        ∑ u : V, (∑ σ : G ≃g G, if u ∈ act σ then (1 : ℝ) else 0) =
          (Fintype.card (G ≃g G) : ℝ) * (G.indepNum : ℝ) := by
      rw [Finset.sum_comm]
      calc ∑ σ : G ≃g G, ∑ u : V, (if u ∈ act σ then (1 : ℝ) else 0)
          = ∑ σ : G ≃g G, ((act σ).card : ℝ) := by
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              congr 1
              refine congrArg Finset.card ?_
              ext u
              simp
        _ = ∑ _σ : G ≃g G, (G.indepNum : ℝ) := by
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              simp only [act, Finset.card_map, hI₀.card_eq]
        _ = (Fintype.card (G ≃g G) : ℝ) * (G.indepNum : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hconst_sum :
        ∑ u : V, (∑ σ : G ≃g G, if u ∈ act σ then (1 : ℝ) else 0) =
          (Fintype.card V : ℝ) * ∑ σ : G ≃g G, if v ∈ act σ then (1 : ℝ) else 0 := by
      calc ∑ u : V, (∑ σ : G ≃g G, if u ∈ act σ then (1 : ℝ) else 0)
          = ∑ _u : V, (∑ σ : G ≃g G, if v ∈ act σ then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun u _ ↦ hcount_const u v
        _ = (Fintype.card V : ℝ) * ∑ σ : G ≃g G, if v ∈ act σ then (1 : ℝ) else 0 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hconst_sum] at hsum_all
    exact (eq_div_iff_mul_eq hV_pos.ne').mpr (by linarith)
  have hw : IsFractionalColoring G w := by
    refine ⟨?_, ?_, ?_⟩
    · intro J
      exact mul_nonneg hc_nonneg
        (Finset.sum_nonneg fun σ _ ↦ by split_ifs <;> norm_num)
    · intro J hJ
      have hex : ∃ σ : G ≃g G, act σ = J := by
        by_contra hall
        push Not at hall
        apply hJ
        simp [w, hall]
      obtain ⟨σ, rfl⟩ := hex
      intro x hx y hy hne hadj
      simp only [act, coe_map, Set.mem_image, mem_coe, RelIso.coe_fn_toEquiv,
        Function.Embedding.coeFn_mk] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact hI₀.isIndepSet ha hb (fun h ↦ hne (congrArg σ h)) (σ.map_rel_iff.mp hadj)
    · intro v
      rw [vertexWeight_eq_sum]
      have hcov :
          (∑ J : Finset V, if v ∈ J then w J else 0) =
            c * ∑ σ : G ≃g G, if v ∈ act σ then (1 : ℝ) else 0 := by
        have h1 :
            (∑ J : Finset V, if v ∈ J then w J else 0) =
              c * ∑ J : Finset V, ∑ σ : G ≃g G,
                if v ∈ J ∧ act σ = J then (1 : ℝ) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          by_cases hv : v ∈ J
          · simp [hv, w]
          · simp [hv]
        rw [h1, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.sum_eq_single (act σ)]
        · simp
        · intro J _ hJne
          have : ¬ (v ∈ J ∧ act σ = J) := fun h ↦ hJne h.2.symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcov, hcount_val v]
      dsimp only [c]
      field_simp [hAut_pos.ne', hα_pos.ne', hV_pos.ne']
      exact le_rfl
  have htot : ∑ J : Finset V, w J = (Fintype.card V : ℝ) / (G.indepNum : ℝ) := by
    have hsum_one :
        ∑ J : Finset V, ∑ σ : G ≃g G, (if act σ = J then (1 : ℝ) else 0) =
          (Fintype.card (G ≃g G) : ℝ) := by
      rw [Finset.sum_comm]
      calc ∑ σ : G ≃g G, ∑ J : Finset V, (if act σ = J then (1 : ℝ) else 0)
          = ∑ _σ : G ≃g G, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              rw [Finset.sum_eq_single (act σ)]
              · simp
              · intro J _ hJne; simp [Ne.symm hJne]
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = (Fintype.card (G ≃g G) : ℝ) := by simp
    calc ∑ J : Finset V, w J
        = c * ∑ J : Finset V, ∑ σ : G ≃g G, (if act σ = J then (1 : ℝ) else 0) :=
            (Finset.mul_sum _ _ _).symm
      _ = c * (Fintype.card (G ≃g G) : ℝ) := by rw [hsum_one]
      _ = (Fintype.card V : ℝ) / (G.indepNum : ℝ) := by
            dsimp only [c]
            field_simp [hAut_pos.ne', hα_pos.ne']
  exact (fractionalChromaticNumber_le_of_isFractionalColoring hw).trans_eq htot

end FractionalColoring

end Papers.arxiv_2608_20113
