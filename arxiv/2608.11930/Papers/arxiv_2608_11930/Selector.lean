module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "Nonisomorphic Graphs Can
   Share an Arbitrarily Large Fraction of Their Vertex-Deleted Cards", arXiv:2608.11930,
   https://arxiv.org/abs/2608.11930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Sym.Card

/-!
# General Even-Permutation Selector Gadget (`arXiv:2608.11930`)

Formalizes the general parity-enforcing selector graph `S_r` for every even `r = 2k ≥ 4` from
Section 3 of Sergey Ivanov, *"Nonisomorphic Graphs Can Share an
Arbitrarily Large Fraction of Their Vertex-Deleted Cards"* (`arXiv:2608.11930`,
`Common_Card_Overlap_Fixed_r_v4.tex`).

## Main declarations

* `Papers.arxiv_2608_11930.evenPerms`, `Papers.arxiv_2608_11930.permMap`,
  `Papers.arxiv_2608_11930.PairVert`, `Papers.arxiv_2608_11930.permPair`:
  even permutation subgroup (`alternatingGroup`), left relabeling action on graphs, and unordered
  vertex pairs.
* `Papers.arxiv_2608_11930.seedOnSum`, `Papers.arxiv_2608_11930.seedGraph`,
  `Papers.arxiv_2608_11930.seedGraph_edge_card`, `Papers.arxiv_2608_11930.seedAut_even`,
  `Papers.arxiv_2608_11930.seedAut_card`:
  the seed graph `X_r` on `r = 2k` vertices consisting of a `k`-clique `A`, an independent set `D`
  of size `k`, and a matching between `A` and `D`, whose `k!` automorphisms are all even for
  `k ≥ 2`.
* `Papers.arxiv_2608_11930.orbitFamily`, `Papers.arxiv_2608_11930.card_orbitFamily`,
  `Papers.arxiv_2608_11930.permMap_mem_orbitFamily_iff`:
  the even-permutation orbit `F_r = {σ X_r : σ ∈ Even(r)}` of size `(2k)! / (2 * k!)`.
* `Papers.arxiv_2608_11930.SelectorVertex`, `Papers.arxiv_2608_11930.selectorGraph`,
  `Papers.arxiv_2608_11930.selectorGraph_connected`,
  `Papers.arxiv_2608_11930.selectorGraph_degree_port`,
  `Papers.arxiv_2608_11930.selectorGraph_degree_pair`,
  `Papers.arxiv_2608_11930.selectorGraph_degree_sel`,
  `Papers.arxiv_2608_11930.selector_portPerm_iff`:
  the three-layer selector `S_r`, its connectivity, exact layer degrees with strict degree
  separation `2k - 1 < 2 + λ < |F_r| - 1 + |E(X_r)|`, and the characterization that port
  permutations induced by automorphisms of `S_r` are precisely the even permutations.

## Source correspondence

* `\label{sec:general}`: `seedGraph`, `orbitFamily`, `card_orbitFamily`, `nonportCount`,
  `nonportCount_eq`, `selectorGraph`.
* `\label{lem:selector}`: `selector_portPerm_iff`, `extendSelectorIso`,
  `selectorIso_eq_extendSelectorIso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_11930

/-! ### Even Permutations, Graph Relabeling, and Unordered Vertex Pairs -/

section PermAndPairs

/-- The subgroup of even permutations of `V` (the alternating group). -/
abbrev evenPerms (V : Type*) [Fintype V] [DecidableEq V] : Subgroup (Equiv.Perm V) :=
  alternatingGroup V

/-- Membership in `evenPerms V` is equivalent to having permutation sign `1`. -/
@[grind =]
theorem mem_evenPerms {V : Type*} [Fintype V] [DecidableEq V] {σ : Equiv.Perm V} :
    σ ∈ evenPerms V ↔ Equiv.Perm.sign σ = 1 :=
  Equiv.Perm.mem_alternatingGroup

/-- On a nontrivial finite vertex type `V`, `2 * |evenPerms V| = |V|!`. -/
theorem two_mul_card_evenPerms (V : Type*) [Fintype V] [DecidableEq V] [Nontrivial V] :
    2 * Fintype.card (evenPerms V) = Nat.factorial (Fintype.card V) :=
  two_mul_card_alternatingGroup.trans Fintype.card_perm

/-- The order of `evenPerms V` on a nontrivial finite vertex type is `|V|! / 2`. -/
theorem card_evenPerms (V : Type*) [Fintype V] [DecidableEq V] [Nontrivial V] :
    Fintype.card (evenPerms V) = Nat.factorial (Fintype.card V) / 2 := by
  rw [card_alternatingGroup]

/-- Left relabeling of a simple graph `G` by a vertex permutation `σ`: vertices `σ u` and `σ v`
are adjacent in `permMap σ G` iff `u` and `v` are adjacent in `G`. -/
def permMap {V : Type*} (σ : Equiv.Perm V) (G : SimpleGraph V) : SimpleGraph V :=
  G.comap ⇑σ⁻¹

/-- Decidable adjacency instance for `permMap σ G`. -/
instance instDecidableRelPermMapAdj {V : Type*} (σ : Equiv.Perm V) (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (permMap σ G).Adj :=
  SimpleGraph.instDecidableComapAdj _ _

/-- Definitional unfolding lemma for `permMap`. -/
theorem permMap_def {V : Type*} (σ : Equiv.Perm V) (G : SimpleGraph V) :
    permMap σ G = G.comap ⇑σ⁻¹ := rfl

/-- Two vertices `u, v` are adjacent in `permMap σ G` iff `σ.symm u` and `σ.symm v` are adjacent
in `G`. -/
@[simp, grind =]
theorem permMap_adj {V : Type*} (σ : Equiv.Perm V) (G : SimpleGraph V) (u v : V) :
    (permMap σ G).Adj u v ↔ G.Adj (σ.symm u) (σ.symm v) :=
  Iff.rfl

/-- Applying `σ` preserves and reflects adjacency into `permMap σ G`. -/
theorem permMap_adj_apply {V : Type*} (σ : Equiv.Perm V) (G : SimpleGraph V) (u v : V) :
    (permMap σ G).Adj (σ u) (σ v) ↔ G.Adj u v := by
  simp

/-- `permMap σ G` agrees with pushing `G` forward along `σ.toEmbedding`. -/
theorem permMap_eq_map {V : Type*} (σ : Equiv.Perm V) (G : SimpleGraph V) :
    permMap σ G = G.map σ.toEmbedding :=
  SimpleGraph.comap_symm G σ

/-- Relabeling by the identity permutation leaves a graph unchanged. -/
@[simp]
theorem permMap_one {V : Type*} (G : SimpleGraph V) :
    permMap (1 : Equiv.Perm V) G = G := by
  ext u v
  simp [Equiv.Perm.one_def]

/-- `permMap` is a left action of `Equiv.Perm V` on `SimpleGraph V`. -/
@[simp]
theorem permMap_mul {V : Type*} (σ τ : Equiv.Perm V) (G : SimpleGraph V) :
    permMap (σ * τ) G = permMap σ (permMap τ G) := by
  ext u v
  simp [Equiv.Perm.mul_def]

/-- Canceling `σ` on the left by `σ⁻¹` under `permMap`. -/
@[simp]
theorem permMap_inv_cancel_left {V : Type*} (σ : Equiv.Perm V) (G : SimpleGraph V) :
    permMap σ⁻¹ (permMap σ G) = G := by
  rw [← permMap_mul, inv_mul_cancel, permMap_one]

/-- Canceling `σ⁻¹` on the left by `σ` under `permMap`. -/
@[simp]
theorem permMap_inv_cancel_right {V : Type*} (σ : Equiv.Perm V) (G : SimpleGraph V) :
    permMap σ (permMap σ⁻¹ G) = G := by
  rw [← permMap_mul, mul_inv_cancel, permMap_one]

/-- `permMap σ` is injective on `SimpleGraph V`. -/
theorem permMap_injective {V : Type*} (σ : Equiv.Perm V) :
    Function.Injective (permMap σ : SimpleGraph V → SimpleGraph V) := by
  intro G₁ G₂ h
  have := congrArg (permMap σ⁻¹) h
  simpa using this

/-- `permMap σ` acts injectively: `permMap σ G₁ = permMap σ G₂ ↔ G₁ = G₂`. -/
@[simp]
theorem permMap_eq_iff {V : Type*} (σ : Equiv.Perm V) (G₁ G₂ : SimpleGraph V) :
    permMap σ G₁ = permMap σ G₂ ↔ G₁ = G₂ :=
  (permMap_injective σ).eq_iff

/-- A permutation `σ` gives a graph isomorphism `G ≃g permMap σ G`. -/
def permMapIso {V : Type*} (σ : Equiv.Perm V) (G : SimpleGraph V) : G ≃g permMap σ G where
  toEquiv := σ
  map_rel_iff' := by simp

@[simp]
theorem permMapIso_apply {V : Type*} (σ : Equiv.Perm V) (G : SimpleGraph V) (v : V) :
    permMapIso σ G v = σ v := rfl

@[simp]
theorem permMapIso_symm_apply {V : Type*} (σ : Equiv.Perm V) (G : SimpleGraph V) (v : V) :
    (permMapIso σ G).symm v = σ.symm v := rfl

/-- Membership in `(permMap σ G).edgeSet` via `Sym2.map σ.symm`. -/
theorem mem_edgeSet_permMap {V : Type*} (σ : Equiv.Perm V) (G : SimpleGraph V) (e : Sym2 V) :
    e ∈ (permMap σ G).edgeSet ↔ e.map σ.symm ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | _ u v => simp [SimpleGraph.mem_edgeSet]

/-- Pushing an unordered pair forward by `σ` preserves and reflects membership in the edge set
under `permMap σ`. -/
@[simp]
theorem mem_edgeSet_permMap_map {V : Type*} (σ : Equiv.Perm V) (G : SimpleGraph V) (e : Sym2 V) :
    e.map σ ∈ (permMap σ G).edgeSet ↔ e ∈ G.edgeSet := by
  rw [mem_edgeSet_permMap, Sym2.map_map]
  simp

/-- A permutation `σ` stabilizes `G` under `permMap` iff `σ` is an automorphism of `G`. -/
theorem permMap_eq_self_iff {V : Type*} (σ : Equiv.Perm V) (G : SimpleGraph V) :
    permMap σ G = G ↔ ∀ u v : V, G.Adj (σ u) (σ v) ↔ G.Adj u v := by
  constructor
  · intro h u v
    calc G.Adj (σ u) (σ v) ↔ (permMap σ G).Adj (σ u) (σ v) := by rw [h]
      _ ↔ G.Adj u v := permMap_adj_apply σ G u v
  · intro h
    ext u v
    simpa [permMap_adj] using (h (σ.symm u) (σ.symm v)).symm

/-- Every graph automorphism `φ : G ≃g G` has underlying permutation stabilizing `G`. -/
theorem permMap_toEquiv_iso {V : Type*} {G : SimpleGraph V} (φ : G ≃g G) :
    permMap φ.toEquiv G = G :=
  (permMap_eq_self_iff φ.toEquiv G).mpr fun _ _ ↦ φ.map_rel_iff

/-- A permutation stabilizing `G` induces a graph automorphism `G ≃g G`. -/
def isoOfPermMapEq {V : Type*} {σ : Equiv.Perm V} {G : SimpleGraph V} (h : permMap σ G = G) :
    G ≃g G where
  toEquiv := σ
  map_rel_iff' := fun {_ _} ↦ (permMap_eq_self_iff σ G).mp h _ _

/-- Equivalence between `G ≃g G` and the stabilizer `{σ : Equiv.Perm V // permMap σ G = G}`. -/
def isoEquivPermMapStabilizer {V : Type*} (G : SimpleGraph V) :
    (G ≃g G) ≃ {σ : Equiv.Perm V // permMap σ G = G} where
  toFun φ := ⟨φ.toEquiv, permMap_toEquiv_iso φ⟩
  invFun σ := isoOfPermMapEq σ.2
  left_inv _ := by ext v; rfl
  right_inv _ := by ext v; rfl

/-- Unordered pairs of distinct vertices in `Fin r`. -/
abbrev PairVert (r : ℕ) : Type :=
  {q : Sym2 (Fin r) // ¬ q.IsDiag}

/-- Construct a `PairVert r` from two distinct vertices `i ≠ j`. -/
def pairMk {r : ℕ} {i j : Fin r} (hij : i ≠ j) : PairVert r :=
  ⟨s(i, j), by simpa using hij⟩

@[simp, grind =]
theorem pairMk_val {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    (pairMk hij).1 = s(i, j) := rfl

/-- Constructing an unordered pair is symmetric in the two endpoints. -/
theorem pairMk_comm {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    pairMk hij = pairMk hij.symm :=
  Subtype.ext Sym2.eq_swap

/-- The number of unordered distinct vertex pairs on `Fin r` is `r.choose 2`. -/
theorem card_pairVert (r : ℕ) : Fintype.card (PairVert r) = r.choose 2 := by
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin]

/-- Induced permutation action of `Equiv.Perm (Fin r)` on `PairVert r`. -/
def permPair {r : ℕ} (σ : Equiv.Perm (Fin r)) : Equiv.Perm (PairVert r) where
  toFun q := ⟨q.1.map σ, (Sym2.isDiag_map σ.injective).not.mpr q.2⟩
  invFun q := ⟨q.1.map σ.symm, (Sym2.isDiag_map σ.symm.injective).not.mpr q.2⟩
  left_inv q := by ext1; simp [Sym2.map_map]
  right_inv q := by ext1; simp [Sym2.map_map]

@[simp, grind =]
theorem permPair_apply_val {r : ℕ} (σ : Equiv.Perm (Fin r)) (q : PairVert r) :
    (permPair σ q).1 = q.1.map σ := rfl

@[simp]
theorem permPair_symm {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    (permPair σ).symm = permPair σ.symm := rfl

@[simp]
theorem permPair_inv_apply {r : ℕ} (σ : Equiv.Perm (Fin r)) (q : PairVert r) :
    permPair σ.symm (permPair σ q) = q :=
  (permPair σ).left_inv q

@[simp]
theorem permPair_apply_inv {r : ℕ} (σ : Equiv.Perm (Fin r)) (q : PairVert r) :
    permPair σ (permPair σ.symm q) = q :=
  (permPair σ).right_inv q

@[simp]
theorem permPair_pairMk {r : ℕ} (σ : Equiv.Perm (Fin r)) {i j : Fin r} (hij : i ≠ j) :
    permPair σ (pairMk hij) = pairMk (σ.injective.ne hij) := rfl

theorem mem_permPair_iff {r : ℕ} (σ : Equiv.Perm (Fin r)) (q : PairVert r) (i : Fin r) :
    σ i ∈ (permPair σ q).1 ↔ i ∈ q.1 := by
  simp only [permPair_apply_val, Sym2.mem_map]
  exact ⟨fun ⟨a, ha, haσ⟩ ↦ σ.injective haσ ▸ ha, fun hi ↦ ⟨i, hi, rfl⟩⟩

@[simp]
theorem permPair_one {r : ℕ} : permPair (1 : Equiv.Perm (Fin r)) = 1 := by
  ext q; simp [permPair]

@[simp]
theorem permPair_mul {r : ℕ} (σ τ : Equiv.Perm (Fin r)) :
    permPair (σ * τ) = permPair σ * permPair τ := by
  ext q; simp [permPair, Sym2.map_map, Equiv.Perm.mul_apply]

/-- A permuted pair lies in `(permMap σ F).edgeSet` iff `q` lies in `F.edgeSet`. -/
theorem mem_edgeSet_permMap_pairVert {r : ℕ} (σ : Equiv.Perm (Fin r))
    (F : SimpleGraph (Fin r)) (q : PairVert r) :
    (permPair σ q).1 ∈ (permMap σ F).edgeSet ↔ q.1 ∈ F.edgeSet := by
  simp [permPair_apply_val]

/-- Incidence with a port permutation `τ` uniquely determines the map on `PairVert r`. -/
theorem eq_permPair_of_mem_iff {r : ℕ} (τ : Equiv.Perm (Fin r))
    (ψ : PairVert r → PairVert r)
    (hinc : ∀ (i : Fin r) (q : PairVert r), i ∈ q.1 ↔ τ i ∈ (ψ q).1) :
    ∀ q : PairVert r, ψ q = permPair τ q := by
  intro q
  let a : Fin r := q.1.out.1
  let b : Fin r := q.1.out.2
  have hq : q.1 = s(a, b) := (Sym2.mk_fst_out_snd_out q.1).symm
  have hab : a ≠ b := by
    intro h
    apply q.2
    rw [hq, h]
    exact Sym2.diag_isDiag b
  have ha : τ a ∈ (ψ q).1 := (hinc a q).mp (by rw [hq]; simp)
  have hb : τ b ∈ (ψ q).1 := (hinc b q).mp (by rw [hq]; simp)
  have hval : (ψ q).1 = s(τ a, τ b) :=
    (Sym2.mem_and_mem_iff (τ.injective.ne hab)).mp ⟨ha, hb⟩
  exact Subtype.ext (by rw [hval, permPair_apply_val, hq, Sym2.map_mk])

/-- A simple graph on `Fin r` is uniquely determined by which `PairVert r` lie in `edgeSet`. -/
theorem simpleGraph_eq_of_pairVert_edgeSet_iff {r : ℕ} {G₁ G₂ : SimpleGraph (Fin r)}
    (h : ∀ q : PairVert r, q.1 ∈ G₁.edgeSet ↔ q.1 ∈ G₂.edgeSet) : G₁ = G₂ := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · exact h (pairMk huv)

end PermAndPairs

/-! ### The Seed Graph `X_r` for `r = 2 * k` -/

section SeedGraph

/-- The canonical split equivalence `Fin k ⊕ Fin k ≃ Fin (2 * k)`. -/
def splitSumFin (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
  finSumFinEquiv.trans (finCongr (two_mul k).symm)

/-- The seed graph `X_{2k}` modeled on `Fin k ⊕ Fin k`: `Sum.inl` (`A`) is a clique of size `k`,
`Sum.inr` (`D`) is an independent set of size `k`, and the cross edges are the matching pairs
`Sum.inl i ~ Sum.inr i`. -/
def seedOnSum (k : ℕ) : SimpleGraph (Fin k ⊕ Fin k) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl i, Sum.inr j => i = j
    | Sum.inr i, Sum.inl j => i = j
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with i | i <;> rcases v with j | j <;> simp_all [eq_comm]⟩
  loopless := ⟨fun u h ↦ by rcases u with i | i <;> simp at h⟩

/-- Decidable adjacency instance for `seedOnSum k`. -/
instance instDecidableRelSeedOnSumAdj (k : ℕ) : DecidableRel (seedOnSum k).Adj
  | Sum.inl i, Sum.inl j => decidable_of_iff (i ≠ j) Iff.rfl
  | Sum.inl i, Sum.inr j => decidable_of_iff (i = j) Iff.rfl
  | Sum.inr i, Sum.inl j => decidable_of_iff (i = j) Iff.rfl
  | Sum.inr _, Sum.inr _ => decidable_of_iff False Iff.rfl

@[simp, grind =]
theorem seedOnSum_adj_inl_inl (k : ℕ) (i j : Fin k) :
    (seedOnSum k).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := Iff.rfl

@[simp, grind =]
theorem seedOnSum_adj_inl_inr (k : ℕ) (i j : Fin k) :
    (seedOnSum k).Adj (Sum.inl i) (Sum.inr j) ↔ i = j := Iff.rfl

@[simp, grind =]
theorem seedOnSum_adj_inr_inl (k : ℕ) (i j : Fin k) :
    (seedOnSum k).Adj (Sum.inr i) (Sum.inl j) ↔ i = j := Iff.rfl

@[simp, grind =]
theorem seedOnSum_adj_inr_inr (k : ℕ) (i j : Fin k) :
    (seedOnSum k).Adj (Sum.inr i) (Sum.inr j) ↔ False := Iff.rfl

/-- Every vertex `Sum.inr i` in `D` has unique neighbor `Sum.inl i`, hence degree `1`. -/
theorem seedOnSum_degree_inr (k : ℕ) (i : Fin k) :
    (seedOnSum k).degree (Sum.inr i) = 1 := by
  have hnb : (seedOnSum k).neighborFinset (Sum.inr i) = {Sum.inl i} := by
    ext v; rcases v with j | j <;> simp [eq_comm]
  rw [SimpleGraph.degree, hnb, Finset.card_singleton]

/-- Every vertex `Sum.inl i` in `A` is adjacent to all `Sum.inl j` (`j ≠ i`) and to `Sum.inr i`,
hence has degree `k`. -/
theorem seedOnSum_degree_inl (k : ℕ) (i : Fin k) :
    (seedOnSum k).degree (Sum.inl i) = k := by
  let e : Fin k ≃ (seedOnSum k).neighborSet (Sum.inl i) :=
    { toFun := fun j ↦
        if hj : j = i then ⟨Sum.inr i, by simp⟩
        else ⟨Sum.inl j, by simp [Ne.symm hj]⟩
      invFun := fun v ↦
        match v.1 with
        | Sum.inl j => j
        | Sum.inr _ => i
      left_inv := fun j ↦ by by_cases hj : j = i <;> simp [hj]
      right_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with j | j
        · have hj : j ≠ i := fun h ↦ hv (by simp [h])
          simp [hj]
        · have hj : i = j := hv; subst hj; simp }
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_congr e, Fintype.card_fin]

/-- Any permutation `π : Equiv.Perm (Fin k)` induces an automorphism of `seedOnSum k` acting
diagonally on `A` and `D`. -/
def seedOnSumAut (k : ℕ) (π : Equiv.Perm (Fin k)) : seedOnSum k ≃g seedOnSum k where
  toEquiv := Equiv.sumCongr π π
  map_rel_iff' := by
    intro u v
    rcases u with i | i <;> rcases v with j | j <;> simp [π.injective.eq_iff]

@[simp]
theorem seedOnSumAut_toEquiv (k : ℕ) (π : Equiv.Perm (Fin k)) :
    (seedOnSumAut k π).toEquiv = Equiv.sumCongr π π := rfl

private lemma seedOnSum_aut_preserves_parts {k : ℕ} (hk : 2 ≤ k)
    (φ : seedOnSum k ≃g seedOnSum k) :
    (∀ i : Fin k, ∃ j : Fin k, φ (Sum.inl i) = Sum.inl j) ∧
      (∀ i : Fin k, ∃ j : Fin k, φ (Sum.inr i) = Sum.inr j) := by
  constructor
  · intro i
    rcases h : φ (Sum.inl i) with j | j
    · exact ⟨j, rfl⟩
    · have hdeg := φ.degree_eq (Sum.inl i)
      rw [h, seedOnSum_degree_inr, seedOnSum_degree_inl] at hdeg; omega
  · intro i
    rcases h : φ (Sum.inr i) with j | j
    · have hdeg := φ.degree_eq (Sum.inr i)
      rw [h, seedOnSum_degree_inl, seedOnSum_degree_inr] at hdeg; omega
    · exact ⟨j, rfl⟩

/-- For `k ≥ 2`, every automorphism of `seedOnSum k` is of the form `seedOnSumAut k π`. -/
theorem seedOnSum_aut_eq_sumCongr {k : ℕ} (hk : 2 ≤ k) (φ : seedOnSum k ≃g seedOnSum k) :
    ∃ π : Equiv.Perm (Fin k), φ = seedOnSumAut k π := by
  obtain ⟨hinl, hinr⟩ := seedOnSum_aut_preserves_parts hk φ
  obtain ⟨hinv_inl, _⟩ := seedOnSum_aut_preserves_parts hk φ.symm
  let πFun : Fin k → Fin k := fun i ↦
    match φ (Sum.inl i) with | Sum.inl j => j | Sum.inr _ => i
  let πInv : Fin k → Fin k := fun j ↦
    match φ.symm (Sum.inl j) with | Sum.inl i => i | Sum.inr _ => j
  have hπFun : ∀ i, φ (Sum.inl i) = Sum.inl (πFun i) := fun i ↦ by
    obtain ⟨j, hj⟩ := hinl i; simp [πFun, hj]
  have hπInv : ∀ j, φ.symm (Sum.inl j) = Sum.inl (πInv j) := fun j ↦ by
    obtain ⟨i, hi⟩ := hinv_inl j; simp [πInv, hi]
  let π : Equiv.Perm (Fin k) :=
    { toFun := πFun
      invFun := πInv
      left_inv := fun i ↦ by
        have h := congrArg φ.symm (hπFun i)
        rw [φ.symm_apply_apply, hπInv] at h
        exact Sum.inl.inj h.symm
      right_inv := fun j ↦ by
        have h := congrArg φ (hπInv j)
        rw [φ.apply_symm_apply, hπFun] at h
        exact Sum.inl.inj h.symm }
  refine ⟨π, RelIso.ext fun u ↦ ?_⟩
  rcases u with i | i
  · exact hπFun i
  · obtain ⟨j, hj⟩ := hinr i
    have hadj' : (seedOnSum k).Adj (φ (Sum.inl i)) (φ (Sum.inr i)) :=
      φ.map_rel_iff.mpr (by simp)
    rw [hπFun i, hj, seedOnSum_adj_inl_inr] at hadj'
    rw [hj, ← hadj']; rfl

/-- Equivalence between `Equiv.Perm (Fin k)` and `seedOnSum k ≃g seedOnSum k` for `k ≥ 2`. -/
noncomputable def seedOnSumAutEquiv {k : ℕ} (hk : 2 ≤ k) :
    Equiv.Perm (Fin k) ≃ (seedOnSum k ≃g seedOnSum k) where
  toFun := seedOnSumAut k
  invFun φ := Classical.choose (seedOnSum_aut_eq_sumCongr hk φ)
  left_inv π := by
    have hspec := Classical.choose_spec (seedOnSum_aut_eq_sumCongr hk (seedOnSumAut k π))
    refine Equiv.ext fun i ↦ ?_
    have hi : Sum.inl (π i) = Sum.inl ((Classical.choose (seedOnSum_aut_eq_sumCongr hk
        (seedOnSumAut k π))) i) := DFunLike.congr_fun hspec (Sum.inl i)
    exact Sum.inl.inj hi.symm
  right_inv φ := (Classical.choose_spec (seedOnSum_aut_eq_sumCongr hk φ)).symm

/-- The canonical seed graph `X_{2k}` on `Fin (2 * k)`. -/
def seedGraph (k : ℕ) : SimpleGraph (Fin (2 * k)) :=
  (seedOnSum k).comap (splitSumFin k).symm

/-- Decidable adjacency instance for `seedGraph k`. -/
instance instDecidableRelSeedGraphAdj (k : ℕ) : DecidableRel (seedGraph k).Adj :=
  SimpleGraph.instDecidableComapAdj _ _

/-- Isomorphism `seedOnSum k ≃g seedGraph k`. -/
def seedOnSumIso (k : ℕ) : seedOnSum k ≃g seedGraph k :=
  (SimpleGraph.Iso.comap (splitSumFin k).symm (seedOnSum k)).symm

@[simp]
theorem seedOnSumIso_apply (k : ℕ) (u : Fin k ⊕ Fin k) :
    seedOnSumIso k u = splitSumFin k u := rfl

@[simp]
theorem seedOnSumIso_symm_apply (k : ℕ) (v : Fin (2 * k)) :
    (seedOnSumIso k).symm v = (splitSumFin k).symm v := rfl

/-- For `k ≥ 2`, every automorphism of `seedGraph k` is an even permutation of `Fin (2 * k)`. -/
theorem seedAut_even {k : ℕ} (hk : 2 ≤ k) (φ : seedGraph k ≃g seedGraph k) :
    Equiv.Perm.sign φ.toEquiv = 1 := by
  let ψ : seedOnSum k ≃g seedOnSum k :=
    (seedOnSumIso k).trans (φ.trans (seedOnSumIso k).symm)
  obtain ⟨π, hπ⟩ := seedOnSum_aut_eq_sumCongr hk ψ
  have hconj : φ.toEquiv = ((splitSumFin k).symm.trans ψ.toEquiv).trans (splitSumFin k) := by
    ext v; simp [ψ]
  rw [hconj, Equiv.Perm.sign_symm_trans_trans, hπ, seedOnSumAut_toEquiv,
    Equiv.Perm.sign_sumCongr, Int.units_mul_self]

/-- Equivalence between `Equiv.Perm (Fin k)` and `seedGraph k ≃g seedGraph k` for `k ≥ 2`. -/
noncomputable def seedAutEquiv {k : ℕ} (hk : 2 ≤ k) :
    Equiv.Perm (Fin k) ≃ (seedGraph k ≃g seedGraph k) where
  toFun π := (seedOnSumIso k).symm.trans ((seedOnSumAut k π).trans (seedOnSumIso k))
  invFun φ := (seedOnSumAutEquiv hk).symm ((seedOnSumIso k).trans (φ.trans (seedOnSumIso k).symm))
  left_inv π := by
    dsimp only
    have h1 : (seedOnSumIso k).trans
        (((seedOnSumIso k).symm.trans ((seedOnSumAut k π).trans (seedOnSumIso k))).trans
          (seedOnSumIso k).symm) = seedOnSumAut k π := by ext u; simp
    rw [h1]
    exact (seedOnSumAutEquiv hk).left_inv π
  right_inv φ := by
    dsimp only
    have h1 := (seedOnSumAutEquiv hk).right_inv
      ((seedOnSumIso k).trans (φ.trans (seedOnSumIso k).symm))
    refine RelIso.ext fun v ↦ ?_
    change (seedOnSumIso k)
      ((seedOnSumAut k ((seedOnSumAutEquiv hk).symm
        ((seedOnSumIso k).trans (φ.trans (seedOnSumIso k).symm))))
        ((seedOnSumIso k).symm v)) = φ v
    have h2 : seedOnSumAut k ((seedOnSumAutEquiv hk).symm
        ((seedOnSumIso k).trans (φ.trans (seedOnSumIso k).symm))) =
        (seedOnSumIso k).trans (φ.trans (seedOnSumIso k).symm) := h1
    rw [h2]
    simp

/-- For `k ≥ 2`, `seedGraph k` has exactly `Nat.factorial k` automorphisms. -/
theorem seedAut_card {k : ℕ} (hk : 2 ≤ k) :
    Nat.card (seedGraph k ≃g seedGraph k) = Nat.factorial k := by
  rw [← Nat.card_congr (seedAutEquiv hk), Nat.card_perm, Nat.card_fin]

/-- Twice the edge count of `seedGraph k` equals `k * (k + 1)`. -/
theorem two_mul_seedGraph_edge_card (k : ℕ) :
    2 * (seedGraph k).edgeFinset.card = k * (k + 1) := by
  have hiso : (seedGraph k).edgeFinset.card = (seedOnSum k).edgeFinset.card :=
    SimpleGraph.Iso.card_edgeFinset_eq (seedOnSumIso k).symm
  rw [hiso, ← SimpleGraph.sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type]
  simp_rw [seedOnSum_degree_inl, seedOnSum_degree_inr, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- The seed graph `X_{2k}` has `k * (k + 1) / 2` edges. -/
theorem seedGraph_edge_card (k : ℕ) :
    (seedGraph k).edgeFinset.card = k * (k + 1) / 2 :=
  Nat.eq_div_of_mul_eq_right two_ne_zero (two_mul_seedGraph_edge_card k)

/-- For `k ≥ 2`, `seedGraph k` has at least `3` edges. -/
theorem three_le_seedGraph_edge_card {k : ℕ} (hk : 2 ≤ k) :
    3 ≤ (seedGraph k).edgeFinset.card := by
  have h2 := two_mul_seedGraph_edge_card k
  have hk2 : 6 ≤ k * (k + 1) := Nat.mul_le_mul hk (Nat.succ_le_succ hk)
  omega

end SeedGraph

/-! ### The Even-Permutation Orbit Family `F_r` -/

section OrbitFamily

/-- The orbit `F_r = {permMap σ (seedGraph k) : σ ∈ evenPerms (Fin (2 * k))}` as a `Finset`. -/
noncomputable def orbitFamily (k : ℕ) : Finset (SimpleGraph (Fin (2 * k))) := by
  classical
  exact (Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) ↦ Equiv.Perm.sign σ = 1)).image
    (fun σ ↦ permMap σ (seedGraph k))

/-- Membership characterization for `orbitFamily k`. -/
@[simp, grind =]
theorem mem_orbitFamily {k : ℕ} {F : SimpleGraph (Fin (2 * k))} :
    F ∈ orbitFamily k ↔
      ∃ σ : Equiv.Perm (Fin (2 * k)), Equiv.Perm.sign σ = 1 ∧ permMap σ (seedGraph k) = F := by
  classical
  simp [orbitFamily]

/-- The seed graph `X_{2k}` belongs to `orbitFamily k`. -/
theorem seedGraph_mem_orbitFamily (k : ℕ) : seedGraph k ∈ orbitFamily k :=
  mem_orbitFamily.mpr ⟨1, Equiv.Perm.sign_one, permMap_one _⟩

/-- Every graph in `orbitFamily k` is isomorphic to `seedGraph k`. -/
theorem orbitFamily_iso_seedGraph {k : ℕ} {F : SimpleGraph (Fin (2 * k))}
    (hF : F ∈ orbitFamily k) : Nonempty (seedGraph k ≃g F) := by
  obtain ⟨σ, _, rfl⟩ := mem_orbitFamily.mp hF
  exact ⟨permMapIso σ (seedGraph k)⟩

/-- Every graph in `orbitFamily k` has the same number of edges as `seedGraph k`. -/
theorem card_edgeFinset_mem_orbitFamily {k : ℕ} {F : SimpleGraph (Fin (2 * k))}
    [Fintype F.edgeSet] (hF : F ∈ orbitFamily k) :
    F.edgeFinset.card = (seedGraph k).edgeFinset.card := by
  obtain ⟨φ⟩ := orbitFamily_iso_seedGraph hF
  exact (SimpleGraph.Iso.card_edgeFinset_eq φ).symm

/-- Every even permutation preserves `orbitFamily k`. -/
theorem permMap_mem_orbitFamily_of_even {k : ℕ} {τ : Equiv.Perm (Fin (2 * k))}
    (hτ : Equiv.Perm.sign τ = 1) {F : SimpleGraph (Fin (2 * k))} (hF : F ∈ orbitFamily k) :
    permMap τ F ∈ orbitFamily k := by
  obtain ⟨σ, hσ, rfl⟩ := mem_orbitFamily.mp hF
  exact mem_orbitFamily.mpr ⟨τ * σ, by simp [hτ, hσ], permMap_mul τ σ (seedGraph k)⟩

/-- For `k ≥ 2`, a permutation `τ` preserves `orbitFamily k` iff `τ` is even. -/
theorem permMap_mem_orbitFamily_iff {k : ℕ} (hk : 2 ≤ k) (τ : Equiv.Perm (Fin (2 * k))) :
    (∀ F ∈ orbitFamily k, permMap τ F ∈ orbitFamily k) ↔ Equiv.Perm.sign τ = 1 := by
  constructor
  · intro hpres
    obtain ⟨α, hα, hEq⟩ := mem_orbitFamily.mp (hpres (seedGraph k) (seedGraph_mem_orbitFamily k))
    have hstab : permMap (α⁻¹ * τ) (seedGraph k) = seedGraph k := by
      rw [permMap_mul, ← hEq, permMap_inv_cancel_left]
    have hsign : Equiv.Perm.sign (α⁻¹ * τ) = 1 := seedAut_even hk (isoOfPermMapEq hstab)
    simpa [hα] using hsign
  · intro hτ F hF
    exact permMap_mem_orbitFamily_of_even hτ hF

/-- Exact product formula `(orbitFamily k).card * (2 * Nat.factorial k) = Nat.factorial (2 * k)`
for `k ≥ 2`. -/
theorem card_orbitFamily_mul {k : ℕ} (hk : 2 ≤ k) :
    (orbitFamily k).card * (2 * Nat.factorial k) = Nat.factorial (2 * k) := by
  classical
  let f : evenPerms (Fin (2 * k)) → SimpleGraph (Fin (2 * k)) :=
    fun σ ↦ permMap σ.1 (seedGraph k)
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (evenPerms (Fin (2 * k)))), f σ ∈ orbitFamily k :=
    fun σ _ ↦ mem_orbitFamily.mpr ⟨σ.1, mem_evenPerms.mp σ.2, rfl⟩
  let stab : Type := {σ : evenPerms (Fin (2 * k)) // permMap σ.1 (seedGraph k) = seedGraph k}
  have hstab_card : Fintype.card stab = Nat.factorial k := by
    have e : stab ≃ Equiv.Perm (Fin k) :=
      { toFun := fun ⟨σ, hσ⟩ ↦ (seedAutEquiv hk).symm (isoOfPermMapEq hσ)
        invFun := fun π ↦
          ⟨⟨((seedAutEquiv hk) π).toEquiv, mem_evenPerms.mpr (seedAut_even hk _)⟩,
            permMap_toEquiv_iso ((seedAutEquiv hk) π)⟩
        left_inv := fun ⟨σ, hσ⟩ ↦ by
          have h := (seedAutEquiv hk).apply_symm_apply (isoOfPermMapEq hσ)
          apply Subtype.ext
          apply Subtype.ext
          refine Equiv.ext fun v ↦ ?_
          exact DFunLike.congr_fun h v
        right_inv := fun π ↦ by
          dsimp only
          have hiso :
              isoOfPermMapEq (permMap_toEquiv_iso ((seedAutEquiv hk) π)) =
                (seedAutEquiv hk) π := by
            ext v
            rfl
          rw [hiso]
          exact (seedAutEquiv hk).left_inv π }
    rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
  have hfib : ∀ F ∈ orbitFamily k,
      ({σ ∈ (Finset.univ : Finset (evenPerms (Fin (2 * k)))) | f σ = F} : Finset _).card =
        Nat.factorial k := by
    intro F hF
    obtain ⟨α, hα, rfl⟩ := mem_orbitFamily.mp hF
    let αe : evenPerms (Fin (2 * k)) := ⟨α, mem_evenPerms.mpr hα⟩
    rw [← hstab_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨αe⁻¹ * σ, ?_⟩
        invFun := fun ⟨τ, hτ⟩ ↦ ⟨αe * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (by simp) }
    · have hf : permMap σ.1 (seedGraph k) = permMap α (seedGraph k) :=
        (Finset.mem_filter.mp hσ).2
      change permMap (α⁻¹ * σ.1) (seedGraph k) = seedGraph k
      rw [permMap_mul, hf, permMap_inv_cancel_left]
    · change permMap (α * τ.1) (seedGraph k) = permMap α (seedGraph k)
      rw [permMap_mul, hτ]
  have hsum : Fintype.card (evenPerms (Fin (2 * k))) = (orbitFamily k).card * Nat.factorial k := by
    calc Fintype.card (evenPerms (Fin (2 * k)))
        = (Finset.univ : Finset (evenPerms (Fin (2 * k)))).card := (Finset.card_univ).symm
      _ = ∑ F ∈ orbitFamily k,
            ({σ ∈ (Finset.univ : Finset (evenPerms (Fin (2 * k)))) | f σ = F}).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ = ∑ _F ∈ orbitFamily k, Nat.factorial k := Finset.sum_congr rfl hfib
      _ = (orbitFamily k).card * Nat.factorial k := by simp [Finset.sum_const, smul_eq_mul]
  have : Nontrivial (Fin (2 * k)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hEven := two_mul_card_evenPerms (Fin (2 * k))
  rw [Fintype.card_fin, hsum] at hEven
  calc (orbitFamily k).card * (2 * Nat.factorial k)
      = 2 * ((orbitFamily k).card * Nat.factorial k) := by ring
    _ = Nat.factorial (2 * k) := hEven

/-- `2 * Nat.factorial k` divides `Nat.factorial (2 * k)` for `k ≥ 2`. -/
theorem two_mul_factorial_dvd_factorial_two_mul {k : ℕ} (hk : 2 ≤ k) :
    2 * Nat.factorial k ∣ Nat.factorial (2 * k) :=
  ⟨(orbitFamily k).card, by rw [← card_orbitFamily_mul hk, mul_comm]⟩

/-- The cardinality of `orbitFamily k` is `(2k)! / (2 * k!)` for `k ≥ 2`. -/
theorem card_orbitFamily {k : ℕ} (hk : 2 ≤ k) :
    (orbitFamily k).card = Nat.factorial (2 * k) / (2 * Nat.factorial k) := by
  have hpos : 0 < 2 * Nat.factorial k := Nat.mul_pos two_pos (Nat.factorial_pos k)
  exact Nat.eq_div_of_mul_eq_left hpos.ne' (card_orbitFamily_mul hk)

/-- Explicit cardinality `|F_4| = 6` when `k = 2`. -/
theorem card_orbitFamily_two : (orbitFamily 2).card = 6 := by
  have h := card_orbitFamily_mul (k := 2) le_rfl
  norm_num [Nat.factorial] at h
  omega

end OrbitFamily

/-! ### Pair-Vertex Incidence Multiplicity `λ` in `F_r` -/

section PairMultiplicity

/-- Number of graphs `F ∈ orbitFamily k` containing the unordered pair `q` as an edge. -/
noncomputable def pairFreq (k : ℕ) (q : PairVert (2 * k)) : ℕ := by
  classical
  exact ((orbitFamily k).filter (fun F ↦ q.1 ∈ F.edgeSet)).card

/-- For `k ≥ 2`, `evenPerms (Fin (2 * k))` acts transitively on `PairVert (2 * k)`. -/
theorem exists_evenPerm_pairPair {k : ℕ} (hk : 2 ≤ k) (q₁ q₂ : PairVert (2 * k)) :
    ∃ σ : Equiv.Perm (Fin (2 * k)), Equiv.Perm.sign σ = 1 ∧ permPair σ q₁ = q₂ := by
  classical
  let a : Fin (2 * k) := q₁.1.out.1
  let b : Fin (2 * k) := q₁.1.out.2
  have hq₁ : q₁.1 = s(a, b) := (Sym2.mk_fst_out_snd_out q₁.1).symm
  have hab : a ≠ b := by
    intro h; apply q₁.2; rw [hq₁, h]; exact Sym2.diag_isDiag b
  let c : Fin (2 * k) := q₂.1.out.1
  let d : Fin (2 * k) := q₂.1.out.2
  have hq₂ : q₂.1 = s(c, d) := (Sym2.mk_fst_out_snd_out q₂.1).symm
  have hcd : c ≠ d := by
    intro h; apply q₂.2; rw [hq₂, h]; exact Sym2.diag_isDiag d
  let b' : Fin (2 * k) := Equiv.swap a c b
  have hb'c : b' ≠ c := by
    intro h
    have ha : Equiv.swap a c a = c := Equiv.swap_apply_left a c
    exact hab ((Equiv.swap a c).injective (ha.trans h.symm))
  let π : Equiv.Perm (Fin (2 * k)) := Equiv.swap b' d * Equiv.swap a c
  have hπa : π a = c := by
    simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hb'c.symm hcd
  have hπb : π b = d := by
    simp only [π, Equiv.Perm.mul_apply]
    change Equiv.swap b' d b' = d
    exact Equiv.swap_apply_left b' d
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hsign | hsign
  · refine ⟨π, hsign, Subtype.ext ?_⟩
    rw [permPair_apply_val, hq₁, Sym2.map_mk, hπa, hπb, hq₂]
  · let S : Finset (Fin (2 * k)) := Finset.univ \ ({c, d} : Finset (Fin (2 * k)))
    have hS : 1 < S.card := by
      have hcd_le : ({c, d} : Finset (Fin (2 * k))).card ≤ 2 := Finset.card_le_two
      have huniv : 4 ≤ (Finset.univ : Finset (Fin (2 * k))).card := by
        rw [Finset.card_univ, Fintype.card_fin]; omega
      have hcard : (Finset.univ : Finset (Fin (2 * k))).card ≤
          S.card + ({c, d} : Finset (Fin (2 * k))).card := by
        calc (Finset.univ : Finset (Fin (2 * k))).card
            = (S ∪ ({c, d} : Finset (Fin (2 * k)))).card := by
              simp [S, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
          _ ≤ S.card + ({c, d} : Finset (Fin (2 * k))).card := Finset.card_union_le _ _
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hS
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, not_or, true_and] at hx hy
    let σ : Equiv.Perm (Fin (2 * k)) := Equiv.swap x y * π
    refine ⟨σ, ?_, Subtype.ext ?_⟩
    · rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, hsign]; decide
    · have hσa : σ a = c := by
        simp [σ, hπa, Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.1) (Ne.symm hy.1)]
      have hσb : σ b = d := by
        simp [σ, hπb, Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.2) (Ne.symm hy.2)]
      rw [permPair_apply_val, hq₁, Sym2.map_mk, hσa, hσb, hq₂]

/-- For `k ≥ 2`, `pairFreq k q` is independent of the pair vertex `q`. -/
theorem pairFreq_eq {k : ℕ} (hk : 2 ≤ k) (q₁ q₂ : PairVert (2 * k)) :
    pairFreq k q₁ = pairFreq k q₂ := by
  classical
  obtain ⟨σ, hσ, hq⟩ := exists_evenPerm_pairPair hk q₁ q₂
  refine Finset.card_bij (fun F _ ↦ permMap σ F) ?_ ?_ ?_
  · intro F hF
    rw [Finset.mem_filter] at hF ⊢
    refine ⟨permMap_mem_orbitFamily_of_even hσ hF.1, ?_⟩
    rw [← hq]
    exact (mem_edgeSet_permMap_pairVert σ F q₁).mpr hF.2
  · intro F₁ _ F₂ _ h
    exact permMap_injective σ h
  · intro F' hF'
    rw [Finset.mem_filter] at hF'
    refine ⟨permMap σ⁻¹ F', Finset.mem_filter.mpr ⟨?_, ?_⟩, permMap_inv_cancel_right σ F'⟩
    · exact permMap_mem_orbitFamily_of_even (by simp [hσ]) hF'.1
    · have hmem := (mem_edgeSet_permMap_pairVert σ (permMap σ⁻¹ F') q₁).symm
      rw [permMap_inv_cancel_right, hq] at hmem
      exact hmem.mpr hF'.2

/-- A canonical pair vertex in `PairVert (2 * k)` when `2 ≤ k`. -/
def basePair (k : ℕ) (hk : 2 ≤ k) : PairVert (2 * k) :=
  pairMk (show (⟨0, by omega⟩ : Fin (2 * k)) ≠ ⟨1, by omega⟩ from by simp [Fin.ext_iff])

/-- Common number `λ` of graphs in `orbitFamily k` containing a given pair vertex as an edge. -/
noncomputable def pairMultiplicity (k : ℕ) : ℕ :=
  if hk : 2 ≤ k then pairFreq k (basePair k hk) else 0

/-- For `k ≥ 2`, every pair vertex `q` occurs in `pairMultiplicity k` graphs of `orbitFamily k`.
-/
theorem pairFreq_eq_pairMultiplicity {k : ℕ} (hk : 2 ≤ k) (q : PairVert (2 * k)) :
    pairFreq k q = pairMultiplicity k := by
  simp only [pairMultiplicity, hk, ↓reduceDIte]
  exact pairFreq_eq hk q (basePair k hk)

/-- For `k ≥ 2`, every pair vertex occurs in at least one graph of `orbitFamily k`. -/
theorem pairMultiplicity_pos {k : ℕ} (hk : 2 ≤ k) : 0 < pairMultiplicity k := by
  classical
  let a : Fin (2 * k) := splitSumFin k (Sum.inl ⟨0, by omega⟩)
  let d : Fin (2 * k) := splitSumFin k (Sum.inr ⟨0, by omega⟩)
  have had : (seedGraph k).Adj a d := by simp [seedGraph, a, d]
  let q₀ : PairVert (2 * k) := pairMk had.ne
  have hpos : 0 < pairFreq k q₀ := by
    rw [pairFreq, Finset.card_pos]
    exact ⟨seedGraph k, Finset.mem_filter.mpr ⟨seedGraph_mem_orbitFamily k, had⟩⟩
  rwa [pairFreq_eq_pairMultiplicity hk q₀] at hpos

/-- Double-counting identity `(2 * k).choose 2 * pairMultiplicity k = |F_r| * |E(X_r)|`. -/
theorem choose_two_mul_pairMultiplicity {k : ℕ} (hk : 2 ≤ k) :
    (2 * k).choose 2 * pairMultiplicity k =
      (orbitFamily k).card * (seedGraph k).edgeFinset.card := by
  classical
  have hsum_q :
      ∑ q : PairVert (2 * k), pairFreq k q = (2 * k).choose 2 * pairMultiplicity k := by
    calc ∑ q : PairVert (2 * k), pairFreq k q
        = ∑ _q : PairVert (2 * k), pairMultiplicity k :=
          Finset.sum_congr rfl fun q _ ↦ pairFreq_eq_pairMultiplicity hk q
      _ = Fintype.card (PairVert (2 * k)) * pairMultiplicity k := by
          simp [Finset.sum_const, smul_eq_mul]
      _ = (2 * k).choose 2 * pairMultiplicity k := by rw [card_pairVert]
  have hsum_swap :
      ∑ q : PairVert (2 * k), pairFreq k q =
        ∑ F ∈ orbitFamily k, ∑ q : PairVert (2 * k), if q.1 ∈ F.edgeSet then 1 else 0 := by
    simp_rw [pairFreq, Finset.card_filter]
    exact Finset.sum_comm
  have hinner : ∀ F ∈ orbitFamily k,
      (∑ q : PairVert (2 * k), if q.1 ∈ F.edgeSet then 1 else 0) =
        (seedGraph k).edgeFinset.card := by
    intro F hF
    rw [← card_edgeFinset_mem_orbitFamily hF, Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
    · intro q hq; rw [Finset.mem_filter] at hq; exact SimpleGraph.mem_edgeFinset.mpr hq.2
    · intro q₁ _ q₂ _ h; exact Subtype.ext h
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      exact ⟨⟨e, SimpleGraph.not_isDiag_of_mem_edgeSet F he⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  rw [← hsum_q, hsum_swap, Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

/-- Exact relation `2 * (2 * k - 1) * pairMultiplicity k = (orbitFamily k).card * (k + 1)`. -/
theorem two_mul_pred_mul_pairMultiplicity {k : ℕ} (hk : 2 ≤ k) :
    2 * (2 * k - 1) * pairMultiplicity k = (orbitFamily k).card * (k + 1) := by
  have hdc := choose_two_mul_pairMultiplicity hk
  have hchoose : (2 * k).choose 2 = k * (2 * k - 1) := by
    rw [Nat.choose_two_right]
    have hmul : 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by ring
    rw [hmul, Nat.mul_div_right _ two_pos]
  have hmul2 := congrArg (2 * ·) hdc
  rw [hchoose] at hmul2
  have hlhs : 2 * (k * (2 * k - 1) * pairMultiplicity k) =
      k * (2 * (2 * k - 1) * pairMultiplicity k) := by ring
  have hrhs : 2 * ((orbitFamily k).card * (seedGraph k).edgeFinset.card) =
      k * ((orbitFamily k).card * (k + 1)) := by
    calc 2 * ((orbitFamily k).card * (seedGraph k).edgeFinset.card)
        = (orbitFamily k).card * (2 * (seedGraph k).edgeFinset.card) := by ring
      _ = (orbitFamily k).card * (k * (k + 1)) := by rw [two_mul_seedGraph_edge_card]
      _ = k * ((orbitFamily k).card * (k + 1)) := by ring
  rw [hlhs, hrhs] at hmul2
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hmul2

/-- Exact value `λ = 3` for `k = 2`. -/
theorem pairMultiplicity_two : pairMultiplicity 2 = 3 := by
  have h := two_mul_pred_mul_pairMultiplicity (k := 2) le_rfl
  rw [card_orbitFamily_two] at h
  omega

/-- Strict upper bound `pairMultiplicity k < (orbitFamily k).card` for all `k ≥ 2`. -/
theorem pairMultiplicity_lt_card_orbitFamily {k : ℕ} (hk : 2 ≤ k) :
    pairMultiplicity k < (orbitFamily k).card := by
  have h := two_mul_pred_mul_pairMultiplicity hk
  have hmem : 0 < (orbitFamily k).card :=
    Finset.card_pos.mpr ⟨seedGraph k, seedGraph_mem_orbitFamily k⟩
  have hlt : (orbitFamily k).card * (k + 1) < (orbitFamily k).card * (2 * (2 * k - 1)) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hmem
  rw [← h, mul_comm (2 * (2 * k - 1)) (pairMultiplicity k)] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- Strict lower bound `2 * k - 1 < 2 + pairMultiplicity k` for all `k ≥ 2`. -/
theorem two_mul_sub_one_lt_two_add_pairMultiplicity {k : ℕ} (hk : 2 ≤ k) :
    2 * k - 1 < 2 + pairMultiplicity k := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [pairMultiplicity_two]; omega
  · have hm : (orbitFamily k).card * (2 * Nat.factorial k) = Nat.factorial (2 * k) :=
      card_orbitFamily_mul hk
    have hfac_le : Nat.factorial (k + 1) ≤ Nat.factorial (2 * k - 2) := Nat.factorial_le (by omega)
    have h2k : 2 * k = (2 * k - 1) + 1 := by omega
    have h2k_pred : 2 * k - 1 = (2 * k - 2) + 1 := by omega
    have hfac_2k :
        Nat.factorial (2 * k) = 2 * k * (2 * k - 1) * Nat.factorial (2 * k - 2) := by
      conv_lhs =>
        rw [h2k, Nat.factorial_succ]
        rw [h2k_pred, Nat.factorial_succ, ← h2k_pred]
        rw [← h2k]
      ring
    have hbound_fac :
        2 * k * (2 * k - 1) * (k + 1) * Nat.factorial k ≤
          (orbitFamily k).card * (2 * Nat.factorial k) := by
      rw [hm, hfac_2k]
      have h1 :
          2 * k * (2 * k - 1) * (k + 1) * Nat.factorial k =
            2 * k * (2 * k - 1) * Nat.factorial (k + 1) := by
        rw [Nat.factorial_succ]; ring
      rw [h1]
      exact Nat.mul_le_mul_left (2 * k * (2 * k - 1)) hfac_le
    have hbound_m : k * (2 * k - 1) * (k + 1) ≤ (orbitFamily k).card := by
      have hrewrite :
          Nat.factorial k * (2 * (k * (2 * k - 1) * (k + 1))) ≤
            Nat.factorial k * (2 * (orbitFamily k).card) := by
        have hL :
            Nat.factorial k * (2 * (k * (2 * k - 1) * (k + 1))) =
              2 * k * (2 * k - 1) * (k + 1) * Nat.factorial k := by ring
        have hR :
            Nat.factorial k * (2 * (orbitFamily k).card) =
              (orbitFamily k).card * (2 * Nat.factorial k) := by ring
        rw [hL, hR]
        exact hbound_fac
      have h2m := Nat.le_of_mul_le_mul_left hrewrite (Nat.factorial_pos k)
      omega
    have hlam := two_mul_pred_mul_pairMultiplicity hk
    have hstep1 : k * (2 * k - 1) * (k + 1) * (k + 1) ≤ (orbitFamily k).card * (k + 1) :=
      Nat.mul_le_mul_right (k + 1) hbound_m
    rw [← hlam] at hstep1
    have hstep2 :
        (2 * k - 1) * (k * (k + 1) * (k + 1)) ≤ (2 * k - 1) * (2 * pairMultiplicity k) := by
      have hL :
          (2 * k - 1) * (k * (k + 1) * (k + 1)) = k * (2 * k - 1) * (k + 1) * (k + 1) := by ring
      have hR : (2 * k - 1) * (2 * pairMultiplicity k) = 2 * (2 * k - 1) * pairMultiplicity k := by
        ring
      rw [hL, hR]
      exact hstep1
    have hstep3 : k * (k + 1) * (k + 1) ≤ 2 * pairMultiplicity k :=
      Nat.le_of_mul_le_mul_left hstep2 (by omega)
    have h16 : 16 ≤ (k + 1) * (k + 1) :=
      Nat.mul_le_mul (show 4 ≤ k + 1 by omega) (show 4 ≤ k + 1 by omega)
    have hk16 : 16 * k ≤ k * ((k + 1) * (k + 1)) := by
      simpa [mul_comm] using Nat.mul_le_mul_left k h16
    have hk_eq : k * (k + 1) * (k + 1) = k * ((k + 1) * (k + 1)) := by ring
    omega

/-- Strict separation `2 + pairMultiplicity k < (orbitFamily k).card - 1 + |E(X_{2k})|` for
all `k ≥ 2`. -/
theorem two_add_pairMultiplicity_lt_sel_deg {k : ℕ} (hk : 2 ≤ k) :
    2 + pairMultiplicity k < (orbitFamily k).card - 1 + (seedGraph k).edgeFinset.card := by
  have h1 := pairMultiplicity_lt_card_orbitFamily hk
  have h2 := three_le_seedGraph_edge_card hk
  omega

end PairMultiplicity

/-! ### The General Selector Graph `S_r` -/

section SelectorGraph

/-- The three-layer vertex type of the general selector graph `S_{2k}`:
* `port i`: port vertices `p_i` (`i : Fin (2 * k)`),
* `pair q`: unordered pair vertices `q_{ij}` (`q : PairVert (2 * k)`),
* `sel F`: selector vertices `z_F` (`F ∈ orbitFamily k`). -/
inductive SelectorVertex (k : ℕ) : Type
  | port (i : Fin (2 * k))
  | pair (q : PairVert (2 * k))
  | sel (F : orbitFamily k)

/-- Explicit equivalence between `SelectorVertex k` and a nested sum of its three layers. -/
def selectorVertexEquivSum (k : ℕ) :
    SelectorVertex k ≃ Fin (2 * k) ⊕ (PairVert (2 * k) ⊕ orbitFamily k) where
  toFun
    | .port i => Sum.inl i
    | .pair q => Sum.inr (Sum.inl q)
    | .sel F => Sum.inr (Sum.inr F)
  invFun
    | Sum.inl i => .port i
    | Sum.inr (Sum.inl q) => .pair q
    | Sum.inr (Sum.inr F) => .sel F
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | q | F <;> rfl

/-- Fintype instance for `SelectorVertex k` via `selectorVertexEquivSum`. -/
noncomputable instance instFintypeSelectorVertex (k : ℕ) : Fintype (SelectorVertex k) :=
  Fintype.ofEquiv _ (selectorVertexEquivSum k).symm

/-- Classical decidable equality instance for `SelectorVertex k`. -/
noncomputable instance instDecidableEqSelectorVertex (k : ℕ) : DecidableEq (SelectorVertex k) :=
  Classical.decEq _

/-- Number of nonport vertices of `S_{2k}`: `C_{2k} = (2k choose 2) + |F_{2k}|`. -/
noncomputable def nonportCount (k : ℕ) : ℕ :=
  (2 * k).choose 2 + (orbitFamily k).card

/-- Closed-form formula `C_{2k} = (2k choose 2) + (2k)! / (2 * k!)` for `k ≥ 2`. -/
theorem nonportCount_eq {k : ℕ} (hk : 2 ≤ k) :
    nonportCount k = (2 * k).choose 2 + Nat.factorial (2 * k) / (2 * Nat.factorial k) := by
  rw [nonportCount, card_orbitFamily hk]

/-- Explicit nonport vertex count `C_4 = 12` for `k = 2`. -/
theorem nonportCount_two : nonportCount 2 = 12 := by
  rw [nonportCount, card_orbitFamily_two]
  decide

/-- Exact vertex count `|V(S_{2k})| = 2 * k + C_{2k}`. -/
theorem card_selectorVertex (k : ℕ) :
    Fintype.card (SelectorVertex k) = 2 * k + nonportCount k := by
  rw [Fintype.card_congr (selectorVertexEquivSum k), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, card_pairVert, Fintype.card_coe]
  rfl

/-- Adjacency predicate of `selectorGraph k`. -/
def selectorAdj {k : ℕ} : SelectorVertex k → SelectorVertex k → Prop
  | .port i, .pair q => i ∈ q.1
  | .pair q, .port i => i ∈ q.1
  | .pair q, .sel F => q.1 ∈ F.1.edgeSet
  | .sel F, .pair q => q.1 ∈ F.1.edgeSet
  | .sel F₁, .sel F₂ => F₁ ≠ F₂
  | _, _ => False

/-- The general even-permutation selector graph `S_{2k}` on `SelectorVertex k`. -/
def selectorGraph (k : ℕ) : SimpleGraph (SelectorVertex k) where
  Adj := selectorAdj
  symm := ⟨fun u v h ↦ by
    rcases u with i | q | F <;> rcases v with i' | q' | F' <;> simp_all [selectorAdj, ne_comm]⟩
  loopless := ⟨fun u h ↦ by rcases u with i | q | F <;> simp [selectorAdj] at h⟩

/-- Classical decidable adjacency instance for `selectorGraph k`. -/
noncomputable instance instDecidableRelSelectorGraphAdj (k : ℕ) :
    DecidableRel (selectorGraph k).Adj :=
  Classical.decRel _

@[simp, grind =]
theorem selectorGraph_adj_port_port (k : ℕ) (i j : Fin (2 * k)) :
    (selectorGraph k).Adj (.port i) (.port j) ↔ False := Iff.rfl

@[simp, grind =]
theorem selectorGraph_adj_port_pair (k : ℕ) (i : Fin (2 * k)) (q : PairVert (2 * k)) :
    (selectorGraph k).Adj (.port i) (.pair q) ↔ i ∈ q.1 := Iff.rfl

@[simp, grind =]
theorem selectorGraph_adj_pair_port (k : ℕ) (q : PairVert (2 * k)) (i : Fin (2 * k)) :
    (selectorGraph k).Adj (.pair q) (.port i) ↔ i ∈ q.1 := Iff.rfl

@[simp, grind =]
theorem selectorGraph_adj_port_sel (k : ℕ) (i : Fin (2 * k)) (F : orbitFamily k) :
    (selectorGraph k).Adj (.port i) (.sel F) ↔ False := Iff.rfl

@[simp, grind =]
theorem selectorGraph_adj_sel_port (k : ℕ) (F : orbitFamily k) (i : Fin (2 * k)) :
    (selectorGraph k).Adj (.sel F) (.port i) ↔ False := Iff.rfl

@[simp, grind =]
theorem selectorGraph_adj_pair_pair (k : ℕ) (q₁ q₂ : PairVert (2 * k)) :
    (selectorGraph k).Adj (.pair q₁) (.pair q₂) ↔ False := Iff.rfl

@[simp, grind =]
theorem selectorGraph_adj_pair_sel (k : ℕ) (q : PairVert (2 * k)) (F : orbitFamily k) :
    (selectorGraph k).Adj (.pair q) (.sel F) ↔ q.1 ∈ F.1.edgeSet := Iff.rfl

@[simp, grind =]
theorem selectorGraph_adj_sel_pair (k : ℕ) (F : orbitFamily k) (q : PairVert (2 * k)) :
    (selectorGraph k).Adj (.sel F) (.pair q) ↔ q.1 ∈ F.1.edgeSet := Iff.rfl

@[simp, grind =]
theorem selectorGraph_adj_sel_sel (k : ℕ) (F₁ F₂ : orbitFamily k) :
    (selectorGraph k).Adj (.sel F₁) (.sel F₂) ↔ F₁ ≠ F₂ := Iff.rfl

/-- Distinct port vertices have distinct pair-vertex neighborhoods for `k ≥ 2`. -/
theorem selector_port_sep {k : ℕ} (hk : 2 ≤ k) {i j : Fin (2 * k)} (hij : i ≠ j) :
    ∃ q : PairVert (2 * k),
      (selectorGraph k).Adj (.port i) (.pair q) ∧ ¬ (selectorGraph k).Adj (.port j) (.pair q) := by
  have hcard : ({i, j} : Finset (Fin (2 * k))).card ≤ 2 := Finset.card_le_two
  have hdiff : (Finset.univ \ ({i, j} : Finset (Fin (2 * k)))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨l, hl⟩ := hdiff
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hl
  refine ⟨pairMk (Ne.symm hl.1), ?_, ?_⟩
  · simp
  · simp [hij.symm, Ne.symm hl.2]

/-- Distinct pair vertices have distinct port neighborhoods. -/
theorem selector_pair_sep {k : ℕ} {q₁ q₂ : PairVert (2 * k)} (hq : q₁ ≠ q₂) :
    ∃ i : Fin (2 * k),
      ((selectorGraph k).Adj (.pair q₁) (.port i) ↔
        ¬ (selectorGraph k).Adj (.pair q₂) (.port i)) := by
  by_contra hall
  push Not at hall
  apply hq
  apply Subtype.ext
  ext i
  have hi := hall i
  simp only [selectorGraph_adj_pair_port] at hi
  tauto

/-- Distinct selector vertices have distinct pair-vertex neighborhoods. -/
theorem selector_sel_sep {k : ℕ} {F₁ F₂ : orbitFamily k} (hF : F₁ ≠ F₂) :
    ∃ q : PairVert (2 * k),
      ((selectorGraph k).Adj (.sel F₁) (.pair q) ↔
        ¬ (selectorGraph k).Adj (.sel F₂) (.pair q)) := by
  classical
  have hne : F₁.1 ≠ F₂.1 := fun h ↦ hF (Subtype.ext h)
  by_contra hall
  push Not at hall
  apply hne
  refine simpleGraph_eq_of_pairVert_edgeSet_iff fun q ↦ ?_
  have hq := hall q
  simp only [selectorGraph_adj_sel_pair] at hq
  tauto

/-- For every `k ≥ 2`, the selector graph `S_{2k}` is connected. -/
theorem selectorGraph_connected {k : ℕ} (hk : 2 ≤ k) : (selectorGraph k).Connected := by
  classical
  let v₀ : SelectorVertex k := .sel ⟨seedGraph k, seedGraph_mem_orbitFamily k⟩
  have hto : ∀ v : SelectorVertex k, (selectorGraph k).Reachable v v₀ := by
    have hsel : ∀ F : orbitFamily k, (selectorGraph k).Reachable (.sel F) v₀ := by
      intro F
      by_cases hF : F = ⟨seedGraph k, seedGraph_mem_orbitFamily k⟩
      · subst hF; exact .rfl
      · exact SimpleGraph.Adj.reachable ((selectorGraph_adj_sel_sel k F _).mpr hF)
    have hpair : ∀ q : PairVert (2 * k), (selectorGraph k).Reachable (.pair q) v₀ := by
      intro q
      have hpos : 0 < pairFreq k q := by
        rw [pairFreq_eq_pairMultiplicity hk q]; exact pairMultiplicity_pos hk
      obtain ⟨F, hF⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter] at hF
      have hadj : (selectorGraph k).Adj (.pair q) (.sel ⟨F, hF.1⟩) :=
        (selectorGraph_adj_pair_sel k q ⟨F, hF.1⟩).mpr hF.2
      exact hadj.reachable.trans (hsel ⟨F, hF.1⟩)
    intro v
    rcases v with i | q | F
    · have hne : ∃ j : Fin (2 * k), j ≠ i := by
        have hlt : 1 < Fintype.card (Fin (2 * k)) := by rw [Fintype.card_fin]; omega
        obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hlt
        by_cases ha : a = i
        · exact ⟨b, ha ▸ hab.symm⟩
        · exact ⟨a, ha⟩
      obtain ⟨j, hj⟩ := hne
      let q := pairMk hj.symm
      exact (show (selectorGraph k).Adj (.port i) (.pair q) by simp [q]).reachable.trans (hpair q)
    · exact hpair q
    · exact hsel F
  have : Nonempty (SelectorVertex k) := ⟨v₀⟩
  exact ⟨fun u v ↦ (hto u).trans (hto v).symm⟩

/-- Every port vertex in `S_{2k}` has degree `2 * k - 1`. -/
theorem selectorGraph_degree_port (k : ℕ) (i : Fin (2 * k)) :
    (selectorGraph k).degree (.port i) = 2 * k - 1 := by
  classical
  let e : {j : Fin (2 * k) // j ≠ i} ≃ (selectorGraph k).neighborSet (.port i) :=
    { toFun := fun ⟨j, hj⟩ ↦ ⟨.pair (pairMk hj.symm), by simp⟩
      invFun := fun ⟨v, hv⟩ ↦
        match v, hv with
        | .port _, hv => False.elim (by simp at hv)
        | .sel _, hv => False.elim (by simp at hv)
        | .pair q, hv =>
            ⟨Sym2.Mem.other ((selectorGraph_adj_port_pair k i q).mp hv),
              Sym2.other_ne q.2 ((selectorGraph_adj_port_pair k i q).mp hv)⟩
      left_inv := fun ⟨j, hj⟩ ↦ by
        apply Subtype.ext
        have hspec := Sym2.other_spec (by simp : i ∈ (pairMk hj.symm).1)
        simp only [pairMk_val, Sym2.eq_iff] at hspec
        rcases hspec with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact absurd h1.symm hj
      right_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with j | q | F
        · exact False.elim (by simp at hv)
        · apply Subtype.ext
          have hv' := (selectorGraph_adj_port_pair k i q).mp hv
          change SelectorVertex.pair (pairMk (Sym2.other_ne q.2 hv').symm) =
            SelectorVertex.pair q
          congr 1; exact Subtype.ext (Sym2.other_spec hv')
        · exact False.elim (by simp at hv) }
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_congr e]
  have hcomp := Fintype.card_subtype_compl (fun j : Fin (2 * k) ↦ j = i)
  have huniq : Fintype.card {j : Fin (2 * k) // j = i} = 1 := Fintype.card_unique
  have hsub : Fintype.card {j : Fin (2 * k) // j ≠ i} =
      Fintype.card {j : Fin (2 * k) // ¬ j = i} := Fintype.card_congr (Equiv.refl _)
  rw [hsub, hcomp, huniq, Fintype.card_fin]

/-- Every pair vertex in `S_{2k}` (`k ≥ 2`) has degree `2 + pairMultiplicity k`. -/
theorem selectorGraph_degree_pair {k : ℕ} (hk : 2 ≤ k) (q : PairVert (2 * k)) :
    (selectorGraph k).degree (.pair q) = 2 + pairMultiplicity k := by
  classical
  let e : ({i : Fin (2 * k) // i ∈ q.1} ⊕ {F : orbitFamily k // q.1 ∈ F.1.edgeSet}) ≃
      (selectorGraph k).neighborSet (.pair q) :=
    { toFun := fun
        | Sum.inl ⟨i, hi⟩ => ⟨.port i, (selectorGraph_adj_pair_port k q i).mpr hi⟩
        | Sum.inr ⟨F, hF⟩ => ⟨.sel F, (selectorGraph_adj_pair_sel k q F).mpr hF⟩
      invFun := fun ⟨v, hv⟩ ↦
        match v, hv with
        | .port i, hv => Sum.inl ⟨i, (selectorGraph_adj_pair_port k q i).mp hv⟩
        | .pair _, hv => False.elim (by simp at hv)
        | .sel F, hv => Sum.inr ⟨F, (selectorGraph_adj_pair_sel k q F).mp hv⟩
      left_inv := fun x ↦ by rcases x with ⟨i, hi⟩ | ⟨F, hF⟩ <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with i | q' | F <;> [rfl; exact False.elim (by simp at hv); rfl] }
  have hport : Fintype.card {i : Fin (2 * k) // i ∈ q.1} = 2 := by
    have hto : Fintype.card {i : Fin (2 * k) // i ∈ q.1} = q.1.toFinset.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Sym2.mem_toFinset.mpr hi⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨i, Sym2.mem_toFinset.mp hi⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hto, Sym2.card_toFinset_of_not_isDiag q.1 q.2]
  have hsel : Fintype.card {F : orbitFamily k // q.1 ∈ F.1.edgeSet} = pairMultiplicity k := by
    rw [← pairFreq_eq_pairMultiplicity hk q, pairFreq, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨F, hF⟩ ↦ ⟨F.1, Finset.mem_filter.mpr ⟨F.2, hF⟩⟩
        invFun := fun ⟨F, hF⟩ ↦ ⟨⟨F, (Finset.mem_filter.mp hF).1⟩, (Finset.mem_filter.mp hF).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_congr e, Fintype.card_sum,
    hport, hsel]

/-- Every selector vertex in `S_{2k}` has degree `|F_{2k}| - 1 + |E(X_{2k})|`. -/
theorem selectorGraph_degree_sel (k : ℕ) (F : orbitFamily k) :
    (selectorGraph k).degree (.sel F) =
      (orbitFamily k).card - 1 + (seedGraph k).edgeFinset.card := by
  classical
  let e : ({F' : orbitFamily k // F' ≠ F} ⊕ F.1.edgeSet) ≃
      (selectorGraph k).neighborSet (.sel F) :=
    { toFun := fun
        | Sum.inl ⟨F', hF'⟩ => ⟨.sel F', (selectorGraph_adj_sel_sel k F F').mpr hF'.symm⟩
        | Sum.inr ⟨e, he⟩ =>
            ⟨.pair ⟨e, SimpleGraph.not_isDiag_of_mem_edgeSet F.1 he⟩,
              (selectorGraph_adj_sel_pair k F _).mpr he⟩
      invFun := fun ⟨v, hv⟩ ↦
        match v, hv with
        | .port _, hv => False.elim (by simp at hv)
        | .pair q, hv => Sum.inr ⟨q.1, (selectorGraph_adj_sel_pair k F q).mp hv⟩
        | .sel F', hv => Sum.inl ⟨F', ((selectorGraph_adj_sel_sel k F F').mp hv).symm⟩
      left_inv := fun x ↦ by rcases x with ⟨F', hF'⟩ | ⟨e, he⟩ <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with i | q | F' <;> [exact False.elim (by simp at hv); rfl; rfl] }
  have hsel : Fintype.card {F' : orbitFamily k // F' ≠ F} = (orbitFamily k).card - 1 := by
    have hcomp := Fintype.card_subtype_compl (fun F' : orbitFamily k ↦ F' = F)
    have huniq : Fintype.card {F' : orbitFamily k // F' = F} = 1 := Fintype.card_unique
    have hsub : Fintype.card {F' : orbitFamily k // F' ≠ F} =
        Fintype.card {F' : orbitFamily k // ¬ F' = F} := Fintype.card_congr (Equiv.refl _)
    rw [hsub, hcomp, huniq, Fintype.card_coe]
  have hedge : Fintype.card F.1.edgeSet = (seedGraph k).edgeFinset.card := by
    rw [SimpleGraph.card_edgeSet, card_edgeFinset_mem_orbitFamily F.2]
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_congr e, Fintype.card_sum,
    hsel, hedge]

/-- Strict degree separation between `port` and `pair` layers for `k ≥ 2`. -/
theorem selectorGraph_degree_port_lt_pair {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k))
    (q : PairVert (2 * k)) :
    (selectorGraph k).degree (.port i) < (selectorGraph k).degree (.pair q) := by
  rw [selectorGraph_degree_port, selectorGraph_degree_pair hk]
  exact two_mul_sub_one_lt_two_add_pairMultiplicity hk

/-- Strict degree separation between `pair` and `sel` layers for `k ≥ 2`. -/
theorem selectorGraph_degree_pair_lt_sel {k : ℕ} (hk : 2 ≤ k) (q : PairVert (2 * k))
    (F : orbitFamily k) :
    (selectorGraph k).degree (.pair q) < (selectorGraph k).degree (.sel F) := by
  rw [selectorGraph_degree_pair hk, selectorGraph_degree_sel]
  exact two_add_pairMultiplicity_lt_sel_deg hk

/-- Explicit degree check `(3, 5, 8)` for `r = 4` (`k = 2`). -/
theorem selectorGraph_degrees_two (i : Fin 4) (q : PairVert 4) (F : orbitFamily 2) :
    (selectorGraph 2).degree (.port i) = 3 ∧
      (selectorGraph 2).degree (.pair q) = 5 ∧
      (selectorGraph 2).degree (.sel F) = 8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [selectorGraph_degree_port]
  · rw [selectorGraph_degree_pair le_rfl, pairMultiplicity_two]
  · rw [selectorGraph_degree_sel, card_orbitFamily_two, seedGraph_edge_card]

end SelectorGraph

/-! ### Extending Even Port Permutations & Characterizing `Aut(S_r)` (`lem:selector`) -/

section SelectorAutomorphisms

/-- Extension of an even port permutation `τ : Equiv.Perm (Fin (2 * k))` (`Equiv.Perm.sign τ = 1`)
to an automorphism of `selectorGraph k`. -/
noncomputable def extendSelectorIso {k : ℕ} (τ : Equiv.Perm (Fin (2 * k)))
    (hτ : Equiv.Perm.sign τ = 1) : selectorGraph k ≃g selectorGraph k where
  toFun
    | .port i => .port (τ i)
    | .pair q => .pair (permPair τ q)
    | .sel F => .sel ⟨permMap τ F.1, permMap_mem_orbitFamily_of_even hτ F.2⟩
  invFun
    | .port i => .port (τ.symm i)
    | .pair q => .pair (permPair τ.symm q)
    | .sel F => .sel ⟨permMap τ⁻¹ F.1, permMap_mem_orbitFamily_of_even (by simp [hτ]) F.2⟩
  left_inv x := by rcases x with i | q | F <;> simp
  right_inv x := by rcases x with i | q | F <;> simp
  map_rel_iff' := by
    intro u v
    rcases u with i | q | F <;> rcases v with i' | q' | F'
    · change (selectorGraph k).Adj (.port (τ i)) (.port (τ i')) ↔
        (selectorGraph k).Adj (.port i) (.port i')
      simp
    · change (selectorGraph k).Adj (.port (τ i)) (.pair (permPair τ q')) ↔
        (selectorGraph k).Adj (.port i) (.pair q')
      simp
    · change (selectorGraph k).Adj (.port (τ i)) (.sel ⟨permMap τ F'.1, _⟩) ↔
        (selectorGraph k).Adj (.port i) (.sel F')
      simp
    · change (selectorGraph k).Adj (.pair (permPair τ q)) (.port (τ i')) ↔
        (selectorGraph k).Adj (.pair q) (.port i')
      simp
    · change (selectorGraph k).Adj (.pair (permPair τ q)) (.pair (permPair τ q')) ↔
        (selectorGraph k).Adj (.pair q) (.pair q')
      simp
    · change (selectorGraph k).Adj (.pair (permPair τ q)) (.sel ⟨permMap τ F'.1, _⟩) ↔
        (selectorGraph k).Adj (.pair q) (.sel F')
      simp
    · change (selectorGraph k).Adj (.sel ⟨permMap τ F.1, _⟩) (.port (τ i')) ↔
        (selectorGraph k).Adj (.sel F) (.port i')
      simp
    · change (selectorGraph k).Adj (.sel ⟨permMap τ F.1, _⟩) (.pair (permPair τ q')) ↔
        (selectorGraph k).Adj (.sel F) (.pair q')
      simp
    · change (selectorGraph k).Adj (.sel ⟨permMap τ F.1, _⟩) (.sel ⟨permMap τ F'.1, _⟩) ↔
        (selectorGraph k).Adj (.sel F) (.sel F')
      rw [selectorGraph_adj_sel_sel, selectorGraph_adj_sel_sel]
      exact not_congr ⟨fun h ↦ Subtype.ext (permMap_injective τ (congrArg Subtype.val h)),
        fun h ↦ by subst h; rfl⟩

@[simp]
theorem extendSelectorIso_port {k : ℕ} (τ : Equiv.Perm (Fin (2 * k)))
    (hτ : Equiv.Perm.sign τ = 1) (i : Fin (2 * k)) :
    extendSelectorIso τ hτ (.port i) = .port (τ i) := rfl

@[simp]
theorem extendSelectorIso_pair {k : ℕ} (τ : Equiv.Perm (Fin (2 * k)))
    (hτ : Equiv.Perm.sign τ = 1) (q : PairVert (2 * k)) :
    extendSelectorIso τ hτ (.pair q) = .pair (permPair τ q) := rfl

@[simp]
theorem extendSelectorIso_sel {k : ℕ} (τ : Equiv.Perm (Fin (2 * k)))
    (hτ : Equiv.Perm.sign τ = 1) (F : orbitFamily k) :
    extendSelectorIso τ hτ (.sel F) =
      .sel ⟨permMap τ F.1, permMap_mem_orbitFamily_of_even hτ F.2⟩ := rfl

/-- For `k ≥ 2`, every automorphism of `selectorGraph k` preserves the `port` layer. -/
theorem selectorIso_maps_port {k : ℕ} (hk : 2 ≤ k) (φ : selectorGraph k ≃g selectorGraph k)
    (i : Fin (2 * k)) : ∃ j : Fin (2 * k), φ (.port i) = .port j := by
  have hdeg := φ.degree_eq (.port i)
  rcases h : φ (.port i) with j | q | F
  · exact ⟨j, rfl⟩
  · have hlt := selectorGraph_degree_port_lt_pair hk i q
    rw [h] at hdeg; omega
  · have hlt1 := selectorGraph_degree_port_lt_pair hk i (basePair k hk)
    have hlt2 := selectorGraph_degree_pair_lt_sel hk (basePair k hk) F
    rw [h] at hdeg; omega

/-- For `k ≥ 2`, every automorphism of `selectorGraph k` preserves the `pair` layer. -/
theorem selectorIso_maps_pair {k : ℕ} (hk : 2 ≤ k) (φ : selectorGraph k ≃g selectorGraph k)
    (q : PairVert (2 * k)) : ∃ q' : PairVert (2 * k), φ (.pair q) = .pair q' := by
  have hdeg := φ.degree_eq (.pair q)
  rcases h : φ (.pair q) with i | q' | F
  · have hlt := selectorGraph_degree_port_lt_pair hk i q
    rw [h] at hdeg; omega
  · exact ⟨q', rfl⟩
  · have hlt := selectorGraph_degree_pair_lt_sel hk q F
    rw [h] at hdeg; omega

/-- For `k ≥ 2`, every automorphism of `selectorGraph k` preserves the `sel` layer. -/
theorem selectorIso_maps_sel {k : ℕ} (hk : 2 ≤ k) (φ : selectorGraph k ≃g selectorGraph k)
    (F : orbitFamily k) : ∃ F' : orbitFamily k, φ (.sel F) = .sel F' := by
  have hdeg := φ.degree_eq (.sel F)
  rcases h : φ (.sel F) with i | q | F'
  · have hlt1 := selectorGraph_degree_port_lt_pair hk i (basePair k hk)
    have hlt2 := selectorGraph_degree_pair_lt_sel hk (basePair k hk) F
    rw [h] at hdeg; omega
  · have hlt := selectorGraph_degree_pair_lt_sel hk q F
    rw [h] at hdeg; omega
  · exact ⟨F', rfl⟩

/-- The permutation induced on the `port` layer by an automorphism of `selectorGraph k`
(`k ≥ 2`). -/
noncomputable def selectorIsoPortPerm {k : ℕ} (hk : 2 ≤ k)
    (φ : selectorGraph k ≃g selectorGraph k) : Equiv.Perm (Fin (2 * k)) where
  toFun i := match φ (.port i) with | .port j => j | _ => i
  invFun j := match φ.symm (.port j) with | .port i => i | _ => j
  left_inv i := by
    obtain ⟨j, hj⟩ := selectorIso_maps_port hk φ i
    obtain ⟨i', hi'⟩ := selectorIso_maps_port hk φ.symm j
    have h3 := congrArg φ.symm hj
    rw [φ.symm_apply_apply, hi'] at h3
    simpa [hj, hi'] using (SelectorVertex.port.inj h3).symm
  right_inv j := by
    obtain ⟨i, hi⟩ := selectorIso_maps_port hk φ.symm j
    obtain ⟨j', hj'⟩ := selectorIso_maps_port hk φ i
    have h3 := congrArg φ hi
    rw [φ.apply_symm_apply, hj'] at h3
    simpa [hi, hj'] using (SelectorVertex.port.inj h3).symm

@[simp]
theorem selectorIsoPortPerm_apply {k : ℕ} (hk : 2 ≤ k)
    (φ : selectorGraph k ≃g selectorGraph k) (i : Fin (2 * k)) :
    φ (.port i) = .port (selectorIsoPortPerm hk φ i) := by
  obtain ⟨j, hj⟩ := selectorIso_maps_port hk φ i
  simp [selectorIsoPortPerm, hj]

private lemma selectorIso_pair_eq {k : ℕ} (hk : 2 ≤ k)
    (φ : selectorGraph k ≃g selectorGraph k) (q : PairVert (2 * k)) :
    φ (.pair q) = .pair (permPair (selectorIsoPortPerm hk φ) q) := by
  let ψ : PairVert (2 * k) → PairVert (2 * k) := fun r ↦
    match φ (.pair r) with | .pair r' => r' | _ => r
  have hψ : ∀ r, φ (.pair r) = .pair (ψ r) := fun r ↦ by
    obtain ⟨r', hr'⟩ := selectorIso_maps_pair hk φ r; simp [ψ, hr']
  have hψ_eq := eq_permPair_of_mem_iff (selectorIsoPortPerm hk φ) ψ fun i r ↦ by
    calc i ∈ r.1 ↔ (selectorGraph k).Adj (.port i) (.pair r) :=
          (selectorGraph_adj_port_pair k i r).symm
      _ ↔ (selectorGraph k).Adj (φ (.port i)) (φ (.pair r)) := φ.map_rel_iff.symm
      _ ↔ (selectorGraph k).Adj (.port (selectorIsoPortPerm hk φ i)) (.pair (ψ r)) := by
          rw [selectorIsoPortPerm_apply hk φ i, hψ r]
      _ ↔ selectorIsoPortPerm hk φ i ∈ (ψ r).1 := selectorGraph_adj_port_pair k _ _
  rw [hψ q, hψ_eq q]

private lemma selectorIso_sel_eq {k : ℕ} (hk : 2 ≤ k)
    (φ : selectorGraph k ≃g selectorGraph k) (F : orbitFamily k) :
    ∃ F' : orbitFamily k, φ (.sel F) = .sel F' ∧
      F'.1 = permMap (selectorIsoPortPerm hk φ) F.1 := by
  obtain ⟨F', hF'⟩ := selectorIso_maps_sel hk φ F
  let τ := selectorIsoPortPerm hk φ
  have hedge : ∀ q : PairVert (2 * k),
      q.1 ∈ F.1.edgeSet ↔ q.1 ∈ (permMap τ⁻¹ F'.1).edgeSet := by
    intro q
    calc q.1 ∈ F.1.edgeSet
        ↔ (selectorGraph k).Adj (.pair q) (.sel F) := (selectorGraph_adj_pair_sel k q F).symm
      _ ↔ (selectorGraph k).Adj (φ (.pair q)) (φ (.sel F)) := φ.map_rel_iff.symm
      _ ↔ (selectorGraph k).Adj (.pair (permPair τ q)) (.sel F') := by
          rw [selectorIso_pair_eq hk φ q, hF']
      _ ↔ (permPair τ q).1 ∈ F'.1.edgeSet := selectorGraph_adj_pair_sel k _ _
      _ ↔ q.1 ∈ (permMap τ⁻¹ F'.1).edgeSet := by
          have h := mem_edgeSet_permMap_pairVert τ (permMap τ⁻¹ F'.1) q
          simpa [permMap_inv_cancel_right] using h
  have hgraph : permMap τ⁻¹ F'.1 = F.1 :=
    (simpleGraph_eq_of_pairVert_edgeSet_iff hedge).symm
  refine ⟨F', hF', ?_⟩
  rw [← hgraph, permMap_inv_cancel_right]

/-- For `k ≥ 2`, the port permutation induced by any automorphism of `selectorGraph k` is even. -/
theorem selectorIso_sign_eq_one {k : ℕ} (hk : 2 ≤ k)
    (φ : selectorGraph k ≃g selectorGraph k) :
    Equiv.Perm.sign (selectorIsoPortPerm hk φ) = 1 := by
  refine (permMap_mem_orbitFamily_iff hk (selectorIsoPortPerm hk φ)).mp fun F hF ↦ ?_
  obtain ⟨F', _, hF'⟩ := selectorIso_sel_eq hk φ ⟨F, hF⟩
  rw [← hF']
  exact F'.2

/-- Every automorphism of `selectorGraph k` (`k ≥ 2`) equals `extendSelectorIso` of its induced
port permutation. -/
theorem selectorIso_eq_extendSelectorIso {k : ℕ} (hk : 2 ≤ k)
    (φ : selectorGraph k ≃g selectorGraph k) :
    φ = extendSelectorIso (selectorIsoPortPerm hk φ) (selectorIso_sign_eq_one hk φ) := by
  refine RelIso.ext fun v ↦ ?_
  rcases v with i | q | F
  · rw [selectorIsoPortPerm_apply hk φ i, extendSelectorIso_port]
  · rw [selectorIso_pair_eq hk φ q, extendSelectorIso_pair]
  · obtain ⟨F', hF'1, hF'2⟩ := selectorIso_sel_eq hk φ F
    rw [hF'1, extendSelectorIso_sel]
    congr 1
    exact Subtype.ext hF'2

/-- Main selector lemma: for every `k ≥ 2`, a permutation `τ : Equiv.Perm (Fin (2 * k))` is
induced on the port layer by an automorphism of `selectorGraph k` iff `Equiv.Perm.sign τ = 1`.
-/
theorem selector_portPerm_iff {k : ℕ} (hk : 2 ≤ k) (τ : Equiv.Perm (Fin (2 * k))) :
    (∃ φ : selectorGraph k ≃g selectorGraph k,
        ∀ i : Fin (2 * k), φ (.port i) = .port (τ i)) ↔
      Equiv.Perm.sign τ = 1 := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hτ : τ = selectorIsoPortPerm hk φ := by
      refine Equiv.ext fun i ↦ ?_
      exact SelectorVertex.port.inj ((hφ i).symm.trans (selectorIsoPortPerm_apply hk φ i))
    rw [hτ]
    exact selectorIso_sign_eq_one hk φ
  · intro hτ
    exact ⟨extendSelectorIso τ hτ, fun i ↦ extendSelectorIso_port τ hτ i⟩

end SelectorAutomorphisms

end Papers.arxiv_2608_11930
