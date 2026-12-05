module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural and Spectral Properties of Prime Order Element Graph of Finite
   Abelian Groups", arXiv:2603.19669, https://arxiv.org/abs/2603.19669v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# Foundational Definitions and Preliminary Lemmas for Prime Order Element Graphs

This module establishes the shared definitions, isomorphisms, group-theoretic preliminaries,
spectral matrix tools, and finite-group counting lemmas used across the formalization of
`arXiv:2603.19669` (*Structural and Spectral Properties of Prime Order Element Graph of Finite
Abelian Groups*):

1. **Prime Order Element (POE) graphs**: `poeGraph G` for multiplicative groups, `poeAddGraph A`
   for additive groups, `IsPEdge` / `IsAddPEdge`, group-isomorphism functoriality, CRT graph
   isomorphisms `poeAddGraphZModProdIso` and `poeAddGraphZModPiIso`, and the additive/multiplicative
   bridge `poeAddGraphIsoMultiplicative`.
2. **Preliminary algebra & matrix spectral theory (Sections 1–2)**: the Fundamental Theorem of
   Finitely Generated Abelian Groups in invariant-factor form
   (`fundamental_theorem_fg_addCommGroup`), the repaired coprime and distinct-exponent $p$-power
   cases of the element-order product lemma (`orderOf_mul_eq_lcm_of_coprime`,
   `addOrderOf_add_eq_lcm_of_coprime`, `orderOf_mul_eq_lcm_of_prime_pow_ne`,
   `addOrderOf_add_eq_lcm_of_prime_pow_ne`), and the commuting diagonalizable matrix eigenvalue-sum
   theorem (`commuting_matrix_eigenvalues`, Horn–Johnson).
3. **Component decomposition & spectral bridges**: block-diagonal characteristic polynomial and
   `spectrumMultiset` factorization over fiber decompositions (`charpoly_adjMatrix_of_fiberIso`,
   `spectrumMultiset_of_fiberIso`), closed-connected-subgraph component identification, and uniform
   component counting (`ncard_components_of_closed_uniform_card`).
4. **Cyclic $p$-power order counting**: Euler-totient counts for `ZMod n`, unique order-`2` and
   order-`4` element characterizations in `ZMod (2 ^ n)`, and prime-order element characterizations
   in `ZMod (p ^ n)`.

## Source correspondence

- `POE_GROUP_WISE.tex`, Section 1 (`\label{POE_graph_definition}`, lines 62–78):
  `poeGraph`, `poeAddGraph`, `fundamental_theorem_fg_addCommGroup`,
  `fundamental_theorem_finite_addCommGroup`.
- `POE_GROUP_WISE.tex`, Section 2 (`\label{lcm_lemma}`, lines 114–153): repaired variants
  `orderOf_mul_eq_lcm_of_coprime`, `addOrderOf_add_eq_lcm_of_coprime`,
  `orderOf_mul_eq_lcm_of_prime_pow_ne`, `addOrderOf_add_eq_lcm_of_prime_pow_ne`;
  `\label{commuting_matrix_eigenvalues}`: `commuting_matrix_eigenvalues`,
  `commuting_isHermitian_eigenvalues`.
- `POE_GROUP_WISE.tex`, Equation `\eqref{block_diagonal_spectra}` (lines 142–144):
  `charpoly_adjMatrix_of_fiberIso`, `spectrumMultiset_of_fiberIso`.
- `POE_GROUP_WISE.tex`, Section 7 & 8 (`p`-edge definition, lines 1463–1465, 2152):
  `IsPEdge`, `IsAddPEdge`.

## Formalization Notes

- `POE_GROUP_WISE.tex`, `\label{lcm_lemma}` (lines 114–116) states `o(x * y) = lcm(o(x), o(y))`
  unconditionally for abelian groups, which fails when orders share a prime factor (disproved in
  `ErrataCounterexamples.lean`). We prove the true coprime and distinct prime-power versions.
-/

public section

namespace Papers.arxiv_2603_19669

open Polynomial
open scoped Matrix

/-! ### 1. Prime Order Element Graphs and Isomorphism Bridges -/

section PoeDefinitions

private lemma orderOf_mul_comm_symm {G : Type*} [Group G] (x y : G) :
    orderOf (x * y) = orderOf (y * x) := by
  have hs : SemiconjBy y (x * y) (y * x) := by
    simp [SemiconjBy, mul_assoc]
  exact hs.orderOf_eq

private lemma addOrderOf_add_comm_symm {A : Type*} [AddGroup A] (x y : A) :
    addOrderOf (x + y) = addOrderOf (y + x) := by
  have hs : AddSemiconjBy y (x + y) (y + x) := by
    simp [AddSemiconjBy, add_assoc]
  exact hs.addOrderOf_eq

/-- The Prime Order Element (POE) graph `poeGraph G` of a group `G`: vertices are elements of `G`,
and distinct `x, y : G` are adjacent iff `orderOf (x * y)` is prime. -/
def poeGraph (G : Type*) [Group G] : SimpleGraph G where
  Adj x y := x ≠ y ∧ Nat.Prime (orderOf (x * y))
  symm := ⟨fun x y h ↦ ⟨h.1.symm, orderOf_mul_comm_symm x y ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `poeGraph`. -/
theorem poeGraph_def (G : Type*) [Group G] :
    (poeGraph G).Adj = fun x y ↦ x ≠ y ∧ Nat.Prime (orderOf (x * y)) := by rfl

/-- Adjacency characterization for `poeGraph G`. -/
@[simp, grind =]
theorem poeGraph_adj {G : Type*} [Group G] (x y : G) :
    (poeGraph G).Adj x y ↔ x ≠ y ∧ Nat.Prime (orderOf (x * y)) := Iff.rfl

/-- Classical decidability of adjacency in `poeGraph G`. -/
noncomputable scoped instance instDecidableRelPoeGraphAdj {G : Type*} [Group G] :
    DecidableRel (poeGraph G).Adj :=
  fun _ _ ↦ Classical.propDecidable _

/-- Additive counterpart of the Prime Order Element graph `poeAddGraph A` for an additive group `A`:
distinct `x, y : A` are adjacent iff `addOrderOf (x + y)` is prime. -/
def poeAddGraph (A : Type*) [AddGroup A] : SimpleGraph A where
  Adj x y := x ≠ y ∧ Nat.Prime (addOrderOf (x + y))
  symm := ⟨fun x y h ↦ ⟨h.1.symm, addOrderOf_add_comm_symm x y ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `poeAddGraph`. -/
theorem poeAddGraph_def (A : Type*) [AddGroup A] :
    (poeAddGraph A).Adj = fun x y ↦ x ≠ y ∧ Nat.Prime (addOrderOf (x + y)) := by rfl

/-- Adjacency characterization for `poeAddGraph A`. -/
@[simp, grind =]
theorem poeAddGraph_adj {A : Type*} [AddGroup A] (x y : A) :
    (poeAddGraph A).Adj x y ↔ x ≠ y ∧ Nat.Prime (addOrderOf (x + y)) := Iff.rfl

/-- Classical decidability of adjacency in `poeAddGraph A`. -/
noncomputable scoped instance instDecidableRelPoeAddGraphAdj {A : Type*} [AddGroup A] :
    DecidableRel (poeAddGraph A).Adj :=
  fun _ _ ↦ Classical.propDecidable _

/-- A `p`-edge in `poeGraph G`: distinct vertices `x ≠ y` with `orderOf (x * y) = p`. -/
def IsPEdge {G : Type*} [Group G] (p : ℕ) (x y : G) : Prop :=
  x ≠ y ∧ orderOf (x * y) = p

/-- Definitional unfolding of `IsPEdge`. -/
theorem isPEdge_def {G : Type*} [Group G] (p : ℕ) (x y : G) :
    IsPEdge p x y ↔ x ≠ y ∧ orderOf (x * y) = p := Iff.rfl

/-- Characterization of `IsPEdge`. -/
@[simp, grind =]
theorem isPEdge_iff {G : Type*} [Group G] (p : ℕ) (x y : G) :
    IsPEdge p x y ↔ x ≠ y ∧ orderOf (x * y) = p := Iff.rfl

/-- Any `p`-edge with `p.Prime` is an edge of `poeGraph G`. -/
theorem IsPEdge.adj {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) {x y : G}
    (h : IsPEdge p x y) : (poeGraph G).Adj x y :=
  ⟨h.1, h.2 ▸ hp⟩

/-- An additive `p`-edge in `poeAddGraph A`: distinct vertices `x ≠ y` with
`addOrderOf (x + y) = p`. -/
def IsAddPEdge {A : Type*} [AddGroup A] (p : ℕ) (x y : A) : Prop :=
  x ≠ y ∧ addOrderOf (x + y) = p

/-- Definitional unfolding of `IsAddPEdge`. -/
theorem isAddPEdge_def {A : Type*} [AddGroup A] (p : ℕ) (x y : A) :
    IsAddPEdge p x y ↔ x ≠ y ∧ addOrderOf (x + y) = p := Iff.rfl

/-- Characterization of `IsAddPEdge`. -/
@[simp, grind =]
theorem isAddPEdge_iff {A : Type*} [AddGroup A] (p : ℕ) (x y : A) :
    IsAddPEdge p x y ↔ x ≠ y ∧ addOrderOf (x + y) = p := Iff.rfl

/-- Any additive `p`-edge with `p.Prime` is an edge of `poeAddGraph A`. -/
theorem IsAddPEdge.adj {A : Type*} [AddGroup A] {p : ℕ} (hp : p.Prime) {x y : A}
    (h : IsAddPEdge p x y) : (poeAddGraph A).Adj x y :=
  ⟨h.1, h.2 ▸ hp⟩

/-- Symmetry of `IsAddPEdge`. -/
theorem IsAddPEdge.symm {A : Type*} [AddGroup A] {p : ℕ} {x y : A}
    (h : IsAddPEdge p x y) : IsAddPEdge p y x :=
  ⟨h.1.symm, addOrderOf_add_comm_symm x y ▸ h.2⟩

/-- Graph isomorphism between `poeAddGraph A` and `poeGraph (Multiplicative A)`. -/
def poeAddGraphIsoMultiplicative (A : Type*) [AddGroup A] :
    poeAddGraph A ≃g poeGraph (Multiplicative A) where
  toEquiv := Multiplicative.ofAdd
  map_rel_iff' {x y} := by
    rw [poeGraph_adj, poeAddGraph_adj]
    exact and_congr (not_congr Multiplicative.ofAdd.apply_eq_iff_eq) Iff.rfl

@[simp]
theorem poeAddGraphIsoMultiplicative_apply {A : Type*} [AddGroup A] (x : A) :
    poeAddGraphIsoMultiplicative A x = Multiplicative.ofAdd x := by rfl

@[simp]
theorem poeAddGraphIsoMultiplicative_symm_apply {A : Type*} [AddGroup A]
    (y : Multiplicative A) :
    (poeAddGraphIsoMultiplicative A).symm y = Multiplicative.toAdd y := by rfl

/-- A group isomorphism induces a graph isomorphism of POE graphs. -/
def poeGraphIsoOfMulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    poeGraph G ≃g poeGraph H where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    change (poeGraph H).Adj (e x) (e y) ↔ (poeGraph G).Adj x y
    rw [poeGraph_adj, poeGraph_adj]
    exact and_congr e.injective.ne_iff (by rw [← map_mul, e.orderOf_eq])

@[simp]
theorem poeGraphIsoOfMulEquiv_apply {G H : Type*} [Group G] [Group H] (e : G ≃* H) (x : G) :
    poeGraphIsoOfMulEquiv e x = e x := by rfl

@[simp]
theorem poeGraphIsoOfMulEquiv_symm_apply {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (y : H) :
    (poeGraphIsoOfMulEquiv e).symm y = e.symm y := by rfl

/-- An additive group isomorphism induces a graph isomorphism of additive POE graphs. -/
def poeAddGraphIsoOfAddEquiv {A B : Type*} [AddGroup A] [AddGroup B] (e : A ≃+ B) :
    poeAddGraph A ≃g poeAddGraph B where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    change (poeAddGraph B).Adj (e x) (e y) ↔ (poeAddGraph A).Adj x y
    rw [poeAddGraph_adj, poeAddGraph_adj]
    exact and_congr e.injective.ne_iff (by rw [← map_add, e.addOrderOf_eq])

@[simp]
theorem poeAddGraphIsoOfAddEquiv_apply {A B : Type*} [AddGroup A] [AddGroup B]
    (e : A ≃+ B) (x : A) :
    poeAddGraphIsoOfAddEquiv e x = e x := by rfl

@[simp]
theorem poeAddGraphIsoOfAddEquiv_symm_apply {A B : Type*} [AddGroup A] [AddGroup B]
    (e : A ≃+ B) (y : B) :
    (poeAddGraphIsoOfAddEquiv e).symm y = e.symm y := by rfl

/-- An additive group isomorphism induces a graph isomorphism mapping `0` to `0`. -/
theorem poeAddGraphIsoOfAddEquiv_zero {A B : Type*} [AddGroup A] [AddGroup B]
    (e : A ≃+ B) : poeAddGraphIsoOfAddEquiv e 0 = 0 :=
  map_zero e

/-- Inverse of `poeAddGraphIsoOfAddEquiv` maps `0` to `0`. -/
theorem poeAddGraphIsoOfAddEquiv_symm_zero {A B : Type*} [AddGroup A] [AddGroup B]
    (e : A ≃+ B) : (poeAddGraphIsoOfAddEquiv e).symm 0 = 0 :=
  map_zero e.symm

/-- CRT isomorphism `poeAddGraph (ZMod (m * n)) ≃g poeAddGraph (ZMod m × ZMod n)` for coprime
`m` and `n`. -/
def poeAddGraphZModProdIso {m n : ℕ} (h : Nat.Coprime m n) :
    poeAddGraph (ZMod (m * n)) ≃g poeAddGraph (ZMod m × ZMod n) :=
  poeAddGraphIsoOfAddEquiv (ZMod.chineseRemainder h).toAddEquiv

@[simp]
theorem poeAddGraphZModProdIso_apply {m n : ℕ} (h : Nat.Coprime m n) (x : ZMod (m * n)) :
    poeAddGraphZModProdIso h x = ZMod.chineseRemainder h x := by rfl

@[simp]
theorem poeAddGraphZModProdIso_symm_apply {m n : ℕ} (h : Nat.Coprime m n)
    (y : ZMod m × ZMod n) :
    (poeAddGraphZModProdIso h).symm y = (ZMod.chineseRemainder h).symm y := by rfl

/-- CRT isomorphism `poeAddGraphZModProdIso` maps `0` to `0`. -/
theorem poeAddGraphZModProdIso_zero {m n : ℕ} (h : Nat.Coprime m n) :
    poeAddGraphZModProdIso h 0 = 0 := by simp

/-- Inverse CRT isomorphism `poeAddGraphZModProdIso` maps `0` to `0`. -/
theorem poeAddGraphZModProdIso_symm_zero {m n : ℕ} (h : Nat.Coprime m n) :
    (poeAddGraphZModProdIso h).symm 0 = 0 := by simp

/-- Multi-factor CRT isomorphism `poeAddGraph (ZMod (∏ i, a i)) ≃g poeAddGraph (∀ i, ZMod (a i))`
for pairwise coprime moduli `a : ι → ℕ`. -/
noncomputable def poeAddGraphZModPiIso {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (h : Pairwise (Function.onFun Nat.Coprime a)) :
    poeAddGraph (ZMod (∏ i, a i)) ≃g poeAddGraph (∀ i, ZMod (a i)) :=
  poeAddGraphIsoOfAddEquiv (ZMod.prodEquivPi a h).toAddEquiv

@[simp]
theorem poeAddGraphZModPiIso_apply {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (h : Pairwise (Function.onFun Nat.Coprime a)) (x : ZMod (∏ i, a i)) :
    poeAddGraphZModPiIso a h x = ZMod.prodEquivPi a h x := by rfl

@[simp]
theorem poeAddGraphZModPiIso_symm_apply {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (h : Pairwise (Function.onFun Nat.Coprime a)) (y : ∀ i, ZMod (a i)) :
    (poeAddGraphZModPiIso a h).symm y = (ZMod.prodEquivPi a h).symm y := by rfl

/-- Multi-factor CRT isomorphism `poeAddGraphZModPiIso` maps `0` to `0`. -/
theorem poeAddGraphZModPiIso_zero {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (h : Pairwise (Function.onFun Nat.Coprime a)) :
    poeAddGraphZModPiIso a h 0 = 0 := by simp

/-- Inverse multi-factor CRT isomorphism `poeAddGraphZModPiIso` maps `0` to `0`. -/
theorem poeAddGraphZModPiIso_symm_zero {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (h : Pairwise (Function.onFun Nat.Coprime a)) :
    (poeAddGraphZModPiIso a h).symm 0 = 0 := by simp

/-- In `poeGraph G`, `1` is adjacent to `x` iff `Nat.Prime (orderOf x)`. -/
theorem poeGraph_adj_one_iff {G : Type*} [Group G] (x : G) :
    (poeGraph G).Adj 1 x ↔ Nat.Prime (orderOf x) := by
  rw [poeGraph_adj, one_mul]
  refine ⟨fun h ↦ h.2, fun hp ↦ ⟨fun h1 ↦ ?_, hp⟩⟩
  rw [← h1, orderOf_one] at hp
  exact Nat.not_prime_one hp

/-- In `poeAddGraph A`, `0` is adjacent to `x` iff `Nat.Prime (addOrderOf x)`. -/
theorem poeAddGraph_adj_zero_iff {A : Type*} [AddGroup A] (x : A) :
    (poeAddGraph A).Adj 0 x ↔ Nat.Prime (addOrderOf x) := by
  rw [poeAddGraph_adj, zero_add]
  refine ⟨fun h ↦ h.2, fun hp ↦ ⟨fun h0 ↦ ?_, hp⟩⟩
  rw [← h0, addOrderOf_zero] at hp
  exact Nat.not_prime_one hp

/-- In an abelian group, `x` and `y` are adjacent iff `x⁻¹` and `y⁻¹` are adjacent. -/
theorem poeGraph_adj_inv_iff {G : Type*} [CommGroup G] (x y : G) :
    (poeGraph G).Adj x⁻¹ y⁻¹ ↔ (poeGraph G).Adj x y := by
  simp only [poeGraph_adj, ne_eq, inv_inj, ← mul_inv, orderOf_inv]

/-- In an additive abelian group, `x` and `y` are adjacent iff `-x` and `-y` are adjacent. -/
theorem poeAddGraph_adj_neg_iff {A : Type*} [AddCommGroup A] (x y : A) :
    (poeAddGraph A).Adj (-x) (-y) ↔ (poeAddGraph A).Adj x y := by
  simp only [poeAddGraph_adj, ne_eq, neg_inj, ← neg_add, addOrderOf_neg]

/-- Graph isomorphisms preserve vertex degrees in finite simple graphs. -/
theorem iso_degree_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) :
    G.degree v = H.degree (e v) := by
  classical
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  exact Finset.card_equiv e.toEquiv
    (fun w ↦ by simp [SimpleGraph.mem_neighborFinset, e.map_rel_iff])

/-- In a finite simple graph `G`, the degree of `v` in its induced connected component graph
`C.toSimpleGraph` equals its degree in `G`. -/
theorem degree_connectedComponent_toSimpleGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : G.ConnectedComponent) [C.toSimpleGraph.LocallyFinite] (v : C) :
    C.toSimpleGraph.degree v = G.degree v.1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr
    { toFun := fun w ↦ ⟨w.1.1, w.2⟩
      invFun := fun z ↦ ⟨⟨z.1, C.mem_supp_of_adj_mem_supp v.2 z.2⟩, z.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

end PoeDefinitions

/-! ### 2. Preliminary Algebraic Theorems (Sections 1–2) -/

section AlgebraPreliminaries

/-- **Fundamental Theorem of Finitely Generated Abelian Groups** in invariant-factor form: every
finitely generated additive abelian group `G` is isomorphic to `(Fin r →₀ ℤ) × ∏ i, ZMod d[i]` for
some `r : ℕ` and invariant-factor chain `1 < d₁ ∣ ⋯ ∣ dₖ`. -/
theorem fundamental_theorem_fg_addCommGroup (G : Type*) [AddCommGroup G] [AddGroup.FG G] :
    ∃ (r : ℕ) (d : List ℕ), AddCommGroup.IsInvariantFactorChain d ∧
      Nonempty (G ≃+ (Fin r →₀ ℤ) × ∀ i : Fin d.length, ZMod d[i]) := by
  classical
  obtain ⟨r, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let T := DirectSum ι (fun i ↦ ZMod (p i ^ e i))
  have : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  have : Finite T := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  obtain ⟨g⟩ := AddCommGroup.nonempty_addEquiv_invariantFactors T
  exact ⟨r, AddCommGroup.invariantFactors T, AddCommGroup.isInvariantFactorChain_invariantFactors T,
    ⟨f.trans ((AddEquiv.refl _).prodCongr g)⟩⟩

/-- **Fundamental Theorem of Finite Abelian Groups** in invariant-factor form: every finite
additive abelian group `G` is isomorphic to `∏ i, ZMod d[i]` for an invariant-factor chain
`1 < d₁ ∣ ⋯ ∣ dₖ`. -/
theorem fundamental_theorem_finite_addCommGroup (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ d : List ℕ, AddCommGroup.IsInvariantFactorChain d ∧
      Nonempty (G ≃+ ∀ i : Fin d.length, ZMod d[i]) :=
  ⟨AddCommGroup.invariantFactors G, AddCommGroup.isInvariantFactorChain_invariantFactors G,
    AddCommGroup.nonempty_addEquiv_invariantFactors G⟩

/-- Repaired coprime form of `lcm_lemma`: for commuting elements of finite coprime order,
`orderOf (x * y) = Nat.lcm (orderOf x) (orderOf y)`. -/
theorem orderOf_mul_eq_lcm_of_coprime {G : Type*} [Monoid G] {x y : G}
    (hxy : Commute x y) (hcop : Nat.Coprime (orderOf x) (orderOf y)) :
    orderOf (x * y) = Nat.lcm (orderOf x) (orderOf y) := by
  rw [hxy.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hcop.lcm_eq_mul]

/-- Additive repaired coprime form of `lcm_lemma`. -/
theorem addOrderOf_add_eq_lcm_of_coprime {A : Type*} [AddMonoid A] {x y : A}
    (hxy : AddCommute x y) (hcop : Nat.Coprime (addOrderOf x) (addOrderOf y)) :
    addOrderOf (x + y) = Nat.lcm (addOrderOf x) (addOrderOf y) := by
  rw [hxy.addOrderOf_add_eq_mul_addOrderOf_of_coprime hcop, hcop.lcm_eq_mul]

private lemma orderOf_mul_eq_of_prime_pow_lt {G : Type*} [Monoid G] {x y : G}
    (hxy : Commute x y) {p a b : ℕ} (hp : p.Prime)
    (hx : orderOf x = p ^ a) (hy : orderOf y = p ^ b) (hab : a < b) :
    orderOf (x * y) = p ^ b := by
  have hy_fin : IsOfFinOrder y := orderOf_pos_iff.mp (hy ▸ pow_pos hp.pos b)
  rw [← hy]
  refine hxy.orderOf_mul_eq_right_of_forall_prime_mul_dvd hy_fin fun q hq hqdvd ↦ ?_
  rw [hx] at hqdvd ⊢
  have hqp : q = p := by
    have hq_dvd_p : q ∣ p := hq.dvd_of_dvd_pow hqdvd
    exact (hp.eq_one_or_self_of_dvd q hq_dvd_p).resolve_left hq.ne_one
  rw [hqp, ← _root_.pow_succ', hy]
  exact Nat.pow_dvd_pow p hab

/-- Repaired distinct-exponent $p$-group form of `lcm_lemma`: for commuting elements of distinct
prime-power orders `p ^ a` and `p ^ b` (`a ≠ b`), `orderOf (x * y) = p ^ max a b = lcm`. -/
theorem orderOf_mul_eq_lcm_of_prime_pow_ne {G : Type*} [Monoid G] {x y : G}
    (hxy : Commute x y) {p a b : ℕ} (hp : p.Prime)
    (hx : orderOf x = p ^ a) (hy : orderOf y = p ^ b) (hab : a ≠ b) :
    orderOf (x * y) = Nat.lcm (orderOf x) (orderOf y) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [orderOf_mul_eq_of_prime_pow_lt hxy hp hx hy hlt, hx, hy,
      Nat.lcm_eq_right (Nat.pow_dvd_pow p hlt.le)]
  · rw [hxy.eq, orderOf_mul_eq_of_prime_pow_lt hxy.symm hp hy hx hgt, hx, hy,
      Nat.lcm_eq_left (Nat.pow_dvd_pow p hgt.le)]

/-- Additive repaired distinct-exponent $p$-group form of `lcm_lemma`. -/
theorem addOrderOf_add_eq_lcm_of_prime_pow_ne {A : Type*} [AddMonoid A] {x y : A}
    (hxy : AddCommute x y) {p a b : ℕ} (hp : p.Prime)
    (hx : addOrderOf x = p ^ a) (hy : addOrderOf y = p ^ b) (hab : a ≠ b) :
    addOrderOf (x + y) = Nat.lcm (addOrderOf x) (addOrderOf y) := by
  have hx' : orderOf (Multiplicative.ofAdd x) = p ^ a := by
    simpa [orderOf_ofAdd_eq_addOrderOf] using hx
  have hy' : orderOf (Multiplicative.ofAdd y) = p ^ b := by
    simpa [orderOf_ofAdd_eq_addOrderOf] using hy
  have hxy' : Commute (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) := hxy
  have hmul := orderOf_mul_eq_lcm_of_prime_pow_ne hxy' hp hx' hy' hab
  rw [← ofAdd_add, orderOf_ofAdd_eq_addOrderOf, orderOf_ofAdd_eq_addOrderOf,
    orderOf_ofAdd_eq_addOrderOf] at hmul
  exact hmul

/-- In an additive $p$-group, if two nonzero vertices are adjacent in `poeAddGraph A`, then their
orders are equal (preliminary form of `same-order-lemma`). -/
theorem addOrderOf_eq_of_poeAddGraph_adj_of_isAddPGroup {p : ℕ} {A : Type*} [AddCommGroup A]
    (hp : p.Prime) (hA : IsAddPGroup p A) {x y : A} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hadj : (poeAddGraph A).Adj x y) :
    addOrderOf x = addOrderOf y := by
  obtain ⟨_, hp_xy⟩ := hadj
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := hA.exists_addOrderOf_eq_pow x
  obtain ⟨b, hb⟩ := hA.exists_addOrderOf_eq_pow y
  by_contra hne
  have hab : a ≠ b := fun h ↦ hne (ha.trans (h ▸ hb.symm))
  have hlcm := addOrderOf_add_eq_lcm_of_prime_pow_ne (AddCommute.all x y) hp ha hb hab
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · rw [pow_zero, AddMonoid.addOrderOf_eq_one_iff] at ha; exact absurd ha hx0
    · exact hpos
  have hb_pos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | hpos
    · rw [pow_zero, AddMonoid.addOrderOf_eq_one_iff] at hb; exact absurd hb hy0
    · exact hpos
  have hpow : addOrderOf (x + y) = p ^ max a b := by
    rw [hlcm, ha, hb]
    rcases le_or_gt a b with hle | hgt
    · rw [max_eq_right hle, Nat.lcm_eq_right (Nat.pow_dvd_pow p hle)]
    · rw [max_eq_left hgt.le, Nat.lcm_eq_left (Nat.pow_dvd_pow p hgt.le)]
  have hmax2 : 2 ≤ max a b := by omega
  have hnotp : ¬ Nat.Prime (addOrderOf (x + y)) := by
    rw [hpow]
    intro hp2
    have h1 := hp2.eq_one_or_self_of_dvd p (dvd_pow_self p (by omega))
    rcases h1 with hp1 | hpeq
    · exact hp.ne_one hp1
    · have : p ^ 1 = p ^ max a b := by simpa using hpeq
      have hinj := Nat.pow_right_injective hp.two_le this
      omega
  exact hnotp hp_xy

end AlgebraPreliminaries

/-! ### 3. Commuting Diagonalizable Matrices (`commuting_matrix_eigenvalues`) -/

section CommutingEigenvalues

private lemma equiv_perm_of_map_univ_eq {n α : Type*} [Fintype n]
    {f g : n → α} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Equiv.Perm n, ∀ i, g (σ i) = f i := by
  classical
  have hcard (a : α) :
      Fintype.card {i : n // f i = a} = Fintype.card {j : n // g j = a} := by
    simp only [Fintype.card_subtype, Finset.card_def, Finset.filter_val]
    have hc := congrArg (Multiset.count a) h
    simp only [Multiset.count_map] at hc
    simpa [eq_comm] using hc
  let e (a : α) : {i : n // f i = a} ≃ {j : n // g j = a} := Fintype.equivOfCardEq (hcard a)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)), fun i ↦ ?_⟩
  exact (e (f i) ⟨i, rfl⟩).2

private lemma exists_simultaneous_eigenbasis {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {A B : Matrix n n K} (hA : A.IsDiagonalizable) (hB : B.IsDiagonalizable)
    (hAB : Commute A B) :
    ∃ (b : Module.Basis n K (n → K)) (lam mu : n → K),
      (∀ i, A *ᵥ b i = lam i • b i) ∧ (∀ i, B *ᵥ b i = mu i • b i) := by
  classical
  let φ : Module.End K (n → K) := Matrix.toLin' A
  let ψ : Module.End K (n → K) := Matrix.toLin' B
  have hφ : φ.IsDiagonalizable := Matrix.isDiagonalizable_iff_isDiagonalizable_toLin'.mp hA
  have hψ : ψ.IsDiagonalizable := Matrix.isDiagonalizable_iff_isDiagonalizable_toLin'.mp hB
  have hIntA : DirectSum.IsInternal φ.eigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      φ.eigenspaces_iSupIndep (Module.End.isDiagonalizable_iff.mp hφ)
  have hcom : φ ∘ₗ ψ = ψ ∘ₗ φ := by
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hAB.eq]
  have hinv (α : K) : ∀ x ∈ φ.eigenspace α, ψ x ∈ φ.eigenspace α := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have hxy := LinearMap.congr_fun hcom x
    simp only [LinearMap.comp_apply] at hxy
    rw [hxy, hx, map_smul]
  let ψr (α : K) : Module.End K (φ.eigenspace α) := ψ.restrict (hinv α)
  have hψ_rest (α : K) : Module.End.IsDiagonalizable (ψr α) :=
    hψ.restrict (hinv α)
  have hIntB (α : K) : DirectSum.IsInternal (ψr α).eigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (ψr α).eigenspaces_iSupIndep (Module.End.isDiagonalizable_iff.mp (hψ_rest α))
  let bSub := fun α : K ↦
    (hIntB α).collectedBasis (fun β : K ↦ Module.Basis.ofVectorSpace K ((ψr α).eigenspace β))
  let b₀ := hIntA.collectedBasis bSub
  let e := b₀.indexEquiv (Pi.basisFun K n)
  let b := b₀.reindex e
  refine ⟨b, fun i ↦ (e.symm i).1, fun i ↦ (e.symm i).2.1, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hmem : b i ∈ φ.eigenspace (e.symm i).1 := by
      rw [Module.Basis.reindex_apply]
      exact hIntA.collectedBasis_mem bSub (e.symm i)
    exact Module.End.mem_eigenspace_iff.mp hmem
  · have hmemB : bSub (e.symm i).1 (e.symm i).2 ∈
        (ψr (e.symm i).1).eigenspace (e.symm i).2.1 :=
      (hIntB (e.symm i).1).collectedBasis_mem _ (e.symm i).2
    have heq : ψr (e.symm i).1 (bSub (e.symm i).1 (e.symm i).2) =
        (e.symm i).2.1 • bSub (e.symm i).1 (e.symm i).2 :=
      Module.End.mem_eigenspace_iff.mp hmemB
    have hval := congrArg Subtype.val heq
    have hb_eq : b i = (bSub (e.symm i).1 (e.symm i).2 : n → K) := by
      rw [Module.Basis.reindex_apply]
      exact congrFun (hIntA.collectedBasis_coe bSub) (e.symm i)
    rw [← Matrix.toLin'_apply, hb_eq]
    exact hval

private lemma charpoly_eq_prod_of_basis {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (M : Matrix n n K) (b : Module.Basis n K (n → K)) (d : n → K)
    (h : ∀ i, M *ᵥ b i = d i • b i) :
    M.charpoly = ∏ i : n, (Polynomial.X - Polynomial.C (d i)) := by
  let e : (n → K) ≃ₗ[K] (n → K) := b.equiv (Pi.basisFun K n) (Equiv.refl n)
  have hconj : e.conj M.toLin' = (Matrix.diagonal d).toLin' := by
    refine (Pi.basisFun K n).ext fun i ↦ ?_
    have hesymm : e.symm (Pi.basisFun K n i) = b i := by
      rw [Module.Basis.equiv_symm, Equiv.refl_symm, Module.Basis.equiv_apply, Equiv.refl_apply]
    have heb : e (b i) = Pi.basisFun K n i := by
      rw [Module.Basis.equiv_apply, Equiv.refl_apply]
    rw [LinearEquiv.conj_apply_apply, hesymm, Matrix.toLin'_apply, h i, map_smul, heb,
      Matrix.toLin'_apply]
    ext j
    by_cases hij : j = i <;> simp [Pi.basisFun_apply, Matrix.mulVec_single, hij]
  have horb : Matrix.diagonal d ∈ MulAction.orbit (ConjAct (GL n K)) M :=
    Matrix.mem_orbit_conjAct_iff_exists_linearEquiv_conj.mpr ⟨e, hconj⟩
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp horb
  have hgu : (g.ofConjAct : Matrix n n K) * M * (g.ofConjAct : Matrix n n K)⁻¹ =
      Matrix.diagonal d := by
    simpa [ConjAct.units_smul_def, Matrix.coe_units_inv] using hg
  have hcp := Matrix.charpoly_units_conj g.ofConjAct M
  rw [hgu, Matrix.charpoly_diagonal] at hcp
  exact hcp.symm

private lemma prod_X_sub_C_roots_eq {n K : Type*} [Fintype n] [Field K] (d : n → K) :
    (∏ i : n, (Polynomial.X - Polynomial.C (d i))).roots = Finset.univ.val.map d := by
  classical
  rw [Polynomial.roots_prod _ Finset.univ
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp [Polynomial.roots_X_sub_C, Multiset.bind_singleton]

/-- **Commuting diagonalizable matrices eigenvalue-sum theorem** (Horn–Johnson, Chapter 1):
if `A, B : Matrix n n K` are commuting diagonalizable matrices over a field `K` whose characteristic
polynomials split with eigenvalue enumerations `lam, mu : n → K`, then there exists a permutation
`σ : Equiv.Perm n` such that `(A + B).charpoly = ∏ i, (X - C (lam i + mu (σ i)))`. -/
theorem commuting_matrix_eigenvalues {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {A B : Matrix n n K} (hA : A.IsDiagonalizable) (hB : B.IsDiagonalizable)
    (hAB : Commute A B) (lam mu : n → K)
    (hlam : A.charpoly = ∏ i : n, (Polynomial.X - Polynomial.C (lam i)))
    (hmu : B.charpoly = ∏ i : n, (Polynomial.X - Polynomial.C (mu i))) :
    ∃ σ : Equiv.Perm n,
      (A + B).charpoly = ∏ i : n, (Polynomial.X - Polynomial.C (lam i + mu (σ i))) := by
  classical
  obtain ⟨b, lam', mu', hAb, hBb⟩ := exists_simultaneous_eigenbasis hA hB hAB
  have hABb : ∀ i, (A + B) *ᵥ b i = (lam' i + mu' i) • b i := fun i ↦ by
    rw [Matrix.add_mulVec, hAb i, hBb i, add_smul]
  have hcharA := charpoly_eq_prod_of_basis A b lam' hAb
  have hcharB := charpoly_eq_prod_of_basis B b mu' hBb
  have hcharAB := charpoly_eq_prod_of_basis (A + B) b (fun i ↦ lam' i + mu' i) hABb
  have hrA : Finset.univ.val.map lam' = Finset.univ.val.map lam := by
    rw [← prod_X_sub_C_roots_eq, ← prod_X_sub_C_roots_eq, ← hcharA, hlam]
  have hrB : Finset.univ.val.map mu' = Finset.univ.val.map mu := by
    rw [← prod_X_sub_C_roots_eq, ← prod_X_sub_C_roots_eq, ← hcharB, hmu]
  obtain ⟨τ₁, hτ₁⟩ := equiv_perm_of_map_univ_eq hrA
  obtain ⟨τ₂, hτ₂⟩ := equiv_perm_of_map_univ_eq hrB
  refine ⟨τ₂ * τ₁⁻¹, ?_⟩
  rw [hcharAB]
  refine Finset.prod_equiv τ₁ (fun _ ↦ by simp) fun i _ ↦ ?_
  have h1 : lam' i = lam (τ₁ i) := (hτ₁ i).symm
  have h2 : mu' i = mu (τ₂ i) := (hτ₂ i).symm
  have hinv : τ₁⁻¹ (τ₁ i) = i := by
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  simp only [Equiv.Perm.mul_apply, hinv, h1, h2]

/-- Real Hermitian matrices are `Matrix.IsDiagonalizable` over `ℝ`. -/
theorem isDiagonalizable_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) : A.IsDiagonalizable := by
  let e : EuclideanSpace ℝ n ≃ₗ[ℝ] (n → ℝ) := WithLp.linearEquiv 2 ℝ (n → ℝ)
  let b : Module.Basis n ℝ (n → ℝ) := hA.eigenvectorBasis.toBasis.map e
  refine Matrix.isDiagonalizable_iff_exists_basis.mpr ⟨b, hA.eigenvalues, fun i ↦ ?_⟩
  have hev := hA.mulVec_eigenvectorBasis i
  simpa [b, e] using hev

/-- Hermitian real specialization of `commuting_matrix_eigenvalues` in terms of `charpoly.roots`. -/
theorem commuting_isHermitian_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : Commute A B)
    (lam mu : n → ℝ)
    (hlam : A.charpoly = ∏ i : n, (Polynomial.X - Polynomial.C (lam i)))
    (hmu : B.charpoly = ∏ i : n, (Polynomial.X - Polynomial.C (mu i))) :
    ∃ σ : Equiv.Perm n,
      (A + B).charpoly = ∏ i : n, (Polynomial.X - Polynomial.C (lam i + mu (σ i))) :=
  commuting_matrix_eigenvalues (isDiagonalizable_of_isHermitian hA)
    (isDiagonalizable_of_isHermitian hB) hAB lam mu hlam hmu

end CommutingEigenvalues

/-! ### 4. Disjoint-Union Graph Decompositions, Spectra, and Component Counting -/

section ComponentDecomposition

/-- If a finite graph `G` is partitioned along `e : V ≃ Σ i, W i` with no inter-fiber edges and
fiberwise adjacency matching `H i`, its adjacency characteristic polynomial factors as
`∏ i, χ(H i)`. -/
theorem charpoly_adjMatrix_of_fiberIso {V ι R : Type*} {W : ι → Type*}
    [Fintype V] [DecidableEq V] [Fintype ι]
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (H i).Adj]
    (e : V ≃ Σ i, W i)
    (hwithin : ∀ u v, G.Adj u v → (e u).1 = (e v).1)
    (hwithin' : ∀ i (w₁ w₂ : W i), G.Adj (e.symm ⟨i, w₁⟩) (e.symm ⟨i, w₂⟩) ↔ (H i).Adj w₁ w₂) :
    (G.adjMatrix R).charpoly = ∏ i : ι, ((H i).adjMatrix R).charpoly := by
  classical
  have hcm : ((G.adjMatrix R).charmatrix).reindex e e =
      Matrix.blockDiagonal' (fun i ↦ ((H i).adjMatrix R).charmatrix) := by
    ext ⟨i, w₁⟩ ⟨j, w₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceDIte]
      by_cases hw : w₁ = w₂
      · subst hw
        simp [Matrix.charmatrix_apply_eq]
      · have hne : e.symm ⟨i, w₁⟩ ≠ e.symm ⟨i, w₂⟩ := by
          intro h
          exact hw (eq_of_heq (Sigma.mk.inj (e.symm.injective h)).2)
        simp [Matrix.charmatrix_apply_ne, hw, hne, SimpleGraph.adjMatrix_apply, hwithin']
    · simp only [hij, ↓reduceDIte]
      have hne : e.symm ⟨i, w₁⟩ ≠ e.symm ⟨j, w₂⟩ := by
        intro h
        exact hij (Sigma.mk.inj (e.symm.injective h)).1
      have hnadj : ¬ G.Adj (e.symm ⟨i, w₁⟩) (e.symm ⟨j, w₂⟩) := by
        intro hadj
        have heq := hwithin _ _ hadj
        simp only [Equiv.apply_symm_apply] at heq
        exact hij heq
      simp [Matrix.charmatrix_apply_ne, hne, SimpleGraph.adjMatrix_apply, hnadj]
  rw [← Matrix.charpoly_reindex e (G.adjMatrix R)]
  change (((G.adjMatrix R).reindex e e).charmatrix).det = _
  have hreindex_cm : ((G.adjMatrix R).reindex e e).charmatrix =
      ((G.adjMatrix R).charmatrix).reindex e e := by
    ext u v
    by_cases huv : u = v <;> simp [Matrix.charmatrix, huv]
  rw [hreindex_cm, hcm, Matrix.det_blockDiagonal']
  rfl

/-- Real adjacency spectrum multiset factorization over a fiber isomorphism. -/
theorem spectrumMultiset_of_fiberIso {V ι : Type*} {W : ι → Type*}
    [Fintype V] [DecidableEq V] [Fintype ι]
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (H i).Adj]
    (e : V ≃ Σ i, W i)
    (hwithin : ∀ u v, G.Adj u v → (e u).1 = (e v).1)
    (hwithin' : ∀ i (w₁ w₂ : W i), G.Adj (e.symm ⟨i, w₁⟩) (e.symm ⟨i, w₂⟩) ↔ (H i).Adj w₁ w₂) :
    G.spectrumMultiset = ∑ i : ι, (H i).spectrumMultiset := by
  simp only [SimpleGraph.spectrumMultiset_def]
  rw [charpoly_adjMatrix_of_fiberIso G H e hwithin hwithin',
    Polynomial.roots_prod _ Finset.univ
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Matrix.charpoly_monic _).ne_zero)]
  rfl

/-- If `S : Set V` is nonempty, induces a connected subgraph of `G`, and is closed under adjacency
in `G`, then `S` equals `C.supp` for the connected component `C` of any element `x ∈ S`. -/
theorem connectedComponent_supp_eq_of_closed {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hconn : (G.induce S).Connected) (hclosed : ∀ ⦃u v⦄, u ∈ S → G.Adj u v → v ∈ S)
    {x : V} (hx : x ∈ S) :
    (G.connectedComponentMk x).supp = S := by
  ext y
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  refine ⟨fun hr ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨w⟩ := hr
    have aux : ∀ {a b : V} (p : G.Walk a b), b ∈ S → a ∈ S := by
      intro a b p
      induction p with
      | nil => exact fun h ↦ h
      | @cons a c b hadj _ ih => exact fun hb ↦ hclosed (ih hb) hadj.symm
    exact aux w hx
  · exact (hconn.preconnected ⟨y, hy⟩ ⟨x, hx⟩).map (SimpleGraph.Embedding.induce S).toHom

/-- Isomorphism between `(G.connectedComponentMk x).toSimpleGraph` and `G.induce S` when
`S` is closed and induces a connected subgraph. -/
def connectedComponentToSimpleGraphIsoOfClosed {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hconn : (G.induce S).Connected) (hclosed : ∀ ⦃u v⦄, u ∈ S → G.Adj u v → v ∈ S)
    {x : V} (hx : x ∈ S) :
    (G.connectedComponentMk x).toSimpleGraph ≃g G.induce S where
  toEquiv :=
    { toFun := fun u ↦ ⟨u.1, by
        rw [← connectedComponent_supp_eq_of_closed hconn hclosed hx]; exact u.2⟩
      invFun := fun u ↦ ⟨u.1, by
        change u.1 ∈ (G.connectedComponentMk x).supp
        rw [connectedComponent_supp_eq_of_closed hconn hclosed hx]
        exact u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

/-- Component counting lemma: if `T : Finset V` is a finite union of connected components each of
exact cardinality `m > 0`, then `m ∣ T.card` and the number of connected components meeting `T` is
`T.card / m`. -/
theorem ncard_components_of_closed_uniform_card {V : Type*} [Finite V]
    {G : SimpleGraph V} (T : Finset V) (m : ℕ) (hm : 0 < m)
    (hclosed : ∀ u ∈ T, ∀ v, G.Adj u v → v ∈ T)
    (hcard : ∀ u ∈ T, Nat.card (G.connectedComponentMk u) = m) :
    m ∣ T.card ∧
      Nat.card {c : G.ConnectedComponent // ∃ u ∈ T, G.connectedComponentMk u = c} =
        T.card / m := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let K : Finset G.ConnectedComponent := Finset.image G.connectedComponentMk T
  have hmem_T : ∀ {u v : V}, u ∈ T → G.Reachable u v → v ∈ T := by
    intro u v hu ⟨w⟩
    induction w with
    | nil => exact hu
    | @cons a b c hadj _ ih => exact ih (hclosed a hu b hadj)
  have hfiber (c : G.ConnectedComponent) (hc : c ∈ K) :
      (T.filter fun u ↦ G.connectedComponentMk u = c).card = m := by
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hc
    have hEq : (T.filter fun u ↦ G.connectedComponentMk u = G.connectedComponentMk u₀).card =
        Fintype.card (G.connectedComponentMk u₀) := by
      refine Finset.card_bij (fun u hu ↦ ⟨u, ?_⟩) ?_ ?_ ?_
      · change u ∈ (G.connectedComponentMk u₀).supp
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        exact (Finset.mem_filter.mp hu).2
      · intro u _
        exact Finset.mem_univ _
      · intro u₁ _ u₂ _ h
        exact congrArg Subtype.val h
      · rintro ⟨v, hv⟩ _
        have hr : G.Reachable u₀ v := by
          change v ∈ (G.connectedComponentMk u₀).supp at hv
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
            at hv
          exact hv.symm
        refine ⟨v, Finset.mem_filter.mpr ⟨hmem_T hu₀ hr, ?_⟩, rfl⟩
        exact SimpleGraph.ConnectedComponent.sound hr.symm
    rw [hEq, ← Nat.card_eq_fintype_card, hcard u₀ hu₀]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk)
    (s := T) (t := K) (fun u hu ↦ Finset.mem_image_of_mem _ hu)
  have hKmul : T.card = K.card * m := by
    rw [hsum]
    have hc := Finset.sum_congr rfl fun c hc ↦ hfiber c hc
    rw [hc, Finset.sum_const, smul_eq_mul]
  have hKeq : Nat.card {c : G.ConnectedComponent // ∃ u ∈ T, G.connectedComponentMk u = c} =
      K.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext c
    simp [K]
  rw [hKeq, hKmul]
  exact ⟨⟨K.card, mul_comm K.card m⟩, (Nat.mul_div_cancel K.card hm).symm⟩

/-- Predicate-filter variant of `ncard_components_of_closed_uniform_card`: if `P : V → Prop` is
adjacency-closed and every component meeting `P` has cardinality `m > 0`, then `m` divides the
number of vertices satisfying `P`, and that quotient equals the number of such components. -/
theorem ncard_components_of_pred_uniform_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : V → Prop) [DecidablePred P] (m : ℕ) (hm : 0 < m)
    (hclosed : ∀ u, P u → ∀ v, G.Adj u v → P v)
    (hcard : ∀ u, P u → Nat.card (G.connectedComponentMk u) = m) :
    m ∣ (Finset.univ.filter P).card ∧
      Nat.card {c : G.ConnectedComponent // ∃ u, P u ∧ G.connectedComponentMk u = c} =
        (Finset.univ.filter P).card / m := by
  let T := Finset.univ.filter P
  have hc := ncard_components_of_closed_uniform_card T m hm
    (fun u hu v hadj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hclosed u (Finset.mem_filter.mp hu).2 v hadj⟩)
    (fun u hu ↦ hcard u (Finset.mem_filter.mp hu).2)
  have heq : {c : G.ConnectedComponent // ∃ u ∈ T, G.connectedComponentMk u = c} ≃
      {c : G.ConnectedComponent // ∃ u, P u ∧ G.connectedComponentMk u = c} :=
    { toFun := fun ⟨c, hc'⟩ ↦ ⟨c, by
        obtain ⟨u, hu, rfl⟩ := hc'; exact ⟨u, (Finset.mem_filter.mp hu).2, rfl⟩⟩
      invFun := fun ⟨c, hc'⟩ ↦ ⟨c, by
        obtain ⟨u, hu, rfl⟩ := hc'
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact ⟨hc.1, by rw [← Nat.card_congr heq, hc.2]⟩

end ComponentDecomposition

/-! ### 5. Cyclic $p$-Power Order Counting in `ZMod` -/

section ZModOrders

/-- In `ZMod n` (`[NeZero n]`), for `d ∣ n`, the number of elements of additive order `d` equals
`φ(d)`. -/
theorem card_filter_addOrderOf_zmod_eq_totient {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    (Finset.univ.filter fun x : ZMod n ↦ addOrderOf x = d).card = Nat.totient d := by
  have hd' : d ∣ Fintype.card (Multiplicative (ZMod n)) := by simpa using hd
  have hcyc : IsCyclic (Multiplicative (ZMod n)) := isCyclic_multiplicative_iff.mpr inferInstance
  have heq := IsCyclic.card_orderOf_eq_totient (α := Multiplicative (ZMod n)) hd'
  have hfilt : (Finset.univ.filter fun a : Multiplicative (ZMod n) ↦ orderOf a = d).card =
      (Finset.univ.filter fun x : ZMod n ↦ addOrderOf x = d).card := by
    refine Finset.card_bij (fun a _ ↦ a.toAdd) (fun a ha ↦ ?_)
      (fun _ _ _ _ h ↦ h) (fun x hx ↦ ⟨Multiplicative.ofAdd x, ?_, rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [← orderOf_ofAdd_eq_addOrderOf, ofAdd_toAdd]
      exact ha
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [orderOf_ofAdd_eq_addOrderOf]
      exact hx
  rw [← hfilt, heq]

/-- In `ZMod (p ^ n)` (`[Fact p.Prime]`, `k ≤ n`), `#{x : ZMod (p ^ n) | p ^ k • x = 0} = p ^ k`. -/
theorem card_filter_prime_pow_nsmul_eq_zero_zmod {p n k : ℕ} [hp : Fact p.Prime] (hk : k ≤ n) :
    (Finset.univ.filter fun x : ZMod (p ^ n) ↦ p ^ k • x = 0).card = p ^ k := by
  have hsub : ∀ x : ZMod (p ^ n), p ^ k • x = 0 ↔ addOrderOf x ∣ p ^ k :=
    fun x ↦ addOrderOf_dvd_iff_nsmul_eq_zero.symm
  have hpart :
      ∑ d ∈ (p ^ k).divisors, (Finset.univ.filter fun x : ZMod (p ^ n) ↦ addOrderOf x = d).card =
        (Finset.univ.filter fun x : ZMod (p ^ n) ↦ addOrderOf x ∣ p ^ k).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Nat.mem_divisors, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun ⟨d, ⟨hd, _⟩, hx⟩ ↦ hx ▸ hd,
        fun hx ↦ ⟨addOrderOf x, ⟨hx, pow_ne_zero k hp.out.ne_zero⟩, rfl⟩⟩
    · intro d₁ _ d₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  have hfilter : (Finset.univ.filter fun x : ZMod (p ^ n) ↦ p ^ k • x = 0).card =
      (Finset.univ.filter fun x : ZMod (p ^ n) ↦ addOrderOf x ∣ p ^ k).card := by
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hsub x
  rw [hfilter, ← hpart]
  have hsum :
      ∑ d ∈ (p ^ k).divisors, (Finset.univ.filter fun x : ZMod (p ^ n) ↦ addOrderOf x = d).card =
      ∑ d ∈ (p ^ k).divisors, Nat.totient d := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ p ^ k := (Nat.mem_divisors.mp hd).1
    exact card_filter_addOrderOf_zmod_eq_totient (hd_dvd.trans (Nat.pow_dvd_pow p hk))
  rw [hsum, Nat.sum_totient]

/-- In `ZMod (p ^ n)` (`p.Prime`, `1 ≤ n`), `addOrderOf x = p ↔ x ≠ 0 ∧ p • x = 0`. -/
theorem addOrderOf_eq_prime_iff_zmod {p n : ℕ} (hp : p.Prime) (x : ZMod (p ^ n)) :
    addOrderOf x = p ↔ x ≠ 0 ∧ p • x = 0 := by
  refine ⟨fun h ↦ ⟨fun hx0 ↦ ?_, addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h])⟩,
    fun ⟨hx0, hpx⟩ ↦ ?_⟩
  · rw [hx0, addOrderOf_zero] at h
    exact hp.ne_one h.symm
  · have hdvd : addOrderOf x ∣ p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpx
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hx0
    · exact hp'

/-- In `ZMod (2 ^ n)` (`1 ≤ n`), the unique element of order `2` is `(2 ^ (n - 1) : ℕ)`. -/
theorem addOrderOf_eq_two_zmod_two_pow_iff {n : ℕ} (hn : 1 ≤ n) (x : ZMod (2 ^ n)) :
    addOrderOf x = 2 ↔ x = ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) := by
  have hcard : (Finset.univ.filter fun y : ZMod (2 ^ n) ↦ addOrderOf y = 2).card = 1 := by
    rw [card_filter_addOrderOf_zmod_eq_totient (by simpa using Nat.pow_dvd_pow 2 hn)]
    rfl
  have hex : addOrderOf ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) = 2 := by
    rw [ZMod.addOrderOf_coe _ (pow_ne_zero n two_ne_zero)]
    have hdvd : 2 ^ (n - 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 (Nat.sub_le n 1)
    rw [Nat.gcd_eq_right hdvd, show 2 ^ n = 2 ^ (n - 1) * 2 by
      rw [← pow_succ, Nat.sub_add_cancel hn], Nat.mul_div_cancel_left _ (pow_pos two_pos _)]
  rw [Finset.card_eq_one] at hcard
  obtain ⟨y, hy⟩ := hcard
  have hy_eq : ∀ z : ZMod (2 ^ n), addOrderOf z = 2 ↔ z = y := fun z ↦ by
    have hz : z ∈ Finset.univ.filter (fun w : ZMod (2 ^ n) ↦ addOrderOf w = 2) ↔ z = y := by
      rw [hy, Finset.mem_singleton]
    simpa using hz
  have hgen := (hy_eq ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n))).mp hex
  simpa [hgen] using hy_eq x

/-- In `ZMod (2 ^ n)` (`1 ≤ n`), `2 • x = 0` iff `x = 0` or `x = (2 ^ (n - 1) : ℕ)`. -/
theorem two_nsmul_eq_zero_zmod_two_pow_iff {n : ℕ} (hn : 1 ≤ n) (x : ZMod (2 ^ n)) :
    2 • x = 0 ↔ x = 0 ∨ x = ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, Nat.dvd_prime Nat.prime_two,
    AddMonoid.addOrderOf_eq_one_iff, addOrderOf_eq_two_zmod_two_pow_iff hn]

/-- In `ZMod (2 ^ n)` (`2 ≤ n`), an element has order `4` iff it equals `±(2 ^ (n - 2))`. -/
theorem addOrderOf_eq_four_zmod_two_pow_iff {n : ℕ} (hn : 2 ≤ n) (x : ZMod (2 ^ n)) :
    addOrderOf x = 4 ↔
      x = ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ n)) ∨ x = -((2 ^ (n - 2) : ℕ) : ZMod (2 ^ n)) := by
  let a : ZMod (2 ^ n) := ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ n))
  have ha : addOrderOf a = 4 := by
    dsimp [a]
    rw [ZMod.addOrderOf_coe _ (pow_ne_zero n two_ne_zero)]
    have hdvd : 2 ^ (n - 2) ∣ 2 ^ n := Nat.pow_dvd_pow 2 (Nat.sub_le n 2)
    rw [Nat.gcd_eq_right hdvd, show 2 ^ n = 2 ^ (n - 2) * 4 by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hn],
      Nat.mul_div_cancel_left _ (pow_pos two_pos _)]
  have hna : addOrderOf (-a) = 4 := by simpa using ha
  have hne : a ≠ -a := by
    intro heq
    have h2 : 2 • a = 0 := by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp heq
    have hdvd : 4 ∣ 2 := ha ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2
    omega
  have hcard : (Finset.univ.filter fun y : ZMod (2 ^ n) ↦ addOrderOf y = 4).card = 2 := by
    rw [card_filter_addOrderOf_zmod_eq_totient
      (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 2 hn)]
    decide
  have hsub : {a, -a} ⊆ Finset.univ.filter (fun y : ZMod (2 ^ n) ↦ addOrderOf y = 4) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hy with rfl | rfl <;> assumption
  have heq_set := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])
  have hxmem : x ∈ Finset.univ.filter (fun y : ZMod (2 ^ n) ↦ addOrderOf y = 4) ↔
      x ∈ ({a, -a} : Finset (ZMod (2 ^ n))) := by
    rw [heq_set]
  simpa [a] using hxmem

/-- If all coordinates of `x : ∀ i, A i` have positive pairwise-coprime additive orders, then
`addOrderOf x = ∏ i, addOrderOf (x i)`. -/
theorem addOrderOf_pi_eq_prod_of_pairwise_coprime {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, AddMonoid (A i)] (x : ∀ i, A i)
    (hpos : ∀ i, 0 < addOrderOf (x i))
    (hcop : Pairwise (Function.onFun Nat.Coprime fun i ↦ addOrderOf (x i))) :
    addOrderOf x = ∏ i : ι, addOrderOf (x i) := by
  let M : ℕ := ∏ i : ι, addOrderOf (x i)
  have hM_pos : 0 < M := Finset.prod_pos fun i _ ↦ hpos i
  have hM_zero : M • x = 0 := by
    ext i
    rw [Pi.smul_apply, Pi.zero_apply, ← addOrderOf_dvd_iff_nsmul_eq_zero]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  refine (addOrderOf_eq_iff hM_pos).mpr ⟨hM_zero, fun m hm_lt hm_pos hm_zero ↦ ?_⟩
  have hprod_dvd : ∀ s : Finset ι, (∏ i ∈ s, addOrderOf (x i)) ∣ m := by
    classical
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has]
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_
        (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (congrFun hm_zero a)) ih
      exact Nat.Coprime.prod_right fun b hb ↦ hcop (fun hab ↦ has (hab ▸ hb))
  have hle : M ≤ m := Nat.le_of_dvd hm_pos (hprod_dvd Finset.univ)
  omega

/-- For pairwise coprime positive moduli `a : ι → ℕ` and `x : ∀ i, ZMod (a i)`,
`addOrderOf x = ∏ i, addOrderOf (x i)`. -/
theorem addOrderOf_pi_zmod_eq_prod {ι : Type*} [Fintype ι] (a : ι → ℕ)
    [∀ i, NeZero (a i)] (hcop : Pairwise (Function.onFun Nat.Coprime a))
    (x : ∀ i, ZMod (a i)) :
    addOrderOf x = ∏ i : ι, addOrderOf (x i) := by
  have hdvd : ∀ i, addOrderOf (x i) ∣ a i := fun i ↦ by
    simpa [Nat.card_zmod] using addOrderOf_dvd_natCard (x i)
  refine addOrderOf_pi_eq_prod_of_pairwise_coprime x ?_ ?_
  · exact fun i ↦ Nat.pos_of_dvd_of_pos (hdvd i) (NeZero.pos (a i))
  · exact fun i j hij ↦ (hcop hij).coprime_dvd_left (hdvd i) |>.coprime_dvd_right (hdvd j)

end ZModOrders

end Papers.arxiv_2603_19669
