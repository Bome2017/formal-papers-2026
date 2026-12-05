module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Bretto, Alain Faisant, Neda Moradi,
   Mehrdad Nasernejad, "Linear representation of groups associated to graphs", arXiv:2607.15287,
   https://arxiv.org/abs/2607.15287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15287.CanonicalDecomposition

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Illustrative examples and multiplicity/character tables

This module formalizes Section 8 of *Linear representation of groups associated to graphs*
(`arXiv:2607.15287`):

- Concrete `m`-graph constructor `mkSimpleMGraph` and its simplicity and computational API.
- Example 8.1 (`exL1`): the single-edge graph $L_1$, its incidence map $\gamma$, dual characters,
  and linear representation $\rho_{L_1}$.
- Example 8.2 (`exL2`): the path graph $L_2$, its edge-induced subgraph degrees, signature
  $s_\rho$, thinness $t$, and character $\chi_\rho$.
- Section 8.1: the $m = 2$ table for $L_2$, $L_2 + I_1$, $2L_1$, and $2L_1 + I_1$, together with
  Remark 8.1 relating $|V(\Gamma)|$ to the multiplicity counts $m_0, m_2, m_1$.
- Section 8.2: the full $4 \times 8$ character table for $L_3$, and the $m = 3$ multiplicity and
  character table for $C_3$, $L_3$, $K_{1,3}$, and $L_2 + L_1$.

## Source correspondence

- Example 8.1 (`18-6-2026-linearRepresentationJA.tex`: L865–939).
- Example 8.2 (L944–1006).
- Section 8.1 and Remark 8.1 (L1010–1043).
- Section 8.2 (L1045–1094).

## Formalization Notes

In the $m = 3$ summary table at L1091, the multiplicity vector for $L_2 + L_1$ is printed as
`(0, 1, 2, 1, 1, 0, 0, 0)`, transposing $m_{e_2}$ and $m_{e_3}$; the true vector matching the
character row `[1, 1, 1; 1, -3, -3; -3]` and $m_{e_1 \oplus e_2} = 1$ is
`(0, 1, 1, 2, 1, 0, 0, 0)`. We prove the corrected vector for `exL2PlusL1` and show in
`no_simple_3graph_with_isolated_e2_and_e12` that no finite simple $3$-graph can simultaneously
satisfy $m_{e_2} = 2$ and $m_{e_1 \oplus e_2} = 1$.
-/

public section

namespace Papers.arxiv_2607_15287

open scoped MonoidAlgebra Graph

/-! ### Finite `m`-graph constructor and computational API -/

section MkSimpleMGraph

/-- Construct a finite `m`-graph on vertex set `Fin n` and edge set `Fin m` from an endpoint
assignment `endpoints : Fin m → Fin n × Fin n`. -/
@[expose]
def mkSimpleMGraph {n m : ℕ} (endpoints : Fin m → Fin n × Fin n) : Graph (Fin n) (Fin m) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink i x y :=
    (x = (endpoints i).1 ∧ y = (endpoints i).2) ∨ (x = (endpoints i).2 ∧ y = (endpoints i).1)
  isLink_symm _ _ :=
    ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  edge_mem_iff_exists_isLink i :=
    ⟨fun _ ↦ ⟨(endpoints i).1, (endpoints i).2, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ i⟩

@[simp]
lemma vertexSet_mkSimpleMGraph {n m : ℕ} (endpoints : Fin m → Fin n × Fin n) :
    V(mkSimpleMGraph endpoints) = Set.univ := by
  rfl

lemma isMGraph_mkSimpleMGraph {n m : ℕ} (endpoints : Fin m → Fin n × Fin n) :
    IsMGraph (mkSimpleMGraph endpoints) := (isMGraph_def _).mpr rfl

@[simp]
lemma mkSimpleMGraph_isLink {n m : ℕ} (endpoints : Fin m → Fin n × Fin n) (i : Fin m)
    (x y : Fin n) :
    (mkSimpleMGraph endpoints).IsLink i x y ↔
      (x = (endpoints i).1 ∧ y = (endpoints i).2) ∨
        (x = (endpoints i).2 ∧ y = (endpoints i).1) := Iff.rfl

@[simp]
lemma mkSimpleMGraph_inc {n m : ℕ} (endpoints : Fin m → Fin n × Fin n) (i : Fin m) (x : Fin n) :
    (mkSimpleMGraph endpoints).Inc i x ↔ x = (endpoints i).1 ∨ x = (endpoints i).2 :=
  ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨hx, _⟩ ↦ Or.inl hx) (fun ⟨hx, _⟩ ↦ Or.inr hx),
    fun h ↦ h.elim (fun hx ↦ hx ▸ ⟨(endpoints i).2, Or.inl ⟨rfl, rfl⟩⟩)
      (fun hx ↦ hx ▸ ⟨(endpoints i).1, Or.inr ⟨rfl, rfl⟩⟩)⟩

/-- A `mkSimpleMGraph` is simple when no edge is a loop and distinct edges have distinct unordered
endpoint pairs. -/
theorem simple_mkSimpleMGraph {n m : ℕ} (endpoints : Fin m → Fin n × Fin n)
    (hloopless : ∀ i, (endpoints i).1 ≠ (endpoints i).2)
    (hdistinct : ∀ i j,
      ((endpoints i).1 = (endpoints j).1 ∧ (endpoints i).2 = (endpoints j).2) ∨
        ((endpoints i).1 = (endpoints j).2 ∧ (endpoints i).2 = (endpoints j).1) → i = j) :
    (mkSimpleMGraph endpoints).Simple where
  not_isLoopAt i _ h := h.elim (fun ⟨h1, h2⟩ ↦ hloopless i (h1.symm.trans h2))
    (fun ⟨h1, h2⟩ ↦ hloopless i (h2.symm.trans h1))
  eq_of_isLink i j _ _ hi hj := hdistinct i j <| by
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

private def endpointMult {n m : ℕ} (endpoints : Fin m → Fin n × Fin n) (c : Fin m → ZMod 2) : ℕ :=
  (Finset.univ.filter fun x : Fin n ↦
    ∀ i : Fin m, (if x = (endpoints i).1 ∨ x = (endpoints i).2 then (1 : ZMod 2) else 0) =
      c i).card

private def endpointChar {n m : ℕ} (endpoints : Fin m → Fin n × Fin n) (s : Finset (Fin m)) : ℤ :=
  ∑ x : Fin n, (-1 : ℤ) ^ (s.filter fun i ↦ x = (endpoints i).1 ∨ x = (endpoints i).2).card

private def endpointSig {n m : ℕ} (endpoints : Fin m → Fin n × Fin n) (s : Finset (Fin m)) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ ∃ i ∈ s, x = (endpoints i).1 ∨ x = (endpoints i).2),
    (-1 : ℤ) ^ (s.filter fun i ↦ x = (endpoints i).1 ∨ x = (endpoints i).2).card

private def endpointThin {n m : ℕ} (endpoints : Fin m → Fin n × Fin n) (s : Finset (Fin m)) : ℕ :=
  (Finset.univ.filter fun x : Fin n ↦
    ¬ ∃ i ∈ s, x = (endpoints i).1 ∨ x = (endpoints i).2).card

private lemma edgeCoeff_mGamma_mkSimpleMGraph {n m : ℕ} (endpoints : Fin m → Fin n × Fin n)
    (x : Fin n) (i : Fin m) :
    edgeCoeff (mGamma (mkSimpleMGraph endpoints) ⟨x, trivial⟩) i =
      if x = (endpoints i).1 ∨ x = (endpoints i).2 then 1 else 0 := by
  by_cases h : x = (endpoints i).1 ∨ x = (endpoints i).2
  · simp only [h, ↓reduceIte]
    exact edgeCoeff_eq_one_iff_mem_edgeSupport.mpr
      ((mem_edgeSupport_mGamma_iff _ ⟨x, trivial⟩ i).mpr ((mkSimpleMGraph_inc endpoints i x).mpr h))
  · simp only [h, ↓reduceIte]
    exact edgeCoeff_eq_zero_iff_notMem_edgeSupport.mpr (by
      rw [mem_edgeSupport_mGamma_iff, mkSimpleMGraph_inc]; exact h)

private lemma evalChar_dualChar_mul (p : ℕ) [Fact p.Prime] {E : Type*} (u v a : EdgeGroup E) :
    evalChar p (dualChar (u * v)) a = evalChar p (dualChar u) a * evalChar p (dualChar v) a := by
  rw [dualChar_mul, evalChar_def, evalChar_def, evalChar_def]; simp

private lemma evalChar_dualChar_edgeGen_edgeGen (p : ℕ) [Fact p.Prime] {E : Type*}
    [DecidableEq E] (e₁ e₂ : E) :
    evalChar p (dualChar (edgeGen e₁)) (edgeGen e₂) =
      if e₁ = e₂ then (-1 : AlgBar p) else 1 := by
  simp only [evalChar_def, dualChar_apply_edgeGen, edgeSupport_edgeGen, Finset.mem_singleton,
    eq_comm]
  split_ifs <;> simp

private lemma mCanonicalMultiplicity_mkSimpleMGraph {n m : ℕ} (endpoints : Fin m → Fin n × Fin n)
    (a : EdgeGroup (Fin m)) (c : Fin m → ZMod 2) (hc : ∀ i, edgeCoeff a i = c i) :
    mCanonicalMultiplicity (mkSimpleMGraph endpoints) a = endpointMult endpoints c := by
  rw [mCanonicalMultiplicity_eq_natCard, endpointMult]
  have heq :
      {x : V(mkSimpleMGraph endpoints) // mGamma (mkSimpleMGraph endpoints) x = a} ≃
        {x : Fin n //
          ∀ i : Fin m,
            (if x = (endpoints i).1 ∨ x = (endpoints i).2 then (1 : ZMod 2) else 0) = c i} :=
    { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, fun i ↦ by
        rw [← edgeCoeff_mGamma_mkSimpleMGraph endpoints x i, hx, hc i]⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, trivial⟩, edgeGroup_ext fun i ↦ by
        rw [edgeCoeff_mGamma_mkSimpleMGraph, hc i]; exact hx i⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma mGraphChar_mkSimpleMGraph (p : ℕ) [Fact p.Prime] {n m : ℕ}
    (endpoints : Fin m → Fin n × Fin n) (a : EdgeGroup (Fin m)) (s : Finset (Fin m))
    (hs : edgeSupport a = s) :
    mGraphChar p (mkSimpleMGraph endpoints) a = (endpointChar endpoints s : AlgBar p) := by
  let : Fintype V(mkSimpleMGraph endpoints) := Set.fintypeUniv
  rw [mGraphChar_eq_finsum_evalChar, finsum_eq_sum_of_fintype, endpointChar]
  have hsum :
      ∑ x : V(mkSimpleMGraph endpoints),
          evalChar p (dualChar (mGamma (mkSimpleMGraph endpoints) x)) a =
        ∑ x : Fin n,
          evalChar p (dualChar (mGamma (mkSimpleMGraph endpoints) ⟨x, trivial⟩)) a :=
    Fintype.sum_equiv (Equiv.Set.univ (Fin n)) _ _ (fun _ ↦ rfl)
  rw [hsum, Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [evalChar_dualChar_eq_neg_one_pow_inter, hs]
  have hinter : s ∩ edgeSupport (mGamma (mkSimpleMGraph endpoints) ⟨x, trivial⟩) =
      s.filter (fun i ↦ x = (endpoints i).1 ∨ x = (endpoints i).2) := by
    ext i
    rw [Finset.mem_inter, Finset.mem_filter, mem_edgeSupport_mGamma_iff, mkSimpleMGraph_inc]
  rw [hinter]; simp

private lemma degree_edgeInducedSubgraph_mkSimpleMGraph {n m : ℕ}
    (endpoints : Fin m → Fin n × Fin n) [(mkSimpleMGraph endpoints).Loopless]
    (a : EdgeGroup E(mkSimpleMGraph endpoints)) (s : Finset (Fin m))
    (hs : ∀ e : E(mkSimpleMGraph endpoints), e ∈ edgeSupport a ↔ e.1 ∈ s) (x : Fin n) :
    (edgeInducedSubgraph (mkSimpleMGraph endpoints) a).degree x =
      (s.filter fun i ↦ x = (endpoints i).1 ∨ x = (endpoints i).2).card := by
  classical
  rw [degree_edgeInducedSubgraph (mkSimpleMGraph endpoints) a ⟨x, trivial⟩]
  refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ?_)
  · rw [Finset.mem_inter, hs, mem_edgeSupport_gamma_iff, mkSimpleMGraph_inc] at he
    exact Finset.mem_filter.mpr he
  · rcases Finset.mem_filter.mp hi with ⟨his, hinc⟩
    exact ⟨⟨i, trivial⟩, Finset.mem_inter.mpr ⟨(hs ⟨i, trivial⟩).mpr his,
      (mem_edgeSupport_gamma_iff _ _ _).mpr ((mkSimpleMGraph_inc endpoints i x).mpr hinc)⟩, rfl⟩

private lemma mem_vertexSet_edgeInducedSubgraph_mkSimpleMGraph {n m : ℕ}
    (endpoints : Fin m → Fin n × Fin n) (a : EdgeGroup E(mkSimpleMGraph endpoints))
    (s : Finset (Fin m)) (hs : ∀ e : E(mkSimpleMGraph endpoints), e ∈ edgeSupport a ↔ e.1 ∈ s)
    (x : Fin n) :
    x ∈ V(edgeInducedSubgraph (mkSimpleMGraph endpoints) a) ↔
      ∃ i ∈ s, x = (endpoints i).1 ∨ x = (endpoints i).2 := by
  rw [vertexSet_edgeInducedSubgraph]
  exact ⟨fun ⟨e, he, hinc⟩ ↦ ⟨e.1, (hs e).mp he, (mkSimpleMGraph_inc endpoints e.1 x).mp hinc⟩,
    fun ⟨i, hi, hinc⟩ ↦
      ⟨⟨i, trivial⟩, (hs ⟨i, trivial⟩).mpr hi, (mkSimpleMGraph_inc endpoints i x).mpr hinc⟩⟩

private lemma thinness_mkSimpleMGraph {n m : ℕ} (endpoints : Fin m → Fin n × Fin n)
    (a : EdgeGroup E(mkSimpleMGraph endpoints)) (s : Finset (Fin m))
    (hs : ∀ e : E(mkSimpleMGraph endpoints), e ∈ edgeSupport a ↔ e.1 ∈ s) :
    thinness (mkSimpleMGraph endpoints) a = endpointThin endpoints s := by
  rw [thinness_def, endpointThin]
  have hset : V(mkSimpleMGraph endpoints) \ V(edgeInducedSubgraph (mkSimpleMGraph endpoints) a) =
      ((Finset.univ.filter fun x : Fin n ↦
        ¬ ∃ i ∈ s, x = (endpoints i).1 ∨ x = (endpoints i).2) : Set (Fin n)) := by
    ext x; simp [mem_vertexSet_edgeInducedSubgraph_mkSimpleMGraph endpoints a s hs]
  rw [hset, Set.ncard_coe_finset]

private lemma signature_mkSimpleMGraph (p : ℕ) [Fact p.Prime] {n m : ℕ}
    (endpoints : Fin m → Fin n × Fin n) [(mkSimpleMGraph endpoints).Loopless]
    (a : EdgeGroup E(mkSimpleMGraph endpoints)) (s : Finset (Fin m))
    (hs : ∀ e : E(mkSimpleMGraph endpoints), e ∈ edgeSupport a ↔ e.1 ∈ s) :
    signature p (mkSimpleMGraph endpoints) a = (endpointSig endpoints s : AlgBar p) := by
  classical
  have : Fintype V(edgeInducedSubgraph (mkSimpleMGraph endpoints) a) := Fintype.ofFinite _
  rw [signature_def, finsum_eq_sum_of_fintype, endpointSig, Int.cast_sum]
  refine Finset.sum_bij (fun x _ ↦ x.1)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_vertexSet_edgeInducedSubgraph_mkSimpleMGraph endpoints a s hs x.1).mp x.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (mem_vertexSet_edgeInducedSubgraph_mkSimpleMGraph endpoints a s hs x).mpr
      (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ by rw [degree_edgeInducedSubgraph_mkSimpleMGraph endpoints a s hs x.1]; simp)

end MkSimpleMGraph

/-! ### Example 8.1: The single-edge graph $L_1$ -/

section Example81

/-- Endpoint specification for the single-edge graph $L_1$ ($n = 2$, $m = 1$). -/
@[expose]
def exL1Endpoints : Fin 1 → Fin 2 × Fin 2 := ![(0, 1)]

/-- The single-edge $1$-graph $L_1$ on $V = \{x_1, x_2\}$ and $E = \{e_1\}$. -/
abbrev exL1 : Graph (Fin 2) (Fin 1) := mkSimpleMGraph exL1Endpoints

lemma isMGraph_exL1 : IsMGraph exL1 := isMGraph_mkSimpleMGraph exL1Endpoints

instance instSimpleExL1 : exL1.Simple :=
  simple_mkSimpleMGraph exL1Endpoints (by decide) (by decide)

/-- The incidence map on $L_1$ sends $x_1$ to $e_1$. -/
theorem exL1_mGamma_zero : mGamma exL1 ⟨0, trivial⟩ = edgeGen 0 :=
  edgeGroup_ext fun i ↦ by fin_cases i; rw [edgeCoeff_mGamma_mkSimpleMGraph]; simp [exL1Endpoints]

/-- The incidence map on $L_1$ sends $x_2$ to $e_1$. -/
theorem exL1_mGamma_one : mGamma exL1 ⟨1, trivial⟩ = edgeGen 0 :=
  edgeGroup_ext fun i ↦ by fin_cases i; rw [edgeCoeff_mGamma_mkSimpleMGraph]; simp [exL1Endpoints]

/-- Evaluation of $\chi_{\gamma(x_1)}(e_1) = -1$ for $L_1$. -/
theorem exL1_evalChar_zero (p : ℕ) [Fact p.Prime] :
    evalChar p (dualChar (mGamma exL1 ⟨0, trivial⟩)) (edgeGen 0) = -1 := by
  rw [exL1_mGamma_zero, evalChar_dualChar_edgeGen_edgeGen]; simp

/-- Evaluation of $\chi_{\gamma(x_2)}(e_1) = -1$ for $L_1$. -/
theorem exL1_evalChar_one (p : ℕ) [Fact p.Prime] :
    evalChar p (dualChar (mGamma exL1 ⟨1, trivial⟩)) (edgeGen 0) = -1 := by
  rw [exL1_mGamma_one, evalChar_dualChar_edgeGen_edgeGen]; simp

/-- The neutral element acts as the identity on $\mathbb{V}(L_1)$. -/
theorem exL1_mGraphRep_one (p : ℕ) [Fact p.Prime] : mGraphRep p exL1 1 = LinearMap.id :=
  map_one (mGraphRep p exL1)

/-- Action of $e_1$ on $x_1$ in $\mathbb{V}(L_1)$: $\rho_{L_1}(e_1)(x_1) = -x_1$. -/
theorem exL1_mGraphRep_edgeGen_zero (p : ℕ) [Fact p.Prime] :
    mGraphRep p exL1 (edgeGen 0) (vertexBasis p exL1 ⟨0, trivial⟩) =
      -(vertexBasis p exL1 ⟨0, trivial⟩) := by
  rw [mGraphRep_apply_basis, exL1_evalChar_zero, neg_one_smul]

/-- Action of $e_1$ on $x_2$ in $\mathbb{V}(L_1)$: $\rho_{L_1}(e_1)(x_2) = -x_2$. -/
theorem exL1_mGraphRep_edgeGen_one (p : ℕ) [Fact p.Prime] :
    mGraphRep p exL1 (edgeGen 0) (vertexBasis p exL1 ⟨1, trivial⟩) =
      -(vertexBasis p exL1 ⟨1, trivial⟩) := by
  rw [mGraphRep_apply_basis, exL1_evalChar_one, neg_one_smul]

end Example81

/-! ### Example 8.2: The path graph $L_2$ -/

section Example82

/-- Endpoint specification for the path graph $L_2$ ($n = 3$, $m = 2$). -/
@[expose]
def exL2Endpoints : Fin 2 → Fin 3 × Fin 3 := ![(0, 1), (1, 2)]

/-- The path $2$-graph $L_2$ with edges $e_1 = \{x_1, x_2\}$ and $e_2 = \{x_2, x_3\}$. -/
abbrev exL2 : Graph (Fin 3) (Fin 2) := mkSimpleMGraph exL2Endpoints

lemma isMGraph_exL2 : IsMGraph exL2 := isMGraph_mkSimpleMGraph exL2Endpoints

instance instSimpleExL2 : exL2.Simple :=
  simple_mkSimpleMGraph exL2Endpoints (by decide) (by decide)

private lemma exL2_edgeSupport_e0 (e : E(exL2)) :
    e ∈ edgeSupport (edgeGen (⟨0, trivial⟩ : E(exL2))) ↔ e.1 ∈ ({0} : Finset (Fin 2)) := by
  rw [edgeSupport_edgeGen, Finset.mem_singleton, Finset.mem_singleton]; exact Subtype.ext_iff

private lemma exL2_edgeSupport_e1 (e : E(exL2)) :
    e ∈ edgeSupport (edgeGen (⟨1, trivial⟩ : E(exL2))) ↔ e.1 ∈ ({1} : Finset (Fin 2)) := by
  rw [edgeSupport_edgeGen, Finset.mem_singleton, Finset.mem_singleton]; exact Subtype.ext_iff

private lemma exL2_edgeSupport_e01 (e : E(exL2)) :
    e ∈ edgeSupport (edgeGen (⟨0, trivial⟩ : E(exL2)) * edgeGen (⟨1, trivial⟩ : E(exL2))) ↔
      e.1 ∈ ({0, 1} : Finset (Fin 2)) := by
  rcases e with ⟨i, _⟩
  rw [mem_edgeSupport_iff, edgeCoeff_mul]
  fin_cases i <;> simp [Subtype.ext_iff]

/-- Subgraph degrees, signature, thinness, and character of $L_2$ at $a = e_1$. -/
theorem exL2_e1_invariants (p : ℕ) [Fact p.Prime] :
    let e1 : EdgeGroup E(exL2) := edgeGen (⟨0, trivial⟩ : E(exL2))
    (edgeInducedSubgraph exL2 e1).degree 0 = 1 ∧ (edgeInducedSubgraph exL2 e1).degree 1 = 1 ∧
      signature p exL2 e1 = -2 ∧ thinness exL2 e1 = 1 ∧
      graphChar p exL2 e1 = -1 ∧ mGraphChar p exL2 (edgeGen 0) = -1 := by
  dsimp only
  let e1 : EdgeGroup E(exL2) := edgeGen (⟨0, trivial⟩ : E(exL2))
  have hsig : signature p exL2 e1 = -2 := by
    rw [signature_mkSimpleMGraph p exL2Endpoints e1 {0} exL2_edgeSupport_e0,
      show endpointSig exL2Endpoints {0} = -2 by decide]; norm_num
  have hthin : thinness exL2 e1 = 1 := by
    rw [thinness_mkSimpleMGraph exL2Endpoints e1 {0} exL2_edgeSupport_e0]; decide
  have hchar : graphChar p exL2 e1 = -1 := by
    rw [graphChar_eq_signature_add_thinness, hsig, hthin]; norm_num
  refine ⟨by rw [degree_edgeInducedSubgraph_mkSimpleMGraph exL2Endpoints e1 {0}
        exL2_edgeSupport_e0]; decide,
    by rw [degree_edgeInducedSubgraph_mkSimpleMGraph exL2Endpoints e1 {0}
        exL2_edgeSupport_e0]; decide,
    hsig, hthin, hchar,
    by simpa [e1, hchar] using mGraphChar_comp_edgeGroupCongr p isMGraph_exL2 e1⟩

/-- Subgraph degrees, signature, thinness, and character of $L_2$ at $a = e_2$. -/
theorem exL2_e2_invariants (p : ℕ) [Fact p.Prime] :
    let e2 : EdgeGroup E(exL2) := edgeGen (⟨1, trivial⟩ : E(exL2))
    (edgeInducedSubgraph exL2 e2).degree 1 = 1 ∧ (edgeInducedSubgraph exL2 e2).degree 2 = 1 ∧
      signature p exL2 e2 = -2 ∧ thinness exL2 e2 = 1 ∧
      graphChar p exL2 e2 = -1 ∧ mGraphChar p exL2 (edgeGen 1) = -1 := by
  dsimp only
  let e2 : EdgeGroup E(exL2) := edgeGen (⟨1, trivial⟩ : E(exL2))
  have hsig : signature p exL2 e2 = -2 := by
    rw [signature_mkSimpleMGraph p exL2Endpoints e2 {1} exL2_edgeSupport_e1,
      show endpointSig exL2Endpoints {1} = -2 by decide]; norm_num
  have hthin : thinness exL2 e2 = 1 := by
    rw [thinness_mkSimpleMGraph exL2Endpoints e2 {1} exL2_edgeSupport_e1]; decide
  have hchar : graphChar p exL2 e2 = -1 := by
    rw [graphChar_eq_signature_add_thinness, hsig, hthin]; norm_num
  refine ⟨by rw [degree_edgeInducedSubgraph_mkSimpleMGraph exL2Endpoints e2 {1}
        exL2_edgeSupport_e1]; decide,
    by rw [degree_edgeInducedSubgraph_mkSimpleMGraph exL2Endpoints e2 {1}
        exL2_edgeSupport_e1]; decide,
    hsig, hthin, hchar,
    by simpa [e2, hchar] using mGraphChar_comp_edgeGroupCongr p isMGraph_exL2 e2⟩

/-- Subgraph degrees, signature, thinness, and character of $L_2$ at $a = e_1 \oplus e_2$. -/
theorem exL2_e12_invariants (p : ℕ) [Fact p.Prime] :
    let e12 : EdgeGroup E(exL2) :=
      edgeGen (⟨0, trivial⟩ : E(exL2)) * edgeGen (⟨1, trivial⟩ : E(exL2))
    (edgeInducedSubgraph exL2 e12).degree 0 = 1 ∧ (edgeInducedSubgraph exL2 e12).degree 1 = 2 ∧
      (edgeInducedSubgraph exL2 e12).degree 2 = 1 ∧ signature p exL2 e12 = -1 ∧
      thinness exL2 e12 = 0 ∧ graphChar p exL2 e12 = -1 ∧
      mGraphChar p exL2 (edgeGen 0 * edgeGen 1) = -1 := by
  dsimp only
  let e12 : EdgeGroup E(exL2) :=
    edgeGen (⟨0, trivial⟩ : E(exL2)) * edgeGen (⟨1, trivial⟩ : E(exL2))
  have hsig : signature p exL2 e12 = -1 := by
    rw [signature_mkSimpleMGraph p exL2Endpoints e12 {0, 1} exL2_edgeSupport_e01,
      show endpointSig exL2Endpoints {0, 1} = -1 by decide]; norm_num
  have hthin : thinness exL2 e12 = 0 := by
    rw [thinness_mkSimpleMGraph exL2Endpoints e12 {0, 1} exL2_edgeSupport_e01]; decide
  have hchar : graphChar p exL2 e12 = -1 := by
    rw [graphChar_eq_signature_add_thinness, hsig, hthin]; norm_num
  refine ⟨by rw [degree_edgeInducedSubgraph_mkSimpleMGraph exL2Endpoints e12 {0, 1}
        exL2_edgeSupport_e01]; decide,
    by rw [degree_edgeInducedSubgraph_mkSimpleMGraph exL2Endpoints e12 {0, 1}
        exL2_edgeSupport_e01]; decide,
    by rw [degree_edgeInducedSubgraph_mkSimpleMGraph exL2Endpoints e12 {0, 1}
        exL2_edgeSupport_e01]; decide,
    hsig, hthin, hchar,
    by simpa [e12, map_mul, hchar] using mGraphChar_comp_edgeGroupCongr p isMGraph_exL2 e12⟩

end Example82

/-! ### Table for $m = 2$ and Remark 8.1 -/

section ExamplesM2

/-- Endpoint specification for $L_2 + I_1$ ($n = 4$, $m = 2$). -/
@[expose] def exL2PlusI1Endpoints : Fin 2 → Fin 4 × Fin 4 := ![(0, 1), (1, 2)]

/-- The $2$-graph $L_2 + I_1$ on $4$ vertices. -/
abbrev exL2PlusI1 : Graph (Fin 4) (Fin 2) := mkSimpleMGraph exL2PlusI1Endpoints

lemma isMGraph_exL2PlusI1 : IsMGraph exL2PlusI1 := isMGraph_mkSimpleMGraph exL2PlusI1Endpoints

instance instSimpleExL2PlusI1 : exL2PlusI1.Simple :=
  simple_mkSimpleMGraph exL2PlusI1Endpoints (by decide) (by decide)

/-- Endpoint specification for $2L_1$ ($n = 4$, $m = 2$). -/
@[expose] def exTwoL1Endpoints : Fin 2 → Fin 4 × Fin 4 := ![(0, 1), (2, 3)]

/-- The $2$-graph $2L_1$ consisting of two disjoint isolated edges. -/
abbrev exTwoL1 : Graph (Fin 4) (Fin 2) := mkSimpleMGraph exTwoL1Endpoints

lemma isMGraph_exTwoL1 : IsMGraph exTwoL1 := isMGraph_mkSimpleMGraph exTwoL1Endpoints

instance instSimpleExTwoL1 : exTwoL1.Simple :=
  simple_mkSimpleMGraph exTwoL1Endpoints (by decide) (by decide)

/-- Endpoint specification for $2L_1 + I_1$ ($n = 5$, $m = 2$). -/
@[expose] def exTwoL1PlusI1Endpoints : Fin 2 → Fin 5 × Fin 5 := ![(0, 1), (2, 3)]

/-- The $2$-graph $2L_1 + I_1$ consisting of two isolated edges and an isolated vertex. -/
abbrev exTwoL1PlusI1 : Graph (Fin 5) (Fin 2) := mkSimpleMGraph exTwoL1PlusI1Endpoints

lemma isMGraph_exTwoL1PlusI1 : IsMGraph exTwoL1PlusI1 :=
  isMGraph_mkSimpleMGraph exTwoL1PlusI1Endpoints

instance instSimpleExTwoL1PlusI1 : exTwoL1PlusI1.Simple :=
  simple_mkSimpleMGraph exTwoL1PlusI1Endpoints (by decide) (by decide)

/-- Ordered multiplicity $4$-tuple $(m_0, m_{e_1}, m_{e_2}, m_{e_1 \oplus e_2})$ of a $2$-graph. -/
noncomputable def m2MultiplicityTuple {α : Type*} (G : Graph α (Fin 2)) [Finite V(G)] :
    ℕ × ℕ × ℕ × ℕ :=
  (mCanonicalMultiplicity G 1, mCanonicalMultiplicity G (edgeGen 0),
    mCanonicalMultiplicity G (edgeGen 1), mCanonicalMultiplicity G (edgeGen 0 * edgeGen 1))

/-- Ordered character $3$-tuple $(\chi(e_1), \chi(e_2), \chi(e_1 \oplus e_2))$ of a $2$-graph. -/
noncomputable def m2CharTuple (p : ℕ) [Fact p.Prime] {α : Type*} (G : Graph α (Fin 2)) :
    AlgBar p × AlgBar p × AlgBar p :=
  (mGraphChar p G (edgeGen 0), mGraphChar p G (edgeGen 1),
    mGraphChar p G (edgeGen 0 * edgeGen 1))

private lemma m2_edgeSupport_01 :
    edgeSupport (edgeGen (0 : Fin 2) * edgeGen 1) = ({0, 1} : Finset (Fin 2)) := by
  ext i; fin_cases i <;> simp [mem_edgeSupport_iff]

private lemma m2MultiplicityTuple_mkSimpleMGraph {n : ℕ} (endpoints : Fin 2 → Fin n × Fin n)
    (a₀ a₁ a₂ a₁₂ : ℕ)
    (h₀ : endpointMult endpoints ![0, 0] = a₀) (h₁ : endpointMult endpoints ![1, 0] = a₁)
    (h₂ : endpointMult endpoints ![0, 1] = a₂) (h₁₂ : endpointMult endpoints ![1, 1] = a₁₂) :
    m2MultiplicityTuple (mkSimpleMGraph endpoints) = (a₀, a₁, a₂, a₁₂) := by
  dsimp only [m2MultiplicityTuple]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rw [mCanonicalMultiplicity_mkSimpleMGraph _ 1 ![0, 0] (fun i ↦ by fin_cases i <;> simp), h₀]
  · rw [mCanonicalMultiplicity_mkSimpleMGraph _ (edgeGen 0) ![1, 0]
      (fun i ↦ by fin_cases i <;> simp), h₁]
  · rw [mCanonicalMultiplicity_mkSimpleMGraph _ (edgeGen 1) ![0, 1]
      (fun i ↦ by fin_cases i <;> simp), h₂]
  · rw [mCanonicalMultiplicity_mkSimpleMGraph _ (edgeGen 0 * edgeGen 1) ![1, 1]
      (fun i ↦ by fin_cases i <;> simp), h₁₂]

private lemma m2CharTuple_mkSimpleMGraph (p : ℕ) [Fact p.Prime] {n : ℕ}
    (endpoints : Fin 2 → Fin n × Fin n) (c₁ c₂ c₁₂ : ℤ)
    (h₁ : endpointChar endpoints {0} = c₁) (h₂ : endpointChar endpoints {1} = c₂)
    (h₁₂ : endpointChar endpoints {0, 1} = c₁₂) :
    m2CharTuple p (mkSimpleMGraph endpoints) =
      ((c₁ : AlgBar p), (c₂ : AlgBar p), (c₁₂ : AlgBar p)) := by
  dsimp only [m2CharTuple]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [mGraphChar_mkSimpleMGraph p endpoints (edgeGen 0) {0} (edgeSupport_edgeGen 0), h₁]
  · rw [mGraphChar_mkSimpleMGraph p endpoints (edgeGen 1) {1} (edgeSupport_edgeGen 1), h₂]
  · rw [mGraphChar_mkSimpleMGraph p endpoints (edgeGen 0 * edgeGen 1) {0, 1} m2_edgeSupport_01, h₁₂]

/-- Multiplicity tuple of $L_2$: $(0, 1, 1, 1)$. -/
theorem exL2_multiplicities : m2MultiplicityTuple exL2 = (0, 1, 1, 1) :=
  m2MultiplicityTuple_mkSimpleMGraph exL2Endpoints 0 1 1 1
    (by decide) (by decide) (by decide) (by decide)

/-- Character tuple of $L_2$: $(-1, -1, -1)$. -/
theorem exL2_chars (p : ℕ) [Fact p.Prime] : m2CharTuple p exL2 = (-1, -1, -1) := by
  simpa using m2CharTuple_mkSimpleMGraph p exL2Endpoints (-1) (-1) (-1)
    (by decide) (by decide) (by decide)

/-- Multiplicity tuple of $L_2 + I_1$: $(1, 1, 1, 1)$. -/
theorem exL2PlusI1_multiplicities : m2MultiplicityTuple exL2PlusI1 = (1, 1, 1, 1) :=
  m2MultiplicityTuple_mkSimpleMGraph exL2PlusI1Endpoints 1 1 1 1
    (by decide) (by decide) (by decide) (by decide)

/-- Character tuple of $L_2 + I_1$: $(0, 0, 0)$. -/
theorem exL2PlusI1_chars (p : ℕ) [Fact p.Prime] : m2CharTuple p exL2PlusI1 = (0, 0, 0) := by
  simpa using m2CharTuple_mkSimpleMGraph p exL2PlusI1Endpoints 0 0 0
    (by decide) (by decide) (by decide)

/-- Multiplicity tuple of $2L_1$: $(0, 2, 2, 0)$. -/
theorem exTwoL1_multiplicities : m2MultiplicityTuple exTwoL1 = (0, 2, 2, 0) :=
  m2MultiplicityTuple_mkSimpleMGraph exTwoL1Endpoints 0 2 2 0
    (by decide) (by decide) (by decide) (by decide)

/-- Character tuple of $2L_1$: $(0, 0, -4)$. -/
theorem exTwoL1_chars (p : ℕ) [Fact p.Prime] : m2CharTuple p exTwoL1 = (0, 0, -4) := by
  simpa using m2CharTuple_mkSimpleMGraph p exTwoL1Endpoints 0 0 (-4)
    (by decide) (by decide) (by decide)

/-- Multiplicity tuple of $2L_1 + I_1$: $(1, 2, 2, 0)$. -/
theorem exTwoL1PlusI1_multiplicities : m2MultiplicityTuple exTwoL1PlusI1 = (1, 2, 2, 0) :=
  m2MultiplicityTuple_mkSimpleMGraph exTwoL1PlusI1Endpoints 1 2 2 0
    (by decide) (by decide) (by decide) (by decide)

/-- Character tuple of $2L_1 + I_1$: $(1, 1, -3)$. -/
theorem exTwoL1PlusI1_chars (p : ℕ) [Fact p.Prime] : m2CharTuple p exTwoL1PlusI1 = (1, 1, -3) := by
  simpa using m2CharTuple_mkSimpleMGraph p exTwoL1PlusI1Endpoints 1 1 (-3)
    (by decide) (by decide) (by decide)

/-- Vertex-count identity $n = m_0 + 2 m_2 + m_1$ for a finite simple `m`-graph expressed via
`mCanonicalMultiplicity G 1`, `isolatedEdges G`, and `nonIsolatedVertices G`. -/
theorem mGraph_card_vertexSet_eq_m0_add_two_mul_isolatedEdges_add_nonIsolated {α : Type*} {m : ℕ}
    {G : Graph α (Fin m)} [G.Simple] (hG : IsMGraph G) [Finite V(G)] :
    Nat.card V(G) =
      mCanonicalMultiplicity G 1 + 2 * Nat.card (isolatedEdges G) +
        Nat.card (nonIsolatedVertices G) := by
  rw [mCanonicalMultiplicity_one hG]
  exact card_vertexSet_eq_isolated_add_two_mul_isolatedEdges_add_nonIsolated G

/-- The number of isolated edges equals the number of non-identity group elements with canonical
multiplicity $2$. -/
theorem card_isolatedEdges_eq_card_multiplicity_two {α : Type*} {m : ℕ} {G : Graph α (Fin m)}
    [G.Simple] (hG : IsMGraph G) [Finite V(G)] :
    Nat.card (isolatedEdges G) =
      Nat.card {a : EdgeGroup (Fin m) // a ≠ 1 ∧ mCanonicalMultiplicity G a = 2} := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun e : isolatedEdges G ↦
      ⟨edgeGen e.1.1, edgeGen_ne_one e.1.1,
        mCanonicalMultiplicity_edgeGen_of_mem_isolatedEdges hG e.2⟩) ⟨?_, ?_⟩)
  · intro _ _ h; exact Subtype.ext (Subtype.ext (edgeGen_injective (congrArg Subtype.val h)))
  · rintro ⟨a, ha1, ha2⟩
    rcases (mCanonicalMultiplicity_eq_two_iff hG ha1).mp ha2 with ⟨e, he, rfl⟩
    exact ⟨⟨e, he⟩, rfl⟩

/-- The number of non-isolated vertices equals the number of non-identity group elements with
canonical multiplicity $1$. -/
theorem card_nonIsolatedVertices_eq_card_multiplicity_one {α : Type*} {m : ℕ}
    {G : Graph α (Fin m)} [G.Simple] (hG : IsMGraph G) [Finite V(G)] :
    Nat.card (nonIsolatedVertices G) =
      Nat.card {a : EdgeGroup (Fin m) // a ≠ 1 ∧ mCanonicalMultiplicity G a = 1} := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun x : nonIsolatedVertices G ↦
      ⟨mGamma G x.1, by
          rw [← edgeGroupCongr_gamma_eq_mGamma hG x.1]
          simpa using gamma_ne_one_of_mem_nonIsolatedVertices G x.2,
        mCanonicalMultiplicity_mGamma_of_mem_nonIsolatedVertices hG x.2⟩) ⟨?_, ?_⟩)
  · intro x₁ x₂ h
    have hval : mGamma G x₁.1 = mGamma G x₂.1 := congrArg Subtype.val h
    rw [← edgeGroupCongr_gamma_eq_mGamma hG x₁.1, ← edgeGroupCongr_gamma_eq_mGamma hG x₂.1] at hval
    exact Subtype.ext (gamma_injOn_nonIsolatedVertices G x₁.2 x₂.2
      ((edgeGroupCongr (mEdgeSetEquiv hG)).injective hval))
  · rintro ⟨a, ha1, ha2⟩
    rcases (mCanonicalMultiplicity_eq_one_iff hG ha1).mp ha2 with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-- Multiplicity-count form of the vertex-count identity $n = m_0 + 2 m_2 + m_1$ for every finite
simple `m`-graph. -/
theorem mGraph_card_vertexSet_eq_multiplicity_counts {α : Type*} {m : ℕ} {G : Graph α (Fin m)}
    [G.Simple] (hG : IsMGraph G) [Finite V(G)] :
    Nat.card V(G) =
      mCanonicalMultiplicity G 1 +
        2 * Nat.card {a : EdgeGroup (Fin m) // a ≠ 1 ∧ mCanonicalMultiplicity G a = 2} +
        Nat.card {a : EdgeGroup (Fin m) // a ≠ 1 ∧ mCanonicalMultiplicity G a = 1} := by
  rw [← card_isolatedEdges_eq_card_multiplicity_two hG,
    ← card_nonIsolatedVertices_eq_card_multiplicity_one hG]
  exact mGraph_card_vertexSet_eq_m0_add_two_mul_isolatedEdges_add_nonIsolated hG

end ExamplesM2

/-! ### Examples for $m = 3$ and full character table for $L_3$ -/

section ExamplesM3

/-- Endpoint specification for the triangle $C_3$ ($n = 3$, $m = 3$). -/
@[expose] def exC3Endpoints : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (1, 2), (0, 2)]

/-- The triangle $3$-graph $C_3$. -/
abbrev exC3 : Graph (Fin 3) (Fin 3) := mkSimpleMGraph exC3Endpoints

lemma isMGraph_exC3 : IsMGraph exC3 := isMGraph_mkSimpleMGraph exC3Endpoints

instance instSimpleExC3 : exC3.Simple :=
  simple_mkSimpleMGraph exC3Endpoints (by decide) (by decide)

/-- Endpoint specification for the path $L_3$ ($n = 4$, $m = 3$). -/
@[expose] def exL3Endpoints : Fin 3 → Fin 4 × Fin 4 := ![(0, 1), (1, 2), (2, 3)]

/-- The path $3$-graph $L_3$ with edges $e_1 = \{x_1, x_2\}$, $e_2 = \{x_2, x_3\}$,
$e_3 = \{x_3, x_4\}$. -/
abbrev exL3 : Graph (Fin 4) (Fin 3) := mkSimpleMGraph exL3Endpoints

lemma isMGraph_exL3 : IsMGraph exL3 := isMGraph_mkSimpleMGraph exL3Endpoints

instance instSimpleExL3 : exL3.Simple :=
  simple_mkSimpleMGraph exL3Endpoints (by decide) (by decide)

/-- Endpoint specification for the star $K_{1,3}$ ($n = 4$, $m = 3$). -/
@[expose] def exK13Endpoints : Fin 3 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3)]

/-- The star $3$-graph $K_{1,3}$. -/
abbrev exK13 : Graph (Fin 4) (Fin 3) := mkSimpleMGraph exK13Endpoints

lemma isMGraph_exK13 : IsMGraph exK13 := isMGraph_mkSimpleMGraph exK13Endpoints

instance instSimpleExK13 : exK13.Simple :=
  simple_mkSimpleMGraph exK13Endpoints (by decide) (by decide)

/-- Endpoint specification for $L_2 + L_1$ ($n = 5$, $m = 3$): $L_2$ on $e_1, e_2$ and $L_1$ on
$e_3$. -/
@[expose] def exL2PlusL1Endpoints : Fin 3 → Fin 5 × Fin 5 := ![(0, 1), (1, 2), (3, 4)]

/-- The disjoint union $3$-graph $L_2 + L_1$. -/
abbrev exL2PlusL1 : Graph (Fin 5) (Fin 3) := mkSimpleMGraph exL2PlusL1Endpoints

lemma isMGraph_exL2PlusL1 : IsMGraph exL2PlusL1 := isMGraph_mkSimpleMGraph exL2PlusL1Endpoints

instance instSimpleExL2PlusL1 : exL2PlusL1.Simple :=
  simple_mkSimpleMGraph exL2PlusL1Endpoints (by decide) (by decide)

/-- Incidence values $\gamma(x_1), \gamma(x_2), \gamma(x_3), \gamma(x_4)$ for $L_3$. -/
theorem exL3_mGamma :
    mGamma exL3 ⟨0, trivial⟩ = edgeGen 0 ∧
      mGamma exL3 ⟨1, trivial⟩ = edgeGen 0 * edgeGen 1 ∧
      mGamma exL3 ⟨2, trivial⟩ = edgeGen 1 * edgeGen 2 ∧
      mGamma exL3 ⟨3, trivial⟩ = edgeGen 2 := by
  refine ⟨edgeGroup_ext fun i ↦ ?_, edgeGroup_ext fun i ↦ ?_,
    edgeGroup_ext fun i ↦ ?_, edgeGroup_ext fun i ↦ ?_⟩ <;>
    (fin_cases i <;> rw [edgeCoeff_mGamma_mkSimpleMGraph] <;> simp [exL3Endpoints])

/-- Ordered row of a character evaluated on the $8$ elements of $\mathbb{E}_3$ in the order
$(0, e_1, e_2, e_3, e_1 \oplus e_2, e_1 \oplus e_3, e_2 \oplus e_3, e_1 \oplus e_2 \oplus e_3)$. -/
noncomputable def m3Row {p : ℕ} [Fact p.Prime] (f : EdgeGroup (Fin 3) → AlgBar p) :
    AlgBar p × AlgBar p × AlgBar p × AlgBar p × AlgBar p × AlgBar p × AlgBar p × AlgBar p :=
  (f 1, f (edgeGen 0), f (edgeGen 1), f (edgeGen 2), f (edgeGen 0 * edgeGen 1),
    f (edgeGen 0 * edgeGen 2), f (edgeGen 1 * edgeGen 2), f (edgeGen 0 * edgeGen 1 * edgeGen 2))

private lemma m3Row_evalChar_simp (p : ℕ) [Fact p.Prime] (u : EdgeGroup (Fin 3)) :
    m3Row (evalChar p (dualChar u)) =
      (1, evalChar p (dualChar u) (edgeGen 0), evalChar p (dualChar u) (edgeGen 1),
        evalChar p (dualChar u) (edgeGen 2),
        evalChar p (dualChar u) (edgeGen 0) * evalChar p (dualChar u) (edgeGen 1),
        evalChar p (dualChar u) (edgeGen 0) * evalChar p (dualChar u) (edgeGen 2),
        evalChar p (dualChar u) (edgeGen 1) * evalChar p (dualChar u) (edgeGen 2),
        evalChar p (dualChar u) (edgeGen 0) * evalChar p (dualChar u) (edgeGen 1) *
          evalChar p (dualChar u) (edgeGen 2)) := by
  simp [m3Row, evalChar_one, evalChar_mul]

/-- The $4$ vertex character rows of $L_3$ across all $8$ elements of $\mathbb{E}_3$. -/
theorem exL3_vertex_char_table (p : ℕ) [Fact p.Prime] :
    m3Row (evalChar p (dualChar (mGamma exL3 ⟨0, trivial⟩))) = (1, -1, 1, 1, -1, -1, 1, -1) ∧
      m3Row (evalChar p (dualChar (mGamma exL3 ⟨1, trivial⟩))) = (1, -1, -1, 1, 1, -1, -1, 1) ∧
      m3Row (evalChar p (dualChar (mGamma exL3 ⟨2, trivial⟩))) = (1, 1, -1, -1, -1, -1, 1, 1) ∧
      m3Row (evalChar p (dualChar (mGamma exL3 ⟨3, trivial⟩))) = (1, 1, 1, -1, 1, -1, -1, -1) := by
  rcases exL3_mGamma with ⟨h0, h1, h2, h3⟩
  rw [h0, h1, h2, h3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [m3Row_evalChar_simp, evalChar_dualChar_mul, evalChar_dualChar_edgeGen_edgeGen]

/-- Ordered multiplicity $8$-tuple of a $3$-graph in the order
$(m_0, m_{e_1}, m_{e_2}, m_{e_3}, m_{e_{12}}, m_{e_{13}}, m_{e_{23}}, m_{e_{123}})$. -/
noncomputable def m3MultiplicityTuple {α : Type*} (G : Graph α (Fin 3)) [Finite V(G)] :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (mCanonicalMultiplicity G 1, mCanonicalMultiplicity G (edgeGen 0),
    mCanonicalMultiplicity G (edgeGen 1), mCanonicalMultiplicity G (edgeGen 2),
    mCanonicalMultiplicity G (edgeGen 0 * edgeGen 1),
    mCanonicalMultiplicity G (edgeGen 0 * edgeGen 2),
    mCanonicalMultiplicity G (edgeGen 1 * edgeGen 2),
    mCanonicalMultiplicity G (edgeGen 0 * edgeGen 1 * edgeGen 2))

/-- Ordered non-identity character $7$-tuple of a $3$-graph in the order
$(\chi(e_1), \chi(e_2), \chi(e_3), \chi(e_{12}), \chi(e_{13}), \chi(e_{23}), \chi(e_{123}))$. -/
noncomputable def m3CharTuple (p : ℕ) [Fact p.Prime] {α : Type*} (G : Graph α (Fin 3)) :
    AlgBar p × AlgBar p × AlgBar p × AlgBar p × AlgBar p × AlgBar p × AlgBar p :=
  (mGraphChar p G (edgeGen 0), mGraphChar p G (edgeGen 1), mGraphChar p G (edgeGen 2),
    mGraphChar p G (edgeGen 0 * edgeGen 1), mGraphChar p G (edgeGen 0 * edgeGen 2),
    mGraphChar p G (edgeGen 1 * edgeGen 2), mGraphChar p G (edgeGen 0 * edgeGen 1 * edgeGen 2))

private lemma m3_edgeSupport_01 :
    edgeSupport (edgeGen (0 : Fin 3) * edgeGen 1) = ({0, 1} : Finset (Fin 3)) := by
  ext i; fin_cases i <;> simp [mem_edgeSupport_iff]

private lemma m3_edgeSupport_02 :
    edgeSupport (edgeGen (0 : Fin 3) * edgeGen 2) = ({0, 2} : Finset (Fin 3)) := by
  ext i; fin_cases i <;> simp [mem_edgeSupport_iff]

private lemma m3_edgeSupport_12 :
    edgeSupport (edgeGen (1 : Fin 3) * edgeGen 2) = ({1, 2} : Finset (Fin 3)) := by
  ext i; fin_cases i <;> simp [mem_edgeSupport_iff]

private lemma m3_edgeSupport_012 :
    edgeSupport (edgeGen (0 : Fin 3) * edgeGen 1 * edgeGen 2) = ({0, 1, 2} : Finset (Fin 3)) := by
  ext i; fin_cases i <;> simp [mem_edgeSupport_iff]

private lemma m3MultiplicityTuple_mkSimpleMGraph {n : ℕ} (endpoints : Fin 3 → Fin n × Fin n)
    (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℕ)
    (h₀ : endpointMult endpoints ![0, 0, 0] = a₀) (h₁ : endpointMult endpoints ![1, 0, 0] = a₁)
    (h₂ : endpointMult endpoints ![0, 1, 0] = a₂) (h₃ : endpointMult endpoints ![0, 0, 1] = a₃)
    (h₁₂ : endpointMult endpoints ![1, 1, 0] = a₁₂) (h₁₃ : endpointMult endpoints ![1, 0, 1] = a₁₃)
    (h₂₃ : endpointMult endpoints ![0, 1, 1] = a₂₃)
    (h₁₂₃ : endpointMult endpoints ![1, 1, 1] = a₁₂₃) :
    m3MultiplicityTuple (mkSimpleMGraph endpoints) = (a₀, a₁, a₂, a₃, a₁₂, a₁₃, a₂₃, a₁₂₃) := by
  dsimp only [m3MultiplicityTuple]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_
    (Prod.ext ?_ ?_))))))
  · rw [mCanonicalMultiplicity_mkSimpleMGraph _ 1 ![0, 0, 0] (fun i ↦ by fin_cases i <;> simp), h₀]
  · rw [mCanonicalMultiplicity_mkSimpleMGraph _ (edgeGen 0) ![1, 0, 0]
      (fun i ↦ by fin_cases i <;> simp), h₁]
  · rw [mCanonicalMultiplicity_mkSimpleMGraph _ (edgeGen 1) ![0, 1, 0]
      (fun i ↦ by fin_cases i <;> simp), h₂]
  · rw [mCanonicalMultiplicity_mkSimpleMGraph _ (edgeGen 2) ![0, 0, 1]
      (fun i ↦ by fin_cases i <;> simp), h₃]
  · rw [mCanonicalMultiplicity_mkSimpleMGraph _ (edgeGen 0 * edgeGen 1) ![1, 1, 0]
      (fun i ↦ by fin_cases i <;> simp), h₁₂]
  · rw [mCanonicalMultiplicity_mkSimpleMGraph _ (edgeGen 0 * edgeGen 2) ![1, 0, 1]
      (fun i ↦ by fin_cases i <;> simp), h₁₃]
  · rw [mCanonicalMultiplicity_mkSimpleMGraph _ (edgeGen 1 * edgeGen 2) ![0, 1, 1]
      (fun i ↦ by fin_cases i <;> simp), h₂₃]
  · rw [mCanonicalMultiplicity_mkSimpleMGraph _ (edgeGen 0 * edgeGen 1 * edgeGen 2) ![1, 1, 1]
      (fun i ↦ by fin_cases i <;> simp), h₁₂₃]

private lemma m3CharTuple_mkSimpleMGraph (p : ℕ) [Fact p.Prime] {n : ℕ}
    (endpoints : Fin 3 → Fin n × Fin n) (c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ : ℤ)
    (h₁ : endpointChar endpoints {0} = c₁) (h₂ : endpointChar endpoints {1} = c₂)
    (h₃ : endpointChar endpoints {2} = c₃) (h₁₂ : endpointChar endpoints {0, 1} = c₁₂)
    (h₁₃ : endpointChar endpoints {0, 2} = c₁₃) (h₂₃ : endpointChar endpoints {1, 2} = c₂₃)
    (h₁₂₃ : endpointChar endpoints {0, 1, 2} = c₁₂₃) :
    m3CharTuple p (mkSimpleMGraph endpoints) =
      ((c₁ : AlgBar p), (c₂ : AlgBar p), (c₃ : AlgBar p), (c₁₂ : AlgBar p),
        (c₁₃ : AlgBar p), (c₂₃ : AlgBar p), (c₁₂₃ : AlgBar p)) := by
  dsimp only [m3CharTuple]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))))
  · rw [mGraphChar_mkSimpleMGraph p endpoints (edgeGen 0) {0} (edgeSupport_edgeGen 0), h₁]
  · rw [mGraphChar_mkSimpleMGraph p endpoints (edgeGen 1) {1} (edgeSupport_edgeGen 1), h₂]
  · rw [mGraphChar_mkSimpleMGraph p endpoints (edgeGen 2) {2} (edgeSupport_edgeGen 2), h₃]
  · rw [mGraphChar_mkSimpleMGraph p endpoints (edgeGen 0 * edgeGen 1) {0, 1} m3_edgeSupport_01, h₁₂]
  · rw [mGraphChar_mkSimpleMGraph p endpoints (edgeGen 0 * edgeGen 2) {0, 2} m3_edgeSupport_02, h₁₃]
  · rw [mGraphChar_mkSimpleMGraph p endpoints (edgeGen 1 * edgeGen 2) {1, 2} m3_edgeSupport_12, h₂₃]
  · rw [mGraphChar_mkSimpleMGraph p endpoints (edgeGen 0 * edgeGen 1 * edgeGen 2) {0, 1, 2}
      m3_edgeSupport_012, h₁₂₃]

/-- Multiplicity tuple of $C_3$: $(0, 0, 0, 0, 1, 1, 1, 0)$. -/
theorem exC3_multiplicities : m3MultiplicityTuple exC3 = (0, 0, 0, 0, 1, 1, 1, 0) :=
  m3MultiplicityTuple_mkSimpleMGraph exC3Endpoints 0 0 0 0 1 1 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Character tuple of $C_3$: $(-1, -1, -1, -1, -1, -1, 3)$. -/
theorem exC3_chars (p : ℕ) [Fact p.Prime] :
    m3CharTuple p exC3 = (-1, -1, -1, -1, -1, -1, 3) := by
  simpa using m3CharTuple_mkSimpleMGraph p exC3Endpoints (-1) (-1) (-1) (-1) (-1) (-1) 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Multiplicity tuple of $L_3$: $(0, 1, 0, 1, 1, 0, 1, 0)$. -/
theorem exL3_multiplicities : m3MultiplicityTuple exL3 = (0, 1, 0, 1, 1, 0, 1, 0) :=
  m3MultiplicityTuple_mkSimpleMGraph exL3Endpoints 0 1 0 1 1 0 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Character tuple of $L_3$: $(0, 0, 0, 0, -4, 0, 0)$. -/
theorem exL3_chars (p : ℕ) [Fact p.Prime] : m3CharTuple p exL3 = (0, 0, 0, 0, -4, 0, 0) := by
  simpa using m3CharTuple_mkSimpleMGraph p exL3Endpoints 0 0 0 0 (-4) 0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Full $8$-element character row of $L_3$ (column sums of the $4 \times 8$ table):
$(4, 0, 0, 0, 0, -4, 0, 0)$. -/
theorem exL3_full_char_row (p : ℕ) [Fact p.Prime] :
    m3Row (mGraphChar p exL3) = (4, 0, 0, 0, 0, -4, 0, 0) := by
  have h1 : mGraphChar p exL3 1 = 4 := by
    rw [mGraphChar_mkSimpleMGraph p exL3Endpoints 1 ∅ edgeSupport_one,
      show endpointChar exL3Endpoints ∅ = 4 by decide]; norm_num
  exact Prod.ext h1 (exL3_chars p)

/-- Multiplicity tuple of $K_{1,3}$: $(0, 1, 1, 1, 0, 0, 0, 1)$. -/
theorem exK13_multiplicities : m3MultiplicityTuple exK13 = (0, 1, 1, 1, 0, 0, 0, 1) :=
  m3MultiplicityTuple_mkSimpleMGraph exK13Endpoints 0 1 1 1 0 0 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Character tuple of $K_{1,3}$: $(0, 0, 0, 0, 0, 0, -4)$. -/
theorem exK13_chars (p : ℕ) [Fact p.Prime] : m3CharTuple p exK13 = (0, 0, 0, 0, 0, 0, -4) := by
  simpa using m3CharTuple_mkSimpleMGraph p exK13Endpoints 0 0 0 0 0 0 (-4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Multiplicity tuple of $L_2 + L_1$: $(0, 1, 1, 2, 1, 0, 0, 0)$. -/
theorem exL2PlusL1_multiplicities : m3MultiplicityTuple exL2PlusL1 = (0, 1, 1, 2, 1, 0, 0, 0) :=
  m3MultiplicityTuple_mkSimpleMGraph exL2PlusL1Endpoints 0 1 1 2 1 0 0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Character tuple of $L_2 + L_1$: $(1, 1, 1, 1, -3, -3, -3)$. -/
theorem exL2PlusL1_chars (p : ℕ) [Fact p.Prime] :
    m3CharTuple p exL2PlusL1 = (1, 1, 1, 1, -3, -3, -3) := by
  simpa using m3CharTuple_mkSimpleMGraph p exL2PlusL1Endpoints 1 1 1 1 (-3) (-3) (-3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- No finite simple $3$-graph can simultaneously have $m_{e_2} = 2$ and $m_{e_1 \oplus e_2} = 1$:
if $e_2$ is an isolated edge, then every vertex incident to $e_2$ lies in $\varepsilon(I_E)$ and
cannot lie in $V_\gamma$. -/
theorem no_simple_3graph_with_isolated_e2_and_e12 {α : Type*} {G : Graph α (Fin 3)} [G.Simple]
    (hG : IsMGraph G) [Finite V(G)] :
    ¬ (mCanonicalMultiplicity G (edgeGen 1) = 2 ∧
        mCanonicalMultiplicity G (edgeGen 0 * edgeGen 1) = 1) := by
  rintro ⟨hm2, hm12⟩
  rcases (mCanonicalMultiplicity_eq_two_iff hG (edgeGen_ne_one 1)).mp hm2 with ⟨e, he, hge⟩
  have he1 : e.1 = 1 := edgeGen_injective hge.symm
  have h12_ne : edgeGen (0 : Fin 3) * edgeGen 1 ≠ 1 := fun h ↦ by
    have hc := congrArg (fun a ↦ edgeCoeff a 0) h; simp at hc
  rcases (mCanonicalMultiplicity_eq_one_iff hG h12_ne).mp hm12 with ⟨x, hx, hgx⟩
  have hmem : (1 : Fin 3) ∈ edgeSupport (mGamma G x) := by rw [← hgx, mem_edgeSupport_iff]; simp
  have hinc : G.Inc e.1 x.1 := he1 ▸ (mem_edgeSupport_mGamma_iff G x 1).mp hmem
  exact ((mem_nonIsolatedVertices_iff G x).mp hx).2
    ((mem_isolatedEdgeEndpoints_iff G x).mpr ⟨e, he, hinc⟩)

end ExamplesM3

end Papers.arxiv_2607_15287
