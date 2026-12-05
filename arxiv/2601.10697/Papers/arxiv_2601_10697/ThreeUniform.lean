module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manuj Mukherjee, Sagnik Chatterjee, Alhad Sethi, "Perfect Secret Key Generation for a Class of
Hypergraphical Sources", arXiv:2601.10697 (v3), https://arxiv.org/abs/2601.10697. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_10697/README.md. -/

public import Papers.arxiv_2601_10697.Multiterminal
public import Papers.arxiv_2601_10697.MultigraphPacking

import Mathlib.Tactic

/-!
# Secret Key Generation Scheme for $3$-Uniform Hypergraphs

This module formalizes Section IV and Appendix C of Manuj Mukherjee, Sagnik Chatterjee, and Alhad
Sethi, *"Perfect Secret Key Generation for a Class of Hypergraphical Sources"*
(`arXiv:2601.10697v3`).

## Main declarations

* `cycleHyperedge`, `cycleInducingLinearCommSchemeOfCycle`, `cycleInducingLinearCommScheme`,
  `achievesPerfectOmniscience_cycleInducingLinearCommScheme`, `prop_induced_cycle`: Proposition 7
  (`lem:induced_cycle`, Section IV lines 319–325 & Appendix C lines 436–461), constructing the
  $(m - 3)$-bit linear perfect omniscience scheme and $2$-bit perfect secret key for a
  cycle-inducing $3$-uniform hypergraph.
* `edgeReuseNum`, `exists_packed_linearOmniscience_three_uniform`, `theorem_three_uniform`,
  `theorem_three_uniform_simple`, `theorem_three_uniform_sup`, `theorem_three_uniform_sup_simple`,
  `isTypeSHypergraph_and_capacity_of_three_uniform`,
  `isTypeSHypergraph_and_capacity_of_three_uniform_simple`: Theorem 8 (`th:3unif`, Section IV
  lines 337–344 & Appendix C lines 463–471), packing fictitious copies of a (multiset)
  $3$-uniform hypergraph into $\sum_{i \in A} p_i$ cycle-inducing subhypergraphs to generate a
  perfect secret key of rate $\frac{2}{n} \sum_{i \in A} p_i$.
* `corollary_generic_complete_even`, `corollary_generic_complete_odd`,
  `corollary_generic_complete`: Corollary 9 (`lem:generic_complete`, Section IV lines 349–355 &
  Appendix C lines 580–595), capacity-achieving perfect secret key generation for $K_{m, 3}$
  ($m \ge 4$).
* `corollary_generic_hamdecomp`, `corollary_generic_hamdecomp_simple`, `multisetWitnessVerts`,
  `corollary_generic_hamdecomp_multiset_witness`: Corollary 10 (`lem:generic_hamdecomp`,
  Section IV lines 359–365 & Appendix C lines 599–607), capacity optimality and
  Type-$\mathcal{S}$ property for (multiset) $3$-uniform star hypergraphs whose projected
  multigraph admits a Hamiltonian decomposition, together with a concrete non-simple witness.
* `corollary_generic_kite`, `corollary_generic_kite_fin`: Corollary 11 (`lem:generic_kite`,
  Section IV lines 369–375 & Appendix C lines 610–622), capacity optimality and
  Type-$\mathcal{S}$ property for Hollow 3D Kite hypergraphs on $m = 4r + 1$ vertices.

## Source correspondence

* Section IV, Proposition 7 (`lem:induced_cycle`) & Appendix C lines 436–461 $\leftrightarrow$
  `cycleInducingLinearCommScheme`, `achievesPerfectOmniscience_cycleInducingLinearCommScheme`,
  `prop_induced_cycle`.
* Section IV, Theorem 8 (`th:3unif`) & Appendix C lines 463–471 $\leftrightarrow$
  `edgeReuseNum`, `exists_packed_linearOmniscience_three_uniform`, `theorem_three_uniform`,
  `theorem_three_uniform_simple`, `theorem_three_uniform_sup`,
  `theorem_three_uniform_sup_simple`, `isTypeSHypergraph_and_capacity_of_three_uniform`,
  `isTypeSHypergraph_and_capacity_of_three_uniform_simple`.
* Section IV, Corollary 9 (`lem:generic_complete`) & Appendix C lines 580–595 $\leftrightarrow$
  `corollary_generic_complete_even`, `corollary_generic_complete_odd`,
  `corollary_generic_complete`.
* Section IV, Corollary 10 (`lem:generic_hamdecomp`) & Appendix C lines 599–607 $\leftrightarrow$
  `corollary_generic_hamdecomp`, `corollary_generic_hamdecomp_simple`,
  `corollary_generic_hamdecomp_multiset_witness`.
* Section IV, Corollary 11 (`lem:generic_kite`) & Appendix C lines 610–622 $\leftrightarrow$
  `corollary_generic_kite`, `corollary_generic_kite_fin`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_10697

open scoped BigOperators
open Finset InformationTheory Matrix

/-! ## Section 1: Proposition 7 (`lem:induced_cycle`) — Cycle-Inducing $3$-Uniform Hypergraphs -/

section InducedCycle

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- The $r$-th hyperedge $e_r = \{i, v_r, v_{r+1}\}$ of a cycle-inducing $3$-uniform hypergraph
with anchor $i$ and cyclic vertex ordering $c$ on $\mathcal{M} \setminus \{i\}$
(Appendix C, line 438). -/
def cycleHyperedge (i : M)
    (c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)})
    (r : ZMod (Finset.univ.erase i : Finset M).card) : Finset M :=
  insert i ({(c r).1, (c (r + 1)).1} : Finset M)

/-- Definitional unfolding of `cycleHyperedge`. -/
theorem cycleHyperedge_def (i : M)
    (c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)})
    (r : ZMod (Finset.univ.erase i : Finset M).card) :
    cycleHyperedge i c r = insert i ({(c r).1, (c (r + 1)).1} : Finset M) := by rfl

/-- Erasing the anchor $i$ from `cycleHyperedge i c r` yields the cycle edge $\{v_r, v_{r+1}\}$. -/
@[simp, grind =]
theorem erase_cycleHyperedge (i : M)
    (c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)})
    (r : ZMod (Finset.univ.erase i : Finset M).card) :
    (cycleHyperedge i c r).erase i = ({(c r).1, (c (r + 1)).1} : Finset M) := by
  have hi₁ : (c r).1 ≠ i := (Finset.mem_erase.mp (c r).2).1
  have hi₂ : (c (r + 1)).1 ≠ i := (Finset.mem_erase.mp (c (r + 1)).2).1
  have hnotMem : i ∉ ({(c r).1, (c (r + 1)).1} : Finset M) := by
    simp [hi₁.symm, hi₂.symm]
  rw [cycleHyperedge_def, Finset.erase_insert hnotMem]

/-- When $m \ge 4$, the map $r \mapsto \mathrm{cycleHyperedge}\,i\,c\,r$ is injective. -/
theorem cycleHyperedge_injective (hm : 4 ≤ Fintype.card M) (i : M)
    (c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)}) :
    Function.Injective (cycleHyperedge i c) := by
  have hk : 3 ≤ (Finset.univ.erase i : Finset M).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
  have hv : Function.Injective (fun j : ZMod (Finset.univ.erase i : Finset M).card ↦ (c j).1) :=
    Subtype.val_injective.comp c.injective
  intro r₁ r₂ h
  have herase := congrArg (fun e : Finset M ↦ e.erase i) h
  rw [erase_cycleHyperedge, erase_cycleHyperedge] at herase
  exact pair_injective_of_injective hk hv herase

/-- Every `cycleHyperedge i c r` belongs to `E` when `E = starEdges E i` and
`projectedEdges E i = cycleEdgeSet (fun j ↦ (c j).1)`. -/
theorem cycleHyperedge_mem {E : Finset (Finset M)} {i : M} (hm : 4 ≤ Fintype.card M)
    (hstar : E = starEdges E i)
    {c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)}}
    (hproj : projectedEdges E i = cycleEdgeSet (fun j ↦ (c j).1))
    (r : ZMod (Finset.univ.erase i : Finset M).card) :
    cycleHyperedge i c r ∈ E := by
  have hk : 3 ≤ (Finset.univ.erase i : Finset M).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
  have : NeZero (Finset.univ.erase i : Finset M).card := ⟨by omega⟩
  have hmem_cyc : ({(c r).1, (c (r + 1)).1} : Finset M) ∈ projectedEdges E i := by
    rw [hproj, mem_cycleEdgeSet]
    exact ⟨r, rfl⟩
  rw [hstar, cycleHyperedge_def]
  exact insert_mem_starEdges_of_mem_projectedEdges hmem_cyc

/-- Every hyperedge $e \in E$ of a cycle-inducing hypergraph is of the form
`cycleHyperedge i c r`. -/
theorem exists_cycleHyperedge_eq {E : Finset (Finset M)} {i : M} (hm : 4 ≤ Fintype.card M)
    (hstar : E = starEdges E i)
    {c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)}}
    (hproj : projectedEdges E i = cycleEdgeSet (fun j ↦ (c j).1))
    {e : Finset M} (he : e ∈ E) :
    ∃ r : ZMod (Finset.univ.erase i : Finset M).card, cycleHyperedge i c r = e := by
  have hk : 3 ≤ (Finset.univ.erase i : Finset M).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
  have : NeZero (Finset.univ.erase i : Finset M).card := ⟨by omega⟩
  have he_star : e ∈ starEdges E i := hstar ▸ he
  have hie : i ∈ e := (mem_starEdges.mp he_star).2
  have herase : e.erase i ∈ cycleEdgeSet (fun j ↦ (c j).1) := by
    rw [← hproj, mem_projectedEdges]
    exact ⟨e, he, hie, rfl⟩
  obtain ⟨r, hr⟩ := mem_cycleEdgeSet.mp herase
  refine ⟨r, ?_⟩
  rw [cycleHyperedge_def, hr, Finset.insert_erase hie]

/-- Anchor $i$ belongs to `cycleHyperedge i c r`. -/
theorem anchor_mem_cycleHyperedge (i : M)
    (c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)})
    (r : ZMod (Finset.univ.erase i : Finset M).card) :
    i ∈ cycleHyperedge i c r := by
  rw [cycleHyperedge_def]
  exact Finset.mem_insert_self i _

/-- Vertex $(c\,r).1$ belongs to `cycleHyperedge i c r`. -/
theorem mem_cycleHyperedge_self (i : M)
    (c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)})
    (r : ZMod (Finset.univ.erase i : Finset M).card) :
    (c r).1 ∈ cycleHyperedge i c r := by
  rw [cycleHyperedge_def]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/-- Vertex $(c\,r).1$ belongs to `cycleHyperedge i c (r - 1)`. -/
theorem mem_cycleHyperedge_sub_one (i : M)
    (c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)})
    (r : ZMod (Finset.univ.erase i : Finset M).card) :
    (c r).1 ∈ cycleHyperedge i c (r - 1) := by
  have hsub : r - 1 + 1 = r := sub_add_cancel r 1
  rw [cycleHyperedge_def, hsub]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- Message row vector in $\{0, 1\}^{\mathcal{E}^{(1)}}$ summing the three hyperedges
$e_1, e_2, e_3$ at blocklength $1$. -/
def tripleEdgeRow (E : Finset (Finset M)) (e₁ e₂ e₃ : Finset M) :
    fictitiousCopies E 1 → ZMod 2 :=
  fun ej ↦
    (if ej.1.1 = e₁ then 1 else 0) +
    (if ej.1.1 = e₂ then 1 else 0) +
    (if ej.1.1 = e₃ then 1 else 0)

omit [Fintype M] in
/-- Evaluating the dot product of `tripleEdgeRow E e₁ e₂ e₃` against
$\xi : \mathcal{E}^{(1)} \to \mathrm{ZMod}\,2$. -/
theorem dotProduct_tripleEdgeRow {E : Finset (Finset M)} {e₁ e₂ e₃ : Finset M}
    (he₁ : e₁ ∈ E) (he₂ : e₂ ∈ E) (he₃ : e₃ ∈ E) (ξ : fictitiousCopies E 1 → ZMod 2) :
    dotProduct (tripleEdgeRow E e₁ e₂ e₃) ξ =
      ξ ⟨(e₁, 0), mem_fictitiousCopies.mpr he₁⟩ +
      ξ ⟨(e₂, 0), mem_fictitiousCopies.mpr he₂⟩ +
      ξ ⟨(e₃, 0), mem_fictitiousCopies.mpr he₃⟩ := by
  have hsingle : ∀ (e : Finset M) (he : e ∈ E),
      (∑ ej : fictitiousCopies E 1, (if ej.1.1 = e then (1 : ZMod 2) else 0) * ξ ej) =
        ξ ⟨(e, 0), mem_fictitiousCopies.mpr he⟩ := fun e he ↦ by
    let ej₀ : fictitiousCopies E 1 := ⟨(e, 0), mem_fictitiousCopies.mpr he⟩
    have hiff : ∀ ej : fictitiousCopies E 1, ej.1.1 = e ↔ ej = ej₀ := fun ⟨⟨e', t⟩, he'⟩ ↦ by
      have ht : t = 0 := Subsingleton.elim t 0
      subst ht
      exact ⟨fun h ↦ Subtype.ext (Prod.ext h rfl), fun h ↦ congrArg (fun x ↦ x.1.1) h⟩
    simp_rw [hiff, ite_mul, one_mul, zero_mul]
    simp [ej₀]
  change (∑ ej : fictitiousCopies E 1, tripleEdgeRow E e₁ e₂ e₃ ej * ξ ej) = _
  dsimp only [tripleEdgeRow]
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hsingle e₁ he₁, hsingle e₂ he₂, hsingle e₃ he₃]

/-- The $s$-th message row ($0 \le s < k - 2$, where $k = m - 1$) sent by anchor $i$ in the proof of
Proposition 7 (Appendix C, lines 442–460):
* In **Case I** ($k \not\equiv 1 \pmod 3$) or for $s < k - 3$ in **Case II**, anchor $i$ sends
  $\xi_{e_s} + \xi_{e_{s+1}} + \xi_{e_{s+2}}$.
* For the final message $s = k - 3$ in **Case II** ($k \equiv 1 \pmod 3$), anchor $i$ sends
  $\xi_{e_{k-2}} + \xi_{e_{k-1}} + \xi_{e_0}$. -/
def cycleInducingAnchorRow (E : Finset (Finset M)) (i : M)
    (c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)})
    (s : Fin (Fintype.card M - 3)) : fictitiousCopies E 1 → ZMod 2 :=
  let k := (Finset.univ.erase i : Finset M).card
  if k % 3 = 1 ∧ s.1 = k - 3 then
    tripleEdgeRow E
      (cycleHyperedge i c ((k - 2 : ℕ) : ZMod k))
      (cycleHyperedge i c ((k - 1 : ℕ) : ZMod k))
      (cycleHyperedge i c ((0 : ℕ) : ZMod k))
  else
    tripleEdgeRow E
      (cycleHyperedge i c ((s.1 : ℕ) : ZMod k))
      (cycleHyperedge i c ((s.1 + 1 : ℕ) : ZMod k))
      (cycleHyperedge i c ((s.1 + 2 : ℕ) : ZMod k))

/-- Wrap-around evaluation of `cycleInducingAnchorRow` for the final message $s = k - 3$ in
Case II ($k \equiv 1 \pmod 3$). -/
theorem cycleInducingAnchorRow_of_true (E : Finset (Finset M)) (i : M)
    (c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)})
    (s : Fin (Fintype.card M - 3))
    (h : (Finset.univ.erase i : Finset M).card % 3 = 1 ∧
      s.1 = (Finset.univ.erase i : Finset M).card - 3) :
    cycleInducingAnchorRow E i c s =
      tripleEdgeRow E
        (cycleHyperedge i c
          (((Finset.univ.erase i : Finset M).card - 2 : ℕ) :
            ZMod (Finset.univ.erase i : Finset M).card))
        (cycleHyperedge i c
          (((Finset.univ.erase i : Finset M).card - 1 : ℕ) :
            ZMod (Finset.univ.erase i : Finset M).card))
        (cycleHyperedge i c (((0 : ℕ) : ZMod (Finset.univ.erase i : Finset M).card))) := by
  dsimp only [cycleInducingAnchorRow]
  simp only [h, and_self, ↓reduceIte]

/-- Consecutive-triple evaluation of `cycleInducingAnchorRow` when $\neg(k \equiv 1 \pmod 3 \land
s = k - 3)$. -/
theorem cycleInducingAnchorRow_of_false (E : Finset (Finset M)) (i : M)
    (c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)})
    (s : Fin (Fintype.card M - 3))
    (h : ¬ ((Finset.univ.erase i : Finset M).card % 3 = 1 ∧
      s.1 = (Finset.univ.erase i : Finset M).card - 3)) :
    cycleInducingAnchorRow E i c s =
      tripleEdgeRow E
        (cycleHyperedge i c ((s.1 : ℕ) : ZMod (Finset.univ.erase i : Finset M).card))
        (cycleHyperedge i c ((s.1 + 1 : ℕ) : ZMod (Finset.univ.erase i : Finset M).card))
        (cycleHyperedge i c ((s.1 + 2 : ℕ) : ZMod (Finset.univ.erase i : Finset M).card)) := by
  dsimp only [cycleInducingAnchorRow]
  simp only [h, ↓reduceIte]

/-- Explicit $(m - 3)$-bit linear communication scheme for a cycle-inducing $3$-uniform hypergraph
`E` with anchor `i` and cyclic ordering `c` (Appendix C, proof of Proposition 7, lines 440–460). -/
def cycleInducingLinearCommSchemeOfCycle {E : Finset (Finset M)} {i : M}
    (hstar : E = starEdges E i)
    (c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)}) :
    LinearCommScheme E id 1 where
  numMsgs p := if p = i then Fintype.card M - 3 else 0
  mat p row :=
    if hp : p = i then
      cycleInducingAnchorRow E i c (Fin.cast (by simp [hp]) row)
    else
      Fin.elim0 (Fin.cast (by simp [hp]) row)
  local_support p row ej _ := by
    by_cases hp : p = i
    · subst hp
      have heE : ej.1.1 ∈ E := mem_fictitiousCopies.mp ej.2
      have he_star : ej.1.1 ∈ starEdges E p := hstar ▸ heE
      exact (mem_starEdges.mp he_star).2
    · exact Fin.elim0 (Fin.cast (by simp [hp]) row)

/-- Definitional unfolding of `cycleInducingLinearCommSchemeOfCycle`. -/
theorem cycleInducingLinearCommSchemeOfCycle_def {E : Finset (Finset M)} {i : M}
    (hstar : E = starEdges E i)
    (c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)}) :
    (cycleInducingLinearCommSchemeOfCycle hstar c).numMsgs =
      fun p ↦ if p = i then Fintype.card M - 3 else 0 := by rfl

/-- The total number of bits transmitted by `cycleInducingLinearCommSchemeOfCycle` is
$|\mathcal{M}| - 3$. -/
@[simp, grind =]
theorem totalBits_cycleInducingLinearCommSchemeOfCycle {E : Finset (Finset M)} {i : M}
    (hstar : E = starEdges E i)
    (c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)}) :
    (cycleInducingLinearCommSchemeOfCycle hstar c).totalBits = Fintype.card M - 3 := by
  rw [LinearCommScheme.totalBits_def]
  dsimp [cycleInducingLinearCommSchemeOfCycle]
  simp

/-! ### Propagation Lemmas for Sliding Triple Equations over `ZMod 2` -/

private lemma zmod2_third_zero_of_add_three {x y z : ZMod 2} (h : x + y + z = 0)
    (hx : x = 0) (hy : y = 0) : z = 0 := by
  subst hx; subst hy; simpa using h

private lemma zmod2_first_zero_of_add_three {x y z : ZMod 2} (h : x + y + z = 0)
    (hy : y = 0) (hz : z = 0) : x = 0 := by
  subst hy; subst hz; simpa using h

private lemma zmod2_second_zero_of_add_three {x y z : ZMod 2} (h : x + y + z = 0)
    (hx : x = 0) (hz : z = 0) : y = 0 := by
  subst hx; subst hz; simpa using h

private lemma zmod2_eq_of_triple :
    ∀ {w x y z : ZMod 2}, w + x + y = 0 → x + y + z = 0 → z = w := by
  decide

/-- Forward and backward propagation of two consecutive zeros $a_t = a_{t+1} = 0$ along sliding
triple equations $a_s + a_{s+1} + a_{s+2} = 0$ in `ZMod 2`. -/
private lemma eq_zero_of_consecutive_zeros {a : ℕ → ZMod 2} {N : ℕ}
    (htriple : ∀ s, s + 2 ≤ N → a s + a (s + 1) + a (s + 2) = 0)
    {t : ℕ} (ht : t + 1 ≤ N) (ht0 : a t = 0) (ht1 : a (t + 1) = 0) :
    ∀ m ≤ N, a m = 0 := by
  have hfwd : ∀ d, t + d ≤ N → a (t + d) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      rcases d with _ | _ | d'
      · simpa using ht0
      · simpa using ht1
      · have htr := htriple (t + d') (by omega)
        have h0 : a (t + d') = 0 := ih d' (by omega) (by omega)
        have h1 : a (t + d' + 1) = 0 := by
          simpa [Nat.add_assoc] using ih (d' + 1) (by omega) (by omega)
        simpa [Nat.add_assoc] using zmod2_third_zero_of_add_three htr h0 h1
  have hbwd : ∀ d ≤ t, a (t - d) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      rcases d with _ | d'
      · simpa using ht0
      · have htr := htriple (t - (d' + 1)) (by omega)
        have h1 : a (t - (d' + 1) + 1) = 0 := by
          have heq : t - (d' + 1) + 1 = t - d' := by omega
          rw [heq]; exact ih d' (by omega) (by omega)
        have h2 : a (t - (d' + 1) + 2) = 0 := by
          rcases d' with _ | d''
          · have heq : t - 1 + 2 = t + 1 := by omega
            rw [heq]; exact ht1
          · have heq : t - (d'' + 1 + 1) + 2 = t - d'' := by omega
            rw [heq]; exact ih d'' (by omega) (by omega)
        exact zmod2_first_zero_of_add_three htr h1 h2
  intro m hm
  by_cases htm : t ≤ m
  · have heq : m = t + (m - t) := by omega
    rw [heq]; exact hfwd (m - t) (by omega)
  · have heq : m = t - (t - m) := by omega
    rw [heq]; exact hbwd (t - m) (by omega)

/-- Period-$3$ propagation $a_0 = 0 \implies a_{3c} = 0$ along sliding triple equations
$a_s + a_{s+1} + a_{s+2} = 0$ in `ZMod 2`. -/
private lemma eq_zero_mul_three {a : ℕ → ZMod 2} {N : ℕ}
    (htriple : ∀ s, s + 2 ≤ N → a s + a (s + 1) + a (s + 2) = 0)
    (h0 : a 0 = 0) :
    ∀ c, 3 * c ≤ N → a (3 * c) = 0 := by
  intro c
  induction c with
  | zero => intro _; simpa using h0
  | succ c ih =>
    intro hc
    have h₁ := htriple (3 * c) (by omega)
    have h₂ := htriple (3 * c + 1) (by omega)
    have heq : a (3 * c + 3) = a (3 * c) := zmod2_eq_of_triple h₁ h₂
    have h3 : 3 * (c + 1) = 3 * c + 3 := by ring
    rw [h3, heq, ih (by omega)]

/-- **Proposition 7 (`lem:induced_cycle`, Perfect Omniscience — Appendix C lines 436–461)**:
For any cycle-inducing $3$-uniform hypergraph `E` with anchor `i` and cyclic ordering `c`,
`cycleInducingLinearCommSchemeOfCycle hstar c` achieves perfect omniscience. -/
theorem achievesPerfectOmniscience_cycleInducingLinearCommSchemeOfCycle
    {E : Finset (Finset M)} {i : M} (hm : 4 ≤ Fintype.card M)
    (hstar : E = starEdges E i)
    {c : ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)}}
    (hproj : projectedEdges E i = cycleEdgeSet (fun j ↦ (c j).1)) :
    (cycleInducingLinearCommSchemeOfCycle hstar c).AchievesPerfectOmniscience := by
  let S := cycleInducingLinearCommSchemeOfCycle hstar c
  let k := (Finset.univ.erase i : Finset M).card
  have hk_eq : k = Fintype.card M - 1 := by
    dsimp [k]; rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have hk3 : 3 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  rw [LinearCommScheme.achievesPerfectOmniscience_iff_injective]
  intro p ξ₁ ξ₂ heq
  have hobs_eq :
      hypergraphBlockPartyObs E id 1 p ξ₁ = hypergraphBlockPartyObs E id 1 p ξ₂ :=
    congrArg Prod.fst heq
  have hcomm_eq : S.comm ξ₁ = S.comm ξ₂ := congrArg Prod.snd heq
  let ξ : fictitiousCopies E 1 → ZMod 2 := ξ₁ - ξ₂
  have hobs_zero : ∀ (e : Finset M) (he : e ∈ E), p ∈ e →
      ξ ⟨(e, 0), mem_fictitiousCopies.mpr he⟩ = 0 := fun e he hpe ↦ by
    have hval := congrFun (congrFun hobs_eq 0) ⟨e, mem_vertexIncidentEdges.mpr ⟨he, hpe⟩⟩
    rw [hypergraphBlockPartyObs_apply, hypergraphBlockPartyObs_apply] at hval
    exact sub_eq_zero.mpr hval
  have hrow_zero : ∀ s : Fin (Fintype.card M - 3),
      dotProduct (cycleInducingAnchorRow E i c s) ξ = 0 := fun s ↦ by
    let s' : Fin (S.numMsgs i) :=
      Fin.cast (by simp [S, cycleInducingLinearCommSchemeOfCycle]) s
    have hval := congrFun (congrFun hcomm_eq i) s'
    rw [LinearCommScheme.comm_def, LinearCommScheme.comm_def] at hval
    dsimp only at hval
    rw [LinearCommScheme.partyMsg_def, LinearCommScheme.partyMsg_def] at hval
    have hsub : ((S.mat i).mulVec ξ₁ - (S.mat i).mulVec ξ₂) s' = 0 :=
      sub_eq_zero.mpr hval
    rw [← Matrix.mulVec_sub] at hsub
    have hmat_i : S.mat i s' = cycleInducingAnchorRow E i c s := by
      simp only [S, cycleInducingLinearCommSchemeOfCycle, ↓reduceDIte]
      rfl
    change dotProduct (S.mat i s') ξ = 0 at hsub
    rwa [hmat_i] at hsub
  let a : ℕ → ZMod 2 := fun t ↦
    ξ ⟨(cycleHyperedge i c ((t : ℕ) : ZMod k), 0),
      mem_fictitiousCopies.mpr (cycleHyperedge_mem hm hstar hproj ((t : ℕ) : ZMod k))⟩
  have ha_zero : ∀ t < k, a t = 0 := by
    by_cases hp : p = i
    · intro t _
      subst hp
      exact hobs_zero _ (cycleHyperedge_mem hm hstar hproj _) (anchor_mem_cycleHyperedge p c _)
    · let r : ZMod k := c.symm ⟨p, Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩⟩
      have hcr : (c r).1 = p := congrArg Subtype.val (c.apply_symm_apply _)
      let j : ℕ := r.val
      have hj_lt : j < k := ZMod.val_lt r
      have hj_cast : ((j : ℕ) : ZMod k) = r := ZMod.natCast_zmod_val r
      have haj : a j = 0 := by
        dsimp [a]
        refine hobs_zero _ (cycleHyperedge_mem hm hstar hproj _) ?_
        rw [hj_cast, ← hcr]
        exact mem_cycleHyperedge_self i c r
      have haj_prev : (j = 0 → a (k - 1) = 0) ∧ (1 ≤ j → a (j - 1) = 0) := by
        refine ⟨fun hj0 ↦ ?_, fun hj1 ↦ ?_⟩
        · have hr0 : r = 0 := by rw [← hj_cast, hj0, Nat.cast_zero]
          have hcast_km1 : ((k - 1 : ℕ) : ZMod k) = r - 1 := by
            rw [hr0, zero_sub, eq_neg_iff_add_eq_zero]
            have h1 : (k - 1) + 1 = k := by omega
            calc ((k - 1 : ℕ) : ZMod k) + 1
                = (((k - 1) + 1 : ℕ) : ZMod k) := by push_cast; rfl
              _ = ((k : ℕ) : ZMod k) := by rw [h1]
              _ = 0 := ZMod.natCast_self k
          dsimp [a]
          refine hobs_zero _ (cycleHyperedge_mem hm hstar hproj _) ?_
          rw [hcast_km1, ← hcr]
          exact mem_cycleHyperedge_sub_one i c r
        · have hcast_jm1 : ((j - 1 : ℕ) : ZMod k) = r - 1 := by
            rw [← hj_cast, eq_sub_iff_add_eq]
            have h1 : (j - 1) + 1 = j := by omega
            calc ((j - 1 : ℕ) : ZMod k) + 1
                = (((j - 1) + 1 : ℕ) : ZMod k) := by push_cast; rfl
              _ = ((j : ℕ) : ZMod k) := by rw [h1]
          dsimp [a]
          refine hobs_zero _ (cycleHyperedge_mem hm hstar hproj _) ?_
          rw [hcast_jm1, ← hcr]
          exact mem_cycleHyperedge_sub_one i c r
      by_cases hmod : k % 3 = 1
      · -- Case II: k ≡ 1 (mod 3), so k ≥ 4
        have hk4 : 4 ≤ k := by omega
        have htriple : ∀ s, s + 2 ≤ k - 2 → a s + a (s + 1) + a (s + 2) = 0 := fun s hs ↦ by
          have hs_lt : s < Fintype.card M - 3 := by omega
          have hrow := hrow_zero ⟨s, hs_lt⟩
          rw [cycleInducingAnchorRow_of_false E i c ⟨s, hs_lt⟩ (fun h ↦ (by omega : s ≠ k - 3) h.2),
            dotProduct_tripleEdgeRow (cycleHyperedge_mem hm hstar hproj _)
              (cycleHyperedge_mem hm hstar hproj _) (cycleHyperedge_mem hm hstar hproj _)] at hrow
          exact hrow
        have hlast : a (k - 2) + a (k - 1) + a 0 = 0 := by
          have hs_lt : k - 3 < Fintype.card M - 3 := by omega
          have hrow := hrow_zero ⟨k - 3, hs_lt⟩
          rw [cycleInducingAnchorRow_of_true E i c ⟨k - 3, hs_lt⟩ ⟨hmod, rfl⟩,
            dotProduct_tripleEdgeRow (cycleHyperedge_mem hm hstar hproj _)
              (cycleHyperedge_mem hm hstar hproj _) (cycleHyperedge_mem hm hstar hproj _)] at hrow
          exact hrow
        have hconsec : ∃ t, t + 1 ≤ k - 2 ∧ a t = 0 ∧ a (t + 1) = 0 := by
          by_cases hj_mid : 1 ≤ j ∧ j ≤ k - 2
          · refine ⟨j - 1, by omega, haj_prev.2 hj_mid.1, ?_⟩
            rw [show j - 1 + 1 = j by omega]; exact haj
          · have h0_and_km1 : a 0 = 0 ∧ a (k - 1) = 0 ∧ a (k - 2) = 0 := by
              rcases (by omega : j = 0 ∨ j = k - 1) with hj0 | hjk
              · have ha0 : a 0 = 0 := hj0 ▸ haj
                have hakm1 : a (k - 1) = 0 := haj_prev.1 hj0
                exact ⟨ha0, hakm1, zmod2_first_zero_of_add_three hlast hakm1 ha0⟩
              · have hakm1 : a (k - 1) = 0 := hjk ▸ haj
                have hakm2 : a (k - 2) = 0 := by
                  have hprev := haj_prev.2 (by omega); rwa [hjk] at hprev
                exact ⟨zmod2_third_zero_of_add_three hlast hakm2 hakm1, hakm1, hakm2⟩
            have hakm4 : a (k - 4) = 0 := by
              rw [show k - 4 = 3 * (k / 3 - 1) by omega]
              exact eq_zero_mul_three htriple h0_and_km1.1 (k / 3 - 1) (by omega)
            have htr_km4 := htriple (k - 4) (by omega)
            rw [show k - 4 + 1 = k - 3 by omega, show k - 4 + 2 = k - 2 by omega] at htr_km4
            have hakm3 : a (k - 3) = 0 :=
              zmod2_second_zero_of_add_three htr_km4 hakm4 h0_and_km1.2.2
            refine ⟨k - 3, by omega, hakm3, ?_⟩
            rw [show k - 3 + 1 = k - 2 by omega]; exact h0_and_km1.2.2
        rcases hconsec with ⟨t, ht_le, ht0, ht1⟩
        have hall_le := eq_zero_of_consecutive_zeros htriple ht_le ht0 ht1
        have hakm1 : a (k - 1) = 0 :=
          zmod2_second_zero_of_add_three hlast (hall_le (k - 2) (by omega)) (hall_le 0 (by omega))
        intro m hm
        by_cases hm_le : m ≤ k - 2
        · exact hall_le m hm_le
        · rw [show m = k - 1 by omega]; exact hakm1
      · -- Case I: k % 3 ≠ 1 (i.e. k = 3l or k = 3l + 2)
        have htriple : ∀ s, s + 2 ≤ k - 1 → a s + a (s + 1) + a (s + 2) = 0 := fun s hs ↦ by
          have hs_lt : s < Fintype.card M - 3 := by omega
          have hrow := hrow_zero ⟨s, hs_lt⟩
          rw [cycleInducingAnchorRow_of_false E i c ⟨s, hs_lt⟩ (fun h ↦ hmod h.1),
            dotProduct_tripleEdgeRow (cycleHyperedge_mem hm hstar hproj _)
              (cycleHyperedge_mem hm hstar hproj _) (cycleHyperedge_mem hm hstar hproj _)] at hrow
          exact hrow
        have hconsec : ∃ t, t + 1 ≤ k - 1 ∧ a t = 0 ∧ a (t + 1) = 0 := by
          by_cases hj1 : 1 ≤ j
          · refine ⟨j - 1, by omega, haj_prev.2 hj1, ?_⟩
            rw [show j - 1 + 1 = j by omega]; exact haj
          · have hj0 : j = 0 := by omega
            have ha0 : a 0 = 0 := hj0 ▸ haj
            have hakm1 : a (k - 1) = 0 := haj_prev.1 hj0
            by_cases hmod0 : k % 3 = 0
            · have hakm3 : a (k - 3) = 0 := by
                rw [show k - 3 = 3 * (k / 3 - 1) by omega]
                exact eq_zero_mul_three htriple ha0 (k / 3 - 1) (by omega)
              have htr_km3 := htriple (k - 3) (by omega)
              rw [show k - 3 + 1 = k - 2 by omega, show k - 3 + 2 = k - 1 by omega] at htr_km3
              refine ⟨k - 2, by omega, zmod2_second_zero_of_add_three htr_km3 hakm3 hakm1, ?_⟩
              rw [show k - 2 + 1 = k - 1 by omega]; exact hakm1
            · have hmod2 : k % 3 = 2 := by omega
              have hakm2 : a (k - 2) = 0 := by
                rw [show k - 2 = 3 * (k / 3) by omega]
                exact eq_zero_mul_three htriple ha0 (k / 3) (by omega)
              refine ⟨k - 2, by omega, hakm2, ?_⟩
              rw [show k - 2 + 1 = k - 1 by omega]; exact hakm1
        rcases hconsec with ⟨t, ht_le, ht0, ht1⟩
        intro m hm
        exact eq_zero_of_consecutive_zeros htriple ht_le ht0 ht1 m (by omega)
  ext ⟨⟨e, t⟩, hej⟩
  have ht0 : t = 0 := Subsingleton.elim t 0
  subst ht0
  have heE : e ∈ E := mem_fictitiousCopies.mp hej
  obtain ⟨r, rfl⟩ := exists_cycleHyperedge_eq hm hstar hproj heE
  have hcast : ((r.val : ℕ) : ZMod k) = r := ZMod.natCast_zmod_val r
  have ha_r : a r.val = 0 := ha_zero r.val (ZMod.val_lt r)
  dsimp [a, ξ] at ha_r
  simpa [hcast, sub_eq_zero] using ha_r

/-- The $(m - 3)$-bit linear communication scheme for a cycle-inducing $3$-uniform hypergraph `E`
with anchor `i` (`hcyc : IsCycleInducing3Uniform E i`, Section IV Proposition 7, line 319). -/
def cycleInducingLinearCommScheme {E : Finset (Finset M)} {i : M}
    (hcyc : IsCycleInducing3Uniform E i) : LinearCommScheme E id 1 :=
  cycleInducingLinearCommSchemeOfCycle
    (IsCycleInducing3Uniform_def E i |>.mp hcyc).2.1
    (IsCycleInducing3Uniform_def E i |>.mp hcyc).2.2.2.choose

/-- The total number of bits transmitted by `cycleInducingLinearCommScheme hcyc` is
$|\mathcal{M}| - 3$. -/
@[simp, grind =]
theorem totalBits_cycleInducingLinearCommScheme {E : Finset (Finset M)} {i : M}
    (hcyc : IsCycleInducing3Uniform E i) :
    (cycleInducingLinearCommScheme hcyc).totalBits = Fintype.card M - 3 :=
  totalBits_cycleInducingLinearCommSchemeOfCycle _ _

/-- **Proposition 7 (`lem:induced_cycle`, Perfect Omniscience)**:
`cycleInducingLinearCommScheme hcyc` achieves perfect omniscience. -/
theorem achievesPerfectOmniscience_cycleInducingLinearCommScheme {E : Finset (Finset M)} {i : M}
    (hcyc : IsCycleInducing3Uniform E i) :
    (cycleInducingLinearCommScheme hcyc).AchievesPerfectOmniscience := by
  have hdef := (IsCycleInducing3Uniform_def E i).mp hcyc
  exact achievesPerfectOmniscience_cycleInducingLinearCommSchemeOfCycle
    hdef.2.2.1 hdef.2.1 hdef.2.2.2.choose_spec

/-- **Proposition 7 (`lem:induced_cycle`, Section IV lines 319–325 & Appendix C lines 436–461)**:
For any cycle-inducing $3$-uniform hypergraph $\mathcal{H} = (\mathcal{M}, \mathcal{E})$ with
anchor $i$, there exists a linear communication scheme of $m - 3$ bits achieving perfect
omniscience, and as a consequence one can generate a perfect secret key of $2$ bits at
blocklength $1$. -/
theorem prop_induced_cycle {E : Finset (Finset M)} {i : M}
    (hcyc : IsCycleInducing3Uniform E i) :
    ∃ S : LinearCommScheme E id 1,
      S.totalBits = Fintype.card M - 3 ∧
      S.AchievesPerfectOmniscience ∧
      ∃ prot : HypergraphSKProtocol E id 1 ((p : M) → Fin (S.numMsgs p) → ZMod 2) 2,
        prot.IsPerfect ∧ prot.comm = S.comm ∧ prot.keyRate = 2 := by
  let S := cycleInducingLinearCommScheme hcyc
  have htot : S.totalBits = Fintype.card M - 3 := totalBits_cycleInducingLinearCommScheme hcyc
  have hOmni : S.AchievesPerfectOmniscience :=
    achievesPerfectOmniscience_cycleInducingLinearCommScheme hcyc
  have hm : 4 ≤ Fintype.card M := (IsCycleInducing3Uniform_def E i |>.mp hcyc).2.2.1
  have hcard : E.card = Fintype.card M - 1 := hcyc.card_edges
  have hk₀ : 2 + S.totalBits ≤ E.card * 1 := by omega
  obtain ⟨prot, hperf, hcomm, hrate⟩ := lemma_master_exact Nat.zero_lt_one S hOmni 2 hk₀
  refine ⟨S, htot, hOmni, prot, hperf, hcomm, ?_⟩
  rw [hrate]; norm_num

end InducedCycle

/-! ## Section 2: Reindexing Linear Schemes and Theorem 8 (`th:3unif`) -/

section ThreeUniformScheme

universe u
variable {α₁ α₂ : Type*} {M : Type u} [Fintype M] [DecidableEq M]

/-- Equivalence between `fictitiousCopies E₁ 1` and `fictitiousCopies E₂ 1` induced by an
equivalence `ev : E₁ ≃ E₂`. -/
def fictitiousCopiesOneEquiv {E₁ : Finset α₁} {E₂ : Finset α₂} (ev : E₁ ≃ E₂) :
    fictitiousCopies E₁ 1 ≃ fictitiousCopies E₂ 1 where
  toFun ej :=
    ⟨((ev ⟨ej.1.1, mem_fictitiousCopies.mp ej.2⟩).1, ej.1.2),
      mem_fictitiousCopies.mpr (ev ⟨ej.1.1, mem_fictitiousCopies.mp ej.2⟩).2⟩
  invFun ej :=
    ⟨((ev.symm ⟨ej.1.1, mem_fictitiousCopies.mp ej.2⟩).1, ej.1.2),
      mem_fictitiousCopies.mpr (ev.symm ⟨ej.1.1, mem_fictitiousCopies.mp ej.2⟩).2⟩
  left_inv ej := by
    ext : 1
    exact Prod.ext
      (congrArg Subtype.val (ev.symm_apply_apply ⟨ej.1.1, mem_fictitiousCopies.mp ej.2⟩)) rfl
  right_inv ej := by
    ext : 1
    exact Prod.ext
      (congrArg Subtype.val (ev.apply_symm_apply ⟨ej.1.1, mem_fictitiousCopies.mp ej.2⟩)) rfl

/-- Pulling back a blocklength-$1$ `LinearCommScheme` along a vertex-preserving equivalence
`ev : E₁ ≃ E₂`. -/
def LinearCommScheme.reindex {E₁ : Finset α₁} {verts₁ : α₁ → Finset M}
    {E₂ : Finset α₂} {verts₂ : α₂ → Finset M}
    (S : LinearCommScheme E₂ verts₂ 1) (ev : E₁ ≃ E₂)
    (hverts : ∀ e : E₁, verts₁ e.1 = verts₂ (ev e).1) :
    LinearCommScheme E₁ verts₁ 1 where
  numMsgs := S.numMsgs
  mat i row ej := S.mat i row (fictitiousCopiesOneEquiv ev ej)
  local_support i row ej hne := by
    have hloc := S.local_support i row (fictitiousCopiesOneEquiv ev ej) hne
    rw [hverts ⟨ej.1.1, mem_fictitiousCopies.mp ej.2⟩]
    exact hloc

omit [DecidableEq M] in
/-- Reindexing a `LinearCommScheme` preserves `totalBits`. -/
@[simp, grind =]
theorem LinearCommScheme.totalBits_reindex {E₁ : Finset α₁} {verts₁ : α₁ → Finset M}
    {E₂ : Finset α₂} {verts₂ : α₂ → Finset M}
    (S : LinearCommScheme E₂ verts₂ 1) (ev : E₁ ≃ E₂)
    (hverts : ∀ e : E₁, verts₁ e.1 = verts₂ (ev e).1) :
    (S.reindex ev hverts).totalBits = S.totalBits := by
  rw [LinearCommScheme.totalBits_def, LinearCommScheme.totalBits_def]
  rfl

omit [Fintype M] in
/-- Reindexing a `LinearCommScheme` preserves `AchievesPerfectOmniscience`. -/
theorem LinearCommScheme.achievesPerfectOmniscience_reindex
    {E₁ : Finset α₁} {verts₁ : α₁ → Finset M}
    {E₂ : Finset α₂} {verts₂ : α₂ → Finset M}
    (S : LinearCommScheme E₂ verts₂ 1) (ev : E₁ ≃ E₂)
    (hverts : ∀ e : E₁, verts₁ e.1 = verts₂ (ev e).1)
    (hOmni : S.AchievesPerfectOmniscience) :
    (S.reindex ev hverts).AchievesPerfectOmniscience := by
  rw [LinearCommScheme.achievesPerfectOmniscience_iff_injective] at hOmni ⊢
  intro i ξ₁ ξ₂ heq
  have hobs_eq :
      hypergraphBlockPartyObs E₁ verts₁ 1 i ξ₁ = hypergraphBlockPartyObs E₁ verts₁ 1 i ξ₂ :=
    congrArg Prod.fst heq
  have hcomm_eq : (S.reindex ev hverts).comm ξ₁ = (S.reindex ev hverts).comm ξ₂ :=
    congrArg Prod.snd heq
  let φ := fictitiousCopiesOneEquiv ev
  let η₁ : fictitiousCopies E₂ 1 → ZMod 2 := fun ej ↦ ξ₁ (φ.symm ej)
  let η₂ : fictitiousCopies E₂ 1 → ZMod 2 := fun ej ↦ ξ₂ (φ.symm ej)
  have hobs_η :
      hypergraphBlockPartyObs E₂ verts₂ 1 i η₁ = hypergraphBlockPartyObs E₂ verts₂ 1 i η₂ := by
    ext t ⟨e₂, he₂⟩
    have ht : t = 0 := Subsingleton.elim t 0
    subst ht
    rcases mem_vertexIncidentEdges.mp he₂ with ⟨he₂E, hie₂⟩
    let e₁ : E₁ := ev.symm ⟨e₂, he₂E⟩
    have hev₁ : ev e₁ = ⟨e₂, he₂E⟩ := ev.apply_symm_apply ⟨e₂, he₂E⟩
    have hie₁ : i ∈ verts₁ e₁.1 := by
      rw [hverts e₁, hev₁]; exact hie₂
    have hval := congrFun (congrFun hobs_eq 0) ⟨e₁.1, mem_vertexIncidentEdges.mpr ⟨e₁.2, hie₁⟩⟩
    simpa [hypergraphBlockPartyObs_apply, η₁, η₂, φ, fictitiousCopiesOneEquiv, e₁] using hval
  have hcomm_η : S.comm η₁ = S.comm η₂ := by
    have hmul : ∀ ξ : fictitiousCopies E₁ 1 → ZMod 2,
        S.comm (fun ej ↦ ξ (φ.symm ej)) = (S.reindex ev hverts).comm ξ := fun ξ ↦ by
      ext j row
      rw [LinearCommScheme.comm_def, LinearCommScheme.comm_def]
      dsimp only
      rw [LinearCommScheme.partyMsg_def, LinearCommScheme.partyMsg_def]
      change ∑ ej : fictitiousCopies E₂ 1, S.mat j row ej * ξ (φ.symm ej) =
        ∑ ej : fictitiousCopies E₁ 1, S.mat j row (φ ej) * ξ ej
      rw [← φ.sum_comp]
      refine Finset.sum_congr rfl fun ej _ ↦ ?_
      rw [φ.symm_apply_apply]
    rw [hmul ξ₁, hmul ξ₂, hcomm_eq]
  have hη_eq : η₁ = η₂ := hOmni i (Prod.ext hobs_η hcomm_η)
  ext ej
  have hval := congrFun hη_eq (φ ej)
  simpa [η₁, η₂] using hval

/-! ### Edge Reuse Number and Cycle-Inducing Packing (Theorem 8, `th:3unif`) -/

/-- **Edge Reuse Number (`th:3unif`, Section IV line 338)**:
For a subset $A \subseteq \mathcal{M}$ and positive integer weights
$k : \mathcal{M} \to \mathbb{N}$, the edge reuse number of a hyperedge $e$ is
$t_e = \sum_{i \in A} k_i \mathbf{1}\{i \in e\}$. -/
def edgeReuseNum (A : Finset M) (k : M → ℕ) (e : Finset M) : ℕ :=
  ∑ i ∈ A, if i ∈ e then k i else 0

omit [Fintype M] in
/-- Definitional unfolding of `edgeReuseNum`. -/
theorem edgeReuseNum_def (A : Finset M) (k : M → ℕ) (e : Finset M) :
    edgeReuseNum A k e = ∑ i ∈ A, if i ∈ e then k i else 0 := by rfl

omit [Fintype M] in
/-- Filter-sum representation of `edgeReuseNum A k e`. -/
theorem edgeReuseNum_eq_sum_filter (A : Finset M) (k : M → ℕ) (e : Finset M) :
    edgeReuseNum A k e = ∑ i ∈ A.filter (fun i ↦ i ∈ e), k i := by
  rw [edgeReuseNum_def, Finset.sum_filter]

omit [Fintype M] in
/-- When $k_i = c$ is constant on $A$, `edgeReuseNum A k e` equals $|A \cap e| \cdot c$. -/
theorem edgeReuseNum_of_const (A : Finset M) (k : M → ℕ) (c : ℕ)
    (hk : ∀ i ∈ A, k i = c) (e : Finset M) :
    edgeReuseNum A k e = (A.filter (fun i ↦ i ∈ e)).card * c := by
  rw [edgeReuseNum_eq_sum_filter,
    Finset.sum_congr rfl (fun i hi ↦ hk i (Finset.mem_filter.mp hi).1),
    Finset.sum_const, smul_eq_mul]

/-- **Cycle-Inducing Fictitious-Copy Packing (Appendix C, proof of Theorem 8, lines 465–471)**:
Given a (possibly multiset) $3$-uniform hypergraph `(E, verts)`, a subset $A \subseteq \mathcal{M}$,
copy counts $k : \mathcal{M} \to \mathbb{N}$, cycle counts $p : \mathcal{M} \to \mathbb{N}$ such
that for every $i \in A$, $k_i$ copies of the projected multigraph $P_{\mathcal{H}, i}$ admit a
multigraph Hamiltonian packing of size $p_i$, and a blocklength $n$ satisfying
$\forall e \in \mathcal{E},\, t_e \le n$, there exist $\delta = \sum_{i \in A} p_i$ pairwise
disjoint subsets $\mathcal{E}_{(l)} \subseteq \mathcal{E}^{(n)}$, each of cardinality $m - 1$ and
equipped with an $(m - 3)$-bit linear communication scheme achieving perfect omniscience. -/
theorem exists_packed_linearOmniscience_three_uniform
    {α : Type*} {E : Finset α} {verts : α → Finset M}
    {A : Finset M} {k p : M → ℕ}
    (hpack : ∀ i ∈ A,
      ∃ C : Fin (p i) → (ZMod (Finset.univ.erase i : Finset M).card ≃
        {x : M // x ∈ (Finset.univ.erase i : Finset M)}),
        IsMultigraphHamiltonianPacking (Finset.univ.erase i)
          (E.filter fun e ↦ i ∈ verts e) (fun e ↦ (verts e).erase i) (k i) (p i) C)
    {n : ℕ} (hn_ge : ∀ e ∈ E, edgeReuseNum A k (verts e) ≤ n) :
    ∃ (E_sub : Fin (∑ i ∈ A, p i) → Finset (α × Fin n))
      (S : ∀ l : Fin (∑ i ∈ A, p i), LinearCommScheme (E_sub l) (fun ej ↦ verts ej.1) 1),
      (∀ l, E_sub l ⊆ fictitiousCopies E n) ∧
      (Pairwise fun l₁ l₂ ↦ Disjoint (E_sub l₁) (E_sub l₂)) ∧
      (∀ l, (E_sub l).card = Fintype.card M - 1) ∧
      (∀ l, (S l).totalBits = Fintype.card M - 3) ∧
      (∀ l, (S l).AchievesPerfectOmniscience) := by
  classical
  let I := Σ i : A, Fin (p i.1)
  have hcard_I : Fintype.card I = ∑ i ∈ A, p i := by
    simp [I, Fintype.card_sigma, Finset.sum_attach]
  let equivI : Fin (∑ i ∈ A, p i) ≃ I := (Fintype.equivFinOfCardEq hcard_I).symm
  choose C hC using fun i : A ↦ hpack i.1 i.2
  choose L_edge hL_spec using fun i : A ↦ exists_multiset_lifted_cycle_assignment (hC i)
  let L : I → Finset α := fun idx ↦ L_edge idx.1 idx.2
  have hL_sub : ∀ idx : I, L idx ⊆ E := fun idx ↦
    ((hL_spec idx.1).1 idx.2).trans (Finset.filter_subset _ E)
  have hL_cyc : ∀ idx : I, IsCycleInducing3Uniform ((L idx).image verts) idx.1.1 := fun idx ↦
    (hL_spec idx.1).2.1 idx.2
  have hL_inj : ∀ idx : I, Set.InjOn verts (L idx : Set α) := fun idx ↦
    (hL_spec idx.1).2.2.2.1 idx.2
  let S_e : α → Finset I := fun e ↦ (Finset.univ : Finset I).filter (fun idx ↦ e ∈ L idx)
  have hSe_card : ∀ e : α, Fintype.card (S_e e) ≤ n := fun e ↦ by
    rw [Fintype.card_coe]
    by_cases he : e ∈ E
    · have hsum : (S_e e).card = ∑ i : A, ((Finset.univ : Finset (Fin (p i.1))).filter
          (fun s ↦ e ∈ L_edge i s)).card := by
        simp only [S_e, Finset.card_filter]
        exact Fintype.sum_sigma (f := fun idx : I ↦ if e ∈ L idx then (1 : ℕ) else 0)
      have hle : (S_e e).card ≤ edgeReuseNum A k (verts e) := by
        rw [hsum, edgeReuseNum_def, ← Finset.sum_attach A]
        exact Finset.sum_le_sum fun i _ ↦ (hL_spec i).2.2.2.2.2 e he
      exact hle.trans (hn_ge e he)
    · have hempty : S_e e = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun idx hidx ↦
        he (hL_sub idx (Finset.mem_filter.mp hidx).2)
      rw [hempty, Finset.card_empty]; exact Nat.zero_le n
  let copyIdx : ∀ (e : α), S_e e → Fin n := fun e x ↦
    Fin.castLE (hSe_card e) (Fintype.equivFin (S_e e) x)
  have hcopyIdx_inj : ∀ (e : α), Function.Injective (copyIdx e) := fun e x₁ x₂ h ↦ by
    have hval : (copyIdx e x₁).1 = (copyIdx e x₂).1 := congrArg Fin.val h
    exact (Fintype.equivFin (S_e e)).injective (Fin.ext hval)
  let piece : I → Finset (α × Fin n) := fun idx ↦
    (fictitiousCopies E n).filter (fun ej ↦ ∃ h : idx ∈ S_e ej.1, copyIdx ej.1 ⟨idx, h⟩ = ej.2)
  have hpiece_mem : ∀ (idx : I) (e : α) (t : Fin n),
      (e, t) ∈ piece idx ↔ e ∈ E ∧ ∃ h : idx ∈ S_e e, copyIdx e ⟨idx, h⟩ = t := fun idx e t ↦ by
    rw [Finset.mem_filter, mem_fictitiousCopies]
  have hpiece_disj : Pairwise fun idx₁ idx₂ : I ↦ Disjoint (piece idx₁) (piece idx₂) := by
    intro idx₁ idx₂ hne; rw [Finset.disjoint_left]; rintro ⟨e, t⟩ h₁ h₂
    rcases (hpiece_mem idx₁ e t).mp h₁ with ⟨_, _, ht₁⟩
    rcases (hpiece_mem idx₂ e t).mp h₂ with ⟨_, _, ht₂⟩
    exact hne (congrArg Subtype.val (hcopyIdx_inj e (ht₁.trans ht₂.symm)))
  have hpiece_equiv : ∀ idx : I,
      ∃ ev : piece idx ≃ ((L idx).image verts), ∀ ej : piece idx, verts ej.1.1 = (ev ej).1 :=
    fun idx ↦ by
      have hfst : ∀ ej : piece idx, ej.1.1 ∈ L idx := fun ⟨⟨e, t⟩, hej⟩ ↦ by
        rcases (hpiece_mem idx e t).mp hej with ⟨_, hSe, _⟩
        exact (Finset.mem_filter.mp hSe).2
      have hbij : Function.Bijective (fun ej : piece idx ↦
          (⟨verts ej.1.1, Finset.mem_image_of_mem verts (hfst ej)⟩ : (L idx).image verts)) := by
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨e₁, t₁⟩, h₁⟩ ⟨⟨e₂, t₂⟩, h₂⟩ h
          have he_eq := hL_inj idx (hfst ⟨(e₁, t₁), h₁⟩) (hfst ⟨(e₂, t₂),
            h₂⟩) (Subtype.ext_iff.mp h)
          subst he_eq
          rcases (hpiece_mem idx e₁ t₁).mp h₁ with ⟨_, _, rfl⟩
          rcases (hpiece_mem idx e₁ t₂).mp h₂ with ⟨_, _, rfl⟩; rfl
        · rintro ⟨v, hv⟩; rcases Finset.mem_image.mp hv with ⟨e, heL, rfl⟩
          have hSe : idx ∈ S_e e := Finset.mem_filter.mpr ⟨Finset.mem_univ idx, heL⟩
          refine ⟨⟨(e, copyIdx e ⟨idx, hSe⟩),
            (hpiece_mem idx e _).mpr ⟨hL_sub idx heL, hSe, rfl⟩⟩, rfl⟩
      exact ⟨Equiv.ofBijective _ hbij, fun _ ↦ rfl⟩
  choose ev hev using hpiece_equiv
  let E_sub : Fin (∑ i ∈ A, p i) → Finset (α × Fin n) := fun l ↦ piece (equivI l)
  let S : ∀ l : Fin (∑ i ∈ A, p i), LinearCommScheme (E_sub l) (fun ej ↦ verts ej.1) 1 :=
    fun l ↦ (cycleInducingLinearCommScheme (hL_cyc (equivI l))).reindex
      (ev (equivI l)) (hev (equivI l))
  refine ⟨E_sub, S, fun l ↦ Finset.filter_subset _ _,
    fun l₁ l₂ hne ↦ hpiece_disj (equivI.injective.ne hne), fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_⟩
  · have hcard_eq : (E_sub l).card = ((L (equivI l)).image verts).card := by
      rw [← Fintype.card_coe (E_sub l), ← Fintype.card_coe ((L (equivI l)).image verts)]
      exact Fintype.card_congr (ev (equivI l))
    rw [hcard_eq, (hL_cyc (equivI l)).card_edges]
  · rw [LinearCommScheme.totalBits_reindex]
    exact totalBits_cycleInducingLinearCommScheme (hL_cyc (equivI l))
  · exact LinearCommScheme.achievesPerfectOmniscience_reindex _ _ _
      (achievesPerfectOmniscience_cycleInducingLinearCommScheme (hL_cyc (equivI l)))

private lemma multigraphPacking_of_simple {E : Finset (Finset M)} {A : Finset M} {k p : M → ℕ}
    (hpack : ∀ i ∈ A,
      ∃ C : Fin (p i) → (ZMod (Finset.univ.erase i : Finset M).card ≃
        {x : M // x ∈ (Finset.univ.erase i : Finset M)}),
        IsHamiltonianPacking (Finset.univ.erase i) (projectedEdges E i) (k i) (p i) C) :
    ∀ i ∈ A,
      ∃ C : Fin (p i) → (ZMod (Finset.univ.erase i : Finset M).card ≃
        {x : M // x ∈ (Finset.univ.erase i : Finset M)}),
        IsMultigraphHamiltonianPacking (Finset.univ.erase i)
          (E.filter fun e ↦ i ∈ id e) (fun e ↦ (id e).erase i) (k i) (p i) C :=
  fun i hi ↦ let ⟨C, hC⟩ := hpack i hi
    ⟨C, (isMultigraphHamiltonianPacking_projected_iff E i (k i) (p i) C).mpr hC⟩

/-- **Theorem 8 (`th:3unif`, Section IV lines 337–344 & Appendix C lines 463–471)**:
Let $\mathcal{X}_{\mathcal{M}}$ be a hypergraphical source on a (possibly multiset) $3$-uniform
hypergraph `(E, verts)`. Let $A \subseteq \mathcal{M}$ be such that for every $i \in A$, $k_i$
copies of the projected multigraph $P_{\mathcal{H}, i}$ admit a Hamiltonian packing of size $p_i$.
Then for any positive blocklength $n \ge \max_{e \in \mathcal{E}} t_e$, interactive perfect secret
keys of $2 \sum_{i \in A} p_i$ bits (rate $\frac{2}{n} \sum_{i \in A} p_i$) can be generated. -/
theorem theorem_three_uniform
    {α : Type*} [DecidableEq α] {E : Finset α} {verts : α → Finset M}
    {A : Finset M} {k p : M → ℕ}
    (hpack : ∀ i ∈ A,
      ∃ C : Fin (p i) → (ZMod (Finset.univ.erase i : Finset M).card ≃
        {x : M // x ∈ (Finset.univ.erase i : Finset M)}),
        IsMultigraphHamiltonianPacking (Finset.univ.erase i)
          (E.filter fun e ↦ i ∈ verts e) (fun e ↦ (verts e).erase i) (k i) (p i) C)
    {n : ℕ} (hn : 0 < n) (hn_ge : ∀ e ∈ E, edgeReuseNum A k (verts e) ≤ n) :
    ∃ (F : Type u) (_ : Fintype F)
      (prot : HypergraphSKProtocol E verts n F (2 * ∑ i ∈ A, p i)),
      prot.IsPerfect ∧
      prot.keyRate = (2 / (n : ℝ)) * ∑ i ∈ A, (p i : ℝ) := by
  obtain ⟨E_sub, S, hsub, hdisj, hcard, htot, hOmni⟩ :=
    exists_packed_linearOmniscience_three_uniform hpack hn_ge
  have hk₀ : ∀ l : Fin (∑ i ∈ A, p i), 2 + (S l).totalBits ≤ (E_sub l).card * 1 := fun l ↦ by
    rw [htot l, hcard l]
    by_cases hm4 : 4 ≤ Fintype.card M
    · omega
    · obtain ⟨i, hiA, _⟩ : ∃ i ∈ A, 0 < p i := by
        by_contra h; push Not at h
        exact Fin.elim0 (Fin.cast (Finset.sum_eq_zero fun i hi ↦ Nat.le_zero.mp (h i hi)) l)
      obtain ⟨C, hC⟩ := hpack i hiA
      have hV := hC.three_le_card
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hV; omega
  choose subProt hsubProt using
    fun l ↦ lemma_master_exact Nat.zero_lt_one (S l) (hOmni l) 2 (hk₀ l)
  let packed := packedHypergraphSKProtocol (verts := verts) hsub subProt
  have hpacked := lemma_packedkeys (verts := verts) hn hsub hdisj subProt (fun l ↦ (hsubProt l).1)
  have hsum_two : (∑ _l : Fin (∑ i ∈ A, p i), 2) = 2 * ∑ i ∈ A, p i := by simp [mul_comm]
  have hpacked_rate : packed.keyRate = (2 / (n : ℝ)) * ∑ i ∈ A, (p i : ℝ) := by
    rw [hpacked.2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]
    ring
  let F := ∀ l : Fin (∑ i ∈ A, p i), (j : M) → Fin ((S l).numMsgs j) → ZMod 2
  have hcast : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ → ∀ P : HypergraphSKProtocol E verts n F k₁,
      P.IsPerfect → P.keyRate = (2 / (n : ℝ)) * ∑ i ∈ A, (p i : ℝ) →
      ∃ prot : HypergraphSKProtocol E verts n F k₂,
        prot.IsPerfect ∧ prot.keyRate = (2 / (n : ℝ)) * ∑ i ∈ A, (p i : ℝ) := by
    rintro _ _ rfl P hP hR; exact ⟨P, hP, hR⟩
  exact ⟨F, inferInstance, hcast hsum_two packed hpacked.1 hpacked_rate⟩

/-- **Theorem 8 (`th:3unif`, Simple-Hypergraph Specialization)**:
Specialization of `theorem_three_uniform` to a simple hypergraph `E : Finset (Finset M)`. -/
theorem theorem_three_uniform_simple
    {E : Finset (Finset M)} {A : Finset M} {k p : M → ℕ}
    (hpack : ∀ i ∈ A,
      ∃ C : Fin (p i) → (ZMod (Finset.univ.erase i : Finset M).card ≃
        {x : M // x ∈ (Finset.univ.erase i : Finset M)}),
        IsHamiltonianPacking (Finset.univ.erase i) (projectedEdges E i) (k i) (p i) C)
    {n : ℕ} (hn : 0 < n) (hn_ge : ∀ e ∈ E, edgeReuseNum A k e ≤ n) :
    ∃ (F : Type u) (_ : Fintype F)
      (prot : HypergraphSKProtocol E id n F (2 * ∑ i ∈ A, p i)),
      prot.IsPerfect ∧
      prot.keyRate = (2 / (n : ℝ)) * ∑ i ∈ A, (p i : ℝ) :=
  theorem_three_uniform (verts := id) (multigraphPacking_of_simple hpack) hn hn_ge

/-- **Theorem 8 (`th:3unif`, Section IV line 338 — $n = \max_{e \in \mathcal{E}} t_e$)**:
Specialization of `theorem_three_uniform` to $n =
  \sup_{e \in \mathcal{E}} t_e$ (assuming $n > 0$). -/
theorem theorem_three_uniform_sup
    {α : Type*} [DecidableEq α] {E : Finset α} {verts : α → Finset M}
    {A : Finset M} {k p : M → ℕ}
    (hpack : ∀ i ∈ A,
      ∃ C : Fin (p i) → (ZMod (Finset.univ.erase i : Finset M).card ≃
        {x : M // x ∈ (Finset.univ.erase i : Finset M)}),
        IsMultigraphHamiltonianPacking (Finset.univ.erase i)
          (E.filter fun e ↦ i ∈ verts e) (fun e ↦ (verts e).erase i) (k i) (p i) C)
    (hn : 0 < E.sup (fun e ↦ edgeReuseNum A k (verts e))) :
    ∃ (F : Type u) (_ : Fintype F)
      (prot : HypergraphSKProtocol E verts (E.sup (fun e ↦ edgeReuseNum A k (verts e))) F
        (2 * ∑ i ∈ A, p i)),
      prot.IsPerfect ∧
      prot.keyRate =
        (2 / ((E.sup (fun e ↦ edgeReuseNum A k (verts e)) : ℕ) : ℝ)) * ∑ i ∈ A, (p i : ℝ) :=
  theorem_three_uniform hpack hn
    (fun _ he ↦ Finset.le_sup (f := fun e ↦ edgeReuseNum A k (verts e)) he)

/-- **Theorem 8 (`th:3unif`, Simple-Hypergraph Specialization at $n = \sup_{e} t_e$)**:
Specialization of `theorem_three_uniform_sup` to a simple hypergraph `E : Finset (Finset M)`. -/
theorem theorem_three_uniform_sup_simple
    {E : Finset (Finset M)} {A : Finset M} {k p : M → ℕ}
    (hpack : ∀ i ∈ A,
      ∃ C : Fin (p i) → (ZMod (Finset.univ.erase i : Finset M).card ≃
        {x : M // x ∈ (Finset.univ.erase i : Finset M)}),
        IsHamiltonianPacking (Finset.univ.erase i) (projectedEdges E i) (k i) (p i) C)
    (hn : 0 < E.sup (edgeReuseNum A k)) :
    ∃ (F : Type u) (_ : Fintype F)
      (prot : HypergraphSKProtocol E id (E.sup (edgeReuseNum A k)) F (2 * ∑ i ∈ A, p i)),
      prot.IsPerfect ∧
      prot.keyRate =
        (2 / ((E.sup (edgeReuseNum A k) : ℕ) : ℝ)) * ∑ i ∈ A, (p i : ℝ) :=
  theorem_three_uniform_sup (verts := id) (multigraphPacking_of_simple hpack) hn

/-- **Unified Capacity-Optimality & Type-$\mathcal{S}$ Criterion for Theorem 8 Schemes**:
If the Theorem 8 rate $\frac{2}{n} \sum_{i \in A} p_i$ on a (possibly multiset) $3$-uniform
hypergraph `(E, verts)` ($m \ge 4$, $n > 0$) is at least the singleton partition information
$I_{\mathcal{S}}(X_{\mathcal{M}})$, then:
1. the hypergraphical source on `(E, verts)` is Type-$\mathcal{S}$ (`IsTypeSHypergraph E verts`),
2. its secret key capacity equals
   $I_{\mathcal{S}}(X_{\mathcal{M}}) = \frac{2}{n} \sum_{i \in A} p_i$, and
3. the interactive Theorem 8 protocol is a capacity-achieving perfect secret key protocol. -/
theorem isTypeSHypergraph_and_capacity_of_three_uniform
    {α : Type*} [DecidableEq α] {E : Finset α} {verts : α → Finset M}
    (h3 : ∀ e ∈ E, (verts e).card = 3) (hm : 4 ≤ Fintype.card M)
    {A : Finset M} {k p : M → ℕ}
    (hpack : ∀ i ∈ A,
      ∃ C : Fin (p i) → (ZMod (Finset.univ.erase i : Finset M).card ≃
        {x : M // x ∈ (Finset.univ.erase i : Finset M)}),
        IsMultigraphHamiltonianPacking (Finset.univ.erase i)
          (E.filter fun e ↦ i ∈ verts e) (fun e ↦ (verts e).erase i) (k i) (p i) C)
    {n : ℕ} (hn : 0 < n) (hn_ge : ∀ e ∈ E, edgeReuseNum A k (verts e) ≤ n)
    (hrate_ge : hypergraphSingletonInfo E verts ≤ (2 / (n : ℝ)) * ∑ i ∈ A, (p i : ℝ)) :
    IsTypeSHypergraph E verts ∧
    hypergraphSKCapacity E verts = (2 / (n : ℝ)) * ∑ i ∈ A, (p i : ℝ) ∧
    hypergraphSKCapacity E verts = hypergraphSingletonInfo E verts ∧
    ∃ (F : Type u) (_ : Fintype F)
      (prot : HypergraphSKProtocol E verts n F (2 * ∑ i ∈ A, p i)),
      prot.IsPerfect ∧
      prot.keyRate = hypergraphSKCapacity E verts := by
  obtain ⟨E_sub, S, hsub, hdisj, hcard, htot, hOmni⟩ :=
    exists_packed_linearOmniscience_three_uniform hpack hn_ge
  have hne : ∀ e ∈ E, (verts e).Nonempty := fun e he ↦
    Finset.card_pos.mp (by rw [h3 e he]; omega)
  have hdiff : ∀ l : Fin (∑ i ∈ A, p i),
      (((E_sub l).card : ℝ) - ((S l).totalBits : ℝ)) = 2 := fun l ↦ by
    rw [hcard l, htot l, Nat.cast_sub (by omega : 1 ≤ Fintype.card M),
      Nat.cast_sub (by omega : 3 ≤ Fintype.card M)]; ring
  have hsum_rate :
      (∑ l : Fin (∑ i ∈ A, p i), (((E_sub l).card : ℝ) - ((S l).totalBits : ℝ))) / (n : ℝ) =
        (2 / (n : ℝ)) * ∑ i ∈ A, (p i : ℝ) := by
    simp_rw [hdiff]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]
    ring
  have hcrit := isTypeSHypergraph_of_packed_linearOmniscience_rate (verts := verts)
    (by omega : 2 ≤ Fintype.card M) hne hn hsub hdisj S hOmni (hsum_rate.symm ▸ hrate_ge)
  rw [hsum_rate] at hcrit
  obtain ⟨F, hF, prot, hperf, hprot_rate⟩ := theorem_three_uniform hpack hn hn_ge
  exact ⟨hcrit.1, hcrit.2.2.symm, hcrit.2.1, F, hF, prot, hperf, hprot_rate.trans hcrit.2.2⟩

/-- **Simple-Hypergraph Specialization of Type-$\mathcal{S}$ Criterion**:
Specialization of `isTypeSHypergraph_and_capacity_of_three_uniform` to a simple hypergraph
`E : Finset (Finset M)`. -/
theorem isTypeSHypergraph_and_capacity_of_three_uniform_simple
    {E : Finset (Finset M)} (h3 : ∀ e ∈ E, e.card = 3) (hm : 4 ≤ Fintype.card M)
    {A : Finset M} {k p : M → ℕ}
    (hpack : ∀ i ∈ A,
      ∃ C : Fin (p i) → (ZMod (Finset.univ.erase i : Finset M).card ≃
        {x : M // x ∈ (Finset.univ.erase i : Finset M)}),
        IsHamiltonianPacking (Finset.univ.erase i) (projectedEdges E i) (k i) (p i) C)
    {n : ℕ} (hn : 0 < n) (hn_ge : ∀ e ∈ E, edgeReuseNum A k e ≤ n)
    (hrate_ge : hypergraphSingletonInfo E id ≤ (2 / (n : ℝ)) * ∑ i ∈ A, (p i : ℝ)) :
    IsTypeSHypergraph E id ∧
    hypergraphSKCapacity E id = (2 / (n : ℝ)) * ∑ i ∈ A, (p i : ℝ) ∧
    hypergraphSKCapacity E id = hypergraphSingletonInfo E id ∧
    ∃ (F : Type u) (_ : Fintype F)
      (prot : HypergraphSKProtocol E id n F (2 * ∑ i ∈ A, p i)),
      prot.IsPerfect ∧
      prot.keyRate = hypergraphSKCapacity E id :=
  isTypeSHypergraph_and_capacity_of_three_uniform (verts := id) h3 hm
    (multigraphPacking_of_simple hpack) hn hn_ge hrate_ge

end ThreeUniformScheme

/-! ## Section 3: Corollary 9 (`lem:generic_complete`) — Complete $3$-Uniform $K_{m, 3}$ -/

section CompleteThreeUniform

universe u
variable {M : Type u} [Fintype M] [DecidableEq M]

private theorem six_mul_choose_three (m : ℕ) :
    6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases m with _ | _ | m'
    · rfl
    · rfl
    · rw [Nat.choose_succ_succ (m' + 2) 2, Nat.mul_add, ih, Nat.choose_two_right]
      have hsub1 : m' + 2 - 1 = m' + 1 := by omega
      have hsub2 : m' + 2 - 2 = m' := by omega
      have hsub3 : m' + 3 - 1 = m' + 2 := by omega
      have hsub4 : m' + 3 - 2 = m' + 1 := by omega
      rw [hsub1, hsub2, hsub3, hsub4]
      have hmul : (m' + 2) * (m' + 1) = 2 * ((m' + 2) * (m' + 1) / 2) :=
        (Nat.mul_div_cancel' (Nat.even_mul_pred_self (m' + 2)).two_dvd).symm
      linarith

/-- For $m = |\mathcal{M}| \ge 4$, the singleton partition information of $K_{m, 3}$ equals
$\frac{2}{m - 1} \binom{m}{3} = \frac{m(m - 2)}{3}$ (Appendix C, lines 586 & 592). -/
theorem hypergraphSingletonInfo_completeUniformEdges_three (hm : 4 ≤ Fintype.card M) :
    hypergraphSingletonInfo (completeUniformEdges M 3) id =
      (Fintype.card M : ℝ) * ((Fintype.card M : ℝ) - 2) / 3 := by
  rw [hypergraphSingletonInfo_of_uniform (completeUniformEdges M 3) id
    (fun _ he ↦ card_of_mem_completeUniformEdges he),
    card_completeUniformEdges]
  have h6 : (6 : ℝ) * ((Fintype.card M).choose 3 : ℝ) =
      (Fintype.card M : ℝ) * ((Fintype.card M : ℝ) - 1) * ((Fintype.card M : ℝ) - 2) := by
    have hnat := six_mul_choose_three (Fintype.card M)
    have hcast : ((6 * (Fintype.card M).choose 3 : ℕ) : ℝ) =
        ((Fintype.card M * (Fintype.card M - 1) * (Fintype.card M - 2) : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    have hm1 : 1 ≤ Fintype.card M := by omega
    have hm2 : 2 ≤ Fintype.card M := by omega
    push_cast [Nat.cast_sub hm1, Nat.cast_sub hm2] at hcast
    exact hcast
  have hm1_ne : (Fintype.card M : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast hm
    linarith
  have hchoose : ((Fintype.card M).choose 3 : ℝ) =
      (Fintype.card M : ℝ) * ((Fintype.card M : ℝ) - 1) * ((Fintype.card M : ℝ) - 2) / 6 := by
    linarith
  rw [hchoose]
  field_simp [hm1_ne]
  ring

/-- **Corollary 9, Case 1 (`lem:generic_complete`, Appendix C lines 584–588 — Even $m \ge 4$)**:
When $m = |\mathcal{M}| \ge 4$ is even, Theorem 8 with $A = \mathcal{M}$, $k_i = 1$,
$p_i = (m - 2) / 2$, and blocklength $n = 3$ generates a capacity-achieving perfect secret key of
rate $\frac{m(m - 2)}{3} = C_{\mathrm{SK}}(K_{m, 3})$. -/
theorem corollary_generic_complete_even (hm : 4 ≤ Fintype.card M) (heven : Even (Fintype.card M)) :
    IsTypeSHypergraph (completeUniformEdges M 3) id ∧
    hypergraphSKCapacity (completeUniformEdges M 3) id =
      (Fintype.card M : ℝ) * ((Fintype.card M : ℝ) - 2) / 3 ∧
    ∃ (F : Type u) (_ : Fintype F)
      (prot : HypergraphSKProtocol (completeUniformEdges M 3) id 3 F
        (2 * ∑ _i ∈ (Finset.univ : Finset M), (Fintype.card M - 2) / 2)),
      prot.IsPerfect ∧
      prot.keyRate = hypergraphSKCapacity (completeUniformEdges M 3) id := by
  rcases heven with ⟨r, hr⟩
  let p₀ := (Fintype.card M - 2) / 2
  have hp₀ : 1 ≤ p₀ := by omega
  have hpack : ∀ i ∈ (Finset.univ : Finset M),
      ∃ C : Fin p₀ → (ZMod (Finset.univ.erase i : Finset M).card ≃
        {x : M // x ∈ (Finset.univ.erase i : Finset M)}),
        IsHamiltonianPacking (Finset.univ.erase i)
          (projectedEdges (completeUniformEdges M 3) i) 1 p₀ C := fun i _ ↦ by
    have hV : (Finset.univ.erase i : Finset M).card = 2 * p₀ + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
    rw [projectedEdges_completeUniformEdges_three i]
    obtain ⟨C, hC⟩ := exists_hamiltonianDecomposition_complete_odd (Finset.univ.erase i) hp₀ hV
    exact ⟨C, hC.isHamiltonianPacking⟩
  have hreuse : ∀ e ∈ completeUniformEdges M 3,
      edgeReuseNum (Finset.univ : Finset M) (fun _ ↦ 1) e ≤ 3 := fun e he ↦ by
    rw [edgeReuseNum_of_const _ _ 1 (fun _ _ ↦ rfl), Finset.filter_univ_mem,
      card_of_mem_completeUniformEdges he, mul_one]
  have hrate_eq :
      (2 / (3 : ℝ)) * ∑ _i ∈ (Finset.univ : Finset M), (p₀ : ℝ) =
        (Fintype.card M : ℝ) * ((Fintype.card M : ℝ) - 2) / 3 := by
    have h2p₀ : 2 * p₀ = Fintype.card M - 2 := by omega
    have h2p₀_real : (2 : ℝ) * (p₀ : ℝ) = (Fintype.card M : ℝ) - 2 := by
      have hcast : ((2 * p₀ : ℕ) : ℝ) = ((Fintype.card M - 2 : ℕ) : ℝ) := congrArg Nat.cast h2p₀
      have hm2 : 2 ≤ Fintype.card M := by omega
      push_cast [Nat.cast_sub hm2] at hcast
      exact hcast
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (2 / (3 : ℝ)) * ((Fintype.card M : ℝ) * (p₀ : ℝ))
        = (Fintype.card M : ℝ) * ((2 : ℝ) * (p₀ : ℝ)) / 3 := by ring
      _ = (Fintype.card M : ℝ) * ((Fintype.card M : ℝ) - 2) / 3 := by rw [h2p₀_real]
  have hsing := hypergraphSingletonInfo_completeUniformEdges_three hm
  obtain ⟨htypeS, hcap, _, F, hF, prot, hperf, hprot_rate⟩ :=
    isTypeSHypergraph_and_capacity_of_three_uniform_simple
      (fun _ he ↦ card_of_mem_completeUniformEdges he) hm hpack (by omega : 0 < 3) hreuse
      (by linarith)
  exact ⟨htypeS, hcap.trans hrate_eq, F, hF, prot, hperf, hprot_rate⟩

/-- **Corollary 9, Case 2 (`lem:generic_complete`, Appendix C lines 590–595 — Odd $m \ge 4$)**:
When $m = |\mathcal{M}| \ge 4$ is odd, Theorem 8 with $A = \mathcal{M}$, $k_i = 2$,
$p_i = m - 2$, and blocklength $n = 6$ generates a capacity-achieving perfect secret key of rate
$\frac{m(m - 2)}{3} = C_{\mathrm{SK}}(K_{m, 3})$. -/
theorem corollary_generic_complete_odd (hm : 4 ≤ Fintype.card M) (hodd : Odd (Fintype.card M)) :
    IsTypeSHypergraph (completeUniformEdges M 3) id ∧
    hypergraphSKCapacity (completeUniformEdges M 3) id =
      (Fintype.card M : ℝ) * ((Fintype.card M : ℝ) - 2) / 3 ∧
    ∃ (F : Type u) (_ : Fintype F)
      (prot : HypergraphSKProtocol (completeUniformEdges M 3) id 6 F
        (2 * ∑ _i ∈ (Finset.univ : Finset M), (Fintype.card M - 2))),
      prot.IsPerfect ∧
      prot.keyRate = hypergraphSKCapacity (completeUniformEdges M 3) id := by
  rcases hodd with ⟨r, hr⟩
  have hr2 : 2 ≤ r := by omega
  have hp_eq : 2 * r - 1 = Fintype.card M - 2 := by omega
  have hpack : ∀ i ∈ (Finset.univ : Finset M),
      ∃ C : Fin (Fintype.card M - 2) → (ZMod (Finset.univ.erase i : Finset M).card ≃
        {x : M // x ∈ (Finset.univ.erase i : Finset M)}),
        IsHamiltonianPacking (Finset.univ.erase i)
          (projectedEdges (completeUniformEdges M 3) i) 2 (Fintype.card M - 2) C := fun i _ ↦ by
    have hV : (Finset.univ.erase i : Finset M).card = 2 * r := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
    rw [projectedEdges_completeUniformEdges_three i, ← hp_eq]
    obtain ⟨C, hC⟩ :=
      exists_hamiltonianDecomposition_two_copies_complete_even (Finset.univ.erase i) hr2 hV
    exact ⟨C, hC.isHamiltonianPacking⟩
  have hreuse : ∀ e ∈ completeUniformEdges M 3,
      edgeReuseNum (Finset.univ : Finset M) (fun _ ↦ 2) e ≤ 6 := fun e he ↦ by
    rw [edgeReuseNum_of_const _ _ 2 (fun _ _ ↦ rfl), Finset.filter_univ_mem,
      card_of_mem_completeUniformEdges he]
  have hrate_eq :
      (2 / (6 : ℝ)) * ∑ _i ∈ (Finset.univ : Finset M), ((Fintype.card M - 2 : ℕ) : ℝ) =
        (Fintype.card M : ℝ) * ((Fintype.card M : ℝ) - 2) / 3 := by
    have hm2 : 2 ≤ Fintype.card M := by omega
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_sub hm2]
    ring
  have hsing := hypergraphSingletonInfo_completeUniformEdges_three hm
  obtain ⟨htypeS, hcap, _, F, hF, prot, hperf, hprot_rate⟩ :=
    isTypeSHypergraph_and_capacity_of_three_uniform_simple
      (fun _ he ↦ card_of_mem_completeUniformEdges he) hm hpack (by omega : 0 < 6) hreuse
      (by linarith)
  exact ⟨htypeS, hcap.trans hrate_eq, F, hF, prot, hperf, hprot_rate⟩

/-- **Corollary 9 (`lem:generic_complete`, Section IV lines 349–355 & Appendix C lines 580–595)**:
For the complete $3$-uniform hypergraph $K_{m, 3}$ on $m \ge 4$ vertices, the scheme of Theorem 8
with $A = \mathcal{M}$ achieves the secret key capacity
$C_{\mathrm{SK}}(K_{m, 3}) = \frac{m(m - 2)}{3}$ (at blocklength $n = 3$ for even $m$ and $n = 6$
for odd $m$), and $K_{m, 3}$ is Type-$\mathcal{S}$. -/
theorem corollary_generic_complete (hm : 4 ≤ Fintype.card M) :
    IsTypeSHypergraph (completeUniformEdges M 3) id ∧
    hypergraphSKCapacity (completeUniformEdges M 3) id =
      (Fintype.card M : ℝ) * ((Fintype.card M : ℝ) - 2) / 3 ∧
    ∃ (n k : ℕ) (_ : 0 < n) (F : Type u) (_ : Fintype F)
      (prot : HypergraphSKProtocol (completeUniformEdges M 3) id n F k),
      prot.IsPerfect ∧
      prot.keyRate = hypergraphSKCapacity (completeUniformEdges M 3) id := by
  rcases Nat.even_or_odd (Fintype.card M) with heven | hodd
  · obtain ⟨htypeS, hcap, F, hF, prot, hperf, hrate⟩ := corollary_generic_complete_even hm heven
    exact ⟨htypeS, hcap, 3, _, by omega, F, hF, prot, hperf, hrate⟩
  · obtain ⟨htypeS, hcap, F, hF, prot, hperf, hrate⟩ := corollary_generic_complete_odd hm hodd
    exact ⟨htypeS, hcap, 6, _, by omega, F, hF, prot, hperf, hrate⟩

end CompleteThreeUniform

/-! ## Section 4: Corollary 10 (`lem:generic_hamdecomp`) — Hamiltonian-Decomposable Star -/

section HamiltonianDecompStar

universe u
variable {M : Type u} [Fintype M] [DecidableEq M]

/-- **Corollary 10 (`lem:generic_hamdecomp`, Section IV lines 359–365 & Appendix C lines 599–607)**:
Consider a hypergraphical source on a (possibly multiset) $3$-uniform hypergraph `(E, verts)`
($m = |\mathcal{M}| \ge 4$) for which there exists a vertex $i \in \mathcal{M}$ contained in every
hyperedge (`∀ e ∈ E, i ∈ verts e`) such that the projected multigraph
`((E.filter fun e ↦ i ∈ verts e), fun e ↦ (verts e).erase i)` admits a $1$-copy multigraph
Hamiltonian decomposition into $p$ Hamiltonian cycles. Then:
1. the hypergraphical source on `(E, verts)` is Type-$\mathcal{S}$ (`IsTypeSHypergraph E verts`),
2. its secret key capacity is $C_{\mathrm{SK}}(\mathcal{H}) = 2p$, and
3. the interactive scheme of Theorem 8 with $A = \{i\}$, $k_i = 1$, and blocklength $n = 1$ achieves
   capacity. -/
theorem corollary_generic_hamdecomp
    {α : Type*} [DecidableEq α] {E : Finset α} {verts : α → Finset M}
    (h3 : ∀ e ∈ E, (verts e).card = 3) (hm : 4 ≤ Fintype.card M)
    {i : M} (hstar : ∀ e ∈ E, i ∈ verts e) {p : ℕ}
    {C : Fin p → (ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)})}
    (hdecomp : IsMultigraphHamiltonianDecomposition (Finset.univ.erase i)
      (E.filter fun e ↦ i ∈ verts e) (fun e ↦ (verts e).erase i) 1 p C) :
    IsTypeSHypergraph E verts ∧
    hypergraphSKCapacity E verts = 2 * (p : ℝ) ∧
    ∃ (F : Type u) (_ : Fintype F)
      (prot : HypergraphSKProtocol E verts 1 F (2 * ∑ _j ∈ ({i} : Finset M), p)),
      prot.IsPerfect ∧
      prot.keyRate = hypergraphSKCapacity E verts := by
  have hpack : ∀ j ∈ ({i} : Finset M),
      ∃ C' : Fin p → (ZMod (Finset.univ.erase j : Finset M).card ≃
        {x : M // x ∈ (Finset.univ.erase j : Finset M)}),
        IsMultigraphHamiltonianPacking (Finset.univ.erase j)
          (E.filter fun e ↦ j ∈ verts e) (fun e ↦ (verts e).erase j) 1 p C' := by
    intro j hj
    rcases Finset.mem_singleton.mp hj with rfl
    exact ⟨C, hdecomp.isMultigraphHamiltonianPacking⟩
  have hreuse : ∀ e ∈ E, edgeReuseNum ({i} : Finset M) (fun _ ↦ 1) (verts e) ≤ 1 :=
    fun e he ↦ by
      simp [edgeReuseNum_def, hstar e he]
  have hcard_E : E.card = p * (Fintype.card M - 1) :=
    card_edges_of_star_projected_decomposition hstar hdecomp
  have hsing : hypergraphSingletonInfo E verts = 2 * (p : ℝ) := by
    rw [hypergraphSingletonInfo_of_uniform E verts h3, hcard_E]
    have hm1 : 1 ≤ Fintype.card M := by omega
    have hm1_ne : (Fintype.card M : ℝ) - 1 ≠ 0 := by
      have : (4 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast hm
      linarith
    push_cast [Nat.cast_sub hm1]
    field_simp [hm1_ne]
    ring
  have hrate_eq : (2 / ((1 : ℕ) : ℝ)) * ∑ _j ∈ ({i} : Finset M), (p : ℝ) = 2 * (p : ℝ) := by
    simp
  obtain ⟨htypeS, hcap, _, F, hF, prot, hperf, hprot_rate⟩ :=
    isTypeSHypergraph_and_capacity_of_three_uniform h3 hm hpack (by omega : 0 < 1) hreuse
      (by linarith)
  exact ⟨htypeS, hcap.trans hrate_eq, F, hF, prot, hperf, hprot_rate⟩

/-- **Corollary 10 (`lem:generic_hamdecomp`, Simple-Hypergraph Specialization)**:
Specialization of `corollary_generic_hamdecomp` to a simple hypergraph `E : Finset (Finset M)`. -/
theorem corollary_generic_hamdecomp_simple
    {E : Finset (Finset M)} (h3 : ∀ e ∈ E, e.card = 3) (hm : 4 ≤ Fintype.card M)
    {i : M} (hstar : starEdges E i = E) {p : ℕ}
    {C : Fin p → (ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)})}
    (hdecomp : IsHamiltonianDecomposition (Finset.univ.erase i) (projectedEdges E i) 1 p C) :
    IsTypeSHypergraph E id ∧
    hypergraphSKCapacity E id = 2 * (p : ℝ) ∧
    ∃ (F : Type u) (_ : Fintype F)
      (prot : HypergraphSKProtocol E id 1 F (2 * ∑ _j ∈ ({i} : Finset M), p)),
      prot.IsPerfect ∧
      prot.keyRate = hypergraphSKCapacity E id :=
  corollary_generic_hamdecomp (verts := id) h3 hm
    (fun _ he ↦ (mem_starEdges.mp (hstar.symm ▸ he)).2)
    ((isMultigraphHamiltonianDecomposition_projected_iff E i 1 p C).mpr hdecomp)

/-- Vertex-set incidence map for a concrete non-simple $3$-uniform multiset hypergraph on `Fin 4`
anchored at `0`: the three triangles `{0, 1, 2}`, `{0, 2, 3}`, `{0, 1, 3}` each appear with
multiplicity $2$ across `Fin 3 × Fin 2`. -/
def multisetWitnessVerts : Fin 3 × Fin 2 → Finset (Fin 4)
  | (0, _) => {0, 1, 2}
  | (1, _) => {0, 2, 3}
  | (2, _) => {0, 1, 3}

private theorem multisetWitnessCard :
    (Finset.univ.erase (0 : Fin 4) : Finset (Fin 4)).card = 3 := by decide

private def multisetWitnessE3 :
    ZMod 3 ≃ {x : Fin 4 // x ∈ (Finset.univ.erase (0 : Fin 4) : Finset (Fin 4))} where
  toFun j := ⟨⟨j.val + 1, by have := ZMod.val_lt j; omega⟩, by simp⟩
  invFun x := ((x.1.val - 1 : ℕ) : ZMod 3)
  left_inv j := by
    have hj : j.val < 3 := ZMod.val_lt j
    simp only [Nat.add_sub_cancel]; exact ZMod.natCast_zmod_val j
  right_inv := fun ⟨x, hx⟩ ↦ by
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hxpos : 1 ≤ x.val := Nat.pos_of_ne_zero fun h ↦ hx0 (Fin.ext h)
    have hlt : x.val - 1 < 3 := by omega
    ext; simp only [ZMod.val_natCast_of_lt hlt]; omega

private def multisetWitnessCycle :
    ZMod (Finset.univ.erase (0 : Fin 4) : Finset (Fin 4)).card ≃
      {x : Fin 4 // x ∈ (Finset.univ.erase (0 : Fin 4) : Finset (Fin 4))} :=
  (Equiv.cast (congrArg ZMod multisetWitnessCard)).trans multisetWitnessE3

omit [Fintype M] in
private lemma cycleEdgeSet_cast {q m : ℕ} (hqm : q = m) (f : ZMod m → M) :
    cycleEdgeSet (fun j ↦ f (Equiv.cast (congrArg ZMod hqm) j)) = cycleEdgeSet f := by
  subst hqm; rfl

/-- **Non-Simple Multiset Witness for Corollary 10 (`lem:generic_hamdecomp`)**:
On `Fin 4` anchored at `0`, the multiset hypergraph `(Finset.univ : Finset (Fin 3 × Fin 2))`
with `multisetWitnessVerts` duplicates each of the three hyperedges `{0, 1, 2}`, `{0, 2, 3}`,
`{0, 1, 3}` twice (`multisetWitnessVerts (0, 0) = multisetWitnessVerts (0, 1)`). Its projected
multigraph on `{1, 2, 3}` is $2$ copies of $K_3$, admitting a $1$-copy multigraph Hamiltonian
decomposition into $p = 2$ cycles, so `corollary_generic_hamdecomp` proves it is
Type-$\mathcal{S}$ with secret key capacity $4$ and an interactive blocklength-$1$ perfect key of
rate $4$. -/
theorem corollary_generic_hamdecomp_multiset_witness :
    multisetWitnessVerts (0, 0) = multisetWitnessVerts (0, 1) ∧
    IsTypeSHypergraph (Finset.univ : Finset (Fin 3 × Fin 2)) multisetWitnessVerts ∧
    hypergraphSKCapacity (Finset.univ : Finset (Fin 3 × Fin 2)) multisetWitnessVerts = 4 ∧
    ∃ (F : Type) (_ : Fintype F)
      (prot : HypergraphSKProtocol (Finset.univ : Finset (Fin 3 × Fin 2)) multisetWitnessVerts
        1 F (2 * ∑ _j ∈ ({(0 : Fin 4)} : Finset (Fin 4)), 2)),
      prot.IsPerfect ∧
      prot.keyRate =
        hypergraphSKCapacity (Finset.univ : Finset (Fin 3 × Fin 2)) multisetWitnessVerts := by
  have hdup : multisetWitnessVerts (0, 0) = multisetWitnessVerts (0, 1) := rfl
  have h3 : ∀ e ∈ (Finset.univ : Finset (Fin 3 × Fin 2)),
      (multisetWitnessVerts e).card = 3 := by decide
  have hm : 4 ≤ Fintype.card (Fin 4) := by decide
  have hstar : ∀ e ∈ (Finset.univ : Finset (Fin 3 × Fin 2)),
      (0 : Fin 4) ∈ multisetWitnessVerts e := by decide
  have hcyc : cycleEdgeSet (fun j ↦ (multisetWitnessCycle j).1) =
      ({({1, 2} : Finset (Fin 4)), {2, 3}, {1, 3}} : Finset (Finset (Fin 4))) := by
    rw [show (fun j ↦ (multisetWitnessCycle j).1) =
        fun j ↦ (multisetWitnessE3 (Equiv.cast (congrArg ZMod multisetWitnessCard) j)).1
      from rfl, cycleEdgeSet_cast multisetWitnessCard (fun j ↦ (multisetWitnessE3 j).1),
      cycleEdgeSet_def]
    decide
  have hdecomp : IsMultigraphHamiltonianDecomposition (Finset.univ.erase (0 : Fin 4))
      ((Finset.univ : Finset (Fin 3 × Fin 2)).filter fun e ↦ (0 : Fin 4) ∈ multisetWitnessVerts e)
      (fun e ↦ (multisetWitnessVerts e).erase (0 : Fin 4)) 1 2 (fun _ ↦ multisetWitnessCycle) := by
    rw [IsMultigraphHamiltonianDecomposition_def]
    refine ⟨by decide, by decide, fun _ ↦ ?_, ?_⟩ <;> simp_rw [hcyc] <;> decide
  obtain ⟨htypeS, hcap, hprot⟩ := corollary_generic_hamdecomp h3 hm hstar hdecomp
  exact ⟨hdup, htypeS, by rw [hcap]; norm_num, hprot⟩

end HamiltonianDecompStar

/-! ## Section 5: Corollary 11 (`lem:generic_kite`) — Hollow 3D Kite Hypergraphs -/

section HollowKite

universe u
variable {M : Type u} [Fintype M] [DecidableEq M]

/-- **Corollary 11 (`lem:generic_kite`, Section IV lines 369–375 & Appendix C lines 610–622)**:
For a Hollow 3D Kite hypergraph $\mathcal{H} = (\mathcal{M}, \mathrm{hollowKiteEdges}\,V_1\,V_2)$
on $m = 4r + 1$ vertices ($r \ge 1$, where $V_1 \cup V_2 = \mathcal{M}$, $V_1 \cap V_2 = \emptyset$,
$|V_1| = 2r + 1$, $|V_2| = 2r$):
1. the hypergraphical source on $\mathrm{hollowKiteEdges}\,V_1\,V_2$ is Type-$\mathcal{S}$,
2. its secret key capacity is $C_{\mathrm{SK}}(\mathcal{H}) = r(2r + 1)$, and
3. the scheme of Theorem 8 with $A = V_1$, $k_i = 1$, $p_i = r$, and blocklength $n = 2$ achieves
   capacity! -/
theorem corollary_generic_kite
    {V₁ V₂ : Finset M} (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = Finset.univ)
    {r : ℕ} (hr : 1 ≤ r) (hV₁ : V₁.card = 2 * r + 1) (hV₂ : V₂.card = 2 * r) :
    IsTypeSHypergraph (hollowKiteEdges V₁ V₂) id ∧
    hypergraphSKCapacity (hollowKiteEdges V₁ V₂) id = (r : ℝ) * (2 * (r : ℝ) + 1) ∧
    ∃ (F : Type u) (_ : Fintype F)
      (prot : HypergraphSKProtocol (hollowKiteEdges V₁ V₂) id 2 F
        (2 * ∑ _i ∈ V₁, r)),
      prot.IsPerfect ∧
      prot.keyRate = hypergraphSKCapacity (hollowKiteEdges V₁ V₂) id := by
  have hm_eq : Fintype.card M = 4 * r + 1 := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj, hV₁, hV₂]; omega
  have hm4 : 4 ≤ Fintype.card M := by omega
  have h3 : ∀ e ∈ hollowKiteEdges V₁ V₂, e.card = 3 :=
    fun _ he ↦ card_of_mem_hollowKiteEdges hdisj he
  have hpack : ∀ i ∈ V₁,
      ∃ C : Fin r → (ZMod (Finset.univ.erase i : Finset M).card ≃
        {x : M // x ∈ (Finset.univ.erase i : Finset M)}),
        IsHamiltonianPacking (Finset.univ.erase i)
          (projectedEdges (hollowKiteEdges V₁ V₂) i) 1 r C := fun i hi ↦ by
    have hdisj_i : Disjoint (V₁.erase i) V₂ :=
      Disjoint.mono_left (Finset.erase_subset i V₁) hdisj
    have hcard_i : (V₁.erase i).card = 2 * r := by
      rw [Finset.card_erase_of_mem hi, hV₁]; omega
    have hunion_i : V₁.erase i ∪ V₂ = Finset.univ.erase i := by
      have hiV₂ : i ∉ V₂ := Finset.disjoint_left.mp hdisj hi
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨?_, fun hxi ↦ ?_⟩
      · rintro (⟨hxi, _⟩ | hxV₂)
        · exact hxi
        · exact fun h ↦ hiV₂ (h ▸ hxV₂)
      · have hx_univ : x ∈ V₁ ∪ V₂ := hunion.symm ▸ Finset.mem_univ x
        rcases Finset.mem_union.mp hx_univ with hxV₁ | hxV₂
        · exact Or.inl ⟨hxi, hxV₁⟩
        · exact Or.inr hxV₂
    rw [projectedEdges_hollowKiteEdges hdisj hi, ← hunion_i]
    obtain ⟨C, hC⟩ :=
      exists_hamiltonianDecomposition_completeBipartite hdisj_i hr hcard_i hV₂
    exact ⟨C, hC.isHamiltonianPacking⟩
  have hreuse : ∀ e ∈ hollowKiteEdges V₁ V₂,
      edgeReuseNum V₁ (fun _ ↦ 1) e ≤ 2 := fun e he ↦ by
    rw [edgeReuseNum_of_const V₁ _ 1 (fun _ _ ↦ rfl),
      card_filter_mem_of_mem_hollowKiteEdges hdisj he, mul_one]
  have hsing : hypergraphSingletonInfo (hollowKiteEdges V₁ V₂) id =
      (r : ℝ) * (2 * (r : ℝ) + 1) := by
    rw [hypergraphSingletonInfo_of_uniform (hollowKiteEdges V₁ V₂) id h3,
      card_hollowKiteEdges_eq hdisj hV₁ hV₂, hm_eq]
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hr_ne]
    ring
  have hrate_eq : (2 / ((2 : ℕ) : ℝ)) * ∑ _i ∈ V₁, (r : ℝ) = (r : ℝ) * (2 * (r : ℝ) + 1) := by
    simp only [Finset.sum_const, hV₁, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨htypeS, hcap, _, F, hF, prot, hperf, hprot_rate⟩ :=
    isTypeSHypergraph_and_capacity_of_three_uniform_simple h3 hm4 hpack (by omega : 0 < 2) hreuse
      (by linarith)
  exact ⟨htypeS, hcap.trans hrate_eq, F, hF, prot, hperf, hprot_rate⟩

/-- **Corollary 11 (`lem:generic_kite`, Concrete Specialization on `Fin (4 * r + 1)`)**:
Specialization of `corollary_generic_kite` to the canonical vertex partition
`hollowKiteV₁ r` and `hollowKiteV₂ r` of `Fin (4 * r + 1)`. -/
theorem corollary_generic_kite_fin {r : ℕ} (hr : 1 ≤ r) :
    IsTypeSHypergraph (hollowKiteEdges (hollowKiteV₁ r) (hollowKiteV₂ r)) id ∧
    hypergraphSKCapacity (hollowKiteEdges (hollowKiteV₁ r) (hollowKiteV₂ r)) id =
      (r : ℝ) * (2 * (r : ℝ) + 1) ∧
    ∃ (F : Type) (_ : Fintype F)
      (prot : HypergraphSKProtocol (hollowKiteEdges (hollowKiteV₁ r) (hollowKiteV₂ r)) id 2 F
        (2 * ∑ _i ∈ hollowKiteV₁ r, r)),
      prot.IsPerfect ∧
      prot.keyRate =
        hypergraphSKCapacity (hollowKiteEdges (hollowKiteV₁ r) (hollowKiteV₂ r)) id :=
  corollary_generic_kite
    (disjoint_hollowKiteV₁_hollowKiteV₂ r)
    (hollowKiteV₁_union_hollowKiteV₂ r)
    hr
    (card_hollowKiteV₁ r)
    (card_hollowKiteV₂ r)

end HollowKite

end Papers.arxiv_2601_10697

end
