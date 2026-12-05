module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sena Das, Sagnik Sen, "On identifying
   codes on oriented graphs", arXiv:2608.26593 (v1), https://arxiv.org/abs/2608.26593v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26593.Defs

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Agent-Boost Reduction from $2$-Regular to $d$-Regular Oriented Identifying Codes

This module formalizes the agent-gadget supergraph construction
$(G^*, C^*) = \text{agentBoost } d\ I$ and the polynomial-time degree-boosting equivalence from
Soura Sena Das and Sagnik Sen, *"On identifying codes on oriented graphs"* (`arXiv:2608.26593v1`),
Section 2 (`\label{thm d-regular NP-c}`, lines 552--681), under standard Lean axioms.

## Main declarations

- **Agent geometry and subset-counting identities**:
  `agentCodeCount`, `agentNonCodeCount`, `agentVertCount`,
  `agentCodeCount_add_agentNonCodeCount`, `agentLocalAdj`.
- **Code vertex ranking and supergraph construction**:
  `codeRank`, `codeRank_lt_card`, `codeRank_strictMonoOn`, `codeRank_injOn`, `image_codeRank`,
  `numPairs`, `numAgents`, `agentBoost`, `numVerts_agentBoost`, `embedVert`, `agentVert`.
- **Degree regularity and oriented identifying code equivalence**:
  `isCodeRegularOfDegree_agentBoost`, `isOrientedIdCode_agentBoost_iff`.
- **Polynomial-time computability**:
  `computableInPolyTime_agentBoost`.

## Source correspondence

- `IsIDCode_v5__1_.tex`:
  - Section 2 (lines 569--573): construction of an agent $Y$ from $K_{d+1} - e$ with pivots
    $y_1, y_2$, base vertices $B$ ($|B| = d - 1$), and $2^{d-1} - 1 + 2^{d-1} + 2^{d-1}$
    non-codeword vertices.
  - Section 2 (lines 576--589): construction of $(G^*, C^*)$ by partitioning $C$ into $|C|/2$
    disjoint pairs and attaching $d - 2$ agents to each pair.
  - Section 2 (lines 594--660): forward and backward equivalence showing that $C^*$ is an oriented
    identifying code of $G^*$ if and only if $C$ is an oriented identifying code of $G$.
  - Section 2 (lines 664--681): linear vertex-count bound and polynomial-time reduction.

## Formalization Notes

- `IsIDCode_v5__1_.tex` (lines 665--666): in the vertex count of
  $G^*$ in Theorem 2.4, the printed expression states $2(2^d - 1)$ non-codeword vertices per agent
  and $n + \frac{(d-2)k}{2}(2 + (d-1) + 2(2^d - 1))$ total vertices, overcounting the exact
  non-codeword count `(2^{d-1} - 1) + 2^{d-1} + 2^{d-1} = 3 \cdot 2^{d-1} - 1` from lines 572
  and 618--622 (`agentNonCodeCount_lt_two_mul_two_pow_sub_one`,
  `agentVertCount_lt_paperDisplayBound`, `numVerts_agentBoost_le_paperDisplayBound`,
  `numVerts_agentBoost_lt_paperDisplayBound`). The $O(n)$ polynomial-time bound remains valid.
-/

@[expose] public section

namespace Papers.arxiv_2608_26593

open Computability Finset Function

/-! ### Section 1: Agent Geometry and Subset-Counting Identities -/

/-- Number of code vertices in a single agent $Y$ for target degree $d$: the $2$ pivots $y_1, y_2$
together with the $d - 1$ base vertices $B$, giving $d + 1$ code vertices. -/
def agentCodeCount (d : ℕ) : ℕ := d + 1
/-- Definitional unfolding of `agentCodeCount`. -/
lemma agentCodeCount_def (d : ℕ) : agentCodeCount d = d + 1 := rfl

/-- Number of non-codeword vertices in a single agent $Y$ for target degree $d$:
$2^{d+1} - 2^{d-1} - 1$. -/
def agentNonCodeCount (d : ℕ) : ℕ := 2 ^ (d + 1) - 2 ^ (d - 1) - 1
/-- Definitional unfolding of `agentNonCodeCount`. -/
lemma agentNonCodeCount_def (d : ℕ) : agentNonCodeCount d = 2 ^ (d + 1) - 2 ^ (d - 1) - 1 := rfl

/-- Total number of vertices in a single agent $Y$ for target degree $d$:
$(d + 1) + (3 \cdot 2^{d-1} - 1) = d + 3 \cdot 2^{d-1}$. -/
def agentVertCount (d : ℕ) : ℕ := d + 3 * 2 ^ (d - 1)
/-- Definitional unfolding of `agentVertCount`. -/
lemma agentVertCount_def (d : ℕ) : agentVertCount d = d + 3 * 2 ^ (d - 1) := rfl

/-- For every `d : ℕ`, `agentVertCount d` is strictly positive. -/
theorem agentVertCount_pos (d : ℕ) : 0 < agentVertCount d := by
  rw [agentVertCount_def]; have := Nat.two_pow_pos (d - 1); omega

private lemma agent_nonCodeword_sum_eq (d : ℕ) (hd : 1 ≤ d) :
    (2 ^ (d - 1) - 1) + 2 ^ (d - 1) + 2 ^ (d - 1) = 2 ^ (d + 1) - 2 ^ (d - 1) - 1 := by
  have hd_eq : d + 1 = (d - 1) + 2 := by omega
  have hpow : 2 ^ (d + 1) = 4 * 2 ^ (d - 1) := by rw [hd_eq, Nat.pow_add]; ring
  have := Nat.two_pow_pos (d - 1); omega

/-- For $d \ge 1$, the sum of `agentCodeCount d` and `agentNonCodeCount d` equals
`agentVertCount d`. -/
theorem agentCodeCount_add_agentNonCodeCount (d : ℕ) (hd : 1 ≤ d) :
    agentCodeCount d + agentNonCodeCount d = agentVertCount d := by
  rw [agentCodeCount_def, agentNonCodeCount_def, agentVertCount_def,
    ← agent_nonCodeword_sum_eq d hd]
  have := Nat.two_pow_pos (d - 1); omega

/-- For $d \ge 2$, the exact non-codeword count `agentNonCodeCount d` in an agent is strictly less
than the printed bound `2 * (2 ^ d - 1)` in `IsIDCode_v5__1_.tex` (lines 665--666). -/
theorem agentNonCodeCount_lt_two_mul_two_pow_sub_one (d : ℕ) (hd : 2 ≤ d) :
    agentNonCodeCount d < 2 * (2 ^ d - 1) := by
  rw [agentNonCodeCount_def]
  have hpow_d : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, Nat.pow_succ, mul_comm]
  have hpow_d1 : 2 ^ (d + 1) = 4 * 2 ^ (d - 1) := by
    rw [show d + 1 = (d - 1) + 2 by omega, Nat.pow_add]; ring
  have hpow_ge : 2 ≤ 2 ^ (d - 1) := by
    calc (2 : ℕ) = 2 ^ 1 := rfl
      _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- For $d \ge 2$, the exact agent vertex count `agentVertCount d` is strictly less than the printed
formula `2 + (d - 1) + 2 * (2 ^ d - 1)` in `IsIDCode_v5__1_.tex` (lines 665--666). -/
theorem agentVertCount_lt_paperDisplayBound (d : ℕ) (hd : 2 ≤ d) :
    agentVertCount d < 2 + (d - 1) + 2 * (2 ^ d - 1) := by
  have hsum := agentCodeCount_add_agentNonCodeCount d (by omega)
  have hlt := agentNonCodeCount_lt_two_mul_two_pow_sub_one d hd
  rw [agentCodeCount_def] at hsum
  omega

/-- Local adjacency relation inside an agent $Y$ on local vertex indices `i, j < agentVertCount d`:
- index `0` is pivot $y_1$ and index `1` is pivot $y_2$;
- indices `2 ..< d + 1` are the $d - 1$ base vertices $B$ (each adjacent to all other vertices of
  the agent);
- indices `d + 1 ..< d + 2 ^ (d - 1)` are the $2^{d-1} - 1$ non-codewords $W_0$ adjacent to $B$;
- indices `d + 2 ^ (d - 1) ..< d + 2 * 2 ^ (d - 1)` are the $2^{d-1}$ non-codewords $W_1$ adjacent
  to $y_1$ and $B$;
- indices `d + 2 * 2 ^ (d - 1) ..< d + 3 * 2 ^ (d - 1)` are the $2^{d-1}$ non-codewords $W_2$
  adjacent to $y_2$ and $B$. -/
def agentLocalAdj (d i j : ℕ) : Prop :=
  i ≠ j ∧
    ((2 ≤ i ∧ i < d + 1) ∨ (2 ≤ j ∧ j < d + 1) ∨
      (i = 0 ∧ d + 2 ^ (d - 1) ≤ j ∧ j < d + 2 * 2 ^ (d - 1)) ∨
      (j = 0 ∧ d + 2 ^ (d - 1) ≤ i ∧ i < d + 2 * 2 ^ (d - 1)) ∨
      (i = 1 ∧ d + 2 * 2 ^ (d - 1) ≤ j ∧ j < d + 3 * 2 ^ (d - 1)) ∨
      (j = 1 ∧ d + 2 * 2 ^ (d - 1) ≤ i ∧ i < d + 3 * 2 ^ (d - 1)))

/-- Boolean decider for `agentLocalAdj d i j`. -/
def agentLocalAdjBool (d i j : ℕ) : Bool :=
  decide (i ≠ j) &&
    ((decide (2 ≤ i) && decide (i < d + 1)) || (decide (2 ≤ j) && decide (j < d + 1)) ||
      (decide (i = 0) && decide (d + 2 ^ (d - 1) ≤ j) && decide (j < d + 2 * 2 ^ (d - 1))) ||
      (decide (j = 0) && decide (d + 2 ^ (d - 1) ≤ i) && decide (i < d + 2 * 2 ^ (d - 1))) ||
      (decide (i = 1) && decide (d + 2 * 2 ^ (d - 1) ≤ j) &&
        decide (j < d + 3 * 2 ^ (d - 1))) ||
      (decide (j = 1) && decide (d + 2 * 2 ^ (d - 1) ≤ i) &&
        decide (i < d + 3 * 2 ^ (d - 1))))

/-- `agentLocalAdjBool d i j = true` if and only if `agentLocalAdj d i j`. -/
@[simp, grind =] theorem agentLocalAdjBool_eq_true_iff (d i j : ℕ) :
    agentLocalAdjBool d i j = true ↔ agentLocalAdj d i j := by
  simp only [agentLocalAdjBool, agentLocalAdj, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, and_assoc, or_assoc]

/-- `agentLocalAdj d` is irreflexive. -/
theorem agentLocalAdj_irrefl (d i : ℕ) : ¬ agentLocalAdj d i i := fun h ↦ h.1 rfl

/-- `agentLocalAdj d` is symmetric. -/
theorem agentLocalAdj_symm {d i j : ℕ} (h : agentLocalAdj d i j) : agentLocalAdj d j i := by
  rcases h with ⟨hne, h1 | h2 | h3 | h4 | h5 | h6⟩
  · exact ⟨hne.symm, Or.inr (Or.inl h1)⟩
  · exact ⟨hne.symm, Or.inl h2⟩
  · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inl h3)))⟩
  · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl h4))⟩
  · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))⟩
  · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))⟩

/-- `agentLocalAdjBool d` is symmetric. -/
theorem agentLocalAdjBool_comm (d i j : ℕ) :
    agentLocalAdjBool d i j = agentLocalAdjBool d j i := by
  rw [Bool.eq_iff_iff, agentLocalAdjBool_eq_true_iff, agentLocalAdjBool_eq_true_iff]
  exact ⟨agentLocalAdj_symm, agentLocalAdj_symm⟩

/-- On two code vertices `i, j < d + 1` of an agent, `agentLocalAdj d i j` holds if and only if
`i ≠ j` and at least one of `i, j` is a base vertex (`2 ≤ i ∨ 2 ≤ j`), i.e.
$K_{d+1} - \{y_1 y_2\}$. -/
theorem agentLocalAdj_of_lt_succ {d i j : ℕ} (hi : i < d + 1) (hj : j < d + 1) :
    agentLocalAdj d i j ↔ i ≠ j ∧ (2 ≤ i ∨ 2 ≤ j) := by
  have : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
  unfold agentLocalAdj
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h | h | h | h | h <;> [exact Or.inl h.1; exact Or.inr h.1; omega; omega;
      omega; omega]
  · exact h.elim (fun h ↦ Or.inl ⟨h, hi⟩) (fun h ↦ Or.inr (Or.inl ⟨h, hj⟩))

/-! ### Section 2: Code Ranking and Supergraph Construction `agentBoost` -/

/-- The rank of a vertex `u : Fin I.numVerts` among the codewords of `I.code`, defined as the number
of codewords strictly smaller than `u`. -/
def codeRank (I : IdCodeInstance) (u : Fin I.numVerts) : ℕ := (I.code.filter (· < u)).card
/-- Definitional unfolding of `codeRank`. -/
lemma codeRank_def (I : IdCodeInstance) (u : Fin I.numVerts) :
    codeRank I u = (I.code.filter (· < u)).card := rfl

/-- Raw-index version of `codeRank`: number of code indices `v < I.numVerts` with `v < u`. -/
def codeRankNat (I : IdCodeInstance) (u : ℕ) : ℕ :=
  ((List.range I.numVerts).filter fun v ↦ instanceCodeBit I v && decide (v < u)).length
/-- Definitional unfolding of `codeRankNat`. -/
lemma codeRankNat_def (I : IdCodeInstance) (u : ℕ) :
    codeRankNat I u =
      ((List.range I.numVerts).filter fun v ↦ instanceCodeBit I v && decide (v < u)).length := rfl

/-- For every `u : Fin I.numVerts`, `codeRankNat I u.1` agrees with `codeRank I u`. -/
@[simp, grind =] theorem codeRankNat_val (I : IdCodeInstance) (u : Fin I.numVerts) :
    codeRankNat I u.1 = codeRank I u := by
  rw [codeRankNat_def, codeRank_def]
  have hmap : List.range I.numVerts = (List.finRange I.numVerts).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  have hflt : ((List.range I.numVerts).filter fun v ↦ instanceCodeBit I v && decide (v < u.1)) =
      ((List.finRange I.numVerts).filter fun v : Fin I.numVerts ↦
        decide (v ∈ I.code) && decide (v < u)).map Fin.val := by
    rw [hmap, List.filter_map]; congr 1
    refine List.filter_congr fun v _ ↦ ?_
    dsimp only [Function.comp_apply]; rw [instanceCodeBit_eq_decide I v.2]; rfl
  rw [hflt, List.length_map]
  have hnodup : ((List.finRange I.numVerts).filter fun v : Fin I.numVerts ↦
      decide (v ∈ I.code) && decide (v < u)).Nodup := (List.nodup_finRange I.numVerts).filter _
  rw [← List.toFinset_card_of_nodup hnodup]; congr 1; ext v; simp

/-- Every codeword `u ∈ I.code` has `codeRank I u < I.code.card`. -/
theorem codeRank_lt_card {I : IdCodeInstance} {u : Fin I.numVerts} (hu : u ∈ I.code) :
    codeRank I u < I.code.card := by
  rw [codeRank_def]
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
  have hmem := hsub hu; simp at hmem

/-- `codeRank I` is strictly monotone on `I.code`. -/
theorem codeRank_strictMonoOn (I : IdCodeInstance) :
    StrictMonoOn (codeRank I) (I.code : Set (Fin I.numVerts)) := by
  intro u hu v _ huv; rw [codeRank_def, codeRank_def]
  refine Finset.card_lt_card ⟨fun w hw ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.trans huv⟩
  · have hu_lt := hsub (Finset.mem_filter.mpr ⟨hu, huv⟩); simp at hu_lt

/-- `codeRank I` is injective on `I.code`. -/
theorem codeRank_injOn (I : IdCodeInstance) :
    Set.InjOn (codeRank I) (I.code : Set (Fin I.numVerts)) :=
  (codeRank_strictMonoOn I).injOn

/-- The image of `I.code` under `codeRank I` is `Finset.range I.code.card`. -/
theorem image_codeRank (I : IdCodeInstance) :
    I.code.image (codeRank I) = Finset.range I.code.card := by
  refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
  · rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
    exact Finset.mem_range.mpr (codeRank_lt_card hu)
  · rw [Finset.card_range, Finset.card_image_of_injOn (codeRank_injOn I)]

/-- For every `k < I.code.card`, there exists a codeword `u ∈ I.code` with `codeRank I u = k`. -/
theorem exists_mem_code_codeRank_eq (I : IdCodeInstance) {k : ℕ} (hk : k < I.code.card) :
    ∃ u ∈ I.code, codeRank I u = k := by
  have hmem : k ∈ I.code.image (codeRank I) := by
    rw [image_codeRank I]; exact Finset.mem_range.mpr hk
  exact Finset.mem_image.mp hmem

/-- For every `k < I.code.card`, there is a unique codeword `u ∈ I.code` with
`codeRank I u = k`. -/
theorem card_filter_code_codeRank_eq (I : IdCodeInstance) {k : ℕ} (hk : k < I.code.card) :
    (I.code.filter fun u ↦ codeRank I u = k).card = 1 := by
  rcases exists_mem_code_codeRank_eq I hk with ⟨u, hu, hku⟩
  rw [Finset.card_eq_one]; refine ⟨u, ?_⟩; ext v
  simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨hv, hkv⟩ ↦ codeRank_injOn I hv hu (hkv.trans hku.symm),
    fun hvu ↦ ⟨hvu ▸ hu, hvu ▸ hku⟩⟩

/-- Number of disjoint codeword pairs `I.code.card / 2` in an instance `I`. -/
def numPairs (I : IdCodeInstance) : ℕ := I.code.card / 2
/-- Definitional unfolding of `numPairs`. -/
lemma numPairs_def (I : IdCodeInstance) : numPairs I = I.code.card / 2 := rfl

/-- Total number of agent gadgets `(I.code.card / 2) * (d - 2)` attached in `agentBoost d I`. -/
def numAgents (d : ℕ) (I : IdCodeInstance) : ℕ := (I.code.card / 2) * (d - 2)
/-- Definitional unfolding of `numAgents`. -/
lemma numAgents_def (d : ℕ) (I : IdCodeInstance) :
    numAgents d I = (I.code.card / 2) * (d - 2) := rfl

/-- Total number of vertices of the boosted instance `agentBoost d I`. -/
def agentBoostNumVerts (d : ℕ) (I : IdCodeInstance) : ℕ :=
  I.numVerts + (I.code.card / 2) * (d - 2) * agentVertCount d
/-- Definitional unfolding of `agentBoostNumVerts`. -/
lemma agentBoostNumVerts_def (d : ℕ) (I : IdCodeInstance) :
    agentBoostNumVerts d I = I.numVerts + (I.code.card / 2) * (d - 2) * agentVertCount d := rfl

/-- Cross-edge predicate between a raw vertex `u < I.numVerts` of `I` and an agent vertex at raw
offset `off = v - I.numVerts`. -/
def boostCrossAdjBool (d : ℕ) (I : IdCodeInstance) (u off : ℕ) : Bool :=
  let a := off / agentVertCount d; let loc := off % agentVertCount d
  instanceCodeBit I u && decide (loc < 2) && decide (codeRankNat I u = 2 * (a / (d - 2)) + loc)

/-- Full raw-index adjacency decider for `agentBoost d I`. -/
noncomputable def boostAdjBit (d : ℕ) (I : IdCodeInstance) (u v : ℕ) : Bool :=
  if decide (u < I.numVerts) then
    if decide (v < I.numVerts) then instanceAdjBit I u v
    else boostCrossAdjBool d I u (v - I.numVerts)
  else
    if decide (v < I.numVerts) then boostCrossAdjBool d I v (u - I.numVerts)
    else
      let offU := u - I.numVerts; let offV := v - I.numVerts
      decide (offU / agentVertCount d = offV / agentVertCount d) &&
        agentLocalAdjBool d (offU % agentVertCount d) (offV % agentVertCount d)

/-- Raw-index code membership decider for `agentBoost d I`. -/
def boostCodeBit (d : ℕ) (I : IdCodeInstance) (u : ℕ) : Bool :=
  if decide (u < I.numVerts) then instanceCodeBit I u
  else decide ((u - I.numVerts) % agentVertCount d < d + 1)

private lemma boostAdjBit_irrefl (d : ℕ) (I : IdCodeInstance) (u : Fin (agentBoostNumVerts d I)) :
    ¬ (boostAdjBit d I u.1 u.1 = true) := by
  dsimp only [boostAdjBit]
  by_cases hu : u.1 < I.numVerts <;>
    simp [hu, instanceAdjBit_eq_true_iff, agentLocalAdj_irrefl]

private lemma boostAdjBit_symm (d : ℕ) (I : IdCodeInstance)
    (u v : Fin (agentBoostNumVerts d I)) :
    boostAdjBit d I u.1 v.1 = boostAdjBit d I v.1 u.1 := by
  dsimp only [boostAdjBit]
  by_cases hu : u.1 < I.numVerts <;> by_cases hv : v.1 < I.numVerts
  · simp only [decide_eq_true hu, decide_eq_true hv, ↓reduceIte, Bool.eq_iff_iff,
      instanceAdjBit_eq_true_iff I hu hv, instanceAdjBit_eq_true_iff I hv hu]
    exact I.graph.adj_comm _ _
  · simp [hu, hv]
  · simp [hu, hv]
  · simp only [decide_eq_false hu, decide_eq_false hv, Bool.false_eq_true, ↓reduceIte]
    rw [agentLocalAdjBool_comm d ((u.1 - I.numVerts) % agentVertCount d)
      ((v.1 - I.numVerts) % agentVertCount d)]
    by_cases heq : (u.1 - I.numVerts) / agentVertCount d = (v.1 - I.numVerts) / agentVertCount d
    · simp [heq]
    · simp [heq, Ne.symm heq]

/-- The degree-boosting supergraph construction $(G^*, C^*) = \text{agentBoost } d\ I$: attaches
$d - 2$ agent gadgets of size `agentVertCount d` to each of the `I.code.card / 2` pairs of
codewords of `I`. -/
noncomputable def agentBoost (d : ℕ) (I : IdCodeInstance) : IdCodeInstance where
  numVerts := agentBoostNumVerts d I
  graph :=
    { Adj u v := boostAdjBit d I u.1 v.1 = true
      symm := ⟨fun _ _ h ↦ by rwa [boostAdjBit_symm]⟩
      loopless := ⟨fun u ↦ by exact boostAdjBit_irrefl d I u⟩ }
  code := Finset.univ.filter fun u ↦ boostCodeBit d I u.1 = true

/-- The number of vertices of `agentBoost d I` is
`I.numVerts + (I.code.card / 2) * (d - 2) * agentVertCount d`. -/
@[simp, grind =] theorem numVerts_agentBoost (d : ℕ) (I : IdCodeInstance) :
    (agentBoost d I).numVerts = I.numVerts + (I.code.card / 2) * (d - 2) * agentVertCount d := rfl

/-- For $d \ge 2$, `(agentBoost d I).numVerts` is bounded above by the vertex-count expression
printed in `IsIDCode_v5__1_.tex` (lines 665--666). -/
theorem numVerts_agentBoost_le_paperDisplayBound (d : ℕ) (I : IdCodeInstance) (hd : 2 ≤ d) :
    (agentBoost d I).numVerts ≤
      I.numVerts + (I.code.card / 2) * (d - 2) * (2 + (d - 1) + 2 * (2 ^ d - 1)) := by
  rw [numVerts_agentBoost]
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (agentVertCount_lt_paperDisplayBound d hd).le) _

/-- For $d \ge 3$ and `2 ≤ I.code.card`, `(agentBoost d I).numVerts` is strictly less than the
vertex-count expression printed in `IsIDCode_v5__1_.tex` (lines 665--666). -/
theorem numVerts_agentBoost_lt_paperDisplayBound {d : ℕ} {I : IdCodeInstance}
    (hd : 3 ≤ d) (hc : 2 ≤ I.code.card) :
    (agentBoost d I).numVerts <
      I.numVerts + (I.code.card / 2) * (d - 2) * (2 + (d - 1) + 2 * (2 ^ d - 1)) := by
  rw [numVerts_agentBoost]
  have hpos : 0 < (I.code.card / 2) * (d - 2) :=
    Nat.mul_pos (Nat.div_pos hc (by omega)) (by omega)
  exact Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_left (agentVertCount_lt_paperDisplayBound d (by omega)) hpos) _

/-- Adjacency in `(agentBoost d I).graph` is given by `boostAdjBit d I u.1 v.1 = true`. -/
theorem agentBoost_adj_iff (d : ℕ) (I : IdCodeInstance) (u v : Fin (agentBoost d I).numVerts) :
    (agentBoost d I).graph.Adj u v ↔ boostAdjBit d I u.1 v.1 = true := Iff.rfl

/-- Membership in `(agentBoost d I).code` is given by `boostCodeBit d I u.1 = true`. -/
theorem mem_agentBoost_code_iff (d : ℕ) (I : IdCodeInstance) (u : Fin (agentBoost d I).numVerts) :
    u ∈ (agentBoost d I).code ↔ boostCodeBit d I u.1 = true :=
  ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩⟩

/-- Embedding of vertices of `I` into `agentBoost d I`. -/
def embedVert (d : ℕ) (I : IdCodeInstance) (u : Fin I.numVerts) :
    Fin (agentBoost d I).numVerts :=
  ⟨u.1, by rw [numVerts_agentBoost]; have := u.2; omega⟩

/-- Value of `embedVert d I u`. -/
@[simp, grind =] theorem val_embedVert (d : ℕ) (I : IdCodeInstance) (u : Fin I.numVerts) :
    (embedVert d I u).1 = u.1 := rfl

/-- `embedVert d I` is injective. -/
theorem embedVert_injective (d : ℕ) (I : IdCodeInstance) :
    Function.Injective (embedVert d I) := by
  intro u v h; ext; simpa using congrArg Fin.val h

/-- Inj-iff for `embedVert d I`. -/
@[simp, grind =] theorem embedVert_inj (d : ℕ) (I : IdCodeInstance) {u v : Fin I.numVerts} :
    embedVert d I u = embedVert d I v ↔ u = v :=
  (embedVert_injective d I).eq_iff

/-- Embedding of the `loc`-th vertex of the `a`-th agent into `agentBoost d I`. -/
def agentVert (d : ℕ) (I : IdCodeInstance) (a : Fin (numAgents d I))
    (loc : Fin (agentVertCount d)) : Fin (agentBoost d I).numVerts :=
  ⟨I.numVerts + (a.1 * agentVertCount d + loc.1), by
    rw [numVerts_agentBoost, ← numAgents_def]
    have h1 : a.1 * agentVertCount d + loc.1 < (a.1 + 1) * agentVertCount d := by
      rw [Nat.add_one_mul]; exact Nat.add_lt_add_left loc.2 _
    have h2 : (a.1 + 1) * agentVertCount d ≤ numAgents d I * agentVertCount d :=
      Nat.mul_le_mul_right _ a.2
    omega⟩

/-- Value of `agentVert d I a loc`. -/
@[simp, grind =] theorem val_agentVert (d : ℕ) (I : IdCodeInstance) (a : Fin (numAgents d I))
    (loc : Fin (agentVertCount d)) :
    (agentVert d I a loc).1 = I.numVerts + (a.1 * agentVertCount d + loc.1) := rfl

private lemma not_add_lt_self (n k : ℕ) : ¬ (n + k < n) := by omega

@[simp] private lemma agentVert_mul_add_div (d : ℕ) {I : IdCodeInstance} (a : Fin (numAgents d I))
    (loc : Fin (agentVertCount d)) :
    (a.1 * agentVertCount d + loc.1) / agentVertCount d = a.1 := by
  rw [mul_comm a.1 (agentVertCount d), Nat.mul_add_div (agentVertCount_pos d),
    Nat.div_eq_of_lt loc.2, add_zero]

@[simp] private lemma agentVert_loc_mod (d : ℕ) (loc : Fin (agentVertCount d)) :
    loc.1 % agentVertCount d = loc.1 :=
  Nat.mod_eq_of_lt loc.2

private lemma agentVert_offset_div (d : ℕ) (I : IdCodeInstance) (a : Fin (numAgents d I))
    (loc : Fin (agentVertCount d)) :
    ((agentVert d I a loc).1 - I.numVerts) / agentVertCount d = a.1 := by simp

private lemma agentVert_offset_mod (d : ℕ) (I : IdCodeInstance) (a : Fin (numAgents d I))
    (loc : Fin (agentVertCount d)) :
    ((agentVert d I a loc).1 - I.numVerts) % agentVertCount d = loc.1 := by simp

/-- `agentVert d I` is injective in both arguments. -/
@[simp, grind =] theorem agentVert_inj (d : ℕ) (I : IdCodeInstance)
    {a₁ a₂ : Fin (numAgents d I)} {loc₁ loc₂ : Fin (agentVertCount d)} :
    agentVert d I a₁ loc₁ = agentVert d I a₂ loc₂ ↔ a₁ = a₂ ∧ loc₁ = loc₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hl⟩ ↦ by subst ha; subst hl; rfl⟩
  have hdiv : ((agentVert d I a₁ loc₁).1 - I.numVerts) / agentVertCount d =
      ((agentVert d I a₂ loc₂).1 - I.numVerts) / agentVertCount d := by rw [h]
  have hmod : ((agentVert d I a₁ loc₁).1 - I.numVerts) % agentVertCount d =
      ((agentVert d I a₂ loc₂).1 - I.numVerts) % agentVertCount d := by rw [h]
  rw [agentVert_offset_div, agentVert_offset_div] at hdiv
  rw [agentVert_offset_mod, agentVert_offset_mod] at hmod
  exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

/-- No embedded vertex of `I` equals any agent vertex. -/
@[simp] theorem embedVert_ne_agentVert (d : ℕ) (I : IdCodeInstance) (u : Fin I.numVerts)
    (a : Fin (numAgents d I)) (loc : Fin (agentVertCount d)) :
    embedVert d I u ≠ agentVert d I a loc := by
  intro h; have hval := congrArg Fin.val h
  simp only [val_embedVert, val_agentVert] at hval; have := u.2; omega

/-- No agent vertex equals any embedded vertex of `I`. -/
@[simp] theorem agentVert_ne_embedVert (d : ℕ) (I : IdCodeInstance)
    (a : Fin (numAgents d I)) (loc : Fin (agentVertCount d)) (u : Fin I.numVerts) :
    agentVert d I a loc ≠ embedVert d I u :=
  (embedVert_ne_agentVert d I u a loc).symm

/-- Every vertex of `agentBoost d I` is either `embedVert d I u` for some `u : Fin I.numVerts`
or `agentVert d I a loc` for some `a : Fin (numAgents d I)` and `loc : Fin (agentVertCount d)`. -/
theorem eq_embedVert_or_agentVert (d : ℕ) (I : IdCodeInstance)
    (x : Fin (agentBoost d I).numVerts) :
    (∃ u : Fin I.numVerts, x = embedVert d I u) ∨
      ∃ (a : Fin (numAgents d I)) (loc : Fin (agentVertCount d)), x = agentVert d I a loc := by
  by_cases hx : x.1 < I.numVerts
  · exact Or.inl ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
  · right
    let off := x.1 - I.numVerts
    have hx2 : x.1 < I.numVerts + numAgents d I * agentVertCount d := x.2
    have hoff : off < numAgents d I * agentVertCount d := by omega
    have ha : off / agentVertCount d < numAgents d I :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hoff)
    have hloc : off % agentVertCount d < agentVertCount d :=
      Nat.mod_lt off (agentVertCount_pos d)
    refine ⟨⟨off / agentVertCount d, ha⟩, ⟨off % agentVertCount d, hloc⟩, Fin.ext ?_⟩
    simp only [val_agentVert]
    have hdiv := Nat.div_add_mod off (agentVertCount d)
    rw [mul_comm (agentVertCount d) (off / agentVertCount d)] at hdiv; omega

/-- An embedded vertex `embedVert d I u` belongs to `(agentBoost d I).code` iff `u ∈ I.code`. -/
@[simp, grind =] theorem embedVert_mem_code_iff (d : ℕ) (I : IdCodeInstance)
    (u : Fin I.numVerts) :
    embedVert d I u ∈ (agentBoost d I).code ↔ u ∈ I.code := by
  rw [mem_agentBoost_code_iff, boostCodeBit, val_embedVert]
  simp [u.2, instanceCodeBit_eq_true_iff I u.2]

/-- An embedded vertex `embedVert d I u` belongs to `(agentBoost d I).codeSet` iff
`u ∈ I.codeSet`. -/
@[simp, grind =] theorem embedVert_mem_codeSet_iff (d : ℕ) (I : IdCodeInstance)
    (u : Fin I.numVerts) :
    embedVert d I u ∈ (agentBoost d I).codeSet ↔ u ∈ I.codeSet :=
  embedVert_mem_code_iff d I u

/-- If `I` has a non-empty code (`IsCode I.codeSet`), then `agentBoost d I` also has a non-empty
code (`IsCode (agentBoost d I).codeSet`). -/
theorem isCode_agentBoost_of_isCode {d : ℕ} {I : IdCodeInstance} (h : IsCode I.codeSet) :
    IsCode (agentBoost d I).codeSet := by
  rcases h with ⟨u, hu⟩
  exact ⟨embedVert d I u, (embedVert_mem_codeSet_iff d I u).mpr hu⟩

/-- An agent vertex `agentVert d I a loc` belongs to `(agentBoost d I).code` iff `loc.1 < d + 1`. -/
@[simp, grind =] theorem agentVert_mem_code_iff (d : ℕ) (I : IdCodeInstance)
    (a : Fin (numAgents d I)) (loc : Fin (agentVertCount d)) :
    agentVert d I a loc ∈ (agentBoost d I).code ↔ loc.1 < d + 1 := by
  rw [mem_agentBoost_code_iff, boostCodeBit]
  simp only [val_agentVert, not_add_lt_self, decide_false, Bool.false_eq_true, ↓reduceIte,
    add_tsub_cancel_left, Nat.mul_add_mod_self_right, agentVert_loc_mod, decide_eq_true_eq]

/-- An agent vertex `agentVert d I a loc` belongs to `(agentBoost d I).codeSet` iff
`loc.1 < d + 1`. -/
@[simp, grind =] theorem agentVert_mem_codeSet_iff (d : ℕ) (I : IdCodeInstance)
    (a : Fin (numAgents d I)) (loc : Fin (agentVertCount d)) :
    agentVert d I a loc ∈ (agentBoost d I).codeSet ↔ loc.1 < d + 1 :=
  agentVert_mem_code_iff d I a loc

/-- Adjacency between two embedded vertices of `I` in `(agentBoost d I).graph`. -/
@[simp, grind =] theorem agentBoost_adj_embedVert_embedVert (d : ℕ) (I : IdCodeInstance)
    (u v : Fin I.numVerts) :
    (agentBoost d I).graph.Adj (embedVert d I u) (embedVert d I v) ↔ I.graph.Adj u v := by
  rw [agentBoost_adj_iff, boostAdjBit, val_embedVert, val_embedVert]
  simp [u.2, v.2, instanceAdjBit_eq_true_iff I u.2 v.2]

/-- Adjacency between an embedded vertex `embedVert d I u` and an agent vertex
`agentVert d I a loc` in `(agentBoost d I).graph`. -/
@[simp, grind =] theorem agentBoost_adj_embedVert_agentVert (d : ℕ) (I : IdCodeInstance)
    (u : Fin I.numVerts) (a : Fin (numAgents d I)) (loc : Fin (agentVertCount d)) :
    (agentBoost d I).graph.Adj (embedVert d I u) (agentVert d I a loc) ↔
      u ∈ I.code ∧ loc.1 < 2 ∧ codeRank I u = 2 * (a.1 / (d - 2)) + loc.1 := by
  rw [agentBoost_adj_iff, boostAdjBit, val_embedVert]
  simp only [u.2, decide_true, ↓reduceIte, val_agentVert, not_add_lt_self, decide_false,
    Bool.false_eq_true, boostCrossAdjBool, add_tsub_cancel_left, Nat.mul_add_mod_self_right,
    agentVert_loc_mod, agentVert_mul_add_div, Bool.and_eq_true,
    instanceCodeBit_eq_true_iff I u.2, decide_eq_true_eq, codeRankNat_val, and_assoc]

/-- Adjacency between an agent vertex `agentVert d I a loc` and an embedded vertex
`embedVert d I u` in `(agentBoost d I).graph`. -/
@[simp, grind =] theorem agentBoost_adj_agentVert_embedVert (d : ℕ) (I : IdCodeInstance)
    (a : Fin (numAgents d I)) (loc : Fin (agentVertCount d)) (u : Fin I.numVerts) :
    (agentBoost d I).graph.Adj (agentVert d I a loc) (embedVert d I u) ↔
      u ∈ I.code ∧ loc.1 < 2 ∧ codeRank I u = 2 * (a.1 / (d - 2)) + loc.1 := by
  rw [(agentBoost d I).graph.adj_comm, agentBoost_adj_embedVert_agentVert]

/-- Adjacency between two agent vertices `agentVert d I a₁ loc₁` and `agentVert d I a₂ loc₂`
in `(agentBoost d I).graph`. -/
@[simp, grind =] theorem agentBoost_adj_agentVert_agentVert (d : ℕ) (I : IdCodeInstance)
    (a₁ a₂ : Fin (numAgents d I)) (loc₁ loc₂ : Fin (agentVertCount d)) :
    (agentBoost d I).graph.Adj (agentVert d I a₁ loc₁) (agentVert d I a₂ loc₂) ↔
      a₁ = a₂ ∧ agentLocalAdj d loc₁.1 loc₂.1 := by
  rw [agentBoost_adj_iff, boostAdjBit]
  simp [agentLocalAdjBool_eq_true_iff, Fin.ext_iff]

/-! ### Section 3: Degree Regularity of `agentBoost` -/

private lemma card_filter_fin_eq_card_filter_range (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Fin N)).filter fun x ↦ P x.1).card =
      ((Finset.range N).filter P).card := by
  refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
    exact ⟨x.2, hx⟩
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨⟨k, hk.1⟩, hk.2, rfl⟩
private lemma d_add_one_le_agentVertCount (d : ℕ) : d + 1 ≤ agentVertCount d := by
  rw [agentVertCount_def]; have : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow; omega
private lemma card_agent_base_filter (d : ℕ) (hd : 1 ≤ d) :
    ((Finset.univ : Finset (Fin (agentVertCount d))).filter fun loc ↦
      2 ≤ loc.1 ∧ loc.1 < d + 1).card = d - 1 := by
  rw [card_filter_fin_eq_card_filter_range (agentVertCount d) (fun k ↦ 2 ≤ k ∧ k < d + 1)]
  have heq : (Finset.range (agentVertCount d)).filter (fun k ↦ 2 ≤ k ∧ k < d + 1) =
      Finset.Ico 2 (d + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have := d_add_one_le_agentVertCount d; omega
  rw [heq, Nat.card_Ico]; omega
private lemma card_agent_code_ne_filter (d : ℕ) {k₀ : ℕ} (hk₀ : k₀ < d + 1) :
    ((Finset.univ : Finset (Fin (agentVertCount d))).filter fun loc ↦
      loc.1 < d + 1 ∧ loc.1 ≠ k₀).card = d := by
  rw [card_filter_fin_eq_card_filter_range (agentVertCount d) (fun k ↦ k < d + 1 ∧ k ≠ k₀)]
  have heq : (Finset.range (agentVertCount d)).filter (fun k ↦ k < d + 1 ∧ k ≠ k₀) =
      (Finset.range (d + 1)).erase k₀ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    have := d_add_one_le_agentVertCount d; omega
  rw [heq, Finset.card_erase_of_mem (Finset.mem_range.mpr hk₀), Finset.card_range,
    Nat.add_sub_cancel]
private lemma card_agents_with_pair_eq {d : ℕ} {I : IdCodeInstance} (hd : 3 ≤ d)
    {p₀ : ℕ} (hp₀ : p₀ < I.code.card / 2) :
    ((Finset.univ : Finset (Fin (numAgents d I))).filter fun a ↦
      a.1 / (d - 2) = p₀).card = d - 2 := by
  rw [card_filter_fin_eq_card_filter_range (numAgents d I) (fun k ↦ k / (d - 2) = p₀)]
  have heq : (Finset.range (numAgents d I)).filter (fun k ↦ k / (d - 2) = p₀) =
      Finset.Ico (p₀ * (d - 2)) ((p₀ + 1) * (d - 2)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, numAgents_def]
    have hd2 : 0 < d - 2 := by omega
    refine ⟨fun ⟨_, hdiv⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have hdm := Nat.div_add_mod k (d - 2); have hmod := Nat.mod_lt k hd2
      rw [hdiv, mul_comm (d - 2) p₀] at hdm; rw [Nat.add_one_mul]; omega
    · refine ⟨lt_of_lt_of_le h2 (Nat.mul_le_mul_right (d - 2) hp₀), ?_⟩
      have hk_eq : k = (k - p₀ * (d - 2)) + p₀ * (d - 2) := by omega
      have hlt : k - p₀ * (d - 2) < d - 2 := by rw [Nat.add_one_mul] at h2; omega
      rw [hk_eq, Nat.add_mul_div_right _ _ hd2, Nat.div_eq_of_lt hlt, zero_add]
  rw [heq, Nat.card_Ico, Nat.add_one_mul, Nat.add_sub_cancel_left]
private def agentCodePairs (d : ℕ) (I : IdCodeInstance) :
    Finset (Fin (numAgents d I) × Fin (agentVertCount d)) :=
  Finset.univ.filter fun p ↦ p.2.1 < d + 1
private lemma agentBoost_code_eq_union (d : ℕ) (I : IdCodeInstance) :
    (agentBoost d I).code = I.code.image (embedVert d I) ∪
      (agentCodePairs d I).image (fun p ↦ agentVert d I p.1 p.2) := by
  ext x; simp only [Finset.mem_union, Finset.mem_image, agentCodePairs, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists]
  rcases eq_embedVert_or_agentVert d I x with ⟨u, rfl⟩ | ⟨a, loc, rfl⟩
  · rw [embedVert_mem_code_iff]
    exact ⟨fun h ↦ Or.inl ⟨u, h, rfl⟩,
      fun h ↦ h.elim (fun ⟨v, hv, heq⟩ ↦ (embedVert_inj d I).mp heq ▸ hv)
        (fun ⟨a, b, _, heq⟩ ↦ (agentVert_ne_embedVert d I a b u heq).elim)⟩
  · rw [agentVert_mem_code_iff]
    exact ⟨fun h ↦ Or.inr ⟨a, loc, h, rfl⟩,
      fun h ↦ h.elim (fun ⟨v, _, heq⟩ ↦ (embedVert_ne_agentVert d I v a loc heq).elim)
        (fun ⟨a', b, hb, heq⟩ ↦ ((agentVert_inj d I).mp heq).2 ▸ hb)⟩
private lemma disjoint_embed_agent_code (d : ℕ) (I : IdCodeInstance) :
    Disjoint (I.code.image (embedVert d I))
      ((agentCodePairs d I).image (fun p ↦ agentVert d I p.1 p.2)) := by
  rw [Finset.disjoint_left]; rintro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨u, _, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨⟨a, loc⟩, _, heq⟩
  exact embedVert_ne_agentVert d I u a loc heq.symm
private lemma codeDegree_agentBoost_eq (d : ℕ) (I : IdCodeInstance)
    (x : Fin (agentBoost d I).numVerts) :
    (agentBoost d I).codeDegree x =
      (I.code.filter fun v ↦
        let _ := Classical.decRel (agentBoost d I).graph.Adj
        decide ((agentBoost d I).graph.Adj x (embedVert d I v))).card +
      ((agentCodePairs d I).filter fun p ↦
        let _ := Classical.decRel (agentBoost d I).graph.Adj
        decide ((agentBoost d I).graph.Adj x (agentVert d I p.1 p.2))).card := by
  classical
  rw [IdCodeInstance.codeDegree_def, agentBoost_code_eq_union, Finset.filter_union,
    Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) (disjoint_embed_agent_code d I))]
  congr 1
  · rw [Finset.filter_image, Finset.card_image_of_injective _ (embedVert_injective d I)]
  · rw [Finset.filter_image, Finset.card_image_of_injective]
    intro ⟨a₁, l₁⟩ ⟨a₂, l₂⟩ h; obtain ⟨rfl, rfl⟩ := (agentVert_inj d I).mp h; rfl

/-- If $d \ge 3$, `I.code.card` is even, and `I` is code-$2$-regular (`I.IsCodeRegularOfDegree 2`),
then `agentBoost d I` is code-$d$-regular (`(agentBoost d I).IsCodeRegularOfDegree d`). -/
theorem isCodeRegularOfDegree_agentBoost {d : ℕ} {I : IdCodeInstance}
    (hd : 3 ≤ d) (heven : Even I.code.card) (hreg : I.IsCodeRegularOfDegree 2) :
    (agentBoost d I).IsCodeRegularOfDegree d := by
  classical
  rw [isCodeRegularOfDegree_iff_forall_codeDegree] at hreg ⊢
  intro x hx; rw [codeDegree_agentBoost_eq]
  rcases eq_embedVert_or_agentVert d I x with ⟨u, rfl⟩ | ⟨a₀, loc₀, rfl⟩
  · rw [embedVert_mem_code_iff] at hx
    have h1 : (I.code.filter fun v ↦
        let _ := Classical.decRel (agentBoost d I).graph.Adj
        decide ((agentBoost d I).graph.Adj (embedVert d I u) (embedVert d I v))).card = 2 := by
      have hflt : (I.code.filter fun v ↦
          let _ := Classical.decRel (agentBoost d I).graph.Adj
          decide ((agentBoost d I).graph.Adj (embedVert d I u) (embedVert d I v))) =
          (I.code.filter fun v ↦
            let _ := Classical.decRel I.graph.Adj; decide (I.graph.Adj u v)) :=
        Finset.filter_congr fun v _ ↦ by simp
      rw [hflt, ← IdCodeInstance.codeDegree_def, hreg u hx]
    have h2 : ((agentCodePairs d I).filter fun p ↦
        let _ := Classical.decRel (agentBoost d I).graph.Adj
        decide ((agentBoost d I).graph.Adj (embedVert d I u)
          (agentVert d I p.1 p.2))).card = d - 2 := by
      let p₀ := codeRank I u / 2; let s₀ := codeRank I u % 2
      have hrank_lt : codeRank I u < I.code.card := codeRank_lt_card hx
      rcases heven with ⟨m, hm⟩
      have hp₀ : p₀ < I.code.card / 2 := by omega
      have hs₀_lt : s₀ < agentVertCount d := by have := d_add_one_le_agentVertCount d; omega
      let locS : Fin (agentVertCount d) := ⟨s₀, hs₀_lt⟩
      have hbij : ((agentCodePairs d I).filter fun p ↦
          let _ := Classical.decRel (agentBoost d I).graph.Adj
          decide ((agentBoost d I).graph.Adj (embedVert d I u) (agentVert d I p.1 p.2))).card =
          ((Finset.univ : Finset (Fin (numAgents d I))).filter fun a ↦
            a.1 / (d - 2) = p₀).card := by
        refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
          (fun a ha ↦ ?_)
        · simp only [Finset.mem_filter, agentCodePairs, Finset.mem_univ, true_and,
            decide_eq_true_eq, agentBoost_adj_embedVert_agentVert, hx] at hp ⊢; omega
        · simp only [Finset.mem_filter, agentCodePairs, Finset.mem_univ, true_and,
            decide_eq_true_eq, agentBoost_adj_embedVert_agentVert, hx] at hp₁ hp₂
          ext <;> [exact congrArg Fin.val h; omega]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          refine ⟨(a, locS), ?_, rfl⟩
          simp only [Finset.mem_filter, agentCodePairs, Finset.mem_univ, true_and,
            decide_eq_true_eq, agentBoost_adj_embedVert_agentVert, hx, locS]; omega
      rw [hbij, card_agents_with_pair_eq hd hp₀]
    rw [h1, h2]; omega
  · rw [agentVert_mem_code_iff] at hx
    by_cases hloc2 : loc₀.1 < 2
    · have h1 : (I.code.filter fun v ↦
          let _ := Classical.decRel (agentBoost d I).graph.Adj
          decide ((agentBoost d I).graph.Adj (agentVert d I a₀ loc₀)
            (embedVert d I v))).card = 1 := by
        have hflt : (I.code.filter fun v ↦
            let _ := Classical.decRel (agentBoost d I).graph.Adj
            decide ((agentBoost d I).graph.Adj (agentVert d I a₀ loc₀) (embedVert d I v))) =
            (I.code.filter fun v ↦ codeRank I v = 2 * (a₀.1 / (d - 2)) + loc₀.1) := by
          ext v; simp [hloc2]
        have ha_lt : a₀.1 / (d - 2) < I.code.card / 2 :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm, ← numAgents_def]; exact a₀.2)
        have hk_lt : 2 * (a₀.1 / (d - 2)) + loc₀.1 < I.code.card := by
          have := Nat.div_add_mod I.code.card 2; omega
        rw [hflt, card_filter_code_codeRank_eq I hk_lt]
      have h2 : ((agentCodePairs d I).filter fun p ↦
          let _ := Classical.decRel (agentBoost d I).graph.Adj
          decide ((agentBoost d I).graph.Adj (agentVert d I a₀ loc₀)
            (agentVert d I p.1 p.2))).card = d - 1 := by
        have hbij : ((agentCodePairs d I).filter fun p ↦
            let _ := Classical.decRel (agentBoost d I).graph.Adj
            decide ((agentBoost d I).graph.Adj (agentVert d I a₀ loc₀)
              (agentVert d I p.1 p.2))).card =
            ((Finset.univ : Finset (Fin (agentVertCount d))).filter fun loc ↦
              2 ≤ loc.1 ∧ loc.1 < d + 1).card := by
          refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
            (fun loc hloc ↦ ?_)
          · simp only [Finset.mem_filter, agentCodePairs, Finset.mem_univ, true_and,
              decide_eq_true_eq, agentBoost_adj_agentVert_agentVert] at hp ⊢
            have := (agentLocalAdj_of_lt_succ hx hp.1).mp hp.2.2; omega
          · simp only [Finset.mem_filter, agentCodePairs, Finset.mem_univ, true_and,
              decide_eq_true_eq, agentBoost_adj_agentVert_agentVert] at hp₁ hp₂
            exact Prod.ext (hp₁.2.1.symm.trans hp₂.2.1) h
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hloc
            refine ⟨(a₀, loc), ?_, rfl⟩
            simp only [Finset.mem_filter, agentCodePairs, Finset.mem_univ, true_and,
              decide_eq_true_eq, agentBoost_adj_agentVert_agentVert, hloc.2]
            rw [agentLocalAdj_of_lt_succ hx hloc.2]; omega
        rw [hbij, card_agent_base_filter d (by omega)]
      rw [h1, h2]; omega
    · have h1 : (I.code.filter fun v ↦
          let _ := Classical.decRel (agentBoost d I).graph.Adj
          decide ((agentBoost d I).graph.Adj (agentVert d I a₀ loc₀)
            (embedVert d I v))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro v _; simp [hloc2]
      have h2 : ((agentCodePairs d I).filter fun p ↦
          let _ := Classical.decRel (agentBoost d I).graph.Adj
          decide ((agentBoost d I).graph.Adj (agentVert d I a₀ loc₀)
            (agentVert d I p.1 p.2))).card = d := by
        have hbij : ((agentCodePairs d I).filter fun p ↦
            let _ := Classical.decRel (agentBoost d I).graph.Adj
            decide ((agentBoost d I).graph.Adj (agentVert d I a₀ loc₀)
              (agentVert d I p.1 p.2))).card =
            ((Finset.univ : Finset (Fin (agentVertCount d))).filter fun loc ↦
              loc.1 < d + 1 ∧ loc.1 ≠ loc₀.1).card := by
          refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
            (fun loc hloc ↦ ?_)
          · simp only [Finset.mem_filter, agentCodePairs, Finset.mem_univ, true_and,
              decide_eq_true_eq, agentBoost_adj_agentVert_agentVert] at hp ⊢
            exact ⟨hp.1, Ne.symm ((agentLocalAdj_of_lt_succ hx hp.1).mp hp.2.2).1⟩
          · simp only [Finset.mem_filter, agentCodePairs, Finset.mem_univ, true_and,
              decide_eq_true_eq, agentBoost_adj_agentVert_agentVert] at hp₁ hp₂
            exact Prod.ext (hp₁.2.1.symm.trans hp₂.2.1) h
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hloc
            refine ⟨(a₀, loc), ?_, rfl⟩
            simp only [Finset.mem_filter, agentCodePairs, Finset.mem_univ, true_and,
              decide_eq_true_eq, agentBoost_adj_agentVert_agentVert, hloc.1]
            rw [agentLocalAdj_of_lt_succ hx hloc.1]; omega
        rw [hbij, card_agent_code_ne_filter d hx]
      rw [h1, h2, zero_add]

/-! ### Section 4: Forward and Backward Equivalence of Oriented Identifying Codes -/

private def agentPivot0 (d : ℕ) (I : IdCodeInstance) (a : Fin (numAgents d I)) :
    Fin (agentBoost d I).numVerts := agentVert d I a ⟨0, agentVertCount_pos d⟩
private def agentPivot1 (d : ℕ) (I : IdCodeInstance) (a : Fin (numAgents d I)) (hd : 1 ≤ d) :
    Fin (agentBoost d I).numVerts :=
  agentVert d I a ⟨1, by have := d_add_one_le_agentVertCount d; omega⟩
private noncomputable def agentBaseFinset (d : ℕ) (I : IdCodeInstance) (a : Fin (numAgents d I)) :
    Finset (Fin (agentBoost d I).numVerts) :=
  ((Finset.univ : Finset (Fin (agentVertCount d))).filter fun loc ↦
    2 ≤ loc.1 ∧ loc.1 < d + 1).image (agentVert d I a)
private noncomputable def agentNonCodeFinset (d : ℕ) (I : IdCodeInstance)
    (a : Fin (numAgents d I)) : Finset (Fin (agentBoost d I).numVerts) :=
  ((Finset.univ : Finset (Fin (agentVertCount d))).filter fun loc ↦
    d + 1 ≤ loc.1).image (agentVert d I a)
private noncomputable def agentCandSubsets (d : ℕ) (I : IdCodeInstance) (a : Fin (numAgents d I))
    (hd : 1 ≤ d) : Finset (Finset (Fin (agentBoost d I).numVerts)) :=
  ((insert (agentPivot0 d I a) (agentBaseFinset d I a)).powerset ∪
    (insert (agentPivot1 d I a hd) (agentBaseFinset d I a)).powerset).erase ∅
private lemma agentVert_injective (d : ℕ) (I : IdCodeInstance) (a : Fin (numAgents d I)) :
    Function.Injective (agentVert d I a) := fun _ _ h ↦ ((agentVert_inj d I).mp h).2
private lemma card_agentBaseFinset (d : ℕ) (I : IdCodeInstance) (a : Fin (numAgents d I))
    (hd : 1 ≤ d) : (agentBaseFinset d I a).card = d - 1 := by
  rw [agentBaseFinset, Finset.card_image_of_injective _ (agentVert_injective d I a),
    card_agent_base_filter d hd]
private lemma card_agentNonCodeFinset (d : ℕ) (I : IdCodeInstance) (a : Fin (numAgents d I)) :
    (agentNonCodeFinset d I a).card = 3 * 2 ^ (d - 1) - 1 := by
  rw [agentNonCodeFinset, Finset.card_image_of_injective _ (agentVert_injective d I a),
    card_filter_fin_eq_card_filter_range (agentVertCount d) (fun k ↦ d + 1 ≤ k)]
  have heq : (Finset.range (agentVertCount d)).filter (fun k ↦ d + 1 ≤ k) =
      Finset.Ico (d + 1) (agentVertCount d) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [heq, Nat.card_Ico, agentVertCount_def]; omega
private lemma agentPivot0_notMem_base (d : ℕ) (I : IdCodeInstance) (a : Fin (numAgents d I)) :
    agentPivot0 d I a ∉ agentBaseFinset d I a := by
  intro h; rcases Finset.mem_image.mp h with ⟨loc, hloc, heq⟩
  have h1 := (Finset.mem_filter.mp hloc).2.1
  have h2 := congrArg Fin.val ((agentVert_inj d I).mp heq).2; dsimp at h2; omega
private lemma agentPivot1_notMem_base (d : ℕ) (I : IdCodeInstance) (a : Fin (numAgents d I))
    (hd : 1 ≤ d) : agentPivot1 d I a hd ∉ agentBaseFinset d I a := by
  intro h; rcases Finset.mem_image.mp h with ⟨loc, hloc, heq⟩
  have h1 := (Finset.mem_filter.mp hloc).2.1
  have h2 := congrArg Fin.val ((agentVert_inj d I).mp heq).2; dsimp at h2; omega
private lemma agentPivot0_ne_agentPivot1 (d : ℕ) (I : IdCodeInstance) (a : Fin (numAgents d I))
    (hd : 1 ≤ d) : agentPivot0 d I a ≠ agentPivot1 d I a hd := by
  intro h; have h2 := congrArg Fin.val ((agentVert_inj d I).mp h).2; dsimp at h2; omega
private lemma card_agentCandSubsets (d : ℕ) (I : IdCodeInstance) (a : Fin (numAgents d I))
    (hd : 1 ≤ d) : (agentCandSubsets d I a hd).card = 3 * 2 ^ (d - 1) - 1 := by
  let B := agentBaseFinset d I a
  let S₀ := insert (agentPivot0 d I a) B; let S₁ := insert (agentPivot1 d I a hd) B
  have hS₀_card : S₀.card = d := by
    rw [Finset.card_insert_of_notMem (agentPivot0_notMem_base d I a),
      card_agentBaseFinset d I a hd]; omega
  have hS₁_card : S₁.card = d := by
    rw [Finset.card_insert_of_notMem (agentPivot1_notMem_base d I a hd),
      card_agentBaseFinset d I a hd]; omega
  have hinter_set : S₀ ∩ S₁ = B := by
    ext x; simp only [S₀, S₁, Finset.mem_inter, Finset.mem_insert]
    refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun hx ↦ ⟨Or.inr hx, Or.inr hx⟩⟩
    rcases h0 with rfl | hx0 <;> [exact h1.resolve_left (agentPivot0_ne_agentPivot1 d I a hd);
      exact hx0]
  have hinter_pow : S₀.powerset ∩ S₁.powerset = B.powerset := by
    ext X; simp only [Finset.mem_inter, Finset.mem_powerset, ← Finset.subset_inter_iff, hinter_set]
  have hunion_card : (S₀.powerset ∪ S₁.powerset).card = 3 * 2 ^ (d - 1) := by
    have hcu := Finset.card_union_add_card_inter S₀.powerset S₁.powerset
    rw [hinter_pow, Finset.card_powerset, Finset.card_powerset, Finset.card_powerset,
      hS₀_card, hS₁_card, card_agentBaseFinset d I a hd] at hcu
    have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, Nat.pow_succ, mul_comm]
    omega
  have hempty : (∅ : Finset (Fin (agentBoost d I).numVerts)) ∈ S₀.powerset ∪ S₁.powerset :=
    Finset.mem_union_left _ (Finset.empty_mem_powerset S₀)
  change ((S₀.powerset ∪ S₁.powerset).erase ∅).card = _
  rw [Finset.card_erase_of_mem hempty, hunion_card]

private lemma not_adj_embedVert_agentVert_of_isDigraphIdCode {d : ℕ} {I : IdCodeInstance}
    (hd : 1 ≤ d) {D : Digraph (Fin (agentBoost d I).numVerts)}
    (hDor : D.IsOrientationOf (agentBoost d I).graph)
    (hDid : IsDigraphIdCode D (agentBoost d I).codeSet)
    (u : Fin I.numVerts) (a : Fin (numAgents d I)) (loc : Fin (agentVertCount d)) :
    ¬ D.Adj (embedVert d I u) (agentVert d I a loc) := by
  classical
  let finId : Fin (agentBoost d I).numVerts → Finset (Fin (agentBoost d I).numVerts) :=
    fun x ↦ Finset.univ.filter fun c ↦ c ∈ orientedIdentifier D (agentBoost d I).codeSet x
  have hfinId_mem : ∀ x c, c ∈ finId x ↔ c ∈ orientedIdentifier D (agentBoost d I).codeSet x :=
    fun x c ↦ ⟨fun h ↦ (Finset.mem_filter.mp h).2,
      fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩⟩
  have hfinId_ne : ∀ x, finId x ≠ ∅ := fun x ↦
    let ⟨c, hc⟩ := hDid.1 x; Finset.ne_empty_of_mem ((hfinId_mem x c).mpr hc)
  have hfinId_inj : Function.Injective finId := fun x y hxy ↦ by
    apply hDid.2; ext c; rw [← hfinId_mem, ← hfinId_mem, hxy]
  have hW_sub : (agentNonCodeFinset d I a).image finId ⊆ agentCandSubsets d I a hd := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨locW, hlocW_flt, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlocW_flt
    rw [agentCandSubsets, Finset.mem_erase, Finset.mem_union, Finset.mem_powerset,
      Finset.mem_powerset]
    refine ⟨hfinId_ne _, ?_⟩
    have hmem_piv_or_base : ∀ c ∈ finId (agentVert d I a locW),
        (locW.1 < d + 2 * 2 ^ (d - 1) → c = agentPivot0 d I a ∨ c ∈ agentBaseFinset d I a) ∧
          (¬ locW.1 < d + 2 * 2 ^ (d - 1) →
            c = agentPivot1 d I a hd ∨ c ∈ agentBaseFinset d I a) := by
      intro c hc; rw [hfinId_mem, mem_orientedIdentifier_iff] at hc
      have hcw : c ≠ agentVert d I a locW := fun heq ↦ by
        subst heq; have := (agentVert_mem_codeSet_iff d I a locW).mp hc.2; omega
      have hadjG := hDor.adj_of_adj (hc.1.resolve_right hcw)
      rcases eq_embedVert_or_agentVert d I c with ⟨v, rfl⟩ | ⟨a', locC, rfl⟩
      · rw [agentBoost_adj_agentVert_embedVert] at hadjG; omega
      · have hcodeC : locC.1 < d + 1 := (agentVert_mem_codeSet_iff d I a' locC).mp hc.2
        rw [agentBoost_adj_agentVert_agentVert] at hadjG
        rcases hadjG with ⟨rfl, _, hloc_or⟩
        refine ⟨fun hlt ↦ ?_, fun hnlt ↦ ?_⟩
        · by_cases h0 : locC.1 = 0
          · exact Or.inl (congrArg (agentVert d I a) (Fin.ext h0))
          · have h2 : 2 ≤ locC.1 := by rcases hloc_or with h | h | h | h | h | h <;> omega
            exact Or.inr (Finset.mem_image.mpr
              ⟨locC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hcodeC⟩, rfl⟩)
        · by_cases h1 : locC.1 = 1
          · exact Or.inl (congrArg (agentVert d I a) (Fin.ext h1))
          · have h2 : 2 ≤ locC.1 := by rcases hloc_or with h | h | h | h | h | h <;> omega
            exact Or.inr (Finset.mem_image.mpr
              ⟨locC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hcodeC⟩, rfl⟩)
    by_cases hblock : locW.1 < d + 2 * 2 ^ (d - 1)
    · exact Or.inl fun c hc ↦ Finset.mem_insert.mpr ((hmem_piv_or_base c hc).1 hblock)
    · exact Or.inr fun c hc ↦ Finset.mem_insert.mpr ((hmem_piv_or_base c hc).2 hblock)
  have hW_eq : (agentNonCodeFinset d I a).image finId = agentCandSubsets d I a hd := by
    refine Finset.eq_of_subset_of_card_le hW_sub ?_
    rw [Finset.card_image_of_injective _ hfinId_inj, card_agentNonCodeFinset,
      card_agentCandSubsets d I a hd]
  intro hadjD
  have hadjG := (agentBoost_adj_embedVert_agentVert d I u a loc).mp (hDor.adj_of_adj hadjD)
  rcases hadjG with ⟨hu, hloc2, hrank⟩
  have hnot_rev : ¬ D.Adj (agentVert d I a loc) (embedVert d I u) :=
    hDor.isOriented.not_adj_symm hadjD
  have hp_mem : finId (agentVert d I a loc) ∈ agentCandSubsets d I a hd := by
    rw [agentCandSubsets, Finset.mem_erase, Finset.mem_union, Finset.mem_powerset,
      Finset.mem_powerset]
    refine ⟨hfinId_ne _, ?_⟩
    have hsub : ∀ c ∈ finId (agentVert d I a loc),
        c = agentVert d I a loc ∨ c ∈ agentBaseFinset d I a := by
      intro c hc; rw [hfinId_mem, mem_orientedIdentifier_iff] at hc
      rcases hc.1 with hadj_pc | rfl
      · have hadjG_pc := hDor.adj_of_adj hadj_pc
        rcases eq_embedVert_or_agentVert d I c with ⟨v, rfl⟩ | ⟨a', locC, rfl⟩
        · rw [agentBoost_adj_agentVert_embedVert] at hadjG_pc
          have hvu : v = u := codeRank_injOn I hadjG_pc.1 hu (hadjG_pc.2.2.trans hrank.symm)
          subst hvu; exact (hnot_rev hadj_pc).elim
        · have hcodeC : locC.1 < d + 1 := (agentVert_mem_codeSet_iff d I a' locC).mp hc.2
          rw [agentBoost_adj_agentVert_agentVert] at hadjG_pc
          rcases hadjG_pc with ⟨rfl, hadj_loc⟩
          have h2 : 2 ≤ locC.1 := by
            have := (agentLocalAdj_of_lt_succ (by omega) hcodeC).mp hadj_loc; omega
          exact Or.inr (Finset.mem_image.mpr
            ⟨locC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hcodeC⟩, rfl⟩)
      · exact Or.inl rfl
    by_cases h0 : loc.1 = 0
    · exact Or.inl fun c hc ↦ Finset.mem_insert.mpr
        ((hsub c hc).imp_left fun h ↦ h.trans (congrArg (agentVert d I a) (Fin.ext h0)))
    · have h1 : loc.1 = 1 := by omega
      exact Or.inr fun c hc ↦ Finset.mem_insert.mpr
        ((hsub c hc).imp_left fun h ↦ h.trans (congrArg (agentVert d I a) (Fin.ext h1)))
  rw [← hW_eq, Finset.mem_image] at hp_mem
  rcases hp_mem with ⟨w, hw, hfin_eq⟩
  have hwp : w = agentVert d I a loc := hfinId_inj hfin_eq
  subst hwp
  rcases Finset.mem_image.mp hw with ⟨locW, hlocW, heq⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlocW
  obtain ⟨_, rfl⟩ := (agentVert_inj d I).mp heq; omega

private lemma eq_of_testBit_eq_of_lt_two_pow {k m₁ m₂ : ℕ}
    (hm₁ : m₁ < 2 ^ k) (hm₂ : m₂ < 2 ^ k) (h : ∀ i < k, m₁.testBit i = m₂.testBit i) :
    m₁ = m₂ := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < k
  · exact h i hi
  · have hle : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm₁ hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm₂ hle)]
private lemma exists_testBit_of_pos_of_lt_two_pow {k m : ℕ} (hm0 : 0 < m) (hm : m < 2 ^ k) :
    ∃ i < k, m.testBit i = true := by
  by_contra! h
  have heq : m = 0 := eq_of_testBit_eq_of_lt_two_pow hm (Nat.two_pow_pos k) fun i hi ↦ by
    rw [Bool.eq_false_iff.mpr (h i hi), Nat.zero_testBit]
  omega
private def nonCodeMask (d w : ℕ) : ℕ :=
  if w < d + 2 ^ (d - 1) then w - d
  else if w < d + 2 * 2 ^ (d - 1) then w - (d + 2 ^ (d - 1))
  else w - (d + 2 * 2 ^ (d - 1))
private lemma nonCodeMask_lt_two_pow {d w : ℕ} (hw : w < agentVertCount d) :
    nonCodeMask d w < 2 ^ (d - 1) := by
  have : 0 < 2 ^ (d - 1) := Nat.two_pow_pos (d - 1)
  rw [agentVertCount_def] at hw; unfold nonCodeMask; split_ifs <;> omega
private def agentMaskBit (d w c : ℕ) : Bool :=
  (decide (c = 0) && decide (d + 2 ^ (d - 1) ≤ w) && decide (w < d + 2 * 2 ^ (d - 1))) ||
    (decide (c = 1) && decide (d + 2 * 2 ^ (d - 1) ≤ w)) ||
    (decide (2 ≤ c) && (nonCodeMask d w).testBit (c - 2))
@[simp] private lemma agentMaskBit_zero (d w : ℕ) :
    agentMaskBit d w 0 =
      (decide (d + 2 ^ (d - 1) ≤ w) && decide (w < d + 2 * 2 ^ (d - 1))) := by simp [agentMaskBit]
@[simp] private lemma agentMaskBit_one (d w : ℕ) :
    agentMaskBit d w 1 = decide (d + 2 * 2 ^ (d - 1) ≤ w) := by simp [agentMaskBit]
@[simp] private lemma agentMaskBit_add_two (d w i : ℕ) :
    agentMaskBit d w (2 + i) = (nonCodeMask d w).testBit i := by
  unfold agentMaskBit; have h1 : 2 + i ≠ 1 := by omega
  have h2 : 2 ≤ 2 + i := by omega
  simp [h1, h2]
private lemma agentLocalAdj_of_agentMaskBit {d w c : ℕ} (hd1 : d + 1 ≤ w)
    (hw : w < agentVertCount d) (hc : c < d + 1) (hmask : agentMaskBit d w c = true) :
    agentLocalAdj d w c := by
  rw [agentVertCount_def] at hw
  simp only [agentMaskBit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmask
  refine ⟨by omega, ?_⟩
  rcases hmask with (⟨⟨rfl, h1⟩, h2⟩ | ⟨rfl, h1⟩) | ⟨h2, _⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h1, hw⟩))))
  · exact Or.inr (Or.inl ⟨h2, hc⟩)
private def agentLocalDir (d i j : ℕ) : Prop :=
  if i < d + 1 then if j < d + 1 then j < i else agentMaskBit d j i = false
  else if j < d + 1 then agentMaskBit d i j = true else j < i
private lemma agentLocalDir_iff_not {d i j : ℕ} (hne : i ≠ j) :
    agentLocalDir d i j ↔ ¬ agentLocalDir d j i := by
  unfold agentLocalDir
  by_cases hi : i < d + 1 <;> by_cases hj : j < d + 1 <;> simp [hi, hj] <;> omega
private def boostOrientation (d : ℕ) (I : IdCodeInstance) (D : Digraph (Fin I.numVerts)) :
    Digraph (Fin (agentBoost d I).numVerts) where
  Adj x y :=
    (agentBoost d I).graph.Adj x y ∧
      if hx : x.1 < I.numVerts then
        if hy : y.1 < I.numVerts then D.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ else False
      else
        if _ : y.1 < I.numVerts then True
        else agentLocalDir d ((x.1 - I.numVerts) % agentVertCount d)
          ((y.1 - I.numVerts) % agentVertCount d)
private lemma isOrientationOf_boostOrientation (d : ℕ) (I : IdCodeInstance)
    {D : Digraph (Fin I.numVerts)} (hDor : D.IsOrientationOf I.graph) :
    (boostOrientation d I D).IsOrientationOf (agentBoost d I).graph := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]; refine ⟨?_, ?_⟩
  · ext x y
    simp only [Digraph.inf_adj, Digraph.reverse_adj, boostOrientation, Digraph.bot_adj, iff_false]
    rintro ⟨⟨hadjG, h1⟩, ⟨_, h2⟩⟩
    rcases eq_embedVert_or_agentVert d I x with ⟨u, rfl⟩ | ⟨a₁, loc₁, rfl⟩ <;>
      rcases eq_embedVert_or_agentVert d I y with ⟨v, rfl⟩ | ⟨a₂, loc₂, rfl⟩
    · simp only [val_embedVert, u.2, v.2, ↓reduceDIte] at h1 h2; exact hDor.isOriented h1 h2
    · simp [u.2] at h1
    · simp [v.2] at h2
    · rw [agentBoost_adj_agentVert_agentVert] at hadjG
      simp only [val_agentVert, not_add_lt_self, ↓reduceDIte, add_tsub_cancel_left,
        Nat.mul_add_mod_self_right, agentVert_loc_mod] at h1 h2
      exact (agentLocalDir_iff_not hadjG.2.1).mp h1 h2
  · ext x y
    simp only [Digraph.sup_adj, Digraph.reverse_adj, boostOrientation, SimpleGraph.toDigraph_adj]
    refine ⟨fun h ↦ h.elim And.left fun h' ↦ h'.1.symm, fun hadjG ↦ ?_⟩
    rcases eq_embedVert_or_agentVert d I x with ⟨u, rfl⟩ | ⟨a₁, loc₁, rfl⟩ <;>
      rcases eq_embedVert_or_agentVert d I y with ⟨v, rfl⟩ | ⟨a₂, loc₂, rfl⟩
    · rw [agentBoost_adj_embedVert_embedVert] at hadjG
      simp only [val_embedVert, u.2, v.2, ↓reduceDIte, agentBoost_adj_embedVert_embedVert]
      exact (hDor.adj_or_adj_of_adj hadjG).imp (fun h ↦ ⟨hadjG, h⟩) (fun h ↦ ⟨hadjG.symm, h⟩)
    · exact Or.inr ⟨hadjG.symm, by simp [u.2]⟩
    · exact Or.inl ⟨hadjG, by simp [v.2]⟩
    · have hadj_loc := ((agentBoost_adj_agentVert_agentVert d I a₁ a₂ loc₁ loc₂).mp hadjG).2
      by_cases hdir : agentLocalDir d loc₁.1 loc₂.1
      · exact Or.inl ⟨hadjG, by simp [hdir]⟩
      · have hdir' := (agentLocalDir_iff_not (Ne.symm hadj_loc.1)).mpr hdir
        exact Or.inr ⟨hadjG.symm, by simp [hdir']⟩
@[simp] private lemma boostOrientation_adj_embedVert_embedVert (d : ℕ) (I : IdCodeInstance)
    {D : Digraph (Fin I.numVerts)} (hDor : D.IsOrientationOf I.graph) (u v : Fin I.numVerts) :
    (boostOrientation d I D).Adj (embedVert d I u) (embedVert d I v) ↔ D.Adj u v := by
  simp only [boostOrientation, agentBoost_adj_embedVert_embedVert, val_embedVert, u.2, v.2,
    ↓reduceDIte, and_iff_right_iff_imp]
  exact hDor.adj_of_adj
@[simp] private lemma boostOrientation_not_adj_embedVert_agentVert (d : ℕ) (I : IdCodeInstance)
    (D : Digraph (Fin I.numVerts)) (u : Fin I.numVerts) (a : Fin (numAgents d I))
    (loc : Fin (agentVertCount d)) :
    ¬ (boostOrientation d I D).Adj (embedVert d I u) (agentVert d I a loc) := by
  simp [boostOrientation, u.2]
@[simp] private lemma boostOrientation_adj_agentVert_embedVert (d : ℕ) (I : IdCodeInstance)
    (D : Digraph (Fin I.numVerts)) (a : Fin (numAgents d I)) (loc : Fin (agentVertCount d))
    (u : Fin I.numVerts) :
    (boostOrientation d I D).Adj (agentVert d I a loc) (embedVert d I u) ↔
      u ∈ I.code ∧ loc.1 < 2 ∧ codeRank I u = 2 * (a.1 / (d - 2)) + loc.1 := by
  simp [boostOrientation, u.2]
@[simp] private lemma boostOrientation_adj_agentVert_agentVert (d : ℕ) (I : IdCodeInstance)
    (D : Digraph (Fin I.numVerts)) (a₁ a₂ : Fin (numAgents d I))
    (loc₁ loc₂ : Fin (agentVertCount d)) :
    (boostOrientation d I D).Adj (agentVert d I a₁ loc₁) (agentVert d I a₂ loc₂) ↔
      a₁ = a₂ ∧ agentLocalAdj d loc₁.1 loc₂.1 ∧ agentLocalDir d loc₁.1 loc₂.1 := by
  simp [boostOrientation, and_assoc]
private lemma orientedIdentifier_boostOrientation_embedVert (d : ℕ) (I : IdCodeInstance)
    {D : Digraph (Fin I.numVerts)} (hDor : D.IsOrientationOf I.graph) (u : Fin I.numVerts) :
    orientedIdentifier (boostOrientation d I D) (agentBoost d I).codeSet (embedVert d I u) =
      embedVert d I '' orientedIdentifier D I.codeSet u := by
  ext z; simp only [mem_orientedIdentifier_iff, Set.mem_image]
  rcases eq_embedVert_or_agentVert d I z with ⟨v, rfl⟩ | ⟨a, loc, rfl⟩
  · rw [boostOrientation_adj_embedVert_embedVert d I hDor, embedVert_inj,
      embedVert_mem_codeSet_iff]
    exact ⟨fun h ↦ ⟨v, h, rfl⟩, fun ⟨x, hx, heq⟩ ↦ (embedVert_inj d I).mp heq ▸ hx⟩
  · refine ⟨fun ⟨h, _⟩ ↦ (h.elim
      (boostOrientation_not_adj_embedVert_agentVert d I D u a loc)
      (agentVert_ne_embedVert d I a loc u)).elim,
      fun ⟨x, _, heq⟩ ↦ (embedVert_ne_agentVert d I x a loc heq).elim⟩
private lemma agentVert_mem_orientedIdentifier_nonCode (d : ℕ) (I : IdCodeInstance)
    (D : Digraph (Fin I.numVerts)) (a : Fin (numAgents d I))
    {w : Fin (agentVertCount d)} (c : Fin (agentVertCount d)) (hw : d + 1 ≤ w.1)
    (hc : c.1 < d + 1) :
    agentVert d I a c ∈
        orientedIdentifier (boostOrientation d I D) (agentBoost d I).codeSet
          (agentVert d I a w) ↔
      agentMaskBit d w.1 c.1 = true := by
  have hne : agentVert d I a c ≠ agentVert d I a w := fun h ↦ by
    have := congrArg Fin.val ((agentVert_inj d I).mp h).2; omega
  rw [mem_orientedIdentifier_iff]
  simp only [hne, or_false, boostOrientation_adj_agentVert_agentVert, true_and,
    agentVert_mem_codeSet_iff, hc, and_true, agentLocalDir,
    show ¬ w.1 < d + 1 by omega, ↓reduceIte]
  exact ⟨And.right, fun h ↦ ⟨agentLocalAdj_of_agentMaskBit hw w.2 hc h, h⟩⟩

/-- Degree-boosting equivalence: for every target degree $d \ge 3$ and every instance
`I : IdCodeInstance` with `Even I.code.card`, the boosted instance `agentBoost d I` has an
oriented identifying code if and only if `I` has an oriented identifying code. -/
theorem isOrientedIdCode_agentBoost_iff {d : ℕ} {I : IdCodeInstance}
    (hd : 3 ≤ d) (heven : Even I.code.card) :
    (agentBoost d I).IsOrientedIdCode ↔ I.IsOrientedIdCode := by
  have hd1 : 1 ≤ d := by omega
  constructor
  · rintro ⟨Dstar, hDor, hDid⟩
    let D : Digraph (Fin I.numVerts) :=
      { Adj u v := Dstar.Adj (embedVert d I u) (embedVert d I v) }
    have hD_or : D.IsOrientationOf I.graph := by
      rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]; refine ⟨?_, ?_⟩
      · ext u v; simp only [Digraph.inf_adj, Digraph.reverse_adj, D, Digraph.bot_adj, iff_false]
        exact fun ⟨h1, h2⟩ ↦ hDor.isOriented h1 h2
      · ext u v; simp only [Digraph.sup_adj, Digraph.reverse_adj, D, SimpleGraph.toDigraph_adj]
        rw [← agentBoost_adj_embedVert_embedVert d I u v]
        exact ⟨fun h ↦ h.elim hDor.adj_of_adj fun h' ↦ (hDor.adj_of_adj h').symm,
          hDor.adj_or_adj_of_adj⟩
    have hId_eq : ∀ u : Fin I.numVerts,
        orientedIdentifier Dstar (agentBoost d I).codeSet (embedVert d I u) =
          embedVert d I '' orientedIdentifier D I.codeSet u := fun u ↦ by
      ext z; simp only [mem_orientedIdentifier_iff, Set.mem_image, D]
      rcases eq_embedVert_or_agentVert d I z with ⟨v, rfl⟩ | ⟨a, loc, rfl⟩
      · rw [embedVert_inj, embedVert_mem_codeSet_iff]
        exact ⟨fun h ↦ ⟨v, h, rfl⟩, fun ⟨x, hx, heq⟩ ↦ (embedVert_inj d I).mp heq ▸ hx⟩
      · refine ⟨fun ⟨h, _⟩ ↦ (h.elim
          (not_adj_embedVert_agentVert_of_isDigraphIdCode hd1 hDor hDid u a loc)
          (agentVert_ne_embedVert d I a loc u)).elim,
          fun ⟨x, _, heq⟩ ↦ (embedVert_ne_agentVert d I x a loc heq).elim⟩
    refine ⟨D, hD_or, fun u ↦ ?_, fun u v huv ↦ ?_⟩
    · rcases hDid.1 (embedVert d I u) with ⟨z, hz⟩
      rw [hId_eq u] at hz; rcases hz with ⟨c, hc, _⟩; exact ⟨c, hc⟩
    · apply embedVert_injective d I; apply hDid.2; rw [hId_eq u, hId_eq v, huv]
  · rintro ⟨D, hDor, hDid⟩
    have hDstar_or : (boostOrientation d I D).IsOrientationOf (agentBoost d I).graph :=
      isOrientationOf_boostOrientation d I hDor
    have hex_agent_mem : ∀ (a : Fin (numAgents d I)) (loc : Fin (agentVertCount d)),
        ∃ c : Fin (agentVertCount d),
          agentVert d I a c ∈
            orientedIdentifier (boostOrientation d I D) (agentBoost d I).codeSet
              (agentVert d I a loc) := by
      intro a loc
      by_cases hloc : loc.1 < d + 1
      · exact ⟨loc, self_mem_orientedIdentifier_of_mem (boostOrientation d I D)
          ((agentVert_mem_codeSet_iff d I a loc).mpr hloc)⟩
      · have hw : d + 1 ≤ loc.1 := by omega
        by_cases h0 : loc.1 < d + 2 ^ (d - 1)
        · have hm_pos : 0 < nonCodeMask d loc.1 := by unfold nonCodeMask; simp [h0]; omega
          rcases exists_testBit_of_pos_of_lt_two_pow hm_pos (nonCodeMask_lt_two_pow loc.2)
            with ⟨i, hi, hbit⟩
          have hi_lt : 2 + i < agentVertCount d := by have := d_add_one_le_agentVertCount d; omega
          refine ⟨⟨2 + i, hi_lt⟩, ?_⟩
          rw [agentVert_mem_orientedIdentifier_nonCode d I D a ⟨2 + i, hi_lt⟩ hw (by dsimp; omega)]
          simpa using hbit
        · by_cases h1 : loc.1 < d + 2 * 2 ^ (d - 1)
          · refine ⟨⟨0, agentVertCount_pos d⟩, ?_⟩
            rw [agentVert_mem_orientedIdentifier_nonCode d I D a ⟨0, agentVertCount_pos d⟩ hw
              (by dsimp; omega)]
            simp [show d + 2 ^ (d - 1) ≤ loc.1 by omega, h1]
          · have h1_lt : 1 < agentVertCount d := by have := d_add_one_le_agentVertCount d; omega
            refine ⟨⟨1, h1_lt⟩, ?_⟩
            rw [agentVert_mem_orientedIdentifier_nonCode d I D a ⟨1, h1_lt⟩ hw (by dsimp; omega)]
            simp [show d + 2 * 2 ^ (d - 1) ≤ loc.1 by omega]
    have hagent_only : ∀ (a a' : Fin (numAgents d I)) (loc c : Fin (agentVertCount d)),
        agentVert d I a' c ∈
          orientedIdentifier (boostOrientation d I D) (agentBoost d I).codeSet
            (agentVert d I a loc) → a' = a := by
      intro a a' loc c hmem; rw [mem_orientedIdentifier_iff] at hmem
      rcases hmem.1 with hadj | heq
      · exact ((boostOrientation_adj_agentVert_agentVert d I D a a' loc c).mp hadj).1.symm
      · exact ((agentVert_inj d I).mp heq).1
    refine ⟨boostOrientation d I D, hDstar_or, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · rcases eq_embedVert_or_agentVert d I x with ⟨u, rfl⟩ | ⟨a, loc, rfl⟩
      · rw [orientedIdentifier_boostOrientation_embedVert d I hDor u]; exact (hDid.1 u).image _
      · rcases hex_agent_mem a loc with ⟨c, hc⟩; exact ⟨agentVert d I a c, hc⟩
    · rcases eq_embedVert_or_agentVert d I x with ⟨u, rfl⟩ | ⟨a₁, loc₁, rfl⟩ <;>
        rcases eq_embedVert_or_agentVert d I y with ⟨v, rfl⟩ | ⟨a₂, loc₂, rfl⟩
      · rw [orientedIdentifier_boostOrientation_embedVert d I hDor u,
          orientedIdentifier_boostOrientation_embedVert d I hDor v] at hxy
        exact congrArg (embedVert d I)
          (hDid.2 ((Set.image_injective.mpr (embedVert_injective d I)) hxy))
      · rcases hex_agent_mem a₂ loc₂ with ⟨c, hc⟩
        rw [← hxy, orientedIdentifier_boostOrientation_embedVert d I hDor u] at hc
        rcases hc with ⟨w, _, heq⟩; exact (embedVert_ne_agentVert d I w a₂ c heq).elim
      · rcases hex_agent_mem a₁ loc₁ with ⟨c, hc⟩
        rw [hxy, orientedIdentifier_boostOrientation_embedVert d I hDor v] at hc
        rcases hc with ⟨w, _, heq⟩; exact (embedVert_ne_agentVert d I w a₁ c heq).elim
      · rcases hex_agent_mem a₁ loc₁ with ⟨c₁, hc₁⟩
        have hc₁' := hc₁; rw [hxy] at hc₁'
        have ha : a₁ = a₂ := hagent_only a₂ a₁ loc₂ c₁ hc₁'
        subst ha; congr 1
        have hpivot_iff : ∀ loc : Fin (agentVertCount d),
            loc.1 < 2 ↔ ∃ u : Fin I.numVerts,
              embedVert d I u ∈
                orientedIdentifier (boostOrientation d I D) (agentBoost d I).codeSet
                  (agentVert d I a₁ loc) := by
          intro loc; refine ⟨fun h2 ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
          · have ha_lt : a₁.1 / (d - 2) < I.code.card / 2 :=
              Nat.div_lt_of_lt_mul (by rw [mul_comm, ← numAgents_def]; exact a₁.2)
            have hk_lt : 2 * (a₁.1 / (d - 2)) + loc.1 < I.code.card := by
              rcases heven with ⟨m, hm⟩; omega
            rcases exists_mem_code_codeRank_eq I hk_lt with ⟨u, hu, hrank⟩
            refine ⟨u, ?_⟩
            rw [mem_orientedIdentifier_iff, boostOrientation_adj_agentVert_embedVert,
              embedVert_mem_codeSet_iff, IdCodeInstance.mem_codeSet_iff]
            exact ⟨Or.inl ⟨hu, h2, hrank⟩, hu⟩
          · rw [mem_orientedIdentifier_iff, boostOrientation_adj_agentVert_embedVert] at hu
            exact (hu.1.resolve_right (embedVert_ne_agentVert d I u a₁ loc)).2.1
        by_cases hloc₁2 : loc₁.1 < 2
        · have hloc₂2 : loc₂.1 < 2 :=
            (hpivot_iff loc₂).mpr (by rw [← hxy, ← hpivot_iff]; exact hloc₁2)
          have hself : agentVert d I a₁ loc₁ ∈
              orientedIdentifier (boostOrientation d I D) (agentBoost d I).codeSet
                (agentVert d I a₁ loc₂) := by
            rw [← hxy]
            exact self_mem_orientedIdentifier_of_mem (boostOrientation d I D)
              ((agentVert_mem_codeSet_iff d I a₁ loc₁).mpr (by omega))
          rw [mem_orientedIdentifier_iff] at hself
          rcases hself.1 with hadj | heq
          · rw [boostOrientation_adj_agentVert_agentVert] at hadj
            have := (agentLocalAdj_of_lt_succ (by omega) (by omega)).mp hadj.2.1; omega
          · exact ((agentVert_inj d I).mp heq).2
        · have hloc₂2 : ¬ loc₂.1 < 2 := fun h2 ↦
            hloc₁2 ((hpivot_iff loc₁).mpr (by rw [hxy, ← hpivot_iff]; exact h2))
          have hbase_iff : ∀ loc : Fin (agentVertCount d), ¬ loc.1 < 2 →
              (loc.1 < d + 1 ↔
                agentPivot0 d I a₁ ∈
                  orientedIdentifier (boostOrientation d I D) (agentBoost d I).codeSet
                    (agentVert d I a₁ loc) ∧
                  agentPivot1 d I a₁ hd1 ∈
                    orientedIdentifier (boostOrientation d I D) (agentBoost d I).codeSet
                      (agentVert d I a₁ loc)) := by
            intro loc hn2; refine ⟨fun hlt ↦ ⟨?_, ?_⟩, fun ⟨hp0, hp1⟩ ↦ ?_⟩
            · rw [mem_orientedIdentifier_iff, agentPivot0,
                boostOrientation_adj_agentVert_agentVert, agentVert_mem_codeSet_iff]
              refine ⟨Or.inl ⟨rfl, (agentLocalAdj_of_lt_succ hlt (by dsimp; omega)).mpr
                ⟨by dsimp; omega, Or.inl (by omega)⟩, ?_⟩, by dsimp; omega⟩
              unfold agentLocalDir; dsimp; split_ifs; omega
            · rw [mem_orientedIdentifier_iff, agentPivot1,
                boostOrientation_adj_agentVert_agentVert, agentVert_mem_codeSet_iff]
              refine ⟨Or.inl ⟨rfl, (agentLocalAdj_of_lt_succ hlt (by dsimp; omega)).mpr
                ⟨by dsimp; omega, Or.inl (by omega)⟩, ?_⟩, by dsimp; omega⟩
              unfold agentLocalDir; dsimp; split_ifs <;> omega
            · by_contra hlt; have hge : d + 1 ≤ loc.1 := by omega
              have hm0 : agentMaskBit d loc.1 0 = true :=
                (agentVert_mem_orientedIdentifier_nonCode d I D a₁
                  ⟨0, agentVertCount_pos d⟩ hge (by dsimp; omega)).mp hp0
              have hm1 : agentMaskBit d loc.1 1 = true :=
                (agentVert_mem_orientedIdentifier_nonCode d I D a₁
                  ⟨1, by have := d_add_one_le_agentVertCount d; omega⟩ hge (by dsimp; omega)).mp hp1
              rw [agentMaskBit_zero, Bool.and_eq_true, decide_eq_true_eq,
                decide_eq_true_eq] at hm0
              rw [agentMaskBit_one, decide_eq_true_eq] at hm1; omega
          by_cases hloc₁C : loc₁.1 < d + 1
          · have hloc₂C : loc₂.1 < d + 1 := by
              rw [hbase_iff loc₂ hloc₂2, ← hxy, ← hbase_iff loc₁ hloc₁2]; exact hloc₁C
            by_contra hne
            have hadj : (agentBoost d I).graph.Adj (agentVert d I a₁ loc₁)
                (agentVert d I a₁ loc₂) := by
              rw [agentBoost_adj_agentVert_agentVert, agentLocalAdj_of_lt_succ hloc₁C hloc₂C]
              exact ⟨rfl, Fin.val_ne_of_ne hne, Or.inl (by omega)⟩
            exact orientedIdentifier_ne_of_adj_of_isOrientationOf hDstar_or
              ((agentVert_mem_codeSet_iff d I a₁ loc₁).mpr hloc₁C)
              ((agentVert_mem_codeSet_iff d I a₁ loc₂).mpr hloc₂C) hadj hxy
          · have hloc₂C : ¬ loc₂.1 < d + 1 := fun hC ↦
              hloc₁C ((hbase_iff loc₁ hloc₁2).mpr (by rw [hxy, ← hbase_iff loc₂ hloc₂2]; exact hC))
            have hw₁ : d + 1 ≤ loc₁.1 := by omega
            have hw₂ : d + 1 ≤ loc₂.1 := by omega
            have hmask_eq : ∀ c < d + 1,
                agentMaskBit d loc₁.1 c = agentMaskBit d loc₂.1 c := fun c hc ↦ by
              have hlt : c < agentVertCount d :=
                lt_of_lt_of_le hc (d_add_one_le_agentVertCount d)
              rw [Bool.eq_iff_iff,
                ← agentVert_mem_orientedIdentifier_nonCode d I D a₁ ⟨c, hlt⟩ hw₁ hc,
                ← agentVert_mem_orientedIdentifier_nonCode d I D a₁ ⟨c, hlt⟩ hw₂ hc, hxy]
            have hm0 : (d + 2 ^ (d - 1) ≤ loc₁.1 ∧ loc₁.1 < d + 2 * 2 ^ (d - 1)) ↔
                (d + 2 ^ (d - 1) ≤ loc₂.1 ∧ loc₂.1 < d + 2 * 2 ^ (d - 1)) := by
              have h0 := congrArg (· = true) (hmask_eq 0 (by omega))
              simpa [agentMaskBit_zero] using h0
            have hm1 : d + 2 * 2 ^ (d - 1) ≤ loc₁.1 ↔ d + 2 * 2 ^ (d - 1) ≤ loc₂.1 := by
              have h1 := congrArg (· = true) (hmask_eq 1 (by omega))
              simpa [agentMaskBit_one] using h1
            have hnm : nonCodeMask d loc₁.1 = nonCodeMask d loc₂.1 := by
              refine eq_of_testBit_eq_of_lt_two_pow (nonCodeMask_lt_two_pow loc₁.2)
                (nonCodeMask_lt_two_pow loc₂.2) fun i hi ↦ ?_
              have hmi := hmask_eq (2 + i) (by omega)
              simpa [agentMaskBit_add_two] using hmi
            ext; unfold nonCodeMask at hnm; split_ifs at hnm <;> omega

/-! ### Section 5: Polynomial-Time Computability of `agentBoost` -/

section PolyTimeAgentBoost

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
end LocalCombinators

private lemma codeCard_eq_filter_length (I : IdCodeInstance) :
    I.code.card = ((List.range I.numVerts).filter (fun u ↦ instanceCodeBit I u)).length := by
  have hmap : List.range I.numVerts = (List.finRange I.numVerts).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  have hflt : ((List.range I.numVerts).filter fun u ↦ instanceCodeBit I u) =
      ((List.finRange I.numVerts).filter fun u : Fin I.numVerts ↦ decide (u ∈ I.code)).map
        Fin.val := by
    rw [hmap, List.filter_map]; congr 1
    refine List.filter_congr fun u _ ↦ ?_
    dsimp only [Function.comp_apply]; exact instanceCodeBit_eq_decide I u.2
  rw [hflt, List.length_map]
  have hnodup : ((List.finRange I.numVerts).filter fun u : Fin I.numVerts ↦
      decide (u ∈ I.code)).Nodup := (List.nodup_finRange I.numVerts).filter _
  rw [← List.toFinset_card_of_nodup hnodup]; congr 1; ext u; simp
private lemma computableInPolyTime_codeCard :
    ComputableInPolyTime encodeIdCodeInstance unaryUnit (fun I ↦ I.code.card) :=
  (computableInPolyTime_numVerts.count_lt computableInPolyTime_codeBit).of_eq fun I ↦
    (codeCard_eq_filter_length I).symm
private lemma computableInPolyTime_agentBoostNumVerts (d : ℕ) :
    ComputableInPolyTime encodeIdCodeInstance unaryUnit (agentBoostNumVerts d) :=
  padd computableInPolyTime_numVerts
    (pmul (pmul (pdiv computableInPolyTime_codeCard (pconst 2)) (pconst (d - 2)))
      (pconst (agentVertCount d)))
private lemma computableInPolyTime_codeRankNat :
    ComputableInPolyTime (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit
      (fun p ↦ codeRankNat p.1 p.2) := by
  let enc1 := encodeProdList encodeIdCodeInstance unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.numVerts) :=
    pfst.comp computableInPolyTime_numVerts
  have hcode : ComputableInPolyTime enc2 encodeBool (fun q ↦ instanceCodeBit q.1.1 q.2) :=
    ((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_codeBit
  exact hn.count_lt (hcode.and (plt psnd (pfst.comp psnd)))
private lemma computableInPolyTime_boostCodeBit (d : ℕ) :
    ComputableInPolyTime (encodeProdList encodeIdCodeInstance unaryUnit) encodeBool
      (fun p ↦ boostCodeBit d p.1 p.2) := by
  have hn : ComputableInPolyTime (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit
      (fun p ↦ p.1.numVerts) := pfst.comp computableInPolyTime_numVerts
  exact ComputableInPolyTime.ite (plt psnd hn) computableInPolyTime_codeBit
    (plt (pmod (psub psnd hn) (pconst (agentVertCount d))) (pconst (d + 1)))
private lemma computableInPolyTime_agentLocalAdjBool (d : ℕ) :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ agentLocalAdjBool d p.1 p.2) := by
  have hi := pfst (ea := unaryUnit) (eb := unaryUnit)
  have hj := psnd (ea := unaryUnit) (eb := unaryUnit)
  have hne : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ decide (p.1 ≠ p.2)) :=
    (peq hi hj).not.of_eq fun ⟨i, j⟩ ↦ by by_cases h : i = j <;> simp [h]
  have hb1 := (ple (pconst 2) hi).and (plt hi (pconst (d + 1)))
  have hb2 := (ple (pconst 2) hj).and (plt hj (pconst (d + 1)))
  have hw1a := ((peq hi (pconst 0)).and (ple (pconst (d + 2 ^ (d - 1))) hj)).and
    (plt hj (pconst (d + 2 * 2 ^ (d - 1))))
  have hw1b := ((peq hj (pconst 0)).and (ple (pconst (d + 2 ^ (d - 1))) hi)).and
    (plt hi (pconst (d + 2 * 2 ^ (d - 1))))
  have hw2a := ((peq hi (pconst 1)).and (ple (pconst (d + 2 * 2 ^ (d - 1))) hj)).and
    (plt hj (pconst (d + 3 * 2 ^ (d - 1))))
  have hw2b := ((peq hj (pconst 1)).and (ple (pconst (d + 2 * 2 ^ (d - 1))) hi)).and
    (plt hi (pconst (d + 3 * 2 ^ (d - 1))))
  exact hne.and (((((hb1.or hb2).or hw1a).or hw1b).or hw2a).or hw2b)
private lemma computableInPolyTime_boostCrossAdjBool (d : ℕ) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit)
      encodeBool (fun q ↦ boostCrossAdjBool d q.1.1 q.1.2 q.2) := by
  have hIu := pfst (ea := encodeProdList encodeIdCodeInstance unaryUnit) (eb := unaryUnit)
  have hoff := psnd (ea := encodeProdList encodeIdCodeInstance unaryUnit) (eb := unaryUnit)
  have ha := pdiv hoff (pconst (agentVertCount d))
  have hloc := pmod hoff (pconst (agentVertCount d))
  have hcode := hIu.comp computableInPolyTime_codeBit
  have hrank := hIu.comp computableInPolyTime_codeRankNat
  have hrhs := padd (pmul (pconst 2) (pdiv ha (pconst (d - 2)))) hloc
  exact (hcode.and (plt hloc (pconst 2))).and (peq hrank hrhs)
private lemma computableInPolyTime_boostAdjBit (d : ℕ) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit)
      encodeBool (fun q ↦ boostAdjBit d q.1.1 q.1.2 q.2) := by
  let enc2 := encodeProdList (encodeProdList encodeIdCodeInstance unaryUnit) unaryUnit
  have hI : ComputableInPolyTime enc2 encodeIdCodeInstance (fun q ↦ q.1.1) := pfst.comp pfst
  have hu : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hv : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.2) := psnd
  have hn : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.numVerts) :=
    hI.comp computableInPolyTime_numVerts
  have hoffU := psub hu hn; have hoffV := psub hv hn
  have hcrossUV := ((hI.prodMk hu).prodMk hoffV).comp (computableInPolyTime_boostCrossAdjBool d)
  have hcrossVU := ((hI.prodMk hv).prodMk hoffU).comp (computableInPolyTime_boostCrossAdjBool d)
  have hsameA := peq (pdiv hoffU (pconst (agentVertCount d)))
    (pdiv hoffV (pconst (agentVertCount d)))
  have hlocAdj := ((pmod hoffU (pconst (agentVertCount d))).prodMk
    (pmod hoffV (pconst (agentVertCount d)))).comp (computableInPolyTime_agentLocalAdjBool d)
  exact ComputableInPolyTime.ite (plt hu hn)
    (ComputableInPolyTime.ite (plt hv hn) computableInPolyTime_adjBit hcrossUV)
    (ComputableInPolyTime.ite (plt hv hn) hcrossVU (hsameA.and hlocAdj))

/-- For every fixed target degree `d : ℕ`, the agent-boost supergraph transformation
`agentBoost d : IdCodeInstance → IdCodeInstance` is computable in polynomial time. -/
theorem computableInPolyTime_agentBoost (d : ℕ) :
    ComputableInPolyTime encodeIdCodeInstance encodeIdCodeInstance (agentBoost d) := by
  classical
  let enc1 := encodeProdList encodeIdCodeInstance unaryUnit
  have hN := computableInPolyTime_agentBoostNumVerts d
  have hrow : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ (List.range (agentBoostNumVerts d p.1)).map
        (fun v ↦ boostAdjBit d p.1 p.2 v)) :=
    (pfst.comp hN).build_bool_list (computableInPolyTime_boostAdjBit d)
  have hmat : ComputableInPolyTime encodeIdCodeInstance (id : List Bool → List Bool)
      (fun I ↦ (List.range (agentBoostNumVerts d I)).flatMap fun u ↦
        (List.range (agentBoostNumVerts d I)).map fun v ↦ boostAdjBit d I u v) :=
    hN.build_flatMap_bool hrow
  have hcode : ComputableInPolyTime encodeIdCodeInstance (id : List Bool → List Bool)
      (fun I ↦ (List.range (agentBoostNumVerts d I)).map fun u ↦ boostCodeBit d I u) :=
    hN.build_bool_list (computableInPolyTime_boostCodeBit d)
  rcases computableInPolyTime_iff.mp (hmat.prodMk hcode) with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun I ↦ ?_ }⟩
  have hout := M.outputsFun I
  have hmap : List.range (agentBoost d I).numVerts =
      (List.finRange (agentBoost d I).numVerts).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  have heq : encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
      ((List.range (agentBoostNumVerts d I)).flatMap (fun u ↦
        (List.range (agentBoostNumVerts d I)).map (fun v ↦ boostAdjBit d I u v)),
       (List.range (agentBoostNumVerts d I)).map (fun u ↦ boostCodeBit d I u)) =
      encodeIdCodeInstance (agentBoost d I) := by
    rw [encodeIdCodeInstance_apply, encodeProdList_apply]; dsimp only [id_eq]; congr 2
    · rw [SimpleGraph.encodeFinGraph_def]
      change (List.range (agentBoost d I).numVerts).flatMap (fun u ↦
        (List.range (agentBoost d I).numVerts).map (fun v ↦ boostAdjBit d I u v)) = _
      rw [hmap, List.flatMap_map]
      refine List.flatMap_congr fun u _ ↦ ?_
      rw [List.map_map]; refine List.map_congr_left fun v _ ↦ ?_
      dsimp only [Function.comp_apply]; rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact (agentBoost_adj_iff d I u v).symm
    · change (List.range (agentBoost d I).numVerts).map (fun u ↦ boostCodeBit d I u) = _
      rw [hmap, List.map_map]; refine List.map_congr_left fun u _ ↦ ?_
      dsimp only [Function.comp_apply]; rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact (mem_agentBoost_code_iff d I u).symm
  rwa [heq] at hout

end PolyTimeAgentBoost

end Papers.arxiv_2608_26593
