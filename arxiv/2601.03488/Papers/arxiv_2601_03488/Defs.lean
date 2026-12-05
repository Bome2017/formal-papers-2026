module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, "Exact Dominion of the
   Prism Graph: Enumeration by Congruence Class via Cyclic Words", arXiv:2601.03488,
   https://arxiv.org/abs/2601.03488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Prism Graphs, Dominion, and Cyclic Word Encoding

Foundational definitions, word-encoding equivalences, local domination characterization, and
elementary forcing lemmas for Julian Allagan, *"Exact Dominion of the Prism Graph: Enumeration
by Congruence Class via Cyclic Words"* (`arXiv:2601.03488`).

## Main declarations

- **Graphs and dominion**: `prismGraph`, `ladderGraph`, `instDecidableRelPrismGraphAdj`,
  `instDecidableRelLadderGraphAdj`, `connected_prismGraph`, `connected_ladderGraph`,
  `card_prismGraph_verts`, `prismGraph_degree_eq_three`, `card_prismGraph_edgeFinset`,
  `dominion`, `one_le_dominion`, `Iso.dominion_eq`.
- **Alphabet and cyclic shifts**: `ColLetter` (`C`, `A`, `B`, `D`), `ColLetter.topBit`,
  `ColLetter.botBit`, `ColLetter.weight`, `ColLetter.rowSwap`, `ColLetter.ofBits`,
  `ColLetter.ext_bits`, `ColLetter.weight_eq`, `colSucc`, `colPred`, `colAddNat`,
  `colAddNatEquiv`, `cycleGraph_adj_iff_colSucc_or_colPred`.
- **Word encoding and domination**: `wordShift`, `wordWeight`, `wordRowSwap`,
  `wordFinsetEquiv`, `card_wordFinsetEquiv`, `IsDomWord`, `isDomWord_iff_isDominatingSet`,
  `IsMinDomWord`, `minDomWordEquivMinDomSet`, `dominion_prismGraph_eq_card_isMinDomWord`.
- **Forcing rules**: `cc_forces_D_of_isDomWord`, `c_forces_bits_of_isDomWord`,
  `c_forces_comp_of_isDomWord`.

## Source correspondence

- `prismGraph`, `ladderGraph`, `dominion`: Section 2.
- `ColLetter`, `wordWeight`, `wordFinsetEquiv`: Section 2.
- `isDomWord_iff_isDominatingSet`: Lemma `\label{lem:local-dom}`.
- `cc_forces_D_of_isDomWord`: Lemma `\label{lem:CC-forces-D}`.
- `c_forces_bits_of_isDomWord`, `c_forces_comp_of_isDomWord`: Lemma `\label{lem:C-forces}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_03488

open SimpleGraph

/-! ### 1. Prism and Ladder Graphs, and Dominion -/

section Graphs

/-- The prism (circular ladder) graph $G_n = C_n \square P_2$ on vertex set
`Fin n × Fin 2`, where `0` is the top cycle and `1` is the bottom cycle. -/
def prismGraph (n : ℕ) : SimpleGraph (Fin n × Fin 2) :=
  SimpleGraph.cycleGraph n □ SimpleGraph.pathGraph 2

lemma prismGraph_def (n : ℕ) :
    prismGraph n = SimpleGraph.cycleGraph n □ SimpleGraph.pathGraph 2 := rfl

instance instDecidableRelPrismGraphAdj (n : ℕ) : DecidableRel (prismGraph n).Adj := by
  intro x y
  rw [prismGraph_def, boxProd_adj]
  infer_instance

@[simp]
lemma prismGraph_adj {n : ℕ} (x y : Fin n × Fin 2) :
    (prismGraph n).Adj x y ↔
      ((cycleGraph n).Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2) := by
  simp only [prismGraph, boxProd_adj, pathGraph_two_eq_top, top_adj, and_comm]

/-- The ladder graph $L_m = P_m \square P_2$ on vertex set `Fin m × Fin 2`. -/
def ladderGraph (m : ℕ) : SimpleGraph (Fin m × Fin 2) :=
  SimpleGraph.pathGraph m □ SimpleGraph.pathGraph 2

lemma ladderGraph_def (m : ℕ) :
    ladderGraph m = SimpleGraph.pathGraph m □ SimpleGraph.pathGraph 2 := rfl

instance instDecidableRelLadderGraphAdj (m : ℕ) : DecidableRel (ladderGraph m).Adj := by
  intro x y
  rw [ladderGraph_def, boxProd_adj]
  infer_instance

@[simp]
lemma ladderGraph_adj {m : ℕ} (x y : Fin m × Fin 2) :
    (ladderGraph m).Adj x y ↔
      ((pathGraph m).Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2) := by
  simp only [ladderGraph, boxProd_adj, pathGraph_two_eq_top, top_adj, and_comm]

/-- The prism graph $G_n$ is connected whenever $n \ge 1$. -/
theorem connected_prismGraph {n : ℕ} (hn : 1 ≤ n) : (prismGraph n).Connected := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [prismGraph_def, connected_boxProd]
  exact ⟨connected_cycleGraph_add_one, connected_pathGraph.mpr (by decide)⟩

/-- The ladder graph $L_m$ is connected whenever $m \ge 1$. -/
theorem connected_ladderGraph {m : ℕ} (hm : 1 ≤ m) : (ladderGraph m).Connected := by
  rw [ladderGraph_def, connected_boxProd]
  exact ⟨connected_pathGraph.mpr (by omega), connected_pathGraph.mpr (by decide)⟩

/-- The prism graph $G_n$ has $2n$ vertices. -/
theorem card_prismGraph_verts (n : ℕ) : Fintype.card (Fin n × Fin 2) = 2 * n := by
  simp [mul_comm]

/-- Every vertex of the prism graph $G_n$ has degree `3` for $n \ge 3$. -/
theorem prismGraph_degree_eq_three {n : ℕ} (hn : 3 ≤ n) (v : Fin n × Fin 2) :
    (prismGraph n).degree v = 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hcyc : (cycleGraph (k + 3)).degree v.1 = 2 := cycleGraph_degree_three_le
  have hpath_all : ∀ j : Fin 2, (pathGraph 2).degree j = 1 := by decide
  have hdeg := degree_boxProd (G := cycleGraph (k + 3)) (H := pathGraph 2) v
  rw [hcyc, hpath_all v.2] at hdeg
  have hnf : (prismGraph (k + 3)).neighborFinset v =
      (cycleGraph (k + 3) □ pathGraph 2).neighborFinset v := by
    ext w
    rw [mem_neighborFinset, mem_neighborFinset, prismGraph_def]
  rw [SimpleGraph.degree, hnf, ← SimpleGraph.degree, hdeg]

/-- The prism graph $G_n$ has $3n$ edges for $n \ge 3$. -/
theorem card_prismGraph_edgeFinset {n : ℕ} (hn : 3 ≤ n) :
    (prismGraph n).edgeFinset.card = 3 * n := by
  have hsum := (prismGraph n).sum_degrees_eq_twice_card_edges
  have h3 : ∑ v : Fin n × Fin 2, (prismGraph n).degree v = 6 * n := by
    rw [Finset.sum_congr rfl fun v _ ↦ prismGraph_degree_eq_three hn v, Finset.sum_const,
      Finset.card_univ, card_prismGraph_verts, smul_eq_mul]
    omega
  omega

/-- The **dominion** $\zeta(G)$ of a finite graph `G`: the number of minimum dominating sets. -/
noncomputable def dominion {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  G.dominationCount G.dominationNumber

lemma dominion_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    dominion G = G.dominationCount G.dominationNumber := rfl

/-- Every finite graph admits at least one minimum dominating set. -/
theorem one_le_dominion {V : Type*} [Fintype V] (G : SimpleGraph V) : 1 ≤ dominion G := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  rw [dominion_def, SimpleGraph.dominationCount_def]
  exact Finset.card_pos.mpr ⟨S, (G.mem_dominatingSetsOfCard _ S).mpr ⟨hS, hcard⟩⟩

/-- Graph isomorphism preserves the dominion. -/
lemma Iso.dominion_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    dominion G = dominion H := by
  rw [dominion_def, dominion_def, e.dominationNumber_eq, e.dominationCount_eq]

end Graphs

/-! ### 2. Four-Letter Column Alphabet -/

/-- Column configurations of $C_n \square P_2$: `C` (`00`), `A` (`10`), `B` (`01`), `D` (`11`). -/
inductive ColLetter : Type
  | C
  | A
  | B
  | D
  deriving DecidableEq, Repr

namespace ColLetter

instance instFintypeColLetter : Fintype ColLetter where
  elems := ⟨[C, A, B, D], by decide⟩
  complete x := by cases x <;> decide

/-- The top bit $x_t$ of a column letter (`true` iff the top vertex is selected). -/
def topBit : ColLetter → Bool
  | .C => false
  | .A => true
  | .B => false
  | .D => true

/-- The bottom bit $x_b$ of a column letter (`true` iff the bottom vertex is selected). -/
def botBit : ColLetter → Bool
  | .C => false
  | .A => false
  | .B => true
  | .D => true

/-- The weight of a column letter (number of selected vertices in the column). -/
def weight : ColLetter → ℕ
  | .C => 0
  | .A => 1
  | .B => 1
  | .D => 2

/-- Swapping the top and bottom rows (`A ↔ B`, fixing `C` and `D`). -/
def rowSwap : ColLetter → ColLetter
  | .C => .C
  | .A => .B
  | .B => .A
  | .D => .D

/-- Reconstruct a column letter from its top and bottom bits. -/
def ofBits (t b : Bool) : ColLetter :=
  match t, b with
  | false, false => .C
  | true, false => .A
  | false, true => .B
  | true, true => .D

@[simp] lemma topBit_C : C.topBit = false := rfl
@[simp] lemma topBit_A : A.topBit = true := rfl
@[simp] lemma topBit_B : B.topBit = false := rfl
@[simp] lemma topBit_D : D.topBit = true := rfl

@[simp] lemma botBit_C : C.botBit = false := rfl
@[simp] lemma botBit_A : A.botBit = false := rfl
@[simp] lemma botBit_B : B.botBit = true := rfl
@[simp] lemma botBit_D : D.botBit = true := rfl

@[simp] lemma weight_C : C.weight = 0 := rfl
@[simp] lemma weight_A : A.weight = 1 := rfl
@[simp] lemma weight_B : B.weight = 1 := rfl
@[simp] lemma weight_D : D.weight = 2 := rfl

@[simp] lemma rowSwap_C : C.rowSwap = C := rfl
@[simp] lemma rowSwap_A : A.rowSwap = B := rfl
@[simp] lemma rowSwap_B : B.rowSwap = A := rfl
@[simp] lemma rowSwap_D : D.rowSwap = D := rfl

@[simp] lemma ofBits_false_false : ofBits false false = C := rfl
@[simp] lemma ofBits_true_false : ofBits true false = A := rfl
@[simp] lemma ofBits_false_true : ofBits false true = B := rfl
@[simp] lemma ofBits_true_true : ofBits true true = D := rfl

@[simp]
lemma topBit_ofBits (t b : Bool) : (ofBits t b).topBit = t := by
  cases t <;> cases b <;> rfl

@[simp]
lemma botBit_ofBits (t b : Bool) : (ofBits t b).botBit = b := by
  cases t <;> cases b <;> rfl

@[simp]
lemma ofBits_topBit_botBit (x : ColLetter) : ofBits x.topBit x.botBit = x := by
  cases x <;> rfl

/-- A column letter is uniquely determined by its top and bottom bits. -/
theorem ext_bits {x y : ColLetter} (ht : x.topBit = y.topBit) (hb : x.botBit = y.botBit) :
    x = y := by
  cases x <;> cases y <;> simp_all

lemma eq_iff_bits (x y : ColLetter) : x = y ↔ x.topBit = y.topBit ∧ x.botBit = y.botBit :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun h ↦ ext_bits h.1 h.2⟩

/-- The weight of a column letter equals the sum of its top and bottom bits. -/
lemma weight_eq (x : ColLetter) : x.weight = x.topBit.toNat + x.botBit.toNat := by
  cases x <;> rfl

@[simp]
lemma rowSwap_rowSwap (x : ColLetter) : x.rowSwap.rowSwap = x := by
  cases x <;> rfl

lemma rowSwap_involutive : Function.Involutive rowSwap := rowSwap_rowSwap

lemma rowSwap_injective : Function.Injective rowSwap := rowSwap_involutive.injective

@[simp]
lemma topBit_rowSwap (x : ColLetter) : x.rowSwap.topBit = x.botBit := by
  cases x <;> rfl

@[simp]
lemma botBit_rowSwap (x : ColLetter) : x.rowSwap.botBit = x.topBit := by
  cases x <;> rfl

@[simp]
lemma weight_rowSwap (x : ColLetter) : x.rowSwap.weight = x.weight := by
  cases x <;> rfl

lemma weight_le_two (x : ColLetter) : x.weight ≤ 2 := by
  cases x <;> decide

lemma eq_C_iff (x : ColLetter) : x = C ↔ x.topBit = false ∧ x.botBit = false := by
  cases x <;> decide

lemma eq_A_iff (x : ColLetter) : x = A ↔ x.topBit = true ∧ x.botBit = false := by
  cases x <;> decide

lemma eq_B_iff (x : ColLetter) : x = B ↔ x.topBit = false ∧ x.botBit = true := by
  cases x <;> decide

lemma eq_D_iff (x : ColLetter) : x = D ↔ x.topBit = true ∧ x.botBit = true := by
  cases x <;> decide

lemma weight_eq_zero_iff (x : ColLetter) : x.weight = 0 ↔ x = C := by
  cases x <;> decide

lemma weight_eq_one_iff (x : ColLetter) : x.weight = 1 ↔ x = A ∨ x = B := by
  cases x <;> decide

lemma weight_eq_two_iff (x : ColLetter) : x.weight = 2 ↔ x = D := by
  cases x <;> decide

lemma card_univ_eq_four : Fintype.card ColLetter = 4 := rfl

end ColLetter

/-! ### 3. Cyclic Column Shifts -/

section CyclicShifts

/-- Cyclic successor of an index in `Fin n` without requiring `[NeZero n]`. -/
def colSucc {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩

/-- Cyclic predecessor of an index in `Fin n` without requiring `[NeZero n]`. -/
def colPred {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ i.pos⟩

/-- Cyclic shift of `i : Fin n` by `k : ℕ` steps without requiring `[NeZero n]`. -/
def colAddNat {n : ℕ} (i : Fin n) (k : ℕ) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ i.pos⟩

lemma colSucc_def {n : ℕ} (i : Fin n) :
    colSucc i = ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ := rfl

lemma colPred_def {n : ℕ} (i : Fin n) :
    colPred i = ⟨(i.val + n - 1) % n, Nat.mod_lt _ i.pos⟩ := rfl

lemma colAddNat_def {n : ℕ} (i : Fin n) (k : ℕ) :
    colAddNat i k = ⟨(i.val + k) % n, Nat.mod_lt _ i.pos⟩ := rfl

lemma val_colSucc {n : ℕ} (i : Fin n) : (colSucc i).val = (i.val + 1) % n := rfl

lemma val_colPred {n : ℕ} (i : Fin n) : (colPred i).val = (i.val + n - 1) % n := rfl

lemma val_colAddNat {n : ℕ} (i : Fin n) (k : ℕ) : (colAddNat i k).val = (i.val + k) % n := rfl

lemma colSucc_eq_add_one {n : ℕ} [NeZero n] (i : Fin n) : colSucc i = i + 1 := by
  ext
  rw [val_colSucc, Fin.val_add, Fin.val_one']
  simp [Nat.add_mod]

lemma colPred_eq_sub_one {n : ℕ} [NeZero n] (i : Fin n) : colPred i = i - 1 := by
  ext
  rw [val_colPred, Fin.val_sub]
  have hi := i.isLt
  rcases n with _ | _ | k
  · exact i.elim0
  · simp [Fin.eq_zero i]
  · have h1 : ((1 : Fin (k + 2)) : ℕ) = 1 := Fin.val_one' (k + 2)
    rw [h1]
    congr 1
    omega

lemma colAddNat_eq_add {n : ℕ} [NeZero n] (i : Fin n) (k : ℕ) :
    colAddNat i k = i + Fin.ofNat n k := by
  ext
  simp [val_colAddNat, Fin.val_add, Nat.add_mod]

@[simp]
lemma colSucc_colPred {n : ℕ} (i : Fin n) : colSucc (colPred i) = i := by
  ext
  rw [val_colSucc, val_colPred, Nat.mod_add_mod]
  have hp := i.pos
  rw [show i.val + n - 1 + 1 = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

@[simp]
lemma colPred_colSucc {n : ℕ} (i : Fin n) : colPred (colSucc i) = i := by
  ext
  rw [val_colPred, val_colSucc]
  have hp := i.pos
  rw [show (i.val + 1) % n + n - 1 = (i.val + 1) % n + (n - 1) by omega, Nat.mod_add_mod,
    show i.val + 1 + (n - 1) = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma colSucc_injective {n : ℕ} : Function.Injective (@colSucc n) :=
  Function.LeftInverse.injective colPred_colSucc

lemma colPred_injective {n : ℕ} : Function.Injective (@colPred n) :=
  Function.LeftInverse.injective colSucc_colPred

lemma colSucc_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : colSucc i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_colSucc] at hv
  rcases lt_or_ge (i.val + 1) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hi := i.isLt
    have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self] at hv
    omega

lemma colPred_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : colPred i ≠ i := by
  intro h
  have := congrArg colSucc h
  rw [colSucc_colPred] at this
  exact colSucc_ne_self hn i this.symm

lemma colSucc_ne_colPred {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : colSucc i ≠ colPred i := by
  intro h
  have h2 := congrArg (fun x ↦ Fin.val (colSucc x)) h
  rw [colSucc_colPred, val_colSucc, val_colSucc, Nat.mod_add_mod] at h2
  have hi := i.isLt
  rcases lt_or_ge (i.val + 2) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h2; omega
  · have hsub : i.val + 2 - n < n := by omega
    have hsplit : i.val + 2 = (i.val + 2 - n) + n := by omega
    have hmod : (i.val + 2) % n = i.val + 2 - n := by
      conv_lhs => rw [hsplit]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
    rw [show i.val + 1 + 1 = i.val + 2 by omega, hmod] at h2
    omega

/-- In `cycleGraph n` ($n \ge 3$), the neighbors of `i` are `colSucc i` and `colPred i`. -/
theorem cycleGraph_adj_iff_colSucc_or_colPred {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ j = colSucc i ∨ j = colPred i := by
  have : NeZero n := i.neZero
  rw [colSucc_eq_add_one, colPred_eq_sub_one]
  refine ⟨fun hij ↦ ?_, fun h ↦ ?_⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with h | h
    · exact Or.inl h
    · exact Or.inr (eq_sub_of_add_eq h.symm)
  · rcases h with rfl | rfl
    · exact TauCeti.cycleGraph_adj_add_one hn i
    · simpa [sub_add_cancel] using (TauCeti.cycleGraph_adj_add_one hn (i - 1)).symm

@[simp]
lemma colAddNat_zero {n : ℕ} (i : Fin n) : colAddNat i 0 = i := by
  ext; simp [val_colAddNat, Nat.mod_eq_of_lt i.isLt]

lemma colAddNat_succ {n : ℕ} (i : Fin n) (k : ℕ) :
    colAddNat i (k + 1) = colSucc (colAddNat i k) := by
  ext; rw [val_colSucc, val_colAddNat, val_colAddNat, Nat.mod_add_mod, add_assoc]

lemma colAddNat_one {n : ℕ} (i : Fin n) : colAddNat i 1 = colSucc i := by
  simpa only [colAddNat_zero] using colAddNat_succ i 0

lemma colAddNat_add {n : ℕ} (i : Fin n) (k m : ℕ) :
    colAddNat (colAddNat i k) m = colAddNat i (k + m) := by
  ext; simp [val_colAddNat, Nat.mod_add_mod, add_assoc]

lemma colAddNat_colSucc {n : ℕ} (i : Fin n) (k : ℕ) :
    colAddNat (colSucc i) k = colSucc (colAddNat i k) := by
  rw [← colAddNat_one, colAddNat_add, add_comm 1 k, ← colAddNat_add, colAddNat_one]

lemma colAddNat_colPred {n : ℕ} (i : Fin n) (k : ℕ) :
    colAddNat (colPred i) k = colPred (colAddNat i k) := by
  apply colSucc_injective
  rw [colSucc_colPred, ← colAddNat_colSucc, colSucc_colPred]

lemma colAddNat_add_cancel {n : ℕ} (i : Fin n) (k : ℕ) :
    colAddNat (colAddNat i k) (n - k % n) = i := by
  ext
  have hlt := Nat.mod_lt k i.pos
  have hdiv := Nat.div_add_mod k n
  have hmul : k + (n - k % n) = (k / n + 1) * n := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / n) n]
    omega
  rw [val_colAddNat, val_colAddNat, Nat.mod_add_mod, add_assoc, hmul,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- Shifting by `k` is a bijection on `Fin n`. -/
def colAddNatEquiv (n k : ℕ) : Fin n ≃ Fin n where
  toFun i := colAddNat i k
  invFun i := colAddNat i (n - k % n)
  left_inv i := colAddNat_add_cancel i k
  right_inv i := by
    ext
    have hlt := Nat.mod_lt k i.pos
    have hdiv := Nat.div_add_mod k n
    have hmul : (n - k % n) + k = (k / n + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / n) n]
      omega
    rw [val_colAddNat, val_colAddNat, Nat.mod_add_mod, add_assoc, hmul,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

@[simp]
lemma colAddNatEquiv_apply {n k : ℕ} (i : Fin n) :
    colAddNatEquiv n k i = colAddNat i k := rfl

@[simp]
lemma colAddNatEquiv_symm_apply {n k : ℕ} (i : Fin n) :
    (colAddNatEquiv n k).symm i = colAddNat i (n - k % n) := rfl

lemma colAddNat_injective {n : ℕ} (k : ℕ) : Function.Injective (fun i : Fin n ↦ colAddNat i k) :=
  (colAddNatEquiv n k).injective

end CyclicShifts

/-! ### 4. Cyclic Words, Weights, Row Swaps, and Set Encoding -/

section Words

/-- Cyclic left rotation of a word `w` by `k` positions. -/
def wordShift {n : ℕ} (k : ℕ) (w : Fin n → ColLetter) : Fin n → ColLetter :=
  fun i ↦ w (colAddNat i k)

lemma wordShift_def {n : ℕ} (k : ℕ) (w : Fin n → ColLetter) :
    wordShift k w = fun i ↦ w (colAddNat i k) := rfl

@[simp]
lemma wordShift_apply {n : ℕ} (k : ℕ) (w : Fin n → ColLetter) (i : Fin n) :
    wordShift k w i = w (colAddNat i k) := rfl

@[simp]
lemma wordShift_zero {n : ℕ} (w : Fin n → ColLetter) : wordShift 0 w = w := by
  ext i; simp

lemma wordShift_add {n : ℕ} (k m : ℕ) (w : Fin n → ColLetter) :
    wordShift m (wordShift k w) = wordShift (k + m) w := by
  ext i; simp [colAddNat_add, add_comm]

/-- Cyclic rotation by `k` as a bijection on words of length `n`. -/
def wordShiftEquiv (n k : ℕ) : (Fin n → ColLetter) ≃ (Fin n → ColLetter) where
  toFun := wordShift k
  invFun := wordShift (n - k % n)
  left_inv w := by
    ext i
    simp only [wordShift_apply]
    congr 1
    exact (colAddNatEquiv n k).apply_symm_apply i
  right_inv w := by
    ext i
    simp only [wordShift_apply]
    congr 1
    exact (colAddNatEquiv n k).symm_apply_apply i

@[simp]
lemma wordShiftEquiv_apply {n k : ℕ} (w : Fin n → ColLetter) :
    wordShiftEquiv n k w = wordShift k w := rfl

@[simp]
lemma wordShiftEquiv_symm_apply {n k : ℕ} (w : Fin n → ColLetter) :
    (wordShiftEquiv n k).symm w = wordShift (n - k % n) w := rfl

/-- The weight $\mathrm{wt}(w)$ of a column word, equal to the size of the encoded set. -/
def wordWeight {n : ℕ} (w : Fin n → ColLetter) : ℕ :=
  ∑ i : Fin n, (w i).weight

lemma wordWeight_def {n : ℕ} (w : Fin n → ColLetter) :
    wordWeight w = ∑ i : Fin n, (w i).weight := rfl

@[simp]
lemma wordWeight_wordShift {n : ℕ} (k : ℕ) (w : Fin n → ColLetter) :
    wordWeight (wordShift k w) = wordWeight w := by
  rw [wordWeight_def, wordWeight_def]
  exact Fintype.sum_equiv (colAddNatEquiv n k) _ _ fun _ ↦ rfl

/-- The weight counts singletons once and doubletons twice. -/
theorem wordWeight_eq_card_filter {n : ℕ} (w : Fin n → ColLetter) :
    wordWeight w =
      (Finset.univ.filter fun i : Fin n ↦ w i = .A).card +
        (Finset.univ.filter fun i : Fin n ↦ w i = .B).card +
        2 * (Finset.univ.filter fun i : Fin n ↦ w i = .D).card := by
  rw [wordWeight_def]
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases w i <;> decide

/-- Swap the top and bottom rows across every column of a word. -/
def wordRowSwap {n : ℕ} (w : Fin n → ColLetter) : Fin n → ColLetter :=
  fun i ↦ (w i).rowSwap

lemma wordRowSwap_def {n : ℕ} (w : Fin n → ColLetter) :
    wordRowSwap w = fun i ↦ (w i).rowSwap := rfl

@[simp]
lemma wordRowSwap_apply {n : ℕ} (w : Fin n → ColLetter) (i : Fin n) :
    wordRowSwap w i = (w i).rowSwap := rfl

@[simp]
lemma wordRowSwap_wordRowSwap {n : ℕ} (w : Fin n → ColLetter) :
    wordRowSwap (wordRowSwap w) = w := by
  ext i; simp

lemma wordRowSwap_injective {n : ℕ} : Function.Injective (@wordRowSwap n) :=
  fun _ _ h ↦ by simpa using congrArg wordRowSwap h

@[simp]
lemma wordWeight_wordRowSwap {n : ℕ} (w : Fin n → ColLetter) :
    wordWeight (wordRowSwap w) = wordWeight w := by
  simp [wordWeight_def]

/-- Row swap as an involution on words of length `n`. -/
def wordRowSwapEquiv (n : ℕ) : (Fin n → ColLetter) ≃ (Fin n → ColLetter) where
  toFun := wordRowSwap
  invFun := wordRowSwap
  left_inv := wordRowSwap_wordRowSwap
  right_inv := wordRowSwap_wordRowSwap

/-- The canonical bijection between column words of length `n` and vertex subsets of $G_n$. -/
def wordFinsetEquiv (n : ℕ) : (Fin n → ColLetter) ≃ Finset (Fin n × Fin 2) where
  toFun w := Finset.univ.filter fun p ↦ (if p.2 = 0 then (w p.1).topBit else (w p.1).botBit) = true
  invFun S i := ColLetter.ofBits (decide ((i, 0) ∈ S)) (decide ((i, 1) ∈ S))
  left_inv w := by
    funext i
    have h0 : decide ((i, (0 : Fin 2)) ∈ Finset.univ.filter fun p : Fin n × Fin 2 ↦
        (if p.2 = 0 then (w p.1).topBit else (w p.1).botBit) = true) = (w i).topBit := by
      simp
    have h1 : decide ((i, (1 : Fin 2)) ∈ Finset.univ.filter fun p : Fin n × Fin 2 ↦
        (if p.2 = 0 then (w p.1).topBit else (w p.1).botBit) = true) = (w i).botBit := by
      simp
    dsimp only
    rw [h0, h1, ColLetter.ofBits_topBit_botBit]
  right_inv S := by
    ext ⟨i, j⟩
    fin_cases j <;> simp

lemma mem_wordFinsetEquiv {n : ℕ} (w : Fin n → ColLetter) (p : Fin n × Fin 2) :
    p ∈ wordFinsetEquiv n w ↔
      (if p.2 = 0 then (w p.1).topBit else (w p.1).botBit) = true := by
  simp [wordFinsetEquiv]

@[simp]
lemma mem_wordFinsetEquiv_top {n : ℕ} (w : Fin n → ColLetter) (i : Fin n) :
    (i, (0 : Fin 2)) ∈ wordFinsetEquiv n w ↔ (w i).topBit = true := by
  simp [mem_wordFinsetEquiv]

@[simp]
lemma mem_wordFinsetEquiv_bot {n : ℕ} (w : Fin n → ColLetter) (i : Fin n) :
    (i, (1 : Fin 2)) ∈ wordFinsetEquiv n w ↔ (w i).botBit = true := by
  simp [mem_wordFinsetEquiv]

/-- The cardinality of the vertex set encoded by `w` equals `wordWeight w`. -/
@[simp]
lemma card_wordFinsetEquiv {n : ℕ} (w : Fin n → ColLetter) :
    (wordFinsetEquiv n w).card = wordWeight w := by
  simp only [wordFinsetEquiv, Equiv.coe_fn_mk, Finset.card_filter, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, wordWeight_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ColLetter.weight_eq]
  cases (w i).topBit <;> cases (w i).botBit <;> rfl

end Words

/-! ### 5. Local Domination Constraints and Minimum Dominating Words -/

section DomWords

/-- Local Boolean domination constraints for a cyclic word `w : Fin n → ColLetter`. -/
def IsDomWord {n : ℕ} (w : Fin n → ColLetter) : Prop :=
  ∀ i : Fin n,
    ((w i).topBit || (w i).botBit || (w (colPred i)).topBit ||
      (w (colSucc i)).topBit) = true ∧
    ((w i).botBit || (w i).topBit || (w (colPred i)).botBit ||
      (w (colSucc i)).botBit) = true

lemma isDomWord_iff {n : ℕ} (w : Fin n → ColLetter) :
    IsDomWord w ↔ ∀ i : Fin n,
      ((w i).topBit || (w i).botBit || (w (colPred i)).topBit ||
        (w (colSucc i)).topBit) = true ∧
      ((w i).botBit || (w i).topBit || (w (colPred i)).botBit ||
        (w (colSucc i)).botBit) = true := Iff.rfl

instance instDecidablePredIsDomWord {n : ℕ} : DecidablePred (@IsDomWord n) :=
  fun _ ↦ decidable_of_iff' _ (isDomWord_iff _)

lemma isDomWord_iff_or {n : ℕ} (w : Fin n → ColLetter) :
    IsDomWord w ↔ ∀ i : Fin n,
      ((w i).topBit = true ∨ (w i).botBit = true ∨
        (w (colPred i)).topBit = true ∨ (w (colSucc i)).topBit = true) ∧
      ((w i).botBit = true ∨ (w i).topBit = true ∨
        (w (colPred i)).botBit = true ∨ (w (colSucc i)).botBit = true) := by
  simp only [isDomWord_iff, Bool.or_eq_true, or_assoc]

@[simp]
lemma isDomWord_wordShift_iff {n : ℕ} (k : ℕ) (w : Fin n → ColLetter) :
    IsDomWord (wordShift k w) ↔ IsDomWord w := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h (colAddNat i (n - k % n))
    have hback : colAddNat (colAddNat i (n - k % n)) k = i :=
      (colAddNatEquiv n k).apply_symm_apply i
    simp only [wordShift_apply, colAddNat_colPred, colAddNat_colSucc, hback] at hi
    exact hi
  · simpa only [wordShift_apply, colAddNat_colPred, colAddNat_colSucc] using h (colAddNat i k)

@[simp]
lemma isDomWord_wordRowSwap_iff {n : ℕ} (w : Fin n → ColLetter) :
    IsDomWord (wordRowSwap w) ↔ IsDomWord w := by
  simp only [isDomWord_iff, wordRowSwap_apply, ColLetter.topBit_rowSwap, ColLetter.botBit_rowSwap]
  exact forall_congr' fun _ ↦ and_comm

/-- **Local domination constraints**: `w` satisfies `IsDomWord` iff its encoded vertex subset
dominates $G_n$ for $n \ge 3$. -/
theorem isDomWord_iff_isDominatingSet {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ColLetter) :
    IsDomWord w ↔ (prismGraph n).IsDominatingSet (wordFinsetEquiv n w : Set (Fin n × Fin 2)) := by
  rw [isDomWord_iff_or, SimpleGraph.isDominatingSet_iff]
  simp only [Finset.mem_coe, Prod.forall, Fin.forall_fin_two, Prod.exists, Fin.exists_fin_two,
    mem_wordFinsetEquiv_top, mem_wordFinsetEquiv_bot, prismGraph_adj,
    cycleGraph_adj_iff_colSucc_or_colPred hn, Fin.isValue]
  refine forall_congr' fun i ↦ and_congr ?_ ?_
  · constructor
    · intro h htop
      rcases h with h1 | h2 | h3 | h4
      · exact absurd h1 htop
      · exact ⟨i, Or.inr ⟨h2, Or.inr ⟨rfl, by decide⟩⟩⟩
      · exact ⟨colPred i, Or.inl ⟨h3, Or.inl ⟨Or.inr rfl, trivial⟩⟩⟩
      · exact ⟨colSucc i, Or.inl ⟨h4, Or.inl ⟨Or.inl rfl, trivial⟩⟩⟩
    · intro h
      by_cases htop : (w i).topBit = true
      · exact Or.inl htop
      · obtain ⟨j, ⟨hj, ⟨rfl | rfl, _⟩ | ⟨_, hne⟩⟩ | ⟨hj, ⟨_, hne⟩ | ⟨rfl, _⟩⟩⟩ := h htop
        · exact Or.inr (Or.inr (Or.inr hj))
        · exact Or.inr (Or.inr (Or.inl hj))
        · exact absurd rfl hne
        · exact absurd hne (by decide)
        · exact Or.inr (Or.inl hj)
  · constructor
    · intro h hbot
      rcases h with h1 | h2 | h3 | h4
      · exact absurd h1 hbot
      · exact ⟨i, Or.inl ⟨h2, Or.inr ⟨rfl, by decide⟩⟩⟩
      · exact ⟨colPred i, Or.inr ⟨h3, Or.inl ⟨Or.inr rfl, trivial⟩⟩⟩
      · exact ⟨colSucc i, Or.inr ⟨h4, Or.inl ⟨Or.inl rfl, trivial⟩⟩⟩
    · intro h
      by_cases hbot : (w i).botBit = true
      · exact Or.inl hbot
      · obtain ⟨j, ⟨hj, ⟨_, hne⟩ | ⟨rfl, _⟩⟩ | ⟨hj, ⟨rfl | rfl, _⟩ | ⟨_, hne⟩⟩⟩ := h hbot
        · exact absurd hne (by decide)
        · exact Or.inr (Or.inl hj)
        · exact Or.inr (Or.inr (Or.inr hj))
        · exact Or.inr (Or.inr (Or.inl hj))
        · exact absurd rfl hne

/-- A word is a **minimum dominating word** if it is dominating and has weight $\gamma(G_n)$. -/
def IsMinDomWord {n : ℕ} (w : Fin n → ColLetter) : Prop :=
  IsDomWord w ∧ wordWeight w = (prismGraph n).dominationNumber

lemma isMinDomWord_iff {n : ℕ} (w : Fin n → ColLetter) :
    IsMinDomWord w ↔ IsDomWord w ∧ wordWeight w = (prismGraph n).dominationNumber := Iff.rfl

noncomputable instance instDecidablePredIsMinDomWord {n : ℕ} : DecidablePred (@IsMinDomWord n) :=
  fun _ ↦ decidable_of_iff' _ (isMinDomWord_iff _)

@[simp]
lemma isMinDomWord_wordShift_iff {n : ℕ} (k : ℕ) (w : Fin n → ColLetter) :
    IsMinDomWord (wordShift k w) ↔ IsMinDomWord w := by
  simp [isMinDomWord_iff]

@[simp]
lemma isMinDomWord_wordRowSwap_iff {n : ℕ} (w : Fin n → ColLetter) :
    IsMinDomWord (wordRowSwap w) ↔ IsMinDomWord w := by
  simp [isMinDomWord_iff]

lemma dominationNumber_prismGraph_le_of_isDomWord {n : ℕ} (hn : 3 ≤ n)
    {w : Fin n → ColLetter} (hw : IsDomWord w) :
    (prismGraph n).dominationNumber ≤ wordWeight w := by
  rw [← card_wordFinsetEquiv w]
  exact SimpleGraph.dominationNumber_le_of_isDominatingSet
    ((isDomWord_iff_isDominatingSet hn w).mp hw)

lemma IsMinDomWord.wordWeight_le {n : ℕ} (hn : 3 ≤ n) {w w' : Fin n → ColLetter}
    (hw : IsMinDomWord w) (hw' : IsDomWord w') : wordWeight w ≤ wordWeight w' := by
  rw [hw.2]
  exact dominationNumber_prismGraph_le_of_isDomWord hn hw'

/-- Equivalence between minimum dominating words of length `n` and minimum dominating sets
of $G_n$ for $n \ge 3$. -/
noncomputable def minDomWordEquivMinDomSet {n : ℕ} (hn : 3 ≤ n) :
    {w : Fin n → ColLetter // IsMinDomWord w} ≃
      (prismGraph n).dominatingSetsOfCard (prismGraph n).dominationNumber where
  toFun w := ⟨wordFinsetEquiv n w.1, by
    rw [SimpleGraph.mem_dominatingSetsOfCard]
    exact ⟨(isDomWord_iff_isDominatingSet hn w.1).mp w.2.1, by
      rw [card_wordFinsetEquiv, w.2.2]⟩⟩
  invFun S := ⟨(wordFinsetEquiv n).symm S.1, by
    have hS := (SimpleGraph.mem_dominatingSetsOfCard (prismGraph n) _ S.1).mp S.2
    have hmem : wordFinsetEquiv n ((wordFinsetEquiv n).symm S.1) = S.1 :=
      (wordFinsetEquiv n).apply_symm_apply S.1
    refine ⟨(isDomWord_iff_isDominatingSet hn _).mpr ?_, ?_⟩
    · simpa only [hmem] using hS.1
    · rw [← card_wordFinsetEquiv, hmem, hS.2]⟩
  left_inv w := Subtype.ext ((wordFinsetEquiv n).left_inv w.1)
  right_inv S := Subtype.ext ((wordFinsetEquiv n).right_inv S.1)

/-- The dominion of $G_n$ ($n \ge 3$) equals the number of minimum dominating words. -/
theorem dominion_prismGraph_eq_card_isMinDomWord {n : ℕ} (hn : 3 ≤ n) :
    dominion (prismGraph n) = Fintype.card {w : Fin n → ColLetter // IsMinDomWord w} := by
  rw [dominion_def, SimpleGraph.dominationCount_def, ← Fintype.card_coe]
  exact (Fintype.card_congr (minDomWordEquivMinDomSet hn)).symm

end DomWords

/-! ### 6. Forcing Lemmas and Concrete Witnesses -/

section Forcing

/-- Consecutive empty columns `CC` force double columns `D` on both sides. -/
theorem cc_forces_D_of_isDomWord {n : ℕ} {w : Fin n → ColLetter} (hw : IsDomWord w)
    {i : Fin n} (hi : w i = .C) (hi1 : w (colSucc i) = .C) :
    w (colPred i) = .D ∧ w (colSucc (colSucc i)) = .D := by
  have h1 := hw i
  have h2 := hw (colSucc i)
  rw [hi, hi1, ColLetter.topBit_C, ColLetter.botBit_C] at h1
  rw [hi1, colPred_colSucc, hi, ColLetter.topBit_C, ColLetter.botBit_C] at h2
  simp only [Bool.false_or, Bool.or_false] at h1 h2
  exact ⟨(ColLetter.eq_D_iff _).mpr h1, (ColLetter.eq_D_iff _).mpr h2⟩

/-- An empty column forces each row to be covered by at least one adjacent column. -/
theorem c_forces_bits_of_isDomWord {n : ℕ} {w : Fin n → ColLetter} (hw : IsDomWord w)
    {i : Fin n} (hi : w i = .C) :
    ((w (colPred i)).topBit || (w (colSucc i)).topBit) = true ∧
    ((w (colPred i)).botBit || (w (colSucc i)).botBit) = true := by
  have h := hw i
  rwa [hi, ColLetter.topBit_C, ColLetter.botBit_C, Bool.false_or, Bool.false_or] at h

/-- An empty column whose neighbors are not `D` forces complementary singleton neighbors `A, B`. -/
theorem c_forces_comp_of_isDomWord {n : ℕ} {w : Fin n → ColLetter} (hw : IsDomWord w)
    {i : Fin n} (hi : w i = .C) (hnd : w (colPred i) ≠ .D ∧ w (colSucc i) ≠ .D) :
    (w (colPred i) = .A ∧ w (colSucc i) = .B) ∨
    (w (colPred i) = .B ∧ w (colSucc i) = .A) := by
  have hbits := c_forces_bits_of_isDomWord hw hi
  obtain ⟨hp, hs⟩ := hnd
  cases hpi : w (colPred i) <;> cases hsi : w (colSucc i) <;> simp_all

end Forcing

section Witnesses

/-- Sanity check on `Fin 3` cyclic shifts. -/
theorem colSucc_fin_three_witness :
    colSucc (0 : Fin 3) = 1 ∧ colSucc (2 : Fin 3) = 0 ∧ colPred (0 : Fin 3) = 2 := by
  decide

/-- Positive witness: `CAB` dominates $G_3$ with weight `2`. -/
theorem isDomWord_witness_CAB :
    IsDomWord ![ColLetter.C, ColLetter.A, ColLetter.B] ∧
      wordWeight ![ColLetter.C, ColLetter.A, ColLetter.B] = 2 := by
  decide

/-- Positive witness: `CCD` dominates $G_3$ with weight `2`. -/
theorem isDomWord_witness_CCD :
    IsDomWord ![ColLetter.C, ColLetter.C, ColLetter.D] ∧
      wordWeight ![ColLetter.C, ColLetter.C, ColLetter.D] = 2 := by
  decide

/-- Negative witness: `CCC` is not a dominating word for $G_3$. -/
theorem not_isDomWord_witness_CCC : ¬ IsDomWord ![ColLetter.C, ColLetter.C, ColLetter.C] := by
  decide

/-- Domination number check for $G_3$: $\gamma(G_3) = 2$. -/
theorem dominationNumber_prismGraph_three : (prismGraph 3).dominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · exact (dominationNumber_prismGraph_le_of_isDomWord (by decide)
      isDomWord_witness_CAB.1).trans_eq isDomWord_witness_CAB.2
  · obtain ⟨S, hS, hcard⟩ := (prismGraph 3).exists_isDominatingSet_card_eq_dominationNumber
    have hw : IsDomWord ((wordFinsetEquiv 3).symm S) :=
      (isDomWord_iff_isDominatingSet (by decide) _).mpr (by simpa using hS)
    have hmin : ∀ w : Fin 3 → ColLetter, IsDomWord w → 2 ≤ wordWeight w := by decide
    have hwt : wordWeight ((wordFinsetEquiv 3).symm S) = S.card := by
      rw [← card_wordFinsetEquiv, (wordFinsetEquiv 3).apply_symm_apply]
    rw [← hcard, ← hwt]
    exact hmin _ hw

end Witnesses

end Papers.arxiv_2601_03488
