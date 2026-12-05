module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, Saraswati Girish Nanoti, "On
   Eternal Connected Vertex Cover", arXiv:2609.39103, https://arxiv.org/abs/2609.39103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2609_39103.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Insufficiency of the Vertex-Membership Condition: The 32-Vertex Counterexample

Construction and complete game-theoretic analysis of the 32-vertex, 60-edge counterexample graph
`counterexampleGraph` under standard Lean axioms, proving that every vertex belongs to some
minimum connected vertex cover (`cvc = 19`), yet `ecvc = 20 ≠ cvc`.

## Main declarations

- `Papers.arxiv_2609_39103.CounterexampleVertex`, `Papers.arxiv_2609_39103.counterexampleGraph`,
  `Papers.arxiv_2609_39103.counterexampleFlipIso`: 32-vertex carrier, 60-edge graph, involution.
- `Papers.arxiv_2609_39103.IsPrivateChoice`, `Papers.arxiv_2609_39103.IsTypeACover`,
  `Papers.arxiv_2609_39103.IsTypeBCover`, `Papers.arxiv_2609_39103.IsTypeCCover`,
  `Papers.arxiv_2609_39103.IsTypeDCover`: private selections and the four minimum cover types.
- `Papers.arxiv_2609_39103.cvc_counterexampleGraph`,
  `Papers.arxiv_2609_39103.isConnectedVertexCover_counterexampleGraph_ncard_nineteen_iff`,
  `Papers.arxiv_2609_39103.forall_mem_isMinConnectedVertexCover_counterexampleGraph`,
  `Papers.arxiv_2609_39103.exists_attack_forces_isTypeACover`,
  `Papers.arxiv_2609_39103.not_isLegalGuardMove_c0_u0_of_isTypeACover`,
  `Papers.arxiv_2609_39103.ecvc_counterexampleGraph`,
  `Papers.arxiv_2609_39103.exists_graph_forall_mem_isMinConnectedVertexCover_and_ecvc_ne_cvc`.

## Source correspondence

Corresponds to `main.tex`, Section `sec:Counter-example`
(lines 110–443) and Subsection `subsec:subdivided-counterexample` (lines 1408–1419):
`fig:counterexample`, `lem:triangle`, `lem:minthree`, `lem:sizethree`, `lem:cvc`, `lem:sizefour`,
`lem:four-types-G`, `lem:typeconfig`, `lem:attack`, and `counterexamplethm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_39103

/-! ### 1. The 32-Vertex Carrier and Adjacency Relation -/

/-- Unordered pair indices $\{1,2\}$, $\{2,3\}$, and $\{1,3\}$ in zero-based `Fin 3` coordinates. -/
inductive PairIdx : Type | p12 | p23 | p13 deriving DecidableEq

/-- Canonical equivalence between `PairIdx` and `Fin 3`. -/
def PairIdx.equivFin3 : PairIdx ≃ Fin 3 where
  toFun | .p12 => 0 | .p23 => 1 | .p13 => 2
  invFun | ⟨0, _⟩ => .p12 | ⟨1, _⟩ => .p23 | ⟨2, _⟩ => .p13
  left_inv ij := by cases ij <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypePairIdx : Fintype PairIdx := Fintype.ofEquiv (Fin 3) PairIdx.equivFin3.symm
@[simp] theorem card_pairIdx : Fintype.card PairIdx = 3 := by
  rw [Fintype.card_congr PairIdx.equivFin3, Fintype.card_fin]

/-- Boolean membership test for whether zero-based index `i : Fin 3` belongs to the pair `ij`. -/
def PairIdx.memFin : PairIdx → Fin 3 → Bool
  | .p12, i => decide (i = 0 ∨ i = 1)
  | .p23, i => decide (i = 1 ∨ i = 2)
  | .p13, i => decide (i = 0 ∨ i = 2)

theorem PairIdx.memFin_def (ij : PairIdx) (i : Fin 3) :
    ij.memFin i = match ij with
      | .p12 => decide (i = 0 ∨ i = 1) | .p23 => decide (i = 1 ∨ i = 2)
      | .p13 => decide (i = 0 ∨ i = 2) := by cases ij <;> rfl
@[simp, grind =] theorem PairIdx.memFin_p12 (i : Fin 3) :
    PairIdx.p12.memFin i = true ↔ i = 0 ∨ i = 1 := decide_eq_true_iff
@[simp, grind =] theorem PairIdx.memFin_p23 (i : Fin 3) :
    PairIdx.p23.memFin i = true ↔ i = 1 ∨ i = 2 := decide_eq_true_iff
@[simp, grind =] theorem PairIdx.memFin_p13 (i : Fin 3) :
    PairIdx.p13.memFin i = true ↔ i = 0 ∨ i = 2 := decide_eq_true_iff

/-- Vertex type of the 32-vertex counterexample graph: `a i, c i` (support), `privA i b, privC i b`
(private neighbors), `q i, r i` (cycle), and `z k, u k` (`none` for $z_0,u_0$, `some` for pairs). -/
inductive CounterexampleVertex : Type
  | a (i : Fin 3) | c (i : Fin 3)
  | privA (i : Fin 3) (b : Fin 2) | privC (i : Fin 3) (b : Fin 2)
  | q (i : Fin 3) | r (i : Fin 3)
  | z (k : Option PairIdx) | u (k : Option PairIdx)
  deriving DecidableEq

/-- Disjoint-union representation of `CounterexampleVertex` for explicit cardinality calculation. -/
abbrev CounterexampleVertex.SumRep : Type :=
  ((Fin 3 ⊕ Fin 3) ⊕ ((Fin 3 × Fin 2) ⊕ (Fin 3 × Fin 2))) ⊕
    ((Fin 3 ⊕ Fin 3) ⊕ (Option PairIdx ⊕ Option PairIdx))

/-- Canonical equivalence between `CounterexampleVertex` and `CounterexampleVertex.SumRep`. -/
def CounterexampleVertex.equivSum : CounterexampleVertex ≃ CounterexampleVertex.SumRep where
  toFun
    | .a i => .inl (.inl (.inl i)) | .c i => .inl (.inl (.inr i))
    | .privA i b => .inl (.inr (.inl (i, b))) | .privC i b => .inl (.inr (.inr (i, b)))
    | .q i => .inr (.inl (.inl i)) | .r i => .inr (.inl (.inr i))
    | .z k => .inr (.inr (.inl k)) | .u k => .inr (.inr (.inr k))
  invFun
    | .inl (.inl (.inl i)) => .a i | .inl (.inl (.inr i)) => .c i
    | .inl (.inr (.inl (i, b))) => .privA i b | .inl (.inr (.inr (i, b))) => .privC i b
    | .inr (.inl (.inl i)) => .q i | .inr (.inl (.inr i)) => .r i
    | .inr (.inr (.inl k)) => .z k | .inr (.inr (.inr k)) => .u k
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ((i | i) | (⟨i, b⟩ | ⟨i, b⟩)) | ((i | i) | (k | k)) <;> rfl

instance instFintypeCounterexampleVertex : Fintype CounterexampleVertex :=
  Fintype.ofEquiv CounterexampleVertex.SumRep CounterexampleVertex.equivSum.symm
@[simp] theorem card_counterexampleVertex : Fintype.card CounterexampleVertex = 32 := by
  rw [Fintype.card_congr CounterexampleVertex.equivSum]; simp [CounterexampleVertex.SumRep]
theorem natCard_counterexampleVertex : Nat.card CounterexampleVertex = 32 := by
  rw [Nat.card_eq_fintype_card, card_counterexampleVertex]

/-- Decidable adjacency function for the 32-vertex counterexample graph. -/
def counterexampleAdj : CounterexampleVertex → CounterexampleVertex → Bool
  | .a i, .privA j _ | .privA j _, .a i => decide (i = j)
  | .privA i b₁, .privA j b₂ => decide (i = j ∧ b₁ ≠ b₂)
  | .c i, .privC j _ | .privC j _, .c i => decide (i = j)
  | .privC i b₁, .privC j b₂ => decide (i = j ∧ b₁ ≠ b₂)
  | .a i, .q j | .q j, .a i => decide (i = j)
  | .q i, .c j | .c j, .q i => decide (i = j)
  | .c i, .r j | .r j, .c i => decide (i = j)
  | .r i, .a j | .a j, .r i => decide (i = j)
  | .z (some ij), .a i | .a i, .z (some ij) => ij.memFin i
  | .z (some ij), .q i | .q i, .z (some ij) => ij.memFin i
  | .z none, .a i | .a i, .z none => decide (i = 0)
  | .z none, .q i | .q i, .z none => decide (i = 0 ∨ i = 1)
  | .u (some ij), .c i | .c i, .u (some ij) => ij.memFin i
  | .u (some ij), .r i | .r i, .u (some ij) => ij.memFin i
  | .u none, .c i | .c i, .u none => decide (i = 0)
  | .u none, .r i | .r i, .u none => decide (i = 0 ∨ i = 1)
  | _, _ => false

private theorem counterexampleAdj_symm (u v : CounterexampleVertex) :
    counterexampleAdj u v = counterexampleAdj v u := by
  rcases u with i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | (_ | ij) | (_ | ij) <;>
    rcases v with j | j | ⟨j, b'⟩ | ⟨j, b'⟩ | j | j | (_ | ij') | (_ | ij') <;>
    first | rfl |
      (dsimp [counterexampleAdj]; exact decide_eq_decide.mpr (and_congr eq_comm ne_comm))

private theorem counterexampleAdj_irrefl (v : CounterexampleVertex) :
    counterexampleAdj v v = false := by cases v <;> simp [counterexampleAdj]

/-- The 32-vertex, 60-edge counterexample graph $G$. -/
def counterexampleGraph : SimpleGraph CounterexampleVertex where
  Adj u v := counterexampleAdj u v = true
  symm := ⟨fun _ _ h ↦ by rwa [counterexampleAdj_symm] at h⟩
  loopless := ⟨fun v h ↦ by rw [counterexampleAdj_irrefl] at h; exact Bool.false_ne_true h⟩

instance instDecidableRelCounterexampleGraphAdj : DecidableRel counterexampleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (counterexampleAdj u v = true))
theorem counterexampleGraph_adj_def (u v : CounterexampleVertex) :
    counterexampleGraph.Adj u v ↔ counterexampleAdj u v = true := Iff.rfl

/-! ### 2. Constructor-Pair Adjacency API and Involution Symmetry -/

private theorem adj_iff (u v : CounterexampleVertex) :
    counterexampleGraph.Adj u v ↔ counterexampleAdj u v = true := Iff.rfl
@[simp] theorem counterexampleGraph_adj_a_privA (i j : Fin 3) (b : Fin 2) :
    counterexampleGraph.Adj (.a i) (.privA j b) ↔ i = j := by simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_privA_a (j i : Fin 3) (b : Fin 2) :
    counterexampleGraph.Adj (.privA j b) (.a i) ↔ i = j := by simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_privA_privA (i j : Fin 3) (b₁ b₂ : Fin 2) :
    counterexampleGraph.Adj (.privA i b₁) (.privA j b₂) ↔ i = j ∧ b₁ ≠ b₂ := by
  simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_c_privC (i j : Fin 3) (b : Fin 2) :
    counterexampleGraph.Adj (.c i) (.privC j b) ↔ i = j := by simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_privC_c (j i : Fin 3) (b : Fin 2) :
    counterexampleGraph.Adj (.privC j b) (.c i) ↔ i = j := by simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_privC_privC (i j : Fin 3) (b₁ b₂ : Fin 2) :
    counterexampleGraph.Adj (.privC i b₁) (.privC j b₂) ↔ i = j ∧ b₁ ≠ b₂ := by
  simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_a_q (i j : Fin 3) :
    counterexampleGraph.Adj (.a i) (.q j) ↔ i = j := by simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_q_a (j i : Fin 3) :
    counterexampleGraph.Adj (.q j) (.a i) ↔ i = j := by simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_q_c (i j : Fin 3) :
    counterexampleGraph.Adj (.q i) (.c j) ↔ i = j := by simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_c_q (j i : Fin 3) :
    counterexampleGraph.Adj (.c j) (.q i) ↔ i = j := by simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_c_r (i j : Fin 3) :
    counterexampleGraph.Adj (.c i) (.r j) ↔ i = j := by simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_r_c (j i : Fin 3) :
    counterexampleGraph.Adj (.r j) (.c i) ↔ i = j := by simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_r_a (i j : Fin 3) :
    counterexampleGraph.Adj (.r i) (.a j) ↔ i = j := by simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_a_r (j i : Fin 3) :
    counterexampleGraph.Adj (.a j) (.r i) ↔ i = j := by simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_a_z (i : Fin 3) (k : Option PairIdx) :
    counterexampleGraph.Adj (.a i) (.z k) ↔
      match k with | none => i = 0 | some ij => ij.memFin i = true := by
  cases k <;> simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_z_a (k : Option PairIdx) (i : Fin 3) :
    counterexampleGraph.Adj (.z k) (.a i) ↔
      match k with | none => i = 0 | some ij => ij.memFin i = true := by
  cases k <;> simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_q_z (i : Fin 3) (k : Option PairIdx) :
    counterexampleGraph.Adj (.q i) (.z k) ↔
      match k with | none => i = 0 ∨ i = 1 | some ij => ij.memFin i = true := by
  cases k <;> simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_z_q (k : Option PairIdx) (i : Fin 3) :
    counterexampleGraph.Adj (.z k) (.q i) ↔
      match k with | none => i = 0 ∨ i = 1 | some ij => ij.memFin i = true := by
  cases k <;> simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_c_u (i : Fin 3) (k : Option PairIdx) :
    counterexampleGraph.Adj (.c i) (.u k) ↔
      match k with | none => i = 0 | some ij => ij.memFin i = true := by
  cases k <;> simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_u_c (k : Option PairIdx) (i : Fin 3) :
    counterexampleGraph.Adj (.u k) (.c i) ↔
      match k with | none => i = 0 | some ij => ij.memFin i = true := by
  cases k <;> simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_r_u (i : Fin 3) (k : Option PairIdx) :
    counterexampleGraph.Adj (.r i) (.u k) ↔
      match k with | none => i = 0 ∨ i = 1 | some ij => ij.memFin i = true := by
  cases k <;> simp [adj_iff, counterexampleAdj]
@[simp] theorem counterexampleGraph_adj_u_r (k : Option PairIdx) (i : Fin 3) :
    counterexampleGraph.Adj (.u k) (.r i) ↔
      match k with | none => i = 0 ∨ i = 1 | some ij => ij.memFin i = true := by
  cases k <;> simp [adj_iff, counterexampleAdj]

/-- Complete neighborhood classification for private vertices `privA i b`. -/
theorem counterexampleGraph_adj_privA_iff (i : Fin 3) (b : Fin 2) (v : CounterexampleVertex) :
    counterexampleGraph.Adj (.privA i b) v ↔
      v = .a i ∨ ∃ b' : Fin 2, b ≠ b' ∧ v = .privA i b' := by
  rcases v with j | j | ⟨j, b'⟩ | ⟨j, b'⟩ | j | j | k | k <;>
    (try (simp [adj_iff, counterexampleAdj]; done))
  simp only [counterexampleGraph_adj_privA_privA, ne_eq, reduceCtorEq,
    CounterexampleVertex.privA.injEq, exists_eq_right_right', false_or]
  exact ⟨fun ⟨hij, hbb⟩ ↦ ⟨hbb, hij.symm⟩, fun ⟨hbb, hji⟩ ↦ ⟨hji.symm, hbb⟩⟩
/-- Complete neighborhood classification for private vertices `privC i b`. -/
theorem counterexampleGraph_adj_privC_iff (i : Fin 3) (b : Fin 2) (v : CounterexampleVertex) :
    counterexampleGraph.Adj (.privC i b) v ↔
      v = .c i ∨ ∃ b' : Fin 2, b ≠ b' ∧ v = .privC i b' := by
  rcases v with j | j | ⟨j, b'⟩ | ⟨j, b'⟩ | j | j | k | k <;>
    (try (simp [adj_iff, counterexampleAdj]; done))
  simp only [counterexampleGraph_adj_privC_privC, ne_eq, reduceCtorEq,
    CounterexampleVertex.privC.injEq, exists_eq_right_right', false_or]
  exact ⟨fun ⟨hij, hbb⟩ ↦ ⟨hbb, hij.symm⟩, fun ⟨hbb, hji⟩ ↦ ⟨hji.symm, hbb⟩⟩

/-- Top-bottom involution exchanging `a ↔ c`, `privA ↔ privC`, `q ↔ r`, and `z ↔ u`. -/
def counterexampleFlip : CounterexampleVertex → CounterexampleVertex
  | .a i => .c i | .c i => .a i | .privA i b => .privC i b | .privC i b => .privA i b
  | .q i => .r i | .r i => .q i | .z k => .u k | .u k => .z k
@[simp] theorem counterexampleFlip_a (i : Fin 3) : counterexampleFlip (.a i) = .c i := rfl
@[simp] theorem counterexampleFlip_c (i : Fin 3) : counterexampleFlip (.c i) = .a i := rfl
@[simp] theorem counterexampleFlip_privA (i : Fin 3) (b : Fin 2) :
    counterexampleFlip (.privA i b) = .privC i b := rfl
@[simp] theorem counterexampleFlip_privC (i : Fin 3) (b : Fin 2) :
    counterexampleFlip (.privC i b) = .privA i b := rfl
@[simp] theorem counterexampleFlip_q (i : Fin 3) : counterexampleFlip (.q i) = .r i := rfl
@[simp] theorem counterexampleFlip_r (i : Fin 3) : counterexampleFlip (.r i) = .q i := rfl
@[simp] theorem counterexampleFlip_z (k : Option PairIdx) : counterexampleFlip (.z k) = .u k := rfl
@[simp] theorem counterexampleFlip_u (k : Option PairIdx) : counterexampleFlip (.u k) = .z k := rfl
@[simp] theorem counterexampleFlip_flip (v : CounterexampleVertex) :
    counterexampleFlip (counterexampleFlip v) = v := by cases v <;> rfl
theorem counterexampleFlip_involutive : Function.Involutive counterexampleFlip :=
  counterexampleFlip_flip

/-- Graph automorphism of `counterexampleGraph` induced by `counterexampleFlip`. -/
def counterexampleFlipIso : counterexampleGraph ≃g counterexampleGraph where
  toEquiv :=
    { toFun := counterexampleFlip, invFun := counterexampleFlip,
      left_inv := counterexampleFlip_flip, right_inv := counterexampleFlip_flip }
  map_rel_iff' {u v} := by
    change counterexampleAdj (counterexampleFlip u) (counterexampleFlip v) = true ↔
      counterexampleAdj u v = true
    rcases u with i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | (_ | ij) | (_ | ij) <;>
      rcases v with j | j | ⟨j, b'⟩ | ⟨j, b'⟩ | j | j | (_ | ij') | (_ | ij') <;> rfl
@[simp] theorem counterexampleFlipIso_apply (v : CounterexampleVertex) :
    counterexampleFlipIso v = counterexampleFlip v := rfl
@[simp] theorem counterexampleFlipIso_symm : counterexampleFlipIso.symm = counterexampleFlipIso :=
  by ext v; rfl

/-! ### 3. Vertex Degrees, Edge Count, and Connectivity -/

/-- Explicit vertex-degree formula on `CounterexampleVertex`. -/
def counterexampleDegree : CounterexampleVertex → ℕ
  | .privA _ _ | .privC _ _ => 2
  | .a i | .c i => if i = 0 then 7 else 6
  | .q i | .r i => if i = 2 then 4 else 5
  | .z k | .u k => match k with | none => 3 | some _ => 4
/-- Exact degree formula for every vertex of `counterexampleGraph`. -/
theorem degree_counterexampleGraph (v : CounterexampleVertex) :
    counterexampleGraph.degree v = counterexampleDegree v := by
  rcases v with i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | (_ | ij) | (_ | ij) <;>
    first | (fin_cases i <;> fin_cases b <;> decide) | (fin_cases i <;> decide) |
      (cases ij <;> decide) | decide
@[simp] theorem degree_counterexampleGraph_privA (i : Fin 3) (b : Fin 2) :
    counterexampleGraph.degree (.privA i b) = 2 := degree_counterexampleGraph _
@[simp] theorem degree_counterexampleGraph_privC (i : Fin 3) (b : Fin 2) :
    counterexampleGraph.degree (.privC i b) = 2 := degree_counterexampleGraph _
/-- Every vertex of `counterexampleGraph` has degree at least two. -/
theorem two_le_degree_counterexampleGraph (v : CounterexampleVertex) :
    2 ≤ (counterexampleGraph.neighborSet v).ncard := by
  rw [SimpleGraph.ncard_neighborSet, degree_counterexampleGraph]
  rcases v with i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | (_ | ij) | (_ | ij) <;>
    dsimp [counterexampleDegree] <;> (try split_ifs) <;> omega
/-- Every non-private vertex of `counterexampleGraph` has degree at least three. -/
theorem three_le_degree_counterexampleGraph_of_nonprivate {v : CounterexampleVertex}
    (hvA : ∀ i b, v ≠ .privA i b) (hvC : ∀ i b, v ≠ .privC i b) :
    3 ≤ (counterexampleGraph.neighborSet v).ncard := by
  rw [SimpleGraph.ncard_neighborSet, degree_counterexampleGraph]
  rcases v with i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | (_ | ij) | (_ | ij) <;>
    first | exact absurd rfl (hvA _ _) | exact absurd rfl (hvC _ _) |
      (dsimp [counterexampleDegree]; (try split_ifs) <;> omega)
/-- The counterexample graph has exactly 60 edges ($18 + 12 + 24 + 6 = 60$). -/
theorem ncard_edgeSet_counterexampleGraph : counterexampleGraph.edgeSet.ncard = 60 := by
  have hsum : ∑ v : CounterexampleVertex, counterexampleGraph.degree v = 120 := by
    simp_rw [degree_counterexampleGraph]
    rw [← Equiv.sum_comp CounterexampleVertex.equivSum.symm]
    simp only [CounterexampleVertex.SumRep, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_option, ← Equiv.sum_comp PairIdx.equivFin3.symm]; decide
  have htwice := counterexampleGraph.sum_degrees_eq_twice_card_edges
  rw [hsum] at htwice; rw [← counterexampleGraph.coe_edgeFinset, Set.ncard_coe_finset]; omega
/-- The 32-vertex counterexample graph is connected. -/
theorem connected_counterexampleGraph : counterexampleGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨.a 0, ?_⟩
  have ha : ∀ i : Fin 3, counterexampleGraph.Reachable (.a 0) (.a i) := fun i ↦ by
    fin_cases i
    · exact SimpleGraph.Reachable.rfl
    · exact (SimpleGraph.Adj.reachable (by simp : counterexampleGraph.Adj (.a 0)
        (.z (some .p12)))).trans (SimpleGraph.Adj.reachable (by simp))
    · exact (SimpleGraph.Adj.reachable (by simp : counterexampleGraph.Adj (.a 0)
        (.z (some .p13)))).trans (SimpleGraph.Adj.reachable (by simp))
  have hc : ∀ i : Fin 3, counterexampleGraph.Reachable (.a 0) (.c i) := fun i ↦
    (ha i).trans <|
      (SimpleGraph.Adj.reachable (by simp : counterexampleGraph.Adj (.a i) (.q i))).trans
        (SimpleGraph.Adj.reachable (by simp))
  have step {u v} (hr : counterexampleGraph.Reachable (.a 0) u) (h : counterexampleGraph.Adj u v) :=
    hr.trans (SimpleGraph.Adj.reachable h)
  rintro (i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | (_ | (_ | _ | _)) | (_ | (_ | _ | _))) <;>
    [exact ha i; exact hc i; exact step (ha i) (by simp); exact step (hc i) (by simp);
     exact step (ha i) (by simp); exact step (ha i) (by simp); exact step (ha 0) (by simp);
     exact step (ha 0) (by simp); exact step (ha 1) (by simp); exact step (ha 0) (by simp);
     exact step (hc 0) (by simp); exact step (hc 0) (by simp); exact step (hc 1) (by simp);
     exact step (hc 0) (by simp)]

/-! ### 4. Named Vertex Subsets and Cover Types -/

/-- The support-vertex set $A = \{a_1, a_2, a_3\}$. -/
def setA : Set CounterexampleVertex := {v | ∃ i, v = .a i}
/-- The support-vertex set $C = \{c_1, c_2, c_3\}$. -/
def setC : Set CounterexampleVertex := {v | ∃ i, v = .c i}
/-- The six private neighbors of vertices in $A$. -/
def setPrivA : Set CounterexampleVertex := {v | ∃ i b, v = .privA i b}
/-- The six private neighbors of vertices in $C$. -/
def setPrivC : Set CounterexampleVertex := {v | ∃ i b, v = .privC i b}
/-- The twelve private vertices $P = P_A \cup P_C$. -/
def setP : Set CounterexampleVertex := setPrivA ∪ setPrivC
/-- The cycle-vertex set $Q = \{q_1, q_2, q_3\}$. -/
def setQ : Set CounterexampleVertex := {v | ∃ i, v = .q i}
/-- The cycle-vertex set $R = \{r_1, r_2, r_3\}$. -/
def setR : Set CounterexampleVertex := {v | ∃ i, v = .r i}
/-- The upper attachment set $Z = \{z_0, z_{12}, z_{23}, z_{13}\}$. -/
def setZ : Set CounterexampleVertex := {v | ∃ k, v = .z k}
/-- The lower attachment set $U = \{u_0, u_{12}, u_{23}, u_{13}\}$. -/
def setU : Set CounterexampleVertex := {v | ∃ k, v = .u k}
/-- The mixed size-4 cover $Z' = \{q_1, q_2, z_{13}, z_{23}\}$ of $G[Q \cup Z]$. -/
def setZPrime : Set CounterexampleVertex := {.q 0, .q 1, .z (some .p13), .z (some .p23)}
/-- The mixed size-4 cover $U' = \{r_1, r_2, u_{13}, u_{23}\}$ of $G[R \cup U]$. -/
def setUPrime : Set CounterexampleVertex := {.r 0, .r 1, .u (some .p13), .u (some .p23)}

theorem setA_def : setA = {v | ∃ i, v = .a i} := rfl
theorem setC_def : setC = {v | ∃ i, v = .c i} := rfl
theorem setPrivA_def : setPrivA = {v | ∃ i b, v = .privA i b} := rfl
theorem setPrivC_def : setPrivC = {v | ∃ i b, v = .privC i b} := rfl
theorem setP_def : setP = setPrivA ∪ setPrivC := rfl
theorem setQ_def : setQ = {v | ∃ i, v = .q i} := rfl
theorem setR_def : setR = {v | ∃ i, v = .r i} := rfl
theorem setZ_def : setZ = {v | ∃ k, v = .z k} := rfl
theorem setU_def : setU = {v | ∃ k, v = .u k} := rfl
theorem setZPrime_def : setZPrime = {.q 0, .q 1, .z (some .p13), .z (some .p23)} := rfl
theorem setUPrime_def : setUPrime = {.r 0, .r 1, .u (some .p13), .u (some .p23)} := rfl

@[simp, grind =] theorem mem_setA (v : CounterexampleVertex) : v ∈ setA ↔ ∃ i, v = .a i := Iff.rfl
@[simp, grind =] theorem mem_setC (v : CounterexampleVertex) : v ∈ setC ↔ ∃ i, v = .c i := Iff.rfl
@[simp, grind =] theorem mem_setPrivA (v : CounterexampleVertex) :
    v ∈ setPrivA ↔ ∃ i b, v = .privA i b := Iff.rfl
@[simp, grind =] theorem mem_setPrivC (v : CounterexampleVertex) :
    v ∈ setPrivC ↔ ∃ i b, v = .privC i b := Iff.rfl
@[simp, grind =] theorem mem_setP (v : CounterexampleVertex) :
    v ∈ setP ↔ (∃ i b, v = .privA i b) ∨ (∃ i b, v = .privC i b) := Iff.rfl
@[simp, grind =] theorem mem_setQ (v : CounterexampleVertex) : v ∈ setQ ↔ ∃ i, v = .q i := Iff.rfl
@[simp, grind =] theorem mem_setR (v : CounterexampleVertex) : v ∈ setR ↔ ∃ i, v = .r i := Iff.rfl
@[simp, grind =] theorem mem_setZ (v : CounterexampleVertex) : v ∈ setZ ↔ ∃ k, v = .z k := Iff.rfl
@[simp, grind =] theorem mem_setU (v : CounterexampleVertex) : v ∈ setU ↔ ∃ k, v = .u k := Iff.rfl
@[simp, grind =] theorem mem_setZPrime (v : CounterexampleVertex) :
    v ∈ setZPrime ↔ v = .q 0 ∨ v = .q 1 ∨ v = .z (some .p13) ∨ v = .z (some .p23) := by
  simp [setZPrime_def]
@[simp, grind =] theorem mem_setUPrime (v : CounterexampleVertex) :
    v ∈ setUPrime ↔ v = .r 0 ∨ v = .r 1 ∨ v = .u (some .p13) ∨ v = .u (some .p23) := by
  simp [setUPrime_def]

theorem setZPrime_subset_setQ_union_setZ : setZPrime ⊆ setQ ∪ setZ := by
  rintro v (rfl | rfl | rfl | rfl) <;> simp
theorem setUPrime_subset_setR_union_setU : setUPrime ⊆ setR ∪ setU := by
  rintro v (rfl | rfl | rfl | rfl) <;> simp

private theorem flip_ext {s t : Set CounterexampleVertex}
    (h : ∀ v, counterexampleFlip v ∈ s ↔ v ∈ t) : counterexampleFlip '' s = t := by
  ext v; simp [counterexampleFlip_involutive.eq_iff, h]
@[simp] theorem image_flip_setA : counterexampleFlip '' setA = setC :=
  flip_ext fun v ↦ by cases v <;> simp
@[simp] theorem image_flip_setC : counterexampleFlip '' setC = setA :=
  flip_ext fun v ↦ by cases v <;> simp
@[simp] theorem image_flip_setQ : counterexampleFlip '' setQ = setR :=
  flip_ext fun v ↦ by cases v <;> simp
@[simp] theorem image_flip_setR : counterexampleFlip '' setR = setQ :=
  flip_ext fun v ↦ by cases v <;> simp
@[simp] theorem image_flip_setZ : counterexampleFlip '' setZ = setU :=
  flip_ext fun v ↦ by cases v <;> simp
@[simp] theorem image_flip_setU : counterexampleFlip '' setU = setZ :=
  flip_ext fun v ↦ by cases v <;> simp
@[simp] theorem image_flip_setZPrime : counterexampleFlip '' setZPrime = setUPrime :=
  flip_ext fun v ↦ by cases v <;> simp
@[simp] theorem image_flip_setUPrime : counterexampleFlip '' setUPrime = setZPrime :=
  flip_ext fun v ↦ by cases v <;> simp
@[simp] theorem image_flip_setP : counterexampleFlip '' setP = setP := by
  ext v; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨i, b, rfl⟩ | ⟨i, b, rfl⟩, rfl⟩ <;>
      [exact Or.inr ⟨i, b, rfl⟩; exact Or.inl ⟨i, b, rfl⟩]
  · rintro (⟨i, b, rfl⟩ | ⟨i, b, rfl⟩) <;>
      [exact ⟨.privC i b, Or.inr ⟨i, b, rfl⟩, rfl⟩; exact ⟨.privA i b, Or.inl ⟨i, b, rfl⟩, rfl⟩]

private theorem ncard_setOf_eq_card {α : Type*} [Fintype α] {f : α → CounterexampleVertex}
    (hf : Function.Injective f) : ({v | ∃ x, v = f x} : Set CounterexampleVertex).ncard =
      Fintype.card α := by
  have h : ({v | ∃ x, v = f x} : Set CounterexampleVertex) = Set.range f := by
    ext v; simp [eq_comm]
  rw [h, Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card]
@[simp] theorem ncard_setA : setA.ncard = 3 :=
  ncard_setOf_eq_card fun _ _ ↦ CounterexampleVertex.a.inj
@[simp] theorem ncard_setC : setC.ncard = 3 :=
  ncard_setOf_eq_card fun _ _ ↦ CounterexampleVertex.c.inj
@[simp] theorem ncard_setQ : setQ.ncard = 3 :=
  ncard_setOf_eq_card fun _ _ ↦ CounterexampleVertex.q.inj
@[simp] theorem ncard_setR : setR.ncard = 3 :=
  ncard_setOf_eq_card fun _ _ ↦ CounterexampleVertex.r.inj
@[simp] theorem ncard_setZ : setZ.ncard = 4 := by
  rw [setZ_def]; simpa using ncard_setOf_eq_card fun _ _ ↦ CounterexampleVertex.z.inj
@[simp] theorem ncard_setU : setU.ncard = 4 := by
  rw [setU_def]; simpa using ncard_setOf_eq_card fun _ _ ↦ CounterexampleVertex.u.inj
@[simp] theorem ncard_setZPrime : setZPrime.ncard = 4 := by
  rw [setZPrime_def]; repeat rw [Set.ncard_insert_of_notMem (by simp)]
  rw [Set.ncard_singleton]
@[simp] theorem ncard_setUPrime : setUPrime.ncard = 4 := by
  rw [← image_flip_setZPrime,
    Set.ncard_image_of_injective _ counterexampleFlip_involutive.injective, ncard_setZPrime]
@[simp] theorem ncard_setPrivA : setPrivA.ncard = 6 := by
  have h : setPrivA = {v | ∃ p : Fin 3 × Fin 2, v = .privA p.1 p.2} := by ext; simp [Prod.exists]
  rw [h]; simpa using ncard_setOf_eq_card (f := fun p : Fin 3 × Fin 2 ↦ .privA p.1 p.2)
    (by rintro ⟨_, _⟩ ⟨_, _⟩ hEq; cases hEq; rfl)
@[simp] theorem ncard_setPrivC : setPrivC.ncard = 6 := by
  have h : setPrivC = {v | ∃ p : Fin 3 × Fin 2, v = .privC p.1 p.2} := by ext; simp [Prod.exists]
  rw [h]; simpa using ncard_setOf_eq_card (f := fun p : Fin 3 × Fin 2 ↦ .privC p.1 p.2)
    (by rintro ⟨_, _⟩ ⟨_, _⟩ hEq; cases hEq; rfl)
@[simp] theorem ncard_setP : setP.ncard = 12 := by
  have hd : Disjoint setPrivA setPrivC := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  rw [setP_def, Set.ncard_union_eq hd, ncard_setPrivA, ncard_setPrivC]

/-- Selection of exactly one private neighbor from each of the six private triangles. -/
def IsPrivateChoice (P₀ : Set CounterexampleVertex) : Prop :=
  P₀ ⊆ setP ∧ (∀ i : Fin 3, (P₀ ∩ {.privA i 0, .privA i 1}).ncard = 1) ∧
    (∀ i : Fin 3, (P₀ ∩ {.privC i 0, .privC i 1}).ncard = 1)
theorem isPrivateChoice_def (P₀ : Set CounterexampleVertex) :
    IsPrivateChoice P₀ = (P₀ ⊆ setP ∧ (∀ i : Fin 3, (P₀ ∩ {.privA i 0, .privA i 1}).ncard = 1) ∧
      (∀ i : Fin 3, (P₀ ∩ {.privC i 0, .privC i 1}).ncard = 1)) := rfl
/-- Explicit private-vertex selection parameterized by `fA, fC : Fin 3 → Fin 2`. -/
def privateChoiceSet (fA fC : Fin 3 → Fin 2) : Set CounterexampleVertex :=
  (Set.range fun i ↦ .privA i (fA i)) ∪ (Set.range fun i ↦ .privC i (fC i))
@[simp] theorem mem_privateChoiceSet {fA fC : Fin 3 → Fin 2} {v : CounterexampleVertex} :
    v ∈ privateChoiceSet fA fC ↔
      (∃ i, .privA i (fA i) = v) ∨ (∃ i, .privC i (fC i) = v) := Iff.rfl

theorem isPrivateChoice_privateChoiceSet (fA fC : Fin 3 → Fin 2) :
    IsPrivateChoice (privateChoiceSet fA fC) := by
  refine ⟨by rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> simp, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hEq : privateChoiceSet fA fC ∩ {.privA i 0, .privA i 1} = {.privA i (fA i)} := by
      ext v; simp only [Set.mem_inter_iff, mem_privateChoiceSet, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨by rintro ⟨⟨j, rfl⟩ | ⟨j, h⟩, h0 | h1⟩ <;>
        [injection h0 with hj _; injection h1 with hj _; (subst h0; cases h); (subst h1; cases h)]
        <;> (subst hj; rfl), ?_⟩
      rintro rfl; refine ⟨Or.inl ⟨i, rfl⟩, ?_⟩; generalize fA i = b; fin_cases b <;> simp
    rw [hEq, Set.ncard_singleton]
  · have hEq : privateChoiceSet fA fC ∩ {.privC i 0, .privC i 1} = {.privC i (fC i)} := by
      ext v; simp only [Set.mem_inter_iff, mem_privateChoiceSet, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨by rintro ⟨⟨j, h⟩ | ⟨j, rfl⟩, h0 | h1⟩ <;>
        [(subst h0; cases h); (subst h1; cases h); injection h0 with hj _; injection h1 with hj _]
        <;> (subst hj; rfl), ?_⟩
      rintro rfl; refine ⟨Or.inr ⟨i, rfl⟩, ?_⟩; generalize fC i = b; fin_cases b <;> simp
    rw [hEq, Set.ncard_singleton]

theorem isPrivateChoice_iff_exists_choice {P₀ : Set CounterexampleVertex} :
    IsPrivateChoice P₀ ↔ ∃ fA fC : Fin 3 → Fin 2, P₀ = privateChoiceSet fA fC := by
  refine ⟨fun ⟨hsub, hA, hC⟩ ↦ ?_, fun ⟨fA, fC, h⟩ ↦ h ▸ isPrivateChoice_privateChoiceSet fA fC⟩
  have hexA : ∀ i, ∃ b, P₀ ∩ {.privA i 0, .privA i 1} = {.privA i b} := fun i ↦ by
    obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp (hA i)
    rcases (hv ▸ Set.mem_singleton v).2 with rfl | rfl <;> [exact ⟨0, hv⟩; exact ⟨1, hv⟩]
  have hexC : ∀ i, ∃ b, P₀ ∩ {.privC i 0, .privC i 1} = {.privC i b} := fun i ↦ by
    obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp (hC i)
    rcases (hv ▸ Set.mem_singleton v).2 with rfl | rfl <;> [exact ⟨0, hv⟩; exact ⟨1, hv⟩]
  choose fA hfA using hexA; choose fC hfC using hexC
  refine ⟨fA, fC, Set.ext fun v ↦ ⟨fun hv ↦ ?_, ?_⟩⟩
  · rcases hsub hv with ⟨i, b, rfl⟩ | ⟨i, b, rfl⟩
    · have hm : .privA i b ∈ P₀ ∩ {.privA i 0, .privA i 1} := ⟨hv, by fin_cases b <;> simp⟩
      rw [hfA i, Set.mem_singleton_iff] at hm; exact Or.inl ⟨i, hm.symm⟩
    · have hm : .privC i b ∈ P₀ ∩ {.privC i 0, .privC i 1} := ⟨hv, by fin_cases b <;> simp⟩
      rw [hfC i, Set.mem_singleton_iff] at hm; exact Or.inr ⟨i, hm.symm⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;>
      [exact ((hfA i).symm ▸ Set.mem_singleton _).1; exact ((hfC i).symm ▸ Set.mem_singleton _).1]

theorem IsPrivateChoice.ncard_eq {P₀ : Set CounterexampleVertex} (h : IsPrivateChoice P₀) :
    P₀.ncard = 6 := by
  obtain ⟨fA, fC, rfl⟩ := isPrivateChoice_iff_exists_choice.mp h
  have hd : Disjoint (Set.range fun i ↦ CounterexampleVertex.privA i (fA i))
      (Set.range fun i ↦ CounterexampleVertex.privC i (fC i)) := by
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨_, hEq⟩; cases hEq
  rw [privateChoiceSet, Set.ncard_union_eq hd,
    Set.ncard_range_of_injective (fun _ _ hEq ↦ (CounterexampleVertex.privA.inj hEq).1),
    Set.ncard_range_of_injective (fun _ _ hEq ↦ (CounterexampleVertex.privC.inj hEq).1),
    Nat.card_fin]
theorem IsPrivateChoice.ncard_inter_setPrivC_eq {P₀ : Set CounterexampleVertex}
    (h : IsPrivateChoice P₀) : (P₀ ∩ setPrivC).ncard = 3 := by
  obtain ⟨fA, fC, rfl⟩ := isPrivateChoice_iff_exists_choice.mp h
  have hEq : privateChoiceSet fA fC ∩ setPrivC = Set.range fun i ↦ .privC i (fC i) := by
    ext v; refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨Or.inr ⟨i, hi⟩, hi ▸ by simp⟩⟩
    rintro ⟨⟨i, rfl⟩ | ⟨i, rfl⟩, hvC⟩ <;> [simp at hvC; exact ⟨i, rfl⟩]
  rw [hEq, Set.ncard_range_of_injective (fun _ _ hEq ↦ (CounterexampleVertex.privC.inj hEq).1),
    Nat.card_fin]
theorem IsPrivateChoice.image_flip {P₀ : Set CounterexampleVertex} (h : IsPrivateChoice P₀) :
    IsPrivateChoice (counterexampleFlip '' P₀) := by
  obtain ⟨fA, fC, rfl⟩ := isPrivateChoice_iff_exists_choice.mp h
  refine isPrivateChoice_iff_exists_choice.mpr ⟨fC, fA, Set.ext fun v ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨w, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩ <;> [exact Or.inr ⟨i, rfl⟩; exact Or.inl ⟨i, rfl⟩]
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;>
      [exact ⟨.privC i (fC i), Or.inr ⟨i, rfl⟩, rfl⟩;
       exact ⟨.privA i (fA i), Or.inl ⟨i, rfl⟩, rfl⟩]

/-- Type A cover: $A \cup C \cup R \cup Z$ with one private neighbor of each support vertex. -/
def IsTypeACover (S : Set CounterexampleVertex) : Prop :=
  ∃ P₀, IsPrivateChoice P₀ ∧ S = setA ∪ setC ∪ setR ∪ setZ ∪ P₀
/-- Type B cover: $A \cup C \cup R \cup Z'$ with one private neighbor of each support vertex. -/
def IsTypeBCover (S : Set CounterexampleVertex) : Prop :=
  ∃ P₀, IsPrivateChoice P₀ ∧ S = setA ∪ setC ∪ setR ∪ setZPrime ∪ P₀
/-- Type C cover: $A \cup C \cup Q \cup U$ with one private neighbor of each support vertex. -/
def IsTypeCCover (S : Set CounterexampleVertex) : Prop :=
  ∃ P₀, IsPrivateChoice P₀ ∧ S = setA ∪ setC ∪ setQ ∪ setU ∪ P₀
/-- Type D cover: $A \cup C \cup Q \cup U'$ with one private neighbor of each support vertex. -/
def IsTypeDCover (S : Set CounterexampleVertex) : Prop :=
  ∃ P₀, IsPrivateChoice P₀ ∧ S = setA ∪ setC ∪ setQ ∪ setUPrime ∪ P₀

theorem isTypeACover_def (S) :
    IsTypeACover S = (∃ P₀, IsPrivateChoice P₀ ∧ S = setA ∪ setC ∪ setR ∪ setZ ∪ P₀) := rfl
theorem isTypeBCover_def (S) :
    IsTypeBCover S = (∃ P₀, IsPrivateChoice P₀ ∧ S = setA ∪ setC ∪ setR ∪ setZPrime ∪ P₀) := rfl
theorem isTypeCCover_def (S) :
    IsTypeCCover S = (∃ P₀, IsPrivateChoice P₀ ∧ S = setA ∪ setC ∪ setQ ∪ setU ∪ P₀) := rfl
theorem isTypeDCover_def (S) :
    IsTypeDCover S = (∃ P₀, IsPrivateChoice P₀ ∧ S = setA ∪ setC ∪ setQ ∪ setUPrime ∪ P₀) := rfl
theorem IsTypeACover.image_flip {S} (h : IsTypeACover S) : IsTypeCCover (counterexampleFlip '' S) :=
  let ⟨_, hp, hS⟩ := h; ⟨_, hp.image_flip, by rw [hS]; simp [Set.image_union, Set.union_comm setC]⟩
theorem IsTypeCCover.image_flip {S} (h : IsTypeCCover S) : IsTypeACover (counterexampleFlip '' S) :=
  let ⟨_, hp, hS⟩ := h; ⟨_, hp.image_flip, by rw [hS]; simp [Set.image_union, Set.union_comm setC]⟩
theorem IsTypeBCover.image_flip {S} (h : IsTypeBCover S) : IsTypeDCover (counterexampleFlip '' S) :=
  let ⟨_, hp, hS⟩ := h; ⟨_, hp.image_flip, by rw [hS]; simp [Set.image_union, Set.union_comm setC]⟩
theorem IsTypeDCover.image_flip {S} (h : IsTypeDCover S) : IsTypeBCover (counterexampleFlip '' S) :=
  let ⟨_, hp, hS⟩ := h; ⟨_, hp.image_flip, by rw [hS]; simp [Set.image_union, Set.union_comm setC]⟩

private theorem ncard_base_cover {M P₀ : Set CounterexampleVertex}
    (hMsub : M ⊆ setQ ∪ setZ) (hMcard : M.ncard = 4) (hP₀ : IsPrivateChoice P₀) :
    (setA ∪ setC ∪ setR ∪ M ∪ P₀).ncard = 19 := by
  have hdAC : Disjoint setA setC := by rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  have hdACR : Disjoint (setA ∪ setC) setR := by
    rw [Set.disjoint_left]; rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) ⟨_, h⟩ <;> cases h
  have hdACRM : Disjoint (setA ∪ setC ∪ setR) M := by
    rw [Set.disjoint_left]; intro v hv hM; rcases hMsub hM with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hv
  have hdAllP : Disjoint (setA ∪ setC ∪ setR ∪ M) P₀ := by
    rw [Set.disjoint_left]; intro v hv hP; have hp := hP₀.1 hP
    rcases hv with hv1 | hM
    · rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at hv1
    · rcases hMsub hM with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hp
  rw [Set.ncard_union_eq hdAllP, Set.ncard_union_eq hdACRM, Set.ncard_union_eq hdACR,
    Set.ncard_union_eq hdAC, ncard_setA, ncard_setC, ncard_setR, hMcard, hP₀.ncard_eq]
theorem IsTypeACover.ncard_eq {S} (h : IsTypeACover S) : S.ncard = 19 :=
  let ⟨_, hP₀, hS⟩ := h; hS ▸ ncard_base_cover Set.subset_union_right ncard_setZ hP₀
theorem IsTypeBCover.ncard_eq {S} (h : IsTypeBCover S) : S.ncard = 19 :=
  let ⟨_, hP₀, hS⟩ := h; hS ▸ ncard_base_cover setZPrime_subset_setQ_union_setZ ncard_setZPrime hP₀
theorem IsTypeCCover.ncard_eq {S} (h : IsTypeCCover S) : S.ncard = 19 := by
  rw [← Set.ncard_image_of_injective S counterexampleFlip_involutive.injective]
  exact h.image_flip.ncard_eq
theorem IsTypeDCover.ncard_eq {S} (h : IsTypeDCover S) : S.ncard = 19 := by
  rw [← Set.ncard_image_of_injective S counterexampleFlip_involutive.injective]
  exact h.image_flip.ncard_eq
theorem IsTypeACover.z_none_mem {S} (h : IsTypeACover S) : .z none ∈ S := by
  obtain ⟨_, _, rfl⟩ := h; simp
theorem IsTypeBCover.z_none_notMem {S} (h : IsTypeBCover S) : .z none ∉ S := by
  obtain ⟨_, hP₀, rfl⟩ := h; rintro ((((h | h) | h) | h) | hP) <;>
    [simp at h; simp at h; simp at h; simp at h; (have := hP₀.1 hP; simp at this)]
theorem IsTypeCCover.z_none_notMem {S} (h : IsTypeCCover S) : .z none ∉ S := by
  obtain ⟨_, hP₀, rfl⟩ := h; rintro ((((h | h) | h) | h) | hP) <;>
    [simp at h; simp at h; simp at h; simp at h; (have := hP₀.1 hP; simp at this)]
theorem IsTypeDCover.z_none_notMem {S} (h : IsTypeDCover S) : .z none ∉ S := by
  obtain ⟨_, hP₀, rfl⟩ := h; rintro ((((h | h) | h) | h) | hP) <;>
    [simp at h; simp at h; simp at h; simp at h; (have := hP₀.1 hP; simp at this)]
theorem IsTypeACover.u_none_notMem {S} (h : IsTypeACover S) : .u none ∉ S :=
  fun hu ↦ h.image_flip.z_none_notMem ⟨.u none, hu, rfl⟩
theorem IsTypeBCover.u_none_notMem {S} (h : IsTypeBCover S) : .u none ∉ S :=
  fun hu ↦ h.image_flip.z_none_notMem ⟨.u none, hu, rfl⟩
theorem IsTypeCCover.u_none_mem {S} (h : IsTypeCCover S) : .u none ∈ S := by
  obtain ⟨_, _, rfl⟩ := h; simp
theorem IsTypeDCover.u_none_notMem {S} (h : IsTypeDCover S) : .u none ∉ S :=
  fun hu ↦ h.image_flip.z_none_notMem ⟨.u none, hu, rfl⟩

/-! ### 5. Private Triangles and Matching Lower Bounds -/

private theorem walk_retract_reachable {V : Type*} {H : SimpleGraph V} {S T : Set V}
    (f : ↥S → ↥T)
    (hf : ∀ x y : ↥S, (H.induce S).Adj x y → f x = f y ∨ (H.induce T).Adj (f x) (f y))
    {x y : ↥S} (p : (H.induce S).Walk x y) : (H.induce T).Reachable (f x) (f y) := by
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons a b c hab _ ih =>
    rcases hf a b hab with heq | hadj <;>
      [exact heq ▸ ih; exact (SimpleGraph.Adj.reachable hadj).trans ih]

private theorem private_triangle_single {H : SimpleGraph CounterexampleVertex}
    {s p₀ p₁ : CounterexampleVertex} (hp01 : p₀ ≠ p₁) (_hs0 : s ≠ p₀) (hs1 : s ≠ p₁)
    (hadj0 : H.Adj s p₀) (hadj01 : H.Adj p₀ p₁)
    (hnb0 : ∀ v, H.Adj p₀ v → v = s ∨ v = p₁) (hnb1 : ∀ v, H.Adj p₁ v → v = s ∨ v = p₀) :
    (∀ S, H.IsVertexCover S → 1 ≤ (S ∩ {p₀, p₁}).ncard) ∧
    (∀ S w, IsConnectedVertexCover H S → w ∈ S → w ≠ p₀ → w ≠ p₁ → s ∈ S) ∧
    (∀ S, IsMinConnectedVertexCover H S → s ∈ S → (S ∩ {p₀, p₁}).ncard = 1) := by
  have hone : ∀ S, H.IsVertexCover S → 1 ≤ (S ∩ {p₀, p₁}).ncard := fun S hvc ↦ by
    refine Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ?_)
    rcases hvc hadj01 with h0 | h1 <;> [exact ⟨p₀, h0, by simp⟩; exact ⟨p₁, h1, by simp⟩]
  refine ⟨hone, fun S w hScvc hwS hwp0 hwp1 ↦ ?_, fun S hSmin hsS ↦ ?_⟩
  · by_contra hs_not
    have hne : (S ∩ {p₀, p₁}).Nonempty := by
      rcases hScvc.isVertexCover hadj01 with h0 | h1 <;>
        [exact ⟨p₀, h0, by simp⟩; exact ⟨p₁, h1, by simp⟩]
    have hdiff : (S \ (S ∩ {p₀, p₁})).Nonempty :=
      ⟨w, hwS, fun hw' ↦ by rcases hw'.2 with rfl | rfl <;> contradiction⟩
    refine not_isConnectedVertexCover_of_closed_subset Set.inter_subset_left hne hdiff ?_ hScvc
    intro u hu v hv huv; rcases hu.2 with rfl | rfl
    · rcases hnb0 v huv with rfl | rfl <;> [exact absurd hv hs_not; exact ⟨hv, by simp⟩]
    · rcases hnb1 v huv with rfl | rfl <;> [exact absurd hv hs_not; exact ⟨hv, by simp⟩]
  · have hScvc := hSmin.isConnectedVertexCover
    have hge1 := hone S hScvc.isVertexCover
    have hle2 : (S ∩ {p₀, p₁}).ncard ≤ 2 :=
      (Set.ncard_le_ncard Set.inter_subset_right).trans (by rw [Set.ncard_pair hp01])
    by_contra hne1
    have hpair_eq : S ∩ {p₀, p₁} = {p₀, p₁} :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by rw [Set.ncard_pair hp01]; omega)
    have hp0S : p₀ ∈ S := (hpair_eq.symm ▸ Set.mem_insert p₀ {p₁}).1
    have hp1S : p₁ ∈ S := (hpair_eq.symm ▸ Set.mem_insert_of_mem p₀ rfl).1
    let T : Set CounterexampleVertex := S \ {p₁}
    have hp0T : p₀ ∈ T := ⟨hp0S, hp01⟩; have hsT : s ∈ T := ⟨hsS, hs1⟩
    have hvcT : H.IsVertexCover T := fun u v huv ↦ by
      by_cases hu1 : u = p₁
      · subst hu1; rcases hnb1 v huv with rfl | rfl <;> [exact Or.inr hsT; exact Or.inr hp0T]
      · by_cases hv1 : v = p₁
        · subst hv1; rcases hnb1 u huv.symm with rfl | rfl <;> [exact Or.inl hsT; exact Or.inl hp0T]
        · rcases hScvc.isVertexCover huv with huS | hvS <;>
            [exact Or.inl ⟨huS, hu1⟩; exact Or.inr ⟨hvS, hv1⟩]
    let f : ↥S → ↥T := fun x ↦ if hx : x.1 = p₁ then ⟨p₀, hp0T⟩ else ⟨x.1, x.2, hx⟩
    have hf_step : ∀ x y : ↥S, (H.induce S).Adj x y →
        f x = f y ∨ (H.induce T).Adj (f x) (f y) := fun x y hxy ↦ by
      by_cases hx1 : x.1 = p₁
      · have hy1 : y.1 ≠ p₁ := fun hy1 ↦ hxy.ne (Subtype.ext (hx1.trans hy1.symm))
        simp only [f, hx1, hy1, ↓reduceDIte]
        rcases hnb1 y.1 (hx1 ▸ hxy) with hy_eq | hy_eq
        · right; change H.Adj p₀ y.1; rw [hy_eq]; exact hadj0.symm
        · left; exact Subtype.ext hy_eq.symm
      · by_cases hy1 : y.1 = p₁
        · simp only [f, hx1, hy1, ↓reduceDIte]
          rcases hnb1 x.1 (hy1 ▸ hxy.symm) with hx_eq | hx_eq
          · right; change H.Adj x.1 p₀; rw [hx_eq]; exact hadj0
          · left; exact Subtype.ext hx_eq
        · simp only [f, hx1, hy1, ↓reduceDIte]; exact Or.inr hxy
    have hpreT : (H.induce T).Preconnected := fun x y ↦ by
      obtain ⟨p⟩ := hScvc.connected ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
      have hfx : f ⟨x.1, x.2.1⟩ = x := by have hne : x.1 ≠ p₁ := x.2.2; simp [f, hne]
      have hfy : f ⟨y.1, y.2.1⟩ = y := by have hne : y.1 ≠ p₁ := y.2.2; simp [f, hne]
      simpa [hfx, hfy] using walk_retract_reachable f hf_step p
    have hle := hSmin.encard_le ⟨hvcT, @SimpleGraph.Connected.mk _ _ hpreT ⟨⟨s, hsT⟩⟩⟩
    rw [← S.toFinite.cast_ncard_eq, ← T.toFinite.cast_ncard_eq, Nat.cast_le,
      Set.ncard_sdiff_singleton_of_mem hp1S] at hle
    have hpos : 1 ≤ S.ncard := by
      simpa using Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hp1S)
    omega

/-- Reusable private-triangle cut and minimality theorem for subgraphs `H ≤ counterexampleGraph`
retaining all 18 private-triangle edges and at least one edge disjoint from `setP`. -/
theorem private_triangle_cut_and_min {H : SimpleGraph CounterexampleVertex}
    (hH_le : H ≤ counterexampleGraph)
    (hH_privA : ∀ i : Fin 3, (∀ b : Fin 2, H.Adj (.a i) (.privA i b)) ∧
      H.Adj (.privA i 0) (.privA i 1))
    (hH_privC : ∀ i : Fin 3, (∀ b : Fin 2, H.Adj (.c i) (.privC i b)) ∧
      H.Adj (.privC i 0) (.privC i 1))
    {w₁ w₂ : CounterexampleVertex} (hw₁ : w₁ ∉ setP) (hw₂ : w₂ ∉ setP) (hw_adj : H.Adj w₁ w₂) :
    (∀ S, H.IsVertexCover S →
      (∀ i : Fin 3, 1 ≤ (S ∩ {.privA i 0, .privA i 1}).ncard) ∧
      (∀ i : Fin 3, 1 ≤ (S ∩ {.privC i 0, .privC i 1}).ncard)) ∧
    (∀ S, IsConnectedVertexCover H S → setA ∪ setC ⊆ S) ∧
    (∀ S, IsMinConnectedVertexCover H S → setA ∪ setC ⊆ S ∧ IsPrivateChoice (S ∩ setP)) := by
  have hnbA : ∀ (i : Fin 3) (b : Fin 2) (v : CounterexampleVertex),
      H.Adj (.privA i b) v → v = .a i ∨ v = .privA i (1 - b) := fun i b v h ↦ by
    rcases (counterexampleGraph_adj_privA_iff i b v).mp (hH_le h) with rfl | ⟨b', hb', rfl⟩
    · exact Or.inl rfl
    · fin_cases b <;> fin_cases b' <;> first | exact absurd rfl hb' | exact Or.inr rfl
  have hnbC : ∀ (i : Fin 3) (b : Fin 2) (v : CounterexampleVertex),
      H.Adj (.privC i b) v → v = .c i ∨ v = .privC i (1 - b) := fun i b v h ↦ by
    rcases (counterexampleGraph_adj_privC_iff i b v).mp (hH_le h) with rfl | ⟨b', hb', rfl⟩
    · exact Or.inl rfl
    · fin_cases b <;> fin_cases b' <;> first | exact absurd rfl hb' | exact Or.inr rfl
  have htriA := fun i : Fin 3 ↦
    private_triangle_single (s := .a i) (p₀ := .privA i 0) (p₁ := .privA i 1)
      (by simp) (by simp) (by simp) ((hH_privA i).1 0) (hH_privA i).2 (hnbA i 0) (hnbA i 1)
  have htriC := fun i : Fin 3 ↦
    private_triangle_single (s := .c i) (p₀ := .privC i 0) (p₁ := .privC i 1)
      (by simp) (by simp) (by simp) ((hH_privC i).1 0) (hH_privC i).2 (hnbC i 0) (hnbC i 1)
  have hAC : ∀ S, IsConnectedVertexCover H S → setA ∪ setC ⊆ S := fun S hScvc ↦ by
    obtain ⟨w, hwS, hwP⟩ : ∃ w ∈ S, w ∉ setP := by
      rcases hScvc.isVertexCover hw_adj with h1 | h2 <;> [exact ⟨w₁, h1, hw₁⟩; exact ⟨w₂, h2, hw₂⟩]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (htriA i).2.1 S w hScvc hwS (fun h ↦ hwP (h ▸ by simp)) (fun h ↦ hwP (h ▸ by simp))
    · exact (htriC i).2.1 S w hScvc hwS (fun h ↦ hwP (h ▸ by simp)) (fun h ↦ hwP (h ▸ by simp))
  refine ⟨fun S hvc ↦ ⟨fun i ↦ (htriA i).1 S hvc, fun i ↦ (htriC i).1 S hvc⟩,
    hAC, fun S hSmin ↦ ?_⟩
  have hsubAC := hAC S hSmin.isConnectedVertexCover
  refine ⟨hsubAC, Set.inter_subset_right, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hEq : (S ∩ setP) ∩ {.privA i 0, .privA i 1} = S ∩ {.privA i 0, .privA i 1} := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨hvS, _⟩, hv2⟩ ↦ ⟨hvS, hv2⟩,
        fun ⟨hvS, hv2⟩ ↦ ⟨⟨hvS, by rcases hv2 with rfl | rfl <;> simp⟩, hv2⟩⟩
    rw [hEq]; exact (htriA i).2.2 S hSmin (hsubAC (Or.inl ⟨i, rfl⟩))
  · have hEq : (S ∩ setP) ∩ {.privC i 0, .privC i 1} = S ∩ {.privC i 0, .privC i 1} := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨hvS, _⟩, hv2⟩ ↦ ⟨hvS, hv2⟩,
        fun ⟨hvS, hv2⟩ ↦ ⟨⟨hvS, by rcases hv2 with rfl | rfl <;> simp⟩, hv2⟩⟩
    rw [hEq]; exact (htriC i).2.2 S hSmin (hsubAC (Or.inr ⟨i, rfl⟩))

/-- Every connected vertex cover of `counterexampleGraph` contains `setA ∪ setC`. -/
theorem setA_union_setC_subset_of_isConnectedVertexCover {S : Set CounterexampleVertex}
    (hS : IsConnectedVertexCover counterexampleGraph S) : setA ∪ setC ⊆ S :=
  (private_triangle_cut_and_min le_rfl (by simp) (by simp)
    (w₁ := .q 0) (w₂ := .z (some .p12)) (by simp) (by simp) (by simp)).2.1 S hS
/-- Every vertex cover of `counterexampleGraph` contains at least one private neighbor of each
support vertex. -/
theorem one_le_ncard_private_pair_of_isVertexCover {S : Set CounterexampleVertex}
    (hS : counterexampleGraph.IsVertexCover S) :
    (∀ i : Fin 3, 1 ≤ (S ∩ {.privA i 0, .privA i 1}).ncard) ∧
    (∀ i : Fin 3, 1 ≤ (S ∩ {.privC i 0, .privC i 1}).ncard) :=
  (private_triangle_cut_and_min le_rfl (by simp) (by simp)
    (w₁ := .q 0) (w₂ := .z (some .p12)) (by simp) (by simp) (by simp)).1 S hS
/-- Every minimum connected vertex cover of `counterexampleGraph` contains `setA ∪ setC` and
selects exactly one private neighbor from each private triangle. -/
theorem isPrivateChoice_inter_setP_of_isMinConnectedVertexCover {S : Set CounterexampleVertex}
    (hS : IsMinConnectedVertexCover counterexampleGraph S) :
    setA ∪ setC ⊆ S ∧ IsPrivateChoice (S ∩ setP) :=
  (private_triangle_cut_and_min le_rfl (by simp) (by simp)
    (w₁ := .q 0) (w₂ := .z (some .p12)) (by simp) (by simp) (by simp)).2.2 S hS

private theorem three_le_ncard_inter_of_matching3 {H : SimpleGraph CounterexampleVertex}
    {u₀ v₀ u₁ v₁ u₂ v₂ : CounterexampleVertex} {U : Set CounterexampleVertex}
    (hm0 : H.Adj u₀ v₀) (hm1 : H.Adj u₁ v₁) (hm2 : H.Adj u₂ v₂)
    (hd01 : Disjoint ({u₀, v₀} : Set CounterexampleVertex) {u₁, v₁})
    (hd02 : Disjoint ({u₀, v₀} : Set CounterexampleVertex) {u₂, v₂})
    (hd12 : Disjoint ({u₁, v₁} : Set CounterexampleVertex) {u₂, v₂})
    (hU : ({u₀, v₀} ∪ {u₁, v₁}) ∪ {u₂, v₂} ⊆ U)
    {S : Set CounterexampleVertex} (hvc : H.IsVertexCover S) : 3 ≤ (S ∩ U).ncard := by
  have hcov : ∀ {a b}, H.Adj a b → 1 ≤ (S ∩ {a, b}).ncard := fun {a b} hab ↦ by
    refine Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ?_)
    rcases hvc hab with h | h <;> [exact ⟨a, h, by simp⟩; exact ⟨b, h, by simp⟩]
  have h0 := hcov hm0; have h1 := hcov hm1; have h2 := hcov hm2
  have hd01' : Disjoint (S ∩ {u₀, v₀}) (S ∩ {u₁, v₁}) :=
    hd01.mono Set.inter_subset_right Set.inter_subset_right
  have hd012' : Disjoint ((S ∩ {u₀, v₀}) ∪ (S ∩ {u₁, v₁})) (S ∩ {u₂, v₂}) :=
    Set.disjoint_union_left.mpr ⟨hd02.mono Set.inter_subset_right Set.inter_subset_right,
      hd12.mono Set.inter_subset_right Set.inter_subset_right⟩
  have hsub : ((S ∩ {u₀, v₀}) ∪ (S ∩ {u₁, v₁})) ∪ (S ∩ {u₂, v₂}) ⊆ S ∩ U := by
    rintro x ((⟨hxS, hx⟩ | ⟨hxS, hx⟩) | ⟨hxS, hx⟩) <;>
      [exact ⟨hxS, hU (Or.inl (Or.inl hx))⟩; exact ⟨hxS, hU (Or.inl (Or.inr hx))⟩;
        exact ⟨hxS, hU (Or.inr hx)⟩]
  refine (?_ : 3 ≤ (((S ∩ {u₀, v₀}) ∪ (S ∩ {u₁, v₁})) ∪ (S ∩ {u₂, v₂})).ncard).trans
    (Set.ncard_le_ncard hsub)
  rw [Set.ncard_union_eq hd012', Set.ncard_union_eq hd01']; omega

/-- Reusable 3-matching lower bound on `setQ ∪ setZ`. -/
theorem three_le_ncard_inter_setQ_union_setZ_of_adj {H : SimpleGraph CounterexampleVertex}
    (hm0 : H.Adj (.q 0) (.z (some .p12))) (hm1 : H.Adj (.q 1) (.z (some .p23)))
    (hm2 : H.Adj (.q 2) (.z (some .p13))) {S : Set CounterexampleVertex}
    (hvc : H.IsVertexCover S) : 3 ≤ (S ∩ (setQ ∪ setZ)).ncard :=
  three_le_ncard_inter_of_matching3 hm0 hm1 hm2
    (by simp [Set.disjoint_left]) (by simp [Set.disjoint_left]) (by simp [Set.disjoint_left])
    (by rintro v ((h | h) | h) <;> rcases h with rfl | rfl <;> simp) hvc
/-- Every vertex cover of `counterexampleGraph` contains at least 3 vertices in `setQ ∪ setZ`. -/
theorem three_le_ncard_inter_setQ_union_setZ {S : Set CounterexampleVertex}
    (hvc : counterexampleGraph.IsVertexCover S) : 3 ≤ (S ∩ (setQ ∪ setZ)).ncard :=
  three_le_ncard_inter_setQ_union_setZ_of_adj (by simp) (by simp) (by simp) hvc
/-- Reusable 3-matching lower bound on `setR ∪ setU`. -/
theorem three_le_ncard_inter_setR_union_setU_of_adj {H : SimpleGraph CounterexampleVertex}
    (hm0 : H.Adj (.r 0) (.u (some .p12))) (hm1 : H.Adj (.r 1) (.u (some .p23)))
    (hm2 : H.Adj (.r 2) (.u (some .p13))) {S : Set CounterexampleVertex}
    (hvc : H.IsVertexCover S) : 3 ≤ (S ∩ (setR ∪ setU)).ncard :=
  three_le_ncard_inter_of_matching3 hm0 hm1 hm2
    (by simp [Set.disjoint_left]) (by simp [Set.disjoint_left]) (by simp [Set.disjoint_left])
    (by rintro v ((h | h) | h) <;> rcases h with rfl | rfl <;> simp) hvc
/-- Every vertex cover of `counterexampleGraph` contains at least 3 vertices in `setR ∪ setU`. -/
theorem three_le_ncard_inter_setR_union_setU {S : Set CounterexampleVertex}
    (hvc : counterexampleGraph.IsVertexCover S) : 3 ≤ (S ∩ (setR ∪ setU)).ncard :=
  three_le_ncard_inter_setR_union_setU_of_adj (by simp) (by simp) (by simp) hvc

/-! ### 6. Vertex Covers of Size 3 and 4 on $G[Q \cup Z]$ and $G[R \cup U]$ -/

private theorem induce_setQ_union_setZ_bipartite {u v : CounterexampleVertex}
    (hu : u ∈ setQ ∪ setZ) (hv : v ∈ setQ ∪ setZ) (hadj : counterexampleGraph.Adj u v) :
    (u ∈ setQ ∧ v ∈ setZ) ∨ (u ∈ setZ ∧ v ∈ setQ) := by
  rcases hu with ⟨i, rfl⟩ | ⟨k₁, rfl⟩ <;> rcases hv with ⟨j, rfl⟩ | ⟨k₂, rfl⟩
  · simp [counterexampleGraph_adj_def, counterexampleAdj] at hadj
  · exact Or.inl ⟨⟨i, rfl⟩, ⟨k₂, rfl⟩⟩
  · exact Or.inr ⟨⟨k₁, rfl⟩, ⟨j, rfl⟩⟩
  · simp [counterexampleGraph_adj_def, counterexampleAdj] at hadj

private theorem isVertexCover_induce_of_isVertexCover {U S : Set CounterexampleVertex}
    (hvc : counterexampleGraph.IsVertexCover S) :
    (counterexampleGraph.induce U).IsVertexCover (Subtype.val ⁻¹' (S ∩ U)) := fun x y hadj ↦ by
  rcases hvc hadj with hx | hy <;> [exact Or.inl ⟨hx, x.2⟩; exact Or.inr ⟨hy, y.2⟩]

private theorem z_neighbors_of_q0_notMem {S : Set CounterexampleVertex}
    (hvc : (counterexampleGraph.induce (setQ ∪ setZ)).IsVertexCover (Subtype.val ⁻¹' S))
    (hq0 : .q 0 ∉ S) :
    ({.z none, .z (some .p12), .z (some .p13)} : Set CounterexampleVertex) ⊆ S := by
  have hcov : ∀ k, counterexampleGraph.Adj (.q 0) (.z k) → .z k ∈ S := fun k h ↦
    (hvc (v := ⟨.q 0, by simp⟩) (w := ⟨.z k, by simp⟩) h).resolve_left hq0
  rintro v (rfl | rfl | rfl) <;> exact hcov _ (by simp)
private theorem z_neighbors_of_q1_notMem {S : Set CounterexampleVertex}
    (hvc : (counterexampleGraph.induce (setQ ∪ setZ)).IsVertexCover (Subtype.val ⁻¹' S))
    (hq1 : .q 1 ∉ S) :
    ({.z none, .z (some .p12), .z (some .p23)} : Set CounterexampleVertex) ⊆ S := by
  have hcov : ∀ k, counterexampleGraph.Adj (.q 1) (.z k) → .z k ∈ S := fun k h ↦
    (hvc (v := ⟨.q 1, by simp⟩) (w := ⟨.z k, by simp⟩) h).resolve_left hq1
  rintro v (rfl | rfl | rfl) <;> exact hcov _ (by simp)

/-- The unique vertex cover of $G[Q \cup Z]$ of cardinality 3 is $Q$. -/
theorem induce_setQ_union_setZ_isVertexCover_ncard_three_iff {S : Set CounterexampleVertex} :
    S ⊆ setQ ∪ setZ ∧
      (counterexampleGraph.induce (setQ ∪ setZ)).IsVertexCover (Subtype.val ⁻¹' S) ∧
      S.ncard = 3 ↔ S = setQ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hvc, hcard⟩
    have hcov : ∀ u ∈ setQ ∪ setZ, ∀ v ∈ setQ ∪ setZ, counterexampleGraph.Adj u v →
        u ∈ S ∨ v ∈ S := fun u hu v hv hadj ↦ hvc (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) hadj
    have hq0 : .q 0 ∈ S := by
      by_contra hq0
      have hEq := Set.eq_of_subset_of_ncard_le (z_neighbors_of_q0_notMem hvc hq0) (by simp [hcard])
      rcases hcov (.q 1) (by simp) (.z (some .p23)) (by simp) (by simp) with h | h <;>
        (rw [← hEq] at h; simp at h)
    have hq1 : .q 1 ∈ S := by
      by_contra hq1
      have hEq := Set.eq_of_subset_of_ncard_le (z_neighbors_of_q1_notMem hvc hq1) (by simp [hcard])
      rcases hcov (.q 2) (by simp) (.z (some .p13)) (by simp) (by simp) with h | h <;>
        (rw [← hEq] at h; simp at h)
    have hq2 : .q 2 ∈ S := by
      by_contra hq2
      have hz13 : .z (some .p13) ∈ S := (hcov _ (by simp) _ (by simp) (by simp)).resolve_left hq2
      have hz23 : .z (some .p23) ∈ S := (hcov _ (by simp) _ (by simp) (by simp)).resolve_left hq2
      have hsub : setZPrime ⊆ S := by rintro v (rfl | rfl | rfl | rfl) <;> assumption
      have hle := Set.ncard_le_ncard hsub; rw [ncard_setZPrime, hcard] at hle; omega
    have hQsub : setQ ⊆ S := by rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
    exact (Set.eq_of_subset_of_ncard_le hQsub (by simp [hcard])).symm
  · rintro rfl; refine ⟨Set.subset_union_left, fun x y hadj ↦ ?_, ncard_setQ⟩
    rcases induce_setQ_union_setZ_bipartite x.2 y.2 hadj with ⟨hx, _⟩ | ⟨_, hy⟩ <;>
      [exact Or.inl hx; exact Or.inr hy]

private theorem induce_flip_isVertexCover_iff {S : Set CounterexampleVertex} :
    (counterexampleGraph.induce (setR ∪ setU)).IsVertexCover (Subtype.val ⁻¹' S) ↔
      (counterexampleGraph.induce (setQ ∪ setZ)).IsVertexCover
        (Subtype.val ⁻¹' (counterexampleFlip '' S)) := by
  have hRU : ∀ v ∈ setQ ∪ setZ, counterexampleFlip v ∈ setR ∪ setU := by
    rintro _ (⟨i, rfl⟩ | ⟨k, rfl⟩) <;> simp
  have hQZ : ∀ v ∈ setR ∪ setU, counterexampleFlip v ∈ setQ ∪ setZ := by
    rintro _ (⟨i, rfl⟩ | ⟨k, rfl⟩) <;> simp
  refine ⟨fun h x y hadj ↦ ?_, fun h x y hadj ↦ ?_⟩
  · rcases h (v := ⟨_, hRU _ x.2⟩) (w := ⟨_, hRU _ y.2⟩)
      (counterexampleFlipIso.map_rel_iff.mpr hadj) with hxS | hyS
    · exact Or.inl ⟨_, hxS, counterexampleFlip_flip x.1⟩
    · exact Or.inr ⟨_, hyS, counterexampleFlip_flip y.1⟩
  · change x.1 ∈ S ∨ y.1 ∈ S
    rcases h (v := ⟨_, hQZ _ x.2⟩) (w := ⟨_, hQZ _ y.2⟩)
      (counterexampleFlipIso.map_rel_iff.mpr hadj) with ⟨w, hwS, hwEq⟩ | ⟨w, hwS, hwEq⟩
    · exact Or.inl (counterexampleFlip_involutive.injective hwEq ▸ hwS)
    · exact Or.inr (counterexampleFlip_involutive.injective hwEq ▸ hwS)

private theorem subset_setR_union_setU_iff_flip {S : Set CounterexampleVertex} :
    S ⊆ setR ∪ setU ↔ counterexampleFlip '' S ⊆ setQ ∪ setZ := by
  refine ⟨?_, fun h w hw ↦ ?_⟩
  · rintro h _ ⟨w, hw, rfl⟩; rcases h hw with ⟨i, rfl⟩ | ⟨k, rfl⟩ <;> simp
  · rcases h (Set.mem_image_of_mem counterexampleFlip hw) with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨i, by simpa using congrArg counterexampleFlip hi⟩
    · exact Or.inr ⟨k, by simpa using congrArg counterexampleFlip hk⟩

/-- The unique vertex cover of $G[R \cup U]$ of cardinality 3 is $R$. -/
theorem induce_setR_union_setU_isVertexCover_ncard_three_iff {S : Set CounterexampleVertex} :
    S ⊆ setR ∪ setU ∧
      (counterexampleGraph.induce (setR ∪ setU)).IsVertexCover (Subtype.val ⁻¹' S) ∧
      S.ncard = 3 ↔ S = setR := by
  rw [subset_setR_union_setU_iff_flip, induce_flip_isVertexCover_iff,
    ← Set.ncard_image_of_injective S counterexampleFlip_involutive.injective,
    induce_setQ_union_setZ_isVertexCover_ncard_three_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, image_flip_setR]⟩
  simpa [Set.image_image, image_flip_setQ] using congrArg (counterexampleFlip '' ·) h

/-- Classification of vertex covers of $G[Q \cup Z]$ of cardinality 4: $Q \cup \{z\}$ ($z \in Z$),
$Z$, and $Z'$. -/
theorem induce_setQ_union_setZ_isVertexCover_ncard_four_iff {S : Set CounterexampleVertex} :
    S ⊆ setQ ∪ setZ ∧
      (counterexampleGraph.induce (setQ ∪ setZ)).IsVertexCover (Subtype.val ⁻¹' S) ∧
      S.ncard = 4 ↔
      (∃ z ∈ setZ, S = setQ ∪ {z}) ∨ S = setZ ∨ S = setZPrime := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hsub, hvc, hcard⟩
    have hcov : ∀ u ∈ setQ ∪ setZ, ∀ v ∈ setQ ∪ setZ, counterexampleGraph.Adj u v →
        u ∈ S ∨ v ∈ S := fun u hu v hv hadj ↦ hvc (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) hadj
    by_cases hQ : setQ ⊆ S
    · obtain ⟨z, hzEq⟩ := Set.ncard_eq_one.mp
        (show (S \ setQ).ncard = 1 by rw [Set.ncard_sdiff hQ, hcard, ncard_setQ])
      have hz_mem : z ∈ S \ setQ := hzEq ▸ Set.mem_singleton z
      refine Or.inl ⟨z, (hsub hz_mem.1).resolve_left hz_mem.2, ?_⟩
      rw [← hzEq, Set.union_sdiff_self, Set.union_eq_right.mpr hQ]
    · by_cases hq2 : .q 2 ∈ S
      · exfalso
        have hnot01 : .q 0 ∉ S ∨ .q 1 ∉ S := by
          by_contra! h01; apply hQ; rintro _ ⟨i, rfl⟩
          fin_cases i <;> [exact h01.1; exact h01.2; exact hq2]
        rcases hnot01 with hq0 | hq1
        · have hEq := Set.eq_of_subset_of_ncard_le
            (Set.insert_subset hq2 (z_neighbors_of_q0_notMem hvc hq0)) (by simp [hcard])
          rcases hcov (.q 1) (by simp) (.z (some .p23)) (by simp) (by simp) with h | h <;>
            (rw [← hEq] at h; simp at h)
        · have hEq := Set.eq_of_subset_of_ncard_le
            (Set.insert_subset hq2 (z_neighbors_of_q1_notMem hvc hq1)) (by simp [hcard])
          rcases hcov (.q 0) (by simp) (.z (some .p13)) (by simp) (by simp) with h | h <;>
            (rw [← hEq] at h; simp at h)
      · have hz13 : .z (some .p13) ∈ S := (hcov _ (by simp) _ (by simp) (by simp)).resolve_left hq2
        have hz23 : .z (some .p23) ∈ S := (hcov _ (by simp) _ (by simp) (by simp)).resolve_left hq2
        by_cases hZ : setZ ⊆ S
        · exact Or.inr (Or.inl (Set.eq_of_subset_of_ncard_le hZ (by simp [hcard])).symm)
        · have hnotZ012 : .z none ∉ S ∨ .z (some .p12) ∉ S := by
            by_contra! hboth; apply hZ; rintro _ ⟨_ | (_ | _ | _), rfl⟩ <;>
              [exact hboth.1; exact hboth.2; exact hz23; exact hz13]
          have hq01 : .q 0 ∈ S ∧ .q 1 ∈ S := by
            rcases hnotZ012 with hz0 | hz12
            · exact ⟨(hcov _ (by simp) _ (by simp) (by simp)).resolve_right hz0,
                (hcov _ (by simp) _ (by simp) (by simp)).resolve_right hz0⟩
            · exact ⟨(hcov _ (by simp) _ (by simp) (by simp)).resolve_right hz12,
                (hcov _ (by simp) _ (by simp) (by simp)).resolve_right hz12⟩
          have hZPsub : setZPrime ⊆ S := by
            rintro v (rfl | rfl | rfl | rfl) <;>
              [exact hq01.1; exact hq01.2; exact hz13; exact hz23]
          exact Or.inr (Or.inr (Set.eq_of_subset_of_ncard_le hZPsub (by simp [hcard])).symm)
  · rintro (⟨z, hzZ, rfl⟩ | rfl | rfl)
    · have hz_notQ : z ∉ setQ := by rcases hzZ with ⟨k, rfl⟩; simp
      refine ⟨Set.union_subset Set.subset_union_left
          (Set.singleton_subset_iff.mpr (Or.inr hzZ)), fun x y hadj ↦ ?_,
        by rw [Set.union_singleton, Set.ncard_insert_of_notMem hz_notQ, ncard_setQ]⟩
      rcases induce_setQ_union_setZ_bipartite x.2 y.2 hadj with ⟨hx, _⟩ | ⟨_, hy⟩ <;>
        [exact Or.inl (Or.inl hx); exact Or.inr (Or.inl hy)]
    · refine ⟨Set.subset_union_right, fun x y hadj ↦ ?_, ncard_setZ⟩
      rcases induce_setQ_union_setZ_bipartite x.2 y.2 hadj with ⟨_, hy⟩ | ⟨hx, _⟩ <;>
        [exact Or.inr hy; exact Or.inl hx]
    · refine ⟨setZPrime_subset_setQ_union_setZ, fun x y hadj ↦ ?_, ncard_setZPrime⟩
      have hcheck : ∀ i : Fin 3, ∀ k : Option PairIdx,
          counterexampleGraph.Adj (.q i) (.z k) → .q i ∈ setZPrime ∨ .z k ∈ setZPrime := by
        intro i k hqz; fin_cases i <;> [exact Or.inl (by simp); exact Or.inl (by simp);
          (rcases k with _ | (_ | _ | _) <;>
            [simp at hqz; simp at hqz; exact Or.inr (by simp); exact Or.inr (by simp)])]
      change x.1 ∈ setZPrime ∨ y.1 ∈ setZPrime
      have hadjG : counterexampleGraph.Adj x.1 y.1 := hadj
      rcases induce_setQ_union_setZ_bipartite x.2 y.2 hadjG with
        ⟨⟨i, hxi⟩, ⟨k, hyk⟩⟩ | ⟨⟨k, hxk⟩, ⟨i, hyi⟩⟩
      · rw [hxi, hyk] at hadjG ⊢; exact hcheck i k hadjG
      · rw [hxk, hyi] at hadjG ⊢; exact (hcheck i k hadjG.symm).symm

/-- Classification of vertex covers of $G[R \cup U]$ of cardinality 4: $R \cup \{u\}$ ($u \in U$),
$U$, and $U'$. -/
theorem induce_setR_union_setU_isVertexCover_ncard_four_iff {S : Set CounterexampleVertex} :
    S ⊆ setR ∪ setU ∧
      (counterexampleGraph.induce (setR ∪ setU)).IsVertexCover (Subtype.val ⁻¹' S) ∧
      S.ncard = 4 ↔
      (∃ u ∈ setU, S = setR ∪ {u}) ∨ S = setU ∨ S = setUPrime := by
  rw [subset_setR_union_setU_iff_flip, induce_flip_isVertexCover_iff,
    ← Set.ncard_image_of_injective S counterexampleFlip_involutive.injective,
    induce_setQ_union_setZ_isVertexCover_ncard_four_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨z, ⟨k, rfl⟩, hEq⟩ | hEq | hEq)
    · exact Or.inl ⟨.u k, ⟨k, rfl⟩, by
        simpa [Set.image_image, Set.image_union] using congrArg (counterexampleFlip '' ·) hEq⟩
    · exact Or.inr (Or.inl (by
        simpa [Set.image_image] using congrArg (counterexampleFlip '' ·) hEq))
    · exact Or.inr (Or.inr (by
        simpa [Set.image_image] using congrArg (counterexampleFlip '' ·) hEq))
  · rintro (⟨u, ⟨k, rfl⟩, rfl⟩ | rfl | rfl)
    · exact Or.inl ⟨.z k, ⟨k, rfl⟩, by rw [Set.image_union, image_flip_setR, Set.image_singleton,
        counterexampleFlip_u]⟩
    · exact Or.inr (Or.inl image_flip_setU)
    · exact Or.inr (Or.inr image_flip_setUPrime)

/-! ### 7. Connected Vertex Cover Number and Minimum Cover Classification -/

private def inSlice (i : Fin 3) : CounterexampleVertex → Bool
  | .a j | .c j | .q j | .r j | .privA j _ | .privC j _ => decide (j = i)
  | .z _ | .u _ => false

private theorem inSlice_adj_check :
    ∀ (i : Fin 3) (s₁ s₂ : CounterexampleVertex.SumRep),
      inSlice i (CounterexampleVertex.equivSum.symm s₁) = true →
      counterexampleAdj (CounterexampleVertex.equivSum.symm s₁)
        (CounterexampleVertex.equivSum.symm s₂) = true →
      (match CounterexampleVertex.equivSum.symm s₂ with
        | .z k => counterexampleAdj (.q i) (.z k)
        | .u k => counterexampleAdj (.r i) (.u k)
        | v => inSlice i v) = true := by
  decide

/-- Reusable slice-disconnection criterion: if a vertex set `S` contains `.a i` and `.a (i + 1)`
but none of the `Z`-neighbors of `.q i` nor `U`-neighbors of `.r i` in `counterexampleGraph`, then
`(H.induce S)` is disconnected for every subgraph `H ≤ counterexampleGraph`. -/
theorem not_connected_induce_of_isolated_slice {H : SimpleGraph CounterexampleVertex}
    (hH : H ≤ counterexampleGraph) {S : Set CounterexampleVertex} (i : Fin 3)
    (hai : .a i ∈ S) (haj : .a (i + 1) ∈ S)
    (hZ : ∀ k, counterexampleGraph.Adj (.q i) (.z k) → .z k ∉ S)
    (hU : ∀ k, counterexampleGraph.Adj (.r i) (.u k) → .u k ∉ S) :
    ¬(H.induce S).Connected := by
  let S' := {v ∈ S | inSlice i v = true}
  have hne_i : inSlice i (.a (i + 1)) = false := by fin_cases i <;> decide
  refine not_connected_induce_of_closed_subset (S' := S') (fun _ h ↦ h.1)
    ⟨.a i, hai, by simp [inSlice]⟩
    ⟨.a (i + 1), haj, fun h ↦ Bool.false_ne_true (hne_i ▸ h.2)⟩ fun u hu v hvS huv ↦ ⟨hvS, ?_⟩
  have hchk := inSlice_adj_check i (CounterexampleVertex.equivSum u)
    (CounterexampleVertex.equivSum v) (by simpa using hu.2) (by simpa [adj_iff] using hH huv)
  rw [CounterexampleVertex.equivSum.symm_apply_apply] at hchk
  cases v with
  | z k => exact False.elim (hZ k hchk hvS)
  | u k => exact False.elim (hU k hchk hvS)
  | _ => exact hchk
/-- The size-18 vertex cover `setA ∪ setC ∪ setQ ∪ setR ∪ P₀` is disconnected in subgraphs `H`. -/
theorem not_connected_induce_setQ_setR {H : SimpleGraph CounterexampleVertex}
    (hH : H ≤ counterexampleGraph) {P₀ : Set CounterexampleVertex} (hP₀ : P₀ ⊆ setP) :
    ¬(H.induce (setA ∪ setC ∪ setQ ∪ setR ∪ P₀)).Connected :=
  not_connected_induce_of_isolated_slice hH 0 (by simp) (by simp)
    (fun k _ hm ↦ by rcases hm with ((((h | h) | h) | h) | hP) <;>
      [simp at h; simp at h; simp at h; simp at h; (have := hP₀ hP; simp at this)])
    (fun k _ hm ↦ by rcases hm with ((((h | h) | h) | h) | hP) <;>
      [simp at h; simp at h; simp at h; simp at h; (have := hP₀ hP; simp at this)])
/-- For every `z ∈ setZ`, `setA ∪ setC ∪ setR ∪ (setQ ∪ {z}) ∪ P₀` is disconnected in `H`. -/
theorem not_connected_induce_setR_setQ_singleton_z {H : SimpleGraph CounterexampleVertex}
    (hH : H ≤ counterexampleGraph) {P₀ : Set CounterexampleVertex} (hP₀ : P₀ ⊆ setP)
    {z : CounterexampleVertex} (hz : z ∈ setZ) :
    ¬(H.induce (setA ∪ setC ∪ setR ∪ (setQ ∪ {z}) ∪ P₀)).Connected := by
  rcases hz with ⟨k, rfl⟩
  have hnotU : ∀ i k', counterexampleGraph.Adj (.r i) (.u k') →
      .u k' ∉ setA ∪ setC ∪ setR ∪ (setQ ∪ {.z k}) ∪ P₀ := fun _ _ _ hm ↦ by
    rcases hm with ((((h | h) | h) | (h | h)) | hP) <;>
      [simp at h; simp at h; simp at h; simp at h; simp at h; (have := hP₀ hP; simp at this)]
  have hnotZ : ∀ i, ¬counterexampleGraph.Adj (.q i) (.z k) → ∀ k',
      counterexampleGraph.Adj (.q i) (.z k') →
      .z k' ∉ setA ∪ setC ∪ setR ∪ (setQ ∪ {.z k}) ∪ P₀ := fun i hn _ ha hm ↦ by
    rcases hm with ((((h | h) | h) | (h | h)) | hP) <;>
      [simp at h; simp at h; simp at h; simp at h;
        (simp only [Set.mem_singleton_iff, CounterexampleVertex.z.injEq] at h; exact hn (h ▸ ha));
        (have := hP₀ hP; simp at this)]
  have hiso (i : Fin 3) (hn : ¬counterexampleGraph.Adj (.q i) (.z k)) :=
    not_connected_induce_of_isolated_slice hH i (by simp) (by simp) (hnotZ i hn) (hnotU i)
  rcases k with _ | (_ | _ | _) <;>
    [exact hiso 2 (by decide); exact hiso 2 (by decide); exact hiso 0 (by decide);
     exact hiso 1 (by decide)]
/-- For every `u ∈ setU`, `setA ∪ setC ∪ setQ ∪ (setR ∪ {u}) ∪ P₀` is disconnected in `H`. -/
theorem not_connected_induce_setQ_setR_singleton_u {H : SimpleGraph CounterexampleVertex}
    (hH : H ≤ counterexampleGraph) {P₀ : Set CounterexampleVertex} (hP₀ : P₀ ⊆ setP)
    {u : CounterexampleVertex} (hu : u ∈ setU) :
    ¬(H.induce (setA ∪ setC ∪ setQ ∪ (setR ∪ {u}) ∪ P₀)).Connected := by
  rcases hu with ⟨k, rfl⟩
  have hnotZ : ∀ i k', counterexampleGraph.Adj (.q i) (.z k') →
      .z k' ∉ setA ∪ setC ∪ setQ ∪ (setR ∪ {.u k}) ∪ P₀ := fun _ _ _ hm ↦ by
    rcases hm with ((((h | h) | h) | (h | h)) | hP) <;>
      [simp at h; simp at h; simp at h; simp at h; simp at h; (have := hP₀ hP; simp at this)]
  have hnotU : ∀ i, ¬counterexampleGraph.Adj (.r i) (.u k) → ∀ k',
      counterexampleGraph.Adj (.r i) (.u k') →
      .u k' ∉ setA ∪ setC ∪ setQ ∪ (setR ∪ {.u k}) ∪ P₀ := fun i hn _ ha hm ↦ by
    rcases hm with ((((h | h) | h) | (h | h)) | hP) <;>
      [simp at h; simp at h; simp at h; simp at h;
        (simp only [Set.mem_singleton_iff, CounterexampleVertex.u.injEq] at h; exact hn (h ▸ ha));
        (have := hP₀ hP; simp at this)]
  have hiso (i : Fin 3) (hn : ¬counterexampleGraph.Adj (.r i) (.u k)) :=
    not_connected_induce_of_isolated_slice hH i (by simp) (by simp) (hnotZ i) (hnotU i hn)
  rcases k with _ | (_ | _ | _) <;>
    [exact hiso 2 (by decide); exact hiso 2 (by decide); exact hiso 0 (by decide);
     exact hiso 1 (by decide)]

private theorem isVertexCover_base_cover {M P₀ : Set CounterexampleVertex}
    (hMvc : (counterexampleGraph.induce (setQ ∪ setZ)).IsVertexCover (Subtype.val ⁻¹' M))
    (hP₀ : IsPrivateChoice P₀) :
    counterexampleGraph.IsVertexCover (setA ∪ setC ∪ setR ∪ M ∪ P₀) := by
  let S := setA ∪ setC ∪ setR ∪ M ∪ P₀
  have hA : ∀ i, .a i ∈ S := fun i ↦ Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hC : ∀ i, .c i ∈ S := fun i ↦ Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have hR : ∀ i, .r i ∈ S := fun i ↦ Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
  obtain ⟨fA, fC, rfl⟩ := isPrivateChoice_iff_exists_choice.mp hP₀
  have hbit : ∀ b b' c : Fin 2, b ≠ b' → ¬c = b → c = b' := by
    intro b b' c; fin_cases b <;> fin_cases b' <;> fin_cases c <;> decide
  intro u v hadj; rcases u with i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | k | k
  · exact Or.inl (hA i)
  · exact Or.inl (hC i)
  · rcases (counterexampleGraph_adj_privA_iff i b v).mp hadj with rfl | ⟨b', hb', rfl⟩
    · exact Or.inr (hA i)
    · by_cases hfb : fA i = b
      · exact Or.inl (Or.inr (Or.inl ⟨i, congrArg (CounterexampleVertex.privA i) hfb⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨i,
          congrArg (CounterexampleVertex.privA i) (hbit b b' (fA i) hb' hfb)⟩))
  · rcases (counterexampleGraph_adj_privC_iff i b v).mp hadj with rfl | ⟨b', hb', rfl⟩
    · exact Or.inr (hC i)
    · by_cases hfb : fC i = b
      · exact Or.inl (Or.inr (Or.inr ⟨i, congrArg (CounterexampleVertex.privC i) hfb⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i,
          congrArg (CounterexampleVertex.privC i) (hbit b b' (fC i) hb' hfb)⟩))
  · rcases v with j | j | ⟨j, b⟩ | ⟨j, b⟩ | j | j | k | k <;>
      first | exact Or.inr (hA _) | exact Or.inr (hC _) |
        (rcases hMvc (v := ⟨.q i, by simp⟩) (w := ⟨.z k, by simp⟩) hadj with hM | hM <;>
          [exact Or.inl (Or.inl (Or.inr hM)); exact Or.inr (Or.inl (Or.inr hM))]) |
        simp [counterexampleGraph_adj_def, counterexampleAdj] at hadj
  · exact Or.inl (hR i)
  · rcases v with j | j | ⟨j, b⟩ | ⟨j, b⟩ | j | j | k' | k' <;>
      first | exact Or.inr (hA _) |
        (rcases hMvc (v := ⟨.z k, by simp⟩) (w := ⟨.q j, by simp⟩) hadj with hM | hM <;>
          [exact Or.inl (Or.inl (Or.inr hM)); exact Or.inr (Or.inl (Or.inr hM))]) |
        simp [counterexampleGraph_adj_def, counterexampleAdj] at hadj
  · rcases v with j | j | ⟨j, b⟩ | ⟨j, b⟩ | j | j | k' | k' <;>
      first | exact Or.inr (hC _) | exact Or.inr (hR _) |
        simp [counterexampleGraph_adj_def, counterexampleAdj] at hadj

/-- Reusable connectedness lemma for Type A and Type B covers in subgraphs `H`. -/
theorem connected_induce_base_cover {H : SimpleGraph CounterexampleVertex}
    (ha_z13 : ∀ i : Fin 3, PairIdx.p13.memFin i = true → H.Adj (.a i) (.z (some .p13)))
    (ha_z23 : ∀ i : Fin 3, PairIdx.p23.memFin i = true → H.Adj (.a i) (.z (some .p23)))
    (ha0_z0 : H.Adj (.a 0) (.z none)) (ha0_z12 : H.Adj (.a 0) (.z (some .p12)))
    (ha_q : ∀ i : Fin 3, H.Adj (.a i) (.q i))
    (ha_r : ∀ i : Fin 3, H.Adj (.a i) (.r i)) (hc_r : ∀ i : Fin 3, H.Adj (.c i) (.r i))
    (ha_pA : ∀ (i : Fin 3) (b : Fin 2), H.Adj (.a i) (.privA i b))
    (hc_pC : ∀ (i : Fin 3) (b : Fin 2), H.Adj (.c i) (.privC i b))
    {M P₀ : Set CounterexampleVertex} (hP₀ : P₀ ⊆ setP)
    (hz13M : .z (some .p13) ∈ M) (hz23M : .z (some .p23) ∈ M) (hMsub : M ⊆ setQ ∪ setZ) :
    (H.induce (setA ∪ setC ∪ setR ∪ M ∪ P₀)).Connected := by
  let S := setA ∪ setC ∪ setR ∪ M ∪ P₀
  have hA : ∀ i, .a i ∈ S := fun i ↦ Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hC : ∀ i, .c i ∈ S := fun i ↦ Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have hR : ∀ i, .r i ∈ S := fun i ↦ Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
  let x₀ : ↥S := ⟨.a 0, hA 0⟩
  let xz13 : ↥S := ⟨.z (some .p13), Or.inl (Or.inr hz13M)⟩
  let xz23 : ↥S := ⟨.z (some .p23), Or.inl (Or.inr hz23M)⟩
  have hr_z13 : (H.induce S).Reachable x₀ xz13 := SimpleGraph.Adj.reachable (ha_z13 0 (by decide))
  have hr_a2 : (H.induce S).Reachable x₀ ⟨.a 2, hA 2⟩ :=
    hr_z13.trans (SimpleGraph.Adj.reachable (ha_z13 2 (by decide)).symm)
  have hr_z23 : (H.induce S).Reachable x₀ xz23 :=
    hr_a2.trans (SimpleGraph.Adj.reachable (ha_z23 2 (by decide)))
  have hr_a1 : (H.induce S).Reachable x₀ ⟨.a 1, hA 1⟩ :=
    hr_z23.trans (SimpleGraph.Adj.reachable (ha_z23 1 (by decide)).symm)
  have hrA : ∀ i : Fin 3, (H.induce S).Reachable x₀ ⟨.a i, hA i⟩ := fun i ↦ by
    fin_cases i <;> [exact SimpleGraph.Reachable.rfl; exact hr_a1; exact hr_a2]
  have hrR (i : Fin 3) : (H.induce S).Reachable x₀ ⟨.r i, hR i⟩ :=
    (hrA i).trans (SimpleGraph.Adj.reachable (ha_r i))
  have hrC (i : Fin 3) : (H.induce S).Reachable x₀ ⟨.c i, hC i⟩ :=
    (hrR i).trans (SimpleGraph.Adj.reachable (hc_r i).symm)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨x₀, fun ⟨v, hv⟩ ↦ ?_⟩
  rcases hv with ((((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hvM) | hvP) <;>
    [exact hrA _; exact hrC _; exact hrR _; skip; skip]
  · rcases hMsub hvM with ⟨i, rfl⟩ | ⟨_ | (_ | _ | _), rfl⟩ <;>
      [exact (hrA _).trans (SimpleGraph.Adj.reachable (ha_q _));
       exact SimpleGraph.Adj.reachable ha0_z0; exact SimpleGraph.Adj.reachable ha0_z12;
       exact hr_z23; exact hr_z13]
  · rcases hP₀ hvP with ⟨i, b, rfl⟩ | ⟨i, b, rfl⟩ <;>
      [exact (hrA i).trans (SimpleGraph.Adj.reachable (ha_pA i b));
       exact (hrC i).trans (SimpleGraph.Adj.reachable (hc_pC i b))]

theorem IsTypeACover.isConnectedVertexCover {S : Set CounterexampleVertex} (h : IsTypeACover S) :
    IsConnectedVertexCover counterexampleGraph S := by
  obtain ⟨P₀, hP₀, rfl⟩ := h
  exact ⟨isVertexCover_base_cover (induce_setQ_union_setZ_isVertexCover_ncard_four_iff.mpr
      (Or.inr (Or.inl rfl))).2.1 hP₀,
    connected_induce_base_cover (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) hP₀.1 (by simp) (by simp) Set.subset_union_right⟩
theorem IsTypeBCover.isConnectedVertexCover {S : Set CounterexampleVertex} (h : IsTypeBCover S) :
    IsConnectedVertexCover counterexampleGraph S := by
  obtain ⟨P₀, hP₀, rfl⟩ := h
  exact ⟨isVertexCover_base_cover (induce_setQ_union_setZ_isVertexCover_ncard_four_iff.mpr
      (Or.inr (Or.inr rfl))).2.1 hP₀,
    connected_induce_base_cover (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) hP₀.1 (by simp) (by simp) setZPrime_subset_setQ_union_setZ⟩
theorem IsTypeCCover.isConnectedVertexCover {S : Set CounterexampleVertex} (h : IsTypeCCover S) :
    IsConnectedVertexCover counterexampleGraph S := by
  have hEq : counterexampleFlipIso '' (counterexampleFlip '' S) = S := by
    ext v; simp [counterexampleFlip_involutive.eq_iff]
  exact hEq ▸ (Iso.isConnectedVertexCover_image_iff counterexampleFlipIso).mpr
    h.image_flip.isConnectedVertexCover
theorem IsTypeDCover.isConnectedVertexCover {S : Set CounterexampleVertex} (h : IsTypeDCover S) :
    IsConnectedVertexCover counterexampleGraph S := by
  have hEq : counterexampleFlipIso '' (counterexampleFlip '' S) = S := by
    ext v; simp [counterexampleFlip_involutive.eq_iff]
  exact hEq ▸ (Iso.isConnectedVertexCover_image_iff counterexampleFlipIso).mpr
    h.image_flip.isConnectedVertexCover

private theorem eq_union_four_parts (S : Set CounterexampleVertex) :
    S = (S ∩ (setA ∪ setC)) ∪ (S ∩ setP) ∪ (S ∩ (setQ ∪ setZ)) ∪ (S ∩ (setR ∪ setU)) := by
  ext v; refine ⟨fun hv ↦ ?_, by rintro (((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv⟩
  rcases v with i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | k | k <;>
    [exact Or.inl (Or.inl (Or.inl ⟨hv, by simp⟩)); exact Or.inl (Or.inl (Or.inl ⟨hv, by simp⟩));
     exact Or.inl (Or.inl (Or.inr ⟨hv, by simp⟩)); exact Or.inl (Or.inl (Or.inr ⟨hv, by simp⟩));
     exact Or.inl (Or.inr ⟨hv, by simp⟩); exact Or.inr ⟨hv, by simp⟩;
     exact Or.inl (Or.inr ⟨hv, by simp⟩); exact Or.inr ⟨hv, by simp⟩]
private theorem ncard_eq_sum_four_parts (S : Set CounterexampleVertex) :
    S.ncard = (S ∩ (setA ∪ setC)).ncard + (S ∩ setP).ncard +
      (S ∩ (setQ ∪ setZ)).ncard + (S ∩ (setR ∪ setU)).ncard := by
  have hd1 : Disjoint (S ∩ (setA ∪ setC)) (S ∩ setP) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ ⟨_, hp⟩ <;> simp at hp
  have hd2 : Disjoint ((S ∩ (setA ∪ setC)) ∪ (S ∩ setP)) (S ∩ (setQ ∪ setZ)) := by
    rw [Set.disjoint_left]; rintro _ (⟨_, h⟩ | ⟨_, h⟩) ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> simp at h
  have hd3 : Disjoint (((S ∩ (setA ∪ setC)) ∪ (S ∩ setP)) ∪ (S ∩ (setQ ∪ setZ)))
      (S ∩ (setR ∪ setU)) := by
    rw [Set.disjoint_left]; rintro _ ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
      simp at h
  conv_lhs => rw [eq_union_four_parts S]
  rw [Set.ncard_union_eq hd3, Set.ncard_union_eq hd2, Set.ncard_union_eq hd1]
private theorem six_le_ncard_inter_setP {H : SimpleGraph CounterexampleVertex}
    (hA : ∀ i : Fin 3, H.Adj (.privA i 0) (.privA i 1))
    (hC : ∀ i : Fin 3, H.Adj (.privC i 0) (.privC i 1))
    {S : Set CounterexampleVertex} (hvc : H.IsVertexCover S) : 6 ≤ (S ∩ setP).ncard := by
  have h3A : 3 ≤ (S ∩ setPrivA).ncard :=
    three_le_ncard_inter_of_matching3 (hA 0) (hA 1) (hA 2)
      (by simp [Set.disjoint_left]) (by simp [Set.disjoint_left]) (by simp [Set.disjoint_left])
      (by rintro v ((h | h) | h) <;> rcases h with rfl | rfl <;> simp) hvc
  have h3C : 3 ≤ (S ∩ setPrivC).ncard :=
    three_le_ncard_inter_of_matching3 (hC 0) (hC 1) (hC 2)
      (by simp [Set.disjoint_left]) (by simp [Set.disjoint_left]) (by simp [Set.disjoint_left])
      (by rintro v ((h | h) | h) <;> rcases h with rfl | rfl <;> simp) hvc
  have hd : Disjoint (S ∩ setPrivA) (S ∩ setPrivC) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, _, rfl⟩ ⟨_, _, _, h⟩; cases h
  rw [show S ∩ setP = (S ∩ setPrivA) ∪ (S ∩ setPrivC) from Set.inter_union_distrib_left S _ _,
    Set.ncard_union_eq hd]; omega
private theorem ncard_setA_union_setC : (setA ∪ setC).ncard = 6 := by
  have hd : Disjoint setA setC := by rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  rw [Set.ncard_union_eq hd, ncard_setA, ncard_setC]
private theorem nineteen_le_ncard_of_isConnectedVertexCover {S : Set CounterexampleVertex}
    (hS : IsConnectedVertexCover counterexampleGraph S) : 19 ≤ S.ncard := by
  have hAC : S ∩ (setA ∪ setC) = setA ∪ setC :=
    Set.inter_eq_right.mpr (setA_union_setC_subset_of_isConnectedVertexCover hS)
  have hP := six_le_ncard_inter_setP (by simp) (by simp) hS.isVertexCover
  have hQZ := three_le_ncard_inter_setQ_union_setZ hS.isVertexCover
  have hRU := three_le_ncard_inter_setR_union_setU hS.isVertexCover
  have hsum := ncard_eq_sum_four_parts S; rw [hAC, ncard_setA_union_setC] at hsum
  by_contra hlt
  have hSQ : S ∩ (setQ ∪ setZ) = setQ := induce_setQ_union_setZ_isVertexCover_ncard_three_iff.mp
    ⟨Set.inter_subset_right, isVertexCover_induce_of_isVertexCover hS.isVertexCover, by omega⟩
  have hSR : S ∩ (setR ∪ setU) = setR := induce_setR_union_setU_isVertexCover_ncard_three_iff.mp
    ⟨Set.inter_subset_right, isVertexCover_induce_of_isVertexCover hS.isVertexCover, by omega⟩
  have hSEq : S = setA ∪ setC ∪ setQ ∪ setR ∪ (S ∩ setP) := by
    conv_lhs => rw [eq_union_four_parts S]
    rw [hAC, hSQ, hSR]; ext v; simp only [Set.mem_union]; tauto
  exact not_connected_induce_setQ_setR le_rfl Set.inter_subset_right (hSEq ▸ hS.connected)

/-- The connected vertex cover number of `counterexampleGraph` is 19. -/
theorem cvc_counterexampleGraph : cvc counterexampleGraph = 19 := by
  have hTypeA : IsTypeACover (setA ∪ setC ∪ setR ∪ setZ ∪ privateChoiceSet 0 0) :=
    ⟨privateChoiceSet 0 0, isPrivateChoice_privateChoiceSet 0 0, rfl⟩
  exact le_antisymm (hTypeA.ncard_eq ▸ hTypeA.isConnectedVertexCover.cvc_le_ncard)
    ((le_cvc_iff connected_counterexampleGraph).mpr fun _ ↦
      nineteen_le_ncard_of_isConnectedVertexCover)
/-- Exact classification of minimum connected vertex covers (cardinality 19) into Types A–D. -/
theorem isConnectedVertexCover_counterexampleGraph_ncard_nineteen_iff
    {S : Set CounterexampleVertex} :
    IsConnectedVertexCover counterexampleGraph S ∧ S.ncard = 19 ↔
      IsTypeACover S ∨ IsTypeBCover S ∨ IsTypeCCover S ∨ IsTypeDCover S := by
  refine ⟨?_, by rintro (h | h | h | h) <;> exact ⟨h.isConnectedVertexCover, h.ncard_eq⟩⟩
  rintro ⟨hScvc, hcard⟩
  have hmin : IsMinConnectedVertexCover counterexampleGraph S :=
    (isMinConnectedVertexCover_iff_ncard_eq_cvc connected_counterexampleGraph).mpr
      ⟨hScvc, hcard.trans cvc_counterexampleGraph.symm⟩
  obtain ⟨hsubAC, hP₀⟩ := isPrivateChoice_inter_setP_of_isMinConnectedVertexCover hmin
  have hAC : S ∩ (setA ∪ setC) = setA ∪ setC := Set.inter_eq_right.mpr hsubAC
  have hQZ := three_le_ncard_inter_setQ_union_setZ hScvc.isVertexCover
  have hRU := three_le_ncard_inter_setR_union_setU hScvc.isVertexCover
  have hsum := ncard_eq_sum_four_parts S
  rw [hcard, hAC, ncard_setA_union_setC, hP₀.ncard_eq] at hsum
  have hcases : (S ∩ (setQ ∪ setZ)).ncard = 4 ∧ (S ∩ (setR ∪ setU)).ncard = 3 ∨
      (S ∩ (setQ ∪ setZ)).ncard = 3 ∧ (S ∩ (setR ∪ setU)).ncard = 4 := by omega
  rcases hcases with ⟨h4, h3⟩ | ⟨h3, h4⟩
  · have hSR : S ∩ (setR ∪ setU) = setR := induce_setR_union_setU_isVertexCover_ncard_three_iff.mp
      ⟨Set.inter_subset_right, isVertexCover_induce_of_isVertexCover hScvc.isVertexCover, h3⟩
    have hre (M : Set _) (hM : S ∩ (setQ ∪ setZ) = M) :
        S = setA ∪ setC ∪ setR ∪ M ∪ (S ∩ setP) := by
      conv_lhs => rw [eq_union_four_parts S]
      rw [hAC, hM, hSR]; ext v; simp only [Set.mem_union]; tauto
    rcases induce_setQ_union_setZ_isVertexCover_ncard_four_iff.mp
        ⟨Set.inter_subset_right, isVertexCover_induce_of_isVertexCover hScvc.isVertexCover, h4⟩
      with ⟨z, hz, hM⟩ | hM | hM
    · exact False.elim (not_connected_induce_setR_setQ_singleton_z le_rfl
        Set.inter_subset_right hz (hre _ hM ▸ hScvc.connected))
    · exact Or.inl ⟨S ∩ setP, hP₀, hre _ hM⟩
    · exact Or.inr (Or.inl ⟨S ∩ setP, hP₀, hre _ hM⟩)
  · have hSQ : S ∩ (setQ ∪ setZ) = setQ := induce_setQ_union_setZ_isVertexCover_ncard_three_iff.mp
      ⟨Set.inter_subset_right, isVertexCover_induce_of_isVertexCover hScvc.isVertexCover, h3⟩
    have hre (M : Set _) (hM : S ∩ (setR ∪ setU) = M) :
        S = setA ∪ setC ∪ setQ ∪ M ∪ (S ∩ setP) := by
      conv_lhs => rw [eq_union_four_parts S]
      rw [hAC, hSQ, hM]; ext v; simp only [Set.mem_union]; tauto
    rcases induce_setR_union_setU_isVertexCover_ncard_four_iff.mp
        ⟨Set.inter_subset_right, isVertexCover_induce_of_isVertexCover hScvc.isVertexCover, h4⟩
      with ⟨u, hu, hM⟩ | hM | hM
    · exact False.elim (not_connected_induce_setQ_setR_singleton_u le_rfl
        Set.inter_subset_right hu (hre _ hM ▸ hScvc.connected))
    · exact Or.inr (Or.inr (Or.inl ⟨S ∩ setP, hP₀, hre _ hM⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨S ∩ setP, hP₀, hre _ hM⟩))
/-- Every vertex of `counterexampleGraph` belongs to at least one minimum connected vertex cover. -/
theorem forall_mem_isMinConnectedVertexCover_counterexampleGraph :
    ∀ v : CounterexampleVertex, ∃ S, IsMinConnectedVertexCover counterexampleGraph S ∧ v ∈ S := by
  have hmkA (fA fC : Fin 3 → Fin 2) : IsMinConnectedVertexCover counterexampleGraph
      (setA ∪ setC ∪ setR ∪ setZ ∪ privateChoiceSet fA fC) := by
    have hA : IsTypeACover (setA ∪ setC ∪ setR ∪ setZ ∪ privateChoiceSet fA fC) :=
      ⟨_, isPrivateChoice_privateChoiceSet fA fC, rfl⟩
    exact (isMinConnectedVertexCover_iff_ncard_eq_cvc connected_counterexampleGraph).mpr
      ⟨hA.isConnectedVertexCover, hA.ncard_eq.trans cvc_counterexampleGraph.symm⟩
  have hmkC : IsMinConnectedVertexCover counterexampleGraph
      (setA ∪ setC ∪ setQ ∪ setU ∪ privateChoiceSet 0 0) := by
    have hC : IsTypeCCover (setA ∪ setC ∪ setQ ∪ setU ∪ privateChoiceSet 0 0) :=
      ⟨_, isPrivateChoice_privateChoiceSet 0 0, rfl⟩
    exact (isMinConnectedVertexCover_iff_ncard_eq_cvc connected_counterexampleGraph).mpr
      ⟨hC.isConnectedVertexCover, hC.ncard_eq.trans cvc_counterexampleGraph.symm⟩
  rintro (i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | k | k) <;>
    [exact ⟨_, hmkA 0 0, by simp⟩; exact ⟨_, hmkA 0 0, by simp⟩;
     exact ⟨_, hmkA (fun _ ↦ b) 0, Or.inr (Or.inl ⟨i, rfl⟩)⟩;
     exact ⟨_, hmkA 0 (fun _ ↦ b), Or.inr (Or.inr ⟨i, rfl⟩)⟩;
     exact ⟨_, hmkC, by simp⟩; exact ⟨_, hmkA 0 0, by simp⟩;
     exact ⟨_, hmkA 0 0, by simp⟩; exact ⟨_, hmkC, by simp⟩]

/-! ### 8. Two-Step Attacker Strategy, `ecvc = 20`, and Counterexample Theorem -/

/-- Attacking edge $a_1 z_0$ from any non-Type-A minimum connected vertex cover forces Type A. -/
theorem exists_attack_forces_isTypeACover {S : Set CounterexampleVertex}
    (hScvc : IsConnectedVertexCover counterexampleGraph S) (hScard : S.ncard = 19)
    (hnotA : ¬IsTypeACover S) :
    s(.a 0, .z none) ∈ counterexampleGraph.edgeSet ∧
      ∀ T, IsConnectedVertexCover counterexampleGraph T →
        IsLegalGuardMove counterexampleGraph s(.a 0, .z none) S T → IsTypeACover T := by
  have hz_not : .z none ∉ S := by
    rcases isConnectedVertexCover_counterexampleGraph_ncard_nineteen_iff.mp ⟨hScvc, hScard⟩
      with h | h | h | h <;> first | exact absurd h hnotA | exact h.z_none_notMem
  refine ⟨by simp, fun T hTcvc hm ↦ ?_⟩
  have hTcard : T.ncard = 19 := by have := hm.ncard_eq; omega
  have hzT : .z none ∈ T := hm.mem_right_of_notMem_left hz_not
  rcases isConnectedVertexCover_counterexampleGraph_ncard_nineteen_iff.mp ⟨hTcvc, hTcard⟩
    with h | h | h | h <;> first | exact h | exact absurd hzT h.z_none_notMem

private def inLowerX : CounterexampleVertex → Bool
  | .c _ | .u _ | .privC _ _ => true | _ => false
private def inCycleQR : CounterexampleVertex → Bool | .q _ | .r _ => true | _ => false
private theorem inLowerX_boundary_check :
    ∀ s₁ s₂ : CounterexampleVertex.SumRep,
      inLowerX (CounterexampleVertex.equivSum.symm s₁) = true →
      inLowerX (CounterexampleVertex.equivSum.symm s₂) = false →
      counterexampleAdj (CounterexampleVertex.equivSum.symm s₂)
        (CounterexampleVertex.equivSum.symm s₁) = true →
      inCycleQR (CounterexampleVertex.equivSum.symm s₂) = true := by decide

/-- No Type A cover admits a legal connected-vertex-cover guard response to attacking $c_1 u_0$. -/
theorem not_isLegalGuardMove_c0_u0_of_isTypeACover {S T : Set CounterexampleVertex}
    (hSA : IsTypeACover S) (hTcvc : IsConnectedVertexCover counterexampleGraph T) :
    ¬IsLegalGuardMove counterexampleGraph s(.c 0, .u none) S T := by
  intro hm
  have hTcard : T.ncard = 19 := by have := hm.ncard_eq; have := hSA.ncard_eq; omega
  have huT : .u none ∈ T := hm.mem_right_of_notMem_left hSA.u_none_notMem
  have hTC : IsTypeCCover T := by
    rcases isConnectedVertexCover_counterexampleGraph_ncard_nineteen_iff.mp ⟨hTcvc, hTcard⟩
      with h | h | h | h <;> first | exact h | exact absurd huT h.u_none_notMem
  let X : Set CounterexampleVertex := {v | inLowerX v = true}
  let B : Set CounterexampleVertex := {v | inCycleQR v = true}
  have hle := hm.ncard_inter_le_of_boundary (X := X) (B := B) fun y x hx hy hadj ↦ by
    have hx' : inLowerX (CounterexampleVertex.equivSum.symm (CounterexampleVertex.equivSum x)) =
        true := by simpa [X] using hx
    have hy' : inLowerX (CounterexampleVertex.equivSum.symm (CounterexampleVertex.equivSum y)) =
        false := by simpa [X] using hy
    have ha' : counterexampleAdj
        (CounterexampleVertex.equivSum.symm (CounterexampleVertex.equivSum y))
        (CounterexampleVertex.equivSum.symm (CounterexampleVertex.equivSum x)) = true := by
      simpa [adj_iff] using hadj
    simpa [B] using inLowerX_boundary_check _ _ hx' hy' ha'
  obtain ⟨P₁, hP₁, rfl⟩ := hTC; obtain ⟨P₀, hP₀, rfl⟩ := hSA
  have hTX : ((setA ∪ setC ∪ setQ ∪ setU ∪ P₁) ∩ X).ncard = 10 := by
    have hEq : (setA ∪ setC ∪ setQ ∪ setU ∪ P₁) ∩ X = setC ∪ setU ∪ (P₁ ∩ setPrivC) := by
      ext v; refine ⟨?_, ?_⟩
      · rintro ⟨(((⟨_, rfl⟩ | h) | ⟨_, rfl⟩) | h) | hP, hx⟩ <;>
          [simp [X, inLowerX] at hx; exact Or.inl (Or.inl h); simp [X, inLowerX] at hx;
           exact Or.inl (Or.inr h); (rcases hP₁.1 hP with ⟨_, _, rfl⟩ | hPC <;>
             [simp [X, inLowerX] at hx; exact Or.inr ⟨hP, hPC⟩])]
      · rintro ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨hP, i, b, rfl⟩) <;>
          [exact ⟨Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))), rfl⟩;
           exact ⟨Or.inl (Or.inr ⟨k, rfl⟩), rfl⟩; exact ⟨Or.inr hP, rfl⟩]
    have hdCU : Disjoint setC setU := by rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨_, h⟩; cases h
    have hdCUP : Disjoint (setC ∪ setU) (P₁ ∩ setPrivC) := by
      rw [Set.disjoint_left]; rintro _ (⟨i, rfl⟩ | ⟨k, rfl⟩) ⟨_, _, _, h⟩ <;> cases h
    rw [hEq, Set.ncard_union_eq hdCUP, Set.ncard_union_eq hdCU, ncard_setC, ncard_setU,
      hP₁.ncard_inter_setPrivC_eq]
  have hSXB : ((setA ∪ setC ∪ setR ∪ setZ ∪ P₀) ∩ (X ∪ B)).ncard = 9 := by
    have hEq : (setA ∪ setC ∪ setR ∪ setZ ∪ P₀) ∩ (X ∪ B) = setC ∪ setR ∪ (P₀ ∩ setPrivC) := by
      ext v; refine ⟨?_, ?_⟩
      · rintro ⟨(((⟨_, rfl⟩ | h) | h) | ⟨_, rfl⟩) | hP, hxb⟩ <;>
          [simp [X, B, inLowerX, inCycleQR] at hxb; exact Or.inl (Or.inl h);
           exact Or.inl (Or.inr h); simp [X, B, inLowerX, inCycleQR] at hxb;
           (rcases hP₀.1 hP with ⟨_, _, rfl⟩ | hPC <;>
             [simp [X, B, inLowerX, inCycleQR] at hxb; exact Or.inr ⟨hP, hPC⟩])]
      · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨hP, i, b, rfl⟩) <;>
          [exact ⟨Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))), Or.inl rfl⟩;
           exact ⟨Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)), Or.inr rfl⟩; exact ⟨Or.inr hP, Or.inl rfl⟩]
    have hdCR : Disjoint setC setR := by rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨_, h⟩; cases h
    have hdCRP : Disjoint (setC ∪ setR) (P₀ ∩ setPrivC) := by
      rw [Set.disjoint_left]; rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) ⟨_, _, _, h⟩ <;> cases h
    rw [hEq, Set.ncard_union_eq hdCRP, Set.ncard_union_eq hdCR, ncard_setC, ncard_setR,
      hP₀.ncard_inter_setPrivC_eq]
  rw [hTX, hSXB] at hle; omega

/-- No 19-guard configuration is eternally winning on `counterexampleGraph`. -/
theorem not_isEternallyWinning_counterexampleGraph_of_ncard_nineteen
    {S₀ : Set CounterexampleVertex} (hcard : S₀.ncard = 19) :
    ¬IsEternallyWinning counterexampleGraph S₀ := by
  by_cases hcvc : IsConnectedVertexCover counterexampleGraph S₀
  · by_cases hA : IsTypeACover S₀
    · exact not_isEternallyWinning_of_no_response_ncard (e := s(.c 0, .u none)) (by simp)
        fun T hT _ hm ↦ not_isLegalGuardMove_c0_u0_of_isTypeACover hA hT hm
    · obtain ⟨he₁, hforce⟩ := exists_attack_forces_isTypeACover hcvc hcard hA
      exact not_isEternallyWinning_of_two_step_trap_ncard
        ⟨s(.a 0, .z none), he₁, fun S₁ hS₁ _ hm₁ ↦
          ⟨s(.c 0, .u none), by simp, fun S₂ hS₂ _ ↦
            not_isLegalGuardMove_c0_u0_of_isTypeACover (hforce S₁ hS₁ hm₁) hS₂⟩⟩
  · exact fun hew ↦ hcvc hew.isConnectedVertexCover

/-- The eternal connected vertex cover number of `counterexampleGraph` equals 20. -/
theorem ecvc_counterexampleGraph : ecvc counterexampleGraph = 20 := by
  obtain ⟨hle, hge⟩ := cvc_le_ecvc_and_ecvc_le_cvc_add_one connected_counterexampleGraph (by simp)
  rw [cvc_counterexampleGraph] at hle hge
  obtain ⟨S, hSew, hScard⟩ := exists_isEternallyWinning_ncard_eq_ecvc connected_counterexampleGraph
  by_contra hne20
  exact not_isEternallyWinning_counterexampleGraph_of_ncard_nineteen
    (hScard.trans (by omega)) hSew

/-- On `counterexampleGraph`, `ecvc` strictly exceeds `cvc`. -/
theorem ecvc_ne_cvc_counterexampleGraph :
    ecvc counterexampleGraph ≠ cvc counterexampleGraph := by
  rw [ecvc_counterexampleGraph, cvc_counterexampleGraph]; decide

/-- Counterexample theorem: there exists a finite connected graph in which every vertex belongs to
some minimum connected vertex cover, yet `ecvc ≠ cvc`. -/
theorem exists_graph_forall_mem_isMinConnectedVertexCover_and_ecvc_ne_cvc :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ (∀ v : V, ∃ S, IsMinConnectedVertexCover G S ∧ v ∈ S) ∧ ecvc G ≠ cvc G :=
  ⟨CounterexampleVertex, inferInstance, counterexampleGraph, connected_counterexampleGraph,
    forall_mem_isMinConnectedVertexCover_counterexampleGraph, ecvc_ne_cvc_counterexampleGraph⟩

/-- Strengthened counterexample theorem additionally recording `2 ≤ degree` at every vertex. -/
theorem exists_graph_two_le_degree_forall_mem_isMinConnectedVertexCover_and_ecvc_ne_cvc :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ (∀ v : V, 2 ≤ (G.neighborSet v).ncard) ∧
      (∀ v : V, ∃ S, IsMinConnectedVertexCover G S ∧ v ∈ S) ∧ ecvc G ≠ cvc G :=
  ⟨CounterexampleVertex, inferInstance, counterexampleGraph, connected_counterexampleGraph,
    two_le_degree_counterexampleGraph, forall_mem_isMinConnectedVertexCover_counterexampleGraph,
    ecvc_ne_cvc_counterexampleGraph⟩

end Papers.arxiv_2609_39103
