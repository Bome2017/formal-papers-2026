module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutanay Bhattacharjee, Ameya Panse, Jayalal
   Sarma, "A Hierarchy of Tinhofer Graphs: Separations and Membership Testing",
   arXiv:2605.19702, https://arxiv.org/abs/2605.19702. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19702.Separation
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Problems.Graph.VertexColors
public import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Section 5 Membership-Testing Gadget Construction and Refutations

Formalizes the Section 5 monotone-circuit graph construction $N_k(C)$ (`sec5Graph k inst`), the
promise problem $k$-\textsc{Tinhofer-Testing} (`kTinhoferTestingPromise`), and the
standard-Lean-axioms disproofs of `Lemma 5.1` (`lemma:comp-k-not-k+1-tin`), `Claim 5.2`
(`claim:c-1`), and `Claim 5.3` (`claim:c-0`) from Bhattacharjee, Panse, and Sarma
(`arXiv:2605.19702`):

1. **Exact Section 5 Graph Construction `sec5Graph k inst` (`k-tinhofer.tex:478-580`, Fig. 3–4)**:
   Faithfully translates any `Cslib.Complexity.MonotoneCircuitValueInstance` `inst` into the
   vertex-colored graph $N$ with wire pairs, $X_3$ AND gadgets, double-$Y_3$ OR gadgets, top-level
   IMP gadget $Y_{k+4} = (P_0, P_1, \dots, P_{k+4})$, output gadget $X_3(P_{k+3}, P_{k+4}, P_m)$,
   and parallel edges from $P_m$ to all constant-$0$ pairs.
2. **Promise Problem `kTinhoferTestingPromise k` (`k-tinhofer.tex:178-183`)**:
   Defined on encoded vertex-colored graphs (`Cslib.Complexity.Graph × List ℕ`) as a genuine
   `Cslib.Complexity.PromiseProblem` whose yes-instances are $(k+1)$-Tinhofer and whose
   no-instances are $k$-Tinhofer but not $(k+1)$-Tinhofer.
3. **Refutation of `Lemma 5.1` (`not_lemma_comp_k_not_succ_tin`, `k-tinhofer.tex:693-696`)**:
   Every color-preserving automorphism of `sec5Graph k inst` flips an **even** number of pairs
   among $P_1, \dots, P_{k+4}$ (`even_flips_topPairs_sec5Graph`); yet for every $k \ge 1$,
   `sec5Graph k cZeroAndZero` admits an explicit color-preserving automorphism that flips $P_m$.
4. **Refutation of `Claim 5.2` (`not_claim_c_1`, `k-tinhofer.tex:701-704`)**:
   For **every** $k \ge 0$ and **every** monotone circuit instance `inst` (in particular
   `cOneAndOne = (1 ∧ 1) ∈ MonotoneCircuitValue`), simultaneously flipping $P_{k+3}$ and $P_{k+4}$
   while fixing $P_m$ and all other vertices is a nontrivial color-preserving automorphism of
   `sec5Graph k inst`; hence `sec5Graph k inst` is **never discrete**.
5. **Refutation of `Claim 5.3` (`not_claim_c_0`, `k-tinhofer.tex:708-711`)**:
   For **every** $k \ge 1$, on `cZeroAndZero = (0 ∧ 0) ∉ MonotoneCircuitValue` (evaluates to `0`),
   parallel edges between $P_0$ and $P_1, P_2$ force $\delta(P_1) = \delta(P_2)$ in every
   automorphism while $F$ of $X_{k+4}$ remains a single unsplit cell in $P_\emptyset(N)$; hence
   `sec5Graph k cZeroAndZero` is not even $1$-Tinhofer (failing the $k$-Tinhofer promise).

Because `Lemma 5.4` (`lemma:hard`) and `Theorem 1.4` (`theo:introthmcomptintestphard`) in the
source paper depend strictly on the refuted `Claim 5.2` and `Claim 5.3`, they are omitted as
conditional theorems and documented in `README.md` (`## Refuted Key Results` and
`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2605_19702

open PaperLib Cslib Cslib.Circuits Cslib.Complexity
open scoped CharTwo

/-! ### 1. Promise Problem $k$-\textsc{Tinhofer-Testing} on Encoded Colored Graphs -/

/-- Interpret an encoded vertex-colored graph `(G, cs) : Graph × List ℕ` as a finite
`VertexColoredGraph` on `G.induced` using `Cslib.Complexity.colorOf`. -/
abbrev coloredGraphOfEncoded (x : Graph × List ℕ) :
    VertexColoredGraph {v : ℕ // v ∈ x.1.vertices} ℕ where
  graph := x.1.induced
  color v := colorOf x.1 x.2 v.1

/-- The promise problem $k$-\textsc{Tinhofer-Testing} (`k-tinhofer.tex:178-183`):
promised that the input vertex-colored graph is $k$-Tinhofer, decide whether it is
$(k + 1)$-Tinhofer. -/
def kTinhoferTestingPromise (k : ℕ) : PromiseProblem (Graph × List ℕ) where
  yes := {x | (coloredGraphOfEncoded x).IsKTinhofer (k + 1)}
  no := {x | (coloredGraphOfEncoded x).IsKTinhofer k ∧
    ¬ (coloredGraphOfEncoded x).IsKTinhofer (k + 1)}
  disjoint := Set.disjoint_left.mpr fun _ hyes hno => hno.2 hyes

/-! ### 2. Faithful Section 5 Graph Construction $N_k(C)$ (`sec5Graph`) -/

section Sec5Construction

/-- Test whether a circuit wire `w` of `inst` represents a constant-$1$ input or gate
(`k-tinhofer.tex:479`: constant-$1$ pairs receive distinct colors on their two vertices). -/
def isConstOneWire (inst : MonotoneCircuitValueInstance) :
    Wire inst.arity inst.circuit.size → Bool
  | .input i => inst.input i
  | .gate g => decide ((inst.circuit.program.lines g).op = Monotone.Op.const true)

/-- Test whether a circuit wire `w` of `inst` represents a constant-$0$ input or gate
(`k-tinhofer.tex:479, 577`: $P_m$ connects by two parallel edges to all constant-$0$ pairs). -/
def isConstZeroWire (inst : MonotoneCircuitValueInstance) :
    Wire inst.arity inst.circuit.size → Bool
  | .input i => !inst.input i
  | .gate g => decide ((inst.circuit.program.lines g).op = Monotone.Op.const false)

/-- Vertex type of the Section 5 graph $N_k(\text{inst})$ (`k-tinhofer.tex:478-580`, Fig. 3–4). -/
inductive Sec5Vertex (k : ℕ) (inst : MonotoneCircuitValueInstance) : Type
  /-- External vertex pair $P_w = \{a_w, b_w\}$ for each input or gate wire `w` of `inst`. -/
  | wirePair (w : Wire inst.arity inst.circuit.size) (bit : ZMod 2)
  /-- Intermediate vertices of $X_3(P_{w_0}, P_{w_1}, P_g)$ for an AND gate `g`. -/
  | andMid (g : {g : Fin inst.circuit.size //
      (inst.circuit.program.lines g).op = Monotone.Op.and}) (x : EvenBitVec (Fin 3))
  /-- Auxiliary pairs $P'_{w_b}, P''_{w_b}$ (`copy : Fin 2`) of the two IMP gadgets for an OR
  gate `g` (Fig. 3 `fig:or-gate`). -/
  | orAuxPair (g : {g : Fin inst.circuit.size //
      (inst.circuit.program.lines g).op = Monotone.Op.or})
      (branch : Fin 2) (copy : Fin 2) (bit : ZMod 2)
  /-- Intermediate vertices of the two $X_3$ subgadgets inside the OR gadget for `g`. -/
  | orMid (g : {g : Fin inst.circuit.size //
      (inst.circuit.program.lines g).op = Monotone.Op.or})
      (branch : Fin 2) (x : EvenBitVec (Fin 3))
  /-- Pair $P_0$ of the top-level IMP gadget $Y_{k+4}$. -/
  | pZero (bit : ZMod 2)
  /-- Pairs $P_1, \dots, P_{k+4}$ (`idx : Fin (k + 4)`) of $Y_{k+4}$. -/
  | topPair (idx : Fin (k + 4)) (bit : ZMod 2)
  /-- Intermediate vertex set $F$ (`2^{k+3}` vertices) of $X_{k+4}(P_1, \dots, P_{k+4})$. -/
  | topMid (x : EvenBitVec (Fin (k + 4)))
  /-- Top output pair $P_m$ connected to $X_3(P_{k+3}, P_{k+4}, P_m)$ and constant-$0$ wires. -/
  | pM (bit : ZMod 2)
  /-- Intermediate vertex set $F'$ (`4` vertices) of $X_3(P_{k+3}, P_{k+4}, P_m)$. -/
  | outMid (y : EvenBitVec (Fin 3))
  deriving DecidableEq

private instance instFintypeWire (n s : ℕ) : Fintype (Wire n s) :=
  Fintype.ofEquiv (Fin n ⊕ Fin s)
    { toFun | .inl i => .input i | .inr g => .gate g
      invFun | .input i => .inl i | .gate g => .inr g
      left_inv z := by cases z <;> rfl
      right_inv w := by cases w <;> rfl }

instance instFintypeSec5Vertex (k : ℕ) (inst : MonotoneCircuitValueInstance) :
    Fintype (Sec5Vertex k inst) :=
  let AndGate := {g : Fin inst.circuit.size //
    (inst.circuit.program.lines g).op = Monotone.Op.and}
  let OrGate := {g : Fin inst.circuit.size //
    (inst.circuit.program.lines g).op = Monotone.Op.or}
  Fintype.ofEquiv
    (((Wire inst.arity inst.circuit.size × ZMod 2) ⊕
        (AndGate × EvenBitVec (Fin 3)) ⊕
        (OrGate × Fin 2 × Fin 2 × ZMod 2) ⊕
        (OrGate × Fin 2 × EvenBitVec (Fin 3))) ⊕
      (ZMod 2 ⊕ (Fin (k + 4) × ZMod 2) ⊕ EvenBitVec (Fin (k + 4)) ⊕
        ZMod 2 ⊕ EvenBitVec (Fin 3)))
    { toFun
        | .inl (.inl ⟨w, b⟩) => .wirePair w b
        | .inl (.inr (.inl ⟨g, x⟩)) => .andMid g x
        | .inl (.inr (.inr (.inl ⟨g, br, cp, b⟩))) => .orAuxPair g br cp b
        | .inl (.inr (.inr (.inr ⟨g, br, x⟩))) => .orMid g br x
        | .inr (.inl b) => .pZero b
        | .inr (.inr (.inl ⟨idx, b⟩)) => .topPair idx b
        | .inr (.inr (.inr (.inl x))) => .topMid x
        | .inr (.inr (.inr (.inr (.inl b)))) => .pM b
        | .inr (.inr (.inr (.inr (.inr y)))) => .outMid y
      invFun
        | .wirePair w b => .inl (.inl ⟨w, b⟩)
        | .andMid g x => .inl (.inr (.inl ⟨g, x⟩))
        | .orAuxPair g br cp b => .inl (.inr (.inr (.inl ⟨g, br, cp, b⟩)))
        | .orMid g br x => .inl (.inr (.inr (.inr ⟨g, br, x⟩)))
        | .pZero b => .inr (.inl b)
        | .topPair idx b => .inr (.inr (.inl ⟨idx, b⟩))
        | .topMid x => .inr (.inr (.inr (.inl x)))
        | .pM b => .inr (.inr (.inr (.inr (.inl b))))
        | .outMid y => .inr (.inr (.inr (.inr (.inr y))))
      left_inv z := by
        rcases z with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩) |
          (_ | ⟨_, _⟩ | _ | _ | _) <;> rfl
      right_inv v := by cases v <;> rfl }

/-- Color alphabet of $N_k(\text{inst})$ (`k-tinhofer.tex:479, 579`). -/
inductive Sec5Color (k : ℕ) (inst : MonotoneCircuitValueInstance) : Type
  | wireConstOne (w : Wire inst.arity inst.circuit.size) (bit : ZMod 2)
  | wirePair (w : Wire inst.arity inst.circuit.size)
  | andMid (g : Fin inst.circuit.size)
  | orAuxPair (g : Fin inst.circuit.size) (branch : Fin 2) (copy : Fin 2)
  | orMid (g : Fin inst.circuit.size) (branch : Fin 2)
  | pZero
  | topPair (idx : Fin (k + 4))
  | topMid
  | pM
  | outMid
  deriving DecidableEq

/-- Initial vertex coloring of $N_k(\text{inst})$ (`k-tinhofer.tex:479, 579`). -/
def sec5Color {k : ℕ} {inst : MonotoneCircuitValueInstance} :
    Sec5Vertex k inst → Sec5Color k inst
  | .wirePair w bit =>
    if isConstOneWire inst w then .wireConstOne w bit else .wirePair w
  | .andMid g _ => .andMid g.1
  | .orAuxPair g br cp _ => .orAuxPair g.1 br cp
  | .orMid g br _ => .orMid g.1 br
  | .pZero _ => .pZero
  | .topPair idx _ => .topPair idx
  | .topMid _ => .topMid
  | .pM _ => .pM
  | .outMid _ => .outMid

/-- The three incident circuit wires (two inputs and gate output) of an `AND` gate `g`. -/
def andGateWire {inst : MonotoneCircuitValueInstance}
    (g : {g : Fin inst.circuit.size //
      (inst.circuit.program.lines g).op = Monotone.Op.and}) :
    Fin 3 → Wire inst.arity inst.circuit.size
  | 0 => (inst.circuit.program.lines g.1).wires (g.2.symm ▸ (0 : Fin 2))
  | 1 => (inst.circuit.program.lines g.1).wires (g.2.symm ▸ (1 : Fin 2))
  | 2 => .gate g.1

/-- The `branch`-th input wire of an `OR` gate `g` in `inst.circuit`. -/
def orBranchInputWire {inst : MonotoneCircuitValueInstance}
    (g : {g : Fin inst.circuit.size //
      (inst.circuit.program.lines g).op = Monotone.Op.or}) (branch : Fin 2) :
    Wire inst.arity inst.circuit.size :=
  (inst.circuit.program.lines g.1).wires (g.2.symm ▸ branch)

/-- Directed half-adjacency of `sec5Graph k inst` before symmetrization. -/
@[expose]
def sec5HalfAdj {k : ℕ} {inst : MonotoneCircuitValueInstance} :
    Sec5Vertex k inst → Sec5Vertex k inst → Prop
  | .andMid g x, .wirePair w bit =>
    ∃ t : Fin 3, andGateWire g t = w ∧ x.1 t = bit
  | .orAuxPair g br _ b₁, .wirePair w b₂ =>
    orBranchInputWire g br = w ∧ b₁ = b₂
  | .orMid g br x, .orAuxPair g' br' cp bit =>
    g = g' ∧ br = br' ∧
      ((cp = 0 ∧ x.1 0 = bit) ∨ (cp = 1 ∧ x.1 1 = bit))
  | .orMid g _ x, .wirePair w bit =>
    w = .gate g.1 ∧ x.1 2 = bit
  | .pZero b₁, .wirePair w b₂ =>
    w = inst.circuit.outputs 0 ∧ b₁ = b₂
  | .pZero b₁, .topPair idx b₂ =>
    (idx.val = 0 ∨ idx.val = 1) ∧ b₁ = b₂
  | .topMid x, .topPair idx bit =>
    x.1 idx = bit
  | .outMid y, .topPair idx bit =>
    (idx.val = k + 2 ∧ y.1 0 = bit) ∨ (idx.val = k + 3 ∧ y.1 1 = bit)
  | .outMid y, .pM bit =>
    y.1 2 = bit
  | .pM b₁, .wirePair w b₂ =>
    isConstZeroWire inst w = true ∧ b₁ = b₂
  | _, _ => False

instance instDecidableSec5HalfAdj {k : ℕ} {inst : MonotoneCircuitValueInstance} :
    ∀ u v : Sec5Vertex k inst, Decidable (sec5HalfAdj u v)
  | .andMid g x, .wirePair w bit =>
    decidable_of_iff' (∃ t : Fin 3, andGateWire g t = w ∧ x.1 t = bit) Iff.rfl
  | .orAuxPair g br _ b₁, .wirePair w b₂ =>
    decidable_of_iff' (orBranchInputWire g br = w ∧ b₁ = b₂) Iff.rfl
  | .orMid g br x, .orAuxPair g' br' cp bit =>
    decidable_of_iff' (g = g' ∧ br = br' ∧
      ((cp = 0 ∧ x.1 0 = bit) ∨ (cp = 1 ∧ x.1 1 = bit))) Iff.rfl
  | .orMid g _ x, .wirePair w bit =>
    decidable_of_iff' (w = .gate g.1 ∧ x.1 2 = bit) Iff.rfl
  | .pZero b₁, .wirePair w b₂ =>
    decidable_of_iff' (w = inst.circuit.outputs 0 ∧ b₁ = b₂) Iff.rfl
  | .pZero b₁, .topPair idx b₂ =>
    decidable_of_iff' ((idx.val = 0 ∨ idx.val = 1) ∧ b₁ = b₂) Iff.rfl
  | .topMid x, .topPair idx bit =>
    decidable_of_iff' (x.1 idx = bit) Iff.rfl
  | .outMid y, .topPair idx bit =>
    decidable_of_iff' ((idx.val = k + 2 ∧ y.1 0 = bit) ∨
      (idx.val = k + 3 ∧ y.1 1 = bit)) Iff.rfl
  | .outMid y, .pM bit =>
    decidable_of_iff' (y.1 2 = bit) Iff.rfl
  | .pM b₁, .wirePair w b₂ =>
    decidable_of_iff' (isConstZeroWire inst w = true ∧ b₁ = b₂) Iff.rfl
  | .wirePair _ _, _ => isFalse id
  | .andMid _ _, .andMid _ _ | .andMid _ _, .orAuxPair _ _ _ _ | .andMid _ _, .orMid _ _ _
  | .andMid _ _, .pZero _ | .andMid _ _, .topPair _ _ | .andMid _ _, .topMid _
  | .andMid _ _, .pM _ | .andMid _ _, .outMid _ => isFalse id
  | .orAuxPair _ _ _ _, .andMid _ _ | .orAuxPair _ _ _ _, .orAuxPair _ _ _ _
  | .orAuxPair _ _ _ _, .orMid _ _ _ | .orAuxPair _ _ _ _, .pZero _
  | .orAuxPair _ _ _ _, .topPair _ _ | .orAuxPair _ _ _ _, .topMid _
  | .orAuxPair _ _ _ _, .pM _ | .orAuxPair _ _ _ _, .outMid _ => isFalse id
  | .orMid _ _ _, .andMid _ _ | .orMid _ _ _, .orMid _ _ _
  | .orMid _ _ _, .pZero _ | .orMid _ _ _, .topPair _ _ | .orMid _ _ _, .topMid _
  | .orMid _ _ _, .pM _ | .orMid _ _ _, .outMid _ => isFalse id
  | .pZero _, .andMid _ _ | .pZero _, .orAuxPair _ _ _ _ | .pZero _, .orMid _ _ _
  | .pZero _, .pZero _ | .pZero _, .topMid _ | .pZero _, .pM _ | .pZero _, .outMid _ => isFalse id
  | .topPair _ _, _ => isFalse id
  | .topMid _, .wirePair _ _ | .topMid _, .andMid _ _ | .topMid _, .orAuxPair _ _ _ _
  | .topMid _, .orMid _ _ _ | .topMid _, .pZero _ | .topMid _, .topMid _
  | .topMid _, .pM _ | .topMid _, .outMid _ => isFalse id
  | .pM _, .andMid _ _ | .pM _, .orAuxPair _ _ _ _ | .pM _, .orMid _ _ _
  | .pM _, .pZero _ | .pM _, .topPair _ _ | .pM _, .topMid _
  | .pM _, .pM _ | .pM _, .outMid _ => isFalse id
  | .outMid _, .wirePair _ _ | .outMid _, .andMid _ _ | .outMid _, .orAuxPair _ _ _ _
  | .outMid _, .orMid _ _ _ | .outMid _, .pZero _ | .outMid _, .topMid _
  | .outMid _, .outMid _ => isFalse id

private lemma sec5HalfAdj_irrefl {k : ℕ} {inst : MonotoneCircuitValueInstance}
    (u : Sec5Vertex k inst) : ¬ sec5HalfAdj u u := by
  cases u <;> simp [sec5HalfAdj]

/-- Underlying simple graph of Section 5's $N_k(\text{inst})$. -/
def sec5SimpleGraph (k : ℕ) (inst : MonotoneCircuitValueInstance) :
    SimpleGraph (Sec5Vertex k inst) where
  Adj u v := sec5HalfAdj u v ∨ sec5HalfAdj v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => h.elim (sec5HalfAdj_irrefl u) (sec5HalfAdj_irrefl u)⟩

instance instDecidableRelSec5SimpleGraph (k : ℕ) (inst : MonotoneCircuitValueInstance) :
    DecidableRel (sec5SimpleGraph k inst).Adj :=
  fun u v => inferInstanceAs (Decidable (sec5HalfAdj u v ∨ sec5HalfAdj v u))

/-- Exact Section 5 vertex-colored graph $N_k(\text{inst})$ (`k-tinhofer.tex:478-580`, Fig. 4). -/
abbrev sec5Graph (k : ℕ) (inst : MonotoneCircuitValueInstance) :
    VertexColoredGraph (Sec5Vertex k inst) (Sec5Color k inst) where
  graph := sec5SimpleGraph k inst
  color := sec5Color

/-! ### 3. Concrete Monotone Circuit Instances `cOneAndOne` ($1 \land 1$) and `cZeroAndZero` -/

/-- Single-gate two-input AND monotone circuit `(x₀, x₁) ↦ x₀ ∧ x₁`. -/
abbrev singleAndCircuit : Circuit Monotone.signature 2 1 where
  size := 1
  program := Program.gate Program.empty
    { op := Monotone.Op.and
      wires := fun b => Wire.input b }
  outputs := fun _ => Wire.gate 0

/-- Yes-instance `C₁ = (1 ∧ 1)` of `MonotoneCircuitValue` (evaluates to `true`). -/
abbrev cOneAndOne : MonotoneCircuitValueInstance where
  arity := 2
  circuit := singleAndCircuit
  input := fun _ => true

/-- No-instance `C₀ = (0 ∧ 0)` of `MonotoneCircuitValue` (evaluates to `false`). -/
abbrev cZeroAndZero : MonotoneCircuitValueInstance where
  arity := 2
  circuit := singleAndCircuit
  input := fun _ => false

/-- `cOneAndOne` evaluates to `1` (`true`). -/
theorem cOneAndOne_mem_MonotoneCircuitValue : cOneAndOne ∈ MonotoneCircuitValue := by
  rfl

/-- `cZeroAndZero` evaluates to `0` (`false`). -/
theorem cZeroAndZero_notMem_MonotoneCircuitValue : cZeroAndZero ∉ MonotoneCircuitValue := by
  intro h
  cases h

private lemma fin_cZero_size_eq_zero (g : Fin cZeroAndZero.circuit.size) : g = 0 := by
  ext
  exact Nat.lt_one_iff.mp g.isLt

private lemma no_orGate_cZeroAndZero
    (g : {g : Fin cZeroAndZero.circuit.size //
      (cZeroAndZero.circuit.program.lines g).op = Monotone.Op.or}) : False := by
  rcases g with ⟨g₀, hg_op⟩
  rw [fin_cZero_size_eq_zero g₀] at hg_op
  cases hg_op

private lemma isConstOneWire_cZeroAndZero
    (w : Wire cZeroAndZero.arity cZeroAndZero.circuit.size) :
    isConstOneWire cZeroAndZero w = false := by
  rcases w with ⟨i, hi⟩ | g
  · change i < 2 at hi
    rcases i with _ | _ | i
    · rfl
    · rfl
    · omega
  · rw [fin_cZero_size_eq_zero g]
    rfl

/-! ### 4. Parity Invariant and Refutation of `Lemma 5.1` (`lemma:comp-k-not-k+1-tin`) -/

/-- Flip bit $\delta_\varphi(P_{\text{idx}}) \in \mathbb{Z}/2\mathbb{Z}$ of an automorphism
$\varphi$ of `sec5Graph k inst` on pair $P_1, \dots, P_{k+4}$ (`idx : Fin (k + 4)`). -/
def sec5TopPairFlip {k : ℕ} {inst : MonotoneCircuitValueInstance}
    (φ : ColoredAut (sec5Graph k inst)) (idx : Fin (k + 4)) : ZMod 2 :=
  match φ (.topPair idx 0) with
  | .topPair _ bit => bit
  | _ => 0

/-- Predicate that $\varphi$ flips the top output pair $P_m$ (`k-tinhofer.tex:695`). -/
def FlipsPM {k : ℕ} {inst : MonotoneCircuitValueInstance}
    (φ : ColoredAut (sec5Graph k inst)) : Prop :=
  φ (.pM 0) = .pM 1 ∧ φ (.pM 1) = .pM 0

private lemma sec5_aut_topPair {k : ℕ} {inst : MonotoneCircuitValueInstance}
    (φ : ColoredAut (sec5Graph k inst)) (idx : Fin (k + 4)) (bit : ZMod 2) :
    φ (.topPair idx bit) = .topPair idx (bit + sec5TopPairFlip φ idx) := by
  have hc0 := φ.color_apply (.topPair idx 0)
  cases h0 : φ (.topPair idx 0) with
  | wirePair _ _ =>
    rw [h0] at hc0; dsimp only [sec5Graph, sec5Color] at hc0; split_ifs at hc0
  | andMid _ _ | orAuxPair _ _ _ _ | orMid _ _ _ | pZero _ | topMid _ | pM _ | outMid _ =>
    rw [h0] at hc0; cases hc0
  | topPair idx₀ b₀ =>
    rw [h0] at hc0
    cases Sec5Color.topPair.inj hc0
    have hflip : sec5TopPairFlip φ idx = b₀ := by
      unfold sec5TopPairFlip
      rw [h0]
    rw [hflip]
    rcases zmod2_eq_zero_or_one bit with rfl | rfl
    · rw [zero_add, h0]
    · have hc1 := φ.color_apply (.topPair idx 1)
      cases h1 : φ (.topPair idx 1) with
      | wirePair _ _ =>
        rw [h1] at hc1; dsimp only [sec5Graph, sec5Color] at hc1; split_ifs at hc1
      | andMid _ _ | orAuxPair _ _ _ _ | orMid _ _ _ | pZero _ | topMid _ | pM _ | outMid _ =>
        rw [h1] at hc1; cases hc1
      | topPair idx₁ b₁ =>
        rw [h1] at hc1
        cases Sec5Color.topPair.inj hc1
        have hne : b₀ ≠ b₁ := fun heq => by
          have hinj : (Sec5Vertex.topPair idx 0 : Sec5Vertex k inst) = .topPair idx 1 :=
            φ.toEquiv.injective (h0.trans (heq ▸ h1.symm))
          cases hinj
        rw [zmod2_eq_or_add_one hne, add_comm]

/-- **Universal Parity Invariant on $N_k(\text{inst})$**: for **every** $k \in \mathbb{N}$,
**every** monotone circuit `inst`, and **every** color-preserving automorphism $\varphi$ of
`sec5Graph k inst`, the number of flipped pairs among $P_1, \dots, P_{k+4}$ is **even**
(never odd!), because $P_1, \dots, P_{k+4}$ are the external pairs of $X_{k+4}$. -/
theorem even_flips_topPairs_sec5Graph (k : ℕ) (inst : MonotoneCircuitValueInstance)
    (φ : ColoredAut (sec5Graph k inst)) :
    ¬ Odd ((Finset.univ.filter (fun idx : Fin (k + 4) =>
      sec5TopPairFlip φ idx = 1)).card) := by
  let x₀ : EvenBitVec (Fin (k + 4)) := ⟨0, by simp⟩
  have hc := φ.color_apply (.topMid x₀)
  obtain ⟨x', hx⟩ : ∃ x', φ (.topMid x₀) = .topMid x' := by
    cases hx : φ (.topMid x₀) with
    | wirePair _ _ =>
      rw [hx] at hc; dsimp only [sec5Graph, sec5Color] at hc; split_ifs at hc
    | andMid _ _ | orAuxPair _ _ _ _ | orMid _ _ _ | pZero _ | topPair _ _ | pM _ | outMid _ =>
      rw [hx] at hc; cases hc
    | topMid x' => exact ⟨x', rfl⟩
  have hbits : ∀ idx : Fin (k + 4), x'.1 idx = sec5TopPairFlip φ idx := by
    intro idx
    have hadj : (sec5Graph k inst).graph.Adj (.topMid x₀) (.topPair idx 0) :=
      Or.inl rfl
    have hadj' : (sec5Graph k inst).graph.Adj (φ (.topMid x₀)) (φ (.topPair idx 0)) :=
      φ.adj_apply_iff.mpr hadj
    rw [hx, sec5_aut_topPair, zero_add] at hadj'
    rcases hadj' with h | h
    · exact h
    · cases h
  have hsum0 : (∑ idx : Fin (k + 4), sec5TopPairFlip φ idx) = 0 := by
    have h := Finset.sum_congr rfl fun idx (_ : idx ∈ Finset.univ) => (hbits idx).symm
    exact h.trans x'.2
  have hcard_cast : (∑ idx : Fin (k + 4), sec5TopPairFlip φ idx) =
      ((Finset.univ.filter (fun idx : Fin (k + 4) =>
        sec5TopPairFlip φ idx = 1)).card : ZMod 2) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun idx _ => ?_
    rcases zmod2_eq_zero_or_one (sec5TopPairFlip φ idx) with hb | hb <;>
      rw [hb] <;> decide
  rw [hcard_cast] at hsum0
  have heven : Even ((Finset.univ.filter (fun idx : Fin (k + 4) =>
      sec5TopPairFlip φ idx = 1)).card) :=
    ZMod.natCast_eq_zero_iff_even.mp hsum0
  exact Nat.not_odd_iff_even.mpr heven

/-- Explicit automorphism of `sec5Graph k cZeroAndZero` for $k \ge 1$ that flips $P_m$ (as well
as both constant-$0$ input wires, $P_3$, and $P_{k+3}$, while fixing $P_0, P_1, P_2$, the AND
output wire, and $P_{k+4}$). -/
def flipPMAut {k : ℕ} (hk : 1 ≤ k) : ColoredAut (sec5Graph k cZeroAndZero) :=
  let idx₂ : Fin (k + 4) := ⟨2, by omega⟩
  let idxK2 : Fin (k + 4) := ⟨k + 2, by omega⟩
  have hne_idx : idx₂ ≠ idxK2 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [idx₂, idxK2] at hv
    omega
  let δTop : Fin (k + 4) → ZMod 2 := Pi.single idx₂ 1 + Pi.single idxK2 1
  have hδTop_sum : (∑ idx : Fin (k + 4), δTop idx) = 0 := by
    simp only [δTop, Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single']
    decide
  let dAnd : Fin 3 → ZMod 2 := ![1, 1, 0]
  have hdAnd_sum : (∑ t : Fin 3, dAnd t) = 0 := by decide
  let dOut : Fin 3 → ZMod 2 := ![1, 0, 1]
  have hdOut_sum : (∑ t : Fin 3, dOut t) = 0 := by decide
  let f : Sec5Vertex k cZeroAndZero → Sec5Vertex k cZeroAndZero
    | .wirePair (.input i) bit => .wirePair (.input i) (bit + 1)
    | .wirePair (.gate g) bit => .wirePair (.gate g) bit
    | .andMid g x => .andMid g ⟨x.1 + dAnd, by
        simp only [Pi.add_apply, Finset.sum_add_distrib, x.2, hdAnd_sum, add_zero]⟩
    | .orAuxPair g br cp bit => .orAuxPair g br cp bit
    | .orMid g br x => .orMid g br x
    | .pZero bit => .pZero bit
    | .topPair idx bit => .topPair idx (bit + δTop idx)
    | .topMid x => .topMid ⟨x.1 + δTop, by
        simp only [Pi.add_apply, Finset.sum_add_distrib, x.2, hδTop_sum, add_zero]⟩
    | .pM bit => .pM (bit + 1)
    | .outMid y => .outMid ⟨y.1 + dOut, by
        simp only [Pi.add_apply, Finset.sum_add_distrib, y.2, hdOut_sum, add_zero]⟩
  have hf_inv : ∀ v, f (f v) = v := by
    intro v
    cases v with
    | wirePair w bit =>
      cases w <;> simp [f, CharTwo.add_cancel_right]
    | andMid g x =>
      simp only [f, Sec5Vertex.andMid.injEq, true_and]
      ext t; exact CharTwo.add_cancel_right (x.1 t) (dAnd t)
    | orAuxPair _ _ _ _ | orMid _ _ _ | pZero _ => rfl
    | topPair idx bit => simp [f, CharTwo.add_cancel_right]
    | topMid x =>
      simp only [f, Sec5Vertex.topMid.injEq]
      ext idx; exact CharTwo.add_cancel_right (x.1 idx) (δTop idx)
    | pM bit => simp [f, CharTwo.add_cancel_right]
    | outMid y =>
      simp only [f, Sec5Vertex.outMid.injEq]
      ext t; exact CharTwo.add_cancel_right (y.1 t) (dOut t)
  have hf_half : ∀ u v, sec5HalfAdj u v → sec5HalfAdj (f u) (f v) := by
    intro u v h
    cases u with
    | wirePair _ _ | topPair _ _ => exact False.elim h
    | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
    | andMid g x =>
      cases v with
      | wirePair w bit =>
        obtain ⟨t, rfl, rfl⟩ := h
        have hg0 : g = ⟨0, rfl⟩ := Subtype.ext (fin_cZero_size_eq_zero g.1)
        subst hg0
        rcases t with ⟨_ | _ | _ | t, ht⟩
        · have ht0 : (⟨0, ht⟩ : Fin 3) = 0 := rfl
          rw [ht0]
          exact ⟨0, rfl, rfl⟩
        · have ht1 : (⟨1, ht⟩ : Fin 3) = 1 := rfl
          rw [ht1]
          exact ⟨1, rfl, rfl⟩
        · have ht2 : (⟨2, ht⟩ : Fin 3) = 2 := rfl
          rw [ht2]
          exact ⟨2, rfl, by simp [dAnd]⟩
        · omega
      | _ => exact False.elim h
    | pZero b₁ =>
      cases v with
      | wirePair w b₂ =>
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
      | topPair idx b₂ =>
        obtain ⟨hidx, rfl⟩ := h
        have h1 : idx ≠ idx₂ := fun heq => by
          have hv := congrArg Fin.val heq; dsimp [idx₂] at hv; omega
        have h2 : idx ≠ idxK2 := fun heq => by
          have hv := congrArg Fin.val heq; dsimp [idxK2] at hv; omega
        have h0 : δTop idx = 0 := by
          simp [δTop, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
        exact ⟨hidx, by simp [h0]⟩
      | _ => exact False.elim h
    | topMid x =>
      cases v with
      | topPair idx bit => subst h; rfl
      | _ => exact False.elim h
    | outMid y =>
      cases v with
      | topPair idx bit =>
        rcases h with ⟨hidx, rfl⟩ | ⟨hidx, rfl⟩
        · left
          have heq_idx : idx = idxK2 := Fin.ext hidx
          subst heq_idx
          refine ⟨rfl, ?_⟩
          simp [δTop, dOut, Pi.single_eq_same, Pi.single_eq_of_ne hne_idx.symm]
        · right
          have hne1 : idx ≠ idx₂ := fun heq => by
            have hv := congrArg Fin.val heq; dsimp [idx₂] at hv; omega
          have hne2 : idx ≠ idxK2 := fun heq => by
            have hv := congrArg Fin.val heq; dsimp [idxK2] at hv; omega
          refine ⟨hidx, ?_⟩
          simp [δTop, dOut, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
      | pM bit => subst h; rfl
      | _ => exact False.elim h
    | pM b₁ =>
      cases v with
      | wirePair w b₂ =>
        obtain ⟨hz, rfl⟩ := h
        rcases w with i | g
        · exact ⟨hz, rfl⟩
        · rw [fin_cZero_size_eq_zero g] at hz
          cases hz
      | _ => exact False.elim h
  { toIso :=
      { toFun := f
        invFun := f
        left_inv := hf_inv
        right_inv := hf_inv
        map_rel_iff' := fun {u v} =>
          ⟨fun h => by
            have h' : (sec5SimpleGraph k cZeroAndZero).Adj (f (f u)) (f (f v)) :=
              h.elim (fun h1 => Or.inl (hf_half (f u) (f v) h1))
                (fun h2 => Or.inr (hf_half (f v) (f u) h2))
            rwa [hf_inv, hf_inv] at h',
           fun h => h.elim (fun h1 => Or.inl (hf_half u v h1))
             (fun h2 => Or.inr (hf_half v u h2))⟩ }
    map_color := fun v => by
      cases v with
      | wirePair w bit =>
        cases w with
        | input i => rfl
        | gate g => rfl
      | andMid _ _ | orAuxPair _ _ _ _ | orMid _ _ _ | pZero _
      | topPair _ _ | topMid _ | pM _ | outMid _ => rfl }

/-- **Refutation of `Lemma 5.1` (`lemma:comp-k-not-k+1-tin`, `k-tinhofer.tex:693-696`)**:
For every $k \ge 1$, `flipPMAut hk` is a color-preserving automorphism of
`sec5Graph k cZeroAndZero` that flips $P_m$, whereas the number of flipped pairs among
$P_1, \dots, P_{k+4}$ is **not** odd (it is always even). -/
theorem not_lemma_comp_k_not_succ_tin {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∀ φ : ColoredAut (sec5Graph k cZeroAndZero),
        (FlipsPM φ ↔
          Odd ((Finset.univ.filter (fun idx : Fin (k + 4) =>
            sec5TopPairFlip φ idx = 1)).card)) := by
  intro hall
  have hflip : FlipsPM (flipPMAut hk) := ⟨rfl, rfl⟩
  exact even_flips_topPairs_sec5Graph k cZeroAndZero (flipPMAut hk)
    ((hall (flipPMAut hk)).mp hflip)

/-! ### 5. Refutation of `Claim 5.2` (`claim:c-1`, `k-tinhofer.tex:701-704`) for All $k \ge 0$ -/

/-- Universal nontrivial automorphism of `sec5Graph k inst` (for **every** $k \in \mathbb{N}$ and
**every** monotone circuit `inst`) that swaps $P_{k+3}$ and swaps $P_{k+4}$ while fixing $P_m$ and
all circuit vertices. -/
def swapLastTwoTopPairsAut (k : ℕ) (inst : MonotoneCircuitValueInstance) :
    ColoredAut (sec5Graph k inst) :=
  let idxA : Fin (k + 4) := ⟨k + 2, by omega⟩
  let idxB : Fin (k + 4) := ⟨k + 3, by omega⟩
  have hneAB : idxA ≠ idxB := by
    intro h; have := congrArg Fin.val h; dsimp [idxA, idxB] at this; omega
  let δTop : Fin (k + 4) → ZMod 2 := Pi.single idxA 1 + Pi.single idxB 1
  have hδTop_sum : (∑ idx : Fin (k + 4), δTop idx) = 0 := by
    simp only [δTop, Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single']
    decide
  let dOut : Fin 3 → ZMod 2 := ![1, 1, 0]
  have hdOut_sum : (∑ t : Fin 3, dOut t) = 0 := by decide
  let f : Sec5Vertex k inst → Sec5Vertex k inst
    | .topPair idx bit => .topPair idx (bit + δTop idx)
    | .topMid x => .topMid ⟨x.1 + δTop, by
        simp only [Pi.add_apply, Finset.sum_add_distrib, x.2, hδTop_sum, add_zero]⟩
    | .outMid y => .outMid ⟨y.1 + dOut, by
        simp only [Pi.add_apply, Finset.sum_add_distrib, y.2, hdOut_sum, add_zero]⟩
    | v => v
  have hf_inv : ∀ v, f (f v) = v := by
    intro v
    cases v with
    | topPair idx bit => simp [f, CharTwo.add_cancel_right]
    | topMid x =>
      simp only [f, Sec5Vertex.topMid.injEq]
      ext idx; exact CharTwo.add_cancel_right (x.1 idx) (δTop idx)
    | outMid y =>
      simp only [f, Sec5Vertex.outMid.injEq]
      ext t; exact CharTwo.add_cancel_right (y.1 t) (dOut t)
    | wirePair _ _ | andMid _ _ | orAuxPair _ _ _ _ | orMid _ _ _ | pZero _ | pM _ => rfl
  have hf_half : ∀ u v, sec5HalfAdj u v → sec5HalfAdj (f u) (f v) := by
    intro u v h
    cases u <;> cases v <;> try exact h
    · -- `pZero b₁` and `topPair idx b₂`
      rename_i b₁ idx b₂
      obtain ⟨hidx, rfl⟩ := h
      have h0 : δTop idx = 0 := by
        have h1 : idx ≠ idxA := fun heq => by
          have := congrArg Fin.val heq; dsimp [idxA] at this; omega
        have h2 : idx ≠ idxB := fun heq => by
          have := congrArg Fin.val heq; dsimp [idxB] at this; omega
        simp [δTop, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
      exact ⟨hidx, by simp [h0]⟩
    · -- `topMid x` and `topPair idx bit`
      subst h; rfl
    · -- `outMid y` and `topPair idx bit`
      rename_i y idx bit
      rcases h with ⟨hidx, rfl⟩ | ⟨hidx, rfl⟩
      · left
        have heqA : idx = idxA := Fin.ext hidx
        subst heqA
        refine ⟨rfl, ?_⟩
        simp [δTop, dOut, Pi.single_eq_same, Pi.single_eq_of_ne hneAB]
      · right
        have heqB : idx = idxB := Fin.ext hidx
        subst heqB
        refine ⟨rfl, ?_⟩
        simp [δTop, dOut, Pi.single_eq_same, Pi.single_eq_of_ne hneAB.symm]
    · -- `outMid y` and `pM bit`
      subst h
      simp [f, dOut, sec5HalfAdj]
  { toIso :=
      { toFun := f
        invFun := f
        left_inv := hf_inv
        right_inv := hf_inv
        map_rel_iff' := fun {u v} =>
          ⟨fun h => by
            have h' : (sec5SimpleGraph k inst).Adj (f (f u)) (f (f v)) :=
              h.elim (fun h1 => Or.inl (hf_half (f u) (f v) h1))
                (fun h2 => Or.inr (hf_half (f v) (f u) h2))
            rwa [hf_inv, hf_inv] at h',
           fun h => h.elim (fun h1 => Or.inl (hf_half u v h1))
             (fun h2 => Or.inr (hf_half v u h2))⟩ }
    map_color := fun v => by cases v <;> rfl }

/-- For **every** $k \in \mathbb{N}$ and **every** monotone circuit instance `inst`,
`sec5Graph k inst` is **not discrete** (pair $P_{k+3}$ never splits under color refinement). -/
theorem not_isDiscrete_sec5Graph (k : ℕ) (inst : MonotoneCircuitValueInstance) :
    ¬ (sec5Graph k inst).IsDiscrete := by
  intro hdisc
  let idxA : Fin (k + 4) := ⟨k + 2, by omega⟩
  let φ := swapLastTwoTopPairsAut k inst
  have hswap : φ (.topPair idxA 0) = .topPair idxA 1 := by
    change Sec5Vertex.topPair idxA (0 + _) = _
    dsimp only [idxA]
    simp [Pi.single_eq_same]
  have horb : (sec5Graph k inst).orbitSetoid (.topPair idxA 0) (.topPair idxA 1) :=
    ⟨φ, Subgroup.mem_top φ, hswap⟩
  have hstab : (sec5Graph k inst).stablePartition (.topPair idxA 0) (.topPair idxA 1) :=
    PaperLib.SimpleGraph.orbitSetoid_le_ker_stableColoring ⊤ horb
  rw [hdisc] at hstab
  cases hstab

/-- **Refutation of `Claim 5.2` (`claim:c-1`, `k-tinhofer.tex:701-704`)**:
For every $k \ge 0$, `cOneAndOne` evaluates to `1`, yet `sec5Graph k cOneAndOne` is **not**
discrete. -/
theorem not_claim_c_1 (k : ℕ) :
    ¬ ∀ inst : MonotoneCircuitValueInstance,
        inst ∈ MonotoneCircuitValue → (sec5Graph k inst).IsDiscrete :=
  fun hall => not_isDiscrete_sec5Graph k cOneAndOne
    (hall cOneAndOne cOneAndOne_mem_MonotoneCircuitValue)

/-! ### 6. Refutation of `Claim 5.3` (`claim:c-0`, `k-tinhofer.tex:708-711`) for All $k \ge 1$ -/

private lemma card_evenBitVec_fin_coord_eq {m : ℕ} (hm : 2 ≤ m) (idx : Fin m) :
    (Finset.univ.filter (fun x : EvenBitVec (Fin m) => x.1 idx = 0)).card =
      (Finset.univ.filter (fun x : EvenBitVec (Fin m) => x.1 idx = 1)).card := by
  let idx' : Fin m := if idx.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne : idx' ≠ idx := by
    intro h
    have hv := congrArg Fin.val h
    simp only [idx'] at hv
    split_ifs at hv <;> simp only at hv <;> omega
  let toggle (x : EvenBitVec (Fin m)) : EvenBitVec (Fin m) :=
    ⟨x.1 + Pi.single idx 1 + Pi.single idx' 1, by
      simp only [Pi.add_apply, Finset.sum_add_distrib, x.2, Fintype.sum_pi_single', zero_add]
      decide⟩
  have htoggle_inv : ∀ x : EvenBitVec (Fin m), toggle (toggle x) = x := by
    intro x
    ext t
    simp only [toggle, Pi.add_apply]
    abel_nf
    simp
  refine Finset.card_bij (fun x _ => toggle x)
    (fun x hx => by
      have hx0 : x.1 idx = 0 := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [toggle, hx0, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm])
    (fun x₁ _ x₂ _ h => by
      have ht := congrArg toggle h
      rwa [htoggle_inv, htoggle_inv] at ht)
    (fun x hx => ⟨toggle x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hx1 : x.1 idx = 1 := (Finset.mem_filter.mp hx).2
      simp [toggle, hx1, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]⟩,
      htoggle_inv x⟩)

private lemma card_filter_cond {α : Type*} (s : Finset α)
    (P : α → Prop) [DecidablePred P] (cond : Prop) [Decidable cond] (a₀ : α)
    (hyes : cond → ∀ z, z ∈ s ∧ P z ↔ z = a₀)
    (hno : ¬ cond → ∀ z, z ∈ s → ¬ P z) :
    (s.filter P).card = if cond then 1 else 0 := by
  split_ifs with hc
  · rw [Finset.card_eq_one]
    refine ⟨a₀, ?_⟩
    ext z
    simp [Finset.mem_filter, hyes hc z]
  · rw [Finset.card_eq_zero]
    ext z
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    exact hno hc z

private lemma card_neighbor_filter_param_eq_of_empty {ι V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ι → V) (i₁ i₂ : ι)
    (P : V → Prop) [DecidablePred P]
    (hnone : ∀ i z, G.Adj (f i) z → ¬ P z) :
    ((G.neighborFinset (f i₁)).filter P).card =
      ((G.neighborFinset (f i₂)).filter P).card := by
  classical
  have hemp : ∀ i, (G.neighborFinset (f i)).filter P = ∅ := by
    intro i; ext z
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
      iff_false, not_and]
    exact hnone i z
  rw [hemp i₁, hemp i₂]

private lemma sec5Color_wirePair_cZero (k : ℕ)
    (w : Wire cZeroAndZero.arity cZeroAndZero.circuit.size) (b : ZMod 2) :
    sec5Color (k := k) (.wirePair w b) = .wirePair w := by
  simp [sec5Color, isConstOneWire_cZeroAndZero]

/-- Initial coloring `sec5Color` on `sec5Graph k cZeroAndZero` is **already equitable**:
color refinement splits **zero** color classes! -/
theorem isEquitable_sec5Color_cZeroAndZero (k : ℕ) :
    (sec5Graph k cZeroAndZero).graph.IsEquitable (sec5Graph k cZeroAndZero).color := by
  rw [SimpleGraph.isEquitable_iff_card_filter]
  intro u v huv col
  cases u with
  | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
  | wirePair w₁ b₁ =>
    cases v with
    | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
    | andMid _ _ | pZero _ | topPair _ _ | topMid _ | pM _ | outMid _ =>
      simp [sec5Color, isConstOneWire_cZeroAndZero] at huv
    | wirePair w₂ b₂ =>
      dsimp only [sec5Graph] at huv
      rw [sec5Color_wirePair_cZero, sec5Color_wirePair_cZero] at huv
      cases Sec5Color.wirePair.inj huv
      by_cases hbb : b₁ = b₂
      · subst hbb; rfl
      cases col with
      | wireConstOne _ _ | wirePair _ | orAuxPair _ _ _ | orMid _ _
      | topPair _ | topMid | outMid =>
        refine card_neighbor_filter_param_eq_of_empty _ (Sec5Vertex.wirePair w₁) b₁ b₂ _
          fun bit z hadj hzc => ?_
        cases z with
        | orAuxPair g _ _ _ | orMid g _ _ => exact no_orGate_cZeroAndZero g
        | wirePair _ _ | topPair _ _ | topMid _ | outMid _ =>
          exact hadj.elim (fun h => by cases h) (fun h => by cases h)
        | andMid _ _ | pZero _ | pM _ =>
          cases hzc
      | pZero =>
        have hcard : ∀ bit, (((sec5SimpleGraph k cZeroAndZero).neighborFinset
            (.wirePair w₁ bit)).filter (fun z => sec5Color z = .pZero)).card =
            if w₁ = .gate 0 then 1 else 0 := fun bit =>
          card_filter_cond _ _ (w₁ = .gate 0) (.pZero bit)
            (fun hw₁ z => by
              subst hw₁; simp only [SimpleGraph.mem_neighborFinset]
              refine ⟨fun ⟨hadj, hzc⟩ => ?_, fun h => h ▸ ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩⟩
              cases z with
              | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
              | pZero bz =>
                exact hadj.elim (fun h => by cases h) (fun h => congrArg _ h.2)
              | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc)
            (fun hw₁ z hadj hzc => by
              rw [SimpleGraph.mem_neighborFinset] at hadj
              cases z with
              | orAuxPair g _ _ _ | orMid g _ _ => exact no_orGate_cZeroAndZero g
              | pZero _ =>
                exact hadj.elim (fun h => by cases h) (fun h => hw₁ h.1)
              | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc)
        rw [hcard b₁, hcard b₂]
      | pM =>
        have hcard : ∀ bit, (((sec5SimpleGraph k cZeroAndZero).neighborFinset
            (.wirePair w₁ bit)).filter (fun z => sec5Color z = .pM)).card =
            if isConstZeroWire cZeroAndZero w₁ then 1 else 0 := fun bit =>
          card_filter_cond _ _ (isConstZeroWire cZeroAndZero w₁) (.pM bit)
            (fun hw₁ z => by
              simp only [SimpleGraph.mem_neighborFinset]
              refine ⟨fun ⟨hadj, hzc⟩ => ?_, fun h => h ▸ ⟨Or.inr ⟨hw₁, rfl⟩, rfl⟩⟩
              cases z with
              | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
              | pM bz =>
                exact hadj.elim (fun h => by cases h) (fun h => congrArg _ h.2)
              | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc)
            (fun hw₁ z hadj hzc => by
              rw [SimpleGraph.mem_neighborFinset] at hadj
              cases z with
              | orAuxPair g _ _ _ | orMid g _ _ => exact no_orGate_cZeroAndZero g
              | pM _ =>
                exact hadj.elim (fun h => by cases h) (fun h => hw₁ h.1)
              | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc)
        rw [hcard b₁, hcard b₂]
      | andMid g₀ =>
        rw [fin_cZero_size_eq_zero g₀]
        let gAnd : {g : Fin cZeroAndZero.circuit.size //
            (cZeroAndZero.circuit.program.lines g).op = Monotone.Op.and} := ⟨0, rfl⟩
        let tOfWire : Wire 2 1 → Fin 3
          | .input 0 => 0
          | .input 1 => 1
          | .gate _ => 2
        have ht_spec : ∀ t : Fin 3, andGateWire gAnd t = w₁ ↔ t = tOfWire w₁ := by
          cases w₁ with
          | input i => fin_cases i <;> (intro t; fin_cases t <;> decide)
          | gate g => fin_cases g; intro t; fin_cases t <;> decide
        have hbij : ∀ bit : ZMod 2,
            (((sec5SimpleGraph k cZeroAndZero).neighborFinset (.wirePair w₁ bit)).filter
              (fun z => sec5Color z = .andMid 0)).card =
            (Finset.univ.filter (fun x : EvenBitVec (Fin 3) => x.1 (tOfWire w₁) = bit)).card := by
          intro bit
          have heq_set : ((sec5SimpleGraph k cZeroAndZero).neighborFinset (.wirePair w₁ bit)).filter
              (fun z => sec5Color z = .andMid 0) =
              (Finset.univ.filter (fun x : EvenBitVec (Fin 3) =>
                x.1 (tOfWire w₁) = bit)).image (Sec5Vertex.andMid gAnd) := by
            ext z
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hadj, hzc⟩
              cases z with
              | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
              | andMid g' x =>
                rcases hadj with h | ⟨t, htw, hxt⟩
                · cases h
                · have hg' : g' = gAnd := Subtype.ext (fin_cZero_size_eq_zero g'.1)
                  subst hg'
                  rw [(ht_spec t).mp htw] at hxt
                  exact ⟨x, hxt, rfl⟩
              | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc
            · rintro ⟨x, hx, rfl⟩
              exact ⟨Or.inr ⟨tOfWire w₁, (ht_spec _).mpr rfl, hx⟩, rfl⟩
          rw [heq_set, Finset.card_image_of_injective _ fun _ _ h => (Sec5Vertex.andMid.inj h).2]
        rw [hbij b₁, hbij b₂]
        rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
        · rfl
        · exact card_evenBitVec_fin_coord_eq (by omega) (tOfWire w₁)
        · exact (card_evenBitVec_fin_coord_eq (by omega) (tOfWire w₁)).symm
        · rfl
  | andMid g₁ x₁ =>
    cases v with
    | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
    | wirePair _ _ | pZero _ | topPair _ _ | topMid _ | pM _ | outMid _ =>
      simp [sec5Color, isConstOneWire_cZeroAndZero] at huv
    | andMid g₂ x₂ =>
      have hg₁ : g₁ = ⟨0, rfl⟩ := Subtype.ext (fin_cZero_size_eq_zero g₁.1)
      have hg₂ : g₂ = ⟨0, rfl⟩ := Subtype.ext (fin_cZero_size_eq_zero g₂.1)
      subst hg₁ hg₂
      cases col with
      | wirePair w =>
        let gAnd : {g : Fin cZeroAndZero.circuit.size //
            (cZeroAndZero.circuit.program.lines g).op = Monotone.Op.and} := ⟨0, rfl⟩
        let tOfWire : Wire 2 1 → Fin 3
          | .input 0 => 0
          | .input 1 => 1
          | .gate _ => 2
        have ht_spec : ∀ t : Fin 3, andGateWire gAnd t = w ↔ t = tOfWire w := by
          cases w with
          | input i => fin_cases i <;> (intro t; fin_cases t <;> decide)
          | gate g => fin_cases g; intro t; fin_cases t <;> decide
        have h1 : ∀ x : EvenBitVec (Fin 3),
            (((sec5SimpleGraph k cZeroAndZero).neighborFinset (.andMid gAnd x)).filter
              (fun z => sec5Color z = .wirePair w)).card = 1 := by
          intro x
          rw [Finset.card_eq_one]
          refine ⟨.wirePair w (x.1 (tOfWire w)), ?_⟩
          ext z
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨hadj, hzc⟩
            cases z with
            | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
            | wirePair wz bz =>
              rw [sec5Color_wirePair_cZero] at hzc
              cases Sec5Color.wirePair.inj hzc
              rcases hadj with ⟨t, htw, hxt⟩ | h
              · rw [(ht_spec t).mp htw] at hxt; rw [hxt]
              · cases h
            | _ => simp [sec5Color] at hzc
          · rintro rfl
            exact ⟨Or.inl ⟨tOfWire w, (ht_spec _).mpr rfl, rfl⟩,
              by simp [sec5Color, isConstOneWire_cZeroAndZero]⟩
        rw [h1 x₁, h1 x₂]
      | _ =>
        refine card_neighbor_filter_param_eq_of_empty _ (Sec5Vertex.andMid ⟨0, rfl⟩) x₁ x₂ _
          fun x z hadj hzc => ?_
        cases z with
        | orAuxPair g _ _ _ | orMid g _ _ => exact no_orGate_cZeroAndZero g
        | wirePair wz _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc
        | _ => exact hadj.elim (fun h => by cases h) (fun h => by cases h)
  | pZero b₁ =>
    cases v with
    | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
    | wirePair _ _ | andMid _ _ | topPair _ _ | topMid _ | pM _ | outMid _ =>
      simp [sec5Color, isConstOneWire_cZeroAndZero] at huv
    | pZero b₂ =>
      cases col with
      | wirePair w =>
        have hc : ∀ bit, (((sec5SimpleGraph k cZeroAndZero).neighborFinset (.pZero bit)).filter
            (fun z => sec5Color z = .wirePair w)).card =
            if w = .gate 0 then 1 else 0 := fun bit =>
          card_filter_cond _ _ (w = .gate 0) (.wirePair (.gate 0) bit)
            (fun hw z => by
              subst hw; simp only [SimpleGraph.mem_neighborFinset]
              refine ⟨fun ⟨hadj, hzc⟩ => ?_,
                fun h => h ▸ ⟨Or.inl ⟨rfl, rfl⟩,
                  by simp [sec5Color, isConstOneWire_cZeroAndZero]⟩⟩
              cases z with
              | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
              | wirePair wz bz =>
                rw [sec5Color_wirePair_cZero] at hzc
                cases Sec5Color.wirePair.inj hzc
                exact hadj.elim (fun ⟨_, hb⟩ => hb ▸ rfl) (fun h => by cases h)
              | _ => simp [sec5Color] at hzc)
            (fun hw z hadj hzc => by
              rw [SimpleGraph.mem_neighborFinset] at hadj
              cases z with
              | orAuxPair g _ _ _ | orMid g _ _ => exact no_orGate_cZeroAndZero g
              | wirePair wz _ =>
                rw [sec5Color_wirePair_cZero] at hzc
                cases Sec5Color.wirePair.inj hzc
                exact hadj.elim (fun ⟨h1, _⟩ => hw h1) (fun h => by cases h)
              | _ => simp [sec5Color] at hzc)
        rw [hc b₁, hc b₂]
      | topPair idx =>
        have hc : ∀ bit, (((sec5SimpleGraph k cZeroAndZero).neighborFinset (.pZero bit)).filter
            (fun z => sec5Color z = .topPair idx)).card =
            if idx.val = 0 ∨ idx.val = 1 then 1 else 0 := fun bit =>
          card_filter_cond _ _ (idx.val = 0 ∨ idx.val = 1) (.topPair idx bit)
            (fun hidx z => by
              simp only [SimpleGraph.mem_neighborFinset]
              refine ⟨fun ⟨hadj, hzc⟩ => ?_, fun h => h ▸ ⟨Or.inl ⟨hidx, rfl⟩, rfl⟩⟩
              cases z with
              | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
              | topPair idx' bz =>
                cases Sec5Color.topPair.inj hzc
                exact hadj.elim (fun ⟨_, hb⟩ => hb ▸ rfl) (fun h => by cases h)
              | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc)
            (fun hidx z hadj hzc => by
              rw [SimpleGraph.mem_neighborFinset] at hadj
              cases z with
              | orAuxPair g _ _ _ | orMid g _ _ => exact no_orGate_cZeroAndZero g
              | topPair idx' _ =>
                cases Sec5Color.topPair.inj hzc
                exact hadj.elim (fun ⟨h1, _⟩ => hidx h1) (fun h => by cases h)
              | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc)
        rw [hc b₁, hc b₂]
      | _ =>
        refine card_neighbor_filter_param_eq_of_empty _ Sec5Vertex.pZero b₁ b₂ _
          fun bit z hadj hzc => ?_
        cases z with
        | orAuxPair g _ _ _ | orMid g _ _ => exact no_orGate_cZeroAndZero g
        | wirePair _ _ | topPair _ _ =>
          simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc
        | _ => exact hadj.elim (fun h => by cases h) (fun h => by cases h)
  | topPair idx₁ b₁ =>
    cases v with
    | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
    | wirePair _ _ | andMid _ _ | pZero _ | topMid _ | pM _ | outMid _ =>
      simp [sec5Color, isConstOneWire_cZeroAndZero] at huv
    | topPair idx₂ b₂ =>
      cases Sec5Color.topPair.inj huv
      cases col with
      | pZero =>
        have hc : ∀ bit, (((sec5SimpleGraph k cZeroAndZero).neighborFinset
            (.topPair idx₁ bit)).filter (fun z => sec5Color z = .pZero)).card =
            if idx₁.val = 0 ∨ idx₁.val = 1 then 1 else 0 := fun bit =>
          card_filter_cond _ _ (idx₁.val = 0 ∨ idx₁.val = 1) (.pZero bit)
            (fun hi z => by
              simp only [SimpleGraph.mem_neighborFinset]
              refine ⟨fun ⟨hadj, hzc⟩ => ?_, fun h => h ▸ ⟨Or.inr ⟨hi, rfl⟩, rfl⟩⟩
              cases z with
              | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
              | pZero bz =>
                exact hadj.elim (fun h => by cases h) (fun ⟨_, hb⟩ => hb ▸ rfl)
              | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc)
            (fun hi z hadj hzc => by
              rw [SimpleGraph.mem_neighborFinset] at hadj
              cases z with
              | orAuxPair g _ _ _ | orMid g _ _ => exact no_orGate_cZeroAndZero g
              | pZero _ =>
                exact hadj.elim (fun h => by cases h) (fun ⟨h1, _⟩ => hi h1)
              | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc)
        rw [hc b₁, hc b₂]
      | topMid =>
        have hbij : ∀ bit : ZMod 2,
            (((sec5SimpleGraph k cZeroAndZero).neighborFinset (.topPair idx₁ bit)).filter
              (fun z => sec5Color z = .topMid)).card =
            (Finset.univ.filter (fun x : EvenBitVec (Fin (k + 4)) => x.1 idx₁ = bit)).card := by
          intro bit
          have heq_set : ((sec5SimpleGraph k cZeroAndZero).neighborFinset
              (.topPair idx₁ bit)).filter (fun z => sec5Color z = .topMid) =
              (Finset.univ.filter (fun x : EvenBitVec (Fin (k + 4)) =>
                x.1 idx₁ = bit)).image Sec5Vertex.topMid := by
            ext z
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
              Finset.mem_univ, true_and]
            refine ⟨fun ⟨hadj, hzc⟩ => ?_, fun ⟨x, hx, hz⟩ => hz ▸ ⟨Or.inr hx, rfl⟩⟩
            cases z with
            | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
            | topMid x =>
              exact hadj.elim (fun h => by cases h) (fun hx => ⟨x, hx, rfl⟩)
            | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc
          rw [heq_set, Finset.card_image_of_injective _ fun _ _ => Sec5Vertex.topMid.inj]
        rw [hbij b₁, hbij b₂]
        rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
        · rfl
        · exact card_evenBitVec_fin_coord_eq (by omega) idx₁
        · exact (card_evenBitVec_fin_coord_eq (by omega) idx₁).symm
        · rfl
      | outMid =>
        by_cases hA : idx₁.val = k + 2
        · have hnotB : idx₁.val ≠ k + 3 := by omega
          have hbij : ∀ bit : ZMod 2,
              (((sec5SimpleGraph k cZeroAndZero).neighborFinset (.topPair idx₁ bit)).filter
                (fun z => sec5Color z = .outMid)).card =
              (Finset.univ.filter (fun y : EvenBitVec (Fin 3) => y.1 0 = bit)).card := by
            intro bit
            have heq_set : ((sec5SimpleGraph k cZeroAndZero).neighborFinset
                (.topPair idx₁ bit)).filter (fun z => sec5Color z = .outMid) =
                (Finset.univ.filter (fun y : EvenBitVec (Fin 3) =>
                  y.1 0 = bit)).image Sec5Vertex.outMid := by
              ext z
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
                Finset.mem_univ, true_and]
              refine ⟨fun ⟨hadj, hzc⟩ => ?_,
                fun ⟨y, hy, hz⟩ => hz ▸ ⟨Or.inr (Or.inl ⟨hA, hy⟩), rfl⟩⟩
              cases z with
              | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
              | outMid y =>
                rcases hadj with h | (⟨_, hy⟩ | ⟨hB, _⟩)
                · cases h
                · exact ⟨y, hy, rfl⟩
                · exact False.elim (hnotB hB)
              | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc
            rw [heq_set, Finset.card_image_of_injective _ fun _ _ => Sec5Vertex.outMid.inj]
          rw [hbij b₁, hbij b₂]
          rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
          · rfl
          · exact card_evenBitVec_fin_coord_eq (by omega) 0
          · exact (card_evenBitVec_fin_coord_eq (by omega) 0).symm
          · rfl
        · by_cases hB : idx₁.val = k + 3
          · have hbij : ∀ bit : ZMod 2,
                (((sec5SimpleGraph k cZeroAndZero).neighborFinset (.topPair idx₁ bit)).filter
                  (fun z => sec5Color z = .outMid)).card =
                (Finset.univ.filter (fun y : EvenBitVec (Fin 3) => y.1 1 = bit)).card := by
              intro bit
              have heq_set : ((sec5SimpleGraph k cZeroAndZero).neighborFinset
                  (.topPair idx₁ bit)).filter (fun z => sec5Color z = .outMid) =
                  (Finset.univ.filter (fun y : EvenBitVec (Fin 3) =>
                    y.1 1 = bit)).image Sec5Vertex.outMid := by
                ext z
                simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
                  Finset.mem_univ, true_and]
                refine ⟨fun ⟨hadj, hzc⟩ => ?_,
                  fun ⟨y, hy, hz⟩ => hz ▸ ⟨Or.inr (Or.inr ⟨hB, hy⟩), rfl⟩⟩
                cases z with
                | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
                | outMid y =>
                  rcases hadj with h | (⟨hA', _⟩ | ⟨_, hy⟩)
                  · cases h
                  · exact False.elim (hA hA')
                  · exact ⟨y, hy, rfl⟩
                | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc
              rw [heq_set, Finset.card_image_of_injective _ fun _ _ => Sec5Vertex.outMid.inj]
            rw [hbij b₁, hbij b₂]
            rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
              rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
            · rfl
            · exact card_evenBitVec_fin_coord_eq (by omega) 1
            · exact (card_evenBitVec_fin_coord_eq (by omega) 1).symm
            · rfl
          · refine card_neighbor_filter_param_eq_of_empty _ (Sec5Vertex.topPair idx₁) b₁ b₂ _
              fun bit z hadj hzc => ?_
            cases z with
            | orAuxPair g _ _ _ | orMid g _ _ => exact no_orGate_cZeroAndZero g
            | outMid _ =>
              rcases hadj with h | (⟨h1, _⟩ | ⟨h2, _⟩)
              · cases h
              · exact hA h1
              · exact hB h2
            | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc
      | _ =>
        refine card_neighbor_filter_param_eq_of_empty _ (Sec5Vertex.topPair idx₁) b₁ b₂ _
          fun bit z hadj hzc => ?_
        cases z with
        | orAuxPair g _ _ _ | orMid g _ _ => exact no_orGate_cZeroAndZero g
        | pZero _ | topMid _ | outMid _ => cases hzc
        | _ => exact hadj.elim (fun h => by cases h) (fun h => by cases h)
  | topMid x₁ =>
    cases v with
    | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
    | wirePair _ _ | andMid _ _ | pZero _ | topPair _ _ | pM _ | outMid _ =>
      simp [sec5Color, isConstOneWire_cZeroAndZero] at huv
    | topMid x₂ =>
      cases col with
      | topPair idx =>
        have h1 : ∀ x : EvenBitVec (Fin (k + 4)),
            (((sec5SimpleGraph k cZeroAndZero).neighborFinset (.topMid x)).filter
              (fun z => sec5Color z = .topPair idx)).card = 1 := by
          intro x
          rw [Finset.card_eq_one]
          refine ⟨.topPair idx (x.1 idx), ?_⟩
          ext z
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨hadj, hzc⟩
            cases z with
            | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
            | topPair idx' bz =>
              cases Sec5Color.topPair.inj hzc
              rcases hadj with rfl | h
              · rfl
              · cases h
            | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc
          · rintro rfl
            exact ⟨Or.inl rfl, rfl⟩
        rw [h1 x₁, h1 x₂]
      | _ =>
        refine card_neighbor_filter_param_eq_of_empty _ Sec5Vertex.topMid x₁ x₂ _
          fun x z hadj hzc => ?_
        cases z with
        | orAuxPair g _ _ _ | orMid g _ _ => exact no_orGate_cZeroAndZero g
        | topPair _ _ => cases hzc
        | _ => exact hadj.elim (fun h => by cases h) (fun h => by cases h)
  | pM b₁ =>
    cases v with
    | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
    | wirePair _ _ | andMid _ _ | pZero _ | topPair _ _ | topMid _ | outMid _ =>
      simp [sec5Color, isConstOneWire_cZeroAndZero] at huv
    | pM b₂ =>
      cases col with
      | wirePair w =>
        have hc : ∀ bit, (((sec5SimpleGraph k cZeroAndZero).neighborFinset (.pM bit)).filter
            (fun z => sec5Color z = .wirePair w)).card =
            if isConstZeroWire cZeroAndZero w then 1 else 0 := by
          intro bit
          split_ifs with hw
          · rw [Finset.card_eq_one]
            refine ⟨.wirePair w bit, ?_⟩
            ext z
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · rintro ⟨hadj, hzc⟩
              cases z with
              | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
              | wirePair wz bz =>
                rw [sec5Color_wirePair_cZero] at hzc
                cases Sec5Color.wirePair.inj hzc
                rcases hadj with ⟨_, rfl⟩ | h
                · rfl
                · cases h
              | _ => simp [sec5Color] at hzc
            · rintro rfl
              exact ⟨Or.inl ⟨hw, rfl⟩, by simp [sec5Color, isConstOneWire_cZeroAndZero]⟩
          · rw [Finset.card_eq_zero]; ext z
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
              iff_false, not_and]
            intro hadj hzc
            cases z with
            | orAuxPair g _ _ _ | orMid g _ _ => exact no_orGate_cZeroAndZero g
            | wirePair wz _ =>
              rw [sec5Color_wirePair_cZero] at hzc
              cases Sec5Color.wirePair.inj hzc
              rcases hadj with ⟨h1, _⟩ | h
              · exact hw h1
              · cases h
            | _ => simp [sec5Color] at hzc
        rw [hc b₁, hc b₂]
      | outMid =>
        have hbij : ∀ bit : ZMod 2,
            (((sec5SimpleGraph k cZeroAndZero).neighborFinset (.pM bit)).filter
              (fun z => sec5Color z = .outMid)).card =
            (Finset.univ.filter (fun y : EvenBitVec (Fin 3) => y.1 2 = bit)).card := by
          intro bit
          have heq_set : ((sec5SimpleGraph k cZeroAndZero).neighborFinset (.pM bit)).filter
              (fun z => sec5Color z = .outMid) =
              (Finset.univ.filter (fun y : EvenBitVec (Fin 3) =>
                y.1 2 = bit)).image Sec5Vertex.outMid := by
            ext z
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
              Finset.mem_univ, true_and]
            refine ⟨fun ⟨hadj, hzc⟩ => ?_, fun ⟨y, hy, hz⟩ => hz ▸ ⟨Or.inr hy, rfl⟩⟩
            cases z with
            | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
            | outMid y =>
              exact hadj.elim (fun h => by cases h) (fun hy => ⟨y, hy, rfl⟩)
            | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc
          rw [heq_set, Finset.card_image_of_injective _ fun _ _ => Sec5Vertex.outMid.inj]
        rw [hbij b₁, hbij b₂]
        rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
        · rfl
        · exact card_evenBitVec_fin_coord_eq (by omega) 2
        · exact (card_evenBitVec_fin_coord_eq (by omega) 2).symm
        · rfl
      | _ =>
        refine card_neighbor_filter_param_eq_of_empty _ Sec5Vertex.pM b₁ b₂ _
          fun bit z hadj hzc => ?_
        cases z with
        | orAuxPair g _ _ _ | orMid g _ _ => exact no_orGate_cZeroAndZero g
        | wirePair _ _ | outMid _ =>
          simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc
        | _ => exact hadj.elim (fun h => by cases h) (fun h => by cases h)
  | outMid y₁ =>
    cases v with
    | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
    | wirePair _ _ | andMid _ _ | pZero _ | topPair _ _ | topMid _ | pM _ =>
      simp [sec5Color, isConstOneWire_cZeroAndZero] at huv
    | outMid y₂ =>
      cases col with
      | topPair idx =>
        by_cases hA : idx.val = k + 2
        · have hc : ∀ y : EvenBitVec (Fin 3),
              (((sec5SimpleGraph k cZeroAndZero).neighborFinset (.outMid y)).filter
                (fun z => sec5Color z = .topPair idx)).card = 1 := by
            intro y
            rw [Finset.card_eq_one]
            refine ⟨.topPair idx (y.1 0), ?_⟩
            ext z
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · rintro ⟨hadj, hzc⟩
              cases z with
              | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
              | topPair idx' bz =>
                cases Sec5Color.topPair.inj hzc
                rcases hadj with (⟨_, rfl⟩ | ⟨hB, _⟩) | h
                · rfl
                · omega
                · cases h
              | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc
            · rintro rfl
              exact ⟨Or.inl (Or.inl ⟨hA, rfl⟩), rfl⟩
          rw [hc y₁, hc y₂]
        · by_cases hB : idx.val = k + 3
          · have hc : ∀ y : EvenBitVec (Fin 3),
                (((sec5SimpleGraph k cZeroAndZero).neighborFinset (.outMid y)).filter
                  (fun z => sec5Color z = .topPair idx)).card = 1 := by
              intro y
              rw [Finset.card_eq_one]
              refine ⟨.topPair idx (y.1 1), ?_⟩
              ext z
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
              constructor
              · rintro ⟨hadj, hzc⟩
                cases z with
                | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
                | topPair idx' bz =>
                  cases Sec5Color.topPair.inj hzc
                  rcases hadj with (⟨hA', _⟩ | ⟨_, rfl⟩) | h
                  · exact False.elim (hA hA')
                  · rfl
                  · cases h
                | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc
              · rintro rfl
                exact ⟨Or.inl (Or.inr ⟨hB, rfl⟩), rfl⟩
            rw [hc y₁, hc y₂]
          · refine card_neighbor_filter_param_eq_of_empty _ Sec5Vertex.outMid y₁ y₂ _
              fun y z hadj hzc => ?_
            cases z with
            | orAuxPair g _ _ _ | orMid g _ _ => exact no_orGate_cZeroAndZero g
            | topPair idx' _ =>
              cases Sec5Color.topPair.inj hzc
              rcases hadj with (⟨h1, _⟩ | ⟨h2, _⟩) | h
              · exact hA h1
              · exact hB h2
              · cases h
            | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc
      | pM =>
        have hc : ∀ y : EvenBitVec (Fin 3),
            (((sec5SimpleGraph k cZeroAndZero).neighborFinset (.outMid y)).filter
              (fun z => sec5Color z = .pM)).card = 1 := by
          intro y
          rw [Finset.card_eq_one]
          refine ⟨.pM (y.1 2), ?_⟩
          ext z
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨hadj, hzc⟩
            cases z with
            | orAuxPair g _ _ _ | orMid g _ _ => exact False.elim (no_orGate_cZeroAndZero g)
            | pM bz =>
              rcases hadj with rfl | h
              · rfl
              · cases h
            | _ => simp [sec5Color, isConstOneWire_cZeroAndZero] at hzc
          · rintro rfl
            exact ⟨Or.inl rfl, rfl⟩
        rw [hc y₁, hc y₂]
      | _ =>
        refine card_neighbor_filter_param_eq_of_empty _ Sec5Vertex.outMid y₁ y₂ _
          fun y z hadj hzc => ?_
        cases z with
        | orAuxPair g _ _ _ | orMid g _ _ => exact no_orGate_cZeroAndZero g
        | topPair _ _ | pM _ => cases hzc
        | _ => exact hadj.elim (fun h => by cases h) (fun h => by cases h)

/-- For **every** $k \in \mathbb{N}$, `sec5Graph k cZeroAndZero` is **not even $1$-Tinhofer**
(not refinable): `topMid` ($F$ of $X_{k+4}$) remains a single cell in $P_\emptyset(N)$, whereas
parallel edges from $P_0$ to $P_1$ and $P_2$ force $\delta(P_1) = \delta(P_2)$ in every
automorphism, separating `topMid 0` and `topMid (e_0 + e_2)` across $\mathrm{Aut}(N)$-orbits. -/
theorem not_isKTinhofer_one_sec5Graph_cZeroAndZero (k : ℕ) :
    ¬ (sec5Graph k cZeroAndZero).IsKTinhofer 1 := by
  rw [coroll_one_tinhofer_iff_isRefinable]
  intro href
  have hstab_eq : (sec5Graph k cZeroAndZero).stablePartition =
      Setoid.ker (sec5Graph k cZeroAndZero).color :=
    le_antisymm (sec5Graph k cZeroAndZero).graph.ker_stableColoring_le
      ((isEquitable_sec5Color_cZeroAndZero k).ker_le_ker_stableColoring le_rfl)
  let idx0 : Fin (k + 4) := ⟨0, by omega⟩
  let idx1 : Fin (k + 4) := ⟨1, by omega⟩
  let idx2 : Fin (k + 4) := ⟨2, by omega⟩
  let x₀ : EvenBitVec (Fin (k + 4)) := ⟨0, by simp⟩
  let x₁ : EvenBitVec (Fin (k + 4)) :=
    ⟨Pi.single idx0 1 + Pi.single idx2 1, by
      simp only [Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single']
      decide⟩
  have hsame_stab : (sec5Graph k cZeroAndZero).stablePartition (.topMid x₀) (.topMid x₁) := by
    rw [hstab_eq]; rfl
  have horb : (sec5Graph k cZeroAndZero).orbitSetoid (.topMid x₀) (.topMid x₁) := by
    change SimpleGraph.orbitSetoid (sec5Graph k cZeroAndZero).graph
      (sec5Graph k cZeroAndZero).color ⊤ (.topMid x₀) (.topMid x₁)
    rw [href]
    exact hsame_stab
  obtain ⟨φ, _, hφx⟩ := horb
  -- `φ` maps `pZero 0` to `pZero b₀`:
  have hcp0 := φ.color_apply (.pZero 0)
  obtain ⟨b₀, hp0⟩ : ∃ b₀, φ (.pZero 0) = .pZero b₀ := by
    cases hp0 : φ (.pZero 0) with
    | wirePair _ _ =>
      rw [hp0] at hcp0; dsimp only [sec5Graph, sec5Color] at hcp0
      split_ifs at hcp0
    | andMid _ _ | orAuxPair _ _ _ _ | orMid _ _ _ | topPair _ _ | topMid _ | pM _ | outMid _ =>
      rw [hp0] at hcp0; cases hcp0
    | pZero b₀ => exact ⟨b₀, rfl⟩
  -- Parallel edges `pZero 0 -- topPair idx0 0` and `pZero 0 -- topPair idx1 0` force equal flips!
  have hflip0 : sec5TopPairFlip φ idx0 = b₀ := by
    have hadj : (sec5Graph k cZeroAndZero).graph.Adj (.pZero 0) (.topPair idx0 0) :=
      Or.inl ⟨Or.inl rfl, rfl⟩
    have hadj' := φ.adj_apply_iff.mpr hadj
    rw [hp0, sec5_aut_topPair, zero_add] at hadj'
    rcases hadj' with ⟨_, hb⟩ | h
    · exact hb.symm
    · cases h
  have hflip1 : sec5TopPairFlip φ idx1 = b₀ := by
    have hadj : (sec5Graph k cZeroAndZero).graph.Adj (.pZero 0) (.topPair idx1 0) :=
      Or.inl ⟨Or.inr rfl, rfl⟩
    have hadj' := φ.adj_apply_iff.mpr hadj
    rw [hp0, sec5_aut_topPair, zero_add] at hadj'
    rcases hadj' with ⟨_, hb⟩ | h
    · exact hb.symm
    · cases h
  -- On the other hand, `φ (.topMid x₀) = .topMid x₁` forces `sec5TopPairFlip φ idx0 = 1` and
  -- `sec5TopPairFlip φ idx1 = 0`!
  have hx₀_adj0 : (sec5Graph k cZeroAndZero).graph.Adj (.topMid x₀) (.topPair idx0 0) :=
    Or.inl rfl
  have hx₀_adj0' := φ.adj_apply_iff.mpr hx₀_adj0
  rw [hφx, sec5_aut_topPair, zero_add] at hx₀_adj0'
  have hf0 : sec5TopPairFlip φ idx0 = 1 := by
    have hne02 : idx0 ≠ idx2 := by
      intro h; have := congrArg Fin.val h; simp [idx0, idx2] at this
    rcases hx₀_adj0' with h | h
    · simpa [x₁, Pi.single_eq_same, Pi.single_eq_of_ne hne02] using h.symm
    · cases h
  have hx₀_adj1 : (sec5Graph k cZeroAndZero).graph.Adj (.topMid x₀) (.topPair idx1 0) :=
    Or.inl rfl
  have hx₀_adj1' := φ.adj_apply_iff.mpr hx₀_adj1
  rw [hφx, sec5_aut_topPair, zero_add] at hx₀_adj1'
  have hf1 : sec5TopPairFlip φ idx1 = 0 := by
    have hne10 : idx1 ≠ idx0 := by
      intro h; have := congrArg Fin.val h; simp [idx1, idx0] at this
    have hne12 : idx1 ≠ idx2 := by
      intro h; have := congrArg Fin.val h; simp [idx1, idx2] at this
    rcases hx₀_adj1' with h | h
    · simpa [x₁, Pi.single_eq_of_ne hne10, Pi.single_eq_of_ne hne12] using h.symm
    · cases h
  exact one_ne_zero (hf0.symm.trans (hflip0.trans (hflip1.symm.trans hf1)))

/-- **Refutation of `Claim 5.3` (`claim:c-0`, `k-tinhofer.tex:708-711`)**:
For every $k \ge 1$, `cZeroAndZero` evaluates to `0`, yet `sec5Graph k cZeroAndZero` fails to be
$k$-Tinhofer (violating the promise of $k$-\textsc{Tinhofer-Testing}). -/
theorem not_claim_c_0 {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∀ inst : MonotoneCircuitValueInstance,
        inst ∉ MonotoneCircuitValue →
          (sec5Graph k inst).IsKTinhofer k ∧ ¬ (sec5Graph k inst).IsKTinhofer (k + 1) := by
  intro hall
  have hTin := (hall cZeroAndZero cZeroAndZero_notMem_MonotoneCircuitValue).1
  exact not_isKTinhofer_one_sec5Graph_cZeroAndZero k (hTin.mono hk)

/-- Non-vacuity witness for the Section 5 refutations: `cOneAndOne` and `cZeroAndZero` are valid
2-input, 1-gate monotone circuits evaluating to `true` and `false`, respectively. -/
theorem nonvacuity_sec5_circuits :
    cOneAndOne ∈ MonotoneCircuitValue ∧
      cZeroAndZero ∉ MonotoneCircuitValue ∧
      cOneAndOne.arity = 2 ∧
      cOneAndOne.circuit.size = 1 ∧
      cZeroAndZero.arity = 2 ∧
      cZeroAndZero.circuit.size = 1 :=
  ⟨cOneAndOne_mem_MonotoneCircuitValue, cZeroAndZero_notMem_MonotoneCircuitValue,
    rfl, rfl, rfl, rfl⟩

end Sec5Construction

end Papers.arxiv_2605_19702
