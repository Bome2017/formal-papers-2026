module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Krishan, Jayalal Sarma, "On $CC^0$
   Lower Bounds for AND via Torus Polynomials", arXiv:2607.10236,
   https://arxiv.org/abs/2607.10236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import Mathlib.Algebra.IsPrimePow
public import Papers.arxiv_2607_10236.TorusPolynomial
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circuit Models, `CC^0`, Layered Modular Circuits, and Nested Block Symmetry

This module formalizes the complexity classes `CC^0[m]` and `CC^0` (Question 1), the DAG circuit
model `ModularCircuit` with `Γ`-symmetry (Definition 2.1), `LayeredModularCircuit` and circuit
morphisms (Definition 3.1 and Lemma 3.7 setup), variable-identification / `1`-fixing restrictions
(Open Problem 2), and rooted-tree nested block symmetric groups `NestedBlockTree` (Definition 3.2)
from Krishan and Sarma (`arXiv:2607.10236`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2607_10236.CC0Mod`, `Papers.arxiv_2607_10236.CC0`,
  `Papers.arxiv_2607_10236.andLanguage`, `Papers.arxiv_2607_10236.CC0ContainsAndQuestion`:
  the circuit classes `CC^0[m]` and `CC^0 = ⋃_m CC^0[m]` and Question 1.
* `Papers.arxiv_2607_10236.NodeOp`, `Papers.arxiv_2607_10236.ModularCircuit`:
  DAG modular circuits and `Γ`-symmetry (Definition 2.1).
* `Papers.arxiv_2607_10236.LayeredModularCircuit`,
  `Papers.arxiv_2607_10236.LayeredCircuitIso`: layered prime-power modular circuits
  (Definition 3.1) and edge-preserving layer isomorphisms (Lemma 3.7).
* `Papers.arxiv_2607_10236.VarRestriction`, `Papers.arxiv_2607_10236.CollapsesToSym`:
  partial restrictions identifying variables and fixing variables to `1` (`main.tex:498-511,
  682-689`).
* `Papers.arxiv_2607_10236.NestedBlockTree`, `Papers.arxiv_2607_10236.TreeAuto`:
  rooted trees `𝒯^k_n` and nested block symmetric groups `Γ^k_n ≤ S_n` (Definition 3.2).

## Main results

* `Papers.arxiv_2607_10236.CC0Mod_subset_AC0Mod`,
  `Papers.arxiv_2607_10236.CC0_subset_iUnion_AC0Mod`:
  `CC^0[m] ⊆ AC^0[m]` and `CC^0 ⊆ ⋃ m, AC^0[m]` (`= ACC^0`).
* `Papers.arxiv_2607_10236.CollapsesToSym.exists_sym_torus_approx_and`: restricting a
  `Γ`-symmetric torus approximation of `AND_n` along a `S_k`-collapsing restriction yields a
  symmetric torus approximation of `AND_k`.
* `Papers.arxiv_2607_10236.NestedBlockTree.exists_collapsesToSym`: every branching factor `k` in
  a nested block tree `𝒯^k_n` admits a `S_k`-collapsing restriction.

## References

* Vaibhav Krishan and Jayalal Sarma, *On $CC^0$ Lower Bounds for AND via Torus Polynomials*,
  `arXiv:2607.10236` (2026).
* Richard Beigel and Jun Tarui, *On ACC*, Computational Complexity 4 (1994), 350–366.
* Benedikt Pago, *Optimal Lower Bounds for Symmetric $CC^0$ Circuits*, ICALP 2026.
-/

public section

namespace Papers.arxiv_2607_10236

open Finset
open scoped BigOperators

/-! ### 1. Complexity classes `CC^0[m]`, `CC^0`, and Question 1 -/

/-- Signature of unbounded-fan-in pure modular gates indexed by arity `k : ℕ`. -/
abbrev pureModSignature : Cslib.Circuits.Signature :=
  ⟨ℕ, id⟩

/-- Boolean interpretation of `pureModSignature` by zero-accepting `MOD_m` gates
(`main.tex:173-177`). -/
def pureModInterpretation (m : ℕ) : Cslib.Circuits.Interpretation pureModSignature Bool :=
  fun k x => modZeroFun m k x

/-- The class `CC^0[m]` of languages decided by constant-depth, polynomial-size circuits of
`MOD_m` gates (`main.tex:66`). -/
@[expose] def CC0Mod (m : ℕ) : Set (Language Bool) :=
  Cslib.Circuits.Boolean.ConstDepth (pureModInterpretation m)

/-- The class `CC^0 = ⋃_{m ∈ ℕ} CC^0[m]` (`main.tex:66`). -/
@[expose] def CC0 : Set (Language Bool) :=
  ⋃ m : ℕ, CC0Mod m

/-- The `AND` language `{1^n | n ∈ ℕ}` over `Bool`, whose `n`-th slice is `andFun n`. -/
@[expose] def andLanguage : Language Bool :=
  Language.ofSlices andFun

/-- **Question 1 (`\label{que:cczand}`, `main.tex:62-66`)**: does `CC^0` contain the `AND`
function? -/
@[expose] def CC0ContainsAndQuestion : Prop :=
  andLanguage ∈ CC0

/-- Every `CC^0[m]` language belongs to `AC^0[m]`: a zero-accepting `MOD_m` gate is a negated
`Cslib.Circuits.Boolean.modGate m` gate. -/
theorem CC0Mod_subset_AC0Mod (m : ℕ) : CC0Mod m ⊆ Cslib.Circuits.Boolean.AC0Mod m := by
  refine Cslib.Circuits.Boolean.ConstDepth.subset_of_simulation (b := 2) (c := 2) fun k => ?_
  let C₀ : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.extSignature k 1 :=
    Cslib.Circuits.Circuit.oneGate
      (σ := Cslib.Circuits.Boolean.Unbounded.extSignature) (.gate k) id
  let C₁ := Cslib.Circuits.Boolean.Unbounded.notCircuit
    Cslib.Circuits.Boolean.Unbounded.toExt C₀
  refine ⟨C₁, fun x => funext fun j => ?_, ?_, ?_⟩
  · rw [Cslib.Circuits.Boolean.Unbounded.eval_notCircuit,
      Cslib.Circuits.single_apply, pureModInterpretation, modZeroFun_eq_not_modGate]
    rfl
  · rw [Cslib.Circuits.Boolean.Unbounded.size_notCircuit]
    simp [C₀]
  · refine (Cslib.Circuits.Boolean.Unbounded.depth_notCircuit_le C₀).trans ?_
    have hd : C₀.depth ≤ 1 := (Cslib.Circuits.Circuit.depth_oneGate _ _).le
    omega

/-- **`CC^0 ⊆ ⋃ m, AC^0[m]` (`= ACC^0`, `main.tex:14`)**: every language in `CC^0` belongs to the
union of `AC^0[m]` over all moduli `m`. -/
theorem CC0_subset_iUnion_AC0Mod : CC0 ⊆ ⋃ m : ℕ, Cslib.Circuits.Boolean.AC0Mod m :=
  Set.iUnion_mono fun m => CC0Mod_subset_AC0Mod m

/-! ### 2. Polynomial degree helper under `aeval` substitution -/

/-- Substituting polynomials of total degree at most `b` into `P` scales total degree by at most
`b`. -/
theorem totalDegree_aeval_le_mul {σ τ R : Type*} [CommSemiring R] {b : ℕ}
    {f : σ → MvPolynomial τ R} (hf : ∀ i : σ, (f i).totalDegree ≤ b) (P : MvPolynomial σ R) :
    (MvPolynomial.aeval f P).totalDegree ≤ b * P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : (d.prod fun i e => f i ^ e).totalDegree ≤ d.sum fun _ e => b * e := by
    rw [Finsupp.prod, Finsupp.sum]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (MvPolynomial.totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ (hf i)).trans_eq (Nat.mul_comm _ _))
  have hsum : (d.sum fun _ e => b * e) = b * (d.sum fun _ e => e) := by
    simp only [Finsupp.sum, Finset.mul_sum]
  exact hprod.trans (hsum ▸ Nat.mul_le_mul_left b (MvPolynomial.le_totalDegree hd))

/-! ### 3. DAG modular circuits and `Γ`-symmetry (Definition 2.1, `main.tex:163-169`) -/

/-- Node labels in a modular circuit: input variable, `AND` gate, or zero-accepting `MOD_m` gate. -/
inductive NodeOp : Type where
  | input : NodeOp
  | andGate : NodeOp
  | modGate (m : ℕ) : NodeOp
  deriving DecidableEq

/-- **DAG Modular Circuit (`main.tex:163-178, 245-246`)** on `n` Boolean inputs with finite node
set `G` and directed wire set `wires g` (the incoming neighbors feeding into `g`). -/
@[ext]
structure ModularCircuit (n : ℕ) (G : Type*) [Fintype G] [DecidableEq G] where
  /-- Injection mapping the `n` input variables `x₁, ..., xₙ` to their input nodes in `G`. -/
  inputs : Fin n ↪ G
  /-- Designated output node of the circuit. -/
  output : G
  /-- Operation type of each node. -/
  op : G → NodeOp
  /-- Incoming wire set `wires g = {g' | (g' → g) ∈ W}` of each node `g`. -/
  wires : G → Finset G
  /-- Every designated input node carries label `.input`. -/
  op_inputs : ∀ i : Fin n, op (inputs i) = .input
  /-- Only designated input nodes carry label `.input`. -/
  inputs_of_op : ∀ g : G, op g = .input → ∃ i : Fin n, inputs i = g
  /-- Input nodes have in-degree zero. -/
  wires_inputs : ∀ i : Fin n, wires (inputs i) = ∅
  /-- Strict topological level grading witnessing DAG acyclicity (`0` on inputs). -/
  level : G → ℕ
  /-- Input nodes sit at topological level `0`. -/
  level_inputs : ∀ i : Fin n, level (inputs i) = 0
  /-- Non-input gates sit at positive level. -/
  level_pos_of_ne_input : ∀ g : G, op g ≠ .input → 1 ≤ level g
  /-- Every wire strictly increases topological level. -/
  level_lt_of_mem_wires : ∀ {g g' : G}, g' ∈ wires g → level g' < level g

namespace ModularCircuit

variable {n : ℕ} {G : Type*} [Fintype G] [DecidableEq G] (C : ModularCircuit n G)

/-- Total node count `|G|` of the circuit. -/
@[expose] def size (C : ModularCircuit n G) : ℕ :=
  let _ := C
  Fintype.card G

/-- Circuit depth: maximum topological level across all nodes in `G`. -/
@[expose] def depth (C : ModularCircuit n G) : ℕ :=
  (univ : Finset G).sup C.level

theorem inputs_le_size (C : ModularCircuit n G) : n ≤ C.size := by
  simpa [size] using Fintype.card_le_of_injective C.inputs C.inputs.injective

/-- The gate carrier cardinality `Fintype.card G` equals `C.size`. -/
theorem card_carrier_eq_size (C : ModularCircuit n G) : Fintype.card G = C.size :=
  rfl

theorem size_pos (C : ModularCircuit n G) : 1 ≤ C.size :=
  Fintype.card_pos_iff.2 ⟨C.output⟩

theorem level_le_depth (g : G) : C.level g ≤ C.depth :=
  Finset.le_sup (mem_univ g)

/-- Well-foundedness of the incoming-wire relation, induced by `C.level`. -/
theorem wf_wires : WellFounded (fun g' g : G => g' ∈ C.wires g) :=
  Subrelation.wf (fun {_ _} h => C.level_lt_of_mem_wires h) (measure C.level).wf

/-- Evaluate every node `g : G` on Boolean input `x : BitString n` by well-founded recursion along
the DAG wires. -/
noncomputable def evalNode (x : Cslib.BitString n) : G → Bool :=
  C.wf_wires.fix fun g rec =>
    match h : C.op g with
    | .input => x (Classical.choose (C.inputs_of_op g h))
    | .andGate => decide (∀ g' : {u // u ∈ C.wires g}, rec g'.1 g'.2 = true)
    | .modGate m =>
        decide (#((C.wires g).attach.filter fun g' => rec g'.1 g'.2 = true) % m = 0)

@[simp]
theorem evalNode_input (x : Cslib.BitString n) (i : Fin n) :
    C.evalNode x (C.inputs i) = x i := by
  conv_lhs => rw [evalNode, WellFounded.fix_eq]
  split
  · next h =>
    have hi : Classical.choose (C.inputs_of_op (C.inputs i) h) = i :=
      C.inputs.injective (Classical.choose_spec (C.inputs_of_op (C.inputs i) h))
    rw [hi]
  · next h => exact absurd (C.op_inputs i) (by simp [h])
  · next m h => exact absurd (C.op_inputs i) (by simp [h])

theorem evalNode_andGate (x : Cslib.BitString n) {g : G} (hg : C.op g = .andGate) :
    C.evalNode x g = decide (∀ g' ∈ C.wires g, C.evalNode x g' = true) := by
  conv_lhs => rw [evalNode, WellFounded.fix_eq]
  split
  · next h => exact NodeOp.noConfusion (hg.symm.trans h)
  · dsimp only
    congr 1
    exact propext Subtype.forall
  · next m h => exact NodeOp.noConfusion (hg.symm.trans h)

theorem evalNode_modGate (x : Cslib.BitString n) {g : G} {m : ℕ} (hg : C.op g = .modGate m) :
    C.evalNode x g = decide (#((C.wires g).filter fun g' => C.evalNode x g' = true) % m = 0) := by
  conv_lhs => rw [evalNode, WellFounded.fix_eq]
  split
  · next h => exact NodeOp.noConfusion (hg.symm.trans h)
  · next h => exact NodeOp.noConfusion (hg.symm.trans h)
  · next m' h =>
    cases NodeOp.modGate.inj (hg.symm.trans h)
    dsimp only
    congr 2
    have hcard : #((C.wires g).attach.filter fun g' => C.evalNode x g'.1 = true) =
        #((C.wires g).filter fun g' => C.evalNode x g' = true) :=
      Finset.card_bij (fun u _ => u.1)
        (fun u hu => mem_filter.2 ⟨u.2, (mem_filter.1 hu).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (mem_filter.1 hv).1⟩,
          mem_filter.2 ⟨mem_attach _ _, (mem_filter.1 hv).2⟩, rfl⟩)
    exact congr_arg (· % m) hcard

/-- Boolean function computed at the output gate of `C`. -/
@[expose] noncomputable def eval (x : Cslib.BitString n) : Bool :=
  C.evalNode x C.output

/-- `C` computes Boolean function `f` if `C.eval x = f x` for all `x ∈ {0, 1}^n`. -/
@[expose] def Computes (f : Cslib.BooleanFunction n) : Prop :=
  ∀ x : Cslib.BitString n, C.eval x = f x

/-- Pure `CC^0[m]` circuit: every non-input node is a `.modGate m` (`main.tex:66`). -/
@[expose] def IsPureModCircuit (m : ℕ) : Prop :=
  ∀ g : G, C.op g = .input ∨ C.op g = .modGate m

/-- `CC^0[m]` circuit allowing bottom `AND` gates of fan-in at most `d₀` over the input variables
(`main.tex:246`). -/
@[expose] def IsModAndCircuit (m d₀ : ℕ) : Prop :=
  ∀ g : G, C.op g = .input ∨ C.op g = .modGate m ∨
    (C.op g = .andGate ∧ #(C.wires g) ≤ d₀ ∧ ∀ g' ∈ C.wires g, C.op g' = .input)

theorem IsPureModCircuit.toModAndCircuit {m : ℕ} (h : C.IsPureModCircuit m) (d₀ : ℕ) :
    C.IsModAndCircuit m d₀ :=
  fun g => (h g).elim Or.inl (fun hm => Or.inr (Or.inl hm))

/-- **Definition 2.1 (`main.tex:163-169`)**: a gate permutation `π' : Equiv.Perm G` extending input
permutation `π : Equiv.Perm (Fin n)` as a DAG circuit automorphism of `C`. -/
@[ext]
structure AutoExtends (π : Equiv.Perm (Fin n)) where
  /-- Underlying bijection on the circuit's gate set `G`. -/
  perm : Equiv.Perm G
  /-- Extension of `π` on the input nodes `x₁, ..., xₙ`. -/
  map_inputs : ∀ i : Fin n, perm (C.inputs i) = C.inputs (π i)
  /-- Preservation of the designated output node. -/
  map_output : perm C.output = C.output
  /-- Preservation of node operation labels. -/
  map_op : ∀ g : G, C.op (perm g) = C.op g
  /-- Preservation of directed wire connections `(g' → g)`. -/
  map_wires : ∀ g g' : G, g' ∈ C.wires g ↔ perm g' ∈ C.wires (perm g)

/-- **Definition 2.1 (`main.tex:163-169`)**: `C` is `Γ`-symmetric for `Γ ≤ S_n` if every
`π ∈ Γ` extends to a DAG circuit automorphism of `C`. -/
@[expose] def IsGroupSymmetric (Γ : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ π ∈ Γ, Nonempty (C.AutoExtends π)

/-- **Definition 2.1 (`main.tex:168`)**: `C` is symmetric if it is `S_n`-symmetric (`Γ = ⊤`). -/
@[expose] def IsSymmetric : Prop :=
  C.IsGroupSymmetric ⊤

end ModularCircuit

/-! ### 4. Layered modular circuits and layer isomorphisms (Definition 3.1 & Lemma 3.7) -/

/-- **Definition 3.1 (`main.tex:258-265`)**: a layered modular circuit of modular depth `h` on `n`
inputs with finite node set `G`.
- Layer `0` consists of the `n` input variables `inputs i`.
- Layer `1` consists of bottom `AND` gates of fan-in at most `bottomFanIn` over layer `0`.
- Layers `2, ..., h + 1` (indexed by `j : Fin h`) consist of `MOD_{layerMod j}` gates for prime
  powers `layerMod j`, where distinct moduli have distinct prime bases. -/
@[ext]
structure LayeredModularCircuit (n h : ℕ) (G : Type*) [Fintype G] [DecidableEq G] where
  /-- Injection mapping the `n` input variables `x₁, ..., xₙ` into `G`. -/
  inputs : Fin n ↪ G
  /-- Designated output node of the circuit. -/
  output : G
  /-- Maximum fan-in `d₀` of bottom-layer `AND` gates (`layer = 1`). -/
  bottomFanIn : ℕ
  /-- Prime-power modulus `q_j` used at modular layer `j : Fin h` (`layer = j + 2`). -/
  layerMod : Fin h → ℕ
  /-- Layer assignment `0, 1, ..., h + 1` of each node in `G`. -/
  layer : G → ℕ
  /-- Incoming wire set `wires g` of each node `g`. -/
  wires : G → Finset G
  /-- Every modulus `layerMod j` is a prime power (`q_j = p_j ^ c_j ≥ 2`). -/
  primePow_layerMod : ∀ j : Fin h, IsPrimePow (layerMod j)
  /-- Bullet 3 of Definition 3.1: distinct moduli use powers of distinct primes. -/
  distinct_primes : ∀ i j : Fin h, layerMod i ≠ layerMod j →
    (layerMod i).minFac ≠ (layerMod j).minFac
  /-- Layer `0` consists precisely of the `n` input nodes. -/
  layer_eq_zero_iff : ∀ g : G, layer g = 0 ↔ ∃ i : Fin n, inputs i = g
  /-- Every node sits in layers `0` through `h + 1`. -/
  layer_le : ∀ g : G, layer g ≤ h + 1
  /-- Input nodes have no incoming wires. -/
  wires_of_layer_zero : ∀ g : G, layer g = 0 → wires g = ∅
  /-- Bottom `AND` gates (`layer = 1`) take at most `bottomFanIn` inputs, all from layer `0`. -/
  wires_of_layer_one : ∀ g : G, layer g = 1 →
    #(wires g) ≤ bottomFanIn ∧ ∀ g' ∈ wires g, layer g' = 0
  /-- Modular gates (`layer ≥ 2`) read only nodes from positive strictly lower layers
  `1, ..., layer g - 1`. -/
  wires_of_layer_ge_two : ∀ g : G, 2 ≤ layer g →
    ∀ g' ∈ wires g, 1 ≤ layer g' ∧ layer g' < layer g

namespace LayeredModularCircuit

variable {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G] (C : LayeredModularCircuit n h G)

/-- Total node count `|G|` of the layered circuit. -/
@[expose] def size (C : LayeredModularCircuit n h G) : ℕ :=
  let _ := C
  Fintype.card G

theorem inputs_le_size (C : LayeredModularCircuit n h G) : n ≤ C.size := by
  simpa [size] using Fintype.card_le_of_injective C.inputs C.inputs.injective

theorem size_pos (C : LayeredModularCircuit n h G) : 1 ≤ C.size :=
  Fintype.card_pos_iff.2 ⟨C.output⟩

theorem layer_inputs (i : Fin n) : C.layer (C.inputs i) = 0 :=
  (C.layer_eq_zero_iff (C.inputs i)).2 ⟨i, rfl⟩

theorem layer_lt_of_mem_wires {g g' : G} (hg' : g' ∈ C.wires g) :
    C.layer g' < C.layer g := by
  by_cases h0 : C.layer g = 0
  · rw [C.wires_of_layer_zero g h0] at hg'
    exact absurd hg' (notMem_empty _)
  · by_cases h1 : C.layer g = 1
    · rw [(C.wires_of_layer_one g h1).2 g' hg', h1]
      exact Nat.zero_lt_one
    · exact (C.wires_of_layer_ge_two g (by omega) g' hg').2

theorem wf_wires : WellFounded (fun g' g : G => g' ∈ C.wires g) :=
  Subrelation.wf (fun {_ _} h => C.layer_lt_of_mem_wires h) (measure C.layer).wf

theorem mod_ge_two (j : Fin h) : 2 ≤ C.layerMod j :=
  (C.primePow_layerMod j).one_lt

theorem prime_minFac_layerMod (j : Fin h) : (C.layerMod j).minFac.Prime :=
  Nat.minFac_prime (C.primePow_layerMod j).ne_one

/-- Evaluate every node `g : G` of a layered modular circuit on input `x : BitString n`. -/
noncomputable def evalNode (x : Cslib.BitString n) : G → Bool :=
  C.wf_wires.fix fun g rec =>
    if hz : C.layer g = 0 then
      x (Classical.choose ((C.layer_eq_zero_iff g).1 hz))
    else if ho : C.layer g = 1 then
      decide (∀ g' : {u // u ∈ C.wires g}, rec g'.1 g'.2 = true)
    else
      have hj : C.layer g - 2 < h := by have := C.layer_le g; omega
      decide (#((C.wires g).attach.filter fun g' => rec g'.1 g'.2 = true) %
        C.layerMod ⟨C.layer g - 2, hj⟩ = 0)

@[simp]
theorem evalNode_input (x : Cslib.BitString n) (i : Fin n) :
    C.evalNode x (C.inputs i) = x i := by
  rw [evalNode, WellFounded.fix_eq, dite_eq_left (C.layer_inputs i)]
  congr 1
  exact C.inputs.injective (Classical.choose_spec ((C.layer_eq_zero_iff _).1 (C.layer_inputs i)))

theorem evalNode_layer_one (x : Cslib.BitString n) {g : G} (hg : C.layer g = 1) :
    C.evalNode x g = decide (∀ g' ∈ C.wires g, C.evalNode x g' = true) := by
  conv_lhs => rw [evalNode, WellFounded.fix_eq, dite_eq_right (by omega), dite_eq_left hg]
  dsimp only
  congr 1
  exact propext Subtype.forall

theorem evalNode_layer_ge_two (x : Cslib.BitString n) {g : G} (hg : 2 ≤ C.layer g) :
    C.evalNode x g =
      decide (#((C.wires g).filter fun g' => C.evalNode x g' = true) %
        C.layerMod ⟨C.layer g - 2, by have := C.layer_le g; omega⟩ = 0) := by
  conv_lhs => rw [evalNode, WellFounded.fix_eq, dite_eq_right (by omega), dite_eq_right (by omega)]
  dsimp only
  congr 2
  have hcard : #((C.wires g).attach.filter fun g' => C.evalNode x g'.1 = true) =
      #((C.wires g).filter fun g' => C.evalNode x g' = true) :=
    Finset.card_bij (fun u _ => u.1)
      (fun u hu => mem_filter.2 ⟨u.2, (mem_filter.1 hu).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun v hv => ⟨⟨v, (mem_filter.1 hv).1⟩,
        mem_filter.2 ⟨mem_attach _ _, (mem_filter.1 hv).2⟩, rfl⟩)
  exact congr_arg (· % C.layerMod ⟨C.layer g - 2, _⟩) hcard

/-- Boolean function computed at `C.output`. -/
@[expose] noncomputable def eval (x : Cslib.BitString n) : Bool :=
  C.evalNode x C.output

/-- Conjunction of `C.evalNode x` over the singleton `{C.output}` equals `C.eval x`. -/
theorem decide_forall_singleton_output (x : Cslib.BitString n) :
    decide (∀ g ∈ ({C.output} : Finset G), C.evalNode x g = true) = C.eval x := by
  simp [eval]

/-- `C` computes Boolean function `f` if `C.eval x = f x` for all `x ∈ {0, 1}^n`. -/
@[expose] def Computes (f : Cslib.BooleanFunction n) : Prop :=
  ∀ x : Cslib.BitString n, C.eval x = f x

end LayeredModularCircuit

/-- **Lemma 3.7 circuit isomorphism (`\label{lem:permtorus}`, `main.tex:442-448`)**: an
edge-preserving, layer-preserving bijection `ρ : G ≃ G'` between two depth-`h` layered modular
circuits `C` and `C'` sharing the same layer moduli `layerMod`, relabeling `x_i` to `y_i = x_{π i}`.
-/
@[ext]
structure LayeredCircuitIso {n h : ℕ} {G G' : Type*} [Fintype G] [DecidableEq G]
    [Fintype G'] [DecidableEq G'] (π : Equiv.Perm (Fin n))
    (C : LayeredModularCircuit n h G) (C' : LayeredModularCircuit n h G') where
  /-- Underlying bijection between gate sets `G` and `G'`. -/
  equiv : G ≃ G'
  /-- Both circuits use the same prime-power modulus at each layer. -/
  layerMod_eq : C.layerMod = C'.layerMod
  /-- `ρ` maps the `i`-th input of `C` to the `(π i)`-th input of `C'`. -/
  map_inputs : ∀ i : Fin n, equiv (C.inputs i) = C'.inputs (π i)
  /-- `ρ` maps the output node of `C` to the output node of `C'`. -/
  map_output : equiv C.output = C'.output
  /-- `ρ` preserves layer indices. -/
  map_layer : ∀ g : G, C'.layer (equiv g) = C.layer g
  /-- `ρ` preserves wire adjacency: `(g' → g) ∈ W ↔ (ρ g' → ρ g) ∈ W'`. -/
  map_wires : ∀ g g' : G, g' ∈ C.wires g ↔ equiv g' ∈ C'.wires (equiv g)

namespace LayeredModularCircuit

variable {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G] (C : LayeredModularCircuit n h G)

/-- `C` is `Γ`-symmetric if every `π ∈ Γ` extends to a `LayeredCircuitIso π C C`. -/
@[expose] def IsGroupSymmetric (Γ : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ π ∈ Γ, Nonempty (LayeredCircuitIso π C C)

/-- `C` is symmetric if it is `S_n`-symmetric (`Γ = ⊤`). -/
@[expose] def IsSymmetric : Prop :=
  C.IsGroupSymmetric ⊤

end LayeredModularCircuit

/-! ### 5. Fresh Euclid prime helper for distinct-prime De Morgan layers -/

/-- Least prime factor of `N! + 1`, strictly exceeding `N`. -/
def nextPrimeAbove (N : ℕ) : ℕ :=
  (Nat.factorial N + 1).minFac

theorem prime_nextPrimeAbove (N : ℕ) : (nextPrimeAbove N).Prime :=
  Nat.minFac_prime (by have := Nat.factorial_pos N; omega)

theorem lt_nextPrimeAbove (N : ℕ) : N < nextPrimeAbove N := by
  by_contra hle
  push Not at hle
  have hp := prime_nextPrimeAbove N
  have hdvd1 : nextPrimeAbove N ∣ Nat.factorial N := hp.dvd_factorial.2 hle
  have hdvd2 : nextPrimeAbove N ∣ Nat.factorial N + 1 := Nat.minFac_dvd _
  have hdvd_one : nextPrimeAbove N ∣ 1 := (Nat.dvd_add_right hdvd1).1 hdvd2
  exact hp.not_dvd_one hdvd_one

/-- Strictly increasing sequence of primes above `r`, bounded solely in terms of `r` and `t`. -/
def euclidPrimeSeq (r : ℕ) : ℕ → ℕ
  | 0 => nextPrimeAbove r
  | t + 1 => nextPrimeAbove (euclidPrimeSeq r t)

theorem prime_euclidPrimeSeq (r t : ℕ) : (euclidPrimeSeq r t).Prime := by
  cases t <;> exact prime_nextPrimeAbove _

theorem gt_euclidPrimeSeq (r : ℕ) : ∀ t : ℕ, r < euclidPrimeSeq r t
  | 0 => lt_nextPrimeAbove r
  | t + 1 => (gt_euclidPrimeSeq r t).trans (lt_nextPrimeAbove _)

theorem strictMono_euclidPrimeSeq (r : ℕ) : StrictMono (euclidPrimeSeq r) :=
  strictMono_nat_of_lt_succ fun t => lt_nextPrimeAbove (euclidPrimeSeq r t)

private theorem exists_euclidPrimeSeq_notMem (r : ℕ) (S : Finset ℕ) (hS : #S ≤ r) :
    ∃ t, euclidPrimeSeq r t ∉ S ∧ t ≤ r := by
  by_contra hall
  push Not at hall
  have hinj : Function.Injective (euclidPrimeSeq r) := (strictMono_euclidPrimeSeq r).injective
  have hsub : (range (r + 1)).image (euclidPrimeSeq r) ⊆ S := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hp
    by_contra hpS
    exact absurd (hall t hpS) (not_lt.2 (Nat.lt_succ_iff.1 (mem_range.1 ht)))
  have hcard := (card_image_of_injective (range (r + 1)) hinj).symm.trans_le
    ((card_le_card hsub).trans hS)
  rw [card_range] at hcard
  omega

/-- Given any finite set `S` of at most `r` primes, selects a prime `p > r` with `p ∉ S` and
`p ≤ euclidPrimeSeq r r` (a bound depending only on `r`, independent of the elements of `S`). -/
def freshPrimeAvoiding (r : ℕ) (S : Finset ℕ) (hS : #S ≤ r) : ℕ :=
  euclidPrimeSeq r (Nat.find (exists_euclidPrimeSeq_notMem r S hS))

theorem freshPrimeAvoiding_spec (r : ℕ) (S : Finset ℕ) (hS : #S ≤ r) :
    (freshPrimeAvoiding r S hS).Prime ∧
    r < freshPrimeAvoiding r S hS ∧
    freshPrimeAvoiding r S hS ∉ S ∧
    freshPrimeAvoiding r S hS ≤ euclidPrimeSeq r r := by
  unfold freshPrimeAvoiding
  set idx := Nat.find (exists_euclidPrimeSeq_notMem r S hS)
  obtain ⟨hnotMem, hle_idx⟩ := Nat.find_spec (exists_euclidPrimeSeq_notMem r S hS)
  refine ⟨prime_euclidPrimeSeq r idx, gt_euclidPrimeSeq r idx, hnotMem, ?_⟩
  rcases hle_idx.eq_or_lt with heq | hlt
  · dsimp only [idx]
    rw [heq]
  · exact (strictMono_euclidPrimeSeq r hlt).le

/-! ### 6. Variable-identification and `1`-fixing restrictions (Section 3.4 & Open Problem 2) -/

/-- Partial restriction on `n` Boolean variables onto `k` free variables (`main.tex:498-511,
682-689`): `assign i = some j` identifies `x_i` with the `j`-th remaining variable `y_j`, while
`assign i = none` fixes `x_i = 1` (`true`), with every `y_j` occurring at least once. -/
@[ext]
structure VarRestriction (n k : ℕ) where
  /-- Assignment of each original variable `i : Fin n` to `some j` (`y_j`) or `none` (`1`). -/
  assign : Fin n → Option (Fin k)
  /-- Every free variable `j : Fin k` appears at least once among the `n` coordinates. -/
  surj_some : ∀ j : Fin k, ∃ i : Fin n, assign i = some j

namespace VarRestriction

variable {n k : ℕ} (r : VarRestriction n k)

/-- Right-inverse injection `Fin k → Fin n` showing `k ≤ n`. -/
theorem card_le (r : VarRestriction n k) : k ≤ n := by
  choose sec hsec using r.surj_some
  have hinj : Function.Injective sec := fun j₁ j₂ h => by
    have h1 := hsec j₁
    rw [h, hsec j₂] at h1
    exact Option.some.inj h1.symm
  simpa using Fintype.card_le_of_injective sec hinj

/-- Lift an input `y : BitString k` to `BitString n` by setting `none`-coordinates to `true`. -/
@[expose] def liftInput (y : Cslib.BitString k) : Cslib.BitString n :=
  fun i => match r.assign i with
    | some j => y j
    | none => true

/-- On coordinates mapped by `r.assign i = some j`, `r.liftInput y` reads `y j`. -/
theorem liftInput_of_assign_eq_some (y : Cslib.BitString k) {i : Fin n} {j : Fin k}
    (hi : r.assign i = some j) : r.liftInput y i = y j := by
  simp [liftInput, hi]

/-- On coordinates fixed by `r.assign i = none`, `r.liftInput y` evaluates to `true`. -/
theorem liftInput_of_assign_eq_none (y : Cslib.BitString k) {i : Fin n}
    (hi : r.assign i = none) : r.liftInput y i = true := by
  simp [liftInput, hi]

/-- `AND_n` on `r.liftInput y` equals `AND_k y`: `1`-fixed variables are neutral for `AND`, and
each `y_j` occurs at least once. -/
theorem andFun_liftInput (y : Cslib.BitString k) :
    andFun n (r.liftInput y) = andFun k y := by
  rw [Bool.eq_iff_iff, andFun_eq_true_iff, andFun_eq_true_iff]
  refine ⟨fun hall j => ?_, fun hall i => ?_⟩
  · obtain ⟨i, hi⟩ := r.surj_some j
    have := hall i
    simpa [liftInput, hi] using this
  · simp only [liftInput]
    cases r.assign i with
    | none => rfl
    | some j => exact hall j

/-- Map each variable `i : Fin n` to `X j` (`assign i = some j`) or `1` (`assign i = none`). -/
noncomputable def varSubst {R : Type*} [CommSemiring R] (i : Fin n) : MvPolynomial (Fin k) R :=
  match r.assign i with
  | some j => MvPolynomial.X j
  | none => 1

/-- Restrict a multivariate polynomial `P ∈ R[x₁, ..., xₙ]` to `R[y₁, ..., yₖ]` along `r`. -/
noncomputable def restrictPoly {R : Type*} [CommSemiring R] (P : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin k) R :=
  MvPolynomial.aeval r.varSubst P

theorem totalDegree_restrictPoly_le {R : Type*} [CommSemiring R] (P : MvPolynomial (Fin n) R) :
    (r.restrictPoly P).totalDegree ≤ P.totalDegree := by
  classical
  refine (totalDegree_aeval_le_mul (b := 1) (fun i => ?_) P).trans (one_mul _).le
  unfold varSubst
  cases r.assign i with
  | none => simp
  | some j =>
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun d hd => ?_
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hd
    split_ifs at hd with hdj
    · subst hdj; simp
    · exact absurd rfl hd

theorem eval_restrictPoly {R : Type*} [CommRing R] (P : MvPolynomial (Fin n) R)
    (y : Cslib.BitString k) :
    MvPolynomial.eval (boolPoint R y) (r.restrictPoly P) =
      MvPolynomial.eval (boolPoint R (r.liftInput y)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [restrictPoly]
  | add p q hp hq =>
    simp only [restrictPoly, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [restrictPoly, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at hp ⊢
    rw [hp]
    congr 1
    unfold varSubst liftInput
    dsimp only [boolPoint_apply]
    cases h : r.assign i <;> simp

theorem rename_restrictPoly_of_intertwine {R : Type*} [CommSemiring R]
    {σ : Equiv.Perm (Fin k)} {π : Equiv.Perm (Fin n)}
    (hπ : ∀ i : Fin n, r.assign (π i) = (r.assign i).map σ)
    (P : MvPolynomial (Fin n) R) :
    MvPolynomial.rename σ (r.restrictPoly P) = r.restrictPoly (MvPolynomial.rename π P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [restrictPoly]
  | add p q hp hq =>
    simp only [restrictPoly, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [restrictPoly, map_mul, MvPolynomial.rename_X, MvPolynomial.aeval_X] at hp ⊢
    rw [hp]
    congr 1
    unfold varSubst
    rw [hπ i]
    cases r.assign i <;> simp

end VarRestriction

/-- **Open Problem 2 (`main.tex:677-689`)**: subgroup `Γ ≤ S_n` collapses to `S_k` under
restriction `r : VarRestriction n k` if every permutation `σ ∈ S_k` is induced on the free
variables by some `π ∈ Γ`. -/
@[expose] def CollapsesToSym {n k : ℕ} (Γ : Subgroup (Equiv.Perm (Fin n)))
    (r : VarRestriction n k) : Prop :=
  ∀ σ : Equiv.Perm (Fin k), ∃ π ∈ Γ, ∀ i : Fin n, r.assign (π i) = (r.assign i).map σ

/-- Restricting a `Γ`-symmetric polynomial along a `S_k`-collapsing restriction produces a
symmetric polynomial in `k` variables. -/
theorem CollapsesToSym.isSymmetric_restrictPoly {n k : ℕ} {R : Type*} [CommSemiring R]
    {Γ : Subgroup (Equiv.Perm (Fin n))} {r : VarRestriction n k}
    (hcol : CollapsesToSym Γ r) {P : MvPolynomial (Fin n) R}
    (hP : IsGroupSymmetricPoly Γ P) :
    (r.restrictPoly P).IsSymmetric := by
  intro σ
  obtain ⟨π, hπΓ, hπ⟩ := hcol σ
  rw [r.rename_restrictPoly_of_intertwine hπ, hP π hπΓ]

/-- Restricting a `Γ`-symmetric `(1 / (20 * n))`-torus approximation of `AND_n` along a
`S_k`-collapsing restriction yields a symmetric `(1 / (20 * k))`-torus approximation of `AND_k` of
no larger total degree (`main.tex:499-510, 677-680`). -/
theorem CollapsesToSym.exists_sym_torus_approx_and {n k : ℕ} (hk : 1 ≤ k)
    {Γ : Subgroup (Equiv.Perm (Fin n))} {r : VarRestriction n k}
    (hcol : CollapsesToSym Γ r) {P : MvPolynomial (Fin n) ℝ}
    (hP_sym : IsGroupSymmetricPoly Γ P)
    (hP_app : IsTorusApprox P (andFun n) (1 / (20 * (n : ℝ)))) :
    (r.restrictPoly P).IsSymmetric ∧
    (r.restrictPoly P).totalDegree ≤ P.totalDegree ∧
    IsTorusApprox (r.restrictPoly P) (andFun k) (1 / (20 * (k : ℝ))) := by
  refine ⟨hcol.isSymmetric_restrictPoly hP_sym, r.totalDegree_restrictPoly_le P, ?_⟩
  have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast r.card_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have herr_le : (1 : ℝ) / (20 * (n : ℝ)) ≤ 1 / (20 * (k : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨h0, _, Z, hZ⟩ := hP_app
  refine ⟨by positivity, one_div_twenty_mul_lt_quarter hk, fun y => Z (r.liftInput y), fun y => ?_⟩
  rw [r.eval_restrictPoly P y, ← r.andFun_liftInput y]
  exact (hZ (r.liftInput y)).trans herr_le

/-! ### 7. Rooted trees `𝒯^k_n` and nested block symmetric groups `Γ^k_n` (Definition 3.2) -/

/-- Root-to-leaf paths of the regular rooted tree `𝒯^k` with branching tuple `ks : List ℕ`
(Definition 3.2, `main.tex:484-490`). -/
@[expose] def TreeLeaf : List ℕ → Type
  | [] => Unit
  | k :: ks => Fin k × TreeLeaf ks

instance instFintypeTreeLeaf : (ks : List ℕ) → Fintype (TreeLeaf ks)
  | [] => inferInstanceAs (Fintype Unit)
  | k :: ks => @instFintypeProd (Fin k) (TreeLeaf ks) inferInstance (instFintypeTreeLeaf ks)

instance instDecidableEqTreeLeaf : (ks : List ℕ) → DecidableEq (TreeLeaf ks)
  | [] => inferInstanceAs (DecidableEq Unit)
  | k :: ks => @instDecidableEqProd (Fin k) (TreeLeaf ks) inferInstance (instDecidableEqTreeLeaf ks)

theorem card_treeLeaf : (ks : List ℕ) → Fintype.card (TreeLeaf ks) = ks.prod
  | [] => Fintype.card_unit
  | k :: ks => by
      change @Fintype.card (Fin k × TreeLeaf ks)
        (@instFintypeProd (Fin k) (TreeLeaf ks) inferInstance (instFintypeTreeLeaf ks)) =
        (k :: ks).prod
      rw [@Fintype.card_prod (Fin k) (TreeLeaf ks) inferInstance (instFintypeTreeLeaf ks),
        Fintype.card_fin, List.prod_cons, card_treeLeaf ks]

/-- Canonical leftmost leaf in `TreeLeaf ks` when every branching factor is positive. -/
def defaultTreeLeaf : (ks : List ℕ) → (∀ k ∈ ks, 1 ≤ k) → TreeLeaf ks
  | [], _ => ()
  | k :: ks, hpos =>
      (⟨0, hpos k List.mem_cons_self⟩,
        defaultTreeLeaf ks fun k' hk' => hpos k' (List.mem_cons_of_mem k hk'))

/-- Automorphisms `Aut(𝒯^k)` of the rooted tree with branching tuple `ks` (iterated wreath product
of symmetric groups, Definition 3.2, `main.tex:484-490`). -/
@[expose] def TreeAuto : List ℕ → Type
  | [] => Unit
  | k :: ks => Equiv.Perm (Fin k) × (Fin k → TreeAuto ks)

namespace TreeAuto

/-- Identity automorphism of `𝒯^k`. -/
def idAuto : (ks : List ℕ) → TreeAuto ks
  | [] => ()
  | _ :: ks => (1, fun _ => idAuto ks)

/-- Action of a rooted-tree automorphism on the leaf set `TreeLeaf ks`. -/
def toPerm : {ks : List ℕ} → TreeAuto ks → Equiv.Perm (TreeLeaf ks)
  | [], _ => Equiv.refl Unit
  | _ :: _, (σ, τ) =>
      { toFun := fun p => (σ p.1, (τ p.1).toPerm p.2)
        invFun := fun q => (σ.symm q.1, (τ (σ.symm q.1)).toPerm.symm q.2)
        left_inv := fun ⟨j, x⟩ => Prod.ext (by simp) (by simp)
        right_inv := fun ⟨j', y⟩ => Prod.ext (by simp) (by simp) }

@[simp]
theorem toPerm_cons_apply {k : ℕ} {ks : List ℕ} (σ : Equiv.Perm (Fin k))
    (τ : Fin k → TreeAuto ks) (j : Fin k) (x : TreeLeaf ks) :
    toPerm (ks := k :: ks) (σ, τ) (j, x) = (σ j, (τ j).toPerm x) := by
  rfl

@[simp]
theorem toPerm_idAuto : (ks : List ℕ) → (idAuto ks).toPerm = 1
  | [] => rfl
  | k :: ks => by
      ext ⟨j, x⟩
      rw [idAuto, toPerm_cons_apply]
      exact Prod.ext (by simp; rfl) (by simp [toPerm_idAuto ks]; rfl)

/-- Composition of rooted-tree automorphisms matching `Equiv.Perm` multiplication. -/
def compAuto : {ks : List ℕ} → TreeAuto ks → TreeAuto ks → TreeAuto ks
  | [], _, _ => ()
  | _ :: _, (σ₁, τ₁), (σ₂, τ₂) => (σ₁ * σ₂, fun j => compAuto (τ₁ (σ₂ j)) (τ₂ j))

@[simp]
theorem toPerm_compAuto : {ks : List ℕ} → (α β : TreeAuto ks) →
    (compAuto α β).toPerm = α.toPerm * β.toPerm
  | [], _, _ => rfl
  | k :: ks, (σ₁, τ₁), (σ₂, τ₂) => by
      ext ⟨j, x⟩
      change toPerm (ks := k :: ks) (compAuto (ks := k :: ks) (σ₁, τ₁) (σ₂, τ₂)) (j, x) =
        toPerm (ks := k :: ks) (σ₁, τ₁) (toPerm (ks := k :: ks) (σ₂, τ₂) (j, x))
      simp only [compAuto, toPerm_cons_apply, toPerm_compAuto, Equiv.Perm.mul_apply]
      rfl

/-- Inverse of a rooted-tree automorphism. -/
def invAuto : {ks : List ℕ} → TreeAuto ks → TreeAuto ks
  | [], _ => ()
  | _ :: _, (σ, τ) => (σ⁻¹, fun j' => invAuto (τ (σ⁻¹ j')))

@[simp]
theorem toPerm_invAuto : {ks : List ℕ} → (α : TreeAuto ks) →
    (invAuto α).toPerm = α.toPerm⁻¹
  | [], _ => rfl
  | k :: ks, (σ, τ) => by
      apply mul_right_cancel (b := toPerm (ks := k :: ks) (σ, τ))
      rw [inv_mul_cancel,
        ← toPerm_compAuto (ks := k :: ks) (invAuto (ks := k :: ks) (σ, τ)) (σ, τ)]
      ext ⟨j, x⟩
      change toPerm (ks := k :: ks)
        (σ⁻¹ * σ, fun i => compAuto (invAuto (τ (σ⁻¹ (σ i)))) (τ i)) (j, x) = (j, x)
      rw [toPerm_cons_apply]
      refine Prod.ext (by simp) ?_
      dsimp only
      have hj : σ⁻¹ (σ j) = j := by simp
      rw [hj]
      exact congr_arg (fun e : Equiv.Perm (TreeLeaf ks) => e x)
        ((toPerm_compAuto (invAuto (τ j)) (τ j)).trans
          (by rw [toPerm_invAuto (τ j), inv_mul_cancel]))

/-- Raw tree-leaf restriction onto `Fin k` for any branching factor `k ∈ ks` (`main.tex:499-510`).
-/
theorem exists_leaf_restriction :
    ∀ {ks : List ℕ} (_hpos : ∀ k' ∈ ks, 1 ≤ k') {k : ℕ} (_hk : k ∈ ks),
      ∃ assign : TreeLeaf ks → Option (Fin k),
        (∀ j : Fin k, ∃ x : TreeLeaf ks, assign x = some j) ∧
        (∀ σ : Equiv.Perm (Fin k), ∃ α : TreeAuto ks,
          ∀ x : TreeLeaf ks, assign (α.toPerm x) = (assign x).map σ)
  | [], _, _, hk => absurd hk List.not_mem_nil
  | k₀ :: ks, hpos, k, hk => by
      have hk₀ : 1 ≤ k₀ := hpos k₀ List.mem_cons_self
      have hpos' : ∀ k' ∈ ks, 1 ≤ k' :=
        fun k' hk' => hpos k' (List.mem_cons_of_mem k₀ hk')
      rcases List.mem_cons.1 hk with rfl | hk_tail
      · refine ⟨fun p => some p.1, fun j => ⟨(j, defaultTreeLeaf ks hpos'), rfl⟩, fun σ => ?_⟩
        refine ⟨(σ, fun _ => idAuto ks), fun ⟨j, x⟩ => ?_⟩
        change some (toPerm (ks := k :: ks) (σ, fun _ => idAuto ks) (j, x)).1 = some (σ j)
        simp
      · obtain ⟨assign', hsurj', hact'⟩ := exists_leaf_restriction hpos' hk_tail
        let z₀ : Fin k₀ := ⟨0, hk₀⟩
        refine ⟨fun p => if p.1 = z₀ then assign' p.2 else none, ?_, ?_⟩
        · intro j
          obtain ⟨x, hx⟩ := hsurj' j
          exact ⟨(z₀, x), by simp [hx]⟩
        · intro σ
          obtain ⟨α', hα'⟩ := hact' σ
          refine ⟨(1, fun j₀ => if j₀ = z₀ then α' else idAuto ks), fun ⟨j₀, x⟩ => ?_⟩
          let α₀ : TreeAuto (k₀ :: ks) := (1, fun j₀ => if j₀ = z₀ then α' else idAuto ks)
          change (if (toPerm (ks := k₀ :: ks) α₀ (j₀, x)).1 = z₀
            then assign' (toPerm (ks := k₀ :: ks) α₀ (j₀, x)).2 else none) = _
          by_cases hj : j₀ = z₀
          · subst hj
            simp [α₀, hα' x]
          · simp [α₀, hj]

end TreeAuto

/-- **Definition 3.2 (`main.tex:484-490`)**: a nested block tree `𝒯^k_n` over `[n]` with positive
branching tuple `branching = (k₁, ..., k_{h'})` and leaf labeling `leafEquiv : Fin n ≃ TreeLeaf`.
-/
structure NestedBlockTree (n : ℕ) where
  /-- Tuple `(k₁, ..., k_{h'})` of branching factors from root to leaves. -/
  branching : List ℕ
  /-- Every node above the leaves has at least `1` child. -/
  branching_pos : ∀ k ∈ branching, 1 ≤ k
  /-- Labeling of the `n` variables `x₁, ..., xₙ` by the leaves of `𝒯^k_n` (`∏ k_i = n`). -/
  leafEquiv : Fin n ≃ TreeLeaf branching

namespace NestedBlockTree

variable {n : ℕ} (T : NestedBlockTree n)

theorem prod_branching : T.branching.prod = n := by
  rw [← card_treeLeaf T.branching]
  exact (@Fintype.card_congr (Fin n) (TreeLeaf T.branching) inferInstance
    (instFintypeTreeLeaf T.branching) T.leafEquiv).symm.trans (Fintype.card_fin n)

/-- **Definition 3.2 (`main.tex:488`)**: the nested block symmetric subgroup `Γ^k_n ≤ S_n` induced
by `Aut(𝒯^k_n)` on the `n` leaves. -/
def group : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {π | ∃ α : TreeAuto T.branching,
    ∀ i : Fin n, T.leafEquiv (π i) = α.toPerm (T.leafEquiv i)}
  one_mem' := ⟨TreeAuto.idAuto T.branching, fun i => by simp⟩
  mul_mem' := by
    rintro π₁ π₂ ⟨α₁, h₁⟩ ⟨α₂, h₂⟩
    refine ⟨TreeAuto.compAuto α₁ α₂, fun i => ?_⟩
    rw [Equiv.Perm.mul_apply, h₁, h₂, TreeAuto.toPerm_compAuto, Equiv.Perm.mul_apply]
  inv_mem' := by
    rintro π ⟨α, hα⟩
    refine ⟨TreeAuto.invAuto α, fun i => ?_⟩
    rw [TreeAuto.toPerm_invAuto]
    apply α.toPerm.injective
    have h1 := hα (π⁻¹ i)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1 ⊢
    exact h1.symm

/-- Every branching factor `k ∈ T.branching` admits a partial restriction `r : VarRestriction n k`
under which `T.group` collapses to `S_k` (`main.tex:499-510`). -/
theorem exists_collapsesToSym {k : ℕ} (hk : k ∈ T.branching) :
    ∃ r : VarRestriction n k, CollapsesToSym T.group r := by
  obtain ⟨assign, hsurj, hact⟩ := TreeAuto.exists_leaf_restriction T.branching_pos hk
  refine ⟨⟨fun i => assign (T.leafEquiv i), fun j => ?_⟩, fun σ => ?_⟩
  · obtain ⟨x, hx⟩ := hsurj j
    exact ⟨T.leafEquiv.symm x, by simp [hx]⟩
  · obtain ⟨α, hα⟩ := hact σ
    let π : Equiv.Perm (Fin n) := T.leafEquiv.trans (α.toPerm.trans T.leafEquiv.symm)
    have hπ_mem : π ∈ T.group := ⟨α, fun i => by simp [π]⟩
    refine ⟨π, hπ_mem, fun i => ?_⟩
    simp [π, hα (T.leafEquiv i)]

end NestedBlockTree

end Papers.arxiv_2607_10236
