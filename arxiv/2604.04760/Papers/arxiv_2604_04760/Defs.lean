module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago, "Optimal Lower Bounds for
   Symmetric Modular Circuits", arXiv:2604.04760, https://arxiv.org/abs/2604.04760. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Core Definitions for Symmetric Modular Circuits

Core definitions for the formalization of *Optimal Lower Bounds for Symmetric Modular Circuits*
(`arXiv:2604.04760`), Section 2 (Preliminaries) and Section 4 (Block-periodic functions).

## Main definitions

- `ModCircuit m n`: finite acyclic multigraph of `MOD_m`-gates on `n` input variables, with
  canonical evaluation `ModCircuit.eval`, gate depth `ModCircuit.gateDepth`, circuit size
  `ModCircuit.size`, automorphism group `ModCircuit.autGroup`, symmetry `ModCircuit.IsSymmetric`,
  and rigidity `ModCircuit.IsRigid`.
- `pointwiseStab`, `setwiseStab`, `IsSupport`, `IsUniqueMinSupport`, `minSupport`: permutation
  group supports on finite domains.
- `andFun`, `hammingWeight`, `zeroWeight`, `IsFunSymmetric`, `HasPeriodOn`, `IsSymPeriodic`,
  `IsPartialSymPeriodic`: Boolean functions and periodicity on initial segments.
- `TreeNode`, `TreeBlock`, `treeAut`, `treeAutSubgroup`, `IsBlockSupport`, `IsBlockPeriodic`:
  nested symmetric trees `T_n^k`, their automorphism groups, blockwise supports, and
  block-periodic functions (`def:nestedBlockPeriod`).
-/

public section

namespace Papers.arxiv_2604_04760

/-! ### Modular circuits and their automorphisms -/

/-- A `MOD_m`-circuit on `n` input variables, represented as a finite directed acyclic multigraph
with one unique input gate `Sum.inl i` per variable `i : Fin n`, `numInternal` internal gates
`Sum.inr j` each labelled with an accepting residue set `accept j ⊆ ZMod m`, wire multiplicities
`mult u j`, and a designated root gate `root`. -/
structure ModCircuit (m n : ℕ) where
  /-- Number of internal (non-input) gates. -/
  numInternal : ℕ
  /-- Designated output (root) gate of the circuit. -/
  root : Fin n ⊕ Fin numInternal
  /-- Accepting set `R ⊆ ZMod m` for each internal `MOD_m^R` gate. -/
  accept : Fin numInternal → Finset (ZMod m)
  /-- Wire multiplicity from gate `u` into internal gate `j`. -/
  mult : (Fin n ⊕ Fin numInternal) → Fin numInternal → ℕ
  /-- Acyclicity: the child relation `u → v` (positive wire multiplicity) is well-founded. -/
  acyclic : WellFounded (fun u v : Fin n ⊕ Fin numInternal ↦
    match v with
    | Sum.inl _ => False
    | Sum.inr j => 0 < mult u j)

namespace ModCircuit

variable {m n : ℕ}

/-- The vertex (gate) type of a `MOD_m`-circuit on `n` inputs: input gates `Sum.inl i` and
internal gates `Sum.inr j`. -/
public abbrev Gate (C : ModCircuit m n) : Type := Fin n ⊕ Fin C.numInternal

/-- The child relation of a circuit: `ChildRel C u v` holds when there is at least one directed
wire from `u` into `v`. -/
@[expose] public def ChildRel (C : ModCircuit m n) (u v : C.Gate) : Prop :=
  match v with
  | Sum.inl _ => False
  | Sum.inr j => 0 < C.mult u j

/-- Edge multiplicity from gate `u` into gate `v` (always `0` when `v` is an input gate). -/
@[expose] public def edgeMult (C : ModCircuit m n) (u v : C.Gate) : ℕ :=
  match v with
  | Sum.inl _ => 0
  | Sum.inr j => C.mult u j

/-- Number of gates `|V(C)| = n + numInternal`. -/
@[expose] public def vertexCount (C : ModCircuit m n) : ℕ := n + C.numInternal

/-- Total number of wires `|E(C)|`, counted with multiplicities. -/
@[expose] public def edgeCount (C : ModCircuit m n) : ℕ :=
  ∑ u : C.Gate, ∑ j : Fin C.numInternal, C.mult u j

/-- Circuit size `|C| = |V(C)| + |E(C)|`, total gates plus wires counted with multiplicities. -/
@[expose] public def size (C : ModCircuit m n) : ℕ := C.vertexCount + C.edgeCount

/-- The finite set of children (gates with positive wire multiplicity) feeding into gate `g`. -/
def children (C : ModCircuit m n) (g : C.Gate) : Finset C.Gate :=
  Finset.univ.filter (fun u ↦ 0 < C.edgeMult u g)

theorem vertexCount_eq_add (C : ModCircuit m n) : C.vertexCount = n + C.numInternal := rfl

theorem edgeCount_eq_sum (C : ModCircuit m n) :
    C.edgeCount = ∑ u : C.Gate, ∑ j : Fin C.numInternal, C.mult u j := rfl

theorem size_eq_add (C : ModCircuit m n) : C.size = C.vertexCount + C.edgeCount := rfl

theorem card_gate (C : ModCircuit m n) : Fintype.card C.Gate = C.vertexCount := by
  simp [Gate, vertexCount]

theorem vertexCount_le_size (C : ModCircuit m n) : C.vertexCount ≤ C.size :=
  Nat.le_add_right _ _

theorem mem_children_iff (C : ModCircuit m n) {u g : C.Gate} :
    u ∈ C.children g ↔ 0 < C.edgeMult u g := by
  simp [children]

theorem childRel_iff (C : ModCircuit m n) {u v : C.Gate} :
    C.ChildRel u v ↔ 0 < C.edgeMult u v := by
  cases v <;> simp [ChildRel, edgeMult]

/-- Evaluation of gate `g` in circuit `C` on Boolean input assignment `x : Fin n → Bool`,
defined by well-founded recursion on `C.acyclic`. -/
def evalGate (C : ModCircuit m n) (x : Fin n → Bool) : C.Gate → Bool :=
  C.acyclic.fix (fun g rec ↦
    match g with
    | Sum.inl i => x i
    | Sum.inr j =>
      let s : ℕ := ∑ u : C.Gate,
        C.mult u j * (if h : 0 < C.mult u j then (rec u h).toNat else 0)
      decide ((s : ZMod m) ∈ C.accept j))

/-- Input gates evaluate to the corresponding input variable. -/
@[simp]
theorem evalGate_inl (C : ModCircuit m n) (x : Fin n → Bool) (i : Fin n) :
    C.evalGate x (Sum.inl i) = x i := by
  unfold evalGate
  rw [WellFounded.fix_eq]

/-- Internal gates evaluate to `true` iff the weighted sum of their child values modulo `m`
lies in their accepting set `C.accept j`. -/
theorem evalGate_inr (C : ModCircuit m n) (x : Fin n → Bool) (j : Fin C.numInternal) :
    C.evalGate x (Sum.inr j) =
      decide (((∑ u : C.Gate, C.mult u j * (C.evalGate x u).toNat : ℕ) : ZMod m) ∈
        C.accept j) := by
  conv_lhs => unfold evalGate; rw [WellFounded.fix_eq]
  dsimp only
  congr 3
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : 0 < C.mult u j
  · simp [h, evalGate]
  · have hz : C.mult u j = 0 := Nat.eq_zero_of_not_pos h
    simp [hz]

/-- The Boolean function computed by circuit `C` at its designated root gate. -/
def eval (C : ModCircuit m n) (x : Fin n → Bool) : Bool :=
  C.evalGate x C.root

theorem eval_eq (C : ModCircuit m n) (x : Fin n → Bool) :
    C.eval x = C.evalGate x C.root := by rfl

/-- `C.Computes f` states that circuit `C` computes the Boolean function `f`. -/
def Computes (C : ModCircuit m n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool, C.eval x = f x

theorem computes_iff (C : ModCircuit m n) {f : (Fin n → Bool) → Bool} :
    C.Computes f ↔ ∀ x : Fin n → Bool, C.eval x = f x := Iff.rfl

/-- The depth of a gate `g` in `C`, defined as the maximum number of edges on any directed path
ending at `g` (input gates have depth `0`). -/
def gateDepth (C : ModCircuit m n) : C.Gate → ℕ :=
  C.acyclic.fix (fun g rec ↦
    match g with
    | Sum.inl _ => 0
    | Sum.inr j =>
      Finset.univ.sup (fun u : C.Gate ↦
        if h : 0 < C.mult u j then rec u h + 1 else 0))

/-- Input gates have depth `0`. -/
@[simp]
theorem gateDepth_inl (C : ModCircuit m n) (i : Fin n) :
    C.gateDepth (Sum.inl i) = 0 := by
  unfold gateDepth
  rw [WellFounded.fix_eq]

/-- Depth equation for an internal gate `Sum.inr j`. -/
theorem gateDepth_inr (C : ModCircuit m n) (j : Fin C.numInternal) :
    C.gateDepth (Sum.inr j) =
      Finset.univ.sup (fun u : C.Gate ↦ if 0 < C.mult u j then C.gateDepth u + 1 else 0) := by
  conv_lhs => unfold gateDepth; rw [WellFounded.fix_eq]
  dsimp only
  apply Finset.sup_congr rfl
  intro u _
  by_cases h : 0 < C.mult u j <;> simp [h, gateDepth]

/-- Every child of a gate has strictly smaller `gateDepth`. -/
theorem gateDepth_lt_of_mult_pos (C : ModCircuit m n) {u : C.Gate} {j : Fin C.numInternal}
    (h : 0 < C.mult u j) : C.gateDepth u < C.gateDepth (Sum.inr j) := by
  rw [gateDepth_inr]
  have hle : (if 0 < C.mult u j then C.gateDepth u + 1 else 0) ≤
      Finset.univ.sup (fun w : C.Gate ↦ if 0 < C.mult w j then C.gateDepth w + 1 else 0) :=
    Finset.le_sup (f := fun w : C.Gate ↦ if 0 < C.mult w j then C.gateDepth w + 1 else 0)
      (Finset.mem_univ u)
  simp only [h, ↓reduceIte] at hle
  omega

/-- The depth of a circuit `C`, defined as the depth of its designated root gate. -/
def depth (C : ModCircuit m n) : ℕ := C.gateDepth C.root

theorem depth_eq (C : ModCircuit m n) : C.depth = C.gateDepth C.root := by rfl

/-- Predicate stating that `σ : Equiv.Perm C.Gate` is an automorphism of the rooted multigraph
circuit `C`. -/
structure IsAut (C : ModCircuit m n) (σ : Equiv.Perm C.Gate) : Prop where
  /-- Preserves the designated root gate. -/
  map_root : σ C.root = C.root
  /-- Maps input gates to input gates. -/
  map_inl : ∀ i : Fin n, ∃ i' : Fin n, σ (Sum.inl i) = Sum.inl i'
  /-- Maps internal gates to internal gates. -/
  map_inr : ∀ j : Fin C.numInternal, ∃ j' : Fin C.numInternal, σ (Sum.inr j) = Sum.inr j'
  /-- Preserves the accepting set of every internal gate. -/
  map_accept : ∀ j j' : Fin C.numInternal, σ (Sum.inr j) = Sum.inr j' → C.accept j' = C.accept j
  /-- Preserves wire multiplicities. -/
  map_mult : ∀ u : C.Gate, ∀ j j' : Fin C.numInternal,
    σ (Sum.inr j) = Sum.inr j' → C.mult (σ u) j' = C.mult u j

theorem IsAut.map_edgeMult {C : ModCircuit m n} {σ : Equiv.Perm C.Gate}
    (hσ : C.IsAut σ) (u v : C.Gate) :
    C.edgeMult (σ u) (σ v) = C.edgeMult u v := by
  cases v with
  | inl i =>
    rcases hσ.map_inl i with ⟨i', hi'⟩
    simp [hi', edgeMult]
  | inr j =>
    rcases hσ.map_inr j with ⟨j', hj'⟩
    simp [hj', edgeMult, hσ.map_mult u j j' hj']

theorem IsAut.one (C : ModCircuit m n) : C.IsAut 1 where
  map_root := rfl
  map_inl i := ⟨i, rfl⟩
  map_inr j := ⟨j, rfl⟩
  map_accept _ _ h := by cases h; rfl
  map_mult _ _ _ h := by cases h; rfl

theorem IsAut.mul {C : ModCircuit m n} {σ τ : Equiv.Perm C.Gate}
    (hσ : C.IsAut σ) (hτ : C.IsAut τ) : C.IsAut (σ * τ) where
  map_root := by simp [hτ.map_root, hσ.map_root]
  map_inl i := by
    rcases hτ.map_inl i with ⟨i₁, hi₁⟩
    rcases hσ.map_inl i₁ with ⟨i₂, hi₂⟩
    exact ⟨i₂, by simp [hi₁, hi₂]⟩
  map_inr j := by
    rcases hτ.map_inr j with ⟨j₁, hj₁⟩
    rcases hσ.map_inr j₁ with ⟨j₂, hj₂⟩
    exact ⟨j₂, by simp [hj₁, hj₂]⟩
  map_accept j j' h := by
    rcases hτ.map_inr j with ⟨j₁, hj₁⟩
    rcases hσ.map_inr j₁ with ⟨j₂, hj₂⟩
    have h2 : (σ * τ) (Sum.inr j) = Sum.inr j₂ := by simp [hj₁, hj₂]
    have hjj : j₂ = j' := Sum.inr.inj (h2.symm.trans h)
    subst hjj
    exact (hσ.map_accept j₁ j₂ hj₂).trans (hτ.map_accept j j₁ hj₁)
  map_mult u j j' h := by
    rcases hτ.map_inr j with ⟨j₁, hj₁⟩
    rcases hσ.map_inr j₁ with ⟨j₂, hj₂⟩
    have h2 : (σ * τ) (Sum.inr j) = Sum.inr j₂ := by simp [hj₁, hj₂]
    have hjj : j₂ = j' := Sum.inr.inj (h2.symm.trans h)
    subst hjj
    calc C.mult ((σ * τ) u) j₂ = C.mult (σ (τ u)) j₂ := rfl
      _ = C.mult (τ u) j₁ := hσ.map_mult (τ u) j₁ j₂ hj₂
      _ = C.mult u j := hτ.map_mult u j j₁ hj₁

theorem IsAut.inv {C : ModCircuit m n} {σ : Equiv.Perm C.Gate}
    (hσ : C.IsAut σ) : C.IsAut σ⁻¹ where
  map_root := by
    apply σ.injective
    simp [hσ.map_root]
  map_inl i := by
    cases h : σ⁻¹ (Sum.inl i) with
    | inl i' => exact ⟨i', rfl⟩
    | inr j =>
      rcases hσ.map_inr j with ⟨j', hj'⟩
      have h1 : σ (σ⁻¹ (Sum.inl i)) = Sum.inl i := σ.apply_symm_apply _
      rw [h, hj'] at h1
      cases h1
  map_inr j := by
    cases h : σ⁻¹ (Sum.inr j) with
    | inr j' => exact ⟨j', rfl⟩
    | inl i =>
      rcases hσ.map_inl i with ⟨i', hi'⟩
      have h1 : σ (σ⁻¹ (Sum.inr j)) = Sum.inr j := σ.apply_symm_apply _
      rw [h, hi'] at h1
      cases h1
  map_accept j j' h := by
    have h' : σ (Sum.inr j') = Sum.inr j := by
      have h1 := congrArg σ h
      simpa using h1.symm
    exact (hσ.map_accept j' j h').symm
  map_mult u j j' h := by
    have h' : σ (Sum.inr j') = Sum.inr j := by
      have h1 := congrArg σ h
      simpa using h1.symm
    have hm := hσ.map_mult (σ⁻¹ u) j' j h'
    simpa using hm.symm

/-- The automorphism group `Aut(C)` of a `MOD_m`-circuit `C`. -/
def autGroup (C : ModCircuit m n) : Subgroup (Equiv.Perm C.Gate) where
  carrier := { σ | C.IsAut σ }
  mul_mem' hσ hτ := hσ.mul hτ
  one_mem' := IsAut.one C
  inv_mem' hσ := hσ.inv

theorem isAut_of_mem_autGroup {C : ModCircuit m n} {σ : Equiv.Perm C.Gate}
    (h : σ ∈ C.autGroup) : C.IsAut σ := h

theorem mem_autGroup_iff {C : ModCircuit m n} {σ : Equiv.Perm C.Gate} :
    σ ∈ C.autGroup ↔ C.IsAut σ := Iff.rfl

/-- Action of a circuit automorphism restricted to the `n` input indices `Fin n`. -/
noncomputable def restrictInputsFun (C : ModCircuit m n) (σ : C.autGroup) :
    Equiv.Perm (Fin n) where
  toFun i := ((isAut_of_mem_autGroup σ.2).map_inl i).choose
  invFun i := ((isAut_of_mem_autGroup (σ⁻¹).2).map_inl i).choose
  left_inv i := by
    dsimp only
    set i₁ := ((isAut_of_mem_autGroup σ.2).map_inl i).choose
    set i₂ := ((isAut_of_mem_autGroup (σ⁻¹).2).map_inl i₁).choose
    have h1 : σ.1 (Sum.inl i) = Sum.inl i₁ :=
      ((isAut_of_mem_autGroup σ.2).map_inl i).choose_spec
    have h2 : σ.1⁻¹ (Sum.inl i₁) = Sum.inl i₂ :=
      ((isAut_of_mem_autGroup (σ⁻¹).2).map_inl i₁).choose_spec
    have h3 : (Sum.inl i : C.Gate) = Sum.inl i₂ := by
      calc (Sum.inl i : C.Gate) = σ.1⁻¹ (σ.1 (Sum.inl i)) := (σ.1.symm_apply_apply _).symm
        _ = σ.1⁻¹ (Sum.inl i₁) := congrArg (fun u ↦ σ.1⁻¹ u) h1
        _ = Sum.inl i₂ := h2
    exact (Sum.inl.inj h3).symm
  right_inv i := by
    dsimp only
    set i₁ := ((isAut_of_mem_autGroup (σ⁻¹).2).map_inl i).choose
    set i₂ := ((isAut_of_mem_autGroup σ.2).map_inl i₁).choose
    have h1 : σ.1⁻¹ (Sum.inl i) = Sum.inl i₁ :=
      ((isAut_of_mem_autGroup (σ⁻¹).2).map_inl i).choose_spec
    have h2 : σ.1 (Sum.inl i₁) = Sum.inl i₂ :=
      ((isAut_of_mem_autGroup σ.2).map_inl i₁).choose_spec
    have h3 : (Sum.inl i : C.Gate) = Sum.inl i₂ := by
      calc (Sum.inl i : C.Gate) = σ.1 (σ.1⁻¹ (Sum.inl i)) := (σ.1.apply_symm_apply _).symm
        _ = σ.1 (Sum.inl i₁) := congrArg (fun u ↦ σ.1 u) h1
        _ = Sum.inl i₂ := h2
    exact (Sum.inl.inj h3).symm

/-- The canonical group homomorphism `Aut(C) →* Sym_n` restricting circuit automorphisms to input
gates. -/
noncomputable def restrictInputs (C : ModCircuit m n) :
    C.autGroup →* Equiv.Perm (Fin n) where
  toFun := C.restrictInputsFun
  map_one' := Equiv.Perm.ext fun i ↦ by
    have h := ((isAut_of_mem_autGroup (1 : C.autGroup).2).map_inl i).choose_spec
    exact (Sum.inl.inj h).symm
  map_mul' σ τ := Equiv.Perm.ext fun i ↦ by
    set i₁ := ((isAut_of_mem_autGroup τ.2).map_inl i).choose
    set i₂ := ((isAut_of_mem_autGroup σ.2).map_inl i₁).choose
    set i₃ := ((isAut_of_mem_autGroup (σ * τ).2).map_inl i).choose
    have hτ : τ.1 (Sum.inl i) = Sum.inl i₁ :=
      ((isAut_of_mem_autGroup τ.2).map_inl i).choose_spec
    have hσ : σ.1 (Sum.inl i₁) = Sum.inl i₂ :=
      ((isAut_of_mem_autGroup σ.2).map_inl i₁).choose_spec
    have hστ : (σ * τ).1 (Sum.inl i) = Sum.inl i₃ :=
      ((isAut_of_mem_autGroup (σ * τ).2).map_inl i).choose_spec
    have hcomp : (Sum.inl i₃ : C.Gate) = Sum.inl i₂ := by
      calc (Sum.inl i₃ : C.Gate) = (σ * τ).1 (Sum.inl i) := hστ.symm
        _ = σ.1 (τ.1 (Sum.inl i)) := rfl
        _ = σ.1 (Sum.inl i₁) := congrArg (fun u ↦ σ.1 u) hτ
        _ = Sum.inl i₂ := hσ
    exact Sum.inl.inj hcomp

theorem restrictInputs_spec (C : ModCircuit m n) (σ : C.autGroup) (i : Fin n) :
    σ.1 (Sum.inl i) = Sum.inl (C.restrictInputs σ i) :=
  ((isAut_of_mem_autGroup σ.2).map_inl i).choose_spec

/-- `C` is `Γ`-symmetric if every permutation `π ∈ Γ` extends to a circuit automorphism of `C`. -/
def IsSymmetric (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ π ∈ Γ, ∃ σ : C.autGroup, C.restrictInputs σ = π

theorem isSymmetric_iff (C : ModCircuit m n) {Γ : Subgroup (Equiv.Perm (Fin n))} :
    C.IsSymmetric Γ ↔ ∀ π ∈ Γ, ∃ σ : C.autGroup, C.restrictInputs σ = π := Iff.rfl

/-- `C` is rigid if no non-trivial circuit automorphism fixes every input gate. -/
def IsRigid (C : ModCircuit m n) : Prop :=
  Function.Injective C.restrictInputs

theorem isRigid_iff (C : ModCircuit m n) :
    C.IsRigid ↔ Function.Injective C.restrictInputs := Iff.rfl

/-- For a rigid `Γ`-symmetric circuit `C`, the unique lifting homomorphism `Γ →* Aut(C)`. -/
noncomputable def liftAut (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) : Γ →* C.autGroup where
  toFun π := (hsym π.1 π.2).choose
  map_one' := hrig (by
    rw [(hsym 1 Γ.one_mem).choose_spec, map_one])
  map_mul' π₁ π₂ := hrig (by
    rw [map_mul, (hsym _ (Γ.mul_mem π₁.2 π₂.2)).choose_spec,
      (hsym _ π₁.2).choose_spec, (hsym _ π₂.2).choose_spec])

theorem restrictInputs_liftAut (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) (π : Γ) :
    C.restrictInputs (C.liftAut Γ hsym hrig π) = π.1 :=
  (hsym π.1 π.2).choose_spec

/-- The gate action of `π ∈ Γ` on `g : C.Gate` in a rigid `Γ`-symmetric circuit `C`. -/
noncomputable def actGate (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) (π : Γ) (g : C.Gate) : C.Gate :=
  (C.liftAut Γ hsym hrig π).1 g

theorem actGate_eq (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) (π : Γ) (g : C.Gate) :
    C.actGate Γ hsym hrig π g = (C.liftAut Γ hsym hrig π).1 g := by rfl

theorem actGate_one (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) (g : C.Gate) :
    C.actGate Γ hsym hrig 1 g = g := by
  simp [actGate]

theorem actGate_mul (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) (π₁ π₂ : Γ) (g : C.Gate) :
    C.actGate Γ hsym hrig (π₁ * π₂) g =
      C.actGate Γ hsym hrig π₁ (C.actGate Γ hsym hrig π₂ g) := by
  simp [actGate, map_mul]

theorem actGate_inl (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) (π : Γ) (i : Fin n) :
    C.actGate Γ hsym hrig π (Sum.inl i) = Sum.inl (π.1 i) := by
  unfold actGate
  rw [C.restrictInputs_spec, C.restrictInputs_liftAut]

/-- The stabiliser subgroup `Stab_Γ(g) ≤ Equiv.Perm (Fin n)` of gate `g` in a rigid
`Γ`-symmetric circuit `C`. -/
noncomputable def gateStab (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) (g : C.Gate) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := { π | ∃ hπ : π ∈ Γ, C.actGate Γ hsym hrig ⟨π, hπ⟩ g = g }
  mul_mem' := by
    rintro π₁ π₂ ⟨h₁, hg₁⟩ ⟨h₂, hg₂⟩
    refine ⟨Γ.mul_mem h₁ h₂, ?_⟩
    change C.actGate Γ hsym hrig (⟨π₁, h₁⟩ * ⟨π₂, h₂⟩) g = g
    rw [actGate_mul, hg₂, hg₁]
  one_mem' := ⟨Γ.one_mem, C.actGate_one Γ hsym hrig g⟩
  inv_mem' := by
    rintro π ⟨hπ, hg⟩
    refine ⟨Γ.inv_mem hπ, ?_⟩
    have hinv : (⟨π, hπ⟩ : Γ)⁻¹ = ⟨π⁻¹, Γ.inv_mem hπ⟩ := rfl
    rw [← hinv]
    have h1 := congrArg (C.actGate Γ hsym hrig (⟨π, hπ⟩ : Γ)⁻¹) hg
    rw [← actGate_mul, inv_mul_cancel, actGate_one] at h1
    exact h1.symm

theorem mem_gateStab_iff (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) (g : C.Gate) (π : Equiv.Perm (Fin n)) :
    π ∈ C.gateStab Γ hsym hrig g ↔ ∃ hπ : π ∈ Γ, C.actGate Γ hsym hrig ⟨π, hπ⟩ g = g := Iff.rfl

/-- The `Γ`-orbit of gate `g` in a rigid `Γ`-symmetric circuit `C`. -/
noncomputable def gateOrbit (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) (g : C.Gate) : Finset C.Gate := by
  classical
  have : Fintype Γ := Fintype.ofFinite Γ
  exact Finset.univ.image (fun π : Γ ↦ C.actGate Γ hsym hrig π g)

theorem mem_gateOrbit_iff (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) (g u : C.Gate) :
    u ∈ C.gateOrbit Γ hsym hrig g ↔ ∃ π : Γ, C.actGate Γ hsym hrig π g = u := by
  classical
  unfold gateOrbit
  simp

/-- The maximum `Γ`-orbit size `maxOrb_Γ(C)` over all gates `g ∈ V(C)`. -/
noncomputable def maxOrb (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) : ℕ :=
  Finset.univ.sup (fun g : C.Gate ↦ (C.gateOrbit Γ hsym hrig g).card)

theorem card_gateOrbit_le_maxOrb (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) (g : C.Gate) :
    (C.gateOrbit Γ hsym hrig g).card ≤ C.maxOrb Γ hsym hrig :=
  Finset.le_sup (f := fun u ↦ (C.gateOrbit Γ hsym hrig u).card) (Finset.mem_univ g)

theorem maxOrb_le_iff (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) (k : ℕ) :
    C.maxOrb Γ hsym hrig ≤ k ↔ ∀ g : C.Gate, (C.gateOrbit Γ hsym hrig g).card ≤ k := by
  unfold maxOrb
  simp [Finset.sup_le_iff]

theorem maxOrb_le_vertexCount (C : ModCircuit m n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hsym : C.IsSymmetric Γ) (hrig : C.IsRigid) :
    C.maxOrb Γ hsym hrig ≤ C.vertexCount := by
  rw [← C.card_gate]
  apply Finset.sup_le
  intro g _
  exact Finset.card_le_univ _

end ModCircuit

/-! ### Permutation group supports -/

section PermSupportsBasic

variable {α : Type*}

/-- The pointwise stabiliser `Stab•(S) ≤ Sym(α)` of a subset `S ⊆ α`. -/
def pointwiseStab (S : Finset α) : Subgroup (Equiv.Perm α) where
  carrier := { π | ∀ a ∈ S, π a = a }
  mul_mem' h₁ h₂ a ha := by simp [h₂ a ha, h₁ a ha]
  one_mem' _ _ := rfl
  inv_mem' {π} h a ha := by
    have h1 : π a = a := h a ha
    calc π⁻¹ a = π⁻¹ (π a) := congrArg (fun x ↦ π⁻¹ x) h1.symm
      _ = a := π.symm_apply_apply a

/-- The setwise stabiliser `Stab(S) ≤ Sym(α)` of a subset `S ⊆ α`. -/
def setwiseStab (S : Finset α) : Subgroup (Equiv.Perm α) where
  carrier := { π | ∀ a, π a ∈ S ↔ a ∈ S }
  mul_mem' {π₁ π₂} h₁ h₂ a := (h₁ (π₂ a)).trans (h₂ a)
  one_mem' _ := Iff.rfl
  inv_mem' {π} h a := by
    have h1 := h (π⁻¹ a)
    simpa [Equiv.apply_symm_apply] using h1.symm

@[simp]
theorem mem_pointwiseStab {S : Finset α} {π : Equiv.Perm α} :
    π ∈ pointwiseStab S ↔ ∀ a ∈ S, π a = a := Iff.rfl

@[simp]
theorem mem_setwiseStab {S : Finset α} {π : Equiv.Perm α} :
    π ∈ setwiseStab S ↔ ∀ a, π a ∈ S ↔ a ∈ S := Iff.rfl

/-- `S` is a support of `H ≤ Sym(α)` if `Stab•(S) ≤ H`. -/
def IsSupport (H : Subgroup (Equiv.Perm α)) (S : Finset α) : Prop :=
  pointwiseStab S ≤ H

theorem isSupport_iff {H : Subgroup (Equiv.Perm α)} {S : Finset α} :
    IsSupport H S ↔ pointwiseStab S ≤ H := Iff.rfl

end PermSupportsBasic

section PermSupportsFinite

variable {α : Type*} [Fintype α]

/-- `H` has a small support if it admits a support `S` with `2 * |S| < |α|`. -/
def HasSmallSupport (H : Subgroup (Equiv.Perm α)) : Prop :=
  ∃ S : Finset α, IsSupport H S ∧ 2 * S.card < Fintype.card α

theorem hasSmallSupport_iff {H : Subgroup (Equiv.Perm α)} :
    HasSmallSupport H ↔ ∃ S : Finset α, IsSupport H S ∧ 2 * S.card < Fintype.card α := Iff.rfl

/-- `S` is the unique minimal small support of `H` if `S` is a support of `H` with `2 * |S| < |α|`
and `S ⊆ T` for every support `T` of `H` with `2 * |T| < |α|`. -/
def IsUniqueMinSupport (H : Subgroup (Equiv.Perm α)) (S : Finset α) : Prop :=
  IsSupport H S ∧ 2 * S.card < Fintype.card α ∧
    ∀ T : Finset α, IsSupport H T → 2 * T.card < Fintype.card α → S ⊆ T

theorem isUniqueMinSupport_iff {H : Subgroup (Equiv.Perm α)} {S : Finset α} :
    IsUniqueMinSupport H S ↔
      IsSupport H S ∧ 2 * S.card < Fintype.card α ∧
        ∀ T : Finset α, IsSupport H T → 2 * T.card < Fintype.card α → S ⊆ T := Iff.rfl

/-- Canonical minimal support `sup(H)` of a subgroup `H ≤ Sym(α)` having a small support
(defined as the intersection of all supports of size `< |α|/2`; defaults to `Finset.univ` if no
small support exists). -/
noncomputable def minSupport (H : Subgroup (Equiv.Perm α)) : Finset α := by
  classical
  exact if HasSmallSupport H then
    Finset.univ.filter (fun a : α ↦ ∀ T : Finset α,
      IsSupport H T → 2 * T.card < Fintype.card α → a ∈ T)
  else Finset.univ

theorem mem_minSupport_iff {H : Subgroup (Equiv.Perm α)} (hsmall : HasSmallSupport H) {a : α} :
    a ∈ minSupport H ↔ ∀ T : Finset α, IsSupport H T → 2 * T.card < Fintype.card α → a ∈ T := by
  classical
  unfold minSupport
  simp [hsmall]

end PermSupportsFinite

/-! ### Boolean functions, Hamming weight, and periodicity -/

/-- The `n`-ary Boolean AND function `AND_n : (Fin n → Bool) → Bool`. -/
@[expose] public def andFun (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (∀ i : Fin n, x i = true)

/-- The Hamming weight `|x|_1`, i.e., number of `true` entries of `x : α → Bool`. -/
@[expose] public def hammingWeight {α : Type*} [Fintype α] (x : α → Bool) : ℕ :=
  (Finset.univ.filter (fun i : α ↦ x i = true)).card

theorem hammingWeight_eq_card_filter {α : Type*} [Fintype α] (x : α → Bool) :
    hammingWeight x = (Finset.univ.filter (fun i : α ↦ x i = true)).card := rfl

/-- The number of `false` entries `|x|_0` of `x : α → Bool`. -/
@[expose] public def zeroWeight {α : Type*} [Fintype α] (x : α → Bool) : ℕ :=
  (Finset.univ.filter (fun i : α ↦ x i = false)).card

theorem hammingWeight_add_zeroWeight {α : Type*} [Fintype α] (x : α → Bool) :
    hammingWeight x + zeroWeight x = Fintype.card α := by
  classical
  unfold hammingWeight zeroWeight
  have hdisj : Disjoint (Finset.univ.filter fun i : α ↦ x i = true)
      (Finset.univ.filter fun i : α ↦ x i = false) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h0
    rw [h1] at h0
    cases h0
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ.filter fun i : α ↦ x i = true) ∪
      (Finset.univ.filter fun i : α ↦ x i = false) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i <;> simp
  rw [hunion, Finset.card_univ]

theorem hammingWeight_le_card {α : Type*} [Fintype α] (x : α → Bool) :
    hammingWeight x ≤ Fintype.card α :=
  Finset.card_filter_le _ _

theorem andFun_eq_true_iff {n : ℕ} (x : Fin n → Bool) :
    andFun n x = true ↔ ∀ i : Fin n, x i = true := by
  simp [andFun]

theorem andFun_eq_true_iff_hammingWeight {n : ℕ} (x : Fin n → Bool) :
    andFun n x = true ↔ hammingWeight x = n := by
  rw [andFun_eq_true_iff]
  unfold hammingWeight
  constructor
  · intro h
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ x i = true) = Finset.univ := by
      ext i; simp [h i]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  · intro h i
    have hsub : Finset.univ.filter (fun j : Fin n ↦ x j = true) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [h, Finset.card_univ, Fintype.card_fin])
    have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ x j = true) := by
      rw [hsub]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2

theorem andFun_eq_true_iff_zeroWeight {n : ℕ} (x : Fin n → Bool) :
    andFun n x = true ↔ zeroWeight x = 0 := by
  have h := hammingWeight_add_zeroWeight x
  rw [Fintype.card_fin] at h
  rw [andFun_eq_true_iff_hammingWeight]
  omega

/-- A Boolean function `f : (Fin n → Bool) → Bool` is `Γ`-symmetric if it is invariant under
permuting inputs by every `π ∈ Γ`. -/
def IsFunSymmetric {n : ℕ} (Γ : Subgroup (Equiv.Perm (Fin n)))
    (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ π ∈ Γ, ∀ x : Fin n → Bool, f (fun i ↦ x (π⁻¹ i)) = f x

theorem isFunSymmetric_iff {n : ℕ} {Γ : Subgroup (Equiv.Perm (Fin n))}
    {f : (Fin n → Bool) → Bool} :
    IsFunSymmetric Γ f ↔ ∀ π ∈ Γ, ∀ x : Fin n → Bool, f (fun i ↦ x (π⁻¹ i)) = f x := Iff.rfl

/-- A function `f : ℕ → β` has period `ℓ > 0` on `{0, ..., N}` if `f (w + ℓ) = f w` whenever
`w + ℓ ≤ N`. -/
def HasPeriodOn {β : Type*} (f : ℕ → β) (N ℓ : ℕ) : Prop :=
  0 < ℓ ∧ ∀ w : ℕ, w + ℓ ≤ N → f (w + ℓ) = f w

/-- A `Sym_n`-symmetric Boolean function `f` has a period of length `ℓ > 0` if `f y = f x`
whenever `|y|_1 = |x|_1 + ℓ`. -/
def IsSymPeriodic {n : ℕ} (f : (Fin n → Bool) → Bool) (ℓ : ℕ) : Prop :=
  0 < ℓ ∧ ∀ x y : Fin n → Bool, hammingWeight y = hammingWeight x + ℓ → f y = f x

theorem isSymPeriodic_iff {n : ℕ} {f : (Fin n → Bool) → Bool} {ℓ : ℕ} :
    IsSymPeriodic f ℓ ↔
      0 < ℓ ∧ ∀ x y : Fin n → Bool, hammingWeight y = hammingWeight x + ℓ → f y = f x :=
  Iff.rfl

/-- A `Stab•(S)`-symmetric Boolean function `f` has a period of length `ℓ > 0` (for every fixed
assignment `α` on `S`) if `f y = f x` whenever `x` and `y` agree on `S` and
`|y|_1 = |x|_1 + ℓ`. -/
def IsPartialSymPeriodic {n : ℕ} (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool)
    (ℓ : ℕ) : Prop :=
  0 < ℓ ∧ ∀ x y : Fin n → Bool,
    (∀ i ∈ S, x i = y i) → hammingWeight y = hammingWeight x + ℓ → f y = f x

theorem isPartialSymPeriodic_iff {n : ℕ} {S : Finset (Fin n)} {f : (Fin n → Bool) → Bool}
    {ℓ : ℕ} :
    IsPartialSymPeriodic S f ℓ ↔
      0 < ℓ ∧ ∀ x y : Fin n → Bool,
        (∀ i ∈ S, x i = y i) → hammingWeight y = hammingWeight x + ℓ → f y = f x :=
  Iff.rfl

/-- The canonical period bound `q(m, s) = m * ∏_{p | m} p^(Nat.log p s)` from
`thm:binomialPeriod` and `lem:inductionPeriodLength`. -/
@[expose] public def periodBound (m s : ℕ) : ℕ :=
  m * ∏ p ∈ m.primeFactors, p ^ Nat.log p s

theorem periodBound_eq_mul_prod (m s : ℕ) :
    periodBound m s = m * ∏ p ∈ m.primeFactors, p ^ Nat.log p s := rfl

/-! ### Nested symmetric trees `T_n^k`, their automorphisms, and block-periodicity -/

/-- A node of the rooted symmetric tree `T_n^k` of height `h` with branching factors
`k : Fin h → ℕ`. A node at level `ℓ : Fin (h + 1)` (where `0` is the leaf level and `h` is the
root level) is specified by its root-to-node path on coordinates `j ≥ ℓ`. -/
public abbrev TreeNode {h : ℕ} (k : Fin h → ℕ) : Type :=
  Σ ℓ : Fin (h + 1), (j : { j : Fin h // ℓ.val ≤ j.val }) → Fin (k j.1)

/-- The leaf type `L_0` of the symmetric tree `T_n^k`, naturally identified with
`∏_{j : Fin h} Fin (k j)`. -/
public abbrev TreeLeaf {h : ℕ} (k : Fin h → ℕ) : Type :=
  (j : Fin h) → Fin (k j)

/-- The number of leaves `∏_{j : Fin h} k j` of `T_n^k`. -/
public abbrev treeLeafCount {h : ℕ} (k : Fin h → ℕ) : ℕ :=
  ∏ j : Fin h, k j

theorem treeLeafCount_eq_prod {h : ℕ} (k : Fin h → ℕ) :
    treeLeafCount k = ∏ j : Fin h, k j := rfl

/-- Canonical equivalence between the leaves of `T_n^k` and `Fin (∏ j, k j)`. -/
noncomputable def treeLeafEquiv {h : ℕ} (k : Fin h → ℕ) :
    TreeLeaf k ≃ Fin (treeLeafCount k) :=
  Fintype.equivFinOfCardEq (by simp [TreeLeaf, treeLeafCount])

/-- The unique root node of `T_n^k` at level `h`. -/
def treeRoot {h : ℕ} (k : Fin h → ℕ) : TreeNode k :=
  ⟨Fin.last h, fun j ↦ absurd j.2 (Nat.not_le_of_lt j.1.isLt)⟩

/-- Embed a leaf `w : TreeLeaf k` as a level-`0` node of `T_n^k`. -/
@[expose] public def treeNodeOfLeaf {h : ℕ} (k : Fin h → ℕ) (w : TreeLeaf k) : TreeNode k :=
  ⟨0, fun j ↦ w j.1⟩

theorem treeNodeOfLeaf_fst {h : ℕ} (k : Fin h → ℕ) (w : TreeLeaf k) :
    (treeNodeOfLeaf k w).1 = 0 := rfl

theorem treeNodeOfLeaf_snd {h : ℕ} (k : Fin h → ℕ) (w : TreeLeaf k)
    (j : { j : Fin h // (treeNodeOfLeaf k w).1.val ≤ j.val }) :
    (treeNodeOfLeaf k w).2 j = w j.1 := rfl

/-- Extract the leaf tuple from a level-`0` tree node. -/
@[expose] public def leafOfTreeNode {h : ℕ} {k : Fin h → ℕ} (v : TreeNode k)
    (hv : v.1 = 0) : TreeLeaf k :=
  fun j ↦ v.2 ⟨j, by rw [hv]; exact Nat.zero_le _⟩

theorem treeNodeOfLeaf_injective {h : ℕ} (k : Fin h → ℕ) :
    Function.Injective (treeNodeOfLeaf k) := by
  intro w₁ w₂ heq
  funext j
  have h1 := congrArg (fun v : TreeNode k ↦
    if hl : v.1.val ≤ j.val then v.2 ⟨j, hl⟩ else w₁ j) heq
  simpa [treeNodeOfLeaf] using h1

theorem treeNodeOfLeaf_leafOfTreeNode {h : ℕ} {k : Fin h → ℕ} (v : TreeNode k)
    (hv : v.1 = 0) : treeNodeOfLeaf k (leafOfTreeNode v hv) = v := by
  rcases v with ⟨ℓ, f⟩
  dsimp only at hv
  subst hv
  rfl

theorem leafOfTreeNode_treeNodeOfLeaf {h : ℕ} {k : Fin h → ℕ} (w : TreeLeaf k) :
    leafOfTreeNode (treeNodeOfLeaf k w) rfl = w :=
  rfl

/-- The ancestor of leaf `w` at level `ℓ : Fin (h + 1)`. -/
@[expose] public def treeAnc {h : ℕ} {k : Fin h → ℕ} (w : TreeLeaf k)
    (ℓ : Fin (h + 1)) : TreeNode k :=
  ⟨ℓ, fun j ↦ w j.1⟩

/-- The parent of a non-root node `v` (at level `ℓ < h`), obtained by dropping the `ℓ`-th
coordinate of its path. -/
@[expose] public def treeParent {h : ℕ} {k : Fin h → ℕ} (v : TreeNode k)
    (hv : v.1.val < h) : TreeNode k :=
  ⟨⟨v.1.val + 1, Nat.succ_lt_succ hv⟩,
    fun j ↦ v.2 ⟨j.1, Nat.le_of_succ_le j.2⟩⟩

theorem treeParent_fst {h : ℕ} {k : Fin h → ℕ} (v : TreeNode k) (hv : v.1.val < h) :
    (treeParent v hv).1 = ⟨v.1.val + 1, Nat.succ_lt_succ hv⟩ := rfl

theorem treeParent_snd {h : ℕ} {k : Fin h → ℕ} (v : TreeNode k) (hv : v.1.val < h)
    (j : { j : Fin h // (treeParent v hv).1.val ≤ j.val }) :
    (treeParent v hv).2 j = v.2 ⟨j.1, Nat.le_of_succ_le j.2⟩ := rfl

theorem treeAnc_zero {h : ℕ} {k : Fin h → ℕ} (w : TreeLeaf k) :
    treeAnc w 0 = treeNodeOfLeaf k w := rfl

theorem treeParent_treeAnc {h : ℕ} {k : Fin h → ℕ} (w : TreeLeaf k)
    (d : ℕ) (hd : d < h) :
    treeParent (treeAnc w ⟨d, Nat.lt_succ_of_lt hd⟩) hd =
      treeAnc w ⟨d + 1, Nat.succ_lt_succ hd⟩ := rfl

/-- A sibling block `B ∈ B(T_n^k)` is uniquely determined by its common parent node at level
`level.val + 1` (for `level : Fin h`), whose children form a block of size `k level`. -/
structure TreeBlock {h : ℕ} (k : Fin h → ℕ) where
  /-- Level of the nodes in the block (`0` for leaf blocks, `h - 1` for children of the root). -/
  level : Fin h
  /-- Path of the common parent node at level `level.val + 1`. -/
  parentPath : (j : { j : Fin h // level.val + 1 ≤ j.val }) → Fin (k j.1)

/-- The `c`-th child node (`c : Fin (k B.level)`) belonging to block `B`. -/
@[expose] public def TreeBlock.node {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (c : Fin (k B.level)) : TreeNode k :=
  ⟨⟨B.level.val, Nat.lt_succ_of_lt B.level.isLt⟩, fun j ↦
    if hlt : B.level.val < j.1.val then
      B.parentPath ⟨j.1, hlt⟩
    else
      have heq : B.level = j.1 := Fin.ext (Nat.le_antisymm j.2 (Nat.le_of_not_lt hlt))
      heq ▸ c⟩

theorem TreeBlock.node_injective {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k) :
    Function.Injective B.node := by
  intro c₁ c₂ heq
  have h1 := congrArg (fun v : TreeNode k ↦
    if hl : v.1.val ≤ B.level.val then v.2 ⟨B.level, hl⟩ else c₁) heq
  simpa [TreeBlock.node] using h1

/-- The finite set of nodes in `T_n^k` belonging to block `B`. -/
def TreeBlock.nodes {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k) : Finset (TreeNode k) :=
  Finset.univ.image B.node

/-- Whether a leaf `w : TreeLeaf k` lies in the subtree `L_0(v)` rooted at node `v`. -/
def leafInSubtree {h : ℕ} {k : Fin h → ℕ} (v : TreeNode k) (w : TreeLeaf k) : Prop :=
  ∀ j : { j : Fin h // v.1.val ≤ j.val }, w j.1 = v.2 j

/-- The finite set `L_0(v)` of leaves (indexed by `Fin (∏ j, k j)`) in the subtree of node `v`. -/
noncomputable def subtreeLeaves {h : ℕ} {k : Fin h → ℕ} (v : TreeNode k) :
    Finset (Fin (treeLeafCount k)) := by
  classical
  exact Finset.univ.filter (fun i ↦ leafInSubtree v ((treeLeafEquiv k).symm i))

theorem mem_subtreeLeaves_iff {h : ℕ} {k : Fin h → ℕ} {v : TreeNode k}
    {i : Fin (treeLeafCount k)} :
    i ∈ subtreeLeaves v ↔ leafInSubtree v ((treeLeafEquiv k).symm i) := by
  classical
  simp [subtreeLeaves]

theorem leafInSubtree_iff {h : ℕ} {k : Fin h → ℕ} {v : TreeNode k} {w : TreeLeaf k} :
    leafInSubtree v w ↔ ∀ j : { j : Fin h // v.1.val ≤ j.val }, w j.1 = v.2 j :=
  Iff.rfl

theorem leafInSubtree_iff_treeAnc {h : ℕ} {k : Fin h → ℕ} (v : TreeNode k) (w : TreeLeaf k) :
    leafInSubtree v w ↔ treeAnc w v.1 = v := by
  rcases v with ⟨ℓ, f⟩
  constructor
  · intro hsub
    simp only [treeAnc, Sigma.mk.injEq, heq_eq_eq, true_and]
    funext j
    exact hsub j
  · intro heq j
    have h1 := congrArg (fun u : TreeNode k ↦
      if hl : u.1.val ≤ j.1.val then u.2 ⟨j.1, hl⟩ else w j.1) heq
    simpa [treeAnc, j.2] using h1

theorem treeBlock_node_snd_self {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k) (c : Fin (k B.level))
    (hle : (B.node c).1.val ≤ B.level.val) :
    (B.node c).2 ⟨B.level, hle⟩ = c := by
  simp [TreeBlock.node]

theorem treeBlock_node_snd_of_lt {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k) (c : Fin (k B.level))
    (j : { j : Fin h // (B.node c).1.val ≤ j.val }) (hlt : B.level.val < j.1.val) :
    (B.node c).2 j = B.parentPath ⟨j.1, hlt⟩ := by
  simp [TreeBlock.node, hlt]

theorem treeBlock_node_fst {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k) (c : Fin (k B.level)) :
    (B.node c).1.val = B.level.val := by
  rfl

/-- The finite set `L_0(B)` of leaves descending from block `B`. -/
noncomputable def blockLeaves {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k) :
    Finset (Fin (treeLeafCount k)) :=
  Finset.univ.biUnion (fun c : Fin (k B.level) ↦ subtreeLeaves (B.node c))

theorem mem_blockLeaves_iff {h : ℕ} {k : Fin h → ℕ} {B : TreeBlock k}
    {i : Fin (treeLeafCount k)} :
    i ∈ blockLeaves B ↔ ∃ c : Fin (k B.level), i ∈ subtreeLeaves (B.node c) := by
  simp [blockLeaves]

/-- Predicate for a permutation `σ : Equiv.Perm (TreeNode k)` to be an automorphism of the rooted
tree `T_n^k` (preserving node levels and the parent map). -/
structure IsTreeAut {h : ℕ} (k : Fin h → ℕ) (σ : Equiv.Perm (TreeNode k)) : Prop where
  /-- Preserves the level of every node. -/
  map_level : ∀ v : TreeNode k, (σ v).1 = v.1
  /-- Preserves the parent of every non-root node. -/
  map_parent : ∀ (v : TreeNode k) (hv : v.1.val < h),
    treeParent (σ v) (by rw [map_level]; exact hv) = σ (treeParent v hv)

theorem IsTreeAut.one {h : ℕ} (k : Fin h → ℕ) : IsTreeAut k 1 where
  map_level _ := rfl
  map_parent _ _ := rfl

theorem IsTreeAut.mul {h : ℕ} {k : Fin h → ℕ} {σ τ : Equiv.Perm (TreeNode k)}
    (hσ : IsTreeAut k σ) (hτ : IsTreeAut k τ) : IsTreeAut k (σ * τ) where
  map_level v := by simp [hσ.map_level, hτ.map_level]
  map_parent v hv := by
    change treeParent (σ (τ v)) _ = σ (τ (treeParent v hv))
    rw [hσ.map_parent (τ v) (by rw [hτ.map_level]; exact hv), hτ.map_parent v hv]

theorem IsTreeAut.inv {h : ℕ} {k : Fin h → ℕ} {σ : Equiv.Perm (TreeNode k)}
    (hσ : IsTreeAut k σ) : IsTreeAut k σ⁻¹ where
  map_level v := by
    have h1 := hσ.map_level (σ⁻¹ v)
    simpa using h1.symm
  map_parent v hv := by
    apply σ.injective
    have hl : (σ⁻¹ v).1 = v.1 := by
      have h0 := hσ.map_level (σ⁻¹ v)
      simpa using h0.symm
    have h1 := hσ.map_parent (σ⁻¹ v) (by rw [hl]; exact hv)
    simpa [Equiv.apply_symm_apply] using h1.symm

/-- The automorphism group `Aut(T_n^k)` of the symmetric tree `T_n^k`. -/
def treeAut {h : ℕ} (k : Fin h → ℕ) : Subgroup (Equiv.Perm (TreeNode k)) where
  carrier := { σ | IsTreeAut k σ }
  mul_mem' hσ hτ := hσ.mul hτ
  one_mem' := IsTreeAut.one k
  inv_mem' hσ := hσ.inv

theorem isTreeAut_of_mem {h : ℕ} {k : Fin h → ℕ} {σ : Equiv.Perm (TreeNode k)}
    (hσ : σ ∈ treeAut k) : IsTreeAut k σ := hσ

theorem mem_treeAut_iff {h : ℕ} {k : Fin h → ℕ} {σ : Equiv.Perm (TreeNode k)} :
    σ ∈ treeAut k ↔ IsTreeAut k σ := Iff.rfl

/-- Action of a tree automorphism `σ ∈ Aut(T_n^k)` on the leaf type `TreeLeaf k`. -/
def treeAutActLeaf {h : ℕ} {k : Fin h → ℕ} (σ : treeAut k) : Equiv.Perm (TreeLeaf k) where
  toFun w := leafOfTreeNode (σ.1 (treeNodeOfLeaf k w)) ((isTreeAut_of_mem σ.2).map_level _)
  invFun w := leafOfTreeNode ((σ⁻¹).1 (treeNodeOfLeaf k w))
    ((isTreeAut_of_mem (σ⁻¹).2).map_level _)
  left_inv w := by
    apply treeNodeOfLeaf_injective k
    dsimp only
    have h1 := treeNodeOfLeaf_leafOfTreeNode (σ.1 (treeNodeOfLeaf k w))
      ((isTreeAut_of_mem σ.2).map_level _)
    have h2 := treeNodeOfLeaf_leafOfTreeNode ((σ⁻¹).1 (treeNodeOfLeaf k
      (leafOfTreeNode (σ.1 (treeNodeOfLeaf k w)) ((isTreeAut_of_mem σ.2).map_level _))))
      ((isTreeAut_of_mem (σ⁻¹).2).map_level _)
    calc treeNodeOfLeaf k (leafOfTreeNode ((σ⁻¹).1 (treeNodeOfLeaf k
            (leafOfTreeNode (σ.1 (treeNodeOfLeaf k w)) ((isTreeAut_of_mem σ.2).map_level _))))
            ((isTreeAut_of_mem (σ⁻¹).2).map_level _))
        = (σ⁻¹).1 (treeNodeOfLeaf k (leafOfTreeNode (σ.1 (treeNodeOfLeaf k w))
            ((isTreeAut_of_mem σ.2).map_level _))) := h2
      _ = (σ⁻¹).1 (σ.1 (treeNodeOfLeaf k w)) := congrArg (fun v ↦ (σ⁻¹).1 v) h1
      _ = treeNodeOfLeaf k w := σ.1.symm_apply_apply _
  right_inv w := by
    apply treeNodeOfLeaf_injective k
    dsimp only
    have h1 := treeNodeOfLeaf_leafOfTreeNode ((σ⁻¹).1 (treeNodeOfLeaf k w))
      ((isTreeAut_of_mem (σ⁻¹).2).map_level _)
    have h2 := treeNodeOfLeaf_leafOfTreeNode (σ.1 (treeNodeOfLeaf k
      (leafOfTreeNode ((σ⁻¹).1 (treeNodeOfLeaf k w)) ((isTreeAut_of_mem (σ⁻¹).2).map_level _))))
      ((isTreeAut_of_mem σ.2).map_level _)
    calc treeNodeOfLeaf k (leafOfTreeNode (σ.1 (treeNodeOfLeaf k
            (leafOfTreeNode ((σ⁻¹).1 (treeNodeOfLeaf k w))
              ((isTreeAut_of_mem (σ⁻¹).2).map_level _))))
            ((isTreeAut_of_mem σ.2).map_level _))
        = σ.1 (treeNodeOfLeaf k (leafOfTreeNode ((σ⁻¹).1 (treeNodeOfLeaf k w))
            ((isTreeAut_of_mem (σ⁻¹).2).map_level _))) := h2
      _ = σ.1 ((σ⁻¹).1 (treeNodeOfLeaf k w)) := congrArg (fun v ↦ σ.1 v) h1
      _ = treeNodeOfLeaf k w := σ.1.apply_symm_apply _

theorem treeNodeOfLeaf_treeAutActLeaf {h : ℕ} {k : Fin h → ℕ} (σ : treeAut k)
    (w : TreeLeaf k) :
    treeNodeOfLeaf k (treeAutActLeaf σ w) = σ.1 (treeNodeOfLeaf k w) :=
  treeNodeOfLeaf_leafOfTreeNode _ ((isTreeAut_of_mem σ.2).map_level _)

theorem treeAutActLeaf_one {h : ℕ} {k : Fin h → ℕ} (w : TreeLeaf k) :
    treeAutActLeaf (1 : treeAut k) w = w := by
  apply treeNodeOfLeaf_injective k
  rw [treeNodeOfLeaf_treeAutActLeaf]
  rfl

theorem treeAutActLeaf_mul {h : ℕ} {k : Fin h → ℕ} (σ τ : treeAut k) (w : TreeLeaf k) :
    treeAutActLeaf (σ * τ) w = treeAutActLeaf σ (treeAutActLeaf τ w) := by
  apply treeNodeOfLeaf_injective k
  rw [treeNodeOfLeaf_treeAutActLeaf, treeNodeOfLeaf_treeAutActLeaf, treeNodeOfLeaf_treeAutActLeaf]
  rfl

/-- The leaf-action group homomorphism `Aut(T_n^k) →* Sym(Fin (∏ j, k j))`. -/
noncomputable def treeAutToPerm {h : ℕ} (k : Fin h → ℕ) :
    treeAut k →* Equiv.Perm (Fin (treeLeafCount k)) where
  toFun σ := (treeLeafEquiv k).permCongr (treeAutActLeaf σ)
  map_one' := Equiv.Perm.ext fun i ↦ by
    simp [Equiv.permCongr_apply, treeAutActLeaf_one]
  map_mul' σ τ := Equiv.Perm.ext fun i ↦ by
    simp [Equiv.permCongr_apply, treeAutActLeaf_mul]

theorem treeAutToPerm_eq {h : ℕ} (k : Fin h → ℕ) (σ : treeAut k) :
    treeAutToPerm k σ = (treeLeafEquiv k).permCongr (treeAutActLeaf σ) := by rfl

theorem treeAutToPerm_apply {h : ℕ} (k : Fin h → ℕ) (σ : treeAut k)
    (i : Fin (treeLeafCount k)) :
    treeAutToPerm k σ i =
      (treeLeafEquiv k) (treeAutActLeaf σ ((treeLeafEquiv k).symm i)) := by rfl

/-- The image of `Aut(T_n^k)` inside `Sym_n` (acting on the `n = ∏ j, k j` leaves). -/
noncomputable def treeAutSubgroup {h : ℕ} (k : Fin h → ℕ) :
    Subgroup (Equiv.Perm (Fin (treeLeafCount k))) :=
  (treeAutToPerm k).range

theorem mem_treeAutSubgroup_iff {h : ℕ} {k : Fin h → ℕ}
    {π : Equiv.Perm (Fin (treeLeafCount k))} :
    π ∈ treeAutSubgroup k ↔ ∃ σ : treeAut k, treeAutToPerm k σ = π := Iff.rfl

/-- The setwise stabiliser of block `B` in `Aut(T_n^k)`. -/
def treeBlockStab {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k) :
    Subgroup (treeAut k) where
  carrier := { σ | ∀ c : Fin (k B.level), ∃ c' : Fin (k B.level), σ.1 (B.node c) = B.node c' }
  mul_mem' hσ hτ c := by
    rcases hτ c with ⟨c₁, hc₁⟩
    rcases hσ c₁ with ⟨c₂, hc₂⟩
    exact ⟨c₂, by rw [← hc₂, ← hc₁]; rfl⟩
  one_mem' c := ⟨c, rfl⟩
  inv_mem' {σ} hσ c := by
    let f : Fin (k B.level) → Fin (k B.level) := fun x ↦ (hσ x).choose
    have hf : ∀ x, σ.1 (B.node x) = B.node (f x) := fun x ↦ (hσ x).choose_spec
    have hbij : Function.Bijective f := by
      refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, rfl⟩
      intro x y hxy
      have hnode : B.node x = B.node y := σ.1.injective ((hf x).trans (by rw [hxy, ← hf y]))
      exact B.node_injective hnode
    rcases hbij.2 c with ⟨c', hc'⟩
    refine ⟨c', ?_⟩
    have hspec : σ.1 (B.node c') = B.node c := by rw [hf c', hc']
    calc σ.1⁻¹ (B.node c) = σ.1⁻¹ (σ.1 (B.node c')) := congrArg (fun v ↦ σ.1⁻¹ v) hspec.symm
      _ = B.node c' := σ.1.symm_apply_apply _

theorem exists_map_node_of_mem_treeBlockStab {h : ℕ} {k : Fin h → ℕ} {B : TreeBlock k}
    {σ : treeAut k} (hσ : σ ∈ treeBlockStab B) (c : Fin (k B.level)) :
    ∃ c' : Fin (k B.level), σ.1 (B.node c) = B.node c' := hσ c

theorem mem_treeBlockStab_iff {h : ℕ} {k : Fin h → ℕ} {B : TreeBlock k} {σ : treeAut k} :
    σ ∈ treeBlockStab B ↔
      ∀ c : Fin (k B.level), ∃ c' : Fin (k B.level), σ.1 (B.node c) = B.node c' := Iff.rfl

/-- Restriction of a block-stabilising tree automorphism `σ ∈ Stab_{Aut(T_n^k)}(B)` to a
permutation of `Fin (k B.level)` (identifying `B` with `Fin (k B.level)`). -/
noncomputable def treeBlockRestrict {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k) :
    treeBlockStab B →* Equiv.Perm (Fin (k B.level)) where
  toFun σ :=
    { toFun := fun c ↦ (exists_map_node_of_mem_treeBlockStab σ.2 c).choose
      invFun := fun c ↦ (exists_map_node_of_mem_treeBlockStab (σ⁻¹).2 c).choose
      left_inv := fun c ↦ by
        dsimp only
        set c₁ := (exists_map_node_of_mem_treeBlockStab σ.2 c).choose
        set c₂ := (exists_map_node_of_mem_treeBlockStab (σ⁻¹).2 c₁).choose
        have h1 : σ.1.1 (B.node c) = B.node c₁ :=
          (exists_map_node_of_mem_treeBlockStab σ.2 c).choose_spec
        have h2 : σ.1.1⁻¹ (B.node c₁) = B.node c₂ :=
          (exists_map_node_of_mem_treeBlockStab (σ⁻¹).2 c₁).choose_spec
        have h3 : B.node c = B.node c₂ := by
          calc B.node c = σ.1.1⁻¹ (σ.1.1 (B.node c)) := (σ.1.1.symm_apply_apply _).symm
            _ = σ.1.1⁻¹ (B.node c₁) := congrArg (fun v ↦ σ.1.1⁻¹ v) h1
            _ = B.node c₂ := h2
        exact (B.node_injective h3).symm
      right_inv := fun c ↦ by
        dsimp only
        set c₁ := (exists_map_node_of_mem_treeBlockStab (σ⁻¹).2 c).choose
        set c₂ := (exists_map_node_of_mem_treeBlockStab σ.2 c₁).choose
        have h1 : σ.1.1⁻¹ (B.node c) = B.node c₁ :=
          (exists_map_node_of_mem_treeBlockStab (σ⁻¹).2 c).choose_spec
        have h2 : σ.1.1 (B.node c₁) = B.node c₂ :=
          (exists_map_node_of_mem_treeBlockStab σ.2 c₁).choose_spec
        have h3 : B.node c = B.node c₂ := by
          calc B.node c = σ.1.1 (σ.1.1⁻¹ (B.node c)) := (σ.1.1.apply_symm_apply _).symm
            _ = σ.1.1 (B.node c₁) := congrArg (fun v ↦ σ.1.1 v) h1
            _ = B.node c₂ := h2
        exact (B.node_injective h3).symm }
  map_one' := Equiv.Perm.ext fun c ↦ by
    have h := (exists_map_node_of_mem_treeBlockStab (1 : treeBlockStab B).2 c).choose_spec
    exact (B.node_injective h).symm
  map_mul' σ τ := Equiv.Perm.ext fun c ↦ by
    set c₁ := (exists_map_node_of_mem_treeBlockStab τ.2 c).choose
    set c₂ := (exists_map_node_of_mem_treeBlockStab σ.2 c₁).choose
    set c₃ := (exists_map_node_of_mem_treeBlockStab (σ * τ).2 c).choose
    have h1 : (σ * τ).1.1 (B.node c) = B.node c₃ :=
      (exists_map_node_of_mem_treeBlockStab (σ * τ).2 c).choose_spec
    have h2 : τ.1.1 (B.node c) = B.node c₁ :=
      (exists_map_node_of_mem_treeBlockStab τ.2 c).choose_spec
    have h3 : σ.1.1 (B.node c₁) = B.node c₂ :=
      (exists_map_node_of_mem_treeBlockStab σ.2 c₁).choose_spec
    have hc : B.node c₃ = B.node c₂ := by
      calc B.node c₃ = (σ * τ).1.1 (B.node c) := h1.symm
        _ = σ.1.1 (τ.1.1 (B.node c)) := rfl
        _ = σ.1.1 (B.node c₁) := congrArg (fun v ↦ σ.1.1 v) h2
        _ = B.node c₂ := h3
    exact B.node_injective hc

theorem treeBlockRestrict_spec {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (σ : treeBlockStab B) (c : Fin (k B.level)) :
    σ.1.1 (B.node c) = B.node (treeBlockRestrict B σ c) :=
  (exists_map_node_of_mem_treeBlockStab σ.2 c).choose_spec

/-- The restriction `Γ|_B ≤ Sym(Fin (k B.level))` of a subgroup `Γ ≤ Aut(T_n^k)` to block `B`. -/
noncomputable def blockRestriction {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (Γ : Subgroup (treeAut k)) : Subgroup (Equiv.Perm (Fin (k B.level))) :=
  (Γ.comap (treeBlockStab B).subtype).map (treeBlockRestrict B)

theorem mem_blockRestriction_iff {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (Γ : Subgroup (treeAut k)) (π : Equiv.Perm (Fin (k B.level))) :
    π ∈ blockRestriction B Γ ↔
      ∃ σ : treeBlockStab B, σ.1 ∈ Γ ∧ treeBlockRestrict B σ = π := Iff.rfl

/-- `S ⊆ Fin (k B.level)` is a `B`-support of `Γ ≤ Aut(T_n^k)` if
`Stab•_{Sym(B)}(S) ≤ Γ|_B`. -/
def IsBlockSupport {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (Γ : Subgroup (treeAut k)) (S : Finset (Fin (k B.level))) : Prop :=
  IsSupport (blockRestriction B Γ) S

theorem isBlockSupport_iff {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (Γ : Subgroup (treeAut k)) (S : Finset (Fin (k B.level))) :
    IsBlockSupport B Γ S ↔ IsSupport (blockRestriction B Γ) S := Iff.rfl

/-- An assignment `β : Fin (∏ j, k j) → Bool` is block-constant on `B` if it is constant on
each leaf set `L_0(v)` for `v ∈ B` and constant on all leaves outside `L_0(B)`. -/
def IsBlockConstant {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (β : Fin (treeLeafCount k) → Bool) : Prop :=
  (∀ c : Fin (k B.level), ∀ i j : Fin (treeLeafCount k),
    i ∈ subtreeLeaves (B.node c) → j ∈ subtreeLeaves (B.node c) → β i = β j) ∧
  (∀ i j : Fin (treeLeafCount k),
    i ∉ blockLeaves B → j ∉ blockLeaves B → β i = β j)

/-- Lift a block assignment `w : Fin (k B.level) → Bool` together with an exterior constant value
`c₀ : Bool` to a full leaf assignment `Fin (∏ j, k j) → Bool`. -/
noncomputable def liftBlockAssign {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (c₀ : Bool) (w : Fin (k B.level) → Bool) (i : Fin (treeLeafCount k)) : Bool := by
  classical
  exact if hmem : ∃ c : Fin (k B.level), i ∈ subtreeLeaves (B.node c) then
    w hmem.choose
  else c₀

theorem liftBlockAssign_eq_of_mem {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (c₀ : Bool) (w : Fin (k B.level) → Bool) {c : Fin (k B.level)}
    {i : Fin (treeLeafCount k)} (hi : i ∈ subtreeLeaves (B.node c))
    (hdisj : ∀ c₁ c₂ : Fin (k B.level), c₁ ≠ c₂ →
      Disjoint (subtreeLeaves (B.node c₁)) (subtreeLeaves (B.node c₂))) :
    liftBlockAssign B c₀ w i = w c := by
  classical
  unfold liftBlockAssign
  have hex : ∃ c' : Fin (k B.level), i ∈ subtreeLeaves (B.node c') := ⟨c, hi⟩
  simp only [hex, ↓reduceDIte]
  have huniq : hex.choose = c := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ _ hne) hex.choose_spec hi
  rw [huniq]

theorem liftBlockAssign_eq_of_not_mem {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (c₀ : Bool) (w : Fin (k B.level) → Bool) {i : Fin (treeLeafCount k)}
    (hi : i ∉ blockLeaves B) :
    liftBlockAssign B c₀ w i = c₀ := by
  classical
  unfold liftBlockAssign
  have hnot : ¬ ∃ c : Fin (k B.level), i ∈ subtreeLeaves (B.node c) := by
    rwa [← mem_blockLeaves_iff]
  simp only [hnot, ↓reduceDIte]

/-- The block Hamming weight `|β|_1^B`, counting the nodes `v ∈ B` where `β` is constantly `true`
on `L_0(v)`. -/
noncomputable def blockWeight {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (β : Fin (treeLeafCount k) → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter (fun c : Fin (k B.level) ↦
    ∀ i ∈ subtreeLeaves (B.node c), β i = true)).card

theorem blockWeight_eq_card {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (β : Fin (treeLeafCount k) → Bool) :
    blockWeight B β = (Finset.univ.filter (fun c : Fin (k B.level) ↦
      ∀ i ∈ subtreeLeaves (B.node c), β i = true)).card := by
  classical
  unfold blockWeight
  congr 1

/-- Definition `def:nestedBlockPeriod`: a function `f` has a `B`-period of length `ℓ > 0` if
`f β' = f β` for all `B`-constant assignments `β, β'` agreeing outside `L_0(B)` with
`|β'|_1^B = |β|_1^B + ℓ`. -/
def IsBlockPeriodic {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (f : (Fin (treeLeafCount k) → Bool) → Bool) (ℓ : ℕ) : Prop :=
  0 < ℓ ∧ ∀ β β' : Fin (treeLeafCount k) → Bool,
    IsBlockConstant B β → IsBlockConstant B β' →
    (∀ i, i ∉ blockLeaves B → β i = β' i) →
    blockWeight B β' = blockWeight B β + ℓ →
    f β' = f β

theorem isBlockPeriodic_iff {h : ℕ} {k : Fin h → ℕ} {B : TreeBlock k}
    {f : (Fin (treeLeafCount k) → Bool) → Bool} {ℓ : ℕ} :
    IsBlockPeriodic B f ℓ ↔
      0 < ℓ ∧ ∀ β β' : Fin (treeLeafCount k) → Bool,
        IsBlockConstant B β → IsBlockConstant B β' →
        (∀ i, i ∉ blockLeaves B → β i = β' i) →
        blockWeight B β' = blockWeight B β + ℓ →
        f β' = f β :=
  Iff.rfl

theorem isBlockConstant_iff {h : ℕ} {k : Fin h → ℕ} {B : TreeBlock k}
    {β : Fin (treeLeafCount k) → Bool} :
    IsBlockConstant B β ↔
      (∀ c : Fin (k B.level), ∀ i j : Fin (treeLeafCount k),
        i ∈ subtreeLeaves (B.node c) → j ∈ subtreeLeaves (B.node c) → β i = β j) ∧
      (∀ i j : Fin (treeLeafCount k),
        i ∉ blockLeaves B → j ∉ blockLeaves B → β i = β j) :=
  Iff.rfl

/-- Partial `B`-periodicity with respect to a `B`-support `S ⊆ B`: `f β' = f β` whenever `β, β'`
are `B`-constant, agree outside `L_0(B)` and on `L_0(v)` for every `v ∈ S`, and satisfy
`|β'|_1^B = |β|_1^B + ℓ`. -/
def IsPartialBlockPeriodic {h : ℕ} {k : Fin h → ℕ} (B : TreeBlock k)
    (S : Finset (Fin (k B.level)))
    (f : (Fin (treeLeafCount k) → Bool) → Bool) (ℓ : ℕ) : Prop :=
  0 < ℓ ∧ ∀ β β' : Fin (treeLeafCount k) → Bool,
    IsBlockConstant B β → IsBlockConstant B β' →
    (∀ i, i ∉ blockLeaves B → β i = β' i) →
    (∀ c ∈ S, ∀ i ∈ subtreeLeaves (B.node c), β i = β' i) →
    blockWeight B β' = blockWeight B β + ℓ →
    f β' = f β

theorem isPartialBlockPeriodic_iff {h : ℕ} {k : Fin h → ℕ} {B : TreeBlock k}
    {S : Finset (Fin (k B.level))} {f : (Fin (treeLeafCount k) → Bool) → Bool} {ℓ : ℕ} :
    IsPartialBlockPeriodic B S f ℓ ↔
      0 < ℓ ∧ ∀ β β' : Fin (treeLeafCount k) → Bool,
        IsBlockConstant B β → IsBlockConstant B β' →
        (∀ i, i ∉ blockLeaves B → β i = β' i) →
        (∀ c ∈ S, ∀ i ∈ subtreeLeaves (B.node c), β i = β' i) →
        blockWeight B β' = blockWeight B β + ℓ →
        f β' = f β :=
  Iff.rfl

end Papers.arxiv_2604_04760

end
