module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Floris Geerts, Rihan Hai,
   Alfons Laarman, Joon Hyung Lee, Guillermo A. Pérez, "Quadratic Sums-of-Powers for
   Fixed-Parameter Tractable Quantum-Circuit Simulation", arXiv:2605.29944,
   https://arxiv.org/abs/2605.29944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Combinatorics.Graph.Basic
public import Papers.arxiv_2605_29944.Defs
public import TauCeti.Combinatorics.Graph.LineGraph

/-!
# Quantum Circuits, Tensor-Network Graphs, and Path-Variable Segmentation

This module defines the quantum-circuit, tensor-network, and SOP variable-graph constructions of
arXiv:2605.29944 (Sections 2.2, 2.3, 3.1, and 6.2), together with their abstraction-preserving
semantic API:

## Main definitions

* `diagPhaseGate`, `tGate`, `sGate`, `zGate`, `czGate`: unitary gates in `Cslib.Quantum.Gate`
  complementing `Cslib.Quantum.Gate.hadamard` and `Cslib.Quantum.Gate.cnot`, with identities
  `tGate_mul_self` (`T² = S`), `sGate_mul_self` (`S² = Z`), and `cnot_eq_hadamard_cz_hadamard`
  (`CX = (I ⊗ H) · CZ · (I ⊗ H)`).
* `HDiagCZGate`, `HDiagCZCircuit`: circuits over `{H, D_{α,β}, CZ}` with commensurate phases
  modulo `r`, compiling into `Cslib.Quantum.Circuit`.
* `CircuitBond`, `tensorNetworkGraph`, `tensorLineGraph`, `contractionComplexity`: the
  tensor-network multigraph `N_C`, its line graph `L(N_C)`, and `cc(N_C) = tw(L(N_C))`.
* `SegmentVar`, `FreeSegmentVar`, `BoundaryCompatible`, `evalSegmentVar`, `sopVariableGraph`,
  `pinnedSop`: path-variable segmentation, boundary pinning, and the SOP variable graph `G_C`.
-/

public section

namespace Papers.arxiv_2605_29944

open scoped Graph

/-! ### 1. Elementary Unitary Gates (`{H, D_{α,β}, T, S, Z, CZ, CX}`) -/

/-- A single-qubit diagonal unitary matrix `diag(α, β)` for unit-modulus `α, β ∈ ℂ`. -/
noncomputable def diagPhaseMatrix (α β : ℂ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun y x ↦ if y = x then (if x 0 then β else α) else 0

/-- `diagPhaseMatrix α β` is unitary whenever `‖α‖ = 1` and `‖β‖ = 1`. -/
theorem diagPhaseMatrix_mem_unitaryGroup {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) :
    diagPhaseMatrix α β ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  have hmul : ∀ z : ℂ, ‖z‖ = 1 → star z * z = 1 := fun z hz ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  rw [Matrix.mem_unitaryGroup_iff']
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, diagPhaseMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single y]
  · simp only [↓reduceIte]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      cases y 0
      · exact hmul α hα
      · exact hmul β hβ
    · simp [hyx]
  · intro k _ hky
    simp [hky]
  · intro h; exact (h (Finset.mem_univ y)).elim

/-- Single-qubit diagonal phase gate `D_{α,β} = diag(α, β)` in `Cslib.Quantum.Gate 1`. -/
noncomputable def diagPhaseGate (α β : ℂ) (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) : Cslib.Quantum.Gate 1 :=
  ⟨diagPhaseMatrix α β, diagPhaseMatrix_mem_unitaryGroup hα hβ⟩

/-- Entry formula for `diagPhaseGate`. -/
theorem diagPhaseGate_apply (α β : ℂ) (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (y x : Fin 1 → Bool) :
    (diagPhaseGate α β hα hβ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then (if x 0 then β else α) else 0 := by
  rfl

/-- The `T = diag(1, e^{iπ/4})` gate in `Cslib.Quantum.Gate 1`. -/
noncomputable def tGate : Cslib.Quantum.Gate 1 :=
  diagPhaseGate 1 (omegaRoot 8) (by simp) (norm_omegaRoot 8)

/-- The `S = diag(1, i)` phase gate in `Cslib.Quantum.Gate 1`. -/
noncomputable def sGate : Cslib.Quantum.Gate 1 :=
  diagPhaseGate 1 (ZMod.stdAddChar (2 : ZMod 8)) (by simp) (norm_stdAddChar 8 2)

/-- The Pauli `Z = diag(1, -1)` gate in `Cslib.Quantum.Gate 1`. -/
noncomputable def zGate : Cslib.Quantum.Gate 1 :=
  diagPhaseGate 1 (-1) (by simp) (by simp)

/-- `T² = S` in `Cslib.Quantum.Gate 1` (Section 2.2). -/
theorem tGate_mul_self : tGate * tGate = sGate := by
  apply Subtype.ext
  ext y x
  change (tGate.1 * tGate.1) y x = sGate.1 y x
  rw [Matrix.mul_apply]
  have hT : ∀ u v, tGate.1 u v = if u = v then (if v 0 then omegaRoot 8 else 1) else 0 :=
    fun u v ↦ diagPhaseGate_apply _ _ _ _ u v
  have hS : ∀ u v, sGate.1 u v =
      if u = v then (if v 0 then ZMod.stdAddChar (2 : ZMod 8) else 1) else 0 :=
    fun u v ↦ diagPhaseGate_apply _ _ _ _ u v
  simp only [hT, hS]
  rw [Finset.sum_eq_single y]
  · simp only [↓reduceIte]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      cases y 0
      · simp
      · simp only [↓reduceIte, omegaRoot_eq]
        rw [← AddChar.map_add_eq_mul]
        norm_num
    · simp [hyx]
  · intro k _ hky
    simp [Ne.symm hky]
  · intro h; exact (h (Finset.mem_univ y)).elim

/-- `S² = Z` in `Cslib.Quantum.Gate 1`. -/
theorem sGate_mul_self : sGate * sGate = zGate := by
  apply Subtype.ext
  ext y x
  change (sGate.1 * sGate.1) y x = zGate.1 y x
  rw [Matrix.mul_apply]
  have hS : ∀ u v, sGate.1 u v =
      if u = v then (if v 0 then ZMod.stdAddChar (2 : ZMod 8) else 1) else 0 :=
    fun u v ↦ diagPhaseGate_apply _ _ _ _ u v
  have hZ : ∀ u v, zGate.1 u v = if u = v then (if v 0 then -1 else 1) else 0 :=
    fun u v ↦ diagPhaseGate_apply _ _ _ _ u v
  simp only [hS, hZ]
  rw [Finset.sum_eq_single y]
  · simp only [↓reduceIte]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      cases y 0
      · simp
      · simp only [↓reduceIte, stdAddChar_two_zmod8, Complex.I_mul_I]
    · simp [hyx]
  · intro k _ hky
    simp [Ne.symm hky]
  · intro h; exact (h (Finset.mem_univ y)).elim

/-- The two-qubit controlled-`Z` matrix `diag(1, 1, 1, -1)`. -/
def czMatrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  Matrix.of fun y x ↦ if y = x then (if x 0 && x 1 then -1 else 1) else 0

/-- `czMatrix` is unitary. -/
theorem czMatrix_mem_unitaryGroup : czMatrix ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, czMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single y]
  · simp only [↓reduceIte]
    by_cases hyx : y = x
    · subst hyx
      cases y 0 <;> cases y 1 <;> simp
    · simp [hyx]
  · intro k _ hky
    simp [hky]
  · intro h; exact (h (Finset.mem_univ y)).elim

/-- The two-qubit `CZ` gate in `Cslib.Quantum.Gate 2`. -/
def czGate : Cslib.Quantum.Gate 2 :=
  ⟨czMatrix, czMatrix_mem_unitaryGroup⟩

/-- Entry formula for `czGate`. -/
theorem czGate_apply (y x : Fin 2 → Bool) :
    (czGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 then -1 else 1) else 0 := by
  rfl

/-- `CX = (I ⊗ H) · CZ · (I ⊗ H)` in `Cslib.Quantum.Gate 2` (Section 6.2). -/
theorem cnot_eq_hadamard_cz_hadamard :
    Cslib.Quantum.Gate.cnot =
      Cslib.Quantum.place ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
        Cslib.Quantum.Gate.hadamard *
      czGate *
      Cslib.Quantum.place ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
        Cslib.Quantum.Gate.hadamard := by
  apply Subtype.ext
  let emb : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let H1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
    (Cslib.Quantum.place emb Cslib.Quantum.Gate.hadamard).1
  have hH1 : ∀ u v : Fin 2 → Bool,
      H1 u v = if u 0 = v 0 then
        (if u 1 && v 1 then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
    intro u v
    change (Cslib.Quantum.place emb Cslib.Quantum.Gate.hadamard : Matrix _ _ ℂ) u v = _
    rw [Cslib.Quantum.place_apply, Cslib.Quantum.Gate.hadamard_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h
      exact h 0 fun ⟨_, hi⟩ ↦ absurd (show (1 : Fin 2) = 0 from hi) (by decide)
    · intro h j hj
      fin_cases j
      · exact h
      · exact (hj ⟨0, rfl⟩).elim
  ext y x
  change Cslib.Quantum.Gate.cnot.1 y x = ((H1 * czGate.1) * H1) y x
  rw [Matrix.mul_apply]
  have hleft : ∀ k : Fin 2 → Bool,
      (H1 * czGate.1) y k = H1 y k * (if k 0 && k 1 then -1 else 1) := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [czGate_apply]
    · intro j _ hjk
      simp [czGate_apply, hjk]
    · intro h; exact (h (Finset.mem_univ k)).elim
  simp_rw [hleft, hH1]
  have hcnot : Cslib.Quantum.Gate.cnot.1 y x =
      if y 0 = x 0 ∧ y 1 = (x 1 ^^ x 0) then 1 else 0 := by
    change (Cslib.Quantum.Gate.cnot : Matrix _ _ ℂ) y x = _
    simp only [Cslib.Quantum.Gate.cnot, Cslib.Quantum.Gate.ofInvolutive,
      Cslib.Quantum.Gate.ofPerm_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h
      have h0 : y 0 = Function.update x 1 (x 1 ^^ x 0) 0 := congrFun h 0
      have h1 : y 1 = Function.update x 1 (x 1 ^^ x 0) 1 := congrFun h 1
      simp only [Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide),
        Function.update_self] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i
      · change y 0 = Function.update x 1 (x 1 ^^ x 0) 0
        simpa only [Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)] using h0
      · change y 1 = Function.update x 1 (x 1 ^^ x 0) 1
        simpa only [Function.update_self] using h1
  rw [hcnot]
  let mk : Bool → Bool → Fin 2 → Bool := fun a b i ↦ if i = 0 then a else b
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p ↦ mk p.1 p.2
      invFun := fun g ↦ (g 0, g 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun g ↦ by ext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, mk]
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 * 2 = 1 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  cases y 0 <;> cases y 1 <;> cases x 0 <;> cases x 1 <;>
    simp <;>
    ring_nf <;>
    exact hsq.symm

/-! ### 2. Syntactic Circuits over `{H, D_{α,β}, CZ}` and `{H, T, CZ}` -/

/-- An elementary gate over `{H, D_{α,β}, CZ}` with commensurate diagonal phases modulo `r`
(Sections 2.2 and 6.2). For `r = 8` with `basePhase = 1` and `exponent = 1`, this is `{H, T, CZ}`.
-/
inductive HDiagCZGate (r n : ℕ) : Type
  /-- Single-qubit Hadamard gate `H_a`. -/
  | hadamard (wire : Fin n)
  /-- Single-qubit diagonal phase gate `D_{α, α ω_r^d}` on wire `a`. -/
  | diag (wire : Fin n) (basePhase : ℂ) (norm_basePhase : ‖basePhase‖ = 1) (exponent : ZMod r)
  /-- Two-qubit controlled-`Z` gate `CZ_{a, b}` on distinct wires `a ≠ b`. -/
  | cz (wire₁ wire₂ : Fin n) (hne : wire₁ ≠ wire₂)

namespace HDiagCZGate

/-- The standard `T` gate on wire `a` as an `HDiagCZGate 8 n`. -/
noncomputable abbrev tGate {n : ℕ} (wire : Fin n) : HDiagCZGate 8 n :=
  .diag wire 1 (by simp) 1

/-- The standard `S` gate on wire `a` as an `HDiagCZGate 8 n`. -/
noncomputable abbrev sGate {n : ℕ} (wire : Fin n) : HDiagCZGate 8 n :=
  .diag wire 1 (by simp) 2

/-- The standard `Z` gate on wire `a` as an `HDiagCZGate 8 n`. -/
noncomputable abbrev zGate {n : ℕ} (wire : Fin n) : HDiagCZGate 8 n :=
  .diag wire 1 (by simp) 4

/-- Predicate: gate `g` acts on qubit wire `a`. -/
def actsOn {r n : ℕ} (g : HDiagCZGate r n) (a : Fin n) : Prop :=
  match g with
  | .hadamard w => w = a
  | .diag w _ _ _ => w = a
  | .cz w₁ w₂ _ => w₁ = a ∨ w₂ = a

@[simp]
theorem actsOn_hadamard {r n : ℕ} (w a : Fin n) :
    (HDiagCZGate.hadamard w : HDiagCZGate r n).actsOn a ↔ w = a := by rfl

@[simp]
theorem actsOn_diag {r n : ℕ} (w a : Fin n) (α : ℂ) (hα : ‖α‖ = 1) (d : ZMod r) :
    (HDiagCZGate.diag w α hα d).actsOn a ↔ w = a := by rfl

@[simp]
theorem actsOn_cz {r n : ℕ} (w₁ w₂ a : Fin n) (hne : w₁ ≠ w₂) :
    (HDiagCZGate.cz w₁ w₂ hne : HDiagCZGate r n).actsOn a ↔ w₁ = a ∨ w₂ = a := by rfl

/-- Decidability of `actsOn`. -/
instance instDecidableActsOn {r n : ℕ} (g : HDiagCZGate r n) (a : Fin n) :
    Decidable (g.actsOn a) := by
  cases g with
  | hadamard w => exact decidable_of_iff (w = a) (actsOn_hadamard w a).symm
  | diag w α hα d => exact decidable_of_iff (w = a) (actsOn_diag w a α hα d).symm
  | cz w₁ w₂ hne => exact decidable_of_iff (w₁ = a ∨ w₂ = a) (actsOn_cz w₁ w₂ a hne).symm

/-- Predicate: gate `g` is a Hadamard gate on wire `a`. -/
def isHadamardOn {r n : ℕ} (g : HDiagCZGate r n) (a : Fin n) : Prop :=
  g = .hadamard a

@[simp]
theorem isHadamardOn_hadamard {r n : ℕ} (w a : Fin n) :
    (HDiagCZGate.hadamard w : HDiagCZGate r n).isHadamardOn a ↔ w = a := by
  simp [isHadamardOn]

@[simp]
theorem isHadamardOn_diag {r n : ℕ} (w a : Fin n) (α : ℂ) (hα : ‖α‖ = 1) (d : ZMod r) :
    ¬ (HDiagCZGate.diag w α hα d).isHadamardOn a := by
  simp [isHadamardOn]

@[simp]
theorem isHadamardOn_cz {r n : ℕ} (w₁ w₂ a : Fin n) (hne : w₁ ≠ w₂) :
    ¬ (HDiagCZGate.cz w₁ w₂ hne : HDiagCZGate r n).isHadamardOn a := by
  simp [isHadamardOn]

/-- A `T` gate is not a Hadamard gate on any wire. -/
theorem isHadamardOn_tGate {n : ℕ} (w a : Fin n) :
    ¬ (HDiagCZGate.tGate w).isHadamardOn a :=
  isHadamardOn_diag w a 1 (by simp) 1

/-- Every Hadamard gate on wire `a` acts on wire `a`. -/
theorem actsOn_of_isHadamardOn {r n : ℕ} {g : HDiagCZGate r n} {a : Fin n}
    (h : g.isHadamardOn a) : g.actsOn a := by
  rw [isHadamardOn] at h
  rw [h, actsOn_hadamard]

/-- Decidability of `isHadamardOn`. -/
instance instDecidableIsHadamardOn {r n : ℕ} (g : HDiagCZGate r n) (a : Fin n) :
    Decidable (g.isHadamardOn a) := by
  cases g with
  | hadamard w => exact decidable_of_iff (w = a) (isHadamardOn_hadamard w a).symm
  | diag w α hα d => exact isFalse (isHadamardOn_diag w a α hα d)
  | cz w₁ w₂ hne => exact isFalse (isHadamardOn_cz w₁ w₂ a hne)

/-- Boolean predicate: gate `g` is a Hadamard gate on some wire. -/
def isHadamard {r n : ℕ} : HDiagCZGate r n → Bool
  | .hadamard _ => true
  | .diag _ _ _ _ => false
  | .cz _ _ _ => false

@[simp]
theorem isHadamard_hadamard {r n : ℕ} (w : Fin n) :
    (HDiagCZGate.hadamard w : HDiagCZGate r n).isHadamard = true := by rfl

@[simp]
theorem isHadamard_diag {r n : ℕ} (w : Fin n) (α : ℂ) (hα : ‖α‖ = 1) (d : ZMod r) :
    (HDiagCZGate.diag w α hα d).isHadamard = false := by rfl

@[simp]
theorem isHadamard_cz {r n : ℕ} (w₁ w₂ : Fin n) (hne : w₁ ≠ w₂) :
    (HDiagCZGate.cz w₁ w₂ hne : HDiagCZGate r n).isHadamard = false := by rfl

/-- A `T` gate has `isHadamard = false`. -/
theorem isHadamard_tGate {n : ℕ} (w : Fin n) :
    (HDiagCZGate.tGate w).isHadamard = false := by rfl

/-- Predicate: gate `g` belongs to `{H, T, CZ}` (for `r = 8`). -/
def IsHTCZ {n : ℕ} : HDiagCZGate 8 n → Prop
  | .hadamard _ => True
  | .diag _ α _ d => α = 1 ∧ d = 1
  | .cz _ _ _ => True

@[simp]
theorem isHTCZ_hadamard {n : ℕ} (w : Fin n) :
    (HDiagCZGate.hadamard w : HDiagCZGate 8 n).IsHTCZ := by trivial

@[simp]
theorem isHTCZ_tGate {n : ℕ} (w : Fin n) : (HDiagCZGate.tGate w).IsHTCZ := by
  exact ⟨rfl, rfl⟩

@[simp]
theorem isHTCZ_cz {n : ℕ} (w₁ w₂ : Fin n) (hne : w₁ ≠ w₂) :
    (HDiagCZGate.cz w₁ w₂ hne : HDiagCZGate 8 n).IsHTCZ := by trivial

/-- Predicate: gate `g` belongs to `{H, CZ}` (no diagonal gates). -/
def IsHCZ {r n : ℕ} : HDiagCZGate r n → Prop
  | .hadamard _ => True
  | .diag _ _ _ _ => False
  | .cz _ _ _ => True

@[simp]
theorem isHCZ_hadamard {r n : ℕ} (w : Fin n) :
    (HDiagCZGate.hadamard w : HDiagCZGate r n).IsHCZ := by trivial

@[simp]
theorem isHCZ_cz {r n : ℕ} (w₁ w₂ : Fin n) (hne : w₁ ≠ w₂) :
    (HDiagCZGate.cz w₁ w₂ hne : HDiagCZGate r n).IsHCZ := by trivial

/-- The global-phase factor `α` contributed by a gate (`1` for `H` and `CZ`). -/
def basePhaseFactor {r n : ℕ} : HDiagCZGate r n → ℂ
  | .hadamard _ => 1
  | .diag _ α _ _ => α
  | .cz _ _ _ => 1

@[simp]
theorem basePhaseFactor_hadamard {r n : ℕ} (w : Fin n) :
    (HDiagCZGate.hadamard w : HDiagCZGate r n).basePhaseFactor = 1 := by rfl

@[simp]
theorem basePhaseFactor_diag {r n : ℕ} (w : Fin n) (α : ℂ) (hα : ‖α‖ = 1) (d : ZMod r) :
    (HDiagCZGate.diag w α hα d).basePhaseFactor = α := by rfl

@[simp]
theorem basePhaseFactor_cz {r n : ℕ} (w₁ w₂ : Fin n) (hne : w₁ ≠ w₂) :
    (HDiagCZGate.cz w₁ w₂ hne : HDiagCZGate r n).basePhaseFactor = 1 := by rfl

/-- Embedding of a single wire `w : Fin n`. -/
private def wire1Emb {n : ℕ} (w : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ w, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- Embedding of two distinct wires `w₁ ≠ w₂ : Fin n`. -/
private def wire2Emb {n : ℕ} (w₁ w₂ : Fin n) (hne : w₁ ≠ w₂) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then w₁ else w₂, fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne hij).elim
    · exact (hne hij.symm).elim
    · rfl⟩

/-- Compile an `HDiagCZGate r n` to a `Cslib.Quantum.PlacedGate n`. -/
noncomputable def toPlacedGate {r n : ℕ} [NeZero r] : HDiagCZGate r n → Cslib.Quantum.PlacedGate n
  | .hadamard w => ⟨1, Cslib.Quantum.Gate.hadamard, wire1Emb w⟩
  | .diag w α hα d =>
    ⟨1, diagPhaseGate α (α * ZMod.stdAddChar d) hα (by simp [hα]), wire1Emb w⟩
  | .cz w₁ w₂ hne => ⟨2, czGate, wire2Emb w₁ w₂ hne⟩

/-- Matrix entry formula for `(HDiagCZGate.toPlacedGate g).matrix` on basis states. -/
theorem toPlacedGate_matrix_apply {r n : ℕ} [NeZero r] (hr_even : Even r)
    (g : HDiagCZGate r n) (w y : Fin n → Bool) :
    (g.toPlacedGate.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) w y =
      match g with
      | .hadamard a =>
        if ∀ j, j ≠ a → w j = y j then
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            ZMod.stdAddChar (if w a && y a then ((r / 2 : ℕ) : ZMod r) else 0)
        else 0
      | .diag a α _ d =>
        if w = y then α * ZMod.stdAddChar (if y a then d else 0) else 0
      | .cz a b _ =>
        if w = y then
          ZMod.stdAddChar (if y a && y b then ((r / 2 : ℕ) : ZMod r) else 0)
        else 0 := by
  have hneg : ZMod.stdAddChar ((r / 2 : ℕ) : ZMod r) = -1 := stdAddChar_half_eq_neg_one hr_even
  have hw1 : ∀ (a : Fin n) (i : Fin 1), wire1Emb a i = a := fun _ _ ↦ rfl
  have hw2_0 : ∀ (a b : Fin n) (hne : a ≠ b), wire2Emb a b hne 0 = a := fun _ _ _ ↦ rfl
  have hw2_1 : ∀ (a b : Fin n) (hne : a ≠ b), wire2Emb a b hne 1 = b := fun _ _ _ ↦ rfl
  cases g with
  | hadamard a =>
    simp only [toPlacedGate, Cslib.Quantum.PlacedGate.matrix_apply,
      Cslib.Quantum.Gate.hadamard_apply, Function.comp_apply, hw1]
    have hcond : (∀ j : Fin n, (¬ ∃ _ : Fin 1, a = j) → w j = y j) ↔ ∀ j, j ≠ a → w j = y j := by
      simp [eq_comm]
    refine if_congr hcond ?_ rfl
    rw [mul_comm]
    congr 1
    · simp
    · cases w a <;> cases y a <;> simp [hneg]
  | diag a α hα d =>
    simp only [toPlacedGate, Cslib.Quantum.PlacedGate.matrix_apply, diagPhaseGate_apply]
    have hiff : ((∀ j : Fin n, (¬ ∃ i : Fin 1, wire1Emb a i = j) → w j = y j) ∧
        (w ∘ wire1Emb a) = (y ∘ wire1Emb a)) ↔ w = y := by
      constructor
      · rintro ⟨hoff, ha⟩
        ext j
        by_cases hja : j = a
        · subst hja; simpa [hw1] using congrFun ha 0
        · exact hoff j fun ⟨i, h⟩ ↦ hja (hw1 a i ▸ h).symm
      · rintro rfl
        exact ⟨fun _ _ ↦ rfl, rfl⟩
    by_cases hwy : w = y
    · subst hwy
      simp only [↓reduceIte, Function.comp_apply, hw1]
      cases w a <;> simp
    · simp only [hwy, ↓reduceIte]
      by_cases h1 : ∀ j : Fin n, (¬ ∃ i : Fin 1, wire1Emb a i = j) → w j = y j
      · have h2 : (w ∘ wire1Emb a) ≠ (y ∘ wire1Emb a) := fun h2 ↦ hwy (hiff.mp ⟨h1, h2⟩)
        simp only [h2, ↓reduceIte, ite_self]
      · simp only [h1, ↓reduceIte]
  | cz a b hne =>
    simp only [toPlacedGate, Cslib.Quantum.PlacedGate.matrix_apply, czGate_apply]
    have hiff : ((∀ j : Fin n, (¬ ∃ i : Fin 2, wire2Emb a b hne i = j) → w j = y j) ∧
        (w ∘ wire2Emb a b hne) = (y ∘ wire2Emb a b hne)) ↔ w = y := by
      constructor
      · rintro ⟨hoff, hab⟩
        ext j
        by_cases hja : j = a
        · subst hja; simpa [hw2_0] using congrFun hab 0
        · by_cases hjb : j = b
          · subst hjb; simpa [hw2_1] using congrFun hab 1
          · refine hoff j ?_
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hja (hw2_0 a b hne ▸ hi).symm
            · exact hjb (hw2_1 a b hne ▸ hi).symm
      · rintro rfl
        exact ⟨fun _ _ ↦ rfl, rfl⟩
    by_cases hwy : w = y
    · subst hwy
      simp only [↓reduceIte, Function.comp_apply, hw2_0, hw2_1]
      cases w a <;> cases w b <;> simp [hneg]
    · simp only [hwy, ↓reduceIte]
      by_cases h1 : ∀ j : Fin n, (¬ ∃ i : Fin 2, wire2Emb a b hne i = j) → w j = y j
      · have h2 : (w ∘ wire2Emb a b hne) ≠ (y ∘ wire2Emb a b hne) :=
          fun h2 ↦ hwy (hiff.mp ⟨h1, h2⟩)
        simp only [h2, ↓reduceIte, ite_self]
      · simp only [h1, ↓reduceIte]

end HDiagCZGate

/-- A quantum circuit over `{H, D_{α,β}, CZ}` with commensurate modulus `r` on `n` qubits,
ordered as applied (`U_1` first, `U_m` last). -/
abbrev HDiagCZCircuit (r n : ℕ) := List (HDiagCZGate r n)

namespace HDiagCZCircuit

/-- Every gate of `C` is in `{H, T, CZ}`. -/
def IsHTCZ {n : ℕ} (C : HDiagCZCircuit 8 n) : Prop :=
  ∀ g ∈ C, g.IsHTCZ

/-- Characterization of `HDiagCZCircuit.IsHTCZ`. -/
theorem isHTCZ_iff {n : ℕ} {C : HDiagCZCircuit 8 n} :
    C.IsHTCZ ↔ ∀ g ∈ C, g.IsHTCZ := by
  rfl

/-- Every gate of `C` is in `{H, CZ}`. -/
def IsHCZ {r n : ℕ} (C : HDiagCZCircuit r n) : Prop :=
  ∀ g ∈ C, g.IsHCZ

/-- Characterization of `HDiagCZCircuit.IsHCZ`. -/
theorem isHCZ_iff {r n : ℕ} {C : HDiagCZCircuit r n} :
    C.IsHCZ ↔ ∀ g ∈ C, g.IsHCZ := by
  rfl

/-- Every `{H, CZ}` circuit at `r = 8` is in `{H, T, CZ}`. -/
theorem IsHCZ.isHTCZ {n : ℕ} {C : HDiagCZCircuit 8 n} (h : C.IsHCZ) : C.IsHTCZ := by
  intro g hg
  have h1 := h g hg
  cases g with
  | hadamard _ => trivial
  | diag _ _ _ _ => cases h1
  | cz _ _ _ => trivial

/-- Compile `C` to a `Cslib.Quantum.Circuit n`. -/
noncomputable def toCircuit {r n : ℕ} [NeZero r] (C : HDiagCZCircuit r n) :
    Cslib.Quantum.Circuit n :=
  C.map HDiagCZGate.toPlacedGate

/-- The strong-simulation amplitude `⟨z | C | y⟩` of `C` on computational basis states `y, z`. -/
noncomputable def amplitude {r n : ℕ} [NeZero r] (C : HDiagCZCircuit r n)
    (y z : Fin n → Bool) : ℂ :=
  (C.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z y

/-- Empty circuit has Kronecker-delta amplitude. -/
theorem amplitude_nil {r n : ℕ} [NeZero r] (y z : Fin n → Bool) :
    amplitude ([] : HDiagCZCircuit r n) y z = if y = z then 1 else 0 := by
  simp [amplitude, toCircuit, Matrix.one_apply, eq_comm]

/-- Prepending a gate `g` to `C` multiplies amplitudes by `g`'s matrix column. -/
theorem amplitude_cons {r n : ℕ} [NeZero r] (g : HDiagCZGate r n) (C : HDiagCZCircuit r n)
    (y z : Fin n → Bool) :
    amplitude (g :: C) y z =
      ∑ w : Fin n → Bool, amplitude C w z *
        (g.toPlacedGate.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) w y := by
  change (C.toCircuit.matrix.1 * g.toPlacedGate.matrix.1) z y = _
  rw [Matrix.mul_apply]
  rfl

/-- Number of Hadamard gates in `C`. -/
def hadamardCount {r n : ℕ} (C : HDiagCZCircuit r n) : ℕ :=
  C.countP HDiagCZGate.isHadamard

@[simp]
theorem hadamardCount_nil {r n : ℕ} : hadamardCount ([] : HDiagCZCircuit r n) = 0 := by rfl

@[simp]
theorem hadamardCount_cons {r n : ℕ} (g : HDiagCZGate r n) (C : HDiagCZCircuit r n) :
    hadamardCount (g :: C) = (if g.isHadamard then 1 else 0) + hadamardCount C := by
  unfold hadamardCount
  cases hg : g.isHadamard <;> simp [hg, add_comm]

/-- `hadamardCount C ≤ C.length`. -/
theorem hadamardCount_le_length {r n : ℕ} (C : HDiagCZCircuit r n) :
    C.hadamardCount ≤ C.length := by
  exact List.countP_le_length

/-- Number of Hadamard gates on wire `a` strictly before position `k`. -/
def hadamardDepthBefore {r n : ℕ} (C : HDiagCZCircuit r n) (a : Fin n) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin C.length ↦ i.val < k ∧ (C.get i).isHadamardOn a).card

/-- Explicit cardinality characterization of `hadamardDepthBefore`. -/
theorem hadamardDepthBefore_eq_card {r n : ℕ} (C : HDiagCZCircuit r n) (a : Fin n) (k : ℕ) :
    C.hadamardDepthBefore a k =
      (Finset.univ.filter fun i : Fin C.length ↦ i.val < k ∧ (C.get i).isHadamardOn a).card := by
  rfl

/-- Monotonicity of `hadamardDepthBefore` in the cutoff index. -/
theorem hadamardDepthBefore_mono {r n : ℕ} (C : HDiagCZCircuit r n) (a : Fin n) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : C.hadamardDepthBefore a k₁ ≤ C.hadamardDepthBefore a k₂ := by
  unfold hadamardDepthBefore
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨lt_of_lt_of_le hj.1 hk, hj.2⟩

/-- Total Hadamard depth `k_a` of wire `a` in `C` (Section 2.2). -/
def hadamardDepth {r n : ℕ} (C : HDiagCZCircuit r n) (a : Fin n) : ℕ :=
  hadamardDepthBefore C a C.length

/-- `hadamardDepth C a = hadamardDepthBefore C a C.length`. -/
theorem hadamardDepth_eq {r n : ℕ} (C : HDiagCZCircuit r n) (a : Fin n) :
    C.hadamardDepth a = C.hadamardDepthBefore a C.length := by
  rfl

@[simp]
theorem hadamardDepthBefore_nil {r n : ℕ} (a : Fin n) (k : ℕ) :
    hadamardDepthBefore ([] : HDiagCZCircuit r n) a k = 0 := by
  simp [hadamardDepthBefore]

@[simp]
theorem hadamardDepth_nil {r n : ℕ} (a : Fin n) :
    hadamardDepth ([] : HDiagCZCircuit r n) a = 0 := by
  simp [hadamardDepth]

@[simp]
theorem hadamardDepthBefore_zero {r n : ℕ} (C : HDiagCZCircuit r n) (a : Fin n) :
    C.hadamardDepthBefore a 0 = 0 := by
  simp [hadamardDepthBefore]

/-- One-step recurrence for `hadamardDepthBefore` across gate `i`. -/
theorem hadamardDepthBefore_succ {r n : ℕ} (C : HDiagCZCircuit r n) (a : Fin n)
    (i : Fin C.length) :
    C.hadamardDepthBefore a (i.val + 1) =
      C.hadamardDepthBefore a i.val + (if (C.get i).isHadamardOn a then 1 else 0) := by
  unfold hadamardDepthBefore
  by_cases hH : (C.get i).isHadamardOn a
  · simp only [hH, ↓reduceIte]
    have hset : (Finset.univ.filter fun j : Fin C.length ↦
        j.val < i.val + 1 ∧ (C.get j).isHadamardOn a) =
        insert i (Finset.univ.filter fun j : Fin C.length ↦
          j.val < i.val ∧ (C.get j).isHadamardOn a) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact Or.inr ⟨hlt', hj⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hlt, hj⟩)
        · exact ⟨Nat.lt_succ_self _, hH⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hj⟩
    have hni : i ∉ Finset.univ.filter (fun j : Fin C.length ↦
        j.val < i.val ∧ (C.get j).isHadamardOn a) := by simp
    rw [hset, Finset.card_insert_of_notMem hni]
  · simp only [hH, ↓reduceIte, add_zero]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hj⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact ⟨hlt', hj⟩
      · exact (hH (Fin.ext heq ▸ hj)).elim
    · rintro ⟨hlt, hj⟩
      exact ⟨Nat.lt_succ_of_lt hlt, hj⟩

/-- `hadamardDepthBefore` on `g :: C` at index `k + 1`. -/
theorem hadamardDepthBefore_cons_succ {r n : ℕ} (g : HDiagCZGate r n) (C : HDiagCZCircuit r n)
    (a : Fin n) (k : ℕ) :
    hadamardDepthBefore (g :: C) a (k + 1) =
      (if g.isHadamardOn a then 1 else 0) + C.hadamardDepthBefore a k := by
  unfold hadamardDepthBefore
  let S := Finset.univ.filter fun j : Fin (g :: C).length ↦
    j.val < k + 1 ∧ ((g :: C).get j).isHadamardOn a
  let T := Finset.univ.filter fun j : Fin C.length ↦
    j.val < k ∧ (C.get j).isHadamardOn a
  have hT : T.card = (T.map ⟨Fin.succ, Fin.succ_injective _⟩).card :=
    (Finset.card_map _).symm
  have h0ni : (0 : Fin (g :: C).length) ∉ T.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro j _ h
    exact Fin.succ_ne_zero j h
  by_cases hg : g.isHadamardOn a
  · simp only [hg, ↓reduceIte]
    have hEq : S = insert 0 (T.map ⟨Fin.succ, Fin.succ_injective _⟩) := by
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [S, hg]
      · intro i
        simp [S, T]
    change S.card = 1 + T.card
    rw [hEq, Finset.card_insert_of_notMem h0ni, ← hT]
    omega
  · simp only [hg, ↓reduceIte, zero_add]
    have hEq : S = T.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [S, hg]
      · intro i
        simp [S, T]
    change S.card = T.card
    rw [hEq, ← hT]

/-- `hadamardDepth` on `g :: C`. -/
theorem hadamardDepth_cons {r n : ℕ} (g : HDiagCZGate r n) (C : HDiagCZCircuit r n) (a : Fin n) :
    hadamardDepth (g :: C) a = (if g.isHadamardOn a then 1 else 0) + C.hadamardDepth a := by
  simpa [hadamardDepth] using hadamardDepthBefore_cons_succ g C a C.length

/-- Sum of per-wire Hadamard depths equals total Hadamard count `m_H`. -/
theorem sum_hadamardDepth_eq_hadamardCount {r n : ℕ} (C : HDiagCZCircuit r n) :
    ∑ a : Fin n, C.hadamardDepth a = C.hadamardCount := by
  induction C with
  | nil => simp
  | cons g gs ih =>
    simp_rw [hadamardDepth_cons, Finset.sum_add_distrib, ih, hadamardCount_cons]
    cases g with
    | hadamard w =>
      have h1 : (∑ a : Fin n, if (HDiagCZGate.hadamard w : HDiagCZGate r n).isHadamardOn a
          then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single w]
        · simp
        · intro a _ haw; simp [Ne.symm haw]
        · intro h; exact (h (Finset.mem_univ w)).elim
      rw [h1]
      simp
    | diag _ _ _ _ => simp
    | cz _ _ _ => simp

/-- Product of the diagonal base phases `∏ α_g` across all gates in `C`. -/
def basePhaseProd {r n : ℕ} (C : HDiagCZCircuit r n) : ℂ :=
  (C.map HDiagCZGate.basePhaseFactor).prod

@[simp]
theorem basePhaseProd_nil {r n : ℕ} : basePhaseProd ([] : HDiagCZCircuit r n) = 1 := by rfl

@[simp]
theorem basePhaseProd_cons {r n : ℕ} (g : HDiagCZGate r n) (C : HDiagCZCircuit r n) :
    basePhaseProd (g :: C) = g.basePhaseFactor * basePhaseProd C := by
  simp [basePhaseProd]

/-- Normalization denominator `R = (√2)^{m_H} / (∏ α_g)` so that `Z = R⁻¹ ∑ ω_r^{f(x)}`. -/
noncomputable def normFactor {r n : ℕ} (C : HDiagCZCircuit r n) : ℂ :=
  (((Real.sqrt 2 : ℝ) : ℂ) ^ C.hadamardCount) * (C.basePhaseProd)⁻¹

/-- Explicit formula for `normFactor`. -/
theorem normFactor_eq {r n : ℕ} (C : HDiagCZCircuit r n) :
    C.normFactor = (((Real.sqrt 2 : ℝ) : ℂ) ^ C.hadamardCount) * (C.basePhaseProd)⁻¹ := by
  rfl

@[simp]
theorem normFactor_nil {r n : ℕ} : normFactor ([] : HDiagCZCircuit r n) = 1 := by
  simp [normFactor]

/-- Inverse normalization update when prepending a gate. -/
theorem normFactor_inv_cons {r n : ℕ} (g : HDiagCZGate r n) (C : HDiagCZCircuit r n) :
    (normFactor (g :: C))⁻¹ =
      C.normFactor⁻¹ *
        ((if g.isHadamard then (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) else 1) * g.basePhaseFactor) := by
  unfold normFactor
  rw [hadamardCount_cons, basePhaseProd_cons]
  cases hg : g.isHadamard <;> simp [pow_add] <;> ring

/-- For `{H, T, CZ}` circuits, `basePhaseProd = 1`. -/
theorem basePhaseProd_eq_one_of_isHTCZ {n : ℕ} {C : HDiagCZCircuit 8 n} (hC : C.IsHTCZ) :
    C.basePhaseProd = 1 := by
  induction C with
  | nil => rfl
  | cons g gs ih =>
    have hg : g.basePhaseFactor = 1 := by
      have h1 := hC g List.mem_cons_self
      cases g with
      | hadamard _ => rfl
      | diag _ _ _ _ => exact h1.1
      | cz _ _ _ => rfl
    have hgs : basePhaseProd gs = 1 :=
      ih (fun g' hg' ↦ hC g' (List.mem_cons_of_mem g hg'))
    rw [basePhaseProd_cons, hg, one_mul, hgs]

/-- For `{H, T, CZ}` circuits, `normFactor = (√2)^{m_H}`. -/
theorem normFactor_eq_sqrt_two_pow_of_isHTCZ {n : ℕ} {C : HDiagCZCircuit 8 n} (hC : C.IsHTCZ) :
    C.normFactor = ((Real.sqrt 2 : ℝ) : ℂ) ^ C.hadamardCount := by
  rw [normFactor_eq, basePhaseProd_eq_one_of_isHTCZ hC, inv_one, mul_one]

end HDiagCZCircuit

/-! ### 3. Tensor-Network Multigraph `N_C`, Line Graph `L(N_C)`, and Contraction Complexity -/

/-- An internal bond of the tensor network `N_C` (Section 2.3): a qubit wire `wire` together with
two consecutive gate positions `src < dst` acting on `wire`. -/
@[ext]
structure CircuitBond {r n : ℕ} (C : HDiagCZCircuit r n) where
  /-- The qubit wire carrying this bond. -/
  wire : Fin n
  /-- The earlier gate position incident to this bond. -/
  src : Fin C.length
  /-- The later gate position incident to this bond. -/
  dst : Fin C.length
  /-- Strict chronological order of endpoints. -/
  src_lt_dst : src < dst
  /-- The earlier gate acts on `wire`. -/
  src_acts : (C.get src).actsOn wire
  /-- The later gate acts on `wire`. -/
  dst_acts : (C.get dst).actsOn wire
  /-- No intermediate gate acts on `wire`. -/
  no_between : ∀ k : Fin C.length, src < k → k < dst → ¬ (C.get k).actsOn wire

namespace CircuitBond

/-- Decidable equality on `CircuitBond C`. -/
instance instDecidableEq {r n : ℕ} (C : HDiagCZCircuit r n) : DecidableEq (CircuitBond C) :=
  fun b₁ b₂ ↦ decidable_of_iff (b₁.wire = b₂.wire ∧ b₁.src = b₂.src ∧ b₁.dst = b₂.dst)
    ⟨fun ⟨hw, hs, hd⟩ ↦ CircuitBond.ext hw hs hd, fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-- Canonical injection of `CircuitBond C` into `Fin n × Fin C.length × Fin C.length`. -/
def toTriple {r n : ℕ} {C : HDiagCZCircuit r n} (b : CircuitBond C) :
    Fin n × Fin C.length × Fin C.length :=
  (b.wire, b.src, b.dst)

/-- `toTriple` is injective. -/
theorem toTriple_injective {r n : ℕ} (C : HDiagCZCircuit r n) :
    Function.Injective (@toTriple r n C) :=
  fun _ _ h ↦ CircuitBond.ext (congrArg Prod.fst h)
    (congrArg (Prod.fst ∘ Prod.snd) h) (congrArg (Prod.snd ∘ Prod.snd) h)

/-- Finiteness of `CircuitBond C`. -/
instance instFinite {r n : ℕ} (C : HDiagCZCircuit r n) : Finite (CircuitBond C) :=
  Finite.of_injective _ (toTriple_injective C)

/-- The wire segment index carrying bond `b`: the number of Hadamards on `b.wire` before `b.dst`.
-/
def segmentIndex {r n : ℕ} {C : HDiagCZCircuit r n} (b : CircuitBond C) : ℕ :=
  C.hadamardDepthBefore b.wire b.dst.val

/-- Formula for `CircuitBond.segmentIndex`. -/
theorem segmentIndex_eq {r n : ℕ} {C : HDiagCZCircuit r n} (b : CircuitBond C) :
    b.segmentIndex = C.hadamardDepthBefore b.wire b.dst.val := by
  rfl

end CircuitBond

/-- The tensor-network multigraph `N_C` (Section 2.3): vertices are the gate positions
`Fin C.length` and edges are the internal bonds `CircuitBond C`. -/
def tensorNetworkGraph {r n : ℕ} (C : HDiagCZCircuit r n) :
    Graph (Fin C.length) (CircuitBond C) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := (u = e.src ∧ v = e.dst) ∨ (u = e.dst ∧ v = e.src)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩)
    (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hv, hu⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨e.src, e.dst, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- Every bond belongs to `E(tensorNetworkGraph C)`. -/
@[simp]
theorem mem_edgeSet_tensorNetworkGraph {r n : ℕ} (C : HDiagCZCircuit r n) (b : CircuitBond C) :
    b ∈ E(tensorNetworkGraph C) := by
  trivial

/-- Every gate position belongs to `V(tensorNetworkGraph C)`. -/
@[simp]
theorem mem_vertexSet_tensorNetworkGraph {r n : ℕ} (C : HDiagCZCircuit r n) (i : Fin C.length) :
    i ∈ V(tensorNetworkGraph C) := by
  trivial

/-- Incidence in `tensorNetworkGraph C` is equality with `e.src` or `e.dst`. -/
theorem tensorNetworkGraph_inc_iff {r n : ℕ} {C : HDiagCZCircuit r n}
    {e : CircuitBond C} {v : Fin C.length} :
    (tensorNetworkGraph C).Inc e v ↔ v = e.src ∨ v = e.dst := by
  constructor
  · rintro ⟨w, h⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨e.dst, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨e.src, Or.inr ⟨rfl, rfl⟩⟩

/-- The edge set of `tensorNetworkGraph C` is finite. -/
instance instFiniteTensorNetworkEdges {r n : ℕ} (C : HDiagCZCircuit r n) :
    Finite E(tensorNetworkGraph C) :=
  inferInstanceAs (Finite {b : CircuitBond C // b ∈ E(tensorNetworkGraph C)})

/-- The tensor-network line graph `L(N_C)` (Section 2.3), defined as `Graph.lineGraph` of `N_C`. -/
def tensorLineGraph {r n : ℕ} (C : HDiagCZCircuit r n) :
    SimpleGraph E(tensorNetworkGraph C) :=
  (tensorNetworkGraph C).lineGraph

/-- Adjacency characterization of `tensorLineGraph C`. -/
theorem tensorLineGraph_adj_iff {r n : ℕ} {C : HDiagCZCircuit r n}
    {e f : E(tensorNetworkGraph C)} :
    (tensorLineGraph C).Adj e f ↔
      e ≠ f ∧ ∃ v : Fin C.length,
        (tensorNetworkGraph C).Inc e.1 v ∧ (tensorNetworkGraph C).Inc f.1 v := by
  rw [tensorLineGraph, Graph.lineGraph_adj]

/-- Contraction complexity `cc(N_C) := tw(L(N_C))` (Section 2.3). -/
noncomputable def contractionComplexity {r n : ℕ} (C : HDiagCZCircuit r n) : ℕ :=
  (tensorLineGraph C).treewidth

/-- `contractionComplexity C = (tensorLineGraph C).treewidth`. -/
theorem contractionComplexity_eq {r n : ℕ} (C : HDiagCZCircuit r n) :
    contractionComplexity C = (tensorLineGraph C).treewidth := by
  rfl

/-! ### 4. Path Variables, Boundary Pinning, and the SOP Variable Graph `G_C` (Section 3.1) -/

/-- A segment variable `x_{a, j}` (`0 ≤ j ≤ k_a`) obtained by cutting wire `a` at every Hadamard.
-/
@[ext]
structure SegmentVar {r n : ℕ} (C : HDiagCZCircuit r n) where
  /-- The qubit wire `a`. -/
  wire : Fin n
  /-- The segment index `j ∈ {0, ..., k_a}`. -/
  seg : ℕ
  /-- Upper bound `j ≤ k_a`. -/
  seg_le : seg ≤ C.hadamardDepth wire

namespace SegmentVar

/-- Decidable equality on `SegmentVar C`. -/
instance instDecidableEq {r n : ℕ} (C : HDiagCZCircuit r n) : DecidableEq (SegmentVar C) :=
  fun s₁ s₂ ↦ decidable_of_iff (s₁.wire = s₂.wire ∧ s₁.seg = s₂.seg)
    ⟨fun ⟨hw, hs⟩ ↦ SegmentVar.ext hw hs, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- Canonical injection into `Fin n × Fin (C.length + 1)`. -/
def toPair {r n : ℕ} {C : HDiagCZCircuit r n} (s : SegmentVar C) : Fin n × Fin (C.length + 1) :=
  ⟨s.wire, ⟨s.seg, Nat.lt_succ_of_le (s.seg_le.trans (by
    rw [HDiagCZCircuit.hadamardDepth_eq, HDiagCZCircuit.hadamardDepthBefore_eq_card]
    simpa using (Finset.card_le_univ _ : _ ≤ Fintype.card (Fin C.length))))⟩⟩

/-- `toPair` is injective. -/
theorem toPair_injective {r n : ℕ} (C : HDiagCZCircuit r n) :
    Function.Injective (@toPair r n C) := fun _ _ h ↦
  SegmentVar.ext (congrArg Prod.fst h) (congrArg (fun p ↦ p.2.val) h)

/-- Finiteness of `SegmentVar C`. -/
instance instFinite {r n : ℕ} (C : HDiagCZCircuit r n) : Finite (SegmentVar C) :=
  Finite.of_injective _ (toPair_injective C)

/-- `Fintype` instance on `SegmentVar C`. -/
noncomputable instance instFintype {r n : ℕ} (C : HDiagCZCircuit r n) : Fintype (SegmentVar C) :=
  Fintype.ofFinite _

end SegmentVar

/-- An unpinned (free) segment variable `x_{a, j}` with `1 ≤ j < k_a` (Section 3.1). -/
@[ext]
structure FreeSegmentVar {r n : ℕ} (C : HDiagCZCircuit r n) where
  /-- The qubit wire `a`. -/
  wire : Fin n
  /-- The free segment index `1 ≤ j < k_a`. -/
  seg : ℕ
  /-- Not the input segment (`j ≥ 1`). -/
  one_le_seg : 1 ≤ seg
  /-- Not the output segment (`j < k_a`). -/
  seg_lt : seg < C.hadamardDepth wire

namespace FreeSegmentVar

/-- Decidable equality on `FreeSegmentVar C`. -/
instance instDecidableEq {r n : ℕ} (C : HDiagCZCircuit r n) : DecidableEq (FreeSegmentVar C) :=
  fun s₁ s₂ ↦ decidable_of_iff (s₁.wire = s₂.wire ∧ s₁.seg = s₂.seg)
    ⟨fun ⟨hw, hs⟩ ↦ FreeSegmentVar.ext hw hs, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- Inclusion of a free segment variable into `SegmentVar C`. -/
def toSegmentVar {r n : ℕ} {C : HDiagCZCircuit r n} (v : FreeSegmentVar C) : SegmentVar C :=
  ⟨v.wire, v.seg, Nat.le_of_lt v.seg_lt⟩

@[simp]
theorem toSegmentVar_wire {r n : ℕ} {C : HDiagCZCircuit r n} (v : FreeSegmentVar C) :
    v.toSegmentVar.wire = v.wire := by rfl

@[simp]
theorem toSegmentVar_seg {r n : ℕ} {C : HDiagCZCircuit r n} (v : FreeSegmentVar C) :
    v.toSegmentVar.seg = v.seg := by rfl

/-- `toSegmentVar` is injective. -/
theorem toSegmentVar_injective {r n : ℕ} (C : HDiagCZCircuit r n) :
    Function.Injective (@toSegmentVar r n C) :=
  fun _ _ h ↦ FreeSegmentVar.ext (congrArg SegmentVar.wire h) (congrArg SegmentVar.seg h)

/-- Finiteness of `FreeSegmentVar C`. -/
instance instFinite {r n : ℕ} (C : HDiagCZCircuit r n) : Finite (FreeSegmentVar C) :=
  Finite.of_injective _ (toSegmentVar_injective C)

/-- `Fintype` instance on `FreeSegmentVar C`. -/
noncomputable instance instFintype {r n : ℕ} (C : HDiagCZCircuit r n) :
    Fintype (FreeSegmentVar C) :=
  Fintype.ofFinite _

end FreeSegmentVar

/-- The number of free SOP variables is at most the number of Hadamard gates. -/
theorem card_freeSegmentVar_le_hadamardCount {r n : ℕ} (C : HDiagCZCircuit r n) :
    Fintype.card (FreeSegmentVar C) ≤ C.hadamardCount := by
  classical
  let f : FreeSegmentVar C → Σ a : Fin n, Fin (C.hadamardDepth a) :=
    fun v ↦ ⟨v.wire, ⟨v.seg, v.seg_lt⟩⟩
  have hf : Function.Injective f := fun u v huv ↦ by
    have hw : u.wire = v.wire := congrArg Sigma.fst huv
    have hval : u.seg = v.seg := by
      cases u with
      | mk wu su _ _ =>
        cases v with
        | mk wv sv _ _ =>
          dsimp only at hw
          subst hw
          exact congrArg Fin.val (eq_of_heq (Sigma.mk.inj huv).2)
    exact FreeSegmentVar.ext hw hval
  calc Fintype.card (FreeSegmentVar C)
      ≤ Fintype.card (Σ a : Fin n, Fin (C.hadamardDepth a)) := Fintype.card_le_of_injective f hf
    _ = ∑ a : Fin n, C.hadamardDepth a := by simp
    _ = C.hadamardCount := C.sum_hadamardDepth_eq_hadamardCount

/-- The number of SOP variables satisfies `|V(G_C)| ≤ |C|` (Section 6.1). -/
theorem card_freeSegmentVar_le_length {r n : ℕ} (C : HDiagCZCircuit r n) :
    Fintype.card (FreeSegmentVar C) ≤ C.length :=
  (card_freeSegmentVar_le_hadamardCount C).trans C.hadamardCount_le_length

/-- Boundary compatibility of `(y, z)` with circuit `C` (Section 3.1): on every wire `a` with no
Hadamard (`k_a = 0`), input and output bits must coincide (`y a = z a`). -/
def BoundaryCompatible {r n : ℕ} (C : HDiagCZCircuit r n) (y z : Fin n → Bool) : Prop :=
  ∀ a : Fin n, C.hadamardDepth a = 0 → y a = z a

/-- Characterization of `BoundaryCompatible`. -/
theorem boundaryCompatible_iff {r n : ℕ} {C : HDiagCZCircuit r n} {y z : Fin n → Bool} :
    BoundaryCompatible C y z ↔ ∀ a : Fin n, C.hadamardDepth a = 0 → y a = z a := by
  rfl

/-- Decidability of `BoundaryCompatible`. -/
instance instDecidableBoundaryCompatible {r n : ℕ} (C : HDiagCZCircuit r n)
    (y z : Fin n → Bool) : Decidable (BoundaryCompatible C y z) :=
  decidable_of_iff (∀ a : Fin n, C.hadamardDepth a = 0 → y a = z a) boundaryCompatible_iff.symm

/-- Evaluate a segment variable `s` under boundary pins `(y, z)` and free assignment `x`. -/
def evalSegmentVar {r n : ℕ} {C : HDiagCZCircuit r n}
    (y z : Fin n → Bool) (x : FreeSegmentVar C → Bool) (s : SegmentVar C) : Bool :=
  if h0 : s.seg = 0 then y s.wire
  else if hk : s.seg = C.hadamardDepth s.wire then z s.wire
  else x ⟨s.wire, s.seg, by omega, by have := s.seg_le; omega⟩

/-- `evalSegmentVar` at segment `0` returns the input pin `y s.wire`. -/
theorem evalSegmentVar_of_zero {r n : ℕ} {C : HDiagCZCircuit r n}
    (y z : Fin n → Bool) (x : FreeSegmentVar C → Bool) {s : SegmentVar C} (h0 : s.seg = 0) :
    evalSegmentVar y z x s = y s.wire := by
  unfold evalSegmentVar
  simp [h0]

/-- `evalSegmentVar` at segment `k_a > 0` returns the output pin `z s.wire`. -/
theorem evalSegmentVar_of_depth {r n : ℕ} {C : HDiagCZCircuit r n}
    (y z : Fin n → Bool) (x : FreeSegmentVar C → Bool) {s : SegmentVar C}
    (h0 : s.seg ≠ 0) (hk : s.seg = C.hadamardDepth s.wire) :
    evalSegmentVar y z x s = z s.wire := by
  unfold evalSegmentVar
  simp only [h0, ↓reduceDIte]
  simp only [hk, ↓reduceDIte]

/-- `evalSegmentVar` on a free segment returns `x v`. -/
theorem evalSegmentVar_toSegmentVar {r n : ℕ} {C : HDiagCZCircuit r n}
    (y z : Fin n → Bool) (x : FreeSegmentVar C → Bool) (v : FreeSegmentVar C) :
    evalSegmentVar y z x v.toSegmentVar = x v := by
  unfold evalSegmentVar FreeSegmentVar.toSegmentVar
  have h1 : v.seg ≠ 0 := Nat.ne_of_gt v.one_le_seg
  have h2 : v.seg ≠ C.hadamardDepth v.wire := Nat.ne_of_lt v.seg_lt
  simp [h1, h2]

/-- Evaluate a segment variable if pinned (`some b`), or `none` if free. -/
def pinnedBit {r n : ℕ} {C : HDiagCZCircuit r n} (y z : Fin n → Bool) (s : SegmentVar C) :
    Option Bool :=
  if s.seg = 0 then some (y s.wire)
  else if s.seg = C.hadamardDepth s.wire then some (z s.wire)
  else none

/-- `pinnedBit` on a free segment variable is `none`. -/
theorem pinnedBit_toSegmentVar {r n : ℕ} {C : HDiagCZCircuit r n}
    (y z : Fin n → Bool) (v : FreeSegmentVar C) :
    pinnedBit y z v.toSegmentVar = none := by
  unfold pinnedBit FreeSegmentVar.toSegmentVar
  have h1 : v.seg ≠ 0 := Nat.ne_of_gt v.one_le_seg
  have h2 : v.seg ≠ C.hadamardDepth v.wire := Nat.ne_of_lt v.seg_lt
  simp [h1, h2]

/-- If `pinnedBit y z s = some b`, then `evalSegmentVar y z x s = b`. -/
theorem evalSegmentVar_of_pinnedBit_some {r n : ℕ} {C : HDiagCZCircuit r n}
    {y z : Fin n → Bool} {x : FreeSegmentVar C → Bool} {s : SegmentVar C} {b : Bool}
    (h : pinnedBit y z s = some b) : evalSegmentVar y z x s = b := by
  unfold pinnedBit at h
  unfold evalSegmentVar
  by_cases h0 : s.seg = 0
  · simp only [h0, ↓reduceIte, ↓reduceDIte] at h ⊢
    exact Option.some.inj h
  · simp only [h0, ↓reduceIte, ↓reduceDIte] at h ⊢
    by_cases hk : s.seg = C.hadamardDepth s.wire
    · simp only [hk, ↓reduceIte, ↓reduceDIte] at h ⊢
      exact Option.some.inj h
    · simp only [hk, ↓reduceIte] at h
      cases h

/-- If `pinnedBit y z s = none`, then `s` is a free segment variable and `evalSegmentVar` is `x v`.
-/
theorem evalSegmentVar_of_pinnedBit_none {r n : ℕ} {C : HDiagCZCircuit r n}
    {y z : Fin n → Bool} {x : FreeSegmentVar C → Bool} {s : SegmentVar C}
    (h : pinnedBit y z s = none) :
    ∃ v : FreeSegmentVar C, s = v.toSegmentVar ∧ evalSegmentVar y z x s = x v := by
  unfold pinnedBit at h
  by_cases h0 : s.seg = 0
  · simp only [h0, ↓reduceIte] at h
    cases h
  · simp only [h0, ↓reduceIte] at h
    by_cases hk : s.seg = C.hadamardDepth s.wire
    · simp only [hk, ↓reduceIte] at h
      cases h
    · refine ⟨⟨s.wire, s.seg, by omega, by have := s.seg_le; omega⟩, rfl, ?_⟩
      unfold evalSegmentVar
      simp only [h0, ↓reduceDIte]
      simp only [hk, ↓reduceDIte]

/-- Segment variable on wire `a` immediately before gate position `i`. -/
def segBeforeGate {r n : ℕ} (C : HDiagCZCircuit r n) (a : Fin n) (i : Fin C.length) :
    SegmentVar C :=
  ⟨a, C.hadamardDepthBefore a i.val, C.hadamardDepthBefore_mono a (Nat.le_of_lt i.isLt)⟩

@[simp]
theorem segBeforeGate_wire {r n : ℕ} (C : HDiagCZCircuit r n) (a : Fin n) (i : Fin C.length) :
    (segBeforeGate C a i).wire = a := by rfl

@[simp]
theorem segBeforeGate_seg {r n : ℕ} (C : HDiagCZCircuit r n) (a : Fin n) (i : Fin C.length) :
    (segBeforeGate C a i).seg = C.hadamardDepthBefore a i.val := by rfl

/-- Segment variable on wire `a` immediately after gate position `i`. -/
def segAfterGate {r n : ℕ} (C : HDiagCZCircuit r n) (a : Fin n) (i : Fin C.length) :
    SegmentVar C :=
  ⟨a, C.hadamardDepthBefore a (i.val + 1), C.hadamardDepthBefore_mono a i.isLt⟩

@[simp]
theorem segAfterGate_wire {r n : ℕ} (C : HDiagCZCircuit r n) (a : Fin n) (i : Fin C.length) :
    (segAfterGate C a i).wire = a := by rfl

@[simp]
theorem segAfterGate_seg {r n : ℕ} (C : HDiagCZCircuit r n) (a : Fin n) (i : Fin C.length) :
    (segAfterGate C a i).seg = C.hadamardDepthBefore a (i.val + 1) := by rfl

/-- Predicate: gate `i` contributes a quadratic sign term between free segments `u` and `v`. -/
def gateCrosses {r n : ℕ} (C : HDiagCZCircuit r n) (i : Fin C.length)
    (u v : FreeSegmentVar C) : Prop :=
  match C.get i with
  | .hadamard a =>
    (segBeforeGate C a i = u.toSegmentVar ∧ segAfterGate C a i = v.toSegmentVar) ∨
    (segBeforeGate C a i = v.toSegmentVar ∧ segAfterGate C a i = u.toSegmentVar)
  | .diag _ _ _ _ => False
  | .cz a b _ =>
    (segBeforeGate C a i = u.toSegmentVar ∧ segBeforeGate C b i = v.toSegmentVar) ∨
    (segBeforeGate C a i = v.toSegmentVar ∧ segBeforeGate C b i = u.toSegmentVar)

/-- Characterization of `gateCrosses` at a Hadamard gate. -/
theorem gateCrosses_of_hadamard {r n : ℕ} {C : HDiagCZCircuit r n} {i : Fin C.length}
    {a : Fin n} (hget : C.get i = .hadamard a) (u v : FreeSegmentVar C) :
    gateCrosses C i u v ↔
      (segBeforeGate C a i = u.toSegmentVar ∧ segAfterGate C a i = v.toSegmentVar) ∨
      (segBeforeGate C a i = v.toSegmentVar ∧ segAfterGate C a i = u.toSegmentVar) := by
  rw [gateCrosses, hget]

/-- A diagonal gate contributes no quadratic cross-term. -/
theorem not_gateCrosses_of_diag {r n : ℕ} {C : HDiagCZCircuit r n} {i : Fin C.length}
    {a : Fin n} {α : ℂ} {hα : ‖α‖ = 1} {d : ZMod r}
    (hget : C.get i = .diag a α hα d) (u v : FreeSegmentVar C) :
    ¬ gateCrosses C i u v := by
  rw [gateCrosses, hget]
  exact id

/-- Characterization of `gateCrosses` at a `CZ` gate. -/
theorem gateCrosses_of_cz {r n : ℕ} {C : HDiagCZCircuit r n} {i : Fin C.length}
    {a b : Fin n} {hne : a ≠ b} (hget : C.get i = .cz a b hne) (u v : FreeSegmentVar C) :
    gateCrosses C i u v ↔
      (segBeforeGate C a i = u.toSegmentVar ∧ segBeforeGate C b i = v.toSegmentVar) ∨
      (segBeforeGate C a i = v.toSegmentVar ∧ segBeforeGate C b i = u.toSegmentVar) := by
  rw [gateCrosses, hget]

/-- Decidability of `gateCrosses`. -/
instance instDecidableGateCrosses {r n : ℕ} (C : HDiagCZCircuit r n) (i : Fin C.length)
    (u v : FreeSegmentVar C) : Decidable (gateCrosses C i u v) := by
  cases hget : C.get i with
  | hadamard a => exact decidable_of_iff _ (gateCrosses_of_hadamard hget u v).symm
  | diag _ _ _ _ => exact isFalse (not_gateCrosses_of_diag hget u v)
  | cz a b _ => exact decidable_of_iff _ (gateCrosses_of_cz hget u v).symm

/-- The number of gates in `C` inducing a quadratic sign cross-term between free segments `u, v`.
-/
def crossMultiplicity {r n : ℕ} (C : HDiagCZCircuit r n) (u v : FreeSegmentVar C) : ℕ :=
  (Finset.univ.filter fun i : Fin C.length ↦ gateCrosses C i u v).card

/-- Explicit cardinality formula for `crossMultiplicity`. -/
theorem crossMultiplicity_eq_card {r n : ℕ} (C : HDiagCZCircuit r n) (u v : FreeSegmentVar C) :
    crossMultiplicity C u v =
      (Finset.univ.filter fun i : Fin C.length ↦ gateCrosses C i u v).card := by
  rfl

/-- `gateCrosses` is symmetric in `u` and `v`. -/
theorem gateCrosses_comm {r n : ℕ} (C : HDiagCZCircuit r n) (i : Fin C.length)
    (u v : FreeSegmentVar C) : gateCrosses C i u v ↔ gateCrosses C i v u := by
  unfold gateCrosses
  cases C.get i <;> simp [or_comm]

/-- `crossMultiplicity` is symmetric in `u` and `v`. -/
theorem crossMultiplicity_comm {r n : ℕ} (C : HDiagCZCircuit r n)
    (u v : FreeSegmentVar C) : crossMultiplicity C u v = crossMultiplicity C v u := by
  simp only [crossMultiplicity, gateCrosses_comm]

/-- A single gate never induces a cross-term between a free segment and itself. -/
theorem not_gateCrosses_self {r n : ℕ} (C : HDiagCZCircuit r n) (i : Fin C.length)
    (u : FreeSegmentVar C) : ¬ gateCrosses C i u u := by
  unfold gateCrosses
  cases hget : C.get i with
  | hadamard a =>
    simp only [or_self]
    rintro ⟨h1, h2⟩
    have hstep := C.hadamardDepthBefore_succ a i
    have hH : (C.get i).isHadamardOn a := by rw [hget, HDiagCZGate.isHadamardOn_hadamard]
    simp only [hH, ↓reduceIte] at hstep
    have hs1 : C.hadamardDepthBefore a i.val = u.seg := congrArg SegmentVar.seg h1
    have hs2 : C.hadamardDepthBefore a (i.val + 1) = u.seg := congrArg SegmentVar.seg h2
    omega
  | diag _ _ _ _ => exact id
  | cz a b hne =>
    simp only [or_self]
    rintro ⟨h1, h2⟩
    exact hne ((congrArg SegmentVar.wire h1).trans (congrArg SegmentVar.wire h2).symm)

/-- The SOP variable graph `G_C = (V, E)` of a circuit `C` (Section 3.1). -/
def sopVariableGraph {r n : ℕ} (C : HDiagCZCircuit r n) : SimpleGraph (FreeSegmentVar C) where
  Adj u v := Odd (crossMultiplicity C u v)
  symm := ⟨fun u v h ↦ by rwa [crossMultiplicity_comm]⟩
  loopless := ⟨fun u hu ↦ by
    have h0 : crossMultiplicity C u u = 0 := by
      simp [crossMultiplicity, not_gateCrosses_self]
    rw [h0] at hu
    exact Nat.not_odd_zero hu⟩

/-- Adjacency characterization of `sopVariableGraph C`. -/
theorem sopVariableGraph_adj_iff {r n : ℕ} (C : HDiagCZCircuit r n) (u v : FreeSegmentVar C) :
    (sopVariableGraph C).Adj u v ↔ Odd (crossMultiplicity C u v) := by
  rfl

/-- Decidable adjacency for `sopVariableGraph C`. -/
instance instDecidableRelSopVariableGraph {r n : ℕ} (C : HDiagCZCircuit r n) :
    DecidableRel (sopVariableGraph C).Adj :=
  fun u v ↦ decidable_of_iff (Odd (crossMultiplicity C u v)) (sopVariableGraph_adj_iff C u v).symm

/-- Contribution of gate `i` to the constant term `c ∈ ZMod r` after pinning `(y, z)`. -/
def gateConstTerm {r n : ℕ} (C : HDiagCZCircuit r n) (y z : Fin n → Bool)
    (i : Fin C.length) : ZMod r :=
  match C.get i with
  | .hadamard a =>
    match pinnedBit y z (segBeforeGate C a i), pinnedBit y z (segAfterGate C a i) with
    | some true, some true => ((r / 2 : ℕ) : ZMod r)
    | _, _ => 0
  | .diag a _ _ d =>
    match pinnedBit y z (segBeforeGate C a i) with
    | some true => d
    | _ => 0
  | .cz a b _ =>
    match pinnedBit y z (segBeforeGate C a i), pinnedBit y z (segBeforeGate C b i) with
    | some true, some true => ((r / 2 : ℕ) : ZMod r)
    | _, _ => 0

/-- Formula for `gateConstTerm` at a Hadamard gate. -/
theorem gateConstTerm_of_hadamard {r n : ℕ} (C : HDiagCZCircuit r n) (y z : Fin n → Bool)
    {i : Fin C.length} {a : Fin n} (h : C.get i = .hadamard a) :
    gateConstTerm C y z i =
      match pinnedBit y z (segBeforeGate C a i), pinnedBit y z (segAfterGate C a i) with
      | some true, some true => ((r / 2 : ℕ) : ZMod r)
      | _, _ => 0 := by
  unfold gateConstTerm; rw [h]
  rfl

/-- Formula for `gateConstTerm` at a diagonal gate. -/
theorem gateConstTerm_of_diag {r n : ℕ} (C : HDiagCZCircuit r n) (y z : Fin n → Bool)
    {i : Fin C.length} {a : Fin n} {α : ℂ} {hα : ‖α‖ = 1} {d : ZMod r}
    (h : C.get i = .diag a α hα d) :
    gateConstTerm C y z i =
      match pinnedBit y z (segBeforeGate C a i) with
      | some true => d
      | _ => 0 := by
  unfold gateConstTerm; rw [h]
  rfl

/-- Formula for `gateConstTerm` at a `CZ` gate. -/
theorem gateConstTerm_of_cz {r n : ℕ} (C : HDiagCZCircuit r n) (y z : Fin n → Bool)
    {i : Fin C.length} {a b : Fin n} {hne : a ≠ b} (h : C.get i = .cz a b hne) :
    gateConstTerm C y z i =
      match pinnedBit y z (segBeforeGate C a i), pinnedBit y z (segBeforeGate C b i) with
      | some true, some true => ((r / 2 : ℕ) : ZMod r)
      | _, _ => 0 := by
  unfold gateConstTerm; rw [h]
  rfl

/-- Contribution of gate `i` to the linear coefficient `b_v ∈ ZMod r` after pinning `(y, z)`. -/
def gateLinearCoeff {r n : ℕ} (C : HDiagCZCircuit r n) (y z : Fin n → Bool)
    (i : Fin C.length) (v : FreeSegmentVar C) : ZMod r :=
  match C.get i with
  | .hadamard a =>
    (if segBeforeGate C a i = v.toSegmentVar ∧
        pinnedBit y z (segAfterGate C a i) = some true then ((r / 2 : ℕ) : ZMod r) else 0) +
    (if segAfterGate C a i = v.toSegmentVar ∧
        pinnedBit y z (segBeforeGate C a i) = some true then ((r / 2 : ℕ) : ZMod r) else 0)
  | .diag a _ _ d =>
    if segBeforeGate C a i = v.toSegmentVar then d else 0
  | .cz a b _ =>
    (if segBeforeGate C a i = v.toSegmentVar ∧
        pinnedBit y z (segBeforeGate C b i) = some true then ((r / 2 : ℕ) : ZMod r) else 0) +
    (if segBeforeGate C b i = v.toSegmentVar ∧
        pinnedBit y z (segBeforeGate C a i) = some true then ((r / 2 : ℕ) : ZMod r) else 0)

/-- Formula for `gateLinearCoeff` at a Hadamard gate. -/
theorem gateLinearCoeff_of_hadamard {r n : ℕ} (C : HDiagCZCircuit r n) (y z : Fin n → Bool)
    {i : Fin C.length} {a : Fin n} (h : C.get i = .hadamard a) (v : FreeSegmentVar C) :
    gateLinearCoeff C y z i v =
      (if segBeforeGate C a i = v.toSegmentVar ∧
          pinnedBit y z (segAfterGate C a i) = some true then ((r / 2 : ℕ) : ZMod r) else 0) +
      (if segAfterGate C a i = v.toSegmentVar ∧
          pinnedBit y z (segBeforeGate C a i) = some true then ((r / 2 : ℕ) : ZMod r) else 0) := by
  unfold gateLinearCoeff; rw [h]

/-- Formula for `gateLinearCoeff` at a diagonal gate. -/
theorem gateLinearCoeff_of_diag {r n : ℕ} (C : HDiagCZCircuit r n) (y z : Fin n → Bool)
    {i : Fin C.length} {a : Fin n} {α : ℂ} {hα : ‖α‖ = 1} {d : ZMod r}
    (h : C.get i = .diag a α hα d) (v : FreeSegmentVar C) :
    gateLinearCoeff C y z i v = if segBeforeGate C a i = v.toSegmentVar then d else 0 := by
  unfold gateLinearCoeff; rw [h]

/-- Formula for `gateLinearCoeff` at a `CZ` gate. -/
theorem gateLinearCoeff_of_cz {r n : ℕ} (C : HDiagCZCircuit r n) (y z : Fin n → Bool)
    {i : Fin C.length} {a b : Fin n} {hne : a ≠ b} (h : C.get i = .cz a b hne)
    (v : FreeSegmentVar C) :
    gateLinearCoeff C y z i v =
      (if segBeforeGate C a i = v.toSegmentVar ∧
          pinnedBit y z (segBeforeGate C b i) = some true then ((r / 2 : ℕ) : ZMod r) else 0) +
      (if segBeforeGate C b i = v.toSegmentVar ∧
          pinnedBit y z (segBeforeGate C a i) = some true then ((r / 2 : ℕ) : ZMod r) else 0) := by
  unfold gateLinearCoeff; rw [h]

/-- The pinned quadratic SOP instance `(G_C, r, c, b, R)` associated with `(C, y, z)`
(Section 3.1 and Section 6.2). -/
noncomputable def pinnedSop {r n : ℕ} (hr_pos : 0 < r) (hr_even : Even r)
    (C : HDiagCZCircuit r n) (y z : Fin n → Bool) : QuadraticSop (FreeSegmentVar C) r where
  graph := sopVariableGraph C
  modulus_pos := hr_pos
  modulus_even := hr_even
  constTerm := ∑ i : Fin C.length, gateConstTerm C y z i
  linearCoeff v := ∑ i : Fin C.length, gateLinearCoeff C y z i v
  normFactor := C.normFactor

@[simp]
theorem pinnedSop_graph {r n : ℕ} (hr_pos : 0 < r) (hr_even : Even r)
    (C : HDiagCZCircuit r n) (y z : Fin n → Bool) :
    (pinnedSop hr_pos hr_even C y z).graph = sopVariableGraph C := by rfl

@[simp]
theorem pinnedSop_constTerm {r n : ℕ} (hr_pos : 0 < r) (hr_even : Even r)
    (C : HDiagCZCircuit r n) (y z : Fin n → Bool) :
    (pinnedSop hr_pos hr_even C y z).constTerm = ∑ i : Fin C.length, gateConstTerm C y z i := by
  rfl

@[simp]
theorem pinnedSop_linearCoeff {r n : ℕ} (hr_pos : 0 < r) (hr_even : Even r)
    (C : HDiagCZCircuit r n) (y z : Fin n → Bool) (v : FreeSegmentVar C) :
    (pinnedSop hr_pos hr_even C y z).linearCoeff v =
      ∑ i : Fin C.length, gateLinearCoeff C y z i v := by
  rfl

@[simp]
theorem pinnedSop_normFactor {r n : ℕ} (hr_pos : 0 < r) (hr_even : Even r)
    (C : HDiagCZCircuit r n) (y z : Fin n → Bool) :
    (pinnedSop hr_pos hr_even C y z).normFactor = C.normFactor := by rfl

end Papers.arxiv_2605_29944

end
