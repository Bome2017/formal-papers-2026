module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred Sun, Anton Borissov, "A
   Logarithmic-Depth Quantum Multiplier", arXiv:2604.09847, https://arxiv.org/abs/2604.09847.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09847.Circuits
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Clifford+$T$ Compilation of Layered `{CNOT, Toffoli}` Circuits

This module defines layered Clifford+$T$ quantum circuits over the gate set
`{H, CNOT, T, T†}` inside `Cslib.Quantum.Circuit` and proves the exact `0`-ancilla, `T`-depth-`3`,
`7`-`T`-gate phase-polynomial decomposition of `Cslib.Quantum.Gate.toffoli` (Amy et al. 2013).
Compiling any valid `LayeredCircuit` produces an exact unitary-equivalent `CliffordTCircuit`
whose `T`-depth is `3 * toffoliDepth C` and whose `T`-count is `7 * toffoliCount C`, directly
supporting the Clifford+$T$ claims in the Abstract and Table 1 of Sun and Borissov
(`arXiv:2604.09847`).

## Main definitions

* `Papers.arxiv_2604_09847.CliffordTGate`: elementary gate in `{H, CNOT, T, T†}`.
* `Papers.arxiv_2604_09847.CliffordTCircuit`: layered Clifford+$T$ circuit with `depth`,
  `tDepth`, `tCount`, `gateCount`, and `toCircuit : Cslib.Quantum.Circuit W`.
* `Papers.arxiv_2604_09847.toffoliCliffordT`: `13`-layer, `T`-depth-`3`, `7`-`T`-gate
  Clifford+$T$ circuit implementing a single Toffoli gate without ancillas.
* `Papers.arxiv_2604_09847.compileCliffordT`: compiles any `LayeredCircuit` into a
  `CliffordTCircuit`.

## Main results

* `Papers.arxiv_2604_09847.compileCliffordT_valid`: compilation preserves validity and wire
  disjointness in every parallel layer.
* `Papers.arxiv_2604_09847.compileCliffordT_eval`: `(compileCliffordT C).toCircuit W` acts
  identically to `C.toCircuit W` on every quantum state `ψ : Qubits W`.
* `Papers.arxiv_2604_09847.compileCliffordT_tDepth`,
  `Papers.arxiv_2604_09847.compileCliffordT_tCount`,
  `Papers.arxiv_2604_09847.compileCliffordT_depth`: exact `T`-depth, `T`-count, and depth
  relations.
-/

public section

namespace Papers.arxiv_2604_09847

open Cslib.Quantum Cslib.Quantum.GateCode Real

/-! ### Clifford+$T$ gates, layers, and circuits -/

/-- An elementary Clifford+$T$ gate on wire indices: Hadamard `H`, `CNOT`, `T`, or `T†`. -/
inductive CliffordTGate where
  /-- Hadamard gate `H` on wire `t`. -/
  | hadamard (t : ℕ)
  /-- Controlled-NOT gate from `ctrl` to `targ`. -/
  | cnot (ctrl targ : ℕ)
  /-- Single-qubit `T` (`π / 4` phase) gate on wire `t`. -/
  | tGate (t : ℕ)
  /-- Single-qubit `T†` (`-π / 4` phase) gate on wire `t`. -/
  | tdgGate (t : ℕ)
  deriving DecidableEq, Repr

namespace CliffordTGate

/-- Wire indices touched by a Clifford+$T$ gate. -/
def wires : CliffordTGate → List ℕ
  | hadamard t => [t]
  | cnot c t => [t, c]
  | tGate t => [t]
  | tdgGate t => [t]

/-- Whether a gate is a non-Clifford `T` or `T†` gate. -/
def isT : CliffordTGate → Bool
  | hadamard _ => false
  | cnot _ _ => false
  | tGate _ => true
  | tdgGate _ => true

/-- Single-qubit `T†` gate as the adjoint (inverse) of `Cslib.Quantum.Gate.phaseT`. -/
noncomputable def phaseTdg : Gate 1 := star Gate.phaseT

/-- Compile a Clifford+$T$ gate into a `Cslib.Quantum.PlacedGate W` when well formed. -/
noncomputable def toPlacedGate? (W : ℕ) : CliffordTGate → Option (PlacedGate W)
  | hadamard t =>
    if h : t < W then
      some ⟨1, Gate.hadamard, ⟨![⟨t, h⟩], fun i j _ => Subsingleton.elim i j⟩⟩
    else none
  | cnot c t =>
    if h : c < W ∧ t < W ∧ c ≠ t then
      some ⟨2, Gate.cnot, ⟨![⟨c, h.1⟩, ⟨t, h.2.1⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩
    else none
  | tGate t =>
    if h : t < W then
      some ⟨1, Gate.phaseT, ⟨![⟨t, h⟩], fun i j _ => Subsingleton.elim i j⟩⟩
    else none
  | tdgGate t =>
    if h : t < W then
      some ⟨1, phaseTdg, ⟨![⟨t, h⟩], fun i j _ => Subsingleton.elim i j⟩⟩
    else none

private theorem phaseTdg_apply (y x : Fin 1 → Bool) :
    (phaseTdg : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (-(Complex.I * (π / 4))) else 1) else 0 := by
  have hstar : (phaseTdg : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      star (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := rfl
  rw [hstar, Matrix.star_apply, Gate.phaseT_apply]
  by_cases h : x 0 = y 0
  · simp only [h, ↓reduceIte, eq_comm]
    cases y 0
    · simp
    · simp only [↓reduceIte, RCLike.star_def, ← Complex.exp_conj, map_mul, map_div₀,
        Complex.conj_I, Complex.conj_ofReal, map_ofNat, neg_mul]
  · simp [h, Ne.symm h]

private theorem eval_diag_single_ket {W : ℕ} (U : Gate 1) (f : Bool → ℂ)
    (hU : ∀ y x : Fin 1 → Bool, (U : Matrix _ _ ℂ) y x = if y 0 = x 0 then f (x 0) else 0)
    (t : ℕ) (ht : t < W) (x : Fin W → Bool) :
    (PlacedGate.mk 1 U ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩).eval (ket x) =
      f (x ⟨t, ht⟩) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, WithLp.ofLp_smul, Pi.smul_apply,
    ket_apply, smul_eq_mul]
  have hcond : (∀ j : Fin W, (¬∃ i : Fin 1, (![⟨t, ht⟩] : Fin 1 → Fin W) i = j) → y j = x j) ↔
      ∀ j ≠ ⟨t, ht⟩, y j = x j := by
    refine forall_congr' fun j => ⟨fun h hj => h ?_, fun h hj => h ?_⟩
    · rintro ⟨i, rfl⟩; exact hj (by rw [Subsingleton.elim i 0]; rfl)
    · rintro rfl; exact hj ⟨0, rfl⟩
  by_cases hyx : y = x
  · subst hyx
    have h0 : (⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin W) 0 = ⟨t, ht⟩ := rfl
    simp [hU, h0]
  · simp only [hyx, ↓reduceIte, mul_zero]
    split_ifs with hagree
    · rw [hU]
      have h0 :
          (⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin W) 0 = ⟨t, ht⟩ := rfl
      have hne : y ⟨t, ht⟩ ≠ x ⟨t, ht⟩ := by
        intro heq
        apply hyx
        funext j
        by_cases hj : j = ⟨t, ht⟩
        · exact hj ▸ heq
        · exact hcond.mp hagree j hj
      simp [h0, hne]
    · rfl

private theorem eval_hadamard_ket {W : ℕ} {t : ℕ} (ht : t < W) (x : Fin W → Bool) :
    (PlacedGate.mk 1 Gate.hadamard ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩).eval (ket x) =
      ∑ b : Bool, ((if x ⟨t, ht⟩ && b then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        ket (Function.update x ⟨t, ht⟩ b) := by
  have hcode : GateCode.toPlacedGate? W (true, t, []) =
      some ⟨1, Gate.hadamard, ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩⟩ := by
    simp [GateCode.toPlacedGate?, ht]
  exact GateCode.eval_toPlacedGate_hadamard_ket hcode ht x

private theorem eval_cnot_ket {W : ℕ} {c t : ℕ} (hc : c < W) (ht : t < W) (hne : c ≠ t)
    (x : Fin W → Bool) :
    (PlacedGate.mk 2 Gate.cnot ⟨![⟨c, hc⟩, ⟨t, ht⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩).eval
        (ket x) =
      ket (Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ x ⟨c, hc⟩)) := by
  have hcode : GateCode.toPlacedGate? W (false, t, [c]) =
      some ⟨2, Gate.cnot, ⟨![⟨c, hc⟩, ⟨t, ht⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩ := by
    simp [GateCode.toPlacedGate?, hc, ht, hne]
  have h := GateCode.eval_toPlacedGate_ket hcode ht x
  simpa [List.getD_eq_getElem?_getD, hc] using h

private theorem placedGate_mul_entry {W : ℕ} (g₁ g₂ : PlacedGate W)
    (hdisj : ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂) (y x : Fin W → Bool) :
    ((g₁.matrix * g₂.matrix : Matrix.unitaryGroup (Fin W → Bool) ℂ) : Matrix _ _ ℂ) y x =
      if (∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j) then
        (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires) *
        (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires)
      else 0 := by
  simp only [Submonoid.coe_mul, Matrix.mul_apply, PlacedGate.matrix_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, ← ite_and]
  let z₁ : Fin W → Bool := fun j => if ∃ i, g₂.wires i = j then y j else x j
  rw [Finset.sum_eq_single z₁]
  · have hz1_2 : ∀ j, (¬∃ i, g₂.wires i = j) → z₁ j = x j := fun j hj => by simp [z₁, hj]
    have hz1_1 : (∀ j, (¬∃ i, g₁.wires i = j) → y j = z₁ j) ↔
        (∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j) := by
      constructor
      · intro h j hj1 hj2; simpa [z₁, hj2] using h j hj1
      · intro h j hj1
        by_cases hj2 : ∃ i, g₂.wires i = j
        · simp [z₁, hj2]
        · simp [z₁, hj2, h j hj1 hj2]
    have hcomp1 : z₁ ∘ g₁.wires = x ∘ g₁.wires := by
      funext i
      have hnot : ¬∃ i₂, g₂.wires i₂ = g₁.wires i := fun ⟨i₂, hi⟩ => hdisj i i₂ hi.symm
      simp [z₁, hnot]
    have hcomp2 : z₁ ∘ g₂.wires = y ∘ g₂.wires := by
      funext i
      simp [z₁]
    rw [hcomp1, hcomp2]
    refine if_congr ⟨fun h => hz1_1.mp h.2, fun h => ⟨hz1_2, hz1_1.mpr h⟩⟩ rfl rfl
  · intro z _ hne
    refine ite_eq_right fun ⟨h2, h1⟩ => hne (funext fun j => ?_)
    by_cases hj2 : ∃ i, g₂.wires i = j
    · obtain ⟨i₂, rfl⟩ := hj2
      have hnot1 : ¬∃ i₁, g₁.wires i₁ = g₂.wires i₂ := fun ⟨i₁, hi⟩ => hdisj i₁ i₂ hi
      have := (h1 (g₂.wires i₂) hnot1).symm
      simpa [z₁] using this
    · simpa [z₁, hj2] using h2 j hj2
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem placedGate_comm_of_disjoint {W : ℕ} (g₁ g₂ : PlacedGate W)
    (hdisj : ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  apply Subtype.ext
  ext y x
  rw [placedGate_mul_entry g₁ g₂ hdisj y x,
    placedGate_mul_entry g₂ g₁ (fun i₂ i₁ h => hdisj i₁ i₂ h.symm) y x]
  exact if_congr ⟨fun h j h2 h1 => h j h1 h2, fun h j h1 h2 => h j h2 h1⟩ (mul_comm _ _) rfl

private theorem toPlacedGate?_wires_mem {W : ℕ} {g : CliffordTGate} {pg : PlacedGate W}
    (h : g.toPlacedGate? W = some pg) (i : Fin pg.arity) : (pg.wires i : ℕ) ∈ g.wires := by
  cases g with
  | hadamard t =>
    simp only [toPlacedGate?] at h
    split_ifs at h with ht
    simp only [Option.some.injEq] at h
    subst h
    rw [Subsingleton.elim i 0]
    change t ∈ [t]
    simp
  | cnot c t =>
    simp only [toPlacedGate?] at h
    split_ifs at h with ht
    simp only [Option.some.injEq] at h
    subst h
    fin_cases i
    · change c ∈ [t, c]; simp
    · change t ∈ [t, c]; simp
  | tGate t =>
    simp only [toPlacedGate?] at h
    split_ifs at h with ht
    simp only [Option.some.injEq] at h
    subst h
    rw [Subsingleton.elim i 0]
    change t ∈ [t]
    simp
  | tdgGate t =>
    simp only [toPlacedGate?] at h
    split_ifs at h with ht
    simp only [Option.some.injEq] at h
    subst h
    rw [Subsingleton.elim i 0]
    change t ∈ [t]
    simp

end CliffordTGate

/-- A parallel layer of Clifford+$T$ gates. -/
abbrev CliffordTLayer := List CliffordTGate

namespace CliffordTLayer

/-- All wires touched by a Clifford+$T$ layer. -/
def wires (L : CliffordTLayer) : List ℕ := L.flatMap CliffordTGate.wires

/-- Whether a layer contains at least one `T` or `T†` gate. -/
def hasT (L : CliffordTLayer) : Bool := L.any CliffordTGate.isT

/-- Number of `T` and `T†` gates in the layer. -/
def tCount (L : CliffordTLayer) : ℕ := (L.filter CliffordTGate.isT).length

/-- A Clifford+$T$ layer is valid on `W` qubits when all touched wires are distinct and `< W`. -/
def Valid (W : ℕ) (L : CliffordTLayer) : Prop :=
  (wires L).Nodup ∧ ∀ w ∈ wires L, w < W

end CliffordTLayer

/-- A layered Clifford+$T$ circuit over `{H, CNOT, T, T†}`. -/
abbrev CliffordTCircuit := List CliffordTLayer

namespace CliffordTCircuit

/-- Total circuit depth (number of parallel Clifford+$T$ layers). -/
def depth (C : CliffordTCircuit) : ℕ := C.length

/-- Non-Clifford `T`-depth (number of parallel layers containing a `T` or `T†` gate). -/
def tDepth (C : CliffordTCircuit) : ℕ := (C.filter CliffordTLayer.hasT).length

/-- Total number of `T` and `T†` gates. -/
def tCount (C : CliffordTCircuit) : ℕ := (C.map CliffordTLayer.tCount).sum

/-- Total number of elementary Clifford+$T$ gates. -/
def gateCount (C : CliffordTCircuit) : ℕ := (C.map List.length).sum

/-- Validity of a layered Clifford+$T$ circuit on `W` qubits. -/
def Valid (W : ℕ) (C : CliffordTCircuit) : Prop :=
  ∀ L ∈ C, CliffordTLayer.Valid W L

/-- Compile a layered Clifford+$T$ circuit directly into `Cslib.Quantum.Circuit W`. -/
noncomputable def toCircuit (W : ℕ) (C : CliffordTCircuit) : Circuit W :=
  (C.flatten).filterMap (CliffordTGate.toPlacedGate? W)

@[simp] theorem depth_nil : depth [] = 0 := by rfl
@[simp] theorem depth_append (C₁ C₂ : CliffordTCircuit) :
    depth (C₁ ++ C₂) = depth C₁ + depth C₂ := List.length_append

@[simp] theorem tDepth_nil : tDepth [] = 0 := by rfl
@[simp] theorem tDepth_append (C₁ C₂ : CliffordTCircuit) :
    tDepth (C₁ ++ C₂) = tDepth C₁ + tDepth C₂ := by
  simp [tDepth, List.filter_append]

@[simp] theorem tCount_nil : tCount [] = 0 := by rfl
@[simp] theorem tCount_append (C₁ C₂ : CliffordTCircuit) :
    tCount (C₁ ++ C₂) = tCount C₁ + tCount C₂ := by
  simp [tCount]

@[simp] theorem gateCount_nil : gateCount [] = 0 := by rfl
@[simp] theorem gateCount_append (C₁ C₂ : CliffordTCircuit) :
    gateCount (C₁ ++ C₂) = gateCount C₁ + gateCount C₂ := by
  simp [gateCount]

theorem toCircuit_append (W : ℕ) (C₁ C₂ : CliffordTCircuit) :
    toCircuit W (C₁ ++ C₂) = toCircuit W C₁ ++ toCircuit W C₂ := by
  simp [toCircuit, List.flatten_append, List.filterMap_append]

theorem Valid.append {W : ℕ} {C₁ C₂ : CliffordTCircuit} (h₁ : Valid W C₁) (h₂ : Valid W C₂) :
    Valid W (C₁ ++ C₂) := by
  intro L hL
  rcases List.mem_append.mp hL with hL | hL
  · exact h₁ L hL
  · exact h₂ L hL

end CliffordTCircuit

/-! ### Exact `0`-ancilla, `T`-depth-`3` Clifford+$T$ decomposition of Toffoli -/

/-- The `13`-layer, `T`-depth-`3`, `7`-`T`-gate, `0`-ancilla Clifford+$T$ implementation of a
Toffoli gate on `(c₁, c₂, t)` via the exact phase-polynomial identity
`4 a b c = a + b + c - (a ⊕ b) - (b ⊕ c) + (a ⊕ b ⊕ c) - (a ⊕ c)`. -/
def toffoliCliffordT (c₁ c₂ t : ℕ) : CliffordTCircuit :=
  [ [CliffordTGate.hadamard t],
    [CliffordTGate.tGate c₁, CliffordTGate.tGate c₂, CliffordTGate.tGate t],
    [CliffordTGate.cnot c₂ c₁],
    [CliffordTGate.cnot t c₂],
    [CliffordTGate.cnot c₁ t],
    [CliffordTGate.tdgGate c₁, CliffordTGate.tdgGate c₂, CliffordTGate.tGate t],
    [CliffordTGate.cnot c₁ t],
    [CliffordTGate.cnot c₂ c₁],
    [CliffordTGate.tdgGate c₁],
    [CliffordTGate.cnot c₂ c₁],
    [CliffordTGate.cnot t c₂],
    [CliffordTGate.cnot c₂ c₁],
    [CliffordTGate.hadamard t] ]

private def cczCliffordT (c₁ c₂ t : ℕ) : CliffordTCircuit :=
  [ [CliffordTGate.tGate c₁, CliffordTGate.tGate c₂, CliffordTGate.tGate t],
    [CliffordTGate.cnot c₂ c₁],
    [CliffordTGate.cnot t c₂],
    [CliffordTGate.cnot c₁ t],
    [CliffordTGate.tdgGate c₁, CliffordTGate.tdgGate c₂, CliffordTGate.tGate t],
    [CliffordTGate.cnot c₁ t],
    [CliffordTGate.cnot c₂ c₁],
    [CliffordTGate.tdgGate c₁],
    [CliffordTGate.cnot c₂ c₁],
    [CliffordTGate.cnot t c₂],
    [CliffordTGate.cnot c₂ c₁] ]

private theorem eval_cczCliffordT_ket {W c₁ c₂ t : ℕ}
    (hc₁ : c₁ < W) (hc₂ : c₂ < W) (ht : t < W)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (x : Fin W → Bool) :
    (CliffordTCircuit.toCircuit W (cczCliffordT c₁ c₂ t)).eval (ket x) =
      (if x ⟨c₁, hc₁⟩ && x ⟨c₂, hc₂⟩ && x ⟨t, ht⟩ then (-1 : ℂ) else 1) • ket x := by
  have hf12 : (⟨c₁, hc₁⟩ : Fin W) ≠ ⟨c₂, hc₂⟩ := fun h => h12 (congrArg Fin.val h)
  have hf1t : (⟨c₁, hc₁⟩ : Fin W) ≠ ⟨t, ht⟩ := fun h => h1t (congrArg Fin.val h)
  have hf2t : (⟨c₂, hc₂⟩ : Fin W) ≠ ⟨t, ht⟩ := fun h => h2t (congrArg Fin.val h)
  let θ : ℂ := Complex.I * (π / 4)
  have hT (q : ℕ) (hq : q < W) (y : Fin W → Bool) :
      (CliffordTCircuit.toCircuit W [[CliffordTGate.tGate q]]).eval (ket y) =
        (if y ⟨q, hq⟩ then Complex.exp θ else 1) • ket y := by
    simp only [CliffordTCircuit.toCircuit, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.filterMap_cons, List.filterMap_nil, CliffordTGate.toPlacedGate?, hq, ↓reduceDIte,
      Circuit.eval_cons, Circuit.eval_nil]
    exact CliffordTGate.eval_diag_single_ket Gate.phaseT
      (fun b => if b then Complex.exp θ else 1) Gate.phaseT_apply q hq y
  have hTd (q : ℕ) (hq : q < W) (y : Fin W → Bool) :
      (CliffordTCircuit.toCircuit W [[CliffordTGate.tdgGate q]]).eval (ket y) =
        (if y ⟨q, hq⟩ then Complex.exp (-θ) else 1) • ket y := by
    simp only [CliffordTCircuit.toCircuit, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.filterMap_cons, List.filterMap_nil, CliffordTGate.toPlacedGate?, hq, ↓reduceDIte,
      Circuit.eval_cons, Circuit.eval_nil]
    exact CliffordTGate.eval_diag_single_ket CliffordTGate.phaseTdg
      (fun b => if b then Complex.exp (-θ) else 1) CliffordTGate.phaseTdg_apply q hq y
  have hCN {c d : ℕ} (hc : c < W) (hd : d < W) (hne : c ≠ d) (y : Fin W → Bool) :
      (CliffordTCircuit.toCircuit W [[CliffordTGate.cnot c d]]).eval (ket y) =
        ket (Function.update y ⟨d, hd⟩ (y ⟨d, hd⟩ ^^ y ⟨c, hc⟩)) := by
    simp only [CliffordTCircuit.toCircuit, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.filterMap_cons, List.filterMap_nil]
    rw [CliffordTGate.toPlacedGate?, dite_eq_left_of_eq_true (eq_true ⟨hc, hd, hne⟩)]
    simp only [Circuit.eval_cons, Circuit.eval_nil]
    exact CliffordTGate.eval_cnot_ket hc hd hne y
  let upd3 (a b c : Bool) : Fin W → Bool :=
    Function.update (Function.update (Function.update x ⟨c₁, hc₁⟩ a) ⟨c₂, hc₂⟩ b) ⟨t, ht⟩ c
  have hupd_eq : upd3 (x ⟨c₁, hc₁⟩) (x ⟨c₂, hc₂⟩) (x ⟨t, ht⟩) = x := by
    funext j
    by_cases hj : j = ⟨t, ht⟩
    · subst hj; simp [upd3]
    · by_cases hj2 : j = ⟨c₂, hc₂⟩
      · subst hj2; simp [upd3, hj]
      · by_cases hj1 : j = ⟨c₁, hc₁⟩
        · subst hj1; simp [upd3, hj, hj2]
        · simp [upd3, hj, hj2]
  have hread1 (a b c : Bool) : upd3 a b c ⟨c₁, hc₁⟩ = a := by
    simp [upd3, hf1t, hf12]
  have hread2 (a b c : Bool) : upd3 a b c ⟨c₂, hc₂⟩ = b := by
    simp [upd3, hf2t]
  have hread3 (a b c : Bool) : upd3 a b c ⟨t, ht⟩ = c := by
    simp [upd3]
  have hcn21 (a b c : Bool) :
      (CliffordTCircuit.toCircuit W [[CliffordTGate.cnot c₂ c₁]]).eval (ket (upd3 a b c)) =
        ket (upd3 (a ^^ b) b c) := by
    rw [hCN hc₂ hc₁ h12.symm, hread1, hread2]
    congr 1; funext j
    by_cases h1 : j = ⟨c₁, hc₁⟩
    · subst h1; simp [hread1]
    · by_cases h3 : j = ⟨t, ht⟩
      · subst h3; simp [Function.update_of_ne h1, hread3]
      · by_cases h2 : j = ⟨c₂, hc₂⟩
        · subst h2; simp [Function.update_of_ne h1, hread2]
        · simp [upd3, h1, h2, h3]
  have hcn32 (a b c : Bool) :
      (CliffordTCircuit.toCircuit W [[CliffordTGate.cnot t c₂]]).eval (ket (upd3 a b c)) =
        ket (upd3 a (b ^^ c) c) := by
    rw [hCN ht hc₂ h2t.symm, hread2, hread3]
    congr 1; funext j
    by_cases h2 : j = ⟨c₂, hc₂⟩
    · subst h2; simp [hread2]
    · by_cases h3 : j = ⟨t, ht⟩
      · subst h3; simp [Function.update_of_ne h2, hread3]
      · by_cases h1 : j = ⟨c₁, hc₁⟩
        · subst h1; simp [Function.update_of_ne h2, hread1]
        · simp [upd3, h1, h2, h3]
  have hcn13 (a b c : Bool) :
      (CliffordTCircuit.toCircuit W [[CliffordTGate.cnot c₁ t]]).eval (ket (upd3 a b c)) =
        ket (upd3 a b (c ^^ a)) := by
    rw [hCN hc₁ ht h1t, hread1, hread3]
    congr 1; funext j
    by_cases h3 : j = ⟨t, ht⟩
    · subst h3; simp [hread3]
    · by_cases h2 : j = ⟨c₂, hc₂⟩
      · subst h2; simp [Function.update_of_ne h3, hread2]
      · by_cases h1 : j = ⟨c₁, hc₁⟩
        · subst h1; simp [Function.update_of_ne h3, hread1]
        · simp [upd3, h1, h2, h3]
  have hstep_cons (g₁ g₂ : CliffordTGate) (gs : List CliffordTGate) (ψ : Qubits W) :
      (CliffordTCircuit.toCircuit W [g₁ :: g₂ :: gs]).eval ψ =
        (CliffordTCircuit.toCircuit W [g₂ :: gs]).eval
          ((CliffordTCircuit.toCircuit W [[g₁]]).eval ψ) := by
    have h : ([g₁ :: g₂ :: gs] : CliffordTCircuit).flatten =
        ([[g₁]] : CliffordTCircuit).flatten ++ ([g₂ :: gs] : CliffordTCircuit).flatten := rfl
    simp only [CliffordTCircuit.toCircuit, h, List.filterMap_append, Circuit.eval_append]
  have hflat : (CliffordTCircuit.toCircuit W (cczCliffordT c₁ c₂ t)) =
      CliffordTCircuit.toCircuit W
        [[ CliffordTGate.tGate c₁, CliffordTGate.tGate c₂, CliffordTGate.tGate t,
           CliffordTGate.cnot c₂ c₁, CliffordTGate.cnot t c₂, CliffordTGate.cnot c₁ t,
           CliffordTGate.tdgGate c₁, CliffordTGate.tdgGate c₂, CliffordTGate.tGate t,
           CliffordTGate.cnot c₁ t, CliffordTGate.cnot c₂ c₁,
           CliffordTGate.tdgGate c₁,
           CliffordTGate.cnot c₂ c₁, CliffordTGate.cnot t c₂, CliffordTGate.cnot c₂ c₁ ]] := rfl
  have hmain (a b c : Bool) :
      (CliffordTCircuit.toCircuit W (cczCliffordT c₁ c₂ t)).eval (ket (upd3 a b c)) =
        (if a && b && c then (-1 : ℂ) else 1) • ket (upd3 a b c) := by
    rw [hflat]
    repeat rw [hstep_cons]
    simp only [hT _ hc₁, hT _ hc₂, hT _ ht, hTd _ hc₁, hTd _ hc₂,
      hcn21, hcn32, hcn13, hread1, hread2, hread3, map_smul, smul_smul]
    cases a <;> cases b <;> cases c <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false, Bool.and_false,
        Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, ← Complex.exp_add]
    · congr 1; rw [← Complex.exp_zero]; congr 1; ring
    · congr 1; rw [← Complex.exp_zero]; congr 1; ring
    · congr 1; rw [← Complex.exp_zero]; congr 1; ring
    · congr 1; rw [← Complex.exp_zero]; congr 1; ring
    · congr 1; rw [← Complex.exp_zero]; congr 1; ring
    · congr 1; rw [← Complex.exp_zero]; congr 1; ring
    · congr 1; rw [← Complex.exp_pi_mul_I]; congr 1; simp only [θ]; ring
  simpa only [hupd_eq] using hmain (x ⟨c₁, hc₁⟩) (x ⟨c₂, hc₂⟩) (x ⟨t, ht⟩)

/-- **Exact `T`-depth-`3` Clifford+$T$ Toffoli theorem**: `toffoliCliffordT c₁ c₂ t` acts on every
computational basis state `|x⟩` identically to `RevGate.toffoli c₁ c₂ t`. -/
theorem eval_toffoliCliffordT_ket {W c₁ c₂ t : ℕ}
    (hc₁ : c₁ < W) (hc₂ : c₂ < W) (ht : t < W)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (x : Fin W → Bool) :
    (CliffordTCircuit.toCircuit W (toffoliCliffordT c₁ c₂ t)).eval (ket x) =
      ket ((RevGate.toffoli c₁ c₂ t).step x) := by
  have hf1t : (⟨c₁, hc₁⟩ : Fin W) ≠ ⟨t, ht⟩ := fun h => h1t (congrArg Fin.val h)
  have hf2t : (⟨c₂, hc₂⟩ : Fin W) ≠ ⟨t, ht⟩ := fun h => h2t (congrArg Fin.val h)
  have hsplit : toffoliCliffordT c₁ c₂ t =
      [[CliffordTGate.hadamard t]] ++ cczCliffordT c₁ c₂ t ++ [[CliffordTGate.hadamard t]] := rfl
  rw [hsplit, CliffordTCircuit.toCircuit_append, CliffordTCircuit.toCircuit_append,
    Circuit.eval_append, Circuit.eval_append]
  have hH_circ (ψ : Qubits W) :
      (CliffordTCircuit.toCircuit W [[CliffordTGate.hadamard t]]).eval ψ =
        (PlacedGate.mk 1 Gate.hadamard
          ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩).eval ψ := by
    simp [CliffordTCircuit.toCircuit, CliffordTGate.toPlacedGate?, ht]
  rw [hH_circ, hH_circ, CliffordTGate.eval_hadamard_ket ht x, map_sum, map_sum]
  simp only [map_smul, eval_cczCliffordT_ket hc₁ hc₂ ht h12 h1t h2t,
    CliffordTGate.eval_hadamard_ket ht, Function.update_self, Function.update_of_ne hf1t,
    Function.update_of_ne hf2t, smul_smul, Function.update_idem]
  have hsqrt_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 2⁻¹ := by
    rw [← Complex.ofReal_inv, sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hstep : (RevGate.toffoli c₁ c₂ t).step x =
      Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ (x ⟨c₁, hc₁⟩ && x ⟨c₂, hc₂⟩)) := by
    apply funext_readBit
    intro w
    rw [RevGate.readBit_step_toffoli ht]
    by_cases hw : w = t
    · subst hw
      rw [ite_eq_left rfl, readBit_of_lt _ ht, readBit_of_lt _ ht, readBit_of_lt _ hc₁,
        readBit_of_lt _ hc₂, Function.update_self]
    · by_cases hlt : w < W
      · rw [ite_eq_right hw, readBit_of_lt _ hlt, readBit_of_lt _ hlt]
        have hne : (⟨w, hlt⟩ : Fin W) ≠ ⟨t, ht⟩ := fun h => hw (congrArg Fin.val h)
        rw [Function.update_of_ne hne]
      · rw [ite_eq_right hw, readBit_of_le _ (not_lt.mp hlt), readBit_of_le _ (not_lt.mp hlt)]
  rw [hstep]
  have hne01 : Function.update x ⟨t, ht⟩ false ≠ Function.update x ⟨t, ht⟩ true := fun h => by
    have := congrFun h ⟨t, ht⟩; simp at this
  ext y
  simp only [Fintype.sum_bool, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    ket_apply, smul_eq_mul, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    one_mul, mul_one]
  by_cases hy0 : y = Function.update x ⟨t, ht⟩ false
  · subst hy0
    cases x ⟨c₁, hc₁⟩ <;> cases x ⟨c₂, hc₂⟩ <;> cases x ⟨t, ht⟩ <;> simp [hne01]
    all_goals ring_nf; rw [hsqrt_sq]; norm_num
  · by_cases hy1 : y = Function.update x ⟨t, ht⟩ true
    · subst hy1
      cases x ⟨c₁, hc₁⟩ <;> cases x ⟨c₂, hc₂⟩ <;> cases x ⟨t, ht⟩ <;> simp [hne01.symm]
      all_goals ring_nf; rw [hsqrt_sq]; norm_num
    · cases x ⟨c₁, hc₁⟩ <;> cases x ⟨c₂, hc₂⟩ <;> cases x ⟨t, ht⟩ <;> simp [hy0, hy1]

/-! ### Layer-by-layer compilation of any `LayeredCircuit` into Clifford+$T$ -/

/-- Layer `k` (`0 ≤ k < 13`) of the Clifford+$T$ compilation of a single reversible gate.
A `CNOT` gate runs in layer `0` (empty in layers `1..12`), while a `Toffoli` gate runs its
`13`-layer `T`-depth-`3` decomposition. -/
def compileGateLayer (g : RevGate) (k : ℕ) : CliffordTLayer :=
  match g with
  | RevGate.cnot c t => if k = 0 then [CliffordTGate.cnot c t] else []
  | RevGate.toffoli c₁ c₂ t => (toffoliCliffordT c₁ c₂ t).getD k []

/-- Compile a single reversible layer into Clifford+$T$ layers: `1` layer (`0` `T`-depth) when
the layer contains only `CNOT`s, and `13` layers (`3` `T`-depth) when it contains any Toffoli. -/
def compileLayerCliffordT (L : RevLayer) : CliffordTCircuit :=
  if RevLayer.hasToffoli L then
    (List.range 13).map fun k => L.flatMap fun g => compileGateLayer g k
  else
    [L.flatMap fun g => compileGateLayer g 0]

/-- Compile a layered `{CNOT, Toffoli}` circuit into an exact unitary-equivalent layered
Clifford+$T$ circuit over `{H, CNOT, T, T†}`. -/
def compileCliffordT (C : LayeredCircuit) : CliffordTCircuit :=
  C.flatMap compileLayerCliffordT

private theorem compileGateLayer_wires_subset (g : RevGate) (k : ℕ) :
    ∀ w ∈ CliffordTLayer.wires (compileGateLayer g k), w ∈ g.wires := by
  cases g with
  | cnot c t =>
    cases k with
    | zero =>
      intro w hw
      simpa [compileGateLayer, CliffordTLayer.wires, CliffordTGate.wires] using hw
    | succ k => intro w hw; simp [compileGateLayer, CliffordTLayer.wires] at hw
  | toffoli c₁ c₂ t =>
    intro w hw
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [compileGateLayer, toffoliCliffordT, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        CliffordTLayer.wires, List.flatMap_cons, List.flatMap_nil, CliffordTGate.wires,
        List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      simp only [RevGate.wires_toffoli, List.mem_cons, List.not_mem_nil, or_false]
      rcases hw with rfl | rfl | rfl <;> tauto
    | k + 13 =>
      simp [compileGateLayer, toffoliCliffordT, List.getD_eq_getElem?_getD,
        CliffordTLayer.wires] at hw

private theorem compileGateLayer_nodup {g : RevGate} (hnd : g.wires.Nodup) (k : ℕ) :
    (CliffordTLayer.wires (compileGateLayer g k)).Nodup := by
  cases g with
  | cnot c t =>
    cases k with
    | zero =>
      simpa [compileGateLayer, CliffordTLayer.wires, CliffordTGate.wires] using hnd
    | succ k => simp [compileGateLayer, CliffordTLayer.wires]
  | toffoli c₁ c₂ t =>
    simp only [RevGate.wires_toffoli, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true, not_false_eq_true] at hnd
    obtain ⟨⟨ht1, ht2⟩, h12⟩ := hnd
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp [compileGateLayer, toffoliCliffordT, List.getD_eq_getElem?_getD,
        CliffordTLayer.wires, CliffordTGate.wires, ht1, h12, Ne.symm ht1, Ne.symm ht2]
    | k + 13 =>
      simp [compileGateLayer, toffoliCliffordT, List.getD_eq_getElem?_getD,
        CliffordTLayer.wires]

private theorem compileLayer_k_valid {W : ℕ} {L : RevLayer} (hL : RevLayer.Valid W L) (k : ℕ) :
    CliffordTLayer.Valid W (L.flatMap fun g => compileGateLayer g k) := by
  refine ⟨?_, ?_⟩
  · induction L with
    | nil => simp [CliffordTLayer.wires]
    | cons g gs ih =>
      obtain ⟨hgW, hgs, hdisj⟩ := hL.of_cons
      rw [List.flatMap_cons, CliffordTLayer.wires, List.flatMap_append, List.nodup_append]
      refine ⟨compileGateLayer_nodup (RevGate.wellFormed_iff.mp hgW).1 k, ih hgs,
        fun a ha b hb hab => ?_⟩
      subst hab
      have ha' : a ∈ g.wires := compileGateLayer_wires_subset g k a ha
      rw [List.mem_flatMap] at hb
      obtain ⟨cg, hcg, hwa⟩ := hb
      rw [List.mem_flatMap] at hcg
      obtain ⟨g', hg', hcg'⟩ := hcg
      have hb' : a ∈ RevLayer.wires gs :=
        RevLayer.mem_wires_iff.mpr ⟨g', hg', compileGateLayer_wires_subset g' k a
          (List.mem_flatMap.mpr ⟨cg, hcg', hwa⟩)⟩
      exact hdisj a ha' a hb' rfl
  · intro w hw
    rw [CliffordTLayer.wires, List.mem_flatMap] at hw
    obtain ⟨cg, hcg, hwc⟩ := hw
    rw [List.mem_flatMap] at hcg
    obtain ⟨g, hg, hcg'⟩ := hcg
    exact hL.wires_lt (RevLayer.mem_wires_iff.mpr ⟨g, hg,
      compileGateLayer_wires_subset g k w (List.mem_flatMap.mpr ⟨cg, hcg', hwc⟩)⟩)

/-- **Clifford+$T$ compilation preserves validity and layerwise wire disjointness.** -/
theorem compileCliffordT_valid {W : ℕ} {C : LayeredCircuit} (h : LayeredCircuit.Valid W C) :
    CliffordTCircuit.Valid W (compileCliffordT C) := by
  intro L hL
  rw [compileCliffordT, List.mem_flatMap] at hL
  obtain ⟨RL, hRL, hmem⟩ := hL
  have hRLv := h.mem hRL
  simp only [compileLayerCliffordT] at hmem
  split_ifs at hmem
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hmem
    exact compileLayer_k_valid hRLv k
  · obtain rfl := List.mem_singleton.mp hmem
    exact compileLayer_k_valid hRLv 0

private theorem compileGateLayer_hasT_tof (c₁ c₂ t k : ℕ) :
    CliffordTLayer.hasT (compileGateLayer (RevGate.toffoli c₁ c₂ t) k) =
      (decide (k = 1) || decide (k = 5) || decide (k = 8)) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
    rfl
  | k + 13 =>
    simp [compileGateLayer, toffoliCliffordT, List.getD_eq_getElem?_getD, CliffordTLayer.hasT]

private theorem compileGateLayer_hasT_cnot (c t k : ℕ) :
    CliffordTLayer.hasT (compileGateLayer (RevGate.cnot c t) k) = false := by
  cases k <;> rfl

private theorem compileLayerCliffordT_tDepth (L : RevLayer) :
    CliffordTCircuit.tDepth (compileLayerCliffordT L) = if RevLayer.hasToffoli L then 3 else 0 := by
  have hhasT (k : ℕ) :
      CliffordTLayer.hasT (L.flatMap fun g => compileGateLayer g k) =
        (RevLayer.hasToffoli L && (decide (k = 1) || decide (k = 5) || decide (k = 8))) := by
    induction L with
    | nil => simp [CliffordTLayer.hasT]
    | cons g gs ih =>
      simp only [List.flatMap_cons, CliffordTLayer.hasT, List.any_append,
        RevLayer.hasToffoli_cons] at ih ⊢
      rw [ih]
      cases g with
      | cnot c t =>
        have hc : (compileGateLayer (RevGate.cnot c t) k).any CliffordTGate.isT = false :=
          compileGateLayer_hasT_cnot c t k
        simp [hc]
      | toffoli c₁ c₂ t =>
        have ht : (compileGateLayer (RevGate.toffoli c₁ c₂ t) k).any CliffordTGate.isT =
            (decide (k = 1) || decide (k = 5) || decide (k = 8)) :=
          compileGateLayer_hasT_tof c₁ c₂ t k
        simp [ht]
  unfold compileLayerCliffordT
  split_ifs with h
  · rw [CliffordTCircuit.tDepth, List.filter_map, List.length_map]
    have hfn : (CliffordTLayer.hasT ∘ fun k => L.flatMap fun g => compileGateLayer g k) =
        fun k => decide (k = 1) || decide (k = 5) || decide (k = 8) := by
      funext k
      simp only [Function.comp_apply, hhasT, h, Bool.true_and]
    rw [hfn]
    decide
  · simp only [CliffordTCircuit.tDepth, List.filter_cons, List.filter_nil, hhasT, h,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_nil]

/-- **Exact `T`-depth**: compiling `C` multiplies Toffoli depth by exactly `3`. -/
theorem compileCliffordT_tDepth (C : LayeredCircuit) :
    CliffordTCircuit.tDepth (compileCliffordT C) = 3 * LayeredCircuit.toffoliDepth C := by
  induction C with
  | nil => simp [compileCliffordT]
  | cons L Cs ih =>
    simp only [compileCliffordT, List.flatMap_cons, CliffordTCircuit.tDepth_append,
      compileLayerCliffordT_tDepth, LayeredCircuit.toffoliDepth_cons] at ih ⊢
    rw [ih]
    split_ifs <;> omega

private theorem hasToffoli_eq_false_imp {L : RevLayer} (h : RevLayer.hasToffoli L = false)
    {g : RevGate} (hg : g ∈ L) : g.isToffoli = false := by
  induction L with
  | nil => simp at hg
  | cons g₀ gs ih =>
    simp only [RevLayer.hasToffoli_cons, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact h.1
    · exact ih h.2 hg'

private theorem compileLayerCliffordT_tCount (L : RevLayer) :
    CliffordTCircuit.tCount (compileLayerCliffordT L) = 7 * RevLayer.toffoliCount L := by
  have hsum_k (g : RevGate) :
      ((List.range 13).map fun k => CliffordTLayer.tCount (compileGateLayer g k)).sum =
        if g.isToffoli then 7 else 0 := by
    cases g <;>
      simp [compileGateLayer, toffoliCliffordT, CliffordTLayer.tCount, CliffordTGate.isT,
        List.range_succ, List.filter_cons, List.filter_nil]
  have hflat (k : ℕ) :
      CliffordTLayer.tCount (L.flatMap fun g => compileGateLayer g k) =
        (L.map fun g => CliffordTLayer.tCount (compileGateLayer g k)).sum := by
    induction L with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.flatMap_cons, CliffordTLayer.tCount, List.filter_append, List.length_append,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
  unfold compileLayerCliffordT
  split_ifs with h
  · simp only [CliffordTCircuit.tCount, List.map_map, Function.comp_def, hflat]
    clear h hflat
    induction L with
    | nil => simp
    | cons g gs ih =>
      have hsplit : ((List.range 13).map fun k =>
          CliffordTLayer.tCount (compileGateLayer g k) +
            (gs.map fun g' => CliffordTLayer.tCount (compileGateLayer g' k)).sum).sum =
          ((List.range 13).map fun k => CliffordTLayer.tCount (compileGateLayer g k)).sum +
          ((List.range 13).map fun k =>
            (gs.map fun g' => CliffordTLayer.tCount (compileGateLayer g' k)).sum).sum := by
        clear ih
        generalize List.range 13 = ks
        induction ks with
        | nil => simp
        | cons k ks ihk => simp [ihk]; omega
      simp only [List.map_cons, List.sum_cons, hsplit, hsum_k, RevLayer.toffoliCount_cons]
      rw [ih]
      split_ifs <;> omega
  · have hzero : ∀ g ∈ L, g.isToffoli = false :=
      fun g hg => hasToffoli_eq_false_imp (Bool.eq_false_iff.mpr h) hg
    have ht0 : RevLayer.toffoliCount L = 0 := by
      clear h hflat
      induction L with
      | nil => simp
      | cons g gs ih =>
        rw [RevLayer.toffoliCount_cons, hzero g (List.mem_cons_self ..),
          ih (fun g' hg' => hzero g' (List.mem_cons_of_mem _ hg'))]
        rfl
    have hc0 : CliffordTLayer.tCount (L.flatMap fun g => compileGateLayer g 0) = 0 := by
      rw [hflat]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      cases g with
      | cnot c t => rfl
      | toffoli c₁ c₂ t =>
        have hfalse := hzero _ hg
        simp at hfalse
    simp [CliffordTCircuit.tCount, hc0, ht0]

/-- **Exact `T`-count**: compiling `C` multiplies Toffoli count by exactly `7`. -/
theorem compileCliffordT_tCount (C : LayeredCircuit) :
    CliffordTCircuit.tCount (compileCliffordT C) = 7 * LayeredCircuit.toffoliCount C := by
  induction C with
  | nil => simp [compileCliffordT]
  | cons L Cs ih =>
    simp only [compileCliffordT, List.flatMap_cons, CliffordTCircuit.tCount_append,
      compileLayerCliffordT_tCount, LayeredCircuit.toffoliCount_cons] at ih ⊢
    rw [ih]
    ring

/-- **Exact depth**: compiling `C` gives Clifford+$T$ depth
`12 * toffoliDepth C + depth C ≤ 13 * depth C`. -/
theorem compileCliffordT_depth (C : LayeredCircuit) :
    CliffordTCircuit.depth (compileCliffordT C) =
      12 * LayeredCircuit.toffoliDepth C + LayeredCircuit.depth C := by
  induction C with
  | nil => simp [compileCliffordT]
  | cons L Cs ih =>
    simp only [compileCliffordT, List.flatMap_cons, CliffordTCircuit.depth_append,
      LayeredCircuit.toffoliDepth_cons, LayeredCircuit.depth_cons] at ih ⊢
    have hL : CliffordTCircuit.depth (compileLayerCliffordT L) =
        if RevLayer.hasToffoli L then 13 else 1 := by
      unfold compileLayerCliffordT
      split_ifs <;> simp [CliffordTCircuit.depth]
    rw [hL, ih]
    split_ifs <;> omega

private theorem compileLayerCliffordT_gateCount (L : RevLayer) :
    CliffordTCircuit.gateCount (compileLayerCliffordT L) =
      16 * RevLayer.toffoliCount L + L.length := by
  have hsum_k (g : RevGate) :
      ((List.range 13).map fun k => (compileGateLayer g k).length).sum =
        if g.isToffoli then 17 else 1 := by
    cases g <;> simp [compileGateLayer, toffoliCliffordT, List.range_succ]
  have hflat (k : ℕ) :
      (L.flatMap fun g => compileGateLayer g k).length =
        (L.map fun g => (compileGateLayer g k).length).sum := by
    induction L with
    | nil => rfl
    | cons g gs ih => simp [ih]
  unfold compileLayerCliffordT
  split_ifs with h
  · simp only [CliffordTCircuit.gateCount, List.map_map, Function.comp_def, hflat]
    clear h hflat
    induction L with
    | nil => simp
    | cons g gs ih =>
      have hsplit : ((List.range 13).map fun k =>
          (compileGateLayer g k).length +
            (gs.map fun g' => (compileGateLayer g' k).length).sum).sum =
          ((List.range 13).map fun k => (compileGateLayer g k).length).sum +
          ((List.range 13).map fun k =>
            (gs.map fun g' => (compileGateLayer g' k).length).sum).sum := by
        clear ih
        generalize List.range 13 = ks
        induction ks with
        | nil => simp
        | cons k ks ihk => simp [ihk]; omega
      simp only [List.map_cons, List.sum_cons, hsplit, hsum_k, RevLayer.toffoliCount_cons,
        List.length_cons]
      rw [ih]
      split_ifs <;> omega
  · have hzero : ∀ g ∈ L, g.isToffoli = false :=
      fun g hg => hasToffoli_eq_false_imp (Bool.eq_false_iff.mpr h) hg
    have ht0 : RevLayer.toffoliCount L = 0 := by
      clear h hflat
      induction L with
      | nil => simp
      | cons g gs ih =>
        rw [RevLayer.toffoliCount_cons, hzero g (List.mem_cons_self ..),
          ih (fun g' hg' => hzero g' (List.mem_cons_of_mem _ hg'))]
        rfl
    have hlen : (L.flatMap fun g => compileGateLayer g 0).length = L.length := by
      rw [hflat]
      clear h hflat ht0
      induction L with
      | nil => simp
      | cons g gs ih =>
        have hg := hzero g (List.mem_cons_self ..)
        have hgs : ∀ g' ∈ gs, g'.isToffoli = false :=
          fun g' hg' => hzero g' (List.mem_cons_of_mem _ hg')
        cases g with
        | cnot c t =>
          have h1 : (compileGateLayer (RevGate.cnot c t) 0).length = 1 := rfl
          simp only [List.map_cons, List.sum_cons, List.length_cons, h1]
          have := ih hgs
          omega
        | toffoli c₁ c₂ t => simp at hg
    simp [CliffordTCircuit.gateCount, hlen, ht0]

/-- **Exact gate count**: compiling `C` uses `16 * toffoliCount C + gateCount C` Clifford+$T$
gates. -/
theorem compileCliffordT_gateCount (C : LayeredCircuit) :
    CliffordTCircuit.gateCount (compileCliffordT C) =
      16 * LayeredCircuit.toffoliCount C + LayeredCircuit.gateCount C := by
  induction C with
  | nil => simp [compileCliffordT]
  | cons L Cs ih =>
    simp only [compileCliffordT, List.flatMap_cons, CliffordTCircuit.gateCount_append,
      compileLayerCliffordT_gateCount, LayeredCircuit.toffoliCount_cons,
      LayeredCircuit.gateCount_cons] at ih ⊢
    rw [ih]
    ring

/-! ### Exact unitary equivalence of `compileCliffordT` -/

private theorem circuit_matrix_comm_of_disjoint {W : ℕ} (c₁ c₂ : List CliffordTGate)
    (hdisj : ∀ g₁ ∈ c₁, ∀ g₂ ∈ c₂, ∀ w ∈ g₁.wires, w ∉ g₂.wires) :
    Circuit.matrix (c₁.filterMap (CliffordTGate.toPlacedGate? W)) *
      Circuit.matrix (c₂.filterMap (CliffordTGate.toPlacedGate? W)) =
    Circuit.matrix (c₂.filterMap (CliffordTGate.toPlacedGate? W)) *
      Circuit.matrix (c₁.filterMap (CliffordTGate.toPlacedGate? W)) := by
  have hsingle (p : PlacedGate W) (cs : Circuit W)
      (hc : ∀ q ∈ cs, p.matrix * q.matrix = q.matrix * p.matrix) :
      p.matrix * Circuit.matrix cs = Circuit.matrix cs * p.matrix := by
    induction cs with
    | nil => simp
    | cons q cs ih =>
      simp only [Circuit.matrix_cons]
      rw [← mul_assoc, ih (fun q' hq' => hc q' (List.mem_cons_of_mem _ hq')), mul_assoc,
        hc q (List.mem_cons_self ..), ← mul_assoc]
  have hpg : ∀ p ∈ c₁.filterMap (CliffordTGate.toPlacedGate? W),
      ∀ q ∈ c₂.filterMap (CliffordTGate.toPlacedGate? W),
      p.matrix * q.matrix = q.matrix * p.matrix := by
    intro p hp q hq
    obtain ⟨g₁, hg₁, hp'⟩ := List.mem_filterMap.mp hp
    obtain ⟨g₂, hg₂, hq'⟩ := List.mem_filterMap.mp hq
    refine CliffordTGate.placedGate_comm_of_disjoint p q fun i₁ i₂ heq => ?_
    have h1 := CliffordTGate.toPlacedGate?_wires_mem hp' i₁
    have h2 := CliffordTGate.toPlacedGate?_wires_mem hq' i₂
    rw [← heq] at h2
    exact hdisj g₁ hg₁ g₂ hg₂ _ h1 h2
  generalize c₁.filterMap (CliffordTGate.toPlacedGate? W) = C₁ at hpg ⊢
  generalize c₂.filterMap (CliffordTGate.toPlacedGate? W) = C₂ at hpg ⊢
  induction C₁ with
  | nil => simp
  | cons p ps ih =>
    simp only [Circuit.matrix_cons]
    rw [mul_assoc, hsingle p C₂ (hpg p (List.mem_cons_self ..)), ← mul_assoc,
      ih (fun p' hp' => hpg p' (List.mem_cons_of_mem _ hp')), mul_assoc]

private theorem compileGate_eval_ket {W : ℕ} {g : RevGate} (hg : g.WellFormed W)
    (ks : List ℕ) (hks : ks = List.range 13 ∨ (ks = [0] ∧ g.isToffoli = false))
    (x : Fin W → Bool) :
    (CliffordTCircuit.toCircuit W (ks.map (compileGateLayer g))).eval (ket x) =
      ket (g.step x) := by
  cases g with
  | cnot c t =>
    have hg' := RevGate.wellFormed_iff.mp hg
    simp only [RevGate.wires_cnot, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, and_true, forall_eq_or_imp,
      forall_eq] at hg'
    obtain ⟨⟨htc, _⟩, htW, hcW⟩ := hg'
    have hct : c ≠ t := Ne.symm htc
    have hflat : (ks.map (compileGateLayer (RevGate.cnot c t))).flatten =
        [CliffordTGate.cnot c t] := by
      rcases hks with rfl | ⟨rfl, _⟩ <;> rfl
    rw [CliffordTCircuit.toCircuit, hflat]
    simp only [List.filterMap_cons, List.filterMap_nil]
    rw [CliffordTGate.toPlacedGate?, dite_eq_left_of_eq_true (eq_true ⟨hcW, htW, hct⟩)]
    simp only [Circuit.eval_cons, Circuit.eval_nil]
    rw [CliffordTGate.eval_cnot_ket hcW htW hct x]
    congr 1
    apply funext_readBit
    intro w
    rw [RevGate.readBit_step_cnot htW]
    by_cases hw : w = t
    · subst hw
      rw [ite_eq_left rfl, readBit_of_lt _ htW, readBit_of_lt _ htW, readBit_of_lt _ hcW,
        Function.update_self]
    · by_cases hlt : w < W
      · rw [readBit_of_lt _ hlt, readBit_of_lt _ hlt]
        have hne : (⟨w, hlt⟩ : Fin W) ≠ ⟨t, htW⟩ := fun h => hw (congrArg Fin.val h)
        simp [hw, hne]
      · simp [hw, readBit_of_le _ (not_lt.mp hlt)]
  | toffoli c₁ c₂ t =>
    rcases hks with rfl | ⟨_, hfalse⟩
    · have hg' := RevGate.wellFormed_iff.mp hg
      simp only [RevGate.wires_toffoli, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true,
        forall_eq_or_imp, forall_eq] at hg'
      obtain ⟨⟨⟨ht1, ht2⟩, h12⟩, htW, hc1W, hc2W⟩ := hg'
      have heq : (List.range 13).map (compileGateLayer (RevGate.toffoli c₁ c₂ t)) =
          toffoliCliffordT c₁ c₂ t := rfl
      rw [heq]
      exact eval_toffoliCliffordT_ket hc1W hc2W htW h12 (Ne.symm ht1) (Ne.symm ht2) x
    · simp at hfalse

private theorem compileLayer_eval_ket {W : ℕ} {L : RevLayer} (hL : RevLayer.Valid W L)
    (x : Fin W → Bool) :
    (CliffordTCircuit.toCircuit W (compileLayerCliffordT L)).eval (ket x) =
      ket (LayeredCircuit.exec [L] x) := by
  have hks_eval (ks : List ℕ)
      (hks : ks = List.range 13 ∨ (ks = [0] ∧ RevLayer.hasToffoli L = false)) :
      (CliffordTCircuit.toCircuit W (ks.map fun k => L.flatMap fun g => compileGateLayer g k)).eval
        (ket x) = ket (LayeredCircuit.exec [L] x) := by
    induction L generalizing x with
    | nil =>
      simp [CliffordTCircuit.toCircuit]
    | cons g gs ih =>
      obtain ⟨hgW, hgsV, hdisj⟩ := hL.of_cons
      have hks_g : ks = List.range 13 ∨ (ks = [0] ∧ g.isToffoli = false) := by
        rcases hks with rfl | ⟨rfl, h⟩
        · exact Or.inl rfl
        · right
          simp only [RevLayer.hasToffoli_cons, Bool.or_eq_false_iff] at h
          exact ⟨rfl, h.1⟩
      have hks_gs : ks = List.range 13 ∨ (ks = [0] ∧ RevLayer.hasToffoli gs = false) := by
        rcases hks with rfl | ⟨rfl, h⟩
        · exact Or.inl rfl
        · right
          simp only [RevLayer.hasToffoli_cons, Bool.or_eq_false_iff] at h
          exact ⟨rfl, h.2⟩
      have hmat :
          Circuit.matrix (CliffordTCircuit.toCircuit W
            (ks.map fun k => (g :: gs).flatMap fun g' => compileGateLayer g' k)) =
          Circuit.matrix (CliffordTCircuit.toCircuit W
            (ks.map fun k => gs.flatMap fun g' => compileGateLayer g' k)) *
          Circuit.matrix (CliffordTCircuit.toCircuit W (ks.map (compileGateLayer g))) := by
        have hdisj_k (k₁ k₂ : ℕ) :
            ∀ cg₁ ∈ compileGateLayer g k₁,
            ∀ cg₂ ∈ gs.flatMap (fun g' => compileGateLayer g' k₂),
            ∀ w ∈ cg₁.wires, w ∉ cg₂.wires := by
          intro cg₁ h₁ cg₂ h₂ w hw₁ hw₂
          rw [List.mem_flatMap] at h₂
          obtain ⟨g', hg', hcg₂⟩ := h₂
          have hw_g : w ∈ g.wires :=
            compileGateLayer_wires_subset g k₁ w (List.mem_flatMap.mpr ⟨cg₁, h₁, hw₁⟩)
          have hw_gs : w ∈ RevLayer.wires gs :=
            RevLayer.mem_wires_iff.mpr ⟨g', hg',
              compileGateLayer_wires_subset g' k₂ w (List.mem_flatMap.mpr ⟨cg₂, hcg₂, hw₂⟩)⟩
          exact hdisj w hw_g w hw_gs rfl
        clear ih hks hks_g hks_gs
        induction ks with
        | nil => simp [CliffordTCircuit.toCircuit]
        | cons k ks ihk =>
          simp only [CliffordTCircuit.toCircuit, List.map_cons, List.flatten_cons,
            List.flatMap_cons, List.filterMap_append, Circuit.matrix_append] at ihk ⊢
          rw [ihk]
          let M1 := Circuit.matrix ((ks.map fun k' =>
            gs.flatMap fun g' => compileGateLayer g' k').flatten.filterMap
              (CliffordTGate.toPlacedGate? W))
          let M2 := Circuit.matrix ((ks.map (compileGateLayer g)).flatten.filterMap
            (CliffordTGate.toPlacedGate? W))
          let M3 := Circuit.matrix ((gs.flatMap fun g' => compileGateLayer g' k).filterMap
            (CliffordTGate.toPlacedGate? W))
          let M4 := Circuit.matrix ((compileGateLayer g k).filterMap
            (CliffordTGate.toPlacedGate? W))
          have hcomm2 : M2 * M3 = M3 * M2 := by
            refine circuit_matrix_comm_of_disjoint _ _ fun cg₁ h₁ cg₂ h₂ w hw₁ hw₂ => ?_
            rw [List.mem_flatten] at h₁
            obtain ⟨L', hL', hcg₁⟩ := h₁
            obtain ⟨k', _, rfl⟩ := List.mem_map.mp hL'
            exact hdisj_k k' k cg₁ hcg₁ cg₂ h₂ w hw₁ hw₂
          change (M1 * M2) * (M3 * M4) = (M1 * M3) * (M2 * M4)
          calc (M1 * M2) * (M3 * M4)
              = M1 * (M2 * M3) * M4 := by simp only [mul_assoc]
            _ = M1 * (M3 * M2) * M4 := by rw [hcomm2]
            _ = (M1 * M3) * (M2 * M4) := by simp only [mul_assoc]
      calc (CliffordTCircuit.toCircuit W
              (ks.map fun k => (g :: gs).flatMap fun g' => compileGateLayer g' k)).eval (ket x)
          = unitaryEquiv (Circuit.matrix (CliffordTCircuit.toCircuit W
              (ks.map fun k => gs.flatMap fun g' => compileGateLayer g' k)) *
              Circuit.matrix (CliffordTCircuit.toCircuit W (ks.map (compileGateLayer g))))
              (ket x) := by
            simp only [Circuit.eval, hmat]
        _ = (CliffordTCircuit.toCircuit W
              (ks.map fun k => gs.flatMap fun g' => compileGateLayer g' k)).eval
              ((CliffordTCircuit.toCircuit W (ks.map (compileGateLayer g))).eval (ket x)) := by
            rw [unitaryEquiv_mul]; rfl
        _ = (CliffordTCircuit.toCircuit W
              (ks.map fun k => gs.flatMap fun g' => compileGateLayer g' k)).eval
              (ket (g.step x)) := by
            rw [compileGate_eval_ket hgW ks hks_g x]
        _ = ket (LayeredCircuit.exec [gs] (g.step x)) := ih hgsV (g.step x) hks_gs
        _ = ket (LayeredCircuit.exec [g :: gs] x) :=
            congrArg ket (LayeredCircuit.exec_singleton_cons g gs x).symm
  unfold compileLayerCliffordT
  split_ifs with h
  · exact hks_eval (List.range 13) (Or.inl rfl)
  · exact hks_eval [0] (Or.inr ⟨rfl, Bool.eq_false_iff.mpr h⟩)

/-- **Exact basis-state equivalence**: `(compileCliffordT C).toCircuit W` acts identically to
`C.toCircuit W` on every computational basis state `|x⟩`. -/
theorem compileCliffordT_eval_ket {W : ℕ} {C : LayeredCircuit} (h : LayeredCircuit.Valid W C)
    (x : Fin W → Bool) :
    (CliffordTCircuit.toCircuit W (compileCliffordT C)).eval (ket x) =
      (LayeredCircuit.toCircuit W C).eval (ket x) := by
  rw [h.eval_ket]
  induction C generalizing x with
  | nil => simp [compileCliffordT, CliffordTCircuit.toCircuit]
  | cons L Cs ih =>
    have hL : RevLayer.Valid W L := h.mem (List.mem_cons_self ..)
    have hCs : LayeredCircuit.Valid W Cs :=
      LayeredCircuit.valid_iff.mpr fun L' hL' => h.mem (List.mem_cons_of_mem _ hL')
    rw [compileCliffordT, List.flatMap_cons, CliffordTCircuit.toCircuit_append,
      Circuit.eval_append, compileLayer_eval_ket hL x, LayeredCircuit.exec_cons L Cs x]
    exact ih hCs (LayeredCircuit.exec [L] x)

/-- **Full unitary equivalence on arbitrary quantum states**: `(compileCliffordT C).toCircuit W`
and `C.toCircuit W` agree on every state `ψ : Qubits W` (including arbitrary superpositions). -/
theorem compileCliffordT_eval {W : ℕ} {C : LayeredCircuit} (h : LayeredCircuit.Valid W C)
    (ψ : Qubits W) :
    (CliffordTCircuit.toCircuit W (compileCliffordT C)).eval ψ =
      (LayeredCircuit.toCircuit W C).eval ψ := by
  rw [← sum_smul_ket ψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, map_smul, compileCliffordT_eval_ket h x]

end Papers.arxiv_2604_09847
