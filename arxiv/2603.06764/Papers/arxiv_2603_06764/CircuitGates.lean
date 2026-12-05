module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov, Aleks Kissinger, "Efficient
   Classical Simulation of Low-Rank-Width Quantum Circuits Using ZX-Calculus", arXiv:2603.06764,
   https://arxiv.org/abs/2603.06764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Papers.arxiv_2603_06764.ZXCalculus

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Clifford + Arbitrary `Z`-Phase Quantum Circuit Model Bridged to `Cslib.Quantum.Circuit`

Defines the arbitrary `Z`-phase rotation gate `R_Z(θ)` (`gateRZ`), the Clifford + arbitrary
`Z`-phase gate set (`CircuitGate`) mapped directly to `Cslib.Quantum.Circuit`, its non-Clifford
count (`nonCliffordCount`), and its exact unitary- and `t`-count-preserving expansion into the
elementary `{H, CZ, R_Z(θ)}` gate set (`ElemGate`) used by `CircuitCompilation` for Algorithm 1
and Corollaries `naive-sim-corollary` and `t-count-corollary` (`main.tex:211-222, 329-345`) of
Fedor Kuyanov and Aleks Kissinger, *Efficient Classical Simulation of Low-Rank-Width Quantum
Circuits Using ZX-Calculus* (`arXiv:2603.06764`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2603_06764.gateRZ`: arbitrary single-qubit `Z`-phase rotation gate
  `R_Z(θ) = diag(1, e^{i θ})` as a `Cslib.Quantum.Gate 1`.
* `Papers.arxiv_2603_06764.CircuitGate`, `Papers.arxiv_2603_06764.toCslibCircuit`,
  `Papers.arxiv_2603_06764.nonCliffordCount`: Clifford + arbitrary `Z`-phase circuits bridged to
  `Cslib.Quantum.Circuit`.
* `Papers.arxiv_2603_06764.ElemGate`, `Papers.arxiv_2603_06764.expandToElem`: elementary
  `{H, CZ, R_Z(θ)}` expansion.

## Main results

* `Papers.arxiv_2603_06764.toCslibCircuitElem_expandToElem_matrix`: exact unitary equivalence of
  the `{H, CZ, R_Z(θ)}` expansion.
* `Papers.arxiv_2603_06764.elemNonCliffordCount_expandToElem`: exact preservation of
  non-Clifford gate count under expansion.
-/

public section

namespace Papers.arxiv_2603_06764

open Cslib.Quantum GraphLikeZX Matrix

/-! ### Bit-string conversions and arbitrary `Z`-phase gate `R_Z(θ)` -/

/-- Convert a Boolean bit string `Fin n → Bool` to `Fin n → ZMod 2`. -/
def boolVecToZMod2 {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod 2 :=
  fun i => boolToZMod2 (x i)

theorem boolToZMod2_injective : Function.Injective boolToZMod2 := by
  intro a b h
  cases a <;> cases b <;> simp at h ⊢

theorem boolVecToZMod2_injective {n : ℕ} : Function.Injective (@boolVecToZMod2 n) := by
  intro x y h
  ext i
  exact boolToZMod2_injective (congrFun h i)

theorem phaseFactor_boolToZMod2 (θ : ℝ) (b : Bool) :
    phaseFactor θ (boolToZMod2 b) = if b then Complex.exp (Complex.I * (θ : ℂ)) else 1 := by
  cases b <;> simp

theorem bitSign_boolToZMod2_mul (a b : Bool) :
    bitSign (boolToZMod2 a * boolToZMod2 b) = if a && b then -1 else 1 := by
  cases a <;> cases b <;> simp

/-- Arbitrary single-qubit `Z`-phase gate `R_Z(θ) = diag(1, e^{i θ})` as a
`Cslib.Quantum.Gate 1`. -/
noncomputable def gateRZ (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * (θ : ℂ)) else 1) else 0, by
    have hnorm : Complex.exp (Complex.I * (θ : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (θ : ℂ) + (starRingEnd ℂ) (Complex.I * (θ : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [h0, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (if z 0 then Complex.exp (Complex.I * (θ : ℂ)) else 1) else 0) *
          star (if x 0 = z 0 then
            (if z 0 then Complex.exp (Complex.I * (θ : ℂ)) else 1) else 0)) =
        ∑ b : Bool,
          (if y 0 = b then (if b then Complex.exp (Complex.I * (θ : ℂ)) else 1) else 0) *
            star (if x 0 = b then
              (if b then Complex.exp (Complex.I * (θ : ℂ)) else 1) else 0) :=
      Fintype.sum_equiv eqv1 _ _ fun _ => rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0 <;> simp [hnorm]⟩

theorem gateRZ_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRZ θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * (θ : ℂ)) else 1) else 0 := by
  exact rfl

theorem gateRZ_pi_eq_pauliZ : gateRZ Real.pi = Gate.pauliZ := by
  apply Subtype.ext
  ext y x
  rw [gateRZ_apply, Gate.pauliZ_apply]
  by_cases h : y 0 = x 0
  · simp only [h, ↓reduceIte]
    cases x 0
    · simp
    · simp [mul_comm Complex.I]
  · simp [h]

theorem gateRZ_pi_div_four_eq_phaseT : gateRZ (Real.pi / 4) = Gate.phaseT := by
  apply Subtype.ext
  ext y x
  rw [gateRZ_apply, Gate.phaseT_apply]
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat]

/-- Single-qubit wire embedding `Fin 1 ↪ Fin n`. -/
def wire1 {n : ℕ} (q : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩

theorem wire1_apply {n : ℕ} (q : Fin n) (i : Fin 1) : wire1 q i = q := by
  exact rfl

/-- Two-qubit wire embedding `Fin 2 ↪ Fin n` for distinct qubits `q₁ ≠ q₂`. -/
def wire2 {n : ℕ} {q₁ q₂ : Fin n} (hne : q₁ ≠ q₂) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then q₁ else q₂, fun a b h => by
    fin_cases a <;> fin_cases b <;> simp_all⟩

theorem wire2_zero {n : ℕ} {q₁ q₂ : Fin n} (hne : q₁ ≠ q₂) : wire2 hne 0 = q₁ := by
  exact rfl

theorem wire2_one {n : ℕ} {q₁ q₂ : Fin n} (hne : q₁ ≠ q₂) : wire2 hne 1 = q₂ := by
  exact rfl

/-! ### Clifford + arbitrary `Z`-phase circuit model bridged to `Cslib.Quantum.Circuit` -/

/-- Gates of a Clifford + arbitrary `Z`-phase quantum circuit on `n` qubits (including all standard
Clifford gates `H`, `CZ`, `CNOT`, `X`, `Z`, `S`, the non-Clifford `T` gate, and arbitrary
`Z`-phase rotations `R_Z(θ)`). -/
inductive CircuitGate (n : ℕ) where
  | hadamard (q : Fin n)
  | cz (q₁ q₂ : Fin n) (hne : q₁ ≠ q₂)
  | cnot (ctrl tgt : Fin n) (hne : ctrl ≠ tgt)
  | pauliX (q : Fin n)
  | pauliZ (q : Fin n)
  | phaseS (q : Fin n)
  | phaseT (q : Fin n)
  | rz (q : Fin n) (θ : ℝ)

/-- Convert a `CircuitGate n` directly to a `Cslib.Quantum.PlacedGate n`. -/
noncomputable def CircuitGate.toCslibGate {n : ℕ} : CircuitGate n → PlacedGate n
  | .hadamard q => ⟨1, Gate.hadamard, wire1 q⟩
  | .cz _ _ hne => ⟨2, Gate.controlled Gate.pauliZ, wire2 hne⟩
  | .cnot _ _ hne => ⟨2, Gate.cnot, wire2 hne⟩
  | .pauliX q => ⟨1, Gate.not, wire1 q⟩
  | .pauliZ q => ⟨1, Gate.pauliZ, wire1 q⟩
  | .phaseS q => ⟨1, gateRZ (Real.pi / 2), wire1 q⟩
  | .phaseT q => ⟨1, Gate.phaseT, wire1 q⟩
  | .rz q θ => ⟨1, gateRZ θ, wire1 q⟩

/-- Convert a list of `CircuitGate n` into a `Cslib.Quantum.Circuit n`. -/
noncomputable def toCslibCircuit {n : ℕ} (C : List (CircuitGate n)) : Circuit n :=
  C.map CircuitGate.toCslibGate

/-- Predicate identifying Clifford gates (`H`, `CZ`, `CNOT`, `X`, `Z`, `S`, and `R_Z(k · π/2)`). -/
def CircuitGate.IsClifford {n : ℕ} : CircuitGate n → Prop
  | .hadamard _ => True
  | .cz _ _ _ => True
  | .cnot _ _ _ => True
  | .pauliX _ => True
  | .pauliZ _ => True
  | .phaseS _ => True
  | .phaseT _ => False
  | .rz _ θ => IsCliffordPhase θ

/-- Number of non-Clifford phase gates (`t`-count, Corollary `t-count-corollary`) in `C`. -/
noncomputable def nonCliffordCount {n : ℕ} (C : List (CircuitGate n)) : ℕ :=
  let _ := Classical.decPred (fun g : CircuitGate n => ¬ g.IsClifford)
  (C.filter fun g => decide (¬ g.IsClifford)).length

/-- Elementary `{H, CZ, R_Z(θ)}` gate set into which `CircuitGate` expands with exact unitary
equivalence. -/
inductive ElemGate (n : ℕ) where
  | hadamard (q : Fin n)
  | cz (q₁ q₂ : Fin n) (hne : q₁ ≠ q₂)
  | rz (q : Fin n) (θ : ℝ)

/-- Convert an `ElemGate n` to a `Cslib.Quantum.PlacedGate n`. -/
noncomputable def ElemGate.toCslibGate {n : ℕ} : ElemGate n → PlacedGate n
  | .hadamard q => ⟨1, Gate.hadamard, wire1 q⟩
  | .cz _ _ hne => ⟨2, Gate.controlled Gate.pauliZ, wire2 hne⟩
  | .rz q θ => ⟨1, gateRZ θ, wire1 q⟩

/-- Convert a list of `ElemGate n` to a `Cslib.Quantum.Circuit n`. -/
noncomputable def toCslibCircuitElem {n : ℕ} (C : List (ElemGate n)) : Circuit n :=
  C.map ElemGate.toCslibGate

/-- Number of non-Clifford `R_Z(θ)` gates in an elementary gate list. -/
noncomputable def elemNonCliffordCount {n : ℕ} (C : List (ElemGate n)) : ℕ :=
  let _ := Classical.decPred (fun g : ElemGate n =>
    match g with | .rz _ θ => ¬ IsCliffordPhase θ | _ => False)
  (C.filter fun g => decide (match g with | .rz _ θ => ¬ IsCliffordPhase θ | _ => False)).length

/-- Expand each gate in `CircuitGate n` into `{H, CZ, R_Z(θ)}`. -/
noncomputable def expandGate {n : ℕ} : CircuitGate n → List (ElemGate n)
  | .hadamard q => [.hadamard q]
  | .cz q₁ q₂ hne => [.cz q₁ q₂ hne]
  | .cnot c t hne => [.hadamard t, .cz c t hne, .hadamard t]
  | .pauliX q => [.hadamard q, .rz q Real.pi, .hadamard q]
  | .pauliZ q => [.rz q Real.pi]
  | .phaseS q => [.rz q (Real.pi / 2)]
  | .phaseT q => [.rz q (Real.pi / 4)]
  | .rz q θ => [.rz q θ]

/-- Expand an entire `CircuitGate` circuit into `{H, CZ, R_Z(θ)}`. -/
noncomputable def expandToElem {n : ℕ} (C : List (CircuitGate n)) : List (ElemGate n) :=
  C.flatMap expandGate

private lemma elemNonCliffordCount_append {n : ℕ} (L₁ L₂ : List (ElemGate n)) :
    elemNonCliffordCount (L₁ ++ L₂) = elemNonCliffordCount L₁ + elemNonCliffordCount L₂ := by
  unfold elemNonCliffordCount
  rw [List.filter_append, List.length_append]

private lemma elemNonCliffordCount_expandGate {n : ℕ} (g : CircuitGate n) :
    elemNonCliffordCount (expandGate g) =
      let _ := Classical.dec (¬ g.IsClifford)
      if ¬ g.IsClifford then 1 else 0 := by
  have hpi : IsCliffordPhase Real.pi := isCliffordPhase_of_isPauliPhase isPauliPhase_pi
  cases g with
  | hadamard _ => simp [expandGate, elemNonCliffordCount, CircuitGate.IsClifford]
  | cz _ _ _ => simp [expandGate, elemNonCliffordCount, CircuitGate.IsClifford]
  | cnot _ _ _ => simp [expandGate, elemNonCliffordCount, CircuitGate.IsClifford]
  | pauliX _ => simp [expandGate, elemNonCliffordCount, CircuitGate.IsClifford, hpi]
  | pauliZ _ => simp [expandGate, elemNonCliffordCount, CircuitGate.IsClifford, hpi]
  | phaseS _ =>
    simp [expandGate, elemNonCliffordCount, CircuitGate.IsClifford, isCliffordPhase_pi_div_two]
  | phaseT _ =>
    simp [expandGate, elemNonCliffordCount, CircuitGate.IsClifford, not_isCliffordPhase_pi_div_four]
  | rz _ θ =>
    by_cases h : IsCliffordPhase θ
    · simp [expandGate, elemNonCliffordCount, CircuitGate.IsClifford, h]
    · simp [expandGate, elemNonCliffordCount, CircuitGate.IsClifford, h]

theorem elemNonCliffordCount_expandToElem {n : ℕ} (C : List (CircuitGate n)) :
    elemNonCliffordCount (expandToElem C) = nonCliffordCount C := by
  induction C with
  | nil => simp [expandToElem, elemNonCliffordCount, nonCliffordCount]
  | cons g rest ih =>
    simp only [expandToElem, List.flatMap_cons, elemNonCliffordCount_append,
      elemNonCliffordCount_expandGate]
    change _ + elemNonCliffordCount (expandToElem rest) = _
    rw [ih]
    unfold nonCliffordCount
    by_cases h : g.IsClifford <;> simp [h, Nat.add_comm]

theorem sum_agree_off_wire {n : ℕ} (q : Fin n) (x : Fin n → Bool)
    (f : (Fin n → Bool) → ℂ) :
    (∑ z : Fin n → Bool, if (∀ j, j ≠ q → z j = x j) then f z else 0) =
      f (Function.update x q false) + f (Function.update x q true) := by
  classical
  let s : Finset (Fin n → Bool) := {Function.update x q false, Function.update x q true}
  have hne : Function.update x q false ≠ Function.update x q true := by
    intro h
    have hq := congrFun h q
    simp at hq
  rw [← Finset.sum_subset (Finset.subset_univ s)]
  · rw [Finset.sum_pair hne]
    have h0 : ∀ j, j ≠ q → Function.update x q false j = x j := fun j hj =>
      Function.update_of_ne hj false x
    have h1 : ∀ j, j ≠ q → Function.update x q true j = x j := fun j hj =>
      Function.update_of_ne hj true x
    simp only [eq_true h0, eq_true h1, ↓reduceIte]
  · intro z _ hz
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have hnot : ¬ ∀ j, j ≠ q → z j = x j := by
      intro hall
      cases hzq : z q
      · apply hz.1
        ext j
        by_cases hj : j = q
        · subst hj; simp [hzq]
        · simp [Function.update_of_ne hj, hall j hj]
      · apply hz.2
        ext j
        by_cases hj : j = q
        · subst hj; simp [hzq]
        · simp [Function.update_of_ne hj, hall j hj]
    simp [hnot]

theorem placedH_matrix_apply {n : ℕ} (q : Fin n) (y x : Fin n → Bool) :
    ((ElemGate.hadamard q).toCslibGate.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if (∀ j, j ≠ q → y j = x j) then
        (if y q && x q then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 := by
  dsimp only [ElemGate.toCslibGate]
  rw [PlacedGate.matrix_apply]
  simp only [Gate.hadamard_apply, Function.comp_apply, wire1_apply]
  have hiff : (∀ j, (¬ ∃ _ : Fin 1, q = j) → y j = x j) ↔ ∀ j, j ≠ q → y j = x j := by
    constructor
    · intro h j hj; exact h j fun ⟨_, hi⟩ => hj hi.symm
    · intro h j hj; exact h j fun hq => hj ⟨0, hq.symm⟩
  exact if_congr hiff rfl rfl

theorem placedRZ_matrix_apply {n : ℕ} (q : Fin n) (θ : ℝ) (y x : Fin n → Bool) :
    ((ElemGate.rz q θ).toCslibGate.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then (if x q then Complex.exp (Complex.I * (θ : ℂ)) else 1) else 0 := by
  dsimp only [ElemGate.toCslibGate]
  rw [PlacedGate.matrix_apply]
  simp only [gateRZ_apply, Function.comp_apply, wire1_apply]
  by_cases h : y = x
  · subst h; simp
  · simp only [h, ↓reduceIte]
    by_cases h1 : ∀ j, (¬ ∃ _ : Fin 1, q = j) → y j = x j
    · have hne : y q ≠ x q := fun hq => h (funext fun j =>
        if hj : j = q then hj ▸ hq else h1 j fun ⟨_, hi⟩ => hj hi.symm)
      simp only [hne, ↓reduceIte, ite_self]
    · simp only [eq_false h1, ↓reduceIte]

theorem placedCZ_matrix_apply {n : ℕ} {q₁ q₂ : Fin n} (hne : q₁ ≠ q₂)
    (y x : Fin n → Bool) :
    ((ElemGate.cz q₁ q₂ hne).toCslibGate.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then (if x q₁ && x q₂ then -1 else 1) else 0 := by
  dsimp only [ElemGate.toCslibGate]
  rw [PlacedGate.matrix_apply]
  simp only [Gate.controlled_apply, Gate.pauliZ_apply, Function.comp_apply, wire2_zero, wire2_one]
  by_cases h : y = x
  · subst h
    cases y q₁ <;> cases y q₂ <;> simp
  · simp only [h, ↓reduceIte]
    by_cases h1 : ∀ j, (¬ ∃ i : Fin 2, wire2 hne i = j) → y j = x j
    · simp only [eq_true h1, ↓reduceIte]
      by_cases hq1 : y q₁ = x q₁
      · have hq2 : y q₂ ≠ x q₂ := by
          intro hq2; apply h; ext j
          by_cases hj1 : j = q₁
          · exact hj1 ▸ hq1
          · by_cases hj2 : j = q₂
            · exact hj2 ▸ hq2
            · apply h1 j
              rintro ⟨i, hi⟩
              fin_cases i
              · exact hj1 (wire2_zero hne ▸ hi).symm
              · exact hj2 (wire2_one hne ▸ hi).symm
        cases hx1 : x q₁ <;> simp [hq1, hq2, hx1]
      · simp [hq1]
    · simp only [eq_false h1, ↓reduceIte]

private lemma sqrt2_inv_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma toCslibCircuitElem_expandGate_matrix {n : ℕ} (g : CircuitGate n) :
    (toCslibCircuitElem (expandGate g)).matrix = g.toCslibGate.matrix := by
  cases g with
  | hadamard q =>
    simp [expandGate, toCslibCircuitElem, CircuitGate.toCslibGate, ElemGate.toCslibGate]
  | cz q₁ q₂ hne =>
    simp [expandGate, toCslibCircuitElem, CircuitGate.toCslibGate, ElemGate.toCslibGate]
  | pauliZ q =>
    simp [expandGate, toCslibCircuitElem, CircuitGate.toCslibGate, ElemGate.toCslibGate,
      gateRZ_pi_eq_pauliZ]
  | phaseS q =>
    simp [expandGate, toCslibCircuitElem, CircuitGate.toCslibGate, ElemGate.toCslibGate]
  | phaseT q =>
    simp [expandGate, toCslibCircuitElem, CircuitGate.toCslibGate, ElemGate.toCslibGate,
      gateRZ_pi_div_four_eq_phaseT]
  | rz q θ =>
    simp [expandGate, toCslibCircuitElem, CircuitGate.toCslibGate, ElemGate.toCslibGate]
  | pauliX q =>
    apply Subtype.ext
    ext y x
    dsimp only [CircuitGate.toCslibGate]
    rw [PlacedGate.matrix_apply]
    simp only [expandGate, toCslibCircuitElem, List.map_cons, List.map_nil, Circuit.matrix_cons,
      Circuit.matrix_nil, one_mul, mul_assoc, Submonoid.coe_mul, Matrix.mul_apply,
      placedH_matrix_apply, placedRZ_matrix_apply, Gate.not_apply, Function.comp_apply, wire1_apply]
    have hcollapse : ∀ z : Fin n → Bool,
        (∑ w : Fin n → Bool,
          (if z = w then if w q then Complex.exp (Complex.I * (Real.pi : ℂ)) else 1 else 0) *
          if (∀ j, j ≠ q → w j = x j) then
            (if w q && x q then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          else 0) =
        (if z q then -1 else 1) *
          if (∀ j, j ≠ q → z j = x j) then
            (if z q && x q then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          else 0 := fun z => by
      rw [Finset.sum_eq_single z]
      · simp [mul_comm Complex.I]
      · intro w _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hcollapse]
    by_cases hagree : ∀ j, j ≠ q → y j = x j
    · have hterm : ∀ z : Fin n → Bool,
          (if (∀ j, j ≠ q → y j = z j) then
            (if y q && z q then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) *
          ((if z q then -1 else 1) *
            if (∀ j, j ≠ q → z j = x j) then
              (if z q && x q then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) =
          if (∀ j, j ≠ q → z j = x j) then
            (if y q && z q then -1 else 1) * (if z q then -1 else 1) *
              (if z q && x q then -1 else 1) * (1 / 2 : ℂ)
          else 0 := fun z => by
        by_cases hz : ∀ j, j ≠ q → z j = x j
        · have hyz : ∀ j, j ≠ q → y j = z j := fun j hj => (hagree j hj).trans (hz j hj).symm
          simp only [eq_true hz, eq_true hyz, ↓reduceIte]
          calc (if y q && z q then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                  ((if z q then -1 else 1) *
                    ((if z q && x q then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)))
              = (if y q && z q then -1 else 1) * (if z q then -1 else 1) *
                  (if z q && x q then -1 else 1) *
                  ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
            _ = _ := by rw [sqrt2_inv_mul_self]
        · simp only [eq_false hz, ↓reduceIte, mul_zero]
      simp_rw [hterm, sum_agree_off_wire]
      have hiff1 : ∀ j, (¬ ∃ _ : Fin 1, q = j) → y j = x j := fun j hj =>
        hagree j fun hq => hj ⟨0, hq.symm⟩
      simp only [eq_true hiff1, ↓reduceIte, Function.update_self]
      have hfun : ((y ∘ wire1 q) = fun _ => !x q) ↔ y q = !x q := by
        constructor
        · intro h; exact congrFun h 0
        · intro h; ext _; exact h
      rw [if_congr hfun rfl rfl]
      cases y q <;> cases x q <;> norm_num
    · have hzero : ∀ z : Fin n → Bool,
          (if (∀ j, j ≠ q → y j = z j) then
            (if y q && z q then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) *
          ((if z q then -1 else 1) *
            if (∀ j, j ≠ q → z j = x j) then
              (if z q && x q then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) =
          0 := fun z => by
        by_cases h1 : ∀ j, j ≠ q → y j = z j
        · have h2 : ¬ ∀ j, j ≠ q → z j = x j := fun h2 =>
            hagree fun j hj => (h1 j hj).trans (h2 j hj)
          simp only [eq_false h2, ↓reduceIte, mul_zero]
        · simp only [eq_false h1, ↓reduceIte, zero_mul]
      rw [Finset.sum_eq_zero fun z _ => hzero z]
      have hnot : ¬ ∀ j, (¬ ∃ _ : Fin 1, q = j) → y j = x j := by
        intro h; exact hagree fun j hj => h j fun ⟨_, hi⟩ => hj hi.symm
      simp only [eq_false hnot, ↓reduceIte]
  | cnot c t hne =>
    apply Subtype.ext
    ext y x
    dsimp only [CircuitGate.toCslibGate]
    rw [PlacedGate.matrix_apply]
    simp only [expandGate, toCslibCircuitElem, List.map_cons, List.map_nil, Circuit.matrix_cons,
      Circuit.matrix_nil, one_mul, mul_assoc, Submonoid.coe_mul, Matrix.mul_apply,
      placedH_matrix_apply, placedCZ_matrix_apply, Gate.cnot_apply]
    have hcollapse : ∀ z : Fin n → Bool,
        (∑ w : Fin n → Bool,
          (if z = w then if w c && w t then -1 else 1 else 0) *
          if (∀ j, j ≠ t → w j = x j) then
            (if w t && x t then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          else 0) =
        (if z c && z t then -1 else 1) *
          if (∀ j, j ≠ t → z j = x j) then
            (if z t && x t then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          else 0 := fun z => by
      rw [Finset.sum_eq_single z]
      · simp
      · intro w _ hne'; simp [hne'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hcollapse]
    by_cases hagree : ∀ j, j ≠ t → y j = x j
    · have hterm : ∀ z : Fin n → Bool,
          (if (∀ j, j ≠ t → y j = z j) then
            (if y t && z t then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) *
          ((if z c && z t then -1 else 1) *
            if (∀ j, j ≠ t → z j = x j) then
              (if z t && x t then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) =
          if (∀ j, j ≠ t → z j = x j) then
            (if y t && z t then -1 else 1) * (if z c && z t then -1 else 1) *
              (if z t && x t then -1 else 1) * (1 / 2 : ℂ)
          else 0 := fun z => by
        by_cases hz : ∀ j, j ≠ t → z j = x j
        · have hyz : ∀ j, j ≠ t → y j = z j := fun j hj => (hagree j hj).trans (hz j hj).symm
          simp only [eq_true hz, eq_true hyz, ↓reduceIte]
          calc (if y t && z t then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                  ((if z c && z t then -1 else 1) *
                    ((if z t && x t then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)))
              = (if y t && z t then -1 else 1) * (if z c && z t then -1 else 1) *
                  (if z t && x t then -1 else 1) *
                  ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
            _ = _ := by rw [sqrt2_inv_mul_self]
        · simp only [eq_false hz, ↓reduceIte, mul_zero]
      simp_rw [hterm, sum_agree_off_wire]
      have hiff1 : ∀ j, (¬ ∃ i, wire2 hne i = j) → y j = x j := fun j hj =>
        hagree j fun ht => hj ⟨1, by rw [wire2_one]; exact ht.symm⟩
      have hyc : y c = x c := hagree c hne
      simp only [eq_true hiff1, ↓reduceIte, Function.update_self, Function.update_of_ne hne]
      have hfun : (y ∘ wire2 hne = Function.update (x ∘ wire2 hne) 1
            ((x ∘ wire2 hne) 1 ^^ (x ∘ wire2 hne) 0)) ↔ y t = (x t ^^ x c) := by
        simp only [funext_iff, Fin.forall_fin_two, Function.comp_apply, wire2_zero, wire2_one,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self, hyc, true_and]
      rw [if_congr hfun rfl rfl]
      cases y t <;> cases x t <;> cases x c <;> norm_num
    · have hzero : ∀ z : Fin n → Bool,
          (if (∀ j, j ≠ t → y j = z j) then
            (if y t && z t then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) *
          ((if z c && z t then -1 else 1) *
            if (∀ j, j ≠ t → z j = x j) then
              (if z t && x t then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) =
          0 := fun z => by
        by_cases h1 : ∀ j, j ≠ t → y j = z j
        · have h2 : ¬ ∀ j, j ≠ t → z j = x j := fun h2 =>
            hagree fun j hj => (h1 j hj).trans (h2 j hj)
          simp only [eq_false h2, ↓reduceIte, mul_zero]
        · simp only [eq_false h1, ↓reduceIte, zero_mul]
      rw [Finset.sum_eq_zero fun z _ => hzero z]
      by_cases h1 : ∀ j, (¬ ∃ i, wire2 hne i = j) → y j = x j
      · have hyc : y c ≠ x c := by
          intro heq
          apply hagree
          intro j hj
          by_cases hjc : j = c
          · subst hjc; exact heq
          · apply h1 j
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hjc (wire2_zero hne ▸ hi).symm
            · exact hj (wire2_one hne ▸ hi).symm
        have hfun : y ∘ wire2 hne ≠ Function.update (x ∘ wire2 hne) 1
            ((x ∘ wire2 hne) 1 ^^ (x ∘ wire2 hne) 0) := by
          intro h
          have h0 := congrFun h 0
          simp only [Function.comp_apply, wire2_zero,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0
          exact hyc h0
        simp only [eq_true h1, eq_false hfun, ↓reduceIte]
      · simp only [eq_false h1, ↓reduceIte]

theorem toCslibCircuitElem_expandToElem_matrix {n : ℕ} (C : List (CircuitGate n)) :
    (toCslibCircuitElem (expandToElem C)).matrix = (toCslibCircuit C).matrix := by
  induction C with
  | nil => simp [expandToElem, toCslibCircuitElem, toCslibCircuit]
  | cons g rest ih =>
    simp only [expandToElem, List.flatMap_cons, toCslibCircuitElem, List.map_append,
      Circuit.matrix_append, toCslibCircuit, List.map_cons, Circuit.matrix_cons]
    change (toCslibCircuitElem (expandToElem rest)).matrix *
        (toCslibCircuitElem (expandGate g)).matrix =
      (toCslibCircuit rest).matrix * g.toCslibGate.matrix
    rw [ih, toCslibCircuitElem_expandGate_matrix]

/-- Applying `boolVecToZMod2 x` at coordinate `q` returns `boolToZMod2 (x q)`. -/
theorem boolVecToZMod2_apply {n : ℕ} (x : Fin n → Bool) (q : Fin n) :
    boolVecToZMod2 x q = boolToZMod2 (x q) := by
  exact rfl

/-- Matrix of the empty elementary circuit is the identity. -/
theorem toCslibCircuitElem_nil {n : ℕ} :
    (toCslibCircuitElem ([] : List (ElemGate n))).matrix = 1 := by
  simp [toCslibCircuitElem]

/-- Matrix of a cons elementary circuit composes `rest` after `g`. -/
theorem toCslibCircuitElem_cons {n : ℕ} (g : ElemGate n) (rest : List (ElemGate n)) :
    (toCslibCircuitElem (g :: rest)).matrix =
      (toCslibCircuitElem rest).matrix * g.toCslibGate.matrix := by
  simp [toCslibCircuitElem, Circuit.matrix_cons]

/-- Hadamard gates are Clifford. -/
theorem CircuitGate.isClifford_hadamard {n : ℕ} (q : Fin n) :
    (CircuitGate.hadamard q).IsClifford := by
  exact trivial

/-- Controlled-`Z` gates are Clifford. -/
theorem CircuitGate.isClifford_cz {n : ℕ} (q₁ q₂ : Fin n) (hne : q₁ ≠ q₂) :
    (CircuitGate.cz q₁ q₂ hne).IsClifford := by
  exact trivial

/-- `CNOT` gates are Clifford. -/
theorem CircuitGate.isClifford_cnot {n : ℕ} (c t : Fin n) (hne : c ≠ t) :
    (CircuitGate.cnot c t hne).IsClifford := by
  exact trivial

/-- `T` (`π / 4`) phase gates are non-Clifford. -/
theorem CircuitGate.not_isClifford_phaseT {n : ℕ} (q : Fin n) :
    ¬ (CircuitGate.phaseT q).IsClifford := by
  exact id

/-- Non-Clifford count of the empty circuit is `0`. -/
theorem nonCliffordCount_nil {n : ℕ} :
    nonCliffordCount ([] : List (CircuitGate n)) = 0 := by
  exact rfl

/-- Prepending a gate increases `nonCliffordCount` by `1` iff the gate is non-Clifford. -/
theorem nonCliffordCount_cons {n : ℕ} (g : CircuitGate n) (rest : List (CircuitGate n)) :
    nonCliffordCount (g :: rest) =
      (let _ : Decidable g.IsClifford := Classical.propDecidable _
       if ¬ g.IsClifford then 1 else 0) + nonCliffordCount rest := by
  classical
  unfold nonCliffordCount
  by_cases h : g.IsClifford <;> simp [h, Nat.add_comm]

/-- Non-Clifford count of the empty elementary circuit is `0`. -/
theorem elemNonCliffordCount_nil {n : ℕ} :
    elemNonCliffordCount ([] : List (ElemGate n)) = 0 := by
  exact rfl

/-- Prepending a Hadamard gate does not change `elemNonCliffordCount`. -/
theorem elemNonCliffordCount_cons_hadamard {n : ℕ} (q : Fin n) (rest : List (ElemGate n)) :
    elemNonCliffordCount (.hadamard q :: rest) = elemNonCliffordCount rest := by
  simp [elemNonCliffordCount]

/-- Prepending a `CZ` gate does not change `elemNonCliffordCount`. -/
theorem elemNonCliffordCount_cons_cz {n : ℕ} (q₁ q₂ : Fin n) (hne : q₁ ≠ q₂)
    (rest : List (ElemGate n)) :
    elemNonCliffordCount (.cz q₁ q₂ hne :: rest) = elemNonCliffordCount rest := by
  simp [elemNonCliffordCount]

/-- Prepending `R_Z(θ)` increases `elemNonCliffordCount` by `1` iff `θ` is non-Clifford. -/
theorem elemNonCliffordCount_cons_rz {n : ℕ} (q : Fin n) (θ : ℝ) (rest : List (ElemGate n)) :
    elemNonCliffordCount (.rz q θ :: rest) =
      (let _ : Decidable (IsCliffordPhase θ) := Classical.propDecidable _
       if ¬ IsCliffordPhase θ then 1 else 0) + elemNonCliffordCount rest := by
  classical
  unfold elemNonCliffordCount
  by_cases h : IsCliffordPhase θ <;> simp [h, Nat.add_comm]

/-- Expanding a circuit `C` into `{H, CZ, R_Z}` produces at most `2 * C.length` Hadamard gates. -/
theorem expandToElem_hadamardCount_le {n : ℕ} (C : List (CircuitGate n)) :
    ((expandToElem C).filter fun g =>
      match g with | .hadamard _ => true | _ => false).length ≤ 2 * C.length := by
  induction C with
  | nil => simp [expandToElem]
  | cons g rest ih =>
    simp only [expandToElem] at ih ⊢
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons]
    cases g <;> simp [expandGate] <;> omega

end Papers.arxiv_2603_06764
