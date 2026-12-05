module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Claudon, Alexis Lucas, Jean-Philip
   Piquemal, César Feniou, Julien Zylberman, "Logarithmic-depth quantum state preparation of
   polynomials", arXiv:2603.16527, https://arxiv.org/abs/2603.16527. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layered Quantum Circuits, Depth, Size, and Primitive Gates

This module extends `Cslib.Quantum.Circuit` with an explicit parallel-layer representation
`LayeredCircuit n` capturing the exact circuit depth (number of parallel layers of disjoint
primitive gates of arity at most `3`) and circuit size (total number of primitive gates) used
throughout `arXiv:2603.16527`.

## Main definitions

* `Papers.arxiv_2603_16527.gateRealRot`, `gateRY`, `gateU2`, `gatePhase`, `gateGlobalPhase`,
  `gateCZ`, `gateCCZ`: primitive 1-, 2-, and 3-qubit quantum gates.
* `Papers.arxiv_2603_16527.GateLayer`, `LayeredCircuit`: quantum circuits partitioned into
  parallel layers of wire-disjoint primitive gates (`arity ≤ 3`), with `depth`, `size`, `append`,
  `parallel`, `adjoint`, and `mapWires`.

## Main results

* `Papers.arxiv_2603_16527.PlacedGate.matrix_comm_of_disjoint`: wire-disjoint gates commute.
* `Papers.arxiv_2603_16527.LayeredCircuit.matrix_parallel`: parallel composition of wire-disjoint
  layered circuits has depth `max C.depth D.depth`, size `C.size + D.size`, and unitary matrix
  `D.matrix * C.matrix`.
* `Papers.arxiv_2603_16527.LayeredCircuit.matrix_adjoint`: reversing and inverting layers yields
  the exact inverse unitary with identical depth and size.
-/

public section

namespace Papers.arxiv_2603_16527

open Matrix Cslib.Quantum
open scoped ComplexOrder

/-! ### Primitive 1-, 2-, and 3-qubit gates -/

private theorem fin1_eq_const (x : Fin 1 → Bool) : x = fun _ => x 0 := by
  ext i; fin_cases i; rfl

private theorem fin1_false_ne_true : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
  intro h; exact Bool.false_ne_true (congrFun h 0)

private theorem fin1_true_ne_false : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) :=
  fin1_false_ne_true.symm

private theorem cexp_mul_conj_cexp (r : ℝ) :
    Complex.exp (Complex.I * r) * (starRingEnd ℂ) (Complex.exp (Complex.I * r)) = 1 := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  have h0 : Complex.I * (r : ℂ) + -Complex.I * (r : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero]

/-- A real single-qubit orthogonal rotation `[[c, -s], [s, c]]` given `c ^ 2 + s ^ 2 = 1`. -/
noncomputable def gateRealRot (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = false then
        if x 0 = false then (c : ℂ) else -(s : ℂ)
      else
        if x 0 = false then (s : ℂ) else (c : ℂ), by
    rw [mem_unitaryGroup_iff]
    ext y x
    have hcs : ((c : ℂ) * c + (s : ℂ) * s) = 1 := by
      exact_mod_cast (by linarith : c * c + s * s = 1)
    let M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
      Matrix.of fun y x =>
        if y 0 = false then if x 0 = false then (c : ℂ) else -(s : ℂ)
        else if x 0 = false then (s : ℂ) else (c : ℂ)
    change (M * star M) y x = (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x
    rw [Matrix.mul_apply, Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
      (fun b => M y (fun _ => b) * (star M) (fun _ => b) x)
      (fun z => by
        have hz : z = fun _ => (Equiv.funUnique (Fin 1) Bool) z := fin1_eq_const z
        exact congrArg (fun u => M y u * (star M) u x) hz)]
    rw [Fintype.sum_bool, fin1_eq_const y, fin1_eq_const x]
    cases y 0 <;> cases x 0
    · simp only [M, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte,
        Bool.true_eq_false, star_neg, RCLike.star_def, Complex.conj_ofReal]
      ring_nf; linear_combination hcs
    · simp only [M, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply, fin1_false_ne_true,
        ↓reduceIte, Bool.true_eq_false, RCLike.star_def, Complex.conj_ofReal]
      ring
    · simp only [M, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply, fin1_true_ne_false,
        ↓reduceIte, Bool.true_eq_false, star_neg, RCLike.star_def, Complex.conj_ofReal]
      ring
    · simp only [M, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte,
        Bool.true_eq_false, RCLike.star_def, Complex.conj_ofReal]
      ring_nf; linear_combination hcs⟩

/-- Entrywise evaluation of `gateRealRot`. -/
theorem gateRealRot_apply (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (y x : Fin 1 → Bool) :
    (gateRealRot c s h : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = false then
        if x 0 = false then (c : ℂ) else -(s : ℂ)
      else
        if x 0 = false then (s : ℂ) else (c : ℂ) := by
  rfl

/-- Single-qubit `R_Y(θ) = exp(-i (θ/2) Y)` rotation gate. -/
noncomputable def gateRY (θ : ℝ) : Gate 1 :=
  gateRealRot (Real.cos (θ / 2)) (Real.sin (θ / 2)) (Real.cos_sq_add_sin_sq (θ / 2))

/-- `R_Y(2 arcsin s)` equals `gateRealRot c s` for `c ≥ 0` with `c ^ 2 + s ^ 2 = 1`. -/
theorem gateRY_two_arcsin {c s : ℝ} (hc : 0 ≤ c) (hs1 : -1 ≤ s) (hs2 : s ≤ 1)
    (h : c ^ 2 + s ^ 2 = 1) :
    gateRY (2 * Real.arcsin s) = gateRealRot c s h := by
  have hsin : Real.sin (2 * Real.arcsin s / 2) = s := by
    rw [mul_div_cancel_left₀ _ (by norm_num)]
    exact Real.sin_arcsin hs1 hs2
  have hcos : Real.cos (2 * Real.arcsin s / 2) = c := by
    rw [mul_div_cancel_left₀ _ (by norm_num), Real.cos_arcsin]
    have hsq : 1 - s ^ 2 = c ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq hc]
  apply Subtype.ext
  ext y x
  simp only [gateRY, gateRealRot_apply, hsin, hcos]

/-- Generalized single-qubit unitary `R(θ, φ, λ)` used in GQSP (`main.tex` Figure 2). -/
noncomputable def gateU2 (θ φ lam : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = false then
        if x 0 = false then Complex.exp (Complex.I * (lam + φ)) * Real.cos θ
        else Complex.exp (Complex.I * φ) * Real.sin θ
      else
        if x 0 = false then Complex.exp (Complex.I * lam) * Real.sin θ
        else -(Real.cos θ : ℂ), by
    rw [mem_unitaryGroup_iff]
    ext y x
    have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    have hexp_sum :
        Complex.exp (Complex.I * (lam + φ)) *
          (starRingEnd ℂ) (Complex.exp (Complex.I * (lam + φ))) = 1 := by
      simpa [Complex.ofReal_add] using cexp_mul_conj_cexp (lam + φ)
    have hexp_cross :
        Complex.exp (Complex.I * (lam + φ)) *
          (starRingEnd ℂ) (Complex.exp (Complex.I * lam)) = Complex.exp (Complex.I * φ) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      congr 1; ring
    have hexp_cross' :
        Complex.exp (Complex.I * lam) *
          (starRingEnd ℂ) (Complex.exp (Complex.I * (lam + φ))) =
          (starRingEnd ℂ) (Complex.exp (Complex.I * φ)) := by
      rw [← Complex.exp_conj, ← Complex.exp_conj, map_mul, map_mul, map_add,
        Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_add]
      congr 1; ring
    let M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
      Matrix.of fun y x =>
        if y 0 = false then
          if x 0 = false then Complex.exp (Complex.I * (lam + φ)) * Real.cos θ
          else Complex.exp (Complex.I * φ) * Real.sin θ
        else
          if x 0 = false then Complex.exp (Complex.I * lam) * Real.sin θ
          else -(Real.cos θ : ℂ)
    change (M * star M) y x = (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x
    rw [Matrix.mul_apply, Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
      (fun b => M y (fun _ => b) * (star M) (fun _ => b) x)
      (fun z => by
        have hz : z = fun _ => (Equiv.funUnique (Fin 1) Bool) z := fin1_eq_const z
        exact congrArg (fun u => M y u * (star M) u x) hz)]
    rw [Fintype.sum_bool, fin1_eq_const y, fin1_eq_const x]
    cases y 0 <;> cases x 0
    · simp only [M, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte,
        Bool.true_eq_false, RCLike.star_def, map_mul, Complex.conj_ofReal]
      calc
        Complex.exp (Complex.I * ↑φ) * ↑(Real.sin θ) *
            ((starRingEnd ℂ) (Complex.exp (Complex.I * ↑φ)) * ↑(Real.sin θ)) +
          Complex.exp (Complex.I * (↑lam + ↑φ)) * ↑(Real.cos θ) *
            ((starRingEnd ℂ) (Complex.exp (Complex.I * (↑lam + ↑φ))) * ↑(Real.cos θ))
          = (Complex.exp (Complex.I * ↑φ) *
              (starRingEnd ℂ) (Complex.exp (Complex.I * ↑φ))) * (Real.sin θ : ℂ) ^ 2 +
            (Complex.exp (Complex.I * (↑lam + ↑φ)) *
              (starRingEnd ℂ) (Complex.exp (Complex.I * (↑lam + ↑φ)))) *
              (Real.cos θ : ℂ) ^ 2 := by ring
        _ = 1 := by rw [cexp_mul_conj_cexp φ, hexp_sum]; linear_combination hcs
    · simp only [M, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply, fin1_false_ne_true,
        ↓reduceIte, Bool.true_eq_false, RCLike.star_def, map_mul, map_neg, Complex.conj_ofReal]
      calc
        Complex.exp (Complex.I * ↑φ) * ↑(Real.sin θ) * -(Real.cos θ : ℂ) +
          Complex.exp (Complex.I * (↑lam + ↑φ)) * ↑(Real.cos θ) *
            ((starRingEnd ℂ) (Complex.exp (Complex.I * ↑lam)) * ↑(Real.sin θ))
          = (Complex.exp (Complex.I * (↑lam + ↑φ)) *
              (starRingEnd ℂ) (Complex.exp (Complex.I * ↑lam)) - Complex.exp (Complex.I * ↑φ)) *
              (Real.cos θ : ℂ) * (Real.sin θ : ℂ) := by ring
        _ = 0 := by rw [hexp_cross, sub_self, zero_mul, zero_mul]
    · simp only [M, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply, fin1_true_ne_false,
        ↓reduceIte, Bool.true_eq_false, RCLike.star_def, map_mul, Complex.conj_ofReal]
      calc
        -(Real.cos θ : ℂ) * ((starRingEnd ℂ) (Complex.exp (Complex.I * ↑φ)) * ↑(Real.sin θ)) +
          Complex.exp (Complex.I * ↑lam) * ↑(Real.sin θ) *
            ((starRingEnd ℂ) (Complex.exp (Complex.I * (↑lam + ↑φ))) * ↑(Real.cos θ))
          = (Complex.exp (Complex.I * ↑lam) *
              (starRingEnd ℂ) (Complex.exp (Complex.I * (↑lam + ↑φ))) -
              (starRingEnd ℂ) (Complex.exp (Complex.I * ↑φ))) *
              (Real.cos θ : ℂ) * (Real.sin θ : ℂ) := by ring
        _ = 0 := by rw [hexp_cross', sub_self, zero_mul, zero_mul]
    · simp only [M, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte,
        Bool.true_eq_false, RCLike.star_def, map_mul, map_neg, Complex.conj_ofReal]
      calc
        -(Real.cos θ : ℂ) * -(Real.cos θ : ℂ) +
          Complex.exp (Complex.I * ↑lam) * ↑(Real.sin θ) *
            ((starRingEnd ℂ) (Complex.exp (Complex.I * ↑lam)) * ↑(Real.sin θ))
          = (Real.cos θ : ℂ) ^ 2 +
            (Complex.exp (Complex.I * ↑lam) *
              (starRingEnd ℂ) (Complex.exp (Complex.I * ↑lam))) * (Real.sin θ : ℂ) ^ 2 := by ring
        _ = 1 := by rw [cexp_mul_conj_cexp lam]; linear_combination hcs⟩

/-- Entrywise evaluation of `gateU2`. -/
theorem gateU2_apply (θ φ lam : ℝ) (y x : Fin 1 → Bool) :
    (gateU2 θ φ lam : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = false then
        if x 0 = false then Complex.exp (Complex.I * (lam + φ)) * Real.cos θ
        else Complex.exp (Complex.I * φ) * Real.sin θ
      else
        if x 0 = false then Complex.exp (Complex.I * lam) * Real.sin θ
        else -(Real.cos θ : ℂ) := by
  rfl

/-- Diagonal unitary gate on `k` qubits given unit-modulus phases `f : (Fin k → Bool) → ℂ`. -/
noncomputable def gateDiag {k : ℕ} (f : (Fin k → Bool) → ℂ)
    (hf : ∀ x, f x * star (f x) = 1) : Gate k :=
  ⟨Matrix.diagonal f, by
    rw [mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply]
    simp only [Matrix.diagonal_apply, Matrix.star_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · by_cases h : y = x
      · subst h
        simpa [RCLike.star_def] using hf y
      · simp [h]
    · intro b _ hb
      have hxb : x ≠ b := hb.symm
      simp [hxb]
    · intro hx; exact (hx (Finset.mem_univ x)).elim⟩

/-- Entrywise evaluation of a diagonal unitary gate. -/
theorem gateDiag_apply {k : ℕ} (f : (Fin k → Bool) → ℂ) (hf : ∀ x, f x * star (f x) = 1)
    (y x : Fin k → Bool) :
    (gateDiag f hf : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x =
      if y = x then f x else 0 := by
  change Matrix.diagonal f y x = if y = x then f x else 0
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- Single-qubit phase gate `diag(1, exp(i φ))`. -/
noncomputable def gatePhase (φ : ℝ) : Gate 1 :=
  gateDiag (fun x => if x 0 then Complex.exp (Complex.I * φ) else 1) (fun x => by
    cases hx : x 0
    · simp
    · simpa [RCLike.star_def] using cexp_mul_conj_cexp φ)

/-- Single-qubit global phase gate `diag(exp(i φ), exp(i φ))`. -/
noncomputable def gateGlobalPhase (φ : ℝ) : Gate 1 :=
  gateDiag (fun _ => Complex.exp (Complex.I * φ)) (fun _ => by
    simpa [RCLike.star_def] using cexp_mul_conj_cexp φ)

/-- Two-qubit controlled-`Z` gate `CZ`. -/
noncomputable def gateCZ : Gate 2 :=
  gateDiag (fun x => if x 0 && x 1 then (-1 : ℂ) else 1) (fun x => by
    cases x 0 <;> cases x 1 <;> simp)

/-- Three-qubit doubly-controlled-`Z` gate `CCZ`. -/
noncomputable def gateCCZ : Gate 3 :=
  gateDiag (fun x => if x 0 && x 1 && x 2 then (-1 : ℂ) else 1) (fun x => by
    cases x 0 <;> cases x 1 <;> cases x 2 <;> simp)

/-! ### Placed gate helpers and wire embeddings -/

/-- Wire embedding for a single qubit `q : Fin n`. -/
def wire1 {n : ℕ} (q : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩

@[simp] theorem wire1_apply {n : ℕ} (q : Fin n) (i : Fin 1) : wire1 q i = q := by rfl

/-- Wire embedding for two distinct qubits `q₀, q₁ : Fin n`. -/
def wire2 {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then q₀ else q₁, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] theorem wire2_zero {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) : wire2 q₀ q₁ h 0 = q₀ := by rfl
@[simp] theorem wire2_one {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) : wire2 q₀ q₁ h 1 = q₁ := by rfl

/-- Wire embedding for three pairwise distinct qubits `q₀, q₁, q₂ : Fin n`. -/
def wire3 {n : ℕ} (q₀ q₁ q₂ : Fin n) (h₀₁ : q₀ ≠ q₁) (h₀₂ : q₀ ≠ q₂) (h₁₂ : q₁ ≠ q₂) :
    Fin 3 ↪ Fin n :=
  ⟨fun i => if i = 0 then q₀ else if i = 1 then q₁ else q₂, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] theorem wire3_zero {n : ℕ} (q₀ q₁ q₂ : Fin n) (h₀₁ : q₀ ≠ q₁) (h₀₂ : q₀ ≠ q₂)
    (h₁₂ : q₁ ≠ q₂) : wire3 q₀ q₁ q₂ h₀₁ h₀₂ h₁₂ 0 = q₀ := by rfl

@[simp] theorem wire3_one {n : ℕ} (q₀ q₁ q₂ : Fin n) (h₀₁ : q₀ ≠ q₁) (h₀₂ : q₀ ≠ q₂)
    (h₁₂ : q₁ ≠ q₂) : wire3 q₀ q₁ q₂ h₀₁ h₀₂ h₁₂ 1 = q₁ := by rfl

@[simp] theorem wire3_two {n : ℕ} (q₀ q₁ q₂ : Fin n) (h₀₁ : q₀ ≠ q₁) (h₀₂ : q₀ ≠ q₂)
    (h₁₂ : q₁ ≠ q₂) : wire3 q₀ q₁ q₂ h₀₁ h₀₂ h₁₂ 2 = q₂ := by rfl

/-- Place a 1-qubit gate on wire `q`. -/
def placed1 {n : ℕ} (U : Gate 1) (q : Fin n) : PlacedGate n :=
  ⟨1, U, wire1 q⟩

@[simp] theorem placed1_arity {n : ℕ} (U : Gate 1) (q : Fin n) : (placed1 U q).arity = 1 := by rfl

@[simp] theorem placed1_wires {n : ℕ} (U : Gate 1) (q : Fin n) (i : Fin (placed1 U q).arity) :
    (placed1 U q).wires i = q := by rfl

/-- Matrix entry of `placed1 U q`. -/
theorem placed1_matrix_apply {n : ℕ} (U : Gate 1) (q : Fin n) (y x : Fin n → Bool) :
    ((placed1 U q).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ j, j ≠ q → y j = x j then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q)
      else 0 := by
  rw [placed1, PlacedGate.matrix_apply]
  have hiff : (∀ j : Fin n, (¬∃ i : Fin 1, wire1 q i = j) → y j = x j) ↔
      (∀ j : Fin n, j ≠ q → y j = x j) := by
    constructor
    · intro h j hj; exact h j (by rintro ⟨i, hi⟩; exact hj hi.symm)
    · intro h j hj; exact h j (fun heq => hj ⟨0, heq.symm⟩)
  by_cases h : ∀ j : Fin n, j ≠ q → y j = x j
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; rfl
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Place a 2-qubit gate on distinct wires `q₀, q₁`. -/
def placed2 {n : ℕ} (U : Gate 2) (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) : PlacedGate n :=
  ⟨2, U, wire2 q₀ q₁ h⟩

@[simp] theorem placed2_arity {n : ℕ} (U : Gate 2) (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) :
    (placed2 U q₀ q₁ h).arity = 2 := by rfl

/-- Every wire of `placed2 U q₀ q₁ h` is `q₀` or `q₁`. -/
theorem placed2_wires_mem {n : ℕ} (U : Gate 2) (q₀ q₁ : Fin n) (h : q₀ ≠ q₁)
    (i : Fin (placed2 U q₀ q₁ h).arity) :
    (placed2 U q₀ q₁ h).wires i = q₀ ∨ (placed2 U q₀ q₁ h).wires i = q₁ := by
  change wire2 q₀ q₁ h i = q₀ ∨ wire2 q₀ q₁ h i = q₁
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Place a 3-qubit gate on pairwise distinct wires `q₀, q₁, q₂`. -/
def placed3 {n : ℕ} (U : Gate 3) (q₀ q₁ q₂ : Fin n) (h₀₁ : q₀ ≠ q₁) (h₀₂ : q₀ ≠ q₂)
    (h₁₂ : q₁ ≠ q₂) : PlacedGate n :=
  ⟨3, U, wire3 q₀ q₁ q₂ h₀₁ h₀₂ h₁₂⟩

@[simp] theorem placed3_arity {n : ℕ} (U : Gate 3) (q₀ q₁ q₂ : Fin n)
    (h₀₁ : q₀ ≠ q₁) (h₀₂ : q₀ ≠ q₂) (h₁₂ : q₁ ≠ q₂) :
    (placed3 U q₀ q₁ q₂ h₀₁ h₀₂ h₁₂).arity = 3 := by rfl

/-- Every wire of `placed3 U q₀ q₁ q₂` is `q₀`, `q₁`, or `q₂`. -/
theorem placed3_wires_mem {n : ℕ} (U : Gate 3) (q₀ q₁ q₂ : Fin n)
    (h₀₁ : q₀ ≠ q₁) (h₀₂ : q₀ ≠ q₂) (h₁₂ : q₁ ≠ q₂)
    (i : Fin (placed3 U q₀ q₁ q₂ h₀₁ h₀₂ h₁₂).arity) :
    (placed3 U q₀ q₁ q₂ h₀₁ h₀₂ h₁₂).wires i = q₀ ∨
    (placed3 U q₀ q₁ q₂ h₀₁ h₀₂ h₁₂).wires i = q₁ ∨
    (placed3 U q₀ q₁ q₂ h₀₁ h₀₂ h₁₂).wires i = q₂ := by
  change wire3 q₀ q₁ q₂ h₀₁ h₀₂ h₁₂ i = q₀ ∨
    wire3 q₀ q₁ q₂ h₀₁ h₀₂ h₁₂ i = q₁ ∨
    wire3 q₀ q₁ q₂ h₀₁ h₀₂ h₁₂ i = q₂
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Placed NOT (`X`) gate on qubit `q`. -/
noncomputable def placedX {n : ℕ} (q : Fin n) : PlacedGate n :=
  placed1 Gate.not q

@[simp] theorem placedX_arity {n : ℕ} (q : Fin n) : (placedX q).arity = 1 := by rfl
@[simp] theorem placedX_wires {n : ℕ} (q : Fin n) (i : Fin (placedX q).arity) :
    (placedX q).wires i = q := by rfl

/-- Placed Hadamard (`H`) gate on qubit `q`. -/
noncomputable def placedH {n : ℕ} (q : Fin n) : PlacedGate n :=
  placed1 Gate.hadamard q

@[simp] theorem placedH_arity {n : ℕ} (q : Fin n) : (placedH q).arity = 1 := by rfl
@[simp] theorem placedH_wires {n : ℕ} (q : Fin n) (i : Fin (placedH q).arity) :
    (placedH q).wires i = q := by rfl

/-- Placed Pauli-`Z` gate on qubit `q`. -/
noncomputable def placedZ {n : ℕ} (q : Fin n) : PlacedGate n :=
  placed1 Gate.pauliZ q

@[simp] theorem placedZ_arity {n : ℕ} (q : Fin n) : (placedZ q).arity = 1 := by rfl
@[simp] theorem placedZ_wires {n : ℕ} (q : Fin n) (i : Fin (placedZ q).arity) :
    (placedZ q).wires i = q := by rfl

/-- Placed single-qubit phase gate `diag(1, exp(i φ))` on qubit `q`. -/
noncomputable def placedPhase {n : ℕ} (φ : ℝ) (q : Fin n) : PlacedGate n :=
  placed1 (gatePhase φ) q

@[simp] theorem placedPhase_arity {n : ℕ} (φ : ℝ) (q : Fin n) : (placedPhase φ q).arity = 1 := by
  rfl

@[simp] theorem placedPhase_wires {n : ℕ} (φ : ℝ) (q : Fin n) (i : Fin (placedPhase φ q).arity) :
    (placedPhase φ q).wires i = q := by rfl

/-- Placed single-qubit `R_Y(θ)` gate on qubit `q`. -/
noncomputable def placedRY {n : ℕ} (θ : ℝ) (q : Fin n) : PlacedGate n :=
  placed1 (gateRY θ) q

@[simp] theorem placedRY_arity {n : ℕ} (θ : ℝ) (q : Fin n) : (placedRY θ q).arity = 1 := by rfl
@[simp] theorem placedRY_wires {n : ℕ} (θ : ℝ) (q : Fin n) (i : Fin (placedRY θ q).arity) :
    (placedRY θ q).wires i = q := by rfl

/-- Matrix entry of `placedRY θ q`. -/
theorem placedRY_matrix_apply {n : ℕ} (θ : ℝ) (q : Fin n) (y x : Fin n → Bool) :
    ((placedRY θ q).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ j, j ≠ q → y j = x j then
        (gateRY θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q)
      else 0 :=
  placed1_matrix_apply (gateRY θ) q y x

/-- Placed CNOT gate with control `c` and target `t`. -/
noncomputable def placedCNOT {n : ℕ} (c t : Fin n) (h : c ≠ t) : PlacedGate n :=
  placed2 Gate.cnot c t h

@[simp] theorem placedCNOT_arity {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (placedCNOT c t h).arity = 2 := by rfl

/-- Every wire of `placedCNOT c t h` is `c` or `t`. -/
theorem placedCNOT_wires_mem {n : ℕ} (c t : Fin n) (h : c ≠ t)
    (i : Fin (placedCNOT c t h).arity) :
    (placedCNOT c t h).wires i = c ∨ (placedCNOT c t h).wires i = t :=
  placed2_wires_mem Gate.cnot c t h i

/-- Placed CZ gate on `q₀, q₁`. -/
noncomputable def placedCZ {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) : PlacedGate n :=
  placed2 gateCZ q₀ q₁ h

@[simp] theorem placedCZ_arity {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) :
    (placedCZ q₀ q₁ h).arity = 2 := by rfl

/-- Every wire of `placedCZ q₀ q₁ h` is `q₀` or `q₁`. -/
theorem placedCZ_wires_mem {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁)
    (i : Fin (placedCZ q₀ q₁ h).arity) :
    (placedCZ q₀ q₁ h).wires i = q₀ ∨ (placedCZ q₀ q₁ h).wires i = q₁ :=
  placed2_wires_mem gateCZ q₀ q₁ h i

/-- Placed Toffoli (`CCX`) gate with controls `c₁, c₂` and target `t`. -/
noncomputable def placedToffoli {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) : PlacedGate n :=
  placed3 Gate.toffoli c₁ c₂ t h₁₂ h₁t h₂t

@[simp] theorem placedToffoli_arity {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).arity = 3 := by rfl

/-- Every wire of `placedToffoli c₁ c₂ t` is `c₁`, `c₂`, or `t`. -/
theorem placedToffoli_wires_mem {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    (i : Fin (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).arity) :
    (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).wires i = c₁ ∨
    (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).wires i = c₂ ∨
    (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).wires i = t :=
  placed3_wires_mem Gate.toffoli c₁ c₂ t h₁₂ h₁t h₂t i

/-- Placed `CCZ` gate on `q₀, q₁, q₂`. -/
noncomputable def placedCCZ {n : ℕ} (q₀ q₁ q₂ : Fin n)
    (h₀₁ : q₀ ≠ q₁) (h₀₂ : q₀ ≠ q₂) (h₁₂ : q₁ ≠ q₂) : PlacedGate n :=
  placed3 gateCCZ q₀ q₁ q₂ h₀₁ h₀₂ h₁₂

@[simp] theorem placedCCZ_arity {n : ℕ} (q₀ q₁ q₂ : Fin n)
    (h₀₁ : q₀ ≠ q₁) (h₀₂ : q₀ ≠ q₂) (h₁₂ : q₁ ≠ q₂) :
    (placedCCZ q₀ q₁ q₂ h₀₁ h₀₂ h₁₂).arity = 3 := by rfl

/-- Every wire of `placedCCZ q₀ q₁ q₂` is `q₀`, `q₁`, or `q₂`. -/
theorem placedCCZ_wires_mem {n : ℕ} (q₀ q₁ q₂ : Fin n)
    (h₀₁ : q₀ ≠ q₁) (h₀₂ : q₀ ≠ q₂) (h₁₂ : q₁ ≠ q₂)
    (i : Fin (placedCCZ q₀ q₁ q₂ h₀₁ h₀₂ h₁₂).arity) :
    (placedCCZ q₀ q₁ q₂ h₀₁ h₀₂ h₁₂).wires i = q₀ ∨
    (placedCCZ q₀ q₁ q₂ h₀₁ h₀₂ h₁₂).wires i = q₁ ∨
    (placedCCZ q₀ q₁ q₂ h₀₁ h₀₂ h₁₂).wires i = q₂ :=
  placed3_wires_mem gateCCZ q₀ q₁ q₂ h₀₁ h₀₂ h₁₂ i

/-- Adjoint (inverse) of a placed gate. -/
noncomputable def placedAdjoint {n : ℕ} (g : PlacedGate n) : PlacedGate n :=
  ⟨g.arity, g.gate⁻¹, g.wires⟩

/-- The matrix of `placedAdjoint g` is the inverse unitary `g.matrix⁻¹`. -/
theorem matrix_placedAdjoint {n : ℕ} (g : PlacedGate n) :
    (placedAdjoint g).matrix = g.matrix⁻¹ := by
  exact map_inv (place g.wires) g.gate

/-- Action of a placed diagonal gate on a computational basis state `|x⟩`. -/
theorem eval_placedDiag_ket {n k : ℕ} (f : (Fin k → Bool) → ℂ)
    (hf : ∀ b, f b * star (f b) = 1) (A : Fin k ↪ Fin n) (x : Fin n → Bool) :
    (PlacedGate.mk k (gateDiag f hf) A).eval (ket x) = f (x ∘ A) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, gateDiag_apply,
    PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases hyx : y = x
  · subst hyx; simp
  · have hcond : ¬((∀ j, (¬∃ i, A i = j) → y j = x j) ∧ y ∘ A = x ∘ A) := by
      rintro ⟨hoff, hon⟩
      apply hyx
      ext j
      by_cases hj : ∃ i, A i = j
      · rcases hj with ⟨i, rfl⟩
        exact congrFun hon i
      · exact hoff j hj
    by_cases hoff : ∀ j, (¬∃ i, A i = j) → y j = x j
    · have hne : y ∘ A ≠ x ∘ A := fun h => hcond ⟨hoff, h⟩
      rw [ite_eq_left hoff, ite_eq_right hne, ite_eq_right hyx, mul_zero]
    · rw [ite_eq_right hoff, ite_eq_right hyx, mul_zero]

/-- Action of `placedX q` on `|x⟩`. -/
theorem eval_placedX_ket {n : ℕ} (q : Fin n) (x : Fin n → Bool) :
    (placedX q).eval (ket x) = ket (Function.update x q (!x q)) := by
  have hinv : Function.Involutive (fun z : Fin 1 → Bool => fun _ => !z 0) := by
    intro z; funext i; fin_cases i; simp
  change (PlacedGate.mk 1 (Gate.ofPerm (hinv.toPerm _)) (wire1 q)).eval (ket x) = _
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  ext j
  by_cases hj : j = q
  · subst hj
    have h := splitEquiv_symm_apply_wire (wire1 j)
      (hinv.toPerm _ (x ∘ wire1 j)) (splitEquiv (wire1 j) x).2 0
    simpa only [wire1_apply, Function.Involutive.coe_toPerm, Function.comp_apply,
      Function.update_self] using h
  · have hnot : ¬∃ i : Fin 1, wire1 q i = j := by
      rintro ⟨i, hi⟩; exact hj hi.symm
    have h := splitEquiv_symm_apply_of_not (wire1 q)
      (hinv.toPerm _ (x ∘ wire1 q)) (splitEquiv (wire1 q) x).2 j hnot
    simpa [hj] using h

/-- Action of `placedCNOT c t h` on `|x⟩`. -/
theorem eval_placedCNOT_ket {n : ℕ} (c t : Fin n) (h : c ≠ t) (x : Fin n → Bool) :
    (placedCNOT c t h).eval (ket x) = ket (Function.update x t (x t ^^ x c)) := by
  have hinv : Function.Involutive (fun z : Fin 2 → Bool => Function.update z 1 (z 1 ^^ z 0)) := by
    intro z; funext i; fin_cases i <;> simp [Function.update]
  change (PlacedGate.mk 2 (Gate.ofPerm (hinv.toPerm _)) (wire2 c t h)).eval (ket x) = _
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  ext j
  by_cases hjt : j = t
  · subst hjt
    have h1 := splitEquiv_symm_apply_wire (wire2 c j h)
      (hinv.toPerm _ (x ∘ wire2 c j h)) (splitEquiv (wire2 c j h) x).2 1
    simpa only [wire2_one, wire2_zero, Function.Involutive.coe_toPerm, Function.comp_apply,
      Function.update_self] using h1
  · by_cases hjc : j = c
    · subst hjc
      have h0 := splitEquiv_symm_apply_wire (wire2 j t h)
        (hinv.toPerm _ (x ∘ wire2 j t h)) (splitEquiv (wire2 j t h) x).2 0
      simpa only [wire2_zero, Function.Involutive.coe_toPerm, Function.comp_apply,
        Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), Function.update_of_ne hjt] using h0
    · have hnot : ¬∃ i : Fin 2, wire2 c t h i = j := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hjc (by simpa using hi.symm)
        · exact hjt (by simpa using hi.symm)
      have ho := splitEquiv_symm_apply_of_not (wire2 c t h)
        (hinv.toPerm _ (x ∘ wire2 c t h)) (splitEquiv (wire2 c t h) x).2 j hnot
      simpa [hjt] using ho

/-- Action of `placedToffoli c₁ c₂ t` on `|x⟩`. -/
theorem eval_placedToffoli_ket {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) (x : Fin n → Bool) :
    (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).eval (ket x) =
      ket (Function.update x t (x t ^^ (x c₁ && x c₂))) := by
  have hinv :
      Function.Involutive
        (fun z : Fin 3 → Bool => Function.update z 2 (z 2 ^^ (z 0 && z 1))) := by
    intro z; funext i; fin_cases i <;> simp [Function.update]
  change (PlacedGate.mk 3 (Gate.ofPerm (hinv.toPerm _))
    (wire3 c₁ c₂ t h₁₂ h₁t h₂t)).eval (ket x) = _
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  ext j
  by_cases hjt : j = t
  · subst hjt
    have h2 := splitEquiv_symm_apply_wire (wire3 c₁ c₂ j h₁₂ h₁t h₂t)
      (hinv.toPerm _ (x ∘ wire3 c₁ c₂ j h₁₂ h₁t h₂t))
      (splitEquiv (wire3 c₁ c₂ j h₁₂ h₁t h₂t) x).2 2
    simpa only [wire3_two, wire3_zero, wire3_one, Function.Involutive.coe_toPerm,
      Function.comp_apply, Function.update_self] using h2
  · by_cases hj1 : j = c₁
    · subst hj1
      have h0 := splitEquiv_symm_apply_wire (wire3 j c₂ t h₁₂ h₁t h₂t)
        (hinv.toPerm _ (x ∘ wire3 j c₂ t h₁₂ h₁t h₂t))
        (splitEquiv (wire3 j c₂ t h₁₂ h₁t h₂t) x).2 0
      simpa only [wire3_zero, Function.Involutive.coe_toPerm, Function.comp_apply,
        Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide), Function.update_of_ne hjt] using h0
    · by_cases hj2 : j = c₂
      · subst hj2
        have h1 := splitEquiv_symm_apply_wire (wire3 c₁ j t h₁₂ h₁t h₂t)
          (hinv.toPerm _ (x ∘ wire3 c₁ j t h₁₂ h₁t h₂t))
          (splitEquiv (wire3 c₁ j t h₁₂ h₁t h₂t) x).2 1
        simpa only [wire3_one, Function.Involutive.coe_toPerm, Function.comp_apply,
          Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide),
          Function.update_of_ne hjt] using h1
      · have hnot : ¬∃ i : Fin 3, wire3 c₁ c₂ t h₁₂ h₁t h₂t i = j := by
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hj1 (by simpa using hi.symm)
          · exact hj2 (by simpa using hi.symm)
          · exact hjt (by simpa using hi.symm)
        have ho := splitEquiv_symm_apply_of_not (wire3 c₁ c₂ t h₁₂ h₁t h₂t)
          (hinv.toPerm _ (x ∘ wire3 c₁ c₂ t h₁₂ h₁t h₂t))
          (splitEquiv (wire3 c₁ c₂ t h₁₂ h₁t h₂t) x).2 j hnot
        simpa [hjt] using ho

/-- Action of `placedZ q` on `|x⟩`. -/
theorem eval_placedZ_ket {n : ℕ} (q : Fin n) (x : Fin n → Bool) :
    (placedZ q).eval (ket x) = (if x q then (-1 : ℂ) else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, placedZ, placed1, PlacedGate.matrix_apply, Gate.pauliZ_apply,
    PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases hyx : y = x
  · subst hyx
    simp [wire1_apply]
  · have hcond : ¬((∀ j, (¬∃ i : Fin 1, wire1 q i = j) → y j = x j) ∧ y q = x q) := by
      rintro ⟨hoff, hq⟩
      apply hyx; ext j
      by_cases hj : j = q
      · subst hj; exact hq
      · exact hoff j (by rintro ⟨i, hi⟩; exact hj hi.symm)
    by_cases hoff : ∀ j, (¬∃ i : Fin 1, wire1 q i = j) → y j = x j
    · have hne : y q ≠ x q := fun h => hcond ⟨hoff, h⟩
      rw [ite_eq_left hoff, Function.comp_apply, Function.comp_apply, wire1_apply,
        ite_eq_right hne, ite_eq_right hyx, mul_zero]
    · rw [ite_eq_right hoff, ite_eq_right hyx, mul_zero]

/-- Action of `placedPhase φ q` on `|x⟩`. -/
theorem eval_placedPhase_ket {n : ℕ} (φ : ℝ) (q : Fin n) (x : Fin n → Bool) :
    (placedPhase φ q).eval (ket x) =
      (if x q then Complex.exp (Complex.I * φ) else 1) • ket x := by
  have h := eval_placedDiag_ket
    (fun z : Fin 1 → Bool => if z 0 then Complex.exp (Complex.I * φ) else 1)
    (fun z => by
      cases hz : z 0
      · simp
      · simpa [RCLike.star_def] using cexp_mul_conj_cexp φ)
    (wire1 q) x
  simpa [placedPhase, placed1, gatePhase, wire1_apply] using h

/-- Action of `placedCZ q₀ q₁` on `|x⟩`. -/
theorem eval_placedCZ_ket {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) (x : Fin n → Bool) :
    (placedCZ q₀ q₁ h).eval (ket x) = (if x q₀ && x q₁ then (-1 : ℂ) else 1) • ket x := by
  have h1 := eval_placedDiag_ket
    (fun z : Fin 2 → Bool => if z 0 && z 1 then (-1 : ℂ) else 1)
    (fun z => by cases z 0 <;> cases z 1 <;> simp) (wire2 q₀ q₁ h) x
  simpa [placedCZ, placed2, gateCZ, wire2_zero, wire2_one] using h1

/-- Action of `placedCCZ q₀ q₁ q₂` on `|x⟩`. -/
theorem eval_placedCCZ_ket {n : ℕ} (q₀ q₁ q₂ : Fin n)
    (h₀₁ : q₀ ≠ q₁) (h₀₂ : q₀ ≠ q₂) (h₁₂ : q₁ ≠ q₂) (x : Fin n → Bool) :
    (placedCCZ q₀ q₁ q₂ h₀₁ h₀₂ h₁₂).eval (ket x) =
      (if x q₀ && x q₁ && x q₂ then (-1 : ℂ) else 1) • ket x := by
  have h1 := eval_placedDiag_ket
    (fun z : Fin 3 → Bool => if z 0 && z 1 && z 2 then (-1 : ℂ) else 1)
    (fun z => by cases z 0 <;> cases z 1 <;> cases z 2 <;> simp)
    (wire3 q₀ q₁ q₂ h₀₁ h₀₂ h₁₂) x
  simpa [placedCCZ, placed3, gateCCZ, wire3_zero, wire3_one, wire3_two] using h1

/-! ### Commutation of wire-disjoint gates -/

/-- Two placed gates are wire-disjoint if they share no qubit index. -/
def PlacedGateDisjoint {n : ℕ} (g₁ g₂ : PlacedGate n) : Prop :=
  ∀ i j, g₁.wires i ≠ g₂.wires j

/-- Characterization of `PlacedGateDisjoint`. -/
theorem placedGateDisjoint_iff {n : ℕ} (g₁ g₂ : PlacedGate n) :
    PlacedGateDisjoint g₁ g₂ ↔ ∀ i j, g₁.wires i ≠ g₂.wires j := by
  rfl

/-- Wire-disjointness is symmetric. -/
theorem PlacedGateDisjoint.symm {n : ℕ} {g₁ g₂ : PlacedGate n}
    (h : PlacedGateDisjoint g₁ g₂) : PlacedGateDisjoint g₂ g₁ :=
  fun i j hij => h j i hij.symm

/-- Wire-disjoint placed gates commute as unitary matrices. -/
theorem PlacedGate.matrix_comm_of_disjoint {n : ℕ} {g₁ g₂ : PlacedGate n}
    (hd : PlacedGateDisjoint g₁ g₂) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  apply Subtype.ext
  ext y x
  change ((g₁.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      (g₂.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) y x =
    ((g₂.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      (g₁.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL :
      ∑ z : Fin n → Bool,
        (g₁.matrix : Matrix _ _ ℂ) y z * (g₂.matrix : Matrix _ _ ℂ) z x =
      if ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j then
        (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires) *
          (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires)
      else 0 := by
    by_cases hoff : ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j
    · rw [ite_eq_left hoff]
      let z₀ : Fin n → Bool := glue g₂.wires (y ∘ g₂.wires) x
      rw [Finset.sum_eq_single z₀]
      · have h1 : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z₀ j := by
          intro j hj1
          dsimp only [z₀]
          by_cases hj2 : ∃ i, g₂.wires i = j
          · rcases hj2 with ⟨i, rfl⟩
            simp [glue_apply_emb]
          · rw [glue_of_not _ _ _ (fun i hi => hj2 ⟨i, hi⟩)]
            exact hoff j hj1 hj2
        have h2 : ∀ j, (¬∃ i, g₂.wires i = j) → z₀ j = x j := by
          intro j hj2
          exact glue_of_not _ _ _ (fun i hi => hj2 ⟨i, hi⟩)
        have hz1 : z₀ ∘ g₁.wires = x ∘ g₁.wires := by
          ext i
          exact glue_of_not _ _ _ (fun k hk => hd i k hk.symm)
        have hz2 : z₀ ∘ g₂.wires = y ∘ g₂.wires := glue_comp _ _ _
        rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply,
          ite_eq_left h1, ite_eq_left h2, hz1, hz2]
      · intro z _ hne
        rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
        by_cases h1 : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z j
        · by_cases h2 : ∀ j, (¬∃ i, g₂.wires i = j) → z j = x j
          · exfalso; apply hne; ext j
            dsimp only [z₀]
            by_cases hj2 : ∃ i, g₂.wires i = j
            · rcases hj2 with ⟨i, rfl⟩
              rw [glue_apply_emb]
              exact (h1 (g₂.wires i) (by rintro ⟨k, hk⟩; exact hd k i hk)).symm
            · rw [glue_of_not _ _ _ (fun i hi => hj2 ⟨i, hi⟩)]
              exact h2 j hj2
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      · intro hz; exact (hz (Finset.mem_univ z₀)).elim
    · rw [ite_eq_right hoff]
      apply Finset.sum_eq_zero
      intro z _
      rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
      by_cases h1 : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z j
      · by_cases h2 : ∀ j, (¬∃ i, g₂.wires i = j) → z j = x j
        · exfalso; exact hoff (fun j hj1 hj2 => (h1 j hj1).trans (h2 j hj2))
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  have hR :
      ∑ z : Fin n → Bool,
        (g₂.matrix : Matrix _ _ ℂ) y z * (g₁.matrix : Matrix _ _ ℂ) z x =
      if ∀ j, (¬∃ i, g₂.wires i = j) → (¬∃ i, g₁.wires i = j) → y j = x j then
        (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires) *
          (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires)
      else 0 := by
    by_cases hoff : ∀ j, (¬∃ i, g₂.wires i = j) → (¬∃ i, g₁.wires i = j) → y j = x j
    · rw [ite_eq_left hoff]
      let z₀ : Fin n → Bool := glue g₁.wires (y ∘ g₁.wires) x
      rw [Finset.sum_eq_single z₀]
      · have h2 : ∀ j, (¬∃ i, g₂.wires i = j) → y j = z₀ j := by
          intro j hj2
          dsimp only [z₀]
          by_cases hj1 : ∃ i, g₁.wires i = j
          · rcases hj1 with ⟨i, rfl⟩
            simp [glue_apply_emb]
          · rw [glue_of_not _ _ _ (fun i hi => hj1 ⟨i, hi⟩)]
            exact hoff j hj2 hj1
        have h1 : ∀ j, (¬∃ i, g₁.wires i = j) → z₀ j = x j := by
          intro j hj1
          exact glue_of_not _ _ _ (fun i hi => hj1 ⟨i, hi⟩)
        have hz2 : z₀ ∘ g₂.wires = x ∘ g₂.wires := by
          ext i
          exact glue_of_not _ _ _ (fun k hk => hd k i hk)
        have hz1 : z₀ ∘ g₁.wires = y ∘ g₁.wires := glue_comp _ _ _
        rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply,
          ite_eq_left h2, ite_eq_left h1, hz2, hz1]
      · intro z _ hne
        rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
        by_cases h2 : ∀ j, (¬∃ i, g₂.wires i = j) → y j = z j
        · by_cases h1 : ∀ j, (¬∃ i, g₁.wires i = j) → z j = x j
          · exfalso; apply hne; ext j
            dsimp only [z₀]
            by_cases hj1 : ∃ i, g₁.wires i = j
            · rcases hj1 with ⟨i, rfl⟩
              rw [glue_apply_emb]
              exact (h2 (g₁.wires i) (by rintro ⟨k, hk⟩; exact hd i k hk.symm)).symm
            · rw [glue_of_not _ _ _ (fun i hi => hj1 ⟨i, hi⟩)]
              exact h1 j hj1
          · rw [ite_eq_right h1, mul_zero]
        · rw [ite_eq_right h2, zero_mul]
      · intro hz; exact (hz (Finset.mem_univ z₀)).elim
    · rw [ite_eq_right hoff]
      apply Finset.sum_eq_zero
      intro z _
      rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
      by_cases h2 : ∀ j, (¬∃ i, g₂.wires i = j) → y j = z j
      · by_cases h1 : ∀ j, (¬∃ i, g₁.wires i = j) → z j = x j
        · exfalso; exact hoff (fun j hj2 hj1 => (h2 j hj2).trans (h1 j hj1))
        · rw [ite_eq_right h1, mul_zero]
      · rw [ite_eq_right h2, zero_mul]
  rw [hL, hR]
  have hiff :
      (∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j) ↔
      (∀ j, (¬∃ i, g₂.wires i = j) → (¬∃ i, g₁.wires i = j) → y j = x j) :=
    ⟨fun h j h2 h1 => h j h1 h2, fun h j h1 h2 => h j h2 h1⟩
  by_cases h : ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), mul_comm]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Wire-disjointness of two `Circuit`s: every gate of `C` is wire-disjoint from every gate
of `D`. -/
def CircuitDisjoint {n : ℕ} (C D : Circuit n) : Prop :=
  ∀ g₁ ∈ C, ∀ g₂ ∈ D, PlacedGateDisjoint g₁ g₂

/-- Wire-disjoint circuits commute as unitary matrices. -/
theorem Circuit.matrix_comm_of_disjoint {n : ℕ} {C D : Circuit n}
    (h : CircuitDisjoint C D) :
    Circuit.matrix C * Circuit.matrix D = Circuit.matrix D * Circuit.matrix C := by
  induction C with
  | nil => simp [Circuit.matrix_nil]
  | cons g C ih =>
    have hCD : CircuitDisjoint C D :=
      fun g₁ hg₁ g₂ hg₂ => h g₁ (List.mem_cons_of_mem g hg₁) g₂ hg₂
    have hgD : ∀ g₂ ∈ D, PlacedGateDisjoint g g₂ :=
      fun g₂ hg₂ => h g (List.mem_cons_self ..) g₂ hg₂
    have hgmat : g.matrix * Circuit.matrix D = Circuit.matrix D * g.matrix := by
      clear ih hCD h
      induction D with
      | nil => simp [Circuit.matrix_nil]
      | cons d D ihD =>
        rw [Circuit.matrix_cons, ← mul_assoc,
          ihD (fun g₂ hg₂ => hgD g₂ (List.mem_cons_of_mem d hg₂)),
          mul_assoc, PlacedGate.matrix_comm_of_disjoint (hgD d (List.mem_cons_self ..)),
          ← mul_assoc]
    rw [Circuit.matrix_cons, mul_assoc, hgmat, ← mul_assoc, ih hCD, mul_assoc]

/-! ### Parallel gate layers and layered quantum circuits -/

/-- A parallel layer of pairwise wire-disjoint primitive (`arity ≤ 3`) quantum gates. -/
structure GateLayer (n : ℕ) where
  /-- The primitive gates executed simultaneously in this layer. -/
  gates : List (PlacedGate n)
  /-- Every gate in the layer is a primitive gate on at most `3` qubits. -/
  arity_le : ∀ g ∈ gates, g.arity ≤ 3
  /-- Gates in the layer act on pairwise disjoint qubits. -/
  disjoint : gates.Pairwise PlacedGateDisjoint

/-- A quantum circuit decomposed into parallel layers of primitive gates. -/
structure LayeredCircuit (n : ℕ) where
  /-- The sequential list of parallel gate layers. -/
  layers : List (GateLayer n)

namespace GateLayer

/-- The empty parallel layer. -/
def empty (n : ℕ) : GateLayer n :=
  ⟨[], by simp, List.Pairwise.nil⟩

/-- A single-gate parallel layer. -/
def single {n : ℕ} (g : PlacedGate n) (hg : g.arity ≤ 3) : GateLayer n :=
  ⟨[g], by simpa using hg, List.pairwise_singleton _ _⟩

/-- Merge two mutually wire-disjoint layers into a single parallel layer. -/
def merge {n : ℕ} (L₁ L₂ : GateLayer n) (hd : CircuitDisjoint L₁.gates L₂.gates) : GateLayer n :=
  ⟨L₁.gates ++ L₂.gates,
    fun g hg => by
      rcases List.mem_append.mp hg with h1 | h2
      · exact L₁.arity_le g h1
      · exact L₂.arity_le g h2,
    List.pairwise_append.mpr ⟨L₁.disjoint, L₂.disjoint, hd⟩⟩

/-- Adjoint (reverse-and-invert) of a parallel layer. -/
noncomputable def adjoint {n : ℕ} (L : GateLayer n) : GateLayer n :=
  ⟨L.gates.reverse.map placedAdjoint,
    fun g hg => by
      rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
      exact L.arity_le g' (List.mem_reverse.mp hg'),
    by
      rw [List.pairwise_map]
      have hrev : L.gates.reverse.Pairwise PlacedGateDisjoint :=
        List.pairwise_reverse.mpr (L.disjoint.imp fun h => h.symm)
      exact hrev.imp fun h => h⟩

/-- Wire remapping of a parallel layer along an embedding `e : Fin m ↪ Fin N`. -/
def mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (L : GateLayer m) : GateLayer N :=
  ⟨L.gates.map (PlacedGate.mapWires e),
    fun g hg => by
      rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
      exact L.arity_le g' hg',
    by
      rw [List.pairwise_map]
      exact L.disjoint.imp fun h i j hij => h i j (e.injective hij)⟩

/-- Unitary matrix of a single parallel layer. -/
noncomputable def matrix {n : ℕ} (L : GateLayer n) : unitaryGroup (Fin n → Bool) ℂ :=
  Circuit.matrix L.gates

/-- The unitary of `L.adjoint` is `L.matrix⁻¹`. -/
theorem matrix_adjoint {n : ℕ} (L : GateLayer n) :
    L.adjoint.matrix = L.matrix⁻¹ := by
  have aux : ∀ gs : List (PlacedGate n),
      Circuit.matrix (gs.reverse.map placedAdjoint) = (Circuit.matrix gs)⁻¹ := by
    intro gs
    induction gs with
    | nil => simp [Circuit.matrix_nil]
    | cons g gs ih =>
      rw [List.reverse_cons, List.map_append, List.map_singleton, Circuit.matrix_append,
        Circuit.matrix_cons (g := placedAdjoint g), Circuit.matrix_nil, one_mul,
        matrix_placedAdjoint, ih, Circuit.matrix_cons (g := g), _root_.mul_inv_rev]
  exact aux L.gates

end GateLayer

namespace LayeredCircuit

/-- Flatten a layered circuit into a `Cslib.Quantum.Circuit n`. -/
def toCircuit {n : ℕ} (C : LayeredCircuit n) : Circuit n :=
  C.layers.flatMap GateLayer.gates

/-- Circuit depth: the number of parallel layers. -/
def depth {n : ℕ} (C : LayeredCircuit n) : ℕ :=
  C.layers.length

/-- Circuit size: the total number of primitive gates. -/
def size {n : ℕ} (C : LayeredCircuit n) : ℕ :=
  C.toCircuit.length

/-- Every gate in a layered circuit has arity at most `3`. -/
theorem arity_le {n : ℕ} (C : LayeredCircuit n) {g : PlacedGate n} (hg : g ∈ C.toCircuit) :
    g.arity ≤ 3 := by
  rcases List.mem_flatMap.mp hg with ⟨L, _, hL⟩
  exact L.arity_le g hL

/-- Unitary matrix realized by a layered circuit. -/
noncomputable def matrix {n : ℕ} (C : LayeredCircuit n) : unitaryGroup (Fin n → Bool) ℂ :=
  Circuit.matrix C.toCircuit

/-- `C.matrix` equals `Circuit.matrix C.toCircuit`. -/
theorem matrix_eq_circuit_matrix {n : ℕ} (C : LayeredCircuit n) :
    C.matrix = Circuit.matrix C.toCircuit := by
  rfl

/-- Linear isometric action of a layered circuit on `Qubits n`. -/
noncomputable def eval {n : ℕ} (C : LayeredCircuit n) : Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  Circuit.eval C.toCircuit

/-- `C.eval ψ` equals `Circuit.eval C.toCircuit ψ`. -/
theorem eval_eq_circuit_eval {n : ℕ} (C : LayeredCircuit n) (ψ : Qubits n) :
    C.eval ψ = Circuit.eval C.toCircuit ψ := by
  rfl

/-- Evaluating a layered circuit on a ket reads off the corresponding column of `C.matrix`. -/
theorem eval_ket_apply {n : ℕ} (C : LayeredCircuit n) (x y : Fin n → Bool) :
    (C.eval (ket x)).ofLp y = (C.matrix : Matrix _ _ ℂ) y x :=
  Circuit.eval_ket_apply C.toCircuit x y

/-- The empty layered circuit (depth 0, size 0). -/
def empty (n : ℕ) : LayeredCircuit n :=
  ⟨[]⟩

@[simp] theorem depth_empty (n : ℕ) : (empty n).depth = 0 := by rfl
@[simp] theorem size_empty (n : ℕ) : (empty n).size = 0 := by rfl
@[simp] theorem toCircuit_empty (n : ℕ) : (empty n).toCircuit = [] := by rfl
@[simp] theorem matrix_empty (n : ℕ) : (empty n).matrix = 1 := Circuit.matrix_nil
@[simp] theorem eval_empty (n : ℕ) (ψ : Qubits n) : (empty n).eval ψ = ψ := Circuit.eval_nil ψ

/-- A single-layer circuit from one `GateLayer`. -/
def ofLayer {n : ℕ} (L : GateLayer n) : LayeredCircuit n :=
  ⟨[L]⟩

@[simp] theorem depth_ofLayer {n : ℕ} (L : GateLayer n) : (ofLayer L).depth = 1 := by rfl
@[simp] theorem size_ofLayer {n : ℕ} (L : GateLayer n) : (ofLayer L).size = L.gates.length := by
  simp [ofLayer, size, toCircuit]
@[simp] theorem toCircuit_ofLayer {n : ℕ} (L : GateLayer n) :
    (ofLayer L).toCircuit = L.gates := by
  simp [ofLayer, toCircuit]
@[simp] theorem matrix_ofLayer {n : ℕ} (L : GateLayer n) : (ofLayer L).matrix = L.matrix := by
  simp [matrix, GateLayer.matrix]

/-- A depth-1, size-1 circuit containing a single primitive gate. -/
def single {n : ℕ} (g : PlacedGate n) (hg : g.arity ≤ 3) : LayeredCircuit n :=
  ofLayer (GateLayer.single g hg)

@[simp] theorem depth_single {n : ℕ} (g : PlacedGate n) (hg : g.arity ≤ 3) :
    (single g hg).depth = 1 := by rfl

@[simp] theorem size_single {n : ℕ} (g : PlacedGate n) (hg : g.arity ≤ 3) :
    (single g hg).size = 1 := by rfl

@[simp] theorem matrix_single {n : ℕ} (g : PlacedGate n) (hg : g.arity ≤ 3) :
    (single g hg).matrix = g.matrix := by
  simp [single, matrix_ofLayer, GateLayer.matrix, GateLayer.single, Circuit.matrix_cons,
    Circuit.matrix_nil]

@[simp] theorem eval_single {n : ℕ} (g : PlacedGate n) (hg : g.arity ≤ 3) (ψ : Qubits n) :
    (single g hg).eval ψ = g.eval ψ := by
  simp [eval, single, GateLayer.single, Circuit.eval_cons, Circuit.eval_nil]

/-- Sequential composition of two layered circuits (`C` applied first, then `D`). -/
def append {n : ℕ} (C D : LayeredCircuit n) : LayeredCircuit n :=
  ⟨C.layers ++ D.layers⟩

@[simp] theorem depth_append {n : ℕ} (C D : LayeredCircuit n) :
    (C.append D).depth = C.depth + D.depth :=
  List.length_append

@[simp] theorem toCircuit_append {n : ℕ} (C D : LayeredCircuit n) :
    (C.append D).toCircuit = C.toCircuit ++ D.toCircuit :=
  List.flatMap_append

@[simp] theorem size_append {n : ℕ} (C D : LayeredCircuit n) :
    (C.append D).size = C.size + D.size := by
  simp [size, toCircuit_append]

@[simp] theorem matrix_append {n : ℕ} (C D : LayeredCircuit n) :
    (C.append D).matrix = D.matrix * C.matrix := by
  simp [matrix, toCircuit_append, Circuit.matrix_append]

@[simp] theorem eval_append {n : ℕ} (C D : LayeredCircuit n) (ψ : Qubits n) :
    (C.append D).eval ψ = D.eval (C.eval ψ) := by
  simp [eval, toCircuit_append, Circuit.eval_append]

/-- Sequential composition of a list of layered circuits. -/
def concat {n : ℕ} : List (LayeredCircuit n) → LayeredCircuit n
  | [] => empty n
  | C :: Cs => C.append (concat Cs)

@[simp] theorem concat_nil (n : ℕ) : concat ([] : List (LayeredCircuit n)) = empty n := by rfl
@[simp] theorem concat_cons {n : ℕ} (C : LayeredCircuit n) (Cs : List (LayeredCircuit n)) :
    concat (C :: Cs) = C.append (concat Cs) := by rfl

/-- Depth of a sequential concatenation equals the sum of depths. -/
theorem depth_concat {n : ℕ} (Cs : List (LayeredCircuit n)) :
    (concat Cs).depth = (Cs.map depth).sum := by
  induction Cs with
  | nil => simp
  | cons C Cs ih => simp [ih]

/-- Size of a sequential concatenation equals the sum of sizes. -/
theorem size_concat {n : ℕ} (Cs : List (LayeredCircuit n)) :
    (concat Cs).size = (Cs.map size).sum := by
  induction Cs with
  | nil => simp
  | cons C Cs ih => simp [ih]

/-- Adjoint (inverse) of a layered circuit, preserving depth and size. -/
noncomputable def adjoint {n : ℕ} (C : LayeredCircuit n) : LayeredCircuit n :=
  ⟨C.layers.reverse.map GateLayer.adjoint⟩

@[simp] theorem depth_adjoint {n : ℕ} (C : LayeredCircuit n) :
    C.adjoint.depth = C.depth := by
  simp [adjoint, depth]

@[simp] theorem size_adjoint {n : ℕ} (C : LayeredCircuit n) :
    C.adjoint.size = C.size := by
  have aux : ∀ ls : List (GateLayer n),
      ((ls.reverse.map GateLayer.adjoint).flatMap GateLayer.gates).length =
        (ls.flatMap GateLayer.gates).length := by
    intro ls
    induction ls with
    | nil => simp
    | cons L ls ih =>
      rw [List.reverse_cons, List.map_append, List.map_singleton, List.flatMap_append,
        List.flatMap_singleton, List.flatMap_cons, List.length_append, List.length_append, ih]
      simp [GateLayer.adjoint, add_comm]
  exact aux C.layers

/-- The unitary matrix of `C.adjoint` is `C.matrix⁻¹`. -/
@[simp] theorem matrix_adjoint {n : ℕ} (C : LayeredCircuit n) :
    C.adjoint.matrix = C.matrix⁻¹ := by
  have aux : ∀ ls : List (GateLayer n),
      Circuit.matrix ((ls.reverse.map GateLayer.adjoint).flatMap GateLayer.gates) =
        (Circuit.matrix (ls.flatMap GateLayer.gates))⁻¹ := by
    intro ls
    induction ls with
    | nil => simp [Circuit.matrix_nil]
    | cons L ls ih =>
      rw [List.reverse_cons, List.map_append, List.map_singleton, List.flatMap_append,
        List.flatMap_singleton, List.flatMap_cons, Circuit.matrix_append, Circuit.matrix_append,
        _root_.mul_inv_rev, ih]
      exact congrArg (· * _) L.matrix_adjoint
  exact aux C.layers

/-- `C.adjoint` inverts `C.eval`. -/
@[simp] theorem eval_adjoint_eval {n : ℕ} (C : LayeredCircuit n) (ψ : Qubits n) :
    C.adjoint.eval (C.eval ψ) = ψ := by
  rw [← eval_append]
  have h : (C.append C.adjoint).matrix = 1 := by simp
  change unitaryEquiv (C.append C.adjoint).matrix ψ = ψ
  rw [h, unitaryEquiv_one]

/-- `C.eval` inverts `C.adjoint.eval`. -/
@[simp] theorem eval_eval_adjoint {n : ℕ} (C : LayeredCircuit n) (ψ : Qubits n) :
    C.eval (C.adjoint.eval ψ) = ψ := by
  rw [← eval_append]
  have h : (C.adjoint.append C).matrix = 1 := by simp
  change unitaryEquiv (C.adjoint.append C).matrix ψ = ψ
  rw [h, unitaryEquiv_one]

/-- Wire remapping of a layered circuit along `e : Fin m ↪ Fin N`. -/
def mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m) : LayeredCircuit N :=
  ⟨C.layers.map (GateLayer.mapWires e)⟩

@[simp] theorem depth_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m) :
    (C.mapWires e).depth = C.depth := by
  simp [mapWires, depth]

/-- Flattening commutes with wire remapping. -/
theorem toCircuit_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m) :
    (C.mapWires e).toCircuit = Circuit.mapWires e C.toCircuit := by
  have aux : ∀ ls : List (GateLayer m),
      (ls.map (GateLayer.mapWires e)).flatMap GateLayer.gates =
        (ls.flatMap GateLayer.gates).map (PlacedGate.mapWires e) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons L ls ih =>
      rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, ih]
      rfl
  exact aux C.layers

@[simp] theorem size_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m) :
    (C.mapWires e).size = C.size := by
  simp [size, toCircuit_mapWires, Circuit.mapWires]

/-- Matrix entries of `C.mapWires e`. -/
theorem matrix_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m)
    (y x : Fin N → Bool) :
    ((C.mapWires e).matrix : Matrix _ _ ℂ) y x =
      if AgreeOff e y x then (C.matrix : Matrix _ _ ℂ) (y ∘ e) (x ∘ e) else 0 := by
  simpa [matrix, toCircuit_mapWires] using Circuit.matrix_mapWires e C.toCircuit y x

/-- Action of `C.mapWires e` on a basis ket `|x⟩` when `C` maps `|x ∘ e⟩` to `|f⟩`. -/
theorem eval_mapWires_ket_of_eval_ket {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m)
    (x : Fin N → Bool) (z : Fin m → Bool) (h : C.eval (ket (x ∘ e)) = ket z) :
    (C.mapWires e).eval (ket x) = ket (glue e z x) := by
  ext y
  rw [eval, Circuit.eval_ket_apply, ← matrix, matrix_mapWires, ket_apply]
  have hmat : ∀ w : Fin m → Bool, (C.matrix : Matrix _ _ ℂ) w (x ∘ e) = if w = z then 1 else 0 := by
    intro w
    have := congrArg (fun ψ : Qubits m => ψ.ofLp w) h
    simpa [eval, Circuit.eval_ket_apply, matrix, ket_apply] using this
  by_cases ha : AgreeOff e y x
  · rw [ite_eq_left ha, hmat (y ∘ e)]
    have hiff : y ∘ e = z ↔ y = glue e z x := by
      constructor
      · intro heq; rw [← heq, glue_comp_of_agreeOff ha]
      · intro hy; rw [hy, glue_comp]
    simp [hiff]
  · rw [ite_eq_right ha]
    have hne : y ≠ glue e z x := fun hy => ha (hy ▸ agreeOff_glue e z x)
    simp [hne]

/-- Parallel composition helper on lists of mutually wire-disjoint gate layers. -/
private def zipLayers {n : ℕ} :
    (ls₁ ls₂ : List (GateLayer n)) →
    (∀ L₁ ∈ ls₁, ∀ L₂ ∈ ls₂, CircuitDisjoint L₁.gates L₂.gates) →
    List (GateLayer n)
  | [], ls₂, _ => ls₂
  | ls₁, [], _ => ls₁
  | L₁ :: ls₁, L₂ :: ls₂, hd =>
    L₁.merge L₂ (hd L₁ (List.mem_cons_self ..) L₂ (List.mem_cons_self ..)) ::
      zipLayers ls₁ ls₂ (fun A hA B hB =>
        hd A (List.mem_cons_of_mem _ hA) B (List.mem_cons_of_mem _ hB))

private theorem length_zipLayers {n : ℕ} (ls₁ ls₂ : List (GateLayer n))
    (hd : ∀ L₁ ∈ ls₁, ∀ L₂ ∈ ls₂, CircuitDisjoint L₁.gates L₂.gates) :
    (zipLayers ls₁ ls₂ hd).length = max ls₁.length ls₂.length := by
  induction ls₁ generalizing ls₂ with
  | nil => simp [zipLayers]
  | cons L₁ ls₁ ih =>
    cases ls₂ with
    | nil => simp [zipLayers]
    | cons L₂ ls₂ =>
      simp [zipLayers, ih, Nat.succ_max_succ]

private theorem size_zipLayers {n : ℕ} (ls₁ ls₂ : List (GateLayer n))
    (hd : ∀ L₁ ∈ ls₁, ∀ L₂ ∈ ls₂, CircuitDisjoint L₁.gates L₂.gates) :
    ((zipLayers ls₁ ls₂ hd).flatMap GateLayer.gates).length =
      (ls₁.flatMap GateLayer.gates).length + (ls₂.flatMap GateLayer.gates).length := by
  induction ls₁ generalizing ls₂ with
  | nil => simp [zipLayers]
  | cons L₁ ls₁ ih =>
    cases ls₂ with
    | nil => simp [zipLayers]
    | cons L₂ ls₂ =>
      simp only [zipLayers, List.flatMap_cons, GateLayer.merge, List.length_append]
      rw [ih]
      omega

private theorem matrix_zipLayers {n : ℕ} (ls₁ ls₂ : List (GateLayer n))
    (hd : ∀ L₁ ∈ ls₁, ∀ L₂ ∈ ls₂, CircuitDisjoint L₁.gates L₂.gates) :
    Circuit.matrix ((zipLayers ls₁ ls₂ hd).flatMap GateLayer.gates) =
      Circuit.matrix (ls₂.flatMap GateLayer.gates) *
        Circuit.matrix (ls₁.flatMap GateLayer.gates) := by
  induction ls₁ generalizing ls₂ with
  | nil => simp [zipLayers, Circuit.matrix_nil]
  | cons L₁ ls₁ ih =>
    cases ls₂ with
    | nil => simp [zipLayers, Circuit.matrix_nil]
    | cons L₂ ls₂ =>
      simp only [zipLayers, List.flatMap_cons, GateLayer.merge]
      rw [Circuit.matrix_append, Circuit.matrix_append, Circuit.matrix_append,
        Circuit.matrix_append, ih]
      have hcomm : Circuit.matrix (ls₁.flatMap GateLayer.gates) * Circuit.matrix L₂.gates =
          Circuit.matrix L₂.gates * Circuit.matrix (ls₁.flatMap GateLayer.gates) := by
        apply Circuit.matrix_comm_of_disjoint
        intro g₁ hg₁ g₂ hg₂
        rcases List.mem_flatMap.mp hg₁ with ⟨A, hA, hgA⟩
        exact hd A (List.mem_cons_of_mem _ hA) L₂ (List.mem_cons_self ..) g₁ hgA g₂ hg₂
      calc
        Circuit.matrix (ls₂.flatMap GateLayer.gates) *
            Circuit.matrix (ls₁.flatMap GateLayer.gates) *
            (Circuit.matrix L₂.gates * Circuit.matrix L₁.gates)
          = Circuit.matrix (ls₂.flatMap GateLayer.gates) *
              (Circuit.matrix (ls₁.flatMap GateLayer.gates) * Circuit.matrix L₂.gates) *
              Circuit.matrix L₁.gates := by group
        _ = Circuit.matrix (ls₂.flatMap GateLayer.gates) *
              (Circuit.matrix L₂.gates * Circuit.matrix (ls₁.flatMap GateLayer.gates)) *
              Circuit.matrix L₁.gates := by rw [hcomm]
        _ = Circuit.matrix (ls₂.flatMap GateLayer.gates) * Circuit.matrix L₂.gates *
              (Circuit.matrix (ls₁.flatMap GateLayer.gates) * Circuit.matrix L₁.gates) := by group

/-- Wire-disjointness of two layered circuits. -/
def DisjointWires {n : ℕ} (C D : LayeredCircuit n) : Prop :=
  CircuitDisjoint C.toCircuit D.toCircuit

/-- Parallel execution of two wire-disjoint layered circuits in depth `max C.depth D.depth`. -/
def parallel {n : ℕ} (C D : LayeredCircuit n) (hd : DisjointWires C D) : LayeredCircuit n :=
  ⟨zipLayers C.layers D.layers (fun L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂ =>
    hd g₁ (List.mem_flatMap.mpr ⟨L₁, hL₁, hg₁⟩) g₂ (List.mem_flatMap.mpr ⟨L₂, hL₂, hg₂⟩))⟩

/-- Parallel composition has depth `max C.depth D.depth`. -/
@[simp] theorem depth_parallel {n : ℕ} (C D : LayeredCircuit n) (hd : DisjointWires C D) :
    (C.parallel D hd).depth = max C.depth D.depth :=
  length_zipLayers _ _ _

/-- Parallel composition has size `C.size + D.size`. -/
@[simp] theorem size_parallel {n : ℕ} (C D : LayeredCircuit n) (hd : DisjointWires C D) :
    (C.parallel D hd).size = C.size + D.size :=
  size_zipLayers _ _ _

/-- Parallel composition realizes the product unitary `D.matrix * C.matrix`. -/
@[simp] theorem matrix_parallel {n : ℕ} (C D : LayeredCircuit n) (hd : DisjointWires C D) :
    (C.parallel D hd).matrix = D.matrix * C.matrix :=
  matrix_zipLayers _ _ _

/-- Parallel composition acts sequentially on states (`D.eval (C.eval ψ)`). -/
@[simp] theorem eval_parallel {n : ℕ} (C D : LayeredCircuit n) (hd : DisjointWires C D)
    (ψ : Qubits n) :
    (C.parallel D hd).eval ψ = D.eval (C.eval ψ) := by
  change unitaryEquiv (C.parallel D hd).matrix ψ = _
  rw [matrix_parallel, unitaryEquiv_mul]
  rfl

/-- Every gate in `C.parallel D` belongs to either `C` or `D`. -/
theorem mem_toCircuit_parallel {n : ℕ} (C D : LayeredCircuit n) (hd : DisjointWires C D)
    {g : PlacedGate n} (hg : g ∈ (C.parallel D hd).toCircuit) :
    g ∈ C.toCircuit ∨ g ∈ D.toCircuit := by
  have aux : ∀ (ls₁ ls₂ : List (GateLayer n))
      (h : ∀ L₁ ∈ ls₁, ∀ L₂ ∈ ls₂, CircuitDisjoint L₁.gates L₂.gates),
      g ∈ (zipLayers ls₁ ls₂ h).flatMap GateLayer.gates →
      g ∈ ls₁.flatMap GateLayer.gates ∨ g ∈ ls₂.flatMap GateLayer.gates := by
    intro ls₁
    induction ls₁ with
    | nil => intro ls₂ _ hg; exact Or.inr hg
    | cons L₁ ls₁ ih =>
      intro ls₂ h hg
      cases ls₂ with
      | nil => exact Or.inl hg
      | cons L₂ ls₂ =>
        simp only [zipLayers, List.flatMap_cons, GateLayer.merge, List.mem_append] at hg
        rcases hg with (h1 | h2) | hrest
        · exact Or.inl (List.mem_append.mpr (Or.inl h1))
        · exact Or.inr (List.mem_append.mpr (Or.inl h2))
        · rcases ih ls₂ _ hrest with h1 | h2
          · exact Or.inl (List.mem_append.mpr (Or.inr h1))
          · exact Or.inr (List.mem_append.mpr (Or.inr h2))
  exact aux C.layers D.layers _ hg

private def parallelListAux {n : ℕ} :
    (cs : List (LayeredCircuit n)) → cs.Pairwise DisjointWires →
    { R : LayeredCircuit n // ∀ g ∈ R.toCircuit, ∃ D ∈ cs, g ∈ D.toCircuit }
  | [], _ => ⟨empty n, fun _ hg => by cases hg⟩
  | C :: cs, h =>
    let rest := parallelListAux cs (List.pairwise_cons.mp h).2
    have hdisj : DisjointWires C rest.1 := by
      intro g₁ hg₁ g₂ hg₂
      rcases rest.2 g₂ hg₂ with ⟨D, hD, hgD⟩
      exact (List.pairwise_cons.mp h).1 D hD g₁ hg₁ g₂ hgD
    ⟨C.parallel rest.1 hdisj, fun g hg => by
      rcases mem_toCircuit_parallel C rest.1 hdisj hg with hC | hrest
      · exact ⟨C, List.mem_cons_self .., hC⟩
      · rcases rest.2 g hrest with ⟨D, hD, hgD⟩
        exact ⟨D, List.mem_cons_of_mem _ hD, hgD⟩⟩

/-- Parallel composition of a pairwise wire-disjoint list of layered circuits. -/
def parallelList {n : ℕ} (cs : List (LayeredCircuit n)) (h : cs.Pairwise DisjointWires) :
    LayeredCircuit n :=
  (parallelListAux cs h).1

private theorem parallelList_disjoint_head {n : ℕ} (C : LayeredCircuit n)
    (cs : List (LayeredCircuit n)) (h : (C :: cs).Pairwise DisjointWires) :
    DisjointWires C (parallelListAux cs (List.pairwise_cons.mp h).2).1 := by
  intro g₁ hg₁ g₂ hg₂
  rcases (parallelListAux cs (List.pairwise_cons.mp h).2).2 g₂ hg₂ with ⟨D, hD, hgD⟩
  exact (List.pairwise_cons.mp h).1 D hD g₁ hg₁ g₂ hgD

/-- Depth of `parallelList` is bounded by any common upper bound `d`. -/
theorem depth_parallelList_le {n : ℕ} (cs : List (LayeredCircuit n))
    (h : cs.Pairwise DisjointWires) (d : ℕ) (hd : ∀ C ∈ cs, C.depth ≤ d) :
    (parallelList cs h).depth ≤ d := by
  induction cs with
  | nil => simp [parallelList, parallelListAux]
  | cons C cs ih =>
    have hcons : (parallelList (C :: cs) h).depth =
        max C.depth (parallelList cs (List.pairwise_cons.mp h).2).depth :=
      depth_parallel C _ (parallelList_disjoint_head C cs h)
    rw [hcons]
    exact max_le (hd C (List.mem_cons_self ..))
      (ih _ (fun D hD => hd D (List.mem_cons_of_mem _ hD)))

/-- Size of `parallelList` equals the sum of sizes. -/
theorem size_parallelList {n : ℕ} (cs : List (LayeredCircuit n))
    (h : cs.Pairwise DisjointWires) :
    (parallelList cs h).size = (cs.map size).sum := by
  induction cs with
  | nil => simp [parallelList, parallelListAux]
  | cons C cs ih =>
    have hcons : (parallelList (C :: cs) h).size =
        C.size + (parallelList cs (List.pairwise_cons.mp h).2).size :=
      size_parallel C _ (parallelList_disjoint_head C cs h)
    rw [hcons, List.map_cons, List.sum_cons]
    exact congrArg (C.size + ·) (ih _)

/-- Every gate of `parallelList cs` comes from some circuit in `cs`. -/
theorem mem_toCircuit_parallelList {n : ℕ} (cs : List (LayeredCircuit n))
    (h : cs.Pairwise DisjointWires) {g : PlacedGate n} (hg : g ∈ (parallelList cs h).toCircuit) :
    ∃ C ∈ cs, g ∈ C.toCircuit :=
  (parallelListAux cs h).2 g hg

/-- Matrix of `parallelList (C :: cs)` factors as `(parallelList cs).matrix * C.matrix`. -/
theorem matrix_parallelList_cons {n : ℕ} (C : LayeredCircuit n) (cs : List (LayeredCircuit n))
    (h : (C :: cs).Pairwise DisjointWires) :
    (parallelList (C :: cs) h).matrix =
      (parallelList cs (List.pairwise_cons.mp h).2).matrix * C.matrix :=
  matrix_parallel C _ (parallelList_disjoint_head C cs h)

/-- `eval` of `parallelList (C :: cs)` applies `C` then `parallelList cs`. -/
theorem eval_parallelList_cons {n : ℕ} (C : LayeredCircuit n) (cs : List (LayeredCircuit n))
    (h : (C :: cs).Pairwise DisjointWires) (ψ : Qubits n) :
    (parallelList (C :: cs) h).eval ψ =
      (parallelList cs (List.pairwise_cons.mp h).2).eval (C.eval ψ) :=
  eval_parallel C _ (parallelList_disjoint_head C cs h) ψ

/-- Two `mapWires` circuits on disjoint wire embeddings are wire-disjoint. -/
theorem disjointWires_mapWires {m₁ m₂ N : ℕ} {e₁ : Fin m₁ ↪ Fin N} {e₂ : Fin m₂ ↪ Fin N}
    (h : ∀ i j, e₁ i ≠ e₂ j) (C₁ : LayeredCircuit m₁) (C₂ : LayeredCircuit m₂) :
    DisjointWires (C₁.mapWires e₁) (C₂.mapWires e₂) := by
  intro g₁ hg₁ g₂ hg₂ i j
  rw [toCircuit_mapWires, Circuit.mapWires] at hg₁ hg₂
  rcases List.mem_map.mp hg₁ with ⟨g₁', _, rfl⟩
  rcases List.mem_map.mp hg₂ with ⟨g₂', _, rfl⟩
  exact h (g₁'.wires i) (g₂'.wires j)

end LayeredCircuit

end Papers.arxiv_2603_16527
