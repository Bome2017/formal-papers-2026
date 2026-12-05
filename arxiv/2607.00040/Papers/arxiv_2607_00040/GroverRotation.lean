module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raffaele Sarno, "Quantum Amplitude
   Estimation in Gradient-Based Stochastic Optimization", arXiv:2607.00040,
   https://arxiv.org/abs/2607.00040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Hilbert Space Decomposition, QFT/Hadamard State Preparation, and Grover Rotation

This module formalizes Section 3.1, Section 3.2.1–3.2.3, and Lemma 3.1 (`lem:rotation`) of
Raffaele Sarno, *Quantum Amplitude Estimation in Gradient-Based Stochastic Optimization*
(`arXiv:2607.00040`):

* Orthogonal decomposition of a finite-dimensional quantum state space `EuclideanSpace ℂ κ` into
  bad and good subspaces (`main.tex:149-171`).
* First-register uniform superposition via `Cslib.Quantum.qft` (`main.tex:216-231`) and, for
  `M = 2^m`, via `m` single-qubit Hadamard gates (`Cslib.Quantum.Gate.hadamard`).
* Reflection unitaries `S₀`, `S_{ψ₁}`, the Grover operator `Q = -A S₀ A† S_{ψ₁}`
  (`main.tex:244-254`), its orthonormal eigenbasis `{|ψ₊⟩, |ψ₋⟩}` (`main.tex:255-275`), and
  **Lemma 3.1 (Amplitude amplification rotation)** (`lem:rotation`, `main.tex:277-313`).
* Concrete single-qubit rotation `ryGate` realizing any amplitude `a ∈ (0, 1)`.

## Main definitions

* `Papers.arxiv_2607_00040.badComponent`, `goodComponent`, `goodAmplitude`: orthogonal subspace
  decomposition and good-state probability `a = ⟨ψ₁ | ψ₁⟩`.
* `Papers.arxiv_2607_00040.qaeAngle`: rotation angle `θ = arcsin(√a)`.
* `Papers.arxiv_2607_00040.uniformState`, `hadamardLayer`: uniform superposition on `ZMod M` and
  on `m` qubits.
* `Papers.arxiv_2607_00040.phaseFlipZero`, `phaseFlipGood`, `groverOp`: reflections and Grover
  unitary `Q = -A S₀ A† S_{ψ₁}`.
* `Papers.arxiv_2607_00040.badUnit`, `goodUnit`, `groverEigenPlus`, `groverEigenMinus`:
  orthonormal 2D invariant subspace basis and `Q`-eigenbasis.
* `Papers.arxiv_2607_00040.ryGate`: single-qubit `Y`-rotation unitary realizing any amplitude.

## Main results

* `Papers.arxiv_2607_00040.unitaryEquiv_qft_ket_zero`: `F_M |0⟩ = uniformState M`.
* `Papers.arxiv_2607_00040.hadamardLayer_run_zero`: `H^{⊗ m} |0⟩^{⊗ m}` prepares the uniform
  superposition on `m` qubits.
* `Papers.arxiv_2607_00040.amplitude_amplification_rotation`: **Lemma 3.1** (`lem:rotation`),
  `Q^j A |0⟩ = sin((2j+1)θ) |u₁⟩ + cos((2j+1)θ) |u₀⟩`.
* `Papers.arxiv_2607_00040.unitaryEquiv_groverOp_eigenPlus`,
  `unitaryEquiv_groverOp_eigenMinus`, `statePrep_eq_eigenbasis`: eigendecomposition of `Q` and
  `A |0⟩`.
-/

public section

namespace Papers.arxiv_2607_00040

open Cslib.Quantum Matrix Finset
open scoped Real

section SubspaceDecomposition

variable {κ : Type*}

/-- Projection of a quantum state `ψ` onto the "bad" subspace `H₀` (`¬ good k`)
(`main.tex:154-165`). -/
noncomputable def badComponent (good : κ → Prop) [DecidablePred good]
    (ψ : EuclideanSpace ℂ κ) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 fun k => if good k then 0 else ψ.ofLp k

/-- Projection of a quantum state `ψ` onto the "good" subspace `H₁` (`good k`)
(`main.tex:156-165`). -/
noncomputable def goodComponent (good : κ → Prop) [DecidablePred good]
    (ψ : EuclideanSpace ℂ κ) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 fun k => if good k then ψ.ofLp k else 0

@[simp]
theorem badComponent_apply (good : κ → Prop) [DecidablePred good]
    (ψ : EuclideanSpace ℂ κ) (k : κ) :
    (badComponent good ψ).ofLp k = if good k then 0 else ψ.ofLp k := by
  rfl

@[simp]
theorem goodComponent_apply (good : κ → Prop) [DecidablePred good]
    (ψ : EuclideanSpace ℂ κ) (k : κ) :
    (goodComponent good ψ).ofLp k = if good k then ψ.ofLp k else 0 := by
  rfl

/-- Orthogonal decomposition `|ψ⟩ = |ψ₀⟩ + |ψ₁⟩` (`main.tex:162`). -/
theorem badComponent_add_goodComponent (good : κ → Prop) [DecidablePred good]
    (ψ : EuclideanSpace ℂ κ) :
    badComponent good ψ + goodComponent good ψ = ψ := by
  ext k
  by_cases h : good k <;> simp [h]

/-- Orthogonality of the bad and good components: `⟨ψ₀ | ψ₁⟩ = 0` (`main.tex:152-165`). -/
theorem inner_badComponent_goodComponent [Fintype κ] (good : κ → Prop) [DecidablePred good]
    (ψ : EuclideanSpace ℂ κ) :
    inner ℂ (badComponent good ψ) (goodComponent good ψ) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : good k <;> simp [h]

/-- Good-subspace probability amplitude `a = ⟨ψ₁ | ψ₁⟩ = ‖ψ₁‖²` (`main.tex:170`). -/
noncomputable def goodAmplitude [Fintype κ] (good : κ → Prop) [DecidablePred good]
    (ψ : EuclideanSpace ℂ κ) : ℝ :=
  ‖goodComponent good ψ‖ ^ 2

/-- `a = ⟨ψ₁ | ψ₁⟩` in `ℂ` (`main.tex:170`). -/
theorem goodAmplitude_eq_inner [Fintype κ] (good : κ → Prop) [DecidablePred good]
    (ψ : EuclideanSpace ℂ κ) :
    (goodAmplitude good ψ : ℂ) = inner ℂ (goodComponent good ψ) (goodComponent good ψ) := by
  rw [goodAmplitude, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- `goodAmplitude good ψ` equals the Born-rule probability `measureProb ψ {k | good k}`. -/
theorem goodAmplitude_eq_measureProb [Fintype κ] (good : κ → Prop) [DecidablePred good]
    (ψ : EuclideanSpace ℂ κ) :
    goodAmplitude good ψ = measureProb ψ (univ.filter good) := by
  rw [goodAmplitude, EuclideanSpace.norm_sq_eq, measureProb, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : good k <;> simp [h]

/-- Pythagorean decomposition `‖ψ₀‖² + a = ‖ψ‖²`. -/
theorem norm_badComponent_sq_add_goodAmplitude [Fintype κ] (good : κ → Prop) [DecidablePred good]
    (ψ : EuclideanSpace ℂ κ) :
    ‖badComponent good ψ‖ ^ 2 + goodAmplitude good ψ = ‖ψ‖ ^ 2 := by
  rw [goodAmplitude, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : good k <;> simp [h]

theorem goodAmplitude_nonneg [Fintype κ] (good : κ → Prop) [DecidablePred good]
    (ψ : EuclideanSpace ℂ κ) :
    0 ≤ goodAmplitude good ψ :=
  sq_nonneg _

theorem goodAmplitude_le_one [Fintype κ] (good : κ → Prop) [DecidablePred good]
    {ψ : EuclideanSpace ℂ κ} (hψ : ‖ψ‖ = 1) :
    goodAmplitude good ψ ≤ 1 := by
  have h := norm_badComponent_sq_add_goodAmplitude good ψ
  rw [hψ, one_pow] at h
  nlinarith [sq_nonneg ‖badComponent good ψ‖]

end SubspaceDecomposition

section AngleHelpers

/-- Grover rotation angle `θ = arcsin(√a)` (`main.tex:278`). -/
noncomputable def qaeAngle (a : ℝ) : ℝ :=
  Real.arcsin (Real.sqrt a)

theorem sin_qaeAngle {a : ℝ} (ha1 : a ≤ 1) :
    Real.sin (qaeAngle a) = Real.sqrt a := by
  unfold qaeAngle
  exact Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) (Real.sqrt_le_one.mpr ha1)

theorem cos_qaeAngle {a : ℝ} (ha0 : 0 ≤ a) :
    Real.cos (qaeAngle a) = Real.sqrt (1 - a) := by
  unfold qaeAngle
  rw [Real.cos_arcsin, Real.sq_sqrt ha0]

theorem qaeAngle_pos {a : ℝ} (ha0 : 0 < a) : 0 < qaeAngle a := by
  unfold qaeAngle
  exact Real.arcsin_pos.mpr (Real.sqrt_pos.mpr ha0)

theorem qaeAngle_lt_pi_div_two {a : ℝ} (ha1 : a < 1) : qaeAngle a < π / 2 := by
  unfold qaeAngle
  exact Real.arcsin_lt_pi_div_two.mpr (by rw [Real.sqrt_lt' (by norm_num)]; linarith)

theorem qaeAngle_mem_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    qaeAngle a ∈ Set.Ioo 0 (π / 2) :=
  ⟨qaeAngle_pos ha0, qaeAngle_lt_pi_div_two ha1⟩

theorem sin_sq_qaeAngle {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.sin (qaeAngle a) ^ 2 = a := by
  rw [sin_qaeAngle ha1, Real.sq_sqrt ha0]

theorem qaeAngle_sin_sq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) :
    qaeAngle (Real.sin θ ^ 2) = θ := by
  unfold qaeAngle
  rw [Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)),
    Real.arcsin_sin (by linarith [Real.pi_pos]) h1]

end AngleHelpers

section FirstRegisterPrep

/-- Uniform superposition `(1 / √M) ∑_{j : ZMod M} |j⟩` on the counting register
(`main.tex:228-230`). -/
noncomputable def uniformState (M : ℕ) [NeZero M] : EuclideanSpace ℂ (ZMod M) :=
  ∑ j : ZMod M, (((Real.sqrt M)⁻¹ : ℝ) : ℂ) • ket j

@[simp]
theorem uniformState_apply (M : ℕ) [NeZero M] (j : ZMod M) :
    (uniformState M).ofLp j = (((Real.sqrt M)⁻¹ : ℝ) : ℂ) := by
  unfold uniformState
  rw [WithLp.ofLp_sum]
  simp [Finset.sum_apply, ket_apply]

/-- First register preparation via the QFT: `F_M |0⟩ = uniformState M` (`main.tex:228-230`). -/
theorem unitaryEquiv_qft_ket_zero (M : ℕ) [NeZero M] :
    unitaryEquiv (qft M) (ket (0 : ZMod M)) = uniformState M := by
  ext j
  rw [unitaryEquiv_apply, uniformState_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (0 : ZMod M)]
  · simp [qft_apply]
  · intro k _ hk; simp [ket_apply, hk]
  · intro h; exact absurd (mem_univ 0) h

/-- Circuit applying a Hadamard gate to each qubit `0, ..., m - 1` (`main.tex:225-231`). -/
noncomputable def hadamardLayer (m : ℕ) : Circuit m :=
  (List.finRange m).map fun i =>
    ⟨1, Gate.hadamard, ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩⟩

private lemma eval_hadamard_single {m : ℕ} (i : Fin m) (ψ : Qubits m) (y : Fin m → Bool) :
    (PlacedGate.eval ⟨1, Gate.hadamard,
      ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩⟩ ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update y i false) +
          (if y i then -1 else 1) * ψ.ofLp (Function.update y i true)) := by
  let emb : Fin 1 ↪ Fin m := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  let g : PlacedGate m := ⟨1, Gate.hadamard, emb⟩
  change (g.eval ψ).ofLp y = _
  rw [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  have hmem : ∀ x : Fin m → Bool,
      (∀ j : Fin m, (¬ ∃ a : Fin 1, emb a = j) → y j = x j) ↔
        (x = Function.update y i false ∨ x = Function.update y i true) := by
    intro x
    constructor
    · intro h
      cases hxi : x i
      · left; ext j
        by_cases hj : j = i
        · subst hj; simp [hxi]
        · rw [Function.update_of_ne hj]
          exact (h j (by rintro ⟨_, rfl⟩; exact hj rfl)).symm
      · right; ext j
        by_cases hj : j = i
        · subst hj; simp [hxi]
        · rw [Function.update_of_ne hj]
          exact (h j (by rintro ⟨_, rfl⟩; exact hj rfl)).symm
    · rintro (rfl | rfl) j hj
      · have hji : j ≠ i := fun h => hj ⟨0, h.symm⟩
        rw [Function.update_of_ne hji]
      · have hji : j ≠ i := fun h => hj ⟨0, h.symm⟩
        rw [Function.update_of_ne hji]
  have hne : Function.update y i false ≠ Function.update y i true := by
    intro h
    have := congrFun h i
    simp at this
  have hsum : ∑ x : Fin m → Bool,
      (g.matrix : Matrix _ _ ℂ) y x * ψ.ofLp x =
      ∑ x ∈ ({Function.update y i false, Function.update y i true} : Finset (Fin m → Bool)),
        (g.matrix : Matrix _ _ ℂ) y x * ψ.ofLp x := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
    simp only [mem_insert, mem_singleton, not_or] at hx
    have hnot : ¬ ∀ j : Fin m, (¬ ∃ a : Fin 1, emb a = j) → y j = x j := by
      rw [hmem]; tauto
    rw [PlacedGate.matrix_apply, ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul]
  rw [hsum, Finset.sum_pair hne]
  have hf : ∀ j : Fin m, (¬ ∃ a : Fin 1, emb a = j) → y j = Function.update y i false j :=
    (hmem _).mpr (Or.inl rfl)
  have ht : ∀ j : Fin m, (¬ ∃ a : Fin 1, emb a = j) → y j = Function.update y i true j :=
    (hmem _).mpr (Or.inr rfl)
  rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply,
    ite_eq_left_iff.mpr (fun h => absurd hf h),
    ite_eq_left_iff.mpr (fun h => absurd ht h)]
  have hemb0 : emb 0 = i := rfl
  simp only [g, Function.comp_apply, Gate.hadamard_apply, hemb0, Function.update_self,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
  ring

private lemma eval_hadamard_list {m : ℕ} (L : List (Fin m)) (hnd : L.Nodup)
    (y : Fin m → Bool) :
    (Circuit.eval (L.map fun i =>
      ⟨1, Gate.hadamard, ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩⟩)
      (ket (fun _ : Fin m => false))).ofLp y =
      if ∀ j : Fin m, j ∉ L → y j = false then
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L.length)
      else 0 := by
  induction L using List.reverseRecOn generalizing y with
  | nil =>
    simp [ket_apply, funext_iff]
  | append_singleton L i ih =>
    have hndL : L.Nodup := (List.nodup_append.mp hnd).1
    have hiL : i ∉ L := fun h =>
      (List.nodup_append.mp hnd).2.2 i h i (List.mem_singleton_self i) rfl
    rw [List.map_append, List.map_singleton, Circuit.eval_append, Circuit.eval_cons,
      Circuit.eval_nil, eval_hadamard_single]
    rw [ih hndL (Function.update y i false), ih hndL (Function.update y i true)]
    have hcond_false : (∀ j : Fin m, j ∉ L → Function.update y i false j = false) ↔
        (∀ j : Fin m, j ∉ L ++ [i] → y j = false) := by
      constructor
      · intro h j hj
        have hjL : j ∉ L := fun h' => hj (List.mem_append_left _ h')
        have hji : j ≠ i := fun h' => hj (List.mem_append_right _ (by simp [h']))
        simpa [Function.update_of_ne hji] using h j hjL
      · intro h j hjL
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]
          exact h j (by simp [hjL, hji])
    have hcond_true : ¬ ∀ j : Fin m, j ∉ L → Function.update y i true j = false := by
      intro h
      have := h i hiL
      simp at this
    rw [ite_eq_right_iff.mpr (fun hc => absurd hc hcond_true), mul_zero, add_zero]
    by_cases h : ∀ j : Fin m, j ∉ L ++ [i] → y j = false
    · have h' : ∀ j : Fin m, j ∉ L → Function.update y i false j = false := hcond_false.mpr h
      rw [ite_eq_left_iff.mpr (fun hn => absurd h' hn),
        ite_eq_left_iff.mpr (fun hn => absurd h hn), List.length_append, List.length_singleton,
        pow_succ']
    · have h' : ¬ ∀ j : Fin m, j ∉ L → Function.update y i false j = false :=
        fun hc => h (hcond_false.mp hc)
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc h'),
        ite_eq_right_iff.mpr (fun hc => absurd hc h), mul_zero]

/-- Applying `m` Hadamard gates to `|0⟩^{⊗ m}` prepares the uniform superposition over all `2^m`
computational basis states (`main.tex:225-231`). -/
theorem hadamardLayer_run_zero (m : ℕ) :
    Circuit.run (hadamardLayer m) (fun _ : Fin m => false) =
      ∑ x : Fin m → Bool, (((Real.sqrt (2 ^ m : ℕ))⁻¹ : ℝ) : ℂ) • ket x := by
  ext y
  rw [Circuit.run, hadamardLayer, eval_hadamard_list (List.finRange m) (List.nodup_finRange m) y,
    WithLp.ofLp_sum]
  have hall : ∀ j : Fin m, j ∉ List.finRange m → y j = false := fun j hj =>
    absurd (List.mem_finRange j) hj
  rw [ite_eq_left_iff.mpr (fun hn => absurd hall hn), List.length_finRange]
  simp only [Finset.sum_apply, PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  rw [← Complex.ofReal_pow, inv_pow]
  congr 2
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by positivity)]
  norm_cast

end FirstRegisterPrep

section GroverOperator

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The unitary `-I` on `EuclideanSpace ℂ κ`. -/
noncomputable def negOneUnitary : unitaryGroup κ ℂ :=
  ⟨(-1 : Matrix κ κ ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    simp⟩

/-- Reflection `S₀ = I - 2 |s₀⟩⟨s₀|` flipping the phase of the all-zero state `|s₀⟩`
(`main.tex:251-252`). -/
noncomputable def phaseFlipZero (s₀ : κ) : unitaryGroup κ ℂ :=
  ⟨Matrix.diagonal fun k => if k = s₀ then (-1 : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = s₀ <;> simp [ha]
    · simp [hab]⟩

/-- Reflection `S_{ψ₁} = I - 2 P_{H₁}` flipping the phase of the good subspace `H₁`
(`main.tex:252-253`). -/
noncomputable def phaseFlipGood (good : κ → Prop) [DecidablePred good] : unitaryGroup κ ℂ :=
  ⟨Matrix.diagonal fun k => if good k then (-1 : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : good a <;> simp [ha]
    · simp [hab]⟩

/-- Grover amplification operator `Q = -A S₀ A† S_{ψ₁}` (`main.tex:248-249`). -/
noncomputable def groverOp (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good] : unitaryGroup κ ℂ :=
  negOneUnitary * A * phaseFlipZero s₀ * A⁻¹ * phaseFlipGood good

/-- Normalized bad component `|u₀⟩ = (1 / √(1 - a)) |ψ₀⟩` (`main.tex:240, 262`). -/
noncomputable def badUnit (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good] : EuclideanSpace ℂ κ :=
  (((Real.sqrt (1 - goodAmplitude good (unitaryEquiv A (ket s₀))))⁻¹ : ℝ) : ℂ) •
    badComponent good (unitaryEquiv A (ket s₀))

/-- Normalized good component `|u₁⟩ = (1 / √a) |ψ₁⟩` (`main.tex:241, 261`). -/
noncomputable def goodUnit (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good] : EuclideanSpace ℂ κ :=
  (((Real.sqrt (goodAmplitude good (unitaryEquiv A (ket s₀))))⁻¹ : ℝ) : ℂ) •
    goodComponent good (unitaryEquiv A (ket s₀))

/-- Positive-phase eigenstate `|ψ₊⟩ = (|u₁⟩ + i |u₀⟩) / √2` (`main.tex:259-262`). -/
noncomputable def groverEigenPlus (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good] : EuclideanSpace ℂ κ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (goodUnit A s₀ good + Complex.I • badUnit A s₀ good)

/-- Negative-phase eigenstate `|ψ₋⟩ = (|u₁⟩ - i |u₀⟩) / √2` (`main.tex:264-267`). -/
noncomputable def groverEigenMinus (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good] : EuclideanSpace ℂ κ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (goodUnit A s₀ good - Complex.I • badUnit A s₀ good)

theorem unitaryEquiv_phaseFlipZero (s₀ : κ) (v : EuclideanSpace ℂ κ) :
    unitaryEquiv (phaseFlipZero s₀) v = v - (2 * inner ℂ (ket s₀) v) • ket s₀ := by
  have hinner : inner ℂ (ket s₀) v = v.ofLp s₀ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single s₀]
    · simp [ket_apply]
    · intro k _ hk; simp [ket_apply, hk]
    · intro h; exact absurd (mem_univ s₀) h
  ext k
  rw [hinner, unitaryEquiv_apply]
  change (Matrix.diagonal (fun j => if j = s₀ then (-1 : ℂ) else 1) *ᵥ v.ofLp) k = _
  rw [Matrix.mulVec_diagonal]
  by_cases hk : k = s₀
  · subst hk; simp [ket_apply]; ring
  · simp [ket_apply, hk]

theorem unitaryEquiv_phaseFlipGood (good : κ → Prop) [DecidablePred good]
    (v : EuclideanSpace ℂ κ) :
    unitaryEquiv (phaseFlipGood good) v =
      badComponent good v - goodComponent good v := by
  ext k
  rw [unitaryEquiv_apply]
  change (Matrix.diagonal (fun j => if good j then (-1 : ℂ) else 1) *ᵥ v.ofLp) k = _
  rw [Matrix.mulVec_diagonal]
  by_cases hk : good k <;> simp [hk]

theorem unitaryEquiv_phaseFlipGood_badComponent (good : κ → Prop) [DecidablePred good]
    (ψ : EuclideanSpace ℂ κ) :
    unitaryEquiv (phaseFlipGood good) (badComponent good ψ) = badComponent good ψ := by
  rw [unitaryEquiv_phaseFlipGood]
  ext k
  by_cases hk : good k <;> simp [hk]

theorem unitaryEquiv_phaseFlipGood_goodComponent (good : κ → Prop) [DecidablePred good]
    (ψ : EuclideanSpace ℂ κ) :
    unitaryEquiv (phaseFlipGood good) (goodComponent good ψ) = -goodComponent good ψ := by
  rw [unitaryEquiv_phaseFlipGood]
  ext k
  by_cases hk : good k <;> simp [hk]

theorem unitaryEquiv_negOneUnitary (v : EuclideanSpace ℂ κ) :
    unitaryEquiv (negOneUnitary (κ := κ)) v = -v := by
  ext k
  rw [unitaryEquiv_apply]
  change ((-1 : Matrix κ κ ℂ) *ᵥ v.ofLp) k = _
  simp [Matrix.neg_mulVec]

theorem unitaryEquiv_inv (A : unitaryGroup κ ℂ) (v : EuclideanSpace ℂ κ) :
    unitaryEquiv A⁻¹ v = (unitaryEquiv A).symm v := by
  apply (unitaryEquiv A).injective
  rw [← unitaryEquiv_mul, mul_inv_cancel, unitaryEquiv_one, LinearIsometryEquiv.apply_symm_apply]

/-- Reflection formula for `Q`: `Q v = 2 ⟨A|s₀⟩ | S_{ψ₁} v⟩ A|s₀⟩ - S_{ψ₁} v`. -/
theorem unitaryEquiv_groverOp_eq (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good] (v : EuclideanSpace ℂ κ) :
    unitaryEquiv (groverOp A s₀ good) v =
      (2 * inner ℂ (unitaryEquiv A (ket s₀)) (unitaryEquiv (phaseFlipGood good) v)) •
        unitaryEquiv A (ket s₀) - unitaryEquiv (phaseFlipGood good) v := by
  set w := unitaryEquiv (phaseFlipGood good) v
  have h1 : unitaryEquiv (groverOp A s₀ good) v =
      -(unitaryEquiv A (unitaryEquiv (phaseFlipZero s₀) ((unitaryEquiv A).symm w))) := by
    unfold groverOp
    rw [unitaryEquiv_mul, unitaryEquiv_mul, unitaryEquiv_mul, unitaryEquiv_mul,
      unitaryEquiv_negOneUnitary, unitaryEquiv_inv]
  rw [h1, unitaryEquiv_phaseFlipZero, map_sub, map_smul, LinearIsometryEquiv.apply_symm_apply]
  have hinner : inner ℂ (ket s₀) ((unitaryEquiv A).symm w) =
      inner ℂ (unitaryEquiv A (ket s₀)) w := by
    have := (unitaryEquiv A).inner_map_map (ket s₀) ((unitaryEquiv A).symm w)
    rw [LinearIsometryEquiv.apply_symm_apply] at this
    exact this.symm
  rw [hinner, neg_sub]

theorem norm_badUnit (A : unitaryGroup κ ℂ) (s₀ : κ) (good : κ → Prop) [DecidablePred good]
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) :
    ‖badUnit A s₀ good‖ = 1 := by
  set ψ := unitaryEquiv A (ket s₀)
  have hψ : ‖ψ‖ = 1 := by simp [ψ]
  have hbad_sq : ‖badComponent good ψ‖ ^ 2 = 1 - goodAmplitude good ψ := by
    have h := norm_badComponent_sq_add_goodAmplitude good ψ
    rw [hψ, one_pow] at h
    linarith
  have hbad : ‖badComponent good ψ‖ = Real.sqrt (1 - goodAmplitude good ψ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hbad_sq]
  unfold badUnit
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hbad,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (sub_pos.mpr ha1)).ne']

theorem norm_goodUnit (A : unitaryGroup κ ℂ) (s₀ : κ) (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀))) :
    ‖goodUnit A s₀ good‖ = 1 := by
  set ψ := unitaryEquiv A (ket s₀)
  have hgood : ‖goodComponent good ψ‖ = Real.sqrt (goodAmplitude good ψ) := by
    rw [goodAmplitude, Real.sqrt_sq (norm_nonneg _)]
  unfold goodUnit
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hgood,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr ha0).ne']

theorem inner_badUnit_goodUnit (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good] :
    inner ℂ (badUnit A s₀ good) (goodUnit A s₀ good) = 0 := by
  unfold badUnit goodUnit
  rw [inner_smul_left, inner_smul_right, inner_badComponent_goodComponent, mul_zero, mul_zero]

theorem inner_goodUnit_badUnit (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good] :
    inner ℂ (goodUnit A s₀ good) (badUnit A s₀ good) = 0 := by
  rw [← inner_conj_symm, inner_badUnit_goodUnit, map_zero]

/-- State preparation in the `{|u₀⟩, |u₁⟩}` basis:
`A|s₀⟩ = cos(θ) |u₀⟩ + sin(θ) |u₁⟩` (`main.tex:239-241, 294-295`). -/
theorem statePrep_eq_cos_sin (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) :
    unitaryEquiv A (ket s₀) =
      (Real.cos (qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) : ℂ) •
        badUnit A s₀ good +
      (Real.sin (qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) : ℂ) •
        goodUnit A s₀ good := by
  set ψ := unitaryEquiv A (ket s₀)
  set a := goodAmplitude good ψ
  rw [cos_qaeAngle ha0.le, sin_qaeAngle ha1.le]
  unfold badUnit goodUnit
  rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (sub_pos.mpr ha1)).ne',
    mul_inv_cancel₀ (Real.sqrt_pos.mpr ha0).ne',
    Complex.ofReal_one, one_smul, one_smul, badComponent_add_goodComponent]

theorem unitaryEquiv_groverOp_badUnit (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) :
    unitaryEquiv (groverOp A s₀ good) (badUnit A s₀ good) =
      (Real.cos (2 * qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) : ℂ) •
        badUnit A s₀ good +
      (Real.sin (2 * qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) : ℂ) •
        goodUnit A s₀ good := by
  set ψ := unitaryEquiv A (ket s₀)
  set a := goodAmplitude good ψ
  set θ := qaeAngle a
  set u₀ := badUnit A s₀ good
  set u₁ := goodUnit A s₀ good
  have hu₀ : ‖u₀‖ = 1 := norm_badUnit A s₀ good ha1
  have hS : unitaryEquiv (phaseFlipGood good) u₀ = u₀ := by
    unfold u₀ badUnit
    rw [map_smul, unitaryEquiv_phaseFlipGood_badComponent]
  have hψeq : ψ = (Real.cos θ : ℂ) • u₀ + (Real.sin θ : ℂ) • u₁ :=
    statePrep_eq_cos_sin A s₀ good ha0 ha1
  have hinner : inner ℂ ψ u₀ = (Real.cos θ : ℂ) := by
    rw [hψeq, inner_add_left, inner_smul_left, inner_smul_left,
      inner_self_eq_norm_sq_to_K, hu₀, inner_goodUnit_badUnit]
    simp only [Complex.conj_ofReal, mul_zero, add_zero]
    push_cast; ring
  rw [unitaryEquiv_groverOp_eq, hS]
  change (2 * inner ℂ ψ u₀) • ψ - u₀ = _
  rw [hinner, hψeq, smul_add, smul_smul, smul_smul]
  have hcos : 2 * (Real.cos θ : ℂ) * (Real.cos θ : ℂ) - 1 = (Real.cos (2 * θ) : ℂ) := by
    exact_mod_cast
      (by rw [Real.cos_two_mul]; ring : 2 * Real.cos θ * Real.cos θ - 1 = Real.cos (2 * θ))
  have hsin : 2 * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) = (Real.sin (2 * θ) : ℂ) := by
    exact_mod_cast
      (by rw [Real.sin_two_mul]; ring : 2 * Real.cos θ * Real.sin θ = Real.sin (2 * θ))
  rw [hsin, ← hcos, sub_smul, one_smul]
  abel

theorem unitaryEquiv_groverOp_goodUnit (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) :
    unitaryEquiv (groverOp A s₀ good) (goodUnit A s₀ good) =
      (-(Real.sin (2 * qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) : ℂ)) •
        badUnit A s₀ good +
      (Real.cos (2 * qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) : ℂ) •
        goodUnit A s₀ good := by
  set ψ := unitaryEquiv A (ket s₀)
  set a := goodAmplitude good ψ
  set θ := qaeAngle a
  set u₀ := badUnit A s₀ good
  set u₁ := goodUnit A s₀ good
  have hu₁ : ‖u₁‖ = 1 := norm_goodUnit A s₀ good ha0
  have hS : unitaryEquiv (phaseFlipGood good) u₁ = -u₁ := by
    unfold u₁ goodUnit
    rw [map_smul, unitaryEquiv_phaseFlipGood_goodComponent, smul_neg]
  have hψeq : ψ = (Real.cos θ : ℂ) • u₀ + (Real.sin θ : ℂ) • u₁ :=
    statePrep_eq_cos_sin A s₀ good ha0 ha1
  have hinner : inner ℂ ψ (-u₁) = -(Real.sin θ : ℂ) := by
    rw [inner_neg_right, hψeq, inner_add_left, inner_smul_left, inner_smul_left,
      inner_badUnit_goodUnit, inner_self_eq_norm_sq_to_K, hu₁]
    simp only [Complex.conj_ofReal, mul_zero, zero_add]
    push_cast; ring
  rw [unitaryEquiv_groverOp_eq, hS]
  change (2 * inner ℂ ψ (-u₁)) • ψ - -u₁ = _
  rw [hinner, hψeq, smul_add, smul_smul, smul_smul, sub_neg_eq_add]
  have hsin : 2 * -(Real.sin θ : ℂ) * (Real.cos θ : ℂ) = -(Real.sin (2 * θ) : ℂ) := by
    exact_mod_cast
      (by rw [Real.sin_two_mul]; ring : 2 * -Real.sin θ * Real.cos θ = -Real.sin (2 * θ))
  have hcos : 2 * -(Real.sin θ : ℂ) * (Real.sin θ : ℂ) + 1 = (Real.cos (2 * θ) : ℂ) := by
    exact_mod_cast
      (by rw [Real.cos_two_mul']; linarith [Real.cos_sq_add_sin_sq θ] :
        2 * -Real.sin θ * Real.sin θ + 1 = Real.cos (2 * θ))
  rw [hsin, ← hcos, add_smul, one_smul]
  abel

/-- Single rotation step of the Grover operator in the 2D invariant subspace
(`main.tex:306-311`). -/
theorem unitaryEquiv_groverOp_rotation_step (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) (α : ℝ) :
    unitaryEquiv (groverOp A s₀ good)
      ((Real.cos α : ℂ) • badUnit A s₀ good + (Real.sin α : ℂ) • goodUnit A s₀ good) =
      (Real.cos (α + 2 * qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) : ℂ) •
        badUnit A s₀ good +
      (Real.sin (α + 2 * qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) : ℂ) •
        goodUnit A s₀ good := by
  set θ := qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))
  rw [map_add, map_smul, map_smul, unitaryEquiv_groverOp_badUnit A s₀ good ha0 ha1,
    unitaryEquiv_groverOp_goodUnit A s₀ good ha0 ha1]
  simp only [smul_add, smul_smul]
  have hcos : (Real.cos (α + 2 * θ) : ℂ) =
      (Real.cos α : ℂ) * (Real.cos (2 * θ) : ℂ) +
        (Real.sin α : ℂ) * -(Real.sin (2 * θ) : ℂ) := by
    exact_mod_cast (by rw [Real.cos_add]; ring :
      Real.cos (α + 2 * θ) = Real.cos α * Real.cos (2 * θ) + Real.sin α * -Real.sin (2 * θ))
  have hsin : (Real.sin (α + 2 * θ) : ℂ) =
      (Real.cos α : ℂ) * (Real.sin (2 * θ) : ℂ) +
        (Real.sin α : ℂ) * (Real.cos (2 * θ) : ℂ) := by
    exact_mod_cast (by rw [Real.sin_add]; ring :
      Real.sin (α + 2 * θ) = Real.cos α * Real.sin (2 * θ) + Real.sin α * Real.cos (2 * θ))
  rw [hcos, hsin, add_smul, add_smul]
  abel

/-- **Lemma 3.1 (Amplitude amplification rotation)** (`lem:rotation`, `eq:rotation`,
`main.tex:277-313`): for any integer `j ≥ 0` and `θ = arcsin(√a)`,
`Q^j A|s₀⟩ = sin((2j + 1)θ) |u₁⟩ + cos((2j + 1)θ) |u₀⟩`. -/
theorem amplitude_amplification_rotation (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) (j : ℕ) :
    unitaryEquiv (groverOp A s₀ good ^ j) (unitaryEquiv A (ket s₀)) =
      (Real.sin ((2 * j + 1 : ℝ) * qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) : ℂ) •
        goodUnit A s₀ good +
      (Real.cos ((2 * j + 1 : ℝ) * qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) : ℂ) •
        badUnit A s₀ good := by
  set θ := qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))
  induction j with
  | zero =>
    simp only [pow_zero, unitaryEquiv_one, Nat.cast_zero, mul_zero, zero_add, one_mul]
    rw [statePrep_eq_cos_sin A s₀ good ha0 ha1, add_comm]
  | succ j ih =>
    rw [pow_succ', unitaryEquiv_mul, ih, add_comm,
      unitaryEquiv_groverOp_rotation_step A s₀ good ha0 ha1 ((2 * j + 1 : ℝ) * θ), add_comm]
    have harg : (2 * (j : ℝ) + 1) * θ + 2 * θ = (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ := by
      push_cast; ring
    rw [harg]

/-- `‖|ψ₊⟩‖ = 1` (`main.tex:257-262`). -/
theorem norm_groverEigenPlus (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) :
    ‖groverEigenPlus A s₀ good‖ = 1 := by
  have hu₀ := norm_badUnit A s₀ good ha1
  have hu₁ := norm_goodUnit A s₀ good ha0
  have horth : inner ℂ (goodUnit A s₀ good) (Complex.I • badUnit A s₀ good) = 0 := by
    rw [inner_smul_right, inner_goodUnit_badUnit, mul_zero]
  have hsq : ‖groverEigenPlus A s₀ good‖ ^ 2 = 1 := by
    unfold groverEigenPlus
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero,
      hu₁, norm_smul, Complex.norm_I, one_mul, hu₀]
    norm_num
  nlinarith [norm_nonneg (groverEigenPlus A s₀ good)]

/-- `‖|ψ₋⟩‖ = 1` (`main.tex:257-267`). -/
theorem norm_groverEigenMinus (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) :
    ‖groverEigenMinus A s₀ good‖ = 1 := by
  have hu₀ := norm_badUnit A s₀ good ha1
  have hu₁ := norm_goodUnit A s₀ good ha0
  have horth : inner ℂ (goodUnit A s₀ good) (Complex.I • badUnit A s₀ good) = 0 := by
    rw [inner_smul_right, inner_goodUnit_badUnit, mul_zero]
  have hsq : ‖groverEigenMinus A s₀ good‖ ^ 2 = 1 := by
    unfold groverEigenMinus
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      norm_sub_sq (𝕜 := ℂ), horth, map_zero, mul_zero, sub_zero,
      hu₁, norm_smul, Complex.norm_I, one_mul, hu₀]
    norm_num
  nlinarith [norm_nonneg (groverEigenMinus A s₀ good)]

/-- Orthogonality `⟨ψ₊ | ψ₋⟩ = 0` (`main.tex:257-267`). -/
theorem inner_groverEigenPlus_groverEigenMinus (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) :
    inner ℂ (groverEigenPlus A s₀ good) (groverEigenMinus A s₀ good) = 0 := by
  have hu₀ := norm_badUnit A s₀ good ha1
  have hu₁ := norm_goodUnit A s₀ good ha0
  unfold groverEigenPlus groverEigenMinus
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_badUnit_goodUnit, inner_goodUnit_badUnit,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu₀, hu₁]
  simp

/-- Eigenvalue equation `Q |ψ₊⟩ = e^{2iθ} |ψ₊⟩` (`main.tex:332-334`). -/
theorem unitaryEquiv_groverOp_eigenPlus (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) :
    unitaryEquiv (groverOp A s₀ good) (groverEigenPlus A s₀ good) =
      Complex.exp (2 * Complex.I * qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) •
        groverEigenPlus A s₀ good := by
  set θ := qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))
  unfold groverEigenPlus
  rw [map_smul, map_add, map_smul, unitaryEquiv_groverOp_goodUnit A s₀ good ha0 ha1,
    unitaryEquiv_groverOp_badUnit A s₀ good ha0 ha1, smul_comm]
  congr 1
  have hexp : Complex.exp (2 * Complex.I * (θ : ℂ)) =
      (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I := by
    have h := Complex.exp_mul_I ((2 * θ : ℝ) : ℂ)
    rw [show ((2 * θ : ℝ) : ℂ) * Complex.I = 2 * Complex.I * (θ : ℂ) by push_cast; ring] at h
    rw [h, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp]
  simp only [smul_add, smul_smul]
  have hcoeff1 : (-(Real.sin (2 * θ) : ℂ)) + Complex.I * (Real.cos (2 * θ) : ℂ) =
      ((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I) * Complex.I := by
    calc (-(Real.sin (2 * θ) : ℂ)) + Complex.I * (Real.cos (2 * θ) : ℂ)
        = (Real.cos (2 * θ) : ℂ) * Complex.I + (Real.sin (2 * θ) : ℂ) * Complex.I ^ 2 := by
          rw [Complex.I_sq]; ring
      _ = ((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I) * Complex.I := by ring
  have hcoeff2 : (Real.cos (2 * θ) : ℂ) + Complex.I * (Real.sin (2 * θ) : ℂ) =
      (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I := by ring
  calc (-(Real.sin (2 * θ) : ℂ)) • badUnit A s₀ good +
          (Real.cos (2 * θ) : ℂ) • goodUnit A s₀ good +
          ((Complex.I * (Real.cos (2 * θ) : ℂ)) • badUnit A s₀ good +
            (Complex.I * (Real.sin (2 * θ) : ℂ)) • goodUnit A s₀ good)
      = ((Real.cos (2 * θ) : ℂ) + Complex.I * (Real.sin (2 * θ) : ℂ)) • goodUnit A s₀ good +
          ((-(Real.sin (2 * θ) : ℂ)) + Complex.I * (Real.cos (2 * θ) : ℂ)) •
            badUnit A s₀ good := by rw [add_smul, add_smul]; abel
    _ = ((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I) • goodUnit A s₀ good +
          (((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I) * Complex.I) •
            badUnit A s₀ good := by rw [hcoeff1, hcoeff2]

/-- Eigenvalue equation `Q |ψ₋⟩ = e^{-2iθ} |ψ₋⟩` (`main.tex:332-334`). -/
theorem unitaryEquiv_groverOp_eigenMinus (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) :
    unitaryEquiv (groverOp A s₀ good) (groverEigenMinus A s₀ good) =
      Complex.exp (-(2 * Complex.I * qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀))))) •
        groverEigenMinus A s₀ good := by
  set θ := qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))
  unfold groverEigenMinus
  rw [map_smul, map_sub, map_smul, unitaryEquiv_groverOp_goodUnit A s₀ good ha0 ha1,
    unitaryEquiv_groverOp_badUnit A s₀ good ha0 ha1, smul_comm]
  congr 1
  have hexp : Complex.exp (-(2 * Complex.I * (θ : ℂ))) =
      (Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I := by
    have h := Complex.exp_mul_I ((-(2 * θ) : ℝ) : ℂ)
    rw [show ((-(2 * θ) : ℝ) : ℂ) * Complex.I = -(2 * Complex.I * (θ : ℂ)) by push_cast; ring] at h
    rw [h, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  rw [hexp]
  simp only [smul_add, smul_sub, smul_smul]
  have hcoeff1 : (Real.cos (2 * θ) : ℂ) - Complex.I * (Real.sin (2 * θ) : ℂ) =
      (Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I := by ring
  have hcoeff2 : -(Real.sin (2 * θ) : ℂ) - Complex.I * (Real.cos (2 * θ) : ℂ) =
      -(((Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I) * Complex.I) := by
    calc -(Real.sin (2 * θ) : ℂ) - Complex.I * (Real.cos (2 * θ) : ℂ)
        = -((Real.cos (2 * θ) : ℂ) * Complex.I - (Real.sin (2 * θ) : ℂ) * Complex.I ^ 2) := by
          rw [Complex.I_sq]; ring
      _ = -(((Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I) * Complex.I) := by ring
  calc (-(Real.sin (2 * θ) : ℂ)) • badUnit A s₀ good +
          (Real.cos (2 * θ) : ℂ) • goodUnit A s₀ good -
          ((Complex.I * (Real.cos (2 * θ) : ℂ)) • badUnit A s₀ good +
            (Complex.I * (Real.sin (2 * θ) : ℂ)) • goodUnit A s₀ good)
      = ((Real.cos (2 * θ) : ℂ) - Complex.I * (Real.sin (2 * θ) : ℂ)) • goodUnit A s₀ good +
          (-(Real.sin (2 * θ) : ℂ) - Complex.I * (Real.cos (2 * θ) : ℂ)) •
            badUnit A s₀ good := by rw [sub_smul, sub_smul]; abel
    _ = ((Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I) • goodUnit A s₀ good -
          (((Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I) * Complex.I) •
            badUnit A s₀ good := by rw [hcoeff1, hcoeff2, neg_smul, ← sub_eq_add_neg]

/-- Eigenbasis expansion of the prepared state:
`A |s₀⟩ = (-i / √2) (e^{iθ} |ψ₊⟩ - e^{-iθ} |ψ₋⟩)` (`main.tex:270-274`). -/
theorem statePrep_eq_eigenbasis (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) :
    unitaryEquiv A (ket s₀) =
      (-Complex.I / (Real.sqrt 2 : ℂ)) •
        (Complex.exp (Complex.I * qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) •
            groverEigenPlus A s₀ good -
          Complex.exp (-(Complex.I * qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀))))) •
            groverEigenMinus A s₀ good) := by
  set θ := qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))
  rw [statePrep_eq_cos_sin A s₀ good ha0 ha1]
  unfold groverEigenPlus groverEigenMinus
  have hexp_pos : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_neg : Complex.exp (-(Complex.I * (θ : ℂ))) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have h := Complex.exp_mul_I ((-θ : ℝ) : ℂ)
    rw [show ((-θ : ℝ) : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) by push_cast; ring] at h
    rw [h, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hexp_pos, hexp_neg]
  simp only [smul_sub, smul_add, smul_smul, Complex.ofReal_inv]
  have hc1 : (-Complex.I / (Real.sqrt 2 : ℂ)) * (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) *
      (Real.sqrt 2 : ℂ)⁻¹) -
      (-Complex.I / (Real.sqrt 2 : ℂ)) * (((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) *
      (Real.sqrt 2 : ℂ)⁻¹) = (Real.sin θ : ℂ) := by
    field_simp [hsqrt2]
    rw [h2sq]
    calc Complex.I * (-((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) -
            -((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)))
        = -2 * Complex.I ^ 2 * (Real.sin θ : ℂ) := by ring
      _ = 2 * (Real.sin θ : ℂ) := by rw [Complex.I_sq]; ring
  have hc0 : (-Complex.I / (Real.sqrt 2 : ℂ)) * (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) *
      ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)) +
      (-Complex.I / (Real.sqrt 2 : ℂ)) * (((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) *
      ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)) = (Real.cos θ : ℂ) := by
    field_simp [hsqrt2]
    rw [h2sq]
    calc Complex.I ^ 2 * (-((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) +
            -((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)))
        = -2 * Complex.I ^ 2 * (Real.cos θ : ℂ) := by ring
      _ = 2 * (Real.cos θ : ℂ) := by rw [Complex.I_sq]; ring
  have hrewrite :
      (-Complex.I / (Real.sqrt 2 : ℂ) * (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) *
        (Real.sqrt 2 : ℂ)⁻¹)) • goodUnit A s₀ good +
      (-Complex.I / (Real.sqrt 2 : ℂ) * (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) *
        ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I))) • badUnit A s₀ good -
      ((-Complex.I / (Real.sqrt 2 : ℂ) * (((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) *
        (Real.sqrt 2 : ℂ)⁻¹)) • goodUnit A s₀ good -
      (-Complex.I / (Real.sqrt 2 : ℂ) * (((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) *
        ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I))) • badUnit A s₀ good) =
      ((-Complex.I / (Real.sqrt 2 : ℂ)) * (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) *
        (Real.sqrt 2 : ℂ)⁻¹) -
      (-Complex.I / (Real.sqrt 2 : ℂ)) * (((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) *
        (Real.sqrt 2 : ℂ)⁻¹)) • goodUnit A s₀ good +
      ((-Complex.I / (Real.sqrt 2 : ℂ)) * (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) *
        ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)) +
      (-Complex.I / (Real.sqrt 2 : ℂ)) * (((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) *
        ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I))) • badUnit A s₀ good := by
    rw [sub_smul, add_smul]; abel
  rw [hrewrite, hc1, hc0, add_comm]

/-- Powers of `Q` on `|ψ₊⟩`: `Q^j |ψ₊⟩ = e^{2 i j θ} |ψ₊⟩` (`main.tex:333-334`). -/
theorem unitaryEquiv_groverOp_pow_eigenPlus (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) (j : ℕ) :
    unitaryEquiv (groverOp A s₀ good ^ j) (groverEigenPlus A s₀ good) =
      Complex.exp (2 * Complex.I * j * qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) •
        groverEigenPlus A s₀ good := by
  set θ := qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', unitaryEquiv_mul, ih, map_smul,
      unitaryEquiv_groverOp_eigenPlus A s₀ good ha0 ha1, smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring

/-- Powers of `Q` on `|ψ₋⟩`: `Q^j |ψ₋⟩ = e^{-2 i j θ} |ψ₋⟩` (`main.tex:333-334`). -/
theorem unitaryEquiv_groverOp_pow_eigenMinus (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) (j : ℕ) :
    unitaryEquiv (groverOp A s₀ good ^ j) (groverEigenMinus A s₀ good) =
      Complex.exp (-(2 * Complex.I * j *
        qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀))))) •
        groverEigenMinus A s₀ good := by
  set θ := qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', unitaryEquiv_mul, ih, map_smul,
      unitaryEquiv_groverOp_eigenMinus A s₀ good ha0 ha1, smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring

/-- Eigenbasis expansion of `Q^j A|s₀⟩` (`main.tex:332-343`). -/
theorem unitaryEquiv_groverOp_pow_statePrep_eigenbasis (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) (j : ℕ) :
    unitaryEquiv (groverOp A s₀ good ^ j) (unitaryEquiv A (ket s₀)) =
      (-Complex.I / (Real.sqrt 2 : ℂ)) •
        ((Complex.exp (Complex.I * qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) *
          Complex.exp (2 * Complex.I * j *
            qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀))))) •
            groverEigenPlus A s₀ good -
          (Complex.exp (-(Complex.I * qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀))))) *
            Complex.exp (-(2 * Complex.I * j *
              qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))))) •
            groverEigenMinus A s₀ good) := by
  conv_lhs => rw [statePrep_eq_eigenbasis A s₀ good ha0 ha1]
  rw [map_smul, map_sub, map_smul, map_smul,
    unitaryEquiv_groverOp_pow_eigenPlus A s₀ good ha0 ha1 j,
    unitaryEquiv_groverOp_pow_eigenMinus A s₀ good ha0 ha1 j, smul_smul, smul_smul]

end GroverOperator

section SingleQubitWitness

/-- Single-qubit rotation unitary `R_y(2θ)` mapping `|0⟩ ↦ cos(θ)|0⟩ + sin(θ)|1⟩`, matching the
single-qubit QAE simulation model (`main.tex:634-635, 858-860`). -/
noncomputable def ryGate (θ : ℝ) : unitaryGroup Bool ℂ :=
  ⟨Matrix.of fun b c =>
      match b, c with
      | false, false => (Real.cos θ : ℂ)
      | false, true => -(Real.sin θ : ℂ)
      | true, false => (Real.sin θ : ℂ)
      | true, true => (Real.cos θ : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext b c
    have hcs : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
      exact_mod_cast (by rw [← sq, ← sq, Real.cos_sq_add_sin_sq])
    cases b <;> cases c <;>
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.one_apply, Fintype.sum_bool, Complex.star_def, map_neg,
        Complex.conj_ofReal, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination hcs⟩

theorem unitaryEquiv_ryGate_false (θ : ℝ) :
    unitaryEquiv (ryGate θ) (ket false) =
      (Real.cos θ : ℂ) • ket false + (Real.sin θ : ℂ) • ket true := by
  ext b
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  cases b <;> simp [ryGate, ket_apply]

/-- For any `θ : ℝ`, the single-qubit rotation `ryGate θ` prepares good-state amplitude
`sin²(θ)`. -/
theorem goodAmplitude_ryGate (θ : ℝ) :
    goodAmplitude (fun b : Bool => b = true) (unitaryEquiv (ryGate θ) (ket false)) =
      Real.sin θ ^ 2 := by
  rw [goodAmplitude, EuclideanSpace.norm_sq_eq, unitaryEquiv_ryGate_false]
  simp only [Fintype.sum_bool, goodComponent_apply, PiLp.add_apply, PiLp.smul_apply, ket_apply,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, smul_eq_mul, mul_zero, zero_add, mul_one,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

end SingleQubitWitness

end Papers.arxiv_2607_00040
