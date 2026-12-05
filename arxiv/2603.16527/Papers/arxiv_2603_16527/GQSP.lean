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

public import Papers.arxiv_2603_16527.FejerRiesz
public import Papers.arxiv_2603_16527.SelectSPUE
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Quantum Signal Processing (GQSP)

This module formalizes Generalized Quantum Signal Processing (Theorem `the:gqsp`, `main.tex` lines
389–394) of `arXiv:2603.16527` unconditionally under standard Lean axioms:

* `AncillaSpace`, `ancZeroIso`, `singleQubitOnAnc`, `ctrl0OnAnc`, `ctrl1OnAnc`: one-ancilla
  Hilbert space `ℂ² ⊗ E` and its controlled unitary operations.
* `gqspPolyCol`, `gqspUnitary`, `gqsp_poly_decomp`, `unitCircle_bound_iff_unitary_bound`,
  `thm_gqsp`: full GQSP synthesis on arbitrary complex Hilbert spaces using `d` controlled-`U`
  operations, `d + 1` single-qubit unitaries, and `1` ancilla qubit.
* `exists_gqspCircuit_on_subspace`: concrete `LayeredCircuit (1 + m)` realization of GQSP on any
  controlled-`W` invariant subspace, preserving logarithmic depth and linear size.
-/

open Cslib.Quantum Polynomial

namespace Papers.arxiv_2603_16527

public section

/-! ### Single-Qubit Ancilla Space and `U(2)` Gate Operations -/

/-- One-ancilla Hilbert space `ℂ² ⊗ E` modeled as `PiLp 2 (fun _ : Bool => E)`, where `false`
corresponds to `|0⟩` and `true` corresponds to `|1⟩`. -/
abbrev AncillaSpace (E : Type*) := PiLp 2 (fun _ : Bool => E)

/-- Ancilla-zero embedding `|0⟩ ⊗ I : E →L[ℂ] AncillaSpace E`. -/
noncomputable def ancZeroIso (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    E →L[ℂ] AncillaSpace E :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 fun b : Bool => if b then 0 else v
      map_add' := fun u v => by ext b; cases b <;> simp
      map_smul' := fun c v => by ext b; cases b <;> simp }
    1 (fun v => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖(WithLp.toLp 2 fun b : Bool => if b then (0 : E) else v)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_bool]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 fun b : Bool => if b then (0 : E) else v),
        norm_nonneg v])

/-- Entrywise values of `ancZeroIso E v`. -/
@[simp] theorem ancZeroIso_apply_false {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : E) : (ancZeroIso E v).ofLp false = v := by
  rfl

@[simp] theorem ancZeroIso_apply_true {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : E) : (ancZeroIso E v).ofLp true = 0 := by
  rfl

/-- Adjoint of `ancZeroIso E` projects onto the `|0⟩` (`false`) component. -/
theorem adjoint_ancZeroIso_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (w : AncillaSpace E) :
    ContinuousLinearMap.adjoint (ancZeroIso E) w = w.ofLp false := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fintype.sum_bool]
  simp

/-- `ancZeroIso E` is an isometry: `(ancZeroIso E)† ∘L ancZeroIso E = 1`. -/
theorem adjoint_ancZeroIso_comp_self (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] :
    ContinuousLinearMap.adjoint (ancZeroIso E) ∘L ancZeroIso E = 1 := by
  apply ContinuousLinearMap.ext; intro v
  rw [ContinuousLinearMap.comp_apply, adjoint_ancZeroIso_apply, ancZeroIso_apply_false]
  rfl

/-- `ancZeroIso E` is a partial isometry. -/
theorem isPartialIsometry_ancZeroIso (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : (ancZeroIso E).IsPartialIsometry := by
  rw [ContinuousLinearMap.isPartialIsometry_iff]
  change ancZeroIso E ∘L (ContinuousLinearMap.adjoint (ancZeroIso E) ∘L ancZeroIso E) =
    ancZeroIso E
  rw [adjoint_ancZeroIso_comp_self]
  rfl

/-- Single-qubit `Gate 1` entry shorthand `g b₁ b₂ = (g : Matrix _ _ ℂ) (fun _ => b₁) _`. -/
def gate1Entry (g : Gate 1) (b₁ b₂ : Bool) : ℂ :=
  (g : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b₁) (fun _ => b₂)

/-- Construct a `Gate 1` from two orthonormal columns `(a₀, a₁)` and `(b₀, b₁)`. -/
noncomputable def mkGate1 (a₀ a₁ b₀ b₁ : ℂ)
    (h0 : star a₀ * a₀ + star a₁ * a₁ = 1)
    (h1 : star b₀ * b₀ + star b₁ * b₁ = 1)
    (horth : star a₀ * b₀ + star a₁ * b₁ = 0) : Gate 1 :=
  ⟨Matrix.of fun r c =>
      match r 0, c 0 with
      | false, false => a₀
      | true, false => a₁
      | false, true => b₀
      | true, true => b₁,
    by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      ext r c
      rw [Matrix.mul_apply, Fintype.sum_eq_add (fun _ => false) (fun _ => true)
        (by intro h; have := congrFun h 0; simp at this)
        (by intro z hz; cases h0z : z 0
            · exact (hz.1 (funext fun i => by fin_cases i; exact h0z)).elim
            · exact (hz.2 (funext fun i => by fin_cases i; exact h0z)).elim)]
      have horth' : star b₀ * a₀ + star b₁ * a₁ = 0 := by
        have h := congrArg star horth
        simp only [star_add, star_mul', star_star, star_zero] at h
        linear_combination h
      rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply,
        Matrix.of_apply, Matrix.of_apply, Matrix.one_apply]
      cases hr : r 0 <;> cases hc : c 0
      · have heq : r = c := by ext i; fin_cases i; exact hr.trans hc.symm
        simp only [heq, ↓reduceIte]
        exact h0
      · have hne : r ≠ c := fun h => by have := congrFun h 0; rw [hr, hc] at this; cases this
        simp only [hne, ↓reduceIte]
        exact horth
      · have hne : r ≠ c := fun h => by have := congrFun h 0; rw [hr, hc] at this; cases this
        simp only [hne, ↓reduceIte]
        exact horth'
      · have heq : r = c := by ext i; fin_cases i; exact hr.trans hc.symm
        simp only [heq, ↓reduceIte]
        exact h1⟩

/-- Apply a single-qubit unitary `g : Gate 1` to the ancilla of `AncillaSpace E`. -/
noncomputable def singleQubitOnAnc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (g : Gate 1) : AncillaSpace E →L[ℂ] AncillaSpace E :=
  LinearMap.mkContinuous
    { toFun := fun w => WithLp.toLp 2 fun b : Bool =>
        gate1Entry g b false • w.ofLp false + gate1Entry g b true • w.ofLp true
      map_add' := fun u v => by
        ext b; simp only [PiLp.add_apply, smul_add]; abel
      map_smul' := fun c v => by
        ext b; simp only [PiLp.smul_apply, smul_add, smul_smul, RingHom.id_apply]; congr 1 <;>
          rw [mul_comm] }
    (2 * (‖gate1Entry g false false‖ + ‖gate1Entry g false true‖ +
      ‖gate1Entry g true false‖ + ‖gate1Entry g true true‖))
    (fun w => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      set C := ‖gate1Entry g false false‖ + ‖gate1Entry g false true‖ +
        ‖gate1Entry g true false‖ + ‖gate1Entry g true true‖
      have hC : 0 ≤ C := by positivity
      have hb : ∀ b : Bool,
          ‖gate1Entry g b false • w.ofLp false + gate1Entry g b true • w.ofLp true‖ ≤ C * ‖w‖ := by
        intro b
        have h1 : ‖w.ofLp false‖ ≤ ‖w‖ := PiLp.norm_apply_le w false
        have h2 : ‖w.ofLp true‖ ≤ ‖w‖ := PiLp.norm_apply_le w true
        have h3 := norm_add_le (gate1Entry g b false • w.ofLp false)
          (gate1Entry g b true • w.ofLp true)
        rw [norm_smul, norm_smul] at h3
        have h4 : ‖gate1Entry g b false‖ + ‖gate1Entry g b true‖ ≤ C := by
          cases b <;> dsimp only [C] <;> linarith [norm_nonneg (gate1Entry g false false),
            norm_nonneg (gate1Entry g false true), norm_nonneg (gate1Entry g true false),
            norm_nonneg (gate1Entry g true true)]
        nlinarith [norm_nonneg (gate1Entry g b false), norm_nonneg (gate1Entry g b true),
          norm_nonneg w]
      have hsq : ‖(WithLp.toLp 2 fun b : Bool =>
            gate1Entry g b false • w.ofLp false + gate1Entry g b true • w.ofLp true)‖ ^ 2 ≤
          (2 * C * ‖w‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_bool]
        have ht := hb true
        have hf := hb false
        nlinarith [norm_nonneg (gate1Entry g true false • w.ofLp false +
            gate1Entry g true true • w.ofLp true),
          norm_nonneg (gate1Entry g false false • w.ofLp false +
            gate1Entry g false true • w.ofLp true),
          mul_nonneg hC (norm_nonneg w)]
      nlinarith [norm_nonneg (WithLp.toLp 2 fun b : Bool =>
          gate1Entry g b false • w.ofLp false + gate1Entry g b true • w.ofLp true),
        mul_nonneg hC (norm_nonneg w)])

/-- `singleQubitOnAnc (g * h) = singleQubitOnAnc g ∘L singleQubitOnAnc h`. -/
private theorem singleQubitOnAnc_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (g h : Gate 1) :
    singleQubitOnAnc (E := E) (g * h) = singleQubitOnAnc g ∘L singleQubitOnAnc h := by
  apply ContinuousLinearMap.ext; intro w; ext b
  have hm : ∀ c : Bool, gate1Entry (g * h) b c =
      gate1Entry g b false * gate1Entry h false c + gate1Entry g b true * gate1Entry h true c := by
    intro c
    change ((g : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (h : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) (fun _ => b) (fun _ => c) = _
    rw [Matrix.mul_apply, Fintype.sum_eq_add (fun _ => false) (fun _ => true)
      (by intro h0; have := congrFun h0 0; simp at this)
      (by intro z hz; cases h0z : z 0
          · exact (hz.1 (funext fun i => by fin_cases i; exact h0z)).elim
          · exact (hz.2 (funext fun i => by fin_cases i; exact h0z)).elim)]
    rfl
  change gate1Entry (g * h) b false • w.ofLp false + gate1Entry (g * h) b true • w.ofLp true =
    gate1Entry g b false • (gate1Entry h false false • w.ofLp false +
      gate1Entry h false true • w.ofLp true) +
    gate1Entry g b true • (gate1Entry h true false • w.ofLp false +
      gate1Entry h true true • w.ofLp true)
  rw [hm false, hm true, add_smul, add_smul, smul_add, smul_add, smul_smul, smul_smul,
    smul_smul, smul_smul]
  abel

/-- `singleQubitOnAnc 1 = 1`. -/
private theorem singleQubitOnAnc_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    singleQubitOnAnc (E := E) 1 = 1 := by
  apply ContinuousLinearMap.ext; intro w; ext b
  change gate1Entry 1 b false • w.ofLp false + gate1Entry 1 b true • w.ofLp true = w.ofLp b
  have h1 : ∀ b₁ b₂ : Bool, gate1Entry 1 b₁ b₂ = if b₁ = b₂ then 1 else 0 := by
    intro b₁ b₂; simp [gate1Entry, Matrix.one_apply, funext_iff]
  cases b <;> simp [h1]

/-- Adjoint of `singleQubitOnAnc g` is `singleQubitOnAnc g⁻¹`. -/
theorem singleQubitOnAnc_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (g : Gate 1) :
    ContinuousLinearMap.adjoint (singleQubitOnAnc (E := E) g) = singleQubitOnAnc g⁻¹ := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_bool, Fintype.sum_bool]
  have hinv : ∀ b₁ b₂ : Bool, gate1Entry g⁻¹ b₁ b₂ = star (gate1Entry g b₂ b₁) := by
    intro b₁ b₂
    have h := Matrix.star_eq_conjTranspose (g : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
    exact congrFun (congrFun h (fun _ => b₁)) (fun _ => b₂)
  change inner ℂ (gate1Entry g⁻¹ true false • u.ofLp false +
      gate1Entry g⁻¹ true true • u.ofLp true) (v.ofLp true) +
    inner ℂ (gate1Entry g⁻¹ false false • u.ofLp false +
      gate1Entry g⁻¹ false true • u.ofLp true) (v.ofLp false) =
    inner ℂ (u.ofLp true) (gate1Entry g true false • v.ofLp false +
      gate1Entry g true true • v.ofLp true) +
    inner ℂ (u.ofLp false) (gate1Entry g false false • v.ofLp false +
      gate1Entry g false true • v.ofLp true)
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hinv,
    starRingEnd_apply, star_star]
  ring

/-- `singleQubitOnAnc g` is unitary on `AncillaSpace E`. -/
theorem singleQubitOnAnc_mem_unitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (g : Gate 1) :
    singleQubitOnAnc (E := E) g ∈ unitary (AncillaSpace E →L[ℂ] AncillaSpace E) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, singleQubitOnAnc_adjoint]
  change singleQubitOnAnc g⁻¹ ∘L singleQubitOnAnc g = 1 ∧
    singleQubitOnAnc g ∘L singleQubitOnAnc g⁻¹ = 1
  rw [← singleQubitOnAnc_mul, ← singleQubitOnAnc_mul, inv_mul_cancel, mul_inv_cancel,
    singleQubitOnAnc_one]
  exact ⟨rfl, rfl⟩

/-- `0`-controlled operator `|0⟩⟨0| ⊗ U + |1⟩⟨1| ⊗ I` on `AncillaSpace E`. -/
noncomputable def ctrl0OnAnc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E →L[ℂ] E) : AncillaSpace E →L[ℂ] AncillaSpace E :=
  LinearMap.mkContinuous
    { toFun := fun w => WithLp.toLp 2 fun b : Bool => if b then w.ofLp true else U (w.ofLp false)
      map_add' := fun u v => by ext b; cases b <;> simp
      map_smul' := fun c v => by ext b; cases b <;> simp }
    (max 1 ‖U‖) (fun w => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      set C := max 1 ‖U‖
      have hC1 : 1 ≤ C := le_max_left _ _
      have hCU : ‖U‖ ≤ C := le_max_right _ _
      have hsq : ‖(WithLp.toLp 2 fun b : Bool => if b then w.ofLp true else U (w.ofLp false))‖ ^ 2
          ≤ (C * ‖w‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Fintype.sum_bool,
          Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true]
        have h1 : ‖U (w.ofLp false)‖ ≤ C * ‖w.ofLp false‖ :=
          (ContinuousLinearMap.le_opNorm U _).trans
            (mul_le_mul_of_nonneg_right hCU (norm_nonneg _))
        have h2 : ‖w.ofLp true‖ ≤ C * ‖w.ofLp true‖ := by nlinarith [norm_nonneg (w.ofLp true)]
        nlinarith [norm_nonneg (U (w.ofLp false)), norm_nonneg (w.ofLp true),
          norm_nonneg (w.ofLp false)]
      nlinarith [norm_nonneg (WithLp.toLp 2 fun b : Bool =>
          if b then w.ofLp true else U (w.ofLp false)),
        mul_nonneg (by linarith : 0 ≤ C) (norm_nonneg w)])

/-- `1`-controlled operator `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U` on `AncillaSpace E`. -/
noncomputable def ctrl1OnAnc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E →L[ℂ] E) : AncillaSpace E →L[ℂ] AncillaSpace E :=
  LinearMap.mkContinuous
    { toFun := fun w => WithLp.toLp 2 fun b : Bool => if b then U (w.ofLp true) else w.ofLp false
      map_add' := fun u v => by ext b; cases b <;> simp
      map_smul' := fun c v => by ext b; cases b <;> simp }
    (max 1 ‖U‖) (fun w => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      set C := max 1 ‖U‖
      have hC1 : 1 ≤ C := le_max_left _ _
      have hCU : ‖U‖ ≤ C := le_max_right _ _
      have hsq : ‖(WithLp.toLp 2 fun b : Bool => if b then U (w.ofLp true) else w.ofLp false)‖ ^ 2
          ≤ (C * ‖w‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Fintype.sum_bool,
          Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true]
        have h1 : ‖U (w.ofLp true)‖ ≤ C * ‖w.ofLp true‖ :=
          (ContinuousLinearMap.le_opNorm U _).trans
            (mul_le_mul_of_nonneg_right hCU (norm_nonneg _))
        have h2 : ‖w.ofLp false‖ ≤ C * ‖w.ofLp false‖ := by nlinarith [norm_nonneg (w.ofLp false)]
        nlinarith [norm_nonneg (U (w.ofLp true)), norm_nonneg (w.ofLp true),
          norm_nonneg (w.ofLp false)]
      nlinarith [norm_nonneg (WithLp.toLp 2 fun b : Bool =>
          if b then U (w.ofLp true) else w.ofLp false),
        mul_nonneg (by linarith : 0 ≤ C) (norm_nonneg w)])

/-- Matrix entries of `Gate.not` (Pauli-`X`). -/
private theorem gate1Entry_not (b₁ b₂ : Bool) :
    gate1Entry Gate.not b₁ b₂ = if b₁ = !b₂ then 1 else 0 := by
  unfold gate1Entry
  rw [Gate.not_apply]
  have hiff : (fun _ : Fin 1 => b₁) = (fun _ : Fin 1 => !b₂) ↔ b₁ = !b₂ :=
    ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  by_cases hc : b₁ = !b₂
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]

/-- `ctrl0OnAnc U` equals `(X ⊗ I) ∘ ctrl1OnAnc U ∘ (X ⊗ I)`. -/
theorem ctrl0OnAnc_eq_conj_ctrl1OnAnc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E →L[ℂ] E) :
    ctrl0OnAnc U = singleQubitOnAnc Gate.not ∘L ctrl1OnAnc U ∘L singleQubitOnAnc Gate.not := by
  apply ContinuousLinearMap.ext; intro w; ext b
  change (if b then w.ofLp true else U (w.ofLp false)) =
    gate1Entry Gate.not b false •
      (gate1Entry Gate.not false false • w.ofLp false +
        gate1Entry Gate.not false true • w.ofLp true) +
    gate1Entry Gate.not b true •
      U (gate1Entry Gate.not true false • w.ofLp false +
        gate1Entry Gate.not true true • w.ofLp true)
  cases b <;> simp [gate1Entry_not]

/-- `ctrl0OnAnc U` is unitary whenever `U` is unitary. -/
theorem ctrl0OnAnc_mem_unitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) :
    ctrl0OnAnc U ∈ unitary (AncillaSpace E →L[ℂ] AncillaSpace E) := by
  have hadj : ContinuousLinearMap.adjoint (ctrl0OnAnc U) =
      ctrl0OnAnc (ContinuousLinearMap.adjoint U) := by
    symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
    rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_bool, Fintype.sum_bool]
    change inner ℂ (u.ofLp true) (v.ofLp true) +
        inner ℂ (ContinuousLinearMap.adjoint U (u.ofLp false)) (v.ofLp false) =
      inner ℂ (u.ofLp true) (v.ofLp true) + inner ℂ (u.ofLp false) (U (v.ofLp false))
    rw [ContinuousLinearMap.adjoint_inner_left]
  have hU1 : ContinuousLinearMap.adjoint U ∘L U = 1 := by
    have := (Unitary.mem_iff.mp hU).1; rwa [ContinuousLinearMap.star_eq_adjoint] at this
  have hU2 : U ∘L ContinuousLinearMap.adjoint U = 1 := by
    have := (Unitary.mem_iff.mp hU).2; rwa [ContinuousLinearMap.star_eq_adjoint] at this
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, hadj]
  constructor
  · apply ContinuousLinearMap.ext; intro w; ext b
    cases b
    · change (ContinuousLinearMap.adjoint U ∘L U) (w.ofLp false) = w.ofLp false
      rw [hU1]; rfl
    · rfl
  · apply ContinuousLinearMap.ext; intro w; ext b
    cases b
    · change (U ∘L ContinuousLinearMap.adjoint U) (w.ofLp false) = w.ofLp false
      rw [hU2]; rfl
    · rfl

/-! ### GQSP Polynomial Decomposition and Theorem `the:gqsp` (`main.tex` lines 389–394) -/

/-- Recursive polynomial column `(P, Q)` generated by a list of `d + 1` single-qubit gates
`R₀, ..., R_d` in GQSP: `M_0 = R_0 |0⟩`, `M_{k+1}(z) = R_{k+1} diag(z, 1) M_k(z)`. -/
noncomputable def gqspPolyCol : (d : ℕ) → (Fin (d + 1) → Gate 1) → ℂ[X] × ℂ[X]
  | 0, R => (C (gate1Entry (R 0) false false), C (gate1Entry (R 0) true false))
  | d + 1, R =>
    let pq := gqspPolyCol d (fun i => R i.castSucc)
    let g := R (Fin.last (d + 1))
    (C (gate1Entry g false false) * (X * pq.1) + C (gate1Entry g false true) * pq.2,
     C (gate1Entry g true false) * (X * pq.1) + C (gate1Entry g true true) * pq.2)

/-- GQSP unitary `W_d = (R_d ⊗ I) C_0(U) ... (R_1 ⊗ I) C_0(U) (R_0 ⊗ I)` on `AncillaSpace E`,
using `d` controlled-`U` gates and `d + 1` single-qubit gates. -/
noncomputable def gqspUnitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E →L[ℂ] E) :
    (d : ℕ) → (Fin (d + 1) → Gate 1) → AncillaSpace E →L[ℂ] AncillaSpace E
  | 0, R => singleQubitOnAnc (R 0)
  | d + 1, R =>
    singleQubitOnAnc (R (Fin.last (d + 1))) ∘L ctrl0OnAnc U ∘L
      gqspUnitary U d (fun i => R i.castSucc)

/-- `gqspUnitary U d R` is unitary whenever `U` is unitary. -/
theorem gqspUnitary_mem_unitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E))
    (d : ℕ) (R : Fin (d + 1) → Gate 1) :
    gqspUnitary U d R ∈ unitary (AncillaSpace E →L[ℂ] AncillaSpace E) := by
  induction d with
  | zero => exact singleQubitOnAnc_mem_unitary (R 0)
  | succ d ih =>
    exact Submonoid.mul_mem _ (singleQubitOnAnc_mem_unitary _)
      (Submonoid.mul_mem _ (ctrl0OnAnc_mem_unitary hU) (ih _))

/-- Action of `gqspUnitary U d R` on `|0⟩ ⊗ v`: computes `(P(U) v, Q(U) v)` algebraically
without requiring a spectral decomposition of `U`. -/
theorem gqspUnitary_apply_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E →L[ℂ] E) (d : ℕ) (R : Fin (d + 1) → Gate 1) (v : E) :
    (gqspUnitary U d R (ancZeroIso E v)).ofLp false =
      Polynomial.aeval U (gqspPolyCol d R).1 v ∧
    (gqspUnitary U d R (ancZeroIso E v)).ofLp true =
      Polynomial.aeval U (gqspPolyCol d R).2 v := by
  induction d with
  | zero =>
    constructor
    · change gate1Entry (R 0) false false • v + gate1Entry (R 0) false true • (0 : E) = _
      simp [gqspPolyCol, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    · change gate1Entry (R 0) true false • v + gate1Entry (R 0) true true • (0 : E) = _
      simp [gqspPolyCol, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  | succ d ih =>
    rcases ih (fun i => R i.castSucc) with ⟨h0, h1⟩
    set g := R (Fin.last (d + 1))
    set pq := gqspPolyCol d (fun i => R i.castSucc)
    have hctrl0 : (ctrl0OnAnc U (gqspUnitary U d (fun i => R i.castSucc) (ancZeroIso E v))).ofLp
        false = U (Polynomial.aeval U pq.1 v) := by
      change U ((gqspUnitary U d (fun i => R i.castSucc) (ancZeroIso E v)).ofLp false) = _
      rw [h0]
    have hctrl1 : (ctrl0OnAnc U (gqspUnitary U d (fun i => R i.castSucc) (ancZeroIso E v))).ofLp
        true = Polynomial.aeval U pq.2 v := by
      change (gqspUnitary U d (fun i => R i.castSucc) (ancZeroIso E v)).ofLp true = _
      rw [h1]
    constructor
    · change gate1Entry g false false •
          (ctrl0OnAnc U (gqspUnitary U d (fun i => R i.castSucc) (ancZeroIso E v))).ofLp false +
        gate1Entry g false true •
          (ctrl0OnAnc U (gqspUnitary U d (fun i => R i.castSucc) (ancZeroIso E v))).ofLp true = _
      rw [hctrl0, hctrl1]
      simp [gqspPolyCol, g, pq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one]
    · change gate1Entry g true false •
          (ctrl0OnAnc U (gqspUnitary U d (fun i => R i.castSucc) (ancZeroIso E v))).ofLp false +
        gate1Entry g true true •
          (ctrl0OnAnc U (gqspUnitary U d (fun i => R i.castSucc) (ancZeroIso E v))).ofLp true = _
      rw [hctrl0, hctrl1]
      simp [gqspPolyCol, g, pq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one]

/-- Helper: two polynomials agreeing on the unit circle `exp(I * θ)` are equal. -/
private theorem poly_eq_of_eval_cexp {f g : ℂ[X]}
    (h : ∀ θ : ℝ, f.eval (Complex.exp (Complex.I * θ)) = g.eval (Complex.exp (Complex.I * θ))) :
    f = g := by
  by_contra hne
  have hsub : f - g ≠ 0 := sub_ne_zero.mpr hne
  let seq : ℕ → ℂ := fun m => Complex.exp (Complex.I * (((1 : ℝ) / (m + 2 : ℕ) : ℝ) : ℂ))
  have hinf : Set.Infinite (Set.range seq) := by
    refine Set.infinite_range_of_injective fun m₁ m₂ hab => ?_
    let a₁ : ℝ := 1 / (m₁ + 2 : ℕ)
    let a₂ : ℝ := 1 / (m₂ + 2 : ℕ)
    have harg : Complex.exp (Complex.I * (a₁ - a₂ : ℝ)) = 1 := by
      have : Complex.I * ((a₁ - a₂ : ℝ) : ℂ) = Complex.I * a₁ - Complex.I * a₂ := by
        push_cast; ring
      rw [this, Complex.exp_sub]
      have h12 : Complex.exp (Complex.I * (a₁ : ℂ)) = Complex.exp (Complex.I * (a₂ : ℂ)) := hab
      rw [h12, div_self (Complex.exp_ne_zero _)]
    rcases Complex.exp_eq_one_iff.mp (by simpa [mul_comm] using harg) with ⟨k, hk⟩
    have hreal : a₁ - a₂ = k * (2 * Real.pi) := by
      have h2 : (a₁ - a₂ : ℂ) = k * (2 * Real.pi) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        calc (a₁ - a₂ : ℂ) = (a₁ - a₂ : ℂ) * Complex.I / Complex.I := by
              rw [mul_div_cancel_right₀ _ hI]
          _ = k * (2 * Real.pi * Complex.I) / Complex.I := by
              rw [mul_comm (a₁ - a₂ : ℂ) Complex.I, hk]
          _ = k * (2 * Real.pi) := by field_simp [hI]
      exact_mod_cast h2
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have ha1_pos : 0 < a₁ := by dsimp [a₁]; positivity
    have ha2_pos : 0 < a₂ := by dsimp [a₂]; positivity
    have ha1_lt : a₁ < 1 := by
      dsimp [a₁]; rw [div_lt_one (by positivity)]; exact_mod_cast (show 1 < m₁ + 2 by omega)
    have ha2_lt : a₂ < 1 := by
      dsimp [a₂]; rw [div_lt_one (by positivity)]; exact_mod_cast (show 1 < m₂ + 2 by omega)
    have hab1 : |a₁ - a₂| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hk0 : k = 0 := by
      by_contra hk_ne
      have habs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
      have hbig : 4 ≤ |(k : ℝ) * (2 * Real.pi)| := by
        rw [abs_mul, abs_of_pos (show 0 < 2 * Real.pi by linarith)]; nlinarith
      rw [← hreal] at hbig; linarith
    rw [hk0] at hreal; simp at hreal
    have heq_a : a₁ = a₂ := by linarith
    dsimp only [a₁, a₂] at heq_a
    have hden : ((m₁ + 2 : ℕ) : ℝ) = ((m₂ + 2 : ℕ) : ℝ) := by
      have h1 : ((m₁ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((m₂ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2] at heq_a; linarith
    have hnat : m₁ + 2 = m₂ + 2 := by exact_mod_cast hden
    omega
  have hsub_roots : Set.range seq ⊆ ((f - g).roots.toFinset : Set ℂ) := by
    rintro _ ⟨m, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub]
    change (f - g).eval (seq m) = 0
    rw [Polynomial.eval_sub, sub_eq_zero]
    exact h ((1 : ℝ) / (m + 2 : ℕ))
  exact hinf (((f - g).roots.toFinset.finite_toSet).subset hsub_roots)

/-- **GQSP `U(2)` inductive synthesis**: every pair `(P, Q)` of complex polynomials of degree
`≤ d` satisfying `‖P(e^{iθ})‖^2 + ‖Q(e^{iθ})‖^2 = 1` on the unit circle is realized by `d + 1`
single-qubit unitaries `R : Fin (d + 1) → Gate 1`. -/
theorem gqsp_poly_decomp :
    ∀ (d : ℕ) (P Q : ℂ[X]), P.natDegree ≤ d → Q.natDegree ≤ d →
      (∀ θ : ℝ, ‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 +
        ‖Q.eval (Complex.exp (Complex.I * θ))‖ ^ 2 = 1) →
      ∃ R : Fin (d + 1) → Gate 1, gqspPolyCol d R = (P, Q) := by
  intro d
  induction d with
  | zero =>
    intro P Q hP hQ hunit
    have hPc : P = C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP)
    have hQc : Q = C (Q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)
    set a := P.coeff 0
    set b := Q.coeff 0
    have hnorm : star a * a + star b * b = 1 := by
      have h0 := hunit 0
      rw [hPc, hQc, Polynomial.eval_C, Polynomial.eval_C] at h0
      have ha : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hb : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [ha, hb, ← Complex.ofReal_add, h0, Complex.ofReal_one]
    have hnorm' : star (-star b) * (-star b) + star (star a) * (star a) = 1 := by
      simp only [star_neg, star_star, neg_mul_neg]
      linear_combination hnorm
    have horth : star a * (-star b) + star b * star a = 0 := by ring
    let g : Gate 1 := mkGate1 a b (-star b) (star a) hnorm hnorm' horth
    refine ⟨fun _ => g, ?_⟩
    rw [gqspPolyCol, hPc, hQc]
    rfl
  | succ d ih =>
    intro P Q hP hQ hunit
    have hpoly : P * recipConj (d + 1) P + Q * recipConj (d + 1) Q = X ^ (d + 1) := by
      apply poly_eq_of_eval_cexp
      intro θ
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        eval_recipConj_cexp hP, eval_recipConj_cexp hQ]
      have hp : P.eval (Complex.exp (Complex.I * θ)) *
          star (P.eval (Complex.exp (Complex.I * θ))) =
          ((‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hq : Q.eval (Complex.exp (Complex.I * θ)) *
          star (Q.eval (Complex.exp (Complex.I * θ))) =
          ((‖Q.eval (Complex.exp (Complex.I * θ))‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h1 : ((‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 : ℝ) : ℂ) +
          ((‖Q.eval (Complex.exp (Complex.I * θ))‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_add, hunit θ, Complex.ofReal_one]
      linear_combination Complex.exp (Complex.I * θ) ^ (d + 1) * (hp + hq + h1)
    have hcoeff0 : P.coeff 0 * star (P.coeff (d + 1)) +
        Q.coeff 0 * star (Q.coeff (d + 1)) = 0 := by
      have h := congrArg (fun f : ℂ[X] => f.coeff 0) hpoly
      simp only [Polynomial.coeff_add, Polynomial.mul_coeff_zero, recipConj_coeff_zero,
        Polynomial.coeff_X_pow, show (0 : ℕ) ≠ d + 1 by omega, ↓reduceIte] at h
      exact h
    have hex_g : ∃ (g : Gate 1) (P' Q' : ℂ[X]),
        P'.natDegree ≤ d ∧ Q'.natDegree ≤ d ∧
        P = C (gate1Entry g false false) * (X * P') + C (gate1Entry g false true) * Q' ∧
        Q = C (gate1Entry g true false) * (X * P') + C (gate1Entry g true true) * Q' ∧
        (∀ θ : ℝ, ‖P'.eval (Complex.exp (Complex.I * θ))‖ ^ 2 +
          ‖Q'.eval (Complex.exp (Complex.I * θ))‖ ^ 2 = 1) := by
      have hex_uv : ∃ (u v : ℂ),
          star u * u + star v * v = 1 ∧
          star u * P.coeff 0 + star v * Q.coeff 0 = 0 ∧
          (-v) * P.coeff (d + 1) + u * Q.coeff (d + 1) = 0 := by
        by_cases htop : P.coeff (d + 1) = 0 ∧ Q.coeff (d + 1) = 0
        · by_cases hbot : P.coeff 0 = 0 ∧ Q.coeff 0 = 0
          · exact ⟨1, 0, by simp, by simp [hbot.1, hbot.2], by simp [htop.1, htop.2]⟩
          · set r := Real.sqrt (‖P.coeff 0‖ ^ 2 + ‖Q.coeff 0‖ ^ 2)
            have hr_pos : 0 < r := by
              apply Real.sqrt_pos.mpr
              by_cases h0 : P.coeff 0 = 0
              · have h1 : Q.coeff 0 ≠ 0 := fun h1 => hbot ⟨h0, h1⟩
                have : 0 < ‖Q.coeff 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
                linarith [sq_nonneg ‖P.coeff 0‖]
              · have : 0 < ‖P.coeff 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
                linarith [sq_nonneg ‖Q.coeff 0‖]
            have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
            have hrsq : (r : ℂ) * (r : ℂ) =
                star (P.coeff 0) * P.coeff 0 + star (Q.coeff 0) * Q.coeff 0 := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
              have hp : star (P.coeff 0) * P.coeff 0 = ((‖P.coeff 0‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              have hq : star (Q.coeff 0) * Q.coeff 0 = ((‖Q.coeff 0‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              rw [hp, hq, ← Complex.ofReal_add]
            refine ⟨star (Q.coeff 0) / (r : ℂ), -star (P.coeff 0) / (r : ℂ), ?_, ?_, ?_⟩
            · rw [star_div₀, star_div₀, star_neg, star_star, star_star,
                Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
              field_simp [hr_ne]
              linear_combination -hrsq
            · rw [star_div₀, star_div₀, star_neg, star_star, star_star,
                Complex.star_def, Complex.conj_ofReal]
              field_simp [hr_ne]; ring
            · simp [htop.1, htop.2]
        · set a := P.coeff (d + 1)
          set b := Q.coeff (d + 1)
          set r := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
          have hr_pos : 0 < r := by
            apply Real.sqrt_pos.mpr
            by_cases ha : a = 0
            · have hb : b ≠ 0 := fun hb => htop ⟨ha, hb⟩
              have : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
              linarith [sq_nonneg ‖a‖]
            · have : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
              linarith [sq_nonneg ‖b‖]
          have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
          have hrsq : (r : ℂ) * (r : ℂ) = star a * a + star b * b := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
            have ha : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            have hb : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [ha, hb, ← Complex.ofReal_add]
          refine ⟨a / (r : ℂ), b / (r : ℂ), ?_, ?_, ?_⟩
          · rw [star_div₀, star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
            field_simp [hr_ne]
            linear_combination -hrsq
          · rw [star_div₀, star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
            field_simp [hr_ne]
            linear_combination hcoeff0
          · field_simp [hr_ne]; ring
      rcases hex_uv with ⟨u, v, huv1, huv_bot, huv_top⟩
      have huv2 : star (-star v) * (-star v) + star (star u) * (star u) = 1 := by
        simp only [star_neg, star_star, neg_mul_neg]; linear_combination huv1
      have horth : star u * (-star v) + star v * star u = 0 := by ring
      let g : Gate 1 := mkGate1 u v (-star v) (star u) huv1 huv2 horth
      let F₀ : ℂ[X] := C (star u) * P + C (star v) * Q
      let Q' : ℂ[X] := C (-v) * P + C u * Q
      have hF₀_c0 : F₀.coeff 0 = 0 := by
        simp only [F₀, Polynomial.coeff_add, Polynomial.coeff_C_mul]
        exact huv_bot
      have hF₀_deg : F₀.natDegree ≤ d + 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_C_mul_le _ _).trans hP)
          ((Polynomial.natDegree_C_mul_le _ _).trans hQ))
      have hQ'_deg : Q'.natDegree ≤ d := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn
        by_cases hnd1 : n = d + 1
        · subst hnd1
          simp only [Q', Polynomial.coeff_add, Polynomial.coeff_C_mul]
          exact huv_top
        · have hgt : d + 1 < n := by omega
          have hPn : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hQn : Q.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [Q', hPn, hQn]
      have hXdvd : X ∣ F₀ := by
        rw [Polynomial.X_dvd_iff]; exact hF₀_c0
      rcases hXdvd with ⟨P', hF₀_eq⟩
      have hP'_deg : P'.natDegree ≤ d := by
        by_cases hP'0 : P' = 0
        · simp [hP'0]
        · have hdeg := Polynomial.natDegree_X_mul hP'0
          rw [← hF₀_eq] at hdeg; omega
      have hP_rec : P = C u * (X * P') + C (-star v) * Q' := by
        rw [← hF₀_eq]
        dsimp only [F₀, Q']
        have h1 : C u * C (star u) + C (-star v) * C (-v) = (1 : ℂ[X]) := by
          rw [← map_mul, ← map_mul, ← map_add]
          have : u * star u + -star v * -v = 1 := by linear_combination huv1
          rw [this, map_one]
        have h2 : C u * C (star v) + C (-star v) * C u = (0 : ℂ[X]) := by
          rw [← map_mul, ← map_mul, ← map_add]
          have : u * star v + -star v * u = 0 := by ring
          rw [this, map_zero]
        calc
          P = (C u * C (star u) + C (-star v) * C (-v)) * P +
                (C u * C (star v) + C (-star v) * C u) * Q := by rw [h1, h2]; ring
          _ = C u * (C (star u) * P + C (star v) * Q) +
                C (-star v) * (C (-v) * P + C u * Q) := by ring
      have hQ_rec : Q = C v * (X * P') + C (star u) * Q' := by
        rw [← hF₀_eq]
        dsimp only [F₀, Q']
        have h1 : C v * C (star v) + C (star u) * C u = (1 : ℂ[X]) := by
          rw [← map_mul, ← map_mul, ← map_add]
          have : v * star v + star u * u = 1 := by linear_combination huv1
          rw [this, map_one]
        have h2 : C v * C (star u) + C (star u) * C (-v) = (0 : ℂ[X]) := by
          rw [← map_mul, ← map_mul, ← map_add]
          have : v * star u + star u * -v = 0 := by ring
          rw [this, map_zero]
        calc
          Q = (C v * C (star u) + C (star u) * C (-v)) * P +
                (C v * C (star v) + C (star u) * C u) * Q := by rw [h1, h2]; ring
          _ = C v * (C (star u) * P + C (star v) * Q) +
                C (star u) * (C (-v) * P + C u * Q) := by ring
      have hunit' : ∀ θ : ℝ, ‖P'.eval (Complex.exp (Complex.I * θ))‖ ^ 2 +
          ‖Q'.eval (Complex.exp (Complex.I * θ))‖ ^ 2 = 1 := by
        intro θ
        set z := Complex.exp (Complex.I * θ)
        have hP'n : ‖P'.eval z‖ ^ 2 = ‖F₀.eval z‖ ^ 2 := by
          rw [hF₀_eq, Polynomial.eval_mul, Polynomial.eval_X, norm_mul,
            Complex.norm_exp_I_mul_ofReal, one_mul]
        rw [hP'n]
        have hF0z : F₀.eval z = star u * P.eval z + star v * Q.eval z := by
          simp [F₀]
        have hQ'z : Q'.eval z = (-v) * P.eval z + u * Q.eval z := by
          simp [Q']
        have hsum_c : ((‖F₀.eval z‖ ^ 2 + ‖Q'.eval z‖ ^ 2 : ℝ) : ℂ) =
            ((‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 : ℝ) : ℂ) := by
          have hsq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = star w * w := fun w => by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [Complex.ofReal_add, Complex.ofReal_add, hsq, hsq, hsq, hsq, hF0z, hQ'z]
          simp only [star_add, star_mul', star_neg, star_star]
          linear_combination (star (P.eval z) * P.eval z + star (Q.eval z) * Q.eval z) * huv1
        have hsum_r : ‖F₀.eval z‖ ^ 2 + ‖Q'.eval z‖ ^ 2 = ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 :=
          Complex.ofReal_injective hsum_c
        rw [hsum_r, hunit θ]
      refine ⟨g, P', Q', hP'_deg, hQ'_deg, hP_rec, hQ_rec, hunit'⟩
    rcases hex_g with ⟨g, P', Q', hP', hQ', hPrec, hQrec, hunit'⟩
    rcases ih P' Q' hP' hQ' hunit' with ⟨R', hR'⟩
    let R : Fin (d + 2) → Gate 1 := Fin.snoc R' g
    refine ⟨R, ?_⟩
    have hcast : (fun i : Fin (d + 1) => R i.castSucc) = R' := by
      ext i; simp [R]
    have hlast : R (Fin.last (d + 1)) = g := by simp [R]
    simp only [gqspPolyCol, hcast, hlast, hR']
    exact Prod.ext hPrec.symm hQrec.symm

/-- **Equivalence of the unit-circle bound and uniform unitary norm bound** (`main.tex` line 391):
`‖Υ(V)‖ ≤ 1` for all unitaries `V` on all complex Hilbert spaces iff `‖Υ(e^{iθ})‖ ≤ 1` for all
`θ : ℝ`. -/
theorem unitCircle_bound_iff_unitary_bound (Υ : ℂ[X]) :
    (∀ θ : ℝ, ‖Υ.eval (Complex.exp (Complex.I * θ))‖ ≤ 1) ↔
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (V : E →L[ℂ] E), V ∈ unitary (E →L[ℂ] E) → ‖Polynomial.aeval V Υ‖ ≤ 1 := by
  constructor
  · intro hbound E _ _ _ V hV
    rcases fejer_riesz_unit_circle (le_refl Υ.natDegree) hbound with ⟨Q, hQdeg, hunit⟩
    rcases gqsp_poly_decomp Υ.natDegree Υ Q (le_refl _) hQdeg hunit with ⟨R, hR⟩
    let W := gqspUnitary V Υ.natDegree R
    have hW : W ∈ unitary (AncillaSpace E →L[ℂ] AncillaSpace E) :=
      gqspUnitary_mem_unitary hV Υ.natDegree R
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    have h0 := (gqspUnitary_apply_zero V Υ.natDegree R v).1
    rw [hR] at h0
    have hW_norm : ‖W (ancZeroIso E v)‖ = ‖ancZeroIso E v‖ := by
      have h1 : inner ℂ (W (ancZeroIso E v)) (W (ancZeroIso E v)) =
          inner ℂ (ancZeroIso E v) (ancZeroIso E v) := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        have hu : ContinuousLinearMap.adjoint W ∘L W = 1 := by
          have := (Unitary.mem_iff.mp hW).1; rwa [ContinuousLinearMap.star_eq_adjoint] at this
        change inner ℂ ((ContinuousLinearMap.adjoint W ∘L W) (ancZeroIso E v)) _ = _
        rw [hu]; rfl
      have h2 : ‖W (ancZeroIso E v)‖ ^ 2 = ‖ancZeroIso E v‖ ^ 2 := by
        have h1' : ((‖W (ancZeroIso E v)‖ ^ 2 : ℝ) : ℂ) = ((‖ancZeroIso E v‖ ^ 2 : ℝ) : ℂ) := by
          simpa [inner_self_eq_norm_sq_to_K] using h1
        exact Complex.ofReal_injective h1'
      nlinarith [norm_nonneg (W (ancZeroIso E v)), norm_nonneg (ancZeroIso E v)]
    have hanc_norm : ‖ancZeroIso E v‖ = ‖v‖ := by
      have hsq : ‖ancZeroIso E v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_bool]
        simp
      nlinarith [norm_nonneg (ancZeroIso E v), norm_nonneg v]
    have hle : ‖(W (ancZeroIso E v)).ofLp false‖ ≤ ‖W (ancZeroIso E v)‖ :=
      PiLp.norm_apply_le (W (ancZeroIso E v)) false
    rw [h0] at hle
    linarith
  · intro huniv θ
    let V : ℂ →L[ℂ] ℂ := Complex.exp (Complex.I * θ) • (1 : ℂ →L[ℂ] ℂ)
    have hV : V ∈ unitary (ℂ →L[ℂ] ℂ) := by
      have hadj : ContinuousLinearMap.adjoint V =
          star (Complex.exp (Complex.I * θ)) • (1 : ℂ →L[ℂ] ℂ) := by
        symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
        change inner ℂ (star (Complex.exp (Complex.I * θ)) • x) y =
          inner ℂ x (Complex.exp (Complex.I * θ) • y)
        rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_star]
      have hmul : star (Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ) = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.norm_exp_I_mul_ofReal]; simp
      rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, hadj]
      constructor
      · apply ContinuousLinearMap.ext; intro x
        change star (Complex.exp (Complex.I * θ)) • (Complex.exp (Complex.I * θ) • x) = x
        rw [smul_smul, hmul, one_smul]
      · apply ContinuousLinearMap.ext; intro x
        change Complex.exp (Complex.I * θ) • (star (Complex.exp (Complex.I * θ)) • x) = x
        rw [smul_smul, mul_comm, hmul, one_smul]
    have hact_all : ∀ f : ℂ[X],
        Polynomial.aeval V f (1 : ℂ) = f.eval (Complex.exp (Complex.I * θ)) := by
      intro f
      induction f using Polynomial.induction_on' with
      | add p q ihp ihq => simp [map_add, ihp, ihq]
      | monomial k c =>
        have hpow : ∀ m : ℕ, (V ^ m) (1 : ℂ) = Complex.exp (Complex.I * θ) ^ m := by
          intro m; induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ']
            change V ((V ^ m) (1 : ℂ)) = _
            rw [ihm, pow_succ']
            change Complex.exp (Complex.I * θ) • (Complex.exp (Complex.I * θ) ^ m) = _
            simp
        simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow]
    have hle := ContinuousLinearMap.le_opNorm (Polynomial.aeval V Υ) (1 : ℂ)
    rw [hact_all Υ, norm_one, mul_one] at hle
    exact hle.trans (huniv ℂ V hV)

/-- **Theorem `the:gqsp` (`main.tex` lines 389–394) — Generalized Quantum Signal Processing**:
Given a complex polynomial `Υ` of degree at most `d` bounded by `1` on the unit circle (equivalently
`‖Υ(V)‖ ≤ 1` for all unitaries `V`) and any unitary `U` on a complex Hilbert space `E`, there exist
`d + 1` single-qubit unitaries `R : Fin (d + 1) → Gate 1` such that `(gqspUnitary U d R, |0⟩, |0⟩)`
is a PUE of `Polynomial.aeval U Υ` using `d` controlled-`U` operations, `d + 1` single-qubit gates,
and `1` ancilla qubit. -/
theorem thm_gqsp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (d : ℕ) (Υ : ℂ[X]) (hdeg : Υ.natDegree ≤ d)
    (hbound : ∀ θ : ℝ, ‖Υ.eval (Complex.exp (Complex.I * θ))‖ ≤ 1)
    (U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E)) :
    ∃ R : Fin (d + 1) → Gate 1,
      IsPUE (gqspUnitary U d R) (ancZeroIso E) (ancZeroIso E) (Polynomial.aeval U Υ) := by
  rcases fejer_riesz_unit_circle hdeg hbound with ⟨Q, hQdeg, hunit⟩
  rcases gqsp_poly_decomp d Υ Q hdeg hQdeg hunit with ⟨R, hR⟩
  refine ⟨R, gqspUnitary_mem_unitary hU d R, isPartialIsometry_ancZeroIso E,
    isPartialIsometry_ancZeroIso E, ?_⟩
  apply ContinuousLinearMap.ext; intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, adjoint_ancZeroIso_apply]
  have h0 := (gqspUnitary_apply_zero U d R v).1
  rw [hR] at h0
  exact h0

/-! ### Concrete `LayeredCircuit` Realization of GQSP on a Controlled-`W` Invariant Subspace -/

/-- Action of a single-qubit `placed1 g 0` circuit on `stateProjIso (ket b) v` in
`Qubits (1 + m)`. -/
private theorem eval_single_placed1_zero {m : ℕ} (g : Gate 1) (b : Bool) (v : Qubits m) :
    (LayeredCircuit.single (placed1 g (0 : Fin (1 + m))) (by simp)).eval
        (stateProjIso (ket (fun _ : Fin 1 => b)) v) =
      gate1Entry g false b • stateProjIso (ket (fun _ : Fin 1 => false)) v +
      gate1Entry g true b • stateProjIso (ket (fun _ : Fin 1 => true)) v := by
  have h1 := mapWires_castAdd_stateProjIso (a := 1) (n := m)
    (LayeredCircuit.single (placed1 g (0 : Fin 1)) (by simp))
    (ket (fun _ : Fin 1 => b)) v
  have hcl : LayeredCircuit.single (placed1 g (Fin.castAdd m (0 : Fin 1))) (by simp) =
      LayeredCircuit.single (placed1 g (0 : Fin (1 + m))) (by simp) := by
    congr 1
  have hmap : ((LayeredCircuit.single (placed1 g (0 : Fin 1)) (by simp)).mapWires
      (Fin.castAddEmb m)).toCLM =
      (LayeredCircuit.single (placed1 g (0 : Fin (1 + m))) (by simp)).toCLM := by
    rw [← hcl]; exact toCLM_mapWires_castAdd_single_placed1 (m := m) g (0 : Fin 1)
  rw [hmap, LayeredCircuit.toCLM_apply] at h1
  rw [h1]
  have hg1 : (LayeredCircuit.single (placed1 g (0 : Fin 1)) (by simp)).eval
      (ket (fun _ : Fin 1 => b)) =
      gate1Entry g false b • ket (fun _ : Fin 1 => false) +
      gate1Entry g true b • ket (fun _ : Fin 1 => true) := by
    ext r
    rw [LayeredCircuit.eval_single, PlacedGate.eval_ket_apply, placed1_matrix_apply,
      PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      ket_apply, ket_apply]
    have ha : ∀ j : Fin 1, j ≠ 0 → r j = b := fun j hj => (hj (by fin_cases j; rfl)).elim
    rw [ite_eq_left ha]
    cases hr0 : r 0
    · have hr_f : r = fun _ => false := by ext i; fin_cases i; exact hr0
      have hr_t : r ≠ fun _ => true := fun h => by
        have := congrFun h 0; rw [hr0] at this; cases this
      rw [ite_eq_left hr_f, ite_eq_right hr_t]; simp [gate1Entry]
    · have hr_t : r = fun _ => true := by ext i; fin_cases i; exact hr0
      have hr_f : r ≠ fun _ => false := fun h => by
        have := congrFun h 0; rw [hr0] at this; cases this
      rw [ite_eq_right hr_f, ite_eq_left hr_t]; simp [gate1Entry]
  rw [hg1]
  ext y
  simp only [stateProjIso_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Concrete `LayeredCircuit (1 + m)` GQSP construction on an invariant subspace `S ⊆ Qubits m`:
given a `1`-controlled `W` circuit `C_ctrlW : LayeredCircuit (1 + m)` that acts on `|0⟩ ⊗ S` as `I`
and on `|1⟩ ⊗ S` as `|1⟩ ⊗ W`, any degree-`≤ d` polynomial `Υ` with `‖Υ(e^{iθ})‖ ≤ 1` is realized
by a concrete `LayeredCircuit (1 + m)` `G` of depth `≤ d * (C_ctrlW.depth + 3) + 1` and size
`≤ d * (C_ctrlW.size + 3) + 1` satisfying `⟨0| G |0⟩ v = Polynomial.aeval W Υ v` for all `v ∈ S`. -/
theorem exists_gqspCircuit_on_subspace {m : ℕ} (W : Qubits m →L[ℂ] Qubits m)
    (S : Submodule ℂ (Qubits m)) (hSW : ∀ v ∈ S, W v ∈ S)
    (C_ctrlW : LayeredCircuit (1 + m))
    (hC0 : ∀ v ∈ S, C_ctrlW.eval (stateProjIso (ket (fun _ : Fin 1 => false)) v) =
      stateProjIso (ket (fun _ : Fin 1 => false)) v)
    (hC1 : ∀ v ∈ S, C_ctrlW.eval (stateProjIso (ket (fun _ : Fin 1 => true)) v) =
      stateProjIso (ket (fun _ : Fin 1 => true)) (W v))
    (d : ℕ) (Υ : ℂ[X]) (hdeg : Υ.natDegree ≤ d)
    (hbound : ∀ θ : ℝ, ‖Υ.eval (Complex.exp (Complex.I * θ))‖ ≤ 1) :
    ∃ G : LayeredCircuit (1 + m),
      G.depth ≤ d * (C_ctrlW.depth + 3) + 1 ∧
      G.size ≤ d * (C_ctrlW.size + 3) + 1 ∧
      ∀ v ∈ S,
        ContinuousLinearMap.adjoint (stateProjIso (zeroKet 1))
          (G.toCLM (stateProjIso (zeroKet 1) v)) = Polynomial.aeval W Υ v := by
  rcases fejer_riesz_unit_circle hdeg hbound with ⟨Q, hQdeg, hunit⟩
  rcases gqsp_poly_decomp d Υ Q hdeg hQdeg hunit with ⟨R, hR⟩
  let X0 : LayeredCircuit (1 + m) :=
    LayeredCircuit.single (placed1 Gate.not (0 : Fin (1 + m))) (by simp)
  let C_ctrl0 : LayeredCircuit (1 + m) := (X0.append C_ctrlW).append X0
  have hX0_eval : ∀ (b : Bool) (v : Qubits m),
      X0.eval (stateProjIso (ket (fun _ : Fin 1 => b)) v) =
        stateProjIso (ket (fun _ : Fin 1 => !b)) v := by
    intro b v
    have h := eval_single_placed1_zero (m := m) Gate.not b v
    cases b <;> simpa [X0, gate1Entry_not] using h
  have hCctrl0_f : ∀ v ∈ S, C_ctrl0.eval (stateProjIso (ket (fun _ : Fin 1 => false)) v) =
      stateProjIso (ket (fun _ : Fin 1 => false)) (W v) := by
    intro v hv
    simp only [C_ctrl0, LayeredCircuit.eval_append, hX0_eval, Bool.not_false, hC1 v hv,
      Bool.not_true]
  have hCctrl0_t : ∀ v ∈ S, C_ctrl0.eval (stateProjIso (ket (fun _ : Fin 1 => true)) v) =
      stateProjIso (ket (fun _ : Fin 1 => true)) v := by
    intro v hv
    simp only [C_ctrl0, LayeredCircuit.eval_append, hX0_eval, Bool.not_true, hC0 v hv,
      Bool.not_false]
  have hS_poly : ∀ (f : ℂ[X]) (v : Qubits m), v ∈ S → Polynomial.aeval W f v ∈ S := by
    intro f v hv
    induction f using Polynomial.induction_on' with
    | add p q ihp ihq => simpa [map_add] using S.add_mem ihp ihq
    | monomial k c =>
      have hpow : ∀ n : ℕ, (W ^ n) v ∈ S := by
        intro n; induction n with
        | zero => simpa using hv
        | succ n ihn =>
          rw [pow_succ']
          change W ((W ^ n) v) ∈ S
          exact hSW _ ihn
      simpa [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one] using S.smul_mem c (hpow k)
  have hbuild : ∀ (k : ℕ) (Rk : Fin (k + 1) → Gate 1),
      ∃ Gk : LayeredCircuit (1 + m),
        Gk.depth ≤ k * (C_ctrlW.depth + 3) + 1 ∧
        Gk.size ≤ k * (C_ctrlW.size + 3) + 1 ∧
        ∀ v ∈ S, Gk.eval (stateProjIso (zeroKet 1) v) =
          stateProjIso (ket (fun _ : Fin 1 => false))
            (Polynomial.aeval W (gqspPolyCol k Rk).1 v) +
          stateProjIso (ket (fun _ : Fin 1 => true))
            (Polynomial.aeval W (gqspPolyCol k Rk).2 v) := by
    intro k
    induction k with
    | zero =>
      intro R0
      refine ⟨LayeredCircuit.single (placed1 (R0 0) (0 : Fin (1 + m))) (by simp),
        by simp, by simp, fun v _ => ?_⟩
      rw [zeroKet_eq_ket, eval_single_placed1_zero]
      simp [gqspPolyCol, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    | succ k ih =>
      intro Rk
      rcases ih (fun i => Rk i.castSucc) with ⟨Gk, hd, hs, heval⟩
      set g := Rk (Fin.last (k + 1))
      set pq := gqspPolyCol k (fun i => Rk i.castSucc)
      let Ggate : LayeredCircuit (1 + m) :=
        LayeredCircuit.single (placed1 g (0 : Fin (1 + m))) (by simp)
      refine ⟨(Gk.append C_ctrl0).append Ggate, ?_, ?_, fun v hv => ?_⟩
      · simp only [C_ctrl0, X0, Ggate, LayeredCircuit.depth_append, LayeredCircuit.depth_single]
        calc Gk.depth + (1 + C_ctrlW.depth + 1) + 1
            ≤ (k * (C_ctrlW.depth + 3) + 1) + (C_ctrlW.depth + 3) := by omega
          _ = (k + 1) * (C_ctrlW.depth + 3) + 1 := by ring
      · simp only [C_ctrl0, X0, Ggate, LayeredCircuit.size_append, LayeredCircuit.size_single]
        calc Gk.size + (1 + C_ctrlW.size + 1) + 1
            ≤ (k * (C_ctrlW.size + 3) + 1) + (C_ctrlW.size + 3) := by omega
          _ = (k + 1) * (C_ctrlW.size + 3) + 1 := by ring
      · simp only [LayeredCircuit.eval_append, heval v hv, map_add,
          hCctrl0_f _ (hS_poly pq.1 v hv), hCctrl0_t _ (hS_poly pq.2 v hv)]
        dsimp only [Ggate]
        rw [eval_single_placed1_zero, eval_single_placed1_zero]
        have hlin : ∀ (b : Bool) (c₁ c₂ : ℂ) (w₁ w₂ : Qubits m),
            c₁ • stateProjIso (ket (fun _ : Fin 1 => b)) w₁ +
              c₂ • stateProjIso (ket (fun _ : Fin 1 => b)) w₂ =
            stateProjIso (ket (fun _ : Fin 1 => b)) (c₁ • w₁ + c₂ • w₂) := by
          intro b c₁ c₂ w₁ w₂; simp [map_add, map_smul]
        set v1 := W (Polynomial.aeval W pq.1 v)
        set v2 := Polynomial.aeval W pq.2 v
        have hre :
            (gate1Entry g false false • stateProjIso (ket (fun _ : Fin 1 => false)) v1 +
             gate1Entry g true false • stateProjIso (ket (fun _ : Fin 1 => true)) v1) +
            (gate1Entry g false true • stateProjIso (ket (fun _ : Fin 1 => false)) v2 +
             gate1Entry g true true • stateProjIso (ket (fun _ : Fin 1 => true)) v2) =
            (gate1Entry g false false • stateProjIso (ket (fun _ : Fin 1 => false)) v1 +
             gate1Entry g false true • stateProjIso (ket (fun _ : Fin 1 => false)) v2) +
            (gate1Entry g true false • stateProjIso (ket (fun _ : Fin 1 => true)) v1 +
             gate1Entry g true true • stateProjIso (ket (fun _ : Fin 1 => true)) v2) := by
          abel
        rw [hre, hlin, hlin]
        simp [gqspPolyCol, g, pq, v1, v2, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one]
  rcases hbuild d R with ⟨G, hGd, hGs, hGeval⟩
  refine ⟨G, hGd, hGs, fun v hv => ?_⟩
  rw [LayeredCircuit.toCLM_apply, hGeval v hv, hR]
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right,
    inner_stateProjIso, inner_stateProjIso]
  have hff : inner ℂ (zeroKet 1) (ket (fun _ : Fin 1 => false)) = 1 := by
    rw [zeroKet_eq_ket, inner_self_eq_norm_sq_to_K, norm_ket]; simp
  have hft : inner ℂ (zeroKet 1) (ket (fun _ : Fin 1 => true)) = 0 := by
    rw [zeroKet_eq_ket, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    apply Finset.sum_eq_zero; intro x _
    by_cases hx : x = fun _ => false
    · subst hx
      have hne : (fun _ : Fin 1 => false) ≠ fun _ => true := fun h => by
        have := congrFun h 0; cases this
      simp [ket_apply, hne]
    · simp [ket_apply, hx]
  rw [hff, hft, one_mul, zero_mul, add_zero]

end

end Papers.arxiv_2603_16527
