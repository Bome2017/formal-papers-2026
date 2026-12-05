module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Padovan, "Non-Intrusive Balancing
   for Data-Driven Model Reduction with Oblique Projections", arXiv:2610.15219 (v1),
   https://arxiv.org/abs/2610.15219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LyapunovComparison
public import Papers.arxiv_2610_15219.LinearGramians

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Operator Inference, GasOpInf Global Stability, and CGL Mode Pairing

Formalizes Subsections 2.2, 3.1, and 3.4 of Padovan (2026, `arXiv:2610.15219v1`) under standard
Lean axioms:
1. **Operator Inference & Petrov–Galerkin reprojection (`§2.2`, `eq:operator_inference`, `L970`)**:
   `quadContract`, `quadReducedField`, `opInfObjective`, `tikhonovOpInfObjective`,
   `reprojection_eq_petrovGalerkin`, and `petrovGalerkin_minimizes_opInfObjective`.
2. **GasOpInf parameterization & Lyapunov global stability (`eq:gas_conditions`,
   `eq:gas_parameterization`)**: `IsGasLyapunovPair`, `gasParameterization_isGasLyapunovPair`, and
   `gasOpInf_lyapunov_global_asymptotic_stability`.
3. **CGL phase-rotation mode pairing (`§3.1`, `L755`)**: `complexRotJ`, `phaseRot`,
   `cgl_equivariant_mode_pairing`, and concrete non-vacuity witnesses.

## Main declarations
* `Papers.«arxiv-2610.15219».quadContract`, `Papers.«arxiv-2610.15219».quadReducedField`,
  `Papers.«arxiv-2610.15219».opInfObjective`, `Papers.«arxiv-2610.15219».tikhonovOpInfObjective`,
  `Papers.«arxiv-2610.15219».reprojection_eq_petrovGalerkin`,
  `Papers.«arxiv-2610.15219».petrovGalerkin_minimizes_opInfObjective`.
* `Papers.«arxiv-2610.15219».IsGasLyapunovPair`, `Papers.«arxiv-2610.15219».gasLyapunovMatrix`,
  `Papers.«arxiv-2610.15219».gasLinearMatrix`, `Papers.«arxiv-2610.15219».gasQuadSlices`,
  `Papers.«arxiv-2610.15219».gasParameterization_isGasLyapunovPair`,
  `Papers.«arxiv-2610.15219».gasOpInf_lyapunov_global_asymptotic_stability`.
* `Papers.«arxiv-2610.15219».complexRotJ`, `Papers.«arxiv-2610.15219».phaseRot`,
  `Papers.«arxiv-2610.15219».cgl_equivariant_mode_pairing`.

## Source correspondence
* `manuscript.tex`:
  `\eqref{eq:operator_inference}`, `\eqref{eq:gas_conditions}`, `\eqref{eq:gas_parameterization}`,
  `L653–680`, `L712–720`, `L755`, `L969–972`.
-/

public section

namespace Papers.arxiv_2610_15219

open Filter Topology
open scoped Matrix

/-! ### Private Euclidean & Quadratic-Form Helpers -/

private lemma dotProduct_mulVec_transpose_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

private lemma dotProduct_self_nonneg' {r : ℕ} (x : Fin r → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma dotProduct_self_pos_of_ne_zero {r : ℕ} {x : Fin r → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma dotProduct_self_eq_zero_iff' {r : ℕ} (x : Fin r → ℝ) : x ⬝ᵥ x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by by_contra hx; exact (dotProduct_self_pos_of_ne_zero hx).ne' h, fun h ↦ by simp [h]⟩

private lemma dotProduct_skew_sub_transpose_self {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (v : Fin r → ℝ) : v ⬝ᵥ ((M - Mᵀ) *ᵥ v) = 0 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_mulVec_transpose_left Mᵀ v v,
    Matrix.transpose_transpose, dotProduct_comm (M *ᵥ v) v, sub_self]

private lemma exists_pos_lower_upper_dotProduct_of_posDef {r : ℕ}
    {B : Matrix (Fin r) (Fin r) ℝ} (hB : B.PosDef) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x : Fin r → ℝ, c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) ∧ x ⬝ᵥ (B *ᵥ x) ≤ c₂ * (x ⬝ᵥ x) := by
  obtain ⟨c₁, hc₁, hlow_rpow⟩ :=
    Matrix.exists_pos_le_dotProduct_posSemidefRpow_mulVec_of_ortho_ker hB.posSemidef 1
  have hker : ∀ v : Fin r → ℝ, B *ᵥ v = 0 → v = 0 := fun v hv ↦ by
    by_contra hv0; have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hv0
    rw [star_trivial, hv, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  have hlow : ∀ x : Fin r → ℝ, c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := fun x ↦ by
    simpa only [Matrix.posSemidefRpow_one hB.isHermitian] using
      hlow_rpow x (fun v hv ↦ by rw [hker v hv, zero_dotProduct])
  let c₂ : ℝ := 1 + ∑ i : Fin r, ∑ j : Fin r, |B i j|
  have hc₂ : 0 < c₂ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨c₁, c₂, hc₁, hc₂, fun x ↦ ⟨hlow x, ?_⟩⟩
  have hcoord : ∀ i : Fin r, x i ^ 2 ≤ x ⬝ᵥ x := fun i ↦ by
    rw [show x ⬝ᵥ x = ∑ k : Fin r, x k ^ 2 by simp [dotProduct, sq]]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ i)
  have hterm : ∀ i j : Fin r, x i * (B i j * x j) ≤ |B i j| * (x ⬝ᵥ x) := fun i j ↦ by
    have hij : |x i| * |x j| ≤ x ⬝ᵥ x := by
      nlinarith [sq_nonneg (|x i| - |x j|), hcoord i, hcoord j, sq_abs (x i), sq_abs (x j)]
    calc x i * (B i j * x j) ≤ |x i * (B i j * x j)| := le_abs_self _
      _ = |B i j| * (|x i| * |x j|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ |B i j| * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left hij (abs_nonneg _)
  calc x ⬝ᵥ (B *ᵥ x) = ∑ i : Fin r, ∑ j : Fin r, x i * (B i j * x j) := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ ≤ ∑ i : Fin r, ∑ j : Fin r, |B i j| * (x ⬝ᵥ x) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (∑ i : Fin r, ∑ j : Fin r, |B i j|) * (x ⬝ᵥ x) := by simp [Finset.sum_mul]
    _ ≤ c₂ * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right (by simp [c₂]) (dotProduct_self_nonneg' x)

/-! ### 1. Operator Inference and Reprojection Petrov–Galerkin Recovery (§2.2) -/

/-- Frontal-slice double contraction `H_r : (z ⊗ z) = ∑ k, z_k (H_{r,k} z)` (`L654`, `L675`). -/
def quadContract {r : ℕ} (H_r : Fin r → Matrix (Fin r) (Fin r) ℝ) (z : Fin r → ℝ) : Fin r → ℝ :=
  ∑ k : Fin r, z k • (H_r k *ᵥ z)
theorem quadContract_def {r : ℕ} :
    quadContract (r := r) = fun H_r z ↦ ∑ k : Fin r, z k • (H_r k *ᵥ z) := by rfl
@[simp, grind =] theorem quadContract_apply {r : ℕ} (H_r : Fin r → Matrix (Fin r) (Fin r) ℝ)
    (z : Fin r → ℝ) : quadContract H_r z = ∑ k : Fin r, z k • (H_r k *ᵥ z) := by rfl

/-- Quadratic control-affine vector field `f_r(z, u) = A_r z + H_r : (z ⊗ z) + B_r u` (`L654`). -/
def quadReducedField {r m : ℕ} (A_r : Matrix (Fin r) (Fin r) ℝ)
    (H_r : Fin r → Matrix (Fin r) (Fin r) ℝ) (B_r : Matrix (Fin r) (Fin m) ℝ)
    (z : Fin r → ℝ) (u : Fin m → ℝ) : Fin r → ℝ := A_r *ᵥ z + quadContract H_r z + B_r *ᵥ u
theorem quadReducedField_def {r m : ℕ} : quadReducedField (r := r) (m := m) =
    fun A_r H_r B_r z u ↦ A_r *ᵥ z + quadContract H_r z + B_r *ᵥ u := by rfl
@[simp, grind =] theorem quadReducedField_apply {r m : ℕ} (A_r : Matrix (Fin r) (Fin r) ℝ)
    (H_r : Fin r → Matrix (Fin r) (Fin r) ℝ) (B_r : Matrix (Fin r) (Fin m) ℝ)
    (z : Fin r → ℝ) (u : Fin m → ℝ) :
    quadReducedField A_r H_r B_r z u = A_r *ᵥ z + quadContract H_r z + B_r *ᵥ u := by rfl

/-- Weighted Operator Inference least-squares objective (`eq:operator_inference`, `L657`). -/
def opInfObjective {N r m : ℕ} (γ : Fin N → ℝ) (z zDot : Fin N → Fin r → ℝ)
    (u : Fin N → Fin m → ℝ) (A_r : Matrix (Fin r) (Fin r) ℝ)
    (H_r : Fin r → Matrix (Fin r) (Fin r) ℝ) (B_r : Matrix (Fin r) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin N, γ i * ((zDot i - quadReducedField A_r H_r B_r (z i) (u i)) ⬝ᵥ
    (zDot i - quadReducedField A_r H_r B_r (z i) (u i)))
theorem opInfObjective_def {N r m : ℕ} (γ : Fin N → ℝ) (z zDot : Fin N → Fin r → ℝ)
    (u : Fin N → Fin m → ℝ) (A_r : Matrix (Fin r) (Fin r) ℝ)
    (H_r : Fin r → Matrix (Fin r) (Fin r) ℝ) (B_r : Matrix (Fin r) (Fin m) ℝ) :
    opInfObjective γ z zDot u A_r H_r B_r = ∑ i : Fin N,
      γ i * ((zDot i - quadReducedField A_r H_r B_r (z i) (u i)) ⬝ᵥ
        (zDot i - quadReducedField A_r H_r B_r (z i) (u i))) := by rfl

/-- Tikhonov-regularized Operator Inference objective adding `λ ‖H_r‖_F²` (`L970`). -/
def tikhonovOpInfObjective {N r m : ℕ} (lam : ℝ) (γ : Fin N → ℝ) (z zDot : Fin N → Fin r → ℝ)
    (u : Fin N → Fin m → ℝ) (A_r : Matrix (Fin r) (Fin r) ℝ)
    (H_r : Fin r → Matrix (Fin r) (Fin r) ℝ) (B_r : Matrix (Fin r) (Fin m) ℝ) : ℝ :=
  opInfObjective γ z zDot u A_r H_r B_r +
    lam * ∑ k : Fin r, ∑ a : Fin r, ∑ b : Fin r, (H_r k a b) ^ 2
theorem tikhonovOpInfObjective_def {N r m : ℕ} (lam : ℝ) (γ : Fin N → ℝ)
    (z zDot : Fin N → Fin r → ℝ) (u : Fin N → Fin m → ℝ) (A_r : Matrix (Fin r) (Fin r) ℝ)
    (H_r : Fin r → Matrix (Fin r) (Fin r) ℝ) (B_r : Matrix (Fin r) (Fin m) ℝ) :
    tikhonovOpInfObjective lam γ z zDot u A_r H_r B_r = opInfObjective γ z zDot u A_r H_r B_r +
      lam * ∑ k : Fin r, ∑ a : Fin r, ∑ b : Fin r, (H_r k a b) ^ 2 := by rfl

/-- Nonnegativity of `opInfObjective` for nonnegative weights `γ_i ≥ 0`. -/
theorem opInfObjective_nonneg {N r m : ℕ} {γ : Fin N → ℝ} (hγ : ∀ i, 0 ≤ γ i)
    (z zDot : Fin N → Fin r → ℝ) (u : Fin N → Fin m → ℝ) (A_r : Matrix (Fin r) (Fin r) ℝ)
    (H_r : Fin r → Matrix (Fin r) (Fin r) ℝ) (B_r : Matrix (Fin r) (Fin m) ℝ) :
    0 ≤ opInfObjective γ z zDot u A_r H_r B_r :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hγ i) (dotProduct_self_nonneg' _)

/-- Nonnegativity of `tikhonovOpInfObjective` for `γ_i ≥ 0` and regularization `λ ≥ 0`. -/
theorem tikhonovOpInfObjective_nonneg {N r m : ℕ} {lam : ℝ} {γ : Fin N → ℝ}
    (hγ : ∀ i, 0 ≤ γ i) (hlam : 0 ≤ lam) (z zDot : Fin N → Fin r → ℝ) (u : Fin N → Fin m → ℝ)
    (A_r : Matrix (Fin r) (Fin r) ℝ) (H_r : Fin r → Matrix (Fin r) (Fin r) ℝ)
    (B_r : Matrix (Fin r) (Fin m) ℝ) : 0 ≤ tikhonovOpInfObjective lam γ z zDot u A_r H_r B_r :=
  add_nonneg (opInfObjective_nonneg hγ z zDot u A_r H_r B_r)
    (mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Petrov–Galerkin projected linear operator `Ψᵀ A Φ (Ψᵀ Φ)⁻¹` (`L663`). -/
noncomputable def petrovGalerkinLinear {n r : ℕ} (Φ Ψ : Matrix (Fin n) (Fin r) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  encoderMatrix Ψ * A * decoderMatrix Φ Ψ
theorem petrovGalerkinLinear_def {n r : ℕ} (Φ Ψ : Matrix (Fin n) (Fin r) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    petrovGalerkinLinear Φ Ψ A = encoderMatrix Ψ * A * decoderMatrix Φ Ψ := by rfl

/-- Petrov–Galerkin projected quadratic slices `Ψᵀ (∑_l D_{l,k} H_l) D` (`L663`). -/
noncomputable def petrovGalerkinQuad {n r : ℕ} (Φ Ψ : Matrix (Fin n) (Fin r) ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) : Fin r → Matrix (Fin r) (Fin r) ℝ :=
  fun k ↦ encoderMatrix Ψ * (∑ l : Fin n, decoderMatrix Φ Ψ l k • H l) * decoderMatrix Φ Ψ
theorem petrovGalerkinQuad_def {n r : ℕ} (Φ Ψ : Matrix (Fin n) (Fin r) ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) : petrovGalerkinQuad Φ Ψ H =
      fun k ↦ encoderMatrix Ψ * (∑ l : Fin n, decoderMatrix Φ Ψ l k • H l) * decoderMatrix Φ Ψ := by
  rfl
@[simp, grind =] theorem petrovGalerkinQuad_apply {n r : ℕ} (Φ Ψ : Matrix (Fin n) (Fin r) ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (k : Fin r) : petrovGalerkinQuad Φ Ψ H k =
      encoderMatrix Ψ * (∑ l : Fin n, decoderMatrix Φ Ψ l k • H l) * decoderMatrix Φ Ψ := by rfl

/-- Petrov–Galerkin projected input matrix `B_r = Ψᵀ B` (`L720`, `L972`). -/
def petrovGalerkinInput {n r m : ℕ} (Ψ : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin r) (Fin m) ℝ := encoderMatrix Ψ * B
theorem petrovGalerkinInput_def {n r m : ℕ} (Ψ : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : petrovGalerkinInput Ψ B = encoderMatrix Ψ * B := by rfl

private lemma encoder_mulVec_quadContract_decoder {n r : ℕ} (Φ Ψ : Matrix (Fin n) (Fin r) ℝ)
    (H : Fin n → Matrix (Fin n) (Fin n) ℝ) (z : Fin r → ℝ) :
    encoderMatrix Ψ *ᵥ quadContract H (decoderMatrix Φ Ψ *ᵥ z) =
      quadContract (petrovGalerkinQuad Φ Ψ H) z := by
  set E := encoderMatrix Ψ; set D := decoderMatrix Φ Ψ
  have hslice : ∀ k : Fin r, (E * (∑ l : Fin n, D l k • H l) * D) *ᵥ z =
      ∑ l : Fin n, D l k • ((E * H l * D) *ᵥ z) := fun k ↦ by
    have hmat : E * (∑ l : Fin n, D l k • H l) * D = ∑ l : Fin n, D l k • (E * H l * D) := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hmat]; ext a; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  calc E *ᵥ quadContract H (D *ᵥ z) = ∑ l : Fin n, (D *ᵥ z) l • ((E * H l * D) *ᵥ z) := by
        rw [quadContract_apply, Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun l _ ↦ by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = ∑ l : Fin n, ∑ k : Fin r, (z k * D l k) • ((E * H l * D) *ᵥ z) :=
        Finset.sum_congr rfl fun l _ ↦ by
          rw [show (D *ᵥ z) l = ∑ k : Fin r, z k * D l k by
            simp [Matrix.mulVec, dotProduct, mul_comm], Finset.sum_smul]
    _ = ∑ k : Fin r, z k • ∑ l : Fin n, D l k • ((E * H l * D) *ᵥ z) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun l _ ↦ mul_smul (z k) (D l k) _
    _ = quadContract (petrovGalerkinQuad Φ Ψ H) z := by
        rw [quadContract_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [petrovGalerkinQuad_apply, hslice k]

/-- **Exact Petrov–Galerkin representation of reprojection (`§2.2`, `L661–663`)**. -/
theorem reprojection_eq_petrovGalerkin {n r m : ℕ} (Φ Ψ : Matrix (Fin n) (Fin r) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (H : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ (z : Fin r → ℝ) (u : Fin m → ℝ),
      encoderMatrix Ψ *ᵥ quadReducedField A H B (decoderMatrix Φ Ψ *ᵥ z) u =
        quadReducedField (petrovGalerkinLinear Φ Ψ A) (petrovGalerkinQuad Φ Ψ H)
          (petrovGalerkinInput Ψ B) z u) ∧
    (∀ x : Fin n → ℝ, decoderMatrix Φ Ψ *ᵥ (encoderMatrix Ψ *ᵥ x) = obliqueProj Φ Ψ *ᵥ x) ∧
    (IsUnit (Ψᵀ * Φ) → ∀ z : Fin r → ℝ, encoderMatrix Ψ *ᵥ (decoderMatrix Φ Ψ *ᵥ z) = z) :=
  ⟨fun z u ↦ by rw [quadReducedField_apply, quadReducedField_apply, Matrix.mulVec_add,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← petrovGalerkinLinear_def,
      Matrix.mulVec_mulVec, ← petrovGalerkinInput_def, encoder_mulVec_quadContract_decoder],
   fun x ↦ by rw [Matrix.mulVec_mulVec, ← obliqueProj_eq_decoder_mul_encoder],
   fun hbi z ↦ by rw [Matrix.mulVec_mulVec, encoder_mul_decoder_eq_one hbi, Matrix.one_mulVec]⟩

private lemma quadReducedField_sub {r m : ℕ} (A₁ A₂ : Matrix (Fin r) (Fin r) ℝ)
    (H₁ H₂ : Fin r → Matrix (Fin r) (Fin r) ℝ) (B₁ B₂ : Matrix (Fin r) (Fin m) ℝ)
    (z : Fin r → ℝ) (u : Fin m → ℝ) :
    quadReducedField A₁ H₁ B₁ z u - quadReducedField A₂ H₂ B₂ z u =
      quadReducedField (A₁ - A₂) (fun k ↦ H₁ k - H₂ k) (B₁ - B₂) z u := by
  have hq : quadContract H₁ z - quadContract H₂ z = quadContract (fun k ↦ H₁ k - H₂ k) z := by
    simp only [quadContract_apply, ← Finset.sum_sub_distrib, ← smul_sub, Matrix.sub_mulVec]
  simp only [quadReducedField_apply, Matrix.sub_mulVec, ← hq]; abel

private lemma eq_zero_of_quadReducedField_eq_zero {r m : ℕ}
    {ΔA : Matrix (Fin r) (Fin r) ℝ} {ΔH : Fin r → Matrix (Fin r) (Fin r) ℝ}
    {ΔB : Matrix (Fin r) (Fin m) ℝ}
    (hzero : ∀ (w : Fin r → ℝ) (v : Fin m → ℝ), quadReducedField ΔA ΔH ΔB w v = 0) :
    ΔA = 0 ∧ ΔB = 0 ∧ ∀ w : Fin r → ℝ, quadContract ΔH w = 0 := by
  have hΔB : ΔB = 0 := by
    rw [← Matrix.ext_iff]; intro a b
    simpa [Matrix.mulVec_single] using congrFun (show ΔB *ᵥ Pi.single b 1 = 0 by
      simpa [quadReducedField_apply, quadContract_apply] using hzero 0 (Pi.single b 1)) a
  have hA_vec : ∀ w : Fin r → ℝ, ΔA *ᵥ w = 0 ∧ quadContract ΔH w = 0 := fun w ↦ by
    have hpos := hzero w 0; have hneg := hzero (-w) 0
    have hq_neg : quadContract ΔH (-w) = quadContract ΔH w := by
      simp [quadContract_apply, Matrix.mulVec_neg, smul_neg, neg_neg]
    simp only [quadReducedField_apply, Matrix.mulVec_zero, add_zero, Matrix.mulVec_neg,
      hq_neg] at hpos hneg
    have hA0 : ΔA *ᵥ w = 0 := by
      ext a; have h1 : (ΔA *ᵥ w) a + quadContract ΔH w a = 0 := congrFun hpos a
      have h2 : -(ΔA *ᵥ w) a + quadContract ΔH w a = 0 := congrFun hneg a
      change (ΔA *ᵥ w) a = 0; linarith
    exact ⟨hA0, by simpa [hA0] using hpos⟩
  refine ⟨?_, hΔB, fun w ↦ (hA_vec w).2⟩
  rw [← Matrix.ext_iff]; intro a b
  simpa [Matrix.mulVec_single] using congrFun (hA_vec (Pi.single b 1)).1 a

/-- **Petrov–Galerkin optimality and exact recovery via reprojection (`§2.2`, `L661–663`)**. -/
theorem petrovGalerkin_minimizes_opInfObjective {N n r m : ℕ}
    {γ : Fin N → ℝ} (hγ : ∀ i, 0 ≤ γ i) (Φ Ψ : Matrix (Fin n) (Fin r) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (H : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : Fin N → Fin n → ℝ) (z zDot : Fin N → Fin r → ℝ)
    (u : Fin N → Fin m → ℝ) (hz : ∀ i, z i = encoderMatrix Ψ *ᵥ x i)
    (hzDot : ∀ i,
      zDot i = encoderMatrix Ψ *ᵥ quadReducedField A H B (obliqueProj Φ Ψ *ᵥ x i) (u i)) :
    opInfObjective γ z zDot u (petrovGalerkinLinear Φ Ψ A) (petrovGalerkinQuad Φ Ψ H)
        (petrovGalerkinInput Ψ B) = 0 ∧
    (∀ A_r H_r B_r,
      opInfObjective γ z zDot u (petrovGalerkinLinear Φ Ψ A) (petrovGalerkinQuad Φ Ψ H)
          (petrovGalerkinInput Ψ B) ≤ opInfObjective γ z zDot u A_r H_r B_r) ∧
    ((∀ i, 0 < γ i) →
      (∀ ΔA ΔH ΔB, (∀ i, quadReducedField ΔA ΔH ΔB (z i) (u i) = 0) →
        ∀ w v, quadReducedField ΔA ΔH ΔB w v = 0) →
      ∀ A_r H_r B_r,
        (∀ A' H' B',
          opInfObjective γ z zDot u A_r H_r B_r ≤ opInfObjective γ z zDot u A' H' B') →
        (∀ w v, quadReducedField A_r H_r B_r w v =
          encoderMatrix Ψ *ᵥ quadReducedField A H B (decoderMatrix Φ Ψ *ᵥ w) v) ∧
        A_r = petrovGalerkinLinear Φ Ψ A ∧ B_r = petrovGalerkinInput Ψ B) := by
  have hrepr := reprojection_eq_petrovGalerkin Φ Ψ A H B
  have hsample : ∀ i : Fin N, zDot i = quadReducedField (petrovGalerkinLinear Φ Ψ A)
      (petrovGalerkinQuad Φ Ψ H) (petrovGalerkinInput Ψ B) (z i) (u i) := fun i ↦ by
    rw [hzDot i, hz i, ← hrepr.2.1 (x i), hrepr.1]
  have hobj_zero : opInfObjective γ z zDot u (petrovGalerkinLinear Φ Ψ A)
      (petrovGalerkinQuad Φ Ψ H) (petrovGalerkinInput Ψ B) = 0 := by
    simp [opInfObjective_def, hsample]
  refine ⟨hobj_zero, fun A_r H_r B_r ↦ hobj_zero ▸ opInfObjective_nonneg hγ z zDot u A_r H_r B_r,
    fun hγ_pos hunisolv A_r H_r B_r hmin ↦ ?_⟩
  have heq_zero : opInfObjective γ z zDot u A_r H_r B_r = 0 :=
    le_antisymm ((hmin _ _ _).trans_eq hobj_zero) (opInfObjective_nonneg hγ z zDot u A_r H_r B_r)
  rw [opInfObjective_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (hγ i) (dotProduct_self_nonneg' _))] at heq_zero
  have hvanish_i : ∀ i : Fin N, quadReducedField (petrovGalerkinLinear Φ Ψ A - A_r)
      (fun k ↦ petrovGalerkinQuad Φ Ψ H k - H_r k)
      (petrovGalerkinInput Ψ B - B_r) (z i) (u i) = 0 := fun i ↦ by
    rcases mul_eq_zero.mp (heq_zero i (Finset.mem_univ i)) with hγ0 | hdot0
    · exact absurd hγ0 (hγ_pos i).ne'
    · have herr := (dotProduct_self_eq_zero_iff' _).mp hdot0
      rwa [hsample i, quadReducedField_sub] at herr
  have hvanish := hunisolv _ _ _ hvanish_i
  obtain ⟨hΔA, hΔB, _⟩ := eq_zero_of_quadReducedField_eq_zero hvanish
  refine ⟨fun w v ↦ ?_, (sub_eq_zero.mp hΔA).symm, (sub_eq_zero.mp hΔB).symm⟩
  have hwv := hvanish w v; rw [← quadReducedField_sub, sub_eq_zero] at hwv; rw [← hwv, hrepr.1]

/-! ### 2. GasOpInf Parameterization and Lyapunov Global Stability (§2.2) -/

/-- Continuous-time GasOpInf Lyapunov conditions (`eq:gas_conditions`, `L670`). -/
def IsGasLyapunovPair {r : ℕ} (Qtilde A_r : Matrix (Fin r) (Fin r) ℝ)
    (H_r : Fin r → Matrix (Fin r) (Fin r) ℝ) : Prop :=
  Qtilde.PosDef ∧ (∀ z : Fin r → ℝ, z ≠ 0 → z ⬝ᵥ ((Qtilde * A_r + A_rᵀ * Qtilde) *ᵥ z) < 0) ∧
    (∀ z : Fin r → ℝ, z ⬝ᵥ (Qtilde *ᵥ quadContract H_r z) = 0)
theorem isGasLyapunovPair_def {r : ℕ} (Qtilde A_r : Matrix (Fin r) (Fin r) ℝ)
    (H_r : Fin r → Matrix (Fin r) (Fin r) ℝ) : IsGasLyapunovPair Qtilde A_r H_r =
      (Qtilde.PosDef ∧ (∀ z : Fin r → ℝ, z ≠ 0 → z ⬝ᵥ ((Qtilde * A_r + A_rᵀ * Qtilde) *ᵥ z) < 0) ∧
        (∀ z : Fin r → ℝ, z ⬝ᵥ (Qtilde *ᵥ quadContract H_r z) = 0)) := by rfl
@[simp, grind =] theorem isGasLyapunovPair_iff {r : ℕ} (Qtilde A_r : Matrix (Fin r) (Fin r) ℝ)
    (H_r : Fin r → Matrix (Fin r) (Fin r) ℝ) : IsGasLyapunovPair Qtilde A_r H_r ↔
      Qtilde.PosDef ∧ (∀ z : Fin r → ℝ, z ≠ 0 → z ⬝ᵥ ((Qtilde * A_r + A_rᵀ * Qtilde) *ᵥ z) < 0) ∧
        (∀ z : Fin r → ℝ, z ⬝ᵥ (Qtilde *ᵥ quadContract H_r z) = 0) := by rfl

/-- Parameterized Lyapunov weight matrix `Q̃ = Q⁻¹ Q⁻ᵀ` (`eq:gas_parameterization`, `L677`). -/
noncomputable def gasLyapunovMatrix {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ := Q⁻¹ * (Q⁻¹)ᵀ
theorem gasLyapunovMatrix_def {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℝ) :
    gasLyapunovMatrix Q = Q⁻¹ * (Q⁻¹)ᵀ := by rfl

/-- Parameterized dissipative linear operator `(K - Kᵀ - R⁻¹ R⁻ᵀ) Q⁻¹ Q⁻ᵀ` (`L675`). -/
noncomputable def gasLinearMatrix {r : ℕ} (K R Q : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ := (K - Kᵀ - R⁻¹ * (R⁻¹)ᵀ) * gasLyapunovMatrix Q
theorem gasLinearMatrix_def {r : ℕ} (K R Q : Matrix (Fin r) (Fin r) ℝ) :
    gasLinearMatrix K R Q = (K - Kᵀ - R⁻¹ * (R⁻¹)ᵀ) * gasLyapunovMatrix Q := by rfl

/-- Parameterized skew-quadratic frontal slices `(S_k - S_kᵀ) Q⁻¹ Q⁻ᵀ` (`L675`). -/
noncomputable def gasQuadSlices {r : ℕ} (S : Fin r → Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin r) ℝ) : Fin r → Matrix (Fin r) (Fin r) ℝ :=
  fun k ↦ (S k - (S k)ᵀ) * gasLyapunovMatrix Q
theorem gasQuadSlices_def {r : ℕ} (S : Fin r → Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin r) ℝ) :
    gasQuadSlices S Q = fun k ↦ (S k - (S k)ᵀ) * gasLyapunovMatrix Q := by rfl
@[simp, grind =] theorem gasQuadSlices_apply {r : ℕ} (S : Fin r → Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin r) ℝ) (k : Fin r) :
    gasQuadSlices S Q k = (S k - (S k)ᵀ) * gasLyapunovMatrix Q := by rfl

/-- **Soundness of the GasOpInf parameterization (`eq:gas_parameterization`, `L673–678`)**. -/
theorem gasParameterization_isGasLyapunovPair {r : ℕ}
    (K : Matrix (Fin r) (Fin r) ℝ) (S : Fin r → Matrix (Fin r) (Fin r) ℝ)
    {R Q : Matrix (Fin r) (Fin r) ℝ} (hR : IsUnit R) (hQ : IsUnit Q) :
    IsGasLyapunovPair (gasLyapunovMatrix Q) (gasLinearMatrix K R Q) (gasQuadSlices S Q) := by
  have hQdet := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hRdet := (Matrix.isUnit_iff_isUnit_det R).mp hR
  set Qtilde := gasLyapunovMatrix Q with hQtilde_eq
  have hQtilde_symm : Qtildeᵀ = Qtilde := by
    simp [Qtilde, gasLyapunovMatrix_def, Matrix.transpose_mul]
  have hQinvT_inj : Function.Injective (Q⁻¹)ᵀ.mulVec := fun x y hxy ↦ by
    have hleft : Qᵀ * (Q⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul Q hQdet, Matrix.transpose_one]
    simpa only [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec] using congrArg Qᵀ.mulVec hxy
  have hQtilde_pos : Qtilde.PosDef := by
    simpa only [Qtilde, gasLyapunovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose, Matrix.mul_one] using
      (Matrix.PosDef.one (n := Fin r) (R := ℝ)).conjTranspose_mul_mul_same hQinvT_inj
  refine ⟨hQtilde_pos, fun z hz ↦ ?_, fun z ↦ ?_⟩
  · set w : Fin r → ℝ := (R⁻¹)ᵀ *ᵥ (Qtilde *ᵥ z)
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have hRleft : Rᵀ * (R⁻¹)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul R hRdet, Matrix.transpose_one]
      have hQz0 : Qtilde *ᵥ z = 0 := by
        have h := congrArg Rᵀ.mulVec hw0
        rwa [Matrix.mulVec_zero, show Rᵀ *ᵥ w = (Rᵀ * (R⁻¹)ᵀ) *ᵥ (Qtilde *ᵥ z) from
          Matrix.mulVec_mulVec (Qtilde *ᵥ z) Rᵀ (R⁻¹)ᵀ, hRleft, Matrix.one_mulVec] at h
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hQtilde_pos).2 hz
      rw [star_trivial, hQz0, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
    have hsum_eq : Qtilde * gasLinearMatrix K R Q + (gasLinearMatrix K R Q)ᵀ * Qtilde =
        (-2 : ℝ) • (Qtilde * (R⁻¹ * (R⁻¹)ᵀ) * Qtilde) := by
      rw [gasLinearMatrix_def, ← hQtilde_eq, Matrix.transpose_mul, hQtilde_symm]
      have hmid : (K - Kᵀ - R⁻¹ * (R⁻¹)ᵀ) + (K - Kᵀ - R⁻¹ * (R⁻¹)ᵀ)ᵀ =
          (-2 : ℝ) • (R⁻¹ * (R⁻¹)ᵀ) := by
        rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_transpose,
          Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.ext_iff]; intro a b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      calc Qtilde * ((K - Kᵀ - R⁻¹ * (R⁻¹)ᵀ) * Qtilde) +
            Qtilde * (K - Kᵀ - R⁻¹ * (R⁻¹)ᵀ)ᵀ * Qtilde
          = Qtilde * ((K - Kᵀ - R⁻¹ * (R⁻¹)ᵀ) + (K - Kᵀ - R⁻¹ * (R⁻¹)ᵀ)ᵀ) * Qtilde := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = (-2 : ℝ) • (Qtilde * (R⁻¹ * (R⁻¹)ᵀ) * Qtilde) := by
            rw [hmid, Matrix.mul_smul, Matrix.smul_mul]
    have hquad_eq : z ⬝ᵥ ((Qtilde * (R⁻¹ * (R⁻¹)ᵀ) * Qtilde) *ᵥ z) = w ⬝ᵥ w := by
      calc z ⬝ᵥ ((Qtilde * (R⁻¹ * (R⁻¹)ᵀ) * Qtilde) *ᵥ z)
          = z ⬝ᵥ (Qtilde *ᵥ (R⁻¹ *ᵥ ((R⁻¹)ᵀ *ᵥ (Qtilde *ᵥ z)))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = w ⬝ᵥ w := by rw [dotProduct_mulVec_transpose_left Qtilde, hQtilde_symm,
            dotProduct_mulVec_transpose_left R⁻¹]
    rw [hsum_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad_eq]
    linarith [dotProduct_self_pos_of_ne_zero hw_ne]
  · rw [dotProduct_mulVec_transpose_left, hQtilde_symm, quadContract_apply, dotProduct_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [gasQuadSlices_apply, ← hQtilde_eq, ← Matrix.mulVec_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_skew_sub_transpose_self (S k) (Qtilde *ᵥ z), mul_zero]

private lemma hasDerivAt_quadLyapunov {r : ℕ}
    {Qtilde A_r : Matrix (Fin r) (Fin r) ℝ} {H_r : Fin r → Matrix (Fin r) (Fin r) ℝ}
    (hQsymm : Qtildeᵀ = Qtilde) (hH : ∀ v : Fin r → ℝ, v ⬝ᵥ (Qtilde *ᵥ quadContract H_r v) = 0)
    {z : ℝ → Fin r → ℝ} {t : ℝ} (hz : HasDerivAt z (A_r *ᵥ z t + quadContract H_r (z t)) t) :
    HasDerivAt (fun s ↦ z s ⬝ᵥ (Qtilde *ᵥ z s))
      (z t ⬝ᵥ ((Qtilde * A_r + A_rᵀ * Qtilde) *ᵥ z t)) t := by
  set z' : Fin r → ℝ := A_r *ᵥ z t + quadContract H_r (z t)
  have hzi : ∀ i : Fin r, HasDerivAt (fun s ↦ z s i) (z' i) t := hasDerivAt_pi.mp hz
  have hraw := HasDerivAt.sum (u := Finset.univ) fun i _ ↦
    (hzi i).mul (HasDerivAt.sum (u := Finset.univ) fun j _ ↦ (hzi j).const_mul (Qtilde i j))
  refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    simp [dotProduct, Matrix.mulVec, Finset.sum_apply])).congr_deriv ?_
  trans (z' ⬝ᵥ (Qtilde *ᵥ z t) + z t ⬝ᵥ (Qtilde *ᵥ z'))
  · simp [Finset.sum_apply, Finset.sum_add_distrib, dotProduct, Matrix.mulVec]
  · have hleft : z' ⬝ᵥ (Qtilde *ᵥ z t) = z t ⬝ᵥ (Qtilde *ᵥ z') := by
      rw [dotProduct_comm, dotProduct_mulVec_transpose_left, hQsymm]
    have hquad : z t ⬝ᵥ (Qtilde *ᵥ z') = z t ⬝ᵥ ((Qtilde * A_r) *ᵥ z t) := by
      simp only [z', Matrix.mulVec_add, dotProduct_add, hH (z t), add_zero, Matrix.mulVec_mulVec]
    have htrans : z t ⬝ᵥ ((A_rᵀ * Qtilde) *ᵥ z t) = z t ⬝ᵥ ((Qtilde * A_r) *ᵥ z t) := by
      rw [dotProduct_mulVec_transpose_left, Matrix.transpose_mul, Matrix.transpose_transpose,
        hQsymm, dotProduct_comm]
    rw [hleft, hquad, Matrix.add_mulVec, dotProduct_add, htrans]

/-- **Continuous-time Lyapunov global exponential and asymptotic stability (`L667–671`)**. -/
theorem gasOpInf_lyapunov_global_asymptotic_stability {r : ℕ}
    {Qtilde A_r : Matrix (Fin r) (Fin r) ℝ} {H_r : Fin r → Matrix (Fin r) (Fin r) ℝ}
    (hgas : IsGasLyapunovPair Qtilde A_r H_r) :
    (∀ (z : ℝ → Fin r → ℝ),
      (∀ t ≥ 0, HasDerivAt z (A_r *ᵥ z t + quadContract H_r (z t)) t) →
      ∀ t ≥ 0,
        HasDerivAt (fun s ↦ z s ⬝ᵥ (Qtilde *ᵥ z s))
          (z t ⬝ᵥ ((Qtilde * A_r + A_rᵀ * Qtilde) *ᵥ z t)) t ∧
        (z t ≠ 0 → z t ⬝ᵥ ((Qtilde * A_r + A_rᵀ * Qtilde) *ᵥ z t) < 0)) ∧
    ∃ μ > 0, ∀ (z : ℝ → Fin r → ℝ),
      (∀ t ≥ 0, HasDerivAt z (A_r *ᵥ z t + quadContract H_r (z t)) t) →
      (∀ t ≥ 0, z t ⬝ᵥ (Qtilde *ᵥ z t) ≤ (z 0 ⬝ᵥ (Qtilde *ᵥ z 0)) * Real.exp (-μ * t)) ∧
      Tendsto z atTop (nhds 0) := by
  rcases hgas with ⟨hQpos, hAdiss, hHskew⟩
  have hQsymm : Qtildeᵀ = Qtilde := hQpos.isHermitian.isSymm.eq
  refine ⟨fun z hz t ht ↦ ⟨hasDerivAt_quadLyapunov hQsymm hHskew (hz t ht), hAdiss (z t)⟩, ?_⟩
  let M : Matrix (Fin r) (Fin r) ℝ := -(Qtilde * A_r + A_rᵀ * Qtilde)
  have hMpos : M.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (by
      change Mᵀ = M; simp only [M, Matrix.transpose_neg, Matrix.transpose_add,
        Matrix.transpose_mul, Matrix.transpose_transpose, hQsymm, add_comm]),
     fun x hx ↦ by
      rw [star_trivial]; simp only [M, Matrix.neg_mulVec, dotProduct_neg]
      exact neg_pos.mpr (hAdiss x hx)⟩
  obtain ⟨c₁, c₂, hc₁, hc₂, hQ_bounds⟩ := exists_pos_lower_upper_dotProduct_of_posDef hQpos
  obtain ⟨c₃, _, hc₃, _, hM_bounds⟩ := exists_pos_lower_upper_dotProduct_of_posDef hMpos
  have hμ : 0 < c₃ / c₂ := div_pos hc₃ hc₂
  refine ⟨c₃ / c₂, hμ, fun z hz ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ z s ⬝ᵥ (Qtilde *ᵥ z s)
  let V' : ℝ → ℝ := fun s ↦ z s ⬝ᵥ ((Qtilde * A_r + A_rᵀ * Qtilde) *ᵥ z s)
  have hVd_at : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt V (V' s) s :=
    fun s hs ↦ hasDerivAt_quadLyapunov hQsymm hHskew (hz s hs)
  have hV'_le : ∀ s ∈ Set.Ici (0 : ℝ), V' s ≤ -(c₃ / c₂) * V s := fun s _ ↦ by
    have hM_low : c₃ * (z s ⬝ᵥ z s) ≤ -V' s := by
      simpa only [V', M, Matrix.neg_mulVec, dotProduct_neg] using (hM_bounds (z s)).1
    have hV_div : V s / c₂ ≤ z s ⬝ᵥ z s :=
      (div_le_iff₀ hc₂).mpr (by rw [mul_comm]; exact (hQ_bounds (z s)).2)
    calc V' s ≤ -c₃ * (z s ⬝ᵥ z s) := by linarith
      _ ≤ -c₃ * (V s / c₂) := mul_le_mul_of_nonpos_left hV_div (neg_nonpos.mpr hc₃.le)
      _ = -(c₃ / c₂) * V s := by ring
  have hexp : ∀ t ≥ (0 : ℝ), V t ≤ V 0 * Real.exp (-(c₃ / c₂) * t) := fun t ht ↦ by
    simpa only [sub_zero] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (fun s hs ↦ (hVd_at s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hVd_at s hs).hasDerivWithinAt) hV'_le ht
  refine ⟨hexp, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  have hlin : Tendsto (fun t : ℝ ↦ -(c₃ / c₂) * t) atTop atBot := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hμ tendsto_id)
  have hexp_zero : Tendsto (fun t : ℝ ↦ (V 0 / c₁) * Real.exp (-(c₃ / c₂) * t)) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hlin).const_mul (V 0 / c₁)
  have hsqrt_zero :
      Tendsto (fun t : ℝ ↦ Real.sqrt ((V 0 / c₁) * Real.exp (-(c₃ / c₂) * t))) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hexp_zero
  refine squeeze_zero_norm' ?_ hsqrt_zero
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hcoord : (z t i) ^ 2 ≤ z t ⬝ᵥ z t := by
    rw [show z t ⬝ᵥ z t = ∑ k : Fin r, (z t k) ^ 2 by simp [dotProduct, sq]]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have h1 := (mul_le_mul_of_nonneg_left hcoord hc₁.le).trans
    (((hQ_bounds (z t)).1).trans (hexp t ht))
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]; linarith)

/-! ### 3. CGL Phase-Rotation Equivariant Mode Pairing (§3.1, L755) -/

/-- Index of the real part at spatial grid node `j : Fin n` inside `ℝ^{2n}` (`L715–717`). -/
def cglReIdx {n : ℕ} (j : Fin n) : Fin (2 * n) := ⟨j.val, by omega⟩
theorem cglReIdx_def {n : ℕ} (j : Fin n) : cglReIdx j = ⟨j.val, by omega⟩ := by rfl
@[simp, grind =] theorem cglReIdx_val {n : ℕ} (j : Fin n) : (cglReIdx j).val = j.val := by rfl

/-- Index of the imaginary part at spatial grid node `j : Fin n` inside `ℝ^{2n}` (`L715–717`). -/
def cglImIdx {n : ℕ} (j : Fin n) : Fin (2 * n) := ⟨n + j.val, by omega⟩
theorem cglImIdx_def {n : ℕ} (j : Fin n) : cglImIdx j = ⟨n + j.val, by omega⟩ := by rfl
@[simp, grind =] theorem cglImIdx_val {n : ℕ} (j : Fin n) : (cglImIdx j).val = n + j.val := by rfl

/-- Real-split `2n × 2n` operator for multiplication by `i` (`(q_re, q_im) ↦ (-q_im, q_re)`). -/
def complexRotJ (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun a b ↦ if b.val = n + a.val then -1 else if a.val = n + b.val then 1 else 0
theorem complexRotJ_def (n : ℕ) : complexRotJ n = Matrix.of fun a b ↦
    if b.val = n + a.val then -1 else if a.val = n + b.val then 1 else 0 := by rfl
@[simp, grind =] theorem complexRotJ_apply (n : ℕ) (a b : Fin (2 * n)) : complexRotJ n a b =
    if b.val = n + a.val then -1 else if a.val = n + b.val then 1 else 0 := by rfl

/-- Real-split phase rotation `R(θ) = cos θ · I_{2n} + sin θ · J` (`L755`). -/
noncomputable def phaseRot (n : ℕ) (θ : ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Real.cos θ • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) + Real.sin θ • complexRotJ n
theorem phaseRot_def (n : ℕ) (θ : ℝ) : phaseRot n θ =
    Real.cos θ • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) + Real.sin θ • complexRotJ n := by rfl

/-- Skew-symmetry `(complexRotJ n)ᵀ = -complexRotJ n`. -/
theorem complexRotJ_transpose (n : ℕ) : (complexRotJ n)ᵀ = -complexRotJ n := by
  rw [← Matrix.ext_iff]; intro a b; have ha := a.isLt; have hb := b.isLt
  simp only [Matrix.transpose_apply, Matrix.neg_apply, complexRotJ_apply]
  split_ifs <;> norm_num; omega

private lemma complexRotJ_mulVec_apply {n : ℕ} (v : Fin (2 * n) → ℝ) (a : Fin (2 * n)) :
    (complexRotJ n *ᵥ v) a =
      if h : a.val < n then -v ⟨n + a.val, by omega⟩ else v ⟨a.val - n, by omega⟩ := by
  have ha := a.isLt; rw [Matrix.mulVec, dotProduct]; split_ifs with h
  · let b₀ : Fin (2 * n) := ⟨n + a.val, by omega⟩
    rw [Finset.sum_eq_single b₀]
    · simp [b₀]
    · intro b _ hb; have hb_ne : b.val ≠ n + a.val := fun hv ↦ hb (Fin.ext hv)
      rw [complexRotJ_apply]; split_ifs <;> first | omega | simp
    · intro habs; exact absurd (Finset.mem_univ b₀) habs
  · let b₀ : Fin (2 * n) := ⟨a.val - n, by omega⟩
    rw [Finset.sum_eq_single b₀]
    · rw [complexRotJ_apply]; split_ifs with h1 h2
      · exfalso; simp only [b₀] at h1; omega
      · exact one_mul _
      · exfalso; simp only [b₀] at h2; omega
    · intro b _ hb
      have ha_ne : a.val ≠ n + b.val := fun hv ↦ hb (Fin.ext (by simp only [b₀]; omega))
      rw [complexRotJ_apply]; split_ifs <;> first | omega | simp
    · intro habs; exact absurd (Finset.mem_univ b₀) habs

/-- Complex-unit square identity `J² = -I_{2n}`. -/
theorem complexRotJ_mul_self (n : ℕ) : complexRotJ n * complexRotJ n = -1 := by
  have hvec : ∀ v : Fin (2 * n) → ℝ, complexRotJ n *ᵥ (complexRotJ n *ᵥ v) = -v := fun v ↦ by
    ext a; have ha := a.isLt; rw [complexRotJ_mulVec_apply, Pi.neg_apply]; split_ifs with h
    · rw [complexRotJ_mulVec_apply]
      have hge : ¬ (⟨n + a.val, by omega⟩ : Fin (2 * n)).val < n := by simp
      simp only [hge, ↓reduceDIte]; exact congrArg (fun idx ↦ -v idx) (Fin.ext (by simp))
    · rw [complexRotJ_mulVec_apply]
      have hlt : (⟨a.val - n, by omega⟩ : Fin (2 * n)).val < n := by simp; omega
      simp only [hlt, ↓reduceDIte]; exact congrArg (fun idx ↦ -v idx) (Fin.ext (by simp; omega))
  have hcol (M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (a b : Fin (2 * n)) :
      M a b = (M *ᵥ Pi.single b 1) a := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← Matrix.ext_iff]; intro a b
  rw [hcol (complexRotJ n * complexRotJ n) a b, hcol (-1) a b, ← Matrix.mulVec_mulVec, hvec]
  simp [Pi.single_apply, Matrix.one_apply]

/-- Orthonormality `(complexRotJ n).IsOrthonormalCols` (`Jᵀ J = I`). -/
theorem isOrthonormalCols_complexRotJ (n : ℕ) : (complexRotJ n).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, complexRotJ_transpose, Matrix.neg_mul,
    complexRotJ_mul_self, neg_neg]

/-- Orthogonal transpose-product identity `R(θ) R(θ)ᵀ = I`. -/
theorem phaseRot_mul_transpose (n : ℕ) (θ : ℝ) : phaseRot n θ * (phaseRot n θ)ᵀ = 1 := by
  rw [phaseRot_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_smul, complexRotJ_transpose, smul_neg]
  calc (Real.cos θ • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) + Real.sin θ • complexRotJ n) *
        (Real.cos θ • 1 + -(Real.sin θ • complexRotJ n))
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) • 1 := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, complexRotJ_mul_self, smul_neg]
        rw [← Matrix.ext_iff]; intro a b
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq, one_smul]

/-- Orthonormality `(phaseRot n θ).IsOrthonormalCols` (`R(θ)ᵀ R(θ) = I`). -/
theorem isOrthonormalCols_phaseRot (n : ℕ) (θ : ℝ) : (phaseRot n θ).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  have hneg : (phaseRot n θ)ᵀ = phaseRot n (-θ) := by
    rw [phaseRot_def, phaseRot_def, Real.cos_neg, Real.sin_neg, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_smul, complexRotJ_transpose,
      neg_smul, smul_neg]
  have hneg_t : (phaseRot n (-θ))ᵀ = phaseRot n θ := by
    simpa only [Matrix.transpose_transpose] using congrArg Matrix.transpose hneg.symm
  simpa only [hneg, hneg_t] using phaseRot_mul_transpose n (-θ)

/-- One-parameter rotation group law `R(θ₁ + θ₂) = R(θ₁) R(θ₂)`. -/
theorem phaseRot_add (n : ℕ) (θ₁ θ₂ : ℝ) :
    phaseRot n (θ₁ + θ₂) = phaseRot n θ₁ * phaseRot n θ₂ := by
  rw [phaseRot_def, phaseRot_def, phaseRot_def, Real.cos_add, Real.sin_add]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, complexRotJ_mul_self, smul_neg]
  rw [← Matrix.ext_iff]; intro a b
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Nodewise complex-modulus preservation under multiplication by `i`. -/
theorem complexRotJ_node_modulus_sq {n : ℕ} (v : Fin (2 * n) → ℝ) (j : Fin n) :
    (complexRotJ n *ᵥ v) (cglReIdx j) ^ 2 + (complexRotJ n *ᵥ v) (cglImIdx j) ^ 2 =
      v (cglReIdx j) ^ 2 + v (cglImIdx j) ^ 2 := by
  have hj := j.isLt
  have hre : (complexRotJ n *ᵥ v) (cglReIdx j) = -v (cglImIdx j) := by
    rw [complexRotJ_mulVec_apply]; split_ifs with h
    · rfl
    · exfalso; simp only [cglReIdx_val] at h; omega
  have him : (complexRotJ n *ᵥ v) (cglImIdx j) = v (cglReIdx j) := by
    rw [complexRotJ_mulVec_apply]; split_ifs with h
    · exfalso; simp only [cglImIdx_val] at h; omega
    · exact congrArg v (Fin.ext (by simp [cglReIdx_def]))
  rw [hre, him]; ring

/-- Pointwise Euclidean orthogonality `v ⬝ᵥ (J v) = 0`. -/
theorem dotProduct_complexRotJ_mulVec_self {n : ℕ} (v : Fin (2 * n) → ℝ) :
    v ⬝ᵥ (complexRotJ n *ᵥ v) = 0 := by
  have h := dotProduct_mulVec_transpose_left (complexRotJ n) v v
  rw [complexRotJ_transpose, Matrix.neg_mulVec, neg_dotProduct] at h
  rw [dotProduct_comm] at h ⊢; linarith

private lemma linearIndependent_pair_complexRotJ {n : ℕ} {v : Fin (2 * n) → ℝ} (hv : v ≠ 0) :
    LinearIndependent ℝ ![v, complexRotJ n *ᵥ v] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : c 0 • v + c 1 • (complexRotJ n *ᵥ v) = 0 := by simpa [Fin.sum_univ_two] using hc
  have hv_pos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv
  have horth : v ⬝ᵥ (complexRotJ n *ᵥ v) = 0 := dotProduct_complexRotJ_mulVec_self v
  have hJv_norm : (complexRotJ n *ᵥ v) ⬝ᵥ (complexRotJ n *ᵥ v) = v ⬝ᵥ v := by
    rw [dotProduct_mulVec_transpose_left, Matrix.mulVec_mulVec,
      Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_complexRotJ n), Matrix.one_mulVec]
  have hc0 : c 0 = 0 := by
    have hd := congrArg (v ⬝ᵥ ·) hsum
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, horth, mul_zero, add_zero,
      dotProduct_zero] at hd
    exact (mul_eq_zero.mp hd).resolve_right hv_pos.ne'
  have hc1 : c 1 = 0 := by
    have hd := congrArg ((complexRotJ n *ᵥ v) ⬝ᵥ ·) hsum
    rw [dotProduct_comm v (complexRotJ n *ᵥ v)] at horth
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, horth, hJv_norm, hc0, zero_mul,
      zero_add, dotProduct_zero] at hd
    exact (mul_eq_zero.mp hd).resolve_right hv_pos.ne'
  intro i; fin_cases i
  · exact hc0
  · exact hc1

/-- **CGL phase-rotation equivariant balanced mode pairing (`§3.1`, `L755`)**. -/
theorem cgl_equivariant_mode_pairing {n : ℕ}
    {W_R Wtilde_O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hWR : ∀ θ : ℝ, phaseRot n θ * W_R * (phaseRot n θ)ᵀ = W_R)
    (hWO : ∀ θ : ℝ, phaseRot n θ * Wtilde_O * (phaseRot n θ)ᵀ = Wtilde_O) :
    (complexRotJ n * W_R = W_R * complexRotJ n ∧
      complexRotJ n * Wtilde_O = Wtilde_O * complexRotJ n) ∧
    (∀ (σ : ℝ) (φ ψ : Fin (2 * n) → ℝ),
      W_R *ᵥ ψ = σ • φ → Wtilde_O *ᵥ φ = σ • ψ →
      W_R *ᵥ (complexRotJ n *ᵥ ψ) = σ • (complexRotJ n *ᵥ φ) ∧
      Wtilde_O *ᵥ (complexRotJ n *ᵥ φ) = σ • (complexRotJ n *ᵥ ψ) ∧
      φ ⬝ᵥ (complexRotJ n *ᵥ φ) = 0 ∧ ψ ⬝ᵥ (complexRotJ n *ᵥ ψ) = 0 ∧
      (φ ≠ 0 → LinearIndependent ℝ ![φ, complexRotJ n *ᵥ φ]) ∧
      (ψ ≠ 0 → LinearIndependent ℝ ![ψ, complexRotJ n *ᵥ ψ]) ∧
      (∀ j : Fin n,
        (complexRotJ n *ᵥ φ) (cglReIdx j) ^ 2 + (complexRotJ n *ᵥ φ) (cglImIdx j) ^ 2 =
          φ (cglReIdx j) ^ 2 + φ (cglImIdx j) ^ 2 ∧
        (complexRotJ n *ᵥ ψ) (cglReIdx j) ^ 2 + (complexRotJ n *ᵥ ψ) (cglImIdx j) ^ 2 =
          ψ (cglReIdx j) ^ 2 + ψ (cglImIdx j) ^ 2)) := by
  have hpi2 : phaseRot n (Real.pi / 2) = complexRotJ n := by
    rw [phaseRot_def, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add]
  have hcomm : ∀ {W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ},
      (∀ θ : ℝ, phaseRot n θ * W * (phaseRot n θ)ᵀ = W) →
      complexRotJ n * W = W * complexRotJ n := fun {W} hW ↦ by
    have hJ : complexRotJ n * W * (complexRotJ n)ᵀ = W := by
      simpa only [hpi2] using hW (Real.pi / 2)
    calc complexRotJ n * W
        = complexRotJ n * W * ((complexRotJ n)ᵀ * complexRotJ n) := by
          rw [Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_complexRotJ n), Matrix.mul_one]
      _ = (complexRotJ n * W * (complexRotJ n)ᵀ) * complexRotJ n := by simp [Matrix.mul_assoc]
      _ = W * complexRotJ n := by rw [hJ]
  refine ⟨⟨hcomm hWR, hcomm hWO⟩, fun σ φ ψ hRψ hOφ ↦
    ⟨by rw [Matrix.mulVec_mulVec, ← hcomm hWR, ← Matrix.mulVec_mulVec, hRψ, Matrix.mulVec_smul],
     by rw [Matrix.mulVec_mulVec, ← hcomm hWO, ← Matrix.mulVec_mulVec, hOφ, Matrix.mulVec_smul],
     dotProduct_complexRotJ_mulVec_self φ, dotProduct_complexRotJ_mulVec_self ψ,
     linearIndependent_pair_complexRotJ, linearIndependent_pair_complexRotJ,
     fun j ↦ ⟨complexRotJ_node_modulus_sq φ j, complexRotJ_node_modulus_sq ψ j⟩⟩⟩

/-! ### 4. Concrete Non-Vacuity Witnesses -/

/-- Concrete `r = 2` non-trivial skew-quadratic GasOpInf witness (`K ≠ Kᵀ`, `Q ≠ 1`,
`quadContract H_r ≠ 0`). -/
theorem gasOpInf_fin_two_witness :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (2 : ℝ)⁻¹]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (2 : ℝ)⁻¹]
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (k.val : ℝ) + 1 else 0
    IsUnit R ∧ IsUnit Q ∧ K ≠ Kᵀ ∧ Q ≠ 1 ∧
      quadContract (gasQuadSlices S Q) ![1, 0] ≠ 0 ∧
      IsGasLyapunovPair (gasLyapunovMatrix Q) (gasLinearMatrix K R Q) (gasQuadSlices S Q) ∧
      ∃ μ > 0, ∀ z : ℝ → Fin 2 → ℝ,
        (∀ t ≥ 0,
          HasDerivAt z (gasLinearMatrix K R Q *ᵥ z t + quadContract (gasQuadSlices S Q) (z t)) t) →
        (∀ t ≥ 0, z t ⬝ᵥ (gasLyapunovMatrix Q *ᵥ z t) ≤
          (z 0 ⬝ᵥ (gasLyapunovMatrix Q *ᵥ z 0)) * Real.exp (-μ * t)) ∧
        Tendsto z atTop (nhds 0) := by
  dsimp only
  set K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  set R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (2 : ℝ)⁻¹]
  set Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (2 : ℝ)⁻¹]
  set S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (k.val : ℝ) + 1 else 0
  have hR : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    exact isUnit_iff_ne_zero.mpr (by norm_num [R])
  have hK_ne : K ≠ Kᵀ := fun h ↦ by have h01 := congrFun (congrFun h 0) 1; norm_num [K] at h01
  have hQ_ne : Q ≠ 1 := fun h ↦ by have h11 := congrFun (congrFun h 1) 1; norm_num [Q] at h11
  have hQinv : Q⁻¹ = Matrix.diagonal ![(1 : ℝ), 2] := Matrix.inv_eq_right_inv (by
    rw [← Matrix.ext_iff]; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two])
  have hquad_ne : quadContract (gasQuadSlices S Q) ![1, 0] ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp [quadContract_apply, gasQuadSlices_apply, gasLyapunovMatrix_def, hQinv, S,
      Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.mul_apply] at h1
  have hgas := gasParameterization_isGasLyapunovPair K S hR hR
  exact ⟨hR, hR, hK_ne, hQ_ne, hquad_ne, hgas,
    (gasOpInf_lyapunov_global_asymptotic_stability hgas).2⟩

/-- Concrete `n = 1` (`2 × 2`) non-normal system (`A ≠ Aᵀ`) with `φ ≠ ψ` instantiating
`cgl_equivariant_mode_pairing`. -/
theorem cgl_mode_pairing_fin_one_witness :
    let A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := -1 + complexRotJ 1
    let W_R : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := 1
    let Wtilde_O : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := (4 : ℝ) • 1
    let φ : Fin (2 * 1) → ℝ := ![1, 0]
    let ψ : Fin (2 * 1) → ℝ := ![2, 0]
    A ≠ Aᵀ ∧ W_R ≠ Wtilde_O ∧ φ ≠ ψ ∧
      W_R *ᵥ (complexRotJ 1 *ᵥ ψ) = (2 : ℝ) • (complexRotJ 1 *ᵥ φ) ∧
      Wtilde_O *ᵥ (complexRotJ 1 *ᵥ φ) = (2 : ℝ) • (complexRotJ 1 *ᵥ ψ) ∧
      LinearIndependent ℝ ![φ, complexRotJ 1 *ᵥ φ] ∧
      LinearIndependent ℝ ![ψ, complexRotJ 1 *ᵥ ψ] ∧
      (∀ j : Fin 1,
        (complexRotJ 1 *ᵥ φ) (cglReIdx j) ^ 2 + (complexRotJ 1 *ᵥ φ) (cglImIdx j) ^ 2 =
          φ (cglReIdx j) ^ 2 + φ (cglImIdx j) ^ 2) := by
  dsimp only; set A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := -1 + complexRotJ 1
  set W_R : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := 1
  set Wtilde_O : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := (4 : ℝ) • 1
  set φ : Fin (2 * 1) → ℝ := ![1, 0]; set ψ : Fin (2 * 1) → ℝ := ![2, 0]
  have hA_ne : A ≠ Aᵀ := fun h ↦ by
    have h01 := congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩
    simp only [A, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.transpose_apply,
      complexRotJ_apply] at h01; norm_num at h01
  have hW_ne : W_R ≠ Wtilde_O := fun h ↦ by
    have h00 := congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩; norm_num [W_R, Wtilde_O] at h00
  have hφψ_ne : φ ≠ ψ := fun h ↦ by
    have h0 := congrFun h ⟨0, by decide⟩; norm_num [φ, ψ] at h0
  have hWR_inv : ∀ θ : ℝ, phaseRot 1 θ * W_R * (phaseRot 1 θ)ᵀ = W_R := fun θ ↦ by
    rw [show W_R = 1 from rfl, Matrix.mul_one, phaseRot_mul_transpose]
  have hWO_inv : ∀ θ : ℝ, phaseRot 1 θ * Wtilde_O * (phaseRot 1 θ)ᵀ = Wtilde_O := fun θ ↦ by
    rw [show Wtilde_O = (4 : ℝ) • 1 from rfl, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      phaseRot_mul_transpose]
  have hRψ : W_R *ᵥ ψ = (2 : ℝ) • φ := by ext i; fin_cases i <;> simp [W_R, φ, ψ]
  have hOφ : Wtilde_O *ᵥ φ = (2 : ℝ) • ψ := by
    rw [show Wtilde_O = (4 : ℝ) • 1 from rfl, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i; fin_cases i <;> norm_num [φ, ψ]
  have hφ0 : φ ≠ 0 := fun h ↦ by have h0 := congrFun h ⟨0, by decide⟩; norm_num [φ] at h0
  have hψ0 : ψ ≠ 0 := fun h ↦ by have h0 := congrFun h ⟨0, by decide⟩; norm_num [ψ] at h0
  have hpair := (cgl_equivariant_mode_pairing hWR_inv hWO_inv).2 2 φ ψ hRψ hOφ
  exact ⟨hA_ne, hW_ne, hφψ_ne, hpair.1, hpair.2.1, hpair.2.2.2.2.1 hφ0,
    hpair.2.2.2.2.2.1 hψ0, fun j ↦ (hpair.2.2.2.2.2.2 j).1⟩

end Papers.arxiv_2610_15219
