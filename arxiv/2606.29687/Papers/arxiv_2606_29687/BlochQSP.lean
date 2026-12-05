module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Kol, Maor Ben-Shahar, Kfir Sulimany,
   Dirk Englund, "A Machine-Verified Proof of a Quantum-Optimization Conjecture",
   arXiv:2606.29687 (v1), https://arxiv.org/abs/2606.29687. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.RepresentationTheory.SU2.Basic

import Mathlib.Tactic.LinearCombination

/-!
# Per-Mode SU(2) Bloch Dynamics, Keystone Identity, QSP Sequence, and Equatorial Factorization

This module formalizes the single-qubit Bloch-sphere geometry, `SU(2) -> SO(3)` spin-rotation
lift, keystone identity relating per-mode residual energy to the off-diagonal entry of the
lifted propagator, quantum signal processing (QSP) alternating sequence representation,
equatorial rank-one projector factorization with explicit QAOA angle extraction, and the
trigonometric Laurent frequency bound for per-mode residual energies.

## Main declarations

- `Papers.«arxiv-2606.29687».zHat`, `Papers.«arxiv-2606.29687».costAxis`: Bloch basis vector
  and mode-dependent cost axis $\hat{b}_k = (-\sin k, 0, \cos k)$.
- `Papers.«arxiv-2606.29687».rodriguesMat`: explicit $\mathrm{SO}(3)$ rotation matrix around a
  unit axis in $\mathbb{R}^3$ by angle $\theta$.
- `Papers.«arxiv-2606.29687».pauli_zHat_mul_self`, `Papers.«arxiv-2606.29687».pauli_zHat_conj_mul`,
  `Papers.«arxiv-2606.29687».pauli_zHat_eq_I_smul_torusExp`,
  `Papers.«arxiv-2606.29687».coe_torusExp_add`,
  `Papers.«arxiv-2606.29687».torusExp_mul_left_entry`,
  `Papers.«arxiv-2606.29687».torusExp_mul_right_entry`,
  `Papers.«arxiv-2606.29687».mixerGate_eq_torusExp`: bridge identities relating
  `TauCeti.pauli zHat`, `TauCeti.SU2.torusExp`, and QAOA/QSP phase factors.
- `Papers.«arxiv-2606.29687».frameRot`, `Papers.«arxiv-2606.29687».mixerGate`,
  `Papers.«arxiv-2606.29687».costGate`, `Papers.«arxiv-2606.29687».modePropagator`,
  `Papers.«arxiv-2606.29687».liftedPropagator`: per-mode $\mathrm{SU}(2)$ propagators and frame
  rotation $W_k = \exp(-i k \sigma^y / 2)$.
- `Papers.«arxiv-2606.29687».blochMagnetization`, `Papers.«arxiv-2606.29687».modeResidual`,
  `Papers.«arxiv-2606.29687».modeResidual_eq_keystone`: per-mode Bloch vector $\mathbf{m}_k$,
  geometric residual $\varepsilon_k = 1 - \hat{b}_k \cdot \mathbf{m}_k \ge 0$, and keystone
  identity $\varepsilon_k = 2 |G_{21}(k)|^2$.
- `Papers.«arxiv-2606.29687».qspWord`: QSP alternating product of phase and signal unitaries.
- `Papers.«arxiv-2606.29687».equatorialProj`, `Papers.«arxiv-2606.29687».equatorialProjComp`,
  `Papers.«arxiv-2606.29687».pauli_zHat_mul_equatorialProj_mul`,
  `Papers.«arxiv-2606.29687».pauli_zHat_mul_equatorialProjComp_mul`,
  `Papers.«arxiv-2606.29687».equatorialLetter`, `Papers.«arxiv-2606.29687».equatorialProd`,
  `Papers.«arxiv-2606.29687».equatorialLetter_eq_torusExp_mul_frameRot`,
  `Papers.«arxiv-2606.29687».exists_angles_of_equatorial_product`: equatorial projector
  factorization and exact angle recovery dictionary.

## Source correspondence

- `FGGring.tex` (`arXiv:2606.29687v1`):
  - `\label{sec:symmetry}`, `\label{eq:Uk}`, `\label{eq:m-adjoint}`: `frameRot`, `mixerGate`,
    `costGate`, `modePropagator`, `liftedPropagator`, `blochMagnetization`,
    `blochMagnetization_eq_toSO3`.
  - `\label{sec:keystone}`, `\label{eq:Gdef}`, `\label{eq:keystone}`: `modeResidual`,
    `modeResidual_eq_keystone`, `modeResidual_eq_half_normSq`.
  - `\label{sec:qsp}`, `\label{eq:qsp}`, `\label{eq:Wpoly}`: `qspWord`, `qspPhaseList`,
    `liftedPropagator_eq_qspWord`, `frameRot_eq_spectralProjectors`.
  - `\label{sec:haah}`, `\label{eq:equatorial}`, `\label{eq:letter}`, `\label{eq:angles}`:
    `equatorialProj`, `equatorialProjComp`, `equatorialLetter`, `equatorialProd`,
    `equatorialLetter_eq_torusExp_mul_frameRot`, `anglesOfPhaseList`,
    `exists_angles_of_equatorial_product`.

## Formalization notes

- Sign conventions in Eqs. (10), (12), (26), and (27) of `FGGring.tex` (`arXiv:2606.29687v1`):
  `equatorialProj` uses $-\sin\varphi\,\sigma_y$ paired with $t_\varphi = \varphi/2 - \pi/4$
  (equivalent via $\varphi \mapsto -\varphi$ to $+\sin\varphi\,\sigma_y$ with
  $t_\varphi = -\varphi/2 - \pi/4$; the printed $t_\varphi = \varphi/2 + \pi/4$ in Eq. (27)
  differs by sign), and exponentiating $H_C^{(k)} = -2\,\hat{b}_k \cdot \tau_k$ from Eq. (7)
  negates $\gamma$ relative to Eqs. (10) and (12). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2606_29687

open Matrix Complex
open scoped ComplexConjugate BigOperators

section BlochAndRodrigues

/-- Construct a vector in $\mathbb{R}^3$ from its three Cartesian components. -/
def vec3 (x y z : ℝ) : Fin 3 → ℝ := fun
  | 0 => x
  | 1 => y
  | 2 => z

@[simp] lemma vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp] lemma vec3_one (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp] lemma vec3_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

/-- Construct a $2 \times 2$ complex matrix from its four entries. -/
def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := fun
  | 0, 0 => a
  | 0, 1 => b
  | 1, 0 => c
  | 1, 1 => d

@[simp] lemma mat2_00 (a b c d : ℂ) : mat2 a b c d 0 0 = a := rfl
@[simp] lemma mat2_01 (a b c d : ℂ) : mat2 a b c d 0 1 = b := rfl
@[simp] lemma mat2_10 (a b c d : ℂ) : mat2 a b c d 1 0 = c := rfl
@[simp] lemma mat2_11 (a b c d : ℂ) : mat2 a b c d 1 1 = d := rfl

/-- Coordinatewise extensionality for vectors in $\mathbb{R}^3$. -/
lemma vec3_ext {u v : Fin 3 → ℝ}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext ⟨i, hi⟩
  rcases i with _ | _ | _ | i
  · exact h0
  · exact h1
  · exact h2
  · exact absurd hi (by omega)

/-- Entrywise extensionality for $2 \times 2$ complex matrices. -/
lemma mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rcases i with _ | _ | i <;> rcases j with _ | _ | j
  · exact h00
  · exact h01
  · exact absurd hj (by omega)
  · exact h10
  · exact h11
  · exact absurd hj (by omega)
  · exact absurd hi (by omega)
  · exact absurd hi (by omega)
  · exact absurd hi (by omega)

/-- The north-pole unit vector $\hat{z} = (0, 0, 1)$ on the Bloch sphere. -/
def zHat : Fin 3 → ℝ := Pi.single 2 1

lemma zHat_def : zHat = Pi.single 2 1 := rfl
@[simp] lemma zHat_zero : zHat 0 = 0 := rfl
@[simp] lemma zHat_one : zHat 1 = 0 := rfl
@[simp] lemma zHat_two : zHat 2 = 1 := rfl

/-- The $y$-axis unit vector $\hat{y} = (0, 1, 0)$ on the Bloch sphere. -/
def yHat : Fin 3 → ℝ := Pi.single 1 1

lemma yHat_def : yHat = Pi.single 1 1 := rfl
@[simp] lemma yHat_zero : yHat 0 = 0 := rfl
@[simp] lemma yHat_one : yHat 1 = 1 := rfl
@[simp] lemma yHat_two : yHat 2 = 0 := rfl

/-- The $x$-axis unit vector $\hat{x} = (1, 0, 0)$ on the Bloch sphere. -/
def xHat : Fin 3 → ℝ := Pi.single 0 1

lemma xHat_def : xHat = Pi.single 0 1 := rfl
@[simp] lemma xHat_zero : xHat 0 = 1 := rfl
@[simp] lemma xHat_one : xHat 1 = 0 := rfl
@[simp] lemma xHat_two : xHat 2 = 0 := rfl

/-- The momentum-dependent cost axis $\hat{b}_k = (-\sin k, 0, \cos k)$. -/
noncomputable def costAxis (k : ℝ) : Fin 3 → ℝ := vec3 (-Real.sin k) 0 (Real.cos k)

lemma costAxis_def (k : ℝ) : costAxis k = vec3 (-Real.sin k) 0 (Real.cos k) := rfl

@[simp] lemma costAxis_zero_coord (k : ℝ) : costAxis k 0 = -Real.sin k := rfl
@[simp] lemma costAxis_one_coord (k : ℝ) : costAxis k 1 = 0 := rfl
@[simp] lemma costAxis_two_coord (k : ℝ) : costAxis k 2 = Real.cos k := rfl

@[simp] lemma zHat_dot_self : zHat ⬝ᵥ zHat = 1 := by
  simp [zHat, dotProduct, Fin.sum_univ_three]

@[simp] lemma yHat_dot_self : yHat ⬝ᵥ yHat = 1 := by
  simp [yHat, dotProduct, Fin.sum_univ_three]

@[simp] lemma xHat_dot_self : xHat ⬝ᵥ xHat = 1 := by
  simp [xHat, dotProduct, Fin.sum_univ_three]

@[simp] lemma costAxis_dot_self (k : ℝ) : costAxis k ⬝ᵥ costAxis k = 1 := by
  simp only [costAxis, dotProduct, Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two]
  ring_nf
  exact Real.sin_sq_add_cos_sq k

@[simp] lemma costAxis_zero : costAxis 0 = zHat := by
  ext i; fin_cases i <;> simp [zHat]

@[simp] lemma costAxis_pi : costAxis Real.pi = -zHat := by
  ext i; fin_cases i <;> simp [zHat]

lemma costAxis_neg (k : ℝ) :
    costAxis (-k) = vec3 (-(costAxis k 0)) (costAxis k 1) (costAxis k 2) := by
  ext i; fin_cases i <;> simp

lemma costAxis_add_two_pi (k : ℝ) : costAxis (k + 2 * Real.pi) = costAxis k := by
  ext i; fin_cases i <;> simp

/-- Rodrigues rotation matrix around axis $n \in \mathbb{R}^3$ by angle $\theta \in \mathbb{R}$. -/
noncomputable def rodriguesMat (n : Fin 3 → ℝ) (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    Real.cos θ * (if i = j then 1 else 0) +
      Real.sin θ * (n ⨯₃ Pi.single j 1) i +
      (1 - Real.cos θ) * (n i * n j)

/-- Explicit vector action of `rodriguesMat n θ` via Rodrigues' formula. -/
theorem rodriguesMat_mulVec (n v : Fin 3 → ℝ) (θ : ℝ) :
    rodriguesMat n θ *ᵥ v =
      Real.cos θ • v + Real.sin θ • (n ⨯₃ v) + ((1 - Real.cos θ) * (n ⬝ᵥ v)) • n := by
  ext i
  fin_cases i <;>
    simp [rodriguesMat, Matrix.mulVec, dotProduct, cross_apply, Fin.sum_univ_three,
      Matrix.vecHead, Matrix.vecTail] <;>
    ring

@[simp] lemma rodriguesMat_mulVec_self {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rodriguesMat n θ *ᵥ n = n := by
  rw [rodriguesMat_mulVec, cross_self, smul_zero, add_zero, hn, mul_one, ← add_smul]
  have h1 : Real.cos θ + (1 - Real.cos θ) = 1 := by ring
  rw [h1, one_smul]

lemma rodriguesMat_mulVec_neg_self {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rodriguesMat (-n) θ *ᵥ n = n := by
  rw [rodriguesMat_mulVec, map_neg, LinearMap.neg_apply, cross_self, neg_zero, smul_zero,
    add_zero, neg_dotProduct, hn, mul_neg, mul_one, smul_neg, ← sub_eq_add_neg, neg_smul,
    sub_neg_eq_add, ← add_smul]
  have h1 : Real.cos θ + (1 - Real.cos θ) = 1 := by ring
  rw [h1, one_smul]

end BlochAndRodrigues

section SU2RotationsAndKeystone

/-- The Pauli-$Z$ matrix `TauCeti.pauli zHat` squares to the identity. -/
lemma pauli_zHat_mul_self : TauCeti.pauli zHat * TauCeti.pauli zHat = 1 := by
  rw [TauCeti.pauli_mul_self zHat, zHat_dot_self]
  simp

/-- Conjugation by `TauCeti.pauli zHat` distributes over matrix multiplication. -/
lemma pauli_zHat_conj_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    TauCeti.pauli zHat * (A * B) * TauCeti.pauli zHat =
      (TauCeti.pauli zHat * A * TauCeti.pauli zHat) *
        (TauCeti.pauli zHat * B * TauCeti.pauli zHat) := by
  calc
    TauCeti.pauli zHat * (A * B) * TauCeti.pauli zHat
        = TauCeti.pauli zHat * A * (1 * B) * TauCeti.pauli zHat := by
            simp only [one_mul, mul_assoc]
    _ = TauCeti.pauli zHat * A * ((TauCeti.pauli zHat * TauCeti.pauli zHat) * B) *
          TauCeti.pauli zHat := by
            rw [pauli_zHat_mul_self]
    _ = (TauCeti.pauli zHat * A * TauCeti.pauli zHat) *
          (TauCeti.pauli zHat * B * TauCeti.pauli zHat) := by
            simp only [mul_assoc]

lemma pauli_xHat_eq : TauCeti.pauli xHat = mat2 0 1 1 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

lemma pauli_yHat_eq : TauCeti.pauli yHat = mat2 0 (-Complex.I) Complex.I 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

lemma pauli_zHat_eq : TauCeti.pauli zHat = mat2 1 0 0 (-1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- Exponential rotation matrix $\exp(-i \frac{\theta}{2} n \cdot \sigma) \in M_2(\mathbb{C})$. -/
noncomputable def su2RotMat (n : Fin 3 → ℝ) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * (Real.sin (θ / 2) : ℂ)) • TauCeti.pauli n

lemma conjTranspose_su2RotMat (n : Fin 3 → ℝ) (θ : ℝ) :
    (su2RotMat n θ)ᴴ = su2RotMat n (-θ) := by
  rw [su2RotMat, su2RotMat, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_one, (TauCeti.isHermitian_pauli n).eq]
  simp only [RCLike.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I,
    neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_mul]

lemma su2RotMat_mul_neg {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    su2RotMat n θ * su2RotMat n (-θ) = 1 := by
  rw [su2RotMat, su2RotMat]
  set c : ℂ := (Real.cos (θ / 2) : ℂ)
  set s : ℂ := (Real.sin (θ / 2) : ℂ)
  set P := TauCeti.pauli n
  have hcos : (Real.cos ((-θ) / 2) : ℂ) = c := by simp [c, neg_div]
  have hsin : (Real.sin ((-θ) / 2) : ℂ) = -s := by simp [s, neg_div]
  have hP2 : P * P = 1 := by rw [TauCeti.pauli_mul_self, hn]; simp
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  rw [hcos, hsin]
  calc
    (c • 1 - (I * s) • P) * (c • 1 - (I * -s) • P)
        = (c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (I ^ 2 * s ^ 2) • (P * P) := by
            simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one,
              one_mul]
            ext i j
            simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
            ring
    _ = (c ^ 2 + s ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [hP2, I_sq]
            ext i j
            simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
            ring
    _ = 1 := by rw [hcs, one_smul]

/-- Every axis-angle exponential `su2RotMat n θ` with $n \cdot n = 1$ lies in
`Matrix.specialUnitaryGroup (Fin 2) ℂ` (`TauCeti.SU2`). -/
theorem su2RotMat_mem_SU2 {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    su2RotMat n θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · rw [star_eq_conjTranspose, conjTranspose_su2RotMat, su2RotMat_mul_neg hn]
  · have hdet : (TauCeti.pauli n).det = -1 := by rw [TauCeti.det_pauli, hn]; simp
    have htr : (TauCeti.pauli n).trace = 0 := TauCeti.trace_pauli n
    have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    have hchar : (su2RotMat n θ).det =
        (Real.cos (θ / 2) : ℂ) ^ 2 + (I * Real.sin (θ / 2)) ^ 2 * (TauCeti.pauli n).det -
          (Real.cos (θ / 2) : ℂ) * (I * Real.sin (θ / 2)) * (TauCeti.pauli n).trace := by
      simp only [su2RotMat, Matrix.det_fin_two, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_sub]
      ring
    rw [hchar, hdet, htr, mul_neg_one, ← sub_eq_add_neg, mul_zero, sub_zero, mul_pow, I_sq,
      neg_one_mul, sub_neg_eq_add]
    exact hcs

/-- Bundled $\mathrm{SU}(2)$ rotation gate around unit vector $n$ by angle $\theta$. -/
noncomputable def su2Rot {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) : TauCeti.SU2 :=
  ⟨su2RotMat n θ, su2RotMat_mem_SU2 hn θ⟩

@[simp] lemma coe_su2Rot {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    (su2Rot hn θ : Matrix (Fin 2) (Fin 2) ℂ) = su2RotMat n θ := rfl

lemma su2Rot_neg {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    (su2Rot hn θ)⁻¹ = su2Rot hn (-θ) := by
  ext i j
  change (star (su2Rot hn θ : Matrix (Fin 2) (Fin 2) ℂ)) i j = su2RotMat n (-θ) i j
  rw [star_eq_conjTranspose, coe_su2Rot, conjTranspose_su2RotMat]

/-- Exact Rodrigues conjugation identity for `su2Rot` acting on `TauCeti.pauli v`. -/
theorem su2RotMat_mul_pauli_mul_neg {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (v : Fin 3 → ℝ) (θ : ℝ) :
    su2RotMat n θ * TauCeti.pauli v * su2RotMat n (-θ) =
      TauCeti.pauli (rodriguesMat n θ *ᵥ v) := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, (Real.cos (θ / 2) : ℂ) = c := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℂ, (Real.sin (θ / 2) : ℂ) = s := ⟨_, rfl⟩
  have hcos : (Real.cos ((-θ) / 2) : ℂ) = c := by simp [← hc, neg_div]
  have hsin : (Real.sin ((-θ) / 2) : ℂ) = -s := by simp [← hs, neg_div]
  have hcos2 : (Real.cos θ : ℂ) = c ^ 2 - s ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    rw [← hc, ← hs]
    exact_mod_cast h
  have hsin2 : (Real.sin θ : ℂ) = 2 * s * c := by
    have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    rw [← hc, ← hs]
    exact_mod_cast h
  have hcs1 : c ^ 2 + s ^ 2 = 1 := by
    rw [← hc, ← hs]
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hndot : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by
    have h : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hn
    exact_mod_cast h
  have h2s2 : (1 - (c ^ 2 - s ^ 2)) = 2 * s ^ 2 := by linear_combination -hcs1
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (I : ℂ) ^ 3 = -I := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hI2, pow_one, neg_one_mul]
  have hI4 : (I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hI2, neg_one_sq]
  have hI5 : (I : ℂ) ^ 5 = I := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, hI4, pow_one, one_mul]
  rw [su2RotMat, su2RotMat, hcos, hsin, hc, hs, rodriguesMat_mulVec]
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [TauCeti.pauli_apply, cross_apply, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one,
      zero_ne_one, one_ne_zero, ↓reduceIte, mul_one, mul_zero, zero_sub, smul_eq_mul,
      Fin.isValue, Pi.add_apply, Pi.smul_apply, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_one, hcos2, hsin2]
  · rw [h2s2]
    ring_nf
    rw [hI2, hI4]
    linear_combination -(s ^ 2 * ↑(v 2)) * hndot
  · rw [h2s2]
    ring_nf
    rw [hI2, hI3, hI4, hI5]
    linear_combination (-s ^ 2 * ↑(v 0) + I * s ^ 2 * ↑(v 1)) * hndot
  · rw [h2s2]
    ring_nf
    rw [hI2, hI3, hI4, hI5]
    linear_combination (-s ^ 2 * ↑(v 0) - I * s ^ 2 * ↑(v 1)) * hndot
  · rw [h2s2]
    ring_nf
    rw [hI2, hI4]
    linear_combination (s ^ 2 * ↑(v 2)) * hndot

/-- `TauCeti.SU2.toSO3 (su2Rot hn θ)` is the exact Rodrigues rotation matrix `rodriguesMat n θ`. -/
theorem coe_toSO3_su2Rot {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    (TauCeti.SU2.toSO3 (su2Rot hn θ) : Matrix (Fin 3) (Fin 3) ℝ) = rodriguesMat n θ := by
  rw [TauCeti.SU2.coe_toSO3, TauCeti.pauliRotation_eq_iff]
  intro v
  simp only [Submonoid.coe_inclusion, coe_su2Rot, star_eq_conjTranspose, conjTranspose_su2RotMat]
  exact (su2RotMat_mul_pauli_mul_neg hn v θ).symm

/-- Frame rotation $W_k = \exp(-i \frac{k}{2} \sigma^y) \in \mathrm{SU}(2)$. -/
noncomputable def frameRot (k : ℝ) : TauCeti.SU2 :=
  su2Rot yHat_dot_self k

/-- Per-mode QAOA mixer gate $M(\beta) = \exp(-2i \beta \sigma^z) \in \mathrm{SU}(2)$. -/
noncomputable def mixerGate (β : ℝ) : TauCeti.SU2 :=
  su2Rot zHat_dot_self (4 * β)

/-- Per-mode QAOA cost gate
$C_k(\gamma) = \exp(-2i \gamma \hat{b}_k \cdot \sigma) \in \mathrm{SU}(2)$. -/
noncomputable def costGate (k γ : ℝ) : TauCeti.SU2 :=
  su2Rot (costAxis_dot_self k) (4 * γ)

lemma frameRot_def (k : ℝ) : frameRot k = su2Rot yHat_dot_self k := rfl
lemma mixerGate_def (β : ℝ) : mixerGate β = su2Rot zHat_dot_self (4 * β) := rfl
lemma costGate_def (k γ : ℝ) : costGate k γ = su2Rot (costAxis_dot_self k) (4 * γ) := rfl

lemma coe_frameRot (k : ℝ) :
    (frameRot k : Matrix (Fin 2) (Fin 2) ℂ) =
      mat2 (Real.cos (k / 2)) (-Real.sin (k / 2)) (Real.sin (k / 2)) (Real.cos (k / 2)) := by
  rw [frameRot, coe_su2Rot, su2RotMat, pauli_yHat_eq]
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mat2_00, mat2_01, mat2_10, mat2_11, zero_ne_one, one_ne_zero, ↓reduceIte, mul_one, mul_zero,
      sub_zero, zero_sub]
  · calc
      -(Complex.I * (Real.sin (k / 2) : ℂ) * -Complex.I) =
          -(Complex.I * Complex.I * -(Real.sin (k / 2) : ℂ)) := by ring
      _ = -(Real.sin (k / 2) : ℂ) := by rw [Complex.I_mul_I]; ring
  · calc
      -(Complex.I * (Real.sin (k / 2) : ℂ) * Complex.I) =
          -(Complex.I * Complex.I * (Real.sin (k / 2) : ℂ)) := by ring
      _ = (Real.sin (k / 2) : ℂ) := by rw [Complex.I_mul_I]; ring

lemma coe_frameRot_inv (k : ℝ) :
    (((frameRot k)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      mat2 (Real.cos (k / 2)) (Real.sin (k / 2)) (-Real.sin (k / 2)) (Real.cos (k / 2)) := by
  have h : (frameRot k)⁻¹ = su2Rot yHat_dot_self (-k) := su2Rot_neg yHat_dot_self k
  rw [h]
  change (frameRot (-k) : Matrix (Fin 2) (Fin 2) ℂ) = _
  rw [coe_frameRot (-k)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [neg_div]

lemma coe_mixerGate (β : ℝ) :
    (mixerGate β : Matrix (Fin 2) (Fin 2) ℂ) =
      mat2 (Complex.exp (-2 * Complex.I * β)) 0 0 (Complex.exp (2 * Complex.I * β)) := by
  have h2 : (4 * β) / 2 = 2 * β := by ring
  have hneg : (-2 * Complex.I * (β : ℂ)) = ((-2 * β : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hpos : (2 * Complex.I * (β : ℂ)) = ((2 * β : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hneg, hpos, Complex.exp_mul_I, Complex.exp_mul_I]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixerGate, su2RotMat, TauCeti.pauli_apply, zHat, h2]
  · ring
  · ring

lemma coe_costAxis_eq_frameRot_inv_mulVec (k : ℝ) :
    costAxis k = (TauCeti.SU2.toSO3 (frameRot k)⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ zHat := by
  have h : (frameRot k)⁻¹ = su2Rot yHat_dot_self (-k) := su2Rot_neg yHat_dot_self k
  rw [h, coe_toSO3_su2Rot, rodriguesMat_mulVec]
  ext i
  fin_cases i <;>
    simp [yHat, zHat, costAxis, cross_apply, dotProduct, Fin.sum_univ_three,
      Matrix.vecHead, Matrix.vecTail]

/-- Frame rotation conjugation identity:
$C_k(\gamma) = W_k^{-1} M(\gamma) W_k$. -/
theorem costGate_eq_conj (k γ : ℝ) :
    costGate k γ = (frameRot k)⁻¹ * mixerGate γ * frameRot k := by
  ext i j
  have hmat : ((costGate k γ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (((frameRot k)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
        (mixerGate γ : Matrix (Fin 2) (Fin 2) ℂ) *
        (frameRot k : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [costGate, coe_su2Rot, coe_frameRot, coe_frameRot_inv, coe_mixerGate]
    have h2 : (4 * γ) / 2 = 2 * γ := by ring
    have hcos_k : Complex.cos ↑(k / 2) ^ 2 - Complex.sin ↑(k / 2) ^ 2 = Complex.cos ↑k := by
      have h := Real.cos_two_mul' (k / 2)
      rw [show 2 * (k / 2) = k by ring] at h
      exact_mod_cast h.symm
    have hsin_k : 2 * Complex.sin ↑(k / 2) * Complex.cos ↑(k / 2) = Complex.sin ↑k := by
      have h := Real.sin_two_mul (k / 2)
      rw [show 2 * (k / 2) = k by ring] at h
      exact_mod_cast h.symm
    have h1_k : Complex.cos ↑(k / 2) ^ 2 + Complex.sin ↑(k / 2) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (k / 2)
    have hneg : (-2 * Complex.I * (γ : ℂ)) = ((-(2 * γ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hpos : (2 * Complex.I * (γ : ℂ)) = ((2 * γ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hneg, hpos, Complex.exp_mul_I, Complex.exp_mul_I]
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp only [su2RotMat, TauCeti.pauli_apply, costAxis, Matrix.mul_apply, Fin.sum_univ_two, h2,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one,
        mul_zero, add_zero, zero_add, Matrix.of_apply, Matrix.cons_val_zero,
        vec3_zero, vec3_one, vec3_two, mat2_00, mat2_01, mat2_10, mat2_11,
        Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
        Complex.ofReal_sin]
      linear_combination -Complex.cos ↑(2 * γ) * h1_k +
        Complex.I * Complex.sin ↑(2 * γ) * hcos_k
    · simp only [su2RotMat, TauCeti.pauli_apply, costAxis, Matrix.mul_apply, Fin.sum_univ_two, h2,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, zero_ne_one,
        ↓reduceIte, mul_zero, zero_sub, add_zero, zero_add,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        vec3_zero, vec3_one, vec3_two, mat2_00, mat2_01, mat2_10, mat2_11,
        Complex.ofReal_neg, Complex.ofReal_zero, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin]
      linear_combination -(Complex.I * Complex.sin ↑(2 * γ)) * hsin_k
    · simp only [su2RotMat, TauCeti.pauli_apply, costAxis, Matrix.mul_apply, Fin.sum_univ_two, h2,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, one_ne_zero,
        ↓reduceIte, mul_zero, zero_sub, add_zero, zero_add,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        vec3_zero, vec3_one, vec3_two, mat2_00, mat2_01, mat2_10, mat2_11,
        Complex.ofReal_neg, Complex.ofReal_zero, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin]
      linear_combination -(Complex.I * Complex.sin ↑(2 * γ)) * hsin_k
    · simp only [su2RotMat, TauCeti.pauli_apply, costAxis, Matrix.mul_apply, Fin.sum_univ_two, h2,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one,
        mul_zero, add_zero, zero_add, Matrix.of_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, vec3_zero, vec3_one, vec3_two, mat2_00, mat2_01, mat2_10,
        mat2_11, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
        Complex.ofReal_sin]
      linear_combination -Complex.cos ↑(2 * γ) * h1_k -
        Complex.I * Complex.sin ↑(2 * γ) * hcos_k
  simpa only [Submonoid.coe_mul] using Matrix.ext_iff.mpr hmat i j

/-- Depth-$p$ per-mode $\mathrm{SU}(2)$ QAOA propagator
$U_k(\gamma, \beta) = \prod_{\ell = p - 1}^{0} M(\beta_\ell) C_k(\gamma_\ell)$. -/
noncomputable def modePropagator (k : ℝ) :
    {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) → TauCeti.SU2
  | 0, _, _ => 1
  | p + 1, γ, β =>
    mixerGate (β (Fin.last p)) * costGate k (γ (Fin.last p)) *
      modePropagator k (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)

lemma modePropagator_zero (k : ℝ) (γ β : Fin 0 → ℝ) : modePropagator k γ β = 1 := rfl

lemma modePropagator_succ (k : ℝ) {p : ℕ} (γ β : Fin (p + 1) → ℝ) :
    modePropagator k γ β =
      mixerGate (β (Fin.last p)) * costGate k (γ (Fin.last p)) *
        modePropagator k (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) := rfl

/-- Lifted per-mode propagator $G_k(\gamma, \beta) = W_k U_k(\gamma, \beta) \in \mathrm{SU}(2)$. -/
noncomputable def liftedPropagator (k : ℝ) {p : ℕ} (γ β : Fin p → ℝ) : TauCeti.SU2 :=
  frameRot k * modePropagator k γ β

lemma liftedPropagator_def (k : ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    liftedPropagator k γ β = frameRot k * modePropagator k γ β := rfl

/-- Per-mode Bloch magnetization vector $\mathbf{m}_k(\gamma, \beta) \in \mathbb{R}^3$. -/
noncomputable def blochMagnetization (k : ℝ) :
    {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) → (Fin 3 → ℝ)
  | 0, _, _ => zHat
  | p + 1, γ, β =>
    rodriguesMat zHat (4 * β (Fin.last p)) *ᵥ
      (rodriguesMat (costAxis k) (4 * γ (Fin.last p)) *ᵥ
        blochMagnetization k (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc))

lemma blochMagnetization_zero_depth (k : ℝ) (γ β : Fin 0 → ℝ) :
    blochMagnetization k γ β = zHat := rfl

lemma blochMagnetization_succ (k : ℝ) {p : ℕ} (γ β : Fin (p + 1) → ℝ) :
    blochMagnetization k γ β =
      rodriguesMat zHat (4 * β (Fin.last p)) *ᵥ
        (rodriguesMat (costAxis k) (4 * γ (Fin.last p)) *ᵥ
          blochMagnetization k (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)) := rfl

/-- Per-mode QAOA residual energy $\varepsilon_k(\gamma, \beta) = 1 - \hat{b}_k \cdot \mathbf{m}_k$.
-/
noncomputable def modeResidual (k : ℝ) {p : ℕ} (γ β : Fin p → ℝ) : ℝ :=
  1 - costAxis k ⬝ᵥ blochMagnetization k γ β

lemma modeResidual_def (k : ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    modeResidual k γ β = 1 - costAxis k ⬝ᵥ blochMagnetization k γ β := rfl

/-- Adjoint $\mathrm{SU}(2) \to \mathrm{SO}(3)$ identification:
$\mathbf{m}_k(\gamma, \beta) = \mathrm{Ad}(U_k(\gamma, \beta)) \hat{z}$. -/
theorem blochMagnetization_eq_toSO3 (k : ℝ) :
    ∀ {p : ℕ} (γ β : Fin p → ℝ),
      blochMagnetization k γ β =
        (TauCeti.SU2.toSO3 (modePropagator k γ β) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ zHat
  | 0, _, _ => by simp [blochMagnetization, modePropagator]
  | p + 1, γ, β => by
      rw [blochMagnetization, modePropagator, map_mul, map_mul]
      simp only [Submonoid.coe_mul, ← mulVec_mulVec]
      rw [blochMagnetization_eq_toSO3 k (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)]
      rw [mixerGate, coe_toSO3_su2Rot, costGate, coe_toSO3_su2Rot]

private lemma specialOrthogonal_mulVec_dotProduct
    (R : specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u) ⬝ᵥ ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) =
      u ⬝ᵥ v := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := (R : Matrix (Fin 3) (Fin 3) ℝ)
  have horth : Mᴴ * M = 1 := mem_unitaryGroup_iff'.mp R.2.1
  calc
    (M *ᵥ u) ⬝ᵥ (M *ᵥ v)
        = (u ᵥ* Mᵀ) ⬝ᵥ (M *ᵥ v) := by rw [← vecMul_transpose M u]
    _ = u ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ v)) := (dotProduct_mulVec u Mᵀ (M *ᵥ v)).symm
    _ = u ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by rw [mulVec_mulVec, conjTranspose_eq_transpose_of_trivial]
    _ = u ⬝ᵥ v := by rw [horth, one_mulVec]

/-- **Keystone Identity**: the per-mode residual energy equals twice the squared modulus of the
$(1, 0)$ entry of the lifted $\mathrm{SU}(2)$ propagator,
$\varepsilon_k(\gamma, \beta) = 2 \|(G_k(\gamma, \beta))_{1, 0}\|^2$. -/
theorem modeResidual_eq_keystone (k : ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    modeResidual k γ β =
      2 * ‖((liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) 1 0)‖ ^ 2 := by
  have hrot : costAxis k ⬝ᵥ blochMagnetization k γ β =
      zHat ⬝ᵥ
        ((TauCeti.SU2.toSO3 (liftedPropagator k γ β) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ zHat) := by
    rw [liftedPropagator, map_mul, Submonoid.coe_mul, ← mulVec_mulVec,
      ← blochMagnetization_eq_toSO3]
    set R := TauCeti.SU2.toSO3 (frameRot k)
    have hinv : (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ costAxis k = zHat := by
      change (TauCeti.SU2.toSO3 (su2Rot yHat_dot_self k) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        costAxis k = zHat
      rw [coe_toSO3_su2Rot, rodriguesMat_mulVec]
      refine vec3_ext ?_ ?_ ?_
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yHat, zHat, costAxis, cross_apply,
          dotProduct, Fin.sum_univ_three, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          vec3_zero, vec3_one, vec3_two, Matrix.cons_val_zero]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yHat, zHat, costAxis, cross_apply,
          dotProduct, Fin.sum_univ_three, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          vec3_zero, vec3_one, vec3_two, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yHat, zHat, costAxis, cross_apply,
          dotProduct, Fin.sum_univ_three, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          vec3_zero, vec3_one, vec3_two, Matrix.cons_val_two, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
          Fin.succ_zero_eq_one]
        have hcs := Real.cos_sq_add_sin_sq k
        linear_combination hcs
    calc
      costAxis k ⬝ᵥ blochMagnetization k γ β
          = ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ costAxis k) ⬝ᵥ
              ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ blochMagnetization k γ β) :=
              (specialOrthogonal_mulVec_dotProduct R _ _).symm
      _ = zHat ⬝ᵥ ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ blochMagnetization k γ β) := by
            rw [hinv]
  let gU : unitaryGroup (Fin 2) ℂ :=
    Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup (liftedPropagator k γ β)
  have hnorth := TauCeti.pauliRotation_mulVec_single_two gU
  have hz2 : zHat ⬝ᵥ ((TauCeti.SU2.toSO3 (liftedPropagator k γ β) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
      zHat) =
      2 * normSq ((liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) 0 0) - 1 := by
    rw [TauCeti.SU2.coe_toSO3]
    change zHat ⬝ᵥ (TauCeti.pauliRotation gU *ᵥ Pi.single 2 1) = _
    rw [hnorth]
    simp [zHat, gU, dotProduct, Fin.sum_univ_three]
  have hcol : normSq ((liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      normSq ((liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 1 := by
    have hu := mem_unitaryGroup_iff'.mp (liftedPropagator k γ β).2.1
    have hu00 := Matrix.ext_iff.mpr hu 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, star_apply, RCLike.star_def,
      one_apply_eq] at hu00
    have h0 : starRingEnd ℂ ((liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) 0 0) *
        (liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
        normSq ((liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
      rw [mul_comm, Complex.mul_conj]
    have h1 : starRingEnd ℂ ((liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) 1 0) *
        (liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
        normSq ((liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
      rw [mul_comm, Complex.mul_conj]
    have hsum : ((normSq ((liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
        normSq ((liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) 1 0) : ℝ) : ℂ) = 1 := by
      push_cast; rw [← h0, ← h1]; exact hu00
    exact_mod_cast hsum
  rw [modeResidual, hrot, hz2, ← Complex.normSq_eq_norm_sq]
  linarith

/-- Nonnegativity of per-mode residual energy: $\varepsilon_k(\gamma, \beta) \ge 0$. -/
theorem modeResidual_nonneg (k : ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    0 ≤ modeResidual k γ β := by
  rw [modeResidual_eq_keystone]
  positivity

/-- Vanishing of per-mode residual energy is equivalent to vanishing of $(G_k)_{1, 0}$. -/
theorem modeResidual_eq_zero_iff (k : ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    modeResidual k γ β = 0 ↔
      ((liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 0 := by
  rw [modeResidual_eq_keystone]
  constructor
  · intro h
    have hsq : ‖((liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) 1 0)‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    rw [h, norm_zero, sq, mul_zero, mul_zero]

/-- Geometric half-squared-distance formula for per-mode residual energy:
$\varepsilon_k(\gamma, \beta) = \frac{1}{2} \|\mathbf{m}_k(\gamma, \beta) - \hat{b}_k\|^2$. -/
theorem modeResidual_eq_half_normSq (k : ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    modeResidual k γ β =
      (1 / 2) * ∑ i : Fin 3, (blochMagnetization k γ β i - costAxis k i) ^ 2 := by
  have hm : blochMagnetization k γ β ⬝ᵥ blochMagnetization k γ β = 1 := by
    rw [blochMagnetization_eq_toSO3]
    rw [specialOrthogonal_mulVec_dotProduct, zHat_dot_self]
  have hb : costAxis k ⬝ᵥ costAxis k = 1 := costAxis_dot_self k
  simp only [dotProduct, Fin.sum_univ_three] at hm hb
  rw [modeResidual, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  linarith

end SU2RotationsAndKeystone

section QSPAndEquatorialPrimitives

lemma coe_torusExp_add (t₁ t₂ : ℝ) :
    (TauCeti.SU2.torusExp (t₁ + t₂) : Matrix (Fin 2) (Fin 2) ℂ) =
      (TauCeti.SU2.torusExp t₁ : Matrix (Fin 2) (Fin 2) ℂ) *
        (TauCeti.SU2.torusExp t₂ : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [TauCeti.SU2.torusExp_add, Submonoid.coe_mul]

lemma torusExp_mul_left_entry (t : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((TauCeti.SU2.torusExp t : Matrix (Fin 2) (Fin 2) ℂ) * M) 1 0 =
      Complex.exp (-Complex.I * t) * M 1 0 := by
  simp [TauCeti.SU2.coe_torusExp, Matrix.mul_apply, Fin.sum_univ_two, mul_comm (t : ℂ) Complex.I]

lemma torusExp_mul_right_entry (M : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    (M * (TauCeti.SU2.torusExp t : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 =
      M 1 0 * Complex.exp (Complex.I * t) := by
  simp [TauCeti.SU2.coe_torusExp, Matrix.mul_apply, Fin.sum_univ_two, mul_comm (t : ℂ) Complex.I]

lemma mixerGate_eq_torusExp (β : ℝ) :
    mixerGate β = TauCeti.SU2.torusExp (-2 * β) := by
  ext i j
  rw [coe_mixerGate, TauCeti.SU2.coe_torusExp]
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf

lemma pauli_zHat_eq_I_smul_torusExp :
    TauCeti.pauli zHat =
      Complex.I • (TauCeti.SU2.torusExp (-Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hp1 : Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [show ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  have hp2 : Complex.exp (-(((-Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = Complex.I := by
    rw [show -(((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) = (Real.pi / 2 : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]
  rw [pauli_zHat_eq]
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [TauCeti.SU2.coe_torusExp, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mat2_00, mat2_01,
      mat2_10, mat2_11, hp1, hp2, ↓reduceIte, zero_ne_one, one_ne_zero]
  · rw [mul_neg, I_mul_I, neg_neg]
  · simp
  · simp
  · exact I_mul_I.symm

/-- Equatorial rank-one projector
$P_\varphi = \frac{1}{2}(I + \cos\varphi\,\sigma_x - \sin\varphi\,\sigma_y)$. -/
noncomputable def equatorialProj (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ)) • mat2 1 (Complex.exp (Complex.I * φ)) (Complex.exp (-Complex.I * φ)) 1

lemma equatorialProj_def (φ : ℝ) :
    equatorialProj φ =
      ((1 / 2 : ℂ)) • mat2 1 (Complex.exp (Complex.I * φ)) (Complex.exp (-Complex.I * φ)) 1 := rfl

/-- Complementary equatorial projector
$Q_\varphi = I - P_\varphi = \sigma_z P_\varphi \sigma_z$. -/
noncomputable def equatorialProjComp (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ)) • mat2 1 (-Complex.exp (Complex.I * φ)) (-Complex.exp (-Complex.I * φ)) 1

lemma equatorialProjComp_def (φ : ℝ) :
    equatorialProjComp φ =
      ((1 / 2 : ℂ)) • mat2 1 (-Complex.exp (Complex.I * φ)) (-Complex.exp (-Complex.I * φ)) 1 :=
  rfl

private lemma exp_I_mul_exp_neg_I (φ : ℝ) :
    Complex.exp (Complex.I * φ) * Complex.exp (-(Complex.I * φ)) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma exp_neg_I_mul_exp_I (φ : ℝ) :
    Complex.exp (-(Complex.I * φ)) * Complex.exp (Complex.I * φ) = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

@[simp] lemma equatorialProj_add_comp (φ : ℝ) :
    equatorialProj φ + equatorialProjComp φ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [equatorialProj, equatorialProjComp]
  · norm_num
  · norm_num

@[simp] lemma pauli_zHat_mul_equatorialProj_mul (φ : ℝ) :
    TauCeti.pauli zHat * equatorialProj φ * TauCeti.pauli zHat = equatorialProjComp φ := by
  rw [pauli_zHat_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [equatorialProj, equatorialProjComp, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] lemma pauli_zHat_mul_equatorialProjComp_mul (φ : ℝ) :
    TauCeti.pauli zHat * equatorialProjComp φ * TauCeti.pauli zHat = equatorialProj φ := by
  rw [pauli_zHat_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [equatorialProj, equatorialProjComp, Matrix.mul_apply, Fin.sum_univ_two]

lemma equatorialProj_mul_self (φ : ℝ) :
    equatorialProj φ * equatorialProj φ = equatorialProj φ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [equatorialProj, Matrix.mul_apply, Fin.sum_univ_two, neg_mul]
  · linear_combination (1 / 4 : ℂ) * exp_I_mul_exp_neg_I φ
  · ring
  · ring
  · linear_combination (1 / 4 : ℂ) * exp_neg_I_mul_exp_I φ

lemma equatorialProjComp_mul_self (φ : ℝ) :
    equatorialProjComp φ * equatorialProjComp φ = equatorialProjComp φ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [equatorialProjComp, Matrix.mul_apply, Fin.sum_univ_two, neg_mul]
  · linear_combination (1 / 4 : ℂ) * exp_I_mul_exp_neg_I φ
  · ring
  · ring
  · linear_combination (1 / 4 : ℂ) * exp_neg_I_mul_exp_I φ

lemma equatorialProj_mul_comp (φ : ℝ) :
    equatorialProj φ * equatorialProjComp φ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [equatorialProj, equatorialProjComp, Matrix.mul_apply, Fin.sum_univ_two, neg_mul]
  · linear_combination -(1 / 4 : ℂ) * exp_I_mul_exp_neg_I φ
  · ring
  · ring
  · linear_combination -(1 / 4 : ℂ) * exp_neg_I_mul_exp_I φ

lemma equatorialProjComp_mul_proj (φ : ℝ) :
    equatorialProjComp φ * equatorialProj φ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [equatorialProj, equatorialProjComp, Matrix.mul_apply, Fin.sum_univ_two, neg_mul]
  · linear_combination -(1 / 4 : ℂ) * exp_I_mul_exp_neg_I φ
  · ring
  · ring
  · linear_combination -(1 / 4 : ℂ) * exp_neg_I_mul_exp_I φ

lemma conjTranspose_equatorialProj (φ : ℝ) :
    (equatorialProj φ)ᴴ = equatorialProj φ := by
  have h1 : (starRingEnd ℂ) (Complex.exp (Complex.I * ↑φ)) = Complex.exp (-(Complex.I * ↑φ)) := by
    rw [← Complex.exp_conj]; simp
  have h2 : (starRingEnd ℂ) (Complex.exp (-(Complex.I * ↑φ))) = Complex.exp (Complex.I * ↑φ) := by
    rw [← Complex.exp_conj]; simp
  ext i j; fin_cases i <;> fin_cases j <;> simp [equatorialProj, h1, h2]

lemma conjTranspose_equatorialProjComp (φ : ℝ) :
    (equatorialProjComp φ)ᴴ = equatorialProjComp φ := by
  have h1 : (starRingEnd ℂ) (Complex.exp (Complex.I * ↑φ)) = Complex.exp (-(Complex.I * ↑φ)) := by
    rw [← Complex.exp_conj]; simp
  have h2 : (starRingEnd ℂ) (Complex.exp (-(Complex.I * ↑φ))) = Complex.exp (Complex.I * ↑φ) := by
    rw [← Complex.exp_conj]; simp
  ext i j; fin_cases i <;> fin_cases j <;> simp [equatorialProjComp, h1, h2]

/-- Equatorial primitive Laurent matrix factor $z P_\varphi + z^{-1} Q_\varphi$. -/
noncomputable def equatorialLetter (φ : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  z • equatorialProj φ + z⁻¹ • equatorialProjComp φ

lemma equatorialLetter_def (φ : ℝ) (z : ℂ) :
    equatorialLetter φ z = z • equatorialProj φ + z⁻¹ • equatorialProjComp φ := rfl

/-- Inverse equatorial primitive Laurent factor $z^{-1} P_\varphi + z Q_\varphi$. -/
noncomputable def equatorialLetterInv (φ : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  z⁻¹ • equatorialProj φ + z • equatorialProjComp φ

lemma equatorialLetterInv_def (φ : ℝ) (z : ℂ) :
    equatorialLetterInv φ z = z⁻¹ • equatorialProj φ + z • equatorialProjComp φ := rfl

lemma equatorialLetter_mul_inv (φ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    equatorialLetter φ z * equatorialLetterInv φ z = 1 := by
  have hz1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have hz2 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
  rw [equatorialLetter, equatorialLetterInv]
  calc
    (z • equatorialProj φ + z⁻¹ • equatorialProjComp φ) *
        (z⁻¹ • equatorialProj φ + z • equatorialProjComp φ)
        = (z * z⁻¹) • (equatorialProj φ * equatorialProj φ) +
            (z * z) • (equatorialProj φ * equatorialProjComp φ) +
            (z⁻¹ * z⁻¹) • (equatorialProjComp φ * equatorialProj φ) +
            (z⁻¹ * z) • (equatorialProjComp φ * equatorialProjComp φ) := by
            simp only [add_mul, mul_add, smul_mul_smul_comm]
            abel
    _ = equatorialProj φ + equatorialProjComp φ := by
            rw [equatorialProj_mul_self, equatorialProj_mul_comp, equatorialProjComp_mul_proj,
              equatorialProjComp_mul_self, hz1, hz2]
            simp
    _ = 1 := equatorialProj_add_comp φ

lemma equatorialLetter_unitary {φ : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    (equatorialLetter φ z)ᴴ * equatorialLetter φ z = 1 := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hmul : z * star z = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have hz_inv : star z = z⁻¹ := (inv_eq_of_mul_eq_one_right hmul).symm
  have hz_inv_star : star (z⁻¹) = z := by rw [← hz_inv, star_star]
  rw [equatorialLetter, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_equatorialProj, conjTranspose_equatorialProjComp, hz_inv, hz_inv_star]
  have heq : z⁻¹ • equatorialProj φ + z • equatorialProjComp φ = equatorialLetterInv φ z := rfl
  rw [heq]
  calc
    equatorialLetterInv φ z * equatorialLetter φ z
        = equatorialLetter φ z⁻¹ * equatorialLetterInv φ z⁻¹ := by
            simp [equatorialLetter, equatorialLetterInv]
    _ = 1 := equatorialLetter_mul_inv φ (inv_ne_zero hz0)

lemma equatorialLetter_det (φ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (equatorialLetter φ z).det = 1 := by
  have hexp : Complex.exp (Complex.I * φ) * Complex.exp (-Complex.I * φ) = 1 := by
    rw [← Complex.exp_add, show Complex.I * ↑φ + -Complex.I * ↑φ = 0 by ring, Complex.exp_zero]
  have hzin : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have hd : (equatorialLetter φ z).det =
      ((1 / 2 : ℂ) * (z + z⁻¹)) ^ 2 -
        ((1 / 2 : ℂ) * (z - z⁻¹) * Complex.exp (Complex.I * φ)) *
          ((1 / 2 : ℂ) * (z - z⁻¹) * Complex.exp (-Complex.I * φ)) := by
    simp [equatorialLetter, equatorialProj, equatorialProjComp, Matrix.det_fin_two]
    ring
  rw [hd]
  calc
    ((1 / 2 : ℂ) * (z + z⁻¹)) ^ 2 -
        ((1 / 2 : ℂ) * (z - z⁻¹) * Complex.exp (Complex.I * φ)) *
          ((1 / 2 : ℂ) * (z - z⁻¹) * Complex.exp (-Complex.I * φ))
        = (1 / 4 : ℂ) * (z + z⁻¹) ^ 2 -
            (1 / 4 : ℂ) * (z - z⁻¹) ^ 2 *
              (Complex.exp (Complex.I * φ) * Complex.exp (-Complex.I * φ)) := by ring
    _ = z * z⁻¹ := by rw [hexp, mul_one]; ring
    _ = 1 := hzin

/-- Frame dressing identity: for $z = e^{ik/2}$ and $t_\varphi = \varphi/2 - \pi/4$,
$z P_\varphi + z^{-1} Q_\varphi = D(t_\varphi) W_k D(-t_\varphi)$. -/
theorem equatorialLetter_eq_torusExp_mul_frameRot (φ k : ℝ) :
    equatorialLetter φ (Complex.exp (Complex.I * (k / 2))) =
      (TauCeti.SU2.torusExp (φ / 2 - Real.pi / 4) : Matrix (Fin 2) (Fin 2) ℂ) *
        (frameRot k : Matrix (Fin 2) (Fin 2) ℂ) *
        (TauCeti.SU2.torusExp (-(φ / 2 - Real.pi / 4)) : Matrix (Fin 2) (Fin 2) ℂ) := by
  set t : ℝ := φ / 2 - Real.pi / 4
  have hzp : Complex.exp (Complex.I * (k / 2)) =
      Real.cos (k / 2) + Complex.I * Real.sin (k / 2) := by
    rw [show Complex.I * (k / 2 : ℂ) = ((k / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hzn : (Complex.exp (Complex.I * (k / 2)))⁻¹ =
      Real.cos (k / 2) - Complex.I * Real.sin (k / 2) := by
    rw [← Complex.exp_neg,
      show -(Complex.I * (k / 2 : ℂ)) = ((-(k / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
      Complex.ofReal_sin]
    ring
  have h2t1 : Complex.exp ((t : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I) =
      -Complex.I * Complex.exp (Complex.I * φ) := by
    have hpi : Complex.exp (-Complex.I * (Real.pi / 2)) = -Complex.I := by
      rw [show -Complex.I * (Real.pi / 2 : ℂ) = -((Real.pi / 2 : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    rw [← Complex.exp_add, show (t : ℂ) * Complex.I + (t : ℂ) * Complex.I =
      -Complex.I * (Real.pi / 2) + Complex.I * ↑φ by dsimp [t]; push_cast; ring,
      Complex.exp_add, hpi]
  have h2t2 : Complex.exp (-((t : ℂ) * Complex.I)) * Complex.exp (-((t : ℂ) * Complex.I)) =
      Complex.I * Complex.exp (-(Complex.I * φ)) := by
    have hpi : Complex.exp (Complex.I * (Real.pi / 2)) = Complex.I := by
      rw [show Complex.I * (Real.pi / 2 : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by ring,
        Complex.exp_pi_div_two_mul_I]
    rw [← Complex.exp_add, show -((t : ℂ) * Complex.I) + -((t : ℂ) * Complex.I) =
      Complex.I * (Real.pi / 2) + -(Complex.I * ↑φ) by dsimp [t]; push_cast; ring,
      Complex.exp_add, hpi]
  have hc1 : Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (-((t : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hc2 : Complex.exp (-((t : ℂ) * Complex.I)) * Complex.exp ((t : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hzn' : (Complex.cos ↑(k / 2) + I * Complex.sin ↑(k / 2))⁻¹ =
      Complex.cos ↑(k / 2) - I * Complex.sin ↑(k / 2) := by
    simpa [hzp] using hzn
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [equatorialLetter, equatorialProj, equatorialProjComp, TauCeti.SU2.coe_torusExp,
      coe_frameRot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mat2_00, mat2_01, mat2_10, mat2_11, smul_eq_mul, Complex.ofReal_neg, mul_neg, neg_mul,
      neg_neg, mul_zero, zero_mul, add_zero, zero_add, ↓reduceIte, zero_ne_one, one_ne_zero,
      Complex.ofReal_cos, Complex.ofReal_sin, hzp]
  · have hmul : Complex.exp (↑t * I) * Complex.cos ↑(k / 2) * Complex.exp (-(↑t * I)) =
        Complex.cos ↑(k / 2) * (Complex.exp (↑t * I) * Complex.exp (-(↑t * I))) := by ring
    rw [hmul, hc1, mul_one, hzn']
    ring
  · have h1 : (Complex.cos ↑(k / 2) + I * Complex.sin ↑(k / 2)) * (1 / 2 * Complex.exp (I * ↑φ)) +
        -((Complex.cos ↑(k / 2) + I * Complex.sin ↑(k / 2))⁻¹ *
          (1 / 2 * Complex.exp (I * ↑φ))) =
        Complex.sin ↑(k / 2) * (I * Complex.exp (I * ↑φ)) := by rw [hzn']; ring
    have h2 : -(Complex.exp (↑t * I) * Complex.sin ↑(k / 2) * Complex.exp (↑t * I)) =
        -Complex.sin ↑(k / 2) * (Complex.exp (↑t * I) * Complex.exp (↑t * I)) := by ring
    rw [h1, h2, h2t1]
    ring
  · have h1 : (Complex.cos ↑(k / 2) + I * Complex.sin ↑(k / 2)) *
        (1 / 2 * Complex.exp (-(I * ↑φ))) +
        -((Complex.cos ↑(k / 2) + I * Complex.sin ↑(k / 2))⁻¹ *
          (1 / 2 * Complex.exp (-(I * ↑φ)))) =
        Complex.sin ↑(k / 2) * (I * Complex.exp (-(I * ↑φ))) := by rw [hzn']; ring
    have h2 : Complex.exp (-(↑t * I)) * Complex.sin ↑(k / 2) * Complex.exp (-(↑t * I)) =
        Complex.sin ↑(k / 2) * (Complex.exp (-(↑t * I)) * Complex.exp (-(↑t * I))) := by ring
    rw [h1, h2, h2t2]
  · have hmul : Complex.exp (-(↑t * I)) * Complex.cos ↑(k / 2) * Complex.exp (↑t * I) =
        Complex.cos ↑(k / 2) * (Complex.exp (-(↑t * I)) * Complex.exp (↑t * I)) := by ring
    rw [hmul, hc2, mul_one, hzn']
    ring

/-- Spectral projector decomposition of the frame rotation $W_k = z E_+ + z^{-1} E_-$ with
$E_\pm = \frac{1}{2}(I \mp \sigma^y)$ and $z = e^{ik/2}$. -/
theorem frameRot_eq_spectralProjectors (k : ℝ) :
    (frameRot k : Matrix (Fin 2) (Fin 2) ℂ) =
      Complex.exp (Complex.I * (k / 2)) • (((1 / 2 : ℂ)) • (1 - TauCeti.pauli yHat)) +
        (Complex.exp (Complex.I * (k / 2)))⁻¹ • (((1 / 2 : ℂ)) • (1 + TauCeti.pauli yHat)) := by
  have hp1 : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
    rw [mul_comm, Complex.exp_pi_div_two_mul_I]
  have hp2 : Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi : ℂ) / 2) = -((Real.pi / 2 : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  have h1 : (((1 / 2 : ℂ)) • (1 - TauCeti.pauli yHat)) = equatorialProj (Real.pi / 2) := by
    rw [pauli_yHat_eq]
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp only [equatorialProj, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        smul_eq_mul, mat2_00, ↓reduceIte, sub_zero, mul_one]
    · simp only [equatorialProj, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        smul_eq_mul, mat2_01, zero_ne_one, ↓reduceIte, sub_neg_eq_add,
        Complex.ofReal_div, Complex.ofReal_ofNat]
      rw [hp1]
      ring
    · simp only [equatorialProj, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        smul_eq_mul, mat2_10, one_ne_zero, ↓reduceIte, zero_sub,
        Complex.ofReal_div, Complex.ofReal_ofNat]
      rw [hp2]
    · simp only [equatorialProj, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        smul_eq_mul, mat2_11, ↓reduceIte, sub_zero, mul_one]
  have h2 : (((1 / 2 : ℂ)) • (1 + TauCeti.pauli yHat)) = equatorialProjComp (Real.pi / 2) := by
    rw [pauli_yHat_eq]
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp only [equatorialProjComp, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        smul_eq_mul, mat2_00, ↓reduceIte, add_zero, mul_one]
    · simp only [equatorialProjComp, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        smul_eq_mul, mat2_01, zero_ne_one, ↓reduceIte, zero_add,
        Complex.ofReal_div, Complex.ofReal_ofNat]
      rw [hp1]
    · simp only [equatorialProjComp, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        smul_eq_mul, mat2_10, one_ne_zero, ↓reduceIte, zero_add,
        Complex.ofReal_div, Complex.ofReal_ofNat]
      rw [hp2]
      ring
    · simp only [equatorialProjComp, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        smul_eq_mul, mat2_11, ↓reduceIte, add_zero, mul_one]
  rw [h1, h2]
  change (frameRot k : Matrix (Fin 2) (Fin 2) ℂ) =
    equatorialLetter (Real.pi / 2) (Complex.exp (Complex.I * (k / 2)))
  have hd := equatorialLetter_eq_torusExp_mul_frameRot (Real.pi / 2) k
  have ht : (Real.pi / 2 : ℝ) / 2 - Real.pi / 4 = 0 := by ring
  have hd0 : (TauCeti.SU2.torusExp 0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [TauCeti.SU2.torusExp_zero, OneMemClass.coe_one]
  rw [ht, neg_zero, hd0, one_mul, mul_one] at hd
  exact hd.symm

/-- QSP alternating matrix word $W D(\psi_0) W D(\psi_1) \cdots W$ from a list of phase angles. -/
noncomputable def qspWord (W : Matrix (Fin 2) (Fin 2) ℂ) : List ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | [] => W
  | ψ :: rest => W * (TauCeti.SU2.torusExp ψ : Matrix (Fin 2) (Fin 2) ℂ) * qspWord W rest

@[simp] lemma qspWord_nil (W : Matrix (Fin 2) (Fin 2) ℂ) : qspWord W [] = W := rfl

@[simp] lemma qspWord_cons (W : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ℝ) (rest : List ℝ) :
    qspWord W (ψ :: rest) =
      W * (TauCeti.SU2.torusExp ψ : Matrix (Fin 2) (Fin 2) ℂ) * qspWord W rest := rfl

/-- Phase list associated with depth-$p$ QAOA angles $(\gamma, \beta)$. -/
noncomputable def qspPhaseList : {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) → List ℝ
  | 0, _, _ => []
  | p + 1, γ, β =>
      -(2 * β (Fin.last p) + Real.pi / 2) ::
        -(2 * γ (Fin.last p) + Real.pi / 2) ::
        qspPhaseList (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)

/-- Alternating product of equatorial Laurent primitives $z P_\varphi + z^{-1} Q_\varphi$. -/
noncomputable def equatorialProd (z : ℂ) : List ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | [] => 1
  | φ :: rest => equatorialLetter φ z * equatorialProd z rest

@[simp] lemma equatorialProd_nil (z : ℂ) : equatorialProd z [] = 1 := rfl

@[simp] lemma equatorialProd_cons (z : ℂ) (φ : ℝ) (rest : List ℝ) :
    equatorialProd z (φ :: rest) = equatorialLetter φ z * equatorialProd z rest := rfl

/-- Single-layer identity expressing `W_k M(β) C_k(γ) G'` in QSP form. -/
theorem frameRot_mul_mixerGate_mul_costGate_mul (k γ β : ℝ)
    (G' : Matrix (Fin 2) (Fin 2) ℂ) :
    ((frameRot k * mixerGate β * costGate k γ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) * G' =
      (-1 : ℂ) • ((frameRot k : Matrix (Fin 2) (Fin 2) ℂ) *
        (TauCeti.SU2.torusExp (-(2 * β + Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) *
        (frameRot k : Matrix (Fin 2) (Fin 2) ℂ) *
        (TauCeti.SU2.torusExp (-(2 * γ + Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) *
        ((frameRot k : Matrix (Fin 2) (Fin 2) ℂ) * G')) := by
  have h1 : (mixerGate β : Matrix (Fin 2) (Fin 2) ℂ) * TauCeti.pauli zHat =
      Complex.I •
        (TauCeti.SU2.torusExp (-(2 * β + Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [mixerGate_eq_torusExp, pauli_zHat_eq_I_smul_torusExp, Matrix.mul_smul, ← coe_torusExp_add]
    congr 2; ring
  have h2 : TauCeti.pauli zHat * (mixerGate γ : Matrix (Fin 2) (Fin 2) ℂ) =
      Complex.I •
        (TauCeti.SU2.torusExp (-(2 * γ + Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [mixerGate_eq_torusExp, pauli_zHat_eq_I_smul_torusExp, Matrix.smul_mul, ← coe_torusExp_add]
    congr 2; ring
  have hW : (((frameRot k)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      TauCeti.pauli zHat * (frameRot k : Matrix (Fin 2) (Fin 2) ℂ) * TauCeti.pauli zHat := by
    rw [coe_frameRot_inv, pauli_zHat_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [coe_frameRot, Matrix.mul_apply, Fin.sum_univ_two]
  have hcost : (costGate k γ : Matrix (Fin 2) (Fin 2) ℂ) =
      (((frameRot k)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
        (mixerGate γ : Matrix (Fin 2) (Fin 2) ℂ) *
        (frameRot k : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [costGate_eq_conj k γ, Submonoid.coe_mul, Submonoid.coe_mul]
  set W : Matrix (Fin 2) (Fin 2) ℂ := (frameRot k : Matrix (Fin 2) (Fin 2) ℂ)
  set D1 := (TauCeti.SU2.torusExp (-(2 * β + Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ)
  set D2 := (TauCeti.SU2.torusExp (-(2 * γ + Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ)
  simp only [Submonoid.coe_mul]
  rw [hcost, hW]
  calc
    (W * (mixerGate β : Matrix (Fin 2) (Fin 2) ℂ) *
        ((TauCeti.pauli zHat * W * TauCeti.pauli zHat) *
          (mixerGate γ : Matrix (Fin 2) (Fin 2) ℂ) * W)) * G'
        = W * ((mixerGate β : Matrix (Fin 2) (Fin 2) ℂ) * TauCeti.pauli zHat) * W *
            (TauCeti.pauli zHat * (mixerGate γ : Matrix (Fin 2) (Fin 2) ℂ)) * (W * G') := by
            simp only [mul_assoc]
    _ = W * (Complex.I • D1) * W * (Complex.I • D2) * (W * G') := by rw [h1, h2]
    _ = (Complex.I * Complex.I) • (W * D1 * W * D2 * (W * G')) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    _ = (-1 : ℂ) • (W * D1 * W * D2 * (W * G')) := by rw [Complex.I_mul_I]

/-- Exact QSP word representation of the lifted propagator:
$G_k(\gamma, \beta) = (-1)^p W_k \prod_{j} (e^{i \psi_j \sigma^z} W_k)$. -/
theorem liftedPropagator_eq_qspWord (k : ℝ) :
    ∀ {p : ℕ} (γ β : Fin p → ℝ),
      (liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) =
        ((-1 : ℂ) ^ p) •
          qspWord (frameRot k : Matrix (Fin 2) (Fin 2) ℂ) (qspPhaseList γ β)
  | 0, γ, β => by
      simp [liftedPropagator, modePropagator, qspPhaseList]
  | p + 1, γ, β => by
      have ih := liftedPropagator_eq_qspWord k (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)
      have hl : (liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) =
          ((frameRot k * mixerGate (β (Fin.last p)) * costGate k (γ (Fin.last p)) :
            TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
            (modePropagator k (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) :
              Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [liftedPropagator, modePropagator]
        simp only [Submonoid.coe_mul, mul_assoc]
      have hmul : (frameRot k : Matrix (Fin 2) (Fin 2) ℂ) *
          (modePropagator k (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) :
            Matrix (Fin 2) (Fin 2) ℂ) =
          (liftedPropagator k (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) :
            Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [liftedPropagator, Submonoid.coe_mul]
      rw [hl, frameRot_mul_mixerGate_mul_costGate_mul, hmul, ih, qspPhaseList, qspWord_cons,
        qspWord_cons]
      simp only [Matrix.mul_smul, smul_smul, pow_succ']
      simp only [mul_assoc]

/-- Equatorial dressing angle $t_\varphi = \varphi / 2 - \pi / 4$. -/
noncomputable def equatorialPhase (φ : ℝ) : ℝ := φ / 2 - Real.pi / 4

/-- Telescoping identity expressing a product of $m + 1$ equatorial primitives as a dressed
QSP word of length $m$. -/
theorem equatorialProd_cons_eq_qspWord (φ₀ : ℝ) (rest : List ℝ) (k : ℝ) :
    equatorialProd (Complex.exp (Complex.I * (k / 2))) (φ₀ :: rest) =
      (TauCeti.SU2.torusExp (equatorialPhase φ₀) : Matrix (Fin 2) (Fin 2) ℂ) *
        qspWord (frameRot k : Matrix (Fin 2) (Fin 2) ℂ)
          ((List.zipWith (fun a b ↦ equatorialPhase b - equatorialPhase a) (φ₀ :: rest) rest)) *
        (TauCeti.SU2.torusExp
          (-equatorialPhase ((φ₀ :: rest).getLast (List.cons_ne_nil φ₀ rest))) :
          Matrix (Fin 2) (Fin 2) ℂ) := by
  induction rest generalizing φ₀ with
  | nil =>
      simp [equatorialProd, equatorialLetter_eq_torusExp_mul_frameRot, equatorialPhase]
  | cons φ₁ rest ih =>
      have hsub : -equatorialPhase φ₀ + equatorialPhase φ₁ =
          equatorialPhase φ₁ - equatorialPhase φ₀ := by ring
      have hlast : (φ₀ :: φ₁ :: rest).getLast (List.cons_ne_nil φ₀ (φ₁ :: rest)) =
          (φ₁ :: rest).getLast (List.cons_ne_nil φ₁ rest) := rfl
      rw [equatorialProd_cons, equatorialLetter_eq_torusExp_mul_frameRot, ih φ₁, hlast]
      set W : Matrix (Fin 2) (Fin 2) ℂ := (frameRot k : Matrix (Fin 2) (Fin 2) ℂ)
      set D0 := (TauCeti.SU2.torusExp (equatorialPhase φ₀) : Matrix (Fin 2) (Fin 2) ℂ)
      set Q := qspWord W
        (List.zipWith (fun a b ↦ equatorialPhase b - equatorialPhase a) (φ₁ :: rest) rest)
      set DL := (TauCeti.SU2.torusExp
        (-equatorialPhase ((φ₁ :: rest).getLast (List.cons_ne_nil φ₁ rest))) :
        Matrix (Fin 2) (Fin 2) ℂ)
      calc
        (D0 * W * (TauCeti.SU2.torusExp (-equatorialPhase φ₀) : Matrix (Fin 2) (Fin 2) ℂ)) *
            ((TauCeti.SU2.torusExp (equatorialPhase φ₁) : Matrix (Fin 2) (Fin 2) ℂ) * Q * DL)
            = D0 * (W * ((TauCeti.SU2.torusExp (-equatorialPhase φ₀) :
                  Matrix (Fin 2) (Fin 2) ℂ) *
                (TauCeti.SU2.torusExp (equatorialPhase φ₁) : Matrix (Fin 2) (Fin 2) ℂ)) * Q) *
                DL := by simp only [mul_assoc]
        _ = D0 * (W * (TauCeti.SU2.torusExp (equatorialPhase φ₁ - equatorialPhase φ₀) :
                Matrix (Fin 2) (Fin 2) ℂ) * Q) * DL := by
              rw [← coe_torusExp_add, hsub]
        _ = D0 * qspWord W
              ((equatorialPhase φ₁ - equatorialPhase φ₀) ::
                List.zipWith (fun a b ↦ equatorialPhase b - equatorialPhase a)
                  (φ₁ :: rest) rest) * DL := by rfl

/-- Extract depth-$p$ QAOA angles $(\gamma, \beta)$ from a list of equatorial phases of length
$2p + 1$. -/
noncomputable def anglesOfPhaseList :
    (p : ℕ) → List ℝ → (Fin p → ℝ) × (Fin p → ℝ)
  | 0, _ => (Fin.elim0, Fin.elim0)
  | p + 1, φ =>
      match φ with
      | a :: b :: c :: rest =>
          let tail := anglesOfPhaseList p (c :: rest)
          (Fin.snoc tail.1 (-(1 / 4) * (c - b) - Real.pi / 4),
           Fin.snoc tail.2 (-(1 / 4) * (b - a) - Real.pi / 4))
      | _ => (0, 0)

lemma qspPhaseList_anglesOfPhaseList (p : ℕ) (φ : List ℝ) (hlen : φ.length = 2 * p + 1) :
    qspPhaseList (anglesOfPhaseList p φ).1 (anglesOfPhaseList p φ).2 =
      List.zipWith (fun x y ↦ equatorialPhase y - equatorialPhase x) φ φ.tail := by
  induction p generalizing φ with
  | zero =>
      rcases φ with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp at hlen
      · simp [qspPhaseList]
      · simp at hlen
  | succ p ih =>
      rcases φ with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · have hlen' : (c :: rest).length = 2 * p + 1 := by
          simp only [List.length_cons] at hlen ⊢
          omega
        have ih' := ih (c :: rest) hlen'
        simp only [anglesOfPhaseList]
        set tail := anglesOfPhaseList p (c :: rest)
        have hcast1 : (Fin.snoc tail.1 (-(1 / 4) * (c - b) - Real.pi / 4) : Fin (p + 1) → ℝ) ∘
            Fin.castSucc = tail.1 := by ext i; simp [Fin.snoc_castSucc]
        have hcast2 : (Fin.snoc tail.2 (-(1 / 4) * (b - a) - Real.pi / 4) : Fin (p + 1) → ℝ) ∘
            Fin.castSucc = tail.2 := by ext i; simp [Fin.snoc_castSucc]
        have hlast1 : (Fin.snoc tail.1 (-(1 / 4) * (c - b) - Real.pi / 4) : Fin (p + 1) → ℝ)
            (Fin.last p) = -(1 / 4) * (c - b) - Real.pi / 4 := Fin.snoc_last _ _
        have hlast2 : (Fin.snoc tail.2 (-(1 / 4) * (b - a) - Real.pi / 4) : Fin (p + 1) → ℝ)
            (Fin.last p) = -(1 / 4) * (b - a) - Real.pi / 4 := Fin.snoc_last _ _
        have hb_eq : -(2 * (-(1 / 4) * (b - a) - Real.pi / 4) + Real.pi / 2) =
            equatorialPhase b - equatorialPhase a := by simp [equatorialPhase]; ring
        have hc_eq : -(2 * (-(1 / 4) * (c - b) - Real.pi / 4) + Real.pi / 2) =
            equatorialPhase c - equatorialPhase b := by simp [equatorialPhase]; ring
        change qspPhaseList
          (Fin.snoc tail.1 (-(1 / 4) * (c - b) - Real.pi / 4))
          (Fin.snoc tail.2 (-(1 / 4) * (b - a) - Real.pi / 4)) =
          (equatorialPhase b - equatorialPhase a) ::
            (equatorialPhase c - equatorialPhase b) ::
            List.zipWith (fun x y ↦ equatorialPhase y - equatorialPhase x)
              (c :: rest) (c :: rest).tail
        rw [qspPhaseList, hcast1, hcast2, hlast1, hlast2, hb_eq, hc_eq]
        exact congrArg (fun l ↦ (equatorialPhase b - equatorialPhase a) ::
          (equatorialPhase c - equatorialPhase b) :: l) ih'

/-- **Exact Angle Extraction Theorem**: if $G(z) = \big(\prod_{j=0}^{2p} (z P_{\varphi_j} +
z^{-1} Q_{\varphi_j})\big) D(\theta_0)$ for a list $\varphi$ of $2p + 1$ equatorial angles
and $\theta_0 \in \mathbb{R}$, then there exist depth-$p$ QAOA angles $(\gamma, \beta)$ such
that $\varepsilon_k(\gamma, \beta) = 2 \|(G(e^{ik/2}))_{1, 0}\|^2$ for all $k \in \mathbb{R}$. -/
theorem exists_angles_of_equatorial_product {p : ℕ} (φ : List ℝ)
    (hlen : φ.length = 2 * p + 1) (θ₀ : ℝ) :
    ∃ γ β : Fin p → ℝ, ∀ k : ℝ,
      modeResidual k γ β =
        2 * ‖((equatorialProd (Complex.exp (Complex.I * (k / 2))) φ *
          (TauCeti.SU2.torusExp θ₀ : Matrix (Fin 2) (Fin 2) ℂ)) 1 0)‖ ^ 2 := by
  rcases φ with _ | ⟨φ₀, rest⟩
  · simp at hlen
  set γ : Fin p → ℝ := (anglesOfPhaseList p (φ₀ :: rest)).1
  set β : Fin p → ℝ := (anglesOfPhaseList p (φ₀ :: rest)).2
  refine ⟨γ, β, fun k ↦ ?_⟩
  rw [modeResidual_eq_keystone]
  have hphase : qspPhaseList γ β =
      List.zipWith (fun x y ↦ equatorialPhase y - equatorialPhase x) (φ₀ :: rest) rest := by
    simpa only [γ, β, List.tail_cons] using qspPhaseList_anglesOfPhaseList p (φ₀ :: rest) hlen
  have hprod := equatorialProd_cons_eq_qspWord φ₀ rest k
  have hlifted := liftedPropagator_eq_qspWord k γ β
  rw [hphase] at hlifted
  set z : ℂ := Complex.exp (Complex.I * (k / 2))
  set tL : ℝ := equatorialPhase ((φ₀ :: rest).getLast (List.cons_ne_nil φ₀ rest))
  set Q := qspWord (frameRot k : Matrix (Fin 2) (Fin 2) ℂ)
    (List.zipWith (fun x y ↦ equatorialPhase y - equatorialPhase x) (φ₀ :: rest) rest)
  have hmat : equatorialProd z (φ₀ :: rest) *
        (TauCeti.SU2.torusExp θ₀ : Matrix (Fin 2) (Fin 2) ℂ) =
      (TauCeti.SU2.torusExp (equatorialPhase φ₀) : Matrix (Fin 2) (Fin 2) ℂ) * Q *
        (TauCeti.SU2.torusExp (θ₀ - tL) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hprod]
    calc
      ((TauCeti.SU2.torusExp (equatorialPhase φ₀) : Matrix (Fin 2) (Fin 2) ℂ) * Q *
          (TauCeti.SU2.torusExp (-tL) : Matrix (Fin 2) (Fin 2) ℂ)) *
          (TauCeti.SU2.torusExp θ₀ : Matrix (Fin 2) (Fin 2) ℂ)
          = (TauCeti.SU2.torusExp (equatorialPhase φ₀) : Matrix (Fin 2) (Fin 2) ℂ) * Q *
              ((TauCeti.SU2.torusExp (-tL) : Matrix (Fin 2) (Fin 2) ℂ) *
                (TauCeti.SU2.torusExp θ₀ : Matrix (Fin 2) (Fin 2) ℂ)) := by simp only [mul_assoc]
      _ = (TauCeti.SU2.torusExp (equatorialPhase φ₀) : Matrix (Fin 2) (Fin 2) ℂ) * Q *
            (TauCeti.SU2.torusExp (θ₀ - tL) : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [← coe_torusExp_add]; congr 2; ring
  have hnorm_entry :
      ‖(equatorialProd z (φ₀ :: rest) *
          (TauCeti.SU2.torusExp θ₀ : Matrix (Fin 2) (Fin 2) ℂ)) 1 0‖ = ‖Q 1 0‖ := by
    rw [hmat, torusExp_mul_right_entry, torusExp_mul_left_entry, norm_mul, norm_mul]
    have hn1 : ‖Complex.exp (-Complex.I * ↑(equatorialPhase φ₀))‖ = 1 := by
      have harg : -Complex.I * ↑(equatorialPhase φ₀) =
          ((-equatorialPhase φ₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hn2 : ‖Complex.exp (Complex.I * ↑(θ₀ - tL))‖ = 1 := by
      have harg : Complex.I * ↑(θ₀ - tL) = ((θ₀ - tL : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hn1, hn2, one_mul, mul_one]
  have hnorm_lifted : ‖((liftedPropagator k γ β : Matrix (Fin 2) (Fin 2) ℂ) 1 0)‖ =
      ‖Q 1 0‖ := by
    rw [hlifted]
    change ‖((-1 : ℂ) ^ p) * Q 1 0‖ = ‖Q 1 0‖
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [hnorm_lifted, ← hnorm_entry]

end QSPAndEquatorialPrimitives

end Papers.arxiv_2606_29687
