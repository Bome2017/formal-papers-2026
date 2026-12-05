module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Beyond
   Integrability Preserving Renormalization-Group Protocol in Non-Hermitian Hamiltonians with
   Time-Dependent Interaction Strengths", arXiv:2608.19519 (v1),
   https://arxiv.org/abs/2608.19519v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Endomorphism.CayleyTransform
public import PaperLib.LinearAlgebra.QuantumInformation.SiteSwap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Particle-Impurity Kondo S-Matrix via Cayley Transform

Formalization of the Cayley-transform inversion of the Kondo point-interaction jump condition and
the resulting particle-impurity $S$-matrix from Parameshwar R. Pasnoori, *Beyond Integrability
Preserving Renormalization-Group Protocol in Non-Hermitian Hamiltonians with Time-Dependent
Interaction Strengths*, `arXiv:2608.19519v1` (`main.tex:186-190`, Footnote 1),
under standard Lean axioms.

## Main declarations

- `kondoJumpOp`, `kondoJumpOp_def`, `kondoJumpOp_apply`, `one_sub_kondoJumpOp_eq`: the Kondo
  jump endomorphism $K_{j,a}(\lambda) = -\frac{i\lambda}{2} H_{j,a}$ on `QubitSpace n`.
- `isUnit_one_add_kondoJumpOp`, `isUnit_one_add_kondoJumpOp_iff`, `isUnit_one_sub_kondoJumpOp`:
  exact spectral invertibility characterization for $1 + \frac{i\lambda}{2} H_{j,a}$ when
  $j \ne a$.
- `bareCouplingSParam`, `bareCouplingSParam_def`, `bareCouplingSParam_apply`,
  `one_add_I_mul_bareCouplingSParam`, `one_add_I_mul_bareCouplingSParam_ne_zero_iff`: bare
  $S$-matrix parameter $g(\lambda) = \frac{1}{2\lambda}(1 - \frac{3}{4}\lambda^2)$ and exact
  factorization of $i g(\lambda) + 1$ (`main.tex:187`).
- `impuritySMatrix`, `impuritySMatrix_def`, `impuritySMatrix_apply`,
  `kondo_jump_iff_cayleyTransform`, `cayleyTransform_kondoJumpOp_eq_impuritySMatrix`,
  `kondo_jump_iff_impuritySMatrix`, `kondo_jump_pole_witness_at_neg_two_I`: particle-impurity
  $S$-matrix $S^{j,a}(g)$ (`main.tex:186`), Cayley-transform solution of the
  jump condition, exact phase-shifted $S$-matrix equivalence, and sharpness witness at the pole
  $\lambda = -2i$.
- `spinHalfDotOp`, `spinHalfDotOp_def`, `spinHalfDotOp_apply`, `spinHalfCouplingSParam`,
  `spinHalfCouplingSParam_def`, `spinHalfCouplingSParam_apply`,
  `spinHalfCouplingSParam_eq_bareCouplingSParam`, `kondo_jump_spinHalf_iff_impuritySMatrix`:
  unrescaled spin-$1/2$ dot-product normalization $\frac{1}{2} H_{j,a}$ yielding
  $g(\lambda) = \frac{1}{\lambda}(1 - \frac{3}{16}\lambda^2)$.

## Source correspondence

Corresponds to `main.tex:186-190` (`\label{smatk}`, Footnote 1) of `arXiv:2608.19519v1`.

## Formalization Notes

None for this module; see `README.md#formalization-notes` for paper-wide errata. Note that
the paper omits the overall phase $(1 - i\lambda/2)/(1 + i\lambda/2)$ in `\label{smatk}` as
explicitly stated at `main.tex:187`, and uses the Pauli-rescaled bare parameter
`bareCouplingSParam lam = (1 / (2 * lam)) * (1 - 3 * lam ^ 2 / 4)` corresponding to
`(lam / 2) • heisenbergSpinOp` (while unrescaled `spinHalfDotOp = (1 / 2) • heisenbergSpinOp`
gives `spinHalfCouplingSParam lam = (1 / lam) * (1 - 3 * lam ^ 2 / 16)`).
-/

public section

namespace Papers.arxiv_2608_19519

section CayleyImpuritySMatrix

/-- The Kondo jump endomorphism $K_{j,a}(\lambda) = -\frac{i\lambda}{2} H_{j,a}$ on
`QubitSpace n`. -/
noncomputable def kondoJumpOp {n : ℕ} (j a : Fin n) (lam : ℂ) :
    Module.End ℂ (QuantumInformation.QubitSpace n) :=
  -((Complex.I * lam / 2) • QuantumInformation.heisenbergSpinOp j a)

/-- Definitional expansion of `kondoJumpOp`. -/
theorem kondoJumpOp_def {n : ℕ} (j a : Fin n) (lam : ℂ) :
    kondoJumpOp j a lam =
      -((Complex.I * lam / 2) • QuantumInformation.heisenbergSpinOp j a) := by
  rfl

/-- Pointwise evaluation of `kondoJumpOp`. -/
@[simp]
theorem kondoJumpOp_apply {n : ℕ} (j a : Fin n) (lam : ℂ)
    (ψ : QuantumInformation.QubitSpace n) :
    kondoJumpOp j a lam ψ =
      -((Complex.I * lam / 2) • QuantumInformation.heisenbergSpinOp j a ψ) := by
  rfl

/-- The operator $1 - K_{j,a}(\lambda)$ equals $I + \frac{i\lambda}{2} H_{j,a}$. -/
theorem one_sub_kondoJumpOp_eq {n : ℕ} (j a : Fin n) (lam : ℂ) :
    (1 : Module.End ℂ (QuantumInformation.QubitSpace n)) - kondoJumpOp j a lam =
      LinearMap.id + (Complex.I * lam / 2) • QuantumInformation.heisenbergSpinOp j a := by
  rw [kondoJumpOp_def, sub_neg_eq_add]
  rfl

private lemma linComb_one_siteSwap_mul {n : ℕ} (j a : Fin n) (u v w z : ℂ) :
    let P : Module.End ℂ (QuantumInformation.QubitSpace n) :=
      QuantumInformation.siteSwapOp j a
    (u • (1 : Module.End ℂ (QuantumInformation.QubitSpace n)) + v • P) *
        (w • (1 : Module.End ℂ (QuantumInformation.QubitSpace n)) + z • P) =
      (u * w + v * z) • (1 : Module.End ℂ (QuantumInformation.QubitSpace n)) +
        (u * z + v * w) • P := by
  intro P
  have hP2 : P * P = 1 := QuantumInformation.siteSwapOp_mul_self j a
  rw [add_mul, mul_add, mul_add]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, one_mul, mul_one, hP2]
  rw [mul_comm w u, mul_comm z u, mul_comm w v, mul_comm z v]
  have hI :
      (u * w) • (1 : Module.End ℂ (QuantumInformation.QubitSpace n)) +
          (v * z) • (1 : Module.End ℂ (QuantumInformation.QubitSpace n)) =
        (u * w + v * z) • (1 : Module.End ℂ (QuantumInformation.QubitSpace n)) :=
    (add_smul _ _ _).symm
  have hP : (u * z) • P + (v * w) • P = (u * z + v * w) • P := (add_smul _ _ P).symm
  rw [← hI, ← hP]
  abel

/-- Explicit inverse formula for $I + c H_{j,a}$ when $j \ne a$ and $(1 + c)(1 - 3c) \ne 0$:
using $H_{j,a} = 2 P_{j,a} - I$ and $P_{j,a}^2 = I$, the inverse is
$\frac{(1 - c)I - 2c P_{j,a}}{(1 + c)(1 - 3c)}$. -/
private lemma one_add_smul_heisenbergSpinOp_mul_inv {n : ℕ} {j a : Fin n} (hja : j ≠ a)
    {c : ℂ} (h1 : 1 + c ≠ 0) (h3 : 1 - 3 * c ≠ 0) :
    let A : Module.End ℂ (QuantumInformation.QubitSpace n) :=
      LinearMap.id + c • QuantumInformation.heisenbergSpinOp j a
    let B : Module.End ℂ (QuantumInformation.QubitSpace n) :=
      ((1 + c) * (1 - 3 * c))⁻¹ •
        ((1 - c) • LinearMap.id - (2 * c) • QuantumInformation.siteSwapOp j a)
    A * B = 1 ∧ B * A = 1 := by
  intro A B
  let P : Module.End ℂ (QuantumInformation.QubitSpace n) := QuantumInformation.siteSwapOp j a
  let I : Module.End ℂ (QuantumInformation.QubitSpace n) := 1
  have hA : A = (1 - c) • I + (2 * c) • P := by
    dsimp [A, P, I]
    rw [QuantumInformation.heisenbergSpinOp_eq_siteSwapOp hja]
    change (1 : Module.End ℂ (QuantumInformation.QubitSpace n)) +
        c • ((2 : ℂ) • P - (1 : Module.End ℂ (QuantumInformation.QubitSpace n))) =
      (1 - c) • (1 : Module.End ℂ (QuantumInformation.QubitSpace n)) + (2 * c) • P
    rw [smul_sub, smul_smul, sub_smul, one_smul, mul_comm c 2]
    abel
  have hBfact :
      (1 - c) • I - (2 * c) • P = (1 - c) • I + (-(2 * c)) • P := by
    rw [sub_eq_add_neg, neg_smul]
  have hcI : (1 - c) * (1 - c) + (2 * c) * -(2 * c) = (1 + c) * (1 - 3 * c) := by ring
  have hcI' : (1 - c) * (1 - c) + -(2 * c) * (2 * c) = (1 + c) * (1 - 3 * c) := by ring
  have hcP : (1 - c) * -(2 * c) + (2 * c) * (1 - c) = 0 := by ring
  have hcP' : (1 - c) * (2 * c) + -(2 * c) * (1 - c) = 0 := by ring
  have hprod :
      ((1 - c) • I + (2 * c) • P) * ((1 - c) • I - (2 * c) • P) =
        ((1 + c) * (1 - 3 * c)) • I := by
    rw [hBfact]
    change ((1 - c) • (1 : Module.End ℂ (QuantumInformation.QubitSpace n)) + (2 * c) • P) *
        ((1 - c) • (1 : Module.End ℂ (QuantumInformation.QubitSpace n)) + (-(2 * c)) • P) =
      ((1 + c) * (1 - 3 * c)) • (1 : Module.End ℂ (QuantumInformation.QubitSpace n))
    rw [linComb_one_siteSwap_mul, hcI, hcP, zero_smul, add_zero]
  have hprod_rev :
      ((1 - c) • I - (2 * c) • P) * ((1 - c) • I + (2 * c) • P) =
        ((1 + c) * (1 - 3 * c)) • I := by
    rw [hBfact]
    change ((1 - c) • (1 : Module.End ℂ (QuantumInformation.QubitSpace n)) + (-(2 * c)) • P) *
        ((1 - c) • (1 : Module.End ℂ (QuantumInformation.QubitSpace n)) + (2 * c) • P) =
      ((1 + c) * (1 - 3 * c)) • (1 : Module.End ℂ (QuantumInformation.QubitSpace n))
    rw [linComb_one_siteSwap_mul, hcI', hcP', zero_smul, add_zero]
  have hden : (1 + c) * (1 - 3 * c) ≠ 0 := mul_ne_zero h1 h3
  constructor
  · change A * (((1 + c) * (1 - 3 * c))⁻¹ • ((1 - c) • I - (2 * c) • P)) = 1
    rw [Algebra.mul_smul_comm, hA, hprod, smul_smul, inv_mul_cancel₀ hden, one_smul]
  · change (((1 + c) * (1 - 3 * c))⁻¹ • ((1 - c) • I - (2 * c) • P)) * A = 1
    rw [Algebra.smul_mul_assoc, hA, hprod_rev, smul_smul, inv_mul_cancel₀ hden, one_smul]

/-- Invertibility of `1 + (I * lam / 2) • heisenbergSpinOp j a` whenever `j ≠ a`,
`1 + I * lam / 2 ≠ 0`, and `1 - 3 * I * lam / 2 ≠ 0`. -/
theorem isUnit_one_add_kondoJumpOp {n : ℕ} {j a : Fin n} (hja : j ≠ a) {lam : ℂ}
    (h1 : 1 + Complex.I * lam / 2 ≠ 0) (h3 : 1 - 3 * Complex.I * lam / 2 ≠ 0) :
    IsUnit (1 + (Complex.I * lam / 2) • QuantumInformation.heisenbergSpinOp j a) := by
  have h3' : 1 - 3 * (Complex.I * lam / 2) ≠ 0 := by
    rw [show 1 - 3 * (Complex.I * lam / 2) = 1 - 3 * Complex.I * lam / 2 by ring]
    exact h3
  obtain ⟨hl, hr⟩ := one_add_smul_heisenbergSpinOp_mul_inv hja h1 h3'
  exact ⟨⟨_, _, hl, hr⟩, rfl⟩

/-- Exact spectral characterization of when `1 + (I * lam / 2) • heisenbergSpinOp j a` is a
unit for distinct sites `j ≠ a`. -/
theorem isUnit_one_add_kondoJumpOp_iff {n : ℕ} {j a : Fin n} (hja : j ≠ a) (lam : ℂ) :
    IsUnit (1 + (Complex.I * lam / 2) • QuantumInformation.heisenbergSpinOp j a) ↔
      1 + Complex.I * lam / 2 ≠ 0 ∧ 1 - 3 * Complex.I * lam / 2 ≠ 0 := by
  constructor
  · intro hu
    let x : Fin n → Bool := Function.update (fun _ ↦ false) j true
    have hx_ne : x ≠ fun k ↦ x (Equiv.swap j a k) := by
      intro heq
      have hja_eval := congrFun heq j
      rw [Equiv.swap_apply_left] at hja_eval
      simp [x, hja.symm] at hja_eval
    have hket_ne : QuantumInformation.ket x ≠
        QuantumInformation.siteSwapOp j a (QuantumInformation.ket x) := by
      rw [QuantumInformation.siteSwapOp_ket]
      intro hket
      have hcoord := congrArg (fun ψ : QuantumInformation.QubitSpace n ↦ ψ.ofLp x) hket
      rw [QuantumInformation.ket_apply, QuantumInformation.ket_apply] at hcoord
      have h1 : (if x = x then (1 : ℂ) else 0) = 1 := by simp
      rw [h1] at hcoord
      split_ifs at hcoord with hfx
      · exact hx_ne hfx
      · norm_num at hcoord
    have htri_ne : QuantumInformation.ket x +
        QuantumInformation.siteSwapOp j a (QuantumInformation.ket x) ≠ 0 := by
      intro hzero
      have heq : QuantumInformation.ket x =
          -QuantumInformation.siteSwapOp j a (QuantumInformation.ket x) :=
        eq_neg_of_add_eq_zero_left hzero
      have hcoord := congrArg (fun ψ : QuantumInformation.QubitSpace n ↦ ψ.ofLp x) heq
      rw [QuantumInformation.siteSwapOp_ket, PiLp.neg_apply,
        QuantumInformation.ket_apply, QuantumInformation.ket_apply] at hcoord
      have h1 : (if x = x then (1 : ℂ) else 0) = 1 := by simp
      rw [h1] at hcoord
      split_ifs at hcoord <;> norm_num at hcoord
    have hsin_ne : QuantumInformation.ket x -
        QuantumInformation.siteSwapOp j a (QuantumInformation.ket x) ≠ 0 :=
      sub_ne_zero.mpr hket_ne
    have hinj : ∀ v : QuantumInformation.QubitSpace n,
        (hu.unit : Module.End ℂ (QuantumInformation.QubitSpace n)) v = 0 → v = 0 := by
      intro v hv
      have hinv := congrArg (↑hu.unit⁻¹ : Module.End ℂ (QuantumInformation.QubitSpace n)) hv
      rwa [← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_apply_eq_self, map_zero] at hinv
    have hsmul : ∀ (c : ℂ) (v : QuantumInformation.QubitSpace n), v + c • v = (1 + c) • v :=
      fun c v ↦ by rw [add_smul, one_smul]
    constructor
    · intro h1z
      have happly : (hu.unit : Module.End ℂ (QuantumInformation.QubitSpace n))
          (QuantumInformation.ket x +
            QuantumInformation.siteSwapOp j a (QuantumInformation.ket x)) = 0 := by
        rw [IsUnit.unit_spec]
        simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply,
          QuantumInformation.heisenbergSpinOp_ket_add_eq hja]
        rw [hsmul, h1z, zero_smul]
      exact htri_ne (hinj _ happly)
    · intro h3z
      have happly : (hu.unit : Module.End ℂ (QuantumInformation.QubitSpace n))
          (QuantumInformation.ket x -
            QuantumInformation.siteSwapOp j a (QuantumInformation.ket x)) = 0 := by
        rw [IsUnit.unit_spec]
        simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply,
          QuantumInformation.heisenbergSpinOp_ket_sub_eq hja, smul_smul]
        rw [hsmul, show (1 : ℂ) + Complex.I * lam / 2 * (-3) = 1 - 3 * Complex.I * lam / 2 by
          ring, h3z, zero_smul]
      exact hsin_ne (hinj _ happly)
  · rintro ⟨h1, h3⟩
    exact isUnit_one_add_kondoJumpOp hja h1 h3

/-- Invertibility of `1 - kondoJumpOp j a lam` as a `Module.End` unit for Cayley
transformation. -/
theorem isUnit_one_sub_kondoJumpOp {n : ℕ} {j a : Fin n} (hja : j ≠ a) {lam : ℂ}
    (h1 : 1 + Complex.I * lam / 2 ≠ 0) (h3 : 1 - 3 * Complex.I * lam / 2 ≠ 0) :
    IsUnit ((1 : Module.End ℂ (QuantumInformation.QubitSpace n)) - kondoJumpOp j a lam) := by
  rw [one_sub_kondoJumpOp_eq]
  exact isUnit_one_add_kondoJumpOp hja h1 h3

/-- Bare coupling $S$-matrix parameter
$g(\lambda) = \frac{1}{2\lambda}(1 - \frac{3}{4}\lambda^2)$ (`main.tex:187`). -/
noncomputable def bareCouplingSParam (lam : ℂ) : ℂ :=
  (1 / (2 * lam)) * (1 - 3 * lam ^ 2 / 4)

/-- Function-level definitional expansion of `bareCouplingSParam`. -/
theorem bareCouplingSParam_def :
    bareCouplingSParam = fun lam : ℂ ↦ (1 / (2 * lam)) * (1 - 3 * lam ^ 2 / 4) := by
  rfl

/-- Pointwise evaluation of `bareCouplingSParam`. -/
@[simp]
theorem bareCouplingSParam_apply (lam : ℂ) :
    bareCouplingSParam lam = (1 / (2 * lam)) * (1 - 3 * lam ^ 2 / 4) := by
  rfl

/-- Exact factorization of the particle-impurity $S$-matrix denominator $i g(\lambda) + 1$:
$$i g(\lambda) + 1 = \frac{i}{2\lambda}\left(1 - \frac{i\lambda}{2}\right)
  \left(1 - \frac{3 i\lambda}{2}\right).$$ -/
theorem one_add_I_mul_bareCouplingSParam {lam : ℂ} (hlam : lam ≠ 0) :
    Complex.I * bareCouplingSParam lam + 1 =
      (Complex.I / (2 * lam)) * (1 - Complex.I * lam / 2) * (1 - 3 * Complex.I * lam / 2) := by
  rw [bareCouplingSParam_apply]
  field_simp [hlam]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  ring_nf
  rw [Complex.I_sq, hI3]
  ring

/-- Non-vanishing criterion for the $S$-matrix denominator $i g(\lambda) + 1$ when
$\lambda \ne 0$. -/
theorem one_add_I_mul_bareCouplingSParam_ne_zero_iff {lam : ℂ} (hlam : lam ≠ 0) :
    Complex.I * bareCouplingSParam lam + 1 ≠ 0 ↔
      1 - Complex.I * lam / 2 ≠ 0 ∧ 1 - 3 * Complex.I * lam / 2 ≠ 0 := by
  rw [one_add_I_mul_bareCouplingSParam hlam]
  have hpre : Complex.I / (2 * lam) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (mul_ne_zero two_ne_zero hlam)
  simp [hpre, mul_eq_zero]

/-- Particle-impurity $S$-matrix $S^{j,a}(g) = \frac{i g I + P_{j,a}}{i g + 1}$ acting on
`QubitSpace n` (`main.tex:186`). -/
noncomputable def impuritySMatrix {n : ℕ} (j a : Fin n) (g : ℂ) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  (Complex.I * g + 1)⁻¹ • ((Complex.I * g) • LinearMap.id + QuantumInformation.siteSwapOp j a)

/-- Definitional expansion of `impuritySMatrix`. -/
theorem impuritySMatrix_def {n : ℕ} (j a : Fin n) (g : ℂ) :
    impuritySMatrix j a g =
      (Complex.I * g + 1)⁻¹ •
        ((Complex.I * g) • LinearMap.id + QuantumInformation.siteSwapOp j a) := by
  rfl

/-- Pointwise evaluation of `impuritySMatrix`. -/
@[simp]
theorem impuritySMatrix_apply {n : ℕ} (j a : Fin n) (g : ℂ)
    (ψ : QuantumInformation.QubitSpace n) :
    impuritySMatrix j a g ψ =
      (Complex.I * g + 1)⁻¹ • ((Complex.I * g) • ψ + QuantumInformation.siteSwapOp j a ψ) := by
  rfl

/-- **Cayley-transform solution of the Kondo jump condition**: whenever
$1 + i\lambda/2 \ne 0$ and $1 - 3i\lambda/2 \ne 0$ ($j \ne a$), the Rankine–Hugoniot jump
equation is equivalent to $v_+ = \mathcal{C}(K_{j,a}(\lambda)) v_-$. -/
theorem kondo_jump_iff_cayleyTransform {n : ℕ} {j a : Fin n} (hja : j ≠ a) {lam : ℂ}
    (h1 : 1 + Complex.I * lam / 2 ≠ 0) (h3 : 1 - 3 * Complex.I * lam / 2 ≠ 0)
    (vPlus vMinus : QuantumInformation.QubitSpace n) :
    -Complex.I • (vPlus - vMinus) +
        ((lam / 2) • QuantumInformation.heisenbergSpinOp j a) (vPlus + vMinus) = 0 ↔
      vPlus = Module.End.cayleyTransform (kondoJumpOp j a lam)
        (isUnit_one_sub_kondoJumpOp hja h1 h3) vMinus := by
  let hK := isUnit_one_sub_kondoJumpOp hja h1 h3
  have heq_mul :
      -Complex.I • (vPlus - vMinus) +
          ((lam / 2) • QuantumInformation.heisenbergSpinOp j a) (vPlus + vMinus) = 0 ↔
        ((1 : Module.End ℂ (QuantumInformation.QubitSpace n)) - kondoJumpOp j a lam) vPlus =
          ((1 : Module.End ℂ (QuantumInformation.QubitSpace n)) + kondoJumpOp j a lam) vMinus := by
    have hI : ∀ w : QuantumInformation.QubitSpace n, w = 0 ↔ Complex.I • w = 0 := by
      intro w
      constructor
      · intro hw; rw [hw, smul_zero]
      · intro hIw
        have hneg := congrArg (-Complex.I • ·) hIw
        rw [smul_smul, smul_zero, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at hneg
        exact hneg
    rw [hI]
    have hLHS :
        Complex.I • (-Complex.I • (vPlus - vMinus) +
            ((lam / 2) • QuantumInformation.heisenbergSpinOp j a) (vPlus + vMinus)) =
          ((1 - kondoJumpOp j a lam) vPlus) - ((1 + kondoJumpOp j a lam) vMinus) := by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self, kondoJumpOp_apply,
        LinearMap.smul_apply, map_add, smul_add, smul_smul]
      have hI2 : Complex.I * -Complex.I = 1 := by
        rw [mul_neg, Complex.I_mul_I, neg_neg]
      have hIc : Complex.I * (lam / 2) = Complex.I * lam / 2 := by ring
      rw [hI2, one_smul, hIc]
      abel
    rw [hLHS, sub_eq_zero]
  rw [heq_mul]
  constructor
  · intro h
    have hinv := congrArg (↑hK.unit⁻¹ : Module.End ℂ (QuantumInformation.QubitSpace n)) h
    have hl : (↑hK.unit⁻¹ : Module.End ℂ (QuantumInformation.QubitSpace n))
        ((1 - kondoJumpOp j a lam) vPlus) = vPlus := by
      rw [← mul_apply_eq_comp, IsUnit.val_inv_mul, one_apply_eq_self]
    have hr : (↑hK.unit⁻¹ : Module.End ℂ (QuantumInformation.QubitSpace n))
        ((1 + kondoJumpOp j a lam) vMinus) =
        Module.End.cayleyTransform (kondoJumpOp j a lam) hK vMinus := by
      rw [← mul_apply_eq_comp, ← Module.End.cayleyTransform_eq_unit_inv_mul]
    rw [hl, hr] at hinv
    exact hinv
  · intro h
    rw [h, ← mul_apply_eq_comp, Module.End.one_sub_mul_cayleyTransform]

/-- Exact operator identity equating `cayleyTransform (kondoJumpOp j a lam)` with the
phase-shifted `impuritySMatrix j a (bareCouplingSParam lam)`. -/
theorem cayleyTransform_kondoJumpOp_eq_impuritySMatrix {n : ℕ} {j a : Fin n} (hja : j ≠ a)
    {lam : ℂ} (hlam : lam ≠ 0) (h1 : 1 + Complex.I * lam / 2 ≠ 0)
    (hm : 1 - Complex.I * lam / 2 ≠ 0) (h3 : 1 - 3 * Complex.I * lam / 2 ≠ 0) :
    Module.End.cayleyTransform (kondoJumpOp j a lam) (isUnit_one_sub_kondoJumpOp hja h1 h3) =
      ((1 - Complex.I * lam / 2) / (1 + Complex.I * lam / 2)) •
        impuritySMatrix j a (bareCouplingSParam lam) := by
  let hK := isUnit_one_sub_kondoJumpOp hja h1 h3
  have hden_s : Complex.I * bareCouplingSParam lam + 1 ≠ 0 :=
    (one_add_I_mul_bareCouplingSParam_ne_zero_iff hlam).mpr ⟨hm, h3⟩
  let S : Module.End ℂ (QuantumInformation.QubitSpace n) :=
    ((1 - Complex.I * lam / 2) / (1 + Complex.I * lam / 2)) •
      impuritySMatrix j a (bareCouplingSParam lam)
  have heq : (1 - kondoJumpOp j a lam) * S = 1 + kondoJumpOp j a lam := by
    let P : Module.End ℂ (QuantumInformation.QubitSpace n) := QuantumInformation.siteSwapOp j a
    let I : Module.End ℂ (QuantumInformation.QubitSpace n) := 1
    have h1K : (1 - kondoJumpOp j a lam) =
        (1 - Complex.I * lam / 2) • I + (Complex.I * lam) • P := by
      rw [one_sub_kondoJumpOp_eq, QuantumInformation.heisenbergSpinOp_eq_siteSwapOp hja]
      change I + (Complex.I * lam / 2) • ((2 : ℂ) • P - I) =
        (1 - Complex.I * lam / 2) • I + (Complex.I * lam) • P
      rw [smul_sub, smul_smul, sub_smul, one_smul]
      have hc : Complex.I * lam / 2 * 2 = Complex.I * lam := by ring
      rw [hc]
      abel
    have h1K_add : (1 + kondoJumpOp j a lam) =
        (1 + Complex.I * lam / 2) • I - (Complex.I * lam) • P := by
      rw [kondoJumpOp_def, QuantumInformation.heisenbergSpinOp_eq_siteSwapOp hja]
      change I + -((Complex.I * lam / 2) • ((2 : ℂ) • P - I)) =
        (1 + Complex.I * lam / 2) • I - (Complex.I * lam) • P
      rw [smul_sub, smul_smul, neg_sub, add_smul, one_smul]
      have hc : Complex.I * lam / 2 * 2 = Complex.I * lam := by ring
      rw [hc]
      abel
    have hS : S =
        (((1 - Complex.I * lam / 2) / (1 + Complex.I * lam / 2)) *
          (Complex.I * bareCouplingSParam lam + 1)⁻¹) •
          ((Complex.I * bareCouplingSParam lam) • I + (1 : ℂ) • P) := by
      dsimp [S, P, I]
      rw [impuritySMatrix_def, smul_smul, one_smul]
      rfl
    rw [h1K, hS, h1K_add, Algebra.mul_smul_comm]
    have hmul :
        ((1 - Complex.I * lam / 2) • I + (Complex.I * lam) • P) *
          ((Complex.I * bareCouplingSParam lam) • I + (1 : ℂ) • P) =
          (((1 - Complex.I * lam / 2) * (Complex.I * bareCouplingSParam lam) +
              Complex.I * lam) • I +
            ((1 - Complex.I * lam / 2) +
              Complex.I * lam * (Complex.I * bareCouplingSParam lam)) • P) := by
      change ((1 - Complex.I * lam / 2) •
            (1 : Module.End ℂ (QuantumInformation.QubitSpace n)) + (Complex.I * lam) • P) *
          ((Complex.I * bareCouplingSParam lam) •
            (1 : Module.End ℂ (QuantumInformation.QubitSpace n)) + (1 : ℂ) • P) =
        (((1 - Complex.I * lam / 2) * (Complex.I * bareCouplingSParam lam) +
            Complex.I * lam) • (1 : Module.End ℂ (QuantumInformation.QubitSpace n)) +
          ((1 - Complex.I * lam / 2) +
            Complex.I * lam * (Complex.I * bareCouplingSParam lam)) • P)
      rw [linComb_one_siteSwap_mul, mul_one, mul_one]
    rw [hmul, smul_add, smul_smul, smul_smul]
    have h2 : (2 : ℂ) + Complex.I * lam ≠ 0 := by
      intro h
      apply h1
      rw [show 1 + Complex.I * lam / 2 = (2 + Complex.I * lam) / 2 by ring, h, zero_div]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
    have hcoeff1 :
        ((1 - Complex.I * lam / 2) / (1 + Complex.I * lam / 2)) *
            (Complex.I * bareCouplingSParam lam + 1)⁻¹ *
            ((1 - Complex.I * lam / 2) * (Complex.I * bareCouplingSParam lam) +
              Complex.I * lam) =
          1 + Complex.I * lam / 2 := by
      field_simp [h2, hden_s]
      rw [bareCouplingSParam_apply]
      field_simp [hlam]
      ring_nf
      rw [Complex.I_sq, hI3]
      ring
    have hcoeff2 :
        ((1 - Complex.I * lam / 2) / (1 + Complex.I * lam / 2)) *
            (Complex.I * bareCouplingSParam lam + 1)⁻¹ *
            ((1 - Complex.I * lam / 2) +
              Complex.I * lam * (Complex.I * bareCouplingSParam lam)) =
          -(Complex.I * lam) := by
      field_simp [h2, hden_s]
      rw [bareCouplingSParam_apply]
      field_simp [hlam]
      ring_nf
      rw [Complex.I_sq, hI3]
      ring
    rw [hcoeff1, hcoeff2, neg_smul, ← sub_eq_add_neg]
  have hinv := congrArg (fun T ↦ (↑hK.unit⁻¹ : Module.End ℂ (QuantumInformation.QubitSpace n)) * T)
    heq
  rw [← mul_assoc, IsUnit.val_inv_mul, one_mul,
    ← Module.End.cayleyTransform_eq_unit_inv_mul] at hinv
  exact hinv.symm

/-- **Jump-to-$S$-Matrix Equivalence** (`main.tex:186-190`): on `QubitSpace n`
with $j \ne a$, $\lambda \ne 0$, $1 + i\lambda/2 \ne 0$, $1 - i\lambda/2 \ne 0$, and
$1 - 3i\lambda/2 \ne 0$, the Rankine–Hugoniot jump equation holds if and only if
$$v_+ = \frac{1 - i\lambda/2}{1 + i\lambda/2}\, S^{j,a}\big(g(\lambda)\big)\, v_-$$
where $g(\lambda) = \frac{1}{2\lambda}(1 - \frac{3}{4}\lambda^2)$. -/
theorem kondo_jump_iff_impuritySMatrix {n : ℕ} {j a : Fin n} (hja : j ≠ a) {lam : ℂ}
    (hlam : lam ≠ 0) (h1 : 1 + Complex.I * lam / 2 ≠ 0) (hm : 1 - Complex.I * lam / 2 ≠ 0)
    (h3 : 1 - 3 * Complex.I * lam / 2 ≠ 0)
    (vPlus vMinus : QuantumInformation.QubitSpace n) :
    -Complex.I • (vPlus - vMinus) +
        ((lam / 2) • QuantumInformation.heisenbergSpinOp j a) (vPlus + vMinus) = 0 ↔
      vPlus = ((1 - Complex.I * lam / 2) / (1 + Complex.I * lam / 2)) •
        impuritySMatrix j a (bareCouplingSParam lam) vMinus := by
  rw [kondo_jump_iff_cayleyTransform hja h1 h3,
    cayleyTransform_kondoJumpOp_eq_impuritySMatrix hja hlam h1 hm h3]
  rfl

/-- Sharpness witness at the $S$-matrix pole $\lambda = -2i$ (where $1 - i\lambda/2 = 0$):
the jump equation holds on the singlet state with $v_+ = -2 v_- \ne 0$, whereas the factored
$S$-matrix RHS vanishes identically. -/
theorem kondo_jump_pole_witness_at_neg_two_I :
    let lam : ℂ := -2 * Complex.I
    let vMinus := QuantumInformation.twoQubitSingletState
    let vPlus := (-2 : ℂ) • vMinus
    lam ≠ 0 ∧ 1 + Complex.I * lam / 2 ≠ 0 ∧ 1 - 3 * Complex.I * lam / 2 ≠ 0 ∧
      (-Complex.I • (vPlus - vMinus) +
        ((lam / 2) • QuantumInformation.heisenbergSpinOp (1 : Fin 2) 0) (vPlus + vMinus) = 0) ∧
      ((1 - Complex.I * lam / 2) / (1 + Complex.I * lam / 2)) •
        impuritySMatrix (1 : Fin 2) 0 (bareCouplingSParam lam) vMinus ≠ vPlus := by
  intro lam vMinus vPlus
  have hlam : lam ≠ 0 := by simp [lam]
  have h1 : 1 + Complex.I * lam / 2 ≠ 0 := by
    have : 1 + Complex.I * lam / 2 = 2 := by
      dsimp [lam]; ring_nf; rw [Complex.I_sq]; norm_num
    rw [this]; norm_num
  have h3 : 1 - 3 * Complex.I * lam / 2 ≠ 0 := by
    have : 1 - 3 * Complex.I * lam / 2 = -2 := by
      dsimp [lam]; ring_nf; rw [Complex.I_sq]; norm_num
    rw [this]; norm_num
  have hm0 : 1 - Complex.I * lam / 2 = 0 := by
    dsimp [lam]; ring_nf; rw [Complex.I_sq]; norm_num
  have hsing :
      QuantumInformation.heisenbergSpinOp (1 : Fin 2) 0 vMinus = (-3 : ℂ) • vMinus := by
    rw [QuantumInformation.heisenbergSpinOp_symm]
    exact QuantumInformation.heisenbergSpinOp_twoQubitSingletState
  refine ⟨hlam, h1, h3, ?_, ?_⟩
  · have hsum : vPlus + vMinus = (-1 : ℂ) • vMinus := by
      rw [show vPlus + vMinus = (-2 : ℂ) • vMinus + (1 : ℂ) • vMinus by simp [vPlus], ← add_smul]
      norm_num
    have hdiff : vPlus - vMinus = (-3 : ℂ) • vMinus := by
      rw [show vPlus - vMinus = (-2 : ℂ) • vMinus - (1 : ℂ) • vMinus by simp [vPlus], ← sub_smul]
      norm_num
    rw [hdiff, hsum, LinearMap.smul_apply, map_smul, hsing, smul_smul, smul_smul, smul_smul,
      ← add_smul]
    have hcoeff : -Complex.I * (-3 : ℂ) + (lam / 2) * (-1 : ℂ) * (-3 : ℂ) = 0 := by
      dsimp [lam]; ring
    rw [hcoeff, zero_smul]
  · rw [hm0, zero_div, zero_smul]
    intro hzero
    have hv : vPlus ≠ 0 :=
      smul_ne_zero (by norm_num) QuantumInformation.twoQubitSingletState_ne_zero
    exact hv hzero.symm

/-- Spin-$1/2$ dot-product operator $\vec{\sigma}_j \cdot \vec{S}_a = \frac{1}{2} H_{j,a}$. -/
noncomputable def spinHalfDotOp {n : ℕ} (j a : Fin n) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  (1 / 2 : ℂ) • QuantumInformation.heisenbergSpinOp j a

/-- Definitional expansion of `spinHalfDotOp`. -/
theorem spinHalfDotOp_def {n : ℕ} (j a : Fin n) :
    spinHalfDotOp j a = (1 / 2 : ℂ) • QuantumInformation.heisenbergSpinOp j a := by
  rfl

/-- Pointwise evaluation of `spinHalfDotOp`. -/
@[simp]
theorem spinHalfDotOp_apply {n : ℕ} (j a : Fin n) (ψ : QuantumInformation.QubitSpace n) :
    spinHalfDotOp j a ψ = (1 / 2 : ℂ) • QuantumInformation.heisenbergSpinOp j a ψ := by
  rfl

/-- Unrescaled spin-$1/2$ $S$-matrix parameter $\frac{1}{\lambda}(1 - \frac{3}{16}\lambda^2)$. -/
noncomputable def spinHalfCouplingSParam (lam : ℂ) : ℂ :=
  (1 / lam) * (1 - 3 * lam ^ 2 / 16)

/-- Definitional expansion of `spinHalfCouplingSParam`. -/
theorem spinHalfCouplingSParam_def :
    spinHalfCouplingSParam = fun lam : ℂ ↦ (1 / lam) * (1 - 3 * lam ^ 2 / 16) := by
  rfl

/-- Pointwise evaluation of `spinHalfCouplingSParam`. -/
@[simp]
theorem spinHalfCouplingSParam_apply (lam : ℂ) :
    spinHalfCouplingSParam lam = (1 / lam) * (1 - 3 * lam ^ 2 / 16) := by
  rfl

/-- `spinHalfCouplingSParam lam` equals `bareCouplingSParam (lam / 2)`. -/
theorem spinHalfCouplingSParam_eq_bareCouplingSParam (lam : ℂ) :
    spinHalfCouplingSParam lam = bareCouplingSParam (lam / 2) := by
  simp only [spinHalfCouplingSParam_apply, bareCouplingSParam_apply]
  ring

/-- Unrescaled spin-$1/2$ variant of the jump-to-$S$-matrix equivalence for
$(\lambda / 2) \cdot (\vec{\sigma}_j \cdot \vec{S}_a)$, giving
$g(\lambda) = \frac{1}{\lambda}(1 - \frac{3}{16}\lambda^2)$ and overall phase
$(1 - i\lambda/4)/(1 + i\lambda/4)$. -/
theorem kondo_jump_spinHalf_iff_impuritySMatrix {n : ℕ} {j a : Fin n} (hja : j ≠ a) {lam : ℂ}
    (hlam : lam ≠ 0) (h1 : 1 + Complex.I * lam / 4 ≠ 0) (hm : 1 - Complex.I * lam / 4 ≠ 0)
    (h3 : 1 - 3 * Complex.I * lam / 4 ≠ 0)
    (vPlus vMinus : QuantumInformation.QubitSpace n) :
    -Complex.I • (vPlus - vMinus) +
        ((lam / 2) • spinHalfDotOp j a) (vPlus + vMinus) = 0 ↔
      vPlus = ((1 - Complex.I * lam / 4) / (1 + Complex.I * lam / 4)) •
        impuritySMatrix j a (spinHalfCouplingSParam lam) vMinus := by
  have h1' : 1 + Complex.I * (lam / 2) / 2 ≠ 0 := by
    rw [show 1 + Complex.I * (lam / 2) / 2 = 1 + Complex.I * lam / 4 by ring]
    exact h1
  have hm' : 1 - Complex.I * (lam / 2) / 2 ≠ 0 := by
    rw [show 1 - Complex.I * (lam / 2) / 2 = 1 - Complex.I * lam / 4 by ring]
    exact hm
  have h3' : 1 - 3 * Complex.I * (lam / 2) / 2 ≠ 0 := by
    rw [show 1 - 3 * Complex.I * (lam / 2) / 2 = 1 - 3 * Complex.I * lam / 4 by ring]
    exact h3
  have hlam' : lam / 2 ≠ 0 := div_ne_zero hlam two_ne_zero
  have hmain := kondo_jump_iff_impuritySMatrix hja hlam' h1' hm' h3' vPlus vMinus
  have hLHS :
      ((lam / 2) • spinHalfDotOp j a) (vPlus + vMinus) =
        (((lam / 2) / 2) • QuantumInformation.heisenbergSpinOp j a) (vPlus + vMinus) := by
    simp only [spinHalfDotOp_def, LinearMap.smul_apply, smul_smul]
    ring_nf
  have hPhase :
      (1 - Complex.I * (lam / 2) / 2) / (1 + Complex.I * (lam / 2) / 2) =
        (1 - Complex.I * lam / 4) / (1 + Complex.I * lam / 4) := by
    ring
  rw [hLHS, spinHalfCouplingSParam_eq_bareCouplingSParam, ← hPhase]
  exact hmain

end CayleyImpuritySMatrix

end Papers.arxiv_2608_19519
