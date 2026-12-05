module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart Hadfield, Filip B. Maciejewski,
   Davide Venturelli, "Noise-Directed Adaptive Remapping for Integer Optimization: from qubits
   to (encoded) qudits", arXiv:2606.28234, https://arxiv.org/abs/2606.28234. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2606_28234.BitflipAndNdar
public import Papers.arxiv_2606_28234.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Qudit Weyl-Heisenberg Operators, QFT, and Gauge Multiplicity (Sections 2.3 & 3.2)

Formalizes single-qudit operators, Fourier compilation, and gauge-group multiplicity in Sections
2.3 (`sec:QAOAqudits`), 3.2 (`sec:ndarQuditsCriteria`), and 3.3 of `arXiv:2606.28234`:

- Qudit shift and clock operators `X_d, Z_d` (Eq. (5) `eq:quditPaulis`), unitarity, order `d`,
  Weyl commutation relation `Z_d X_d = ω_d X_d Z_d`, non-Hermiticity for `d > 2`, and Hermiticity
  of `X_d + X_d†`.
- Quantum Fourier transform `F`, `F X_d F† = Z_d`, mixer diagonalization
  `exp(-i β (X + X†)) = F† exp(-i β (Z + Z†)) F`, and `CP = (I ⊗ F) SUM (I ⊗ F†)`.
- Qudit gauge multiplicity: `|(S_d)^n| = (d!)^n > d^n > 2^n` for `d > 2, n ≥ 1`, compatible
  gauge count `((d - 1)!)^n`, and Remark 1 (shift subgroup `ℤ_d^n` vs. non-closed swap gauges).

## Main definitions

- `Papers.arxiv_2606_28234.quditOmega`, `quditOmegaPow`, `quditX`, `quditZ`, `quditQFT`,
  `quditCP`, `quditSUM`.
- `Papers.arxiv_2606_28234.quditShiftPermHom`, `quditShiftSubgroup`.

## Main results

- `Papers.arxiv_2606_28234.quditZ_mul_quditX`, `quditQFT_conj_quditX`,
  `exp_quditMixerSingle_eq_conj_QFT`, `quditCP_eq_conj_SUM`.
- `Papers.arxiv_2606_28234.card_localPermGauges`,
  `Papers.arxiv_2606_28234.card_compatibleQuditGauges`,
  `Papers.arxiv_2606_28234.quditShift_simply_transitive`,
  `Papers.arxiv_2606_28234.quditSwapGauges_not_closed`.
-/

public section

namespace Papers.arxiv_2606_28234

open Cslib.Quantum Matrix
open scoped Kronecker

/-! ### Roots of Unity and Character Orthogonality on `ℤ_d` -/

section RootsOfUnity

/-- Primitive `d`-th root of unity `ω_d = exp(2 π i / d)` (Sec. 2.3, line 595). -/
noncomputable def quditOmega (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

/-- `(ω_d)^d = 1` for `d ≠ 0`. -/
theorem quditOmega_pow_self (d : ℕ) [NeZero d] : (quditOmega d) ^ d = 1 := by
  rw [quditOmega, ← Complex.exp_nat_mul]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have harg : (d : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hd]
  rw [harg, Complex.exp_two_pi_mul_I]

/-- `quditOmega d ≠ 0`. -/
theorem quditOmega_ne_zero (d : ℕ) : quditOmega d ≠ 0 :=
  Complex.exp_ne_zero _

/-- Well-defined `ℤ_d`-exponentiated root of unity `ω_d^k` for `k : ZMod d`. -/
noncomputable def quditOmegaPow (d : ℕ) (k : ZMod d) : ℂ :=
  (quditOmega d) ^ k.val

/-- `ω_d^0 = 1`. -/
@[simp]
theorem quditOmegaPow_zero (d : ℕ) : quditOmegaPow d 0 = 1 := by
  simp [quditOmegaPow]

/-- `ω_d^(a : ZMod d) = (quditOmega d)^a` for any natural `a`. -/
theorem quditOmegaPow_natCast (d : ℕ) [NeZero d] (a : ℕ) :
    quditOmegaPow d (a : ZMod d) = (quditOmega d) ^ a := by
  rw [quditOmegaPow, ZMod.val_natCast]
  have hdiv := (Nat.div_add_mod a d).symm
  calc
    quditOmega d ^ (a % d) = quditOmega d ^ (a % d) * ((quditOmega d) ^ d) ^ (a / d) := by
      rw [quditOmega_pow_self, one_pow, mul_one]
    _ = quditOmega d ^ (a % d + d * (a / d)) := by rw [← pow_mul, ← pow_add]
    _ = quditOmega d ^ a := by rw [add_comm, ← hdiv]

/-- Additivity in the exponent: `ω_d^(a + b) = ω_d^a * ω_d^b`. -/
theorem quditOmegaPow_add (d : ℕ) [NeZero d] (a b : ZMod d) :
    quditOmegaPow d (a + b) = quditOmegaPow d a * quditOmegaPow d b := by
  have hcast : a + b = ((a.val + b.val : ℕ) : ZMod d) := by
    push_cast
    simp
  rw [hcast, quditOmegaPow_natCast, pow_add, quditOmegaPow, quditOmegaPow]

/-- Complex conjugation negates the exponent: `star (ω_d^a) = ω_d^(-a)`. -/
theorem star_quditOmegaPow (d : ℕ) [NeZero d] (a : ZMod d) :
    star (quditOmegaPow d a) = quditOmegaPow d (-a) := by
  have hstar_om : star (quditOmega d) = (quditOmega d)⁻¹ := by
    rw [quditOmega, Complex.star_def, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I / (d : ℂ)) =
        -(2 * Real.pi * Complex.I / (d : ℂ)) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      ring
    rw [hconj, Complex.exp_neg]
  have h1 : star (quditOmegaPow d a) = (quditOmegaPow d a)⁻¹ := by
    rw [quditOmegaPow, star_pow, hstar_om, inv_pow]
  have hmul : quditOmegaPow d a * quditOmegaPow d (-a) = 1 := by
    rw [← quditOmegaPow_add, add_neg_cancel, quditOmegaPow_zero]
  rw [h1]
  exact inv_eq_of_mul_eq_one_right hmul

/-- Subtraction in the exponent: `ω_d^(a - b) = ω_d^a * star (ω_d^b)`. -/
theorem quditOmegaPow_sub (d : ℕ) [NeZero d] (a b : ZMod d) :
    quditOmegaPow d (a - b) = quditOmegaPow d a * star (quditOmegaPow d b) := by
  rw [sub_eq_add_neg, quditOmegaPow_add, star_quditOmegaPow]

/-- `ω_d^a = 1` if and only if `a = 0` in `ZMod d`. -/
theorem quditOmegaPow_eq_one_iff (d : ℕ) [NeZero d] (a : ZMod d) :
    quditOmegaPow d a = 1 ↔ a = 0 := by
  constructor
  · intro h
    rw [quditOmegaPow, quditOmega, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
    rcases h with ⟨n, hn⟩
    have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have heq : ((a.val : ℂ) / (d : ℂ)) = (n : ℂ) := by
      have h1 : ((a.val : ℂ) / (d : ℂ)) * (2 * Real.pi * Complex.I) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by
        calc
          ((a.val : ℂ) / (d : ℂ)) * (2 * Real.pi * Complex.I)
              = (a.val : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      exact mul_right_cancel₀ hpi h1
    have hmul : (a.val : ℂ) = (n : ℂ) * (d : ℂ) := (div_eq_iff hd).mp heq
    have hint : (a.val : ℤ) = n * (d : ℤ) := by exact_mod_cast hmul
    have hlt : (a.val : ℤ) < (d : ℤ) := by exact_mod_cast a.val_lt
    have hnn : (0 : ℤ) ≤ (a.val : ℤ) := Int.natCast_nonneg _
    have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast NeZero.pos d
    have hn0 : n = 0 := by nlinarith
    rw [hn0, zero_mul] at hint
    have hav : a.val = 0 := by exact_mod_cast hint
    exact (ZMod.val_eq_zero a).mp hav
  · rintro rfl
    exact quditOmegaPow_zero d

/-- Character orthogonality on `ℤ_d`: `∑_{m ∈ ℤ_d} ω_d^{m a} = d` if `a = 0` and `0` otherwise. -/
theorem sum_quditOmegaPow_zmod (d : ℕ) [NeZero d] (a : ZMod d) :
    (∑ m : ZMod d, quditOmegaPow d (m * a)) = if a = 0 then (d : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [ZMod.card]
  · simp only [ha, ↓reduceIte]
    have hshift :
        (∑ m : ZMod d, quditOmegaPow d (m * a)) =
          ∑ m : ZMod d, quditOmegaPow d ((m + 1) * a) :=
      (Equiv.sum_comp (Equiv.addRight (1 : ZMod d)) fun m ↦ quditOmegaPow d (m * a)).symm
    have hfac :
        (∑ m : ZMod d, quditOmegaPow d ((m + 1) * a)) =
          quditOmegaPow d a * ∑ m : ZMod d, quditOmegaPow d (m * a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [add_mul, one_mul, quditOmegaPow_add, mul_comm]
    have hzero : (1 - quditOmegaPow d a) * ∑ m : ZMod d, quditOmegaPow d (m * a) = 0 := by
      linear_combination hshift.trans hfac
    have hne : 1 - quditOmegaPow d a ≠ 0 := by
      intro h1
      have : quditOmegaPow d a = 1 := (sub_eq_zero.mp h1).symm
      exact ha ((quditOmegaPow_eq_one_iff d a).mp this)
    exact (mul_eq_zero.mp hzero).resolve_left hne

/-- Normalized Kronecker-delta character identity on `ℤ_d` (Sec. 3.3, line 836):
`(1 / d) ∑_{m ∈ ℤ_d} ω_d^{m (a - b)} = δ_{a, b}`. -/
theorem qudit_char_orthogonality (d : ℕ) [NeZero d] (a b : ZMod d) :
    ((d : ℂ)⁻¹) * ∑ m : ZMod d, quditOmegaPow d (m * (a - b)) = if a = b then 1 else 0 := by
  rw [sum_quditOmegaPow_zmod]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  by_cases hab : a = b
  · subst hab
    simp [hd]
  · have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
    simp [hab, hne]

end RootsOfUnity

/-! ### Single-Qudit Shift, Clock, QFT, CP, and SUM Gates (Sections 2.3 & 3.3) -/

section SingleQuditOperators

/-- Single-qudit shift operator `X_d |j⟩ = |j + 1 mod d⟩` (Sec. 2.3, Eq. (5) `eq:quditPaulis`). -/
noncomputable def quditX (d : ℕ) : Matrix (ZMod d) (ZMod d) ℂ :=
  permMatrix (Equiv.addRight (1 : ZMod d))

/-- Single-qudit clock operator `Z_d |j⟩ = ω_d^j |j⟩` (Sec. 2.3, Eq. (5) `eq:quditPaulis`). -/
noncomputable def quditZ (d : ℕ) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.diagonal (quditOmegaPow d)

/-- `X_d` is unitary. -/
theorem quditX_mem_unitaryGroup (d : ℕ) [NeZero d] :
    quditX d ∈ unitaryGroup (ZMod d) ℂ := by
  rw [quditX]
  exact permMatrix_mem_unitaryGroup _

/-- `Z_d` is unitary. -/
theorem quditZ_mem_unitaryGroup (d : ℕ) [NeZero d] :
    quditZ d ∈ unitaryGroup (ZMod d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, quditZ]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    Matrix.one_apply, ite_mul, zero_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ,
      star_quditOmegaPow, ← quditOmegaPow_add, add_neg_cancel, quditOmegaPow_zero]
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hax : a = x
    · subst hax; simp [Ne.symm hab]
    · simp [hax]

/-- Action of `X_d` on computational basis vector `|j⟩`: `X_d |j⟩ = |j + 1⟩`. -/
theorem quditX_mulVec_ket (d : ℕ) [NeZero d] (j : ZMod d) :
    quditX d *ᵥ (ket j).ofLp = (ket (j + 1)).ofLp := by
  rw [quditX, permMatrix_mulVec_ket]
  rfl

/-- Action of `Z_d` on computational basis vector `|j⟩`: `Z_d |j⟩ = ω_d^j |j⟩`. -/
theorem quditZ_mulVec_ket (d : ℕ) [NeZero d] (j : ZMod d) :
    quditZ d *ᵥ (ket j).ofLp = quditOmegaPow d j • (ket j).ofLp := by
  ext a
  simp only [quditZ, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ket_apply, Pi.smul_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs with h
  · subst h; simp
  · simp

/-- `X_d^r = permMatrix (Equiv.addRight (r : ZMod d))`. -/
theorem quditX_pow (d : ℕ) [NeZero d] (r : ℕ) :
    quditX d ^ r = permMatrix (Equiv.addRight (r : ZMod d)) := by
  induction r with
  | zero =>
    have h0 : Equiv.addRight (0 : ZMod d) = 1 := by ext x; simp
    simp [h0]
  | succ n ih =>
    rw [pow_succ, ih, quditX, ← permMatrix_mul]
    congr 1
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.coe_addRight, Nat.cast_succ]
    ring

/-- `X_d^d = I`. -/
theorem quditX_pow_self (d : ℕ) [NeZero d] : quditX d ^ d = 1 := by
  rw [quditX_pow, ZMod.natCast_self]
  have h0 : Equiv.addRight (0 : ZMod d) = 1 := by ext x; simp
  rw [h0, permMatrix_one]

/-- `Z_d^m` is diagonal with entries `ω_d^(m j)`. -/
theorem quditZ_pow (d : ℕ) [NeZero d] (m : ℕ) :
    quditZ d ^ m = Matrix.diagonal fun j : ZMod d ↦ quditOmegaPow d ((m : ZMod d) * j) := by
  induction m with
  | zero =>
    ext a b
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, ih, quditZ, Matrix.diagonal_mul_diagonal]
    congr 1
    ext j
    rw [← quditOmegaPow_add, Nat.cast_succ, add_mul, one_mul]

/-- `Z_d^d = I`. -/
theorem quditZ_pow_self (d : ℕ) [NeZero d] : quditZ d ^ d = 1 := by
  rw [quditZ_pow, ZMod.natCast_self]
  ext a b
  simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- Weyl commutation relation `Z_d X_d = ω_d X_d Z_d` (Sec. 2.3, line 596). -/
theorem quditZ_mul_quditX (d : ℕ) [NeZero d] :
    quditZ d * quditX d = quditOmega d • (quditX d * quditZ d) := by
  ext a b
  simp only [quditZ, quditX, Matrix.diagonal_mul, Matrix.mul_diagonal, permMatrix_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases h : a = Equiv.addRight (1 : ZMod d) b
  · simp only [h, ↓reduceIte, Equiv.coe_addRight, mul_one, one_mul]
    have h1 : quditOmegaPow d 1 = quditOmega d := by
      have := quditOmegaPow_natCast d 1
      simpa using this
    rw [quditOmegaPow_add, h1]
    ring
  · have h' : a ≠ b + 1 := h
    simp [h']

/-- `[X_d, X_d†] = 0` (Sec. 3.3, line 860). -/
theorem quditX_commute_conjTranspose (d : ℕ) [NeZero d] :
    Commute (quditX d) (quditX d)ᴴ := by
  have h1 := (Matrix.mem_unitaryGroup_iff).mp (quditX_mem_unitaryGroup d)
  have h2 := (Matrix.mem_unitaryGroup_iff').mp (quditX_mem_unitaryGroup d)
  rw [Matrix.star_eq_conjTranspose] at h1 h2
  exact h1.trans h2.symm

/-- For `d > 2`, neither `X_d` nor `Z_d` is Hermitian (Sec. 2.3, line 597). -/
theorem quditX_not_isHermitian {d : ℕ} (hd : 2 < d) :
    ¬ (quditX d).IsHermitian := by
  intro hH
  have h01 := congrArg (fun M : Matrix (ZMod d) (ZMod d) ℂ ↦ M 1 0) hH.eq
  simp only [Matrix.conjTranspose_apply, quditX, permMatrix_apply, Equiv.coe_addRight,
    zero_add] at h01
  have h11 : (1 : ZMod d) + 1 ≠ 0 := by
    intro h
    have hv : ((1 + 1 : ZMod d)).val = 0 := by rw [h, ZMod.val_zero]
    have h2 : (1 + 1 : ZMod d) = ((2 : ℕ) : ZMod d) := by norm_num
    rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt hd] at hv
    omega
  have h01' : (0 : ZMod d) ≠ (1 : ZMod d) + 1 := Ne.symm h11
  simp [h01'] at h01

/-- For `d > 2`, `Z_d` is not Hermitian (Sec. 2.3, line 597). -/
theorem quditZ_not_isHermitian {d : ℕ} [NeZero d] (hd : 2 < d) :
    ¬ (quditZ d).IsHermitian := by
  intro hH
  have h11 := congrArg (fun M : Matrix (ZMod d) (ZMod d) ℂ ↦ M 1 1) hH.eq
  simp only [Matrix.conjTranspose_apply, quditZ, Matrix.diagonal_apply, ↓reduceIte,
    star_quditOmegaPow] at h11
  have h2 : quditOmegaPow d (2 : ZMod d) = 1 := by
    have hmul := congrArg (fun z : ℂ ↦ quditOmegaPow d 1 * z) h11
    rw [← quditOmegaPow_add, add_neg_cancel, quditOmegaPow_zero, ← quditOmegaPow_add] at hmul
    have h11' : (1 : ZMod d) + 1 = 2 := by ring
    rw [h11'] at hmul
    exact hmul.symm
  have h2z : (2 : ZMod d) = 0 := (quditOmegaPow_eq_one_iff d 2).mp h2
  have hv : ((2 : ℕ) : ZMod d).val = 0 := by
    have : ((2 : ℕ) : ZMod d) = 0 := by simpa using h2z
    rw [this, ZMod.val_zero]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd] at hv
  omega

/-- The single-qudit mixer `X_d + X_d†` (and `(X_d + X_d†)/2`) is Hermitian (Sec. 2.3 line 597,
Sec. 3.3 Eq. (13)). -/
theorem quditX_add_conjTranspose_isHermitian (d : ℕ) :
    (quditX d + (quditX d)ᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

/-- Single-qudit Quantum Fourier Transform `F_{a, b} = (1 / √d) ω_d^{a b}` (Sec. 3.3,
lines 863–880). -/
noncomputable def quditQFT (d : ℕ) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun a b ↦ ((Real.sqrt d : ℂ)⁻¹) * quditOmegaPow d (a * b)

/-- `quditQFT d` is unitary: `F ∈ U(d)`. -/
theorem quditQFT_mem_unitaryGroup (d : ℕ) [NeZero d] :
    quditQFT d ∈ unitaryGroup (ZMod d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, quditQFT, Matrix.of_apply,
    Matrix.one_apply]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hsqrt : ((Real.sqrt d : ℂ)⁻¹) * star ((Real.sqrt d : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg d)]
    push_cast; rfl
  have hpt : ∀ c : ZMod d,
      ((Real.sqrt d : ℂ)⁻¹) * quditOmegaPow d (a * c) *
        star (((Real.sqrt d : ℂ)⁻¹) * quditOmegaPow d (b * c)) =
      (d : ℂ)⁻¹ * quditOmegaPow d (c * (a - b)) := by
    intro c
    rw [star_mul]
    calc
      (Real.sqrt d : ℂ)⁻¹ * quditOmegaPow d (a * c) *
          (star (quditOmegaPow d (b * c)) * star (Real.sqrt d : ℂ)⁻¹)
          = ((Real.sqrt d : ℂ)⁻¹ * star (Real.sqrt d : ℂ)⁻¹) *
              (quditOmegaPow d (a * c) * star (quditOmegaPow d (b * c))) := by ring
      _ = (d : ℂ)⁻¹ * quditOmegaPow d (a * c - b * c) := by
            rw [hsqrt, ← quditOmegaPow_sub]
      _ = (d : ℂ)⁻¹ * quditOmegaPow d (c * (a - b)) := by
            congr 2; ring
  rw [Finset.sum_congr rfl fun c _ ↦ hpt c, ← Finset.mul_sum, qudit_char_orthogonality]

/-- Fourier diagonalization identity `F X_d F† = Z_d` (Sec. 3.3, line 864). -/
theorem quditQFT_conj_quditX (d : ℕ) [NeZero d] :
    quditQFT d * quditX d * (quditQFT d)ᴴ = quditZ d := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, quditQFT, quditX, quditZ,
    Matrix.of_apply, permMatrix_apply, Matrix.diagonal_apply]
  have hsqrt : ((Real.sqrt d : ℂ)⁻¹) * star ((Real.sqrt d : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg d)]
    push_cast; rfl
  have hpt : ∀ j : ZMod d,
      (∑ k : ZMod d, ((Real.sqrt d : ℂ)⁻¹) * quditOmegaPow d (a * k) *
          if k = Equiv.addRight (1 : ZMod d) j then (1 : ℂ) else 0) *
        star (((Real.sqrt d : ℂ)⁻¹) * quditOmegaPow d (b * j)) =
      quditOmegaPow d a * ((d : ℂ)⁻¹ * quditOmegaPow d (j * (a - b))) := by
    intro j
    have hsum :
        (∑ k : ZMod d, ((Real.sqrt d : ℂ)⁻¹) * quditOmegaPow d (a * k) *
          if k = Equiv.addRight (1 : ZMod d) j then (1 : ℂ) else 0) =
        ((Real.sqrt d : ℂ)⁻¹) * quditOmegaPow d (a * (j + 1)) := by
      rw [Finset.sum_eq_single (Equiv.addRight (1 : ZMod d) j)]
      · simp
      · intro k _ hk
        have hk' : k ≠ j + 1 := hk
        simp [hk']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, star_mul]
    calc
      (Real.sqrt d : ℂ)⁻¹ * quditOmegaPow d (a * (j + 1)) *
          (star (quditOmegaPow d (b * j)) * star (Real.sqrt d : ℂ)⁻¹)
          = ((Real.sqrt d : ℂ)⁻¹ * star (Real.sqrt d : ℂ)⁻¹) *
              (quditOmegaPow d (a + a * j) * star (quditOmegaPow d (b * j))) := by
            have : a * (j + 1) = a + a * j := by ring
            rw [this]; ring
      _ = (d : ℂ)⁻¹ * (quditOmegaPow d a * quditOmegaPow d (a * j - b * j)) := by
            rw [hsqrt, quditOmegaPow_add, mul_assoc, ← quditOmegaPow_sub]
      _ = quditOmegaPow d a * ((d : ℂ)⁻¹ * quditOmegaPow d (j * (a - b))) := by
            have : a * j - b * j = j * (a - b) := by ring
            rw [this]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hpt j, ← Finset.mul_sum, ← Finset.mul_sum,
    qudit_char_orthogonality]
  split_ifs <;> simp

/-- Qudit partial-mixer diagonalization by QFT (Sec. 3.3, lines 869–873):
`exp(-i β (X_d + X_d†)) = F† exp(-i β (Z_d + Z_d†)) F`. -/
theorem exp_quditMixerSingle_eq_conj_QFT (d : ℕ) [NeZero d] (β : ℝ) :
    NormedSpace.exp ((-Complex.I * (β : ℂ)) • (quditX d + (quditX d)ᴴ)) =
      (quditQFT d)ᴴ *
        NormedSpace.exp ((-Complex.I * (β : ℂ)) • (quditZ d + (quditZ d)ᴴ)) *
        quditQFT d := by
  have hF := quditQFT_mem_unitaryGroup d
  have hFF : quditQFT d * (quditQFT d)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hF
  have hF'F : (quditQFT d)ᴴ * quditQFT d = 1 := (Matrix.mem_unitaryGroup_iff').mp hF
  have hX : gaugeTransform (quditQFT d) (quditZ d) = quditX d := by
    rw [gaugeTransform_eq, ← quditQFT_conj_quditX]
    calc
      (quditQFT d)ᴴ * (quditQFT d * quditX d * (quditQFT d)ᴴ) * quditQFT d
          = ((quditQFT d)ᴴ * quditQFT d) * quditX d * ((quditQFT d)ᴴ * quditQFT d) := by
            simp [Matrix.mul_assoc]
      _ = quditX d := by rw [hF'F, Matrix.one_mul, Matrix.mul_one]
  have hXdag : gaugeTransform (quditQFT d) (quditZ d)ᴴ = (quditX d)ᴴ := by
    rw [← hX, gaugeTransform_eq, gaugeTransform_eq, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hsum : gaugeTransform (quditQFT d)
      ((-Complex.I * (β : ℂ)) • (quditZ d + (quditZ d)ᴴ)) =
      (-Complex.I * (β : ℂ)) • (quditX d + (quditX d)ᴴ) := by
    rw [gaugeTransform_smul, gaugeTransform_add, hX, hXdag]
  rw [← hsum, ← gaugeTransform_exp_of_mem_unitaryGroup hF, gaugeTransform_eq]

/-- Two-qudit controlled-phase gate `CP |a, b⟩ = ω_d^{a b} |a, b⟩` (Sec. 3.3, line 878). -/
noncomputable def quditCP (d : ℕ) :
    Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ :=
  Matrix.diagonal fun p ↦ quditOmegaPow d (p.1 * p.2)

/-- Two-qudit SUM gate `SUM |a, b⟩ = |a, b + a⟩` (Sec. 3.3, line 880). -/
noncomputable def quditSUM (d : ℕ) :
    Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ :=
  permMatrix
    { toFun := fun p ↦ (p.1, p.2 + p.1)
      invFun := fun p ↦ (p.1, p.2 - p.1)
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := fun ⟨a, b⟩ ↦ by simp }

/-- Exact compilation identity `CP = (I ⊗ F) SUM (I ⊗ F†)` (Sec. 3.3, line 880). -/
theorem quditCP_eq_conj_SUM (d : ℕ) [NeZero d] :
    quditCP d =
      ((1 : Matrix (ZMod d) (ZMod d) ℂ) ⊗ₖ quditQFT d) * quditSUM d *
        ((1 : Matrix (ZMod d) (ZMod d) ℂ) ⊗ₖ (quditQFT d)ᴴ) := by
  have hFXpow : ∀ a : ZMod d,
      quditQFT d * permMatrix (Equiv.addRight a) * (quditQFT d)ᴴ =
        Matrix.diagonal fun b : ZMod d ↦ quditOmegaPow d (a * b) := by
    intro a
    have hnat : permMatrix (Equiv.addRight a) = quditX d ^ a.val := by
      rw [quditX_pow, ZMod.natCast_zmod_val]
    rw [hnat]
    have hF := quditQFT_mem_unitaryGroup d
    have hFF : quditQFT d * (quditQFT d)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hF
    have hF'F : (quditQFT d)ᴴ * quditQFT d = 1 := (Matrix.mem_unitaryGroup_iff').mp hF
    have hconj_pow : ∀ n : ℕ,
        quditQFT d * quditX d ^ n * (quditQFT d)ᴴ = quditZ d ^ n := by
      intro n
      induction n with
      | zero => simp [hFF]
      | succ k ih =>
        calc
          quditQFT d * quditX d ^ (k + 1) * (quditQFT d)ᴴ
              = (quditQFT d * quditX d ^ k * (quditQFT d)ᴴ) *
                  (quditQFT d * quditX d * (quditQFT d)ᴴ) := by
                rw [pow_succ]
                calc
                  quditQFT d * (quditX d ^ k * quditX d) * (quditQFT d)ᴴ
                      = quditQFT d * quditX d ^ k * (1 * quditX d) * (quditQFT d)ᴴ := by
                        simp [Matrix.mul_assoc]
                  _ = quditQFT d * quditX d ^ k * (((quditQFT d)ᴴ * quditQFT d) * quditX d) *
                        (quditQFT d)ᴴ := by rw [hF'F]
                  _ = (quditQFT d * quditX d ^ k * (quditQFT d)ᴴ) *
                        (quditQFT d * quditX d * (quditQFT d)ᴴ) := by simp [Matrix.mul_assoc]
          _ = quditZ d ^ k * quditZ d := by rw [ih, quditQFT_conj_quditX]
          _ = quditZ d ^ (k + 1) := (pow_succ _ _).symm
    rw [hconj_pow a.val, quditZ_pow, ZMod.natCast_zmod_val]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [quditCP, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, quditSUM, permMatrix_apply, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  by_cases ha : a₁ = a₂
  · subst ha
    have houter : ∀ x : ZMod d,
        (∑ y : ZMod d,
          (∑ u : ZMod d, ∑ v : ZMod d,
            ((if a₁ = u then (1 : ℂ) else 0) * quditQFT d b₁ v) *
              if (u, v) = (x, y + x) then (1 : ℂ) else 0) *
          ((if x = a₁ then (1 : ℂ) else 0) * (quditQFT d)ᴴ y b₂)) =
        if x = a₁ then
          (quditQFT d * permMatrix (Equiv.addRight a₁) * (quditQFT d)ᴴ) b₁ b₂
        else 0 := by
      intro x
      by_cases hx : x = a₁
      · subst hx
        simp only [↓reduceIte, one_mul, Matrix.mul_apply, permMatrix_apply]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        congr 1
        have hu : ∀ u : ZMod d,
            (∑ v : ZMod d,
              ((if x = u then (1 : ℂ) else 0) * quditQFT d b₁ v) *
                if (u, v) = (x, y + x) then (1 : ℂ) else 0) =
            if u = x then
              ∑ v : ZMod d, quditQFT d b₁ v * if v = y + x then (1 : ℂ) else 0
            else 0 := by
          intro u
          by_cases hux : u = x
          · subst hux; simp
          · have hxu : x ≠ u := Ne.symm hux
            simp [hux, hxu]
        rw [Finset.sum_congr rfl fun u _ ↦ hu u]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_eq_single (y + x)]
        · simp only [↓reduceIte, mul_one]
          symm
          rw [Finset.sum_eq_single (y + x)]
          · simp
          · intro v _ hv; simp [hv]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hx]
    rw [Finset.sum_congr rfl fun x _ ↦ houter x]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hFXpow a₁, Matrix.diagonal_apply]
    by_cases hb : b₁ = b₂
    · subst hb; simp
    · simp [hb]
  · simp only [Prod.mk.injEq, ha, false_and, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hxa : x = a₂
    · subst hxa
      have h1 : ∀ u v : ZMod d,
          ((if a₁ = u then (1 : ℂ) else 0) * quditQFT d b₁ v) *
            (if u = x ∧ v = y + x then (1 : ℂ) else 0) = 0 := by
        intro u v
        by_cases hu : a₁ = u
        · subst hu
          simp [ha]
        · simp [hu]
      rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ h1 u v]
      simp
    · simp [hxa]

end SingleQuditOperators

/-! ### Qudit Gauge Multiplicity and Remark 1 (Section 3.2) -/

section QuditGaugeMultiplicity

/-- Total number of per-qudit permutation gauges in `(S_d)^n` is `(d!)^n` (Sec. 3.2, line 743). -/
theorem card_localPermGauges (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d] :
    Fintype.card (V → Equiv.Perm (ZMod d)) = d.factorial ^ Fintype.card V := by
  rw [Fintype.card_fun, Fintype.card_perm, ZMod.card]

/-- Strict multiplicity hierarchy `(d!)^n > d^n > 2^n` for `d > 2` and `n ≥ 1`
(Sec. 3.2, line 743). -/
theorem qudit_gauge_strict_ineq {d n : ℕ} (hd : 2 < d) (hn : 1 ≤ n) :
    2 ^ n < d ^ n ∧ d ^ n < d.factorial ^ n := by
  have h1 : 2 ^ n < d ^ n := Nat.pow_lt_pow_left hd (by omega)
  have hfac : d < d.factorial := by
    have h3 : 3 ≤ d := hd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h3
    induction m with
    | zero => decide
    | succ k _ =>
      have h1' : (3 + k + 1).factorial = (3 + k + 1) * (3 + k).factorial :=
        Nat.factorial_succ (3 + k)
      have h2' : 2 ≤ (3 + k).factorial :=
        le_trans (by decide : 2 ≤ (2 : ℕ).factorial) (Nat.factorial_le (by omega))
      have h3' : 3 + (k + 1) = 3 + k + 1 := by omega
      rw [h3', h1']
      nlinarith
  exact ⟨h1, Nat.pow_lt_pow_left hfac (by omega)⟩

/-- Cardinality of the set of per-qudit permutation gauges compatible with a given target
string `y : V → ZMod d` (`∀ v, π v 0 = y v`) is `((d - 1)!)^n` (Sec. 3.2, line 745). -/
theorem card_compatibleQuditGauges (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d]
    (y : V → ZMod d) :
    Fintype.card { π : V → Equiv.Perm (ZMod d) // ∀ v : V, π v 0 = y v } =
      (d - 1).factorial ^ Fintype.card V := by
  have h1 : ∀ c : ZMod d,
      Fintype.card { σ : Equiv.Perm (ZMod d) // σ 0 = c } = (d - 1).factorial := by
    intro c
    let eShift : { σ : Equiv.Perm (ZMod d) // σ 0 = c } ≃
        { σ : Equiv.Perm (ZMod d) // σ 0 = 0 } :=
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨Equiv.addRight (-c) * σ, by simp [hσ]⟩
        invFun := fun ⟨τ, hτ⟩ ↦ ⟨Equiv.addRight c * τ, by simp [hτ]⟩
        left_inv := fun ⟨σ, _⟩ ↦ by ext x; simp
        right_inv := fun ⟨τ, _⟩ ↦ by ext x; simp }
    let eRestr : { σ : Equiv.Perm (ZMod d) // σ 0 = 0 } ≃
        Equiv.Perm { x : ZMod d // x ≠ 0 } :=
      { toFun := fun ⟨σ, hσ⟩ ↦
          { toFun := fun ⟨x, hx⟩ ↦ ⟨σ x, fun h0 ↦ hx (σ.injective (h0.trans hσ.symm))⟩
            invFun := fun ⟨x, hx⟩ ↦
              ⟨σ⁻¹ x, fun h0 ↦ hx (by
                have hxx : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
                rw [← hxx, h0, hσ])⟩
            left_inv := fun ⟨x, _⟩ ↦ by ext; exact σ.symm_apply_apply x
            right_inv := fun ⟨x, _⟩ ↦ by ext; exact σ.apply_symm_apply x }
        invFun := fun τ ↦
          ⟨{ toFun := fun x ↦ if hx : x = 0 then 0 else (τ ⟨x, hx⟩).val
             invFun := fun x ↦ if hx : x = 0 then 0 else (τ⁻¹ ⟨x, hx⟩).val
             left_inv := fun x ↦ by
               by_cases hx : x = 0
               · simp [hx]
               · have hne : (τ ⟨x, hx⟩).val ≠ 0 := (τ ⟨x, hx⟩).property
                 simp only [hx, hne, ↓reduceDIte]
                 exact congrArg Subtype.val (τ.symm_apply_apply ⟨x, hx⟩)
             right_inv := fun x ↦ by
               by_cases hx : x = 0
               · simp [hx]
               · have hne : (τ⁻¹ ⟨x, hx⟩).val ≠ 0 := (τ⁻¹ ⟨x, hx⟩).property
                 simp only [hx, hne, ↓reduceDIte]
                 exact congrArg Subtype.val (τ.apply_symm_apply ⟨x, hx⟩) },
           by simp⟩
        left_inv := fun ⟨σ, hσ⟩ ↦ by
          ext x
          by_cases hx : x = 0
          · subst hx; simp [hσ]
          · simp [hx]
        right_inv := fun τ ↦ by
          ext ⟨x, hx⟩
          simp [hx] }
    rw [Fintype.card_congr eShift, Fintype.card_congr eRestr, Fintype.card_perm]
    have hcard : Fintype.card { x : ZMod d // x ≠ 0 } = d - 1 := by
      rw [Fintype.card_subtype_compl, ZMod.card]
      simp
    rw [hcard]
  let ePi : { π : V → Equiv.Perm (ZMod d) // ∀ v : V, π v 0 = y v } ≃
      (∀ v : V, { σ : Equiv.Perm (ZMod d) // σ 0 = y v }) :=
    { toFun := fun ⟨π, hπ⟩ v ↦ ⟨π v, hπ v⟩
      invFun := fun f ↦ ⟨fun v ↦ (f v).val, fun v ↦ (f v).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr ePi, Fintype.card_pi]
  simp [h1]

/-- For qubits (`d = 2`), the compatible per-qubit permutation gauge is unique (`= 1`), whereas
for `d > 2` and `|V| ≥ 1` there are exponentially many (`≥ 2^{|V|} > 1`) compatible gauges
(Sec. 3.2, lines 744–746). -/
theorem compatibleQuditGauges_qubit_vs_qudit (V : Type*) [Fintype V] [DecidableEq V] :
    (∀ y : V → ZMod 2,
      Fintype.card { π : V → Equiv.Perm (ZMod 2) // ∀ v : V, π v 0 = y v } = 1) ∧
    (∀ (d : ℕ) [NeZero d], 2 < d → 1 ≤ Fintype.card V → ∀ y : V → ZMod d,
      2 ^ Fintype.card V ≤ Fintype.card { π : V → Equiv.Perm (ZMod d) // ∀ v : V, π v 0 = y v } ∧
      1 < Fintype.card { π : V → Equiv.Perm (ZMod d) // ∀ v : V, π v 0 = y v }) := by
  refine ⟨fun y ↦ by rw [card_compatibleQuditGauges]; simp, fun d _ hd hV y ↦ ?_⟩
  rw [card_compatibleQuditGauges]
  have h2 : 2 ≤ (d - 1).factorial := by
    have : 2 ≤ d - 1 := by omega
    calc
      2 = (2 : ℕ).factorial := by decide
      _ ≤ (d - 1).factorial := Nat.factorial_le this
  have hpow : 2 ^ Fintype.card V ≤ (d - 1).factorial ^ Fintype.card V :=
    Nat.pow_le_pow_left h2 _
  have hgt : 1 < 2 ^ Fintype.card V :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hV)
  exact ⟨hpow, lt_of_lt_of_le hgt hpow⟩

/-- Per-qudit cyclic shift permutation `r ↦ (v ↦ Equiv.addRight (r v))` in `(S_d)^V`. -/
def quditShiftPermHom (V : Type*) (d : ℕ) :
    Multiplicative (V → ZMod d) →* (V → Equiv.Perm (ZMod d)) where
  toFun r v := Equiv.addRight (Multiplicative.toAdd r v)
  map_one' := by ext v x; simp
  map_mul' r₁ r₂ := by
    ext v x
    simp only [Pi.mul_apply, Equiv.Perm.mul_apply, Equiv.coe_addRight, toAdd_mul, Pi.add_apply]
    ring

/-- Remark 1 (Sec. 3.2, lines 776–782): the qudit shift gauges form a subgroup of `(S_d)^V`
isomorphic to `ℤ_d^V`, acting simply transitively on `ℤ_d^V` by translations. -/
def quditShiftSubgroup (V : Type*) (d : ℕ) : Subgroup (V → Equiv.Perm (ZMod d)) :=
  (quditShiftPermHom V d).range

/-- `quditShiftPermHom` is injective, giving
`Multiplicative (V → ZMod d) ≃* quditShiftSubgroup V d`. -/
theorem quditShiftPermHom_injective (V : Type*) (d : ℕ) :
    Function.Injective (quditShiftPermHom V d) := by
  intro r₁ r₂ h
  apply Multiplicative.toAdd.injective
  ext v
  have hv := congrFun (congrArg (fun f ↦ (f v : ZMod d → ZMod d)) h) 0
  simpa [quditShiftPermHom] using hv

/-- Simple transitivity of the qudit shift subgroup on `V → ZMod d` (Remark 1, lines 778–779). -/
theorem quditShift_simply_transitive (V : Type*) (d : ℕ) (x y : V → ZMod d) :
    ∃! r : V → ZMod d, (fun v ↦ quditShiftPermHom V d (Multiplicative.ofAdd r) v (x v)) = y := by
  refine ⟨y - x, ?_, ?_⟩
  · ext v; simp [quditShiftPermHom]
  · intro r hr
    ext v
    have hv : x v + r v = y v := congrFun hr v
    exact eq_sub_of_add_eq' hv

/-- Remark 1 negative witness (Sec. 3.2, lines 765, 777): for `d ≥ 3` and nonempty `V`, the
transposition gauge family `{v ↦ swap 0 (y v)}` is not closed under composition (so it does not
form a subgroup of `(S_d)^V`). -/
theorem quditSwapGauges_not_closed {V : Type*} [Nonempty V] {d : ℕ} (hd : 3 ≤ d) :
    ∃ y₁ y₂ : V → ZMod d,
      ¬ ∃ y₃ : V → ZMod d,
        (fun v ↦ Equiv.swap (0 : ZMod d) (y₁ v) * Equiv.swap (0 : ZMod d) (y₂ v)) =
          (fun v ↦ Equiv.swap (0 : ZMod d) (y₃ v)) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨fun _ ↦ 1, fun _ ↦ 2, ?_⟩
  rintro ⟨y₃, hy₃⟩
  have hv := congrFun hy₃ v₀
  have h01 : (1 : ZMod d) ≠ 0 := by
    intro h
    have hv1 : ((1 : ℕ) : ZMod d).val = 0 := by
      have : ((1 : ℕ) : ZMod d) = 0 := by simpa using h
      rw [this, ZMod.val_zero]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv1
    omega
  have h02 : (2 : ZMod d) ≠ 0 := by
    intro h
    have hv2 : ((2 : ℕ) : ZMod d).val = 0 := by
      have : ((2 : ℕ) : ZMod d) = 0 := by simpa using h
      rw [this, ZMod.val_zero]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv2
    omega
  have h12 : (1 : ZMod d) ≠ 2 := by
    intro h
    have : (1 : ZMod d) = 0 := by
      have hsub := congrArg (fun z : ZMod d ↦ z - 1) h
      ring_nf at hsub
      exact hsub.symm
    exact h01 this
  have hsq_rhs : (Equiv.swap (0 : ZMod d) (y₃ v₀) * Equiv.swap (0 : ZMod d) (y₃ v₀)) 0 = 0 := by
    simp
  have hsq_lhs :
      ((Equiv.swap (0 : ZMod d) 1 * Equiv.swap (0 : ZMod d) 2) *
        (Equiv.swap (0 : ZMod d) 1 * Equiv.swap (0 : ZMod d) 2)) 0 = 1 := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h02, h12.symm]
  have hcomp :
      ((Equiv.swap (0 : ZMod d) 1 * Equiv.swap (0 : ZMod d) 2) *
        (Equiv.swap (0 : ZMod d) 1 * Equiv.swap (0 : ZMod d) 2)) 0 =
      (Equiv.swap (0 : ZMod d) (y₃ v₀) * Equiv.swap (0 : ZMod d) (y₃ v₀)) 0 := by
    rw [hv]
  rw [hsq_lhs, hsq_rhs] at hcomp
  exact h01 hcomp

end QuditGaugeMultiplicity

end Papers.arxiv_2606_28234
