module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artus Krohn-Grimberghe, "Exact
   certification of a positive-order Rényi additivity violation for an explicit channel pair",
   arXiv:2608.17376, https://arxiv.org/abs/2608.17376. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17376.QuantumDefs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The CHLMW Channel Pair (`arXiv:2608.17376`, Section 2 and Appendix A)

This module constructs the two explicit 6-dimensional orthogonal subspaces
`R, S ⊂ ℂ⁴ ⊗ ℂ³` printed in Appendix A (`main.tex:667-695`), their exact orthogonal projections
`projR` and `projSbar` (where `S̄` is the entrywise complex conjugate of `S`), the diagonal input
marginals `M_R = diag(5/3, 3/2, 3/2, 4/3)` and `M_{S̄} = diag(4/3, 3/2, 3/2, 5/3)`, the
inverse-input-marginal normalized Choi matrices `choiR`, `choiSbar`, and the CPTP channels
`channelR`, `channelSbar`, and `jointChannel = channelR ⊗ channelSbar`.

It also defines the exact Eisenstein-integer ring `ZOmega = ℤ[ω]` (`ω = e^{2πi/3}`) together with
its star-preserving ring embedding `ZOmega.toComplexHom : ZOmega →+* ℂ`, and proves the exact
local real-orthogonal equivalence `choiSbar = (symUA ⊗ₖ symUB) * choiR * (symUA ⊗ₖ symUB)ᴴ`.
-/

public section

namespace Papers.arxiv_2608_17376

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

section Eisenstein

/-- The primitive cube root of unity `ω = e^{2πi/3}` (`main.tex:670`). -/
noncomputable def omega : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Explicit Cartesian form `ω = -1/2 + (√3/2) i`. -/
theorem omega_eq_cartesian :
    omega = (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have harg : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [omega, harg, Complex.exp_mul_I]
  have h23 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [h23, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [h23, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast
  ring

/-- `ω² = -1 - ω`. -/
theorem omega_sq : omega ^ 2 = -1 - omega := by
  rw [omega_eq_cartesian]
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  linear_combination (Complex.I ^ 2 / 4) * h3 + (3 / 4 : ℂ) * hI

/-- Complex conjugate `ω̄ = -1 - ω`. -/
theorem star_omega : star omega = -1 - omega := by
  rw [omega_eq_cartesian]
  apply Complex.ext
  · simp; ring
  · simp

/-- `ω³ = 1`. -/
theorem omega_cube : omega ^ 3 = 1 := by
  calc
    omega ^ 3 = omega * omega ^ 2 := by ring
    _ = omega * (-1 - omega) := by rw [omega_sq]
    _ = -omega - omega ^ 2 := by ring
    _ = -omega - (-1 - omega) := by rw [omega_sq]
    _ = 1 := by ring

/-- Exact Eisenstein integer `rePart + omPart * ω` in `ℤ[ω]`. -/
@[ext] structure ZOmega where
  /-- Coefficient of `1`. -/
  rePart : ℤ
  /-- Coefficient of `ω`. -/
  omPart : ℤ

namespace ZOmega

instance : DecidableEq ZOmega := fun a b ↦
  if h1 : a.rePart = b.rePart then
    if h2 : a.omPart = b.omPart then
      isTrue (by cases a; cases b; cases h1; cases h2; rfl)
    else isFalse (fun h ↦ h2 (congrArg ZOmega.omPart h))
  else isFalse (fun h ↦ h1 (congrArg ZOmega.rePart h))

/-- Zero in `ℤ[ω]`. -/
@[expose] def zero : ZOmega := ⟨0, 0⟩

/-- One in `ℤ[ω]`. -/
@[expose] def one : ZOmega := ⟨1, 0⟩

/-- Primitive cube root `ω` in `ℤ[ω]`. -/
@[expose] def om : ZOmega := ⟨0, 1⟩

/-- Square `ω² = -1 - ω` in `ℤ[ω]`. -/
@[expose] def omSq : ZOmega := ⟨-1, -1⟩

/-- Addition in `ℤ[ω]`. -/
@[expose] def add (x y : ZOmega) : ZOmega := ⟨x.rePart + y.rePart, x.omPart + y.omPart⟩

/-- Negation in `ℤ[ω]`. -/
@[expose] def neg (x : ZOmega) : ZOmega := ⟨-x.rePart, -x.omPart⟩

/-- Subtraction in `ℤ[ω]`. -/
@[expose] def sub (x y : ZOmega) : ZOmega := ⟨x.rePart - y.rePart, x.omPart - y.omPart⟩

/-- Multiplication in `ℤ[ω]` using `ω² = -1 - ω`. -/
@[expose] def mul (x y : ZOmega) : ZOmega :=
  ⟨x.rePart * y.rePart - x.omPart * y.omPart,
    x.rePart * y.omPart + x.omPart * y.rePart - x.omPart * y.omPart⟩

/-- Complex conjugation in `ℤ[ω]` using `ω̄ = -1 - ω`. -/
@[expose] def conj (x : ZOmega) : ZOmega := ⟨x.rePart - x.omPart, -x.omPart⟩

/-- Squared Euclidean norm `|a + bω|² = a² - ab + b² ∈ ℤ`. -/
@[expose] def normSq (x : ZOmega) : ℤ :=
  x.rePart * x.rePart - x.rePart * x.omPart + x.omPart * x.omPart

instance : Zero ZOmega := ⟨zero⟩
instance : One ZOmega := ⟨one⟩
instance : Add ZOmega := ⟨add⟩
instance : Neg ZOmega := ⟨neg⟩
instance : Sub ZOmega := ⟨sub⟩
instance : Mul ZOmega := ⟨mul⟩
instance : Star ZOmega := ⟨conj⟩

instance : CommRing ZOmega where
  add_assoc := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ↦ by
    apply ZOmega.ext
    · change (_ + _) + _ = _ + (_ + _); ring
    · change (_ + _) + _ = _ + (_ + _); ring
  zero_add := fun ⟨_, _⟩ ↦ by
    apply ZOmega.ext
    · change (0 : ℤ) + _ = _; ring
    · change (0 : ℤ) + _ = _; ring
  add_zero := fun ⟨_, _⟩ ↦ by
    apply ZOmega.ext
    · change _ + (0 : ℤ) = _; ring
    · change _ + (0 : ℤ) = _; ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun ⟨_, _⟩ ↦ by
    apply ZOmega.ext
    · change -_ + _ = (0 : ℤ); ring
    · change -_ + _ = (0 : ℤ); ring
  add_comm := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by
    apply ZOmega.ext
    · change _ + _ = _ + _; ring
    · change _ + _ = _ + _; ring
  sub_eq_add_neg := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by
    apply ZOmega.ext
    · change _ - _ = _ + -_; ring
    · change _ - _ = _ + -_; ring
  mul_assoc := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ ↦ by
    apply ZOmega.ext
    · change (a₁ * b₁ - a₂ * b₂) * c₁ - (a₁ * b₂ + a₂ * b₁ - a₂ * b₂) * c₂ =
        a₁ * (b₁ * c₁ - b₂ * c₂) - a₂ * (b₁ * c₂ + b₂ * c₁ - b₂ * c₂); ring
    · change (a₁ * b₁ - a₂ * b₂) * c₂ + (a₁ * b₂ + a₂ * b₁ - a₂ * b₂) * c₁ -
        (a₁ * b₂ + a₂ * b₁ - a₂ * b₂) * c₂ =
        a₁ * (b₁ * c₂ + b₂ * c₁ - b₂ * c₂) + a₂ * (b₁ * c₁ - b₂ * c₂) -
        a₂ * (b₁ * c₂ + b₂ * c₁ - b₂ * c₂); ring
  one_mul := fun ⟨a₁, a₂⟩ ↦ by
    apply ZOmega.ext
    · change (1 : ℤ) * a₁ - 0 * a₂ = a₁; ring
    · change (1 : ℤ) * a₂ + 0 * a₁ - 0 * a₂ = a₂; ring
  mul_one := fun ⟨a₁, a₂⟩ ↦ by
    apply ZOmega.ext
    · change a₁ * (1 : ℤ) - a₂ * 0 = a₁; ring
    · change a₁ * (0 : ℤ) + a₂ * 1 - a₂ * 0 = a₂; ring
  left_distrib := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ ↦ by
    apply ZOmega.ext
    · change a₁ * (b₁ + c₁) - a₂ * (b₂ + c₂) =
        (a₁ * b₁ - a₂ * b₂) + (a₁ * c₁ - a₂ * c₂); ring
    · change a₁ * (b₂ + c₂) + a₂ * (b₁ + c₁) - a₂ * (b₂ + c₂) =
        (a₁ * b₂ + a₂ * b₁ - a₂ * b₂) + (a₁ * c₂ + a₂ * c₁ - a₂ * c₂); ring
  right_distrib := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ ↦ by
    apply ZOmega.ext
    · change (a₁ + b₁) * c₁ - (a₂ + b₂) * c₂ =
        (a₁ * c₁ - a₂ * c₂) + (b₁ * c₁ - b₂ * c₂); ring
    · change (a₁ + b₁) * c₂ + (a₂ + b₂) * c₁ - (a₂ + b₂) * c₂ =
        (a₁ * c₂ + a₂ * c₁ - a₂ * c₂) + (b₁ * c₂ + b₂ * c₁ - b₂ * c₂); ring
  zero_mul := fun ⟨a₁, a₂⟩ ↦ by
    apply ZOmega.ext
    · change (0 : ℤ) * a₁ - 0 * a₂ = 0; ring
    · change (0 : ℤ) * a₂ + 0 * a₁ - 0 * a₂ = 0; ring
  mul_zero := fun ⟨a₁, a₂⟩ ↦ by
    apply ZOmega.ext
    · change a₁ * (0 : ℤ) - a₂ * 0 = 0; ring
    · change a₁ * (0 : ℤ) + a₂ * 0 - a₂ * 0 = 0; ring
  mul_comm := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ by
    apply ZOmega.ext
    · change a₁ * b₁ - a₂ * b₂ = b₁ * a₁ - b₂ * a₂; ring
    · change a₁ * b₂ + a₂ * b₁ - a₂ * b₂ = b₁ * a₂ + b₂ * a₁ - b₂ * a₂; ring
  natCast n := ⟨(n : ℤ), 0⟩
  natCast_zero := rfl
  natCast_succ n := by
    apply ZOmega.ext
    · change (Nat.succ n : ℤ) = (n : ℤ) + 1; omega
    · rfl
  intCast z := ⟨z, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    apply ZOmega.ext
    · change Int.negSucc n = -((n : ℤ) + 1); omega
    · rfl

instance : StarRing ZOmega where
  star_involutive := fun ⟨a₁, a₂⟩ ↦ by
    apply ZOmega.ext
    · change (a₁ - a₂) - -a₂ = a₁; ring
    · change -(-a₂) = a₂; ring
  star_mul := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ by
    apply ZOmega.ext
    · change (a₁ * b₁ - a₂ * b₂) - (a₁ * b₂ + a₂ * b₁ - a₂ * b₂) =
        (b₁ - b₂) * (a₁ - a₂) - (-b₂) * (-a₂); ring
    · change -(a₁ * b₂ + a₂ * b₁ - a₂ * b₂) =
        (b₁ - b₂) * (-a₂) + (-b₂) * (a₁ - a₂) - (-b₂) * (-a₂); ring
  star_add := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ by
    apply ZOmega.ext
    · change (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂); ring
    · change -(a₂ + b₂) = -a₂ + -b₂; ring

/-- Canonical embedding `ℤ[ω] ↪ ℂ` sending `(a, b)` to `a + b ω`. -/
noncomputable def toComplex (x : ZOmega) : ℂ :=
  (x.rePart : ℂ) + (x.omPart : ℂ) * omega

/-- Ring homomorphism `ℤ[ω] →+* ℂ`. -/
noncomputable def toComplexHom : ZOmega →+* ℂ where
  toFun := toComplex
  map_one' := by
    change ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * omega = 1
    simp
  map_mul' a b := by
    cases a with | mk a₁ a₂ =>
    cases b with | mk b₁ b₂ =>
    change ((a₁ * b₁ - a₂ * b₂ : ℤ) : ℂ) +
        ((a₁ * b₂ + a₂ * b₁ - a₂ * b₂ : ℤ) : ℂ) * omega =
      ((a₁ : ℂ) + (a₂ : ℂ) * omega) * ((b₁ : ℂ) + (b₂ : ℂ) * omega)
    push_cast
    calc
      ((a₁ : ℂ) * b₁ - a₂ * b₂) + (a₁ * b₂ + a₂ * b₁ - a₂ * b₂) * omega
        = a₁ * b₁ + (a₁ * b₂ + a₂ * b₁) * omega + a₂ * b₂ * (-1 - omega) := by ring
      _ = a₁ * b₁ + (a₁ * b₂ + a₂ * b₁) * omega + a₂ * b₂ * omega ^ 2 := by rw [omega_sq]
      _ = (a₁ + a₂ * omega) * (b₁ + b₂ * omega) := by ring
  map_zero' := by
    change ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * omega = 0
    simp
  map_add' a b := by
    cases a with | mk a₁ a₂ =>
    cases b with | mk b₁ b₂ =>
    change ((a₁ + b₁ : ℤ) : ℂ) + ((a₂ + b₂ : ℤ) : ℂ) * omega =
      ((a₁ : ℂ) + (a₂ : ℂ) * omega) + ((b₁ : ℂ) + (b₂ : ℂ) * omega)
    push_cast
    ring

/-- Entry formula for `ZOmega.toComplexHom`. -/
theorem toComplexHom_apply (x : ZOmega) :
    toComplexHom x = (x.rePart : ℂ) + (x.omPart : ℂ) * omega := by
  rfl

/-- `toComplexHom` preserves conjugation (`star`). -/
theorem toComplexHom_star (x : ZOmega) : toComplexHom (star x) = star (toComplexHom x) := by
  cases x with | mk a b =>
  change ((a - b : ℤ) : ℂ) + ((-b : ℤ) : ℂ) * omega = star ((a : ℂ) + (b : ℂ) * omega)
  simp only [star_add, star_mul', star_omega]
  have h1 : star (a : ℂ) = (a : ℂ) := by simp
  have h2 : star (b : ℂ) = (b : ℂ) := by simp
  rw [h1, h2]
  push_cast
  ring

/-- `toComplexHom` commutes with matrix conjugate transpose. -/
theorem mapMatrix_conjTranspose {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ZOmega) :
    (toComplexHom.mapMatrix A).conjTranspose = toComplexHom.mapMatrix A.conjTranspose := by
  ext i j
  simp [Matrix.conjTranspose_apply, RingHom.mapMatrix_apply, toComplexHom_star]

/-- Squared Euclidean norm identity `‖toComplexHom x‖² = (x.normSq : ℝ)`. -/
theorem norm_sq_toComplexHom (x : ZOmega) :
    ‖toComplexHom x‖ ^ 2 = (x.normSq : ℝ) := by
  have hmul : (toComplexHom x) * star (toComplexHom x) = ((x.normSq : ℤ) : ℂ) := by
    rw [← toComplexHom_star, ← map_mul]
    have heq : x * star x = (x.normSq : ZOmega) := by
      cases x with | mk a b =>
      apply ZOmega.ext
      · change a * (a - b) - b * -b = a * a - a * b + b * b; ring
      · change a * -b + b * (a - b) - b * -b = 0; ring
    rw [heq, map_intCast]
  have h1 : (‖toComplexHom x‖ ^ 2 : ℝ) = ((toComplexHom x) * star (toComplexHom x)).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [h1, hmul]
  simp

/-- `x.normSq ≥ 0` for every `x : ZOmega`. -/
theorem normSq_nonneg (x : ZOmega) : 0 ≤ x.normSq := by
  have h : (0 : ℝ) ≤ (x.normSq : ℝ) := by
    rw [← norm_sq_toComplexHom]
    exact sq_nonneg _
  exact_mod_cast h

/-- Value of `toComplexHom` on `om`. -/
theorem toComplexHom_om : toComplexHom om = omega := by
  simp [toComplexHom, toComplex, om]

/-- Value of `toComplexHom` on `omSq`. -/
theorem toComplexHom_omSq : toComplexHom omSq = omega ^ 2 := by
  rw [omega_sq]
  simp [toComplexHom, toComplex, omSq]
  ring

end ZOmega

end Eisenstein

section SubspacesAndChannels

/-- The 6 unnormalized basis vectors of `R ⊂ ℂ⁴ ⊗ ℂ³` in `ℤ[ω]` (`main.tex:675-682`). -/
@[expose] def basisRZ : Fin 6 → (Fin 4 × Fin 3 → ZOmega)
  | ⟨0, _⟩, (0, 1) => 1
  | ⟨0, _⟩, (1, 2) => 1
  | ⟨1, _⟩, (0, 0) => 1
  | ⟨1, _⟩, (1, 1) => 1
  | ⟨1, _⟩, (2, 2) => 1
  | ⟨2, _⟩, (0, 0) => 1
  | ⟨2, _⟩, (1, 1) => ZOmega.om
  | ⟨2, _⟩, (2, 2) => ZOmega.omSq
  | ⟨3, _⟩, (1, 0) => 1
  | ⟨3, _⟩, (2, 1) => ZOmega.omSq
  | ⟨3, _⟩, (3, 2) => ZOmega.om
  | ⟨4, _⟩, (2, 0) => 1
  | ⟨4, _⟩, (3, 1) => -1
  | ⟨5, _⟩, (3, 0) => 1
  | ⟨5, _⟩, (0, 2) => -1
  | _, _ => 0

/-- The 6 unnormalized basis vectors of `S ⊂ ℂ⁴ ⊗ ℂ³` in `ℤ[ω]` (`main.tex:684-691`). -/
@[expose] def basisSZ : Fin 6 → (Fin 4 × Fin 3 → ZOmega)
  | ⟨0, _⟩, (0, 1) => 1
  | ⟨0, _⟩, (1, 2) => -1
  | ⟨1, _⟩, (0, 0) => 1
  | ⟨1, _⟩, (1, 1) => ZOmega.omSq
  | ⟨1, _⟩, (2, 2) => ZOmega.om
  | ⟨2, _⟩, (1, 0) => 1
  | ⟨2, _⟩, (2, 1) => 1
  | ⟨2, _⟩, (3, 2) => 1
  | ⟨3, _⟩, (1, 0) => 1
  | ⟨3, _⟩, (2, 1) => ZOmega.om
  | ⟨3, _⟩, (3, 2) => ZOmega.omSq
  | ⟨4, _⟩, (2, 0) => 1
  | ⟨4, _⟩, (3, 1) => 1
  | ⟨5, _⟩, (3, 0) => 1
  | ⟨5, _⟩, (0, 2) => 1
  | _, _ => 0

/-- The squared Euclidean norms `[2, 3, 3, 3, 2, 2]` of the six basis vectors of `R` (and `S`). -/
@[expose] def basisNormSq : Fin 6 → ℕ := ![2, 3, 3, 3, 2, 2]

/-- The integer multipliers `6 / ‖v_k‖² = [3, 2, 2, 2, 3, 3]`. -/
@[expose] def basisMult : Fin 6 → ℤ := ![3, 2, 2, 2, 3, 3]

/-- The 6 unnormalized CHLMW basis vectors of `R ⊂ ℂ⁴ ⊗ ℂ³`. -/
noncomputable def basisR (k : Fin 6) : EuclideanSpace ℂ (Fin 4 × Fin 3) :=
  WithLp.toLp 2 fun p ↦ ZOmega.toComplexHom (basisRZ k p)

/-- The 6 unnormalized CHLMW basis vectors of `S ⊂ ℂ⁴ ⊗ ℂ³`. -/
noncomputable def basisS (k : Fin 6) : EuclideanSpace ℂ (Fin 4 × Fin 3) :=
  WithLp.toLp 2 fun p ↦ ZOmega.toComplexHom (basisSZ k p)

/-- The 6 unnormalized basis vectors of `S̄` (the entrywise complex conjugate of `S`). -/
noncomputable def basisSbar (k : Fin 6) : EuclideanSpace ℂ (Fin 4 × Fin 3) :=
  vecConj (basisS k)

/-- The subspace `R = span(basisR) ⊂ ℂ⁴ ⊗ ℂ³`. -/
noncomputable def subspaceR : Submodule ℂ (EuclideanSpace ℂ (Fin 4 × Fin 3)) :=
  Submodule.span ℂ (Set.range basisR)

/-- The subspace `S̄ = span(basisSbar) ⊂ ℂ⁴ ⊗ ℂ³`. -/
noncomputable def subspaceSbar : Submodule ℂ (EuclideanSpace ℂ (Fin 4 × Fin 3)) :=
  Submodule.span ℂ (Set.range basisSbar)

private theorem basisRZ_inner_decide :
    ∀ i j : Fin 6,
      (∑ p : Fin 4 × Fin 3, star (basisRZ i p) * basisRZ j p) =
        if i = j then (basisNormSq i : ZOmega) else 0 := by
  decide

private theorem basisSZ_inner_decide :
    ∀ i j : Fin 6,
      (∑ p : Fin 4 × Fin 3, star (basisSZ i p) * basisSZ j p) =
        if i = j then (basisNormSq i : ZOmega) else 0 := by
  decide

private theorem basisRZ_basisSZ_orth_decide :
    ∀ i j : Fin 6,
      (∑ p : Fin 4 × Fin 3, star (basisRZ i p) * basisSZ j p) = 0 := by
  decide

/-- The six basis vectors of `R` are pairwise orthogonal with squared norms `2` or `3`
(`main.tex:692-693`). -/
theorem inner_basisR (i j : Fin 6) :
    inner ℂ (basisR i) (basisR j) = if i = j then (basisNormSq i : ℂ) else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have h1 :
      ∑ p : Fin 4 × Fin 3, (basisR j).ofLp p * star (basisR i).ofLp p =
        ZOmega.toComplexHom (∑ p : Fin 4 × Fin 3, star (basisRZ i p) * basisRZ j p) := by
    rw [map_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [Pi.star_apply, map_mul, ZOmega.toComplexHom_star, mul_comm]
    rfl
  rw [h1, basisRZ_inner_decide i j]
  split_ifs <;> simp

/-- The six basis vectors of `S` are pairwise orthogonal with squared norms `2` or `3`. -/
theorem inner_basisS (i j : Fin 6) :
    inner ℂ (basisS i) (basisS j) = if i = j then (basisNormSq i : ℂ) else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have h1 :
      ∑ p : Fin 4 × Fin 3, (basisS j).ofLp p * star (basisS i).ofLp p =
        ZOmega.toComplexHom (∑ p : Fin 4 × Fin 3, star (basisSZ i p) * basisSZ j p) := by
    rw [map_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [Pi.star_apply, map_mul, ZOmega.toComplexHom_star, mul_comm]
    rfl
  rw [h1, basisSZ_inner_decide i j]
  split_ifs <;> simp

/-- Every basis vector of `R` is orthogonal to every basis vector of `S` (`main.tex:160,692`). -/
theorem inner_basisR_basisS (i j : Fin 6) :
    inner ℂ (basisR i) (basisS j) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have h1 :
      ∑ p : Fin 4 × Fin 3, (basisS j).ofLp p * star (basisR i).ofLp p =
        ZOmega.toComplexHom (∑ p : Fin 4 × Fin 3, star (basisRZ i p) * basisSZ j p) := by
    rw [map_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [Pi.star_apply, map_mul, ZOmega.toComplexHom_star, mul_comm]
    rfl
  rw [h1, basisRZ_basisSZ_orth_decide i j, map_zero]

/-- The six basis vectors of `S̄` are pairwise orthogonal with squared norms `2` or `3`. -/
theorem inner_basisSbar (i j : Fin 6) :
    inner ℂ (basisSbar i) (basisSbar j) = if i = j then (basisNormSq i : ℂ) else 0 := by
  have h : inner ℂ (basisSbar i) (basisSbar j) = star (inner ℂ (basisS i) (basisS j)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, star_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    simp [basisSbar, vecConj_apply, mul_comm]
  rw [h, inner_basisS i j]
  split_ifs <;> simp

/-- Squared norm `‖basisR k‖² = basisNormSq k`. -/
theorem norm_sq_basisR (k : Fin 6) : ‖basisR k‖ ^ 2 = (basisNormSq k : ℝ) := by
  have h := inner_basisR k k
  simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, ← map_pow] at h
  have hre := congrArg RCLike.re h
  simpa only [RCLike.ofReal_re, RCLike.natCast_re] using hre

/-- Squared norm `‖basisSbar k‖² = basisNormSq k`. -/
theorem norm_sq_basisSbar (k : Fin 6) : ‖basisSbar k‖ ^ 2 = (basisNormSq k : ℝ) := by
  have h := inner_basisSbar k k
  simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, ← map_pow] at h
  have hre := congrArg RCLike.re h
  simpa only [RCLike.ofReal_re, RCLike.natCast_re] using hre

/-- Exact `6 * P_R` matrix over `ℤ[ω]`. -/
@[expose] def projR6Z : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ZOmega :=
  Matrix.of fun p q ↦ ∑ k : Fin 6, (basisMult k : ZOmega) * basisRZ k p * star (basisRZ k q)

/-- Exact `6 * P_{S̄}` matrix over `ℤ[ω]`. -/
@[expose] def projSbar6Z : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ZOmega :=
  Matrix.of fun p q ↦ ∑ k : Fin 6, (basisMult k : ZOmega) * star (basisSZ k p) * basisSZ k q

/-- Orthogonal projection matrix `P_R` onto `R`. -/
noncomputable def projR : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ :=
  ∑ k : Fin 6, (((basisNormSq k : ℝ)⁻¹ : ℝ) : ℂ) • pureState (basisR k)

/-- Orthogonal projection matrix `P_{S̄}` onto `S̄`. -/
noncomputable def projSbar : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ :=
  ∑ k : Fin 6, (((basisNormSq k : ℝ)⁻¹ : ℝ) : ℂ) • pureState (basisSbar k)

/-- Exact scaled `ℤ[ω]` representation `projR = (6 : ℂ)⁻¹ • projR6Z.map toComplexHom`. -/
theorem projR_eq_inv_six_smul_projR6Z :
    projR = ((6 : ℂ)⁻¹) • ZOmega.toComplexHom.mapMatrix projR6Z := by
  ext p q
  rw [projR, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
    Matrix.map_apply, projR6Z, Matrix.of_apply, map_sum, Finset.mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, pureState_apply, map_mul, map_mul, map_intCast,
    ZOmega.toComplexHom_star]
  have hm : (((basisNormSq k : ℝ)⁻¹ : ℝ) : ℂ) = (6 : ℂ)⁻¹ * (basisMult k : ℂ) := by
    fin_cases k <;> norm_num [basisNormSq, basisMult]
  rw [hm]
  change (6 : ℂ)⁻¹ * (basisMult k : ℂ) *
      (ZOmega.toComplexHom (basisRZ k p) * star (ZOmega.toComplexHom (basisRZ k q))) =
    (6 : ℂ)⁻¹ * ((basisMult k : ℂ) * ZOmega.toComplexHom (basisRZ k p) *
      star (ZOmega.toComplexHom (basisRZ k q)))
  ring

/-- Exact scaled `ℤ[ω]` representation `projSbar = (6 : ℂ)⁻¹ • projSbar6Z.map toComplexHom`. -/
theorem projSbar_eq_inv_six_smul_projSbar6Z :
    projSbar = ((6 : ℂ)⁻¹) • ZOmega.toComplexHom.mapMatrix projSbar6Z := by
  ext p q
  rw [projSbar, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
    Matrix.map_apply, projSbar6Z, Matrix.of_apply, map_sum, Finset.mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, pureState_apply, map_mul, map_mul, map_intCast,
    ZOmega.toComplexHom_star]
  have hm : (((basisNormSq k : ℝ)⁻¹ : ℝ) : ℂ) = (6 : ℂ)⁻¹ * (basisMult k : ℂ) := by
    fin_cases k <;> norm_num [basisNormSq, basisMult]
  rw [hm, basisSbar, vecConj_apply, vecConj_apply, star_star]
  change (6 : ℂ)⁻¹ * (basisMult k : ℂ) *
      (star (ZOmega.toComplexHom (basisSZ k p)) * ZOmega.toComplexHom (basisSZ k q)) =
    (6 : ℂ)⁻¹ * ((basisMult k : ℂ) * star (ZOmega.toComplexHom (basisSZ k p)) *
      ZOmega.toComplexHom (basisSZ k q))
  ring

/-- Action of a rank-one pure-state matrix `|v⟩⟨v|` on a vector `u`: `(|v⟩⟨v|) u = ⟨v, u⟩ • v`. -/
private theorem pureState_toEuclideanLin_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v u : EuclideanSpace ℂ ι) :
    (pureState v).toEuclideanLin u = (inner ℂ v u) • v := by
  ext i
  change (pureState v *ᵥ u.ofLp) i = (inner ℂ v u) * v.ofLp i
  rw [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Finset.sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [pureState_apply, Pi.star_apply]
  ring

/-- `projR` is the exact orthogonal projection onto `subspaceR`. -/
theorem projR_toEuclideanLin_eq_starProjection (u : EuclideanSpace ℂ (Fin 4 × Fin 3)) :
    projR.toEuclideanLin u = subspaceR.starProjection u := by
  symm
  have hact :
      projR.toEuclideanLin u =
        ∑ k : Fin 6, ((((basisNormSq k : ℝ)⁻¹ : ℝ) : ℂ) * inner ℂ (basisR k) u) • basisR k := by
    rw [projR, map_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, pureState_toEuclideanLin_apply, smul_smul]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [hact]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro w hw
    have hker : ∀ j : Fin 6, inner ℂ (u - projR.toEuclideanLin u) (basisR j) = 0 := by
      intro j
      rw [inner_sub_left, hact, sum_inner]
      have hsum :
          ∑ k : Fin 6,
              inner ℂ (((((basisNormSq k : ℝ)⁻¹ : ℝ) : ℂ) * inner ℂ (basisR k) u) • basisR k)
                (basisR j) =
            inner ℂ u (basisR j) := by
        rw [Finset.sum_eq_single j]
        · rw [inner_smul_left, inner_basisR j j]
          simp only [↓reduceIte]
          have hpos : (basisNormSq j : ℂ) ≠ 0 := by
            fin_cases j <;> norm_num [basisNormSq]
          rw [starRingEnd_apply, star_mul', ← starRingEnd_apply (inner ℂ (basisR j) u),
            inner_conj_symm]
          have hreal : star (((basisNormSq j : ℝ)⁻¹ : ℝ) : ℂ) = ((basisNormSq j : ℝ)⁻¹ : ℂ) := by
            simp
          rw [hreal]
          push_cast
          field_simp [hpos]
        · intro k _ hkj
          rw [inner_smul_left, inner_basisR k j]
          simp [hkj]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      rw [hsum, sub_self]
    refine Submodule.span_induction (p := fun w _ ↦ inner ℂ (u - projR.toEuclideanLin u) w = 0)
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩; exact hker j
    · simp
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]

/-- `projSbar` is the exact orthogonal projection onto `subspaceSbar`. -/
theorem projSbar_toEuclideanLin_eq_starProjection (u : EuclideanSpace ℂ (Fin 4 × Fin 3)) :
    projSbar.toEuclideanLin u = subspaceSbar.starProjection u := by
  symm
  have hact :
      projSbar.toEuclideanLin u =
        ∑ k : Fin 6, ((((basisNormSq k : ℝ)⁻¹ : ℝ) : ℂ) * inner ℂ (basisSbar k) u) •
          basisSbar k := by
    rw [projSbar, map_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, pureState_toEuclideanLin_apply, smul_smul]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [hact]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro w hw
    have hker : ∀ j : Fin 6, inner ℂ (u - projSbar.toEuclideanLin u) (basisSbar j) = 0 := by
      intro j
      rw [inner_sub_left, hact, sum_inner]
      have hsum :
          ∑ k : Fin 6,
              inner ℂ (((((basisNormSq k : ℝ)⁻¹ : ℝ) : ℂ) * inner ℂ (basisSbar k) u) • basisSbar k)
                (basisSbar j) =
            inner ℂ u (basisSbar j) := by
        rw [Finset.sum_eq_single j]
        · rw [inner_smul_left, inner_basisSbar j j]
          simp only [↓reduceIte]
          have hpos : (basisNormSq j : ℂ) ≠ 0 := by
            fin_cases j <;> norm_num [basisNormSq]
          rw [starRingEnd_apply, star_mul', ← starRingEnd_apply (inner ℂ (basisSbar j) u),
            inner_conj_symm]
          have hreal : star (((basisNormSq j : ℝ)⁻¹ : ℝ) : ℂ) = ((basisNormSq j : ℝ)⁻¹ : ℂ) := by
            simp
          rw [hreal]
          push_cast
          field_simp [hpos]
        · intro k _ hkj
          rw [inner_smul_left, inner_basisSbar k j]
          simp [hkj]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      rw [hsum, sub_self]
    refine Submodule.span_induction (p := fun w _ ↦ inner ℂ (u - projSbar.toEuclideanLin u) w = 0)
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩; exact hker j
    · simp
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]

/-- `projR` is positive semidefinite. -/
theorem projR_posSemidef : projR.PosSemidef := by
  rw [projR]
  refine Finset.sum_induction (fun k ↦ (((basisNormSq k : ℝ)⁻¹ : ℝ) : ℂ) • pureState (basisR k))
    (fun M : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun k _ ↦ ?_
  have hsmul : (((basisNormSq k : ℝ)⁻¹ : ℝ) : ℂ) • pureState (basisR k) =
      ((basisNormSq k : ℝ)⁻¹ : ℝ) • pureState (basisR k) := by
    ext p q; simp [Complex.real_smul]
  rw [hsmul]
  exact (posSemidef_pureState (basisR k)).smul (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- `projSbar` is positive semidefinite. -/
theorem projSbar_posSemidef : projSbar.PosSemidef := by
  rw [projSbar]
  refine Finset.sum_induction
    (fun k ↦ (((basisNormSq k : ℝ)⁻¹ : ℝ) : ℂ) • pureState (basisSbar k))
    (fun M : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun k _ ↦ ?_
  have hsmul : (((basisNormSq k : ℝ)⁻¹ : ℝ) : ℂ) • pureState (basisSbar k) =
      ((basisNormSq k : ℝ)⁻¹ : ℝ) • pureState (basisSbar k) := by
    ext p q; simp [Complex.real_smul]
  rw [hsmul]
  exact (posSemidef_pureState (basisSbar k)).smul (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Diagonal entries `w_R = (5/3, 3/2, 3/2, 4/3)` of `M_R = Tr_B(P_R)` (`main.tex:187,363`). -/
noncomputable def wR : Fin 4 → ℝ := ![5 / 3, 3 / 2, 3 / 2, 4 / 3]

/-- Explicit values of `wR`. -/
theorem wR_eq (a : Fin 4) : wR a = ![5 / 3, 3 / 2, 3 / 2, 4 / 3] a := by rfl

/-- Diagonal entries `w_{S̄} = (4/3, 3/2, 3/2, 5/3)` of `M_{S̄} = Tr_B(P_{S̄})`
(`main.tex:188,364`). -/
noncomputable def wSbar : Fin 4 → ℝ := ![4 / 3, 3 / 2, 3 / 2, 5 / 3]

/-- Explicit values of `wSbar`. -/
theorem wSbar_eq (a : Fin 4) : wSbar a = ![4 / 3, 3 / 2, 3 / 2, 5 / 3] a := by rfl

/-- Scaled integer numerators `6 * w_R = (10, 9, 9, 8)`. -/
@[expose] def wR6 : Fin 4 → ℤ := ![10, 9, 9, 8]

/-- Scaled integer numerators `6 * w_{S̄} = (8, 9, 9, 10)`. -/
@[expose] def wSbar6 : Fin 4 → ℤ := ![8, 9, 9, 10]

/-- Positivity of every entry of `w_R`. -/
theorem wR_pos (a : Fin 4) : 0 < wR a := by
  fin_cases a <;> norm_num [wR]

/-- Positivity of every entry of `w_{S̄}`. -/
theorem wSbar_pos (a : Fin 4) : 0 < wSbar a := by
  fin_cases a <;> norm_num [wSbar]

private theorem partialTraceRight_projR6Z_decide :
    ∀ a a' : Fin 4,
      (∑ b : Fin 3, projR6Z (a, b) (a', b)) = if a = a' then (wR6 a : ZOmega) else 0 := by
  decide

private theorem partialTraceRight_projSbar6Z_decide :
    ∀ a a' : Fin 4,
      (∑ b : Fin 3, projSbar6Z (a, b) (a', b)) = if a = a' then (wSbar6 a : ZOmega) else 0 := by
  decide

/-- Input marginal `M_R = Tr_B(P_R) = diag(5/3, 3/2, 3/2, 4/3)` (`main.tex:187`). -/
theorem partialTraceRight_projR :
    partialTraceRight projR = Matrix.diagonal fun a : Fin 4 ↦ (wR a : ℂ) := by
  ext a a'
  rw [projR_eq_inv_six_smul_projR6Z, partialTraceRight_smul, Matrix.smul_apply, smul_eq_mul,
    partialTraceRight_apply]
  have hsum :
      ∑ b : Fin 3, (ZOmega.toComplexHom.mapMatrix projR6Z) (a, b) (a', b) =
        ZOmega.toComplexHom (∑ b : Fin 3, projR6Z (a, b) (a', b)) := by
    rw [map_sum]
    rfl
  rw [hsum, partialTraceRight_projR6Z_decide a a', Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    rw [map_intCast]
    fin_cases a <;> norm_num [wR6, wR]
  · simp

/-- Input marginal `M_{S̄} = Tr_B(P_{S̄}) = diag(4/3, 3/2, 3/2, 5/3)` (`main.tex:188`). -/
theorem partialTraceRight_projSbar :
    partialTraceRight projSbar = Matrix.diagonal fun a : Fin 4 ↦ (wSbar a : ℂ) := by
  ext a a'
  rw [projSbar_eq_inv_six_smul_projSbar6Z, partialTraceRight_smul, Matrix.smul_apply, smul_eq_mul,
    partialTraceRight_apply]
  have hsum :
      ∑ b : Fin 3, (ZOmega.toComplexHom.mapMatrix projSbar6Z) (a, b) (a', b) =
        ZOmega.toComplexHom (∑ b : Fin 3, projSbar6Z (a, b) (a', b)) := by
    rw [map_sum]
    rfl
  rw [hsum, partialTraceRight_projSbar6Z_decide a a', Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    rw [map_intCast]
    fin_cases a <;> norm_num [wSbar6, wSbar]
  · simp

/-- Diagonal matrix `M_R^{-1/2}`. -/
noncomputable def invSqrtMarginalR : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal fun a : Fin 4 ↦ ((Real.sqrt (wR a))⁻¹ : ℂ)

/-- Entry formula for `invSqrtMarginalR`. -/
theorem invSqrtMarginalR_apply (a a' : Fin 4) :
    invSqrtMarginalR a a' = if a = a' then ((Real.sqrt (wR a))⁻¹ : ℂ) else 0 := by
  rw [invSqrtMarginalR, Matrix.diagonal_apply]

/-- Diagonal matrix `M_{S̄}^{-1/2}`. -/
noncomputable def invSqrtMarginalSbar : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal fun a : Fin 4 ↦ ((Real.sqrt (wSbar a))⁻¹ : ℂ)

/-- Entry formula for `invSqrtMarginalSbar`. -/
theorem invSqrtMarginalSbar_apply (a a' : Fin 4) :
    invSqrtMarginalSbar a a' = if a = a' then ((Real.sqrt (wSbar a))⁻¹ : ℂ) else 0 := by
  rw [invSqrtMarginalSbar, Matrix.diagonal_apply]

/-- `M_R^{-1/2}` is Hermitian. -/
theorem invSqrtMarginalR_isHermitian : invSqrtMarginalR.IsHermitian := by
  ext a a'
  by_cases h : a = a'
  · subst h; simp [invSqrtMarginalR, Matrix.conjTranspose_apply]
  · simp [invSqrtMarginalR, Matrix.conjTranspose_apply, h, Ne.symm h]

/-- `M_{S̄}^{-1/2}` is Hermitian. -/
theorem invSqrtMarginalSbar_isHermitian : invSqrtMarginalSbar.IsHermitian := by
  ext a a'
  by_cases h : a = a'
  · subst h; simp [invSqrtMarginalSbar, Matrix.conjTranspose_apply]
  · simp [invSqrtMarginalSbar, Matrix.conjTranspose_apply, h, Ne.symm h]

/-- Normalized Choi matrix `J_R = (M_R^{-1/2} ⊗ I_B) P_R (M_R^{-1/2} ⊗ I_B)` (`main.tex:192`). -/
noncomputable def choiR : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ :=
  (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) * projR *
    (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))

/-- Congruence formula for `choiR`. -/
theorem choiR_eq_mul :
    choiR = (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) * projR *
      (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  rfl

/-- Normalized Choi matrix `J_{S̄} = (M_{S̄}^{-1/2} ⊗ I_B) P_{S̄} (M_{S̄}^{-1/2} ⊗ I_B)`
(`main.tex:192`). -/
noncomputable def choiSbar : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ :=
  (invSqrtMarginalSbar ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) * projSbar *
    (invSqrtMarginalSbar ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))

/-- Entry formula for `choiR`. -/
theorem choiR_apply (a a' : Fin 4) (b b' : Fin 3) :
    choiR (a, b) (a', b') =
      ((Real.sqrt (wR a))⁻¹ : ℂ) * projR (a, b) (a', b') * ((Real.sqrt (wR a'))⁻¹ : ℂ) := by
  rw [choiR, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    invSqrtMarginalR, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a']
  · rw [Finset.sum_eq_single b']
    · simp only [↓reduceIte, mul_one]
      congr 1
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro v _ hv; simp [Ne.symm hv]
        · intro hm; exact (hm (Finset.mem_univ b)).elim
      · intro u _ hu; simp [Ne.symm hu]
      · intro hm; exact (hm (Finset.mem_univ a)).elim
    · intro y _ hy; simp [hy]
    · intro hm; exact (hm (Finset.mem_univ b')).elim
  · intro x _ hx; simp [hx]
  · intro hm; exact (hm (Finset.mem_univ a')).elim

/-- Entry formula for `choiSbar`. -/
theorem choiSbar_apply (a a' : Fin 4) (b b' : Fin 3) :
    choiSbar (a, b) (a', b') =
      ((Real.sqrt (wSbar a))⁻¹ : ℂ) * projSbar (a, b) (a', b') *
        ((Real.sqrt (wSbar a'))⁻¹ : ℂ) := by
  rw [choiSbar, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    invSqrtMarginalSbar, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a']
  · rw [Finset.sum_eq_single b']
    · simp only [↓reduceIte, mul_one]
      congr 1
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro v _ hv; simp [Ne.symm hv]
        · intro hm; exact (hm (Finset.mem_univ b)).elim
      · intro u _ hu; simp [Ne.symm hu]
      · intro hm; exact (hm (Finset.mem_univ a)).elim
    · intro y _ hy; simp [hy]
    · intro hm; exact (hm (Finset.mem_univ b')).elim
  · intro x _ hx; simp [hx]
  · intro hm; exact (hm (Finset.mem_univ a')).elim

/-- `choiR` is positive semidefinite (`main.tex:195`). -/
theorem choiR_posSemidef : choiR.PosSemidef := by
  have hH : (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ =
      invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, invSqrtMarginalR_isHermitian.eq, Matrix.conjTranspose_one]
  have hEq : choiR = (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ * projR *
      (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    rw [hH, choiR]
  rw [hEq]
  exact projR_posSemidef.conjTranspose_mul_mul_same _

/-- `choiSbar` is positive semidefinite (`main.tex:195`). -/
theorem choiSbar_posSemidef : choiSbar.PosSemidef := by
  have hH : (invSqrtMarginalSbar ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ =
      invSqrtMarginalSbar ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, invSqrtMarginalSbar_isHermitian.eq,
      Matrix.conjTranspose_one]
  have hEq : choiSbar = (invSqrtMarginalSbar ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ * projSbar *
      (invSqrtMarginalSbar ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    rw [hH, choiSbar]
  rw [hEq]
  exact projSbar_posSemidef.conjTranspose_mul_mul_same _

/-- `Tr_B(J_R) = I_4` (`main.tex:195`). -/
theorem partialTraceRight_choiR : partialTraceRight choiR = 1 := by
  ext a a'
  rw [partialTraceRight_apply]
  have hsum :
      ∑ b : Fin 3, choiR (a, b) (a', b) =
        ((Real.sqrt (wR a))⁻¹ : ℂ) * (partialTraceRight projR a a') *
          ((Real.sqrt (wR a'))⁻¹ : ℂ) := by
    rw [partialTraceRight_apply, Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun b _ ↦ choiR_apply a a' b b
  rw [hsum, partialTraceRight_projR, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    have hw : 0 < wR a := wR_pos a
    have hsq : Real.sqrt (wR a) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
    have hsqc : ((Real.sqrt (wR a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq
    calc
      ((Real.sqrt (wR a))⁻¹ : ℂ) * (wR a : ℂ) * ((Real.sqrt (wR a))⁻¹ : ℂ)
        = (wR a : ℂ) / ((Real.sqrt (wR a) : ℂ) * (Real.sqrt (wR a) : ℂ)) := by
            field_simp [hsqc]
      _ = (wR a : ℂ) / (wR a : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw.le]
      _ = 1 := div_self (Complex.ofReal_ne_zero.mpr hw.ne')
  · simp

/-- `Tr_B(J_{S̄}) = I_4` (`main.tex:195`). -/
theorem partialTraceRight_choiSbar : partialTraceRight choiSbar = 1 := by
  ext a a'
  rw [partialTraceRight_apply]
  have hsum :
      ∑ b : Fin 3, choiSbar (a, b) (a', b) =
        ((Real.sqrt (wSbar a))⁻¹ : ℂ) * (partialTraceRight projSbar a a') *
          ((Real.sqrt (wSbar a'))⁻¹ : ℂ) := by
    rw [partialTraceRight_apply, Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun b _ ↦ choiSbar_apply a a' b b
  rw [hsum, partialTraceRight_projSbar, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    have hw : 0 < wSbar a := wSbar_pos a
    have hsq : Real.sqrt (wSbar a) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
    have hsqc : ((Real.sqrt (wSbar a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq
    calc
      ((Real.sqrt (wSbar a))⁻¹ : ℂ) * (wSbar a : ℂ) * ((Real.sqrt (wSbar a))⁻¹ : ℂ)
        = (wSbar a : ℂ) / ((Real.sqrt (wSbar a) : ℂ) * (Real.sqrt (wSbar a) : ℂ)) := by
            field_simp [hsqc]
      _ = (wSbar a : ℂ) / (wSbar a : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw.le]
      _ = 1 := div_self (Complex.ofReal_ne_zero.mpr hw.ne')
  · simp

/-- The CHLMW quantum channel `𝒩_R : M₄(ℂ) → M₃(ℂ)` (`main.tex:193`). -/
noncomputable abbrev channelR : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 3) (Fin 3) ℂ :=
  choiChannel choiR

/-- The CHLMW quantum channel `𝒩_{S̄} : M₄(ℂ) → M₃(ℂ)` (`main.tex:193`). -/
noncomputable abbrev channelSbar : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 3) (Fin 3) ℂ :=
  choiChannel choiSbar

/-- The tensor-product quantum channel `𝒩_R ⊗ 𝒩_{S̄} : M_{4×4}(ℂ) → M_{3×3}(ℂ)`. -/
noncomputable abbrev jointChannel :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ → Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  choiChannel (tensorChoi choiR choiSbar)

/-- `channelR` maps density matrices to density matrices. -/
theorem channelR_isDensityMatrix {ρ : Matrix (Fin 4) (Fin 4) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (channelR ρ) :=
  choiChannel_isDensityMatrix choiR_posSemidef partialTraceRight_choiR hρ

/-- `channelSbar` maps density matrices to density matrices. -/
theorem channelSbar_isDensityMatrix {ρ : Matrix (Fin 4) (Fin 4) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (channelSbar ρ) :=
  choiChannel_isDensityMatrix choiSbar_posSemidef partialTraceRight_choiSbar hρ

/-- `jointChannel` maps density matrices to density matrices. -/
theorem jointChannel_isDensityMatrix
    {ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (jointChannel ρ) :=
  choiChannel_isDensityMatrix
    (tensorChoi_posSemidef choiR_posSemidef choiSbar_posSemidef)
    (partialTraceRight_tensorChoi partialTraceRight_choiR partialTraceRight_choiSbar) hρ

/-- Signed reversal on `Fin 4`: `U_A |a⟩ = (-1)^a |3 - a⟩`. -/
def symUA : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun a a' ↦ if a = a'.rev then ((-1 : ℂ) ^ (a' : ℕ)) else 0

/-- Signed reversal on `Fin 3`: `U_B |b⟩ = (-1)^b |2 - b⟩`. -/
def symUB : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun b b' ↦ if b = b'.rev then ((-1 : ℂ) ^ (b' : ℕ)) else 0

/-- Signed reversal on `Fin 4` over `ℤ[ω]`. -/
def symUAZ : Matrix (Fin 4) (Fin 4) ZOmega :=
  Matrix.of fun a a' ↦ if a = a'.rev then ((-1 : ZOmega) ^ (a' : ℕ)) else 0

/-- Signed reversal on `Fin 3` over `ℤ[ω]`. -/
def symUBZ : Matrix (Fin 3) (Fin 3) ZOmega :=
  Matrix.of fun b b' ↦ if b = b'.rev then ((-1 : ZOmega) ^ (b' : ℕ)) else 0

private theorem projSbar6Z_entry_decide :
    ∀ a a' : Fin 4, ∀ b b' : Fin 3,
      projSbar6Z (a, b) (a', b') =
        ((-1 : ZOmega) ^ (a.rev : ℕ)) * ((-1 : ZOmega) ^ (b.rev : ℕ)) *
          ((-1 : ZOmega) ^ (a'.rev : ℕ)) * ((-1 : ZOmega) ^ (b'.rev : ℕ)) *
          projR6Z (a.rev, b.rev) (a'.rev, b'.rev) := by
  decide

private theorem symUAZ_unitary_decide :
    symUAZ * symUAZᴴ = 1 ∧ symUAZᴴ * symUAZ = 1 := by
  decide

private theorem symUBZ_unitary_decide :
    symUBZ * symUBZᴴ = 1 ∧ symUBZᴴ * symUBZ = 1 := by
  decide

private theorem symUA_eq_map : symUA = ZOmega.toComplexHom.mapMatrix symUAZ := by
  ext a a'
  by_cases h : a = a'.rev
  · simp [symUA, symUAZ, RingHom.mapMatrix_apply, h]
  · simp [symUA, symUAZ, RingHom.mapMatrix_apply, h]

private theorem symUB_eq_map : symUB = ZOmega.toComplexHom.mapMatrix symUBZ := by
  ext b b'
  by_cases h : b = b'.rev
  · simp [symUB, symUBZ, RingHom.mapMatrix_apply, h]
  · simp [symUB, symUBZ, RingHom.mapMatrix_apply, h]

/-- Entrywise formula for conjugation by the signed reversal `symUA ⊗ₖ symUB`. -/
private theorem conj_symU_apply (M : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ)
    (a a' : Fin 4) (b b' : Fin 3) :
    ((symUA ⊗ₖ symUB) * M * (symUA ⊗ₖ symUB)ᴴ) (a, b) (a', b') =
      ((-1 : ℂ) ^ (a.rev : ℕ)) * ((-1 : ℂ) ^ (b.rev : ℕ)) *
        ((-1 : ℂ) ^ (a'.rev : ℕ)) * ((-1 : ℂ) ^ (b'.rev : ℕ)) *
        M (a.rev, b.rev) (a'.rev, b'.rev) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, symUA, symUB, Matrix.of_apply]
  rw [Finset.sum_eq_single a'.rev]
  · rw [Finset.sum_eq_single b'.rev]
    · simp only [Fin.rev_rev, ↓reduceIte, star_mul', star_pow, star_neg, star_one]
      rw [Finset.sum_eq_single a.rev]
      · rw [Finset.sum_eq_single b.rev]
        · simp only [Fin.rev_rev, ↓reduceIte]; ring
        · intro v _ hv
          have hne : b ≠ v.rev := fun h ↦ hv (by rw [h, Fin.rev_rev])
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro u _ hu
        have hne : a ≠ u.rev := fun h ↦ hu (by rw [h, Fin.rev_rev])
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro y _ hy
      have hne : b' ≠ y.rev := fun h ↦ hy (by rw [h, Fin.rev_rev])
      simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro x _ hx
    have hne : a' ≠ x.rev := fun h ↦ hx (by rw [h, Fin.rev_rev])
    simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- `(symUA ⊗ₖ symUB)` is unitary (`U Uᴴ = 1`). -/
theorem symU_mul_conjTranspose :
    (symUA ⊗ₖ symUB) * (symUA ⊗ₖ symUB)ᴴ = 1 := by
  have hA : symUA * symUAᴴ = 1 := by
    rw [symUA_eq_map, ZOmega.mapMatrix_conjTranspose, ← map_mul,
      symUAZ_unitary_decide.1, map_one]
  have hB : symUB * symUBᴴ = 1 := by
    rw [symUB_eq_map, ZOmega.mapMatrix_conjTranspose, ← map_mul,
      symUBZ_unitary_decide.1, map_one]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

/-- Exact local real-orthogonal equivalence `P_{S̄} = (U_A ⊗ U_B) P_R (U_A ⊗ U_B)ᴴ`. -/
theorem projSbar_eq_conj_projR :
    projSbar = (symUA ⊗ₖ symUB) * projR * (symUA ⊗ₖ symUB)ᴴ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [conj_symU_apply, projSbar_eq_inv_six_smul_projSbar6Z, projR_eq_inv_six_smul_projR6Z]
  simp only [Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [projSbar6Z_entry_decide a a' b b']
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

/-- Exact local real-orthogonal equivalence `J_{S̄} = (U_A ⊗ U_B) J_R (U_A ⊗ U_B)ᴴ`. -/
theorem choiSbar_eq_conj_choiR :
    choiSbar = (symUA ⊗ₖ symUB) * choiR * (symUA ⊗ₖ symUB)ᴴ := by
  have hdiag : invSqrtMarginalSbar * symUA = symUA * invSqrtMarginalR := by
    ext a a'
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [invSqrtMarginalSbar, invSqrtMarginalR, Matrix.diagonal_apply, symUA,
      Matrix.of_apply]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single a']
    · simp only [↓reduceIte]
      split_ifs with h
      · subst h
        have hw : wSbar a'.rev = wR a' := by fin_cases a' <;> norm_num [wSbar, wR]
        rw [hw, mul_comm]
      · simp
    · intro k _ hk; split_ifs <;> simp_all
    · intro hm; exact (hm (Finset.mem_univ a')).elim
    · intro k _ hk; split_ifs <;> simp_all
    · intro hm; exact (hm (Finset.mem_univ a)).elim
  have hdiagH : symUAᴴ * invSqrtMarginalSbar = invSqrtMarginalR * symUAᴴ := by
    have h := congrArg Matrix.conjTranspose hdiag
    simpa only [Matrix.conjTranspose_mul, invSqrtMarginalR_isHermitian.eq,
      invSqrtMarginalSbar_isHermitian.eq] using h
  have hcommL :
      (invSqrtMarginalSbar ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) * (symUA ⊗ₖ symUB) =
        (symUA ⊗ₖ symUB) * (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hdiag, one_mul, mul_one]
  have hcommR :
      (symUA ⊗ₖ symUB)ᴴ * (invSqrtMarginalSbar ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
        (invSqrtMarginalR ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) * (symUA ⊗ₖ symUB)ᴴ := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hdiagH, mul_one, one_mul]
  calc
    choiSbar
      = (invSqrtMarginalSbar ⊗ₖ 1) * ((symUA ⊗ₖ symUB) * projR * (symUA ⊗ₖ symUB)ᴴ) *
          (invSqrtMarginalSbar ⊗ₖ 1) := by rw [choiSbar, projSbar_eq_conj_projR]
    _ = ((invSqrtMarginalSbar ⊗ₖ 1) * (symUA ⊗ₖ symUB)) * projR *
          ((symUA ⊗ₖ symUB)ᴴ * (invSqrtMarginalSbar ⊗ₖ 1)) := by
          simp only [Matrix.mul_assoc]
    _ = ((symUA ⊗ₖ symUB) * (invSqrtMarginalR ⊗ₖ 1)) * projR *
          ((invSqrtMarginalR ⊗ₖ 1) * (symUA ⊗ₖ symUB)ᴴ) := by rw [hcommL, hcommR]
    _ = (symUA ⊗ₖ symUB) * choiR * (symUA ⊗ₖ symUB)ᴴ := by
          simp only [choiR, Matrix.mul_assoc]

/-- Conjugation by `symUA ⊗ₖ symUB` commutes with `partialTransposeRight` because `symUB` has
real entries (`symUB = conj(symUB)`). -/
theorem partialTransposeRight_conj_symU (Q : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℂ) :
    partialTransposeRight ((symUA ⊗ₖ symUB) * Q * (symUA ⊗ₖ symUB)ᴴ) =
      (symUA ⊗ₖ symUB) * partialTransposeRight Q * (symUA ⊗ₖ symUB)ᴴ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [partialTransposeRight_apply, conj_symU_apply, conj_symU_apply, partialTransposeRight_apply]
  ring

end SubspacesAndChannels

end Papers.arxiv_2608_17376
