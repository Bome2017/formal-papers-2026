module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo A. Pachon, Andres D. Gomez, "Path
   integral formulation of finite-dimensional quantum mechanics in discrete phase space",
   arXiv:2604.20776 (v1), https://arxiv.org/abs/2604.20776. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.FieldTheory.Finite.Basic

import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Discrete Phase Space, Generalized Displacement Operators, and Discrete Wigner Function

Algebraic phase-space formalism for a finite-dimensional quantum system of odd dimension $d$
(in particular any odd prime $d$), constructed on the canonical carriers `ZMod d`,
`Matrix (ZMod d) (ZMod d) ℂ`, `Matrix.IsDensityMatrix`, `WeylHeisenberg.rootOfUnity`,
`Matrix.quditShift`, `Matrix.quditPhase`, and `Matrix.weylHeisenberg`.

## Main declarations

- `Papers.arxiv_2604_20776.dftMatrix`: discrete Fourier transform matrix $\mathscr{F}$ on
  `ZMod d`, with unitarity (`dftMatrix_mem_unitaryGroup`) and fourth-power identity
  (`dftMatrix_pow_four`).
- `Papers.arxiv_2604_20776.positionOp`, `Papers.arxiv_2604_20776.momentumOp`: conjugate
  position-like and momentum-like operators $\hat{x}$ and
  $\hat{p} = \mathscr{F}\hat{x}\mathscr{F}^\dagger$.
- `Papers.arxiv_2604_20776.clockOp`, `Papers.arxiv_2604_20776.shiftOp`: Schwinger clock and
  shift operators $\hat{Z} = \exp(2\pi i \hat{x}/d)$ and $\hat{X} = \exp(-2\pi i \hat{p}/d)$
  satisfying the Weyl commutation relation $\hat{Z}\hat{X} = \omega\hat{X}\hat{Z}$
  (`clockOp_mul_shiftOp`).
- `Papers.arxiv_2604_20776.dispOp`: generalized displacement operators
  $\hat{D}(k,j) = \omega^{-kj/2}\hat{Z}^k\hat{X}^j$, with adjoint symmetry
  (`dispOp_conjTranspose`), Hilbert–Schmidt orthogonality (`trace_dispOp_conjTranspose_mul`), and
  symplectic multiplication rule (`dispOp_mul`).
- `Papers.arxiv_2604_20776.weylSymbol`, `Papers.arxiv_2604_20776.phaseSpaceFn`,
  `Papers.arxiv_2604_20776.phasePointOp`, `Papers.arxiv_2604_20776.wignerFn`: discrete Weyl
  transform, inversion formula (`weylInversion`), direct phase-space representation, Hermitian
  phase-point operators $\hat{A}(m,n)$, and discrete Wigner function $\rho_{\mathtt{W}}(m,n)$ with
  unit normalization (`sum_wignerFn_eq_one`) and position/momentum marginals, supported by
  odd-modulus modular-inverse lemmas (`two_mul_two_inv_zmod`, `two_inv_mul_two_zmod`).

## Source correspondence

Corresponds to Section 3 of `fdHspd.tex`
(`arXiv:2604.20776v1`):
- `\label{eq:DFT}`: `dftMatrix`, `dftMatrix_conjTranspose_mul_self`, `dftMatrix_pow_four`.
- `\label{eq:xpops}`: `positionKet`, `momentumKet`, `positionOp`, `momentumOp`,
  `momentumOp_eq_dft_conj`.
- `\label{eq:ZX}`, `\label{eq:ZXcommutation}`: `clockOp`, `shiftOp`, `clockOp_eq_exp_positionOp`,
  `shiftOp_eq_exp_momentumOp`, `clockOp_mul_shiftOp`.
- `\label{eq:displacement}`, `\label{eq:Dmult}`: `dispOp`,
  `dispOp_eq_smul_weylHeisenberg`, `dispOp_conjTranspose`, `trace_dispOp_conjTranspose_mul`,
  `dispOp_mul`.
- `\label{eq:discreteWeyl}`, `\label{eq:phasespacefunction}`:
  `weylSymbol`, `weylInversion`, `phaseSpaceFn`, `weylSymbol_eq_sum_phaseSpaceFn`.
- `\label{eq:DWF}`: `phasePointOp`, `wignerFnComplex`, `wignerFn`, `sum_wignerFn_eq_one`,
  `sum_wignerFnComplex_snd`, `sum_wignerFnComplex_fst`,
  `densityMatrix_eq_sum_wignerFn_smul_phasePointOp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_20776

open Complex Matrix WeylHeisenberg

/-! ### 1. Odd-modulus modular arithmetic and finite-sum helpers -/

section OddZMod

/-- In `ZMod d` for odd `d`, `2` is a unit. -/
theorem isUnit_two_zmod {d : ℕ} (hd : Odd d) : IsUnit (2 : ZMod d) :=
  (ZMod.isUnit_iff_coprime 2 d).mpr hd.coprime_two_left

/-- In `ZMod d` for odd `d`, `2 * 2⁻¹ = 1`. -/
theorem two_mul_two_inv_zmod {d : ℕ} (hd : Odd d) :
    (2 : ZMod d) * (2 : ZMod d)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit 2 (isUnit_two_zmod hd)

/-- In `ZMod d` for odd `d`, `2⁻¹ * 2 = 1`. -/
theorem two_inv_mul_two_zmod {d : ℕ} (hd : Odd d) :
    (2 : ZMod d)⁻¹ * (2 : ZMod d) = 1 := by
  rw [mul_comm, two_mul_two_inv_zmod hd]

/-- Character orthogonality sum `∑ x : ZMod d, rootOfUnity (a * x) = if a = 0 then d else 0`
for any nonzero modulus `d`. -/
theorem sum_rootOfUnity_mul {d : ℕ} [NeZero d] (a : ZMod d) :
    ∑ x : ZMod d, rootOfUnity (a * x) = if a = 0 then (d : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [ZMod.card]
  · simp only [ha, ite_false]
    have hshift : rootOfUnity a * ∑ x : ZMod d, rootOfUnity (a * x) =
        ∑ x : ZMod d, rootOfUnity (a * x) := by
      calc rootOfUnity a * ∑ x : ZMod d, rootOfUnity (a * x)
          = ∑ x : ZMod d, rootOfUnity (a * (x + 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← rootOfUnity_add]
            congr 1
            ring
        _ = ∑ y : ZMod d, rootOfUnity (a * y) :=
            Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
    have hsub : (rootOfUnity a - 1) * ∑ x : ZMod d, rootOfUnity (a * x) = 0 := by
      linear_combination hshift
    have hne : rootOfUnity a - 1 ≠ 0 :=
      sub_ne_zero.mpr (mt (rootOfUnity_eq_one_iff a).mp ha)
    exact (mul_eq_zero.mp hsub).resolve_left hne

/-- Variant of `sum_rootOfUnity_mul` with factor order `x * a`. -/
theorem sum_rootOfUnity_mul_right {d : ℕ} [NeZero d] (a : ZMod d) :
    ∑ x : ZMod d, rootOfUnity (x * a) = if a = 0 then (d : ℂ) else 0 := by
  simpa only [mul_comm] using sum_rootOfUnity_mul a

private lemma inv_sqrt_natCast_mul_self (d : ℕ) :
    ((Real.sqrt d : ℂ)⁻¹) * ((Real.sqrt d : ℂ)⁻¹) = ((d : ℂ)⁻¹) := by
  have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsq : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hd_nonneg
  rw [← mul_inv, hsq]

private lemma star_inv_sqrt_natCast (d : ℕ) :
    star ((Real.sqrt d : ℂ)⁻¹) = ((Real.sqrt d : ℂ)⁻¹) := by
  rw [RCLike.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal]

private lemma star_inv_natCast (d : ℕ) :
    star ((d : ℂ)⁻¹) = ((d : ℂ)⁻¹) := by
  rw [RCLike.star_def, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.conj_ofReal]

private lemma sum_pair_comm {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ e : δ, f a b c e =
      ∑ c : γ, ∑ e : δ, ∑ a : α, ∑ b : β, f a b c e := by
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

end OddZMod

/-! ### 2. Discrete Fourier transform and conjugate position/momentum operators -/

section DiscreteFourier

variable (d : ℕ)

/-- Standard computational (position) basis ket `|x, n⟩` on `ZMod d`. -/
def positionKet (n : ZMod d) : ZMod d → ℂ :=
  Pi.single n 1

/-- Definitional expansion of `positionKet`. -/
theorem positionKet_def (n : ZMod d) : positionKet d n = Pi.single n 1 := rfl

/-- Entrywise evaluation of `positionKet`. -/
@[simp, grind =]
theorem positionKet_apply (n m : ZMod d) :
    positionKet d n m = if m = n then 1 else 0 := by
  simp [positionKet_def, Pi.single_apply]

/-- Discrete Fourier transform unitary matrix `ℱ` on `ZMod d` with `(m, n)` entry
`d^{-1/2} ω^{m n}`. -/
def dftMatrix : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun m n : ZMod d ↦ (Real.sqrt d : ℂ)⁻¹ * rootOfUnity (m * n)

/-- Definitional expansion of `dftMatrix`. -/
theorem dftMatrix_def :
    dftMatrix d = Matrix.of fun m n : ZMod d ↦ (Real.sqrt d : ℂ)⁻¹ * rootOfUnity (m * n) := rfl

/-- Entrywise evaluation of `dftMatrix`. -/
@[simp, grind =]
theorem dftMatrix_apply (m n : ZMod d) :
    dftMatrix d m n = (Real.sqrt d : ℂ)⁻¹ * rootOfUnity (m * n) := rfl

/-- Momentum basis ket `|p, n⟩ = ℱ |x, n⟩` on `ZMod d`. -/
def momentumKet (n : ZMod d) [NeZero d] : ZMod d → ℂ :=
  dftMatrix d *ᵥ positionKet d n

/-- Entrywise evaluation of `momentumKet`. -/
@[simp, grind =]
theorem momentumKet_apply [NeZero d] (n m : ZMod d) :
    momentumKet d n m = (Real.sqrt d : ℂ)⁻¹ * rootOfUnity (m * n) := by
  change ∑ k : ZMod d, dftMatrix d m k * positionKet d n k = _
  rw [Finset.sum_eq_single n]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ n)).elim

/-- Position-like operator `x̂ = ∑ n, n |x, n⟩⟨x, n|` on `ZMod d`. -/
def positionOp : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.diagonal fun n : ZMod d ↦ (n.val : ℂ)

/-- Entrywise evaluation of `positionOp`. -/
@[simp, grind =]
theorem positionOp_apply (m n : ZMod d) :
    positionOp d m n = if m = n then (n.val : ℂ) else 0 := by
  by_cases h : m = n
  · subst h; simp [positionOp]
  · simp [positionOp, h]

/-- Momentum-like operator `p̂ = ℱ x̂ ℱ†` on `ZMod d`. -/
def momentumOp [NeZero d] : Matrix (ZMod d) (ZMod d) ℂ :=
  dftMatrix d * positionOp d * (dftMatrix d)ᴴ

/-- Definitional expansion of `momentumOp`. -/
theorem momentumOp_eq_dft_conj [NeZero d] :
    momentumOp d = dftMatrix d * positionOp d * (dftMatrix d)ᴴ := rfl

/-- Action of `dftMatrix d` on a vector `v : ZMod d → ℂ`. -/
theorem dftMatrix_mulVec_apply [NeZero d] (v : ZMod d → ℂ) (m : ZMod d) :
    (dftMatrix d *ᵥ v) m = (Real.sqrt d : ℂ)⁻¹ * ∑ n : ZMod d, rootOfUnity (m * n) * v n := by
  change ∑ n : ZMod d, dftMatrix d m n * v n = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [dftMatrix_apply, mul_assoc]

/-- Left unitarity `ℱ† ℱ = 1` of the discrete Fourier transform matrix for nonzero `d`. -/
@[simp]
theorem dftMatrix_conjTranspose_mul_self [NeZero d] :
    (dftMatrix d)ᴴ * dftMatrix d = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : ZMod d, (dftMatrix d)ᴴ i k * dftMatrix d k j =
      ((d : ℂ)⁻¹) * rootOfUnity ((j - i) * k) := fun k ↦ by
    rw [Matrix.conjTranspose_apply, dftMatrix_apply, dftMatrix_apply, star_mul',
      star_inv_sqrt_natCast, rootOfUnity_star]
    calc (Real.sqrt d : ℂ)⁻¹ * rootOfUnity (-(k * i)) *
          ((Real.sqrt d : ℂ)⁻¹ * rootOfUnity (k * j))
        = ((Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹) *
            (rootOfUnity (-(k * i)) * rootOfUnity (k * j)) := by ring
      _ = ((d : ℂ)⁻¹) * rootOfUnity ((j - i) * k) := by
          rw [inv_sqrt_natCast_mul_self, ← rootOfUnity_add]
          congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_rootOfUnity_mul]
  by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ hd]
  · have hji : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
    simp [hij, hji]

/-- Right unitarity `ℱ ℱ† = 1` of the discrete Fourier transform matrix for nonzero `d`. -/
@[simp]
theorem dftMatrix_mul_conjTranspose_self [NeZero d] :
    dftMatrix d * (dftMatrix d)ᴴ = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : ZMod d, dftMatrix d i k * (dftMatrix d)ᴴ k j =
      ((d : ℂ)⁻¹) * rootOfUnity ((i - j) * k) := fun k ↦ by
    rw [Matrix.conjTranspose_apply, dftMatrix_apply, dftMatrix_apply, star_mul',
      star_inv_sqrt_natCast, rootOfUnity_star]
    calc (Real.sqrt d : ℂ)⁻¹ * rootOfUnity (i * k) *
          ((Real.sqrt d : ℂ)⁻¹ * rootOfUnity (-(j * k)))
        = ((Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹) *
            (rootOfUnity (i * k) * rootOfUnity (-(j * k))) := by ring
      _ = ((d : ℂ)⁻¹) * rootOfUnity ((i - j) * k) := by
          rw [inv_sqrt_natCast_mul_self, ← rootOfUnity_add]
          congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_rootOfUnity_mul]
  by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ hd]
  · have hij' : i - j ≠ 0 := sub_ne_zero.mpr hij
    simp [hij, hij']

/-- `dftMatrix d` belongs to the unitary group on `ZMod d` for nonzero `d`. -/
theorem dftMatrix_mem_unitaryGroup [NeZero d] :
    dftMatrix d ∈ Matrix.unitaryGroup (ZMod d) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (dftMatrix_mul_conjTranspose_self d)

/-- Squaring `dftMatrix d` yields the parity permutation `(ℱ²)_{m, n} = δ_{m, -n}`. -/
theorem dftMatrix_pow_two [NeZero d] (m n : ZMod d) :
    (dftMatrix d ^ 2) m n = if m = -n then 1 else 0 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [sq, Matrix.mul_apply]
  have hterm : ∀ k : ZMod d, dftMatrix d m k * dftMatrix d k n =
      ((d : ℂ)⁻¹) * rootOfUnity ((m + n) * k) := fun k ↦ by
    rw [dftMatrix_apply, dftMatrix_apply]
    calc (Real.sqrt d : ℂ)⁻¹ * rootOfUnity (m * k) *
          ((Real.sqrt d : ℂ)⁻¹ * rootOfUnity (k * n))
        = ((Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹) *
            (rootOfUnity (m * k) * rootOfUnity (k * n)) := by ring
      _ = ((d : ℂ)⁻¹) * rootOfUnity ((m + n) * k) := by
          rw [inv_sqrt_natCast_mul_self, ← rootOfUnity_add]
          congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_rootOfUnity_mul]
  have hiff : m + n = 0 ↔ m = -n := add_eq_zero_iff_eq_neg
  by_cases h : m = -n
  · simp [h, inv_mul_cancel₀ hd]
  · simp [h, mt hiff.mp h]

/-- Fourth-power identity `ℱ⁴ = 1` for the discrete Fourier transform on `ZMod d`. -/
@[simp]
theorem dftMatrix_pow_four [NeZero d] :
    dftMatrix d ^ 4 = 1 := by
  ext m n
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (-n)]
  · simp [dftMatrix_pow_two]
  · intro k _ hk
    simp [dftMatrix_pow_two, hk]
  · intro h; exact (h (Finset.mem_univ (-n))).elim

/-- Expansion of `momentumOp` in the momentum eigenbasis `∑ n, n |p, n⟩⟨p, n|`. -/
theorem momentumOp_apply [NeZero d] (m₁ m₂ : ZMod d) :
    momentumOp d m₁ m₂ =
      ∑ n : ZMod d, (n.val : ℂ) * momentumKet d n m₁ * star (momentumKet d n m₂) := by
  rw [momentumOp, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single n]
  · rw [positionOp_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Matrix.conjTranspose_apply,
      momentumKet_apply, momentumKet_apply, dftMatrix_apply, dftMatrix_apply]
    ring
  · intro k _ hk; simp [positionOp_apply, hk]
  · intro h; exact (h (Finset.mem_univ n)).elim

end DiscreteFourier

/-! ### 3. Schwinger clock and shift operators and Weyl commutation relation -/

section ClockAndShift

variable (d : ℕ)

/-- Schwinger clock operator `Ẑ` on `ZMod d` (`Matrix.quditPhase d`). -/
def clockOp : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.quditPhase d

/-- Schwinger shift operator `X̂` on `ZMod d` (`Matrix.quditShift d`). -/
def shiftOp : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.quditShift d

/-- Definitional expansion of `clockOp`. -/
theorem clockOp_def : clockOp d = Matrix.quditPhase d := rfl

/-- Definitional expansion of `shiftOp`. -/
theorem shiftOp_def : shiftOp d = Matrix.quditShift d := rfl

/-- Entrywise evaluation of `clockOp`. -/
@[simp, grind =]
theorem clockOp_apply (m n : ZMod d) :
    clockOp d m n = if m = n then rootOfUnity n else 0 :=
  Matrix.quditPhase_apply d m n

/-- Entrywise evaluation of `shiftOp`. -/
@[simp, grind =]
theorem shiftOp_apply (m n : ZMod d) :
    shiftOp d m n = if m = n + 1 then 1 else 0 :=
  Matrix.quditShift_apply d m n

/-- Action of `clockOp` on the position basis `Ẑ |x, n⟩ = ω^n |x, n⟩`. -/
theorem clockOp_mulVec_positionKet [NeZero d] (n : ZMod d) :
    clockOp d *ᵥ positionKet d n = rootOfUnity n • positionKet d n := by
  ext m
  change ∑ k : ZMod d, clockOp d m k * positionKet d n k = _
  rw [Finset.sum_eq_single n]
  · simp [clockOp_apply]
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ n)).elim

/-- Action of `shiftOp` on the position basis `X̂ |x, n⟩ = |x, n + 1⟩`. -/
theorem shiftOp_mulVec_positionKet [NeZero d] (n : ZMod d) :
    shiftOp d *ᵥ positionKet d n = positionKet d (n + 1) := by
  ext m
  change ∑ k : ZMod d, shiftOp d m k * positionKet d n k = _
  rw [Finset.sum_eq_single n]
  · simp [shiftOp_apply]
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ n)).elim

/-- Exponential representation `Ẑ = exp((2π i / d) x̂)` for nonzero `d`. -/
theorem clockOp_eq_exp_positionOp [NeZero d] :
    clockOp d = NormedSpace.exp (((2 * Real.pi * Complex.I) / (d : ℂ)) • positionOp d) := by
  ext m n
  have hpow : ∀ k : ℕ, ((((2 * Real.pi * Complex.I) / (d : ℂ)) • positionOp d) ^ k) m n =
      if m = n then (((2 * Real.pi * Complex.I * (n.val : ℂ)) / (d : ℂ)) ^ k) else 0 := by
    intro k
    induction k with
    | zero => simp [Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single n]
      · rw [ih, Matrix.smul_apply, positionOp_apply, smul_eq_mul]
        by_cases hmn : m = n
        · subst hmn; simp only [ite_true, pow_succ]; ring
        · simp [hmn]
      · intro r _ hr; simp [hr]
      · intro h; exact (h (Finset.mem_univ n)).elim
  have hseries := Matrix.exp_series_hasSum_exp_apply
    (((2 * Real.pi * Complex.I) / (d : ℂ)) • positionOp d) m n
  by_cases hmn : m = n
  · subst hmn
    have hseries' : HasSum
        (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ •
          ((2 * Real.pi * Complex.I * (m.val : ℂ)) / (d : ℂ)) ^ k)
        (NormedSpace.exp (((2 * Real.pi * Complex.I) / (d : ℂ)) • positionOp d) m m) := by
      convert hseries using 2 with k
      rw [hpow k, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      simp only [smul_eq_mul, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
    rw [clockOp_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), rootOfUnity_def,
      Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    exact hseries'.tsum_eq
  · have hseries' : HasSum (fun _ : ℕ ↦ (0 : ℂ))
        (NormedSpace.exp (((2 * Real.pi * Complex.I) / (d : ℂ)) • positionOp d) m n) := by
      convert hseries using 2 with k
      rw [hpow k, ite_eq_right_iff.mpr (fun h ↦ (hmn h).elim), smul_zero]
    rw [clockOp_apply, ite_eq_right_iff.mpr (fun h ↦ (hmn h).elim)]
    have hts := hseries'.tsum_eq
    rw [tsum_zero] at hts
    exact hts

/-- Conjugation of `Ẑ` by the discrete Fourier transform yields `X̂`: `ℱ Ẑ† ℱ† = X̂`. -/
theorem dftMatrix_mul_clockOp_conjTranspose_mul_dftMatrix_conjTranspose [NeZero d] :
    dftMatrix d * (clockOp d)ᴴ * (dftMatrix d)ᴴ = shiftOp d := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  ext m n
  rw [Matrix.mul_apply]
  have hterm : ∀ k : ZMod d,
      (dftMatrix d * (clockOp d)ᴴ) m k * (dftMatrix d)ᴴ k n =
        ((d : ℂ)⁻¹) * rootOfUnity ((m - n - 1) * k) := fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [dftMatrix_apply, Matrix.conjTranspose_apply, clockOp_apply, Matrix.conjTranspose_apply,
        dftMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), rootOfUnity_star, star_mul',
        star_inv_sqrt_natCast, rootOfUnity_star]
      calc (Real.sqrt d : ℂ)⁻¹ * rootOfUnity (m * k) * rootOfUnity (-k) *
            ((Real.sqrt d : ℂ)⁻¹ * rootOfUnity (-(n * k)))
          = ((Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹) *
              (rootOfUnity (m * k) * rootOfUnity (-k) * rootOfUnity (-(n * k))) := by ring
        _ = ((d : ℂ)⁻¹) * rootOfUnity ((m - n - 1) * k) := by
            rw [inv_sqrt_natCast_mul_self, ← rootOfUnity_add, ← rootOfUnity_add]
            congr 2; ring
    · intro r _ hr; simp [Matrix.conjTranspose_apply, clockOp_apply, Ne.symm hr]
    · intro h; exact (h (Finset.mem_univ k)).elim
  simp_rw [hterm, ← Finset.mul_sum, sum_rootOfUnity_mul]
  have hiff : m - n - 1 = 0 ↔ m = n + 1 :=
    ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  by_cases h : m = n + 1
  · simp [shiftOp_apply, h, inv_mul_cancel₀ hd]
  · simp [shiftOp_apply, h, mt hiff.mp h]

/-- Exponential representation `X̂ = exp(-(2π i / d) p̂)` for nonzero `d`. -/
theorem shiftOp_eq_exp_momentumOp [NeZero d] :
    shiftOp d = NormedSpace.exp (((-2 * Real.pi * Complex.I) / (d : ℂ)) • momentumOp d) := by
  let X : Matrix (ZMod d) (ZMod d) ℂ :=
    ((-2 * Real.pi * Complex.I) / (d : ℂ)) • positionOp d
  have harg : ((-2 * Real.pi * Complex.I) / (d : ℂ)) • momentumOp d =
      dftMatrix d * X * (dftMatrix d)ᴴ := by
    rw [momentumOp]
    ext a b
    simp only [X, Matrix.smul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hpow_conj : ∀ k : ℕ,
      (dftMatrix d * X * (dftMatrix d)ᴴ) ^ k = dftMatrix d * X ^ k * (dftMatrix d)ᴴ := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.mul_one, dftMatrix_mul_conjTranspose_self]
    | succ k ih =>
      calc (dftMatrix d * X * (dftMatrix d)ᴴ) ^ (k + 1)
          = (dftMatrix d * X * (dftMatrix d)ᴴ) ^ k * (dftMatrix d * X * (dftMatrix d)ᴴ) :=
              pow_succ _ k
        _ = (dftMatrix d * X ^ k * (dftMatrix d)ᴴ) * (dftMatrix d * X * (dftMatrix d)ᴴ) := by
              rw [ih]
        _ = dftMatrix d * X ^ k * ((dftMatrix d)ᴴ * dftMatrix d) * X * (dftMatrix d)ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = dftMatrix d * (X ^ k * X) * (dftMatrix d)ᴴ := by
              rw [dftMatrix_conjTranspose_mul_self, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = dftMatrix d * X ^ (k + 1) * (dftMatrix d)ᴴ := by
              rw [← pow_succ]
  have hexp_conj : NormedSpace.exp (dftMatrix d * X * (dftMatrix d)ᴴ) =
      dftMatrix d * NormedSpace.exp X * (dftMatrix d)ᴴ := by
    ext m n
    have h1 := Matrix.exp_series_hasSum_exp_apply (dftMatrix d * X * (dftMatrix d)ᴴ) m n
    have h2 : HasSum
        (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • (dftMatrix d * X ^ k * (dftMatrix d)ᴴ) m n)
        ((dftMatrix d * NormedSpace.exp X * (dftMatrix d)ᴴ) m n) := by
      have hsum_terms : ∀ r s : ZMod d,
          HasSum (fun k : ℕ ↦
              (k.factorial : ℂ)⁻¹ • (dftMatrix d m r * (X ^ k) r s * (dftMatrix d)ᴴ s n))
            (dftMatrix d m r * NormedSpace.exp X r s * (dftMatrix d)ᴴ s n) := fun r s ↦ by
        have hs := HasSum.mul_left (dftMatrix d m r * (dftMatrix d)ᴴ s n)
          (Matrix.exp_series_hasSum_exp_apply X r s)
        have hfn : (fun k : ℕ ↦ (dftMatrix d m r * (dftMatrix d)ᴴ s n) *
              ((k.factorial : ℚ)⁻¹ • (X ^ k) r s)) =
            (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ •
              (dftMatrix d m r * (X ^ k) r s * (dftMatrix d)ᴴ s n)) := by
          ext k; simp only [smul_eq_mul, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]; ring
        have hlim : (dftMatrix d m r * (dftMatrix d)ᴴ s n) * NormedSpace.exp X r s =
            dftMatrix d m r * NormedSpace.exp X r s * (dftMatrix d)ᴴ s n := by ring
        rwa [hfn, hlim] at hs
      have hdouble : HasSum
          (fun k : ℕ ↦ ∑ r : ZMod d, ∑ s : ZMod d,
            (k.factorial : ℂ)⁻¹ • (dftMatrix d m r * (X ^ k) r s * (dftMatrix d)ᴴ s n))
          (∑ r : ZMod d, ∑ s : ZMod d,
            dftMatrix d m r * NormedSpace.exp X r s * (dftMatrix d)ᴴ s n) :=
        hasSum_sum fun r (_ : r ∈ Finset.univ) ↦
          hasSum_sum fun s (_ : s ∈ Finset.univ) ↦ hsum_terms r s
      have hfn2 : (fun k : ℕ ↦ ∑ r : ZMod d, ∑ s : ZMod d,
              (k.factorial : ℂ)⁻¹ • (dftMatrix d m r * (X ^ k) r s * (dftMatrix d)ᴴ s n)) =
            (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • (dftMatrix d * X ^ k * (dftMatrix d)ᴴ) m n) := by
        ext k
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, smul_eq_mul]
        rw [Finset.sum_comm]
      have hlim2 : (∑ r : ZMod d, ∑ s : ZMod d,
              dftMatrix d m r * NormedSpace.exp X r s * (dftMatrix d)ᴴ s n) =
            (dftMatrix d * NormedSpace.exp X * (dftMatrix d)ᴴ) m n := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rwa [hfn2, hlim2] at hdouble
    have h1' : HasSum
        (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • (dftMatrix d * X ^ k * (dftMatrix d)ᴴ) m n)
        (NormedSpace.exp (dftMatrix d * X * (dftMatrix d)ᴴ) m n) := by
      have hfn1 : (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • ((dftMatrix d * X * (dftMatrix d)ᴴ) ^ k) m n) =
          (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • (dftMatrix d * X ^ k * (dftMatrix d)ᴴ) m n) := by
        ext k
        rw [hpow_conj k]
        simp only [smul_eq_mul, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
      rwa [hfn1] at h1
    exact h1'.unique h2
  have hexp_neg : NormedSpace.exp X = (clockOp d)ᴴ := by
    have hX_conj : (((2 * Real.pi * Complex.I) / (d : ℂ)) • positionOp d)ᴴ = X := by
      ext r s
      by_cases hrs : s = r
      · subst hrs
        simp only [X, Matrix.conjTranspose_apply, Matrix.smul_apply, positionOp_apply,
          ite_true, smul_eq_mul, star_mul', star_div₀, star_ofNat, star_natCast, Complex.star_def,
          Complex.conj_ofReal, Complex.conj_I]
        ring
      · have hsr : r ≠ s := Ne.symm hrs
        simp only [X, Matrix.conjTranspose_apply, Matrix.smul_apply, positionOp_apply,
          hrs, hsr, ite_false, smul_eq_mul, mul_zero, star_zero]
    rw [← hX_conj, Matrix.exp_conjTranspose, ← clockOp_eq_exp_positionOp]
  rw [harg, hexp_conj, hexp_neg]
  exact (dftMatrix_mul_clockOp_conjTranspose_mul_dftMatrix_conjTranspose d).symm

/-- Weyl commutation relation `Ẑ X̂ = ω X̂ Ẑ` on `ZMod d` for nonzero `d`. -/
theorem clockOp_mul_shiftOp [NeZero d] :
    clockOp d * shiftOp d = rootOfUnity (1 : ZMod d) • (shiftOp d * clockOp d) := by
  have h := Matrix.weylHeisenberg_mul_comm (p := d) 0 1 1 0
  rw [Matrix.weylHeisenberg_zero_one, Matrix.weylHeisenberg_one_zero,
    show (1 : ZMod d) * 1 - 0 * 0 = (1 : ZMod d) by ring] at h
  exact h

end ClockAndShift

/-! ### 4. Generalized displacement operators -/

section DisplacementOperators

variable {d : ℕ}

/-- Generalized displacement operator `D̂(k, j) = ω^{-k j / 2} Ẑ^k X̂^j` on `ZMod d`. -/
def dispOp [NeZero d] (k j : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  rootOfUnity (-(k * j * (2 : ZMod d)⁻¹)) • (clockOp d ^ k.val * shiftOp d ^ j.val)

/-- Definitional expansion of `dispOp`. -/
theorem dispOp_def [NeZero d] (k j : ZMod d) :
    dispOp k j =
      rootOfUnity (-(k * j * (2 : ZMod d)⁻¹)) • (clockOp d ^ k.val * shiftOp d ^ j.val) := rfl

/-- Connection to `Matrix.weylHeisenberg`: for odd `d` (`[NeZero d]`),
`D̂(k, j) = ω^{k j / 2} W_{j, k}`. -/
theorem dispOp_eq_smul_weylHeisenberg [NeZero d] (hd : Odd d) (k j : ZMod d) :
    dispOp k j = rootOfUnity (k * j * (2 : ZMod d)⁻¹) • Matrix.weylHeisenberg j k := by
  have hcomm : clockOp d ^ k.val * shiftOp d ^ j.val =
      rootOfUnity (k * j) • Matrix.weylHeisenberg j k := by
    have h := Matrix.weylHeisenberg_mul_comm (p := d) 0 k j 0
    have h0k : Matrix.weylHeisenberg (p := d) 0 k = clockOp d ^ k.val := by
      rw [Matrix.weylHeisenberg_def, ZMod.val_zero, pow_zero, one_mul, clockOp_def]
    have hj0 : Matrix.weylHeisenberg (p := d) j 0 = shiftOp d ^ j.val := by
      rw [Matrix.weylHeisenberg_def, ZMod.val_zero, pow_zero, mul_one, shiftOp_def]
    rw [h0k, hj0, show j * k - 0 * 0 = k * j by ring] at h
    rw [Matrix.weylHeisenberg_def, shiftOp_def, clockOp_def]
    exact h
  rw [dispOp_def, hcomm, smul_smul, ← rootOfUnity_add]
  congr 2
  set inv2 : ZMod d := (2 : ZMod d)⁻¹
  have h2 : (2 : ZMod d) * inv2 = 1 := two_mul_two_inv_zmod hd
  calc -(k * j * inv2) + k * j
      = -(k * j * inv2) + k * j * ((2 : ZMod d) * inv2) := by rw [h2, mul_one]
    _ = k * j * inv2 := by ring

/-- Entrywise evaluation of `dispOp` for odd `d`. -/
@[simp, grind =]
theorem dispOp_apply [NeZero d] (hd : Odd d) (k j m n : ZMod d) :
    dispOp k j m n =
      if m = n + j then rootOfUnity (k * n + k * j * (2 : ZMod d)⁻¹) else 0 := by
  rw [dispOp_eq_smul_weylHeisenberg hd, Matrix.smul_apply, Matrix.weylHeisenberg_apply,
    smul_eq_mul]
  split_ifs with h
  · rw [← rootOfUnity_add]
    congr 1; ring
  · simp

/-- At `(0, 0)`, `dispOp 0 0 = 1`. -/
@[simp, grind =]
theorem dispOp_zero_zero [NeZero d] (hd : Odd d) :
    dispOp (0 : ZMod d) 0 = 1 := by
  simp [dispOp_eq_smul_weylHeisenberg hd]

/-- Adjoint identity `D̂(k, j)† = D̂(-k, -j)` for odd `d`. -/
theorem dispOp_conjTranspose [NeZero d] (hd : Odd d) (k j : ZMod d) :
    (dispOp k j)ᴴ = dispOp (-k) (-j) := by
  rw [dispOp_eq_smul_weylHeisenberg hd, dispOp_eq_smul_weylHeisenberg hd, Matrix.conjTranspose_smul,
    Matrix.weylHeisenberg_conjTranspose, smul_smul, rootOfUnity_star, ← rootOfUnity_add]
  congr 2
  set inv2 : ZMod d := (2 : ZMod d)⁻¹
  have h2 : (2 : ZMod d) * inv2 = 1 := two_mul_two_inv_zmod hd
  calc -(k * j * inv2) + j * k
      = -(k * j * inv2) + k * j * ((2 : ZMod d) * inv2) := by rw [h2, mul_one]; ring
    _ = -k * -j * inv2 := by ring

/-- Multiplication rule for displacement operators:
`D̂(k₁, j₁) D̂(k₂, j₂) = ω^{2⁻¹ (k₁ j₂ - k₂ j₁)} D̂(k₁ + k₂, j₁ + j₂)`. -/
theorem dispOp_mul [NeZero d] (hd : Odd d) (k₁ j₁ k₂ j₂ : ZMod d) :
    dispOp k₁ j₁ * dispOp k₂ j₂ =
      rootOfUnity ((2 : ZMod d)⁻¹ * (k₁ * j₂ - k₂ * j₁)) • dispOp (k₁ + k₂) (j₁ + j₂) := by
  rw [dispOp_eq_smul_weylHeisenberg hd k₁ j₁, dispOp_eq_smul_weylHeisenberg hd k₂ j₂,
    dispOp_eq_smul_weylHeisenberg hd (k₁ + k₂) (j₁ + j₂), smul_mul_smul_comm,
    Matrix.weylHeisenberg_mul, smul_smul, smul_smul, ← rootOfUnity_add, ← rootOfUnity_add,
    ← rootOfUnity_add]
  congr 2
  set inv2 : ZMod d := (2 : ZMod d)⁻¹
  have h2 : (2 : ZMod d) * inv2 = 1 := two_mul_two_inv_zmod hd
  calc k₁ * j₁ * inv2 + k₂ * j₂ * inv2 + j₂ * k₁
      = (k₁ * j₁ + k₂ * j₂) * inv2 + (j₂ * k₁) * ((2 : ZMod d) * inv2) := by rw [h2, mul_one]; ring
    _ = inv2 * (k₁ * j₂ - k₂ * j₁) + (k₁ + k₂) * (j₁ + j₂) * inv2 := by ring

/-- Left unitary cancellation `D̂(k, j)† D̂(k, j) = 1` for odd `d`. -/
@[simp]
theorem dispOp_conjTranspose_mul_self [NeZero d] (hd : Odd d) (k j : ZMod d) :
    (dispOp k j)ᴴ * dispOp k j = 1 := by
  rw [dispOp_conjTranspose hd, dispOp_mul hd]
  simp [dispOp_zero_zero hd]

/-- Right unitary cancellation `D̂(k, j) D̂(k, j)† = 1` for odd `d`. -/
@[simp]
theorem dispOp_mul_conjTranspose_self [NeZero d] (hd : Odd d) (k j : ZMod d) :
    dispOp k j * (dispOp k j)ᴴ = 1 := by
  rw [dispOp_conjTranspose hd, dispOp_mul hd]
  simp [dispOp_zero_zero hd]

/-- Every displacement operator `D̂(k, j)` is unitary for odd `d`. -/
theorem dispOp_mem_unitaryGroup [NeZero d] (hd : Odd d) (k j : ZMod d) :
    dispOp k j ∈ Matrix.unitaryGroup (ZMod d) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (dispOp_mul_conjTranspose_self hd k j)

/-- Trace of a single displacement operator `Tr[D̂(k, j)] = d δ_{k, 0} δ_{j, 0}`. -/
theorem trace_dispOp [NeZero d] (hd : Odd d) (k j : ZMod d) :
    (dispOp k j).trace = if k = 0 ∧ j = 0 then (d : ℂ) else 0 := by
  rw [dispOp_eq_smul_weylHeisenberg hd, Matrix.trace_smul, Matrix.trace_weylHeisenberg, smul_eq_mul]
  by_cases h : k = 0 ∧ j = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(j = 0 ∧ k = 0) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
    simp [h, h']

/-- Hilbert–Schmidt orthogonality `Tr[D̂(k, j)† D̂(k', j')] = d δ_{k, k'} δ_{j, j'}` for odd `d`. -/
theorem trace_dispOp_conjTranspose_mul [NeZero d] (hd : Odd d) (k j k' j' : ZMod d) :
    ((dispOp k j)ᴴ * dispOp k' j').trace = if k = k' ∧ j = j' then (d : ℂ) else 0 := by
  rw [dispOp_conjTranspose hd, dispOp_mul hd, Matrix.trace_smul, trace_dispOp hd, smul_eq_mul]
  have hiff : (-k + k' = 0 ∧ -j + j' = 0) ↔ (k = k' ∧ j = j') :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination -h1, by linear_combination -h2⟩,
     fun ⟨h1, h2⟩ ↦ ⟨by subst h1; simp, by subst h2; simp⟩⟩
  by_cases h : k = k' ∧ j = j'
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [mt hiff.mp h, h]

end DisplacementOperators

/-! ### 5. Discrete Weyl transform, phase-point operators, and discrete Wigner function -/

section DiscreteWeylAndWigner

variable {d : ℕ}

/-- Discrete Weyl symbol `Ã_W(k, j) = Tr[Â D̂(k, j)]` on reciprocal phase space
`ZMod d × ZMod d`. -/
def weylSymbol [NeZero d] (A : Matrix (ZMod d) (ZMod d) ℂ) (k j : ZMod d) : ℂ :=
  (A * dispOp k j).trace

/-- Definitional expansion of `weylSymbol`. -/
theorem weylSymbol_def [NeZero d] (A : Matrix (ZMod d) (ZMod d) ℂ) (k j : ZMod d) :
    weylSymbol A k j = (A * dispOp k j).trace := rfl

/-- Linearity of `weylSymbol` under addition. -/
@[simp]
theorem weylSymbol_add [NeZero d] (A B : Matrix (ZMod d) (ZMod d) ℂ) (k j : ZMod d) :
    weylSymbol (A + B) k j = weylSymbol A k j + weylSymbol B k j := by
  rw [weylSymbol_def, add_mul, Matrix.trace_add]; rfl

/-- Linearity of `weylSymbol` under scalar multiplication. -/
@[simp]
theorem weylSymbol_smul [NeZero d] (c : ℂ) (A : Matrix (ZMod d) (ZMod d) ℂ) (k j : ZMod d) :
    weylSymbol (c • A) k j = c * weylSymbol A k j := by
  rw [weylSymbol_def, smul_mul, Matrix.trace_smul, smul_eq_mul]; rfl

/-- Weyl symbol of the conjugate transpose: `weylSymbol Aᴴ (-k) (-j) = star (weylSymbol A k j)`. -/
theorem weylSymbol_conjTranspose_neg [NeZero d] (hd : Odd d)
    (A : Matrix (ZMod d) (ZMod d) ℂ) (k j : ZMod d) :
    weylSymbol Aᴴ (-k) (-j) = star (weylSymbol A k j) := by
  rw [weylSymbol_def, weylSymbol_def, ← dispOp_conjTranspose hd, ← Matrix.conjTranspose_mul,
    Matrix.trace_conjTranspose, Matrix.trace_mul_comm]

/-- Weyl inversion formula `Â = (1 / d) ∑_{k, j} Ã_W(k, j) D̂(k, j)†` for odd `d`. -/
theorem weylInversion [NeZero d] (hd : Odd d) (A : Matrix (ZMod d) (ZMod d) ℂ) :
    A = ((d : ℂ)⁻¹) • ∑ k : ZMod d, ∑ j : ZMod d, weylSymbol A k j • (dispOp k j)ᴴ := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  set inv2 : ZMod d := (2 : ZMod d)⁻¹
  have h2 : (2 : ZMod d) * inv2 = 1 := two_mul_two_inv_zmod hd
  ext m n
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, weylSymbol_def, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, dispOp_conjTranspose hd, dispOp_apply hd]
  have hinner : ∀ k j : ZMod d,
      (∑ r : ZMod d, ∑ s : ZMod d, A r s *
        if s = r + j then rootOfUnity (k * r + k * j * inv2) else 0) *
        (if m = n + -j then rootOfUnity (-k * n + -k * -j * inv2) else 0) =
      if m = n + -j then
        ∑ r : ZMod d, A r (r + j) * rootOfUnity (k * (r - m))
      else 0 := fun k j ↦ by
    split_ifs with hmn
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single (r + j)]
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_assoc, ← rootOfUnity_add]
        congr 2
        have hn_eq : n = m + j := by linear_combination -hmn
        calc k * r + k * j * inv2 + (-k * n + -k * -j * inv2)
            = k * r + k * j * ((2 : ZMod d) * inv2) - k * (m + j) := by rw [hn_eq]; ring
          _ = k * (r - m) := by rw [h2]; ring
      · intro s _ hs; simp only [hs, ite_false, mul_zero]
      · intro h; exact (h (Finset.mem_univ (r + j))).elim
    · ring
  symm
  trans ((d : ℂ)⁻¹) * ∑ k : ZMod d, ∑ j : ZMod d,
      if m = n + -j then ∑ r : ZMod d, A r (r + j) * rootOfUnity (k * (r - m)) else 0
  · exact congrArg (fun x ↦ ((d : ℂ)⁻¹) * x)
      (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ hinner k j)
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (n - m)]
  · have hmn : m = n + -(n - m) := by ring
    have hcond : ∀ k : ZMod d,
        (if m = n + -(n - m) then
          ∑ r : ZMod d, A r (r + (n - m)) * rootOfUnity (k * (r - m)) else 0) =
        ∑ r : ZMod d, A r (r + (n - m)) * rootOfUnity (k * (r - m)) := fun _ ↦
      ite_eq_left_iff.mpr (fun h ↦ (h hmn).elim)
    simp_rw [hcond]
    rw [Finset.sum_comm]
    have hdiag : ∀ r : ZMod d,
        (∑ k : ZMod d, A r (r + (n - m)) * rootOfUnity (k * (r - m))) =
        A r (r + (n - m)) * ∑ k : ZMod d, rootOfUnity (k * (r - m)) := fun r ↦
      (Finset.mul_sum _ _ _).symm
    simp_rw [hdiag, sum_rootOfUnity_mul_right]
    rw [Finset.sum_eq_single m]
    · simp only [sub_self, ite_true, add_sub_cancel]
      field_simp [hd_ne]
    · intro r _ hr
      have hrm : r - m ≠ 0 := sub_ne_zero.mpr hr
      simp only [hrm, ite_false, mul_zero]
    · intro h; exact (h (Finset.mem_univ m)).elim
  · intro j _ hj
    have hmn : ¬(m = n + -j) := fun h ↦ hj (by linear_combination h)
    simp only [hmn, ite_false, Finset.sum_const_zero]
  · intro h; exact (h (Finset.mem_univ (n - m))).elim

/-- Direct discrete phase-space function `A_W(m, n) = (1 / d) ∑_{k, j} Ã_W(k, j) ω^{j n - k m}`
obtained by inverse 2D DFT on `ZMod d × ZMod d`. -/
def phaseSpaceFn [NeZero d] (A : Matrix (ZMod d) (ZMod d) ℂ) (m n : ZMod d) : ℂ :=
  ((d : ℂ)⁻¹) * ∑ k : ZMod d, ∑ j : ZMod d, weylSymbol A k j * rootOfUnity (j * n - k * m)

/-- Definitional expansion of `phaseSpaceFn`. -/
theorem phaseSpaceFn_def [NeZero d] (A : Matrix (ZMod d) (ZMod d) ℂ) (m n : ZMod d) :
    phaseSpaceFn A m n =
      ((d : ℂ)⁻¹) * ∑ k : ZMod d, ∑ j : ZMod d, weylSymbol A k j * rootOfUnity (j * n - k * m) :=
  rfl

/-- Inverse transform recovering `weylSymbol` from `phaseSpaceFn`:
`Ã_W(k, j) = (1 / d) ∑_{m, n} A_W(m, n) ω^{k m - j n}`. -/
theorem weylSymbol_eq_sum_phaseSpaceFn [NeZero d]
    (A : Matrix (ZMod d) (ZMod d) ℂ) (k j : ZMod d) :
    weylSymbol A k j =
      ((d : ℂ)⁻¹) * ∑ m : ZMod d,
        ∑ n : ZMod d, phaseSpaceFn A m n * rootOfUnity (k * m - j * n) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [phaseSpaceFn_def, Finset.mul_sum, Finset.sum_mul]
  have hterm : ∀ m n k' j' : ZMod d,
      ((d : ℂ)⁻¹) * (((d : ℂ)⁻¹) * (weylSymbol A k' j' * rootOfUnity (j' * n - k' * m)) *
        rootOfUnity (k * m - j * n)) =
      ((d : ℂ)⁻¹) * ((d : ℂ)⁻¹) *
        (weylSymbol A k' j' * (rootOfUnity ((k - k') * m) * rootOfUnity ((j' - j) * n))) :=
    fun m n k' j' ↦ by
      have hexp : rootOfUnity (j' * n - k' * m) * rootOfUnity (k * m - j * n) =
          rootOfUnity ((k - k') * m) * rootOfUnity ((j' - j) * n) := by
        rw [← rootOfUnity_add, ← rootOfUnity_add]
        congr 1; ring
      calc ((d : ℂ)⁻¹) * (((d : ℂ)⁻¹) * (weylSymbol A k' j' * rootOfUnity (j' * n - k' * m)) *
            rootOfUnity (k * m - j * n))
          = ((d : ℂ)⁻¹) * ((d : ℂ)⁻¹) * (weylSymbol A k' j' *
              (rootOfUnity (j' * n - k' * m) * rootOfUnity (k * m - j * n))) := by ring
        _ = ((d : ℂ)⁻¹) * ((d : ℂ)⁻¹) * (weylSymbol A k' j' *
              (rootOfUnity ((k - k') * m) * rootOfUnity ((j' - j) * n))) := by rw [hexp]
  simp_rw [hterm]
  rw [sum_pair_comm]
  have hfactor : ∀ k' j' : ZMod d,
      (∑ m : ZMod d, ∑ n : ZMod d,
        ((d : ℂ)⁻¹) * ((d : ℂ)⁻¹) *
          (weylSymbol A k' j' * (rootOfUnity ((k - k') * m) * rootOfUnity ((j' - j) * n)))) =
      ((d : ℂ)⁻¹) * ((d : ℂ)⁻¹) * (weylSymbol A k' j' *
        ((∑ m : ZMod d, rootOfUnity ((k - k') * m)) *
         (∑ n : ZMod d, rootOfUnity ((j' - j) * n)))) := fun k' j' ↦ by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  symm
  trans ∑ k' : ZMod d, ∑ j' : ZMod d,
      ((d : ℂ)⁻¹) * ((d : ℂ)⁻¹) * (weylSymbol A k' j' *
        ((if k - k' = 0 then (d : ℂ) else 0) * (if j' - j = 0 then (d : ℂ) else 0)))
  · exact Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by
      rw [hfactor k' j', sum_rootOfUnity_mul, sum_rootOfUnity_mul]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single j]
    · simp only [sub_self, ite_true]
      field_simp [hd_ne]
    · intro j' _ hj'
      have hne : j' - j ≠ 0 := sub_ne_zero.mpr hj'
      simp only [hne, ite_false, mul_zero]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · intro k' _ hk'
    have hne : k - k' ≠ 0 := sub_ne_zero.mpr (Ne.symm hk')
    simp only [hne, ite_false, zero_mul, mul_zero, Finset.sum_const_zero]
  · intro h; exact (h (Finset.mem_univ k)).elim

/-- Phase-point operator `Â(m, n) = (1 / d) ∑_{k, j} ω^{k m - j n} D̂(k, j)†` on `ZMod d`. -/
def phasePointOp [NeZero d] (m n : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  ((d : ℂ)⁻¹) • ∑ k : ZMod d, ∑ j : ZMod d, rootOfUnity (k * m - j * n) • (dispOp k j)ᴴ

/-- Definitional expansion of `phasePointOp`. -/
theorem phasePointOp_def [NeZero d] (m n : ZMod d) :
    phasePointOp m n =
      ((d : ℂ)⁻¹) • ∑ k : ZMod d, ∑ j : ZMod d, rootOfUnity (k * m - j * n) • (dispOp k j)ᴴ := rfl

/-- Each phase-point operator `Â(m, n)` is Hermitian for odd `d`. -/
theorem isHermitian_phasePointOp [NeZero d] (hd : Odd d) (m n : ZMod d) :
    (phasePointOp (d := d) m n).IsHermitian := by
  rw [Matrix.IsHermitian, phasePointOp_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum, star_inv_natCast]
  congr 1
  simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
    rootOfUnity_star, dispOp_conjTranspose hd]
  refine (Fintype.sum_equiv (Equiv.neg (ZMod d)) _ _ fun k ↦ ?_)
  refine (Fintype.sum_equiv (Equiv.neg (ZMod d)) _ _ fun j ↦ ?_)
  simp only [Equiv.neg_apply, neg_neg]
  congr 2
  ring

/-- Trace pairing `Tr[Â Â(m, n)] = A_W(m, n)` for odd `d`. -/
theorem phaseSpaceFn_eq_trace_mul_phasePointOp [NeZero d] (hd : Odd d)
    (A : Matrix (ZMod d) (ZMod d) ℂ) (m n : ZMod d) :
    phaseSpaceFn A m n = (A * phasePointOp m n).trace := by
  rw [phaseSpaceFn_def, phasePointOp_def, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum,
    Matrix.trace_sum, smul_eq_mul]
  congr 1
  refine (Fintype.sum_equiv (Equiv.neg (ZMod d)) _ _ fun k ↦ ?_)
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine (Fintype.sum_equiv (Equiv.neg (ZMod d)) _ _ fun j ↦ ?_)
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm (rootOfUnity _),
    dispOp_conjTranspose hd, ← weylSymbol_def]
  simp only [Equiv.neg_apply, neg_neg]
  congr 2
  ring

/-- Hilbert–Schmidt orthogonality of phase-point operators:
`Tr[Â(m', n') Â(m, n)] = d δ_{m', m} δ_{n', n}` for odd `d`. -/
theorem trace_phasePointOp_mul [NeZero d] (hd : Odd d) (m' n' m n : ZMod d) :
    (phasePointOp (d := d) m' n' * phasePointOp m n).trace =
      if m' = m ∧ n' = n then (d : ℂ) else 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [phasePointOp_def, phasePointOp_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  rw [Matrix.sum_mul, Matrix.trace_sum]
  simp_rw [Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hinner : ∀ k' j' : ZMod d,
      (∑ k : ZMod d, ∑ j : ZMod d,
        rootOfUnity (k' * m' - j' * n') *
          (rootOfUnity (k * m - j * n) * ((dispOp k' j')ᴴ * (dispOp k j)ᴴ).trace)) =
      (d : ℂ) * rootOfUnity (k' * (m' - m) - j' * (n' - n)) := fun k' j' ↦ by
    have hterm : ∀ k j : ZMod d,
        ((dispOp k' j')ᴴ * (dispOp k j)ᴴ).trace =
          if k = -k' ∧ j = -j' then (d : ℂ) else 0 := fun k j ↦ by
      rw [dispOp_conjTranspose hd k j, trace_dispOp_conjTranspose_mul hd]
      have hiff : (k' = -k ∧ j' = -j) ↔ (k = -k' ∧ j = -j') :=
        ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [h1]; ring, by rw [h2]; ring⟩,
         fun ⟨h1, h2⟩ ↦ ⟨by rw [h1]; ring, by rw [h2]; ring⟩⟩
      by_cases h : k = -k' ∧ j = -j'
      · have h' : k' = -k ∧ j' = -j := hiff.mpr h
        rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h').elim),
          ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
      · rw [ite_eq_right_iff.mpr (fun hn ↦ (h (hiff.mp hn)).elim),
          ite_eq_right_iff.mpr (fun hn ↦ (h hn).elim)]
    simp_rw [hterm]
    rw [Finset.sum_eq_single (-k')]
    · rw [Finset.sum_eq_single (-j')]
      · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn ⟨rfl, rfl⟩).elim)]
        have hexp : (k' * m' - j' * n') + (-k' * m - -j' * n) =
            k' * (m' - m) - j' * (n' - n) := by ring
        calc rootOfUnity (k' * m' - j' * n') * (rootOfUnity (-k' * m - -j' * n) * (d : ℂ))
            = (d : ℂ) * (rootOfUnity (k' * m' - j' * n') * rootOfUnity (-k' * m - -j' * n)) := by
                ring
          _ = (d : ℂ) * rootOfUnity ((k' * m' - j' * n') + (-k' * m - -j' * n)) := by
                rw [← rootOfUnity_add]
          _ = (d : ℂ) * rootOfUnity (k' * (m' - m) - j' * (n' - n)) := by rw [hexp]
      · intro j _ hj; simp only [hj, and_false, ite_false, mul_zero]
      · intro h; exact (h (Finset.mem_univ (-j'))).elim
    · intro k _ hk; simp only [hk, false_and, ite_false, mul_zero, Finset.sum_const_zero]
    · intro h; exact (h (Finset.mem_univ (-k'))).elim
  simp_rw [hinner, ← Finset.mul_sum]
  have houter : (∑ k' : ZMod d, ∑ j' : ZMod d, rootOfUnity (k' * (m' - m) - j' * (n' - n))) =
      (∑ k' : ZMod d, rootOfUnity (k' * (m' - m))) *
        (∑ j' : ZMod d, rootOfUnity (j' * (n - n'))) := by
    have hexp : ∀ k' j' : ZMod d,
        rootOfUnity (k' * (m' - m) - j' * (n' - n)) =
          rootOfUnity (k' * (m' - m)) * rootOfUnity (j' * (n - n')) := fun k' j' ↦ by
      rw [← rootOfUnity_add]; congr 1; ring
    simp_rw [hexp, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [houter, sum_rootOfUnity_mul_right, sum_rootOfUnity_mul_right]
  have hm_iff : m' - m = 0 ↔ m' = m := sub_eq_zero
  have hn_iff : n - n' = 0 ↔ n' = n :=
    ⟨fun h ↦ (sub_eq_zero.mp h).symm, fun h ↦ sub_eq_zero.mpr h.symm⟩
  by_cases h : m' = m ∧ n' = n
  · rcases h with ⟨rfl, rfl⟩
    simp only [sub_self, ite_true, and_self]
    field_simp [hd_ne]
  · by_cases hm : m' = m
    · have hn : n' ≠ n := fun hn ↦ h ⟨hm, hn⟩
      simp only [hm, hn, and_false, ite_false, mt hn_iff.mp hn, mul_zero]
    · simp only [hm, false_and, ite_false, mt hm_iff.mp hm, zero_mul, mul_zero]

/-- Complex-valued discrete Wigner function
`ρ_W(m, n) = (1 / d²) ∑_{k, j} ρ̃_W(k, j) ω^{j n - k m}` on `ZMod d × ZMod d`. -/
def wignerFnComplex [NeZero d] (ρ : Matrix (ZMod d) (ZMod d) ℂ) (m n : ZMod d) : ℂ :=
  ((d : ℂ)⁻¹) * phaseSpaceFn ρ m n

/-- Definitional expansion of `wignerFnComplex`. -/
theorem wignerFnComplex_def [NeZero d] (ρ : Matrix (ZMod d) (ZMod d) ℂ) (m n : ZMod d) :
    wignerFnComplex ρ m n =
      ((d : ℂ)⁻¹) * (((d : ℂ)⁻¹) *
        ∑ k : ZMod d, ∑ j : ZMod d, weylSymbol ρ k j * rootOfUnity (j * n - k * m)) := rfl

/-- Real-valued discrete Wigner function `ρ_W : ZMod d × ZMod d → ℝ`. -/
def wignerFn [NeZero d] (ρ : Matrix (ZMod d) (ZMod d) ℂ) (m n : ZMod d) : ℝ :=
  (wignerFnComplex ρ m n).re

/-- Definitional expansion of `wignerFn`. -/
theorem wignerFn_def [NeZero d] (ρ : Matrix (ZMod d) (ZMod d) ℂ) (m n : ZMod d) :
    wignerFn ρ m n = (wignerFnComplex ρ m n).re := rfl

/-- Trace pairing `wignerFnComplex ρ m n = (1 / d) Tr[ρ Â(m, n)]` for odd `d`. -/
theorem wignerFnComplex_eq_inv_card_mul_trace_phasePointOp [NeZero d] (hd : Odd d)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) (m n : ZMod d) :
    wignerFnComplex ρ m n = ((d : ℂ)⁻¹) * (ρ * phasePointOp m n).trace := by
  rw [wignerFnComplex, phaseSpaceFn_eq_trace_mul_phasePointOp hd]

/-- Reality of `wignerFnComplex ρ m n` for any Hermitian matrix `ρ` and odd `d`. -/
theorem wignerFnComplex_im_eq_zero_of_isHermitian [NeZero d] (hd : Odd d)
    {ρ : Matrix (ZMod d) (ZMod d) ℂ} (hρ : ρ.IsHermitian) (m n : ZMod d) :
    (wignerFnComplex ρ m n).im = 0 := by
  rw [wignerFnComplex_eq_inv_card_mul_trace_phasePointOp hd]
  have htr_conj : star (ρ * phasePointOp m n).trace = (ρ * phasePointOp m n).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      (isHermitian_phasePointOp hd m n).eq, hρ.eq, Matrix.trace_mul_comm]
  have him : (ρ * phasePointOp m n).trace.im = 0 :=
    Complex.conj_eq_iff_im.mp htr_conj
  have hd_im : ((d : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
  simp [Complex.mul_im, hd_im, him]

/-- For a Hermitian matrix `ρ` and odd `d`, `(wignerFn ρ m n : ℂ) = wignerFnComplex ρ m n`. -/
theorem ofReal_wignerFn_of_isHermitian [NeZero d] (hd : Odd d)
    {ρ : Matrix (ZMod d) (ZMod d) ℂ} (hρ : ρ.IsHermitian) (m n : ZMod d) :
    (wignerFn ρ m n : ℂ) = wignerFnComplex ρ m n := by
  apply Complex.ext
  · simp [wignerFn_def]
  · simp [wignerFnComplex_im_eq_zero_of_isHermitian hd hρ]

/-- Phase-space normalization `∑_{m, n} ρ_W(m, n) = 1` for any density matrix `ρ`
and nonzero `d`. -/
theorem sum_wignerFnComplex_eq_one [NeZero d]
    {ρ : Matrix (ZMod d) (ZMod d) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ m : ZMod d, ∑ n : ZMod d, wignerFnComplex ρ m n = 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [wignerFnComplex_def, ← Finset.mul_sum]
  have hterm : ∀ m n k j : ZMod d,
      weylSymbol ρ k j * rootOfUnity (j * n - k * m) =
        weylSymbol ρ k j * (rootOfUnity ((-k) * m) * rootOfUnity (j * n)) := fun m n k j ↦ by
    rw [← rootOfUnity_add]; congr 2; ring
  simp_rw [hterm]
  rw [sum_pair_comm]
  have hfactor : ∀ k j : ZMod d,
      (∑ m : ZMod d, ∑ n : ZMod d,
        weylSymbol ρ k j * (rootOfUnity ((-k) * m) * rootOfUnity (j * n))) =
      weylSymbol ρ k j *
        ((∑ m : ZMod d, rootOfUnity ((-k) * m)) * (∑ n : ZMod d, rootOfUnity (j * n))) :=
    fun k j ↦ by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [hfactor, sum_rootOfUnity_mul]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp only [neg_zero, ite_true, weylSymbol_def, dispOp, zero_mul,
        rootOfUnity_zero, ZMod.val_zero, pow_zero, mul_one, one_smul, hρ.trace]
      field_simp [hd_ne]
    · intro j _ hj; simp only [hj, ite_false, mul_zero]
    · intro h; exact (h (Finset.mem_univ 0)).elim
  · intro k _ hk; simp only [neg_eq_zero, hk, ite_false, zero_mul, mul_zero, Finset.sum_const_zero]
  · intro h; exact (h (Finset.mem_univ 0)).elim

/-- Real-valued phase-space normalization `∑_{m, n} ρ_W(m, n) = 1` for any density matrix `ρ`
and nonzero `d`. -/
theorem sum_wignerFn_eq_one [NeZero d]
    {ρ : Matrix (ZMod d) (ZMod d) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ m : ZMod d, ∑ n : ZMod d, wignerFn ρ m n = 1 := by
  have h := congrArg Complex.re (sum_wignerFnComplex_eq_one hρ)
  simpa [wignerFn_def] using h

/-- Position marginal `∑ n, ρ_W(m, n) = ρ_{m, m}` for any matrix `ρ` and odd `d`. -/
theorem sum_wignerFnComplex_snd [NeZero d] (hd : Odd d)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) (m : ZMod d) :
    ∑ n : ZMod d, wignerFnComplex ρ m n = ρ m m := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [wignerFnComplex_def, ← Finset.mul_sum]
  have hswap : ∀ n : ZMod d,
      (∑ k : ZMod d, ∑ j : ZMod d, weylSymbol ρ k j * rootOfUnity (j * n - k * m)) =
      ∑ j : ZMod d, ∑ k : ZMod d, weylSymbol ρ k j * rootOfUnity (j * n - k * m) := fun _ ↦
    Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  have hinner : ∀ j : ZMod d,
      (∑ n : ZMod d, ∑ k : ZMod d, weylSymbol ρ k j * rootOfUnity (j * n - k * m)) =
      (∑ k : ZMod d, weylSymbol ρ k j * rootOfUnity ((-k) * m)) *
        (∑ n : ZMod d, rootOfUnity (j * n)) := fun j ↦ by
    rw [Finset.sum_comm]
    have hexp : ∀ k n : ZMod d,
        weylSymbol ρ k j * rootOfUnity (j * n - k * m) =
          (weylSymbol ρ k j * rootOfUnity ((-k) * m)) * rootOfUnity (j * n) := fun k n ↦ by
      rw [mul_assoc, ← rootOfUnity_add]; congr 2; ring
    simp_rw [hexp, ← Finset.mul_sum, ← Finset.sum_mul]
  trans ((d : ℂ)⁻¹) * (((d : ℂ)⁻¹) * ∑ j : ZMod d,
      (∑ k : ZMod d, weylSymbol ρ k j * rootOfUnity ((-k) * m)) *
        (if j = 0 then (d : ℂ) else 0))
  · exact congrArg (fun x ↦ ((d : ℂ)⁻¹) * (((d : ℂ)⁻¹) * x))
      (Finset.sum_congr (rfl : (Finset.univ : Finset (ZMod d)) = Finset.univ) fun j _ ↦ by
        rw [hinner j, sum_rootOfUnity_mul])
  rw [Finset.sum_eq_single 0]
  · simp only [ite_true, weylSymbol_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      dispOp_apply hd, add_zero, zero_mul, mul_ite, mul_zero]
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hdiag : ∀ r : ZMod d,
        (∑ k : ZMod d, ρ r r * rootOfUnity (k * r) * rootOfUnity ((-k) * m)) =
        ρ r r * ∑ k : ZMod d, rootOfUnity ((r - m) * k) := fun r ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, ← rootOfUnity_add]
      have hexp : k * r + (-k) * m = (r - m) * k := by ring
      rw [hexp]
    trans ((d : ℂ)⁻¹) * (((d : ℂ)⁻¹) *
        ((∑ r : ZMod d, ρ r r * (if r - m = 0 then (d : ℂ) else 0)) * (d : ℂ)))
    · refine congrArg (fun x ↦ ((d : ℂ)⁻¹) * (((d : ℂ)⁻¹) * (x * (d : ℂ)))) ?_
      trans ∑ k : ZMod d, ∑ r : ZMod d, ρ r r * rootOfUnity (k * r) * rootOfUnity ((-k) * m)
      · exact Finset.sum_congr (rfl : (Finset.univ : Finset (ZMod d)) = Finset.univ) fun k _ ↦
          Finset.sum_mul _ _ _
      rw [Finset.sum_comm]
      exact Finset.sum_congr (rfl : (Finset.univ : Finset (ZMod d)) = Finset.univ) fun r _ ↦ by
        rw [hdiag r, sum_rootOfUnity_mul]
    rw [Finset.sum_eq_single m]
    · simp only [sub_self, ite_true]
      field_simp [hd_ne]
    · intro r _ hr
      have hrm : r - m ≠ 0 := sub_ne_zero.mpr hr
      simp only [hrm, ite_false, mul_zero]
    · intro h; exact (h (Finset.mem_univ m)).elim
  · intro j _ hj; simp only [hj, ite_false, mul_zero]
  · intro h; exact (h (Finset.mem_univ 0)).elim

/-- Momentum marginal `∑ m, ρ_W(m, n) = (ℱ† ρ ℱ)_{n, n}` for any matrix `ρ` and odd `d`. -/
theorem sum_wignerFnComplex_fst [NeZero d] (hd : Odd d)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) (n : ZMod d) :
    ∑ m : ZMod d, wignerFnComplex ρ m n = ((dftMatrix d)ᴴ * ρ * dftMatrix d) n n := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [wignerFnComplex_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ k : ZMod d,
      (∑ m : ZMod d, ∑ j : ZMod d, weylSymbol ρ k j * rootOfUnity (j * n - k * m)) =
      (∑ j : ZMod d, weylSymbol ρ k j * rootOfUnity (j * n)) *
        (∑ m : ZMod d, rootOfUnity ((-k) * m)) := fun k ↦ by
    rw [Finset.sum_comm]
    have hexp : ∀ j m : ZMod d,
        weylSymbol ρ k j * rootOfUnity (j * n - k * m) =
          (weylSymbol ρ k j * rootOfUnity (j * n)) * rootOfUnity ((-k) * m) := fun j m ↦ by
      rw [mul_assoc, ← rootOfUnity_add]; congr 2; ring
    simp_rw [hexp, ← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [hinner, sum_rootOfUnity_mul]
  rw [Finset.sum_eq_single 0]
  · simp only [neg_zero, ite_true, weylSymbol_def, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, dispOp_apply hd, zero_mul, zero_add, rootOfUnity_zero]
    have hj_term : ∀ j : ZMod d,
        (∑ r : ZMod d, ∑ s : ZMod d, ρ r s * if s = r + j then 1 else 0) * rootOfUnity (j * n) =
        ∑ r : ZMod d, ρ r (r + j) * rootOfUnity (j * n) := fun j ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single (r + j)]
      · simp only [ite_true, mul_one]
      · intro s _ hs; simp only [hs, ite_false, mul_zero]
      · intro h; exact (h (Finset.mem_univ (r + j))).elim
    trans ((d : ℂ)⁻¹) * (((d : ℂ)⁻¹) *
        ((∑ j : ZMod d, ∑ r : ZMod d, ρ r (r + j) * rootOfUnity (j * n)) * (d : ℂ)))
    · exact congrArg (fun x ↦ ((d : ℂ)⁻¹) * (((d : ℂ)⁻¹) * (x * (d : ℂ))))
        (Finset.sum_congr (rfl : (Finset.univ : Finset (ZMod d)) = Finset.univ) fun j _ ↦ hj_term j)
    rw [Finset.sum_comm]
    have hshift : ∀ r : ZMod d,
        (∑ j : ZMod d, ρ r (r + j) * rootOfUnity (j * n)) =
        ∑ s : ZMod d, ρ r s * rootOfUnity ((s - r) * n) := fun r ↦ by
      refine (Fintype.sum_equiv (Equiv.addLeft r) _ _ fun j ↦ ?_)
      change _ = ρ r (r + j) * rootOfUnity ((r + j - r) * n)
      rw [add_sub_cancel_left]
    simp_rw [hshift]
    symm
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.conjTranspose_apply, dftMatrix_apply, dftMatrix_apply, star_mul',
      star_inv_sqrt_natCast, rootOfUnity_star]
    have hexp : rootOfUnity (-(r * n)) * rootOfUnity (s * n) = rootOfUnity ((s - r) * n) := by
      rw [← rootOfUnity_add]; congr 1; ring
    calc ((Real.sqrt d : ℂ)⁻¹ * rootOfUnity (-(r * n))) * ρ r s *
          ((Real.sqrt d : ℂ)⁻¹ * rootOfUnity (s * n))
        = ((d : ℂ)⁻¹) * (ρ r s * (rootOfUnity (-(r * n)) * rootOfUnity (s * n))) := by
          rw [← inv_sqrt_natCast_mul_self]; ring
      _ = ((d : ℂ)⁻¹) * (ρ r s * rootOfUnity ((s - r) * n)) := by rw [hexp]
      _ = ((d : ℂ)⁻¹) * (((d : ℂ)⁻¹) * (ρ r s * rootOfUnity ((s - r) * n) * (d : ℂ))) := by
          field_simp [hd_ne]
  · intro k _ hk; simp only [neg_eq_zero, hk, ite_false, mul_zero]
  · intro h; exact (h (Finset.mem_univ 0)).elim

/-- Operator reconstruction from phase-point operators:
`ρ = ∑_{m, n} ρ_W(m, n) Â(m, n)` for any Hermitian matrix `ρ` and odd `d`. -/
theorem densityMatrix_eq_sum_wignerFn_smul_phasePointOp [NeZero d] (hd : Odd d)
    {ρ : Matrix (ZMod d) (ZMod d) ℂ} (hρ : ρ.IsHermitian) :
    ρ = ∑ m : ZMod d, ∑ n : ZMod d, wignerFn ρ m n • phasePointOp m n := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hcomplex : ∀ m n : ZMod d, wignerFn ρ m n • phasePointOp m n =
      wignerFnComplex ρ m n • phasePointOp m n := fun m n ↦ by
    rw [← ofReal_wignerFn_of_isHermitian hd hρ, ← Complex.coe_smul]
  have hsum_eq :
      (∑ m : ZMod d, ∑ n : ZMod d, wignerFn ρ m n • phasePointOp m n) =
      ∑ m : ZMod d, ∑ n : ZMod d,
        (((d : ℂ)⁻¹) * (((d : ℂ)⁻¹) *
          ∑ k : ZMod d, ∑ j : ZMod d, weylSymbol ρ k j * rootOfUnity (j * n - k * m)) *
          ((d : ℂ)⁻¹)) •
        ∑ k' : ZMod d, ∑ j' : ZMod d, rootOfUnity (k' * m - j' * n) • (dispOp k' j')ᴴ :=
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by
      rw [hcomplex, wignerFnComplex_def, phasePointOp_def, smul_smul]
  rw [hsum_eq]
  calc ρ = ((d : ℂ)⁻¹) • ∑ k : ZMod d, ∑ j : ZMod d, weylSymbol ρ k j • (dispOp k j)ᴴ :=
        weylInversion hd ρ
    _ = ∑ m : ZMod d, ∑ n : ZMod d,
          (((d : ℂ)⁻¹) * (((d : ℂ)⁻¹) *
            ∑ k : ZMod d, ∑ j : ZMod d, weylSymbol ρ k j * rootOfUnity (j * n - k * m)) *
            ((d : ℂ)⁻¹)) •
          ∑ k' : ZMod d, ∑ j' : ZMod d, rootOfUnity (k' * m - j' * n) • (dispOp k' j')ᴴ := by
        ext a b
        simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        have hterm : ∀ (m n k' j' : ZMod d) (z : ℂ),
            ((d : ℂ)⁻¹) * (((d : ℂ)⁻¹) *
              ∑ k : ZMod d, ∑ j : ZMod d, weylSymbol ρ k j * rootOfUnity (j * n - k * m)) *
              ((d : ℂ)⁻¹) * (rootOfUnity (k' * m - j' * n) * z) =
            ((d : ℂ)⁻¹) * ((d : ℂ)⁻¹) * ((d : ℂ)⁻¹) * z *
              ∑ k : ZMod d, ∑ j : ZMod d, weylSymbol ρ k j *
                (rootOfUnity ((k' - k) * m) * rootOfUnity ((j - j') * n)) :=
          fun m n k' j' z ↦ by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hexp : rootOfUnity (j * n - k * m) * rootOfUnity (k' * m - j' * n) =
                rootOfUnity ((k' - k) * m) * rootOfUnity ((j - j') * n) := by
              rw [← rootOfUnity_add, ← rootOfUnity_add]
              congr 1; ring
            calc ((d : ℂ)⁻¹) * (((d : ℂ)⁻¹) * (weylSymbol ρ k j * rootOfUnity (j * n - k * m))) *
                  ((d : ℂ)⁻¹) * (rootOfUnity (k' * m - j' * n) * z)
                = ((d : ℂ)⁻¹) * ((d : ℂ)⁻¹) * ((d : ℂ)⁻¹) * z *
                    (weylSymbol ρ k j *
                      (rootOfUnity (j * n - k * m) * rootOfUnity (k' * m - j' * n))) := by ring
              _ = ((d : ℂ)⁻¹) * ((d : ℂ)⁻¹) * ((d : ℂ)⁻¹) * z *
                    (weylSymbol ρ k j *
                      (rootOfUnity ((k' - k) * m) * rootOfUnity ((j - j') * n))) := by rw [hexp]
        symm
        trans ∑ m : ZMod d, ∑ n : ZMod d, ∑ k' : ZMod d, ∑ j' : ZMod d,
            ((d : ℂ)⁻¹) * ((d : ℂ)⁻¹) * ((d : ℂ)⁻¹) * (dispOp k' j')ᴴ a b *
              ∑ k : ZMod d, ∑ j : ZMod d, weylSymbol ρ k j *
                (rootOfUnity ((k' - k) * m) * rootOfUnity ((j - j') * n))
        · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ ↦ hterm m n k' j' ((dispOp k' j')ᴴ a b)
        rw [sum_pair_comm]
        conv_rhs =>
          rw [Finset.mul_sum]
          arg 2; ext k'
          rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ ↦
          Finset.sum_congr rfl fun j' _ ↦ ?_
        generalize hcoeff : ((d : ℂ)⁻¹) * ((d : ℂ)⁻¹) * ((d : ℂ)⁻¹) * (dispOp k' j')ᴴ a b = coeff
        simp_rw [← Finset.mul_sum]
        have hinner :
            (∑ m : ZMod d, ∑ n : ZMod d, ∑ k : ZMod d, ∑ j : ZMod d,
              weylSymbol ρ k j * (rootOfUnity ((k' - k) * m) * rootOfUnity ((j - j') * n))) =
            weylSymbol ρ k' j' * ((d : ℂ) * (d : ℂ)) := by
          rw [sum_pair_comm]
          have hfactor : ∀ k j : ZMod d,
              (∑ m : ZMod d, ∑ n : ZMod d,
                weylSymbol ρ k j * (rootOfUnity ((k' - k) * m) * rootOfUnity ((j - j') * n))) =
              weylSymbol ρ k j *
                ((∑ m : ZMod d, rootOfUnity ((k' - k) * m)) *
                 (∑ n : ZMod d, rootOfUnity ((j - j') * n))) := fun k j ↦ by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          trans ∑ k : ZMod d, ∑ j : ZMod d,
              weylSymbol ρ k j *
                ((if k' - k = 0 then (d : ℂ) else 0) * (if j - j' = 0 then (d : ℂ) else 0))
          · exact Finset.sum_congr (rfl : (Finset.univ : Finset (ZMod d)) = Finset.univ) fun k _ ↦
              Finset.sum_congr (rfl : (Finset.univ : Finset (ZMod d)) = Finset.univ) fun j _ ↦ by
                rw [hfactor k j, sum_rootOfUnity_mul, sum_rootOfUnity_mul]
          rw [Finset.sum_eq_single k']
          · rw [Finset.sum_eq_single j']
            · simp only [sub_self, ite_true]
            · intro j _ hj
              have hne : j - j' ≠ 0 := sub_ne_zero.mpr hj
              simp only [hne, ite_false, mul_zero]
            · intro h; exact (h (Finset.mem_univ j')).elim
          · intro k _ hk
            have hne : k' - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
            simp only [hne, ite_false, zero_mul, mul_zero, Finset.sum_const_zero]
          · intro h; exact (h (Finset.mem_univ k')).elim
        rw [hinner]
        subst hcoeff
        field_simp [hd_ne]

end DiscreteWeylAndWigner

end Papers.arxiv_2604_20776
