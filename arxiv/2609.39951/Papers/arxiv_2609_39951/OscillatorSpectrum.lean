module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Cieliebak, Urs Frauenfelder, "Spectral
   Numbers in Tate Rabinowitz Floer Homology", arXiv:2609.39951,
   https://arxiv.org/abs/2609.39951, DOI: https://doi.org/10.3842/SIGMA.2026.098. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Hom.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Oscillator Period Spectrum, Staircase Maps, and Counting Bounds

Combinatorial, lattice-theoretic, and spectral foundations under standard Lean axioms for `m`
uncoupled harmonic oscillators in Tate Rabinowitz Floer homology (`arXiv:2609.39951`, Section 6).

## Main declarations

* `Papers.arxiv_2609_39951.ShiftedIndex`: shifted lattice `\mathbb{Z} + \frac{m - 1}{2}` with
  `toReal`/`toRat`, `twoMul`, `Neg`, `shift`, `posHalfDim`/`negHalfDim`, and `degreeSumEquiv`.
* `Papers.arxiv_2609_39951.zetaVec`, `Papers.arxiv_2609_39951.dotIntReal`,
  `Papers.arxiv_2609_39951.invFreqVec`, `Papers.arxiv_2609_39951.ZeroSumSubgroup`,
  `Papers.arxiv_2609_39951.zeroSumSubgroupAddEquiv`: basis vectors, coordinate sum, pairing,
  inverse-frequency vector, and rank-`(m - 1)` sublattice `U \cong \mathbb{Z}^{m - 1}`.
* `Papers.arxiv_2609_39951.MultiOscillatorSpectrum` and
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.canonicalSpectrum`: ordered period spectrum
  `(\Omega_\nu, \iota, \mu)`, canonical construction, asymptotics, and irrational-ratio uniqueness.
* `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.betaPlus`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.betaMinus`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.betaPlusCosetEquiv`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.betaMinusCosetEquiv`: staircase maps and
  coset bijections `U \times \mathbb{Z} \simeq \mathbb{Z}^m`.
* `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.betaPlus_le_mul_omegaSeq`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.mul_omegaSeq_le_betaPlus_add_one`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.abs_gammaAux_sub_coord_diff_le`,
  `Papers.arxiv_2609_39951.not_strict_upper_mainest_isotropic_two`,
  `Papers.arxiv_2609_39951.not_gammaAux_upper_bound_small_kappa_isotropic_two`: sharp counting
  and `\Gamma(\ell)` bounds together with two-dimensional isotropic counterexamples.

## Source correspondence

* Section `\ref{sevharm}` (`arXiv:2609.39951`, lines 742–920 and 972–1135): `\label{ant1}`, and
  `\label{eq:Sigma}`.

## Formalization Notes

* In `\eqref{mainest}` (lines 1056–1060), strict upper inequality requires irrational frequency
  ratios (`not_strict_upper_mainest_isotropic_two`); `≤` holds for all `\varpi \in (0, \infty)^m`.
* In Proposition 6.3 (lines 1091–1107), one-sided `\Gamma(\ell)` bounds require
  `\kappa_i \ge \hbar / 2` (`not_gammaAux_upper_bound_small_kappa_isotropic_two`), whereas the
  two-sided bound `abs_gammaAux_sub_coord_diff_le` holds unconditionally.
-/

public section

namespace Papers.arxiv_2609_39951

/-! ### Shifted Index Lattice `\mathbb{Z} + \frac{m - 1}{2}` -/

/-- Elements of the shifted lattice `\mathbb{Z} + \frac{m - 1}{2}`, where `offset : ℤ` represents
`(offset : ℝ) + ((m : ℝ) - 1) / 2`. -/
@[ext]
structure ShiftedIndex (m : ℕ) where
  /-- Integer offset above `((m : ℝ) - 1) / 2`. -/
  offset : ℤ
  deriving DecidableEq

namespace ShiftedIndex

section Basic

variable {m : ℕ}

/-- Positive half-dimension basepoint `\frac{m - 1}{2}` (`offset = 0`). -/
def posHalfDim (m : ℕ) : ShiftedIndex m := ⟨0⟩

/-- Negative half-dimension basepoint `-\frac{m - 1}{2}` (`offset = 1 - m`). -/
def negHalfDim (m : ℕ) : ShiftedIndex m := ⟨1 - (m : ℤ)⟩

/-- Default element of `ShiftedIndex m`, given by `posHalfDim m`. -/
instance instInhabited : Inhabited (ShiftedIndex m) := ⟨posHalfDim m⟩

/-- Linear order on `ShiftedIndex m` induced by `offset`. -/
instance instLinearOrder : LinearOrder (ShiftedIndex m) :=
  LinearOrder.lift' offset (fun _ _ ↦ ShiftedIndex.ext)

/-- Order isomorphism between `ShiftedIndex m` and `ℤ` via `offset`. -/
def offsetOrderIso (m : ℕ) : ShiftedIndex m ≃o ℤ where
  toFun := offset
  invFun k := ⟨k⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =] lemma offset_posHalfDim : (posHalfDim m).offset = 0 := by rfl
@[simp, grind =] lemma offset_negHalfDim : (negHalfDim m).offset = 1 - (m : ℤ) := by rfl
@[simp, grind =] lemma offsetOrderIso_apply (ν : ShiftedIndex m) :
    offsetOrderIso m ν = ν.offset := by rfl
@[simp, grind =] lemma offsetOrderIso_symm_apply (k : ℤ) :
    (offsetOrderIso m).symm k = ⟨k⟩ := by rfl
@[simp, grind =] lemma le_iff_offset_le {ν₁ ν₂ : ShiftedIndex m} :
    ν₁ ≤ ν₂ ↔ ν₁.offset ≤ ν₂.offset := Iff.rfl
@[simp, grind =] lemma lt_iff_offset_lt {ν₁ ν₂ : ShiftedIndex m} :
    ν₁ < ν₂ ↔ ν₁.offset < ν₂.offset := Iff.rfl
lemma negHalfDim_le_posHalfDim (hm : 1 ≤ m) : negHalfDim m ≤ posHalfDim m := by
  simp only [le_iff_offset_le, offset_negHalfDim, offset_posHalfDim]; omega
@[simp, grind =] lemma negHalfDim_one_eq_posHalfDim : negHalfDim 1 = posHalfDim 1 := by ext; simp

/-- Real valuation `\nu = \mathrm{offset} + \frac{m - 1}{2}`. -/
noncomputable def toReal (ν : ShiftedIndex m) : ℝ := (ν.offset : ℝ) + ((m : ℝ) - 1) / 2
/-- Rational valuation `\nu = \mathrm{offset} + \frac{m - 1}{2}`. -/
def toRat (ν : ShiftedIndex m) : ℚ := (ν.offset : ℚ) + ((m : ℚ) - 1) / 2
/-- Integer doubling map `2\nu = 2 \cdot \mathrm{offset} + m - 1`. -/
def twoMul (ν : ShiftedIndex m) : ℤ := 2 * ν.offset + (m : ℤ) - 1

lemma toReal_def (ν : ShiftedIndex m) : ν.toReal = (ν.offset : ℝ) + ((m : ℝ) - 1) / 2 := by rfl
lemma toRat_def (ν : ShiftedIndex m) : ν.toRat = (ν.offset : ℚ) + ((m : ℚ) - 1) / 2 := by rfl
lemma twoMul_def (ν : ShiftedIndex m) : ν.twoMul = 2 * ν.offset + (m : ℤ) - 1 := by rfl
@[simp, grind =] lemma cast_toRat_eq_toReal (ν : ShiftedIndex m) : (ν.toRat : ℝ) = ν.toReal := by
  simp [toRat_def, toReal_def]
@[simp, grind =] lemma cast_twoMul_real (ν : ShiftedIndex m) : (ν.twoMul : ℝ) = 2 * ν.toReal := by
  simp only [twoMul_def, toReal_def]; push_cast; ring
@[simp, grind =] lemma cast_twoMul_rat (ν : ShiftedIndex m) : (ν.twoMul : ℚ) = 2 * ν.toRat := by
  simp only [twoMul_def, toRat_def]; push_cast; ring
lemma twoMul_injective : Function.Injective (twoMul (m := m)) := by
  intro _ _ h; ext; simp only [twoMul_def] at h; omega
lemma toReal_injective : Function.Injective (toReal (m := m)) := fun ν₁ ν₂ h ↦
  twoMul_injective (by exact_mod_cast (by linarith [cast_twoMul_real ν₁, cast_twoMul_real ν₂] :
    (ν₁.twoMul : ℝ) = (ν₂.twoMul : ℝ)))
@[simp, grind =] lemma toReal_le_toReal {ν₁ ν₂ : ShiftedIndex m} :
    ν₁.toReal ≤ ν₂.toReal ↔ ν₁ ≤ ν₂ := by
  simp only [toReal_def, le_iff_offset_le]
  refine ⟨fun h ↦ by exact_mod_cast (by linarith : (ν₁.offset : ℝ) ≤ (ν₂.offset : ℝ)), fun h ↦ ?_⟩
  linarith [show (ν₁.offset : ℝ) ≤ (ν₂.offset : ℝ) by exact_mod_cast h]
@[simp, grind =] lemma toReal_lt_toReal {ν₁ ν₂ : ShiftedIndex m} :
    ν₁.toReal < ν₂.toReal ↔ ν₁ < ν₂ := by
  simp only [toReal_def, lt_iff_offset_lt]
  refine ⟨fun h ↦ by exact_mod_cast (by linarith : (ν₁.offset : ℝ) < (ν₂.offset : ℝ)), fun h ↦ ?_⟩
  linarith [show (ν₁.offset : ℝ) < (ν₂.offset : ℝ) by exact_mod_cast h]
@[simp, grind =] lemma twoMul_le_twoMul {ν₁ ν₂ : ShiftedIndex m} :
    ν₁.twoMul ≤ ν₂.twoMul ↔ ν₁ ≤ ν₂ := by simp only [twoMul_def, le_iff_offset_le]; omega
@[simp, grind =] lemma twoMul_lt_twoMul {ν₁ ν₂ : ShiftedIndex m} :
    ν₁.twoMul < ν₂.twoMul ↔ ν₁ < ν₂ := by simp only [twoMul_def, lt_iff_offset_lt]; omega
@[simp, grind =] lemma toReal_posHalfDim : (posHalfDim m).toReal = ((m : ℝ) - 1) / 2 := by
  simp [toReal_def]
@[simp, grind =] lemma toReal_negHalfDim : (negHalfDim m).toReal = -(((m : ℝ) - 1) / 2) := by
  simp only [toReal_def, offset_negHalfDim]; push_cast; ring
@[simp, grind =] lemma twoMul_posHalfDim : (posHalfDim m).twoMul = (m : ℤ) - 1 := by
  simp [twoMul_def]
@[simp, grind =] lemma twoMul_negHalfDim : (negHalfDim m).twoMul = 1 - (m : ℤ) := by
  simp only [twoMul_def, offset_negHalfDim]; omega

/-- Negation on `\mathbb{Z} + \frac{m - 1}{2}` sending `\nu` to `-\nu`. -/
instance instNeg : Neg (ShiftedIndex m) where neg ν := ⟨-ν.offset - (m : ℤ) + 1⟩
/-- Negation on `ShiftedIndex m` is involutive. -/
instance instInvolutiveNeg : InvolutiveNeg (ShiftedIndex m) where
  neg_neg ν := by ext; change -(-ν.offset - (m : ℤ) + 1) - (m : ℤ) + 1 = ν.offset; omega
@[simp, grind =] lemma offset_neg (ν : ShiftedIndex m) :
    (-ν).offset = -ν.offset - (m : ℤ) + 1 := by rfl
@[simp, grind =] lemma toReal_neg (ν : ShiftedIndex m) : (-ν).toReal = -ν.toReal := by
  simp only [toReal_def, offset_neg]; push_cast; ring
@[simp, grind =] lemma toRat_neg (ν : ShiftedIndex m) : (-ν).toRat = -ν.toRat := by
  simp only [toRat_def, offset_neg]; push_cast; ring
@[simp, grind =] lemma twoMul_neg (ν : ShiftedIndex m) : (-ν).twoMul = -ν.twoMul := by
  simp only [twoMul_def, offset_neg]; omega
@[simp, grind =] lemma neg_posHalfDim : -(posHalfDim m) = negHalfDim m := by
  ext; simp only [offset_neg, offset_posHalfDim, offset_negHalfDim]; omega
@[simp, grind =] lemma neg_negHalfDim : -(negHalfDim m) = posHalfDim m := by
  rw [← neg_posHalfDim, neg_neg]
@[grind =] lemma neg_le_neg_iff {ν₁ ν₂ : ShiftedIndex m} : -ν₁ ≤ -ν₂ ↔ ν₂ ≤ ν₁ := by
  simp only [le_iff_offset_le, offset_neg]; omega
@[grind =] lemma neg_lt_neg_iff {ν₁ ν₂ : ShiftedIndex m} : -ν₁ < -ν₂ ↔ ν₂ < ν₁ := by
  simp only [lt_iff_offset_lt, offset_neg]; omega
lemma lt_negHalfDim_iff {ν : ShiftedIndex m} : ν < negHalfDim m ↔ posHalfDim m < -ν := by
  simp only [lt_iff_offset_lt, offset_negHalfDim, offset_posHalfDim, offset_neg]; omega
lemma negHalfDim_le_iff {ν : ShiftedIndex m} : negHalfDim m ≤ ν ↔ -ν ≤ posHalfDim m := by
  simp only [le_iff_offset_le, offset_negHalfDim, offset_posHalfDim, offset_neg]; omega

/-- Translation of `\nu \in \mathbb{Z} + \frac{m - 1}{2}` by `k \in \mathbb{Z}`. -/
def shift (ν : ShiftedIndex m) (k : ℤ) : ShiftedIndex m := ⟨ν.offset + k⟩

lemma shift_def (ν : ShiftedIndex m) (k : ℤ) : ν.shift k = ⟨ν.offset + k⟩ := by rfl

@[simp, grind =] lemma offset_shift (ν : ShiftedIndex m) (k : ℤ) :
    (ν.shift k).offset = ν.offset + k := by rfl
@[simp, grind =] lemma shift_zero (ν : ShiftedIndex m) : ν.shift 0 = ν := by ext; simp
@[simp, grind =] lemma shift_shift (ν : ShiftedIndex m) (k₁ k₂ : ℤ) :
    (ν.shift k₁).shift k₂ = ν.shift (k₁ + k₂) := by ext; simp [add_assoc]
@[simp, grind =] lemma toReal_shift (ν : ShiftedIndex m) (k : ℤ) :
    (ν.shift k).toReal = ν.toReal + (k : ℝ) := by
  simp only [toReal_def, offset_shift]; push_cast; ring
@[simp, grind =] lemma toRat_shift (ν : ShiftedIndex m) (k : ℤ) :
    (ν.shift k).toRat = ν.toRat + (k : ℚ) := by
  simp only [toRat_def, offset_shift]; push_cast; ring
@[simp, grind =] lemma twoMul_shift (ν : ShiftedIndex m) (k : ℤ) :
    (ν.shift k).twoMul = ν.twoMul + 2 * k := by simp only [twoMul_def, offset_shift]; omega
@[simp, grind =] lemma neg_shift (ν : ShiftedIndex m) (k : ℤ) :
    -(ν.shift k) = (-ν).shift (-k) := by ext; simp only [offset_neg, offset_shift]; omega
@[grind =] lemma shift_le_shift_iff {ν : ShiftedIndex m} {k₁ k₂ : ℤ} :
    ν.shift k₁ ≤ ν.shift k₂ ↔ k₁ ≤ k₂ := by simp only [le_iff_offset_le, offset_shift]; omega
@[grind =] lemma shift_lt_shift_iff {ν : ShiftedIndex m} {k₁ k₂ : ℤ} :
    ν.shift k₁ < ν.shift k₂ ↔ k₁ < k₂ := by simp only [lt_iff_offset_lt, offset_shift]; omega
lemma posHalfDim_lt_iff_exists_pnat {ν : ShiftedIndex m} :
    posHalfDim m < ν ↔ ∃ ℓ : ℕ+, ν = (posHalfDim m).shift (ℓ : ℤ) := by
  refine ⟨fun h ↦ ?_, fun ⟨ℓ, h⟩ ↦ by subst h; simp⟩
  simp only [lt_iff_offset_lt, offset_posHalfDim] at h
  exact ⟨⟨ν.offset.toNat, by omega⟩, by ext; simp [Int.toNat_of_nonneg h.le]⟩
lemma lt_negHalfDim_iff_exists_pnat {ν : ShiftedIndex m} :
    ν < negHalfDim m ↔ ∃ ℓ : ℕ+, ν = (negHalfDim m).shift (-(ℓ : ℤ)) := by
  rw [lt_negHalfDim_iff, posHalfDim_lt_iff_exists_pnat]
  refine ⟨fun ⟨ℓ, h⟩ ↦ ⟨ℓ, by simpa [neg_neg, neg_shift] using congrArg Neg.neg h⟩, ?_⟩
  rintro ⟨ℓ, rfl⟩; exact ⟨ℓ, by simp⟩

end Basic

section DegreeParity

/-- Equivalence `ShiftedIndex m ⊕ ShiftedIndex m ≃ ℤ` sending `Sum.inl ν` to `2ν` and `Sum.inr ν`
to `2ν + 1`. -/
def degreeSumEquiv (m : ℕ) : ShiftedIndex m ⊕ ShiftedIndex m ≃ ℤ where
  toFun | Sum.inl ν => ν.twoMul | Sum.inr ν => ν.twoMul + 1
  invFun n :=
    if (n - ((m : ℤ) - 1)) % 2 = 0 then Sum.inl ⟨(n - ((m : ℤ) - 1)) / 2⟩
    else Sum.inr ⟨(n - (m : ℤ)) / 2⟩
  left_inv
    | Sum.inl ν => by
      have hm : (ν.twoMul - ((m : ℤ) - 1)) % 2 = 0 := by simp only [twoMul_def]; omega
      simp only [hm, ↓reduceIte]; congr 1; ext; simp only [twoMul_def]; omega
    | Sum.inr ν => by
      have hm : (ν.twoMul + 1 - ((m : ℤ) - 1)) % 2 ≠ 0 := by simp only [twoMul_def]; omega
      simp only [hm, ↓reduceIte]; congr 1; ext; simp only [twoMul_def]; omega
  right_inv n := by
    by_cases hm : (n - ((m : ℤ) - 1)) % 2 = 0 <;> simp only [hm, ↓reduceIte, twoMul_def] <;> omega

@[simp, grind =] lemma degreeSumEquiv_inl {m : ℕ} (ν : ShiftedIndex m) :
    degreeSumEquiv m (Sum.inl ν) = ν.twoMul := by rfl
@[simp, grind =] lemma degreeSumEquiv_inr {m : ℕ} (ν : ShiftedIndex m) :
    degreeSumEquiv m (Sum.inr ν) = ν.twoMul + 1 := by rfl
lemma twoMul_ne_twoMul_add_one {m : ℕ} (ν₁ ν₂ : ShiftedIndex m) :
    ν₁.twoMul ≠ ν₂.twoMul + 1 := by simp only [twoMul_def]; omega

/-- `n = 2\nu` for some `\nu : ShiftedIndex m` iff `n \equiv m - 1 \pmod 2`. -/
theorem exists_twoMul_iff_mod {m : ℕ} (n : ℤ) :
    (∃ ν : ShiftedIndex m, n = ν.twoMul) ↔ (n - ((m : ℤ) - 1)) % 2 = 0 :=
  ⟨fun ⟨_, h⟩ ↦ by subst h; simp only [twoMul_def]; omega,
    fun h ↦ ⟨⟨(n - ((m : ℤ) - 1)) / 2⟩, by simp only [twoMul_def]; omega⟩⟩
/-- `n = 2\nu + 1` for some `\nu : ShiftedIndex m` iff `n \equiv m \pmod 2`. -/
theorem exists_twoMul_add_one_iff_mod {m : ℕ} (n : ℤ) :
    (∃ ν : ShiftedIndex m, n = ν.twoMul + 1) ↔ (n - (m : ℤ)) % 2 = 0 :=
  ⟨fun ⟨_, h⟩ ↦ by subst h; simp only [twoMul_def]; omega,
    fun h ↦ ⟨⟨(n - (m : ℤ)) / 2⟩, by simp only [twoMul_def]; omega⟩⟩
/-- Every integer `n` is uniquely `2\nu` or uniquely `2\nu + 1` for `\nu : ShiftedIndex m`. -/
theorem existsUnique_twoMul_or_twoMul_add_one (m : ℕ) (n : ℤ) :
    (∃! ν : ShiftedIndex m, n = ν.twoMul) ∨ (∃! ν : ShiftedIndex m, n = ν.twoMul + 1) := by
  rcases h : (degreeSumEquiv m).symm n with ν | ν
  · left; have h' := (degreeSumEquiv m).apply_symm_apply n; rw [h, degreeSumEquiv_inl] at h'
    exact ⟨ν, h'.symm, fun _ _ ↦ twoMul_injective (by omega)⟩
  · right; have h' := (degreeSumEquiv m).apply_symm_apply n; rw [h, degreeSumEquiv_inr] at h'
    exact ⟨ν, h'.symm, fun _ _ ↦ twoMul_injective (by omega)⟩

end DegreeParity
end ShiftedIndex

/-! ### Standard Basis Vectors, Pairings, and Zero-Sum Lattice -/

/-- Standard integer basis vector `e_i \in \mathbb{Z}^m`. -/
def stdBasisInt (m : ℕ) (i : Fin m) : Fin m → ℤ := Pi.single i 1
/-- Standard real basis vector `e_i \in \mathbb{R}^m`. -/
noncomputable def stdBasisReal (m : ℕ) (i : Fin m) : Fin m → ℝ := Pi.single i 1
lemma stdBasisInt_def (m : ℕ) (i : Fin m) : stdBasisInt m i = Pi.single i 1 := by rfl
lemma stdBasisReal_def (m : ℕ) (i : Fin m) : stdBasisReal m i = Pi.single i 1 := by rfl
@[simp, grind =] lemma stdBasisInt_apply (m : ℕ) (i j : Fin m) :
    stdBasisInt m i j = if j = i then 1 else 0 := by simp [stdBasisInt_def, Pi.single_apply]
@[simp, grind =] lemma stdBasisReal_apply (m : ℕ) (i j : Fin m) :
    stdBasisReal m i j = if j = i then 1 else 0 := by simp [stdBasisReal_def, Pi.single_apply]
@[grind =] lemma cast_stdBasisInt_apply (m : ℕ) (i j : Fin m) :
    (stdBasisInt m i j : ℝ) = stdBasisReal m i j := by simp [stdBasisInt_apply, stdBasisReal_apply]

/-- Coordinate-sum homomorphism `\zeta_k = \sum_{i = 1}^m k_i` on `\mathbb{Z}^m`. -/
def zetaVec {m : ℕ} : (Fin m → ℤ) →+ ℤ where
  toFun k := ∑ i : Fin m, k i
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]
lemma zetaVec_def {m : ℕ} (k : Fin m → ℤ) : zetaVec k = ∑ i : Fin m, k i := by rfl
lemma zetaVec_apply {m : ℕ} (k : Fin m → ℤ) : zetaVec k = ∑ i : Fin m, k i := by rfl
@[simp, grind =] lemma zetaVec_stdBasisInt {m : ℕ} (i : Fin m) :
    zetaVec (stdBasisInt m i) = 1 := by simp [zetaVec_def, stdBasisInt_def]

/-- Standard bilinear pairing `\langle \kappa, k \rangle = \sum_{i = 1}^m \kappa_i k_i`. -/
noncomputable def dotIntReal {m : ℕ} (κ : Fin m → ℝ) (k : Fin m → ℤ) : ℝ :=
  ∑ i : Fin m, κ i * (k i : ℝ)
lemma dotIntReal_def {m : ℕ} (κ : Fin m → ℝ) (k : Fin m → ℤ) :
    dotIntReal κ k = ∑ i : Fin m, κ i * (k i : ℝ) := by rfl
@[simp, grind =] lemma dotIntReal_zero_right {m : ℕ} (κ : Fin m → ℝ) : dotIntReal κ 0 = 0 := by
  simp [dotIntReal_def]
@[simp, grind =] lemma dotIntReal_add_right {m : ℕ} (κ : Fin m → ℝ) (k₁ k₂ : Fin m → ℤ) :
    dotIntReal κ (k₁ + k₂) = dotIntReal κ k₁ + dotIntReal κ k₂ := by
  simp only [dotIntReal_def, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
@[simp, grind =] lemma dotIntReal_sub_right {m : ℕ} (κ : Fin m → ℝ) (k₁ k₂ : Fin m → ℤ) :
    dotIntReal κ (k₁ - k₂) = dotIntReal κ k₁ - dotIntReal κ k₂ := by
  simp only [dotIntReal_def, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
@[simp, grind =] lemma dotIntReal_neg_right {m : ℕ} (κ : Fin m → ℝ) (k : Fin m → ℤ) :
    dotIntReal κ (-k) = -dotIntReal κ k := by
  simp only [dotIntReal_def, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
@[grind =] lemma dotIntReal_zsmul_right {m : ℕ} (κ : Fin m → ℝ) (c : ℤ) (k : Fin m → ℤ) :
    dotIntReal κ (c • k) = (c : ℝ) * dotIntReal κ k := by
  simp only [dotIntReal_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change κ i * ((c * k i : ℤ) : ℝ) = (c : ℝ) * (κ i * (k i : ℝ)); push_cast; ring
@[simp, grind =] lemma dotIntReal_stdBasisInt {m : ℕ} (κ : Fin m → ℝ) (i : Fin m) :
    dotIntReal κ (stdBasisInt m i) = κ i := by simp [dotIntReal_def, stdBasisInt_apply]
lemma dotIntReal_const_left {m : ℕ} (c : ℝ) (k : Fin m → ℤ) :
    dotIntReal (fun _ ↦ c) k = c * (zetaVec k : ℝ) := by
  simp [dotIntReal_def, zetaVec_def, Finset.mul_sum]

/-- Inverse-frequency vector `(1 / \varpi_1, \dots, 1 / \varpi_m) \in \mathbb{R}^m`. -/
noncomputable def invFreqVec {m : ℕ} (ϖ : Fin m → ℝ) : Fin m → ℝ := fun i ↦ (ϖ i)⁻¹
lemma invFreqVec_def {m : ℕ} (ϖ : Fin m → ℝ) : invFreqVec ϖ = fun i ↦ (ϖ i)⁻¹ := by rfl
@[simp, grind =] lemma invFreqVec_apply {m : ℕ} (ϖ : Fin m → ℝ) (i : Fin m) :
    invFreqVec ϖ i = (ϖ i)⁻¹ := by rfl
lemma dotIntReal_invFreqVec_stdBasisInt {m : ℕ} (ϖ : Fin m → ℝ) (i : Fin m) :
    dotIntReal (invFreqVec ϖ) (stdBasisInt m i) = (ϖ i)⁻¹ := by simp

/-- Zero-sum subgroup `U = \{ k \in \mathbb{Z}^m \mid \zeta_k = 0 \}` preserving Floer degree. -/
def ZeroSumSubgroup (m : ℕ) : AddSubgroup (Fin m → ℤ) := (@zetaVec m).ker
@[simp, grind =] lemma mem_zeroSumSubgroup_iff {m : ℕ} {k : Fin m → ℤ} :
    k ∈ ZeroSumSubgroup m ↔ zetaVec k = 0 := Iff.rfl

private def zeroSumSuccAddEquiv (n : ℕ) : ZeroSumSubgroup (n + 1) ≃+ (Fin n → ℤ) where
  toFun u j := u.1 j.castSucc
  invFun v := ⟨Fin.snoc v (-∑ j : Fin n, v j),
    by simp [mem_zeroSumSubgroup_iff, zetaVec_def, Fin.sum_univ_castSucc]⟩
  left_inv u := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ by simp [Fin.snoc_castSucc]) i
    have hu : ∑ k : Fin (n + 1), u.1 k = 0 := u.2
    rw [Fin.sum_univ_castSucc] at hu; simp only [Fin.snoc_last]; omega
  right_inv v := by ext j; simp [Fin.snoc_castSucc]
  map_add' _ _ := rfl

/-- Additive isomorphism `U \simeq+ \mathbb{Z}^{m - 1}` for `1 \le m`. -/
def zeroSumSubgroupAddEquiv (m : ℕ) (hm : 1 ≤ m) :
    ZeroSumSubgroup m ≃+ (Fin (m - 1) → ℤ) :=
  match m, hm with | n + 1, _ => zeroSumSuccAddEquiv n
@[simp, grind =] lemma zeroSumSubgroupAddEquiv_apply {m : ℕ} (hm : 1 ≤ m)
    (u : ZeroSumSubgroup m) (j : Fin (m - 1)) :
    zeroSumSubgroupAddEquiv m hm u j = u.1 ⟨j.1, by omega⟩ := by
  cases m with | zero => omega | succ _ => rfl
/-- When `m = 1`, the zero-sum subgroup `U \subset \mathbb{Z}^1` is trivial. -/
instance instSubsingletonZeroSumSubgroupOne : Subsingleton (ZeroSumSubgroup 1) :=
  (zeroSumSuccAddEquiv 0).toEquiv.subsingleton

/-! ### Ordered Integer-Multiple Period Spectrum `(\Omega_\nu, \iota, \mu)` -/

/-- Ordered integer-multiple period spectrum `(\Omega_\nu, \iota, \mu)` for `\varpi`, together with
a bijection `posEnumEquiv` enumerating `\{1, \dots, m\} \times \mathbb{N}_+` along the positive ray
`\nu = \frac{m - 1}{2} + \ell`. -/
structure MultiOscillatorSpectrum {m : ℕ} (ϖ : Fin m → ℝ) where
  /-- Nondecreasing period sequence `\Omega_\nu` on `\mathbb{Z} + \frac{m - 1}{2}`. -/
  omegaSeq : ShiftedIndex m → ℝ
  /-- Coordinate index map `\iota : \mathbb{Z} + \frac{m - 1}{2} \to \{1, \dots, m\}`. -/
  coordIdx : ShiftedIndex m → Fin m
  /-- Signed multiplicity map `\mu : \mathbb{Z} + \frac{m - 1}{2} \to \mathbb{Z}`. -/
  mult : ShiftedIndex m → ℤ
  /-- Enumeration of oscillator coordinates and positive multiplicities on the positive ray. -/
  posEnumEquiv : ℕ+ ≃ Fin m × ℕ+
  /-- `\Omega_\nu` is nondecreasing in `\nu`. -/
  monotone_omegaSeq : Monotone omegaSeq
  /-- `\Omega_{-(m - 1)/2} = 0`. -/
  omegaSeq_negHalfDim : omegaSeq (ShiftedIndex.negHalfDim m) = 0
  /-- `\Omega_{(m - 1)/2} = 0`. -/
  omegaSeq_posHalfDim : omegaSeq (ShiftedIndex.posHalfDim m) = 0
  /-- Odd symmetry `\Omega_{-\nu} = -\Omega_\nu`. -/
  omegaSeq_neg : ∀ ν, omegaSeq (-ν) = -omegaSeq ν
  /-- Period representation `\Omega_\nu = \mu(\nu) / \varpi_{\iota(\nu)}`. -/
  omegaSeq_eq_mult : ∀ ν, omegaSeq ν = (mult ν : ℝ) / ϖ (coordIdx ν)
  /-- Even symmetry `\iota(-\nu) = \iota(\nu)` of the coordinate index map. -/
  coordIdx_neg : ∀ ν, coordIdx (-ν) = coordIdx ν
  /-- Odd symmetry `\mu(-\nu) = -\mu(\nu)` of the multiplicity map. -/
  mult_neg : ∀ ν, mult (-ν) = -mult ν
  /-- Positive-ray coordinate identification `\iota(\frac{m - 1}{2} + \ell)`. -/
  coordIdx_pos_shift :
    ∀ ℓ : ℕ+, coordIdx ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)) = (posEnumEquiv ℓ).1
  /-- Positive-ray multiplicity identification `\mu(\frac{m - 1}{2} + \ell)`. -/
  mult_pos_shift :
    ∀ ℓ : ℕ+, mult ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)) = ((posEnumEquiv ℓ).2 : ℤ)

namespace MultiOscillatorSpectrum

section BasicAPI

variable {m : ℕ} {ϖ : Fin m → ℝ} (S : MultiOscillatorSpectrum ϖ)

attribute [simp, grind =] omegaSeq_negHalfDim omegaSeq_posHalfDim omegaSeq_neg
  coordIdx_neg mult_neg coordIdx_pos_shift mult_pos_shift

/-- Any inhabited `MultiOscillatorSpectrum` witnesses `m \ne 0`. -/
lemma neZero (S : MultiOscillatorSpectrum ϖ) : NeZero m :=
  ⟨Nat.ne_of_gt (S.coordIdx (ShiftedIndex.posHalfDim m)).pos⟩

/-- Standard integer basis map `\varepsilon(\nu) = e_{\iota(\nu)} \in \mathbb{Z}^m`. -/
def basisMap (ν : ShiftedIndex m) : Fin m → ℤ := stdBasisInt m (S.coordIdx ν)

lemma basisMap_def (ν : ShiftedIndex m) : S.basisMap ν = stdBasisInt m (S.coordIdx ν) := by rfl
@[simp, grind =] lemma basisMap_apply (ν : ShiftedIndex m) (i : Fin m) :
    S.basisMap ν i = if i = S.coordIdx ν then 1 else 0 := by simp [basisMap_def]
@[simp, grind =] lemma basisMap_neg (ν : ShiftedIndex m) : S.basisMap (-ν) = S.basisMap ν := by
  simp [basisMap_def]
@[simp, grind =] lemma zetaVec_basisMap (ν : ShiftedIndex m) : zetaVec (S.basisMap ν) = 1 := by
  simp [basisMap_def]
@[simp, grind =] lemma dotIntReal_basisMap (κ : Fin m → ℝ) (ν : ShiftedIndex m) :
    dotIntReal κ (S.basisMap ν) = κ (S.coordIdx ν) := by simp [basisMap_def]

/-- Pairing form `\Omega_\nu = \mu(\nu) \langle \varpi^{-1}, \varepsilon(\nu) \rangle`. -/
theorem omegaSeq_eq_basisMap_pairing (ν : ShiftedIndex m) :
    S.omegaSeq ν = (S.mult ν : ℝ) * dotIntReal (invFreqVec ϖ) (S.basisMap ν) := by
  rw [S.omegaSeq_eq_mult ν, dotIntReal_basisMap, invFreqVec_apply, div_eq_mul_inv]

lemma coordIdx_mult_pos_shift (ℓ : ℕ+) :
    (S.coordIdx ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)),
      S.mult ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ))) =
      ((S.posEnumEquiv ℓ).1, ((S.posEnumEquiv ℓ).2 : ℤ)) := by simp
lemma omegaSeq_pos_shift (ℓ : ℕ+) :
    S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)) =
      ((S.posEnumEquiv ℓ).2 : ℝ) / ϖ (S.posEnumEquiv ℓ).1 := by
  rw [S.omegaSeq_eq_mult, S.coordIdx_pos_shift, S.mult_pos_shift]; norm_cast

/-- `\Omega_\nu = 0` for all `-\frac{m - 1}{2} \le \nu \le \frac{m - 1}{2}`. -/
theorem omegaSeq_eq_zero_of_mem_Icc {ν : ShiftedIndex m}
    (h₁ : ShiftedIndex.negHalfDim m ≤ ν) (h₂ : ν ≤ ShiftedIndex.posHalfDim m) :
    S.omegaSeq ν = 0 :=
  le_antisymm (by simpa [S.omegaSeq_posHalfDim] using S.monotone_omegaSeq h₂)
    (by simpa [S.omegaSeq_negHalfDim] using S.monotone_omegaSeq h₁)

/-- `\mu(\nu) = 0` for all `-\frac{m - 1}{2} \le \nu \le \frac{m - 1}{2}` when `\varpi > 0`. -/
theorem mult_eq_zero_of_mem_Icc (hϖ : ∀ i, 0 < ϖ i) {ν : ShiftedIndex m}
    (h₁ : ShiftedIndex.negHalfDim m ≤ ν) (h₂ : ν ≤ ShiftedIndex.posHalfDim m) :
    S.mult ν = 0 := by
  have h0 := S.omegaSeq_eq_zero_of_mem_Icc h₁ h₂; rw [S.omegaSeq_eq_mult] at h0
  exact_mod_cast (div_eq_zero_iff.mp h0).resolve_right (hϖ (S.coordIdx ν)).ne'

lemma mult_pos_of_posHalfDim_lt {ν : ShiftedIndex m} (hν : ShiftedIndex.posHalfDim m < ν) :
    0 < S.mult ν := by
  rcases ShiftedIndex.posHalfDim_lt_iff_exists_pnat.mp hν with ⟨ℓ, rfl⟩
  rw [S.mult_pos_shift]; exact_mod_cast (S.posEnumEquiv ℓ).2.pos
lemma mult_neg_of_lt_negHalfDim {ν : ShiftedIndex m} (hν : ν < ShiftedIndex.negHalfDim m) :
    S.mult ν < 0 := by
  have hm := S.mult_pos_of_posHalfDim_lt (ShiftedIndex.lt_negHalfDim_iff.mp hν)
  rw [S.mult_neg] at hm; omega
lemma omegaSeq_pos_of_posHalfDim_lt (hϖ : ∀ i, 0 < ϖ i) {ν : ShiftedIndex m}
    (hν : ShiftedIndex.posHalfDim m < ν) : 0 < S.omegaSeq ν := by
  rw [S.omegaSeq_eq_mult]
  exact div_pos (by exact_mod_cast S.mult_pos_of_posHalfDim_lt hν) (hϖ (S.coordIdx ν))
lemma omegaSeq_neg_of_lt_negHalfDim (hϖ : ∀ i, 0 < ϖ i) {ν : ShiftedIndex m}
    (hν : ν < ShiftedIndex.negHalfDim m) : S.omegaSeq ν < 0 := by
  have h := S.omegaSeq_pos_of_posHalfDim_lt hϖ (ShiftedIndex.lt_negHalfDim_iff.mp hν)
  rw [S.omegaSeq_neg] at h; linarith
lemma omegaSeq_nonneg_of_posHalfDim_le {ν : ShiftedIndex m}
    (hν : ShiftedIndex.posHalfDim m ≤ ν) : 0 ≤ S.omegaSeq ν := by
  simpa [S.omegaSeq_posHalfDim] using S.monotone_omegaSeq hν

/-- Action `\mathfrak{A}^E_\kappa(u^\pm_{\nu, k}) = \langle \kappa, k \rangle + E \Omega_\nu` of a
generator `u^\pm_{\nu, k}`. -/
noncomputable def genAction (E : ℝ) (κ : Fin m → ℝ) (ν : ShiftedIndex m) (k : Fin m → ℤ) : ℝ :=
  dotIntReal κ k + E * S.omegaSeq ν
lemma genAction_def (E : ℝ) (κ : Fin m → ℝ) (ν : ShiftedIndex m) (k : Fin m → ℤ) :
    S.genAction E κ ν k = dotIntReal κ k + E * S.omegaSeq ν := by rfl
@[simp, grind =] lemma genAction_apply (E : ℝ) (κ : Fin m → ℝ) (ν : ShiftedIndex m)
    (k : Fin m → ℤ) : S.genAction E κ ν k = dotIntReal κ k + E * S.omegaSeq ν := by rfl

end BasicAPI

/-! ### Canonical Spectrum Construction for Arbitrary Positive Frequencies -/

private def pairBoxFinset (m N : ℕ) : Finset (Fin m × ℕ+) :=
  Finset.univ.biUnion fun i : Fin m ↦
    (Finset.range N).map ⟨fun r ↦ (i, ⟨r + 1, Nat.succ_pos r⟩), fun r₁ r₂ hr ↦ by
      have h' := congrArg (fun z : Fin m × ℕ+ ↦ (z.2 : ℕ)) hr
      change r₁ + 1 = r₂ + 1 at h'; omega⟩

private lemma mem_pairBoxFinset {m N : ℕ} {p : Fin m × ℕ+} :
    p ∈ pairBoxFinset m N ↔ (p.2 : ℕ) ≤ N := by
  simp only [pairBoxFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
    Finset.mem_range]
  refine ⟨fun ⟨_, r, _, h⟩ ↦ by subst h; change r + 1 ≤ N; omega, fun hp ↦ ?_⟩
  rcases p with ⟨i, k⟩; dsimp at hp
  exact ⟨i, (k : ℕ) - 1, by have := k.pos; omega,
    Prod.ext rfl (PNat.eq (by have := k.pos; change (k : ℕ) - 1 + 1 = (k : ℕ); omega))⟩

section CanonicalConstruction

@[ext] private structure PosPeriodNode {m : ℕ} (ϖ : Fin m → ℝ) where pair : Fin m × ℕ+

private noncomputable def posPeriodEmbed {m : ℕ} (ϖ : Fin m → ℝ)
    (x : PosPeriodNode ϖ) : ℝ ×ₗ (Fin m ×ₗ ℕ+) :=
  toLex (((x.pair.2 : ℝ) / ϖ x.pair.1), toLex x.pair)

private noncomputable instance instLinearOrderPosPeriodNode {m : ℕ} (ϖ : Fin m → ℝ) :
    LinearOrder (PosPeriodNode ϖ) :=
  LinearOrder.lift' (posPeriodEmbed ϖ) fun _ _ h ↦ PosPeriodNode.ext
    (by simpa [posPeriodEmbed] using congrArg (fun z ↦ ofLex (ofLex z).2) h)

private lemma posPeriodNode_val_mono {m : ℕ} {ϖ : Fin m → ℝ} {x y : PosPeriodNode ϖ}
    (h : x ≤ y) : (x.pair.2 : ℝ) / ϖ x.pair.1 ≤ (y.pair.2 : ℝ) / ϖ y.pair.1 :=
  (Prod.Lex.le_iff.mp (show posPeriodEmbed ϖ x ≤ posPeriodEmbed ϖ y from h)).elim
    LT.lt.le fun h' ↦ h'.1.le

private noncomputable def strictLowerNodeFinset {m : ℕ} (ϖ : Fin m → ℝ)
    (x : PosPeriodNode ϖ) : Finset (PosPeriodNode ϖ) := by
  classical
  let N : ℕ := Finset.univ.sup fun i : Fin m ↦ ⌊((x.pair.2 : ℝ) / ϖ x.pair.1) * ϖ i⌋₊
  exact ((pairBoxFinset m N).map
    ⟨PosPeriodNode.mk, fun _ _ h ↦ congrArg PosPeriodNode.pair h⟩).filter (· < x)

private lemma mem_strictLowerNodeFinset {m : ℕ} {ϖ : Fin m → ℝ} (hϖ : ∀ i, 0 < ϖ i)
    {x y : PosPeriodNode ϖ} : y ∈ strictLowerNodeFinset ϖ x ↔ y < x := by
  classical
  dsimp [strictLowerNodeFinset]; rw [Finset.mem_filter, Finset.mem_map]
  refine ⟨fun h ↦ h.2, fun hyx ↦ ⟨⟨y.pair, mem_pairBoxFinset.mpr ?_, rfl⟩, hyx⟩⟩
  have hmul := (div_le_iff₀ (hϖ y.pair.1)).mp (posPeriodNode_val_mono hyx.le)
  exact (Nat.le_floor (by exact_mod_cast hmul)).trans
    (Finset.le_sup (f := fun i : Fin m ↦ ⌊((x.pair.2 : ℝ) / ϖ x.pair.1) * ϖ i⌋₊)
      (Finset.mem_univ y.pair.1))

private noncomputable def nodeRank {m : ℕ} (ϖ : Fin m → ℝ) (x : PosPeriodNode ϖ) : ℕ :=
  (strictLowerNodeFinset ϖ x).card

private lemma nodeRank_strictMono {m : ℕ} {ϖ : Fin m → ℝ} (hϖ : ∀ i, 0 < ϖ i) :
    StrictMono (nodeRank ϖ) := fun x y hxy ↦ by
  classical
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz ↦
    (mem_strictLowerNodeFinset hϖ).mpr (((mem_strictLowerNodeFinset hϖ).mp hz).trans hxy)).mpr
      ⟨x, (mem_strictLowerNodeFinset hϖ).mpr hxy,
        fun hx ↦ lt_irrefl x ((mem_strictLowerNodeFinset hϖ).mp hx)⟩)

private lemma nodeRank_surjective {m : ℕ} [NeZero m] {ϖ : Fin m → ℝ} (hϖ : ∀ i, 0 < ϖ i) :
    Function.Surjective (nodeRank ϖ) := by
  classical
  intro n
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  let S : Finset (PosPeriodNode ϖ) := (Finset.range (n + 1)).map
    ⟨fun r ↦ ⟨(i₀, ⟨r + 1, Nat.succ_pos r⟩)⟩, fun r₁ r₂ hr ↦ by
      have h' := congrArg (fun z : PosPeriodNode ϖ ↦ (z.pair.2 : ℕ)) hr
      change r₁ + 1 = r₂ + 1 at h'; omega⟩
  have hSne : S.Nonempty := ⟨⟨(i₀, 1)⟩, by
    simp only [S, Finset.mem_map, Finset.mem_range]; exact ⟨0, Nat.succ_pos n, rfl⟩⟩
  let xmax := S.max' hSne
  have hn_le_xmax : n ≤ nodeRank ϖ xmax := by
    have hc := Finset.card_le_card (s := S.erase xmax) (t := strictLowerNodeFinset ϖ xmax)
      fun z hz ↦ (mem_strictLowerNodeFinset hϖ).mpr
        (lt_of_le_of_ne (Finset.le_max' S z (Finset.mem_erase.mp hz).2) (Finset.mem_erase.mp hz).1)
    have hcardS : S.card = n + 1 := by simp [S]
    rw [Finset.card_erase_of_mem (Finset.max'_mem S hSne), hcardS] at hc
    simpa [nodeRank] using hc
  let Cand := (insert xmax (strictLowerNodeFinset ϖ xmax)).filter fun z ↦ n ≤ nodeRank ϖ z
  have hCand_ne : Cand.Nonempty :=
    ⟨xmax, Finset.mem_filter.mpr ⟨Finset.mem_insert_self xmax _, hn_le_xmax⟩⟩
  let xstar := Cand.min' hCand_ne
  have hxstar_mem : xstar ∈ Cand := Finset.min'_mem Cand hCand_ne
  refine ⟨xstar, le_antisymm ?_ (Finset.mem_filter.mp hxstar_mem).2⟩
  by_contra hlt; push Not at hlt
  have hlow_ne : (strictLowerNodeFinset ϖ xstar).Nonempty :=
    Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le n) hlt)
  let qstar := (strictLowerNodeFinset ϖ xstar).max' hlow_ne
  have hq_lt : qstar < xstar := (mem_strictLowerNodeFinset hϖ).mp (Finset.max'_mem _ hlow_ne)
  have hdecomp : strictLowerNodeFinset ϖ xstar = insert qstar (strictLowerNodeFinset ϖ qstar) := by
    ext z; simp only [Finset.mem_insert, mem_strictLowerNodeFinset hϖ]
    exact ⟨fun hz ↦ eq_or_lt_of_le (Finset.le_max' _ z ((mem_strictLowerNodeFinset hϖ).mpr hz)),
      fun h ↦ h.elim (fun heq ↦ heq ▸ hq_lt) (fun hz ↦ hz.trans hq_lt)⟩
  have hrank_succ : nodeRank ϖ xstar = nodeRank ϖ qstar + 1 := by
    dsimp [nodeRank]; rw [hdecomp, Finset.card_insert_of_notMem
      (fun h ↦ lt_irrefl qstar ((mem_strictLowerNodeFinset hϖ).mp h))]
  have hx_le : xstar ≤ xmax :=
    (Finset.mem_insert.mp (Finset.mem_filter.mp hxstar_mem).1).elim Eq.le
      fun hxlt ↦ ((mem_strictLowerNodeFinset hϖ).mp hxlt).le
  exact not_le_of_gt hq_lt (Finset.min'_le Cand qstar (Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem ((mem_strictLowerNodeFinset hϖ).mpr (hq_lt.trans_le hx_le)),
      by omega⟩))

private noncomputable def canonicalPosEnumEquiv {m : ℕ} [NeZero m] {ϖ : Fin m → ℝ}
    (hϖ : ∀ i, 0 < ϖ i) : ℕ+ ≃ Fin m × ℕ+ :=
  let iso : PosPeriodNode ϖ ≃o ℕ :=
    { Equiv.ofBijective (nodeRank ϖ) ⟨(nodeRank_strictMono hϖ).injective, nodeRank_surjective hϖ⟩
      with map_rel_iff' := (nodeRank_strictMono hϖ).le_iff_le }
  { toFun ℓ := (iso.symm ((ℓ : ℕ) - 1)).pair
    invFun p := ⟨iso ⟨p⟩ + 1, Nat.succ_pos _⟩
    left_inv ℓ := PNat.eq (by
      change iso (iso.symm ((ℓ : ℕ) - 1)) + 1 = (ℓ : ℕ)
      rw [iso.apply_symm_apply]; have := ℓ.pos; omega)
    right_inv p := by
      change (iso.symm ((iso ⟨p⟩ + 1) - 1)).pair = p
      rw [Nat.add_sub_cancel, iso.symm_apply_apply] }

private lemma canonicalPosEnumEquiv_val_mono {m : ℕ} [NeZero m] {ϖ : Fin m → ℝ}
    (hϖ : ∀ i, 0 < ϖ i) {ℓ₁ ℓ₂ : ℕ+} (h : ℓ₁ ≤ ℓ₂) :
    ((canonicalPosEnumEquiv hϖ ℓ₁).2 : ℝ) / ϖ (canonicalPosEnumEquiv hϖ ℓ₁).1 ≤
      ((canonicalPosEnumEquiv hϖ ℓ₂).2 : ℝ) / ϖ (canonicalPosEnumEquiv hϖ ℓ₂).1 := by
  let iso : PosPeriodNode ϖ ≃o ℕ :=
    { Equiv.ofBijective (nodeRank ϖ) ⟨(nodeRank_strictMono hϖ).injective, nodeRank_surjective hϖ⟩
      with map_rel_iff' := (nodeRank_strictMono hϖ).le_iff_le }
  exact posPeriodNode_val_mono (iso.symm.monotone (Nat.sub_le_sub_right h 1))

private lemma canonicalPosEnumEquiv_val_pos {m : ℕ} [NeZero m] {ϖ : Fin m → ℝ}
    (hϖ : ∀ i, 0 < ϖ i) (ℓ : ℕ+) :
    0 < ((canonicalPosEnumEquiv hϖ ℓ).2 : ℝ) / ϖ (canonicalPosEnumEquiv hϖ ℓ).1 :=
  div_pos (by exact_mod_cast (canonicalPosEnumEquiv hϖ ℓ).2.pos)
    (hϖ (canonicalPosEnumEquiv hϖ ℓ).1)

private def intToPNat (k : ℤ) : ℕ+ :=
  ⟨max k.toNat 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩

private noncomputable def canonicalCoordIdx {m : ℕ} [NeZero m] {ϖ : Fin m → ℝ}
    (hϖ : ∀ i, 0 < ϖ i) (ν : ShiftedIndex m) : Fin m :=
  if 0 < ν.offset then (canonicalPosEnumEquiv hϖ (intToPNat ν.offset)).1
  else if 0 < (-ν).offset then (canonicalPosEnumEquiv hϖ (intToPNat (-ν).offset)).1
  else ⟨0, NeZero.pos m⟩

private noncomputable def canonicalMult {m : ℕ} [NeZero m] {ϖ : Fin m → ℝ}
    (hϖ : ∀ i, 0 < ϖ i) (ν : ShiftedIndex m) : ℤ :=
  if 0 < ν.offset then ((canonicalPosEnumEquiv hϖ (intToPNat ν.offset)).2 : ℤ)
  else if 0 < (-ν).offset then -((canonicalPosEnumEquiv hϖ (intToPNat (-ν).offset)).2 : ℤ)
  else 0

private lemma not_both_offset_pos {m : ℕ} [NeZero m] {ν : ShiftedIndex m}
    (h₁ : 0 < ν.offset) (h₂ : 0 < (-ν).offset) : False := by
  have hm : 1 ≤ m := Nat.succ_le_of_lt (NeZero.pos m)
  rw [ShiftedIndex.offset_neg] at h₂; omega

private lemma canonicalCoordIdx_neg_aux {m : ℕ} [NeZero m] {ϖ : Fin m → ℝ}
    (hϖ : ∀ i, 0 < ϖ i) (ν : ShiftedIndex m) :
    canonicalCoordIdx hϖ (-ν) = canonicalCoordIdx hϖ ν := by
  unfold canonicalCoordIdx; rw [neg_neg]
  by_cases h₁ : 0 < ν.offset
  · have h₂ : ¬ 0 < (-ν).offset := fun h ↦ not_both_offset_pos h₁ h
    split_ifs; rfl
  · by_cases h₂ : 0 < (-ν).offset <;> (split_ifs; rfl)

private lemma canonicalMult_neg_aux {m : ℕ} [NeZero m] {ϖ : Fin m → ℝ}
    (hϖ : ∀ i, 0 < ϖ i) (ν : ShiftedIndex m) :
    canonicalMult hϖ (-ν) = -canonicalMult hϖ ν := by
  unfold canonicalMult; rw [neg_neg]
  by_cases h₁ : 0 < ν.offset
  · have h₂ : ¬ 0 < (-ν).offset := fun h ↦ not_both_offset_pos h₁ h
    split_ifs; rfl
  · by_cases h₂ : 0 < (-ν).offset <;> (split_ifs; simp)

end CanonicalConstruction

/-- Canonical ordered integer-multiple period spectrum `(\Omega_\nu, \iota, \mu)` for any `m \ge 1`
and positive frequency vector `\varpi \in (0, \infty)^m`. -/
noncomputable def canonicalSpectrum {m : ℕ} [NeZero m] {ϖ : Fin m → ℝ}
    (hϖ : ∀ i, 0 < ϖ i) : MultiOscillatorSpectrum ϖ where
  omegaSeq ν := (canonicalMult hϖ ν : ℝ) / ϖ (canonicalCoordIdx hϖ ν)
  coordIdx := canonicalCoordIdx hϖ
  mult := canonicalMult hϖ
  posEnumEquiv := canonicalPosEnumEquiv hϖ
  monotone_omegaSeq := by
    intro ν₁ ν₂ hle; dsimp only
    have hle_off : ν₁.offset ≤ ν₂.offset := hle
    have hm : 1 ≤ m := Nat.succ_le_of_lt (NeZero.pos m)
    by_cases h₁pos : 0 < ν₁.offset
    · have h₂pos : 0 < ν₂.offset := by omega
      unfold canonicalMult canonicalCoordIdx; split_ifs
      exact_mod_cast canonicalPosEnumEquiv_val_mono hϖ
        (show intToPNat ν₁.offset ≤ intToPNat ν₂.offset by
          change max ν₁.offset.toNat 1 ≤ max ν₂.offset.toNat 1; omega)
    · by_cases h₁neg : 0 < (-ν₁).offset
      · by_cases h₂pos : 0 < ν₂.offset
        · unfold canonicalMult canonicalCoordIdx; split_ifs; rw [Int.cast_neg, neg_div]
          have hv₁ := canonicalPosEnumEquiv_val_pos hϖ (intToPNat (-ν₁).offset)
          have hv₂ := canonicalPosEnumEquiv_val_pos hϖ (intToPNat ν₂.offset)
          norm_cast at hv₁ hv₂ ⊢; linarith
        · by_cases h₂neg : 0 < (-ν₂).offset
          · unfold canonicalMult canonicalCoordIdx; split_ifs
            rw [Int.cast_neg, neg_div, Int.cast_neg, neg_div]
            have hmono := canonicalPosEnumEquiv_val_mono hϖ
              (show intToPNat (-ν₂).offset ≤ intToPNat (-ν₁).offset by
                change max (-ν₂).offset.toNat 1 ≤ max (-ν₁).offset.toNat 1
                simp only [ShiftedIndex.offset_neg] at h₁neg h₂neg ⊢; omega)
            norm_cast at hmono ⊢; linarith
          · unfold canonicalMult canonicalCoordIdx; split_ifs
            rw [Int.cast_neg, neg_div, Int.cast_zero, zero_div]
            have hv₁ := canonicalPosEnumEquiv_val_pos hϖ (intToPNat (-ν₁).offset)
            norm_cast at hv₁ ⊢; linarith
      · by_cases h₂pos : 0 < ν₂.offset
        · unfold canonicalMult canonicalCoordIdx; split_ifs; rw [Int.cast_zero, zero_div]
          exact_mod_cast (canonicalPosEnumEquiv_val_pos hϖ (intToPNat ν₂.offset)).le
        · have h₂neg : ¬ 0 < (-ν₂).offset := by
            simp only [ShiftedIndex.offset_neg] at h₁neg ⊢; omega
          unfold canonicalMult canonicalCoordIdx; split_ifs; simp
  omegaSeq_negHalfDim := by
    have hm : 1 ≤ m := Nat.succ_le_of_lt (NeZero.pos m)
    have h₁ : ¬ 0 < (ShiftedIndex.negHalfDim m).offset := by simp; omega
    have h₂ : ¬ 0 < (-ShiftedIndex.negHalfDim m).offset := by simp
    unfold canonicalMult; split_ifs; simp
  omegaSeq_posHalfDim := by
    have hm : 1 ≤ m := Nat.succ_le_of_lt (NeZero.pos m)
    have h₁ : ¬ 0 < (ShiftedIndex.posHalfDim m).offset := by simp
    have h₂ : ¬ 0 < (-ShiftedIndex.posHalfDim m).offset := by simp; omega
    unfold canonicalMult; split_ifs; simp
  omegaSeq_neg ν := by
    rw [canonicalCoordIdx_neg_aux hϖ ν, canonicalMult_neg_aux hϖ ν, Int.cast_neg, neg_div]
  omegaSeq_eq_mult _ := rfl
  coordIdx_neg := canonicalCoordIdx_neg_aux hϖ
  mult_neg := canonicalMult_neg_aux hϖ
  coordIdx_pos_shift ℓ := by
    have h₁ : 0 < ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)).offset := by simp
    have hint : intToPNat ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)).offset = ℓ :=
      PNat.eq (by simp [intToPNat, Nat.max_eq_left (Nat.succ_le_of_lt ℓ.pos)])
    unfold canonicalCoordIdx; split_ifs; rw [hint]
  mult_pos_shift ℓ := by
    have h₁ : 0 < ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)).offset := by simp
    have hint : intToPNat ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)).offset = ℓ :=
      PNat.eq (by simp [intToPNat, Nat.max_eq_left (Nat.succ_le_of_lt ℓ.pos)])
    unfold canonicalMult; split_ifs; rw [hint]

/-- Existence of an ordered multi-oscillator period spectrum for any `m \ge 1` and positive
frequencies `\varpi \in (0, \infty)^m`. -/
theorem nonempty_multiOscillatorSpectrum {m : ℕ} [NeZero m] {ϖ : Fin m → ℝ}
    (hϖ : ∀ i, 0 < ϖ i) : Nonempty (MultiOscillatorSpectrum ϖ) := ⟨canonicalSpectrum hϖ⟩

/-! ### Asymptotics and Uniqueness under Irrational Ratios -/

section AsymptoticsAndUniqueness

variable {m : ℕ} {ϖ : Fin m → ℝ} (S : MultiOscillatorSpectrum ϖ)

/-- Positive-ray multiplicities `\mu(\frac{m - 1}{2} + \ell)` tend to `+\infty`. -/
theorem tendsto_mult_pos_shift_atTop :
    Filter.Tendsto (fun ℓ : ℕ ↦ S.mult ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro K
  let F : Finset ℕ+ := (pairBoxFinset m K.toNat).map S.posEnumEquiv.symm.toEmbedding
  refine ⟨F.sup (fun x : ℕ+ ↦ (x : ℕ)) + 1, fun ℓ hℓ ↦ ?_⟩
  let ℓp : ℕ+ := ⟨ℓ, by omega⟩
  have hnot : ℓp ∉ F := fun hm ↦ by
    have hs : ℓ ≤ F.sup (fun x : ℕ+ ↦ (x : ℕ)) := Finset.le_sup (f := fun x : ℕ+ ↦ (x : ℕ)) hm
    omega
  have hp : S.posEnumEquiv ℓp ∉ pairBoxFinset m K.toNat := fun h ↦
    hnot (Finset.mem_map.mpr ⟨S.posEnumEquiv ℓp, h, S.posEnumEquiv.symm_apply_apply ℓp⟩)
  rw [mem_pairBoxFinset] at hp
  have hm := S.mult_pos_shift ℓp
  change S.mult ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)) = ((S.posEnumEquiv ℓp).2 : ℤ) at hm
  rw [hm]; omega

/-- Absolute multiplicities `|\mu(\frac{m - 1}{2} + \ell)|` tend to `+\infty`. -/
theorem tendsto_abs_mult_pos_shift_atTop :
    Filter.Tendsto (fun ℓ : ℕ ↦ |S.mult ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ))|)
      Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun _ ↦ le_abs_self _) S.tendsto_mult_pos_shift_atTop

/-- Positive-ray periods `\Omega_{\frac{m - 1}{2} + \ell}` tend to `+\infty`. -/
theorem tendsto_omegaSeq_pos_shift_atTop (hϖ : ∀ i, 0 < ϖ i) :
    Filter.Tendsto (fun ℓ : ℕ ↦ S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro B
  let B₀ : ℝ := max B 0
  let N : ℕ := Finset.univ.sup fun i : Fin m ↦ ⌊B₀ * ϖ i⌋₊
  let F : Finset ℕ+ := (pairBoxFinset m N).map S.posEnumEquiv.symm.toEmbedding
  let L : ℕ := F.sup (fun x : ℕ+ ↦ (x : ℕ)) + 1
  refine ⟨L, fun ℓ hℓ ↦ ?_⟩
  let Lp : ℕ+ := ⟨L, Nat.succ_pos _⟩
  have hnot : Lp ∉ F := fun hm ↦ by
    have hs : L ≤ F.sup (fun x : ℕ+ ↦ (x : ℕ)) := Finset.le_sup (f := fun x : ℕ+ ↦ (x : ℕ)) hm
    omega
  have hp : S.posEnumEquiv Lp ∉ pairBoxFinset m N := fun h ↦
    hnot (Finset.mem_map.mpr ⟨S.posEnumEquiv Lp, h, S.posEnumEquiv.symm_apply_apply Lp⟩)
  rw [mem_pairBoxFinset] at hp
  have hfl : ⌊B₀ * ϖ (S.posEnumEquiv Lp).1⌋₊ < ((S.posEnumEquiv Lp).2 : ℕ) :=
    lt_of_le_of_lt (Finset.le_sup (f := fun i : Fin m ↦ ⌊B₀ * ϖ i⌋₊)
      (Finset.mem_univ (S.posEnumEquiv Lp).1)) (Nat.lt_of_not_ge hp)
  have hB₀ : B₀ * ϖ (S.posEnumEquiv Lp).1 < ((S.posEnumEquiv Lp).2 : ℝ) := by
    by_contra hle; push Not at hle; exact (not_le_of_gt hfl) (Nat.le_floor hle)
  have hω := S.omegaSeq_pos_shift Lp
  change S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (L : ℤ)) =
    ((S.posEnumEquiv Lp).2 : ℝ) / ϖ (S.posEnumEquiv Lp).1 at hω
  have hB_L : B ≤ S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (L : ℤ)) := by
    rw [hω]; exact (le_max_left B 0).trans ((lt_div_iff₀ (hϖ (S.posEnumEquiv Lp).1)).mpr hB₀).le
  have hLℓ : (L : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ
  exact hB_L.trans (S.monotone_omegaSeq
    ((ShiftedIndex.shift_le_shift_iff (ν := ShiftedIndex.posHalfDim m)).mpr hLℓ))

/-- Under pairwise irrational frequency ratios, `\iota(\nu)` and `\mu(\nu)` on
`|\nu| > \frac{m - 1}{2}` are unique in `\Omega_\nu = \mu(\nu) / \varpi_{\iota(\nu)}`. -/
theorem coordIdx_and_mult_unique_of_irrational (hϖ : ∀ i, 0 < ϖ i)
    (hirr : ∀ i j : Fin m, i ≠ j → Irrational (ϖ i / ϖ j)) {ν : ShiftedIndex m}
    (hν : ShiftedIndex.posHalfDim m < ν ∨ ν < ShiftedIndex.negHalfDim m)
    {ι' : ShiftedIndex m → Fin m} {μ' : ShiftedIndex m → ℤ}
    (hΩ : S.omegaSeq ν = (μ' ν : ℝ) / ϖ (ι' ν)) :
    ι' ν = S.coordIdx ν ∧ μ' ν = S.mult ν := by
  have hmult_ne : S.mult ν ≠ 0 :=
    hν.elim (fun hp ↦ (S.mult_pos_of_posHalfDim_lt hp).ne')
      (fun hn ↦ (S.mult_neg_of_lt_negHalfDim hn).ne)
  have h_eq : (S.mult ν : ℝ) / ϖ (S.coordIdx ν) = (μ' ν : ℝ) / ϖ (ι' ν) := by
    rw [← S.omegaSeq_eq_mult ν, hΩ]
  have hi : ι' ν = S.coordIdx ν := by
    by_contra hne; apply hirr (ι' ν) (S.coordIdx ν) hne
    refine ⟨(μ' ν : ℚ) / (S.mult ν : ℚ), ?_⟩
    have h₁ : ϖ (S.coordIdx ν) ≠ 0 := (hϖ (S.coordIdx ν)).ne'
    have h₂ : ϖ (ι' ν) ≠ 0 := (hϖ (ι' ν)).ne'
    have hm_real : (S.mult ν : ℝ) ≠ 0 := by exact_mod_cast hmult_ne
    push_cast; field_simp [h₁, h₂] at h_eq; field_simp [h₁, hm_real]; linarith
  refine ⟨hi, ?_⟩; rw [hi] at h_eq
  have h₁ : ϖ (S.coordIdx ν) ≠ 0 := (hϖ (S.coordIdx ν)).ne'
  exact_mod_cast (by field_simp [h₁] at h_eq; linarith : (μ' ν : ℝ) = (S.mult ν : ℝ))

/-- Under pairwise irrational frequency ratios, `\Omega_{-\nu} = -\Omega_\nu` implies
`\iota'(-\nu) = \iota'(\nu)` and `\mu'(-\nu) = -\mu'(\nu)` on `|\nu| > \frac{m - 1}{2}`. -/
theorem ant3_of_ant1_of_irrational (hϖ : ∀ i, 0 < ϖ i)
    (hirr : ∀ i j : Fin m, i ≠ j → Irrational (ϖ i / ϖ j)) {ν : ShiftedIndex m}
    (hν : ShiftedIndex.posHalfDim m < ν ∨ ν < ShiftedIndex.negHalfDim m)
    {ι' : ShiftedIndex m → Fin m} {μ' : ShiftedIndex m → ℤ}
    (hΩ_pos : S.omegaSeq ν = (μ' ν : ℝ) / ϖ (ι' ν))
    (hΩ_neg : S.omegaSeq (-ν) = (μ' (-ν) : ℝ) / ϖ (ι' (-ν))) :
    ι' (-ν) = ι' ν ∧ μ' (-ν) = -μ' ν := by
  have hν_neg : ShiftedIndex.posHalfDim m < -ν ∨ -ν < ShiftedIndex.negHalfDim m :=
    hν.elim (fun hp ↦ Or.inr (ShiftedIndex.lt_negHalfDim_iff.mpr (by simpa using hp)))
      (fun hn ↦ Or.inl (ShiftedIndex.lt_negHalfDim_iff.mp hn))
  obtain ⟨hi₁, hm₁⟩ := S.coordIdx_and_mult_unique_of_irrational hϖ hirr hν hΩ_pos
  obtain ⟨hi₂, hm₂⟩ := S.coordIdx_and_mult_unique_of_irrational hϖ hirr hν_neg hΩ_neg
  rw [hi₁, hi₂, S.coordIdx_neg, hm₁, hm₂, S.mult_neg]; exact ⟨rfl, rfl⟩

end AsymptoticsAndUniqueness

/-! ### Staircase Maps `\beta^+_\nu` and `\beta^-_\nu` and Coset Decompositions -/

section Staircase

variable {m : ℕ} {ϖ : Fin m → ℝ} (S : MultiOscillatorSpectrum ϖ)

/-- Staircase map `\beta^+_\nu : \mathbb{Z} \to \mathbb{Z}^m` satisfying `\beta^+_\nu(0) = 0` and
`\beta^+_\nu(\ell - 1) = \beta^+_\nu(\ell) - \varepsilon(\nu + 1 - \ell)`. -/
def betaPlus (ν : ShiftedIndex m) (ℓ : ℤ) : Fin m → ℤ :=
  if 0 ≤ ℓ then ∑ j ∈ Finset.Icc (1 : ℕ) ℓ.toNat, S.basisMap (ν.shift (1 - (j : ℤ)))
  else -∑ j ∈ Finset.Icc (1 : ℕ) (-ℓ).toNat, S.basisMap (ν.shift (j : ℤ))

/-- Shifted staircase map `\beta^-_\nu(\ell) := \beta^+_{\nu - 1}(\ell)`. -/
def betaMinus (ν : ShiftedIndex m) (ℓ : ℤ) : Fin m → ℤ := S.betaPlus (ν.shift (-1)) ℓ

lemma betaMinus_def (ν : ShiftedIndex m) (ℓ : ℤ) :
    S.betaMinus ν ℓ = S.betaPlus (ν.shift (-1)) ℓ := by rfl
@[simp, grind =] lemma betaPlus_zero (ν : ShiftedIndex m) : S.betaPlus ν 0 = 0 := by simp [betaPlus]
@[simp, grind =] lemma betaMinus_zero (ν : ShiftedIndex m) : S.betaMinus ν 0 = 0 := by
  simp [betaMinus_def]

/-- Explicit nonneg-index sum formula for `\beta^+_\nu(\ell)`. -/
theorem betaPlus_of_nonneg (ν : ShiftedIndex m) {ℓ : ℤ} (hℓ : 0 ≤ ℓ) :
    S.betaPlus ν ℓ = ∑ j ∈ Finset.Icc (1 : ℕ) ℓ.toNat, S.basisMap (ν.shift (1 - (j : ℤ))) := by
  simp [betaPlus, hℓ]
/-- Explicit positive-index sum formula for `\beta^+_\nu(\ell)` (`0 < \ell`). -/
theorem betaPlus_of_pos (ν : ShiftedIndex m) {ℓ : ℤ} (hℓ : 0 < ℓ) :
    S.betaPlus ν ℓ = ∑ j ∈ Finset.Icc (1 : ℕ) ℓ.toNat, S.basisMap (ν.shift (1 - (j : ℤ))) :=
  S.betaPlus_of_nonneg ν hℓ.le
/-- Explicit negative-index sum formula for `\beta^+_\nu(\ell)` (`\ell < 0`). -/
theorem betaPlus_of_neg (ν : ShiftedIndex m) {ℓ : ℤ} (hℓ : ℓ < 0) :
    S.betaPlus ν ℓ = -∑ j ∈ Finset.Icc (1 : ℕ) (-ℓ).toNat, S.basisMap (ν.shift (j : ℤ)) := by
  simp [betaPlus, not_le_of_gt hℓ]

/-- Recursive relation `\beta^+_\nu(\ell - 1) = \beta^+_\nu(\ell) - \varepsilon(\nu + 1 - \ell)`. -/
theorem betaPlus_sub_one (ν : ShiftedIndex m) (ℓ : ℤ) :
    S.betaPlus ν (ℓ - 1) = S.betaPlus ν ℓ - S.basisMap (ν.shift (1 - ℓ)) := by
  by_cases h1 : 1 ≤ ℓ
  · rw [S.betaPlus_of_nonneg ν (by omega), S.betaPlus_of_nonneg ν (by omega)]
    set k : ℕ := (ℓ - 1).toNat
    rw [show ℓ.toNat = k + 1 by omega, Finset.sum_Icc_succ_top (Nat.le_add_left 1 k),
      show ((k + 1 : ℕ) : ℤ) = ℓ by omega, add_sub_cancel_right]
  · by_cases h0 : ℓ = 0
    · subst h0; rw [zero_sub, S.betaPlus_of_neg ν (by omega), S.betaPlus_zero]; simp
    · rw [S.betaPlus_of_neg ν (by omega), S.betaPlus_of_neg ν (by omega)]
      set k : ℕ := (-ℓ).toNat
      rw [show (-(ℓ - 1)).toNat = k + 1 by omega, Finset.sum_Icc_succ_top (Nat.le_add_left 1 k),
        show ((k + 1 : ℕ) : ℤ) = 1 - ℓ by omega]; abel

/-- Forward step `\beta^+_\nu(\ell + 1) = \beta^+_\nu(\ell) + \varepsilon(\nu - \ell)`. -/
theorem betaPlus_add_one (ν : ShiftedIndex m) (ℓ : ℤ) :
    S.betaPlus ν (ℓ + 1) = S.betaPlus ν ℓ + S.basisMap (ν.shift (-ℓ)) := by
  have h := S.betaPlus_sub_one ν (ℓ + 1)
  rw [show ℓ + 1 - 1 = ℓ by omega, show 1 - (ℓ + 1) = -ℓ by omega] at h
  exact eq_add_of_sub_eq h.symm

/-- Uniqueness of `\beta^+_\nu` from `\beta^+_\nu(0) = 0` and its one-step recursion. -/
theorem betaPlus_unique (ν : ShiftedIndex m) (f : ℤ → Fin m → ℤ) (hf0 : f 0 = 0)
    (hf_step : ∀ ℓ : ℤ, f (ℓ - 1) = f ℓ - S.basisMap (ν.shift (1 - ℓ))) : f = S.betaPlus ν := by
  funext ℓ; induction ℓ using Int.induction_on with
  | zero => simp [hf0]
  | succ k ih =>
    have hk := hf_step (k + 1)
    rw [show (k : ℤ) + 1 - 1 = k by omega, show 1 - ((k : ℤ) + 1) = -(k : ℤ) by omega] at hk
    rw [eq_add_of_sub_eq hk.symm, ih, S.betaPlus_add_one]
  | pred k ih => rw [hf_step (-(k : ℤ)), ih, S.betaPlus_sub_one]

/-- Coordinate-sum identity `\zeta_{\beta^+_\nu(\ell)} = \ell` for all `\ell \in \mathbb{Z}`. -/
@[simp, grind =] theorem zetaVec_betaPlus (ν : ShiftedIndex m) (ℓ : ℤ) :
    zetaVec (S.betaPlus ν ℓ) = ℓ := by
  induction ℓ using Int.induction_on with
  | zero => simp
  | succ _ ih => rw [S.betaPlus_add_one, map_add, ih, S.zetaVec_basisMap]
  | pred _ ih => rw [S.betaPlus_sub_one, map_sub, ih, S.zetaVec_basisMap]

/-- Coordinate-sum identity `\zeta_{\beta^-_\nu(\ell)} = \ell` for all `\ell \in \mathbb{Z}`. -/
@[simp, grind =] theorem zetaVec_betaMinus (ν : ShiftedIndex m) (ℓ : ℤ) :
    zetaVec (S.betaMinus ν ℓ) = ℓ := S.zetaVec_betaPlus (ν.shift (-1)) ℓ

/-- Subcomplex boundary compatibility `\beta^-_\nu(\ell) - \varepsilon(\nu - \ell) =
\beta^+_{\nu - 1}(\ell - 1)`. -/
theorem betaPlus_shift_neg_one_sub (ν : ShiftedIndex m) (ℓ : ℤ) :
    S.betaMinus ν ℓ - S.basisMap (ν.shift (-ℓ)) = S.betaPlus (ν.shift (-1)) (ℓ - 1) := by
  rw [betaMinus_def, S.betaPlus_sub_one (ν.shift (-1)) ℓ, ShiftedIndex.shift_shift,
    show (-1 : ℤ) + (1 - ℓ) = -ℓ by omega]

/-- Telescoping shift identity `\beta^+_\nu(\ell) = \beta^+_{\nu - 1}(\ell) + \varepsilon(\nu) -
\varepsilon(\nu - \ell)`. -/
theorem betaPlus_sub_betaPlus_shift_neg_one (ν : ShiftedIndex m) (ℓ : ℤ) :
    S.betaPlus ν ℓ = S.betaPlus (ν.shift (-1)) ℓ + S.basisMap ν - S.basisMap (ν.shift (-ℓ)) := by
  induction ℓ using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [S.betaPlus_add_one, ih, S.betaPlus_add_one (ν.shift (-1)), ShiftedIndex.shift_shift,
      show (-1 : ℤ) + -(k : ℤ) = -((k : ℤ) + 1) by omega]; abel
  | pred k ih =>
    rw [S.betaPlus_sub_one, ih, S.betaPlus_sub_one (ν.shift (-1)), ShiftedIndex.shift_shift,
      show (-1 : ℤ) + (1 - -(k : ℤ)) = - -(k : ℤ) by omega,
      show -(-(k : ℤ) - 1) = 1 - -(k : ℤ) by omega]; abel

/-- Shift-by-one identity `\beta^+_{\nu + 1}(\ell + 1) = \beta^+_\nu(\ell) +
\varepsilon(\nu + 1)`. -/
theorem betaPlus_shift_one_add_one (ν : ShiftedIndex m) (ℓ : ℤ) :
    S.betaPlus (ν.shift 1) (ℓ + 1) = S.betaPlus ν ℓ + S.basisMap (ν.shift 1) := by
  rw [S.betaPlus_sub_betaPlus_shift_neg_one (ν.shift 1) (ℓ + 1), ShiftedIndex.shift_shift,
    ShiftedIndex.shift_shift, show (1 : ℤ) + -1 = 0 by omega,
    show (1 : ℤ) + -(ℓ + 1) = -ℓ by omega, ShiftedIndex.shift_zero, S.betaPlus_add_one]; abel

/-- Coset bijection `U \times \mathbb{Z} \simeq \mathbb{Z}^m` via `(u, \ell) \mapsto
\beta^+_\nu(\ell) + u`. -/
def betaPlusCosetEquiv (ν : ShiftedIndex m) : ZeroSumSubgroup m × ℤ ≃ (Fin m → ℤ) where
  toFun p := S.betaPlus ν p.2 + p.1.1
  invFun k := (⟨k - S.betaPlus ν (zetaVec k), by simp⟩, zetaVec k)
  left_inv := fun ⟨u, ℓ⟩ ↦ by
    have hζ : zetaVec (S.betaPlus ν ℓ + u.1) = ℓ := by
      rw [map_add, S.zetaVec_betaPlus, mem_zeroSumSubgroup_iff.mp u.2, add_zero]
    ext; · simp [hζ]
    · exact hζ
  right_inv k := by simp

@[simp, grind =] lemma betaPlusCosetEquiv_apply (ν : ShiftedIndex m)
    (p : ZeroSumSubgroup m × ℤ) : S.betaPlusCosetEquiv ν p = S.betaPlus ν p.2 + p.1.1 := by rfl
@[simp, grind =] lemma betaPlusCosetEquiv_symm_snd (ν : ShiftedIndex m) (k : Fin m → ℤ) :
    ((S.betaPlusCosetEquiv ν).symm k).2 = zetaVec k := by rfl
@[simp, grind =] lemma betaPlusCosetEquiv_symm_fst_coe (ν : ShiftedIndex m) (k : Fin m → ℤ) :
    (((S.betaPlusCosetEquiv ν).symm k).1 : Fin m → ℤ) = k - S.betaPlus ν (zetaVec k) := by rfl

/-- Coset bijection `U \times \mathbb{Z} \simeq \mathbb{Z}^m` via `(u, \ell) \mapsto
\beta^-_\nu(\ell) + u`. -/
def betaMinusCosetEquiv (ν : ShiftedIndex m) : ZeroSumSubgroup m × ℤ ≃ (Fin m → ℤ) :=
  S.betaPlusCosetEquiv (ν.shift (-1))
@[simp, grind =] lemma betaMinusCosetEquiv_apply (ν : ShiftedIndex m)
    (p : ZeroSumSubgroup m × ℤ) : S.betaMinusCosetEquiv ν p = S.betaMinus ν p.2 + p.1.1 := by rfl
@[simp, grind =] lemma betaMinusCosetEquiv_symm_snd (ν : ShiftedIndex m) (k : Fin m → ℤ) :
    ((S.betaMinusCosetEquiv ν).symm k).2 = zetaVec k := by rfl
@[simp, grind =] lemma betaMinusCosetEquiv_symm_fst_coe (ν : ShiftedIndex m) (k : Fin m → ℤ) :
    (((S.betaMinusCosetEquiv ν).symm k).1 : Fin m → ℤ) = k - S.betaMinus ν (zetaVec k) := by rfl

end Staircase

/-! ### Counting Bounds (`mainest`), Spectral Functions `\Sigma(\ell)` and `\Gamma(\ell)` -/

section CountingAndGamma

variable {m : ℕ} {ϖ : Fin m → ℝ} (S : MultiOscillatorSpectrum ϖ)

lemma betaPlus_nat_apply_eq_card (ν : ShiftedIndex m) (ℓ : ℕ) (i : Fin m) :
    S.betaPlus ν (ℓ : ℤ) i =
      (((Finset.Icc (1 : ℕ) ℓ).filter fun j : ℕ ↦
        S.coordIdx (ν.shift (1 - (j : ℤ))) = i).card : ℤ) := by
  rw [S.betaPlus_of_nonneg ν (Nat.cast_nonneg ℓ), Int.toNat_natCast]
  simp only [Finset.sum_apply, basisMap_apply]
  have hsum : (∑ j ∈ Finset.Icc (1 : ℕ) ℓ,
      (if i = S.coordIdx (ν.shift (1 - (j : ℤ))) then (1 : ℤ) else 0)) =
      ∑ j ∈ Finset.Icc (1 : ℕ) ℓ,
      (if S.coordIdx (ν.shift (1 - (j : ℤ))) = i then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rcases eq_or_ne i (S.coordIdx (ν.shift (1 - (j : ℤ)))) with h | h
      · simp [h]
      · simp [h, h.symm]
  rw [hsum, Finset.sum_boole]

/-- At `\nu = -\frac{m + 1}{2}`, `\beta^+_{-(m+1)/2}(\ell)_i` counts `j \in \{1, \dots, \ell\}`
with `\iota(\frac{m - 1}{2} + j) = i`. -/
theorem betaPlus_negHalfDim_shift_neg_one_eq_card (ℓ : ℕ) (i : Fin m) :
    S.betaPlus ((ShiftedIndex.negHalfDim m).shift (-1)) (ℓ : ℤ) i =
      (((Finset.Icc (1 : ℕ) ℓ).filter fun j : ℕ ↦
        S.coordIdx ((ShiftedIndex.posHalfDim m).shift (j : ℤ)) = i).card : ℤ) := by
  rw [S.betaPlus_nat_apply_eq_card]; congr 2; refine Finset.filter_congr fun j _ ↦ ?_
  have hshift : ((ShiftedIndex.negHalfDim m).shift (-1)).shift (1 - (j : ℤ)) =
      -((ShiftedIndex.posHalfDim m).shift (j : ℤ)) := by
    ext; simp only [ShiftedIndex.offset_shift, ShiftedIndex.offset_negHalfDim,
      ShiftedIndex.offset_neg, ShiftedIndex.offset_posHalfDim]; omega
  rw [hshift, S.coordIdx_neg]

/-- Real-cast counting identity at `-(posHalfDim m).shift 1 = (negHalfDim m).shift (-1)`. -/
theorem cast_betaPlus_neg_posHalfDim_shift_one_eq_card (ℓ : ℕ) (i : Fin m) :
    (S.betaPlus (-(ShiftedIndex.posHalfDim m).shift 1) (ℓ : ℤ) i : ℝ) =
      (((Finset.Icc (1 : ℕ) ℓ).filter fun j : ℕ ↦
        S.coordIdx ((ShiftedIndex.posHalfDim m).shift (j : ℤ)) = i).card : ℝ) := by
  rw [show -((ShiftedIndex.posHalfDim m).shift 1) = (ShiftedIndex.negHalfDim m).shift (-1) by simp,
    S.betaPlus_negHalfDim_shift_neg_one_eq_card]; norm_cast

private def oscRayNat (S : MultiOscillatorSpectrum ϖ) (i : Fin m) : ℕ → ℕ
  | 0 => 0
  | r + 1 => (S.posEnumEquiv.symm (i, ⟨r + 1, Nat.succ_pos r⟩) : ℕ)

private lemma oscRayNat_pnat (i : Fin m) (r : ℕ+) :
    oscRayNat S i (r : ℕ) = (S.posEnumEquiv.symm (i, r) : ℕ) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (r : ℕ) = k + 1 := ⟨(r : ℕ) - 1, by have := r.pos; omega⟩
  have hr : r = ⟨k + 1, Nat.succ_pos k⟩ := PNat.eq hk
  rw [hr]; rfl

private lemma oscRayNat_omegaSeq (i : Fin m) (r : ℕ+) :
    S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (oscRayNat S i (r : ℕ) : ℤ)) =
      (r : ℝ) / ϖ i := by
  rw [oscRayNat_pnat S, S.omegaSeq_pos_shift]; simp

private lemma oscRayNat_strictMono (hϖ : ∀ i, 0 < ϖ i) (i : Fin m) :
    StrictMono (oscRayNat S i) := fun r₁ r₂ hr ↦ by
  cases r₁ with
  | zero =>
    cases r₂ with
    | zero => omega
    | succ b => exact (S.posEnumEquiv.symm (i, ⟨b + 1, Nat.succ_pos b⟩)).pos
  | succ a =>
    cases r₂ with
    | zero => omega
    | succ b =>
      let p₁ : ℕ+ := ⟨a + 1, Nat.succ_pos a⟩
      let p₂ : ℕ+ := ⟨b + 1, Nat.succ_pos b⟩
      by_contra hge; push Not at hge
      have hgeZ : (oscRayNat S i (p₂ : ℕ) : ℤ) ≤ (oscRayNat S i (p₁ : ℕ) : ℤ) := by
        exact_mod_cast hge
      have hmono := S.monotone_omegaSeq
        ((ShiftedIndex.shift_le_shift_iff (ν := ShiftedIndex.posHalfDim m)).mpr hgeZ)
      rw [oscRayNat_omegaSeq S, oscRayNat_omegaSeq S] at hmono
      have hlt : (p₁ : ℝ) < (p₂ : ℝ) := by
        change ((a + 1 : ℕ) : ℝ) < ((b + 1 : ℕ) : ℝ); exact_mod_cast hr
      linarith [div_lt_div_of_pos_right hlt (hϖ i)]

private def multFinset (S : MultiOscillatorSpectrum ϖ) (ℓ : ℕ) (i : Fin m) : Finset ℕ :=
  (Finset.Icc (1 : ℕ) ℓ).filter fun r : ℕ ↦ oscRayNat S i r ≤ ℓ

private lemma multFinset_eq_Icc_card (hϖ : ∀ i, 0 < ϖ i) (ℓ : ℕ) (i : Fin m) :
    multFinset S ℓ i = Finset.Icc (1 : ℕ) (multFinset S ℓ i).card := by
  by_cases hne : (multFinset S ℓ i).Nonempty
  · let rmax : ℕ := (multFinset S ℓ i).max' hne
    have hmem : rmax ∈ multFinset S ℓ i := Finset.max'_mem _ hne
    have hrmax₂ : rmax ≤ ℓ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
    have hrmax_idx : oscRayNat S i rmax ≤ ℓ := (Finset.mem_filter.mp hmem).2
    have hR_eq : multFinset S ℓ i = Finset.Icc (1 : ℕ) rmax :=
      Finset.Subset.antisymm (fun r hr ↦ Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1, Finset.le_max' _ r hr⟩) fun r hr ↦ by
        rw [Finset.mem_Icc] at hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr.1, hr.2.trans hrmax₂⟩,
          ((oscRayNat_strictMono S hϖ i).monotone hr.2).trans hrmax_idx⟩
    rw [show (multFinset S ℓ i).card = rmax by rw [hR_eq, Nat.card_Icc]; omega, hR_eq]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]

private lemma card_filter_coordIdx_eq_multFinset_card (hϖ : ∀ i, 0 < ϖ i) (ℓ : ℕ) (i : Fin m) :
    ((Finset.Icc (1 : ℕ) ℓ).filter fun j : ℕ ↦
      S.coordIdx ((ShiftedIndex.posHalfDim m).shift (j : ℤ)) = i).card =
    (multFinset S ℓ i).card := by
  have himg : ((Finset.Icc (1 : ℕ) ℓ).filter fun j : ℕ ↦
      S.coordIdx ((ShiftedIndex.posHalfDim m).shift (j : ℤ)) = i) =
      (multFinset S ℓ i).image (oscRayNat S i) := by
    ext j; simp only [multFinset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hj₁, hj₂⟩, hcoord⟩
      let jp : ℕ+ := ⟨j, by omega⟩
      let r : ℕ+ := (S.posEnumEquiv jp).2
      have hpair : S.posEnumEquiv jp = (i, r) :=
        Prod.ext ((S.coordIdx_pos_shift jp).symm.trans hcoord) rfl
      have hidx : oscRayNat S i (r : ℕ) = j := by
        rw [oscRayNat_pnat S, ← hpair, S.posEnumEquiv.symm_apply_apply]; rfl
      have hr_le : (r : ℕ) ≤ j := hidx ▸ (oscRayNat_strictMono S hϖ i).id_le (r : ℕ)
      exact ⟨(r : ℕ), ⟨⟨r.pos, hr_le.trans hj₂⟩, hidx.symm ▸ hj₂⟩, hidx⟩
    · rintro ⟨r, ⟨⟨hr₁, _⟩, hidx_le⟩, rfl⟩
      let rp : ℕ+ := ⟨r, hr₁⟩
      have heq : oscRayNat S i r = (S.posEnumEquiv.symm (i, rp) : ℕ) := oscRayNat_pnat S i rp
      exact ⟨⟨heq ▸ (S.posEnumEquiv.symm (i, rp)).pos, hidx_le⟩,
        by rw [heq, S.coordIdx_pos_shift, S.posEnumEquiv.apply_symm_apply]⟩
  rw [himg]; exact Finset.card_image_of_injective _ (oscRayNat_strictMono S hϖ i).injective

/-- Sharp lower counting bound `\langle \beta^+_{-(m+1)/2}(\ell), e_i \rangle \le
\varpi_i \Omega_{(m-1)/2 + \ell}` for all `\ell \in \mathbb{N}` and `\varpi \in (0, \infty)^m`. -/
theorem betaPlus_le_mul_omegaSeq (hϖ : ∀ i, 0 < ϖ i) (ℓ : ℕ) (i : Fin m) :
    (S.betaPlus ((ShiftedIndex.negHalfDim m).shift (-1)) (ℓ : ℤ) i : ℝ) ≤
      ϖ i * S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)) := by
  rw [S.betaPlus_negHalfDim_shift_neg_one_eq_card, card_filter_coordIdx_eq_multFinset_card S hϖ ℓ i]
  set c : ℕ := (multFinset S ℓ i).card
  by_cases hc : c = 0
  · rw [hc]; simp only [Int.cast_zero, Nat.cast_zero]
    exact mul_nonneg (hϖ i).le (S.omegaSeq_nonneg_of_posHalfDim_le (by simp))
  · let cp : ℕ+ := ⟨c, Nat.pos_of_ne_zero hc⟩
    have hc_mem : c ∈ multFinset S ℓ i := by
      rw [multFinset_eq_Icc_card S hϖ ℓ i]; exact Finset.mem_Icc.mpr ⟨cp.pos, le_rfl⟩
    have hc_leZ : (oscRayNat S i (cp : ℕ) : ℤ) ≤ (ℓ : ℤ) := by
      exact_mod_cast (Finset.mem_filter.mp hc_mem).2
    have hmono := S.monotone_omegaSeq
      ((ShiftedIndex.shift_le_shift_iff (ν := ShiftedIndex.posHalfDim m)).mpr hc_leZ)
    rw [oscRayNat_omegaSeq S i cp] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (hϖ i).le
    have hne : ϖ i ≠ 0 := (hϖ i).ne'
    rw [show ϖ i * ((cp : ℝ) / ϖ i) = (c : ℝ) by
      change ϖ i * ((c : ℝ) / ϖ i) = (c : ℝ); field_simp [hne]] at hmul
    exact_mod_cast hmul

/-- Sharp upper counting bound `\varpi_i \Omega_{(m-1)/2 + \ell} \le
\langle \beta^+_{-(m+1)/2}(\ell), e_i \rangle + 1` for all `\varpi \in (0, \infty)^m`. -/
theorem mul_omegaSeq_le_betaPlus_add_one (hϖ : ∀ i, 0 < ϖ i) (ℓ : ℕ) (i : Fin m) :
    ϖ i * S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)) ≤
      (S.betaPlus ((ShiftedIndex.negHalfDim m).shift (-1)) (ℓ : ℤ) i : ℝ) + 1 := by
  rw [S.betaPlus_negHalfDim_shift_neg_one_eq_card, card_filter_coordIdx_eq_multFinset_card S hϖ ℓ i]
  set c : ℕ := (multFinset S ℓ i).card
  let cp1 : ℕ+ := ⟨c + 1, Nat.succ_pos c⟩
  have hnot_le : ¬ oscRayNat S i (c + 1) ≤ ℓ := fun hle ↦ by
    have hmem : c + 1 ∈ multFinset S ℓ i := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos c, ((oscRayNat_strictMono S hϖ i).id_le (c + 1)).trans hle⟩,
        hle⟩
    rw [multFinset_eq_Icc_card S hϖ ℓ i, Finset.mem_Icc] at hmem
    change 1 ≤ c + 1 ∧ c + 1 ≤ c at hmem; omega
  have hleZ : (ℓ : ℤ) ≤ (oscRayNat S i (cp1 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.lt_of_not_ge hnot_le).le
  have hmono := S.monotone_omegaSeq
    ((ShiftedIndex.shift_le_shift_iff (ν := ShiftedIndex.posHalfDim m)).mpr hleZ)
  rw [oscRayNat_omegaSeq S i cp1] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (hϖ i).le
  have hne : ϖ i ≠ 0 := (hϖ i).ne'
  rw [show ϖ i * ((cp1 : ℝ) / ϖ i) = (c : ℝ) + 1 by
    change ϖ i * (((c + 1 : ℕ) : ℝ) / ϖ i) = (c : ℝ) + 1; push_cast; field_simp [hne]] at hmul
  simpa using hmul

/-- Exact counting equality `\varpi_i \Omega_{(m-1)/2 + \ell} =
\langle \beta^+_{-(m+1)/2}(\ell), e_i \rangle` when `i = \iota(\frac{m - 1}{2} + \ell)`. -/
theorem mul_omegaSeq_eq_betaPlus_of_coordIdx_eq (hϖ : ∀ i, 0 < ϖ i) (ℓ : ℕ+) {i : Fin m}
    (hi : i = S.coordIdx ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ))) :
    ϖ i * S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)) =
      (S.betaPlus ((ShiftedIndex.negHalfDim m).shift (-1)) (ℓ : ℤ) i : ℝ) := by
  rw [S.betaPlus_negHalfDim_shift_neg_one_eq_card, card_filter_coordIdx_eq_multFinset_card S hϖ ℓ i]
  let rℓ : ℕ+ := (S.posEnumEquiv ℓ).2
  have hpair : S.posEnumEquiv ℓ = (i, rℓ) :=
    Prod.ext ((S.coordIdx_pos_shift ℓ).symm.trans hi.symm) rfl
  have hidx_rℓ : oscRayNat S i (rℓ : ℕ) = (ℓ : ℕ) := by
    rw [oscRayNat_pnat S, ← hpair, S.posEnumEquiv.symm_apply_apply]
  have hrℓ_mem : (rℓ : ℕ) ∈ multFinset S ℓ i := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨rℓ.pos, hidx_rℓ ▸ (oscRayNat_strictMono S hϖ i).id_le (rℓ : ℕ)⟩,
      hidx_rℓ.le⟩
  have hrℓ_not_succ : (rℓ : ℕ) + 1 ∉ multFinset S ℓ i := fun hmem ↦
    not_le_of_gt (hidx_rℓ ▸ oscRayNat_strictMono S hϖ i (Nat.lt_succ_self (rℓ : ℕ)))
      (Finset.mem_filter.mp hmem).2
  have h₁ : (rℓ : ℕ) ≤ (multFinset S ℓ i).card := by
    rw [multFinset_eq_Icc_card S hϖ ℓ i, Finset.mem_Icc] at hrℓ_mem; exact hrℓ_mem.2
  have h₂ : ¬ (rℓ : ℕ) + 1 ≤ (multFinset S ℓ i).card := fun hc ↦ hrℓ_not_succ (by
    rw [multFinset_eq_Icc_card S hϖ ℓ i, Finset.mem_Icc]; exact ⟨Nat.succ_pos _, hc⟩)
  rw [show (multFinset S ℓ i).card = (rℓ : ℕ) by omega, S.omegaSeq_pos_shift ℓ, hpair]
  have hne : ϖ i ≠ 0 := (hϖ i).ne'
  dsimp; field_simp [hne]; norm_cast

/-- Strict upper counting inequality under pairwise irrational frequency ratios. -/
theorem mul_omegaSeq_lt_betaPlus_add_one_of_irrational (hϖ : ∀ i, 0 < ϖ i)
    (hirr : ∀ i j : Fin m, i ≠ j → Irrational (ϖ i / ϖ j)) (ℓ : ℕ+) (i : Fin m) :
    ϖ i * S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)) <
      (S.betaPlus ((ShiftedIndex.negHalfDim m).shift (-1)) (ℓ : ℤ) i : ℝ) + 1 := by
  refine lt_of_le_of_ne (S.mul_omegaSeq_le_betaPlus_add_one hϖ (ℓ : ℕ) i) fun heq ↦ ?_
  by_cases hi : i = S.coordIdx ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ))
  · linarith [S.mul_omegaSeq_eq_betaPlus_of_coordIdx_eq hϖ ℓ hi]
  · apply hirr i (S.coordIdx ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ))) hi
    set b : ℤ := S.betaPlus ((ShiftedIndex.negHalfDim m).shift (-1)) (ℓ : ℤ) i
    set μℓ : ℤ := S.mult ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ))
    have hμ_ne : (μℓ : ℝ) ≠ 0 := by
      exact_mod_cast (S.mult_pos_of_posHalfDim_lt
        (ShiftedIndex.posHalfDim_lt_iff_exists_pnat.mpr ⟨ℓ, rfl⟩)).ne'
    have hϖ_ne : ϖ (S.coordIdx ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ))) ≠ 0 := (hϖ _).ne'
    refine ⟨((b + 1 : ℤ) : ℚ) / (μℓ : ℚ), ?_⟩
    rw [S.omegaSeq_eq_mult] at heq; push_cast; field_simp [hμ_ne, hϖ_ne] at heq ⊢; linarith

/-- Single-oscillator specialization (`m = 1`): `\iota(\nu) = 0` for all `\nu`. -/
@[simp, grind =] lemma coordIdx_one {ϖ : Fin 1 → ℝ} (S₁ : MultiOscillatorSpectrum ϖ)
    (ν : ShiftedIndex 1) : S₁.coordIdx ν = 0 := Subsingleton.elim _ _

private lemma mult_one_of_pos {ϖ : Fin 1 → ℝ} (S₁ : MultiOscillatorSpectrum ϖ)
    (hϖ : ∀ i, 0 < ϖ i) {k : ℤ} (hk : 0 < k) : S₁.mult ⟨k⟩ = k := by
  let ℓ : ℕ+ := ⟨k.toNat, by omega⟩
  rw [show (⟨k⟩ : ShiftedIndex 1) = (ShiftedIndex.posHalfDim 1).shift (ℓ : ℤ) by
    ext; simp [ℓ, Int.toNat_of_nonneg hk.le]]
  have heq := S₁.mul_omegaSeq_eq_betaPlus_of_coordIdx_eq hϖ ℓ (i := 0) (Subsingleton.elim _ _)
  rw [S₁.omegaSeq_eq_mult, S₁.coordIdx_one] at heq
  have hne : ϖ 0 ≠ 0 := (hϖ 0).ne'
  rw [show ϖ 0 * ((S₁.mult ((ShiftedIndex.posHalfDim 1).shift (ℓ : ℤ)) : ℝ) / ϖ 0) =
      (S₁.mult ((ShiftedIndex.posHalfDim 1).shift (ℓ : ℤ)) : ℝ) by field_simp [hne],
    S₁.betaPlus_negHalfDim_shift_neg_one_eq_card,
    Finset.filter_true_of_mem fun _ _ ↦ Subsingleton.elim _ _, Nat.card_Icc,
    show (ℓ : ℕ) + 1 - 1 = k.toNat by change k.toNat + 1 - 1 = k.toNat; omega] at heq
  exact (by exact_mod_cast heq :
    S₁.mult ((ShiftedIndex.posHalfDim 1).shift (ℓ : ℤ)) = (k.toNat : ℤ)).trans
    (Int.toNat_of_nonneg hk.le)

/-- Single-oscillator specialization (`m = 1`): `\mu(\langle k \rangle) = k` when `0 < \varpi_0`. -/
theorem mult_one {ϖ : Fin 1 → ℝ} (S₁ : MultiOscillatorSpectrum ϖ) (hϖ : ∀ i, 0 < ϖ i) (k : ℤ) :
    S₁.mult ⟨k⟩ = k := by
  rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
  · have hm := S₁.mult_neg ⟨k⟩
    rw [show -(⟨k⟩ : ShiftedIndex 1) = ⟨-k⟩ by ext; simp, mult_one_of_pos S₁ hϖ (by omega)] at hm
    omega
  · exact S₁.mult_eq_zero_of_mem_Icc hϖ (by simp) (by simp)
  · exact mult_one_of_pos S₁ hϖ hkpos

/-- Single-oscillator specialization (`m = 1`): `\Omega_{\langle k \rangle} = k / \varpi_0`. -/
theorem omegaSeq_one {ϖ : Fin 1 → ℝ} (S₁ : MultiOscillatorSpectrum ϖ) (hϖ : ∀ i, 0 < ϖ i)
    (k : ℤ) : S₁.omegaSeq ⟨k⟩ = (k : ℝ) / ϖ 0 := by
  rw [S₁.omegaSeq_eq_mult, S₁.coordIdx_one, S₁.mult_one hϖ]

/-- Auxiliary staircase action sequence `\Sigma_\nu(\ell)`. -/
noncomputable def sigmaAux (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m) (ℓ : ℤ) : ℝ :=
  S.genAction E κ (ν.shift (-ℓ)) (S.betaPlus ν ℓ) - (ℓ : ℝ) * ħ / 2
lemma sigmaAux_def (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m) (ℓ : ℤ) :
    S.sigmaAux E κ ħ ν ℓ =
      dotIntReal κ (S.betaPlus ν ℓ) + E * S.omegaSeq (ν.shift (-ℓ)) - (ℓ : ℝ) * ħ / 2 := by rfl
@[simp, grind =] lemma sigmaAux_apply (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m)
    (ℓ : ℤ) : S.sigmaAux E κ ħ ν ℓ =
      dotIntReal κ (S.betaPlus ν ℓ) + E * S.omegaSeq (ν.shift (-ℓ)) - (ℓ : ℝ) * ħ / 2 := by rfl

/-- General expansion of `\Sigma_\nu(\ell)` for all `\nu` and `\ell \in \mathbb{Z}`. -/
theorem sigmaAux_eq_coord_diff_add_sum (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ν : ShiftedIndex m)
    (ℓ : ℤ) :
    S.sigmaAux E κ ħ ν ℓ =
      κ (S.coordIdx (-ν)) - κ (S.coordIdx ((-ν).shift ℓ)) +
        (∑ i : Fin m, (κ i - ħ / 2) * (S.betaPlus (ν.shift (-1)) ℓ i : ℝ)) -
        E * S.omegaSeq ((-ν).shift ℓ) := by
  rw [sigmaAux_def, S.betaPlus_sub_betaPlus_shift_neg_one ν ℓ]
  simp only [dotIntReal_sub_right, dotIntReal_add_right, dotIntReal_basisMap]
  have hc₁ : S.coordIdx ν = S.coordIdx (-ν) := (S.coordIdx_neg ν).symm
  have hc₂ : S.coordIdx (ν.shift (-ℓ)) = S.coordIdx ((-ν).shift ℓ) := by
    simpa [ShiftedIndex.neg_shift] using (S.coordIdx_neg (ν.shift (-ℓ))).symm
  have hω : S.omegaSeq (ν.shift (-ℓ)) = -S.omegaSeq ((-ν).shift ℓ) := by
    have h := S.omegaSeq_neg (ν.shift (-ℓ)); simp only [ShiftedIndex.neg_shift, neg_neg] at h
    linarith
  have hζ : (ℓ : ℝ) = ∑ i : Fin m, (S.betaPlus (ν.shift (-1)) ℓ i : ℝ) := by
    have hz := S.zetaVec_betaPlus (ν.shift (-1)) ℓ; rw [zetaVec_def] at hz; exact_mod_cast hz.symm
  have hsum : dotIntReal κ (S.betaPlus (ν.shift (-1)) ℓ) - (ℓ : ℝ) * ħ / 2 =
      ∑ i : Fin m, (κ i - ħ / 2) * (S.betaPlus (ν.shift (-1)) ℓ i : ℝ) := by
    rw [dotIntReal_def, hζ, show (∑ i : Fin m, (S.betaPlus (ν.shift (-1)) ℓ i : ℝ)) * ħ / 2 =
      ∑ i : Fin m, (ħ / 2) * (S.betaPlus (ν.shift (-1)) ℓ i : ℝ) by
        rw [div_eq_mul_inv, mul_assoc, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hc₁, hc₂, hω]; linarith [hsum]

/-- Expansion of `\Sigma_{-(m - 1)/2}(\ell)` at `\nu = -\frac{m - 1}{2}`. -/
theorem sigmaAux_negHalfDim_eq (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ℓ : ℤ) :
    S.sigmaAux E κ ħ (ShiftedIndex.negHalfDim m) ℓ =
      κ (S.coordIdx (ShiftedIndex.posHalfDim m)) -
        κ (S.coordIdx ((ShiftedIndex.posHalfDim m).shift ℓ)) +
        (∑ i : Fin m,
          (κ i - ħ / 2) * (S.betaPlus ((ShiftedIndex.negHalfDim m).shift (-1)) ℓ i : ℝ)) -
        E * S.omegaSeq ((ShiftedIndex.posHalfDim m).shift ℓ) := by
  simpa using S.sigmaAux_eq_coord_diff_add_sum E κ ħ (ShiftedIndex.negHalfDim m) ℓ

/-- Bounded remainder sequence `\Gamma(\ell)`. -/
noncomputable def gammaAux (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ℓ : ℕ) : ℝ :=
  S.sigmaAux E κ ħ (ShiftedIndex.negHalfDim m) (ℓ : ℤ) +
    (E - ∑ i : Fin m, (κ i - ħ / 2) * ϖ i) *
      S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ))
lemma gammaAux_def (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ℓ : ℕ) :
    S.gammaAux E κ ħ ℓ = S.sigmaAux E κ ħ (ShiftedIndex.negHalfDim m) (ℓ : ℤ) +
      (E - ∑ i : Fin m, (κ i - ħ / 2) * ϖ i) *
        S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)) := by rfl
@[simp, grind =] lemma gammaAux_apply (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ℓ : ℕ) :
    S.gammaAux E κ ħ ℓ = S.sigmaAux E κ ħ (ShiftedIndex.negHalfDim m) (ℓ : ℤ) +
      (E - ∑ i : Fin m, (κ i - ħ / 2) * ϖ i) *
        S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)) := by rfl

/-- Decomposition `\Sigma_{-(m - 1)/2}(\ell) = \Gamma(\ell) +
(\sum_i (\kappa_i - \hbar / 2)\varpi_i - E) \Omega_{(m - 1)/2 + \ell}`. -/
theorem sigmaAux_negHalfDim_eq_gammaAux (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ℓ : ℕ) :
    S.sigmaAux E κ ħ (ShiftedIndex.negHalfDim m) (ℓ : ℤ) = S.gammaAux E κ ħ ℓ +
      ((∑ i : Fin m, (κ i - ħ / 2) * ϖ i) - E) *
        S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)) := by rw [gammaAux_def]; ring

/-- Exact algebraic reduction of `\Gamma(\ell)` eliminating `E`. -/
theorem gammaAux_eq_coord_diff_sub_sum (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ℓ : ℕ) :
    S.gammaAux E κ ħ ℓ =
      κ (S.coordIdx (ShiftedIndex.posHalfDim m)) -
        κ (S.coordIdx ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ))) -
        ∑ i : Fin m, (κ i - ħ / 2) *
          (ϖ i * S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)) -
            (S.betaPlus ((ShiftedIndex.negHalfDim m).shift (-1)) (ℓ : ℤ) i : ℝ)) := by
  rw [gammaAux_def, S.sigmaAux_negHalfDim_eq]
  have hdist : (∑ i : Fin m, (κ i - ħ / 2) * ϖ i) *
      S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)) = ∑ i : Fin m, (κ i - ħ / 2) *
        (ϖ i * S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ))) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsub : ∑ i : Fin m, (κ i - ħ / 2) *
      (ϖ i * S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)) -
        (S.betaPlus ((ShiftedIndex.negHalfDim m).shift (-1)) (ℓ : ℤ) i : ℝ)) =
      (∑ i : Fin m, (κ i - ħ / 2) *
        (ϖ i * S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)))) -
      (∑ i : Fin m, (κ i - ħ / 2) *
        (S.betaPlus ((ShiftedIndex.negHalfDim m).shift (-1)) (ℓ : ℤ) i : ℝ)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [hdist, hsub]

/-- One-sided upper bound on `\Gamma(\ell)` when `\hbar / 2 \le \kappa_i` for all `i`. -/
theorem gammaAux_le_of_half_hbar_le (hϖ : ∀ i, 0 < ϖ i) (E : ℝ) {κ : Fin m → ℝ} {ħ : ℝ}
    (hκ : ∀ i, ħ / 2 ≤ κ i) (ℓ : ℕ) :
    S.gammaAux E κ ħ ℓ ≤ κ (S.coordIdx (ShiftedIndex.posHalfDim m)) -
      κ (S.coordIdx ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ))) := by
  rw [S.gammaAux_eq_coord_diff_sub_sum]
  have hnonneg : 0 ≤ ∑ i : Fin m, (κ i - ħ / 2) *
      (ϖ i * S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)) -
        (S.betaPlus ((ShiftedIndex.negHalfDim m).shift (-1)) (ℓ : ℤ) i : ℝ)) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by linarith [hκ i])
      (by linarith [S.betaPlus_le_mul_omegaSeq hϖ ℓ i])
  linarith

/-- One-sided lower bound on `\Gamma(\ell)` when `\hbar / 2 \le \kappa_i` for all `i`. -/
theorem le_gammaAux_of_half_hbar_le (hϖ : ∀ i, 0 < ϖ i) (E : ℝ) {κ : Fin m → ℝ} {ħ : ℝ}
    (hκ : ∀ i, ħ / 2 ≤ κ i) (ℓ : ℕ) :
    κ (S.coordIdx (ShiftedIndex.posHalfDim m)) -
      κ (S.coordIdx ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ))) -
      ∑ i : Fin m, (κ i - ħ / 2) ≤ S.gammaAux E κ ħ ℓ := by
  rw [S.gammaAux_eq_coord_diff_sub_sum]
  have hle : ∑ i : Fin m, (κ i - ħ / 2) *
      (ϖ i * S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)) -
        (S.betaPlus ((ShiftedIndex.negHalfDim m).shift (-1)) (ℓ : ℤ) i : ℝ)) ≤
      ∑ i : Fin m, (κ i - ħ / 2) := Finset.sum_le_sum fun i _ ↦ by
    have := hκ i; have := S.mul_omegaSeq_le_betaPlus_add_one hϖ ℓ i; nlinarith
  linarith

/-- Sharp unconditional two-sided bound on `\Gamma(\ell)` for all `\kappa \in \mathbb{R}^m`. -/
theorem abs_gammaAux_sub_coord_diff_le (hϖ : ∀ i, 0 < ϖ i) (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ)
    (ℓ : ℕ) :
    |S.gammaAux E κ ħ ℓ - (κ (S.coordIdx (ShiftedIndex.posHalfDim m)) -
      κ (S.coordIdx ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ))))| ≤
      ∑ i : Fin m, |κ i - ħ / 2| := by
  rw [show S.gammaAux E κ ħ ℓ - (κ (S.coordIdx (ShiftedIndex.posHalfDim m)) -
      κ (S.coordIdx ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)))) =
      -(∑ i : Fin m, (κ i - ħ / 2) *
        (ϖ i * S.omegaSeq ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)) -
          (S.betaPlus ((ShiftedIndex.negHalfDim m).shift (-1)) (ℓ : ℤ) i : ℝ))) by
    linarith [S.gammaAux_eq_coord_diff_sub_sum E κ ħ ℓ], abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [S.betaPlus_le_mul_omegaSeq hϖ ℓ i],
      by linarith [S.mul_omegaSeq_le_betaPlus_add_one hϖ ℓ i]⟩)

/-- Explicit uniform bound on `|\Gamma(\ell)|` for all `\ell \in \mathbb{N}`. -/
theorem abs_gammaAux_le (hϖ : ∀ i, 0 < ϖ i) (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) (ℓ : ℕ) :
    |S.gammaAux E κ ħ ℓ| ≤ 2 * (∑ i : Fin m, |κ i|) + ∑ i : Fin m, |κ i - ħ / 2| := by
  let a := κ (S.coordIdx (ShiftedIndex.posHalfDim m)) -
    κ (S.coordIdx ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ)))
  have h₁ : |S.gammaAux E κ ħ ℓ| ≤ |S.gammaAux E κ ħ ℓ - a| + |a| := by
    simpa [sub_add_cancel] using abs_add_le (S.gammaAux E κ ħ ℓ - a) a
  have hk₁ := Finset.single_le_sum (f := fun i ↦ |κ i|) (fun i _ ↦ abs_nonneg (κ i))
    (Finset.mem_univ (S.coordIdx (ShiftedIndex.posHalfDim m)))
  have hk₂ := Finset.single_le_sum (f := fun i ↦ |κ i|) (fun i _ ↦ abs_nonneg (κ i))
    (Finset.mem_univ (S.coordIdx ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ))))
  have hsub := abs_sub (κ (S.coordIdx (ShiftedIndex.posHalfDim m)))
    (κ (S.coordIdx ((ShiftedIndex.posHalfDim m).shift (ℓ : ℤ))))
  linarith [S.abs_gammaAux_sub_coord_diff_le hϖ E κ ħ ℓ]

/-- Uniform boundedness of `\Gamma(\ell)` for `\ell \ge 1`. -/
theorem exists_abs_gammaAux_le (hϖ : ∀ i, 0 < ϖ i) (E : ℝ) (κ : Fin m → ℝ) (ħ : ℝ) :
    ∃ C : ℝ, ∀ ℓ : ℕ, 1 ≤ ℓ → |S.gammaAux E κ ħ ℓ| ≤ C :=
  ⟨2 * (∑ i : Fin m, |κ i|) + ∑ i : Fin m, |κ i - ħ / 2|,
    fun ℓ _ ↦ S.abs_gammaAux_le hϖ E κ ħ ℓ⟩

end CountingAndGamma

end MultiOscillatorSpectrum

/-! ### Counterexamples on the Two-Dimensional Isotropic Harmonic Oscillator (`m = 2`) -/

section IsotropicCounterexamples

private lemma isotropic_two_freq_pos : ∀ i : Fin 2, (0 : ℝ) < ![1, 1] i :=
  fun i ↦ by fin_cases i <;> norm_num
private lemma isotropic_two_freq_eq_one (i : Fin 2) : (![1, 1] : Fin 2 → ℝ) i = 1 := by
  fin_cases i <;> rfl
private lemma fin_two_other_ne (i₀ : Fin 2) : i₀ ≠ (if i₀ = 0 then 1 else 0) := by
  fin_cases i₀ <;> decide

private lemma isotropic_two_omegaSeq_shift_one
    (S : MultiOscillatorSpectrum (![1, 1] : Fin 2 → ℝ)) :
    S.omegaSeq ((ShiftedIndex.posHalfDim 2).shift 1) = 1 := by
  have hω := S.omegaSeq_pos_shift 1
  change S.omegaSeq ((ShiftedIndex.posHalfDim 2).shift 1) =
    ((S.posEnumEquiv 1).2 : ℝ) / (![1, 1] : Fin 2 → ℝ) (S.posEnumEquiv 1).1 at hω
  rw [isotropic_two_freq_eq_one, div_one] at hω
  have hge : 1 ≤ S.omegaSeq ((ShiftedIndex.posHalfDim 2).shift 1) := by
    rw [hω]; exact_mod_cast (S.posEnumEquiv 1).2.pos
  let j₁ : ℕ+ := S.posEnumEquiv.symm (0, 1)
  have h1le : (1 : ℤ) ≤ (j₁ : ℤ) := by exact_mod_cast (Nat.succ_le_of_lt j₁.pos)
  have hmono := S.monotone_omegaSeq
    ((ShiftedIndex.shift_le_shift_iff (ν := ShiftedIndex.posHalfDim 2)).mpr h1le)
  have hj₁ := S.omegaSeq_pos_shift j₁
  simp only [j₁, Equiv.apply_symm_apply, PNat.val_ofNat, Nat.cast_one,
    isotropic_two_freq_eq_one, div_one] at hj₁; linarith

/-- On the two-dimensional isotropic harmonic oscillator (`m = 2`, `\varpi = (1, 1)`), at `\ell = 1`
there exists `i \in \{0, 1\}` with `\varpi_i \Omega_{1/2 + 1} =
\langle \beta^+_{-3/2}(1), e_i \rangle + 1 = 1`, falsifying strict upper inequality at rational
frequency ties. -/
theorem not_strict_upper_mainest_isotropic_two
    (S : MultiOscillatorSpectrum (![1, 1] : Fin 2 → ℝ)) :
    ∃ i : Fin 2,
      (![1, 1] : Fin 2 → ℝ) i * S.omegaSeq ((ShiftedIndex.posHalfDim 2).shift 1) = 1 ∧
      (S.betaPlus ((ShiftedIndex.negHalfDim 2).shift (-1)) 1 i : ℝ) + 1 = 1 ∧
      ¬ ((![1, 1] : Fin 2 → ℝ) i * S.omegaSeq ((ShiftedIndex.posHalfDim 2).shift 1) <
        (S.betaPlus ((ShiftedIndex.negHalfDim 2).shift (-1)) 1 i : ℝ) + 1) := by
  let i₀ : Fin 2 := S.coordIdx ((ShiftedIndex.posHalfDim 2).shift 1)
  let i : Fin 2 := if i₀ = 0 then 1 else 0
  have hb : (S.betaPlus ((ShiftedIndex.negHalfDim 2).shift (-1)) 1 i : ℝ) + 1 = 1 := by
    have hcard := S.betaPlus_negHalfDim_shift_neg_one_eq_card 1 i
    have hfilt : ((Finset.Icc (1 : ℕ) 1).filter fun j : ℕ ↦
        S.coordIdx ((ShiftedIndex.posHalfDim 2).shift (j : ℤ)) = i) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j hj ↦ by
        rw [show j = 1 by rw [Finset.mem_Icc] at hj; omega]; exact fin_two_other_ne i₀
    simp only [Nat.cast_one] at hcard; rw [hcard, hfilt]; norm_num
  have hω : (![1, 1] : Fin 2 → ℝ) i * S.omegaSeq ((ShiftedIndex.posHalfDim 2).shift 1) = 1 := by
    rw [isotropic_two_freq_eq_one, isotropic_two_omegaSeq_shift_one, mul_one]
  exact ⟨i, hω, hb, by linarith⟩

/-- On the two-dimensional isotropic harmonic oscillator (`m = 2`, `\varpi = (1, 1)`), with
`\hbar = 2`, `\kappa = (1/2, 1/2)`, and `E = 1`, we have `\Gamma(1) = 1/2 > 0 =
\kappa_{\iota(1/2)} - \kappa_{\iota(1/2 + 1)}`, showing that the one-sided upper bound on
`\Gamma(\ell)` reverses when `0 < \kappa_i < \hbar / 2`. -/
theorem not_gammaAux_upper_bound_small_kappa_isotropic_two
    (S : MultiOscillatorSpectrum (![1, 1] : Fin 2 → ℝ)) :
    let κ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (∀ i, 0 < (![1, 1] : Fin 2 → ℝ) i) ∧ (∀ i, 0 < κ i) ∧ S.gammaAux 1 κ 2 1 = 1 / 2 ∧
      κ (S.coordIdx (ShiftedIndex.posHalfDim 2)) -
        κ (S.coordIdx ((ShiftedIndex.posHalfDim 2).shift 1)) = 0 ∧
      ¬ (S.gammaAux 1 κ 2 1 ≤ κ (S.coordIdx (ShiftedIndex.posHalfDim 2)) -
        κ (S.coordIdx ((ShiftedIndex.posHalfDim 2).shift 1))) := by
  intro κ
  have hκ_val : ∀ i : Fin 2, κ i = 1 / 2 := fun i ↦ by fin_cases i <;> rfl
  have hdiff_zero : κ (S.coordIdx (ShiftedIndex.posHalfDim 2)) -
      κ (S.coordIdx ((ShiftedIndex.posHalfDim 2).shift 1)) = 0 := by rw [hκ_val, hκ_val, sub_self]
  have hgamma : S.gammaAux 1 κ 2 1 = 1 / 2 := by
    have hexp := S.gammaAux_eq_coord_diff_sub_sum 1 κ 2 1
    simp only [Nat.cast_one] at hexp; rw [hexp, hdiff_zero, zero_sub]
    have hζ : (S.betaPlus ((ShiftedIndex.negHalfDim 2).shift (-1)) 1 0 : ℝ) +
        (S.betaPlus ((ShiftedIndex.negHalfDim 2).shift (-1)) 1 1 : ℝ) = 1 := by
      have hz := S.zetaVec_betaPlus ((ShiftedIndex.negHalfDim 2).shift (-1)) 1
      rw [zetaVec_def, Fin.sum_univ_two] at hz; exact_mod_cast hz
    rw [Fin.sum_univ_two, hκ_val 0, hκ_val 1, isotropic_two_freq_eq_one 0,
      isotropic_two_freq_eq_one 1, isotropic_two_omegaSeq_shift_one S]; linarith
  exact ⟨isotropic_two_freq_pos, fun i ↦ by rw [hκ_val i]; norm_num,
    hgamma, hdiff_zero, by linarith⟩

end IsotropicCounterexamples
end Papers.arxiv_2609_39951
