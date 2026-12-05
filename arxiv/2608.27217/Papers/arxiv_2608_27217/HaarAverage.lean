module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oren Akresh, Jacob Beckey, "Tight Bounds
   for Purity and Product Testing from Partial Transposition", arXiv:2608.27217,
   https://arxiv.org/abs/2608.27217. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27217.SymmetricSubspace
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Haar Probability Measure on `U(d)` and the Symmetric-Subspace Average Identity

Constructs the normalized Haar probability measure on `Matrix.unitaryGroup ι ℂ` using the
compactness of the unitary group (`TauCeti.Topology.Algebra.UnitaryGroup`) and proves the
fundamental Haar-average identity (`main.tex` Eq. (154)–(159), Eq. (285), Eq. (397)):
`𝔼_{U ∼ Haar} [(U |i₀⟩⟨i₀| Uᴴ)^{⊗ n}] = σ^(n)`, together with the binomial Haar expansion for
the depolarized pure-state orbit `(U ρ_δ Uᴴ)^{⊗ n}` (`main.tex` Eq. (491)–(510)).

## Main definitions

* `Papers.arxiv_2608_27217.matrixIntegral`: entrywise Bochner integral of a matrix-valued
  function.
* `Papers.arxiv_2608_27217.haarUnitary`: the canonical normalized Haar probability measure on
  `Matrix.unitaryGroup ι ℂ`.
* `Papers.arxiv_2608_27217.haarPureState`: the Haar-random state vector `U |i₀⟩`.
* `Papers.arxiv_2608_27217.partialSymState`: the state `σ_{Sᶜ}^{(n - |S|)} ⊗ τ_{d, S}`.

## Main results

* `Papers.arxiv_2608_27217.haar_average_pureState_tensorPower`:
  `𝔼_{U ∼ Haar} [(|U i₀⟩⟨U i₀|)^{⊗ n}] = σ^(n)`.
* `Papers.arxiv_2608_27217.haar_average_depolarized_tensorPower`:
  `𝔼_{U ∼ Haar} [(U ((1 - δ) |i₀⟩⟨i₀| + δ τ_d) Uᴴ)^{⊗ n}] = ∑_S (1-δ)^{n-|S|} δ^{|S|} σ_{Sᶜ}⊗τ_S`.
-/

public section

namespace Papers.arxiv_2608_27217

open Matrix Finset Cslib.Quantum MeasureTheory
open scoped ComplexOrder MatrixOrder

variable {ι α : Type*}

/-! ### Entrywise Bochner integral for complex matrices -/

/-- Entrywise Bochner integral of a matrix-valued function `F : α → Matrix m n ℂ`. -/
noncomputable def matrixIntegral {m n : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : α → Matrix m n ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j => ∫ x, F x i j ∂μ

@[simp]
theorem matrixIntegral_apply {m n : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : α → Matrix m n ℂ) (i : m) (j : n) :
    matrixIntegral μ F i j = ∫ x, F x i j ∂μ := by
  rfl

/-- Left matrix multiplication commutes with `matrixIntegral`. -/
theorem mul_matrixIntegral {l m n : Type*} [Fintype m] [MeasurableSpace α] {μ : Measure α}
    (A : Matrix l m ℂ) (F : α → Matrix m n ℂ)
    (hF : ∀ k j, Integrable (fun x => F x k j) μ) :
    A * matrixIntegral μ F = matrixIntegral μ (fun x => A * F x) := by
  ext i j
  rw [Matrix.mul_apply, matrixIntegral_apply]
  simp_rw [matrixIntegral_apply, Matrix.mul_apply, ← integral_const_mul]
  rw [← integral_finsetSum]
  intro k _
  exact (hF k j).const_mul (A i k)

/-- Right matrix multiplication commutes with `matrixIntegral`. -/
theorem matrixIntegral_mul {l m n : Type*} [Fintype m] [MeasurableSpace α] {μ : Measure α}
    (F : α → Matrix l m ℂ) (B : Matrix m n ℂ)
    (hF : ∀ i k, Integrable (fun x => F x i k) μ) :
    matrixIntegral μ F * B = matrixIntegral μ (fun x => F x * B) := by
  ext i j
  rw [Matrix.mul_apply, matrixIntegral_apply]
  simp_rw [matrixIntegral_apply, Matrix.mul_apply, ← integral_mul_const]
  rw [← integral_finsetSum]
  intro k _
  exact (hF i k).mul_const (B k j)

/-- Trace commutes with `matrixIntegral`. -/
theorem trace_matrixIntegral {m : Type*} [Fintype m] [MeasurableSpace α] {μ : Measure α}
    (F : α → Matrix m m ℂ) (hF : ∀ i, Integrable (fun x => F x i i) μ) :
    (matrixIntegral μ F).trace = ∫ x, (F x).trace ∂μ := by
  simp only [Matrix.trace, Matrix.diag_apply, matrixIntegral_apply]
  rw [← integral_finsetSum]
  intro i _
  exact hF i

/-- The real part of `tr(M * matrixIntegral μ F)` equals `∫ x, (M * F x).trace.re ∂μ`. -/
theorem re_trace_mul_matrixIntegral {m : Type*} [Fintype m] [MeasurableSpace α] {μ : Measure α}
    (M : Matrix m m ℂ) (F : α → Matrix m m ℂ)
    (hF : ∀ i j, Integrable (fun x => F x i j) μ) :
    (M * matrixIntegral μ F).trace.re = ∫ x, (M * F x).trace.re ∂μ := by
  rw [mul_matrixIntegral M F hF, trace_matrixIntegral]
  · exact (Complex.reCLM.integral_comp_comm (by
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
      exact (hF k i).const_mul (M i k))).symm
  · intro i
    refine integrable_finsetSum _ fun k _ => ?_
    exact (hF k i).const_mul (M i k)

/-- `matrixIntegral` commutes with finite sums. -/
theorem matrixIntegral_finset_sum {m n β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (F : β → α → Matrix m n ℂ)
    (hF : ∀ b ∈ s, ∀ i j, Integrable (fun x => F b x i j) μ) :
    matrixIntegral μ (fun x => ∑ b ∈ s, F b x) = ∑ b ∈ s, matrixIntegral μ (F b) := by
  ext i j
  simp only [matrixIntegral_apply, Matrix.sum_apply]
  exact integral_finsetSum s fun b hb => hF b hb i j

/-- `matrixIntegral` commutes with scalar multiplication. -/
theorem matrixIntegral_smul {m n : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℂ) (F : α → Matrix m n ℂ) :
    matrixIntegral μ (fun x => c • F x) = c • matrixIntegral μ F := by
  ext i j
  simp only [matrixIntegral_apply, Matrix.smul_apply, smul_eq_mul, integral_const_mul]

/-! ### Canonical Haar probability measure on `Matrix.unitaryGroup ι ℂ` -/

/-- The full space `Set.univ` as a `PositiveCompacts` of the compact group
`Matrix.unitaryGroup ι ℂ`. -/
def unitaryUnivPositiveCompacts (ι : Type*) [Fintype ι] [DecidableEq ι] :
    TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup ι ℂ) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- The canonical normalized **Haar probability measure** on `Matrix.unitaryGroup ι ℂ`
(using the Borel measurable space). -/
noncomputable def haarUnitary (ι : Type*) [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (Matrix.unitaryGroup ι ℂ)] [BorelSpace (Matrix.unitaryGroup ι ℂ)] :
    Measure (Matrix.unitaryGroup ι ℂ) :=
  Measure.haarMeasure (unitaryUnivPositiveCompacts ι)

/-- `haarUnitary ι` is a Haar measure. -/
theorem isHaarMeasure_haarUnitary (ι : Type*) [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (Matrix.unitaryGroup ι ℂ)] [BorelSpace (Matrix.unitaryGroup ι ℂ)] :
    Measure.IsHaarMeasure (haarUnitary ι) :=
  Measure.isHaarMeasure_haarMeasure (unitaryUnivPositiveCompacts ι)

/-- `haarUnitary ι` is a probability measure. -/
theorem isProbabilityMeasure_haarUnitary (ι : Type*) [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (Matrix.unitaryGroup ι ℂ)] [BorelSpace (Matrix.unitaryGroup ι ℂ)] :
    IsProbabilityMeasure (haarUnitary ι) := by
  constructor
  exact Measure.haarMeasure_self (K₀ := unitaryUnivPositiveCompacts ι)

/-! ### Haar-random pure state `U |i₀⟩` -/

/-- The column vector `U |i₀⟩ ∈ EuclideanSpace ℂ ι` for a unitary matrix `U`. -/
noncomputable def haarPureState [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (i₀ : ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => (U : Matrix ι ι ℂ) i i₀

@[simp]
theorem haarPureState_apply [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (i₀ i : ι) :
    (haarPureState U i₀).ofLp i = (U : Matrix ι ι ℂ) i i₀ := by
  rfl

/-- Every Haar-random state `U |i₀⟩` is a unit vector: `‖U |i₀⟩‖ = 1`. -/
theorem norm_haarPureState [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (i₀ : ι) : ‖haarPureState U i₀‖ = 1 := by
  have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    (mem_unitaryGroup_iff').mp U.2
  have hdiag : ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) i₀ i₀ = 1 := by
    rw [hU, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hdiag
  have hsq : ‖haarPureState U i₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hre := congrArg Complex.re hdiag
    simp only [Complex.re_sum, Complex.one_re, Matrix.conjTranspose_apply] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [haarPureState_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hnn : 0 ≤ ‖haarPureState U i₀‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖haarPureState U i₀‖ - 1)]

/-- `|U i₀⟩⟨U i₀| = U |i₀⟩⟨i₀| Uᴴ`. -/
theorem pureState_haarPureState_eq_conj [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (i₀ : ι) :
    pureState (haarPureState U i₀) =
      (U : Matrix ι ι ℂ) * pureState (ket i₀) * (U : Matrix ι ι ℂ)ᴴ := by
  ext i j
  rw [pureState_apply, haarPureState_apply, haarPureState_apply, Matrix.mul_apply]
  have hleft : ∀ k, ((U : Matrix ι ι ℂ) * pureState (ket i₀)) i k =
      (U : Matrix ι ι ℂ) i i₀ * star ((ket i₀).ofLp k) := by
    intro k
    rw [Matrix.mul_apply]
    simp_rw [pureState_apply]
    rw [Finset.sum_eq_single i₀]
    · simp [ket]
    · intro a _ ha
      simp [ket, ha]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [hleft]
  rw [Finset.sum_eq_single i₀]
  · simp [ket, Matrix.conjTranspose_apply]
  · intro k _ hk
    simp [ket, hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `pureState (haarPureState (V * U) i₀) = V * pureState (haarPureState U i₀) * Vᴴ`. -/
theorem pureState_haarPureState_mul [Fintype ι] [DecidableEq ι]
    (V U : Matrix.unitaryGroup ι ℂ) (i₀ : ι) :
    pureState (haarPureState (V * U) i₀) =
      (V : Matrix ι ι ℂ) * pureState (haarPureState U i₀) * (V : Matrix ι ι ℂ)ᴴ := by
  rw [pureState_haarPureState_eq_conj, pureState_haarPureState_eq_conj, UnitaryGroup.mul_apply,
    conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-! ### Diagonal phase unitaries and discrete Fourier transform unitary -/

/-- The diagonal unitary matrix multiplying coordinate `a` by `exp(θ * I)` and fixing all other
coordinates. -/
private noncomputable def diagPhaseUnitary [Fintype ι] [DecidableEq ι] (a : ι) (θ : ℝ) :
    Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.diagonal fun b => if b = a then Complex.exp ((θ : ℂ) * Complex.I) else 1, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext b
    by_cases hb : b = a
    · subst hb
      simp only [↓reduceIte, Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      have h0 : (θ : ℂ) * Complex.I + (θ : ℂ) * -Complex.I = 0 := by ring
      rw [h0, Complex.exp_zero]
    · simp [hb]⟩

/-- The discrete Fourier transform unitary on `ι` with first column equal to `d^{-1/2} (1, ..., 1)`
at index `i₀`. -/
private noncomputable def dftUnitary [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    Matrix.unitaryGroup ι ℂ :=
  let d := Fintype.card ι
  let e0 := Fintype.equivFin ι
  let e : ι ≃ Fin d := e0.trans (Equiv.swap (e0 i₀) ⟨0, Fintype.card_pos_iff.mpr ⟨i₀⟩⟩)
  ⟨Matrix.of fun j k =>
      ((Real.sqrt (d : ℝ) : ℂ)⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I * ((e j).1 : ℂ) * ((e k).1 : ℂ) / (d : ℂ)), by
    have hd_pos : 0 < d := Fintype.card_pos_iff.mpr ⟨i₀⟩
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hsqrt_sq : ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * ((Real.sqrt (d : ℝ) : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      push_cast; rfl
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    set ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * ((e b).1 - (e a).1 : ℂ) / ↑d)
    have hsum_term :
        (∑ j : ι,
          (Matrix.of fun j k =>
              ((Real.sqrt (d : ℝ) : ℂ)⁻¹) *
                Complex.exp (2 * ↑Real.pi * Complex.I * ((e j).1 : ℂ) * ((e k).1 : ℂ) / (d : ℂ)))ᴴ
            a j *
          (Matrix.of fun j k =>
              ((Real.sqrt (d : ℝ) : ℂ)⁻¹) *
                Complex.exp (2 * ↑Real.pi * Complex.I * ((e j).1 : ℂ) * ((e k).1 : ℂ) / (d : ℂ)))
            j b) =
        ∑ j : ι, (d : ℂ)⁻¹ * ζ ^ (e j).1 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_inv₀,
        Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_div₀, map_mul,
        Complex.conj_I, Complex.conj_natCast, map_ofNat]
      calc
        (↑√↑d)⁻¹ * Complex.exp (2 * ↑Real.pi * -Complex.I * ↑(e j).1 * ↑(e a).1 / ↑d) *
            ((↑√↑d)⁻¹ * Complex.exp (2 * ↑Real.pi * Complex.I * ↑(e j).1 * ↑(e b).1 / ↑d))
            = ((↑√↑d)⁻¹ * (↑√↑d)⁻¹) *
                (Complex.exp (2 * ↑Real.pi * -Complex.I * ↑(e j).1 * ↑(e a).1 / ↑d) *
                  Complex.exp (2 * ↑Real.pi * Complex.I * ↑(e j).1 * ↑(e b).1 / ↑d)) := by ring
        _ = (d : ℂ)⁻¹ *
              Complex.exp (2 * ↑Real.pi * -Complex.I * ↑(e j).1 * ↑(e a).1 / ↑d +
                2 * ↑Real.pi * Complex.I * ↑(e j).1 * ↑(e b).1 / ↑d) := by
                  rw [hsqrt_sq, Complex.exp_add]
        _ = (d : ℂ)⁻¹ *
              Complex.exp (((e j).1 : ℕ) *
                (2 * ↑Real.pi * Complex.I * ((e b).1 - (e a).1 : ℂ) / ↑d)) := by
                  congr 2; ring
        _ = (d : ℂ)⁻¹ * ζ ^ (e j).1 := by
                  rw [Complex.exp_nat_mul]
    rw [hsum_term, ← Finset.mul_sum]
    have hsum_range : (∑ j : ι, ζ ^ (e j).1) = ∑ k ∈ Finset.range d, ζ ^ k := by
      rw [Fintype.sum_equiv e _ (fun k : Fin d => ζ ^ k.1) (fun _ => rfl)]
      exact Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) d
    rw [hsum_range]
    by_cases hab : a = b
    · subst hab
      have hζ1 : ζ = 1 := by
        dsimp only [ζ]
        rw [sub_self, mul_zero, zero_div, Complex.exp_zero]
      rw [ite_eq_left rfl, hζ1]
      simp [inv_mul_cancel₀ hd_ne]
    · rw [ite_eq_right hab]
      have hne_val : (e b).1 ≠ (e a).1 := fun h => hab (e.injective (Fin.ext h.symm))
      have hζ_ne : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hdiff : ((e b).1 - (e a).1 : ℂ) = (k : ℂ) * (d : ℂ) := by
          have hmul := congrArg (· * (d : ℂ)) hk
          have hlhs : 2 * ↑Real.pi * Complex.I * ((e b).1 - (e a).1 : ℂ) / ↑d * ↑d =
              2 * ↑Real.pi * Complex.I * ((e b).1 - (e a).1 : ℂ) := div_mul_cancel₀ _ hd_ne
          rw [hlhs] at hmul
          have hmul' : (2 * ↑Real.pi * Complex.I) * ((e b).1 - (e a).1 : ℂ) =
              (2 * ↑Real.pi * Complex.I) * ((k : ℂ) * (d : ℂ)) := by
            linear_combination hmul
          exact mul_left_cancel₀ hpi hmul'
        have hint : ((e b).1 : ℤ) - ((e a).1 : ℤ) = k * (d : ℤ) := by
          exact_mod_cast hdiff
        have hlt1 : ((e b).1 : ℤ) < (d : ℤ) := by exact_mod_cast (e b).2
        have hlt2 : ((e a).1 : ℤ) < (d : ℤ) := by exact_mod_cast (e a).2
        have hnn1 : (0 : ℤ) ≤ (e b).1 := Int.natCast_nonneg _
        have hnn2 : (0 : ℤ) ≤ (e a).1 := Int.natCast_nonneg _
        have hk0 : k = 0 := by nlinarith
        subst hk0
        have heq_int : ((e b).1 : ℤ) = ((e a).1 : ℤ) := by omega
        exact hne_val (Int.ofNat.inj heq_int)
      have hζ_pow : ζ ^ d = 1 := by
        rw [← Complex.exp_nat_mul]
        have hexp : (d : ℂ) * (2 * ↑Real.pi * Complex.I * ((e b).1 - (e a).1 : ℂ) / ↑d) =
            (((e b).1 : ℤ) - ((e a).1 : ℤ) : ℤ) * (2 * ↑Real.pi * Complex.I) := by
          push_cast
          field_simp [hd_ne]
        rw [hexp, Complex.exp_eq_one_iff]
        exact ⟨((e b).1 : ℤ) - ((e a).1 : ℤ), rfl⟩
      rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, mul_zero]⟩

private theorem dftUnitary_col_i0 [Fintype ι] [DecidableEq ι] (i₀ j : ι) :
    (dftUnitary i₀ : Matrix ι ι ℂ) j i₀ = ((Real.sqrt (Fintype.card ι : ℝ) : ℂ)⁻¹) := by
  simp [dftUnitary]

/-! ### Main Haar-average identity (`main.tex` Eq. (159), Eq. (285), Eq. (397)) -/

/-- Helper: two functions `x, y : Fin n → ι` with identical fiber counts differ by a
permutation of `Fin n`. -/
private theorem exists_perm_comp_eq_of_count_eq [DecidableEq ι] {n : ℕ} (x y : Fin n → ι)
    (hcount : ∀ a : ι,
      (Finset.univ.filter fun k : Fin n => x k = a).card =
        (Finset.univ.filter fun k : Fin n => y k = a).card) :
    ∃ π : Equiv.Perm (Fin n), x ∘ ⇑π = y := by
  have hfib : ∀ a : ι, Fintype.card {k : Fin n // y k = a} = Fintype.card {k : Fin n // x k = a} :=
    fun a => by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact (hcount a).symm
  let eFib : ∀ a : ι, {k : Fin n // y k = a} ≃ {k : Fin n // x k = a} :=
    fun a => Fintype.equivOfCardEq (hfib a)
  let π : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv y).symm.trans
      ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv x))
  refine ⟨π, funext fun k => ?_⟩
  change x ((eFib (y k) ⟨k, rfl⟩).1) = y k
  exact (eFib (y k) ⟨k, rfl⟩).2

/-- Helper: row sums of `symProj ι n` equal `1`. -/
private theorem sum_symProj_row [Fintype ι] [DecidableEq ι] (n : ℕ) (y : Fin n → ι) :
    ∑ x : Fin n → ι, symProj ι n y x = 1 := by
  have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp_rw [symProj_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ π : Equiv.Perm (Fin n),
      (∑ x : Fin n → ι, if y ∘ ⇑π = x then (1 : ℂ) else 0) = 1 := by
    intro π
    rw [Finset.sum_eq_single (y ∘ ⇑π)]
    · simp
    · intro x _ hx; exact ite_eq_right (Ne.symm hx)
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_one, inv_mul_cancel₀ hfac]

/-- Helper: diagonal entries of `symProj ι n` are nonzero. -/
private theorem symProj_diag_ne_zero [DecidableEq ι] (n : ℕ) (y : Fin n → ι) :
    symProj ι n y y ≠ 0 := by
  have hre : (symProj ι n y y).re =
      ((Nat.factorial n : ℝ)⁻¹) *
        ∑ π : Equiv.Perm (Fin n), if y ∘ ⇑π = y then (1 : ℝ) else 0 := by
    rw [symProj_apply]
    rw [show (Nat.factorial n : ℂ)⁻¹ = (((Nat.factorial n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases h : y ∘ ⇑π = y <;> simp [h]
  have hsum_pos : (0 : ℝ) < ∑ π : Equiv.Perm (Fin n), if y ∘ ⇑π = y then (1 : ℝ) else 0 := by
    have h1 : (1 : ℝ) ≤ ∑ π : Equiv.Perm (Fin n), if y ∘ ⇑π = y then (1 : ℝ) else 0 := by
      have hmem : (1 : Equiv.Perm (Fin n)) ∈ Finset.univ := Finset.mem_univ 1
      calc
        (1 : ℝ) = (if y ∘ ⇑(1 : Equiv.Perm (Fin n)) = y then (1 : ℝ) else 0) := by simp
        _ ≤ ∑ π : Equiv.Perm (Fin n), if y ∘ ⇑π = y then (1 : ℝ) else 0 :=
          Finset.single_le_sum
            (f := fun π : Equiv.Perm (Fin n) => if y ∘ ⇑π = y then (1 : ℝ) else 0)
            (fun π _ => by split_ifs <;> norm_num) hmem
    linarith
  have hre_pos : 0 < (symProj ι n y y).re := by
    rw [hre]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))) hsum_pos
  intro hzero
  rw [hzero, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

/-- Continuity of the matrix entry `U ↦ (tensorPower n (pureState (haarPureState U i₀))) x y`. -/
theorem continuous_tensorPower_pureState_haarPureState_entry [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (n : ℕ) (x y : Fin n → ι) :
    Continuous fun U : Matrix.unitaryGroup ι ℂ =>
      tensorPower n (pureState (haarPureState U i₀)) x y := by
  have hfun : (fun U : Matrix.unitaryGroup ι ℂ =>
      tensorPower n (pureState (haarPureState U i₀)) x y) =
      fun U : Matrix.unitaryGroup ι ℂ =>
        ∏ k : Fin n, (U : Matrix ι ι ℂ) (x k) i₀ * star ((U : Matrix ι ι ℂ) (y k) i₀) := by
    funext U
    simp [tensorPower_apply, pureState_apply, haarPureState_apply]
  rw [hfun]
  refine continuous_finsetProd _ fun k _ => Continuous.mul ?_ ?_
  · exact ((continuous_apply i₀).comp ((continuous_apply (x k)).comp continuous_subtype_val))
  · exact continuous_star.comp
      ((continuous_apply i₀).comp ((continuous_apply (y k)).comp continuous_subtype_val))

/-- Integrability of every entry of `U ↦ (|U i₀⟩⟨U i₀|)^{⊗ n}` with respect to any finite Borel
measure on `Matrix.unitaryGroup ι ℂ`. -/
theorem integrable_tensorPower_pureState_haarPureState_entry [Fintype ι] [DecidableEq ι]
    (i₀ : ι) [MeasurableSpace (Matrix.unitaryGroup ι ℂ)] [BorelSpace (Matrix.unitaryGroup ι ℂ)]
    (μ : Measure (Matrix.unitaryGroup ι ℂ)) [IsFiniteMeasure μ]
    (n : ℕ) (x y : Fin n → ι) :
    Integrable (fun U : Matrix.unitaryGroup ι ℂ =>
      tensorPower n (pureState (haarPureState U i₀)) x y) μ :=
  (continuous_tensorPower_pureState_haarPureState_entry i₀ n x y).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **Haar-average identity** (`main.tex` Eq. (154)–(159), Eq. (285), Eq. (397)):
for any Haar probability measure `μ` on `Matrix.unitaryGroup ι ℂ` and any reference basis
index `i₀ : ι`, the `n`-copy Haar average of `(|U i₀⟩⟨U i₀|)^{⊗ n}` equals `σ^(n) = Π_n / D_n`. -/
theorem haar_average_pureState_tensorPower [Fintype ι] [DecidableEq ι] (i₀ : ι)
    [MeasurableSpace (Matrix.unitaryGroup ι ℂ)] [BorelSpace (Matrix.unitaryGroup ι ℂ)]
    (μ : Measure (Matrix.unitaryGroup ι ℂ)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (n : ℕ) :
    matrixIntegral μ (fun U : Matrix.unitaryGroup ι ℂ =>
      tensorPower n (pureState (haarPureState U i₀))) = symState ι n := by
  have : Nonempty ι := ⟨i₀⟩
  let F : Matrix.unitaryGroup ι ℂ → Matrix (Fin n → ι) (Fin n → ι) ℂ :=
    fun U => tensorPower n (pureState (haarPureState U i₀))
  have hF_int : ∀ x y, Integrable (fun U => F U x y) μ :=
    integrable_tensorPower_pureState_haarPureState_entry i₀ μ n
  let E : Matrix (Fin n → ι) (Fin n → ι) ℂ := matrixIntegral μ F
  -- Step 1: Unitary equivariance `V^{⊗ n} * E = E * V^{⊗ n}` by left-invariance of Haar measure.
  have hE_comm : ∀ V : Matrix.unitaryGroup ι ℂ,
      tensorPower n (V : Matrix ι ι ℂ) * E = E * tensorPower n (V : Matrix ι ι ℂ) := by
    intro V
    have hV_unit' : (tensorPower n (V : Matrix ι ι ℂ))ᴴ * tensorPower n (V : Matrix ι ι ℂ) = 1 := by
      rw [tensorPower_conjTranspose, ← tensorPower_mul, ← star_eq_conjTranspose,
        (mem_unitaryGroup_iff').mp V.2, tensorPower_one]
    have hF_mul : ∀ U : Matrix.unitaryGroup ι ℂ,
        F (V * U) = tensorPower n (V : Matrix ι ι ℂ) * F U *
          (tensorPower n (V : Matrix ι ι ℂ))ᴴ := by
      intro U
      simp only [F, pureState_haarPureState_mul, tensorPower_mul, tensorPower_conjTranspose]
    have hconj : tensorPower n (V : Matrix ι ι ℂ) * E *
        (tensorPower n (V : Matrix ι ι ℂ))ᴴ = E := by
      rw [mul_matrixIntegral _ F hF_int, matrixIntegral_mul _ _ (fun x y => by
        simp_rw [Matrix.mul_apply]
        exact integrable_finsetSum _ fun z _ => (hF_int z y).const_mul _)]
      ext x y
      simp only [matrixIntegral_apply, ← hF_mul]
      exact integral_mul_left_eq_self (fun U => F U x y) V
    calc
      tensorPower n (V : Matrix ι ι ℂ) * E
          = (tensorPower n (V : Matrix ι ι ℂ) * E * (tensorPower n (V : Matrix ι ι ℂ))ᴴ) *
              tensorPower n (V : Matrix ι ι ℂ) := by
                simp only [Matrix.mul_assoc, hV_unit', Matrix.mul_one]
      _ = E * tensorPower n (V : Matrix ι ι ℂ) := by rw [hconj]
  -- Step 2: Entrywise permutation invariance `E x (y ∘ π) = E x y`.
  have hE_perm_right : ∀ (x y : Fin n → ι) (π : Equiv.Perm (Fin n)), E x (y ∘ ⇑π) = E x y := by
    intro x y π
    simp only [E, matrixIntegral_apply]
    congr 1
    funext U
    simp only [F, tensorPower_apply, pureState_apply, haarPureState_apply, Finset.prod_mul_distrib]
    congr 1
    exact Fintype.prod_equiv π _ _ fun _ => rfl
  -- Step 3: Diagonal phase unitaries force `E x y = 0` whenever fiber counts differ.
  have hE_zero_of_count_ne : ∀ (x y : Fin n → ι) (a : ι),
      (Finset.univ.filter fun k : Fin n => x k = a).card ≠
        (Finset.univ.filter fun k : Fin n => y k = a).card → E x y = 0 := by
    intro x y a hne
    set θ : ℝ := Real.pi / ((n : ℝ) + 1)
    let V := diagPhaseUnitary a θ
    have hcomm_xy := congrFun (congrFun (hE_comm V) x) y
    have hV_diag : ∀ u v : Fin n → ι,
        tensorPower n (V : Matrix ι ι ℂ) u v =
          if u = v then
            Complex.exp (((Finset.univ.filter fun k : Fin n => u k = a).card : ℂ) *
              (θ : ℂ) * Complex.I)
          else 0 := by
      intro u v
      rw [tensorPower_apply]
      by_cases huv : u = v
      · subst huv
        rw [ite_eq_left rfl]
        have hprod :
            (∏ k : Fin n, (V : Matrix ι ι ℂ) (u k) (u k)) =
              ∏ k ∈ Finset.univ.filter (fun k : Fin n => u k = a),
                Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin n => u k = a)]
          have h1 : (∏ k ∈ Finset.univ.filter (fun k : Fin n => u k = a),
              (V : Matrix ι ι ℂ) (u k) (u k)) =
              ∏ k ∈ Finset.univ.filter (fun k : Fin n => u k = a),
                Complex.exp ((θ : ℂ) * Complex.I) := by
            refine Finset.prod_congr rfl fun k hk => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp [V, diagPhaseUnitary, hk]
          have h2 : (∏ k ∈ Finset.univ.filter (fun k : Fin n => ¬ u k = a),
              (V : Matrix ι ι ℂ) (u k) (u k)) = 1 := by
            refine Finset.prod_eq_one fun k hk => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp [V, diagPhaseUnitary, hk]
          rw [h1, h2, mul_one]
        rw [hprod, Finset.prod_const, ← Complex.exp_nat_mul]
        congr 1; ring
      · rw [ite_eq_right huv]
        have hex : ∃ k : Fin n, u k ≠ v k := by
          by_contra hall
          push Not at hall
          exact huv (funext hall)
        obtain ⟨k, hk⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by
          simp [V, diagPhaseUnitary, Matrix.diagonal_apply_ne _ hk])
    rw [Matrix.mul_apply, Matrix.mul_apply] at hcomm_xy
    simp_rw [hV_diag] at hcomm_xy
    rw [Finset.sum_eq_single x (fun z _ hz => by rw [ite_eq_right (Ne.symm hz), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)] at hcomm_xy
    rw [Finset.sum_eq_single y (fun z _ hz => by rw [ite_eq_right hz, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)] at hcomm_xy
    simp only [↓reduceIte] at hcomm_xy
    set cx := (Finset.univ.filter fun k : Fin n => x k = a).card
    set cy := (Finset.univ.filter fun k : Fin n => y k = a).card
    have hphase_ne :
        Complex.exp ((cx : ℂ) * (θ : ℂ) * Complex.I) ≠
          Complex.exp ((cy : ℂ) * (θ : ℂ) * Complex.I) := by
      intro heq
      have hdiv : Complex.exp (((cx : ℂ) - (cy : ℂ)) * (θ : ℂ) * Complex.I) = 1 := by
        have hsub : ((cx : ℂ) - (cy : ℂ)) * (θ : ℂ) * Complex.I =
            (cx : ℂ) * (θ : ℂ) * Complex.I - (cy : ℂ) * (θ : ℂ) * Complex.I := by ring
        rw [hsub, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
      rw [Complex.exp_eq_one_iff] at hdiv
      obtain ⟨k, hk⟩ := hdiv
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hEqC : ((cx : ℂ) - (cy : ℂ)) = 2 * (k : ℂ) * ((n : ℂ) + 1) := by
        have hmul := congrArg (· * ((n : ℂ) + 1)) hk
        have hlhs : ((cx : ℂ) - (cy : ℂ)) * (θ : ℂ) * Complex.I * ((n : ℂ) + 1) =
            ((cx : ℂ) - (cy : ℂ)) * (Real.pi : ℂ) * Complex.I := by
          simp only [θ]
          push_cast
          field_simp [hn1]
        rw [hlhs] at hmul
        have hfac : ((Real.pi : ℂ) * Complex.I) ≠ 0 := mul_ne_zero hpi hI
        apply mul_right_cancel₀ hfac
        linear_combination hmul
      have hEqZ : (cx : ℤ) - (cy : ℤ) = 2 * k * ((n : ℤ) + 1) := by
        exact_mod_cast hEqC
      have hcx_le : (cx : ℤ) ≤ n := by
        have : cx ≤ Fintype.card (Fin n) := Finset.card_le_univ _
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      have hcy_le : (cy : ℤ) ≤ n := by
        have : cy ≤ Fintype.card (Fin n) := Finset.card_le_univ _
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      have hk0 : k = 0 := by nlinarith
      subst hk0
      have hEqNat : cx = cy := Int.ofNat.inj (by omega)
      exact hne hEqNat
    have hsub0 : (Complex.exp ((cx : ℂ) * (θ : ℂ) * Complex.I) -
        Complex.exp ((cy : ℂ) * (θ : ℂ) * Complex.I)) * E x y = 0 := by
      linear_combination hcomm_xy
    exact (mul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr hphase_ne)
  -- Step 4: Entrywise proportionality `E x y = λ(x) * symProj ι n x y`.
  let lam : (Fin n → ι) → ℂ := fun x => E x x / symProj ι n x x
  have hE_eq_lam : ∀ x y : Fin n → ι, E x y = lam x * symProj ι n x y := by
    intro x y
    by_cases hperm : ∃ π : Equiv.Perm (Fin n), x ∘ ⇑π = y
    · obtain ⟨π, rfl⟩ := hperm
      have hsym_eq : symProj ι n x (x ∘ ⇑π) = symProj ι n x x := by
        have hmul := congrFun (congrFun (symProj_mul_permOp (ι := ι) n π) x) (x ∘ ⇑π)
        rw [Matrix.mul_apply] at hmul
        simp_rw [permOp_apply] at hmul
        rw [Finset.sum_eq_single x] at hmul
        · simp only [↓reduceIte, mul_one] at hmul
          exact hmul.symm
        · intro z _ hz
          have hne : z ∘ ⇑π ≠ x ∘ ⇑π := fun h => hz (funext fun k => by
            have hk := congrFun h (π.symm k); simpa using hk)
          rw [ite_eq_right hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hE_perm_right, hsym_eq]
      dsimp only [lam]
      exact (div_mul_cancel₀ _ (symProj_diag_ne_zero n x)).symm
    · have hcount_ne : ∃ a : ι,
          (Finset.univ.filter fun k : Fin n => x k = a).card ≠
            (Finset.univ.filter fun k : Fin n => y k = a).card := by
        by_contra hall
        push Not at hall
        exact hperm (exists_perm_comp_eq_of_count_eq x y hall)
      obtain ⟨a, ha⟩ := hcount_ne
      have hsym0 : symProj ι n x y = 0 := by
        rw [symProj_apply]
        have hsum0 : ∑ π : Equiv.Perm (Fin n), (if x ∘ ⇑π = y then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun π _ => ite_eq_right (fun h => hperm ⟨π, h⟩)
        rw [hsum0, mul_zero]
      rw [hE_zero_of_count_ne x y a ha, hsym0, mul_zero]
  -- Step 5: DFT unitary forces `lam y = lam (fun _ => i₀)` for every `y`.
  let x₀ : Fin n → ι := fun _ => i₀
  have hlam_const : ∀ y : Fin n → ι, lam y = lam x₀ := by
    intro y
    let V := dftUnitary i₀
    have hcomm_y := congrFun (congrFun (hE_comm V) y) x₀
    rw [Matrix.mul_apply, Matrix.mul_apply] at hcomm_y
    have hcol : ∀ u : Fin n → ι,
        tensorPower n (V : Matrix ι ι ℂ) u x₀ =
          ((Real.sqrt (Fintype.card ι : ℝ) : ℂ)⁻¹) ^ n := by
      intro u
      rw [tensorPower_apply]
      have hconst : ∀ k : Fin n, (V : Matrix ι ι ℂ) (u k) (x₀ k) =
          ((Real.sqrt (Fintype.card ι : ℝ) : ℂ)⁻¹) := fun k => dftUnitary_col_i0 i₀ (u k)
      simp_rw [hconst]
      simp
    have hlhs : (∑ z : Fin n → ι, tensorPower n (V : Matrix ι ι ℂ) y z * E z x₀) =
        ((Real.sqrt (Fintype.card ι : ℝ) : ℂ)⁻¹) ^ n * lam x₀ := by
      have hEz : ∀ z : Fin n → ι, z ≠ x₀ → E z x₀ = 0 := by
        intro z hz
        rw [hE_eq_lam]
        have hsym0 : symProj ι n z x₀ = 0 := by
          rw [symProj_apply]
          have hsum0 : ∑ π : Equiv.Perm (Fin n), (if z ∘ ⇑π = x₀ then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun π _ => by
              have hne : z ∘ ⇑π ≠ x₀ := by
                intro h
                apply hz
                funext k
                have hk := congrFun h (π.symm k)
                simpa [x₀] using hk
              exact ite_eq_right hne
          rw [hsum0, mul_zero]
        rw [hsym0, mul_zero]
      rw [Finset.sum_eq_single x₀ (fun z _ hz => by rw [hEz z hz, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [hcol y, hE_eq_lam]
      have hsym1 : symProj ι n x₀ x₀ = 1 := by
        have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        rw [symProj_apply]
        have hcomp : ∀ π : Equiv.Perm (Fin n), x₀ ∘ ⇑π = x₀ := fun π => funext fun _ => rfl
        simp_rw [hcomp]
        simp only [↓reduceIte]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          mul_one, inv_mul_cancel₀ hfac]
      rw [hsym1, mul_one]
    have hrhs : (∑ z : Fin n → ι, E y z * tensorPower n (V : Matrix ι ι ℂ) z x₀) =
        lam y * ((Real.sqrt (Fintype.card ι : ℝ) : ℂ)⁻¹) ^ n := by
      simp_rw [hcol, hE_eq_lam]
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_symProj_row, mul_one]
    rw [hlhs, hrhs] at hcomm_y
    have hpow_ne : (((Real.sqrt (Fintype.card ι : ℝ) : ℂ)⁻¹) ^ n) ≠ 0 := by
      apply pow_ne_zero
      apply inv_ne_zero
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    apply mul_right_cancel₀ hpow_ne
    linear_combination hcomm_y.symm
  -- Step 6: Conclude `E = lam x₀ • symProj ι n` and determine `lam x₀ = D_n⁻¹` by taking trace.
  have hE_smul : E = lam x₀ • symProj ι n := by
    ext x y
    rw [Matrix.smul_apply, smul_eq_mul, hE_eq_lam, hlam_const x]
  have hE_tr : E.trace = 1 := by
    rw [trace_matrixIntegral F (fun x => hF_int x x)]
    have htr1 : ∀ U : Matrix.unitaryGroup ι ℂ, (F U).trace = 1 := by
      intro U
      simp only [F, trace_tensorPower, trace_pureState, norm_haarPureState, one_pow,
        Complex.ofReal_one]
    simp_rw [htr1, integral_const, probReal_univ, one_smul]
  have hD_ne : (symDim (Fintype.card ι) n : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (symDim_pos (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero) n).ne'
  have hlam0 : lam x₀ = (symDim (Fintype.card ι) n : ℂ)⁻¹ := by
    have htr := congrArg Matrix.trace hE_smul
    rw [hE_tr, trace_smul, smul_eq_mul, trace_symProj] at htr
    exact eq_inv_of_mul_eq_one_left htr.symm
  change E = symState ι n
  rw [hE_smul, hlam0, symState_eq_smul_symProj]

/-! ### Partial symmetric states `σ_{Sᶜ}^{(n - |S|)} ⊗ τ_{d, S}` and depolarized Haar expansion -/

/-- The state `σ_{Sᶜ}^{(n - |S|)} ⊗ τ_{d, S}` on `Fin n → ι`, where registers in `S` carry
the maximally mixed state `τ_d` and registers in `Sᶜ` carry the symmetric state `σ^{(n - |S|)}`
(`main.tex` Eq. (506)). -/
noncomputable def partialSymState (ι : Type*) [Fintype ι] [DecidableEq ι] {n : ℕ}
    (S : Finset (Fin n)) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun x y =>
    (∏ i ∈ S, maxMixed ι (x i) (y i)) *
      (((Nat.factorial (n - S.card) : ℂ) * (symDim (Fintype.card ι) (n - S.card) : ℂ))⁻¹ *
        ∑ π : Equiv.Perm {i : Fin n // i ∉ S},
          if (fun i => x i.1) ∘ ⇑π = (fun i => y i.1) then (1 : ℂ) else 0)

@[simp]
theorem partialSymState_apply [Fintype ι] [DecidableEq ι] {n : ℕ} (S : Finset (Fin n))
    (x y : Fin n → ι) :
    partialSymState ι S x y =
      (∏ i ∈ S, maxMixed ι (x i) (y i)) *
        (((Nat.factorial (n - S.card) : ℂ) * (symDim (Fintype.card ι) (n - S.card) : ℂ))⁻¹ *
          ∑ π : Equiv.Perm {i : Fin n // i ∉ S},
            if (fun i => x i.1) ∘ ⇑π = (fun i => y i.1) then (1 : ℂ) else 0) := by
  rfl

/-- For the tail set `S = {j : Fin n | n - s ≤ j.1}` (`s ≤ n`), `partialSymState ι S` equals
`tensorWithTail (Nat.sub_le n s) (symState ι (n - s)) (maxMixed ι)`. -/
theorem partialSymState_tail_eq_tensorWithTail [Fintype ι] [DecidableEq ι] {n s : ℕ}
    (hs : s ≤ n) :
    partialSymState ι (Finset.univ.filter fun j : Fin n => n - s ≤ j.1) =
      tensorWithTail (Nat.sub_le n s) (symState ι (n - s)) (maxMixed ι) := by
  set S : Finset (Fin n) := Finset.univ.filter fun j : Fin n => n - s ≤ j.1
  have hScard : S.card = s := by
    have hbij : S.card = (Finset.Ico (n - s) n).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Ico.mpr ⟨hj, j.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_Ico] at hk
        refine ⟨⟨k, hk.2⟩, ?_, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hk.1
    rw [hbij, Nat.card_Ico]
    omega
  let e : Fin (n - s) ≃ {i : Fin n // i ∉ S} :=
    { toFun := fun i => ⟨Fin.castLE (Nat.sub_le n s) i, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact i.2⟩
      invFun := fun i => ⟨i.1.1, by
        have hi := i.2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
        exact hi⟩
      left_inv := fun i => Fin.ext rfl
      right_inv := fun i => Subtype.ext (Fin.ext rfl) }
  ext x y
  rw [partialSymState_apply, tensorWithTail_apply, symState_apply, symProj_apply, hScard]
  have hsum :
      (∑ π : Equiv.Perm {i : Fin n // i ∉ S},
        if (fun i => x i.1) ∘ ⇑π = (fun i => y i.1) then (1 : ℂ) else 0) =
      ∑ π' : Equiv.Perm (Fin (n - s)),
        if (fun i => x (Fin.castLE (Nat.sub_le n s) i)) ∘ ⇑π' =
          (fun i => y (Fin.castLE (Nat.sub_le n s) i)) then (1 : ℂ) else 0 := by
    refine Fintype.sum_equiv (Equiv.permCongr e.symm) _ _ fun π => ?_
    have hiff : (fun i : {i : Fin n // i ∉ S} => x i.1) ∘ ⇑π = (fun i => y i.1) ↔
        (fun i : Fin (n - s) => x (Fin.castLE (Nat.sub_le n s) i)) ∘ ⇑(Equiv.permCongr e.symm π) =
          (fun i => y (Fin.castLE (Nat.sub_le n s) i)) := by
      constructor
      · intro h
        funext i
        have hi := congrFun h (e i)
        simpa [Equiv.permCongr_apply, e] using hi
      · intro h
        funext i
        have hi := congrFun h (e.symm i)
        simpa [Equiv.permCongr_apply, e] using hi
    by_cases h : (fun i : {i : Fin n // i ∉ S} => x i.1) ∘ ⇑π = (fun i => y i.1)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  rw [hsum, mul_inv]
  ring

/-- Conjugating `partialSymState ι S` by a permutation operator `P_d(σ)` relabels `S` to
`S.map σ.toEmbedding`. -/
theorem conj_permOp_partialSymState [Fintype ι] [DecidableEq ι] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    permOp ι n σ * partialSymState ι S * (permOp ι n σ)ᴴ =
      partialSymState ι (S.map σ.toEmbedding) := by
  set S' : Finset (Fin n) := S.map σ.toEmbedding
  have hcard : S'.card = S.card := Finset.card_map _
  let e : {i : Fin n // i ∉ S} ≃ {i : Fin n // i ∉ S'} :=
    { toFun := fun i => ⟨σ i.1, by
        intro hmem
        apply i.2
        simp only [S', Finset.mem_map, Equiv.coe_toEmbedding] at hmem
        rcases hmem with ⟨a, ha, haeq⟩
        have : a = i.1 := σ.injective haeq
        rwa [← this]⟩
      invFun := fun i => ⟨σ.symm i.1, by
        intro hmem
        apply i.2
        simp only [S', Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨σ.symm i.1, hmem, by simp⟩⟩
      left_inv := fun i => Subtype.ext (by simp)
      right_inv := fun i => Subtype.ext (by simp) }
  ext x y
  rw [conj_permOp_apply, partialSymState_apply, partialSymState_apply, hcard]
  have hprod : (∏ i ∈ S, maxMixed ι ((x ∘ ⇑σ) i) ((y ∘ ⇑σ) i)) =
      ∏ i ∈ S', maxMixed ι (x i) (y i) := by
    simp only [S', Finset.prod_map, Equiv.coe_toEmbedding, Function.comp_apply]
  have hsum :
      (∑ π : Equiv.Perm {i : Fin n // i ∉ S},
        if (fun i => (x ∘ ⇑σ) i.1) ∘ ⇑π = (fun i => (y ∘ ⇑σ) i.1) then (1 : ℂ) else 0) =
      ∑ π' : Equiv.Perm {i : Fin n // i ∉ S'},
        if (fun i => x i.1) ∘ ⇑π' = (fun i => y i.1) then (1 : ℂ) else 0 := by
    refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun π => ?_
    have hiff : (fun i : {i : Fin n // i ∉ S} => (x ∘ ⇑σ) i.1) ∘ ⇑π = (fun i => (y ∘ ⇑σ) i.1) ↔
        (fun i : {i : Fin n // i ∉ S'} => x i.1) ∘ ⇑(Equiv.permCongr e π) = (fun i => y i.1) := by
      constructor
      · intro h
        funext i
        have hi := congrFun h (e.symm i)
        simpa [Equiv.permCongr_apply, e] using hi
      · intro h
        funext i
        have hi := congrFun h (e i)
        simpa [Equiv.permCongr_apply, e] using hi
    by_cases h : (fun i : {i : Fin n // i ∉ S} => (x ∘ ⇑σ) i.1) ∘ ⇑π = (fun i => (y ∘ ⇑σ) i.1)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  rw [hprod, hsum]

/-- Every subset `S ⊆ Fin n` can be mapped by a permutation `σ` onto the tail subset
`{j : Fin n | n - S.card ≤ j.1}`. -/
theorem exists_perm_map_eq_tail {n : ℕ} (S : Finset (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n),
      S.map σ.toEmbedding = Finset.univ.filter (fun j : Fin n => n - S.card ≤ j.1) := by
  set T : Finset (Fin n) := Finset.univ.filter fun j : Fin n => n - S.card ≤ j.1
  have hSle : S.card ≤ n := by
    have := Finset.card_le_univ S
    simpa [Fintype.card_fin] using this
  have hTcard : T.card = S.card := by
    have hbij : T.card = (Finset.Ico (n - S.card) n).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Ico.mpr ⟨hj, j.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_Ico] at hk
        refine ⟨⟨k, hk.2⟩, ?_, rfl⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hk.1
    rw [hbij, Nat.card_Ico]
    omega
  have hcard1 : Fintype.card {j : Fin n // j ∈ S} = Fintype.card {j : Fin n // j ∈ T} := by
    rw [Fintype.card_coe, Fintype.card_coe, hTcard]
  have hcard2 : Fintype.card {j : Fin n // j ∉ S} = Fintype.card {j : Fin n // j ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, hTcard]
  let e1 : {j : Fin n // j ∈ S} ≃ {j : Fin n // j ∈ T} := Fintype.equivOfCardEq hcard1
  let e2 : {j : Fin n // j ∉ S} ≃ {j : Fin n // j ∉ T} := Fintype.equivOfCardEq hcard2
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨σ, ?_⟩
  ext j
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hσa : σ a = (e1 ⟨a, ha⟩).1 := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos ha]
    rw [hσa]
    exact (e1 ⟨a, ha⟩).2
  · intro hj
    refine ⟨(e1.symm ⟨j, hj⟩).1, (e1.symm ⟨j, hj⟩).2, ?_⟩
    have hσa : σ (e1.symm ⟨j, hj⟩).1 = (e1 (e1.symm ⟨j, hj⟩)).1 := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos (e1.symm ⟨j, hj⟩).2]
    rw [hσa]
    simp

/-- **Haar-average expansion for the depolarized pure-state orbit** (`main.tex` Eq. (491)–(510)):
for `ρ_δ = (1 - δ) |i₀⟩⟨i₀| + δ τ_d`,
`𝔼_{U ∼ Haar} [(U ρ_δ Uᴴ)^{⊗ n}] = ∑_{S ⊆ [n]} (1 - δ)^{n - |S|} δ^{|S|} (σ_{Sᶜ} ⊗ τ_{d, S})`. -/
theorem haar_average_depolarized_tensorPower [Fintype ι] [DecidableEq ι] (i₀ : ι)
    [MeasurableSpace (Matrix.unitaryGroup ι ℂ)] [BorelSpace (Matrix.unitaryGroup ι ℂ)]
    (μ : Measure (Matrix.unitaryGroup ι ℂ)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (n : ℕ) (δ : ℝ) :
    matrixIntegral μ (fun U : Matrix.unitaryGroup ι ℂ =>
      tensorPower n (((1 - δ : ℝ) : ℂ) • pureState (haarPureState U i₀) +
        (δ : ℂ) • maxMixed ι)) =
      ∑ S : Finset (Fin n),
        (((1 - δ) ^ (n - S.card) * δ ^ S.card : ℝ) : ℂ) • partialSymState ι S := by
  ext x y
  rw [matrixIntegral_apply, Matrix.sum_apply]
  have hpoint : ∀ U : Matrix.unitaryGroup ι ℂ,
      tensorPower n (((1 - δ : ℝ) : ℂ) • pureState (haarPureState U i₀) +
        (δ : ℂ) • maxMixed ι) x y =
      ∑ S : Finset (Fin n),
        (((1 - δ) ^ (n - S.card) * δ ^ S.card : ℝ) : ℂ) *
          ((∏ i ∈ S, maxMixed ι (x i) (y i)) *
            ∏ i ∈ Sᶜ, pureState (haarPureState U i₀) (x i) (y i)) := by
    intro U
    rw [tensorPower_apply]
    have hcomm : ∀ i : Fin n,
        (((1 - δ : ℝ) : ℂ) • pureState (haarPureState U i₀) + (δ : ℂ) • maxMixed ι) (x i) (y i) =
          (δ : ℂ) * maxMixed ι (x i) (y i) +
            ((1 - δ : ℝ) : ℂ) * pureState (haarPureState U i₀) (x i) (y i) := by
      intro i
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        add_comm]
    simp_rw [hcomm]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
    have hcard_c : Sᶜ.card = n - S.card := by
      have hsum := Finset.card_add_card_compl S
      rw [Fintype.card_fin] at hsum
      omega
    have hsdiff : Finset.univ \ S = Sᶜ := by ext i; simp
    rw [hsdiff, hcard_c]
    push_cast
    ring
  simp_rw [hpoint]
  have hint_term : ∀ S : Finset (Fin n),
      Integrable (fun U : Matrix.unitaryGroup ι ℂ =>
        (((1 - δ) ^ (n - S.card) * δ ^ S.card : ℝ) : ℂ) *
          ((∏ i ∈ S, maxMixed ι (x i) (y i)) *
            ∏ i ∈ Sᶜ, pureState (haarPureState U i₀) (x i) (y i))) μ := by
    intro S
    have hcont : Continuous (fun U : Matrix.unitaryGroup ι ℂ =>
        ∏ i ∈ Sᶜ, pureState (haarPureState U i₀) (x i) (y i)) := by
      have hfun : (fun U : Matrix.unitaryGroup ι ℂ =>
          ∏ i ∈ Sᶜ, pureState (haarPureState U i₀) (x i) (y i)) =
          fun U : Matrix.unitaryGroup ι ℂ =>
            ∏ i ∈ Sᶜ, (U : Matrix ι ι ℂ) (x i) i₀ * star ((U : Matrix ι ι ℂ) (y i) i₀) := by
        funext U
        simp only [pureState_apply, haarPureState_apply]
      rw [hfun]
      refine continuous_finsetProd _ fun k _ => Continuous.mul ?_ ?_
      · exact ((continuous_apply i₀).comp ((continuous_apply (x k)).comp continuous_subtype_val))
      · exact continuous_star.comp
          ((continuous_apply i₀).comp ((continuous_apply (y k)).comp continuous_subtype_val))
    exact ((hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _).const_mul _
  rw [integral_finsetSum Finset.univ (fun S _ => hint_term S)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, integral_const_mul, integral_const_mul]
  congr 1
  rw [partialSymState_apply]
  congr 1
  have hcard_sub : Fintype.card {i : Fin n // i ∉ S} = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  let e : Fin (n - S.card) ≃ {i : Fin n // i ∉ S} := (Fintype.equivFinOfCardEq hcard_sub).symm
  have hhaar := congrFun (congrFun (haar_average_pureState_tensorPower i₀ μ (n - S.card))
    (fun k => x (e k).1)) (fun k => y (e k).1)
  rw [matrixIntegral_apply] at hhaar
  have hint_eq :
      (∫ U : Matrix.unitaryGroup ι ℂ,
          ∏ i ∈ Sᶜ, pureState (haarPureState U i₀) (x i) (y i) ∂μ) =
        ∫ U : Matrix.unitaryGroup ι ℂ,
          tensorPower (n - S.card) (pureState (haarPureState U i₀))
            (fun k => x (e k).1) (fun k => y (e k).1) ∂μ := by
    congr 1
    funext U
    rw [tensorPower_apply]
    symm
    refine Finset.prod_bij (fun k _ => (e k).1) ?_ ?_ ?_ ?_
    · intro k _; simp [(e k).2]
    · intro k₁ _ k₂ _ h; exact e.injective (Subtype.ext h)
    · intro i hi
      have hni : i ∉ S := by simpa using hi
      exact ⟨e.symm ⟨i, hni⟩, Finset.mem_univ _, by simp⟩
    · intro k _; rfl
  rw [hint_eq, hhaar, symState_apply, symProj_apply]
  have hsum :
      (∑ π : Equiv.Perm (Fin (n - S.card)),
        if (fun k => x (e k).1) ∘ ⇑π = (fun k => y (e k).1) then (1 : ℂ) else 0) =
      ∑ π' : Equiv.Perm {i : Fin n // i ∉ S},
        if (fun i => x i.1) ∘ ⇑π' = (fun i => y i.1) then (1 : ℂ) else 0 := by
    refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun π => ?_
    have hiff : (fun k : Fin (n - S.card) => x (e k).1) ∘ ⇑π = (fun k => y (e k).1) ↔
        (fun i : {i : Fin n // i ∉ S} => x i.1) ∘ ⇑(Equiv.permCongr e π) = (fun i => y i.1) := by
      constructor
      · intro h
        funext i
        have hi := congrFun h (e.symm i)
        simpa [Equiv.permCongr_apply] using hi
      · intro h
        funext k
        have hk := congrFun h (e k)
        simpa [Equiv.permCongr_apply] using hk
    by_cases h : (fun k : Fin (n - S.card) => x (e k).1) ∘ ⇑π = (fun k => y (e k).1)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  rw [hsum, mul_inv]
  ring

end Papers.arxiv_2608_27217

