module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "Optimal
   entanglement-assisted source coding under a balanced-difference promise", arXiv:2609.15757
   (v1), https://arxiv.org/abs/2609.15757. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2609_15757.Assignments
public import Papers.arxiv_2609_15757.GraphSpectra

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Fourier Waves, Diagonalization, Normalized Eigenvalues, and Constant Frequencies

This module formalizes Section 3.1 (`\label{sec:fourier-waves}`) and the worked examples
`ex:fourier-wave` and `ex:frequency-composition` from Julius A. Zeiss, *"Optimal
entanglement-assisted source coding under a balanced-difference promise"* (`arXiv:2609.15757v1`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.15757».zetaQ`, `Papers.«arxiv-2609.15757».zmodPow`,
  `Papers.«arxiv-2609.15757».fourierWave`, `Papers.«arxiv-2609.15757».normalizedFourierWave`,
  `Papers.«arxiv-2609.15757».fourierOrthonormalBasis`,
  `Papers.«arxiv-2609.15757».fourierUnitaryMatrix`.
* `Papers.«arxiv-2609.15757».adjMatrix_balancedHadamardGraph_mulVec_apply_eq_sum_shifts`,
  `Papers.«arxiv-2609.15757».adjMatrix_balancedHadamardGraph_mulVec_eq_smul_of_shift`.
* `Papers.«arxiv-2609.15757».fourierEigenvalue`,
  `Papers.«arxiv-2609.15757».adjMatrix_balancedHadamardGraph_mulVec_fourierWave`,
  `Papers.«arxiv-2609.15757».fourierUnitaryMatrix_conj_adjMatrix`,
  `Papers.«arxiv-2609.15757».charpoly_adjMatrix_balancedHadamardGraph`,
  `Papers.«arxiv-2609.15757».exists_fourierEigenvalue_eq_of_mulVec_eq_smul`,
  `Papers.«arxiv-2609.15757».minAdjEigenvalue_balancedHadamardGraph_eq_inf'`,
  `Papers.«arxiv-2609.15757».fourierEigenvalue_coordPermAction`.
* `Papers.«arxiv-2609.15757».normalizedEigenvalue`,
  `Papers.«arxiv-2609.15757».abs_normalizedEigenvalue_le_one`,
  `Papers.«arxiv-2609.15757».inv_degree_smul_adjMatrix_mulVec_fourierWave`,
  `Papers.«arxiv-2609.15757».normalizedEigenvalue_eq_of_freqComp_eq`.
* `Papers.«arxiv-2609.15757».isMonochromatic_freqComp_iff`,
  `Papers.«arxiv-2609.15757».fourierWave_const_isConstant_iff`,
  `Papers.«arxiv-2609.15757».normalizedEigenvalue_const_of_even`.
* `Papers.«arxiv-2609.15757».exampleFourierWave_apply`,
  `Papers.«arxiv-2609.15757».exampleFreqComp_eq`.

## Source correspondence

* `\label{lem:shifts-to-eigenvalues}` (`\label{eq:adjacency-shifts}`,
  `\label{eq:shift-eigenvalue}`): `adjMatrix_balancedHadamardGraph_mulVec_apply_eq_sum_shifts`,
  `adjMatrix_balancedHadamardGraph_mulVec_eq_smul_of_shift`.
* `\label{lem:fourier-diagonalization}`: `sum_star_fourierWave_mul_fourierWave`,
  `orthonormal_normalizedFourierWave`, `fourierOrthonormalBasis`, `fourierUnitaryMatrix`,
  `fourierUnitaryMatrix_conjTranspose_mul_self`, `fourierUnitaryMatrix_mul_conjTranspose`,
  `fourierUnitaryMatrix_conj_adjMatrix`, `charpoly_adjMatrix_balancedHadamardGraph`,
  `fourierEigenvalue`, `coe_fourierEigenvalue_eq_sum`,
  `adjMatrix_balancedHadamardGraph_mulVec_fourierWave`,
  `exists_fourierEigenvalue_eq_of_mulVec_eq_smul`,
  `minAdjEigenvalue_balancedHadamardGraph_eq_inf'`, `fourierEigenvalue_coordPermAction`.
* `\label{lem:normalized-compositions}` (`\label{item:normalized-wave}`,
  `\label{eq:normalized-eigenvalue}`, `\label{eq:neighbor-average-eigenvalue}`,
  `\label{item:composition-invariance}`, `\label{eq:composition-eigenvalue}`):
  `normalizedEigenvalue`, `coe_normalizedEigenvalue_eq_average`, `abs_normalizedEigenvalue_le_one`,
  `inv_degree_smul_adjMatrix_mulVec_fourierWave`, `normalizedEigenvalue_eq_of_freqComp_eq`.
* `\label{lem:constant-frequencies}` (`\label{eq:constant-frequency}`):
  `isMonochromatic_freqComp_iff`, `fourierWave_const_isConstant_iff`,
  `normalizedEigenvalue_const_of_even`.
* `\label{ex:fourier-wave}`, `\label{ex:frequency-composition}`:
  `exampleFourierWave_apply`, `exampleFreqComp_eq`, `exampleFreqComp_normalizedEigenvalue_eq`.
-/

@[expose] public section

open scoped Finset BigOperators Matrix ComplexOrder InnerProductSpace

namespace Papers.arxiv_2609_15757

/-! ### 1. Roots of Unity and Phase Powers on `ZMod q` -/

/-- The primitive `q`-th root of unity $\zeta_q = \exp(2\pi i / q)$. -/
noncomputable def zetaQ (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

/-- Definitional expansion of `zetaQ`. -/
theorem zetaQ_def (q : ℕ) :
    zetaQ q = Complex.exp (2 * Real.pi * Complex.I / (q : ℂ)) :=
  rfl

/-- For `q ≠ 0`, `zetaQ q` is a primitive `q`-th root of unity. -/
theorem isPrimitiveRoot_zetaQ {q : ℕ} [NeZero q] :
    IsPrimitiveRoot (zetaQ q) q :=
  Complex.isPrimitiveRoot_exp q (NeZero.ne q)

/-- For `q ≠ 0`, `(zetaQ q) ^ q = 1`. -/
@[simp]
theorem zetaQ_pow_nat_eq_one {q : ℕ} [NeZero q] :
    zetaQ q ^ q = 1 :=
  (isPrimitiveRoot_zetaQ (q := q)).pow_eq_one

/-- Every power of `zetaQ q` has complex norm `1`. -/
theorem norm_zetaQ (q : ℕ) : ‖zetaQ q‖ = 1 := by
  rw [zetaQ_def, show 2 * (Real.pi : ℂ) * Complex.I / (q : ℂ) =
    ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The complex phase $\zeta_q^c$ indexed by `c : ZMod q`. -/
noncomputable def zmodPow (q : ℕ) (c : ZMod q) : ℂ :=
  zetaQ q ^ c.val

/-- Definitional expansion of `zmodPow`. -/
theorem zmodPow_def (q : ℕ) (c : ZMod q) :
    zmodPow q c = zetaQ q ^ c.val :=
  rfl

/-- At `0 : ZMod q`, `zmodPow q 0 = 1`. -/
@[simp]
theorem zmodPow_zero (q : ℕ) : zmodPow q 0 = 1 := by
  simp [zmodPow]

/-- For `NeZero q`, reducing an exponent modulo `q` does not change `zetaQ q ^ k`. -/
theorem zetaQ_pow_mod {q : ℕ} [NeZero q] (k : ℕ) :
    zetaQ q ^ (k % q) = zetaQ q ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k q]
  rw [pow_add, pow_mul, zetaQ_pow_nat_eq_one, one_pow, one_mul]

/-- For `NeZero q`, `zetaQ q ^ c.val` equals `1` if and only if `c = 0`. -/
theorem zmodPow_eq_one_iff {q : ℕ} [NeZero q] {c : ZMod q} :
    zmodPow q c = 1 ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hdvd : q ∣ c.val := (isPrimitiveRoot_zetaQ (q := q)).dvd_of_pow_eq_one c.val h
  have hlt : c.val < q := ZMod.val_lt c
  have hval : c.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  exact ZMod.val_injective q (by simp [hval])

/-- Multiplicativity of `zmodPow q` under addition in `ZMod q`. -/
theorem zmodPow_add {q : ℕ} [NeZero q] (a b : ZMod q) :
    zmodPow q (a + b) = zmodPow q a * zmodPow q b := by
  rw [zmodPow_def, zmodPow_def, zmodPow_def, ZMod.val_add, zetaQ_pow_mod, pow_add]

/-- Distributivity of `zmodPow q` over finite sums in `ZMod q`. -/
theorem zmodPow_sum {ι : Type*} {q : ℕ} [NeZero q] (s : Finset ι) (f : ι → ZMod q) :
    zmodPow q (∑ i ∈ s, f i) = ∏ i ∈ s, zmodPow q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zmodPow_add, ih]

/-- Natural multiplication in the exponent of `zmodPow` lifts to natural powers. -/
theorem zmodPow_nsmul {q : ℕ} [NeZero q] (k : ℕ) (a : ZMod q) :
    zmodPow q (k • a) = zmodPow q a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [add_smul, one_smul, zmodPow_add, ih, pow_succ]

/-- Every `zmodPow q c` has unit complex norm. -/
@[simp]
theorem norm_zmodPow (q : ℕ) (c : ZMod q) : ‖zmodPow q c‖ = 1 := by
  rw [zmodPow_def, norm_pow, norm_zetaQ, one_pow]

/-- Complex conjugation negates the residue in `zmodPow`. -/
@[simp]
theorem star_zmodPow {q : ℕ} [NeZero q] (c : ZMod q) :
    star (zmodPow q c) = zmodPow q (-c) := by
  have hmul : zmodPow q (-c) * zmodPow q c = 1 := by
    rw [← zmodPow_add, neg_add_cancel, zmodPow_zero]
  have hstar : star (zmodPow q c) * zmodPow q c = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      norm_zmodPow, one_pow, Complex.ofReal_one]
  exact (mul_right_cancel₀ (fun h ↦ by
    have hn := norm_zmodPow q c
    rw [h, norm_zero] at hn
    exact zero_ne_one hn) (hstar.trans hmul.symm))

/-- The character orthogonality sum `∑ x : ZMod q, zmodPow q (c * x)` equals `q` when `c = 0`
and `0` when `c ≠ 0`. -/
theorem sum_zmodPow_mul {q : ℕ} [NeZero q] (c : ZMod q) :
    (∑ x : ZMod q, zmodPow q (c * x)) = if c = 0 then (q : ℂ) else 0 := by
  split_ifs with hc
  · simp [hc, ZMod.card]
  · have hmul : zmodPow q c * ∑ x : ZMod q, zmodPow q (c * x) =
        ∑ x : ZMod q, zmodPow q (c * x) := by
      calc zmodPow q c * ∑ x : ZMod q, zmodPow q (c * x)
        _ = ∑ x : ZMod q, zmodPow q c * zmodPow q (c * x) := Finset.mul_sum _ _ _
        _ = ∑ x : ZMod q, zmodPow q (c * (x + 1)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [mul_add, mul_one, zmodPow_add, mul_comm (zmodPow q (c * x))]
        _ = ∑ x : ZMod q, zmodPow q (c * x) :=
            Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) (fun x : ZMod q ↦ zmodPow q (c * x))
    have hne : zmodPow q c - 1 ≠ 0 := sub_ne_zero.mpr (mt zmodPow_eq_one_iff.mp hc)
    have hzero : (zmodPow q c - 1) * ∑ x : ZMod q, zmodPow q (c * x) = 0 := by
      rw [sub_mul, hmul, one_mul, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left hne

/-- For `2 ≤ q`, the unweighted sum `∑ c : ZMod q, zmodPow q c` vanishes. -/
theorem sum_zmodPow_univ {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    (∑ c : ZMod q, zmodPow q c) = 0 := by
  have h1 : (1 : ZMod q) ≠ 0 := by
    have : Fact (1 < q) := ⟨hq⟩
    exact one_ne_zero
  simpa [h1] using sum_zmodPow_mul (q := q) 1

/-! ### 2. Fourier Waves and Shift-to-Eigenvalue Lemma (`lem:shifts-to-eigenvalues`) -/

/-- The Fourier wave $\chi_a(x) = \zeta_q^{a \cdot x}$ on words `x : Fin n → ZMod q` with
frequency `a : Fin n → ZMod q`. -/
noncomputable def fourierWave {q n : ℕ} (a x : Fin n → ZMod q) : ℂ :=
  zmodPow q (∑ j : Fin n, a j * x j)

/-- Definitional expansion of `fourierWave`. -/
theorem fourierWave_def {q n : ℕ} (a x : Fin n → ZMod q) :
    fourierWave a x = zmodPow q (∑ j : Fin n, a j * x j) :=
  rfl

/-- At `x = 0`, `fourierWave a 0 = 1`. -/
@[simp]
theorem fourierWave_zero {q n : ℕ} (a : Fin n → ZMod q) :
    fourierWave a 0 = 1 := by
  simp [fourierWave]

/-- Every Fourier wave value has unit complex norm, hence is nonzero. -/
@[simp]
theorem norm_fourierWave {q n : ℕ} (a x : Fin n → ZMod q) :
    ‖fourierWave a x‖ = 1 :=
  norm_zmodPow q _

/-- A Fourier wave `fourierWave a : (Fin n → ZMod q) → ℂ` is nowhere zero, hence nonzero. -/
theorem fourierWave_ne_zero {q n : ℕ} (a : Fin n → ZMod q) :
    fourierWave a ≠ 0 := by
  intro h0
  have h := congrFun h0 0
  rw [fourierWave_zero, Pi.zero_apply] at h
  exact one_ne_zero h

/-- Additivity of `fourierWave a` in its spatial argument:
$\chi_a(x + y) = \chi_a(x)\chi_a(y)$. -/
theorem fourierWave_add {q n : ℕ} [NeZero q] (a x y : Fin n → ZMod q) :
    fourierWave a (x + y) = fourierWave a x * fourierWave a y := by
  rw [fourierWave_def, fourierWave_def, fourierWave_def, ← zmodPow_add]
  congr 1
  simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Conjugate symmetry of `fourierWave a` under negation of the spatial argument. -/
@[simp]
theorem star_fourierWave {q n : ℕ} [NeZero q] (a x : Fin n → ZMod q) :
    star (fourierWave a x) = fourierWave a (-x) := by
  rw [fourierWave_def, star_zmodPow, fourierWave_def]
  congr 1
  simp [Finset.sum_neg_distrib]

/-- Symmetry of `fourierWave a x` between frequency `a` and spatial argument `x`. -/
theorem fourierWave_comm {q n : ℕ} (a x : Fin n → ZMod q) :
    fourierWave a x = fourierWave x a := by
  simp only [fourierWave_def, mul_comm]

/-- Product factorization `fourierWave a x = ∏ j, zmodPow q (a j * x j)`. -/
theorem fourierWave_eq_prod {q n : ℕ} [NeZero q] (a x : Fin n → ZMod q) :
    fourierWave a x = ∏ j : Fin n, zmodPow q (a j * x j) :=
  zmodPow_sum Finset.univ (fun j ↦ a j * x j)

/-- Simultaneous coordinate permutation leaves the bilinear phase `fourierWave a x` invariant. -/
theorem fourierWave_coordPermAction {q n : ℕ} (π : Equiv.Perm (Fin n)) (a x : Fin n → ZMod q) :
    fourierWave (coordPermAction π a) (coordPermAction π x) = fourierWave a x := by
  simp only [fourierWave_def, coordPermAction_apply]
  congr 1
  exact Equiv.sum_comp π⁻¹ (fun j : Fin n ↦ a j * x j)

/-- Coordinate permutation adjoint identity `χ_{π a}(x) = χ_a(π⁻¹ x)`. -/
theorem fourierWave_coordPermAction_left {q n : ℕ} (π : Equiv.Perm (Fin n))
    (a x : Fin n → ZMod q) :
    fourierWave (coordPermAction π a) x = fourierWave a (coordPermAction π⁻¹ x) := by
  simpa [← coordPermAction_mul] using
    (fourierWave_coordPermAction π⁻¹ (coordPermAction π a) x).symm

/-- `eq:adjacency-shifts` (Lemma `lem:shifts-to-eigenvalues`): for any function
`f : (Fin n → ZMod q) → ℂ` and vertex `u`, the adjacency operator evaluates by summing `f(u + s)`
over all balanced shifts `s ∈ balancedShiftsFinset q ℓ n`. -/
theorem adjMatrix_balancedHadamardGraph_mulVec_apply_eq_sum_shifts {q ℓ n : ℕ} (hq : 2 ≤ q)
    (hℓ : 1 ≤ ℓ) [NeZero q] (f : (Fin n → ZMod q) → ℂ) (u : Fin n → ZMod q) :
    ((balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ f) u =
      ∑ s ∈ balancedShiftsFinset q ℓ n, f (u + s) := by
  rw [SimpleGraph.adjMatrix_mulVec_apply, neighborFinset_balancedHadamardGraph hq hℓ u]
  exact Finset.sum_image (fun s₁ _ s₂ _ h ↦ add_left_cancel h)

private lemma re_star_dotProduct_self {α : Type*} [Fintype α] (f : α → ℂ) :
    (star f ⬝ᵥ f).re = ∑ u : α, ‖f u‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Lemma `lem:shifts-to-eigenvalues` (`eq:shift-eigenvalue`): if `f ≠ 0` satisfies
`∀ u, f (u + s) = α s * f u` for every balanced shift `s ∈ balancedShiftsFinset q ℓ n`, then `f` is
an eigenvector of `(balancedHadamardGraph q ℓ n).adjMatrix ℂ` with real eigenvalue `∑ s, α s`. -/
theorem adjMatrix_balancedHadamardGraph_mulVec_eq_smul_of_shift {q ℓ n : ℕ} (hq : 2 ≤ q)
    (hℓ : 1 ≤ ℓ) [NeZero q] {f : (Fin n → ZMod q) → ℂ} (hf : f ≠ 0)
    (α : (Fin n → ZMod q) → ℂ)
    (hshift : ∀ s ∈ balancedShiftsFinset q ℓ n, ∀ u : Fin n → ZMod q, f (u + s) = α s * f u) :
    ((balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ f) =
      (∑ s ∈ balancedShiftsFinset q ℓ n, α s) • f ∧
      (∑ s ∈ balancedShiftsFinset q ℓ n, α s).im = 0 := by
  let eigVal : ℂ := ∑ s ∈ balancedShiftsFinset q ℓ n, α s
  have heig : (balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ f = eigVal • f := by
    ext u
    rw [adjMatrix_balancedHadamardGraph_mulVec_apply_eq_sum_shifts hq hℓ, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs ↦ hshift s hs u
  have hnorm_pos : 0 < (star f ⬝ᵥ f).re := by
    rw [re_star_dotProduct_self]
    obtain ⟨u₀, hu₀⟩ : ∃ u₀, f u₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (funext h)
    have hpos_u₀ : 0 < ‖f u₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu₀) 2
    exact lt_of_lt_of_le hpos_u₀
      (Finset.single_le_sum (fun u _ ↦ sq_nonneg ‖f u‖) (Finset.mem_univ u₀))
  have hHerm : ((balancedHadamardGraph q ℓ n).adjMatrix ℂ).IsHermitian := by
    ext u v
    simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  have hquad_self : star (star f ⬝ᵥ ((balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ f)) =
      star f ⬝ᵥ ((balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ f) := by
    rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hHerm.eq, Matrix.dotProduct_mulVec]
  have him_quad : (star f ⬝ᵥ ((balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ f)).im = 0 :=
    Complex.conj_eq_iff_im.mp hquad_self
  have hdot_eq : star f ⬝ᵥ ((balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ f) =
      eigVal * (star f ⬝ᵥ f) := by
    rw [heig, dotProduct_smul, smul_eq_mul]
  have hnorm_im : (star f ⬝ᵥ f).im = 0 := by
    rw [dotProduct, Complex.im_sum]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
  rw [hdot_eq, Complex.mul_im, hnorm_im, mul_zero, zero_add] at him_quad
  exact ⟨heig, (mul_eq_zero.mp him_quad).resolve_right hnorm_pos.ne'⟩

/-! ### 3. Orthonormal Fourier Basis and Diagonalization (`lem:fourier-diagonalization`) -/

/-- Character orthogonality for Fourier waves:
`∑ x, star (fourierWave a x) * fourierWave b x = if a = b then q ^ n else 0`. -/
theorem sum_star_fourierWave_mul_fourierWave {q n : ℕ} [NeZero q] (a b : Fin n → ZMod q) :
    ∑ x : Fin n → ZMod q, star (fourierWave a x) * fourierWave b x =
      if a = b then (q ^ n : ℂ) else 0 := by
  have hfac : ∀ x : Fin n → ZMod q,
      star (fourierWave a x) * fourierWave b x =
        ∏ j : Fin n, zmodPow q ((b j - a j) * x j) := by
    intro x
    rw [star_fourierWave, fourierWave_def, fourierWave_def, ← zmodPow_add,
      ← Finset.sum_add_distrib, zmodPow_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    simp only [Pi.neg_apply]
    ring
  simp_rw [hfac]
  rw [← Fintype.prod_sum (fun j t ↦ zmodPow q ((b j - a j) * t))]
  simp_rw [sum_zmodPow_mul, sub_eq_zero]
  split_ifs with hab
  · simp [hab, Finset.prod_const]
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, b j₀ ≠ a j₀ := by
      by_contra h
      push Not at h
      exact hab (funext fun j ↦ (h j).symm)
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- The normalized Fourier wave vector $q^{-n/2}\chi_a$ in `EuclideanSpace ℂ (Fin n → ZMod q)`. -/
noncomputable def normalizedFourierWave (q n : ℕ) (a : Fin n → ZMod q) :
    EuclideanSpace ℂ (Fin n → ZMod q) :=
  WithLp.toLp 2 fun x ↦ ((Real.sqrt (q ^ n : ℝ))⁻¹ : ℂ) * fourierWave a x

/-- Evaluation of `normalizedFourierWave` at a vertex `x`. -/
@[simp]
theorem normalizedFourierWave_apply (q n : ℕ) (a x : Fin n → ZMod q) :
    normalizedFourierWave q n a x =
      ((Real.sqrt (q ^ n : ℝ))⁻¹ : ℂ) * fourierWave a x :=
  rfl

/-- The normalized Fourier waves form an orthonormal family in
`EuclideanSpace ℂ (Fin n → ZMod q)`. -/
theorem orthonormal_normalizedFourierWave (q n : ℕ) [NeZero q] :
    Orthonormal ℂ (normalizedFourierWave q n) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hdot :
      star (normalizedFourierWave q n a).ofLp ⬝ᵥ (normalizedFourierWave q n b).ofLp =
        (((Real.sqrt (q ^ n : ℝ))⁻¹ ^ 2 : ℝ) : ℂ) *
          ∑ x : Fin n → ZMod q, star (fourierWave a x) * fourierWave b x := by
    simp only [dotProduct, Pi.star_apply, normalizedFourierWave_apply, star_mul',
      Complex.star_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_inv₀, Complex.conj_ofReal]
    push_cast
    ring
  have hqn_pos : (0 : ℝ) < (q ^ n : ℝ) := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    positivity
  have hsq_inv : ((Real.sqrt (q ^ n : ℝ))⁻¹ ^ 2 : ℝ) * (q ^ n : ℝ) = 1 := by
    rw [inv_pow, Real.sq_sqrt hqn_pos.le, inv_mul_cancel₀ hqn_pos.ne']
  rw [hdot, sum_star_fourierWave_mul_fourierWave]
  split_ifs with hab
  · exact_mod_cast hsq_inv
  · simp

/-- The Fourier orthonormal basis `(q^{-n/2} \chi_a)_a` of `EuclideanSpace ℂ (Fin n → ZMod q)`. -/
noncomputable def fourierOrthonormalBasis (q n : ℕ) [NeZero q] :
    OrthonormalBasis (Fin n → ZMod q) ℂ (EuclideanSpace ℂ (Fin n → ZMod q)) :=
  OrthonormalBasis.mk (orthonormal_normalizedFourierWave q n)
    ((orthonormal_normalizedFourierWave q n).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp)).ge

/-- Evaluation of `fourierOrthonormalBasis`. -/
@[simp]
theorem fourierOrthonormalBasis_apply (q n : ℕ) [NeZero q] (a : Fin n → ZMod q) :
    fourierOrthonormalBasis q n a = normalizedFourierWave q n a := by
  dsimp [fourierOrthonormalBasis]
  rw [OrthonormalBasis.coe_mk]

/-- The real Fourier eigenvalue $\lambda(a) = \sum_{s \in S_{q,n}} \zeta_q^{a \cdot s}$ of
`balancedHadamardGraph q ℓ n` at frequency `a : Fin n → ZMod q`. -/
noncomputable def fourierEigenvalue {q n : ℕ} [NeZero q] (ℓ : ℕ) (a : Fin n → ZMod q) : ℝ :=
  (∑ s ∈ balancedShiftsFinset q ℓ n, fourierWave a s).re

/-- Definitional expansion of `fourierEigenvalue`. -/
theorem fourierEigenvalue_def {q n : ℕ} [NeZero q] (ℓ : ℕ) (a : Fin n → ZMod q) :
    fourierEigenvalue ℓ a = (∑ s ∈ balancedShiftsFinset q ℓ n, fourierWave a s).re :=
  rfl

/-- Complex cast of `fourierEigenvalue ℓ a` equals `∑ s ∈ balancedShiftsFinset q ℓ n, χ_a(s)`. -/
theorem coe_fourierEigenvalue_eq_sum {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) [NeZero q]
    (a : Fin n → ZMod q) :
    (fourierEigenvalue ℓ a : ℂ) = ∑ s ∈ balancedShiftsFinset q ℓ n, fourierWave a s := by
  have him : (∑ s ∈ balancedShiftsFinset q ℓ n, fourierWave a s).im = 0 :=
    (adjMatrix_balancedHadamardGraph_mulVec_eq_smul_of_shift hq hℓ (fourierWave_ne_zero a)
      (fourierWave a) (fun s _ u ↦ (fourierWave_add a u s).trans (mul_comm _ _))).2
  exact Complex.ext rfl (by simp [him])

/-- Every Fourier wave `fourierWave a` is an eigenvector of the complex adjacency matrix
`(balancedHadamardGraph q ℓ n).adjMatrix ℂ` with real eigenvalue `fourierEigenvalue ℓ a`. -/
theorem adjMatrix_balancedHadamardGraph_mulVec_fourierWave {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    [NeZero q] (a : Fin n → ZMod q) :
    (balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ fourierWave a =
      (fourierEigenvalue ℓ a : ℂ) • fourierWave a := by
  have h := (adjMatrix_balancedHadamardGraph_mulVec_eq_smul_of_shift hq hℓ (fourierWave_ne_zero a)
    (fourierWave a) (fun s _ u ↦ (fourierWave_add a u s).trans (mul_comm _ _))).1
  rwa [← coe_fourierEigenvalue_eq_sum hq hℓ a] at h

/-- Every normalized Fourier wave is an eigenvector of `adjMatrix ℂ`. -/
theorem adjMatrix_balancedHadamardGraph_mulVec_normalizedFourierWave {q ℓ n : ℕ} (hq : 2 ≤ q)
    (hℓ : 1 ≤ ℓ) [NeZero q] (a : Fin n → ZMod q) :
    (balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ (normalizedFourierWave q n a).ofLp =
      (fourierEigenvalue ℓ a : ℂ) • (normalizedFourierWave q n a).ofLp := by
  let c : ℂ := ((Real.sqrt (q ^ n : ℝ))⁻¹ : ℂ)
  have hvec : (normalizedFourierWave q n a).ofLp = c • fourierWave a := by
    ext x
    rfl
  rw [hvec, Matrix.mulVec_smul, adjMatrix_balancedHadamardGraph_mulVec_fourierWave hq hℓ a,
    smul_comm]

/-- The unitary discrete Fourier transform matrix on `Fin n → ZMod q` whose column `a` is
`normalizedFourierWave q n a`. -/
noncomputable def fourierUnitaryMatrix (q n : ℕ) :
    Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ :=
  Matrix.of fun x a ↦ normalizedFourierWave q n a x

/-- Definitional expansion of `fourierUnitaryMatrix`. -/
theorem fourierUnitaryMatrix_def (q n : ℕ) :
    fourierUnitaryMatrix q n = Matrix.of fun x a ↦ normalizedFourierWave q n a x :=
  rfl

/-- Entrywise evaluation of `fourierUnitaryMatrix`. -/
@[simp]
theorem fourierUnitaryMatrix_apply (q n : ℕ) (x a : Fin n → ZMod q) :
    fourierUnitaryMatrix q n x a = normalizedFourierWave q n a x :=
  rfl

/-- `fourierUnitaryMatrix q n` has orthonormal columns: `Uᴴ * U = 1`. -/
theorem fourierUnitaryMatrix_conjTranspose_mul_self (q n : ℕ) [NeZero q] :
    (fourierUnitaryMatrix q n)ᴴ * fourierUnitaryMatrix q n = 1 := by
  ext a b
  have horth := (orthonormal_iff_ite.mp (orthonormal_normalizedFourierWave q n)) a b
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at horth
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply,
    Matrix.one_apply] using horth

/-- `fourierUnitaryMatrix q n` is unitary: `U * Uᴴ = 1`. -/
theorem fourierUnitaryMatrix_mul_conjTranspose (q n : ℕ) [NeZero q] :
    fourierUnitaryMatrix q n * (fourierUnitaryMatrix q n)ᴴ = 1 :=
  mul_eq_one_comm.mp (fourierUnitaryMatrix_conjTranspose_mul_self q n)

/-- Unitary diagonalization of `(balancedHadamardGraph q ℓ n).adjMatrix ℂ`
(`lem:fourier-diagonalization`): `Uᴴ * A * U = diagonal (fun a ↦ fourierEigenvalue ℓ a)`. -/
theorem fourierUnitaryMatrix_conj_adjMatrix {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    [NeZero q] :
    (fourierUnitaryMatrix q n)ᴴ * (balancedHadamardGraph q ℓ n).adjMatrix ℂ *
        fourierUnitaryMatrix q n =
      Matrix.diagonal (fun a : Fin n → ZMod q ↦ (fourierEigenvalue ℓ a : ℂ)) := by
  have hmul : (balancedHadamardGraph q ℓ n).adjMatrix ℂ * fourierUnitaryMatrix q n =
      fourierUnitaryMatrix q n *
        Matrix.diagonal (fun a : Fin n → ZMod q ↦ (fourierEigenvalue ℓ a : ℂ)) := by
    ext x a
    have hcol := congrFun (adjMatrix_balancedHadamardGraph_mulVec_normalizedFourierWave hq hℓ a) x
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_comm]
      using hcol
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc,
    fourierUnitaryMatrix_conjTranspose_mul_self q n, Matrix.one_mul]

/-- Characteristic polynomial factorization (`lem:fourier-diagonalization`): the indexed Fourier
eigenvalues `fourierEigenvalue ℓ a` (`a : Fin n → ZMod q`) give the entire adjacency spectrum of
`balancedHadamardGraph q ℓ n` counted with multiplicity. -/
theorem charpoly_adjMatrix_balancedHadamardGraph {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    [NeZero q] :
    ((balancedHadamardGraph q ℓ n).adjMatrix ℂ).charpoly =
      ∏ a : Fin n → ZMod q, (Polynomial.X - Polynomial.C (fourierEigenvalue ℓ a : ℂ)) := by
  calc ((balancedHadamardGraph q ℓ n).adjMatrix ℂ).charpoly
    _ = ((balancedHadamardGraph q ℓ n).adjMatrix ℂ *
          (fourierUnitaryMatrix q n * (fourierUnitaryMatrix q n)ᴴ)).charpoly := by
        rw [fourierUnitaryMatrix_mul_conjTranspose q n, Matrix.mul_one]
    _ = (((balancedHadamardGraph q ℓ n).adjMatrix ℂ * fourierUnitaryMatrix q n) *
          (fourierUnitaryMatrix q n)ᴴ).charpoly := by
        rw [Matrix.mul_assoc]
    _ = ((fourierUnitaryMatrix q n)ᴴ *
          ((balancedHadamardGraph q ℓ n).adjMatrix ℂ * fourierUnitaryMatrix q n)).charpoly :=
        Matrix.charpoly_mul_comm _ _
    _ = ((fourierUnitaryMatrix q n)ᴴ * (balancedHadamardGraph q ℓ n).adjMatrix ℂ *
          fourierUnitaryMatrix q n).charpoly := by
        rw [Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun a : Fin n → ZMod q ↦ (fourierEigenvalue ℓ a : ℂ))).charpoly := by
        rw [fourierUnitaryMatrix_conj_adjMatrix hq hℓ]
    _ = ∏ a : Fin n → ZMod q, (Polynomial.X - Polynomial.C (fourierEigenvalue ℓ a : ℂ)) :=
        Matrix.charpoly_diagonal _

/-- Spectral quadratic form expansion in the Fourier eigenbasis:
`Re ⟪f, A_ℂ f⟫ = ∑ a, λ(a) * ‖c_a‖²`. -/
theorem re_star_dotProduct_adjMatrix_mulVec_eq_sum_fourierEigenvalue {q ℓ n : ℕ} (hq : 2 ≤ q)
    (hℓ : 1 ≤ ℓ) [NeZero q] (f : (Fin n → ZMod q) → ℂ) :
    let b := fourierOrthonormalBasis q n
    let fL : EuclideanSpace ℂ (Fin n → ZMod q) := WithLp.toLp 2 f
    (star f ⬝ᵥ ((balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ f)).re =
      ∑ a : Fin n → ZMod q, fourierEigenvalue ℓ a * ‖b.repr fL a‖ ^ 2 ∧
      (star f ⬝ᵥ f).re = ∑ a : Fin n → ZMod q, ‖b.repr fL a‖ ^ 2 := by
  intro b fL
  have hnorm : (star f ⬝ᵥ f).re = ∑ a : Fin n → ZMod q, ‖b.repr fL a‖ ^ 2 := by
    have hb := b.sum_sq_norm_inner_right fL
    simp only [← b.repr_apply_apply] at hb
    rw [hb, PiLp.norm_sq_eq_of_L2, re_star_dotProduct_self]
  have hsum_f : f = ∑ a : Fin n → ZMod q, b.repr fL a • (b a).ofLp := by
    have hrep := b.sum_repr' fL
    simp only [← b.repr_apply_apply] at hrep
    calc f = fL.ofLp := rfl
      _ = (∑ a : Fin n → ZMod q, b.repr fL a • b a).ofLp := by rw [hrep]
      _ = ∑ a : Fin n → ZMod q, b.repr fL a • (b a).ofLp := by ext x; simp
  have hAf : (balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ f =
      ∑ a : Fin n → ZMod q, (b.repr fL a * (fourierEigenvalue ℓ a : ℂ)) • (b a).ofLp := by
    conv_lhs => rw [hsum_f]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mulVec_smul, fourierOrthonormalBasis_apply,
      adjMatrix_balancedHadamardGraph_mulVec_normalizedFourierWave hq hℓ a, smul_smul]
  have hdot : star f ⬝ᵥ ((balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ f) =
      ∑ a : Fin n → ZMod q, (fourierEigenvalue ℓ a : ℂ) * (‖b.repr fL a‖ ^ 2 : ℝ) := by
    calc star f ⬝ᵥ ((balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ f)
      _ = inner ℂ fL (WithLp.toLp 2 ((balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ f)) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      _ = inner ℂ fL (∑ a : Fin n → ZMod q,
            (b.repr fL a * (fourierEigenvalue ℓ a : ℂ)) • b a) := by
          congr 1
          apply WithLp.ofLp_injective
          rw [WithLp.ofLp_toLp, hAf]
          ext x
          simp
      _ = ∑ a : Fin n → ZMod q,
            (b.repr fL a * (fourierEigenvalue ℓ a : ℂ)) * inner ℂ fL (b a) := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [inner_smul_right, mul_comm]
      _ = ∑ a : Fin n → ZMod q, (fourierEigenvalue ℓ a : ℂ) * (‖b.repr fL a‖ ^ 2 : ℝ) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hinner : inner ℂ fL (b a) = star (b.repr fL a) := by
            rw [b.repr_apply_apply]
            exact (inner_conj_symm fL (b a)).symm
          have hnorm_sq : b.repr fL a * star (b.repr fL a) = (‖b.repr fL a‖ ^ 2 : ℝ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          rw [hinner]
          calc (b.repr fL a * (fourierEigenvalue ℓ a : ℂ)) * star (b.repr fL a)
            _ = (fourierEigenvalue ℓ a : ℂ) * (b.repr fL a * star (b.repr fL a)) := by ring
            _ = (fourierEigenvalue ℓ a : ℂ) * (‖b.repr fL a‖ ^ 2 : ℝ) := by rw [hnorm_sq]
  have hre : (star f ⬝ᵥ ((balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ f)).re =
      ∑ a : Fin n → ZMod q, fourierEigenvalue ℓ a * ‖b.repr fL a‖ ^ 2 := by
    rw [hdot, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  exact ⟨hre, hnorm⟩

/-- Spectrum completeness (Lemma `lem:fourier-diagonalization`): every complex eigenvalue of
`(balancedHadamardGraph q ℓ n).adjMatrix ℂ` equals `fourierEigenvalue ℓ a` for some `a`. -/
theorem exists_fourierEigenvalue_eq_of_mulVec_eq_smul {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    [NeZero q] {v : (Fin n → ZMod q) → ℂ} (hv : v ≠ 0) {μ : ℂ}
    (heig : (balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ v = μ • v) :
    ∃ a : Fin n → ZMod q, μ = (fourierEigenvalue ℓ a : ℂ) := by
  let b := fourierOrthonormalBasis q n
  let vL : EuclideanSpace ℂ (Fin n → ZMod q) := WithLp.toLp 2 v
  have hvL : vL ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
  have hex : ∃ a : Fin n → ZMod q, b.repr vL a ≠ 0 := by
    by_contra h
    push Not at h
    apply hvL
    rw [← b.sum_repr' vL]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← b.repr_apply_apply, h a, zero_smul]
  obtain ⟨a, ha⟩ := hex
  have hleft : inner ℂ (b a) (WithLp.toLp 2 ((balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ v)) =
      (fourierEigenvalue ℓ a : ℂ) * inner ℂ (b a) vL := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm _ (star (b a).ofLp), dotProduct_comm _ (star (b a).ofLp),
      WithLp.ofLp_toLp]
    change star (b a).ofLp ⬝ᵥ ((balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ v) =
      (fourierEigenvalue ℓ a : ℂ) * (star (b a).ofLp ⬝ᵥ v)
    have hHerm : ((balancedHadamardGraph q ℓ n).adjMatrix ℂ).IsHermitian := by
      ext x y
      simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
    have hadj : star (b a).ofLp ⬝ᵥ ((balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ v) =
        star ((balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ (b a).ofLp) ⬝ᵥ v := by
      rw [Matrix.star_mulVec, hHerm.eq, Matrix.dotProduct_mulVec]
    rw [hadj, fourierOrthonormalBasis_apply,
      adjMatrix_balancedHadamardGraph_mulVec_normalizedFourierWave hq hℓ a,
      star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  have hright : inner ℂ (b a) (WithLp.toLp 2 ((balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ v)) =
      μ * inner ℂ (b a) vL := by
    rw [heig, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm _ (star (b a).ofLp), dotProduct_comm _ (star (b a).ofLp),
      WithLp.ofLp_toLp]
    change star (b a).ofLp ⬝ᵥ (μ • v) = μ * (star (b a).ofLp ⬝ᵥ v)
    rw [dotProduct_smul, smul_eq_mul]
  have hinner_ne : inner ℂ (b a) vL ≠ 0 := by
    rwa [← b.repr_apply_apply]
  exact ⟨a, mul_right_cancel₀ hinner_ne (hright.symm.trans hleft)⟩

/-- Real spectrum completeness: every real eigenvalue of `(balancedHadamardGraph q ℓ n).adjMatrix ℝ`
equals `fourierEigenvalue ℓ a` for some frequency `a`. -/
theorem exists_fourierEigenvalue_eq_of_real_mulVec_eq_smul {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    [NeZero q] {v : (Fin n → ZMod q) → ℝ} (hv : v ≠ 0) {μ : ℝ}
    (heig : (balancedHadamardGraph q ℓ n).adjMatrix ℝ *ᵥ v = μ • v) :
    ∃ a : Fin n → ZMod q, μ = fourierEigenvalue ℓ a := by
  let vC : (Fin n → ZMod q) → ℂ := fun x ↦ (v x : ℂ)
  have hvC : vC ≠ 0 := fun h0 ↦ hv (funext fun x ↦ by
    have hx := congrFun h0 x
    exact Complex.ofReal_eq_zero.mp hx)
  have heigC : (balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ vC = (μ : ℂ) • vC := by
    ext x
    have hx := congrArg (fun r : ℝ ↦ (r : ℂ)) (congrFun heig x)
    simpa [Matrix.mulVec, dotProduct, vC, SimpleGraph.adjMatrix_apply,
      apply_ite Complex.ofReal, Complex.ofReal_sum] using hx
  obtain ⟨a, ha⟩ := exists_fourierEigenvalue_eq_of_mulVec_eq_smul hq hℓ hvC heigC
  exact ⟨a, Complex.ofReal_injective ha⟩

/-- Every Fourier eigenvalue upper-bounds `minAdjEigenvalue (balancedHadamardGraph q ℓ n)`. -/
theorem minAdjEigenvalue_balancedHadamardGraph_le {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    [NeZero q] (a : Fin n → ZMod q) :
    minAdjEigenvalue (balancedHadamardGraph q ℓ n) ≤ fourierEigenvalue ℓ a := by
  have hray := minAdjEigenvalue_mul_re_star_dotProduct_self_le
    (balancedHadamardGraph q ℓ n) (fourierWave a)
  rw [adjMatrix_balancedHadamardGraph_mulVec_fourierWave hq hℓ a, dotProduct_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hray
  have hnorm : (star (fourierWave a) ⬝ᵥ fourierWave a).re = (q ^ n : ℝ) := by
    have hs := sum_star_fourierWave_mul_fourierWave (q := q) (n := n) a a
    simp only [↓reduceIte, dotProduct, Pi.star_apply] at hs ⊢
    rw [hs]
    norm_cast
  have hpos : (0 : ℝ) < (q ^ n : ℝ) := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    positivity
  rw [hnorm] at hray
  exact le_of_mul_le_mul_right hray hpos

/-- The least adjacency eigenvalue of `balancedHadamardGraph q ℓ n` equals the minimum of the
Fourier eigenvalues `fourierEigenvalue ℓ a` over all frequencies `a : Fin n → ZMod q`. -/
theorem minAdjEigenvalue_balancedHadamardGraph_eq_inf' {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    [NeZero q] :
    minAdjEigenvalue (balancedHadamardGraph q ℓ n) =
      Finset.univ.inf' (Finset.univ_nonempty (α := Fin n → ZMod q)) (fourierEigenvalue ℓ) := by
  refine le_antisymm ?_ ?_
  · refine (Finset.le_inf'_iff _ _).mpr fun a _ ↦
      minAdjEigenvalue_balancedHadamardGraph_le hq hℓ a
  · obtain ⟨f, hf_ne, _, heig, _⟩ :=
      exists_eigenvector_minAdjEigenvalue (balancedHadamardGraph q ℓ n)
    obtain ⟨a, ha⟩ := exists_fourierEigenvalue_eq_of_real_mulVec_eq_smul hq hℓ hf_ne heig
    rw [ha]
    exact Finset.inf'_le _ (Finset.mem_univ a)

/-- Coordinate permutations preserve `fourierEigenvalue`:
$\lambda(\pi a) = \lambda(a)$ for every $\pi \in \mathfrak S_n$. -/
theorem fourierEigenvalue_coordPermAction {q ℓ n : ℕ} [NeZero q] (π : Equiv.Perm (Fin n))
    (a : Fin n → ZMod q) :
    fourierEigenvalue ℓ (coordPermAction π a) = fourierEigenvalue ℓ a := by
  simp only [fourierEigenvalue_def]
  congr 1
  refine Finset.sum_bij (fun s _ ↦ coordPermAction π⁻¹ s) ?_ ?_ ?_ ?_
  · intro s hs
    rw [mem_balancedShiftsFinset_iff] at hs ⊢
    exact (isBalancedShift_coordPermAction_iff π⁻¹).mpr hs
  · intro s₁ _ s₂ _ h
    exact (coordPermIso q ℓ n π⁻¹).toEquiv.injective h
  · intro t ht
    rw [mem_balancedShiftsFinset_iff] at ht
    refine ⟨coordPermAction π t, (mem_balancedShiftsFinset_iff).mpr
      ((isBalancedShift_coordPermAction_iff π).mpr ht), ?_⟩
    simp [← coordPermAction_mul]
  · intro s _
    exact fourierWave_coordPermAction_left π a s

/-! ### 4. Normalized Eigenvalues and Constant Frequencies (`lem:normalized-compositions`) -/

/-- The normalized adjacency eigenvalue $\rho(a) = \lambda(a) / D_{q,n}$. -/
noncomputable def normalizedEigenvalue (q ℓ n : ℕ) [NeZero q] (a : Fin n → ZMod q) : ℝ :=
  fourierEigenvalue ℓ a / (balancedDegree q ℓ n : ℝ)

/-- Definitional expansion of `normalizedEigenvalue`. -/
theorem normalizedEigenvalue_def (q ℓ n : ℕ) [NeZero q] (a : Fin n → ZMod q) :
    normalizedEigenvalue q ℓ n a = fourierEigenvalue ℓ a / (balancedDegree q ℓ n : ℝ) :=
  rfl

/-- `eq:normalized-eigenvalue` (Lemma `lem:normalized-compositions`): in the balanced regime
`n = q * ℓ`, `normalizedEigenvalue q ℓ n a` equals the uniform phase expectation
`|S_{q,n}|⁻¹ ∑_{s ∈ S_{q,n}} ζ_q^{a · s}`. -/
theorem coe_normalizedEigenvalue_eq_average {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) [NeZero q] (a : Fin n → ZMod q) :
    (normalizedEigenvalue q ℓ n a : ℂ) =
      ((balancedShiftsFinset q ℓ n).card : ℂ)⁻¹ *
        ∑ s ∈ balancedShiftsFinset q ℓ n, fourierWave a s := by
  rw [normalizedEigenvalue_def, Complex.ofReal_div, coe_fourierEigenvalue_eq_sum hq hℓ a,
    card_balancedShiftsFinset hn, div_eq_mul_inv, mul_comm]
  simp only [Complex.ofReal_natCast]

/-- Bound `|\rho(a)| \le 1` for every frequency `a` (`eq:normalized-eigenvalue`). -/
theorem abs_normalizedEigenvalue_le_one {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) [NeZero q] (a : Fin n → ZMod q) :
    |normalizedEigenvalue q ℓ n a| ≤ 1 := by
  have hDpos : (0 : ℝ) < (balancedDegree q ℓ n : ℝ) :=
    Nat.cast_pos.mpr (balancedDegree_pos hn)
  have hcast : |normalizedEigenvalue q ℓ n a| = ‖(normalizedEigenvalue q ℓ n a : ℂ)‖ := by
    simp [Complex.norm_real]
  rw [hcast, coe_normalizedEigenvalue_eq_average hq hℓ hn a, norm_mul, norm_inv,
    Complex.norm_natCast, card_balancedShiftsFinset hn]
  have htri : ‖∑ s ∈ balancedShiftsFinset q ℓ n, fourierWave a s‖ ≤
      ∑ s ∈ balancedShiftsFinset q ℓ n, ‖fourierWave a s‖ :=
    norm_sum_le _ _
  have hsum_one : (∑ s ∈ balancedShiftsFinset q ℓ n, ‖fourierWave a s‖) =
      (balancedDegree q ℓ n : ℝ) := by
    simp_rw [norm_fourierWave, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_balancedShiftsFinset hn]
  rw [hsum_one] at htri
  calc ((balancedDegree q ℓ n : ℝ))⁻¹ * ‖∑ s ∈ balancedShiftsFinset q ℓ n, fourierWave a s‖
    _ ≤ (balancedDegree q ℓ n : ℝ)⁻¹ * (balancedDegree q ℓ n : ℝ) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hDpos.le)
    _ = 1 := inv_mul_cancel₀ hDpos.ne'

/-- `eq:neighbor-average-eigenvalue`: `(D⁻¹ • A) *ᵥ χ_a = ρ(a) • χ_a`. -/
theorem inv_degree_smul_adjMatrix_mulVec_fourierWave {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) [NeZero q] (a : Fin n → ZMod q) :
    ((balancedDegree q ℓ n : ℂ)⁻¹) • ((balancedHadamardGraph q ℓ n).adjMatrix ℂ *ᵥ fourierWave a) =
      (normalizedEigenvalue q ℓ n a : ℂ) • fourierWave a := by
  have hDne : (balancedDegree q ℓ n : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (balancedDegree_pos hn).ne'
  rw [adjMatrix_balancedHadamardGraph_mulVec_fourierWave hq hℓ a, smul_smul,
    normalizedEigenvalue_def, Complex.ofReal_div]
  congr 1
  simp only [Complex.ofReal_natCast]
  field_simp [hDne]

/-- Composition invariance (Lemma `lem:normalized-compositions` (ii),
`eq:composition-eigenvalue`): if two frequencies have the same frequency composition, they have the
same normalized eigenvalue. -/
theorem normalizedEigenvalue_eq_of_freqComp_eq {q ℓ n : ℕ} [NeZero q] {a b : Fin n → ZMod q}
    (hcomp : freqComp a = freqComp b) :
    normalizedEigenvalue q ℓ n a = normalizedEigenvalue q ℓ n b := by
  obtain ⟨π, rfl⟩ := exists_perm_of_freqComp_eq hcomp
  have hperm : a ∘ ⇑π = coordPermAction π⁻¹ a := by
    ext j
    simp [coordPermAction_apply]
  rw [hperm, normalizedEigenvalue_def, normalizedEigenvalue_def, fourierEigenvalue_coordPermAction]

/-- Characterization of monochromatic frequency compositions (Lemma `lem:constant-frequencies`):
`IsMonochromatic n (freqComp a)` holds if and only if `a` is constant (`a = fun _ ↦ c`). -/
theorem isMonochromatic_freqComp_iff {q n : ℕ} (a : Fin n → ZMod q) :
    IsMonochromatic n (freqComp a) ↔ ∃ c : ZMod q, a = fun _ ↦ c := by
  constructor
  · rintro ⟨c, hc⟩
    rw [freqComp_apply] at hc
    have hsub : Finset.univ.filter (fun j : Fin n ↦ a j = c) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hc])
    refine ⟨c, funext fun j ↦ ?_⟩
    have hj : j ∈ Finset.univ.filter (fun k : Fin n ↦ a k = c) := by
      rw [hsub]; exact Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  · rintro ⟨c, rfl⟩
    exact ⟨c, by simp [freqComp_apply]⟩

/-- The constant-frequency wave `fourierWave (fun _ ↦ c)` is constant on `Fin n → ZMod q`
if and only if `c = 0` (when `1 ≤ n` and `2 ≤ q`). -/
theorem fourierWave_const_isConstant_iff {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (c : ZMod q) :
    (∀ x : Fin n → ZMod q, fourierWave (fun _ ↦ c) x = 1) ↔ c = 0 := by
  have : NeZero q := ⟨by omega⟩
  refine ⟨fun h ↦ ?_, fun h x ↦ by subst h; simp [fourierWave_def]⟩
  let e₀ : Fin n → ZMod q := fun j ↦ if (j : ℕ) = 0 then 1 else 0
  have he₀ := h e₀
  have hsum : (∑ j : Fin n, c * e₀ j) = c := by
    let j₀ : Fin n := ⟨0, hn⟩
    rw [Finset.sum_eq_single j₀]
    · simp [j₀, e₀]
    · intro j _ hj
      have hj0 : (j : ℕ) ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      simp [e₀, hj0]
    · intro hj; exact (hj (Finset.mem_univ j₀)).elim
  rw [fourierWave_def, hsum] at he₀
  exact zmodPow_eq_one_iff.mp he₀

/-- The constant-frequency wave `fourierWave (fun _ ↦ c)` is constant on the entire vertex set
`Fin n → ZMod q` if and only if `c = 0` (`lem:constant-frequencies`). -/
theorem fourierWave_const_isConst_iff {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (c : ZMod q) :
    (∃ w : ℂ, ∀ x : Fin n → ZMod q, fourierWave (fun _ ↦ c) x = w) ↔ c = 0 := by
  constructor
  · rintro ⟨w, hw⟩
    have hw1 : w = 1 := by simpa [fourierWave_zero] using (hw 0).symm
    exact (fourierWave_const_isConstant_iff hq hn c).mp (fun x ↦ (hw x).trans hw1)
  · intro hc
    exact ⟨1, (fourierWave_const_isConstant_iff hq hn c).mpr hc⟩

/-- Constant-frequency normalized eigenvalue (Lemma `lem:constant-frequencies`,
`eq:constant-frequency`): in the even-parity regime, every constant frequency has normalized
eigenvalue `1`. -/
theorem normalizedEigenvalue_const_of_even {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) (hpar : Even ((q - 1) * ℓ)) [NeZero q] (c : ZMod q) :
    normalizedEigenvalue q ℓ n (fun _ ↦ c) = 1 := by
  have hsum_s : ∀ s ∈ balancedShiftsFinset q ℓ n, (∑ j : Fin n, s j) = 0 := by
    intro s hs
    rw [mem_balancedShiftsFinset_iff] at hs
    have hcard : ∀ c' : ZMod q, #{j : Fin n | s j = c'} = ℓ := hs
    have hstep1 : ∑ j : Fin n, s j = ∑ c' : ZMod q, ℓ • c' := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := s) (t := Finset.univ)
        (fun j _ ↦ Finset.mem_univ (s j))]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ s j = c'), s j =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ s j = c'), c' :=
        Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
      rw [hcongr, Finset.sum_const, hcard c']
    have hsum_zmod : (∑ c' : ZMod q, c') = ((∑ k ∈ Finset.range q, k : ℕ) : ZMod q) := by
      rw [Nat.cast_sum]
      refine Finset.sum_bij (fun (c' : ZMod q) _ ↦ c'.val)
        (fun c' _ ↦ Finset.mem_range.mpr (ZMod.val_lt c'))
        (fun _ _ _ _ h ↦ ZMod.val_injective q h)
        (fun k hk ↦ ⟨(k : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt
          (Finset.mem_range.mp hk)⟩)
        (fun c' _ ↦ (ZMod.natCast_zmod_val c').symm)
    rcases hpar with ⟨m, hm⟩
    have h2 : (∑ k ∈ Finset.range q, k) * 2 = q * (q - 1) := Finset.sum_range_id_mul_two q
    have hnat : ℓ * (∑ k ∈ Finset.range q, k) = q * m := by
      have hmul : (ℓ * (∑ k ∈ Finset.range q, k)) * 2 = (q * m) * 2 := by
        calc (ℓ * (∑ k ∈ Finset.range q, k)) * 2
          _ = ℓ * ((∑ k ∈ Finset.range q, k) * 2) := by ring
          _ = ℓ * (q * (q - 1)) := by rw [h2]
          _ = q * ((q - 1) * ℓ) := by ring
          _ = q * (m + m) := by rw [hm]
          _ = (q * m) * 2 := by ring
      exact Nat.mul_right_cancel two_pos hmul
    rw [hstep1, ← Finset.smul_sum, hsum_zmod, nsmul_eq_mul, ← Nat.cast_mul, hnat]
    push_cast
    simp
  have hwave : ∀ s ∈ balancedShiftsFinset q ℓ n, fourierWave (fun _ ↦ c) s = 1 := by
    intro s hs
    rw [fourierWave_def, ← Finset.mul_sum, hsum_s s hs, mul_zero, zmodPow_zero]
  have hcard_ne : ((balancedShiftsFinset q ℓ n).card : ℂ) ≠ 0 := by
    rw [card_balancedShiftsFinset hn]
    exact Nat.cast_ne_zero.mpr (balancedDegree_pos hn).ne'
  have hC : (normalizedEigenvalue q ℓ n (fun _ ↦ c) : ℂ) = 1 := by
    rw [coe_normalizedEigenvalue_eq_average hq hℓ hn, Finset.sum_congr rfl hwave,
      Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard_ne]
  exact Complex.ofReal_injective hC

/-! ### 5. Worked Examples (`ex:fourier-wave`, `ex:frequency-composition`) -/

section Examples

/-- Example `ex:fourier-wave`: for $q = 3, n = 3$, and $a = (1, 0, 0)$, the Fourier wave
$\chi_a(x)$ evaluates to $\zeta_3^{x_1}$. -/
theorem exampleFourierWave_apply (x : Fin 3 → ZMod 3) :
    fourierWave ![1, 0, 0] x = zetaQ 3 ^ (x 0).val := by
  simp [fourierWave_def, zmodPow_def, Fin.sum_univ_three]

/-- Example `ex:frequency-composition`: for $q = 3, n = 6$, the two frequency vectors
$(0, 1, 0, 2, 1, 0)$ and $(0, 0, 0, 1, 1, 2)$ have the same nonmonochromatic composition
$(3, 2, 1)$, hence the same normalized eigenvalue, while $(2, 2, 2, 2, 2, 2)$ has
monochromatic composition $(0, 0, 6)$. -/
theorem exampleFreqComp_eq :
    freqComp (![0, 1, 0, 2, 1, 0] : Fin 6 → ZMod 3) = ![3, 2, 1] ∧
    freqComp (![0, 0, 0, 1, 1, 2] : Fin 6 → ZMod 3) = ![3, 2, 1] ∧
    ¬ IsMonochromatic 6 (freqComp (![0, 1, 0, 2, 1, 0] : Fin 6 → ZMod 3)) ∧
    IsMonochromatic 6 (freqComp (![2, 2, 2, 2, 2, 2] : Fin 6 → ZMod 3)) := by
  refine ⟨funext fun c ↦ ?_, funext fun c ↦ ?_, ?_, ?_⟩
  · fin_cases c <;> decide
  · fin_cases c <;> decide
  · decide
  · decide

/-- Example `ex:frequency-composition`: matching normalized eigenvalues for the two frequencies
of composition `(3, 2, 1)`. -/
theorem exampleFreqComp_normalizedEigenvalue_eq :
    normalizedEigenvalue 3 2 6 (![0, 1, 0, 2, 1, 0] : Fin 6 → ZMod 3) =
      normalizedEigenvalue 3 2 6 (![0, 0, 0, 1, 1, 2] : Fin 6 → ZMod 3) :=
  normalizedEigenvalue_eq_of_freqComp_eq (exampleFreqComp_eq.1.trans exampleFreqComp_eq.2.1.symm)

end Examples

end Papers.arxiv_2609_15757
