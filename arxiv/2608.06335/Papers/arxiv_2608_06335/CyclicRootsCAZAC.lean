module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhou, "On number of cyclic $n$-roots
   and disjointness of Fourier supports", arXiv:2608.06335, https://arxiv.org/abs/2608.06335.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PrincipalMinorConjecture
public import PaperLib.Combinatorics.SpectralGraph.UniformMixing
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2608_06335.CyclicFourier

/-!
# Cyclic $n$-Roots and CAZAC Sequences on `ZMod n`

This module formalizes Björck's cyclic $n$-root system on $\mathbb{Z}/n\mathbb{Z}$ (`ZMod n`), the
equivalence between CAZAC sequences, bi-unimodular vectors, circulant complex Hadamard matrices, and
unimodular cyclic $n$-roots, explicit Gaussian and Björck CAZAC constructions, and the explicit
bijection between leading-one CAZAC sequences and unimodular cyclic $n$-roots from Weiqi Zhou, *On
number of cyclic $n$-roots and disjointness of Fourier supports* (`arXiv:2608.06335`), in Lean with
standard axioms:

1. **Cyclic $n$-roots on `ZMod n` and bridge to `Matrix.IsCyclicRoot`**: `IsCyclicRootVec`,
   non-vanishing coordinates, equivalence `isCyclicRootVec_iff_matrixIsCyclicRoot` and explicit
   bijection `cyclicRootVecEquivMatrix` with `Matrix.IsCyclicRoot n`, and equivalence with
   `Matrix.BjorckSaffariConjectureAt` (`bjorckSaffariConjectureAt_iff_finite_cyclicRootVec`).
2. **Bi-unimodular vectors, CAZAC sequences, circulant Hadamard matrices, and explicit sequences**:
   `IsUnimodular`, `IsBiUnimodular`, `HasLeadingEntryOne`, `IsCAZAC`, the modulation-orthogonality
   characterization of constant amplitude (`constAmplitude_iff_modulation_ortho`), the four-way
   Fourier equivalence among CAZAC and bi-unimodular vectors (`isCAZAC_iff_isBiUnimodular`,
   `isBiUnimodular_iff_fourierTransform_isBiUnimodular`, `isCAZAC_iff_fourierTransform_isCAZAC`),
   equivalence with circulant complex Hadamard matrices (`isCAZAC_iff_isHadamard_circulant`), odd
   and even Gaussian CAZAC sequences (`oddGaussianSeq`, `evenGaussianSeq`) with their
   time-frequency shift eigenvector law (`modulationPow_circulantShift_oddGaussianSeq`), and
   Björck's length-$7$ CAZAC sequence (`bjorckSeq7`, `isCAZAC_bjorckSeq7`).
3. **Bijection between unimodular cyclic $n$-roots and leading-one CAZAC sequences**: ratio map
   `cazacToCyclicRoot` and prefix-product inverse `cyclicRootToCAZAC`, bidirectional
   characterizations `isCAZAC_and_leadingEntryOne_iff` and `isUnimodular_and_cyclicRootVec_iff`,
   and the explicit equivalence `cazacLeadingOneEquivUnimodularCyclicRoot`.

## Main declarations

* `Papers.arxiv_2608_06335.IsCyclicRootVec`,
  `Papers.arxiv_2608_06335.isCyclicRootVec_iff_matrixIsCyclicRoot`,
  `Papers.arxiv_2608_06335.cyclicRootVecEquivMatrix`,
  `Papers.arxiv_2608_06335.bjorckSaffariConjectureAt_iff_finite_cyclicRootVec`.
* `Papers.arxiv_2608_06335.IsUnimodular`, `Papers.arxiv_2608_06335.IsBiUnimodular`,
  `Papers.arxiv_2608_06335.HasLeadingEntryOne`, `Papers.arxiv_2608_06335.IsCAZAC`,
  `Papers.arxiv_2608_06335.constAmplitude_iff_modulation_ortho`,
  `Papers.arxiv_2608_06335.isCAZAC_iff_isBiUnimodular`,
  `Papers.arxiv_2608_06335.isBiUnimodular_iff_fourierTransform_isBiUnimodular`,
  `Papers.arxiv_2608_06335.isCAZAC_iff_fourierTransform_isCAZAC`,
  `Papers.arxiv_2608_06335.isCAZAC_iff_isHadamard_circulant`.
* `Papers.arxiv_2608_06335.oddGaussianSeq`, `Papers.arxiv_2608_06335.isCAZAC_oddGaussianSeq`,
  `Papers.arxiv_2608_06335.modulationPow_circulantShift_oddGaussianSeq`,
  `Papers.arxiv_2608_06335.evenGaussianSeq`, `Papers.arxiv_2608_06335.isCAZAC_evenGaussianSeq`,
  `Papers.arxiv_2608_06335.bjorckSeq7`, `Papers.arxiv_2608_06335.isCAZAC_bjorckSeq7`.
* `Papers.arxiv_2608_06335.cazacToCyclicRoot`, `Papers.arxiv_2608_06335.cyclicRootToCAZAC`,
  `Papers.arxiv_2608_06335.isCAZAC_and_leadingEntryOne_iff`,
  `Papers.arxiv_2608_06335.isUnimodular_and_cyclicRootVec_iff`,
  `Papers.arxiv_2608_06335.cazacLeadingOneEquivUnimodularCyclicRoot`.

## Source correspondence

* Section 1 (`bspqr.tex`, lines 42–69):
  - `\label{EqCycR}`: `IsCyclicRootVec`, `isCyclicRootVec_def`, `isCyclicRootVec_iff`,
    `isCyclicRootVec_iff_matrixIsCyclicRoot`, `cyclicRootVecEquivMatrix`.
  - `\label{ConjBS}`: `bjorckSaffariConjectureAt_iff_finite_cyclicRootVec`.
* Section 3.1 (`bspqr.tex`, lines 319–335):
  - Bi-unimodular & CAZAC definitions: `IsUnimodular`, `IsBiUnimodular`, `HasLeadingEntryOne`,
    `IsCAZAC`, `constAmplitude_iff_modulation_ortho`.
  - `\label{EqCB}`: `isCAZAC_iff_isBiUnimodular`,
    `isBiUnimodular_iff_fourierTransform_isBiUnimodular`, `isCAZAC_iff_fourierTransform_isCAZAC`.
  - Circulant Hadamard, Gaussian & Björck sequences: `isCAZAC_iff_isHadamard_circulant`,
    `oddGaussianSeq`, `isCAZAC_oddGaussianSeq`, `modulationPow_circulantShift_oddGaussianSeq`,
    `evenGaussianSeq`, `isCAZAC_evenGaussianSeq`, `bjorckSeq7`, `isCAZAC_bjorckSeq7`,
    `hasLeadingEntryOne_bjorckSeq7`.
* Section 3.2 (`bspqr.tex`, lines 336–355):
  - `\label{EqR2C}`, `\label{EqCR}`: `cazacToCyclicRoot`, `cyclicRootToCAZAC`,
    `isCAZAC_and_leadingEntryOne_iff`, `isUnimodular_and_cyclicRootVec_iff`,
    `cazacLeadingOneEquivUnimodularCyclicRoot`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Cardinal ComplexConjugate Matrix Polynomial Topology ZMod

namespace Papers.arxiv_2608_06335

/-! ### Section 1: Cyclic $n$-Roots on `ZMod n` and Bridge to `Matrix.IsCyclicRoot` -/

section CyclicRoots

private def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.val : ZMod n)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv x := ZMod.natCast_zmod_val x

/-- Björck's cyclic $n$-root predicate on `z : ZMod n → ℂ`: all circulant homogeneous degree-$k$
sums vanish for $1 \le k < n$, and $\prod_{i \in \mathbb{Z}_n} z_i = 1$. -/
def IsCyclicRootVec {n : ℕ} [NeZero n] (z : ZMod n → ℂ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → k < n →
    ∑ i : ZMod n, (∏ r ∈ Finset.range k, z (i + (r : ZMod n))) = 0) ∧
    ∏ i : ZMod n, z i = 1

/-- Definitional expansion of `IsCyclicRootVec`. -/
theorem isCyclicRootVec_def {n : ℕ} [NeZero n] (z : ZMod n → ℂ) :
    IsCyclicRootVec z =
      ((∀ k : ℕ, 1 ≤ k → k < n →
          ∑ i : ZMod n, (∏ r ∈ Finset.range k, z (i + (r : ZMod n))) = 0) ∧
        ∏ i : ZMod n, z i = 1) := by rfl

/-- Pointwise characterization of `IsCyclicRootVec`. -/
@[simp, grind =] theorem isCyclicRootVec_iff {n : ℕ} [NeZero n] {z : ZMod n → ℂ} :
    IsCyclicRootVec z ↔
      (∀ k : ℕ, 1 ≤ k → k < n →
          ∑ i : ZMod n, (∏ r ∈ Finset.range k, z (i + (r : ZMod n))) = 0) ∧
        ∏ i : ZMod n, z i = 1 := by rfl

/-- Vanishing of the $k$-th circulant consecutive-product sum for a cyclic $n$-root ($1 \le k < n$).
-/
theorem IsCyclicRootVec.sum_prod_eq_zero {n : ℕ} [NeZero n] {z : ZMod n → ℂ}
    (hz : IsCyclicRootVec z) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∑ i : ZMod n, (∏ r ∈ Finset.range k, z (i + (r : ZMod n))) = 0 :=
  hz.1 k hk1 hkn

/-- Product-one identity $\prod_{i \in \mathbb{Z}_n} z_i = 1$ for a cyclic $n$-root. -/
theorem IsCyclicRootVec.prod_eq_one {n : ℕ} [NeZero n] {z : ZMod n → ℂ}
    (hz : IsCyclicRootVec z) : ∏ i : ZMod n, z i = 1 :=
  hz.2

/-- Every coordinate of a cyclic $n$-root is non-zero. -/
theorem IsCyclicRootVec.apply_ne_zero {n : ℕ} [NeZero n] {z : ZMod n → ℂ}
    (hz : IsCyclicRootVec z) (i : ZMod n) : z i ≠ 0 := by
  have hprod : ∏ j : ZMod n, z j ≠ 0 := by rw [hz.prod_eq_one]; exact one_ne_zero
  exact Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)

/-- Equivalence between `IsCyclicRootVec z` on `ZMod n → ℂ` and `Matrix.IsCyclicRoot n` on
`Fin n → ℂ` via natural-number residue indexing. -/
theorem isCyclicRootVec_iff_matrixIsCyclicRoot {n : ℕ} [NeZero n] (z : ZMod n → ℂ) :
    IsCyclicRootVec z ↔ Matrix.IsCyclicRoot n (fun i : Fin n ↦ z (i.val : ZMod n)) := by
  rw [isCyclicRootVec_iff, Matrix.isCyclicRoot_iff]
  have hn_pos : 0 < n := NeZero.pos n
  have hsum_eq (k : ℕ) :
      (∑ i : Fin n, ∏ r ∈ Finset.range k,
        z (((i.val + r) % n : ℕ) : ZMod n)) =
      ∑ x : ZMod n, ∏ r ∈ Finset.range k, z (x + (r : ZMod n)) := by
    refine Fintype.sum_equiv (finEquivZMod n) _ _ fun i ↦ ?_
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [ZMod.natCast_mod, Nat.cast_add]; rfl
  have hprod_eq : (∏ i : Fin n, z (i.val : ZMod n)) = ∏ x : ZMod n, z x :=
    Fintype.prod_equiv (finEquivZMod n) _ _ fun _ ↦ rfl
  refine ⟨fun ⟨hs, hp⟩ ↦ ⟨hn_pos, fun k hk1 hkn ↦ ?_, by rw [hprod_eq, hp]⟩,
    fun ⟨_, hs, hp⟩ ↦ ⟨fun k hk1 hkn ↦ ?_, by rw [← hprod_eq, hp]⟩⟩
  · rw [hsum_eq, hs k hk1 hkn]
  · rw [← hsum_eq, hs k hk1 hkn]

/-- Inverse bridge from `Matrix.IsCyclicRoot n` on `Fin n → ℂ` to `IsCyclicRootVec` on
`ZMod n → ℂ`. -/
theorem matrixIsCyclicRoot_iff_isCyclicRootVec {n : ℕ} [NeZero n] (w : Fin n → ℂ) :
    Matrix.IsCyclicRoot n w ↔
      IsCyclicRootVec (fun x : ZMod n ↦ w ⟨x.val, ZMod.val_lt x⟩) := by
  rw [isCyclicRootVec_iff_matrixIsCyclicRoot]
  have hfun : (fun i : Fin n ↦ w ⟨(i.val : ZMod n).val, ZMod.val_lt _⟩) = w := by
    ext i; congr 1; exact Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  rw [hfun]

/-- Explicit equivalence between cyclic $n$-roots indexed by `ZMod n` and cyclic $n$-roots indexed
by `Fin n`. -/
def cyclicRootVecEquivMatrix (n : ℕ) [NeZero n] :
    {z : ZMod n → ℂ // IsCyclicRootVec z} ≃ {z : Fin n → ℂ // Matrix.IsCyclicRoot n z} where
  toFun z := ⟨fun i ↦ z.1 (i.val : ZMod n), (isCyclicRootVec_iff_matrixIsCyclicRoot z.1).mp z.2⟩
  invFun w := ⟨fun x ↦ w.1 ⟨x.val, ZMod.val_lt x⟩,
    (matrixIsCyclicRoot_iff_isCyclicRootVec w.1).mp w.2⟩
  left_inv z := by
    ext x; simp
  right_inv w := by
    ext i
    exact congrArg w.1 (Fin.ext (ZMod.val_natCast_of_lt i.isLt))

@[simp] theorem cyclicRootVecEquivMatrix_apply {n : ℕ} [NeZero n]
    (z : {z : ZMod n → ℂ // IsCyclicRootVec z}) (i : Fin n) :
    (cyclicRootVecEquivMatrix n z).1 i = z.1 (i.val : ZMod n) := by rfl

@[simp] theorem cyclicRootVecEquivMatrix_symm_apply {n : ℕ} [NeZero n]
    (w : {z : Fin n → ℂ // Matrix.IsCyclicRoot n z}) (x : ZMod n) :
    ((cyclicRootVecEquivMatrix n).symm w).1 x = w.1 ⟨x.val, ZMod.val_lt x⟩ := by rfl

/-- Equivalence of `Matrix.BjorckSaffariConjectureAt n` with the `ZMod n` cyclic $n$-root
formulation `{z : ZMod n → ℂ | IsCyclicRootVec z}.Finite ↔ Squarefree n`. -/
theorem bjorckSaffariConjectureAt_iff_finite_cyclicRootVec {n : ℕ} [NeZero n] :
    Matrix.BjorckSaffariConjectureAt n ↔
      ({z : ZMod n → ℂ | IsCyclicRootVec z}.Finite ↔ Squarefree n) := by
  rw [Matrix.bjorckSaffariConjectureAt_iff]
  refine iff_congr ?_ Iff.rfl
  rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]
  exact (Equiv.finite_iff (cyclicRootVecEquivMatrix n)).symm

/-- Classification of cyclic $1$-roots on `ZMod 1`: `IsCyclicRootVec z ↔ z 0 = 1`. -/
theorem isCyclicRootVec_one_iff (z : ZMod 1 → ℂ) : IsCyclicRootVec z ↔ z 0 = 1 := by
  rw [isCyclicRootVec_iff_matrixIsCyclicRoot, Matrix.isCyclicRoot_one_iff]; rfl

/-- Classification of cyclic $2$-roots on `ZMod 2`: `IsCyclicRootVec z` holds iff
`z 0 + z 1 = 0 ∧ z 0 * z 1 = 1`. -/
theorem isCyclicRootVec_two_iff (z : ZMod 2 → ℂ) :
    IsCyclicRootVec z ↔ z 0 + z 1 = 0 ∧ z 0 * z 1 = 1 := by
  rw [isCyclicRootVec_iff_matrixIsCyclicRoot, Matrix.isCyclicRoot_two_iff_add_mul]; rfl

end CyclicRoots

/-! ### Section 2: Bi-Unimodular Vectors, CAZAC Sequences, Hadamard Matrices, and Examples -/

section CAZACAndBiUnimodular

private lemma sqrt_natCast_ne_zero (n : ℕ) [NeZero n] : (Real.sqrt n : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'

private lemma star_stdAddChar {n : ℕ} [NeZero n] (x : ZMod n) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, RCLike.star_def]

private lemma sum_stdAddChar_mul {n : ℕ} [NeZero n] (t : ZMod n) :
    ∑ s : ZMod n, ZMod.stdAddChar (t * s) = if t = 0 then (n : ℂ) else 0 := by
  split_ifs with ht
  · simp [ht]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n ht)

private lemma natCast_zmod_ne_zero_of_lt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (k : ZMod n) ≠ 0 := by
  intro h0
  have hdvd : n ∣ k := (ZMod.natCast_eq_zero_iff k n).mp h0
  exact Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) hdvd) hkn

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma mul_star_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_star_self_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

private lemma star_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ :=
  (inv_eq_of_mul_eq_one_right (mul_star_self_of_norm_eq_one hz)).symm

private lemma mem_unitary_iff_norm_eq_one (z : ℂ) : z ∈ unitary ℂ ↔ ‖z‖ = 1 := by
  rw [Unitary.mem_iff, mul_comm (star z) z, and_self, mul_star_self_eq_norm_sq,
    Complex.ofReal_eq_one]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ by rw [h, one_pow]⟩

/-- A vector `x : ZMod n → ℂ` is unimodular if every coordinate lies on the complex unit circle
(`‖x i‖ = 1`). -/
def IsUnimodular {n : ℕ} (x : ZMod n → ℂ) : Prop := ∀ i : ZMod n, ‖x i‖ = 1

/-- Definitional expansion of `IsUnimodular`. -/
theorem isUnimodular_def {n : ℕ} (x : ZMod n → ℂ) :
    IsUnimodular x = ∀ i : ZMod n, ‖x i‖ = 1 := by rfl

/-- Pointwise characterization of `IsUnimodular`. -/
@[simp, grind =] theorem isUnimodular_iff {n : ℕ} {x : ZMod n → ℂ} :
    IsUnimodular x ↔ ∀ i : ZMod n, ‖x i‖ = 1 := by rfl

/-- Every coordinate of a unimodular vector is non-zero. -/
theorem IsUnimodular.apply_ne_zero {n : ℕ} {x : ZMod n → ℂ} (hx : IsUnimodular x) (i : ZMod n) :
    x i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hx i]; exact one_ne_zero)

/-- For a unimodular vector `x`, `x i * star (x i) = 1` for every `i`. -/
theorem IsUnimodular.mul_star_self {n : ℕ} {x : ZMod n → ℂ} (hx : IsUnimodular x) (i : ZMod n) :
    x i * star (x i) = 1 :=
  mul_star_self_of_norm_eq_one (hx i)

/-- For a unimodular vector `x`, `star (x i) = (x i)⁻¹` for every `i`. -/
theorem IsUnimodular.star_eq_inv {n : ℕ} {x : ZMod n → ℂ} (hx : IsUnimodular x) (i : ZMod n) :
    star (x i) = (x i)⁻¹ :=
  star_eq_inv_of_norm_eq_one (hx i)

/-- A unimodular vector on `ZMod n` has squared $\ell^2$ norm equal to $n$. -/
theorem IsUnimodular.sum_norm_sq {n : ℕ} [NeZero n] {x : ZMod n → ℂ} (hx : IsUnimodular x) :
    ∑ i : ZMod n, ‖x i‖ ^ 2 = (n : ℝ) := by
  simp [isUnimodular_iff.mp hx]

/-- A vector `x : ZMod n → ℂ` is bi-unimodular if both `x` and its normalized cyclic Fourier
transform `fourierTransform x` are unimodular. -/
def IsBiUnimodular {n : ℕ} [NeZero n] (x : ZMod n → ℂ) : Prop :=
  IsUnimodular x ∧ IsUnimodular (fourierTransform x)

/-- Definitional expansion of `IsBiUnimodular`. -/
theorem isBiUnimodular_def {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    IsBiUnimodular x = (IsUnimodular x ∧ IsUnimodular (fourierTransform x)) := by rfl

/-- Pointwise characterization of `IsBiUnimodular`. -/
@[simp, grind =] theorem isBiUnimodular_iff {n : ℕ} [NeZero n] {x : ZMod n → ℂ} :
    IsBiUnimodular x ↔ IsUnimodular x ∧ IsUnimodular (fourierTransform x) := by rfl

/-- Predicate asserting that `x : ZMod n → ℂ` has leading coordinate `x 0 = 1`. -/
def HasLeadingEntryOne {n : ℕ} (x : ZMod n → ℂ) : Prop := x 0 = 1

/-- Definitional expansion of `HasLeadingEntryOne`. -/
theorem hasLeadingEntryOne_def {n : ℕ} (x : ZMod n → ℂ) :
    HasLeadingEntryOne x = (x 0 = 1) := by rfl

/-- Unfolding equivalence for `HasLeadingEntryOne`. -/
@[simp, grind =] theorem hasLeadingEntryOne_iff {n : ℕ} {x : ZMod n → ℂ} :
    HasLeadingEntryOne x ↔ x 0 = 1 := by rfl

/-- A vector `x : ZMod n → ℂ` is a CAZAC (constant amplitude zero autocorrelation) sequence if it
is unimodular and orthogonal to all non-trivial circulant shifts $T^k x$ for $1 \le k < n$. -/
def IsCAZAC {n : ℕ} [NeZero n] (x : ZMod n → ℂ) : Prop :=
  IsUnimodular x ∧
    ∀ k : ℕ, 1 ≤ k → k < n → ∑ i : ZMod n, circulantShift^[k] x i * star (x i) = 0

/-- Definitional expansion of `IsCAZAC`. -/
theorem isCAZAC_def {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    IsCAZAC x =
      (IsUnimodular x ∧
        ∀ k : ℕ, 1 ≤ k → k < n → ∑ i : ZMod n, circulantShift^[k] x i * star (x i) = 0) := by rfl

/-- Characterization of `IsCAZAC`. -/
@[simp, grind =] theorem isCAZAC_iff {n : ℕ} [NeZero n] {x : ZMod n → ℂ} :
    IsCAZAC x ↔
      IsUnimodular x ∧
        ∀ k : ℕ, 1 ≤ k → k < n → ∑ i : ZMod n, circulantShift^[k] x i * star (x i) = 0 := by rfl

private lemma const_iff_fourierTransform_eq_zero_of_ne_zero {n : ℕ} [NeZero n]
    (w : ZMod n → ℂ) :
    (∀ i j : ZMod n, w i = w j) ↔ ∀ t : ZMod n, t ≠ 0 → fourierTransform w t = 0 := by
  constructor
  · intro hconst t ht
    rw [fourierTransform_apply]
    have hsum : ∑ s : ZMod n, w s * ZMod.stdAddChar (s * t) =
        w 0 * ∑ s : ZMod n, ZMod.stdAddChar (t * s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [hconst s 0, mul_comm s t]
    rw [hsum, sum_stdAddChar_mul]
    split_ifs with h
    · exact absurd h ht
    · simp
  · intro hvan i j
    have hformula : ∀ s : ZMod n,
        w s = (Real.sqrt n : ℂ)⁻¹ * fourierTransform w 0 := fun s ↦ by
      conv_lhs => rw [← invFourierTransform_fourierTransform w]
      rw [invFourierTransform_apply, Finset.sum_eq_single (0 : ZMod n)]
      · simp
      · intro t _ ht; rw [hvan t ht, zero_mul]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    rw [hformula i, hformula j]

/-- Constant-amplitude characterization via discrete modulation orthogonality: `‖x i‖ = ‖x j‖` for
all `i, j : ZMod n` if and only if $\langle M^k x, x \rangle = 0$ for every $1 \le k < n$. -/
theorem constAmplitude_iff_modulation_ortho {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    (∀ i j : ZMod n, ‖x i‖ = ‖x j‖) ↔
      ∀ k : ℕ, 1 ≤ k → k < n → ∑ i : ZMod n, modulationPow k x i * star (x i) = 0 := by
  let w : ZMod n → ℂ := fun i ↦ ((‖x i‖ ^ 2 : ℝ) : ℂ)
  have hnorm_iff : (∀ i j : ZMod n, ‖x i‖ = ‖x j‖) ↔ ∀ i j : ZMod n, w i = w j := by
    refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
    simp only [w, Complex.ofReal_inj]
    exact ⟨fun h ↦ by rw [h], fun h ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h⟩
  have hmod_sum : ∀ k : ℕ,
      ∑ i : ZMod n, modulationPow k x i * star (x i) =
        (Real.sqrt n : ℂ) * fourierTransform w (k : ZMod n) := fun k ↦ by
    rw [fourierTransform_apply, ← mul_assoc, mul_inv_cancel₀ (sqrt_natCast_ne_zero n), one_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [modulationPow_apply, mul_assoc, mul_star_self_eq_norm_sq, Int.cast_natCast,
      mul_comm (k : ZMod n) i, mul_comm _ (w i)]
  rw [hnorm_iff, const_iff_fourierTransform_eq_zero_of_ne_zero]
  simp_rw [hmod_sum, mul_eq_zero_iff_left (sqrt_natCast_ne_zero n)]
  constructor
  · intro h k hk1 hkn
    exact h (k : ZMod n) (natCast_zmod_ne_zero_of_lt hk1 hkn)
  · intro h t ht
    have hval_pos : 1 ≤ t.val := by
      rcases Nat.eq_zero_or_pos t.val with h0 | hpos
      · exact absurd ((ZMod.val_eq_zero t).mp h0) ht
      · exact hpos
    simpa [ZMod.natCast_zmod_val] using h t.val hval_pos (ZMod.val_lt t)

private lemma sum_modulationPow_fourierTransform_eq_sum_circulantShift {n : ℕ} [NeZero n]
    (x : ZMod n → ℂ) (k : ℕ) :
    ∑ t : ZMod n, modulationPow k (fourierTransform x) t * star (fourierTransform x t) =
      ∑ s : ZMod n, circulantShift^[k] x s * star (x s) := by
  have h1 : ∑ t : ZMod n, modulationPow k (fourierTransform x) t * star (fourierTransform x t) =
      ∑ t : ZMod n,
        star (fourierTransform x t) * fourierTransform (circulantShift^[k] x) t := by
    rw [fourierTransform_circulantShift_iterate]
    exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  rw [h1, sum_star_mul_fourierTransform]
  exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- Equivalence between CAZAC sequences and bi-unimodular vectors on `ZMod n`. -/
theorem isCAZAC_iff_isBiUnimodular {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    IsCAZAC x ↔ IsBiUnimodular x := by
  rw [isCAZAC_iff, isBiUnimodular_iff]
  refine and_congr_right fun hx ↦ ?_
  simp_rw [← sum_modulationPow_fourierTransform_eq_sum_circulantShift,
    ← constAmplitude_iff_modulation_ortho]
  constructor
  · intro hconst i
    have hparseval : ∑ t : ZMod n, ‖fourierTransform x t‖ ^ 2 = (n : ℝ) := by
      rw [sum_norm_fourierTransform_sq, hx.sum_norm_sq]
    have hsum_const : ∑ t : ZMod n, ‖fourierTransform x t‖ ^ 2 =
        (n : ℝ) * ‖fourierTransform x i‖ ^ 2 := by
      have hterm : ∀ t : ZMod n, ‖fourierTransform x t‖ ^ 2 = ‖fourierTransform x i‖ ^ 2 :=
        fun t ↦ by rw [hconst t i]
      rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hsq : ‖fourierTransform x i‖ ^ 2 = 1 :=
      mul_left_cancel₀ hn_ne (by linarith)
    nlinarith [norm_nonneg (fourierTransform x i)]
  · intro huni i j
    rw [huni i, huni j]

/-- Bi-unimodularity is preserved and reflected by `fourierTransform`. -/
theorem isBiUnimodular_iff_fourierTransform_isBiUnimodular {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    IsBiUnimodular x ↔ IsBiUnimodular (fourierTransform x) := by
  rw [isBiUnimodular_iff, isBiUnimodular_iff, and_comm]
  refine and_congr_right fun _ ↦ ?_
  rw [isUnimodular_iff, isUnimodular_iff]
  simp_rw [fourierTransform_fourierTransform]
  exact ⟨fun h i ↦ h (-i), fun h i ↦ by simpa using h (-i)⟩

/-- `x` is a CAZAC sequence on `ZMod n` if and only if `fourierTransform x` is a CAZAC sequence. -/
theorem isCAZAC_iff_fourierTransform_isCAZAC {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    IsCAZAC x ↔ IsCAZAC (fourierTransform x) := by
  rw [isCAZAC_iff_isBiUnimodular, isCAZAC_iff_isBiUnimodular,
    isBiUnimodular_iff_fourierTransform_isBiUnimodular]

/-- Equivalence between `IsCAZAC x` and the circulant matrix `Matrix.circulant x` (with columns
$x, T x, \dots, T^{n-1} x$) being a complex Hadamard matrix. -/
theorem isCAZAC_iff_isHadamard_circulant {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    IsCAZAC x ↔ (Matrix.circulant x).IsHadamard := by
  rw [isCAZAC_iff, Matrix.isHadamard_iff]
  have hunit_iff : IsUnimodular x ↔
      ∀ i j : ZMod n, (Matrix.circulant x) i j ∈ unitary ℂ := by
    simp_rw [Matrix.circulant_apply, mem_unitary_iff_norm_eq_one, isUnimodular_iff]
    exact ⟨fun h i j ↦ h (i - j), fun h i ↦ by simpa using h i 0⟩
  have hcomm : Matrix.circulant x * (Matrix.circulant x)ᴴ =
      (Matrix.circulant x)ᴴ * Matrix.circulant x := by
    rw [Matrix.conjTranspose_circulant, Matrix.circulant_mul_comm]
  have hentry : ∀ r s : ZMod n,
      ((Matrix.circulant x)ᴴ * Matrix.circulant x) r s =
        ∑ j : ZMod n, x (j - (s - r)) * star (x j) := fun r s ↦ by
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.circulant_apply]
    refine Fintype.sum_equiv (Equiv.subRight r) _ _ fun i ↦ ?_
    simp only [Equiv.subRight_apply]
    rw [mul_comm]
    congr 2
    ring
  rw [hunit_iff, hcomm, and_self]
  refine and_congr_right fun hunit ↦ ?_
  have hx : IsUnimodular x := hunit_iff.mpr hunit
  constructor
  · intro hortho
    ext r s
    rw [hentry]
    by_cases hrs : r = s
    · subst hrs
      simp only [sub_self, sub_zero, hx.mul_star_self, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    · have hsr_ne : s - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hrs)
      have hk1 : 1 ≤ (s - r).val := by
        rcases Nat.eq_zero_or_pos (s - r).val with h0 | hpos
        · exact absurd ((ZMod.val_eq_zero _).mp h0) hsr_ne
        · exact hpos
      have hshift : (∑ j : ZMod n, x (j - (s - r)) * star (x j)) =
          ∑ j : ZMod n, circulantShift^[(s - r).val] x j * star (x j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [circulantShift_iterate_apply, ZMod.natCast_zmod_val]
      rw [hshift, hortho (s - r).val hk1 (ZMod.val_lt _), Matrix.smul_apply,
        Matrix.one_apply_ne hrs, smul_zero]
  · intro hmat k hk1 hkn
    have hk_ne : (0 : ZMod n) ≠ (k : ZMod n) := (natCast_zmod_ne_zero_of_lt hk1 hkn).symm
    have h0k := congrArg (fun M : Matrix (ZMod n) (ZMod n) ℂ ↦ M 0 (k : ZMod n)) hmat
    rw [hentry, sub_zero, Matrix.smul_apply, Matrix.one_apply_ne hk_ne, smul_zero] at h0k
    simpa only [circulantShift_iterate_apply] using h0k

/-- The odd-length discrete Gaussian sequence $g_{a,b}(k) = \zeta_n^{a k^2 + b k}$ on `ZMod n`. -/
noncomputable def oddGaussianSeq {n : ℕ} [NeZero n] (a b : ℤ) (k : ZMod n) : ℂ :=
  ZMod.stdAddChar ((a : ZMod n) * k ^ 2 + (b : ZMod n) * k)

/-- Definitional expansion of `oddGaussianSeq`. -/
theorem oddGaussianSeq_def {n : ℕ} [NeZero n] (a b : ℤ) :
    oddGaussianSeq (n := n) a b =
      fun k : ZMod n ↦ ZMod.stdAddChar ((a : ZMod n) * k ^ 2 + (b : ZMod n) * k) := by rfl

/-- Pointwise evaluation of `oddGaussianSeq`. -/
@[simp, grind =] theorem oddGaussianSeq_apply {n : ℕ} [NeZero n] (a b : ℤ) (k : ZMod n) :
    oddGaussianSeq (n := n) a b k =
      ZMod.stdAddChar ((a : ZMod n) * k ^ 2 + (b : ZMod n) * k) := by rfl

/-- Every `oddGaussianSeq` has leading entry `1`. -/
theorem hasLeadingEntryOne_oddGaussianSeq {n : ℕ} [NeZero n] (a b : ℤ) :
    HasLeadingEntryOne (oddGaussianSeq (n := n) a b) := by
  simp [hasLeadingEntryOne_iff]

/-- Every `oddGaussianSeq` is unimodular. -/
theorem isUnimodular_oddGaussianSeq {n : ℕ} [NeZero n] (a b : ℤ) :
    IsUnimodular (oddGaussianSeq (n := n) a b) :=
  fun _ ↦ (ZMod.stdAddChar (N := n)).norm_apply _

/-- Time-frequency shift eigenvector law for `oddGaussianSeq`: `oddGaussianSeq a b` is an
eigenvector of $M^{2ak} T^k$ with eigenvalue $\zeta_n^{a k^2 - b k}$. -/
theorem modulationPow_circulantShift_oddGaussianSeq {n : ℕ} [NeZero n] (a b : ℤ) (k : ℕ) :
    modulationPow (2 * a * (k : ℤ)) (circulantShift^[k] (oddGaussianSeq (n := n) a b)) =
      ZMod.stdAddChar ((a : ZMod n) * (k : ZMod n) ^ 2 - (b : ZMod n) * (k : ZMod n)) •
        oddGaussianSeq (n := n) a b := by
  ext j
  rw [modulationPow_apply, circulantShift_iterate_apply, oddGaussianSeq_apply, Pi.smul_apply,
    smul_eq_mul, oddGaussianSeq_apply, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  ring

/-- When $n$ is odd and $\gcd(a, n) = 1$, `oddGaussianSeq a b` is a CAZAC sequence on `ZMod n`. -/
theorem isCAZAC_oddGaussianSeq {n : ℕ} [NeZero n] {a b : ℤ} (hn : Odd n)
    (ha : IsCoprime a (n : ℤ)) : IsCAZAC (oddGaussianSeq (n := n) a b) := by
  refine ⟨isUnimodular_oddGaussianSeq a b, fun k hk1 hkn ↦ ?_⟩
  have hcop2 : IsCoprime (2 : ℤ) (n : ℤ) := by
    rcases hn with ⟨m, hm⟩
    refine ⟨-(m : ℤ), 1, ?_⟩
    push_cast [hm]
    ring
  rcases hcop2.mul_left ha with ⟨u, v, huv⟩
  have hu2a : (u : ZMod n) * (2 * (a : ZMod n)) = 1 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod n) huv
    push_cast at hcast
    rwa [ZMod.natCast_self, mul_zero, add_zero] at hcast
  have hfreq_ne : -(2 * (a : ZMod n) * (k : ZMod n)) ≠ 0 := by
    rw [neg_ne_zero]
    intro h0
    have hk0 : (k : ZMod n) = 0 := by
      calc (k : ZMod n) = 1 * (k : ZMod n) := (one_mul _).symm
        _ = (u : ZMod n) * (2 * (a : ZMod n)) * (k : ZMod n) := by rw [hu2a]
        _ = (u : ZMod n) * (2 * (a : ZMod n) * (k : ZMod n)) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact natCast_zmod_ne_zero_of_lt hk1 hkn hk0
  have hterm : ∀ j : ZMod n,
      circulantShift^[k] (oddGaussianSeq (n := n) a b) j * star (oddGaussianSeq (n := n) a b j) =
        ZMod.stdAddChar ((a : ZMod n) * (k : ZMod n) ^ 2 - (b : ZMod n) * (k : ZMod n)) *
          ZMod.stdAddChar (-(2 * (a : ZMod n) * (k : ZMod n)) * j) := fun j ↦ by
    rw [circulantShift_iterate_apply, oddGaussianSeq_apply, oddGaussianSeq_apply, star_stdAddChar,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_stdAddChar_mul]
  split_ifs with h
  · exact absurd h hfreq_ne
  · simp

/-- The even-length discrete Gaussian sequence $g_a(k) = \zeta_{2n}^{a k^2}$ on `ZMod n`. -/
noncomputable def evenGaussianSeq {n : ℕ} [NeZero n] (a : ℤ) (k : ZMod n) : ℂ :=
  @ZMod.stdAddChar (2 * n) ⟨by have := NeZero.ne n; omega⟩
    ((a : ZMod (2 * n)) * (k.val : ZMod (2 * n)) ^ 2)

/-- Definitional expansion of `evenGaussianSeq`. -/
theorem evenGaussianSeq_def {n : ℕ} [NeZero n] (a : ℤ) :
    evenGaussianSeq (n := n) a = fun k : ZMod n ↦
      @ZMod.stdAddChar (2 * n) ⟨by have := NeZero.ne n; omega⟩
        ((a : ZMod (2 * n)) * (k.val : ZMod (2 * n)) ^ 2) := by rfl

/-- Pointwise evaluation of `evenGaussianSeq`. -/
@[simp, grind =] theorem evenGaussianSeq_apply {n : ℕ} [NeZero n] (a : ℤ) (k : ZMod n) :
    evenGaussianSeq (n := n) a k =
      @ZMod.stdAddChar (2 * n) ⟨by have := NeZero.ne n; omega⟩
        ((a : ZMod (2 * n)) * (k.val : ZMod (2 * n)) ^ 2) := by rfl

/-- Every `evenGaussianSeq` has leading entry `1`. -/
theorem hasLeadingEntryOne_evenGaussianSeq {n : ℕ} [NeZero n] (a : ℤ) :
    HasLeadingEntryOne (evenGaussianSeq (n := n) a) := by
  let _ : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩
  rw [hasLeadingEntryOne_iff, evenGaussianSeq_apply]
  simp

/-- Every `evenGaussianSeq` is unimodular. -/
theorem isUnimodular_evenGaussianSeq {n : ℕ} [NeZero n] (a : ℤ) :
    IsUnimodular (evenGaussianSeq (n := n) a) := by
  let inst : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩
  exact fun _ ↦ (@ZMod.stdAddChar (2 * n) inst).norm_apply _

private lemma stdAddChar_two_mul_intCast {n : ℕ} [NeZero n] (m : ℤ) :
    @ZMod.stdAddChar (2 * n) ⟨by have := NeZero.ne n; omega⟩ ((2 * m : ℤ) : ZMod (2 * n)) =
      ZMod.stdAddChar (m : ZMod n) := by
  let _ : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp [hn_ne]

/-- When $n$ is even and $\gcd(a, n) = 1$, `evenGaussianSeq a` is a CAZAC sequence on `ZMod n`. -/
theorem isCAZAC_evenGaussianSeq {n : ℕ} [NeZero n] {a : ℤ} (hn : Even n)
    (ha : IsCoprime a (n : ℤ)) : IsCAZAC (evenGaussianSeq (n := n) a) := by
  let inst2n : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩
  refine ⟨isUnimodular_evenGaussianSeq a, fun k hk1 hkn ↦ ?_⟩
  rcases hn with ⟨t, ht⟩
  have h2n_zero : (2 : ZMod (2 * n)) * (n : ZMod (2 * n)) = 0 := by
    norm_cast
    exact ZMod.natCast_self (2 * n)
  have hn_sq_zero : ((n : ZMod (2 * n))) ^ 2 = 0 := by
    calc ((n : ZMod (2 * n))) ^ 2
        = ((t + t : ℕ) : ZMod (2 * n)) * (n : ZMod (2 * n)) := by rw [← ht, sq]
      _ = (t : ZMod (2 * n)) * ((2 : ZMod (2 * n)) * (n : ZMod (2 * n))) := by push_cast; ring
      _ = 0 := by rw [h2n_zero, mul_zero]
  have hval_sq : ∀ j : ZMod n,
      (((j - (k : ZMod n)).val : ZMod (2 * n))) ^ 2 =
        ((j.val : ZMod (2 * n)) - (k : ZMod (2 * n))) ^ 2 := fun j ↦ by
    have hmod : (((j.val : ℤ) - (k : ℤ) : ℤ) : ZMod n) =
        ((((j - (k : ZMod n)).val : ℕ) : ℤ) : ZMod n) := by
      push_cast; simp
    rcases (ZMod.intCast_eq_intCast_iff_dvd_sub ((j.val : ℤ) - (k : ℤ))
      (((j - (k : ZMod n)).val : ℕ) : ℤ) n).mp hmod with ⟨q, hq⟩
    have hint : (((j - (k : ZMod n)).val : ℕ) : ℤ) = (j.val : ℤ) - (k : ℤ) + (n : ℤ) * q := by
      linarith
    have hcast := congrArg (fun z : ℤ ↦ (z : ZMod (2 * n)) ^ 2) hint
    push_cast at hcast
    rw [hcast]
    calc ((j.val : ZMod (2 * n)) - (k : ZMod (2 * n)) + (n : ZMod (2 * n)) * (q : ZMod (2 * n))) ^ 2
        = ((j.val : ZMod (2 * n)) - (k : ZMod (2 * n))) ^ 2 +
            ((j.val : ZMod (2 * n)) - (k : ZMod (2 * n))) * (q : ZMod (2 * n)) *
              ((2 : ZMod (2 * n)) * (n : ZMod (2 * n))) +
            (q : ZMod (2 * n)) ^ 2 * (n : ZMod (2 * n)) ^ 2 := by ring
      _ = ((j.val : ZMod (2 * n)) - (k : ZMod (2 * n))) ^ 2 := by
            rw [h2n_zero, hn_sq_zero, mul_zero, mul_zero, add_zero, add_zero]
  have hterm : ∀ j : ZMod n,
      circulantShift^[k] (evenGaussianSeq (n := n) a) j * star (evenGaussianSeq (n := n) a j) =
        @ZMod.stdAddChar (2 * n) inst2n ((a : ZMod (2 * n)) * (k : ZMod (2 * n)) ^ 2) *
          ZMod.stdAddChar ((-(a : ZMod n) * (k : ZMod n)) * j) := fun j ↦ by
    rw [circulantShift_iterate_apply, evenGaussianSeq_apply, evenGaussianSeq_apply,
      @star_stdAddChar (2 * n) inst2n, ← @AddChar.map_add_eq_mul _ _ _ _
      (@ZMod.stdAddChar (2 * n) inst2n), hval_sq j]
    have hexp : (a : ZMod (2 * n)) * ((j.val : ZMod (2 * n)) - (k : ZMod (2 * n))) ^ 2 +
          -((a : ZMod (2 * n)) * (j.val : ZMod (2 * n)) ^ 2) =
        (a : ZMod (2 * n)) * (k : ZMod (2 * n)) ^ 2 +
          ((2 * (-(a * (k : ℤ) * (j.val : ℤ))) : ℤ) : ZMod (2 * n)) := by
      push_cast; ring
    rw [hexp, @AddChar.map_add_eq_mul _ _ _ _ (@ZMod.stdAddChar (2 * n) inst2n),
      stdAddChar_two_mul_intCast]
    congr 2
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rcases ha with ⟨u, v, huv⟩
  have hua : (u : ZMod n) * (a : ZMod n) = 1 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod n) huv
    push_cast at hcast
    rwa [ZMod.natCast_self, mul_zero, add_zero] at hcast
  have hfreq_ne : -(a : ZMod n) * (k : ZMod n) ≠ 0 := by
    intro h0
    have hk0 : (k : ZMod n) = 0 := by
      calc (k : ZMod n) = 1 * (k : ZMod n) := (one_mul _).symm
        _ = (u : ZMod n) * (a : ZMod n) * (k : ZMod n) := by rw [hua]
        _ = -((u : ZMod n) * (-(a : ZMod n) * (k : ZMod n))) := by ring
        _ = 0 := by rw [h0, mul_zero, neg_zero]
    exact natCast_zmod_ne_zero_of_lt hk1 hkn hk0
  simp_rw [hterm, ← Finset.mul_sum, sum_stdAddChar_mul]
  split_ifs with h
  · exact absurd h hfreq_ne
  · simp

/-- Björck's length-$7$ sequence $(1, 1, 1, e^{i\theta}, 1, e^{i\theta}, e^{i\theta})$ on `ZMod 7`,
where $\theta = \arccos(-3/4)$. -/
noncomputable def bjorckSeq7 (k : ZMod 7) : ℂ :=
  if k = 3 ∨ k = 5 ∨ k = 6 then Complex.exp (Complex.I * Real.arccos (-3 / 4)) else 1

/-- Definitional expansion of `bjorckSeq7`. -/
theorem bjorckSeq7_def :
    bjorckSeq7 = fun k : ZMod 7 ↦
      if k = 3 ∨ k = 5 ∨ k = 6 then Complex.exp (Complex.I * Real.arccos (-3 / 4)) else 1 := by rfl

/-- Pointwise evaluation of `bjorckSeq7`. -/
@[simp, grind =] theorem bjorckSeq7_apply (k : ZMod 7) :
    bjorckSeq7 k =
      if k = 3 ∨ k = 5 ∨ k = 6 then Complex.exp (Complex.I * Real.arccos (-3 / 4)) else 1 := by rfl

/-- `bjorckSeq7` has leading entry `1`. -/
theorem hasLeadingEntryOne_bjorckSeq7 : HasLeadingEntryOne bjorckSeq7 := by
  rw [hasLeadingEntryOne_iff, bjorckSeq7_apply]
  split_ifs with h
  · exact absurd h (by decide)
  · rfl

/-- `bjorckSeq7` is unimodular. -/
theorem isUnimodular_bjorckSeq7 : IsUnimodular bjorckSeq7 := by
  intro k
  rw [bjorckSeq7_apply]
  split_ifs
  · rw [Complex.norm_exp]; simp
  · exact norm_one

/-- Björck's length-$7$ sequence `bjorckSeq7` is a CAZAC sequence. -/
theorem isCAZAC_bjorckSeq7 : IsCAZAC bjorckSeq7 := by
  refine ⟨isUnimodular_bjorckSeq7, fun k hk1 hk7 ↦ ?_⟩
  set θ : ℝ := Real.arccos (-3 / 4)
  set ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hζ_trig : ζ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    dsimp [ζ]
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hζ_star : star ζ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [hζ_trig, star_add, star_mul, RCLike.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  have hζ_norm : ‖ζ‖ = 1 := by dsimp [ζ]; rw [Complex.norm_exp]; simp
  have hζ_mul : ζ * star ζ = 1 := mul_star_self_of_norm_eq_one hζ_norm
  have hcos : Real.cos θ = -3 / 4 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hζ_add : ζ + star ζ = (-3 / 2 : ℂ) := by
    rw [hζ_star, hζ_trig]
    calc ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) +
          ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I)
        = 2 * (Real.cos θ : ℂ) := by ring
      _ = (-3 / 2 : ℂ) := by rw [hcos]; push_cast; ring
  have huniv : (Finset.univ : Finset (ZMod 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  have hb0 : bjorckSeq7 0 = 1 := by
    rw [bjorckSeq7_apply]; split_ifs with h; { exact absurd h (by decide) }; { rfl }
  have hb1 : bjorckSeq7 1 = 1 := by
    rw [bjorckSeq7_apply]; split_ifs with h; { exact absurd h (by decide) }; { rfl }
  have hb2 : bjorckSeq7 2 = 1 := by
    rw [bjorckSeq7_apply]; split_ifs with h; { exact absurd h (by decide) }; { rfl }
  have hb3 : bjorckSeq7 3 = ζ := by
    rw [bjorckSeq7_apply]; split_ifs with h; { rfl }; { exact absurd (by decide) h }
  have hb4 : bjorckSeq7 4 = 1 := by
    rw [bjorckSeq7_apply]; split_ifs with h; { exact absurd h (by decide) }; { rfl }
  have hb5 : bjorckSeq7 5 = ζ := by
    rw [bjorckSeq7_apply]; split_ifs with h; { rfl }; { exact absurd (by decide) h }
  have hb6 : bjorckSeq7 6 = ζ := by
    rw [bjorckSeq7_apply]; split_ifs with h; { rfl }; { exact absurd (by decide) h }
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [circulantShift_iterate_apply]
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Nat.cast_one, Nat.cast_ofNat,
        show (0 - 1 : ZMod 7) = 6 by decide, show (1 - 1 : ZMod 7) = 0 by decide,
        show (2 - 1 : ZMod 7) = 1 by decide, show (3 - 1 : ZMod 7) = 2 by decide,
        show (4 - 1 : ZMod 7) = 3 by decide, show (5 - 1 : ZMod 7) = 4 by decide,
        show (6 - 1 : ZMod 7) = 5 by decide,
        show (0 - 2 : ZMod 7) = 5 by decide, show (1 - 2 : ZMod 7) = 6 by decide,
        show (2 - 2 : ZMod 7) = 0 by decide, show (3 - 2 : ZMod 7) = 1 by decide,
        show (4 - 2 : ZMod 7) = 2 by decide, show (5 - 2 : ZMod 7) = 3 by decide,
        show (6 - 2 : ZMod 7) = 4 by decide,
        show (0 - 3 : ZMod 7) = 4 by decide, show (1 - 3 : ZMod 7) = 5 by decide,
        show (2 - 3 : ZMod 7) = 6 by decide, show (3 - 3 : ZMod 7) = 0 by decide,
        show (4 - 3 : ZMod 7) = 1 by decide, show (5 - 3 : ZMod 7) = 2 by decide,
        show (6 - 3 : ZMod 7) = 3 by decide,
        show (0 - 4 : ZMod 7) = 3 by decide, show (1 - 4 : ZMod 7) = 4 by decide,
        show (2 - 4 : ZMod 7) = 5 by decide, show (3 - 4 : ZMod 7) = 6 by decide,
        show (4 - 4 : ZMod 7) = 0 by decide, show (5 - 4 : ZMod 7) = 1 by decide,
        show (6 - 4 : ZMod 7) = 2 by decide,
        show (0 - 5 : ZMod 7) = 2 by decide, show (1 - 5 : ZMod 7) = 3 by decide,
        show (2 - 5 : ZMod 7) = 4 by decide, show (3 - 5 : ZMod 7) = 5 by decide,
        show (4 - 5 : ZMod 7) = 6 by decide, show (5 - 5 : ZMod 7) = 0 by decide,
        show (6 - 5 : ZMod 7) = 1 by decide,
        show (0 - 6 : ZMod 7) = 1 by decide, show (1 - 6 : ZMod 7) = 2 by decide,
        show (2 - 6 : ZMod 7) = 3 by decide, show (3 - 6 : ZMod 7) = 4 by decide,
        show (4 - 6 : ZMod 7) = 5 by decide, show (5 - 6 : ZMod 7) = 6 by decide,
        show (6 - 6 : ZMod 7) = 0 by decide,
        hb0, hb1, hb2, hb3, hb4, hb5, hb6, star_one, hζ_mul]
      linear_combination 2 * hζ_add

/-- `bjorckSeq7` is bi-unimodular on `ZMod 7`. -/
theorem isBiUnimodular_bjorckSeq7 : IsBiUnimodular bjorckSeq7 :=
  (isCAZAC_iff_isBiUnimodular bjorckSeq7).mp isCAZAC_bjorckSeq7

end CAZACAndBiUnimodular

/-! ### Section 3: Bijection Between Unimodular Cyclic $n$-Roots and Leading-One CAZAC Sequences -/

section CAZACCyclicRootBijection

/-- Consecutive-ratio map sending `x : ZMod n → ℂ` to $z_i = x_{i+1} / x_i$. -/
noncomputable def cazacToCyclicRoot {n : ℕ} (x : ZMod n → ℂ) (i : ZMod n) : ℂ :=
  x (i + 1) / x i

/-- Definitional expansion of `cazacToCyclicRoot`. -/
theorem cazacToCyclicRoot_def {n : ℕ} (x : ZMod n → ℂ) :
    cazacToCyclicRoot x = fun i : ZMod n ↦ x (i + 1) / x i := by rfl

/-- Pointwise evaluation of `cazacToCyclicRoot`. -/
@[simp, grind =] theorem cazacToCyclicRoot_apply {n : ℕ} (x : ZMod n → ℂ) (i : ZMod n) :
    cazacToCyclicRoot x i = x (i + 1) / x i := by rfl

/-- Prefix-product map sending `z : ZMod n → ℂ` to $x_j = \prod_{r=0}^{j-1} z_r$. -/
noncomputable def cyclicRootToCAZAC {n : ℕ} (z : ZMod n → ℂ) (j : ZMod n) : ℂ :=
  ∏ r ∈ Finset.range j.val, z (r : ZMod n)

/-- Definitional expansion of `cyclicRootToCAZAC`. -/
theorem cyclicRootToCAZAC_def {n : ℕ} (z : ZMod n → ℂ) :
    cyclicRootToCAZAC z = fun j : ZMod n ↦ ∏ r ∈ Finset.range j.val, z (r : ZMod n) := by rfl

/-- Pointwise evaluation of `cyclicRootToCAZAC`. -/
@[simp, grind =] theorem cyclicRootToCAZAC_apply {n : ℕ} (z : ZMod n → ℂ) (j : ZMod n) :
    cyclicRootToCAZAC z j = ∏ r ∈ Finset.range j.val, z (r : ZMod n) := by rfl

/-- Evaluating `cyclicRootToCAZAC z` at `0` yields `1`. -/
theorem cyclicRootToCAZAC_zero {n : ℕ} (z : ZMod n → ℂ) :
    cyclicRootToCAZAC z 0 = 1 := by
  simp [cyclicRootToCAZAC_apply]

/-- `cyclicRootToCAZAC z` always satisfies `HasLeadingEntryOne`. -/
theorem hasLeadingEntryOne_cyclicRootToCAZAC {n : ℕ} (z : ZMod n → ℂ) :
    HasLeadingEntryOne (cyclicRootToCAZAC z) :=
  cyclicRootToCAZAC_zero z

/-- Telescoping consecutive-product identity for `cazacToCyclicRoot x` when `x` is nowhere zero:
$\prod_{r=0}^{k-1} z_{i+r} = x_{i+k} / x_i$. -/
theorem prod_range_cazacToCyclicRoot {n : ℕ} {x : ZMod n → ℂ} (hx : ∀ i : ZMod n, x i ≠ 0)
    (i : ZMod n) (k : ℕ) :
    ∏ r ∈ Finset.range k, cazacToCyclicRoot x (i + (r : ZMod n)) =
      x (i + (k : ZMod n)) / x i := by
  induction k with
  | zero => simp [div_self (hx i)]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, cazacToCyclicRoot_apply]
    have h1 : i + (k : ZMod n) + 1 = i + ((k + 1 : ℕ) : ZMod n) := by push_cast; ring
    rw [h1, div_mul_div_cancel₀' (hx (i + (k : ZMod n)))]

/-- Full cyclic product $\prod_{i \in \mathbb{Z}_n} (x_{i+1} / x_i) = 1$ for nowhere-zero `x`. -/
theorem prod_cazacToCyclicRoot_eq_one {n : ℕ} [NeZero n] {x : ZMod n → ℂ}
    (hx : ∀ i : ZMod n, x i ≠ 0) :
    ∏ i : ZMod n, cazacToCyclicRoot x i = 1 := by
  simp only [cazacToCyclicRoot_apply, Finset.prod_div_distrib]
  have hshift : (∏ i : ZMod n, x (i + 1)) = ∏ i : ZMod n, x i :=
    Fintype.prod_equiv (Equiv.addRight (1 : ZMod n)) _ _ fun _ ↦ rfl
  rw [hshift, div_self (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i)]

/-- Modular step recurrence `cyclicRootToCAZAC z (i + 1) = cyclicRootToCAZAC z i * z i` whenever
$\prod_{j \in \mathbb{Z}_n} z_j = 1$. -/
theorem cyclicRootToCAZAC_add_one {n : ℕ} [NeZero n] {z : ZMod n → ℂ}
    (hprod : ∏ j : ZMod n, z j = 1) (i : ZMod n) :
    cyclicRootToCAZAC z (i + 1) = cyclicRootToCAZAC z i * z i := by
  have hi_eq : i + 1 = ((i.val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  by_cases hlt : i.val + 1 < n
  · rw [hi_eq, cyclicRootToCAZAC_apply, ZMod.val_natCast_of_lt hlt, Finset.prod_range_succ,
      ← cyclicRootToCAZAC_apply, ZMod.natCast_zmod_val]
  · have hval : i.val + 1 = n := by have := ZMod.val_lt i; omega
    rw [hi_eq, hval, ZMod.natCast_self, cyclicRootToCAZAC_zero, cyclicRootToCAZAC_apply]
    have hprod_split : (∏ r ∈ Finset.range i.val, z (r : ZMod n)) * z i =
        ∏ r ∈ Finset.range (i.val + 1), z (r : ZMod n) := by
      rw [Finset.prod_range_succ, ZMod.natCast_zmod_val]
    rw [hprod_split, hval, ← Fin.prod_univ_eq_prod_range]
    have huniv : (∏ k : Fin n, z (k.val : ZMod n)) = ∏ x : ZMod n, z x :=
      Fintype.prod_equiv (finEquivZMod n) _ _ fun _ ↦ rfl
    rw [huniv, hprod]

/-- Left inverse law `cyclicRootToCAZAC (cazacToCyclicRoot x) = x` when `x` is nowhere zero and
`x 0 = 1`. -/
theorem cyclicRootToCAZAC_cazacToCyclicRoot {n : ℕ} [NeZero n] {x : ZMod n → ℂ}
    (hx : ∀ i : ZMod n, x i ≠ 0) (hx0 : x 0 = 1) :
    cyclicRootToCAZAC (cazacToCyclicRoot x) = x := by
  ext j
  have h := prod_range_cazacToCyclicRoot hx 0 j.val
  rw [zero_add, ZMod.natCast_zmod_val, hx0, div_one] at h
  simpa [cyclicRootToCAZAC_apply] using h

/-- Right inverse law `cazacToCyclicRoot (cyclicRootToCAZAC z) = z` whenever
$\prod_{i \in \mathbb{Z}_n} z_i = 1$. -/
theorem cazacToCyclicRoot_cyclicRootToCAZAC {n : ℕ} [NeZero n] {z : ZMod n → ℂ}
    (hprod : ∏ i : ZMod n, z i = 1) :
    cazacToCyclicRoot (cyclicRootToCAZAC z) = z := by
  have hz_ne : ∀ i : ZMod n, z i ≠ 0 := by
    have hp : ∏ i : ZMod n, z i ≠ 0 := by rw [hprod]; exact one_ne_zero
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)
  have hx_ne : ∀ j : ZMod n, cyclicRootToCAZAC z j ≠ 0 := fun j ↦ by
    rw [cyclicRootToCAZAC_apply]
    exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hz_ne (r : ZMod n)
  ext i
  rw [cazacToCyclicRoot_apply, cyclicRootToCAZAC_add_one hprod i,
    mul_div_cancel_left₀ _ (hx_ne i)]

private lemma star_sum_circulantShift_eq_sum_div_of_unimodular {n : ℕ} [NeZero n]
    {x : ZMod n → ℂ} (hx : IsUnimodular x) (k : ℕ) :
    star (∑ i : ZMod n, circulantShift^[k] x i * star (x i)) =
      ∑ j : ZMod n, x (j + (k : ZMod n)) / x j := by
  rw [star_sum]
  refine Fintype.sum_equiv (Equiv.subRight (k : ZMod n)) _ _ fun i ↦ ?_
  rw [Equiv.subRight_apply, circulantShift_iterate_apply, star_mul, star_star,
    hx.star_eq_inv (i - (k : ZMod n)), sub_add_cancel, div_eq_mul_inv, mul_comm]

/-- Bidirectional characterization of leading-one CAZAC sequences via unimodular cyclic $n$-roots:
`x` is CAZAC with `x 0 = 1` if and only if `x` is nowhere zero, `x 0 = 1`, and `cazacToCyclicRoot x`
is a unimodular cyclic $n$-root. -/
theorem isCAZAC_and_leadingEntryOne_iff {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    IsCAZAC x ∧ HasLeadingEntryOne x ↔
      (∀ i : ZMod n, x i ≠ 0) ∧ x 0 = 1 ∧ IsCyclicRootVec (cazacToCyclicRoot x) ∧
        IsUnimodular (cazacToCyclicRoot x) := by
  constructor
  · rintro ⟨⟨hx_uni, hx_ortho⟩, hx0⟩
    have hx_ne : ∀ i : ZMod n, x i ≠ 0 := hx_uni.apply_ne_zero
    refine ⟨hx_ne, hx0, ⟨fun k hk1 hkn ↦ ?_, prod_cazacToCyclicRoot_eq_one hx_ne⟩, fun i ↦ ?_⟩
    · simp_rw [prod_range_cazacToCyclicRoot hx_ne]
      rw [← star_sum_circulantShift_eq_sum_div_of_unimodular hx_uni k, hx_ortho k hk1 hkn,
        star_zero]
    · rw [cazacToCyclicRoot_apply, norm_div, hx_uni (i + 1), hx_uni i, div_one]
  · rintro ⟨hx_ne, hx0, hz_root, hz_uni⟩
    have hx_uni : IsUnimodular x := by
      intro j
      rw [← cyclicRootToCAZAC_cazacToCyclicRoot hx_ne hx0, cyclicRootToCAZAC_apply, norm_prod]
      exact Finset.prod_eq_one fun r _ ↦ hz_uni (r : ZMod n)
    refine ⟨⟨hx_uni, fun k hk1 hkn ↦ ?_⟩, hx0⟩
    apply star_eq_zero.mp
    rw [star_sum_circulantShift_eq_sum_div_of_unimodular hx_uni k]
    simp_rw [← prod_range_cazacToCyclicRoot hx_ne]
    exact hz_root.sum_prod_eq_zero hk1 hkn

/-- Bidirectional characterization of unimodular cyclic $n$-roots via `cyclicRootToCAZAC`: `z` is a
unimodular cyclic $n$-root if and only if $\prod_i z_i = 1$ and `cyclicRootToCAZAC z` is a CAZAC
sequence with leading entry `1`. -/
theorem isUnimodular_and_cyclicRootVec_iff {n : ℕ} [NeZero n] (z : ZMod n → ℂ) :
    IsCyclicRootVec z ∧ IsUnimodular z ↔
      ∏ i : ZMod n, z i = 1 ∧ IsCAZAC (cyclicRootToCAZAC z) ∧
        HasLeadingEntryOne (cyclicRootToCAZAC z) := by
  constructor
  · rintro ⟨hz_root, hz_uni⟩
    have hprod : ∏ i : ZMod n, z i = 1 := hz_root.prod_eq_one
    have hx_ne : ∀ j : ZMod n, cyclicRootToCAZAC z j ≠ 0 := fun j ↦ by
      rw [cyclicRootToCAZAC_apply]
      exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hz_root.apply_ne_zero (r : ZMod n)
    refine ⟨hprod, (isCAZAC_and_leadingEntryOne_iff (cyclicRootToCAZAC z)).mpr ?_⟩
    rw [cazacToCyclicRoot_cyclicRootToCAZAC hprod]
    exact ⟨hx_ne, cyclicRootToCAZAC_zero z, hz_root, hz_uni⟩
  · rintro ⟨hprod, hcazac, hlead⟩
    have h := (isCAZAC_and_leadingEntryOne_iff (cyclicRootToCAZAC z)).mp ⟨hcazac, hlead⟩
    rw [cazacToCyclicRoot_cyclicRootToCAZAC hprod] at h
    exact ⟨h.2.2.1, h.2.2.2⟩

/-- Explicit bijection between CAZAC sequences on `ZMod n` with leading entry `1` and unimodular
cyclic $n$-roots on `ZMod n`. -/
noncomputable def cazacLeadingOneEquivUnimodularCyclicRoot (n : ℕ) [NeZero n] :
    {x : ZMod n → ℂ // IsCAZAC x ∧ HasLeadingEntryOne x} ≃
      {z : ZMod n → ℂ // IsCyclicRootVec z ∧ IsUnimodular z} where
  toFun x :=
    let h := (isCAZAC_and_leadingEntryOne_iff x.1).mp x.2
    ⟨cazacToCyclicRoot x.1, h.2.2.1, h.2.2.2⟩
  invFun z :=
    let h := (isUnimodular_and_cyclicRootVec_iff z.1).mp z.2
    ⟨cyclicRootToCAZAC z.1, h.2⟩
  left_inv x := by
    have h := (isCAZAC_and_leadingEntryOne_iff x.1).mp x.2
    exact Subtype.ext (cyclicRootToCAZAC_cazacToCyclicRoot h.1 h.2.1)
  right_inv z :=
    Subtype.ext (cazacToCyclicRoot_cyclicRootToCAZAC z.2.1.prod_eq_one)

@[simp] theorem cazacLeadingOneEquivUnimodularCyclicRoot_apply {n : ℕ} [NeZero n]
    (x : {x : ZMod n → ℂ // IsCAZAC x ∧ HasLeadingEntryOne x}) :
    (cazacLeadingOneEquivUnimodularCyclicRoot n x).1 = cazacToCyclicRoot x.1 := by rfl

@[simp] theorem cazacLeadingOneEquivUnimodularCyclicRoot_symm_apply {n : ℕ} [NeZero n]
    (z : {z : ZMod n → ℂ // IsCyclicRootVec z ∧ IsUnimodular z}) :
    ((cazacLeadingOneEquivUnimodularCyclicRoot n).symm z).1 = cyclicRootToCAZAC z.1 := by rfl

end CAZACCyclicRootBijection

end Papers.arxiv_2608_06335
