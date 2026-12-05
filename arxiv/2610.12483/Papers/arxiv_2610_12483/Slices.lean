module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Jesús Bermejo Valdés, "Complex
   slices, inverses, and deformations of a three-dimensional real algebra", arXiv:2610.12483,
   https://arxiv.org/abs/2610.12483. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12483.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Associative Slices, Subalgebras, and Power-Series Exponentials of `𝒜`

Formalizes Section 4 (`\section{Associative slices and the power-associative locus}`) of
`arXiv:2610.12483`:

- The three complex slices `sliceI = spanℝ {1, i}`, `sliceJ = spanℝ {1, j}`, and
  `sliceK = spanℝ {1, k}` (`k = i + j`), their explicit `ℝ`-algebra isomorphisms with `ℂ`,
  and the uniqueness of these three planes among two-dimensional unital real subalgebras.
- Binary parenthesization trees `AssocTree` and the six-way characterization `slice_tfae`
  equating associativity of the generated unital subalgebra, parenthesization independence of
  all powers, vanishing of `(x, x, x)`, `b c (b - c) = 0`, membership in
  `sliceI ∪ sliceJ ∪ sliceK`, and quadraticity `x^2 ∈ spanℝ {1, x}`.
- Complete classification `all_realSubalgebras` of all real subalgebras (`0`, `ℝ 1`, `sliceI`,
  `sliceJ`, `sliceK`, `𝒜`), showing every nonzero subalgebra contains `1`, together with the
  single-generator criterion `det [1, x, x^2] = b c (b - c) ≠ 0` and general generating-set
  criterion `subset_generates_top_iff`.
- Termwise parenthesization independence of the exponential series on `sliceI ∪ sliceJ ∪ sliceK`,
  closed trigonometric-exponential formulas for `expL` and `expR` on each slice, `ℓ^1` norm
  bounds `‖u v‖₁ ≤ 2 ‖u‖₁ ‖v‖₁` and `‖P_n(x)‖₁ ≤ 2^(n-1) ‖x‖₁^n`, and the cubic associator
  term `(τ^3 / 6) • (x, x, x)` in `expR (τ • x) - expL (τ • x)`.

## Source correspondence

- `three_dimensional_lie_admissible_algebra.tex`
  (`arXiv:2610.12483`):
  - , ,  — `sliceI`, `sliceJ`,
    `sliceK`, `sliceIEquivComplex`, `sliceJEquivComplex`, `sliceKEquivComplex`,
    `two_dim_unital_subalgebras_iff`, `AssocTree`, `IsQuadratic`, `slice_tfae`
  -  — `IsRealSubalgebra`, `subalgClosure`,
    `nonzero_subalgebra_one_mem`, `all_realSubalgebras`, `det_one_x_sq_eq`,
    `single_generator_of_ne_zero`, `subset_generates_top_iff`
  -  — `termwise_exp_parenthesization_indep_iff`, `expL`, `expR`,
    `expL_sliceI`, `expL_sliceJ`, `expL_sliceK`, `expR_eq_expL_of_mem_slices`
  - Remark 4.4 (`Global recursive exponentials`) — `l1Norm`, `l1Norm_mul_le`,
    `l1Norm_eval_le`, `rightMulLin_cube_sub_leftMulLin_cube`, `expR_sub_expL_cubic_bound`

## Formalization Notes

None.
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2610_12483

section Slices

/-- The complex slice `\mathbb{C}_i = \mathrm{span}_{\mathbb{R}}\{\mathbf{1}, i\}`. -/
def sliceI : Submodule ℝ (AlgA ℝ) :=
  Submodule.span ℝ ({(1 : AlgA ℝ), AlgA.elemI} : Set (AlgA ℝ))

/-- The complex slice `\mathbb{C}_j = \mathrm{span}_{\mathbb{R}}\{\mathbf{1}, j\}`. -/
def sliceJ : Submodule ℝ (AlgA ℝ) :=
  Submodule.span ℝ ({(1 : AlgA ℝ), AlgA.elemJ} : Set (AlgA ℝ))

/-- The complex slice `\mathbb{C}_k = \mathrm{span}_{\mathbb{R}}\{\mathbf{1}, k\}`
where `k = i + j`. -/
def sliceK : Submodule ℝ (AlgA ℝ) :=
  Submodule.span ℝ ({(1 : AlgA ℝ), AlgA.elemK} : Set (AlgA ℝ))

theorem sliceI_def :
    sliceI = Submodule.span ℝ ({(1 : AlgA ℝ), AlgA.elemI} : Set (AlgA ℝ)) := by
  unfold sliceI; rfl

theorem sliceJ_def :
    sliceJ = Submodule.span ℝ ({(1 : AlgA ℝ), AlgA.elemJ} : Set (AlgA ℝ)) := by
  unfold sliceJ; rfl

theorem sliceK_def :
    sliceK = Submodule.span ℝ ({(1 : AlgA ℝ), AlgA.elemK} : Set (AlgA ℝ)) := by
  unfold sliceK; rfl

/-- Membership in `sliceI` is characterized by vanishing `j`-coordinate. -/
@[simp]
theorem mem_sliceI_iff (x : AlgA ℝ) : x ∈ sliceI ↔ x.imJ = 0 := by
  rw [sliceI_def, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩; simp
  · intro hx; refine ⟨x.re, x.imI, ?_⟩; ext <;> simp [hx]

/-- Membership in `sliceJ` is characterized by vanishing `i`-coordinate. -/
@[simp]
theorem mem_sliceJ_iff (x : AlgA ℝ) : x ∈ sliceJ ↔ x.imI = 0 := by
  rw [sliceJ_def, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩; simp
  · intro hx; refine ⟨x.re, x.imJ, ?_⟩; ext <;> simp [hx]

/-- Membership in `sliceK` is characterized by equal `i`- and `j`-coordinates. -/
@[simp]
theorem mem_sliceK_iff (x : AlgA ℝ) : x ∈ sliceK ↔ x.imI = x.imJ := by
  rw [sliceK_def, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩; simp
  · intro hx; refine ⟨x.re, x.imI, ?_⟩; ext <;> simp [hx]

/-- The unit `1` lies in `sliceI`. -/
theorem one_mem_sliceI : (1 : AlgA ℝ) ∈ sliceI := by simp

/-- The unit `1` lies in `sliceJ`. -/
theorem one_mem_sliceJ : (1 : AlgA ℝ) ∈ sliceJ := by simp

/-- The unit `1` lies in `sliceK`. -/
theorem one_mem_sliceK : (1 : AlgA ℝ) ∈ sliceK := by simp

/-- `sliceI` is closed under multiplication. -/
theorem mul_mem_sliceI {x y : AlgA ℝ} (hx : x ∈ sliceI) (hy : y ∈ sliceI) :
    x * y ∈ sliceI := by
  rw [mem_sliceI_iff] at hx hy ⊢; simp [hx, hy]

/-- `sliceJ` is closed under multiplication. -/
theorem mul_mem_sliceJ {x y : AlgA ℝ} (hx : x ∈ sliceJ) (hy : y ∈ sliceJ) :
    x * y ∈ sliceJ := by
  rw [mem_sliceJ_iff] at hx hy ⊢; simp [hx, hy]

/-- `sliceK` is closed under multiplication. -/
theorem mul_mem_sliceK {x y : AlgA ℝ} (hx : x ∈ sliceK) (hy : y ∈ sliceK) :
    x * y ∈ sliceK := by
  rw [mem_sliceK_iff] at hx hy ⊢
  simp only [AlgA.mul_imI, AlgA.mul_imJ, hx, hy]; ring

/-- Multiplication in `sliceI` is associative. -/
theorem sliceI_assoc {x y z : AlgA ℝ} (hx : x ∈ sliceI) (hy : y ∈ sliceI) (hz : z ∈ sliceI) :
    (x * y) * z = x * (y * z) := by
  rw [mem_sliceI_iff] at hx hy hz
  rw [← sub_eq_zero]; change associator x y z = 0; rw [associator_formula]
  ext <;> simp [hx, hy, hz]

/-- Multiplication in `sliceJ` is associative. -/
theorem sliceJ_assoc {x y z : AlgA ℝ} (hx : x ∈ sliceJ) (hy : y ∈ sliceJ) (hz : z ∈ sliceJ) :
    (x * y) * z = x * (y * z) := by
  rw [mem_sliceJ_iff] at hx hy hz
  rw [← sub_eq_zero]; change associator x y z = 0; rw [associator_formula]
  ext <;> simp [hx, hy, hz]

/-- Multiplication in `sliceK` is associative. -/
theorem sliceK_assoc {x y z : AlgA ℝ} (hx : x ∈ sliceK) (hy : y ∈ sliceK) (hz : z ∈ sliceK) :
    (x * y) * z = x * (y * z) := by
  rw [mem_sliceK_iff] at hx hy hz
  rw [← sub_eq_zero]; change associator x y z = 0; rw [associator_formula]
  ext <;> simp only [AlgA.zero_re, AlgA.zero_imI, AlgA.zero_imJ, hx, hy, hz] <;> ring

instance instMulSliceI : Mul sliceI where
  mul x y := ⟨x.1 * y.1, mul_mem_sliceI x.2 y.2⟩

instance instOneSliceI : One sliceI where
  one := ⟨1, one_mem_sliceI⟩

instance instNonUnitalNonAssocSemiringSliceI : NonUnitalNonAssocSemiring sliceI where
  left_distrib x y z := Subtype.ext (mul_add x.1 y.1 z.1)
  right_distrib x y z := Subtype.ext (add_mul x.1 y.1 z.1)
  zero_mul x := Subtype.ext (zero_mul x.1)
  mul_zero x := Subtype.ext (mul_zero x.1)

instance instMulSliceJ : Mul sliceJ where
  mul x y := ⟨x.1 * y.1, mul_mem_sliceJ x.2 y.2⟩

instance instOneSliceJ : One sliceJ where
  one := ⟨1, one_mem_sliceJ⟩

instance instNonUnitalNonAssocSemiringSliceJ : NonUnitalNonAssocSemiring sliceJ where
  left_distrib x y z := Subtype.ext (mul_add x.1 y.1 z.1)
  right_distrib x y z := Subtype.ext (add_mul x.1 y.1 z.1)
  zero_mul x := Subtype.ext (zero_mul x.1)
  mul_zero x := Subtype.ext (mul_zero x.1)

instance instMulSliceK : Mul sliceK where
  mul x y := ⟨x.1 * y.1, mul_mem_sliceK x.2 y.2⟩

instance instOneSliceK : One sliceK where
  one := ⟨1, one_mem_sliceK⟩

instance instNonUnitalNonAssocSemiringSliceK : NonUnitalNonAssocSemiring sliceK where
  left_distrib x y z := Subtype.ext (mul_add x.1 y.1 z.1)
  right_distrib x y z := Subtype.ext (add_mul x.1 y.1 z.1)
  zero_mul x := Subtype.ext (zero_mul x.1)
  mul_zero x := Subtype.ext (mul_zero x.1)

/-- Explicit `ℝ`-algebra isomorphism `sliceI ≃ₙₐ[ℝ] ℂ` sending `a • 1 + b • i ↦ a + b I`
(Theorem 4.1). -/
def sliceIEquivComplex : sliceI ≃ₙₐ[ℝ] ℂ where
  toFun x := ⟨x.1.re, x.1.imI⟩
  invFun z := ⟨⟨z.re, z.im, 0⟩, by simp⟩
  left_inv x := by
    ext1; have hx : x.1.imJ = 0 := (mem_sliceI_iff x.1).mp x.2; ext <;> simp [hx]
  right_inv z := Complex.ext rfl rfl
  map_mul' x y := by
    have hx : x.1.imJ = 0 := (mem_sliceI_iff x.1).mp x.2
    have hy : y.1.imJ = 0 := (mem_sliceI_iff y.1).mp y.2
    have hmul : (x * y : sliceI).1 = x.1 * y.1 := rfl
    apply Complex.ext
    · simp [hmul, hx]
    · simp [hmul, hx]
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' r x := by apply Complex.ext <;> simp

@[simp]
theorem sliceIEquivComplex_apply (x : sliceI) :
    sliceIEquivComplex x = ⟨x.1.re, x.1.imI⟩ := by
  unfold sliceIEquivComplex; rfl

@[simp]
theorem sliceIEquivComplex_symm_apply (z : ℂ) :
    (sliceIEquivComplex.symm z : AlgA ℝ) = ⟨z.re, z.im, 0⟩ := by
  unfold sliceIEquivComplex; rfl

theorem sliceIEquivComplex_one :
    sliceIEquivComplex (1 : sliceI) = 1 := by
  have h1 : ((1 : sliceI) : AlgA ℝ) = 1 := rfl
  apply Complex.ext <;> simp [h1]

/-- Explicit `ℝ`-algebra isomorphism `sliceJ ≃ₙₐ[ℝ] ℂ` sending `a • 1 + b • j ↦ a + b I`
(Theorem 4.1). -/
def sliceJEquivComplex : sliceJ ≃ₙₐ[ℝ] ℂ where
  toFun x := ⟨x.1.re, x.1.imJ⟩
  invFun z := ⟨⟨z.re, 0, z.im⟩, by simp⟩
  left_inv x := by
    ext1; have hx : x.1.imI = 0 := (mem_sliceJ_iff x.1).mp x.2; ext <;> simp [hx]
  right_inv z := Complex.ext rfl rfl
  map_mul' x y := by
    have hx : x.1.imI = 0 := (mem_sliceJ_iff x.1).mp x.2
    have hy : y.1.imI = 0 := (mem_sliceJ_iff y.1).mp y.2
    have hmul : (x * y : sliceJ).1 = x.1 * y.1 := rfl
    apply Complex.ext
    · simp [hmul, hy]
    · simp [hmul, hy]
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' r x := by apply Complex.ext <;> simp

@[simp]
theorem sliceJEquivComplex_apply (x : sliceJ) :
    sliceJEquivComplex x = ⟨x.1.re, x.1.imJ⟩ := by
  unfold sliceJEquivComplex; rfl

@[simp]
theorem sliceJEquivComplex_symm_apply (z : ℂ) :
    (sliceJEquivComplex.symm z : AlgA ℝ) = ⟨z.re, 0, z.im⟩ := by
  unfold sliceJEquivComplex; rfl

theorem sliceJEquivComplex_one :
    sliceJEquivComplex (1 : sliceJ) = 1 := by
  have h1 : ((1 : sliceJ) : AlgA ℝ) = 1 := rfl
  apply Complex.ext <;> simp [h1]

private lemma sqrt_seven_ne_zero : Real.sqrt 7 ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (by norm_num)

private lemma sq_sqrt_seven : Real.sqrt 7 ^ 2 = 7 :=
  Real.sq_sqrt (by norm_num)

/-- Explicit `ℝ`-algebra isomorphism `sliceK ≃ₙₐ[ℝ] ℂ` sending `a • 1 + b • k` to
`(a + b / 2) + (b * √7 / 2) I`, corresponding to `ℓ = (2 k - 1) / √7` with `ℓ^2 = -1`
(Theorem 4.1). -/
noncomputable def sliceKEquivComplex : sliceK ≃ₙₐ[ℝ] ℂ where
  toFun x := ⟨x.1.re + x.1.imI / 2, x.1.imI * Real.sqrt 7 / 2⟩
  invFun z :=
    ⟨⟨z.re - z.im / Real.sqrt 7, 2 * z.im / Real.sqrt 7, 2 * z.im / Real.sqrt 7⟩, by simp⟩
  left_inv x := by
    ext1
    have hx : x.1.imI = x.1.imJ := (mem_sliceK_iff x.1).mp x.2
    have hs : Real.sqrt 7 ≠ 0 := sqrt_seven_ne_zero
    ext
    · field_simp [hs]; ring
    · field_simp [hs]
    · rw [← hx]; field_simp [hs]
  right_inv z := by
    have hs : Real.sqrt 7 ≠ 0 := sqrt_seven_ne_zero
    apply Complex.ext
    · field_simp [hs]; ring
    · field_simp [hs]
  map_mul' x y := by
    have hx : x.1.imI = x.1.imJ := (mem_sliceK_iff x.1).mp x.2
    have hy : y.1.imI = y.1.imJ := (mem_sliceK_iff y.1).mp y.2
    have hmul : (x * y : sliceK).1 = x.1 * y.1 := rfl
    have hs7 : Real.sqrt 7 ^ 2 = 7 := sq_sqrt_seven
    apply Complex.ext
    · simp only [hmul, AlgA.mul_re, AlgA.mul_imI, Complex.mul_re, ← hx, ← hy]
      have hsq :
          (x.1.imI * Real.sqrt 7 / 2) * (y.1.imI * Real.sqrt 7 / 2) =
            7 / 4 * x.1.imI * y.1.imI := by
        calc (x.1.imI * Real.sqrt 7 / 2) * (y.1.imI * Real.sqrt 7 / 2)
            = x.1.imI * y.1.imI * (Real.sqrt 7 ^ 2) / 4 := by ring
          _ = 7 / 4 * x.1.imI * y.1.imI := by rw [hs7]; ring
      rw [hsq]; ring
    · simp only [hmul, AlgA.mul_imI, Complex.mul_im, ← hx]; ring
  map_add' x y := by apply Complex.ext <;> simp <;> ring
  map_smul' r x := by apply Complex.ext <;> simp <;> ring

@[simp]
theorem sliceKEquivComplex_apply (x : sliceK) :
    sliceKEquivComplex x = ⟨x.1.re + x.1.imI / 2, x.1.imI * Real.sqrt 7 / 2⟩ := by
  unfold sliceKEquivComplex; rfl

@[simp]
theorem sliceKEquivComplex_symm_apply (z : ℂ) :
    (sliceKEquivComplex.symm z : AlgA ℝ) =
      ⟨z.re - z.im / Real.sqrt 7, 2 * z.im / Real.sqrt 7, 2 * z.im / Real.sqrt 7⟩ := by
  unfold sliceKEquivComplex; rfl

theorem sliceKEquivComplex_one :
    sliceKEquivComplex (1 : sliceK) = 1 := by
  have h1 : ((1 : sliceK) : AlgA ℝ) = 1 := rfl
  apply Complex.ext <;> simp [h1]

end Slices

section SubalgebrasAndTFAE

/-- A real subalgebra of `AlgA ℝ` is an `ℝ`-linear subspace closed under multiplication
(Section 4, lines 363–364). -/
@[expose]
def IsRealSubalgebra (S : Submodule ℝ (AlgA ℝ)) : Prop :=
  ∀ ⦃x y : AlgA ℝ⦄, x ∈ S → y ∈ S → x * y ∈ S

theorem isRealSubalgebra_iff (S : Submodule ℝ (AlgA ℝ)) :
    IsRealSubalgebra S ↔ ∀ ⦃x y : AlgA ℝ⦄, x ∈ S → y ∈ S → x * y ∈ S := Iff.rfl

/-- The real subalgebra generated by a subset `U ⊆ AlgA ℝ`, defined as the smallest
`ℝ`-linear subspace containing `U` and closed under multiplication. -/
def subalgClosure (U : Set (AlgA ℝ)) : Submodule ℝ (AlgA ℝ) :=
  sInf { S : Submodule ℝ (AlgA ℝ) | U ⊆ (S : Set (AlgA ℝ)) ∧ IsRealSubalgebra S }

theorem subset_subalgClosure (U : Set (AlgA ℝ)) :
    U ⊆ (subalgClosure U : Set (AlgA ℝ)) := by
  intro x hx
  change x ∈ sInf { S : Submodule ℝ (AlgA ℝ) | U ⊆ (S : Set (AlgA ℝ)) ∧ IsRealSubalgebra S }
  rw [Submodule.mem_sInf]
  exact fun S hS ↦ hS.1 hx

theorem subalgClosure_isRealSubalgebra (U : Set (AlgA ℝ)) :
    IsRealSubalgebra (subalgClosure U) := by
  intro x y hx hy
  change x ∈ sInf { S : Submodule ℝ (AlgA ℝ) | U ⊆ (S : Set (AlgA ℝ)) ∧ IsRealSubalgebra S } at hx
  change y ∈ sInf { S : Submodule ℝ (AlgA ℝ) | U ⊆ (S : Set (AlgA ℝ)) ∧ IsRealSubalgebra S } at hy
  change x * y ∈ sInf { S : Submodule ℝ (AlgA ℝ) | U ⊆ (S : Set (AlgA ℝ)) ∧ IsRealSubalgebra S }
  rw [Submodule.mem_sInf] at hx hy ⊢
  exact fun S hS ↦ hS.2 (hx S hS) (hy S hS)

theorem subalgClosure_le {U : Set (AlgA ℝ)} {S : Submodule ℝ (AlgA ℝ)}
    (hU : U ⊆ (S : Set (AlgA ℝ))) (hS : IsRealSubalgebra S) :
    subalgClosure U ≤ S :=
  sInf_le ⟨hU, hS⟩

theorem span_le_subalgClosure (U : Set (AlgA ℝ)) :
    Submodule.span ℝ U ≤ subalgClosure U :=
  Submodule.span_le.mpr (subset_subalgClosure U)

private lemma finrank_algA : Module.finrank ℝ (AlgA ℝ) = 3 := by
  rw [(AlgA.coordEquiv ℝ).finrank_eq, Module.finrank_fin_fun]

private lemma linearIndependent_one_pureImag {v : AlgA ℝ} (hre : v.re = 0) (hv : v ≠ 0) :
    LinearIndependent ℝ ![1, v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • (1 : AlgA ℝ) + c 1 • v = 0 := by simpa [Fin.sum_univ_two] using hc
  have hc0 : c 0 = 0 := by
    have := congrArg AlgA.re hsum; simpa [hre] using this
  have hc1 : c 1 = 0 := by
    rw [hc0, zero_smul, zero_add] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right hv
  intro i; fin_cases i
  · exact hc0
  · exact hc1

private lemma finrank_span_pair_one {v : AlgA ℝ} (hre : v.re = 0) (hv : v ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ ({(1 : AlgA ℝ), v} : Set (AlgA ℝ))) = 2 := by
  have hli := linearIndependent_one_pureImag hre hv
  have hr : Set.range ![1, v] = ({(1 : AlgA ℝ), v} : Set (AlgA ℝ)) := by
    ext u
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hr, finrank_span_eq_card hli, Fintype.card_fin]

/-- Classification of two-dimensional unital real subalgebras of `AlgA ℝ`: a 2-dimensional
`ℝ`-subspace containing `1` is closed under multiplication if and only if it equals `sliceI`,
`sliceJ`, or `sliceK` (Theorem 4.1). -/
theorem two_dim_unital_subalgebras_iff (S : Submodule ℝ (AlgA ℝ))
    (h1 : (1 : AlgA ℝ) ∈ S) (hdim : Module.finrank ℝ S = 2) :
    IsRealSubalgebra S ↔ S = sliceI ∨ S = sliceJ ∨ S = sliceK := by
  have : FiniteDimensional ℝ (AlgA ℝ) := (AlgA.coordEquiv ℝ).symm.finiteDimensional
  constructor
  · intro hS
    have hspan1_le : Submodule.span ℝ ({(1 : AlgA ℝ)} : Set (AlgA ℝ)) ≤ S :=
      (Submodule.span_singleton_le_iff_mem (1 : AlgA ℝ) S).mpr h1
    have hspan1_dim : Module.finrank ℝ (Submodule.span ℝ ({(1 : AlgA ℝ)} : Set (AlgA ℝ))) = 1 :=
      finrank_span_singleton (by intro h; have := congrArg AlgA.re h; simp at this)
    have hlt : Submodule.span ℝ ({(1 : AlgA ℝ)} : Set (AlgA ℝ)) < S := by
      refine lt_of_le_of_ne hspan1_le ?_
      intro heq; rw [heq] at hspan1_dim; omega
    obtain ⟨w, hwS, hw_not⟩ := IsConcreteLE.exists_of_lt hlt
    set v : AlgA ℝ := w - w.re • (1 : AlgA ℝ)
    have hvS : v ∈ S := S.sub_mem hwS (S.smul_mem w.re h1)
    have hv_re : v.re = 0 := by simp [v]
    have hv_ne : v ≠ 0 := by
      intro hv0; apply hw_not
      rw [sub_eq_zero.mp hv0]; exact Submodule.mem_span_singleton.mpr ⟨w.re, rfl⟩
    have hspan1v_le : Submodule.span ℝ ({(1 : AlgA ℝ), v} : Set (AlgA ℝ)) ≤ S := by
      rw [Submodule.span_le]; rintro u (rfl | rfl)
      · exact h1
      · exact hvS
    have hspan1v_dim := finrank_span_pair_one hv_re hv_ne
    have hS_eq : S = Submodule.span ℝ ({(1 : AlgA ℝ), v} : Set (AlgA ℝ)) :=
      (Submodule.eq_of_le_of_finrank_eq hspan1v_le (by omega)).symm
    have hvv : v * v ∈ Submodule.span ℝ ({(1 : AlgA ℝ), v} : Set (AlgA ℝ)) :=
      hS_eq ▸ hS hvS hvS
    rw [Submodule.mem_span_pair] at hvv
    obtain ⟨α, β, hαβ⟩ := hvv
    have h1_imI : (v * v).imI = β * v.imI := (congrArg AlgA.imI hαβ).symm.trans (by simp)
    have h1_imJ : (v * v).imJ = β * v.imJ := (congrArg AlgA.imJ hαβ).symm.trans (by simp)
    simp only [AlgA.mul_imI, AlgA.mul_imJ, hv_re, zero_mul, zero_add] at h1_imI h1_imJ
    have hpoly : v.imI * v.imJ * (v.imI - v.imJ) = 0 := by
      linear_combination v.imI * h1_imJ - v.imJ * h1_imI
    rcases mul_eq_zero.mp hpoly with hbc | hdiff
    · rcases mul_eq_zero.mp hbc with hb | hc
      · right; left; rw [hS_eq]
        have hc_ne : v.imJ ≠ 0 := fun hc0 ↦ hv_ne (by ext <;> simp [hv_re, hb, hc0])
        ext u; simp only [mem_sliceJ_iff, Submodule.mem_span_pair]
        refine ⟨fun ⟨a, d, h⟩ ↦ by rw [← h]; simp [hb], fun hu ↦ ⟨u.re, u.imJ / v.imJ, ?_⟩⟩
        ext <;> simp [hv_re, hb, hu, div_mul_cancel₀ _ hc_ne]
      · left; rw [hS_eq]
        have hb_ne : v.imI ≠ 0 := fun hb0 ↦ hv_ne (by ext <;> simp [hv_re, hb0, hc])
        ext u; simp only [mem_sliceI_iff, Submodule.mem_span_pair]
        refine ⟨fun ⟨a, d, h⟩ ↦ by rw [← h]; simp [hc], fun hu ↦ ⟨u.re, u.imI / v.imI, ?_⟩⟩
        ext <;> simp [hv_re, hc, hu, div_mul_cancel₀ _ hb_ne]
    · right; right
      have hbc : v.imI = v.imJ := sub_eq_zero.mp hdiff
      have hb_ne : v.imI ≠ 0 := fun hb0 ↦ hv_ne (by ext <;> simp [hv_re, hb0, ← hbc])
      rw [hS_eq]; ext u; simp only [mem_sliceK_iff, Submodule.mem_span_pair]
      refine ⟨fun ⟨a, d, h⟩ ↦ by rw [← h]; simp [hbc], fun hu ↦ ⟨u.re, u.imI / v.imI, ?_⟩⟩
      ext <;> simp [hv_re, ← hbc, hu, div_mul_cancel₀ _ hb_ne]
  · rintro (rfl | rfl | rfl)
    · exact fun _ _ hx hy ↦ mul_mem_sliceI hx hy
    · exact fun _ _ hx hy ↦ mul_mem_sliceJ hx hy
    · exact fun _ _ hx hy ↦ mul_mem_sliceK hx hy

/-- Binary parenthesization trees representing arbitrary nonassociative products of copies of
an element (Section 4, Theorem 4.1). -/
inductive AssocTree where
  | leaf : AssocTree
  | node : AssocTree → AssocTree → AssocTree

/-- Number of leaves (multiplied copies) in a binary parenthesization tree. -/
@[expose]
def AssocTree.size : AssocTree → ℕ
  | .leaf => 1
  | .node t₁ t₂ => t₁.size + t₂.size

@[simp]
theorem AssocTree.size_leaf : AssocTree.leaf.size = 1 := rfl

@[simp]
theorem AssocTree.size_node (t₁ t₂ : AssocTree) :
    (AssocTree.node t₁ t₂).size = t₁.size + t₂.size := rfl

theorem AssocTree.one_le_size (t : AssocTree) : 1 ≤ t.size := by
  induction t with
  | leaf => exact le_rfl
  | node t₁ t₂ ih₁ _ => simp only [AssocTree.size_node]; omega

/-- Evaluate a binary parenthesization tree at `x : A`. -/
@[expose]
def AssocTree.eval {A : Type*} [Mul A] (x : A) : AssocTree → A
  | .leaf => x
  | .node t₁ t₂ => t₁.eval x * t₂.eval x

@[simp]
theorem AssocTree.eval_leaf {A : Type*} [Mul A] (x : A) :
    AssocTree.leaf.eval x = x := rfl

@[simp]
theorem AssocTree.eval_node {A : Type*} [Mul A] (x : A) (t₁ t₂ : AssocTree) :
    (AssocTree.node t₁ t₂).eval x = t₁.eval x * t₂.eval x := rfl

/-- An element `x : AlgA ℝ` is quadratic if `x^2 ∈ spanℝ {1, x}` (Section 4, line 361). -/
@[expose]
def IsQuadratic (x : AlgA ℝ) : Prop :=
  x * x ∈ Submodule.span ℝ ({(1 : AlgA ℝ), x} : Set (AlgA ℝ))

theorem isQuadratic_iff (x : AlgA ℝ) :
    IsQuadratic x ↔ x * x ∈ Submodule.span ℝ ({(1 : AlgA ℝ), x} : Set (AlgA ℝ)) := Iff.rfl

private lemma rightMulPow_mem_subalgClosure {x : AlgA ℝ} (n : ℕ) :
    rightMulPow x n ∈ subalgClosure ({(1 : AlgA ℝ), x} : Set (AlgA ℝ)) := by
  induction n with
  | zero => rw [rightMulPow_zero]; exact subset_subalgClosure _ (by simp)
  | succ n ih =>
    rw [rightMulPow_succ]
    exact subalgClosure_isRealSubalgebra _ (subset_subalgClosure _ (by simp)) ih

private lemma rightMulPow_mul_of_assoc {x : AlgA ℝ}
    (hass : ∀ u ∈ subalgClosure ({(1 : AlgA ℝ), x} : Set (AlgA ℝ)),
      ∀ v ∈ subalgClosure ({(1 : AlgA ℝ), x} : Set (AlgA ℝ)),
      ∀ w ∈ subalgClosure ({(1 : AlgA ℝ), x} : Set (AlgA ℝ)), (u * v) * w = u * (v * w))
    (a b : ℕ) :
    rightMulPow x a * rightMulPow x b = rightMulPow x (a + b + 1) := by
  induction a generalizing b with
  | zero => rw [rightMulPow_zero, zero_add, rightMulPow_succ]
  | succ a ih =>
    rw [rightMulPow_succ,
      hass x (subset_subalgClosure _ (by simp)) (rightMulPow x a)
        (rightMulPow_mem_subalgClosure a) (rightMulPow x b) (rightMulPow_mem_subalgClosure b),
      ih b, ← rightMulPow_succ]
    congr 1; omega

private lemma eval_eq_rightMulPow_of_assoc {x : AlgA ℝ}
    (hass : ∀ u ∈ subalgClosure ({(1 : AlgA ℝ), x} : Set (AlgA ℝ)),
      ∀ v ∈ subalgClosure ({(1 : AlgA ℝ), x} : Set (AlgA ℝ)),
      ∀ w ∈ subalgClosure ({(1 : AlgA ℝ), x} : Set (AlgA ℝ)), (u * v) * w = u * (v * w))
    (t : AssocTree) :
    t.eval x = rightMulPow x (t.size - 1) := by
  induction t with
  | leaf => simp [rightMulPow_zero]
  | node t₁ t₂ ih₁ ih₂ =>
    have h1 := t₁.one_le_size
    have h2 := t₂.one_le_size
    simp only [AssocTree.eval_node, AssocTree.size_node, ih₁, ih₂,
      rightMulPow_mul_of_assoc hass]
    congr 1; omega

private lemma mem_slices_of_poly_eq_zero {x : AlgA ℝ}
    (hpoly : x.imI * x.imJ * (x.imI - x.imJ) = 0) :
    x ∈ sliceI ∨ x ∈ sliceJ ∨ x ∈ sliceK := by
  rcases mul_eq_zero.mp hpoly with hbc | hdiff
  · rcases mul_eq_zero.mp hbc with hb | hc
    · right; left; exact (mem_sliceJ_iff x).mpr hb
    · left; exact (mem_sliceI_iff x).mpr hc
  · right; right; exact (mem_sliceK_iff x).mpr (sub_eq_zero.mp hdiff)

private lemma assoc_subalgClosure_of_mem_slices {x : AlgA ℝ}
    (hmem : x ∈ sliceI ∨ x ∈ sliceJ ∨ x ∈ sliceK) :
    ∀ u ∈ subalgClosure ({(1 : AlgA ℝ), x} : Set (AlgA ℝ)),
      ∀ v ∈ subalgClosure ({(1 : AlgA ℝ), x} : Set (AlgA ℝ)),
      ∀ w ∈ subalgClosure ({(1 : AlgA ℝ), x} : Set (AlgA ℝ)), (u * v) * w = u * (v * w) := by
  rcases hmem with hxI | hxJ | hxK
  · have hle : subalgClosure ({(1 : AlgA ℝ), x} : Set (AlgA ℝ)) ≤ sliceI :=
      subalgClosure_le (by rintro u (rfl | rfl); exacts [one_mem_sliceI, hxI])
        (fun _ _ ha hb ↦ mul_mem_sliceI ha hb)
    exact fun u hu v hv w hw ↦ sliceI_assoc (hle hu) (hle hv) (hle hw)
  · have hle : subalgClosure ({(1 : AlgA ℝ), x} : Set (AlgA ℝ)) ≤ sliceJ :=
      subalgClosure_le (by rintro u (rfl | rfl); exacts [one_mem_sliceJ, hxJ])
        (fun _ _ ha hb ↦ mul_mem_sliceJ ha hb)
    exact fun u hu v hv w hw ↦ sliceJ_assoc (hle hu) (hle hv) (hle hw)
  · have hle : subalgClosure ({(1 : AlgA ℝ), x} : Set (AlgA ℝ)) ≤ sliceK :=
      subalgClosure_le (by rintro u (rfl | rfl); exacts [one_mem_sliceK, hxK])
        (fun _ _ ha hb ↦ mul_mem_sliceK ha hb)
    exact fun u hu v hv w hw ↦ sliceK_assoc (hle hu) (hle hv) (hle hw)

private lemma tree_eval_eq_of_mem_slices {x : AlgA ℝ}
    (hmem : x ∈ sliceI ∨ x ∈ sliceJ ∨ x ∈ sliceK)
    (t₁ t₂ : AssocTree) (hsize : t₁.size = t₂.size) :
    t₁.eval x = t₂.eval x := by
  have hass := assoc_subalgClosure_of_mem_slices hmem
  rw [eval_eq_rightMulPow_of_assoc hass t₁, eval_eq_rightMulPow_of_assoc hass t₂, hsize]

/-- Six-way equivalence characterizing the associative slices and power-associative locus of
`AlgA ℝ` (Theorem 4.1). -/
theorem slice_tfae (x : AlgA ℝ) :
    List.TFAE
      [ ∀ u ∈ subalgClosure ({(1 : AlgA ℝ), x} : Set (AlgA ℝ)),
          ∀ v ∈ subalgClosure ({(1 : AlgA ℝ), x} : Set (AlgA ℝ)),
          ∀ w ∈ subalgClosure ({(1 : AlgA ℝ), x} : Set (AlgA ℝ)),
          (u * v) * w = u * (v * w),
        ∀ t₁ t₂ : AssocTree, t₁.size = t₂.size → t₁.eval x = t₂.eval x,
        associator x x x = 0,
        x.imI * x.imJ * (x.imI - x.imJ) = 0,
        x ∈ sliceI ∨ x ∈ sliceJ ∨ x ∈ sliceK,
        IsQuadratic x ] := by
  tfae_have 1 → 2 := fun hass t₁ t₂ hsize ↦ by
    rw [eval_eq_rightMulPow_of_assoc hass t₁, eval_eq_rightMulPow_of_assoc hass t₂, hsize]
  tfae_have 2 → 3 := fun heval ↦ by
    have h3 := heval (.node (.node .leaf .leaf) .leaf) (.node .leaf (.node .leaf .leaf)) rfl
    simp only [AssocTree.eval_node, AssocTree.eval_leaf] at h3
    exact sub_eq_zero.mpr h3
  tfae_have 3 → 4 := fun hassoc ↦ by
    rw [associator_self_self_self] at hassoc
    have := congrArg AlgA.imI hassoc; simpa using this
  tfae_have 4 → 5 := mem_slices_of_poly_eq_zero
  tfae_have 5 → 1 := assoc_subalgClosure_of_mem_slices
  tfae_have 5 → 6 := by
    rintro (hxI | hxJ | hxK)
    · rw [mem_sliceI_iff] at hxI; rw [isQuadratic_iff, Submodule.mem_span_pair]
      refine ⟨-(x.re ^ 2 + x.imI ^ 2), 2 * x.re, ?_⟩; ext <;> simp [hxI] <;> ring
    · rw [mem_sliceJ_iff] at hxJ; rw [isQuadratic_iff, Submodule.mem_span_pair]
      refine ⟨-(x.re ^ 2 + x.imJ ^ 2), 2 * x.re, ?_⟩; ext <;> simp [hxJ] <;> ring
    · rw [mem_sliceK_iff] at hxK; rw [isQuadratic_iff, Submodule.mem_span_pair]
      refine ⟨-(x.re ^ 2 + x.re * x.imI + 2 * x.imI ^ 2), 2 * x.re + x.imI, ?_⟩
      ext <;> simp [hxK] <;> ring
  tfae_have 6 → 4 := fun hquad ↦ by
    rw [isQuadratic_iff, Submodule.mem_span_pair] at hquad
    obtain ⟨α, β, hαβ⟩ := hquad
    have h1_imI : (x * x).imI = β * x.imI := (congrArg AlgA.imI hαβ).symm.trans (by simp)
    have h1_imJ : (x * x).imJ = β * x.imJ := (congrArg AlgA.imJ hαβ).symm.trans (by simp)
    simp only [AlgA.mul_imI, AlgA.mul_imJ] at h1_imI h1_imJ
    linear_combination x.imI * h1_imJ - x.imJ * h1_imI
  tfae_finish

private lemma one_mem_of_quadratic_ne_zero {S : Submodule ℝ (AlgA ℝ)} (hS : IsRealSubalgebra S)
    {x : AlgA ℝ} (hxS : x ∈ S) {t n : ℝ} (hn : n ≠ 0)
    (heq : x * x - t • x = (-n) • (1 : AlgA ℝ)) :
    (1 : AlgA ℝ) ∈ S := by
  have hmem : (-n) • (1 : AlgA ℝ) ∈ S := by
    rw [← heq]; exact S.sub_mem (hS hxS hxS) (S.smul_mem t hxS)
  have hsmul : (-n)⁻¹ • (-n) • (1 : AlgA ℝ) = 1 := by
    rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hn), one_smul]
  rw [← hsmul]; exact S.smul_mem (-n)⁻¹ hmem

/-- Every nonzero real subalgebra of `AlgA ℝ` contains the unit `1` (Corollary 4.2). -/
theorem nonzero_subalgebra_one_mem {S : Submodule ℝ (AlgA ℝ)}
    (hS : IsRealSubalgebra S) (hne : S ≠ ⊥) :
    (1 : AlgA ℝ) ∈ S := by
  obtain ⟨x, hxS, hx0⟩ : ∃ x ∈ S, x ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot hne
  by_cases hpoly : x.imI * x.imJ * (x.imI - x.imJ) = 0
  · rcases mem_slices_of_poly_eq_zero hpoly with hxI | hxJ | hxK
    · rw [mem_sliceI_iff] at hxI
      refine one_mem_of_quadratic_ne_zero (t := 2 * x.re) (n := x.re ^ 2 + x.imI ^ 2)
        hS hxS ?_ (by ext <;> simp [hxI] <;> ring)
      intro h0; apply hx0
      have ha : x.re = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x.re, sq_nonneg x.imI])
      have hb : x.imI = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x.re, sq_nonneg x.imI])
      ext <;> simp [ha, hb, hxI]
    · rw [mem_sliceJ_iff] at hxJ
      refine one_mem_of_quadratic_ne_zero (t := 2 * x.re) (n := x.re ^ 2 + x.imJ ^ 2)
        hS hxS ?_ (by ext <;> simp [hxJ] <;> ring)
      intro h0; apply hx0
      have ha : x.re = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x.re, sq_nonneg x.imJ])
      have hc : x.imJ = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg x.re, sq_nonneg x.imJ])
      ext <;> simp [ha, hxJ, hc]
    · rw [mem_sliceK_iff] at hxK
      refine one_mem_of_quadratic_ne_zero (t := 2 * x.re + x.imI)
        (n := x.re ^ 2 + x.re * x.imI + 2 * x.imI ^ 2)
        hS hxS ?_ (by ext <;> simp [hxK] <;> ring)
      intro h0; apply hx0
      have hsq : (x.re + x.imI / 2) ^ 2 + 7 / 4 * x.imI ^ 2 = 0 := by linarith
      have hb : x.imI = 0 :=
        sq_eq_zero_iff.mp (by linarith [sq_nonneg (x.re + x.imI / 2), sq_nonneg x.imI])
      have ha : x.re = 0 := sq_eq_zero_iff.mp (by rw [hb] at h0; simpa using h0)
      ext <;> simp [ha, hb, ← hxK]
  · have hass : associator x x x ∈ S :=
      S.sub_mem (hS (hS hxS hxS) hxS) (hS hxS (hS hxS hxS))
    rw [associator_self_self_self, ← AlgA.elemK_eq_add] at hass
    have hkS : (AlgA.elemK : AlgA ℝ) ∈ S := by
      have hsmul : (x.imI * x.imJ * (x.imI - x.imJ))⁻¹ •
          (x.imI * x.imJ * (x.imI - x.imJ)) • (AlgA.elemK : AlgA ℝ) = AlgA.elemK := by
        rw [smul_smul, inv_mul_cancel₀ hpoly, one_smul]
      rw [← hsmul]; exact S.smul_mem _ hass
    have h1 : (1 : AlgA ℝ) = (2 : ℝ)⁻¹ • (AlgA.elemK - AlgA.elemK * AlgA.elemK) := by
      rw [AlgA.elemK_mul_elemK]; ext <;> simp
    rw [h1]; exact S.smul_mem _ (S.sub_mem hkS (hS hkS hkS))

/-- Complete list of all real subalgebras of `AlgA ℝ` without assuming unitality:
`0`, `ℝ • 1`, `sliceI`, `sliceJ`, `sliceK`, and `⊤` (Corollary 4.2). -/
theorem all_realSubalgebras (S : Submodule ℝ (AlgA ℝ)) (hS : IsRealSubalgebra S) :
    S = ⊥ ∨ S = Submodule.span ℝ ({(1 : AlgA ℝ)} : Set (AlgA ℝ)) ∨
      S = sliceI ∨ S = sliceJ ∨ S = sliceK ∨ S = ⊤ := by
  have : FiniteDimensional ℝ (AlgA ℝ) := (AlgA.coordEquiv ℝ).symm.finiteDimensional
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    have h1 : (1 : AlgA ℝ) ∈ S := nonzero_subalgebra_one_mem hS hbot
    have hspan1_le : Submodule.span ℝ ({(1 : AlgA ℝ)} : Set (AlgA ℝ)) ≤ S :=
      (Submodule.span_singleton_le_iff_mem (1 : AlgA ℝ) S).mpr h1
    have hspan1_dim : Module.finrank ℝ (Submodule.span ℝ ({(1 : AlgA ℝ)} : Set (AlgA ℝ))) = 1 :=
      finrank_span_singleton (by intro h; have := congrArg AlgA.re h; simp at this)
    have hle3 : Module.finrank ℝ S ≤ 3 := by
      rw [← finrank_algA]; exact Submodule.finrank_le S
    have hge1 : 1 ≤ Module.finrank ℝ S := by
      rw [← hspan1_dim]; exact Submodule.finrank_mono hspan1_le
    interval_cases hdim : Module.finrank ℝ S
    · exact Or.inl (Submodule.eq_of_le_of_finrank_eq hspan1_le (by omega)).symm
    · right
      rcases (two_dim_unital_subalgebras_iff S h1 hdim).mp hS with hI | hJ | hK
      · exact Or.inl hI
      · exact Or.inr (Or.inl hJ)
      · exact Or.inr (Or.inr (Or.inl hK))
    · right; right; right; right
      exact Submodule.eq_top_of_finrank_eq (by rw [finrank_algA, hdim])

/-- Determinant of the coordinate matrix `[\mathbf{1}\; x\; x^2]` equals `b c (b - c)` for
`x = (a, b, c)` (Corollary 4.2). -/
theorem det_one_x_sq_eq (x : AlgA ℝ) :
    (Matrix.of ![![1, x.re, (x * x).re], ![0, x.imI, (x * x).imI],
      ![0, x.imJ, (x * x).imJ]]).det =
      x.imI * x.imJ * (x.imI - x.imJ) := by
  rw [Matrix.det_fin_three]
  simp [Matrix.of_apply, AlgA.mul_re, AlgA.mul_imI, AlgA.mul_imJ]
  ring

/-- Any element `x = (a, b, c)` outside the three complex slices (`b c (b - c) ≠ 0`) has
`{1, x, x^2}` linearly independent and generates the whole algebra `AlgA ℝ` (Corollary 4.2). -/
theorem single_generator_of_ne_zero (x : AlgA ℝ)
    (hx : x.imI * x.imJ * (x.imI - x.imJ) ≠ 0) :
    LinearIndependent ℝ ![1, x, x * x] ∧ subalgClosure ({x} : Set (AlgA ℝ)) = ⊤ := by
  have : FiniteDimensional ℝ (AlgA ℝ) := (AlgA.coordEquiv ℝ).symm.finiteDimensional
  have hb : x.imI ≠ 0 := fun h ↦ hx (by simp [h])
  have hli : LinearIndependent ℝ ![1, x, x * x] := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    have hvec : c 0 • (1 : AlgA ℝ) + c 1 • x + c 2 • (x * x) = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hsum
    have hre : c 0 + c 1 * x.re + c 2 * (x.re * x.re - x.imI * x.imI - x.imJ * x.imJ) = 0 := by
      have := congrArg AlgA.re hvec; simpa [add_assoc] using this
    have himI : c 1 * x.imI + c 2 * (x.re * x.imI + x.imI * x.re + x.imJ * x.imI) = 0 := by
      have := congrArg AlgA.imI hvec; simpa [add_assoc] using this
    have himJ : c 1 * x.imJ + c 2 * (x.re * x.imJ + x.imJ * x.imI + x.imJ * x.re) = 0 := by
      have := congrArg AlgA.imJ hvec; simpa [add_assoc] using this
    have hc2 : c 2 = 0 := by
      have hprod : c 2 * (x.imI * x.imJ * (x.imI - x.imJ)) = 0 := by
        linear_combination x.imI * himJ - x.imJ * himI
      exact (mul_eq_zero.mp hprod).resolve_right hx
    have hc1 : c 1 = 0 := by
      rw [hc2, zero_mul, add_zero] at himI
      exact (mul_eq_zero.mp himI).resolve_right hb
    have hc0 : c 0 = 0 := by rw [hc1, hc2] at hre; linarith
    intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  refine ⟨hli, ?_⟩
  set S := subalgClosure ({x} : Set (AlgA ℝ))
  have hxS : x ∈ S := subset_subalgClosure _ (Set.mem_singleton x)
  have hne : S ≠ ⊥ := fun hbot ↦ hb (by rw [hbot, Submodule.mem_bot] at hxS; simp [hxS])
  have h1S : (1 : AlgA ℝ) ∈ S := nonzero_subalgebra_one_mem (subalgClosure_isRealSubalgebra _) hne
  have hxxS : x * x ∈ S := subalgClosure_isRealSubalgebra _ hxS hxS
  have hle : Submodule.span ℝ (Set.range ![1, x, x * x]) ≤ S := by
    rw [Submodule.span_le]; rintro u ⟨i, rfl⟩; fin_cases i
    · exact h1S
    · exact hxS
    · exact hxxS
  have hdim3 : Module.finrank ℝ S = 3 := by
    apply le_antisymm
    · rw [← finrank_algA]; exact Submodule.finrank_le S
    · have := Submodule.finrank_mono hle
      rwa [finrank_span_eq_card hli, Fintype.card_fin] at this
  exact Submodule.eq_top_of_finrank_eq (by rw [finrank_algA, hdim3])

/-- A subset `U ⊆ AlgA ℝ` generates the whole algebra `AlgA ℝ` if and only if `U` is contained
in none of the three complex slices `sliceI`, `sliceJ`, `sliceK` (Corollary 4.2). -/
theorem subset_generates_top_iff (U : Set (AlgA ℝ)) :
    subalgClosure U = ⊤ ↔
      ¬ (U ⊆ (sliceI : Set (AlgA ℝ))) ∧
      ¬ (U ⊆ (sliceJ : Set (AlgA ℝ))) ∧
      ¬ (U ⊆ (sliceK : Set (AlgA ℝ))) := by
  constructor
  · intro htop
    refine ⟨fun hI ↦ ?_, fun hJ ↦ ?_, fun hK ↦ ?_⟩
    · have hle := subalgClosure_le hI (fun _ _ ha hb ↦ mul_mem_sliceI ha hb)
      rw [htop] at hle; have : (AlgA.elemJ : AlgA ℝ) ∈ sliceI := hle trivial; simp at this
    · have hle := subalgClosure_le hJ (fun _ _ ha hb ↦ mul_mem_sliceJ ha hb)
      rw [htop] at hle; have : (AlgA.elemI : AlgA ℝ) ∈ sliceJ := hle trivial; simp at this
    · have hle := subalgClosure_le hK (fun _ _ ha hb ↦ mul_mem_sliceK ha hb)
      rw [htop] at hle; have : (AlgA.elemI : AlgA ℝ) ∈ sliceK := hle trivial; simp at this
  · rintro ⟨hnotI, hnotJ, hnotK⟩
    have hsub := subset_subalgClosure U
    rcases all_realSubalgebras (subalgClosure U) (subalgClosure_isRealSubalgebra U) with
      hbot | hspan1 | hI | hJ | hK | htop
    · exfalso; apply hnotI; intro u hu
      have : u ∈ (⊥ : Submodule ℝ (AlgA ℝ)) := hbot ▸ hsub hu
      rw [Submodule.mem_bot] at this; simp [this]
    · exfalso; apply hnotI; intro u hu
      have : u ∈ Submodule.span ℝ ({(1 : AlgA ℝ)} : Set (AlgA ℝ)) := hspan1 ▸ hsub hu
      rw [Submodule.mem_span_singleton] at this; rcases this with ⟨a, rfl⟩; simp
    · exact False.elim (hnotI (hI ▸ hsub))
    · exact False.elim (hnotJ (hJ ▸ hsub))
    · exact False.elim (hnotK (hK ▸ hsub))
    · exact htop

end SubalgebrasAndTFAE

section Exponentials

/-- Termwise parenthesization independence of the exponential series `∑ P_n(x) / n!` holds
for all `n ≥ 1` if and only if `x ∈ sliceI ∨ x ∈ sliceJ ∨ x ∈ sliceK` (Corollary 4.3). -/
theorem termwise_exp_parenthesization_indep_iff (x : AlgA ℝ) :
    (∀ (n : ℕ), 1 ≤ n → ∀ (t₁ t₂ : AssocTree), t₁.size = n → t₂.size = n →
      (n.factorial : ℝ)⁻¹ • t₁.eval x = (n.factorial : ℝ)⁻¹ • t₂.eval x) ↔
    x ∈ sliceI ∨ x ∈ sliceJ ∨ x ∈ sliceK := by
  constructor
  · intro h
    have htree : ∀ t₁ t₂ : AssocTree, t₁.size = t₂.size → t₁.eval x = t₂.eval x := by
      intro t₁ t₂ hsize
      have hne : (t₁.size.factorial : ℝ)⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t₁.size))
      exact smul_right_injective (AlgA ℝ) hne (h t₁.size t₁.one_le_size t₁ t₂ rfl hsize.symm)
    have h3 := htree (.node (.node .leaf .leaf) .leaf) (.node .leaf (.node .leaf .leaf)) rfl
    simp only [AssocTree.eval_node, AssocTree.eval_leaf] at h3
    have hass : associator x x x = 0 := sub_eq_zero.mpr h3
    rw [associator_self_self_self] at hass
    have hpoly : x.imI * x.imJ * (x.imI - x.imJ) = 0 := by
      have := congrArg AlgA.imI hass; simpa using this
    exact mem_slices_of_poly_eq_zero hpoly
  · rintro hmem n _ t₁ t₂ hs₁ hs₂
    rw [tree_eval_eq_of_mem_slices hmem t₁ t₂ (hs₁.trans hs₂.symm)]

/-- Induced normed additive group structure on `AlgA ℝ` transported along
`AlgA.coordEquiv ℝ : AlgA ℝ ≃ₗ[ℝ] (Fin 3 → ℝ)`. -/
noncomputable instance instNormedAddCommGroupAlgA : NormedAddCommGroup (AlgA ℝ) :=
  NormedAddCommGroup.induced (AlgA ℝ) (Fin 3 → ℝ) (AlgA.coordEquiv ℝ)
    (AlgA.coordEquiv ℝ).injective

/-- Induced normed `ℝ`-vector space structure on `AlgA ℝ` transported along
`AlgA.coordEquiv ℝ : AlgA ℝ ≃ₗ[ℝ] (Fin 3 → ℝ)`. -/
noncomputable instance instNormedSpaceAlgA : NormedSpace ℝ (AlgA ℝ) :=
  NormedSpace.induced ℝ (AlgA ℝ) (Fin 3 → ℝ) (AlgA.coordEquiv ℝ)

private instance instFiniteDimensionalAlgA : FiniteDimensional ℝ (AlgA ℝ) :=
  (AlgA.coordEquiv ℝ).symm.finiteDimensional

private instance instCompleteSpaceAlgA : CompleteSpace (AlgA ℝ) :=
  FiniteDimensional.completeSpace ℝ (AlgA ℝ)

/-- Left multiplication operator `L_x : AlgA ℝ →L[ℝ] AlgA ℝ` (`y ↦ x * y`). -/
noncomputable def leftMulLin (x : AlgA ℝ) : AlgA ℝ →L[ℝ] AlgA ℝ :=
  LinearMap.toContinuousLinearMap (AlgA.mulBilin ℝ x)

/-- Right multiplication operator `R_x : AlgA ℝ →L[ℝ] AlgA ℝ` (`y ↦ y * x`). -/
noncomputable def rightMulLin (x : AlgA ℝ) : AlgA ℝ →L[ℝ] AlgA ℝ :=
  LinearMap.toContinuousLinearMap ((AlgA.mulBilin ℝ).flip x)

@[simp]
theorem leftMulLin_apply (x y : AlgA ℝ) : leftMulLin x y = x * y := by
  unfold leftMulLin
  have h := LinearMap.coe_toContinuousLinearMap (AlgA.mulBilin ℝ x)
  rw [← AlgA.mulBilin_apply x y]
  exact congrArg (fun g ↦ g y) h

@[simp]
theorem rightMulLin_apply (x y : AlgA ℝ) : rightMulLin x y = y * x := by
  unfold rightMulLin
  have h := LinearMap.coe_toContinuousLinearMap ((AlgA.mulBilin ℝ).flip x)
  rw [← AlgA.mulBilin_apply y x]
  exact congrArg (fun g ↦ g y) h

/-- Left-recursive matrix exponential `E_L(x) = \exp(L_x)\mathbf{1}` (Remark 4.4). -/
noncomputable def expL (x : AlgA ℝ) : AlgA ℝ :=
  NormedSpace.exp (leftMulLin x) 1

/-- Right-recursive matrix exponential `E_R(x) = \exp(R_x)\mathbf{1}` (Remark 4.4). -/
noncomputable def expR (x : AlgA ℝ) : AlgA ℝ :=
  NormedSpace.exp (rightMulLin x) 1

theorem expL_def (x : AlgA ℝ) : expL x = NormedSpace.exp (leftMulLin x) 1 := by
  unfold expL; rfl

theorem expR_def (x : AlgA ℝ) : expR x = NormedSpace.exp (rightMulLin x) 1 := by
  unfold expR; rfl

private noncomputable def sliceIIncl : ℂ →L[ℝ] AlgA ℝ where
  toFun z := ⟨z.re, z.im, 0⟩
  map_add' z w := by ext <;> simp
  map_smul' r z := by ext <;> simp
  cont := by
    have heq : (fun z : ℂ ↦ (⟨z.re, z.im, 0⟩ : AlgA ℝ)) =
        fun z : ℂ ↦ (AlgA.coordEquiv ℝ).symm ![z.re, z.im, 0] := by
      funext z; simp
    rw [heq]
    refine ((AlgA.coordEquiv ℝ).symm.toContinuousLinearEquiv.continuous).comp
      (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact Complex.continuous_re
    · exact Complex.continuous_im
    · exact continuous_const

private noncomputable def sliceJIncl : ℂ →L[ℝ] AlgA ℝ where
  toFun z := ⟨z.re, 0, z.im⟩
  map_add' z w := by ext <;> simp
  map_smul' r z := by ext <;> simp
  cont := by
    have heq : (fun z : ℂ ↦ (⟨z.re, 0, z.im⟩ : AlgA ℝ)) =
        fun z : ℂ ↦ (AlgA.coordEquiv ℝ).symm ![z.re, 0, z.im] := by
      funext z; simp
    rw [heq]
    refine ((AlgA.coordEquiv ℝ).symm.toContinuousLinearEquiv.continuous).comp
      (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact Complex.continuous_re
    · exact continuous_const
    · exact Complex.continuous_im

private noncomputable def sliceKIncl : ℂ →L[ℝ] AlgA ℝ where
  toFun z := ⟨z.re - z.im / Real.sqrt 7, 2 * z.im / Real.sqrt 7, 2 * z.im / Real.sqrt 7⟩
  map_add' z w := by ext <;> simp <;> ring
  map_smul' r z := by ext <;> simp <;> ring
  cont := by
    have heq :
        (fun z : ℂ ↦
          (⟨z.re - z.im / Real.sqrt 7, 2 * z.im / Real.sqrt 7, 2 * z.im / Real.sqrt 7⟩ :
            AlgA ℝ)) =
          fun z : ℂ ↦
            (AlgA.coordEquiv ℝ).symm
              ![z.re - z.im / Real.sqrt 7, 2 * z.im / Real.sqrt 7, 2 * z.im / Real.sqrt 7] := by
      funext z; simp
    rw [heq]
    refine ((AlgA.coordEquiv ℝ).symm.toContinuousLinearEquiv.continuous).comp
      (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact Complex.continuous_re.sub (Complex.continuous_im.div_const _)
    · exact (continuous_const.mul Complex.continuous_im).div_const _
    · exact (continuous_const.mul Complex.continuous_im).div_const _

private lemma sliceIIncl_apply (z : ℂ) : sliceIIncl z = ⟨z.re, z.im, 0⟩ := rfl
private lemma sliceJIncl_apply (z : ℂ) : sliceJIncl z = ⟨z.re, 0, z.im⟩ := rfl
private lemma sliceKIncl_apply (z : ℂ) :
    sliceKIncl z =
      ⟨z.re - z.im / Real.sqrt 7, 2 * z.im / Real.sqrt 7, 2 * z.im / Real.sqrt 7⟩ := rfl

private lemma sliceIIncl_mul (z w : ℂ) : sliceIIncl (z * w) = sliceIIncl z * sliceIIncl w := by
  ext <;> simp [sliceIIncl_apply]

private lemma sliceJIncl_mul (z w : ℂ) : sliceJIncl (z * w) = sliceJIncl z * sliceJIncl w := by
  ext <;> simp [sliceJIncl_apply]

private lemma sliceKIncl_mul (z w : ℂ) : sliceKIncl (z * w) = sliceKIncl z * sliceKIncl w := by
  have hs7 : Real.sqrt 7 ^ 2 = 7 := sq_sqrt_seven
  have hs : Real.sqrt 7 ≠ 0 := sqrt_seven_ne_zero
  ext
  · simp only [sliceKIncl_apply, Complex.mul_re, Complex.mul_im, AlgA.mul_re]
    have hsq :
        (2 * z.im / Real.sqrt 7) * (2 * w.im / Real.sqrt 7) = 4 * z.im * w.im / 7 := by
      calc (2 * z.im / Real.sqrt 7) * (2 * w.im / Real.sqrt 7)
          = 4 * z.im * w.im / (Real.sqrt 7 ^ 2) := by ring
        _ = 4 * z.im * w.im / 7 := by rw [hs7]
    rw [hsq]; field_simp [hs]; ring_nf; rw [hs7]; ring
  · simp only [sliceKIncl_apply, Complex.mul_im, AlgA.mul_imI]; ring
  · simp only [sliceKIncl_apply, Complex.mul_im, AlgA.mul_imJ]; ring

private lemma sliceIIncl_one : sliceIIncl 1 = 1 := by ext <;> simp [sliceIIncl_apply]
private lemma sliceJIncl_one : sliceJIncl 1 = 1 := by ext <;> simp [sliceJIncl_apply]
private lemma sliceKIncl_one : sliceKIncl 1 = 1 := by ext <;> simp [sliceKIncl_apply]

private lemma summable_expSeries_fact {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (x : 𝔸) :
    Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • x ^ n) :=
  (NormedSpace.expSeries_summable (𝕂 := ℝ) x).congr
    (fun n ↦ NormedSpace.expSeries_apply_eq x n)

private lemma exp_map_apply_one (L : AlgA ℝ →L[ℝ] AlgA ℝ) (φ : ℂ →L[ℝ] AlgA ℝ) (z : ℂ)
    (hpow : ∀ n : ℕ, (L ^ n) 1 = φ (z ^ n)) :
    NormedSpace.exp L 1 = φ (Complex.exp z) := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  change (ContinuousLinearMap.apply ℝ (AlgA ℝ) 1) (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • L ^ n) = _
  rw [(ContinuousLinearMap.apply ℝ (AlgA ℝ) 1).map_tsum (summable_expSeries_fact L)]
  have hterm :
      (fun n : ℕ ↦ (ContinuousLinearMap.apply ℝ (AlgA ℝ) 1) ((n.factorial : ℝ)⁻¹ • L ^ n)) =
        fun n : ℕ ↦ φ ((n.factorial : ℝ)⁻¹ • z ^ n) := by
    funext n
    change ((n.factorial : ℝ)⁻¹ • L ^ n) 1 = φ ((n.factorial : ℝ)⁻¹ • z ^ n)
    rw [smul_apply, hpow n, map_smul]
  rw [hterm, ← φ.map_tsum (summable_expSeries_fact z)]
  have hexp : ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • z ^ n = Complex.exp z := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) z).symm
  rw [hexp]

private lemma expL_of_hom (φ : ℂ →L[ℝ] AlgA ℝ) (h1 : φ 1 = 1)
    (hmul : ∀ z w : ℂ, φ (z * w) = φ z * φ w) (z : ℂ) :
    expL (φ z) = φ (Complex.exp z) := by
  refine exp_map_apply_one _ φ z fun n ↦ ?_
  induction n with
  | zero => simpa using h1.symm
  | succ n ih =>
    have hstep : (leftMulLin (φ z) ^ (n + 1)) 1 = leftMulLin (φ z) ((leftMulLin (φ z) ^ n) 1) := by
      rw [pow_succ']; rfl
    rw [hstep, ih, leftMulLin_apply, ← hmul, ← pow_succ']

private lemma expR_of_hom (φ : ℂ →L[ℝ] AlgA ℝ) (h1 : φ 1 = 1)
    (hmul : ∀ z w : ℂ, φ (z * w) = φ z * φ w) (z : ℂ) :
    expR (φ z) = φ (Complex.exp z) := by
  refine exp_map_apply_one _ φ z fun n ↦ ?_
  induction n with
  | zero => simpa using h1.symm
  | succ n ih =>
    have hstep :
        (rightMulLin (φ z) ^ (n + 1)) 1 = rightMulLin (φ z) ((rightMulLin (φ z) ^ n) 1) := by
      rw [pow_succ']; rfl
    rw [hstep, ih, rightMulLin_apply, ← hmul, mul_comm, ← pow_succ']

/-- Closed exponential formula on `sliceI`:
`\exp(a \mathbf{1} + b i) = e^a (\cos b\,\mathbf{1} + \sin b\,i)` (Corollary 4.3). -/
theorem expL_sliceI (a b : ℝ) :
    expL (a • (1 : AlgA ℝ) + b • AlgA.elemI) =
      Real.exp a • (Real.cos b • (1 : AlgA ℝ) + Real.sin b • AlgA.elemI) := by
  have harg : a • (1 : AlgA ℝ) + b • AlgA.elemI = sliceIIncl (↑a + ↑b * Complex.I) := by
    ext <;> simp [sliceIIncl_apply]
  rw [harg, expL_of_hom sliceIIncl sliceIIncl_one sliceIIncl_mul, Complex.exp_add_mul_I]
  ext <;> simp [sliceIIncl_apply, Complex.exp_ofReal_re, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re]

/-- Closed exponential formula on `sliceJ`:
`\exp(a \mathbf{1} + b j) = e^a (\cos b\,\mathbf{1} + \sin b\,j)` (Corollary 4.3). -/
theorem expL_sliceJ (a b : ℝ) :
    expL (a • (1 : AlgA ℝ) + b • AlgA.elemJ) =
      Real.exp a • (Real.cos b • (1 : AlgA ℝ) + Real.sin b • AlgA.elemJ) := by
  have harg : a • (1 : AlgA ℝ) + b • AlgA.elemJ = sliceJIncl (↑a + ↑b * Complex.I) := by
    ext <;> simp [sliceJIncl_apply]
  rw [harg, expL_of_hom sliceJIncl sliceJIncl_one sliceJIncl_mul, Complex.exp_add_mul_I]
  ext <;> simp [sliceJIncl_apply, Complex.exp_ofReal_re, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re]

/-- Closed exponential formula on `sliceK`:
`\exp(a \mathbf{1} + b k) = e^{a + b/2} (\cos(\sqrt{7} b / 2)\,\mathbf{1} +
\sin(\sqrt{7} b / 2)\,(2k - \mathbf{1})/\sqrt{7})` (Corollary 4.3). -/
theorem expL_sliceK (a b : ℝ) :
    expL (a • (1 : AlgA ℝ) + b • AlgA.elemK) =
      Real.exp (a + b / 2) •
        (Real.cos (Real.sqrt 7 * b / 2) • (1 : AlgA ℝ) +
          Real.sin (Real.sqrt 7 * b / 2) •
            ((Real.sqrt 7)⁻¹ • ((2 : ℝ) • AlgA.elemK - 1))) := by
  have hs : Real.sqrt 7 ≠ 0 := sqrt_seven_ne_zero
  set z : ℂ := ↑(a + b / 2) + ↑(Real.sqrt 7 * b / 2) * Complex.I
  have harg : a • (1 : AlgA ℝ) + b • AlgA.elemK = sliceKIncl z := by
    ext
    · simp only [z, sliceKIncl_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, zero_add, AlgA.add_re, AlgA.smul_re, AlgA.one_re,
        AlgA.elemK_re]
      field_simp [hs]; ring
    · simp only [z, sliceKIncl_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
        AlgA.add_imI, AlgA.smul_imI, AlgA.one_imI, AlgA.elemK_imI]
      field_simp [hs]; ring
    · simp only [z, sliceKIncl_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
        AlgA.add_imJ, AlgA.smul_imJ, AlgA.one_imJ, AlgA.elemK_imJ]
      field_simp [hs]; ring
  rw [harg, expL_of_hom sliceKIncl sliceKIncl_one sliceKIncl_mul, Complex.exp_add_mul_I]
  ext
  · simp only [sliceKIncl_apply, Complex.mul_re, Complex.exp_ofReal_re, Complex.add_re,
      Complex.cos_ofReal_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
      Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.exp_ofReal_im,
      zero_mul, sub_zero, Complex.add_im, Complex.cos_ofReal_im, zero_add, AlgA.smul_re,
      AlgA.add_re, AlgA.one_re, AlgA.sub_re, AlgA.elemK_re]
    ring
  · simp only [sliceKIncl_apply, Complex.mul_im, Complex.exp_ofReal_re, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_im, mul_one,
      Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add, Complex.exp_ofReal_im,
      Complex.add_re, Complex.cos_ofReal_re, sub_self, zero_mul, AlgA.smul_imI, AlgA.add_imI,
      AlgA.one_imI, AlgA.sub_imI, AlgA.elemK_imI]
    ring
  · simp only [sliceKIncl_apply, Complex.mul_im, Complex.exp_ofReal_re, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_im, mul_one,
      Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add, Complex.exp_ofReal_im,
      Complex.add_re, Complex.cos_ofReal_re, sub_self, zero_mul, AlgA.smul_imJ, AlgA.add_imJ,
      AlgA.one_imJ, AlgA.sub_imJ, AlgA.elemK_imJ]
    ring

/-- The left- and right-recursive exponentials `expL` and `expR` agree on the union of the
three complex slices `sliceI ∪ sliceJ ∪ sliceK` (Remark 4.4). -/
theorem expR_eq_expL_of_mem_slices {x : AlgA ℝ}
    (hx : x ∈ sliceI ∨ x ∈ sliceJ ∨ x ∈ sliceK) :
    expR x = expL x := by
  rcases hx with hxI | hxJ | hxK
  · rw [mem_sliceI_iff] at hxI
    have hx_eq : x = sliceIIncl ⟨x.re, x.imI⟩ := by ext <;> simp [sliceIIncl_apply, hxI]
    rw [hx_eq, expR_of_hom sliceIIncl sliceIIncl_one sliceIIncl_mul,
      expL_of_hom sliceIIncl sliceIIncl_one sliceIIncl_mul]
  · rw [mem_sliceJ_iff] at hxJ
    have hx_eq : x = sliceJIncl ⟨x.re, x.imJ⟩ := by ext <;> simp [sliceJIncl_apply, hxJ]
    rw [hx_eq, expR_of_hom sliceJIncl sliceJIncl_one sliceJIncl_mul,
      expL_of_hom sliceJIncl sliceJIncl_one sliceJIncl_mul]
  · rw [mem_sliceK_iff] at hxK
    have hs : Real.sqrt 7 ≠ 0 := sqrt_seven_ne_zero
    have hx_eq : x = sliceKIncl ⟨x.re + x.imI / 2, x.imI * Real.sqrt 7 / 2⟩ := by
      ext
      · simp only [sliceKIncl_apply]; field_simp [hs]; ring
      · simp only [sliceKIncl_apply]; field_simp [hs]
      · simp only [sliceKIncl_apply, ← hxK]; field_simp [hs]
    rw [hx_eq, expR_of_hom sliceKIncl sliceKIncl_one sliceKIncl_mul,
      expL_of_hom sliceKIncl sliceKIncl_one sliceKIncl_mul]

/-- Coordinate `\ell^1` norm `‖(a, b, c)‖₁ = |a| + |b| + |c|` on `AlgA ℝ` (Remark 4.4). -/
def l1Norm (x : AlgA ℝ) : ℝ :=
  |x.re| + |x.imI| + |x.imJ|

theorem l1Norm_def (x : AlgA ℝ) : l1Norm x = |x.re| + |x.imI| + |x.imJ| := by
  unfold l1Norm; rfl

theorem l1Norm_nonneg (x : AlgA ℝ) : 0 ≤ l1Norm x := by
  rw [l1Norm_def]; positivity

/-- Submultiplicativity constant `2` for the coordinate `\ell^1` norm:
`‖u * v‖₁ ≤ 2 ‖u‖₁ ‖v‖₁` (Remark 4.4). -/
theorem l1Norm_mul_le (u v : AlgA ℝ) :
    l1Norm (u * v) ≤ 2 * l1Norm u * l1Norm v := by
  simp only [l1Norm_def, AlgA.mul_re, AlgA.mul_imI, AlgA.mul_imJ]
  have h1 : |u.re * v.re - u.imI * v.imI - u.imJ * v.imJ| ≤
      |u.re| * |v.re| + |u.imI| * |v.imI| + |u.imJ| * |v.imJ| := by
    calc |u.re * v.re - u.imI * v.imI - u.imJ * v.imJ|
        ≤ |u.re * v.re - u.imI * v.imI| + |u.imJ * v.imJ| := abs_sub _ _
      _ ≤ |u.re * v.re| + |u.imI * v.imI| + |u.imJ * v.imJ| := by gcongr; exact abs_sub _ _
      _ = |u.re| * |v.re| + |u.imI| * |v.imI| + |u.imJ| * |v.imJ| := by simp [abs_mul]
  have h2 : |u.re * v.imI + u.imI * v.re + u.imJ * v.imI| ≤
      |u.re| * |v.imI| + |u.imI| * |v.re| + |u.imJ| * |v.imI| := by
    calc |u.re * v.imI + u.imI * v.re + u.imJ * v.imI|
        ≤ |u.re * v.imI + u.imI * v.re| + |u.imJ * v.imI| := abs_add_le _ _
      _ ≤ |u.re * v.imI| + |u.imI * v.re| + |u.imJ * v.imI| := by gcongr; exact abs_add_le _ _
      _ = |u.re| * |v.imI| + |u.imI| * |v.re| + |u.imJ| * |v.imI| := by simp [abs_mul]
  have h3 : |u.re * v.imJ + u.imJ * v.imI + u.imJ * v.re| ≤
      |u.re| * |v.imJ| + |u.imJ| * |v.imI| + |u.imJ| * |v.re| := by
    calc |u.re * v.imJ + u.imJ * v.imI + u.imJ * v.re|
        ≤ |u.re * v.imJ + u.imJ * v.imI| + |u.imJ * v.re| := abs_add_le _ _
      _ ≤ |u.re * v.imJ| + |u.imJ * v.imI| + |u.imJ * v.re| := by gcongr; exact abs_add_le _ _
      _ = |u.re| * |v.imJ| + |u.imJ| * |v.imI| + |u.imJ| * |v.re| := by simp [abs_mul]
  nlinarith [abs_nonneg u.re, abs_nonneg u.imI, abs_nonneg u.imJ,
    abs_nonneg v.re, abs_nonneg v.imI, abs_nonneg v.imJ]

/-- Exponential growth bound `‖P_n(x)‖₁ ≤ 2^(n-1) ‖x‖₁^n` for every parenthesization `t`
of `n = t.size ≥ 1` copies of `x` (Remark 4.4). -/
theorem l1Norm_eval_le (x : AlgA ℝ) (t : AssocTree) :
    l1Norm (t.eval x) ≤ 2 ^ (t.size - 1) * l1Norm x ^ t.size := by
  induction t with
  | leaf => simp
  | node t₁ t₂ ih₁ ih₂ =>
    have h1 := t₁.one_le_size
    have h2 := t₂.one_le_size
    have hhexp : (t₁.size + t₂.size) - 1 = 1 + (t₁.size - 1) + (t₂.size - 1) := by omega
    calc l1Norm ((AssocTree.node t₁ t₂).eval x)
        = l1Norm (t₁.eval x * t₂.eval x) := rfl
      _ ≤ 2 * l1Norm (t₁.eval x) * l1Norm (t₂.eval x) := l1Norm_mul_le _ _
      _ ≤ 2 * (2 ^ (t₁.size - 1) * l1Norm x ^ t₁.size) *
            (2 ^ (t₂.size - 1) * l1Norm x ^ t₂.size) := by
          have hnn1 : 0 ≤ 2 ^ (t₁.size - 1) * l1Norm x ^ t₁.size := by
            have := l1Norm_nonneg x; positivity
          have hnn2 : 0 ≤ l1Norm (t₂.eval x) := l1Norm_nonneg _
          nlinarith
      _ = (2 ^ 1 * 2 ^ (t₁.size - 1) * 2 ^ (t₂.size - 1)) *
            (l1Norm x ^ t₁.size * l1Norm x ^ t₂.size) := by ring
      _ = 2 ^ ((AssocTree.node t₁ t₂).size - 1) *
            l1Norm x ^ (AssocTree.node t₁ t₂).size := by
          rw [AssocTree.size_node, hhexp, pow_add, pow_add, pow_add]

/-- The cubic difference between right- and left-associated powers of `x` is the associator
`(x, x, x)` (Remark 4.4). -/
theorem rightMulLin_cube_sub_leftMulLin_cube (x : AlgA ℝ) :
    (rightMulLin x ^ 3) 1 - (leftMulLin x ^ 3) 1 = associator x x x := by
  have hR : (rightMulLin x ^ 3) 1 = (x * x) * x := by simp [pow_succ, pow_zero]
  have hL : (leftMulLin x ^ 3) 1 = x * (x * x) := by simp [pow_succ, pow_zero]
  rw [hR, hL, associator]

private lemma rightMulLin_smul (τ : ℝ) (x : AlgA ℝ) :
    rightMulLin (τ • x) = τ • rightMulLin x :=
  ContinuousLinearMap.ext fun y ↦ by
    rw [rightMulLin_apply, smul_apply, rightMulLin_apply, mul_smul_comm]

private lemma leftMulLin_smul (τ : ℝ) (x : AlgA ℝ) :
    leftMulLin (τ • x) = τ • leftMulLin x :=
  ContinuousLinearMap.ext fun y ↦ by
    rw [leftMulLin_apply, smul_apply, leftMulLin_apply, smul_mul_assoc]

private lemma summable_op_pow_apply_one (T : AlgA ℝ →L[ℝ] AlgA ℝ) :
    Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * ‖(T ^ n) 1‖) := by
  have hdom : Summable (fun n : ℕ ↦ (‖T‖ ^ n / (n.factorial : ℝ)) * ‖(1 : AlgA ℝ)‖) :=
    (Real.summable_pow_div_factorial ‖T‖).mul_right ‖(1 : AlgA ℝ)‖
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
  cases n with
  | zero => simp
  | succ n =>
    have h1 : ‖(T ^ (n + 1)) 1‖ ≤ ‖T ^ (n + 1)‖ * ‖(1 : AlgA ℝ)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖T ^ (n + 1)‖ ≤ ‖T‖ ^ (n + 1) := norm_pow_le' T (Nat.succ_pos n)
    have hfac : 0 ≤ ((n + 1).factorial : ℝ)⁻¹ := by positivity
    have h1nn : 0 ≤ ‖(1 : AlgA ℝ)‖ := norm_nonneg _
    calc ((n + 1).factorial : ℝ)⁻¹ * ‖(T ^ (n + 1)) 1‖
        ≤ ((n + 1).factorial : ℝ)⁻¹ * (‖T‖ ^ (n + 1) * ‖(1 : AlgA ℝ)‖) := by
          gcongr; exact h1.trans (by gcongr)
      _ = (‖T‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) * ‖(1 : AlgA ℝ)‖ := by ring

/-- Cubic Taylor expansion remainder bound for `expR (τ • x) - expL (τ • x)`:
`‖E_R(τ x) - E_L(τ x) - (τ^3 / 6) (x, x, x)‖ ≤ C |τ|^4` for `|τ| ≤ 1` (Remark 4.4). -/
theorem expR_sub_expL_cubic_bound (x : AlgA ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, |τ| ≤ 1 →
      ‖expR (τ • x) - expL (τ • x) - (τ ^ 3 / 6) • associator x x x‖ ≤ C * |τ| ^ 4 := by
  let R := rightMulLin x
  let L := leftMulLin x
  let ev1 : (AlgA ℝ →L[ℝ] AlgA ℝ) →L[ℝ] AlgA ℝ := ContinuousLinearMap.apply ℝ (AlgA ℝ) 1
  let c : ℕ → ℝ := fun n ↦ (n.factorial : ℝ)⁻¹ * ‖(R ^ n) 1 - (L ^ n) 1‖
  have hsum_c : Summable c := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_op_pow_apply_one R).add (summable_op_pow_apply_one L))
    dsimp [c]
    have htri := norm_sub_le ((R ^ n) 1) ((L ^ n) 1)
    have hfac : 0 ≤ (n.factorial : ℝ)⁻¹ := by positivity
    nlinarith
  have hsum_c4 : Summable (fun k : ℕ ↦ c (k + 4)) := (summable_nat_add_iff 4).mpr hsum_c
  refine ⟨∑' k : ℕ, c (k + 4), tsum_nonneg (fun k ↦ by dsimp [c]; positivity), fun τ hτ ↦ ?_⟩
  have hsum_Rτ : Summable (fun n : ℕ ↦ ev1 ((n.factorial : ℝ)⁻¹ • (τ • R) ^ n)) :=
    ev1.summable (L := SummationFilter.unconditional ℕ) (summable_expSeries_fact (τ • R))
  have hsum_Lτ : Summable (fun n : ℕ ↦ ev1 ((n.factorial : ℝ)⁻¹ • (τ • L) ^ n)) :=
    ev1.summable (L := SummationFilter.unconditional ℕ) (summable_expSeries_fact (τ • L))
  have hsum_diff :
      Summable (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * τ ^ n) • ((R ^ n) 1 - (L ^ n) 1)) := by
    refine (hsum_Rτ.sub hsum_Lτ).congr (fun n ↦ ?_)
    change ((n.factorial : ℝ)⁻¹ • (τ • R) ^ n) 1 - ((n.factorial : ℝ)⁻¹ • (τ • L) ^ n) 1 = _
    simp only [smul_apply, smul_pow, smul_sub, smul_smul, mul_comm]
  have hexp_diff :
      expR (τ • x) - expL (τ • x) =
        ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * τ ^ n) • ((R ^ n) 1 - (L ^ n) 1) := by
    rw [expR_def, expL_def, rightMulLin_smul, leftMulLin_smul,
      NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    change ev1 (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (τ • R) ^ n) -
      ev1 (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (τ • L) ^ n) = _
    rw [ev1.map_tsum (summable_expSeries_fact (τ • R)),
      ev1.map_tsum (summable_expSeries_fact (τ • L)), ← hsum_Rτ.tsum_sub hsum_Lτ]
    congr 1; funext n
    change ((n.factorial : ℝ)⁻¹ • (τ • R) ^ n) 1 - ((n.factorial : ℝ)⁻¹ • (τ • L) ^ n) 1 = _
    simp only [smul_apply, smul_pow, smul_sub, smul_smul, mul_comm]
  rw [hexp_diff, ← hsum_diff.sum_add_tsum_nat_add 4]
  have hsum4 :
      (∑ i ∈ Finset.range 4,
          ((i.factorial : ℝ)⁻¹ * τ ^ i) • ((R ^ i) 1 - (L ^ i) 1)) =
        (τ ^ 3 / 6) • associator x x x := by
    have h0 : (R ^ 0) 1 = (L ^ 0) 1 := rfl
    have h1 : (R ^ 1) 1 = (L ^ 1) 1 := by simp [R, L]
    have h2 : (R ^ 2) 1 = (L ^ 2) 1 := by simp [R, L, pow_two]
    have h3 : (R ^ 3) 1 - (L ^ 3) 1 = associator x x x :=
      rightMulLin_cube_sub_leftMulLin_cube x
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [h0, h1, h2, h3]
    simp only [sub_self, smul_zero, zero_add, add_zero]
    have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    rw [hfac3]; congr 1; ring
  rw [hsum4, add_sub_cancel_left]
  have hterm_le (k : ℕ) :
      ‖(((k + 4).factorial : ℝ)⁻¹ * τ ^ (k + 4)) •
          ((R ^ (k + 4)) 1 - (L ^ (k + 4)) 1)‖ ≤
        c (k + 4) * |τ| ^ 4 := by
    dsimp [c]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast, abs_pow,
      pow_add, ← mul_assoc, mul_comm _ (|τ| ^ k)]
    have hpow_le : |τ| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg τ) hτ
    have hnonneg : 0 ≤ ((k + 4).factorial : ℝ)⁻¹ * ‖(R ^ (k + 4)) 1 - (L ^ (k + 4)) 1‖ := by
      positivity
    have htau4 : 0 ≤ |τ| ^ 4 := by positivity
    calc |τ| ^ k * ((k + 4).factorial : ℝ)⁻¹ * |τ| ^ 4 *
            ‖(R ^ (k + 4)) 1 - (L ^ (k + 4)) 1‖
        = |τ| ^ k * (((k + 4).factorial : ℝ)⁻¹ *
            ‖(R ^ (k + 4)) 1 - (L ^ (k + 4)) 1‖ * |τ| ^ 4) := by ring
      _ ≤ 1 * (((k + 4).factorial : ℝ)⁻¹ *
            ‖(R ^ (k + 4)) 1 - (L ^ (k + 4)) 1‖ * |τ| ^ 4) := by gcongr
      _ = ((k + 4).factorial : ℝ)⁻¹ *
            ‖(R ^ (k + 4)) 1 - (L ^ (k + 4)) 1‖ * |τ| ^ 4 := one_mul _
  have hdom : Summable (fun k : ℕ ↦ c (k + 4) * |τ| ^ 4) := hsum_c4.mul_right (|τ| ^ 4)
  have hsum_norm :
      Summable (fun k : ℕ ↦
        ‖(((k + 4).factorial : ℝ)⁻¹ * τ ^ (k + 4)) •
          ((R ^ (k + 4)) 1 - (L ^ (k + 4)) 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom
  exact ((norm_tsum_le_tsum_norm hsum_norm).trans
    (Summable.tsum_le_tsum hterm_le hsum_norm hdom)).trans
    (le_of_eq tsum_mul_right)

end Exponentials

end Papers.arxiv_2610_12483
