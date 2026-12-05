module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loris Arnold, "Uniform Kreiss boundedness
   does not imply strong Cesàro boundedness", arXiv:2609.29679v1,
   https://arxiv.org/abs/2609.29679v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Finite-dimensional conditional Hilbert-space bases

This module formalizes the finite-dimensional conditional Hilbert-space bases of Lorist, Meyries,
and Veraar on $\mathbb{C}^{2n}$ (`EuclideanSpace ℂ (Fin (2 * n))`) used to construct a uniformly
Kreiss bounded Hilbert-space operator that is not strongly Cesàro bounded, proved completely in
Lean with standard Lean axioms. For $\alpha \in (0, 1)$ and $n \ge 1$, `conditionalBasis α n` is the
image of the standard orthonormal basis under a power-weighted shifted discrete Fourier transform,
satisfying uniform partial-sum projection bounds, general upper and alternating-sign lower
multiplier bounds, and summation by parts.

## Main declarations

- `Papers.«arxiv-2609.29679».partialSumBoundConst`: projection bound $K_\alpha = 5 / (1 - \alpha)$.
- `Papers.«arxiv-2609.29679».basisPartialSumProj`, `basisDiagMultiplier`, `basisAltMultiplier`:
  partial-sum projection, diagonal multiplier, and alternating-sign multiplier for a basis of
  `EuclideanSpace ℂ (Fin N)`.
- `Papers.«arxiv-2609.29679».basisDiagMultiplier_eq_summation_by_parts`: summation by parts
  expressing any diagonal basis multiplier in terms of partial-sum projections.
- `Papers.«arxiv-2609.29679».conditionalBasis`: explicit conditional basis of
  `EuclideanSpace ℂ (Fin (2 * n))` with parameter $\alpha$.
- `Papers.«arxiv-2609.29679».norm_basisPartialSumProj_conditionalBasis_le`: uniform bound
  $\|P_{n,r}\| \le 5 / (1 - \alpha)$.
- `Papers.«arxiv-2609.29679».norm_basisDiagMultiplier_conditionalBasis_le`,
  `norm_basisAltMultiplier_conditionalBasis_ge`, `exists_conditionalBasis_bounds`: general upper
  bound $\|\Delta_{n,\mathbf{a}}\| \le 4 n^\alpha \sup_j |a_j|$, alternating lower bound
  $\|\Delta_{n,\pm}\| \ge \frac{1}{2} n^\alpha$, and existential package of all three bounds.

## Source correspondence

- Partial-sum projection bound: `\label{eq:partial-sums}` (`partialSumBoundConst`,
  `norm_basisPartialSumProj_conditionalBasis_le`).
- General and alternating multiplier bounds: `\label{eq:general-multiplier}`,
  `\label{eq:alternating-multiplier}` (`norm_basisDiagMultiplier_conditionalBasis_le`,
  `norm_basisAltMultiplier_conditionalBasis_ge`).
- Summation by parts: `\label{eq:summation-by-parts}` (`basisDiagMultiplier_eq_summation_by_parts`).
-/

public section

open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2609_29679

/-! ### Partial-sum projections, diagonal multipliers, and summation by parts -/

/-- The uniform partial-sum projection bound constant $K_\alpha = 5 / (1 - \alpha)$. -/
noncomputable def partialSumBoundConst (α : ℝ) : ℝ := 5 / (1 - α)

theorem partialSumBoundConst_def (α : ℝ) : partialSumBoundConst α = 5 / (1 - α) := by rfl

theorem partialSumBoundConst_pos {α : ℝ} (hα1 : α < 1) : 0 < partialSumBoundConst α := by
  rw [partialSumBoundConst_def]; have : 0 < 1 - α := sub_pos.mpr hα1; positivity

/-- Partial-sum projection operator onto the first `r` vectors of a basis `b` of
`EuclideanSpace ℂ (Fin N)`, mapping $\sum_{j < N} c_j b_j$ to $\sum_{j < \min(r, N)} c_j b_j$. -/
noncomputable def basisPartialSumProj {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (r : ℕ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  LinearMap.toContinuousLinearMap <| b.constr ℂ fun j : Fin N ↦ if (j : ℕ) < r then b j else 0

theorem basisPartialSumProj_def {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (r : ℕ) :
    basisPartialSumProj b r =
      LinearMap.toContinuousLinearMap
        (b.constr ℂ fun j : Fin N ↦ if (j : ℕ) < r then b j else 0) := by rfl

@[simp, grind =]
theorem basisPartialSumProj_apply_basis {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (r : ℕ) (j : Fin N) :
    basisPartialSumProj b r (b j) = if (j : ℕ) < r then b j else 0 := by
  rw [basisPartialSumProj_def, LinearMap.coe_toContinuousLinearMap', Module.Basis.constr_basis]

private theorem clm_eq_of_basis_eq {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    {T S : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    (h : ∀ j : Fin N, T (b j) = S (b j)) : T = S := by
  ext1 x; rw [← b.sum_repr x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, h j]

theorem basisPartialSumProj_zero {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    basisPartialSumProj b 0 = 0 := clm_eq_of_basis_eq b fun _ ↦ by simp

@[simp, grind =]
theorem basisPartialSumProj_self {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    basisPartialSumProj b N = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) :=
  clm_eq_of_basis_eq b fun j ↦ by simp [j.isLt]

/-- Diagonal multiplier operator associated to a basis `b` of `EuclideanSpace ℂ (Fin N)` and
weights `a : Fin N → ℂ`, sending each basis vector `b j` to `a j • b j`. -/
noncomputable def basisDiagMultiplier {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (a : Fin N → ℂ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  LinearMap.toContinuousLinearMap <| b.constr ℂ fun j : Fin N ↦ a j • b j

theorem basisDiagMultiplier_def {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (a : Fin N → ℂ) :
    basisDiagMultiplier b a =
      LinearMap.toContinuousLinearMap (b.constr ℂ fun j : Fin N ↦ a j • b j) := by rfl

@[simp, grind =]
theorem basisDiagMultiplier_apply_basis {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (a : Fin N → ℂ) (j : Fin N) :
    basisDiagMultiplier b a (b j) = a j • b j := by
  rw [basisDiagMultiplier_def, LinearMap.coe_toContinuousLinearMap', Module.Basis.constr_basis]

@[simp, grind =]
theorem basisDiagMultiplier_one {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    basisDiagMultiplier b 1 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) :=
  clm_eq_of_basis_eq b fun _ ↦ by simp

theorem basisDiagMultiplier_add {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (a c : Fin N → ℂ) :
    basisDiagMultiplier b (a + c) = basisDiagMultiplier b a + basisDiagMultiplier b c :=
  clm_eq_of_basis_eq b fun _ ↦ by simp [add_smul]

theorem basisDiagMultiplier_sub {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (a c : Fin N → ℂ) :
    basisDiagMultiplier b (a - c) = basisDiagMultiplier b a - basisDiagMultiplier b c :=
  clm_eq_of_basis_eq b fun _ ↦ by simp [sub_smul]

theorem basisDiagMultiplier_smul {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (z : ℂ) (a : Fin N → ℂ) :
    basisDiagMultiplier b (z • a) = z • basisDiagMultiplier b a :=
  clm_eq_of_basis_eq b fun _ ↦ by simp [mul_smul]

theorem basisDiagMultiplier_comp {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (a c : Fin N → ℂ) :
    basisDiagMultiplier b a ∘L basisDiagMultiplier b c = basisDiagMultiplier b (a * c) :=
  clm_eq_of_basis_eq b fun _ ↦ by
    simp only [ContinuousLinearMap.comp_apply, basisDiagMultiplier_apply_basis, Pi.mul_apply,
      map_smul, smul_smul, mul_comm]

theorem basisDiagMultiplier_pow {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (a : Fin N → ℂ) (k : ℕ) :
    basisDiagMultiplier b a ^ k = basisDiagMultiplier b (a ^ k) := by
  induction k with
  | zero =>
    change (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) = _
    rw [pow_zero, basisDiagMultiplier_one]; rfl
  | succ k ih => rw [pow_succ, pow_succ, ih]; exact basisDiagMultiplier_comp b (a ^ k) a

/-- Alternating-sign multiplier operator sending the `(j + 1)`-st basis vector `b j` (`0`-indexed)
to `(-1) ^ (j + 1) • b j`. -/
noncomputable def basisAltMultiplier {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  basisDiagMultiplier b fun j : Fin N ↦ (-1 : ℂ) ^ ((j : ℕ) + 1)

theorem basisAltMultiplier_def {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    basisAltMultiplier b =
      basisDiagMultiplier b fun j : Fin N ↦ (-1 : ℂ) ^ ((j : ℕ) + 1) := by rfl

@[simp, grind =]
theorem basisAltMultiplier_apply_basis {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (j : Fin N) :
    basisAltMultiplier b (b j) = ((-1 : ℂ) ^ ((j : ℕ) + 1)) • b j := by
  simp [basisAltMultiplier_def]

/-- Summation by parts expressing any diagonal basis multiplier on `EuclideanSpace ℂ (Fin N)`
(`1 ≤ N`) as a linear combination of the identity and the partial-sum projections. -/
theorem basisDiagMultiplier_eq_summation_by_parts {N : ℕ} (hN : 1 ≤ N)
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (a : Fin N → ℂ) :
    basisDiagMultiplier b a =
      a ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) +
      ∑ j : Fin (N - 1),
        (a ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩ -
          a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) •
          basisPartialSumProj b (j.1 + 1) := by
  refine clm_eq_of_basis_eq b fun k ↦ ?_
  simp only [basisDiagMultiplier_apply_basis, add_apply, smul_apply, ContinuousLinearMap.coe_id',
    id_eq, FunLike.coe_sum, Finset.sum_apply, basisPartialSumProj_apply_basis]
  let f : ℕ → ℂ := fun m ↦ if h : m < N then a ⟨m, h⟩ else 0
  have hf : ∀ (m : ℕ) (hm : m < N), a ⟨m, hm⟩ = f m := fun m hm ↦ by dsimp [f]; simp [hm]
  let g : ℕ → ℂ := fun j ↦ if (k : ℕ) ≤ j then f j else f k
  have hsum : ∑ j : Fin (N - 1),
      (a ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le N 1)⟩ - a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) •
        (if (k : ℕ) < j.1 + 1 then b k else 0) =
      (∑ j ∈ Finset.range (N - 1), (g j - g (j + 1))) • b k := by
    let term : ℕ → EuclideanSpace ℂ (Fin N) := fun j ↦ (g j - g (j + 1)) • b k
    rw [Finset.sum_smul, ← Fin.sum_univ_eq_sum_range term (N - 1)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [term, g]
    rw [hf j.1 (lt_of_lt_of_le j.2 (Nat.sub_le N 1)), hf (j.1 + 1) (Nat.add_lt_of_lt_sub j.2)]
    by_cases hkj : (k : ℕ) ≤ j.1
    · simp [hkj, Nat.le_succ_of_le hkj, Nat.lt_succ_of_le hkj]
    · have hlt : ¬ (k : ℕ) < j.1 + 1 := fun h ↦ hkj (Nat.le_of_lt_succ h)
      by_cases hkj1 : (k : ℕ) ≤ j.1 + 1
      · simp [Nat.le_antisymm hkj1 (Nat.gt_of_not_le hkj)]
      · simp [hkj, hkj1, hlt]
  have htele : ∑ j ∈ Finset.range (N - 1), (g j - g (j + 1)) = g 0 - g (N - 1) :=
    Finset.sum_range_sub' g (N - 1)
  have hg0 : g 0 = f k := by
    dsimp [g]; split_ifs with h0; · rw [Nat.le_zero.mp h0]
    · rfl
  have hgN : g (N - 1) = f (N - 1) := by dsimp [g]; simp [Nat.le_sub_one_of_lt k.2]
  rw [hsum, htele, hg0, hgN, hf (N - 1) (Nat.sub_lt hN zero_lt_one), ← hf k k.2, ← add_smul]
  congr 1; ring

/-! ### Shifted discrete Fourier transform and power-weighted conditional basis -/

/-- Half-integer grid angles $x_k = (2k + 1)\pi / (2n)$ on `Fin (2 * n)`. -/
private noncomputable def halfAngle {n : ℕ} (k : Fin (2 * n)) : ℝ :=
  (2 * (k : ℝ) + 1) * Real.pi / (2 * n)

private lemma cexp_mul_I_ne_one_of_abs_lt_two_pi {θ : ℝ} (h0 : θ ≠ 0)
    (hlt : |θ| < 2 * Real.pi) : Complex.exp ((θ : ℂ) * Complex.I) ≠ 1 := fun heq ↦ by
  have hre : Real.cos θ = 1 := by simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re heq
  have hb := abs_lt.mp hlt
  exact h0 ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith : -(2 * Real.pi) < θ) hb.2).mp hre)

private lemma sum_cexp_halfAngle_diff {n : ℕ} (hn : 1 ≤ n) (j l : Fin (2 * n)) :
    ∑ k : Fin (2 * n),
      Complex.exp (((((l : ℕ) : ℝ) - (j : ℕ)) * halfAngle k : ℝ) * Complex.I) =
    if j = l then (2 * n : ℂ) else 0 := by
  split_ifs with hjl
  · subst hjl; simp
  · have hn_pos : (0 : ℝ) < n := by positivity
    let m : ℝ := ((l : ℕ) : ℝ) - (j : ℕ)
    have hm_ne : m ≠ 0 := fun hsub ↦
      hjl (Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp hsub)).symm)
    have hm_abs : |m| < 2 * n := by
      dsimp [m]; rw [abs_lt]
      have hj : ((j : ℕ) : ℝ) < 2 * (n : ℝ) := by exact_mod_cast j.isLt
      have hl : ((l : ℕ) : ℝ) < 2 * (n : ℝ) := by exact_mod_cast l.isLt
      have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      have hl0 : (0 : ℝ) ≤ (l : ℕ) := Nat.cast_nonneg _
      constructor <;> linarith
    let θ₀ : ℝ := m * Real.pi / (2 * n)
    let r : ℂ := Complex.exp (((2 * θ₀ : ℝ) : ℂ) * Complex.I)
    have hr_ne : r ≠ 1 := by
      apply cexp_mul_I_ne_one_of_abs_lt_two_pi
      · rw [show 2 * θ₀ = m * Real.pi / n by dsimp [θ₀]; ring]
        exact div_ne_zero (mul_ne_zero hm_ne Real.pi_ne_zero) hn_pos.ne'
      · rw [show 2 * θ₀ = m * (Real.pi / n) by dsimp [θ₀]; ring,
          abs_mul, abs_of_pos (div_pos Real.pi_pos hn_pos)]
        exact (mul_lt_mul_of_pos_right hm_abs (div_pos Real.pi_pos hn_pos)).trans_eq
          (by field_simp)
    have hfin : ∑ k : Fin (2 * n), Complex.exp (((m * halfAngle k : ℝ) : ℂ) * Complex.I) =
        ∑ k ∈ Finset.range (2 * n), Complex.exp (((θ₀ : ℝ) : ℂ) * Complex.I) * r ^ k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [r, θ₀, halfAngle]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1
      push_cast; ring
    rw [hfin, ← Finset.mul_sum, geom_sum_eq hr_ne]
    have hr_pow : r ^ (2 * n) = 1 := by
      dsimp [r, θ₀]; rw [← Complex.exp_nat_mul]
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      have hexp : ((2 * n : ℕ) : ℂ) * (((2 * (m * Real.pi / (2 * n)) : ℝ) : ℂ) * Complex.I) =
          (((l : ℕ) : ℤ) - (j : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
        dsimp [m]; push_cast; field_simp [hn0]
      rw [hexp]; exact Complex.exp_int_mul_two_pi_mul_I (((l : ℕ) : ℤ) - (j : ℕ))
    simp [hr_pow]

/-- Forward linear map of the unitary shifted discrete Fourier transform on
`EuclideanSpace ℂ (Fin (2 * n))`. -/
private noncomputable def shiftedDFTLinear (n : ℕ) :
    EuclideanSpace ℂ (Fin (2 * n)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (2 * n)) where
  toFun c := WithLp.toLp 2 fun k : Fin (2 * n) ↦
    ((Real.sqrt (2 * n : ℝ) : ℂ)⁻¹) * ∑ j : Fin (2 * n),
      Complex.exp (((((j : ℕ) + 1 : ℝ) * halfAngle k : ℝ) : ℂ) * Complex.I) * c j
  map_add' c d := by ext1 k; simp [mul_add, Finset.sum_add_distrib]
  map_smul' z c := by
    ext1 k; simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Adjoint/inverse linear map of the unitary shifted discrete Fourier transform on
`EuclideanSpace ℂ (Fin (2 * n))`. -/
private noncomputable def shiftedDFTInvLinear (n : ℕ) :
    EuclideanSpace ℂ (Fin (2 * n)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (2 * n)) where
  toFun y := WithLp.toLp 2 fun j : Fin (2 * n) ↦
    ((Real.sqrt (2 * n : ℝ) : ℂ)⁻¹) * ∑ k : Fin (2 * n),
      Complex.exp (((-((j : ℕ) + 1 : ℝ) * halfAngle k : ℝ) : ℂ) * Complex.I) * y k
  map_add' c d := by ext1 j; simp [mul_add, Finset.sum_add_distrib]
  map_smul' z c := by
    ext1 j; simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma shiftedDFTInv_comp_shiftedDFT {n : ℕ} (hn : 1 ≤ n) :
    (shiftedDFTInvLinear n).comp (shiftedDFTLinear n) = LinearMap.id := by
  have hn_pos : (0 : ℝ) < 2 * n := by positivity
  have h2n_ne : (2 * n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hinv_sq : ((Real.sqrt (2 * n : ℝ) : ℂ)⁻¹) * ((Real.sqrt (2 * n : ℝ) : ℂ)⁻¹) =
      (2 * n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hn_pos.le]; push_cast; rfl
  ext1 c; ext1 j
  simp only [LinearMap.comp_apply, LinearMap.id_coe, id_eq, shiftedDFTInvLinear, shiftedDFTLinear,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hcalc : (Real.sqrt (2 * n : ℝ) : ℂ)⁻¹ * ∑ k : Fin (2 * n),
      Complex.exp (((-((j : ℕ) + 1 : ℝ) * halfAngle k : ℝ) : ℂ) * Complex.I) *
        ((Real.sqrt (2 * n : ℝ) : ℂ)⁻¹ * ∑ l : Fin (2 * n),
          Complex.exp (((((l : ℕ) + 1 : ℝ) * halfAngle k : ℝ) : ℂ) * Complex.I) * c l) =
      (2 * n : ℂ)⁻¹ * ∑ l : Fin (2 * n), c l * ∑ k : Fin (2 * n),
        Complex.exp (((((l : ℕ) : ℝ) - (j : ℕ)) * halfAngle k : ℝ) * Complex.I) := by
    rw [Finset.mul_sum]
    trans ∑ k : Fin (2 * n), ∑ l : Fin (2 * n), (2 * n : ℂ)⁻¹ *
      (c l * Complex.exp (((((l : ℕ) : ℝ) - (j : ℕ)) * halfAngle k : ℝ) * Complex.I))
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (Real.sqrt (2 * n : ℝ) : ℂ)⁻¹ *
          (Complex.exp (((-((j : ℕ) + 1 : ℝ) * halfAngle k : ℝ) : ℂ) * Complex.I) *
            ((Real.sqrt (2 * n : ℝ) : ℂ)⁻¹ * ∑ l : Fin (2 * n),
              Complex.exp (((((l : ℕ) + 1 : ℝ) * halfAngle k : ℝ) : ℂ) * Complex.I) * c l)) =
          (((Real.sqrt (2 * n : ℝ) : ℂ)⁻¹) * ((Real.sqrt (2 * n : ℝ) : ℂ)⁻¹)) *
            (Complex.exp (((-((j : ℕ) + 1 : ℝ) * halfAngle k : ℝ) : ℂ) * Complex.I) *
              ∑ l : Fin (2 * n),
                Complex.exp (((((l : ℕ) + 1 : ℝ) * halfAngle k : ℝ) : ℂ) * Complex.I) * c l) by
          ring, hinv_sq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hexp : Complex.exp (((-((j : ℕ) + 1 : ℝ) * halfAngle k : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((((l : ℕ) + 1 : ℝ) * halfAngle k : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((((l : ℕ) : ℝ) - (j : ℕ)) * halfAngle k : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← mul_assoc (Complex.exp _), hexp, mul_comm (Complex.exp _)]
    · rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hcalc]; simp_rw [sum_cexp_halfAngle_diff hn j]
  rw [show (∑ l : Fin (2 * n), c l * if j = l then (2 * n : ℂ) else 0) = (2 * n : ℂ) * c j by
    simp [mul_comm], inv_mul_cancel_left₀ h2n_ne]

private lemma shiftedDFT_norm_map {n : ℕ} (hn : 1 ≤ n) (c : EuclideanSpace ℂ (Fin (2 * n))) :
    ‖shiftedDFTLinear n c‖ = ‖c‖ := by
  suffices hsq : ‖shiftedDFTLinear n c‖ ^ 2 = ‖c‖ ^ 2 from
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hadj : ∀ y : EuclideanSpace ℂ (Fin (2 * n)),
      inner ℂ (shiftedDFTLinear n c) y = inner ℂ c (shiftedDFTInvLinear n y) := fun y ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, shiftedDFTLinear, shiftedDFTInvLinear,
      LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
    have hconj : ∀ θ : ℝ, starRingEnd ℂ (Complex.exp (((θ : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := fun θ ↦ by
      rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
    trans ∑ k : Fin (2 * n), ∑ j : Fin (2 * n), y k * ((Real.sqrt (2 * n : ℝ) : ℂ)⁻¹ *
      (Complex.exp (((-((j : ℕ) + 1 : ℝ) * halfAngle k : ℝ) : ℂ) * Complex.I) *
        starRingEnd ℂ (c j)))
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hconj, show -(((j : ℕ) + 1 : ℝ) * halfAngle k) = -((j : ℕ) + 1 : ℝ) * halfAngle k by
        ring]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have dinner : ∀ x : EuclideanSpace ℂ (Fin (2 * n)), ((‖x‖ ^ 2 : ℝ) : ℂ) = inner ℂ x x :=
    fun x ↦ by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  apply Complex.ofReal_injective; rw [dinner, dinner, hadj (shiftedDFTLinear n c)]
  simpa using congrArg (inner ℂ c) (LinearMap.congr_fun (shiftedDFTInv_comp_shiftedDFT hn) c)

private lemma shiftedDFT_comp_shiftedDFTInv {n : ℕ} (hn : 1 ≤ n) :
    (shiftedDFTLinear n).comp (shiftedDFTInvLinear n) = LinearMap.id := by
  have hleft := shiftedDFTInv_comp_shiftedDFT hn
  have hinj : Function.Injective (shiftedDFTInvLinear n) :=
    LinearMap.injective_iff_surjective.mpr
      (Function.LeftInverse.surjective (LinearMap.congr_fun hleft))
  ext1 y; apply hinj; simpa using LinearMap.congr_fun hleft (shiftedDFTInvLinear n y)

/-- The unitary shifted discrete Fourier transform on `EuclideanSpace ℂ (Fin (2 * n))` (`1 ≤ n`). -/
private noncomputable def shiftedDFT {n : ℕ} (hn : 1 ≤ n) :
    EuclideanSpace ℂ (Fin (2 * n)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 * n)) :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap := shiftedDFTLinear n, norm_map' := shiftedDFT_norm_map hn }
    (shiftedDFTInvLinear n) (shiftedDFT_comp_shiftedDFTInv hn) (shiftedDFTInv_comp_shiftedDFT hn)

/-! ### Odd integer distances and power weights on `Fin (2 * n)` -/

private noncomputable def distZero {n : ℕ} (k : Fin (2 * n)) : ℝ :=
  min (2 * (k : ℝ) + 1) (4 * (n : ℝ) - (2 * (k : ℝ) + 1))
private noncomputable def distPi {n : ℕ} (k : Fin (2 * n)) : ℝ := |2 * (n : ℝ) - (2 * (k : ℝ) + 1)|

private lemma one_le_distZero {n : ℕ} (k : Fin (2 * n)) : 1 ≤ distZero k := by
  dsimp [distZero]; have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have hk1 : ((k : ℕ) : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
  exact le_min (by linarith) (by linarith)
private lemma distZero_pos {n : ℕ} (k : Fin (2 * n)) : 0 < distZero k :=
  lt_of_lt_of_le zero_lt_one (one_le_distZero k)
private lemma distZero_le {n : ℕ} (k : Fin (2 * n)) : distZero k ≤ 2 * (n : ℝ) - 1 := by
  dsimp [distZero]; rcases lt_or_ge (k : ℕ) n with hkn | hkn
  · have : ((k : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkn
    exact (min_le_left _ _).trans (by linarith)
  · have : (n : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hkn
    exact (min_le_right _ _).trans (by linarith)
private lemma one_le_distPi {n : ℕ} (k : Fin (2 * n)) : 1 ≤ distPi k := by
  dsimp [distPi]; rcases lt_or_ge (k : ℕ) n with hkn | hkn
  · have : ((k : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkn
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (n : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hkn
    rw [abs_of_nonpos (by linarith)]; linarith
private lemma distPi_pos {n : ℕ} (k : Fin (2 * n)) : 0 < distPi k :=
  lt_of_lt_of_le zero_lt_one (one_le_distPi k)
private lemma distPi_le {n : ℕ} (k : Fin (2 * n)) : distPi k ≤ 2 * (n : ℝ) - 1 := by
  dsimp [distPi]; rw [abs_le]; have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have hk1 : ((k : ℕ) : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
  constructor <;> linarith
private lemma distZero_add_distPi {n : ℕ} (k : Fin (2 * n)) :
    distZero k + distPi k = 2 * (n : ℝ) := by
  dsimp [distZero, distPi]; rcases lt_or_ge (k : ℕ) n with hkn | hkn
  · have : ((k : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkn
    rw [min_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring
  · have : (n : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hkn
    rw [min_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring

/-- Power weights $w_k = (b_k / a_k)^{\alpha / 2}$ on `Fin (2 * n)`. -/
private noncomputable def condWeight (α : ℝ) {n : ℕ} (k : Fin (2 * n)) : ℝ :=
  (distPi k / distZero k) ^ (α / 2)
private lemma condWeight_pos (α : ℝ) {n : ℕ} (k : Fin (2 * n)) : 0 < condWeight α k :=
  Real.rpow_pos_of_pos (div_pos (distPi_pos k) (distZero_pos k)) _
private lemma condWeight_le {α : ℝ} (hα0 : 0 ≤ α) {n : ℕ} (k : Fin (2 * n)) :
    condWeight α k ≤ (2 * (n : ℝ) - 1) ^ (α / 2) :=
  Real.rpow_le_rpow (div_nonneg (distPi_pos k).le (distZero_pos k).le)
    ((div_le_div_of_nonneg_left (distPi_pos k).le zero_lt_one (one_le_distZero k)).trans
      ((div_one _).le.trans (distPi_le k))) (by linarith)
private lemma condWeight_inv_eq (α : ℝ) {n : ℕ} (k : Fin (2 * n)) :
    (condWeight α k)⁻¹ = (distZero k / distPi k) ^ (α / 2) := by
  dsimp [condWeight]
  rw [← Real.inv_rpow (div_nonneg (distPi_pos k).le (distZero_pos k).le), inv_div]
private lemma condWeight_inv_le {α : ℝ} (hα0 : 0 ≤ α) {n : ℕ} (k : Fin (2 * n)) :
    (condWeight α k)⁻¹ ≤ (2 * (n : ℝ) - 1) ^ (α / 2) := by
  rw [condWeight_inv_eq]
  exact Real.rpow_le_rpow (div_nonneg (distZero_pos k).le (distPi_pos k).le)
    ((div_le_div_of_nonneg_left (distZero_pos k).le zero_lt_one (one_le_distPi k)).trans
      ((div_one _).le.trans (distZero_le k))) (by linarith)

/-- Diagonal continuous linear map on `EuclideanSpace ℂ ι` scaling coordinate `i` by `d i`. -/
private noncomputable def diagCLM {ι : Type*} [Fintype ι] (d : ι → ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ d i * x i
      map_add' := fun x y ↦ by ext1 i; simp [mul_add]
      map_smul' := fun c x ↦ by
        ext1 i; simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]; ring }
@[simp]
private lemma diagCLM_apply {ι : Type*} [Fintype ι] (d : ι → ℂ) (x : EuclideanSpace ℂ ι) (i : ι) :
    diagCLM d x i = d i * x i := rfl
private lemma norm_diagCLM_le {ι : Type*} [Fintype ι] (d : ι → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ i : ι, ‖d i‖ ≤ M) : ‖diagCLM d‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
  have hsq : ‖diagCLM d x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by rw [diagCLM_apply, norm_mul, mul_pow]; gcongr; exact hd i
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp hsq

private lemma shiftedDFT_diagCLM_apply {n : ℕ} (hn : 1 ≤ n) (d : Fin (2 * n) → ℂ)
    (z : EuclideanSpace ℂ (Fin (2 * n))) (k : Fin (2 * n)) :
    shiftedDFT hn (diagCLM d ((shiftedDFT hn).symm z)) k =
      ∑ l : Fin (2 * n), ((2 * n : ℂ)⁻¹ * ∑ j : Fin (2 * n), d j *
        Complex.exp (((((j : ℕ) + 1 : ℝ) * (halfAngle k - halfAngle l) : ℝ) : ℂ) *
          Complex.I)) * z l := by
  have hinv_sq : (Real.sqrt (2 * n : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 * n : ℝ) : ℂ)⁻¹ =
      (2 * n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  change (shiftedDFTLinear n (diagCLM d (shiftedDFTInvLinear n z))) k = _
  simp only [shiftedDFTLinear, shiftedDFTInvLinear, diagCLM_apply, LinearMap.coe_mk, AddHom.coe_mk]
  trans ∑ j : Fin (2 * n), ∑ l : Fin (2 * n), (2 * n : ℂ)⁻¹ *
      ((d j * Complex.exp
        (((((j : ℕ) + 1 : ℝ) * (halfAngle k - halfAngle l) : ℝ) : ℂ) * Complex.I)) * z l)
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (Real.sqrt (2 * n : ℝ) : ℂ)⁻¹ *
        (Complex.exp (((((j : ℕ) + 1 : ℝ) * halfAngle k : ℝ) : ℂ) * Complex.I) *
          (d j * ((Real.sqrt (2 * n : ℝ) : ℂ)⁻¹ * ∑ l : Fin (2 * n),
            Complex.exp (((-((j : ℕ) + 1 : ℝ) * halfAngle l : ℝ) : ℂ) * Complex.I) * z l))) =
        ((Real.sqrt (2 * n : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 * n : ℝ) : ℂ)⁻¹) *
          (d j * (Complex.exp (((((j : ℕ) + 1 : ℝ) * halfAngle k : ℝ) : ℂ) * Complex.I) *
            ∑ l : Fin (2 * n),
              Complex.exp (((-((j : ℕ) + 1 : ℝ) * halfAngle l : ℝ) : ℂ) * Complex.I) *
                z l)) by ring, hinv_sq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hexp : Complex.exp (((((j : ℕ) + 1 : ℝ) * halfAngle k : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-((j : ℕ) + 1 : ℝ) * halfAngle l : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((((j : ℕ) + 1 : ℝ) * (halfAngle k - halfAngle l) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← mul_assoc (Complex.exp _), hexp, ← mul_assoc (d j)]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]

/-- Invertible linear equivalence implementing `W ∘ F` for `1 ≤ n`. -/
private noncomputable def weightedDFTEquiv (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    EuclideanSpace ℂ (Fin (2 * n)) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (2 * n)) where
  toFun x := (diagCLM fun k : Fin (2 * n) ↦ (condWeight α k : ℂ)) (shiftedDFT hn x)
  map_add' x y := by simp
  map_smul' c x := by simp
  invFun y := (shiftedDFT hn).symm ((diagCLM fun k : Fin (2 * n) ↦ ((condWeight α k)⁻¹ : ℂ)) y)
  left_inv x := by
    dsimp
    have hdiag : (diagCLM fun k : Fin (2 * n) ↦ ((condWeight α k)⁻¹ : ℂ))
        ((diagCLM fun k : Fin (2 * n) ↦ (condWeight α k : ℂ)) (shiftedDFT hn x)) =
        shiftedDFT hn x := by
      ext1 k; simp only [diagCLM_apply]
      have hne : (condWeight α k : ℂ) ≠ 0 := by exact_mod_cast (condWeight_pos α k).ne'
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [hdiag, LinearIsometryEquiv.symm_apply_apply]
  right_inv y := by
    dsimp; rw [LinearIsometryEquiv.apply_symm_apply]; ext1 k; simp only [diagCLM_apply]
    have hne : (condWeight α k : ℂ) ≠ 0 := by exact_mod_cast (condWeight_pos α k).ne'
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Explicit finite-dimensional conditional Hilbert-space basis of `EuclideanSpace ℂ (Fin (2 * n))`
with exponent parameter `α`, given for `0 < α < 1` and `1 ≤ n` by the image of the standard
orthonormal basis under the power-weighted shifted discrete Fourier transform (and defaulting to
the standard orthonormal basis outside that parameter range). -/
noncomputable def conditionalBasis (α : ℝ) (n : ℕ) :
    Module.Basis (Fin (2 * n)) ℂ (EuclideanSpace ℂ (Fin (2 * n))) :=
  if h : (0 < α ∧ α < 1) ∧ 1 ≤ n then
    (EuclideanSpace.basisFun (Fin (2 * n)) ℂ).toBasis.map (weightedDFTEquiv α h.2)
  else
    (EuclideanSpace.basisFun (Fin (2 * n)) ℂ).toBasis

private lemma conditionalBasis_eq_map {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    conditionalBasis α n =
      (EuclideanSpace.basisFun (Fin (2 * n)) ℂ).toBasis.map (weightedDFTEquiv α hn) := by
  dsimp [conditionalBasis]; have h : (0 < α ∧ α < 1) ∧ 1 ≤ n := ⟨⟨hα0, hα1⟩, hn⟩; simp [h]

private lemma basisDiagMultiplier_weightedDFT {α : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (2 * n) → ℂ) :
    basisDiagMultiplier
        ((EuclideanSpace.basisFun (Fin (2 * n)) ℂ).toBasis.map (weightedDFTEquiv α hn)) a =
      (diagCLM fun k ↦ (condWeight α k : ℂ)) ∘L
        ((shiftedDFT hn).toLinearIsometry.toContinuousLinearMap ∘L
          (diagCLM a ∘L
            ((shiftedDFT hn).symm.toLinearIsometry.toContinuousLinearMap ∘L
              diagCLM fun k ↦ ((condWeight α k)⁻¹ : ℂ)))) := by
  let b₀ := (EuclideanSpace.basisFun (Fin (2 * n)) ℂ).toBasis
  refine clm_eq_of_basis_eq (b₀.map (weightedDFTEquiv α hn)) fun j ↦ ?_
  rw [basisDiagMultiplier_apply_basis]
  simp only [Module.Basis.map_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  have hWinv_W : ∀ y : EuclideanSpace ℂ (Fin (2 * n)),
      (diagCLM fun k ↦ ((condWeight α k)⁻¹ : ℂ))
        ((diagCLM fun k ↦ (condWeight α k : ℂ)) y) = y := fun y ↦ by
    ext1 k; simp only [diagCLM_apply]
    have hne : (condWeight α k : ℂ) ≠ 0 := by exact_mod_cast (condWeight_pos α k).ne'
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hda : diagCLM a (b₀ j) = a j • b₀ j := by
    ext1 k
    simp only [b₀, diagCLM_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    split_ifs with hkj
    · subst hkj; ring
    · ring
  have he_apply : weightedDFTEquiv α hn (b₀ j) =
      (diagCLM fun k ↦ (condWeight α k : ℂ)) (shiftedDFT hn (b₀ j)) := rfl
  rw [he_apply, hWinv_W, LinearIsometryEquiv.symm_apply_apply, hda, map_smul, map_smul]

private lemma basisPartialSumProj_weightedDFT {α : ℝ} {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    basisPartialSumProj
        ((EuclideanSpace.basisFun (Fin (2 * n)) ℂ).toBasis.map (weightedDFTEquiv α hn)) r =
      (diagCLM fun k ↦ (condWeight α k : ℂ)) ∘L
        ((shiftedDFT hn).toLinearIsometry.toContinuousLinearMap ∘L
          (diagCLM (fun j : Fin (2 * n) ↦ if (j : ℕ) < r then (1 : ℂ) else 0) ∘L
            ((shiftedDFT hn).symm.toLinearIsometry.toContinuousLinearMap ∘L
              diagCLM fun k ↦ ((condWeight α k)⁻¹ : ℂ)))) := by
  rw [← basisDiagMultiplier_weightedDFT hn]
  refine clm_eq_of_basis_eq
    ((EuclideanSpace.basisFun (Fin (2 * n)) ℂ).toBasis.map (weightedDFTEquiv α hn)) fun j ↦ ?_
  rw [basisPartialSumProj_apply_basis, basisDiagMultiplier_apply_basis]; split_ifs <;> simp

/-! ### General and alternating multiplier norm bounds -/

/-- General diagonal multiplier upper bound on `conditionalBasis α n`:
$\|\Delta_{n,\mathbf{a}}\| \le 4 n^\alpha \sup_j \|a_j\|$ for $0 < \alpha < 1$ and $1 \le n$. -/
theorem norm_basisDiagMultiplier_conditionalBasis_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) (a : Fin (2 * n) → ℂ) :
    ‖basisDiagMultiplier (conditionalBasis α n) a‖ ≤
      4 * (n : ℝ) ^ α * ⨆ j : Fin (2 * n), ‖a j‖ := by
  have hN_ne : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  have hsup_nn : 0 ≤ ⨆ j : Fin (2 * n), ‖a j‖ := Real.iSup_nonneg fun j ↦ norm_nonneg (a j)
  rw [conditionalBasis_eq_map hα0 hα1 hn, basisDiagMultiplier_weightedDFT hn]
  let W := diagCLM fun k : Fin (2 * n) ↦ (condWeight α k : ℂ)
  let Winv := diagCLM fun k : Fin (2 * n) ↦ ((condWeight α k)⁻¹ : ℂ)
  let F := (shiftedDFT hn).toLinearIsometry.toContinuousLinearMap
  let Finv := (shiftedDFT hn).symm.toLinearIsometry.toContinuousLinearMap
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hW_norm : ‖W‖ ≤ (2 * (n : ℝ) - 1) ^ (α / 2) :=
    norm_diagCLM_le _ (Real.rpow_nonneg h2n1_pos.le _) fun k ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (condWeight_pos α k).le]
      exact condWeight_le hα0.le k
  have hWinv_norm : ‖Winv‖ ≤ (2 * (n : ℝ) - 1) ^ (α / 2) :=
    norm_diagCLM_le _ (Real.rpow_nonneg h2n1_pos.le _) fun k ↦ by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (condWeight_pos α k).le]
      exact condWeight_inv_le hα0.le k
  have hDa_norm : ‖diagCLM a‖ ≤ ⨆ j : Fin (2 * n), ‖a j‖ :=
    norm_diagCLM_le a hsup_nn fun j ↦
      le_ciSup (f := fun i : Fin (2 * n) ↦ ‖a i‖) (Finite.bddAbove_range _) j
  have hF_norm : ‖F ∘L (diagCLM a ∘L (Finv ∘L Winv))‖ ≤
      (⨆ j : Fin (2 * n), ‖a j‖) * (2 * (n : ℝ) - 1) ^ (α / 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hsup_nn (Real.rpow_nonneg h2n1_pos.le _)) fun x ↦ ?_
    simp only [F, Finv, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]
    calc ‖diagCLM a ((shiftedDFT hn).symm (Winv x))‖
        ≤ ‖diagCLM a‖ * ‖Winv x‖ :=
          (ContinuousLinearMap.le_opNorm (diagCLM a) _).trans_eq
            (by rw [LinearIsometryEquiv.norm_map])
      _ ≤ (⨆ j, ‖a j‖) * ((2 * (n : ℝ) - 1) ^ (α / 2) * ‖x‖) := by
          gcongr; exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      _ = ((⨆ j, ‖a j‖) * (2 * (n : ℝ) - 1) ^ (α / 2)) * ‖x‖ := by ring
  calc ‖W ∘L (F ∘L (diagCLM a ∘L (Finv ∘L Winv)))‖
      ≤ ‖W‖ * ‖F ∘L (diagCLM a ∘L (Finv ∘L Winv))‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (2 * (n : ℝ) - 1) ^ (α / 2) * ((⨆ j, ‖a j‖) * (2 * (n : ℝ) - 1) ^ (α / 2)) := by gcongr
    _ = (2 * (n : ℝ) - 1) ^ α * (⨆ j, ‖a j‖) := by
        rw [show (2 * (n : ℝ) - 1) ^ (α / 2) * ((⨆ j, ‖a j‖) * (2 * (n : ℝ) - 1) ^ (α / 2)) =
          ((2 * (n : ℝ) - 1) ^ (α / 2) * (2 * (n : ℝ) - 1) ^ (α / 2)) * (⨆ j, ‖a j‖) by ring,
          ← Real.rpow_add h2n1_pos, add_halves]
    _ ≤ 4 * (n : ℝ) ^ α * (⨆ j, ‖a j‖) := by
        gcongr
        calc (2 * (n : ℝ) - 1) ^ α ≤ (2 * (n : ℝ)) ^ α :=
              Real.rpow_le_rpow h2n1_pos.le (by linarith) hα0.le
          _ = (2 : ℝ) ^ α * (n : ℝ) ^ α := Real.mul_rpow zero_le_two (Nat.cast_nonneg _)
          _ ≤ 4 * (n : ℝ) ^ α := by
              gcongr
              exact (Real.rpow_le_rpow_of_exponent_le one_le_two hα1.le).trans (by norm_num)

/-- Alternating-sign multiplier lower bound on `conditionalBasis α n`:
$\|\Delta_{n,\pm}\| \ge \frac{1}{2} n^\alpha$ for $0 < \alpha < 1$ and $1 \le n$. -/
theorem norm_basisAltMultiplier_conditionalBasis_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * (n : ℝ) ^ α ≤ ‖basisAltMultiplier (conditionalBasis α n)‖ := by
  rw [basisAltMultiplier_def, conditionalBasis_eq_map hα0 hα1 hn,
    basisDiagMultiplier_weightedDFT hn]
  let k₀ : Fin (2 * n) := ⟨0, by omega⟩
  let k₁ : Fin (2 * n) := ⟨n, by omega⟩
  let v : EuclideanSpace ℂ (Fin (2 * n)) := EuclideanSpace.single k₁ 1
  have hv_norm : ‖v‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one k₁
  let T := (diagCLM fun k ↦ (condWeight α k : ℂ)) ∘L
    ((shiftedDFT hn).toLinearIsometry.toContinuousLinearMap ∘L
      (diagCLM (fun j : Fin (2 * n) ↦ (-1 : ℂ) ^ ((j : ℕ) + 1)) ∘L
        ((shiftedDFT hn).symm.toLinearIsometry.toContinuousLinearMap ∘L
          diagCLM fun k ↦ ((condWeight α k)⁻¹ : ℂ))))
  have hle_op : ‖T v‖ ≤ ‖T‖ := by simpa [hv_norm] using ContinuousLinearMap.le_opNorm T v
  have hk₀_coord : ‖T v k₀‖ ≤ ‖T v‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖T v i‖) (Finset.mem_univ k₀)
  have hTv_k₀ : ‖T v k₀‖ = (2 * (n : ℝ) - 1) ^ α := by
    have h2n_ne : (2 * n : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * n ≠ 0)
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
    have hwk₀ : condWeight α k₀ = (2 * (n : ℝ) - 1) ^ (α / 2) := by
      dsimp [condWeight, distPi, distZero]; rw [show ((k₀ : ℕ) : ℝ) = 0 by simp [k₀]]
      rw [min_eq_left (by linarith), abs_of_nonneg (by linarith)]; congr 1; ring
    have hwk₁ : (condWeight α k₁)⁻¹ = (2 * (n : ℝ) - 1) ^ (α / 2) := by
      rw [condWeight_inv_eq]; dsimp [distZero, distPi]
      rw [show ((k₁ : ℕ) : ℝ) = (n : ℝ) by simp [k₁], min_eq_right (by linarith),
        show 2 * (n : ℝ) - (2 * (n : ℝ) + 1) = -1 by ring, abs_neg, abs_one, div_one]
      congr 1; ring
    have hval : T v k₀ = (condWeight α k₀ : ℂ) * (((condWeight α k₁)⁻¹ : ℝ) : ℂ) *
        ((2 * n : ℂ)⁻¹ * ∑ j : Fin (2 * n), (-1 : ℂ) ^ ((j : ℕ) + 1) *
          Complex.exp (((((j : ℕ) + 1 : ℝ) * (halfAngle k₀ - halfAngle k₁) : ℝ) : ℂ) *
            Complex.I)) := by
      change (condWeight α k₀ : ℂ) * shiftedDFT hn
        (diagCLM (fun j : Fin (2 * n) ↦ (-1 : ℂ) ^ ((j : ℕ) + 1))
          ((shiftedDFT hn).symm (diagCLM (fun k ↦ ((condWeight α k)⁻¹ : ℂ)) v))) k₀ = _
      rw [shiftedDFT_diagCLM_apply hn, Finset.sum_eq_single k₁]
      · simp only [diagCLM_apply, show v k₁ = 1 by simp [v], mul_one, Complex.ofReal_inv]; ring
      · intro l _ hne; simp [diagCLM_apply, show v l = 0 by simp [v, hne]]
      · intro hk₁; exact absurd (Finset.mem_univ k₁) hk₁
    have hdiff : halfAngle k₀ - halfAngle k₁ = -Real.pi := by
      dsimp [halfAngle, k₀, k₁]; have : (n : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_zero]; field_simp; ring
    have hterm_one : ∀ j : Fin (2 * n), (-1 : ℂ) ^ ((j : ℕ) + 1) *
        Complex.exp (((((j : ℕ) + 1 : ℝ) * (halfAngle k₀ - halfAngle k₁) : ℝ) : ℂ) *
          Complex.I) = 1 := fun j ↦ by
      rw [hdiff]
      have hexp_p : Complex.exp (((((j : ℕ) + 1 : ℝ) * (-Real.pi) : ℝ) : ℂ) * Complex.I) =
          (-1 : ℂ) ^ ((j : ℕ) + 1) := by
        rw [show (((((j : ℕ) + 1 : ℝ) * (-Real.pi) : ℝ) : ℂ) * Complex.I) =
          ((j : ℕ) + 1 : ℕ) * (-Real.pi * Complex.I) by push_cast; ring, Complex.exp_nat_mul]
        congr 1
        rw [show Complex.exp (-Real.pi * Complex.I) =
          Complex.cos (-Real.pi) + Complex.sin (-Real.pi) * Complex.I by simp,
          Complex.cos_neg, Complex.sin_neg]
        norm_cast; simp
      rw [hexp_p, ← mul_pow]; norm_num
    rw [hval]; simp_rw [hterm_one]
    rw [show (∑ _j : Fin (2 * n), (1 : ℂ)) = (2 * n : ℂ) by simp, inv_mul_cancel₀ h2n_ne,
      mul_one, hwk₀, hwk₁, ← Complex.ofReal_mul, ← Real.rpow_add h2n1_pos, add_halves,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h2n1_pos.le _)]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc (1 / 2 : ℝ) * (n : ℝ) ^ α ≤ 1 * (n : ℝ) ^ α := by gcongr; norm_num
    _ ≤ (2 * (n : ℝ) - 1) ^ α := by
        rw [one_mul]; exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) hα0.le
    _ = ‖T v k₀‖ := hTv_k₀.symm
    _ ≤ ‖T v‖ := hk₀_coord
    _ ≤ ‖T‖ := hle_op

/-! ### Uniform partial-sum projection bound on `conditionalBasis` -/

private lemma schur_opNorm_le {ι : Type*} [Fintype ι]
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (B : ι → ι → ℝ) (hB0 : ∀ k l, 0 ≤ B k l)
    (q : ι → ℝ) (hq : ∀ k, 0 < q k) {C : ℝ} (hC0 : 0 ≤ C)
    (hT : ∀ (y : EuclideanSpace ℂ ι) (k : ι), ‖T y k‖ ≤ ∑ l : ι, B k l * ‖y l‖)
    (hrow : ∀ k : ι, ∑ l : ι, B k l * q l ≤ C * q k)
    (hcol : ∀ l : ι, ∑ k : ι, B k l * q k ≤ C * q l) : ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun y ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow_cs : ∀ k : ι, ‖T y k‖ ^ 2 ≤ (C * q k) * ∑ l : ι, B k l * (q l)⁻¹ * ‖y l‖ ^ 2 :=
    fun k ↦ by
      have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (f := fun l ↦ B k l * q l) (g := fun l ↦ B k l * (q l)⁻¹ * ‖y l‖ ^ 2)
        (r := fun l ↦ B k l * ‖y l‖) (fun l _ ↦ mul_nonneg (hB0 k l) (hq l).le)
        (fun l _ ↦ by have := hB0 k l; have := (hq l).le; positivity)
        (fun l _ ↦ le_of_eq (by field_simp [(hq l).ne']))
      exact (pow_le_pow_left₀ (norm_nonneg _) (hT y k) 2).trans (hcs.trans
        (mul_le_mul_of_nonneg_right (hrow k)
          (Finset.sum_nonneg fun l _ ↦ by have := hB0 k l; have := (hq l).le; positivity)))
  calc ∑ k : ι, ‖T y k‖ ^ 2
      ≤ ∑ k : ι, (C * q k) * ∑ l : ι, B k l * (q l)⁻¹ * ‖y l‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hrow_cs k
    _ = ∑ l : ι, C * ((q l)⁻¹ * ‖y l‖ ^ 2) * ∑ k : ι, B k l * q k := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ ∑ l : ι, C * ((q l)⁻¹ * ‖y l‖ ^ 2) * (C * q l) :=
        Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left (hcol l) (by have := (hq l).le; positivity)
    _ = C ^ 2 * ∑ l : ι, ‖y l‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by field_simp [(hq l).ne']

private lemma midpoint_ratio_rpow_le {β S x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx1 : 1 ≤ x) (hy3 : 3 ≤ S - x) :
    S * x ^ (β - 1) * (S - x) ^ (-(β + 1)) ≤
      (1 / (2 * β)) * (((x + 1) / (S - x - 1)) ^ β - ((x - 1) / (S - x + 1)) ^ β) := by
  let f : ℝ → ℝ := fun t ↦ t ^ β * (S - t) ^ (-β)
  let g : ℝ → ℝ := fun t ↦ β * S * t ^ (β - 1) * (S - t) ^ (-(β + 1))
  have hf_cont : ContinuousOn f (Set.Icc 0 (S - 1)) :=
    (Real.continuous_rpow_const hβ0.le).continuousOn.mul <|
      (continuous_const.sub continuous_id).continuousOn.rpow_const fun t ht ↦
        Or.inl (by change S - t ≠ 0; linarith [ht.2])
  have hf_deriv : ∀ t : ℝ, 0 < t → t < S → HasDerivAt f (g t) t := fun t ht0 htS ↦ by
    have hSt : 0 < S - t := sub_pos.mpr htS
    have hd1 := Real.hasDerivAt_rpow_const (x := t) (p := β) (Or.inl ht0.ne')
    have hd2 := (Real.hasDerivAt_rpow_const (p := -β) (Or.inl hSt.ne')).comp t
      ((hasDerivAt_id t).const_sub S)
    convert (hd1.mul hd2 : HasDerivAt f _ t) using 1; dsimp [g]
    have ht_p : t ^ β = t ^ (β - 1) * t := by
      have h := Real.rpow_add_one ht0.ne' (β - 1); ring_nf at h ⊢; exact h
    have hS_p : (S - t) ^ (-β) = (S - t) ^ (-(β + 1)) * (S - t) := by
      have h := Real.rpow_add_one hSt.ne' (-(β + 1)); ring_nf at h ⊢; exact h
    rw [ht_p, hS_p, show -β - 1 = -(β + 1) by ring]; ring
  let Φ : ℝ → ℝ := fun u ↦ f (x + u) - f (x - u) - 2 * u * g x
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) :=
    ((hf_cont.comp (continuous_const.add continuous_id).continuousOn fun u hu ↦ by
          change 0 ≤ x + u ∧ x + u ≤ S - 1; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩).sub
      (hf_cont.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦ by
          change 0 ≤ x - u ∧ x - u ≤ S - 1; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩)).sub
      ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
  have hΦ_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt Φ (g (x + u) + g (x - u) - 2 * g x) u := fun u hu ↦ by
    have hd1 : HasDerivAt (fun s ↦ f (x + s)) (g (x + u) * 1) u :=
      (hf_deriv (x + u) (by linarith [hu.1]) (by linarith [hu.2])).comp u
        ((hasDerivAt_id u).const_add x)
    have hd2 : HasDerivAt (fun s ↦ f (x - s)) (g (x - u) * (-1)) u :=
      (hf_deriv (x - u) (by linarith [hu.2]) (by linarith [hu.1])).comp u
        ((hasDerivAt_id u).const_sub x)
    have hd3 : HasDerivAt (fun s ↦ 2 * s * g x) (2 * 1 * g x) u :=
      ((hasDerivAt_id u).const_mul 2).mul_const (g x)
    convert (hd1.sub hd2).sub hd3 using 1; ring
  have hΦ_diff : DifferentiableOn ℝ Φ (interior (Set.Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]; exact fun u hu ↦ (hΦ_deriv u hu).differentiableAt.differentiableWithinAt
  have hΦ_dnn : ∀ u ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ deriv Φ u := by
    rw [interior_Icc]; intro u hu; rw [(hΦ_deriv u hu).deriv]
    let y : ℝ := S - x
    have hx_pos : 0 < x := by linarith
    have hy_pos : 0 < y := by dsimp [y]; linarith
    have hxp : 0 < x + u := by linarith [hu.1]
    have hxm : 0 < x - u := by linarith [hu.2]
    have hyp : 0 < y + u := by dsimp [y]; linarith [hu.1]
    have hym : 0 < y - u := by dsimp [y]; linarith [hu.2]
    have hS_pos : 0 < S := by linarith
    have hg_nn : ∀ t : ℝ, 0 < t → t < S → 0 ≤ g t := fun t ht0 htS ↦ by
      dsimp [g]; have := sub_pos.mpr htS; positivity
    have hgp0 := hg_nn (x + u) hxp (by linarith [hu.2])
    have hgm0 := hg_nn (x - u) hxm (by linarith [hu.1])
    have hgx0 := hg_nn x hx_pos (by linarith)
    have hx_pr : (x ^ 2) ^ (β - 1) ≤ ((x + u) * (x - u)) ^ (β - 1) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hxp hxm) (by nlinarith [sq_nonneg u]) (by linarith)
    have hy_pr : (y ^ 2) ^ (-(β + 1)) ≤ ((y - u) * (y + u)) ^ (-(β + 1)) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hym hyp) (by nlinarith [sq_nonneg u]) (by linarith)
    have hprod_ge : g x ^ 2 ≤ g (x + u) * g (x - u) := by
      have hx_sq : (x ^ 2) ^ (β - 1) = (x ^ (β - 1)) ^ 2 := by
        rw [sq, Real.mul_rpow hx_pos.le hx_pos.le, ← sq]
      have hy_sq : (y ^ 2) ^ (-(β + 1)) = (y ^ (-(β + 1))) ^ 2 := by
        rw [sq, Real.mul_rpow hy_pos.le hy_pos.le, ← sq]
      calc g x ^ 2 = (β * S) ^ 2 * ((x ^ 2) ^ (β - 1) * (y ^ 2) ^ (-(β + 1))) := by
            dsimp [g, y]; rw [hx_sq, hy_sq]; ring
        _ ≤ (β * S) ^ 2 * (((x + u) * (x - u)) ^ (β - 1) * ((y - u) * (y + u)) ^ (-(β + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hx_pr hy_pr (by positivity) (by positivity))
              (sq_nonneg _)
        _ = g (x + u) * g (x - u) := by
            dsimp [g]
            rw [show S - (x + u) = y - u by dsimp [y]; ring,
              show S - (x - u) = y + u by dsimp [y]; ring,
              Real.mul_rpow hxp.le hxm.le, Real.mul_rpow hym.le hyp.le]; ring
    have hsqrt_ge : g x ≤ Real.sqrt (g (x + u) * g (x - u)) :=
      (Real.sqrt_sq hgx0) ▸ Real.sqrt_le_sqrt hprod_ge
    have hsq0 : 0 ≤ (Real.sqrt (g (x + u)) - Real.sqrt (g (x - u))) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt hgp0, Real.sq_sqrt hgm0, mul_assoc 2, ← Real.sqrt_mul hgp0] at hsq0
    linarith
  have h01 := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hΦ_cont hΦ_diff hΦ_dnn
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hf_eq : ∀ a b : ℝ, 0 ≤ a → 0 < b → a ^ β * b ^ (-β) = (a / b) ^ β := fun a b ha hb ↦ by
    rw [div_eq_mul_inv, Real.mul_rpow ha (inv_nonneg.mpr hb.le), Real.inv_rpow hb.le,
      Real.rpow_neg hb.le]
  rw [show Φ 0 = 0 by simp [Φ]] at h01; dsimp [Φ, f, g] at h01
  rw [show S - (x + 1) = S - x - 1 by ring, show S - (x - 1) = S - x + 1 by ring,
    hf_eq (x + 1) (S - x - 1) (by linarith) (by linarith),
    hf_eq (x - 1) (S - x + 1) (by linarith) (by linarith)] at h01
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * β)]; linarith

private lemma sum_odd_midpoint_rpow_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {n M : ℕ} (hMn : M < n) :
    ∑ m ∈ Finset.range M,
        (2 * (n : ℝ)) * (2 * (m : ℝ) + 1) ^ (β - 1) *
          (2 * (n : ℝ) - (2 * (m : ℝ) + 1)) ^ (-(β + 1)) ≤
      (1 / (2 * β)) * (((2 * (M : ℝ) + 1) / (2 * (n : ℝ) - (2 * (M : ℝ) + 1))) ^ β) := by
  let g : ℕ → ℝ := fun m ↦ ((2 * (m : ℝ)) / (2 * (n : ℝ) - 2 * (m : ℝ))) ^ β
  have hstep : ∀ m ∈ Finset.range M,
      (2 * (n : ℝ)) * (2 * (m : ℝ) + 1) ^ (β - 1) *
        (2 * (n : ℝ) - (2 * (m : ℝ) + 1)) ^ (-(β + 1)) ≤
      (1 / (2 * β)) * (g (m + 1) - g m) := fun m hm ↦ by
    have hmM : m < M := Finset.mem_range.mp hm
    have hm_nn : (0 : ℝ) ≤ (m : ℕ) := Nat.cast_nonneg _
    have hm_hi : (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ n)
    have hmid := midpoint_ratio_rpow_le hβ0 hβ1 (x := 2 * (m : ℝ) + 1) (S := 2 * (n : ℝ))
      (by linarith) (by linarith)
    rwa [show (2 * (m : ℝ) + 1 + 1) / (2 * (n : ℝ) - (2 * (m : ℝ) + 1) - 1) =
        (2 * ((m + 1 : ℕ) : ℝ)) / (2 * (n : ℝ) - 2 * ((m + 1 : ℕ) : ℝ)) by push_cast; ring_nf,
      show (2 * (m : ℝ) + 1 - 1) / (2 * (n : ℝ) - (2 * (m : ℝ) + 1) + 1) =
        (2 * (m : ℝ)) / (2 * (n : ℝ) - 2 * (m : ℝ)) by ring_nf] at hmid
  have htel := (Finset.sum_le_sum hstep).trans_eq
    (by rw [← Finset.mul_sum, Finset.sum_range_sub g M])
  have hg0 : g 0 = 0 := by dsimp [g]; rw [Nat.cast_zero, mul_zero, zero_div, Real.zero_rpow hβ0.ne']
  have hgM : g M ≤ ((2 * (M : ℝ) + 1) / (2 * (n : ℝ) - (2 * (M : ℝ) + 1))) ^ β := by
    dsimp [g]; have hMn' : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hMn
    have hd1 : 0 < 2 * (n : ℝ) - 2 * (M : ℝ) := by linarith
    have hd2 : 0 < 2 * (n : ℝ) - (2 * (M : ℝ) + 1) := by linarith
    exact Real.rpow_le_rpow (div_nonneg (by positivity) hd1.le)
      ((div_le_div_iff₀ hd1 hd2).mpr (by nlinarith)) hβ0.le
  rw [hg0, sub_zero] at htel
  exact htel.trans (mul_le_mul_of_nonneg_left hgM (by positivity))

private noncomputable def halfA {n : ℕ} (m : Fin n) : ℝ := 2 * (m : ℝ) + 1
private noncomputable def halfB {n : ℕ} (m : Fin n) : ℝ := 2 * (n : ℝ) - (2 * (m : ℝ) + 1)
private noncomputable def halfW (α : ℝ) {n : ℕ} (m : Fin n) : ℝ := (halfB m / halfA m) ^ (α / 2)
private noncomputable def halfQ {n : ℕ} (m : Fin n) : ℝ := (halfA m * halfB m) ^ (-(1 / 2 : ℝ))
private def revFin {n : ℕ} (m : Fin n) : Fin n := ⟨n - 1 - m.1, by omega⟩

private lemma halfA_pos {n : ℕ} (m : Fin n) : 0 < halfA m := by
  dsimp [halfA]; have : (0 : ℝ) ≤ (m : ℕ) := Nat.cast_nonneg _; linarith
private lemma halfB_pos {n : ℕ} (m : Fin n) : 0 < halfB m := by
  dsimp [halfB]; have : ((m : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt m.2
  linarith
private lemma halfQ_pos {n : ℕ} (m : Fin n) : 0 < halfQ m :=
  Real.rpow_pos_of_pos (mul_pos (halfA_pos m) (halfB_pos m)) _
private lemma revFin_involutive {n : ℕ} (m : Fin n) : revFin (revFin m) = m :=
  Fin.ext (by dsimp [revFin]; omega)
private lemma halfA_revFin {n : ℕ} (m : Fin n) : halfA (revFin m) = halfB m := by
  have hn1 : 1 ≤ n := by have := m.2; omega
  dsimp [halfA, halfB, revFin]
  rw [Nat.cast_sub (by omega : m.1 ≤ n - 1), Nat.cast_sub hn1, Nat.cast_one]; ring
private lemma halfB_revFin {n : ℕ} (m : Fin n) : halfB (revFin m) = halfA m := by
  have h := halfA_revFin (revFin m); rw [revFin_involutive] at h; dsimp [halfA, halfB] at h ⊢
  linarith
private lemma halfW_revFin (α : ℝ) {n : ℕ} (m : Fin n) : halfW α (revFin m) = (halfW α m)⁻¹ := by
  dsimp [halfW]; rw [halfA_revFin, halfB_revFin, ← inv_div,
    Real.inv_rpow (div_nonneg (halfB_pos m).le (halfA_pos m).le)]
private lemma halfQ_revFin {n : ℕ} (m : Fin n) : halfQ (revFin m) = halfQ m := by
  dsimp [halfQ]; rw [halfA_revFin, halfB_revFin, mul_comm]

private lemma sum_halfKernel_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (i : Fin n) :
    ∑ j ∈ Finset.univ.filter (· ≠ i),
        |halfW α i / halfW α j - 1| / |(i : ℝ) - (j : ℝ)| * halfQ j ≤
      (4 / (1 - α)) * halfQ i := by
  let term : Fin n → ℝ := fun j ↦ |halfW α i / halfW α j - 1| / |(i : ℝ) - (j : ℝ)| * halfQ j
  have hpart : Finset.univ.filter (· ≠ i) =
      Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      ne_iff_lt_or_gt]
  have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  rw [hpart, Finset.sum_union hdisj]
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hwij_eq : ∀ j : Fin n,
      halfW α i / halfW α j = ((halfA j * halfB i) / (halfA i * halfB j)) ^ (α / 2) := fun j ↦ by
    dsimp [halfW]
    rw [← Real.div_rpow (div_nonneg (halfB_pos i).le (halfA_pos i).le)
      (div_nonneg (halfB_pos j).le (halfA_pos j).le)]
    congr 1; field_simp [(halfA_pos i).ne', (halfA_pos j).ne', (halfB_pos j).ne']
  have hsum_lt : ∑ j ∈ Finset.univ.filter (· < i), term j ≤ 2 * halfQ i := by
    have hterm_lt : ∀ j : Fin n, j < i →
        term j ≤ 2 * halfQ i * ((halfB i / halfA i) ^ (1 / 2 : ℝ) *
          ((2 * (n : ℝ)) * halfA j ^ ((1 / 2 : ℝ) - 1) * halfB j ^ (-((1 / 2 : ℝ) + 1)))) := by
      intro j hji
      have hji_r : ((j : ℕ) : ℝ) < ((i : ℕ) : ℝ) := by exact_mod_cast hji
      have haij : halfA j < halfA i := by dsimp [halfA]; linarith
      have hbij : halfB i < halfB j := by dsimp [halfB]; linarith
      let s : ℝ := (halfA j * halfB i) / (halfA i * halfB j)
      have hs_pos : 0 < s :=
        div_pos (mul_pos (halfA_pos j) (halfB_pos i)) (mul_pos (halfA_pos i) (halfB_pos j))
      have hs_lt : s < 1 := (div_lt_one (mul_pos (halfA_pos i) (halfB_pos j))).mpr
        (by nlinarith [halfA_pos j, halfB_pos i])
      have hs_le : s ≤ s ^ (α / 2) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hs_pos hs_lt.le (by linarith : α / 2 ≤ 1)
      have habs_w : |halfW α i / halfW α j - 1| ≤ 1 - s := by
        rw [hwij_eq j, abs_of_neg
          (by linarith [Real.rpow_lt_one hs_pos.le hs_lt (by linarith : 0 < α / 2)])]; linarith
      have h1_s : 1 - s = 4 * (n : ℝ) * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / (halfA i * halfB j) := by
        dsimp only [s]; rw [one_sub_div (mul_ne_zero (halfA_pos i).ne' (halfB_pos j).ne')]
        congr 1; dsimp [halfA, halfB]; ring
      have hdiff_pos : 0 < ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) := sub_pos.mpr hji_r
      have hfac_i : halfQ i * (halfB i / halfA i) ^ (1 / 2 : ℝ) = (halfA i)⁻¹ := by
        dsimp [halfQ]
        rw [Real.mul_rpow (halfA_pos i).le (halfB_pos i).le,
          Real.div_rpow (halfB_pos i).le (halfA_pos i).le]
        have h1 : halfA i ^ (-(1 / 2 : ℝ)) / halfA i ^ (1 / 2 : ℝ) = (halfA i)⁻¹ := by
          rw [← Real.rpow_sub (halfA_pos i)]; norm_num; exact Real.rpow_neg_one _
        have h2 : halfB i ^ (-(1 / 2 : ℝ)) * halfB i ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add (halfB_pos i)]; norm_num
        rw [mul_div_assoc', show halfA i ^ (-(1 / 2 : ℝ)) * halfB i ^ (-(1 / 2 : ℝ)) *
          halfB i ^ (1 / 2 : ℝ) / halfA i ^ (1 / 2 : ℝ) =
          (halfA i ^ (-(1 / 2 : ℝ)) / halfA i ^ (1 / 2 : ℝ)) *
            (halfB i ^ (-(1 / 2 : ℝ)) * halfB i ^ (1 / 2 : ℝ)) by ring, h1, h2, mul_one]
      have hfac_j : halfA j ^ ((1 / 2 : ℝ) - 1) * halfB j ^ (-((1 / 2 : ℝ) + 1)) =
          (halfB j)⁻¹ * halfQ j := by
        dsimp [halfQ]
        rw [Real.mul_rpow (halfA_pos j).le (halfB_pos j).le,
          show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring,
          show -((1 / 2 : ℝ) + 1) = (-1 : ℝ) + -(1 / 2 : ℝ) by ring,
          Real.rpow_add (halfB_pos j), Real.rpow_neg_one]; ring
      dsimp [term]
      calc |halfW α i / halfW α j - 1| / |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| * halfQ j
          ≤ (1 - s) / (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * halfQ j := by
            rw [abs_of_pos hdiff_pos]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right habs_w hdiff_pos.le) (halfQ_pos j).le
        _ = (4 * (n : ℝ) / (halfA i * halfB j)) * halfQ j := by
            rw [h1_s]; field_simp [hdiff_pos.ne', (halfA_pos i).ne', (halfB_pos j).ne']
        _ = 2 * (halfQ i * (halfB i / halfA i) ^ (1 / 2 : ℝ)) *
              ((2 * (n : ℝ)) * (halfA j ^ ((1 / 2 : ℝ) - 1) *
                halfB j ^ (-((1 / 2 : ℝ) + 1)))) := by rw [hfac_i, hfac_j]; ring
        _ = _ := by ring
    have hbij : ∑ j ∈ Finset.univ.filter (· < i),
        (2 * (n : ℝ)) * halfA j ^ ((1 / 2 : ℝ) - 1) * halfB j ^ (-((1 / 2 : ℝ) + 1)) =
        ∑ m ∈ Finset.range i.1, (2 * (n : ℝ)) * (2 * (m : ℝ) + 1) ^ ((1 / 2 : ℝ) - 1) *
          (2 * (n : ℝ) - (2 * (m : ℝ) + 1)) ^ (-((1 / 2 : ℝ) + 1)) :=
      Finset.sum_bij (fun j _ ↦ j.1) (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans i.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hodd := sum_odd_midpoint_rpow_le (β := 1 / 2) (by norm_num) (by norm_num) i.2
    rw [show (1 : ℝ) / (2 * (1 / 2)) = 1 by norm_num, one_mul] at hodd
    have hba_nn : 0 ≤ (halfB i / halfA i) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (div_nonneg (halfB_pos i).le (halfA_pos i).le) _
    calc ∑ j ∈ Finset.univ.filter (· < i), term j
        ≤ 2 * halfQ i * ((halfB i / halfA i) ^ (1 / 2 : ℝ) *
            ∑ j ∈ Finset.univ.filter (· < i),
              (2 * (n : ℝ)) * halfA j ^ ((1 / 2 : ℝ) - 1) * halfB j ^ (-((1 / 2 : ℝ) + 1))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_le_sum fun j hj ↦ hterm_lt j (Finset.mem_filter.mp hj).2
      _ ≤ 2 * halfQ i * ((halfB i / halfA i) ^ (1 / 2 : ℝ) * (halfA i / halfB i) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbij.trans_le hodd) hba_nn)
            (by have := halfQ_pos i; positivity)
      _ = 2 * halfQ i := by
          rw [← Real.mul_rpow (div_nonneg (halfB_pos i).le (halfA_pos i).le)
            (div_nonneg (halfA_pos i).le (halfB_pos i).le),
            show (halfB i / halfA i) * (halfA i / halfB i) = 1 by
              field_simp [(halfA_pos i).ne', (halfB_pos i).ne'],
            Real.one_rpow, mul_one]
  let β : ℝ := (1 - α) / 2
  have hβ0 : 0 < β := by dsimp [β]; linarith
  have hβ1 : β < 1 := by dsimp [β]; linarith
  have hsum_gt : ∑ j ∈ Finset.univ.filter (i < ·), term j ≤ (2 / (1 - α)) * halfQ i := by
    have hterm_gt : ∀ j : Fin n, i < j →
        term j ≤ 2 * halfQ i * ((halfA i / halfB i) ^ β *
          ((2 * (n : ℝ)) * halfB j ^ (β - 1) * halfA j ^ (-(β + 1)))) := by
      intro j hij
      have hij_r : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
      have haij : halfA i < halfA j := by dsimp [halfA]; linarith
      have hbij : halfB j < halfB i := by dsimp [halfB]; linarith
      let s : ℝ := (halfA j * halfB i) / (halfA i * halfB j)
      have hs_pos : 0 < s :=
        div_pos (mul_pos (halfA_pos j) (halfB_pos i)) (mul_pos (halfA_pos i) (halfB_pos j))
      have hs_gt : 1 < s := (one_lt_div (mul_pos (halfA_pos i) (halfB_pos j))).mpr
        (by nlinarith [halfA_pos i, halfB_pos j])
      have habs_w : |halfW α i / halfW α j - 1| ≤ s ^ (α / 2 - 1) * (s - 1) := by
        have h1 : s ^ (α / 2 - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hs_gt.le (by linarith)
        have h2 : s ^ (α / 2 - 1) * s = s ^ (α / 2) := by
          have h := Real.rpow_add_one hs_pos.ne' (α / 2 - 1); ring_nf at h ⊢; exact h.symm
        rw [hwij_eq j, abs_of_pos (by linarith [Real.one_lt_rpow hs_gt (by linarith : 0 < α / 2)])]
        linarith
      have hs_1 : s - 1 = 4 * (n : ℝ) * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) / (halfA i * halfB j) := by
        dsimp only [s]; rw [div_sub_one (mul_ne_zero (halfA_pos i).ne' (halfB_pos j).ne')]
        congr 1; dsimp [halfA, halfB]; ring
      have hdiff_pos : 0 < ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) := sub_pos.mpr hij_r
      have hfac_i : halfQ i * (halfA i / halfB i) ^ β =
          halfA i ^ (-(α / 2 - 1) - 1) * halfB i ^ (α / 2 - 1) := by
        dsimp [halfQ, β]
        rw [Real.mul_rpow (halfA_pos i).le (halfB_pos i).le, div_eq_mul_inv (halfA i) (halfB i),
          Real.mul_rpow (halfA_pos i).le (inv_nonneg.mpr (halfB_pos i).le),
          Real.inv_rpow (halfB_pos i).le, ← Real.rpow_neg (halfB_pos i).le]
        have h1 : halfA i ^ (-(1 / 2 : ℝ)) * halfA i ^ ((1 - α) / 2) =
            halfA i ^ (-(α / 2 - 1) - 1) := by rw [← Real.rpow_add (halfA_pos i)]; congr 1; ring
        have h2 : halfB i ^ (-(1 / 2 : ℝ)) * halfB i ^ (-((1 - α) / 2)) =
            halfB i ^ (α / 2 - 1) := by rw [← Real.rpow_add (halfB_pos i)]; congr 1; ring
        rw [mul_mul_mul_comm, h1, h2]
      have hfac_j : halfB j ^ (β - 1) * halfA j ^ (-(β + 1)) =
          halfA j ^ (α / 2 - 1) * halfB j ^ (-(α / 2 - 1) - 1) * halfQ j := by
        dsimp [halfQ, β]; rw [Real.mul_rpow (halfA_pos j).le (halfB_pos j).le]
        have h1 : halfA j ^ (α / 2 - 1) * halfA j ^ (-(1 / 2 : ℝ)) =
            halfA j ^ (-((1 - α) / 2 + 1)) := by rw [← Real.rpow_add (halfA_pos j)]; congr 1; ring
        have h2 : halfB j ^ (-(α / 2 - 1) - 1) * halfB j ^ (-(1 / 2 : ℝ)) =
            halfB j ^ ((1 - α) / 2 - 1) := by rw [← Real.rpow_add (halfB_pos j)]; congr 1; ring
        rw [← h1, ← h2]; ring
      have hs_pow : s ^ (α / 2 - 1) / (halfA i * halfB j) =
          (halfA i ^ (-(α / 2 - 1) - 1) * halfB i ^ (α / 2 - 1)) *
            (halfA j ^ (α / 2 - 1) * halfB j ^ (-(α / 2 - 1) - 1)) := by
        dsimp [s]
        rw [Real.div_rpow (mul_nonneg (halfA_pos j).le (halfB_pos i).le)
              (mul_nonneg (halfA_pos i).le (halfB_pos j).le),
          Real.mul_rpow (halfA_pos j).le (halfB_pos i).le,
          Real.mul_rpow (halfA_pos i).le (halfB_pos j).le,
          show -(α / 2 - 1) - 1 = -(α / 2 - 1) + (-1 : ℝ) by ring,
          Real.rpow_add (halfA_pos i), Real.rpow_add (halfB_pos j),
          Real.rpow_neg (halfA_pos i).le, Real.rpow_neg (halfB_pos j).le,
          Real.rpow_neg_one, Real.rpow_neg_one]
        field_simp [(halfA_pos i).ne', (halfB_pos j).ne',
          (Real.rpow_pos_of_pos (halfA_pos i) _).ne', (Real.rpow_pos_of_pos (halfB_pos j) _).ne']
      dsimp [term]
      calc |halfW α i / halfW α j - 1| / |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| * halfQ j
          ≤ (s ^ (α / 2 - 1) * (s - 1)) / (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * halfQ j := by
            rw [abs_sub_comm ((i : ℕ) : ℝ), abs_of_pos hdiff_pos]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right habs_w hdiff_pos.le) (halfQ_pos j).le
        _ = 4 * (n : ℝ) * (s ^ (α / 2 - 1) / (halfA i * halfB j)) * halfQ j := by
            rw [hs_1]; field_simp [hdiff_pos.ne', (halfA_pos i).ne', (halfB_pos j).ne']
        _ = 2 * (halfQ i * (halfA i / halfB i) ^ β) *
              ((2 * (n : ℝ)) * (halfB j ^ (β - 1) * halfA j ^ (-(β + 1)))) := by
            rw [hfac_i, hfac_j, hs_pow]; ring
        _ = _ := by ring
    let p := revFin i
    have hbij : ∑ j ∈ Finset.univ.filter (i < ·),
        (2 * (n : ℝ)) * halfB j ^ (β - 1) * halfA j ^ (-(β + 1)) =
        ∑ m ∈ Finset.range p.1, (2 * (n : ℝ)) * (2 * (m : ℝ) + 1) ^ (β - 1) *
          (2 * (n : ℝ) - (2 * (m : ℝ) + 1)) ^ (-(β + 1)) :=
      Finset.sum_bij (fun j _ ↦ (revFin j).1)
        (fun j hj ↦ by
          have hij : i.1 < j.1 := (Finset.mem_filter.mp hj).2
          exact Finset.mem_range.mpr (by dsimp [revFin, p]; omega))
        (fun _ _ _ _ h ↦ by simpa [revFin_involutive] using congrArg revFin (Fin.ext h))
        (fun m hm ↦ by
          have hm' : m < p.1 := Finset.mem_range.mp hm
          let u : Fin n := ⟨m, hm'.trans p.2⟩
          refine ⟨revFin u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            congrArg Fin.val (revFin_involutive u)⟩
          change i.1 < (revFin u).1; dsimp [revFin, u]; dsimp [p, revFin] at hm'; omega)
        (fun j _ ↦ by rw [← halfA_revFin j, ← halfB_revFin j]; rfl)
    have hodd := sum_odd_midpoint_rpow_le hβ0 hβ1 p.2
    rw [show 2 * β = 1 - α by dsimp [β]; ring,
      show 2 * (n : ℝ) - (2 * ((p : ℕ) : ℝ) + 1) = halfA i from halfB_revFin i,
      show 2 * ((p : ℕ) : ℝ) + 1 = halfB i from halfA_revFin i] at hodd
    have hab_nn : 0 ≤ (halfA i / halfB i) ^ β :=
      Real.rpow_nonneg (div_nonneg (halfA_pos i).le (halfB_pos i).le) _
    calc ∑ j ∈ Finset.univ.filter (i < ·), term j
        ≤ 2 * halfQ i * ((halfA i / halfB i) ^ β *
            ∑ j ∈ Finset.univ.filter (i < ·),
              (2 * (n : ℝ)) * halfB j ^ (β - 1) * halfA j ^ (-(β + 1))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_le_sum fun j hj ↦ hterm_gt j (Finset.mem_filter.mp hj).2
      _ ≤ 2 * halfQ i * ((halfA i / halfB i) ^ β * ((1 / (1 - α)) * (halfB i / halfA i) ^ β)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbij.trans_le hodd) hab_nn)
            (by have := halfQ_pos i; positivity)
      _ = (2 / (1 - α)) * halfQ i * ((halfA i / halfB i) ^ β * (halfB i / halfA i) ^ β) := by ring
      _ = (2 / (1 - α)) * halfQ i := by
          rw [← Real.mul_rpow (div_nonneg (halfA_pos i).le (halfB_pos i).le)
            (div_nonneg (halfB_pos i).le (halfA_pos i).le),
            show (halfA i / halfB i) * (halfB i / halfA i) = 1 by
              field_simp [(halfA_pos i).ne', (halfB_pos i).ne'],
            Real.one_rpow, mul_one]
  have h2_le : 2 * halfQ i ≤ (2 / (1 - α)) * halfQ i :=
    mul_le_mul_of_nonneg_right ((le_div_iff₀ h1α_pos).mpr (by linarith)) (halfQ_pos i).le
  calc (∑ j ∈ Finset.univ.filter (· < i), term j) + ∑ j ∈ Finset.univ.filter (i < ·), term j
      ≤ 2 * halfQ i + (2 / (1 - α)) * halfQ i := add_le_add hsum_lt hsum_gt
    _ ≤ (2 / (1 - α)) * halfQ i + (2 / (1 - α)) * halfQ i := by gcongr
    _ = (4 / (1 - α)) * halfQ i := by ring

private noncomputable def cycDist {n : ℕ} (k l : Fin (2 * n)) : ℝ :=
  min (|((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) (2 * (n : ℝ) - |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|)
private lemma one_le_cycDist {n : ℕ} {k l : Fin (2 * n)} (hkl : k ≠ l) : 1 ≤ cycDist k l := by
  dsimp [cycDist]; have hne : (k : ℕ) ≠ (l : ℕ) := fun h ↦ hkl (Fin.ext h)
  have hk_lt : ((k : ℕ) : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.2
  have hl_lt : ((l : ℕ) : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt l.2
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ (l : ℕ) := Nat.cast_nonneg _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ((k : ℕ) : ℝ) + 1 ≤ ((l : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [abs_sub_comm, abs_of_pos (by linarith)]; exact le_min (by linarith) (by linarith)
  · have : ((l : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    rw [abs_of_pos (by linarith)]; exact le_min (by linarith) (by linarith)
private lemma cycDist_le_n {n : ℕ} (k l : Fin (2 * n)) : cycDist k l ≤ (n : ℝ) := by
  dsimp [cycDist]; rcases le_total (|((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) (n : ℝ) with hle | hge
  · exact (min_le_left _ _).trans hle
  · exact (min_le_right _ _).trans (by linarith)

private lemma two_mul_cycDist_div_le_norm_exp_diff {n : ℕ} (hn : 1 ≤ n)
    {k l : Fin (2 * n)} (hkl : k ≠ l) :
    2 * cycDist k l / (n : ℝ) ≤
      ‖Complex.exp ((((halfAngle k - halfAngle l : ℝ) : ℂ)) * Complex.I) - 1‖ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hdiff : halfAngle k - halfAngle l =
      (((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * Real.pi / (n : ℝ) := by
    dsimp [halfAngle]; field_simp [hn_pos.ne']; ring
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one]
  simp only [norm_mul, RCLike.norm_ofNat, Real.norm_eq_abs]
  let u : ℝ := |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|
  have hc0 : 0 ≤ cycDist k l * Real.pi / (2 * (n : ℝ)) := by
    have := one_le_cycDist hkl; positivity
  have hc_pi2 : cycDist k l * Real.pi / (2 * (n : ℝ)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [cycDist_le_n k l, Real.pi_pos]
  have habs_sin : |Real.sin ((halfAngle k - halfAngle l) / 2)| =
      Real.sin (cycDist k l * Real.pi / (2 * (n : ℝ))) := by
    have harg_abs : |(halfAngle k - halfAngle l) / 2| = u * Real.pi / (2 * (n : ℝ)) := by
      rw [hdiff, show (((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * Real.pi / (n : ℝ) / 2 =
        (((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / (2 * (n : ℝ))) by ring,
        abs_mul, abs_of_pos (div_pos Real.pi_pos (by positivity))]; ring
    have habs_u : |Real.sin ((halfAngle k - halfAngle l) / 2)| =
        |Real.sin (u * Real.pi / (2 * (n : ℝ)))| := by
      rcases le_total 0 ((halfAngle k - halfAngle l) / 2) with h0 | h0
      · rw [← harg_abs, abs_of_nonneg h0]
      · rw [show (halfAngle k - halfAngle l) / 2 = -|(halfAngle k - halfAngle l) / 2| by
          rw [abs_of_nonpos h0, neg_neg], Real.sin_neg, abs_neg, harg_abs]
    have hsin_nn : 0 ≤ Real.sin (cycDist k l * Real.pi / (2 * (n : ℝ))) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hc0 (by linarith [Real.pi_pos])
    rw [habs_u]; dsimp [cycDist] at hsin_nn ⊢
    rcases le_total u (2 * (n : ℝ) - u) with hu | hu
    · rw [min_eq_left hu] at hsin_nn ⊢; exact abs_of_nonneg hsin_nn
    · rw [min_eq_right hu] at hsin_nn ⊢
      rw [show u * Real.pi / (2 * (n : ℝ)) =
        Real.pi - (2 * (n : ℝ) - u) * Real.pi / (2 * (n : ℝ)) by field_simp [hn_pos.ne']; ring,
        Real.sin_pi_sub]
      exact abs_of_nonneg hsin_nn
  rw [habs_sin]
  have hsin_lb := Real.mul_le_sin hc0 hc_pi2
  have halg : 2 * (2 / Real.pi * (cycDist k l * Real.pi / (2 * (n : ℝ)))) =
      2 * cycDist k l / (n : ℝ) := by field_simp [Real.pi_pos.ne', hn_pos.ne']
  linarith

private lemma norm_truncDirichlet_le {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (hr : r ≤ 2 * n)
    {k l : Fin (2 * n)} (hkl : k ≠ l) :
    ‖((2 * n : ℂ)⁻¹) * ∑ j : Fin (2 * n), if (j : ℕ) < r then
      Complex.exp (((((j : ℕ) + 1 : ℝ) * (halfAngle k - halfAngle l) : ℝ) : ℂ) * Complex.I)
      else 0‖ ≤ 1 / (2 * cycDist k l) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hc_pos : 0 < cycDist k l := lt_of_lt_of_le zero_lt_one (one_le_cycDist hkl)
  let z : ℂ := Complex.exp ((((halfAngle k - halfAngle l : ℝ) : ℂ)) * Complex.I)
  have hz_lb : 2 * cycDist k l / (n : ℝ) ≤ ‖z - 1‖ := two_mul_cycDist_div_le_norm_exp_diff hn hkl
  have hz_ne : z ≠ 1 :=
    sub_ne_zero.mp (norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) hz_lb).ne')
  have hsum_eq : (∑ j : Fin (2 * n), if (j : ℕ) < r then
      Complex.exp (((((j : ℕ) + 1 : ℝ) * (halfAngle k - halfAngle l) : ℝ) : ℂ) * Complex.I)
      else 0) = z * ∑ m ∈ Finset.range r, z ^ m := by
    let fk : ℕ → ℂ := fun m ↦ if m < r then
      Complex.exp (((((m : ℝ) + 1) * (halfAngle k - halfAngle l) : ℝ) : ℂ) * Complex.I) else 0
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range fk (2 * n)]
    refine (Finset.sum_congr (g := fun m : ℕ ↦ if m < r then z * z ^ m else 0) rfl
      fun m _ ↦ ?_).trans ((Finset.sum_subset (Finset.range_mono hr)
      fun m _ hmr ↦ by simp [show ¬ m < r from fun h ↦ hmr (Finset.mem_range.mpr h)]).symm.trans
      (Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm]))
    dsimp [fk]; split_ifs
    · dsimp [z]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    · rfl
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hz_pow : ‖z ^ r - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num)
  rw [hsum_eq, geom_sum_eq hz_ne r]
  simp only [norm_mul, norm_inv, norm_div, RCLike.norm_ofNat, Complex.norm_natCast, hz_norm,
    one_mul]
  exact (mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_two hz_pow (by positivity) hz_lb)
    (by positivity)).trans_eq (by field_simp [hn_pos.ne', hc_pos.ne'])

private def foldFin {n : ℕ} (k : Fin (2 * n)) : Fin n :=
  if hk : (k : ℕ) < n then ⟨k.1, hk⟩ else ⟨2 * n - 1 - k.1, by omega⟩
private lemma condWeight_eq_halfW (α : ℝ) {n : ℕ} (k : Fin (2 * n)) :
    condWeight α k = halfW α (foldFin k) := by
  have h0 : distZero k = halfA (foldFin k) := by
    dsimp [distZero, halfA, foldFin]; split_ifs with hk
    · have : ((k : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
      rw [min_eq_left (by linarith)]
    · have : (n : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_not_lt hk
      rw [min_eq_right (by linarith), Nat.cast_sub (by omega : k.1 ≤ 2 * n - 1),
        Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
  have hpi : distPi k = halfB (foldFin k) := by
    have h := distZero_add_distPi k; rw [h0] at h; dsimp [halfA, halfB] at h ⊢; linarith
  dsimp [condWeight, halfW]; rw [h0, hpi]
private lemma foldFin_left {n : ℕ} (j : Fin n) : foldFin (⟨j.1, by omega⟩ : Fin (2 * n)) = j := by
  dsimp [foldFin]; simp [j.2]
private lemma foldFin_right {n : ℕ} (j : Fin n) :
    foldFin (⟨2 * n - 1 - j.1, by omega⟩ : Fin (2 * n)) = j := by
  dsimp [foldFin]; simp only [show ¬ (2 * n - 1 - j.1 < n) by omega, dite_false]
  exact Fin.ext (by dsimp; omega)

private lemma abs_foldFin_le_cycDist {n : ℕ} (k l : Fin (2 * n)) :
    |((foldFin k : ℕ) : ℝ) - ((foldFin l : ℕ) : ℝ)| ≤ cycDist k l := by
  let i := foldFin k; let j := foldFin l
  have hi : ((i : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
  have hj : ((j : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have hk_c : ((k : ℕ) : ℝ) = ((i : ℕ) : ℝ) ∨ ((k : ℕ) : ℝ) = 2 * (n : ℝ) - 1 - ((i : ℕ) : ℝ) := by
    dsimp [i, foldFin]; split_ifs with hk; · exact Or.inl rfl
    · right; rw [Nat.cast_sub (by omega : k.1 ≤ 2 * n - 1),
        Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
  have hl_c : ((l : ℕ) : ℝ) = ((j : ℕ) : ℝ) ∨ ((l : ℕ) : ℝ) = 2 * (n : ℝ) - 1 - ((j : ℕ) : ℝ) := by
    dsimp [j, foldFin]; split_ifs with hl; · exact Or.inl rfl
    · right; rw [Nat.cast_sub (by omega : l.1 ≤ 2 * n - 1),
        Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
  dsimp [cycDist]; change |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ≤ _
  have hmid_le : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ≤
      min (|2 * (n : ℝ) - 1 - ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)
        (2 * (n : ℝ) - |2 * (n : ℝ) - 1 - ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) := by
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * (n : ℝ) - 1 - ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))]
    refine le_min ?_ ?_ <;> (rw [abs_le]; constructor <;> linarith)
  have hsame : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ≤
      min (|((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) (2 * (n : ℝ) - |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) := by
    refine le_min le_rfl ?_
    rcases le_total ((i : ℕ) : ℝ) ((j : ℕ) : ℝ) with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  rcases hk_c with hki | hki <;> rcases hl_c with hlj | hlj
  · rw [hki, hlj]; exact hsame
  · rw [hki, hlj, show ((i : ℕ) : ℝ) - (2 * (n : ℝ) - 1 - ((j : ℕ) : ℝ)) =
      -(2 * (n : ℝ) - 1 - ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) by ring, abs_neg]; exact hmid_le
  · rw [hki, hlj, show (2 * (n : ℝ) - 1 - ((i : ℕ) : ℝ)) - ((j : ℕ) : ℝ) =
      2 * (n : ℝ) - 1 - ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) by ring]; exact hmid_le
  · rw [hki, hlj, show (2 * (n : ℝ) - 1 - ((i : ℕ) : ℝ)) - (2 * (n : ℝ) - 1 - ((j : ℕ) : ℝ)) =
      -(((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) by ring, abs_neg]; exact hsame

private lemma sum_fin_two_mul_fold {n : ℕ} (f : Fin (2 * n) → ℝ) :
    ∑ l : Fin (2 * n), f l =
      ∑ j : Fin n, (f ⟨j.1, by omega⟩ + f ⟨2 * n - 1 - j.1, by omega⟩) := by
  have hpart : (Finset.univ : Finset (Fin (2 * n))) =
      Finset.univ.filter (fun l : Fin (2 * n) ↦ l.1 < n) ∪
        Finset.univ.filter (fun l : Fin (2 * n) ↦ n ≤ l.1) := by ext l; simp [lt_or_ge l.1 n]
  have hdisj : Disjoint (Finset.univ.filter (fun l : Fin (2 * n) ↦ l.1 < n))
      (Finset.univ.filter (fun l : Fin (2 * n) ↦ n ≤ l.1)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (not_lt_of_ge h2) h1
  rw [hpart, Finset.sum_union hdisj, Finset.sum_add_distrib]; congr 1
  · exact Finset.sum_bij (fun l hl ↦ (⟨l.1, (Finset.mem_filter.mp hl).2⟩ : Fin n))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  · exact Finset.sum_bij
      (fun l hl ↦ (⟨2 * n - 1 - l.1, by have := (Finset.mem_filter.mp hl).2; have := l.2; omega⟩ :
        Fin n))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun l₁ _ l₂ _ h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; have := l₁.2; have := l₂.2
        exact Fin.ext (by omega))
      (fun j _ ↦ ⟨⟨2 * n - 1 - j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ ↦ by congr 1; exact Fin.ext (by dsimp; omega))

private lemma schurKernel_le_half (α : ℝ) {n : ℕ} (k l : Fin (2 * n)) :
    (if k = l then (0 : ℝ) else |condWeight α k / condWeight α l - 1| / (2 * cycDist k l)) ≤
      if foldFin k = foldFin l then 0
      else |halfW α (foldFin k) / halfW α (foldFin l) - 1| /
        (2 * |((foldFin k : ℕ) : ℝ) - ((foldFin l : ℕ) : ℝ)|) := by
  split_ifs with hkl hfl hfl
  · exact le_rfl
  · subst hkl; exact absurd rfl hfl
  · rw [condWeight_eq_halfW α k, condWeight_eq_halfW α l, hfl,
      div_self (by rw [← condWeight_eq_halfW α l]; exact (condWeight_pos α l).ne'),
      sub_self, abs_zero, zero_div]
  · rw [condWeight_eq_halfW α k, condWeight_eq_halfW α l]
    have hne : ((foldFin k : ℕ) : ℝ) - ((foldFin l : ℕ) : ℝ) ≠ 0 := fun h0 ↦
      hfl (Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp h0)))
    have : 0 < |((foldFin k : ℕ) : ℝ) - ((foldFin l : ℕ) : ℝ)| := abs_pos.mpr hne
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (by linarith [abs_foldFin_le_cycDist k l])

/-- Uniform partial-sum projection bound on `conditionalBasis α n`:
$\|P_{n,r}\| \le K_\alpha = 5 / (1 - \alpha)$ for $0 < \alpha < 1$, $1 \le n$, and every
$r \in \mathbb{N}$. -/
theorem norm_basisPartialSumProj_conditionalBasis_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    ‖basisPartialSumProj (conditionalBasis α n) r‖ ≤ partialSumBoundConst α := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hK_ge_five : 5 ≤ partialSumBoundConst α := by
    rw [partialSumBoundConst_def, le_div_iff₀ h1α_pos]; nlinarith
  rcases eq_or_ne r 0 with rfl | _
  · rw [basisPartialSumProj_zero, norm_zero]; linarith
  rcases le_or_gt (2 * n) r with hr2n | hr2n
  · have hid : basisPartialSumProj (conditionalBasis α n) r =
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (2 * n))) :=
      clm_eq_of_basis_eq (conditionalBasis α n) fun j ↦ by
        rw [basisPartialSumProj_apply_basis]; simp [lt_of_lt_of_le j.2 hr2n]
    rw [hid]
    have : ‖ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (2 * n)))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    linarith
  · rw [conditionalBasis_eq_map hα0 hα1 hn, basisPartialSumProj_weightedDFT hn]
    let d : Fin (2 * n) → ℂ := fun j ↦ if (j : ℕ) < r then 1 else 0
    let F := (shiftedDFT hn).toLinearIsometry.toContinuousLinearMap
    let Finv := (shiftedDFT hn).symm.toLinearIsometry.toContinuousLinearMap
    let Q := F ∘L (diagCLM d ∘L Finv)
    let W := diagCLM fun k : Fin (2 * n) ↦ (condWeight α k : ℂ)
    let Winv := diagCLM fun k : Fin (2 * n) ↦ ((condWeight α k)⁻¹ : ℂ)
    have hQ_norm : ‖Q‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      simp only [Q, F, Finv, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.norm_map, one_mul]
      have hd_norm : ‖diagCLM d‖ ≤ 1 := norm_diagCLM_le d zero_le_one fun j ↦ by
        dsimp [d]; split_ifs <;> simp
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (by rw [LinearIsometryEquiv.norm_map]; nlinarith [norm_nonneg y])
    let M := W ∘L (Q ∘L Winv) - Q
    let B : Fin (2 * n) → Fin (2 * n) → ℝ := fun k l ↦
      if k = l then 0 else |condWeight α k / condWeight α l - 1| / (2 * cycDist k l)
    have hB0 : ∀ k l, 0 ≤ B k l := fun k l ↦ by
      dsimp [B]; split_ifs with hkl; · exact le_rfl
      · have := one_le_cycDist hkl; positivity
    have hM_entry : ∀ (y : EuclideanSpace ℂ (Fin (2 * n))) (k : Fin (2 * n)),
        ‖M y k‖ ≤ ∑ l : Fin (2 * n), B k l * ‖y l‖ := fun y k ↦ by
      let K : Fin (2 * n) → ℂ := fun l ↦ (2 * n : ℂ)⁻¹ * ∑ j : Fin (2 * n),
        if (j : ℕ) < r then
          Complex.exp (((((j : ℕ) + 1 : ℝ) * (halfAngle k - halfAngle l) : ℝ) : ℂ) * Complex.I)
        else 0
      have hQy : ∀ z : EuclideanSpace ℂ (Fin (2 * n)), Q z k = ∑ l, K l * z l := fun z ↦ by
        change shiftedDFT hn (diagCLM d ((shiftedDFT hn).symm z)) k = _
        rw [shiftedDFT_diagCLM_apply hn]
        refine Finset.sum_congr rfl fun l _ ↦ congrArg (· * z l) (congrArg ((2 * n : ℂ)⁻¹ * ·) ?_)
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp [d]; split_ifs <;> simp
      have hMy : M y k =
          ∑ l, (((condWeight α k / condWeight α l - 1 : ℝ) : ℂ) * K l) * y l := by
        change (W (Q (Winv y))) k - Q y k = _
        simp only [W, Winv, diagCLM_apply]
        rw [hQy (Winv y), hQy y, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by
          simp only [Winv, diagCLM_apply]; push_cast; rw [div_eq_mul_inv]; ring
      rw [hMy]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      dsimp [B]; split_ifs with hkl
      · subst hkl; rw [div_self (condWeight_pos α k).ne', sub_self, abs_zero, zero_mul]
      · exact (mul_le_mul_of_nonneg_left (norm_truncDirichlet_le hn r hr2n.le hkl)
          (abs_nonneg _)).trans_eq (by ring)
    let q : Fin (2 * n) → ℝ := fun k ↦ halfQ (foldFin k)
    have hq_pos : ∀ k, 0 < q k := fun k ↦ halfQ_pos (foldFin k)
    let H : Fin n → Fin n → ℝ := fun i j ↦
      if i = j then 0 else |halfW α i / halfW α j - 1| / |(i : ℝ) - (j : ℝ)|
    have hrow : ∀ k, ∑ l, B k l * q l ≤ (4 / (1 - α)) * q k := fun k ↦ by
      let i := foldFin k
      rw [sum_fin_two_mul_fold]
      have hle : ∑ j : Fin n,
          (B k ⟨j.1, by omega⟩ * q ⟨j.1, by omega⟩ +
            B k ⟨2 * n - 1 - j.1, by omega⟩ * q ⟨2 * n - 1 - j.1, by omega⟩) ≤
          ∑ j : Fin n, H i j * halfQ j := Finset.sum_le_sum fun j _ ↦ by
        have hb1 := mul_le_mul_of_nonneg_right
          (schurKernel_le_half α k ⟨j.1, by omega⟩) (hq_pos ⟨j.1, by omega⟩).le
        have hb2 := mul_le_mul_of_nonneg_right
          (schurKernel_le_half α k ⟨2 * n - 1 - j.1, by omega⟩)
          (hq_pos ⟨2 * n - 1 - j.1, by omega⟩).le
        dsimp only [B, q] at hb1 hb2 ⊢
        rw [foldFin_left j] at hb1 ⊢; rw [foldFin_right j] at hb2 ⊢
        refine (add_le_add hb1 hb2).trans_eq ?_
        dsimp [H]; split_ifs <;> ring
      have hfilt : ∑ j : Fin n, H i j * halfQ j =
          ∑ j ∈ Finset.univ.filter (· ≠ i),
            |halfW α i / halfW α j - 1| / |(i : ℝ) - (j : ℝ)| * halfQ j := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i = j
        · subst hij; simp [H]
        · have hj_ne : j ≠ i := Ne.symm hij; simp [H, hij, hj_ne]
      exact hle.trans (hfilt.le.trans (sum_halfKernel_le hα0 hα1 i))
    have hcol : ∀ l, ∑ k, B k l * q k ≤ (4 / (1 - α)) * q l := fun l ↦ by
      let j := foldFin l
      rw [sum_fin_two_mul_fold]
      have hle : ∑ i : Fin n,
          (B ⟨i.1, by omega⟩ l * q ⟨i.1, by omega⟩ +
            B ⟨2 * n - 1 - i.1, by omega⟩ l * q ⟨2 * n - 1 - i.1, by omega⟩) ≤
          ∑ i : Fin n, H i j * halfQ i := Finset.sum_le_sum fun i _ ↦ by
        have hb1 := mul_le_mul_of_nonneg_right
          (schurKernel_le_half α ⟨i.1, by omega⟩ l) (hq_pos ⟨i.1, by omega⟩).le
        have hb2 := mul_le_mul_of_nonneg_right
          (schurKernel_le_half α ⟨2 * n - 1 - i.1, by omega⟩ l)
          (hq_pos ⟨2 * n - 1 - i.1, by omega⟩).le
        dsimp only [B, q] at hb1 hb2 ⊢
        rw [foldFin_left i] at hb1 ⊢; rw [foldFin_right i] at hb2 ⊢
        refine (add_le_add hb1 hb2).trans_eq ?_
        dsimp [H]; split_ifs <;> ring
      let p := revFin j
      have hrev_sum : ∑ i : Fin n, H i j * halfQ i =
          ∑ m ∈ Finset.univ.filter (· ≠ p),
            |halfW α p / halfW α m - 1| / |(p : ℝ) - (m : ℝ)| * halfQ m := by
        rw [Finset.sum_filter]
        refine Finset.sum_bij (fun i _ ↦ revFin i) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ by simpa [revFin_involutive] using congrArg revFin h)
          (fun m _ ↦ ⟨revFin m, Finset.mem_univ _, revFin_involutive m⟩) fun i _ ↦ ?_
        by_cases hij : i = j
        · subst hij; simp [H, p]
        · have hp_ne : revFin i ≠ p := fun h ↦ hij (by
            have := congrArg revFin h; dsimp [p] at this
            rwa [revFin_involutive, revFin_involutive] at this)
          simp only [H, hij, ite_false, hp_ne, ne_eq, not_false_eq_true, ite_true]
          have hj_eq : j = revFin p := (revFin_involutive j).symm
          have hi_eq : i = revFin (revFin i) := (revFin_involutive i).symm
          have hrat : halfW α i / halfW α j = halfW α p / halfW α (revFin i) := by
            conv_lhs => rw [hi_eq, hj_eq]
            rw [halfW_revFin α (revFin i), halfW_revFin α p]
            have hp_pos : 0 < halfW α p :=
              Real.rpow_pos_of_pos (div_pos (halfB_pos p) (halfA_pos p)) _
            have hm_pos : 0 < halfW α (revFin i) :=
              Real.rpow_pos_of_pos (div_pos (halfB_pos _) (halfA_pos _)) _
            field_simp [hp_pos.ne', hm_pos.ne']
          have hdist : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| =
              |((p : ℕ) : ℝ) - ((revFin i : ℕ) : ℝ)| := by
            conv_lhs => rw [hi_eq, hj_eq]
            change |((n - 1 - (revFin i).1 : ℕ) : ℝ) - ((n - 1 - p.1 : ℕ) : ℝ)| =
              |((p : ℕ) : ℝ) - ((revFin i : ℕ) : ℝ)|
            rw [Nat.cast_sub (by omega : (revFin i).1 ≤ n - 1),
              Nat.cast_sub (by omega : p.1 ≤ n - 1), Nat.cast_sub hn, Nat.cast_one]
            congr 1; ring
          have hqe : halfQ i = halfQ (revFin i) := by conv_lhs => rw [hi_eq]; exact halfQ_revFin _
          rw [hrat, hdist, hqe]
      exact hle.trans (hrev_sum.le.trans
        ((sum_halfKernel_le hα0 hα1 p).trans_eq (by dsimp [q, p]; rw [halfQ_revFin])))
    have hM_norm : ‖M‖ ≤ 4 / (1 - α) :=
      schur_opNorm_le M B hB0 q hq_pos (by positivity) hM_entry hrow hcol
    have hdecomp : W ∘L (F ∘L (diagCLM d ∘L (Finv ∘L Winv))) = Q + M := by
      have hassoc : W ∘L (F ∘L (diagCLM d ∘L (Finv ∘L Winv))) = W ∘L (Q ∘L Winv) := by ext1; rfl
      rw [hassoc]; dsimp [M]; abel
    rw [hdecomp]
    have h1_le : (1 : ℝ) ≤ 1 / (1 - α) := (le_div_iff₀ h1α_pos).mpr (by linarith)
    calc ‖Q + M‖ ≤ ‖Q‖ + ‖M‖ := norm_add_le Q M
      _ ≤ 1 + 4 / (1 - α) := add_le_add hQ_norm hM_norm
      _ ≤ 1 / (1 - α) + 4 / (1 - α) := by gcongr
      _ = partialSumBoundConst α := by rw [partialSumBoundConst_def]; ring

/-- Existential package of the three conditional-basis norm bounds on
`EuclideanSpace ℂ (Fin (2 * n))` for $0 < \alpha < 1$ and $1 \le n$: uniform partial-sum
projection bound, general diagonal multiplier upper bound, and alternating-sign multiplier lower
bound. -/
theorem exists_conditionalBasis_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ b : Module.Basis (Fin (2 * n)) ℂ (EuclideanSpace ℂ (Fin (2 * n))),
      (∀ r : ℕ, 1 ≤ r → r ≤ 2 * n →
        ‖basisPartialSumProj b r‖ ≤ partialSumBoundConst α) ∧
      (∀ a : Fin (2 * n) → ℂ,
        ‖basisDiagMultiplier b a‖ ≤ 4 * (n : ℝ) ^ α * ⨆ j : Fin (2 * n), ‖a j‖) ∧
      (1 / 2 : ℝ) * (n : ℝ) ^ α ≤ ‖basisAltMultiplier b‖ :=
  ⟨conditionalBasis α n,
    fun r _ _ ↦ norm_basisPartialSumProj_conditionalBasis_le hα0 hα1 hn r,
    norm_basisDiagMultiplier_conditionalBasis_le hα0 hα1 hn,
    norm_basisAltMultiplier_conditionalBasis_ge hα0 hα1 hn⟩

end Papers.arxiv_2609_29679
