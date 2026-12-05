module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. G. Patel, "A Class of algebras admitting
   infinitely many norm topologies", arXiv:2602.16404, https://arxiv.org/abs/2602.16404v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2602_16404.CodimensionDSAP

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Continuous Functions on $\mathbb{R}$ and Operator Algebra Uniqueness

This module formalizes the Section 1 and Section 2 benchmark algebras from J. G. Patel,
*A Class of algebras admitting infinitely many norm topologies* (`arXiv:2602.16404v1`), in Lean with
standard axioms:

* Absence of any algebra norm on $C(\mathbb{R}, \mathbb{C})$
  (`isEmpty_nonUnitalAlgebraNorm_continuousMap_real` and `isEmpty_algebraNorm_continuousMap_real`),
  together with the infinite-codimensional zero-norm witness `ZeroNormInfCodimAlgebra` verifying
  sharpness of the nonemptiness hypothesis in finite-norm-class results.
* Topological uniqueness of every algebra norm on the bounded operator algebra
  $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$ (`sameTopology_ofNormedSpace_hilbertOp`,
  `subsingleton_algebraNormClass_hilbertOp`, and `unique_algebraNormClass_hilbertOp`).

## Main declarations

* `Papers.arxiv_2602_16404.isEmpty_nonUnitalAlgebraNorm_continuousMap_real` and
  `Papers.arxiv_2602_16404.isEmpty_algebraNorm_continuousMap_real`: $C(\mathbb{R}, \mathbb{C})$
  admits no submultiplicative algebra norm.
* `Papers.arxiv_2602_16404.ZeroNormInfCodimAlgebra`: infinite-dimensional complex algebra
  $C(\mathbb{R}, \mathbb{C}) \times c_{00}$ with multiplication $(f, u)(g, v) = (fg, 0)$ having
  no algebra norm, finitely many (zero) norm equivalence classes, no maximum or minimum norm, and
  infinite codimension of its square submodule.
* `Papers.arxiv_2602_16404.HilbertSeq` and `Papers.arxiv_2602_16404.HilbertOp`:
  $\ell^2(\mathbb{N}, \mathbb{C})$ and $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$.
* `Papers.arxiv_2602_16404.sameTopology_ofNormedSpace_hilbertOp` and
  `Papers.arxiv_2602_16404.subsingleton_algebraNormClass_hilbertOp`: every submultiplicative
  algebra norm on `HilbertOp` induces the operator-norm topology.

## Source correspondence

* Section 1 (tripartite classification, $C(\mathbb{R})$ has no algebra norm):
  `isEmpty_nonUnitalAlgebraNorm_continuousMap_real`, `isEmpty_algebraNorm_continuousMap_real`.
* Section 1 & Section 2, Theorem 2.7 (sharpness of `Nonempty (NonUnitalAlgebraNorm ℂ A)`):
  `ZeroNormInfCodimAlgebra`, `isEmpty_nonUnitalAlgebraNorm_zeroNormInfCodimAlgebra`,
  `not_module_finite_quotient_squareSubmodule_zeroNormInfCodimAlgebra`.
* Section 1 (tripartite classification, $B(H)$ has a unique algebra norm):
  `sameTopology_ofNormedSpace_hilbertOp`, `subsingleton_algebraNormClass_hilbertOp`,
  `unique_algebraNormClass_hilbertOp`.

## Formalization Notes

* In Section 2, Theorem 2.7, the implicit nonemptiness assumption
  `Nonempty (NonUnitalAlgebraNorm ℂ A)` is required for parts (i) and (iii), as shown by
  `ZeroNormInfCodimAlgebra`. See `README.md#formalization-notes`.
-/

public section

open Filter Function Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2602_16404

/-! ### Continuous functions on $\mathbb{R}$ and the zero-norm sharpness witness -/

section ContinuousMapReal

/-- Real bump function centered at `3 * n` with plateau `1` on `[3n - 1/2, 3n + 1/2]` and support
inside `(3n - 1, 3n + 1)`. -/
private noncomputable def bumpReal (n : ℕ) : C(ℝ, ℝ) :=
  ⟨fun x : ℝ ↦ max 0 (min 1 (2 - 2 * |x - 3 * (n : ℝ)|)), by fun_prop⟩

private theorem bumpReal_apply (n : ℕ) (x : ℝ) :
    bumpReal n x = max 0 (min 1 (2 - 2 * |x - 3 * (n : ℝ)|)) :=
  rfl

private theorem bumpReal_eq_one_of_abs_le {n : ℕ} {x : ℝ}
    (hx : |x - 3 * (n : ℝ)| ≤ (1 : ℝ) / 2) : bumpReal n x = 1 := by
  rw [bumpReal_apply]
  have h1 : (1 : ℝ) ≤ 2 - 2 * |x - 3 * (n : ℝ)| := by linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private theorem bumpReal_eq_zero_of_one_le_abs {n : ℕ} {x : ℝ}
    (hx : (1 : ℝ) ≤ |x - 3 * (n : ℝ)|) : bumpReal n x = 0 := by
  rw [bumpReal_apply]
  have h0 : 2 - 2 * |x - 3 * (n : ℝ)| ≤ 0 := by linarith
  have hmin : min 1 (2 - 2 * |x - 3 * (n : ℝ)|) ≤ 0 := (min_le_right 1 _).trans h0
  exact max_eq_left hmin

/-- Real tent function centered at `3 * n`, supported in `[3n - 1/2, 3n + 1/2]` and taking value
`1` at `3 * n`. -/
private noncomputable def tentReal (n : ℕ) : C(ℝ, ℝ) :=
  ⟨fun x : ℝ ↦ max 0 (1 - 2 * |x - 3 * (n : ℝ)|), by fun_prop⟩

private theorem tentReal_apply (n : ℕ) (x : ℝ) :
    tentReal n x = max 0 (1 - 2 * |x - 3 * (n : ℝ)|) :=
  rfl

private theorem tentReal_center (n : ℕ) : tentReal n (3 * (n : ℝ)) = 1 := by
  rw [tentReal_apply, sub_self, abs_zero, mul_zero, sub_zero, max_eq_right zero_le_one]

private theorem tentReal_eq_zero_of_half_le_abs {n : ℕ} {x : ℝ}
    (hx : (1 : ℝ) / 2 ≤ |x - 3 * (n : ℝ)|) : tentReal n x = 0 := by
  rw [tentReal_apply]
  have h0 : 1 - 2 * |x - 3 * (n : ℝ)| ≤ 0 := by linarith
  exact max_eq_left h0

/-- Complex-valued tent function centered at `3 * n`. -/
private noncomputable def tentComplex (n : ℕ) : C(ℝ, ℂ) :=
  ⟨fun x : ℝ ↦ ((tentReal n x : ℝ) : ℂ), Complex.continuous_ofReal.comp (tentReal n).continuous⟩

private theorem tentComplex_ne_zero (n : ℕ) : tentComplex n ≠ 0 := by
  intro h0
  have hval : tentComplex n (3 * (n : ℝ)) = 0 := by
    rw [h0]
    rfl
  change ((tentReal n (3 * (n : ℝ)) : ℝ) : ℂ) = 0 at hval
  rw [tentReal_center, Complex.ofReal_one] at hval
  exact one_ne_zero hval

private theorem bumpReal_eq_zero_on_ball {x : ℝ} {n : ℕ}
    (hx : (3 : ℝ) / 2 ≤ |x - 3 * (n : ℝ)|) :
    ∀ y ∈ Metric.ball x ((1 : ℝ) / 2), bumpReal n y = 0 := by
  intro y hy
  have hyx : |y - x| < (1 : ℝ) / 2 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hy
  have htri : |x - 3 * (n : ℝ)| ≤ |y - 3 * (n : ℝ)| + |y - x| := by
    have hEq : x - 3 * (n : ℝ) = (y - 3 * (n : ℝ)) - (y - x) := by ring
    calc
      |x - 3 * (n : ℝ)| = |(y - 3 * (n : ℝ)) - (y - x)| := by rw [hEq]
      _ ≤ |y - 3 * (n : ℝ)| + |y - x| := abs_sub _ _
  have h1 : (1 : ℝ) ≤ |y - 3 * (n : ℝ)| := by linarith
  exact bumpReal_eq_zero_of_one_le_abs h1

private theorem exists_nat_unique_bump_ball (x : ℝ) :
    ∃ s : Finset ℕ, ∀ y ∈ Metric.ball x ((1 : ℝ) / 2), ∀ n ∉ s, bumpReal n y = 0 := by
  rcases exists_nat_gt (|x| + 3) with ⟨N, hN⟩
  refine ⟨Finset.range N, fun y hy n hn ↦ ?_⟩
  have hNn : N ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
  have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
  have hxn : (3 : ℝ) / 2 ≤ |x - 3 * (n : ℝ)| := by
    have hlow : 3 * (n : ℝ) - |x| ≤ |x - 3 * (n : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (3 * (n : ℝ)) x
      rw [abs_sub_comm] at this
      have h3n : |3 * (n : ℝ)| = 3 * (n : ℝ) := abs_of_nonneg (by positivity)
      linarith
    linarith [abs_nonneg x]
  exact bumpReal_eq_zero_on_ball hxn y hy

/-- Continuous complex function taking constant value `n` on `[3n - 1/2, 3n + 1/2]` for every
`n : ℕ`. -/
private noncomputable def scaledBumpSum : C(ℝ, ℂ) where
  toFun x := ∑' n : ℕ, (n : ℂ) * ((bumpReal n x : ℝ) : ℂ)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases exists_nat_unique_bump_ball x with ⟨s, hs⟩
    have hev : (fun y : ℝ ↦ ∑' n : ℕ, (n : ℂ) * ((bumpReal n y : ℝ) : ℂ)) =ᶠ[𝓝 x]
        fun y : ℝ ↦ ∑ n ∈ s, (n : ℂ) * ((bumpReal n y : ℝ) : ℂ) := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball x ((1 : ℝ) / 2), Metric.ball_mem_nhds x (by norm_num), fun y hy ↦ ?_⟩
      refine tsum_eq_sum fun n hn ↦ ?_
      rw [hs y hy n hn, Complex.ofReal_zero, mul_zero]
    have hcont : Continuous fun y : ℝ ↦ ∑ n ∈ s, (n : ℂ) * ((bumpReal n y : ℝ) : ℂ) := by
      refine continuous_finsetSum s fun n _ ↦ ?_
      exact continuous_const.mul (Complex.continuous_ofReal.comp (bumpReal n).continuous)
    exact hcont.continuousAt.congr_of_eventuallyEq hev

private theorem scaledBumpSum_mul_tentComplex (n : ℕ) :
    scaledBumpSum * tentComplex n = (n : ℂ) • tentComplex n := by
  ext x
  change (∑' m : ℕ, (m : ℂ) * ((bumpReal m x : ℝ) : ℂ)) * ((tentReal n x : ℝ) : ℂ) =
    (n : ℂ) * ((tentReal n x : ℝ) : ℂ)
  by_cases hx : |x - 3 * (n : ℝ)| ≤ (1 : ℝ) / 2
  · have hsum : (∑' m : ℕ, (m : ℂ) * ((bumpReal m x : ℝ) : ℂ)) = (n : ℂ) := by
      rw [tsum_eq_single n]
      · rw [bumpReal_eq_one_of_abs_le hx, Complex.ofReal_one, mul_one]
      · intro m hmn
        have hdiff : (3 : ℝ) ≤ |(3 * (n : ℝ)) - 3 * (m : ℝ)| := by
          have hnm : (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
            have hne : n ≠ m := hmn.symm
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
              rw [abs_of_neg (by linarith)]
              linarith
            · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
              rw [abs_of_pos (by linarith)]
              linarith
          have heq : (3 * (n : ℝ)) - 3 * (m : ℝ) = 3 * ((n : ℝ) - (m : ℝ)) := by ring
          rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          linarith
        have htri : |(3 * (n : ℝ)) - 3 * (m : ℝ)| ≤
            |x - 3 * (n : ℝ)| + |x - 3 * (m : ℝ)| := by
          have heq : (3 * (n : ℝ)) - 3 * (m : ℝ) =
              (x - 3 * (m : ℝ)) - (x - 3 * (n : ℝ)) := by ring
          rw [heq, add_comm]
          exact abs_sub _ _
        have hxm : (1 : ℝ) ≤ |x - 3 * (m : ℝ)| := by linarith
        rw [bumpReal_eq_zero_of_one_le_abs hxm, Complex.ofReal_zero, mul_zero]
    rw [hsum]
  · have hx' : (1 : ℝ) / 2 ≤ |x - 3 * (n : ℝ)| := le_of_not_ge hx
    rw [tentReal_eq_zero_of_half_le_abs hx', Complex.ofReal_zero, mul_zero, mul_zero]

/-- The algebra $C(\mathbb{R}, \mathbb{C})$ of all continuous complex-valued functions on
$\mathbb{R}$ admits no submultiplicative non-unital algebra norm over $\mathbb{C}$. -/
theorem isEmpty_nonUnitalAlgebraNorm_continuousMap_real :
    IsEmpty (NonUnitalAlgebraNorm ℂ C(ℝ, ℂ)) := by
  refine ⟨fun p ↦ ?_⟩
  rcases exists_nat_gt (p scaledBumpSum) with ⟨n, hn⟩
  have he_pos : 0 < p (tentComplex n) := (p.apply_pos_iff).mpr (tentComplex_ne_zero n)
  have hmul : (n : ℝ) * p (tentComplex n) ≤ p scaledBumpSum * p (tentComplex n) := by
    calc
      (n : ℝ) * p (tentComplex n) = ‖(n : ℂ)‖ * p (tentComplex n) := by
        rw [Complex.norm_natCast]
      _ = p ((n : ℂ) • tentComplex n) := (p.map_smul_eq_mul (n : ℂ) (tentComplex n)).symm
      _ = p (scaledBumpSum * tentComplex n) := by rw [scaledBumpSum_mul_tentComplex n]
      _ ≤ p scaledBumpSum * p (tentComplex n) := p.map_mul_le_mul _ _
  have hle : (n : ℝ) ≤ p scaledBumpSum := le_of_mul_le_mul_right hmul he_pos
  linarith

/-- The unital algebra $C(\mathbb{R}, \mathbb{C})$ admits no unital algebra norm `AlgebraNorm ℂ
C(ℝ, ℂ)`. -/
theorem isEmpty_algebraNorm_continuousMap_real :
    IsEmpty (AlgebraNorm ℂ C(ℝ, ℂ)) :=
  have _ : IsEmpty (NonUnitalAlgebraNorm ℂ C(ℝ, ℂ)) :=
    isEmpty_nonUnitalAlgebraNorm_continuousMap_real
  (NonUnitalAlgebraNorm.equivAlgebraNorm ℂ C(ℝ, ℂ)).symm.isEmpty

/-- The infinite-dimensional complex algebra $C(\mathbb{R}, \mathbb{C}) \times (\mathbb{N} \to_0
\mathbb{C})$ with coordinatewise vector-space structure and multiplication $(f, u)(g, v) =
(fg, 0)$. It admits no algebra norm while having infinite codimension of $\mathcal{A}^2$, serving
as a sharpness witness for the nonemptiness hypothesis of finite-norm-class results. -/
@[ext]
structure ZeroNormInfCodimAlgebra where
  /-- The continuous function coordinate in $C(\mathbb{R}, \mathbb{C})$. -/
  fst : C(ℝ, ℂ)
  /-- The finitely supported sequence coordinate in $\mathbb{N} \to_0 \mathbb{C}$. -/
  snd : ℕ →₀ ℂ

namespace ZeroNormInfCodimAlgebra

/-- Auxiliary `AddCommGroup` structure on `ZeroNormInfCodimAlgebra` (defined as a non-instance
`abbrev` so `instNonUnitalCommRing` provides the unique instance path). -/
noncomputable abbrev addCommGroupAux : AddCommGroup ZeroNormInfCodimAlgebra where
  zero := ⟨0, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc x y z := by
    exact ZeroNormInfCodimAlgebra.ext (add_assoc x.fst y.fst z.fst) (add_assoc x.snd y.snd z.snd)
  zero_add x := by exact ZeroNormInfCodimAlgebra.ext (zero_add x.fst) (zero_add x.snd)
  add_zero x := by exact ZeroNormInfCodimAlgebra.ext (add_zero x.fst) (add_zero x.snd)
  nsmul_zero x := by exact ZeroNormInfCodimAlgebra.ext (zero_smul ℕ x.fst) (zero_smul ℕ x.snd)
  nsmul_succ n x := by
    exact ZeroNormInfCodimAlgebra.ext (succ_nsmul x.fst n) (succ_nsmul x.snd n)
  neg_add_cancel x := by
    exact ZeroNormInfCodimAlgebra.ext (neg_add_cancel x.fst) (neg_add_cancel x.snd)
  zsmul_zero' x := by exact ZeroNormInfCodimAlgebra.ext (zero_smul ℤ x.fst) (zero_smul ℤ x.snd)
  zsmul_succ' n x := by
    exact ZeroNormInfCodimAlgebra.ext
      (SubNegMonoid.zsmul_succ' n x.fst) (SubNegMonoid.zsmul_succ' n x.snd)
  zsmul_neg' n x := by
    exact ZeroNormInfCodimAlgebra.ext
      (SubNegMonoid.zsmul_neg' n x.fst) (SubNegMonoid.zsmul_neg' n x.snd)
  sub_eq_add_neg x y := by
    exact ZeroNormInfCodimAlgebra.ext (sub_eq_add_neg x.fst y.fst) (sub_eq_add_neg x.snd y.snd)
  add_comm x y := by exact ZeroNormInfCodimAlgebra.ext (add_comm x.fst y.fst) (add_comm x.snd y.snd)

noncomputable instance instNonUnitalCommRing : NonUnitalCommRing ZeroNormInfCodimAlgebra where
  __ := addCommGroupAux
  mul x y := ⟨x.fst * y.fst, 0⟩
  left_distrib x y z := by
    exact ZeroNormInfCodimAlgebra.ext (mul_add x.fst y.fst z.fst) (add_zero (0 : ℕ →₀ ℂ)).symm
  right_distrib x y z := by
    exact ZeroNormInfCodimAlgebra.ext (add_mul x.fst y.fst z.fst) (add_zero (0 : ℕ →₀ ℂ)).symm
  zero_mul x := by exact ZeroNormInfCodimAlgebra.ext (zero_mul x.fst) rfl
  mul_zero x := by exact ZeroNormInfCodimAlgebra.ext (mul_zero x.fst) rfl
  mul_assoc x y z := by exact ZeroNormInfCodimAlgebra.ext (mul_assoc x.fst y.fst z.fst) rfl
  mul_comm x y := by exact ZeroNormInfCodimAlgebra.ext (mul_comm x.fst y.fst) rfl

noncomputable instance instModule : Module ℂ ZeroNormInfCodimAlgebra where
  smul c x := ⟨c • x.fst, c • x.snd⟩
  one_smul x := by
    refine ZeroNormInfCodimAlgebra.ext ?_ ?_
    · exact one_smul ℂ x.fst
    · exact one_smul ℂ x.snd
  mul_smul c d x := by
    refine ZeroNormInfCodimAlgebra.ext ?_ ?_
    · exact mul_smul c d x.fst
    · exact mul_smul c d x.snd
  smul_zero c := by
    refine ZeroNormInfCodimAlgebra.ext ?_ ?_
    · exact smul_zero (A := C(ℝ, ℂ)) c
    · exact smul_zero (A := ℕ →₀ ℂ) c
  smul_add c x y := by
    refine ZeroNormInfCodimAlgebra.ext ?_ ?_
    · exact smul_add c x.fst y.fst
    · exact smul_add c x.snd y.snd
  add_smul c d x := by
    refine ZeroNormInfCodimAlgebra.ext ?_ ?_
    · exact add_smul c d x.fst
    · exact add_smul c d x.snd
  zero_smul x := by
    refine ZeroNormInfCodimAlgebra.ext ?_ ?_
    · change (0 : ℂ) • x.fst = 0
      exact zero_smul ℂ x.fst
    · change (0 : ℂ) • x.snd = 0
      exact zero_smul ℂ x.snd

@[simp, grind =] theorem fst_zero : (0 : ZeroNormInfCodimAlgebra).fst = 0 := rfl
@[simp, grind =] theorem snd_zero : (0 : ZeroNormInfCodimAlgebra).snd = 0 := rfl
@[simp, grind =] theorem fst_add (x y : ZeroNormInfCodimAlgebra) :
    (x + y).fst = x.fst + y.fst := rfl
@[simp, grind =] theorem snd_add (x y : ZeroNormInfCodimAlgebra) :
    (x + y).snd = x.snd + y.snd := rfl
@[simp, grind =] theorem fst_neg (x : ZeroNormInfCodimAlgebra) : (-x).fst = -x.fst := rfl
@[simp, grind =] theorem snd_neg (x : ZeroNormInfCodimAlgebra) : (-x).snd = -x.snd := rfl
@[simp, grind =] theorem fst_sub (x y : ZeroNormInfCodimAlgebra) :
    (x - y).fst = x.fst - y.fst := rfl
@[simp, grind =] theorem snd_sub (x y : ZeroNormInfCodimAlgebra) :
    (x - y).snd = x.snd - y.snd := rfl
@[simp, grind =] theorem fst_smul (c : ℂ) (x : ZeroNormInfCodimAlgebra) :
    (c • x).fst = c • x.fst := rfl
@[simp, grind =] theorem snd_smul (c : ℂ) (x : ZeroNormInfCodimAlgebra) :
    (c • x).snd = c • x.snd := rfl
@[simp, grind =] theorem fst_mul (x y : ZeroNormInfCodimAlgebra) :
    (x * y).fst = x.fst * y.fst := rfl
@[simp, grind =] theorem snd_mul (x y : ZeroNormInfCodimAlgebra) :
    (x * y).snd = 0 := rfl

noncomputable instance instIsScalarTower :
    IsScalarTower ℂ ZeroNormInfCodimAlgebra ZeroNormInfCodimAlgebra where
  smul_assoc c x y := by
    apply ZeroNormInfCodimAlgebra.ext
    · exact smul_mul_assoc c x.fst y.fst
    · simp

noncomputable instance instSMulCommClass :
    SMulCommClass ℂ ZeroNormInfCodimAlgebra ZeroNormInfCodimAlgebra where
  smul_comm c x y := by
    apply ZeroNormInfCodimAlgebra.ext
    · exact mul_smul_comm c x.fst y.fst |>.symm
    · simp

end ZeroNormInfCodimAlgebra

/-- `ZeroNormInfCodimAlgebra` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_zeroNormInfCodimAlgebra :
    ¬ FiniteDimensional ℂ ZeroNormInfCodimAlgebra := by
  intro _
  let incl : (ℕ →₀ ℂ) →ₗ[ℂ] ZeroNormInfCodimAlgebra :=
    { toFun u := ⟨0, u⟩
      map_add' u v := by ext <;> simp
      map_smul' c u := by ext <;> simp }
  have hinj : Injective incl := fun u v huv ↦ congrArg ZeroNormInfCodimAlgebra.snd huv
  have _ : Module.Finite ℂ (ℕ →₀ ℂ) := Module.Finite.of_injective incl hinj
  let b := Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)
  let _ : Fintype ℕ := FiniteDimensional.fintypeBasisIndex b
  exact Infinite.not_finite (inferInstance : Finite ℕ)

/-- `ZeroNormInfCodimAlgebra` admits no submultiplicative algebra norm over `ℂ`. -/
theorem isEmpty_nonUnitalAlgebraNorm_zeroNormInfCodimAlgebra :
    IsEmpty (NonUnitalAlgebraNorm ℂ ZeroNormInfCodimAlgebra) := by
  refine ⟨fun q ↦ ?_⟩
  let p : NonUnitalAlgebraNorm ℂ C(ℝ, ℂ) :=
    { toFun f := q ⟨f, 0⟩
      map_zero' := by
        rw [show (⟨0, 0⟩ : ZeroNormInfCodimAlgebra) = 0 by ext <;> rfl, q.map_zero]
      add_le' f g := by
        rw [show (⟨f + g, 0⟩ : ZeroNormInfCodimAlgebra) = ⟨f, 0⟩ + ⟨g, 0⟩ by ext <;> simp]
        exact q.map_add_le_add ⟨f, 0⟩ ⟨g, 0⟩
      neg' f := by
        rw [show (⟨-f, 0⟩ : ZeroNormInfCodimAlgebra) = -⟨f, 0⟩ by ext <;> simp]
        exact q.map_neg_eq_map ⟨f, 0⟩
      mul_le' f g := by
        rw [show (⟨f * g, 0⟩ : ZeroNormInfCodimAlgebra) = ⟨f, 0⟩ * ⟨g, 0⟩ by ext <;> simp]
        exact q.map_mul_le_mul ⟨f, 0⟩ ⟨g, 0⟩
      eq_zero_of_map_eq_zero' f h := by
        have h0 : (⟨f, 0⟩ : ZeroNormInfCodimAlgebra) = 0 := q.eq_zero_of_map_eq_zero h
        simpa using congrArg ZeroNormInfCodimAlgebra.fst h0
      smul' c f := by
        rw [show (⟨c • f, 0⟩ : ZeroNormInfCodimAlgebra) = c • ⟨f, 0⟩ by ext <;> simp]
        exact q.map_smul_eq_mul c ⟨f, 0⟩ }
  exact isEmpty_nonUnitalAlgebraNorm_continuousMap_real.elim p

/-- Since `NonUnitalAlgebraNorm ℂ ZeroNormInfCodimAlgebra` is empty, its quotient `AlgebraNormClass`
is empty and therefore `Finite`. -/
theorem finite_algebraNormClass_zeroNormInfCodimAlgebra :
    Finite (AlgebraNormClass ℂ ZeroNormInfCodimAlgebra) := by
  refine @Finite.of_subsingleton _ ⟨fun c₁ c₂ ↦ ?_⟩
  exfalso
  exact isEmpty_nonUnitalAlgebraNorm_zeroNormInfCodimAlgebra.false
    (NonUnitalAlgebraNorm.exists_rep_toClass c₁).choose

/-- `ZeroNormInfCodimAlgebra` has no maximum algebra norm. -/
theorem not_exists_isMaximumAlgebraNorm_zeroNormInfCodimAlgebra :
    ¬ ∃ p : NonUnitalAlgebraNorm ℂ ZeroNormInfCodimAlgebra, IsMaximumAlgebraNorm p :=
  fun ⟨p, _⟩ ↦ isEmpty_nonUnitalAlgebraNorm_zeroNormInfCodimAlgebra.elim p

/-- `ZeroNormInfCodimAlgebra` has no minimum algebra norm. -/
theorem not_exists_isMinimumAlgebraNorm_zeroNormInfCodimAlgebra :
    ¬ ∃ p : NonUnitalAlgebraNorm ℂ ZeroNormInfCodimAlgebra, IsMinimumAlgebraNorm p :=
  fun ⟨p, _⟩ ↦ isEmpty_nonUnitalAlgebraNorm_zeroNormInfCodimAlgebra.elim p

/-- The square submodule of `ZeroNormInfCodimAlgebra` has infinite codimension, showing that
finite norm-class count implies finite codimension only when at least one algebra norm exists. -/
theorem not_module_finite_quotient_squareSubmodule_zeroNormInfCodimAlgebra :
    ¬ Module.Finite ℂ
      (ZeroNormInfCodimAlgebra ⧸ squareSubmodule ℂ ZeroNormInfCodimAlgebra) := by
  intro _
  let S := squareSubmodule ℂ ZeroNormInfCodimAlgebra
  let sndMap : ZeroNormInfCodimAlgebra →ₗ[ℂ] (ℕ →₀ ℂ) :=
    { toFun x := x.snd
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hker : S ≤ LinearMap.ker sndMap := by
    rw [squareSubmodule_le_ker_iff]
    intro _ _
    rfl
  let lift : (ZeroNormInfCodimAlgebra ⧸ S) →ₗ[ℂ] (ℕ →₀ ℂ) := S.liftQ sndMap hker
  have hsurj : Surjective lift := fun u ↦ ⟨S.mkQ ⟨0, u⟩, rfl⟩
  have _ : Module.Finite ℂ (ℕ →₀ ℂ) := Module.Finite.of_surjective lift hsurj
  let b := Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)
  let _ : Fintype ℕ := FiniteDimensional.fintypeBasisIndex b
  exact Infinite.not_finite (inferInstance : Finite ℕ)

end ContinuousMapReal

/-! ### Uniqueness of the algebra norm topology on $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$ -/

section HilbertOperatorUniqueness

/-- The standard separable complex Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$. -/
abbrev HilbertSeq : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- The Banach algebra $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$ of bounded linear operators
on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
abbrev HilbertOp : Type := HilbertSeq →L[ℂ] HilbertSeq

/-- `HilbertSeq` is infinite-dimensional over `ℂ`. -/
private theorem not_finiteDimensional_hilbertSeq : ¬ FiniteDimensional ℂ HilbertSeq := by
  intro _
  let e : ℕ → HilbertSeq := fun n ↦ lp.single 2 n (1 : ℂ)
  have hli : LinearIndependent ℂ e := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have heval : (∑ j ∈ s, c j • e j) i = 0 := by
      rw [hc]
      rfl
    have hsum : ∀ t : Finset ℕ, (∑ j ∈ t, c j • e j) i =
        ∑ j ∈ t, c j * Pi.single (M := fun _ : ℕ ↦ ℂ) j (1 : ℂ) i := by
      intro t
      classical
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
        rfl
    rw [hsum s, Finset.sum_eq_single i] at heval
    · simpa using heval
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji.symm, mul_zero]
    · intro hi_not
      exact absurd hi hi_not
  let b := Module.Basis.sumExtend hli
  let _ : Fintype (ℕ ⊕ Module.Basis.sumExtendIndex hli) := FiniteDimensional.fintypeBasisIndex b
  have hfin : Finite ℕ :=
    Finite.of_injective (Sum.inl : ℕ → ℕ ⊕ Module.Basis.sumExtendIndex hli) Sum.inl_injective
  exact Infinite.not_finite hfin

private noncomputable def basisZero : HilbertSeq := lp.single 2 0 (1 : ℂ)

private theorem norm_basisZero : ‖basisZero‖ = 1 := by
  rw [basisZero, lp.norm_single (by simp), norm_one]

private theorem basisZero_ne_zero : basisZero ≠ 0 := by
  intro h0
  have h1 := norm_basisZero
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- Rank-one operator $u \mapsto u_0 \, x$ on `HilbertSeq`. -/
private noncomputable def rankOneLeft (x : HilbertSeq) : HilbertOp :=
  LinearMap.mkContinuous
    { toFun u := (u 0) • x
      map_add' u v := by
        rw [lp.coeFn_add, Pi.add_apply, add_smul]
      map_smul' c u := by
        rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul] }
    ‖x‖
    fun u ↦ by
      change ‖(u 0) • x‖ ≤ ‖x‖ * ‖u‖
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp) u 0) (norm_nonneg x)

@[simp]
private theorem rankOneLeft_apply (x u : HilbertSeq) : rankOneLeft x u = (u 0) • x := rfl

private theorem norm_rankOneLeft_le (x : HilbertSeq) : ‖rankOneLeft x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun u ↦ by
    rw [rankOneLeft_apply, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp) u 0) (norm_nonneg x)

private theorem mul_rankOneLeft (T : HilbertOp) (x : HilbertSeq) :
    T * rankOneLeft x = rankOneLeft (T x) := by
  ext1 u
  change T (rankOneLeft x u) = (u 0) • T x
  rw [rankOneLeft_apply, T.map_smul]

private theorem rankOneLeft_basisZero_ne_zero : rankOneLeft basisZero ≠ 0 := by
  intro h0
  have hval : rankOneLeft basisZero basisZero = 0 := by
    rw [h0]
    rfl
  rw [rankOneLeft_apply] at hval
  have h00 : basisZero 0 = (1 : ℂ) := lp.single_apply_self (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  rw [h00, one_smul] at hval
  exact basisZero_ne_zero hval

/-- Rank-one operator $u \mapsto \langle y, u \rangle \, e_0$ on `HilbertSeq`. -/
private noncomputable def rankOneRight (y : HilbertSeq) : HilbertOp :=
  LinearMap.mkContinuous
    { toFun u := inner ℂ y u • basisZero
      map_add' u v := by
        rw [inner_add_right, add_smul]
      map_smul' c u := by
        rw [RingHom.id_apply, inner_smul_right, mul_smul] }
    ‖y‖
    fun u ↦ by
      change ‖inner ℂ y u • basisZero‖ ≤ ‖y‖ * ‖u‖
      rw [norm_smul, norm_basisZero, mul_one]
      exact norm_inner_le_norm y u

@[simp]
private theorem rankOneRight_apply (y u : HilbertSeq) :
    rankOneRight y u = inner ℂ y u • basisZero := rfl

private theorem norm_rankOneRight_le (y : HilbertSeq) : ‖rankOneRight y‖ ≤ ‖y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun u ↦ by
    rw [rankOneRight_apply, norm_smul, norm_basisZero, mul_one]
    exact norm_inner_le_norm y u

private theorem rankOneRight_mul_rankOneLeft (y x : HilbertSeq) :
    rankOneRight y * rankOneLeft x = inner ℂ y x • rankOneLeft basisZero := by
  ext1 u
  change rankOneRight y (rankOneLeft x u) = (inner ℂ y x • rankOneLeft basisZero) u
  rw [rankOneRight_apply, rankOneLeft_apply, FunLike.coe_smul, Pi.smul_apply,
    rankOneLeft_apply, inner_smul_right, mul_smul, smul_comm]

/-- `HilbertOp` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_hilbertOp : ¬ FiniteDimensional ℂ HilbertOp := by
  intro _
  let incl : HilbertSeq →ₗ[ℂ] HilbertOp :=
    { toFun := rankOneLeft
      map_add' x y := by
        ext1 u
        change (u 0) • (x + y) = (u 0) • x + (u 0) • y
        exact smul_add (u 0) x y
      map_smul' c x := by
        ext1 u
        change (u 0) • (c • x) = c • ((u 0) • x)
        exact smul_comm (u 0) c x }
  have hinj : Injective incl := by
    intro x y hxy
    have hval := DFunLike.congr_fun hxy basisZero
    change (basisZero 0) • x = (basisZero 0) • y at hval
    have h00 : basisZero 0 = (1 : ℂ) := lp.single_apply_self (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
    simpa [h00] using hval
  exact not_finiteDimensional_hilbertSeq (Module.Finite.of_injective incl hinj)

private theorem memℓp_slicePush (k : ℕ) (f : HilbertSeq) :
    Memℓp (fun n : ℕ ↦
      if (Nat.pairEquiv.symm n).1 = k then f (Nat.pairEquiv.symm n).2 else 0) 2 := by
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by simp
  refine memℓp_gen' (C := ‖f‖ ^ (2 : ℝ≥0∞).toReal) fun s ↦ ?_
  classical
  let s' : Finset ℕ := s.filter (fun n ↦ (Nat.pairEquiv.symm n).1 = k)
  let t : Finset ℕ := s'.image (fun n ↦ (Nat.pairEquiv.symm n).2)
  have hsum_le : ∑ n ∈ s,
      ‖if (Nat.pairEquiv.symm n).1 = k then f (Nat.pairEquiv.symm n).2 else 0‖ ^
        (2 : ℝ≥0∞).toReal ≤
      ∑ j ∈ t, ‖f j‖ ^ (2 : ℝ≥0∞).toReal := by
    have heq : ∑ n ∈ s,
        ‖if (Nat.pairEquiv.symm n).1 = k then f (Nat.pairEquiv.symm n).2 else 0‖ ^
          (2 : ℝ≥0∞).toReal =
        ∑ j ∈ t, ‖f j‖ ^ (2 : ℝ≥0∞).toReal := by
      calc
        ∑ n ∈ s,
            ‖if (Nat.pairEquiv.symm n).1 = k then f (Nat.pairEquiv.symm n).2 else 0‖ ^
              (2 : ℝ≥0∞).toReal
          = ∑ n ∈ s', ‖f (Nat.pairEquiv.symm n).2‖ ^ (2 : ℝ≥0∞).toReal := by
            rw [← Finset.sum_filter_add_sum_filter_not s (fun n ↦ (Nat.pairEquiv.symm n).1 = k)]
            have hzero : ∑ n ∈ s.filter (fun n ↦ ¬ (Nat.pairEquiv.symm n).1 = k),
                ‖if (Nat.pairEquiv.symm n).1 = k then f (Nat.pairEquiv.symm n).2 else 0‖ ^
                  (2 : ℝ≥0∞).toReal = 0 := by
              refine Finset.sum_eq_zero fun n hn ↦ ?_
              have hnot : (Nat.pairEquiv.symm n).1 ≠ k := (Finset.mem_filter.mp hn).2
              rw [ite_eq_right hnot, norm_zero, htwo]
              norm_num
            have hpos : ∑ n ∈ s',
                ‖if (Nat.pairEquiv.symm n).1 = k then f (Nat.pairEquiv.symm n).2 else 0‖ ^
                  (2 : ℝ≥0∞).toReal =
                ∑ n ∈ s', ‖f (Nat.pairEquiv.symm n).2‖ ^ (2 : ℝ≥0∞).toReal := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              have hyes : (Nat.pairEquiv.symm n).1 = k := (Finset.mem_filter.mp hn).2
              rw [ite_eq_left hyes]
            rw [hzero, add_zero, hpos]
        _ = ∑ j ∈ t, ‖f j‖ ^ (2 : ℝ≥0∞).toReal := by
            refine (Finset.sum_image (f := fun j : ℕ ↦ ‖f j‖ ^ (2 : ℝ≥0∞).toReal)
              (g := fun n : ℕ ↦ (Nat.pairEquiv.symm n).2) fun a ha b hb hab ↦ ?_).symm
            have ha' : (Nat.pairEquiv.symm a).1 = k := (Finset.mem_filter.mp ha).2
            have hb' : (Nat.pairEquiv.symm b).1 = k := (Finset.mem_filter.mp hb).2
            have hp : Nat.pairEquiv.symm a = Nat.pairEquiv.symm b :=
              Prod.ext (ha'.trans hb'.symm) hab
            exact Nat.pairEquiv.symm.injective hp
    exact heq.le
  exact hsum_le.trans (lp.sum_rpow_le_norm_rpow (by simp) f t)

/-- Isometric shift `U k : HilbertOp` placing `f` into the `k`-th slice of `ℕ × ℕ ≃ ℕ`. -/
private noncomputable def slicePush (k : ℕ) : HilbertOp :=
  LinearMap.mkContinuous
    { toFun f :=
        ⟨fun n : ℕ ↦ if (Nat.pairEquiv.symm n).1 = k then f (Nat.pairEquiv.symm n).2 else 0,
          memℓp_slicePush k f⟩
      map_add' f g := by
        ext n
        change (if (Nat.pairEquiv.symm n).1 = k then
            f (Nat.pairEquiv.symm n).2 + g (Nat.pairEquiv.symm n).2 else 0) =
          (if (Nat.pairEquiv.symm n).1 = k then f (Nat.pairEquiv.symm n).2 else 0) +
            (if (Nat.pairEquiv.symm n).1 = k then g (Nat.pairEquiv.symm n).2 else 0)
        split_ifs <;> simp
      map_smul' c f := by
        ext n
        change (if (Nat.pairEquiv.symm n).1 = k then
            c * f (Nat.pairEquiv.symm n).2 else 0) =
          c * (if (Nat.pairEquiv.symm n).1 = k then f (Nat.pairEquiv.symm n).2 else 0)
        split_ifs <;> simp }
    1
    fun f ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by simp) (norm_nonneg f) fun s ↦ ?_
      classical
      let s' : Finset ℕ := s.filter (fun n ↦ (Nat.pairEquiv.symm n).1 = k)
      let t : Finset ℕ := s'.image (fun n ↦ (Nat.pairEquiv.symm n).2)
      have htwo : (2 : ℝ≥0∞).toReal = 2 := by simp
      have hsum_le : ∑ n ∈ s,
          ‖if (Nat.pairEquiv.symm n).1 = k then f (Nat.pairEquiv.symm n).2 else 0‖ ^
            (2 : ℝ≥0∞).toReal ≤
          ∑ j ∈ t, ‖f j‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [← Finset.sum_filter_add_sum_filter_not s (fun n ↦ (Nat.pairEquiv.symm n).1 = k)]
        have hzero : ∑ n ∈ s.filter (fun n ↦ ¬ (Nat.pairEquiv.symm n).1 = k),
            ‖if (Nat.pairEquiv.symm n).1 = k then f (Nat.pairEquiv.symm n).2 else 0‖ ^
              (2 : ℝ≥0∞).toReal = 0 := by
          refine Finset.sum_eq_zero fun n hn ↦ ?_
          rw [ite_eq_right (Finset.mem_filter.mp hn).2, norm_zero, htwo]
          norm_num
        have hpos : ∑ n ∈ s',
            ‖if (Nat.pairEquiv.symm n).1 = k then f (Nat.pairEquiv.symm n).2 else 0‖ ^
              (2 : ℝ≥0∞).toReal =
            ∑ n ∈ s', ‖f (Nat.pairEquiv.symm n).2‖ ^ (2 : ℝ≥0∞).toReal := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [ite_eq_left (Finset.mem_filter.mp hn).2]
        rw [hzero, add_zero, hpos]
        have himg : ∑ j ∈ t, ‖f j‖ ^ (2 : ℝ≥0∞).toReal =
            ∑ n ∈ s', ‖f (Nat.pairEquiv.symm n).2‖ ^ (2 : ℝ≥0∞).toReal :=
          Finset.sum_image (f := fun j : ℕ ↦ ‖f j‖ ^ (2 : ℝ≥0∞).toReal)
            (g := fun n : ℕ ↦ (Nat.pairEquiv.symm n).2) fun a ha b hb hab ↦
            Nat.pairEquiv.symm.injective
              (Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab)
        exact himg.ge
      exact hsum_le.trans (lp.sum_rpow_le_norm_rpow (by simp) f t)

@[simp]
private theorem slicePush_apply (k : ℕ) (f : HilbertSeq) (n : ℕ) :
    slicePush k f n =
      if (Nat.pairEquiv.symm n).1 = k then f (Nat.pairEquiv.symm n).2 else 0 :=
  rfl

private theorem norm_slicePush_le (k : ℕ) : ‖slicePush k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem memℓp_slicePull (k : ℕ) (g : HilbertSeq) :
    Memℓp (fun j : ℕ ↦ g (Nat.pairEquiv (k, j))) 2 := by
  refine memℓp_gen' (C := ‖g‖ ^ (2 : ℝ≥0∞).toReal) fun s ↦ ?_
  let emb : ℕ ↪ ℕ := ⟨fun j ↦ Nat.pairEquiv (k, j), fun a b hab ↦
    (Prod.mk.inj (Nat.pairEquiv.injective hab)).2⟩
  have hsum : ∑ j ∈ s, ‖g (Nat.pairEquiv (k, j))‖ ^ (2 : ℝ≥0∞).toReal =
      ∑ n ∈ s.map emb, ‖g n‖ ^ (2 : ℝ≥0∞).toReal :=
    (Finset.sum_map s emb fun n ↦ ‖g n‖ ^ (2 : ℝ≥0∞).toReal).symm
  rw [hsum]
  exact lp.sum_rpow_le_norm_rpow (by simp) g (s.map emb)

/-- Partial-isometric extraction `V k : HilbertOp` reading the `k`-th slice of `ℕ × ℕ ≃ ℕ`. -/
private noncomputable def slicePull (k : ℕ) : HilbertOp :=
  LinearMap.mkContinuous
    { toFun g := ⟨fun j : ℕ ↦ g (Nat.pairEquiv (k, j)), memℓp_slicePull k g⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1
    fun g ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by simp) (norm_nonneg g) fun s ↦ ?_
      let emb : ℕ ↪ ℕ := ⟨fun j ↦ Nat.pairEquiv (k, j), fun a b hab ↦
        (Prod.mk.inj (Nat.pairEquiv.injective hab)).2⟩
      have hsum : ∑ j ∈ s, ‖g (Nat.pairEquiv (k, j))‖ ^ (2 : ℝ≥0∞).toReal =
          ∑ n ∈ s.map emb, ‖g n‖ ^ (2 : ℝ≥0∞).toReal :=
        (Finset.sum_map s emb fun n ↦ ‖g n‖ ^ (2 : ℝ≥0∞).toReal).symm
      change ∑ j ∈ s, ‖g (Nat.pairEquiv (k, j))‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖g‖ ^ (2 : ℝ≥0∞).toReal
      rw [hsum]
      exact lp.sum_rpow_le_norm_rpow (by simp) g (s.map emb)

@[simp]
private theorem slicePull_apply (k : ℕ) (g : HilbertSeq) (j : ℕ) :
    slicePull k g j = g (Nat.pairEquiv (k, j)) :=
  rfl

private theorem norm_slicePull_le (k : ℕ) : ‖slicePull k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem slicePull_mul_slicePush_self (k : ℕ) :
    slicePull k * slicePush k = 1 := by
  ext1 f
  ext j
  change slicePull k (slicePush k f) j = f j
  rw [slicePull_apply, slicePush_apply, Nat.pairEquiv_symm_apply]
  simp

private theorem slicePull_mul_slicePush_ne {k m : ℕ} (hkm : k ≠ m) :
    slicePull k * slicePush m = 0 := by
  ext1 f
  ext j
  change slicePull k (slicePush m f) j = 0
  rw [slicePull_apply, slicePush_apply, Nat.pairEquiv_symm_apply]
  simp [hkm]

private noncomputable def sliceProj (k : ℕ) : HilbertOp :=
  slicePush k * slicePull k

private theorem sliceProj_ne_zero (k : ℕ) : sliceProj k ≠ 0 := by
  intro h0
  have h1 : slicePull k * sliceProj k * slicePush k = 0 := by
    rw [h0, mul_zero, zero_mul]
  have h2 : slicePull k * sliceProj k * slicePush k = 1 := by
    rw [sliceProj, ← mul_assoc, slicePull_mul_slicePush_self, one_mul,
      slicePull_mul_slicePush_self]
  rw [h2] at h1
  have hval := DFunLike.congr_fun h1 basisZero
  exact basisZero_ne_zero hval

private theorem sliceProj_mul_slicePush (k : ℕ) :
    sliceProj k * slicePush k = slicePush k := by
  rw [sliceProj, mul_assoc, slicePull_mul_slicePush_self, mul_one]

private theorem slicePull_mul_sliceProj (k : ℕ) :
    slicePull k * sliceProj k = slicePull k := by
  rw [sliceProj, ← mul_assoc, slicePull_mul_slicePush_self, one_mul]

private theorem sliceProj_mul_slicePush_ne {k m : ℕ} (hkm : k ≠ m) :
    sliceProj k * slicePush m = 0 := by
  rw [sliceProj, mul_assoc, slicePull_mul_slicePush_ne hkm, mul_zero]

private theorem norm_sliceProj_mul_le (k : ℕ) (T : HilbertOp) :
    ‖slicePush k * T * slicePull k‖ ≤ ‖T‖ := by
  calc
    ‖slicePush k * T * slicePull k‖
        ≤ ‖slicePush k * T‖ * ‖slicePull k‖ := norm_mul_le _ _
    _ ≤ (‖slicePush k‖ * ‖T‖) * ‖slicePull k‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖T‖) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (norm_slicePush_le k) (norm_nonneg T))
        (norm_slicePull_le k) (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg T))
    _ = ‖T‖ := by ring

private theorem dominates_ofNormedSpace_hilbertOp (p : NonUnitalAlgebraNorm ℂ HilbertOp) :
    p.Dominates (NonUnitalAlgebraNorm.ofNormedSpace ℂ HilbertOp) := by
  by_contra hnot
  have hterm : ∀ k : ℕ, ∃ T : HilbertOp,
      ‖T‖ ≤ ((1 : ℝ) / 2) ^ k ∧
      (k : ℝ) * (p (sliceProj k)) ^ 2 < p (slicePush k * T * slicePull k) := by
    intro k
    have hV_ne : slicePull k ≠ 0 := by
      intro h0
      apply sliceProj_ne_zero k
      rw [sliceProj, h0, mul_zero]
    have hU_ne : slicePush k ≠ 0 := by
      intro h0
      apply sliceProj_ne_zero k
      rw [sliceProj, h0, zero_mul]
    have hV_pos : 0 < p (slicePull k) := (p.apply_pos_iff).mpr hV_ne
    have hU_pos : 0 < p (slicePush k) := (p.apply_pos_iff).mpr hU_ne
    let M : ℝ := ((k : ℝ) * (p (sliceProj k)) ^ 2 + 1) * (2 : ℝ) ^ k
    let C : ℝ := p (slicePull k) * p (slicePush k) * M
    have hC_pos : 0 < C := by
      dsimp [C, M]
      positivity
    have hbad : ∃ S : HilbertOp, C * ‖S‖ < p S := by
      by_contra hok
      push Not at hok
      apply hnot
      rw [NonUnitalAlgebraNorm.dominates_def]
      exact ⟨C, hC_pos, fun a ↦ by
        simpa [NonUnitalAlgebraNorm.ofNormedSpace_apply] using hok a⟩
    rcases hbad with ⟨S, hS⟩
    have hS_ne : S ≠ 0 := by
      intro h0
      rw [h0, norm_zero, mul_zero, p.map_zero] at hS
      exact lt_irrefl 0 hS
    have hS_pos : 0 < ‖S‖ := norm_pos_iff.mpr hS_ne
    let T : HilbertOp := ((((1 : ℝ) / 2) ^ k / ‖S‖ : ℝ) : ℂ) • S
    have hT_norm : ‖T‖ ≤ ((1 : ℝ) / 2) ^ k := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hS_pos.ne']
    have hS_eq : slicePull k * (slicePush k * S * slicePull k) * slicePush k = S := by
      calc
        slicePull k * (slicePush k * S * slicePull k) * slicePush k
            = ((slicePull k * slicePush k) * S) * (slicePull k * slicePush k) := by
              simp only [mul_assoc]
        _ = (1 * S) * 1 := by
              rw [slicePull_mul_slicePush_self]
        _ = S := by simp
    have hmul_S : p S ≤ p (slicePull k) * p (slicePush k * S * slicePull k) * p (slicePush k) := by
      calc
        p S = p (slicePull k * (slicePush k * S * slicePull k) * slicePush k) := by rw [hS_eq]
        _ ≤ p (slicePull k * (slicePush k * S * slicePull k)) * p (slicePush k) :=
          p.map_mul_le_mul _ _
        _ ≤ (p (slicePull k) * p (slicePush k * S * slicePull k)) * p (slicePush k) :=
          mul_le_mul_of_nonneg_right (p.map_mul_le_mul _ _) (p.apply_nonneg _)
    have h_gt : M * ‖S‖ < p (slicePush k * S * slicePull k) := by
      have hC_lt : p (slicePull k) * p (slicePush k) * (M * ‖S‖) <
          p (slicePull k) * p (slicePush k) * p (slicePush k * S * slicePull k) := by
        calc
          p (slicePull k) * p (slicePush k) * (M * ‖S‖) = C * ‖S‖ := by
            dsimp [C]
            ring
          _ < p S := hS
          _ ≤ p (slicePull k) * p (slicePush k) * p (slicePush k * S * slicePull k) := by
            linarith [hmul_S]
      exact lt_of_mul_lt_mul_left hC_lt (mul_pos hV_pos hU_pos).le
    have hpT : (k : ℝ) * (p (sliceProj k)) ^ 2 < p (slicePush k * T * slicePull k) := by
      let r : ℂ := ((((1 : ℝ) / 2) ^ k / ‖S‖ : ℝ) : ℂ)
      have hlin : slicePush k * T * slicePull k = r • (slicePush k * S * slicePull k) := by
        ext1 u
        change slicePush k (r • S (slicePull k u)) = r • slicePush k (S (slicePull k u))
        exact (slicePush k).map_smul r (S (slicePull k u))
      rw [hlin, p.map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hM_eq : (((1 : ℝ) / 2) ^ k / ‖S‖) * (M * ‖S‖) =
          (k : ℝ) * (p (sliceProj k)) ^ 2 + 1 := by
        dsimp [M]
        have htwo : ((1 : ℝ) / 2) ^ k * (2 : ℝ) ^ k = 1 := by
          rw [← mul_pow]
          norm_num
        calc
          ((1 : ℝ) / 2) ^ k / ‖S‖ * (((k : ℝ) * p (sliceProj k) ^ 2 + 1) * 2 ^ k * ‖S‖)
              = (((1 : ℝ) / 2) ^ k * 2 ^ k) * (‖S‖ / ‖S‖) *
                  ((k : ℝ) * p (sliceProj k) ^ 2 + 1) := by
                ring
          _ = 1 * 1 * ((k : ℝ) * p (sliceProj k) ^ 2 + 1) := by
            rw [htwo, div_self hS_pos.ne']
          _ = (k : ℝ) * p (sliceProj k) ^ 2 + 1 := by ring
      calc
        (k : ℝ) * (p (sliceProj k)) ^ 2
            < (((1 : ℝ) / 2) ^ k / ‖S‖) * (M * ‖S‖) := by linarith
        _ < (((1 : ℝ) / 2) ^ k / ‖S‖) * p (slicePush k * S * slicePull k) :=
          mul_lt_mul_of_pos_left h_gt (div_pos (by positivity) hS_pos)
    exact ⟨T, hT_norm, hpT⟩
  choose T hT_norm hT_p using hterm
  let term : ℕ → HilbertOp := fun m ↦ slicePush m * T m * slicePull m
  have hsumb : Summable term := by
    refine Summable.of_norm_bounded (f := term) (g := fun m : ℕ ↦ ((1 : ℝ) / 2) ^ m)
      summable_geometric_two fun m ↦ ?_
    exact (norm_sliceProj_mul_le m (T m)).trans (hT_norm m)
  let S : HilbertOp := ∑' m : ℕ, term m
  have hSand : ∀ k : ℕ, sliceProj k * S * sliceProj k = term k := by
    intro k
    have hmul_l : sliceProj k * S = ∑' m : ℕ, sliceProj k * term m :=
      (hsumb.tsum_mul_left (sliceProj k)).symm
    have hsumb_l : Summable fun m : ℕ ↦ sliceProj k * term m :=
      hsumb.mul_left (sliceProj k)
    have hmul_r : (∑' m : ℕ, sliceProj k * term m) * sliceProj k =
        ∑' m : ℕ, (sliceProj k * term m) * sliceProj k :=
      (hsumb_l.tsum_mul_right (sliceProj k)).symm
    rw [hmul_l, hmul_r, tsum_eq_single k]
    · dsimp [term]
      calc
        sliceProj k * (slicePush k * T k * slicePull k) * sliceProj k
            = ((sliceProj k * slicePush k) * T k) * (slicePull k * sliceProj k) := by
              simp only [mul_assoc]
        _ = slicePush k * T k * slicePull k := by
          rw [sliceProj_mul_slicePush, slicePull_mul_sliceProj]
    · intro m hmk
      dsimp [term]
      calc
        sliceProj k * (slicePush m * T m * slicePull m) * sliceProj k
            = ((sliceProj k * slicePush m) * T m) * (slicePull m * sliceProj k) := by
              simp only [mul_assoc]
        _ = 0 := by
          rw [sliceProj_mul_slicePush_ne hmk.symm, zero_mul, zero_mul]
  rcases exists_nat_gt (p S) with ⟨k, hk⟩
  have hproj_pos : 0 < p (sliceProj k) := (p.apply_pos_iff).mpr (sliceProj_ne_zero k)
  have hmul_le : p (term k) ≤ p S * (p (sliceProj k)) ^ 2 := by
    calc
      p (term k) = p (sliceProj k * S * sliceProj k) := by rw [hSand k]
      _ ≤ p (sliceProj k * S) * p (sliceProj k) := p.map_mul_le_mul _ _
      _ ≤ (p (sliceProj k) * p S) * p (sliceProj k) :=
        mul_le_mul_of_nonneg_right (p.map_mul_le_mul _ _) (p.apply_nonneg _)
      _ = p S * (p (sliceProj k)) ^ 2 := by ring
  have hlt : (k : ℝ) * (p (sliceProj k)) ^ 2 < p S * (p (sliceProj k)) ^ 2 :=
    (hT_p k).trans_le hmul_le
  have hle : (k : ℝ) < p S := lt_of_mul_lt_mul_right hlt (pow_nonneg hproj_pos.le 2)
  linarith

private theorem ofNormedSpace_dominates_hilbertOp (p : NonUnitalAlgebraNorm ℂ HilbertOp) :
    (NonUnitalAlgebraNorm.ofNormedSpace ℂ HilbertOp).Dominates p := by
  rcases (NonUnitalAlgebraNorm.dominates_def p
    (NonUnitalAlgebraNorm.ofNormedSpace ℂ HilbertOp)).mp
    (dominates_ofNormedSpace_hilbertOp p) with ⟨C₂, hC₂, hp_le⟩
  have hp_le' : ∀ A : HilbertOp, p A ≤ C₂ * ‖A‖ := fun A ↦ by
    simpa only [NonUnitalAlgebraNorm.ofNormedSpace_apply] using hp_le A
  let c₀ : ℝ := p (rankOneLeft basisZero)
  have hc₀_pos : 0 < c₀ := (p.apply_pos_iff).mpr rankOneLeft_basisZero_ne_zero
  have hrank_lb : ∀ x : HilbertSeq, (c₀ / C₂) * ‖x‖ ≤ p (rankOneLeft x) := by
    intro x
    by_cases hx : x = 0
    · rw [hx, norm_zero, mul_zero]
      exact p.apply_nonneg _
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hsq : ‖x‖ ^ 2 * c₀ ≤ (C₂ * ‖x‖) * p (rankOneLeft x) := by
        have hinner : ‖inner ℂ x x‖ = ‖x‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]
          simp
        calc
          ‖x‖ ^ 2 * c₀ = ‖inner ℂ x x‖ * p (rankOneLeft basisZero) := by rw [hinner]
          _ = p (inner ℂ x x • rankOneLeft basisZero) := (p.map_smul_eq_mul _ _).symm
          _ = p (rankOneRight x * rankOneLeft x) := by rw [rankOneRight_mul_rankOneLeft]
          _ ≤ p (rankOneRight x) * p (rankOneLeft x) := p.map_mul_le_mul _ _
          _ ≤ (C₂ * ‖rankOneRight x‖) * p (rankOneLeft x) :=
            mul_le_mul_of_nonneg_right (hp_le' _) (p.apply_nonneg _)
          _ ≤ (C₂ * ‖x‖) * p (rankOneLeft x) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (norm_rankOneRight_le x) hC₂.le) (p.apply_nonneg _)
      have hmul : (c₀ * ‖x‖) * ‖x‖ ≤ (C₂ * p (rankOneLeft x)) * ‖x‖ := by
        linarith
      have hmul' : c₀ * ‖x‖ ≤ C₂ * p (rankOneLeft x) := le_of_mul_le_mul_right hmul hx_pos
      rw [div_mul_eq_mul_div, div_le_iff₀ hC₂]
      linarith
  let K : ℝ := C₂ ^ 2 / c₀
  have hK_pos : 0 < K := div_pos (sq_pos_of_pos hC₂) hc₀_pos
  rw [NonUnitalAlgebraNorm.dominates_def]
  refine ⟨K, hK_pos, fun T ↦ ?_⟩
  rw [NonUnitalAlgebraNorm.ofNormedSpace_apply]
  refine ContinuousLinearMap.opNorm_le_bound T (mul_nonneg hK_pos.le (p.apply_nonneg T)) fun x ↦ ?_
  have hstep1 : (c₀ / C₂) * ‖T x‖ ≤ p (T * rankOneLeft x) := by
    rw [mul_rankOneLeft]
    exact hrank_lb (T x)
  have hstep2 : p (T * rankOneLeft x) ≤ p T * (C₂ * ‖x‖) := by
    calc
      p (T * rankOneLeft x) ≤ p T * p (rankOneLeft x) := p.map_mul_le_mul _ _
      _ ≤ p T * (C₂ * ‖rankOneLeft x‖) :=
        mul_le_mul_of_nonneg_left (hp_le' _) (p.apply_nonneg _)
      _ ≤ p T * (C₂ * ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_rankOneLeft_le x) hC₂.le) (p.apply_nonneg _)
  have hcomb : (c₀ / C₂) * ‖T x‖ ≤ p T * (C₂ * ‖x‖) := hstep1.trans hstep2
  have hcoeff : 0 < c₀ / C₂ := div_pos hc₀_pos hC₂
  have hres : ‖T x‖ ≤ (K * p T) * ‖x‖ := by
    have hmul : (c₀ / C₂) * ‖T x‖ ≤ (c₀ / C₂) * ((K * p T) * ‖x‖) := by
      have hid : (c₀ / C₂) * ((K * p T) * ‖x‖) = p T * (C₂ * ‖x‖) := by
        dsimp [K]
        field_simp [hC₂.ne', hc₀_pos.ne']
      linarith
    exact le_of_mul_le_mul_left hmul hcoeff
  exact hres

/-- Every submultiplicative algebra norm on $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$ is
topologically equivalent to the operator norm. -/
theorem sameTopology_ofNormedSpace_hilbertOp (p : NonUnitalAlgebraNorm ℂ HilbertOp) :
    p.SameTopology (NonUnitalAlgebraNorm.ofNormedSpace ℂ HilbertOp) :=
  NonUnitalAlgebraNorm.sameTopology_iff_dominates.mpr
    ⟨dominates_ofNormedSpace_hilbertOp p, ofNormedSpace_dominates_hilbertOp p⟩

/-- All submultiplicative algebra norms on `HilbertOp` induce the same topology, so
`AlgebraNormClass ℂ HilbertOp` is a subsingleton. -/
theorem subsingleton_algebraNormClass_hilbertOp :
    Subsingleton (AlgebraNormClass ℂ HilbertOp) := by
  refine ⟨fun c₁ c₂ ↦ ?_⟩
  rcases NonUnitalAlgebraNorm.exists_rep_toClass c₁ with ⟨p₁, rfl⟩
  rcases NonUnitalAlgebraNorm.exists_rep_toClass c₂ with ⟨p₂, rfl⟩
  rw [NonUnitalAlgebraNorm.toClass_eq_iff]
  exact (sameTopology_ofNormedSpace_hilbertOp p₁).trans
    (sameTopology_ofNormedSpace_hilbertOp p₂).symm

/-- `AlgebraNormClass ℂ HilbertOp` has a unique element, represented by the operator norm. -/
theorem unique_algebraNormClass_hilbertOp :
    Nonempty (Unique (AlgebraNormClass ℂ HilbertOp)) := by
  have _ : Subsingleton (AlgebraNormClass ℂ HilbertOp) := subsingleton_algebraNormClass_hilbertOp
  exact ⟨uniqueOfSubsingleton (NonUnitalAlgebraNorm.ofNormedSpace ℂ HilbertOp).toClass⟩

end HilbertOperatorUniqueness

end Papers.arxiv_2602_16404
