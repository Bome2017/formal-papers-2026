module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Kuruc, David Levin, Pep Mulet, Juan
   Ruiz-Álvarez, Dionisio F. Yáñez, "Data-dependent approximation through RBF",
   arXiv:2603.23074, https://arxiv.org/abs/2603.23074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23074.AdaptiveKernel
public import Papers.arxiv_2603_23074.Defs
public import Papers.arxiv_2603_23074.InvertibilityConditioning
public import Papers.arxiv_2603_23074.SmoothnessIndicators
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Properties of Section 6 Benchmark Functions and Joint Instantiation

Formalizes the smoothness and jump-discontinuity properties of the univariate and bivariate
benchmark functions in Section 6 of Kuruc, Levin, Mulet, Ruiz-Álvarez, and Yáñez
(`arXiv:2603.23074`), together with a concrete end-to-end instantiation of the adaptive RBF
invertibility, block reordering, and condition-number theorems.

## Main declarations

- `smoothTestFn1D_contDiff`: $C^\infty$ smoothness of `smoothTestFn1D` (Section 6.1).
- `frankeFn_contDiff`: $C^\infty$ smoothness of Franke's bivariate test function `frankeFn`
  (Section 6.3).
- `jumpTestFn1D_unifIndicator_tendsto`: exact jump-limit behavior of `unifIndicator1D` at the
  discontinuity $x = 2/3$ of `jumpTestFn1D` (Section 6.2).
- `jumpFrankeFn_unifIndicator_tendsto`: exact jump-limit behavior of `unifIndicator2D` on the
  discontinuity circle $x^2 + y^2 = 0.3^2$ of `jumpFrankeFn` (Section 6.3).
- `adaptive_rbf_joint_nonvacuity`: simultaneous instantiation of `Matrix.PosDef`, Proposition 3.2
  (`prop1_colModifiedMatrix_isUnit`), block lower-triangular reordering
  (`colModifiedMatrix_reindex_blockLowerTriMatrix`), and Lemma 4.1
  (`lemma2_linftyCondNumber_blockLowerTriMatrix_le` on `Matrix.linftyCondNumber`) on a concrete
  $3 \times 3$ positive definite Gaussian RBF matrix.

## Source correspondence

- `arXiv:2603.23074`: Section 6.1, Section 6.2, and Section 6.3.
-/

namespace Papers.arxiv_2603_23074

open Filter Topology
open scoped Matrix.Norms.Operator

public section

/-! ### Smoothness of the Section 6 Benchmark Functions -/

/-- The univariate smooth benchmark function `f(x) = 1 + sin(π * x)` is `C^∞` (Section 6.1). -/
theorem smoothTestFn1D_contDiff : ContDiff ℝ ⊤ smoothTestFn1D := by
  have heq : smoothTestFn1D = fun x : ℝ ↦ (1 : ℝ) + Real.sin (Real.pi * x) := rfl
  rw [heq]
  exact contDiff_const.add (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- Franke's bivariate benchmark function `frankeFn` is `C^∞` on `ℝ × ℝ` (Section 6.3). -/
theorem frankeFn_contDiff : ContDiff ℝ ⊤ frankeFn := by
  have heq : frankeFn = fun p : ℝ × ℝ ↦
      (3 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * ((9 * p.1 - 2) ^ 2 + (9 * p.2 - 2) ^ 2)) +
        (3 / 4 : ℝ) *
          Real.exp (-(1 / 49 : ℝ) * (9 * p.1 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * p.2 + 1)) +
        (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ) * ((9 * p.1 - 7) ^ 2 + (9 * p.2 - 3) ^ 2)) -
        (1 / 5 : ℝ) * Real.exp (-(9 * p.1 - 4) ^ 2 - (9 * p.2 - 7) ^ 2) := rfl
  rw [heq]
  have hx : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1) := contDiff_fst
  have hy : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) := contDiff_snd
  have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      (3 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * ((9 * p.1 - 2) ^ 2 + (9 * p.2 - 2) ^ 2))) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul
      (((contDiff_const.mul hx).sub contDiff_const).pow 2 |>.add
        (((contDiff_const.mul hy).sub contDiff_const).pow 2))))
  have h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      (3 / 4 : ℝ) *
        Real.exp (-(1 / 49 : ℝ) * (9 * p.1 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * p.2 + 1))) :=
    contDiff_const.mul (Real.contDiff_exp.comp
      ((contDiff_const.mul (((contDiff_const.mul hx).add contDiff_const).pow 2)).sub
        (contDiff_const.mul ((contDiff_const.mul hy).add contDiff_const))))
  have h3 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ) * ((9 * p.1 - 7) ^ 2 + (9 * p.2 - 3) ^ 2))) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul
      (((contDiff_const.mul hx).sub contDiff_const).pow 2 |>.add
        (((contDiff_const.mul hy).sub contDiff_const).pow 2))))
  have h4 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      (1 / 5 : ℝ) * Real.exp (-(9 * p.1 - 4) ^ 2 - (9 * p.2 - 7) ^ 2)) :=
    contDiff_const.mul (Real.contDiff_exp.comp
      ((((contDiff_const.mul hx).sub contDiff_const).pow 2).neg.sub
        (((contDiff_const.mul hy).sub contDiff_const).pow 2)))
  exact ((h1.add h2).add h3).sub h4

/-! ### Jump-Discontinuity Indicator Limits for Section 6 Benchmarks -/

/-- At the jump discontinuity `x₀ = 2 / 3` of `jumpTestFn1D`, the uniform 1D smoothness indicator
converges to `(1 - √3)^2 > 0` as `h → 0⁺`, verifying Property P2 (Section 6.2). -/
theorem jumpTestFn1D_unifIndicator_tendsto :
    Tendsto (fun h : ℝ ↦ unifIndicator1D jumpTestFn1D (2 / 3) h)
      (𝓝[>] 0) (𝓝 ((1 - Real.sqrt 3) ^ 2)) := by
  have hsin : Real.sin (Real.pi * (2 / 3 : ℝ)) = Real.sqrt 3 / 2 := by
    have harg : Real.pi * (2 / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hjump : (1 - Real.sin (Real.pi * (2 / 3 : ℝ))) - Real.sin (Real.pi * (2 / 3 : ℝ)) =
      1 - Real.sqrt 3 := by
    rw [hsin]
    ring
  have hlim := unifIndicator1D_jump_tendsto (x₀ := 2 / 3)
    (fNeg := fun x : ℝ ↦ Real.sin (Real.pi * x))
    (fPos := fun x : ℝ ↦ 1 - Real.sin (Real.pi * x))
    (f := jumpTestFn1D)
    (fun x ↦ rfl)
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousWithinAt
    (continuous_const.sub
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousWithinAt
  rwa [hjump] at hlim

/-- On the circular discontinuity `x^2 + y^2 = 0.3^2` at `(3/10, 0)`, the uniform 2D smoothness
indicator of `jumpFrankeFn` converges to `9 > 0` as `h → 0⁺`, verifying Property P2
(Section 6.3). -/
theorem jumpFrankeFn_unifIndicator_tendsto :
    Tendsto (fun h : ℝ ↦ unifIndicator2D jumpFrankeFn (3 / 10, 0) h)
      (𝓝[>] 0) (𝓝 9) := by
  have hcontF : Continuous frankeFn := frankeFn_contDiff.continuous
  have hp00 : ((3 / 10 : ℝ), (0 : ℝ)) = (3 / 10 + 0, 0) := by norm_num
  have hm00 : ((3 / 10 : ℝ), (0 : ℝ)) = (3 / 10 - 0, 0) := by norm_num
  have hn00 : ((3 / 10 : ℝ), (0 : ℝ)) = (3 / 10, -0) := by norm_num
  have h1 : Tendsto (fun h : ℝ ↦ frankeFn (3 / 10 + h, 0)) (𝓝[>] 0)
      (𝓝 (frankeFn (3 / 10, 0))) := by
    rw [hp00]
    exact hcontF.continuousAt.tendsto.comp
      ((tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).prodMk_nhds
        tendsto_const_nhds)
  have h2 : Tendsto (fun h : ℝ ↦ frankeFn (3 / 10 - h, 0)) (𝓝[>] 0)
      (𝓝 (frankeFn (3 / 10, 0))) := by
    rw [hm00]
    exact hcontF.continuousAt.tendsto.comp
      ((tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).prodMk_nhds
        tendsto_const_nhds)
  have h3 : Tendsto (fun h : ℝ ↦ frankeFn (3 / 10, h)) (𝓝[>] 0)
      (𝓝 (frankeFn (3 / 10, 0))) :=
    hcontF.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
  have h4 : Tendsto (fun h : ℝ ↦ frankeFn (3 / 10, -h)) (𝓝[>] 0)
      (𝓝 (frankeFn (3 / 10, 0))) := by
    rw [hn00]
    exact hcontF.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).neg)
  have hsum : Tendsto (fun h : ℝ ↦
      -3 + (frankeFn (3 / 10 + h, 0) + frankeFn (3 / 10 - h, 0) +
        frankeFn (3 / 10, h) + frankeFn (3 / 10, -h) - 4 * frankeFn (3 / 10, 0)))
      (𝓝[>] 0) (𝓝 (-3)) := by
    have hlim0 : -3 + (frankeFn (3 / 10, 0) + frankeFn (3 / 10, 0) +
        frankeFn (3 / 10, 0) + frankeFn (3 / 10, 0) - 4 * frankeFn (3 / 10, 0)) = (-3 : ℝ) := by
      ring
    conv_rhs => rw [← hlim0]
    exact tendsto_const_nhds.add ((((h1.add h2).add h3).add h4).sub tendsto_const_nhds)
  have hsq : Tendsto (fun h : ℝ ↦
      (-3 + (frankeFn (3 / 10 + h, 0) + frankeFn (3 / 10 - h, 0) +
        frankeFn (3 / 10, h) + frankeFn (3 / 10, -h) - 4 * frankeFn (3 / 10, 0))) ^ 2)
      (𝓝[>] 0) (𝓝 9) := by
    have h9 : ((-3 : ℝ)) ^ 2 = 9 := by norm_num
    rw [← h9]
    exact hsum.pow 2
  refine hsq.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 3 / 5)] with h hh
  have hh0 : 0 < h := hh.1
  have hh1 : h < 3 / 5 := hh.2
  have hp1 : 0 ≤ (3 / 10 + h) ^ 2 + (0 : ℝ) ^ 2 - (3 / 10 : ℝ) ^ 2 := by nlinarith
  have hp2 : ¬ (0 ≤ (3 / 10 - h) ^ 2 + (0 : ℝ) ^ 2 - (3 / 10 : ℝ) ^ 2) := by nlinarith
  have hp3 : 0 ≤ (3 / 10 : ℝ) ^ 2 + (0 + h) ^ 2 - (3 / 10 : ℝ) ^ 2 := by nlinarith
  have hp4 : 0 ≤ (3 / 10 : ℝ) ^ 2 + (0 - h) ^ 2 - (3 / 10 : ℝ) ^ 2 := by nlinarith
  have hp0 : 0 ≤ (3 / 10 : ℝ) ^ 2 + (0 : ℝ) ^ 2 - (3 / 10 : ℝ) ^ 2 := by norm_num
  simp only [unifIndicator2D_def, jumpFrankeFn_def, hp1, hp2, hp3, hp4, hp0, ↓reduceIte]
  ring

/-! ### Joint Non-Vacuity Instantiation of the Adaptive RBF Pipeline -/

/-- Jointly inhabited domain witness on the $3 \times 3$ Gaussian RBF matrix at nodes
`x = ![0, 1/2, 1]` with singular index `S = {2}`, connecting:
1. strict positive definiteness `A.PosDef`,
2. invertibility of the column-modified matrix `colModifiedMatrix A {2} (fun _ ↦ 1)`
   (Lemma 3.1 / Proposition 3.2),
3. block lower-triangular reordering via `smoothSingularEquiv {2}` into the non-diagonal
   $2 \times 2$ smooth submatrix `A_tilde` and off-diagonal block `C` (Section 4), and
4. the $\ell^\infty$ condition-number bound (Lemma 4.1) on `Matrix.linftyCondNumber`. -/
theorem adaptive_rbf_joint_nonvacuity :
    let x : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let A : Matrix (Fin 3) (Fin 3) ℝ := rbfMatrix gaussianProfile 1 x
    let S : Finset (Fin 3) := {2}
    let A_tilde := A.submatrix (fun i : {i : Fin 3 // i ∉ S} ↦ i.1)
      (fun j : {j : Fin 3 // j ∉ S} ↦ j.1)
    let C := A.submatrix (fun i : {i : Fin 3 // i ∈ S} ↦ i.1)
      (fun j : {j : Fin 3 // j ∉ S} ↦ j.1)
    A.PosDef ∧
      IsUnit (colModifiedMatrix A S (fun _ ↦ 1)) ∧
      (colModifiedMatrix A S (fun _ ↦ 1)).submatrix
          (smoothSingularEquiv S) (smoothSingularEquiv S) =
        blockLowerTriMatrix A_tilde C ∧
      (blockLowerTriMatrix A_tilde C).linftyCondNumber ≤
        A_tilde.linftyCondNumber *
          max 1 ((1 + ‖C‖) / ‖A_tilde‖) *
          max 1 (‖C‖ + 1 / ‖A_tilde⁻¹‖) := by
  intro x A S A_tilde C
  have hA : A.PosDef := by
    rw [Matrix.PosDef]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, x, rbfMatrix_apply, gaussianProfile_def, abs_sub_comm]
    · intro v hv
      have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
        by_contra h
        push Not at h
        apply hv
        ext i
        fin_cases i <;> simp [h.1, h.2.1, h.2.2]
      let r : ℝ := Real.exp (-(1 / 4 : ℝ))
      have hr_pos : 0 < r := Real.exp_pos _
      have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hr4 : r ^ 4 = Real.exp (-1) := by
        have h1 : (-(1 / 4 : ℝ)) + (-(1 / 4 : ℝ)) + (-(1 / 4 : ℝ)) + (-(1 / 4 : ℝ)) = -1 := by
          norm_num
        calc
          r ^ 4 = r * r * r * r := by ring
          _ = Real.exp (-(1 / 4 : ℝ) + -(1 / 4 : ℝ) + -(1 / 4 : ℝ) + -(1 / 4 : ℝ)) := by
                simp only [r, ← Real.exp_add]
          _ = Real.exp (-1) := by rw [h1]
      have hsum1 : ∀ i : Fin 3,
          (v.sum fun j xj ↦ star (v i) * A i j * xj) =
            ∑ j : Fin 3, star (v i) * A i j * v j :=
        fun i ↦ Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
      have hquad :
          (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * A i j * xj) =
            (v 0 + r * v 1 + r ^ 4 * v 2) ^ 2 +
              (1 - r ^ 2) * (v 1 + r * (1 + r ^ 2) * v 2) ^ 2 +
              (1 - r ^ 2) * (1 - r ^ 4) * v 2 ^ 2 := by
        have hx0 : x 0 = 0 := rfl
        have hx1 : x 1 = 1 / 2 := rfl
        have hx2 : x 2 = 1 := rfl
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simp_rw [hsum1]
        simp only [Fin.sum_univ_three, star_trivial, A, rbfMatrix_apply, gaussianProfile_def,
          hx0, hx1, hx2, sub_self, sub_zero, zero_sub, Real.norm_eq_abs, abs_zero,
          abs_neg, abs_one, mul_one, one_pow]
        have ha1 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
        have ha2 : |(1 / 2 : ℝ) - 1| = 1 / 2 := by
          rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, abs_neg]
          exact abs_of_pos (by norm_num)
        have ha3 : |(1 : ℝ) - 1 / 2| = 1 / 2 := by
          rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
          exact abs_of_pos (by norm_num)
        have hexp0 : Real.exp (-(1 * (0 : ℝ)) ^ 2) = 1 := by norm_num
        have hexp14 : Real.exp (-(1 * (1 / 2 : ℝ)) ^ 2) = r := by
          dsimp only [r]
          congr 1
          norm_num
        rw [ha1, ha2, ha3, hexp0, hexp14, ← hr4]
        ring
      rw [hquad]
      have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
      have h1r4 : 0 < 1 - r ^ 4 := by
        have hr2_lt : r ^ 2 < 1 := by nlinarith
        nlinarith
      have ht1 : 0 ≤ (v 0 + r * v 1 + r ^ 4 * v 2) ^ 2 := sq_nonneg _
      have ht2 : 0 ≤ (1 - r ^ 2) * (v 1 + r * (1 + r ^ 2) * v 2) ^ 2 :=
        mul_nonneg h1r2.le (sq_nonneg _)
      have ht3 : 0 ≤ (1 - r ^ 2) * (1 - r ^ 4) * v 2 ^ 2 :=
        mul_nonneg (mul_nonneg h1r2.le h1r4.le) (sq_nonneg _)
      rcases hv' with hv0 | hv1 | hv2
      · by_cases hv2' : v 2 = 0
        · by_cases hv1' : v 1 = 0
          · have hpos1 : 0 < (v 0 + r * v 1 + r ^ 4 * v 2) ^ 2 := by
              simpa [hv1', hv2'] using sq_pos_iff.mpr hv0
            linarith
          · have hpos2 : 0 < (1 - r ^ 2) * (v 1 + r * (1 + r ^ 2) * v 2) ^ 2 := by
              have hsq : 0 < (v 1 + r * (1 + r ^ 2) * v 2) ^ 2 := by
                simpa [hv2'] using sq_pos_iff.mpr hv1'
              exact mul_pos h1r2 hsq
            linarith
        · have hpos3 : 0 < (1 - r ^ 2) * (1 - r ^ 4) * v 2 ^ 2 :=
            mul_pos (mul_pos h1r2 h1r4) (sq_pos_iff.mpr hv2')
          linarith
      · by_cases hv2' : v 2 = 0
        · have hpos2 : 0 < (1 - r ^ 2) * (v 1 + r * (1 + r ^ 2) * v 2) ^ 2 := by
            have hsq : 0 < (v 1 + r * (1 + r ^ 2) * v 2) ^ 2 := by
              simpa [hv2'] using sq_pos_iff.mpr hv1
            exact mul_pos h1r2 hsq
          linarith
        · have hpos3 : 0 < (1 - r ^ 2) * (1 - r ^ 4) * v 2 ^ 2 :=
            mul_pos (mul_pos h1r2 h1r4) (sq_pos_iff.mpr hv2')
          linarith
      · have hpos3 : 0 < (1 - r ^ 2) * (1 - r ^ 4) * v 2 ^ 2 :=
          mul_pos (mul_pos h1r2 h1r4) (sq_pos_iff.mpr hv2)
        linarith
  have hA_tilde : A_tilde.PosDef := hA.submatrix Subtype.val_injective
  have : Nonempty {i : Fin 3 // i ∉ S} := ⟨⟨0, by simp [S]⟩⟩
  refine ⟨hA, prop1_colModifiedMatrix_isUnit hA S (fun _ _ ↦ one_ne_zero),
    colModifiedMatrix_reindex_blockLowerTriMatrix A S,
    lemma2_linftyCondNumber_blockLowerTriMatrix_le hA_tilde.isUnit C⟩

end

end Papers.arxiv_2603_23074
