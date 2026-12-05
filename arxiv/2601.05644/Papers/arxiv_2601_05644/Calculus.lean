module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Immanuel Bomze, Chiara Faccio, Francesco
   Rinaldi, Giovanni Spisso, "The Maximum Clique Problem under Adversarial Uncertainty: a
   min-max approach", arXiv:2601.05644, https://arxiv.org/abs/2601.05644. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2601_05644.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gradients, Fréchet Derivatives, and Euler Homogeneity for Component Objectives

First-order differential calculus for the component penalty functions `gU β γ G` in
Immanuel Bomze, Chiara Faccio, Francesco Rinaldi, and Giovanni Spisso,
*"The Maximum Clique Problem under Adversarial Uncertainty: a min-max approach"*
(`arXiv:2601.05644`, `v1`).

## Main declarations

- Gradients of component objectives: `Papers.arxiv_2601_05644.gradXG`,
  `Papers.arxiv_2601_05644.gradXG_eq_Hux`, `Papers.arxiv_2601_05644.gradYG`,
  `Papers.arxiv_2601_05644.gradG`, `Papers.arxiv_2601_05644.gradG_add`,
  `Papers.arxiv_2601_05644.gradG_smul`, `Papers.arxiv_2601_05644.continuous_gradG`.
- Quadratic Taylor expansion, Fréchet/gradient derivatives, strict differentiability, and Euler
  degree-2 homogeneity: `Papers.arxiv_2601_05644.gU_add_eq`,
  `Papers.arxiv_2601_05644.hasFDerivAt_gU`, `Papers.arxiv_2601_05644.hasGradientAt_gU`,
  `Papers.arxiv_2601_05644.hasStrictFDerivAt_gU`,
  `Papers.arxiv_2601_05644.inner_gradG_self`.

## Source correspondence

Corresponds to `template.tex` Section 2.1 (`\eqref{Hux}`,
gradients `∇_x g_U`, `∇_y g_U`, and Euler's theorem for homogeneous degree-2 quadratic forms in
the proof of Lemma `\ref{kktlem}`).

## Formalization Notes

None.
-/

public section

open Filter Set Finset
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2601_05644

private lemma stateVec_ext {V : Type*} {z₁ z₂ : StateVec V}
    (h1 : ∀ i, z₁.fst i = z₂.fst i) (h2 : ∀ i, z₁.snd i = z₂.snd i) : z₁ = z₂ :=
  WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext h1) (PiLp.ext h2))

section GradY

variable {V : Type*}

/-- `y`-gradient `∇_y g_U(x, y) = -(1 / γ) • y` in `EuclideanSpace ℝ V`. -/
noncomputable def gradYG (γ : ℝ) (y : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  (-(1 / γ)) • y

/-- Definitional unfolding of `gradYG`. -/
theorem gradYG_def (γ : ℝ) (y : EuclideanSpace ℝ V) :
    gradYG γ y = (-(1 / γ)) • y := by
  unfold gradYG; rfl

/-- Coordinate evaluation of `gradYG γ y`. -/
@[simp, grind =]
theorem gradYG_apply (γ : ℝ) (y : EuclideanSpace ℝ V) (i : V) :
    gradYG γ y i = -(1 / γ) * y i := by
  rw [gradYG_def, PiLp.smul_apply, smul_eq_mul]

end GradY

section Gradients

variable {V : Type*} [Fintype V]

/-- `x`-gradient `∇_x g_U(x, y) = 2 * (β * (Ē - U) - U) *ᵥ x` in `EuclideanSpace ℝ V`. -/
noncomputable def gradXG (β : ℝ) (G : SimpleGraph V) (x : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i ↦
    2 * ((β • (denseRegAdj V - regAdj G) - regAdj G) *ᵥ WithLp.ofLp x) i

/-- Definitional unfolding of `gradXG`. -/
theorem gradXG_def (β : ℝ) (G : SimpleGraph V) (x : EuclideanSpace ℝ V) :
    gradXG β G x = WithLp.toLp 2 fun i ↦
      2 * ((β • (denseRegAdj V - regAdj G) - regAdj G) *ᵥ WithLp.ofLp x) i := by
  unfold gradXG; rfl

/-- Coordinate evaluation of `gradXG β G x`. -/
@[simp, grind =]
theorem gradXG_apply (β : ℝ) (G : SimpleGraph V) (x : EuclideanSpace ℝ V) (i : V) :
    gradXG β G x i = 2 * ((β • (denseRegAdj V - regAdj G) - regAdj G) *ᵥ WithLp.ofLp x) i := by
  rw [gradXG_def]

/-- Formula `\eqref{Hux}`: on `x ∈ stdSimplex V`,
`(gradXG β G x) i = β * (2 - x i) - 2 * (1 + β) * (regAdj G *ᵥ x) i`. -/
theorem gradXG_eq_Hux (β : ℝ) (G : SimpleGraph V) {x : EuclideanSpace ℝ V}
    (hx : x ∈ Optimization.stdSimplex V) (i : V) :
    gradXG β G x i = β * (2 - x i) - 2 * (1 + β) * (regAdj G *ᵥ WithLp.ofLp x) i := by
  rw [gradXG_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.sub_mulVec, Pi.sub_apply]
  have hdense : (denseRegAdj V *ᵥ WithLp.ofLp x) i = 1 - (1 / 2 : ℝ) * x i := by
    rw [Matrix.mulVec, dotProduct]
    classical
    have hsum1 : ∑ j : V, denseRegAdj V i j * x j =
        ∑ j : V, (x j - (if i = j then (1 / 2 : ℝ) * x j else 0)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [denseRegAdj_apply]
        by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij]
    rw [hsum1, Finset.sum_sub_distrib, (Optimization.mem_stdSimplex_iff.1 hx).2]
    simp
  rw [hdense]
  ring

/-- Joint gradient `∇ g_U(x, y) = (∇_x g_U(x, y), ∇_y g_U(x, y))` in `StateVec V`. -/
noncomputable def gradG (β γ : ℝ) (G : SimpleGraph V) (z : StateVec V) : StateVec V :=
  WithLp.toLp 2 (gradXG β G z.fst, gradYG γ z.snd)

/-- Definitional unfolding of `gradG`. -/
theorem gradG_def (β γ : ℝ) (G : SimpleGraph V) (z : StateVec V) :
    gradG β γ G z = WithLp.toLp 2 (gradXG β G z.fst, gradYG γ z.snd) := by
  unfold gradG; rfl

/-- First-component projection of `gradG`. -/
@[simp, grind =]
theorem gradG_fst (β γ : ℝ) (G : SimpleGraph V) (z : StateVec V) :
    (gradG β γ G z).fst = gradXG β G z.fst := by
  rw [gradG_def]; rfl

/-- Second-component projection of `gradG`. -/
@[simp, grind =]
theorem gradG_snd (β γ : ℝ) (G : SimpleGraph V) (z : StateVec V) :
    (gradG β γ G z).snd = gradYG γ z.snd := by
  rw [gradG_def]; rfl

/-- Additivity of `gradG β γ G`. -/
theorem gradG_add (β γ : ℝ) (G : SimpleGraph V) (z₁ z₂ : StateVec V) :
    gradG β γ G (z₁ + z₂) = gradG β γ G z₁ + gradG β γ G z₂ := by
  refine stateVec_ext (fun i ↦ ?_) (fun i ↦ ?_)
  · simp only [gradG_fst, WithLp.add_fst, gradXG_apply, PiLp.add_apply, WithLp.ofLp_add,
      Matrix.mulVec_add, Pi.add_apply]
    ring
  · simp only [gradG_snd, WithLp.add_snd, gradYG_apply, PiLp.add_apply]
    ring

/-- Scalar homogeneity of `gradG β γ G`. -/
theorem gradG_smul (β γ : ℝ) (G : SimpleGraph V) (c : ℝ) (z : StateVec V) :
    gradG β γ G (c • z) = c • gradG β γ G z := by
  refine stateVec_ext (fun i ↦ ?_) (fun i ↦ ?_)
  · simp only [gradG_fst, WithLp.smul_fst, gradXG_apply, PiLp.smul_apply, WithLp.ofLp_smul,
      Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [gradG_snd, WithLp.smul_snd, gradYG_apply, PiLp.smul_apply, smul_eq_mul]
    ring

private lemma gU_eq_quadForm_matrix (β γ : ℝ) (G : SimpleGraph V) (w : StateVec V) :
    gU β γ G w = quadForm (β • (denseRegAdj V - regAdj G) - regAdj G) w.fst -
      (1 / (2 * γ)) * ‖w.snd‖ ^ 2 := by
  rw [gU_eq, quadForm_sub (β • (denseRegAdj V - regAdj G)) (regAdj G)]
  have hsm : quadForm (β • (denseRegAdj V - regAdj G)) w.fst =
      β * quadForm (denseRegAdj V - regAdj G) w.fst := by
    simp only [quadForm_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsm, quadForm_sub]
  ring

/-- Exact quadratic expansion `g_U(z + h) = g_U(z) + ⟪gradG β γ G z, h⟫ + g_U(h)`. -/
theorem gU_add_eq (β γ : ℝ) (G : SimpleGraph V) (z h : StateVec V) :
    gU β γ G (z + h) = gU β γ G z + ⟪gradG β γ G z, h⟫ + gU β γ G h := by
  have hsymmM : (β • (denseRegAdj V - regAdj G) - regAdj G).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      denseRegAdj_apply, regAdj_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      rw [G.adj_comm]
  have hquad (M : Matrix V V ℝ) (hM : M.IsSymm) (u v : EuclideanSpace ℝ V) :
      quadForm M (u + v) = quadForm M u +
        2 * dotProduct (M *ᵥ WithLp.ofLp u) (WithLp.ofLp v) + quadForm M v := by
    simp only [quadForm_eq_sum, PiLp.add_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hcomm : ∑ i, ∑ j, M i j * u i * v j = ∑ i, ∑ j, M i j * v i * u j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : M j i = M i j := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hM i) j
      rw [hij]; ring
    have hexp : ∀ i j : V, M i j * (u i + v i) * (u j + v j) =
        M i j * u i * u j + M i j * u i * v j + M i j * v i * u j + M i j * v i * v j :=
      fun i j ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have hdot : ∑ i : V, 2 * ((∑ j : V, M i j * u j) * v i) =
        ∑ i : V, ∑ j : V, M i j * u i * v j + ∑ i : V, ∑ j : V, M i j * v i * u j := by
      rw [← Finset.mul_sum, hcomm]
      have hre : ∑ i : V, (∑ j : V, M i j * u j) * v i =
          ∑ i : V, ∑ j : V, M i j * u i * v j := by
        have h1 : ∑ i : V, (∑ j : V, M i j * u j) * v i =
            ∑ i : V, ∑ j : V, M i j * u j * v i :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
        rw [Finset.sum_comm] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hij : M j i = M i j := by
          simpa [Matrix.transpose_apply] using congr_fun (congr_fun hM i) j
        rw [hij]
      rw [hre, hcomm]; ring
    linarith
  rw [gU_eq_quadForm_matrix β γ G (z + h), gU_eq_quadForm_matrix β γ G z,
    gU_eq_quadForm_matrix β γ G h, WithLp.add_fst, WithLp.add_snd,
    hquad _ hsymmM z.fst h.fst, norm_add_sq_real]
  rw [WithLp.prod_inner_apply]
  change _ = _ + (⟪(gradG β γ G z).fst, h.fst⟫ + ⟪(gradG β γ G z).snd, h.snd⟫) + _
  rw [gradG_fst, gradG_snd]
  have hix : ⟪gradXG β G z.fst, h.fst⟫ =
      2 * dotProduct ((β • (denseRegAdj V - regAdj G) - regAdj G) *ᵥ WithLp.ofLp z.fst)
        (WithLp.ofLp h.fst) := by
    rw [PiLp.inner_apply, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, gradXG_apply]
    ring
  have hiy : ⟪gradYG γ z.snd, h.snd⟫ = -(1 / γ) * ⟪z.snd, h.snd⟫ := by
    simp [gradYG_def, inner_smul_left]
  rw [hix, hiy]
  ring

/-- Continuity of `gradG β γ G`. -/
theorem continuous_gradG (β γ : ℝ) (G : SimpleGraph V) : Continuous (gradG β γ G) := by
  have hfun : gradG β γ G = fun z : StateVec V ↦
      WithLp.toLp 2 (gradXG β G z.fst, gradYG γ z.snd) := by
    ext z; rfl
  rw [hfun]
  refine (WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ V) (EuclideanSpace ℝ V)).comp
    (Continuous.prodMk ?_ ?_)
  · have hgx : (fun z : StateVec V ↦ gradXG β G z.fst) = fun z ↦
        WithLp.toLp 2 fun i ↦
          2 * ∑ j : V, (β • (denseRegAdj V - regAdj G) - regAdj G) i j * z.fst j := by
      ext z i
      simp [gradXG_apply, Matrix.mulVec, dotProduct]
    rw [hgx]
    refine (PiLp.continuous_toLp 2 (fun _ : V ↦ ℝ)).comp
      (continuous_pi fun i ↦ continuous_const.mul ?_)
    exact continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : V ↦ ℝ) j).comp
        (WithLp.continuous_fst 2 (EuclideanSpace ℝ V) (EuclideanSpace ℝ V)))
  · have hgy : (fun z : StateVec V ↦ gradYG γ z.snd) = fun z ↦ (-(1 / γ)) • z.snd := by
      ext z i; simp [gradYG_def]
    rw [hgy]
    exact (continuous_const : Continuous fun _ : StateVec V ↦ -(1 / γ)).smul
      (WithLp.continuous_snd 2 (EuclideanSpace ℝ V) (EuclideanSpace ℝ V))

/-- `gU β γ G` has Fréchet derivative `innerSL ℝ (gradG β γ G z)` at every `z`. -/
theorem hasFDerivAt_gU (β γ : ℝ) (G : SimpleGraph V) (z : StateVec V) :
    HasFDerivAt (gU β γ G) (innerSL ℝ (gradG β γ G z)) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbound : ∃ C ≥ 0, ∀ h : StateVec V, |gU β γ G h| ≤ C * ‖h‖ ^ 2 := by
    have hM : ∃ C₁ ≥ 0, ∀ x : EuclideanSpace ℝ V,
        |quadForm (β • (denseRegAdj V - regAdj G) - regAdj G) x| ≤ C₁ * ‖x‖ ^ 2 := by
      let M := β • (denseRegAdj V - regAdj G) - regAdj G
      refine ⟨∑ i : V, ∑ j : V, |M i j|,
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x ↦ ?_⟩
      rw [quadForm_eq_sum]
      calc |∑ i : V, ∑ j : V, M i j * x i * x j|
          ≤ ∑ i : V, |∑ j : V, M i j * x i * x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : V, ∑ j : V, |M i j * x i * x j| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : V, ∑ j : V, |M i j| * ‖x‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            have hxi : |x i| ≤ ‖x‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
            have hxj : |x j| ≤ ‖x‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
            calc |M i j| * |x i| * |x j| ≤ |M i j| * ‖x‖ * ‖x‖ := by gcongr
              _ = |M i j| * ‖x‖ ^ 2 := by ring
        _ = (∑ i : V, ∑ j : V, |M i j|) * ‖x‖ ^ 2 := by simp only [← Finset.sum_mul]
    obtain ⟨C₁, hC₁, hM_le⟩ := hM
    refine ⟨C₁ + |1 / (2 * γ)|, add_nonneg hC₁ (abs_nonneg _), fun h ↦ ?_⟩
    have hfst : ‖h.fst‖ ≤ ‖h‖ := by
      have hsq : ‖h.fst‖ ^ 2 ≤ ‖h‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖h.snd‖]
      nlinarith [norm_nonneg h.fst, norm_nonneg h]
    have hsnd : ‖h.snd‖ ≤ ‖h‖ := by
      have hsq : ‖h.snd‖ ^ 2 ≤ ‖h‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖h.fst‖]
      nlinarith [norm_nonneg h.snd, norm_nonneg h]
    calc |gU β γ G h|
        ≤ |quadForm (β • (denseRegAdj V - regAdj G) - regAdj G) h.fst| +
            |(1 / (2 * γ)) * ‖h.snd‖ ^ 2| := by
          rw [gU_eq_quadForm_matrix]; exact abs_sub _ _
      _ ≤ C₁ * ‖h.fst‖ ^ 2 + |1 / (2 * γ)| * ‖h.snd‖ ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖h.snd‖)]
          exact add_le_add (hM_le h.fst) le_rfl
      _ ≤ C₁ * ‖h‖ ^ 2 + |1 / (2 * γ)| * ‖h‖ ^ 2 := by gcongr
      _ = (C₁ + |1 / (2 * γ)|) * ‖h‖ ^ 2 := by ring
  obtain ⟨C, hC0, hC⟩ := hbound
  have heq : (fun h : StateVec V ↦ gU β γ G (z + h) - gU β γ G z -
      innerSL ℝ (gradG β γ G z) h) = fun h ↦ gU β γ G h := by
    ext h
    rw [gU_add_eq, innerSL_apply_apply]
    ring
  rw [heq, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : StateVec V)
    (div_pos hc (add_pos_of_nonneg_of_pos hC0 zero_lt_one))] with h hh
  have hhn : ‖h‖ < c / (C + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hc1 : C * ‖h‖ ^ 2 ≤ (C + 1) * ‖h‖ * ‖h‖ := by
    nlinarith [sq_nonneg ‖h‖, norm_nonneg h]
  have hc2 : (C + 1) * ‖h‖ ≤ c := by
    rw [← le_div_iff₀' (by positivity)]
    exact hhn.le
  calc ‖gU β γ G h‖ = |gU β γ G h| := Real.norm_eq_abs _
    _ ≤ C * ‖h‖ ^ 2 := hC h
    _ ≤ (C + 1) * ‖h‖ * ‖h‖ := hc1
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hc2 (norm_nonneg h)

/-- `gU β γ G` has gradient `gradG β γ G z` at every `z`. -/
theorem hasGradientAt_gU (β γ : ℝ) (G : SimpleGraph V) (z : StateVec V) :
    HasGradientAt (gU β γ G) (gradG β γ G z) z :=
  hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_gU β γ G z)

/-- `gU β γ G` has strict Fréchet derivative `innerSL ℝ (gradG β γ G z)` at every `z`. -/
theorem hasStrictFDerivAt_gU (β γ : ℝ) (G : SimpleGraph V) (z : StateVec V) :
    HasStrictFDerivAt (gU β γ G) (innerSL ℝ (gradG β γ G z)) z :=
  hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Eventually.of_forall (hasFDerivAt_gU β γ G))
    ((innerSL ℝ).continuous.continuousAt.comp (continuous_gradG β γ G).continuousAt)

/-- Euler's degree-2 homogeneity identity `⟪∇ g_U(z), z⟫ = 2 * g_U(z)`. -/
theorem inner_gradG_self (β γ : ℝ) (G : SimpleGraph V) (z : StateVec V) :
    ⟪gradG β γ G z, z⟫ = 2 * gU β γ G z := by
  have h := gU_add_eq β γ G z z
  have h2z : gU β γ G (z + z) = 4 * gU β γ G z := by
    have hz2 : z + z = (2 : ℝ) • z := by rw [two_smul]
    rw [hz2]
    have hsm (w : StateVec V) (c : ℝ) : gU β γ G (c • w) = c ^ 2 * gU β γ G w := by
      simp only [gU_eq, WithLp.smul_fst, WithLp.smul_snd, quadForm_eq_sum, PiLp.smul_apply,
        smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have h1 : ∑ i : V, ∑ j : V, (denseRegAdj V - regAdj G) i j * (c * w.fst i) * (c * w.fst j) =
          c ^ 2 * ∑ i : V, ∑ j : V, (denseRegAdj V - regAdj G) i j * w.fst i * w.fst j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : ∑ i : V, ∑ j : V, denseRegAdj V i j * (c * w.fst i) * (c * w.fst j) =
          c ^ 2 * ∑ i : V, ∑ j : V, denseRegAdj V i j * w.fst i * w.fst j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2]; ring
    rw [hsm z 2]; norm_num
  linarith

end Gradients

end Papers.arxiv_2601_05644
