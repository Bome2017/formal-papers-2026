module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hector Andres Granada Diaz, Simeon Casanova
   Trujillo, Fredy E. Hoyos, "Derivative for Functions $f : G \to H$, Where $G$ Is a Metric
   Divisible Group", arXiv:2601.06130 (v1), https://arxiv.org/abs/2601.06130, DOI:
   https://doi.org/10.3390/math10193559. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2601_06130.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Worked Examples and Intended-Domain Witnesses (`arXiv:2601.06130v1`)

Formalization of Examples 4.5 and 4.6 of Granada Díaz, Casanova Trujillo, and Hoyos
(`arXiv:2601.06130v1`, `template.tex:453-499`), together with non-degenerate intended-domain
witnesses and standing-hypothesis non-vacuity theorems under standard Lean axioms:

1. **Example 4.5 (`X ↦ X^2` on `Matrix (Fin n) (Fin n) ℝ`, `template.tex:453-481`)**:
   - The algebraic factorization `X ^ 2 - A ^ 2 = matrixSqSlope n A X (X - A)`
     (`matrixSq_slope_eq`), pointwise slope convergence `matrixSq_slope_tendsto_pointwise`, and
     Fréchet differentiability `matrixSq_hasFDerivAt` all hold for every `n : ℕ` and `A`.
   - Under `boundedSupAddDist` on `G →ₜ+ G`, `boundedSupAddDist (matrixSqSlope n A X)
     (matrixSqSlope n A A) = 1` whenever `X ≠ A` (`matrixSq_slope_boundedSupAddDist_eq_one`), so
     `matrixSqSlope n A` is discontinuous at `A` for `n > 0` (`not_continuousAt_matrixSqSlope`),
     and in fact `X ↦ X ^ 2` is not Carathéodory differentiable at `A` for any `n > 0` regardless
     of the choice of slope map (`not_addGroupDifferentiableAt_matrixSq`). For `n = 0`, `Matrix
     (Fin 0) (Fin 0) ℝ` is trivial and Carathéodory differentiability holds
     (`matrixSq_hasAddGroupDerivAt_zero`).
2. **Example 4.6 (`x ↦ x^3` on Abelian metric groups, `template.tex:483-499`)**:
   - Exact conjugation factorization `cube_mul_inv_cube_eq_ad` valid in any group `G`, Abelian
     simplification `ad_cube_formula_eq_cube`, continuous homomorphisms `abCubeHom` and
     `addCubeHom`, and Carathéodory differentiability and uniqueness (`abCube_hasGroupDerivAt`,
     `abCube_groupDifferentiableAt`, `abCube_groupDeriv_eq`, `addCube_hasAddGroupDerivAt`,
     `addCube_addGroupDifferentiableAt`, `addCube_addGroupDeriv_eq`).
3. **Intended-domain witnesses and standing-hypothesis non-vacuity**:
   - Concrete evaluations on `ℝ`, `Matrix (Fin 2) (Fin 2) ℝ`, `Multiplicative ℝ`, and `ℂˣ`, plus
     joint satisfiability `standingHypotheses_add_nonvacuous` and
     `standingHypotheses_mul_nonvacuous`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped NNReal Pointwise Uniformity Matrix.Norms.Frobenius

namespace Papers.arxiv_2601_06130

open scoped GroupDerivMetric

private lemma one_le_boundedRatio_add {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hge : 1 / ε ≤ r) :
    1 ≤ boundedRatio r + ε := by
  rw [boundedRatio]
  have h1r : 0 < 1 + r := by linarith
  rw [div_add' _ _ _ h1r.ne', le_div_iff₀ h1r]
  have hεr : 1 ≤ ε * r := by
    have := mul_le_mul_of_nonneg_left hge hε.le
    rwa [mul_one_div_cancel hε.ne'] at this
  linarith

/-! ### 1. Example 4.5: Matrix Squaring on `Matrix (Fin n) (Fin n) ℝ` (`template.tex:453-481`) -/

section Example45

/-- Local bounded supremum metric on continuous endomorphisms of `Matrix (Fin n) (Fin n) ℝ`. -/
local instance instMetricSpaceMatrixAddHom (n : ℕ) :
    MetricSpace (Matrix (Fin n) (Fin n) ℝ →ₜ+ Matrix (Fin n) (Fin n) ℝ) :=
  GroupDerivMetric.boundedSupAddMetricSpace

/-- Slope homomorphism `Y ↦ A * Y + Y * X` for `X ↦ X ^ 2` on `Matrix (Fin n) (Fin n) ℝ`. -/
@[expose] def matrixSqSlope (n : ℕ) (A X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →ₜ+ Matrix (Fin n) (Fin n) ℝ where
  toFun Y := A * Y + Y * X
  map_zero' := by simp
  map_add' Y W := by simp only [mul_add, add_mul]; abel
  continuous_toFun := (continuous_const.mul continuous_id).add (continuous_id.mul continuous_const)

@[simp]
lemma matrixSqSlope_apply (n : ℕ) (A X Y : Matrix (Fin n) (Fin n) ℝ) :
    matrixSqSlope n A X Y = A * Y + Y * X := rfl

/-- Algebraic slope factorization `X ^ 2 - A ^ 2 = matrixSqSlope n A X (X - A)`. -/
theorem matrixSq_slope_eq (n : ℕ) (A X : Matrix (Fin n) (Fin n) ℝ) :
    X ^ 2 - A ^ 2 = matrixSqSlope n A X (X - A) := by
  simp only [matrixSqSlope_apply, sq, mul_sub, sub_mul]
  abel

/-- Pointwise convergence of the matrix squaring slope `X ↦ matrixSqSlope n A X Y` as `X → A`. -/
theorem matrixSq_slope_tendsto_pointwise (n : ℕ) (A Y : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun X ↦ matrixSqSlope n A X Y) (𝓝 A) (𝓝 (matrixSqSlope n A A Y)) := by
  simp only [matrixSqSlope_apply]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)

/-- Fréchet differentiability of `X ↦ X ^ 2` on `Matrix (Fin n) (Fin n) ℝ` with derivative
`Y ↦ A * Y + Y * A`. -/
theorem matrixSq_hasFDerivAt (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X ^ 2)
      ((matrixSqSlope n A A).toAddMonoidHom.toRealLinearMap
        (matrixSqSlope n A A).continuous) A := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.closedBall_mem_nhds (0 : Matrix (Fin n) (Fin n) ℝ) hc] with H hH
  rw [mem_closedBall_zero_iff] at hH
  have hsub : ∀ H : Matrix (Fin n) (Fin n) ℝ, (A + H) ^ 2 - A ^ 2 - (A * H + H * A) = H * H := by
    intro H
    simp only [sq, add_mul, mul_add]
    abel
  change ‖(A + H) ^ 2 - A ^ 2 - (A * H + H * A)‖ ≤ c * ‖H‖
  rw [hsub H]
  calc ‖H * H‖ ≤ ‖H‖ * ‖H‖ := Matrix.frobenius_norm_mul H H
    _ ≤ c * ‖H‖ := mul_le_mul_of_nonneg_right hH (norm_nonneg H)

/-- Whenever `X ≠ A`, the bounded supremum distance between `matrixSqSlope n A X` and
`matrixSqSlope n A A` equals `1`. -/
theorem matrixSq_slope_boundedSupAddDist_eq_one (n : ℕ) (A X : Matrix (Fin n) (Fin n) ℝ)
    (hXA : X ≠ A) :
    boundedSupAddDist (matrixSqSlope n A X) (matrixSqSlope n A A) = 1 := by
  apply le_antisymm (boundedSupAddDist_le_one _ _)
  have hsub : X - A ≠ 0 := sub_ne_zero.mpr hXA
  obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀ : Fin n, (X - A) i₀ j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hsub (Matrix.ext h)
  let Y₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.single i₀ i₀ (1 : ℝ)
  let M₀ : Matrix (Fin n) (Fin n) ℝ := Y₀ * (X - A)
  have hM₀ : M₀ ≠ 0 := by
    intro h0
    have hentry : M₀ i₀ j₀ = (X - A) i₀ j₀ := by
      simp [M₀, Y₀, Matrix.mul_apply, Matrix.single]
    rw [h0, Matrix.zero_apply] at hentry
    exact hij hentry.symm
  have hnorm_pos : 0 < ‖M₀‖ := norm_pos_iff.mpr hM₀
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let r : ℝ := max (1 / ε) 1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hr_ge : 1 / ε ≤ r := le_max_left _ _
  let Y : Matrix (Fin n) (Fin n) ℝ := (r / ‖M₀‖) • Y₀
  have hdist_eq : dist (matrixSqSlope n A X Y) (matrixSqSlope n A A Y) = r := by
    rw [dist_eq_norm]
    have hdiff : matrixSqSlope n A X Y - matrixSqSlope n A A Y = (r / ‖M₀‖) • M₀ := by
      simp only [matrixSqSlope_apply, M₀, Y, Matrix.smul_mul, mul_sub, smul_sub]
      abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr_pos hnorm_pos),
      div_mul_cancel₀ r hnorm_pos.ne']
  have hle_sup : boundedRatio r ≤
    boundedSupAddDist (matrixSqSlope n A X) (matrixSqSlope n A A) := by
    rw [← hdist_eq]
    exact boundedRatio_dist_le_boundedSupAddDist (matrixSqSlope n A X) (matrixSqSlope n A A) Y
  linarith [one_le_boundedRatio_add hr_pos hε hr_ge]

/-- For every `n > 0` and every `A`, `matrixSqSlope n A` fails to be continuous at `A` with respect
to `boundedSupAddDist`. -/
theorem not_continuousAt_matrixSqSlope (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    ¬ ContinuousAt (matrixSqSlope n A) A := by
  intro hcont
  have hnhds := Metric.tendsto_nhds.mp hcont.tendsto (1 / 2) (by norm_num)
  rcases Metric.nhds_basis_ball.eventually_iff.mp hnhds with ⟨δ, hδ_pos, hδ⟩
  have hI_ne : (1 : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := by
    intro h0
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn⟩ ⟨0, hn⟩ = 0 := by rw [h0]; rfl
    simp at h1
  have hI_norm : 0 < ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := norm_pos_iff.mpr hI_ne
  let t : ℝ := (δ / 2) / ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖
  have ht_pos : 0 < t := div_pos (by positivity) hI_norm
  let X : Matrix (Fin n) (Fin n) ℝ := A + t • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hX_ball : X ∈ Metric.ball A δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : X - A = t • (1 : Matrix (Fin n) (Fin n) ℝ) := by simp [X]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      div_mul_cancel₀ (δ / 2) hI_norm.ne']
    linarith
  have hX_ne : X ≠ A := by
    intro hXA
    have h0 : t • (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
      have := sub_eq_zero.mpr hXA
      simpa [X] using this
    rcases smul_eq_zero.mp h0 with ht0 | hI0
    · exact ht_pos.ne' ht0
    · exact hI_ne hI0
  have hlt : boundedSupAddDist (matrixSqSlope n A X) (matrixSqSlope n A A) < 1 / 2 := hδ hX_ball
  rw [matrixSq_slope_boundedSupAddDist_eq_one n A X hX_ne] at hlt
  linarith

/-- For every `n > 0` and every `A : Matrix (Fin n) (Fin n) ℝ`, the squaring map `X ↦ X ^ 2` is
not Carathéodory differentiable at `A` under `boundedSupAddDist`, regardless of the choice of
slope function `φ`. -/
theorem not_addGroupDifferentiableAt_matrixSq (n : ℕ) (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ¬ AddGroupDifferentiableAt (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X ^ 2) A := by
  rintro ⟨_, V, φ, hV, hφ_cont, -, hφ_eq⟩
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  have hI_ne : I ≠ 0 := by
    intro h0
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn⟩ ⟨0, hn⟩ = 0 := by
      change I ⟨0, hn⟩ ⟨0, hn⟩ = 0; rw [h0]; rfl
    simp at h1
  have hI_norm : 0 < ‖I‖ := norm_pos_iff.mpr hI_ne
  have hsmul : ∀ (x : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ),
      φ x (r • Y) = r • φ x Y :=
    fun x r Y ↦ ((φ x).toAddMonoidHom.toRealLinearMap (φ x).continuous).map_smul r Y
  rcases Metric.nhds_basis_ball.mem_iff.mp hV with ⟨ε₀, hε₀_pos, hball⟩
  have hmem_V : ∀ t : ℝ, |t| * ‖I‖ < ε₀ → A + t • I ∈ V := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact ht
  have h_slope_I : ∀ t : ℝ, t ≠ 0 → |t| * ‖I‖ < ε₀ → φ (A + t • I) I = 2 • A + t • I := by
    intro t ht0 ht_lt
    have hfac := hφ_eq (A + t • I) (hmem_V t ht_lt)
    dsimp only at hfac
    rw [add_sub_cancel_left, hsmul (A + t • I) t I] at hfac
    have hsq : (A + t • I) ^ 2 - A ^ 2 = t • (2 • A + t • I) := by
      simp only [sq, add_mul, mul_add, I, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, two_smul, smul_add]
      abel
    rw [hsq] at hfac
    have hinv := congrArg (t⁻¹ • ·) hfac
    simp only [smul_smul, inv_mul_cancel₀ ht0, one_smul] at hinv
    exact hinv.symm
  let s : ℕ → ℝ := fun k ↦ (ε₀ / (2 * ‖I‖)) / ((k : ℝ) + 1)
  have hs_pos : ∀ k : ℕ, 0 < s k := fun k ↦ by positivity
  have hs_lt : ∀ k : ℕ, |s k| * ‖I‖ < ε₀ := by
    intro k
    rw [abs_of_pos (hs_pos k)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hs_le : s k ≤ ε₀ / (2 * ‖I‖) := div_le_self (by positivity) hk1
    calc s k * ‖I‖ ≤ (ε₀ / (2 * ‖I‖)) * ‖I‖ := mul_le_mul_of_nonneg_right hs_le hI_norm.le
      _ = ε₀ / 2 := by field_simp [hI_norm.ne']
      _ < ε₀ := by linarith
  have hs_tend : Tendsto s atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hφA_I : φ A I = 2 • A := by
    have h_line : Tendsto (fun k : ℕ ↦ A + s k • I) atTop (𝓝 A) := by
      have h0 : Tendsto (fun k : ℕ ↦ A + s k • I) atTop (𝓝 (A + (0 : ℝ) • I)) :=
        tendsto_const_nhds.add (hs_tend.smul_const I)
      simpa using h0
    have hlim₁ : Tendsto (fun k : ℕ ↦ φ (A + s k • I) I) atTop (𝓝 (φ A I)) :=
      ((continuous_eval_boundedSupAddDist I).continuousAt.comp hφ_cont).tendsto.comp h_line
    have hseq_eq : (fun k : ℕ ↦ φ (A + s k • I) I) = fun k ↦ 2 • A + s k • I :=
      funext fun k ↦ h_slope_I (s k) (hs_pos k).ne' (hs_lt k)
    have hlim₂ : Tendsto (fun k : ℕ ↦ 2 • A + s k • I) atTop (𝓝 (2 • A)) := by
      have h0 : Tendsto (fun k : ℕ ↦ 2 • A + s k • I) atTop (𝓝 (2 • A + (0 : ℝ) • I)) :=
        tendsto_const_nhds.add (hs_tend.smul_const I)
      simpa using h0
    rw [hseq_eq] at hlim₁
    exact tendsto_nhds_unique hlim₁ hlim₂
  have hnhds := Metric.tendsto_nhds.mp hφ_cont.tendsto (1 / 2) (by norm_num)
  rcases Metric.nhds_basis_ball.eventually_iff.mp hnhds with ⟨δ', hδ'_pos, hδ'⟩
  let t₁ : ℝ := (min ε₀ δ' / 2) / ‖I‖
  have ht₁_pos : 0 < t₁ := div_pos (by positivity) hI_norm
  have ht₁_norm : |t₁| * ‖I‖ = min ε₀ δ' / 2 := by
    rw [abs_of_pos ht₁_pos, div_mul_cancel₀ _ hI_norm.ne']
  have ht₁_lt : |t₁| * ‖I‖ < ε₀ := by linarith [min_le_left ε₀ δ']
  have h_ball' : A + t₁ • I ∈ Metric.ball A δ' := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ht₁_norm]
    linarith [min_le_right ε₀ δ']
  have hlt : boundedSupAddDist (φ (A + t₁ • I)) (φ A) < 1 / 2 := hδ' h_ball'
  have h_one : boundedSupAddDist (φ (A + t₁ • I)) (φ A) = 1 := by
    apply le_antisymm (boundedSupAddDist_le_one _ _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let r : ℝ := max (1 / ε) 1
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hr_ge : 1 / ε ≤ r := le_max_left _ _
    let c : ℝ := r / (t₁ * ‖I‖)
    have hc_pos : 0 < c := div_pos hr_pos (mul_pos ht₁_pos hI_norm)
    have hdist_eq : dist (φ (A + t₁ • I) (c • I)) (φ A (c • I)) = r := by
      rw [dist_eq_norm, hsmul (A + t₁ • I) c I, hsmul A c I,
        h_slope_I t₁ ht₁_pos.ne' ht₁_lt, hφA_I]
      have hdiff : c • (2 • A + t₁ • I) - c • (2 • A) = (c * t₁) • I := by
        rw [smul_add, add_sub_cancel_left, smul_smul]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hc_pos ht₁_pos), mul_assoc,
        div_mul_cancel₀ r (mul_pos ht₁_pos hI_norm).ne']
    have hle_sup : boundedRatio r ≤ boundedSupAddDist (φ (A + t₁ • I)) (φ A) := by
      rw [← hdist_eq]
      exact boundedRatio_dist_le_boundedSupAddDist (φ (A + t₁ • I)) (φ A) (c • I)
    linarith [one_le_boundedRatio_add hr_pos hε hr_ge]
  linarith

/-- For `n = 0`, `Matrix (Fin 0) (Fin 0) ℝ` is trivial (`Subsingleton`), so `X ↦ X ^ 2` is
Carathéodory differentiable at every `A` with derivative `matrixSqSlope 0 A A`. -/
theorem matrixSq_hasAddGroupDerivAt_zero (A : Matrix (Fin 0) (Fin 0) ℝ) :
    HasAddGroupDerivAt (fun X : Matrix (Fin 0) (Fin 0) ℝ ↦ X ^ 2) (matrixSqSlope 0 A A) A := by
  have hconst : matrixSqSlope 0 A = fun _ ↦ matrixSqSlope 0 A A := by
    ext X Y
    simp [Subsingleton.elim X A]
  refine ⟨Set.univ, matrixSqSlope 0 A, univ_mem, ?_, rfl, fun X _ ↦ matrixSq_slope_eq 0 A X⟩
  rw [hconst]
  exact continuousAt_const

end Example45

/-! ### 2. Example 4.6: `x ↦ x ^ 3` on Abelian Metric Groups (`template.tex:483-499`) -/

section Example46

/-- Conjugation map `adMap a x = a * x * a⁻¹` on a group `G`. -/
@[expose] def adMap {G : Type*} [Group G] (a x : G) : G := a * x * a⁻¹

@[simp]
lemma adMap_apply {G : Type*} [Group G] (a x : G) : adMap a x = a * x * a⁻¹ := rfl

lemma continuous_adMap {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (a : G) : Continuous (adMap a) :=
  (continuous_const.mul continuous_id).mul continuous_const

/-- Exact group identity `x ^ 3 * (a ^ 3)⁻¹ = (x * a⁻¹) * adMap a ((x * a⁻¹) * adMap a (x * a⁻¹))`
valid in any (possibly non-Abelian) group `G`. -/
theorem cube_mul_inv_cube_eq_ad {G : Type*} [Group G] (a x : G) :
    x ^ 3 * (a ^ 3)⁻¹ = (x * a⁻¹) * adMap a ((x * a⁻¹) * adMap a (x * a⁻¹)) := by
  simp only [adMap_apply, pow_three]
  group

/-- In an Abelian group `G`, `y * adMap a (y * adMap a y) = y ^ 3`. -/
theorem ad_cube_formula_eq_cube {G : Type*} [CommGroup G] (a y : G) :
    y * adMap a (y * adMap a y) = y ^ 3 := by
  simp only [adMap_apply, mul_inv_cancel_comm, pow_three]

/-- The continuous homomorphism `y ↦ y * adMap a (y * adMap a y)` (`= y ^ 3`) on an Abelian
topological group `G`. -/
@[expose] def abCubeHom {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (a : G) : G →ₜ* G where
  toFun y := y * adMap a (y * adMap a y)
  map_one' := by simp
  map_mul' y z := by
    simp only [ad_cube_formula_eq_cube, mul_pow]
  continuous_toFun :=
    continuous_id.mul ((continuous_adMap a).comp (continuous_id.mul (continuous_adMap a)))

@[simp]
lemma abCubeHom_apply {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (a y : G) : abCubeHom a y = y * adMap a (y * adMap a y) := rfl

/-- Additive counterpart of `abCubeHom`: the continuous additive homomorphism `y ↦ 3 • y` on an
Abelian topological additive group `G`. -/
@[expose] def addCubeHom {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : G →ₜ+ G where
  toFun y := 3 • y
  map_zero' := by simp
  map_add' y z := smul_add 3 y z
  continuous_toFun := continuous_const_smul 3

@[simp]
lemma addCubeHom_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (y : G) : (addCubeHom : G →ₜ+ G) y = 3 • y := rfl

/-- On any Abelian topological metric group `G`, `x ↦ x ^ 3` is Carathéodory differentiable at
every `a : G` with derivative `abCubeHom a`. -/
theorem abCube_hasGroupDerivAt {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G]
    (a : G) : HasGroupDerivAt (fun x : G ↦ x ^ 3) (abCubeHom a) a :=
  ⟨Set.univ, fun _ ↦ abCubeHom a, univ_mem, continuousAt_const, rfl, fun x _ ↦ by
    rw [abCubeHom_apply]
    exact cube_mul_inv_cube_eq_ad a x⟩

theorem abCube_groupDifferentiableAt {G : Type*} [CommGroup G] [MetricSpace G]
    [IsTopologicalGroup G] (a : G) : GroupDifferentiableAt (fun x : G ↦ x ^ 3) a :=
  (abCube_hasGroupDerivAt a).differentiableAt

theorem abCube_groupDeriv_eq {G : Type*} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G]
    [IsDivisibleMetricGroup G] (a : G) : groupDeriv (fun x : G ↦ x ^ 3) a = abCubeHom a :=
  (abCube_hasGroupDerivAt a).groupDeriv_eq

/-- On any Abelian topological additive metric group `G`, `x ↦ 3 • x` is Carathéodory
differentiable at every `a : G` with derivative `addCubeHom`. -/
theorem addCube_hasAddGroupDerivAt {G : Type*} [AddCommGroup G] [MetricSpace G]
    [IsTopologicalAddGroup G] (a : G) :
    HasAddGroupDerivAt (fun x : G ↦ 3 • x) addCubeHom a :=
  ⟨Set.univ, fun _ ↦ addCubeHom, univ_mem, continuousAt_const, rfl, fun x _ ↦ by
    rw [addCubeHom_apply, smul_sub]⟩

theorem addCube_addGroupDifferentiableAt {G : Type*} [AddCommGroup G] [MetricSpace G]
    [IsTopologicalAddGroup G] (a : G) : AddGroupDifferentiableAt (fun x : G ↦ 3 • x) a :=
  (addCube_hasAddGroupDerivAt a).differentiableAt

theorem addCube_addGroupDeriv_eq {G : Type*} [AddCommGroup G] [MetricSpace G]
    [IsTopologicalAddGroup G] [IsAddDivisibleMetricGroup G] (a : G) :
    addGroupDeriv (fun x : G ↦ 3 • x) a = addCubeHom :=
  (addCube_hasAddGroupDerivAt a).addGroupDeriv_eq

end Example46

/-! ### 3. Intended-Domain Witnesses and Standing-Hypothesis Non-Vacuity -/

section Witnesses

/-- Intended-domain witness on `ℝ`: `addGroupDeriv (fun x : ℝ ↦ 3 • x) a = addCubeHom`. -/
theorem realCube_addGroupDeriv_eq (a : ℝ) :
    addGroupDeriv (fun x : ℝ ↦ 3 • x) a = addCubeHom :=
  addCube_addGroupDeriv_eq a

/-- Intended-domain witness on `Matrix (Fin 2) (Fin 2) ℝ`: `addGroupDeriv (fun X ↦ 3 • X) A =
addCubeHom`. -/
theorem matrix2Cube_addGroupDeriv_eq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    addGroupDeriv (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ 3 • X) A = addCubeHom :=
  addCube_addGroupDeriv_eq A

/-- Non-degenerate intended-domain witness on `ℝ` exercising additivity, scalar homogeneity, and
the chain rule (`HasAddGroupDerivAt.add`, `HasAddGroupDerivAt.const_smul`,
`HasAddGroupDerivAt.comp`, and `addGroupDeriv_comp`) at `a = 1`. -/
theorem real_witness_chain_and_linearity :
    let f : ℝ → ℝ := fun x ↦ 2 • x
    let g : ℝ → ℝ := fun x ↦ 3 • x
    AddGroupDifferentiableAt (fun x ↦ f x + g x) 1 ∧
      AddGroupDifferentiableAt (fun x ↦ (5 : ℝ) • g x) 1 ∧
      AddGroupDifferentiableAt (g ∘ f) 1 ∧
      addGroupDeriv (g ∘ f) (1 : ℝ) 1 = 6 := by
  let f : ℝ → ℝ := fun x ↦ 2 • x
  let g : ℝ → ℝ := fun x ↦ 3 • x
  let φf : ℝ →ₜ+ ℝ :=
    { toFun := fun y ↦ 2 • y
      map_zero' := by simp
      map_add' := fun x y ↦ smul_add 2 x y
      continuous_toFun := continuous_const_smul 2 }
  have hf : HasAddGroupDerivAt f φf 1 :=
    ⟨Set.univ, fun _ ↦ φf, univ_mem, continuousAt_const, rfl, fun x _ ↦ by
      change 2 • x - 2 • (1 : ℝ) = 2 • (x - 1)
      rw [smul_sub]⟩
  have hg : HasAddGroupDerivAt g addCubeHom (f 1) := addCube_hasAddGroupDerivAt (f 1)
  have hd : TopologicalAddGroup.IsRightInvariantDist (dist : ℝ → ℝ → ℝ) := fun x y c ↦ by
    simp only [Real.dist_eq, add_sub_add_right_eq_sub]
  have hadd : AddGroupDifferentiableAt (fun x ↦ f x + g x) 1 :=
    (hf.add hd (addCube_hasAddGroupDerivAt 1)).differentiableAt
  have hsmul : AddGroupDifferentiableAt (fun x ↦ (5 : ℝ) • g x) 1 :=
    ((addCube_hasAddGroupDerivAt 1).const_smul (5 : ℝ)).differentiableAt
  have hcomp_at : HasAddGroupDerivAt (g ∘ f) (addCubeHom.comp φf) 1 := hg.comp hd hd hf
  refine ⟨hadd, hsmul, hcomp_at.differentiableAt, ?_⟩
  rw [hcomp_at.addGroupDeriv_eq, ContinuousAddMonoidHom.coe_comp, Function.comp_apply,
    addCubeHom_apply]
  change 3 • (2 • (1 : ℝ)) = 6
  norm_num

/-- Non-degenerate intended-domain witness on `Multiplicative ℝ` (isomorphic to `(ℝ_{>0}, ·)`):
uniqueness of the derivative via `HasGroupDerivAt.unique`, explicit `groupDeriv` evaluation for
`x ↦ x ^ 3`, and a nontrivial evaluation `abCubeHom (ofAdd 1) (ofAdd 2) = ofAdd 6`. -/
theorem multiplicativeReal_witness_uniqueness :
    (∀ (a : Multiplicative ℝ) (φ₁' φ₂' : Multiplicative ℝ →ₜ* Multiplicative ℝ),
      HasGroupDerivAt (fun x : Multiplicative ℝ ↦ x ^ 3) φ₁' a →
      HasGroupDerivAt (fun x : Multiplicative ℝ ↦ x ^ 3) φ₂' a → φ₁' = φ₂') ∧
    (∀ a : Multiplicative ℝ,
      groupDeriv (fun x : Multiplicative ℝ ↦ x ^ 3) a = abCubeHom a) ∧
    abCubeHom (Multiplicative.ofAdd (1 : ℝ)) (Multiplicative.ofAdd (2 : ℝ)) =
      Multiplicative.ofAdd (6 : ℝ) := by
  refine ⟨fun a φ₁' φ₂' h₁ h₂ ↦ h₁.unique h₂, fun a ↦ abCube_groupDeriv_eq a, ?_⟩
  rw [abCubeHom_apply, ad_cube_formula_eq_cube]
  apply Multiplicative.toAdd.injective
  simp only [toAdd_pow, toAdd_ofAdd]
  norm_num

/-- Intended-domain witness on `ℂˣ` equipped with the induced Euclidean metric `d(x, y) =
‖(x : ℂ) - (y : ℂ)‖` via `isGroupMetric_unitsComplex`: satisfies `IsGroupMetric`, supports
`mulHomOfIsGroupMetric` and `invHomOfContinuous`, and makes `x ↦ x ^ 3` Carathéodory
differentiable at `i ∈ ℂˣ`. -/
theorem unitsComplex_witness :
    ∃ (m : MetricSpace ℂˣ),
      (∀ x y : ℂˣ, @dist ℂˣ m.toPseudoMetricSpace.toDist x y = ‖(x : ℂ) - (y : ℂ)‖) ∧
      @IsGroupMetric ℂˣ _ m.toPseudoMetricSpace ∧
      @GroupDifferentiableAt ℂˣ ℂˣ _ m _ m (fun x : ℂˣ ↦ x ^ 3)
        (Units.mk0 Complex.I Complex.I_ne_zero) := by
  let m : MetricSpace ℂˣ :=
    MetricSpace.induced (Units.val : ℂˣ → ℂ) Units.val_injective inferInstance
  let t : TopologicalSpace ℂˣ := m.toUniformSpace.toTopologicalSpace
  have hval : @Continuous ℂˣ ℂ t _ Units.val :=
    @continuous_induced_dom ℂˣ ℂ Units.val inferInstance
  have hcmul : @ContinuousMul ℂˣ t _ := ⟨by
    rw [@continuous_induced_rng ℂˣ ℂ (ℂˣ × ℂˣ) Units.val (fun p ↦ p.1 * p.2) inferInstance
      (@instTopologicalSpaceProd ℂˣ ℂˣ t t)]
    exact (hval.comp (@continuous_fst ℂˣ ℂˣ t t)).mul
      (hval.comp (@continuous_snd ℂˣ ℂˣ t t))⟩
  have hcinv : @ContinuousInv ℂˣ t _ := ⟨by
    change @Continuous ℂˣ ℂˣ t t Inv.inv
    rw [@continuous_induced_rng ℂˣ ℂ ℂˣ Units.val Inv.inv inferInstance t]
    have hinv : (Units.val ∘ (Inv.inv : ℂˣ → ℂˣ)) = fun x : ℂˣ ↦ (x : ℂ)⁻¹ := by
      ext x; exact Units.val_inv_eq_inv_val x
    rw [hinv]
    exact continuousOn_inv₀.comp_continuous hval fun x ↦ x.ne_zero⟩
  have htop : @IsTopologicalGroup ℂˣ t _ := @IsTopologicalGroup.mk ℂˣ t _ hcmul hcinv
  refine ⟨m, fun x y ↦ Complex.dist_eq (x : ℂ) (y : ℂ), isGroupMetric_unitsComplex, ?_⟩
  exact @abCube_groupDifferentiableAt ℂˣ _ m htop (Units.mk0 Complex.I Complex.I_ne_zero)

/-- Joint non-vacuity of all standing and repaired-theorem additive hypotheses on `ℝ` and
`Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem standingHypotheses_add_nonvacuous :
    Nonempty (NontriviallyNormedField ℝ) ∧
    (Nonempty (AddCommGroup ℝ) ∧ Nonempty (MetricSpace ℝ) ∧ IsTopologicalAddGroup ℝ ∧
      LocallyCompactSpace ℝ ∧ Nonempty (IsAddDivisibleMetricGroup ℝ) ∧ IsAddGroupMetric ℝ ∧
      Nonempty (Module ℝ ℝ) ∧ ContinuousSMul ℝ ℝ ∧ IsBoundedSMul ℝ ℝ ∧
      TopologicalAddGroup.IsRightInvariantDist (dist : ℝ → ℝ → ℝ) ∧ Nontrivial ℝ) ∧
    (Nonempty (AddCommGroup (Matrix (Fin 2) (Fin 2) ℝ)) ∧
      Nonempty (MetricSpace (Matrix (Fin 2) (Fin 2) ℝ)) ∧
      IsTopologicalAddGroup (Matrix (Fin 2) (Fin 2) ℝ) ∧
      LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) ∧
      Nonempty (IsAddDivisibleMetricGroup (Matrix (Fin 2) (Fin 2) ℝ)) ∧
      IsAddGroupMetric (Matrix (Fin 2) (Fin 2) ℝ) ∧
      Nonempty (Module ℝ (Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ContinuousSMul ℝ (Matrix (Fin 2) (Fin 2) ℝ) ∧
      IsBoundedSMul ℝ (Matrix (Fin 2) (Fin 2) ℝ) ∧
      TopologicalAddGroup.IsRightInvariantDist
        (dist : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ) ∧
      Nontrivial (Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hlc : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    (inferInstance :
      @LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ)
        Matrix.frobeniusNormedRing.toMetricSpace.toUniformSpace.toTopologicalSpace)
  refine ⟨⟨inferInstance⟩,
    ⟨⟨inferInstance⟩, ⟨inferInstance⟩, inferInstance, inferInstance, ⟨inferInstance⟩,
      inferInstance, ⟨inferInstance⟩, inferInstance, inferInstance,
      fun x y g ↦ by simp only [Real.dist_eq, add_sub_add_right_eq_sub], inferInstance⟩,
    ⟨⟨inferInstance⟩, ⟨inferInstance⟩, inferInstance, hlc,
      ⟨inferInstance⟩, inferInstance, ⟨inferInstance⟩, inferInstance, inferInstance,
      fun x y g ↦ by simp only [dist_eq_norm, add_sub_add_right_eq_sub], ?_⟩⟩
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h00 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by rw [h]; rfl
  simp at h00

/-- Joint non-vacuity of all standing and repaired-theorem multiplicative hypotheses on
`Multiplicative ℝ`. -/
theorem standingHypotheses_mul_nonvacuous :
    Nonempty (CommGroup (Multiplicative ℝ)) ∧ Nonempty (MetricSpace (Multiplicative ℝ)) ∧
      IsTopologicalGroup (Multiplicative ℝ) ∧ LocallyCompactSpace (Multiplicative ℝ) ∧
      Nonempty (IsDivisibleMetricGroup (Multiplicative ℝ)) ∧ IsGroupMetric (Multiplicative ℝ) ∧
      TopologicalGroup.IsRightInvariantDist
        (dist : Multiplicative ℝ → Multiplicative ℝ → ℝ) ∧
      Nontrivial (Multiplicative ℝ) := by
  refine ⟨⟨inferInstance⟩, ⟨inferInstance⟩, inferInstance, inferInstance, ⟨inferInstance⟩,
    inferInstance, fun x y g ↦ ?_, inferInstance⟩
  change dist (Multiplicative.toAdd (x * g)) (Multiplicative.toAdd (y * g)) =
    dist (Multiplicative.toAdd x) (Multiplicative.toAdd y)
  simp only [toAdd_mul, Real.dist_eq, add_sub_add_right_eq_sub]

end Witnesses

end Papers.arxiv_2601_06130
