module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Tao, "Counterexamples to Whole-Sequence
   Convergence of Variable-Smoothing Full-Splitting Methods", arXiv:2608.20859,
   https://arxiv.org/abs/2608.20859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20859.BasicCounterexample

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Practical Whitney Extension Criterion and Full-Dimensional Fractional Counterexample

This module formalizes the practical Euclidean $C^{1,1}$ Glaeser–Whitney extension criterion on
subtype maps and the full-dimensional fractional counterexample to whole-sequence convergence of
S-FSPS from Min Tao, *Counterexamples to Whole-Sequence Convergence of Variable-Smoothing
Full-Splitting Methods*, `arXiv:2608.20859`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_20859.practical_whitney_criterion`: practical $C^{1,1}$ Glaeser–Whitney
  extension criterion directly on subtype maps `a : E → ℝ` and
  `v : E → EuclideanSpace ℝ (Fin m)` with universal constant
  `Convex.cWConstant = ((5 + √29) / 2) * (3 + √10) < 32`.
- `Papers.arxiv_2608_20859.fullDimSet`, `Papers.arxiv_2608_20859.fullDimOpA`,
  `Papers.arxiv_2608_20859.fullDimVecB`, `Papers.arxiv_2608_20859.fullDimOpK`,
  `Papers.arxiv_2608_20859.fullDimFuncF`: concrete full-dimensional feasible cylinder
  `[1, 2] × B̄_{ℝ²}`, full-row-rank norm-one operator `A : ℝ³ →L[ℝ] ℝ²`, denominator projection
  `K : ℝ³ →L[ℝ] ℝ¹`, and affine denominator `f(u) = 3 - u_1`.
- `Papers.arxiv_2608_20859.fullDim_sfspsOrbit_induction`: inductive characterization of every
  S-FSPS orbit initialized at `x^0 = (1, p^0)`, `z^0 = (1, 1)`, and `θ_0 > 0`.
- `Papers.arxiv_2608_20859.exists_full_dimensional_counterexample_instance`,
  `Papers.arxiv_2608_20859.full_dimensional_counterexample`: concrete and existential
  full-dimensional fractional counterexamples with nonempty interior, full row rank `A`, and
  nonconstant `f ∘ K`, `g ∘ A`, and `g ∘ A + h` on `S`.

## Source correspondence

Anchored to `FGCounter20260827f.tex`:

- `\label{cor:practical-whitney}` (L1321–1402): `practical_whitney_criterion`.
- `\label{thm:full-dimensional-counterexample}` (L1852–2115): `fullDimSet`, `fullDimOpA`,
  `fullDimVecB`, `fullDimOpK`, `fullDimFuncF`, `fullDim_sfspsOrbit_induction`,
  `exists_full_dimensional_counterexample_instance`, `full_dimensional_counterexample`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2608_20859

/-! ### Practical Euclidean $C^{1,1}$ Whitney extension criterion on subtype maps -/

section PracticalWhitneyCriterion

private theorem whitney_curvature_numer_eq {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (a : E → ℝ) (v : E → EuclideanSpace ℝ (Fin m)) (p q : E) :
    2 * (a p - a q) + ⟪v p + v q, q.1 - p.1⟫_ℝ =
      2 * (a p - a q - ⟪v q, p.1 - q.1⟫_ℝ) - ⟪v p - v q, p.1 - q.1⟫_ℝ := by
  rw [show q.1 - p.1 = -(p.1 - q.1) by abel, inner_neg_right, inner_add_left, inner_sub_left]
  ring

/-- Practical $C^{1,1}$ Glaeser–Whitney extension criterion on subtype maps `a : E → ℝ` and
`v : E → EuclideanSpace ℝ (Fin m)`: if `E` is nonempty, `0 < M`,
`‖v p - v q‖ ≤ M * ‖p - q‖`, and `|a p - a q - ⟪v q, p - q⟫| ≤ M * ‖p - q‖²` for all `p, q : E`,
then there exists a globally differentiable function `H : EuclideanSpace ℝ (Fin m) → ℝ` with
`(Convex.cWConstant * M)`-Lipschitz gradient such that `H|_E = a` and `∇H|_E = v`, where
`Convex.cWConstant = ((5 + √29) / 2) * (3 + √10) < 32` is independent of `m`. -/
theorem practical_whitney_criterion {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (hE : E.Nonempty) (a : E → ℝ) (v : E → EuclideanSpace ℝ (Fin m)) {M : ℝ} (hM : 0 < M)
    (hgrad : ∀ p q : E, ‖v p - v q‖ ≤ M * ‖p.1 - q.1‖)
    (hval : ∀ p q : E, |a p - a q - ⟪v q, p.1 - q.1⟫_ℝ| ≤ M * ‖p.1 - q.1‖ ^ 2) :
    ∃ H : EuclideanSpace ℝ (Fin m) → ℝ,
      E.domRestrict H = a ∧
      E.domRestrict (gradient H) = v ∧
      (∀ p : E, H p.1 = a p ∧ HasGradientAt H (v p) p.1) ∧
      (∀ x, HasGradientAt H (gradient H x) x) ∧
      TauCeti.HasLipschitzGrad (Convex.cWConstant * M) H (gradient H) ∧
      Convex.gradLipConst (gradient H) ≤ Convex.cWConstant * M ∧
      (∀ x y, ‖gradient H x - gradient H y‖ ≤ Convex.cWConstant * M * ‖x - y‖) ∧
      (Convex.cWConstant = ((5 + Real.sqrt 29) / 2) * (3 + Real.sqrt 10) ∧
        Convex.cWConstant < 32) := by
  classical
  let α₀ : EuclideanSpace ℝ (Fin m) → ℝ := Function.extend Subtype.val a 0
  let v₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    Function.extend Subtype.val v 0
  have hα₀ : ∀ p : E, α₀ p.1 = a p := fun p ↦ Subtype.val_injective.extend_apply a 0 p
  have hv₀ : ∀ p : E, v₀ p.1 = v p := fun p ↦ Subtype.val_injective.extend_apply v 0 p
  have hB_le : ∀ p q : E, Convex.glaeserWhitneyCoeffB v₀ p.1 q.1 ≤ M := fun p q ↦ by
    rw [Convex.glaeserWhitneyCoeffB_def, hv₀ p, hv₀ q]
    by_cases hpq : p.1 = q.1
    · simp [hpq, hM.le]
    · exact (div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hpq))).2 (hgrad p q)
  have hA_le : ∀ p q : E, |Convex.glaeserWhitneyCoeffA α₀ v₀ p.1 q.1| ≤ 3 * M := fun p q ↦ by
    by_cases hpq : p.1 = q.1
    · rw [hpq, Convex.glaeserWhitneyCoeffA_self, abs_zero]
      positivity
    · have hn : 0 < ‖p.1 - q.1‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq)
      rw [Convex.glaeserWhitneyCoeffA_def, hα₀ p, hα₀ q, hv₀ p, hv₀ q,
        whitney_curvature_numer_eq a v p q, abs_div, abs_of_pos (sq_pos_of_pos hn)]
      refine (div_le_iff₀ (sq_pos_of_pos hn)).2 ?_
      have hR := hval p q
      have hcs : |⟪v p - v q, p.1 - q.1⟫_ℝ| ≤ M * ‖p.1 - q.1‖ ^ 2 := by
        calc |⟪v p - v q, p.1 - q.1⟫_ℝ|
            ≤ ‖v p - v q‖ * ‖p.1 - q.1‖ := abs_real_inner_le_norm _ _
          _ ≤ (M * ‖p.1 - q.1‖) * ‖p.1 - q.1‖ :=
              mul_le_mul_of_nonneg_right (hgrad p q) hn.le
          _ = M * ‖p.1 - q.1‖ ^ 2 := by ring
      have htri := abs_sub (2 * (a p - a q - ⟪v q, p.1 - q.1⟫_ℝ)) ⟪v p - v q, p.1 - q.1⟫_ℝ
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
  have hGamma_le : Convex.glaeserWhitneyGamma1 E α₀ v₀ ≤ (3 + Real.sqrt 10) * M := by
    refine Real.sSup_le ?_ (by positivity)
    rintro r ⟨s₁, hs₁, s₂, hs₂, _, rfl⟩
    let p : E := ⟨s₁, hs₁⟩
    let q : E := ⟨s₂, hs₂⟩
    have hA := hA_le p q
    have hB := hB_le p q
    have hB_nn := Convex.glaeserWhitneyCoeffB_nonneg v₀ p.1 q.1
    have hsq : Convex.glaeserWhitneyCoeffA α₀ v₀ p.1 q.1 ^ 2 +
        Convex.glaeserWhitneyCoeffB v₀ p.1 q.1 ^ 2 ≤ 10 * M ^ 2 := by
      have ha2 : Convex.glaeserWhitneyCoeffA α₀ v₀ p.1 q.1 ^ 2 ≤ (3 * M) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hA 2
      have hb2 : Convex.glaeserWhitneyCoeffB v₀ p.1 q.1 ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ hB_nn hB 2
      linarith
    have hsqrt : Real.sqrt (Convex.glaeserWhitneyCoeffA α₀ v₀ p.1 q.1 ^ 2 +
        Convex.glaeserWhitneyCoeffB v₀ p.1 q.1 ^ 2) ≤ Real.sqrt 10 * M := by
      calc Real.sqrt (Convex.glaeserWhitneyCoeffA α₀ v₀ p.1 q.1 ^ 2 +
              Convex.glaeserWhitneyCoeffB v₀ p.1 q.1 ^ 2)
          ≤ Real.sqrt (10 * M ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 10 * M := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hM.le]
    change Real.sqrt (Convex.glaeserWhitneyCoeffA α₀ v₀ p.1 q.1 ^ 2 +
        Convex.glaeserWhitneyCoeffB v₀ p.1 q.1 ^ 2) +
      |Convex.glaeserWhitneyCoeffA α₀ v₀ p.1 q.1| ≤ (3 + Real.sqrt 10) * M
    linarith
  have hBdd1 : BddAbove {r : ℝ | ∃ s₁ ∈ E, ∃ s₂ ∈ E, s₁ ≠ s₂ ∧
      r = |α₀ s₂ - α₀ s₁ - ⟪v₀ s₁, s₂ - s₁⟫_ℝ| / ‖s₁ - s₂‖ ^ 2} := by
    refine ⟨M, ?_⟩
    rintro r ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩
    have hn : 0 < ‖s₁ - s₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [hα₀ ⟨s₂, hs₂⟩, hα₀ ⟨s₁, hs₁⟩, hv₀ ⟨s₁, hs₁⟩]
    exact (div_le_iff₀ (sq_pos_of_pos hn)).2
      (by simpa only [norm_sub_rev s₂ s₁] using hval ⟨s₂, hs₂⟩ ⟨s₁, hs₁⟩)
  have hBdd2 : BddAbove {r : ℝ | ∃ s₁ ∈ E, ∃ s₂ ∈ E, s₁ ≠ s₂ ∧
      r = ‖v₀ s₁ - v₀ s₂‖ / ‖s₁ - s₂‖} := by
    refine ⟨M, ?_⟩
    rintro r ⟨s₁, hs₁, s₂, hs₂, _, rfl⟩
    rw [← Convex.glaeserWhitneyCoeffB_def]
    exact hB_le ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
  obtain ⟨_, _, _, _, hH_interp, hH_Lip_mu, _, _, hH_min⟩ :=
    Convex.glaeserWhitney_extension_almostMinimal hE α₀ v₀ hBdd1 hBdd2
  let H : EuclideanSpace ℝ (Fin m) → ℝ := Convex.glaeserWhitneyExtension E α₀ v₀
  have hH_sub : ∀ p : E, H p.1 = a p ∧ HasGradientAt H (v p) p.1 := fun p ↦ by
    obtain ⟨hval_p, hgrad_p⟩ := hH_interp p.1 p.2
    rw [hα₀ p] at hval_p
    rw [hv₀ p] at hgrad_p
    exact ⟨hval_p, hgrad_p⟩
  have hLipConst_le : Convex.gradLipConst (gradient H) ≤ Convex.cWConstant * M := by
    calc Convex.gradLipConst (gradient H)
        ≤ ((5 + Real.sqrt 29) / 2) * Convex.glaeserWhitneyGamma1 E α₀ v₀ := hH_min
      _ ≤ ((5 + Real.sqrt 29) / 2) * ((3 + Real.sqrt 10) * M) :=
          mul_le_mul_of_nonneg_left hGamma_le (by positivity)
      _ = Convex.cWConstant * M := by rw [Convex.cWConstant_def, mul_assoc]
  have hBddL := Convex.bddAbove_gradLipConstSet_of_hasLipschitzGrad hH_Lip_mu
  have hlip_xy : ∀ x y, ‖gradient H x - gradient H y‖ ≤ Convex.cWConstant * M * ‖x - y‖ := by
    intro x y
    by_cases hxy : x = y
    · simp [hxy]
    · have hq : ‖gradient H x - gradient H y‖ / ‖x - y‖ ≤ Convex.gradLipConst (gradient H) :=
        le_csSup hBddL ⟨x, y, hxy, rfl⟩
      exact (div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hxy))).1 (hq.trans hLipConst_le)
  have hHasLip : TauCeti.HasLipschitzGrad (Convex.cWConstant * M) H (gradient H) :=
    ⟨mul_nonneg Convex.cWConstant_pos.le hM.le, hH_Lip_mu.hasFDerivAt, hlip_xy⟩
  refine ⟨H, funext fun p ↦ (hH_sub p).1, funext fun p ↦ (hH_sub p).2.gradient, hH_sub,
    fun x ↦ hasGradientAt_iff_hasFDerivAt.2 (hHasLip.hasFDerivAt x), hHasLip, hLipConst_le,
    hlip_xy, Convex.cWConstant_def, Convex.cWConstant_lt_32⟩

end PracticalWhitneyCriterion

/-! ### Full-dimensional problem data (`fullDimSet`, `fullDimOpA`, `fullDimOpK`, `fullDimFuncF`) -/

section FullDimProblemData

/-- Full-dimensional compact convex feasible cylinder `S = [1, 2] × B̄_{ℝ²} ⊆ ℝ³`. -/
def fullDimSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Set.Icc (1 : ℝ) 2 ∧ proj23 x ∈ closedUnitBall2}

/-- Definitional unfolding of `fullDimSet`. -/
theorem fullDimSet_def :
    fullDimSet = {x | x 0 ∈ Set.Icc (1 : ℝ) 2 ∧ proj23 x ∈ closedUnitBall2} := by rfl

@[simp, grind =]
theorem mem_fullDimSet_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ fullDimSet ↔ x 0 ∈ Set.Icc (1 : ℝ) 2 ∧ proj23 x ∈ closedUnitBall2 := by rfl

theorem lift3_mem_fullDimSet_iff {t : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    lift3 t p ∈ fullDimSet ↔ t ∈ Set.Icc (1 : ℝ) 2 ∧ p ∈ closedUnitBall2 := by
  simp

/-- Inclusion `{1} × S¹ ⊆ [1, 2] × B̄_{ℝ²}`. -/
theorem liftedUnitCircle_subset_fullDimSet : liftedUnitCircle ⊆ fullDimSet := by
  intro x hx
  obtain ⟨hx0, hxp⟩ := mem_liftedUnitCircle_iff.1 hx
  exact ⟨by rw [hx0]; norm_num, unitCircle2_subset_closedUnitBall2 hxp⟩

private theorem continuous_lift3_uncurry :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ lift3 q.1 q.2) := by
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ lift3 q.1 q.2) =
      fun q ↦ q.1 • lift3 1 0 + lift3 0 q.2 := by
    ext ⟨t, p⟩ i
    fin_cases i <;> simp
  rw [heq]
  exact (continuous_fst.smul continuous_const).add ((continuous_lift3 0).comp continuous_snd)

/-- Product-image representation `fullDimSet = uncurry lift3 '' ([1, 2] ×ˢ B̄_{ℝ²})`. -/
theorem fullDimSet_eq_image :
    fullDimSet =
      (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ lift3 q.1 q.2) ''
        (Set.Icc (1 : ℝ) 2 ×ˢ closedUnitBall2) := by
  ext x
  refine ⟨fun ⟨hx0, hxp⟩ ↦ ⟨(x 0, proj23 x), ⟨hx0, hxp⟩, lift3_proj23 x⟩, ?_⟩
  rintro ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩
  exact lift3_mem_fullDimSet_iff.2 ⟨ht, hp⟩

/-- Nonemptiness of `fullDimSet`. -/
theorem fullDimSet_nonempty : fullDimSet.Nonempty :=
  ⟨lift3 1 0, by simp⟩

/-- Convexity of `fullDimSet`. -/
theorem convex_fullDimSet : Convex ℝ fullDimSet := by
  intro x ⟨hx0, hxp⟩ y ⟨hy0, hyp⟩ a b ha hb hab
  refine ⟨?_, ?_⟩
  · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      convex_Icc (1 : ℝ) 2 hx0 hy0 ha hb hab
  · rw [proj23_add, proj23_smul, proj23_smul]
    exact convex_closedUnitBall2 hxp hyp ha hb hab

/-- Compactness of `fullDimSet`. -/
theorem isCompact_fullDimSet : IsCompact fullDimSet := by
  rw [fullDimSet_eq_image]
  exact (isCompact_Icc.prod isCompact_closedUnitBall2).image continuous_lift3_uncurry

/-- Closedness of `fullDimSet`. -/
theorem isClosed_fullDimSet : IsClosed fullDimSet :=
  isCompact_fullDimSet.isClosed

/-- Nonempty interior `(interior fullDimSet).Nonempty`, witnessed by
`Metric.ball (lift3 (3 / 2) 0) (1 / 4) ⊆ fullDimSet`. -/
theorem interior_fullDimSet_nonempty : (interior fullDimSet).Nonempty := by
  refine ⟨lift3 (3 / 2) 0, mem_interior.2 ⟨Metric.ball (lift3 (3 / 2) 0) (1 / 4), ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hsub : x - lift3 (3 / 2) 0 = lift3 (x 0 - 3 / 2) (proj23 x) := by
    conv_lhs => rw [← lift3_proj23 x, ← lift3_sub, sub_zero]
  have hsq : (x 0 - 3 / 2) ^ 2 + ‖proj23 x‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    rw [← norm_lift3_sq, ← hsub]
    exact pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero
  have hx0_sq : (x 0 - 3 / 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    linarith [sq_nonneg ‖proj23 x‖]
  have hx0_abs : |x 0 - 3 / 2| ≤ 1 / 4 := by
    simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] using sq_le_sq.1 hx0_sq
  have hp_le : ‖proj23 x‖ ≤ 1 := by
    have hp_sq : ‖proj23 x‖ ^ 2 ≤ 1 ^ 2 := by
      nlinarith [sq_nonneg (x 0 - 3 / 2)]
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 hp_sq
  rw [abs_le] at hx0_abs
  exact ⟨⟨by linarith, by linarith⟩, mem_closedUnitBall2.2 hp_le⟩

/-- Metric projection onto `fullDimSet = [1, 2] × B̄_{ℝ²}` decouples across `[1, 2]` and
`closedUnitBall2`. -/
theorem metricProj_fullDimSet (x : EuclideanSpace ℝ (Fin 3)) :
    Optimization.metricProj fullDimSet x =
      lift3 (Optimization.metricProj (Set.Icc (1 : ℝ) 2) (x 0))
        (Optimization.metricProj closedUnitBall2 (proj23 x)) := by
  have hIcc_ne : (Set.Icc (1 : ℝ) 2).Nonempty := ⟨1, le_rfl, by norm_num⟩
  set t₀ := Optimization.metricProj (Set.Icc (1 : ℝ) 2) (x 0)
  set q₀ := Optimization.metricProj closedUnitBall2 (proj23 x)
  have ht₀ : t₀ ∈ Set.Icc (1 : ℝ) 2 :=
    Optimization.metricProj_mem hIcc_ne isClosed_Icc (convex_Icc 1 2) (x 0)
  have hq₀ : q₀ ∈ closedUnitBall2 :=
    Optimization.metricProj_mem closedUnitBall2_nonempty isClosed_closedUnitBall2
      convex_closedUnitBall2 (proj23 x)
  symm
  rw [Optimization.eq_metricProj_iff fullDimSet_nonempty isClosed_fullDimSet convex_fullDimSet]
  refine ⟨lift3_mem_fullDimSet_iff.2 ⟨ht₀, hq₀⟩, fun y ⟨hy0, hyp⟩ ↦ ?_⟩
  have hx_eq : x - lift3 t₀ q₀ = lift3 (x 0 - t₀) (proj23 x - q₀) := by
    conv_lhs => rw [← lift3_proj23 x, ← lift3_sub]
  have hy_eq : y - lift3 t₀ q₀ = lift3 (y 0 - t₀) (proj23 y - q₀) := by
    conv_lhs => rw [← lift3_proj23 y, ← lift3_sub]
  rw [hx_eq, hy_eq, inner_lift3]
  have h1 : (x 0 - t₀) * (y 0 - t₀) ≤ 0 := by
    have hvi := Optimization.inner_sub_metricProj_le_zero hIcc_ne isClosed_Icc
      (convex_Icc (1 : ℝ) 2) (x 0) hy0
    rw [RCLike.inner_apply, conj_trivial] at hvi
    linarith
  have h2 : ⟪proj23 x - q₀, proj23 y - q₀⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero closedUnitBall2_nonempty isClosed_closedUnitBall2
      convex_closedUnitBall2 (proj23 x) hyp
  linarith

/-- Clamping identity `Proj_{fullDimSet}(t, p) = (1, p)` whenever `t ≤ 1` and `p ∈ B̄_{ℝ²}`. -/
theorem metricProj_fullDimSet_lift3_of_le_one {t : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (ht : t ≤ 1) (hp : p ∈ closedUnitBall2) :
    Optimization.metricProj fullDimSet (lift3 t p) = lift3 1 p := by
  rw [metricProj_fullDimSet, lift3_apply_zero, proj23_lift3,
    metricProj_Icc_of_le_left (by norm_num : (1 : ℝ) ≤ 2) ht,
    Optimization.metricProj_eq_self hp]

/-- Outward normal-cone inclusion `(c, 0, 0) ∈ N_{fullDimSet}(x)` whenever `x ∈ fullDimSet`,
`x 0 = 1`, and `c ≤ 0`. -/
theorem lift3_zero_mem_normalCone_fullDimSet {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ fullDimSet) (hx0 : x 0 = 1) {c : ℝ} (hc : c ≤ 0) :
    lift3 c 0 ∈ Optimization.normalCone fullDimSet x := by
  rw [Optimization.mem_normalCone_iff]
  refine ⟨hx, fun y hy ↦ ?_⟩
  have hsub : y - x = lift3 (y 0 - 1) (proj23 y - proj23 x) := by
    conv_lhs => rw [← lift3_proj23 y, ← lift3_proj23 x, hx0, ← lift3_sub]
  rw [hsub, inner_lift3, inner_zero_left, add_zero]
  exact mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.2 hy.1.1)

private theorem fullDimOpA_sos_identity (x : EuclideanSpace ℝ (Fin 3)) :
    9 * ‖x‖ ^ 2 -
        9 * ‖(WithLp.toLp 2 ![(2 * x 0 + x 1) / 3, (2 * x 0 + x 2) / 3] :
            EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      (x 0 - 2 * (x 1 + x 2)) ^ 2 + 4 * (x 1 - x 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Full-row-rank continuous linear operator `A : ℝ³ →L[ℝ] ℝ²` given by
`A(x_0, x_1, x_2) = ((2 x_0 + x_1) / 3, (2 x_0 + x_2) / 3)`. -/
noncomputable def fullDimOpA : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 ![(2 * x 0 + x 1) / 3, (2 * x 0 + x 2) / 3]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp <;> ring }
    1 (fun x ↦ by
      change ‖(WithLp.toLp 2 ![(2 * x 0 + x 1) / 3, (2 * x 0 + x 2) / 3] :
        EuclideanSpace ℝ (Fin 2))‖ ≤ 1 * ‖x‖
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      have hsos := fullDimOpA_sos_identity x
      nlinarith [sq_nonneg (x 0 - 2 * (x 1 + x 2)), sq_nonneg (x 1 - x 2)])

/-- Definitional unfolding of `fullDimOpA`. -/
theorem fullDimOpA_def (x : EuclideanSpace ℝ (Fin 3)) :
    fullDimOpA x = WithLp.toLp 2 ![(2 * x 0 + x 1) / 3, (2 * x 0 + x 2) / 3] := by rfl

@[simp, grind =]
theorem fullDimOpA_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    fullDimOpA x 0 = (2 * x 0 + x 1) / 3 := by rfl

@[simp, grind =]
theorem fullDimOpA_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    fullDimOpA x 1 = (2 * x 0 + x 2) / 3 := by rfl

/-- `fullDimOpA` is nonzero. -/
theorem fullDimOpA_ne_zero : fullDimOpA ≠ 0 := by
  intro h0
  have h := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    T (lift3 1 0) 0) h0
  simp at h

/-- Exact operator norm `‖fullDimOpA‖ = 1`, attained along `(4, 1, 1)`. -/
@[simp]
theorem norm_fullDimOpA : ‖fullDimOpA‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound fullDimOpA zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have hsos := fullDimOpA_sos_identity x
    rw [← fullDimOpA_def x] at hsos
    nlinarith [sq_nonneg (x 0 - 2 * (x 1 + x 2)), sq_nonneg (x 1 - x 2)]
  · let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4, 1, 1]
    have hw_sq : ‖w‖ ^ 2 = 18 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      norm_num [w]
    have hw_pos : 0 < ‖w‖ := by
      by_contra hle
      have h0 : ‖w‖ = 0 := le_antisymm (not_lt.1 hle) (norm_nonneg _)
      norm_num [h0] at hw_sq
    have hAw_sq : ‖fullDimOpA w‖ ^ 2 = 18 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [fullDimOpA_apply_zero, fullDimOpA_apply_one, w, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    have hAw_eq : ‖fullDimOpA w‖ = ‖w‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hAw_sq.trans hw_sq.symm)
    have hle := fullDimOpA.le_opNorm w
    rw [hAw_eq] at hle
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) hw_pos

/-- Surjectivity (full row rank) of `fullDimOpA`. -/
theorem surjective_fullDimOpA : Function.Surjective fullDimOpA := by
  intro u
  refine ⟨lift3 0 (3 • u), ?_⟩
  ext i
  fin_cases i <;> simp

/-- The linear range of `fullDimOpA` is the entire codomain `ℝ²`. -/
theorem range_fullDimOpA : LinearMap.range fullDimOpA.toLinearMap = ⊤ :=
  LinearMap.range_eq_top.2 surjective_fullDimOpA

/-- Full row rank `rank(fullDimOpA) = 2`. -/
theorem finrank_range_fullDimOpA :
    Module.finrank ℝ (LinearMap.range fullDimOpA.toLinearMap) = 2 := by
  rw [range_fullDimOpA, finrank_top, finrank_euclideanSpace_fin]

/-- Step-size denominator identity `sfspsDelta fullDimOpA 1 2 (gammaSeq K₀) k = deltaSeq K₀ k`. -/
theorem sfspsDelta_fullDimOpA (K₀ k : ℕ) :
    sfspsDelta fullDimOpA 1 2 (gammaSeq K₀) k = deltaSeq K₀ k := by
  rw [sfspsDelta_def, norm_fullDimOpA, gammaSeq_def, deltaSeq_def]
  rcases ne_or_eq ((k : ℝ) + K₀) 0 with hne | h0
  · field_simp [hne]
    ring
  · rw [h0]
    norm_num

/-- Linear-form vector `b = (4 / 3, 1 / 3, 1 / 3) ∈ ℝ³` satisfying `A^*(1, 1) = b`. -/
noncomputable def fullDimVecB : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![4 / 3, 1 / 3, 1 / 3]

/-- Definitional unfolding of `fullDimVecB`. -/
theorem fullDimVecB_def : fullDimVecB = WithLp.toLp 2 ![4 / 3, 1 / 3, 1 / 3] := by rfl

@[simp, grind =]
theorem fullDimVecB_apply_zero : fullDimVecB 0 = 4 / 3 := by rfl

@[simp, grind =]
theorem fullDimVecB_apply_one : fullDimVecB 1 = 1 / 3 := by rfl

@[simp, grind =]
theorem fullDimVecB_apply_two : fullDimVecB 2 = 1 / 3 := by rfl

/-- Adjoint identity `fullDimOpA.adjoint (1, 1) = (4 / 3, 1 / 3, 1 / 3)`. -/
@[simp]
theorem fullDimOpA_adjoint_ones :
    fullDimOpA.adjoint (WithLp.toLp 2 ![1, 1]) = fullDimVecB := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    fullDimOpA_apply_zero, fullDimOpA_apply_one, fullDimVecB_apply_zero, fullDimVecB_apply_one,
    fullDimVecB_apply_two]
  ring

private theorem coord_abs_le_one_of_mem_fullDimSet {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ fullDimSet) : |x 1| ≤ 1 ∧ |x 2| ≤ 1 := by
  have hp : ‖proj23 x‖ ^ 2 ≤ 1 := by
    have h := mem_closedUnitBall2.1 hx.2
    nlinarith [norm_nonneg (proj23 x)]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, proj23_apply_zero, proj23_apply_one] at hp
  have h1 : |x 1| ≤ 1 := by
    simpa only [abs_one] using sq_le_sq.1 (by linarith [sq_nonneg (x 2)] : x 1 ^ 2 ≤ 1 ^ 2)
  have h2 : |x 2| ≤ 1 := by
    simpa only [abs_one] using sq_le_sq.1 (by linarith [sq_nonneg (x 1)] : x 2 ^ 2 ≤ 1 ^ 2)
  exact ⟨h1, h2⟩

/-- First coordinate lower bound `1 / 3 ≤ (A x)_0` for every `x ∈ fullDimSet`. -/
theorem one_third_le_fullDimOpA_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ fullDimSet) :
    1 / 3 ≤ fullDimOpA x 0 := by
  have hx1 := (abs_le.1 (coord_abs_le_one_of_mem_fullDimSet hx).1).1
  have hx0 := hx.1.1
  rw [fullDimOpA_apply_zero]
  linarith

/-- Second coordinate lower bound `1 / 3 ≤ (A x)_1` for every `x ∈ fullDimSet`. -/
theorem one_third_le_fullDimOpA_one {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ fullDimSet) :
    1 / 3 ≤ fullDimOpA x 1 := by
  have hx2 := (abs_le.1 (coord_abs_le_one_of_mem_fullDimSet hx).2).1
  have hx0 := hx.1.1
  rw [fullDimOpA_apply_one]
  linarith

/-- On `fullDimSet`, `‖A x‖₁ = ⟪fullDimVecB, x⟫_ℝ` in `EReal`. -/
theorem l1Norm2_fullDimOpA_of_mem {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ fullDimSet) :
    l1Norm2 (fullDimOpA x) = (⟪fullDimVecB, x⟫_ℝ : EReal) := by
  have h0 : 0 ≤ fullDimOpA x 0 := by linarith [one_third_le_fullDimOpA_zero hx]
  have h1 : 0 ≤ fullDimOpA x 1 := by linarith [one_third_le_fullDimOpA_one hx]
  rw [l1Norm2_apply, abs_of_nonneg h0, abs_of_nonneg h1, EReal.coe_eq_coe_iff]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    fullDimOpA_apply_zero, fullDimOpA_apply_one, fullDimVecB_apply_zero, fullDimVecB_apply_one,
    fullDimVecB_apply_two]
  ring

/-- Real-valued form `(l1Norm2 (fullDimOpA x)).toReal = ⟪fullDimVecB, x⟫_ℝ` on `fullDimSet`. -/
theorem toReal_l1Norm2_fullDimOpA_of_mem {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ fullDimSet) :
    (l1Norm2 (fullDimOpA x)).toReal = ⟪fullDimVecB, x⟫_ℝ := by
  rw [l1Norm2_fullDimOpA_of_mem hx, EReal.toReal_coe]

/-- Singleton subdifferential `∂ l1Norm2 (A x) = {(1, 1)}` for every `x ∈ fullDimSet`. -/
theorem subdifferential_l1Norm2_fullDimOpA {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ fullDimSet) :
    TauCeti.subdifferential (innerₗ _) l1Norm2 (fullDimOpA x) = {WithLp.toLp 2 ![1, 1]} :=
  subdifferential_l1Norm2_of_pos
    (by linarith [one_third_le_fullDimOpA_zero hx])
    (by linarith [one_third_le_fullDimOpA_one hx])

/-- Exact subgradient distance `dist(0, ∂ l1Norm2 (A x)) = √2` for every `x ∈ fullDimSet`. -/
theorem infDist_zero_subdifferential_l1Norm2_fullDimOpA {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ fullDimSet) :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin 2))
      (TauCeti.subdifferential (innerₗ _) l1Norm2 (fullDimOpA x)) = Real.sqrt 2 :=
  infDist_zero_subdifferential_l1Norm2_of_pos
    (by linarith [one_third_le_fullDimOpA_zero hx])
    (by linarith [one_third_le_fullDimOpA_one hx])

/-- First-coordinate projection operator `K : ℝ³ →L[ℝ] ℝ¹` given by `K(x_0, x_1, x_2) = (x_0)`. -/
noncomputable def fullDimOpK : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i; simp
      map_smul' := fun c x ↦ by ext i; fin_cases i; simp }
    1 (fun x ↦ by
      change ‖(WithLp.toLp 2 ![x 0] : EuclideanSpace ℝ (Fin 1))‖ ≤ 1 * ‖x‖
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
        Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero]
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)])

/-- Definitional unfolding of `fullDimOpK`. -/
theorem fullDimOpK_def (x : EuclideanSpace ℝ (Fin 3)) :
    fullDimOpK x = WithLp.toLp 2 ![x 0] := by rfl

@[simp, grind =]
theorem fullDimOpK_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    fullDimOpK x 0 = x 0 := by rfl

/-- `fullDimOpK` is nonzero. -/
theorem fullDimOpK_ne_zero : fullDimOpK ≠ 0 := by
  intro h0
  have h := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 1) ↦
    T (lift3 1 0) 0) h0
  simp at h

/-- Adjoint identity `fullDimOpK.adjoint y = (y 0, 0, 0)`. -/
@[simp]
theorem fullDimOpK_adjoint_apply (y : EuclideanSpace ℝ (Fin 1)) :
    fullDimOpK.adjoint y = lift3 (y 0) 0 := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  conv_rhs => rw [← lift3_proj23 x, inner_lift3]
  simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
    fullDimOpK_apply_zero, inner_zero_left, add_zero]
  ring

/-- Image identity `K(fullDimSet) = {u ∈ ℝ¹ | u_0 ∈ [1, 2]}`. -/
theorem image_fullDimOpK_fullDimSet :
    fullDimOpK '' fullDimSet = {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Set.Icc (1 : ℝ) 2} := by
  ext u
  refine ⟨?_, fun hu ↦ ⟨lift3 (u 0) 0, lift3_mem_fullDimSet_iff.2 ⟨hu, by simp⟩, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx.1
  · ext i
    fin_cases i
    simp

/-- Affine denominator potential `f(u) = (3 - u_0 : EReal)` on `ℝ¹`. -/
noncomputable def fullDimFuncF (u : EuclideanSpace ℝ (Fin 1)) : EReal :=
  ((3 - u 0 : ℝ) : EReal)

/-- Definitional unfolding of `fullDimFuncF`. -/
theorem fullDimFuncF_def :
    fullDimFuncF = fun u : EuclideanSpace ℝ (Fin 1) ↦ ((3 - u 0 : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem fullDimFuncF_apply (u : EuclideanSpace ℝ (Fin 1)) :
    fullDimFuncF u = ((3 - u 0 : ℝ) : EReal) := by rfl

theorem toReal_fullDimFuncF (u : EuclideanSpace ℝ (Fin 1)) :
    (fullDimFuncF u).toReal = 3 - u 0 := by
  rw [fullDimFuncF_apply, EReal.toReal_coe]

/-- Properness of `fullDimFuncF`. -/
theorem isProperPotential_fullDimFuncF : VariationalAnalysis.IsProperPotential fullDimFuncF :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩

/-- Epigraphical convexity of `fullDimFuncF`. -/
theorem convex_epigraph_fullDimFuncF :
    Convex ℝ {q : EuclideanSpace ℝ (Fin 1) × ℝ | fullDimFuncF q.1 ≤ q.2} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  change fullDimFuncF _ ≤ _ at hq₁ hq₂ ⊢
  rw [fullDimFuncF_apply, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
  change 3 - (a • q₁.1 + b • q₂.1) 0 ≤ a * q₁.2 + b * q₂.2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith

/-- Lower semicontinuity of `fullDimFuncF`. -/
theorem lowerSemicontinuous_fullDimFuncF : LowerSemicontinuous fullDimFuncF := by
  have hcont : Continuous fullDimFuncF :=
    EReal.continuous_coe_iff.2 (continuous_const.sub (PiLp.continuous_apply 2 _ 0))
  exact hcont.lowerSemicontinuous

/-- Constant singleton subdifferential `∂ fullDimFuncF u = {(-1)}` on `ℝ¹`. -/
@[simp]
theorem subdifferential_fullDimFuncF (u : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.subdifferential (innerₗ _) fullDimFuncF u = {WithLp.toLp 2 ![-1]} := by
  ext v
  rw [fullDimFuncF_def, TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    have hplus := hv (WithLp.toLp 2 ![u 0 + 1])
    have hminus := hv (WithLp.toLp 2 ![u 0 - 1])
    simp only [innerₗ_apply_apply, PiLp.inner_apply, Fin.sum_univ_one, PiLp.sub_apply,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero] at hplus hminus
    have hv0 : v 0 = -1 := by linarith
    ext i
    fin_cases i
    simpa using hv0
  · rintro rfl w
    simp only [innerₗ_apply_apply, PiLp.inner_apply, Fin.sum_univ_one, PiLp.sub_apply,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero]
    linarith

/-- Strict positivity `0 < f(K x)` (with `f(K x) ∈ [1, 2]`) for every `x ∈ fullDimSet`. -/
theorem fullDimFuncF_comp_pos_on_fullDimSet {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ fullDimSet) : (0 : EReal) < fullDimFuncF (fullDimOpK x) := by
  rw [fullDimFuncF_apply, fullDimOpK_apply_zero, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  linarith [hx.1.2]

end FullDimProblemData

/-! ### Orbit induction and full-dimensional counterexample theorem -/

section FullDimCounterexampleTheorem

private theorem gammaSeq_lt_one_third {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) :
    gammaSeq K₀ k < 1 / 3 := by
  have h5 : (5 : ℝ) < K₀ := by
    linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0), hK.1]
  rw [gammaSeq_def]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])

private theorem dual_prox_fullDim_eq_ones {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ closedUnitBall2) :
    VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ _) l1Norm2)
      (Real.toNNReal (gammaSeq K₀ k))⁻¹
      ((gammaSeq K₀ k)⁻¹ • fullDimOpA (lift3 1 p)) = WithLp.toLp 2 ![1, 1] := by
  have hγ_pos : 0 < gammaSeq K₀ k := (gammaSeq_isSFSPSSchedule hK).pos k
  have hγ_lt : gammaSeq K₀ k < 1 / 3 := gammaSeq_lt_one_third hK k
  have hτ_pos : 0 < (Real.toNNReal (gammaSeq K₀ k))⁻¹ :=
    inv_pos.2 (Real.toNNReal_pos.2 hγ_pos)
  have hx_mem : lift3 1 p ∈ fullDimSet :=
    lift3_mem_fullDimSet_iff.2 ⟨⟨le_rfl, by norm_num⟩, hp⟩
  have hinv_gt : 3 < (gammaSeq K₀ k)⁻¹ := by
    have hlt := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 3) hγ_pos).2 hγ_lt
    norm_num at hlt
    exact hlt
  rw [proximalOp_fenchelConjugate_l1Norm2 hτ_pos]
  ext i
  rw [metricProj_unitBoxSymm2_apply]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · have ha0 := one_third_le_fullDimOpA_zero hx_mem
    exact metricProj_Icc_of_le_right (a := -1) (by norm_num) (by nlinarith)
  · have ha1 := one_third_le_fullDimOpA_one hx_mem
    exact metricProj_Icc_of_le_right (a := -1) (by norm_num) (by nlinarith)

private theorem smoothedPotentialReal_fullDim_eq {h₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {c₀ : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (γ : ℝ) :
    smoothedPotentialReal fullDimOpA l1Norm2
        (fun w ↦ (h₀ (proj23 w) + c₀) - ⟪fullDimVecB, w⟫_ℝ)
        (lift3 1 p) (WithLp.toLp 2 ![1, 1]) γ =
      h₀ p + c₀ - γ := by
  let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hz_mem : z₁ ∈ unitBoxSymm2 := by
    rw [mem_unitBoxSymm2_iff]
    constructor <;> simp [z₁]
  have hz_sq : ‖z₁‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [z₁]
  have hinner : ⟪z₁, fullDimOpA (lift3 1 p)⟫_ℝ = ⟪fullDimVecB, lift3 1 p⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, fullDimOpA_adjoint_ones]
  rw [smoothedPotentialReal_def, fenchelConjugate_l1Norm2,
    Optimization.erealIndicator_of_mem hz_mem, EReal.toReal_zero, proj23_lift3]
  change ⟪z₁, fullDimOpA (lift3 1 p)⟫_ℝ - 0 +
      (h₀ p + c₀ - ⟪fullDimVecB, lift3 1 p⟫_ℝ) - (γ / 2) * ‖z₁‖ ^ 2 = h₀ p + c₀ - γ
  rw [hinner, hz_sq]
  ring

private theorem primal_step_arg_fullDim_eq {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀)
    {h₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {c₀ : ℝ}
    (hh_grad : ∀ w, gradient (fun u ↦ (h₀ (proj23 u) + c₀) - ⟪fullDimVecB, u⟫_ℝ) w =
      lift3 0 (gradient h₀ (proj23 w)) - fullDimVecB)
    (h₀_spiral_grad : ∀ k, HasGradientAt h₀ (jetGrad η K₀ k) (spiralPt η K₀ k))
    (k : ℕ) (θ_k : ℝ) :
    let h := fun u : EuclideanSpace ℝ (Fin 3) ↦ (h₀ (proj23 u) + c₀) - ⟪fullDimVecB, u⟫_ℝ
    lift3 1 (spiralPt η K₀ k) +
        (θ_k / sfspsDelta fullDimOpA 1 2 (gammaSeq K₀) k) •
          fullDimOpK.adjoint (WithLp.toLp 2 ![-1]) -
        (1 / sfspsDelta fullDimOpA 1 2 (gammaSeq K₀) k) •
          gradient h (lift3 1 (spiralPt η K₀ k)) -
        (1 / sfspsDelta fullDimOpA 1 2 (gammaSeq K₀) k) •
          fullDimOpA.adjoint (WithLp.toLp 2 ![1, 1]) =
      lift3 (1 - alphaSeq K₀ k * θ_k) (spiralPt η K₀ (k + 1)) := by
  intro h
  have hδ_pos : 0 < deltaSeq K₀ k := by
    have h5 : (0 : ℝ) < K₀ := (Real.exp_pos 4).trans hK.1
    rw [deltaSeq_def]
    positivity
  have hα_ne : alphaSeq K₀ k ≠ 0 := by
    rw [alphaSeq_def]
    exact inv_ne_zero hδ_pos.ne'
  have hstep2 : spiralPt η K₀ k - alphaSeq K₀ k • jetGrad η K₀ k = spiralPt η K₀ (k + 1) := by
    rw [jetGrad_def, smul_inv_smul₀ hα_ne]
    abel
  have hgrad_sum : gradient h (lift3 1 (spiralPt η K₀ k)) +
      fullDimOpA.adjoint (WithLp.toLp 2 ![1, 1]) = lift3 0 (jetGrad η K₀ k) := by
    rw [hh_grad, proj23_lift3, (h₀_spiral_grad k).gradient, fullDimOpA_adjoint_ones,
      sub_add_cancel]
  have htheta_div : θ_k / deltaSeq K₀ k = alphaSeq K₀ k * θ_k := by
    rw [alphaSeq_def, div_eq_inv_mul]
  rw [sfspsDelta_fullDimOpA, one_div, ← alphaSeq_def, htheta_div, sub_sub, ← smul_add, hgrad_sum,
    fullDimOpK_adjoint_apply]
  simp only [Matrix.cons_val_zero]
  rw [← lift3_smul, ← lift3_smul, mul_neg, mul_one, mul_zero, smul_zero, ← lift3_add, ← lift3_sub,
    add_zero, sub_zero, hstep2]
  ring_nf

/-- Two-part inductive characterization of S-FSPS orbits on the full-dimensional instance: for any
S-FSPS orbit `(x, y, z, θ)` initialized at `x 0 = (1, p^0)`, `z 0 = (1, 1)`, and arbitrary
`θ 0 > 0`, every iterate `k ≥ 0` satisfies `(1)_k` `x k = (1, p^k)` and `(2)_k` `0 < θ k`,
together with `z k = (1, 1)` and `θ (k + 1) = (h₀ (p^{k+1}) + c₀ - γ_k) / 2`. -/
theorem fullDim_sfspsOrbit_induction {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀)
    {h₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {c₀ : ℝ}
    (hh_hat_ge : ∀ u ∈ closedUnitBall2, 3 ≤ h₀ u + c₀)
    (hh_grad : ∀ w, gradient (fun u ↦ (h₀ (proj23 u) + c₀) - ⟪fullDimVecB, u⟫_ℝ) w =
      lift3 0 (gradient h₀ (proj23 w)) - fullDimVecB)
    (h₀_spiral_grad : ∀ k, HasGradientAt h₀ (jetGrad η K₀ k) (spiralPt η K₀ k))
    {x : ℕ → EuclideanSpace ℝ (Fin 3)}
    {y : ℕ → EuclideanSpace ℝ (Fin 1)}
    {z : ℕ → EuclideanSpace ℝ (Fin 2)}
    {θ : ℕ → ℝ}
    (hOrbit : IsSFSPSOrbit fullDimSet fullDimOpA fullDimOpK l1Norm2 fullDimFuncF
      (fun u ↦ (h₀ (proj23 u) + c₀) - ⟪fullDimVecB, u⟫_ℝ) 1 2 (gammaSeq K₀) x y z θ)
    (hx0 : x 0 = lift3 1 (spiralPt η K₀ 0))
    (hz0 : z 0 = WithLp.toLp 2 ![1, 1]) :
    (∀ k, x k = lift3 1 (spiralPt η K₀ k) ∧ 0 < θ k ∧ z k = WithLp.toLp 2 ![1, 1]) ∧
      ∀ k, θ (k + 1) = (h₀ (spiralPt η K₀ (k + 1)) + c₀ - gammaSeq K₀ k) / 2 := by
  have htheta_formula : ∀ k,
      x (k + 1) = lift3 1 (spiralPt η K₀ (k + 1)) →
      z (k + 1) = WithLp.toLp 2 ![1, 1] →
      θ (k + 1) = (h₀ (spiralPt η K₀ (k + 1)) + c₀ - gammaSeq K₀ k) / 2 := by
    intro k hxk1 hzk1
    rw [hOrbit.theta_succ_eq k, hxk1, hzk1, smoothedPotentialReal_fullDim_eq,
      toReal_fullDimFuncF, fullDimOpK_apply_zero, lift3_apply_zero]
    norm_num
  have hind : ∀ k, x k = lift3 1 (spiralPt η K₀ k) ∧ 0 < θ k ∧ z k = WithLp.toLp 2 ![1, 1] := by
    intro k
    induction k with
    | zero => exact ⟨hx0, hOrbit.theta_zero_pos, hz0⟩
    | succ k ih =>
      obtain ⟨hxk, hθk, hzk⟩ := ih
      have hyk1 : y (k + 1) = WithLp.toLp 2 ![-1] := by
        have hm := hOrbit.y_succ_mem k
        rwa [subdifferential_fullDimFuncF, Set.mem_singleton_iff] at hm
      have hα_pos : 0 < alphaSeq K₀ k := by
        have h5 : (0 : ℝ) < K₀ := (Real.exp_pos 4).trans hK.1
        rw [alphaSeq_def, deltaSeq_def]
        positivity
      have hxk1 : x (k + 1) = lift3 1 (spiralPt η K₀ (k + 1)) := by
        rw [hOrbit.x_succ_eq k, hxk, hyk1, hzk,
          primal_step_arg_fullDim_eq hK hh_grad h₀_spiral_grad k (θ k)]
        exact metricProj_fullDimSet_lift3_of_le_one
          (by linarith [mul_pos hα_pos hθk]) (spiralPt_mem_closedUnitBall2 hK (k + 1))
      have hzk1 : z (k + 1) = WithLp.toLp 2 ![1, 1] := by
        rw [hOrbit.z_succ_eq k, hxk1]
        exact dual_prox_fullDim_eq_ones hK k _ (spiralPt_mem_closedUnitBall2 hK (k + 1))
      have hθk1 : 0 < θ (k + 1) := by
        rw [htheta_formula k hxk1 hzk1]
        have hge3 := hh_hat_ge (spiralPt η K₀ (k + 1)) (spiralPt_mem_closedUnitBall2 hK (k + 1))
        have hlt := gammaSeq_lt_one_third hK k
        linarith
      exact ⟨hxk1, hθk1, hzk1⟩
  exact ⟨hind, fun k ↦ htheta_formula k (hind (k + 1)).1 (hind (k + 1)).2.2⟩

/-- Concrete full-dimensional fractional counterexample realization on
`(fullDimSet, fullDimOpA, fullDimOpK, l1Norm2, fullDimFuncF)` with `L_h = 1`, `ℓ = √2`, `χ = 2`,
and `γ = gammaSeq K₀`. -/
theorem exists_full_dimensional_counterexample_instance :
    ∃ (η : ℝ) (K₀ : ℕ) (h : EuclideanSpace ℝ (Fin 3) → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 3))
      (y : ℕ → EuclideanSpace ℝ (Fin 1))
      (z : ℕ → EuclideanSpace ℝ (Fin 2))
      (θ : ℕ → ℝ),
      0 < η ∧ η ≤ 1 / 2 ∧ HasValidK0 η K₀ ∧
      (∀ k, x k = lift3 1 (spiralPt η K₀ k)) ∧
      (∀ k, y k = WithLp.toLp 2 ![-1]) ∧
      (∀ k, z k = WithLp.toLp 2 ![1, 1]) ∧
      (∀ k, z k ≠ 0) ∧
      (∀ k, 0 < θ k) ∧
      StandingAssumption fullDimSet fullDimOpA fullDimOpK l1Norm2 fullDimFuncF
        h 1 (Real.sqrt 2) ∧
      (∃ x₁ ∈ fullDimSet, ∃ x₂ ∈ fullDimSet,
        fullDimFuncF (fullDimOpK x₁) ≠ fullDimFuncF (fullDimOpK x₂)) ∧
      (∃ x₁ ∈ fullDimSet, ∃ x₂ ∈ fullDimSet,
        (fullDimFuncF (fullDimOpK x₁)).toReal ≠ (fullDimFuncF (fullDimOpK x₂)).toReal) ∧
      (∃ x₁ ∈ fullDimSet, ∃ x₂ ∈ fullDimSet,
        l1Norm2 (fullDimOpA x₁) ≠ l1Norm2 (fullDimOpA x₂)) ∧
      (∃ x₁ ∈ fullDimSet, ∃ x₂ ∈ fullDimSet,
        (l1Norm2 (fullDimOpA x₁)).toReal ≠ (l1Norm2 (fullDimOpA x₂)).toReal) ∧
      (∃ x₁ ∈ fullDimSet, ∃ x₂ ∈ fullDimSet,
        l1Norm2 (fullDimOpA x₁) + (h x₁ : EReal) ≠
          l1Norm2 (fullDimOpA x₂) + (h x₂ : EReal)) ∧
      (∃ x₁ ∈ fullDimSet, ∃ x₂ ∈ fullDimSet,
        (l1Norm2 (fullDimOpA x₁)).toReal + h x₁ ≠
          (l1Norm2 (fullDimOpA x₂)).toReal + h x₂) ∧
      IsSFSPSOrbit fullDimSet fullDimOpA fullDimOpK l1Norm2 fullDimFuncF h 1 2
        (gammaSeq K₀) x y z θ ∧
      {x_bar | MapClusterPt x_bar atTop x} = liftedUnitCircle ∧
      ({x_bar | MapClusterPt x_bar atTop x}).Infinite ∧
      ¬ Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖) atTop atTop ∧
      (¬ ∃ x_lim, Tendsto x atTop (𝓝 x_lim)) ∧
      (∀ x_bar ∈ {x_bar | MapClusterPt x_bar atTop x},
        IsLimitingLiftedStationary fullDimSet fullDimOpA fullDimOpK l1Norm2 fullDimFuncF
          h x_bar) ∧
      Summable (fun k ↦ (gammaSeq K₀ k) ^ 2) := by
  obtain ⟨η, K₀, h₀, hη₀, hη₁, hK, h₀_spiral, h₀_circle, h₀_grad, h₀_lip⟩ :=
    exists_spiral_whitney_potential
  have h₀_cont : Continuous h₀ :=
    continuous_iff_continuousAt.2 fun u ↦ (h₀_grad u).differentiableAt.continuousAt
  obtain ⟨p_min, _, hp_min⟩ :=
    isCompact_closedUnitBall2.exists_isMinOn closedUnitBall2_nonempty h₀_cont.continuousOn
  let c₀ : ℝ := 3 - h₀ p_min
  have hc₀_ge3 : 3 ≤ c₀ := by
    have h0_mem : unitVec 0 ∈ closedUnitBall2 :=
      unitCircle2_subset_closedUnitBall2 (by simp [mem_unitCircle2])
    have hmin_le0 : h₀ p_min ≤ 0 :=
      (hp_min h0_mem).trans_eq (h₀_circle (unitVec 0) (by simp [mem_unitCircle2])).1
    dsimp only [c₀]
    linarith
  have hc₀_pos : 0 < c₀ := by linarith
  let h_hat : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ h₀ u + c₀
  have hh_hat_ge3 : ∀ u ∈ closedUnitBall2, 3 ≤ h_hat u := fun u hu ↦ by
    have hle : h₀ p_min ≤ h₀ u := hp_min hu
    dsimp only [h_hat, c₀]
    linarith
  let h : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ h_hat (proj23 w) - ⟪fullDimVecB, w⟫_ℝ
  have hh_hasGrad : ∀ w, HasGradientAt h (lift3 0 (gradient h₀ (proj23 w)) - fullDimVecB) w := by
    intro w
    have h1 := hasGradientAt_comp_proj23 (h₀_grad (proj23 w))
    have h2 : HasGradientAt (fun u ↦ ⟪fullDimVecB, u⟫_ℝ) fullDimVecB w := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) fullDimVecB).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt] at h1 h2 ⊢
    exact ((h1.add_const c₀).sub h2).congr_fderiv (by simp)
  have hh_grad_eq : ∀ w, gradient h w = lift3 0 (gradient h₀ (proj23 w)) - fullDimVecB :=
    fun w ↦ (hh_hasGrad w).gradient
  have hh_lip : ∀ u v, ‖gradient h u - gradient h v‖ ≤ 1 * ‖u - v‖ := fun u v ↦ by
    rw [hh_grad_eq u, hh_grad_eq v, sub_sub_sub_cancel_right, norm_lift3_sub_lift3_same]
    exact (h₀_lip (proj23 u) (proj23 v)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [proj23_sub] using norm_proj23_le (u - v))
        zero_le_one)
  have hnumer_real : ∀ w ∈ fullDimSet, (l1Norm2 (fullDimOpA w)).toReal + h w = h_hat (proj23 w) :=
    fun w hw ↦ by
      rw [toReal_l1Norm2_fullDimOpA_of_mem hw]
      dsimp only [h]
      ring
  have hnumer_ereal : ∀ w ∈ fullDimSet,
      l1Norm2 (fullDimOpA w) + (h w : EReal) = (h_hat (proj23 w) : EReal) := fun w hw ↦ by
    rw [l1Norm2_fullDimOpA_of_mem hw, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    dsimp only [h]
    ring
  let x : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ lift3 1 (spiralPt η K₀ k)
  let y : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![-1]
  let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
  let θ : ℕ → ℝ := Nat.rec 1 fun k _ ↦ (h_hat (spiralPt η K₀ (k + 1)) - gammaSeq K₀ k) / 2
  have hz_ne : ∀ k, z k ≠ 0 := fun k hk ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hk
    simp [z] at h0
  have hθ_pos : ∀ k, 0 < θ k
    | 0 => zero_lt_one
    | k + 1 => by
      change 0 < (h_hat (spiralPt η K₀ (k + 1)) - gammaSeq K₀ k) / 2
      have hge3 := hh_hat_ge3 (spiralPt η K₀ (k + 1)) (spiralPt_mem_closedUnitBall2 hK (k + 1))
      have hlt := gammaSeq_lt_one_third hK k
      linarith
  have hStanding :
      StandingAssumption fullDimSet fullDimOpA fullDimOpK l1Norm2 fullDimFuncF
        h 1 (Real.sqrt 2) := by
    refine
      { S_nonempty := fullDimSet_nonempty
        S_convex := convex_fullDimSet
        S_compact := isCompact_fullDimSet
        A_ne_zero := fullDimOpA_ne_zero
        K_ne_zero := fullDimOpK_ne_zero
        g_proper := isProperPotential_l1Norm2
        g_convex := convex_epigraph_l1Norm2
        g_lsc := lowerSemicontinuous_l1Norm2
        f_proper := isProperPotential_fullDimFuncF
        f_convex := convex_epigraph_fullDimFuncF
        f_lsc := lowerSemicontinuous_fullDimFuncF
        L_h_nonneg := zero_le_one
        h_smooth_nbhd := ⟨Set.univ, isOpen_univ, subset_univ _,
          fun w _ ↦ by rw [hh_grad_eq w]; exact hh_hasGrad w, fun u _ v _ ↦ hh_lip u v⟩
        K_image_subset_interior := by
          have hdom : {u : EuclideanSpace ℝ (Fin 1) | fullDimFuncF u ≠ ⊤} = Set.univ :=
            Set.eq_univ_of_forall fun u ↦ EReal.coe_ne_top _
          rw [hdom, interior_univ]
          exact subset_univ _
        f_pos_on_KS := fun w hw ↦ fullDimFuncF_comp_pos_on_fullDimSet hw
        S_inter_dom_g_nonempty := ⟨lift3 1 0, by simp, l1Norm2_ne_top _⟩
        inf_numer_pos := by
          refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by norm_num : (0 : ℝ) < 3))
            (le_iInf fun w ↦ ?_)
          rw [hnumer_ereal w.1 w.2, EReal.coe_le_coe_iff]
          exact hh_hat_ge3 (proj23 w.1) w.2.2
        A_image_subset_dom_subdiff := fun w hw ↦ by
          rw [subdifferential_l1Norm2_fullDimOpA hw]
          exact Set.singleton_nonempty _
        ell_pos := Real.sqrt_pos.2 zero_lt_two
        dist_subdiff_le := fun w hw ↦
          (infDist_zero_subdifferential_l1Norm2_fullDimOpA hw).le }
  have hOrbit : IsSFSPSOrbit fullDimSet fullDimOpA fullDimOpK l1Norm2 fullDimFuncF h 1 2
      (gammaSeq K₀) x y z θ := by
    have hα_pos : ∀ k, 0 < alphaSeq K₀ k := fun k ↦ by
      have h5 : (0 : ℝ) < K₀ := (Real.exp_pos 4).trans hK.1
      rw [alphaSeq_def, deltaSeq_def]
      positivity
    refine
      { schedule := gammaSeq_isSFSPSSchedule hK
        one_lt_chi := one_lt_two
        theta_zero_pos := zero_lt_one
        L_h_pos := zero_lt_one
        x_zero_mem := lift3_mem_fullDimSet_iff.2
          ⟨⟨le_rfl, by norm_num⟩, spiralPt_mem_closedUnitBall2 hK 0⟩
        y_succ_mem := fun k ↦ by simp [y]
        x_succ_eq := fun k ↦ by
          dsimp only [x, y, z]
          rw [primal_step_arg_fullDim_eq hK hh_grad_eq (fun j ↦ (h₀_spiral j).2) k (θ k)]
          exact (metricProj_fullDimSet_lift3_of_le_one
            (by linarith [mul_pos (hα_pos k) (hθ_pos k)])
            (spiralPt_mem_closedUnitBall2 hK (k + 1))).symm
        z_succ_eq := fun k ↦
          (dual_prox_fullDim_eq_ones hK k _ (spiralPt_mem_closedUnitBall2 hK (k + 1))).symm
        theta_succ_eq := fun k ↦ by
          dsimp only [x, z]
          rw [smoothedPotentialReal_fullDim_eq, toReal_fullDimFuncF, fullDimOpK_apply_zero,
            lift3_apply_zero]
          change θ (k + 1) = (h_hat (spiralPt η K₀ (k + 1)) - gammaSeq K₀ k) / (3 - 1)
          norm_num [θ] }
  have hclust : {x_bar | MapClusterPt x_bar atTop x} = liftedUnitCircle :=
    clusterPts_lift3_spiralPt_eq hη₀ hK
  have hclust_inf : ({x_bar | MapClusterPt x_bar atTop x}).Infinite := by
    rw [hclust]
    exact liftedUnitCircle_infinite
  have hstat : ∀ x_bar ∈ {x_bar | MapClusterPt x_bar atTop x},
      IsLimitingLiftedStationary fullDimSet fullDimOpA fullDimOpK l1Norm2 fullDimFuncF
        h x_bar := by
    intro x_bar hx_bar
    rw [hclust] at hx_bar
    obtain ⟨hx_bar0, hx_bar2⟩ := mem_liftedUnitCircle_iff.1 hx_bar
    have hx_mem : x_bar ∈ fullDimSet := liftedUnitCircle_subset_fullDimSet hx_bar
    rw [isLimitingLiftedStationary_iff_normalCone]
    refine ⟨hx_mem, fullDimFuncF_comp_pos_on_fullDimSet hx_mem,
      WithLp.toLp 2 ![1, 1], ?_, WithLp.toLp 2 ![-1], ?_,
      lift3 (-c₀ / 2) 0, lift3_zero_mem_normalCone_fullDimSet hx_mem hx_bar0 (by linarith), ?_⟩
    · rw [subdifferential_l1Norm2_fullDimOpA hx_mem]
      exact rfl
    · rw [subdifferential_fullDimFuncF]
      exact rfl
    · have hf_val : (fullDimFuncF (fullDimOpK x_bar)).toReal = 2 := by
        rw [toReal_fullDimFuncF, fullDimOpK_apply_zero, hx_bar0]
        norm_num
      have hgrad_bar : gradient h x_bar = -fullDimVecB := by
        rw [hh_grad_eq x_bar, (h₀_circle (proj23 x_bar) hx_bar2).2.gradient, lift3_zero_zero,
          zero_sub]
      have hnum_bar : (l1Norm2 (fullDimOpA x_bar)).toReal + h x_bar = c₀ := by
        rw [hnumer_real x_bar hx_mem]
        dsimp only [h_hat]
        rw [(h₀_circle (proj23 x_bar) hx_bar2).1, zero_add]
      rw [hf_val, fullDimOpA_adjoint_ones, hgrad_bar, add_neg_cancel, zero_add, hnum_bar,
        fullDimOpK_adjoint_apply]
      ext i
      fin_cases i <;> simp
      ring
  have hw1_mem : lift3 1 0 ∈ fullDimSet := by simp
  have hw2_mem : lift3 2 0 ∈ fullDimSet := by simp
  have hf_nc_real : ∃ x₁ ∈ fullDimSet, ∃ x₂ ∈ fullDimSet,
      (fullDimFuncF (fullDimOpK x₁)).toReal ≠ (fullDimFuncF (fullDimOpK x₂)).toReal :=
    ⟨lift3 1 0, hw1_mem, lift3 2 0, hw2_mem, by norm_num [toReal_fullDimFuncF]⟩
  have hf_nc_ereal : ∃ x₁ ∈ fullDimSet, ∃ x₂ ∈ fullDimSet,
      fullDimFuncF (fullDimOpK x₁) ≠ fullDimFuncF (fullDimOpK x₂) :=
    ⟨lift3 1 0, hw1_mem, lift3 2 0, hw2_mem, by norm_num⟩
  have hg_nc_real : ∃ x₁ ∈ fullDimSet, ∃ x₂ ∈ fullDimSet,
      (l1Norm2 (fullDimOpA x₁)).toReal ≠ (l1Norm2 (fullDimOpA x₂)).toReal := by
    refine ⟨lift3 1 0, hw1_mem, lift3 2 0, hw2_mem, ?_⟩
    rw [toReal_l1Norm2_fullDimOpA_of_mem hw1_mem, toReal_l1Norm2_fullDimOpA_of_mem hw2_mem]
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    norm_num
  have hg_nc_ereal : ∃ x₁ ∈ fullDimSet, ∃ x₂ ∈ fullDimSet,
      l1Norm2 (fullDimOpA x₁) ≠ l1Norm2 (fullDimOpA x₂) := by
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hg_nc_real
    exact ⟨x₁, hx₁, x₂, hx₂, fun heq ↦ hne (congrArg EReal.toReal heq)⟩
  have hgAh_nc_real : ∃ x₁ ∈ fullDimSet, ∃ x₂ ∈ fullDimSet,
      (l1Norm2 (fullDimOpA x₁)).toReal + h x₁ ≠
        (l1Norm2 (fullDimOpA x₂)).toReal + h x₂ := by
    let q₀ : EuclideanSpace ℝ (Fin 3) := lift3 1 (unitVec 0)
    have hq₀_mem : q₀ ∈ fullDimSet :=
      liftedUnitCircle_subset_fullDimSet (lift3_mem_liftedUnitCircle_iff.2 ⟨rfl, by simp⟩)
    have hx₀_mem : x 0 ∈ fullDimSet := hOrbit.x_zero_mem
    refine ⟨q₀, hq₀_mem, x 0, hx₀_mem, ?_⟩
    rw [hnumer_real q₀ hq₀_mem, hnumer_real (x 0) hx₀_mem]
    dsimp only [q₀, x, h_hat]
    rw [proj23_lift3, proj23_lift3, (h₀_circle (unitVec 0) (by simp)).1, (h₀_spiral 0).1,
      zero_add]
    have ha0_pos : 0 < jetVal η K₀ 0 := jetVal_pos hη₀ hη₁ hK 0
    linarith
  have hgAh_nc_ereal : ∃ x₁ ∈ fullDimSet, ∃ x₂ ∈ fullDimSet,
      l1Norm2 (fullDimOpA x₁) + (h x₁ : EReal) ≠
        l1Norm2 (fullDimOpA x₂) + (h x₂ : EReal) := by
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hgAh_nc_real
    refine ⟨x₁, hx₁, x₂, hx₂, ?_⟩
    rw [hnumer_ereal x₁ hx₁, hnumer_ereal x₂ hx₂, ne_eq, EReal.coe_eq_coe_iff]
    rwa [hnumer_real x₁ hx₁, hnumer_real x₂ hx₂] at hne
  exact ⟨η, K₀, h, x, y, z, θ, hη₀, hη₁, hK, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, hz_ne,
    hθ_pos, hStanding, hf_nc_ereal, hf_nc_real, hg_nc_ereal, hg_nc_real, hgAh_nc_ereal,
    hgAh_nc_real, hOrbit, hclust, hclust_inf, not_summable_norm_lift3_spiralPt_succ_sub hη₀ hK,
    tendsto_sum_norm_lift3_spiralPt_succ_sub_atTop hη₀ hK,
    not_exists_tendsto_lift3_spiralPt hη₀ hK, hstat, gammaSeq_sq_summable K₀⟩

/-- Full-dimensional fractional counterexample theorem: there exists a structured fractional
problem instance `(S, A, K, g, f, h)` satisfying `StandingAssumption` such that `interior S` is
nonempty, `A` has full row rank (`Surjective A` and `rank(A) = 2`) with `‖A‖ = 1`, each of
`f ∘ K`, `g ∘ A`, and `g ∘ A + h` is nonconstant on `S`, and a square-summable S-FSPS schedule `γ`
generates an S-FSPS orbit `(x, y, z, θ)` with `z^k ≠ 0` and `θ_k > 0` whose primal cluster set is
`{1} × S¹` (infinite), whose step lengths satisfy `∑_{k=0}^∞ ‖x^{k+1} - x^k‖ = +∞` so `{x^k}`
diverges, and for which every cluster point is a limiting lifted stationary point. -/
theorem full_dimensional_counterexample :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 3)))
      (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (K : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 2) → EReal)
      (f : EuclideanSpace ℝ (Fin 1) → EReal)
      (h : EuclideanSpace ℝ (Fin 3) → ℝ)
      (γ : ℕ → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 3))
      (y : ℕ → EuclideanSpace ℝ (Fin 1))
      (z : ℕ → EuclideanSpace ℝ (Fin 2))
      (θ : ℕ → ℝ),
      StandingAssumption S A K g f h 1 (Real.sqrt 2) ∧
      (interior S).Nonempty ∧
      Function.Surjective A ∧
      Module.finrank ℝ (LinearMap.range A.toLinearMap) = 2 ∧
      ‖A‖ = 1 ∧
      (∃ x₁ ∈ S, ∃ x₂ ∈ S, f (K x₁) ≠ f (K x₂)) ∧
      (∃ x₁ ∈ S, ∃ x₂ ∈ S, (f (K x₁)).toReal ≠ (f (K x₂)).toReal) ∧
      (∃ x₁ ∈ S, ∃ x₂ ∈ S, g (A x₁) ≠ g (A x₂)) ∧
      (∃ x₁ ∈ S, ∃ x₂ ∈ S, (g (A x₁)).toReal ≠ (g (A x₂)).toReal) ∧
      (∃ x₁ ∈ S, ∃ x₂ ∈ S, g (A x₁) + (h x₁ : EReal) ≠ g (A x₂) + (h x₂ : EReal)) ∧
      (∃ x₁ ∈ S, ∃ x₂ ∈ S, (g (A x₁)).toReal + h x₁ ≠ (g (A x₂)).toReal + h x₂) ∧
      IsSFSPSOrbit S A K g f h 1 2 γ x y z θ ∧
      (∀ k, z k ≠ 0) ∧
      (∀ k, 0 < θ k) ∧
      {x_bar | MapClusterPt x_bar atTop x} = liftedUnitCircle ∧
      ({x_bar | MapClusterPt x_bar atTop x}).Infinite ∧
      ¬ Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖) atTop atTop ∧
      (¬ ∃ x_lim, Tendsto x atTop (𝓝 x_lim)) ∧
      (∀ x_bar ∈ {x_bar | MapClusterPt x_bar atTop x},
        IsLimitingLiftedStationary S A K g f h x_bar) ∧
      Summable (fun k ↦ (γ k) ^ 2) := by
  obtain ⟨_, K₀, h, x, y, z, θ, _, _, _, _, _, _, hz_ne, hθ_pos, hStanding, hf_e, hf_r, hg_e,
    hg_r, hgAh_e, hgAh_r, hOrbit, hclust, hclust_inf, hnsum, hsum_top, hdiv, hstat, hγ2⟩ :=
    exists_full_dimensional_counterexample_instance
  exact ⟨fullDimSet, fullDimOpA, fullDimOpK, l1Norm2, fullDimFuncF, h, gammaSeq K₀, x, y, z, θ,
    hStanding, interior_fullDimSet_nonempty, surjective_fullDimOpA, finrank_range_fullDimOpA,
    norm_fullDimOpA, hf_e, hf_r, hg_e, hg_r, hgAh_e, hgAh_r, hOrbit, hz_ne, hθ_pos, hclust,
    hclust_inf, hnsum, hsum_top, hdiv, hstat, hγ2⟩

end FullDimCounterexampleTheorem

end Papers.arxiv_2608_20859

end
