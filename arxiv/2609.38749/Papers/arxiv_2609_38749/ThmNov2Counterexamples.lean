module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, Jingchun Shao, "Worst-Case
   Completion of Tensors with Approximately Few ANOVA Terms", arXiv:2609.38749,
   https://arxiv.org/abs/2609.38749. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38749.InaccurateLocalRecovery

/-!
# Literal Theorem 2 Counterexamples and Joint Non-Vacuity Witness

This module formalizes the two finite-dimensional counterexamples demonstrating the necessity of
the non-orthogonality (`¬ (V ⟂ ker Λ)`) and feasibility (`δ ≤ ε + η`) hypotheses in Theorem 2
(`\label{ThmNov2,Sextic}`, `OR_ANOVA.tex:1745-1767`), together with a joint non-vacuity witness for
the repaired Theorem 2 (`Papers.«arxiv-2609.38749».thmNov2_sextic`) and
`Papers.«arxiv-2609.38749».isOptimalRecovery_localCenter_id`, from Simon Foucart and Jingchun Shao,
*Worst-Case Completion of Tensors with Approximately Few ANOVA Terms* (`arXiv:2609.38749`),
entirely under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2609.38749».erratum_thmNov2_counterexample_ortho`: counterexample when `V ⟂ ker Λ`
  (`c = 1`), showing both `τ = 1 / 2` and `τ = 3 / 5` solve the sextic and eigenvalue equations in
  `[1/2, ε/(ε+η)]` while `f_{y, 1/2}` is not a Chebyshev center.
- `Papers.«arxiv-2609.38749».erratum_thmNov2_counterexample_infeasible`: counterexample when
  `δ > ε + η`, showing `S_y = ∅` so Chebyshev centers are non-unique (`0 ≠ v₁`).
- `Papers.«arxiv-2609.38749».thmNov2_nonvacuity_witness`: explicit joint witness on `ℝ^3` verifying
  every hypothesis and optimality conclusion of `thmNov2_sextic` and
  `isOptimalRecovery_localCenter_id`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38749

open NumericalAnalysis.OptimalRecovery
open scoped ENNReal InnerProductSpace RealInnerProductSpace

section CounterexamplesAndWitness

private lemma toLp3_apply (a b c : ℝ) :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) 0 = a ∧
      (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) 1 = b ∧
      (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) 2 = c :=
  ⟨rfl, rfl, rfl⟩

private lemma ext_fin3 {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma fin3_ne_zero_of_idx {x : EuclideanSpace ℝ (Fin 3)} {i : Fin 3} (h : x i ≠ 0) :
    x ≠ 0 := fun h0 ↦ h (by rw [h0]; rfl)

private lemma fin3_inner (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma fin3_norm_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin3_inner]; ring

private lemma fin2_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma fin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner]; ring

private lemma submodule_ne_bot_of_mem_ne_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Submodule ℝ E} {x : E} (hx : x ≠ 0) (hxS : x ∈ S) : S ≠ ⊥ := fun hbot ↦ hx <| by
  rwa [hbot, Submodule.mem_bot] at hxS

/-- **Counterexample 1 to literal Theorem 2 (`OR_ANOVA.tex:1745-1767`)**: when `V ⟂ ker Λ`
(`c = 1`), even under `V ≠ ⊥`, `ker Λ ≠ ⊥`, `V ⊓ ker Λ = ⊥`, `Λ ∘L Λ* = Id`, `0 < ε`, `0 < η`,
and strict feasibility `δ ≤ ε + η`, both `τ = 1 / 2` and `τ = 3 / 5` belong to `[1/2, ε/(ε+η)]`
and solve both the sextic equation and `e(τ) * rDenom = rNum`, while `f_{y, 1/2}` is **not** a
Chebyshev center of `S_y`. -/
theorem erratum_thmNov2_counterexample_ortho :
    let F := EuclideanSpace ℝ (Fin 3)
    let Y := EuclideanSpace ℝ (Fin 2)
    let e₀ : F := EuclideanSpace.single 0 1
    let V : Submodule ℝ F := ℝ ∙ e₀
    let Λ : F →L[ℝ] Y := LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> rfl }
    let ε : ℝ := 2
    let η : ℝ := 1
    let y : Y := WithLp.toLp 2 ![0, 5 / 2]
    let T := ε⁻¹ • Vᗮ.starProjection
    let U := η⁻¹ • ContinuousLinearMap.id ℝ Y
    let S_y := targetValueSet (compoundTargetMap Y (ContinuousLinearMap.id ℝ F))
      (compoundInfoMap Λ) (compoundModelSet T U) y
    ∃ (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
      (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥),
      V ≠ ⊥ ∧ LinearMap.ker Λ.toLinearMap ≠ ⊥ ∧ V ⟂ LinearMap.ker Λ.toLinearMap ∧
        inaccurateDelta V Λ y = 5 / 2 ∧ inaccurateDelta V Λ y ≤ ε + η ∧
        twoProjConst V (LinearMap.ker Λ.toLinearMap) = 1 ∧
        (1 / 2 : ℝ) ∈ Set.uIcc (1 / 2 : ℝ) (ε / (ε + η)) ∧
        (3 / 5 : ℝ) ∈ Set.uIcc (1 / 2 : ℝ) (ε / (ε + η)) ∧
        (1 / 2 : ℝ) ≠ 3 / 5 ∧
        sexticVal (twoProjConst V (LinearMap.ker Λ.toLinearMap)) ε η
          (inaccurateDelta V Λ y) (1 / 2) = 0 ∧
        sexticVal (twoProjConst V (LinearMap.ker Λ.toLinearMap)) ε η
          (inaccurateDelta V Λ y) (3 / 5) = 0 ∧
        twoProjMinEig V (LinearMap.ker Λ.toLinearMap) (1 / 2) *
          rDenom ε η (inaccurateDelta V Λ y) (1 / 2) = rNum ε η (1 / 2) ∧
        twoProjMinEig V (LinearMap.ker Λ.toLinearMap) (3 / 5) *
          rDenom ε η (inaccurateDelta V Λ y) (3 / 5) = rNum ε η (3 / 5) ∧
        ¬ IsChebyshevCenter S_y
          ((1 / 2 : ℝ) • trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y) := by
  intro F Y e₀ V Λ ε η y T U S_y
  have hΛ_apply : ∀ x : F, Λ x 0 = x 0 ∧ Λ x 1 = x 1 := fun x ↦ ⟨rfl, rfl⟩
  have hΛ_adj : ∀ z : Y, Λ.adjoint z = WithLp.toLp 2 ![z 0, z 1, 0] := fun z ↦ by
    refine ext_inner_right ℝ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, fin3_inner, fin2_inner, (hΛ_apply x).1,
      (hΛ_apply x).2, (toLp3_apply (z 0) (z 1) 0).1, (toLp3_apply (z 0) (z 1) 0).2.1,
      (toLp3_apply (z 0) (z 1) 0).2.2]
    ring
  have hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y := by
    ext z i; fin_cases i <;> simp [hΛ_adj, hΛ_apply]
  have he₀_idx : e₀ 0 = 1 ∧ e₀ 1 = 0 ∧ e₀ 2 = 0 := by simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = (1 : ℝ) ^ 2 := by
      rw [fin3_norm_sq, he₀_idx.1, he₀_idx.2.1, he₀_idx.2.2]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have he₀_ne : e₀ ≠ 0 := fin3_ne_zero_of_idx (i := 0) (by rw [he₀_idx.1]; exact one_ne_zero)
  have hV_ne : V ≠ ⊥ :=
    submodule_ne_bot_of_mem_ne_zero he₀_ne (Submodule.mem_span_singleton_self e₀)
  have he₂_ne : (EuclideanSpace.single 2 (1 : ℝ) : F) ≠ 0 :=
    fin3_ne_zero_of_idx (i := 2) (by simp)
  have hker_iff : ∀ w : F, w ∈ LinearMap.ker Λ.toLinearMap ↔ w 0 = 0 ∧ w 1 = 0 := fun w ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact ⟨fun h ↦ ⟨congrArg (fun u : Y ↦ u 0) h, congrArg (fun u : Y ↦ u 1) h⟩,
      fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [hΛ_apply, h0, h1]⟩
  have hW_ne : LinearMap.ker Λ.toLinearMap ≠ ⊥ :=
    submodule_ne_bot_of_mem_ne_zero he₂_ne ((hker_iff _).mpr ⟨by simp, by simp⟩)
  have hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥ := by
    rw [eq_bot_iff]; rintro w ⟨hwV, hwΛ⟩; rw [Submodule.mem_bot]
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hwV
    obtain ⟨h0, _⟩ := (hker_iff _).mp hwΛ
    rw [PiLp.smul_apply, smul_eq_mul, he₀_idx.1, mul_one] at h0
    subst h0; simp
  have hortho : V ⟂ LinearMap.ker Λ.toLinearMap := by
    rw [Submodule.isOrtho_iff_inner_eq]
    intro v hv w hw
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨hw0, hw1⟩ := (hker_iff w).mp hw
    rw [inner_smul_left, starRingEnd_apply, star_trivial, fin3_inner, hw0, hw1, he₀_idx.2.2]
    ring
  have hV_proj : ∀ x : F, V.starProjection x = WithLp.toLp 2 ![x 0, 0, 0] := fun x ↦ by
    have hin : ⟪e₀, x⟫_ℝ = x 0 := by
      rw [fin3_inner, he₀_idx.1, he₀_idx.2.1, he₀_idx.2.2]; ring
    dsimp [V]
    rw [Submodule.starProjection_singleton]
    simp only [he₀_norm, one_pow, RCLike.ofReal_one, div_one, hin]
    apply ext_fin3
    · rw [PiLp.smul_apply, smul_eq_mul, he₀_idx.1, mul_one, (toLp3_apply (x 0) 0 0).1]
    · rw [PiLp.smul_apply, smul_eq_mul, he₀_idx.2.1, mul_zero, (toLp3_apply (x 0) 0 0).2.1]
    · rw [PiLp.smul_apply, smul_eq_mul, he₀_idx.2.2, mul_zero, (toLp3_apply (x 0) 0 0).2.2]
  have hPV_proj : ∀ x : F, Vᗮ.starProjection x = WithLp.toLp 2 ![0, x 1, x 2] := fun x ↦ by
    rw [Submodule.starProjection_orthogonal_val, hV_proj]
    apply ext_fin3
    · rw [PiLp.sub_apply, (toLp3_apply (x 0) 0 0).1, (toLp3_apply 0 (x 1) (x 2)).1, sub_self]
    · rw [PiLp.sub_apply, (toLp3_apply (x 0) 0 0).2.1, (toLp3_apply 0 (x 1) (x 2)).2.1, sub_zero]
    · rw [PiLp.sub_apply, (toLp3_apply (x 0) 0 0).2.2, (toLp3_apply 0 (x 1) (x 2)).2.2, sub_zero]
  have hPW_proj : ∀ x : F,
      (LinearMap.ker Λ.toLinearMap)ᗮ.starProjection x = WithLp.toLp 2 ![x 0, x 1, 0] :=
    fun x ↦ by
      rw [starProjection_ker_orthogonal_eq Λ hΛ, ContinuousLinearMap.comp_apply, hΛ_adj]
      ext i; fin_cases i <;> rfl
  have hsum_quad : ∀ x : F,
      ⟪x, (Vᗮ.starProjection + (LinearMap.ker Λ.toLinearMap)ᗮ.starProjection) x⟫_ℝ =
        x 0 ^ 2 + 2 * x 1 ^ 2 + x 2 ^ 2 := fun x ↦ by
    rw [add_apply, hPV_proj, hPW_proj, fin3_inner, PiLp.add_apply, PiLp.add_apply, PiLp.add_apply,
      (toLp3_apply 0 (x 1) (x 2)).1, (toLp3_apply 0 (x 1) (x 2)).2.1,
      (toLp3_apply 0 (x 1) (x 2)).2.2, (toLp3_apply (x 0) (x 1) 0).1,
      (toLp3_apply (x 0) (x 1) 0).2.1, (toLp3_apply (x 0) (x 1) 0).2.2]
    ring
  have hc_one : twoProjConst V (LinearMap.ker Λ.toLinearMap) = 1 := by
    have hsum_min : twoProjSumMinEig V (LinearMap.ker Λ.toLinearMap) = 1 := by
      rw [twoProjSumMinEig_def]
      have he0_val :
          ⟪e₀, (Vᗮ.starProjection + (LinearMap.ker Λ.toLinearMap)ᗮ.starProjection) e₀⟫_ℝ = 1 := by
        rw [hsum_quad, he₀_idx.1, he₀_idx.2.1, he₀_idx.2.2]; norm_num
      let W := LinearMap.ker Λ.toLinearMap
      have hne : {r : ℝ | ∃ x : F, ‖x‖ = 1 ∧
          r = ⟪x, (Vᗮ.starProjection + Wᗮ.starProjection) x⟫_ℝ}.Nonempty :=
        ⟨1, e₀, he₀_norm, he0_val.symm⟩
      refine le_antisymm ?_ (le_csInf hne ?_)
      · refine csInf_le ⟨0, ?_⟩ ⟨e₀, he₀_norm, he0_val.symm⟩
        rintro r ⟨x, _, rfl⟩
        rw [hsum_quad]; positivity
      · rintro r ⟨x, hx1, rfl⟩
        have hx_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by rw [← fin3_norm_sq, hx1, one_pow]
        rw [hsum_quad]; nlinarith [sq_nonneg (x 1)]
    rw [twoProjConst_def, hsum_min]; norm_num
  have hδ : inaccurateDelta V Λ y = 5 / 2 := by
    rw [(isLeast_inaccurateDelta_sub V Λ hΛ hVW y).2]
    refine le_antisymm ?_ (le_csInf ⟨‖Λ 0 - y‖, 0, V.zero_mem, rfl⟩ ?_)
    · refine csInf_le ⟨0, by rintro r ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨0, V.zero_mem, ?_⟩
      have hsq : ‖Λ 0 - y‖ ^ 2 = (5 / 2 : ℝ) ^ 2 := by
        rw [map_zero, zero_sub, norm_neg, fin2_norm_sq]
        have hy0 : y 0 = 0 := rfl
        have hy1 : y 1 = 5 / 2 := rfl
        rw [hy0, hy1]; norm_num
      exact ((sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq).symm
    · rintro r ⟨v, hv, rfl⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
      have hsq : (5 / 2 : ℝ) ^ 2 ≤ ‖Λ (t • e₀) - y‖ ^ 2 := by
        rw [fin2_norm_sq]
        have h1 : (Λ (t • e₀) - y) 1 = -(5 / 2 : ℝ) := by
          have hy1 : y 1 = 5 / 2 := rfl
          rw [PiLp.sub_apply, (hΛ_apply _).2, PiLp.smul_apply, smul_eq_mul, he₀_idx.2.1, mul_zero,
            hy1, zero_sub]
        rw [h1]; nlinarith [sq_nonneg ((Λ (t • e₀) - y) 0)]
      exact le_of_sq_le_sq hsq (norm_nonneg _)
  have he12 : twoProjMinEig V (LinearMap.ker Λ.toLinearMap) (1 / 2) = 1 / 2 := by
    rw [twoProjMinEig_eq_closed_form hVW hV_ne hW_ne ⟨by norm_num, by norm_num⟩, hc_one]
    norm_num
  have he35 : twoProjMinEig V (LinearMap.ker Λ.toLinearMap) (3 / 5) = 2 / 5 := by
    rw [twoProjMinEig_eq_closed_form hVW hV_ne hW_ne ⟨by norm_num, by norm_num⟩, hc_one]
    have hsq : Real.sqrt (1 - 4 * 1 * (3 / 5) * (1 - 3 / 5)) = 1 / 5 := by
      rw [show (1 - 4 * 1 * (3 / 5) * (1 - 3 / 5) : ℝ) = (1 / 5) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  have hu₀ : trajectoryU V Λ hΛ hVW y = WithLp.toLp 2 ![0, 5 / 2, 0] := by
    let f₀ : F := WithLp.toLp 2 ![0, 5 / 2, 0]
    have hf₀_min : IsMinNormInterp Vᗮ.starProjection Λ y f₀ := by
      rw [isMinNormInterp_iff_ker_inner_zero]
      refine ⟨by ext i; fin_cases i <;> rfl, fun h hh ↦ ?_⟩
      obtain ⟨_, h1⟩ := (hker_iff h).mp hh
      rw [hPV_proj, hPV_proj, fin3_inner, h1, (toLp3_apply 0 (f₀ 1) (f₀ 2)).1,
        (toLp3_apply 0 (f₀ 1) (f₀ 2)).2.2, (toLp3_apply 0 0 (h 2)).1,
        (toLp3_apply 0 0 (h 2)).2.1]
      have hf02 : f₀ 2 = 0 := rfl
      rw [hf02]; ring
    have hcheb_eq := (eq_chebMap_of_isMinNormInterp (surjective_of_comp_adjoint_eq_id Λ hΛ)
      (ker_starProjection_orthogonal_inter_ker_eq_bot V Λ hVW) hf₀_min).symm
    rw [trajectoryU_def, hcheb_eq, hPV_proj]
    apply ext_fin3
    · rw [(toLp3_apply 0 (f₀ 1) (f₀ 2)).1, (toLp3_apply 0 (5 / 2) 0).1]
    · rw [(toLp3_apply 0 (f₀ 1) (f₀ 2)).2.1, (toLp3_apply 0 (5 / 2) 0).2.1]
    · rw [(toLp3_apply 0 (f₀ 1) (f₀ 2)).2.2, (toLp3_apply 0 (5 / 2) 0).2.2]
  have hv₀ : trajectoryV V Λ hΛ hVW y = 0 := by
    let f₀ : F := WithLp.toLp 2 ![0, 5 / 2, 0]
    have hf₀_min : IsMinNormInterp Vᗮ.starProjection Λ y f₀ := by
      rw [isMinNormInterp_iff_ker_inner_zero]
      refine ⟨by ext i; fin_cases i <;> rfl, fun h hh ↦ ?_⟩
      obtain ⟨_, h1⟩ := (hker_iff h).mp hh
      rw [hPV_proj, hPV_proj, fin3_inner, h1, (toLp3_apply 0 (f₀ 1) (f₀ 2)).1,
        (toLp3_apply 0 (f₀ 1) (f₀ 2)).2.2, (toLp3_apply 0 0 (h 2)).1,
        (toLp3_apply 0 0 (h 2)).2.1]
      have hf02 : f₀ 2 = 0 := rfl
      rw [hf02]; ring
    have hcheb_eq := (eq_chebMap_of_isMinNormInterp (surjective_of_comp_adjoint_eq_id Λ hΛ)
      (ker_starProjection_orthogonal_inter_ker_eq_bot V Λ hVW) hf₀_min).symm
    rw [trajectoryV_def, hcheb_eq, hV_proj]
    apply ext_fin3
    · rw [(toLp3_apply (f₀ 0) 0 0).1]; rfl
    · rw [(toLp3_apply (f₀ 0) 0 0).2.1]; rfl
    · rw [(toLp3_apply (f₀ 0) 0 0).2.2]; rfl
  have hfs_eq : ((1 / 2 : ℝ) • trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y) =
      WithLp.toLp 2 ![0, 5 / 4, 0] := by
    rw [hu₀, hv₀, add_zero]
    apply ext_fin3
    · rw [PiLp.smul_apply, smul_eq_mul, (toLp3_apply 0 (5 / 2) 0).1, (toLp3_apply 0 (5 / 4) 0).1]
      ring
    · rw [PiLp.smul_apply, smul_eq_mul, (toLp3_apply 0 (5 / 2) 0).2.1,
        (toLp3_apply 0 (5 / 4) 0).2.1]
      norm_num
    · rw [PiLp.smul_apply, smul_eq_mul, (toLp3_apply 0 (5 / 2) 0).2.2,
        (toLp3_apply 0 (5 / 4) 0).2.2]
      ring
  have hmem_Sy : ∀ f : F, f ∈ S_y ↔ f 1 ^ 2 + f 2 ^ 2 ≤ 4 ∧ f 0 ^ 2 + (5 / 2 - f 1) ^ 2 ≤ 1 :=
    fun f ↦ by
      dsimp only [S_y, T, U, ε, η]
      rw [targetValueSet_compound_eq]
      simp only [Set.mem_ofPred_eq, ContinuousLinearMap.id_apply, smul_apply, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr (by norm_num : (0 : ℝ) < 2)).le,
        Real.norm_of_nonneg (inv_pos.mpr (by norm_num : (0 : ℝ) < 1)).le,
        inv_mul_le_one₀ (by norm_num : (0 : ℝ) < 2), inv_mul_le_one₀ (by norm_num : (0 : ℝ) < 1)]
      have h1 : ‖Vᗮ.starProjection f‖ ≤ 2 ↔ f 1 ^ 2 + f 2 ^ 2 ≤ 4 := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), fin3_norm_sq, hPV_proj,
          (toLp3_apply 0 (f 1) (f 2)).1, (toLp3_apply 0 (f 1) (f 2)).2.1,
          (toLp3_apply 0 (f 1) (f 2)).2.2]
        constructor <;> intro h <;> linarith
      have h2 : ‖y - Λ f‖ ≤ 1 ↔ f 0 ^ 2 + (5 / 2 - f 1) ^ 2 ≤ 1 := by
        rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, fin2_norm_sq]
        have hy0 : y 0 = 0 := rfl
        have hy1 : y 1 = 5 / 2 := rfl
        have h0 : (y - Λ f) 0 = -f 0 := by rw [PiLp.sub_apply, hy0, (hΛ_apply f).1, zero_sub]
        have h1' : (y - Λ f) 1 = 5 / 2 - f 1 := by rw [PiLp.sub_apply, hy1, (hΛ_apply f).2]
        rw [h0, h1']; constructor <;> intro h <;> nlinarith
      rw [← h1, ← h2]
      exact ⟨fun ⟨g, hg1, hg2, hg⟩ ↦ hg ▸ ⟨hg1, hg2⟩, fun ⟨hf1, hf2⟩ ↦ ⟨f, hf1, hf2, rfl⟩⟩
  have hnot_cheb : ¬ IsChebyshevCenter S_y
      ((1 / 2 : ℝ) • trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y) := by
    rw [hfs_eq]
    intro hcheb
    let g_cand : F := WithLp.toLp 2 ![0, 5 / 4, 0]
    let g_good : F := WithLp.toLp 2 ![0, 3 / 2, 0]
    let f_wit : F := WithLp.toLp 2 ![0, 3 / 2, Real.sqrt 7 / 2]
    have hfwit_mem : f_wit ∈ S_y := by
      rw [hmem_Sy]
      have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      constructor
      · rw [(toLp3_apply 0 (3 / 2) (Real.sqrt 7 / 2)).2.1,
          (toLp3_apply 0 (3 / 2) (Real.sqrt 7 / 2)).2.2, div_pow, div_pow, hsq7]
        norm_num
      · rw [(toLp3_apply 0 (3 / 2) (Real.sqrt 7 / 2)).1,
          (toLp3_apply 0 (3 / 2) (Real.sqrt 7 / 2)).2.1]
        norm_num
    have hecc_good : chebyshevEccentricity S_y g_good ≤ ENNReal.ofReal (Real.sqrt (7 / 4)) := by
      refine iSup₂_le fun f hf ↦ ?_
      obtain ⟨hf1, hf2⟩ := (hmem_Sy f).mp hf
      rw [edist_dist, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
      rw [fin3_norm_sq]
      have h0 : (g_good - f) 0 = -f 0 := by
        rw [PiLp.sub_apply, (toLp3_apply 0 (3 / 2) 0).1, zero_sub]
      have h1 : (g_good - f) 1 = 3 / 2 - f 1 := by
        rw [PiLp.sub_apply, (toLp3_apply 0 (3 / 2) 0).2.1]
      have h2 : (g_good - f) 2 = -f 2 := by
        rw [PiLp.sub_apply, (toLp3_apply 0 (3 / 2) 0).2.2, zero_sub]
      have hf1_ge : (3 / 2 : ℝ) ≤ f 1 := by
        by_contra hlt
        push Not at hlt
        nlinarith [sq_nonneg (f 0)]
      rw [h0, h1, h2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hf1_ge) (by linarith : (0 : ℝ) ≤ f 1 - 1 / 2)]
    have hecc_cand :
        ENNReal.ofReal (Real.sqrt (29 / 16)) ≤ chebyshevEccentricity S_y g_cand := by
      have hed := edist_le_chebyshevEccentricity hfwit_mem g_cand
      refine le_trans ?_ hed
      rw [edist_dist, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : ‖g_cand - f_wit‖ ^ 2 = 29 / 16 := by
        rw [fin3_norm_sq]
        have h0 : (g_cand - f_wit) 0 = 0 := by
          rw [PiLp.sub_apply, (toLp3_apply 0 (5 / 4) 0).1,
            (toLp3_apply 0 (3 / 2) (Real.sqrt 7 / 2)).1, sub_zero]
        have h1 : (g_cand - f_wit) 1 = -(1 / 4 : ℝ) := by
          rw [PiLp.sub_apply, (toLp3_apply 0 (5 / 4) 0).2.1,
            (toLp3_apply 0 (3 / 2) (Real.sqrt 7 / 2)).2.1]
          norm_num
        have h2 : (g_cand - f_wit) 2 = -(Real.sqrt 7 / 2) := by
          rw [PiLp.sub_apply, (toLp3_apply 0 (5 / 4) 0).2.2,
            (toLp3_apply 0 (3 / 2) (Real.sqrt 7 / 2)).2.2, zero_sub]
        rw [h0, h1, h2]
        have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
        calc (0 : ℝ) ^ 2 + (-(1 / 4 : ℝ)) ^ 2 + (-(Real.sqrt 7 / 2)) ^ 2
          _ = 1 / 16 + Real.sqrt 7 ^ 2 / 4 := by ring
          _ = 29 / 16 := by rw [hsq7]; norm_num
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hlt : ENNReal.ofReal (Real.sqrt (7 / 4)) < ENNReal.ofReal (Real.sqrt (29 / 16)) :=
      (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr (by norm_num))).mpr
        (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    have hle := (isChebyshevCenter_iff_forall_le.mp hcheb) g_good
    exact absurd (hecc_cand.trans (hle.trans hecc_good)) hlt.not_ge
  refine ⟨hΛ, hVW, hV_ne, hW_ne, hortho, hδ, by rw [hδ]; norm_num, hc_one, ?_, ?_, by norm_num,
    ?_, ?_, ?_, ?_, hnot_cheb⟩
  · exact Set.left_mem_uIcc
  · rw [Set.uIcc_of_le (by norm_num)]; exact ⟨by norm_num, by norm_num⟩
  · rw [hc_one, hδ, sexticVal_def, rDenom_def, rNum_def]; norm_num
  · rw [hc_one, hδ, sexticVal_def, rDenom_def, rNum_def]; norm_num
  · rw [he12, hδ, rDenom_def, rNum_def]; norm_num
  · rw [he35, hδ, rDenom_def, rNum_def]; norm_num

private lemma fin3_proj12_setup (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hΛ_apply : ∀ x : EuclideanSpace ℝ (Fin 3), Λ x 0 = x 1 ∧ Λ x 1 = x 2) :
    let F := EuclideanSpace ℝ (Fin 3)
    let Y := EuclideanSpace ℝ (Fin 2)
    let v₁ : F := WithLp.toLp 2 ![1, 1, 0]
    let V : Submodule ℝ F := ℝ ∙ v₁
    Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y ∧
      V ⊓ LinearMap.ker Λ.toLinearMap = ⊥ ∧
      v₁ ≠ 0 ∧ V ≠ ⊥ ∧ LinearMap.ker Λ.toLinearMap ≠ ⊥ ∧
        ¬ (V ⟂ LinearMap.ker Λ.toLinearMap) ∧
        ∀ c : ℝ, 0 ≤ c → inaccurateDelta V Λ (WithLp.toLp 2 ![0, c]) = c := by
  intro F Y v₁ V
  have hΛ_adj : ∀ z : Y, Λ.adjoint z = WithLp.toLp 2 ![0, z 0, z 1] := fun z ↦ by
    refine ext_inner_right ℝ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, fin3_inner, fin2_inner, (hΛ_apply x).1,
      (hΛ_apply x).2, (toLp3_apply 0 (z 0) (z 1)).1, (toLp3_apply 0 (z 0) (z 1)).2.1,
      (toLp3_apply 0 (z 0) (z 1)).2.2]
    ring
  have hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y := by
    ext z i; fin_cases i <;> simp [hΛ_adj, (hΛ_apply _).1, (hΛ_apply _).2] <;> rfl
  have hv₁_idx : v₁ 0 = 1 ∧ v₁ 1 = 1 ∧ v₁ 2 = 0 := toLp3_apply 1 1 0
  have hv₁_ne : v₁ ≠ 0 := fin3_ne_zero_of_idx (i := 0) (by rw [hv₁_idx.1]; exact one_ne_zero)
  have hV_ne : V ≠ ⊥ :=
    submodule_ne_bot_of_mem_ne_zero hv₁_ne (Submodule.mem_span_singleton_self v₁)
  have he₀_ne : (EuclideanSpace.single 0 (1 : ℝ) : F) ≠ 0 :=
    fin3_ne_zero_of_idx (i := 0) (by simp)
  have hker_iff : ∀ w : F, w ∈ LinearMap.ker Λ.toLinearMap ↔ w 1 = 0 ∧ w 2 = 0 := fun w ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact ⟨fun h ↦ ⟨(hΛ_apply w).1.symm.trans (congrArg (fun u : Y ↦ u 0) h),
        (hΛ_apply w).2.symm.trans (congrArg (fun u : Y ↦ u 1) h)⟩,
      fun ⟨h1, h2⟩ ↦ by ext i; fin_cases i <;> simp [(hΛ_apply w).1, (hΛ_apply w).2, h1, h2]⟩
  have hW_ne : LinearMap.ker Λ.toLinearMap ≠ ⊥ :=
    submodule_ne_bot_of_mem_ne_zero he₀_ne ((hker_iff _).mpr ⟨by simp, by simp⟩)
  have hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥ := by
    rw [eq_bot_iff]; rintro w ⟨hwV, hwΛ⟩; rw [Submodule.mem_bot]
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hwV
    obtain ⟨h1, _⟩ := (hker_iff _).mp hwΛ
    rw [PiLp.smul_apply, smul_eq_mul, hv₁_idx.2.1, mul_one] at h1
    subst h1; simp
  have hnot : ¬ (V ⟂ LinearMap.ker Λ.toLinearMap) := by
    intro horth
    rw [Submodule.isOrtho_iff_inner_eq] at horth
    have h0 := horth v₁ (Submodule.mem_span_singleton_self v₁)
      (EuclideanSpace.single 0 1) ((hker_iff _).mpr ⟨by simp, by simp⟩)
    rw [fin3_inner, hv₁_idx.1] at h0; simp at h0
  refine ⟨hΛ, hVW, hv₁_ne, hV_ne, hW_ne, hnot, fun c hc ↦ ?_⟩
  let y : Y := WithLp.toLp 2 ![0, c]
  rw [(isLeast_inaccurateDelta_sub V Λ hΛ hVW y).2]
  refine le_antisymm ?_ (le_csInf ⟨‖Λ 0 - y‖, 0, V.zero_mem, rfl⟩ ?_)
  · refine csInf_le ⟨0, by rintro r ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨0, V.zero_mem, ?_⟩
    have hsq : ‖Λ 0 - y‖ ^ 2 = c ^ 2 := by
      rw [map_zero, zero_sub, norm_neg, fin2_norm_sq]
      have hy0 : y 0 = 0 := rfl
      have hy1 : y 1 = c := rfl
      rw [hy0, hy1]; ring
    exact ((sq_eq_sq₀ (norm_nonneg _) hc).mp hsq).symm
  · rintro r ⟨v, hv, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hsq : c ^ 2 ≤ ‖Λ (t • v₁) - y‖ ^ 2 := by
      rw [fin2_norm_sq]
      have h1 : (Λ (t • v₁) - y) 1 = -c := by
        have hy1 : y 1 = c := rfl
        rw [PiLp.sub_apply, (hΛ_apply _).2, PiLp.smul_apply, smul_eq_mul, hv₁_idx.2.2, mul_zero,
          hy1, zero_sub]
      rw [h1]; nlinarith [sq_nonneg ((Λ (t • v₁) - y) 0)]
    exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- **Counterexample 2 to literal Theorem 2 (`OR_ANOVA.tex:1745-1767`)**: when `δ > ε + η`
(even with `V ≠ ⊥`, `ker Λ ≠ ⊥`, `V ⊓ ker Λ = ⊥`, `¬ (V ⟂ ker Λ)`, and `Λ ∘L Λ* = Id`), the
inaccurate observation `y` is infeasible (`S_y = ∅`), so every `g : F` is a Chebyshev center of
`S_y` and the Chebyshev center is **not** unique. -/
theorem erratum_thmNov2_counterexample_infeasible :
    let F := EuclideanSpace ℝ (Fin 3)
    let Y := EuclideanSpace ℝ (Fin 2)
    let v₁ : F := WithLp.toLp 2 ![1, 1, 0]
    let V : Submodule ℝ F := ℝ ∙ v₁
    let Λ : F →L[ℝ] Y := LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![x 1, x 2]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> rfl }
    let ε : ℝ := 1
    let η : ℝ := 1
    let y : Y := WithLp.toLp 2 ![0, 3]
    let T := ε⁻¹ • Vᗮ.starProjection
    let U := η⁻¹ • ContinuousLinearMap.id ℝ Y
    let S_y := targetValueSet (compoundTargetMap Y (ContinuousLinearMap.id ℝ F))
      (compoundInfoMap Λ) (compoundModelSet T U) y
    V ≠ ⊥ ∧ LinearMap.ker Λ.toLinearMap ≠ ⊥ ∧ V ⊓ LinearMap.ker Λ.toLinearMap = ⊥ ∧
      ¬ (V ⟂ LinearMap.ker Λ.toLinearMap) ∧ Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y ∧
      inaccurateDelta V Λ y = 3 ∧ ε + η < inaccurateDelta V Λ y ∧ S_y = ∅ ∧
      IsChebyshevCenter S_y 0 ∧ IsChebyshevCenter S_y v₁ ∧ (0 : F) ≠ v₁ := by
  intro F Y v₁ V Λ ε η y T U S_y
  obtain ⟨hΛ, hVW, hv₁_ne, hV_ne, hW_ne, hnot, hδ_fun⟩ :=
    fin3_proj12_setup Λ fun _ ↦ ⟨rfl, rfl⟩
  have hδ : inaccurateDelta V Λ y = 3 := hδ_fun 3 (by norm_num)
  have hSy_empty : S_y = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro g hg
    have hle := (targetValueSet_nonempty_iff_inaccurateDelta_le V Λ hΛ hVW
      (ContinuousLinearMap.id ℝ F) (ε := ε) (η := η) one_pos one_pos y).mp ⟨g, hg⟩
    linarith
  have hcheb0 : IsChebyshevCenter S_y 0 := by
    rw [hSy_empty, isChebyshevCenter_iff_forall_le]
    intro g; simp [chebyshevEccentricity_empty]
  have hcheb1 : IsChebyshevCenter S_y v₁ := by
    rw [hSy_empty, isChebyshevCenter_iff_forall_le]
    intro g; simp [chebyshevEccentricity_empty]
  exact ⟨hV_ne, hW_ne, hVW, hnot, hΛ, hδ, by rw [hδ]; norm_num, hSy_empty, hcheb0, hcheb1,
    hv₁_ne.symm⟩

/-- **Joint non-vacuity witness for repaired Theorem 2 (`thmNov2_sextic`) and
`isOptimalRecovery_localCenter_id`**: on `EuclideanSpace ℝ (Fin 3)` with `V = span {(1, 1, 0)}`,
`Λ(x₀, x₁, x₂) = (x₁, x₂)`, `ε = 2`, `η = 1`, and `y = (0, 1)`, all hypotheses hold jointly and
non-trivially (`c < 1`, `δ = 1 ≤ ε + η`, `Λ ∘L Λ* = Id`, `V ⊓ ker Λ = ⊥`, `V ≠ ⊥`,
`ker Λ ≠ ⊥`). -/
theorem thmNov2_nonvacuity_witness :
    let F := EuclideanSpace ℝ (Fin 3)
    let Y := EuclideanSpace ℝ (Fin 2)
    let v₁ : F := WithLp.toLp 2 ![1, 1, 0]
    let V : Submodule ℝ F := ℝ ∙ v₁
    let Λ : F →L[ℝ] Y := LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![x 1, x 2]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> rfl }
    let ε : ℝ := 2
    let η : ℝ := 1
    let y : Y := WithLp.toLp 2 ![0, 1]
    ∃ (hV : V ≠ ⊥) (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
      (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (hW : LinearMap.ker Λ.toLinearMap ≠ ⊥)
      (hnot : ¬ (V ⟂ LinearMap.ker Λ.toLinearMap)),
      inaccurateDelta V Λ y = 1 ∧ inaccurateDelta V Λ y ≤ ε + η ∧
        twoProjConst V (LinearMap.ker Λ.toLinearMap) < 1 ∧
        IsOptimalRecovery (compoundTargetMap Y (ContinuousLinearMap.id ℝ F))
          (compoundInfoMap Λ)
          (compoundModelSet (ε⁻¹ • Vᗮ.starProjection) (η⁻¹ • ContinuousLinearMap.id ℝ Y))
          (inaccurateLocalCenter V hV Λ hΛ hVW hW hnot (by norm_num : (0 : ℝ) < ε)
            (by norm_num : (0 : ℝ) < η)) := by
  intro F Y v₁ V Λ ε η y
  obtain ⟨hΛ, hVW, _, hV_ne, hW_ne, hnot, hδ_fun⟩ :=
    fin3_proj12_setup Λ fun _ ↦ ⟨rfl, rfl⟩
  have hδ : inaccurateDelta V Λ y = 1 := hδ_fun 1 zero_le_one
  have hc : twoProjConst V (LinearMap.ker Λ.toLinearMap) < 1 :=
    (twoProjConst_lt_one_iff hVW hV_ne).mpr hnot
  have hopt := (isOptimalRecovery_localCenter_id V hV_ne Λ hΛ hVW hW_ne hnot
    (by norm_num : (0 : ℝ) < ε) (by norm_num : (0 : ℝ) < η)).1
  exact ⟨hV_ne, hΛ, hVW, hW_ne, hnot, hδ, by rw [hδ]; norm_num, hc, hopt⟩

end CounterexamplesAndWitness

end Papers.arxiv_2609_38749

end
