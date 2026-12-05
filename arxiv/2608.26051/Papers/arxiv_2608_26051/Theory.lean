module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bradley Sturt, "The Value of Human
   Expertise", arXiv:2608.26051, https://arxiv.org/abs/2608.26051. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26051.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Convex.Continuous

/-!
# Minimax Gap Characterization, Nominal Curve Properties, and Examples

Formalization of the main theoretical results, nominal-curve shape properties, and illustrative
examples from Bradley Sturt, *The Value of Human Expertise* (`arXiv:2608.26051`): simple minimax
upper bounds on the reduced robust value and the value of human expertise (§3.1), exact minimax-gap
characterization under convexity (§3.2, Appendix A.2), monotonicity, convexity, and continuity of
nominal curves (§2.4, Appendix B), and the convex/non-convex examples (§3.2).

## Main declarations

* **Simple bounds (§3.1)**:
  * `Papers.arxiv_2608_26051.reducedRobustVal_le_minmaxVal`
  * `Papers.arxiv_2608_26051.valueOfHumanExpertise_le_minimaxGap`
* **Main theorem and minimax gap (§3.2, Appendix A.2)**:
  * `Papers.arxiv_2608_26051.convex_reducedUncertaintySet`
  * `Papers.arxiv_2608_26051.convex_reducedUncertaintySet_minmaxVal`
  * `Papers.arxiv_2608_26051.exists_forall_eq_minmaxVal_of_convex`
  * `Papers.arxiv_2608_26051.reducedRobustVal_minmaxVal_eq_minmaxVal`
  * `Papers.arxiv_2608_26051.valueOfHumanExpertise_eq_minimaxGap`
* **Shape of nominal curves (§2.4, Appendix B)**:
  * `Papers.arxiv_2608_26051.nominalCurveVal_antitoneOn_Ici_minmaxVal`
  * `Papers.arxiv_2608_26051.convexOn_nominalCurveVal`
  * `Papers.arxiv_2608_26051.continuousWithinAt_nominalCurveVal_minmaxVal`
  * `Papers.arxiv_2608_26051.continuousOn_nominalCurveVal`
* **Examples (§3.2)**:
  * `Papers.arxiv_2608_26051.μStar`, `Papers.arxiv_2608_26051.toMeasure_μStar`,
    `Papers.arxiv_2608_26051.expectedPayoff`, `Papers.arxiv_2608_26051.expectedPayoff_def`
  * `Papers.arxiv_2608_26051.example1_assumptions`
  * `Papers.arxiv_2608_26051.example1_pure_values`
  * `Papers.arxiv_2608_26051.example1_mixed_strategies`
  * `Papers.arxiv_2608_26051.example1_reducedUncertaintySet`
  * `Papers.arxiv_2608_26051.example1_reducedRobustVal`
  * `Papers.arxiv_2608_26051.example1_valueOfHumanExpertise`
  * `Papers.arxiv_2608_26051.example2_nonconvex_failure`

## Source correspondence

* `sections/main_results.tex`:
  * `\label{prop:bounds}`: `Papers.arxiv_2608_26051.reducedRobustVal_le_minmaxVal`.
  * `\label{cor:necessary}`: `Papers.arxiv_2608_26051.valueOfHumanExpertise_le_minimaxGap`.
  * `\label{thm:fundamental}`: `Papers.arxiv_2608_26051.reducedRobustVal_minmaxVal_eq_minmaxVal`.
  * `\label{cor:main}`: `Papers.arxiv_2608_26051.valueOfHumanExpertise_eq_minimaxGap`.
  * `\label{example:mainresult}`: `Papers.arxiv_2608_26051.example1_assumptions`,
    `Papers.arxiv_2608_26051.example1_pure_values`,
    `Papers.arxiv_2608_26051.example1_mixed_strategies`,
    `Papers.arxiv_2608_26051.example1_reducedUncertaintySet`,
    `Papers.arxiv_2608_26051.example1_reducedRobustVal`,
    `Papers.arxiv_2608_26051.example1_valueOfHumanExpertise`.
  * `\label{example:nonconvex}`: `Papers.arxiv_2608_26051.example2_nonconvex_failure`.
* `sections/review_topology.tex`:
  * `\label{app:topology_application}`:
    `Papers.arxiv_2608_26051.exists_forall_eq_minmaxVal_of_convex`.
* `sections/managerial_expertise.tex` and
  `sections/proofs_discussion.tex`:
  * `\label{prop:shape}`, `\label{appx:misc_eta_nominal}`:
    `Papers.arxiv_2608_26051.nominalCurveVal_antitoneOn_Ici_minmaxVal`,
    `Papers.arxiv_2608_26051.convexOn_nominalCurveVal`,
    `Papers.arxiv_2608_26051.continuousWithinAt_nominalCurveVal_minmaxVal`,
    `Papers.arxiv_2608_26051.continuousOn_nominalCurveVal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_26051

/-! ### Simple bounds (§3.1) -/

section SimpleBounds

/-- Upper bound on the reduced robust value by the min-max value whenever `minmaxVal X U f ≤ η`,
under compactness and lower semicontinuity in `θ` together with global boundedness of `f` on
`X × U`. -/
theorem reducedRobustVal_le_minmaxVal
    {E Θ : Type*} [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddB : BddBelow (Set.image2 f X U)) (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U)
    {η : ℝ} (hη : minmaxVal X U f ≤ η) :
    reducedRobustVal X U f η ≤ minmaxVal X U f := by
  obtain ⟨θ₀, hθ₀U, hmin⟩ := exists_isMinOn_minmaxVal hU_ne hU_comp hf_bddA hf_lsc
  have hθ₀_opt : nominalOpt X f θ₀ = minmaxVal X U f := (IsMinOn.minmaxVal_eq hθ₀U hmin).symm
  have hθ₀_Uη : θ₀ ∈ reducedUncertaintySet X U f η :=
    (mem_reducedUncertaintySet_iff_nominalOpt_le hX_ne
      (bddAbove_image_of_bddAbove_image2 hf_bddA hθ₀U)).mpr ⟨hθ₀U, hθ₀_opt.le.trans hη⟩
  have hUη_ne : (reducedUncertaintySet X U f η).Nonempty := ⟨θ₀, hθ₀_Uη⟩
  refine (reducedRobustVal_le_iff hX_ne
    (bddAbove_nominalCurveVal_image hUη_ne hf_bddB hf_bddA)).mpr fun x hx ↦ ?_
  exact (nominalCurveVal_le (bddBelow_nominalCurveVal_image hf_bddB hx η) hθ₀_Uη).trans
    ((le_nominalOpt (bddAbove_image_of_bddAbove_image2 hf_bddA hθ₀U) hx).trans_eq hθ₀_opt)

/-- Necessary minimax-gap upper bound on the value of human expertise: under compactness of `U`,
lower semicontinuity in `θ`, and boundedness of `f` on `X × U`,
`valueOfHumanExpertise X U f ≤ minmaxVal X U f - robustVal X U f`. -/
theorem valueOfHumanExpertise_le_minimaxGap
    {E Θ : Type*} [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddB : BddBelow (Set.image2 f X U)) (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U) :
    valueOfHumanExpertise X U f ≤ minmaxVal X U f - robustVal X U f := by
  rw [valueOfHumanExpertise_eq hX_ne hU_ne hU_comp hf_bddB hf_bddA hf_lsc]
  exact sub_le_sub_right
    (reducedRobustVal_le_minmaxVal hX_ne hU_ne hU_comp hf_bddB hf_bddA hf_lsc le_rfl) _

end SimpleBounds

/-! ### Main theorem and minimax gap (§3.2, Appendix A.2) -/

section MainTheorem

private lemma convex_sum_mem
    {Θ ι : Type*} [AddCommMonoid Θ] [Module ℝ Θ] {S : Set Θ} (hS : Convex ℝ S)
    {t : Finset ι} {w : ι → ℝ} {p : ι → Θ}
    (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1) (hp : ∀ i ∈ t, p i ∈ S) :
    (∑ i ∈ t, w i • p i) ∈ S := by
  induction t using Finset.cons_induction generalizing w with
  | empty =>
    simp only [Finset.sum_empty] at hw₁
    exact absurd hw₁ zero_ne_one
  | cons a s has ih =>
    rw [Finset.sum_cons] at hw₁ ⊢
    have ha₀ : 0 ≤ w a := hw₀ a (Finset.mem_cons_self a s)
    have hs₀ : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw₀ i (Finset.mem_cons_of_mem hi)
    have hpa : p a ∈ S := hp a (Finset.mem_cons_self a s)
    have hps : ∀ i ∈ s, p i ∈ S := fun i hi ↦ hp i (Finset.mem_cons_of_mem hi)
    by_cases hsum : ∑ i ∈ s, w i = 0
    · have hw_zero : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hs₀).mp hsum
      have hwa : w a = 1 := by linarith
      have hsp : ∑ i ∈ s, w i • p i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hw_zero i hi, zero_smul]
      rw [hwa, one_smul, hsp, add_zero]
      exact hpa
    · set r : ℝ := ∑ i ∈ s, w i
      have hr_pos : 0 < r := lt_of_le_of_ne (Finset.sum_nonneg hs₀) (Ne.symm hsum)
      have hq : (∑ i ∈ s, (w i / r) • p i) ∈ S := by
        refine ih (fun i hi ↦ div_nonneg (hs₀ i hi) hr_pos.le) ?_ hps
        rw [← Finset.sum_div, div_self hr_pos.ne']
      have hsmul : r • (∑ i ∈ s, (w i / r) • p i) = ∑ i ∈ s, w i • p i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ hr_pos.ne']
      rw [← hsmul]
      exact hS hpa hq ha₀ hr_pos.le hw₁

private lemma convexOn_map_sum_le
    {Θ ι : Type*} [AddCommMonoid Θ] [Module ℝ Θ] {S : Set Θ} {g : Θ → ℝ}
    (hg : ConvexOn ℝ S g) {t : Finset ι} {w : ι → ℝ} {p : ι → Θ}
    (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1) (hp : ∀ i ∈ t, p i ∈ S) :
    g (∑ i ∈ t, w i • p i) ≤ ∑ i ∈ t, w i * g (p i) := by
  induction t using Finset.cons_induction generalizing w with
  | empty =>
    simp only [Finset.sum_empty] at hw₁
    exact absurd hw₁ zero_ne_one
  | cons a s has ih =>
    rw [Finset.sum_cons] at hw₁
    rw [Finset.sum_cons, Finset.sum_cons]
    have ha₀ : 0 ≤ w a := hw₀ a (Finset.mem_cons_self a s)
    have hs₀ : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw₀ i (Finset.mem_cons_of_mem hi)
    have hpa : p a ∈ S := hp a (Finset.mem_cons_self a s)
    have hps : ∀ i ∈ s, p i ∈ S := fun i hi ↦ hp i (Finset.mem_cons_of_mem hi)
    by_cases hsum : ∑ i ∈ s, w i = 0
    · have hw_zero : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hs₀).mp hsum
      have hwa : w a = 1 := by linarith
      have hsp : ∑ i ∈ s, w i • p i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hw_zero i hi, zero_smul]
      have hsg : ∑ i ∈ s, w i * g (p i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hw_zero i hi, zero_mul]
      rw [hwa, one_smul, one_mul, hsp, hsg, add_zero, add_zero]
    · set r : ℝ := ∑ i ∈ s, w i
      have hr_pos : 0 < r := lt_of_le_of_ne (Finset.sum_nonneg hs₀) (Ne.symm hsum)
      have hw'_nonneg : ∀ i ∈ s, 0 ≤ w i / r := fun i hi ↦ div_nonneg (hs₀ i hi) hr_pos.le
      have hw'_sum : ∑ i ∈ s, w i / r = 1 := by
        rw [← Finset.sum_div, div_self hr_pos.ne']
      have hq : (∑ i ∈ s, (w i / r) • p i) ∈ S :=
        convex_sum_mem hg.1 hw'_nonneg hw'_sum hps
      have hsmul : r • (∑ i ∈ s, (w i / r) • p i) = ∑ i ∈ s, w i • p i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ hr_pos.ne']
      have hmul : r * (∑ i ∈ s, (w i / r) * g (p i)) = ∑ i ∈ s, w i * g (p i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, mul_div_cancel₀ _ hr_pos.ne']
      rw [← hsmul, ← hmul]
      calc
        g (w a • p a + r • ∑ i ∈ s, (w i / r) • p i)
            ≤ w a * g (p a) + r * g (∑ i ∈ s, (w i / r) • p i) :=
          hg.2 hpa hq ha₀ hr_pos.le hw₁
        _ ≤ w a * g (p a) + r * ∑ i ∈ s, (w i / r) * g (p i) := by
          gcongr
          exact ih hw'_nonneg hw'_sum hps

/-- Convexity of the reduced uncertainty set `reducedUncertaintySet X U f η` when `U` is convex
and `θ ↦ f x θ` is convex on `U` for every `x ∈ X`. -/
theorem convex_reducedUncertaintySet
    {E Θ : Type*} [AddCommMonoid Θ] [Module ℝ Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hU_conv : Convex ℝ U) (hf_conv : ∀ x ∈ X, ConvexOn ℝ U (f x)) (η : ℝ) :
    Convex ℝ (reducedUncertaintySet X U f η) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  rw [mem_reducedUncertaintySet_iff] at hθ₁ hθ₂ ⊢
  refine ⟨hU_conv hθ₁.1 hθ₂.1 ha hb hab, fun x hx ↦ ?_⟩
  have hconv : f x (a • θ₁ + b • θ₂) ≤ a * f x θ₁ + b * f x θ₂ :=
    (hf_conv x hx).2 hθ₁.1 hθ₂.1 ha hb hab
  have hle : a * f x θ₁ + b * f x θ₂ ≤ η := by
    calc
      a * f x θ₁ + b * f x θ₂ ≤ a * η + b * η := by
        gcongr
        · exact hθ₁.2 x hx
        · exact hθ₂.2 x hx
      _ = η := by rw [← add_mul, hab, one_mul]
  exact hconv.trans hle

/-- Convexity of the min-max optimal reduced uncertainty set
`reducedUncertaintySet X U f (minmaxVal X U f)` when `U` is convex and `θ ↦ f x θ` is convex on
`U` for every `x ∈ X`. -/
theorem convex_reducedUncertaintySet_minmaxVal
    {E Θ : Type*} [AddCommMonoid Θ] [Module ℝ Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hU_conv : Convex ℝ U) (hf_conv : ∀ x ∈ X, ConvexOn ℝ U (f x)) :
    Convex ℝ (reducedUncertaintySet X U f (minmaxVal X U f)) :=
  convex_reducedUncertaintySet hU_conv hf_conv (minmaxVal X U f)

/-- Existence of a single policy `xHat ∈ X` that attains `f xHat θ = minmaxVal X U f`
simultaneously across all min-max optimal parameters
`θ ∈ reducedUncertaintySet X U f (minmaxVal X U f)`, under compactness, semicontinuity,
boundedness, and convexity in `θ`. -/
theorem exists_forall_eq_minmaxVal_of_convex
    {E Θ : Type*} [TopologicalSpace E] [TopologicalSpace Θ] [AddCommMonoid Θ] [Module ℝ Θ]
    {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddB : BddBelow (Set.image2 f X U)) (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X)
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U)
    (hU_conv : Convex ℝ U) (hf_conv : ∀ x ∈ X, ConvexOn ℝ U (f x)) :
    ∃ xHat ∈ X, ∀ θ ∈ reducedUncertaintySet X U f (minmaxVal X U f),
      f xHat θ = minmaxVal X U f := by
  set uEta : ℝ := minmaxVal X U f
  set UStar : Set Θ := reducedUncertaintySet X U f uEta
  have hUStar_ne : UStar.Nonempty :=
    (reducedUncertaintySet_nonempty_iff hX_ne hU_ne hU_comp hf_bddA hf_lsc uEta).mpr le_rfl
  have hUStar_conv : Convex ℝ UStar :=
    convex_reducedUncertaintySet_minmaxVal hU_conv hf_conv
  by_contra! hno
  let F : Θ → Set E := fun θ ↦ {x ∈ X | uEta ≤ f x θ}
  have hsub : ∀ θ ∈ UStar, F θ ⊆ X := fun _ _ _ hx ↦ hx.1
  have hclosed : ∀ θ ∈ UStar, IsClosed ((Subtype.val : X → E) ⁻¹' F θ) := by
    intro θ hθ
    obtain ⟨v, hv_closed, hv_eq⟩ :=
      upperSemicontinuousOn_iff_preimage_Ici.mp
        (hf_usc θ (reducedUncertaintySet_subset X U f uEta hθ)) uEta
    have hpre : (Subtype.val : X → E) ⁻¹' F θ = (Subtype.val : X → E) ⁻¹' v := by
      ext x
      have hxX : (x : E) ∈ X := x.2
      have hmem : (x : E) ∈ X ∩ (fun y ↦ f y θ) ⁻¹' Set.Ici uEta ↔ (x : E) ∈ X ∩ v := by
        rw [hv_eq]
      simpa [F, hxX] using hmem
    rw [hpre]
    exact hv_closed.preimage continuous_subtype_val
  have hempty : (⋂ θ ∈ UStar, F θ) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨θ₀, hθ₀⟩ := hUStar_ne
    have hxX : x ∈ X := (Set.mem_iInter₂.mp hx θ₀ hθ₀).1
    obtain ⟨θ, hθ, hne⟩ := hno x hxX
    have hge : uEta ≤ f x θ := (Set.mem_iInter₂.mp hx θ hθ).2
    have hle : f x θ ≤ uEta := (mem_reducedUncertaintySet_iff.mp hθ).2 x hxX
    exact hne (le_antisymm hle hge)
  obtain ⟨s, hs_ne, hs_sub, hs_empty⟩ :=
    compact_biInter_subtype_eq_empty_imp_exists_finset hX_comp hUStar_ne hsub hclosed hempty
  let w : Θ → ℝ := fun _ ↦ (s.card : ℝ)⁻¹
  have hs_card_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs_ne.card_pos
  have hw₀ : ∀ θ ∈ s, 0 ≤ w θ := fun _ _ ↦ inv_nonneg.mpr hs_card_pos.le
  have hw₁ : ∑ θ ∈ s, w θ = 1 := by
    simp only [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hs_card_pos.ne']
  let θHat : Θ := ∑ θ ∈ s, w θ • θ
  have hθHat_UStar : θHat ∈ UStar := convex_sum_mem hUStar_conv hw₀ hw₁ hs_sub
  have hθHat_U : θHat ∈ U := reducedUncertaintySet_subset X U f uEta hθHat_UStar
  obtain ⟨xHat, hxHat, hxHat_opt⟩ := exists_nominalOpt_eq hX_ne hX_comp hf_usc hθHat_U
  have hxHat_eq : f xHat θHat = uEta := by
    have hle : f xHat θHat ≤ uEta := (mem_reducedUncertaintySet_iff.mp hθHat_UStar).2 xHat hxHat
    have hge : uEta ≤ f xHat θHat := by
      rw [← hxHat_opt]
      exact minmaxVal_le (bddBelow_nominalOpt_image hX_ne hf_bddB hf_bddA) hθHat_U
    exact le_antisymm hle hge
  have hxHat_not : xHat ∉ ⋂ θ ∈ s, F θ := by
    rw [hs_empty]
    exact Set.notMem_empty xHat
  simp only [Set.mem_iInter, not_forall] at hxHat_not
  obtain ⟨θ₀, hθ₀s, hθ₀_not⟩ := hxHat_not
  have hlt : f xHat θ₀ < uEta := by
    by_contra! hge
    exact hθ₀_not ⟨hxHat, hge⟩
  have hle_all : ∀ θ ∈ s, f xHat θ ≤ uEta := fun θ hθ ↦
    (mem_reducedUncertaintySet_iff.mp (hs_sub θ hθ)).2 xHat hxHat
  have hconv_le : f xHat θHat ≤ ∑ θ ∈ s, w θ * f xHat θ :=
    convexOn_map_sum_le (hf_conv xHat hxHat) hw₀ hw₁ fun θ hθ ↦
      reducedUncertaintySet_subset X U f uEta (hs_sub θ hθ)
  have hsum_lt : ∑ θ ∈ s, w θ * f xHat θ < ∑ θ ∈ s, w θ * uEta := by
    refine Finset.sum_lt_sum (fun θ hθ ↦ ?_) ⟨θ₀, hθ₀s, ?_⟩
    · exact mul_le_mul_of_nonneg_left (hle_all θ hθ) (hw₀ θ hθ)
    · exact mul_lt_mul_of_pos_left hlt (inv_pos.mpr hs_card_pos)
  have hsum_eq : ∑ θ ∈ s, w θ * uEta = uEta := by
    rw [← Finset.sum_mul, hw₁, one_mul]
  linarith [hxHat_eq, hconv_le, hsum_lt, hsum_eq]

/-- Under compactness, semicontinuity, boundedness, and convexity in `θ`, the reduced robust value
at the min-max threshold equals the min-max value. -/
theorem reducedRobustVal_minmaxVal_eq_minmaxVal
    {E Θ : Type*} [TopologicalSpace E] [TopologicalSpace Θ] [AddCommMonoid Θ] [Module ℝ Θ]
    {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddB : BddBelow (Set.image2 f X U)) (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X)
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U)
    (hU_conv : Convex ℝ U) (hf_conv : ∀ x ∈ X, ConvexOn ℝ U (f x)) :
    reducedRobustVal X U f (minmaxVal X U f) = minmaxVal X U f := by
  refine le_antisymm
    (reducedRobustVal_le_minmaxVal hX_ne hU_ne hU_comp hf_bddB hf_bddA hf_lsc le_rfl) ?_
  obtain ⟨xHat, hxHat, hxeq⟩ := exists_forall_eq_minmaxVal_of_convex
    hX_ne hX_comp hU_ne hU_comp hf_bddB hf_bddA hf_usc hf_lsc hU_conv hf_conv
  have hUStar_ne : (reducedUncertaintySet X U f (minmaxVal X U f)).Nonempty :=
    (reducedUncertaintySet_nonempty_iff hX_ne hU_ne hU_comp hf_bddA hf_lsc _).mpr le_rfl
  have hcurve : minmaxVal X U f ≤ nominalCurveVal X U f xHat (minmaxVal X U f) :=
    (le_nominalCurveVal_iff hUStar_ne (bddBelow_nominalCurveVal_image hf_bddB hxHat _)).mpr
      fun θ hθ ↦ (hxeq θ hθ).ge
  exact hcurve.trans (le_reducedRobustVal
    (bddAbove_nominalCurveVal_image hUStar_ne hf_bddB hf_bddA) hxHat)

/-- Minimax-gap characterization of the value of human expertise: under compactness,
semicontinuity, boundedness, and convexity in `θ`,
`valueOfHumanExpertise X U f = minmaxVal X U f - robustVal X U f`. -/
theorem valueOfHumanExpertise_eq_minimaxGap
    {E Θ : Type*} [TopologicalSpace E] [TopologicalSpace Θ] [AddCommMonoid Θ] [Module ℝ Θ]
    {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddB : BddBelow (Set.image2 f X U)) (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_usc : ∀ θ ∈ U, UpperSemicontinuousOn (fun x ↦ f x θ) X)
    (hf_lsc : ∀ x ∈ X, LowerSemicontinuousOn (fun θ ↦ f x θ) U)
    (hU_conv : Convex ℝ U) (hf_conv : ∀ x ∈ X, ConvexOn ℝ U (f x)) :
    valueOfHumanExpertise X U f = minmaxVal X U f - robustVal X U f := by
  rw [valueOfHumanExpertise_eq hX_ne hU_ne hU_comp hf_bddB hf_bddA hf_lsc,
    reducedRobustVal_minmaxVal_eq_minmaxVal
      hX_ne hX_comp hU_ne hU_comp hf_bddB hf_bddA hf_usc hf_lsc hU_conv hf_conv]

end MainTheorem

/-! ### Shape of nominal curves (§2.4, Appendix B) -/

section NominalCurveShape

/-- Antitonicity (nonincreasingness) of the nominal curve `η ↦ nominalCurveVal X U f x η` on
`Set.Ici (minmaxVal X U f)` for any `x ∈ X`, under compactness and lower semicontinuity in `θ`
and boundedness of `f` on `X × U`. -/
theorem nominalCurveVal_antitoneOn_Ici_minmaxVal
    {E Θ : Type*} [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddB : BddBelow (Set.image2 f X U)) (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_lsc : ∀ y ∈ X, LowerSemicontinuousOn (fun θ ↦ f y θ) U)
    {x : E} (hx : x ∈ X) :
    AntitoneOn (nominalCurveVal X U f x) (Set.Ici (minmaxVal X U f)) :=
  nominalCurveVal_antitoneOn_Ici
    ((reducedUncertaintySet_nonempty_iff hX_ne hU_ne hU_comp hf_bddA hf_lsc _).mpr le_rfl)
    (bddBelow_image_of_bddBelow_image2 hf_bddB hx)

/-- Convexity of the nominal curve `η ↦ nominalCurveVal X U f x η` on
`Set.Ici (minmaxVal X U f)` for any `x ∈ X`, under compactness of `U`, lower semicontinuity in `θ`,
boundedness of `f` on `X × U`, and convexity of `U` and `θ ↦ f y θ`. -/
theorem convexOn_nominalCurveVal
    {E Θ : Type*} [TopologicalSpace Θ] [AddCommMonoid Θ] [Module ℝ Θ]
    {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddB : BddBelow (Set.image2 f X U)) (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_lsc : ∀ y ∈ X, LowerSemicontinuousOn (fun θ ↦ f y θ) U)
    (hU_conv : Convex ℝ U) (hf_conv : ∀ y ∈ X, ConvexOn ℝ U (f y))
    {x : E} (hx : x ∈ X) :
    ConvexOn ℝ (Set.Ici (minmaxVal X U f)) (nominalCurveVal X U f x) := by
  refine ⟨convex_Ici _, fun η₁ hη₁ η₂ hη₂ a b ha hb hab ↦ ?_⟩
  have hne₁ : (reducedUncertaintySet X U f η₁).Nonempty :=
    (reducedUncertaintySet_nonempty_iff hX_ne hU_ne hU_comp hf_bddA hf_lsc η₁).mpr hη₁
  have hne₂ : (reducedUncertaintySet X U f η₂).Nonempty :=
    (reducedUncertaintySet_nonempty_iff hX_ne hU_ne hU_comp hf_bddA hf_lsc η₂).mpr hη₂
  obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ := exists_nominalCurveVal_eq hU_comp hne₁ hf_lsc hx
  obtain ⟨θ₂, hθ₂_mem, hθ₂_eq⟩ := exists_nominalCurveVal_eq hU_comp hne₂ hf_lsc hx
  have hθ₁U : θ₁ ∈ U := reducedUncertaintySet_subset X U f η₁ hθ₁_mem
  have hθ₂U : θ₂ ∈ U := reducedUncertaintySet_subset X U f η₂ hθ₂_mem
  let θHat : Θ := a • θ₁ + b • θ₂
  have hθHat_mem : θHat ∈ reducedUncertaintySet X U f (a * η₁ + b * η₂) := by
    rw [mem_reducedUncertaintySet_iff]
    refine ⟨hU_conv hθ₁U hθ₂U ha hb hab, fun y hy ↦ ?_⟩
    have h1 : f y θ₁ ≤ η₁ := (mem_reducedUncertaintySet_iff.mp hθ₁_mem).2 y hy
    have h2 : f y θ₂ ≤ η₂ := (mem_reducedUncertaintySet_iff.mp hθ₂_mem).2 y hy
    calc
      f y θHat ≤ a * f y θ₁ + b * f y θ₂ := (hf_conv y hy).2 hθ₁U hθ₂U ha hb hab
      _ ≤ a * η₁ + b * η₂ := by gcongr
  have hcurve_le : nominalCurveVal X U f x (a * η₁ + b * η₂) ≤ f x θHat :=
    nominalCurveVal_le (bddBelow_nominalCurveVal_image hf_bddB hx _) hθHat_mem
  calc
    nominalCurveVal X U f x (a * η₁ + b * η₂) ≤ f x θHat := hcurve_le
    _ ≤ a * f x θ₁ + b * f x θ₂ := (hf_conv x hx).2 hθ₁U hθ₂U ha hb hab
    _ = a * nominalCurveVal X U f x η₁ + b * nominalCurveVal X U f x η₂ := by
      rw [hθ₁_eq, hθ₂_eq]

/-- Right-continuity of the nominal curve `η ↦ nominalCurveVal X U f x η` at the lower threshold
`minmaxVal X U f` within `Set.Ici (minmaxVal X U f)` in an arbitrary topological space `Θ`. -/
theorem continuousWithinAt_nominalCurveVal_minmaxVal
    {E Θ : Type*} [TopologicalSpace Θ] {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddB : BddBelow (Set.image2 f X U)) (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_lsc : ∀ y ∈ X, LowerSemicontinuousOn (fun θ ↦ f y θ) U)
    {x : E} (hx : x ∈ X) :
    ContinuousWithinAt (nominalCurveVal X U f x) (Set.Ici (minmaxVal X U f))
      (minmaxVal X U f) := by
  set uEta : ℝ := minmaxVal X U f
  set v : ℝ → ℝ := nominalCurveVal X U f x
  have hanti : AntitoneOn v (Set.Ici uEta) :=
    nominalCurveVal_antitoneOn_Ici_minmaxVal hX_ne hU_ne hU_comp hf_bddB hf_bddA hf_lsc hx
  refine tendsto_order.mpr ⟨fun c hc ↦ ?_, fun d hd ↦ ?_⟩
  · let F : ℕ → Set Θ := fun n ↦
      reducedUncertaintySet X U f (uEta + 1 / (n + 1 : ℝ)) ∩ {θ : Θ | f x θ ≤ c}
    have hsub : ∀ n : ℕ, F n ⊆ U := fun n θ hθ ↦
      reducedUncertaintySet_subset X U f _ hθ.1
    have hclosed : ∀ n : ℕ, IsClosed ((Subtype.val : U → Θ) ⁻¹' F n) := by
      intro n
      have hopt_lsc : LowerSemicontinuousOn (nominalOpt X f) U :=
        lowerSemicontinuousOn_nominalOpt hf_bddA hf_lsc
      obtain ⟨v₁, hv₁_closed, hv₁_eq⟩ :=
        lowerSemicontinuousOn_iff_preimage_Iic.mp hopt_lsc (uEta + 1 / (n + 1 : ℝ))
      obtain ⟨v₂, hv₂_closed, hv₂_eq⟩ :=
        lowerSemicontinuousOn_iff_preimage_Iic.mp (hf_lsc x hx) c
      have hpre : (Subtype.val : U → Θ) ⁻¹' F n = (Subtype.val : U → Θ) ⁻¹' (v₁ ∩ v₂) := by
        ext θ
        have hθU : (θ : Θ) ∈ U := θ.2
        have hmem1 : (θ : Θ) ∈ U ∩ nominalOpt X f ⁻¹' Set.Iic (uEta + 1 / (n + 1 : ℝ)) ↔
            (θ : Θ) ∈ U ∩ v₁ := by
          rw [hv₁_eq]
        have hmem2 : (θ : Θ) ∈ U ∩ (fun θ' ↦ f x θ') ⁻¹' Set.Iic c ↔ (θ : Θ) ∈ U ∩ v₂ := by
          rw [hv₂_eq]
        have hnom_iff : (θ : Θ) ∈ reducedUncertaintySet X U f (uEta + 1 / (n + 1 : ℝ)) ↔
            nominalOpt X f θ ≤ uEta + 1 / (n + 1 : ℝ) := by
          rw [mem_reducedUncertaintySet_iff_nominalOpt_le hX_ne
            (bddAbove_image_of_bddAbove_image2 hf_bddA hθU)]
          exact and_iff_right hθU
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, F] at hmem1 hmem2 ⊢
        constructor
        · rintro ⟨hθred, hfc⟩
          exact ⟨(hmem1.mp ⟨hθU, hnom_iff.mp hθred⟩).2, (hmem2.mp ⟨hθU, hfc⟩).2⟩
        · rintro ⟨hv₁m, hv₂m⟩
          exact ⟨hnom_iff.mpr (hmem1.mpr ⟨hθU, hv₁m⟩).2, (hmem2.mpr ⟨hθU, hv₂m⟩).2⟩
      rw [hpre]
      exact (hv₁_closed.inter hv₂_closed).preimage continuous_subtype_val
    have hempty : (⋂ n : ℕ, F n) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro θ hθ
      have hθ0 := Set.mem_iInter.mp hθ 0
      have hθU : θ ∈ U := hsub 0 hθ0
      have hfc : f x θ ≤ c := hθ0.2
      have hle_uEta : ∀ y ∈ X, f y θ ≤ uEta := by
        intro y hy
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        have hθn := Set.mem_iInter.mp hθ n
        have hfy : f y θ ≤ uEta + 1 / (n + 1 : ℝ) :=
          (mem_reducedUncertaintySet_iff.mp hθn.1).2 y hy
        linarith
      have hθ_uEta : θ ∈ reducedUncertaintySet X U f uEta :=
        mem_reducedUncertaintySet_iff.mpr ⟨hθU, hle_uEta⟩
      have hv_le : v uEta ≤ f x θ :=
        nominalCurveVal_le (bddBelow_nominalCurveVal_image hf_bddB hx uEta) hθ_uEta
      linarith
    obtain ⟨s, hs_ne, hs_empty⟩ :=
      compact_iInter_subtype_eq_empty_imp_exists_finset hU_comp hsub hclosed hempty
    let N : ℕ := s.max' hs_ne
    have hN_empty : F N = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro θ hθN
      have hθs : θ ∈ ⋂ m ∈ s, F m := by
        refine Set.mem_iInter₂.mpr fun m hm ↦ ?_
        have hm_le : m ≤ N := Finset.le_max' s m hm
        have hinc : uEta + 1 / (N + 1 : ℝ) ≤ uEta + 1 / (m + 1 : ℝ) := by
          gcongr
        exact ⟨reducedUncertaintySet_mono hinc hθN.1, hθN.2⟩
      rw [hs_empty] at hθs
      exact hθs
    set ηN : ℝ := uEta + 1 / (N + 1 : ℝ)
    have hηN_gt : uEta < ηN := lt_add_of_pos_right _ (by positivity)
    have hU_N_ne : (reducedUncertaintySet X U f ηN).Nonempty :=
      (reducedUncertaintySet_nonempty_iff hX_ne hU_ne hU_comp hf_bddA hf_lsc ηN).mpr hηN_gt.le
    obtain ⟨θN, hθN_mem, hθN_eq⟩ := exists_nominalCurveVal_eq hU_comp hU_N_ne hf_lsc hx
    have hlt_vN : c < v ηN := by
      by_contra! hle
      have hmem : θN ∈ F N := ⟨hθN_mem, show f x θN ≤ c by rwa [← hθN_eq]⟩
      rw [hN_empty] at hmem
      exact hmem
    have hmem_nhds : Set.Ici uEta ∩ Set.Iio ηN ∈ nhdsWithin uEta (Set.Ici uEta) :=
      inter_mem_nhdsWithin (Set.Ici uEta) (Iio_mem_nhds hηN_gt)
    refine Filter.Eventually.mono hmem_nhds fun η ⟨hη_ge, hη_lt⟩ ↦ ?_
    exact hlt_vN.trans_le (hanti hη_ge hηN_gt.le hη_lt.le)
  · refine Filter.Eventually.mono self_mem_nhdsWithin fun η hη ↦ ?_
    exact (hanti Set.self_mem_Ici hη hη).trans_lt hd

/-- Continuity of the nominal curve `η ↦ nominalCurveVal X U f x η` on `Set.Ici (minmaxVal X U f)`
for any `x ∈ X`, under compactness of `U`, lower semicontinuity in `θ`, boundedness of `f` on
`X × U`, and convexity of `U` and `θ ↦ f y θ`. -/
theorem continuousOn_nominalCurveVal
    {E Θ : Type*} [TopologicalSpace Θ] [AddCommMonoid Θ] [Module ℝ Θ]
    {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddB : BddBelow (Set.image2 f X U)) (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_lsc : ∀ y ∈ X, LowerSemicontinuousOn (fun θ ↦ f y θ) U)
    (hU_conv : Convex ℝ U) (hf_conv : ∀ y ∈ X, ConvexOn ℝ U (f y))
    {x : E} (hx : x ∈ X) :
    ContinuousOn (nominalCurveVal X U f x) (Set.Ici (minmaxVal X U f)) :=
  (convexOn_nominalCurveVal hX_ne hU_ne hU_comp hf_bddB hf_bddA hf_lsc hU_conv hf_conv hx)
    |>.continuousOn_Ici
      (continuousWithinAt_nominalCurveVal_minmaxVal
        hX_ne hU_ne hU_comp hf_bddB hf_bddA hf_lsc hx)

/-- Combined shape theorem for the nominal curve on `Set.Ici (etaLower X U f)`: under compactness
of `U`, lower semicontinuity in `θ`, boundedness of `f` on `X × U`, and convexity of `U` and
`θ ↦ f y θ`, the curve `η ↦ nominalCurveVal X U f x η` is nonincreasing, convex, and continuous
on `[etaLower X U f, ∞)`. -/
theorem nominalCurveVal_shape_on_Ici_etaLower
    {E Θ : Type*} [TopologicalSpace Θ] [AddCommMonoid Θ] [Module ℝ Θ]
    {X : Set E} {U : Set Θ} {f : E → Θ → ℝ}
    (hX_ne : X.Nonempty) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hf_bddB : BddBelow (Set.image2 f X U)) (hf_bddA : BddAbove (Set.image2 f X U))
    (hf_lsc : ∀ y ∈ X, LowerSemicontinuousOn (fun θ ↦ f y θ) U)
    (hU_conv : Convex ℝ U) (hf_conv : ∀ y ∈ X, ConvexOn ℝ U (f y))
    {x : E} (hx : x ∈ X) :
    AntitoneOn (nominalCurveVal X U f x) (Set.Ici (etaLower X U f)) ∧
    ConvexOn ℝ (Set.Ici (etaLower X U f)) (nominalCurveVal X U f x) ∧
    ContinuousOn (nominalCurveVal X U f x) (Set.Ici (etaLower X U f)) := by
  rw [etaLower_eq_minmaxVal hX_ne hU_ne hU_comp hf_bddA hf_lsc]
  exact ⟨nominalCurveVal_antitoneOn_Ici_minmaxVal hX_ne hU_ne hU_comp hf_bddB hf_bddA hf_lsc hx,
    convexOn_nominalCurveVal hX_ne hU_ne hU_comp hf_bddB hf_bddA hf_lsc hU_conv hf_conv hx,
    continuousOn_nominalCurveVal hX_ne hU_ne hU_comp hf_bddB hf_bddA hf_lsc hU_conv hf_conv hx⟩

end NominalCurveShape

/-! ### Illustrative examples (§3.2) -/

section Examples

open MeasureTheory
open scoped ENNReal

/-- Unique optimal mixed strategy `(1/2) δ_{-1} + (1/2) δ_1` on `({-1, 1} : Set ℝ)` for the
bilinear payoff example. -/
noncomputable def μStar : ProbabilityMeasure ({-1, 1} : Set ℝ) :=
  ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac ⟨-1, by simp⟩ +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ⟨1, by simp⟩,
   ⟨by
      simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, one_div]
      exact ENNReal.inv_two_add_inv_two⟩⟩

/-- Underlying measure of `μStar` as an explicit weighted sum of Dirac measures. -/
theorem toMeasure_μStar :
    (μStar : Measure ({-1, 1} : Set ℝ)) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac ⟨-1, by simp⟩ +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ⟨1, by simp⟩ := by
  rfl

/-- Expected payoff `∫ x, θ * x ∂μ` of a mixed strategy `μ` on `({-1, 1} : Set ℝ)` at parameter
`θ`. -/
noncomputable def expectedPayoff (μ : ProbabilityMeasure ({-1, 1} : Set ℝ)) (θ : ℝ) : ℝ :=
  ∫ x, θ * x.1 ∂(μ : Measure ({-1, 1} : Set ℝ))

theorem expectedPayoff_def (μ : ProbabilityMeasure ({-1, 1} : Set ℝ)) (θ : ℝ) :
    expectedPayoff μ θ = ∫ x, θ * x.1 ∂(μ : Measure ({-1, 1} : Set ℝ)) := by
  rfl

private lemma nominalOpt_example1 (θ : ℝ) :
    nominalOpt ({-1, 1} : Set ℝ) (fun x θ' ↦ θ' * x) θ = |θ| := by
  by_cases hθ : 0 ≤ θ
  · have hmax : IsMaxOn (fun x ↦ θ * x) ({-1, 1} : Set ℝ) 1 := isMaxOn_iff.mpr fun x hx ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> linarith
    rw [IsMaxOn.nominalOpt_eq (by simp) hmax, mul_one, abs_of_nonneg hθ]
  · have hθ' : θ ≤ 0 := le_of_not_ge hθ
    have hmax : IsMaxOn (fun x ↦ θ * x) ({-1, 1} : Set ℝ) (-1) := isMaxOn_iff.mpr fun x hx ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> linarith
    rw [IsMaxOn.nominalOpt_eq (by simp) hmax, mul_neg_one, abs_of_nonpos hθ']

private lemma worstCaseVal_example1_Icc {x : ℝ} (hx : x ∈ ({-1, 1} : Set ℝ)) :
    worstCaseVal (Set.Icc (-1 : ℝ) 1) (fun x' θ ↦ θ * x') x = -1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · have hmin : IsMinOn (fun θ ↦ θ * (-1 : ℝ)) (Set.Icc (-1 : ℝ) 1) 1 :=
      isMinOn_iff.mpr fun θ hθ ↦ by linarith [hθ.1, hθ.2]
    rw [IsMinOn.worstCaseVal_eq (by norm_num) hmin]
    ring
  · have hmin : IsMinOn (fun θ ↦ θ * (1 : ℝ)) (Set.Icc (-1 : ℝ) 1) (-1) :=
      isMinOn_iff.mpr fun θ hθ ↦ by linarith [hθ.1, hθ.2]
    rw [IsMinOn.worstCaseVal_eq (by norm_num) hmin]
    ring

private lemma example1_mixed_formula (μ : ProbabilityMeasure ({-1, 1} : Set ℝ)) (θ : ℝ) :
    expectedPayoff μ θ =
      ((μ : Measure ({-1, 1} : Set ℝ)).real {⟨1, by simp⟩} -
        (μ : Measure ({-1, 1} : Set ℝ)).real {⟨-1, by simp⟩}) * θ := by
  classical
  let negOne : ({-1, 1} : Set ℝ) := ⟨-1, by simp⟩
  let posOne : ({-1, 1} : Set ℝ) := ⟨1, by simp⟩
  have hne : negOne ≠ posOne := by
    intro h
    have hval : (-1 : ℝ) = 1 := congrArg Subtype.val h
    norm_num at hval
  let s : Finset ({-1, 1} : Set ℝ) := {negOne, posOne}
  have hs_univ : (s : Set ({-1, 1} : Set ℝ)) = Set.univ := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_univ, iff_true, s]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hint1 : IntegrableOn (fun x : ({-1, 1} : Set ℝ) ↦ θ * x.1) {negOne} (μ : Measure _) :=
    integrableOn_singleton
  have hint2 : IntegrableOn (fun x : ({-1, 1} : Set ℝ) ↦ θ * x.1) {posOne} (μ : Measure _) :=
    integrableOn_singleton
  have hints : IntegrableOn (fun x : ({-1, 1} : Set ℝ) ↦ θ * x.1) (s : Set _) (μ : Measure _) := by
    have hcoe : (s : Set ({-1, 1} : Set ℝ)) = {negOne} ∪ {posOne} := by
      ext x
      simp [s, or_comm]
    rw [hcoe]
    exact hint1.union hint2
  rw [expectedPayoff_def, ← setIntegral_univ, ← hs_univ, setIntegral_finset s hints,
    Finset.sum_pair hne]
  simp only [smul_eq_mul, negOne, posOne]
  ring

private lemma example1_mixed_sum_one (μ : ProbabilityMeasure ({-1, 1} : Set ℝ)) :
    (μ : Measure ({-1, 1} : Set ℝ)).real {⟨-1, by simp⟩} +
      (μ : Measure ({-1, 1} : Set ℝ)).real {⟨1, by simp⟩} = 1 := by
  let negOne : ({-1, 1} : Set ℝ) := ⟨-1, by simp⟩
  let posOne : ({-1, 1} : Set ℝ) := ⟨1, by simp⟩
  have hdisj : Disjoint ({negOne} : Set _) {posOne} := by
    rw [Set.disjoint_singleton]
    intro h
    have hval : (-1 : ℝ) = 1 := congrArg Subtype.val h
    norm_num at hval
  have huniv : ({negOne} : Set ({-1, 1} : Set ℝ)) ∪ {posOne} = Set.univ := by
    ext ⟨x, hx⟩
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  rw [← measureReal_union hdisj (MeasurableSet.singleton posOne)
      (measure_ne_top _ _) (measure_ne_top _ _), huniv, measureReal_def, measure_univ,
    ENNReal.toReal_one]

/-- Joint verification of nonemptiness, compactness, boundedness, semicontinuity, and convexity
for the bilinear payoff `f(x, θ) = θ * x` on `{-1, 1} × [-1, 1]`. -/
theorem example1_assumptions :
    ({-1, 1} : Set ℝ).Nonempty ∧
    IsCompact ({-1, 1} : Set ℝ) ∧
    (Set.Icc (-1 : ℝ) 1).Nonempty ∧
    IsCompact (Set.Icc (-1 : ℝ) 1) ∧
    BddBelow (Set.image2 (fun x θ : ℝ ↦ θ * x) {-1, 1} (Set.Icc (-1 : ℝ) 1)) ∧
    BddAbove (Set.image2 (fun x θ : ℝ ↦ θ * x) {-1, 1} (Set.Icc (-1 : ℝ) 1)) ∧
    (∀ θ ∈ Set.Icc (-1 : ℝ) 1,
      UpperSemicontinuousOn (fun x : ℝ ↦ θ * x) ({-1, 1} : Set ℝ)) ∧
    (∀ x ∈ ({-1, 1} : Set ℝ),
      LowerSemicontinuousOn (fun θ : ℝ ↦ θ * x) (Set.Icc (-1 : ℝ) 1)) ∧
    Convex ℝ (Set.Icc (-1 : ℝ) 1) ∧
    ∀ x ∈ ({-1, 1} : Set ℝ), ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun θ : ℝ ↦ θ * x) := by
  refine ⟨⟨1, by simp⟩, (isCompact_singleton.insert (-1 : ℝ)), ⟨0, by norm_num⟩, isCompact_Icc,
    ⟨-1, ?_⟩, ⟨1, ?_⟩, ?_, ?_, convex_Icc (-1) 1, ?_⟩
  · rintro _ ⟨x, hx, θ, hθ, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> linarith [hθ.1, hθ.2]
  · rintro _ ⟨x, hx, θ, hθ, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> linarith [hθ.1, hθ.2]
  · intro θ _
    exact (continuous_const.mul continuous_id).continuousOn.upperSemicontinuousOn
  · intro x _
    exact (continuous_id.mul continuous_const).continuousOn.lowerSemicontinuousOn
  · intro x _
    refine ⟨convex_Icc (-1) 1, fun θ₁ _ θ₂ _ a b _ _ _ ↦ le_of_eq (by ring)⟩

/-- Pure-strategy robust, worst-case, and min-max values for `f(x, θ) = θ * x` on
`{-1, 1} × [-1, 1]`: `robustVal = -1`, `worstCaseVal = -1` on `{-1, 1}`, and `minmaxVal = 0`. -/
theorem example1_pure_values :
    robustVal ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1) (fun x θ ↦ θ * x) = -1 ∧
    (∀ x ∈ ({-1, 1} : Set ℝ),
      worstCaseVal (Set.Icc (-1 : ℝ) 1) (fun x' θ ↦ θ * x') x = -1) ∧
    minmaxVal ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1) (fun x θ ↦ θ * x) = 0 := by
  refine ⟨?_, fun x hx ↦ worstCaseVal_example1_Icc hx, ?_⟩
  · have hmax : IsMaxOn (worstCaseVal (Set.Icc (-1 : ℝ) 1) (fun x θ ↦ θ * x))
        ({-1, 1} : Set ℝ) 1 := isMaxOn_iff.mpr fun x hx ↦ by
      rw [worstCaseVal_example1_Icc hx, worstCaseVal_example1_Icc (by simp)]
    rw [IsMaxOn.robustVal_eq (by simp) hmax, worstCaseVal_example1_Icc (by simp)]
  · have hmin : IsMinOn (nominalOpt ({-1, 1} : Set ℝ) (fun x θ ↦ θ * x))
        (Set.Icc (-1 : ℝ) 1) 0 := isMinOn_iff.mpr fun θ _ ↦ by
      rw [nominalOpt_example1 0, nominalOpt_example1 θ, abs_zero]
      exact abs_nonneg θ
    rw [IsMinOn.minmaxVal_eq (by norm_num) hmin, nominalOpt_example1 0, abs_zero]

/-- Mixed-strategy minimax value and unique optimal mixed strategy `μStar` for
`f(x, θ) = θ * x` on `{-1, 1} × [-1, 1]`. -/
theorem example1_mixed_strategies :
    sSup (Set.range fun μ : ProbabilityMeasure ({-1, 1} : Set ℝ) ↦
      sInf ((expectedPayoff μ) '' Set.Icc (-1 : ℝ) 1)) = 0 ∧
    ∀ μ : ProbabilityMeasure ({-1, 1} : Set ℝ),
      sInf ((expectedPayoff μ) '' Set.Icc (-1 : ℝ) 1) = 0 ↔ μ = μStar := by
  let negOne : ({-1, 1} : Set ℝ) := ⟨-1, by simp⟩
  let posOne : ({-1, 1} : Set ℝ) := ⟨1, by simp⟩
  have hs1 : (μStar : Measure ({-1, 1} : Set ℝ)) {negOne} = (1 / 2 : ℝ≥0∞) := by
    rw [toMeasure_μStar, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply, Measure.dirac_apply, Set.indicator_of_mem (Set.mem_singleton _),
      Set.indicator_of_notMem (fun h ↦ by have hv := congrArg Subtype.val h; norm_num at hv)]
    simp
  have hs2 : (μStar : Measure ({-1, 1} : Set ℝ)) {posOne} = (1 / 2 : ℝ≥0∞) := by
    rw [toMeasure_μStar, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply, Measure.dirac_apply,
      Set.indicator_of_notMem (fun h ↦ by have hv := congrArg Subtype.val h; norm_num at hv),
      Set.indicator_of_mem (Set.mem_singleton _)]
    simp
  have hinf_eq : ∀ μ : ProbabilityMeasure ({-1, 1} : Set ℝ),
      sInf ((expectedPayoff μ) '' Set.Icc (-1 : ℝ) 1) =
        -|((μ : Measure ({-1, 1} : Set ℝ)).real {posOne} -
          (μ : Measure ({-1, 1} : Set ℝ)).real {negOne})| := by
    intro μ
    set d : ℝ := (μ : Measure ({-1, 1} : Set ℝ)).real {posOne} -
      (μ : Measure ({-1, 1} : Set ℝ)).real {negOne}
    have himg_ne : ((expectedPayoff μ) '' Set.Icc (-1 : ℝ) 1).Nonempty :=
      ⟨_, Set.mem_image_of_mem (expectedPayoff μ) (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)⟩
    by_cases hd : 0 ≤ d
    · have hglb : IsGLB ((expectedPayoff μ) '' Set.Icc (-1 : ℝ) 1) (-d) := by
        refine ⟨?_, ?_⟩
        · rintro _ ⟨θ, hθ, rfl⟩
          rw [example1_mixed_formula]
          nlinarith [hθ.1, hθ.2]
        · intro b hb
          refine hb ⟨-1, by norm_num, ?_⟩
          rw [example1_mixed_formula]
          ring
      rw [hglb.csInf_eq himg_ne, abs_of_nonneg hd]
    · have hd' : d ≤ 0 := le_of_not_ge hd
      have hglb : IsGLB ((expectedPayoff μ) '' Set.Icc (-1 : ℝ) 1) d := by
        refine ⟨?_, ?_⟩
        · rintro _ ⟨θ, hθ, rfl⟩
          rw [example1_mixed_formula]
          nlinarith [hθ.1, hθ.2]
        · intro b hb
          refine hb ⟨1, by norm_num, ?_⟩
          rw [example1_mixed_formula]
          ring
      rw [hglb.csInf_eq himg_ne, abs_of_nonpos hd', neg_neg]
  have huniq : ∀ μ : ProbabilityMeasure ({-1, 1} : Set ℝ),
      sInf ((expectedPayoff μ) '' Set.Icc (-1 : ℝ) 1) = 0 ↔ μ = μStar := by
    intro μ
    constructor
    · intro hzero
      rw [hinf_eq μ, neg_eq_zero, abs_eq_zero, sub_eq_zero] at hzero
      have hsum : (μ : Measure ({-1, 1} : Set ℝ)).real {negOne} +
          (μ : Measure ({-1, 1} : Set ℝ)).real {posOne} = 1 := example1_mixed_sum_one μ
      have hp : (μ : Measure ({-1, 1} : Set ℝ)).real {negOne} = 1 / 2 := by linarith
      have hq : (μ : Measure ({-1, 1} : Set ℝ)).real {posOne} = 1 / 2 := by linarith
      have hm1 : (μ : Measure ({-1, 1} : Set ℝ)) {negOne} = (1 / 2 : ℝ≥0∞) := by
        rw [← ofReal_measureReal (μ := (μ : Measure _)) (s := {negOne}) (measure_ne_top _ _),
          hp, ENNReal.ofReal_div_of_pos (by norm_num)]
        simp
      have hm2 : (μ : Measure ({-1, 1} : Set ℝ)) {posOne} = (1 / 2 : ℝ≥0∞) := by
        rw [← ofReal_measureReal (μ := (μ : Measure _)) (s := {posOne}) (measure_ne_top _ _),
          hq, ENNReal.ofReal_div_of_pos (by norm_num)]
        simp
      refine ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq μ μStar fun s _ ↦ ?_
      by_cases h1 : negOne ∈ s <;> by_cases h2 : posOne ∈ s
      · have hs_univ : s = Set.univ := by
          ext ⟨x, hx⟩
          simp only [Set.mem_univ, iff_true]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [hs_univ, measure_univ, measure_univ]
      · have hs_eq : s = {negOne} := by
          ext ⟨x, hx⟩
          simp only [Set.mem_singleton_iff]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          refine ⟨fun hx_s ↦ ?_, fun hx_eq ↦ hx_eq ▸ h1⟩
          rcases hx with rfl | rfl <;> [rfl; exact absurd hx_s h2]
        rw [hs_eq, hm1, hs1]
      · have hs_eq : s = {posOne} := by
          ext ⟨x, hx⟩
          simp only [Set.mem_singleton_iff]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          refine ⟨fun hx_s ↦ ?_, fun hx_eq ↦ hx_eq ▸ h2⟩
          rcases hx with rfl | rfl <;> [exact absurd hx_s h1; rfl]
        rw [hs_eq, hm2, hs2]
      · have hs_eq : s = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro ⟨x, hx⟩ hx_s
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl <;> [exact h1 hx_s; exact h2 hx_s]
        rw [hs_eq, measure_empty, measure_empty]
    · rintro rfl
      rw [hinf_eq μStar, measureReal_def, measureReal_def, hs1, hs2, sub_self, abs_zero, neg_zero]
  refine ⟨IsGreatest.csSup_eq ⟨⟨μStar, (huniq μStar).mpr rfl⟩, ?_⟩, huniq⟩
  rintro _ ⟨μ, rfl⟩
  change sInf (expectedPayoff μ '' Set.Icc (-1 : ℝ) 1) ≤ 0
  rw [hinf_eq μ]
  exact neg_nonpos.mpr (abs_nonneg _)

/-- Exact characterization of the reduced uncertainty set for `f(x, θ) = θ * x` on
`{-1, 1} × [-1, 1]` across `η < 0`, `0 ≤ η < 1`, and `1 ≤ η`. -/
theorem example1_reducedUncertaintySet :
    (∀ {η : ℝ}, η < 0 →
      reducedUncertaintySet ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1)
        (fun x θ ↦ θ * x) η = ∅) ∧
    (∀ {η : ℝ}, 0 ≤ η → η < 1 →
      reducedUncertaintySet ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1)
        (fun x θ ↦ θ * x) η = Set.Icc (-η) η) ∧
    (∀ {η : ℝ}, 1 ≤ η →
      reducedUncertaintySet ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1)
        (fun x θ ↦ θ * x) η = Set.Icc (-1) 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro η hη
    rw [Set.eq_empty_iff_forall_notMem]
    intro θ hθ
    rw [mem_reducedUncertaintySet_iff] at hθ
    have h1 : θ * (-1) ≤ η := hθ.2 (-1) (by simp)
    have h2 : θ * 1 ≤ η := hθ.2 1 (by simp)
    linarith
  · intro η hη0 hη1
    ext θ
    rw [mem_reducedUncertaintySet_iff]
    simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hle⟩
      have h1 : θ * (-1) ≤ η := hle (-1) (Or.inl rfl)
      have h2 : θ * 1 ≤ η := hle 1 (Or.inr rfl)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rintro x (rfl | rfl) <;> linarith
  · intro η hη
    refine reducedUncertaintySet_eq_self_of_le fun θ hθ x hx ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> linarith [hθ.1, hθ.2]

/-- Reduced robust value and nominal curves for `f(x, θ) = θ * x` on `{-1, 1} × [-1, 1]`:
for all `η ≥ 0`, `reducedRobustVal = max (-1) (-η)` and every policy in `{-1, 1}` attains this
bound identically on its nominal curve. -/
theorem example1_reducedRobustVal {η : ℝ} (hη : 0 ≤ η) :
    reducedRobustVal ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1) (fun x θ ↦ θ * x) η =
      max (-1) (-η) ∧
    ∀ x ∈ ({-1, 1} : Set ℝ),
      nominalCurveVal ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1) (fun x' θ ↦ θ * x') x η =
        reducedRobustVal ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1) (fun x' θ ↦ θ * x') η := by
  have hcurve : ∀ x ∈ ({-1, 1} : Set ℝ),
      nominalCurveVal ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1) (fun x' θ ↦ θ * x') x η =
        max (-1) (-η) := by
    intro x hx
    rcases lt_or_ge η 1 with hη1 | hη1
    · have hUη : reducedUncertaintySet ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1)
          (fun x' θ ↦ θ * x') η = Set.Icc (-η) η :=
        example1_reducedUncertaintySet.2.1 hη hη1
      have hmax_eq : max (-1) (-η) = -η := max_eq_right (by linarith)
      rw [hmax_eq]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · have hmin : IsMinOn (fun θ ↦ θ * (-1 : ℝ))
            (reducedUncertaintySet ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1)
              (fun x' θ ↦ θ * x') η) η := isMinOn_iff.mpr fun θ hθ ↦ by
          rw [hUη] at hθ
          linarith [hθ.1, hθ.2]
        have hη_mem : η ∈ reducedUncertaintySet ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1)
            (fun x' θ ↦ θ * x') η := by
          rw [hUη]
          exact ⟨by linarith, le_rfl⟩
        rw [IsMinOn.nominalCurveVal_eq hη_mem hmin]
        ring
      · have hmin : IsMinOn (fun θ ↦ θ * (1 : ℝ))
            (reducedUncertaintySet ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1)
              (fun x' θ ↦ θ * x') η) (-η) := isMinOn_iff.mpr fun θ hθ ↦ by
          rw [hUη] at hθ
          linarith [hθ.1, hθ.2]
        have hη_mem : -η ∈ reducedUncertaintySet ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1)
            (fun x' θ ↦ θ * x') η := by
          rw [hUη]
          exact ⟨le_rfl, by linarith⟩
        rw [IsMinOn.nominalCurveVal_eq hη_mem hmin]
        ring
    · have hUη : reducedUncertaintySet ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1)
          (fun x' θ ↦ θ * x') η = Set.Icc (-1) 1 :=
        example1_reducedUncertaintySet.2.2 hη1
      have hmax_eq : max (-1) (-η) = -1 := max_eq_left (by linarith)
      have hwc := worstCaseVal_example1_Icc hx
      rw [worstCaseVal_def] at hwc
      rw [hmax_eq, nominalCurveVal_def, hUη]
      exact hwc
  have hmax : IsMaxOn (fun x ↦ nominalCurveVal ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1)
      (fun x' θ ↦ θ * x') x η) ({-1, 1} : Set ℝ) 1 := isMaxOn_iff.mpr fun x hx ↦ by
    rw [hcurve x hx, hcurve 1 (by simp)]
  have hred : reducedRobustVal ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1)
      (fun x θ ↦ θ * x) η = max (-1) (-η) := by
    rw [IsMaxOn.reducedRobustVal_eq (by simp) hmax, hcurve 1 (by simp)]
  exact ⟨hred, fun x hx ↦ (hcurve x hx).trans hred.symm⟩

/-- Exact value of human expertise `Δ = 1` for `f(x, θ) = θ * x` on `{-1, 1} × [-1, 1]`, deduced
from the minimax-gap characterization. -/
theorem example1_valueOfHumanExpertise :
    valueOfHumanExpertise ({-1, 1} : Set ℝ) (Set.Icc (-1 : ℝ) 1) (fun x θ ↦ θ * x) = 1 := by
  obtain ⟨hX_ne, hX_comp, hU_ne, hU_comp, hf_bddB, hf_bddA, hf_usc, hf_lsc, hU_conv, hf_conv⟩ :=
    example1_assumptions
  rw [valueOfHumanExpertise_eq_minimaxGap
    hX_ne hX_comp hU_ne hU_comp hf_bddB hf_bddA hf_usc hf_lsc hU_conv hf_conv]
  obtain ⟨hrob, _, hmin⟩ := example1_pure_values
  rw [hmin, hrob]
  norm_num

/-- Non-convex counterexample: when `U₂ = {-1, 1}` is non-convex and `X₁ = {-1, 1}`,
`f(x, θ) = θ * x`, we have `robustVal = -1`, `minmaxVal = 1`, `reducedRobustVal = -1` for all
`η ≥ 1`, and `valueOfHumanExpertise = 0 ≠ minmaxVal - robustVal`. -/
theorem example2_nonconvex_failure :
    ¬ Convex ℝ ({-1, 1} : Set ℝ) ∧
    robustVal ({-1, 1} : Set ℝ) ({-1, 1} : Set ℝ) (fun x θ ↦ θ * x) = -1 ∧
    minmaxVal ({-1, 1} : Set ℝ) ({-1, 1} : Set ℝ) (fun x θ ↦ θ * x) = 1 ∧
    (∀ {η : ℝ}, 1 ≤ η →
      reducedRobustVal ({-1, 1} : Set ℝ) ({-1, 1} : Set ℝ) (fun x θ ↦ θ * x) η = -1) ∧
    valueOfHumanExpertise ({-1, 1} : Set ℝ) ({-1, 1} : Set ℝ) (fun x θ ↦ θ * x) = 0 ∧
    valueOfHumanExpertise ({-1, 1} : Set ℝ) ({-1, 1} : Set ℝ) (fun x θ ↦ θ * x) ≠
      minmaxVal ({-1, 1} : Set ℝ) ({-1, 1} : Set ℝ) (fun x θ ↦ θ * x) -
        robustVal ({-1, 1} : Set ℝ) ({-1, 1} : Set ℝ) (fun x θ ↦ θ * x) := by
  have hnot_conv : ¬ Convex ℝ ({-1, 1} : Set ℝ) := by
    intro hconv
    have hmem : ((1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ)) ∈ ({-1, 1} : Set ℝ) :=
      hconv (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    norm_num at hmem
  have hwc : ∀ x ∈ ({-1, 1} : Set ℝ),
      worstCaseVal ({-1, 1} : Set ℝ) (fun x' θ ↦ θ * x') x = -1 := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · have hmin : IsMinOn (fun θ ↦ θ * (-1 : ℝ)) ({-1, 1} : Set ℝ) 1 := by
        intro θ hθ
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hθ
        rcases hθ with rfl | rfl <;> norm_num
      rw [IsMinOn.worstCaseVal_eq (by simp) hmin]
      ring
    · have hmin : IsMinOn (fun θ ↦ θ * (1 : ℝ)) ({-1, 1} : Set ℝ) (-1) := by
        intro θ hθ
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hθ
        rcases hθ with rfl | rfl <;> norm_num
      rw [IsMinOn.worstCaseVal_eq (by simp) hmin]
      ring
  have hrob : robustVal ({-1, 1} : Set ℝ) ({-1, 1} : Set ℝ) (fun x θ ↦ θ * x) = -1 := by
    have hmax : IsMaxOn (worstCaseVal ({-1, 1} : Set ℝ) (fun x θ ↦ θ * x))
        ({-1, 1} : Set ℝ) 1 := isMaxOn_iff.mpr fun x hx ↦ by
      rw [hwc x hx, hwc 1 (by simp)]
    rw [IsMaxOn.robustVal_eq (by simp) hmax, hwc 1 (by simp)]
  have hminmax : minmaxVal ({-1, 1} : Set ℝ) ({-1, 1} : Set ℝ) (fun x θ ↦ θ * x) = 1 := by
    have hmin : IsMinOn (nominalOpt ({-1, 1} : Set ℝ) (fun x θ ↦ θ * x))
        ({-1, 1} : Set ℝ) 1 := isMinOn_iff.mpr fun θ hθ ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hθ
      rw [nominalOpt_example1 1, nominalOpt_example1 θ]
      rcases hθ with rfl | rfl <;> norm_num
    rw [IsMinOn.minmaxVal_eq (by simp) hmin, nominalOpt_example1 1, abs_one]
  have hred : ∀ {η : ℝ}, 1 ≤ η →
      reducedRobustVal ({-1, 1} : Set ℝ) ({-1, 1} : Set ℝ) (fun x θ ↦ θ * x) η = -1 := by
    intro η hη
    have hUη : reducedUncertaintySet ({-1, 1} : Set ℝ) ({-1, 1} : Set ℝ)
        (fun x θ ↦ θ * x) η = {-1, 1} := by
      refine reducedUncertaintySet_eq_self_of_le fun θ hθ x hx ↦ ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hθ hx
      rcases hθ with rfl | rfl <;> rcases hx with rfl | rfl <;> linarith
    have hnc :
        (fun x ↦ nominalCurveVal ({-1, 1} : Set ℝ) ({-1, 1} : Set ℝ)
          (fun x' θ ↦ θ * x') x η) =
        worstCaseVal ({-1, 1} : Set ℝ) (fun x' θ ↦ θ * x') := by
      ext x
      rw [nominalCurveVal_def, hUη, worstCaseVal_def]
    rw [reducedRobustVal_def, hnc, ← robustVal_def, hrob]
  have hvhe : valueOfHumanExpertise ({-1, 1} : Set ℝ) ({-1, 1} : Set ℝ) (fun x θ ↦ θ * x) = 0 := by
    have hbddB : BddBelow (Set.image2 (fun x θ : ℝ ↦ θ * x) {-1, 1} {-1, 1}) := by
      refine ⟨-1, ?_⟩
      rintro _ ⟨x, hx, θ, hθ, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hθ
      rcases hx with rfl | rfl <;> rcases hθ with rfl | rfl <;> norm_num
    have hbddA : BddAbove (Set.image2 (fun x θ : ℝ ↦ θ * x) {-1, 1} {-1, 1}) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨x, hx, θ, hθ, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hθ
      rcases hx with rfl | rfl <;> rcases hθ with rfl | rfl <;> norm_num
    have hlsc : ∀ x ∈ ({-1, 1} : Set ℝ),
        LowerSemicontinuousOn (fun θ : ℝ ↦ θ * x) ({-1, 1} : Set ℝ) := fun x _ ↦
      (continuous_id.mul continuous_const).continuousOn.lowerSemicontinuousOn
    rw [valueOfHumanExpertise_eq ⟨1, by simp⟩ ⟨1, by simp⟩
      (isCompact_singleton.insert (-1 : ℝ)) hbddB hbddA hlsc, hminmax, hred le_rfl, hrob]
    norm_num
  refine ⟨hnot_conv, hrob, hminmax, hred, hvhe, ?_⟩
  rw [hvhe, hminmax, hrob]
  norm_num

end Examples

end Papers.arxiv_2608_26051
