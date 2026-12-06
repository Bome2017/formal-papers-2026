module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, Tomasz Małolepszy, Janusz
   Matkowski, "Perturbations of Cauchy differences", arXiv:2603.19242 (v1),
   https://arxiv.org/abs/2603.19242. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Papers.arxiv_2603_19242.Defs

import PaperLib.Analysis.Real.CauchyFunctional

/-!
# Multiplicative and Additive Product Perturbations of Cauchy Differences

Formalization of Section 2.1 (`Theorem 1`, `Corollaries 6–9`, and the one-sided boundedness
remark, `Cauchy_differences.tex:695-1037`) of Eszter Gselmann, Tomasz Małolepszy, and Janusz
Matkowski, *Perturbations of Cauchy differences* (`arXiv:2603.19242v1`), including the
quadratic-additive and quadratic-logarithmic solution branches in `Theorem 1` and
`Corollaries 6–9` (`README.md` Formalization Notes Item 2). Corollaries 10–11 on
`D* ∈ {ℝ, [0, +∞)}` live in `Papers.arxiv_2603_19242.StarDomainPerturbations`.

## Main declarations

- `Papers.arxiv_2603_19242.cauchyDiff_eq_mul_self_iff` (**Theorem 1**,
  `Cauchy_differences.tex:695-709`): classification of solutions `(f, α)` on any group `(G, ·)`
  into `ℂ` for `f (x * y) - f x - f y = α x * α y`, including both the polynomial-additive and
  exponential-additive families.
- `Papers.arxiv_2603_19242.counterexample_thm1_unamended`: explicit counterexample
  (`f x = (1 / 2) * x ^ 2`, `α x = x` on `(ℝ, +)`) showing the necessity of the quadratic-additive
  branch omitted in the published statement of Theorem 1 (`README.md` Formalization Notes Item 2).
- `Papers.arxiv_2603_19242.real_add_complex_cauchyDiff_eq_mul_self_iff` (**Corollary 6**,
  `Cauchy_differences.tex:903-917`): specialization of Theorem 1 to `(ℝ, +)`.
- `Papers.arxiv_2603_19242.real_add_regular_cauchyDiff_eq_mul_self_iff` (**Corollary 7**,
  `Cauchy_differences.tex:921-949`) and `Papers.arxiv_2603_19242.counterexample_cor7_unamended`:
  regular real solutions on `(ℝ, +)`.
- `Papers.arxiv_2603_19242.remark1_one_sided_boundedness` and
  `Papers.arxiv_2603_19242.remark1_bounded_below_not_regular` (**Remark after Corollary 7**,
  `Cauchy_differences.tex:974-987`): one-sided boundedness of real exponential-perturbation
  solutions on `ℝ` and a discontinuous bounded-below witness.
- `Papers.arxiv_2603_19242.mulDomain_complex_cauchyDiff_eq_mul_self_iff` (**Corollary 8**,
  `Cauchy_differences.tex:992-1006`): complex solutions on multiplicative domains
  `D ∈ {ℝˣ, (0, +∞)}`.
- `Papers.arxiv_2603_19242.mulDomain_real_regular_cauchyDiff_eq_mul_self_iff` (**Corollary 9**,
  `Cauchy_differences.tex:1009-1037`) and `Papers.arxiv_2603_19242.counterexample_cor9_unamended`:
  regular real solutions on `D ∈ {ℝˣ, (0, +∞)}`.

## Source correspondence

- `Cauchy_differences.tex` (`arXiv:2603.19242v1`, Section 2.1):
  - Theorem 1 (`Cauchy_differences.tex:695-709`): `cauchyDiff_eq_mul_self_iff`.
  - Corollary 6 (`Cauchy_differences.tex:903-917`): `real_add_complex_cauchyDiff_eq_mul_self_iff`.
  - Corollary 7 (`Cauchy_differences.tex:921-949`): `real_add_regular_cauchyDiff_eq_mul_self_iff`.
  - Remark (One-sided boundedness, `Cauchy_differences.tex:974-987`):
    `remark1_one_sided_boundedness`, `remark1_bounded_below_not_regular`.
  - Corollary 8 (`Cauchy_differences.tex:992-1006`): `mulDomain_complex_cauchyDiff_eq_mul_self_iff`.
  - Corollary 9 (`Cauchy_differences.tex:1009-1037`):
    `mulDomain_real_regular_cauchyDiff_eq_mul_self_iff`.

## Formalization Notes

See `README.md` (`## Formalization Notes`, Item 2: Theorem 1 and Corollaries 6–9; Item 9: one-sided
boundedness remark).
-/

public section

namespace Papers.arxiv_2603_19242

open MeasureTheory Set

section FieldClassification

/-- General field-valued classification for `f (x * y) - f x - f y = α x * α y` on an arbitrary
group `G` over any field `𝔽` with `2 ≠ 0`.

Every solution falls into either:
1. the polynomial-additive branch `α x = a₁ x + c₀`, `f x = 2⁻¹ * a₁ x ^ 2 + a₂ x - c₀ ^ 2` with
   `a₁ x * c₀ = 0` for all `x : G` (unifying the constant-`α` family `a₁ = 0` and the
   quadratic-additive family `c₀ = 0`), or
2. the exponential-additive branch `α x = α₀ * (m x - 1)`, `f x = a₂ x + α₀ ^ 2 * (m x - 1)`. -/
private theorem cauchyDiff_eq_mul_self_classification {G 𝔽 : Type*} [Group G] [Field 𝔽]
    (h2 : (2 : 𝔽) ≠ 0) {f α : G → 𝔽}
    (h : ∀ x y : G, f (x * y) - f x - f y = α x * α y) :
    ∃ (a₁ a₂ m : G → 𝔽) (c₀ α₀ : 𝔽),
      IsMulAdditive a₁ ∧ IsMulAdditive a₂ ∧ IsMulExponential m ∧
      (((∀ x : G, α x = a₁ x + c₀) ∧
        (∀ x : G, f x = (2 : 𝔽)⁻¹ * a₁ x ^ 2 + a₂ x - c₀ ^ 2) ∧
        (∀ x : G, a₁ x * c₀ = 0)) ∨
       ((∀ x : G, α x = α₀ * (m x - 1)) ∧
        (∀ x : G, f x = a₂ x + α₀ ^ 2 * (m x - 1)))) := by
  have hcoc : ∀ x y z : G, α x * α y + α (x * y) * α z = α x * α (y * z) + α y * α z := by
    intro x y z
    have h1 := h x y
    have h2' := h (x * y) z
    have h3 := h x (y * z)
    have h4 := h y z
    rw [mul_assoc] at h2'
    linear_combination -h1 - h2' + h3 + h4
  have h1_const : ∀ x z : G, α 1 * (α x - α z) = 0 := by
    intro x z
    have hc := hcoc x 1 z
    simp only [mul_one, one_mul] at hc
    linear_combination hc
  by_cases hα1 : α 1 ≠ 0
  · have hα_eq : ∀ x : G, α x = α 1 :=
      fun x ↦ sub_eq_zero.mp ((mul_eq_zero.mp (h1_const x 1)).resolve_left hα1)
    let a₂ : G → 𝔽 := fun x ↦ f x + α 1 ^ 2
    have ha₂ : IsMulAdditive a₂ := fun x y ↦ by
      dsimp [a₂]
      have hxy := h x y
      rw [hα_eq x, hα_eq y] at hxy
      linear_combination hxy
    refine ⟨0, a₂, 0, α 1, 0, IsMulAdditive.zero, ha₂, IsMulExponential.zero, Or.inl ⟨?_, ?_, ?_⟩⟩
    · intro x; simp [hα_eq x]
    · intro x; dsimp [a₂]; ring
    · intro x; simp
  · push Not at hα1
    by_cases hα0 : ∀ x : G, α x = 0
    · have ha₂ : IsMulAdditive f := fun x y ↦ by
        have hxy := h x y
        rw [hα0 x, hα0 y, mul_zero] at hxy
        linear_combination hxy
      refine ⟨0, f, 0, 0, 0, IsMulAdditive.zero, ha₂, IsMulExponential.zero, Or.inl ⟨?_, ?_, ?_⟩⟩
      · intro x; simp [hα0 x]
      · intro x; simp
      · intro x; simp
    · push Not at hα0
      obtain ⟨z₀, hz₀⟩ := hα0
      let c : G → 𝔽 := fun y ↦ (α (y * z₀) - α y) / α z₀
      have hα_mul : ∀ x y : G, α (x * y) = α x * c y + α y := by
        intro x y
        have hc := hcoc x y z₀
        have hdiv : α (x * y) = (α x * (α (y * z₀) - α y) + α y * α z₀) / α z₀ := by
          rw [eq_div_iff hz₀]
          linear_combination hc
        rw [hdiv]
        dsimp [c]
        field_simp [hz₀]
      have hc_exp : IsMulExponential c := by
        intro y w
        have hassoc := hα_mul (z₀ * y) w
        rw [mul_assoc, hα_mul z₀ (y * w), hα_mul z₀ y, hα_mul y w] at hassoc
        have hfac : α z₀ * (c (y * w) - c y * c w) = 0 := by
          generalize c (y * w) = u₁, c y = u₂, c w = u₃ at hassoc ⊢
          linear_combination hassoc
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hz₀)
      have hrel : ∀ y z : G, α y * (c z - 1) = α z * (c y - 1) := by
        intro y z
        have hc := hcoc z₀ y z
        rw [hα_mul z₀ y, hα_mul y z] at hc
        have hfac : α z₀ * (α y * (c z - 1) - α z * (c y - 1)) = 0 := by linear_combination -hc
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hz₀)
      by_cases hcz₀ : c z₀ = 1
      · have ha₁ : IsMulAdditive α := by
          intro x y
          have hcy : c y = 1 := by
            have hr := hrel y z₀
            rw [hcz₀, sub_self, mul_zero] at hr
            exact sub_eq_zero.mp ((mul_eq_zero.mp hr.symm).resolve_left hz₀)
          rw [hα_mul x y, hcy, mul_one]
        let a₂ : G → 𝔽 := fun x ↦ f x - (2 : 𝔽)⁻¹ * α x ^ 2
        have ha₂ : IsMulAdditive a₂ := by
          intro x y
          dsimp [a₂]
          rw [ha₁ x y]
          have hxy := h x y
          have h2inv : (2 : 𝔽)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
          linear_combination hxy - h2inv * (α x * α y)
        refine ⟨α, a₂, 0, 0, 0, ha₁, ha₂, IsMulExponential.zero, Or.inl ⟨?_, ?_, ?_⟩⟩
        · intro x; simp
        · intro x; dsimp [a₂]; ring
        · intro x; simp
      · have hcz₀_sub : c z₀ - 1 ≠ 0 := sub_ne_zero.mpr hcz₀
        let α₀ : 𝔽 := α z₀ / (c z₀ - 1)
        have hα_form : ∀ x : G, α x = α₀ * (c x - 1) := by
          intro x
          have hr := hrel x z₀
          dsimp [α₀]
          rw [div_mul_eq_mul_div, eq_div_iff hcz₀_sub]
          exact hr
        let a₂ : G → 𝔽 := fun x ↦ f x - α₀ ^ 2 * (c x - 1)
        have ha₂ : IsMulAdditive a₂ := by
          intro x y
          dsimp [a₂]
          rw [hc_exp x y]
          have hxy := h x y
          rw [hα_form x, hα_form y] at hxy
          linear_combination hxy
        refine ⟨0, a₂, c, 0, α₀, IsMulAdditive.zero, ha₂, hc_exp, Or.inr ⟨hα_form, fun x ↦ ?_⟩⟩
        dsimp [a₂]
        ring

private theorem cauchyDiff_eq_mul_self_iff_field {G 𝔽 : Type*} [Group G] [Field 𝔽]
    (h2 : (2 : 𝔽) ≠ 0) (f α : G → 𝔽) :
    (∀ x y : G, f (x * y) - f x - f y = α x * α y) ↔
      ∃ (a₁ a₂ m : G → 𝔽) (c₀ α₀ : 𝔽),
        IsMulAdditive a₁ ∧ IsMulAdditive a₂ ∧ IsMulExponential m ∧
        (((∀ x : G, α x = a₁ x + c₀) ∧
          (∀ x : G, f x = (2 : 𝔽)⁻¹ * a₁ x ^ 2 + a₂ x - c₀ ^ 2) ∧
          (∀ x : G, a₁ x * c₀ = 0)) ∨
         ((∀ x : G, α x = α₀ * (m x - 1)) ∧
          (∀ x : G, f x = a₂ x + α₀ ^ 2 * (m x - 1)))) := by
  refine ⟨cauchyDiff_eq_mul_self_classification h2, ?_⟩
  rintro ⟨a₁, a₂, m, c₀, α₀, ha₁, ha₂, hm, hbranch⟩ x y
  rcases hbranch with ⟨hα, hf, hc0⟩ | ⟨hα, hf⟩
  · rw [hf (x * y), hf x, hf y, hα x, hα y, ha₁ x y, ha₂ x y]
    have h2inv : (2 : 𝔽)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
    have hx0 := hc0 x
    have hy0 := hc0 y
    linear_combination (a₁ x * a₁ y) * h2inv - hx0 - hy0
  · rw [hf (x * y), hf x, hf y, hα x, hα y, ha₂ x y, hm x y]
    ring

end FieldClassification

/-! ### Section 2.1, Theorem 1 (`Cauchy_differences.tex:695-709`) and Counterexample -/

section Theorem1

/-- **Theorem 1 (`Cauchy_differences.tex:695-709`)**: Let `(G, ·)` be a group and `f, α : G → ℂ`.
Then `f (x * y) - f x - f y = α x * α y` holds for all `x, y : G` if and only if there exist
additive functions `a₁, a₂ : G → ℂ`, an exponential function `m : G → ℂ`, and complex constants
`c₀, α₀ : ℂ` such that either:
1. `α x = a₁ x + c₀` and `f x = (1 / 2) * a₁ x ^ 2 + a₂ x - c₀ ^ 2` with `a₁ x * c₀ = 0` for all
   `x : G` (covering both the constant-`α` family `a₁ = 0` and the quadratic-additive family
   `c₀ = 0`), or
2. `α x = α₀ * (m x - 1)` and `f x = a₂ x + α₀ ^ 2 * (m x - 1)` for all `x : G`. -/
theorem cauchyDiff_eq_mul_self_iff {G : Type*} [Group G] (f α : G → ℂ) :
    (∀ x y : G, f (x * y) - f x - f y = α x * α y) ↔
      ∃ (a₁ a₂ m : G → ℂ) (c₀ α₀ : ℂ),
        IsMulAdditive a₁ ∧ IsMulAdditive a₂ ∧ IsMulExponential m ∧
        (((∀ x : G, α x = a₁ x + c₀) ∧
          (∀ x : G, f x = (1 / 2 : ℂ) * a₁ x ^ 2 + a₂ x - c₀ ^ 2) ∧
          (∀ x : G, a₁ x * c₀ = 0)) ∨
         ((∀ x : G, α x = α₀ * (m x - 1)) ∧
          (∀ x : G, f x = a₂ x + α₀ ^ 2 * (m x - 1)))) := by
  simpa [one_div] using cauchyDiff_eq_mul_self_iff_field (two_ne_zero : (2 : ℂ) ≠ 0) f α

/-- **Counterexample to the unamended form of Theorem 1 (`Cauchy_differences.tex:695-709`,
`README.md` Formalization Notes Item 2)**: On `(ℝ, +)` (written multiplicatively as
`Multiplicative ℝ`), the pair `f x = (1 / 2) * x ^ 2`, `α x = x` solves
`f (x + y) - f x - f y = α x * α y`, yet cannot be written in the form `α x = α₀ * (m x - 1)`,
`f x = γ₀ * a x + α₀ ^ 2 * (m x - 1)` with `a` additive and `m` exponential. -/
theorem counterexample_thm1_unamended :
    let f : Multiplicative ℝ → ℂ := fun x ↦ (1 / 2 : ℂ) * ((Multiplicative.toAdd x : ℝ) : ℂ) ^ 2
    let α : Multiplicative ℝ → ℂ := fun x ↦ ((Multiplicative.toAdd x : ℝ) : ℂ)
    (∀ x y : Multiplicative ℝ, f (x * y) - f x - f y = α x * α y) ∧
    ¬ ∃ (a m : Multiplicative ℝ → ℂ) (α₀ γ₀ : ℂ),
        IsMulAdditive a ∧ IsMulExponential m ∧
        (∀ x : Multiplicative ℝ, α x = α₀ * (m x - 1)) ∧
        (∀ x : Multiplicative ℝ, f x = γ₀ * a x + α₀ ^ 2 * (m x - 1)) := by
  dsimp only
  refine ⟨fun x y ↦ by rw [toAdd_mul]; push_cast; ring, ?_⟩
  rintro ⟨a, m, α₀, γ₀, ha, _, hα, hf⟩
  have h1 : (1 / 2 : ℂ) * (1 : ℂ) ^ 2 - α₀ * (1 : ℂ) = γ₀ * a (Multiplicative.ofAdd 1) := by
    have hf1 := hf (Multiplicative.ofAdd 1)
    have hα1 := hα (Multiplicative.ofAdd 1)
    simp only [toAdd_ofAdd, Complex.ofReal_one] at hf1 hα1
    linear_combination hf1 - α₀ * hα1
  have h2 : (1 / 2 : ℂ) * (2 : ℂ) ^ 2 - α₀ * (2 : ℂ) = γ₀ * a (Multiplicative.ofAdd 2) := by
    have hf2 := hf (Multiplicative.ofAdd 2)
    have hα2 := hα (Multiplicative.ofAdd 2)
    simp only [toAdd_ofAdd, Complex.ofReal_ofNat] at hf2 hα2
    linear_combination hf2 - α₀ * hα2
  have ha2 : a (Multiplicative.ofAdd 2) = 2 * a (Multiplicative.ofAdd 1) := by
    have hmul2 : (Multiplicative.ofAdd (2 : ℝ)) =
        Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 := by
      rw [← ofAdd_add]; norm_num
    rw [hmul2, ha]
    ring
  rw [ha2] at h2
  have h10 : (1 : ℂ) = 0 := by linear_combination h2 - 2 * h1
  exact one_ne_zero h10

end Theorem1

/-! ### Section 2.1, Corollaries 6–7 and Remark 1 (Additive Domain `ℝ`) -/

section AdditiveRealCorollaries

private lemma isRegularOn_congr {D : Set ℝ} (hD_open : IsOpen D) {f g : ℝ → ℝ}
    (hf : IsRegularOn f D) (hfg : ∀ x ∈ D, f x = g x) : IsRegularOn g D := by
  rcases hf with hcont | ⟨x₀, hx₀, hcat⟩ | ⟨E, hED, hEm, hEpos, hEae⟩ | ⟨V, hVo, hVne, hVD, M, hM⟩
  · exact Or.inl (hcont.congr fun x hx ↦ (hfg x hx).symm)
  · exact Or.inr (Or.inl ⟨x₀, hx₀,
      hcat.congr (Filter.eventuallyEq_of_mem (hD_open.mem_nhds hx₀) hfg)⟩)
  · obtain ⟨E₀, hE₀sub, hE₀m, hE₀ae⟩ := hEm.exists_measurable_subset_ae_eq
    have hE₀pos : 0 < volume E₀ := by rwa [measure_congr hE₀ae]
    have hae : f =ᵐ[volume.restrict E₀] g :=
      (ae_restrict_iff' hE₀m).mpr (Filter.Eventually.of_forall fun x hx ↦ hfg x (hED (hE₀sub hx)))
    exact Or.inr (Or.inr (Or.inl ⟨E₀, hE₀sub.trans hED, hE₀m.nullMeasurableSet, hE₀pos,
      (hEae.mono_measure (Measure.restrict_mono hE₀sub le_rfl)).congr hae⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨V, hVo, hVne, hVD, M, fun x hx ↦ by
      rw [← hfg x (hVD hx)]; exact hM x hx⟩))

private lemma isRegularOn_sub_continuousOn {D : Set ℝ} (hD_open : IsOpen D) {f g : ℝ → ℝ}
    (hf : IsRegularOn f D) (hg : ContinuousOn g D) : IsRegularOn (fun x ↦ f x - g x) D := by
  classical
  rcases hf with hcont | ⟨x₀, hx₀, hcat⟩ | ⟨E, hED, hEm, hEpos, hEae⟩ | ⟨V, hVo, hVne, hVD, M, hM⟩
  · exact Or.inl (hcont.sub hg)
  · exact Or.inr (Or.inl ⟨x₀, hx₀, hcat.sub (hg.continuousAt (hD_open.mem_nhds hx₀))⟩)
  · obtain ⟨E₀, hE₀sub, hE₀m, hE₀ae⟩ := hEm.exists_measurable_subset_ae_eq
    have hE₀pos : 0 < volume E₀ := by rwa [measure_congr hE₀ae]
    have hg_pw : Measurable (E₀.piecewise g 0) :=
      ContinuousOn.measurable_piecewise (hg.mono (hE₀sub.trans hED)) continuousOn_const hE₀m
    have hg_ae : AEMeasurable g (volume.restrict E₀) :=
      hg_pw.aemeasurable.congr
        ((ae_restrict_iff' hE₀m).mpr (Filter.Eventually.of_forall fun x hx ↦
          Set.piecewise_eq_of_mem _ _ _ hx))
    exact Or.inr (Or.inr (Or.inl ⟨E₀, hE₀sub.trans hED, hE₀m.nullMeasurableSet, hE₀pos,
      (hEae.mono_measure (Measure.restrict_mono hE₀sub le_rfl)).sub hg_ae⟩))
  · obtain ⟨x₀, hx₀⟩ := hVne
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hVo x₀ hx₀
    have hcb_sub : Metric.closedBall x₀ (r / 2) ⊆ D :=
      (Metric.closedBall_subset_ball (by linarith)).trans (hr_sub.trans hVD)
    obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ (r / 2)).exists_bound_of_continuousOn
      (hg.mono hcb_sub)
    refine Or.inr (Or.inr (Or.inr ⟨Metric.ball x₀ (r / 2), Metric.isOpen_ball,
      Metric.nonempty_ball.mpr (by linarith),
      (Metric.ball_subset_ball (by linarith)).trans (hr_sub.trans hVD), M + B, fun x hx ↦ ?_⟩))
    have hfx : |f x| ≤ M := hM x (hr_sub (Metric.ball_subset_ball (by linarith) hx))
    have hgx : |g x| ≤ B := by
      simpa [Real.norm_eq_abs] using hB x (Metric.ball_subset_closedBall hx)
    exact (abs_sub _ _).trans (add_le_add hfx hgx)

/-- **Corollary 6 (`Cauchy_differences.tex:903-917`)**: Let `f, α : ℝ → ℂ`. Then
`f (x + y) - f x - f y = α x * α y` holds for all `x, y : ℝ` if and only if there exist additive
functions `a₁, a₂ : ℝ → ℂ`, an exponential function `m : ℝ → ℂ`, and constants `c₀, α₀ : ℂ`
satisfying either the quadratic-additive / constant-`α` branch or the exponential-additive
branch. -/
theorem real_add_complex_cauchyDiff_eq_mul_self_iff (f α : ℝ → ℂ) :
    (∀ x y : ℝ, f (x + y) - f x - f y = α x * α y) ↔
      ∃ (a₁ a₂ m : ℝ → ℂ) (c₀ α₀ : ℂ),
        (∀ x y : ℝ, a₁ (x + y) = a₁ x + a₁ y) ∧
        (∀ x y : ℝ, a₂ (x + y) = a₂ x + a₂ y) ∧
        (∀ x y : ℝ, m (x + y) = m x * m y) ∧
        (((∀ x : ℝ, α x = a₁ x + c₀) ∧
          (∀ x : ℝ, f x = (1 / 2 : ℂ) * a₁ x ^ 2 + a₂ x - c₀ ^ 2) ∧
          (∀ x : ℝ, a₁ x * c₀ = 0)) ∨
         ((∀ x : ℝ, α x = α₀ * (m x - 1)) ∧
          (∀ x : ℝ, f x = a₂ x + α₀ ^ 2 * (m x - 1)))) := by
  let f' : Multiplicative ℝ → ℂ := fun x ↦ f (Multiplicative.toAdd x)
  let α' : Multiplicative ℝ → ℂ := fun x ↦ α (Multiplicative.toAdd x)
  have hiff := cauchyDiff_eq_mul_self_iff f' α'
  constructor
  · intro h
    obtain ⟨a₁', a₂', m', c₀, α₀, ha₁, ha₂, hm, hbr⟩ :=
      hiff.mp fun x y ↦ by
        dsimp [f', α']
        exact h (Multiplicative.toAdd x) (Multiplicative.toAdd y)
    refine ⟨fun x ↦ a₁' (Multiplicative.ofAdd x), fun x ↦ a₂' (Multiplicative.ofAdd x),
      fun x ↦ m' (Multiplicative.ofAdd x), c₀, α₀,
      fun x y ↦ ha₁ (Multiplicative.ofAdd x) (Multiplicative.ofAdd y),
      fun x y ↦ ha₂ (Multiplicative.ofAdd x) (Multiplicative.ofAdd y),
      fun x y ↦ hm (Multiplicative.ofAdd x) (Multiplicative.ofAdd y), ?_⟩
    rcases hbr with ⟨hα, hf, hc⟩ | ⟨hα, hf⟩
    · exact Or.inl ⟨fun x ↦ hα (Multiplicative.ofAdd x), fun x ↦ hf (Multiplicative.ofAdd x),
        fun x ↦ hc (Multiplicative.ofAdd x)⟩
    · exact Or.inr ⟨fun x ↦ hα (Multiplicative.ofAdd x), fun x ↦ hf (Multiplicative.ofAdd x)⟩
  · rintro ⟨a₁, a₂, m, c₀, α₀, ha₁, ha₂, hm, hbr⟩ x y
    have hmul := hiff.mpr ⟨fun u ↦ a₁ (Multiplicative.toAdd u), fun u ↦ a₂ (Multiplicative.toAdd u),
      fun u ↦ m (Multiplicative.toAdd u), c₀, α₀,
      fun u v ↦ ha₁ (Multiplicative.toAdd u) (Multiplicative.toAdd v),
      fun u v ↦ ha₂ (Multiplicative.toAdd u) (Multiplicative.toAdd v),
      fun u v ↦ hm (Multiplicative.toAdd u) (Multiplicative.toAdd v), by
        rcases hbr with ⟨hα, hf, hc⟩ | ⟨hα, hf⟩
        · exact Or.inl ⟨fun u ↦ hα (Multiplicative.toAdd u), fun u ↦ hf (Multiplicative.toAdd u),
            fun u ↦ hc (Multiplicative.toAdd u)⟩
        · exact Or.inr ⟨fun u ↦ hα (Multiplicative.toAdd u), fun u ↦ hf (Multiplicative.toAdd u)⟩⟩
    have hxy := hmul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
    dsimp [f', α'] at hxy
    exact hxy

/-- **Corollary 7 (`Cauchy_differences.tex:921-949`)**: Let `f, α : ℝ → ℝ` be regular on `ℝ` (each
satisfies continuity on `ℝ`, continuity at a point, measurability on a set of positive measure, or
boundedness on a nonempty open set). Then `f (x + y) - f x - f y = α x * α y` holds for all
`x, y : ℝ` if and only if there exist real constants `α₀, γ, l : ℝ` such that one of:
1. `α x = α₀ * (Real.exp (l * x) - 1)` and `f x = γ * x + α₀ ^ 2 * (Real.exp (l * x) - 1)`,
2. `α x = -α₀` and `f x = γ * x - α₀ ^ 2`, or
3. `α x = α₀ * x` and `f x = (α₀ ^ 2 / 2) * x ^ 2 + γ * x`
   (`README.md` Formalization Notes Item 2). -/
theorem real_add_regular_cauchyDiff_eq_mul_self_iff {f α : ℝ → ℝ}
    (hf_reg : IsRegularOn f Set.univ) (hα_reg : IsRegularOn α Set.univ) :
    (∀ x y : ℝ, f (x + y) - f x - f y = α x * α y) ↔
      (∃ α₀ γ l : ℝ,
        (∀ x : ℝ, α x = α₀ * (Real.exp (l * x) - 1)) ∧
        (∀ x : ℝ, f x = γ * x + α₀ ^ 2 * (Real.exp (l * x) - 1))) ∨
      (∃ α₀ γ : ℝ,
        (∀ x : ℝ, α x = -α₀) ∧
        (∀ x : ℝ, f x = γ * x - α₀ ^ 2)) ∨
      (∃ α₀ γ : ℝ,
        (∀ x : ℝ, α x = α₀ * x) ∧
        (∀ x : ℝ, f x = (α₀ ^ 2 / 2) * x ^ 2 + γ * x)) := by
  constructor
  · intro h
    let f' : Multiplicative ℝ → ℝ := fun x ↦ f (Multiplicative.toAdd x)
    let α' : Multiplicative ℝ → ℝ := fun x ↦ α (Multiplicative.toAdd x)
    obtain ⟨a₁', a₂', m', c₀, α₀, ha₁', ha₂', hm', hbr⟩ :=
      cauchyDiff_eq_mul_self_classification (two_ne_zero : (2 : ℝ) ≠ 0)
        (f := f') (α := α') fun x y ↦ h (Multiplicative.toAdd x) (Multiplicative.toAdd y)
    let a₁ : ℝ → ℝ := fun x ↦ a₁' (Multiplicative.ofAdd x)
    let a₂ : ℝ → ℝ := fun x ↦ a₂' (Multiplicative.ofAdd x)
    let m : ℝ → ℝ := fun x ↦ m' (Multiplicative.ofAdd x)
    have ha₁ : ∀ x y : ℝ, a₁ (x + y) = a₁ x + a₁ y :=
      fun x y ↦ ha₁' (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
    have ha₂ : ∀ x y : ℝ, a₂ (x + y) = a₂ x + a₂ y :=
      fun x y ↦ ha₂' (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
    have hm : ∀ x y : ℝ, m (x + y) = m x * m y :=
      fun x y ↦ hm' (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
    rcases hbr with ⟨hα, hf, hc0⟩ | ⟨hα, hf⟩
    · have ha₁_reg : IsRegularOn a₁ Set.univ := by
        have heq : a₁ = fun x ↦ α x + (-c₀) := funext fun x ↦ by
          have hx := hα (Multiplicative.ofAdd x)
          change α x = a₁ x + c₀ at hx
          linarith
        rw [heq]; exact hα_reg.add_const (-c₀)
      obtain ⟨c, hc⟩ := (isRegularOn_real_addHom_iff ha₁).mp ha₁_reg
      have ha₂_reg : IsRegularOn a₂ Set.univ := by
        have heq : a₂ = fun x ↦ (f x - (2 : ℝ)⁻¹ * (c * x) ^ 2) + c₀ ^ 2 := funext fun x ↦ by
          have hfx := hf (Multiplicative.ofAdd x)
          change f x = (2 : ℝ)⁻¹ * a₁ x ^ 2 + a₂ x - c₀ ^ 2 at hfx
          rw [hc x] at hfx
          linarith
        rw [heq]
        exact (isRegularOn_sub_continuousOn isOpen_univ hf_reg
          (by fun_prop : Continuous fun x : ℝ ↦ (2 : ℝ)⁻¹ * (c * x) ^ 2).continuousOn).add_const
          (c₀ ^ 2)
      obtain ⟨γ, hγ⟩ := (isRegularOn_real_addHom_iff ha₂).mp ha₂_reg
      have hcc0 : c * c₀ = 0 := by
        have h1 := hc0 (Multiplicative.ofAdd 1)
        change a₁ 1 * c₀ = 0 at h1
        rw [hc 1, mul_one] at h1
        exact h1
      rcases mul_eq_zero.mp hcc0 with hc_zero | hc0_zero
      · refine Or.inr (Or.inl ⟨-c₀, γ, fun x ↦ ?_, fun x ↦ ?_⟩)
        · have hx := hα (Multiplicative.ofAdd x)
          change α x = a₁ x + c₀ at hx
          rw [hc x, hc_zero] at hx; linarith
        · have hfx := hf (Multiplicative.ofAdd x)
          change f x = (2 : ℝ)⁻¹ * a₁ x ^ 2 + a₂ x - c₀ ^ 2 at hfx
          rw [hc x, hγ x, hc_zero] at hfx; linarith
      · refine Or.inr (Or.inr ⟨c, γ, fun x ↦ ?_, fun x ↦ ?_⟩)
        · have hx := hα (Multiplicative.ofAdd x)
          change α x = a₁ x + c₀ at hx
          rw [hc x, hc0_zero] at hx; linarith
        · have hfx := hf (Multiplicative.ofAdd x)
          change f x = (2 : ℝ)⁻¹ * a₁ x ^ 2 + a₂ x - c₀ ^ 2 at hfx
          rw [hc x, hγ x, hc0_zero] at hfx
          linarith [show (2 : ℝ)⁻¹ * (c * x) ^ 2 = c ^ 2 / 2 * x ^ 2 by ring]
    · by_cases hα₀ : α₀ = 0
      · have ha₂_reg : IsRegularOn a₂ Set.univ := by
          have heq : a₂ = f := funext fun x ↦ by
            have hfx := hf (Multiplicative.ofAdd x)
            change f x = a₂ x + α₀ ^ 2 * (m x - 1) at hfx
            rw [hα₀] at hfx; linarith
          rw [heq]; exact hf_reg
        obtain ⟨γ, hγ⟩ := (isRegularOn_real_addHom_iff ha₂).mp ha₂_reg
        refine Or.inl ⟨0, γ, 0, fun x ↦ ?_, fun x ↦ ?_⟩
        · have hx := hα (Multiplicative.ofAdd x)
          change α x = α₀ * (m x - 1) at hx
          rw [hα₀] at hx; simp [hx]
        · have hfx := hf (Multiplicative.ofAdd x)
          change f x = a₂ x + α₀ ^ 2 * (m x - 1) at hfx
          rw [hα₀, hγ x] at hfx; simp [hfx]
      · have hm_reg : IsRegularOn m Set.univ := by
          have heq : m = fun x ↦ α₀⁻¹ * α x + 1 := funext fun x ↦ by
            have hx := hα (Multiplicative.ofAdd x)
            change α x = α₀ * (m x - 1) at hx
            rw [hx, inv_mul_cancel_left₀ hα₀]; ring
          rw [heq]; exact (hα_reg.const_mul α₀⁻¹).add_const 1
        have hm_cont : Continuous m := by
          rcases (isRegularOn_real_exp_iff hm).mp hm_reg with hm0 | ⟨l, hml⟩
          · have : m = 0 := funext hm0; rw [this]; exact continuous_zero
          · have : m = fun x ↦ Real.exp (l * x) := funext hml; rw [this]; fun_prop
        have ha₂_reg : IsRegularOn a₂ Set.univ := by
          have heq' : a₂ = fun x ↦ (f x - α₀ ^ 2 * (m x - 1)) := funext fun x ↦ by
            have hfx := hf (Multiplicative.ofAdd x)
            change f x = a₂ x + α₀ ^ 2 * (m x - 1) at hfx
            linarith
          rw [heq']
          exact isRegularOn_sub_continuousOn isOpen_univ hf_reg
            (by fun_prop : Continuous fun x : ℝ ↦ α₀ ^ 2 * (m x - 1)).continuousOn
        obtain ⟨γ, hγ⟩ := (isRegularOn_real_addHom_iff ha₂).mp ha₂_reg
        rcases (isRegularOn_real_exp_iff hm).mp hm_reg with hm0 | ⟨l, hml⟩
        · refine Or.inr (Or.inl ⟨α₀, γ, fun x ↦ ?_, fun x ↦ ?_⟩)
          · have hx := hα (Multiplicative.ofAdd x)
            change α x = α₀ * (m x - 1) at hx
            rw [hm0 x] at hx; linarith
          · have hfx := hf (Multiplicative.ofAdd x)
            change f x = a₂ x + α₀ ^ 2 * (m x - 1) at hfx
            rw [hm0 x, hγ x] at hfx; linarith
        · refine Or.inl ⟨α₀, γ, l, fun x ↦ ?_, fun x ↦ ?_⟩
          · have hx := hα (Multiplicative.ofAdd x)
            change α x = α₀ * (m x - 1) at hx
            rw [hml x] at hx; exact hx
          · have hfx := hf (Multiplicative.ofAdd x)
            change f x = a₂ x + α₀ ^ 2 * (m x - 1) at hfx
            rw [hml x, hγ x] at hfx; exact hfx
  · rintro (⟨α₀, γ, l, hα, hf⟩ | ⟨α₀, γ, hα, hf⟩ | ⟨α₀, γ, hα, hf⟩) x y
    · rw [hf (x + y), hf x, hf y, hα x, hα y, mul_add l x y, Real.exp_add]; ring
    · rw [hf (x + y), hf x, hf y, hα x, hα y]; ring
    · rw [hf (x + y), hf x, hf y, hα x, hα y]; ring

/-- **Counterexample to the unamended form of Corollary 7 (`Cauchy_differences.tex:921-949`,
`README.md` Formalization Notes Item 2)**: `f x = (1 / 2) * x ^ 2` and `α x = x` are continuous on
`ℝ` and satisfy `f (x + y) - f x - f y = α x * α y`, yet cannot be represented in either of the two
forms stated in Corollary 7. -/
theorem counterexample_cor7_unamended :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let α : ℝ → ℝ := fun x ↦ x
    IsRegularOn f Set.univ ∧ IsRegularOn α Set.univ ∧
    (∀ x y : ℝ, f (x + y) - f x - f y = α x * α y) ∧
    ¬ ((∃ α₀ γ l : ℝ,
          (∀ x : ℝ, α x = α₀ * (Real.exp (l * x) - 1)) ∧
          (∀ x : ℝ, f x = γ * x + α₀ ^ 2 * (Real.exp (l * x) - 1))) ∨
       (∃ α₀ γ : ℝ,
          (∀ x : ℝ, α x = -α₀) ∧
          (∀ x : ℝ, f x = γ * x - α₀ ^ 2))) := by
  dsimp only
  refine ⟨IsRegularOn.of_continuous (by fun_prop) Set.univ,
    IsRegularOn.of_continuous continuous_id Set.univ,
    fun x y ↦ by ring, ?_⟩
  rintro (⟨α₀, γ, l, hα, hf⟩ | ⟨α₀, γ, hα, _⟩)
  · have h1 := hf 1
    have h2 := hf 2
    have ha1 := hα 1
    have ha2 := hα 2
    have hγ1 : (1 / 2 : ℝ) - α₀ = γ := by linear_combination h1 - α₀ * ha1
    have hγ2 : 2 - 2 * α₀ = 2 * γ := by linear_combination h2 - α₀ * ha2
    linarith
  · have ha0 := hα 0
    have ha1 := hα 1
    linarith

/-- **Remark 1 (One-sided boundedness)**: Every real exponential function `m : ℝ → ℝ` satisfies
`0 ≤ m x` for all `x : ℝ`. Consequently, for `α x = α₀ * (m x - 1)` and
`f x = γ * x + α₀ ^ 2 * (m x - 1)`, we have `-α₀ ≤ α x` when `0 ≤ α₀` (boundedness below) and
`α x ≤ -α₀` when `α₀ ≤ 0` (boundedness above), while `-(α₀ ^ 2) ≤ f x - γ * x` holds for all
`α₀ : ℝ`, even when `m` is an irregular (wild) exponential function. -/
theorem remark1_one_sided_boundedness {m : ℝ → ℝ} (hm : ∀ x y : ℝ, m (x + y) = m x * m y)
    (α₀ γ : ℝ) :
    let α : ℝ → ℝ := fun x ↦ α₀ * (m x - 1)
    let f : ℝ → ℝ := fun x ↦ γ * x + α₀ ^ 2 * (m x - 1)
    (∀ x y : ℝ, f (x + y) - f x - f y = α x * α y) ∧
    (0 ≤ α₀ → (∀ x : ℝ, -α₀ ≤ α x) ∧ (∀ x : ℝ, -(α₀ ^ 2) ≤ f x - γ * x)) ∧
    (α₀ ≤ 0 → (∀ x : ℝ, α x ≤ -α₀) ∧ (∀ x : ℝ, -(α₀ ^ 2) ≤ f x - γ * x)) := by
  have hm_nonneg : ∀ x : ℝ, 0 ≤ m x := by
    intro x
    have hx : x = x / 2 + x / 2 := by ring
    rw [hx, hm, ← sq]
    exact sq_nonneg _
  have hf_bound : ∀ x : ℝ, -(α₀ ^ 2) ≤ γ * x + α₀ ^ 2 * (m x - 1) - γ * x := by
    intro x
    nlinarith [hm_nonneg x, sq_nonneg α₀]
  dsimp only
  refine ⟨fun x y ↦ by rw [hm x y]; ring,
    fun hα₀ ↦ ⟨fun x ↦ by nlinarith [hm_nonneg x], hf_bound⟩,
    fun hα₀ ↦ ⟨fun x ↦ by nlinarith [hm_nonneg x], hf_bound⟩⟩

/-- **Remark 1 (Discontinuous bounded-below witness, `Cauchy_differences.tex:974-987`)**: There
exist functions `f, α : ℝ → ℝ` that are bounded below on `ℝ` (`∀ x : ℝ, -1 ≤ f x ∧ -1 ≤ α x`) and
solve `f (x + y) - f x - f y = α x * α y` for all `x, y : ℝ`, yet do not belong to any of the
regular solution families of Corollary 7 (`real_add_regular_cauchyDiff_eq_mul_self_iff`). -/
theorem remark1_bounded_below_not_regular :
    ∃ f α : ℝ → ℝ,
      (∀ x y : ℝ, f (x + y) - f x - f y = α x * α y) ∧
      (∀ x : ℝ, -1 ≤ f x ∧ -1 ≤ α x) ∧
      ¬ ((∃ α₀ γ l : ℝ,
            (∀ x : ℝ, α x = α₀ * (Real.exp (l * x) - 1)) ∧
            (∀ x : ℝ, f x = γ * x + α₀ ^ 2 * (Real.exp (l * x) - 1))) ∨
         (∃ α₀ γ : ℝ,
            (∀ x : ℝ, α x = -α₀) ∧
            (∀ x : ℝ, f x = γ * x - α₀ ^ 2)) ∨
         (∃ α₀ γ : ℝ,
            (∀ x : ℝ, α x = α₀ * x) ∧
            (∀ x : ℝ, f x = (α₀ ^ 2 / 2) * x ^ 2 + γ * x))) := by
  obtain ⟨a, ha1, hasqrt2⟩ := Real.exists_addMonoidHom_one_eq_zero_sqrt_two_eq_one
  let m : ℝ → ℝ := fun x ↦ Real.exp (a x)
  have hm : ∀ x y : ℝ, m (x + y) = m x * m y := fun x y ↦ by
    dsimp [m]
    rw [map_add, Real.exp_add]
  obtain ⟨heq, hlow, _⟩ := remark1_one_sided_boundedness hm 1 0
  have hlow1 := hlow zero_le_one
  refine ⟨fun x ↦ 0 * x + 1 ^ 2 * (m x - 1), fun x ↦ 1 * (m x - 1), heq, fun x ↦ ?_, ?_⟩
  · refine ⟨?_, hlow1.1 x⟩
    have hx := hlow1.2 x
    dsimp only at hx ⊢
    linarith
  · have hα1 : (1 : ℝ) * (m 1 - 1) = 0 := by simp [m, ha1]
    have hαs : (1 : ℝ) * (m (√2) - 1) = Real.exp 1 - 1 := by simp [m, hasqrt2]
    have hexp1_ne : Real.exp 1 - 1 ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ one_ne_zero ((Real.exp_eq_one_iff 1).mp h))
    rintro (⟨α₀, γ, l, hα, _⟩ | ⟨α₀, γ, hα, _⟩ | ⟨α₀, γ, hα, _⟩)
    · have hs := hα (√2)
      dsimp only at hs
      rw [hαs] at hs
      have hα₀ : α₀ ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hs
        exact hexp1_ne hs
      have h1 := hα 1
      dsimp only at h1
      rw [hα1, mul_one] at h1
      have hl : l = 0 := by
        have hsub : Real.exp l - 1 = 0 := (mul_eq_zero.mp h1.symm).resolve_left hα₀
        exact (Real.exp_eq_one_iff l).mp (sub_eq_zero.mp hsub)
      rw [hl, zero_mul, Real.exp_zero, sub_self, mul_zero] at hs
      exact hexp1_ne hs
    · have h1 := hα 1
      have hs := hα (√2)
      dsimp only at h1 hs
      rw [hα1] at h1
      rw [hαs] at hs
      exact hexp1_ne (hs.trans h1.symm)
    · have h1 := hα 1
      have hs := hα (√2)
      dsimp only at h1 hs
      rw [hα1, mul_one] at h1
      rw [hαs, ← h1, zero_mul] at hs
      exact hexp1_ne hs

end AdditiveRealCorollaries

/-! ### Section 2.1, Corollaries 8–9 (Multiplicative Domains `D`) -/

section MultiplicativeDomainCorollaries

@[reducible] private noncomputable def mulDomainGroup {D : Set ℝ}
    (hD : D = {x : ℝ | x ≠ 0} ∨ D = Ioi 0) :
    Group {x : ℝ // x ∈ D} where
  mul a b := ⟨a.1 * b.1, by
    rcases hD with rfl | rfl
    · exact mul_ne_zero a.2 b.2
    · exact mul_pos a.2 b.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one := ⟨1, by rcases hD with rfl | rfl <;> norm_num⟩
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv a := ⟨a.1⁻¹, by
    rcases hD with rfl | rfl
    · exact inv_ne_zero a.2
    · exact inv_pos.mpr a.2⟩
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel₀ (by
    rcases hD with rfl | rfl
    · exact a.2
    · exact ne_of_gt a.2))

private lemma isOpen_mulDomain {D : Set ℝ} (hD : D = {x : ℝ | x ≠ 0} ∨ D = Ioi 0) : IsOpen D := by
  rcases hD with rfl | rfl
  · exact isOpen_ne
  · exact isOpen_Ioi

private lemma one_mem_mulDomain {D : Set ℝ} (hD : D = {x : ℝ | x ≠ 0} ∨ D = Ioi 0) :
    (1 : ℝ) ∈ D := by
  rcases hD with rfl | rfl <;> norm_num

private lemma real_sign_mul (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hx hy), Real.sign_of_neg hx, Real.sign_of_neg hy]
    ring
  · simp
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hx hy), Real.sign_of_neg hx, Real.sign_of_pos hy]
    ring
  · simp
  · simp
  · simp
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hx hy), Real.sign_of_pos hx, Real.sign_of_neg hy]
    ring
  · simp
  · rw [Real.sign_of_pos (mul_pos hx hy), Real.sign_of_pos hx, Real.sign_of_pos hy]
    ring

/-- **Corollary 8 (`Cauchy_differences.tex:992-1006`)**: Let `D ∈ {ℝˣ, (0, +∞)}` and `f, α : ℝ → ℂ`.
Then `f (x * y) - f x - f y = α x * α y` holds for all `x, y ∈ D` if and only if there exist
logarithmic functions `ℓ₁, ℓ₂ : ℝ → ℂ` on `D`, a multiplicative function `m : ℝ → ℂ` on `D`, and
complex constants `c₀, α₀ : ℂ` satisfying either the quadratic-logarithmic / constant-`α`
branch or the multiplicative-logarithmic branch. -/
theorem mulDomain_complex_cauchyDiff_eq_mul_self_iff {D : Set ℝ}
    (hD : D = {x : ℝ | x ≠ 0} ∨ D = Ioi 0) (f α : ℝ → ℂ) :
    (∀ x ∈ D, ∀ y ∈ D, f (x * y) - f x - f y = α x * α y) ↔
      ∃ (ℓ₁ ℓ₂ m : ℝ → ℂ) (c₀ α₀ : ℂ),
        (∀ x ∈ D, ∀ y ∈ D, ℓ₁ (x * y) = ℓ₁ x + ℓ₁ y) ∧
        (∀ x ∈ D, ∀ y ∈ D, ℓ₂ (x * y) = ℓ₂ x + ℓ₂ y) ∧
        (∀ x ∈ D, ∀ y ∈ D, m (x * y) = m x * m y) ∧
        (((∀ x ∈ D, α x = ℓ₁ x + c₀) ∧
          (∀ x ∈ D, f x = (1 / 2 : ℂ) * ℓ₁ x ^ 2 + ℓ₂ x - c₀ ^ 2) ∧
          (∀ x ∈ D, ℓ₁ x * c₀ = 0)) ∨
         ((∀ x ∈ D, α x = α₀ * (m x - 1)) ∧
          (∀ x ∈ D, f x = ℓ₂ x + α₀ ^ 2 * (m x - 1)))) := by
  classical
  let _inst : Group {x : ℝ // x ∈ D} := mulDomainGroup hD
  let f' : {x : ℝ // x ∈ D} → ℂ := fun x ↦ f x.1
  let α' : {x : ℝ // x ∈ D} → ℂ := fun x ↦ α x.1
  have hiff := cauchyDiff_eq_mul_self_iff f' α'
  constructor
  · intro h
    obtain ⟨ℓ₁', ℓ₂', m', c₀, α₀, hℓ₁, hℓ₂, hm, hbr⟩ :=
      hiff.mp fun x y ↦ h x.1 x.2 y.1 y.2
    let ext0 : ({x : ℝ // x ∈ D} → ℂ) → ℝ → ℂ := fun g x ↦ if hx : x ∈ D then g ⟨x, hx⟩ else 0
    refine ⟨ext0 ℓ₁', ext0 ℓ₂', ext0 m', c₀, α₀,
      fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_, ?_⟩
    · have hxy : x * y ∈ D := (⟨x, hx⟩ * ⟨y, hy⟩ : {x : ℝ // x ∈ D}).2
      simp only [ext0, hx, hy, hxy, ↓reduceDIte]
      exact hℓ₁ ⟨x, hx⟩ ⟨y, hy⟩
    · have hxy : x * y ∈ D := (⟨x, hx⟩ * ⟨y, hy⟩ : {x : ℝ // x ∈ D}).2
      simp only [ext0, hx, hy, hxy, ↓reduceDIte]
      exact hℓ₂ ⟨x, hx⟩ ⟨y, hy⟩
    · have hxy : x * y ∈ D := (⟨x, hx⟩ * ⟨y, hy⟩ : {x : ℝ // x ∈ D}).2
      simp only [ext0, hx, hy, hxy, ↓reduceDIte]
      exact hm ⟨x, hx⟩ ⟨y, hy⟩
    · rcases hbr with ⟨hα, hf, hc⟩ | ⟨hα, hf⟩
      · refine Or.inl ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · simp only [ext0, hx, ↓reduceDIte]; exact hα ⟨x, hx⟩
        · simp only [ext0, hx, ↓reduceDIte]; exact hf ⟨x, hx⟩
        · simp only [ext0, hx, ↓reduceDIte]; exact hc ⟨x, hx⟩
      · refine Or.inr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · simp only [ext0, hx, ↓reduceDIte]; exact hα ⟨x, hx⟩
        · simp only [ext0, hx, ↓reduceDIte]; exact hf ⟨x, hx⟩
  · rintro ⟨ℓ₁, ℓ₂, m, c₀, α₀, hℓ₁, hℓ₂, hm, hbr⟩ x hx y hy
    have hmul := hiff.mpr ⟨fun u ↦ ℓ₁ u.1, fun u ↦ ℓ₂ u.1, fun u ↦ m u.1, c₀, α₀,
      fun u v ↦ hℓ₁ u.1 u.2 v.1 v.2,
      fun u v ↦ hℓ₂ u.1 u.2 v.1 v.2,
      fun u v ↦ hm u.1 u.2 v.1 v.2, by
        rcases hbr with ⟨hα, hf, hc⟩ | ⟨hα, hf⟩
        · exact Or.inl ⟨fun u ↦ hα u.1 u.2, fun u ↦ hf u.1 u.2, fun u ↦ hc u.1 u.2⟩
        · exact Or.inr ⟨fun u ↦ hα u.1 u.2, fun u ↦ hf u.1 u.2⟩⟩
    exact hmul ⟨x, hx⟩ ⟨y, hy⟩

/-- **Corollary 9 (`Cauchy_differences.tex:1009-1037`)**: Let `D ∈ {ℝˣ, (0, +∞)}` and
`f, α : ℝ → ℝ` be regular on `D`. Then `f (x * y) - f x - f y = α x * α y` holds for all
`x, y ∈ D` if and only if there exist real constants `α₀, γ, μ : ℝ` such that one of:
1. `α x = α₀ * (|x| ^ μ - 1)` and `f x = γ * Real.log |x| + α₀ ^ 2 * (|x| ^ μ - 1)` on `D`,
2. `α x = α₀ * (Real.sign x * |x| ^ μ - 1)` and
   `f x = γ * Real.log |x| + α₀ ^ 2 * (Real.sign x * |x| ^ μ - 1)` on `D`,
3. `α x = -α₀` and `f x = γ * Real.log |x| - α₀ ^ 2` on `D`, or
4. `α x = α₀ * Real.log |x|` and `f x = (α₀ ^ 2 / 2) * (Real.log |x|) ^ 2 + γ * Real.log |x|`
   on `D` (`README.md` Formalization Notes Item 2). -/
theorem mulDomain_real_regular_cauchyDiff_eq_mul_self_iff {D : Set ℝ}
    (hD : D = {x : ℝ | x ≠ 0} ∨ D = Ioi 0) {f α : ℝ → ℝ}
    (hf_reg : IsRegularOn f D) (hα_reg : IsRegularOn α D) :
    (∀ x ∈ D, ∀ y ∈ D, f (x * y) - f x - f y = α x * α y) ↔
      (∃ α₀ γ μ : ℝ,
        (∀ x ∈ D, α x = α₀ * (|x| ^ μ - 1)) ∧
        (∀ x ∈ D, f x = γ * Real.log |x| + α₀ ^ 2 * (|x| ^ μ - 1))) ∨
      (∃ α₀ γ μ : ℝ,
        (∀ x ∈ D, α x = α₀ * (Real.sign x * |x| ^ μ - 1)) ∧
        (∀ x ∈ D, f x = γ * Real.log |x| + α₀ ^ 2 * (Real.sign x * |x| ^ μ - 1))) ∨
      (∃ α₀ γ : ℝ,
        (∀ x ∈ D, α x = -α₀) ∧
        (∀ x ∈ D, f x = γ * Real.log |x| - α₀ ^ 2)) ∨
      (∃ α₀ γ : ℝ,
        (∀ x ∈ D, α x = α₀ * Real.log |x|) ∧
        (∀ x ∈ D, f x = (α₀ ^ 2 / 2) * (Real.log |x|) ^ 2 + γ * Real.log |x|)) := by
  classical
  have hD_open : IsOpen D := isOpen_mulDomain hD
  have h1D : (1 : ℝ) ∈ D := one_mem_mulDomain hD
  let _inst : Group {x : ℝ // x ∈ D} := mulDomainGroup hD
  have hlog_mul : ∀ x ∈ D, ∀ y ∈ D, Real.log |x * y| = Real.log |x| + Real.log |y| := by
    intro x hx y hy
    have hx0 : |x| ≠ 0 := abs_ne_zero.mpr (by
      rcases hD with rfl | rfl
      · exact hx
      · exact ne_of_gt hx)
    have hy0 : |y| ≠ 0 := abs_ne_zero.mpr (by
      rcases hD with rfl | rfl
      · exact hy
      · exact ne_of_gt hy)
    rw [abs_mul, Real.log_mul hx0 hy0]
  have hlog_cont : ContinuousOn (fun x : ℝ ↦ Real.log |x|) D := by
    refine Real.continuousOn_log.comp continuous_abs.continuousOn fun x hx ↦ ?_
    rcases hD with rfl | rfl
    · exact abs_ne_zero.mpr hx
    · exact abs_ne_zero.mpr (ne_of_gt hx)
  constructor
  · intro h
    obtain ⟨ℓ₁', ℓ₂', m', c₀, α₀, hℓ₁', hℓ₂', hm', hbr⟩ :=
      cauchyDiff_eq_mul_self_classification (two_ne_zero : (2 : ℝ) ≠ 0)
        (f := fun u : {x : ℝ // x ∈ D} ↦ f u.1) (α := fun u : {x : ℝ // x ∈ D} ↦ α u.1)
        fun u v ↦ h u.1 u.2 v.1 v.2
    let ext0 : ({x : ℝ // x ∈ D} → ℝ) → ℝ → ℝ := fun g x ↦ if hx : x ∈ D then g ⟨x, hx⟩ else 0
    let ℓ₁ : ℝ → ℝ := ext0 ℓ₁'
    let ℓ₂ : ℝ → ℝ := ext0 ℓ₂'
    let m : ℝ → ℝ := ext0 m'
    have hℓ₁ : ∀ x ∈ D, ∀ y ∈ D, ℓ₁ (x * y) = ℓ₁ x + ℓ₁ y := fun x hx y hy ↦ by
      have hxy : x * y ∈ D := (⟨x, hx⟩ * ⟨y, hy⟩ : {x : ℝ // x ∈ D}).2
      simp only [ℓ₁, ext0, hx, hy, hxy, ↓reduceDIte]
      exact hℓ₁' ⟨x, hx⟩ ⟨y, hy⟩
    have hℓ₂ : ∀ x ∈ D, ∀ y ∈ D, ℓ₂ (x * y) = ℓ₂ x + ℓ₂ y := fun x hx y hy ↦ by
      have hxy : x * y ∈ D := (⟨x, hx⟩ * ⟨y, hy⟩ : {x : ℝ // x ∈ D}).2
      simp only [ℓ₂, ext0, hx, hy, hxy, ↓reduceDIte]
      exact hℓ₂' ⟨x, hx⟩ ⟨y, hy⟩
    have hm : ∀ x ∈ D, ∀ y ∈ D, m (x * y) = m x * m y := fun x hx y hy ↦ by
      have hxy : x * y ∈ D := (⟨x, hx⟩ * ⟨y, hy⟩ : {x : ℝ // x ∈ D}).2
      simp only [m, ext0, hx, hy, hxy, ↓reduceDIte]
      exact hm' ⟨x, hx⟩ ⟨y, hy⟩
    have hℓ₁_val : ∀ x (hx : x ∈ D), ℓ₁ x = ℓ₁' ⟨x, hx⟩ := fun x hx ↦ by
      simp only [ℓ₁, ext0, hx, ↓reduceDIte]
    have hℓ₂_val : ∀ x (hx : x ∈ D), ℓ₂ x = ℓ₂' ⟨x, hx⟩ := fun x hx ↦ by
      simp only [ℓ₂, ext0, hx, ↓reduceDIte]
    have hm_val : ∀ x (hx : x ∈ D), m x = m' ⟨x, hx⟩ := fun x hx ↦ by
      simp only [m, ext0, hx, ↓reduceDIte]
    rcases hbr with ⟨hα, hf, hc0⟩ | ⟨hα, hf⟩
    · have hℓ₁_reg : IsRegularOn ℓ₁ D := by
        have hcongr : ∀ x ∈ D, (fun y ↦ α y + (-c₀)) x = ℓ₁ x := fun x hx ↦ by
          have := hα ⟨x, hx⟩; dsimp only at this; rw [hℓ₁_val x hx]; linarith
        exact isRegularOn_congr hD_open (hα_reg.add_const (-c₀)) hcongr
      obtain ⟨c, hc⟩ := (isRegularOn_mulDomain_log_iff hD hℓ₁).mp hℓ₁_reg
      have hℓ₂_reg : IsRegularOn ℓ₂ D := by
        have hcongr : ∀ x ∈ D, (fun y ↦ (f y - (2 : ℝ)⁻¹ * (c * Real.log |y|) ^ 2) + c₀ ^ 2) x =
            ℓ₂ x := fun x hx ↦ by
          have hfx := hf ⟨x, hx⟩
          have hcx := hc x hx
          dsimp only at hfx ⊢
          rw [hℓ₁_val x hx] at hcx
          rw [← hℓ₂_val x hx, hcx] at hfx
          linarith
        have hg_cont : ContinuousOn (fun y : ℝ ↦ (2 : ℝ)⁻¹ * (c * Real.log |y|) ^ 2) D :=
          continuousOn_const.mul ((continuousOn_const.mul hlog_cont).pow 2)
        exact isRegularOn_congr hD_open
          ((isRegularOn_sub_continuousOn hD_open hf_reg hg_cont).add_const (c₀ ^ 2)) hcongr
      obtain ⟨γ, hγ⟩ := (isRegularOn_mulDomain_log_iff hD hℓ₂).mp hℓ₂_reg
      have hcc0 : c * c₀ = 0 := by
        have he1 : Real.exp 1 ∈ D := by
          rcases hD with rfl | rfl
          · exact (Real.exp_pos 1).ne'
          · exact Real.exp_pos 1
        have h1 := hc0 ⟨Real.exp 1, he1⟩
        have hce := hc (Real.exp 1) he1
        rw [hℓ₁_val (Real.exp 1) he1, abs_of_pos (Real.exp_pos 1), Real.log_exp, mul_one] at hce
        rw [hce] at h1
        exact h1
      rcases mul_eq_zero.mp hcc0 with hc_zero | hc0_zero
      · refine Or.inr (Or.inr (Or.inl ⟨-c₀, γ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩))
        · have := hα ⟨x, hx⟩; dsimp only at this; have hcx := hc x hx
          rw [hℓ₁_val x hx, hc_zero, zero_mul] at hcx
          linarith
        · have := hf ⟨x, hx⟩; dsimp only at this; have hcx := hc x hx; have hγx := hγ x hx
          rw [hℓ₁_val x hx, hc_zero, zero_mul] at hcx
          rw [← hℓ₂_val x hx, hcx, hγx] at this
          linear_combination this
      · refine Or.inr (Or.inr (Or.inr ⟨c, γ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩))
        · have := hα ⟨x, hx⟩; dsimp only at this; have hcx := hc x hx
          rw [hℓ₁_val x hx] at hcx; linarith
        · have := hf ⟨x, hx⟩; dsimp only at this; have hcx := hc x hx; have hγx := hγ x hx
          rw [hℓ₁_val x hx] at hcx
          rw [← hℓ₂_val x hx, hcx, hγx, hc0_zero] at this
          linear_combination this
    · by_cases hα₀ : α₀ = 0
      · have hℓ₂_reg : IsRegularOn ℓ₂ D := by
          have hcongr : ∀ x ∈ D, f x = ℓ₂ x := fun x hx ↦ by
            have := hf ⟨x, hx⟩; dsimp only at this; rw [← hℓ₂_val x hx, hα₀] at this; linarith
          exact isRegularOn_congr hD_open hf_reg hcongr
        obtain ⟨γ, hγ⟩ := (isRegularOn_mulDomain_log_iff hD hℓ₂).mp hℓ₂_reg
        refine Or.inl ⟨0, γ, 0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · have := hα ⟨x, hx⟩; dsimp only at this; rw [hα₀] at this; simp [this]
        · have := hf ⟨x, hx⟩; dsimp only at this; have hγx := hγ x hx; rw [← hℓ₂_val x hx] at this
          rw [hα₀, hγx] at this; simp [this]
      · have hm_reg : IsRegularOn m D := by
          have hcongr : ∀ x ∈ D, (fun y ↦ α₀⁻¹ * α y + 1) x = m x := fun x hx ↦ by
            have := hα ⟨x, hx⟩; dsimp only at this ⊢
            rw [← hm_val x hx] at this
            rw [this, inv_mul_cancel_left₀ hα₀]
            ring
          exact isRegularOn_congr hD_open ((hα_reg.const_mul α₀⁻¹).add_const 1) hcongr
        have hm_cont : ContinuousOn m D := by
          rcases (isRegularOn_mulDomain_exp_iff hD hm).mp hm_reg with hm0 | ⟨μ, hμ⟩ | ⟨μ, hμ⟩
          · exact continuousOn_const.congr fun x hx ↦ hm0 x hx
          · have hc : ContinuousOn (fun x : ℝ ↦ |x| ^ μ) D := by
              refine ContinuousOn.rpow_const continuous_abs.continuousOn fun x hx ↦ Or.inl ?_
              rcases hD with rfl | rfl
              · exact abs_ne_zero.mpr hx
              · exact abs_ne_zero.mpr (ne_of_gt hx)
            exact hc.congr fun x hx ↦ hμ x hx
          · have hc : ContinuousOn (fun x : ℝ ↦ Real.sign x * |x| ^ μ) D := by
              rcases hD with rfl | rfl
              · rw [isOpen_ne.continuousOn_iff]
                intro x hx
                have hrpow_at : ContinuousAt (fun y : ℝ ↦ |y| ^ μ) x :=
                  ContinuousAt.rpow_const continuous_abs.continuousAt (Or.inl (abs_ne_zero.mpr hx))
                rcases lt_or_gt_of_ne hx with hlt | hgt
                · refine ((continuousAt_const (y := (-1 : ℝ))).mul hrpow_at).congr ?_
                  filter_upwards [eventually_lt_nhds hlt] with y hy
                  rw [Pi.mul_apply, Real.sign_of_neg hy]
                · refine ((continuousAt_const (y := (1 : ℝ))).mul hrpow_at).congr ?_
                  filter_upwards [eventually_gt_nhds hgt] with y hy
                  rw [Pi.mul_apply, Real.sign_of_pos hy]
              · have hc_pos : ContinuousOn (fun x : ℝ ↦ (1 : ℝ) * |x| ^ μ) (Ioi 0) :=
                  continuousOn_const.mul
                    (ContinuousOn.rpow_const continuous_abs.continuousOn fun x hx ↦
                      Or.inl (abs_ne_zero.mpr (ne_of_gt hx)))
                exact hc_pos.congr fun x hx ↦ by rw [Real.sign_of_pos hx]
            exact hc.congr fun x hx ↦ hμ x hx
        have hℓ₂_reg : IsRegularOn ℓ₂ D := by
          have hcongr : ∀ x ∈ D, (fun y ↦ f y - α₀ ^ 2 * (m y - 1)) x = ℓ₂ x := fun x hx ↦ by
            have := hf ⟨x, hx⟩; dsimp only at this ⊢
            rw [← hℓ₂_val x hx, ← hm_val x hx] at this
            linarith
          have hg_cont : ContinuousOn (fun y : ℝ ↦ α₀ ^ 2 * (m y - 1)) D :=
            continuousOn_const.mul (hm_cont.sub continuousOn_const)
          exact isRegularOn_congr hD_open
            (isRegularOn_sub_continuousOn hD_open hf_reg hg_cont) hcongr
        obtain ⟨γ, hγ⟩ := (isRegularOn_mulDomain_log_iff hD hℓ₂).mp hℓ₂_reg
        rcases (isRegularOn_mulDomain_exp_iff hD hm).mp hm_reg with hm0 | ⟨μ, hμ⟩ | ⟨μ, hμ⟩
        · refine Or.inr (Or.inr (Or.inl ⟨α₀, γ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩))
          · have := hα ⟨x, hx⟩; dsimp only at this; have hmx := hm0 x hx
            rw [← hm_val x hx, hmx] at this; linarith
          · have := hf ⟨x, hx⟩; dsimp only at this; have hmx := hm0 x hx; have hγx := hγ x hx
            rw [← hm_val x hx, ← hℓ₂_val x hx, hmx, hγx] at this; linarith
        · refine Or.inl ⟨α₀, γ, μ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
          · have := hα ⟨x, hx⟩; dsimp only at this; have hmx := hμ x hx
            rw [← hm_val x hx, hmx] at this; linarith
          · have := hf ⟨x, hx⟩; dsimp only at this; have hmx := hμ x hx; have hγx := hγ x hx
            rw [← hm_val x hx, ← hℓ₂_val x hx, hmx, hγx] at this; linarith
        · refine Or.inr (Or.inl ⟨α₀, γ, μ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩)
          · have := hα ⟨x, hx⟩; dsimp only at this; have hmx := hμ x hx
            rw [← hm_val x hx, hmx] at this; linarith
          · have := hf ⟨x, hx⟩; dsimp only at this; have hmx := hμ x hx; have hγx := hγ x hx
            rw [← hm_val x hx, ← hℓ₂_val x hx, hmx, hγx] at this; linarith
  · rintro (⟨α₀, γ, μ, hα, hf⟩ | ⟨α₀, γ, μ, hα, hf⟩ | ⟨α₀, γ, hα, hf⟩ | ⟨α₀, γ, hα, hf⟩)
      x hx y hy
    · have hxy : x * y ∈ D := (⟨x, hx⟩ * ⟨y, hy⟩ : {x : ℝ // x ∈ D}).2
      rw [hf (x * y) hxy, hf x hx, hf y hy, hα x hx, hα y hy, hlog_mul x hx y hy,
        abs_mul, Real.mul_rpow (abs_nonneg x) (abs_nonneg y)]
      ring
    · have hxy : x * y ∈ D := (⟨x, hx⟩ * ⟨y, hy⟩ : {x : ℝ // x ∈ D}).2
      rw [hf (x * y) hxy, hf x hx, hf y hy, hα x hx, hα y hy, hlog_mul x hx y hy,
        real_sign_mul, abs_mul, Real.mul_rpow (abs_nonneg x) (abs_nonneg y)]
      ring
    · have hxy : x * y ∈ D := (⟨x, hx⟩ * ⟨y, hy⟩ : {x : ℝ // x ∈ D}).2
      rw [hf (x * y) hxy, hf x hx, hf y hy, hα x hx, hα y hy, hlog_mul x hx y hy]
      ring
    · have hxy : x * y ∈ D := (⟨x, hx⟩ * ⟨y, hy⟩ : {x : ℝ // x ∈ D}).2
      rw [hf (x * y) hxy, hf x hx, hf y hy, hα x hx, hα y hy, hlog_mul x hx y hy]
      ring

/-- **Counterexample to the unamended form of Corollary 9 (`Cauchy_differences.tex:1009-1037`,
`README.md` Formalization Notes Item 2)**: For `D ∈ {ℝˣ, (0, +∞)}`,
`f x = (1 / 2) * (Real.log |x|) ^ 2` and `α x = Real.log |x|` are continuous on `D` and solve
`f (x * y) - f x - f y = α x * α y`, yet cannot be represented in the form `α x = α₀ * (m x - 1)`,
`f x = γ * Real.log |x| + α₀ ^ 2 * (m x - 1)` with `m ∈ {0, |x| ^ μ, Real.sign x * |x| ^ μ}`. -/
theorem counterexample_cor9_unamended {D : Set ℝ} (hD : D = {x : ℝ | x ≠ 0} ∨ D = Ioi 0) :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (Real.log |x|) ^ 2
    let α : ℝ → ℝ := fun x ↦ Real.log |x|
    IsRegularOn f D ∧ IsRegularOn α D ∧
    (∀ x ∈ D, ∀ y ∈ D, f (x * y) - f x - f y = α x * α y) ∧
    ¬ ∃ (α₀ γ : ℝ) (m : ℝ → ℝ),
        ((∀ x ∈ D, m x = 0) ∨ (∃ μ : ℝ, ∀ x ∈ D, m x = |x| ^ μ) ∨
          (∃ μ : ℝ, ∀ x ∈ D, m x = Real.sign x * |x| ^ μ)) ∧
        (∀ x ∈ D, α x = α₀ * (m x - 1)) ∧
        (∀ x ∈ D, f x = γ * Real.log |x| + α₀ ^ 2 * (m x - 1)) := by
  have hlog_cont : ContinuousOn (fun x : ℝ ↦ Real.log |x|) D := by
    refine Real.continuousOn_log.comp continuous_abs.continuousOn fun x hx ↦ ?_
    rcases hD with rfl | rfl
    · exact abs_ne_zero.mpr hx
    · exact abs_ne_zero.mpr (ne_of_gt hx)
  dsimp only
  refine ⟨IsRegularOn.of_continuousOn (continuousOn_const.mul (hlog_cont.pow 2)),
    IsRegularOn.of_continuousOn hlog_cont, fun x hx y hy ↦ ?_, ?_⟩
  · have hx0 : |x| ≠ 0 := abs_ne_zero.mpr (by
      rcases hD with rfl | rfl
      · exact hx
      · exact ne_of_gt hx)
    have hy0 : |y| ≠ 0 := abs_ne_zero.mpr (by
      rcases hD with rfl | rfl
      · exact hy
      · exact ne_of_gt hy)
    rw [abs_mul, Real.log_mul hx0 hy0]; ring
  · rintro ⟨α₀, γ, m, _, hα, hf⟩
    have he1 : Real.exp 1 ∈ D := by
      rcases hD with rfl | rfl
      · exact (Real.exp_pos 1).ne'
      · exact Real.exp_pos 1
    have he2 : Real.exp 2 ∈ D := by
      rcases hD with rfl | rfl
      · exact (Real.exp_pos 2).ne'
      · exact Real.exp_pos 2
    have h1 := hf (Real.exp 1) he1
    have h2 := hf (Real.exp 2) he2
    have ha1 := hα (Real.exp 1) he1
    have ha2 := hα (Real.exp 2) he2
    rw [abs_of_pos (Real.exp_pos 1), Real.log_exp] at h1 ha1
    rw [abs_of_pos (Real.exp_pos 2), Real.log_exp] at h2 ha2
    have hγ1 : (1 / 2 : ℝ) - α₀ = γ := by linear_combination h1 - α₀ * ha1
    have hγ2 : 2 - 2 * α₀ = 2 * γ := by linear_combination h2 - α₀ * ha2
    linarith

end MultiplicativeDomainCorollaries

end Papers.arxiv_2603_19242
