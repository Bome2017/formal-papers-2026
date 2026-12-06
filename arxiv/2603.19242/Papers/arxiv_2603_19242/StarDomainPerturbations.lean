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

public import Papers.arxiv_2603_19242.Defs

import Mathlib.Algebra.Group.TypeTags.Basic
import PaperLib.Analysis.Real.CauchyFunctional
import Papers.arxiv_2603_19242.AdditiveProductPerturbations

/-!
# Product Perturbations of Cauchy Differences on Star Domains

Formalization of Section 2.1 (`Corollaries 10–11`, `Cauchy_differences.tex:1048-1114`) on
multiplicative domains with zero `D* ∈ {ℝ, [0, +∞)}` from Eszter Gselmann, Tomasz Małolepszy, and
Janusz Matkowski, *Perturbations of Cauchy differences* (`arXiv:2603.19242v1`), together with the
counterexamples to the unamended statement of Corollary 11 (`README.md` `## Formalization Notes`
Item 4).

## Main declarations

- `Papers.arxiv_2603_19242.starDomain_complex_cauchyDiff_eq_mul_self_iff` (**Corollary 10**,
  `Cauchy_differences.tex:1048-1062`): complex solutions of `f (x * y) - f x - f y = α x * α y`
  on `D* ∈ {ℝ, [0, +∞)}`.
- `Papers.arxiv_2603_19242.starDomain_real_regular_cauchyDiff_eq_mul_self_iff` (**Corollary 11**,
  `Cauchy_differences.tex:1094-1114`): regular real solutions on `D* ∈ {ℝ, [0, +∞)}` with
  unrestricted real exponent `μ : ℝ` (`README.md` Formalization Notes Item 4).
- `Papers.arxiv_2603_19242.counterexample_cor11_unamended`: explicit counterexamples refuting
  both the `0 ≤ μ` restriction under `IsRegularOn` and the omission of `IsRegularOn` in the
  published statement of Corollary 11 (`README.md` Formalization Notes Item 4).

## Source correspondence

- `Cauchy_differences.tex` (`arXiv:2603.19242v1`, Section 2.1):
  - Corollary 10 (`Cauchy_differences.tex:1048-1062`):
    `starDomain_complex_cauchyDiff_eq_mul_self_iff`.
  - Corollary 11 (`Cauchy_differences.tex:1094-1114`):
    `starDomain_real_regular_cauchyDiff_eq_mul_self_iff`,
    `counterexample_cor11_unamended` (`README.md` Formalization Notes Item 4).

## Formalization Notes

See `README.md` (`## Formalization Notes`, Item 4: Corollary 11).
-/

public section

namespace Papers.arxiv_2603_19242

open MeasureTheory Set

section StarDomainCorollaries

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

/-- **Corollary 10 (`Cauchy_differences.tex:1048-1062`)**: Let `D* ∈ {ℝ, [0, +∞)}` and
`f, α : ℝ → ℂ`. Then
`f (x * y) - f x - f y = α x * α y` holds for all `x, y ∈ D*` if and only if there exist a
multiplicative function `m : ℝ → ℂ` on `D*` and a complex constant `α₀ : ℂ` such that
`α x = α₀ * (m x - 1)` and `f x = α₀ ^ 2 * (m x - 1)` for all `x ∈ D*`. -/
theorem starDomain_complex_cauchyDiff_eq_mul_self_iff {DStar : Set ℝ}
    (hDStar : DStar = Set.univ ∨ DStar = Ici 0) (f α : ℝ → ℂ) :
    (∀ x ∈ DStar, ∀ y ∈ DStar, f (x * y) - f x - f y = α x * α y) ↔
      ∃ (m : ℝ → ℂ) (α₀ : ℂ),
        (∀ x ∈ DStar, ∀ y ∈ DStar, m (x * y) = m x * m y) ∧
        (∀ x ∈ DStar, α x = α₀ * (m x - 1)) ∧
        (∀ x ∈ DStar, f x = α₀ ^ 2 * (m x - 1)) := by
  classical
  let D : Set ℝ := DStar \ {0}
  have hD : D = {x : ℝ | x ≠ 0} ∨ D = Ioi 0 := by
    rcases hDStar with rfl | rfl
    · left; ext x; simp [D]
    · right; ext x; simp [D, lt_iff_le_and_ne, ne_comm]
  have h0D : (0 : ℝ) ∈ DStar := by rcases hDStar with rfl | rfl <;> norm_num
  have h1D : (1 : ℝ) ∈ D := one_mem_mulDomain hD
  let _inst : Group {x : ℝ // x ∈ D} := mulDomainGroup hD
  constructor
  · intro h
    have hf0 : f 0 = -α 0 ^ 2 := by
      have h00 := h 0 h0D 0 h0D
      rw [mul_zero] at h00
      linear_combination -h00
    have hf_rel : ∀ x ∈ DStar, f x = -α 0 * α x := by
      intro x hx
      have hx0 := h x hx 0 h0D
      rw [mul_zero] at hx0
      linear_combination -hx0
    obtain ⟨ℓ₁', ℓ₂', m', c₀, α₀, hℓ₁', hℓ₂', hm', hbr⟩ :=
      (cauchyDiff_eq_mul_self_iff
        (fun u : {x : ℝ // x ∈ D} ↦ f u.1) (fun u : {x : ℝ // x ∈ D} ↦ α u.1)).mp
        fun u v ↦ h u.1 u.2.1 v.1 v.2.1
    have hconst_case : ∀ c : ℂ, (∀ x ∈ D, α x = c) → (∀ x ∈ D, f x = -c ^ 2) →
        ∃ (m : ℝ → ℂ) (α₀ : ℂ),
          (∀ x ∈ DStar, ∀ y ∈ DStar, m (x * y) = m x * m y) ∧
          (∀ x ∈ DStar, α x = α₀ * (m x - 1)) ∧
          (∀ x ∈ DStar, f x = α₀ ^ 2 * (m x - 1)) := by
      intro c hαc hfc
      have hcc : α 0 * c = c ^ 2 := by
        have h1 := hf_rel 1 h1D.1
        rw [hfc 1 h1D, hαc 1 h1D] at h1
        linear_combination h1
      by_cases hc0 : c = 0
      · refine ⟨fun x ↦ if x = 0 then 0 else 1, -α 0, fun x _ y _ ↦ ?_, fun x hx ↦ ?_,
          fun x hx ↦ ?_⟩
        · by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0 <;> simp [hx0, hy0, mul_eq_zero]
        · by_cases hx0 : x = 0
          · subst hx0; simp
          · have hxD : x ∈ D := ⟨hx, hx0⟩
            simp [hx0, hαc x hxD, hc0]
        · by_cases hx0 : x = 0
          · subst hx0; simp [hf0]
          · have hxD : x ∈ D := ⟨hx, hx0⟩
            simp [hx0, hfc x hxD, hc0]
      · have hα0c : α 0 = c := mul_right_cancel₀ hc0 (by linear_combination hcc)
        refine ⟨0, -c, fun _ _ _ _ ↦ by simp, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · by_cases hx0 : x = 0
          · subst hx0; simp [hα0c]
          · simp [hαc x ⟨hx, hx0⟩]
        · by_cases hx0 : x = 0
          · subst hx0; simp [hf0, hα0c]
          · simp [hfc x ⟨hx, hx0⟩]
    rcases hbr with ⟨hα, hf, hc0⟩ | ⟨hα, hf⟩
    · have h1_eq : α 0 * c₀ - c₀ ^ 2 = 0 := by
        have h1 := hf_rel 1 h1D.1
        have hf1 := hf ⟨1, h1D⟩
        have hα1 := hα ⟨1, h1D⟩
        have hℓ₁1 : ℓ₁' ⟨1, h1D⟩ = 0 := hℓ₁'.map_one
        have hℓ₂1 : ℓ₂' ⟨1, h1D⟩ = 0 := hℓ₂'.map_one
        change f 1 = _ at hf1
        change α 1 = _ at hα1
        rw [hℓ₁1, hℓ₂1] at hf1
        rw [hℓ₁1] at hα1
        rw [hf1, hα1] at h1
        linear_combination h1
      have hℓ₁0 : ∀ u : {x : ℝ // x ∈ D}, ℓ₁' u = 0 := by
        intro u
        have hlin : ∀ v : {x : ℝ // x ∈ D},
            (1 / 2 : ℂ) * ℓ₁' v ^ 2 + (ℓ₂' v + α 0 * ℓ₁' v) = 0 := by
          intro v
          have hfv := hf_rel v.1 v.2.1
          have hfv' := hf v
          have hαv' := hα v
          change f v.1 = _ at hfv'
          change α v.1 = _ at hαv'
          rw [hfv', hαv'] at hfv
          linear_combination hfv - h1_eq
        have hu1 := hlin u
        have hu2 := hlin (u * u)
        rw [hℓ₁' u u, hℓ₂' u u] at hu2
        have hsq : ℓ₁' u ^ 2 = 0 := by linear_combination hu2 - 2 * hu1
        exact mul_self_eq_zero.mp (by simpa [sq] using hsq)
      refine hconst_case c₀ (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · have := hα ⟨x, hx⟩; rw [hℓ₁0 ⟨x, hx⟩] at this; simpa using this
      · have hfx := hf ⟨x, hx⟩
        have hlin : (1 / 2 : ℂ) * ℓ₁' ⟨x, hx⟩ ^ 2 + (ℓ₂' ⟨x, hx⟩ + α 0 * ℓ₁' ⟨x, hx⟩) = 0 := by
          have hfv := hf_rel x hx.1
          have hαv := hα ⟨x, hx⟩
          change f x = _ at hfx
          change α x = _ at hαv
          rw [hfx, hαv] at hfv
          linear_combination hfv - h1_eq
        rw [hℓ₁0 ⟨x, hx⟩] at hfx hlin
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_add] at hfx hlin
        linear_combination hfx + hlin
    · generalize hc_def : -(α₀ ^ 2 + α 0 * α₀) = c
      have hℓ₂_eq : ∀ u : {x : ℝ // x ∈ D}, ℓ₂' u = c * (m' u - 1) := by
        intro u
        have hfu := hf_rel u.1 u.2.1
        have hfu' := hf u
        have hαu' := hα u
        change f u.1 = _ at hfu'
        change α u.1 = _ at hαu'
        rw [← hc_def]
        linear_combination hfu - hfu' - α 0 * hαu'
      have hℓ₂0 : ∀ u : {x : ℝ // x ∈ D}, ℓ₂' u = 0 := by
        intro u
        have hu1 := hℓ₂_eq u
        have hu2 := hℓ₂_eq (u * u)
        rw [hℓ₂' u u, hm' u u] at hu2
        have hsq : c * (m' u - 1) ^ 2 = 0 := by linear_combination -(hu2 - 2 * hu1)
        have hℓsq : ℓ₂' u ^ 2 = 0 := by
          rw [hu1]
          linear_combination c * hsq
        exact mul_self_eq_zero.mp (by simpa [sq] using hℓsq)
      by_cases htrivial : ∀ u : {x : ℝ // x ∈ D}, α₀ * (m' u - 1) = 0
      · refine hconst_case 0 (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · have := hα ⟨x, hx⟩; rw [htrivial ⟨x, hx⟩] at this; exact this
        · have hfx := hf ⟨x, hx⟩; rw [hℓ₂0 ⟨x, hx⟩] at hfx
          have ht := htrivial ⟨x, hx⟩
          change f x = _ at hfx
          linear_combination hfx + α₀ * ht
      · push Not at htrivial
        obtain ⟨u₀, hu₀⟩ := htrivial
        have hc0 : c = 0 := by
          have h0 := hℓ₂0 u₀
          rw [hℓ₂_eq u₀] at h0
          have hm1 : m' u₀ - 1 ≠ 0 := fun h1 ↦ hu₀ (by rw [h1, mul_zero])
          exact (mul_eq_zero.mp h0).resolve_right hm1
        have hα0_eq : α 0 = -α₀ := by
          have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ hu₀ (by rw [h0, zero_mul])
          rw [← hc_def] at hc0
          exact mul_right_cancel₀ hα₀_ne (by linear_combination -hc0)
        refine ⟨fun x ↦ if hx : x ∈ D then m' ⟨x, hx⟩ else 0, α₀,
          fun x hx y hy ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · by_cases hx0 : x = 0
          · subst hx0
            have h0nD : (0 : ℝ) ∉ D := by simp [D]
            simp [h0nD]
          · by_cases hy0 : y = 0
            · subst hy0
              have h0nD : (0 : ℝ) ∉ D := by simp [D]
              simp [h0nD]
            · have hxD : x ∈ D := ⟨hx, hx0⟩
              have hyD : y ∈ D := ⟨hy, hy0⟩
              have hxyD : x * y ∈ D := ⟨(⟨x, hxD⟩ * ⟨y, hyD⟩ : {x : ℝ // x ∈ D}).2.1,
                mul_ne_zero hx0 hy0⟩
              simp only [hxD, hyD, hxyD, ↓reduceDIte]
              exact hm' ⟨x, hxD⟩ ⟨y, hyD⟩
        · by_cases hx0 : x = 0
          · subst hx0
            have h0nD : (0 : ℝ) ∉ D := by simp [D]
            simp [h0nD, hα0_eq]
          · have hxD : x ∈ D := ⟨hx, hx0⟩
            simp only [hxD, ↓reduceDIte]
            exact hα ⟨x, hxD⟩
        · by_cases hx0 : x = 0
          · subst hx0
            have h0nD : (0 : ℝ) ∉ D := by simp [D]
            simp [h0nD, hf0, hα0_eq]
          · have hxD : x ∈ D := ⟨hx, hx0⟩
            have hfx := hf ⟨x, hxD⟩
            rw [hℓ₂0 ⟨x, hxD⟩, zero_add] at hfx
            simp only [hxD, ↓reduceDIte]
            exact hfx
  · rintro ⟨m, α₀, hm, hα, hf⟩ x hx y hy
    have hxy : x * y ∈ DStar := by
      rcases hDStar with rfl | rfl
      · trivial
      · exact mul_nonneg hx hy
    rw [hf (x * y) hxy, hf x hx, hf y hy, hα x hx, hα y hy, hm x hx y hy]
    ring

/-- **Corollary 11 (`Cauchy_differences.tex:1094-1114`, `README.md` Formalization Notes Item 4)**:
Let `D* ∈ {ℝ, [0, +∞)}` and `f, α : ℝ → ℝ` be regular on `D*`. Then
`f (x * y) - f x - f y = α x * α y` holds for all `x, y ∈ D*` if and only if there exist a real
constant `α₀ : ℝ` and a regular multiplicative function `m : ℝ → ℝ` on `D*` such that
`α x = α₀ * (m x - 1)` and `f x = α₀ ^ 2 * (m x - 1)` for all `x ∈ D*`, where on `D*` either
`m x = 0`, `m x = 1`, `m x = if x = 0 then 0 else |x| ^ μ`, or
`m x = if x = 0 then 0 else Real.sign x * |x| ^ μ` for some real exponent `μ : ℝ` (not restricted
to `0 ≤ μ`; see `counterexample_cor11_unamended` and `README.md` Formalization Notes Item 4). -/
theorem starDomain_real_regular_cauchyDiff_eq_mul_self_iff {DStar : Set ℝ}
    (hDStar : DStar = Set.univ ∨ DStar = Ici 0) {f α : ℝ → ℝ}
    (hf_reg : IsRegularOn f DStar) (hα_reg : IsRegularOn α DStar) :
    (∀ x ∈ DStar, ∀ y ∈ DStar, f (x * y) - f x - f y = α x * α y) ↔
      ∃ (α₀ : ℝ) (m : ℝ → ℝ),
        ((∀ x ∈ DStar, m x = 0) ∨
         (∀ x ∈ DStar, m x = 1) ∨
         (∃ μ : ℝ, ∀ x ∈ DStar, m x = if x = 0 then 0 else |x| ^ μ) ∨
         (∃ μ : ℝ, ∀ x ∈ DStar, m x = if x = 0 then 0 else Real.sign x * |x| ^ μ)) ∧
        (∀ x ∈ DStar, α x = α₀ * (m x - 1)) ∧
        (∀ x ∈ DStar, f x = α₀ ^ 2 * (m x - 1)) := by
  let D : Set ℝ := DStar \ {0}
  have hD : D = {x : ℝ | x ≠ 0} ∨ D = Ioi 0 := by
    rcases hDStar with rfl | rfl
    · left; ext x; simp [D]
    · right; ext x; simp [D, lt_iff_le_and_ne, ne_comm]
  have h0D : (0 : ℝ) ∈ DStar := by rcases hDStar with rfl | rfl <;> norm_num
  have hD_sub : D ⊆ DStar := sdiff_subset
  have hD_open : IsOpen D := isOpen_mulDomain hD
  have h1D : (1 : ℝ) ∈ D := one_mem_mulDomain hD
  have hrestrict_reg : ∀ {g : ℝ → ℝ}, IsRegularOn g DStar → IsRegularOn g D := by
    intro g hg
    rcases hg with hc | ⟨x₀, hx₀, hcat⟩ | ⟨E, hED, hEm, hEpos, hEae⟩ | ⟨V, hVo, hVne, hVD, M, hM⟩
    · exact Or.inl (hc.mono hD_sub)
    · by_cases hx₀0 : x₀ = 0
      · subst hx₀0
        rcases Metric.continuousAt_iff.mp hcat 1 zero_lt_one with ⟨δ, hδ, hball⟩
        have h1_mem : δ / 2 ∈ D := by
          rcases hD with hD_eq | hD_eq <;> rw [hD_eq]
          · exact ne_of_gt (half_pos hδ)
          · exact half_pos hδ
        refine Or.inr (Or.inr (Or.inr ⟨Metric.ball 0 δ ∩ D, Metric.isOpen_ball.inter hD_open,
          ⟨δ / 2, by simp [abs_of_pos hδ, half_lt_self hδ], h1_mem⟩,
          inter_subset_right, |g 0| + 1, fun x hx ↦ ?_⟩))
        have hdist : |g x - g 0| < 1 := by
          simpa [Real.dist_eq] using hball (by simpa [Real.dist_eq] using hx.1)
        linarith [abs_sub_abs_le_abs_sub (g x) (g 0)]
      · exact Or.inr (Or.inl ⟨x₀, ⟨hx₀, hx₀0⟩, hcat⟩)
    · have hE0 : volume (E ∩ {0}) = 0 := measure_mono_null inter_subset_right (measure_singleton 0)
      have hEdiff : E \ {0} ⊆ D := sdiff_subset_sdiff_left hED
      have hEm' : NullMeasurableSet (E \ {0}) volume :=
        hEm.diff (measurableSet_singleton 0).nullMeasurableSet
      have hEpos' : 0 < volume (E \ {0}) := by
        have hvol : volume (E \ {0}) + volume (E ∩ {0}) = volume E :=
          measure_sdiff_add_inter E (measurableSet_singleton (0 : ℝ))
        rw [hE0, add_zero] at hvol
        rwa [hvol]
      exact Or.inr (Or.inr (Or.inl ⟨E \ {0}, hEdiff, hEm', hEpos',
        hEae.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)⟩))
    · obtain ⟨y₀, hy₀⟩ := hVne
      have hVdiff : V \ {0} ⊆ D := sdiff_subset_sdiff_left hVD
      have hVopen' : IsOpen (V \ {0}) := hVo.sdiff isClosed_singleton
      have hVne' : (V \ {0}).Nonempty := by
        by_cases hy₀0 : y₀ = 0
        · subst hy₀0
          obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hVo 0 hy₀
          refine ⟨r / 2, hrsub (by simp [abs_of_pos hr, half_lt_self hr]), ?_⟩
          exact ne_of_gt (half_pos hr)
        · exact ⟨y₀, hy₀, hy₀0⟩
      exact Or.inr (Or.inr (Or.inr ⟨V \ {0}, hVopen', hVne', hVdiff, M, fun x hx ↦ hM x hx.1⟩))
  constructor
  · intro h
    have hf0 : f 0 = -α 0 ^ 2 := by
      have h00 := h 0 h0D 0 h0D; rw [mul_zero] at h00; linear_combination -h00
    have hf_rel : ∀ x ∈ DStar, f x = -α 0 * α x := by
      intro x hx; have hx0 := h x hx 0 h0D; rw [mul_zero] at hx0; linear_combination -hx0
    have hD_eq : ∀ x ∈ D, ∀ y ∈ D, f (x * y) - f x - f y = α x * α y :=
      fun x hx y hy ↦ h x hx.1 y hy.1
    have hzero_on_D : (∀ x ∈ D, α x = 0) → (∀ x ∈ D, f x = 0) →
        ∃ (α₀ : ℝ) (m : ℝ → ℝ),
          ((∀ x ∈ DStar, m x = 0) ∨
           (∀ x ∈ DStar, m x = 1) ∨
           (∃ μ : ℝ, ∀ x ∈ DStar, m x = if x = 0 then 0 else |x| ^ μ) ∨
           (∃ μ : ℝ, ∀ x ∈ DStar, m x = if x = 0 then 0 else Real.sign x * |x| ^ μ)) ∧
          (∀ x ∈ DStar, α x = α₀ * (m x - 1)) ∧
          (∀ x ∈ DStar, f x = α₀ ^ 2 * (m x - 1)) := by
      intro hα0 hf0D
      refine ⟨-α 0, fun x ↦ if x = 0 then 0 else |x| ^ (0 : ℝ),
        Or.inr (Or.inr (Or.inl ⟨0, fun _ _ ↦ rfl⟩)), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · by_cases hx0 : x = 0
        · subst hx0; simp
        · simpa [hx0] using hα0 x ⟨hx, hx0⟩
      · by_cases hx0 : x = 0
        · subst hx0; simp [hf0]
        · simpa [hx0] using hf0D x ⟨hx, hx0⟩
    rcases (mulDomain_real_regular_cauchyDiff_eq_mul_self_iff hD
        (hrestrict_reg hf_reg) (hrestrict_reg hα_reg)).mp hD_eq with
      ⟨α₀, γ, μ, hαD, hfD⟩ | ⟨α₀, γ, μ, hαD, hfD⟩ | ⟨α₀, γ, hαD, hfD⟩ | ⟨α₀, γ, hαD, hfD⟩
    · have hγ0 : γ = 0 := by
        have he1 : Real.exp 1 ∈ D := by
          rcases hD with hD_eq | hD_eq <;> rw [hD_eq]
          · exact (Real.exp_pos 1).ne'
          · exact Real.exp_pos 1
        have he2 : Real.exp 2 ∈ D := by
          rcases hD with hD_eq | hD_eq <;> rw [hD_eq]
          · exact (Real.exp_pos 2).ne'
          · exact Real.exp_pos 2
        have hrel1 := hf_rel (Real.exp 1) he1.1
        have hrel2 := hf_rel (Real.exp 2) he2.1
        rw [hfD (Real.exp 1) he1, hαD (Real.exp 1) he1, abs_of_pos (Real.exp_pos 1),
          Real.log_exp, mul_one] at hrel1
        rw [hfD (Real.exp 2) he2, hαD (Real.exp 2) he2, abs_of_pos (Real.exp_pos 2),
          Real.log_exp] at hrel2
        have hpow2 : Real.exp 2 ^ μ = (Real.exp 1 ^ μ) ^ 2 := by
          rw [Real.rpow_def_of_pos (Real.exp_pos 2), Real.rpow_def_of_pos (Real.exp_pos 1),
            Real.log_exp, Real.log_exp, one_mul, ← Real.exp_nat_mul]
          congr 1
        rw [hpow2] at hrel2
        have h1' : γ = -(α₀ ^ 2 + α 0 * α₀) * (Real.exp 1 ^ μ - 1) := by linear_combination hrel1
        have h2' : 2 * γ = -(α₀ ^ 2 + α 0 * α₀) * ((Real.exp 1 ^ μ) ^ 2 - 1) := by
          linear_combination hrel2
        by_cases hμ0 : μ = 0
        · subst hμ0; simpa using h1'
        · have hne1 : Real.exp 1 ^ μ ≠ 1 := by
            rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul, ne_eq,
              Real.exp_eq_one_iff]
            exact hμ0
          have hsub_ne : Real.exp 1 ^ μ - 1 ≠ 0 := sub_ne_zero.mpr hne1
          have hfac : (Real.exp 1 ^ μ - 1) * γ = 0 := by
            linear_combination -(h2' - (Real.exp 1 ^ μ + 1) * h1')
          exact (mul_eq_zero.mp hfac).resolve_left hsub_ne
      by_cases hα₀0 : α₀ = 0
      · exact hzero_on_D (fun x hx ↦ by have := hαD x hx; rw [hα₀0] at this; simpa using this)
          (fun x hx ↦ by have := hfD x hx; rw [hα₀0, hγ0] at this; simpa using this)
      · by_cases hμ0 : μ = 0
        · exact hzero_on_D (fun x hx ↦ by have := hαD x hx; rw [hμ0] at this; simpa using this)
            (fun x hx ↦ by have := hfD x hx; rw [hμ0, hγ0] at this; simpa using this)
        · have hα0_eq : α 0 = -α₀ := by
            have he1 : Real.exp 1 ∈ D := by
              rcases hD with hD_eq | hD_eq <;> rw [hD_eq]
              · exact (Real.exp_pos 1).ne'
              · exact Real.exp_pos 1
            have hrel1 := hf_rel (Real.exp 1) he1.1
            rw [hfD (Real.exp 1) he1, hαD (Real.exp 1) he1, hγ0, zero_mul, zero_add,
              abs_of_pos (Real.exp_pos 1), Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp,
              one_mul] at hrel1
            have hexp_ne : Real.exp μ - 1 ≠ 0 :=
              sub_ne_zero.mpr fun h ↦ hμ0 ((Real.exp_eq_one_iff μ).mp h)
            have hfac : α₀ * (Real.exp μ - 1) * (α₀ + α 0) = 0 := by linear_combination hrel1
            have hsum0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hα₀0 hexp_ne)
            linear_combination hsum0
          refine ⟨α₀, fun x ↦ if x = 0 then 0 else |x| ^ μ,
            Or.inr (Or.inr (Or.inl ⟨μ, fun _ _ ↦ rfl⟩)), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
          · by_cases hx0 : x = 0
            · subst hx0; simp [hα0_eq]
            · simp [hx0, hαD x ⟨hx, hx0⟩]
          · by_cases hx0 : x = 0
            · subst hx0; simp [hf0, hα0_eq]
            · have := hfD x ⟨hx, hx0⟩; rw [hγ0, zero_mul, zero_add] at this
              simp [hx0, this]
    · have hγ0 : γ = 0 := by
        have he1 : Real.exp 1 ∈ D := by
          rcases hD with hD_eq | hD_eq <;> rw [hD_eq]
          · exact (Real.exp_pos 1).ne'
          · exact Real.exp_pos 1
        have he2 : Real.exp 2 ∈ D := by
          rcases hD with hD_eq | hD_eq <;> rw [hD_eq]
          · exact (Real.exp_pos 2).ne'
          · exact Real.exp_pos 2
        have hrel1 := hf_rel (Real.exp 1) he1.1
        have hrel2 := hf_rel (Real.exp 2) he2.1
        rw [hfD (Real.exp 1) he1, hαD (Real.exp 1) he1, Real.sign_of_pos (Real.exp_pos 1),
          one_mul, abs_of_pos (Real.exp_pos 1), Real.log_exp, mul_one] at hrel1
        rw [hfD (Real.exp 2) he2, hαD (Real.exp 2) he2, Real.sign_of_pos (Real.exp_pos 2),
          one_mul, abs_of_pos (Real.exp_pos 2), Real.log_exp] at hrel2
        have hpow2 : Real.exp 2 ^ μ = (Real.exp 1 ^ μ) ^ 2 := by
          rw [Real.rpow_def_of_pos (Real.exp_pos 2), Real.rpow_def_of_pos (Real.exp_pos 1),
            Real.log_exp, Real.log_exp, one_mul, ← Real.exp_nat_mul]
          congr 1
        rw [hpow2] at hrel2
        have h1' : γ = -(α₀ ^ 2 + α 0 * α₀) * (Real.exp 1 ^ μ - 1) := by linear_combination hrel1
        have h2' : 2 * γ = -(α₀ ^ 2 + α 0 * α₀) * ((Real.exp 1 ^ μ) ^ 2 - 1) := by
          linear_combination hrel2
        by_cases hμ0 : μ = 0
        · subst hμ0; simpa using h1'
        · have hne1 : Real.exp 1 ^ μ ≠ 1 := by
            rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul, ne_eq,
              Real.exp_eq_one_iff]
            exact hμ0
          have hsub_ne : Real.exp 1 ^ μ - 1 ≠ 0 := sub_ne_zero.mpr hne1
          have hfac : (Real.exp 1 ^ μ - 1) * γ = 0 := by
            linear_combination -(h2' - (Real.exp 1 ^ μ + 1) * h1')
          exact (mul_eq_zero.mp hfac).resolve_left hsub_ne
      by_cases hα₀0 : α₀ = 0
      · exact hzero_on_D (fun x hx ↦ by have := hαD x hx; rw [hα₀0] at this; simpa using this)
          (fun x hx ↦ by have := hfD x hx; rw [hα₀0, hγ0] at this; simpa using this)
      · by_cases hpos0 : D = Ioi 0 ∧ μ = 0
        · rcases hpos0 with ⟨hDpos, hμ0⟩
          subst hμ0
          exact hzero_on_D
            (fun x hx ↦ by
              have hx' : x ∈ Ioi 0 := hDpos ▸ hx
              have := hαD x hx
              rw [Real.sign_of_pos hx', Real.rpow_zero] at this
              simpa using this)
            (fun x hx ↦ by
              have hx' : x ∈ Ioi 0 := hDpos ▸ hx
              have := hfD x hx
              rw [hγ0, Real.sign_of_pos hx', Real.rpow_zero] at this
              simpa using this)
        · have hα0_eq : α 0 = -α₀ := by
            have he2 : Real.exp 2 ∈ D := by
              rcases hD with hD_eq | hD_eq <;> rw [hD_eq]
              · exact (Real.exp_pos 2).ne'
              · exact Real.exp_pos 2
            have hrel2 := hf_rel (Real.exp 2) he2.1
            rw [hfD (Real.exp 2) he2, hαD (Real.exp 2) he2, hγ0, zero_mul, zero_add,
              Real.sign_of_pos (Real.exp_pos 2), one_mul, abs_of_pos (Real.exp_pos 2),
              Real.rpow_def_of_pos (Real.exp_pos 2), Real.log_exp] at hrel2
            by_cases hμ0 : μ = 0
            · subst hμ0
              rcases hD with hD_eq | hD_eq
              · have hneg1 : (-1 : ℝ) ∈ D := by rw [hD_eq]; norm_num
                have hneg1D : (-1 : ℝ) ∈ DStar := by
                  rcases hDStar with rfl | rfl
                  · trivial
                  · exfalso
                    have hmem : (-1 : ℝ) ∈ {x : ℝ | x ≠ 0} := by norm_num
                    rw [← hD_eq] at hmem
                    exact absurd hmem.1 (by norm_num)
                have hreln := hf_rel (-1) hneg1D
                rw [hfD (-1) hneg1, hαD (-1) hneg1, hγ0, zero_mul, zero_add,
                  Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0),
                  abs_of_neg (by norm_num : (-1 : ℝ) < 0), Real.rpow_zero] at hreln
                have hfac : α₀ * (α₀ + α 0) = 0 := by linear_combination -hreln / 2
                have hsum0 := (mul_eq_zero.mp hfac).resolve_left hα₀0
                linear_combination hsum0
              · exact absurd ⟨hD_eq, rfl⟩ hpos0
            · have hexp_ne : Real.exp (2 * μ) - 1 ≠ 0 :=
                sub_ne_zero.mpr fun h ↦
                  mul_ne_zero two_ne_zero hμ0 ((Real.exp_eq_one_iff (2 * μ)).mp h)
              have hfac : α₀ * (Real.exp (2 * μ) - 1) * (α₀ + α 0) = 0 := by
                linear_combination hrel2
              have hsum0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hα₀0 hexp_ne)
              linear_combination hsum0
          refine ⟨α₀, fun x ↦ if x = 0 then 0 else Real.sign x * |x| ^ μ,
            Or.inr (Or.inr (Or.inr ⟨μ, fun _ _ ↦ rfl⟩)), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
          · by_cases hx0 : x = 0
            · subst hx0; simp [hα0_eq]
            · simp [hx0, hαD x ⟨hx, hx0⟩]
          · by_cases hx0 : x = 0
            · subst hx0; simp [hf0, hα0_eq]
            · have := hfD x ⟨hx, hx0⟩; rw [hγ0, zero_mul, zero_add] at this
              simp [hx0, this]
    · have hγ0 : γ = 0 := by
        have he1 : Real.exp 1 ∈ D := by
          rcases hD with hD_eq | hD_eq <;> rw [hD_eq]
          · exact (Real.exp_pos 1).ne'
          · exact Real.exp_pos 1
        have he2 : Real.exp 2 ∈ D := by
          rcases hD with hD_eq | hD_eq <;> rw [hD_eq]
          · exact (Real.exp_pos 2).ne'
          · exact Real.exp_pos 2
        have hrel1 := hf_rel (Real.exp 1) he1.1
        have hrel2 := hf_rel (Real.exp 2) he2.1
        rw [hfD (Real.exp 1) he1, hαD (Real.exp 1) he1, abs_of_pos (Real.exp_pos 1),
          Real.log_exp, mul_one] at hrel1
        rw [hfD (Real.exp 2) he2, hαD (Real.exp 2) he2, abs_of_pos (Real.exp_pos 2),
          Real.log_exp] at hrel2
        linear_combination hrel2 - hrel1
      by_cases hα₀0 : α₀ = 0
      · exact hzero_on_D (fun x hx ↦ by have := hαD x hx; rw [hα₀0] at this; simpa using this)
          (fun x hx ↦ by have := hfD x hx; rw [hα₀0, hγ0] at this; simpa using this)
      · have hα0_eq : α 0 = -α₀ := by
          have he1 : Real.exp 1 ∈ D := by
            rcases hD with hD_eq | hD_eq <;> rw [hD_eq]
            · exact (Real.exp_pos 1).ne'
            · exact Real.exp_pos 1
          have hrel1 := hf_rel (Real.exp 1) he1.1
          rw [hfD (Real.exp 1) he1, hαD (Real.exp 1) he1, hγ0, zero_mul, zero_sub] at hrel1
          have hfac : α₀ * (α₀ + α 0) = 0 := by linear_combination -hrel1
          have hsum0 := (mul_eq_zero.mp hfac).resolve_left hα₀0
          linear_combination hsum0
        refine ⟨α₀, 0, Or.inl fun _ _ ↦ rfl, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · by_cases hx0 : x = 0
          · subst hx0; simp [hα0_eq]
          · have := hαD x ⟨hx, hx0⟩; simpa using this
        · by_cases hx0 : x = 0
          · subst hx0; simp [hf0, hα0_eq]
          · have := hfD x ⟨hx, hx0⟩; rw [hγ0, zero_mul, zero_sub] at this; simpa using this
    · have he1 : Real.exp 1 ∈ D := by
        rcases hD with hD_eq | hD_eq <;> rw [hD_eq]
        · exact (Real.exp_pos 1).ne'
        · exact Real.exp_pos 1
      have he2 : Real.exp 2 ∈ D := by
        rcases hD with hD_eq | hD_eq <;> rw [hD_eq]
        · exact (Real.exp_pos 2).ne'
        · exact Real.exp_pos 2
      have hrel1 := hf_rel (Real.exp 1) he1.1
      have hrel2 := hf_rel (Real.exp 2) he2.1
      rw [hfD (Real.exp 1) he1, hαD (Real.exp 1) he1,
        abs_of_pos (Real.exp_pos 1), Real.log_exp] at hrel1
      rw [hfD (Real.exp 2) he2, hαD (Real.exp 2) he2,
        abs_of_pos (Real.exp_pos 2), Real.log_exp] at hrel2
      have hα₀0 : α₀ = 0 := by
        have hsq : α₀ ^ 2 = 0 := by linear_combination hrel2 - 2 * hrel1
        exact mul_self_eq_zero.mp (by simpa [sq] using hsq)
      have hγ0 : γ = 0 := by
        rw [hα₀0] at hrel1; linear_combination hrel1
      exact hzero_on_D (fun x hx ↦ by have := hαD x hx; rw [hα₀0] at this; simpa using this)
        (fun x hx ↦ by have := hfD x hx; rw [hα₀0, hγ0] at this; simpa using this)
  · rintro ⟨α₀, m, hm_form, hα, hf⟩ x hx y hy
    have hxy : x * y ∈ DStar := by
      rcases hDStar with rfl | rfl
      · trivial
      · exact mul_nonneg hx hy
    have hm_mul : m (x * y) = m x * m y := by
      rcases hm_form with hm0 | hm1 | ⟨μ, hμ⟩ | ⟨μ, hμ⟩
      · rw [hm0 (x * y) hxy, hm0 x hx, hm0 y hy, mul_zero]
      · rw [hm1 (x * y) hxy, hm1 x hx, hm1 y hy, mul_one]
      · rw [hμ (x * y) hxy, hμ x hx, hμ y hy]
        by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0 <;>
          simp [hx0, hy0, mul_eq_zero, abs_mul, Real.mul_rpow (abs_nonneg x) (abs_nonneg y)]
      · rw [hμ (x * y) hxy, hμ x hx, hμ y hy]
        by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
        · simp [hx0, hy0]
        · simp [hx0, hy0]
        · simp [hx0, hy0]
        · simp only [mul_eq_zero, hx0, hy0, or_self, ↓reduceIte, real_sign_mul, abs_mul,
            Real.mul_rpow (abs_nonneg x) (abs_nonneg y)]
          ring
    rw [hf (x * y) hxy, hf x hx, hf y hy, hα x hx, hα y hy, hm_mul]
    ring

/-- **Counterexamples to the unamended form of Corollary 11 (`Cauchy_differences.tex:1094-1114`,
`README.md` Formalization Notes Item 4)**: For `D* ∈ {ℝ, [0, +∞)}`,
1. Under `IsRegularOn f₁ D* ∧ IsRegularOn α₁ D*`, the functions
   `f₁ x = α₁ x = if x = 0 then -1 else |x| ^ (-1 : ℝ) - 1` are continuous at `1 ∈ D*` and solve
   `f₁ (x * y) - f₁ x - f₁ y = α₁ x * α₁ y` on `D*`, yet admit no representation with `0 ≤ μ`
   (either over `ℝ` or for their complex lifts over `ℂ`), refuting the published restriction to
   nonnegative exponents `μ ≥ 0`.
2. Without `IsRegularOn` (as literally printed in `Cauchy_differences.tex`), there exist irregular
   solutions `f₂, α₂ : ℝ → ℝ` on `D*` (constructed from a discontinuous additive homomorphism
   `a : ℝ →+ ℝ` with `a 1 = 0` and `a (√2) = 1`) that admit no representation with
   `m x ∈ {0, |x| ^ μ, Real.sign x * |x| ^ μ}` on `D* \ {0}` for any `μ : ℝ`, both over `ℝ` and
   for their complex lifts over `ℂ`. -/
theorem counterexample_cor11_unamended {DStar : Set ℝ}
    (hDStar : DStar = Set.univ ∨ DStar = Ici 0) :
    (let f₁ : ℝ → ℝ := fun x ↦ if x = 0 then -1 else |x| ^ (-1 : ℝ) - 1
     let α₁ : ℝ → ℝ := fun x ↦ if x = 0 then -1 else |x| ^ (-1 : ℝ) - 1
     IsRegularOn f₁ DStar ∧ IsRegularOn α₁ DStar ∧
     (∀ x ∈ DStar, ∀ y ∈ DStar, f₁ (x * y) - f₁ x - f₁ y = α₁ x * α₁ y) ∧
     (¬ ∃ (α₀ : ℝ) (m : ℝ → ℝ),
         ((∀ x ∈ DStar \ {0}, m x = 0) ∨
          (∃ μ : ℝ, 0 ≤ μ ∧ ∀ x ∈ DStar \ {0}, m x = |x| ^ μ) ∨
          (∃ μ : ℝ, 0 ≤ μ ∧ ∀ x ∈ DStar \ {0}, m x = Real.sign x * |x| ^ μ)) ∧
         (∀ x ∈ DStar, α₁ x = α₀ * (m x - 1)) ∧
         (∀ x ∈ DStar, f₁ x = α₀ ^ 2 * (m x - 1))) ∧
     (¬ ∃ (α₀ : ℂ) (m : ℝ → ℂ),
         ((∀ x ∈ DStar \ {0}, m x = 0) ∨
          (∃ μ : ℝ, 0 ≤ μ ∧ ∀ x ∈ DStar \ {0}, m x = ((|x| ^ μ : ℝ) : ℂ)) ∨
          (∃ μ : ℝ, 0 ≤ μ ∧ ∀ x ∈ DStar \ {0},
            m x = ((Real.sign x * |x| ^ μ : ℝ) : ℂ))) ∧
         (∀ x ∈ DStar, (α₁ x : ℂ) = α₀ * (m x - 1)) ∧
         (∀ x ∈ DStar, (f₁ x : ℂ) = α₀ ^ 2 * (m x - 1)))) ∧
    (∃ f₂ α₂ : ℝ → ℝ,
     (∀ x ∈ DStar, ∀ y ∈ DStar, f₂ (x * y) - f₂ x - f₂ y = α₂ x * α₂ y) ∧
     (¬ ∃ (α₀ : ℝ) (m : ℝ → ℝ),
         ((∀ x ∈ DStar \ {0}, m x = 0) ∨
          (∃ μ : ℝ, ∀ x ∈ DStar \ {0}, m x = |x| ^ μ) ∨
          (∃ μ : ℝ, ∀ x ∈ DStar \ {0}, m x = Real.sign x * |x| ^ μ)) ∧
         (∀ x ∈ DStar, α₂ x = α₀ * (m x - 1)) ∧
         (∀ x ∈ DStar, f₂ x = α₀ ^ 2 * (m x - 1))) ∧
     (¬ ∃ (α₀ : ℂ) (m : ℝ → ℂ),
         ((∀ x ∈ DStar \ {0}, m x = 0) ∨
          (∃ μ : ℝ, ∀ x ∈ DStar \ {0}, m x = ((|x| ^ μ : ℝ) : ℂ)) ∨
          (∃ μ : ℝ, ∀ x ∈ DStar \ {0}, m x = ((Real.sign x * |x| ^ μ : ℝ) : ℂ))) ∧
         (∀ x ∈ DStar, (α₂ x : ℂ) = α₀ * (m x - 1)) ∧
         (∀ x ∈ DStar, (f₂ x : ℂ) = α₀ ^ 2 * (m x - 1)))) := by
  have hpos_mem : ∀ x : ℝ, 0 < x → x ∈ DStar := fun x hx ↦ by
    rcases hDStar with rfl | rfl
    · trivial
    · exact le_of_lt hx
  have hpos_memD : ∀ x : ℝ, 0 < x → x ∈ DStar \ {0} := fun x hx ↦
    ⟨hpos_mem x hx, ne_of_gt hx⟩
  constructor
  · dsimp only
    let f₁ : ℝ → ℝ := fun x ↦ if x = 0 then -1 else |x| ^ (-1 : ℝ) - 1
    have hf₁_cont : ContinuousAt f₁ 1 := by
      have hrpow : ContinuousAt (fun x : ℝ ↦ |x| ^ (-1 : ℝ) - 1) 1 :=
        (ContinuousAt.rpow_const continuous_abs.continuousAt (Or.inl (by norm_num))).sub
          continuousAt_const
      refine hrpow.congr ?_
      filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with x hx
      simp [f₁, hx]
    have hf₁_reg : IsRegularOn f₁ DStar :=
      Or.inr (Or.inl ⟨1, hpos_mem 1 zero_lt_one, hf₁_cont⟩)
    have hf₁_eq : ∀ x ∈ DStar, ∀ y ∈ DStar, f₁ (x * y) - f₁ x - f₁ y = f₁ x * f₁ y := by
      intro x _ y _
      by_cases hx : x = 0 <;> by_cases hy : y = 0
      · simp [f₁, hx, hy]
      · simp [f₁, hx, hy]
      · simp [f₁, hx, hy]; ring
      · simp only [f₁, mul_eq_zero, hx, hy, or_self, ↓reduceIte, abs_mul,
          Real.mul_rpow (abs_nonneg x) (abs_nonneg y)]
        ring
    have hneg₁_complex :
        ¬ ∃ (α₀ : ℂ) (m : ℝ → ℂ),
            ((∀ x ∈ DStar \ {0}, m x = 0) ∨
             (∃ μ : ℝ, 0 ≤ μ ∧ ∀ x ∈ DStar \ {0}, m x = ((|x| ^ μ : ℝ) : ℂ)) ∨
             (∃ μ : ℝ, 0 ≤ μ ∧ ∀ x ∈ DStar \ {0},
               m x = ((Real.sign x * |x| ^ μ : ℝ) : ℂ))) ∧
            (∀ x ∈ DStar, (f₁ x : ℂ) = α₀ * (m x - 1)) ∧
            (∀ x ∈ DStar, (f₁ x : ℂ) = α₀ ^ 2 * (m x - 1)) := by
      rintro ⟨α₀, m, hm_form, hα, hf⟩
      have h2_mem : (2 : ℝ) ∈ DStar := hpos_mem 2 (by norm_num)
      have h2_memD : (2 : ℝ) ∈ DStar \ {0} := hpos_memD 2 (by norm_num)
      have hα2 := hα 2 h2_mem
      have hf2 := hf 2 h2_mem
      have hf₁2 : f₁ 2 = -(1 / 2 : ℝ) := by
        simp only [f₁, OfNat.ofNat_ne_zero, ↓reduceIte, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_neg_one]
        norm_num
      rw [hf₁2] at hα2 hf2
      have hα₀1 : α₀ = 1 := by
        have hne : ((-(1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by norm_num
        have hfac : (α₀ - 1) * ((-(1 / 2 : ℝ) : ℝ) : ℂ) = 0 := by
          linear_combination α₀ * hα2 - hf2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)
      have hm2 : m 2 = ((1 / 2 : ℝ) : ℂ) := by
        rw [hα₀1, one_mul] at hα2
        push_cast at hα2 ⊢
        linear_combination -hα2
      rcases hm_form with hm0 | ⟨μ, hμ_nn, hμ⟩ | ⟨μ, hμ_nn, hμ⟩
      · rw [hm0 2 h2_memD] at hm2
        norm_num at hm2
      · have h2μ : m 2 = (((2 : ℝ) ^ μ : ℝ) : ℂ) := by
          simpa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using hμ 2 h2_memD
        rw [h2μ] at hm2
        have hreal : (2 : ℝ) ^ μ = 1 / 2 := Complex.ofReal_injective hm2
        have hge : (1 : ℝ) ≤ (2 : ℝ) ^ μ := by
          simpa [Real.rpow_zero] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hμ_nn
        linarith
      · have h2μ : m 2 = (((2 : ℝ) ^ μ : ℝ) : ℂ) := by
          simpa [Real.sign_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 2)] using hμ 2 h2_memD
        rw [h2μ] at hm2
        have hreal : (2 : ℝ) ^ μ = 1 / 2 := Complex.ofReal_injective hm2
        have hge : (1 : ℝ) ≤ (2 : ℝ) ^ μ := by
          simpa [Real.rpow_zero] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hμ_nn
        linarith
    have hneg₁_real :
        ¬ ∃ (α₀ : ℝ) (m : ℝ → ℝ),
            ((∀ x ∈ DStar \ {0}, m x = 0) ∨
             (∃ μ : ℝ, 0 ≤ μ ∧ ∀ x ∈ DStar \ {0}, m x = |x| ^ μ) ∨
             (∃ μ : ℝ, 0 ≤ μ ∧ ∀ x ∈ DStar \ {0}, m x = Real.sign x * |x| ^ μ)) ∧
            (∀ x ∈ DStar, f₁ x = α₀ * (m x - 1)) ∧
            (∀ x ∈ DStar, f₁ x = α₀ ^ 2 * (m x - 1)) := by
      rintro ⟨α₀, m, hm_form, hα, hf⟩
      refine hneg₁_complex ⟨(α₀ : ℂ), fun x ↦ (m x : ℂ), ?_,
        fun x hx ↦ by dsimp only; exact_mod_cast hα x hx,
        fun x hx ↦ by dsimp only; exact_mod_cast hf x hx⟩
      rcases hm_form with hm0 | ⟨μ, hμ_nn, hμ⟩ | ⟨μ, hμ_nn, hμ⟩
      · exact Or.inl fun x hx ↦ by dsimp only; exact_mod_cast hm0 x hx
      · exact Or.inr (Or.inl ⟨μ, hμ_nn, fun x hx ↦ by dsimp only; exact_mod_cast hμ x hx⟩)
      · exact Or.inr (Or.inr ⟨μ, hμ_nn, fun x hx ↦ by dsimp only; exact_mod_cast hμ x hx⟩)
    exact ⟨hf₁_reg, hf₁_reg, hf₁_eq, hneg₁_real, hneg₁_complex⟩
  · obtain ⟨a, ha1, hasqrt2⟩ := Real.exists_addMonoidHom_one_eq_zero_sqrt_two_eq_one
    let m₂ : ℝ → ℝ := fun x ↦ if x = 0 then 0 else Real.exp (a (Real.log |x|))
    let f₂ : ℝ → ℝ := fun x ↦ m₂ x - 1
    have hm₂_mul : ∀ x y : ℝ, m₂ (x * y) = m₂ x * m₂ y := by
      intro x y
      by_cases hx : x = 0 <;> by_cases hy : y = 0
      · simp [m₂, hx, hy]
      · simp [m₂, hx, hy]
      · simp [m₂, hx, hy]
      · simp only [m₂, mul_eq_zero, hx, hy, or_self, ↓reduceIte, abs_mul,
          Real.log_mul (abs_ne_zero.mpr hx) (abs_ne_zero.mpr hy), map_add, Real.exp_add]
    have hf₂_eq : ∀ x ∈ DStar, ∀ y ∈ DStar, f₂ (x * y) - f₂ x - f₂ y = f₂ x * f₂ y :=
      fun x _ y _ ↦ by dsimp only [f₂]; rw [hm₂_mul]; ring
    have hneg₂_complex :
        ¬ ∃ (α₀ : ℂ) (m : ℝ → ℂ),
            ((∀ x ∈ DStar \ {0}, m x = 0) ∨
             (∃ μ : ℝ, ∀ x ∈ DStar \ {0}, m x = ((|x| ^ μ : ℝ) : ℂ)) ∨
             (∃ μ : ℝ, ∀ x ∈ DStar \ {0}, m x = ((Real.sign x * |x| ^ μ : ℝ) : ℂ))) ∧
            (∀ x ∈ DStar, (f₂ x : ℂ) = α₀ * (m x - 1)) ∧
            (∀ x ∈ DStar, (f₂ x : ℂ) = α₀ ^ 2 * (m x - 1)) := by
      rintro ⟨α₀, m, hm_form, hα, hf⟩
      have he1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have hes_pos : (0 : ℝ) < Real.exp (√2) := Real.exp_pos (√2)
      have he1_memD : Real.exp 1 ∈ DStar \ {0} := hpos_memD _ he1_pos
      have hes_memD : Real.exp (√2) ∈ DStar \ {0} := hpos_memD _ hes_pos
      have hf₂_e1 : f₂ (Real.exp 1) = 0 := by
        simp [f₂, m₂, he1_pos.ne', Real.log_exp, ha1]
      have hf₂_es : f₂ (Real.exp (√2)) = Real.exp 1 - 1 := by
        simp [f₂, m₂, hes_pos.ne', Real.log_exp, hasqrt2]
      have hexp1_ne : Real.exp 1 ≠ 1 := fun h ↦ one_ne_zero ((Real.exp_eq_one_iff 1).mp h)
      have hα_es := hα (Real.exp (√2)) hes_memD.1
      have hf_es := hf (Real.exp (√2)) hes_memD.1
      rw [hf₂_es] at hα_es hf_es
      have hα₀1 : α₀ = 1 := by
        have hne : ((Real.exp 1 - 1 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast sub_ne_zero.mpr hexp1_ne
        have hfac : (α₀ - 1) * ((Real.exp 1 - 1 : ℝ) : ℂ) = 0 := by
          linear_combination α₀ * hα_es - hf_es
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)
      have hm_e1 : m (Real.exp 1) = 1 := by
        have hα_e1 := hα (Real.exp 1) he1_memD.1
        rw [hf₂_e1, hα₀1, one_mul, Complex.ofReal_zero] at hα_e1
        linear_combination -hα_e1
      have hm_es : m (Real.exp (√2)) = (Real.exp 1 : ℂ) := by
        rw [hα₀1, one_mul] at hα_es
        push_cast at hα_es ⊢
        linear_combination -hα_es
      rcases hm_form with hm0 | ⟨μ, hμ⟩ | ⟨μ, hμ⟩
      · rw [hm0 (Real.exp 1) he1_memD] at hm_e1
        exact zero_ne_one hm_e1
      · have h1 := hμ (Real.exp 1) he1_memD
        rw [hm_e1, abs_of_pos he1_pos] at h1
        have hμ0 : μ = 0 := by
          have hr : (Real.exp 1) ^ μ = 1 := (Complex.ofReal_injective h1).symm
          rw [Real.rpow_def_of_pos he1_pos, Real.log_exp, one_mul, Real.exp_eq_one_iff] at hr
          exact hr
        have h2 := hμ (Real.exp (√2)) hes_memD
        rw [hm_es, hμ0, Real.rpow_zero, Complex.ofReal_one] at h2
        exact hexp1_ne (Complex.ofReal_injective h2)
      · have h1 := hμ (Real.exp 1) he1_memD
        rw [hm_e1, Real.sign_of_pos he1_pos, one_mul, abs_of_pos he1_pos] at h1
        have hμ0 : μ = 0 := by
          have hr : (Real.exp 1) ^ μ = 1 := (Complex.ofReal_injective h1).symm
          rw [Real.rpow_def_of_pos he1_pos, Real.log_exp, one_mul, Real.exp_eq_one_iff] at hr
          exact hr
        have h2 := hμ (Real.exp (√2)) hes_memD
        rw [hm_es, hμ0, Real.sign_of_pos hes_pos, one_mul, Real.rpow_zero, Complex.ofReal_one] at h2
        exact hexp1_ne (Complex.ofReal_injective h2)
    have hneg₂_real :
        ¬ ∃ (α₀ : ℝ) (m : ℝ → ℝ),
            ((∀ x ∈ DStar \ {0}, m x = 0) ∨
             (∃ μ : ℝ, ∀ x ∈ DStar \ {0}, m x = |x| ^ μ) ∨
             (∃ μ : ℝ, ∀ x ∈ DStar \ {0}, m x = Real.sign x * |x| ^ μ)) ∧
            (∀ x ∈ DStar, f₂ x = α₀ * (m x - 1)) ∧
            (∀ x ∈ DStar, f₂ x = α₀ ^ 2 * (m x - 1)) := by
      rintro ⟨α₀, m, hm_form, hα, hf⟩
      refine hneg₂_complex ⟨(α₀ : ℂ), fun x ↦ (m x : ℂ), ?_,
        fun x hx ↦ by dsimp only; exact_mod_cast hα x hx,
        fun x hx ↦ by dsimp only; exact_mod_cast hf x hx⟩
      rcases hm_form with hm0 | ⟨μ, hμ⟩ | ⟨μ, hμ⟩
      · exact Or.inl fun x hx ↦ by dsimp only; exact_mod_cast hm0 x hx
      · exact Or.inr (Or.inl ⟨μ, fun x hx ↦ by dsimp only; exact_mod_cast hμ x hx⟩)
      · exact Or.inr (Or.inr ⟨μ, fun x hx ↦ by dsimp only; exact_mod_cast hμ x hx⟩)
    exact ⟨f₂, f₂, hf₂_eq, hneg₂_real, hneg₂_complex⟩

end StarDomainCorollaries

end Papers.arxiv_2603_19242
