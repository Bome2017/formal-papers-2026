module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Geng, Wenyi Zhang, "Sensing with Random
   Signals: The Role of Time Sharing", arXiv:2605.31353 (v1), https://arxiv.org/abs/2605.31353v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Monotone Likelihood-Ratio Expectation Ordering (§IV-A, App. E)

Weak and strict monotone likelihood-ratio (MLR) expectation ordering on any measurable subset
`s : Set ℝ`, proved via the symmetric product-covariance identity:
$$
2 \bigl(\mathbb E_{q_1}[\phi(X)] - \mathbb E_{q_2}[\phi(X)]\bigr)
= \iint_{s \times s} (\phi(x) - \phi(y))(r(x) - r(y))\,q_2(x) q_2(y)\,dx\,dy,
$$
where $q_1 = r q_2$ almost everywhere on `s`. Expanding the right-hand side into four product
terms shows integrability on `s ×ˢ s` directly from `IntegrableOn` of `q₁`, `q₂`, `φ * q₁`, and
`φ * q₂` on `s`, avoiding separate integrability assumptions on `r` or `φ * r`.

## Main declarations

- `Papers.arxiv_2605_31353.mlr_cov_integrableOn`,
  `Papers.arxiv_2605_31353.mlr_cov_identity`: 4-term product-space integrability and symmetric
  covariance identity.
- `Papers.arxiv_2605_31353.mlr_integral_le`, `Papers.arxiv_2605_31353.mlr_integral_lt`,
  `Papers.arxiv_2605_31353.mlr_integral_le_of_antitone`,
  `Papers.arxiv_2605_31353.mlr_integral_lt_of_strictAnti`: weak and strict MLR expectation
  ordering (and reversed antitone forms) for `q₁ =ᵐ[volume.restrict s] (r * q₂)`.
- `Papers.arxiv_2605_31353.mlr_integral_le_of_ratio`,
  `Papers.arxiv_2605_31353.mlr_integral_lt_of_ratio`,
  `Papers.arxiv_2605_31353.mlr_integral_le_of_anti_ratio`,
  `Papers.arxiv_2605_31353.mlr_integral_lt_of_anti_ratio`: likelihood-ratio (`q₁ / q₂`) forms.
- `Papers.arxiv_2605_31353.tilted_integral_eq_div`,
  `Papers.arxiv_2605_31353.mlr_tilted_integral_le`,
  `Papers.arxiv_2605_31353.mlr_tilted_integral_lt`,
  `Papers.arxiv_2605_31353.mlr_tilted_integral_le_of_anti`,
  `Papers.arxiv_2605_31353.mlr_tilted_integral_lt_of_anti`: tilted-density normalization
  corollaries for `a * wᵢ / ∫ t in s, a t * wᵢ t`.

## Source correspondence

`full_v1.tex` (`arXiv:2605.31353v1`):
- §IV-A (L509–519): statement of MLR expectation ordering.
- App. E (L1491–1585): symmetric product-covariance proof for weak and strict ordering.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_31353

open MeasureTheory Set

/-! ### 1. Symmetric Product-Covariance Identity -/

section CovarianceIdentity

private def mlrExpansion (q₁ q₂ φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (φ p.1 * q₁ p.1) * q₂ p.2 - (φ p.1 * q₂ p.1) * q₁ p.2 -
    q₁ p.1 * (φ p.2 * q₂ p.2) + q₂ p.1 * (φ p.2 * q₁ p.2)

private lemma mlrExpansion_integrable {s : Set ℝ} {q₁ q₂ φ : ℝ → ℝ}
    (hq₁_int : IntegrableOn q₁ s) (hq₂_int : IntegrableOn q₂ s)
    (hφq₁_int : IntegrableOn (fun x ↦ φ x * q₁ x) s)
    (hφq₂_int : IntegrableOn (fun x ↦ φ x * q₂ x) s) :
    Integrable (mlrExpansion q₁ q₂ φ) ((volume.restrict s).prod (volume.restrict s)) :=
  (((hφq₁_int.mul_prod hq₂_int).sub (hφq₂_int.mul_prod hq₁_int)).sub
    (hq₁_int.mul_prod hφq₂_int)).add (hq₂_int.mul_prod hφq₁_int)

private lemma mlrExpansion_ae_eq {s : Set ℝ} {q₁ q₂ r φ : ℝ → ℝ}
    (hr_eq : q₁ =ᵐ[volume.restrict s] fun x ↦ r x * q₂ x) :
    mlrExpansion q₁ q₂ φ =ᵐ[(volume.restrict s).prod (volume.restrict s)]
      fun p : ℝ × ℝ ↦ (φ p.1 - φ p.2) * (r p.1 - r p.2) * (q₂ p.1 * q₂ p.2) := by
  have hp₁ : (fun p : ℝ × ℝ ↦ q₁ p.1) =ᵐ[(volume.restrict s).prod (volume.restrict s)]
      fun p ↦ r p.1 * q₂ p.1 := Measure.quasiMeasurePreserving_fst.ae_eq_comp hr_eq
  have hp₂ : (fun p : ℝ × ℝ ↦ q₁ p.2) =ᵐ[(volume.restrict s).prod (volume.restrict s)]
      fun p ↦ r p.2 * q₂ p.2 := Measure.quasiMeasurePreserving_snd.ae_eq_comp hr_eq
  filter_upwards [hp₁, hp₂] with p h₁ h₂
  change (φ p.1 * q₁ p.1) * q₂ p.2 - (φ p.1 * q₂ p.1) * q₁ p.2 -
      q₁ p.1 * (φ p.2 * q₂ p.2) + q₂ p.1 * (φ p.2 * q₁ p.2) =
    (φ p.1 - φ p.2) * (r p.1 - r p.2) * (q₂ p.1 * q₂ p.2)
  rw [h₁, h₂]
  ring

/-- The symmetric product-covariance integrand `(φ x - φ y) * (r x - r y) * (q₂ x * q₂ y)` is
integrable on `s ×ˢ s` assuming only that `q₁`, `q₂`, `φ * q₁`, and `φ * q₂` are integrable on
`s` and `q₁ = r * q₂` almost everywhere on `s`. -/
theorem mlr_cov_integrableOn {s : Set ℝ} {q₁ q₂ r φ : ℝ → ℝ}
    (hq₁_int : IntegrableOn q₁ s) (hq₂_int : IntegrableOn q₂ s)
    (hr_eq : q₁ =ᵐ[volume.restrict s] fun x ↦ r x * q₂ x)
    (hφq₁_int : IntegrableOn (fun x ↦ φ x * q₁ x) s)
    (hφq₂_int : IntegrableOn (fun x ↦ φ x * q₂ x) s) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (φ p.1 - φ p.2) * (r p.1 - r p.2) * (q₂ p.1 * q₂ p.2))
      (s ×ˢ s) := by
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  exact (mlrExpansion_integrable hq₁_int hq₂_int hφq₁_int hφq₂_int).congr
    (mlrExpansion_ae_eq hr_eq)

/-- Symmetric product-covariance representation of
`2 * ((∫ x in s, φ x * q₁ x) - (∫ x in s, φ x * q₂ x))` over `s ×ˢ s` when
`∫ x in s, q₁ x = 1`, `∫ x in s, q₂ x = 1`, and `q₁ = r * q₂` almost everywhere on `s`. -/
theorem mlr_cov_identity {s : Set ℝ} {q₁ q₂ r φ : ℝ → ℝ}
    (hq₁_int : IntegrableOn q₁ s) (hq₂_int : IntegrableOn q₂ s)
    (hq₁_one : ∫ x in s, q₁ x = 1) (hq₂_one : ∫ x in s, q₂ x = 1)
    (hr_eq : q₁ =ᵐ[volume.restrict s] fun x ↦ r x * q₂ x)
    (hφq₁_int : IntegrableOn (fun x ↦ φ x * q₁ x) s)
    (hφq₂_int : IntegrableOn (fun x ↦ φ x * q₂ x) s) :
    2 * ((∫ x in s, φ x * q₁ x) - (∫ x in s, φ x * q₂ x)) =
      ∫ p in s ×ˢ s, (φ p.1 - φ p.2) * (r p.1 - r p.2) * (q₂ p.1 * q₂ p.2) := by
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
    ← integral_congr_ae (mlrExpansion_ae_eq hr_eq)]
  have h1 := hφq₁_int.mul_prod hq₂_int
  have h2 := hφq₂_int.mul_prod hq₁_int
  have h3 := hq₁_int.mul_prod hφq₂_int
  have h4 := hq₂_int.mul_prod hφq₁_int
  have h12 : Integrable (fun p : ℝ × ℝ ↦ (φ p.1 * q₁ p.1) * q₂ p.2 -
      (φ p.1 * q₂ p.1) * q₁ p.2) ((volume.restrict s).prod (volume.restrict s)) := h1.sub h2
  have h123 : Integrable (fun p : ℝ × ℝ ↦ (φ p.1 * q₁ p.1) * q₂ p.2 -
      (φ p.1 * q₂ p.1) * q₁ p.2 - q₁ p.1 * (φ p.2 * q₂ p.2))
      ((volume.restrict s).prod (volume.restrict s)) := h12.sub h3
  change 2 * ((∫ x in s, φ x * q₁ x) - (∫ x in s, φ x * q₂ x)) =
    ∫ p, ((φ p.1 * q₁ p.1) * q₂ p.2 - (φ p.1 * q₂ p.1) * q₁ p.2 -
      q₁ p.1 * (φ p.2 * q₂ p.2)) + q₂ p.1 * (φ p.2 * q₁ p.2)
      ∂((volume.restrict s).prod (volume.restrict s))
  rw [integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
    integral_prod_mul (fun x ↦ φ x * q₁ x) q₂, integral_prod_mul (fun x ↦ φ x * q₂ x) q₁,
    integral_prod_mul q₁ (fun y ↦ φ y * q₂ y), integral_prod_mul q₂ (fun y ↦ φ y * q₁ y),
    hq₁_one, hq₂_one]
  ring

end CovarianceIdentity

/-! ### 2. Weak and Strict MLR Ordering -/

section WeakAndStrict

private lemma prod_restrict_diagonal_eq_zero (s : Set ℝ) :
    (volume.restrict s).prod (volume.restrict s) (Set.diagonal ℝ) = 0 := by
  rw [Measure.prod_apply measurableSet_diagonal]
  have hzero : ∀ x : ℝ, (volume.restrict s) (Prod.mk x ⁻¹' Set.diagonal ℝ) = 0 := by
    intro x
    have hpre : Prod.mk x ⁻¹' Set.diagonal ℝ = ({x} : Set ℝ) := by ext y; simp [eq_comm]
    rw [hpre, ← le_zero_iff]
    exact (Measure.restrict_apply_le _ _).trans (by simp)
  simp [hzero]

private lemma pos_measure_prod_off_diag {s : Set ℝ} {q₂ : ℝ → ℝ}
    (hs_meas : MeasurableSet s) (hq₂_int : IntegrableOn q₂ s)
    (hq₂_one : ∫ x in s, q₂ x = 1) (hq₂_nonneg : ∀ x ∈ s, 0 ≤ q₂ x) :
    0 < (volume.restrict s).prod (volume.restrict s)
      (((s ∩ {x | 0 < q₂ x}) ×ˢ (s ∩ {x | 0 < q₂ x})) \ Set.diagonal ℝ) := by
  set μ : Measure ℝ := volume.restrict s
  set A : Set ℝ := s ∩ {x | 0 < q₂ x}
  have hA_pos : 0 < μ A := by
    rw [pos_iff_ne_zero]
    intro hA0
    have hAe : ∀ᵐ x ∂μ, x ∉ A := ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hA0)
    have hq_zero : ∀ᵐ x ∂μ, q₂ x = 0 := by
      filter_upwards [ae_restrict_mem hs_meas, hAe] with x hx hn
      exact le_antisymm (not_lt.mp fun hlt ↦ hn ⟨hx, hlt⟩) (hq₂_nonneg x hx)
    have hint0 : ∫ x in s, q₂ x = 0 := by rw [integral_congr_ae hq_zero, integral_zero]
    linarith [hq₂_one]
  have hA_null : NullMeasurableSet A μ := hs_meas.nullMeasurableSet.inter
    (nullMeasurableSet_lt aemeasurable_zero hq₂_int.aestronglyMeasurable.aemeasurable)
  rcases hA_null with ⟨A₀, _, hA₀_ae⟩
  have hA₀_pos : 0 < μ A₀ := by rwa [← measure_congr hA₀_ae]
  have hprod_pos : 0 < (μ.prod μ) (A ×ˢ A) := by
    rw [measure_congr (Measure.set_prod_ae_eq hA₀_ae hA₀_ae), Measure.prod_prod]
    exact ENNReal.mul_pos hA₀_pos.ne' hA₀_pos.ne'
  have hsub : A ×ˢ A ⊆ (A ×ˢ A \ Set.diagonal ℝ) ∪ Set.diagonal ℝ := fun p hp ↦
    if hdiag : p ∈ Set.diagonal ℝ then Or.inr hdiag else Or.inl ⟨hp, hdiag⟩
  have hle : (μ.prod μ) (A ×ˢ A) ≤ (μ.prod μ) (A ×ˢ A \ Set.diagonal ℝ) := by
    calc (μ.prod μ) (A ×ˢ A)
        ≤ (μ.prod μ) ((A ×ˢ A \ Set.diagonal ℝ) ∪ Set.diagonal ℝ) := measure_mono hsub
      _ ≤ (μ.prod μ) (A ×ˢ A \ Set.diagonal ℝ) + (μ.prod μ) (Set.diagonal ℝ) :=
          measure_union_le _ _
      _ = (μ.prod μ) (A ×ˢ A \ Set.diagonal ℝ) := by
          rw [prod_restrict_diagonal_eq_zero, add_zero]
  exact lt_of_lt_of_le hprod_pos hle

private lemma mlr_signed_cov_nonneg {s : Set ℝ} {q₁ q₂ r φ : ℝ → ℝ} {c : ℝ}
    (hs_meas : MeasurableSet s)
    (hq₁_int : IntegrableOn q₁ s) (hq₂_int : IntegrableOn q₂ s)
    (hq₁_one : ∫ x in s, q₁ x = 1) (hq₂_one : ∫ x in s, q₂ x = 1)
    (hq₂_nonneg : ∀ x ∈ s, 0 ≤ q₂ x)
    (hr_eq : q₁ =ᵐ[volume.restrict s] fun x ↦ r x * q₂ x)
    (hφq₁_int : IntegrableOn (fun x ↦ φ x * q₁ x) s)
    (hφq₂_int : IntegrableOn (fun x ↦ φ x * q₂ x) s)
    (hnn : ∀ ⦃x y⦄, x ∈ s → y ∈ s → 0 ≤ c * ((φ x - φ y) * (r x - r y))) :
    0 ≤ c * (2 * ((∫ x in s, φ x * q₁ x) - (∫ x in s, φ x * q₂ x))) := by
  rw [mlr_cov_identity hq₁_int hq₂_int hq₁_one hq₂_one hr_eq hφq₁_int hφq₂_int,
    Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, ← integral_const_mul]
  refine integral_nonneg_of_ae ?_
  have hp₁ : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict s).prod (volume.restrict s)), p.1 ∈ s :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hs_meas)
  have hp₂ : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict s).prod (volume.restrict s)), p.2 ∈ s :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hs_meas)
  filter_upwards [hp₁, hp₂] with p h₁ h₂
  have heq : c * ((φ p.1 - φ p.2) * (r p.1 - r p.2) * (q₂ p.1 * q₂ p.2)) =
      c * ((φ p.1 - φ p.2) * (r p.1 - r p.2)) * (q₂ p.1 * q₂ p.2) := by ring
  rw [heq]
  exact mul_nonneg (hnn h₁ h₂) (mul_nonneg (hq₂_nonneg p.1 h₁) (hq₂_nonneg p.2 h₂))

private lemma mlr_signed_cov_pos {s : Set ℝ} {q₁ q₂ r φ : ℝ → ℝ} {c : ℝ}
    (hs_meas : MeasurableSet s)
    (hq₁_int : IntegrableOn q₁ s) (hq₂_int : IntegrableOn q₂ s)
    (hq₁_one : ∫ x in s, q₁ x = 1) (hq₂_one : ∫ x in s, q₂ x = 1)
    (hq₂_nonneg : ∀ x ∈ s, 0 ≤ q₂ x)
    (hr_eq : q₁ =ᵐ[volume.restrict s] fun x ↦ r x * q₂ x)
    (hφq₁_int : IntegrableOn (fun x ↦ φ x * q₁ x) s)
    (hφq₂_int : IntegrableOn (fun x ↦ φ x * q₂ x) s)
    (hnn : ∀ ⦃x y⦄, x ∈ s → y ∈ s → 0 ≤ c * ((φ x - φ y) * (r x - r y)))
    (hpos : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ≠ y → 0 < c * ((φ x - φ y) * (r x - r y))) :
    0 < c * (2 * ((∫ x in s, φ x * q₁ x) - (∫ x in s, φ x * q₂ x))) := by
  set μ : Measure ℝ := volume.restrict s
  set F : ℝ × ℝ → ℝ := fun p ↦ c * ((φ p.1 - φ p.2) * (r p.1 - r p.2) * (q₂ p.1 * q₂ p.2))
  have hF_int : Integrable F (μ.prod μ) := by
    have h := (mlr_cov_integrableOn hq₁_int hq₂_int hr_eq hφq₁_int hφq₂_int).const_mul c
    rwa [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at h
  have hF_nn : 0 ≤ᵐ[μ.prod μ] F := by
    have hp₁ : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ s :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hs_meas)
    have hp₂ : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.2 ∈ s :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hs_meas)
    filter_upwards [hp₁, hp₂] with p h₁ h₂
    dsimp [F]
    rw [← mul_assoc]
    exact mul_nonneg (hnn h₁ h₂) (mul_nonneg (hq₂_nonneg p.1 h₁) (hq₂_nonneg p.2 h₂))
  have hsupp : ((s ∩ {x | 0 < q₂ x}) ×ˢ (s ∩ {x | 0 < q₂ x})) \ Set.diagonal ℝ ⊆
      Function.support F := by
    rintro ⟨x, y⟩ ⟨⟨⟨hxs, hqx⟩, ⟨hys, hqy⟩⟩, hne⟩
    have hne' : x ≠ y := fun h ↦ hne (Set.mem_diagonal_iff.mpr h)
    have hmul : 0 < c * ((φ x - φ y) * (r x - r y) * (q₂ x * q₂ y)) := by
      rw [← mul_assoc]
      exact mul_pos (hpos hxs hys hne') (mul_pos hqx hqy)
    exact ne_of_gt hmul
  have hsupp_pos : 0 < (μ.prod μ) (Function.support F) :=
    lt_of_lt_of_le (pos_measure_prod_off_diag hs_meas hq₂_int hq₂_one hq₂_nonneg)
      (measure_mono hsupp)
  rw [mlr_cov_identity hq₁_int hq₂_int hq₁_one hq₂_one hr_eq hφq₁_int hφq₂_int,
    Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, ← integral_const_mul]
  exact (integral_pos_iff_support_of_nonneg_ae hF_nn hF_int).mpr hsupp_pos

private lemma prod_sub_nonneg_of_mono {r φ : ℝ → ℝ} {s : Set ℝ}
    (hr : MonotoneOn r s) (hφ : MonotoneOn φ s) ⦃x y : ℝ⦄ (hx : x ∈ s) (hy : y ∈ s) :
    0 ≤ 1 * ((φ x - φ y) * (r x - r y)) := by
  rw [one_mul]
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (hφ hx hy hxy)) (sub_nonpos.mpr (hr hx hy hxy))
  · exact mul_nonneg (sub_nonneg.mpr (hφ hy hx hyx)) (sub_nonneg.mpr (hr hy hx hyx))

private lemma prod_sub_pos_of_strictMono {r φ : ℝ → ℝ} {s : Set ℝ}
    (hr : StrictMonoOn r s) (hφ : StrictMonoOn φ s) ⦃x y : ℝ⦄
    (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    0 < 1 * ((φ x - φ y) * (r x - r y)) := by
  rw [one_mul]
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hφ hx hy hxy)) (sub_neg.mpr (hr hx hy hxy))
  · exact mul_pos (sub_pos.mpr (hφ hy hx hyx)) (sub_pos.mpr (hr hy hx hyx))

private lemma neg_prod_sub_nonneg_of_anti {r φ : ℝ → ℝ} {s : Set ℝ}
    (hr : AntitoneOn r s) (hφ : MonotoneOn φ s) ⦃x y : ℝ⦄ (hx : x ∈ s) (hy : y ∈ s) :
    0 ≤ (-1) * ((φ x - φ y) * (r x - r y)) := by
  rw [neg_one_mul, neg_nonneg]
  rcases le_total x y with hxy | hyx
  · exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hφ hx hy hxy)) (sub_nonneg.mpr (hr hx hy hxy))
  · exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hφ hy hx hyx)) (sub_nonpos.mpr (hr hy hx hyx))

private lemma neg_prod_sub_pos_of_strictAnti {r φ : ℝ → ℝ} {s : Set ℝ}
    (hr : StrictAntiOn r s) (hφ : StrictMonoOn φ s) ⦃x y : ℝ⦄
    (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    0 < (-1) * ((φ x - φ y) * (r x - r y)) := by
  rw [neg_one_mul, neg_pos]
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr (hφ hx hy hxy)) (sub_pos.mpr (hr hx hy hxy))
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr (hφ hy hx hyx)) (sub_neg.mpr (hr hy hx hyx))

/-- Weak MLR expectation ordering: if `q₁ = r * q₂` almost everywhere on measurable `s`,
`q₁` and `q₂` integrate to `1` on `s` with `0 ≤ q₂` on `s`, and both `r` and `φ` are
monotone on `s`, then `∫ x in s, φ x * q₂ x ≤ ∫ x in s, φ x * q₁ x`. -/
theorem mlr_integral_le {s : Set ℝ} {q₁ q₂ r φ : ℝ → ℝ}
    (hs_meas : MeasurableSet s)
    (hq₁_int : IntegrableOn q₁ s) (hq₂_int : IntegrableOn q₂ s)
    (hq₁_one : ∫ x in s, q₁ x = 1) (hq₂_one : ∫ x in s, q₂ x = 1)
    (hq₂_nonneg : ∀ x ∈ s, 0 ≤ q₂ x)
    (hr_eq : q₁ =ᵐ[volume.restrict s] fun x ↦ r x * q₂ x)
    (hφq₁_int : IntegrableOn (fun x ↦ φ x * q₁ x) s)
    (hφq₂_int : IntegrableOn (fun x ↦ φ x * q₂ x) s)
    (hr_mono : MonotoneOn r s) (hφ_mono : MonotoneOn φ s) :
    ∫ x in s, φ x * q₂ x ≤ ∫ x in s, φ x * q₁ x := by
  have h := mlr_signed_cov_nonneg hs_meas hq₁_int hq₂_int hq₁_one hq₂_one hq₂_nonneg hr_eq
    hφq₁_int hφq₂_int (prod_sub_nonneg_of_mono hr_mono hφ_mono)
  linarith

/-- Strict MLR expectation ordering: under the assumptions of `mlr_integral_le`, if both `r`
and `φ` are strictly increasing on `s`, then `∫ x in s, φ x * q₂ x < ∫ x in s, φ x * q₁ x`. -/
theorem mlr_integral_lt {s : Set ℝ} {q₁ q₂ r φ : ℝ → ℝ}
    (hs_meas : MeasurableSet s)
    (hq₁_int : IntegrableOn q₁ s) (hq₂_int : IntegrableOn q₂ s)
    (hq₁_one : ∫ x in s, q₁ x = 1) (hq₂_one : ∫ x in s, q₂ x = 1)
    (hq₂_nonneg : ∀ x ∈ s, 0 ≤ q₂ x)
    (hr_eq : q₁ =ᵐ[volume.restrict s] fun x ↦ r x * q₂ x)
    (hφq₁_int : IntegrableOn (fun x ↦ φ x * q₁ x) s)
    (hφq₂_int : IntegrableOn (fun x ↦ φ x * q₂ x) s)
    (hr_strict : StrictMonoOn r s) (hφ_strict : StrictMonoOn φ s) :
    ∫ x in s, φ x * q₂ x < ∫ x in s, φ x * q₁ x := by
  have h := mlr_signed_cov_pos hs_meas hq₁_int hq₂_int hq₁_one hq₂_one hq₂_nonneg hr_eq
    hφq₁_int hφq₂_int (prod_sub_nonneg_of_mono hr_strict.monotoneOn hφ_strict.monotoneOn)
    (prod_sub_pos_of_strictMono hr_strict hφ_strict)
  linarith

/-- Reversed weak MLR expectation ordering: when `r` is antitone on `s` and `φ` is monotone on
`s`, the expectation ordering reverses to `∫ x in s, φ x * q₁ x ≤ ∫ x in s, φ x * q₂ x`. -/
theorem mlr_integral_le_of_antitone {s : Set ℝ} {q₁ q₂ r φ : ℝ → ℝ}
    (hs_meas : MeasurableSet s)
    (hq₁_int : IntegrableOn q₁ s) (hq₂_int : IntegrableOn q₂ s)
    (hq₁_one : ∫ x in s, q₁ x = 1) (hq₂_one : ∫ x in s, q₂ x = 1)
    (hq₂_nonneg : ∀ x ∈ s, 0 ≤ q₂ x)
    (hr_eq : q₁ =ᵐ[volume.restrict s] fun x ↦ r x * q₂ x)
    (hφq₁_int : IntegrableOn (fun x ↦ φ x * q₁ x) s)
    (hφq₂_int : IntegrableOn (fun x ↦ φ x * q₂ x) s)
    (hr_anti : AntitoneOn r s) (hφ_mono : MonotoneOn φ s) :
    ∫ x in s, φ x * q₁ x ≤ ∫ x in s, φ x * q₂ x := by
  have h := mlr_signed_cov_nonneg hs_meas hq₁_int hq₂_int hq₁_one hq₂_one hq₂_nonneg hr_eq
    hφq₁_int hφq₂_int (neg_prod_sub_nonneg_of_anti hr_anti hφ_mono)
  linarith

/-- Reversed strict MLR expectation ordering: when `r` is strictly decreasing on `s` and `φ` is
strictly increasing on `s`, `∫ x in s, φ x * q₁ x < ∫ x in s, φ x * q₂ x`. -/
theorem mlr_integral_lt_of_strictAnti {s : Set ℝ} {q₁ q₂ r φ : ℝ → ℝ}
    (hs_meas : MeasurableSet s)
    (hq₁_int : IntegrableOn q₁ s) (hq₂_int : IntegrableOn q₂ s)
    (hq₁_one : ∫ x in s, q₁ x = 1) (hq₂_one : ∫ x in s, q₂ x = 1)
    (hq₂_nonneg : ∀ x ∈ s, 0 ≤ q₂ x)
    (hr_eq : q₁ =ᵐ[volume.restrict s] fun x ↦ r x * q₂ x)
    (hφq₁_int : IntegrableOn (fun x ↦ φ x * q₁ x) s)
    (hφq₂_int : IntegrableOn (fun x ↦ φ x * q₂ x) s)
    (hr_anti : StrictAntiOn r s) (hφ_strict : StrictMonoOn φ s) :
    ∫ x in s, φ x * q₁ x < ∫ x in s, φ x * q₂ x := by
  have h := mlr_signed_cov_pos hs_meas hq₁_int hq₂_int hq₁_one hq₂_one hq₂_nonneg hr_eq
    hφq₁_int hφq₂_int (neg_prod_sub_nonneg_of_anti hr_anti.antitoneOn hφ_strict.monotoneOn)
    (neg_prod_sub_pos_of_strictAnti hr_anti hφ_strict)
  linarith

end WeakAndStrict

/-! ### 3. Likelihood-Ratio (`q₁ / q₂`) and Tilted-Density Normalization Corollaries -/

section RatioAndTilted

private lemma ae_ratio_mul_self {s : Set ℝ} {q₁ q₂ : ℝ → ℝ}
    (hs_meas : MeasurableSet s) (hq₂_pos : ∀ x ∈ s, 0 < q₂ x) :
    q₁ =ᵐ[volume.restrict s] fun x ↦ (q₁ x / q₂ x) * q₂ x :=
  ae_restrict_of_forall_mem hs_meas fun x hx ↦ (div_mul_cancel₀ _ (hq₂_pos x hx).ne').symm

/-- Weak MLR expectation ordering in likelihood-ratio form `q₁ / q₂` when `0 < q₂` on `s`. -/
theorem mlr_integral_le_of_ratio {s : Set ℝ} {q₁ q₂ φ : ℝ → ℝ}
    (hs_meas : MeasurableSet s)
    (hq₁_int : IntegrableOn q₁ s) (hq₂_int : IntegrableOn q₂ s)
    (hq₁_one : ∫ x in s, q₁ x = 1) (hq₂_one : ∫ x in s, q₂ x = 1)
    (hq₂_pos : ∀ x ∈ s, 0 < q₂ x)
    (hφq₁_int : IntegrableOn (fun x ↦ φ x * q₁ x) s)
    (hφq₂_int : IntegrableOn (fun x ↦ φ x * q₂ x) s)
    (hr_mono : MonotoneOn (fun x ↦ q₁ x / q₂ x) s) (hφ_mono : MonotoneOn φ s) :
    ∫ x in s, φ x * q₂ x ≤ ∫ x in s, φ x * q₁ x :=
  mlr_integral_le hs_meas hq₁_int hq₂_int hq₁_one hq₂_one (fun x hx ↦ (hq₂_pos x hx).le)
    (ae_ratio_mul_self hs_meas hq₂_pos) hφq₁_int hφq₂_int hr_mono hφ_mono

/-- Strict MLR expectation ordering in likelihood-ratio form `q₁ / q₂` when `0 < q₂` on `s`. -/
theorem mlr_integral_lt_of_ratio {s : Set ℝ} {q₁ q₂ φ : ℝ → ℝ}
    (hs_meas : MeasurableSet s)
    (hq₁_int : IntegrableOn q₁ s) (hq₂_int : IntegrableOn q₂ s)
    (hq₁_one : ∫ x in s, q₁ x = 1) (hq₂_one : ∫ x in s, q₂ x = 1)
    (hq₂_pos : ∀ x ∈ s, 0 < q₂ x)
    (hφq₁_int : IntegrableOn (fun x ↦ φ x * q₁ x) s)
    (hφq₂_int : IntegrableOn (fun x ↦ φ x * q₂ x) s)
    (hr_strict : StrictMonoOn (fun x ↦ q₁ x / q₂ x) s) (hφ_strict : StrictMonoOn φ s) :
    ∫ x in s, φ x * q₂ x < ∫ x in s, φ x * q₁ x :=
  mlr_integral_lt hs_meas hq₁_int hq₂_int hq₁_one hq₂_one (fun x hx ↦ (hq₂_pos x hx).le)
    (ae_ratio_mul_self hs_meas hq₂_pos) hφq₁_int hφq₂_int hr_strict hφ_strict

/-- Reversed weak MLR expectation ordering when `q₁ / q₂` is antitone on `s` and `φ` is monotone
on `s`. -/
theorem mlr_integral_le_of_anti_ratio {s : Set ℝ} {q₁ q₂ φ : ℝ → ℝ}
    (hs_meas : MeasurableSet s)
    (hq₁_int : IntegrableOn q₁ s) (hq₂_int : IntegrableOn q₂ s)
    (hq₁_one : ∫ x in s, q₁ x = 1) (hq₂_one : ∫ x in s, q₂ x = 1)
    (hq₂_pos : ∀ x ∈ s, 0 < q₂ x)
    (hφq₁_int : IntegrableOn (fun x ↦ φ x * q₁ x) s)
    (hφq₂_int : IntegrableOn (fun x ↦ φ x * q₂ x) s)
    (hr_anti : AntitoneOn (fun x ↦ q₁ x / q₂ x) s) (hφ_mono : MonotoneOn φ s) :
    ∫ x in s, φ x * q₁ x ≤ ∫ x in s, φ x * q₂ x :=
  mlr_integral_le_of_antitone hs_meas hq₁_int hq₂_int hq₁_one hq₂_one
    (fun x hx ↦ (hq₂_pos x hx).le) (ae_ratio_mul_self hs_meas hq₂_pos)
    hφq₁_int hφq₂_int hr_anti hφ_mono

/-- Reversed strict MLR expectation ordering when `q₁ / q₂` is strictly decreasing on `s` and
`φ` is strictly increasing on `s`. -/
theorem mlr_integral_lt_of_anti_ratio {s : Set ℝ} {q₁ q₂ φ : ℝ → ℝ}
    (hs_meas : MeasurableSet s)
    (hq₁_int : IntegrableOn q₁ s) (hq₂_int : IntegrableOn q₂ s)
    (hq₁_one : ∫ x in s, q₁ x = 1) (hq₂_one : ∫ x in s, q₂ x = 1)
    (hq₂_pos : ∀ x ∈ s, 0 < q₂ x)
    (hφq₁_int : IntegrableOn (fun x ↦ φ x * q₁ x) s)
    (hφq₂_int : IntegrableOn (fun x ↦ φ x * q₂ x) s)
    (hr_anti : StrictAntiOn (fun x ↦ q₁ x / q₂ x) s) (hφ_strict : StrictMonoOn φ s) :
    ∫ x in s, φ x * q₁ x < ∫ x in s, φ x * q₂ x :=
  mlr_integral_lt_of_strictAnti hs_meas hq₁_int hq₂_int hq₁_one hq₂_one
    (fun x hx ↦ (hq₂_pos x hx).le) (ae_ratio_mul_self hs_meas hq₂_pos)
    hφq₁_int hφq₂_int hr_anti hφ_strict

/-- Factorization of a tilted expectation `∫ x in s, φ x * (a x * w x / Z)` as
`(∫ x in s, φ x * (a x * w x)) / Z`. -/
theorem tilted_integral_eq_div (s : Set ℝ) (a w φ : ℝ → ℝ) :
    ∫ x in s, φ x * (a x * w x / (∫ t in s, a t * w t)) =
      (∫ x in s, φ x * (a x * w x)) / (∫ t in s, a t * w t) := by
  simp_rw [← mul_div_assoc]
  exact integral_div _ _

private lemma integrableOn_mul_tilted_div {s : Set ℝ} {a w φ : ℝ → ℝ}
    (hφaw_int : IntegrableOn (fun x ↦ φ x * (a x * w x)) s) (Z : ℝ) :
    IntegrableOn (fun x ↦ φ x * (a x * w x / Z)) s := by
  have heq : (fun x ↦ φ x * (a x * w x / Z)) = fun x ↦ (φ x * (a x * w x)) / Z :=
    funext fun x ↦ (mul_div_assoc (φ x) (a x * w x) Z).symm
  rw [heq]
  exact hφaw_int.div_const Z

private lemma tilted_ratio_ae {s : Set ℝ} {a w₁ w₂ : ℝ → ℝ}
    (hs_meas : MeasurableSet s) (hw₂_pos : ∀ x ∈ s, 0 < w₂ x)
    (hZ₁ : ∫ t in s, a t * w₁ t ≠ 0) (hZ₂ : ∫ t in s, a t * w₂ t ≠ 0) :
    (fun x ↦ a x * w₁ x / (∫ t in s, a t * w₁ t)) =ᵐ[volume.restrict s]
      fun x ↦ (((∫ t in s, a t * w₂ t) / (∫ t in s, a t * w₁ t)) * (w₁ x / w₂ x)) *
        (a x * w₂ x / (∫ t in s, a t * w₂ t)) := by
  refine ae_restrict_of_forall_mem hs_meas fun x hx ↦ ?_
  have hw₂ : w₂ x ≠ 0 := (hw₂_pos x hx).ne'
  field_simp

private lemma mlr_tilted_signed_nonneg {s : Set ℝ} {a w₁ w₂ φ : ℝ → ℝ} {c : ℝ}
    (hs_meas : MeasurableSet s)
    (ha_nonneg : ∀ x ∈ s, 0 ≤ a x) (hw₂_pos : ∀ x ∈ s, 0 < w₂ x)
    (haw₁_int : IntegrableOn (fun x ↦ a x * w₁ x) s)
    (haw₂_int : IntegrableOn (fun x ↦ a x * w₂ x) s)
    (hZ₁_pos : 0 < ∫ t in s, a t * w₁ t) (hZ₂_pos : 0 < ∫ t in s, a t * w₂ t)
    (hφaw₁_int : IntegrableOn (fun x ↦ φ x * (a x * w₁ x)) s)
    (hφaw₂_int : IntegrableOn (fun x ↦ φ x * (a x * w₂ x)) s)
    (hnn : ∀ ⦃x y⦄, x ∈ s → y ∈ s →
      0 ≤ c * ((φ x - φ y) * (((∫ t in s, a t * w₂ t) / (∫ t in s, a t * w₁ t)) *
        (w₁ x / w₂ x) - ((∫ t in s, a t * w₂ t) / (∫ t in s, a t * w₁ t)) *
        (w₁ y / w₂ y)))) :
    0 ≤ c * (2 * ((∫ x in s, φ x * (a x * w₁ x / (∫ t in s, a t * w₁ t))) -
      (∫ x in s, φ x * (a x * w₂ x / (∫ t in s, a t * w₂ t))))) :=
  mlr_signed_cov_nonneg hs_meas (haw₁_int.div_const _) (haw₂_int.div_const _)
    (by rw [integral_div, div_self hZ₁_pos.ne']) (by rw [integral_div, div_self hZ₂_pos.ne'])
    (fun x hx ↦ div_nonneg (mul_nonneg (ha_nonneg x hx) (hw₂_pos x hx).le) hZ₂_pos.le)
    (tilted_ratio_ae hs_meas hw₂_pos hZ₁_pos.ne' hZ₂_pos.ne')
    (integrableOn_mul_tilted_div hφaw₁_int _) (integrableOn_mul_tilted_div hφaw₂_int _) hnn

private lemma mlr_tilted_signed_pos {s : Set ℝ} {a w₁ w₂ φ : ℝ → ℝ} {c : ℝ}
    (hs_meas : MeasurableSet s)
    (ha_nonneg : ∀ x ∈ s, 0 ≤ a x) (hw₂_pos : ∀ x ∈ s, 0 < w₂ x)
    (haw₁_int : IntegrableOn (fun x ↦ a x * w₁ x) s)
    (haw₂_int : IntegrableOn (fun x ↦ a x * w₂ x) s)
    (hZ₁_pos : 0 < ∫ t in s, a t * w₁ t) (hZ₂_pos : 0 < ∫ t in s, a t * w₂ t)
    (hφaw₁_int : IntegrableOn (fun x ↦ φ x * (a x * w₁ x)) s)
    (hφaw₂_int : IntegrableOn (fun x ↦ φ x * (a x * w₂ x)) s)
    (hnn : ∀ ⦃x y⦄, x ∈ s → y ∈ s →
      0 ≤ c * ((φ x - φ y) * (((∫ t in s, a t * w₂ t) / (∫ t in s, a t * w₁ t)) *
        (w₁ x / w₂ x) - ((∫ t in s, a t * w₂ t) / (∫ t in s, a t * w₁ t)) *
        (w₁ y / w₂ y))))
    (hpos : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ≠ y →
      0 < c * ((φ x - φ y) * (((∫ t in s, a t * w₂ t) / (∫ t in s, a t * w₁ t)) *
        (w₁ x / w₂ x) - ((∫ t in s, a t * w₂ t) / (∫ t in s, a t * w₁ t)) *
        (w₁ y / w₂ y)))) :
    0 < c * (2 * ((∫ x in s, φ x * (a x * w₁ x / (∫ t in s, a t * w₁ t))) -
      (∫ x in s, φ x * (a x * w₂ x / (∫ t in s, a t * w₂ t))))) :=
  mlr_signed_cov_pos hs_meas (haw₁_int.div_const _) (haw₂_int.div_const _)
    (by rw [integral_div, div_self hZ₁_pos.ne']) (by rw [integral_div, div_self hZ₂_pos.ne'])
    (fun x hx ↦ div_nonneg (mul_nonneg (ha_nonneg x hx) (hw₂_pos x hx).le) hZ₂_pos.le)
    (tilted_ratio_ae hs_meas hw₂_pos hZ₁_pos.ne' hZ₂_pos.ne')
    (integrableOn_mul_tilted_div hφaw₁_int _) (integrableOn_mul_tilted_div hφaw₂_int _) hnn hpos

/-- Weak MLR expectation ordering for normalized tilted densities `qᵢ = a * wᵢ / Zᵢ` when
`w₁ / w₂` and `φ` are monotone on `s`. -/
theorem mlr_tilted_integral_le {s : Set ℝ} {a w₁ w₂ φ : ℝ → ℝ}
    (hs_meas : MeasurableSet s)
    (ha_nonneg : ∀ x ∈ s, 0 ≤ a x) (hw₂_pos : ∀ x ∈ s, 0 < w₂ x)
    (haw₁_int : IntegrableOn (fun x ↦ a x * w₁ x) s)
    (haw₂_int : IntegrableOn (fun x ↦ a x * w₂ x) s)
    (hZ₁_pos : 0 < ∫ t in s, a t * w₁ t) (hZ₂_pos : 0 < ∫ t in s, a t * w₂ t)
    (hφaw₁_int : IntegrableOn (fun x ↦ φ x * (a x * w₁ x)) s)
    (hφaw₂_int : IntegrableOn (fun x ↦ φ x * (a x * w₂ x)) s)
    (hw_mono : MonotoneOn (fun x ↦ w₁ x / w₂ x) s) (hφ_mono : MonotoneOn φ s) :
    ∫ x in s, φ x * (a x * w₂ x / (∫ t in s, a t * w₂ t)) ≤
      ∫ x in s, φ x * (a x * w₁ x / (∫ t in s, a t * w₁ t)) := by
  have h := mlr_tilted_signed_nonneg (c := 1) hs_meas ha_nonneg hw₂_pos haw₁_int haw₂_int
    hZ₁_pos hZ₂_pos hφaw₁_int hφaw₂_int (prod_sub_nonneg_of_mono
      (fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (hw_mono hx hy hxy)
        (div_pos hZ₂_pos hZ₁_pos).le) hφ_mono)
  linarith

/-- Strict MLR expectation ordering for normalized tilted densities `qᵢ = a * wᵢ / Zᵢ` when
`w₁ / w₂` and `φ` are strictly increasing on `s`. -/
theorem mlr_tilted_integral_lt {s : Set ℝ} {a w₁ w₂ φ : ℝ → ℝ}
    (hs_meas : MeasurableSet s)
    (ha_nonneg : ∀ x ∈ s, 0 ≤ a x) (hw₂_pos : ∀ x ∈ s, 0 < w₂ x)
    (haw₁_int : IntegrableOn (fun x ↦ a x * w₁ x) s)
    (haw₂_int : IntegrableOn (fun x ↦ a x * w₂ x) s)
    (hZ₁_pos : 0 < ∫ t in s, a t * w₁ t) (hZ₂_pos : 0 < ∫ t in s, a t * w₂ t)
    (hφaw₁_int : IntegrableOn (fun x ↦ φ x * (a x * w₁ x)) s)
    (hφaw₂_int : IntegrableOn (fun x ↦ φ x * (a x * w₂ x)) s)
    (hw_strict : StrictMonoOn (fun x ↦ w₁ x / w₂ x) s) (hφ_strict : StrictMonoOn φ s) :
    ∫ x in s, φ x * (a x * w₂ x / (∫ t in s, a t * w₂ t)) <
      ∫ x in s, φ x * (a x * w₁ x / (∫ t in s, a t * w₁ t)) := by
  have hrm : StrictMonoOn (fun x ↦ ((∫ t in s, a t * w₂ t) / (∫ t in s, a t * w₁ t)) *
      (w₁ x / w₂ x)) s :=
    fun x hx y hy hxy ↦ mul_lt_mul_of_pos_left (hw_strict hx hy hxy) (div_pos hZ₂_pos hZ₁_pos)
  have h := mlr_tilted_signed_pos (c := 1) hs_meas ha_nonneg hw₂_pos haw₁_int haw₂_int
    hZ₁_pos hZ₂_pos hφaw₁_int hφaw₂_int
    (prod_sub_nonneg_of_mono hrm.monotoneOn hφ_strict.monotoneOn)
    (prod_sub_pos_of_strictMono hrm hφ_strict)
  linarith

/-- Reversed weak MLR expectation ordering for normalized tilted densities `qᵢ = a * wᵢ / Zᵢ`
when `w₁ / w₂` is antitone on `s` and `φ` is monotone on `s`. -/
theorem mlr_tilted_integral_le_of_anti {s : Set ℝ} {a w₁ w₂ φ : ℝ → ℝ}
    (hs_meas : MeasurableSet s)
    (ha_nonneg : ∀ x ∈ s, 0 ≤ a x) (hw₂_pos : ∀ x ∈ s, 0 < w₂ x)
    (haw₁_int : IntegrableOn (fun x ↦ a x * w₁ x) s)
    (haw₂_int : IntegrableOn (fun x ↦ a x * w₂ x) s)
    (hZ₁_pos : 0 < ∫ t in s, a t * w₁ t) (hZ₂_pos : 0 < ∫ t in s, a t * w₂ t)
    (hφaw₁_int : IntegrableOn (fun x ↦ φ x * (a x * w₁ x)) s)
    (hφaw₂_int : IntegrableOn (fun x ↦ φ x * (a x * w₂ x)) s)
    (hw_anti : AntitoneOn (fun x ↦ w₁ x / w₂ x) s) (hφ_mono : MonotoneOn φ s) :
    ∫ x in s, φ x * (a x * w₁ x / (∫ t in s, a t * w₁ t)) ≤
      ∫ x in s, φ x * (a x * w₂ x / (∫ t in s, a t * w₂ t)) := by
  have h := mlr_tilted_signed_nonneg (c := -1) hs_meas ha_nonneg hw₂_pos haw₁_int haw₂_int
    hZ₁_pos hZ₂_pos hφaw₁_int hφaw₂_int (neg_prod_sub_nonneg_of_anti
      (fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (hw_anti hx hy hxy)
        (div_pos hZ₂_pos hZ₁_pos).le) hφ_mono)
  linarith

/-- Reversed strict MLR expectation ordering for normalized tilted densities `qᵢ = a * wᵢ / Zᵢ`
when `w₁ / w₂` is strictly decreasing on `s` and `φ` is strictly increasing on `s`. -/
theorem mlr_tilted_integral_lt_of_anti {s : Set ℝ} {a w₁ w₂ φ : ℝ → ℝ}
    (hs_meas : MeasurableSet s)
    (ha_nonneg : ∀ x ∈ s, 0 ≤ a x) (hw₂_pos : ∀ x ∈ s, 0 < w₂ x)
    (haw₁_int : IntegrableOn (fun x ↦ a x * w₁ x) s)
    (haw₂_int : IntegrableOn (fun x ↦ a x * w₂ x) s)
    (hZ₁_pos : 0 < ∫ t in s, a t * w₁ t) (hZ₂_pos : 0 < ∫ t in s, a t * w₂ t)
    (hφaw₁_int : IntegrableOn (fun x ↦ φ x * (a x * w₁ x)) s)
    (hφaw₂_int : IntegrableOn (fun x ↦ φ x * (a x * w₂ x)) s)
    (hw_anti : StrictAntiOn (fun x ↦ w₁ x / w₂ x) s) (hφ_strict : StrictMonoOn φ s) :
    ∫ x in s, φ x * (a x * w₁ x / (∫ t in s, a t * w₁ t)) <
      ∫ x in s, φ x * (a x * w₂ x / (∫ t in s, a t * w₂ t)) := by
  have hra : StrictAntiOn (fun x ↦ ((∫ t in s, a t * w₂ t) / (∫ t in s, a t * w₁ t)) *
      (w₁ x / w₂ x)) s :=
    fun x hx y hy hxy ↦ mul_lt_mul_of_pos_left (hw_anti hx hy hxy) (div_pos hZ₂_pos hZ₁_pos)
  have h := mlr_tilted_signed_pos (c := -1) hs_meas ha_nonneg hw₂_pos haw₁_int haw₂_int
    hZ₁_pos hZ₂_pos hφaw₁_int hφaw₂_int
    (neg_prod_sub_nonneg_of_anti hra.antitoneOn hφ_strict.monotoneOn)
    (neg_prod_sub_pos_of_strictAnti hra hφ_strict)
  linarith

end RatioAndTilted

end Papers.arxiv_2605_31353
