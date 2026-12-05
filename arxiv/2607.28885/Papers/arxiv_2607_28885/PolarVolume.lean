module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Abdelkader, David M. Mount, "Convex
   Approximation and the Hilbert Geometry", arXiv:2607.28885, https://arxiv.org/abs/2607.28885,
   DOI: https://doi.org/10.1137/1.9781611977936.2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28885.JohnMacbeath
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Module
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Polar Bodies, Rogers–Shephard Inequality, and Projective Jacobian

This module proves the convex-geometric dual-volume estimates used for our unconditional proof
of the Hilbert volume entropy and Delone set size bound (Theorem 3.1, `size-bound.thm`):

- `polarBody`: the polar dual `S° = { η | ∀ y ∈ S, ⟪η, y⟫ ≤ 1 }` and bipolar theorem.
- `polarBody_symm_subset_sub`: `(T ∩ (-T))° ⊆ T° - T°`.
- `volume_sub_self_le`: elementary Rogers–Shephard inequality `vol(A - A) ≤ 4^d vol(A)`.
- `volume_macbeathRegion_mul_polar_ge` and `volume_macbeathRegion_inv_le`:
  John–Mahler + bipolar + Rogers–Shephard lower bound on `vol(M^1_K(z)) * vol((K - z)°)`.
- `volume_polarBody_translate`: exact projective change-of-variables formula
  `vol((K - z)°) = ∫_{K°} (1 - ⟪η, z⟫)^{-(d+1)} dη`.

## Main definitions

* `Papers.arxiv_2607_28885.polarBody`

## Main results

* `Papers.arxiv_2607_28885.volume_sub_self_le`
* `Papers.arxiv_2607_28885.volume_macbeathRegion_inv_le`
* `Papers.arxiv_2607_28885.volume_polarBody_translate`
-/

public section

namespace Papers.arxiv_2607_28885

open Metric Set Topology MeasureTheory
open scoped Pointwise ENNReal RealInnerProductSpace

/-! ### Polar Bodies and Bipolar Theorem -/

/-- The polar dual `S° = { η | ∀ y ∈ S, ⟪η, y⟫ ≤ 1 }` of a set `S ⊆ ℝᵈ`. -/
def polarBody {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  { η | ∀ y ∈ S, inner ℝ η y ≤ 1 }

theorem mem_polarBody_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {η : EuclideanSpace ℝ (Fin d)} :
    η ∈ polarBody S ↔ ∀ y ∈ S, inner ℝ η y ≤ 1 :=
  Iff.rfl

theorem zero_mem_polarBody {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ polarBody S := by
  intro y _; simp

theorem polarBody_anti {d : ℕ} {S T : Set (EuclideanSpace ℝ (Fin d))} (h : S ⊆ T) :
    polarBody T ⊆ polarBody S := fun _ hη y hy => hη y (h hy)

theorem convex_polarBody {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (polarBody S) := by
  intro η₁ h₁ η₂ h₂ a b ha hb hab y hy
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  nlinarith [h₁ y hy, h₂ y hy]

theorem isClosed_polarBody {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsClosed (polarBody S) := by
  have heq : polarBody S = ⋂ y ∈ S, { η : EuclideanSpace ℝ (Fin d) | inner ℝ η y ≤ 1 } := by
    ext η; simp [mem_polarBody_iff]
  rw [heq]
  refine isClosed_biInter fun y _ => ?_
  exact isClosed_le (continuous_id.inner continuous_const) continuous_const

theorem polarBody_closedBall {d : ℕ} {r : ℝ} (hr : 0 < r) :
    polarBody (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) =
      Metric.closedBall 0 r⁻¹ := by
  ext η
  simp only [mem_polarBody_iff, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hη
    by_cases h0 : η = 0
    · simp [h0, inv_nonneg.2 hr.le]
    · have hmem : ‖(r / ‖η‖) • η‖ ≤ r := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (norm_nonneg η)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)]
      have h1 := hη ((r / ‖η‖) • η) hmem
      rw [inner_smul_right, real_inner_self_eq_norm_sq] at h1
      have h2 : r * ‖η‖ ≤ 1 := by
        have hne : ‖η‖ ≠ 0 := norm_ne_zero_iff.2 h0
        have heq : r / ‖η‖ * ‖η‖ ^ 2 = r * ‖η‖ := by field_simp [hne]
        linarith
      rw [← one_div, le_div_iff₀ hr]
      linarith
  · intro hη y hy
    calc inner ℝ η y ≤ |inner ℝ η y| := le_abs_self _
      _ ≤ ‖η‖ * ‖y‖ := abs_real_inner_le_norm η y
      _ ≤ r⁻¹ * r := mul_le_mul hη hy (norm_nonneg y) (inv_nonneg.2 hr.le)
      _ = 1 := inv_mul_cancel₀ hr.ne'

theorem isCompact_polarBody {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ S) :
    IsCompact (polarBody S) := by
  have hsub : polarBody S ⊆ Metric.closedBall 0 r⁻¹ := by
    rw [← polarBody_closedBall hr]
    exact polarBody_anti hball
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r⁻¹).of_isClosed_subset
    (isClosed_polarBody S) hsub

theorem closedBall_subset_polarBody {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hR : 0 < R) (hsub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R⁻¹ ⊆ polarBody S := by
  rw [← polarBody_closedBall hR]
  exact polarBody_anti hsub

theorem polarBody_polarBody_subset {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ T) (hclosed : IsClosed T) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ T) :
    polarBody (polarBody T) ⊆ T := by
  intro y hy
  by_contra hyT
  have hdisj : Disjoint ({y} : Set (EuclideanSpace ℝ (Fin d))) T :=
    Set.disjoint_singleton_left.2 hyT
  obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed
    (convex_singleton y) isCompact_singleton hconv hclosed hdisj
  let g : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := -f
  have hgv : ∀ t ∈ T, g t < -v := fun t ht => by
    change -f t < -v; linarith [hfv t ht]
  have hgu : -u < g y := by
    change -u < -f y; linarith [hfu y rfl]
  have h0_lt : (0 : ℝ) < -v := by
    have := hgv 0 h0; simpa [g] using this
  let w : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm g
  have hw_eq : ∀ z, inner ℝ w z = g z := fun z => by simp [w]
  set η : EuclideanSpace ℝ (Fin d) := (-v)⁻¹ • w
  have hη : η ∈ polarBody T := by
    intro t ht
    rw [inner_smul_left, RCLike.conj_to_real, hw_eq]
    calc (-v)⁻¹ * g t ≤ (-v)⁻¹ * (-v) := by gcongr; exact (hgv t ht).le
      _ = 1 := inv_mul_cancel₀ h0_lt.ne'
  have h1 : inner ℝ y η ≤ 1 := hy η hη
  rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real, hw_eq] at h1
  have h2 : 1 < (-v)⁻¹ * g y := by
    rw [one_lt_inv_mul₀ h0_lt]
    linarith
  linarith

/-- Bipolar inclusion for the symmetrization `T ∩ (-T)`:
`(T ∩ (-T))° ⊆ T° - T°` for any compact convex set `T` with `0 ∈ int(T)`. -/
theorem polarBody_symm_subset_sub {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ T) (hclosed : IsClosed T)
    (h0_int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior T) :
    polarBody (T ∩ Neg.neg ⁻¹' T) ⊆ polarBody T - polarBody T := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0_int)
  have hball_cl : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2) ⊆ T :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  set A : Set (EuclideanSpace ℝ (Fin d)) := polarBody T
  have hA_comp : IsCompact A := isCompact_polarBody (half_pos hr) hball_cl
  have hA_conv : Convex ℝ A := convex_polarBody T
  have h0A : (0 : EuclideanSpace ℝ (Fin d)) ∈ A := zero_mem_polarBody T
  let C : Set (EuclideanSpace ℝ (Fin d)) :=
    { w | ∃ a ∈ A, ∃ b ∈ A, ∃ t ∈ Set.Icc (0 : ℝ) 1, w = t • a - (1 - t) • b }
  have hC_comp : IsCompact C := by
    let φ : ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ) →
        EuclideanSpace ℝ (Fin d) := fun p => p.2 • p.1.1 - (1 - p.2) • p.1.2
    have hcont : Continuous φ := by fun_prop
    have hsub : C = φ '' ((A ×ˢ A) ×ˢ Set.Icc (0 : ℝ) 1) := by
      ext w
      constructor
      · rintro ⟨a, ha, b, hb, t, ht, rfl⟩
        exact ⟨((a, b), t), ⟨⟨ha, hb⟩, ht⟩, rfl⟩
      · rintro ⟨⟨⟨a, b⟩, t⟩, ⟨⟨ha, hb⟩, ht⟩, rfl⟩
        exact ⟨a, ha, b, hb, t, ht, rfl⟩
    rw [hsub]
    exact ((hA_comp.prod hA_comp).prod isCompact_Icc).image hcont
  have hC_conv : Convex ℝ C := by
    rintro _ ⟨a₁, ha₁, b₁, hb₁, t₁, ht₁, rfl⟩ _ ⟨a₂, ha₂, b₂, hb₂, t₂, ht₂, rfl⟩ α β hα hβ hαβ
    set t : ℝ := α * t₁ + β * t₂
    have ht0 : 0 ≤ t := by nlinarith [ht₁.1, ht₂.1]
    have ht1 : t ≤ 1 := by nlinarith [ht₁.2, ht₂.2]
    have h1mt : 1 - t = α * (1 - t₁) + β * (1 - t₂) := by dsimp [t]; nlinarith
    have ha_ex : ∃ a ∈ A, t • a = (α * t₁) • a₁ + (β * t₂) • a₂ := by
      rcases eq_or_lt_of_le ht0 with ht_eq | ht_pos
      · have h1z : α * t₁ = 0 := by nlinarith [ht₁.1, ht₂.1]
        have h2z : β * t₂ = 0 := by nlinarith [ht₁.1, ht₂.1]
        exact ⟨0, h0A, by simp [← ht_eq, h1z, h2z]⟩
      · refine ⟨(α * t₁ / t) • a₁ + (β * t₂ / t) • a₂,
          hA_conv ha₁ ha₂ (div_nonneg (mul_nonneg hα ht₁.1) ht_pos.le)
            (div_nonneg (mul_nonneg hβ ht₂.1) ht_pos.le)
            (by rw [← add_div, div_self ht_pos.ne']), ?_⟩
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ht_pos.ne',
          mul_div_cancel₀ _ ht_pos.ne']
    have hb_ex : ∃ b ∈ A, (1 - t) • b = (α * (1 - t₁)) • b₁ + (β * (1 - t₂)) • b₂ := by
      rcases eq_or_lt_of_le (sub_nonneg.2 ht1) with hmt_eq | hmt_pos
      · have h1z : α * (1 - t₁) = 0 := by nlinarith [ht₁.2, ht₂.2]
        have h2z : β * (1 - t₂) = 0 := by nlinarith [ht₁.2, ht₂.2]
        exact ⟨0, h0A, by simp [← hmt_eq, h1z, h2z]⟩
      · refine ⟨(α * (1 - t₁) / (1 - t)) • b₁ + (β * (1 - t₂) / (1 - t)) • b₂,
          hA_conv hb₁ hb₂ (div_nonneg (mul_nonneg hα (sub_nonneg.2 ht₁.2)) hmt_pos.le)
            (div_nonneg (mul_nonneg hβ (sub_nonneg.2 ht₂.2)) hmt_pos.le)
            (by rw [← add_div, ← h1mt, div_self hmt_pos.ne']), ?_⟩
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hmt_pos.ne',
          mul_div_cancel₀ _ hmt_pos.ne']
    obtain ⟨a, ha, ha_eq⟩ := ha_ex
    obtain ⟨b, hb, hb_eq⟩ := hb_ex
    refine ⟨a, ha, b, hb, t, ⟨ht0, ht1⟩, ?_⟩
    rw [ha_eq, hb_eq]
    module
  have hC_sub : C ⊆ A - A := by
    rintro _ ⟨a, ha, b, hb, t, ht, rfl⟩
    have hta : t • a ∈ A := by
      have := hA_conv ha h0A ht.1 (sub_nonneg.2 ht.2) (by ring)
      simpa using this
    have htb : (1 - t) • b ∈ A := by
      have := hA_conv hb h0A (sub_nonneg.2 ht.2) ht.1 (by ring)
      simpa using this
    exact Set.sub_mem_sub hta htb
  intro η hη
  apply hC_sub
  by_contra hηC
  have hdisj : Disjoint ({η} : Set (EuclideanSpace ℝ (Fin d))) C :=
    Set.disjoint_singleton_left.2 hηC
  obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed
    (convex_singleton η) isCompact_singleton hC_conv hC_comp.isClosed hdisj
  let g : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := -f
  have hgv : ∀ c ∈ C, g c < -v := fun c hc => by
    change -f c < -v; linarith [hfv c hc]
  have hgu : -u < g η := by
    change -u < -f η; linarith [hfu η rfl]
  have h0C : (0 : EuclideanSpace ℝ (Fin d)) ∈ C :=
    ⟨0, h0A, 0, h0A, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have h0_lt : (0 : ℝ) < -v := by
    have := hgv 0 h0C; simpa [g] using this
  let w : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm g
  have hw_eq : ∀ z, inner ℝ w z = g z := fun z => by simp [w]
  set y₀ : EuclideanSpace ℝ (Fin d) := (-v)⁻¹ • w
  have hy₀_pos : y₀ ∈ polarBody A := by
    intro a ha
    have haC : a ∈ C := ⟨a, ha, 0, h0A, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    dsimp [y₀]
    rw [inner_smul_left, RCLike.conj_to_real, hw_eq]
    calc (-v)⁻¹ * g a ≤ (-v)⁻¹ * (-v) := by gcongr; exact (hgv a haC).le
      _ = 1 := inv_mul_cancel₀ h0_lt.ne'
  have hy₀_neg : -y₀ ∈ polarBody A := by
    intro a ha
    have haC : -a ∈ C := ⟨0, h0A, a, ha, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    dsimp [y₀]
    rw [inner_neg_left, inner_smul_left, RCLike.conj_to_real, hw_eq, ← mul_neg, ← map_neg]
    calc (-v)⁻¹ * g (-a) ≤ (-v)⁻¹ * (-v) := by gcongr; exact (hgv (-a) haC).le
      _ = 1 := inv_mul_cancel₀ h0_lt.ne'
  have hy₀_mem : y₀ ∈ T ∩ Neg.neg ⁻¹' T :=
    ⟨polarBody_polarBody_subset hconv hclosed (interior_subset h0_int) hy₀_pos,
      polarBody_polarBody_subset hconv hclosed (interior_subset h0_int) hy₀_neg⟩
  have hle1 : inner ℝ η y₀ ≤ 1 := hη y₀ hy₀_mem
  rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real, hw_eq] at hle1
  have hgt1 : 1 < (-v)⁻¹ * g η := by
    rw [one_lt_inv_mul₀ h0_lt]; linarith
  linarith

/-! ### Elementary Rogers–Shephard Inequality -/

/-- **Elementary Rogers–Shephard Inequality**: for any convex compact set `A ⊆ ℝᵈ` of
positive volume, `vol(A - A) ≤ 4^d vol(A)`. -/
theorem volume_sub_self_le {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ A) (hcomp : IsCompact A) (hpos : volume A ≠ 0) :
    volume (A - A) ≤ ENNReal.ofReal ((4 : ℝ) ^ d) * volume A := by
  have hmeas : MeasurableSet A := hcomp.isClosed.measurableSet
  have htop : volume A ≠ ⊤ := hcomp.measure_lt_top.ne
  have hAA_comp : IsCompact (A - A) := by
    have heq : A - A = (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        p.1 - p.2) '' (A ×ˢ A) := by
      ext y; simp [Set.mem_sub]
    rw [heq]
    exact (hcomp.prod hcomp).image (continuous_fst.sub continuous_snd)
  have hhalf_meas : MeasurableSet ((1 / 2 : ℝ) • (A - A)) :=
    (hAA_comp.image (continuous_const_smul (1 / 2 : ℝ))).isClosed.measurableSet
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    { p | p.1 ∈ A ∧ p.1 - p.2 ∈ A }
  have hS_meas : MeasurableSet S :=
    (hmeas.preimage measurable_fst).inter (hmeas.preimage (measurable_fst.sub measurable_snd))
  let indS : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    S.indicator (fun _ => 1)
  have hindS_meas : Measurable indS := measurable_const.indicator hS_meas
  have hlhs : (∫⁻ a : EuclideanSpace ℝ (Fin d),
      ∫⁻ x : EuclideanSpace ℝ (Fin d), indS (a, x)) = volume A * volume A := by
    have hinner : ∀ a : EuclideanSpace ℝ (Fin d),
        (∫⁻ x : EuclideanSpace ℝ (Fin d), indS (a, x)) =
          A.indicator (fun _ => volume A) a := by
      intro a
      by_cases ha : a ∈ A
      · have heq : ∀ x, indS (a, x) = ((fun x => a - x) ⁻¹' A).indicator 1 x := fun x => by
          by_cases hx : a - x ∈ A <;> simp [indS, S, ha, hx]
        have hpre_meas : MeasurableSet ((fun x : EuclideanSpace ℝ (Fin d) => a - x) ⁻¹' A) :=
          hmeas.preimage (measurable_const.sub measurable_id)
        simp_rw [heq]
        rw [lintegral_indicator_one hpre_meas]
        have hvol_sub : volume ((fun x : EuclideanSpace ℝ (Fin d) => a - x) ⁻¹' A) = volume A := by
          have h1 : (fun x : EuclideanSpace ℝ (Fin d) => a - x) ⁻¹' A =
              ((-1 : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)) ''
                ((fun y : EuclideanSpace ℝ (Fin d) => a + y) ⁻¹' A) := by
            ext x; constructor
            · intro hx
              exact ⟨-x, by simpa [sub_eq_add_neg] using hx, by simp⟩
            · rintro ⟨y, hy, rfl⟩
              simpa [sub_eq_add_neg] using hy
          rw [h1, Measure.addHaar_image_linearMap, LinearMap.det_smul, LinearMap.det_id,
            mul_one, abs_pow, abs_neg, abs_one, one_pow, ENNReal.ofReal_one, one_mul,
            MeasureTheory.measure_preimage_add]
        rw [hvol_sub, Set.indicator_of_mem ha]
      · have heq : ∀ x, indS (a, x) = 0 := fun x => by simp [indS, S, ha]
        simp_rw [heq]
        rw [lintegral_zero, Set.indicator_of_notMem ha]
    simp_rw [hinner]
    rw [lintegral_indicator_const hmeas]
  have hswap : (∫⁻ a : EuclideanSpace ℝ (Fin d),
      ∫⁻ x : EuclideanSpace ℝ (Fin d), indS (a, x)) =
      ∫⁻ x : EuclideanSpace ℝ (Fin d),
        volume (A ∩ ((fun u => x + u) '' A)) := by
    rw [lintegral_lintegral_swap (f := fun a x => indS (a, x)) hindS_meas.aemeasurable]
    refine lintegral_congr fun x => ?_
    have heq : ∀ a, indS (a, x) = (A ∩ ((fun u => x + u) '' A)).indicator 1 a := fun a => by
      have hiff : a - x ∈ A ↔ a ∈ (fun u => x + u) '' A := by
        constructor
        · intro h; exact ⟨a - x, h, by abel_nf⟩
        · rintro ⟨u, hu, rfl⟩; simpa using hu
      by_cases hmem : a ∈ A ∧ a - x ∈ A
      · have h1 : (a, x) ∈ S := hmem
        have h2 : a ∈ A ∩ ((fun u => x + u) '' A) := ⟨hmem.1, hiff.1 hmem.2⟩
        rw [show indS (a, x) = 1 from Set.indicator_of_mem h1 _,
          Set.indicator_of_mem h2]; rfl
      · have h1 : (a, x) ∉ S := hmem
        have h2 : a ∉ A ∩ ((fun u => x + u) '' A) := fun ⟨ha, hax⟩ => hmem ⟨ha, hiff.2 hax⟩
        rw [show indS (a, x) = 0 from Set.indicator_of_notMem h1 _,
          Set.indicator_of_notMem h2]
    simp_rw [heq]
    have htrans_meas : MeasurableSet ((fun u : EuclideanSpace ℝ (Fin d) => x + u) '' A) := by
      have hpre : (fun u => x + u) '' A = (fun u => -x + u) ⁻¹' A := by
        ext y; constructor
        · rintro ⟨u, hu, rfl⟩; simpa using hu
        · intro hy; exact ⟨-x + y, hy, by abel_nf⟩
      rw [hpre]
      exact hmeas.preimage (measurable_const.add measurable_id)
    rw [lintegral_indicator_one (hmeas.inter htrans_meas)]
  have hlower_pt : ∀ x ∈ (1 / 2 : ℝ) • (A - A),
      ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume A ≤
        volume (A ∩ ((fun u => x + u) '' A)) := by
    rintro x ⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, rfl⟩
    have hsub : (fun a => (1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a) '' A ⊆
        A ∩ ((fun u => (1 / 2 : ℝ) • (a₁ - a₂) + u) '' A) := by
      rintro _ ⟨a, ha, rfl⟩
      refine ⟨hconv ha₁ ha (by norm_num) (by norm_num) (by norm_num), ?_⟩
      refine ⟨(1 / 2 : ℝ) • a₂ + (1 / 2 : ℝ) • a,
        hconv ha₂ ha (by norm_num) (by norm_num) (by norm_num), ?_⟩
      module
    have hvol_img : volume ((fun a => (1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a) '' A) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume A := by
      have himg : (fun a => (1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a) '' A =
          (fun v => (1 / 2 : ℝ) • a₁ + v) '' ((1 / 2 : ℝ) • A) := by
        ext y; constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨(1 / 2 : ℝ) • a, ⟨a, ha, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
      have hpre : ∀ t : Set (EuclideanSpace ℝ (Fin d)),
          volume ((fun v => (1 / 2 : ℝ) • a₁ + v) '' t) = volume t := fun t => by
        have h : (fun v => (1 / 2 : ℝ) • a₁ + v) '' t =
            (fun v => -((1 / 2 : ℝ) • a₁) + v) ⁻¹' t := by
          ext y; constructor
          · rintro ⟨v, hv, rfl⟩; simpa using hv
          · intro hy; exact ⟨-((1 / 2 : ℝ) • a₁) + y, hy, by abel_nf⟩
        rw [h, MeasureTheory.measure_preimage_add]
      rw [himg, hpre, Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 1 / 2),
        finrank_euclideanSpace_fin]
    calc ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume A
        = volume ((fun a => (1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a) '' A) := hvol_img.symm
      _ ≤ volume (A ∩ ((fun u => (1 / 2 : ℝ) • (a₁ - a₂) + u) '' A)) := measure_mono hsub
  have hineq : ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume A * volume ((1 / 2 : ℝ) • (A - A)) ≤
      volume A * volume A := by
    calc ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume A * volume ((1 / 2 : ℝ) • (A - A))
        = ∫⁻ _ in (1 / 2 : ℝ) • (A - A), ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume A := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ x in (1 / 2 : ℝ) • (A - A), volume (A ∩ ((fun u => x + u) '' A)) :=
            setLIntegral_mono' hhalf_meas hlower_pt
      _ ≤ ∫⁻ x, volume (A ∩ ((fun u => x + u) '' A)) :=
            setLIntegral_le_lintegral _ _
      _ = volume A * volume A := hswap.symm.trans hlhs
  have hsmul_vol : volume ((1 / 2 : ℝ) • (A - A)) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume (A - A) := by
    rw [Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 1 / 2),
      finrank_euclideanSpace_fin]
  rw [hsmul_vol] at hineq
  have hpow : ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * ENNReal.ofReal ((1 / 2 : ℝ) ^ d) =
      ENNReal.ofReal ((1 / 4 : ℝ) ^ d) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    norm_num
  have hrearr : ENNReal.ofReal ((1 / 4 : ℝ) ^ d) * volume (A - A) * volume A ≤
      volume A * volume A := by
    calc ENNReal.ofReal ((1 / 4 : ℝ) ^ d) * volume (A - A) * volume A
        = ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume A *
            (ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume (A - A)) := by
            rw [← hpow]; ring
      _ ≤ volume A * volume A := hineq
  have hcancel : ENNReal.ofReal ((1 / 4 : ℝ) ^ d) * volume (A - A) ≤ volume A :=
    (ENNReal.mul_le_mul_iff_left hpos htop).1 hrearr
  calc volume (A - A)
      = ENNReal.ofReal ((4 : ℝ) ^ d) * (ENNReal.ofReal ((1 / 4 : ℝ) ^ d) * volume (A - A)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
          norm_num
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ d) * volume A := by gcongr

/-! ### John–Mahler Bound for Macbeath Regions -/

/-- Polar of a linear-equivalence image of the unit closed ball:
`(L(B(0, 1)))° = (L*)⁻¹(B(0, 1))`, with `|det (L*)⁻¹| = |det L|⁻¹`. -/
private theorem polarBody_linearEquiv_closedBall {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    volume (polarBody (L '' Metric.closedBall 0 1)) =
      ENNReal.ofReal |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)|⁻¹ *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let Llin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)
  let Lsymmlin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (L.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)
  let A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := LinearMap.adjoint Lsymmlin
  have hcomp_id : Lsymmlin.comp Llin = LinearMap.id := by ext u; simp [Llin, Lsymmlin]
  have hcomp_id' : Llin.comp Lsymmlin = LinearMap.id := by ext u; simp [Llin, Lsymmlin]
  have hAdj_inv' : A.comp (LinearMap.adjoint Llin) = LinearMap.id := by
    rw [← LinearMap.adjoint_comp, hcomp_id', LinearMap.adjoint_id]
  have himg : polarBody (L '' Metric.closedBall 0 1) = A '' Metric.closedBall 0 1 := by
    ext η
    constructor
    · intro hη
      refine ⟨LinearMap.adjoint Llin η, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have hpol : LinearMap.adjoint Llin η ∈ polarBody (Metric.closedBall 0 1) := by
          intro u hu
          rw [LinearMap.adjoint_inner_left]
          exact hη (L u) ⟨u, hu, rfl⟩
        rw [polarBody_closedBall zero_lt_one, inv_one, Metric.mem_closedBall,
          dist_zero_right] at hpol
        exact hpol
      · change (A.comp (LinearMap.adjoint Llin)) η = η
        rw [hAdj_inv']; rfl
    · rintro ⟨w, hw, rfl⟩ _ ⟨u, hu, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hw hu
      have hsymm_u : Lsymmlin (L u) = u := L.symm_apply_apply u
      calc inner ℝ (A w) (L u) = inner ℝ w (Lsymmlin (L u)) :=
            LinearMap.adjoint_inner_left Lsymmlin (L u) w
        _ = inner ℝ w u := by rw [hsymm_u]
        _ ≤ ‖w‖ * ‖u‖ := real_inner_le_norm w u
        _ ≤ 1 * 1 := mul_le_mul hw hu (norm_nonneg u) zero_le_one
        _ = 1 := one_mul 1
  have hdet_mul : LinearMap.det Llin * LinearMap.det Lsymmlin = 1 := by
    rw [← LinearMap.det_comp, hcomp_id', LinearMap.det_id]
  have hdet_A : LinearMap.det A = (LinearMap.det Llin)⁻¹ := by
    have h1 : LinearMap.det A = LinearMap.det Lsymmlin := by
      simp [A]
    rw [h1]
    exact eq_inv_of_mul_eq_one_right hdet_mul
  rw [himg, Measure.addHaar_image_linearMap, hdet_A, abs_inv]

/-- John–Mahler volume lower bound for `M^1_K(z)`:
`vol(M^1_K(z)) * vol((M^1_K(z) - z)°) ≥ d^{-d/2} ω_d^2`. -/
theorem volume_macbeathRegion_mul_polar_ge {d : ℕ} (hd : 1 ≤ d)
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ interior (K : Set _)) :
    ENNReal.ofReal ((Real.sqrt d)⁻¹ ^ d) *
        (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ 2 ≤
      volume (macbeathRegion K 1 z) *
        volume (polarBody { v | z + v ∈ (K : Set _) ∧ z - v ∈ (K : Set _) }) := by
  obtain ⟨L, _, hL_sub, hL_cov⟩ := exists_macbeath_john_equiv hz
  set M : Set (EuclideanSpace ℝ (Fin d)) := { v | z + v ∈ (K : Set _) ∧ z - v ∈ (K : Set _) }
  have hM_vol : volume (macbeathRegion K 1 z) = volume M := by
    have himg : macbeathRegion K 1 z = (fun v => z + v) '' M := by
      ext y
      rw [mem_macbeathRegion_iff]
      constructor
      · rintro ⟨v, h1, h2, rfl⟩; exact ⟨v, ⟨h1, h2⟩, by simp⟩
      · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨v, h1, h2, by simp⟩
    have hpre : (fun v => z + v) '' M = (fun v => -z + v) ⁻¹' M := by
      ext y; constructor
      · rintro ⟨v, hv, rfl⟩; simpa using hv
      · intro hy; exact ⟨-z + y, hy, by abel_nf⟩
    rw [himg, hpre, MeasureTheory.measure_preimage_add]
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  set Llin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    L.toLinearEquiv.toLinearMap
  have hdet_ne : LinearMap.det Llin ≠ 0 := by
    have hmul : LinearMap.det Llin *
        LinearMap.det (L.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) = 1 := by
      rw [← LinearMap.det_comp]
      have : Llin.comp (L.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) = LinearMap.id := by
        ext u; simp [Llin]
      rw [this, LinearMap.det_id]
    exact left_ne_zero_of_mul_eq_one hmul
  have hvol_M_ge : ENNReal.ofReal |LinearMap.det Llin| *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≤ volume M := by
    have hL_img : L '' Metric.closedBall 0 1 = Llin '' Metric.closedBall 0 1 := rfl
    calc ENNReal.ofReal |LinearMap.det Llin| *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
        = volume (Llin '' Metric.closedBall 0 1) :=
            (Measure.addHaar_image_linearMap volume Llin _).symm
      _ = volume (L '' Metric.closedBall 0 1) := by rw [hL_img]
      _ ≤ volume M := measure_mono hL_sub
  have hpol_ge : ENNReal.ofReal ((Real.sqrt d)⁻¹ ^ d) *
      ENNReal.ofReal |LinearMap.det Llin|⁻¹ *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≤ volume (polarBody M) := by
    have hpol_smul : (Real.sqrt d)⁻¹ • polarBody (L '' Metric.closedBall 0 1) ⊆
        polarBody ((Real.sqrt d) • (L '' Metric.closedBall 0 1)) := by
      rintro _ ⟨η, hη, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc,
        inv_mul_cancel₀ hsd_pos.ne', one_mul]
      exact hη y hy
    have hsub : (Real.sqrt d)⁻¹ • polarBody (L '' Metric.closedBall 0 1) ⊆ polarBody M :=
      hpol_smul.trans (polarBody_anti hL_cov)
    calc ENNReal.ofReal ((Real.sqrt d)⁻¹ ^ d) *
          ENNReal.ofReal |LinearMap.det Llin|⁻¹ *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
        = ENNReal.ofReal ((Real.sqrt d)⁻¹ ^ d) *
            volume (polarBody (L '' Metric.closedBall 0 1)) := by
            rw [polarBody_linearEquiv_closedBall L, mul_assoc]
      _ = volume ((Real.sqrt d)⁻¹ • polarBody (L '' Metric.closedBall 0 1)) := by
            rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.2 hsd_pos.le),
              finrank_euclideanSpace_fin]
      _ ≤ volume (polarBody M) := measure_mono hsub
  rw [hM_vol]
  set ω := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hprod := mul_le_mul' hvol_M_ge hpol_ge
  have hcancel : ENNReal.ofReal |LinearMap.det Llin| *
      ENNReal.ofReal |LinearMap.det Llin|⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_inv_cancel₀ (abs_ne_zero.2 hdet_ne),
      ENNReal.ofReal_one]
  calc ENNReal.ofReal ((Real.sqrt d)⁻¹ ^ d) * ω ^ 2
      = (ENNReal.ofReal |LinearMap.det Llin| * ω) *
          (ENNReal.ofReal ((Real.sqrt d)⁻¹ ^ d) *
            ENNReal.ofReal |LinearMap.det Llin|⁻¹ * ω) := by
          have : (ENNReal.ofReal |LinearMap.det Llin| * ω) *
              (ENNReal.ofReal ((Real.sqrt d)⁻¹ ^ d) *
                ENNReal.ofReal |LinearMap.det Llin|⁻¹ * ω) =
              ENNReal.ofReal ((Real.sqrt d)⁻¹ ^ d) *
                (ENNReal.ofReal |LinearMap.det Llin| *
                  ENNReal.ofReal |LinearMap.det Llin|⁻¹) * (ω * ω) := by ring
          rw [this, hcancel, mul_one, sq]
    _ ≤ volume M * volume (polarBody M) := hprod

/-- Combined John–Mahler + bipolar + Rogers–Shephard inequality: for every `z ∈ int(K)`,
`d^{-d/2} ω_d^2 ≤ 4^d vol(M^1_K(z)) vol((K - z)°)`. -/
theorem volume_macbeathRegion_inv_le {d : ℕ} (hd : 1 ≤ d)
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ interior (K : Set _)) :
    ENNReal.ofReal ((Real.sqrt d)⁻¹ ^ d) *
        (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ 2 ≤
      ENNReal.ofReal ((4 : ℝ) ^ d) * volume (macbeathRegion K 1 z) *
        volume (polarBody ((fun k => k - z) '' (K : Set _))) := by
  set T : Set (EuclideanSpace ℝ (Fin d)) := (fun k => k - z) '' (K : Set _)
  have hT_conv : Convex ℝ T := by
    rintro _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, hk₂, rfl⟩ a b ha hb hab
    refine ⟨a • k₁ + b • k₂, K.convex hk₁ hk₂ ha hb hab, ?_⟩
    calc a • k₁ + b • k₂ - z = a • k₁ + b • k₂ - (a + b) • z := by rw [hab, one_smul]
      _ = a • (k₁ - z) + b • (k₂ - z) := by module
  have hT_comp : IsCompact T := K.isCompact.image (continuous_id.sub continuous_const)
  have h0T_int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior T := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
    refine mem_interior.2 ⟨Metric.ball 0 r, ?_, isOpen_ball, Metric.mem_ball_self hr⟩
    intro v hv
    refine ⟨z + v, hball ?_, by simp⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hv
  have hM_eq : { v | z + v ∈ (K : Set _) ∧ z - v ∈ (K : Set _) } = T ∩ Neg.neg ⁻¹' T := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_preimage, T, Set.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨z + v, h1, by simp⟩, ⟨z - v, h2, by abel_nf⟩⟩
    · rintro ⟨⟨k₁, hk₁, heq₁⟩, ⟨k₂, hk₂, heq₂⟩⟩
      have h1 : z + v = k₁ := by rw [← heq₁]; abel_nf
      have h2 : z - v = k₂ := by
        have hv : v = z - k₂ := by
          calc v = -(-v) := (neg_neg v).symm
            _ = -(k₂ - z) := by rw [heq₂]
            _ = z - k₂ := by abel_nf
        rw [hv]
        abel_nf
      exact ⟨h1 ▸ hk₁, h2 ▸ hk₂⟩
  have hpol_sub : polarBody { v | z + v ∈ (K : Set _) ∧ z - v ∈ (K : Set _) } ⊆
      polarBody T - polarBody T := by
    rw [hM_eq]
    exact polarBody_symm_subset_sub hT_conv hT_comp.isClosed h0T_int
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0T_int)
  obtain ⟨R, hR⟩ := hT_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hR_pos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hT_sub_R : T ⊆ Metric.closedBall 0 (max R 1) :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  have hA_comp : IsCompact (polarBody T) :=
    isCompact_polarBody (half_pos hr)
      ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball)
  have hA_pos : volume (polarBody T) ≠ 0 := by
    have hball_sub := closedBall_subset_polarBody hR_pos hT_sub_R
    have hpos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R 1)⁻¹) :=
      Metric.measure_closedBall_pos volume 0 (inv_pos.2 hR_pos)
    exact (lt_of_lt_of_le hpos (measure_mono hball_sub)).ne'
  have hRS := volume_sub_self_le (convex_polarBody T) hA_comp hA_pos
  have hJM := volume_macbeathRegion_mul_polar_ge hd hz
  calc ENNReal.ofReal ((Real.sqrt d)⁻¹ ^ d) *
        (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ 2
      ≤ volume (macbeathRegion K 1 z) *
          volume (polarBody { v | z + v ∈ (K : Set _) ∧ z - v ∈ (K : Set _) }) := hJM
    _ ≤ volume (macbeathRegion K 1 z) * volume (polarBody T - polarBody T) := by gcongr
    _ ≤ volume (macbeathRegion K 1 z) *
          (ENNReal.ofReal ((4 : ℝ) ^ d) * volume (polarBody T)) := by gcongr
    _ = ENNReal.ofReal ((4 : ℝ) ^ d) * volume (macbeathRegion K 1 z) *
          volume (polarBody T) := by ring

/-! ### Projective Jacobian Formula for `vol((K - z)°)` -/

/-- Exact projective change-of-variables formula: for a convex body `K` with `0, z ∈ int(K)`,
`vol((K - z)°) = ∫_{K°} (1 - ⟪η, z⟫)^{-(d+1)} dη`. -/
theorem volume_polarBody_translate {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (K : Set _))
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ interior (K : Set _)) :
    volume (polarBody ((fun k => k - z) '' (K : Set _))) =
      ∫⁻ η in polarBody (K : Set _),
        ENNReal.ofReal (((1 - inner ℝ η z)⁻¹) ^ (d + 1)) := by
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun η => (1 - inner ℝ η z)⁻¹ • η
  have hpos_den : ∀ η ∈ polarBody (K : Set _), 0 < 1 - inner ℝ η z := by
    intro η hη
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
    by_cases hη0 : η = 0
    · simp [hη0]
    · have hmem : z + ((r / 2) / ‖η‖) • η ∈ (K : Set _) := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg (half_pos hr).le (norm_nonneg η)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hη0)]
        linarith
      have h1 := hη _ hmem
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
      have hne : ‖η‖ ≠ 0 := norm_ne_zero_iff.2 hη0
      have hsimp : (r / 2) / ‖η‖ * ‖η‖ ^ 2 = (r / 2) * ‖η‖ := by field_simp [hne]
      rw [hsimp] at h1
      have hpos : 0 < (r / 2) * ‖η‖ := mul_pos (half_pos hr) (norm_pos_iff.2 hη0)
      linarith
  have hpos_inv_den : ∀ ξ ∈ polarBody ((fun k => k - z) '' (K : Set _)),
      0 < 1 + inner ℝ ξ z := by
    intro ξ hξ
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
    by_cases hξ0 : ξ = 0
    · simp [hξ0]
    · have hmemK : (((r / 2) / ‖ξ‖) • ξ) ∈ (K : Set _) := by
        apply hball
        rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_nonneg (half_pos hr).le (norm_nonneg ξ)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hξ0)]
        linarith
      have h1 := hξ ((((r / 2) / ‖ξ‖) • ξ) - z) ⟨_, hmemK, rfl⟩
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
      have hne : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ0
      have hsimp : (r / 2) / ‖ξ‖ * ‖ξ‖ ^ 2 = (r / 2) * ‖ξ‖ := by field_simp [hne]
      rw [hsimp] at h1
      have hpos : 0 < (r / 2) * ‖ξ‖ := mul_pos (half_pos hr) (norm_pos_iff.2 hξ0)
      linarith
  have himg : Φ '' polarBody (K : Set _) = polarBody ((fun k => k - z) '' (K : Set _)) := by
    ext ξ
    constructor
    · rintro ⟨η, hη, rfl⟩ _ ⟨k, hk, rfl⟩
      have hdpos := hpos_den η hη
      dsimp [Φ]
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right]
      calc (1 - inner ℝ η z)⁻¹ * (inner ℝ η k - inner ℝ η z)
          ≤ (1 - inner ℝ η z)⁻¹ * (1 - inner ℝ η z) := by gcongr; exact hη k hk
        _ = 1 := inv_mul_cancel₀ hdpos.ne'
    · intro hξ
      have hp := hpos_inv_den ξ hξ
      set η : EuclideanSpace ℝ (Fin d) := (1 + inner ℝ ξ z)⁻¹ • ξ
      have hη : η ∈ polarBody (K : Set _) := by
        intro k hk
        have h1 : inner ℝ ξ (k - z) ≤ 1 := hξ (k - z) ⟨k, hk, rfl⟩
        rw [inner_sub_right] at h1
        rw [inner_smul_left, RCLike.conj_to_real]
        calc (1 + inner ℝ ξ z)⁻¹ * inner ℝ ξ k
            ≤ (1 + inner ℝ ξ z)⁻¹ * (1 + inner ℝ ξ z) := by gcongr; linarith
          _ = 1 := inv_mul_cancel₀ hp.ne'
      have hden : 1 - inner ℝ η z = (1 + inner ℝ ξ z)⁻¹ := by
        dsimp [η]
        rw [inner_smul_left, RCLike.conj_to_real]
        field_simp [hp.ne']; ring
      refine ⟨η, hη, ?_⟩
      dsimp [Φ]
      rw [hden, inv_inv]
      dsimp [η]
      rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have hinj : Set.InjOn Φ (polarBody (K : Set _)) := by
    intro η₁ hη₁ η₂ hη₂ heq
    have h1 := hpos_den η₁ hη₁
    have h2 := hpos_den η₂ hη₂
    have hval (η : EuclideanSpace ℝ (Fin d)) (hpos : 0 < 1 - inner ℝ η z) :
        1 + inner ℝ (Φ η) z = (1 - inner ℝ η z)⁻¹ := by
      dsimp [Φ]
      rw [inner_smul_left, RCLike.conj_to_real]
      field_simp [hpos.ne']; ring
    have hden_eq : (1 - inner ℝ η₁ z)⁻¹ = (1 - inner ℝ η₂ z)⁻¹ := by
      rw [← hval η₁ h1, ← hval η₂ h2, heq]
    have hcancel := congrArg (fun v => (1 - inner ℝ η₁ z) • v) heq
    dsimp [Φ] at hcancel
    rw [smul_smul, mul_inv_cancel₀ h1.ne', one_smul, ← hden_eq,
      smul_smul, mul_inv_cancel₀ h1.ne', one_smul] at hcancel
    exact hcancel
  let f' : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun η =>
      (1 - inner ℝ η z)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        (((1 - inner ℝ η z)⁻¹ ^ 2) • innerSL ℝ z).smulRight η
  have hfderiv : ∀ η ∈ polarBody (K : Set _),
      HasFDerivWithinAt Φ (f' η) (polarBody (K : Set _)) η := by
    intro η hη
    have hdpos := hpos_den η hη
    have hlin : HasFDerivAt (fun w => 1 - inner ℝ w z) (-(innerSL ℝ z)) η := by
      have hinner : (fun w => inner ℝ w z) = (innerSL ℝ z : _ → ℝ) := by
        ext w; simp [innerSL_apply_apply, real_inner_comm]
      have h2 : HasFDerivAt (fun w => inner ℝ w z) (innerSL ℝ z) η := by
        rw [hinner]; exact (innerSL ℝ z).hasFDerivAt
      exact h2.const_sub 1
    have hinv : HasFDerivAt (fun w => (1 - inner ℝ w z)⁻¹)
        (((1 - inner ℝ η z)⁻¹ ^ 2) • innerSL ℝ z) η := by
      have hc := (hasFDerivAt_inv (𝕜 := ℝ) hdpos.ne').comp η hlin
      have hmap_eq : ((ContinuousLinearMap.toSpanSingleton ℝ
          (-((1 - inner ℝ η z) ^ 2)⁻¹) : ℝ →L[ℝ] ℝ)).comp (-(innerSL ℝ z)) =
          (((1 - inner ℝ η z)⁻¹ ^ 2) • innerSL ℝ z) := by
        ext h
        simp [inv_pow]
        ring
      rw [hmap_eq] at hc
      exact hc
    exact (hinv.smul (hasFDerivAt_id η)).hasFDerivWithinAt
  have hdet : ∀ η ∈ polarBody (K : Set _),
      LinearMap.det (f' η : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) =
        ((1 - inner ℝ η z)⁻¹) ^ (d + 1) := by
    intro η hη
    have hdpos := hpos_den η hη
    set g : ℝ := (1 - inner ℝ η z)⁻¹
    let X : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin d)) (g • η)
    let Y : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (innerSL ℝ z).toLinearMap
    have hfactor : (f' η : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) =
        g • (LinearMap.id + X.comp Y) := by
      apply LinearMap.ext
      intro h
      simp only [f', g, X, Y, ContinuousLinearMap.coe_coe, ContinuousLinearMap.toLinearMap_add,
        ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
        ContinuousLinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.id_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
        innerSL_apply_apply]
      rw [smul_add, smul_smul, smul_smul, sq]
      congr 1
      change (((1 - inner ℝ η z)⁻¹ * (1 - inner ℝ η z)⁻¹) * inner ℝ z h) • η = _
      congr 1
      ring
    rw [hfactor, LinearMap.det_smul, finrank_euclideanSpace_fin]
    have hcomm := LinearMap.det_one_add_comp_comm X Y
    have h1_eq : (1 : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) = LinearMap.id := rfl
    rw [← h1_eq, hcomm]
    have hYX : (1 + Y.comp X : ℝ →ₗ[ℝ] ℝ) = (1 + g * inner ℝ z η) • LinearMap.id := by
      ext
      simp [X, Y, inner_smul_right]
    rw [hYX, LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]
    have hval : 1 + g * inner ℝ z η = g := by
      rw [real_inner_comm η z]
      dsimp [g]
      field_simp [hdpos.ne']
      ring
    rw [hval, pow_succ]
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := volume) (f := Φ) (f' := f')
    (isClosed_polarBody (K : Set _)).measurableSet hfderiv hinj (fun _ => 1)
  rw [himg, setLIntegral_one] at hchg
  rw [hchg]
  refine setLIntegral_congr_fun
    (isClosed_polarBody (K : Set (EuclideanSpace ℝ (Fin d)))).measurableSet fun η hη => ?_
  have hdpos := hpos_den η hη
  rw [mul_one]
  change ENNReal.ofReal |LinearMap.det (f' η : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)| = _
  rw [hdet η hη, abs_of_pos (pow_pos (inv_pos.2 hdpos) _)]

end Papers.arxiv_2607_28885
