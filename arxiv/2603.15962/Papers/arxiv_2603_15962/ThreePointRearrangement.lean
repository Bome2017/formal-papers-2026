module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana Čolović, Xinyu Gao, "Boundedness of
   Bilinear Bessel Potentials", arXiv:2603.15962, https://arxiv.org/abs/2603.15962. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.CalderonNormability
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Function.SimpleFunc
public import Papers.arxiv_2603_15962.BesselLorentz

/-!
# Restricted Weak-Type Bounds and Dyadic Rearrangement Sequence Infrastructure

Restricted weak-type predicates, two-dimensional reciprocal exponent non-collinearity, simplex cone
algebra, dyadic Lorentz sequence norms, Schur-kernel bounds, and rearrangement level-set / Fatou
estimates supporting Section 5.2 ("Interior of the Fractional Index Plane") of Ana Čolović and
Xinyu Gao, *Notes on Bilinear Bessel Potentials* (`arXiv:2603.15962v1`):

1. **Bilinear restricted weak-type predicate and 2D non-collinearity**:
   `IsBilinearRestrictedWeakType`, its weak-Lorentz characterization via
   `eLorentzNorm_top_right_eq_distr`, and `AreThreePointsNoncollinear2D` (equivalent to
   `¬ Collinear ℝ` in `ℝ × ℝ`).
2. **Simplex cone algebra and dyadic Lorentz sequence bounds**:
   Cramer barycentric identities, strict interiority `1 < p, q < ∞` from non-collinearity
   (`three_point_cone_algebra`), dyadic Lorentz sequence equivalence (`dyadicSeqNorm`,
   `eLorentzNorm_le_dyadicSeqNorm`, `dyadicSeqNorm_le_eLorentzNorm`), discrete Hölder/Schur kernel
   bounds (`dyadicSeqNorm_mul_le`, `dyadicSeqNorm_kernel_le`), dyadic rearrangement slice
   domination (`ae_le_tsum_rearrangement_slices`), and Fatou lower semicontinuity
   (`eLorentzNorm_le_of_tendsto_ae`).

## Main declarations

* `Papers.arxiv_2603_15962.IsBilinearRestrictedWeakType`,
  `Papers.arxiv_2603_15962.isBilinearRestrictedWeakType_iff`,
  `Papers.arxiv_2603_15962.isBilinearRestrictedWeakType_iff_eLorentzNorm_top_right`.
* `Papers.arxiv_2603_15962.AreThreePointsNoncollinear2D`,
  `Papers.arxiv_2603_15962.areThreePointsNoncollinear2D_iff`,
  `Papers.arxiv_2603_15962.areThreePointsNoncollinear2D_iff_not_collinear`.
* `Papers.arxiv_2603_15962.three_point_cone_algebra`,
  `Papers.arxiv_2603_15962.dyadicSeqNorm`,
  `Papers.arxiv_2603_15962.dyadicSeqNorm_kernel_le`,
  `Papers.arxiv_2603_15962.ae_le_tsum_rearrangement_slices`,
  `Papers.arxiv_2603_15962.eLorentzNorm_le_of_tendsto_ae`.

## Source correspondence

* `arxiv-version_1_.tex` (`arXiv:2603.15962v1`):
  * Section 5.2, `\label{eq:rwk-3pts}`: `IsBilinearRestrictedWeakType`,
    `isBilinearRestrictedWeakType_iff_eLorentzNorm_top_right`.
  * Section 5.2, `\label{lem:convex-hull-surface}` (rearrangement and dyadic sequence core):
    `three_point_cone_algebra`, `dyadicSeqNorm_kernel_le`, `ae_le_tsum_rearrangement_slices`,
    `eLorentzNorm_le_of_tendsto_ae`.

## Formalization Notes

* Section 5.2, `\label{lem:convex-hull-surface}` (`arXiv:2603.15962v1`, lines 553–591) states only
  that the three endpoint triples `(p_k, q_k, r_k)` are non-collinear in `ℝ³`, omitting the
  hypothesis from Grafakos (*Modern Fourier Analysis*, 7.2.2) that all three 2D reciprocal
  coordinate-pair projections `(1 / p_k, 1 / q_k)`, `(1 / p_k, 1 / r_k)`, `(1 / q_k, 1 / r_k)` are
  non-collinear; see `README.md#formalization-notes`, `ThreePointInterp.lean`, and
  `ThreePointCounterexample.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15962

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

/-! ### Restricted Weak-Type Predicate and 2D Non-Collinearity -/

section RestrictedWeakType

/-- **Bilinear restricted weak-type `(p, q, r)` bound:**
an operator `T : (X₁ → ℝ) → (X₂ → ℝ) → Y → ℝ` is of restricted weak type `(p, q, r)` with
constant `C > 0` if for all measurable sets `A ⊆ X₁`, `B ⊆ X₂` of finite measure and every
`lam > 0`, `lam * ν {y | lam < ‖T(1_A, 1_B)(y)‖}^{1/r} ≤ C * μ₁(A)^{1/p} * μ₂(B)^{1/q}`. -/
def IsBilinearRestrictedWeakType {X₁ X₂ Y : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MeasurableSpace Y] (μ₁ : Measure X₁) (μ₂ : Measure X₂) (ν : Measure Y)
    (T : (X₁ → ℝ) → (X₂ → ℝ) → Y → ℝ) (p q r : ℝ≥0∞) (C : ℝ) : Prop :=
  0 < C ∧ ∀ (A : Set X₁) (B : Set X₂),
    MeasurableSet A → μ₁ A < ∞ → MeasurableSet B → μ₂ B < ∞ →
    ∀ lam : ℝ, 0 < lam →
      ENNReal.ofReal lam * ν {y | ENNReal.ofReal lam < ‖T (A.indicator 1) (B.indicator 1) y‖ₑ} ^
        (r⁻¹).toReal ≤
        ENNReal.ofReal C * μ₁ A ^ (p⁻¹).toReal * μ₂ B ^ (q⁻¹).toReal

@[simp, grind =]
theorem isBilinearRestrictedWeakType_iff {X₁ X₂ Y : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] [MeasurableSpace Y] (μ₁ : Measure X₁) (μ₂ : Measure X₂) (ν : Measure Y)
    (T : (X₁ → ℝ) → (X₂ → ℝ) → Y → ℝ) (p q r : ℝ≥0∞) (C : ℝ) :
    IsBilinearRestrictedWeakType μ₁ μ₂ ν T p q r C ↔
      0 < C ∧ ∀ (A : Set X₁) (B : Set X₂),
        MeasurableSet A → μ₁ A < ∞ → MeasurableSet B → μ₂ B < ∞ →
        ∀ lam : ℝ, 0 < lam →
          ENNReal.ofReal lam *
              ν {y | ENNReal.ofReal lam < ‖T (A.indicator 1) (B.indicator 1) y‖ₑ} ^
                (r⁻¹).toReal ≤
            ENNReal.ofReal C * μ₁ A ^ (p⁻¹).toReal * μ₂ B ^ (q⁻¹).toReal := by rfl

/-- **Weak-Lorentz characterization of `IsBilinearRestrictedWeakType` (`0 < r < ∞`):**
`T` is of restricted weak type `(p, q, r)` with constant `C` if and only if `0 < C` and
`eLorentzNorm (T (A.indicator 1) (B.indicator 1)) r ∞ ν ≤ ofReal C * μ₁ A ^ (1/p) * μ₂ B ^ (1/q)`
for all measurable finite-measure sets `A, B`. -/
theorem isBilinearRestrictedWeakType_iff_eLorentzNorm_top_right {X₁ X₂ Y : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) (ν : Measure Y)
    (T : (X₁ → ℝ) → (X₂ → ℝ) → Y → ℝ) {p q r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ∞) (C : ℝ) :
    IsBilinearRestrictedWeakType μ₁ μ₂ ν T p q r C ↔
      0 < C ∧ ∀ (A : Set X₁) (B : Set X₂),
        MeasurableSet A → μ₁ A < ∞ → MeasurableSet B → μ₂ B < ∞ →
        eLorentzNorm (T (A.indicator 1) (B.indicator 1)) r ∞ ν ≤
          ENNReal.ofReal C * μ₁ A ^ (p⁻¹).toReal * μ₂ B ^ (q⁻¹).toReal := by
  rw [isBilinearRestrictedWeakType_iff]
  refine and_congr_right fun _ ↦ forall₄_congr fun A B _ _ ↦ forall₂_congr fun _ _ ↦ ?_
  rw [eLorentzNorm_top_right_eq_distr _ hr0 hrtop ν, iSup₂_le_iff]
  rfl

/-- **Non-collinearity of three points in `ℝ × ℝ`:**
`P₀, P₁, P₂` are non-collinear iff the 2D signed area determinant of `P₁ - P₀` and `P₂ - P₀` is
nonzero. -/
def AreThreePointsNoncollinear2D (P₀ P₁ P₂ : ℝ × ℝ) : Prop :=
  (P₁.1 - P₀.1) * (P₂.2 - P₀.2) - (P₂.1 - P₀.1) * (P₁.2 - P₀.2) ≠ 0

@[simp, grind =]
theorem areThreePointsNoncollinear2D_iff (P₀ P₁ P₂ : ℝ × ℝ) :
    AreThreePointsNoncollinear2D P₀ P₁ P₂ ↔
      (P₁.1 - P₀.1) * (P₂.2 - P₀.2) - (P₂.1 - P₀.1) * (P₁.2 - P₀.2) ≠ 0 := by rfl

/-- `AreThreePointsNoncollinear2D P₀ P₁ P₂` is equivalent to `¬ Collinear ℝ {P₀, P₁, P₂}`. -/
theorem areThreePointsNoncollinear2D_iff_not_collinear (P₀ P₁ P₂ : ℝ × ℝ) :
    AreThreePointsNoncollinear2D P₀ P₁ P₂ ↔ ¬ Collinear ℝ ({P₀, P₁, P₂} : Set (ℝ × ℝ)) := by
  rw [areThreePointsNoncollinear2D_iff, collinear_iff_of_mem (mem_insert P₀ _)]
  constructor
  · rintro hdet ⟨v, hv⟩
    obtain ⟨r₁, hr₁⟩ := hv P₁ (mem_insert_of_mem _ (mem_insert P₁ _))
    obtain ⟨r₂, hr₂⟩ := hv P₂ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton P₂)))
    have h11 : P₁.1 - P₀.1 = r₁ * v.1 :=
      sub_eq_iff_eq_add.mpr (by simpa using congr_arg Prod.fst hr₁)
    have h12 : P₁.2 - P₀.2 = r₁ * v.2 :=
      sub_eq_iff_eq_add.mpr (by simpa using congr_arg Prod.snd hr₁)
    have h21 : P₂.1 - P₀.1 = r₂ * v.1 :=
      sub_eq_iff_eq_add.mpr (by simpa using congr_arg Prod.fst hr₂)
    have h22 : P₂.2 - P₀.2 = r₂ * v.2 :=
      sub_eq_iff_eq_add.mpr (by simpa using congr_arg Prod.snd hr₂)
    exact hdet (by rw [h11, h12, h21, h22]; ring)
  · intro hncol hdet
    apply hncol
    by_cases hv1 : P₁ = P₀
    · refine ⟨P₂ - P₀, fun p hp ↦ ?_⟩
      rcases hp with rfl | rfl | hp2
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hv1]⟩
      · rw [mem_singleton_iff] at hp2; exact ⟨1, by simp [hp2]⟩
    · refine ⟨P₁ - P₀, fun p hp ↦ ?_⟩
      rcases hp with rfl | rfl | hp2
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · rw [mem_singleton_iff] at hp2; subst p
        by_cases hx : P₁.1 - P₀.1 ≠ 0
        · refine ⟨(P₂.1 - P₀.1) / (P₁.1 - P₀.1), Prod.ext ?_ ?_⟩
          · simp [vadd_eq_add, div_mul_cancel₀ _ hx]
          · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
            have hmul : (P₂.1 - P₀.1) * (P₁.2 - P₀.2) = (P₁.1 - P₀.1) * (P₂.2 - P₀.2) := by
              linarith
            rw [div_mul_eq_mul_div, hmul, mul_div_cancel_left₀ _ hx, sub_add_cancel]
        · push Not at hx
          have hy : P₁.2 - P₀.2 ≠ 0 := fun hy0 ↦ hv1 (Prod.ext (sub_eq_zero.mp hx)
            (sub_eq_zero.mp hy0))
          have hx2 : P₂.1 - P₀.1 = 0 := by
            rw [hx, zero_mul, zero_sub, neg_eq_zero] at hdet
            exact (mul_eq_zero.mp hdet).resolve_right hy
          refine ⟨(P₂.2 - P₀.2) / (P₁.2 - P₀.2), Prod.ext ?_ ?_⟩
          · simp [vadd_eq_add, sub_eq_zero.mp hx, sub_eq_zero.mp hx2]
          · simp [vadd_eq_add, div_mul_cancel₀ _ hy]

end RestrictedWeakType

/-! ### Three-Point Bilinear Lorentz Interpolation -/

section ThreePointInterpolation

private lemma cramer_barycentric {a0 a1 a2 b0 b1 b2 g0 g1 g2 t0 t1 t2 a b g D ζ₁ ζ₂ : ℝ}
    (ht : t0 + t1 + t2 = 1)
    (ha : a = t0 * a0 + t1 * a1 + t2 * a2)
    (hb : b = t0 * b0 + t1 * b1 + t2 * b2)
    (hg : g = t0 * g0 + t1 * g1 + t2 * g2)
    (hD_def : D = (a1 - a0) * (b2 - b0) - (a2 - a0) * (b1 - b0)) (hD : D ≠ 0)
    (hζ₁ : ζ₁ = ((g1 - g0) * (b2 - b0) - (g2 - g0) * (b1 - b0)) / D)
    (hζ₂ : ζ₂ = ((a1 - a0) * (g2 - g0) - (a2 - a0) * (g1 - g0)) / D) :
    g0 - g = (a0 - a) * ζ₁ + (b0 - b) * ζ₂ ∧
    g1 - g = (a1 - a) * ζ₁ + (b1 - b) * ζ₂ ∧
    g2 - g = (a2 - a) * ζ₁ + (b2 - b) * ζ₂ := by
  have hζ₁D : ζ₁ * D = (g1 - g0) * (b2 - b0) - (g2 - g0) * (b1 - b0) := by
    rw [hζ₁, div_mul_cancel₀ _ hD]
  have hζ₂D : ζ₂ * D = (a1 - a0) * (g2 - g0) - (a2 - a0) * (g1 - g0) := by
    rw [hζ₂, div_mul_cancel₀ _ hD]
  have hu1 : (a1 - a0) * ζ₁ + (b1 - b0) * ζ₂ = g1 - g0 := by
    apply mul_right_cancel₀ hD
    calc ((a1 - a0) * ζ₁ + (b1 - b0) * ζ₂) * D
        = (a1 - a0) * (ζ₁ * D) + (b1 - b0) * (ζ₂ * D) := by ring
      _ = (g1 - g0) * D := by rw [hζ₁D, hζ₂D, hD_def]; ring
  have hu2 : (a2 - a0) * ζ₁ + (b2 - b0) * ζ₂ = g2 - g0 := by
    apply mul_right_cancel₀ hD
    calc ((a2 - a0) * ζ₁ + (b2 - b0) * ζ₂) * D
        = (a2 - a0) * (ζ₁ * D) + (b2 - b0) * (ζ₂ * D) := by ring
      _ = (g2 - g0) * D := by rw [hζ₁D, hζ₂D, hD_def]; ring
  have hv0 : g0 - g = (a0 - a) * ζ₁ + (b0 - b) * ζ₂ := by
    have ha' : a0 - a = -t1 * (a1 - a0) - t2 * (a2 - a0) := by
      calc a0 - a = (t0 + t1 + t2) * a0 - (t0 * a0 + t1 * a1 + t2 * a2) := by rw [ht, one_mul, ha]
        _ = -t1 * (a1 - a0) - t2 * (a2 - a0) := by ring
    have hb' : b0 - b = -t1 * (b1 - b0) - t2 * (b2 - b0) := by
      calc b0 - b = (t0 + t1 + t2) * b0 - (t0 * b0 + t1 * b1 + t2 * b2) := by rw [ht, one_mul, hb]
        _ = -t1 * (b1 - b0) - t2 * (b2 - b0) := by ring
    have hg' : g0 - g = -t1 * (g1 - g0) - t2 * (g2 - g0) := by
      calc g0 - g = (t0 + t1 + t2) * g0 - (t0 * g0 + t1 * g1 + t2 * g2) := by rw [ht, one_mul, hg]
        _ = -t1 * (g1 - g0) - t2 * (g2 - g0) := by ring
    rw [hg', ← hu1, ← hu2, ha', hb']; ring
  refine ⟨hv0, ?_, ?_⟩
  · calc g1 - g = (g0 - g) + (g1 - g0) := by ring
      _ = ((a0 - a) * ζ₁ + (b0 - b) * ζ₂) + ((a1 - a0) * ζ₁ + (b1 - b0) * ζ₂) := by rw [hv0, hu1]
      _ = (a1 - a) * ζ₁ + (b1 - b) * ζ₂ := by ring
  · calc g2 - g = (g0 - g) + (g2 - g0) := by ring
      _ = ((a0 - a) * ζ₁ + (b0 - b) * ζ₂) + ((a2 - a0) * ζ₁ + (b2 - b0) * ζ₂) := by rw [hv0, hu2]
      _ = (a2 - a) * ζ₁ + (b2 - b) * ζ₂ := by ring

private lemma barycentric_pos_lt_one {x0 x1 x2 t0 t1 t2 x : ℝ}
    (h0 : 0 ≤ x0 ∧ x0 ≤ 1) (h1 : 0 ≤ x1 ∧ x1 ≤ 1) (h2 : 0 ≤ x2 ∧ x2 ≤ 1)
    (ht0 : 0 < t0) (ht1 : 0 < t1) (ht2 : 0 < t2) (ht : t0 + t1 + t2 = 1)
    (hx : x = t0 * x0 + t1 * x1 + t2 * x2)
    (hne : ¬ (x0 = x1 ∧ x1 = x2)) : 0 < x ∧ x < 1 := by
  have hnonneg0 : 0 ≤ t0 * x0 := mul_nonneg ht0.le h0.1
  have hnonneg1 : 0 ≤ t1 * x1 := mul_nonneg ht1.le h1.1
  have hnonneg2 : 0 ≤ t2 * x2 := mul_nonneg ht2.le h2.1
  have hle0 : t0 * x0 ≤ t0 := mul_le_of_le_one_right ht0.le h0.2
  have hle1 : t1 * x1 ≤ t1 := mul_le_of_le_one_right ht1.le h1.2
  have hle2 : t2 * x2 ≤ t2 := mul_le_of_le_one_right ht2.le h2.2
  constructor
  · by_contra hle; push Not at hle
    have hx0 : x0 = 0 := (mul_eq_zero.mp (by linarith : t0 * x0 = 0)).resolve_left ht0.ne'
    have hx1 : x1 = 0 := (mul_eq_zero.mp (by linarith : t1 * x1 = 0)).resolve_left ht1.ne'
    have hx2 : x2 = 0 := (mul_eq_zero.mp (by linarith : t2 * x2 = 0)).resolve_left ht2.ne'
    exact hne ⟨hx0.trans hx1.symm, hx1.trans hx2.symm⟩
  · by_contra hge; push Not at hge
    have hx0 : x0 = 1 :=
      (sub_eq_zero.mp
        ((mul_eq_zero.mp (by linarith : t0 * (1 - x0) = 0)).resolve_left ht0.ne')).symm
    have hx1 : x1 = 1 :=
      (sub_eq_zero.mp
        ((mul_eq_zero.mp (by linarith : t1 * (1 - x1) = 0)).resolve_left ht1.ne')).symm
    have hx2 : x2 = 1 :=
      (sub_eq_zero.mp
        ((mul_eq_zero.mp (by linarith : t2 * (1 - x2) = 0)).resolve_left ht2.ne')).symm
    exact hne ⟨hx0.trans hx1.symm, hx1.trans hx2.symm⟩

/-- Universal quantification on `Fin 3` from cases `0, 1, 2`. -/
theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ k : Fin 3, P k := by
  rintro ⟨_ | _ | _ | k, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

/-- **Simplex cone separation and Cramer barycentric identities** for non-collinear 2D reciprocal
exponent projections. -/
theorem three_point_cone_algebra {a_k b_k c_k θ : Fin 3 → ℝ} {a b c : ℝ}
    (ha_k : ∀ k, 0 ≤ a_k k ∧ a_k k ≤ 1) (hb_k : ∀ k, 0 ≤ b_k k ∧ b_k k ≤ 1)
    (hθ_pos : ∀ k, 0 < θ k) (hθ_sum : θ 0 + θ 1 + θ 2 = 1)
    (ha : a = ∑ k : Fin 3, θ k * a_k k)
    (hb : b = ∑ k : Fin 3, θ k * b_k k)
    (hc : c = ∑ k : Fin 3, θ k * c_k k)
    (hnc_pq : AreThreePointsNoncollinear2D (a_k 0, b_k 0) (a_k 1, b_k 1) (a_k 2, b_k 2))
    (hnc_pr : AreThreePointsNoncollinear2D (a_k 0, c_k 0) (a_k 1, c_k 1) (a_k 2, c_k 2))
    (hnc_qr : AreThreePointsNoncollinear2D (b_k 0, c_k 0) (b_k 1, c_k 1) (b_k 2, c_k 2)) :
    (0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1) ∧
    ∃ (δ ξ₁ ξ₂ : ℝ), 0 < δ ∧ ξ₁ ≠ 0 ∧ ξ₂ ≠ 0 ∧
      (∀ k : Fin 3, c_k k - c = (a_k k - a) * ξ₁ + (b_k k - b) * ξ₂) ∧
      (∀ w₁ w₂ : ℝ, ∃ k : Fin 3, (a_k k - a) * w₁ + (b_k k - b) * w₂ ≤ -δ * (|w₁| + |w₂|)) ∧
      (∀ γ_k : Fin 3 → ℝ, ∃ ζ₁ ζ₂ : ℝ, ∀ k : Fin 3,
        γ_k k - ∑ i : Fin 3, θ i * γ_k i = (a_k k - a) * ζ₁ + (b_k k - b) * ζ₂) := by
  rw [Fin.sum_univ_three] at ha hb hc
  rw [areThreePointsNoncollinear2D_iff] at hnc_pq hnc_pr hnc_qr
  dsimp only at hnc_pq hnc_pr hnc_qr
  have hθ0 := hθ_pos 0; have hθ1 := hθ_pos 1; have hθ2 := hθ_pos 2
  have ha_bounds := barycentric_pos_lt_one (ha_k 0) (ha_k 1) (ha_k 2) hθ0 hθ1 hθ2 hθ_sum ha
    fun ⟨h01, h12⟩ ↦ hnc_pq (by rw [h01, h12]; ring)
  have hb_bounds := barycentric_pos_lt_one (hb_k 0) (hb_k 1) (hb_k 2) hθ0 hθ1 hθ2 hθ_sum hb
    fun ⟨h01, h12⟩ ↦ hnc_pq (by rw [h01, h12]; ring)
  set D : ℝ := (a_k 1 - a_k 0) * (b_k 2 - b_k 0) - (a_k 2 - a_k 0) * (b_k 1 - b_k 0) with hD_def
  have hD : D ≠ 0 := hnc_pq
  set ξ₁ : ℝ := ((c_k 1 - c_k 0) * (b_k 2 - b_k 0) - (c_k 2 - c_k 0) * (b_k 1 - b_k 0)) / D
    with hξ₁_def
  set ξ₂ : ℝ := ((a_k 1 - a_k 0) * (c_k 2 - c_k 0) - (a_k 2 - a_k 0) * (c_k 1 - c_k 0)) / D
    with hξ₂_def
  have hξ₁ : ξ₁ ≠ 0 := div_ne_zero (fun h0 ↦ hnc_qr (by linarith)) hD
  have hξ₂ : ξ₂ ≠ 0 := div_ne_zero hnc_pr hD
  have hc_eq := cramer_barycentric hθ_sum ha hb hc hD_def hD hξ₁_def hξ₂_def
  set θ_min : ℝ := min (θ 0) (min (θ 1) (θ 2))
  have hθ_min_pos : 0 < θ_min := lt_min hθ0 (lt_min hθ1 hθ2)
  set U : ℝ := |a_k 1 - a_k 0| + |b_k 1 - b_k 0| + |a_k 2 - a_k 0| + |b_k 2 - b_k 0| with hU_def
  set K : ℝ := 2 * U / θ_min + 1 with hK_def
  have hK_pos : 0 < K := by positivity
  refine ⟨⟨ha_bounds.1, ha_bounds.2, hb_bounds.1, hb_bounds.2⟩, |D| / K, ξ₁, ξ₂,
    div_pos (abs_pos.mpr hD) hK_pos, hξ₁, hξ₂,
    fin3_forall (P := fun k ↦ c_k k - c = (a_k k - a) * ξ₁ + (b_k k - b) * ξ₂)
      hc_eq.1 hc_eq.2.1 hc_eq.2.2, ?_, fun γ_k ↦ ?_⟩
  · intro w₁ w₂
    set L0 : ℝ := (a_k 0 - a) * w₁ + (b_k 0 - b) * w₂ with hL0_def
    set L1 : ℝ := (a_k 1 - a) * w₁ + (b_k 1 - b) * w₂ with hL1_def
    set L2 : ℝ := (a_k 2 - a) * w₁ + (b_k 2 - b) * w₂ with hL2_def
    set M : ℝ := min L0 (min L1 L2)
    set B : ℝ := -M with hB_def
    have hL_sum : θ 0 * L0 + θ 1 * L1 + θ 2 * L2 = 0 := by
      rw [hL0_def, hL1_def, hL2_def]
      have h1 : θ 0 * (a_k 0 - a) + θ 1 * (a_k 1 - a) + θ 2 * (a_k 2 - a) = 0 := by
        calc θ 0 * (a_k 0 - a) + θ 1 * (a_k 1 - a) + θ 2 * (a_k 2 - a)
            = (θ 0 * a_k 0 + θ 1 * a_k 1 + θ 2 * a_k 2) - (θ 0 + θ 1 + θ 2) * a := by ring
          _ = 0 := by rw [← ha, hθ_sum, one_mul, sub_self]
      have h2 : θ 0 * (b_k 0 - b) + θ 1 * (b_k 1 - b) + θ 2 * (b_k 2 - b) = 0 := by
        calc θ 0 * (b_k 0 - b) + θ 1 * (b_k 1 - b) + θ 2 * (b_k 2 - b)
            = (θ 0 * b_k 0 + θ 1 * b_k 1 + θ 2 * b_k 2) - (θ 0 + θ 1 + θ 2) * b := by ring
          _ = 0 := by rw [← hb, hθ_sum, one_mul, sub_self]
      calc θ 0 * ((a_k 0 - a) * w₁ + (b_k 0 - b) * w₂) +
            θ 1 * ((a_k 1 - a) * w₁ + (b_k 1 - b) * w₂) +
            θ 2 * ((a_k 2 - a) * w₁ + (b_k 2 - b) * w₂)
          = (θ 0 * (a_k 0 - a) + θ 1 * (a_k 1 - a) + θ 2 * (a_k 2 - a)) * w₁ +
              (θ 0 * (b_k 0 - b) + θ 1 * (b_k 1 - b) + θ 2 * (b_k 2 - b)) * w₂ := by ring
        _ = 0 := by rw [h1, h2, zero_mul, zero_mul, add_zero]
    have hM0 : M ≤ L0 := min_le_left _ _
    have hM1 : M ≤ L1 := (min_le_right _ _).trans (min_le_left _ _)
    have hM2 : M ≤ L2 := (min_le_right _ _).trans (min_le_right _ _)
    have hB_nonneg : 0 ≤ B := by
      have hle_M : (θ 0 + θ 1 + θ 2) * M ≤ θ 0 * L0 + θ 1 * L1 + θ 2 * L2 := by
        rw [add_mul, add_mul]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hM0 hθ0.le)
          (mul_le_mul_of_nonneg_left hM1 hθ1.le)) (mul_le_mul_of_nonneg_left hM2 hθ2.le)
      rw [hθ_sum, one_mul, hL_sum] at hle_M
      linarith
    have hθ0_ge : θ_min ≤ θ 0 := min_le_left _ _
    have hθ1_ge : θ_min ≤ θ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hθ2_ge : θ_min ≤ θ 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hθ_min_lt1 : θ_min < 1 := by linarith
    have hB_div : B ≤ B / θ_min := le_div_self hB_nonneg hθ_min_pos hθ_min_lt1.le
    have hsum_B : θ 0 * (L0 + B) + θ 1 * (L1 + B) + θ 2 * (L2 + B) = B := by
      calc θ 0 * (L0 + B) + θ 1 * (L1 + B) + θ 2 * (L2 + B)
          = (θ 0 * L0 + θ 1 * L1 + θ 2 * L2) + (θ 0 + θ 1 + θ 2) * B := by ring
        _ = B := by rw [hL_sum, hθ_sum, zero_add, one_mul]
    have hL0_pos : 0 ≤ L0 + B := by linarith
    have hL1_pos : 0 ≤ L1 + B := by linarith
    have hL2_pos : 0 ≤ L2 + B := by linarith
    have hL0_abs : |L0| ≤ B / θ_min := abs_le.mpr ⟨by linarith, (le_div_iff₀ hθ_min_pos).mpr
      (by
        have h1 : θ_min * L0 ≤ θ_min * (L0 + B) :=
          mul_le_mul_of_nonneg_left (by linarith) hθ_min_pos.le
        have h2 : θ_min * (L0 + B) ≤ θ 0 * (L0 + B) := mul_le_mul_of_nonneg_right hθ0_ge hL0_pos
        linarith [mul_nonneg hθ1.le hL1_pos, mul_nonneg hθ2.le hL2_pos])⟩
    have hL1_abs : |L1| ≤ B / θ_min := abs_le.mpr ⟨by linarith, (le_div_iff₀ hθ_min_pos).mpr
      (by
        have h1 : θ_min * L1 ≤ θ_min * (L1 + B) :=
          mul_le_mul_of_nonneg_left (by linarith) hθ_min_pos.le
        have h2 : θ_min * (L1 + B) ≤ θ 1 * (L1 + B) := mul_le_mul_of_nonneg_right hθ1_ge hL1_pos
        linarith [mul_nonneg hθ0.le hL0_pos, mul_nonneg hθ2.le hL2_pos])⟩
    have hL2_abs : |L2| ≤ B / θ_min := abs_le.mpr ⟨by linarith, (le_div_iff₀ hθ_min_pos).mpr
      (by
        have h1 : θ_min * L2 ≤ θ_min * (L2 + B) :=
          mul_le_mul_of_nonneg_left (by linarith) hθ_min_pos.le
        have h2 : θ_min * (L2 + B) ≤ θ 2 * (L2 + B) := mul_le_mul_of_nonneg_right hθ2_ge hL2_pos
        linarith [mul_nonneg hθ0.le hL0_pos, mul_nonneg hθ1.le hL1_pos])⟩
    have hDw1 : D * w₁ = (L1 - L0) * (b_k 2 - b_k 0) - (L2 - L0) * (b_k 1 - b_k 0) := by
      rw [hD_def, hL0_def, hL1_def, hL2_def]; ring
    have hDw2 : D * w₂ = (a_k 1 - a_k 0) * (L2 - L0) - (a_k 2 - a_k 0) * (L1 - L0) := by
      rw [hD_def, hL0_def, hL1_def, hL2_def]; ring
    have habs1 : |D| * |w₁| ≤ (2 * (|b_k 2 - b_k 0| + |b_k 1 - b_k 0|)) * (B / θ_min) := by
      calc |D| * |w₁| = |D * w₁| := (abs_mul D w₁).symm
        _ ≤ |(L1 - L0) * (b_k 2 - b_k 0)| + |(L2 - L0) * (b_k 1 - b_k 0)| := by
            rw [hDw1]; exact abs_sub _ _
        _ = |L1 - L0| * |b_k 2 - b_k 0| + |L2 - L0| * |b_k 1 - b_k 0| := by rw [abs_mul, abs_mul]
        _ ≤ (|L1| + |L0|) * |b_k 2 - b_k 0| + (|L2| + |L0|) * |b_k 1 - b_k 0| := by
            gcongr <;> exact abs_sub _ _
        _ ≤ (2 * (|b_k 2 - b_k 0| + |b_k 1 - b_k 0|)) * (B / θ_min) := by
            have hsum_L10 : |L1| + |L0| ≤ 2 * (B / θ_min) := by linarith
            have hsum_L20 : |L2| + |L0| ≤ 2 * (B / θ_min) := by linarith
            calc (|L1| + |L0|) * |b_k 2 - b_k 0| + (|L2| + |L0|) * |b_k 1 - b_k 0|
                ≤ (2 * (B / θ_min)) * |b_k 2 - b_k 0| + (2 * (B / θ_min)) * |b_k 1 - b_k 0| := by
                  gcongr
              _ = (2 * (|b_k 2 - b_k 0| + |b_k 1 - b_k 0|)) * (B / θ_min) := by ring
    have habs2 : |D| * |w₂| ≤ (2 * (|a_k 1 - a_k 0| + |a_k 2 - a_k 0|)) * (B / θ_min) := by
      calc |D| * |w₂| = |D * w₂| := (abs_mul D w₂).symm
        _ ≤ |(a_k 1 - a_k 0) * (L2 - L0)| + |(a_k 2 - a_k 0) * (L1 - L0)| := by
            rw [hDw2]; exact abs_sub _ _
        _ = |a_k 1 - a_k 0| * |L2 - L0| + |a_k 2 - a_k 0| * |L1 - L0| := by rw [abs_mul, abs_mul]
        _ ≤ |a_k 1 - a_k 0| * (|L2| + |L0|) + |a_k 2 - a_k 0| * (|L1| + |L0|) := by
            gcongr <;> exact abs_sub _ _
        _ ≤ (2 * (|a_k 1 - a_k 0| + |a_k 2 - a_k 0|)) * (B / θ_min) := by
            have hsum_L20 : |L2| + |L0| ≤ 2 * (B / θ_min) := by linarith
            have hsum_L10 : |L1| + |L0| ≤ 2 * (B / θ_min) := by linarith
            calc |a_k 1 - a_k 0| * (|L2| + |L0|) + |a_k 2 - a_k 0| * (|L1| + |L0|)
                ≤ |a_k 1 - a_k 0| * (2 * (B / θ_min)) + |a_k 2 - a_k 0| * (2 * (B / θ_min)) := by
                  gcongr
              _ = (2 * (|a_k 1 - a_k 0| + |a_k 2 - a_k 0|)) * (B / θ_min) := by ring
    have hsum_abs : |D| * (|w₁| + |w₂|) ≤ K * B := by
      have hU : 2 * (|b_k 2 - b_k 0| + |b_k 1 - b_k 0|) * (B / θ_min) +
          2 * (|a_k 1 - a_k 0| + |a_k 2 - a_k 0|) * (B / θ_min) = (2 * U / θ_min) * B := by
        rw [hU_def]; ring
      rw [hK_def]; linarith
    have hM_le : M ≤ -(|D| / K) * (|w₁| + |w₂|) := by
      have : |D| / K * (|w₁| + |w₂|) ≤ B := by
        rwa [div_mul_eq_mul_div, div_le_iff₀ hK_pos, mul_comm B K]
      linarith
    rcases min_choice L0 (min L1 L2) with h0 | h12
    · exact ⟨0, by rw [← hL0_def, ← h0]; exact hM_le⟩
    · rcases min_choice L1 L2 with h1 | h2
      · exact ⟨1, by rw [← hL1_def, ← h1, ← h12]; exact hM_le⟩
      · exact ⟨2, by rw [← hL2_def, ← h2, ← h12]; exact hM_le⟩
  · set g_bar := θ 0 * γ_k 0 + θ 1 * γ_k 1 + θ 2 * γ_k 2 with hg_def
    set ζ₁ := ((γ_k 1 - γ_k 0) * (b_k 2 - b_k 0) - (γ_k 2 - γ_k 0) * (b_k 1 - b_k 0)) / D
      with hζ₁_def
    set ζ₂ := ((a_k 1 - a_k 0) * (γ_k 2 - γ_k 0) - (a_k 2 - a_k 0) * (γ_k 1 - γ_k 0)) / D
      with hζ₂_def
    have hg_eq := cramer_barycentric hθ_sum ha hb hg_def hD_def hD hζ₁_def hζ₂_def
    refine ⟨ζ₁, ζ₂, fun k ↦ ?_⟩
    rw [Fin.sum_univ_three, ← hg_def]
    exact fin3_forall (P := fun k ↦ γ_k k - g_bar = (a_k k - a) * ζ₁ + (b_k k - b) * ζ₂)
      hg_eq.1 hg_eq.2.1 hg_eq.2.2 k

/-- Uniform geometric bound for `∑_{j ∈ ℤ} 2^{-η |j - x₀|}` (`η > 0`). -/
theorem tsum_two_rpow_neg_abs_sub_le {η : ℝ} (hη : 0 < η) (x₀ : ℝ) :
    let B := ENNReal.ofReal ((2 : ℝ) ^ η) * (2 * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-η)))⁻¹)
    B ≠ 0 ∧ B ≠ ∞ ∧
      (∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-η * |(j : ℝ) - x₀|))) ≤ B := by
  intro B
  set r : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-η))
  have hr_lt : r < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hη)
  have hsub_pos : 0 < 1 - r := tsub_pos_of_lt hr_lt
  have hinv_ne_top : (1 - r)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hsub_pos.ne'
  have hinv_ne_zero : (1 - r)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  have hc_pos : 0 < ENNReal.ofReal ((2 : ℝ) ^ η) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos η)
  refine ⟨mul_ne_zero hc_pos.ne' (mul_ne_zero two_ne_zero hinv_ne_zero),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hinv_ne_top),
    ?_⟩
  set m₀ : ℤ := ⌊x₀⌋
  have hm₀_le : (m₀ : ℝ) ≤ x₀ := Int.floor_le x₀
  have hx₀_lt : x₀ < (m₀ : ℝ) + 1 := Int.lt_floor_add_one x₀
  rw [← (Equiv.addRight m₀).tsum_eq]
  have hterm : ∀ n : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-η * |((n + m₀ : ℤ) : ℝ) - x₀|)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ η) * r ^ n.natAbs := fun n ↦ by
    have habs : (n.natAbs : ℝ) - 1 ≤ |((n + m₀ : ℤ) : ℝ) - x₀| := by
      have h1 : (n.natAbs : ℝ) = |(n : ℝ)| := by
        rcases le_or_gt 0 n with hn | hn
        · lift n to ℕ using hn; simp
        · obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero hn
          simp [Int.negSucc_eq]
      have h2 : |x₀ - (m₀ : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h3 : |(n : ℝ)| - |x₀ - (m₀ : ℝ)| ≤ |(n : ℝ) - (x₀ - (m₀ : ℝ))| :=
        abs_sub_abs_le_abs_sub _ _
      push_cast; rw [show (n : ℝ) + (m₀ : ℝ) - x₀ = (n : ℝ) - (x₀ - (m₀ : ℝ)) by ring]
      linarith
    have hexp : -η * |((n + m₀ : ℤ) : ℝ) - x₀| ≤ η + (-η) * (n.natAbs : ℝ) := by
      have hmul := mul_le_mul_of_nonpos_left habs (neg_nonpos.mpr hη.le)
      linarith
    calc ENNReal.ofReal ((2 : ℝ) ^ (-η * |((n + m₀ : ℤ) : ℝ) - x₀|))
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (η + (-η) * (n.natAbs : ℝ))) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)
      _ = ENNReal.ofReal ((2 : ℝ) ^ η) * r ^ n.natAbs := by
          rw [Real.rpow_add two_pos, ENNReal.ofReal_mul (by positivity),
            Real.rpow_mul two_pos.le, Real.rpow_natCast,
            ENNReal.ofReal_pow (by positivity)]
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right ?_ _
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [← Finset.sum_filter_add_sum_filter_not s (fun z : ℤ ↦ 0 ≤ z), two_mul]
  refine add_le_add ?_ ?_
  · have hinj : Set.InjOn Int.natAbs (s.filter fun z : ℤ ↦ 0 ≤ z) := fun a ha b hb hab ↦ by
      simp only [Finset.coe_filter, mem_ofPred_eq] at ha hb; omega
    rw [← Finset.sum_image hinj]
    exact (sum_le_tsum _).trans_eq (ENNReal.tsum_geometric r)
  · have hinj : Set.InjOn Int.natAbs (s.filter fun z : ℤ ↦ ¬ 0 ≤ z) := fun a ha b hb hab ↦ by
      simp only [Finset.coe_filter, mem_ofPred_eq] at ha hb; omega
    rw [← Finset.sum_image hinj]
    exact (sum_le_tsum _).trans_eq (ENNReal.tsum_geometric r)

/-- Subadditivity of decreasing rearrangement for countable sums with sub-probability weights. -/
theorem decreasingRearrangement_tsum_le {Y ι : Type*} [MeasurableSpace Y] [Countable ι]
    (ν : Measure Y) {H : Y → ℝ≥0∞} {Ψ : ι → Y → ℝ≥0∞}
    (hH : H ≤ᵐ[ν] fun y ↦ ∑' i : ι, Ψ i y)
    {w : ι → ℝ≥0∞} (hw_sum : ∑' i : ι, w i ≤ 1) (s : ℝ) :
    ν.decreasingRearrangement H s ≤
      ∑' i : ι, ν.decreasingRearrangement (Ψ i) ((w i).toReal * s) := by
  refine (ν.decreasingRearrangement_mono_ae hH s).trans ?_
  rw [ν.decreasingRearrangement_le_iff]
  set c : ι → ℝ≥0∞ := fun i ↦ ν.decreasingRearrangement (Ψ i) ((w i).toReal * s)
  have hsub : {y : Y | (∑' i : ι, c i) < ∑' i : ι, Ψ i y} ⊆ ⋃ i : ι, {y : Y | c i < Ψ i y} := by
    intro y hy; rw [mem_ofPred_eq] at hy; rw [mem_iUnion]
    by_contra hnot; push Not at hnot
    have hle : ∀ i : ι, Ψ i y ≤ c i := fun i ↦ not_lt.mp (hnot i)
    exact hy.not_ge (tsum_le_tsum hle)
  calc ν {y : Y | (∑' i : ι, c i) < ∑' i : ι, Ψ i y}
      ≤ ν (⋃ i : ι, {y : Y | c i < Ψ i y}) := measure_mono hsub
    _ ≤ ∑' i : ι, ν {y : Y | c i < Ψ i y} := measure_iUnion_le _
    _ ≤ ∑' i : ι, w i * ENNReal.ofReal s := by
        refine tsum_le_tsum fun i ↦ ?_
        have hwi_top : w i ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
          ((le_tsum w i).trans hw_sum)
        refine (ν.measure_setOf_decreasingRearrangement_lt_le (Ψ i) ((w i).toReal * s)).trans ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hwi_top]
    _ = (∑' i : ι, w i) * ENNReal.ofReal s := ENNReal.tsum_mul_right
    _ ≤ 1 * ENNReal.ofReal s := mul_le_mul_left hw_sum _
    _ = ENNReal.ofReal s := one_mul _

/-- Discrete `ℓ^q(ℤ)` functional on `ℝ≥0∞`-valued sequences (`q = ∞` uses `⨆`). -/
def dyadicSeqNorm (u : ℤ → ℝ≥0∞) (q : ℝ≥0∞) : ℝ≥0∞ :=
  if q = ∞ then ⨆ j : ℤ, u j else (∑' j : ℤ, u j ^ q.toReal) ^ (q⁻¹).toReal

/-- Definitional formula for `dyadicSeqNorm`. -/
theorem dyadicSeqNorm_def (u : ℤ → ℝ≥0∞) (q : ℝ≥0∞) :
    dyadicSeqNorm u q =
      if q = ∞ then ⨆ j : ℤ, u j else (∑' j : ℤ, u j ^ q.toReal) ^ (q⁻¹).toReal := by rfl

/-- Monotonicity of `dyadicSeqNorm`. -/
theorem dyadicSeqNorm_mono {u v : ℤ → ℝ≥0∞} (h : ∀ j, u j ≤ v j) (q : ℝ≥0∞) :
    dyadicSeqNorm u q ≤ dyadicSeqNorm v q := by
  dsimp [dyadicSeqNorm]; split_ifs
  · exact iSup_mono h
  · exact ENNReal.rpow_le_rpow
      (tsum_le_tsum fun j ↦ ENNReal.rpow_le_rpow (h j) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg

/-- Positive homogeneity of `dyadicSeqNorm` (`q ≠ 0`). -/
theorem dyadicSeqNorm_const_mul (c : ℝ≥0∞) (u : ℤ → ℝ≥0∞) {q : ℝ≥0∞} (hq0 : q ≠ 0) :
    dyadicSeqNorm (fun j ↦ c * u j) q = c * dyadicSeqNorm u q := by
  dsimp [dyadicSeqNorm]; split_ifs with hqtop
  · exact (ENNReal.mul_iSup c u).symm
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    have hpow : (fun j ↦ (c * u j) ^ q.toReal) = fun j ↦ c ^ q.toReal * u j ^ q.toReal :=
      funext fun _ ↦ ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le
    rw [hpow, ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
      ← ENNReal.rpow_mul, ENNReal.toReal_inv, mul_inv_cancel₀ hq_pos.ne', ENNReal.rpow_one]

private lemma pairwise_disjoint_dyadic_int :
    Pairwise (Function.onFun Disjoint fun ℓ : ℤ ↦
      Ioc ((2 : ℝ) ^ (ℓ : ℝ)) ((2 : ℝ) ^ ((ℓ : ℝ) + 1))) := by
  have hlt : ∀ {i j : ℤ}, i < j →
      Disjoint (Ioc ((2 : ℝ) ^ (i : ℝ)) ((2 : ℝ) ^ ((i : ℝ) + 1)))
        (Ioc ((2 : ℝ) ^ (j : ℝ)) ((2 : ℝ) ^ ((j : ℝ) + 1))) := fun {i j} hij ↦
    Set.disjoint_left.mpr fun s hsi hsj ↦ hsj.1.not_ge <| hsi.2.trans <|
      Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast Int.add_one_le_iff.mpr hij)
  intro i j hij; rcases hij.lt_or_gt with h | h; exacts [hlt h, (hlt h).symm]

/-- Base-2 exponential-logarithm identity `2^{log s / log 2} = s` (`s > 0`). -/
theorem two_rpow_log_div_log_two {s : ℝ} (hs : 0 < s) :
    (2 : ℝ) ^ (Real.log s / Real.log 2) = s := by
  rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log hs]

private lemma iUnion_dyadic_int :
    (⋃ ℓ : ℤ, Ioc ((2 : ℝ) ^ (ℓ : ℝ)) ((2 : ℝ) ^ ((ℓ : ℝ) + 1))) = Ioi (0 : ℝ) := by
  ext s; simp only [mem_iUnion, mem_Ioc, mem_Ioi]; constructor
  · rintro ⟨ℓ, hs1, _⟩; exact (Real.rpow_pos_of_pos two_pos _).trans hs1
  · intro hs
    set L : ℝ := Real.log s / Real.log 2
    refine ⟨⌈L⌉ - 1, ?_, ?_⟩
    · calc (2 : ℝ) ^ (((⌈L⌉ - 1 : ℤ) : ℝ))
          < (2 : ℝ) ^ L := (Real.rpow_lt_rpow_left_iff one_lt_two).mpr
              (by push_cast; linarith [Int.ceil_lt_add_one L])
        _ = s := two_rpow_log_div_log_two hs
    · calc s = (2 : ℝ) ^ L := (two_rpow_log_div_log_two hs).symm
        _ ≤ (2 : ℝ) ^ ((((⌈L⌉ - 1 : ℤ) : ℝ) + 1)) :=
            (Real.rpow_le_rpow_left_iff one_lt_two).mpr (by push_cast; linarith [Int.le_ceil L])

/-- Upper bound on `eLorentzNorm` via `dyadicSeqNorm` along dyadic rearrangement nodes `2^ℓ`. -/
theorem eLorentzNorm_le_dyadicSeqNorm {Y : Type*} [MeasurableSpace Y] (H : Y → ℝ)
    {r α : ℝ≥0∞} (hr0 : r ≠ 0) (hα0 : α ≠ 0) (ν : Measure Y) :
    eLorentzNorm H r α ν ≤ ENNReal.ofReal ((2 : ℝ) ^ (r⁻¹).toReal) *
      dyadicSeqNorm (fun ℓ : ℤ ↦
        ENNReal.ofReal ((2 : ℝ) ^ ((ℓ : ℝ) * (r⁻¹).toReal)) *
          ν.decreasingRearrangement (‖H ·‖ₑ) ((2 : ℝ) ^ (ℓ : ℝ))) α := by
  set c : ℝ := (r⁻¹).toReal
  have hc_nonneg : 0 ≤ c := ENNReal.toReal_nonneg
  set R : ℝ → ℝ≥0∞ := ν.decreasingRearrangement (‖H ·‖ₑ)
  set u : ℤ → ℝ≥0∞ := fun ℓ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((ℓ : ℝ) * c)) * R ((2 : ℝ) ^ (ℓ : ℝ))
  have hpt : ∀ (ℓ : ℤ) {s : ℝ}, s ∈ Ioc ((2 : ℝ) ^ (ℓ : ℝ)) ((2 : ℝ) ^ ((ℓ : ℝ) + 1)) →
      ENNReal.ofReal s ^ c * R s ≤ ENNReal.ofReal ((2 : ℝ) ^ c) * u ℓ := fun ℓ {s} hs ↦ by
    have hs_pos : 0 < s := (Real.rpow_pos_of_pos two_pos _).trans hs.1
    have hpow : ENNReal.ofReal s ^ c ≤
        ENNReal.ofReal ((2 : ℝ) ^ c) * ENNReal.ofReal ((2 : ℝ) ^ ((ℓ : ℝ) * c)) := by
      rw [ENNReal.ofReal_rpow_of_pos hs_pos, ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add two_pos, show c + (ℓ : ℝ) * c = ((ℓ : ℝ) + 1) * c by ring,
        Real.rpow_mul two_pos.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hs_pos.le hs.2 hc_nonneg)
    calc ENNReal.ofReal s ^ c * R s
        ≤ (ENNReal.ofReal ((2 : ℝ) ^ c) * ENNReal.ofReal ((2 : ℝ) ^ ((ℓ : ℝ) * c))) *
            R ((2 : ℝ) ^ (ℓ : ℝ)) :=
          mul_le_mul' hpow (ν.antitone_decreasingRearrangement _ hs.1.le)
      _ = ENNReal.ofReal ((2 : ℝ) ^ c) * u ℓ := mul_assoc _ _ _
  rcases eq_or_ne α ∞ with rfl | hαtop
  · rw [eLorentzNorm_top_right H hr0 ν]; dsimp [dyadicSeqNorm]; rw [ENNReal.mul_iSup]
    refine iSup₂_le fun s (hs : s ∈ Ioi (0 : ℝ)) ↦ ?_
    rw [← iUnion_dyadic_int, mem_iUnion] at hs
    obtain ⟨ℓ, hℓ⟩ := hs
    exact (hpt ℓ hℓ).trans (le_iSup (fun j : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ c) * u j) ℓ)
  · have hβ : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
    rw [eLorentzNorm_eq_lintegral_rpow H hr0 hα0 hαtop ν]
    simp only [dyadicSeqNorm, hαtop, ↓reduceIte]
    rw [← iUnion_dyadic_int,
      lintegral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_dyadic_int]
    have hpiece : ∀ ℓ : ℤ, ∫⁻ s in Ioc ((2 : ℝ) ^ (ℓ : ℝ)) ((2 : ℝ) ^ ((ℓ : ℝ) + 1)),
        (ENNReal.ofReal s ^ c * R s) ^ α.toReal * (ENNReal.ofReal s)⁻¹ ≤
          ENNReal.ofReal ((2 : ℝ) ^ c) ^ α.toReal * u ℓ ^ α.toReal := fun ℓ ↦ by
      have hvol : volume (Ioc ((2 : ℝ) ^ (ℓ : ℝ)) ((2 : ℝ) ^ ((ℓ : ℝ) + 1))) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(ℓ : ℝ))) = 1 := by
        rw [Real.volume_Ioc, Real.rpow_add two_pos, Real.rpow_one,
          show (2 : ℝ) ^ (ℓ : ℝ) * 2 - (2 : ℝ) ^ (ℓ : ℝ) = (2 : ℝ) ^ (ℓ : ℝ) by ring,
          ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, add_neg_cancel,
          Real.rpow_zero, ENNReal.ofReal_one]
      calc ∫⁻ s in Ioc ((2 : ℝ) ^ (ℓ : ℝ)) ((2 : ℝ) ^ ((ℓ : ℝ) + 1)),
              (ENNReal.ofReal s ^ c * R s) ^ α.toReal * (ENNReal.ofReal s)⁻¹
          ≤ ∫⁻ _ in Ioc ((2 : ℝ) ^ (ℓ : ℝ)) ((2 : ℝ) ^ ((ℓ : ℝ) + 1)),
              (ENNReal.ofReal ((2 : ℝ) ^ c) * u ℓ) ^ α.toReal *
                ENNReal.ofReal ((2 : ℝ) ^ (-(ℓ : ℝ))) := by
            refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ mul_le_mul'
              (ENNReal.rpow_le_rpow (hpt ℓ hs) hβ.le) ?_
            have hs_pos : 0 < s := (Real.rpow_pos_of_pos two_pos _).trans hs.1
            rw [← ENNReal.ofReal_inv_of_pos hs_pos, Real.rpow_neg two_pos.le]
            exact ENNReal.ofReal_le_ofReal (inv_anti₀ (Real.rpow_pos_of_pos two_pos _) hs.1.le)
        _ = (ENNReal.ofReal ((2 : ℝ) ^ c) * u ℓ) ^ α.toReal *
              (volume (Ioc ((2 : ℝ) ^ (ℓ : ℝ)) ((2 : ℝ) ^ ((ℓ : ℝ) + 1))) *
                ENNReal.ofReal ((2 : ℝ) ^ (-(ℓ : ℝ)))) := by
            rw [setLIntegral_const]; ring
        _ = ENNReal.ofReal ((2 : ℝ) ^ c) ^ α.toReal * u ℓ ^ α.toReal := by
            rw [hvol, mul_one, ENNReal.mul_rpow_of_nonneg _ _ hβ.le]
    refine (ENNReal.rpow_le_rpow (tsum_le_tsum hpiece) ENNReal.toReal_nonneg).trans_eq ?_
    rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
      ← ENNReal.rpow_mul, ENNReal.toReal_inv, mul_inv_cancel₀ hβ.ne', ENNReal.rpow_one]

/-- Lower bound on `eLorentzNorm` via `dyadicSeqNorm` along dyadic rearrangement nodes `2^j`. -/
theorem dyadicSeqNorm_le_eLorentzNorm {X : Type*} [MeasurableSpace X] (f : X → ℝ)
    {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq0 : q ≠ 0) (μ : Measure X) :
    dyadicSeqNorm (fun j : ℤ ↦
      ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (p⁻¹).toReal)) *
        μ.decreasingRearrangement (‖f ·‖ₑ) ((2 : ℝ) ^ (j : ℝ))) q ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((p⁻¹).toReal + (q⁻¹).toReal)) * eLorentzNorm f p q μ := by
  set a : ℝ := (p⁻¹).toReal
  have ha_nonneg : 0 ≤ a := ENNReal.toReal_nonneg
  set R : ℝ → ℝ≥0∞ := μ.decreasingRearrangement (‖f ·‖ₑ)
  set u : ℤ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * a)) * R ((2 : ℝ) ^ (j : ℝ))
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [eLorentzNorm_top_right f hp0 μ]; dsimp [dyadicSeqNorm]
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, add_zero]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ a) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow one_le_two ha_nonneg)
    refine (iSup_le fun j : ℤ ↦ ?_).trans (mul_le_mul' h1 le_rfl)
    rw [one_mul]
    have hj_pos : (2 : ℝ) ^ (j : ℝ) ∈ Ioi (0 : ℝ) := Real.rpow_pos_of_pos two_pos _
    have heq : ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * a)) =
        ENNReal.ofReal ((2 : ℝ) ^ (j : ℝ)) ^ a := by
      rw [ENNReal.ofReal_rpow_of_pos hj_pos, Real.rpow_mul two_pos.le]
    exact (congrArg (· * R ((2 : ℝ) ^ (j : ℝ))) heq).trans_le
      (le_biSup (fun s ↦ ENNReal.ofReal s ^ a * R s) hj_pos)
  · have hβ : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    rw [eLorentzNorm_eq_lintegral_rpow f hp0 hq0 hqtop μ]
    simp only [dyadicSeqNorm, hqtop, ↓reduceIte]
    have hpiece : ∀ j : ℤ,
        ENNReal.ofReal ((2 : ℝ) ^ (-1 - a * q.toReal)) * u (j + 1) ^ q.toReal ≤
          ∫⁻ s in Ioc ((2 : ℝ) ^ (j : ℝ)) ((2 : ℝ) ^ ((j : ℝ) + 1)),
            (ENNReal.ofReal s ^ a * R s) ^ q.toReal * (ENNReal.ofReal s)⁻¹ := fun j ↦ by
      have hvol : volume (Ioc ((2 : ℝ) ^ (j : ℝ)) ((2 : ℝ) ^ ((j : ℝ) + 1))) *
          ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) + 1))) =
            ENNReal.ofReal ((2 : ℝ) ^ (-1 : ℝ)) := by
        rw [Real.volume_Ioc, Real.rpow_add two_pos, Real.rpow_one,
          show (2 : ℝ) ^ (j : ℝ) * 2 - (2 : ℝ) ^ (j : ℝ) = (2 : ℝ) ^ (j : ℝ) by ring,
          ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
          show (j : ℝ) + -((j : ℝ) + 1) = -1 by ring]
      have hpt : ∀ {s : ℝ}, s ∈ Ioc ((2 : ℝ) ^ (j : ℝ)) ((2 : ℝ) ^ ((j : ℝ) + 1)) →
          ENNReal.ofReal ((2 : ℝ) ^ (-a)) * u (j + 1) ≤ ENNReal.ofReal s ^ a * R s :=
        fun {s} hs ↦ by
          have hs_pos : 0 < s := (Real.rpow_pos_of_pos two_pos _).trans hs.1
          have hpow : ENNReal.ofReal ((2 : ℝ) ^ (-a)) *
              ENNReal.ofReal ((2 : ℝ) ^ (((j + 1 : ℤ) : ℝ) * a)) ≤ ENNReal.ofReal s ^ a := by
            push_cast
            rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
              show -a + ((j : ℝ) + 1) * a = (j : ℝ) * a by ring,
              ENNReal.ofReal_rpow_of_pos hs_pos, Real.rpow_mul two_pos.le]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hs.1.le ha_nonneg)
          exact (mul_assoc _ _ _).symm.trans_le (mul_le_mul' hpow
            (μ.antitone_decreasingRearrangement _ (by push_cast; exact hs.2)))
      have hmeas_int : Measurable (fun s : ℝ ↦
          (ENNReal.ofReal s ^ a * R s) ^ q.toReal * (ENNReal.ofReal s)⁻¹) :=
        (((ENNReal.measurable_ofReal.pow_const a).mul
          (μ.measurable_decreasingRearrangement _)).pow_const q.toReal).mul
            ENNReal.measurable_ofReal.inv
      have hconst_eq : ENNReal.ofReal ((2 : ℝ) ^ (-1 - a * q.toReal)) * u (j + 1) ^ q.toReal =
          ∫⁻ _ in Ioc ((2 : ℝ) ^ (j : ℝ)) ((2 : ℝ) ^ ((j : ℝ) + 1)),
            (ENNReal.ofReal ((2 : ℝ) ^ (-a)) * u (j + 1)) ^ q.toReal *
              ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) + 1))) := by
        symm
        rw [setLIntegral_const,
          show ((ENNReal.ofReal ((2 : ℝ) ^ (-a)) * u (j + 1)) ^ q.toReal *
              ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) + 1)))) *
                volume (Ioc ((2 : ℝ) ^ (j : ℝ)) ((2 : ℝ) ^ ((j : ℝ) + 1))) =
            (ENNReal.ofReal ((2 : ℝ) ^ (-a)) * u (j + 1)) ^ q.toReal *
              (volume (Ioc ((2 : ℝ) ^ (j : ℝ)) ((2 : ℝ) ^ ((j : ℝ) + 1))) *
                ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) + 1)))) by ring,
          hvol, ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal ((2 : ℝ) ^ (-a))) (u (j + 1)) hβ.le,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
          ← Real.rpow_mul two_pos.le, mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add two_pos, show -a * q.toReal + -1 = -1 - a * q.toReal by ring]
      rw [hconst_eq]
      refine setLIntegral_mono hmeas_int fun s hs ↦ mul_le_mul'
        (ENNReal.rpow_le_rpow (hpt hs) hβ.le) ?_
      have hs_pos : 0 < s := (Real.rpow_pos_of_pos two_pos _).trans hs.1
      rw [← ENNReal.ofReal_inv_of_pos hs_pos, Real.rpow_neg two_pos.le]
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ hs_pos hs.2)
    have hsum_le : ENNReal.ofReal ((2 : ℝ) ^ (-1 - a * q.toReal)) * ∑' k : ℤ, u k ^ q.toReal ≤
        ∫⁻ s in Ioi (0 : ℝ), (ENNReal.ofReal s ^ a * R s) ^ q.toReal * (ENNReal.ofReal s)⁻¹ := by
      rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun k ↦ u k ^ q.toReal), ← ENNReal.tsum_mul_left,
        ← iUnion_dyadic_int,
        lintegral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_dyadic_int]
      exact tsum_le_tsum hpiece
    have hc_pos : 0 < (2 : ℝ) ^ (a * q.toReal + 1) := Real.rpow_pos_of_pos two_pos _
    have hcancel : ENNReal.ofReal ((2 : ℝ) ^ (a * q.toReal + 1)) *
        ENNReal.ofReal ((2 : ℝ) ^ (-1 - a * q.toReal)) = 1 := by
      rw [← ENNReal.ofReal_mul hc_pos.le, ← Real.rpow_add two_pos,
        show a * q.toReal + 1 + (-1 - a * q.toReal) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
    have htsum_le : ∑' k : ℤ, u k ^ q.toReal ≤ ENNReal.ofReal ((2 : ℝ) ^ (a * q.toReal + 1)) *
        ∫⁻ s in Ioi (0 : ℝ), (ENNReal.ofReal s ^ a * R s) ^ q.toReal * (ENNReal.ofReal s)⁻¹ := by
      calc ∑' k : ℤ, u k ^ q.toReal
          = (ENNReal.ofReal ((2 : ℝ) ^ (a * q.toReal + 1)) *
              ENNReal.ofReal ((2 : ℝ) ^ (-1 - a * q.toReal))) * ∑' k : ℤ, u k ^ q.toReal := by
            rw [hcancel, one_mul]
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl hsum_le
    refine (ENNReal.rpow_le_rpow htsum_le ENNReal.toReal_nonneg).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_rpow_of_pos hc_pos, ← Real.rpow_mul two_pos.le,
      ENNReal.toReal_inv, show (a * q.toReal + 1) * q.toReal⁻¹ = a + q.toReal⁻¹ by field_simp]

/-- Discrete Hölder inequality for `dyadicSeqNorm` when `α⁻¹ = α₁⁻¹ + α₂⁻¹`. -/
theorem dyadicSeqNorm_mul_le (A B : ℤ → ℝ≥0∞) {α₁ α₂ α : ℝ≥0∞}
    (hα₁0 : α₁ ≠ 0) (hα₂0 : α₂ ≠ 0) (hα0 : α ≠ 0) (hα : α⁻¹ = α₁⁻¹ + α₂⁻¹) :
    dyadicSeqNorm (fun ℓ ↦ A ℓ * B ℓ) α ≤ dyadicSeqNorm A α₁ * dyadicSeqNorm B α₂ := by
  rcases eq_or_ne α ∞ with rfl | hαtop
  · obtain ⟨h1, h2⟩ := add_eq_zero.mp (by simpa using hα.symm : α₁⁻¹ + α₂⁻¹ = 0)
    obtain rfl : α₁ = ∞ := ENNReal.inv_eq_zero.mp h1
    obtain rfl : α₂ = ∞ := ENNReal.inv_eq_zero.mp h2
    dsimp [dyadicSeqNorm]
    exact iSup_le fun ℓ ↦ mul_le_mul' (le_iSup A ℓ) (le_iSup B ℓ)
  · set s : ℝ := α.toReal
    have hs : 0 < s := ENNReal.toReal_pos hα0 hαtop
    rcases eq_or_ne α₁ ∞ with rfl | hα₁top
    · obtain rfl : α₂ = α := inv_inj.mp (by simpa using hα.symm)
      simp only [dyadicSeqNorm, ↓reduceIte, hαtop]
      have hle : ∑' j : ℤ, (A j * B j) ^ s ≤ (⨆ j : ℤ, A j) ^ s * ∑' j : ℤ, B j ^ s := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_le_tsum fun j ↦ (ENNReal.mul_rpow_of_nonneg _ _ hs.le).trans_le
          (mul_le_mul' (ENNReal.rpow_le_rpow (le_iSup A j) hs.le) le_rfl)
      refine (ENNReal.rpow_le_rpow hle ENNReal.toReal_nonneg).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, ← ENNReal.rpow_mul,
        ENNReal.toReal_inv, mul_inv_cancel₀ hs.ne', ENNReal.rpow_one]
    rcases eq_or_ne α₂ ∞ with rfl | hα₂top
    · obtain rfl : α₁ = α := inv_inj.mp (by simpa using hα.symm)
      simp only [dyadicSeqNorm, ↓reduceIte, hαtop]
      have hle : ∑' j : ℤ, (A j * B j) ^ s ≤ (∑' j : ℤ, A j ^ s) * (⨆ j : ℤ, B j) ^ s := by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_le_tsum fun j ↦ (ENNReal.mul_rpow_of_nonneg _ _ hs.le).trans_le
          (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (le_iSup B j) hs.le))
      refine (ENNReal.rpow_le_rpow hle ENNReal.toReal_nonneg).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, ← ENNReal.rpow_mul,
        ENNReal.toReal_inv, mul_inv_cancel₀ hs.ne', ENNReal.rpow_one]
    · have hα₁_pos : 0 < α₁.toReal := ENNReal.toReal_pos hα₁0 hα₁top
      have hα₂_pos : 0 < α₂.toReal := ENNReal.toReal_pos hα₂0 hα₂top
      have hinv_real : s⁻¹ = α₁.toReal⁻¹ + α₂.toReal⁻¹ := by
        have h := congrArg ENNReal.toReal hα
        rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hα₁0) (ENNReal.inv_ne_top.mpr hα₂0),
          ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv] at h
      set s₁ : ℝ := α₁.toReal / s
      set s₂ : ℝ := α₂.toReal / s
      have hs_conj : s₁.HolderConjugate s₂ := by
        rw [Real.holderConjugate_iff]
        refine ⟨(one_lt_div hs).mpr ((inv_lt_inv₀ hα₁_pos hs).mp
          (by linarith [inv_pos.mpr hα₂_pos])), ?_⟩
        dsimp [s₁, s₂]; rw [inv_div, inv_div]
        calc s / α₁.toReal + s / α₂.toReal
            = s * (α₁.toReal⁻¹ + α₂.toReal⁻¹) := by simp_rw [div_eq_mul_inv]; ring
          _ = 1 := by rw [← hinv_real, mul_inv_cancel₀ hs.ne']
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℤ) hs_conj
        (f := fun j ↦ A j ^ s) (g := fun j ↦ B j ^ s)
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      simp only [Pi.mul_apply, lintegral_count] at hholder
      have hmul_pow : (∑' j : ℤ, (A j * B j) ^ s) ≤
          (∑' j : ℤ, (A j ^ s) ^ s₁) ^ (1 / s₁) * (∑' j : ℤ, (B j ^ s) ^ s₂) ^ (1 / s₂) := by
        simpa [ENNReal.mul_rpow_of_nonneg _ _ hs.le] using hholder
      simp only [dyadicSeqNorm, hαtop, hα₁top, hα₂top, ↓reduceIte]
      have he1 : 1 / s₁ * (α⁻¹).toReal = (α₁⁻¹).toReal := by
        rw [ENNReal.toReal_inv, ENNReal.toReal_inv, show α.toReal = s from rfl]
        dsimp [s₁]; field_simp [hs.ne', hα₁_pos.ne']
      have he2 : 1 / s₂ * (α⁻¹).toReal = (α₂⁻¹).toReal := by
        rw [ENNReal.toReal_inv, ENNReal.toReal_inv, show α.toReal = s from rfl]
        dsimp [s₂]; field_simp [hs.ne', hα₂_pos.ne']
      have hp1 : ∀ j, (A j ^ s) ^ s₁ = A j ^ α₁.toReal := fun j ↦ by
        rw [← ENNReal.rpow_mul, show s * s₁ = α₁.toReal by dsimp [s₁]; field_simp [hs.ne']]
      have hp2 : ∀ j, (B j ^ s) ^ s₂ = B j ^ α₂.toReal := fun j ↦ by
        rw [← ENNReal.rpow_mul, show s * s₂ = α₂.toReal by dsimp [s₂]; field_simp [hs.ne']]
      refine (ENNReal.rpow_le_rpow hmul_pow ENNReal.toReal_nonneg).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      simp_rw [hp1, hp2, he1, he2]

private lemma tsum_rpow_le_tsum_of_le_one_int (u : ℤ → ℝ≥0∞) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑' j : ℤ, u j) ^ r ≤ ∑' j : ℤ, u j ^ r := by
  have hfin : ∀ s : Finset ℤ, (∑ j ∈ s, u j) ^ r ≤ ∑ j ∈ s, u j ^ r := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [hr0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hr0.le hr1).trans (add_le_add le_rfl ih)
  have hle : ∑' j : ℤ, u j ≤ (∑' j : ℤ, u j ^ r) ^ r⁻¹ := by
    rw [tsum_eq_iSup_sum]
    exact iSup_le fun s ↦ (ENNReal.le_rpow_inv_iff hr0).mpr ((hfin s).trans (sum_le_tsum s))
  simpa [← ENNReal.rpow_mul, inv_mul_cancel₀ hr0.ne'] using ENNReal.rpow_le_rpow hle hr0.le

/-- Discrete Schur / `ℓ^q` boundedness (`0 < q ≤ ∞`) of exponential-decay kernels
`2^{-η |j - ℓ ξ + ζ|}` with `η > 0` and `ξ ≠ 0`. -/
theorem dyadicSeqNorm_kernel_le {η ξ : ℝ} (hη : 0 < η) (hξ : ξ ≠ 0)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ (ζ : ℝ) (F : ℤ → ℝ≥0∞),
      dyadicSeqNorm (fun ℓ : ℤ ↦
        ∑' j : ℤ, F j * ENNReal.ofReal ((2 : ℝ) ^ (-η * |(j : ℝ) - (ℓ : ℝ) * ξ + ζ|))) q ≤
        ENNReal.ofReal C_K * dyadicSeqNorm F q := by
  have habs_ξ : 0 < |ξ| := abs_pos.mpr hξ
  have hcol_id : ∀ (j ℓ : ℤ) (ζ : ℝ),
      |(j : ℝ) - (ℓ : ℝ) * ξ + ζ| = |ξ| * |(ℓ : ℝ) - ((j : ℝ) + ζ) / ξ| := fun j ℓ ζ ↦ by
    calc |(j : ℝ) - (ℓ : ℝ) * ξ + ζ|
        = |(-ξ) * ((ℓ : ℝ) - ((j : ℝ) + ζ) / ξ)| := by
            congr 1; rw [mul_sub, neg_mul, neg_mul, mul_div_cancel₀ _ hξ]; ring
      _ = |ξ| * |(ℓ : ℝ) - ((j : ℝ) + ζ) / ξ| := by rw [abs_mul, abs_neg]
  set Brow : ℝ≥0∞ :=
    ENNReal.ofReal ((2 : ℝ) ^ η) * (2 * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-η)))⁻¹)
  have hBrow0 : Brow ≠ 0 := (tsum_two_rpow_neg_abs_sub_le hη 0).1
  have hBrow_top : Brow ≠ ∞ := (tsum_two_rpow_neg_abs_sub_le hη 0).2.1
  have hrow : ∀ (ℓ : ℤ) (ζ : ℝ),
      (∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-η * |(j : ℝ) - (ℓ : ℝ) * ξ + ζ|))) ≤ Brow :=
    fun ℓ ζ ↦ by
      have heq : (fun j : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-η * |(j : ℝ) - (ℓ : ℝ) * ξ + ζ|))) =
          fun j : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-η * |(j : ℝ) - ((ℓ : ℝ) * ξ - ζ)|)) := by
        ext j; congr 2; rw [show (j : ℝ) - (ℓ : ℝ) * ξ + ζ = (j : ℝ) - ((ℓ : ℝ) * ξ - ζ) by ring]
      rw [heq]; exact (tsum_two_rpow_neg_abs_sub_le hη ((ℓ : ℝ) * ξ - ζ)).2.2
  rcases eq_or_ne q ∞ with rfl | hqtop
  · refine ⟨Brow.toReal, ENNReal.toReal_pos hBrow0 hBrow_top, fun ζ F ↦ ?_⟩
    rw [ENNReal.ofReal_toReal hBrow_top]; dsimp [dyadicSeqNorm]
    refine iSup_le fun ℓ ↦ ?_
    calc (∑' j : ℤ, F j * ENNReal.ofReal ((2 : ℝ) ^ (-η * |(j : ℝ) - (ℓ : ℝ) * ξ + ζ|)))
        ≤ ∑' j : ℤ, (⨆ i : ℤ, F i) *
            ENNReal.ofReal ((2 : ℝ) ^ (-η * |(j : ℝ) - (ℓ : ℝ) * ξ + ζ|)) :=
          tsum_le_tsum fun j ↦ mul_le_mul' (le_iSup F j) le_rfl
      _ ≤ Brow * ⨆ i : ℤ, F i := by
          rw [ENNReal.tsum_mul_left, mul_comm]; exact mul_le_mul' (hrow ℓ ζ) le_rfl
  · set β : ℝ := q.toReal
    have hβ_pos : 0 < β := ENNReal.toReal_pos hq0 hqtop
    rcases le_or_gt β 1 with hβ1 | hβ1
    · have hη_col : 0 < β * η * |ξ| := by positivity
      set Bcol : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (β * η * |ξ|)) *
        (2 * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(β * η * |ξ|))))⁻¹)
      have hBcol0 : Bcol ≠ 0 := (tsum_two_rpow_neg_abs_sub_le hη_col 0).1
      have hBcol_top : Bcol ≠ ∞ := (tsum_two_rpow_neg_abs_sub_le hη_col 0).2.1
      set C_enn : ℝ≥0∞ := Bcol ^ (q⁻¹).toReal
      have hC0 : C_enn ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hBcol0) hBcol_top).ne'
      have hCtop : C_enn ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hBcol_top
      refine ⟨C_enn.toReal, ENNReal.toReal_pos hC0 hCtop, fun ζ F ↦ ?_⟩
      rw [ENNReal.ofReal_toReal hCtop]; simp only [dyadicSeqNorm, hqtop, ↓reduceIte]
      have hsum_le : (∑' ℓ : ℤ,
          (∑' j : ℤ, F j * ENNReal.ofReal ((2 : ℝ) ^ (-η * |(j : ℝ) - (ℓ : ℝ) * ξ + ζ|))) ^ β) ≤
          Bcol * ∑' j : ℤ, F j ^ β := by
        calc (∑' ℓ : ℤ,
              (∑' j : ℤ, F j * ENNReal.ofReal ((2 : ℝ) ^ (-η * |(j : ℝ) - (ℓ : ℝ) * ξ + ζ|))) ^ β)
            ≤ ∑' ℓ : ℤ, ∑' j : ℤ, F j ^ β *
                ENNReal.ofReal ((2 : ℝ) ^ (-(β * η * |ξ|) * |(ℓ : ℝ) - ((j : ℝ) + ζ) / ξ|)) := by
              refine tsum_le_tsum fun ℓ ↦
                (tsum_rpow_le_tsum_of_le_one_int _ hβ_pos hβ1).trans (tsum_le_tsum fun j ↦ ?_)
              rw [ENNReal.mul_rpow_of_nonneg _ _ hβ_pos.le,
                ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
                ← Real.rpow_mul two_pos.le, hcol_id j ℓ ζ]
              ring_nf; exact le_rfl
          _ = ∑' j : ℤ, F j ^ β * ∑' ℓ : ℤ,
                ENNReal.ofReal ((2 : ℝ) ^ (-(β * η * |ξ|) * |(ℓ : ℝ) - ((j : ℝ) + ζ) / ξ|)) := by
              rw [tsum_comm]; exact tsum_congr fun j ↦ ENNReal.tsum_mul_left
          _ ≤ ∑' j : ℤ, F j ^ β * Bcol := tsum_le_tsum fun j ↦ mul_le_mul' le_rfl
                (tsum_two_rpow_neg_abs_sub_le hη_col (((j : ℝ) + ζ) / ξ)).2.2
          _ = Bcol * ∑' j : ℤ, F j ^ β := by rw [ENNReal.tsum_mul_right, mul_comm]
      exact (ENNReal.rpow_le_rpow hsum_le ENNReal.toReal_nonneg).trans_eq
        (ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg)
    · have hη_col : 0 < η * |ξ| := mul_pos hη habs_ξ
      set Bcol : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (η * |ξ|)) *
        (2 * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(η * |ξ|))))⁻¹)
      have hBcol0 : Bcol ≠ 0 := (tsum_two_rpow_neg_abs_sub_le hη_col 0).1
      have hBcol_top : Bcol ≠ ∞ := (tsum_two_rpow_neg_abs_sub_le hη_col 0).2.1
      set C_enn : ℝ≥0∞ := (Brow ^ (β - 1) * Bcol) ^ (q⁻¹).toReal
      have hβ_sub : 0 < β - 1 := sub_pos.mpr hβ1
      have hprod0 : Brow ^ (β - 1) * Bcol ≠ 0 := mul_ne_zero
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hBrow0) hBrow_top).ne' hBcol0
      have hprod_top : Brow ^ (β - 1) * Bcol ≠ ∞ := ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hβ_sub.le hBrow_top) hBcol_top
      have hC0 : C_enn ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hprod0) hprod_top).ne'
      have hCtop : C_enn ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hprod_top
      refine ⟨C_enn.toReal, ENNReal.toReal_pos hC0 hCtop, fun ζ F ↦ ?_⟩
      rw [ENNReal.ofReal_toReal hCtop]; simp only [dyadicSeqNorm, hqtop, ↓reduceIte]
      set β' : ℝ := β / (β - 1)
      have hβ'_pos : 0 < β' := div_pos hβ_pos hβ_sub
      have hconj : β.HolderConjugate β' := by
        rw [Real.holderConjugate_iff]
        refine ⟨hβ1, ?_⟩
        dsimp [β']; rw [inv_div]
        calc β⁻¹ + (β - 1) / β = (1 + (β - 1)) / β := by rw [← one_div, ← add_div]
          _ = 1 := by rw [add_sub_cancel, div_self hβ_pos.ne']
      have hrow_holder : ∀ ℓ : ℤ,
          (∑' j : ℤ, F j * ENNReal.ofReal ((2 : ℝ) ^ (-η * |(j : ℝ) - (ℓ : ℝ) * ξ + ζ|))) ^ β ≤
            Brow ^ (β - 1) * ∑' j : ℤ, F j ^ β *
              ENNReal.ofReal ((2 : ℝ) ^ (-η * |(j : ℝ) - (ℓ : ℝ) * ξ + ζ|)) := fun ℓ ↦ by
        set K : ℤ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal ((2 : ℝ) ^ (-η * |(j : ℝ) - (ℓ : ℝ) * ξ + ζ|))
        have hsplit : ∀ j : ℤ, F j * K j = (F j * K j ^ (1 / β)) * K j ^ (1 / β') := fun j ↦ by
          rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
            one_div, one_div, hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
        have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℤ) hconj
          (f := fun j ↦ F j * K j ^ (1 / β)) (g := fun j ↦ K j ^ (1 / β'))
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
        simp only [Pi.mul_apply, lintegral_count] at hh
        simp_rw [← hsplit] at hh
        have hh_pow := ENNReal.rpow_le_rpow hh hβ_pos.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hβ_pos.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hβ_pos.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul] at hh_pow
        have h1 : ∀ j : ℤ, (F j * K j ^ (1 / β)) ^ β = F j ^ β * K j := fun j ↦ by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hβ_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hβ_pos.ne', ENNReal.rpow_one]
        have h2 : ∀ j : ℤ, (K j ^ (1 / β')) ^ β' = K j := fun j ↦ by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hβ'_pos.ne', ENNReal.rpow_one]
        have hexp_eq : 1 / β' * β = β - 1 := by dsimp [β']; field_simp
        simp_rw [h1, h2, hexp_eq] at hh_pow
        exact hh_pow.trans ((mul_le_mul' le_rfl
          (ENNReal.rpow_le_rpow (hrow ℓ ζ) hβ_sub.le)).trans_eq (mul_comm _ _))
      have hsum_le : (∑' ℓ : ℤ,
          (∑' j : ℤ, F j * ENNReal.ofReal ((2 : ℝ) ^ (-η * |(j : ℝ) - (ℓ : ℝ) * ξ + ζ|))) ^ β) ≤
          (Brow ^ (β - 1) * Bcol) * ∑' j : ℤ, F j ^ β := by
        refine (tsum_le_tsum hrow_holder).trans ?_
        rw [ENNReal.tsum_mul_left, mul_assoc]
        refine mul_le_mul' le_rfl ?_
        rw [tsum_comm]
        simp_rw [ENNReal.tsum_mul_left]
        calc ∑' j : ℤ, F j ^ β * ∑' ℓ : ℤ,
                ENNReal.ofReal ((2 : ℝ) ^ (-η * |(j : ℝ) - (ℓ : ℝ) * ξ + ζ|))
            ≤ ∑' j : ℤ, F j ^ β * Bcol := tsum_le_tsum fun j ↦ mul_le_mul' le_rfl <| by
                have hcol_eq : ∀ ℓ : ℤ,
                    ENNReal.ofReal ((2 : ℝ) ^ (-η * |(j : ℝ) - (ℓ : ℝ) * ξ + ζ|)) =
                      ENNReal.ofReal ((2 : ℝ) ^ (-(η * |ξ|) * |(ℓ : ℝ) - ((j : ℝ) + ζ) / ξ|)) :=
                  fun ℓ ↦ by rw [hcol_id j ℓ ζ]; ring_nf
                simp_rw [hcol_eq]
                exact (tsum_two_rpow_neg_abs_sub_le hη_col (((j : ℝ) + ζ) / ξ)).2.2
          _ = Bcol * ∑' j : ℤ, F j ^ β := by rw [ENNReal.tsum_mul_right, mul_comm]
      exact (ENNReal.rpow_le_rpow hsum_le ENNReal.toReal_nonneg).trans_eq
        (ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg)

private lemma exists_two_rpow_neg_nat_lt {c : ℝ} (hc : 0 < c) :
    ∃ n : ℕ, (2 : ℝ) ^ (-(n : ℝ)) < c := by
  set n : ℕ := ⌈Real.log c⁻¹ / Real.log 2⌉₊ + 1
  refine ⟨n, ?_⟩
  have hlt : Real.log c⁻¹ / Real.log 2 < (n : ℝ) := by
    dsimp [n]; push_cast; linarith [Nat.le_ceil (Real.log c⁻¹ / Real.log 2)]
  have hpow : c⁻¹ < (2 : ℝ) ^ (n : ℝ) := by
    calc c⁻¹ = (2 : ℝ) ^ (Real.log c⁻¹ / Real.log 2) :=
          (two_rpow_log_div_log_two (inv_pos.mpr hc)).symm
      _ < (2 : ℝ) ^ (n : ℝ) := (Real.rpow_lt_rpow_left_iff one_lt_two).mpr hlt
  rw [Real.rpow_neg two_pos.le]
  exact inv_lt_of_inv_lt₀ hc hpow

private lemma le_dyadicSeqNorm (u : ℤ → ℝ≥0∞) {q : ℝ≥0∞} (hq0 : q ≠ 0) (j : ℤ) :
    u j ≤ dyadicSeqNorm u q := by
  dsimp [dyadicSeqNorm]; split_ifs with hqtop
  · exact le_iSup u j
  · have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    calc u j = (u j ^ q.toReal) ^ (q⁻¹).toReal := by
          rw [← ENNReal.rpow_mul, ENNReal.toReal_inv, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]
      _ ≤ (∑' i : ℤ, u i ^ q.toReal) ^ (q⁻¹).toReal :=
          ENNReal.rpow_le_rpow (le_tsum (fun i : ℤ ↦ u i ^ q.toReal) j) ENNReal.toReal_nonneg

/-- Vanishing of `eLorentzNorm f p q μ` (`p ≠ 0`, `q ≠ 0`) implies `f =ᵐ[μ] 0`. -/
theorem ae_zero_of_eLorentzNorm_eq_zero {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq0 : q ≠ 0) {μ : Measure X}
    (hf0 : eLorentzNorm f p q μ = 0) : f =ᵐ[μ] 0 := by
  have hseq0 : dyadicSeqNorm (fun j : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (p⁻¹).toReal)) *
      μ.decreasingRearrangement (‖f ·‖ₑ) ((2 : ℝ) ^ (j : ℝ))) q = 0 :=
    le_antisymm ((dyadicSeqNorm_le_eLorentzNorm f hp0 hq0 μ).trans_eq (by simp [hf0])) bot_le
  have hR0 : ∀ j : ℤ, μ.decreasingRearrangement (‖f ·‖ₑ) ((2 : ℝ) ^ (j : ℝ)) = 0 := fun j ↦ by
    have hj := (le_dyadicSeqNorm _ hq0 j).trans_eq hseq0
    exact (mul_eq_zero.mp (le_antisymm hj bot_le)).resolve_left
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)).ne'
  rw [Filter.EventuallyEq, ae_iff]
  by_contra hne
  set m : ℝ≥0∞ := min (μ {x | f x ≠ 0}) 1
  have hm0 : m ≠ 0 := (lt_min (pos_iff_ne_zero.mpr hne) zero_lt_one).ne'
  have hmtop : m ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨n, hn⟩ := exists_two_rpow_neg_nat_lt (ENNReal.toReal_pos hm0 hmtop)
  have hsub : {x | f x ≠ 0} ⊆
      {x | μ.decreasingRearrangement (‖f ·‖ₑ) ((2 : ℝ) ^ ((-(n : ℤ) : ℤ) : ℝ)) < ‖f x‖ₑ} := by
    intro x hx; rw [mem_ofPred_eq] at hx ⊢; rw [hR0 (-(n : ℤ))]; exact eNorm_pos.mpr hx
  have hmeas_le : m ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))) :=
    (min_le_left _ _).trans ((measure_mono hsub).trans
      (by simpa using
        μ.measure_setOf_decreasingRearrangement_lt_le (‖f ·‖ₑ) ((2 : ℝ) ^ (-(n : ℝ)))))
  exact ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hm0 hmtop)).mpr hn).not_ge
    (by simpa [ENNReal.ofReal_toReal hmtop] using hmeas_le)

private lemma exists_slice_between {R : ℤ → ℝ≥0∞} {y : ℝ≥0∞} :
    ∀ (d : ℕ) (j₁ : ℤ), y ≤ R j₁ → R (j₁ + d + 1) < y →
      ∃ j ∈ Finset.Ico j₁ (j₁ + d + 1), R (j + 1) < y ∧ y ≤ R j
  | 0, j₁, hle, hlt =>
    ⟨j₁, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, by simpa [add_assoc] using hlt, hle⟩
  | d + 1, j₁, hle, hlt => by
    rcases le_or_gt y (R (j₁ + (d : ℤ) + 1)) with hmid | hmid
    · exact ⟨j₁ + (d : ℤ) + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        by simpa [Nat.cast_add, add_assoc] using hlt, hmid⟩
    · obtain ⟨j, hj_mem, hj1, hj2⟩ := exists_slice_between d j₁ hle hmid
      exact ⟨j, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj_mem).1,
        by have := (Finset.mem_Ico.mp hj_mem).2; omega⟩, hj1, hj2⟩

private lemma tsum_prod_mul_left_right {α β : Type*} (u : α → ℝ≥0∞) (v : β → ℝ≥0∞) :
    (∑' p : α × β, u p.1 * v p.2) = (∑' a, u a) * (∑' b, v b) := by
  rw [tsum_prod (f := fun a b ↦ u a * v b)]
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]

/-- Four-factor product summation identity on `(ℤ × ℤ) × (ℕ × ℕ)`. -/
theorem tsum_prod4_mul (f₁ f₂ : ℤ → ℝ≥0∞) (g₁ g₂ : ℕ → ℝ≥0∞) :
    (∑' p : (ℤ × ℤ) × (ℕ × ℕ), f₁ p.1.1 * f₂ p.1.2 * g₁ p.2.1 * g₂ p.2.2) =
      (∑' j : ℤ, f₁ j) * (∑' m : ℤ, f₂ m) * (∑' n₁ : ℕ, g₁ n₁) * (∑' n₂ : ℕ, g₂ n₂) := by
  have hrearrange : (fun p : (ℤ × ℤ) × (ℕ × ℕ) ↦ f₁ p.1.1 * f₂ p.1.2 * g₁ p.2.1 * g₂ p.2.2) =
      fun p ↦ (f₁ p.1.1 * f₂ p.1.2) * (g₁ p.2.1 * g₂ p.2.2) := funext fun _ ↦ by ring
  rw [hrearrange, tsum_prod_mul_left_right (fun q : ℤ × ℤ ↦ f₁ q.1 * f₂ q.2)
    (fun r : ℕ × ℕ ↦ g₁ r.1 * g₂ r.2), tsum_prod_mul_left_right, tsum_prod_mul_left_right,
    ← mul_assoc]


/-- **Dyadic rearrangement level-set decomposition:** for measurable `f` with
`eLorentzNorm f p q μ < ∞` (`0 < p < ∞`, `q ≠ 0`), `‖f‖ₑ` is a.e. dominated by the countable sum
of its dyadic decreasing-rearrangement slices of measure `≤ 2^{j + 1}`. -/
theorem ae_le_tsum_rearrangement_slices {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ} (hf : Measurable f) {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hq0 : q ≠ 0)
    (hfin : eLorentzNorm f p q μ < ∞) :
    let R := μ.decreasingRearrangement (‖f ·‖ₑ)
    let E : ℤ → Set X := fun j ↦
      {x | R ((2 : ℝ) ^ ((j : ℝ) + 1)) < ‖f x‖ₑ ∧ ‖f x‖ₑ ≤ R ((2 : ℝ) ^ (j : ℝ))}
    (∀ j : ℤ, R ((2 : ℝ) ^ (j : ℝ)) ≠ ∞ ∧ MeasurableSet (E j) ∧
      μ (E j) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) + 1))) ∧
    ((fun x ↦ ‖f x‖ₑ) ≤ᵐ[μ] fun x ↦ ∑' j : ℤ, R ((2 : ℝ) ^ (j : ℝ)) * (E j).indicator 1 x) := by
  intro R E
  set a : ℝ := (p⁻¹).toReal
  have ha_pos : 0 < a :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hptop) (ENNReal.inv_ne_top.mpr hp0)
  set D : ℝ≥0∞ := dyadicSeqNorm (fun j : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * a)) *
    R ((2 : ℝ) ^ (j : ℝ))) q
  have hD_top : D < ∞ := (dyadicSeqNorm_le_eLorentzNorm f hp0 hq0 μ).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  have hR_le : ∀ j : ℤ, R ((2 : ℝ) ^ (j : ℝ)) ≤ D * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * a)) :=
    fun j ↦ by
      have hj := le_dyadicSeqNorm (fun i : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((i : ℝ) * a)) *
        R ((2 : ℝ) ^ (i : ℝ))) hq0 j
      have hcancel : ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * a)) *
          ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * a)) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
          show -(j : ℝ) * a + (j : ℝ) * a = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
      calc R ((2 : ℝ) ^ (j : ℝ))
          = (ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * a)) *
              ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * a))) * R ((2 : ℝ) ^ (j : ℝ)) := by
            rw [hcancel, one_mul]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * a)) * D := by
            rw [mul_assoc]; exact mul_le_mul' le_rfl hj
        _ = D * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * a)) := mul_comm _ _
  refine ⟨fun j ↦ ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top hD_top.ne ENNReal.ofReal_ne_top)
      (hR_le j), (measurableSet_lt measurable_const hf.eNorm).inter
        (measurableSet_le hf.eNorm measurable_const),
      (measure_mono fun x hx ↦ ?_).trans
        (μ.measure_setOf_decreasingRearrangement_lt_le (‖f ·‖ₑ) ((2 : ℝ) ^ ((j : ℝ) + 1)))⟩, ?_⟩
  · exact hx.1
  · set N_top : Set X := ⋂ n : ℕ, {x | R ((2 : ℝ) ^ (-(n : ℝ))) < ‖f x‖ₑ}
    have hN_null : μ N_top = 0 := by
      by_contra hne
      set m : ℝ≥0∞ := min (μ N_top) 1
      have hm0 : m ≠ 0 := (lt_min (pos_iff_ne_zero.mpr hne) zero_lt_one).ne'
      have hmtop : m ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
      obtain ⟨n, hn⟩ := exists_two_rpow_neg_nat_lt (ENNReal.toReal_pos hm0 hmtop)
      have hle : m ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))) :=
        (min_le_left _ _).trans ((measure_mono (iInter_subset _ n)).trans
          (μ.measure_setOf_decreasingRearrangement_lt_le (‖f ·‖ₑ) ((2 : ℝ) ^ (-(n : ℝ)))))
      exact ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hm0 hmtop)).mpr hn).not_ge
        (by simpa [ENNReal.ofReal_toReal hmtop] using hle)
    filter_upwards [compl_mem_ae_iff.mpr hN_null] with x hx
    rcases eq_or_ne ‖f x‖ₑ 0 with hx0 | hx0
    · simp [hx0]
    · rw [mem_compl_iff, mem_iInter, not_forall] at hx
      obtain ⟨n₁, hn₁⟩ := hx
      rw [mem_ofPred_eq, not_lt] at hn₁
      have hx_top : ‖f x‖ₑ ≠ ∞ := eNorm_ne_top
      have hx_pos : 0 < (‖f x‖ₑ).toReal := ENNReal.toReal_pos hx0 hx_top
      obtain ⟨n₂, hn₂⟩ := exists_two_rpow_neg_nat_lt
        (div_pos hx_pos (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
          : 0 < D.toReal + 1))
      set k₂ : ℕ := ⌈(n₂ : ℝ) / a⌉₊ + 1
      have hk₂_lt : R ((2 : ℝ) ^ (k₂ : ℝ)) < ‖f x‖ₑ := by
        have hexp : -(k₂ : ℝ) * a ≤ -(n₂ : ℝ) := by
          have : (n₂ : ℝ) ≤ (k₂ : ℝ) * a := by
            rw [← div_le_iff₀ ha_pos]
            exact (Nat.le_ceil _).trans (by dsimp [k₂]; push_cast; linarith)
          linarith
        have h1 : R ((2 : ℝ) ^ (k₂ : ℝ)) ≤ D * ENNReal.ofReal ((2 : ℝ) ^ (-(n₂ : ℝ))) :=
          (hR_le k₂).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)))
        have h2 : D * ENNReal.ofReal ((2 : ℝ) ^ (-(n₂ : ℝ))) < ‖f x‖ₑ := by
          rw [← ENNReal.ofReal_toReal hD_top.ne, ← ENNReal.ofReal_toReal hx_top,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_lt_ofReal_iff hx_pos]
          have hmul := (lt_div_iff₀ (by positivity : 0 < D.toReal + 1)).mp hn₂
          nlinarith [Real.rpow_pos_of_pos two_pos (-(n₂ : ℝ))]
        exact h1.trans_lt h2
      set j₁ : ℤ := -(n₁ : ℤ)
      have hj₁_le : ‖f x‖ₑ ≤ R ((2 : ℝ) ^ (j₁ : ℝ)) := by simpa [j₁] using hn₁
      set d : ℕ := n₁ + k₂
      have hk₂_eq : j₁ + (d : ℤ) + 1 = (k₂ : ℤ) + 1 := by dsimp [j₁, d]; omega
      have hlt_end : R ((2 : ℝ) ^ ((j₁ + (d : ℤ) + 1 : ℤ) : ℝ)) < ‖f x‖ₑ :=
        (μ.antitone_decreasingRearrangement (‖f ·‖ₑ) (Real.rpow_le_rpow_of_exponent_le one_le_two
          (by rw [hk₂_eq]; push_cast; linarith))).trans_lt hk₂_lt
      obtain ⟨j, _, hj_gt, hj_le⟩ := exists_slice_between
        (R := fun i : ℤ ↦ R ((2 : ℝ) ^ (i : ℝ))) d j₁ hj₁_le hlt_end
      have hmem : x ∈ E j := ⟨by simpa [push_cast] using hj_gt, hj_le⟩
      have hmul_eq : R ((2 : ℝ) ^ (j : ℝ)) = R ((2 : ℝ) ^ (j : ℝ)) * (E j).indicator 1 x := by
        simp [hmem]
      calc ‖f x‖ₑ ≤ R ((2 : ℝ) ^ (j : ℝ)) := hj_le
        _ = R ((2 : ℝ) ^ (j : ℝ)) * (E j).indicator 1 x := hmul_eq
        _ ≤ ∑' i : ℤ, R ((2 : ℝ) ^ (i : ℝ)) * (E i).indicator 1 x :=
            le_tsum (fun i : ℤ ↦ R ((2 : ℝ) ^ (i : ℝ)) * (E i).indicator 1 x) j


/-- **Fatou lower semicontinuity for `eLorentzNorm`:** if `H_seq N → H` `ν`-a.e. and
`eLorentzNorm (H_seq N) r α ν ≤ M` (`r ≠ 0`, `α ≠ 0`) for all `N`, then
`eLorentzNorm H r α ν ≤ M`. -/
theorem eLorentzNorm_le_of_tendsto_ae {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {H_seq : ℕ → Y → ℝ} {H : Y → ℝ} {r α M : ℝ≥0∞} (hr0 : r ≠ 0) (hα0 : α ≠ 0)
    (hlim : ∀ᵐ y ∂ν, Tendsto (fun N ↦ H_seq N y) atTop (𝓝 (H y)))
    (hbdd : ∀ N, eLorentzNorm (H_seq N) r α ν ≤ M) :
    eLorentzNorm H r α ν ≤ M := by
  have hrearr : ∀ s : ℝ, ν.decreasingRearrangement (‖H ·‖ₑ) s ≤
      Filter.liminf (fun N ↦ ν.decreasingRearrangement (‖H_seq N ·‖ₑ) s) atTop := fun s ↦ by
    refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨d, hcd, hd⟩ := exists_between hc
    rw [ν.lt_decreasingRearrangement_iff] at hd
    set A_seq : ℕ → Set Y := fun N ↦ ⋂ n ≥ N, {y | d < ‖H_seq n y‖ₑ}
    have hmono : Monotone A_seq := fun _ _ h12 ↦
      subset_iInter₂ fun n hn ↦ iInter₂_subset n (h12.trans hn)
    have hsub_ae : ∀ᵐ y ∂ν, y ∈ {y | d < ‖H y‖ₑ} → y ∈ ⋃ N, A_seq N := by
      filter_upwards [hlim] with y hy hdy
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (((continuous_eNorm.tendsto (H y)).comp hy).eventually (isOpen_Ioi.mem_nhds hdy))
      exact mem_iUnion.mpr ⟨N, mem_iInter₂.mpr hN⟩
    obtain ⟨N, hN⟩ := lt_iSup_iff.mp (hd.trans_le (hmono.measure_iUnion ▸ measure_mono_ae hsub_ae))
    rw [Filter.liminf_eq_iSup_iInf_of_nat]
    refine hcd.trans_le (le_iSup_of_le N (le_iInf₂ fun n hn ↦ ?_))
    exact (ν.lt_decreasingRearrangement_iff.mpr
      (hN.trans_le (measure_mono (iInter₂_subset n hn)))).le
  set c : ℝ := (r⁻¹).toReal
  rcases eq_or_ne α ∞ with rfl | hαtop
  · rw [eLorentzNorm_top_right H hr0 ν]
    refine iSup₂_le fun s (hs : 0 < s) ↦ ?_
    calc ENNReal.ofReal s ^ c * ν.decreasingRearrangement (‖H ·‖ₑ) s
        ≤ ENNReal.ofReal s ^ c *
            Filter.liminf (fun N ↦ ν.decreasingRearrangement (‖H_seq N ·‖ₑ) s) atTop :=
          mul_le_mul' le_rfl (hrearr s)
      _ ≤ M := by
          rw [Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.mul_iSup]
          refine iSup_le fun N ↦ ?_
          have hle_N : ENNReal.ofReal s ^ c *
              (⨅ n ≥ N, ν.decreasingRearrangement (‖H_seq n ·‖ₑ) s) ≤
              ENNReal.ofReal s ^ c * ν.decreasingRearrangement (‖H_seq N ·‖ₑ) s :=
            mul_le_mul' le_rfl (iInf₂_le N le_rfl)
          exact hle_N.trans ((le_biSup
            (fun u ↦ ENNReal.ofReal u ^ c * ν.decreasingRearrangement (‖H_seq N ·‖ₑ) u) hs).trans
            ((eLorentzNorm_top_right (H_seq N) hr0 ν).symm.trans_le (hbdd N)))
  · have hβ : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
    rw [eLorentzNorm_eq_lintegral_rpow H hr0 hα0 hαtop ν]
    set g_seq : ℕ → ℝ → ℝ≥0∞ := fun N s ↦
      (ENNReal.ofReal s ^ c * ν.decreasingRearrangement (‖H_seq N ·‖ₑ) s) ^ α.toReal *
        (ENNReal.ofReal s)⁻¹
    have hg_meas : ∀ N, Measurable (g_seq N) := fun N ↦
      (((ENNReal.measurable_ofReal.pow_const c).mul
        (ν.measurable_decreasingRearrangement _)).pow_const α.toReal).mul
          ENNReal.measurable_ofReal.inv
    have hpt : ∀ s : ℝ, 0 < s →
        (ENNReal.ofReal s ^ c * ν.decreasingRearrangement (‖H ·‖ₑ) s) ^ α.toReal *
          (ENNReal.ofReal s)⁻¹ ≤ Filter.liminf (fun N ↦ g_seq N s) atTop := fun s _ ↦ by
      rw [Filter.liminf_eq_iSup_iInf_of_nat]
      have h1 : (ENNReal.ofReal s ^ c *
          (⨆ N, ⨅ n ≥ N, ν.decreasingRearrangement (‖H_seq n ·‖ₑ) s)) ^ α.toReal *
          (ENNReal.ofReal s)⁻¹ ≤
          ⨆ N, ⨅ n ≥ N, g_seq n s := by
        rw [ENNReal.mul_iSup, ENNReal.iSup_rpow_of_pos hβ, ENNReal.iSup_mul]
        refine iSup_mono fun N ↦ ?_
        refine le_iInf₂ fun n hn ↦ mul_le_mul' (ENNReal.rpow_le_rpow
          (mul_le_mul' le_rfl (iInf₂_le n hn)) hβ.le) le_rfl
      exact (mul_le_mul' (ENNReal.rpow_le_rpow
        (mul_le_mul' le_rfl (by simpa [Filter.liminf_eq_iSup_iInf_of_nat] using hrearr s))
        hβ.le) le_rfl).trans h1
    have hint_le : (∫⁻ s in Ioi (0 : ℝ),
        (ENNReal.ofReal s ^ c * ν.decreasingRearrangement (‖H ·‖ₑ) s) ^ α.toReal *
          (ENNReal.ofReal s)⁻¹) ≤
        Filter.liminf (fun N ↦ ∫⁻ s in Ioi (0 : ℝ), g_seq N s) atTop :=
      (setLIntegral_mono (Measurable.liminf hg_meas) fun s hs ↦ hpt s hs).trans
        (lintegral_liminf_le hg_meas)
    refine (ENNReal.rpow_le_rpow hint_le ENNReal.toReal_nonneg).trans ?_
    rw [Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.iSup_rpow_of_pos
      (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hαtop) (ENNReal.inv_ne_top.mpr hα0))]
    refine iSup_le fun N ↦ ?_
    have hle_N : (⨅ n ≥ N, ∫⁻ s in Ioi (0 : ℝ), g_seq n s) ^ (α⁻¹).toReal ≤
        (∫⁻ s in Ioi (0 : ℝ), g_seq N s) ^ (α⁻¹).toReal :=
      ENNReal.rpow_le_rpow (iInf₂_le N le_rfl) ENNReal.toReal_nonneg
    exact hle_N.trans ((eLorentzNorm_eq_lintegral_rpow (H_seq N) hr0 hα0 hαtop ν).symm.trans_le
      (hbdd N))


/-- Truncated `N`-bit binary expansion of `t ∈ [0, 1]`. -/
def dyadicBitSum (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    let s := dyadicBitSum t n
    if s + (2 : ℝ) ^ (-(n : ℝ) - 1) ≤ t then s + (2 : ℝ) ^ (-(n : ℝ) - 1) else s

/-- Zero-bit base case of `dyadicBitSum`. -/
@[simp, grind =]
theorem dyadicBitSum_zero (t : ℝ) : dyadicBitSum t 0 = 0 := by rfl

/-- Successor step of `dyadicBitSum`. -/
theorem dyadicBitSum_succ (t : ℝ) (n : ℕ) :
    dyadicBitSum t (n + 1) =
      if dyadicBitSum t n + (2 : ℝ) ^ (-(n : ℝ) - 1) ≤ t
      then dyadicBitSum t n + (2 : ℝ) ^ (-(n : ℝ) - 1)
      else dyadicBitSum t n := by rfl

/-- Binary bit predicate for the `n`-th dyadic digit of `t`. -/
def dyadicBitPred (n : ℕ) (t : ℝ) : Prop :=
  dyadicBitSum t n + (2 : ℝ) ^ (-(n : ℝ) - 1) ≤ t

/-- Definitional characterization of `dyadicBitPred`. -/
@[simp, grind =]
theorem dyadicBitPred_iff (n : ℕ) (t : ℝ) :
    dyadicBitPred n t ↔ dyadicBitSum t n + (2 : ℝ) ^ (-(n : ℝ) - 1) ≤ t := by rfl

private lemma measurable_dyadicBitSum :
    ∀ n : ℕ, Measurable (fun t : ℝ ↦ dyadicBitSum t n)
  | 0 => measurable_const
  | n + 1 => by
    have ih := measurable_dyadicBitSum n
    have hset : MeasurableSet {t : ℝ | dyadicBitSum t n + (2 : ℝ) ^ (-(n : ℝ) - 1) ≤ t} :=
      measurableSet_le (ih.add measurable_const) measurable_id
    exact Measurable.ite hset (ih.add measurable_const) ih

/-- Measurability of `{t | dyadicBitPred n t}`. -/
theorem measurableSet_dyadicBitPred (n : ℕ) :
    MeasurableSet {t : ℝ | dyadicBitPred n t} :=
  measurableSet_le ((measurable_dyadicBitSum n).add measurable_const) measurable_id

/-- Indicator-sum representation of `dyadicBitSum t N`. -/
theorem dyadicBitSum_eq_sum (t : ℝ) (N : ℕ) :
    dyadicBitSum t N =
      ∑ n ∈ Finset.range N, (2 : ℝ) ^ (-(n : ℝ) - 1) *
        ({s : ℝ | dyadicBitPred n s}.indicator (1 : ℝ → ℝ) t) := by
  induction N with
  | zero => simp [dyadicBitSum]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    dsimp [dyadicBitSum, dyadicBitPred]
    by_cases h : dyadicBitSum t N + (2 : ℝ) ^ (-(N : ℝ) - 1) ≤ t <;> simp [h]

/-- Approximation bounds `0 ≤ dyadicBitSum t N ≤ t` and `t - dyadicBitSum t N ≤ 2^{-N}`
on `[0, 1]`. -/
theorem dyadicBitSum_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ N : ℕ, 0 ≤ dyadicBitSum t N ∧ dyadicBitSum t N ≤ t ∧
      t - dyadicBitSum t N ≤ (2 : ℝ) ^ (-(N : ℝ))
  | 0 => ⟨le_rfl, ht0, by simpa [dyadicBitSum] using ht1⟩
  | N + 1 => by
    obtain ⟨h0, hle, hgap⟩ := dyadicBitSum_bounds ht0 ht1 N
    set b : ℝ := (2 : ℝ) ^ (-(N : ℝ) - 1)
    have hb : 0 < b := Real.rpow_pos_of_pos two_pos _
    have hb2 : b + b = (2 : ℝ) ^ (-(N : ℝ)) := by
      calc b + b = 2 * (2 : ℝ) ^ (-(N : ℝ) - 1) := (two_mul b).symm
        _ = (2 : ℝ) ^ (1 + (-(N : ℝ) - 1)) := by rw [Real.rpow_add two_pos, Real.rpow_one]
        _ = (2 : ℝ) ^ (-(N : ℝ)) := by congr 1; ring
    have hb_eq : (2 : ℝ) ^ (-((N + 1 : ℕ) : ℝ)) = b := by congr 1; push_cast; ring
    dsimp [dyadicBitSum]; rw [hb_eq]
    split_ifs with h
    · exact ⟨add_nonneg h0 hb.le, h, by linarith⟩
    · exact ⟨h0, hle, by linarith⟩

/-- Finite nonzero-fiber decomposition of a real-valued `SimpleFunc`. -/
theorem simpleFunc_sum_fibers {X : Type*} [MeasurableSpace X] (f : SimpleFunc X ℝ) :
    (f : X → ℝ) = ∑ c ∈ f.range.filter (· ≠ 0), c • ((f ⁻¹' {c}).indicator (1 : X → ℝ)) := by
  ext x; rw [Finset.sum_apply]
  by_cases hx : f x = 0
  · rw [hx, Finset.sum_eq_zero]
    intro c hc
    have hne : x ∉ (f : X → ℝ) ⁻¹' {c} := fun h ↦ (Finset.mem_filter.mp hc).2 (hx ▸ h.symm)
    simp [Set.indicator_of_notMem hne]
  · have hmem : f x ∈ f.range.filter (· ≠ 0) :=
      Finset.mem_filter.mpr ⟨f.mem_range_self x, hx⟩
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro c _ hc_ne
      have hne : x ∉ (f : X → ℝ) ⁻¹' {c} := fun h ↦ hc_ne h.symm
      simp [Set.indicator_of_notMem hne]
    · exact fun h ↦ absurd hmem h

/-- Bilinear expansion over finite sums. -/
theorem bilinear_finset_sum_apply {X₁ X₂ Y α β : Type*}
    (T : (X₁ → ℝ) →ₗ[ℝ] (X₂ → ℝ) →ₗ[ℝ] (Y → ℝ))
    (s : Finset α) (t : Finset β) (c : α → ℝ) (d : β → ℝ)
    (u : α → X₁ → ℝ) (v : β → X₂ → ℝ) (y : Y) :
    T (∑ a ∈ s, c a • u a) (∑ b ∈ t, d b • v b) y =
      ∑ a ∈ s, ∑ b ∈ t, (c a * d b) * T (u a) (v b) y := by
  rw [map_sum T, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul T, LinearMap.smul_apply, map_sum (T (u a)), Finset.smul_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Termwise limit of a finite sum of real sequences. -/
theorem tendsto_finset_sum_real {α : Type*} (s : Finset α)
    {F : α → ℕ → ℝ} {L : α → ℝ} (h : ∀ a ∈ s, Tendsto (F a) atTop (𝓝 (L a))) :
    Tendsto (fun N ↦ ∑ a ∈ s, F a N) atTop (𝓝 (∑ a ∈ s, L a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- Pointwise `eNorm` monotonicity of `eLorentzNorm`. -/
theorem eLorentzNorm_mono_enorm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {h₁ h₂ : X → ℝ} (hle : ∀ x, ‖h₁ x‖ₑ ≤ ‖h₂ x‖ₑ) (p' q' : ℝ≥0∞) :
    eLorentzNorm h₁ p' q' μ ≤ eLorentzNorm h₂ p' q' μ := by
  rcases eq_or_ne p' 0 with rfl | hp0
  · simp [eLorentzNorm_exponent_zero_left]
  rcases eq_or_ne q' 0 with rfl | hq0
  · simp [eLorentzNorm_exponent_zero_right]
  have hdec : ∀ s : ℝ, μ.decreasingRearrangement (‖h₁ ·‖ₑ) s ≤
      μ.decreasingRearrangement (‖h₂ ·‖ₑ) s := μ.decreasingRearrangement_mono hle
  rcases eq_or_ne q' ∞ with rfl | hqtop
  · rw [eLorentzNorm_top_right h₁ hp0 μ, eLorentzNorm_top_right h₂ hp0 μ]
    exact iSup₂_mono fun s _ ↦ mul_le_mul' le_rfl (hdec s)
  · rw [eLorentzNorm_eq_lintegral_rpow h₁ hp0 hq0 hqtop μ,
      eLorentzNorm_eq_lintegral_rpow h₂ hp0 hq0 hqtop μ]
    exact ENNReal.rpow_le_rpow
      (setLIntegral_mono' measurableSet_Ioi fun s _ ↦
        mul_le_mul' (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (hdec s)) ENNReal.toReal_nonneg)
          le_rfl)
      ENNReal.toReal_nonneg


end ThreePointInterpolation

end Papers.arxiv_2603_15962
