module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.FiniteType
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Doubling vs. Finite Type and Infinitely Flat Nondoubling Example

This module formalizes Remark `rem:infinite-flat-nondoubling` of Section 2.6
(`20_terminal_geometry_RGM-EN.tex`) of `arXiv:2609.20643`:

1. `exists_quantitativeFiniteTypeData_of_smooth_doubling`: for a $C^\infty$ convex planar curve
   $\Gamma$ with no affine subarcs (`ContDiffOn ℝ ⊤ Γ.angle Γ.paramDomain`), local doubling of
   $\mu_\kappa$ rules out infinite-order curvature zeros, forces the curvature zero set to be
   finite, and automatically produces `T : Γ.QuantitativeFiniteTypeData` with
   `T.mStar = T.maxOrder`.
2. `infiniteFlatCurve`: the explicit unit-speed $C^\infty$ convex planar curve on $[0, 1]$ with
   curvature $\kappa(s) = e^{-1/(s - 1/2)^2}$ (`0` at $s = 1/2$), no affine subarcs, infinite-order
   curvature vanishing at $s = 1/2$ (`iteratedDeriv_infiniteFlatCurvature_half`), exact intrinsic
   ball turning-measure asymptotic $\mu_\kappa(B_\Gamma(\gamma(1/2), r)) \asymp r^3 e^{-1/r^2}$
   (`turningMeasure_infiniteFlatCurve_asymp`), and failure of `IsLocallyDoubling` for every $D$
   (`not_isLocallyDoubling_infiniteFlatCurve`).

All proofs use standard Lean axioms.

## Source correspondence

- `20_terminal_geometry_RGM-EN.tex`.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace Polynomial
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-! ### 1. Smooth Doubling Implies Quantitative Finite Type (`rem:infinite-flat-nondoubling`) -/

private lemma mem_Icc_of_mem_uIcc {a b x y z : ℝ} (hx : x ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) (hz : z ∈ Set.uIcc x y) : z ∈ Set.Icc a b := by
  rcases Set.mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

private lemma mem_uIcc_of_mem_uIcc_left {x y u z : ℝ} (hu : u ∈ Set.uIcc x y)
    (hz : z ∈ Set.uIcc x u) : z ∈ Set.uIcc x y :=
  mem_Icc_of_mem_uIcc Set.left_mem_uIcc hu hz

/-- Exact Cauchy-MVT Taylor Lagrange formula on a closed interval `[a, b]` when the first `m`
iterated derivatives at `x₀ ∈ [a, b]` vanish. -/
private lemma exists_iteratedDerivWithin_eq_of_forall_lt_zero {a b : ℝ} (hab : a < b)
    (m : ℕ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f (Set.Icc a b))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b)
    (hzero : ∀ j < m, iteratedDerivWithin j f (Set.Icc a b) x₀ = 0)
    (x : ℝ) (hx : x ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.uIcc x₀ x,
      f x * (m.factorial : ℝ) = (x - x₀) ^ m * iteratedDerivWithin m f (Set.Icc a b) ξ := by
  induction m generalizing f x with
  | zero => exact ⟨x, Set.right_mem_uIcc, by simp⟩
  | succ m ih =>
      have hf0 : f x₀ = 0 := by simpa using hzero 0 (Nat.zero_lt_succ m)
      rcases eq_or_ne x₀ x with rfl | hne
      · refine ⟨x₀, Set.left_mem_uIcc, ?_⟩
        simp [hf0]
      · set lo := min x₀ x
        set hi := max x₀ x
        have hlo_lt_hi : lo < hi := min_lt_max.mpr hne
        have huIcc_sub : Set.Icc lo hi ⊆ Set.Icc a b :=
          Set.Icc_subset_Icc (le_min hx₀.1 hx.1) (max_le hx₀.2 hx.2)
        set g := derivWithin f (Set.Icc a b)
        have huniq : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
        have hf_diff : DifferentiableOn ℝ f (Set.Icc a b) :=
          hf.differentiableOn (by exact_mod_cast Nat.succ_ne_zero m)
        have hg_cd : ContDiffOn ℝ m g (Set.Icc a b) :=
          hf.derivWithin huniq (by norm_cast)
        have hf_deriv_ioo : ∀ u ∈ Set.Ioo lo hi, HasDerivAt f (g u) u := by
          intro u hu
          have hu_ab : u ∈ Set.Ioo a b :=
            ⟨lt_of_le_of_lt (le_min hx₀.1 hx.1) hu.1,
              lt_of_lt_of_le hu.2 (max_le hx₀.2 hx.2)⟩
          exact ((hf_diff u (Set.Ioo_subset_Icc_self hu_ab)).hasDerivWithinAt).hasDerivAt
            (Icc_mem_nhds hu_ab.1 hu_ab.2)
        let p : ℝ → ℝ := fun t ↦ (t - x₀) ^ (m + 1)
        have hp_all : ∀ (k : ℕ) (u : ℝ),
            HasDerivAt (fun t : ℝ ↦ (t - x₀) ^ (k + 1))
              (((k + 1 : ℕ) : ℝ) * (u - x₀) ^ k) u := by
          intro k u
          induction k with
          | zero => simpa using (hasDerivAt_id u).sub_const x₀
          | succ j ihj =>
            have hmul := ihj.mul ((hasDerivAt_id u).sub_const x₀)
            have hfun : ((fun t ↦ (t - x₀) ^ (j + 1)) * fun x ↦ id x - x₀) =
                fun t ↦ (t - x₀) ^ (j + 2) := by ext t; simp [pow_succ]
            have hval : ((j + 1 : ℕ) : ℝ) * (u - x₀) ^ j * (id u - x₀) +
                (u - x₀) ^ (j + 1) * 1 = ((j + 2 : ℕ) : ℝ) * (u - x₀) ^ (j + 1) := by
              simp only [id_eq, pow_succ]; push_cast; ring
            rwa [hfun, hval] at hmul
        have hp_deriv : ∀ u ∈ Set.Ioo lo hi,
            HasDerivAt p (((m + 1 : ℕ) : ℝ) * (u - x₀) ^ m) u := fun u _ ↦ hp_all m u
        have hp_cont : ContinuousOn p (Set.Icc lo hi) :=
          ((continuous_id.sub continuous_const).pow (m + 1)).continuousOn
        obtain ⟨u, hu_ioo, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
          g hlo_lt_hi (hf.continuousOn.mono huIcc_sub) hf_deriv_ioo
          p (fun u ↦ ((m + 1 : ℕ) : ℝ) * (u - x₀) ^ m) hp_cont hp_deriv
        have hrel : (x - x₀) ^ (m + 1) * g u =
            f x * (((m + 1 : ℕ) : ℝ) * (u - x₀) ^ m) := by
          rcases lt_or_gt_of_ne hne.symm with hlt | hgt
          · have hmin : lo = x := min_eq_right hlt.le
            have hmax : hi = x₀ := max_eq_left hlt.le
            rw [hmin, hmax] at hratio
            simp only [p, sub_self, zero_pow (Nat.succ_ne_zero m), hf0, zero_sub, neg_mul]
              at hratio
            linarith
          · have hmin : lo = x₀ := min_eq_left hgt.le
            have hmax : hi = x := max_eq_right hgt.le
            rw [hmin, hmax] at hratio
            simp only [p, sub_self, zero_pow (Nat.succ_ne_zero m), hf0, sub_zero] at hratio
            linarith
        have hu_ab : u ∈ Set.Icc a b := huIcc_sub (Set.Ioo_subset_Icc_self hu_ioo)
        have hg_zero : ∀ j < m, iteratedDerivWithin j g (Set.Icc a b) x₀ = 0 := by
          intro j hj
          rw [← iteratedDerivWithin_succ']
          exact hzero (j + 1) (Nat.succ_lt_succ hj)
        obtain ⟨ξ, hξ_u, hξ_eq⟩ := ih hg_cd hg_zero u hu_ab
        have hu_ne : u - x₀ ≠ 0 := sub_ne_zero.mpr fun hu_eq ↦ by
          rcases lt_or_gt_of_ne hne.symm with hlt | hgt
          · have hmax : hi = x₀ := max_eq_left hlt.le
            linarith [hu_ioo.2]
          · have hmin : lo = x₀ := min_eq_left hgt.le
            linarith [hu_ioo.1]
        have hξ_mem : ξ ∈ Set.uIcc x₀ x :=
          mem_uIcc_of_mem_uIcc_left (Set.Ioo_subset_Icc_self hu_ioo) hξ_u
        refine ⟨ξ, hξ_mem, ?_⟩
        rw [iteratedDerivWithin_succ']
        have hpow_ne : (u - x₀) ^ m ≠ 0 := pow_ne_zero m hu_ne
        apply mul_right_cancel₀ hpow_ne
        calc f x * ((m + 1).factorial : ℝ) * (u - x₀) ^ m
            = f x * (((m + 1 : ℕ) : ℝ) * (u - x₀) ^ m) * (m.factorial : ℝ) := by
                rw [Nat.factorial_succ, Nat.cast_mul]; ring
          _ = (x - x₀) ^ (m + 1) * (g u * (m.factorial : ℝ)) := by
                rw [← hrel]; ring
          _ = (x - x₀) ^ (m + 1) *
                ((u - x₀) ^ m * iteratedDerivWithin m g (Set.Icc a b) ξ) := by
                rw [hξ_eq]
          _ = (x - x₀) ^ (m + 1) * iteratedDerivWithin m g (Set.Icc a b) ξ *
                (u - x₀) ^ m := by ring

/-- Remark `rem:infinite-flat-nondoubling`, Part 1: for a $C^\infty$ convex planar curve $\Gamma$
with no affine subarcs (`ContDiffOn ℝ ⊤ Γ.angle Γ.paramDomain`), local doubling of $\mu_\kappa$
rules out infinite-order curvature zeros and guarantees the existence of quantitative finite-type
data $\mathfrak{T}$ with $m_* = m_{\max}(\Gamma)$. -/
theorem exists_quantitativeFiniteTypeData_of_smooth_doubling (Γ : ConvexPlanarCurve)
    {D : ℝ} (hsmooth : ContDiffOn ℝ (↑(⊤ : ℕ∞)) Γ.angle Γ.paramDomain)
    (hD : Γ.IsLocallyDoubling D) :
    ∃ T : Γ.QuantitativeFiniteTypeData, T.mStar = T.maxOrder := by
  set aJ : ℝ := if Γ.isClosed then -Γ.length else 0
  set bJ : ℝ := if Γ.isClosed then 2 * Γ.length else Γ.length
  set J : Set ℝ := Set.Icc aJ bJ
  have habJ : aJ < bJ := by
    dsimp [aJ, bJ]; split_ifs <;> linarith [Γ.length_pos]
  have hI_sub_J : Set.Icc 0 Γ.length ⊆ J := by
    intro t ht; dsimp [J, aJ, bJ]; split_ifs
    · exact ⟨by linarith [ht.1, Γ.length_pos], by linarith [ht.2, Γ.length_pos]⟩
    · exact ht
  have hJ_sub_dom : J ⊆ Γ.paramDomain := by
    rw [ConvexPlanarCurve.paramDomain_def]
    dsimp [J, aJ, bJ]; split_ifs
    · exact Set.subset_univ _
    · exact Subset.rfl
  have huniqJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc habJ
  have hκ_smooth : ContDiffOn ℝ (↑(⊤ : ℕ∞)) Γ.curvature J := by
    have hd : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (derivWithin Γ.angle J) J :=
      (hsmooth.mono hJ_sub_dom).derivWithin huniqJ (by simp)
    refine hd.congr fun t ht ↦ ?_
    exact (((Γ.hasDerivWithinAt_angle (hJ_sub_dom ht)).mono hJ_sub_dom).derivWithin
      (huniqJ t ht)).symm
  -- Lift points in `B_Γ(ζ, L / 2)` to parameters in `J` at exact Euclidean distance `|t - t₀|`.
  have hlift_J : ∀ ζ ∈ Γ.carrier, ∀ η ∈ Γ.intrinsicBall ζ (Γ.length / 2),
      ∃ t ∈ J, Γ.pos t = η ∧ Γ.curvature t = Γ.curvatureAt η ∧
        |t - Γ.paramOf ζ| = Γ.intrinsicDist η ζ := by
    intro ζ hζ η hη
    rw [ConvexPlanarCurve.intrinsicBall_def, Set.mem_ofPred_eq] at hη
    set t₀ := Γ.paramOf ζ
    set s := Γ.paramOf η
    have ht₀ : t₀ ∈ Set.Icc 0 Γ.length := Γ.paramOf_mem_Icc hζ
    have hs : s ∈ Set.Icc 0 Γ.length := Γ.paramOf_mem_Icc hη.1
    have hpos_s : Γ.pos s = η := Γ.pos_paramOf hη.1
    have hcurv_s : Γ.curvature s = Γ.curvatureAt η := by
      rw [← hpos_s, Γ.curvatureAt_pos hs]
    have hd_eq : Γ.intrinsicDist η ζ = Γ.paramDist s t₀ := by
      rw [← hpos_s, ← Γ.pos_paramOf hζ, Γ.intrinsicDist_pos hs ht₀]
    by_cases hc : Γ.isClosed = true
    · have hmin := Γ.paramDist_eq_min_of_closed hc ht₀ hs
      rw [hmin] at hd_eq
      rcases le_or_gt |t₀ - s| (Γ.length / 2) with hle | hgt
      · refine ⟨s, hI_sub_J hs, hpos_s, hcurv_s, ?_⟩
        rw [hd_eq, abs_sub_comm, min_eq_left (by linarith)]
      · rcases le_or_gt t₀ s with hts | hst
        · refine ⟨s - Γ.length, ?_, ?_, ?_, ?_⟩
          · dsimp [J, aJ, bJ]; simp only [hc, ↓reduceIte]
            exact ⟨by linarith [hs.1], by linarith [hs.2, Γ.length_pos]⟩
          · have hp := Γ.periodic_pos hc (s - Γ.length)
            rw [sub_add_cancel] at hp; exact hp.symm.trans hpos_s
          · have hk := Γ.periodic_curvature hc (s - Γ.length)
            rw [sub_add_cancel] at hk; exact hk.symm.trans hcurv_s
          · have habs : |t₀ - s| = s - t₀ := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
            rw [hd_eq, habs, min_eq_right (by linarith),
              show s - Γ.length - t₀ = -(Γ.length - (s - t₀)) by ring, abs_neg,
              abs_of_nonneg (by linarith [hs.2, ht₀.1])]
        · refine ⟨s + Γ.length, ?_, ?_, ?_, ?_⟩
          · dsimp [J, aJ, bJ]; simp only [hc, ↓reduceIte]
            exact ⟨by linarith [hs.1, Γ.length_pos], by linarith [hs.2]⟩
          · rw [Γ.periodic_pos hc s, hpos_s]
          · rw [Γ.periodic_curvature hc s, hcurv_s]
          · have habs : |t₀ - s| = t₀ - s := abs_of_nonneg (sub_nonneg.mpr hst.le)
            rw [hd_eq, habs, min_eq_right (by linarith),
              show s + Γ.length - t₀ = Γ.length - (t₀ - s) by ring,
              abs_of_nonneg (by linarith [hs.1, ht₀.2])]
    · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
      refine ⟨s, hI_sub_J hs, hpos_s, hcurv_s, ?_⟩
      rw [hd_eq, ConvexPlanarCurve.paramDist_def]
      simp [hcf]
  -- Step 1: No point of `Γ` has all iterated derivatives of `Γ.curvature` vanishing.
  have hfinite_order : ∀ ζ ∈ Γ.carrier,
      ∃ m : ℕ, iteratedDerivWithin m Γ.curvature J (Γ.paramOf ζ) ≠ 0 := by
    intro ζ hζ
    by_contra hall
    push Not at hall
    set t₀ := Γ.paramOf ζ
    have ht₀_J : t₀ ∈ J := hI_sub_J (Γ.paramOf_mem_Icc hζ)
    set Q_D := Real.logb 2 D
    have hD1 : 1 ≤ D := (Γ.isLocallyDoubling_iff D).mp hD |>.1
    set q : ℕ := ⌊Q_D⌋₊ + 2
    have hq_cd : ContDiffOn ℝ q Γ.curvature J := hκ_smooth.of_le (by simp)
    have hcont_dq : ContinuousOn (fun u ↦ |iteratedDerivWithin q Γ.curvature J u|) J :=
      continuous_abs.comp_continuousOn
        (hκ_smooth.continuousOn_iteratedDerivWithin (by simp) huniqJ)
    obtain ⟨u_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀_J⟩ hcont_dq
    set M := max 1 (|iteratedDerivWithin q Γ.curvature J u_max| / (q.factorial : ℝ))
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hcurv_le_J : ∀ t ∈ J, Γ.curvature t ≤ M * |t - t₀| ^ q := by
      intro t ht
      obtain ⟨ξ, hξ_u, hξ_eq⟩ := exists_iteratedDerivWithin_eq_of_forall_lt_zero habJ q hq_cd
        ht₀_J (fun j _ ↦ hall j) t ht
      have hξ_J : ξ ∈ J := mem_Icc_of_mem_uIcc ht₀_J ht hξ_u
      have hnn : 0 ≤ Γ.curvature t := Γ.curvature_nonneg (hJ_sub_dom ht)
      have hfac_pos : (0 : ℝ) < q.factorial := Nat.cast_pos.mpr (Nat.factorial_pos q)
      have habs_eq : Γ.curvature t * (q.factorial : ℝ) =
          |t - t₀| ^ q * |iteratedDerivWithin q Γ.curvature J ξ| := by
        have := congrArg abs hξ_eq
        rwa [abs_mul, abs_of_nonneg hnn, abs_of_pos hfac_pos, abs_mul, abs_pow] at this
      have hbd_ξ : |iteratedDerivWithin q Γ.curvature J ξ| / (q.factorial : ℝ) ≤ M :=
        (div_le_div_of_nonneg_right (hmax hξ_J) hfac_pos.le).trans (le_max_right _ _)
      have hdiv_eq : Γ.curvature t =
          |t - t₀| ^ q * (|iteratedDerivWithin q Γ.curvature J ξ| / (q.factorial : ℝ)) := by
        rw [mul_div_assoc', eq_div_iff hfac_pos.ne']
        exact habs_eq
      calc Γ.curvature t
          = |t - t₀| ^ q * (|iteratedDerivWithin q Γ.curvature J ξ| / (q.factorial : ℝ)) :=
            hdiv_eq
        _ ≤ |t - t₀| ^ q * M := mul_le_mul_of_nonneg_left hbd_ξ (by positivity)
        _ = M * |t - t₀| ^ q := mul_comm _ _
    set r₀ := min Γ.structuralRadius (Γ.length / 4)
    have hr₀_pos : 0 < r₀ := lt_min Γ.structuralRadius_pos (by linarith [Γ.length_pos])
    have hmu_r₀_pos : 0 < (Γ.turningMeasure (Γ.intrinsicBall ζ r₀)).toReal :=
      ENNReal.toReal_pos (Γ.turningMeasure_intrinsicBall_pos_of_pos hζ hr₀_pos).ne'
        (Γ.turningMeasure_ne_top _)
    set c₀ := D⁻¹ * (Γ.turningMeasure (Γ.intrinsicBall ζ r₀)).toReal / r₀ ^ Q_D
    have hc₀_pos : 0 < c₀ := by
      have hDpos : 0 < D := by linarith
      positivity
    set r := min (min r₀ 1) (c₀ / (4 * M))
    have hr_pos : 0 < r := lt_min (lt_min hr₀_pos zero_lt_one) (by positivity)
    have hr_le_r₀ : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hr_le1 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hr_le_c : r ≤ c₀ / (4 * M) := min_le_right _ _
    have hlg := Γ.doubling_lower_growth hD ζ hζ r r₀ hr_pos hr_le_r₀
      ((min_le_left _ _).trans (by linarith [Γ.structuralRadius_pos]))
    have hlo : c₀ * r ^ Q_D ≤ (Γ.turningMeasure (Γ.intrinsicBall ζ r)).toReal := by
      rw [le_div_iff₀ hmu_r₀_pos, Real.div_rpow hr_pos.le hr₀_pos.le] at hlg
      calc c₀ * r ^ Q_D
          = D⁻¹ * (r ^ Q_D / r₀ ^ Q_D) *
              (Γ.turningMeasure (Γ.intrinsicBall ζ r₀)).toReal := by dsimp [c₀]; ring
        _ ≤ (Γ.turningMeasure (Γ.intrinsicBall ζ r)).toReal := hlg
    have hhi : (Γ.turningMeasure (Γ.intrinsicBall ζ r)).toReal ≤ 2 * M * r ^ (q + 1) := by
      set t₀' := Γ.paramOf ζ
      have ht₀'_I : t₀' ∈ Set.Icc 0 Γ.length := Γ.paramOf_mem_Icc hζ
      have hball_eq : Γ.turningMeasure (Γ.intrinsicBall ζ r) =
          ∫⁻ s in Γ.paramBall t₀' r, ENNReal.ofReal (Γ.curvature s) := by
        rw [← Γ.pos_paramOf hζ, Γ.turningMeasure_intrinsicBall_pos ht₀'_I r,
          ConvexPlanarCurve.paramTurningMeasure_def, ConvexPlanarCurve.arcLengthMeasure_def,
          withDensity_apply _ (Γ.measurableSet_paramBall t₀' r),
          Measure.restrict_restrict (Γ.measurableSet_paramBall t₀' r),
          Set.inter_eq_left.mpr (Γ.paramBall_subset_Icc t₀' r)]
      have hpt : ∀ s ∈ Γ.paramBall t₀' r, Γ.curvature s ≤ M * r ^ q := by
        intro s hs
        have hη : Γ.pos s ∈ Γ.intrinsicBall ζ r := by
          rw [← Γ.pos_paramOf hζ, Γ.intrinsicBall_pos_eq_image ht₀'_I r]
          exact ⟨s, hs, rfl⟩
        have hη_half : Γ.pos s ∈ Γ.intrinsicBall ζ (Γ.length / 2) :=
          Γ.intrinsicBall_mono
            (hr_le_r₀.trans ((min_le_right _ _).trans (by linarith [Γ.length_pos]))) hη
        obtain ⟨t, ht_J, _, hcurv_t, hdist_t⟩ := hlift_J ζ hζ (Γ.pos s) hη_half
        rw [ConvexPlanarCurve.intrinsicBall_def, Set.mem_ofPred_eq] at hη
        rw [← Γ.curvatureAt_pos (Γ.paramBall_subset_Icc t₀' r hs), ← hcurv_t]
        refine (hcurv_le_J t ht_J).trans ?_
        rw [hdist_t, Γ.intrinsicDist_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by rw [ConvexPlanarCurve.intrinsicDist_def]; exact Γ.paramDist_nonneg _ _) hη.2.le _)
          hM_pos.le
      have hv := Γ.paramBall_volume_bounds_of_two_mul_le ht₀'_I hr_pos
        (by linarith [hr_le_r₀, min_le_right Γ.structuralRadius (Γ.length / 4)])
      have hvol_fin : volume (Γ.paramBall t₀' r) < ⊤ :=
        lt_of_le_of_lt (measure_mono (Γ.paramBall_subset_Icc t₀' r))
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      have hhi_enn : Γ.turningMeasure (Γ.intrinsicBall ζ r) ≤
          ENNReal.ofReal (2 * M * r ^ (q + 1)) := by
        rw [hball_eq]
        calc ∫⁻ s in Γ.paramBall t₀' r, ENNReal.ofReal (Γ.curvature s)
            ≤ ∫⁻ _s in Γ.paramBall t₀' r, ENNReal.ofReal (M * r ^ q) :=
              setLIntegral_mono' (Γ.measurableSet_paramBall t₀' r) fun s hs ↦
                ENNReal.ofReal_le_ofReal (hpt s hs)
          _ = ENNReal.ofReal (M * r ^ q) * volume (Γ.paramBall t₀' r) :=
              setLIntegral_const _ _
          _ = ENNReal.ofReal ((M * r ^ q) * (volume (Γ.paramBall t₀' r)).toReal) := by
              conv_lhs => rw [← ENNReal.ofReal_toReal hvol_fin.ne]
              rw [← ENNReal.ofReal_mul (mul_nonneg hM_pos.le (pow_nonneg hr_pos.le q))]
          _ ≤ ENNReal.ofReal (2 * M * r ^ (q + 1)) := by
              apply ENNReal.ofReal_le_ofReal
              calc (M * r ^ q) * (volume (Γ.paramBall t₀' r)).toReal
                  ≤ (M * r ^ q) * (2 * r) :=
                    mul_le_mul_of_nonneg_left hv.2
                      (mul_nonneg hM_pos.le (pow_nonneg hr_pos.le q))
                _ = 2 * M * r ^ (q + 1) := by rw [pow_succ]; ring
      have hnn_rhs : 0 ≤ 2 * M * r ^ (q + 1) :=
        mul_nonneg (mul_nonneg (by norm_num) hM_pos.le) (pow_nonneg hr_pos.le (q + 1))
      exact (ENNReal.toReal_ofReal hnn_rhs) ▸
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi_enn
    have hpow_cmp : r ^ (q + 1) ≤ r * r ^ Q_D := by
      have hq_ge : Q_D ≤ (q : ℝ) := by
        have hlt_fl : Q_D < (⌊Q_D⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q_D
        dsimp [q]; push_cast; linarith
      have hrq_le : r ^ q ≤ r ^ Q_D := by
        rw [← Real.rpow_natCast r q]
        exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 hq_ge
      rw [pow_succ, mul_comm (r ^ q) r]
      exact mul_le_mul_of_nonneg_left hrq_le hr_pos.le
    have hineq : c₀ * r ^ Q_D ≤ (2 * M * r) * r ^ Q_D := by
      calc c₀ * r ^ Q_D ≤ (Γ.turningMeasure (Γ.intrinsicBall ζ r)).toReal := hlo
        _ ≤ 2 * M * r ^ (q + 1) := hhi
        _ ≤ 2 * M * (r * r ^ Q_D) := mul_le_mul_of_nonneg_left hpow_cmp (by positivity)
        _ = (2 * M * r) * r ^ Q_D := by ring
    have hle_c₀ : c₀ ≤ 2 * M * r :=
      le_of_mul_le_mul_right hineq (Real.rpow_pos_of_pos hr_pos Q_D)
    have h2M_lt : 2 * M * r ≤ c₀ / 2 := by
      have := mul_le_mul_of_nonneg_left hr_le_c (show (0 : ℝ) ≤ 2 * M by positivity)
      calc 2 * M * r ≤ 2 * M * (c₀ / (4 * M)) := this
        _ = c₀ / 2 := by field_simp; ring
    linarith
  -- Step 2: Local Taylor power comparability around each zero `ζ ∈ Z`.
  set Z : Set (EuclideanSpace ℝ (Fin 2)) := {ξ ∈ Γ.carrier | Γ.curvatureAt ξ = 0}
  have hlocal_zero : ∀ ζ ∈ Z, ∃ (m : ℕ) (δ A₀ : ℝ),
      1 ≤ m ∧ 0 < δ ∧ δ ≤ Γ.length / 4 ∧ 1 ≤ A₀ ∧
      ∀ η ∈ Γ.intrinsicBall ζ δ,
        A₀⁻¹ * Γ.intrinsicDist η ζ ^ m ≤ Γ.curvatureAt η ∧
          Γ.curvatureAt η ≤ A₀ * Γ.intrinsicDist η ζ ^ m := by
    intro ζ hζZ
    have hζ : ζ ∈ Γ.carrier := hζZ.1
    set t₀ := Γ.paramOf ζ
    have ht₀_I : t₀ ∈ Set.Icc 0 Γ.length := Γ.paramOf_mem_Icc hζ
    have ht₀_J : t₀ ∈ J := hI_sub_J ht₀_I
    classical
    let m : ℕ := Nat.find (hfinite_order ζ hζ)
    have hm_spec : iteratedDerivWithin m Γ.curvature J t₀ ≠ 0 :=
      Nat.find_spec (hfinite_order ζ hζ)
    have hm_min : ∀ j < m, iteratedDerivWithin j Γ.curvature J t₀ = 0 := fun j hj ↦ by
      by_contra hne
      exact Nat.find_min (hfinite_order ζ hζ) hj hne
    have hm_ge1 : 1 ≤ m := by
      by_contra hlt1
      have hm0 : m = 0 := by omega
      apply hm_spec
      rw [hm0, iteratedDerivWithin_zero]
      have h1 : Γ.curvature t₀ = Γ.curvatureAt ζ := by
        rw [← Γ.curvatureAt_pos ht₀_I, Γ.pos_paramOf hζ]
      rw [h1, hζZ.2]
    set c := |iteratedDerivWithin m Γ.curvature J t₀|
    have hc_pos : 0 < c := abs_pos.mpr hm_spec
    have hcont_dm : ContinuousOn (fun u ↦ |iteratedDerivWithin m Γ.curvature J u|) J :=
      continuous_abs.comp_continuousOn
        (hκ_smooth.continuousOn_iteratedDerivWithin (by simp) huniqJ)
    rw [Metric.continuousOn_iff] at hcont_dm
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hcont_dm t₀ ht₀_J (c / 2) (half_pos hc_pos)
    set δ := min δ₀ (Γ.length / 4)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (by linarith [Γ.length_pos])
    set A₀ := max 1 (max ((2 * c) / (m.factorial : ℝ)) ((2 * (m.factorial : ℝ)) / c))
    have hA₀_ge1 : 1 ≤ A₀ := le_max_left _ _
    refine ⟨m, δ, A₀, hm_ge1, hδ_pos, min_le_right _ _, hA₀_ge1, ?_⟩
    intro η hη
    have hη_half : η ∈ Γ.intrinsicBall ζ (Γ.length / 2) :=
      Γ.intrinsicBall_mono ((min_le_right _ _).trans (by linarith [Γ.length_pos])) hη
    obtain ⟨t, ht_J, _, hcurv_t, hdist_t⟩ := hlift_J ζ hζ η hη_half
    have hm_cd : ContDiffOn ℝ m Γ.curvature J := hκ_smooth.of_le (by simp)
    obtain ⟨ξ, hξ_u, hξ_eq⟩ := exists_iteratedDerivWithin_eq_of_forall_lt_zero habJ m hm_cd
      ht₀_J hm_min t ht_J
    have hξ_J : ξ ∈ J := mem_Icc_of_mem_uIcc ht₀_J ht_J hξ_u
    have hξ_dist : dist ξ t₀ < δ₀ := by
      rw [Real.dist_eq]
      have h1 : |ξ - t₀| ≤ |t - t₀| := by
        rcases Set.mem_uIcc.mp hξ_u with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
          linarith
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2), abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
          linarith
      rw [hdist_t, Γ.intrinsicDist_comm] at h1
      rw [ConvexPlanarCurve.intrinsicBall_def, Set.mem_ofPred_eq] at hη
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hη.2 (min_le_left _ _))
    have hclose := hδ₀ ξ hξ_J hξ_dist
    rw [Real.dist_eq, abs_lt] at hclose
    have hdm_bounds : c / 2 ≤ |iteratedDerivWithin m Γ.curvature J ξ| ∧
        |iteratedDerivWithin m Γ.curvature J ξ| ≤ 2 * c :=
      ⟨by linarith [hclose.1], by linarith [hclose.2]⟩
    have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hnn : 0 ≤ Γ.curvature t := Γ.curvature_nonneg (hJ_sub_dom ht_J)
    have habs_eq : Γ.curvature t =
        (|iteratedDerivWithin m Γ.curvature J ξ| / (m.factorial : ℝ)) * |t - t₀| ^ m := by
      have h1 := congrArg abs hξ_eq
      rw [abs_mul, abs_of_nonneg hnn, abs_of_pos hfac_pos, abs_mul, abs_pow] at h1
      rw [← eq_div_iff hfac_pos.ne'] at h1
      rw [h1]; ring
    rw [← hcurv_t, habs_eq, hdist_t]
    have hd_nn : 0 ≤ Γ.intrinsicDist η ζ ^ m :=
      pow_nonneg (by rw [ConvexPlanarCurve.intrinsicDist_def]; exact Γ.paramDist_nonneg _ _) m
    constructor
    · have h1 : A₀⁻¹ ≤ (c / 2) / (m.factorial : ℝ) := by
        have hle : (2 * (m.factorial : ℝ)) / c ≤ A₀ :=
          (le_max_right _ _).trans (le_max_right _ _)
        have hinv := inv_anti₀ (by positivity) hle
        rwa [inv_div, show c / (2 * (m.factorial : ℝ)) = (c / 2) / (m.factorial : ℝ) by ring]
          at hinv
      exact mul_le_mul_of_nonneg_right
        (h1.trans (div_le_div_of_nonneg_right hdm_bounds.1 hfac_pos.le)) hd_nn
    · have h2 : (2 * c) / (m.factorial : ℝ) ≤ A₀ :=
        (le_max_left _ _).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right
        ((div_le_div_of_nonneg_right hdm_bounds.2 hfac_pos.le).trans h2) hd_nn
  -- Step 3: Compactness + isolated zeros imply `Z` is finite.
  have hZ_finite : Z.Finite := by
    set Z_I := {t ∈ Set.Icc 0 Γ.length | Γ.curvature t = 0}
    have hZ_img : Z = Γ.pos '' Z_I := by
      ext ξ
      simp only [Z, Z_I, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hξ, h0⟩
        refine ⟨Γ.paramOf ξ, ⟨Γ.paramOf_mem_Icc hξ, ?_⟩, Γ.pos_paramOf hξ⟩
        have hc := Γ.curvatureAt_pos (Γ.paramOf_mem_Icc hξ)
        rw [Γ.pos_paramOf hξ, h0] at hc
        exact hc.symm
      · rintro ⟨t, ⟨ht, h0⟩, rfl⟩
        exact ⟨by rw [ConvexPlanarCurve.carrier_def]; exact ⟨t, ht, rfl⟩,
          by rw [Γ.curvatureAt_pos ht, h0]⟩
    have hZ_I_closed : IsClosed Z_I := by
      have h1 : ContinuousOn Γ.curvature (Set.Icc 0 Γ.length) :=
        Γ.continuousOn_curvature.mono Γ.Icc_subset_paramDomain
      rw [continuousOn_iff_isClosed] at h1
      obtain ⟨C, hC_closed, hC_eq⟩ := h1 {0} isClosed_singleton
      have heq : Z_I = C ∩ Set.Icc 0 Γ.length := by
        ext t; have := Set.ext_iff.mp hC_eq t
        simp only [Z_I, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff] at this ⊢
        tauto
      rw [heq]
      exact hC_closed.inter isClosed_Icc
    have hZ_I_compact : IsCompact Z_I :=
      isCompact_Icc.of_isClosed_subset hZ_I_closed fun _ ht ↦ ht.1
    have hiso : ∀ t ∈ Z_I,
        ∃ r > 0, Z_I ∩ Metric.ball t r ⊆ {t, t + Γ.length, t - Γ.length} := by
      intro t ht
      have hpos_Z : Γ.pos t ∈ Z := by
        rw [hZ_img]; exact ⟨t, ht, rfl⟩
      obtain ⟨m, δ, A₀, _, hδ_pos, _, hA₀_ge1, hloc⟩ := hlocal_zero (Γ.pos t) hpos_Z
      refine ⟨δ, hδ_pos, ?_⟩
      rintro s ⟨hs_ZI, hs_ball⟩
      rw [Metric.mem_ball, Real.dist_eq] at hs_ball
      have hη_ball : Γ.pos s ∈ Γ.intrinsicBall (Γ.pos t) δ := by
        rw [ConvexPlanarCurve.intrinsicBall_def, Set.mem_ofPred_eq]
        refine ⟨by rw [ConvexPlanarCurve.carrier_def]; exact ⟨s, hs_ZI.1, rfl⟩, ?_⟩
        rw [Γ.intrinsicDist_pos ht.1 hs_ZI.1]
        exact (Γ.paramDist_le_abs t s).trans_lt (by rwa [abs_sub_comm])
      have hc_lo := (hloc (Γ.pos s) hη_ball).1
      rw [Γ.curvatureAt_pos hs_ZI.1, hs_ZI.2] at hc_lo
      have hA₀_pos : 0 < A₀ := lt_of_lt_of_le zero_lt_one hA₀_ge1
      have hd0 : Γ.intrinsicDist (Γ.pos s) (Γ.pos t) = 0 := by
        by_contra hne
        have hpos_d : 0 < Γ.intrinsicDist (Γ.pos s) (Γ.pos t) :=
          lt_of_le_of_ne (by rw [ConvexPlanarCurve.intrinsicDist_def]; exact Γ.paramDist_nonneg _ _)
            (Ne.symm hne)
        have : 0 < A₀⁻¹ * Γ.intrinsicDist (Γ.pos s) (Γ.pos t) ^ m := by positivity
        linarith
      rw [Γ.intrinsicDist_pos hs_ZI.1 ht.1] at hd0
      by_cases hc : Γ.isClosed = true
      · rw [Γ.paramDist_eq_min_of_closed hc ht.1 hs_ZI.1] at hd0
        rcases min_choice |t - s| (Γ.length - |t - s|) with hmin | hmin <;> rw [hmin] at hd0
        · have : s = t := by linarith [abs_eq_zero.mp hd0]
          simp [this]
        · have habs : |t - s| = Γ.length := by linarith
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1
          · right; right; linarith
          · right; left; linarith
      · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
        rw [ConvexPlanarCurve.paramDist_def] at hd0
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hd0
        have : s = t := sub_eq_zero.mp (abs_eq_zero.mp hd0)
        simp [this]
    choose rad hrad_pos hrad_sub using hiso
    obtain ⟨F, hF_cover⟩ := hZ_I_compact.elim_finite_subcover
      (fun t : Z_I ↦ Metric.ball (t : ℝ) (rad t.1 t.2))
      (fun _ ↦ Metric.isOpen_ball)
      (fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hrad_pos t ht)⟩)
    have hZ_I_fin : Z_I.Finite := by
      refine Set.Finite.subset
        (F.finite_toSet.biUnion fun t _ ↦
          (Set.finite_singleton (t : ℝ)).union
            ((Set.finite_singleton ((t : ℝ) + Γ.length)).union
              (Set.finite_singleton ((t : ℝ) - Γ.length)))) ?_
      intro s hs
      have hmem := hF_cover hs
      rw [Set.mem_iUnion₂] at hmem
      rcases hmem with ⟨t, htF, hsb⟩
      exact Set.mem_biUnion htF (hrad_sub t.1 t.2 ⟨hs, hsb⟩)
    rw [hZ_img]
    exact hZ_I_fin.image Γ.pos
  -- Step 4: Assemble `QuantitativeFiniteTypeData` with `mStar = maxOrder`.
  classical
  let Z_fin : Finset (EuclideanSpace ℝ (Fin 2)) := hZ_finite.toFinset
  set nFlat := Z_fin.card
  let e : Fin nFlat ≃ Z_fin := Z_fin.equivFin.symm
  let flatPoint : Fin nFlat → EuclideanSpace ℝ (Fin 2) := fun j ↦ (e j).1
  have hfp_mem_Z : ∀ j, flatPoint j ∈ Z := fun j ↦ hZ_finite.mem_toFinset.mp (e j).2
  have hfp_inj : Function.Injective flatPoint := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hrange_fp : Z = Set.range flatPoint := by
    ext ξ
    constructor
    · intro hξ
      have hmem : ξ ∈ Z_fin := hZ_finite.mem_toFinset.mpr hξ
      exact ⟨e.symm ⟨ξ, hmem⟩, by simp [flatPoint]⟩
    · rintro ⟨j, rfl⟩
      exact hfp_mem_Z j
  choose ord δ_loc A_loc hord_ge1 hδ_loc_pos _ hA_loc_ge1 hloc_bounds using
    fun j : Fin nFlat ↦ hlocal_zero (flatPoint j) (hfp_mem_Z j)
  have hdist_pos_pair : ∀ i j : Fin nFlat, i ≠ j →
      0 < Γ.intrinsicDist (flatPoint i) (flatPoint j) := by
    intro i j hij
    by_contra hle
    have h0 : Γ.intrinsicDist (flatPoint i) (flatPoint j) = 0 :=
      le_antisymm (not_lt.mp hle)
        (by rw [ConvexPlanarCurve.intrinsicDist_def]; exact Γ.paramDist_nonneg _ _)
    apply hij
    apply hfp_inj
    have hi_mem : flatPoint i ∈ Γ.carrier := (hfp_mem_Z i).1
    have hj_mem : flatPoint j ∈ Γ.carrier := (hfp_mem_Z j).1
    rw [← Γ.pos_paramOf hi_mem, ← Γ.pos_paramOf hj_mem]
    congr 1
    have hti := Γ.paramOf_mem_fundDomain hi_mem
    have htj := Γ.paramOf_mem_fundDomain hj_mem
    rw [ConvexPlanarCurve.intrinsicDist_def] at h0
    by_cases hc : Γ.isClosed = true
    · have hti_I := Γ.fundDomain_subset_Icc hti
      have htj_I := Γ.fundDomain_subset_Icc htj
      rw [Γ.paramDist_eq_min_of_closed hc htj_I hti_I] at h0
      rw [ConvexPlanarCurve.fundDomain_def] at hti htj
      simp only [hc, ↓reduceIte] at hti htj
      rcases min_choice |Γ.paramOf (flatPoint j) - Γ.paramOf (flatPoint i)|
          (Γ.length - |Γ.paramOf (flatPoint j) - Γ.paramOf (flatPoint i)|) with hm | hm <;>
        rw [hm] at h0
      · exact (sub_eq_zero.mp (abs_eq_zero.mp h0)).symm
      · have habs : |Γ.paramOf (flatPoint j) - Γ.paramOf (flatPoint i)| = Γ.length := by linarith
        rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1 <;>
          linarith [hti.1, hti.2, htj.1, htj.2]
    · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
      rw [ConvexPlanarCurve.paramDist_def] at h0
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h0
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  let pairSet : Finset (Fin nFlat × Fin nFlat) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let r_sep : ℝ :=
    if hne : pairSet.Nonempty then
      pairSet.inf' hne (fun p ↦ Γ.intrinsicDist (flatPoint p.1) (flatPoint p.2) / 8)
    else Γ.length / 8
  have hr_sep_pos : 0 < r_sep := by
    dsimp [r_sep]; split_ifs with hne
    · rw [Finset.lt_inf'_iff]; intro p hp
      exact div_pos (hdist_pos_pair p.1 p.2 (Finset.mem_filter.mp hp).2) (by norm_num)
    · exact div_pos Γ.length_pos (by norm_num)
  let r_loc_min : ℝ :=
    if hne : (Finset.univ : Finset (Fin nFlat)).Nonempty then
      Finset.univ.inf' hne (fun j ↦ δ_loc j / 4)
    else Γ.length / 8
  have hr_loc_pos : 0 < r_loc_min := by
    dsimp [r_loc_min]; split_ifs with hne
    · rw [Finset.lt_inf'_iff]; intro j _; exact div_pos (hδ_loc_pos j) (by norm_num)
    · exact div_pos Γ.length_pos (by norm_num)
  set rFt := min (Γ.length / 8) (min r_sep r_loc_min)
  have hrFt_pos : 0 < rFt := lt_min (div_pos Γ.length_pos (by norm_num))
    (lt_min hr_sep_pos hr_loc_pos)
  have h8rFt : 8 * rFt ≤ Γ.length := by
    have : rFt ≤ Γ.length / 8 := min_le_left _ _
    linarith
  have h4rFt_le_δ : ∀ j, 4 * rFt ≤ δ_loc j := by
    intro j
    have hne : (Finset.univ : Finset (Fin nFlat)).Nonempty := ⟨j, Finset.mem_univ j⟩
    have h1 : rFt ≤ r_loc_min := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : r_loc_min ≤ δ_loc j / 4 := by
      dsimp [r_loc_min]; simp only [hne, ↓reduceDIte]; exact Finset.inf'_le _ (Finset.mem_univ j)
    linarith
  have hdisj_balls : Pairwise fun i j ↦
      Disjoint (Γ.intrinsicBall (flatPoint i) (4 * rFt))
        (Γ.intrinsicBall (flatPoint j) (4 * rFt)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro η hηi hηj
    rw [ConvexPlanarCurve.intrinsicBall_def, Set.mem_ofPred_eq] at hηi hηj
    have hp_mem : (i, j) ∈ pairSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hne : pairSet.Nonempty := ⟨(i, j), hp_mem⟩
    have h1 : rFt ≤ r_sep := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : r_sep ≤ Γ.intrinsicDist (flatPoint i) (flatPoint j) / 8 := by
      dsimp [r_sep]; simp only [hne, ↓reduceDIte]; exact Finset.inf'_le _ hp_mem
    have htri := Γ.intrinsicDist_triangle (flatPoint i) η (flatPoint j)
    rw [Γ.intrinsicDist_comm η (flatPoint j)] at htri
    linarith [hηi.2, hηj.2]
  -- Away curvature bounds via compactness of `K_away`.
  set K_away : Set ℝ := Set.Icc 0 Γ.length ∩
    ⋂ j : Fin nFlat, {s : ℝ | rFt ≤ Γ.paramDist (Γ.paramOf (flatPoint j)) s}
  have hK_compact : IsCompact K_away := by
    refine isCompact_Icc.of_isClosed_subset ?_ fun _ hs ↦ hs.1
    exact isClosed_Icc.inter (isClosed_iInter fun j ↦
      isClosed_le continuous_const (Γ.continuous_paramDist_right _))
  have haway_ex : ∃ A_away ≥ 1, ∀ ξ ∈ Γ.carrier,
      (∀ j, ξ ∉ Γ.intrinsicBall (flatPoint j) rFt) →
        A_away⁻¹ ≤ Γ.curvatureAt ξ ∧ Γ.curvatureAt ξ ≤ A_away := by
    by_cases hKne : K_away.Nonempty
    · have hcont_K : ContinuousOn Γ.curvature K_away :=
        Γ.continuousOn_curvature.mono fun _ ht ↦ Γ.Icc_subset_paramDomain ht.1
      obtain ⟨t_min, ht_min, hmin⟩ := hK_compact.exists_isMinOn hKne hcont_K
      obtain ⟨t_max, ht_max, hmax⟩ := hK_compact.exists_isMaxOn hKne hcont_K
      have hpos_min : 0 < Γ.curvature t_min := by
        have hnn := Γ.curvature_nonneg (Γ.Icc_subset_paramDomain ht_min.1)
        refine lt_of_le_of_ne hnn fun h0 ↦ ?_
        have hmemZ : Γ.pos t_min ∈ Z :=
          ⟨by rw [ConvexPlanarCurve.carrier_def]; exact ⟨t_min, ht_min.1, rfl⟩,
            by rw [Γ.curvatureAt_pos ht_min.1, h0.symm]⟩
        rw [hrange_fp] at hmemZ
        rcases hmemZ with ⟨j, hj_eq⟩
        have hdist_ge : rFt ≤ Γ.paramDist (Γ.paramOf (flatPoint j)) t_min :=
          Set.mem_iInter.mp ht_min.2 j
        have hd0 : Γ.paramDist (Γ.paramOf (flatPoint j)) t_min = 0 := by
          rw [← Γ.intrinsicDist_pos (Γ.paramOf_mem_Icc (hfp_mem_Z j).1) ht_min.1,
            Γ.pos_paramOf (hfp_mem_Z j).1, ← hj_eq, ConvexPlanarCurve.intrinsicDist_def,
            ConvexPlanarCurve.paramDist_self]
        linarith
      set A_away := max 1 (max (Γ.curvature t_min)⁻¹ (Γ.curvature t_max))
      refine ⟨A_away, le_max_left _ _, fun ξ hξ hnot ↦ ?_⟩
      set s := Γ.paramOf ξ
      have hs_I : s ∈ Set.Icc 0 Γ.length := Γ.paramOf_mem_Icc hξ
      have hs_K : s ∈ K_away := by
        refine ⟨hs_I, Set.mem_iInter.mpr fun j ↦ ?_⟩
        by_contra hlt
        rw [Set.mem_ofPred_eq, not_le] at hlt
        apply hnot j
        rw [ConvexPlanarCurve.intrinsicBall_def, Set.mem_ofPred_eq]
        refine ⟨hξ, ?_⟩
        rw [ConvexPlanarCurve.intrinsicDist_def]
        exact hlt
      have hcurv_eq : Γ.curvatureAt ξ = Γ.curvature s := by
        rw [← Γ.pos_paramOf hξ, Γ.curvatureAt_pos hs_I]
      rw [hcurv_eq]
      have hA_pos : 0 < A_away := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      constructor
      · have hle : (Γ.curvature t_min)⁻¹ ≤ A_away :=
          (le_max_left _ _).trans (le_max_right _ _)
        have hinv := inv_anti₀ (inv_pos.mpr hpos_min) hle
        rw [inv_inv] at hinv
        exact hinv.trans (hmin hs_K)
      · exact (hmax hs_K).trans ((le_max_right _ _).trans (le_max_right _ _))
    · refine ⟨1, le_rfl, fun ξ hξ hnot ↦ ?_⟩
      exfalso
      apply hKne
      refine ⟨Γ.paramOf ξ, Γ.paramOf_mem_Icc hξ, Set.mem_iInter.mpr fun j ↦ ?_⟩
      by_contra hlt
      rw [Set.mem_ofPred_eq, not_le] at hlt
      apply hnot j
      rw [ConvexPlanarCurve.intrinsicBall_def, Set.mem_ofPred_eq]
      refine ⟨hξ, ?_⟩
      rw [ConvexPlanarCurve.intrinsicDist_def]
      exact hlt
  obtain ⟨A_away, hA_away_ge1, haway_bounds⟩ := haway_ex
  let A_loc_max : ℝ :=
    if hne : (Finset.univ : Finset (Fin nFlat)).Nonempty then
      Finset.univ.sup' hne A_loc
    else 1
  set aFt := max A_away A_loc_max
  have haFt_ge1 : 1 ≤ aFt := hA_away_ge1.trans (le_max_left _ _)
  have haFt_pos : 0 < aFt := lt_of_lt_of_le zero_lt_one haFt_ge1
  set mStar := (Finset.univ : Finset (Fin nFlat)).sup ord
  let T : Γ.QuantitativeFiniteTypeData := {
    nStar := nFlat
    mStar := mStar
    rFt := rFt
    aFt := aFt
    rFt_pos := hrFt_pos
    eight_mul_rFt_le := h8rFt
    one_le_aFt := haFt_ge1
    nFlat := nFlat
    nFlat_le := le_rfl
    flatPoint := flatPoint
    order := ord
    flatPoint_mem := fun j ↦ (hfp_mem_Z j).1
    zeroSet_eq := hrange_fp
    pairwiseDisjoint_balls := hdisj_balls
    order_bounds := fun j ↦ ⟨hord_ge1 j, Finset.le_sup (Finset.mem_univ j)⟩
    curvature_near_flat := fun j ξ hξ ↦ by
      have hξ_δ : ξ ∈ Γ.intrinsicBall (flatPoint j) (δ_loc j) :=
        Γ.intrinsicBall_mono (h4rFt_le_δ j) hξ
      have hb := hloc_bounds j ξ hξ_δ
      have hne : (Finset.univ : Finset (Fin nFlat)).Nonempty := ⟨j, Finset.mem_univ j⟩
      have hAj_le : A_loc j ≤ aFt := by
        refine le_trans ?_ (le_max_right _ _)
        dsimp [A_loc_max]; simp only [hne, ↓reduceDIte]
        exact Finset.le_sup' A_loc (Finset.mem_univ j)
      have hAj_pos : 0 < A_loc j := lt_of_lt_of_le zero_lt_one (hA_loc_ge1 j)
      have hd_nn : 0 ≤ Γ.intrinsicDist ξ (flatPoint j) ^ ord j :=
        pow_nonneg (by rw [ConvexPlanarCurve.intrinsicDist_def]; exact Γ.paramDist_nonneg _ _) _
      exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hAj_pos hAj_le) hd_nn).trans hb.1,
        hb.2.trans (mul_le_mul_of_nonneg_right hAj_le hd_nn)⟩
    curvature_away := fun ξ hξ hnot ↦ by
      have hb := haway_bounds ξ hξ hnot
      have hle : A_away ≤ aFt := le_max_left _ _
      have hpos : 0 < A_away := lt_of_lt_of_le zero_lt_one hA_away_ge1
      exact ⟨(inv_anti₀ hpos hle).trans hb.1, hb.2.trans hle⟩
  }
  refine ⟨T, ?_⟩
  rw [ConvexPlanarCurve.QuantitativeFiniteTypeData.maxOrder_def]

/-! ### 2. Infinitely Flat `C^∞` Convex Nondoubling Curve (`rem:infinite-flat-nondoubling`) -/

/-- Infinitely flat curvature model $\kappa(s) = e^{-1/(s - 1/2)^2}$ (`0` at $s = 1/2$). -/
noncomputable def infiniteFlatCurvature (s : ℝ) : ℝ :=
  expNegInvGlue ((s - 1 / 2) ^ 2)

/-- Definitional unfolding of `infiniteFlatCurvature`. -/
lemma infiniteFlatCurvature_def (s : ℝ) :
    infiniteFlatCurvature s = expNegInvGlue ((s - 1 / 2) ^ 2) := by rfl

lemma contDiff_infiniteFlatCurvature {n : ℕ∞} :
    ContDiff ℝ n infiniteFlatCurvature := by
  have hfun : infiniteFlatCurvature = fun s ↦ expNegInvGlue ((s - 1 / 2) ^ 2) :=
    funext infiniteFlatCurvature_def
  rw [hfun]
  have hsq : ContDiff ℝ n (fun s : ℝ ↦ (s - 1 / 2) ^ 2) := by
    simpa using ((contDiff_id (𝕜 := ℝ)).sub (contDiff_const (c := (1 / 2 : ℝ)))).pow 2
  exact expNegInvGlue.contDiff.comp hsq

lemma infiniteFlatCurvature_nonneg (s : ℝ) : 0 ≤ infiniteFlatCurvature s :=
  expNegInvGlue.nonneg _

lemma infiniteFlatCurvature_le_one (s : ℝ) : infiniteFlatCurvature s ≤ 1 := by
  rw [infiniteFlatCurvature_def]
  rcases eq_or_ne s (1 / 2) with rfl | hne
  · simp [expNegInvGlue.zero]
  · have hpos : 0 < (s - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    simp only [expNegInvGlue, not_le.mpr hpos, ↓reduceIte]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr hpos.le))

@[simp]
lemma infiniteFlatCurvature_half : infiniteFlatCurvature 2⁻¹ = 0 := by
  simp [infiniteFlatCurvature_def, ← one_div, expNegInvGlue.zero]

lemma infiniteFlatCurvature_pos_of_ne {s : ℝ} (hs : s ≠ 1 / 2) :
    0 < infiniteFlatCurvature s :=
  expNegInvGlue.pos_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hs))

/-- Tangent angle $\vartheta(t) = \int_0^t \kappa(s)\,\mathrm{d}s$ of `infiniteFlatCurve`. -/
noncomputable def infiniteFlatAngle (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, infiniteFlatCurvature s

/-- Definitional unfolding of `infiniteFlatAngle`. -/
lemma infiniteFlatAngle_def (t : ℝ) :
    infiniteFlatAngle t = ∫ s in (0 : ℝ)..t, infiniteFlatCurvature s := by rfl

@[simp]
lemma infiniteFlatAngle_zero : infiniteFlatAngle 0 = 0 := by
  simp [infiniteFlatAngle_def]

lemma hasDerivAt_infiniteFlatAngle (t : ℝ) :
    HasDerivAt infiniteFlatAngle (infiniteFlatCurvature t) t := by
  have hfun : infiniteFlatAngle = fun x ↦ ∫ s in (0 : ℝ)..x, infiniteFlatCurvature s :=
    funext infiniteFlatAngle_def
  rw [hfun]
  have hc := contDiff_infiniteFlatCurvature (n := 0).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

lemma contDiff_infiniteFlatAngle : ContDiff ℝ (↑(⊤ : ℕ∞)) infiniteFlatAngle := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.mpr
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_infiniteFlatAngle t).continuousAt)
  | succ m _ =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_infiniteFlatAngle t).differentiableAt, by simp, ?_⟩
    have hderiv : deriv infiniteFlatAngle = infiniteFlatCurvature :=
      funext fun t ↦ (hasDerivAt_infiniteFlatAngle t).deriv
    rw [hderiv]
    exact contDiff_infiniteFlatCurvature (n := m)

lemma infiniteFlatAngle_bounds_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ infiniteFlatAngle t ∧ infiniteFlatAngle t ≤ 1 := by
  have hc := contDiff_infiniteFlatCurvature (n := 0).continuous
  rw [infiniteFlatAngle_def]
  constructor
  · exact intervalIntegral.integral_nonneg ht.1 fun u _ ↦ infiniteFlatCurvature_nonneg u
  · calc ∫ s in (0 : ℝ)..t, infiniteFlatCurvature s
        ≤ ∫ _s in (0 : ℝ)..t, (1 : ℝ) :=
          intervalIntegral.integral_mono_on ht.1 (hc.intervalIntegrable 0 t)
            intervalIntegrable_const fun u _ ↦ infiniteFlatCurvature_le_one u
      _ = t := by simp
      _ ≤ 1 := ht.2

/-- Unit-speed position $\gamma(t) = \int_0^t (\cos \vartheta(s), \sin \vartheta(s))\,\mathrm{d}s$
of `infiniteFlatCurve`. -/
noncomputable def infiniteFlatPos (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (∫ s in (0 : ℝ)..t, Real.cos (infiniteFlatAngle s))
    (∫ s in (0 : ℝ)..t, Real.sin (infiniteFlatAngle s))

/-- Explicit $C^\infty$ convex planar curve on $[0, 1]$ with curvature $e^{-1/(s - 1/2)^2}$ and
no affine subarcs (Remark `rem:infinite-flat-nondoubling`). -/
noncomputable def infiniteFlatCurve : ConvexPlanarCurve where
  length := 1
  length_pos := zero_lt_one
  isClosed := false
  pos := infiniteFlatPos
  angle := infiniteFlatAngle
  contDiff_angle := by
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (contDiff_infiniteFlatAngle.of_le (by norm_num)).contDiffOn
  hasDeriv_pos := by
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro t _
    have hang_cont := contDiff_infiniteFlatAngle.continuous
    have hc_cos : Continuous (fun s ↦ Real.cos (infiniteFlatAngle s)) :=
      Real.continuous_cos.comp hang_cont
    have hc_sin : Continuous (fun s ↦ Real.sin (infiniteFlatAngle s)) :=
      Real.continuous_sin.comp hang_cont
    have hd1 : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, Real.cos (infiniteFlatAngle s))
        (Real.cos (infiniteFlatAngle t)) t :=
      intervalIntegral.integral_hasDerivAt_right (hc_cos.intervalIntegrable 0 t)
        (hc_cos.stronglyMeasurableAtFilter volume (𝓝 t)) hc_cos.continuousAt
    have hd2 : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, Real.sin (infiniteFlatAngle s))
        (Real.sin (infiniteFlatAngle t)) t :=
      intervalIntegral.integral_hasDerivAt_right (hc_sin.intervalIntegrable 0 t)
        (hc_sin.stronglyMeasurableAtFilter volume (𝓝 t)) hc_sin.continuousAt
    have hvec : infiniteFlatPos = fun x ↦
        (∫ s in (0 : ℝ)..x, Real.cos (infiniteFlatAngle s)) • planeVec 1 0 +
          (∫ s in (0 : ℝ)..x, Real.sin (infiniteFlatAngle s)) • planeVec 0 1 := by
      ext x i; fin_cases i <;> simp [infiniteFlatPos, planeVec_def]
    have htarget : unitVec (infiniteFlatAngle t) =
        Real.cos (infiniteFlatAngle t) • planeVec 1 0 +
          Real.sin (infiniteFlatAngle t) • planeVec 0 1 := by
      ext i; fin_cases i <;> simp [unitVec_def, planeVec_def]
    rw [hvec, htarget]
    exact ((hd1.smul_const (planeVec 1 0)).add (hd2.smul_const (planeVec 0 1))).hasDerivWithinAt
  strictMono_angle := by
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro a _ b _ hab
    have hc := contDiff_infiniteFlatCurvature (n := 0).continuous
    have hdiff : infiniteFlatAngle b - infiniteFlatAngle a =
        ∫ s in a..b, infiniteFlatCurvature s := by
      rw [infiniteFlatAngle_def, infiniteFlatAngle_def]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) 0 a) (hc.intervalIntegrable (μ := volume) a b)]
    set mid : ℝ := if (a + b) / 2 = 1 / 2 then (a + 1 / 2) / 2 else (a + b) / 2
    have hmid_mem : mid ∈ Set.Icc a b := by
      dsimp [mid]; split_ifs with heq <;> constructor <;> linarith
    have hmid_ne : mid ≠ 1 / 2 := by
      dsimp [mid]; split_ifs with heq
      · intro h; linarith
      · exact heq
    have hpos : 0 < ∫ s in a..b, infiniteFlatCurvature s :=
      intervalIntegral.integral_pos hab hc.continuousOn
        (fun u _ ↦ infiniteFlatCurvature_nonneg u)
        ⟨mid, hmid_mem, infiniteFlatCurvature_pos_of_ne hmid_ne⟩
    linarith
  total_turning_le := by
    rw [infiniteFlatAngle_zero, sub_zero]
    have hpi3 : 3 < Real.pi := by
      have h := Real.sin_lt (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))
      rw [Real.sin_pi_div_six] at h; linarith
    linarith [(infiniteFlatAngle_bounds_Icc ⟨zero_le_one, le_rfl⟩).2]
  periodic_pos := by simp
  periodic_angle := by simp
  injOn_pos := by
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpi3 : 3 < Real.pi := by
      have h := Real.sin_lt (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))
      rw [Real.sin_pi_div_six] at h; linarith
    have hang_cont := contDiff_infiniteFlatAngle.continuous
    have hc_cos : Continuous (fun s ↦ Real.cos (infiniteFlatAngle s)) :=
      Real.continuous_cos.comp hang_cont
    have hmono_x : StrictMonoOn (fun t ↦ (infiniteFlatPos t) 0) (Set.Icc 0 1) := by
      intro a ha b hb hab
      simp only [infiniteFlatPos, planeVec_zero]
      have hdiff : (∫ s in (0 : ℝ)..b, Real.cos (infiniteFlatAngle s)) -
          (∫ s in (0 : ℝ)..a, Real.cos (infiniteFlatAngle s)) =
          ∫ s in a..b, Real.cos (infiniteFlatAngle s) := by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hc_cos.intervalIntegrable (μ := volume) 0 a)
          (hc_cos.intervalIntegrable (μ := volume) a b)]
      have hcos_pos : ∀ s ∈ Set.Icc a b, 0 < Real.cos (infiniteFlatAngle s) := by
        intro s hs
        have hbd := infiniteFlatAngle_bounds_Icc ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hpos : 0 < ∫ s in a..b, Real.cos (infiniteFlatAngle s) :=
        intervalIntegral.integral_pos hab hc_cos.continuousOn
          (fun u hu ↦ (hcos_pos u (Set.Ioc_subset_Icc_self hu)).le)
          ⟨a, ⟨le_rfl, hab.le⟩, hcos_pos a ⟨le_rfl, hab.le⟩⟩
      linarith
    intro a ha b hb heq
    exact hmono_x.injOn ha hb (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq)

@[simp]
lemma infiniteFlatCurve_length : infiniteFlatCurve.length = 1 := by rfl

@[simp]
lemma infiniteFlatCurve_isClosed : infiniteFlatCurve.isClosed = false := by rfl

@[simp]
lemma infiniteFlatCurve_pos (t : ℝ) : infiniteFlatCurve.pos t = infiniteFlatPos t := by rfl

@[simp]
lemma infiniteFlatCurve_angle (t : ℝ) : infiniteFlatCurve.angle t = infiniteFlatAngle t := by rfl

/-- `infiniteFlatCurve` is $C^\infty$ on its parameter domain. -/
theorem contDiffOn_infiniteFlatCurve_angle :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) infiniteFlatCurve.angle infiniteFlatCurve.paramDomain := by
  rw [ConvexPlanarCurve.paramDomain_def]
  simp only [infiniteFlatCurve_isClosed, Bool.false_eq_true, ↓reduceIte]
  exact contDiff_infiniteFlatAngle.contDiffOn

/-- Scalar curvature of `infiniteFlatCurve` on `[0, 1]` equals `infiniteFlatCurvature`. -/
lemma infiniteFlatCurve_curvature_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    infiniteFlatCurve.curvature t = infiniteFlatCurvature t := by
  rw [ConvexPlanarCurve.curvature_def, ConvexPlanarCurve.paramDomain_def]
  simp only [infiniteFlatCurve_isClosed, Bool.false_eq_true, ↓reduceIte,
    infiniteFlatCurve_length]
  exact (hasDerivAt_infiniteFlatAngle t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)

/-- Infinite-order vanishing of the curvature of `infiniteFlatCurve` at $s = 1 / 2$: every
iterated derivative vanishes at $s = 1 / 2$. -/
theorem iteratedDeriv_infiniteFlatCurvature_half (m : ℕ) :
    iteratedDerivWithin m infiniteFlatCurve.curvature
      infiniteFlatCurve.paramDomain (1 / 2) = 0 := by
  have hdom : infiniteFlatCurve.paramDomain = Set.Icc 0 1 := by
    simp [ConvexPlanarCurve.paramDomain_def]
  rw [hdom]
  have hcongr : iteratedDerivWithin m infiniteFlatCurve.curvature (Set.Icc 0 1) (1 / 2) =
      iteratedDerivWithin m infiniteFlatCurvature (Set.Icc 0 1) (1 / 2) :=
    iteratedDerivWithin_congr (fun t ht ↦ infiniteFlatCurve_curvature_eq ht)
      ⟨by norm_num, by norm_num⟩
  rw [hcongr]
  clear hcongr hdom
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hm_cd : ContDiffOn ℝ m infiniteFlatCurvature (Set.Icc 0 1) :=
      (contDiff_infiniteFlatCurvature (n := m)).contDiffOn
    have hcont : ContinuousOn (iteratedDerivWithin m infiniteFlatCurvature (Set.Icc 0 1))
        (Set.Icc 0 1) :=
      (contDiff_infiniteFlatCurvature (n := ⊤)).contDiffOn.continuousOn_iteratedDerivWithin
        (by simp) (uniqueDiffOn_Icc zero_lt_one)
    by_contra hne
    set c := |iteratedDerivWithin m infiniteFlatCurvature (Set.Icc 0 1) (1 / 2)|
    have hc_pos : 0 < c := abs_pos.mpr hne
    have hcont_abs := continuous_abs.comp_continuousOn hcont
    rw [Metric.continuousOn_iff] at hcont_abs
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_abs (1 / 2) ⟨by norm_num, by norm_num⟩ (c / 2) (half_pos hc_pos)
    have htend : Tendsto
        (fun x : ℝ ↦ (Polynomial.X ^ m).eval (((x - 1 / 2) ^ 2)⁻¹) *
          infiniteFlatCurvature x) (𝓝 (1 / 2)) (𝓝 0) := by
      have hbase := expNegInvGlue.tendsto_polynomial_inv_mul_zero (Polynomial.X ^ m)
      have hsq : Tendsto (fun x : ℝ ↦ (x - 1 / 2) ^ 2) (𝓝 (1 / 2)) (𝓝 0) := by
        have hc_sq : Continuous (fun x : ℝ ↦ (x - 1 / 2) ^ 2) :=
          (continuous_id.sub continuous_const).pow 2
        have h0 : ((1 / 2 : ℝ) - 1 / 2) ^ 2 = 0 := by norm_num
        conv_rhs => rw [← h0]
        exact hc_sq.continuousAt
      exact hbase.comp hsq
    rw [Metric.tendsto_nhds_nhds] at htend
    have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := htend (c / (4 * (m.factorial : ℝ))) (by positivity)
    set ε := min (min (1 / 4 : ℝ) (δ / 2)) (min (δ₁ / 2) 1)
    have hε_pos : 0 < ε := lt_min (lt_min (by norm_num) (half_pos hδ_pos))
      (lt_min (half_pos hδ₁_pos) zero_lt_one)
    have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    set x := (1 / 2 : ℝ) + ε
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := by
      have : ε ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
      dsimp [x]; exact ⟨by linarith, by linarith⟩
    obtain ⟨ξ, hξ_u, hξ_eq⟩ := exists_iteratedDerivWithin_eq_of_forall_lt_zero zero_lt_one m hm_cd
      (x₀ := 1 / 2) ⟨by norm_num, by norm_num⟩ ih x hx_mem
    have hξ_mem : ξ ∈ Set.Icc (0 : ℝ) 1 :=
      mem_Icc_of_mem_uIcc ⟨by norm_num, by norm_num⟩ hx_mem hξ_u
    have hξ_dist : dist ξ (1 / 2) < δ := by
      rw [Real.dist_eq]
      rw [Set.uIcc_of_le (by dsimp [x]; linarith)] at hξ_u
      rw [abs_of_nonneg (by linarith [hξ_u.1])]
      have : ε ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      dsimp [x] at hξ_u; linarith [hξ_u.2]
    have hclose := hδ ξ hξ_mem hξ_dist
    rw [Real.dist_eq, abs_lt] at hclose
    have hdm_ge : c / 2 ≤ |iteratedDerivWithin m infiniteFlatCurvature (Set.Icc 0 1) ξ| := by
      have : (abs ∘ iteratedDerivWithin m infiniteFlatCurvature (Set.Icc 0 1)) ξ =
          |iteratedDerivWithin m infiniteFlatCurvature (Set.Icc 0 1) ξ| := rfl
      have h0 : (abs ∘ iteratedDerivWithin m infiniteFlatCurvature (Set.Icc 0 1)) (1 / 2) = c := rfl
      rw [this, h0] at hclose
      linarith [hclose.1]
    have hx_sub : x - 1 / 2 = ε := by dsimp [x]; ring
    have hlo : (c / (2 * (m.factorial : ℝ))) * ε ^ m ≤ infiniteFlatCurvature x := by
      have h1 := congrArg abs hξ_eq
      rw [abs_mul, abs_of_nonneg (infiniteFlatCurvature_nonneg x), abs_of_pos hfac_pos,
        abs_mul, abs_pow, hx_sub, abs_of_pos hε_pos] at h1
      have hdiv : infiniteFlatCurvature x =
          (|iteratedDerivWithin m infiniteFlatCurvature (Set.Icc 0 1) ξ| /
            (m.factorial : ℝ)) * ε ^ m := by
        field_simp [hfac_pos.ne']
        linarith [h1]
      rw [hdiv]
      calc (c / (2 * (m.factorial : ℝ))) * ε ^ m
          = ((c / 2) / (m.factorial : ℝ)) * ε ^ m := by ring
        _ ≤ (|iteratedDerivWithin m infiniteFlatCurvature (Set.Icc 0 1) ξ| /
              (m.factorial : ℝ)) * ε ^ m :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdm_ge hfac_pos.le)
              (by positivity)
    have hx_dist1 : dist x (1 / 2) < δ₁ := by
      rw [Real.dist_eq, hx_sub, abs_of_pos hε_pos]
      have : ε ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hsmall := hδ₁ hx_dist1
    have heval : (Polynomial.X ^ m : Polynomial ℝ).eval (((x - 1 / 2) ^ 2)⁻¹) =
        (ε ^ (2 * m))⁻¹ := by
      rw [Polynomial.eval_pow, Polynomial.eval_X, hx_sub, inv_pow, ← pow_mul]
    rw [Real.dist_eq, sub_zero, heval,
      abs_of_nonneg (mul_nonneg (by positivity) (infiniteFlatCurvature_nonneg x))] at hsmall
    have hhm : c / (2 * (m.factorial : ℝ)) ≤ (ε ^ (2 * m))⁻¹ * infiniteFlatCurvature x := by
      calc c / (2 * (m.factorial : ℝ))
          ≤ (c / (2 * (m.factorial : ℝ))) * ((ε ^ (2 * m))⁻¹ * ε ^ m) := by
            have hge1 : 1 ≤ (ε ^ (2 * m))⁻¹ * ε ^ m := by
              rw [inv_mul_eq_div, one_le_div (pow_pos hε_pos (2 * m))]
              exact pow_le_pow_of_le_one hε_pos.le hε_le1 (by omega)
            exact le_mul_of_one_le_right (by positivity) hge1
        _ = (ε ^ (2 * m))⁻¹ * ((c / (2 * (m.factorial : ℝ))) * ε ^ m) := by ring
        _ ≤ (ε ^ (2 * m))⁻¹ * infiniteFlatCurvature x :=
            mul_le_mul_of_nonneg_left hlo (by positivity)
    have hc4_pos : 0 < c / (4 * (m.factorial : ℝ)) := by positivity
    have hc2_eq : c / (2 * (m.factorial : ℝ)) = 2 * (c / (4 * (m.factorial : ℝ))) := by ring
    linarith

/-- Exact asymptotic $\mu_\kappa(B_\Gamma(\gamma(1/2), r)) \asymp r^3 e^{-1/r^2}$ on `(0, 1 / 2]`
for `infiniteFlatCurve` (Remark `rem:infinite-flat-nondoubling`, Equation line 773). -/
theorem turningMeasure_infiniteFlatCurve_asymp {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) :
    (2 / 5 : ℝ) * r ^ 3 * Real.exp (-(r ^ 2)⁻¹) ≤
        (infiniteFlatCurve.turningMeasure
          (infiniteFlatCurve.intrinsicBall (infiniteFlatCurve.pos (1 / 2)) r)).toReal ∧
      (infiniteFlatCurve.turningMeasure
        (infiniteFlatCurve.intrinsicBall (infiniteFlatCurve.pos (1 / 2)) r)).toReal ≤
        r ^ 3 * Real.exp (-(r ^ 2)⁻¹) := by
  -- Auxiliary antiderivative `g(u) = (1 / 2) * u ^ 3 * expNegInvGlue (u ^ 2)` on `[0, r]`.
  let g : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 3 * expNegInvGlue (u ^ 2)
  let g' : ℝ → ℝ := fun u ↦ ((3 / 2 : ℝ) * u ^ 2 + 1) * expNegInvGlue (u ^ 2)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (g' u) u := by
    intro u
    rcases eq_or_ne u 0 with rfl | hne
    · rw [hasDerivAt_iff_tendsto_slope]
      have h0 : g' 0 = 0 := by simp [g', expNegInvGlue.zero]
      rw [h0]
      have htend : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 * expNegInvGlue (x ^ 2))
          (𝓝[≠] 0) (𝓝 0) := by
        have hc : Continuous (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 * expNegInvGlue (x ^ 2)) :=
          ((continuous_const.mul (continuous_id.pow 2)).mul
            (expNegInvGlue.contDiff (n := 0).continuous.comp (continuous_id.pow 2)))
        have hval0 : ((1 / 2 : ℝ) * (0 : ℝ) ^ 2 * expNegInvGlue ((0 : ℝ) ^ 2)) = 0 := by simp
        conv_rhs => rw [← hval0]
        exact (hc.continuousAt (x := 0)).continuousWithinAt
      refine htend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
      dsimp [g]
      rw [slope_def_field]
      simp only [pow_three, zero_mul, mul_zero, sub_zero]
      field_simp [hx]
    · have hpos : 0 < u ^ 2 := sq_pos_of_ne_zero hne
      have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2)⁻¹))
          (Real.exp (-(u ^ 2)⁻¹) * (2 / u ^ 3)) u := by
        have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
          simpa using hasDerivAt_pow 2 u
        have h2 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)⁻¹) (-(-(2 * u) / (u ^ 2) ^ 2)) u :=
          (h1.inv hpos.ne').neg
        have h3 := h2.exp
        convert h3 using 1
        field_simp [hne]
      have hd_u3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * u ^ 2) u := by
        simpa using hasDerivAt_pow 3 u
      have hd_prod := (hd_u3.const_mul (1 / 2 : ℝ)).mul hd_exp
      have hev : (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 3 * Real.exp (-(x ^ 2)⁻¹)) =ᶠ[𝓝 u] g := by
        filter_upwards [isOpen_ne.mem_nhds hne] with x hx
        simp [g, expNegInvGlue]
      refine (hd_prod.congr_of_eventuallyEq hev.symm).congr_deriv ?_
      dsimp [g']
      simp only [expNegInvGlue, not_le.mpr hpos, ↓reduceIte]
      field_simp [hne]
  have hg'_cont : Continuous g' :=
    ((continuous_const.mul (continuous_id.pow 2)).add continuous_const).mul
      (expNegInvGlue.contDiff (n := 0).continuous.comp (continuous_id.pow 2))
  have hint_g' : ∫ u in (0 : ℝ)..r, g' u = (1 / 2 : ℝ) * r ^ 3 * Real.exp (-(r ^ 2)⁻¹) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hg_deriv u) (hg'_cont.intervalIntegrable 0 r)
    rw [hftc]
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
    simp only [g, pow_three, zero_mul, mul_zero, sub_zero, expNegInvGlue, not_le.mpr hr2,
      ↓reduceIte]
  have hf_cont : Continuous (fun u : ℝ ↦ expNegInvGlue (u ^ 2)) :=
    expNegInvGlue.contDiff (n := 0).continuous.comp (continuous_id.pow 2)
  have hint_lo : (1 / 5 : ℝ) * r ^ 3 * Real.exp (-(r ^ 2)⁻¹) ≤
      ∫ u in (0 : ℝ)..r, expNegInvGlue (u ^ 2) := by
    have hle : ∫ u in (0 : ℝ)..r, g' u ≤
        ∫ u in (0 : ℝ)..r, (5 / 2 : ℝ) * expNegInvGlue (u ^ 2) :=
      intervalIntegral.integral_mono_on hr0.le (hg'_cont.intervalIntegrable 0 r)
        ((continuous_const.mul hf_cont).intervalIntegrable 0 r) fun u hu ↦ by
          dsimp [g']
          have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
          nlinarith [expNegInvGlue.nonneg (u ^ 2)]
    rw [hint_g', intervalIntegral.integral_const_mul] at hle
    linarith
  have hint_hi : ∫ u in (0 : ℝ)..r, expNegInvGlue (u ^ 2) ≤
      (1 / 2 : ℝ) * r ^ 3 * Real.exp (-(r ^ 2)⁻¹) := by
    have hle : ∫ u in (0 : ℝ)..r, expNegInvGlue (u ^ 2) ≤ ∫ u in (0 : ℝ)..r, g' u :=
      intervalIntegral.integral_mono_on hr0.le (hf_cont.intervalIntegrable 0 r)
        (hg'_cont.intervalIntegrable 0 r) fun u _ ↦ by
          dsimp [g']
          nlinarith [sq_nonneg u, expNegInvGlue.nonneg (u ^ 2)]
    rwa [hint_g'] at hle
  -- Relate the intrinsic ball turning measure at `1 / 2` to `2 * ∫_0^r expNegInvGlue (u ^ 2)`.
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc 0 infiniteFlatCurve.length := by
    simp; norm_num
  have hball_eq : (infiniteFlatCurve.turningMeasure
        (infiniteFlatCurve.intrinsicBall (infiniteFlatCurve.pos (1 / 2)) r)).toReal =
      2 * ∫ u in (0 : ℝ)..r, expNegInvGlue (u ^ 2) := by
    rw [infiniteFlatCurve.turningMeasure_intrinsicBall_pos hhalf_mem r]
    set a := (1 / 2 : ℝ) - r
    set b := (1 / 2 : ℝ) + r
    have ha0 : 0 ≤ a := by dsimp [a]; linarith
    have hab : a ≤ b := by dsimp [a, b]; linarith
    have hb1 : b ≤ infiniteFlatCurve.length := by simp [b]; linarith
    have hpb : infiniteFlatCurve.paramBall (1 / 2) r = Set.Ioo a b := by
      rw [infiniteFlatCurve.paramBall_eq_of_not_closed (by simp)]
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioo, infiniteFlatCurve_length, a, b]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩⟩
    rw [hpb, infiniteFlatCurve.paramTurningMeasure_Ioo ha0 hab hb1]
    have hang_nn : 0 ≤ infiniteFlatCurve.angle b - infiniteFlatCurve.angle a :=
      sub_nonneg.mpr (infiniteFlatCurve.strictMonoOn_angle.monotoneOn
        (infiniteFlatCurve.Icc_subset_paramDomain ⟨ha0, hab.trans hb1⟩)
        (infiniteFlatCurve.Icc_subset_paramDomain ⟨ha0.trans hab, hb1⟩) hab)
    rw [ENNReal.toReal_ofReal hang_nn]
    simp only [infiniteFlatCurve_angle]
    have hc_curv := contDiff_infiniteFlatCurvature (n := 0).continuous
    have hdiff : infiniteFlatAngle b - infiniteFlatAngle a =
        ∫ s in a..b, infiniteFlatCurvature s := by
      rw [infiniteFlatAngle_def, infiniteFlatAngle_def]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hc_curv.intervalIntegrable (μ := volume) 0 a)
        (hc_curv.intervalIntegrable (μ := volume) a b)]
    rw [hdiff]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hc_curv.intervalIntegrable (μ := volume) a (1 / 2))
      (hc_curv.intervalIntegrable (μ := volume) (1 / 2) b)
    rw [← hsplit]
    have hright : ∫ s in (1 / 2 : ℝ)..b, infiniteFlatCurvature s =
        ∫ u in (0 : ℝ)..r, expNegInvGlue (u ^ 2) := by
      have hsub_r := intervalIntegral.integral_comp_sub_right
        (fun u : ℝ ↦ expNegInvGlue (u ^ 2)) (1 / 2 : ℝ) (a := 1 / 2) (b := b)
      simp only [sub_self, show b - (1 / 2 : ℝ) = r by dsimp [b]; ring] at hsub_r
      simpa [infiniteFlatCurvature_def] using hsub_r
    have hleft : ∫ s in a..(1 / 2 : ℝ), infiniteFlatCurvature s =
        ∫ u in (0 : ℝ)..r, expNegInvGlue (u ^ 2) := by
      have hsub_int := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ expNegInvGlue (u ^ 2)) (1 / 2 : ℝ) (a := a) (b := 1 / 2)
      simp only [sub_self, show (1 / 2 : ℝ) - a = r by dsimp [a]; ring] at hsub_int
      have hcongr : ∫ s in a..(1 / 2 : ℝ), expNegInvGlue ((1 / 2 - s) ^ 2) =
          ∫ s in a..(1 / 2 : ℝ), infiniteFlatCurvature s :=
        intervalIntegral.integral_congr fun s _ ↦ by
          rw [infiniteFlatCurvature_def]; exact congrArg expNegInvGlue (by ring)
      linarith
    linarith
  rw [hball_eq]
  exact ⟨by linarith, by linarith⟩

/-- Remark `rem:infinite-flat-nondoubling`, Part 2: the turning measure of `infiniteFlatCurve` is
not locally doubling for any constant $D$. -/
theorem not_isLocallyDoubling_infiniteFlatCurve (D : ℝ) :
    ¬ infiniteFlatCurve.IsLocallyDoubling D := by
  intro hD
  rw [ConvexPlanarCurve.isLocallyDoubling_iff] at hD
  rcases hD with ⟨hD1, hdbl⟩
  set rstar := infiniteFlatCurve.structuralRadius
  have hrstar_pos : 0 < rstar := infiniteFlatCurve.structuralRadius_pos
  have hDpos : 0 < D := by linarith
  set ξ₀ := infiniteFlatCurve.pos (1 / 2)
  have hξ₀ : ξ₀ ∈ infiniteFlatCurve.carrier := by
    rw [ConvexPlanarCurve.carrier_def]
    exact ⟨1 / 2, ⟨by norm_num, by simp; norm_num⟩, rfl⟩
  set r := min (min rstar (1 / 4)) (Real.sqrt (3 / (4 * (4 * D + 1))))
  have hr_pos : 0 < r := lt_min (lt_min hrstar_pos (by norm_num))
    (Real.sqrt_pos.mpr (by positivity))
  have hr_le_rstar : r ≤ rstar := (min_le_left _ _).trans (min_le_left _ _)
  have hr_le_quarter : r ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_sq_le : r ^ 2 ≤ 3 / (4 * (4 * D + 1)) := by
    have h1 : r ≤ Real.sqrt (3 / (4 * (4 * D + 1))) := min_le_right _ _
    exact (pow_le_pow_left₀ hr_pos.le h1 2).trans_eq (Real.sq_sqrt (by positivity))
  have hstep := hdbl ξ₀ hξ₀ r hr_pos (by linarith)
  have hstep_real := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (infiniteFlatCurve.turningMeasure_ne_top _)) hstep
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hDpos.le] at hstep_real
  have hb_r := (turningMeasure_infiniteFlatCurve_asymp hr_pos (by linarith)).2
  have hb_2r := (turningMeasure_infiniteFlatCurve_asymp (by positivity : 0 < 2 * r)
    (by linarith)).1
  have hexp_split : Real.exp (-((2 * r) ^ 2)⁻¹) =
      Real.exp (3 / (4 * r ^ 2)) * Real.exp (-(r ^ 2)⁻¹) := by
    rw [← Real.exp_add]; congr 1
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
    field_simp [hr2]; ring
  have hexp_gt : 4 * D + 1 < Real.exp (3 / (4 * r ^ 2)) := by
    have hge : 4 * D + 1 ≤ 3 / (4 * r ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hr_sq_le
        (show (0 : ℝ) ≤ 4 * (4 * D + 1) by positivity)
      calc (4 * D + 1) * (4 * r ^ 2) = 4 * (4 * D + 1) * r ^ 2 := by ring
        _ ≤ 4 * (4 * D + 1) * (3 / (4 * (4 * D + 1))) := hmul
        _ = 3 := by field_simp
    calc 4 * D + 1 < (3 / (4 * r ^ 2)) + 1 := by linarith
      _ ≤ Real.exp (3 / (4 * r ^ 2)) := Real.add_one_le_exp _
  have hlo_2r : (16 / 5 : ℝ) * (4 * D + 1) * (r ^ 3 * Real.exp (-(r ^ 2)⁻¹)) <
      (infiniteFlatCurve.turningMeasure (infiniteFlatCurve.intrinsicBall ξ₀ (2 * r))).toReal := by
    have hpos_f : 0 < r ^ 3 * Real.exp (-(r ^ 2)⁻¹) := by positivity
    calc (16 / 5 : ℝ) * (4 * D + 1) * (r ^ 3 * Real.exp (-(r ^ 2)⁻¹))
        < (16 / 5 : ℝ) * Real.exp (3 / (4 * r ^ 2)) * (r ^ 3 * Real.exp (-(r ^ 2)⁻¹)) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hexp_gt (by norm_num)) hpos_f
      _ = (2 / 5 : ℝ) * (2 * r) ^ 3 * Real.exp (-((2 * r) ^ 2)⁻¹) := by
          rw [hexp_split]; ring
      _ ≤ (infiniteFlatCurve.turningMeasure
            (infiniteFlatCurve.intrinsicBall ξ₀ (2 * r))).toReal := hb_2r
  have hhi_2r : (infiniteFlatCurve.turningMeasure
      (infiniteFlatCurve.intrinsicBall ξ₀ (2 * r))).toReal ≤
      D * (r ^ 3 * Real.exp (-(r ^ 2)⁻¹)) :=
    hstep_real.trans (mul_le_mul_of_nonneg_left hb_r hDpos.le)
  have hpos_f : 0 < r ^ 3 * Real.exp (-(r ^ 2)⁻¹) := by positivity
  nlinarith

end Papers.arxiv_2609_20643
