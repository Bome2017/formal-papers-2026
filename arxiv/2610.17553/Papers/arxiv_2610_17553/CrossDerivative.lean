module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Cai, César Herrera, "Efficient
   Shallow Ritz Method: 1D Semi-Linear Diffusion-Reaction and Allen-Cahn Equations",
   arXiv:2610.17553, https://arxiv.org/abs/2610.17553. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17553.HessianDifferentiability

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Cross-Derivative Symmetry of the Shallow Ritz Gradient

Proves that the mixed partial derivatives of the neuron-coefficient gradient `∇_c F(c, b)` with
respect to the interior breakpoints `b_j` equal the `(1, 2)` Hessian block `H_{12}(c, b)_{ij}`:

* `hasDerivAt_gradC_coordB` (`∂_{b_j} (∇_c F(c, b))_i = H_{12}(c, b)_{ij}`).

## Source correspondence

`main.tex` (Section 3.1, lines 479–547):
`\label{hessianc}`, `\label{H12Steady}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Matrix

namespace Papers.arxiv_2610_17553

local instance instIsFiniteMeasureIooUnitCrossDeriv :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by simp)
private abbrev μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma iInt_eq (g : ℝ → ℝ) : ∫ x in (0 : ℝ)..1, g x = ∫ x, g x ∂μ₀ := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma iInt_congr_ae {g h : ℝ → ℝ} (hgh : g =ᵐ[μ₀] h) :
    ∫ x in (0 : ℝ)..1, g x = ∫ x in (0 : ℝ)..1, h x := by
  rw [iInt_eq, iInt_eq]; exact integral_congr_ae hgh

private lemma ii_Ioo {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume) :
    IntervalIntegrable g volume 0 1 := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact hg

private lemma ii_congr_eq {g h : ℝ → ℝ} {a b : ℝ} (hg : IntervalIntegrable g volume a b)
    (hgh : ∀ x, g x = h x) : IntervalIntegrable h volume a b := by
  rwa [show h = g from funext fun x ↦ (hgh x).symm]

private lemma memLp_top_congr {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hgh : ∀ x, g x = h x) :
    MemLp h ⊤ μ₀ := by rwa [show h = g from funext fun x ↦ (hgh x).symm]

private lemma memLp_top_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hh : MemLp h ⊤ μ₀) :
    MemLp (fun x ↦ g x * h x) ⊤ μ₀ := by
  refine MemLp.of_bound (hg.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (‖hg.toLp g‖ * ‖hh.toLp h‖) ?_
  filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp, Lp.ae_norm_le_norm_top (hg.toLp g),
    Lp.ae_norm_le_norm_top (hh.toLp h)] with x hgx hhx hg_le hh_le
  rw [hgx, Real.norm_eq_abs] at hg_le; rw [hhx, Real.norm_eq_abs] at hh_le
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hg_le hh_le (abs_nonneg _) (norm_nonneg _)

private lemma memLp_top_pow {g : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) :
    ∀ k : ℕ, MemLp (fun x ↦ g x ^ k) ⊤ μ₀
  | 0 => by simpa only [pow_zero] using memLp_const (1 : ℝ)
  | k + 1 => by simpa only [pow_succ'] using memLp_top_mul hg (memLp_top_pow hg k)

private lemma continuous_memLp_top {g : ℝ → ℝ} (hg : Continuous g) : MemLp g ⊤ μ₀ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg.norm.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C <| (ae_restrict_mem measurableSet_Ioo).mono
    fun _ hx ↦ hC ⟨_, Set.Ioo_subset_Icc_self hx, rfl⟩

private lemma continuousOn_memLp_top {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    MemLp g ⊤ μ₀ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg.norm
  exact MemLp.of_bound (hg.aestronglyMeasurable measurableSet_Icc |>.mono_measure
    (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)) C <|
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦
      hC ⟨_, Set.Ioo_subset_Icc_self hx, rfl⟩

private lemma ii_val_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hh : MemLp h ⊤ μ₀) :
    IntervalIntegrable (fun x ↦ g x * h x) volume 0 1 :=
  ii_Ioo ((memLp_top_mul hg hh).integrable le_top)

private lemma hasDerivAt_integral_left_of_continuousOn {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    HasDerivAt (fun t ↦ ∫ x in t..1, g x) (-g t₀) t₀ := by
  have hcat : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ContinuousAt g x := fun x hx ↦
    (hcont x (Set.Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
  have h1 : HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..t, g x) (g t₀) t₀ :=
    intervalIntegral.integral_hasDerivAt_right
      (hg.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht₀.1.le ht₀.2.le)))
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hcat t₀ ht₀) (hcat t₀ ht₀)
  have hev : (fun t ↦ ∫ x in t..1, g x) =ᶠ[𝓝 t₀]
      fun t ↦ (∫ x in (0 : ℝ)..1, g x) - ∫ x in (0 : ℝ)..t, g x := by
    filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with t ht
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht.1.le ht.2.le)))
      (hg.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ht.1.le ht.2.le)))
    linarith
  exact ((h1.const_sub (∫ x in (0 : ℝ)..1, g x)).congr_of_eventuallyEq hev).congr_deriv (by ring)

/-! ### Breakpoint Partial Derivatives of `∇_c F` -/

private lemma crossMassInt_eq_integral_max {n : ℕ} {r : ℝ → ℝ}
    (hr : IntervalIntegrable r volume 0 1) {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1)
    (i : Fin (n + 1)) (j : Fin n) :
    crossMassInt r b i j =
      (∫ x in max (mkKnotVec b i.castSucc) (b j)..1, r x * x) -
        mkKnotVec b i.castSucc * ∫ x in max (mkKnotVec b i.castSucc) (b j)..1, r x := by
  have hi_ge : 0 ≤ mkKnotVec b i.castSucc := by
    rw [← mkKnotVec_zero b]; exact hb.isIntervalSubdivision.monotone (Fin.zero_le _)
  have hi_le : mkKnotVec b i.castSucc ≤ 1 := by
    rw [← mkKnotVec_last b]; exact hb.isIntervalSubdivision.monotone (Fin.le_last _)
  have hbj : b j ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by simpa using hb.strictMono (Fin.succ_pos j.castSucc),
     by simpa using hb.strictMono (Fin.castSucc_lt_last j.succ)⟩
  let q := max (mkKnotVec b i.castSucc) (b j)
  have hq0 : 0 ≤ q := le_max_of_le_left hi_ge
  have hq1 : q ≤ 1 := max_le hi_le hbj.2.le
  have hsub := hr.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hq0 hq1))
  have hrx : IntervalIntegrable (fun x ↦ r x * x) volume q 1 :=
    hsub.mul_continuousOn continuousOn_id
  have hrc : IntervalIntegrable (fun x ↦ mkKnotVec b i.castSucc * r x) volume q 1 :=
    hsub.const_mul (mkKnotVec b i.castSucc)
  rw [crossMassInt_apply, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hrx hrc, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hq1, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  have hae1 : ∀ᵐ x ∂volume, x ≠ mkKnotVec b i.castSucc := by rw [ae_iff]; simp
  have hae2 : ∀ᵐ x ∂volume, x ≠ b j := by rw [ae_iff]; simp
  filter_upwards [hae1, hae2] with x hxi hxj
  simp only [Set.indicator_apply, Set.mem_Ioo, reluBasisFull_apply, heavisideInt_apply]
  split_ifs with hx01 hqx1 hqx2
  · have h1 : mkKnotVec b i.castSucc < x := (le_max_left _ _).trans_lt hqx1.1
    have h2 : b j < x := (le_max_right _ _).trans_lt hqx1.1
    rw [FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr h1.le),
      heaviside_of_pos (sub_pos.mpr h2)]; ring
  · rcases le_max_iff.mp (not_lt.mp (fun h ↦ hqx1 ⟨h, hx01.2⟩)) with hle1 | hle2
    · rw [FreeKnotSpline.relu_of_nonpos (sub_nonpos.mpr hle1)]; ring
    · rw [heaviside_of_neg (sub_neg.mpr (lt_of_le_of_ne hle2 hxj))]; ring
  · exfalso; exact hx01 ⟨hq0.trans_lt hqx2.1, hqx2.2⟩
  · rfl

/-- Coordinate partial derivative `∂_{b_j} (∇_c F(c, b))_i = H_{12}(c, b)_{ij}`. -/
theorem hasDerivAt_gradC_coordB {n : ℕ} {a r₁ r₂ f : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc (0 : ℝ) 1))
    (hr₁ : ContinuousOn r₁ (Set.Icc (0 : ℝ) 1)) (hr₂ : ContinuousOn r₂ (Set.Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (α β : ℝ) (c : Fin (n + 1) → ℝ) {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1)
    (i : Fin (n + 1)) (j : Fin n) :
    HasDerivAt (fun t ↦ gradC a r₁ r₂ f α β c (Function.update b j t) i)
      (hessian12 a r₁ r₂ f α β c b i j) (b j) := by
  have hbj_Ioo : b j ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by simpa using hb.strictMono (Fin.succ_pos j.castSucc),
     by simpa using hb.strictMono (Fin.castSucc_lt_last j.succ)⟩
  have hxm : mkKnotVec b j.castSucc.castSucc < b j := by
    simpa [mkKnotVec_interior] using hb.strictMono (Fin.castSucc_lt_succ (i := j.castSucc))
  have hxp : b j < mkKnotVec b j.succ.succ := by
    simpa [← Fin.succ_castSucc, mkKnotVec_interior] using
      hb.strictMono (Fin.castSucc_lt_succ (i := j.succ))
  have h0_le : 0 ≤ mkKnotVec b j.castSucc.castSucc := by
    rw [← mkKnotVec_zero b]; exact hb.isIntervalSubdivision.monotone (Fin.zero_le _)
  have h_le1 : mkKnotVec b j.succ.succ ≤ 1 := by
    rw [← mkKnotVec_last b]; exact hb.isIntervalSubdivision.monotone (Fin.le_last _)
  have ha_ii : IntervalIntegrable a volume 0 1 :=
    ii_Ioo ((continuousOn_memLp_top ha).integrable le_top)
  have hf_ii : IntervalIntegrable f volume 0 1 :=
    ii_Ioo ((continuousOn_memLp_top hf).integrable le_top)
  have hr₁_mem := continuousOn_memLp_top hr₁
  have hr₂_mem := continuousOn_memLp_top hr₂
  have hu0_mem : MemLp (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) ⊤ μ₀ :=
    continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)
  have hw_ii : IntervalIntegrable (hessianWeight r₁ r₂ α c b) volume 0 1 :=
    ii_congr_eq ((ii_val_mul hr₁_mem (memLp_top_pow hu0_mem 2)).const_mul 3 |>.add
      (ii_val_mul hr₂_mem (memLp_const 1)))
      (fun x ↦ by rw [hessianWeight_apply]; ring)
  -- 1. Derivative of `(stiffMatFull a (update b j t) *ᵥ c) i`
  have hd_stiff : HasDerivAt (fun t ↦ (stiffMatFull a (Function.update b j t) *ᵥ c) i)
      ((if i = j.succ then -a (b j) * interiorLeftRightSlope c j else 0) -
        crossJumpMat a b i j * c j.succ) (b j) := by
    have hsum_deriv : HasDerivAt
        (fun t ↦ ∑ m : Fin (n + 1), stiffMatFull a (Function.update b j t) i m * c m)
        (∑ m : Fin (n + 1),
          (if (i = j.succ ∨ m = j.succ) ∧
              max (mkKnotVec b i.castSucc) (mkKnotVec b m.castSucc) ≤ b j
            then -a (b j) else 0) * c m) (b j) := by
      refine HasDerivAt.fun_sum fun m _ ↦ (HasDerivAt.mul_const ?_ (c m))
      by_cases him : (i = j.succ ∨ m = j.succ) ∧
          max (mkKnotVec b i.castSucc) (mkKnotVec b m.castSucc) ≤ b j
      · simp only [him]
        have hd_left := hasDerivAt_integral_left_of_continuousOn ha_ii hbj_Ioo ha
        refine hd_left.congr_of_eventuallyEq ?_
        have hlo : ∀ r : Fin (n + 1), r ≠ j.succ → mkKnotVec b r.castSucc ≤ b j →
            mkKnotVec b r.castSucc < b j := fun r hr hle ↦
          lt_of_le_of_ne hle fun heq ↦ hr (Fin.ext (by
            have hinj := hb.strictMono.injective (a₁ := r.castSucc) (a₂ := j.succ.castSucc) (by
              rw [← Fin.succ_castSucc, mkKnotVec_interior]; exact heq)
            simpa using congrArg Fin.val hinj))
        have hbound : ∃ lo < b j, ∀ t ∈ Set.Ioo lo (mkKnotVec b j.succ.succ),
            stiffMatFull a (Function.update b j t) i m = ∫ x in t..1, a x := by
          rcases eq_or_ne i j.succ with rfl | hi_ne
          · rcases eq_or_ne m j.succ with rfl | hm_ne
            · refine ⟨mkKnotVec b j.castSucc.castSucc, hxm, fun t ht ↦ ?_⟩
              have ht0 : 0 ≤ t := h0_le.trans ht.1.le
              have ht1 : t ≤ 1 := ht.2.le.trans h_le1
              rw [stiffMatFull_apply, intervalIntegral.integral_of_le zero_le_one,
                intervalIntegral.integral_of_le ht1, integral_Ioc_eq_integral_Ioo,
                integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo,
                ← integral_indicator measurableSet_Ioo]
              refine integral_congr_ae ?_
              have hae : ∀ᵐ x ∂volume, x ≠ t := by rw [ae_iff]; simp
              filter_upwards [hae] with x hxt
              simp only [Set.indicator_apply, Set.mem_Ioo, heavisideFull_apply,
                ← Fin.succ_castSucc, mkKnotVec_interior, Function.update_self]
              split_ifs with hx01 htx1 htx2
              · rw [heaviside_of_pos (sub_pos.mpr htx1.1)]; ring
              · rw [heaviside_of_neg (sub_neg.mpr
                  (lt_of_le_of_ne (not_lt.mp (fun h ↦ htx1 ⟨h, hx01.2⟩)) hxt))]; ring
              · exfalso; exact hx01 ⟨ht0.trans_lt htx2.1, htx2.2⟩
              · rfl
            · have hm_lt : mkKnotVec b m.castSucc < b j :=
                hlo m hm_ne (le_trans (le_max_right _ _) him.2)
              refine ⟨mkKnotVec b m.castSucc, hm_lt, fun t ht ↦ ?_⟩
              have hm0 : 0 ≤ mkKnotVec b m.castSucc := by
                rw [← mkKnotVec_zero b]; exact hb.isIntervalSubdivision.monotone (Fin.zero_le _)
              have ht0 : 0 ≤ t := hm0.trans ht.1.le
              have ht1 : t ≤ 1 := ht.2.le.trans h_le1
              have hne_m : m.castSucc ≠ j.castSucc.succ := fun h ↦
                hm_ne (Fin.ext (by simpa using congrArg Fin.val h))
              rw [stiffMatFull_apply, intervalIntegral.integral_of_le zero_le_one,
                intervalIntegral.integral_of_le ht1, integral_Ioc_eq_integral_Ioo,
                integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo,
                ← integral_indicator measurableSet_Ioo]
              refine integral_congr_ae ?_
              have hae : ∀ᵐ x ∂volume, x ≠ t := by rw [ae_iff]; simp
              filter_upwards [hae] with x hxt
              simp only [Set.indicator_apply, Set.mem_Ioo, heavisideFull_apply, mkKnotVec_update,
                ← Fin.succ_castSucc, Function.update_self, Function.update_of_ne hne_m]
              split_ifs with hx01 htx1 htx2
              · rw [heaviside_of_pos (sub_pos.mpr htx1.1),
                  heaviside_of_pos (sub_pos.mpr (ht.1.trans htx1.1))]; ring
              · rw [heaviside_of_neg (sub_neg.mpr
                  (lt_of_le_of_ne (not_lt.mp (fun h ↦ htx1 ⟨h, hx01.2⟩)) hxt))]; ring
              · exfalso; exact hx01 ⟨ht0.trans_lt htx2.1, htx2.2⟩
              · rfl
          · have hm_eq : m = j.succ := him.1.resolve_left hi_ne
            subst hm_eq
            have hi_lt : mkKnotVec b i.castSucc < b j :=
              hlo i hi_ne (le_trans (le_max_left _ _) him.2)
            refine ⟨mkKnotVec b i.castSucc, hi_lt, fun t ht ↦ ?_⟩
            have hi0 : 0 ≤ mkKnotVec b i.castSucc := by
              rw [← mkKnotVec_zero b]; exact hb.isIntervalSubdivision.monotone (Fin.zero_le _)
            have ht0 : 0 ≤ t := hi0.trans ht.1.le
            have ht1 : t ≤ 1 := ht.2.le.trans h_le1
            have hne_i : i.castSucc ≠ j.castSucc.succ := fun h ↦
              hi_ne (Fin.ext (by simpa using congrArg Fin.val h))
            rw [stiffMatFull_apply, intervalIntegral.integral_of_le zero_le_one,
              intervalIntegral.integral_of_le ht1, integral_Ioc_eq_integral_Ioo,
              integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo,
              ← integral_indicator measurableSet_Ioo]
            refine integral_congr_ae ?_
            have hae : ∀ᵐ x ∂volume, x ≠ t := by rw [ae_iff]; simp
            filter_upwards [hae] with x hxt
            simp only [Set.indicator_apply, Set.mem_Ioo, heavisideFull_apply, mkKnotVec_update,
              ← Fin.succ_castSucc, Function.update_self, Function.update_of_ne hne_i]
            split_ifs with hx01 htx1 htx2
            · rw [heaviside_of_pos (sub_pos.mpr (ht.1.trans htx1.1)),
                heaviside_of_pos (sub_pos.mpr htx1.1)]; ring
            · rw [heaviside_of_neg (sub_neg.mpr
                (lt_of_le_of_ne (not_lt.mp (fun h ↦ htx1 ⟨h, hx01.2⟩)) hxt))]; ring
            · exfalso; exact hx01 ⟨ht0.trans_lt htx2.1, htx2.2⟩
            · rfl
        obtain ⟨lo, hlo_lt, hlo_eq⟩ := hbound
        filter_upwards [Ioo_mem_nhds hlo_lt hxp] with t ht
        exact hlo_eq t ht
      · simp only [him, ↓reduceIte]
        refine (hasDerivAt_const (b j) (stiffMatFull a b i m)).congr_of_eventuallyEq ?_
        by_cases hor : i = j.succ ∨ m = j.succ
        · have hmax_gt : b j < max (mkKnotVec b i.castSucc) (mkKnotVec b m.castSucc) := by
            by_contra hle; push Not at hle; exact him ⟨hor, hle⟩
          filter_upwards [Ioo_mem_nhds hxm hmax_gt] with t ht
          rcases hor with rfl | rfl
          · have hm_gt : b j < mkKnotVec b m.castSucc := by
              simpa [← Fin.succ_castSucc, mkKnotVec_interior] using hmax_gt
            have hne_m : m.castSucc ≠ j.castSucc.succ := fun h ↦ hm_gt.ne (by
              simpa [← Fin.succ_castSucc, mkKnotVec_interior] using (congrArg (mkKnotVec b) h).symm)
            rw [stiffMatFull_apply, stiffMatFull_apply]
            refine iInt_congr_ae ?_
            have hae : ∀ᵐ x ∂μ₀, x ≠ mkKnotVec b m.castSucc :=
              ae_restrict_of_ae (by rw [ae_iff]; simp)
            filter_upwards [hae] with x hxm2
            simp only [heavisideFull_apply, mkKnotVec_update, ← Fin.succ_castSucc,
              Function.update_self, Function.update_of_ne hne_m, mkKnotVec_interior]
            by_cases hmx : mkKnotVec b m.castSucc < x
            · have htm : t < mkKnotVec b m.castSucc := by
                have h := ht.2
                simpa [← Fin.succ_castSucc, mkKnotVec_interior, max_eq_right hm_gt.le] using h
              rw [heaviside_of_pos (sub_pos.mpr (htm.trans hmx)),
                heaviside_of_pos (sub_pos.mpr (hm_gt.trans hmx))]
            · rw [heaviside_of_neg (sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hmx) hxm2))]; ring
          · have hi_gt : b j < mkKnotVec b i.castSucc := by
              simpa [← Fin.succ_castSucc, mkKnotVec_interior] using hmax_gt
            have hne_i : i.castSucc ≠ j.castSucc.succ := fun h ↦ hi_gt.ne (by
              simpa [← Fin.succ_castSucc, mkKnotVec_interior] using (congrArg (mkKnotVec b) h).symm)
            rw [stiffMatFull_apply, stiffMatFull_apply]
            refine iInt_congr_ae ?_
            have hae : ∀ᵐ x ∂μ₀, x ≠ mkKnotVec b i.castSucc :=
              ae_restrict_of_ae (by rw [ae_iff]; simp)
            filter_upwards [hae] with x hxi2
            simp only [heavisideFull_apply, mkKnotVec_update, ← Fin.succ_castSucc,
              Function.update_self, Function.update_of_ne hne_i, mkKnotVec_interior]
            by_cases hix : mkKnotVec b i.castSucc < x
            · have hti : t < mkKnotVec b i.castSucc := by
                have h := ht.2
                simpa [← Fin.succ_castSucc, mkKnotVec_interior, max_eq_left hi_gt.le] using h
              rw [heaviside_of_pos (sub_pos.mpr (hti.trans hix)),
                heaviside_of_pos (sub_pos.mpr (hi_gt.trans hix))]
            · rw [heaviside_of_neg (sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hix) hxi2))]; ring
        · push Not at hor
          have hne_i : i.castSucc ≠ j.castSucc.succ := fun h ↦
            hor.1 (Fin.ext (by simpa using congrArg Fin.val h))
          have hne_m : m.castSucc ≠ j.castSucc.succ := fun h ↦
            hor.2 (Fin.ext (by simpa using congrArg Fin.val h))
          filter_upwards with t
          simp only [stiffMatFull_apply, heavisideFull_apply, mkKnotVec_update,
            Function.update_of_ne hne_i, Function.update_of_ne hne_m]
    refine hsum_deriv.congr_deriv ?_
    by_cases hij : i = j.succ
    · subst hij
      simp only [↓reduceIte, crossJumpMat_apply, heavisideFull_apply, ← Fin.succ_castSucc,
        mkKnotVec_interior, sub_self, heaviside_zero, true_or, true_and]
      have hfilt : ∑ m : Fin (n + 1),
          (if max (b j) (mkKnotVec b m.castSucc) ≤ b j then -a (b j) else 0) * c m =
          ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ m.val ≤ j.val + 1),
            (-a (b j) * c m) := by
        simp only [ite_mul, zero_mul, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun m _ ↦ rfl
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, max_le_iff, le_refl]
        constructor
        · intro hm
          by_contra hgt; push Not at hgt
          have hlt_idx : j.succ.castSucc < m.castSucc := by
            rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc, Fin.val_succ]; exact hgt
          exact (hb.strictMono hlt_idx).not_ge
            (by simpa [← Fin.succ_castSucc, mkKnotVec_interior] using hm)
        · intro hm
          have hle_idx : m.castSucc ≤ j.succ.castSucc := by
            rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_castSucc, Fin.val_succ]; exact hm
          simpa [← Fin.succ_castSucc, mkKnotVec_interior] using
            hb.isIntervalSubdivision.monotone hle_idx
      rw [hfilt, ← Finset.mul_sum]
      have hsplit : Finset.univ.filter (fun m : Fin (n + 1) ↦ m.val ≤ j.val + 1) =
          insert j.succ (Finset.univ.filter (fun m : Fin (n + 1) ↦ m.val ≤ j.val)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.val_succ]; omega
      have hnotmem : j.succ ∉ Finset.univ.filter (fun m : Fin (n + 1) ↦ m.val ≤ j.val) := by
        simp [Fin.val_succ]
      rw [hsplit, Finset.sum_insert hnotmem, interiorLeftRightSlope_def]
      ring
    · simp only [hij, ↓reduceIte, zero_sub, crossJumpMat_apply, heavisideFull_apply, false_or]
      have hfilt : ∑ m : Fin (n + 1),
          (if m = j.succ ∧ max (mkKnotVec b i.castSucc) (mkKnotVec b m.castSucc) ≤ b j
            then -a (b j) else 0) * c m =
          (if mkKnotVec b i.castSucc ≤ b j then -a (b j) else 0) * c j.succ := by
        rw [Finset.sum_eq_single j.succ]
        · simp [mkKnotVec_interior]
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_univ j.succ) h
      rw [hfilt]
      by_cases hile : mkKnotVec b i.castSucc ≤ b j
      · have hilt : mkKnotVec b i.castSucc < b j := lt_of_le_of_ne hile fun heq ↦ hij (Fin.ext (by
          have hinj := hb.strictMono.injective (a₁ := i.castSucc) (a₂ := j.succ.castSucc) (by
            rw [← Fin.succ_castSucc, mkKnotVec_interior]; exact heq)
          simpa using congrArg Fin.val hinj))
        rw [heaviside_of_pos (sub_pos.mpr hilt)]
        simp [hile]
      · push Not at hile
        have hneg : b j - mkKnotVec b i.castSucc < 0 := sub_neg.mpr hile
        simp [hile.not_ge, hile.not_gt, hneg.ne]
  -- 2. Derivative of `∫ x in (0 : ℝ)..1, reactionHat r₁ r₂ u_{b_t} x * reluBasisFull b_t i x`
  have hd_react : HasDerivAt
      (fun t ↦ ∫ x in (0 : ℝ)..1,
        reactionHat r₁ r₂
          (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t)) (mkCoeffVec α c)) x *
          reluBasisFull (Function.update b j t) i x)
      ((if i = j.succ then -(∫ x in (b j)..1,
          reactionHat r₁ r₂
            (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) x) else 0) -
        crossMassInt (hessianWeight r₁ r₂ α c b) b i j * c j.succ) (b j) := by
    by_cases hij : i = j.succ
    · subst hij
      simp only [↓reduceIte]
      let uMinus (x : ℝ) : ℝ := α + ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ m ≠ j.succ),
        c m * FreeKnotSpline.relu (x - mkKnotVec b m.castSucc)
      let uPlus (x : ℝ) : ℝ := uMinus x + c j.succ * x
      let u0 : ℝ → ℝ := FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)
      have huMinus_cont : Continuous uMinus := by dsimp only [uMinus]; fun_prop
      have huPlus_cont : Continuous uPlus := huMinus_cont.add (continuous_const.mul continuous_id)
      have hu0_eq_plus : ∀ x : ℝ, b j ≤ x → u0 x = uPlus x - c j.succ * b j := fun x hx ↦ by
        have h := reluExpansion_update_ge α c b j hx; rwa [Function.update_eq_self] at h
      let p₀ (x : ℝ) : ℝ := r₁ x * (uPlus x) ^ 3 + r₂ x * uPlus x
      let p₁ (x : ℝ) : ℝ := -c j.succ * (3 * r₁ x * (uPlus x) ^ 2 + r₂ x)
      let p₂ (x : ℝ) : ℝ := 3 * (c j.succ) ^ 2 * r₁ x * uPlus x
      let p₃ (x : ℝ) : ℝ := -(c j.succ) ^ 3 * r₁ x
      let q₀ (x : ℝ) : ℝ := x * p₀ x
      let q₁ (x : ℝ) : ℝ := x * p₁ x - p₀ x
      let q₂ (x : ℝ) : ℝ := x * p₂ x - p₁ x
      let q₃ (x : ℝ) : ℝ := x * p₃ x - p₂ x
      let q₄ (x : ℝ) : ℝ := -p₃ x
      have huPlus_mem := continuous_memLp_top huPlus_cont
      have hx_mem := continuous_memLp_top continuous_id
      have hp₀_mem : MemLp p₀ ⊤ μ₀ :=
        (memLp_top_mul hr₁_mem (memLp_top_pow huPlus_mem 3)).add (memLp_top_mul hr₂_mem huPlus_mem)
      have hp₁_mem : MemLp p₁ ⊤ μ₀ :=
        memLp_top_congr
          (memLp_top_mul (memLp_const (-c j.succ))
            ((memLp_top_mul (memLp_const (3 : ℝ))
              (memLp_top_mul hr₁_mem (memLp_top_pow huPlus_mem 2))).add hr₂_mem))
          (fun x ↦ by dsimp only [p₁]; simp only [Pi.add_apply]; ring)
      have hp₂_mem : MemLp p₂ ⊤ μ₀ :=
        memLp_top_congr
          (memLp_top_mul (memLp_const (3 * (c j.succ) ^ 2)) (memLp_top_mul hr₁_mem huPlus_mem))
          (fun x ↦ by dsimp only [p₂]; ring)
      have hp₃_mem : MemLp p₃ ⊤ μ₀ := memLp_top_mul (memLp_const (-(c j.succ) ^ 3)) hr₁_mem
      have hq₀_ii : IntervalIntegrable q₀ volume 0 1 := ii_val_mul hx_mem hp₀_mem
      have hq₁_ii : IntervalIntegrable q₁ volume 0 1 :=
        (ii_val_mul hx_mem hp₁_mem).sub (ii_Ioo (hp₀_mem.integrable le_top))
      have hq₂_ii : IntervalIntegrable q₂ volume 0 1 :=
        (ii_val_mul hx_mem hp₂_mem).sub (ii_Ioo (hp₁_mem.integrable le_top))
      have hq₃_ii : IntervalIntegrable q₃ volume 0 1 :=
        (ii_val_mul hx_mem hp₃_mem).sub (ii_Ioo (hp₂_mem.integrable le_top))
      have hq₄_ii : IntervalIntegrable q₄ volume 0 1 :=
        (ii_Ioo (hp₃_mem.integrable le_top)).neg
      have hp₀_on : ContinuousOn p₀ (Set.Icc (0 : ℝ) 1) :=
        (hr₁.mul (huPlus_cont.continuousOn.pow 3)).add (hr₂.mul huPlus_cont.continuousOn)
      have hp₁_on : ContinuousOn p₁ (Set.Icc (0 : ℝ) 1) := by dsimp only [p₁]; fun_prop
      have hp₂_on : ContinuousOn p₂ (Set.Icc (0 : ℝ) 1) :=
        (continuousOn_const.mul hr₁).mul huPlus_cont.continuousOn
      have hp₃_on : ContinuousOn p₃ (Set.Icc (0 : ℝ) 1) := continuousOn_const.mul hr₁
      have hq₀_c : ContinuousOn q₀ (Set.Icc (0 : ℝ) 1) := continuousOn_id.mul hp₀_on
      have hq₁_c : ContinuousOn q₁ (Set.Icc (0 : ℝ) 1) := (continuousOn_id.mul hp₁_on).sub hp₀_on
      have hq₂_c : ContinuousOn q₂ (Set.Icc (0 : ℝ) 1) := (continuousOn_id.mul hp₂_on).sub hp₁_on
      have hq₃_c : ContinuousOn q₃ (Set.Icc (0 : ℝ) 1) := (continuousOn_id.mul hp₃_on).sub hp₂_on
      have hq₄_c : ContinuousOn q₄ (Set.Icc (0 : ℝ) 1) := hp₃_on.neg
      have hd_poly := hasDerivAt_poly4_integral_left hq₀_ii hq₁_ii hq₂_ii hq₃_ii hq₄_ii hbj_Ioo
        hq₀_c hq₁_c hq₂_c hq₃_c hq₄_c
      have hev : (fun t ↦ ∫ x in (0 : ℝ)..1,
            reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t))
                (mkCoeffVec α c)) x *
              reluBasisFull (Function.update b j t) j.succ x) =ᶠ[𝓝 (b j)]
          fun t ↦ (∫ x in t..1, q₀ x) + t * (∫ x in t..1, q₁ x) +
            t ^ 2 * (∫ x in t..1, q₂ x) + t ^ 3 * (∫ x in t..1, q₃ x) +
            t ^ 4 * (∫ x in t..1, q₄ x) := by
        filter_upwards [Ioo_mem_nhds hxm hxp] with t ht
        have ht0 : 0 ≤ t := h0_le.trans ht.1.le
        have ht1 : t ≤ 1 := ht.2.le.trans h_le1
        have hu_t_mem : MemLp
            (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t))
              (mkCoeffVec α c)) ⊤ μ₀ :=
          continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)
        have htot_ii : IntervalIntegrable
            (fun x ↦ reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t))
                (mkCoeffVec α c)) x *
              reluBasisFull (Function.update b j t) j.succ x) volume 0 1 :=
          ii_val_mul ((memLp_top_mul hr₁_mem (memLp_top_pow hu_t_mem 3)).add
            (memLp_top_mul hr₂_mem hu_t_mem))
            (continuous_memLp_top (by
              rw [show reluBasisFull (Function.update b j t) j.succ =
                fun x ↦ FreeKnotSpline.relu (x - t) by
                  ext x; simp [reluBasisFull_apply]]
              exact FreeKnotSpline.continuous_relu.comp (continuous_id.sub continuous_const)))
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (htot_ii.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht0 ht1)))
          (htot_ii.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ht0 ht1)))
        have h0t_zero : ∫ x in (0 : ℝ)..t,
            reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t))
                (mkCoeffVec α c)) x *
              reluBasisFull (Function.update b j t) j.succ x = 0 := by
          calc ∫ x in (0 : ℝ)..t,
                reactionHat r₁ r₂
                  (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t))
                    (mkCoeffVec α c)) x *
                  reluBasisFull (Function.update b j t) j.succ x
              = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
                refine intervalIntegral.integral_congr fun x hx ↦ ?_
                rw [Set.uIcc_of_le ht0] at hx
                simp [reluBasisFull_apply, hx.2]
            _ = 0 := intervalIntegral.integral_zero
        have ht1_congr : ∫ x in t..1,
            reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t))
                (mkCoeffVec α c)) x *
              reluBasisFull (Function.update b j t) j.succ x =
            ∫ x in t..1, (q₀ x + t * q₁ x + t ^ 2 * q₂ x + t ^ 3 * q₃ x + t ^ 4 * q₄ x) := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [Set.uIcc_of_le ht1] at hx
          rw [reluBasisFull_apply, ← Fin.succ_castSucc, mkKnotVec_interior, Function.update_self,
            FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr hx.1), reactionHat_def,
            reluExpansion_update_ge α c b j hx.1]
          dsimp only [q₀, q₁, q₂, q₃, q₄, p₀, p₁, p₂, p₃]; ring
        have ht_sub := Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ht0 ht1)
        have h0 := hq₀_ii.mono_set ht_sub
        have h1 := (hq₁_ii.mono_set ht_sub).const_mul t
        have h2 := (hq₂_ii.mono_set ht_sub).const_mul (t ^ 2)
        have h3 := (hq₃_ii.mono_set ht_sub).const_mul (t ^ 3)
        have h4 := (hq₄_ii.mono_set ht_sub).const_mul (t ^ 4)
        rw [← hadj, h0t_zero, zero_add, ht1_congr,
          intervalIntegral.integral_add (((h0.add h1).add h2).add h3) h4,
          intervalIntegral.integral_add ((h0.add h1).add h2) h3,
          intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1,
          intervalIntegral.integral_const_mul t, intervalIntegral.integral_const_mul (t ^ 2),
          intervalIntegral.integral_const_mul (t ^ 3), intervalIntegral.integral_const_mul (t ^ 4)]
      refine (hd_poly.congr_of_eventuallyEq hev).congr_deriv ?_
      have hq_val : q₀ (b j) + b j * q₁ (b j) + (b j) ^ 2 * q₂ (b j) +
          (b j) ^ 3 * q₃ (b j) + (b j) ^ 4 * q₄ (b j) = 0 := by
        dsimp only [q₀, q₁, q₂, q₃, q₄]; ring
      rw [hq_val, neg_zero, zero_add, crossMassInt_eq_integral_max hw_ii hb j.succ j]
      have hmax_bj : max (mkKnotVec b j.succ.castSucc) (b j) = b j := by
        rw [← Fin.succ_castSucc, mkKnotVec_interior, max_self]
      rw [hmax_bj, ← Fin.succ_castSucc, mkKnotVec_interior]
      have hsub_int : (∫ x in (b j)..1, hessianWeight r₁ r₂ α c b x * x) -
          b j * ∫ x in (b j)..1, hessianWeight r₁ r₂ α c b x =
          ∫ x in (b j)..1, hessianWeight r₁ r₂ α c b x * (x - b j) := by
        have hw_sub := hw_ii.mono_set
          (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hbj_Ioo.1.le hbj_Ioo.2.le))
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub
            (ii_congr_eq (hw_sub.mul_continuousOn continuousOn_id) (fun _ ↦ by simp only [id_eq]))
            (hw_sub.const_mul (b j))]
        refine intervalIntegral.integral_congr fun x _ ↦ by ring
      rw [hsub_int]
      have hbj_sub := Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hbj_Ioo.1.le hbj_Ioo.2.le)
      have h1 := hq₁_ii.mono_set hbj_sub
      have h2 := (hq₂_ii.mono_set hbj_sub).const_mul (2 * b j)
      have h3 := (hq₃_ii.mono_set hbj_sub).const_mul (3 * (b j) ^ 2)
      have h4 := (hq₄_ii.mono_set hbj_sub).const_mul (4 * (b j) ^ 3)
      have hr_ii : IntervalIntegrable
          (reactionHat r₁ r₂ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)))
          volume (b j) 1 :=
        (ii_congr_eq ((ii_val_mul hr₁_mem (memLp_top_pow hu0_mem 3)).add
          (ii_val_mul hr₂_mem hu0_mem))
          (fun x ↦ by rw [reactionHat_apply])).mono_set hbj_sub
      have hw_mul_ii : IntervalIntegrable
          (fun x ↦ hessianWeight r₁ r₂ α c b x * (x - b j)) volume (b j) 1 :=
        (hw_ii.mono_set hbj_sub).mul_continuousOn
          (continuous_id.sub continuous_const).continuousOn
      have hneg_ii : IntervalIntegrable
          (fun x ↦
            -reactionHat r₁ r₂ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) x)
          volume (b j) 1 := hr_ii.neg
      rw [mul_comm (∫ x in (b j)..1, hessianWeight r₁ r₂ α c b x * (x - b j)) (c j.succ),
        ← intervalIntegral.integral_const_mul (2 * b j),
        ← intervalIntegral.integral_const_mul (3 * (b j) ^ 2),
        ← intervalIntegral.integral_const_mul (4 * (b j) ^ 3),
        ← intervalIntegral.integral_add h1 h2,
        ← intervalIntegral.integral_add (h1.add h2) h3,
        ← intervalIntegral.integral_add ((h1.add h2).add h3) h4,
        ← intervalIntegral.integral_const_mul (c j.succ),
        ← intervalIntegral.integral_neg,
        ← intervalIntegral.integral_sub hneg_ii (hw_mul_ii.const_mul (c j.succ))]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hbj_Ioo.2.le] at hx
      have hu0x := hu0_eq_plus x hx.1; dsimp only [u0] at hu0x
      rw [reactionHat_def, hessianWeight_apply, hu0x]
      dsimp only [q₁, q₂, q₃, q₄, p₀, p₁, p₂, p₃, u0]; ring
    · simp only [hij, ↓reduceIte, zero_sub]
      let q := mkKnotVec b i.castSucc
      have hq_ge : 0 ≤ q := by
        rw [← mkKnotVec_zero b]; exact hb.isIntervalSubdivision.monotone (Fin.zero_le _)
      have hq_le : q ≤ 1 := by
        rw [← mkKnotVec_last b]; exact hb.isIntervalSubdivision.monotone (Fin.le_last _)
      have hq_ne : q ≠ b j := fun heq ↦ hij (Fin.ext (by
        have hinj := hb.strictMono.injective (a₁ := i.castSucc) (a₂ := j.succ.castSucc) (by
          rw [← Fin.succ_castSucc, mkKnotVec_interior]; exact heq)
        simpa using congrArg Fin.val hinj))
      have hd1 := hasDerivAt_integral_reaction_shift_weighted hr₁ hr₂ continuous_id α c hb j
        ⟨hq_ge, hq_le⟩ hq_ne
      have hd2 := (hasDerivAt_integral_reaction_shift_weighted (w := fun _ ↦ (1 : ℝ)) hr₁ hr₂
        continuous_const α c hb j ⟨hq_ge, hq_le⟩ hq_ne).const_mul q
      have hne_i : i.castSucc ≠ j.castSucc.succ := fun h ↦
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      have hev : (fun t ↦ ∫ x in (0 : ℝ)..1,
            reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t))
                (mkCoeffVec α c)) x *
              reluBasisFull (Function.update b j t) i x) =ᶠ[𝓝 (b j)]
          fun t ↦ (∫ x in q..1,
              id x * reactionHat r₁ r₂
                (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t))
                  (mkCoeffVec α c)) x) -
            q * ∫ x in q..1,
              (1 : ℝ) * reactionHat r₁ r₂
                (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t))
                  (mkCoeffVec α c)) x := by
        filter_upwards with t
        have hu_t_mem : MemLp
            (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t))
              (mkCoeffVec α c)) ⊤ μ₀ :=
          continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)
        have hr_t_ii : IntervalIntegrable
            (reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t)) (mkCoeffVec α c)))
            volume 0 1 :=
          ii_congr_eq ((ii_val_mul hr₁_mem (memLp_top_pow hu_t_mem 3)).add
            (ii_val_mul hr₂_mem hu_t_mem))
            (fun x ↦ by rw [reactionHat_apply])
        have htot_ii : IntervalIntegrable
            (fun x ↦ reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t))
                (mkCoeffVec α c)) x *
              FreeKnotSpline.relu (x - q)) volume 0 1 :=
          hr_t_ii.mul_continuousOn
            (FreeKnotSpline.continuous_relu.comp (continuous_id.sub continuous_const)).continuousOn
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (htot_ii.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hq_ge hq_le)))
          (htot_ii.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hq_ge hq_le)))
        have h0q_zero : ∫ x in (0 : ℝ)..q,
            reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t))
                (mkCoeffVec α c)) x *
              FreeKnotSpline.relu (x - q) = 0 := by
          calc ∫ x in (0 : ℝ)..q,
                reactionHat r₁ r₂
                  (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t))
                    (mkCoeffVec α c)) x *
                  FreeKnotSpline.relu (x - q)
              = ∫ _ in (0 : ℝ)..q, (0 : ℝ) := by
                refine intervalIntegral.integral_congr fun x hx ↦ ?_
                rw [Set.uIcc_of_le hq_ge] at hx
                simp [hx.2]
            _ = 0 := intervalIntegral.integral_zero
        have hq1_congr : ∫ x in q..1,
            reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t))
                (mkCoeffVec α c)) x *
              FreeKnotSpline.relu (x - q) =
            (∫ x in q..1,
              id x * reactionHat r₁ r₂
                (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t))
                  (mkCoeffVec α c)) x) -
              q * ∫ x in q..1,
                (1 : ℝ) * reactionHat r₁ r₂
                  (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t))
                    (mkCoeffVec α c)) x := by
          have hr_sub := hr_t_ii.mono_set
            (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hq_ge hq_le))
          rw [← intervalIntegral.integral_const_mul q,
            ← intervalIntegral.integral_sub
              (ii_congr_eq (hr_sub.mul_continuousOn continuousOn_id) (fun x ↦ mul_comm _ _))
              (ii_congr_eq (hr_sub.const_mul q) (fun x ↦ by ring))]
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [Set.uIcc_of_le hq_le] at hx
          rw [FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr hx.1)]
          simp only [id_eq, one_mul]; ring
        simp only [reluBasisFull_apply, mkKnotVec_update, Function.update_of_ne hne_i]
        rw [← mkKnotVec_update]
        change ∫ x in (0 : ℝ)..1,
          reactionHat r₁ r₂
            (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t)) (mkCoeffVec α c)) x *
            FreeKnotSpline.relu (x - q) = _
        rw [← hadj, h0q_zero, zero_add, hq1_congr]
      refine ((hd1.sub hd2).congr_of_eventuallyEq hev).congr_deriv ?_
      rw [crossMassInt_eq_integral_max hw_ii hb i j]
      simp only [id_eq, one_mul]
      have hcongr1 : ∫ x in max q (b j)..1, x * hessianWeight r₁ r₂ α c b x =
          ∫ x in max q (b j)..1, hessianWeight r₁ r₂ α c b x * x :=
        intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
      rw [hcongr1]
      dsimp only [q]
      ring
  -- 3. Derivative of `- loadVecFull f (update b j t) i`
  have hd_load : HasDerivAt (fun t ↦ -loadVecFull f (Function.update b j t) i)
      (if i = j.succ then ∫ x in (b j)..1, f x else 0) (b j) := by
    by_cases hij : i = j.succ
    · subst hij
      simp only [↓reduceIte]
      let fx : ℝ → ℝ := fun x ↦ f x * x
      have hfx_ii : IntervalIntegrable fx volume 0 1 :=
        ii_val_mul (continuousOn_memLp_top hf) (continuous_memLp_top continuous_id)
      have d1 := hasDerivAt_integral_left_of_continuousOn hfx_ii hbj_Ioo (hf.mul continuousOn_id)
      have d2 := (hasDerivAt_id (b j)).mul
        (hasDerivAt_integral_left_of_continuousOn hf_ii hbj_Ioo hf)
      refine ((d1.sub d2).neg.congr_of_eventuallyEq ?_).congr_deriv
        (by dsimp only [fx]; simp only [id_eq]; ring)
      filter_upwards [Ioo_mem_nhds hxm hxp] with t ht
      have ht0 : 0 ≤ t := h0_le.trans ht.1.le
      have ht1 : t ≤ 1 := ht.2.le.trans h_le1
      have htot_ii : IntervalIntegrable (fun x ↦ f x * FreeKnotSpline.relu (x - t)) volume 0 1 :=
        hf_ii.mul_continuousOn
          (FreeKnotSpline.continuous_relu.comp (continuous_id.sub continuous_const)).continuousOn
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (htot_ii.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht0 ht1)))
        (htot_ii.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ht0 ht1)))
      have h0t : ∫ x in (0 : ℝ)..t, f x * FreeKnotSpline.relu (x - t) = 0 := by
        calc ∫ x in (0 : ℝ)..t, f x * FreeKnotSpline.relu (x - t)
            = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
              refine intervalIntegral.integral_congr fun x hx ↦ ?_
              rw [Set.uIcc_of_le ht0] at hx
              simp [hx.2]
          _ = 0 := intervalIntegral.integral_zero
      have ht1_eq : ∫ x in t..1, f x * FreeKnotSpline.relu (x - t) =
          (∫ x in t..1, fx x) - t * ∫ x in t..1, f x := by
        have ht_sub := Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ht0 ht1)
        have h1 := hfx_ii.mono_set ht_sub
        have h2 := (hf_ii.mono_set ht_sub).const_mul t
        rw [← intervalIntegral.integral_const_mul t, ← intervalIntegral.integral_sub h1 h2]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le ht1] at hx
        rw [FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr hx.1)]
        dsimp only [fx]; ring
      simp only [loadVecFull_apply, reluBasisFull_apply, ← Fin.succ_castSucc,
        mkKnotVec_interior, Function.update_self, Pi.neg_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
      rw [← hadj, h0t, zero_add, ht1_eq]
    · simp only [hij, ↓reduceIte]
      have hne_i : i.castSucc ≠ j.castSucc.succ := fun h ↦
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      refine (hasDerivAt_const (b j) (-loadVecFull f b i)).congr_of_eventuallyEq ?_
      filter_upwards with t
      simp only [loadVecFull_apply, reluBasisFull_apply, mkKnotVec_update,
        Function.update_of_ne hne_i]
  -- 4. Derivative of `- β * boundaryVec (update b j t) i`
  have hd_bdry : HasDerivAt (fun t ↦ -(β * boundaryVec (Function.update b j t) i))
      (if i = j.succ then β else 0) (b j) := by
    by_cases hij : i = j.succ
    · subst hij
      simp only [↓reduceIte]
      refine (((hasDerivAt_const (b j) (1 : ℝ)).sub
        (hasDerivAt_id (b j))).const_mul β).neg.congr_of_eventuallyEq
        ?_ |>.congr_deriv (by ring)
      filter_upwards [Ioo_mem_nhds hxm hxp] with t ht
      have ht1 : t ≤ 1 := ht.2.le.trans h_le1
      simp only [boundaryVec_apply, reluBasisFull_apply, ← Fin.succ_castSucc,
        mkKnotVec_interior, Function.update_self,
        FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr ht1),
        Pi.neg_apply, Pi.sub_apply, id_eq]
    · simp only [hij, ↓reduceIte]
      have hne_i : i.castSucc ≠ j.castSucc.succ := fun h ↦
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      refine (hasDerivAt_const (b j) (-(β * boundaryVec b i))).congr_of_eventuallyEq ?_
      filter_upwards with t
      simp only [boundaryVec_apply, reluBasisFull_apply, mkKnotVec_update,
        Function.update_of_ne hne_i]
  rw [show (fun t ↦ gradC a r₁ r₂ f α β c (Function.update b j t) i) =
      fun t ↦ (stiffMatFull a (Function.update b j t) *ᵥ c) i +
        (∫ x in (0 : ℝ)..1,
          reactionHat r₁ r₂
            (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t)) (mkCoeffVec α c)) x *
            reluBasisFull (Function.update b j t) i x) +
        (-loadVecFull f (Function.update b j t) i) +
        (-(β * boundaryVec (Function.update b j t) i)) from
    funext fun t ↦ by rw [gradC_apply]; ring]
  refine (((hd_stiff.add hd_react).add hd_load).add hd_bdry).congr_deriv ?_
  by_cases hij : i = j.succ
  · subst hij
    simp only [↓reduceIte, hessian12_def, residualOffDiag_apply, breakpointResidual_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    have hsub_int : (∫ x in (b j)..1, (f x -
          reactionHat r₁ r₂ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) x)) =
        (∫ x in (b j)..1, f x) -
          ∫ x in (b j)..1,
            reactionHat r₁ r₂ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) x := by
      have hbj_sub := Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hbj_Ioo.1.le hbj_Ioo.2.le)
      have h1 := hf_ii.mono_set hbj_sub
      have h2 : IntervalIntegrable
          (reactionHat r₁ r₂ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)))
          volume (b j) 1 :=
        (ii_congr_eq ((ii_val_mul hr₁_mem (memLp_top_pow hu0_mem 3)).add
          (ii_val_mul hr₂_mem hu0_mem))
          (fun x ↦ by rw [reactionHat_apply])).mono_set hbj_sub
      exact intervalIntegral.integral_sub h1 h2
    rw [hsub_int]; ring
  · simp only [hij, ↓reduceIte, hessian12_def, residualOffDiag_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    ring

end Papers.arxiv_2610_17553
