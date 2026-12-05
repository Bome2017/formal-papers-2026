module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Niles-Weed, Jacob Shkrob, "Nearly
   sharp comparison results for sliced and max-sliced Wasserstein distances",
   arXiv:2608.13374 (v1), https://arxiv.org/abs/2608.13374. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13374.PerturbedDiskMeasure

import Mathlib.Analysis.Calculus.Taylor

/-!
# Projected Kantorovich–Rubinstein Decay for Perturbed Disk Signed Measures

This module proves the sharp one-dimensional projected Kantorovich–Rubinstein decay bound for
the normal-direction perturbed disk signed measure $\lambda^{(r \varepsilon)}_{(u, z, r)}$ of
`arXiv:2608.13374v1` (`\label{lem: upper w_1}`).

## Main declarations

- `exists_krNorm_map_euclideanSliceMap_diskPerturbedSignedMeasure_sub_le`,
  `exists_krNorm_map_euclideanSliceMap_diskPerturbedSignedMeasure_sub_le_ofReal`:
  one-dimensional projected Kantorovich–Rubinstein bound
  $\|\theta_\#(\lambda^{(r \varepsilon)}_{(u, z, r)} - \lambda_{(u, z, r)})\|_{\mathrm{KR}} \le
  C_{d, g} r \min(\varepsilon, \varepsilon^{d + 2} / \beta^{d + 1})$ for
  $\beta = \sqrt{1 - \langle u, \theta \rangle^2}$.

## Source correspondence

- Section 2.2 (`\label{lem: upper w_1}`):
  `exists_krNorm_map_euclideanSliceMap_diskPerturbedSignedMeasure_sub_le`,
  `exists_krNorm_map_euclideanSliceMap_diskPerturbedSignedMeasure_sub_le_ofReal`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal InnerProductSpace Nat Topology

namespace Papers.arxiv_2608_13374

/-! ### One-dimensional projected Kantorovich–Rubinstein decay bound -/

section ProjectedPerturbationBound

private lemma hasDerivAt_posPart_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (max 0 y) ^ p) (p * (max 0 x) ^ (p - 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : (fun y : ℝ ↦ (max 0 y) ^ p) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      simp [max_eq_left hy.le, Real.zero_rpow (by linarith : p ≠ 0)]
    rw [max_eq_left hx.le, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero]
    exact heq.hasDerivAt_iff.mpr (hasDerivAt_const x 0)
  · rw [max_self, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero]
    have hleft : HasDerivWithinAt (fun y : ℝ ↦ (max 0 y) ^ p) 0 (Iic (0 : ℝ)) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ by
          simp [max_eq_left (mem_Iic.mp hy), Real.zero_rpow (by linarith : p ≠ 0)])
        (by simp [Real.zero_rpow (by linarith : p ≠ 0)])
    have hd := (Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (p := p)
      (Or.inr hp.le)).hasDerivWithinAt (s := Ici (0 : ℝ))
    rw [Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero] at hd
    have hright : HasDerivWithinAt (fun y : ℝ ↦ (max 0 y) ^ p) 0 (Ici (0 : ℝ)) 0 :=
      hd.congr_of_eventuallyEq (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ by
        simp [max_eq_right (mem_Ici.mp hy)]) (by simp [Real.zero_rpow (by linarith : p ≠ 0)])
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  · have heq : (fun y : ℝ ↦ (max 0 y) ^ p) =ᶠ[𝓝 x] fun y ↦ y ^ p := by
      filter_upwards [lt_mem_nhds hx] with y hy; simp [max_eq_right hy.le]
    rw [max_eq_right hx.le]
    exact heq.hasDerivAt_iff.mpr (Real.hasDerivAt_rpow_const (Or.inl hx.ne'))

private lemma contDiff_posPart_rpow {n : ℕ} {p : ℝ} (hnp : (n : ℝ) < p) :
    ContDiff ℝ n (fun x : ℝ ↦ (max 0 x) ^ p) := by
  induction n generalizing p with
  | zero =>
    rw [Nat.cast_zero] at hnp
    exact contDiff_zero.mpr ((continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr hnp.le)
  | succ n ih =>
    have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast Nat.succ_pos n) hnp
    have hnp' : (n : ℝ) < p - 1 := by push_cast at hnp; linarith
    have hderiv_eq : deriv (fun x : ℝ ↦ (max 0 x) ^ p) = fun x ↦ p * (max 0 x) ^ (p - 1) :=
      funext fun x ↦ (hasDerivAt_posPart_rpow hp1 x).deriv
    rw [Nat.cast_add_one, contDiff_succ_iff_deriv, hderiv_eq]
    simp only [WithTop.natCast_ne_top, IsEmpty.forall_iff, true_and]
    exact ⟨fun x ↦ (hasDerivAt_posPart_rpow hp1 x).differentiableAt, (ih hnp').const_smul p⟩

private lemma contDiff_diskMarginalDensity {d : ℕ} (hd : 2 ≤ d) :
    ContDiff ℝ d (diskMarginalDensity d) := by
  have hlt : (d : ℝ) < (3 * (d : ℝ)) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsmul : ContDiff ℝ d (fun t : ℝ ↦
      diskMarginalConst d * (max 0 (1 - t ^ 2)) ^ ((3 * (d : ℝ)) / 2)) :=
    contDiff_const.mul ((contDiff_posPart_rpow hlt).comp (contDiff_const.sub (contDiff_id.pow 2)))
  have heq : diskMarginalDensity d = fun t : ℝ ↦
      diskMarginalConst d * (max 0 (1 - t ^ 2)) ^ ((3 * (d : ℝ)) / 2) := by
    ext t; exact diskMarginalDensity_def d t
  rwa [heq]

private def diskMarginalCdf (d : ℕ) (w : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..w, diskMarginalDensity d t

private lemma hasDerivAt_diskMarginalCdf (d : ℕ) (hd : 2 ≤ d) (w : ℝ) :
    HasDerivAt (diskMarginalCdf d) (diskMarginalDensity d w) w :=
  ((contDiff_diskMarginalDensity hd).continuous.integral_hasStrictDerivAt (-1) w).hasDerivAt

private lemma contDiff_diskMarginalCdf {d : ℕ} (hd : 2 ≤ d) :
    ContDiff ℝ (d + 1 : ℕ) (diskMarginalCdf d) := by
  rw [Nat.cast_add_one, contDiff_succ_iff_deriv,
    show deriv (diskMarginalCdf d) = diskMarginalDensity d from
      funext fun w ↦ (hasDerivAt_diskMarginalCdf d hd w).deriv]
  simp only [WithTop.natCast_ne_top, IsEmpty.forall_iff, true_and]
  exact ⟨fun w ↦ (hasDerivAt_diskMarginalCdf d hd w).differentiableAt,
    contDiff_diskMarginalDensity hd⟩

private lemma diskMarginalCdf_eq_zero_of_le_neg_one {d : ℕ} (hd : 2 ≤ d) {w : ℝ} (hw : w ≤ -1) :
    diskMarginalCdf d w = 0 := by
  unfold diskMarginalCdf
  rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hw, neg_eq_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  rw [mem_Ioc] at ht
  exact diskMarginalDensity_eq_zero_of_one_le_abs hd (by rw [abs_of_neg (by linarith)]; linarith)

private lemma diskMarginalCdf_eq_of_one_le {d : ℕ} (hd : 2 ≤ d) {w : ℝ} (hw : 1 ≤ w) :
    diskMarginalCdf d w = diskMarginalCdf d 1 := by
  unfold diskMarginalCdf
  have hcont := (contDiff_diskMarginalDensity hd).continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) 1) (hcont.intervalIntegrable 1 w)]
  have hzero : ∫ t in (1 : ℝ)..w, diskMarginalDensity d t = 0 := by
    rw [intervalIntegral.integral_of_le hw]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [mem_Ioc] at ht
    exact diskMarginalDensity_eq_zero_of_one_le_abs hd (by rw [abs_of_pos (by linarith)]; linarith)
  rw [hzero, add_zero]

private lemma iteratedDeriv_diskMarginalDensity_eq_zero_of_one_le_abs {d : ℕ} (hd : 2 ≤ d)
    {k : ℕ} {t : ℝ} (ht : 1 ≤ |t|) (hk : k ≤ d) :
    iteratedDeriv k (diskMarginalDensity d) t = 0 := by
  have hlt_zero : ∀ y : ℝ, 1 < |y| → iteratedDeriv k (diskMarginalDensity d) y = 0 := fun y hy ↦ by
    have heq_zero : diskMarginalDensity d =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
      exact diskMarginalDensity_eq_zero_of_one_le_abs hd hz.le
    rw [heq_zero.iteratedDeriv_eq, iteratedDeriv_const]; split_ifs <;> rfl
  rcases lt_or_eq_of_le ht with hlt | heq
  · exact hlt_zero t hlt
  · have hcont : Continuous (iteratedDeriv k (diskMarginalDensity d)) :=
      (contDiff_diskMarginalDensity hd).continuous_iteratedDeriv k (by exact_mod_cast hk)
    rcases abs_eq (zero_le_one' ℝ) |>.mp heq.symm with rfl | rfl
    · have : (𝓝[Ioi (1 : ℝ)] (1 : ℝ)).NeBot := nhdsGT_neBot (1 : ℝ)
      exact tendsto_nhds_unique
        (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ))))
        (tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦
          (hlt_zero y (by rw [mem_Ioi] at hy; rw [abs_of_pos (by linarith)]; exact hy)).symm))
    · have : (𝓝[Iio (-1 : ℝ)] (-1 : ℝ)).NeBot := nhdsLT_neBot (-1 : ℝ)
      exact tendsto_nhds_unique
        (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (-1 : ℝ))))
        (tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦
          (hlt_zero y (by rw [mem_Iio] at hy; rw [abs_of_neg (by linarith)]; linarith)).symm))

private lemma exists_lipschitz_iteratedDeriv_diskMarginalCdf {d : ℕ} (hd : 2 ≤ d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : ℝ,
      |iteratedDeriv (d + 1) (diskMarginalCdf d) x -
        iteratedDeriv (d + 1) (diskMarginalCdf d) y| ≤ M * |x - y| := by
  have heq_deriv : iteratedDeriv (d + 1) (diskMarginalCdf d) =
      iteratedDeriv d (diskMarginalDensity d) := by
    rw [iteratedDeriv_succ',
      show deriv (diskMarginalCdf d) = diskMarginalDensity d from
        funext fun w ↦ (hasDerivAt_diskMarginalCdf d hd w).deriv]
  let p : ℝ := (3 * (d : ℝ)) / 2
  have hp_le : ((d + 1 : ℕ) : ℝ) ≤ p := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    push_cast; dsimp [p]; linarith
  let ftilde : ℝ → ℝ := fun y ↦ diskMarginalConst d * (1 - y ^ 2) ^ p
  have hftilde_cd : ContDiff ℝ (d + 1 : ℕ) ftilde :=
    contDiff_const.mul ((Real.contDiff_rpow_const_of_le hp_le).comp
      (contDiff_const.sub (contDiff_id.pow 2)))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hftilde_cd.continuous_iteratedDeriv (d + 1) le_rfl).continuousOn
  let M : ℝ := max B 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  let ψ := iteratedDeriv d (diskMarginalDensity d)
  have hψ_cont : Continuous ψ :=
    (contDiff_diskMarginalDensity hd).continuous_iteratedDeriv d le_rfl
  have hψ_zero : ∀ t : ℝ, 1 ≤ |t| → ψ t = 0 :=
    fun t ht ↦ iteratedDeriv_diskMarginalDensity_eq_zero_of_one_le_abs hd ht le_rfl
  have hbound_Ioo : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt ψ (iteratedDeriv (d + 1) ftilde t) t ∧
      ‖iteratedDeriv (d + 1) ftilde t‖ ≤ M := fun t ht ↦ by
    have heq_iter : ψ =ᶠ[𝓝 t] iteratedDeriv d ftilde := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
      have hy_eq : diskMarginalDensity d =ᶠ[𝓝 y] ftilde := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        rw [diskMarginalDensity_def, max_eq_right (by rw [mem_Ioo] at hz; nlinarith)]
      exact hy_eq.iteratedDeriv_eq d
    have hd_ft : HasDerivAt (iteratedDeriv d ftilde) (iteratedDeriv (d + 1) ftilde t) t := by
      rw [iteratedDeriv_succ]; exact (hftilde_cd.differentiable_iteratedDeriv' d t).hasDerivAt
    exact ⟨heq_iter.hasDerivAt_iff.mpr hd_ft, (hB t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _)⟩
  have hψ_lip_Icc : ∀ u v : ℝ, u ∈ Icc (-1 : ℝ) 1 → v ∈ Icc (-1 : ℝ) 1 → u ≤ v →
      |ψ v - ψ u| ≤ M * (v - u) := by
    intro u v hu hv huv; rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · by_cases hu_gt : -1 < u
      · simpa [Real.norm_eq_abs] using
          norm_image_sub_le_of_norm_deriv_right_le_segment hψ_cont.continuousOn
            (fun x hx ↦ (hbound_Ioo x ⟨lt_of_lt_of_le hu_gt hx.1,
              lt_of_lt_of_le hx.2 hv.2⟩).1.hasDerivWithinAt)
            (fun x hx ↦ (hbound_Ioo x ⟨lt_of_lt_of_le hu_gt hx.1,
              lt_of_lt_of_le hx.2 hv.2⟩).2)
            v (right_mem_Icc.mpr huv)
      · have hu_eq : u = -1 := le_antisymm (not_lt.mp hu_gt) hu.1
        subst hu_eq
        have h_lim : ∀ w ∈ Ioo (-1 : ℝ) v, |ψ v - ψ w| ≤ M * (v - w) := fun w hw ↦ by
          simpa [Real.norm_eq_abs] using
            norm_image_sub_le_of_norm_deriv_right_le_segment hψ_cont.continuousOn
              (fun x hx ↦ (hbound_Ioo x ⟨lt_of_lt_of_le hw.1 hx.1,
                lt_of_lt_of_le hx.2 hv.2⟩).1.hasDerivWithinAt)
              (fun x hx ↦ (hbound_Ioo x ⟨lt_of_lt_of_le hw.1 hx.1,
                lt_of_lt_of_le hx.2 hv.2⟩).2)
              v (right_mem_Icc.mpr hw.2.le)
        have : (𝓝[Ioi (-1 : ℝ)] (-1 : ℝ)).NeBot := nhdsGT_neBot (-1 : ℝ)
        exact le_of_tendsto_of_tendsto
          (((continuous_const.sub hψ_cont).abs.continuousAt.tendsto).mono_left
            (nhdsWithin_le_nhds (s := Ioi (-1 : ℝ))))
          (((continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.tendsto
            ).mono_left (nhdsWithin_le_nhds (s := Ioi (-1 : ℝ))))
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT hlt) h_lim)
  have hclamp_lip : LipschitzWith 1 (fun t : ℝ ↦ max (-1 : ℝ) (min 1 t)) :=
    (LipschitzWith.id.const_min 1).const_max (-1)
  have hψ_lip_le : ∀ x y : ℝ, x ≤ y → |ψ y - ψ x| ≤ M * (y - x) := fun x y hxy ↦ by
    let xc := max (-1 : ℝ) (min 1 x); let yc := max (-1 : ℝ) (min 1 y)
    have hclamp_val : ∀ t : ℝ, ψ t = ψ (max (-1 : ℝ) (min 1 t)) := fun t ↦ by
      by_cases ht1 : t ≤ -1
      · rw [max_eq_left (min_le_of_right_le ht1),
          hψ_zero t (by rw [abs_of_neg (by linarith)]; linarith), hψ_zero (-1) (by norm_num)]
      · by_cases ht2 : 1 ≤ t
        · rw [min_eq_left ht2, max_eq_right (by norm_num),
            hψ_zero t (by rw [abs_of_pos (by linarith)]; exact ht2), hψ_zero 1 (by norm_num)]
        · rw [min_eq_right (le_of_not_ge ht2), max_eq_right (le_of_not_ge ht1)]
    have hxy_c : xc ≤ yc := max_le_max_left (-1) (min_le_min_left 1 hxy)
    have hdiff_c : yc - xc ≤ y - x := by
      have hd := hclamp_lip.dist_le_mul y x
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hxy_c), abs_of_nonneg (sub_nonneg.mpr hxy)] at hd
      exact hd
    rw [hclamp_val x, hclamp_val y]
    exact (hψ_lip_Icc xc yc ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩ hxy_c).trans
      (mul_le_mul_of_nonneg_left hdiff_c hM_nonneg)
  refine ⟨M, hM_nonneg, fun x y ↦ ?_⟩; rw [heq_deriv]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (ψ x) (ψ y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hψ_lip_le x y hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hψ_lip_le y x hyx

private lemma taylor_order_succ_sub_integral {F : ℝ → ℝ} {n : ℕ}
    (hF : ContDiff ℝ (n + 1 : ℕ) F) (w u : ℝ) :
    F (w - u) - F w =
      (∑ j ∈ Finset.Icc 1 (n + 1), ((j ! : ℝ)⁻¹ * (-u) ^ j) * iteratedDeriv j F w) +
      ((n ! : ℝ)⁻¹ * (-u) ^ (n + 1)) *
        ∫ v in (0 : ℝ)..1, (1 - v) ^ n *
          (iteratedDeriv (n + 1) F (w - u * v) - iteratedDeriv (n + 1) F w) := by
  by_cases hu0 : u = 0
  · subst hu0
    have hsum0 : ∑ j ∈ Finset.Icc 1 (n + 1),
        ((j ! : ℝ)⁻¹ * (0 : ℝ) ^ j) * iteratedDeriv j F w = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; rw [zero_pow (by omega), mul_zero, zero_mul]
    simp [hsum0]
  have hrem := taylor_integral_remainder (f := F) (x₀ := w) (x := w - u) (n := n) hF.contDiffOn
  have huniq : UniqueDiffOn ℝ (uIcc w (w - u)) :=
    uniqueDiffOn_uIcc (by intro h; exact hu0 (by linarith))
  have hpoly : taylorWithinEval F n (uIcc w (w - u)) w (w - u) =
      F w + ∑ j ∈ Finset.Icc 1 n, ((j ! : ℝ)⁻¹ * (-u) ^ j) * iteratedDeriv j F w := by
    rw [taylor_within_apply]
    have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    congr 1
    · simp [iteratedDerivWithin_zero]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hj_cd : ContDiffAt ℝ j F w :=
        (hF.of_le (by exact_mod_cast Nat.le_succ_of_le hj.2)).contDiffAt
      rw [show w - u - w = -u by ring, smul_eq_mul,
        iteratedDerivWithin_eq_iteratedDeriv huniq hj_cd left_mem_uIcc]
  have hint_chg : (∫ t in w..(w - u),
      ((w - u - t) ^ n / (n ! : ℝ)) •
        iteratedDerivWithin (n + 1) F (uIcc w (w - u)) t) =
      ((n ! : ℝ)⁻¹ * (-u) ^ (n + 1)) *
        ∫ v in (0 : ℝ)..1, (1 - v) ^ n * iteratedDeriv (n + 1) F (w - u * v) := by
    have hcongr : ∫ t in w..(w - u),
        ((w - u - t) ^ n / (n ! : ℝ)) •
          iteratedDerivWithin (n + 1) F (uIcc w (w - u)) t =
        ∫ t in w..(w - u),
          ((w - u - t) ^ n / (n ! : ℝ)) * iteratedDeriv (n + 1) F t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv huniq hF.contDiffAt ht]
    have hmul : u * ∫ v in (0 : ℝ)..1,
        ((w - u - (w - u * v)) ^ n / (n ! : ℝ)) * iteratedDeriv (n + 1) F (w - u * v) =
        ∫ t in (w - u)..w,
          ((w - u - t) ^ n / (n ! : ℝ)) * iteratedDeriv (n + 1) F t := by
      simpa [smul_eq_mul] using intervalIntegral.smul_integral_comp_sub_mul
        (f := fun t ↦ ((w - u - t) ^ n / (n ! : ℝ)) * iteratedDeriv (n + 1) F t)
        (a := (0 : ℝ)) (b := 1) u w
    rw [hcongr, intervalIntegral.integral_symm (w - u) w, ← hmul, ← neg_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [show w - u - (w - u * v) = (-u) * (1 - v) by ring, mul_pow, pow_succ' (-u) n]; ring
  have h1_int : ∫ v in (0 : ℝ)..1, (1 - v) ^ n = ((n + 1 : ℝ))⁻¹ := by
    have hd : ∀ v ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ - ((1 - t) ^ (n + 1) / (n + 1 : ℝ))) ((1 - v) ^ n) v := by
      intro v _
      have h2 := (((hasDerivAt_id v).const_sub 1).pow (n + 1)).div_const (n + 1 : ℝ) |>.neg
      refine h2.congr_deriv ?_
      have hne : (n + 1 : ℝ) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel, id_eq]; push_cast; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp [zero_pow (Nat.succ_ne_zero n), div_eq_inv_mul]
  have h_extra : (((n + 1)! : ℝ)⁻¹ * (-u) ^ (n + 1)) * iteratedDeriv (n + 1) F w =
      ((n ! : ℝ)⁻¹ * (-u) ^ (n + 1)) *
        ∫ v in (0 : ℝ)..1, (1 - v) ^ n * iteratedDeriv (n + 1) F w := by
    rw [intervalIntegral.integral_mul_const, h1_int, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]; field_simp
  have hsum_split : ∑ j ∈ Finset.Icc 1 (n + 1),
      ((j ! : ℝ)⁻¹ * (-u) ^ j) * iteratedDeriv j F w =
      (∑ j ∈ Finset.Icc 1 n, ((j ! : ℝ)⁻¹ * (-u) ^ j) * iteratedDeriv j F w) +
        (((n + 1)! : ℝ)⁻¹ * (-u) ^ (n + 1)) * iteratedDeriv (n + 1) F w := by
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]
  have hcont_iter : Continuous (iteratedDeriv (n + 1) F) :=
    hF.continuous_iteratedDeriv (n + 1) le_rfl
  have hsub_int : (∫ v in (0 : ℝ)..1,
      (1 - v) ^ n * iteratedDeriv (n + 1) F (w - u * v)) -
      (∫ v in (0 : ℝ)..1, (1 - v) ^ n * iteratedDeriv (n + 1) F w) =
      ∫ v in (0 : ℝ)..1, (1 - v) ^ n *
        (iteratedDeriv (n + 1) F (w - u * v) - iteratedDeriv (n + 1) F w) := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hpoly, hint_chg] at hrem; rw [hsum_split, h_extra, ← hsub_int]; linarith

private lemma norm_diskMarginalCdf_mixture_le {d : ℕ} (hd : 2 ≤ d)
    {g : ℝ → ℝ} (hg : IsMomentWeight d g) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM_lip : ∀ x y : ℝ,
      |iteratedDeriv (d + 1) (diskMarginalCdf d) x -
        iteratedDeriv (d + 1) (diskMarginalCdf d) y| ≤ M * |x - y|)
    (h w : ℝ) :
    |∫ s in Icc (-1 : ℝ) 1,
      g s * (diskMarginalCdf d (w - s * h) - diskMarginalCdf d w)| ≤
      (M / ((d ! : ℝ)) * ∫ s in Icc (-1 : ℝ) 1, |g s|) * |h| ^ (d + 2) := by
  let F := diskMarginalCdf d
  have hF_cd : ContDiff ℝ (d + 1 : ℕ) F := contDiff_diskMarginalCdf hd
  have hF_iter_cont : Continuous (iteratedDeriv (d + 1) F) :=
    hF_cd.continuous_iteratedDeriv (d + 1) le_rfl
  have hg_cont : Continuous g := hg.continuous
  let R : ℝ → ℝ := fun s ↦ ((d ! : ℝ)⁻¹ * (-(s * h)) ^ (d + 1)) *
    ∫ v in (0 : ℝ)..1, (1 - v) ^ d *
      (iteratedDeriv (d + 1) F (w - s * h * v) - iteratedDeriv (d + 1) F w)
  have hR_cont : Continuous R := Continuous.mul (by fun_prop)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1)
  have hexp : ∀ s : ℝ, g s * (F (w - s * h) - F w) =
      (∑ j ∈ Finset.Icc 1 (d + 1),
        (((j ! : ℝ)⁻¹ * (-h) ^ j) * iteratedDeriv j F w) * (s ^ j * g s)) + g s * R s := fun s ↦ by
    rw [taylor_order_succ_sub_integral hF_cd w (s * h), mul_add, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show -(s * h) = (-h) * s by ring, mul_pow]; ring
  have hsum_cont : Continuous (fun s : ℝ ↦ ∑ j ∈ Finset.Icc 1 (d + 1),
      (((j ! : ℝ)⁻¹ * (-h) ^ j) * iteratedDeriv j F w) * (s ^ j * g s)) := by fun_prop
  have hvanish : ∫ s in Icc (-1 : ℝ) 1,
      (∑ j ∈ Finset.Icc 1 (d + 1),
        (((j ! : ℝ)⁻¹ * (-h) ^ j) * iteratedDeriv j F w) * (s ^ j * g s)) = 0 := by
    rw [integral_finsetSum _ fun j _ ↦ Continuous.integrableOn_Icc (by fun_prop)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [integral_const_mul, hg.integral_pow_mul_eq_zero hj, mul_zero]
  have hsum_int : IntegrableOn (fun s : ℝ ↦ ∑ j ∈ Finset.Icc 1 (d + 1),
      (((j ! : ℝ)⁻¹ * (-h) ^ j) * iteratedDeriv j F w) * (s ^ j * g s)) (Icc (-1 : ℝ) 1) :=
    hsum_cont.integrableOn_Icc
  have hR_int : IntegrableOn (fun s : ℝ ↦ g s * R s) (Icc (-1 : ℝ) 1) :=
    (hg_cont.mul hR_cont).integrableOn_Icc
  have heq_int : ∫ s in Icc (-1 : ℝ) 1, g s * (F (w - s * h) - F w) =
      ∫ s in Icc (-1 : ℝ) 1, g s * R s := by
    have hcongr : ∫ s in Icc (-1 : ℝ) 1, g s * (F (w - s * h) - F w) =
        ∫ s in Icc (-1 : ℝ) 1,
          (∑ j ∈ Finset.Icc 1 (d + 1),
            (((j ! : ℝ)⁻¹ * (-h) ^ j) * iteratedDeriv j F w) * (s ^ j * g s)) + g s * R s :=
      setIntegral_congr_ae measurableSet_Icc (Filter.Eventually.of_forall fun s _ ↦ hexp s)
    rw [hcongr, integral_add hsum_int hR_int, hvanish, zero_add]
  rw [heq_int]
  have hR_bd : ∀ s ∈ Icc (-1 : ℝ) 1,
      |g s * R s| ≤ (|g s| * (M / (d ! : ℝ))) * |h| ^ (d + 2) := fun s hs ↦ by
    have hs_abs : |s| ≤ 1 := abs_le.mpr hs
    have hv_bd : |∫ v in (0 : ℝ)..1, (1 - v) ^ d *
        (iteratedDeriv (d + 1) F (w - s * h * v) - iteratedDeriv (d + 1) F w)| ≤ M * |h| := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpoint : ∀ v ∈ Ioc (0 : ℝ) 1,
          ‖(1 - v) ^ d *
            (iteratedDeriv (d + 1) F (w - s * h * v) - iteratedDeriv (d + 1) F w)‖ ≤
            M * |h| := fun v hv ↦ by
        rw [mem_Ioc] at hv
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by linarith : 0 ≤ 1 - v)]
        have h1v : (1 - v) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have hlip := hM_lip (w - s * h * v) w
        rw [show (w - s * h * v) - w = -(s * h * v) by ring, abs_neg, abs_mul, abs_mul,
          abs_of_pos hv.1] at hlip
        have hv1 : |s| * |h| * v ≤ |h| := by
          calc |s| * |h| * v ≤ 1 * |h| * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _)) hv.2 hv.1.le
                  (by positivity)
            _ = |h| := by ring
        calc (1 - v) ^ d * |iteratedDeriv (d + 1) F (w - s * h * v) - iteratedDeriv (d + 1) F w|
            ≤ 1 * (M * (|s| * |h| * v)) := by gcongr
          _ ≤ M * |h| := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hv1 hM_nonneg
      have hvol01 : volume (Ioc (0 : ℝ) 1) ≠ (⊤ : ℝ≥0∞) := by simp
      have hbd := setIntegral_mono_on
        ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self)
        (integrableOn_const hvol01) measurableSet_Ioc hpoint
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one] at hbd
      linarith
    dsimp [R]
    rw [abs_mul, abs_mul, abs_mul, abs_inv, Nat.abs_cast, abs_pow, abs_neg, abs_mul, mul_pow]
    have hs_pow : |s| ^ (d + 1) ≤ 1 := pow_le_one₀ (abs_nonneg s) hs_abs
    calc |g s| * ((d ! : ℝ)⁻¹ * (|s| ^ (d + 1) * |h| ^ (d + 1)) *
          |∫ v in (0 : ℝ)..1, (1 - v) ^ d *
            (iteratedDeriv (d + 1) F (w - s * h * v) - iteratedDeriv (d + 1) F w)|)
        ≤ |g s| * ((d ! : ℝ)⁻¹ * (1 * |h| ^ (d + 1)) * (M * |h|)) := by gcongr
      _ = (|g s| * (M / (d ! : ℝ))) * |h| ^ (d + 2) := by rw [pow_succ |h| (d + 1)]; ring
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hR_abs_int : IntegrableOn (fun s ↦ (|g s| * (M / (d ! : ℝ))) * |h| ^ (d + 2))
      (Icc (-1 : ℝ) 1) := ((hg_cont.abs.mul_const _).mul_const _).integrableOn_Icc
  refine (setIntegral_mono_on hR_int.norm hR_abs_int measurableSet_Icc
    fun s hs ↦ show ‖g s * R s‖ ≤ (|g s| * (M / (d ! : ℝ))) * |h| ^ (d + 2) by
      rw [Real.norm_eq_abs]; exact hR_bd s hs).trans_eq ?_
  rw [integral_mul_const, integral_mul_const]; ring

private lemma abs_integral_lipschitz_mul_deriv_le {ψ G G' : ℝ → ℝ}
    (hψ : LipschitzWith 1 ψ) (hG_deriv : ∀ w : ℝ, HasDerivAt G (G' w) w)
    (hG'_cont : Continuous G') (hG_neg2 : G (-2) = 0) (hG_2 : G 2 = 0) :
    |∫ w in (-2 : ℝ)..2, ψ w * G' w| ≤ ∫ w in (-2 : ℝ)..2, |G w| := by
  have hψ_ac : AbsolutelyContinuousOnInterval ψ (-2) 2 :=
    hψ.lipschitzOnWith.absolutelyContinuousOnInterval
  have hG_deriv_eq : deriv G = G' := funext fun w ↦ (hG_deriv w).deriv
  have hG_cd : ContDiff ℝ 1 G :=
    contDiff_one_iff_deriv.mpr ⟨fun w ↦ (hG_deriv w).differentiableAt, hG_deriv_eq ▸ hG'_cont⟩
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hψ_ac
    hG_cd.contDiffOn.absolutelyContinuousOnInterval
  rw [hG_deriv_eq, hG_2, hG_neg2, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  rw [hibp, abs_neg, intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (hψ_ac.intervalIntegrable_deriv.mul_continuousOn hG_cd.continuous.continuousOn)).norm
    (hG_cd.continuous.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    measurableSet_Ioc fun w _ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  have hd_le : |deriv ψ w| ≤ 1 := by
    simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (𝕜 := ℝ) hψ (x₀ := w)
  calc |deriv ψ w| * |G w| ≤ 1 * |G w| := by gcongr
    _ = |G w| := one_mul _

private lemma abs_integral_unit_disk_nondegenerate_le {d : ℕ} (hd : 2 ≤ d)
    {g : ℝ → ℝ} (hg : IsMomentWeight d g) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM_lip : ∀ x y : ℝ,
      |iteratedDeriv (d + 1) (diskMarginalCdf d) x -
        iteratedDeriv (d + 1) (diskMarginalCdf d) y| ≤ M * |x - y|)
    (θ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {ρ : ℝ}
    (hβ_pos : 0 < Real.sqrt (1 -
      ⟪(u : EuclideanSpace ℝ (Fin d)), (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2))
    (hρ_le : |ρ| ≤ Real.sqrt (1 -
      ⟪(u : EuclideanSpace ℝ (Fin d)), (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2))
    {ψ : ℝ → ℝ} (hψ : LipschitzWith 1 ψ) :
    |∫ y, (∫ s in Icc (-1 : ℝ) 1, g s * (ψ (⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ +
        s * ρ * ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) -
        ψ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ)) ∂diskMeasure d hd u 0 1 one_pos| ≤
      (4 * (M / (d ! : ℝ)) * ∫ s in Icc (-1 : ℝ) 1, |g s|) *
        (|ρ| ^ (d + 2) / (Real.sqrt (1 -
          ⟪(u : EuclideanSpace ℝ (Fin d)), (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2)) ^ (d + 1)) := by
  let α : ℝ := ⟪(u : EuclideanSpace ℝ (Fin d)), (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ
  let β : ℝ := Real.sqrt (1 - α ^ 2)
  change 0 < β at hβ_pos; change |ρ| ≤ β at hρ_le
  have h1_α : 0 < 1 - α ^ 2 := Real.sqrt_pos.mp hβ_pos
  have hβ_sq : β ^ 2 = 1 - α ^ 2 := Real.sq_sqrt h1_α.le
  have hu_norm : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := norm_eq_of_mem_sphere u
  have hθ_norm : ‖(θ : EuclideanSpace ℝ (Fin d))‖ = 1 := norm_eq_of_mem_sphere θ
  have hα_symm : ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ = α :=
    real_inner_comm _ _
  let ω_vec : EuclideanSpace ℝ (Fin d) :=
    β⁻¹ • ((θ : EuclideanSpace ℝ (Fin d)) - α • (u : EuclideanSpace ℝ (Fin d)))
  have hω_norm : ‖ω_vec‖ = 1 := by
    have hdiff_sq : ‖(θ : EuclideanSpace ℝ (Fin d)) - α • (u : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
        β ^ 2 := by
      rw [norm_sub_sq_real, hθ_norm, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, sq_abs,
        real_inner_smul_right, hα_symm, hβ_sq]; ring
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ_pos),
      (sq_eq_sq₀ (norm_nonneg _) hβ_pos.le).mp hdiff_sq, inv_mul_cancel₀ hβ_pos.ne']
  let w_dir : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨ω_vec, mem_sphere_zero_iff_norm.mpr hω_norm⟩
  have huω : ⟪(u : EuclideanSpace ℝ (Fin d)), (w_dir : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 := by
    change ⟪(u : EuclideanSpace ℝ (Fin d)), ω_vec⟫_ℝ = 0; dsimp [ω_vec]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu_norm]; dsimp [α]; ring
  have hθ_on_disk : ∀ᵐ y ∂diskMeasure d hd u 0 1 one_pos,
      ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ = β * ⟪(w_dir : EuclideanSpace ℝ (Fin d)), y⟫_ℝ := by
    filter_upwards [ae_iff.mpr (diskMeasure_compl_diskSet_eq_zero d hd u 0 1 one_pos)] with y hy
    have huy : ⟪(u : EuclideanSpace ℝ (Fin d)), y⟫_ℝ = 0 := by
      simpa using (mem_diskSet_iff.mp hy).1
    change ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ = β * ⟪ω_vec, y⟫_ℝ; dsimp [ω_vec]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, huy, mul_zero, sub_zero,
      ← mul_assoc, mul_inv_cancel₀ hβ_pos.ne', one_mul]
  let h : ℝ := ρ * α / β
  have hα_le1 : |α| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  have hh_abs : |h| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos hβ_pos]
    exact (div_le_one hβ_pos).mpr
      ((mul_le_mul hρ_le hα_le1 (abs_nonneg _) hβ_pos.le).trans_eq (mul_one β))
  let ψ₁ : ℝ → ℝ := fun w ↦ β⁻¹ * ψ (β * w)
  have hψ₁_lip : LipschitzWith 1 ψ₁ := LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
    dsimp [ψ₁]
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hβ_pos), one_mul]
    have hlip := hψ.dist_le_mul (β * w₁) (β * w₂)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos hβ_pos] at hlip
    exact (mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hβ_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hβ_pos.ne' _)
  have hψ_scale : ∀ t s : ℝ,
      ψ (β * t + s * ρ * α) - ψ (β * t) = β * (ψ₁ (t + s * h) - ψ₁ t) := fun t s ↦ by
    dsimp [ψ₁, h]
    rw [show β * (t + s * (ρ * α / β)) = β * t + s * ρ * α by field_simp [hβ_pos.ne']]
    field_simp [hβ_pos.ne']
  have hint_lhs_eq : ∫ y, (∫ s in Icc (-1 : ℝ) 1,
        g s * (ψ (⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ +
          s * ρ * ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) -
          ψ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ)) ∂diskMeasure d hd u 0 1 one_pos =
      β * ∫ t, diskMarginalDensity d t *
        (∫ s in Icc (-1 : ℝ) 1, g s * (ψ₁ (t + s * h) - ψ₁ t)) := by
    have hcongr1 : ∫ y, (∫ s in Icc (-1 : ℝ) 1,
          g s * (ψ (⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ +
            s * ρ * ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) -
            ψ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ)) ∂diskMeasure d hd u 0 1 one_pos =
        β * ∫ y, (∫ s in Icc (-1 : ℝ) 1, g s * (ψ₁ (⟪(w_dir : EuclideanSpace ℝ (Fin d)), y⟫_ℝ +
            s * h) - ψ₁ ⟪(w_dir : EuclideanSpace ℝ (Fin d)), y⟫_ℝ))
          ∂diskMeasure d hd u 0 1 one_pos := by
      rw [← integral_const_mul]; refine integral_congr_ae (hθ_on_disk.mono fun y hy ↦ ?_)
      change ∫ s in Icc (-1 : ℝ) 1, g s * (ψ (⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ +
          s * ρ * ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) -
          ψ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ) =
        β * ∫ s in Icc (-1 : ℝ) 1, g s * (ψ₁ (⟪(w_dir : EuclideanSpace ℝ (Fin d)), y⟫_ℝ + s * h) -
          ψ₁ ⟪(w_dir : EuclideanSpace ℝ (Fin d)), y⟫_ℝ)
      rw [hy, hα_symm]
      have hpull : ∀ s : ℝ, g s * (ψ (β * ⟪(w_dir : EuclideanSpace ℝ (Fin d)), y⟫_ℝ + s * ρ * α) -
            ψ (β * ⟪(w_dir : EuclideanSpace ℝ (Fin d)), y⟫_ℝ)) =
          β * (g s * (ψ₁ (⟪(w_dir : EuclideanSpace ℝ (Fin d)), y⟫_ℝ + s * h) -
            ψ₁ ⟪(w_dir : EuclideanSpace ℝ (Fin d)), y⟫_ℝ)) := fun s ↦ by rw [hψ_scale]; ring
      simp_rw [hpull]; rw [integral_const_mul]
    rw [hcongr1]; congr 1
    let K_fn : ℝ → ℝ := fun t ↦ ∫ s in Icc (-1 : ℝ) 1, g s * (ψ₁ (t + s * h) - ψ₁ t)
    have hK_cont : Continuous K_fn := by
      have heq_Icc : K_fn = fun t ↦ ∫ s in (-1 : ℝ)..1, g s * (ψ₁ (t + s * h) - ψ₁ t) := by
        ext t; rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
      rw [heq_Icc]
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((hg.continuous.comp continuous_snd).mul
          ((hψ₁_lip.continuous.comp (continuous_fst.add (continuous_snd.mul continuous_const))).sub
            (hψ₁_lip.continuous.comp continuous_fst))) (-1) 1
    have hmeas_inner : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
        ⟪(w_dir : EuclideanSpace ℝ (Fin d)), y⟫_ℝ) := by fun_prop
    change ∫ y, K_fn ⟪(w_dir : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ∂diskMeasure d hd u 0 1 one_pos =
      ∫ t, diskMarginalDensity d t * K_fn t
    rw [← integral_map hmeas_inner.aemeasurable hK_cont.aestronglyMeasurable,
      diskMeasure_map_inner_eq_withDensity d hd u w_dir huω,
      integral_withDensity_eq_integral_toReal_smul₀
        ((contDiff_diskMarginalDensity hd).continuous.aemeasurable.ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    change (ENNReal.ofReal (diskMarginalDensity d t)).toReal • K_fn t = _
    rw [smul_eq_mul, ENNReal.toReal_ofReal (diskMarginalDensity_nonneg d t)]
  let f₁ := diskMarginalDensity d; let F₁ := diskMarginalCdf d
  have hf₁_cont : Continuous f₁ := (contDiff_diskMarginalDensity hd).continuous
  let G : ℝ → ℝ := fun w ↦ ∫ s in Icc (-1 : ℝ) 1, g s * (F₁ (w - s * h) - F₁ w)
  let G' : ℝ → ℝ := fun w ↦ ∫ s in Icc (-1 : ℝ) 1, g s * (f₁ (w - s * h) - f₁ w)
  have hG'_cont : Continuous G' := by
    have heq_Icc : G' = fun w ↦ ∫ s in (-1 : ℝ)..1, g s * (f₁ (w - s * h) - f₁ w) := by
      ext w; rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    rw [heq_Icc]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hg.continuous.comp continuous_snd).mul
        ((hf₁_cont.comp (continuous_fst.sub (continuous_snd.mul continuous_const))).sub
          (hf₁_cont.comp continuous_fst))) (-1) 1
  have hG_deriv : ∀ w₀ : ℝ, HasDerivAt G (G' w₀) w₀ := fun w₀ ↦ by
    obtain ⟨B_f, hBf⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hf₁_cont.continuousOn
    have hf₁_bound : ∀ t : ℝ, ‖f₁ t‖ ≤ max B_f 0 := fun t ↦ by
      by_cases ht : |t| ≤ 1
      · exact (hBf t (abs_le.mp ht)).trans (le_max_left _ _)
      · push Not at ht; change ‖diskMarginalDensity d t‖ ≤ max B_f 0
        rw [diskMarginalDensity_eq_zero_of_one_le_abs hd ht.le, norm_zero]; exact le_max_right _ _
    have hF₁_meas : ∀ w : ℝ, AEStronglyMeasurable (fun s ↦ g s * (F₁ (w - s * h) - F₁ w))
        (volume.restrict (Icc (-1 : ℝ) 1)) := fun _ ↦
      (hg.continuous.mul (((contDiff_diskMarginalCdf hd).continuous.comp (by fun_prop)).sub
        continuous_const)).aestronglyMeasurable
    have hF₁'_meas : AEStronglyMeasurable (fun s ↦ g s * (f₁ (w₀ - s * h) - f₁ w₀))
        (volume.restrict (Icc (-1 : ℝ) 1)) :=
      (hg.continuous.mul ((hf₁_cont.comp (by fun_prop)).sub continuous_const)).aestronglyMeasurable
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Icc (-1 : ℝ) 1))
      (F := fun w s ↦ g s * (F₁ (w - s * h) - F₁ w))
      (F' := fun w s ↦ g s * (f₁ (w - s * h) - f₁ w))
      (x₀ := w₀) (s := Set.univ) (bound := fun s ↦ |g s| * (2 * max B_f 0)) Filter.univ_mem
      (Filter.Eventually.of_forall hF₁_meas)
      ((hg.continuous.mul (((contDiff_diskMarginalCdf hd).continuous.comp (by fun_prop)).sub
        continuous_const)).integrableOn_Icc)
      hF₁'_meas
      (Filter.Eventually.of_forall fun s w _ ↦ by
        rw [norm_mul, Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc ‖f₁ (w - s * h) - f₁ w‖ ≤ ‖f₁ (w - s * h)‖ + ‖f₁ w‖ := norm_sub_le _ _
          _ ≤ max B_f 0 + max B_f 0 := add_le_add (hf₁_bound _) (hf₁_bound _)
          _ = 2 * max B_f 0 := by ring)
      ((hg.continuous.abs.mul_const _).integrableOn_Icc)
      (Filter.Eventually.of_forall fun s w _ ↦ by
        have hd1_raw := (hasDerivAt_diskMarginalCdf d hd (w - s * h)).comp w
          ((hasDerivAt_id w).sub_const (s * h))
        have hd1 : HasDerivAt (fun y : ℝ ↦ F₁ (y - s * h)) (f₁ (w - s * h)) w := by
          simpa only [Function.comp_def, id_eq, mul_one] using hd1_raw
        exact (hd1.sub (hasDerivAt_diskMarginalCdf d hd w)).const_mul (g s))).2
  have hG_neg2 : G (-2) = 0 := setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
    have hs_abs : |s * h| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul (abs_le.mpr hs) hh_abs (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    change g s * (diskMarginalCdf d (-2 - s * h) - diskMarginalCdf d (-2)) = 0
    rw [diskMarginalCdf_eq_zero_of_le_neg_one hd (by linarith [(abs_le.mp hs_abs).1]),
      diskMarginalCdf_eq_zero_of_le_neg_one hd (by norm_num), sub_self, mul_zero]
  have hG_2 : G 2 = 0 := setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
    have hs_abs : |s * h| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul (abs_le.mpr hs) hh_abs (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    change g s * (diskMarginalCdf d (2 - s * h) - diskMarginalCdf d 2) = 0
    rw [diskMarginalCdf_eq_of_one_le hd (by linarith [(abs_le.mp hs_abs).2]),
      diskMarginalCdf_eq_of_one_le hd (by norm_num : (1 : ℝ) ≤ 2), sub_self, mul_zero]
  have h_fubini : ∫ t, f₁ t * (∫ s in Icc (-1 : ℝ) 1, g s * (ψ₁ (t + s * h) - ψ₁ t)) =
      ∫ w in (-2 : ℝ)..2, ψ₁ w * G' w := by
    have hf₁_int : Integrable f₁ volume :=
      (hf₁_cont.integrableOn_Icc (a := -1) (b := 1)).integrable_of_ae_notMem_eq_zero
        (Filter.Eventually.of_forall fun t ht ↦ diskMarginalDensity_eq_zero_of_one_le_abs hd
          (by by_contra hlt; push Not at hlt; exact ht (abs_le.mp hlt.le)))
    have hprod_int : Integrable
        (fun p : ℝ × ℝ ↦ f₁ p.1 * (g p.2 * (ψ₁ (p.1 + p.2 * h) - ψ₁ p.1)))
        (volume.prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
      refine (hf₁_int.norm.mul_prod (hg.continuous.abs.mul_const 1).integrableOn_Icc).mono'
        (((hf₁_cont.comp continuous_fst).mul ((hg.continuous.comp continuous_snd).mul
          ((hψ₁_lip.continuous.comp (continuous_fst.add (continuous_snd.mul continuous_const))).sub
            (hψ₁_lip.continuous.comp continuous_fst)))).aestronglyMeasurable) ?_
      have hmeas_set : Measurable (fun p : ℝ × ℝ ↦
          ‖f₁ p.1 * (g p.2 * (ψ₁ (p.1 + p.2 * h) - ψ₁ p.1))‖) :=
        ((hf₁_cont.comp continuous_fst).mul ((hg.continuous.comp continuous_snd).mul
          ((hψ₁_lip.continuous.comp (continuous_fst.add (continuous_snd.mul continuous_const))).sub
            (hψ₁_lip.continuous.comp continuous_fst)))).norm.measurable
      have hmeas_rhs : Measurable (fun p : ℝ × ℝ ↦ ‖f₁ p.1‖ * (|g p.2| * 1)) :=
        ((hf₁_cont.comp continuous_fst).norm.mul
          ((hg.continuous.comp continuous_snd).abs.mul continuous_const)).measurable
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hmeas_set hmeas_rhs)]
      refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      have hlip_diff : |ψ₁ (t + s * h) - ψ₁ t| ≤ |s| * |h| := by
        simpa [Real.dist_eq, abs_mul] using hψ₁_lip.dist_le_mul (t + s * h) t
      have hs1 : |s| * |h| ≤ 1 :=
        (mul_le_mul (abs_le.mpr hs) hh_abs (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      gcongr; exact hlip_diff.trans hs1
    have hlhs : ∫ t, f₁ t * (∫ s in Icc (-1 : ℝ) 1, g s * (ψ₁ (t + s * h) - ψ₁ t)) =
        ∫ s in Icc (-1 : ℝ) 1, g s * ∫ t, f₁ t * (ψ₁ (t + s * h) - ψ₁ t) := by
      have h1 : (fun t ↦ f₁ t * ∫ s in Icc (-1 : ℝ) 1, g s * (ψ₁ (t + s * h) - ψ₁ t)) =
          fun t ↦ ∫ s in Icc (-1 : ℝ) 1, f₁ t * (g s * (ψ₁ (t + s * h) - ψ₁ t)) := by
        ext t; rw [← integral_const_mul]
      rw [h1, ← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
      refine setIntegral_congr_ae measurableSet_Icc (Filter.Eventually.of_forall fun s _ ↦ ?_)
      have hpull : (fun t ↦ f₁ t * (g s * (ψ₁ (t + s * h) - ψ₁ t))) =
          fun t ↦ g s * (f₁ t * (ψ₁ (t + s * h) - ψ₁ t)) := by ext t; ring
      simp_rw [hpull]; rw [integral_const_mul]
    have hshift : ∀ s ∈ Icc (-1 : ℝ) 1,
        ∫ t, f₁ t * (ψ₁ (t + s * h) - ψ₁ t) =
          ∫ w in Icc (-2 : ℝ) 2, ψ₁ w * (f₁ (w - s * h) - f₁ w) := fun s hs ↦ by
      have hs_sh : |s * h| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul (abs_le.mpr hs) hh_abs (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
      have hi1 : Integrable (fun t ↦ f₁ t * ψ₁ (t + s * h)) volume :=
        ((hf₁_cont.mul (hψ₁_lip.continuous.comp (by fun_prop))).integrableOn_Icc
          (a := -1) (b := 1)).integrable_of_ae_notMem_eq_zero
          (Filter.Eventually.of_forall fun t ht ↦ by
            have h1 : 1 ≤ |t| := by by_contra hlt; push Not at hlt; exact ht (abs_le.mp hlt.le)
            simp [f₁, diskMarginalDensity_eq_zero_of_one_le_abs hd h1])
      have hi2 : Integrable (fun t ↦ f₁ t * ψ₁ t) volume :=
        ((hf₁_cont.mul hψ₁_lip.continuous).integrableOn_Icc
          (a := -1) (b := 1)).integrable_of_ae_notMem_eq_zero
          (Filter.Eventually.of_forall fun t ht ↦ by
            have h1 : 1 ≤ |t| := by by_contra hlt; push Not at hlt; exact ht (abs_le.mp hlt.le)
            simp [f₁, diskMarginalDensity_eq_zero_of_one_le_abs hd h1])
      have htrans' : ∫ w, f₁ (w - s * h) * ψ₁ w = ∫ t, f₁ t * ψ₁ (t + s * h) := by
        simpa only [sub_add_cancel] using
          integral_sub_right_eq_self (μ := volume) (fun w ↦ f₁ w * ψ₁ (w + s * h)) (s * h)
      have hi1' : Integrable (fun w ↦ f₁ (w - s * h) * ψ₁ w) volume :=
        (((hf₁_cont.comp (by fun_prop)).mul hψ₁_lip.continuous).integrableOn_Icc
          (a := -2) (b := 2)).integrable_of_ae_notMem_eq_zero
          (Filter.Eventually.of_forall fun w hw ↦ by
            have hw_abs : 2 < |w| := by by_contra hle; push Not at hle; exact hw (abs_le.mp hle)
            have h1 : 1 ≤ |w - s * h| := by linarith [abs_sub_abs_le_abs_sub w (s * h)]
            simp [f₁, diskMarginalDensity_eq_zero_of_one_le_abs hd h1])
      have hsupp : ∀ w ∉ Icc (-2 : ℝ) 2, f₁ (w - s * h) * ψ₁ w - f₁ w * ψ₁ w = 0 := fun w hw ↦ by
        have hw_abs : 2 < |w| := by by_contra hle; push Not at hle; exact hw (abs_le.mp hle)
        have h1 : 1 ≤ |w - s * h| := by linarith [abs_sub_abs_le_abs_sub w (s * h)]
        simp [f₁, diskMarginalDensity_eq_zero_of_one_le_abs hd h1,
          diskMarginalDensity_eq_zero_of_one_le_abs hd (by linarith : 1 ≤ |w|)]
      rw [show (fun t ↦ f₁ t * (ψ₁ (t + s * h) - ψ₁ t)) =
            fun t ↦ f₁ t * ψ₁ (t + s * h) - f₁ t * ψ₁ t by ext t; ring,
        integral_sub hi1 hi2, ← htrans', ← integral_sub hi1' hi2,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
      exact setIntegral_congr_ae measurableSet_Icc (Filter.Eventually.of_forall fun _ _ ↦ by ring)
    have hlhs2 : ∫ s in Icc (-1 : ℝ) 1, g s * ∫ t, f₁ t * (ψ₁ (t + s * h) - ψ₁ t) =
        ∫ s in Icc (-1 : ℝ) 1, g s * ∫ w in Icc (-2 : ℝ) 2, ψ₁ w * (f₁ (w - s * h) - f₁ w) :=
      setIntegral_congr_ae measurableSet_Icc (Filter.Eventually.of_forall fun s hs ↦ by
        rw [hshift s hs])
    rw [hlhs, hlhs2]
    have hrect_int : Integrable
        (fun p : ℝ × ℝ ↦ g p.1 * (ψ₁ p.2 * (f₁ (p.2 - p.1 * h) - f₁ p.2)))
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Icc (-2 : ℝ) 2))) := by
      have hcont_rect : Continuous
          (fun p : ℝ × ℝ ↦ g p.1 * (ψ₁ p.2 * (f₁ (p.2 - p.1 * h) - f₁ p.2))) :=
        (hg.continuous.comp continuous_fst).mul ((hψ₁_lip.continuous.comp continuous_snd).mul
          ((hf₁_cont.comp (continuous_snd.sub (continuous_fst.mul continuous_const))).sub
            (hf₁_cont.comp continuous_snd)))
      rw [Measure.prod_restrict]
      exact hcont_rect.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hpull_s : (∫ s in Icc (-1 : ℝ) 1, g s * ∫ w in Icc (-2 : ℝ) 2,
          ψ₁ w * (f₁ (w - s * h) - f₁ w)) =
        ∫ s in Icc (-1 : ℝ) 1, ∫ w in Icc (-2 : ℝ) 2,
          g s * (ψ₁ w * (f₁ (w - s * h) - f₁ w)) :=
      setIntegral_congr_ae measurableSet_Icc (Filter.Eventually.of_forall fun s _ ↦
        (integral_const_mul _ _).symm)
    rw [hpull_s, ← integral_prod _ hrect_int, integral_prod_symm _ hrect_int,
      intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2), ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_ae measurableSet_Icc (Filter.Eventually.of_forall fun w _ ↦ ?_)
    dsimp [G']
    have hpull_w : (fun s ↦ g s * (ψ₁ w * (f₁ (w - s * h) - f₁ w))) =
        fun s ↦ ψ₁ w * (g s * (f₁ (w - s * h) - f₁ w)) := by ext s; ring
    simp_rw [hpull_w]; rw [integral_const_mul]
  rw [hint_lhs_eq, h_fubini, abs_mul, abs_of_pos hβ_pos]
  have hibp_le := abs_integral_lipschitz_mul_deriv_le hψ₁_lip hG_deriv hG'_cont hG_neg2 hG_2
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun w ↦ (hG_deriv w).continuousAt
  have hG_int_le : ∫ w in (-2 : ℝ)..2, |G w| ≤
      4 * ((M / (d ! : ℝ) * ∫ s in Icc (-1 : ℝ) 1, |g s|) * |h| ^ (d + 2)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    have hvol : volume (Ioc (-2 : ℝ) 2) ≠ (⊤ : ℝ≥0∞) := by simp
    have hbd_int := setIntegral_mono_on (hG_cont.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (integrableOn_const hvol) measurableSet_Ioc
      (fun w _ ↦ norm_diskMarginalCdf_mixture_le hd hg hM_nonneg hM_lip h w)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)] at hbd_int
    linarith
  have hh_pow : β * |h| ^ (d + 2) ≤ |ρ| ^ (d + 2) / β ^ (d + 1) := by
    dsimp [h]; rw [abs_div, abs_mul, abs_of_pos hβ_pos, div_pow, mul_pow]
    have hα_pow : |α| ^ (d + 2) ≤ 1 := pow_le_one₀ (abs_nonneg α) hα_le1
    have hβ_ne : β ^ (d + 1) ≠ 0 := pow_ne_zero _ hβ_pos.ne'
    calc β * ((|ρ| ^ (d + 2) * |α| ^ (d + 2)) / β ^ (d + 2))
        ≤ β * ((|ρ| ^ (d + 2) * 1) / β ^ (d + 2)) := by gcongr
      _ = |ρ| ^ (d + 2) / β ^ (d + 1) := by
          rw [pow_succ' β (d + 1)]; field_simp [hβ_pos.ne', hβ_ne]
  calc β * |∫ w in (-2 : ℝ)..2, ψ₁ w * G' w|
      ≤ β * ∫ w in (-2 : ℝ)..2, |G w| := mul_le_mul_of_nonneg_left hibp_le hβ_pos.le
    _ ≤ β * (4 * ((M / (d ! : ℝ) * ∫ s in Icc (-1 : ℝ) 1, |g s|) * |h| ^ (d + 2))) :=
        mul_le_mul_of_nonneg_left hG_int_le hβ_pos.le
    _ = (4 * (M / (d ! : ℝ)) * ∫ s in Icc (-1 : ℝ) 1, |g s|) * (β * |h| ^ (d + 2)) := by ring
    _ ≤ (4 * (M / (d ! : ℝ)) * ∫ s in Icc (-1 : ℝ) 1, |g s|) *
          (|ρ| ^ (d + 2) / β ^ (d + 1)) :=
        mul_le_mul_of_nonneg_left hh_pow
          (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _))

private lemma abs_integral_disk_trivial_le {d : ℕ} (hd : 2 ≤ d)
    {g : ℝ → ℝ} (hg : IsMomentWeight d g)
    (θ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ)
    {ψ : ℝ → ℝ} (hψ : LipschitzWith 1 ψ) :
    |∫ x, (∫ s in Icc (-1 : ℝ) 1, g s * (ψ (⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ +
        s * ρ * ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) -
        ψ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)) ∂diskMeasure d hd u z r hr| ≤
      (∫ s in Icc (-1 : ℝ) 1, |g s|) * |ρ| := by
  have hg_cont : Continuous g := hg.continuous; have hψ_cont : Continuous ψ := hψ.continuous
  have hθu_abs : |⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ| ≤ 1 := by
    calc |⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ|
        ≤ ‖(θ : EuclideanSpace ℝ (Fin d))‖ * ‖(u : EuclideanSpace ℝ (Fin d))‖ :=
          abs_real_inner_le_norm _ _
      _ = 1 := by rw [norm_eq_of_mem_sphere θ, norm_eq_of_mem_sphere u, mul_one]
  have h_inner_bd : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖∫ s in Icc (-1 : ℝ) 1, g s * (ψ (⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ +
        s * ρ * ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) -
        ψ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)‖ ≤
        (∫ s in Icc (-1 : ℝ) 1, |g s|) * |ρ| := fun x ↦ by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop)).norm
      (hg_cont.abs.mul_const |ρ|).integrableOn_Icc measurableSet_Icc fun s hs ↦ ?_).trans_eq
      (integral_mul_const |ρ| _)
    rw [Real.norm_eq_abs, abs_mul]
    have hlip := hψ.dist_le_mul (⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ +
        s * ρ * ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ)
      ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, add_sub_cancel_left,
      abs_mul, abs_mul] at hlip
    have hs_abs : |s| ≤ 1 := abs_le.mpr hs
    have hprod_le : |s| * |ρ| *
        |⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ| ≤ |ρ| := by
      calc |s| * |ρ| * |⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ|
          ≤ 1 * |ρ| * 1 := by gcongr
        _ = |ρ| := by ring
    exact mul_le_mul_of_nonneg_left (hlip.trans hprod_le) (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmeas_fn : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ s in Icc (-1 : ℝ) 1, g s * (ψ (⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ +
        s * ρ * ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) -
        ψ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)) (diskMeasure d hd u z r hr) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ s in Icc (-1 : ℝ) 1, g s * (ψ (⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ +
          s * ρ * ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) -
          ψ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)) =
        fun x ↦ ∫ s in (-1 : ℝ)..1, g s * (ψ (⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ +
          s * ρ * ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) -
          ψ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) := by
      ext x; rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    rw [heq]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop) (-1) 1).aestronglyMeasurable
  simpa using integral_mono
    ((Integrable.of_bound hmeas_fn _ (Filter.Eventually.of_forall h_inner_bd)).norm)
    (integrable_const _) h_inner_bd

/-- Projected Kantorovich–Rubinstein decay for a perturbed disk signed measure (real-valued form
via `ENNReal.ofReal`): for every dimension $d \ge 2$ and moment-vanishing weight $g$, there exists
$C > 0$ depending only on $(d, g)$ such that for every $\theta, u \in \mathbb{S}^{d - 1}$,
$z \in \mathbb{R}^d$, $r > 0$, and $\varepsilon > 0$, setting
$\beta = \sqrt{1 - \langle u, \theta \rangle^2}$,
$$\|\theta_\#(\lambda^{(r \varepsilon)}_{(u, z, r)} - \lambda_{(u, z, r)})\|_{\mathrm{KR}} \le
\mathrm{ofReal}\bigl(C \cdot r \cdot \min(\varepsilon, \varepsilon^{d + 2} / \beta^{d + 1})\bigr)$$
when $\beta > 0$, and $\le \mathrm{ofReal}(C \cdot r \cdot \varepsilon)$ when $\beta = 0$. -/
theorem exists_krNorm_map_euclideanSliceMap_diskPerturbedSignedMeasure_sub_le_ofReal
    (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (θ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ε : ℝ), 0 < ε →
        let β : ℝ := Real.sqrt (1 -
          ⟪(u : EuclideanSpace ℝ (Fin d)), (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2)
        krNorm (((diskPerturbedSignedMeasure d hd g hg u z r hr (r * ε) -
            (diskMeasure d hd u z r hr).toSignedMeasure).map
            (euclideanSliceMap d θ) : SignedMeasure ℝ)) ≤
          ENNReal.ofReal (C * r *
            if β = 0 then ε else min ε (ε ^ (d + 2) / β ^ (d + 1))) := by
  obtain ⟨M, hM_nonneg, hM_lip⟩ := exists_lipschitz_iteratedDeriv_diskMarginalCdf hd
  let L1 : ℝ := ∫ s in Icc (-1 : ℝ) 1, |g s|
  have hL1_pos : 0 < L1 := by
    have h1 : (1 : ℝ) = |∫ s in Icc (-1 : ℝ) 1, g s| := by rw [hg.integral_eq_one, abs_one]
    have hle : |∫ s in Icc (-1 : ℝ) 1, g s| ≤ L1 := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g
    linarith
  let C : ℝ := 1 + L1 + 4 * (M / (d ! : ℝ)) * L1
  have hC_pos : 0 < C := by
    have : 0 ≤ 4 * (M / (d ! : ℝ)) * L1 := by positivity
    linarith
  refine ⟨C, hC_pos, fun θ u z r hr ε hε ↦ ?_⟩
  intro β; rw [krNorm_def]; refine iSup₂_le fun ψ hψ ↦ ?_
  rw [integral_posPart_sub_negPart_map_euclideanSliceMap_diskPerturbedSignedMeasure_sub
    d hd g hg θ u z r hr (r * ε) hψ]
  refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
  have htriv : |∫ x, (∫ s in Icc (-1 : ℝ) 1, g s * (ψ (⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ +
        s * (r * ε) * ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) -
        ψ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)) ∂diskMeasure d hd u z r hr| ≤ C * r * ε := by
    have h1 := abs_integral_disk_trivial_le hd hg θ u z r hr (r * ε) hψ
    rw [abs_mul, abs_of_pos hr, abs_of_pos hε] at h1
    have hL1_le : L1 ≤ C := by
      have : 0 ≤ 4 * (M / (d ! : ℝ)) * L1 := by positivity
      dsimp [C]; linarith
    exact h1.trans ((mul_le_mul_of_nonneg_right hL1_le (by positivity)).trans_eq (by ring))
  split_ifs with hβ0
  · exact htriv
  · have hβ_pos : 0 < β := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hβ0)
    have hmin_iff : ∀ A B₁ B₂ : ℝ, A ≤ C * r * B₁ → A ≤ C * r * B₂ →
        A ≤ C * r * min B₁ B₂ := fun A B₁ B₂ h1 h2 ↦ by
      rcases le_total B₁ B₂ with hle | hle
      · rwa [min_eq_left hle]
      · rwa [min_eq_right hle]
    refine hmin_iff _ _ _ htriv ?_
    by_cases hε_lt : ε ≤ β
    · let ψ₀ : ℝ → ℝ := fun t ↦ r⁻¹ * ψ (⟪(θ : EuclideanSpace ℝ (Fin d)), z⟫_ℝ + r * t)
      have hg_cont : Continuous g := hg.continuous; have hψ_cont : Continuous ψ := hψ.continuous
      have hψ₀_lip : LipschitzWith 1 ψ₀ := LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
        dsimp [ψ₀]
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr), one_mul]
        have hlip := hψ.dist_le_mul (⟪(θ : EuclideanSpace ℝ (Fin d)), z⟫_ℝ + r * t₁)
          (⟪(θ : EuclideanSpace ℝ (Fin d)), z⟫_ℝ + r * t₂)
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
          add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hr] at hlip
        exact (mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hr.le)).trans_eq
          (inv_mul_cancel_left₀ hr.ne' _)
      have hscale_eq : ∫ x, (∫ s in Icc (-1 : ℝ) 1,
            g s * (ψ (⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ + s * (r * ε) *
              ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) -
              ψ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)) ∂diskMeasure d hd u z r hr =
          r * ∫ y, (∫ s in Icc (-1 : ℝ) 1, g s * (ψ₀ (⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ +
              s * ε * ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) -
              ψ₀ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ)) ∂diskMeasure d hd u 0 1 one_pos := by
        rw [diskMeasure_eq_map_zero_one d hd u z r hr]
        have hcont_integrand : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
            ∫ s in Icc (-1 : ℝ) 1, g s * (ψ (⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ + s * (r * ε) *
              ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) -
              ψ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)) := by
          have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
              ∫ s in Icc (-1 : ℝ) 1, g s * (ψ (⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ +
                s * (r * ε) * ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) -
                ψ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)) =
              fun x ↦ ∫ s in (-1 : ℝ)..1, g s * (ψ (⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ +
                s * (r * ε) * ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) -
                ψ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) := by
            ext x
            rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
          rw [heq]
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (by fun_prop) (-1) 1
        rw [integral_map (by fun_prop : Measurable _).aemeasurable
          hcont_integrand.aestronglyMeasurable, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp; rw [← integral_const_mul]
        refine setIntegral_congr_ae measurableSet_Icc (Filter.Eventually.of_forall fun s _ ↦ ?_)
        dsimp [ψ₀]
        rw [inner_add_right, real_inner_smul_right,
          show ⟪(θ : EuclideanSpace ℝ (Fin d)), z⟫_ℝ +
              r * (⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ + s * ε *
                ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) =
              ⟪(θ : EuclideanSpace ℝ (Fin d)), z⟫_ℝ + r * ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ +
                s * (r * ε) *
                  ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ by ring]
        field_simp [hr.ne']
      rw [hscale_eq, abs_mul, abs_of_pos hr]
      have hunit := abs_integral_unit_disk_nondegenerate_le hd hg hM_nonneg hM_lip θ u hβ_pos
        (by rwa [abs_of_pos hε]) hψ₀_lip
      rw [abs_of_pos hε] at hunit
      have hC_ge : 4 * (M / (d ! : ℝ)) * L1 ≤ C := by dsimp [C]; linarith
      calc r * |∫ y, (∫ s in Icc (-1 : ℝ) 1, g s * (ψ₀ (⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ +
              s * ε * ⟪(θ : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ) -
              ψ₀ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ)) ∂diskMeasure d hd u 0 1 one_pos|
          ≤ r * ((4 * (M / (d ! : ℝ)) * L1) * (ε ^ (d + 2) / β ^ (d + 1))) :=
            mul_le_mul_of_nonneg_left hunit hr.le
        _ ≤ r * (C * (ε ^ (d + 2) / β ^ (d + 1))) := by gcongr
        _ = C * r * (ε ^ (d + 2) / β ^ (d + 1)) := by ring
    · push Not at hε_lt
      have hratio : ε ≤ ε ^ (d + 2) / β ^ (d + 1) := by
        rw [le_div_iff₀ (pow_pos hβ_pos _), pow_succ' ε (d + 1)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ_pos.le hε_lt.le _) hε.le
      exact htriv.trans (mul_le_mul_of_nonneg_left hratio (by positivity))

/-- Projected Kantorovich–Rubinstein decay for a perturbed disk signed measure: for every dimension
$d \ge 2$ and moment-vanishing weight $g$, there exists $C > 0$ depending only on $(d, g)$ such
that for every $\theta, u \in \mathbb{S}^{d - 1}$, $z \in \mathbb{R}^d$, $r > 0$, and
$\varepsilon > 0$, setting $\beta = \mathrm{ofReal}\sqrt{1 - \langle u, \theta \rangle^2}$,
$$\|\theta_\#(\lambda^{(r \varepsilon)}_{(u, z, r)} - \lambda_{(u, z, r)})\|_{\mathrm{KR}} \le
\mathrm{ofReal}(C \cdot r) \cdot \min\bigl(\mathrm{ofReal}\,\varepsilon,\,
(\mathrm{ofReal}\,\varepsilon)^{d + 2} / \beta^{d + 1}\bigr).$$ -/
theorem exists_krNorm_map_euclideanSliceMap_diskPerturbedSignedMeasure_sub_le
    (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (θ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ε : ℝ), 0 < ε →
        let β : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (1 -
          ⟪(u : EuclideanSpace ℝ (Fin d)), (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2))
        krNorm (((diskPerturbedSignedMeasure d hd g hg u z r hr (r * ε) -
            (diskMeasure d hd u z r hr).toSignedMeasure).map
            (euclideanSliceMap d θ) : SignedMeasure ℝ)) ≤
          ENNReal.ofReal (C * r) *
            min (ENNReal.ofReal ε) (ENNReal.ofReal ε ^ (d + 2) / β ^ (d + 1)) := by
  obtain ⟨C, hC_pos, hbound⟩ :=
    exists_krNorm_map_euclideanSliceMap_diskPerturbedSignedMeasure_sub_le_ofReal d hd g hg
  refine ⟨C, hC_pos, fun θ u z r hr ε hε ↦ ?_⟩
  intro β
  refine (hbound θ u z r hr ε hε).trans ?_
  let β_real : ℝ := Real.sqrt (1 -
    ⟪(u : EuclideanSpace ℝ (Fin d)), (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2)
  rw [ENNReal.ofReal_mul (mul_nonneg hC_pos.le hr.le)]
  gcongr
  change ENNReal.ofReal (if β_real = 0 then ε else min ε (ε ^ (d + 2) / β_real ^ (d + 1))) ≤ _
  split_ifs with hβ0
  · have hβ_enn0 : β = 0 := by simp [β, β_real, hβ0]
    have hε_enn_ne0 : ENNReal.ofReal ε ^ (d + 2) ≠ 0 :=
      pow_ne_zero _ (ENNReal.ofReal_pos.mpr hε).ne'
    rw [hβ_enn0, zero_pow (by omega), ENNReal.div_zero hε_enn_ne0, min_top_right]
  · have hβ_pos : 0 < β_real := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hβ0)
    rw [ENNReal.ofReal_min, ENNReal.ofReal_div_of_pos (pow_pos hβ_pos _),
      ENNReal.ofReal_pow hε.le, ENNReal.ofReal_pow hβ_pos.le]

end ProjectedPerturbationBound

end Papers.arxiv_2608_13374
