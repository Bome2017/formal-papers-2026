module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "The
   Liouville property for entire local minimizers from the space $BV_{\mathrm{loc}}(\R^2,\R^N)$
   of variational integrals with linear growth", arXiv:2610.14321,
   https://arxiv.org/abs/2610.14321. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.14321/README.md.
-/

public import Papers.arxiv_2610_14321.Functional
public import Papers.arxiv_2610_14321.Integrand

import Papers.arxiv_2610_14321.Caccioppoli
import Papers.arxiv_2610_14321.DyadicTruncation
import Papers.arxiv_2610_14321.FirstVariation
import Papers.arxiv_2610_14321.Liouville
import Papers.arxiv_2610_14321.MeasureHelpers
import Papers.arxiv_2610_14321.OneSidedVariation
import Papers.arxiv_2610_14321.ScalarBVBridge

/-!
# One-Sided Liouville Theorem in the Scalar Case (`N = 1`)

This module proves **Theorem 3.1** of Bildhauer–Fuchs (`arXiv:2610.14321`): for `N = 1` and a
radially symmetric admissible integrand `f(p) = g ‖p‖`, every entire local minimizer
`u ∈ BV_loc(ℝ², ℝ¹)` bounded from one side (`m ≤ u x 0` or `u x 0 ≤ M` almost everywhere) is
almost everywhere constant.

Using the dyadic-band variation inequality from `OneSidedVariation.lean`, we deduce a weighted
Caccioppoli estimate on each dyadic band `(2^{k-1}, 2^k]` and apply
`ae_eq_zero_of_caccioppoli_ball_with_base` together with Stampacchia level-set vanishing
(`ae_acGrad_fin_one_eq_zero_of_eq`) to obtain `globalAcGrad u₁ =ᵐ[volume] 0`, then conclude
via Corollary 1.5 (`liouville_of_isEntireLocalMinimizer_of_globalAcGrad_eq_zero`).

## Main declarations

* `Papers.«arxiv-2610.14321».liouville_of_isEntireLocalMinimizer_fin_one_ae_bddBelow`:
  **Theorem 3.1** under an essential lower bound `m ≤ u x 0`.
* `Papers.«arxiv-2610.14321».liouville_of_isEntireLocalMinimizer_fin_one_ae_bddAbove`:
  **Theorem 3.1** under an essential upper bound `u x 0 ≤ M`.
* `Papers.«arxiv-2610.14321».liouville_of_isEntireLocalMinimizer_fin_one_ae_oneSided`,
  `Papers.«arxiv-2610.14321».liouville_of_isEntireLocalMinimizer_fin_one_oneSided`:
  **Theorem 3.1** under one-sided essential or pointwise boundedness.

## Source correspondence

Read against `main.tex`:
* Section `3`, Theorem `3.1` (lines 180–198):
  `liouville_of_isEntireLocalMinimizer_fin_one_ae_bddBelow`,
  `liouville_of_isEntireLocalMinimizer_fin_one_ae_bddAbove`,
  `liouville_of_isEntireLocalMinimizer_fin_one_ae_oneSided`,
  `liouville_of_isEntireLocalMinimizer_fin_one_oneSided`.
-/

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2610_14321

section OneSidedCaccioppoli

private lemma one_sided_caccioppoli_ineq
    {f : Matrix (Fin 2) (Fin 1) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {g : ℝ → ℝ} (hrad : ∀ p, f p = g ‖p‖)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu : IsEntireLocalMinimizer f u) (hu_meas : Measurable u) (hu_ge : ∀ x, 1 ≤ u x 0)
    (m : ℕ) (R : ℝ) (hR : 0 < R) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
    let η := radialCutoff R
    let α : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      ∑ k ∈ Finset.Icc 1 m,
        if dyadicLevel (k - 1) < u x 0 ∧ u x 0 ≤ dyadicLevel k then dyadicWeight k else 0
    let Q : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ :=
      fun x ↦ Real.sqrt (α x) • globalAcGrad u x
    let wtilde : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ EuclideanSpace.single 0
        (if 0 < α x then -(weightVal m (u x 0) / Real.sqrt (α x)) else 0)
    IntegrableOn (fun x ↦ hessianAvgForm f 0 (globalAcGrad u x) (Q x)) Ω volume ∧
    (∫ x in Ω, (η x) ^ 2 * hessianAvgForm f 0 (globalAcGrad u x) (Q x)) + (0 : ℝ) ≤
      -2 * ∫ x in Ω, η x * hessianAvgBilin f 0 (globalAcGrad u x) (Q x)
        (outerProd (scalarGrad η x) (wtilde x)) := by
  intro Ω η α Q wtilde
  have hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := Metric.isBounded_ball
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (η x) ^ 2
  let G : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun x ↦
    outerProd (scalarGrad φ x) (EuclideanSpace.single 0 (bandMassSum m)) +
      ∑ k ∈ Finset.Icc 1 m, (-dyadicWeight k) •
        (φ x • acGrad Ω (bandFn u k) x + outerProd (scalarGrad φ x) (bandFn u k x))
  have hη_cd : ContDiff ℝ 2 η := (contDiff_radialCutoff R).of_le (by simp)
  obtain ⟨hG_int, hderiv_nonneg⟩ := one_sided_firstVariation_nonneg hrad hu hu_meas hu_ge m R hR
  have hα_meas : Measurable α := by
    refine Finset.measurable_fun_sum (Finset.Icc 1 m) fun k _ ↦ ?_
    have hm0 : Measurable (fun x ↦ u x 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp hu_meas
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_const hm0).inter (measurableSet_le hm0 measurable_const)
  have hα_bounds : ∀ x, 0 ≤ α x ∧ α x ≤ 1 / 2 := fun x ↦ by
    have hnonneg_α : 0 ≤ α x := Finset.sum_nonneg fun k _ ↦ by
      split_ifs
      · exact (dyadicWeight_pos k).le
      · exact le_rfl
    refine ⟨hnonneg_α, ?_⟩
    by_cases h1 : 1 < u x 0 ∧ u x 0 ≤ dyadicLevel m
    · obtain ⟨k₀, hk₀, hband₀⟩ := exists_band_of_gt_one_le h1.1 h1.2
      have hk₀_1 : 1 ≤ k₀ := (Finset.mem_Icc.1 hk₀).1
      have hα_eq : α x = dyadicWeight k₀ := by
        dsimp only [α]
        rw [Finset.sum_eq_single k₀]
        · simp [hband₀]
        · intro k _ hne
          split_ifs with hb
          · exact False.elim (hne (band_disjoint_unique hb hband₀))
          · rfl
        · intro hmem; exact False.elim (hmem hk₀)
      rw [hα_eq]
      exact dyadicWeight_le_half hk₀_1
    · have hα_0 : α x = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkm : k ≤ m := (Finset.mem_Icc.1 hk).2
        split_ifs with hb
        · exfalso
          apply h1
          have h0_le : 1 ≤ dyadicLevel (k - 1) := one_le_dyadicLevel (k - 1)
          exact ⟨lt_of_le_of_lt h0_le hb.1, hb.2.trans (dyadicLevel_mono hkm)⟩
        · rfl
      rw [hα_0]; norm_num
  have hQ_int : IntegrableOn (fun x ↦ hessianAvgForm f 0 (globalAcGrad u x) (Q x)) Ω volume := by
    obtain ⟨A_fd, _, hfd⟩ := hf.norm_fderiv_le
    have hglobal_ae := globalAcGrad_ae_eq_acGrad hΩ hu.memBVLoc
    have hint_u :
        IntegrableOn (fun x ↦ α x * fderiv ℝ f (acGrad Ω u x) (acGrad Ω u x)) Ω volume := by
      have h1 : IntegrableOn (fun x ↦ fderiv ℝ f (acGrad Ω u x) (acGrad Ω u x)) Ω volume := by
        refine ((integrableOn_acGrad Ω u).norm.const_mul A_fd).mono' ?_
          (ae_of_all _ fun x ↦ ?_)
        · have hcont_fd : Continuous
              (fun pq : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 2) (Fin 1) ℝ ↦
                fderiv ℝ f pq.1 pq.2) := by
            rw [continuous_iff_continuousAt]; rintro ⟨p₀, q₀⟩
            exact ((hf.contDiff.continuous_fderiv two_ne_zero).continuousAt.comp
              continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt
          exact hcont_fd.comp_aestronglyMeasurable
            ((measurable_acGrad Ω u).aestronglyMeasurable.prodMk
              (measurable_acGrad Ω u).aestronglyMeasurable)
        · calc |fderiv ℝ f (acGrad Ω u x) (acGrad Ω u x)|
              = ‖fderiv ℝ f (acGrad Ω u x) (acGrad Ω u x)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ f (acGrad Ω u x)‖ * ‖acGrad Ω u x‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ A_fd * ‖acGrad Ω u x‖ := mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
      exact h1.bdd_mul (c := 1 / 2) hα_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hα_bounds x).1]; exact (hα_bounds x).2)
    refine hint_u.congr_fun_ae ?_
    filter_upwards [hglobal_ae] with x hx
    dsimp only [Q]
    rw [hx, hessianAvgForm_smul, Real.sq_sqrt (hα_bounds x).1, ← fderiv_self_eq_hessianAvgForm]
  refine ⟨hQ_int, ?_⟩
  have hband_ae : ∀ k ∈ Finset.Icc 1 m, ∀ᵐ x ∂volume.restrict Ω,
      acGrad Ω (bandFn u k) x =
        if dyadicLevel (k - 1) < u x 0 ∧ u x 0 ≤ dyadicLevel k then acGrad Ω u x else 0 := by
    intro k _
    have heq : bandFn u k = fun y ↦ EuclideanSpace.single 0
        (max (min (u y 0) (dyadicLevel k)) (dyadicLevel (k - 1)) - dyadicLevel (k - 1)) := by
      ext y; simp [bandFn_def, bandVal_def]
    rw [heq]
    exact acGrad_fin_one_max_min_const_ae Ω hΩ (hu.memBVLoc Ω hΩ)
      (dyadicLevel (k - 1)) (dyadicLevel k)
  have hhall : ∀ᵐ x ∂volume.restrict Ω, ∀ k ∈ Finset.Icc 1 m,
      acGrad Ω (bandFn u k) x =
        if dyadicLevel (k - 1) < u x 0 ∧ u x 0 ≤ dyadicLevel k then acGrad Ω u x else 0 :=
    (ae_ball_iff (Finset.finite_toSet _).countable).2 hband_ae
  have hstamp := ae_acGrad_fin_one_eq_zero_of_eq Ω (hu.memBVLoc Ω hΩ) 1
  have hglobal_ae := globalAcGrad_ae_eq_acGrad hΩ hu.memBVLoc
  have hpt_ae :
      (fun x ↦ -fderiv ℝ f (acGrad Ω u x) (G x)) =ᵐ[volume.restrict Ω]
        fun x ↦ (η x) ^ 2 * hessianAvgForm f 0 (globalAcGrad u x) (Q x) +
          2 * (η x * hessianAvgBilin f 0 (globalAcGrad u x) (Q x)
            (outerProd (scalarGrad η x) (wtilde x))) := by
    filter_upwards [hhall, hstamp, hglobal_ae] with x hx_band hx_st hx_glob
    have hG_simp :
        G x = -(φ x • (α x • acGrad Ω u x)) +
          outerProd (scalarGrad φ x) (EuclideanSpace.single 0 (weightVal m (u x 0))) := by
      dsimp only [G]
      have h1 : ∑ k ∈ Finset.Icc 1 m, (-dyadicWeight k) • (φ x • acGrad Ω (bandFn u k) x +
          outerProd (scalarGrad φ x) (bandFn u k x)) =
          -(φ x • (α x • acGrad Ω u x)) +
            ∑ k ∈ Finset.Icc 1 m, outerProd (scalarGrad φ x)
              ((-dyadicWeight k) • bandFn u k x) := by
        rw [Finset.sum_congr rfl fun k hk ↦ by
          rw [smul_add, hx_band k hk, ← outerProd_smul_right]]
        rw [Finset.sum_add_distrib]
        congr 1
        rw [← neg_smul]
        have hsum_ac :
            ∑ k ∈ Finset.Icc 1 m, (-dyadicWeight k) • (φ x •
              (if dyadicLevel (k - 1) < u x 0 ∧ u x 0 ≤ dyadicLevel k then
                acGrad Ω u x else 0)) =
              (-φ x * α x) • acGrad Ω u x := by
          dsimp only [α]
          rw [Finset.mul_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs with hb
          · rw [smul_smul]; congr 1; ring
          · simp
        rw [hsum_ac, smul_smul]
      have h2 : outerProd (scalarGrad φ x) (EuclideanSpace.single 0 (bandMassSum m)) +
          ∑ k ∈ Finset.Icc 1 m, outerProd (scalarGrad φ x) ((-dyadicWeight k) • bandFn u k x) =
          outerProd (scalarGrad φ x) (EuclideanSpace.single 0 (weightVal m (u x 0))) := by
        have hout_sum : ∀ s : Finset ℕ,
            (∑ k ∈ s, outerProd (scalarGrad φ x) ((-dyadicWeight k) • bandFn u k x)) =
              outerProd (scalarGrad φ x) (∑ k ∈ s, (-dyadicWeight k) • bandFn u k x) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, outerProd_add_right]
        rw [hout_sum, ← outerProd_add_right]
        congr 1
        ext i
        obtain rfl : i = 0 := Fin.eq_zero i
        simp only [PiLp.add_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte,
          weightVal_eq_bandMassSum_sub]
        have hsum_b :
            (∑ k ∈ Finset.Icc 1 m, (-dyadicWeight k) • bandFn u k x).ofLp 0 =
              -∑ k ∈ Finset.Icc 1 m, dyadicWeight k * bandVal k (u x 0) := by
          have hgen : ∀ s : Finset ℕ,
              (∑ k ∈ s, (-dyadicWeight k) • bandFn u k x).ofLp 0 =
                -∑ k ∈ s, dyadicWeight k * bandVal k (u x 0) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
                  smul_eq_mul, ih]
                simp [bandFn_def]
                ring
          exact hgen (Finset.Icc 1 m)
        rw [hsum_b]
        ring
      rw [h1]
      calc outerProd (scalarGrad φ x) (EuclideanSpace.single 0 (bandMassSum m)) +
            (-(φ x • (α x • acGrad Ω u x)) +
              ∑ k ∈ Finset.Icc 1 m, outerProd (scalarGrad φ x)
                ((-dyadicWeight k) • bandFn u k x))
          = -(φ x • (α x • acGrad Ω u x)) +
              (outerProd (scalarGrad φ x) (EuclideanSpace.single 0 (bandMassSum m)) +
                ∑ k ∈ Finset.Icc 1 m, outerProd (scalarGrad φ x)
                  ((-dyadicWeight k) • bandFn u k x)) := by abel
        _ = -(φ x • (α x • acGrad Ω u x)) +
              outerProd (scalarGrad φ x) (EuclideanSpace.single 0 (weightVal m (u x 0))) := by
            rw [h2]
    have hgrad_φ : scalarGrad φ x = (2 * η x) • scalarGrad η x := by
      simpa only [φ] using scalarGrad_sq (hη_cd.of_le (by simp)) x
    rw [hG_simp, hgrad_φ, outerProd_smul_left]
    by_cases h1 : u x 0 = 1
    · have hB0 : acGrad Ω u x = 0 := hx_st h1
      have hQ0 : Q x = 0 := by simp [Q, hx_glob, hB0]
      simp [hB0, hQ0, hf.deriv_zero, hessianAvgForm_def, hessianAvgBilin_def]
    · have hgt1 : 1 < u x 0 := lt_of_le_of_ne (hu_ge x) (Ne.symm h1)
      by_cases htm : u x 0 ≤ dyadicLevel m
      · obtain ⟨k₀, hk₀, hband₀⟩ := exists_band_of_gt_one_le hgt1 htm
        have hα_eq : α x = dyadicWeight k₀ := by
          dsimp only [α]
          rw [Finset.sum_eq_single k₀]
          · simp [hband₀]
          · intro k _ hne
            split_ifs with hb
            · exact False.elim (hne (band_disjoint_unique hb hband₀))
            · rfl
          · intro hmem; exact False.elim (hmem hk₀)
        have hα_pos : 0 < α x := hα_eq ▸ dyadicWeight_pos k₀
        have hsqrt_pos : 0 < Real.sqrt (α x) := Real.sqrt_pos.2 hα_pos
        have hw_eq : EuclideanSpace.single (0 : Fin 1) (weightVal m (u x 0)) =
            (-Real.sqrt (α x)) • wtilde x := by
          ext i
          obtain rfl : i = 0 := Fin.eq_zero i
          simp only [wtilde, hα_pos, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
            PiLp.single_apply, Fin.isValue]
          have hne0 : Real.sqrt (α x) ≠ 0 := hsqrt_pos.ne'
          field_simp
        rw [hw_eq, outerProd_smul_right, smul_smul, map_add, map_neg, map_smul, map_smul,
          map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← hx_glob]
        have hbil_B : ∀ Z, hessianAvgBilin f 0 (globalAcGrad u x) (Q x) Z =
            Real.sqrt (α x) * fderiv ℝ f (globalAcGrad u x) Z := fun Z ↦ by
          dsimp only [Q]
          rw [hessianAvgBilin_smul_left]
          congr 1
          have h0 := (fderiv_sub_eq_hessianAvgBilin (f := f) 0 (globalAcGrad u x) Z).symm
          simpa only [zero_add, hf.deriv_zero, zero_apply, sub_zero] using h0
        have hform_Q : hessianAvgForm f 0 (globalAcGrad u x) (Q x) =
            α x * fderiv ℝ f (globalAcGrad u x) (globalAcGrad u x) := by
          dsimp only [Q]
          rw [hessianAvgForm_smul, Real.sq_sqrt hα_pos.le, ← fderiv_self_eq_hessianAvgForm]
        rw [hform_Q, hbil_B]
        simp only [φ]
        ring
      · have hle_m : dyadicLevel m ≤ u x 0 := (lt_of_not_ge htm).le
        have hα0 : α x = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkm : k ≤ m := (Finset.mem_Icc.1 hk).2
          split_ifs with hb
          · exact False.elim (htm (hb.2.trans (dyadicLevel_mono hkm)))
          · rfl
        have hw0 : weightVal m (u x 0) = 0 := weightVal_eq_zero_of_le hle_m
        have hQ0 : Q x = 0 := by simp [Q, hα0]
        have hout0 : outerProd (scalarGrad η x) (EuclideanSpace.single (0 : Fin 1) 0) = 0 := by
          ext i j; simp [outerProd_apply]
        simp [hα0, hw0, hQ0, wtilde, hout0, hessianAvgForm_def, hessianAvgBilin_def]
  have hint_neg : IntegrableOn (fun x ↦ -fderiv ℝ f (acGrad Ω u x) (G x)) Ω volume := by
    obtain ⟨A_fd, _, hfd⟩ := hf.norm_fderiv_le
    have hcont_fd : Continuous
        (fun pq : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 2) (Fin 1) ℝ ↦
          fderiv ℝ f pq.1 pq.2) := by
      rw [continuous_iff_continuousAt]; rintro ⟨p₀, q₀⟩
      exact ((hf.contDiff.continuous_fderiv two_ne_zero).continuousAt.comp
        continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt
    refine (hG_int.norm.const_mul A_fd).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (hcont_fd.comp_aestronglyMeasurable
        ((measurable_acGrad Ω u).aestronglyMeasurable.prodMk hG_int.aestronglyMeasurable)).neg
    · simp only [Real.norm_eq_abs, abs_neg]
      calc |fderiv ℝ f (acGrad Ω u x) (G x)|
          = ‖fderiv ℝ f (acGrad Ω u x) (G x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ f (acGrad Ω u x)‖ * ‖G x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ A_fd * ‖G x‖ := mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
  have hint_rhs : IntegrableOn
      (fun x ↦ (η x) ^ 2 * hessianAvgForm f 0 (globalAcGrad u x) (Q x) +
        2 * (η x * hessianAvgBilin f 0 (globalAcGrad u x) (Q x)
          (outerProd (scalarGrad η x) (wtilde x)))) Ω volume :=
    hint_neg.congr_fun_ae hpt_ae
  have hint_lhs : IntegrableOn
      (fun x ↦ (η x) ^ 2 * hessianAvgForm f 0 (globalAcGrad u x) (Q x)) Ω volume := by
    obtain ⟨Cη, hCη⟩ := hη_cd.continuous.bounded_above_of_compact_support
      (hasCompactSupport_radialCutoff hR)
    exact hQ_int.bdd_mul (c := Cη ^ 2) (hη_cd.continuous.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hCη x) 2)
  have hint_cross : IntegrableOn
      (fun x ↦ η x * hessianAvgBilin f 0 (globalAcGrad u x) (Q x)
        (outerProd (scalarGrad η x) (wtilde x))) Ω volume := by
    have hsub : IntegrableOn (fun x ↦ (1 / 2 : ℝ) *
        (((η x) ^ 2 * hessianAvgForm f 0 (globalAcGrad u x) (Q x) +
          2 * (η x * hessianAvgBilin f 0 (globalAcGrad u x) (Q x)
            (outerProd (scalarGrad η x) (wtilde x)))) -
          (η x) ^ 2 * hessianAvgForm f 0 (globalAcGrad u x) (Q x))) Ω volume :=
      MeasureTheory.Integrable.const_mul (hint_rhs.sub hint_lhs) (1 / 2 : ℝ)
    refine hsub.congr_fun_ae (ae_of_all _ fun x ↦ ?_)
    ring
  have heq_int :
      (∫ x in Ω, -fderiv ℝ f (acGrad Ω u x) (G x)) =
        (∫ x in Ω, (η x) ^ 2 * hessianAvgForm f 0 (globalAcGrad u x) (Q x)) +
          2 * ∫ x in Ω, η x * hessianAvgBilin f 0 (globalAcGrad u x) (Q x)
            (outerProd (scalarGrad η x) (wtilde x)) := by
    rw [integral_congr_ae hpt_ae, integral_add hint_lhs (hint_cross.const_mul 2),
      integral_const_mul]
  have hneg_le : (∫ x in Ω, -fderiv ℝ f (acGrad Ω u x) (G x)) ≤ 0 := by
    rw [integral_neg]
    linarith
  linarith

private lemma liouville_of_isEntireLocalMinimizer_fin_one_ge_one
    {f : Matrix (Fin 2) (Fin 1) ℝ → ℝ} [IsAdmissibleIntegrand f]
    {g : ℝ → ℝ} (hrad : ∀ p, f p = g ‖p‖)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu : IsEntireLocalMinimizer f u) (hu_meas : Measurable u) (hu_ge : ∀ x, 1 ≤ u x 0) :
    ∃ c : EuclideanSpace ℝ (Fin 1), u =ᵐ[volume] fun _ ↦ c := by
  have hm0 : Measurable (fun x ↦ u x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp hu_meas
  have hband_ae : ∀ m : ℕ, ∀ᵐ x ∂volume,
      1 < u x 0 ∧ u x 0 ≤ dyadicLevel m → globalAcGrad u x = 0 := by
    intro m
    let α : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      ∑ k ∈ Finset.Icc 1 m,
        if dyadicLevel (k - 1) < u x 0 ∧ u x 0 ≤ dyadicLevel k then dyadicWeight k else 0
    let Q : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ :=
      fun x ↦ Real.sqrt (α x) • globalAcGrad u x
    let wtilde : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ EuclideanSpace.single 0
        (if 0 < α x then -(weightVal m (u x 0) / Real.sqrt (α x)) else 0)
    have hα_meas : Measurable α := Finset.measurable_fun_sum (Finset.Icc 1 m) fun k _ ↦
      Measurable.ite
        ((measurableSet_lt measurable_const hm0).inter (measurableSet_le hm0 measurable_const))
        measurable_const measurable_const
    have hQ_meas : Measurable Q :=
      (hα_meas.sqrt).smul (measurable_globalAcGrad u)
    have hwt_meas : Measurable wtilde := by
      have hsingle : Continuous (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) := by
        have hs : (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
            (WithLp.equiv 2 (Fin 1 → ℝ)).symm ∘ fun r : ℝ ↦ fun _ : Fin 1 ↦ r := by
          ext r i; fin_cases i; simp
        rw [hs]
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
          (continuous_pi fun _ ↦ continuous_id)
      have hw_meas : Measurable (fun x ↦ weightVal m (u x 0)) := by
        simp_rw [weightVal_def]
        exact Finset.measurable_fun_sum (Finset.Icc 1 m) fun k _ ↦
          Measurable.const_mul (measurable_const.sub
            (((hm0.min measurable_const).max measurable_const))) _
      refine hsingle.measurable.comp ?_
      exact Measurable.ite (measurableSet_lt measurable_const hα_meas)
        (hw_meas.div hα_meas.sqrt).neg measurable_const
    have hwt_bdd : ∀ᵐ x ∂volume, ‖wtilde x‖ ≤ Real.sqrt 2 := by
      refine ae_of_all _ fun x ↦ ?_
      dsimp only [wtilde]
      rw [PiLp.norm_single, Real.norm_eq_abs]
      split_ifs with hα_pos
      · rw [abs_neg, abs_div, abs_of_nonneg (weightVal_nonneg m (u x 0)),
          abs_of_nonneg (Real.sqrt_nonneg _)]
        have hband : ∃ k ∈ Finset.Icc 1 m,
            dyadicLevel (k - 1) < u x 0 ∧ u x 0 ≤ dyadicLevel k := by
          by_contra hnone
          push Not at hnone
          have hα0 : α x = 0 := Finset.sum_eq_zero fun k hk ↦ by
            split_ifs with hb
            · exact False.elim ((hnone k hk hb.1).not_ge hb.2)
            · rfl
          linarith
        obtain ⟨k₀, hk₀, hband₀⟩ := hband
        have hk₀_1 : 1 ≤ k₀ := (Finset.mem_Icc.1 hk₀).1
        have hα_eq : α x = dyadicWeight k₀ := by
          dsimp only [α]
          rw [Finset.sum_eq_single k₀]
          · simp [hband₀]
          · intro k _ hne
            split_ifs with hb
            · exact False.elim (hne (band_disjoint_unique hb hband₀))
            · rfl
          · intro hmem; exact False.elim (hmem hk₀)
        have hle1 := weightVal_le_of_mem_band hk₀ hband₀.1
        rw [inv_dyadicLevel_prev_eq_sqrt hk₀_1, ← hα_eq] at hle1
        exact (div_le_iff₀ (Real.sqrt_pos.2 hα_pos)).2 hle1
      · rw [abs_zero]
        exact Real.sqrt_nonneg 2
    have hBP : ∀ x, Q x ≠ 0 → globalAcGrad u x ≠ 0 := fun x hQ0 hB0 ↦
      hQ0 (by simp [Q, hB0])
    have hcacc := one_sided_caccioppoli_ineq hrad hu hu_meas hu_ge m
    obtain ⟨hQ0, _⟩ := ae_eq_zero_of_caccioppoli_ball_with_base (f := f)
      measurable_const (measurable_globalAcGrad u) hQ_meas hBP
      hwt_meas.aestronglyMeasurable hwt_bdd (fun _ ↦ 0) (fun _ _ ↦ le_rfl) hcacc
    filter_upwards [hQ0] with x hx ⟨h1, hm⟩
    obtain ⟨k₀, hk₀, hband₀⟩ := exists_band_of_gt_one_le h1 hm
    have hα_eq : α x = dyadicWeight k₀ := by
      dsimp only [α]
      rw [Finset.sum_eq_single k₀]
      · simp [hband₀]
      · intro k _ hne
        split_ifs with hb
        · exact False.elim (hne (band_disjoint_unique hb hband₀))
        · rfl
      · intro hmem; exact False.elim (hmem hk₀)
    have hsqrt_ne : Real.sqrt (α x) ≠ 0 :=
      (Real.sqrt_pos.2 (hα_eq ▸ dyadicWeight_pos k₀)).ne'
    dsimp only [Q, Pi.zero_apply] at hx
    exact (smul_eq_zero.1 hx).resolve_left hsqrt_ne
  have hlevel1_ball : ∀ n : ℕ,
      ∀ᵐ x ∂volume, x ∈ (ballOpens n : Set (EuclideanSpace ℝ (Fin 2))) →
        u x 0 = 1 → globalAcGrad u x = 0 := fun n ↦ by
    have hst := (ae_restrict_iff' (ballOpens n).isOpen.measurableSet).1
      (ae_acGrad_fin_one_eq_zero_of_eq (ballOpens n) (hu.memBVLoc _ Metric.isBounded_ball) 1)
    have hgl := (ae_restrict_iff' (ballOpens n).isOpen.measurableSet).1
      (globalAcGrad_ae_eq_acGrad Metric.isBounded_ball hu.memBVLoc)
    filter_upwards [hst, hgl] with x hx_st hx_gl hx_in hx1
    rw [hx_gl hx_in, hx_st hx_in hx1]
  have hlevel1 : ∀ᵐ x ∂volume, u x 0 = 1 → globalAcGrad u x = 0 := by
    filter_upwards [ae_all_iff.2 hlevel1_ball] with x hx hx1
    exact hx ⌊‖x‖⌋₊ (mem_ballOpens_iff.2 (Nat.lt_floor_add_one ‖x‖)) hx1
  have hglobal0 : globalAcGrad u =ᵐ[volume] 0 := by
    filter_upwards [hlevel1, ae_all_iff.2 hband_ae] with x hx1 hbm
    by_cases h_eq1 : u x 0 = 1
    · exact hx1 h_eq1
    · have hgt1 : 1 < u x 0 := lt_of_le_of_ne (hu_ge x) (Ne.symm h_eq1)
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (u x 0) one_lt_two
      exact hbm m ⟨hgt1, by rw [dyadicLevel_def]; exact hm.le⟩
  exact liouville_of_isEntireLocalMinimizer_of_globalAcGrad_eq_zero hu hglobal0

end OneSidedCaccioppoli

public section

/-- **Theorem 3.1 of Bildhauer–Fuchs (`arXiv:2610.14321`, essential lower bound)**: Let `N = 1`
and let `f : Matrix (Fin 2) (Fin 1) ℝ → ℝ` be a radially symmetric admissible integrand
(`IsAdmissibleIntegrand f`, `f p = g ‖p‖`). If `u ∈ BV_loc(ℝ², ℝ¹)` is an entire local minimizer of
`relaxedEnergy f` bounded below almost everywhere (`∃ m, ∀ᵐ x, m ≤ u x 0`), then `u` is almost
everywhere constant. -/
theorem liouville_of_isEntireLocalMinimizer_fin_one_ae_bddBelow
    {f : Matrix (Fin 2) (Fin 1) ℝ → ℝ} [IsAdmissibleIntegrand f]
    {g : ℝ → ℝ} (hrad : ∀ p, f p = g ‖p‖)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu : IsEntireLocalMinimizer f u)
    (hbdd : ∃ m : ℝ, ∀ᵐ x ∂volume, m ≤ u x 0) :
    ∃ c : EuclideanSpace ℝ (Fin 1), u =ᵐ[volume] fun _ ↦ c := by
  obtain ⟨m, hm⟩ := hbdd
  let cShift : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 - m)
  let u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun x ↦ u x + cShift
  have hu₀ : IsEntireLocalMinimizer f u₀ := hu.add_const cShift
  have hu₀_meas : AEStronglyMeasurable u₀ volume :=
    (locallyIntegrable_of_memBVLoc hu₀.memBVLoc).aestronglyMeasurable
  let u_rep : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := hu₀_meas.mk u₀
  let u₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ EuclideanSpace.single 0 (max (u_rep x 0) 1)
  have hu₁_meas : Measurable u₁ := by
    have hsingle : Continuous (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) := by
      have hs : (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
          (WithLp.equiv 2 (Fin 1 → ℝ)).symm ∘ fun r : ℝ ↦ fun _ : Fin 1 ↦ r := by
        ext r i; fin_cases i; simp
      rw [hs]
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun _ ↦ continuous_id)
    have hrep0 : Measurable (fun x ↦ max (u_rep x 0) 1) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
        hu₀_meas.stronglyMeasurable_mk.measurable).max measurable_const
    exact hsingle.measurable.comp hrep0
  have hu₁_ge : ∀ x, 1 ≤ u₁ x 0 := fun x ↦ by
    simp [u₁]
  have hu₀_ae_u₁ : u₀ =ᵐ[volume] u₁ := by
    filter_upwards [hu₀_meas.ae_eq_mk, hm] with x hx_rep hx_m
    have h1 : 1 ≤ u₀ x 0 := by
      simp only [u₀, cShift, PiLp.add_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte]
      linarith
    have hrep0 : u_rep x 0 = u₀ x 0 := by simp [u_rep, hx_rep]
    ext i
    obtain rfl : i = 0 := Fin.eq_zero i
    simp [u₁, hrep0, max_eq_left h1]
  have hu₁ : IsEntireLocalMinimizer f u₁ := hu₀.congr_ae hu₀_ae_u₁
  obtain ⟨c₁, hc₁⟩ :=
    liouville_of_isEntireLocalMinimizer_fin_one_ge_one hrad hu₁ hu₁_meas hu₁_ge
  refine ⟨c₁ - cShift, ?_⟩
  filter_upwards [hu₀_ae_u₁, hc₁] with x hx0 hx1
  have hu_eq : u x = u₀ x - cShift := by simp [u₀]
  rw [hu_eq, hx0, hx1]

/-- **Theorem 3.1 of Bildhauer–Fuchs (`arXiv:2610.14321`, essential upper bound)**: Let `N = 1`
and let `f : Matrix (Fin 2) (Fin 1) ℝ → ℝ` be a radially symmetric admissible integrand
(`IsAdmissibleIntegrand f`, `f p = g ‖p‖`). If `u ∈ BV_loc(ℝ², ℝ¹)` is an entire local minimizer of
`relaxedEnergy f` bounded above almost everywhere (`∃ M, ∀ᵐ x, u x 0 ≤ M`), then `u` is almost
everywhere constant. -/
theorem liouville_of_isEntireLocalMinimizer_fin_one_ae_bddAbove
    {f : Matrix (Fin 2) (Fin 1) ℝ → ℝ} [IsAdmissibleIntegrand f]
    {g : ℝ → ℝ} (hrad : ∀ p, f p = g ‖p‖)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu : IsEntireLocalMinimizer f u)
    (hbdd : ∃ M : ℝ, ∀ᵐ x ∂volume, u x 0 ≤ M) :
    ∃ c : EuclideanSpace ℝ (Fin 1), u =ᵐ[volume] fun _ ↦ c := by
  obtain ⟨M, hM⟩ := hbdd
  have heven : ∀ p, f (-p) = f p := fun p ↦ by rw [hrad (-p), norm_neg, hrad p]
  have hneg : IsEntireLocalMinimizer f (-u) := hu.neg heven
  have hneg_bdd : ∃ m : ℝ, ∀ᵐ x ∂volume, m ≤ (-u) x 0 := by
    refine ⟨-M, ?_⟩
    filter_upwards [hM] with x hx
    simpa only [Pi.neg_apply, PiLp.neg_apply, neg_le_neg_iff] using hx
  obtain ⟨c, hc⟩ := liouville_of_isEntireLocalMinimizer_fin_one_ae_bddBelow hrad hneg hneg_bdd
  refine ⟨-c, ?_⟩
  filter_upwards [hc] with x hx
  have hx' : u x = -((-u) x) := (neg_neg (u x)).symm
  rw [hx', hx]

/-- **Theorem 3.1 of Bildhauer–Fuchs (`arXiv:2610.14321`, essential one-sided bound)**: Let `N = 1`
and let `f : Matrix (Fin 2) (Fin 1) ℝ → ℝ` be a radially symmetric admissible integrand
(`IsAdmissibleIntegrand f`, `f p = g ‖p‖`). If `u ∈ BV_loc(ℝ², ℝ¹)` is an entire local minimizer of
`relaxedEnergy f` bounded from one side almost everywhere, then `u` is almost everywhere
constant. -/
theorem liouville_of_isEntireLocalMinimizer_fin_one_ae_oneSided
    {f : Matrix (Fin 2) (Fin 1) ℝ → ℝ} [IsAdmissibleIntegrand f]
    {g : ℝ → ℝ} (hrad : ∀ p, f p = g ‖p‖)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu : IsEntireLocalMinimizer f u)
    (hbdd : (∃ m : ℝ, ∀ᵐ x ∂volume, m ≤ u x 0) ∨
      (∃ M : ℝ, ∀ᵐ x ∂volume, u x 0 ≤ M)) :
    ∃ c : EuclideanSpace ℝ (Fin 1), u =ᵐ[volume] fun _ ↦ c := by
  rcases hbdd with hm | hM
  · exact liouville_of_isEntireLocalMinimizer_fin_one_ae_bddBelow hrad hu hm
  · exact liouville_of_isEntireLocalMinimizer_fin_one_ae_bddAbove hrad hu hM

/-- **Theorem 3.1 of Bildhauer–Fuchs (`arXiv:2610.14321`)**: Let `N = 1` and let
`f : Matrix (Fin 2) (Fin 1) ℝ → ℝ` be a radially symmetric admissible integrand
(`IsAdmissibleIntegrand f`, `f p = g ‖p‖`). If `u ∈ BV_loc(ℝ², ℝ¹)` is an entire local minimizer of
`relaxedEnergy f` bounded from one side (`BddBelow` or `BddAbove` on its values), then `u` is
almost everywhere constant. -/
theorem liouville_of_isEntireLocalMinimizer_fin_one_oneSided
    {f : Matrix (Fin 2) (Fin 1) ℝ → ℝ} [IsAdmissibleIntegrand f]
    {g : ℝ → ℝ} (hrad : ∀ p, f p = g ‖p‖)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu : IsEntireLocalMinimizer f u)
    (hbdd : BddBelow (Set.range fun x ↦ u x 0) ∨ BddAbove (Set.range fun x ↦ u x 0)) :
    ∃ c : EuclideanSpace ℝ (Fin 1), u =ᵐ[volume] fun _ ↦ c := by
  refine liouville_of_isEntireLocalMinimizer_fin_one_ae_oneSided hrad hu ?_
  rcases hbdd with ⟨m, hm⟩ | ⟨M, hM⟩
  · exact Or.inl ⟨m, ae_of_all _ fun x ↦ hm ⟨x, rfl⟩⟩
  · exact Or.inr ⟨M, ae_of_all _ fun x ↦ hM ⟨x, rfl⟩⟩

end

end Papers.arxiv_2610_14321

end
