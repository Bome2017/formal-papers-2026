module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to the characteristic problem for the ultrahyperbolic equation",
   arXiv:2605.05839, https://arxiv.org/abs/2605.05839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05839.AuxiliaryEstimates

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Non-Stationary Cone Estimate Near the Singular Ray Locus $\mathcal{C}_1$

This module formalizes Lemma 4 of `arXiv:2605.05839`, establishing the
rapid-decay non-stationary phase estimate for $I^\beta_{\varkappa, j}(\tau)$ when
$\mathrm{supp}\,\varkappa \subset V$ for a precompact neighborhood $V \subset \mathcal{C}$ of a
point $(\xi^*, \eta^*) \in \mathcal{C}_1$, via radial integration by parts along $r > 0$.

## Main declarations

- `Papers.arxiv_2605_05839.lemma4_coneC1_nonstationary_cover`: Lemma 4 neighborhood and
  $O(2^{-Nj - |j|} \tau^{-(N + |\beta|)})$ bound for $I^\beta_{\varkappa, j}(\tau)$ near
  $\mathcal{C}_1$.

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`):
  - Lemma 4 (`\label{lemma-cover}`, lines 706–816): `lemma4_coneC1_nonstationary_cover`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap Topology

/-! ### One-dimensional oscillatory integral integration by parts -/

private theorem integral_mul_cexp_ibp_step {G : ℝ → ℂ} {freq a b : ℝ} (hab : a ≤ b)
    (hG : ContDiff ℝ ∞ G) (hG_supp : tsupport G ⊆ Ioo a b) (hfreq : freq ≠ 0) :
    ∫ r : ℝ, G r * Complex.exp (Complex.I * ((freq * r : ℝ) : ℂ)) =
      -(Complex.I * (freq : ℂ))⁻¹ *
        ∫ r : ℝ, deriv G r * Complex.exp (Complex.I * ((freq * r : ℝ) : ℂ)) := by
  let E : ℝ → ℂ := fun r ↦ Complex.exp (Complex.I * ((freq * r : ℝ) : ℂ))
  have hE_cont : Continuous E := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  have hE_deriv (r : ℝ) : HasDerivAt E ((Complex.I * (freq : ℂ)) * E r) r := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((freq * s : ℝ) : ℂ))
        (Complex.I * (freq : ℂ)) r := by
      have hmul : HasDerivAt (fun s : ℝ ↦ freq * s) freq r := by
        simpa using (hasDerivAt_id r).const_mul freq
      have h1 : HasDerivAt (fun s : ℝ ↦ ((freq * s : ℝ) : ℂ)) (freq : ℂ) r :=
        hmul.ofReal_comp
      simpa using h1.const_mul Complex.I
    refine hlin.cexp.congr_deriv ?_
    dsimp [E]
    push_cast
    ring
  have hG_deriv (r : ℝ) : HasDerivAt G (deriv G r) r :=
    (hG.differentiable (by simp) r).hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun r _ ↦ hG_deriv r) (fun r _ ↦ hE_deriv r)
    ((hG.continuous_deriv (by simp)).intervalIntegrable a b)
    ((continuous_const.mul hE_cont).intervalIntegrable a b)
  have hGb : G b = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (hG_supp hm).2.ne rfl
  have hGa : G a = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (hG_supp hm).1.ne rfl
  rw [hGb, hGa, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hpull : ∫ r in a..b, G r * ((Complex.I * (freq : ℂ)) * E r) =
      (Complex.I * (freq : ℂ)) * ∫ r in a..b, G r * E r := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1 with r; ring
  rw [hpull] at hibp
  have hIfreq : Complex.I * (freq : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hfreq)
  have h_ab :
      ∫ r in a..b, G r * E r = -(Complex.I * (freq : ℂ))⁻¹ * ∫ r in a..b, deriv G r * E r := by
    calc ∫ r in a..b, G r * E r
        = (Complex.I * (freq : ℂ))⁻¹ * ((Complex.I * (freq : ℂ)) * ∫ r in a..b, G r * E r) := by
          rw [← mul_assoc, inv_mul_cancel₀ hIfreq, one_mul]
      _ = (Complex.I * (freq : ℂ))⁻¹ * (-∫ r in a..b, deriv G r * E r) := by rw [hibp]
      _ = -(Complex.I * (freq : ℂ))⁻¹ * ∫ r in a..b, deriv G r * E r := by ring
  have h_eq1 : ∫ r : ℝ, G r * E r = ∫ r in a..b, G r * E r := by
    rw [intervalIntegral.integral_of_le hab, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro r hr
    have hnotin : r ∉ tsupport G := fun hm ↦ hr (Ioo_subset_Ioc_self (hG_supp hm))
    simp [image_eq_zero_of_notMem_tsupport hnotin]
  have h_eq2 : ∫ r : ℝ, deriv G r * E r = ∫ r in a..b, deriv G r * E r := by
    rw [intervalIntegral.integral_of_le hab, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro r hr
    have hnotin : r ∉ tsupport G := fun hm ↦ hr (Ioo_subset_Ioc_self (hG_supp hm))
    have hnotin_d : r ∉ tsupport (deriv G) := fun hm ↦ hnotin (tsupport_deriv_subset hm)
    simp [image_eq_zero_of_notMem_tsupport hnotin_d]
  rw [h_eq1, h_eq2]
  exact h_ab

private theorem tsupport_iteratedDeriv_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} (k : ℕ) :
    tsupport (iteratedDeriv k f) ⊆ tsupport f := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : iteratedDeriv (k + 1) f = deriv (iteratedDeriv k f) := by
      ext r; exact congrFun (iteratedDeriv_succ (n := k) (f := f)) r
    rw [heq]
    exact tsupport_deriv_subset.trans ih

private theorem integral_mul_cexp_ibp_iter {H : ℝ → ℂ} {freq a b : ℝ} (hab : a ≤ b)
    (hH_smooth : ContDiff ℝ ∞ H) (hH_supp : tsupport H ⊆ Ioo a b) (hfreq : freq ≠ 0) :
    ∀ k : ℕ, ∫ r : ℝ, H r * Complex.exp (Complex.I * ((freq * r : ℝ) : ℂ)) =
      (-(Complex.I * (freq : ℂ))⁻¹) ^ k *
        ∫ r : ℝ, iteratedDeriv k H r * Complex.exp (Complex.I * ((freq * r : ℝ) : ℂ)) := by
  intro k
  induction k generalizing H with
  | zero => simp
  | succ k ih =>
    have hderiv_smooth : ContDiff ℝ ∞ (deriv H) :=
      contDiff_infty_iff_deriv.mp hH_smooth |>.2
    rw [integral_mul_cexp_ibp_step hab hH_smooth hH_supp hfreq,
      ih hderiv_smooth ((tsupport_deriv_subset).trans hH_supp)]
    have h_it : iteratedDeriv k (deriv H) = iteratedDeriv (k + 1) H := by
      ext r; rw [iteratedDeriv_succ']
    rw [h_it, pow_succ']
    ring

/-! ### Smooth radial cutoff and uniform derivative bounds along polar rays -/

private theorem exists_Ioo_cutoff_of_isDyadicCutoff {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil) :
    ∃ a b : ℝ, ∃ η : ℝ → ℝ, 0 < a ∧ a < b ∧ ContDiff ℝ ∞ η ∧
      tsupport η ⊆ Ioo a b ∧ (∀ r : ℝ, 0 ≤ η r ∧ η r ≤ 1) ∧
      ∀ r : ℝ, 0 < r → χTil r ≠ 0 → η r = 1 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_lt_of_isDyadicCutoff hχ
  obtain ⟨R, hR⟩ := hχ.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ)
  let rMin : ℝ := δ
  let rMax : ℝ := max δ R + 1
  have hrMinMax : rMin ≤ rMax := by dsimp [rMin, rMax]; linarith [le_max_left δ R]
  let a : ℝ := rMin / 2
  let b : ℝ := rMax + 1
  have ha_pos : 0 < a := half_pos hδ_pos
  have hab : a < b := by dsimp [a, b]; linarith [hrMinMax]
  have hsub : Icc rMin rMax ⊆ Ioo a b := fun r hr ↦
    ⟨by dsimp [a]; linarith [hr.1], by dsimp [b]; linarith [hr.2]⟩
  obtain ⟨η, hη_smooth, hη_range, hη_one, _, hη_supp⟩ :=
    isCompact_Icc.exists_contDiff_cutoff isOpen_Ioo hsub
  refine ⟨a, b, η, ha_pos, hab, hη_smooth, hη_supp, fun r ↦ hη_range (mem_range_self r),
    fun r hr_pos hχ_ne ↦ ?_⟩
  have hr_mem : r ∈ tsupport χTil := subset_tsupport χTil hχ_ne
  have hr_gt : rMin < r := hδ r hr_mem
  have hr_le : r ≤ rMax := by
    have h1 := mem_closedBall_zero_iff.mp (hR hr_mem)
    rw [Real.norm_eq_abs, abs_of_pos hr_pos] at h1
    dsimp [rMax]; linarith [le_max_right δ R]
  exact interior_subset (hη_one ⟨hr_gt.le, hr_le⟩)

private theorem uniform_iteratedDeriv_radial_amp_bound {d n : ℕ}
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) {F : Spacetime d n → ℂ}
    (hF_smooth : ContDiff ℝ ∞ F) (hF_cpt : HasCompactSupport F)
    {η : ℝ → ℝ} (hη_smooth : ContDiff ℝ ∞ η) {a b : ℝ} (ha : 0 < a) (_hab : a < b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : SphereX d) (σ : SphereY n) (j : ℤ) (r : ℝ),
      r ∈ Icc a b →
        ‖iteratedDeriv k (fun s : ℝ ↦
            (η s : ℂ) * (((1 / 2 : ℝ) * s ^ (d + n - 1) : ℝ) : ℂ) *
              F (coneParam ζ σ s) * dyadicAmp v₀ χTil β j (coneParam ζ σ s)) r‖ ≤
          C * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) := by
  let w₀ : ℝ → ℂ := fun s ↦ (η s : ℂ) * (((1 / 2 : ℝ) * s ^ (d + n - 1) : ℝ) : ℂ)
  have hw₀_smooth : ContDiff ℝ ∞ w₀ :=
    (Complex.ofRealCLM.contDiff.comp hη_smooth).mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_id.pow _)))
  have hB_w : ∃ B_w : ℝ, 0 ≤ B_w ∧ ∀ i ≤ k, ∀ r ∈ Icc a b, ‖iteratedDeriv i w₀ r‖ ≤ B_w := by
    have hex : ∀ i : ℕ, ∃ B_i : ℝ, 0 ≤ B_i ∧ ∀ r ∈ Icc a b, ‖iteratedDeriv i w₀ r‖ ≤ B_i := by
      intro i
      have hcont : Continuous (fun r : ℝ ↦ ‖iteratedDeriv i w₀ r‖) := by
        have heq : (fun r : ℝ ↦ ‖iteratedDeriv i w₀ r‖) =
            fun r ↦ ‖iteratedFDeriv ℝ i w₀ r‖ := by
          ext r; rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        rw [heq]
        exact (hw₀_smooth.continuous_iteratedFDeriv (by simp)).norm
      obtain ⟨B_i, hB_i⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
        hcont.continuousOn
      exact ⟨max 0 B_i, le_max_left _ _, fun r hr ↦
        ((by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hB_i r hr :
          ‖iteratedDeriv i w₀ r‖ ≤ B_i)).trans (le_max_right _ _)⟩
    choose B_fn hB_nn hB_le using hex
    refine ⟨(Finset.range (k + 1)).sup' Finset.nonempty_range_add_one B_fn,
      (hB_nn 0).trans (Finset.le_sup' B_fn (Finset.mem_range.mpr (Nat.zero_lt_succ k))),
      fun i hi r hr ↦ (hB_le i r hr).trans
        (Finset.le_sup' B_fn (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))⟩
  obtain ⟨B_w, hB_w_nn, hB_w_le⟩ := hB_w
  have hB_F : ∃ B_F : ℝ, 0 ≤ B_F ∧ ∀ i ≤ k, ∀ z : Spacetime d n,
      ‖iteratedFDeriv ℝ i F z‖ ≤ B_F := by
    have hex : ∀ i : ℕ, ∃ B_i : ℝ, 0 ≤ B_i ∧ ∀ z : Spacetime d n,
        ‖iteratedFDeriv ℝ i F z‖ ≤ B_i := by
      intro i
      obtain ⟨B_i, hB_i⟩ :=
        (hF_smooth.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
          (hF_cpt.iteratedFDeriv (𝕜 := ℝ) i)
      exact ⟨max 0 B_i, le_max_left _ _, fun z ↦ (hB_i z).trans (le_max_right _ _)⟩
    choose B_fn hB_nn hB_le using hex
    refine ⟨(Finset.range (k + 1)).sup' Finset.nonempty_range_add_one B_fn,
      (hB_nn 0).trans (Finset.le_sup' B_fn (Finset.mem_range.mpr (Nat.zero_lt_succ k))),
      fun i hi z ↦ (hB_le i z).trans
        (Finset.le_sup' B_fn (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))⟩
  obtain ⟨B_F, hB_F_nn, hB_F_le⟩ := hB_F
  have hB_L2 : ∃ B_L : ℝ, 0 ≤ B_L ∧ ∀ i ≤ k, ∀ (ζ : SphereX d) (σ : SphereY n) {r : ℝ}, 0 < r →
      ∀ j : ℤ, ‖iteratedDeriv i (fun s : ℝ ↦ dyadicAmp v₀ χTil β j (coneParam ζ σ s)) r‖ ≤
        B_L * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) := by
    have hex : ∀ i : ℕ, ∃ B_i : ℝ, 0 ≤ B_i ∧ ∀ (ζ : SphereX d) (σ : SphereY n) {r : ℝ}, 0 < r →
        ∀ j : ℤ, ‖iteratedDeriv i (fun s : ℝ ↦ dyadicAmp v₀ χTil β j (coneParam ζ σ s)) r‖ ≤
          B_i * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) := fun i ↦
      lemma2_iteratedDeriv_dyadicAmp_coneParam_le v₀ hχ β i
    choose B_fn hB_nn hB_le using hex
    refine ⟨(Finset.range (k + 1)).sup' Finset.nonempty_range_add_one B_fn,
      (hB_nn 0).trans (Finset.le_sup' B_fn (Finset.mem_range.mpr (Nat.zero_lt_succ k))),
      fun i hi ζ σ {r} hr j ↦ (hB_le i ζ σ hr j).trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' B_fn (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) (by positivity))⟩
  obtain ⟨B_L, hB_L_nn, hB_L_le⟩ := hB_L2
  let R_S : ℝ := (Real.sqrt 2) ^ k
  have hR_S_nn : 0 ≤ R_S := by positivity
  let C_pre : ℝ := (2 ^ k : ℝ) * B_w * (B_F * R_S)
  refine ⟨(2 ^ k : ℝ) * C_pre * B_L, by positivity, fun ζ σ j r hr ↦ ?_⟩
  let L : ℝ →L[ℝ] Spacetime d n := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (mkXY ζ.1 σ.1)
  have hL_norm : ‖L‖ ≤ Real.sqrt 2 := by
    have hsq : ‖mkXY ζ.1 σ.1‖ ^ 2 = 2 := by
      rw [norm_sq_mkXY, norm_eq_of_mem_sphere ζ, norm_eq_of_mem_sphere σ]; norm_num
    have hmk_le : ‖mkXY ζ.1 σ.1‖ ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun s ↦ ?_
    simp only [L, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, norm_smul,
      Real.norm_eq_abs]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hmk_le (abs_nonneg s)
  have hL_eq : ∀ s : ℝ, coneParam ζ σ s = L s := fun s ↦ by
    simp [L, coneParam_def, mkXY_smul]
  let fF : ℝ → ℂ := fun s ↦ F (coneParam ζ σ s)
  have hfF_smooth : ContDiff ℝ ∞ fF := by
    have heq : fF = F ∘ L := funext fun s ↦ congrArg F (hL_eq s)
    rw [heq]; exact hF_smooth.comp L.contDiff
  have hfF_le : ∀ i ≤ k, ‖iteratedDeriv i fF r‖ ≤ B_F * R_S := by
    intro i hik
    have heq : fF = F ∘ L := funext fun s ↦ congrArg F (hL_eq s)
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, heq]
    have hcomp :=
      L.norm_iteratedFDeriv_comp_right_le hF_smooth r (i := i) (by exact_mod_cast le_top)
    have hpow : ‖L‖ ^ i ≤ R_S := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      calc ‖L‖ ^ i ≤ (Real.sqrt 2) ^ i := pow_le_pow_left₀ (norm_nonneg _) hL_norm i
        _ ≤ (Real.sqrt 2) ^ k := pow_le_pow_right₀ h1 hik
    exact hcomp.trans (mul_le_mul (hB_F_le i hik _) hpow (by positivity) hB_F_nn)
  let G₁ : ℝ → ℂ := fun s ↦ w₀ s * fF s
  have hG₁_smooth : ContDiff ℝ ∞ G₁ := hw₀_smooth.mul hfF_smooth
  have hG₁_le : ∀ i ≤ k, ‖iteratedDeriv i G₁ r‖ ≤ C_pre := by
    intro i hik
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hle := norm_iteratedFDeriv_mul_le hw₀_smooth hfF_smooth r (n := i)
      (by exact_mod_cast le_top)
    refine hle.trans ?_
    calc ∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ) *
            ‖iteratedFDeriv ℝ m w₀ r‖ * ‖iteratedFDeriv ℝ (i - m) fF r‖
        ≤ ∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ) * B_w * (B_F * R_S) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hmi : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
            norm_iteratedFDeriv_eq_norm_iteratedDeriv]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hB_w_le m (hmi.trans hik) r hr) (Nat.cast_nonneg _))
            (hfF_le (i - m) ((Nat.sub_le i m).trans hik))
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hB_w_nn)
      _ = (∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ)) * B_w * (B_F * R_S) := by
          rw [Finset.sum_mul, Finset.sum_mul]
      _ = (2 ^ i : ℝ) * B_w * (B_F * R_S) := by
          have hsum : (∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ)) = (2 : ℝ) ^ i := by
            exact_mod_cast Nat.sum_range_choose i
          rw [hsum]
      _ ≤ C_pre := by
          dsimp [C_pre]
          gcongr
          norm_num
  let G₂ : ℝ → ℂ := fun s ↦ dyadicAmp v₀ χTil β j (coneParam ζ σ s)
  have hG₂_smooth : ContDiff ℝ ∞ G₂ := contDiff_dyadicAmp_coneParam v₀ hχ β j ζ σ
  have hfun_eq : (fun s : ℝ ↦ (η s : ℂ) * (((1 / 2 : ℝ) * s ^ (d + n - 1) : ℝ) : ℂ) *
      F (coneParam ζ σ s) * dyadicAmp v₀ χTil β j (coneParam ζ σ s)) = fun s ↦ G₁ s * G₂ s := by
    ext s; dsimp [G₁, G₂, w₀, fF]
  rw [hfun_eq, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
  have hle :=
    norm_iteratedFDeriv_mul_le hG₁_smooth hG₂_smooth r (n := k) (by exact_mod_cast le_top)
  refine hle.trans ?_
  calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i G₁ r‖ * ‖iteratedFDeriv ℝ (k - i) G₂ r‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          C_pre * (B_L * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hG₁_le i hik) (Nat.cast_nonneg _))
          (hB_L_le (k - i) (Nat.sub_le k i) ζ σ hr_pos j)
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
    _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) *
          C_pre * (B_L * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j)) := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = ((2 ^ k : ℝ) * C_pre * B_L) * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) := by
        have hsum : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [hsum]; ring

private theorem norm_fstX_le {d n : ℕ} (z : Spacetime d n) : ‖fstX z‖ ≤ ‖z‖ := by
  have hsq := norm_sq_spacetime_eq z
  nlinarith [norm_nonneg (fstX z), norm_nonneg (sndY z), norm_nonneg z]

private theorem norm_sndY_le {d n : ℕ} (z : Spacetime d n) : ‖sndY z‖ ≤ ‖z‖ := by
  have hsq := norm_sq_spacetime_eq z
  nlinarith [norm_nonneg (fstX z), norm_nonneg (sndY z), norm_nonneg z]

private theorem norm_tailCoords_le {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖tailCoords x‖ ≤ ‖x‖ := by
  have hsq := norm_sq_eq_headCoord_add_tailCoords x
  nlinarith [sq_nonneg (headCoord x), norm_nonneg (tailCoords x), norm_nonneg x]

private theorem abs_headCoord_le {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    |headCoord x| ≤ ‖x‖ := by
  rw [headCoord_def]; exact PiLp.norm_apply_le x 0

/-! ### Lemma 4: Non-stationary cone estimate near $\mathcal{C}_1$ -/

/-- **Lemma 4**: under the hypotheses of Theorem 1, every point
$(\xi^*, \eta^*) \in \mathcal{C}_1$ admits a precompact open neighborhood $V \subset \mathcal{C}$
disjoint from $\mathcal{C}_{\mathrm{st}}$ such that for every smooth cutoff
$\varkappa \in C_0^\infty(V)$,
$|I^\beta_{\varkappa, j}(\tau)| \le
C_{\varkappa, \tau_0} \, 2^{-Nj - |j|} \, \tau^{-(N + |\beta|)}$
for all $X, Y$ with $X_0 + Y_0 = 0$ and $|X| + |Y| \le R$, all $\tau \ge \tau_0$, and all
$j \in \mathbb{Z}$. -/
theorem lemma4_coneC1_nonstationary_cover {d n : ℕ} (_hd : 1 ≤ d) (_hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) {θ : SphereX d} {om : SphereY n}
    (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) {R : ℝ} (_hR : 0 ≤ R) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    {zStar : Spacetime d n} (hzStar : zStar ∈ coneC1 d n) :
    ∃ U : Set (Spacetime d n), IsOpen U ∧ zStar ∈ U ∧ IsCompact (closure U) ∧
      Disjoint (coneC d n ∩ U) (stationaryRays θ om) ∧
      ∀ κ : Spacetime d n → ℂ, IsSmoothConeCutoff (coneC d n ∩ U) κ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : SpaceX d) (Y : SpaceY n),
          headCoord X + headCoord Y = 0 → ‖X‖ + ‖Y‖ ≤ R →
          ∀ τ : ℝ, τ₀ ≤ τ → ∀ j : ℤ,
            ‖cutoffRayIntegral v₀ χTil β X Y θ om κ j τ‖ ≤
              C / ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|) *
                τ ^ (d + n + β.degree)) := by
  have hzC1 := mem_coneC1_iff.mp hzStar
  have hξ₀_ne : headCoord (fstX zStar) ≠ 0 := by
    intro h0
    have hfst0 : ‖fstX zStar‖ ^ 2 = 0 := by
      rw [norm_sq_eq_headCoord_add_tailCoords, h0, hzC1.2.2.2.1]; norm_num
    have hsnd0 : ‖sndY zStar‖ ^ 2 = 0 := by
      have hups := hzC1.2.1; rw [upsilon_def] at hups; linarith
    have hz_norm : ‖zStar‖ ^ 2 = 0 := by rw [norm_sq_spacetime_eq, hfst0, hsnd0]; ring
    exact hzC1.1 (norm_eq_zero.mp (sq_eq_zero_iff.mp hz_norm))
  have hη₀_eq : headCoord (sndY zStar) = -headCoord (fstX zStar) := by
    have h0 := hzC1.2.2.1; rw [upsilon0_def] at h0; linarith
  have hξ_norm : 0 < ‖fstX zStar‖ :=
    (abs_pos.mpr hξ₀_ne).trans_le (abs_headCoord_le (fstX zStar))
  let ε : ℝ := |headCoord θ.1 + headCoord om.1| * |headCoord (fstX zStar)| / 4
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact div_pos (mul_pos (abs_pos.mpr hnt) (abs_pos.mpr hξ₀_ne)) (by norm_num)
  let δ : ℝ := min (min ε (τ₀ * ε / (4 * max R 1)))
    (min (‖fstX zStar‖ / 4) (|headCoord θ.1 + headCoord om.1| * ‖fstX zStar‖ / 8))
  have hδ_pos : 0 < δ := by
    have hnt_abs : 0 < |headCoord θ.1 + headCoord om.1| := abs_pos.mpr hnt
    have hR1 : 0 < max R 1 := by positivity
    positivity
  refine ⟨ball zStar δ, isOpen_ball, mem_ball_self hδ_pos, ?_, ?_, ?_⟩
  · exact (isCompact_closedBall zStar δ).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  · rw [Set.disjoint_left]
    intro z ⟨_, hz_ball⟩ hz_st
    rcases mem_stationaryRays_iff.mp hz_st with ⟨r, hr, hzr⟩
    have hz_dist : ‖z - zStar‖ < δ := by simpa [dist_eq_norm] using hz_ball
    have hfst_ge : ‖fstX zStar‖ / 2 < ‖fstX z‖ := by
      have h1 : ‖fstX zStar - fstX z‖ ≤ ‖z - zStar‖ := by
        rw [← fstX_sub]; exact (norm_fstX_le (zStar - z)).trans_eq (norm_sub_rev zStar z)
      have h2 := norm_sub_norm_le (fstX zStar) (fstX z)
      have hδ3 : δ ≤ ‖fstX zStar‖ / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hups_lt : |upsilon0 z| < |headCoord θ.1 + headCoord om.1| * ‖fstX zStar‖ / 4 := by
      have hups_diff : upsilon0 z = upsilon0 (z - zStar) := by
        simp [upsilon0_def]; linarith [hzC1.2.2.1, upsilon0_def zStar]
      have hle : |upsilon0 (z - zStar)| ≤ 2 * ‖z - zStar‖ := by
        rw [upsilon0_def]
        have hfw : |headCoord (fstX (z - zStar))| ≤ ‖z - zStar‖ :=
          (abs_headCoord_le _).trans (norm_fstX_le _)
        have hsw : |headCoord (sndY (z - zStar))| ≤ ‖z - zStar‖ :=
          (abs_headCoord_le _).trans (norm_sndY_le _)
        exact (abs_add_le _ _).trans (by linarith)
      have hδ4 : δ ≤ |headCoord θ.1 + headCoord om.1| * ‖fstX zStar‖ / 8 :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [hups_diff]
      linarith
    have hray_eq : |upsilon0 z| = |headCoord θ.1 + headCoord om.1| * ‖fstX z‖ := by
      rcases hzr with rfl | rfl
      · simp only [upsilon0_mkXY, headCoord_smul, fstX_mkXY, norm_smul, Real.norm_eq_abs,
          norm_eq_of_mem_sphere θ, mul_one, ← mul_add, abs_mul, abs_of_pos hr]
        ring
      · simp only [upsilon0_mkXY, headCoord_smul, fstX_mkXY, norm_smul, Real.norm_eq_abs,
          norm_eq_of_mem_sphere θ, mul_one, ← mul_add, abs_mul, abs_neg, abs_of_pos hr]
        ring
    have hmul_gt : |headCoord θ.1 + headCoord om.1| * (‖fstX zStar‖ / 2) <
        |headCoord θ.1 + headCoord om.1| * ‖fstX z‖ :=
      mul_lt_mul_of_pos_left hfst_ge (abs_pos.mpr hnt)
    have hprod_pos : 0 < |headCoord θ.1 + headCoord om.1| * ‖fstX zStar‖ :=
      mul_pos (abs_pos.mpr hnt) hξ_norm
    linarith
  · intro κ hκ
    obtain ⟨F, hF_smooth, hF_cpt, hF_tsupp, hF_eq⟩ :=
      exists_ambient_extension_of_isSmoothConeCutoff isOpen_ball rfl hκ
    obtain ⟨a, b, η, ha_pos, hab, hη_smooth, hη_tsupp, hη_range, hη_one⟩ :=
      exists_Ioo_cutoff_of_isDyadicCutoff hχ
    let k_pos : ℕ := d + n + 2 + β.degree
    let k_neg : ℕ := d + n + β.degree
    obtain ⟨C_pos, hC_pos_nn, hC_pos⟩ :=
      uniform_iteratedDeriv_radial_amp_bound v₀ hχ β hF_smooth hF_cpt hη_smooth ha_pos hab k_pos
    obtain ⟨C_neg, hC_neg_nn, hC_neg⟩ :=
      uniform_iteratedDeriv_radial_amp_bound v₀ hχ β hF_smooth hF_cpt hη_smooth ha_pos hab k_neg
    let μSig : Measure (SigmaManifold d n) :=
      ((volume : Measure (SpaceX d)).toSphere).prod ((volume : Measure (SpaceY n)).toSphere)
    let μSig_mass : ℝ := (μSig univ).toReal
    have hμSig_fin : μSig univ ≠ ⊤ := measure_ne_top μSig univ
    have hμSig_nn : 0 ≤ μSig_mass := ENNReal.toReal_nonneg
    have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab.le
    let C_rad : ℝ := max C_pos C_neg * (b - a) * μSig_mass *
      max ((b / ε) ^ k_pos) ((b / ε) ^ k_neg) * max (τ₀ ^ (-(2 : ℤ))) 1
    have hC_rad_nn : 0 ≤ C_rad := by
      dsimp [C_rad]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_max_of_le_left hC_pos_nn) hba_nn)
        hμSig_nn) (le_max_of_le_left (pow_nonneg (div_nonneg (ha_pos.trans hab).le hε_pos.le) _)))
        (le_max_of_le_right zero_le_one)
    refine ⟨C_rad, hC_rad_nn, fun X Y hXY hR_xy τ hτ j ↦ ?_⟩
    have hτ_pos : 0 < τ := lt_of_lt_of_le hτ₀ hτ
    let c_xy : SphereX d → SphereY n → ℝ := fun ζ σ ↦
      ⟪X + τ • θ.1, ζ.1⟫_ℝ - ⟪Y + τ • om.1, σ.1⟫_ℝ
    let H : SphereX d → SphereY n → ℝ → ℂ := fun ζ σ s ↦
      (η s : ℂ) * (((1 / 2 : ℝ) * s ^ (d + n - 1) : ℝ) : ℂ) *
        F (coneParam ζ σ s) * dyadicAmp v₀ χTil β j (coneParam ζ σ s)
    have hcutoff_eq : cutoffRayIntegral v₀ χTil β X Y θ om κ j τ =
        ∫ p : SigmaManifold d n, ∫ r : ℝ,
          H p.1 p.2 r * Complex.exp (Complex.I * (((2 : ℝ) ^ j * c_xy p.1 p.2 * r : ℝ) : ℂ))
          ∂volume ∂μSig := by
      rw [cutoffRayIntegral_eq_shifted]
      have h_integrand_cone : ∀ z ∈ coneC d n,
          κ z * shiftedDyadicAmp v₀ χTil β X Y j z *
            Complex.exp (Complex.I * ((τ * (2 : ℝ) ^ j * phasePhi θ om z : ℝ) : ℂ)) =
          F z * dyadicAmp v₀ χTil β j z *
            Complex.exp (Complex.I *
              (((2 : ℝ) ^ j * (⟪X + τ • θ.1, fstX z⟫_ℝ - ⟪Y + τ • om.1, sndY z⟫_ℝ) : ℝ) : ℂ)) := by
        intro z hzC
        rw [hF_eq hzC, shiftedDyadicAmp_def]
        have hexp :
            Complex.I * (((2 : ℝ) ^ j * (⟪X, fstX z⟫_ℝ - ⟪Y, sndY z⟫_ℝ) : ℝ) : ℂ) +
              Complex.I * ((τ * (2 : ℝ) ^ j * phasePhi θ om z : ℝ) : ℂ) =
            Complex.I * (((2 : ℝ) ^ j *
              (⟪X + τ • θ.1, fstX z⟫_ℝ -
                ⟪Y + τ • om.1, sndY z⟫_ℝ) : ℝ) : ℂ) := by
          rw [phasePhi_def, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left]
          simp only [starRingEnd_apply, star_trivial]
          push_cast; ring
        rw [mul_assoc (F z), mul_assoc (F z), mul_assoc (dyadicAmp v₀ χTil β j z),
          ← Complex.exp_add, hexp]
      have h_ae_cone :
          (fun z ↦ κ z * shiftedDyadicAmp v₀ χTil β X Y j z *
            Complex.exp (Complex.I * ((τ * (2 : ℝ) ^ j * phasePhi θ om z : ℝ) : ℂ))) =ᵐ[
              coneMeasure d n]
          (fun z ↦ F z * dyadicAmp v₀ χTil β j z *
            Complex.exp (Complex.I *
              (((2 : ℝ) ^ j * (⟪X + τ • θ.1, fstX z⟫_ℝ -
                ⟪Y + τ • om.1, sndY z⟫_ℝ) : ℝ) : ℂ))) := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun z hz ↦ ?_) (coneMeasure_compl_coneC_eq_zero d n)
        exact fun hzC ↦ hz (h_integrand_cone z hzC)
      rw [integral_congr_ae h_ae_cone]
      have hcont_full : Continuous (fun z : Spacetime d n ↦ F z * dyadicAmp v₀ χTil β j z *
          Complex.exp (Complex.I *
            (((2 : ℝ) ^ j * (⟪X + τ • θ.1, fstX z⟫_ℝ -
              ⟪Y + τ • om.1, sndY z⟫_ℝ) : ℝ) : ℂ))) := by
        have hlin : Continuous (fun z : Spacetime d n ↦
            ⟪X + τ • θ.1, fstX z⟫_ℝ - ⟪Y + τ • om.1, sndY z⟫_ℝ) := by
          have heq : (fun z : Spacetime d n ↦
              ⟪X + τ • θ.1, fstX z⟫_ℝ - ⟪Y + τ • om.1, sndY z⟫_ℝ) =
              fun z ↦ ⟪X + τ • θ.1, fstXCLM d n z⟫_ℝ - ⟪Y + τ • om.1, sndYCLM d n z⟫_ℝ := by
            ext z; simp
          rw [heq]
          exact ((continuous_const.inner (fstXCLM d n).continuous)).sub
            (continuous_const.inner (sndYCLM d n).continuous)
        refine ((hF_smooth.continuous.mul (continuous_dyadicAmp v₀ hχ β j)).mul ?_)
        exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul hlin)))
      have hcpt_full : HasCompactSupport (fun z : coneC d n ↦
          F z.1 * dyadicAmp v₀ χTil β j z.1 * Complex.exp (Complex.I *
            (((2 : ℝ) ^ j * (⟪X + τ • θ.1, fstX z.1⟫_ℝ -
              ⟪Y + τ • om.1, sndY z.1⟫_ℝ) : ℝ) : ℂ))) := by
        let K₀ : Set (Spacetime d n) := tsupport F ∩ {z | upsilon z = 0}
        have hK₀_cpt : IsCompact K₀ :=
          hF_cpt.isCompact.inter_right (isClosed_eq contDiff_upsilon.continuous continuous_const)
        have hK₀_sub : K₀ ⊆ Set.range (Subtype.val : coneC d n → Spacetime d n) := by
          intro z hz
          exact ⟨⟨z, mem_coneC_iff.mpr ⟨(hF_tsupp hz.1).2, hz.2⟩⟩, rfl⟩
        have hpre_cpt : IsCompact ((Subtype.val : coneC d n → Spacetime d n) ⁻¹' K₀) :=
          (Topology.IsInducing.subtypeVal.isCompact_preimage_iff hK₀_sub).mpr hK₀_cpt
        refine HasCompactSupport.intro hpre_cpt fun z hz ↦ ?_
        have hnotin : z.1 ∉ tsupport F := fun hm ↦ hz ⟨hm, (mem_coneC_iff.mp z.2).2⟩
        simp [image_eq_zero_of_notMem_tsupport hnotin]
      rw [integral_coneMeasure_eq_of_continuousOn_hasCompactSupport
        hcont_full.continuousOn hcpt_full]
      have h_eq_Ioo :
          (∫ r in Ioi (0 : ℝ), (((1 / 2 : ℝ) * r ^ (d + n - 1) : ℝ) : ℂ) *
            ∫ p : SigmaManifold d n, F (coneParam p.1 p.2 r) *
              dyadicAmp v₀ χTil β j (coneParam p.1 p.2 r) *
              Complex.exp (Complex.I * (((2 : ℝ) ^ j *
                (⟪X + τ • θ.1, fstX (coneParam p.1 p.2 r)⟫_ℝ -
                  ⟪Y + τ • om.1, sndY (coneParam p.1 p.2 r)⟫_ℝ) : ℝ) : ℂ)) ∂μSig) =
          ∫ r in Ioo a b, ∫ p : SigmaManifold d n,
            H p.1 p.2 r *
              Complex.exp (Complex.I * (((2 : ℝ) ^ j * c_xy p.1 p.2 * r : ℝ) : ℂ)) ∂μSig := by
        have hinner_eq : ∀ r ∈ Ioo a b,
            (((1 / 2 : ℝ) * r ^ (d + n - 1) : ℝ) : ℂ) *
              ∫ p : SigmaManifold d n, F (coneParam p.1 p.2 r) *
                dyadicAmp v₀ χTil β j (coneParam p.1 p.2 r) *
                Complex.exp (Complex.I * (((2 : ℝ) ^ j *
                  (⟪X + τ • θ.1, fstX (coneParam p.1 p.2 r)⟫_ℝ -
                    ⟪Y + τ • om.1, sndY (coneParam p.1 p.2 r)⟫_ℝ) : ℝ) : ℂ)) ∂μSig =
            ∫ p : SigmaManifold d n, H p.1 p.2 r *
              Complex.exp (Complex.I * (((2 : ℝ) ^ j * c_xy p.1 p.2 * r : ℝ) : ℂ)) ∂μSig := by
          intro r hr
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
          have hr_pos : 0 < r := lt_trans ha_pos hr.1
          have hexp_eq : ⟪X + τ • θ.1, fstX (coneParam p.1 p.2 r)⟫_ℝ -
              ⟪Y + τ • om.1, sndY (coneParam p.1 p.2 r)⟫_ℝ = c_xy p.1 p.2 * r := by
            simp only [fstX_coneParam, sndY_coneParam, inner_smul_right, c_xy]; ring
          dsimp only
          rw [hexp_eq, ← mul_assoc ((2 : ℝ) ^ j)]
          by_cases hχ0 : χTil r = 0
          · have hda0 : dyadicAmp v₀ χTil β j (coneParam p.1 p.2 r) = 0 := by
              rw [dyadicAmp_coneParam v₀ χTil β j p.1 p.2 hr_pos, hχ0, Complex.ofReal_zero,
                mul_zero, zero_mul, zero_mul]
            simp [H, hda0]
          · have hη1 : η r = 1 := hη_one r hr_pos hχ0
            dsimp [H]
            rw [hη1, Complex.ofReal_one, one_mul]
            ring
        have hcompl0 : ∀ r : ℝ, r ∉ Ioo a b →
            0 < r →
            (((1 / 2 : ℝ) * r ^ (d + n - 1) : ℝ) : ℂ) *
              ∫ p : SigmaManifold d n, F (coneParam p.1 p.2 r) *
                dyadicAmp v₀ χTil β j (coneParam p.1 p.2 r) *
                Complex.exp (Complex.I * (((2 : ℝ) ^ j *
                  (⟪X + τ • θ.1, fstX (coneParam p.1 p.2 r)⟫_ℝ -
                    ⟪Y + τ • om.1, sndY (coneParam p.1 p.2 r)⟫_ℝ) : ℝ) : ℂ)) ∂μSig = 0 := by
          intro r hr_not hr_pos
          by_cases hχ0 : χTil r = 0
          · have hda0 (p : SigmaManifold d n) :
                dyadicAmp v₀ χTil β j (coneParam p.1 p.2 r) = 0 := by
              rw [dyadicAmp_coneParam v₀ χTil β j p.1 p.2 hr_pos, hχ0, Complex.ofReal_zero,
                mul_zero, zero_mul, zero_mul]
            simp [hda0]
          · exfalso
            have hη1 : η r = 1 := hη_one r hr_pos hχ0
            exact hr_not (hη_tsupp (subset_tsupport η (by simp [hη1])))
        have h1 : ∫ r in Ioi (0 : ℝ), (((1 / 2 : ℝ) * r ^ (d + n - 1) : ℝ) : ℂ) *
              ∫ p : SigmaManifold d n, F (coneParam p.1 p.2 r) *
                dyadicAmp v₀ χTil β j (coneParam p.1 p.2 r) *
                Complex.exp (Complex.I * (((2 : ℝ) ^ j *
                  (⟪X + τ • θ.1, fstX (coneParam p.1 p.2 r)⟫_ℝ -
                    ⟪Y + τ • om.1, sndY (coneParam p.1 p.2 r)⟫_ℝ) : ℝ) : ℂ)) ∂μSig =
            ∫ r in Ioo a b, (((1 / 2 : ℝ) * r ^ (d + n - 1) : ℝ) : ℂ) *
              ∫ p : SigmaManifold d n, F (coneParam p.1 p.2 r) *
                dyadicAmp v₀ χTil β j (coneParam p.1 p.2 r) *
                Complex.exp (Complex.I * (((2 : ℝ) ^ j *
                  (⟪X + τ • θ.1, fstX (coneParam p.1 p.2 r)⟫_ℝ -
                    ⟪Y + τ • om.1, sndY (coneParam p.1 p.2 r)⟫_ℝ) : ℝ) : ℂ)) ∂μSig := by
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
          congr 1; ext r
          by_cases hr_ab : r ∈ Ioo a b
          · have hr_pos : 0 < r := lt_trans ha_pos hr_ab.1
            simp [hr_ab, hr_pos]
          · by_cases hr_pos : 0 < r
            · rw [Set.indicator_of_mem hr_pos, Set.indicator_of_notMem hr_ab]
              exact hcompl0 r hr_ab hr_pos
            · simp [hr_ab, hr_pos]
        rw [h1]
        exact setIntegral_congr_fun measurableSet_Ioo hinner_eq
      rw [h_eq_Ioo]
      have h_prod_int : Integrable (Function.uncurry fun (r : ℝ) (p : SigmaManifold d n) ↦
          H p.1 p.2 r * Complex.exp (Complex.I * (((2 : ℝ) ^ j * c_xy p.1 p.2 * r : ℝ) : ℂ)))
          ((volume.restrict (Ioo a b)).prod μSig) := by
        have hcont_r : Continuous (fun q : ℝ × SigmaManifold d n ↦ H q.2.1 q.2.2 q.1 *
            Complex.exp (Complex.I * (((2 : ℝ) ^ j * c_xy q.2.1 q.2.2 * q.1 : ℝ) : ℂ))) := by
          have hcp : Continuous (fun q : ℝ × SigmaManifold d n ↦ coneParam q.2.1 q.2.2 q.1) := by
            have hL : Continuous (fun p : SpaceX d × SpaceY n ↦ mkXY p.1 p.2) :=
              ({ toFun := fun p ↦ mkXY p.1 p.2
                 map_add' := fun p₁ p₂ ↦ mkXY_add p₁.1 p₂.1 p₁.2 p₂.2
                 map_smul' := fun c p ↦ mkXY_smul c p.1 p.2 } :
                SpaceX d × SpaceY n →ₗ[ℝ] Spacetime d n).continuous_of_finiteDimensional
            have heq : (fun q : ℝ × SigmaManifold d n ↦ coneParam q.2.1 q.2.2 q.1) =
                (fun p ↦ mkXY p.1 p.2) ∘
                  (fun q ↦ (q.1 • q.2.1.1, q.1 • q.2.2.1)) := by
              ext q; simp [coneParam_def]
            rw [heq]
            exact hL.comp ((continuous_fst.smul
              (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).prodMk
              (continuous_fst.smul
                (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
          have hcxy : Continuous (fun p : SigmaManifold d n ↦ c_xy p.1 p.2) :=
            ((continuous_const.inner (continuous_subtype_val.comp continuous_fst)).sub
              (continuous_const.inner (continuous_subtype_val.comp continuous_snd)))
          have hH : Continuous (fun q : ℝ × SigmaManifold d n ↦ H q.2.1 q.2.2 q.1) :=
            ((((Complex.continuous_ofReal.comp hη_smooth.continuous).comp continuous_fst).mul
              (Complex.continuous_ofReal.comp (continuous_const.mul
                ((continuous_fst).pow _)))).mul (hF_smooth.continuous.comp hcp)).mul
              ((continuous_dyadicAmp v₀ hχ β j).comp hcp)
          exact hH.mul (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp ((continuous_const.mul (hcxy.comp continuous_snd)).mul
              continuous_fst))))
        have hcpt_prod : IsCompact ((Icc a b) ×ˢ (univ : Set (SigmaManifold d n))) :=
          isCompact_Icc.prod (isCompact_univ)
        have hne_prod : ((Icc a b) ×ˢ (univ : Set (SigmaManifold d n))).Nonempty :=
          ⟨(a, (θ, om)), ⟨le_rfl, hab.le⟩, trivial⟩
        obtain ⟨M, _, hM⟩ := hcpt_prod.exists_isMaxOn hne_prod hcont_r.norm.continuousOn
        have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
        have : IsFiniteMeasure μSig := ⟨lt_top_iff_ne_top.mpr hμSig_fin⟩
        have : IsFiniteMeasure ((volume.restrict (Ioo a b)).prod μSig) := inferInstance
        refine Integrable.of_bound hcont_r.aestronglyMeasurable
            (‖H M.2.1 M.2.2 M.1 *
              Complex.exp (Complex.I * (((2 : ℝ) ^ j * c_xy M.2.1 M.2.2 * M.1 : ℝ) : ℂ))‖) ?_
        rw [Measure.restrict_prod_eq_prod_univ]
        refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod MeasurableSet.univ) ?_
        rintro ⟨r, p⟩ ⟨hr, _⟩
        exact hM ⟨Ioo_subset_Icc_self hr, trivial⟩
      rw [MeasureTheory.integral_integral_swap h_prod_int]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ by
        have hnotin : r ∉ tsupport η := fun hm ↦ hr (hη_tsupp hm)
        simp [H, image_eq_zero_of_notMem_tsupport hnotin]
    rw [hcutoff_eq]
    have hpt_sig : ∀ p : SigmaManifold d n,
        ‖∫ r : ℝ, H p.1 p.2 r *
            Complex.exp (Complex.I * (((2 : ℝ) ^ j * c_xy p.1 p.2 * r : ℝ) : ℂ))‖ ≤
          max C_pos C_neg * (b - a) * max ((b / ε) ^ k_pos) ((b / ε) ^ k_neg) *
            max (τ₀ ^ (-(2 : ℤ))) 1 /
            ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|) * τ ^ (d + n + β.degree)) := by
      intro p
      by_cases h_zero : ∀ r ∈ Ioo a b, H p.1 p.2 r = 0
      · have h_all_zero : ∀ r : ℝ,
            H p.1 p.2 r * Complex.exp (Complex.I * (((2 : ℝ) ^ j * c_xy p.1 p.2 * r : ℝ) : ℂ)) =
              0 := by
          intro r
          by_cases hr : r ∈ Ioo a b
          · simp [h_zero r hr]
          · have hnotin : r ∉ tsupport η := fun hm ↦ hr (hη_tsupp hm)
            simp [H, image_eq_zero_of_notMem_tsupport hnotin]
        simp_rw [h_all_zero, integral_zero, norm_zero]
        exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (le_max_of_le_left hC_pos_nn) hba_nn)
          (le_max_of_le_left (pow_nonneg (div_nonneg (ha_pos.trans hab).le hε_pos.le) _)))
          (le_max_of_le_right zero_le_one))
          (mul_nonneg (zpow_nonneg (by norm_num) _) (pow_nonneg hτ_pos.le _))
      · push Not at h_zero
        obtain ⟨r₀, hr₀, hr₀_ne⟩ := h_zero
        have hF_r₀ : F (coneParam p.1 p.2 r₀) ≠ 0 := fun h0 ↦ by
          apply hr₀_ne; simp [H, h0]
        have hz₀_mem : coneParam p.1 p.2 r₀ ∈ ball zStar δ :=
          (hF_tsupp (subset_tsupport F hF_r₀)).1
        have hz₀_dist : ‖coneParam p.1 p.2 r₀ - zStar‖ < δ := by
          simpa [dist_eq_norm] using hz₀_mem
        have h_xy_le : |⟪X, fstX (coneParam p.1 p.2 r₀)⟫_ℝ -
            ⟪Y, sndY (coneParam p.1 p.2 r₀)⟫_ℝ| ≤ τ₀ * ε := by
          let z := coneParam p.1 p.2 r₀
          have hY_head : headCoord Y = -headCoord X := by linarith
          have halg : ⟪X, fstX z⟫_ℝ - ⟪Y, sndY z⟫_ℝ =
              headCoord X * upsilon0 z + ⟪tailCoords X, tailCoords (fstX z)⟫_ℝ -
                ⟪tailCoords Y, tailCoords (sndY z)⟫_ℝ := by
            rw [inner_eq_headCoord_add_tailCoords X (fstX z),
              inner_eq_headCoord_add_tailCoords Y (sndY z), hY_head, upsilon0_def]
            ring
          have hups_diff : upsilon0 z = upsilon0 (z - zStar) := by
            simp [upsilon0_def]; linarith [hzC1.2.2.1, upsilon0_def zStar]
          have htx_diff : tailCoords (fstX z) = tailCoords (fstX (z - zStar)) := by
            have hz_tx : tailCoords (fstX zStar) = 0 := norm_eq_zero.mp hzC1.2.2.2.1
            simp [hz_tx]
          have hty_diff : tailCoords (sndY z) = tailCoords (sndY (z - zStar)) := by
            have hz_ty : tailCoords (sndY zStar) = 0 := norm_eq_zero.mp hzC1.2.2.2.2
            simp [hz_ty]
          have hu_le : |upsilon0 (z - zStar)| ≤ 2 * δ := by
            have h1 : |headCoord (fstX (z - zStar))| ≤ ‖z - zStar‖ :=
              (abs_headCoord_le _).trans (norm_fstX_le _)
            have h2 : |headCoord (sndY (z - zStar))| ≤ ‖z - zStar‖ :=
              (abs_headCoord_le _).trans (norm_sndY_le _)
            rw [upsilon0_def]; exact (abs_add_le _ _).trans (by linarith)
          have htx_le : ‖tailCoords (fstX (z - zStar))‖ ≤ δ :=
            ((norm_tailCoords_le _).trans (norm_fstX_le _)).trans hz₀_dist.le
          have hty_le : ‖tailCoords (sndY (z - zStar))‖ ≤ δ :=
            ((norm_tailCoords_le _).trans (norm_sndY_le _)).trans hz₀_dist.le
          have hX_h : |headCoord X| ≤ R :=
            (abs_headCoord_le X).trans (by linarith [norm_nonneg Y])
          have hX_t : ‖tailCoords X‖ ≤ R :=
            (norm_tailCoords_le X).trans (by linarith [norm_nonneg Y])
          have hY_t : ‖tailCoords Y‖ ≤ R :=
            (norm_tailCoords_le Y).trans (by linarith [norm_nonneg X])
          have htri : |⟪X, fstX z⟫_ℝ - ⟪Y, sndY z⟫_ℝ| ≤
              |headCoord X| * |upsilon0 (z - zStar)| +
                ‖tailCoords X‖ * ‖tailCoords (fstX (z - zStar))‖ +
                ‖tailCoords Y‖ * ‖tailCoords (sndY (z - zStar))‖ := by
            rw [halg, hups_diff, htx_diff, hty_diff]
            calc |headCoord X * upsilon0 (z - zStar) +
                  ⟪tailCoords X, tailCoords (fstX (z - zStar))⟫_ℝ -
                  ⟪tailCoords Y, tailCoords (sndY (z - zStar))⟫_ℝ|
                ≤ |headCoord X * upsilon0 (z - zStar) +
                    ⟪tailCoords X, tailCoords (fstX (z - zStar))⟫_ℝ| +
                  |⟪tailCoords Y, tailCoords (sndY (z - zStar))⟫_ℝ| := abs_sub _ _
              _ ≤ |headCoord X * upsilon0 (z - zStar)| +
                    |⟪tailCoords X, tailCoords (fstX (z - zStar))⟫_ℝ| +
                  |⟪tailCoords Y, tailCoords (sndY (z - zStar))⟫_ℝ| := by
                  gcongr; exact abs_add_le _ _
              _ ≤ |headCoord X| * |upsilon0 (z - zStar)| +
                    ‖tailCoords X‖ * ‖tailCoords (fstX (z - zStar))‖ +
                    ‖tailCoords Y‖ * ‖tailCoords (sndY (z - zStar))‖ := by
                  rw [abs_mul]
                  gcongr
                  · exact abs_real_inner_le_norm _ _
                  · exact abs_real_inner_le_norm _ _
          have hR_le : |headCoord X| * |upsilon0 (z - zStar)| +
                ‖tailCoords X‖ * ‖tailCoords (fstX (z - zStar))‖ +
                ‖tailCoords Y‖ * ‖tailCoords (sndY (z - zStar))‖ ≤ 4 * max R 1 * δ := by
            calc |headCoord X| * |upsilon0 (z - zStar)| +
                  ‖tailCoords X‖ * ‖tailCoords (fstX (z - zStar))‖ +
                  ‖tailCoords Y‖ * ‖tailCoords (sndY (z - zStar))‖
                ≤ max R 1 * (2 * δ) + max R 1 * δ + max R 1 * δ := by
                  gcongr <;> exact le_trans (by assumption) (le_max_left R 1)
              _ = 4 * max R 1 * δ := by ring
          have hδ_xy : δ ≤ τ₀ * ε / (4 * max R 1) := (min_le_left _ _).trans (min_le_right _ _)
          have h_step : 4 * max R 1 * δ ≤ τ₀ * ε := by
            calc 4 * max R 1 * δ ≤ 4 * max R 1 * (τ₀ * ε / (4 * max R 1)) :=
                  mul_le_mul_of_nonneg_left hδ_xy (by positivity)
              _ = τ₀ * ε := by
                  have hm : 4 * max R 1 ≠ 0 := by positivity
                  field_simp [hm]
          exact htri.trans (hR_le.trans h_step)
        have hphi_ge : 2 * ε ≤ |phasePhi θ om (coneParam p.1 p.2 r₀)| := by
          let z := coneParam p.1 p.2 r₀
          have hstar_val : phasePhi θ om zStar =
              (headCoord θ.1 + headCoord om.1) * headCoord (fstX zStar) := by
            rw [phasePhi_def, inner_eq_headCoord_add_tailCoords θ.1 (fstX zStar),
              inner_eq_headCoord_add_tailCoords om.1 (sndY zStar), hη₀_eq,
              show tailCoords (fstX zStar) = 0 from norm_eq_zero.mp hzC1.2.2.2.1,
              show tailCoords (sndY zStar) = 0 from norm_eq_zero.mp hzC1.2.2.2.2,
              inner_zero_right, inner_zero_right, add_zero, add_zero]
            ring
          have hstar_abs : |phasePhi θ om zStar| = 4 * ε := by
            rw [hstar_val, abs_mul]; dsimp [ε]; ring
          have hdiff : |phasePhi θ om z - phasePhi θ om zStar| ≤ 2 * δ := by
            have heq : phasePhi θ om z - phasePhi θ om zStar = phasePhi θ om (z - zStar) := by
              simp [phasePhi_def, inner_sub_right]; ring
            rw [heq, phasePhi_def]
            calc |⟪θ.1, fstX (z - zStar)⟫_ℝ - ⟪om.1, sndY (z - zStar)⟫_ℝ|
                ≤ |⟪θ.1, fstX (z - zStar)⟫_ℝ| + |⟪om.1, sndY (z - zStar)⟫_ℝ| := abs_sub _ _
              _ ≤ ‖θ.1‖ * ‖fstX (z - zStar)‖ + ‖om.1‖ * ‖sndY (z - zStar)‖ :=
                  add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
              _ = ‖fstX (z - zStar)‖ + ‖sndY (z - zStar)‖ := by
                  rw [norm_eq_of_mem_sphere θ, norm_eq_of_mem_sphere om, one_mul, one_mul]
              _ ≤ 2 * ‖z - zStar‖ := by
                  linarith [norm_fstX_le (z - zStar), norm_sndY_le (z - zStar)]
              _ ≤ 2 * δ := by linarith [hz₀_dist]
          have hδ_ε : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
          have htri := abs_sub_abs_le_abs_sub (phasePhi θ om zStar) (phasePhi θ om z)
          rw [abs_sub_comm] at htri
          linarith
        have hP_ge : τ * ε ≤ r₀ * |c_xy p.1 p.2| := by
          have hr₀_pos : 0 < r₀ := lt_trans ha_pos hr₀.1
          let z := coneParam p.1 p.2 r₀
          let diffXY : ℝ := ⟪X, fstX z⟫_ℝ - ⟪Y, sndY z⟫_ℝ
          have h_eq : r₀ * c_xy p.1 p.2 = diffXY + τ * phasePhi θ om z := by
            simp only [diffXY, z, c_xy, phasePhi_def, fstX_coneParam, sndY_coneParam,
              inner_add_left, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
            ring
          have h1 : |r₀ * c_xy p.1 p.2| = r₀ * |c_xy p.1 p.2| := by
            rw [abs_mul, abs_of_pos hr₀_pos]
          have htri := abs_sub_abs_le_abs_sub (τ * phasePhi θ om z) (-diffXY)
          rw [sub_neg_eq_add, add_comm, ← h_eq, abs_neg, h1, abs_mul, abs_of_pos hτ_pos] at htri
          have hτ2ε : 2 * (τ * ε) ≤ τ * |phasePhi θ om z| := by nlinarith [hphi_ge]
          have hxy_τ : |diffXY| ≤ τ * ε := h_xy_le.trans (mul_le_mul_of_nonneg_right hτ hε_pos.le)
          linarith
        have hc_ge : τ * ε / b ≤ |c_xy p.1 p.2| := by
          have hb_pos : 0 < b := lt_trans ha_pos hab
          rw [div_le_iff₀ hb_pos]
          calc τ * ε ≤ r₀ * |c_xy p.1 p.2| := hP_ge
            _ ≤ b * |c_xy p.1 p.2| := mul_le_mul_of_nonneg_right hr₀.2.le (abs_nonneg _)
            _ = |c_xy p.1 p.2| * b := mul_comm _ _
        have hc_ne : c_xy p.1 p.2 ≠ 0 := by
          intro h0
          rw [h0, abs_zero] at hc_ge
          have hpos : 0 < τ * ε / b := div_pos (mul_pos hτ_pos hε_pos) (lt_trans ha_pos hab)
          linarith
        have hH_smooth : ContDiff ℝ ∞ (H p.1 p.2) := by
          have hL : ContDiff ℝ ∞ (fun s : ℝ ↦ coneParam p.1 p.2 s) := by
            have hL_eq : (fun s : ℝ ↦ coneParam p.1 p.2 s) =
                ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (mkXY p.1.1 p.2.1) :=
              funext fun s ↦ by simp [coneParam_def, mkXY_smul]
            rw [hL_eq]
            exact ContinuousLinearMap.contDiff _
          have hw₀ : ContDiff ℝ ∞ (fun s : ℝ ↦
              (η s : ℂ) * (((1 / 2 : ℝ) * s ^ (d + n - 1) : ℝ) : ℂ)) :=
            (Complex.ofRealCLM.contDiff.comp hη_smooth).mul
              (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_id.pow _)))
          exact (hw₀.mul (hF_smooth.comp hL)).mul (contDiff_dyadicAmp_coneParam v₀ hχ β j p.1 p.2)
        have hH_supp : tsupport (H p.1 p.2) ⊆ Ioo a b := by
          refine (closure_minimal (fun r hr ↦ subset_tsupport η ?_) (isClosed_tsupport η)).trans
            hη_tsupp
          intro h0; apply hr; simp [H, h0]
        let freq : ℝ := (2 : ℝ) ^ j * c_xy p.1 p.2
        have hfreq_ne : freq ≠ 0 := mul_ne_zero (by positivity) hc_ne
        let k : ℕ := if 0 ≤ j then k_pos else k_neg
        have hibp := integral_mul_cexp_ibp_iter hab.le hH_smooth hH_supp hfreq_ne k
        have hcompl_k : ∀ r ∉ Icc a b, iteratedDeriv k (H p.1 p.2) r *
            Complex.exp (Complex.I * ((freq * r : ℝ) : ℂ)) = 0 := by
          intro r hr
          have hnotin : r ∉ tsupport (H p.1 p.2) := fun hm ↦ hr (Ioo_subset_Icc_self (hH_supp hm))
          have hnotin_k : r ∉ tsupport (iteratedDeriv k (H p.1 p.2)) := fun hm ↦
            hnotin (tsupport_iteratedDeriv_subset k hm)
          simp [image_eq_zero_of_notMem_tsupport hnotin_k]
        have h_norm_int : ‖∫ r : ℝ, iteratedDeriv k (H p.1 p.2) r *
              Complex.exp (Complex.I * ((freq * r : ℝ) : ℂ))‖ ≤
            (max C_pos C_neg * (b - a)) * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_k]
          have hle : ‖∫ r in Icc a b, iteratedDeriv k (H p.1 p.2) r *
                Complex.exp (Complex.I * ((freq * r : ℝ) : ℂ))‖ ≤
              (max C_pos C_neg * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j)) *
                volume.real (Icc a b) := by
            refine norm_setIntegral_le_of_norm_le_const (by simp) fun r hr ↦ ?_
            · have hexp_norm : ‖Complex.exp (Complex.I * ((freq * r : ℝ) : ℂ))‖ = 1 := by
                rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
              rw [norm_mul, hexp_norm, mul_one]
              by_cases hj : 0 ≤ j
              · simp only [k, hj, ↓reduceIte]
                exact (hC_pos p.1 p.2 j r hr).trans
                  (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
              · simp only [k, hj, ↓reduceIte]
                exact (hC_neg p.1 p.2 j r hr).trans
                  (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          exact hle.trans_eq (by rw [Real.volume_real_Icc_of_le hab.le]; ring)
        have h_freq_inv : ‖(-(Complex.I * (freq : ℂ))⁻¹) ^ k‖ = |freq|⁻¹ ^ k := by
          rw [norm_pow, norm_neg, norm_inv, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
        have h_freq_inv_le : |freq|⁻¹ ^ k ≤
            max ((b / ε) ^ k_pos) ((b / ε) ^ k_neg) *
              (2 : ℝ) ^ (-(k : ℤ) * j) * τ ^ (-(k : ℤ)) := by
          have hfreq_ge : (2 : ℝ) ^ j * (τ * ε / b) ≤ |freq| := by
            dsimp [freq]; rw [abs_mul, abs_of_pos (by positivity)]
            exact mul_le_mul_of_nonneg_left hc_ge (by positivity)
          have hinv_le : |freq|⁻¹ ≤ (b / ε) * (2 : ℝ) ^ (-j) * τ⁻¹ := by
            have h1 : |freq|⁻¹ ≤ ((2 : ℝ) ^ j * (τ * ε / b))⁻¹ :=
              inv_anti₀ (mul_pos (by positivity) (div_pos (mul_pos hτ_pos hε_pos)
                (lt_trans ha_pos hab))) hfreq_ge
            refine h1.trans_eq ?_
            rw [zpow_neg]
            field_simp [hε_pos.ne', hτ_pos.ne', (lt_trans ha_pos hab).ne']
          calc |freq|⁻¹ ^ k ≤ ((b / ε) * (2 : ℝ) ^ (-j) * τ⁻¹) ^ k :=
                pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hinv_le k
            _ = (b / ε) ^ k * ((2 : ℝ) ^ (-j)) ^ k * (τ⁻¹) ^ k := by ring
            _ = (b / ε) ^ k * (2 : ℝ) ^ (-(k : ℤ) * j) * τ ^ (-(k : ℤ)) := by
                rw [← zpow_natCast ((2 : ℝ) ^ (-j)) k, ← zpow_mul (2 : ℝ) (-j) k,
                  ← zpow_neg_one τ, ← zpow_natCast (τ ^ (-1 : ℤ)) k, ← zpow_mul τ (-1) k,
                  show (-j) * (k : ℤ) = -(k : ℤ) * j by ring,
                  show (-1 : ℤ) * (k : ℤ) = -(k : ℤ) by ring]
            _ ≤ max ((b / ε) ^ k_pos) ((b / ε) ^ k_neg) *
                  (2 : ℝ) ^ (-(k : ℤ) * j) * τ ^ (-(k : ℤ)) := by
                gcongr
                by_cases hj : 0 ≤ j
                · simp only [k, hj, ↓reduceIte]
                  exact le_max_left _ _
                · simp only [k, hj, ↓reduceIte]
                  exact le_max_right _ _
        have h_zpow_eq : (2 : ℝ) ^ (-(k : ℤ) * j) * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) =
            ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|))⁻¹ := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_neg]
          congr 1
          by_cases hj : 0 ≤ j
          · simp only [k, hj, ↓reduceIte, k_pos, abs_of_nonneg hj]
            push_cast; ring
          · push Not at hj
            simp only [k, hj.not_ge, ↓reduceIte, k_neg, abs_of_neg hj]
            push_cast; ring
        have h_τ_le : τ ^ (-(k : ℤ)) ≤
            max (τ₀ ^ (-(2 : ℤ))) 1 / τ ^ (d + n + β.degree) := by
          by_cases hj : 0 ≤ j
          · simp only [k, hj, ↓reduceIte, k_pos]
            have h1 : τ ^ (-((d + n + 2 + β.degree : ℕ) : ℤ)) =
                τ ^ (-(2 : ℤ)) / τ ^ (d + n + β.degree) := by
              rw [← zpow_natCast τ (d + n + β.degree), ← zpow_sub₀ hτ_pos.ne']
              congr 1; push_cast; ring
            have h2 : τ ^ (-(2 : ℤ)) ≤ τ₀ ^ (-(2 : ℤ)) := by
              rw [zpow_neg, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
                zpow_natCast, zpow_natCast]
              exact inv_anti₀ (pow_pos hτ₀ 2) (pow_le_pow_left₀ hτ₀.le hτ 2)
            rw [h1]
            exact div_le_div_of_nonneg_right (h2.trans (le_max_left _ _)) (by positivity)
          · simp only [k, hj, ↓reduceIte, k_neg]
            rw [zpow_neg, zpow_natCast, ← one_div]
            exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
        have h_int_eq :
            ∫ r : ℝ, H p.1 p.2 r *
                Complex.exp (Complex.I * (((2 : ℝ) ^ j * c_xy p.1 p.2 * r : ℝ) : ℂ)) =
              (-(Complex.I * (freq : ℂ))⁻¹) ^ k *
                ∫ r : ℝ, iteratedDeriv k (H p.1 p.2) r *
                  Complex.exp (Complex.I * ((freq * r : ℝ) : ℂ)) := hibp
        rw [h_int_eq, norm_mul, h_freq_inv]
        calc |freq|⁻¹ ^ k * ‖∫ r : ℝ, iteratedDeriv k (H p.1 p.2) r *
                Complex.exp (Complex.I * ((freq * r : ℝ) : ℂ))‖
            ≤ (max ((b / ε) ^ k_pos) ((b / ε) ^ k_neg) *
                  (2 : ℝ) ^ (-(k : ℤ) * j) * τ ^ (-(k : ℤ))) *
                ((max C_pos C_neg * (b - a)) *
                  (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j)) :=
              mul_le_mul h_freq_inv_le h_norm_int (norm_nonneg _)
                (mul_nonneg (mul_nonneg
                  (le_max_of_le_left (pow_nonneg (div_nonneg (ha_pos.trans hab).le hε_pos.le) _))
                  (zpow_nonneg (by norm_num) _)) (zpow_nonneg hτ_pos.le _))
          _ = (max C_pos C_neg * (b - a) * max ((b / ε) ^ k_pos) ((b / ε) ^ k_neg)) *
                ((2 : ℝ) ^ (-(k : ℤ) * j) * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j)) *
                τ ^ (-(k : ℤ)) := by ring
          _ ≤ (max C_pos C_neg * (b - a) * max ((b / ε) ^ k_pos) ((b / ε) ^ k_neg)) *
                ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|))⁻¹ *
                (max (τ₀ ^ (-(2 : ℤ))) 1 / τ ^ (d + n + β.degree)) := by
              rw [h_zpow_eq]
              exact mul_le_mul_of_nonneg_left h_τ_le (mul_nonneg (mul_nonneg (mul_nonneg
                (le_max_of_le_left hC_pos_nn) hba_nn)
                (le_max_of_le_left (pow_nonneg (div_nonneg (ha_pos.trans hab).le hε_pos.le) _)))
                (inv_nonneg.mpr (zpow_nonneg zero_le_two _)))
          _ = max C_pos C_neg * (b - a) * max ((b / ε) ^ k_pos) ((b / ε) ^ k_neg) *
                max (τ₀ ^ (-(2 : ℤ))) 1 /
                ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|) * τ ^ (d + n + β.degree)) := by
              ring
    have : IsFiniteMeasure μSig := ⟨lt_top_iff_ne_top.mpr hμSig_fin⟩
    let B_sig : ℝ := max C_pos C_neg * (b - a) * max ((b / ε) ^ k_pos) ((b / ε) ^ k_neg) *
      max (τ₀ ^ (-(2 : ℤ))) 1 /
      ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j + |j|) * τ ^ (d + n + β.degree))
    refine (norm_integral_le_of_norm_le_const (μ := μSig) (C := B_sig)
      (Eventually.of_forall hpt_sig)).trans_eq ?_
    rw [Measure.real_def]
    dsimp [B_sig, C_rad, μSig_mass]
    ring

end Papers.arxiv_2605_05839

end
