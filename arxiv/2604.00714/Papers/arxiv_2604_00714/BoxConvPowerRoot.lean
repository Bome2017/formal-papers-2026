module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00714.SimplexLaplaceVanishing

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convolution-Power Root Uniqueness on Bounded Hyper-Rectangles

Formalization of even-power convolution-root sign uniqueness on the unit simplex
(`ae_eq_pm_on_simplex_of_boxConvPow0_eq`) and full-box dyadic convolution-power root uniqueness
(`ae_eq_of_boxConv_pow_eq_rlKernel_two_pow`) on `openBox 0 T` for *Characterizations of fractional
operators via integral transforms* (`arXiv:2604.00714`) by Daniel Cao Labora and Marc Jornet,
proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2604_00714

/-- Even-power convolution-root sign uniqueness on the unit simplex
$\{s \in (0, T) \mid \sum_j s_j / T_j < 1\}$. -/
theorem ae_eq_pm_on_simplex_of_boxConvPow0_eq {n : ℕ} (hn : 1 ≤ n) {T : Fin n → ℝ}
    (hT : ∀ j, 0 < T j) {D : ℕ} (hD : 1 ≤ D) (hDeven : Even D) {α : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) {f : (Fin n → ℝ) → ℝ} (hf : IntegrableOn f (openBox 0 T) volume)
    (hpow_eq : boxConvPow0 f D =ᵐ[volume.restrict (openBox 0 T)] multidimRLKernel ((D : ℝ) • α)) :
    f =ᵐ[volume.restrict (openBox 0 T ∩ {s | ∑ j : Fin n, s j / T j < 1})] multidimRLKernel α ∨
      f =ᵐ[volume.restrict (openBox 0 T ∩ {s | ∑ j : Fin n, s j / T j < 1})]
        -multidimRLKernel α := by
  let g : (Fin n → ℝ) → ℝ := multidimRLKernel α
  have hg_int : IntegrableOn g (openBox 0 T) volume := integrableOn_multidimRLKernel hα
  let f₀ : (Fin n → ℝ) → ℝ := (openBox 0 T).indicator f
  let g₀ : (Fin n → ℝ) → ℝ := (openBox 0 T).indicator g
  have hpow_g : boxConvPow0 g D =ᵐ[volume.restrict (openBox 0 T)]
      multidimRLKernel ((D : ℝ) • α) := by
    filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T)] with t ht
    exact boxConvPow0_rlKernel hα hD fun i ↦ (mem_openBox_iff.mp ht i).1
  have hdiff_zero : boxConvPow0 f₀ D - boxConvPow0 g₀ D =ᵐ[volume.restrict (openBox 0 T)] 0 := by
    filter_upwards [boxConvPow0_indicator_ae_eq (T := T) (K := f) hD,
      boxConvPow0_indicator_ae_eq (T := T) (K := g) hD, hpow_eq, hpow_g] with t h1 h2 h3 h4
    simp only [Pi.sub_apply, Pi.zero_apply]; linarith
  have hdiff_int : Integrable (boxConvPow0 f₀ D - boxConvPow0 g₀ D)
      (volume.restrict (posOrthant n)) := by
    have h1 := integrableOn_boxConvPow0 (T := (D : ℝ) • T)
      ((integrable_indicator_iff (measurableSet_openBox 0 T)).mpr hf).integrableOn hD
    have h2 := integrableOn_boxConvPow0 (T := (D : ℝ) • T)
      ((integrable_indicator_iff (measurableSet_openBox 0 T)).mpr hg_int).integrableOn hD
    rw [funext (boxConvPow0_indicator_supported f hD),
      funext (boxConvPow0_indicator_supported g hD)]
    exact (((integrable_indicator_iff (measurableSet_openBox 0 ((D : ℝ) • T))).mpr h1).sub
      ((integrable_indicator_iff (measurableSet_openBox 0 ((D : ℝ) • T))).mpr h2)).restrict
  let g_damp : (Fin n → ℝ) → ℝ := fun s ↦
    Real.exp (- ∑ j : Fin n, (1 / (2 * T j)) * s j) * (g₀ s - g s)
  have hg_damp_int : Integrable g_damp (volume.restrict (posOrthant n)) := by
    have h1 := orthantLaplaceIntegrableAt_indicator_openBox (x := fun j ↦ 1 / (2 * T j)) hg_int
      (fun j ↦ one_div_nonneg.mpr (by linarith [hT j]))
    have h2 := orthantLaplaceIntegrableAt_multidimRLKernel (x := fun j ↦ 1 / (2 * T j)) hα
      (fun j ↦ one_div_pos.mpr (by linarith [hT j]))
    rw [orthantLaplaceIntegrableAt_iff] at h1 h2
    exact (h1.sub h2).congr (Eventually.of_forall fun s ↦ by dsimp [g_damp, g]; ring)
  have hg_damp_zero : g_damp =ᵐ[volume.restrict (openBox 0 T)] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T)] with t ht
    simp [g_damp, g₀, indicator_of_mem ht]
  let Mα : ℕ := ∑ j : Fin n, ⌈α j⌉₊
  let Kx : (Fin n → ℝ) → ℝ := fun x₀ ↦ ∏ j : Fin n, max ((x₀ j + 1 / T j) ^ ⌈α j⌉₊) 1
  have hKx_pos : ∀ x₀ ∈ posOrthant n, 0 < Kx x₀ := fun _ _ ↦
    Finset.prod_pos fun _ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hLg_inv : ∀ x₀ ∈ posOrthant n, ∀ lam ≥ (1 : ℝ),
      (orthantLaplace g (fun j ↦ x₀ j + lam / T j))⁻¹ ≤ Kx x₀ * lam ^ Mα := by
    intro x₀ hx₀ lam hlam
    have hx_pos : ∀ j, 0 < x₀ j + lam / T j := fun j ↦
      add_pos (mem_posOrthant_iff.mp hx₀ j) (div_pos (zero_lt_one.trans_le hlam) (hT j))
    rw [orthantLaplace_multidimRLKernel hα hx_pos, ← Finset.prod_inv_distrib]
    have hprod_le : (∏ j : Fin n, ((x₀ j + lam / T j) ^ (-α j))⁻¹) ≤
        ∏ j : Fin n, max ((x₀ j + 1 / T j) ^ ⌈α j⌉₊) 1 * lam ^ ⌈α j⌉₊ := by
      refine Finset.induction_on Finset.univ (by simp) fun j s hj ih ↦ ?_
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      refine mul_le_mul ?_ ih
        (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (hx_pos _).le _))
        (zero_le_one.trans (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ hlam)))
      rw [← Real.rpow_neg (hx_pos j).le, neg_neg]
      rcases le_or_gt 1 (x₀ j + lam / T j) with hge1 | hlt1
      · have h1 := (Real.rpow_le_rpow_of_exponent_le hge1 (Nat.le_ceil (α j))).trans_eq
          (Real.rpow_natCast _ _)
        have h2 : x₀ j + lam / T j ≤ (x₀ j + 1 / T j) * lam := by
          have := le_mul_of_one_le_right (mem_posOrthant_iff.mp hx₀ j).le hlam
          have : lam / T j = (1 / T j) * lam := by ring
          nlinarith
        exact h1.trans (((pow_le_pow_left₀ (hx_pos j).le h2 _).trans_eq (mul_pow _ _ _)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (zero_le_one.trans hlam) _)))
      · exact (Real.rpow_le_one (hx_pos j).le hlt1.le (hα j).le).trans
          (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ hlam))
    exact hprod_le.trans_eq (by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum])
  let Cg : ℝ := Real.exp (1 / 2) * ∫ s in posOrthant n, |g_damp s|
  let CH : ℝ := ∫ s in posOrthant n, |boxConvPow0 f₀ D s - boxConvPow0 g₀ D s|
  have hCg_nn : 0 ≤ Cg := mul_nonneg (Real.exp_pos _).le
    (setIntegral_nonneg (measurableSet_posOrthant n) fun _ _ ↦ abs_nonneg _)
  have hCH_nn : 0 ≤ CH := setIntegral_nonneg (measurableSet_posOrthant n) fun _ _ ↦ abs_nonneg _
  have hlap_gdiff : ∀ x₀ ∈ posOrthant n, ∀ lam ≥ (1 : ℝ),
      |orthantLaplace (g₀ - g) (fun j ↦ x₀ j + lam / T j)| ≤ Cg * Real.exp (-lam) := by
    intro x₀ hx₀ lam hlam
    have hlam' : 0 < lam - 1 / 2 := by linarith
    have heq_lap : orthantLaplace (g₀ - g) (fun j ↦ x₀ j + lam / T j) =
        orthantLaplace g_damp (fun j ↦ x₀ j + (lam - 1 / 2) / T j) := by
      rw [orthantLaplace_apply, orthantLaplace_apply]
      refine setIntegral_congr_fun (measurableSet_posOrthant n) fun s _ ↦ ?_
      dsimp [g_damp]; rw [← mul_assoc, ← Real.exp_add]; congr 2
      rw [← neg_add]; congr 1; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hTj : T j ≠ 0 := (hT j).ne'; field_simp [hTj]; ring
    rw [heq_lap]
    calc |orthantLaplace g_damp (fun j ↦ x₀ j + (lam - 1 / 2) / T j)|
        ≤ (∫ s in posOrthant n, |g_damp s|) * Real.exp (-(lam - 1 / 2)) :=
          norm_orthantLaplace_le_exp_of_eq_zero_openBox hT hg_damp_int hg_damp_zero
            (fun j ↦ (mem_posOrthant_iff.mp hx₀ j).le) hlam'
      _ = Cg * Real.exp (-lam) := by
          dsimp [Cg]; rw [show -(lam - 1 / 2) = 1 / 2 + (-lam) by ring, Real.exp_add]; ring
  let r_fn : (Fin n → ℝ) → ℝ → ℝ := fun x₀ lam ↦
    orthantLaplace f₀ (fun j ↦ x₀ j + lam / T j) / orthantLaplace g (fun j ↦ x₀ j + lam / T j)
  let Cbox : (Fin n → ℝ) → ℝ := fun b ↦
    let Kb := Kx b; let Bb := 1 + Cg * Kb * (Mα.factorial : ℝ)
    CH * Kb ^ D + (D : ℝ) * Bb ^ (D - 1) * Cg * Kb + 1
  have hr_unif : ∀ {b x₀ : Fin n → ℝ}, x₀ ∈ posOrthant n → (∀ j, x₀ j ≤ b j) →
      ∀ lam ≥ (1 : ℝ), |r_fn x₀ lam ^ D - 1| ≤ Cbox b * lam ^ (D * Mα) * Real.exp (-lam) := by
    intro b x₀ hx₀ hxb lam hlam
    have hb_pos : b ∈ posOrthant n := mem_posOrthant_iff.mpr fun j ↦
      lt_of_lt_of_le (mem_posOrthant_iff.mp hx₀ j) (hxb j)
    have hKx_le : Kx x₀ ≤ Kx b := by
      dsimp [Kx]; gcongr with j _
      · exact add_nonneg (mem_posOrthant_iff.mp hx₀ j).le (one_div_nonneg.mpr (hT j).le)
      · exact hxb j
    have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
    have hx_pos : ∀ j, 0 < x₀ j + lam / T j := fun j ↦
      add_pos (mem_posOrthant_iff.mp hx₀ j) (div_pos hlam_pos (hT j))
    have hLg_pos : 0 < orthantLaplace g (fun j ↦ x₀ j + lam / T j) := by
      rw [orthantLaplace_multidimRLKernel hα hx_pos]
      exact Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hx_pos j) _
    let rg : ℝ := orthantLaplace g₀ (fun j ↦ x₀ j + lam / T j) /
      orthantLaplace g (fun j ↦ x₀ j + lam / T j)
    let Bb : ℝ := 1 + Cg * Kx b * (Mα.factorial : ℝ)
    have hBb_ge1 : 1 ≤ Bb := by
      have hK_nn : 0 ≤ Kx b := (hKx_pos b hb_pos).le
      have hF_nn : (0 : ℝ) ≤ Mα.factorial := Nat.cast_nonneg _
      dsimp [Bb]; linarith [mul_nonneg (mul_nonneg hCg_nn hK_nn) hF_nn]
    have hrg1 : |rg - 1| ≤ Cg * Kx b * lam ^ Mα * Real.exp (-lam) := by
      have hrg_sub : rg - 1 = orthantLaplace (g₀ - g) (fun j ↦ x₀ j + lam / T j) /
          orthantLaplace g (fun j ↦ x₀ j + lam / T j) := by
        dsimp only [rg]
        rw [div_sub_one hLg_pos.ne', orthantLaplace_apply, orthantLaplace_apply,
          orthantLaplace_apply,
          ← integral_sub
            (orthantLaplaceIntegrableAt_iff.mp
              (orthantLaplaceIntegrableAt_indicator_openBox hg_int (fun j ↦ (hx_pos j).le)))
            (orthantLaplaceIntegrableAt_iff.mp
              (orthantLaplaceIntegrableAt_multidimRLKernel hα hx_pos))]
        congr 1; refine setIntegral_congr_fun (measurableSet_posOrthant n) fun s _ ↦ ?_
        dsimp only [g_damp, g]; simp only [Pi.sub_apply]; ring
      rw [hrg_sub, abs_div, abs_of_pos hLg_pos, div_eq_mul_inv]
      exact ((mul_le_mul (hlap_gdiff x₀ hx₀ lam hlam)
        ((hLg_inv x₀ hx₀ lam hlam).trans
          (mul_le_mul_of_nonneg_right hKx_le (pow_nonneg hlam_pos.le _)))
        (inv_nonneg.mpr hLg_pos.le) (mul_nonneg hCg_nn (Real.exp_pos _).le))).trans_eq (by ring)
    have hrg_le : |rg| ≤ Bb := by
      have hfact : lam ^ Mα * Real.exp (-lam) ≤ (Mα.factorial : ℝ) := by
        have hterm := (Finset.single_le_sum (fun k _ ↦ div_nonneg (pow_nonneg hlam_pos.le k)
          (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self Mα))).trans
          (Real.sum_le_exp_of_nonneg hlam_pos.le (Mα + 1))
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos Mα))] at hterm; rw [Real.exp_neg]
        calc lam ^ Mα * (Real.exp lam)⁻¹ ≤ (Real.exp lam * (Mα.factorial : ℝ)) * (Real.exp lam)⁻¹ :=
              mul_le_mul_of_nonneg_right hterm (inv_nonneg.mpr (Real.exp_pos _).le)
          _ = (Mα.factorial : ℝ) := by field_simp [(Real.exp_pos lam).ne']
      have h1 : |rg| ≤ |rg - 1| + 1 := by
        simpa only [sub_add_cancel, abs_one] using abs_add_le (rg - 1) 1
      dsimp [Bb]; nlinarith [mul_nonneg hCg_nn (hKx_pos b hb_pos).le]
    have hrgD : |rg ^ D - 1| ≤ (D : ℝ) * Bb ^ (D - 1) * |rg - 1| := by
      rw [show rg ^ D - 1 = (rg - 1) * ∑ k ∈ Finset.range D, rg ^ k by
        rw [mul_comm]; simpa using (geom_sum₂_mul rg (1 : ℝ) D).symm, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |∑ k ∈ Finset.range D, rg ^ k|
          ≤ ∑ k ∈ Finset.range D, |rg ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range D, Bb ^ (D - 1) := Finset.sum_le_sum fun k hk ↦ by
            rw [abs_pow]
            exact (pow_le_pow_left₀ (abs_nonneg _) hrg_le k).trans
              (pow_le_pow_right₀ hBb_ge1 (Nat.le_pred_of_lt (Finset.mem_range.mp hk)))
        _ = (D : ℝ) * Bb ^ (D - 1) := by simp
    have hrD_rgD : |r_fn x₀ lam ^ D - rg ^ D| ≤
        CH * (Kx b) ^ D * lam ^ (D * Mα) * Real.exp (-lam) := by
      have h1 : OrthantLaplaceIntegrableAt (boxConvPow0 f₀ D) (fun j ↦ x₀ j + lam / T j) := by
        dsimp [f₀]; rw [funext (boxConvPow0_indicator_supported _ hD)]
        exact orthantLaplaceIntegrableAt_indicator_openBox (integrableOn_boxConvPow0
          ((integrable_indicator_iff (measurableSet_openBox 0 T)).mpr hf).integrableOn hD)
          (fun j ↦ (hx_pos j).le)
      have h2 : OrthantLaplaceIntegrableAt (boxConvPow0 g₀ D) (fun j ↦ x₀ j + lam / T j) := by
        dsimp [g₀]; rw [funext (boxConvPow0_indicator_supported _ hD)]
        exact orthantLaplaceIntegrableAt_indicator_openBox (integrableOn_boxConvPow0
          ((integrable_indicator_iff (measurableSet_openBox 0 T)).mpr hg_int).integrableOn hD)
          (fun j ↦ (hx_pos j).le)
      have hr_sub : r_fn x₀ lam ^ D - rg ^ D =
          orthantLaplace (boxConvPow0 f₀ D - boxConvPow0 g₀ D) (fun j ↦ x₀ j + lam / T j) /
          (orthantLaplace g (fun j ↦ x₀ j + lam / T j)) ^ D := by
        rw [orthantLaplace_sub h1 h2,
          orthantLaplace_boxConvPow0_indicator hf hx_pos hD,
          orthantLaplace_boxConvPow0_indicator hg_int hx_pos hD]
        dsimp [r_fn, rg]; rw [div_pow, div_pow, sub_div]
      rw [hr_sub, abs_div, abs_of_pos (pow_pos hLg_pos D), div_eq_mul_inv, ← inv_pow]
      have hinvD : ((orthantLaplace g (fun j ↦ x₀ j + lam / T j))⁻¹) ^ D ≤
          (Kx b) ^ D * lam ^ (D * Mα) :=
        (pow_le_pow_left₀ (inv_nonneg.mpr hLg_pos.le) ((hLg_inv x₀ hx₀ lam hlam).trans
          (mul_le_mul_of_nonneg_right hKx_le (pow_nonneg hlam_pos.le _))) D).trans_eq
          (by rw [mul_pow, ← pow_mul, mul_comm Mα D])
      exact (mul_le_mul (norm_orthantLaplace_le_exp_of_eq_zero_openBox hT hdiff_int hdiff_zero
        (fun j ↦ (mem_posOrthant_iff.mp hx₀ j).le) hlam_pos) hinvD
        (pow_nonneg (inv_nonneg.mpr hLg_pos.le) D) (mul_nonneg hCH_nn (Real.exp_pos _).le)).trans_eq
        (by dsimp [CH]; ring)
    have hlam_pow_le : lam ^ Mα ≤ lam ^ (D * Mα) :=
      pow_le_pow_right₀ hlam (Nat.le_mul_of_pos_left Mα (by omega))
    have htri := abs_add_le (r_fn x₀ lam ^ D - rg ^ D) (rg ^ D - 1)
    rw [sub_add_sub_cancel] at htri
    have hmid : (D : ℝ) * Bb ^ (D - 1) * (Cg * Kx b * lam ^ Mα * Real.exp (-lam)) ≤
        (D : ℝ) * Bb ^ (D - 1) * (Cg * Kx b * lam ^ (D * Mα) * Real.exp (-lam)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlam_pow_le (mul_nonneg hCg_nn (hKx_pos b hb_pos).le))
        (Real.exp_pos _).le) (by positivity)
    calc |r_fn x₀ lam ^ D - 1|
        ≤ |r_fn x₀ lam ^ D - rg ^ D| + |rg ^ D - 1| := htri
      _ ≤ CH * Kx b ^ D * lam ^ (D * Mα) * Real.exp (-lam) +
            (D : ℝ) * Bb ^ (D - 1) * (Cg * Kx b * lam ^ (D * Mα) * Real.exp (-lam)) :=
          add_le_add hrD_rgD
            (hrgD.trans ((mul_le_mul_of_nonneg_left hrg1 (by positivity)).trans hmid))
      _ ≤ Cbox b * lam ^ (D * Mα) * Real.exp (-lam) := by
          dsimp [Cbox, Bb]
          have hnonneg : 0 ≤ lam ^ (D * Mα) * Real.exp (-lam) := by positivity
          have hdiff_eq : (CH * Kx b ^ D +
              (D : ℝ) * (1 + Cg * Kx b * (Mα.factorial : ℝ)) ^ (D - 1) *
              Cg * Kx b + 1) * lam ^ (D * Mα) * Real.exp (-lam) -
              (CH * Kx b ^ D * lam ^ (D * Mα) * Real.exp (-lam) +
               (D : ℝ) * (1 + Cg * Kx b * (Mα.factorial : ℝ)) ^ (D - 1) *
                 (Cg * Kx b * lam ^ (D * Mα) * Real.exp (-lam))) =
              lam ^ (D * Mα) * Real.exp (-lam) := by ring
          linarith only [hdiff_eq, hnonneg]
  have abs_pm_of_pow_lt : ∀ {r : ℝ}, |r - 1| ≤ |r ^ D - 1| ∨ |r + 1| ≤ |r ^ D - 1| := by
    have hnonneg : ∀ {s : ℝ}, 0 ≤ s → |s - 1| ≤ |s ^ D - 1| := fun {s} hs ↦ by
      have hfac : s ^ D - 1 = (s - 1) * ∑ k ∈ Finset.range D, s ^ k := by
        rw [mul_comm]; simpa using (geom_sum₂_mul s (1 : ℝ) D).symm
      have hge1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range D, s ^ k :=
        (pow_zero s).symm.trans_le (Finset.single_le_sum
          (fun k _ ↦ pow_nonneg hs k) (Finset.mem_range.mpr (by omega)))
      rw [hfac, abs_mul, abs_of_nonneg (zero_le_one.trans hge1)]
      exact le_mul_of_one_le_right (abs_nonneg _) hge1
    intro r; rcases le_or_gt 0 r with hr | hr
    · exact Or.inl (hnonneg hr)
    · obtain ⟨m, rfl⟩ := hDeven
      have hev : r ^ (m + m) = (-r) ^ (m + m) := by rw [← two_mul, pow_mul, ← neg_sq r, ← pow_mul]
      rw [hev, show r + 1 = -((-r) - 1) by ring, abs_neg]
      exact Or.inr (hnonneg (neg_nonneg.mpr hr.le))
  let xbase : Fin n → ℝ := fun _ ↦ 1
  have hxbase_pos : xbase ∈ posOrthant n := mem_posOrthant_iff.mpr fun _ ↦ zero_lt_one
  have htend_base : Tendsto (fun lam : ℝ ↦ Cbox xbase * (lam ^ (D * Mα) * Real.exp (-lam)))
      atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (D * Mα)).const_mul (Cbox xbase)
  obtain ⟨Λ₁, hΛ₁⟩ := eventually_atTop.mp
    (htend_base.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let Λ_base : ℝ := max Λ₁ 1
  have hΛb_ge1 : 1 ≤ Λ_base := le_max_right _ _
  have hbase_pow : ∀ lam ≥ Λ_base, |r_fn xbase lam ^ D - 1| < 1 / 2 := fun lam hlam ↦ by
    have := hr_unif hxbase_pos (fun _ ↦ le_rfl) lam (hΛb_ge1.trans hlam)
    have := hΛ₁ lam ((le_max_left _ _).trans hlam); linarith
  let σ₀ : ℝ := if |r_fn xbase Λ_base - 1| ≤ |r_fn xbase Λ_base ^ D - 1| then 1 else -1
  have hσ₀_sign : σ₀ = 1 ∨ σ₀ = -1 := by dsimp [σ₀]; split_ifs <;> simp
  have hbase_half : ∀ lam ≥ Λ_base, |r_fn xbase lam - σ₀| < 1 / 2 := by
    intro lam hlam
    have hch := abs_pm_of_pow_lt (r := r_fn xbase lam)
    have hsub_ic : ContinuousOn (r_fn xbase) (Icc Λ_base lam) :=
      continuousOn_ray_orthantLaplace_ratio hT
        ((integrable_indicator_iff (measurableSet_openBox 0 T)).mpr hf).restrict hα
        continuousOn_const (fun _ _ ↦ hxbase_pos) continuousOn_id
        fun _ ht ↦ zero_lt_one.trans_le (hΛb_ge1.trans ht.1)
    have hbd := hbase_pow lam hlam
    dsimp [σ₀]; split_ifs with h0
    · refine (hch.resolve_right fun hneg ↦ ?_).trans_lt hbd
      have := abs_sub_one_of_iv_avoid_zero hD hlam hsub_ic (fun t ht ↦ hbase_pow t ht.1)
        (Or.inl rfl) (Or.inr rfl) (h0.trans_lt (hbase_pow Λ_base le_rfl))
        (by simpa [sub_neg_eq_add] using hneg.trans_lt hbd)
      norm_num at this
    · have hch' : |r_fn xbase lam - 1| ≤ |r_fn xbase lam ^ D - 1| ∨
          |r_fn xbase lam - (-1)| ≤ |r_fn xbase lam ^ D - 1| := by
        simpa [sub_neg_eq_add] using hch
      refine (hch'.resolve_left fun hpos ↦ ?_).trans_lt hbd
      have := abs_sub_one_of_iv_avoid_zero hD hlam hsub_ic (fun t ht ↦ hbase_pow t ht.1)
        (Or.inr rfl) (Or.inl rfl)
        (by simpa [sub_neg_eq_add] using ((abs_pm_of_pow_lt (r := r_fn xbase Λ_base)).resolve_left
          h0).trans_lt (hbase_pow Λ_base le_rfl))
        (hpos.trans_lt hbd)
      norm_num at this
  have h_sim_zero := ae_eq_zero_of_ray_laplace_poly_exp_decay hn hT
    (hf.sub (hg_int.smul σ₀)) fun x₀ hx₀ ↦ by
      let b : Fin n → ℝ := fun j ↦ max 1 (x₀ j)
      have htend_b : Tendsto (fun lam : ℝ ↦ Cbox b * (lam ^ (D * Mα) * Real.exp (-lam)))
          atTop (𝓝 0) := by
        simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (D * Mα)).const_mul (Cbox b)
      obtain ⟨Λ_s, hΛ_s⟩ := eventually_atTop.mp
        (htend_b.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
      let Λ₀ : ℝ := max Λ_base (max Λ_s 1)
      have hΛ₀1 : 1 ≤ Λ₀ := (le_max_right _ _).trans (le_max_right _ _)
      have hσ₀_x₀ : ∀ lam ≥ Λ₀,
          |r_fn x₀ lam - σ₀| ≤ Cbox x₀ * lam ^ (D * Mα) * Real.exp (-lam) := by
        intro lam hlam
        have hlam1 : 1 ≤ lam := hΛ₀1.trans hlam
        have hlam_s : Λ_s ≤ lam := ((le_max_left _ _).trans (le_max_right _ _)).trans hlam
        have hlam_b : Λ_base ≤ lam := (le_max_left _ _).trans hlam
        have hΛ_s_bd : Cbox b * lam ^ (D * Mα) * Real.exp (-lam) < 1 / 2 := by
          have h := hΛ_s lam hlam_s
          linarith [show Cbox b * (lam ^ (D * Mα) * Real.exp (-lam)) =
            Cbox b * lam ^ (D * Mα) * Real.exp (-lam) by ring]
        let σx : ℝ := if |r_fn x₀ lam - 1| ≤ |r_fn x₀ lam ^ D - 1| then 1 else -1
        have hσx_sign : σx = 1 ∨ σx = -1 := by dsimp [σx]; split_ifs <;> simp
        have hσx_bd : |r_fn x₀ lam - σx| ≤ Cbox x₀ * lam ^ (D * Mα) * Real.exp (-lam) := by
          have hch : |r_fn x₀ lam - 1| ≤ |r_fn x₀ lam ^ D - 1| ∨
              |r_fn x₀ lam - -1| ≤ |r_fn x₀ lam ^ D - 1| := by
            simpa [sub_neg_eq_add] using abs_pm_of_pow_lt (r := r_fn x₀ lam)
          refine le_trans ?_ (hr_unif hx₀ (fun _ ↦ le_rfl) lam hlam1)
          dsimp [σx]; split_ifs with h0
          · exact h0
          · exact hch.resolve_left h0
        have hσ_eq : σ₀ = σx := by
          let y : ℝ → Fin n → ℝ := fun s j ↦ (1 - s) * 1 + s * x₀ j
          have hy_pos : ∀ s ∈ Icc (0 : ℝ) 1, y s ∈ posOrthant n := fun s hs ↦
            mem_posOrthant_iff.mpr fun j ↦ lt_of_lt_of_le
              (lt_min zero_lt_one (mem_posOrthant_iff.mp hx₀ j))
              (by dsimp [y]; nlinarith [min_le_left (1 : ℝ) (x₀ j), min_le_right (1 : ℝ) (x₀ j),
                hs.1, hs.2])
          have hy_le_b : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, y s j ≤ b j := fun s hs j ↦ by
            dsimp [y, b]; nlinarith [le_max_left (1 : ℝ) (x₀ j), le_max_right (1 : ℝ) (x₀ j),
              hs.1, hs.2]
          have hCbox_le : Cbox x₀ ≤ Cbox b := by
            have hKx_xb : Kx x₀ ≤ Kx b := by
              dsimp [Kx, b]; gcongr with j _
              · exact add_nonneg (mem_posOrthant_iff.mp hx₀ j).le (one_div_nonneg.mpr (hT j).le)
              · exact le_max_right 1 (x₀ j)
            have hK0_nn : 0 ≤ Kx x₀ := (hKx_pos x₀ hx₀).le
            dsimp [Cbox]; gcongr
          exact abs_sub_one_of_iv_avoid_zero hD zero_le_one
            (continuousOn_ray_orthantLaplace_ratio hT
              ((integrable_indicator_iff (measurableSet_openBox 0 T)).mpr hf).restrict hα
              (continuous_pi fun j ↦ ((continuous_const.sub continuous_id).mul continuous_const).add
                (continuous_id.mul continuous_const)).continuousOn
              hy_pos continuousOn_const fun _ _ ↦ zero_lt_one.trans_le hlam1)
            (fun s hs ↦ (hr_unif (hy_pos s hs) (hy_le_b s hs) lam hlam1).trans_lt hΛ_s_bd)
            hσ₀_sign hσx_sign
            (by have h1 := hbase_half lam hlam_b; dsimp [r_fn, xbase, g] at h1; simpa using h1)
            (by
              have hxb_lt : Cbox x₀ * lam ^ (D * Mα) * Real.exp (-lam) < 1 / 2 :=
                lt_of_le_of_lt (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hCbox_le (by positivity)) (by positivity)) hΛ_s_bd
              have h2 := hσx_bd.trans_lt hxb_lt; dsimp [r_fn, g] at h2; simpa using h2)
        rwa [hσ_eq]
      refine ⟨Cbox x₀ * (∏ j : Fin n, (x₀ j) ^ (-α j)) + Cg, D * Mα, Λ₀, hΛ₀1, fun lam hlam ↦ ?_⟩
      have hlam_pos : 0 < lam := zero_lt_one.trans_le (hΛ₀1.trans hlam)
      have hx_pos : ∀ j, 0 < x₀ j + lam / T j := fun j ↦
        add_pos (mem_posOrthant_iff.mp hx₀ j) (div_pos hlam_pos (hT j))
      have hLg_pos : 0 < orthantLaplace g (fun j ↦ x₀ j + lam / T j) := by
        rw [orthantLaplace_multidimRLKernel hα hx_pos]
        exact Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hx_pos j) _
      have hf0_lap : OrthantLaplaceIntegrableAt f₀ (fun j ↦ x₀ j + lam / T j) :=
        orthantLaplaceIntegrableAt_indicator_openBox hf (fun j ↦ (hx_pos j).le)
      have hg0_lap : OrthantLaplaceIntegrableAt g₀ (fun j ↦ x₀ j + lam / T j) :=
        orthantLaplaceIntegrableAt_indicator_openBox hg_int (fun j ↦ (hx_pos j).le)
      have hσg0_lap : OrthantLaplaceIntegrableAt (σ₀ • g₀) (fun j ↦ x₀ j + lam / T j) := by
        rw [orthantLaplaceIntegrableAt_iff] at hg0_lap ⊢
        exact IntegrableOn.congr_fun (hg0_lap.const_mul σ₀)
          (fun _ _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring) (measurableSet_posOrthant n)
      have hsmul_lap : orthantLaplace (σ₀ • g₀) (fun j ↦ x₀ j + lam / T j) =
          σ₀ * orthantLaplace g₀ (fun j ↦ x₀ j + lam / T j) := by
        rw [orthantLaplace_apply, orthantLaplace_apply, ← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_posOrthant n) fun _ _ ↦ ?_
        simp [Pi.smul_apply, smul_eq_mul]; ring
      have hdiv : orthantLaplace f₀ (fun j ↦ x₀ j + lam / T j) =
          r_fn x₀ lam * orthantLaplace g (fun j ↦ x₀ j + lam / T j) :=
        (div_mul_cancel₀ _ hLg_pos.ne').symm
      rw [show (openBox 0 T).indicator (f - σ₀ • g) = f₀ - σ₀ • g₀ by
            ext s; by_cases hs : s ∈ openBox 0 T <;> simp [f₀, g₀, hs],
        orthantLaplace_sub hf0_lap hσg0_lap, hsmul_lap, hdiv,
        show r_fn x₀ lam * orthantLaplace g (fun j ↦ x₀ j + lam / T j) -
            σ₀ * orthantLaplace g₀ (fun j ↦ x₀ j + lam / T j) =
            (r_fn x₀ lam - σ₀) * orthantLaplace g (fun j ↦ x₀ j + lam / T j) -
            σ₀ * (orthantLaplace g₀ (fun j ↦ x₀ j + lam / T j) -
              orthantLaplace g (fun j ↦ x₀ j + lam / T j)) by ring]
      have hrg_err : |orthantLaplace g₀ (fun j ↦ x₀ j + lam / T j) -
          orthantLaplace g (fun j ↦ x₀ j + lam / T j)| ≤ Cg * Real.exp (-lam) := by
        rw [← orthantLaplace_sub hg0_lap (orthantLaplaceIntegrableAt_multidimRLKernel hα hx_pos)]
        exact hlap_gdiff x₀ hx₀ lam (hΛ₀1.trans hlam)
      have hlg_le : orthantLaplace g (fun j ↦ x₀ j + lam / T j) ≤ ∏ j : Fin n, (x₀ j) ^ (-α j) := by
        rw [orthantLaplace_multidimRLKernel hα hx_pos]
        refine Finset.induction_on Finset.univ (by simp) fun j s hj ih ↦ ?_
        rw [Finset.prod_insert hj, Finset.prod_insert hj]
        exact mul_le_mul
          (Real.rpow_le_rpow_of_nonpos (mem_posOrthant_iff.mp hx₀ j)
            (by linarith [div_pos hlam_pos (hT j)]) (neg_nonpos.mpr (hα j).le))
          ih (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (hx_pos _).le _)
          (Real.rpow_nonneg (mem_posOrthant_iff.mp hx₀ j).le _)
      have hCbox_nn : 0 ≤ Cbox x₀ := by dsimp [Cbox]; positivity
      calc |(r_fn x₀ lam - σ₀) * orthantLaplace g (fun j ↦ x₀ j + lam / T j) -
              σ₀ * (orthantLaplace g₀ (fun j ↦ x₀ j + lam / T j) -
                orthantLaplace g (fun j ↦ x₀ j + lam / T j))|
          ≤ |(r_fn x₀ lam - σ₀) * orthantLaplace g (fun j ↦ x₀ j + lam / T j)| +
              |σ₀ * (orthantLaplace g₀ (fun j ↦ x₀ j + lam / T j) -
                orthantLaplace g (fun j ↦ x₀ j + lam / T j))| := abs_sub _ _
        _ ≤ (Cbox x₀ * lam ^ (D * Mα) * Real.exp (-lam)) * (∏ j : Fin n, (x₀ j) ^ (-α j)) +
              1 * (Cg * Real.exp (-lam)) := by
            rw [abs_mul, abs_mul, abs_of_pos hLg_pos]
            exact add_le_add (mul_le_mul (hσ₀_x₀ lam hlam) hlg_le hLg_pos.le (by positivity))
              (mul_le_mul (by rcases hσ₀_sign with hσ0 | hσ0 <;> simp [hσ0]) hrg_err
                (abs_nonneg _) zero_le_one)
        _ ≤ (Cbox x₀ * (∏ j : Fin n, (x₀ j) ^ (-α j)) + Cg) * lam ^ (D * Mα) * Real.exp (-lam) := by
            have : 1 * (Cg * Real.exp (-lam)) ≤ Cg * lam ^ (D * Mα) * Real.exp (-lam) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_right hCg_nn (one_le_pow₀ (hΛ₀1.trans hlam))) (Real.exp_pos _).le
            have hterm_nn : 0 ≤ Cbox x₀ * lam ^ (D * Mα) * Real.exp (-lam) *
                (∏ j : Fin n, (x₀ j) ^ (-α j)) :=
              mul_nonneg (mul_nonneg (mul_nonneg hCbox_nn (pow_nonneg hlam_pos.le _))
                (Real.exp_pos _).le)
                (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (mem_posOrthant_iff.mp hx₀ j).le _)
            nlinarith [hterm_nn]
  have hU_open : IsOpen (openBox 0 T ∩ {s | ∑ j : Fin n, s j / T j < 1}) :=
    (isOpen_openBox 0 T).inter
      (isOpen_lt (continuous_finsetSum _ fun j _ ↦
        (continuous_apply j).div_const _) continuous_const)
  have h_sim_ae : f =ᵐ[volume.restrict
      (openBox 0 T ∩ {s | ∑ j : Fin n, s j / T j < 1})] σ₀ • g := by
    rw [← sub_ae_eq_zero]
    change ∀ᵐ s ∂(volume.restrict (openBox 0 T ∩ {s | ∑ j : Fin n, s j / T j < 1})),
      (f - σ₀ • g) s = 0
    rw [ae_restrict_iff' hU_open.measurableSet]
    filter_upwards [ae_restrict_iff' (measurableSet_openBox 0 T) |>.mp h_sim_zero] with s hs hsU
    exact hs hsU.1 hsU.2
  rcases hσ₀_sign with hσ0 | hσ0
  · exact Or.inl (h_sim_ae.trans (Filter.Eventually.of_forall fun _ ↦ by rw [hσ0, one_smul]))
  · exact Or.inr (h_sim_ae.trans (Filter.Eventually.of_forall fun _ ↦ by rw [hσ0, neg_one_smul]))

theorem ae_eq_of_boxConv_pow_eq_rlKernel_two_pow {n : ℕ} (hn : 1 ≤ n) {T : Fin n → ℝ}
    (hT : ∀ j, 0 < T j) :
    ∀ (K : ℕ) {α : Fin n → ℝ}, (∀ i, 0 < α i) →
      ∀ {f : (Fin n → ℝ) → ℝ}, IntegrableOn f (openBox 0 T) volume →
      boxConvPow0 f (2 ^ K) =ᵐ[volume.restrict (openBox 0 T)]
        multidimRLKernel (((2 ^ K : ℕ) : ℝ) • α) →
      f =ᵐ[volume.restrict (openBox 0 T)] multidimRLKernel α ∨
        f =ᵐ[volume.restrict (openBox 0 T)] -multidimRLKernel α
  | 0, _, _, _, _, hpow_eq => Or.inl (by
      filter_upwards [hpow_eq] with t ht; simpa [boxConvPow0_one] using ht)
  | K + 1, α, hα, f, hf, hpow_eq => by
      let g : (Fin n → ℝ) → ℝ := multidimRLKernel α
      have hg_int : IntegrableOn g (openBox 0 T) volume := integrableOn_multidimRLKernel hα
      let U : ℕ → Set (Fin n → ℝ) := fun k ↦ openBox 0 T ∩ {s | ∑ j : Fin n, s j / T j < k}
      have hU_open : ∀ k : ℕ, IsOpen (U k) := fun k ↦ (isOpen_openBox 0 T).inter
        (isOpen_lt (continuous_finsetSum _ fun j _ ↦
          (continuous_apply j).div_const _) continuous_const)
      have hU_sub : ∀ k : ℕ, U k ⊆ openBox 0 T := fun _ ↦ inter_subset_left
      have hU_down : ∀ k : ℕ, ∀ t ∈ U k, ∀ s ∈ openBox 0 T, (∀ i, s i ≤ t i) → s ∈ U k :=
        fun k t ht s hs hst ↦ ⟨hs, lt_of_le_of_lt
          (Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right (hst j) (hT j).le) ht.2⟩
      have hUn_eq : U n = openBox 0 T := by
        refine Subset.antisymm (hU_sub n) fun s hs ↦ ⟨hs, ?_⟩
        have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
          Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
        calc ∑ j : Fin n, s j / T j < ∑ _ : Fin n, (1 : ℝ) :=
              Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ (div_lt_one (hT j)).mpr
                (mem_openBox_iff.mp hs j).2
          _ = n := by simp
      have h_simplex : f =ᵐ[volume.restrict (U 1)] g ∨ f =ᵐ[volume.restrict (U 1)] -g := by
        simpa [U] using ae_eq_pm_on_simplex_of_boxConvPow0_eq hn hT
          Nat.one_le_two_pow ⟨2 ^ K, by ring⟩ hα hf hpow_eq
      let F : (Fin n → ℝ) → ℝ := boxConv 0 f f
      let G : (Fin n → ℝ) → ℝ := multidimRLKernel ((2 : ℝ) • α)
      have hF_pow : ∀ {r : ℕ}, 1 ≤ r →
          boxConvPow0 F r =ᵐ[volume.restrict (openBox 0 T)] boxConvPow0 f (r + r) := by
        intro r hr; induction r with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero =>
            rw [boxConvPow0_one, boxConvPow0_succ f le_rfl, boxConvPow0_one]
          | succ m =>
            have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
            filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T),
              boxConv_zero_assoc_ae hf hf
                (integrableOn_boxConvPow0 hf (k := (m + 1) + (m + 1)) (by omega))]
              with t ht hass
            rw [boxConvPow0_succ F hm1,
              show m + 2 + (m + 2) = ((m + 1) + (m + 1)) + 1 + 1 by ring,
              boxConvPow0_succ f (by omega), boxConvPow0_succ f (by omega),
              boxConv_zero_congr_ae_openBox EventuallyEq.rfl (ih hm1) ht, hass]
      have hFG_or := ae_eq_of_boxConv_pow_eq_rlKernel_two_pow hn hT K
        (fun i ↦ mul_pos two_pos (hα i)) (integrableOn_boxConv_zero hf hf)
        (by
          filter_upwards [hF_pow Nat.one_le_two_pow, hpow_eq] with t h1 h2
          have h2pow : 2 ^ K + 2 ^ K = 2 ^ (K + 1) := by ring
          rw [h1, h2pow, h2]; congr 1; ext i
          simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring)
      have hG_eq : G =ᵐ[volume.restrict (openBox 0 T)] boxConv 0 g g := by
        filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T)] with t ht
        rw [boxConv_zero_multidimRLKernel hα hα fun i ↦ (mem_openBox_iff.mp ht i).1]
        dsimp only [G]; congr 1; ext i; simp [two_mul]
      have hF_eq_G_U1 : F =ᵐ[volume.restrict (U 1)] G := by
        have hconv_sign : ∀ {c : ℝ}, c ^ 2 = 1 → f =ᵐ[volume.restrict (U 1)] c • g →
            F =ᵐ[volume.restrict (U 1)] G := by
          intro c hc h1
          filter_upwards [ae_restrict_mem (hU_open 1).measurableSet,
            ae_restrict_of_ae_restrict_of_subset (hU_sub 1) hG_eq] with t htU hGt
          have hsub_t : openBox 0 t ⊆ U 1 := fun s hs ↦
            hU_down 1 t htU s (openBox_subset_of_mem htU.1 hs)
              fun i ↦ (mem_openBox_iff.mp hs i).2.le
          have h1_t := ae_restrict_of_ae_restrict_of_subset hsub_t h1
          rw [hGt]; dsimp only [F]; rw [boxConv_apply, boxConv_apply]
          refine integral_congr_ae ?_
          filter_upwards [(measurePreserving_sub_left_openBox t).quasiMeasurePreserving.ae_eq_comp
              h1_t,
            h1_t] with s ha hb
          dsimp only [Function.comp_apply] at ha
          rw [ha, hb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          calc (c * g (t - s)) * (c * g s) = c ^ 2 * (g (t - s) * g s) := by ring
            _ = g (t - s) * g s := by rw [hc, one_mul]
        rcases h_simplex with h1 | h1
        · exact hconv_sign (c := 1) (by norm_num)
            (h1.trans (Filter.Eventually.of_forall fun _ ↦ by simp))
        · exact hconv_sign (c := -1) (by norm_num)
            (h1.trans (Filter.Eventually.of_forall fun _ ↦ by simp))
      have hF_eq_G : F =ᵐ[volume.restrict (openBox 0 T)] G := by
        rcases hFG_or with hpos | hneg
        · exact hpos
        · exfalso
          have hU1_ne : (U 1).Nonempty := ⟨fun j ↦ T j / (2 * (n : ℝ)),
            mem_openBox_iff.mpr fun j ↦ ⟨div_pos (hT j) (by positivity),
              div_lt_self (hT j) (by have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith)⟩,
            by
              simp only [mem_ofPred_eq, Nat.cast_one]
              have hterm : ∀ j : Fin n, (T j / (2 * (n : ℝ))) / T j = 1 / (2 * (n : ℝ)) :=
                fun j ↦ by field_simp [(hT j).ne']
              simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp [hn0]; norm_num⟩
          have hneBot : (ae (volume.restrict (U 1))).NeBot := by
            rw [ae_neBot, Ne, Measure.restrict_eq_zero]
            exact ((hU_open 1).measure_pos volume hU1_ne).ne'
          obtain ⟨t₀, ht₀U, h1, h2⟩ :=
            ((ae_restrict_mem (hU_open 1).measurableSet).and
              (hF_eq_G_U1.and (ae_restrict_of_ae_restrict_of_subset (hU_sub 1) hneg))).exists
          have hG_pos : 0 < G t₀ := Finset.prod_pos fun i _ ↦ div_pos
            (Real.rpow_pos_of_pos (mem_openBox_iff.mp ht₀U.1 i).1 _)
            (Real.Gamma_pos_of_pos (by simp only [Pi.smul_apply, smul_eq_mul]; linarith [hα i]))
          have h0 : G t₀ = -G t₀ := h1.symm.trans h2; linarith
      have h_cover_Uk : ∀ {k : ℕ}, 1 ≤ k → ∀ {t : Fin n → ℝ}, t ∈ U (k + 1) →
          ∀ {s : Fin n → ℝ}, s ∈ openBox 0 t → t - s ∈ U k ∨ s ∈ U k := by
        intro k hk t ht s hs
        have hs_box : s ∈ openBox 0 T := openBox_subset_of_mem ht.1 hs
        have hts_box : t - s ∈ openBox 0 T := mem_openBox_iff.mpr fun i ↦ by
          have h1 := mem_openBox_iff.mp hs i; have h2 := mem_openBox_iff.mp ht.1 i
          simp only [Pi.zero_apply, Pi.sub_apply] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
        by_cases htsU : t - s ∈ U k
        · exact Or.inl htsU
        · refine Or.inr ⟨hs_box, ?_⟩
          by_contra hsU
          have h1 : (k : ℝ) ≤ ∑ j : Fin n, (t j - s j) / T j := not_lt.mp fun h ↦ htsU ⟨hts_box, h⟩
          have h2 : (k : ℝ) ≤ ∑ j : Fin n, s j / T j := not_lt.mp hsU
          have hsum : (∑ j : Fin n, (t j - s j) / T j) + (∑ j : Fin n, s j / T j) =
              ∑ j : Fin n, t j / T j := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          have hlt : ∑ j : Fin n, t j / T j < (k : ℝ) + 1 := by simpa using ht.2
          linarith [(Nat.one_le_cast.mpr hk : (1 : ℝ) ≤ (k : ℝ))]
      have h_prop_sign : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → f =ᵐ[volume.restrict (U 1)] σ • g →
          ∀ k : ℕ, 1 ≤ k → f =ᵐ[volume.restrict (U k)] σ • g := by
        intro σ hσ hbase k hk; induction k with
        | zero => omega
        | succ k ih =>
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · exact hbase
          · have ih' := ih (by omega)
            have hzero_k : ∀ᵐ t ∂(volume.restrict (U (k + 1))), boxConv 0 g (f - σ • g) t = 0 := by
              filter_upwards [ae_restrict_mem (hU_open (k + 1)).measurableSet,
                ae_restrict_of_ae_restrict_of_subset (hU_sub (k + 1)) hF_eq_G,
                ae_restrict_of_ae_restrict_of_subset (hU_sub (k + 1)) hG_eq,
                ae_restrict_of_ae_restrict_of_subset (hU_sub (k + 1))
                  (ae_integrableOn_boxConv_integrand hf hf),
                ae_restrict_of_ae_restrict_of_subset (hU_sub (k + 1))
                  (ae_integrableOn_boxConv_integrand hf hg_int),
                ae_restrict_of_ae_restrict_of_subset (hU_sub (k + 1))
                  (ae_integrableOn_boxConv_integrand hg_int hf),
                ae_restrict_of_ae_restrict_of_subset (hU_sub (k + 1))
                  (ae_integrableOn_boxConv_integrand hg_int hg_int)]
                with t htU hFG_t hG_t hff hfg hgf hgg
              have hae_s : ∀ᵐ s ∂(volume.restrict (openBox 0 t)), s ∈ U k → f s = σ * g s := by
                rw [ae_restrict_iff' (measurableSet_openBox 0 t)]
                filter_upwards [ae_restrict_iff' (hU_open k).measurableSet |>.mp ih']
                  with s hs _ hsUk; simpa using hs hsUk
              have hae_ts := (measurePreserving_sub_left_openBox t).quasiMeasurePreserving.ae hae_s
              have hsq0 : boxConv 0 (f - σ • g) (f - σ • g) t = 0 := by
                rw [boxConv_apply]; refine integral_eq_zero_of_ae ?_
                filter_upwards [ae_restrict_mem (measurableSet_openBox 0 t), hae_s, hae_ts]
                  with s hs hfs hfts
                simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
                rcases h_cover_Uk (by omega) htU hs with h1 | h2
                · rw [hfts h1, sub_self, zero_mul]
                · rw [hfs h2, sub_self, mul_zero]
              have hcomm : (∫ s in openBox 0 t, g (t - s) * f s) =
                  ∫ s in openBox 0 t, f (t - s) * g s := by
                rw [← boxConv_apply, boxConv_zero_comm g f t, boxConv_apply]
              have h_exp : boxConv 0 (f - σ • g) (f - σ • g) t +
                  2 * σ * boxConv 0 g (f - σ • g) t = F t - σ ^ 2 * G t := by
                rw [hG_t]; dsimp only [F]; simp only [boxConv_apply, ← integral_const_mul]
                have hA : IntegrableOn (fun s ↦ (f - σ • g) (t - s) * (f - σ • g) s)
                    (openBox 0 t) volume :=
                  IntegrableOn.congr_fun
                    ((hff.sub (hfg.const_mul σ)).sub
                      ((hgf.const_mul σ).sub (hgg.const_mul (σ ^ 2))))
                    (fun _ _ ↦ by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
                    (measurableSet_openBox 0 t)
                have hB : IntegrableOn (fun s ↦ 2 * σ * (g (t - s) * (f - σ • g) s))
                    (openBox 0 t) volume :=
                  IntegrableOn.congr_fun
                    ((hgf.const_mul (2 * σ)).sub (hgg.const_mul (2 * σ ^ 2)))
                    (fun _ _ ↦ by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
                    (measurableSet_openBox 0 t)
                have hsub1 : IntegrableOn
                    (fun s ↦ f (t - s) * f s - σ ^ 2 * (g (t - s) * g s)) (openBox 0 t) volume :=
                  hff.sub (hgg.const_mul (σ ^ 2))
                have hsub2 : IntegrableOn
                    (fun s ↦ σ * (g (t - s) * f s) - σ * (f (t - s) * g s)) (openBox 0 t) volume :=
                  (hgf.const_mul σ).sub (hfg.const_mul σ)
                rw [← integral_add hA hB,
                  show (fun s ↦ (f - σ • g) (t - s) * (f - σ • g) s +
                      2 * σ * (g (t - s) * (f - σ • g) s)) =
                    (fun s ↦ (f (t - s) * f s - σ ^ 2 * (g (t - s) * g s)) +
                      (σ * (g (t - s) * f s) - σ * (f (t - s) * g s))) by
                      ext s; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring,
                  integral_add hsub1 hsub2, integral_sub hff (hgg.const_mul (σ ^ 2)),
                  integral_sub (hgf.const_mul σ) (hfg.const_mul σ),
                  integral_const_mul, integral_const_mul, integral_const_mul, hcomm]
                ring
              have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
              have h2σ : 2 * σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
              have hmul0 : 2 * σ * boxConv 0 g (f - σ • g) t = 0 := by
                rw [hsq0, zero_add, hFG_t, hσ2, one_mul, sub_self] at h_exp; exact h_exp
              exact (mul_eq_zero.mp hmul0).resolve_left h2σ
            have hsub0 := ae_eq_zero_of_boxConv_rlKernel_eq_zero_on
              (hU_open _) (hU_sub _) (hU_down _)
              hα (hf.sub (hg_int.smul σ)) hzero_k
            rwa [sub_ae_eq_zero] at hsub0
      rcases h_simplex with h1 | h1
      · exact Or.inl ((hUn_eq ▸ h_prop_sign 1 (Or.inl rfl)
          (h1.trans (Filter.Eventually.of_forall fun _ ↦ by simp)) n hn).trans
          (Filter.Eventually.of_forall fun _ ↦ by dsimp only [g]; simp))
      · exact Or.inr ((hUn_eq ▸ h_prop_sign (-1) (Or.inr rfl)
          (h1.trans (Filter.Eventually.of_forall fun _ ↦ by simp)) n hn).trans
          (Filter.Eventually.of_forall fun _ ↦ by dsimp only [g]; simp))
end Papers.arxiv_2604_00714
