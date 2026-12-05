module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Evgeniy Lokharu, "On a class
   of sharp Sobolev type estimates with weights", arXiv:2605.25637,
   https://arxiv.org/abs/2605.25637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25637.EulerLagrange

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Weighted Sobolev Inequality and Main Theorem

This module proves the sign-definiteness comparison argument for variational minimizers, the
exact identity for the optimal weighted Sobolev constant, the sharp weighted Sobolev inequality,
and the full main theorem.

## Main declarations

* `Papers.arxiv_2605_25637.minimizer_constant_sign_and_eq_eigenfunction`: comparison argument
  showing every normalized variational minimizer `u₀` equals `±v` on `[0, 1]`, has strict
  constant sign on `(0, 1)`, and satisfies `∫_0^1 (u₀^{(k)})^2 = lam`.
* `Papers.arxiv_2605_25637.invOptimalConstant_pos`, `optimalConstant_pos`, and
  `invOptimalConstant_eq_sqrt_of_positive_eigenpair`: positivity of the optimal constant and
  exact identity `1 / Λ(k, ρ) = √lam`.
* `Papers.arxiv_2605_25637.sobolev_inequality`: sharp weighted Sobolev estimate for all
  `u ∈ H^k_0(0, 1)`.
* `Papers.arxiv_2605_25637.theorem1_weighted_sobolev`: unique normalized positive eigenpair
  `(v, lam)`, equality `lam = (1 / Λ(k, ρ))^2`, eigenvalue minimality, attainment of the
  Rayleigh infimum by `v`, and constant-sign classification of every minimizer.

## Source correspondence

* `Final_arxiv_valid.tex` (`arXiv:2605.25637`):
  - Section 1: `\eqref{sobolev}` (`sobolev_inequality`), `\eqref{inf}` (`invOptimalConstant_pos`,
    `optimalConstant_pos`), and `Theorem \ref{thm:1}` (`theorem1_weighted_sobolev`, lines 131–143);
  - Section 2 (lines 279–293): comparison argument showing every minimizer equals `±v` and has
    constant sign (`minimizer_constant_sign_and_eq_eigenfunction`).

## Formalization Notes

* Line 285 of `Final_arxiv_valid.tex` contains minor typographical slips writing `(-1, 1)` for
  `(0, 1)` and `w = v` for `w = 0`; the proof formalized in
  `minimizer_constant_sign_and_eq_eigenfunction` follows the corrected statement on `(0, 1)`.
-/

@[expose] public section

namespace Papers.arxiv_2605_25637

open MeasureTheory Set Filter Topology
open scoped Topology

private lemma zero_le_one_mth : (0 : ℝ) ≤ 1 := zero_le_one

/-- Comparison step for variational minimizers: for any positive eigenpair `(v, lam)` and any
normalized variational minimizer `u₀`, either `u₀ = v` or `u₀ = -v` on `[0, 1]`, `u₀` has
constant strict sign on `(0, 1)`, and `∫_0^1 (u₀^{(k)})^2 = lam`. -/
theorem minimizer_constant_sign_and_eq_eigenfunction {k : ℕ} (hk : 1 ≤ k) {ρ v u₀ : ℝ → ℝ}
    {lam : ℝ} (hρ_int : IntervalIntegrable ρ volume 0 1)
    (hρ_nn : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ ρ x)
    (hv_eig : IsEigenpair k ρ v lam) (hlam_pos : 0 < lam)
    (hv_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < v x)
    (hu₀ : InH1k0 k u₀) (hu₀_norm : ∫ x in (0 : ℝ)..1, |u₀ x| * ρ x = 1)
    (hu₀_min : ∀ w : ℝ → ℝ, InH1k0 k w → (∫ x in (0 : ℝ)..1, |w x| * ρ x = 1) →
      ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x) ^ 2 ≤
        ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) ^ 2) :
    (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x) ^ 2 = lam) ∧
      (EqOn u₀ v (Icc (0 : ℝ) 1) ∨ EqOn u₀ (-v) (Icc (0 : ℝ) 1)) ∧
      ((∀ x ∈ Ioo (0 : ℝ) 1, 0 < u₀ x) ∨ (∀ x ∈ Ioo (0 : ℝ) 1, u₀ x < 0)) ∧
      IsEigenpair k ρ u₀ lam := by
  let μ := ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x) ^ 2
  have hu₀_eig : IsEigenpair k ρ u₀ μ :=
    eigenpair_of_variational_minimizer hk hρ_int hρ_nn hu₀ hu₀_norm hu₀_min
  have hlam_eq : lam = ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k v (Icc (0 : ℝ) 1) x) ^ 2 :=
    (integral_iteratedDeriv_sq_of_eigenpair hv_eig).symm
  have hμ_le_lam : μ ≤ lam := by
    rw [hlam_eq]
    exact hu₀_min v hv_eig.bvp.inH1k0 hv_eig.norm_eq_one
  have hμ_nn : 0 ≤ μ := intervalIntegral.integral_nonneg zero_le_one_mth fun _ _ => sq_nonneg _
  have hv_lin : IsPolyharmonicBVP k v (fun x => lam * ρ x) := by
    refine isPolyharmonicBVP_congr_rhs hv_eig.bvp (hρ_int.const_mul lam) ?_
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Real.sign_of_pos (hv_pos x hx), mul_one]
  let w_bar : ℝ → ℝ := (μ / lam) • v
  have hw_bar_bvp : IsPolyharmonicBVP k w_bar (fun x => μ * ρ x) := by
    refine isPolyharmonicBVP_congr_rhs (hv_lin.smul (μ / lam)) (hρ_int.const_mul μ) ?_
    refine Filter.Eventually.of_forall fun x _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hlam_pos.ne']
  have hle_pos : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → μ * ρ x * Real.sign (u₀ x) ≤ μ * ρ x := by
    filter_upwards [hρ_nn] with x hxρ hx_oo
    have hsign : Real.sign (u₀ x) ≤ 1 := by
      rcases Real.sign_apply_eq (u₀ x) with h | h | h <;> rw [h] <;> norm_num
    have hnn : 0 ≤ μ * ρ x := mul_nonneg hμ_nn (hxρ hx_oo)
    calc
      μ * ρ x * Real.sign (u₀ x) ≤ μ * ρ x * 1 := mul_le_mul_of_nonneg_left hsign hnn
      _ = μ * ρ x := mul_one _
  have hle_neg : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 →
      -(μ * ρ x * Real.sign (u₀ x)) ≤ μ * ρ x := by
    filter_upwards [hρ_nn] with x hxρ hx_oo
    have hsign : -Real.sign (u₀ x) ≤ 1 := by
      rcases Real.sign_apply_eq (u₀ x) with h | h | h <;> rw [h] <;> norm_num
    have hnn : 0 ≤ μ * ρ x := mul_nonneg hμ_nn (hxρ hx_oo)
    calc
      -(μ * ρ x * Real.sign (u₀ x)) = μ * ρ x * (-Real.sign (u₀ x)) := by ring
      _ ≤ μ * ρ x * 1 := mul_le_mul_of_nonneg_left hsign hnn
      _ = μ * ρ x := mul_one _
  have hcmp1 := polyharmonic_comparison hu₀_eig.bvp hw_bar_bvp hle_pos
  have hcmp2 := polyharmonic_comparison hu₀_eig.bvp.neg hw_bar_bvp hle_neg
  have hμ_eq_lam : μ = lam ∧ (EqOn u₀ v (Icc (0 : ℝ) 1) ∨ EqOn u₀ (-v) (Icc (0 : ℝ) 1)) := by
    rcases hcmp1 with hlt1 | heq1
    · rcases hcmp2 with hlt2 | heq2
      · exfalso
        have hdiff_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < (μ / lam) * v x - |u₀ x| := fun x hx => by
          have h1' : u₀ x < (μ / lam) * v x := by
            simpa only [w_bar, Pi.smul_apply, smul_eq_mul] using hlt1 x hx
          have h2' : -(u₀ x) < (μ / lam) * v x := by
            simpa only [w_bar, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] using hlt2 x hx
          have habs_lt : |u₀ x| < (μ / lam) * v x := abs_lt.mpr ⟨by linarith, by linarith⟩
          linarith
        have hdiff_cont : ContinuousOn (fun x => (μ / lam) * v x - |u₀ x|) (Icc (0 : ℝ) 1) := by
          have hv_cont : ContinuousOn v (Icc (0 : ℝ) 1) := by
            simpa only [iteratedDerivWithin_zero] using
              hv_eig.bvp.inH1k0.continuousOn_iteratedDeriv hk
          have hu_cont : ContinuousOn u₀ (Icc (0 : ℝ) 1) := by
            simpa only [iteratedDerivWithin_zero] using hu₀.continuousOn_iteratedDeriv hk
          exact (hv_cont.const_smul (μ / lam)).sub hu_cont.abs
        have hρ_pos : 0 < ∫ x in (0 : ℝ)..1, ρ x := by
          have hρ_nn_int : 0 ≤ ∫ x in (0 : ℝ)..1, ρ x :=
            intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one_mth (by
              rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
              filter_upwards [hρ_nn, volume.ae_ne 0, volume.ae_ne 1] with x hx hx0 hx1 hm
              exact hx ⟨lt_of_le_of_ne hm.1 hx0.symm, lt_of_le_of_ne hm.2 hx1⟩)
          refine lt_of_le_of_ne hρ_nn_int fun h0 => ?_
          have hρ0 : ρ =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 := by
            have hnn_Ioc : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] ρ := by
              rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
              filter_upwards [hρ_nn, volume.ae_ne 1] with x hx hx1 hm
              exact hx ⟨hm.1, lt_of_le_of_ne hm.2 hx1⟩
            exact (integral_eq_zero_iff_of_nonneg_ae hnn_Ioc
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_mth).mp hρ_int)).mp
              (by rw [← intervalIntegral.integral_of_le zero_le_one_mth]; exact h0.symm)
          have h1 : ∫ x in (0 : ℝ)..1, |u₀ x| * ρ x = 0 := by
            rw [intervalIntegral.integral_of_le zero_le_one_mth]
            have hae0 : (fun x => |u₀ x| * ρ x) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
                fun _ => (0 : ℝ) := by
              filter_upwards [hρ0] with x hx
              have hrx : ρ x = 0 := hx
              simp [hrx]
            rw [integral_congr_ae hae0, integral_zero]
          linarith [hu₀_norm]
        have h_pos_int := integral_pos_of_pos_on_Ioo hdiff_cont hdiff_pos hρ_int hρ_nn hρ_pos
        have hv_abs : IntervalIntegrable (fun x => (μ / lam) * (|v x| * ρ x)) volume 0 1 :=
          (intervalIntegrable_abs_mul hρ_int
            (hv_eig.bvp.inH1k0.continuousOn_iteratedDeriv hk)).const_mul _
        have hu_abs : IntervalIntegrable (fun x => |u₀ x| * ρ x) volume 0 1 :=
          intervalIntegrable_abs_mul hρ_int (hu₀.continuousOn_iteratedDeriv hk)
        have hdiff_eq : ∫ x in (0 : ℝ)..1, ((μ / lam) * v x - |u₀ x|) * ρ x =
            (μ / lam) * 1 - 1 := by
          have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
              ((μ / lam) * v x - |u₀ x|) * ρ x =
                (μ / lam) * (|v x| * ρ x) - |u₀ x| * ρ x := by
            filter_upwards [volume.ae_ne 1] with x hx1 hm
            rw [uIoc_of_le zero_le_one_mth] at hm
            rw [abs_of_pos (hv_pos x ⟨hm.1, lt_of_le_of_ne hm.2 hx1⟩)]
            ring
          rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_sub hv_abs hu_abs,
            intervalIntegral.integral_const_mul, hv_eig.norm_eq_one, hu₀_norm]
        rw [hdiff_eq] at h_pos_int
        have hlt : 1 < μ / lam := by linarith
        have hlt2 : lam < μ := (one_lt_div hlam_pos).mp hlt
        linarith
      · have heq_norm : 1 = (μ / lam) * 1 := by
          have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
              |u₀ x| * ρ x = (μ / lam) * (|v x| * ρ x) := by
            refine Filter.Eventually.of_forall fun x hx => ?_
            rw [uIoc_of_le zero_le_one_mth] at hx
            have hx_eq := heq2 ⟨hx.1.le, hx.2⟩
            have hneg : u₀ x = -((μ / lam) * v x) := by
              have := neg_eq_iff_eq_neg.mp hx_eq
              simpa [w_bar, smul_eq_mul] using this
            rw [hneg, abs_neg, abs_mul, abs_of_nonneg (div_nonneg hμ_nn hlam_pos.le)]
            ring
          calc
            1 = ∫ x in (0 : ℝ)..1, |u₀ x| * ρ x := hu₀_norm.symm
            _ = ∫ x in (0 : ℝ)..1, (μ / lam) * (|v x| * ρ x) :=
                intervalIntegral.integral_congr_ae hae
            _ = (μ / lam) * ∫ x in (0 : ℝ)..1, |v x| * ρ x :=
                intervalIntegral.integral_const_mul _ _
            _ = (μ / lam) * 1 := by rw [hv_eig.norm_eq_one]
        have hml : μ = lam := by field_simp [hlam_pos.ne'] at heq_norm; linarith
        refine ⟨hml, Or.inr fun x hx => ?_⟩
        have hx_eq := heq2 hx
        have hneg : u₀ x = -((μ / lam) * v x) := by
          have := neg_eq_iff_eq_neg.mp hx_eq
          simpa [w_bar, smul_eq_mul] using this
        rw [hneg, hml, div_self hlam_pos.ne', one_mul]
        rfl
    · have heq_norm : 1 = (μ / lam) * 1 := by
        have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
            |u₀ x| * ρ x = (μ / lam) * (|v x| * ρ x) := by
          refine Filter.Eventually.of_forall fun x hx => ?_
          rw [uIoc_of_le zero_le_one_mth] at hx
          have hx_eq : u₀ x = (μ / lam) * v x := heq1 ⟨hx.1.le, hx.2⟩
          rw [hx_eq, abs_mul, abs_of_nonneg (div_nonneg hμ_nn hlam_pos.le)]
          ring
        calc
          1 = ∫ x in (0 : ℝ)..1, |u₀ x| * ρ x := hu₀_norm.symm
          _ = ∫ x in (0 : ℝ)..1, (μ / lam) * (|v x| * ρ x) :=
              intervalIntegral.integral_congr_ae hae
          _ = (μ / lam) * ∫ x in (0 : ℝ)..1, |v x| * ρ x :=
              intervalIntegral.integral_const_mul _ _
          _ = (μ / lam) * 1 := by rw [hv_eig.norm_eq_one]
      have hml : μ = lam := by field_simp [hlam_pos.ne'] at heq_norm; linarith
      refine ⟨hml, Or.inl fun x hx => ?_⟩
      have hx_eq : u₀ x = (μ / lam) * v x := heq1 hx
      rw [hx_eq, hml, div_self hlam_pos.ne', one_mul]
  rcases hμ_eq_lam with ⟨hml, heq_or⟩
  have hsign : (∀ x ∈ Ioo (0 : ℝ) 1, 0 < u₀ x) ∨ (∀ x ∈ Ioo (0 : ℝ) 1, u₀ x < 0) := by
    rcases heq_or with hpos | hneg
    · exact Or.inl fun x hx => by rw [hpos (Ioo_subset_Icc_self hx)]; exact hv_pos x hx
    · exact Or.inr fun x hx => by
        rw [hneg (Ioo_subset_Icc_self hx), Pi.neg_apply]
        exact neg_lt_zero.mpr (hv_pos x hx)
  refine ⟨hml, heq_or, hsign, ?_⟩
  rwa [← hml]

/-! ### Optimal constant, sharp Sobolev inequality, and Theorem 1 -/

private lemma exists_minimizer_and_positive_eigenpair {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable ρ volume 0 1)
    (hρ_nn : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ ρ x)
    (hρ_pos : 0 < ∫ x in (0 : ℝ)..1, ρ x) :
    ∃ (v : ℝ → ℝ) (lam : ℝ),
      IsEigenpair k ρ v lam ∧ 0 < lam ∧ (∀ x ∈ Ioo (0 : ℝ) 1, 0 < v x) ∧
        (∀ u : ℝ → ℝ, InH1k0 k u →
          lam * (∫ x in (0 : ℝ)..1, |u x| * ρ x) ^ 2 ≤
            ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2) ∧
        invOptimalConstant k ρ = Real.sqrt lam := by
  obtain ⟨v, lam, hv_eig, hlam_pos, hv_pos, _⟩ :=
    existsUnique_positive_eigenpair hk hρ_int hρ_nn hρ_pos
  obtain ⟨u₀, hu₀, hu₀_norm, hu₀_min⟩ :=
    exists_weighted_sobolev_minimizer hk hρ_int hρ_nn hρ_pos
  obtain ⟨hμ_lam, _, _, _⟩ :=
    minimizer_constant_sign_and_eq_eigenfunction hk hρ_int hρ_nn hv_eig hlam_pos hv_pos
      hu₀ hu₀_norm hu₀_min
  have hbound : ∀ u : ℝ → ℝ, InH1k0 k u →
      lam * (∫ x in (0 : ℝ)..1, |u x| * ρ x) ^ 2 ≤
        ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2 := by
    intro u hu
    by_cases hIu : ∫ x in (0 : ℝ)..1, |u x| * ρ x = 0
    · rw [hIu, sq, mul_zero, mul_zero]
      exact intervalIntegral.integral_nonneg zero_le_one_mth fun _ _ => sq_nonneg _
    · have hIu_nn := integral_abs_mul_nonneg hρ_int hρ_nn (hu.continuousOn_iteratedDeriv hk)
      have hIu_pos : 0 < ∫ x in (0 : ℝ)..1, |u x| * ρ x := lt_of_le_of_ne hIu_nn (Ne.symm hIu)
      let w : ℝ → ℝ := (∫ x in (0 : ℝ)..1, |u x| * ρ x)⁻¹ • u
      have hw_norm : ∫ x in (0 : ℝ)..1, |w x| * ρ x = 1 := by
        have heq : (fun x => |w x| * ρ x) =
            fun x => (∫ y in (0 : ℝ)..1, |u y| * ρ y)⁻¹ * (|u x| * ρ x) := by
          ext x
          simp only [w, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hIu_pos)]
          ring
        rw [heq, intervalIntegral.integral_const_mul, inv_mul_cancel₀ hIu_pos.ne']
      have hw_min := hu₀_min w (hu.smul _) hw_norm
      rw [hμ_lam] at hw_min
      have hw_deriv : (fun x => (iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) ^ 2) =
          fun x => ((∫ y in (0 : ℝ)..1, |u y| * ρ y)⁻¹) ^ 2 *
            (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2 := by
        ext x
        simp only [w, iteratedDerivWithin_const_smul_field, smul_eq_mul, mul_pow]
      rw [hw_deriv, intervalIntegral.integral_const_mul] at hw_min
      have hsq_pos : 0 < (∫ y in (0 : ℝ)..1, |u y| * ρ y) ^ 2 := pow_pos hIu_pos 2
      have hmul := mul_le_mul_of_nonneg_left hw_min hsq_pos.le
      have hcancel : (∫ y in (0 : ℝ)..1, |u y| * ρ y) ^ 2 *
          (((∫ y in (0 : ℝ)..1, |u y| * ρ y)⁻¹) ^ 2 *
            ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2) =
          ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2 := by
        field_simp [hIu_pos.ne']
      rw [mul_comm] at hmul
      exact hmul.trans_eq hcancel
  have hinv_eq : invOptimalConstant k ρ = Real.sqrt lam := by
    let S : Set ℝ := sobolevRayleighQuotient k ρ ''
      {u : ℝ → ℝ | InH1k0 k u ∧ ∫ x in (0 : ℝ)..1, |u x| * ρ x ≠ 0}
    have hv_mem : Real.sqrt lam ∈ S := by
      refine ⟨v, ⟨hv_eig.bvp.inH1k0, by rw [hv_eig.norm_eq_one]; norm_num⟩, ?_⟩
      rw [sobolevRayleighQuotient_def, hv_eig.norm_eq_one, div_one,
        integral_iteratedDeriv_sq_of_eigenpair hv_eig]
    have hlb : ∀ r ∈ S, Real.sqrt lam ≤ r := by
      rintro r ⟨u, ⟨hu, hIu⟩, rfl⟩
      have hIu_nn := integral_abs_mul_nonneg hρ_int hρ_nn (hu.continuousOn_iteratedDeriv hk)
      have hIu_pos : 0 < ∫ x in (0 : ℝ)..1, |u x| * ρ x := lt_of_le_of_ne hIu_nn (Ne.symm hIu)
      have hbd := hbound u hu
      have hsq_le : Real.sqrt lam * (∫ x in (0 : ℝ)..1, |u x| * ρ x) ≤
          Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2) := by
        have hsqrt := Real.sqrt_le_sqrt hbd
        rw [Real.sqrt_mul hlam_pos.le, Real.sqrt_sq hIu_pos.le] at hsqrt
        exact hsqrt
      exact (le_div_iff₀ hIu_pos).mpr hsq_le
    exact le_antisymm (csInf_le ⟨Real.sqrt lam, hlb⟩ hv_mem) (le_csInf ⟨Real.sqrt lam, hv_mem⟩ hlb)
  exact ⟨v, lam, hv_eig, hlam_pos, hv_pos, hbound, hinv_eq⟩

/-- Positivity `0 < invOptimalConstant k ρ` for every `k ≥ 1` and nontrivial nonnegative
`ρ ∈ L^1(0, 1)`. -/
theorem invOptimalConstant_pos {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable ρ volume 0 1)
    (hρ_nn : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ ρ x)
    (hρ_pos : 0 < ∫ x in (0 : ℝ)..1, ρ x) :
    0 < invOptimalConstant k ρ := by
  obtain ⟨_, lam, _, hlam_pos, _, _, hinv⟩ :=
    exists_minimizer_and_positive_eigenpair hk hρ_int hρ_nn hρ_pos
  rw [hinv]
  exact Real.sqrt_pos.mpr hlam_pos

/-- Positivity `0 < optimalConstant k ρ` for every `k ≥ 1` and nontrivial nonnegative
`ρ ∈ L^1(0, 1)`. -/
theorem optimalConstant_pos {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable ρ volume 0 1)
    (hρ_nn : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ ρ x)
    (hρ_pos : 0 < ∫ x in (0 : ℝ)..1, ρ x) :
    0 < optimalConstant k ρ :=
  inv_pos.mpr (invOptimalConstant_pos hk hρ_int hρ_nn hρ_pos)

/-- If `(v, lam)` is any positive eigenpair (`IsEigenpair k ρ v lam`, `v > 0` on `(0, 1)`), then
`invOptimalConstant k ρ = √lam`, `optimalConstant k ρ = (√lam)⁻¹`, and
`(invOptimalConstant k ρ) ^ 2 = lam`. -/
theorem invOptimalConstant_eq_sqrt_of_positive_eigenpair {k : ℕ} (hk : 1 ≤ k) {ρ v : ℝ → ℝ}
    {lam : ℝ} (hρ_int : IntervalIntegrable ρ volume 0 1)
    (hρ_nn : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ ρ x)
    (hρ_pos : 0 < ∫ x in (0 : ℝ)..1, ρ x)
    (hv_eig : IsEigenpair k ρ v lam) (hv_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ v x) :
    invOptimalConstant k ρ = Real.sqrt lam ∧
      optimalConstant k ρ = (Real.sqrt lam)⁻¹ ∧
      invOptimalConstant k ρ ^ 2 = lam := by
  obtain ⟨v', lam', hv'_eig, hlam'_pos, hv'_pos, huniq⟩ :=
    existsUnique_positive_eigenpair hk hρ_int hρ_nn hρ_pos
  obtain ⟨hlam_eq, _⟩ := huniq v lam hv_eig hv_pos
  obtain ⟨v'', lam'', hv''_eig, _, hv''_pos, _, hinv⟩ :=
    exists_minimizer_and_positive_eigenpair hk hρ_int hρ_nn hρ_pos
  obtain ⟨hlam''_eq, _⟩ := huniq v'' lam'' hv''_eig fun x hx => (hv''_pos x hx).le
  have h1 : invOptimalConstant k ρ = Real.sqrt lam := by rw [hinv, hlam''_eq, ← hlam_eq]
  refine ⟨h1, by rw [optimalConstant_def, h1], ?_⟩
  rw [h1]
  exact Real.sq_sqrt (hlam_eq.symm ▸ hlam'_pos.le)

/-- Sharp weighted Sobolev inequality for every `u ∈ H^k_0(0, 1)`:
`∫_0^1 |u(x)| ρ(x) dx ≤ Λ(k, ρ) (∫_0^1 (u^{(k)}(x))^2 dx)^{1/2}`. -/
theorem sobolev_inequality {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable ρ volume 0 1)
    (hρ_nn : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ ρ x)
    (hρ_pos : 0 < ∫ x in (0 : ℝ)..1, ρ x)
    {u : ℝ → ℝ} (hu : InH1k0 k u) :
    ∫ x in (0 : ℝ)..1, |u x| * ρ x ≤
      optimalConstant k ρ *
        Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2) := by
  obtain ⟨_, lam, _, hlam_pos, _, hbound, hinv⟩ :=
    exists_minimizer_and_positive_eigenpair hk hρ_int hρ_nn hρ_pos
  have hsqrt : Real.sqrt lam * (∫ x in (0 : ℝ)..1, |u x| * ρ x) ≤
      Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2) := by
    have h := Real.sqrt_le_sqrt (hbound u hu)
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, |u x| * ρ x := by
      simpa only [iteratedDerivWithin_zero] using
        integral_abs_mul_nonneg hρ_int hρ_nn (hu.continuousOn_iteratedDeriv hk)
    rwa [Real.sqrt_mul hlam_pos.le, Real.sqrt_sq hnn] at h
  have hopt : optimalConstant k ρ = (Real.sqrt lam)⁻¹ := by
    rw [optimalConstant_def, hinv]
  rw [hopt, ← div_eq_inv_mul]
  exact (le_div_iff₀' (Real.sqrt_pos.mpr hlam_pos)).mpr hsqrt

/-- Main weighted Sobolev variational and eigenvalue characterization: for `k ≥ 1` and
nontrivial nonnegative `ρ ∈ L^1(0, 1)`, there is a unique normalized positive eigenpair `(v, lam)`,
`lam = (1 / Λ(k, ρ))^2` is minimal among all eigenpairs, `v` attains the Rayleigh infimum, and
every normalized minimizer `u` equals `v` or `-v` on `[0, 1]` and has strict constant sign on
`(0, 1)`. -/
theorem theorem1_weighted_sobolev {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable ρ volume 0 1)
    (hρ_nn : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ ρ x)
    (hρ_pos : 0 < ∫ x in (0 : ℝ)..1, ρ x) :
    ∃ (v : ℝ → ℝ) (lam : ℝ),
      IsEigenpair k ρ v lam ∧ 0 < lam ∧ (∀ x ∈ Ioo (0 : ℝ) 1, 0 < v x) ∧
        lam = invOptimalConstant k ρ ^ 2 ∧
        lam = (optimalConstant k ρ)⁻¹ ^ 2 ∧
        sobolevRayleighQuotient k ρ v = invOptimalConstant k ρ ∧
        (∀ (w : ℝ → ℝ) (μ' : ℝ), IsEigenpair k ρ w μ' →
          lam ≤ μ' ∧ ((∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ w x) → μ' = lam ∧ EqOn w v (Icc (0 : ℝ) 1))) ∧
        (∀ u : ℝ → ℝ, InH1k0 k u → (∫ x in (0 : ℝ)..1, |u x| * ρ x = 1) →
          sobolevRayleighQuotient k ρ u = invOptimalConstant k ρ →
            (EqOn u v (Icc (0 : ℝ) 1) ∨ EqOn u (-v) (Icc (0 : ℝ) 1)) ∧
              ((∀ x ∈ Ioo (0 : ℝ) 1, 0 < u x) ∨ (∀ x ∈ Ioo (0 : ℝ) 1, u x < 0)) ∧
              IsEigenpair k ρ u lam) := by
  obtain ⟨v, lam, hv_eig, hlam_pos, hv_pos, huniq⟩ :=
    existsUnique_positive_eigenpair hk hρ_int hρ_nn hρ_pos
  obtain ⟨v', lam', hv'_eig, _, hv'_pos, hbound, hinv⟩ :=
    exists_minimizer_and_positive_eigenpair hk hρ_int hρ_nn hρ_pos
  obtain ⟨hlam'_eq, _⟩ := huniq v' lam' hv'_eig fun x hx => (hv'_pos x hx).le
  have hinv_lam : invOptimalConstant k ρ = Real.sqrt lam := by rw [hinv, hlam'_eq]
  have hlam_sq : lam = invOptimalConstant k ρ ^ 2 := by
    rw [hinv_lam, Real.sq_sqrt hlam_pos.le]
  have hlam_opt : lam = (optimalConstant k ρ)⁻¹ ^ 2 := by
    rw [optimalConstant_def, inv_inv, hlam_sq]
  have hv_ray : sobolevRayleighQuotient k ρ v = invOptimalConstant k ρ := by
    rw [sobolevRayleighQuotient_def, hv_eig.norm_eq_one, div_one,
      integral_iteratedDeriv_sq_of_eigenpair hv_eig, hinv_lam]
  refine ⟨v, lam, hv_eig, hlam_pos, hv_pos, hlam_sq, hlam_opt, hv_ray, ?_, ?_⟩
  · intro w μ' hw_eig
    refine ⟨?_, huniq w μ' hw_eig⟩
    have hbd := hbound w hw_eig.bvp.inH1k0
    rw [hw_eig.norm_eq_one, one_pow, mul_one,
      integral_iteratedDeriv_sq_of_eigenpair hw_eig, hlam'_eq] at hbd
    exact hbd
  · intro u hu hu_norm hu_ray
    have hu_sq : ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2 = lam := by
      have hr : Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2) =
          Real.sqrt lam := by
        simpa only [sobolevRayleighQuotient_def, hu_norm, div_one, hinv_lam] using hu_ray
      have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one_mth fun _ _ => sq_nonneg _
      have := congrArg (· ^ 2) hr
      rwa [Real.sq_sqrt hnn, Real.sq_sqrt hlam_pos.le] at this
    have hu_min : ∀ w : ℝ → ℝ, InH1k0 k w → (∫ x in (0 : ℝ)..1, |w x| * ρ x = 1) →
        ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2 ≤
          ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) ^ 2 := by
      intro w hw hw_norm
      have hbd := hbound w hw
      rw [hw_norm, one_pow, mul_one, hlam'_eq] at hbd
      rw [hu_sq]
      exact hbd
    obtain ⟨_, heq_or, hsign, hu_eig⟩ :=
      minimizer_constant_sign_and_eq_eigenfunction hk hρ_int hρ_nn hv_eig hlam_pos hv_pos
        hu hu_norm hu_min
    exact ⟨heq_or, hsign, hu_eig⟩

end Papers.arxiv_2605_25637
