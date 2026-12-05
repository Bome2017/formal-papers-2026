module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, "A Modular Form Proof of
   the Irrationality of $ζ\left(3\right)$", arXiv:2607.17123, https://arxiv.org/abs/2607.17123.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2607_17123.RegionIGeometry
public import Papers.arxiv_2607_17123.RegionIMap

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Inverse Sections of $t$, Boundary Arcs, and Surjectivity of $t(q)$

Formalizes the inverse sections, boundary uniqueness, and real-axis boundary parametrization
from Proposition 4 and Figure 4 (`\label{fig:region-I-under-t}`) of Pang Ern Thang's
*A Modular Form Proof of the Irrationality of $\zeta(3)$* (`main__2_.tex`, lines 398–706),
proved under standard Lean axioms:

1. **Inverse sections**: `sI` mapping `{0 < w.im}` onto `regionI` and `sII` mapping `{w.im < 0}`
   onto `regionII`, together with uniqueness of `tauZero` in `closure regionI`, the boundary
   limits `sI w → tauZero` as `w → (√2 - 1)^4` and `qParam 1 (sI w) → 0` as `w → 0`.
2. **Global surjectivity of `tProdQ`**: `tProdQ '' Metric.ball 0 1 = Set.univ`.
3. **Boundary arcs covering `ℝ`**: `arcTau` covering `((√2 - 1)^4, (√2 + 1)^4)`, `imagUpper`
   covering `(0, (√2 - 1)^4)`, and `halfRay` covering `(-∞, 0)`.

## Source correspondence

- `main__2_.tex` (`arXiv:2607.17123v1`), Section 2, Proposition 2.4 and Figure 4 (lines 398–706).
-/

public noncomputable section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup MulAction OnePoint Set
open TauCeti.RiemannSurface Topology UpperHalfPlane
open CongruenceSubgroup
open scoped ContDiff Manifold MatrixGroups Real

namespace Papers.arxiv_2607_17123

/-! ### 5. Inverse Sections, Uniqueness of $\tau_0$, Surjectivity of $t(q)$, and Boundary Arcs -/

/-- Inverse section of `tMod` mapping `{w : ℂ | 0 < w.im}` onto `regionI`. -/
def sI (w : ℂ) : ℍ := if hw : 0 < w.im then (tMod_bijOn_regionI.surjOn hw).choose else tauZero

/-- Definitional equality for `sI`. -/
theorem sI_def (w : ℂ) :
    sI w = if hw : 0 < w.im then (tMod_bijOn_regionI.surjOn hw).choose else tauZero := by rw [sI]

/-- For `0 < w.im`, `sI w ∈ regionI`. -/
theorem sI_mem_regionI {w : ℂ} (hw : 0 < w.im) : sI w ∈ regionI := by
  rw [sI_def, dite_eq_left_of_eq_true (eq_true hw)]
  exact (tMod_bijOn_regionI.surjOn hw).choose_spec.1

/-- For `0 < w.im`, `tMod (sI w) = w`. -/
theorem tMod_sI {w : ℂ} (hw : 0 < w.im) : tMod (sI w) = w := by
  rw [sI_def, dite_eq_left_of_eq_true (eq_true hw)]
  exact (tMod_bijOn_regionI.surjOn hw).choose_spec.2

/-- For `τ ∈ regionI`, `sI (tMod τ) = τ`. -/
theorem sI_tMod {τ : ℍ} (hτ : τ ∈ regionI) : sI (tMod τ) = τ :=
  tMod_injOn_regionI (sI_mem_regionI (tMod_im_pos_of_mem_regionI hτ)) hτ
    (tMod_sI (tMod_im_pos_of_mem_regionI hτ))

/-- Inverse section of `tMod` mapping `{w : ℂ | w.im < 0}` onto `regionII`. -/
def sII (w : ℂ) : ℍ := reflUHP (sI (starRingEnd ℂ w))

/-- Definitional equality for `sII`. -/
theorem sII_def (w : ℂ) : sII w = reflUHP (sI (starRingEnd ℂ w)) := by rw [sII]

/-- For `w.im < 0`, `sII w ∈ regionII`. -/
theorem sII_mem_regionII {w : ℂ} (hw : w.im < 0) : sII w ∈ regionII := by
  rw [sII_def, reflUHP_mem_regionII_iff]; exact sI_mem_regionI (by simp; linarith)

/-- For `w.im < 0`, `tMod (sII w) = w`. -/
theorem tMod_sII {w : ℂ} (hw : w.im < 0) : tMod (sII w) = w := by
  rw [sII_def, tMod_reflUHP, tMod_sI (by simp; linarith), Complex.conj_conj]

/-- For `τ ∈ regionII`, `sII (tMod τ) = τ`. -/
theorem sII_tMod {τ : ℍ} (hτ : τ ∈ regionII) : sII (tMod τ) = τ :=
  tMod_injOn_regionII (sII_mem_regionII (tMod_im_neg_of_mem_regionII hτ)) hτ
    (tMod_sII (tMod_im_neg_of_mem_regionII hτ))

/-- `tauZero` is the unique point in `closure regionI` where `tMod τ = (√2 - 1)^4`. -/
theorem tauZero_unique_in_closure_regionI {τ : ℍ} (hτ : τ ∈ closure regionI)
    (ht : tMod τ = (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ)) : τ = tauZero := by
  rw [← tMod_tauZero, tMod_eq_iff_Gamma0_six] at ht
  obtain ⟨γ, hγ, hγτ⟩ : ∃ γ ∈ Gamma0 6, γ • τ = tauZero :=
    ht.elim id fun ⟨γ, hγ, h⟩ ↦ ⟨γ, hγ, fricke6_tauZero ▸ h⟩
  let η : SL(2, ℤ) := γ⁻¹
  have hητ : η • tauZero = τ := by rw [← hγτ, inv_smul_smul]
  obtain ⟨k, hk_eq⟩ := CongruenceSubgroup.mem_Gamma0_iff_dvd.mp (inv_mem hγ)
  let a : ℤ := η 0 0; let b : ℤ := η 0 1; let d : ℤ := η 1 1
  have hdet : a * d - b * (6 * k) = 1 := by
    have := η.det_coe; rwa [Matrix.det_fin_two, hk_eq] at this
  have hd2 : ¬ (2 : ℤ) ∣ d := fun ⟨t, hdt⟩ ↦
    (by decide : ¬ (2 : ℤ) ∣ 1)
      (hdet ▸ dvd_sub ⟨a * t, by rw [hdt]; ring⟩ ⟨b * 3 * k, by ring⟩)
  have hd_sq : 1 ≤ d ^ 2 := by
    have hd0 : d ≠ 0 := fun h ↦ by simp [h] at hd2
    rcases Int.lt_or_lt_of_ne hd0 with h | h <;> nlinarith
  let m : ℤ := d ^ 2 + 6 * k ^ 2; let p : ℤ := b * d + a * k
  have hm_pos : 0 < m := by nlinarith [sq_nonneg k]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
  let s : ℝ := Real.sqrt 6; have hs6 : s ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_ne : s ≠ 0 := by positivity
  have hs6C : (s : ℂ) ^ 2 = 6 := by exact_mod_cast hs6
  let N : ℂ := (a : ℂ) * (Complex.I / s) + b; let M : ℂ := 6 * (k : ℂ) * (Complex.I / s) + d
  let M' : ℂ := (d : ℂ) - 6 * (k : ℂ) * (Complex.I / s)
  have hMM' : M * M' = m := by
    calc M * M' = (d : ℂ) ^ 2 - 36 * (k : ℂ) ^ 2 * (Complex.I ^ 2 / (s : ℂ) ^ 2) := by
          dsimp only [M, M']; ring
      _ = m := by rw [Complex.I_sq, hs6C]; push_cast [m]; ring
  have hNM' : N * M' = p + Complex.I / s := by
    have hdetC : (a : ℂ) * d = 1 + b * (6 * k) := by exact_mod_cast (by linear_combination hdet)
    calc N * M' = (b * d - 6 * a * k * (Complex.I ^ 2 / (s : ℂ) ^ 2)) +
          (a * d - 6 * b * k) * (Complex.I / s) := by dsimp only [N, M']; ring
      _ = p + Complex.I / s := by rw [Complex.I_sq, hs6C, hdetC]; push_cast [p]; ring
  have hM_ne : M ≠ 0 :=
    fun h0 ↦ Int.cast_ne_zero.mpr hm_pos.ne' (by rw [← hMM', h0, zero_mul])
  have hτ_eq : (τ : ℂ) = (((p : ℝ) / m : ℝ) : ℂ) + Complex.I / (((m : ℝ) * s : ℝ) : ℂ) := by
    have hη10 : (η 1 0 : ℂ) = 6 * k := by exact_mod_cast hk_eq
    rw [← hητ, UpperHalfPlane.coe_specialLinearGroup_apply, coe_tauZero]
    simp only [algebraMap_int_eq, eq_intCast]
    have hlhs : ((η 0 0 : ℂ) * (Complex.I / ↑s) + (η 0 1 : ℂ)) /
        ((η 1 0 : ℂ) * (Complex.I / ↑s) + (η 1 1 : ℂ)) = N / M := by rw [hη10]
    change ((η 0 0 : ℂ) * (Complex.I / ↑s) + (η 0 1 : ℂ)) /
        ((η 1 0 : ℂ) * (Complex.I / ↑s) + (η 1 1 : ℂ)) = _
    rw [hlhs, div_eq_iff hM_ne]
    calc N = ((m : ℂ))⁻¹ * (M * M' * N) := by
          rw [hMM', inv_mul_cancel_left₀ (Int.cast_ne_zero.mpr hm_pos.ne')]
      _ = ((m : ℂ))⁻¹ * ((p + Complex.I / s) * M) := by rw [← hNM']; ring
      _ = _ := by push_cast; field_simp [hmR.ne', hs6_ne]
  have hre : (τ : ℂ).re = (p : ℝ) / m := by
    rw [hτ_eq, Complex.add_re, Complex.ofReal_re, Complex.div_ofReal_re, Complex.I_re, zero_div,
      add_zero]
  have him : (τ : ℂ).im = 1 / ((m : ℝ) * s) := by
    rw [hτ_eq, Complex.add_im, Complex.ofReal_im, Complex.div_ofReal_im, Complex.I_im, zero_add]
  have hb := mem_closure_regionI_bounds hτ
  have h0p : 0 ≤ p := by
    exact_mod_cast (div_nonneg_iff.mp (hre ▸ hb.1)).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  have h2p : 2 * p ≤ m := by
    have := (div_le_div_iff₀ hmR (by norm_num : (0 : ℝ) < 2)).mp (hre ▸ hb.2.1)
    exact_mod_cast (show (2 * p : ℝ) ≤ m by linarith)
  by_cases hk0 : k = 0
  · have had : a * d = 1 := by linear_combination hdet + b * 6 * hk0
    have hd1 : d = 1 ∨ d = -1 :=
      (Int.mul_eq_one_iff_eq_one_or_neg_one.mp had).elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)
    have hm1 : m = 1 := by rcases hd1 with h | h <;> simp [m, h, hk0]
    have hp0 : p = 0 := by omega
    refine UpperHalfPlane.coe_injective (by rw [hτ_eq, hm1, hp0, coe_tauZero]; simp [s])
  · have hk_sq : 1 ≤ k ^ 2 := by rcases Int.lt_or_lt_of_ne hk0 with h | h <;> nlinarith
    have hm7 : 7 ≤ m := by nlinarith
    have hm_sq : m ^ 2 ≤ 6 * p ^ 2 + 1 := by
      have h1 := hb.2.2.1; rw [Complex.normSq_apply, ← sq, ← sq, hre, him] at h1
      have h1' : (1 / 6 : ℝ) ≤ ((p : ℝ) ^ 2 * 6 + 1) / (6 * (m : ℝ) ^ 2) := by
        convert h1 using 1; field_simp [hmR.ne', hs6_ne]; rw [show s ^ 2 = 6 from hs6]; ring
      have := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 6) (by positivity)).mp h1'
      exact_mod_cast (show (m : ℝ) ^ 2 ≤ 6 * (p : ℝ) ^ 2 + 1 by linarith)
    have hprod : (3 * p - m) * (m - 2 * p) ≤ 1 := by
      have h2 := hb.2.2.2; rw [normSq_sub_five_twelfths, hre, him] at h2
      have h2' : (1 / 144 : ℝ) ≤ ((12 * (p : ℝ) - 5 * m) ^ 2 + 24) / (144 * (m : ℝ) ^ 2) := by
        convert h2 using 1; field_simp [hmR.ne', hs6_ne]; rw [show s ^ 2 = 6 from hs6]; ring
      have := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 144) (by positivity)).mp h2'
      have hmulZ : m ^ 2 ≤ (12 * p - 5 * m) ^ 2 + 24 := by
        exact_mod_cast (show (m : ℝ) ^ 2 ≤ (12 * (p : ℝ) - 5 * m) ^ 2 + 24 by linarith)
      linarith
    have h3p : 1 ≤ 3 * p - m := by_contra fun hle ↦ by
      have hp3 : 3 * p ≤ m := by omega
      have h9 : 9 * p ^ 2 ≤ m ^ 2 := by nlinarith
      have hp0 : p = 0 := by nlinarith
      rw [hp0] at hm_sq; nlinarith
    have hm2p : 1 ≤ m - 2 * p := by_contra fun hle ↦ by
      have heq : m = 2 * p := by omega
      have hdvd : (2 : ℤ) ∣ d * d :=
        ⟨p - 3 * k ^ 2,
          by linear_combination (show m = d ^ 2 + 6 * k ^ 2 from rfl).symm + heq⟩
      rcases Int.Prime.dvd_mul' (p := 2) (by decide) hdvd with h | h <;> exact hd2 h
    nlinarith

/-- As `w → (√2 - 1)^4` from the upper half-plane, `sI w → tauZero`. -/
theorem sI_tendsto_tauZero :
    Tendsto sI (𝓝[{w : ℂ | 0 < w.im}] (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ)) (𝓝 tauZero) := by
  let w₀ : ℂ := (((Real.sqrt 2 - 1) ^ 4 : ℝ) : ℂ)
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr <| by
    rw [Complex.ofReal_ne_zero]; refine pow_ne_zero 4 (sub_ne_zero.mpr ?_)
    have : (1 : ℝ) < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  obtain ⟨δ, hδ, hδ_le⟩ := exists_im_ge_of_mem_closure_norm_le (2 * ‖w₀‖)
  obtain ⟨B, hB_ge⟩ := exists_im_le_of_norm_ge (by positivity : 0 < ‖w₀‖ / 2)
  rw [tendsto_nhds]; intro U hU_open htau_mem
  have hcl_im : IsClosed (tMod '' (KRegionI B δ \ U)) :=
    (((isCompact_KRegionI B δ hδ).diff hU_open).image
      tMod_mdifferentiable.continuous).isClosed
  have hw₀_nmem : w₀ ∉ tMod '' (KRegionI B δ \ U) := fun ⟨τ, ⟨hτK, hτU⟩, hτw⟩ ↦
    hτU (tauZero_unique_in_closure_regionI (mem_KRegionI_iff.mp hτK).1 hτw ▸ htau_mem)
  refine mem_nhdsWithin.mpr ⟨(tMod '' (KRegionI B δ \ U))ᶜ ∩ Metric.ball w₀ (‖w₀‖ / 2),
    hcl_im.isOpen_compl.inter Metric.isOpen_ball, ⟨hw₀_nmem, Metric.mem_ball_self (by positivity)⟩,
    ?_⟩
  rintro w ⟨⟨hw_nmem, hw_ball⟩, hw_im⟩; rw [Metric.mem_ball, dist_eq_norm] at hw_ball
  have hw_le : ‖w‖ ≤ 2 * ‖w₀‖ :=
    (norm_add_le (w - w₀) w₀ |>.trans_eq' (by ring_nf)).trans (by linarith)
  have hw_ge : ‖w₀‖ / 2 ≤ ‖w‖ := by
    have := norm_sub_norm_le w₀ w; rw [norm_sub_rev] at this; linarith
  have hs_cl : sI w ∈ closure regionI := subset_closure (sI_mem_regionI hw_im)
  by_contra hsU
  exact hw_nmem ⟨sI w, ⟨mem_KRegionI_iff.mpr
    ⟨hs_cl, hδ_le _ hs_cl (by rw [tMod_sI hw_im]; exact hw_le),
      hB_ge _ (by rw [tMod_sI hw_im]; exact hw_ge)⟩, hsU⟩, tMod_sI hw_im⟩

/-- As `w → 0` from the upper half-plane, `qParam 1 (sI w) → 0`. -/
theorem qParam_sI_tendsto_zero :
    Tendsto (fun w : ℂ ↦ Function.Periodic.qParam 1 (sI w))
      (𝓝[{w : ℂ | 0 < w.im}] 0) (𝓝 0) := by
  refine ((TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty one_pos).mono_right
    nhdsWithin_le_nhds).comp ?_
  rw [UpperHalfPlane.atImInfty, tendsto_comap_iff, tendsto_atTop]; intro B
  obtain ⟨δ, hδ, hδ_le⟩ := exists_im_ge_of_mem_closure_norm_le 1
  have hKcl : IsClosed (tMod '' KRegionI B δ) :=
    ((isCompact_KRegionI B δ hδ).image tMod_mdifferentiable.continuous).isClosed
  have h0_nmem : (0 : ℂ) ∉ tMod '' KRegionI B δ := fun ⟨τ, _, h0⟩ ↦ tMod_ne_zero τ h0
  refine mem_nhdsWithin.mpr ⟨(tMod '' KRegionI B δ)ᶜ ∩ Metric.ball (0 : ℂ) 1,
    hKcl.isOpen_compl.inter Metric.isOpen_ball, ⟨h0_nmem, Metric.mem_ball_self zero_lt_one⟩, ?_⟩
  rintro w ⟨⟨hw_nmem, hw_ball⟩, hw_im⟩; rw [Metric.mem_ball, dist_zero_right] at hw_ball
  have hs_cl : sI w ∈ closure regionI := subset_closure (sI_mem_regionI hw_im)
  by_contra hlt
  exact hw_nmem ⟨sI w, mem_KRegionI_iff.mpr
    ⟨hs_cl, hδ_le _ hs_cl (by rw [tMod_sI hw_im]; exact hw_ball.le),
      by rw [UpperHalfPlane.coe_im]; exact le_of_not_ge hlt⟩, tMod_sI hw_im⟩

/-- `tProdQ` maps the open unit disc onto all of `ℂ`. -/
theorem tProdQ_surj : tProdQ '' Metric.ball (0 : ℂ) 1 = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun w ↦ ?_
  by_cases hw0 : w = 0
  · exact ⟨0, Metric.mem_ball_self zero_lt_one, by rw [tProdQ_zero, hw0]⟩
  · let P : Polynomial ℂ :=
      Polynomial.C 9 * Polynomial.X ^ 2 - Polynomial.C (1 + w) * Polynomial.X + Polynomial.C w
    have hP2 : P.coeff 2 = 9 := by
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    obtain ⟨Y, hYroot⟩ := Complex.exists_root <| lt_of_lt_of_le (by norm_num : (0 : WithBot ℕ) < 2)
      (Polynomial.le_degree_of_ne_zero (by rw [hP2]; norm_num))
    have hYeq : 9 * Y ^ 2 - (1 + w) * Y + w = 0 := by
      simpa [P, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using hYroot
    have hY0 : Y ≠ 0 := fun h ↦ hw0 (by rw [h] at hYeq; linear_combination hYeq)
    have hY1 : Y ≠ 1 := fun h ↦ by
      rw [h] at hYeq; exact absurd (by linear_combination hYeq : (8 : ℂ) = 0) (by norm_num)
    have hY9 : Y ≠ 1 / 9 := fun h ↦ hw0 (by rw [h] at hYeq; linear_combination 9 / 8 * hYeq)
    obtain ⟨x, hx⟩ := yBiholomorph.surjective (Y : OnePoint ℂ)
    have hMx : yMero x = (Y : OnePoint ℂ) := by simpa [yBiholomorph_apply] using hx
    cases x with
    | ofCusp C =>
      rcases cuspOrbit_Gamma0_six_eq C with rfl | rfl | rfl | rfl
      · exact absurd (OnePoint.coe_injective (yMero_cuspInfty ▸ hMx)).symm hY0
      · exact absurd (OnePoint.coe_injective (yMero_cuspZero ▸ hMx)).symm hY9
      · exact absurd (yMero_cuspHalf ▸ hMx).symm (OnePoint.coe_ne_infty Y)
      · exact absurd (OnePoint.coe_injective (yMero_cuspThird ▸ hMx)).symm hY1
    | ofQuotient p =>
      induction p using Quotient.inductionOn with
      | h τ =>
        rw [yMero_ofQuotient_mk] at hMx
        exact ⟨Function.Periodic.qParam 1 τ,
          by simpa [Metric.mem_ball, dist_zero_right] using
            Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos,
          by rw [← tMod_eq_tProdQ, tMod_eq_yMod, OnePoint.coe_injective hMx,
            div_eq_iff (sub_ne_zero.mpr hY1.symm)]; linear_combination -hYeq⟩

/-- Circular boundary arc `θ ↦ exp(iθ) / √6` connecting `tauOne` to `tauZero`. -/
def arcTau (θ : ℝ) : ℍ := UpperHalfPlane.ofComplex (Complex.exp (Complex.I * θ) / Real.sqrt 6)

/-- Definitional equality for `arcTau`. -/
theorem arcTau_def (θ : ℝ) :
    arcTau θ = UpperHalfPlane.ofComplex (Complex.exp (Complex.I * θ) / Real.sqrt 6) := by
  rw [arcTau]

/-- Complex coordinate formula for `arcTau θ` (`0 < θ < π`). -/
theorem coe_arcTau {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    (arcTau θ : ℂ) = Complex.exp (Complex.I * θ) / Real.sqrt 6 := by
  refine coe_ofComplex_eq ?_
  rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I, Complex.div_ofReal_im]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
    Complex.ofReal_re, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi h0 hpi) (Real.sqrt_pos.mpr (by norm_num))

private lemma arcTau_coords {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    (arcTau θ : ℂ).re = Real.cos θ / Real.sqrt 6 ∧
      (arcTau θ : ℂ).im = Real.sin θ / Real.sqrt 6 ∧ Complex.normSq (arcTau θ : ℂ) = 1 / 6 := by
  have heq : (arcTau θ : ℂ) = ((Real.cos θ / Real.sqrt 6 : ℝ) : ℂ) +
      Complex.I * ((Real.sin θ / Real.sqrt 6 : ℝ) : ℂ) := by
    rw [coe_arcTau h0 hpi, mul_comm Complex.I _, Complex.exp_ofReal_mul_I]; push_cast; ring
  have hre : (arcTau θ : ℂ).re = Real.cos θ / Real.sqrt 6 := by
    rw [heq]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]; ring
  have him : (arcTau θ : ℂ).im = Real.sin θ / Real.sqrt 6 := by
    rw [heq]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re]; ring
  refine ⟨hre, him, ?_⟩
  rw [Complex.normSq_apply, ← sq, ← sq, hre, him, div_pow, div_pow, ← add_div,
    Real.cos_sq_add_sin_sq, Real.sq_sqrt (by norm_num)]

/-- `arcTau (π / 2) = tauZero`. -/
theorem arcTau_half_pi : arcTau (Real.pi / 2) = tauZero := by
  rw [arcTau_def, tauZero_def]; congr 2
  rw [mul_comm Complex.I _, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I]

private lemma arcsin_fifth_pos : 0 < Real.arcsin (1 / 5) := Real.arcsin_pos.mpr (by norm_num)
private lemma arcsin_fifth_lt : Real.arcsin (1 / 5) < Real.pi / 2 :=
  Real.arcsin_lt_pi_div_two.mpr (by norm_num)
private lemma cos_arcsin_fifth : Real.cos (Real.arcsin (1 / 5)) = 2 * Real.sqrt 6 / 5 := by
  rw [Real.cos_arcsin, show (1 : ℝ) - (1 / 5) ^ 2 = (2 / 5) ^ 2 * 6 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring

/-- `arcTau (arcsin (1 / 5)) = tauOne`. -/
theorem arcTau_arcsin : arcTau (Real.arcsin (1 / 5)) = tauOne := by
  have hc := arcTau_coords arcsin_fifth_pos (arcsin_fifth_lt.trans (by linarith [Real.pi_pos]))
  apply UpperHalfPlane.coe_injective; apply Complex.ext
  · rw [hc.1, cos_arcsin_fifth, tauOne_coords.1]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']
  · rw [hc.2.1, Real.sin_arcsin (by norm_num) (by norm_num), tauOne_coords.2]; ring

/-- For `θ ∈ [arcsin(1/5), π/2]`, `arcTau θ ∈ closure regionI`. -/
theorem arcTau_mem_closure_regionI {θ : ℝ}
    (hθ : θ ∈ Icc (Real.arcsin (1 / 5)) (Real.pi / 2)) : arcTau θ ∈ closure regionI := by
  have h0 : 0 < θ := lt_of_lt_of_le arcsin_fifth_pos hθ.1
  have hpi : θ < Real.pi := lt_of_le_of_lt hθ.2 (by linarith [Real.pi_pos])
  have hc := arcTau_coords h0 hpi
  have hcos0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ.2⟩
  have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi arcsin_fifth_pos.le hpi.le hθ.1
  refine mem_closure_regionI_of_arc_coords (by rw [hc.1]; positivity) ?_ hc.2.2
  rw [hc.1, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith [hcos_le, cos_arcsin_fifth]

/-- On the arc `|τ| = 1 / √6`, `fricke6 (arcTau θ) = reflUHP (arcTau θ)`. -/
theorem fricke6_arcTau {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    fricke6 (arcTau θ) = reflUHP (arcTau θ) := by
  have hmul : (arcTau θ : ℂ) * starRingEnd ℂ (arcTau θ : ℂ) = 1 / 6 := by
    rw [Complex.mul_conj, (arcTau_coords h0 hpi).2.2]; norm_num
  apply UpperHalfPlane.coe_injective
  rw [coe_fricke6, coe_reflUHP, div_eq_iff (mul_ne_zero (by norm_num) (arcTau θ).ne_zero)]
  linear_combination 6 * hmul

private lemma continuousOn_re_tMod_arcTau :
    ContinuousOn (fun α : ℝ ↦ (tMod (arcTau α)).re) (Icc (Real.arcsin (1 / 5)) (Real.pi / 2)) := by
  refine Complex.continuous_re.comp_continuousOn <|
    tMod_mdifferentiable.continuous.comp_continuousOn <|
      cont_ofComplex (by fun_prop) fun α hα ↦ ?_
  rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I, Complex.div_ofReal_im]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
    Complex.ofReal_re, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le arcsin_fifth_pos hα.1)
    (lt_of_le_of_lt hα.2 (by linarith [Real.pi_pos]))) (Real.sqrt_pos.mpr (by norm_num))

/-- For `θ ∈ (arcsin(1/5), π/2)`, `tMod (arcTau θ)` is real in `((√2 - 1)^4, (√2 + 1)^4)`. -/
theorem tMod_arcTau_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (Real.arcsin (1 / 5)) (Real.pi / 2)) :
    (tMod (arcTau θ)).im = 0 ∧
      (tMod (arcTau θ)).re ∈ Ioo ((Real.sqrt 2 - 1) ^ 4) ((Real.sqrt 2 + 1) ^ 4) := by
  have him0 : ∀ ⦃α : ℝ⦄, 0 < α → α < Real.pi → (tMod (arcTau α)).im = 0 := fun α h0 hpi ↦ by
    rw [← Complex.conj_eq_iff_im, ← tMod_reflUHP, ← fricke6_arcTau h0 hpi, tMod_fricke6]
  refine ⟨him0 (lt_trans arcsin_fifth_pos hθ.1) (lt_trans hθ.2 (by linarith [Real.pi_pos])), ?_⟩
  have hne_end : ∀ α ∈ Ioo (Real.arcsin (1 / 5)) (Real.pi / 2),
      (tMod (arcTau α)).re ≠ (Real.sqrt 2 - 1) ^ 4 ∧
        (tMod (arcTau α)).re ≠ (Real.sqrt 2 + 1) ^ 4 := fun α hα ↦ by
    have hα0 : 0 < α := lt_trans arcsin_fifth_pos hα.1
    have hαpi : α < Real.pi := lt_trans hα.2 (by linarith [Real.pi_pos])
    have hc := arcTau_coords hα0 hαpi
    have hcos_lt := Real.cos_lt_cos_of_nonneg_of_le_pi arcsin_fifth_pos.le hαpi.le hα.1
    have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα.2⟩
    have hs6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    let x : ℝ := (arcTau α : ℂ).re; let y : ℝ := (arcTau α : ℂ).im
    have hx_pos : 0 < x := by change 0 < (arcTau α : ℂ).re; rw [hc.1]; positivity
    have hx_lt : x < 2 / 5 := by
      change (arcTau α : ℂ).re < 2 / 5; rw [hc.1, div_lt_iff₀ hs6]
      linarith [hcos_lt, cos_arcsin_fifth]
    have hτ_ne : arcTau α ≠ tauZero := fun h ↦ by
      have hre := congrArg (fun z : ℍ ↦ (z : ℂ).re) h
      change x = (tauZero : ℂ).re at hre
      rw [coe_tauZero, Complex.div_ofReal_re, Complex.I_re, zero_div] at hre; linarith
    have hw2_cl : w2Smul (arcTau α) ∈ closure regionI := by
      have hxy : x ^ 2 + y ^ 2 = 1 / 6 := by rw [← hc.2.2, Complex.normSq_apply, ← sq, ← sq]
      have hden_pos : 0 < 10 - 24 * x := by linarith
      have hden_eq : Complex.normSq (6 * (arcTau α : ℂ) - 2) = 10 - 24 * x := by
        rw [show (6 : ℂ) * (arcTau α : ℂ) - 2 =
            ((6 : ℤ) : ℂ) * (arcTau α : ℂ) + ((-2 : ℤ) : ℂ) by push_cast; ring, normSq_linear]
        norm_num; change 36 * (x ^ 2 + y ^ 2) - 24 * x + 4 = 10 - 24 * x
        linear_combination 36 * hxy
      have hns1 : Complex.normSq (2 * (arcTau α : ℂ) - 1) = (10 - 24 * x) / 6 := by
        rw [show (2 : ℂ) * (arcTau α : ℂ) - 1 =
            ((2 : ℤ) : ℂ) * (arcTau α : ℂ) + ((-1 : ℤ) : ℂ) by push_cast; ring, normSq_linear]
        norm_num; change 4 * (x ^ 2 + y ^ 2) - 4 * x + 1 = (10 - 24 * x) / 6
        linear_combination 4 * hxy
      have hre_w2 : (w2Smul (arcTau α) : ℂ).re = (4 - 10 * x) / (10 - 24 * x) := by
        rw [coe_w2Smul, Complex.div_re, hden_eq]; simp only [Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re,
          Complex.one_im, zero_mul, sub_zero, add_zero, ← add_div]
        congr 1
        change (2 * x - 1) * (6 * x - 2) + (2 * y) * (6 * y) = _
        linear_combination 12 * hxy
      exact mem_closure_regionI_of_arc_coords
        (by rw [hre_w2]; exact div_nonneg (by linarith) hden_pos.le)
        (by rw [hre_w2, div_le_iff₀ hden_pos]; linarith)
        (by rw [coe_w2Smul, Complex.normSq_div, hns1, hden_eq]; field_simp [hden_pos.ne'])
    have hw2_ne : w2Smul (arcTau α) ≠ tauZero := fun h ↦ by
      have h1 := congrArg w2Smul h; rw [w2Smul_w2Smul, w2Smul_tauZero] at h1
      have hre := congrArg (fun z : ℍ ↦ (z : ℂ).re) h1; rw [tauOne_coords.1] at hre
      change x = 2 / 5 at hre; linarith
    have him := him0 hα0 hαpi
    refine ⟨fun hre ↦ hτ_ne (tauZero_unique_in_closure_regionI
      (arcTau_mem_closure_regionI ⟨hα.1.le, hα.2.le⟩)
      (Complex.ext (by rw [hre, Complex.ofReal_re]) (by rw [him, Complex.ofReal_im]))),
      fun hre ↦ hw2_ne (tauZero_unique_in_closure_regionI hw2_cl ?_)⟩
    have ht_eq : tMod (arcTau α) = (((Real.sqrt 2 + 1) ^ 4 : ℝ) : ℂ) :=
      Complex.ext (by rw [hre, Complex.ofReal_re]) (by rw [him, Complex.ofReal_im])
    rw [tMod_w2Smul, ht_eq, ← tMod_tauOne, ← w2Smul_tauZero, tMod_w2Smul, inv_inv,
      tMod_tauZero]
  have hga : (tMod (arcTau (Real.arcsin (1 / 5)))).re = (Real.sqrt 2 + 1) ^ 4 := by
    rw [arcTau_arcsin, tMod_tauOne, Complex.ofReal_re]
  have hgb : (tMod (arcTau (Real.pi / 2))).re = (Real.sqrt 2 - 1) ^ 4 := by
    rw [arcTau_half_pi, tMod_tauZero, Complex.ofReal_re]
  have hlt12 : (Real.sqrt 2 - 1) ^ 4 < (Real.sqrt 2 + 1) ^ 4 := by
    have : (1 : ℝ) < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    gcongr; linarith
  refine ⟨by_contra fun hle ↦ ?_, by_contra fun hge ↦ ?_⟩
  · obtain ⟨α, hα, hαeq⟩ := intermediate_value_Icc' hθ.1.le
      (continuousOn_re_tMod_arcTau.mono (Icc_subset_Icc_right hθ.2.le))
      ⟨not_lt.mp hle, hga.symm ▸ hlt12.le⟩
    dsimp only at hαeq
    exact (hne_end α ⟨lt_of_le_of_ne hα.1 fun h ↦ by rw [← h, hga] at hαeq; linarith,
      lt_of_le_of_lt hα.2 hθ.2⟩).1 hαeq
  · obtain ⟨α, hα, hαeq⟩ := intermediate_value_Icc' hθ.2.le
      (continuousOn_re_tMod_arcTau.mono (Icc_subset_Icc_left hθ.1.le))
      ⟨hgb.symm ▸ hlt12.le, not_lt.mp hge⟩
    dsimp only at hαeq
    exact (hne_end α ⟨lt_of_lt_of_le hθ.1 hα.1,
      lt_of_le_of_ne hα.2 fun h ↦ by rw [h, hgb] at hαeq; linarith⟩).2 hαeq

/-- Every `x ∈ ((√2 - 1)^4, (√2 + 1)^4)` is attained on the circular arc `arcTau`. -/
theorem exists_arcTau_tMod_eq :
    ∀ x : ℝ, x ∈ Ioo ((Real.sqrt 2 - 1) ^ 4) ((Real.sqrt 2 + 1) ^ 4) →
      ∃ θ ∈ Ioo (Real.arcsin (1 / 5)) (Real.pi / 2), tMod (arcTau θ) = (x : ℂ) := by
  intro x hx
  have hga : (tMod (arcTau (Real.arcsin (1 / 5)))).re = (Real.sqrt 2 + 1) ^ 4 := by
    rw [arcTau_arcsin, tMod_tauOne, Complex.ofReal_re]
  have hgb : (tMod (arcTau (Real.pi / 2))).re = (Real.sqrt 2 - 1) ^ 4 := by
    rw [arcTau_half_pi, tMod_tauZero, Complex.ofReal_re]
  obtain ⟨θ, hθ, hθeq⟩ := intermediate_value_Icc' arcsin_fifth_lt.le
    continuousOn_re_tMod_arcTau ⟨hgb.symm ▸ hx.1.le, hga.symm ▸ hx.2.le⟩
  dsimp only at hθeq
  have hθ_in : θ ∈ Ioo (Real.arcsin (1 / 5)) (Real.pi / 2) :=
    ⟨lt_of_le_of_ne hθ.1 fun h ↦ by rw [← h, hga] at hθeq; linarith [hx.2],
      lt_of_le_of_ne hθ.2 fun h ↦ by rw [h, hgb] at hθeq; linarith [hx.1]⟩
  exact ⟨θ, hθ_in, Complex.ext hθeq (by rw [(tMod_arcTau_mem_Ioo hθ_in).1, Complex.ofReal_im])⟩

private lemma sq_ge_one_sixth {y : ℝ} (hy : 1 / Real.sqrt 6 ≤ y) : 1 / 6 ≤ y ^ 2 := by
  have : 0 ≤ 1 / Real.sqrt 6 := by positivity
  have hsq : (1 / Real.sqrt 6) ^ 2 ≤ y ^ 2 := by nlinarith
  rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq

/-- For `1 / √6 ≤ y`, `imagUpper y ∈ closure regionI`. -/
theorem imagUpper_mem_closure_regionI {y : ℝ} (hy : 1 / Real.sqrt 6 ≤ y) :
    imagUpper y ∈ closure regionI := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hy_sq := sq_ge_one_sixth hy
  refine mem_closure_regionI_of_tendsto (f := fun t : ℝ ↦ (t : ℂ) + Complex.I * y)
    (by fun_prop) (by rw [coe_imagUpper hy_pos]; simp) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have hre : ((t : ℂ) + Complex.I * y).re = t := by simp
  have him : ((t : ℂ) + Complex.I * y).im = y := by simp
  rw [normSq_sub_five_twelfths, Complex.normSq_apply, hre, him, ← sq]
  exact ⟨ht.1, ht.2, by nlinarith [ht.1], by nlinarith [sq_nonneg (t - 5 / 12)]⟩

/-- `reflUHP (imagUpper y) = imagUpper y` for `y > 0`. -/
theorem reflUHP_imagUpper {y : ℝ} (hy : 0 < y) : reflUHP (imagUpper y) = imagUpper y := by
  ext; rw [coe_reflUHP, coe_imagUpper hy]; simp

/-- For `y > 1 / √6`, `normSq (imagUpper y) > 1 / 6`. -/
theorem normSq_imagUpper_gt {y : ℝ} (hy : 1 / Real.sqrt 6 < y) :
    (1 / 6 : ℝ) < Complex.normSq (imagUpper y : ℂ) := by
  have h0 : (0 : ℝ) ≤ 1 / Real.sqrt 6 := by positivity
  have hsq : (1 / Real.sqrt 6) ^ 2 < y ^ 2 := by nlinarith
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
  rwa [coe_imagUpper (lt_trans (by positivity) hy), Complex.normSq_mul, Complex.normSq_I,
    one_mul, Complex.normSq_ofReal, ← sq]

/-- For `y ≥ 1 / √6`, `normSq (imagUpper y - 5 / 12) > 1 / 144`. -/
theorem normSq_imagUpper_sub_five_twelfths_gt {y : ℝ} (hy : 1 / Real.sqrt 6 ≤ y) :
    (1 / 144 : ℝ) < Complex.normSq ((imagUpper y : ℂ) - 5 / 12) := by
  have hy_sq := sq_ge_one_sixth hy
  rw [coe_imagUpper (lt_of_lt_of_le (by positivity) hy), normSq_sub_five_twelfths]
  simp; linarith

/-- For `y ≥ 1 / √6`, `normSq (imagUpper y + 5 / 12) > 1 / 144`. -/
theorem normSq_imagUpper_add_five_twelfths_gt {y : ℝ} (hy : 1 / Real.sqrt 6 ≤ y) :
    (1 / 144 : ℝ) < Complex.normSq ((imagUpper y : ℂ) + 5 / 12) := by
  have hy_sq := sq_ge_one_sixth hy
  rw [coe_imagUpper (lt_of_lt_of_le (by positivity) hy), normSq_add_five_twelfths]
  simp; linarith

/-- Every `x ∈ (0, (√2 - 1)^4)` is attained on the upper imaginary ray `imagUpper`. -/
theorem exists_imagUpper_tMod_eq :
    ∀ x : ℝ, x ∈ Ioo (0 : ℝ) ((Real.sqrt 2 - 1) ^ 4) →
      ∃ y > 1 / Real.sqrt 6, tMod (imagUpper y) = (x : ℂ) := by
  intro x hx
  have hreal : ∀ y : ℝ, 0 < y → (tMod (imagUpper y)).im = 0 := fun y hy ↦ by
    rw [← Complex.conj_eq_iff_im, ← tMod_reflUHP, reflUHP_imagUpper hy]
  have him : Tendsto imagUpper atTop atImInfty :=
    (ray_tendsto_atImInfty 0).congr fun y ↦ by simp [imagUpper_apply]
  have hlim : Tendsto (fun y : ℝ ↦ (tMod (imagUpper y)).re) atTop (𝓝 0) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tMod_tendsto_atImInfty_zero.comp him)
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hx.1))
  let Y : ℝ := max (1 / Real.sqrt 6 + 1) Y0
  have hga : (tMod (imagUpper (1 / Real.sqrt 6))).re = (Real.sqrt 2 - 1) ^ 4 := by
    rw [show imagUpper (1 / Real.sqrt 6) = tauZero by
      rw [imagUpper_apply, tauZero_def]; congr 2; push_cast; ring, tMod_tauZero, Complex.ofReal_re]
  have hcont : ContinuousOn (fun y : ℝ ↦ (tMod (imagUpper y)).re) (Icc (1 / Real.sqrt 6) Y) := by
    have heq : (fun y : ℝ ↦ (tMod (imagUpper y)).re) =
        fun y : ℝ ↦ (tMod (UpperHalfPlane.ofComplex (Complex.I * y))).re :=
      funext fun y ↦ by rw [imagUpper_apply]
    rw [heq]
    exact Complex.continuous_re.comp_continuousOn <|
      tMod_mdifferentiable.continuous.comp_continuousOn <|
        cont_ofComplex (by fun_prop) fun y hy ↦ by
          simpa [Complex.mul_im] using lt_of_lt_of_le (by positivity) hy.1
  obtain ⟨y, hy, hyeq⟩ := intermediate_value_Icc'
    (le_trans (by linarith) (le_max_left (1 / Real.sqrt 6 + 1) Y0))
    hcont ⟨(hY0 Y (le_max_right _ _)).le, hga.symm ▸ hx.2.le⟩
  dsimp only at hyeq
  have hy_gt : 1 / Real.sqrt 6 < y :=
    lt_of_le_of_ne hy.1 fun h ↦ by rw [← h, hga] at hyeq; linarith [hx.2]
  exact ⟨y, hy_gt,
    Complex.ext hyeq (by rw [hreal y (lt_trans (by positivity) hy_gt), Complex.ofReal_im])⟩

/-- Right vertical boundary ray `y ↦ 1 / 2 + i * y`. -/
def halfRay (y : ℝ) : ℍ := UpperHalfPlane.ofComplex (1 / 2 + Complex.I * y)

/-- Definitional equality for `halfRay`. -/
theorem halfRay_def (y : ℝ) :
    halfRay y = UpperHalfPlane.ofComplex (1 / 2 + Complex.I * y) := by rw [halfRay]

/-- Complex coordinate formula for `halfRay y` (`y > 0`). -/
@[simp] theorem coe_halfRay {y : ℝ} (hy : 0 < y) : (halfRay y : ℂ) = 1 / 2 + Complex.I * y :=
  coe_ofComplex_eq (by simpa using hy)

/-- For `y > 0`, `halfRay y ∈ closure regionI`. -/
theorem halfRay_mem_closure_regionI {y : ℝ} (hy : 0 < y) : halfRay y ∈ closure regionI := by
  refine mem_closure_regionI_of_tendsto (f := fun t : ℝ ↦ 1 / 2 - t + Complex.I * y)
    (by fun_prop) (by rw [coe_halfRay hy]; simp) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 12)
    (by positivity : 0 < 3 * y ^ 2))] with t ht
  have ht12 := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have hty := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have hre : (1 / 2 - (t : ℂ) + Complex.I * y).re = 1 / 2 - t := by simp
  have him : (1 / 2 - (t : ℂ) + Complex.I * y).im = y := by simp
  rw [normSq_sub_five_twelfths, Complex.normSq_apply, hre, him, ← sq]
  exact ⟨by linarith, by linarith [ht.1], by nlinarith, by nlinarith [sq_nonneg t]⟩

/-- `reflUHP (halfRay y) = (-1 : ℝ) +ᵥ halfRay y` for `y > 0`. -/
theorem reflUHP_halfRay {y : ℝ} (hy : 0 < y) :
    reflUHP (halfRay y) = (-1 : ℝ) +ᵥ halfRay y := by
  ext; rw [coe_reflUHP, UpperHalfPlane.coe_vadd, coe_halfRay hy]
  simp only [map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  push_cast; ring

/-- On the ray `Re τ = 1/2`, `tMod (halfRay y)` is real and strictly negative for all `y > 0`. -/
theorem tMod_halfRay_neg {y : ℝ} (hy : 0 < y) :
    (tMod (halfRay y)).im = 0 ∧ (tMod (halfRay y)).re < 0 := by
  let r : ℝ := Real.exp (-2 * Real.pi * y); have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hq : Function.Periodic.qParam 1 (halfRay y) = ((-r : ℝ) : ℂ) := by
    change Complex.exp (2 * ↑Real.pi * Complex.I * (halfRay y : ℂ) / 1) = _
    rw [coe_halfRay hy, div_one,
      show 2 * ↑Real.pi * Complex.I * (1 / 2 + Complex.I * (y : ℂ)) =
        ↑Real.pi * Complex.I + ((-2 * Real.pi * y : ℝ) : ℂ) by
        calc _ = ↑Real.pi * Complex.I + 2 * ↑Real.pi * (y : ℂ) * Complex.I ^ 2 := by ring
          _ = _ := by rw [Complex.I_sq]; push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    dsimp only [r]; push_cast; ring
  have hnr : ‖((-r : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonpos (by linarith), neg_neg]; exact hr1
  have him0 : (tMod (halfRay y)).im = 0 := by
    rw [tMod_eq_tProdQ, hq, ← Complex.conj_eq_iff_im, ← tProdQ_conj hnr, Complex.conj_ofReal]
  refine ⟨him0, ?_⟩
  let g : ℕ → ℝ := fun n ↦ (1 - (-r) ^ (6 * n + 1)) ^ 12 * (1 - (-r) ^ (6 * n + 5)) ^ 12
  have hsum : ∀ c : ℕ, Multipliable fun n : ℕ ↦ 1 - (-r) ^ (6 * n + c) := fun c ↦
    multipliable_one_sub_of_summable (((summable_geometric_of_lt_one (pow_nonneg hr0.le 6)
      (pow_lt_one₀ hr0.le hr1 (by decide))).mul_left (r ^ c)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ le_of_eq <| by
        rw [Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos hr0, pow_add,
          mul_comm (r ^ (6 * n)) (r ^ c), pow_mul])
  have hm : Multipliable g := ((hsum 1).pow 12).mul ((hsum 5).pow 12)
  have hprod_eq : (∏' n : ℕ, (g n : ℂ)) = ((∏' n : ℕ, g n : ℝ) : ℂ) := by
    simpa using (hm.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
  have hC : tMod (halfRay y) = ((-r * ∏' n : ℕ, g n : ℝ) : ℂ) := by
    rw [tMod_eq_tProdQ, hq, tProdQ_apply, Complex.ofReal_mul, ← hprod_eq]
    congr 1; exact tprod_congr fun n ↦ by simp [g]
  have hre : (tMod (halfRay y)).re = (-r) * ∏' n : ℕ, g n := by rw [hC, Complex.ofReal_re]
  have hge0 : 0 ≤ ∏' n : ℕ, g n := ge_of_tendsto hm.hasProd.tendsto_prod_nat
    (Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun n _ ↦
      mul_nonneg (Even.pow_nonneg (by decide) _) (Even.pow_nonneg (by decide) _))
  have hne0 : ∏' n : ℕ, g n ≠ 0 := fun h0 ↦ tMod_ne_zero _
    (Complex.ext (by rw [hre, h0, mul_zero]; rfl) him0)
  rw [hre]; exact mul_neg_of_neg_of_pos (by linarith) (lt_of_le_of_ne hge0 hne0.symm)

/-- Every `x < 0` is attained on the vertical boundary ray `halfRay`. -/
theorem exists_halfRay_tMod_eq : ∀ x < (0 : ℝ), ∃ y > 0, tMod (halfRay y) = (x : ℂ) := by
  intro x hx
  have him : Tendsto halfRay atTop atImInfty :=
    (ray_tendsto_atImInfty (1 / 2)).congr fun y ↦ by simp [halfRay]
  have hlim0 : Tendsto (fun y : ℝ ↦ (tMod (halfRay y)).re) atTop (𝓝 0) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tMod_tendsto_atImInfty_zero.comp him)
  obtain ⟨Y2, hY2⟩ := eventually_atTop.mp (hlim0.eventually (lt_mem_nhds hx))
  let y₂ : ℝ := max 1 Y2
  have hhalf_tend : Tendsto (fun y : ℝ ↦ (tMod (halfRay y) : OnePoint ℂ)) (𝓝[>] 0) (𝓝 ∞) := by
    refine tMod_tendsto_infty_at_half.comp (tendsto_comap_iff.mpr <|
      tendsto_nhdsWithin_iff.mpr
        ⟨?_, eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun y (hy : 0 < y) ↦
          ⟨halfRay y, halfRay_mem_closure_regionI hy, rfl⟩)⟩)
    have hlim_c : Tendsto (fun y : ℝ ↦ (1 / 2 : ℂ) + Complex.I * (y : ℂ))
        (𝓝[>] 0) (𝓝 (1 / 2)) := by
      simpa using ((by fun_prop : Continuous fun y : ℝ ↦
        (1 / 2 : ℂ) + Complex.I * (y : ℂ)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact hlim_c.congr' (eventually_nhdsWithin_iff.mpr
      (Eventually.of_forall fun y (hy : 0 < y) ↦ (coe_halfRay hy).symm))
  have hU_mem : (OnePoint.some '' Metric.closedBall (0 : ℂ) (-x + 1))ᶜ ∈ 𝓝 (∞ : OnePoint ℂ) :=
    ((OnePoint.isOpen_compl_image_coe).mpr ⟨Metric.isClosed_closedBall,
      isCompact_closedBall 0 (-x + 1)⟩).mem_nhds fun ⟨_, _, h⟩ ↦ OnePoint.coe_ne_infty _ h
  have hev_lt : ∀ᶠ y : ℝ in 𝓝[>] 0, y < y₂ ∧ (tMod (halfRay y)).re < x := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith [le_max_left 1 Y2] : 0 < y₂),
      hhalf_tend hU_mem] with y hy_Ioo hy_U
    have hnorm : -x + 1 < ‖tMod (halfRay y)‖ := by_contra fun hle ↦
      hy_U ⟨tMod (halfRay y), by
        simpa [Metric.mem_closedBall, dist_zero_right] using not_lt.mp hle, rfl⟩
    have hneg := tMod_halfRay_neg hy_Ioo.1
    have hreal : tMod (halfRay y) = ((tMod (halfRay y)).re : ℂ) := Complex.ext rfl hneg.1
    have hnorm_eq : ‖tMod (halfRay y)‖ = -(tMod (halfRay y)).re := by
      rw [hreal, Complex.norm_real, Real.norm_of_nonpos hneg.2.le, Complex.ofReal_re]
    exact ⟨hy_Ioo.2, by linarith⟩
  obtain ⟨y₁, ⟨hy₁_lt, hy₁_re⟩, hy₁_pos⟩ := (hev_lt.and self_mem_nhdsWithin).exists
  have hcont : ContinuousOn (fun y : ℝ ↦ (tMod (halfRay y)).re) (Icc y₁ y₂) :=
    Complex.continuous_re.comp_continuousOn <| tMod_mdifferentiable.continuous.comp_continuousOn <|
      cont_ofComplex (by fun_prop) fun y hy ↦ by
        simpa [Complex.add_im, Complex.mul_im] using lt_of_lt_of_le hy₁_pos hy.1
  obtain ⟨y, hy, hyeq⟩ := intermediate_value_Icc hy₁_lt.le hcont
    ⟨hy₁_re.le, (hY2 y₂ (le_max_right 1 Y2)).le⟩
  have hy0 : 0 < y := lt_of_lt_of_le hy₁_pos hy.1
  exact ⟨y, hy0, Complex.ext hyeq (by rw [(tMod_halfRay_neg hy0).1, Complex.ofReal_im])⟩

end Papers.arxiv_2607_17123
