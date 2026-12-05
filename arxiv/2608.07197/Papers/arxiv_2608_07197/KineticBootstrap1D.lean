module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Liu, Fabrice Deluzet, Chang Yang, "An
   Asymptotic-Preserving Micro--Macro Scheme for Plasma Simulations in Quasi-Neutral and
   Low-Mach-Number Regimes with Kinetic Upgrades", arXiv:2608.07197,
   https://arxiv.org/abs/2608.07197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07197.KineticBounds1D

/-!
# Fixed-Time Two-Pass Hilbert Bootstrap Estimate in 1D-1V

Formalization of Step 2 of Lemma `lem:ge_estimate_1d` (`kineticEstimate1D_weighted`) from Appendix
A of `arXiv:2608.07197` under standard Lean axioms: two-pass iterative substitution at fixed time
deriving explicit `O(|κ| + (|κ|/|M|)^2)` weighted estimates for `g_e` and `∂_x g_e`.

## Main declarations

- `kineticEstimate1D_weighted`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07197

open KineticTransport MeasureTheory Filter Real Topology

section Bootstrap

private lemma nu2_x : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
private lemma nu2_v : ‖((0, 1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]

private lemma abs_weighted_of_balance {nuStar nuEE h kappa dtH M Th R W Bdt BT BR : ℝ}
    (hnu_pos : 0 < nuStar) (hnu : nuStar ≤ nuEE) (hW : 0 ≤ W)
    (hbal : nuEE * h + kappa * dtH - (kappa / M) * Th = R)
    (hdt : W * |dtH| ≤ Bdt) (hT : W * |Th| ≤ BT) (hR : W * |R| ≤ BR) :
    W * |h| ≤ (1 / nuStar) * (|kappa| * Bdt + (|kappa| / |M|) * BT + BR) := by
  have hnu_abs : nuStar * |h| ≤ |nuEE * h| := by
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le hnu_pos hnu)]
    exact mul_le_mul_of_nonneg_right hnu (abs_nonneg _)
  have heq : nuEE * h = -kappa * dtH + (kappa / M) * Th + R := by linarith
  have hmul : nuStar * (W * |h|) ≤ |kappa| * Bdt + (|kappa| / |M|) * BT + BR := by
    calc nuStar * (W * |h|) = W * (nuStar * |h|) := by ring
      _ ≤ W * |nuEE * h| := mul_le_mul_of_nonneg_left hnu_abs hW
      _ = W * |-kappa * dtH + (kappa / M) * Th + R| := by rw [heq]
      _ ≤ W * (|-kappa * dtH| + |(kappa / M) * Th| + |R|) := by
        gcongr; exact (abs_add_three _ _ _).trans_eq (by ring_nf)
      _ = |kappa| * (W * |dtH|) + (|kappa| / |M|) * (W * |Th|) + W * |R| := by
        simp only [abs_mul, abs_neg, abs_div]; ring
      _ ≤ |kappa| * Bdt + (|kappa| / |M|) * BT + BR := by gcongr
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hnu_pos, mul_comm]; exact hmul

/-- Quantitative fixed-time two-pass bootstrap on `ℝ`: under uniform-in-`M` regularity and
positivity bounds `(i)`--`(iii)`, derives explicit `O(|κ| + (|κ|/|M|)^2)` weighted estimates for
both `g_e` and `∂_x g_e` without assuming any `κ`- or `M`-smallness on `g_e`. -/
theorem kineticEstimate1D_weighted {eta T0 nStar nuStar Mmax Bn Bu Bphi Bnu Bg : ℝ}
    (hT : 0 < T0) (hnStar : 0 < nStar) (hnuStar : 0 < nuStar) (hMmax : 0 ≤ Mmax) (hBn : 0 ≤ Bn)
    (hBu : 0 ≤ Bu) (hBphi : 0 ≤ Bphi) (hBnu : 0 ≤ Bnu) (hBg : 0 ≤ Bg) :
    ∃ C1 ≥ 0, ∃ C2 ≥ 0, ∀ {M lam kappa : ℝ} {nE uE phi : ℝ → ℝ → ℝ} {gE : ℝ → ℝ → ℝ → ℝ}
      {nuEE : ℝ → ℝ → ℝ} {nI : ℝ → ℝ} (t : ℝ),
      M ≠ 0 → |M| ≤ Mmax →
      SolvesMicroMacro1D M lam eta kappa T0 nE uE phi gE nuEE nI →
      HasZeroMoments1D gE →
      ContDiff ℝ 2 (nE t) → (∀ x, nStar ≤ nE t x) →
      (∀ x, ∀ m ≤ 2, ‖iteratedFDeriv ℝ m (nE t) x‖ ≤ Bn) →
      ContDiff ℝ 3 (uE t) → (∀ x, ∀ m ≤ 3, ‖iteratedFDeriv ℝ m (uE t) x‖ ≤ Bu) →
      ContDiff ℝ 3 (phi t) → (∀ x, ∀ m, 1 ≤ m → m ≤ 3 → ‖iteratedFDeriv ℝ m (phi t) x‖ ≤ Bphi) →
      ContDiff ℝ 2 (nuEE t) → (∀ x, nuStar ≤ nuEE t x) →
      (∀ x, ∀ m, 1 ≤ m → m ≤ 2 → ‖iteratedFDeriv ℝ m (nuEE t) x‖ ≤ Bnu) →
      ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ gE t p.1 p.2) →
      ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ gE τ p.1 p.2) t) →
      (∀ x v, ∀ m ≤ 3,
        (1 + v ^ 2) ^ 4 * ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ ↦ gE t p.1 p.2) (x, v)‖ ≤ Bg) →
      (∀ x v, ∀ m ≤ 2, (1 + v ^ 2) ^ 4 *
        ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ gE τ p.1 p.2) t) (x, v)‖ ≤ Bg) →
      (∀ x v, (1 + v ^ 2) ^ 2 * |gE t x v| ≤ C1 * (|kappa| + (|kappa| / |M|) ^ 2)) ∧
      (∀ x v, (1 + v ^ 2) ^ 2 * |spatialDeriv1D (gE t) x v| ≤
        C2 * (|kappa| + (|kappa| / |M|) ^ 2)) := by
  obtain ⟨BSig, hBSig_nn, hSig⟩ := microSigma1D_derivs_weighted hT hnStar hMmax hBn
  obtain ⟨BS1, hBS1_nn, hSig1⟩ := microSigma1D_derivs_weighted hT zero_lt_one hMmax zero_le_one
  obtain ⟨Mc, hMc_nn, hMc_eq⟩ : ∃ c ≥ 0, c = Mmax * Bu := ⟨_, by positivity, rfl⟩
  have hgB0 := gaussianWeightedBound1D_nonneg (Bc := Mc) hT hBn 0
  have hgB1 := gaussianWeightedBound1D_nonneg (Bc := Mc) hT hBn 1
  have hgB2 := gaussianWeightedBound1D_nonneg (Bc := Mc) hT hBn 2
  obtain ⟨Kt, hKt_nn, hKt_eq⟩ : ∃ c ≥ 0,
      c = 1 + (gaussianWeightedBound1D T0 Bn Mc 0 +
        gaussianWeightedBound1D T0 Bn Mc 1 * (1 + Mc) / T0) * Real.pi / nStar :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨Cf, hCf_nn, hCf_eq⟩ : ∃ c ≥ 0, c = |eta| * Bphi := ⟨_, by positivity, rfl⟩
  obtain ⟨CT, hCT_nn, hCT_eq⟩ : ∃ c ≥ 0, c = (Kt + Cf) * Bg := ⟨_, by positivity, rfl⟩
  obtain ⟨Kg, hKg_nn, hKg_eq⟩ : ∃ c ≥ 0, c = (1 / nuStar) * (Mmax * (Bg + BSig) + CT) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨BcommX, hBcX_nn, hBcX_eq⟩ : ∃ c ≥ 0,
      c = (Real.pi * Bg / T0) * BS1 * Mmax + Cf * Bg := ⟨_, by positivity, rfl⟩
  obtain ⟨Kgx, hKgx_nn, hKgx_eq⟩ : ∃ c ≥ 0,
      c = (1 / nuStar) * (Mmax * (Bg + BSig) + Bnu * Kg + BcommX + CT) := ⟨_, by positivity, rfl⟩
  obtain ⟨Kv_p, hKv_nn, hKv_eq⟩ : ∃ c ≥ 0,
      c = (Real.pi * Bg / (nStar * T0)) *
        (gaussianWeightedBound1D T0 Bn Mc 0 + gaussianWeightedBound1D T0 Bn Mc 2 / T0) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨Kgv, hKgv_nn, hKgv_eq⟩ : ∃ c ≥ 0,
      c = (1 / nuStar) * (Mmax * (Bg + BSig) + (Bg + Kv_p) + CT) := ⟨_, by positivity, rfl⟩
  obtain ⟨Kgxx, hKgxx_nn, hKgxx_eq⟩ : ∃ c ≥ 0, c = (1 / nuStar) *
      (Mmax * (Bg + BSig) + Bnu * Kg + 2 * Bnu * Kgx + 3 * BcommX + CT) := ⟨_, by positivity, rfl⟩
  obtain ⟨Kgxv, hKgxv_nn, hKgxv_eq⟩ : ∃ c ≥ 0, c = (1 / nuStar) *
      (Mmax * (Bg + BSig) + Bnu * Kgv + BcommX + (Bg + Kv_p) + CT) := ⟨_, by positivity, rfl⟩
  obtain ⟨C1, hC1_nn, hC1_eq⟩ : ∃ c ≥ 0, c = (1 / nuStar) * max (Bg + BSig) (Kt * Kgx + Cf * Kgv) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C2_k, hC2k_nn, hC2k_eq⟩ : ∃ c ≥ 0, c = Bg + BSig + Bnu * C1 := ⟨_, by positivity, rfl⟩
  obtain ⟨C2_s, hC2s_nn, hC2s_eq⟩ : ∃ c ≥ 0,
      c = Bnu * C1 + (Real.pi * Kgx / T0) * BS1 * Mmax + Cf * Kgv + Kt * Kgxx + Cf * Kgxv :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C2, hC2_nn, hC2_eq⟩ : ∃ c ≥ 0, c = (1 / nuStar) * max C2_k C2_s :=
    ⟨_, by positivity, rfl⟩
  refine ⟨C1, hC1_nn, C2, hC2_nn, ?_⟩
  intro M lam kappa nE uE phi gE nuEE nI t hM hM_le hsol hzm hn_cd hn_lo hn_bd hu_cd hu_bd
    hphi_cd hphi_bd hnu_cd hnu_lo hnu_bd hG_cd hdt_cd hG_bd hdt_bd
  let G : ℝ × ℝ → ℝ := fun p ↦ gE t p.1 p.2
  let dtG : ℝ × ℝ → ℝ := fun p ↦ deriv (fun τ ↦ gE τ p.1 p.2) t
  let n := nE t; let u := uE t; let E := fun y ↦ -(deriv (phi t) y); let ν := nuEE t
  let r := |kappa| / |M|
  have hr_nn : 0 ≤ r := by positivity
  have hkap_r : |kappa| ≤ Mmax * r := by
    dsimp only [r]; rw [mul_div_assoc', le_div_iff₀ (abs_pos.mpr hM), mul_comm]
    exact mul_le_mul_of_nonneg_right hM_le (abs_nonneg kappa)
  have hn1 := hn_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have hu1 := hu_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ 3)
  have hnu1 := hnu_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have hphi2 := hphi_cd.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
  have hE_cd : ContDiff ℝ 2 E := (contDiff_deriv_of_succ (m := 2) hphi_cd).neg
  have hE1 : ContDiff ℝ 1 E := hE_cd.of_le (by decide)
  have hE_bd : ∀ x, |E x| ≤ Bphi := fun x ↦ by
    simpa [E, abs_neg] using
      (abs_deriv_le_norm_iteratedFDeriv1 (phi t) x).trans (hphi_bd x 1 le_rfl (by decide))
  have hE'_bd : ∀ x, |deriv E x| ≤ Bphi := fun x ↦ by
    rw [show deriv E x = -(deriv (deriv (phi t)) x) from
      ((hasDerivAt_of_contDiff1 (contDiff_deriv_of_succ (m := 1) hphi2) x).neg).deriv, abs_neg]
    exact (abs_deriv2_le_norm_iteratedFDeriv2 hphi2 x).trans (hphi_bd x 2 (by decide) (by decide))
  have hE''_bd : ∀ x, |deriv (deriv E) x| ≤ Bphi := fun x ↦ by
    have h1 : deriv E = fun y ↦ -(deriv (deriv (phi t)) y) :=
      funext fun y ↦
        ((hasDerivAt_of_contDiff1 (contDiff_deriv_of_succ (m := 1) hphi2) y).neg).deriv
    have h2 : deriv (deriv E) x = -(deriv (deriv (deriv (phi t))) x) := by
      rw [h1]
      exact ((hasDerivAt_of_contDiff1
        (contDiff_deriv_of_succ (m := 1) (contDiff_deriv_of_succ (m := 2) hphi_cd)) x).neg).deriv
    rw [h2, abs_neg]
    exact (abs_deriv3_le_norm_iteratedFDeriv3 hphi_cd x).trans (hphi_bd x 3 (by decide) le_rfl)
  have hnb : ∀ x, |n x| ≤ Bn :=
    fun x ↦ (abs_le_norm_iteratedFDeriv0 n x).trans (hn_bd x 0 (by decide))
  have hcb : ∀ x, |M * u x| ≤ Mc := fun x ↦
    hMc_eq.symm ▸ (by
      rw [abs_mul]
      exact mul_le_mul hM_le ((abs_le_norm_iteratedFDeriv0 u x).trans (hu_bd x 0 (by decide)))
        (abs_nonneg _) hMmax)
  have hnx : ∀ x, n x ≠ 0 := fun x ↦ (lt_of_lt_of_le hnStar (hn_lo x)).ne'
  have hnu'_bd : ∀ x, |deriv ν x| ≤ Bnu :=
    fun x ↦ (abs_deriv_le_norm_iteratedFDeriv1 ν x).trans (hnu_bd x 1 le_rfl (by decide))
  have hnu''_bd : ∀ x, |deriv (deriv ν) x| ≤ Bnu :=
    fun x ↦ (abs_deriv2_le_norm_iteratedFDeriv2 hnu_cd x).trans (hnu_bd x 2 (by decide) le_rfl)
  have hG2 : ContDiff ℝ 2 G := hG_cd.of_le (by decide)
  have hGx_cd : ContDiff ℝ 2 (dirDeriv1 G (1, 0)) := contDiff_fderiv_dir (m := 2) hG_cd (1, 0)
  have hGv_cd : ContDiff ℝ 2 (dirDeriv1 G (0, 1)) := contDiff_fderiv_dir (m := 2) hG_cd (0, 1)
  have hGxx_cd : ContDiff ℝ 1 (dirDeriv2 G (1, 0) (1, 0)) :=
    contDiff_fderiv_dir (m := 1) hGx_cd (1, 0)
  have hGxv_cd : ContDiff ℝ 1 (dirDeriv2 G (1, 0) (0, 1)) :=
    contDiff_fderiv_dir (m := 1) hGx_cd (0, 1)
  have hGvv_cd : ContDiff ℝ 1 (dirDeriv2 G (0, 1) (0, 1)) :=
    contDiff_fderiv_dir (m := 1) hGv_cd (0, 1)
  obtain ⟨hGx_eq, hGv_eq, hGxx_eq, hGxv_eq, hGvx_eq, hGvv_eq⟩ := prod_partials_eq_dirDeriv hG2
  have hdt1 : ContDiff ℝ 1 dtG := hdt_cd.of_le (by decide)
  have hdt_w : ∀ p ≤ 4, ∀ x v, (1 + v ^ 2) ^ p * |dtG (x, v)| ≤ Bg :=
    fun p hp x v ↦ weighted_pow_down hp
      ((mul_le_mul_of_nonneg_left (abs_le_norm_iteratedFDeriv0 dtG (x, v)) (by positivity)).trans
        (hdt_bd x v 0 (by decide)))
  have hdt1_w : ∀ e, ‖e‖ = 1 → ∀ p ≤ 4, ∀ x v, (1 + v ^ 2) ^ p * |dirDeriv1 dtG e (x, v)| ≤ Bg :=
    fun e he p hp x v ↦ weighted_pow_down hp
      ((mul_le_mul_of_nonneg_left (abs_dirDeriv1_le he (x, v)) (by positivity)).trans
        (hdt_bd x v 1 (by decide)))
  have hdt2_w : ∀ e₁ e₂, ‖e₁‖ = 1 → ‖e₂‖ = 1 → ∀ p ≤ 4, ∀ x v,
      (1 + v ^ 2) ^ p * |dirDeriv2 dtG e₁ e₂ (x, v)| ≤ Bg :=
    fun e₁ e₂ h1 h2 p hp x v ↦ weighted_pow_down hp
      ((mul_le_mul_of_nonneg_left (abs_dirDeriv2_le hdt_cd h1 h2 (x, v)) (by positivity)).trans
        (hdt_bd x v 2 le_rfl))
  have hG0_w : ∀ p ≤ 4, ∀ x v, (1 + v ^ 2) ^ p * |gE t x v| ≤ Bg :=
    fun p hp x v ↦ weighted_pow_down hp
      ((mul_le_mul_of_nonneg_left (abs_le_norm_iteratedFDeriv0 G (x, v)) (by positivity)).trans
        (hG_bd x v 0 (by decide)))
  have hG1_w : ∀ e, ‖e‖ = 1 → ∀ p ≤ 4, ∀ x v, (1 + v ^ 2) ^ p * |dirDeriv1 G e (x, v)| ≤ Bg :=
    fun e he p hp x v ↦ weighted_pow_down hp
      ((mul_le_mul_of_nonneg_left (abs_dirDeriv1_le he (x, v)) (by positivity)).trans
        (hG_bd x v 1 (by decide)))
  have hG2_w : ∀ e₁ e₂, ‖e₁‖ = 1 → ‖e₂‖ = 1 → ∀ p ≤ 4, ∀ x v,
      (1 + v ^ 2) ^ p * |dirDeriv2 G e₁ e₂ (x, v)| ≤ Bg :=
    fun e₁ e₂ h1 h2 p hp x v ↦ weighted_pow_down hp
      ((mul_le_mul_of_nonneg_left (abs_dirDeriv2_le hG2 h1 h2 (x, v)) (by positivity)).trans
        (hG_bd x v 2 (by decide)))
  have hG3_w : ∀ e₁ e₂ e₃, ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖e₃‖ = 1 → ∀ p ≤ 4, ∀ x v,
      (1 + v ^ 2) ^ p * |dirDeriv1 (dirDeriv2 G e₁ e₂) e₃ (x, v)| ≤ Bg :=
    fun e₁ e₂ e₃ h1 h2 h3 p hp x v ↦ by
      have hle : |dirDeriv1 (dirDeriv2 G e₁ e₂) e₃ (x, v)| ≤ ‖iteratedFDeriv ℝ 3 G (x, v)‖ :=
        (abs_fderiv_apply_le e₃ (x, v)).trans <| by
          rw [h3, one_mul]
          exact (norm_iteratedFDeriv_dir_le (k := 1) (contDiff_fderiv_dir (m := 2) hG_cd e₁)
            e₂ (x, v)).trans <| by
            simpa [h1, h2] using mul_le_mul_of_nonneg_left
              (norm_iteratedFDeriv_dir_le (k := 2) hG_cd e₁ (x, v)) (norm_nonneg e₂)
      exact weighted_pow_down hp
        ((mul_le_mul_of_nonneg_left hle (by positivity)).trans (hG_bd x v 3 le_rfl))
  obtain ⟨dxSig, dvxSig, dxxSig, hdxSig, hdvxSig, hdxxSig, hSig_bd⟩ :=
    hSig hM_le hn_cd hn_lo hn_bd hu_cd hu_bd
  obtain ⟨dxSig1, dvxSig1, _, hdxSig1, hdvxSig1, _, hSig1_bd⟩ :=
    hSig1 (n := fun _ ↦ 1) hM_le contDiff_const (fun _ ↦ le_rfl)
      (fun x m _ ↦ by cases m <;> simp [norm_iteratedFDeriv_zero, iteratedFDeriv_const_of_ne])
      hu_cd hu_bd
  let gx := spatialDeriv1D (gE t); let gv := velDeriv1D (gE t)
  let gxx := spatialDeriv1D gx; let gxv := velDeriv1D gx
  have hgx_eq : ∀ x v, gx x v = dirDeriv1 G (1, 0) (x, v) := hGx_eq
  have hgv_eq : ∀ x v, gv x v = dirDeriv1 G (0, 1) (x, v) := hGv_eq
  have hgxx_eq : ∀ x v, gxx x v = dirDeriv2 G (1, 0) (1, 0) (x, v) := hGxx_eq
  have hgxv_eq : ∀ x v, gxv x v = dirDeriv2 G (1, 0) (0, 1) (x, v) := hGxv_eq
  have hgx_w : ∀ p ≤ 4, ∀ x v, (1 + v ^ 2) ^ p * |gx x v| ≤ Bg :=
    fun p hp x v ↦ by rw [hgx_eq]; exact hG1_w _ nu2_x p hp x v
  have hgv_w : ∀ p ≤ 4, ∀ x v, (1 + v ^ 2) ^ p * |gv x v| ≤ Bg :=
    fun p hp x v ↦ by rw [hgv_eq]; exact hG1_w _ nu2_v p hp x v
  have hgxx_w : ∀ p ≤ 4, ∀ x v, (1 + v ^ 2) ^ p * |gxx x v| ≤ Bg :=
    fun p hp x v ↦ by rw [hgxx_eq]; exact hG2_w _ _ nu2_x nu2_x p hp x v
  have hgxv_w : ∀ p ≤ 4, ∀ x v, (1 + v ^ 2) ^ p * |gxv x v| ≤ Bg :=
    fun p hp x v ↦ by rw [hgxv_eq]; exact hG2_w _ _ nu2_x nu2_v p hp x v
  have hgx_c : Continuous (fun p : ℝ × ℝ ↦ gx p.1 p.2) := by
    convert hGx_cd.continuous using 1; ext ⟨x, v⟩; exact hgx_eq x v
  have hgxx_c : Continuous (fun p : ℝ × ℝ ↦ gxx p.1 p.2) := by
    convert hGxx_cd.continuous using 1; ext ⟨x, v⟩; exact hgxx_eq x v
  have hgxv_c : Continuous (fun p : ℝ × ℝ ↦ gxv p.1 p.2) := by
    convert hGxv_cd.continuous using 1; ext ⟨x, v⟩; exact hgxv_eq x v
  have hgx_m : ∀ x, AEStronglyMeasurable (gx x) volume :=
    fun x ↦ (hgx_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hgxx_m : ∀ x, AEStronglyMeasurable (gxx x) volume :=
    fun x ↦ (hgxx_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hgxv_m : ∀ x, AEStronglyMeasurable (gxv x) volume :=
    fun x ↦ (hgxv_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hm_gx := fun x ↦ weighted_step_x_moments (h := gx) (dh := gxx) hgx_c hgxx_c
    (fun y w ↦ by
      rw [show (fun z ↦ gx z w) = fun z ↦ dirDeriv1 G (1, 0) (z, w) from
        funext fun z ↦ hgx_eq z w, hgxx_eq]
      exact hasDerivAt_prod_x (hGx_cd.of_le (by decide)) y w)
    (hgx_w 2 (by decide)) (hgxx_w 2 (by decide)) x
  have hgxxx_eq : ∀ y w, spatialDeriv1D gxx y w =
      dirDeriv1 (dirDeriv2 G (1, 0) (1, 0)) (1, 0) (y, w) := fun y w ↦ by
    rw [spatialDeriv1D_apply, show (fun z ↦ gxx z w) = fun z ↦ dirDeriv2 G (1, 0) (1, 0) (z, w) from
      funext fun z ↦ hgxx_eq z w]; exact (hasDerivAt_prod_x hGxx_cd y w).deriv
  have hgxxv_eq : ∀ y w, velDeriv1D gxx y w =
      dirDeriv1 (dirDeriv2 G (1, 0) (1, 0)) (0, 1) (y, w) := fun y w ↦ by
    rw [velDeriv1D_apply, show (fun ξ ↦ gxx y ξ) = fun ξ ↦ dirDeriv2 G (1, 0) (1, 0) (y, ξ) from
      funext fun ξ ↦ hgxx_eq y ξ]; exact (hasDerivAt_prod_v hGxx_cd y w).deriv
  have hgxvx_eq : ∀ y w, spatialDeriv1D gxv y w =
      dirDeriv1 (dirDeriv2 G (1, 0) (1, 0)) (0, 1) (y, w) := fun y w ↦ by
    rw [spatialDeriv1D_apply, show (fun z ↦ gxv z w) = fun z ↦ dirDeriv2 G (1, 0) (0, 1) (z, w) from
      funext fun z ↦ hgxv_eq z w, (hasDerivAt_prod_x hGxv_cd y w).deriv]
    exact dirDeriv2_symm hGx_cd (0, 1) (1, 0) (y, w)
  have hgxvv_eq : ∀ y w, velDeriv1D gxv y w =
      dirDeriv1 (dirDeriv2 G (1, 0) (0, 1)) (0, 1) (y, w) := fun y w ↦ by
    rw [velDeriv1D_apply, show (fun ξ ↦ gxv y ξ) = fun ξ ↦ dirDeriv2 G (1, 0) (0, 1) (y, ξ) from
      funext fun ξ ↦ hgxv_eq y ξ]; exact (hasDerivAt_prod_v hGxv_cd y w).deriv
  have hgxxx_c : Continuous (fun p : ℝ × ℝ ↦ spatialDeriv1D gxx p.1 p.2) := by
    convert (contDiff_fderiv_dir (m := 0) hGxx_cd (1, 0)).continuous using 1
    ext ⟨x, v⟩; exact hgxxx_eq x v
  have hm_gxx := fun x ↦ weighted_step_x_moments (h := gxx) (dh := spatialDeriv1D gxx)
    hgxx_c hgxxx_c
    (fun y w ↦ by
      rw [hgxxx_eq, show (fun z ↦ gxx z w) = fun z ↦ dirDeriv2 G (1, 0) (1, 0) (z, w) from
        funext fun z ↦ hgxx_eq z w]; exact hasDerivAt_prod_x hGxx_cd y w)
    (hgxx_w 2 (by decide))
    (fun y w ↦ by rw [hgxxx_eq]; exact hG3_w _ _ _ nu2_x nu2_x nu2_x 2 (by decide) y w) x
  have hzm' := (hasZeroMoments1D_iff gE).mp hzm
  have hzm_gx : ∀ x, (∫ w, gx x w) = 0 ∧ (∫ w, w * gx x w) = 0 := fun x ↦ by
    have hgm : ∀ y, AEStronglyMeasurable (gE t y) volume :=
      fun y ↦ (hG_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hgd : ∀ y w, HasDerivAt (fun z ↦ gE t z w) (gx y w) y := fun y w ↦ by
      rw [hgx_eq]; exact hasDerivAt_prod_x (hG_cd.of_le (by decide)) y w
    refine ⟨?_, ?_⟩
    · simpa [pow_zero, one_mul] using integral_pow_mul_eq_zero_of_deriv hgm (hgx_m x) hgd
        (hgx_w 2 (by decide)) (k := 0) (by decide)
        (abs_integral_pow_mul_le_pi (hgm x) (hG0_w 2 (by decide) x) (k := 0) (by decide)).1
        (fun y ↦ by simpa [pow_zero, one_mul] using hzm'.1 t y)
    · simpa [pow_one] using integral_pow_mul_eq_zero_of_deriv hgm (hgx_m x) hgd
        (hgx_w 2 (by decide)) (k := 1) (by decide)
        (abs_integral_pow_mul_le_pi (hgm x) (hG0_w 2 (by decide) x) (k := 1) (by decide)).1
        (fun y ↦ by simpa [pow_one] using hzm'.2 t y)
  have hzm_gxx : ∀ x, (∫ w, gxx x w) = 0 ∧ (∫ w, w * gxx x w) = 0 := fun x ↦ by
    have hgd : ∀ y w, HasDerivAt (fun z ↦ gx z w) (gxx y w) y := fun y w ↦ by
      rw [show (fun z ↦ gx z w) = fun z ↦ dirDeriv1 G (1, 0) (z, w) from
        funext fun z ↦ hgx_eq z w, hgxx_eq]
      exact hasDerivAt_prod_x (hGx_cd.of_le (by decide)) y w
    refine ⟨?_, ?_⟩
    · simpa [pow_zero, one_mul] using integral_pow_mul_eq_zero_of_deriv hgx_m (hgxx_m x) hgd
        (hgxx_w 2 (by decide)) (k := 0) (by decide)
        (abs_integral_pow_mul_le_pi (hgx_m x) (hgx_w 2 (by decide) x) (k := 0) (by decide)).1
        (fun y ↦ by simpa [pow_zero, one_mul] using (hzm_gx y).1)
    · simpa [pow_one] using integral_pow_mul_eq_zero_of_deriv hgx_m (hgxx_m x) hgd
        (hgxx_w 2 (by decide)) (k := 1) (by decide)
        (abs_integral_pow_mul_le_pi (hgx_m x) (hgx_w 2 (by decide) x) (k := 1) (by decide)).1
        (fun y ↦ by simpa [pow_one] using (hzm_gx y).2)
  have hbal0 : ∀ x v, ν x * gE t x v + kappa * dtG (x, v) -
      (kappa / M) * microTransportOp1D M T0 eta n u E (gE t) x v =
      -kappa * microSigma1D M T0 (n x) (u x) (deriv u x) v :=
    microBalance1D_of_solvesMicroMacro1D hsol hM hT (fun x ↦ ⟨hasDerivAt_of_contDiff1 hn1 x, hnx x⟩)
      (fun x ↦ hasDerivAt_of_contDiff1 hu1 x) (fun x ↦ (hm_gx x).1.self_of_nhds)
  have hcomm_id : ∀ x v I : ℝ, M * (deriv u x / T0) * (((v - M * u x) ^ 2 / T0 - 1) *
        (maxwellian1D (n x) (M * u x) T0 v / n x) * I) =
      (M * I / T0) * microSigma1D M T0 1 (u x) (deriv u x) v := fun x v I ↦ by
    rw [microSigma1D_apply, maxwellian1D_apply, maxwellian1D_apply]
    field_simp [hnx x, hT.ne']
  have hmul_w : ∀ {p : ℕ} {c y C B v : ℝ}, 0 ≤ C → |c| ≤ C → (1 + v ^ 2) ^ p * |y| ≤ B →
      (1 + v ^ 2) ^ p * |c * y| ≤ C * B := fun {p c y C B v} hC hc hy ↦ by
    rw [abs_mul, show (1 + v ^ 2) ^ p * (|c| * |y|) = |c| * ((1 + v ^ 2) ^ p * |y|) from by ring]
    exact mul_le_mul hc hy (by positivity) hC
  have hT_bd : ∀ {p : ℕ} (hp1 : 1 ≤ p) (hp3 : p ≤ 3) {h : ℝ → ℝ → ℝ} {Bx Bv x v : ℝ},
      0 ≤ Bx → AEStronglyMeasurable (spatialDeriv1D h x) volume →
      (∀ w, (1 + w ^ 2) ^ (p + 1) * |spatialDeriv1D h x w| ≤ Bx) →
      (1 + v ^ 2) ^ p * |velDeriv1D h x v| ≤ Bv →
      (1 + v ^ 2) ^ p * |microTransportOp1D M T0 eta n u E h x v| ≤ Kt * Bx + Cf * Bv :=
    fun {p} hp1 hp3 {h Bx Bv x v} hBx hm hdx hdv ↦
      (weightedTransportOp1D_le (p := p) hp1 hp3 (eta := eta) (E := E) (h := h) hT hnStar
        (hn_lo x) (hnb x) (hcb x) (hE_bd x) hBx hm hdx hdv).trans_eq (by rw [hKt_eq, hCf_eq])
  have hP1a : ∀ x v, (1 + v ^ 2) ^ 3 * |gE t x v| ≤ Kg * r := fun x v ↦ by
    have hT0 := hT_bd (h := gE t) (p := 3) (by decide) le_rfl hBg (hgx_m x) (hgx_w 4 le_rfl x)
      (hgv_w 3 (by decide) x v)
    have hSig0 := hmul_w (abs_nonneg kappa) (by rw [abs_neg]) (hSig_bd 3 le_rfl x v).1
    have h1 := abs_weighted_of_balance hnuStar (hnu_lo x) (by positivity) (hbal0 x v)
      (hdt_w 3 (by decide) x v) (hT0.trans_eq (show _ = CT by rw [hCT_eq]; ring)) hSig0
    calc _ ≤ (1 / nuStar) * (|kappa| * Bg + r * CT + |kappa| * BSig) := h1
      _ ≤ (1 / nuStar) * ((Mmax * r) * Bg + r * CT + (Mmax * r) * BSig) := by gcongr
      _ = Kg * r := by rw [hKg_eq]; ring
  let I_gx : ℝ → ℝ := fun x ↦ ∫ w : ℝ, w ^ 2 * gx x w
  let R1 : ℝ → ℝ → ℝ := fun x v ↦ -kappa * dxSig x v - deriv ν x * gE t x v +
    (kappa / M) * ((M * I_gx x / T0) * microSigma1D M T0 1 (u x) (deriv u x) v +
      eta * deriv E x * gv x v)
  have hbal_x : ∀ x v, ν x * gx x v + kappa * dirDeriv1 dtG (1, 0) (x, v) -
      (kappa / M) * microTransportOp1D M T0 eta n u E gx x v = R1 x v := fun x v ↦ by
    have hd := dx_equation_general (M := M) (T0 := T0) (eta := eta) (kappa := kappa)
      (n := n) (u := u) (E := E) (nuEE := ν) (h := gE t) (dtH := fun y w ↦ dtG (y, w))
      (R := fun y w ↦ -kappa * microSigma1D M T0 (n y) (u y) (deriv u y) w)
      (hasDerivAt_of_contDiff1 hnu1 x) (hasDerivAt_of_contDiff1 hn1 x)
      (hasDerivAt_of_contDiff1 hu1 x) (hasDerivAt_of_contDiff1 hE1 x) (hnx x) hT.ne'
      (by rw [hGx_eq]; exact hasDerivAt_prod_x (hG_cd.of_le (by decide)) x v)
      (hasDerivAt_prod_x hdt1 x v) ((hdxSig x v).const_mul (-kappa))
      (by rw [show (fun y ↦ gx y v) = fun y ↦ dirDeriv1 G (1, 0) (y, v) from
            funext fun y ↦ hgx_eq y v, hGxx_eq]
          exact hasDerivAt_prod_x (hGx_cd.of_le (by decide)) x v)
      (by rw [show (fun y ↦ gv y v) = fun y ↦ dirDeriv1 G (0, 1) (y, v) from
            funext fun y ↦ hgv_eq y v, hGxv_eq, dirDeriv2_symm hG2 (1, 0) (0, 1) (x, v)]
          exact hasDerivAt_prod_x (hGv_cd.of_le (by decide)) x v)
      (hm_gx x).1 (hm_gx x).2.1 (hm_gx x).2.2.1 (hm_gx x).2.2.2.1 (hm_gx x).2.2.2.2
      (fun y ↦ hbal0 y v)
    rw [commutator_x_moment_zeroMoments (M * u x) (hzm_gx x).2 (hm_gx x).1.self_of_nhds.1
      (hm_gx x).1.self_of_nhds.2, hcomm_id x v (I_gx x)] at hd
    exact hd
  have hIgx_bd : ∀ x, |I_gx x| ≤ Real.pi * Bg :=
    fun x ↦ (abs_integral_pow_mul_le_pi (hgx_m x) (hgx_w 2 (by decide) x) (k := 2) le_rfl).2
  have hcommX_bd : ∀ (p : ℕ) (v : ℝ) {I val BI Bv : ℝ}, 0 ≤ BI → |I| ≤ BI →
      (1 + v ^ 2) ^ p * |val| ≤ Bv → ∀ {s : ℝ}, (1 + v ^ 2) ^ p * |s| ≤ BS1 →
      ∀ {e : ℝ}, |e| ≤ Bphi →
      (1 + v ^ 2) ^ p * |(kappa / M) * ((M * I / T0) * s + eta * e * val)| ≤
        r * ((BI / T0) * BS1 * Mmax + Cf * Bv) :=
    fun p v {I val BI Bv} hBI hI hv {s} hs {e} he ↦ by
      have h1 : (1 + v ^ 2) ^ p * |(M * I / T0) * s| ≤ (BI / T0) * BS1 * Mmax :=
        (hmul_w (C := Mmax * BI / T0) (by positivity)
          (by rw [abs_div, abs_of_pos hT, abs_mul]
              exact div_le_div_of_nonneg_right (mul_le_mul hM_le hI (abs_nonneg _) hMmax) hT.le)
          hs).trans_eq (by ring)
      have h2 : (1 + v ^ 2) ^ p * |eta * e * val| ≤ Cf * Bv :=
        hmul_w hCf_nn (by
          rw [abs_mul, hCf_eq]; exact mul_le_mul_of_nonneg_left he (abs_nonneg _)) hv
      refine hmul_w hr_nn (by rw [abs_div]) ?_
      calc (1 + v ^ 2) ^ p * |(M * I / T0) * s + eta * e * val|
          ≤ (1 + v ^ 2) ^ p * (|(M * I / T0) * s| + |eta * e * val|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
        _ = (1 + v ^ 2) ^ p * |(M * I / T0) * s| + (1 + v ^ 2) ^ p * |eta * e * val| := by ring
        _ ≤ _ := add_le_add h1 h2
  have hcommV_bd : ∀ (x v I val : ℝ), |I| ≤ Real.pi * Bg → (1 + v ^ 2) ^ 2 * |val| ≤ Bg →
      (1 + v ^ 2) ^ 2 * |(kappa / M) * (-val + (I / (n x * T0)) * (1 - (v - M * u x) ^ 2 / T0) *
        maxwellian1D (n x) (M * u x) T0 v)| ≤ r * (Bg + Kv_p) := fun x v I val hI hval ↦ by
    have hIdiv : |I / (n x * T0)| ≤ Real.pi * Bg / (nStar * T0) := by
      rw [abs_div, abs_of_pos (mul_pos (lt_of_lt_of_le hnStar (hn_lo x)) hT)]
      exact div_le_div₀ (by positivity) hI (mul_pos hnStar hT)
        (mul_le_mul_of_nonneg_right (hn_lo x) hT.le)
    have hM0 := weighted_pow_down (by decide : 2 ≤ 3)
      (abs_weighted_sub_pow_mul_maxwellian1D_le 0 hT (hnb x) (hcb x) v)
    have hM2 := weighted_pow_down (by decide : 2 ≤ 3)
      (abs_weighted_sub_pow_mul_maxwellian1D_le 2 hT (hnb x) (hcb x) v)
    simp only [pow_zero, one_mul] at hM0
    have h1m : (1 + v ^ 2) ^ 2 *
        |(1 - (v - M * u x) ^ 2 / T0) * maxwellian1D (n x) (M * u x) T0 v| ≤
        gaussianWeightedBound1D T0 Bn Mc 0 + gaussianWeightedBound1D T0 Bn Mc 2 / T0 := by
      rw [show (1 - (v - M * u x) ^ 2 / T0) * maxwellian1D (n x) (M * u x) T0 v =
        maxwellian1D (n x) (M * u x) T0 v -
        ((v - M * u x) ^ 2 * maxwellian1D (n x) (M * u x) T0 v) / T0 from by ring]
      calc _ ≤ (1 + v ^ 2) ^ 2 * (|maxwellian1D (n x) (M * u x) T0 v| +
            |((v - M * u x) ^ 2 * maxwellian1D (n x) (M * u x) T0 v) / T0|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
        _ = (1 + v ^ 2) ^ 2 * |maxwellian1D (n x) (M * u x) T0 v| +
            ((1 + v ^ 2) ^ 2 * |(v - M * u x) ^ 2 * maxwellian1D (n x) (M * u x) T0 v|) / T0 := by
            rw [abs_div, abs_of_pos hT]; ring
        _ ≤ gaussianWeightedBound1D T0 Bn Mc 0 + gaussianWeightedBound1D T0 Bn Mc 2 / T0 :=
            add_le_add hM0 (div_le_div_of_nonneg_right hM2 hT.le)
    have hP : (1 + v ^ 2) ^ 2 * |(I / (n x * T0)) * (1 - (v - M * u x) ^ 2 / T0) *
        maxwellian1D (n x) (M * u x) T0 v| ≤ Kv_p := by
      rw [mul_assoc, hKv_eq]
      exact hmul_w (by positivity) hIdiv h1m
    refine hmul_w hr_nn (by rw [abs_div]) ?_
    calc (1 + v ^ 2) ^ 2 * |-val + (I / (n x * T0)) * (1 - (v - M * u x) ^ 2 / T0) *
            maxwellian1D (n x) (M * u x) T0 v|
        ≤ (1 + v ^ 2) ^ 2 * (|-val| + |(I / (n x * T0)) * (1 - (v - M * u x) ^ 2 / T0) *
            maxwellian1D (n x) (M * u x) T0 v|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ = (1 + v ^ 2) ^ 2 * |val| + (1 + v ^ 2) ^ 2 * |(I / (n x * T0)) *
            (1 - (v - M * u x) ^ 2 / T0) * maxwellian1D (n x) (M * u x) T0 v| := by
          rw [abs_neg]; ring
      _ ≤ Bg + Kv_p := add_le_add hval hP
  have hP1b : ∀ x v, (1 + v ^ 2) ^ 3 * |gx x v| ≤ Kgx * r := fun x v ↦ by
    have hT1 := hT_bd (h := gx) (p := 3) (by decide) le_rfl hBg (hgxx_m x) (hgxx_w 4 le_rfl x)
      (hgxv_w 3 (by decide) x v)
    have hR1 : (1 + v ^ 2) ^ 3 * |R1 x v| ≤ |kappa| * BSig + Bnu * (Kg * r) + r * BcommX := by
      have h1 := hmul_w (abs_nonneg kappa) (by rw [abs_neg]) (hSig_bd 3 le_rfl x v).2.2.1
      have h2 := hmul_w hBnu (hnu'_bd x) (hP1a x v)
      have h3 := (hcommX_bd 3 v (by positivity) (hIgx_bd x) (hgv_w 3 (by decide) x v)
        (hSig1_bd 3 le_rfl x v).1 (hE'_bd x)).trans_eq (show _ = r * BcommX by rw [hBcX_eq])
      have htri : |R1 x v| ≤ |-kappa * dxSig x v| + |deriv ν x * gE t x v| +
          |(kappa / M) * ((M * I_gx x / T0) * microSigma1D M T0 1 (u x) (deriv u x) v +
            eta * deriv E x * gv x v)| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      calc _ ≤ (1 + v ^ 2) ^ 3 * _ := mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (1 + v ^ 2) ^ 3 * |-kappa * dxSig x v| + (1 + v ^ 2) ^ 3 * |deriv ν x * gE t x v| +
            (1 + v ^ 2) ^ 3 * |(kappa / M) * ((M * I_gx x / T0) *
              microSigma1D M T0 1 (u x) (deriv u x) v + eta * deriv E x * gv x v)| := by ring
        _ ≤ _ := add_le_add (add_le_add h1 h2) h3
    have h1 := abs_weighted_of_balance hnuStar (hnu_lo x) (by positivity) (hbal_x x v)
      (hdt1_w _ nu2_x 3 (by decide) x v) (hT1.trans_eq (show _ = CT by rw [hCT_eq]; ring)) hR1
    calc _ ≤ (1 / nuStar) * (|kappa| * Bg + r * CT + (|kappa| * BSig + Bnu * (Kg * r) +
          r * BcommX)) := h1
      _ ≤ (1 / nuStar) * ((Mmax * r) * Bg + r * CT + ((Mmax * r) * BSig + Bnu * (Kg * r) +
          r * BcommX)) := by gcongr
      _ = Kgx * r := by rw [hKgx_eq]; ring
  have hP1c : ∀ x v, (1 + v ^ 2) ^ 2 * |gv x v| ≤ Kgv * r := fun x v ↦ by
    have hgx0 : Integrable (gx x) volume := by
      simpa [pow_zero, one_mul] using
        (abs_integral_pow_mul_le_pi (hgx_m x) (hgx_w 2 (by decide) x) (k := 0) (by decide)).1
    have hgvx_m : AEStronglyMeasurable (spatialDeriv1D (velDeriv1D (gE t)) x) volume := by
      convert hgxv_m x using 1; ext w; exact (hGvx_eq x w).trans (hgxv_eq x w).symm
    have hbal_v := dv_equation_general (M := M) (T0 := T0) (eta := eta) (kappa := kappa)
      (n := n) (u := u) (E := E) (nuEE := ν) (h := gE t) (dtH := fun y w ↦ dtG (y, w))
      (R := fun y w ↦ -kappa * microSigma1D M T0 (n y) (u y) (deriv u y) w)
      (hnx x) hT (by rw [hGv_eq]; exact hasDerivAt_prod_v (hG_cd.of_le (by decide)) x v)
      (hasDerivAt_prod_v hdt1 x v)
      ((hasDerivAt_microSigma1D_v M hT.ne' (n x) (u x) (deriv u x) v).const_mul (-kappa))
      (by rw [show (fun w ↦ gx x w) = fun w ↦ dirDeriv1 G (1, 0) (x, w) from
            funext fun w ↦ hgx_eq x w, hGvx_eq]
          exact hasDerivAt_prod_v (hGx_cd.of_le (by decide)) x v)
      (by rw [show (fun w ↦ gv x w) = fun w ↦ dirDeriv1 G (0, 1) (x, w) from
            funext fun w ↦ hgv_eq x w, hGvv_eq]
          exact hasDerivAt_prod_v (hGv_cd.of_le (by decide)) x v)
      (fun w ↦ by
          change HasDerivAt (fun ξ ↦ gx x ξ) (spatialDeriv1D (velDeriv1D (gE t)) x w) w
          rw [show (fun ξ ↦ gx x ξ) = fun ξ ↦ dirDeriv1 G (1, 0) (x, ξ) from
            funext fun ξ ↦ hgx_eq x ξ, hGvx_eq]
          exact hasDerivAt_prod_v (hGx_cd.of_le (by decide)) x w)
      (hzm_gx x).1 (hzm_gx x).2 hgx0 (hm_gx x).1.self_of_nhds.1 (hm_gx x).1.self_of_nhds.2
      (by simpa only [pow_one] using (abs_integral_pow_mul_le_pi hgvx_m
            (fun w ↦ by rw [hGvx_eq, ← hgxv_eq]; exact hgxv_w 2 (by decide) x w)
            (k := 1) (by decide)).1)
      (abs_integral_pow_mul_le_pi hgvx_m
        (fun w ↦ by rw [hGvx_eq, ← hgxv_eq]; exact hgxv_w 2 (by decide) x w) (k := 2) le_rfl).1
      (fun w ↦ hbal0 x w)
    have hproj0 : maxwellianProjPerp1D (n x) (M * u x) T0 (gx x) v = gx x v := by
      rw [maxwellianProjPerp1D_apply, maxwellianProj1D_eq_zero_of_moments_zero (n x) (M * u x) T0
        (hzm_gx x).1 (by
          rw [show (fun w ↦ (w - M * u x) * gx x w) = fun w ↦ w * gx x w - (M * u x) * gx x w from
            funext fun _ ↦ by ring, integral_sub (hm_gx x).1.self_of_nhds.1 (hgx0.const_mul _),
            integral_const_mul, (hzm_gx x).2, (hzm_gx x).1]; ring) v, sub_zero]
    rw [hproj0] at hbal_v
    have hgvv_w : (1 + v ^ 2) ^ 2 * |velDeriv1D gv x v| ≤ Bg := by
      rw [hGvv_eq]; exact hG2_w _ _ nu2_v nu2_v 2 (by decide) x v
    have hTv := hT_bd (h := gv) (p := 2) (by decide) (by decide) hBg hgvx_m
      (fun w ↦ by rw [hGvx_eq, ← hgxv_eq]; exact hgxv_w 3 (by decide) x w) hgvv_w
    have hS := hmul_w (abs_nonneg kappa) (by rw [abs_neg]) (hSig_bd 2 (by decide) x v).2.1
    have hR_v : (1 + v ^ 2) ^ 2 * |-kappa * ((deriv u x / T0) * (3 * (v - M * u x) -
          (v - M * u x) ^ 3 / T0) * maxwellian1D (n x) (M * u x) T0 v) +
          (kappa / M) * (-gx x v + (I_gx x / (n x * T0)) * (1 - (v - M * u x) ^ 2 / T0) *
            maxwellian1D (n x) (M * u x) T0 v)| ≤ |kappa| * BSig + r * (Bg + Kv_p) := by
      calc _ ≤ (1 + v ^ 2) ^ 2 * (|-kappa * ((deriv u x / T0) * (3 * (v - M * u x) -
              (v - M * u x) ^ 3 / T0) * maxwellian1D (n x) (M * u x) T0 v)| +
              |(kappa / M) * (-gx x v + (I_gx x / (n x * T0)) * (1 - (v - M * u x) ^ 2 / T0) *
                maxwellian1D (n x) (M * u x) T0 v)|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
        _ = (1 + v ^ 2) ^ 2 * |-kappa * ((deriv u x / T0) * (3 * (v - M * u x) -
              (v - M * u x) ^ 3 / T0) * maxwellian1D (n x) (M * u x) T0 v)| +
            (1 + v ^ 2) ^ 2 * |(kappa / M) * (-gx x v + (I_gx x / (n x * T0)) *
              (1 - (v - M * u x) ^ 2 / T0) * maxwellian1D (n x) (M * u x) T0 v)| := by ring
        _ ≤ _ := add_le_add hS
            (hcommV_bd x v (I_gx x) (gx x v) (hIgx_bd x) (hgx_w 2 (by decide) x v))
    have h1 := abs_weighted_of_balance hnuStar (hnu_lo x) (by positivity) hbal_v
      (hdt1_w _ nu2_v 2 (by decide) x v) (hTv.trans_eq (show _ = CT by rw [hCT_eq]; ring)) hR_v
    calc _ ≤ (1 / nuStar) * (|kappa| * Bg + r * CT + (|kappa| * BSig + r * (Bg + Kv_p))) := h1
      _ ≤ (1 / nuStar) * ((Mmax * r) * Bg + r * CT + ((Mmax * r) * BSig + r * (Bg + Kv_p))) := by
          gcongr
      _ = Kgv * r := by rw [hKgv_eq]; ring
  have hP1d : ∀ x v, (1 + v ^ 2) ^ 3 * |gxx x v| ≤ Kgxx * r := fun x v ↦ by
    let Igxx := ∫ w : ℝ, w ^ 2 * gxx x w
    have hIgxx_bd : |Igxx| ≤ Real.pi * Bg :=
      (abs_integral_pow_mul_le_pi (hgxx_m x) (hgxx_w 2 (by decide) x) (k := 2) le_rfl).2
    have hdg_x : HasDerivAt (fun y ↦ gE t y v) (gx x v) x := by
      rw [hgx_eq]; exact hasDerivAt_prod_x (hG_cd.of_le (by decide)) x v
    have hdgv_x : HasDerivAt (fun y ↦ gv y v) (gxv x v) x := by
      rw [show (fun y ↦ gv y v) = fun y ↦ dirDeriv1 G (0, 1) (y, v) from
          funext fun y ↦ hgv_eq y v, hgxv_eq, dirDeriv2_symm hG2 (1, 0) (0, 1) (x, v)]
      exact hasDerivAt_prod_x (hGv_cd.of_le (by decide)) x v
    have hdR1 : HasDerivAt (fun y ↦ R1 y v)
        ((-kappa * dxxSig x v - (deriv (deriv ν) x * gE t x v + deriv ν x * gx x v)) +
        (kappa / M) * (((M * Igxx / T0) * microSigma1D M T0 1 (u x) (deriv u x) v +
          eta * deriv E x * gxv x v) +
          ((M * I_gx x / T0) * dxSig1 x v + eta * deriv (deriv E) x * gv x v))) x := by
      have h1 := ((hdxxSig x v).const_mul (-kappa)).fun_sub
        ((hasDerivAt_of_contDiff1 (contDiff_deriv_of_succ (m := 1) hnu_cd) x).fun_mul hdg_x)
      have h2 := ((((hm_gx x).2.2.1.const_mul M).div_const T0).fun_mul (hdxSig1 x v)).fun_add
        (((hasDerivAt_of_contDiff1 (contDiff_deriv_of_succ (m := 1) hE_cd) x).const_mul
          eta).fun_mul hdgv_x)
      exact (h1.fun_add (h2.const_mul (kappa / M))).congr_deriv (by ring)
    have hbal_xx := dx_equation_general (M := M) (T0 := T0) (eta := eta) (kappa := kappa)
      (n := n) (u := u) (E := E) (nuEE := ν) (h := gx)
      (dtH := fun y w ↦ dirDeriv1 dtG (1, 0) (y, w))
      (R := R1) (hasDerivAt_of_contDiff1 hnu1 x) (hasDerivAt_of_contDiff1 hn1 x)
      (hasDerivAt_of_contDiff1 hu1 x) (hasDerivAt_of_contDiff1 hE1 x) (hnx x) hT.ne'
      (by rw [show (fun y ↦ gx y v) = fun y ↦ dirDeriv1 G (1, 0) (y, v) from
            funext fun y ↦ hgx_eq y v]
          exact (hasDerivAt_prod_x (hGx_cd.of_le (by decide)) x v).congr_deriv (hgxx_eq x v).symm)
      (hasDerivAt_prod_x (contDiff_fderiv_dir (m := 1) hdt_cd (1, 0)) x v) hdR1
      (by rw [hgxxx_eq, show (fun y ↦ gxx y v) = fun y ↦ dirDeriv2 G (1, 0) (1, 0) (y, v) from
            funext fun y ↦ hgxx_eq y v]; exact hasDerivAt_prod_x hGxx_cd x v)
      (by rw [hgxxv_eq, show (fun y ↦ gxv y v) = fun y ↦ dirDeriv2 G (1, 0) (0, 1) (y, v) from
            funext fun y ↦ hgxv_eq y v]
          exact (hasDerivAt_prod_x hGxv_cd x v).congr_deriv
            (dirDeriv2_symm hGx_cd (0, 1) (1, 0) (x, v)))
      (hm_gxx x).1 (hm_gxx x).2.1 (hm_gxx x).2.2.1 (hm_gxx x).2.2.2.1 (hm_gxx x).2.2.2.2
      (fun y ↦ hbal_x y v)
    rw [commutator_x_moment_zeroMoments (M * u x) (hzm_gxx x).2 (hm_gxx x).1.self_of_nhds.1
      (hm_gxx x).1.self_of_nhds.2, hcomm_id x v Igxx] at hbal_xx
    have hgxxv_w : (1 + v ^ 2) ^ 3 * |velDeriv1D gxx x v| ≤ Bg := by
      rw [hgxxv_eq]; exact hG3_w _ _ _ nu2_x nu2_x nu2_v 3 (by decide) x v
    have hTxx := hT_bd (h := gxx) (p := 3) (by decide) le_rfl hBg
      (hgxxx_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (fun w ↦ by rw [hgxxx_eq]; exact hG3_w _ _ _ nu2_x nu2_x nu2_x 4 le_rfl x w) hgxxv_w
    have hS := hmul_w (abs_nonneg kappa) (by rw [abs_neg]) (hSig_bd 3 le_rfl x v).2.2.2.2
    have hnu0 := hmul_w hBnu (hnu''_bd x) (hP1a x v)
    have hnu1' := hmul_w hBnu (hnu'_bd x) (hP1b x v)
    have hc1 := (hcommX_bd 3 v (by positivity) hIgxx_bd (hgxv_w 3 (by decide) x v)
      (hSig1_bd 3 le_rfl x v).1 (hE'_bd x)).trans_eq (show _ = r * BcommX by rw [hBcX_eq])
    have hc2 := (hcommX_bd 3 v (by positivity) (hIgx_bd x) (hgv_w 3 (by decide) x v)
      (hSig1_bd 3 le_rfl x v).2.2.1 (hE''_bd x)).trans_eq (show _ = r * BcommX by rw [hBcX_eq])
    have hRxx : (1 + v ^ 2) ^ 3 * |((-kappa * dxxSig x v - (deriv (deriv ν) x * gE t x v +
        deriv ν x * gx x v)) + (kappa / M) * (((M * Igxx / T0) *
          microSigma1D M T0 1 (u x) (deriv u x) v + eta * deriv E x * gxv x v) +
          ((M * I_gx x / T0) * dxSig1 x v + eta * deriv (deriv E) x * gv x v))) -
        deriv ν x * gx x v + (kappa / M) * ((M * Igxx / T0) *
          microSigma1D M T0 1 (u x) (deriv u x) v + eta * deriv E x * gxv x v)| ≤
        |kappa| * BSig + Bnu * (Kg * r) + 2 * (Bnu * (Kgx * r)) + 3 * (r * BcommX) := by
      have heq_rw : ((-kappa * dxxSig x v - (deriv (deriv ν) x * gE t x v + deriv ν x * gx x v)) +
          (kappa / M) * (((M * Igxx / T0) * microSigma1D M T0 1 (u x) (deriv u x) v +
            eta * deriv E x * gxv x v) + ((M * I_gx x / T0) * dxSig1 x v +
            eta * deriv (deriv E) x * gv x v))) - deriv ν x * gx x v +
          (kappa / M) * ((M * Igxx / T0) * microSigma1D M T0 1 (u x) (deriv u x) v +
            eta * deriv E x * gxv x v) =
          (-kappa * dxxSig x v - deriv (deriv ν) x * gE t x v) - deriv ν x * gx x v -
          deriv ν x * gx x v + (kappa / M) * ((M * Igxx / T0) *
            microSigma1D M T0 1 (u x) (deriv u x) v + eta * deriv E x * gxv x v) +
          (kappa / M) * ((M * I_gx x / T0) * dxSig1 x v + eta * deriv (deriv E) x * gv x v) +
          (kappa / M) * ((M * Igxx / T0) * microSigma1D M T0 1 (u x) (deriv u x) v +
            eta * deriv E x * gxv x v) := by ring
      rw [heq_rw]
      have htr : ∀ a b c d e f g : ℝ, |a - b - c - d + e + f + g| ≤
          |a| + |b| + |c| + |d| + |e| + |f| + |g| := fun a b c d e f g ↦ by
        linarith only [abs_add_le (a - b - c - d + e + f) g, abs_add_le (a - b - c - d + e) f,
          abs_add_le (a - b - c - d) e, abs_sub (a - b - c) d, abs_sub (a - b) c, abs_sub a b]
      calc _ ≤ (1 + v ^ 2) ^ 3 * _ := mul_le_mul_of_nonneg_left (htr _ _ _ _ _ _ _) (by positivity)
        _ = (1 + v ^ 2) ^ 3 * |-kappa * dxxSig x v| +
            (1 + v ^ 2) ^ 3 * |deriv (deriv ν) x * gE t x v| +
            (1 + v ^ 2) ^ 3 * |deriv ν x * gx x v| + (1 + v ^ 2) ^ 3 * |deriv ν x * gx x v| +
            (1 + v ^ 2) ^ 3 * |(kappa / M) * ((M * Igxx / T0) *
              microSigma1D M T0 1 (u x) (deriv u x) v + eta * deriv E x * gxv x v)| +
            (1 + v ^ 2) ^ 3 * |(kappa / M) * ((M * I_gx x / T0) * dxSig1 x v +
              eta * deriv (deriv E) x * gv x v)| +
            (1 + v ^ 2) ^ 3 * |(kappa / M) * ((M * Igxx / T0) *
              microSigma1D M T0 1 (u x) (deriv u x) v + eta * deriv E x * gxv x v)| := by ring
        _ ≤ _ := by
          have hs := add_le_add hS hnu0
          have h12 := add_le_add (add_le_add (add_le_add (add_le_add hs hnu1') hnu1') hc1) hc2
          exact (add_le_add h12 hc1).trans_eq (by ring)
    have h1 := abs_weighted_of_balance hnuStar (hnu_lo x) (by positivity) hbal_xx
      (hdt2_w _ _ nu2_x nu2_x 3 (by decide) x v) (hTxx.trans_eq (show _ = CT by rw [hCT_eq]; ring))
      hRxx
    calc _ ≤ (1 / nuStar) * (|kappa| * Bg + r * CT + (|kappa| * BSig + Bnu * (Kg * r) +
          2 * (Bnu * (Kgx * r)) + 3 * (r * BcommX))) := h1
      _ ≤ (1 / nuStar) * ((Mmax * r) * Bg + r * CT + ((Mmax * r) * BSig + Bnu * (Kg * r) +
          2 * (Bnu * (Kgx * r)) + 3 * (r * BcommX))) := by gcongr
      _ = Kgxx * r := by rw [hKgxx_eq]; ring
  have hP1e : ∀ x v, (1 + v ^ 2) ^ 2 * |gxv x v| ≤ Kgxv * r := fun x v ↦ by
    have hgxx0 : Integrable (gxx x) volume := by
      simpa [pow_zero, one_mul] using
        (abs_integral_pow_mul_le_pi (hgxx_m x) (hgxx_w 2 (by decide) x) (k := 0) (by decide)).1
    have hgxvx_c : Continuous (fun p : ℝ × ℝ ↦ spatialDeriv1D gxv p.1 p.2) := by
      convert (contDiff_fderiv_dir (m := 0) hGxx_cd (0, 1)).continuous using 1
      ext ⟨y, w⟩; exact hgxvx_eq y w
    have hgxvx_m : AEStronglyMeasurable (spatialDeriv1D gxv x) volume :=
      (hgxvx_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hgxvx_w : ∀ p ≤ 4, ∀ w, (1 + w ^ 2) ^ p * |spatialDeriv1D gxv x w| ≤ Bg := fun p hp w ↦ by
      rw [hgxvx_eq]; exact hG3_w _ _ _ nu2_x nu2_x nu2_v p hp x w
    have hdg_v : HasDerivAt (fun w ↦ gE t x w) (gv x v) v := by
      rw [hgv_eq]; exact hasDerivAt_prod_v (hG_cd.of_le (by decide)) x v
    have hdgv_v : HasDerivAt (fun w ↦ gv x w) (dirDeriv2 G (0, 1) (0, 1) (x, v)) v := by
      rw [show (fun w ↦ gv x w) = fun w ↦ dirDeriv1 G (0, 1) (x, w) from
        funext fun w ↦ hgv_eq x w]
      exact hasDerivAt_prod_v (hGv_cd.of_le (by decide)) x v
    have hdR1_v : HasDerivAt (fun w ↦ R1 x w)
        (-kappa * dvxSig x v - deriv ν x * gv x v + (kappa / M) *
          ((M * I_gx x / T0) * ((deriv u x / T0) * (3 * (v - M * u x) - (v - M * u x) ^ 3 / T0) *
            maxwellian1D 1 (M * u x) T0 v) + eta * deriv E x * dirDeriv2 G (0, 1) (0, 1) (x, v)))
        v :=
      (((hdvxSig x v).const_mul (-kappa)).fun_sub (hdg_v.const_mul (deriv ν x))).fun_add
        ((((hasDerivAt_microSigma1D_v M hT.ne' 1 (u x) (deriv u x) v).const_mul
          (M * I_gx x / T0)).fun_add (hdgv_v.const_mul (eta * deriv E x))).const_mul (kappa / M))
    have hbal_xv := dv_equation_general (M := M) (T0 := T0) (eta := eta) (kappa := kappa)
      (n := n) (u := u) (E := E) (nuEE := ν) (h := gx)
      (dtH := fun y w ↦ dirDeriv1 dtG (1, 0) (y, w)) (R := R1) (hnx x) hT
      (by rw [show (fun w ↦ gx x w) = fun w ↦ dirDeriv1 G (1, 0) (x, w) from
            funext fun w ↦ hgx_eq x w]
          exact (hasDerivAt_prod_v (hGx_cd.of_le (by decide)) x v).congr_deriv (hgxv_eq x v).symm)
      (hasDerivAt_prod_v (contDiff_fderiv_dir (m := 1) hdt_cd (1, 0)) x v) hdR1_v
      (by rw [hgxvx_eq, show (fun w ↦ gxx x w) = fun w ↦ dirDeriv2 G (1, 0) (1, 0) (x, w) from
            funext fun w ↦ hgxx_eq x w]; exact hasDerivAt_prod_v hGxx_cd x v)
      (by rw [hgxvv_eq, show (fun w ↦ gxv x w) = fun w ↦ dirDeriv2 G (1, 0) (0, 1) (x, w) from
            funext fun w ↦ hgxv_eq x w]; exact hasDerivAt_prod_v hGxv_cd x v)
      (fun w ↦ by
          change HasDerivAt (fun ξ ↦ gxx x ξ) (spatialDeriv1D gxv x w) w
          rw [hgxvx_eq, show (fun ξ ↦ gxx x ξ) = fun ξ ↦
            dirDeriv2 G (1, 0) (1, 0) (x, ξ) from funext fun ξ ↦ hgxx_eq x ξ]
          exact hasDerivAt_prod_v hGxx_cd x w)
      (hzm_gxx x).1 (hzm_gxx x).2 hgxx0 (hm_gxx x).1.self_of_nhds.1 (hm_gxx x).1.self_of_nhds.2
      (by simpa only [pow_one] using (abs_integral_pow_mul_le_pi hgxvx_m (hgxvx_w 2 (by decide))
            (k := 1) (by decide)).1)
      (abs_integral_pow_mul_le_pi hgxvx_m (hgxvx_w 2 (by decide)) (k := 2) le_rfl).1
      (fun w ↦ hbal_x x w)
    have hproj0 : maxwellianProjPerp1D (n x) (M * u x) T0 (gxx x) v = gxx x v := by
      rw [maxwellianProjPerp1D_apply, maxwellianProj1D_eq_zero_of_moments_zero (n x) (M * u x) T0
        (hzm_gxx x).1 (by
          rw [show (fun w ↦ (w - M * u x) * gxx x w) = fun w ↦ w * gxx x w - (M * u x) * gxx x w
            from funext fun _ ↦ by ring, integral_sub (hm_gxx x).1.self_of_nhds.1
            (hgxx0.const_mul _), integral_const_mul, (hzm_gxx x).2, (hzm_gxx x).1]
          ring) v, sub_zero]
    rw [hproj0] at hbal_xv
    have hgxvv_w : (1 + v ^ 2) ^ 2 * |velDeriv1D gxv x v| ≤ Bg := by
      rw [hgxvv_eq]; exact hG3_w _ _ _ nu2_x nu2_v nu2_v 2 (by decide) x v
    have hTxv := hT_bd (h := gxv) (p := 2) (by decide) (by decide) hBg hgxvx_m
      (hgxvx_w 3 (by decide)) hgxvv_w
    have hS := hmul_w (abs_nonneg kappa) (by rw [abs_neg]) (hSig_bd 2 (by decide) x v).2.2.2.1
    have hnu1' := hmul_w hBnu (hnu'_bd x) (hP1c x v)
    have hcX := (hcommX_bd 2 v (by positivity) (hIgx_bd x)
      (hG2_w _ _ nu2_v nu2_v 2 (by decide) x v) (hSig1_bd 2 (by decide) x v).2.1
      (hE'_bd x)).trans_eq (show _ = r * BcommX by rw [hBcX_eq])
    have hIgxx_bd : |∫ w, w ^ 2 * gxx x w| ≤ Real.pi * Bg :=
      (abs_integral_pow_mul_le_pi (hgxx_m x) (hgxx_w 2 (by decide) x) (k := 2) le_rfl).2
    have hcV := hcommV_bd x v (∫ w, w ^ 2 * gxx x w) (gxx x v) hIgxx_bd (hgxx_w 2 (by decide) x v)
    have hRxv : (1 + v ^ 2) ^ 2 * |(-kappa * dvxSig x v - deriv ν x * gv x v + (kappa / M) *
          ((M * I_gx x / T0) * ((deriv u x / T0) * (3 * (v - M * u x) - (v - M * u x) ^ 3 / T0) *
            maxwellian1D 1 (M * u x) T0 v) + eta * deriv E x * dirDeriv2 G (0, 1) (0, 1) (x, v))) +
        (kappa / M) * (-gxx x v + ((∫ w, w ^ 2 * gxx x w) / (n x * T0)) *
          (1 - (v - M * u x) ^ 2 / T0) * maxwellian1D (n x) (M * u x) T0 v)| ≤
        |kappa| * BSig + Bnu * (Kgv * r) + r * BcommX + r * (Bg + Kv_p) := by
      have htr : ∀ a b c d : ℝ, |(a - b + c) + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
        linarith only [abs_add_le (a - b + c) d, abs_add_le (a - b) c, abs_sub a b]
      calc _ ≤ (1 + v ^ 2) ^ 2 * _ := mul_le_mul_of_nonneg_left (htr _ _ _ _) (by positivity)
        _ = (1 + v ^ 2) ^ 2 * |-kappa * dvxSig x v| + (1 + v ^ 2) ^ 2 * |deriv ν x * gv x v| +
            (1 + v ^ 2) ^ 2 * |(kappa / M) * ((M * I_gx x / T0) * ((deriv u x / T0) *
              (3 * (v - M * u x) - (v - M * u x) ^ 3 / T0) * maxwellian1D 1 (M * u x) T0 v) +
              eta * deriv E x * dirDeriv2 G (0, 1) (0, 1) (x, v))| +
            (1 + v ^ 2) ^ 2 * |(kappa / M) * (-gxx x v + ((∫ w, w ^ 2 * gxx x w) / (n x * T0)) *
              (1 - (v - M * u x) ^ 2 / T0) * maxwellian1D (n x) (M * u x) T0 v)| := by ring
        _ ≤ _ := add_le_add (add_le_add (add_le_add hS hnu1') hcX) hcV
    have h1 := abs_weighted_of_balance hnuStar (hnu_lo x) (by positivity) hbal_xv
      (hdt2_w _ _ nu2_x nu2_v 2 (by decide) x v) (hTxv.trans_eq (show _ = CT by rw [hCT_eq]; ring))
      hRxv
    calc _ ≤ (1 / nuStar) * (|kappa| * Bg + r * CT + (|kappa| * BSig + Bnu * (Kgv * r) +
          r * BcommX + r * (Bg + Kv_p))) := h1
      _ ≤ (1 / nuStar) * ((Mmax * r) * Bg + r * CT + ((Mmax * r) * BSig + Bnu * (Kgv * r) +
          r * BcommX + r * (Bg + Kv_p))) := by gcongr
      _ = Kgxv * r := by rw [hKgxv_eq]; ring
  have hP2a : ∀ x v, (1 + v ^ 2) ^ 2 * |gE t x v| ≤ C1 * (|kappa| + r ^ 2) := fun x v ↦ by
    have hT2 := hT_bd (h := gE t) (p := 2) (by decide) (by decide) (mul_nonneg hKgx_nn hr_nn)
      (hgx_m x) (hP1b x) (hP1c x v)
    have hSig0 := hmul_w (abs_nonneg kappa) (by rw [abs_neg]) (hSig_bd 2 (by decide) x v).1
    have h1 := abs_weighted_of_balance hnuStar (hnu_lo x) (by positivity) (hbal0 x v)
      (hdt_w 2 (by decide) x v) hT2 hSig0
    have hm1 : Bg + BSig ≤ max (Bg + BSig) (Kt * Kgx + Cf * Kgv) := le_max_left _ _
    have hm2 : Kt * Kgx + Cf * Kgv ≤ max (Bg + BSig) (Kt * Kgx + Cf * Kgv) := le_max_right _ _
    have hrk : |kappa| / |M| = r := rfl
    calc _ ≤ (1 / nuStar) * (|kappa| * Bg + r * (Kt * (Kgx * r) + Cf * (Kgv * r)) +
          |kappa| * BSig) := by rwa [hrk] at h1
      _ = (1 / nuStar) * (|kappa| * (Bg + BSig) + r ^ 2 * (Kt * Kgx + Cf * Kgv)) := by ring
      _ ≤ (1 / nuStar) * (|kappa| * max (Bg + BSig) (Kt * Kgx + Cf * Kgv) +
          r ^ 2 * max (Bg + BSig) (Kt * Kgx + Cf * Kgv)) := by gcongr
      _ = C1 * (|kappa| + r ^ 2) := by rw [hC1_eq]; ring
  have hP2b : ∀ x v, (1 + v ^ 2) ^ 2 * |gx x v| ≤ C2 * (|kappa| + r ^ 2) := fun x v ↦ by
    have hT2 := hT_bd (h := gx) (p := 2) (by decide) (by decide) (mul_nonneg hKgxx_nn hr_nn)
      (hgxx_m x) (hP1d x) (hP1e x v)
    have hIgx_r : |I_gx x| ≤ Real.pi * (Kgx * r) :=
      (abs_integral_pow_mul_le_pi (hgx_m x)
        (fun w ↦ weighted_pow_down (by decide : 2 ≤ 3) (hP1b x w)) (k := 2) le_rfl).2
    have hS := hmul_w (abs_nonneg kappa) (by rw [abs_neg]) (hSig_bd 2 (by decide) x v).2.2.1
    have hnu2 := hmul_w hBnu (hnu'_bd x) (hP2a x v)
    have hcX2 := hcommX_bd 2 v (by positivity) hIgx_r (hP1c x v)
      (hSig1_bd 2 (by decide) x v).1 (hE'_bd x)
    have hR2 : (1 + v ^ 2) ^ 2 * |R1 x v| ≤ |kappa| * BSig + Bnu * (C1 * (|kappa| + r ^ 2)) +
        r * ((Real.pi * (Kgx * r) / T0) * BS1 * Mmax + Cf * (Kgv * r)) := by
      have htri : |R1 x v| ≤ |-kappa * dxSig x v| + |deriv ν x * gE t x v| +
          |(kappa / M) * ((M * I_gx x / T0) * microSigma1D M T0 1 (u x) (deriv u x) v +
            eta * deriv E x * gv x v)| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      calc _ ≤ (1 + v ^ 2) ^ 2 * _ := mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (1 + v ^ 2) ^ 2 * |-kappa * dxSig x v| + (1 + v ^ 2) ^ 2 * |deriv ν x * gE t x v| +
            (1 + v ^ 2) ^ 2 * |(kappa / M) * ((M * I_gx x / T0) *
              microSigma1D M T0 1 (u x) (deriv u x) v + eta * deriv E x * gv x v)| := by ring
        _ ≤ _ := add_le_add (add_le_add hS hnu2) hcX2
    have h1 := abs_weighted_of_balance hnuStar (hnu_lo x) (by positivity) (hbal_x x v)
      (hdt1_w _ nu2_x 2 (by decide) x v) hT2 hR2
    have hm1 : C2_k ≤ max C2_k C2_s := le_max_left _ _
    have hm2 : C2_s ≤ max C2_k C2_s := le_max_right _ _
    have hrk : |kappa| / |M| = r := rfl
    calc _ ≤ (1 / nuStar) * (|kappa| * Bg + r * (Kt * (Kgxx * r) + Cf * (Kgxv * r)) +
          (|kappa| * BSig + Bnu * (C1 * (|kappa| + r ^ 2)) +
            r * ((Real.pi * (Kgx * r) / T0) * BS1 * Mmax + Cf * (Kgv * r)))) := by rwa [hrk] at h1
      _ = (1 / nuStar) * (|kappa| * (Bg + BSig + Bnu * C1) + r ^ 2 * (Bnu * C1 +
          (Real.pi * Kgx / T0) * BS1 * Mmax + Cf * Kgv + Kt * Kgxx + Cf * Kgxv)) := by ring
      _ = (1 / nuStar) * (|kappa| * C2_k + r ^ 2 * C2_s) := by rw [hC2k_eq, hC2s_eq]
      _ ≤ (1 / nuStar) * (|kappa| * max C2_k C2_s + r ^ 2 * max C2_k C2_s) := by gcongr
      _ = C2 * (|kappa| + r ^ 2) := by rw [hC2_eq]; ring
  exact ⟨hP2a, hP2b⟩

end Bootstrap

end Papers.arxiv_2608_07197
