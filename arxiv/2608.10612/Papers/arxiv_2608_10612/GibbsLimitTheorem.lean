module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.GibbsLimit

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Repaired Density and Uniform `D_{Nkl}` Power-Ratio Asymptotics

First part of the completion of Theorem 6.1 (`\label{Thm:limit}`, Section 6.1, lines 1703–1755
and 2350–2398) of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics: A Modern
Exposition* (`arXiv:2608.10612v1`) under standard Lean axioms. The shifted-temperature `D_{Nkl}`
asymptotics `(6.30)`–`(6.31)`, `(6.4)`, `(6.32)`–`(6.37)`, Arzelà–Ascoli subsequence extraction, and
Theorem 6.1 follow in `ShiftedPartitionLimit.lean`, `OneCellExpBound.lean`,
`OneCellDerivativeIdentities.lean`, `OneCellDerivativeBounds.lean`, `OneCellCompactness.lean`, and
`OneCellGibbsLimit.lean`.

## Main declarations

* `Papers.«arxiv-2608.10612».phiNl_oneCell_repaired`: one-cell finite-`N` density `(5.22)` with
  the exact `(5.17)`/`(5.20)` factor `(C_{N,k₀,l}(B'))^{k₀ - k₁}` restored.
* `Papers.«arxiv-2608.10612».D_Nkl_anti_k`,
  `Papers.«arxiv-2608.10612».tendstoUniformlyOn_D_Nkl_of_g_bounds`,
  `Papers.«arxiv-2608.10612».tendstoUniformlyOn_D_Nkl_of_shift`: `L^p`-monotonicity and uniform
  convergence of `D_{Nkl}` to `C(ρ₀, b)` for every real `k` from `(6.3)`.
* `Papers.«arxiv-2608.10612».tendstoUniformlyOn_D_Nkl_pow_div_D_N0l_pow`: uniform `k`-shift
  power-ratio asymptotics `(6.22)` for `D_{Nkl}`.

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 6, lines 1703–1755 and
  2350–2398):
  - `(6.3)` -> `D_{Nkl} → C` and `(6.22)` for `D_{Nkl}`:
    `tendstoUniformlyOn_D_Nkl_of_g_bounds`, `tendstoUniformlyOn_D_Nkl_of_shift`,
    `tendstoUniformlyOn_D_Nkl_pow_div_D_N0l_pow`.

## Formalization notes

* Restoring `(C_{N,k₀,l}(B'))^{k₀ - k₁}` in `phiNl_oneCell_repaired` yields exact `(6.31)`
  with `(A₀ / π)^{3l/2}` in front of `D_{N,0,l}^n / C_{N,0,l}^n`, whereas printed `(5.22)` carries
  the extra factor `C₀^{3l/2}` when `C₀ ≠ 1`. See `Papers/arxiv-2608.10612/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

open Bornology Filter Finset MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. Repaired `(5.20)`/`(5.22)` Density and Uniform `D_{Nkl}` Bounds -/

/-- Repaired one-cell finite-`N` marginal density retaining the exact `(5.17)`/`(5.20)` factor
`(C_{N,k₀,l}(B'))^{k₀ - k₁}` omitted between `(5.17)` and `(5.20)`/`(5.22)`. -/
def phiNl_oneCell_repaired (N l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3) (ρ B : ℝ)
    (ubar : Space3) (x u : Space3) (ξ v : Fin l → Space3) : ℝ :=
  let n : ℝ := 3 * (N : ℝ) / 2
  let k₀ : ℝ := 5 / 2
  let k₁ : ℝ := (3 * (l : ℝ) + 5) / 2
  let V_Nl : ℝ := (∑ j : Fin l, ‖u - ubar + v j‖ ^ 2) +
    ((N - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (u - ubar + v j)‖ ^ 2
  let W_l : ℝ := K * ∑ j : Fin l, ∑ k ∈ Finset.univ.erase j, Φ (‖ξ j - ξ k‖)
  let B' : ℝ := B / (1 - (B / n) * W_l - (B / n) * V_Nl)
  phiNl_oneCell N l K ε Φ R ρ B ubar x u ξ v * (C_Nkl N k₀ l K ε Φ R B') ^ (k₀ - k₁)

theorem phiNl_oneCell_repaired_def (N l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3) (ρ B : ℝ)
    (ubar : Space3) (x u : Space3) (ξ v : Fin l → Space3) :
    phiNl_oneCell_repaired N l K ε Φ R ρ B ubar x u ξ v =
      let n : ℝ := 3 * (N : ℝ) / 2
      let k₀ : ℝ := 5 / 2
      let k₁ : ℝ := (3 * (l : ℝ) + 5) / 2
      let V_Nl : ℝ := (∑ j : Fin l, ‖u - ubar + v j‖ ^ 2) +
        ((N - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (u - ubar + v j)‖ ^ 2
      let W_l : ℝ := K * ∑ j : Fin l, ∑ k ∈ Finset.univ.erase j, Φ (‖ξ j - ξ k‖)
      let B' : ℝ := B / (1 - (B / n) * W_l - (B / n) * V_Nl)
      phiNl_oneCell N l K ε Φ R ρ B ubar x u ξ v *
        (C_Nkl N k₀ l K ε Φ R B') ^ (k₀ - k₁) := by
  unfold phiNl_oneCell_repaired; rfl

private lemma eps_rho_pos_gt {N : ℕ} (hN : 1 ≤ N) {D ρ : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    {R : Set Space3} (hR_pos : 0 < volume.real R) :
    0 < (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ) :=
  Real.rpow_pos_of_pos (div_pos (mul_pos hρ hR_pos)
    (mul_pos (Nat.cast_pos.mpr (by omega)) hD)) _

private lemma d_nkl_pos_iff_pow_pos_gt {N l : ℕ} {k K ε b : ℝ} {Φ : ℝ → ℝ} {R : Set Space3}
    {x₀ : Config3 l} (hp : 0 < 3 * (N : ℝ) / 2 - k) :
    0 < D_Nkl N k l K ε Φ R x₀ b ↔ 0 < D_Nkl_pow N k l K ε Φ R x₀ b := by
  rw [D_Nkl_def]
  refine ⟨fun h ↦ lt_of_le_of_ne (D_Nkl_pow_nonneg ..) fun h0 ↦ ?_,
    fun h ↦ Real.rpow_pos_of_pos h _⟩
  rw [← h0, Real.zero_rpow (inv_pos.mpr hp).ne'] at h; exact h.false

/-- `L^p`-norm monotonicity in `k` for `D_{Nkl}`: `D_{N,k₂,l}(x₀; b) ≤ D_{N,k₁,l}(x₀; b)`
whenever `k₁ ≤ k₂ < 3 N / 2`. -/
theorem D_Nkl_anti_k {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {N l : ℕ} (hN : 1 ≤ N) {k₁ k₂ K ε b : ℝ} (hk₁₂ : k₁ ≤ k₂)
    (hk₂ : k₂ < 3 * (N : ℝ) / 2) (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 ≤ b)
    {R : Set Space3} (hR_pos : 0 < volume.real R) (x₀ : Config3 l) :
    D_Nkl N k₂ l K ε Φ R x₀ b ≤ D_Nkl N k₁ l K ε Φ R x₀ b := by
  let m : ℕ := N - l
  let S : Set (Config3 m) := Set.pi Set.univ (fun _ : Fin m ↦ R)
  have h_fin_S := fact_volume_pi_lt_top m hR_pos
  let c : ℝ≥0∞ := ENNReal.ofReal (volume.real R ^ (-(m : ℝ)))
  let μ : Measure (Config3 m) := c • volume.restrict S
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, c]
    rw [← ofReal_measureReal (s := S) h_fin_S.out.ne, volume_real_pi_config3 m R,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast (volume.real R) m,
      ← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  let n : ℝ := 3 * (N : ℝ) / 2
  have hn_pos : 0 < n := by have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; dsimp [n]; linarith
  let W : Config3 m → ℝ := fun y ↦ W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y
  let f : Config3 m → ℝ := fun y ↦ posPart (1 - (b / n) * W y)
  have hcont := hasMorreyPairPotential_continuousOn hΦ
  have hW_meas : AEStronglyMeasurable W (volume.restrict S) :=
    (aestronglyMeasurable_wFree K ε hcont hε S).add
      (aestronglyMeasurable_wCross K ε hcont hε x₀ S)
  obtain ⟨M, hM_nn, hW_lb⟩ := free_plus_cross_bddBelow_ae hΦ hK hε x₀ R (m := m)
  have hf_meas_μ : AEStronglyMeasurable f μ :=
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub (hW_meas.const_mul (b / n)))).smul_measure c
  have heLp_eq : ∀ {k : ℝ}, k < n →
      eLpNorm' f (n - k) μ = ENNReal.ofReal (D_Nkl N k l K ε Φ R x₀ b) := fun {k} hk ↦ by
    have hp_pos : 0 < n - k := sub_pos.mpr hk
    have hint_S : IntegrableOn (fun y ↦ f y ^ (n - k)) S :=
      integrableOn_posPart_energy hW_meas hW_lb hM_nn (div_nonneg hb hn_pos.le) hp_pos.le hR_pos
    rw [eLpNorm'_eq_lintegral_eNorm, lintegral_smul_measure]
    have hcongr : ∫⁻ y in S, ‖f y‖ₑ ^ (n - k) = ∫⁻ y in S, ENNReal.ofReal (f y ^ (n - k)) :=
      lintegral_congr fun y ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (posPart_nonneg _),
          ← ENNReal.ofReal_rpow_of_nonneg (posPart_nonneg _) hp_pos.le]
    have hint_nn : 0 ≤ volume.real R ^ (-(m : ℝ)) * ∫ y in S, f y ^ (n - k) :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Real.rpow_nonneg (posPart_nonneg _) _)
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_S
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (posPart_nonneg _) _)]
    have hD_int : ∫ y in S, f y ^ (n - k) =
        ∫ y in S, posPart (1 - (b / n) * W_Nl_free K ε Φ y -
          (b / n) * W_Nl_cross K ε Φ x₀ y) ^ (n - k) :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp [f, W]; rw [mul_add, sub_sub])
    rw [smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.ofReal_rpow_of_nonneg hint_nn (one_div_nonneg.mpr hp_pos.le),
      hD_int, one_div, D_Nkl_def, D_Nkl_pow_def]
  have hle := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (sub_pos.mpr hk₂)
    (show n - k₂ ≤ n - k₁ by linarith) hf_meas_μ
  rw [hμ_univ, ENNReal.one_rpow, mul_one, heLp_eq hk₂, heLp_eq (hk₁₂.trans_lt hk₂)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (D_Nkl_nonneg ..)).mp hle

private lemma D_Nkl_uniform_lower_const {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (l : ℕ) :
    ∃ L_D ≥ 0, ∀ {N : ℕ} {K ε : ℝ} {R : Set Space3} (x₀ : Config3 l),
      1 ≤ N → l ≤ N → 0 ≤ K → 0 < ε →
      ∀ᵐ y ∂(volume.restrict (Set.pi Set.univ (fun _ : Fin (N - l) ↦ R))),
        -((N : ℝ) * K * L_D) ≤ W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y := by
  obtain ⟨m_bd, hm0, hm_bd⟩ := hasMorreyPairPotential_bddBelow hΦ
  obtain ⟨L, hL_nn, hL⟩ := free_plus_cross_lower_bound hΦ hm0 hm_bd
  let L_D : ℝ := L + ((l * (l - 1) : ℕ) : ℝ) * m_bd
  refine ⟨L_D, by positivity, fun {N K ε R} x₀ hN hl hK hε ↦ ?_⟩
  filter_upwards [ae_restrict_of_ae (ae_injective_config3 (N - l)),
    ae_restrict_of_ae (ae_disjoint_config3 l (N - l) x₀)] with y hy hy_disj
  have h1 := mul_le_mul_of_nonneg_left (hL hε hl x₀ y hy hy_disj) hK
  rw [W_Nl_free_def, W_Nl_cross_def]
  have hW_eq : K * ∑ i : Fin (N - l), ∑ j ∈ Finset.univ.erase i, Φ (‖y i - y j‖ / ε) +
      2 * K * ∑ i : Fin l, ∑ j : Fin (N - l), Φ (‖x₀ i - y j‖ / ε) =
      K * ((∑ i : Fin (N - l), ∑ j ∈ Finset.univ.erase i, Φ (‖y i - y j‖ / ε)) +
        2 * ∑ i : Fin l, ∑ j : Fin (N - l), Φ (‖x₀ i - y j‖ / ε)) := by ring
  rw [hW_eq]
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have htail : ((l * (l - 1) : ℕ) : ℝ) * m_bd ≤ (N : ℝ) * (((l * (l - 1) : ℕ) : ℝ) * m_bd) :=
    le_mul_of_one_le_left (by positivity) hN_ge1
  have h2 : -((N : ℝ) * K * L_D) ≤ -(K * ((N : ℝ) * L + ((l * (l - 1) : ℕ) : ℝ) * m_bd)) := by
    dsimp [L_D]; nlinarith [mul_le_mul_of_nonneg_left htail hK]
  linarith

private lemma D_Nkl_le_and_pow_squeeze {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (l : ℕ) :
    ∃ L_D ≥ 0, ∀ {N : ℕ} {k₁ k₂ K ε b : ℝ} {R : Set Space3} (x₀ : Config3 l),
      1 ≤ N → l ≤ N → k₁ ≤ k₂ → k₂ < 3 * (N : ℝ) / 2 →
      0 ≤ K → 0 < ε → 0 ≤ b → 0 < volume.real R →
      D_Nkl N k₁ l K ε Φ R x₀ b ≤ 1 + (2 / 3) * b * K * L_D ∧
      D_Nkl_pow N k₁ l K ε Φ R x₀ b ≤
        D_Nkl_pow N k₂ l K ε Φ R x₀ b * (1 + (2 / 3) * b * K * L_D) ^ (k₂ - k₁) := by
  obtain ⟨L_D, hLD_nn, hW_lb_gen⟩ := D_Nkl_uniform_lower_const hΦ l
  refine ⟨L_D, hLD_nn, fun {N k₁ k₂ K ε b R} x₀ hN hl hk₁₂ hk₂ hK hε hb hR_pos ↦ ?_⟩
  let m : ℕ := N - l; let S : Set (Config3 m) := Set.pi Set.univ (fun _ : Fin m ↦ R)
  have h_fin_S := fact_volume_pi_lt_top m hR_pos
  let n : ℝ := 3 * (N : ℝ) / 2
  have hn_pos : 0 < n := by have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; dsimp [n]; linarith
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let A : ℝ := 1 + (2 / 3) * b * K * L_D
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hcont := hasMorreyPairPotential_continuousOn hΦ
  have hW_meas : AEStronglyMeasurable (fun y ↦ W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y)
      (volume.restrict S) :=
    (aestronglyMeasurable_wFree K ε hcont hε S).add
      (aestronglyMeasurable_wCross K ε hcont hε x₀ S)
  have hW_lb := hW_lb_gen x₀ hN hl hK hε (R := R)
  have hvol_S : volume.real R ^ (-(m : ℝ)) * volume.real S = 1 := by
    rw [volume_real_pi_config3, ← Real.rpow_natCast (volume.real R) m,
      ← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero]
  have hu_int : ∀ k : ℝ, k < n → IntegrableOn (fun y : Config3 m ↦
      posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y) ^ (n - k))
      S := fun k hk ↦
    (integrableOn_posPart_energy hW_meas hW_lb (by positivity)
      (div_nonneg hb hn_pos.le) (p := n - k) (by linarith) hR_pos).congr
      (Eventually.of_forall fun y ↦ by dsimp only; rw [mul_add, sub_sub])
  have hu_le_A : ∀ᵐ y ∂(volume.restrict S),
      posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y) ≤ A := by
    filter_upwards [hW_lb] with y hy
    rw [posPart_def]
    have h1 := mul_le_mul_of_nonneg_left hy (div_nonneg hb hn_pos.le)
    have hcalc : (b / n) * ((N : ℝ) * K * L_D) = (2 / 3) * b * K * L_D := by
      dsimp [n]; field_simp [hN_ne]
    exact max_le (by dsimp [A]; linarith) hA_pos.le
  have hk₁ : k₁ < n := hk₁₂.trans_lt hk₂
  have hD_le_pow : D_Nkl_pow N k₁ l K ε Φ R x₀ b ≤ A ^ (n - k₁) := by
    have hae : ∀ᵐ y ∂(volume.restrict S),
        posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y) ^
          (n - k₁) ≤ A ^ (n - k₁) := by
      filter_upwards [hu_le_A] with y hy
      exact Real.rpow_le_rpow (posPart_nonneg _) hy (sub_nonneg.mpr hk₁.le)
    have hint := (integral_mono_ae (hu_int k₁ hk₁) (integrable_const _) hae).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])
    rw [D_Nkl_pow_def]
    calc volume.real R ^ (-(m : ℝ)) * ∫ y in S, _
        ≤ volume.real R ^ (-(m : ℝ)) * (volume.real S * A ^ (n - k₁)) :=
          mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg hR_pos.le _)
      _ = A ^ (n - k₁) := by rw [← mul_assoc, hvol_S, one_mul]
  have hD_le : D_Nkl N k₁ l K ε Φ R x₀ b ≤ A := by
    rw [D_Nkl_def]
    have hp_pos : 0 < n - k₁ := sub_pos.mpr hk₁
    exact (Real.rpow_le_rpow (D_Nkl_pow_nonneg ..) hD_le_pow (inv_pos.mpr hp_pos).le).trans_eq
      (by rw [← Real.rpow_mul hA_pos.le, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one])
  have hae_sq : ∀ᵐ y ∂(volume.restrict S),
      posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y) ^ (n - k₁) ≤
      posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y) ^ (n - k₂) *
        A ^ (k₂ - k₁) := by
    filter_upwards [hu_le_A] with y hy
    let u := posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y)
    have hu_nn : 0 ≤ u := posPart_nonneg _
    rcases hu_nn.eq_or_lt with hu0 | hu_pos
    · change u ^ (n - k₁) ≤ u ^ (n - k₂) * A ^ (k₂ - k₁)
      rw [← hu0, Real.zero_rpow (sub_pos.mpr hk₁).ne',
        Real.zero_rpow (sub_pos.mpr hk₂).ne', zero_mul]
    · change u ^ (n - k₁) ≤ u ^ (n - k₂) * A ^ (k₂ - k₁)
      rw [show n - k₁ = (n - k₂) + (k₂ - k₁) by ring, Real.rpow_add hu_pos]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu_nn hy (sub_nonneg.mpr hk₁₂))
        (Real.rpow_nonneg hu_nn _)
  have hint_sq := (integral_mono_ae (hu_int k₁ hk₁) ((hu_int k₂ hk₂).mul_const _) hae_sq).trans_eq
    (integral_mul_const _ _)
  refine ⟨hD_le, ?_⟩
  rw [D_Nkl_pow_def, D_Nkl_pow_def]
  exact (mul_le_mul_of_nonneg_left hint_sq (Real.rpow_nonneg hR_pos.le _)).trans_eq (by ring)

private lemma d_nkl_pos_of_zero_pos {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} (hN : 1 ≤ N) (hl : l ≤ N) {k K ε b : ℝ}
    (hk : k < 3 * (N : ℝ) / 2) (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 ≤ b) {R : Set Space3}
    (hR_pos : 0 < volume.real R) {x₀ : Config3 l} (hD0 : 0 < D_Nkl N 0 l K ε Φ R x₀ b) :
    0 < D_Nkl N k l K ε Φ R x₀ b := by
  have hn_pos : 0 < 3 * (N : ℝ) / 2 := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; linarith
  rcases le_or_gt k 0 with hk0 | hk0
  · exact hD0.trans_le (D_Nkl_anti_k hΦ hN hk0 hn_pos hK hε hb hR_pos x₀)
  · obtain ⟨L_D, _, hsq⟩ := D_Nkl_le_and_pow_squeeze hΦ l
    have hpow0 : 0 < D_Nkl_pow N 0 l K ε Φ R x₀ b :=
      (d_nkl_pos_iff_pow_pos_gt (by linarith)).mp hD0
    have h1 := (hsq x₀ hN hl hk0.le hk hK hε hb hR_pos).2
    have hpow_k : 0 < D_Nkl_pow N k l K ε Φ R x₀ b := by
      by_contra hle; push Not at hle
      have h0 : D_Nkl_pow N k l K ε Φ R x₀ b = 0 := le_antisymm hle (D_Nkl_pow_nonneg ..)
      rw [h0, zero_mul] at h1; linarith
    exact (d_nkl_pos_iff_pow_pos_gt (sub_pos.mpr hk)).mpr hpow_k

private lemma d_nkl_pos_of_shift {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} (hN : 1 ≤ N) (hl : l ≤ N)
    {k₁ k₂ K ε b : ℝ} (hk₁ : k₁ < 3 * (N : ℝ) / 2) (hk₂ : k₂ < 3 * (N : ℝ) / 2)
    (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 ≤ b) {R : Set Space3} (hR_pos : 0 < volume.real R)
    {x₀ : Config3 l} (hD₁ : 0 < D_Nkl N k₁ l K ε Φ R x₀ b) :
    0 < D_Nkl N k₂ l K ε Φ R x₀ b := by
  have hD0 : 0 < D_Nkl N 0 l K ε Φ R x₀ b := by
    rcases le_or_gt 0 k₁ with hk0 | hk0
    · exact hD₁.trans_le (D_Nkl_anti_k hΦ hN hk0 hk₁ hK hε hb hR_pos x₀)
    · obtain ⟨L_D, _, hsq⟩ := D_Nkl_le_and_pow_squeeze hΦ l
      have hn_pos : 0 < 3 * (N : ℝ) / 2 := by
        have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; linarith
      have hpow1 : 0 < D_Nkl_pow N k₁ l K ε Φ R x₀ b :=
        (d_nkl_pos_iff_pow_pos_gt (sub_pos.mpr hk₁)).mp hD₁
      have h1 := (hsq x₀ hN hl hk0.le hn_pos hK hε hb hR_pos).2
      have hpow0 : 0 < D_Nkl_pow N 0 l K ε Φ R x₀ b := by
        by_contra hle; push Not at hle
        have h0 : D_Nkl_pow N 0 l K ε Φ R x₀ b = 0 := le_antisymm hle (D_Nkl_pow_nonneg ..)
        rw [h0, zero_mul] at h1; linarith
      exact (d_nkl_pos_iff_pow_pos_gt (by linarith)).mpr hpow0
  exact d_nkl_pos_of_zero_pos hΦ hN hl hk₂ hK hε hb hR_pos hD0

private lemma tendstoUniformlyOn_rpow_mul_gt {α : Type*} {F : ℕ → α → ℝ} {G : α → ℝ}
    {K : Set α} {t c : ℕ → ℝ} {B : ℝ} (_ : 0 ≤ B)
    (hF_bd : ∀ᶠ m in atTop, ∀ p ∈ K, 0 ≤ F m p ∧ F m p ≤ B)
    (hG_bd : ∀ p ∈ K, 0 ≤ G p ∧ G p ≤ B) (hFG : TendstoUniformlyOn F G atTop K)
    (ht : Tendsto t atTop (𝓝 1)) (hc : Tendsto c atTop (𝓝 1)) :
    TendstoUniformlyOn (fun m p ↦ F m p ^ t m * c m) G atTop K := by
  have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (s := Icc 0 B ×ˢ Icc (1 / 2 : ℝ) 2)
    fun q hq ↦ (Real.continuousAt_rpow_of_pos q (by linarith [hq.2.1])).continuousWithinAt
  rw [Metric.tendstoUniformlyOn_iff] at hFG ⊢; intro ε hε
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  have ht_ev : ∀ᶠ m in atTop, |t m - 1| < δ ∧ t m ∈ Icc (1 / 2 : ℝ) 2 := by
    filter_upwards [Metric.tendsto_nhds.mp ht (min δ (1 / 2)) (lt_min hδ (by norm_num))] with m hm
    rw [Real.dist_eq] at hm; have hlt := abs_lt.mp hm
    exact ⟨abs_lt.mpr ⟨(neg_le_neg (min_le_left _ _)).trans_lt hlt.1,
        hlt.2.trans_le (min_le_left _ _)⟩,
      ⟨by linarith [hlt.1, min_le_right δ (1 / 2)], by linarith [hlt.2, min_le_right δ (1 / 2)]⟩⟩
  have hM_pos : 0 < B + ε / 2 + 1 := by positivity
  filter_upwards [hF_bd, hFG (min δ 1) (lt_min hδ zero_lt_one), ht_ev,
    Metric.tendsto_nhds.mp hc (ε / (2 * (B + ε / 2 + 1))) (by positivity)]
    with m hFm hFGm htm hcm p hp
  have hdist_lt : dist (G p, (1 : ℝ)) (F m p, t m) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(hFGm p hp).trans_le (min_le_left _ _),
      by simpa [Real.dist_eq, abs_sub_comm] using htm.1⟩
  have hrpow : |G p - F m p ^ t m| < ε / 2 := by
    simpa [Real.dist_eq, Real.rpow_one] using hδ_bd (G p, 1)
      ⟨hG_bd p hp, ⟨by norm_num, by norm_num⟩⟩ (F m p, t m) ⟨hFm p hp, htm.2⟩ hdist_lt
  have hX_bd : F m p ^ t m ≤ B + ε / 2 := by linarith [(hG_bd p hp).2, (abs_lt.mp hrpow).1]
  have hcm' : |c m - 1| < ε / (2 * (B + ε / 2 + 1)) := by simpa [Real.dist_eq] using hcm
  have hmul : |F m p ^ t m * (c m - 1)| < ε / 2 := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hFm p hp).1 _)]
    calc F m p ^ t m * |c m - 1|
        ≤ (B + ε / 2) * (ε / (2 * (B + ε / 2 + 1))) :=
          mul_le_mul hX_bd hcm'.le (abs_nonneg _) (by positivity)
      _ < (B + ε / 2 + 1) * (ε / (2 * (B + ε / 2 + 1))) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ = ε / 2 := by field_simp [hM_pos.ne']
  rw [Real.dist_eq, show G p - F m p ^ t m * c m =
    (G p - F m p ^ t m) + (-(F m p ^ t m * (c m - 1))) by ring]
  exact (abs_add_le _ _).trans_lt (by rw [abs_neg]; linarith)

private lemma tendstoUniformlyOn_mul_bd {α : Type*} {Z : Set α} {f₁ f₂ : ℕ → α → ℝ}
    {g₁ g₂ : α → ℝ} {M₁ M₂ : ℝ} (hM₁ : ∀ z ∈ Z, |g₁ z| ≤ M₁)
    (hM₂ : ∀ᶠ m in atTop, ∀ z ∈ Z, |f₂ m z| ≤ M₂)
    (hf₁ : TendstoUniformlyOn f₁ g₁ atTop Z) (hf₂ : TendstoUniformlyOn f₂ g₂ atTop Z) :
    TendstoUniformlyOn (fun m z ↦ f₁ m z * f₂ m z) (fun z ↦ g₁ z * g₂ z) atTop Z := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact tendstoUniformlyOn_empty
  have hM1_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ z₀ hz₀)
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp hM₂
  have hM2_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hm₂ m₂ le_rfl z₀ hz₀)
  rw [Metric.tendstoUniformlyOn_iff] at hf₁ hf₂ ⊢; intro ε hε
  let B₁ : ℝ := M₁ + 1; let B₂ : ℝ := M₂ + 1
  filter_upwards [hf₁ (ε / (2 * B₂)) (by positivity), hf₂ (ε / (2 * B₁)) (by positivity),
    hM₂] with m hm1 hm2 hfb z hz
  have h1 : |g₁ z - f₁ m z| < ε / (2 * B₂) := by simpa [Real.dist_eq] using hm1 z hz
  have h2 : |g₂ z - f₂ m z| < ε / (2 * B₁) := by simpa [Real.dist_eq] using hm2 z hz
  have hid : g₁ z * g₂ z - f₁ m z * f₂ m z =
      g₁ z * (g₂ z - f₂ m z) + (g₁ z - f₁ m z) * f₂ m z := by ring
  rw [Real.dist_eq, hid]
  have ha1 : |g₁ z * (g₂ z - f₂ m z)| < ε / 2 := by
    rw [abs_mul]
    calc |g₁ z| * |g₂ z - f₂ m z|
        ≤ M₁ * |g₂ z - f₂ m z| := mul_le_mul_of_nonneg_right (hM₁ z hz) (abs_nonneg _)
      _ ≤ B₁ * |g₂ z - f₂ m z| :=
          mul_le_mul_of_nonneg_right (by dsimp [B₁]; linarith) (abs_nonneg _)
      _ < B₁ * (ε / (2 * B₁)) := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : B₁ ≠ 0)]
  have ha2 : |(g₁ z - f₁ m z) * f₂ m z| < ε / 2 := by
    rw [abs_mul]
    calc |g₁ z - f₁ m z| * |f₂ m z|
        ≤ |g₁ z - f₁ m z| * M₂ := mul_le_mul_of_nonneg_left (hfb z hz) (abs_nonneg _)
      _ ≤ |g₁ z - f₁ m z| * B₂ := mul_le_mul_of_nonneg_left (by dsimp [B₂]; linarith) (abs_nonneg _)
      _ < (ε / (2 * B₂)) * B₂ := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : B₂ ≠ 0)]
  exact (abs_add_le _ _).trans_lt (add_lt_add ha1 ha2) |>.trans_eq (add_halves ε)

/-- Uniform convergence `D_{Nkl} → C(ρ₀, b)` on `Z × Icc a d` deduced directly from `(6.3)`. -/
theorem tendstoUniformlyOn_D_Nkl_of_g_bounds {α : Type*} {Z : Set α}
    {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ) (l : ℕ)
    {K D ρ₀ a d m_corr M_corr : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀)
    (ha : 0 ≤ a) (hm_pos : 0 < m_corr) {R : Set Space3} (hR_pos : 0 < volume.real R)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    (x₀ : ℕ → α → Config3 l)
    (hg_bd : ∀ᶠ m in atTop, ∀ z ∈ Z, ∀ b ∈ Icc a d,
      let εm := (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      let k₁ := (3 * (l : ℝ) + 5) / 2
      m_corr ≤ gamma_Nkl (φ m) k₁ l K εm Φ R (x₀ m z) b ∧
        gamma_Nkl (φ m) k₁ l K εm Φ R (x₀ m z) b ≤ M_corr) :
    let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
    let k₁ : ℝ := (3 * (l : ℝ) + 5) / 2
    TendstoUniformlyOn
      (fun m (q : α × ℝ) ↦ D_Nkl (φ m) k₁ l K (εm m) Φ R (x₀ m q.1) q.2)
      (fun q ↦ C ρ₀ q.2) atTop (Z ×ˢ Icc a d) := by
  intro εm k₁
  let k₀ : ℝ := 5 / 2
  let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
  have hK_Icc : ({ρ₀} : Set ℝ) ×ˢ Icc a d ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 := fun p hp ↦
    ⟨by rw [mem_singleton_iff.mp hp.1]; exact hρ₀, Set.mem_Ici.mpr (ha.trans hp.2.1)⟩
  have hC_unif : TendstoUniformlyOn (fun m (q : α × ℝ) ↦ C_Nkl_rho (φ m) k₀ l K D Φ R ρ₀ q.2)
      (fun q ↦ C ρ₀ q.2) atTop (Z ×ˢ Icc a d) := by
    have hshift := tendstoUniformlyOn_C_Nkl_rho_of_zero hΦ k₀ l hK hD hR_pos hφ hlim
      ({ρ₀} ×ˢ Icc a d) hK_Icc (isCompact_singleton.prod isCompact_Icc)
    rw [Metric.tendstoUniformlyOn_iff] at hshift ⊢; intro ε hε
    filter_upwards [hshift ε hε] with m hm q hq using hm (ρ₀, q.2) ⟨mem_singleton ρ₀, hq.2⟩
  have hn_lim : Tendsto n atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)).atTop_div_const
      (by norm_num)
  have hexp_zero : Tendsto (fun m ↦ (n m - k₁)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hn_lim.atTop_add tendsto_const_nhds)
  have hlow_lim : Tendsto (fun m ↦ m_corr ^ (n m - k₁)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.rpow hexp_zero (Or.inl hm_pos.ne')
  have hm_le_M : m_corr ≤ M_corr ∨ (Z ×ˢ Icc a d) = ∅ := by
    rcases (Z ×ˢ Icc a d).eq_empty_or_nonempty with h_emp | ⟨q₀, hq₀⟩
    · exact Or.inr h_emp
    · obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hg_bd
      have h0 := hm₀ m₀ le_rfl q₀.1 hq₀.1 q₀.2 hq₀.2
      exact Or.inl (h0.1.trans h0.2)
  rcases hm_le_M with hleM | h_emp
  · have hM_pos : 0 < M_corr := hm_pos.trans_le hleM
    have hhigh_lim : Tendsto (fun m ↦ M_corr ^ (n m - k₁)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.rpow hexp_zero (Or.inl hM_pos.ne')
    have hgam_unif : TendstoUniformlyOn
        (fun m (q : α × ℝ) ↦
          (gamma_Nkl (φ m) k₁ l K (εm m) Φ R (x₀ m q.1) q.2) ^ (n m - k₁)⁻¹)
        (fun _ ↦ (1 : ℝ)) atTop (Z ×ˢ Icc a d) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hlow_lim ε hε,
        Metric.tendsto_nhds.mp hhigh_lim ε hε,
        hn_lim.eventually_gt_atTop k₁, hg_bd] with m hl hh hn hgb q hq
      have hgb_q := hgb q.1 hq.1 q.2 hq.2
      have h1 : m_corr ^ (n m - k₁)⁻¹ ≤
          (gamma_Nkl (φ m) k₁ l K (εm m) Φ R (x₀ m q.1) q.2) ^ (n m - k₁)⁻¹ :=
        Real.rpow_le_rpow hm_pos.le hgb_q.1 (inv_nonneg.mpr (sub_pos.mpr hn).le)
      have h2 : (gamma_Nkl (φ m) k₁ l K (εm m) Φ R (x₀ m q.1) q.2) ^ (n m - k₁)⁻¹ ≤
          M_corr ^ (n m - k₁)⁻¹ :=
        Real.rpow_le_rpow (hm_pos.trans_le hgb_q.1).le hgb_q.2
          (inv_nonneg.mpr (sub_pos.mpr hn).le)
      rw [Real.dist_eq] at hl hh ⊢
      exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hh).2], by linarith [(abs_lt.mp hl).1]⟩
    obtain ⟨L, hL_nn, hL⟩ := C_Nkl_rho_le hΦ
    have hC_bd : ∀ q ∈ Z ×ˢ Icc a d, |C ρ₀ q.2| ≤ 1 + (2 / 3) * d * K * L := fun q hq ↦ by
      have h1 := C_limit_nonneg (hC_unif.tendsto_at hq)
      have h2 : C ρ₀ q.2 ≤ 1 + (2 / 3) * d * K * L :=
        le_of_tendsto (hC_unif.tendsto_at hq) (by
          filter_upwards [hφ.eventually_ge_atTop 1, hn_lim.eventually_gt_atTop k₀] with m hm1 hm2
          have hle1 := hL hm1 hm2 hK hD hρ₀ (ha.trans hq.2.1) hR_pos (l := l)
          have hKL : 0 ≤ K * L := mul_nonneg hK hL_nn
          nlinarith [hq.2.2])
      rw [abs_of_nonneg h1]; exact h2
    have hgam_bd : ∀ᶠ m in atTop, ∀ q ∈ Z ×ˢ Icc a d,
        |C_Nkl_rho (φ m) k₀ l K D Φ R ρ₀ q.2| ≤ 1 + (2 / 3) * d * K * L := by
      filter_upwards [hφ.eventually_ge_atTop 1, hn_lim.eventually_gt_atTop k₀] with m hm1 hm2 q hq
      have h1 := C_Nkl_rho_nonneg (φ m) k₀ l K D Φ R ρ₀ q.2
      have h2 := hL hm1 hm2 hK hD hρ₀ (ha.trans hq.2.1) hR_pos (l := l)
      have hKL : 0 ≤ K * L := mul_nonneg hK hL_nn
      rw [abs_of_nonneg h1]; nlinarith [hq.2.2]
    have hprod := tendstoUniformlyOn_mul_bd (fun _ _ ↦ by norm_num : ∀ q ∈ Z ×ˢ Icc a d,
        |(1 : ℝ)| ≤ 1) hgam_bd hgam_unif hC_unif
    refine (hprod.congr_right fun _ _ ↦ one_mul _).congr ?_
    filter_upwards [hφ.eventually_ge_atTop 1, hn_lim.eventually_gt_atTop k₁, hg_bd]
      with m hm1 hn hgb q hq
    have hgb_q := hgb q.1 hq.1 q.2 hq.2
    have hC_ne : C_Nkl (φ m) k₀ l K (εm m) Φ R q.2 ≠ 0 := by
      intro h0
      have hpow0 : C_Nkl (φ m) k₀ l K (εm m) Φ R q.2 ^ (n m - k₁) = 0 :=
        by rw [h0, Real.zero_rpow (sub_pos.mpr hn).ne']
      have hg0 : gamma_Nkl (φ m) k₁ l K (εm m) Φ R (x₀ m q.1) q.2 = 0 := by
        rw [gamma_Nkl_def, hpow0, div_zero]
      linarith [hgb_q.1]
    have hC_pos : 0 < C_Nkl (φ m) k₀ l K (εm m) Φ R q.2 :=
      lt_of_le_of_ne (C_Nkl_nonneg ..) hC_ne.symm
    have hC_pow_pos : 0 < C_Nkl (φ m) k₀ l K (εm m) Φ R q.2 ^ (n m - k₁) :=
      Real.rpow_pos_of_pos hC_pos _
    dsimp only
    rw [C_Nkl_rho_def, show (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ) = εm m from rfl,
      gamma_Nkl_def, Real.div_rpow (D_Nkl_pow_nonneg ..) hC_pow_pos.le,
      ← Real.rpow_mul hC_pos.le, mul_inv_cancel₀ (sub_pos.mpr hn).ne', Real.rpow_one,
      div_mul_cancel₀ _ hC_pos.ne', D_Nkl_def]
  · rw [h_emp]; exact tendstoUniformlyOn_empty

/-- Uniform `k`-shift for `D_{Nkl}`: if `D_{φ m, k₁, l}(x₀ m z; b) → C ρ₀ b` uniformly on
`Z ×ˢ Icc a d`, then the same uniform convergence holds for every real `k₂ : ℝ`. -/
theorem tendstoUniformlyOn_D_Nkl_of_shift {α : Type*} {Z : Set α}
    {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ) (k₁ k₂ : ℝ) (l : ℕ)
    {K D ρ₀ a d : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀) (ha : 0 ≤ a)
    {R : Set Space3} (hR_pos : 0 < volume.real R) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {C : ℝ → ℝ → ℝ} (x₀ : ℕ → α → Config3 l)
    (hlim : let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      TendstoUniformlyOn
        (fun m (q : α × ℝ) ↦ D_Nkl (φ m) k₁ l K (εm m) Φ R (x₀ m q.1) q.2)
        (fun q ↦ C ρ₀ q.2) atTop (Z ×ˢ Icc a d)) :
    let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
    TendstoUniformlyOn
      (fun m (q : α × ℝ) ↦ D_Nkl (φ m) k₂ l K (εm m) Φ R (x₀ m q.1) q.2)
      (fun q ↦ C ρ₀ q.2) atTop (Z ×ˢ Icc a d) := by
  intro εm
  rcases (Z ×ˢ Icc a d).eq_empty_or_nonempty with h_emp | ⟨q₀, hq₀⟩
  · rw [h_emp]; exact tendstoUniformlyOn_empty
  have hd_nn : 0 ≤ d := ha.trans (hq₀.2.1.trans hq₀.2.2)
  obtain ⟨L_D, hLD_nn, hsq⟩ := D_Nkl_le_and_pow_squeeze hΦ l
  let B_max : ℝ := 1 + (2 / 3) * d * K * L_D
  have hB_ge : 1 ≤ B_max := le_add_of_nonneg_right (by positivity)
  let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
  have hn_lim : Tendsto n atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)).atTop_div_const
      (by norm_num)
  have hm_ev : ∀ᶠ m in atTop, max 1 l ≤ φ m ∧ k₁ < n m ∧ k₂ < n m := by
    obtain ⟨M, hM⟩ := exists_nat_gt ((2 / 3 : ℝ) * (max k₁ k₂ + 1))
    filter_upwards [hφ.eventually_ge_atTop (max (max 1 l) M)] with m hm
    have hlt : (2 / 3 : ℝ) * (max k₁ k₂ + 1) < φ m :=
      hM.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hm))
    exact ⟨(le_max_left _ _).trans hm,
      by dsimp [n]; linarith [le_max_left k₁ k₂],
      by dsimp [n]; linarith [le_max_right k₁ k₂]⟩
  have hF_bd : ∀ᶠ m in atTop, ∀ q ∈ Z ×ˢ Icc a d,
      0 ≤ D_Nkl (φ m) k₁ l K (εm m) Φ R (x₀ m q.1) q.2 ∧
        D_Nkl (φ m) k₁ l K (εm m) Φ R (x₀ m q.1) q.2 ≤ B_max := by
    filter_upwards [hm_ev] with m hm q hq
    have hm1 : 1 ≤ φ m := (le_max_left 1 l).trans hm.1
    have hml : l ≤ φ m := (le_max_right 1 l).trans hm.1
    have h1 := (hsq (x₀ m q.1) hm1 hml le_rfl hm.2.1 hK (eps_rho_pos_gt hm1 hD hρ₀ hR_pos)
      (ha.trans hq.2.1) hR_pos).1
    have hKL : 0 ≤ K * L_D := mul_nonneg hK hLD_nn
    exact ⟨D_Nkl_nonneg .., h1.trans (by dsimp [B_max]; nlinarith [hq.2.2])⟩
  have hG_bd : ∀ q ∈ Z ×ˢ Icc a d, 0 ≤ C ρ₀ q.2 ∧ C ρ₀ q.2 ≤ B_max := fun q hq ↦ by
    have hpt := hlim.tendsto_at hq
    exact ⟨ge_of_tendsto hpt (Eventually.of_forall fun _ ↦ D_Nkl_nonneg ..),
      le_of_tendsto hpt (hF_bd.mono fun _ hm ↦ (hm q hq).2)⟩
  let t : ℕ → ℝ := fun m ↦ (n m - k₁) / (n m - k₂)
  let c : ℕ → ℝ := fun m ↦ B_max ^ ((k₁ - k₂) / (n m - k₂))
  have ht_lim : Tendsto t atTop (𝓝 1) := by
    have h1 : ∀ᶠ m in atTop, t m = (1 - k₁ / n m) / (1 - k₂ / n m) := by
      filter_upwards [hn_lim.eventually_gt_atTop (max 0 k₂)] with m hm
      have hn0 : n m ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hm).ne'
      have hnk : n m - k₂ ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt (le_max_right _ _) hm).ne'
      dsimp [t]; field_simp [hn0, hnk]
    have hl : Tendsto (fun m ↦ (1 - k₁ / n m) / (1 - k₂ / n m)) atTop
        (𝓝 ((1 - 0) / (1 - 0))) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hn_lim)).div
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hn_lim)) (by norm_num)
    rw [sub_zero, div_one] at hl; exact hl.congr' (h1.mono fun _ h ↦ h.symm)
  have hc_lim : Tendsto c atTop (𝓝 1) := by
    have hexp : Tendsto (fun m ↦ (k₁ - k₂) / (n m - k₂)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (by simpa only [sub_eq_add_neg] using hn_lim.atTop_add tendsto_const_nhds)
    simpa [c] using tendsto_const_nhds.rpow hexp (Or.inl (by linarith : B_max ≠ 0))
  have hprod_unif := tendstoUniformlyOn_rpow_mul_gt (by linarith) hF_bd hG_bd hlim ht_lim hc_lim
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hm_ev, Metric.tendstoUniformlyOn_iff.mp hlim ε hε,
    Metric.tendstoUniformlyOn_iff.mp hprod_unif ε hε] with m hm hu1 hu2 q hq
  have hm1 : 1 ≤ φ m := (le_max_left 1 l).trans hm.1
  have hml : l ≤ φ m := (le_max_right 1 l).trans hm.1
  have hεm : 0 < εm m := eps_rho_pos_gt hm1 hD hρ₀ hR_pos
  have hp1 : 0 < n m - k₁ := sub_pos.mpr hm.2.1
  have hp2 : 0 < n m - k₂ := sub_pos.mpr hm.2.2
  have hq2_nn : 0 ≤ q.2 := ha.trans hq.2.1
  have hA_nn : 0 ≤ 1 + (2 / 3) * q.2 * K * L_D := by positivity
  have hA_le_B : 1 + (2 / 3) * q.2 * K * L_D ≤ B_max := by
    have hKL : 0 ≤ K * L_D := mul_nonneg hK hLD_nn
    dsimp [B_max]; nlinarith [hq.2.2]
  have h1_lt := abs_lt.mp (by simpa [Real.dist_eq] using hu1 q hq)
  have h2_lt := abs_lt.mp (by simpa [Real.dist_eq] using hu2 q hq)
  rw [dist_comm, Real.dist_eq, abs_lt]
  rcases le_total k₁ k₂ with hk₁₂ | hk₂₁
  · have hanti := D_Nkl_anti_k hΦ hm1 hk₁₂ hm.2.2 hK hεm hq2_nn hR_pos (x₀ m q.1)
    have h0 := (hsq (x₀ m q.1) hm1 hml hk₁₂ hm.2.2 hK hεm hq2_nn hR_pos).2
    have hpow1 : D_Nkl (φ m) k₁ l K (εm m) Φ R (x₀ m q.1) q.2 ^ (n m - k₁) =
        D_Nkl_pow (φ m) k₁ l K (εm m) Φ R (x₀ m q.1) q.2 := by
      rw [D_Nkl_def, ← Real.rpow_mul (D_Nkl_pow_nonneg ..), inv_mul_cancel₀ hp1.ne', Real.rpow_one]
    have h2' := Real.rpow_le_rpow (D_Nkl_pow_nonneg ..) h0 (inv_nonneg.mpr hp2.le)
    rw [← hpow1, Real.mul_rpow (D_Nkl_pow_nonneg ..) (Real.rpow_nonneg hA_nn _),
      ← Real.rpow_mul (D_Nkl_nonneg ..), ← Real.rpow_mul hA_nn, ← D_Nkl_def] at h2'
    have h3 := h2'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA_nn hA_le_B
      (mul_nonneg (sub_nonneg.mpr hk₁₂) (inv_nonneg.mpr hp2.le)))
      (D_Nkl_nonneg ..))
    have hc_inv : (B_max ^ ((k₂ - k₁) * (n m - k₂)⁻¹))⁻¹ = c m := by
      dsimp [c]; rw [← Real.rpow_neg (by linarith)]; congr 1; ring
    have hlow : D_Nkl (φ m) k₁ l K (εm m) Φ R (x₀ m q.1) q.2 ^ t m * c m ≤
        D_Nkl (φ m) k₂ l K (εm m) Φ R (x₀ m q.1) q.2 := by
      rw [← div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _), div_eq_mul_inv, hc_inv] at h3
      exact h3
    exact ⟨by linarith, by linarith⟩
  · have hanti := D_Nkl_anti_k hΦ hm1 hk₂₁ hm.2.1 hK hεm hq2_nn hR_pos (x₀ m q.1)
    have h0 := (hsq (x₀ m q.1) hm1 hml hk₂₁ hm.2.1 hK hεm hq2_nn hR_pos).2
    have hpow2 : D_Nkl (φ m) k₂ l K (εm m) Φ R (x₀ m q.1) q.2 ^ (n m - k₂) =
        D_Nkl_pow (φ m) k₂ l K (εm m) Φ R (x₀ m q.1) q.2 := by
      rw [D_Nkl_def, ← Real.rpow_mul (D_Nkl_pow_nonneg ..), inv_mul_cancel₀ hp2.ne', Real.rpow_one]
    have h2' := Real.rpow_le_rpow (D_Nkl_pow_nonneg ..) h0 (inv_nonneg.mpr hp1.le)
    rw [← hpow2, Real.mul_rpow (D_Nkl_pow_nonneg ..) (Real.rpow_nonneg hA_nn _),
      ← Real.rpow_mul (D_Nkl_nonneg ..), ← Real.rpow_mul hA_nn, ← D_Nkl_def] at h2'
    have h3 := h2'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA_nn hA_le_B
      (mul_nonneg (sub_nonneg.mpr hk₂₁) (inv_nonneg.mpr hp1.le)))
      (D_Nkl_nonneg ..))
    have h4 := Real.rpow_le_rpow (Real.rpow_nonneg (D_Nkl_nonneg ..) _) h3
      (div_nonneg hp1.le hp2.le)
    have hD1_nn : 0 ≤ D_Nkl (φ m) k₁ l K (εm m) Φ R (x₀ m q.1) q.2 := D_Nkl_nonneg ..
    have hB_nn : 0 ≤ B_max := by linarith
    rw [← Real.rpow_mul (D_Nkl_nonneg ..), Real.mul_rpow hD1_nn (Real.rpow_nonneg hB_nn _),
      ← Real.rpow_mul hB_nn,
      show (n m - k₂) * (n m - k₁)⁻¹ * ((n m - k₁) / (n m - k₂)) = 1 by
        field_simp [hp1.ne', hp2.ne'], Real.rpow_one,
      show (k₁ - k₂) * (n m - k₁)⁻¹ * ((n m - k₁) / (n m - k₂)) = (k₁ - k₂) / (n m - k₂) by
        field_simp [hp1.ne', hp2.ne']] at h4
    exact ⟨by linarith, by linarith⟩

/-! ### 2. Uniform Convexity Increment Bounds, `(6.22)`, and `(6.23)`/`(6.30)` for `D_{Nkl}` -/

private lemma tendstoUniformlyOn_convex_increment_bound {α : Type*} {Z : Set α}
    {a d b₀ g' : ℝ} {f : ℕ → α → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ m in atTop, ∀ z ∈ Z, ConvexOn ℝ (Icc a d) (f m z))
    (hfg : TendstoUniformlyOn (fun m (q : α × ℝ) ↦ f m q.1 q.2) (fun q ↦ g q.2) atTop
      (Z ×ˢ Icc a d))
    (hb₀ : b₀ ∈ Ioo a d) (hg' : HasDerivAt g g' b₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ m in atTop, ∀ z ∈ Z,
      (∀ t : ℝ, |t| < δ → b₀ + t ∈ Icc a d ∧ |f m z (b₀ + t) - f m z b₀ - g' * t| ≤ ε * |t|) ∧
      (DifferentiableAt ℝ (f m z) b₀ → |deriv (f m z) b₀ - g'| ≤ ε) := by
  have hslope_lim : Tendsto (slope g b₀) (𝓝[≠] b₀) (𝓝 g') := hasDerivAt_iff_tendsto_slope.mp hg'
  obtain ⟨r₁, hr₁, hr₁_bd⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hslope_lim (ε / 2) (half_pos hε)))
  let δ : ℝ := min (min (b₀ - a) (d - b₀)) (r₁ / 2)
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr hb₀.1) (sub_pos.mpr hb₀.2)) (half_pos hr₁)
  have hδ_le_l : δ ≤ b₀ - a := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_r : δ ≤ d - b₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hxl : b₀ - δ ∈ Icc a d := ⟨by linarith, by linarith⟩
  have hxr : b₀ + δ ∈ Icc a d := ⟨by linarith, by linarith⟩
  have hgR_lt : (g (b₀ + δ) - g b₀) / δ < g' + ε / 2 := by
    have hd : dist (b₀ + δ) b₀ < r₁ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
      exact (min_le_right _ _).trans_lt (by linarith : r₁ / 2 < r₁)
    have h1 := hr₁_bd hd (fun h : b₀ + δ = b₀ ↦ hδ.ne' (by linarith))
    rw [Real.dist_eq, slope_def_field, add_sub_cancel_left] at h1
    linarith [(abs_lt.mp h1).2]
  have hgL_gt : g' - ε / 2 < (g b₀ - g (b₀ - δ)) / δ := by
    have hd : dist (b₀ - δ) b₀ < r₁ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      exact (min_le_right _ _).trans_lt (by linarith : r₁ / 2 < r₁)
    have h1 := hr₁_bd hd (fun h : b₀ - δ = b₀ ↦ hδ.ne' (by linarith))
    rw [Real.dist_eq, slope_comm, slope_def_field, sub_sub_cancel] at h1
    linarith [(abs_lt.mp h1).1]
  rw [Metric.tendstoUniformlyOn_iff] at hfg
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hf, hfg (ε * δ / 4) (by positivity)] with m hconv hm_unif z hz
  have hm0 : |g b₀ - f m z b₀| < ε * δ / 4 := by
    simpa [Real.dist_eq] using hm_unif (z, b₀) ⟨hz, Ioo_subset_Icc_self hb₀⟩
  have hmR : |g (b₀ + δ) - f m z (b₀ + δ)| < ε * δ / 4 := by
    simpa [Real.dist_eq] using hm_unif (z, b₀ + δ) ⟨hz, hxr⟩
  have hmL : |g (b₀ - δ) - f m z (b₀ - δ)| < ε * δ / 4 := by
    simpa [Real.dist_eq] using hm_unif (z, b₀ - δ) ⟨hz, hxl⟩
  have hR : (f m z (b₀ + δ) - f m z b₀) / δ < g' + ε := by
    have hdiff : |(f m z (b₀ + δ) - f m z b₀) / δ - (g (b₀ + δ) - g b₀) / δ| < ε / 2 := by
      rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_iff₀ hδ]
      calc |(f m z (b₀ + δ) - f m z b₀) - (g (b₀ + δ) - g b₀)|
          = |(g b₀ - f m z b₀) - (g (b₀ + δ) - f m z (b₀ + δ))| := by ring_nf
        _ ≤ |g b₀ - f m z b₀| + |g (b₀ + δ) - f m z (b₀ + δ)| := abs_sub _ _
        _ < ε * δ / 4 + ε * δ / 4 := add_lt_add hm0 hmR
        _ = (ε / 2) * δ := by ring
    linarith [(abs_lt.mp hdiff).2, hgR_lt]
  have hL : g' - ε < (f m z b₀ - f m z (b₀ - δ)) / δ := by
    have hdiff : |(f m z b₀ - f m z (b₀ - δ)) / δ - (g b₀ - g (b₀ - δ)) / δ| < ε / 2 := by
      rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_iff₀ hδ]
      calc |(f m z b₀ - f m z (b₀ - δ)) - (g b₀ - g (b₀ - δ))|
          = |(g (b₀ - δ) - f m z (b₀ - δ)) - (g b₀ - f m z b₀)| := by ring_nf
        _ ≤ |g (b₀ - δ) - f m z (b₀ - δ)| + |g b₀ - f m z b₀| := abs_sub _ _
        _ < ε * δ / 4 + ε * δ / 4 := add_lt_add hmL hm0
        _ = (ε / 2) * δ := by ring
    linarith [(abs_lt.mp hdiff).1, hgL_gt]
  have hinc : ∀ t : ℝ, |t| < δ →
      b₀ + t ∈ Icc a d ∧ |f m z (b₀ + t) - f m z b₀ - g' * t| ≤ ε * |t| := fun t ht ↦ by
    have hxt : b₀ + t ∈ Icc a d :=
      ⟨by linarith [(abs_lt.mp ht).1, hxl.1], by linarith [(abs_lt.mp ht).2, hxr.2]⟩
    refine ⟨hxt, ?_⟩
    have hc := hconv z hz
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have h1 := hc.secant_mono (Ioo_subset_Icc_self hb₀) hxl hxt (by linarith) (by linarith)
        (by linarith [(abs_lt.mp ht).1])
      have h2 := hc.slope_mono_adjacent hxt hxr (by linarith : b₀ + t < b₀) (by linarith)
      rw [show b₀ - δ - b₀ = -δ by ring, add_sub_cancel_left, ← neg_sub (f m z b₀),
        neg_div_neg_eq] at h1
      rw [show b₀ - (b₀ + t) = -t by ring, ← neg_sub (f m z (b₀ + t)), neg_div_neg_eq,
        add_sub_cancel_left] at h2
      have h5 : |(f m z (b₀ + t) - f m z b₀) / t - g'| ≤ ε :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc |f m z (b₀ + t) - f m z b₀ - g' * t|
          = |((f m z (b₀ + t) - f m z b₀) / t - g') * t| := by congr 1; field_simp [ht_neg.ne]
        _ = |(f m z (b₀ + t) - f m z b₀) / t - g'| * |t| := abs_mul _ _
        _ ≤ ε * |t| := mul_le_mul_of_nonneg_right h5 (abs_nonneg t)
    · simp
    · have h1 := hc.slope_mono_adjacent hxl hxt (by linarith) (by linarith : b₀ < b₀ + t)
      have h2 := hc.secant_mono (Ioo_subset_Icc_self hb₀) hxt hxr (by linarith) (by linarith)
        (by linarith [(abs_lt.mp ht).2])
      have h1' : (f m z b₀ - f m z (b₀ - δ)) / δ ≤ (f m z (b₀ + t) - f m z b₀) / t := by
        simpa [sub_sub_cancel, add_sub_cancel_left] using h1
      have h2' : (f m z (b₀ + t) - f m z b₀) / t ≤ (f m z (b₀ + δ) - f m z b₀) / δ := by
        simpa [add_sub_cancel_left] using h2
      have h5 : |(f m z (b₀ + t) - f m z b₀) / t - g'| ≤ ε :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc |f m z (b₀ + t) - f m z b₀ - g' * t|
          = |((f m z (b₀ + t) - f m z b₀) / t - g') * t| := by congr 1; field_simp [ht_pos.ne']
        _ = |(f m z (b₀ + t) - f m z b₀) / t - g'| * |t| := abs_mul _ _
        _ ≤ ε * |t| := mul_le_mul_of_nonneg_right h5 (abs_nonneg t)
  refine ⟨hinc, fun hdiff ↦ ?_⟩
  have hlim_d : Tendsto (fun y ↦ |slope (f m z) b₀ y - g'|) (𝓝[≠] b₀)
      (𝓝 |deriv (f m z) b₀ - g'|) :=
    ((hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).sub_const g').abs
  refine le_of_tendsto hlim_d ?_
  have hmem : Metric.ball b₀ δ \ {b₀} ∈ 𝓝[≠] b₀ :=
    mem_nhdsWithin.mpr ⟨Metric.ball b₀ δ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
      fun y hy ↦ ⟨hy.1, hy.2⟩⟩
  filter_upwards [hmem] with y hy
  have hyt : 0 < |y - b₀| ∧ |y - b₀| < δ :=
    ⟨abs_pos.mpr (sub_ne_zero.mpr hy.2), by simpa [Metric.mem_ball, Real.dist_eq] using hy.1⟩
  have hbd := (hinc (y - b₀) hyt.2).2
  rw [add_sub_cancel] at hbd
  rw [slope_def_field, show (f m z y - f m z b₀) / (y - b₀) - g' =
      (f m z y - f m z b₀ - g' * (y - b₀)) / (y - b₀) by field_simp [sub_ne_zero.mpr hy.2],
    abs_div]
  exact div_le_of_le_mul₀ (abs_nonneg _) hε.le hbd

private lemma abs_log_one_add_sub_self_le_gt {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ u ^ 2 := by
  have hu' : ‖(u : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs] using hu.trans_lt (by norm_num)
  have h := Complex.norm_log_one_add_sub_self_le hu'
  have h1 : (Complex.log (1 + (u : ℂ)) - u).re = Real.log (1 + u) - u := by
    have hre : 0 < (1 + (u : ℂ)).re := by simp; linarith [(abs_le.mp hu).1]
    rw [Complex.sub_re, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_log (by linarith [(abs_le.mp hu).1]), Complex.ofReal_re, Complex.ofReal_re]
  have hle : |Real.log (1 + u) - u| ≤ ‖Complex.log (1 + (u : ℂ)) - u‖ := by
    rw [← h1]; exact Complex.abs_re_le_norm _
  calc |Real.log (1 + u) - u|
      ≤ ‖(u : ℂ)‖ ^ 2 * (1 - ‖(u : ℂ)‖)⁻¹ / 2 := hle.trans h
    _ = u ^ 2 * (1 - |u|)⁻¹ / 2 := by simp [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ u ^ 2 * 2 / 2 := by gcongr; rw [inv_le_iff_one_le_mul₀ (by linarith [hu])]; linarith [hu]
    _ = u ^ 2 := by ring

private lemma convexOn_fD_Nl {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {N l : ℕ} (hN : 1 ≤ N) (hl : l ≤ N) {K ε b : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 ≤ b)
    {R : Set Space3} (hR_pos : 0 < volume.real R) (x₀ : Config3 l)
    (hD0 : 0 < D_Nkl N 0 l K ε Φ R x₀ b) :
    let n : ℝ := 3 * (N : ℝ) / 2
    ConvexOn ℝ (Iio n) (fun k ↦
      Real.log (D_Nkl N k l K ε Φ R x₀ b ^ (n - k) / D_Nkl N 0 l K ε Φ R x₀ b ^ n)) := by
  intro n
  have hn_pos : 0 < n := by have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; dsimp [n]; linarith
  have hpow0 : 0 < D_Nkl_pow N 0 l K ε Φ R x₀ b :=
    (d_nkl_pos_iff_pow_pos_gt (by dsimp [n] at hn_pos; linarith)).mp hD0
  have hrpow_eq : ∀ k < n, D_Nkl N k l K ε Φ R x₀ b ^ (n - k) = D_Nkl_pow N k l K ε Φ R x₀ b :=
    fun k hk ↦ by
      rw [D_Nkl_def, ← Real.rpow_mul (D_Nkl_pow_nonneg ..), inv_mul_cancel₀ (sub_pos.mpr hk).ne',
        Real.rpow_one]
  refine ⟨convex_Iio n, fun k₁ hk₁ k₂ hk₂ a c ha hc hac ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_smul, zero_add] at hac ⊢; rw [hac, one_smul, one_smul]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul, add_zero] at hac ⊢; rw [hac, one_smul, one_smul]
  let k : ℝ := a • k₁ + c • k₂
  have hk_lt : k < n := by
    change a * k₁ + c * k₂ < n
    calc a * k₁ + c * k₂ < a * n + c * n :=
          add_lt_add (mul_lt_mul_of_pos_left hk₁ ha_pos) (mul_lt_mul_of_pos_left hk₂ hc_pos)
      _ = (a + c) * n := by ring
      _ = n := by rw [hac, one_mul]
  have hp1 : 0 < D_Nkl_pow N k₁ l K ε Φ R x₀ b :=
    (d_nkl_pos_iff_pow_pos_gt (sub_pos.mpr hk₁)).mp
      (d_nkl_pos_of_zero_pos hΦ hN hl hk₁ hK hε hb hR_pos hD0)
  have hp2 : 0 < D_Nkl_pow N k₂ l K ε Φ R x₀ b :=
    (d_nkl_pos_iff_pow_pos_gt (sub_pos.mpr hk₂)).mp
      (d_nkl_pos_of_zero_pos hΦ hN hl hk₂ hK hε hb hR_pos hD0)
  have hp : 0 < D_Nkl_pow N k l K ε Φ R x₀ b :=
    (d_nkl_pos_iff_pow_pos_gt (sub_pos.mpr hk_lt)).mp
      (d_nkl_pos_of_zero_pos hΦ hN hl hk_lt hK hε hb hR_pos hD0)
  let m : ℕ := N - l; let S : Set (Config3 m) := Set.pi Set.univ (fun _ : Fin m ↦ R)
  let μ : Measure (Config3 m) := volume.restrict S
  have h_fin_S := fact_volume_pi_lt_top m hR_pos
  have hcont := hasMorreyPairPotential_continuousOn hΦ
  have hW_meas := (aestronglyMeasurable_wFree K ε hcont hε S).add
    (aestronglyMeasurable_wCross K ε hcont hε x₀ S)
  obtain ⟨M, hM_nn, hW_lb⟩ := free_plus_cross_bddBelow_ae hΦ hK hε x₀ R (m := m)
  let u : Config3 m → ℝ :=
    fun y ↦ posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y)
  have hu_nn : ∀ y, 0 ≤ u y := fun _ ↦ posPart_nonneg _
  have hint_fn : ∀ r : ℝ, 0 ≤ r → Integrable (fun y ↦ u y ^ r) μ := fun r hr ↦
    (integrableOn_posPart_energy hW_meas hW_lb hM_nn (div_nonneg hb hn_pos.le) hr hR_pos).congr
      (Eventually.of_forall fun y ↦ by dsimp [u]; rw [mul_add, sub_sub])
  let f1 : Config3 m → ℝ := fun y ↦ u y ^ (a * (n - k₁))
  let g1 : Config3 m → ℝ := fun y ↦ u y ^ (c * (n - k₂))
  let p_exp : ℝ := a⁻¹; let q_exp : ℝ := c⁻¹
  have ha1 : a < 1 := by linarith
  have hc1 : c < 1 := by linarith
  have hp_gt : 1 < p_exp := one_lt_inv₀ ha_pos |>.mpr ha1
  have hq_gt : 1 < q_exp := one_lt_inv₀ hc_pos |>.mpr hc1
  have hpq : p_exp.HolderConjugate q_exp :=
    Real.holderConjugate_iff.mpr ⟨hp_gt, by simp [p_exp, q_exp, hac]⟩
  have hf1_meas : AEStronglyMeasurable f1 μ :=
    (hint_fn _ (mul_nonneg ha (sub_nonneg.mpr hk₁.le))).aestronglyMeasurable
  have hg1_meas : AEStronglyMeasurable g1 μ :=
    (hint_fn _ (mul_nonneg hc (sub_nonneg.mpr hk₂.le))).aestronglyMeasurable
  have hf1_int : MemLp f1 (ENNReal.ofReal p_exp) μ := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (by simp [lt_trans zero_lt_one hp_gt]) (by simp) hf1_meas).mpr ?_
    have hpow_eq : (fun y ↦ ‖f1 y‖ₑ ^ p_exp) = fun y ↦ ENNReal.ofReal (u y ^ (n - k₁)) := by
      ext y; dsimp [f1, p_exp]
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (hu_nn y) _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hu_nn y) _) (inv_nonneg.mpr ha),
        ← Real.rpow_mul (hu_nn y), show a * (n - k₁) * a⁻¹ = n - k₁ by field_simp [ha_pos.ne']]
    rw [ENNReal.toReal_ofReal (lt_trans zero_lt_one hp_gt).le, hpow_eq]
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (hu_nn _) _)] using (hint_fn _ (sub_nonneg.mpr hk₁.le)).2
  have hg1_int : MemLp g1 (ENNReal.ofReal q_exp) μ := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (by simp [lt_trans zero_lt_one hq_gt]) (by simp) hg1_meas).mpr ?_
    have hpow_eq : (fun y ↦ ‖g1 y‖ₑ ^ q_exp) = fun y ↦ ENNReal.ofReal (u y ^ (n - k₂)) := by
      ext y; dsimp [g1, q_exp]
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (hu_nn y) _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hu_nn y) _) (inv_nonneg.mpr hc),
        ← Real.rpow_mul (hu_nn y), show c * (n - k₂) * c⁻¹ = n - k₂ by field_simp [hc_pos.ne']]
    rw [ENNReal.toReal_ofReal (lt_trans zero_lt_one hq_gt).le, hpow_eq]
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (hu_nn _) _)] using (hint_fn _ (sub_nonneg.mpr hk₂.le)).2
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun y ↦ Real.rpow_nonneg (hu_nn y) _)
    (Eventually.of_forall fun y ↦ Real.rpow_nonneg (hu_nn y) _) hf1_int hg1_int
  have hmul_eq : (fun y ↦ f1 y * g1 y) = fun y ↦ u y ^ (n - k) := by
    ext y; dsimp [f1, g1]
    rcases (hu_nn y).eq_or_lt with hu0 | hu_pos
    · rw [← hu0, Real.zero_rpow (mul_pos ha_pos (sub_pos.mpr hk₁)).ne',
        Real.zero_rpow (mul_pos hc_pos (sub_pos.mpr hk₂)).ne', zero_mul,
        Real.zero_rpow (sub_pos.mpr hk_lt).ne']
    · rw [← Real.rpow_add hu_pos]; congr 1
      calc a * (n - k₁) + c * (n - k₂) = (a + c) * n - (a * k₁ + c * k₂) := by ring
        _ = n - k := by rw [hac, one_mul]; rfl
  have hnorm_f1 : (∫ y, f1 y ^ p_exp ∂μ) ^ (1 / p_exp) = (∫ y, u y ^ (n - k₁) ∂μ) ^ a := by
    have heq : (fun y ↦ f1 y ^ p_exp) = fun y ↦ u y ^ (n - k₁) := by
      ext y; dsimp [f1, p_exp]
      rw [← Real.rpow_mul (hu_nn y), show a * (n - k₁) * a⁻¹ = n - k₁ by field_simp [ha_pos.ne']]
    rw [heq, one_div, inv_inv]
  have hnorm_g1 : (∫ y, g1 y ^ q_exp ∂μ) ^ (1 / q_exp) = (∫ y, u y ^ (n - k₂) ∂μ) ^ c := by
    have heq : (fun y ↦ g1 y ^ q_exp) = fun y ↦ u y ^ (n - k₂) := by
      ext y; dsimp [g1, q_exp]
      rw [← Real.rpow_mul (hu_nn y), show c * (n - k₂) * c⁻¹ = n - k₂ by field_simp [hc_pos.ne']]
    rw [heq, one_div, inv_inv]
  have hholder2 : ∫ y, u y ^ (n - k) ∂μ ≤
      (∫ y, u y ^ (n - k₁) ∂μ) ^ a * (∫ y, u y ^ (n - k₂) ∂μ) ^ c := by
    rwa [hmul_eq, hnorm_f1, hnorm_g1] at hholder
  have hr_pos : 0 < volume.real R ^ (-((m : ℕ) : ℝ)) := Real.rpow_pos_of_pos hR_pos _
  have hpow_le : D_Nkl_pow N k l K ε Φ R x₀ b ≤
      D_Nkl_pow N k₁ l K ε Φ R x₀ b ^ a * D_Nkl_pow N k₂ l K ε Φ R x₀ b ^ c := by
    have hr_split : volume.real R ^ (-((m : ℕ) : ℝ)) =
        (volume.real R ^ (-((m : ℕ) : ℝ))) ^ a * (volume.real R ^ (-((m : ℕ) : ℝ))) ^ c := by
      rw [← Real.rpow_add hr_pos, hac, Real.rpow_one]
    rw [D_Nkl_pow_def, D_Nkl_pow_def, D_Nkl_pow_def]
    calc volume.real R ^ (-((m : ℕ) : ℝ)) * ∫ y in S, u y ^ (n - k)
        ≤ volume.real R ^ (-((m : ℕ) : ℝ)) *
            ((∫ y in S, u y ^ (n - k₁)) ^ a * (∫ y in S, u y ^ (n - k₂)) ^ c) :=
          mul_le_mul_of_nonneg_left hholder2 hr_pos.le
      _ = ((volume.real R ^ (-((m : ℕ) : ℝ))) ^ a * (∫ y in S, u y ^ (n - k₁)) ^ a) *
            ((volume.real R ^ (-((m : ℕ) : ℝ))) ^ c * (∫ y in S, u y ^ (n - k₂)) ^ c) := by
          conv_lhs => rw [hr_split]
          ring
      _ = (volume.real R ^ (-((m : ℕ) : ℝ)) * ∫ y in S, u y ^ (n - k₁)) ^ a *
            (volume.real R ^ (-((m : ℕ) : ℝ)) * ∫ y in S, u y ^ (n - k₂)) ^ c := by
          rw [← Real.mul_rpow hr_pos.le (integral_nonneg fun y ↦ Real.rpow_nonneg (hu_nn y) _),
            ← Real.mul_rpow hr_pos.le (integral_nonneg fun y ↦ Real.rpow_nonneg (hu_nn y) _)]
  have hdiv_le : D_Nkl_pow N k l K ε Φ R x₀ b / D_Nkl_pow N 0 l K ε Φ R x₀ b ≤
      (D_Nkl_pow N k₁ l K ε Φ R x₀ b / D_Nkl_pow N 0 l K ε Φ R x₀ b) ^ a *
        (D_Nkl_pow N k₂ l K ε Φ R x₀ b / D_Nkl_pow N 0 l K ε Φ R x₀ b) ^ c := by
    have h0_split : D_Nkl_pow N 0 l K ε Φ R x₀ b =
        D_Nkl_pow N 0 l K ε Φ R x₀ b ^ a * D_Nkl_pow N 0 l K ε Φ R x₀ b ^ c := by
      rw [← Real.rpow_add hpow0, hac, Real.rpow_one]
    rw [Real.div_rpow hp1.le hpow0.le, Real.div_rpow hp2.le hpow0.le]
    calc D_Nkl_pow N k l K ε Φ R x₀ b / D_Nkl_pow N 0 l K ε Φ R x₀ b
        ≤ (D_Nkl_pow N k₁ l K ε Φ R x₀ b ^ a * D_Nkl_pow N k₂ l K ε Φ R x₀ b ^ c) /
            (D_Nkl_pow N 0 l K ε Φ R x₀ b ^ a * D_Nkl_pow N 0 l K ε Φ R x₀ b ^ c) := by
          rw [← h0_split]; exact div_le_div_of_nonneg_right hpow_le hpow0.le
      _ = _ := by ring
  have hlog := Real.log_le_log (div_pos hp hpow0) hdiv_le
  rw [Real.log_mul (Real.rpow_pos_of_pos (div_pos hp1 hpow0) _).ne'
      (Real.rpow_pos_of_pos (div_pos hp2 hpow0) _).ne',
    Real.log_rpow (div_pos hp1 hpow0), Real.log_rpow (div_pos hp2 hpow0)] at hlog
  change Real.log (D_Nkl N k l K ε Φ R x₀ b ^ (n - k) / D_Nkl N 0 l K ε Φ R x₀ b ^ n) ≤
    a * Real.log (D_Nkl N k₁ l K ε Φ R x₀ b ^ (n - k₁) / D_Nkl N 0 l K ε Φ R x₀ b ^ n) +
    c * Real.log (D_Nkl N k₂ l K ε Φ R x₀ b ^ (n - k₂) / D_Nkl N 0 l K ε Φ R x₀ b ^ n)
  rwa [hrpow_eq k hk_lt, hrpow_eq k₁ hk₁, hrpow_eq k₂ hk₂,
    show D_Nkl N 0 l K ε Φ R x₀ b ^ n = D_Nkl_pow N 0 l K ε Φ R x₀ b by
      simpa using hrpow_eq 0 hn_pos]

private lemma tendstoUniformlyOn_convex_squeeze_real {α : Type*} {Z : Set α}
    {f : ℕ → α → ℝ → ℝ} {c k : ℝ} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hconv : ∀ᶠ m in atTop, ∀ z ∈ Z, ConvexOn ℝ (Iio (3 * (φ m : ℝ) / 2)) (f m z))
    (hint : ∀ j : ℤ, TendstoUniformlyOn (fun m z ↦ f m z j) (fun _ ↦ (j : ℝ) * c) atTop Z) :
    TendstoUniformlyOn (fun m z ↦ f m z k) (fun _ ↦ k * c) atTop Z := by
  let z₀ : ℤ := ⌊k⌋
  have hz0_le : (z₀ : ℝ) ≤ k := Int.floor_le k
  have hk_lt_z1 : k < ((z₀ + 1 : ℤ) : ℝ) := by push_cast; exact Int.lt_floor_add_one k
  rcases hz0_le.eq_or_lt with hzk | hzk
  · simpa [← hzk] using hint z₀
  have hm_ev : ∀ᶠ m in atTop, (z₀ - 1 : ℝ) < 3 * (φ m : ℝ) / 2 ∧
      ((z₀ + 1 : ℤ) : ℝ) < 3 * (φ m : ℝ) / 2 := by
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hφ).eventually_gt_atTop
      ((2 / 3 : ℝ) * (|(z₀ : ℝ)| + 2))] with m hm
    dsimp only [Function.comp_apply] at hm
    have hle1 : (z₀ : ℝ) - 1 ≤ |(z₀ : ℝ)| + 2 := by linarith [le_abs_self (z₀ : ℝ)]
    have hle2 : ((z₀ + 1 : ℤ) : ℝ) ≤ |(z₀ : ℝ)| + 2 := by push_cast; linarith [le_abs_self (z₀ : ℝ)]
    exact ⟨by linarith, by linarith⟩
  have hlow_unif : TendstoUniformlyOn
      (fun m z ↦ f m z z₀ + (k - z₀) * (f m z z₀ - f m z (z₀ - 1 : ℤ)))
      (fun _ ↦ k * c) atTop Z := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hint' := fun j ↦ Metric.tendstoUniformlyOn_iff.mp (hint j)
    filter_upwards [hint' z₀ (ε / (2 * (|k - z₀| + 1))) (by positivity),
      hint' (z₀ - 1) (ε / (2 * (|k - z₀| + 1))) (by positivity)] with m h1 h2 z hz
    have herr1 : |(z₀ : ℝ) * c - f m z z₀| < ε / (2 * (|k - z₀| + 1)) := by
      simpa [Real.dist_eq] using h1 z hz
    have herr2 : |((z₀ - 1 : ℤ) : ℝ) * c - f m z (z₀ - 1 : ℤ)| < ε / (2 * (|k - z₀| + 1)) := by
      push_cast; simpa [Real.dist_eq] using h2 z hz
    have hsub : |((z₀ : ℝ) * c - f m z z₀) - (((z₀ - 1 : ℤ) : ℝ) * c - f m z (z₀ - 1 : ℤ))| <
        ε / (|k - z₀| + 1) := by
      have ha := (abs_sub _ _).trans_lt (add_lt_add herr1 herr2)
      have hden_pos : |k - (z₀ : ℝ)| + 1 ≠ 0 := by positivity
      rwa [show ε / (2 * (|k - z₀| + 1)) + ε / (2 * (|k - z₀| + 1)) =
        ε / (|k - z₀| + 1) by field_simp [hden_pos]; ring] at ha
    rw [Real.dist_eq, show k * c - (f m z z₀ + (k - z₀) * (f m z z₀ - f m z (z₀ - 1 : ℤ))) =
        ((z₀ : ℝ) * c - f m z z₀) + (k - (z₀ : ℝ)) *
          (((z₀ : ℝ) * c - f m z z₀) - (((z₀ - 1 : ℤ) : ℝ) * c - f m z (z₀ - 1 : ℤ))) by
        push_cast; ring]
    rcases eq_or_ne (k - (z₀ : ℝ)) 0 with hk0 | hne
    · rw [hk0, abs_zero, zero_add, mul_one] at herr1
      rw [hk0, zero_mul, add_zero]; linarith
    · have hm_lt : |(k - (z₀ : ℝ)) * (((z₀ : ℝ) * c - f m z z₀) -
          (((z₀ - 1 : ℤ) : ℝ) * c - f m z (z₀ - 1 : ℤ)))| < |k - z₀| * (ε / (|k - z₀| + 1)) := by
        rw [abs_mul]; exact mul_lt_mul_of_pos_left hsub (abs_pos.mpr hne)
      have htot := abs_add_le ((z₀ : ℝ) * c - f m z z₀) ((k - (z₀ : ℝ)) *
        (((z₀ : ℝ) * c - f m z z₀) - (((z₀ - 1 : ℤ) : ℝ) * c - f m z (z₀ - 1 : ℤ))))
      have h1b : |(z₀ : ℝ) * c - f m z z₀| < ε / (|k - z₀| + 1) :=
        herr1.trans_le (div_le_div_of_nonneg_left hε.le (by positivity)
          (by linarith [abs_nonneg (k - (z₀ : ℝ))]))
      have hden_pos : 0 < |k - z₀| + 1 := by positivity
      have hsum : (1 + |k - z₀|) * (ε / (|k - z₀| + 1)) = ε := by
        rw [add_comm (1 : ℝ) |k - z₀|]; field_simp [hden_pos.ne']
      linarith
  have hup_unif : TendstoUniformlyOn
      (fun m z ↦ (1 - (k - z₀)) * f m z z₀ + (k - z₀) * f m z (z₀ + 1 : ℤ))
      (fun _ ↦ k * c) atTop Z := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hint' := fun j ↦ Metric.tendstoUniformlyOn_iff.mp (hint j)
    filter_upwards [hint' z₀ (ε / 2) (half_pos hε), hint' (z₀ + 1) (ε / 2) (half_pos hε)]
      with m hm0 hm1 z hz
    have h0' : |(z₀ : ℝ) * c - f m z z₀| < ε / 2 := by simpa [Real.dist_eq] using hm0 z hz
    have h1' : |((z₀ + 1 : ℤ) : ℝ) * c - f m z (z₀ + 1 : ℤ)| < ε / 2 := by
      push_cast; simpa [Real.dist_eq] using hm1 z hz
    let t : ℝ := k - z₀
    have ht0 : 0 ≤ t := sub_nonneg.mpr hz0_le
    have ht1 : 0 ≤ 1 - t := by dsimp [t]; push_cast at hk_lt_z1; linarith
    have hid : k * c - ((1 - t) * f m z z₀ + t * f m z (z₀ + 1 : ℤ)) =
        (1 - t) * ((z₀ : ℝ) * c - f m z z₀) +
          t * (((z₀ + 1 : ℤ) : ℝ) * c - f m z (z₀ + 1 : ℤ)) := by
      dsimp [t]; push_cast; ring
    rw [Real.dist_eq, hid]
    have ha : |(1 - t) * ((z₀ : ℝ) * c - f m z z₀) +
        t * (((z₀ + 1 : ℤ) : ℝ) * c - f m z (z₀ + 1 : ℤ))| ≤
        (1 - t) * |(z₀ : ℝ) * c - f m z z₀| + t * |((z₀ + 1 : ℤ) : ℝ) * c - f m z (z₀ + 1 : ℤ)| :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0])
    have hb : (1 - t) * |(z₀ : ℝ) * c - f m z z₀| +
        t * |((z₀ + 1 : ℤ) : ℝ) * c - f m z (z₀ + 1 : ℤ)| < (1 - t) * (ε / 2) + t * (ε / 2) := by
      rcases ht0.eq_or_lt with h0t | h0t
      · rw [← h0t, sub_zero, one_mul, zero_mul, add_zero, one_mul, zero_mul, add_zero]
        exact h0'
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h0'.le ht1)
          (mul_lt_mul_of_pos_left h1' h0t)
    linarith [ha.trans_lt hb]
  rw [Metric.tendstoUniformlyOn_iff] at hlow_unif hup_unif ⊢; intro ε hε
  filter_upwards [hconv, hm_ev, hlow_unif ε hε, hup_unif ε hε]
    with m hc hm hlow hup z hz
  have hc_z := hc z hz
  have hzm1 : ((z₀ - 1 : ℤ) : ℝ) ∈ Iio (3 * (φ m : ℝ) / 2) := by push_cast; exact hm.1
  have hzp1 : k ∈ Iio (3 * (φ m : ℝ) / 2) := hk_lt_z1.trans hm.2
  have hslope := hc_z.slope_mono_adjacent hzm1 hzp1 (by push_cast; linarith) hzk
  have hk_sub : 0 < k - (z₀ : ℝ) := sub_pos.mpr hzk
  have hden : (z₀ : ℝ) - ((z₀ - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
  rw [hden, div_one] at hslope
  have hlow_z : f m z z₀ + (k - z₀) * (f m z z₀ - f m z (z₀ - 1 : ℤ)) ≤ f m z k := by
    linarith [(le_div_iff₀ hk_sub).mp hslope]
  have hup_z : f m z k ≤ (1 - (k - z₀)) * f m z z₀ + (k - z₀) * f m z (z₀ + 1 : ℤ) := by
    let t : ℝ := k - z₀
    have ht0 : 0 ≤ t := sub_nonneg.mpr hz0_le
    have ht1 : 0 ≤ 1 - t := by dsimp [t]; push_cast at hk_lt_z1; linarith
    have hz0_mem : (z₀ : ℝ) ∈ Iio (3 * (φ m : ℝ) / 2) := hzk.trans (hk_lt_z1.trans hm.2)
    have hz1_mem : ((z₀ + 1 : ℤ) : ℝ) ∈ Iio (3 * (φ m : ℝ) / 2) := hm.2
    have hcomb : (1 - t) • (z₀ : ℝ) + t • ((z₀ + 1 : ℤ) : ℝ) = k := by
      change (1 - t) * (z₀ : ℝ) + t * ((z₀ + 1 : ℤ) : ℝ) = k; dsimp [t]; push_cast; ring
    have hc_le := hc_z.2 hz0_mem hz1_mem ht1 ht0 (by ring)
    rw [smul_eq_mul, smul_eq_mul] at hcomb hc_le
    rwa [hcomb] at hc_le
  have hl_lt := abs_lt.mp (by simpa [Real.dist_eq] using hlow z hz)
  have hu_lt := abs_lt.mp (by simpa [Real.dist_eq] using hup z hz)
  push_cast at hl_lt hu_lt hlow_z hup_z
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Uniform `k`-shift power ratio `(6.22)` for `D_{Nkl}`: if `D_{φ m, k_ref, l}(x₀ m z; b) → C ρ₀ b`
uniformly on `Z ×ˢ Icc a d` (`0 < a`, `B₀ ∈ Ioo a d`, `0 < C ρ₀ B₀`, `HasDerivAt (C ρ₀) C_b B₀`,
and `0 < 1 - (B₀ / C ρ₀ B₀) * C_b`), then for every real `k : ℝ`:
`D_{φ m, k, l}(x₀ m z; B₀)^{n - k} / D_{φ m, 0, l}(x₀ m z; B₀)^n → (1 - (B₀ / C ρ₀ B₀) * C_b)^k`
uniformly on `Z`. -/
theorem tendstoUniformlyOn_D_Nkl_pow_div_D_N0l_pow {α : Type*} {Z : Set α}
    {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ) (k k_ref : ℝ) (l : ℕ)
    {K D ρ₀ a d B₀ C_b : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀) (ha : 0 < a)
    (hB₀_mem : B₀ ∈ Ioo a d) {R : Set Space3} (hR_pos : 0 < volume.real R)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {C : ℝ → ℝ → ℝ}
    (x₀ : ℕ → α → Config3 l)
    (hD_lim : let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      TendstoUniformlyOn
        (fun m (q : α × ℝ) ↦ D_Nkl (φ m) k_ref l K (εm m) Φ R (x₀ m q.1) q.2)
        (fun q ↦ C ρ₀ q.2) atTop (Z ×ˢ Icc a d))
    (hC_pos : 0 < C ρ₀ B₀) (hCb : HasDerivAt (C ρ₀) C_b B₀)
    (hA_pos : 0 < 1 - (B₀ / C ρ₀ B₀) * C_b) :
    let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
    let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
    TendstoUniformlyOn
      (fun m z ↦ D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ ^ (n m - k) /
        D_Nkl (φ m) 0 l K (εm m) Φ R (x₀ m z) B₀ ^ (n m))
      (fun _ ↦ (1 - (B₀ / C ρ₀ B₀) * C_b) ^ k) atTop Z := by
  intro εm n
  have hB₀ : 0 < B₀ := ha.trans hB₀_mem.1
  have hD0_unif := tendstoUniformlyOn_D_Nkl_of_shift hΦ k_ref 0 l hK hD hρ₀ ha.le hR_pos hφ x₀
    hD_lim
  have hD0_pos : ∀ᶠ m in atTop, ∀ z ∈ Z,
      0 < D_Nkl (φ m) 0 l K (εm m) Φ R (x₀ m z) B₀ := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hD0_unif (C ρ₀ B₀ / 2) (half_pos hC_pos)]
      with m hm z hz
    have h1 := abs_lt.mp
      (by simpa [Real.dist_eq] using hm (z, B₀) ⟨hz, Ioo_subset_Icc_self hB₀_mem⟩)
    linarith
  have hn_lim : Tendsto n atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)).atTop_div_const
      (by norm_num)
  have hterm : ∀ k' : ℝ, TendstoUniformlyOn (fun m z ↦
      Real.log (1 - B₀ * (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀)⁻¹ *
        deriv (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z)) B₀))
      (fun _ ↦ Real.log (1 - (B₀ / C ρ₀ B₀) * C_b)) atTop Z := fun k' ↦ by
    have hDk_unif := tendstoUniformlyOn_D_Nkl_of_shift hΦ k_ref k' l hK hD hρ₀ ha.le hR_pos hφ x₀
      hD_lim
    have hconv_ev : ∀ᶠ m in atTop, ∀ z ∈ Z,
        ConvexOn ℝ (Icc a d) (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z)) := by
      filter_upwards [hφ.eventually_ge_atTop 1, hn_lim.eventually_gt_atTop (k' + 1)]
        with m hm1 hm2 z _
      have hkn : 1 ≤ 3 * (φ m : ℝ) / 2 - k' := by dsimp only [n] at hm2; linarith
      exact (convexOn_D_Nkl hΦ hkn hK (eps_rho_pos_gt hm1 hD hρ₀ hR_pos) hR_pos
        (x₀ m z)).subset (fun b hb ↦ Set.mem_Ici.mpr (ha.le.trans hb.1)) (convex_Icc a d)
    have hDk_pos : ∀ᶠ m in atTop, ∀ z ∈ Z,
        0 < D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀ := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hDk_unif (C ρ₀ B₀ / 2) (half_pos hC_pos)]
        with m hm z hz
      have h1 := abs_lt.mp
        (by simpa [Real.dist_eq] using hm (z, B₀) ⟨hz, Ioo_subset_Icc_self hB₀_mem⟩)
      linarith
    have hderiv_unif : TendstoUniformlyOn
        (fun m z ↦ deriv (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z)) B₀)
        (fun _ ↦ C_b) atTop Z := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨_, _, hinc⟩ := tendstoUniformlyOn_convex_increment_bound hconv_ev hDk_unif hB₀_mem
        hCb (half_pos hε)
      filter_upwards [hinc, hDk_pos, hφ.eventually_ge_atTop 1,
        hn_lim.eventually_gt_atTop (k' + 1)] with m hm hDp hm1 hm2 z hz
      have hnk' : 1 < 3 * (φ m : ℝ) / 2 - k' := by dsimp only [n] at hm2; linarith
      have hdiff : DifferentiableAt ℝ (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z)) B₀ :=
        (hasDerivAt_D_Nkl hΦ hm1 hnk' hK (eps_rho_pos_gt hm1 hD hρ₀ hR_pos) hB₀ hR_pos
          (hDp z hz)).differentiableAt
      rw [Real.dist_eq, abs_sub_comm]
      exact ((hm z hz).2 hdiff).trans_lt (half_lt_self hε)
    let r_arg : ℕ → α → ℝ := fun m z ↦
      1 - B₀ * (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀)⁻¹ *
        deriv (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z)) B₀
    let r_lim : ℝ := 1 - (B₀ / C ρ₀ B₀) * C_b
    have hr_unif : TendstoUniformlyOn r_arg (fun _ ↦ r_lim) atTop Z := by
      rw [Metric.tendstoUniformlyOn_iff] at hDk_unif hderiv_unif ⊢; intro ε hε
      let B_inv : ℝ := 2 / C ρ₀ B₀
      filter_upwards [hDk_unif (min (C ρ₀ B₀ / 2) (ε / (2 * (B₀ * (|C_b| + 1) *
          (2 / C ρ₀ B₀ ^ 2) + 1)))) (by positivity),
        hderiv_unif (min 1 (ε / (2 * (B₀ * B_inv + 1)))) (by positivity)] with m hmC hmD z hz
      have hCm : |C ρ₀ B₀ - D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀| <
          min (C ρ₀ B₀ / 2) (ε / (2 * (B₀ * (|C_b| + 1) * (2 / C ρ₀ B₀ ^ 2) + 1))) := by
        simpa only [Real.dist_eq, εm] using hmC (z, B₀) ⟨hz, Ioo_subset_Icc_self hB₀_mem⟩
      have hCm_pos : C ρ₀ B₀ / 2 < D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀ := by
        linarith [(abs_lt.mp (hCm.trans_le (min_le_left _ _))).2]
      have hDm : |C_b - deriv (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z)) B₀| <
          min 1 (ε / (2 * (B₀ * B_inv + 1))) := by
        simpa [Real.dist_eq] using hmD z hz
      have hD_bd : |deriv (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z)) B₀| ≤ |C_b| + 1 := by
        have h1 := abs_sub_le (deriv (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z)) B₀) C_b 0
        simp only [sub_zero] at h1
        rw [abs_sub_comm] at h1
        have hlt1 := hDm.trans_le (min_le_left _ _)
        linarith
      have hCm_ne : D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀ ≠ 0 :=
        (lt_trans (half_pos hC_pos) hCm_pos).ne'
      have hid : r_lim - r_arg m z =
          B₀ * (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀)⁻¹ *
            (deriv (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z)) B₀ - C_b) +
          B₀ * ((D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀)⁻¹ - (C ρ₀ B₀)⁻¹) * C_b := by
        dsimp [r_lim, r_arg, div_eq_mul_inv]; ring
      rw [Real.dist_eq, hid]
      have ha1 : |B₀ * (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀)⁻¹ *
          (deriv (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z)) B₀ - C_b)| < ε / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos hB₀, abs_of_pos (inv_pos.mpr (by linarith))]
        have hinv : (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀)⁻¹ ≤ B_inv :=
          (inv_le_inv₀ (by linarith) (half_pos hC_pos)).mpr hCm_pos.le |>.trans_eq
            (by dsimp [B_inv]; ring)
        have hdm' : |deriv (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z)) B₀ - C_b| <
            ε / (2 * (B₀ * B_inv + 1)) := by
          rw [abs_sub_comm]; exact hDm.trans_le (min_le_right _ _)
        calc B₀ * (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀)⁻¹ *
              |deriv (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z)) B₀ - C_b|
            ≤ (B₀ * B_inv + 1) * |deriv (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z)) B₀ - C_b| := by
              gcongr; linarith [mul_le_mul_of_nonneg_left hinv hB₀.le]
          _ < (B₀ * B_inv + 1) * (ε / (2 * (B₀ * B_inv + 1))) := by gcongr
          _ = ε / 2 := by field_simp [(by positivity : B₀ * B_inv + 1 ≠ 0)]
      have ha2 : |B₀ * ((D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀)⁻¹ - (C ρ₀ B₀)⁻¹) * C_b| <
          ε / 2 := by
        have hinv_diff : (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀)⁻¹ - (C ρ₀ B₀)⁻¹ =
            (C ρ₀ B₀ - D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀) /
              (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀ * C ρ₀ B₀) := by
          field_simp [hCm_ne, hC_pos.ne']
        rw [hinv_diff, abs_mul, abs_mul, abs_div, abs_of_pos hB₀,
          abs_of_pos (mul_pos (by linarith) hC_pos)]
        have hden : C ρ₀ B₀ ^ 2 / 2 ≤ D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀ * C ρ₀ B₀ := by
          nlinarith [hCm_pos, hC_pos]
        have hcm' : |C ρ₀ B₀ - D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀| <
            ε / (2 * (B₀ * (|C_b| + 1) * (2 / C ρ₀ B₀ ^ 2) + 1)) :=
          hCm.trans_le (min_le_right _ _)
        calc B₀ * (|C ρ₀ B₀ - D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀| /
              (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀ * C ρ₀ B₀)) * |C_b|
            ≤ B₀ * (|C ρ₀ B₀ - D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀| /
              (C ρ₀ B₀ ^ 2 / 2)) * (|C_b| + 1) := by gcongr; linarith
          _ = (B₀ * (|C_b| + 1) * (2 / C ρ₀ B₀ ^ 2)) *
              |C ρ₀ B₀ - D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀| := by ring
          _ ≤ (B₀ * (|C_b| + 1) * (2 / C ρ₀ B₀ ^ 2) + 1) *
              |C ρ₀ B₀ - D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀| := by
              gcongr; linarith
          _ < (B₀ * (|C_b| + 1) * (2 / C ρ₀ B₀ ^ 2) + 1) *
              (ε / (2 * (B₀ * (|C_b| + 1) * (2 / C ρ₀ B₀ ^ 2) + 1))) := by gcongr
          _ = ε / 2 := by field_simp [(by positivity :
              B₀ * (|C_b| + 1) * (2 / C ρ₀ B₀ ^ 2) + 1 ≠ 0)]
      exact (abs_add_le _ _).trans_lt (add_lt_add ha1 ha2) |>.trans_eq (add_halves ε)
    have hunif_log :=
      (isCompact_Icc (a := r_lim / 2) (b := r_lim + 1)).uniformContinuousOn_of_continuous
        (fun x hx ↦ (Real.continuousAt_log (by linarith [hx.1] : x ≠ 0)).continuousWithinAt)
    rw [Metric.tendstoUniformlyOn_iff] at hr_unif ⊢; intro ε hε
    obtain ⟨δ_l, hδ_l, hδ_lb⟩ := Metric.uniformContinuousOn_iff.mp hunif_log ε hε
    filter_upwards [hr_unif (min (min (r_lim / 2) 1) δ_l)
      (lt_min (lt_min (half_pos hA_pos) zero_lt_one) hδ_l)] with m hm z hz
    have h1 := hm z hz; rw [Real.dist_eq] at h1
    have hr_in : r_arg m z ∈ Icc (r_lim / 2) (r_lim + 1) := by
      have hlt := abs_lt.mp (h1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have hlt1 := abs_lt.mp (h1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      exact ⟨by linarith, by linarith⟩
    have hlim_in : r_lim ∈ Icc (r_lim / 2) (r_lim + 1) := ⟨by linarith, by linarith⟩
    exact hδ_lb r_lim hlim_in (r_arg m z) hr_in (h1.trans_le (min_le_right _ _))
  let fD : ℕ → α → ℝ → ℝ := fun m z k' ↦
    Real.log (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀ ^ (n m - k') /
      D_Nkl (φ m) 0 l K (εm m) Φ R (x₀ m z) B₀ ^ (n m))
  have hstep_rel : ∀ (m : ℕ) (z : α) (k' : ℝ), 1 ≤ φ m → l ≤ φ m → k' + 1 < n m →
      0 < D_Nkl (φ m) 0 l K (εm m) Φ R (x₀ m z) B₀ →
      (1 - B₀ * (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀)⁻¹ *
          deriv (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z)) B₀ =
        D_Nkl (φ m) (k' + 1) l K (εm m) Φ R (x₀ m z) B₀ ^ (n m - (k' + 1)) /
          D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀ ^ (n m - k')) ∧
      0 < 1 - B₀ * (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀)⁻¹ *
          deriv (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z)) B₀ :=
    fun m z k' hm1 hml hk1 hD0z ↦ by
      have hk1' : k' + 1 < 3 * (φ m : ℝ) / 2 := by dsimp only [n] at hk1; exact hk1
      have hDk : 0 < D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀ :=
        d_nkl_pos_of_zero_pos hΦ hm1 hml (by linarith) hK (eps_rho_pos_gt hm1 hD hρ₀ hR_pos)
          hB₀.le hR_pos hD0z
      have hDk1 : 0 < D_Nkl (φ m) (k' + 1) l K (εm m) Φ R (x₀ m z) B₀ :=
        d_nkl_pos_of_zero_pos hΦ hm1 hml hk1' hK (eps_rho_pos_gt hm1 hD hρ₀ hR_pos)
          hB₀.le hR_pos hD0z
      have h617 := b_mul_inv_D_Nkl_deriv_eq hΦ hm1 (by linarith : 1 < 3 * (φ m : ℝ) / 2 - k')
        hK (eps_rho_pos_gt hm1 hD hρ₀ hR_pos) hB₀ hR_pos hDk
      have hpow_k1 : D_Nkl (φ m) (k' + 1) l K (εm m) Φ R (x₀ m z) B₀ ^ (n m - (k' + 1)) =
          D_Nkl_pow (φ m) (k' + 1) l K (εm m) Φ R (x₀ m z) B₀ := by
        rw [D_Nkl_def, ← Real.rpow_mul (D_Nkl_pow_nonneg ..),
          inv_mul_cancel₀ (sub_pos.mpr hk1').ne', Real.rpow_one]
      have heq : 1 - B₀ * (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀)⁻¹ *
          deriv (D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z)) B₀ =
          D_Nkl (φ m) (k' + 1) l K (εm m) Φ R (x₀ m z) B₀ ^ (n m - (k' + 1)) /
            D_Nkl (φ m) k' l K (εm m) Φ R (x₀ m z) B₀ ^ (n m - k') := by
        dsimp only [n, εm] at h617 hpow_k1 ⊢
        rw [h617, hpow_k1, Real.rpow_neg hDk.le, div_eq_mul_inv]
        ring
      refine ⟨heq, heq ▸ div_pos (Real.rpow_pos_of_pos hDk1 _) (Real.rpow_pos_of_pos hDk _)⟩
  have hfD_nat : ∀ p : ℕ, TendstoUniformlyOn (fun m z ↦ fD m z (p : ℝ))
      (fun _ ↦ (p : ℝ) * Real.log (1 - (B₀ / C ρ₀ B₀) * C_b)) atTop Z := by
    intro p
    induction p with
    | zero =>
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [hD0_pos] with m hD0 z hz
      have hpow0 : D_Nkl (φ m) 0 l K (εm m) Φ R (x₀ m z) B₀ ^ (n m) ≠ 0 :=
        (Real.rpow_pos_of_pos (hD0 z hz) _).ne'
      simpa [fD, div_self hpow0] using hε
    | succ p ih =>
      have hadd : TendstoUniformlyOn (fun m z ↦ fD m z (p : ℝ) +
          Real.log (1 - B₀ * (D_Nkl (φ m) (p : ℝ) l K (εm m) Φ R (x₀ m z) B₀)⁻¹ *
            deriv (D_Nkl (φ m) (p : ℝ) l K (εm m) Φ R (x₀ m z)) B₀))
          (fun _ ↦ ((p + 1 : ℕ) : ℝ) * Real.log (1 - (B₀ / C ρ₀ B₀) * C_b)) atTop Z :=
        ((ih.add (hterm (p : ℝ))).congr (Eventually.of_forall fun _ _ _ ↦ rfl)).congr_right
          fun _ _ ↦ by dsimp only [Pi.add_apply]; push_cast; ring
      refine hadd.congr ?_
      filter_upwards [hφ.eventually_ge_atTop 1, hφ.eventually_ge_atTop l,
        hn_lim.eventually_gt_atTop ((p : ℝ) + 1), hD0_pos] with m hm1 hml hnp hD0 z hz
      have hD0z := hD0 z hz
      have hp0 : (p : ℝ) < n m := by linarith
      have hDp : 0 < D_Nkl (φ m) (p : ℝ) l K (εm m) Φ R (x₀ m z) B₀ :=
        d_nkl_pos_of_zero_pos hΦ hm1 hml hp0 hK (eps_rho_pos_gt hm1 hD hρ₀ hR_pos)
          hB₀.le hR_pos hD0z
      obtain ⟨hrel, hrel_pos⟩ := hstep_rel m z (p : ℝ) hm1 hml hnp hD0z
      have hnum_pos : 0 < D_Nkl (φ m) (p : ℝ) l K (εm m) Φ R (x₀ m z) B₀ ^ (n m - (p : ℝ)) /
          D_Nkl (φ m) 0 l K (εm m) Φ R (x₀ m z) B₀ ^ (n m) :=
        div_pos (Real.rpow_pos_of_pos hDp _) (Real.rpow_pos_of_pos hD0z _)
      have hmul_eq : D_Nkl (φ m) (p : ℝ) l K (εm m) Φ R (x₀ m z) B₀ ^ (n m - (p : ℝ)) /
            D_Nkl (φ m) 0 l K (εm m) Φ R (x₀ m z) B₀ ^ (n m) *
            (1 - B₀ * (D_Nkl (φ m) (p : ℝ) l K (εm m) Φ R (x₀ m z) B₀)⁻¹ *
              deriv (D_Nkl (φ m) (p : ℝ) l K (εm m) Φ R (x₀ m z)) B₀) =
          D_Nkl (φ m) ((p + 1 : ℕ) : ℝ) l K (εm m) Φ R (x₀ m z) B₀ ^
              (n m - ((p + 1 : ℕ) : ℝ)) /
            D_Nkl (φ m) 0 l K (εm m) Φ R (x₀ m z) B₀ ^ (n m) := by
        rw [hrel]; push_cast
        have hne1 : D_Nkl (φ m) (p : ℝ) l K (εm m) Φ R (x₀ m z) B₀ ^ (n m - (p : ℝ)) ≠ 0 :=
          (Real.rpow_pos_of_pos hDp _).ne'
        have hne0 : D_Nkl (φ m) 0 l K (εm m) Φ R (x₀ m z) B₀ ^ (n m) ≠ 0 :=
          (Real.rpow_pos_of_pos hD0z _).ne'
        field_simp [hne1, hne0]
      dsimp only [fD]
      rw [← Real.log_mul hnum_pos.ne' hrel_pos.ne', hmul_eq]
  have hfD_neg : ∀ p : ℕ, TendstoUniformlyOn (fun m z ↦ fD m z (-(p : ℝ)))
      (fun _ ↦ (-(p : ℝ)) * Real.log (1 - (B₀ / C ρ₀ B₀) * C_b)) atTop Z := by
    intro p
    induction p with
    | zero => simpa using hfD_nat 0
    | succ p ih =>
      have hsub : TendstoUniformlyOn (fun m z ↦ fD m z (-(p : ℝ)) -
          Real.log (1 - B₀ * (D_Nkl (φ m) (-((p + 1 : ℕ) : ℝ)) l K (εm m) Φ R (x₀ m z) B₀)⁻¹ *
            deriv (D_Nkl (φ m) (-((p + 1 : ℕ) : ℝ)) l K (εm m) Φ R (x₀ m z)) B₀))
          (fun _ ↦ (-((p + 1 : ℕ) : ℝ)) * Real.log (1 - (B₀ / C ρ₀ B₀) * C_b)) atTop Z :=
        ((ih.sub (hterm (-((p + 1 : ℕ) : ℝ)))).congr
          (Eventually.of_forall fun _ _ _ ↦ rfl)).congr_right fun _ _ ↦ by
            dsimp only [Pi.sub_apply]; push_cast; ring
      refine hsub.congr ?_
      filter_upwards [hφ.eventually_ge_atTop 1, hφ.eventually_ge_atTop l, hD0_pos]
        with m hm1 hml hD0 z hz
      have hD0z := hD0 z hz
      have hn_pos : 0 < n m := by
        have : (1 : ℝ) ≤ φ m := Nat.one_le_cast.mpr hm1; dsimp [n]; linarith
      have hk_lt : -((p + 1 : ℕ) : ℝ) + 1 < n m := by
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg p; push_cast; linarith
      have hk0 : -(p : ℝ) < n m := by
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg p; linarith
      have hp1_lt : -((p + 1 : ℕ) : ℝ) < 3 * (φ m : ℝ) / 2 := by
        have : (0 : ℝ) ≤ (p + 1 : ℕ) := Nat.cast_nonneg _; dsimp only [n] at hn_pos; linarith
      have hDp : 0 < D_Nkl (φ m) (-(p : ℝ)) l K (εm m) Φ R (x₀ m z) B₀ :=
        d_nkl_pos_of_zero_pos hΦ hm1 hml hk0 hK (eps_rho_pos_gt hm1 hD hρ₀ hR_pos)
          hB₀.le hR_pos hD0z
      obtain ⟨hrel, hrel_pos⟩ := hstep_rel m z (-((p + 1 : ℕ) : ℝ)) hm1 hml hk_lt hD0z
      have hnum_pos : 0 < D_Nkl (φ m) (-(p : ℝ)) l K (εm m) Φ R (x₀ m z) B₀ ^
            (n m - (-(p : ℝ))) /
          D_Nkl (φ m) 0 l K (εm m) Φ R (x₀ m z) B₀ ^ (n m) :=
        div_pos (Real.rpow_pos_of_pos hDp _) (Real.rpow_pos_of_pos hD0z _)
      have hdiv_eq : (D_Nkl (φ m) (-(p : ℝ)) l K (εm m) Φ R (x₀ m z) B₀ ^ (n m - (-(p : ℝ))) /
            D_Nkl (φ m) 0 l K (εm m) Φ R (x₀ m z) B₀ ^ (n m)) /
            (1 - B₀ * (D_Nkl (φ m) (-((p + 1 : ℕ) : ℝ)) l K (εm m) Φ R (x₀ m z) B₀)⁻¹ *
              deriv (D_Nkl (φ m) (-((p + 1 : ℕ) : ℝ)) l K (εm m) Φ R (x₀ m z)) B₀) =
          D_Nkl (φ m) (-((p + 1 : ℕ) : ℝ)) l K (εm m) Φ R (x₀ m z) B₀ ^
              (n m - (-((p + 1 : ℕ) : ℝ))) /
            D_Nkl (φ m) 0 l K (εm m) Φ R (x₀ m z) B₀ ^ (n m) := by
        rw [hrel, show -((p + 1 : ℕ) : ℝ) + 1 = -(p : ℝ) by push_cast; ring]
        have hDp1 : 0 < D_Nkl (φ m) (-((p + 1 : ℕ) : ℝ)) l K (εm m) Φ R (x₀ m z) B₀ :=
          d_nkl_pos_of_zero_pos hΦ hm1 hml hp1_lt hK (eps_rho_pos_gt hm1 hD hρ₀ hR_pos)
            hB₀.le hR_pos hD0z
        have hne1 : D_Nkl (φ m) (-(p : ℝ)) l K (εm m) Φ R (x₀ m z) B₀ ^ (n m - -(p : ℝ)) ≠ 0 :=
          (Real.rpow_pos_of_pos hDp _).ne'
        have hne2 : D_Nkl (φ m) (-((p + 1 : ℕ) : ℝ)) l K (εm m) Φ R (x₀ m z) B₀ ^
            (n m - -((p + 1 : ℕ) : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hDp1 _).ne'
        have hne0 : D_Nkl (φ m) 0 l K (εm m) Φ R (x₀ m z) B₀ ^ (n m) ≠ 0 :=
          (Real.rpow_pos_of_pos hD0z _).ne'
        field_simp [hne1, hne2, hne0]
      dsimp only [fD]
      rw [← Real.log_div hnum_pos.ne' hrel_pos.ne', hdiv_eq]
  have hfD_int : ∀ j : ℤ, TendstoUniformlyOn (fun m z ↦ fD m z j)
      (fun _ ↦ (j : ℝ) * Real.log (1 - (B₀ / C ρ₀ B₀) * C_b)) atTop Z := fun j ↦ by
    cases j with
    | ofNat p => simpa using hfD_nat p
    | negSucc p =>
      simpa only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, neg_add_rev] using
        hfD_neg (p + 1)
  have hconv_fD : ∀ᶠ m in atTop, ∀ z ∈ Z,
      ConvexOn ℝ (Iio (3 * (φ m : ℝ) / 2)) (fD m z) := by
    filter_upwards [hφ.eventually_ge_atTop 1, hφ.eventually_ge_atTop l, hD0_pos]
      with m hm1 hml hD0 z hz
    exact convexOn_fD_Nl hΦ hm1 hml hK (eps_rho_pos_gt hm1 hD hρ₀ hR_pos) hB₀.le hR_pos
      (x₀ m z) (hD0 z hz)
  have hfD_k := tendstoUniformlyOn_convex_squeeze_real (k := k) hφ hconv_fD hfD_int
  let L_k : ℝ := k * Real.log (1 - (B₀ / C ρ₀ B₀) * C_b)
  have hexp_unif : TendstoUniformlyOn (fun m z ↦ Real.exp (fD m z k))
      (fun _ ↦ Real.exp L_k) atTop Z := by
    let R_u : ℝ := |L_k| + 1
    have hunif_exp := (isCompact_Icc (a := -R_u) (b := R_u)).uniformContinuousOn_of_continuous
      Real.continuous_exp.continuousOn
    rw [Metric.tendstoUniformlyOn_iff] at hfD_k ⊢; intro ε hε
    obtain ⟨δ_e, hδ_e, hδ_eb⟩ := Metric.uniformContinuousOn_iff.mp hunif_exp ε hε
    filter_upwards [hfD_k (min 1 δ_e) (lt_min zero_lt_one hδ_e)] with m hm z hz
    have h1 := hm z hz; rw [Real.dist_eq] at h1 ⊢
    have h_le : |L_k| ≤ |L_k| := le_rfl
    have hlt := abs_lt.mp (h1.trans_le (min_le_left _ _))
    have hm1 : fD m z k ∈ Icc (-R_u) R_u :=
      ⟨by linarith [(abs_le.mp h_le).1, hlt.2], by linarith [(abs_le.mp h_le).2, hlt.1]⟩
    have hm2 : L_k ∈ Icc (-R_u) R_u :=
      ⟨by linarith [(abs_le.mp h_le).1], by linarith [(abs_le.mp h_le).2]⟩
    exact hδ_eb _ hm2 _ hm1 (h1.trans_le (min_le_right _ _))
  have hlim_val : Real.exp L_k = (1 - (B₀ / C ρ₀ B₀) * C_b) ^ k := by
    dsimp [L_k]; rw [mul_comm, Real.exp_mul, Real.exp_log hA_pos]
  rw [hlim_val] at hexp_unif
  refine hexp_unif.congr ?_
  filter_upwards [hφ.eventually_ge_atTop 1, hφ.eventually_ge_atTop l,
    hn_lim.eventually_gt_atTop (k + 1), hD0_pos] with m hm1 hml hnk hD0 z hz
  have hDk : 0 < D_Nkl (φ m) k l K (εm m) Φ R (x₀ m z) B₀ :=
    d_nkl_pos_of_zero_pos hΦ hm1 hml (by dsimp [n] at hnk; linarith) hK
      (eps_rho_pos_gt hm1 hD hρ₀ hR_pos) hB₀.le hR_pos (hD0 z hz)
  dsimp only [fD]
  exact Real.exp_log (div_pos (Real.rpow_pos_of_pos hDk _) (Real.rpow_pos_of_pos (hD0 z hz) _))

end Papers.arxiv_2608_10612
