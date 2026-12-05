module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo
   Wang, "Some new numerical schemes for delay sub-diffusion equations via the idea of
   symmetry", arXiv:2609.33406, https://arxiv.org/abs/2609.33406. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33406.LocalBarrier

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2609_33406.SingularQuadrature

/-!
# Single-Block L1 Barrier Quadrature Estimates

Proves the quadrature residual estimates and the core single-block discrete L1 Caputo lower bound
`localBarrierSingle_caputoDiff_ge` on the symmetric graded mesh `symGradedNode τ γ N` for
`1 ≤ γ ≤ (2 - β) / β` (`0 < β < 1`) in Section 4.1 of Dakang Cen, Caixia Ou, Seakweng Vong, and
Zhibo Wang, *Some new numerical schemes for delay sub-diffusion equations via the idea of
symmetry*, `arXiv:2609.33406v1` (used in `LocalBarrierTheorem.lean` to complete `Lemma case-2`
through `Lemma lem-BM`).

## Source correspondence

- `2026_SFRD_Eqs.tex` (Section 4.1, L1032–1083: piecewise-linear
  interpolation residual estimates and `bar∂_t^β B^n ≥ c_0 (t_p)^β t_n^{-β - 1}` for `n > p`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2609_33406

/-! ### 1. Quadrature Residual Estimates and `localBarrierSingle_caputoDiff_ge` -/

/-- Shared positivity and monotonicity facts on `symGradedNode τ γ N` at a cutoff node `p`. -/
private lemma localBarrier_node_facts {τ γ β : ℝ} (hτ : 0 < τ) (hβ1 : β < 1) (hγ1 : 1 ≤ γ)
    {N p : ℕ} (hN : 1 ≤ N) (hp : 2 * N + 1 ≤ p) :
    0 < γ ∧ 0 < 1 - β ∧ 0 < 2 - β ∧ 0 < symGradedRho τ γ N ∧
      StrictMono (symGradedNode τ γ N) ∧ 0 < symGradedNode τ γ N p := by
  have hγ0 : 0 < γ := by linarith
  have ht_mono := strictMono_symGradedNode hτ hγ0 hN
  exact ⟨hγ0, sub_pos.mpr hβ1, by linarith, symGradedRho_pos hτ hN, ht_mono,
    symGradedNode_two_mul τ hN hγ0.ne' ▸ ht_mono (by omega)⟩

/-- Shared step-size power bound `ρ_n ^ (2 - β) * t_n ^ (β - 3) ≤
`γ ^ (2 - β) * (ρ / t p) ^ β * (t p ^ β * t_n ^ (-β - 1))`. -/
private lemma step_rpow_mul_tn_le {τ γ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (2 - β) / β) {N p n : ℕ} (hN : 1 ≤ N)
    (hp : 2 * N + 1 ≤ p) (hpn : p < n) :
    let t := symGradedNode τ γ N
    let ρ := symGradedRho τ γ N
    NumericalAnalysis.l1Step t n ^ (2 - β) * t n ^ (β - 3) ≤
      γ ^ (2 - β) * ((ρ / t p) ^ β * (t p ^ β * t n ^ (-β - 1))) := by
  intro t ρ
  obtain ⟨hγ0, _, _, hρ, ht_mono, htp_pos⟩ := localBarrier_node_facts hτ hβ1 hγ1 hN hp
  have htn_pos : 0 < t n := htp_pos.trans (ht_mono hpn)
  have hρ_le_tp : ρ ≤ t p :=
    (symGradedNode_two_mul_add_one τ hN hγ0.ne').symm.trans_le (ht_mono.monotone (by omega))
  have hstep_pos : 0 < NumericalAnalysis.l1Step t n :=
    NumericalAnalysis.l1Step_pos (strictMonoOn_symGradedNode_Ici hτ hγ0 hN 0) (by omega)
  have hstep_glob := symGradedStep_self_le_global hτ hγ1 hN (by omega : 2 * N + 1 ≤ n)
  have hr1 : NumericalAnalysis.l1Step t n ^ (2 - β) ≤
      (γ * ρ ^ (1 / γ) * t n ^ (1 - 1 / γ)) ^ (2 - β) :=
    Real.rpow_le_rpow hstep_pos.le hstep_glob (by linarith)
  have hr2 : (γ * ρ ^ (1 / γ) * t n ^ (1 - 1 / γ)) ^ (2 - β) * t n ^ (β - 3) =
      γ ^ (2 - β) * ((ρ / t n) ^ ((2 - β) / γ) * t n ^ (-1 : ℝ)) := by
    have h_tn : t n ^ ((1 - 1 / γ) * (2 - β)) * t n ^ (β - 3) =
        (t n ^ ((2 - β) / γ))⁻¹ * t n ^ (-1 : ℝ) := by
      rw [← Real.rpow_neg htn_pos.le, ← Real.rpow_add htn_pos, ← Real.rpow_add htn_pos]
      congr 1; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hγ0.le (Real.rpow_nonneg hρ.le _),
      ← Real.rpow_mul hρ.le, ← Real.rpow_mul htn_pos.le,
      Real.div_rpow hρ.le htn_pos.le,
      show 1 / γ * (2 - β) = (2 - β) / γ by ring,
      mul_assoc _ (t n ^ _), h_tn]
    ring
  have hβ_le_e : β ≤ (2 - β) / γ :=
    (le_div_iff₀ hγ0).mpr (mul_comm β γ ▸ (le_div_iff₀ hβ0).mp hγ2)
  have hratio := ratio_rpow_mul_inv_le hρ hρ_le_tp (ht_mono hpn).le hβ_le_e
  calc NumericalAnalysis.l1Step t n ^ (2 - β) * t n ^ (β - 3)
      ≤ γ ^ (2 - β) * ((ρ / t n) ^ ((2 - β) / γ) * t n ^ (-1 : ℝ)) :=
        (mul_le_mul_of_nonneg_right hr1 (Real.rpow_nonneg htn_pos.le _)).trans_eq hr2
    _ ≤ γ ^ (2 - β) * ((ρ / t p) ^ β * (t p ^ β * t n ^ (-β - 1))) := by gcongr

/-- Final-step interpolation residual estimate (`j = n`) for `w(s) = s ^ (β - 1)`. -/
private lemma localBarrierSingle_err_last {τ γ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (2 - β) / β) {N d₁ p n : ℕ} (hN : 1 ≤ N)
    (hd1 : 1 ≤ d₁) (h_rat : (1 / 2 : ℝ) ≤ ((d₁ : ℝ) / (d₁ + 1)) ^ γ)
    (hp1 : 2 * N + d₁ ≤ p) (hp2 : p ≤ 3 * N) (hpn : p < n) :
    let t := symGradedNode τ γ N
    let ρ := symGradedRho τ γ N
    let w : ℝ → ℝ := fun s ↦ s ^ (β - 1)
    let C_last : ℝ := (1 - β)⁻¹ * ((1 - β) * (2 - β) * (2 : ℝ) ^ (3 - β) * γ ^ (2 - β))
    ‖∫ s in t (n - 1)..t n, (t n - s) ^ (-β) •
        (deriv w s - (t n - t (n - 1))⁻¹ • (w (t n) - w (t (n - 1))))‖ ≤
      C_last * (ρ / t p) ^ β * (t p ^ β * t n ^ (-β - 1)) := by
  intro t ρ w C_last
  obtain ⟨hγ0, h1β, h2β, hρ, ht_mono, htp_pos⟩ :=
    localBarrier_node_facts hτ hβ1 hγ1 hN (by omega : 2 * N + 1 ≤ p)
  have hc_pos : 0 < t (n - 1) := htp_pos.trans_le (ht_mono.monotone (by omega))
  have hcd : t (n - 1) < t n := ht_mono (by omega)
  have htn_pos : 0 < t n := hc_pos.trans hcd
  have hstep_pos : 0 < NumericalAnalysis.l1Step t n := by
    rw [NumericalAnalysis.l1Step_def]; exact sub_pos.mpr hcd
  have hhalf : t n / 2 ≤ t (n - 1) :=
    symGradedNode_half_le_pred hτ hγ1 hN hd1 h_rat hp1 hp2 hpn
  let M : ℝ := (1 - β) * (2 - β) * (2 : ℝ) ^ (3 - β) * t n ^ (β - 3)
  have hw_d2 : ∀ r ∈ Ioo (t (n - 1)) (t n), ‖iteratedDeriv 2 w r‖ ≤ M := fun r hr ↦ by
    have hr0 : 0 < r := hc_pos.trans hr.1
    rw [(rpow_deriv_bounds_Ioi (β - 1)).2.2 r hr0, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_neg (by linarith : β - 1 < 0), abs_of_neg (by linarith : β - 1 - 1 < 0),
      abs_of_pos (Real.rpow_pos_of_pos hr0 _), show -(β - 1) * -(β - 1 - 1) = (1 - β) * (2 - β)
        by ring]
    have h1 : r ^ (β - 1 - 2) ≤ (t n / 2) ^ (β - 3) := by
      simpa [show β - 1 - 2 = β - 3 by ring] using
        Real.rpow_le_rpow_of_nonpos (half_pos htn_pos) (hhalf.trans hr.1.le) (by linarith)
    have h2 : (t n / 2) ^ (β - 3) = (2 : ℝ) ^ (3 - β) * t n ^ (β - 3) := by
      rw [div_eq_mul_inv, Real.mul_rpow htn_pos.le (by norm_num), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, show -(β - 3) = 3 - β by ring, mul_comm]
    dsimp [M]
    exact (mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by positivity)).trans_eq (by ring)
  have hw_cont : ContinuousOn w (Icc (t (n - 1)) (t n)) :=
    continuousOn_id.rpow_const fun s hs ↦ Or.inl (hc_pos.trans_le hs.1).ne'
  have hsec := (norm_sub_secant_deriv_le hc_pos hcd le_rfl (by positivity) hw_cont
    ((rpow_deriv_bounds_Ioi (β - 1)).1.mono fun _ hx ↦ hx.1) hw_d2).1
  let ψ' : ℝ → ℝ := fun s ↦ deriv w s - (t n - t (n - 1))⁻¹ • (w (t n) - w (t (n - 1)))
  have hψ'_cont : ContinuousOn ψ' (Ioo (t (n - 1)) (t n)) :=
    (((continuousOn_const.mul (continuousOn_id.rpow_const fun s (hs : s ∈ Ioo _ _) ↦
      Or.inl (hc_pos.trans hs.1).ne') :
        ContinuousOn (fun s : ℝ ↦ (β - 1) * s ^ (β - 2)) (Ioo (t (n - 1)) (t n))).congr
      fun s hs ↦ ((rpow_deriv_bounds_Ioi (β - 1)).2.1 s (hc_pos.trans hs.1)).trans
        (by rw [show β - 1 - 1 = β - 2 by ring]; rfl))).sub continuousOn_const
  have hker_cont : ContinuousOn (fun s : ℝ ↦ (t n - s) ^ (-β)) (Ioo (t (n - 1)) (t n)) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun s (hs : s ∈ Ioo _ _) ↦
      Or.inl (sub_ne_zero.mpr hs.2.ne.symm)
  have hstep_sub : t n - NumericalAnalysis.l1Step t n = t (n - 1) := by
    rw [NumericalAnalysis.l1Step_def]; ring
  have hdom_int : IntervalIntegrable
      (fun s : ℝ ↦ (NumericalAnalysis.l1Step t n * M) * (t n - s) ^ (-β))
      volume (t (n - 1)) (t n) := by
    refine IntervalIntegrable.const_mul ?_ _
    have hp := (intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := NumericalAnalysis.l1Step t n) (r := -β) (by linarith)).comp_sub_left
      (t n) |>.symm
    simpa [hstep_sub] using hp
  have hint_norm : IntegrableOn (fun s : ℝ ↦ ‖(t n - s) ^ (-β) • ψ' s‖)
      (Ioo (t (n - 1)) (t n)) volume := by
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mp hdom_int).mono'
      ((hker_cont.smul hψ'_cont).norm.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hTs : 0 ≤ (t n - s) ^ (-β) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg hTs,
      mul_comm (NumericalAnalysis.l1Step t n * M), NumericalAnalysis.l1Step_def]
    exact mul_le_mul_of_nonneg_left (hsec s hs) hTs
  have hint_pow : ∫ s in t (n - 1)..t n, (t n - s) ^ (-β) =
      NumericalAnalysis.l1Step t n ^ (1 - β) / (1 - β) := by
    have h1 := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-β)) (t n)
      (a := t (n - 1)) (b := t n)
    rw [sub_self, ← NumericalAnalysis.l1Step_def] at h1
    rw [h1, integral_rpow (Or.inl (by linarith)), show -β + 1 = 1 - β by ring,
      Real.zero_rpow h1β.ne', sub_zero]
  have hbound : ‖∫ s in t (n - 1)..t n, (t n - s) ^ (-β) • ψ' s‖ ≤
      (1 - β)⁻¹ * NumericalAnalysis.l1Step t n ^ (2 - β) * M := by
    refine (intervalIntegral.norm_integral_le_integral_norm hcd.le).trans ?_
    rw [intervalIntegral.integral_of_le hcd.le, integral_Ioc_eq_integral_Ioo]
    refine (setIntegral_mono_on hint_norm
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mp hdom_int) measurableSet_Ioo
      fun s hs ↦ ?_).trans_eq ?_
    · have hTs : 0 ≤ (t n - s) ^ (-β) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
      rw [norm_smul, Real.norm_of_nonneg hTs, mul_comm (NumericalAnalysis.l1Step t n * M),
        NumericalAnalysis.l1Step_def]
      exact mul_le_mul_of_nonneg_left (hsec s hs) hTs
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd.le,
        intervalIntegral.integral_const_mul, hint_pow]
      have hpow : NumericalAnalysis.l1Step t n * NumericalAnalysis.l1Step t n ^ (1 - β) =
          NumericalAnalysis.l1Step t n ^ (2 - β) := by
        nth_rw 1 [← Real.rpow_one (NumericalAnalysis.l1Step t n)]
        rw [← Real.rpow_add hstep_pos, show 1 + (1 - β) = 2 - β by ring]
      rw [show NumericalAnalysis.l1Step t n * M *
          (NumericalAnalysis.l1Step t n ^ (1 - β) / (1 - β)) =
          (1 - β)⁻¹ * (NumericalAnalysis.l1Step t n *
            NumericalAnalysis.l1Step t n ^ (1 - β)) * M by ring, hpow]
  have hstep_rpow := step_rpow_mul_tn_le hτ hβ0 hβ1 hγ1 hγ2 hN (by omega : 2 * N + 1 ≤ p) hpn
  have h1 : (1 - β)⁻¹ * NumericalAnalysis.l1Step t n ^ (2 - β) * M =
      ((2 - β) * (2 : ℝ) ^ (3 - β)) *
        (NumericalAnalysis.l1Step t n ^ (2 - β) * t n ^ (β - 3)) := by
    dsimp [M]; field_simp [h1β.ne']
  have h2 : ((2 - β) * (2 : ℝ) ^ (3 - β)) *
        (γ ^ (2 - β) * ((ρ / t p) ^ β * (t p ^ β * t n ^ (-β - 1)))) =
      C_last * (ρ / t p) ^ β * (t p ^ β * t n ^ (-β - 1)) := by
    dsimp [C_last]; field_simp [h1β.ne']
  exact (hbound.trans_eq h1).trans
    ((mul_le_mul_of_nonneg_left hstep_rpow (by positivity)).trans_eq h2)

/-- Left-piece quadrature bound on `[t p, max (t p) (t n / 2)]`. -/
private lemma localBarrierSingle_err_left {τ γ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (2 - β) / β) {N p n : ℕ} (hN : 1 ≤ N)
    (hp : 2 * N + 1 ≤ p) (hpn : p < n) (K_L : ℝ) (hKL : 0 ≤ K_L) :
    let t := symGradedNode τ γ N
    let ρ := symGradedRho τ γ N
    let m₁ := max (t p) (t n / 2)
    ∫ s in t p..m₁, K_L * ρ ^ (2 / γ) * t n ^ (-β - 1) * s ^ (β - 1 - 2 / γ) ≤
      K_L * (2 / γ - β)⁻¹ * (ρ / t p) ^ (2 / γ) * (t p ^ β * t n ^ (-β - 1)) := by
  intro t ρ m₁
  have hγ0 : 0 < γ := by linarith
  have hρ : 0 < ρ := symGradedRho_pos hτ hN
  have ht_mono := strictMono_symGradedNode hτ hγ0 hN
  have htp_pos : 0 < t p := symGradedNode_two_mul τ hN hγ0.ne' ▸ ht_mono (by omega)
  have htn_pos : 0 < t n := htp_pos.trans (ht_mono hpn)
  have hβ_lt_2γ : β < 2 / γ := by
    have h1 : β < 2 * β / (2 - β) := (lt_div_iff₀ (by linarith : 0 < 2 - β)).mpr (by nlinarith)
    have h2 : 2 * β / (2 - β) ≤ 2 / γ := by
      rw [div_le_div_iff₀ (by linarith) hγ0]; nlinarith [(le_div_iff₀ hβ0).mp hγ2]
    exact h1.trans_le h2
  rw [intervalIntegral.integral_const_mul]
  have hint : ∫ s in t p..m₁, s ^ (β - 1 - 2 / γ) ≤ (2 / γ - β)⁻¹ * t p ^ (β - 2 / γ) := by
    simpa [show β - 1 - 2 / γ + 1 = β - 2 / γ by ring,
      show -1 - (β - 1 - 2 / γ) = 2 / γ - β by ring] using
      (integral_rpow_le_piecewise htp_pos (le_max_left (t p) (t n / 2))).2.2
        (by linarith : β - 1 - 2 / γ < -1)
  have htp_pow : t p ^ (β - 2 / γ) = (t p ^ (2 / γ))⁻¹ * t p ^ β := by
    rw [← Real.rpow_neg htp_pos.le, ← Real.rpow_add htp_pos]; congr 1; ring
  have halg : K_L * ρ ^ (2 / γ) * t n ^ (-β - 1) * ((2 / γ - β)⁻¹ * t p ^ (β - 2 / γ)) =
      K_L * (2 / γ - β)⁻¹ * (ρ / t p) ^ (2 / γ) * (t p ^ β * t n ^ (-β - 1)) := by
    rw [Real.div_rpow hρ.le htp_pos.le, htp_pow]; ring
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq halg

/-- Right-piece quadrature bound on `[max (t p) (t n / 2), t (n - 1)]`. -/
private lemma localBarrierSingle_err_right {τ γ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (2 - β) / β) {N d₁ p n : ℕ} (hN : 1 ≤ N)
    (hd1 : 1 ≤ d₁) (h_rat : (1 / 2 : ℝ) ≤ ((d₁ : ℝ) / (d₁ + 1)) ^ γ)
    (hp1 : 2 * N + d₁ ≤ p) (hp2 : p ≤ 3 * N) (hpn : p < n) (K_R : ℝ) (hKR : 0 ≤ K_R) :
    let t := symGradedNode τ γ N
    let ρ := symGradedRho τ γ N
    let m₁ := max (t p) (t n / 2)
    let C_R : ℝ := K_R * (β⁻¹ * γ ^ (2 - β) +
      max (max ((2 / γ - (2 - β))⁻¹) ((1 - β)⁻¹)) ((2 - β - 2 / γ)⁻¹))
    ∫ s in m₁..t (n - 1), K_R * t n ^ (β - 3) *
        (NumericalAnalysis.l1Step t n ^ 2 * (t n - s) ^ (-β - 1) +
          ρ ^ (2 / γ) * (t n - s) ^ (1 - β - 2 / γ)) ≤
      C_R * (ρ / t p) ^ β * (t p ^ β * t n ^ (-β - 1)) := by
  intro t ρ m₁ C_R
  obtain ⟨hγ0, h1β, h2β, hρ, ht_mono, htp_pos⟩ :=
    localBarrier_node_facts hτ hβ1 hγ1 hN (by omega : 2 * N + 1 ≤ p)
  have hρ_le_tp : ρ ≤ t p :=
    (symGradedNode_two_mul_add_one τ hN hγ0.ne').symm.trans_le (ht_mono.monotone (by omega))
  have hm1_le : m₁ ≤ t (n - 1) :=
    max_le (ht_mono.monotone (by omega))
      (symGradedNode_half_le_pred hτ hγ1 hN hd1 h_rat hp1 hp2 hpn)
  have htn_pos : 0 < t n := htp_pos.trans (ht_mono hpn)
  have hstep_pos : 0 < NumericalAnalysis.l1Step t n :=
    NumericalAnalysis.l1Step_pos (strictMonoOn_symGradedNode_Ici hτ hγ0 hN 0) (by omega)
  have htn_sub : t n - t (n - 1) = NumericalAnalysis.l1Step t n :=
    (NumericalAnalysis.l1Step_def t n).symm
  have hρ_le_ρn : ρ ≤ NumericalAnalysis.l1Step t n :=
    (symGradedStep_le_last_add_dist hτ hγ1 hN (by omega : 1 ≤ p) hpn
      (s := (t (p - 1) + t p) / 2)
      ⟨by linarith [ht_mono (by omega : p - 1 < p)],
       by linarith [ht_mono (by omega : p - 1 < p)]⟩).1
  have hρn_le_tn : NumericalAnalysis.l1Step t n ≤ t n := by
    rw [NumericalAnalysis.l1Step_def]
    have : 0 ≤ t (n - 1) := (symGradedNode_two_mul τ hN hγ0.ne') ▸ ht_mono.monotone (by omega)
    linarith
  have hm1_lt_tn : m₁ < t n := hm1_le.trans_lt (ht_mono (by omega))
  have hint1 : ∫ s in m₁..t (n - 1), (t n - s) ^ (-β - 1) ≤
      β⁻¹ * NumericalAnalysis.l1Step t n ^ (-β) := by
    rw [integral_sub_rpow_neg_sub_one_eq hβ0.ne' hm1_le (ht_mono (by omega)), htn_sub]
    exact mul_le_mul_of_nonneg_left
      (sub_le_self _ (Real.rpow_nonneg (sub_nonneg.mpr hm1_lt_tn.le) _))
      (inv_nonneg.mpr hβ0.le)
  have hint2_le_tn : ∫ s in m₁..t (n - 1), (t n - s) ^ (1 - β - 2 / γ) ≤
      ∫ u in NumericalAnalysis.l1Step t n..t n, u ^ (1 - β - 2 / γ) := by
    have h1 := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (1 - β - 2 / γ)) (t n)
      (a := m₁) (b := t (n - 1))
    rw [htn_sub] at h1
    rw [h1]
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (1 - β - 2 / γ))
        (uIcc (NumericalAnalysis.l1Step t n) (t n)) := by
      rw [uIcc_of_le hρn_le_tn]
      exact continuousOn_id.rpow_const fun u hu ↦ Or.inl (hstep_pos.trans_le hu.1).ne'
    refine intervalIntegral.integral_mono_interval le_rfl (by linarith)
      (by linarith [htp_pos.trans_le (le_max_left (t p) (t n / 2))]) ?_
      hcont.intervalIntegrable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact Real.rpow_nonneg (hstep_pos.trans hu.1).le _
  have hstep_rpow := step_rpow_mul_tn_le hτ hβ0 hβ1 hγ1 hγ2 hN (by omega : 2 * N + 1 ≤ p) hpn
  have hterm1 : t n ^ (β - 3) * (NumericalAnalysis.l1Step t n ^ 2 *
        (β⁻¹ * NumericalAnalysis.l1Step t n ^ (-β))) ≤
      β⁻¹ * γ ^ (2 - β) * ((ρ / t p) ^ β * (t p ^ β * t n ^ (-β - 1))) := by
    have hpow : NumericalAnalysis.l1Step t n ^ 2 * NumericalAnalysis.l1Step t n ^ (-β) =
        NumericalAnalysis.l1Step t n ^ (2 - β) := by
      rw [← Real.rpow_natCast (NumericalAnalysis.l1Step t n) 2, ← Real.rpow_add hstep_pos]
      congr 1
    calc t n ^ (β - 3) * (NumericalAnalysis.l1Step t n ^ 2 *
            (β⁻¹ * NumericalAnalysis.l1Step t n ^ (-β)))
        = β⁻¹ * (NumericalAnalysis.l1Step t n ^ (2 - β) * t n ^ (β - 3)) := by rw [← hpow]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hstep_rpow (inv_nonneg.mpr hβ0.le)).trans_eq (by ring)
  have hterm2 : t n ^ (β - 3) * (ρ ^ (2 / γ) *
        ∫ u in NumericalAnalysis.l1Step t n..t n, u ^ (1 - β - 2 / γ)) ≤
      max (max ((2 / γ - (2 - β))⁻¹) ((1 - β)⁻¹)) ((2 - β - 2 / γ)⁻¹) *
        ((ρ / t p) ^ β * (t p ^ β * t n ^ (-β - 1))) := by
    have hpw := integral_rpow_le_piecewise hstep_pos hρn_le_tn (p := 1 - β - 2 / γ)
    rcases lt_trichotomy (1 - β - 2 / γ) (-1) with hlt | heq | hgt
    · have hc2 : 2 - β - 2 / γ < 0 := by linarith
      have hC_le : (2 / γ - (2 - β))⁻¹ ≤
          max (max ((2 / γ - (2 - β))⁻¹) ((1 - β)⁻¹)) ((2 - β - 2 / γ)⁻¹) :=
        (le_max_left _ _).trans (le_max_left _ _)
      have hint := hpw.2.2 hlt
      rw [show -1 - (1 - β - 2 / γ) = 2 / γ - (2 - β) by ring,
        show 1 - β - 2 / γ + 1 = 2 - β - 2 / γ by ring] at hint
      have hρ_pow := Real.rpow_le_rpow_of_nonpos hρ hρ_le_ρn hc2.le
      have halg : t n ^ (β - 3) * (ρ ^ (2 / γ) * ρ ^ (2 - β - 2 / γ)) =
          (ρ / t n) ^ (2 - β) * t n ^ (-1 : ℝ) := by
        have hρ_add : ρ ^ (2 / γ) * ρ ^ (2 - β - 2 / γ) = ρ ^ (2 - β) := by
          rw [← Real.rpow_add hρ]; congr 1; ring
        have ht_eq : t n ^ (β - 3) = (t n ^ (2 - β))⁻¹ * t n ^ (-1 : ℝ) := by
          rw [← Real.rpow_neg htn_pos.le, ← Real.rpow_add htn_pos]; congr 1; ring
        rw [hρ_add, ht_eq, Real.div_rpow hρ.le htn_pos.le]; ring
      have hratio := ratio_rpow_mul_inv_le hρ hρ_le_tp (ht_mono hpn).le (by linarith : β ≤ 2 - β)
      have hbd := hint.trans (mul_le_mul_of_nonneg_left hρ_pow (inv_nonneg.mpr (by linarith)))
      have h_neg_bd : t n ^ (β - 3) *
            (ρ ^ (2 / γ) * ∫ u in NumericalAnalysis.l1Step t n..t n, u ^ (1 - β - 2 / γ)) ≤
          (2 / γ - (2 - β))⁻¹ * ((ρ / t n) ^ (2 - β) * t n ^ (-1 : ℝ)) := by
        calc t n ^ (β - 3) *
              (ρ ^ (2 / γ) * ∫ u in NumericalAnalysis.l1Step t n..t n, u ^ (1 - β - 2 / γ))
            ≤ t n ^ (β - 3) *
                (ρ ^ (2 / γ) * ((2 / γ - (2 - β))⁻¹ * ρ ^ (2 - β - 2 / γ))) := by gcongr
          _ = (2 / γ - (2 - β))⁻¹ * (t n ^ (β - 3) * (ρ ^ (2 / γ) * ρ ^ (2 - β - 2 / γ))) := by
              ring
          _ = (2 / γ - (2 - β))⁻¹ * ((ρ / t n) ^ (2 - β) * t n ^ (-1 : ℝ)) := by rw [halg]
      exact h_neg_bd.trans (mul_le_mul hC_le hratio (by positivity) (by positivity))
    · have hC_le : (1 - β)⁻¹ ≤
          max (max ((2 / γ - (2 - β))⁻¹) ((1 - β)⁻¹)) ((2 - β - 2 / γ)⁻¹) :=
        (le_max_right _ _).trans (le_max_left _ _)
      have h2γ_eq : 2 / γ = 2 - β := by linarith
      have hlog : Real.log (t n / NumericalAnalysis.l1Step t n) ≤
          (1 - β)⁻¹ * (t n / ρ) ^ (1 - β) :=
        (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left htn_pos.le hρ hρ_le_ρn)).trans
          (real_log_le_rpow_div h1β ((one_le_div hρ).mpr (hρ_le_ρn.trans hρn_le_tn)))
      have halg : t n ^ (β - 3) * (ρ ^ (2 / γ) * (t n / ρ) ^ (1 - β)) =
          (ρ / t n) ^ (1 : ℝ) * t n ^ (-1 : ℝ) := by
        have hρ1 : ρ ^ (2 - β) * (ρ ^ (1 - β))⁻¹ = ρ := by
          rw [← Real.rpow_neg hρ.le, ← Real.rpow_add hρ, show 2 - β + -(1 - β) = 1 by ring,
            Real.rpow_one]
        have ht1 : t n ^ (β - 3) * t n ^ (1 - β) = (t n)⁻¹ * (t n)⁻¹ := by
          rw [← Real.rpow_add htn_pos, ← Real.rpow_neg_one (t n), ← Real.rpow_add htn_pos]
          congr 1; ring
        rw [h2γ_eq, Real.div_rpow htn_pos.le hρ.le, Real.div_rpow hρ.le htn_pos.le,
          Real.rpow_one, Real.rpow_neg htn_pos.le, div_eq_mul_inv,
          show t n ^ (β - 3) * (ρ ^ (2 - β) * (t n ^ (1 - β) * (ρ ^ (1 - β))⁻¹)) =
            (ρ ^ (2 - β) * (ρ ^ (1 - β))⁻¹) * (t n ^ (β - 3) * t n ^ (1 - β)) by ring,
          hρ1, ht1, Real.rpow_one]; ring
      have hratio := ratio_rpow_mul_inv_le hρ hρ_le_tp (ht_mono hpn).le hβ1.le
      rw [hpw.2.1 heq]
      have h_log_bd : t n ^ (β - 3) *
            (ρ ^ (2 / γ) * Real.log (t n / NumericalAnalysis.l1Step t n)) ≤
          (1 - β)⁻¹ * ((ρ / t p) ^ β * (t p ^ β * t n ^ (-β - 1))) := by
        calc t n ^ (β - 3) * (ρ ^ (2 / γ) * Real.log (t n / NumericalAnalysis.l1Step t n))
            ≤ t n ^ (β - 3) * (ρ ^ (2 / γ) * ((1 - β)⁻¹ * (t n / ρ) ^ (1 - β))) := by gcongr
          _ = (1 - β)⁻¹ * (t n ^ (β - 3) * (ρ ^ (2 / γ) * (t n / ρ) ^ (1 - β))) := by ring
          _ = (1 - β)⁻¹ * ((ρ / t n) ^ (1 : ℝ) * t n ^ (-1 : ℝ)) := by rw [halg]
          _ ≤ (1 - β)⁻¹ * ((ρ / t p) ^ β * (t p ^ β * t n ^ (-β - 1))) := by gcongr
      exact h_log_bd.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
    · have hC_le : (2 - β - 2 / γ)⁻¹ ≤
          max (max ((2 / γ - (2 - β))⁻¹) ((1 - β)⁻¹)) ((2 - β - 2 / γ)⁻¹) := le_max_right _ _
      have hint := hpw.1 hgt
      rw [show 1 - β - 2 / γ + 1 = 2 - β - 2 / γ by ring] at hint
      have halg : t n ^ (β - 3) * (ρ ^ (2 / γ) * t n ^ (2 - β - 2 / γ)) =
          (ρ / t n) ^ (2 / γ) * t n ^ (-1 : ℝ) := by
        have ht_eq : t n ^ (β - 3) * t n ^ (2 - β - 2 / γ) =
            (t n ^ (2 / γ))⁻¹ * t n ^ (-1 : ℝ) := by
          rw [← Real.rpow_neg htn_pos.le, ← Real.rpow_add htn_pos, ← Real.rpow_add htn_pos]
          congr 1; ring
        rw [Real.div_rpow hρ.le htn_pos.le, mul_left_comm, ht_eq, ← mul_assoc, ← div_eq_mul_inv]
      have hβ_le_2γ : β ≤ 2 / γ :=
        (le_div_iff₀ hγ0).mpr (mul_comm β γ ▸ ((le_div_iff₀ hβ0).mp hγ2).trans (by linarith))
      have hratio := ratio_rpow_mul_inv_le hρ hρ_le_tp (ht_mono hpn).le hβ_le_2γ
      have h_pow_bd : t n ^ (β - 3) *
            (ρ ^ (2 / γ) * ∫ u in NumericalAnalysis.l1Step t n..t n, u ^ (1 - β - 2 / γ)) ≤
          (2 - β - 2 / γ)⁻¹ * ((ρ / t n) ^ (2 / γ) * t n ^ (-1 : ℝ)) := by
        calc t n ^ (β - 3) *
              (ρ ^ (2 / γ) * ∫ u in NumericalAnalysis.l1Step t n..t n, u ^ (1 - β - 2 / γ))
            ≤ t n ^ (β - 3) *
                (ρ ^ (2 / γ) * ((2 - β - 2 / γ)⁻¹ * t n ^ (2 - β - 2 / γ))) := by gcongr
          _ = (2 - β - 2 / γ)⁻¹ *
                (t n ^ (β - 3) * (ρ ^ (2 / γ) * t n ^ (2 - β - 2 / γ))) := by ring
          _ = (2 - β - 2 / γ)⁻¹ * ((ρ / t n) ^ (2 / γ) * t n ^ (-1 : ℝ)) := by rw [halg]
      exact h_pow_bd.trans (mul_le_mul hC_le hratio (by positivity) (by positivity))
  have hcont1 : ContinuousOn (fun s : ℝ ↦ (t n - s) ^ (-β - 1)) (uIcc m₁ (t (n - 1))) :=
    uIcc_of_le hm1_le ▸ (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      Or.inl (sub_ne_zero.mpr (ne_of_gt (hs.2.trans_lt (ht_mono (by omega)))))
  have hcont2 : ContinuousOn (fun s : ℝ ↦ (t n - s) ^ (1 - β - 2 / γ)) (uIcc m₁ (t (n - 1))) :=
    uIcc_of_le hm1_le ▸ (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      Or.inl (sub_ne_zero.mpr (ne_of_gt (hs.2.trans_lt (ht_mono (by omega)))))
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hcont1.intervalIntegrable.const_mul _)
      (hcont2.intervalIntegrable.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h1le := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint1 (by positivity))
    (by positivity)).trans hterm1
  have h2le := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint2_le_tn (by positivity))
    (by positivity)).trans hterm2
  exact (mul_le_mul_of_nonneg_left (add_le_add h1le h2le) hKR).trans_eq'
    (by ring) |>.trans_eq (by dsimp [C_R]; ring)

/-- Interior-step interpolation residual sum (`p + 1 ≤ j ≤ n - 1`) for `w(s) = s ^ (β - 1)`. -/
private lemma localBarrierSingle_err_interior {τ γ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (2 - β) / β) {N d₁ p n : ℕ} (hN : 1 ≤ N)
    (hd1 : 1 ≤ d₁) (h_rat : (1 / 2 : ℝ) ≤ ((d₁ : ℝ) / (d₁ + 1)) ^ γ)
    (hp1 : 2 * N + d₁ ≤ p) (hp2 : p ≤ 3 * N) (hpn : p < n) :
    let t := symGradedNode τ γ N
    let ρ := symGradedRho τ γ N
    let w : ℝ → ℝ := fun s ↦ s ^ (β - 1)
    let K_L : ℝ := (1 - β) * (2 - β) * γ ^ 2 *
      (2 : ℝ) ^ (γ * (3 - β) + 2 * (γ - 1) + β + 1)
    let K_R : ℝ := (1 - β) * (2 - β) * 2 * γ ^ 2 *
      (2 : ℝ) ^ (6 * γ + (γ + 1) * (3 - β))
    let C_L := β * (K_L * (2 / γ - β)⁻¹)
    let C_R := β * (K_R * (β⁻¹ * γ ^ (2 - β) +
      max (max ((2 / γ - (2 - β))⁻¹) ((1 - β)⁻¹)) ((2 - β - 2 / γ)⁻¹)))
    ∑ j ∈ Finset.Icc (p + 1) (n - 1), ‖∫ s in t (j - 1)..t j,
        (t n - s) ^ (-β) • (deriv w s - (t j - t (j - 1))⁻¹ • (w (t j) - w (t (j - 1))))‖ ≤
      (C_L * (ρ / t p) ^ (2 / γ) + C_R * (ρ / t p) ^ β) * (t p ^ β * t n ^ (-β - 1)) := by
  intro t ρ w K_L K_R C_L C_R
  obtain ⟨hγ0, h1β, h2β, hρ, ht_mono, htp_pos⟩ :=
    localBarrier_node_facts hτ hβ1 hγ1 hN (by omega : 2 * N + 1 ≤ p)
  have htn_pos : 0 < t n := htp_pos.trans (ht_mono hpn)
  have h2γ_pos : 0 < 2 / γ - β := by
    have h1 : β < 2 * β / (2 - β) := (lt_div_iff₀ h2β).mpr (by nlinarith)
    have h2 : 2 * β / (2 - β) ≤ 2 / γ := by
      rw [div_le_div_iff₀ h2β hγ0]; nlinarith [(le_div_iff₀ hβ0).mp hγ2]
    linarith
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpn) with h_eq | h_lt
  · rw [Finset.sum_eq_zero fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega]
    have hCR_nn : 0 ≤ C_R := by
      have : 0 ≤ max (max ((2 / γ - (2 - β))⁻¹) ((1 - β)⁻¹)) ((2 - β - 2 / γ)⁻¹) :=
        (inv_nonneg.mpr h1β.le).trans ((le_max_right _ _).trans (le_max_left _ _))
      dsimp [C_R, K_R]; positivity
    dsimp [C_L, K_L]; positivity
  have hm1_le : max (t p) (t n / 2) ≤ t (n - 1) :=
    max_le (ht_mono.monotone (by omega))
      (symGradedNode_half_le_pred hτ hγ1 hN hd1 h_rat hp1 hp2 hpn)
  let m₁ := max (t p) (t n / 2)
  let g_L : ℝ → ℝ := fun s ↦ K_L * ρ ^ (2 / γ) * t n ^ (-β - 1) * s ^ (β - 1 - 2 / γ)
  let g_R : ℝ → ℝ := fun s ↦ K_R * t n ^ (β - 3) *
    (NumericalAnalysis.l1Step t n ^ 2 * (t n - s) ^ (-β - 1) +
      ρ ^ (2 / γ) * (t n - s) ^ (1 - β - 2 / γ))
  let F : ℝ → ℝ := fun s ↦ if s ≤ m₁ then g_L s else g_R s
  have hgL_cont : ContinuousOn g_L (Icc (t p) (t (n - 1))) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun s hs ↦
      Or.inl (htp_pos.trans_le hs.1).ne')
  have hgR_cont : ContinuousOn g_R (Icc (t p) (t (n - 1))) := by
    refine continuousOn_const.mul ((continuousOn_const.mul ?_).add
      (continuousOn_const.mul ?_)) <;>
    exact (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      Or.inl (sub_ne_zero.mpr (ne_of_gt (hs.2.trans_lt (ht_mono (by omega)))))
  have hF_int_L : IntervalIntegrable F volume (t p) m₁ := by
    refine (hgL_cont.mono (uIcc_of_le (le_max_left (t p) (t n / 2)) ▸
      Icc_subset_Icc le_rfl hm1_le)).intervalIntegrable.congr fun s hs ↦ ?_
    rw [uIoc_of_le (le_max_left (t p) (t n / 2))] at hs
    exact (ite_eq_left hs.2).symm
  have hF_int_R : IntervalIntegrable F volume m₁ (t (n - 1)) := by
    refine (hgR_cont.mono (uIcc_of_le hm1_le ▸
      Icc_subset_Icc (le_max_left (t p) (t n / 2)) le_rfl)).intervalIntegrable.congr fun s hs ↦ ?_
    rw [uIoc_of_le hm1_le] at hs
    exact (ite_eq_right (not_le.mpr hs.1)).symm
  have hF_int : IntervalIntegrable F volume (t p) (t (n - 1)) := hF_int_L.trans hF_int_R
  have hj_bound : ∀ j ∈ Finset.Icc (p + 1) (n - 1), ‖∫ s in t (j - 1)..t j,
        (t n - s) ^ (-β) • (deriv w s - (t j - t (j - 1))⁻¹ • (w (t j) - w (t (j - 1))))‖ ≤
      β * ∫ s in t (j - 1)..t j, F s := fun j hj ↦ by
    have hjm := Finset.mem_Icc.mp hj
    have htp_le_c : t p ≤ t (j - 1) := ht_mono.monotone (by omega)
    have hc_pos : 0 < t (j - 1) := htp_pos.trans_le htp_le_c
    have hcd : t (j - 1) < t j := ht_mono (by omega)
    have hd_le : t j ≤ t (n - 1) := ht_mono.monotone hjm.2
    have hdT : t j < t n := hd_le.trans_lt (ht_mono (by omega))
    let M : ℝ := (1 - β) * (2 - β) * t (j - 1) ^ (β - 3)
    have hM_nn : 0 ≤ M := by dsimp [M]; positivity
    have hw_cont : ContinuousOn w (Icc (t (j - 1)) (t j)) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl (hc_pos.trans_le hs.1).ne'
    have hw_c2 : ContDiffOn ℝ 2 w (Ioo (t (j - 1) / 2) (t j)) :=
      (rpow_deriv_bounds_Ioi (β - 1)).1.mono fun _ hx ↦ (half_pos hc_pos).trans hx.1
    have hw_d2 : ∀ r ∈ Ioo (t (j - 1)) (t j), ‖iteratedDeriv 2 w r‖ ≤ M := fun r hr ↦ by
      have hr0 : 0 < r := hc_pos.trans hr.1
      rw [(rpow_deriv_bounds_Ioi (β - 1)).2.2 r hr0, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_neg (by linarith : β - 1 < 0), abs_of_neg (by linarith : β - 1 - 1 < 0),
        abs_of_pos (Real.rpow_pos_of_pos hr0 _), show -(β - 1) * -(β - 1 - 1) = (1 - β) * (2 - β)
          by ring]
      have hpow : r ^ (β - 1 - 2) ≤ t (j - 1) ^ (β - 3) := by
        simpa [show β - 1 - 2 = β - 3 by ring] using
          Real.rpow_le_rpow_of_nonpos hc_pos hr.1.le (by linarith)
      dsimp [M]; gcongr
    have hsec :=
      norm_sub_secant_deriv_le (half_lt_self hc_pos) hcd le_rfl hM_nn hw_cont hw_c2 hw_d2
    let C1 : ℝ := (1 - β) * (t (j - 1) / 2) ^ (β - 2)
    have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
    have hw_d1 : ∀ r ∈ Ioo (t (j - 1) / 2) (t j),
        ‖deriv w r‖ ≤ C1 * (1 + (r - t (j - 1) / 2) ^ ((1 : ℝ) - 1)) := fun r hr ↦ by
      have hr0 : 0 < r := (half_pos hc_pos).trans hr.1
      rw [(rpow_deriv_bounds_Ioi (β - 1)).2.1 r hr0, Real.norm_eq_abs, abs_mul,
        abs_of_neg (by linarith : β - 1 < 0), abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
      have hrpow : r ^ (β - 1 - 1) ≤ (t (j - 1) / 2) ^ (β - 2) := by
        simpa [show β - 1 - 1 = β - 2 by ring] using
          Real.rpow_le_rpow_of_nonpos (half_pos hc_pos) hr.1.le (by linarith)
      have h2le : C1 ≤ C1 * (1 + (r - t (j - 1) / 2) ^ ((1 : ℝ) - 1)) := by
        rw [sub_self, Real.rpow_zero]; linarith
      calc -(β - 1) * r ^ (β - 1 - 1) ≤ C1 := by
            dsimp [C1]; rw [show -(β - 1) = 1 - β by ring]; gcongr
        _ ≤ _ := h2le
    have hibp := norm_integral_rpow_smul_sub_secant_ibp_le hβ0 hβ1 hC1_nn one_pos (by positivity)
      (half_lt_self hc_pos).le hcd le_rfl hdT hw_cont hw_c2 hw_d1 hsec.2
    have hF_j : IntervalIntegrable F volume (t (j - 1)) (t j) :=
      hF_int.mono_set (by rw [uIcc_of_le hcd.le, uIcc_of_le (htp_le_c.trans (hcd.le.trans hd_le))]
                          exact Icc_subset_Icc htp_le_c hd_le)
    have hdom_F : ∀ s ∈ Ioo (t (j - 1)) (t j),
        (t j - t (j - 1)) ^ 2 * M * (t n - s) ^ (-β - 1) ≤ F s := fun s hs ↦ by
      have hs_pos : 0 < s := hc_pos.trans hs.1
      have htj_le : t j ≤ (2 : ℝ) ^ γ * t (j - 1) :=
        symGradedNode_le_two_rpow_pred hτ hγ1 hN (by omega)
      have hpred_rpow : t (j - 1) ^ (β - 3) ≤ (2 : ℝ) ^ (γ * (3 - β)) * s ^ (β - 3) := by
        have h_s2 : (2 : ℝ) ^ (-γ) * s ≤ t (j - 1) := by
          rw [Real.rpow_neg zero_le_two, inv_mul_le_iff₀ (by positivity)]
          exact hs.2.le.trans htj_le
        calc t (j - 1) ^ (β - 3)
            ≤ ((2 : ℝ) ^ (-γ) * s) ^ (β - 3) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h_s2 (by linarith)
          _ = (2 : ℝ) ^ (γ * (3 - β)) * s ^ (β - 3) := by
              rw [Real.mul_rpow (by positivity) hs_pos.le, ← Real.rpow_mul zero_le_two]
              congr 2; ring
      dsimp [F]
      split_ifs with hsm1
      · have hs_le_half : s ≤ t n / 2 :=
          (le_max_iff.mp hsm1).resolve_left (not_le.mpr (htp_le_c.trans_lt hs.1))
        have hstep_g := symGradedStep_le_global hτ hγ1 hN (by omega : 2 * N + 2 ≤ j) hs
        rw [NumericalAnalysis.l1Step_def] at hstep_g
        have hstep2 : (t j - t (j - 1)) ^ 2 ≤
            (γ ^ 2 * (2 : ℝ) ^ (2 * (γ - 1))) * ρ ^ (2 / γ) * s ^ (2 - 2 / γ) :=
          (pow_le_pow_left₀ (sub_nonneg.mpr hcd.le) hstep_g 2).trans_eq (by
            rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (γ - 1)) 2,
              ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (ρ ^ (1 / γ)) 2,
              ← Real.rpow_mul hρ.le, ← Real.rpow_natCast (s ^ (1 - 1 / γ)) 2,
              ← Real.rpow_mul hs_pos.le,
              show (γ - 1) * (2 : ℕ) = 2 * (γ - 1) by push_cast; ring,
              show (1 / γ) * (2 : ℕ) = 2 / γ by push_cast; ring,
              show (1 - 1 / γ) * (2 : ℕ) = 2 - 2 / γ by push_cast; ring])
        have hTms_pow : (t n - s) ^ (-β - 1) ≤ (2 : ℝ) ^ (β + 1) * t n ^ (-β - 1) := by
          have h1 : (t n - s) ^ (-β - 1) ≤ (t n / 2) ^ (-β - 1) :=
            Real.rpow_le_rpow_of_nonpos (half_pos htn_pos)
              (by linarith [hs_le_half]) (by linarith)
          refine h1.trans_eq ?_
          rw [div_eq_mul_inv, Real.mul_rpow htn_pos.le (by norm_num), Real.inv_rpow zero_le_two,
            ← Real.rpow_neg zero_le_two, show -(-β - 1) = β + 1 by ring, mul_comm]
        have hM_le : M ≤ (1 - β) * (2 - β) * ((2 : ℝ) ^ (γ * (3 - β)) * s ^ (β - 3)) := by
          dsimp [M]; gcongr
        calc (t j - t (j - 1)) ^ 2 * M * (t n - s) ^ (-β - 1)
            ≤ ((γ ^ 2 * (2 : ℝ) ^ (2 * (γ - 1))) * ρ ^ (2 / γ) * s ^ (2 - 2 / γ)) *
                ((1 - β) * (2 - β) * ((2 : ℝ) ^ (γ * (3 - β)) * s ^ (β - 3))) *
                ((2 : ℝ) ^ (β + 1) * t n ^ (-β - 1)) := by
                gcongr; exact Real.rpow_nonneg (sub_nonneg.mpr (hs.2.trans hdT).le) _
          _ = (1 - β) * (2 - β) * γ ^ 2 *
                ((2 : ℝ) ^ (2 * (γ - 1)) * (2 : ℝ) ^ (γ * (3 - β)) * (2 : ℝ) ^ (β + 1)) *
                ρ ^ (2 / γ) * t n ^ (-β - 1) * (s ^ (2 - 2 / γ) * s ^ (β - 3)) := by ring
          _ = g_L s := by
              rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two,
                ← Real.rpow_add hs_pos, show 2 * (γ - 1) + γ * (3 - β) + (β + 1) =
                  γ * (3 - β) + 2 * (γ - 1) + β + 1 by ring,
                show 2 - 2 / γ + (β - 3) = β - 1 - 2 / γ by ring]
      · have hs_gt_half : t n / 2 < s := (le_max_right (t p) (t n / 2)).trans_lt (not_le.mp hsm1)
        have hpred_gt : (2 : ℝ) ^ (-γ - 1) * t n ≤ t (j - 1) := by
          have h_s2 : (2 : ℝ) ^ (-γ) * (t n / 2) ≤ t (j - 1) := by
            rw [Real.rpow_neg zero_le_two, inv_mul_le_iff₀ (by positivity)]
            exact (hs_gt_half.le.trans hs.2.le).trans htj_le
          rwa [show (2 : ℝ) ^ (-γ - 1) * t n = (2 : ℝ) ^ (-γ) * (t n / 2) by
            rw [show (-γ - 1 : ℝ) = -γ + (-1) by ring, Real.rpow_add zero_lt_two,
              Real.rpow_neg_one]; ring]
        have hM_le : M ≤ (1 - β) * (2 - β) * ((2 : ℝ) ^ ((γ + 1) * (3 - β)) * t n ^ (β - 3)) := by
          have h1 : t (j - 1) ^ (β - 3) ≤ ((2 : ℝ) ^ (-γ - 1) * t n) ^ (β - 3) :=
            Real.rpow_le_rpow_of_nonpos
              (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) htn_pos) hpred_gt (by linarith)
          have h2 : ((2 : ℝ) ^ (-γ - 1) * t n) ^ (β - 3) =
              (2 : ℝ) ^ ((γ + 1) * (3 - β)) * t n ^ (β - 3) := by
            rw [Real.mul_rpow (by positivity) htn_pos.le, ← Real.rpow_mul zero_le_two]
            congr 2; ring
          dsimp [M]; have h3 := h1.trans_eq h2; gcongr
        have hstep_d := (symGradedStep_le_last_add_dist hτ hγ1 hN (by omega : 1 ≤ j)
          (by omega : j < n) hs).2
        rw [NumericalAnalysis.l1Step_def] at hstep_d
        have hTms_pos : 0 < t n - s := sub_pos.mpr (hs.2.trans hdT)
        have hstep2 : (t j - t (j - 1)) ^ 2 ≤ 2 * γ ^ 2 * (2 : ℝ) ^ (6 * γ) *
            (NumericalAnalysis.l1Step t n ^ 2 + ρ ^ (2 / γ) * (t n - s) ^ (2 - 2 / γ)) := by
          have hsq2 : (NumericalAnalysis.l1Step t n +
                ρ ^ (1 / γ) * (t n - s) ^ (1 - 1 / γ)) ^ 2 ≤
              2 * (NumericalAnalysis.l1Step t n ^ 2 +
                (ρ ^ (1 / γ) * (t n - s) ^ (1 - 1 / γ)) ^ 2) := by
            nlinarith [sq_nonneg (NumericalAnalysis.l1Step t n -
              ρ ^ (1 / γ) * (t n - s) ^ (1 - 1 / γ))]
          have hp2_2 : ((2 : ℝ) ^ (3 * γ)) ^ 2 = (2 : ℝ) ^ (6 * γ) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 * γ)) 2, ← Real.rpow_mul zero_le_two]
            congr 1; push_cast; ring
          have hrt2 : (ρ ^ (1 / γ) * (t n - s) ^ (1 - 1 / γ)) ^ 2 =
              ρ ^ (2 / γ) * (t n - s) ^ (2 - 2 / γ) := by
            rw [mul_pow, ← Real.rpow_natCast (ρ ^ (1 / γ)) 2, ← Real.rpow_mul hρ.le,
              ← Real.rpow_natCast ((t n - s) ^ (1 - 1 / γ)) 2, ← Real.rpow_mul hTms_pos.le]
            congr 2 <;> push_cast <;> ring
          exact (pow_le_pow_left₀ (sub_nonneg.mpr hcd.le) hstep_d 2).trans (by
            rw [mul_pow, mul_pow, hp2_2]
            exact (mul_le_mul_of_nonneg_left hsq2 (by positivity)).trans_eq (by rw [hrt2]; ring))
        calc (t j - t (j - 1)) ^ 2 * M * (t n - s) ^ (-β - 1)
            ≤ (2 * γ ^ 2 * (2 : ℝ) ^ (6 * γ) * (NumericalAnalysis.l1Step t n ^ 2 +
                  ρ ^ (2 / γ) * (t n - s) ^ (2 - 2 / γ))) *
                ((1 - β) * (2 - β) * ((2 : ℝ) ^ ((γ + 1) * (3 - β)) * t n ^ (β - 3))) *
                (t n - s) ^ (-β - 1) := by gcongr
          _ = (1 - β) * (2 - β) * 2 * γ ^ 2 *
                ((2 : ℝ) ^ (6 * γ) * (2 : ℝ) ^ ((γ + 1) * (3 - β))) * t n ^ (β - 3) *
                (NumericalAnalysis.l1Step t n ^ 2 * (t n - s) ^ (-β - 1) +
                  ρ ^ (2 / γ) * ((t n - s) ^ (2 - 2 / γ) * (t n - s) ^ (-β - 1))) := by ring
          _ = g_R s := by
              rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add hTms_pos,
                show 2 - 2 / γ + (-β - 1) = 1 - β - 2 / γ by ring]
    have hcont_l : ContinuousOn (fun s : ℝ ↦ (t j - t (j - 1)) ^ 2 * M * (t n - s) ^ (-β - 1))
        (uIcc (t (j - 1)) (t j)) :=
      uIcc_of_le hcd.le ▸ continuousOn_const.mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
          Or.inl (sub_ne_zero.mpr (ne_of_gt (hs.2.trans_lt hdT))))
    have hint_le : ((t j - t (j - 1)) ^ 2 * M) * ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1) ≤
        ∫ s in t (j - 1)..t j, F s := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hcd.le, intervalIntegral.integral_of_le hcd.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mp hcont_l.intervalIntegrable)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mp hF_j) measurableSet_Ioo hdom_F
    exact (by simpa [NumericalAnalysis.l1Step_def] using hibp : ‖∫ s in t (j - 1)..t j, _‖ ≤
      β * ((t j - t (j - 1)) ^ 2 * M) * ∫ s in t (j - 1)..t j, (t n - s) ^ (-β - 1)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hint_le hβ0.le)
  have htel := intervalIntegral.sum_integral_adjacent_intervals_Ico (by omega : p ≤ n - 1)
    fun k hk ↦ hF_int.mono_set (by
      have := hk.2
      rw [uIcc_of_le (ht_mono.monotone (by omega : k ≤ k + 1)),
        uIcc_of_le (ht_mono.monotone (by omega : p ≤ n - 1))]
      exact Icc_subset_Icc (ht_mono.monotone hk.1) (ht_mono.monotone (by omega : k + 1 ≤ n - 1)))
  have hIcc_eq : ∑ j ∈ Finset.Icc (p + 1) (n - 1), ∫ s in t (j - 1)..t j, F s =
      ∑ k ∈ Finset.Ico p (n - 1), ∫ s in t k..t (k + 1), F s :=
    Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨k + 1, by simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
      fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; rw [show j - 1 + 1 = j by omega]
  have hsplit : ∫ s in t p..t (n - 1), F s =
      (∫ s in t p..m₁, g_L s) + ∫ s in m₁..t (n - 1), g_R s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hF_int_L hF_int_R]
    congr 1 <;> refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
    · rw [uIoc_of_le (le_max_left (t p) (t n / 2))] at hs; exact ite_eq_left hs.2
    · rw [uIoc_of_le hm1_le] at hs; exact ite_eq_right (not_le.mpr hs.1)
  have hL := localBarrierSingle_err_left hτ hβ0 hβ1 hγ1 hγ2 hN (by omega : 2 * N + 1 ≤ p) hpn K_L
    (by dsimp [K_L]; positivity)
  have hR := localBarrierSingle_err_right hτ hβ0 hβ1 hγ1 hγ2 hN hd1 h_rat hp1 hp2 hpn K_R
    (by dsimp [K_R]; positivity)
  calc ∑ j ∈ Finset.Icc (p + 1) (n - 1), ‖∫ s in t (j - 1)..t j,
          (t n - s) ^ (-β) • (deriv w s - (t j - t (j - 1))⁻¹ • (w (t j) - w (t (j - 1))))‖
      ≤ β * ((∫ s in t p..m₁, g_L s) + ∫ s in m₁..t (n - 1), g_R s) :=
        (Finset.sum_le_sum hj_bound).trans_eq (by rw [← Finset.mul_sum, hIcc_eq, htel, hsplit])
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add hL hR) hβ0.le).trans_eq
        (by dsimp [C_L, C_R]; ring)

/-- Core single-block L1 barrier estimate on `symGradedNode τ γ N`: for `1 ≤ γ ≤ (2 - β) / β`
and `0 < β < 1`, there exist `d₀ ≥ 2` and `c₀ > 0` (independent of `N`, `p`, `n`) such that for
all `N ≥ 1`, all `p` with `2 * N + d₀ ≤ p ≤ 3 * N`, and all `n ≥ 2 * N + 1`, the discrete
Caputo difference of `localBarrierSingle (1 - β) (t p) (t ·)` is nonnegative and satisfies the
lower bound `c₀ * t p ^ β * t n ^ (-β - 1)` whenever `p < n`. -/
theorem localBarrierSingle_caputoDiff_ge {τ γ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (2 - β) / β) :
    ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∃ c₀ > 0, ∀ {N p n : ℕ}, 1 ≤ N →
      2 * N + d₀ ≤ p → p ≤ 3 * N → 2 * N + 1 ≤ n →
      0 ≤ NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N)
          (fun k ↦ localBarrierSingle (1 - β) (symGradedNode τ γ N p)
            (symGradedNode τ γ N k)) n ∧
        (p < n → c₀ * symGradedNode τ γ N p ^ β * symGradedNode τ γ N n ^ (-β - 1) ≤
          NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N)
            (fun k ↦ localBarrierSingle (1 - β) (symGradedNode τ γ N p)
              (symGradedNode τ γ N k)) n) := by
  have hγ0 : 0 < γ := by linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h2β : 0 < 2 - β := by linarith
  let K_L : ℝ := (1 - β) * (2 - β) * γ ^ 2 *
    (2 : ℝ) ^ (γ * (3 - β) + 2 * (γ - 1) + β + 1)
  let K_R : ℝ := (1 - β) * (2 - β) * 2 * γ ^ 2 *
    (2 : ℝ) ^ (6 * γ + (γ + 1) * (3 - β))
  let C_L : ℝ := β * (K_L * (2 / γ - β)⁻¹)
  let C_R : ℝ := β * (K_R * (β⁻¹ * γ ^ (2 - β) +
    max (max ((2 / γ - (2 - β))⁻¹) ((1 - β)⁻¹)) ((2 - β - 2 / γ)⁻¹)))
  let C_last : ℝ := (1 - β)⁻¹ * ((1 - β) * (2 - β) * (2 : ℝ) ^ (3 - β) * γ ^ (2 - β))
  have h2γ_sub : 0 < 2 / γ - β := by
    have h1 : β < 2 * β / (2 - β) := (lt_div_iff₀ h2β).mpr (by nlinarith)
    have h2 : 2 * β / (2 - β) ≤ 2 / γ := by
      rw [div_le_div_iff₀ h2β hγ0]; nlinarith [(le_div_iff₀ hβ0).mp hγ2]
    linarith
  have hCL_nn : 0 ≤ C_L := by dsimp [C_L, K_L]; positivity
  have hCR_nn : 0 ≤ C_R := by
    have : 0 ≤ max (max ((2 / γ - (2 - β))⁻¹) ((1 - β)⁻¹)) ((2 - β - 2 / γ)⁻¹) :=
      (inv_nonneg.mpr h1β.le).trans ((le_max_right _ _).trans (le_max_left _ _))
    dsimp [C_R, K_R]; positivity
  have hClast_nn : 0 ≤ C_last := by dsimp [C_last]; positivity
  let q : ℝ := (1 / 2 : ℝ) ^ (1 / γ)
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (div_pos zero_lt_one hγ0)
  let R₁ : ℝ := 8 * C_L / (2 - β)
  let R₂ : ℝ := 8 * (C_R + C_last) / (2 - β)
  let d₀ : ℕ := max 2 (max (Nat.ceil (1 / (1 - q)) + 1)
    (max (Nat.ceil (R₁ ^ (1 / (2 : ℝ)))) (Nat.ceil (R₂ ^ (1 / (γ * β))))))
  refine ⟨d₀, le_max_left _ _, ((2 - β) / 4) / Real.Gamma (1 - β),
    div_pos (by linarith) (Real.Gamma_pos_of_pos h1β), ?_⟩
  have hd0_1 : 1 ≤ d₀ := by omega
  have hd0_pos : (0 : ℝ) < d₀ := by exact_mod_cast hd0_1
  have h_rat : (1 / 2 : ℝ) ≤ ((d₀ : ℝ) / ((d₀ : ℝ) + 1)) ^ γ := by
    have h1 : (Nat.ceil (1 / (1 - q)) + 1 : ℝ) ≤ d₀ := by
      exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _) :
        Nat.ceil (1 / (1 - q)) + 1 ≤ d₀)
    have hceil : 1 / (1 - q) + 1 ≤ d₀ := by linarith [Nat.le_ceil (1 / (1 - q))]
    have hq_le : q ≤ (d₀ : ℝ) / ((d₀ : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have h1q : 1 ≤ (1 - q) * d₀ := by rw [← div_le_iff₀' (sub_pos.mpr hq1)]; linarith
      nlinarith
    calc (1 / 2 : ℝ) = q ^ γ := by
          dsimp [q]; rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hγ0.ne', Real.rpow_one]
      _ ≤ ((d₀ : ℝ) / ((d₀ : ℝ) + 1)) ^ γ := Real.rpow_le_rpow hq0.le hq_le hγ0.le
  have h_err1 : C_L * (d₀ : ℝ) ^ (-2 : ℝ) ≤ (2 - β) / 8 := by
    have hR1 : R₁ ^ (1 / (2 : ℝ)) ≤ d₀ := (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)) :
        Nat.ceil (R₁ ^ (1 / (2 : ℝ))) ≤ d₀))
    have hR1_le : R₁ ≤ (d₀ : ℝ) ^ (2 : ℝ) := by
      calc R₁ = (R₁ ^ (1 / (2 : ℝ))) ^ (2 : ℝ) := by
            rw [← Real.rpow_mul (by dsimp [R₁]; positivity), one_div_mul_cancel (by norm_num),
              Real.rpow_one]
        _ ≤ (d₀ : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow (by positivity) hR1 (by norm_num)
    rw [Real.rpow_neg hd0_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hd0_pos _)]
    dsimp [R₁] at hR1_le; linarith [(div_le_iff₀ h2β).mp hR1_le]
  have h_err2 : (C_R + C_last) * (d₀ : ℝ) ^ (-(γ * β)) ≤ (2 - β) / 8 := by
    have hR2 : R₂ ^ (1 / (γ * β)) ≤ d₀ := (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)) :
        Nat.ceil (R₂ ^ (1 / (γ * β))) ≤ d₀))
    have hR2_le : R₂ ≤ (d₀ : ℝ) ^ (γ * β) := by
      calc R₂ = (R₂ ^ (1 / (γ * β))) ^ (γ * β) := by
            rw [← Real.rpow_mul (by dsimp [R₂]; positivity),
              one_div_mul_cancel (mul_pos hγ0 hβ0).ne', Real.rpow_one]
        _ ≤ (d₀ : ℝ) ^ (γ * β) := Real.rpow_le_rpow (by positivity) hR2 (mul_pos hγ0 hβ0).le
    rw [Real.rpow_neg hd0_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hd0_pos _)]
    dsimp [R₂] at hR2_le; linarith [(div_le_iff₀ h2β).mp hR2_le]
  intro N p n hN hp1 hp2 hn
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  have ht_mono := strictMono_symGradedNode hτ hγ0 hN
  have htp_pos : 0 < t p := symGradedNode_two_mul τ hN hγ0.ne' ▸ ht_mono (by omega)
  have htn_pos : 0 < t n := symGradedNode_two_mul τ hN hγ0.ne' ▸ ht_mono (by omega)
  have hG1 : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos h1β
  have hlt_core : p < n →
      ((2 - β) / 4) / Real.Gamma (1 - β) * t p ^ β * t n ^ (-β - 1) ≤
        NumericalAnalysis.l1CaputoDiff t β (2 * N)
          (fun k ↦ localBarrierSingle (1 - β) (t p) (t k)) n := fun hpn ↦ by
    have hmain := l1CaputoDiff_localBarrierSingle_ge_main_sub_err hτ hγ0 hβ0 hβ1 hN
      (by omega : 2 * N + 1 ≤ p) hpn
    have herr_int := localBarrierSingle_err_interior hτ hβ0 hβ1 hγ1 hγ2 hN hd0_1 h_rat hp1 hp2 hpn
    have herr_last := localBarrierSingle_err_last hτ hβ0 hβ1 hγ1 hγ2 hN hd0_1 h_rat hp1 hp2 hpn
    have htp_eq : t p = ρ * ((p - 2 * N : ℕ) : ℝ) ^ γ := by
      have h1 := symGradedNode_sub_block_eq τ hN hγ0.ne' 1 (j := p - 2 * N) (by omega) (by omega)
      rwa [symGradedNode_two_mul_mul τ hN hγ0.ne' 1, Nat.cast_one, sub_self, zero_mul, sub_zero,
        show 2 * 1 * N + (p - 2 * N) = p by omega] at h1
    have hρ_div : ρ / t p ≤ (d₀ : ℝ) ^ (-γ) := by
      rw [htp_eq, div_mul_eq_div_div, div_self (symGradedRho_pos hτ hN).ne', one_div,
        ← Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _),
        Real.rpow_neg hd0_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hd0_pos γ)
        (Real.rpow_le_rpow hd0_pos.le (by exact_mod_cast show d₀ ≤ p - 2 * N by omega) hγ0.le)
    have hρ_nn : 0 ≤ ρ / t p := div_nonneg (symGradedRho_pos hτ hN).le htp_pos.le
    have hpow_2γ : (ρ / t p) ^ (2 / γ) ≤ (d₀ : ℝ) ^ (-2 : ℝ) :=
      (Real.rpow_le_rpow hρ_nn hρ_div (by positivity)).trans_eq
        (by rw [← Real.rpow_mul hd0_pos.le, show -γ * (2 / γ) = -2 by field_simp [hγ0.ne']])
    have hpow_β : (ρ / t p) ^ β ≤ (d₀ : ℝ) ^ (-(γ * β)) :=
      (Real.rpow_le_rpow hρ_nn hρ_div hβ0.le).trans_eq
        (by rw [← Real.rpow_mul hd0_pos.le, neg_mul])
    have hcoef_err : C_L * (ρ / t p) ^ (2 / γ) + (C_R + C_last) * (ρ / t p) ^ β ≤
        (2 - β) / 4 :=
      (add_le_add (mul_le_mul_of_nonneg_left hpow_2γ hCL_nn)
        (mul_le_mul_of_nonneg_left hpow_β (add_nonneg hCR_nn hClast_nn))).trans
        ((add_le_add h_err1 h_err2).trans_eq (by ring))
    have herr_tot :
        (C_L * (ρ / t p) ^ (2 / γ) + C_R * (ρ / t p) ^ β) * (t p ^ β * t n ^ (-β - 1)) +
          C_last * (ρ / t p) ^ β * (t p ^ β * t n ^ (-β - 1)) ≤
        ((2 - β) / 4) * (t p ^ β * t n ^ (-β - 1)) :=
      (mul_le_mul_of_nonneg_right hcoef_err (by positivity)).trans_eq' (by ring)
    have hG_ge : ((2 - β) / 4) * t p ^ β * t n ^ (-β - 1) ≤
        Real.Gamma (1 - β) * NumericalAnalysis.l1CaputoDiff t β (2 * N)
          (fun k ↦ localBarrierSingle (1 - β) (t p) (t k)) n := by
      dsimp only at hmain herr_int herr_last; linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hG1]; linarith
  refine ⟨?_, hlt_core⟩
  rcases le_or_gt n p with hnp | hpn
  · rw [l1CaputoDiff_localBarrierSingle_le_cutoff hτ hγ0 hβ1 hN hn hnp]; positivity
  · exact (by positivity :
        0 ≤ ((2 - β) / 4) / Real.Gamma (1 - β) * t p ^ β * t n ^ (-β - 1)).trans
      (hlt_core hpn)

/-! ### 2. Block-Index Decomposition and Small-`N` Kernel Barriers -/

/-- Block index decomposition for `j ∈ Finset.Icc (2 * N + 1) n` with `n ≤ 2 * (ℓ + 1) * N`. -/
lemma block_of_mem_Icc {K N ℓ n j : ℕ} (hN : 1 ≤ N) (hℓK : ℓ ≤ K)
    (hn2 : n ≤ 2 * (ℓ + 1) * N) (hj : j ∈ Finset.Icc (2 * N + 1) n) :
    let p := (j - 1) / (2 * N)
    1 ≤ p ∧ p ≤ ℓ ∧ p ≤ K ∧ 2 * p * N + 1 ≤ j ∧ j ≤ 2 * (p + 1) * N ∧
      j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)) := by
  have hjm := Finset.mem_Icc.mp hj
  obtain ⟨hp_lo, hp_hi⟩ := div_two_mul_bounds hN (by omega : 1 ≤ j)
  have hp1 : 1 ≤ (j - 1) / (2 * N) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hpℓ : (j - 1) / (2 * N) ≤ ℓ := by
    by_contra hgt; have : ℓ + 1 ≤ (j - 1) / (2 * N) := by omega
    have : 2 * (ℓ + 1) * N < 2 * ((j - 1) / (2 * N)) * N + 1 := by nlinarith
    omega
  exact ⟨hp1, hpℓ, hpℓ.trans hℓK, hp_lo, hp_hi, Finset.mem_Icc.mpr ⟨hp_lo, le_min hjm.2 hp_hi⟩⟩

/-- First-block offset formula `t_{2N + k} = ρ * k ^ γ` for `1 ≤ k ≤ N`. -/
lemma symGradedNode_one_block_eq (τ : ℝ) {γ : ℝ} (hγ : γ ≠ 0) {N k : ℕ}
    (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    symGradedNode τ γ N (2 * N + k) = symGradedRho τ γ N * (k : ℝ) ^ γ := by
  have h := symGradedNode_sub_block_eq τ hN hγ 1 hk1 hkN
  rwa [symGradedNode_two_mul τ hN hγ, sub_zero, show 2 * 1 * N + k = 2 * N + k by ring] at h

/-- Explicit kernel barrier `B` for small mesh parameter `N < d₀`. -/
lemma smallN_kernel_barrier_exists {τ γ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ1 : 1 ≤ γ) {K d₀ N : ℕ} (hK : 1 ≤ K) (hd0 : 1 ≤ d₀) (hN : 1 ≤ N) (hNd : N < d₀)
    {g : ℕ → ℝ} (hg_nn : ∀ r ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), 0 ≤ g r)
    (hg_le : ∀ r ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      g r ≤ (K : ℝ) * (symGradedRho τ γ N)⁻¹) :
    ∃ B : ℕ → ℝ, B (2 * N) = 0 ∧
      (∀ ℓ ∈ Finset.Icc 1 K, ∀ j ∈ Finset.Icc (2 * ℓ * N + 1) (2 * (ℓ + 1) * N),
        0 ≤ B j ∧ B j ≤ (2 * (K : ℝ) ^ 2 * (d₀ : ℝ) ^ γ / Real.Gamma (1 + β)) *
          symGradedNode τ γ N j ^ (β - 1) ∧
        NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) B j = g j) := by
  let t := symGradedNode τ γ N; let ρ := symGradedRho τ γ N
  have hγ0 : 0 < γ := by linarith
  have ht_Ici := strictMonoOn_symGradedNode_Ici hτ hγ0 hN (2 * N)
  have ht_mono := strictMono_symGradedNode hτ hγ0 hN
  have hKτ_pos : 0 < (K : ℝ) * τ := mul_pos (by exact_mod_cast hK) hτ
  let B : ℕ → ℝ := fun m ↦
    ∑ r ∈ Finset.Icc (2 * N + 1) m, NumericalAnalysis.l1CompKernelP t β (2 * N) m r * g r
  refine ⟨B, by simp [B], fun ℓ hℓ j hj ↦ ?_⟩
  have hℓm := Finset.mem_Icc.mp hℓ; have hjm := Finset.mem_Icc.mp hj
  have h2N_lt_j : 2 * N < j := by nlinarith [hℓm.1]
  have hj_le_K : j ≤ 2 * (K + 1) * N := hjm.2.trans (by nlinarith [hℓm.2])
  have hB_nn : 0 ≤ B j := Finset.sum_nonneg fun r hr ↦ mul_nonneg
    (NumericalAnalysis.l1CompKernelP_nonneg hβ0.le hβ1 ht_Ici) (hg_nn r (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2.trans hj_le_K⟩))
  have hρ_inv_le : ρ⁻¹ ≤ (2 / τ) * (d₀ : ℝ) ^ γ := by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    calc ρ⁻¹ = (2 / τ) * (N : ℝ) ^ γ := by
          dsimp [ρ]; rw [symGradedRho_def, mul_inv, Real.rpow_neg hN_pos.le, inv_inv, inv_div]
      _ ≤ (2 / τ) * (d₀ : ℝ) ^ γ := by gcongr
  have htj_pos : 0 < t j := (symGradedNode_two_mul τ hN hγ0.ne').symm.trans_lt (ht_mono h2N_lt_j)
  have htj_le : t j ≤ (K : ℝ) * τ := by
    have h1 := (ht_mono.monotone hj_le_K).trans_eq (symGradedNode_two_mul_mul τ hN hγ0.ne' (K + 1))
    push_cast at h1; linarith
  have hP_sum : ∑ r ∈ Finset.Icc (2 * N + 1) j, NumericalAnalysis.l1CompKernelP t β (2 * N) j r ≤
      ((K : ℝ) * τ) ^ β / Real.Gamma (1 + β) := by
    refine (NumericalAnalysis.sum_l1CompKernelP_le hβ0 hβ1 ht_Ici h2N_lt_j.le).trans ?_
    rw [show symGradedNode τ γ N (2 * N) = 0 from symGradedNode_two_mul τ hN hγ0.ne', sub_zero]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow htj_pos.le htj_le hβ0.le)
      (Real.Gamma_pos_of_pos (by linarith)).le
  have hB_le_sum : B j ≤ ((K : ℝ) * ((2 / τ) * (d₀ : ℝ) ^ γ)) *
      ∑ r ∈ Finset.Icc (2 * N + 1) j, NumericalAnalysis.l1CompKernelP t β (2 * N) j r := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_
    have hrm := Finset.mem_Icc.mp hr; rw [mul_comm ((K : ℝ) * _)]
    exact mul_le_mul_of_nonneg_left
      ((hg_le r (Finset.mem_Icc.mpr ⟨hrm.1, hrm.2.trans hj_le_K⟩)).trans
        (mul_le_mul_of_nonneg_left hρ_inv_le (Nat.cast_nonneg K)))
      (NumericalAnalysis.l1CompKernelP_nonneg hβ0.le hβ1 ht_Ici)
  have hKτ_pow : ((K : ℝ) * τ) ^ β / τ = (K : ℝ) * ((K : ℝ) * τ) ^ (β - 1) := by
    conv_lhs => rw [show β = 1 + (β - 1) by ring, Real.rpow_add hKτ_pos, Real.rpow_one]
    field_simp [hτ.ne']
  have hB_up : B j ≤ (2 * (K : ℝ) ^ 2 * (d₀ : ℝ) ^ γ / Real.Gamma (1 + β)) * t j ^ (β - 1) :=
    calc B j ≤ ((K : ℝ) * ((2 / τ) * (d₀ : ℝ) ^ γ)) * (((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)) :=
          hB_le_sum.trans (mul_le_mul_of_nonneg_left hP_sum (by positivity))
      _ = (2 * (K : ℝ) * (d₀ : ℝ) ^ γ / Real.Gamma (1 + β)) * (((K : ℝ) * τ) ^ β / τ) := by ring
      _ = (2 * (K : ℝ) ^ 2 * (d₀ : ℝ) ^ γ / Real.Gamma (1 + β)) * ((K : ℝ) * τ) ^ (β - 1) := by
          rw [hKτ_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos htj_pos htj_le (by linarith)) (by positivity)
  exact ⟨hB_nn, hB_up, NumericalAnalysis.l1CaputoDiff_sum_l1CompKernelP hβ1 ht_Ici h2N_lt_j g⟩

/-- Small-`N` (`N < d₀`) stability bound from `smallN_kernel_barrier_exists`. -/
lemma smallN_caputo_bound {τ γ β C₀ : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ1 : 1 ≤ γ) (hC₀ : 0 ≤ C₀) {K d₀ N ℓ n : ℕ} (hK : 1 ≤ K) (hd0 : 1 ≤ d₀) (hN : 1 ≤ N)
    (hNd : N < d₀) (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K) (hn1 : 2 * ℓ * N + 1 ≤ n)
    (hn2 : n ≤ 2 * (ℓ + 1) * N) {g v : ℕ → ℝ}
    (hg_nn : ∀ r ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), 0 ≤ g r)
    (hg_le : ∀ r ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      g r ≤ (K : ℝ) * (symGradedRho τ γ N)⁻¹) (hv0 : v (2 * N) = 0)
    (hv_diff : ∀ p ∈ Finset.Icc 1 ℓ, ∀ j ∈ Finset.Icc (2 * p * N + 1) (min n (2 * (p + 1) * N)),
      NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) v j ≤ C₀ * g j) :
    v n ≤ (2 * (K : ℝ) ^ 2 * (d₀ : ℝ) ^ γ / Real.Gamma (1 + β)) * C₀ *
      symGradedNode τ γ N n ^ (β - 1) := by
  obtain ⟨B, hB0, hB⟩ := smallN_kernel_barrier_exists hτ hβ0 hβ1 hγ1 hK hd0 hN hNd hg_nn hg_le
  have ht_Ici := strictMonoOn_symGradedNode_Ici hτ (by linarith : 0 < γ) hN (2 * N)
  let w : ℕ → ℝ := C₀ • B
  have hle := NumericalAnalysis.le_of_l1CaputoDiff_le hβ0.le hβ1 ht_Ici (by nlinarith : 2 * N ≤ n)
    (by simp [hv0, w, hB0] : v (2 * N) ≤ w (2 * N)) fun j hj ↦ by
      obtain ⟨hp1, hpℓ, hpK, hp_lo, hp_hi, hj_min⟩ := block_of_mem_Icc hN hℓK hn2 hj
      rw [NumericalAnalysis.l1CaputoDiff_smul, smul_eq_mul,
        (hB _ (Finset.mem_Icc.mpr ⟨hp1, hpK⟩) j (Finset.mem_Icc.mpr ⟨hp_lo, hp_hi⟩)).2.2]
      exact hv_diff _ (Finset.mem_Icc.mpr ⟨hp1, hpℓ⟩) j hj_min
  exact (hle.trans (mul_le_mul_of_nonneg_left
    (hB ℓ (Finset.mem_Icc.mpr ⟨hℓ1, hℓK⟩) n (Finset.mem_Icc.mpr ⟨hn1, hn2⟩)).2.1 hC₀)).trans_eq
    (by ring)

end Papers.arxiv_2609_33406
