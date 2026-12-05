module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16735.Approx2DThermodynamics

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic

/-!
# Critical Inverse Temperature and Critical-Locus Asymptotics of the 2D Approximation

Exact critical inverse temperature $\beta_c(J) = \ln(\sqrt{2} + 1)/(2J)$, elliptic-modulus
characterization of the critical locus $\kappa(\eta) = 1$ / $\kappa'(\eta) = 0$, non-divergence and
exact continuity of the zero-field approximate susceptibility $\chi_a^{H=0}$ at $\beta_c(J)$,
existence and uniqueness of the positive critical inverse temperature for every field $H$, and
divergence of $\chi_a$ (for $H \ne 0$) and $C_a$ (for all $H$) along the critical locus
(`arXiv:2607.16735v1`, `manuscript_v6.0.tex`).

## Main declarations

* `Papers.arxiv_2607_16735.betaCrit2D`, `Papers.arxiv_2607_16735.betaCrit2D_def`,
  `Papers.arxiv_2607_16735.betaCrit2D_pos`: exact 2D Ising critical inverse temperature
  $\beta_c(J) = \ln(\sqrt{2} + 1)/(2J)$.
* `Papers.arxiv_2607_16735.sinh_log_sqrt_two_add_one`,
  `Papers.arxiv_2607_16735.kappa2D_eq_one_iff`,
  `Papers.arxiv_2607_16735.kappaPrime2D_crit`: exact hyperbolic identity
  $\sinh(\ln(\sqrt{2} + 1)) = 1$ and characterization of the critical parameter
  $\eta_c = \frac{1}{2}\ln(\sqrt{2} + 1)$.
* `Papers.arxiv_2607_16735.susc2DApproxZeroField_crit`,
  `Papers.arxiv_2607_16735.tendsto_susc2DApproxZeroField_crit`: finite critical value
  $\chi_a^{H=0}(\beta_c(J), J) = \beta_c(J)(1 + \sqrt{2}/2)$ and continuity at $\beta_c(J)$.
* `Papers.arxiv_2607_16735.exists_unique_crit_beta_of_pos`: for every $J > 0$ and
  $H \in \mathbb{R}$, existence and uniqueness of $0 < \beta$ satisfying
  $\cosh(2\beta H) e^{2\beta J} = 1 + \sqrt{2}$.
* `Papers.arxiv_2607_16735.tendsto_susc2DApprox_atTop_of_crit`,
  `Papers.arxiv_2607_16735.tendsto_specHeat2DApprox_atTop_of_crit`: divergences
  $\chi_a(b, J, H) \to +\infty$ (for $H \ne 0$) and $C_a(b, J, H) \to +\infty$ (for all $H$) as
  $b \to \beta$ ($b \ne \beta$) on the critical locus.

## Source correspondence

* `manuscript_v6.0.tex` (`arXiv:2607.16735v1`):
  - Section III.C (`line 369`): non-divergence of $\chi_a^{H=0}$ at $\beta_c$.
  - Section V (`\label{sec:comparison}`, `line 392`): critical value
    $\beta_c J = \ln[\sqrt{2}+1]/2$.
  - Section VI (`lines 415–416`): critical locus $\kappa'(\eta) = 0$, finite-field divergences in
    $\chi_a$ and $C_a$, and smoothness of $\chi_a^{H=0}$ around $\beta_c J$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16735

open Real Filter MeasureTheory intervalIntegral Set
open scoped Topology

/-! ### Critical inverse temperature $\beta_c$ and critical hyperbolic identities -/

/-- Exact 2D Ising critical inverse temperature $\beta_c(J) = \ln(\sqrt{2} + 1) / (2 J)$. -/
noncomputable def betaCrit2D (J : ℝ) : ℝ := Real.log (√2 + 1) / (2 * J)

/-- Definitional unfolding of `betaCrit2D`. -/
theorem betaCrit2D_def (J : ℝ) : betaCrit2D J = Real.log (√2 + 1) / (2 * J) := rfl

/-- Strict positivity of `betaCrit2D J` for ferromagnetic coupling `0 < J`. -/
theorem betaCrit2D_pos {J : ℝ} (hJ : 0 < J) : 0 < betaCrit2D J := by
  rw [betaCrit2D_def]
  exact div_pos (Real.log_pos (by linarith [Real.sqrt_pos.2 two_pos])) (by positivity)

private lemma exp_neg_log_sqrt_two_add_one : Real.exp (-Real.log (√2 + 1)) = √2 - 1 := by
  rw [Real.exp_neg, Real.exp_log (by linarith [Real.sqrt_pos.2 two_pos]), inv_eq_iff_eq_inv]
  exact eq_inv_of_mul_eq_one_left (by nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)])

/-- Exact critical hyperbolic sine value $\sinh(\ln(\sqrt{2} + 1)) = 1$. -/
theorem sinh_log_sqrt_two_add_one : Real.sinh (Real.log (√2 + 1)) = 1 := by
  rw [Real.sinh_eq, Real.exp_log (by linarith [Real.sqrt_pos.2 two_pos]),
    exp_neg_log_sqrt_two_add_one]; ring

private lemma cosh_log_sqrt_two_add_one : Real.cosh (Real.log (√2 + 1)) = √2 := by
  rw [Real.cosh_eq, Real.exp_log (by linarith [Real.sqrt_pos.2 two_pos]),
    exp_neg_log_sqrt_two_add_one]; ring

private lemma coth_log_sqrt_two_add_one : Real.coth (Real.log (√2 + 1)) = √2 := by
  rw [Real.coth_def, cosh_log_sqrt_two_add_one, sinh_log_sqrt_two_add_one, div_one]

/-- Characterization of the critical modulus: `kappa2D η = 1` if and only if
`η = Real.log (√2 + 1) / 2`. -/
theorem kappa2D_eq_one_iff (η : ℝ) : kappa2D η = 1 ↔ η = Real.log (√2 + 1) / 2 := by
  have hc : 0 < Real.cosh (2 * η) ^ 2 := pow_pos (Real.cosh_pos _) 2
  have h1 := one_sub_kappa2D η
  constructor
  · intro hk
    have hdiv : (Real.sinh (2 * η) - 1) ^ 2 / Real.cosh (2 * η) ^ 2 = 0 := by linarith
    have hsq := (div_eq_zero_iff.mp hdiv).resolve_right hc.ne'
    have hsh : Real.sinh (2 * η) = Real.sinh (Real.log (√2 + 1)) := by
      rw [sinh_log_sqrt_two_add_one]; linarith [sq_eq_zero_iff.mp hsq]
    linarith [Real.sinh_injective hsh]
  · rintro rfl
    rw [kappa2D_def, show 2 * (Real.log (√2 + 1) / 2) = Real.log (√2 + 1) by ring,
      sinh_log_sqrt_two_add_one, cosh_log_sqrt_two_add_one, Real.sq_sqrt zero_le_two]; norm_num

/-- Vanishing of the complementary modulus at the critical parameter:
`kappaPrime2D (Real.log (√2 + 1) / 2) = 0`. -/
theorem kappaPrime2D_crit : kappaPrime2D (Real.log (√2 + 1) / 2) = 0 := by
  have hsum := kappa2D_sq_add_kappaPrime2D_sq (Real.log (√2 + 1) / 2)
  rw [(kappa2D_eq_one_iff _).mpr rfl] at hsum
  exact sq_eq_zero_iff.mp (by linarith)

/-! ### Zero-field critical susceptibility continuity and finite-field critical locus -/

private theorem tendsto_kappa2D_nhdsNE_crit :
    Tendsto kappa2D (𝓝[≠] (Real.log (√2 + 1) / 2)) (𝓝[<] 1) := by
  set ηc := Real.log (√2 + 1) / 2
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [(kappa2D_eq_one_iff ηc).mpr rfl] using
      (continuous_kappa2D.tendsto ηc).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact lt_of_le_of_ne (kappa2D_le_one η) fun h1 ↦ hη ((kappa2D_eq_one_iff η).mp h1)

private theorem tendsto_coth_two_mul_crit :
    Tendsto (fun η : ℝ ↦ Real.coth (2 * η)) (𝓝 (Real.log (√2 + 1) / 2)) (𝓝 √2) := by
  have h2 : 2 * (Real.log (√2 + 1) / 2) = Real.log (√2 + 1) := by ring
  have hne : Real.log (√2 + 1) ≠ 0 := (Real.log_pos (by linarith [Real.sqrt_pos.2 two_pos])).ne'
  have hm : Tendsto (fun η : ℝ ↦ 2 * η) (𝓝 (Real.log (√2 + 1) / 2)) (𝓝 (Real.log (√2 + 1))) := by
    simpa [h2] using (by fun_prop : Continuous fun η : ℝ ↦ 2 * η).tendsto (Real.log (√2 + 1) / 2)
  exact ((Real.continuousAt_coth hne).tendsto.comp hm).congr'
    (Eventually.of_forall fun _ ↦ rfl) |>.trans (by rw [coth_log_sqrt_two_add_one])

private theorem tendsto_sqrt_one_sub_sq_mul_legendreK_nhdsLT_one :
    Tendsto (fun k : ℝ ↦ √(1 - k ^ 2) * TauCeti.Real.legendreK k) (𝓝[<] 1) (𝓝 0) := by
  let t : ℝ → ℝ := fun k ↦ √(1 - k ^ 2)
  have ht0 : Tendsto t (𝓝[<] 1) (𝓝 0) := by
    simpa [t] using (by fun_prop : Continuous t).tendsto 1 |>.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun k : ℝ ↦ t k * (TauCeti.Real.legendreK k - Real.log (4 / t k)))
      (𝓝[<] 1) (𝓝 0) := by
    simpa using ht0.mul TauCeti.Real.tendsto_legendreK_sub_log_nhdsLT_one
  have h2 : Tendsto (fun k : ℝ ↦ t k * Real.log 4) (𝓝[<] 1) (𝓝 0) := by
    simpa using ht0.mul_const (Real.log 4)
  have h3 : Tendsto (fun k : ℝ ↦ t k * Real.log (t k)) (𝓝[<] 1) (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_mul_log.tendsto 0).comp ht0
  have hsum : Tendsto
      (fun k : ℝ ↦ t k * (TauCeti.Real.legendreK k - Real.log (4 / t k)) +
        t k * Real.log 4 - t k * Real.log (t k)) (𝓝[<] 1) (𝓝 0) := by
    simpa using (h1.add h2).sub h3
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with k hk
  rw [Real.log_div (by norm_num) (Real.sqrt_pos.2 (by nlinarith [hk.1, hk.2])).ne']; ring

private theorem tendsto_kappaPrime2D_mul_legendreK_crit :
    Tendsto (fun η : ℝ ↦ kappaPrime2D η * TauCeti.Real.legendreK (kappa2D η))
      (𝓝 (Real.log (√2 + 1) / 2)) (𝓝 0) := by
  set ηc := Real.log (√2 + 1) / 2
  have hval : kappaPrime2D ηc * TauCeti.Real.legendreK (kappa2D ηc) = 0 := by
    rw [kappaPrime2D_crit, zero_mul]
  rw [← hval]
  change ContinuousAt (fun η : ℝ ↦ kappaPrime2D η * TauCeti.Real.legendreK (kappa2D η)) ηc
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hval]
  have hnorm : Tendsto (fun η : ℝ ↦ |kappaPrime2D η * TauCeti.Real.legendreK (kappa2D η)|)
      (𝓝[≠] ηc) (𝓝 0) := by
    refine (tendsto_sqrt_one_sub_sq_mul_legendreK_nhdsLT_one.comp
      tendsto_kappa2D_nhdsNE_crit).congr' ?_
    have hpos_ηc : 0 < ηc :=
      div_pos (Real.log_pos (by linarith [Real.sqrt_pos.2 two_pos])) two_pos
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hpos_ηc), self_mem_nhdsWithin] with η hpos hne
    have hκ0 : 0 < kappa2D η := kappa2D_pos_of_pos hpos
    have hκ1 : kappa2D η < 1 :=
      lt_of_le_of_ne (kappa2D_le_one η) fun h1 ↦ hne ((kappa2D_eq_one_iff η).mp h1)
    have hKpos : 0 < TauCeti.Real.legendreK (kappa2D η) :=
      TauCeti.Real.legendreK_pos (by nlinarith)
    have habs_kp : √(1 - kappa2D η ^ 2) = |kappaPrime2D η| := by
      rw [show 1 - kappa2D η ^ 2 = kappaPrime2D η ^ 2 by
        linarith [kappa2D_sq_add_kappaPrime2D_sq η], Real.sqrt_sq_eq_abs]
    simp only [Function.comp_apply, habs_kp, abs_mul, abs_of_pos hKpos]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hnorm)

/-- Exact value of the zero-field approximate susceptibility at $\beta = \beta_c(J)$:
$\chi_a^{H=0}(\beta_c(J), J) = \beta_c(J)\left(1 + \frac{\sqrt{2}}{2}\right)$. -/
theorem susc2DApproxZeroField_crit {J : ℝ} (hJ : 0 < J) :
    susc2DApproxZeroField (betaCrit2D J) J = betaCrit2D J * (1 + √2 / 2) := by
  have hprod : betaCrit2D J * J = Real.log (√2 + 1) / 2 := by
    rw [betaCrit2D_def]; field_simp [hJ.ne']
  rw [susc2DApproxZeroField_def, show 2 * betaCrit2D J * J = Real.log (√2 + 1) by linarith,
    hprod, coth_log_sqrt_two_add_one, kappaPrime2D_crit]; ring

/-- Non-divergence and exact finite limit of the zero-field approximate susceptibility at the
critical inverse temperature: as $\beta \to \beta_c(J)$,
$\chi_a^{H=0}(\beta, J) \to \beta_c(J)(1 + \sqrt{2}/2)$. -/
theorem tendsto_susc2DApproxZeroField_crit {J : ℝ} (hJ : 0 < J) :
    Tendsto (fun β : ℝ ↦ susc2DApproxZeroField β J)
      (𝓝 (betaCrit2D J)) (𝓝 (betaCrit2D J * (1 + √2 / 2))) := by
  have hprod : betaCrit2D J * J = Real.log (√2 + 1) / 2 := by
    rw [betaCrit2D_def]; field_simp [hJ.ne']
  have hmul : Tendsto (fun β : ℝ ↦ β * J) (𝓝 (betaCrit2D J)) (𝓝 (Real.log (√2 + 1) / 2)) := by
    simpa [hprod] using (by fun_prop : Continuous fun β : ℝ ↦ β * J).tendsto (betaCrit2D J)
  have hcoth : Tendsto (fun β : ℝ ↦ Real.coth (2 * β * J)) (𝓝 (betaCrit2D J)) (𝓝 √2) :=
    (tendsto_coth_two_mul_crit.comp hmul).congr fun _ ↦ by simp [mul_assoc]
  have hkpK : Tendsto (fun β : ℝ ↦ kappaPrime2D (β * J) * TauCeti.Real.legendreK (kappa2D (β * J)))
      (𝓝 (betaCrit2D J)) (𝓝 0) :=
    (tendsto_kappaPrime2D_mul_legendreK_crit.comp hmul).congr fun _ ↦ rfl
  have hfull := tendsto_id.mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add ((hcoth.const_mul (1 / 2 : ℝ)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add (hkpK.const_mul (2 / π)))))
  exact (hfull.congr fun β ↦ by simp only [susc2DApproxZeroField_def, id_eq]; ring).trans
    (by rw [show betaCrit2D J * (1 + 1 / 2 * √2 * (1 + 2 / π * 0)) =
      betaCrit2D J * (1 + √2 / 2) by ring])

private lemma mul_tanh_two_mul_nonneg {b : ℝ} (hb : 0 ≤ b) (H : ℝ) :
    0 ≤ H * Real.tanh (2 * b * H) := by
  rcases lt_trichotomy H 0 with hlt | rfl | hgt
  · rcases eq_or_lt_of_le hb with rfl | hbpos
    · simp
    · exact mul_nonneg_of_nonpos_of_nonpos hlt.le
        (Real.tanh_neg_iff.mpr (mul_neg_of_pos_of_neg (by positivity) hlt)).le
  · simp
  · exact mul_nonneg hgt.le (Real.tanh_nonneg (by positivity))

/-- For every ferromagnetic coupling `0 < J` and every external field `H : ℝ`, there exists a
unique positive critical inverse temperature `0 < β` solving
`Real.cosh (2 * β * H) * Real.exp (2 * β * J) = 1 + √2`. -/
theorem exists_unique_crit_beta_of_pos {J : ℝ} (hJ : 0 < J) (H : ℝ) :
    ∃! β : ℝ, 0 < β ∧ Real.cosh (2 * β * H) * Real.exp (2 * β * J) = 1 + √2 := by
  have hmono : StrictMonoOn (fun b : ℝ ↦ eta2D b J H) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_eta2D_beta J H).continuousOn
      fun b hb ↦ ?_
    rw [interior_Ici] at hb
    rw [(hasDerivAt_eta2D_beta b J H).deriv, detaDBeta_def]
    linarith [mul_tanh_two_mul_nonneg (le_of_lt hb) H]
  have hiff : ∀ b : ℝ, Real.cosh (2 * b * H) * Real.exp (2 * b * J) = 1 + √2 ↔
      eta2D b J H = Real.log (√2 + 1) / 2 := fun b ↦ by
    have hp1 : 0 < Real.cosh (2 * b * H) * Real.exp (2 * b * J) := by positivity
    have hp2 : 0 < √2 + 1 := by linarith [Real.sqrt_pos.2 two_pos]
    rw [eta2D_def, add_comm 1 √2]
    exact ⟨fun heq ↦ by rw [heq]; ring, fun heq ↦ Real.log_injOn_pos hp1 hp2 (by linarith)⟩
  let βc := betaCrit2D J
  have hβc_pos : 0 < βc := betaCrit2D_pos hJ
  have h0 : eta2D 0 J H = 0 := eta2D_zero_beta J H
  have htop : Real.log (√2 + 1) / 2 ≤ eta2D βc J H := by
    have hprod : βc * J = Real.log (√2 + 1) / 2 := by
      dsimp [βc]; rw [betaCrit2D_def]; field_simp [hJ.ne']
    rw [eta2D_eq_add_half_log_cosh]
    linarith [Real.log_nonneg (Real.one_le_cosh (2 * βc * H))]
  have htarget_pos : 0 < Real.log (√2 + 1) / 2 :=
    div_pos (Real.log_pos (by linarith [Real.sqrt_pos.2 two_pos])) two_pos
  obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc hβc_pos.le
    (continuous_eta2D_beta J H).continuousOn ⟨by linarith [h0], htop⟩
  have hβ_pos : 0 < β := lt_of_le_of_ne hβ_mem.1 fun hzero ↦ by
    have hval : eta2D β J H = 0 := by rw [← hzero, h0]
    linarith
  exact ⟨β, ⟨hβ_pos, (hiff β).mpr hβ_eq⟩, fun b ⟨hb_pos, hb_eq⟩ ↦
    hmono.injOn hb_pos.le hβ_pos.le (((hiff b).mp hb_eq).trans hβ_eq.symm)⟩

/-! ### Critical-locus divergences of susceptibility and specific heat -/

private theorem tendsto_onsagerKernelB_atTop_crit :
    Tendsto onsagerKernelB (𝓝[≠] (Real.log (√2 + 1) / 2)) atTop := by
  set ηc := Real.log (√2 + 1) / 2
  have hK_top : Tendsto (fun η : ℝ ↦ 2 * TauCeti.Real.legendreK (kappa2D η)) (𝓝[≠] ηc) atTop :=
    (TauCeti.Real.tendsto_legendreK_nhdsLT_one.comp
      tendsto_kappa2D_nhdsNE_crit).const_mul_atTop' two_pos
  have hEc : Tendsto (fun η : ℝ ↦ TauCeti.Real.legendreEc (kappa2D η)) (𝓝[≠] ηc) (𝓝 1) := by
    simpa [Function.comp_def, (kappa2D_eq_one_iff ηc).mpr rfl] using
      ((TauCeti.Real.continuous_legendreEc.comp continuous_kappa2D).tendsto ηc).mono_left
        nhdsWithin_le_nhds
  have hkp : Tendsto kappaPrime2D (𝓝[≠] ηc) (𝓝 0) := by
    simpa [ηc, kappaPrime2D_crit] using
      (continuous_kappaPrime2D.tendsto ηc).mono_left nhdsWithin_le_nhds
  have hkpK : Tendsto (fun η : ℝ ↦ kappaPrime2D η * TauCeti.Real.legendreK (kappa2D η))
      (𝓝[≠] ηc) (𝓝 0) :=
    tendsto_kappaPrime2D_mul_legendreK_crit.mono_left nhdsWithin_le_nhds
  have hrest : Tendsto
      (fun η : ℝ ↦ -(2 * TauCeti.Real.legendreEc (kappa2D η)) -
        (1 - kappaPrime2D η) * (π / 2 + kappaPrime2D η * TauCeti.Real.legendreK (kappa2D η)))
      (𝓝[≠] ηc) (𝓝 (-(2 * 1) - (1 - 0) * (π / 2 + 0))) :=
    ((hEc.const_mul 2).neg).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hkp).mul
        ((tendsto_const_nhds (x := π / 2)).add hkpK))
  exact (hK_top.atTop_add hrest).congr fun η ↦ by simp only [onsagerKernelB_def]; ring

private theorem tendsto_onsagerKernelA_crit :
    Tendsto onsagerKernelA (𝓝 (Real.log (√2 + 1) / 2)) (𝓝 √2) := by
  have h := tendsto_coth_two_mul_crit.mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_kappaPrime2D_mul_legendreK_crit.const_mul (2 / π)))
  exact (h.congr fun η ↦ by simp only [onsagerKernelA_def]; ring).trans (by norm_num)

private theorem tendsto_eta2D_nhdsNE_crit {β J H : ℝ}
    (hβ : 0 < β) (hJ : 0 < J)
    (hcrit : Real.cosh (2 * β * H) * Real.exp (2 * β * J) = 1 + √2) :
    Tendsto (fun b : ℝ ↦ eta2D b J H) (𝓝[≠] β) (𝓝[≠] (Real.log (√2 + 1) / 2)) := by
  have hηβ : eta2D β J H = Real.log (√2 + 1) / 2 := by
    rw [eta2D_def, hcrit, add_comm 1 √2]; ring
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [hηβ] using ((continuous_eta2D_beta J H).tendsto β).mono_left nhdsWithin_le_nhds
  · obtain ⟨β₀, -, huniq⟩ := exists_unique_crit_beta_of_pos hJ H
    have hβ_eq : β = β₀ := huniq β ⟨hβ, hcrit⟩
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hβ), self_mem_nhdsWithin] with b hb_pos hb_ne
    intro h_eq
    rw [Set.mem_singleton_iff, eta2D_def, add_comm √2 1] at h_eq
    have hp1 : 0 < Real.cosh (2 * b * H) * Real.exp (2 * b * J) := by positivity
    have hp2 : 0 < 1 + √2 := by linarith [Real.sqrt_pos.2 two_pos]
    have hb_crit : Real.cosh (2 * b * H) * Real.exp (2 * b * J) = 1 + √2 :=
      Real.log_injOn_pos hp1 hp2 (by linarith)
    exact hb_ne ((huniq b ⟨hb_pos, hb_crit⟩).trans hβ_eq.symm)

/-- Divergence of the nonzero-field approximate susceptibility along the critical locus: for
`0 < β`, `0 < J`, `H ≠ 0`, and `Real.cosh (2 * β * H) * Real.exp (2 * β * J) = 1 + √2`,
`susc2DApprox b J H → +∞` as `b → β` (`b ≠ β`, from either high- or low-temperature side). -/
theorem tendsto_susc2DApprox_atTop_of_crit {β J H : ℝ}
    (hβ : 0 < β) (hJ : 0 < J) (hH : H ≠ 0)
    (hcrit : Real.cosh (2 * β * H) * Real.exp (2 * β * J) = 1 + √2) :
    Tendsto (fun b : ℝ ↦ susc2DApprox b J H) (𝓝[≠] β) atTop := by
  have hη_ne := tendsto_eta2D_nhdsNE_crit hβ hJ hcrit
  have hη := hη_ne.mono_right nhdsWithin_le_nhds
  have hB_top : Tendsto (fun b : ℝ ↦ onsagerKernelB (eta2D b J H)) (𝓝[≠] β) atTop :=
    (tendsto_onsagerKernelB_atTop_crit.comp hη_ne).congr fun _ ↦ rfl
  have hA_fin : Tendsto (fun b : ℝ ↦ onsagerKernelA (eta2D b J H)) (𝓝[≠] β) (𝓝 √2) :=
    (tendsto_onsagerKernelA_crit.comp hη).congr fun _ ↦ rfl
  have ht1 : Tendsto
      (fun b : ℝ ↦ (b / Real.cosh (2 * (b * H)) ^ 2) *
        (1 + (1 / 2 : ℝ) * onsagerKernelA (eta2D b J H)))
      (𝓝[≠] β)
      (𝓝 ((β / Real.cosh (2 * (β * H)) ^ 2) * (1 + (1 / 2 : ℝ) * √2))) := by
    have hc : Continuous fun b : ℝ ↦ b / Real.cosh (2 * (b * H)) ^ 2 :=
      continuous_id.div (by fun_prop) fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne'
    exact (hc.tendsto β |>.mono_left nhdsWithin_le_nhds).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add (hA_fin.const_mul (1 / 2 : ℝ)))
  have hcoth2 : Tendsto (fun b : ℝ ↦ Real.coth (2 * eta2D b J H) ^ 2) (𝓝[≠] β) (𝓝 (√2 ^ 2)) :=
    ((tendsto_coth_two_mul_crit.pow 2).comp hη).congr fun _ ↦ rfl
  have hpref : Tendsto
      (fun b : ℝ ↦ (b / (2 * π)) * Real.tanh (2 * (b * H)) ^ 2 * Real.coth (2 * eta2D b J H) ^ 2)
      (𝓝[≠] β)
      (𝓝 ((β / (2 * π)) * Real.tanh (2 * (β * H)) ^ 2 * √2 ^ 2)) :=
    ((by fun_prop : Continuous fun b : ℝ ↦ (b / (2 * π)) * Real.tanh (2 * (b * H)) ^ 2).tendsto β
      |>.mono_left nhdsWithin_le_nhds).mul hcoth2
  have hpref_pos : 0 < (β / (2 * π)) * Real.tanh (2 * (β * H)) ^ 2 * √2 ^ 2 := by
    have ht_ne : Real.tanh (2 * (β * H)) ≠ 0 := fun h0 ↦
      mul_ne_zero two_ne_zero (mul_ne_zero hβ.ne' hH)
        (Real.tanh_strictMono.injective (by simpa using h0))
    have h2pos : 0 < √2 ^ 2 := by rw [Real.sq_sqrt zero_le_two]; positivity
    exact mul_pos (mul_pos (div_pos hβ (by positivity)) (sq_pos_of_ne_zero ht_ne)) h2pos
  refine (ht1.add_atTop (Tendsto.pos_mul_atTop hpref_pos hpref hB_top)).congr fun b ↦ ?_
  simp only [susc2DApprox_def, onsagerKernelA_def, onsagerKernelB_def, mul_assoc]

/-- Divergence of the approximate specific heat along the critical locus: for `0 < β`, `0 < J`,
and any field `H : ℝ` (both $H = 0$ and $H \ne 0$) satisfying
`Real.cosh (2 * β * H) * Real.exp (2 * β * J) = 1 + √2`, `specHeat2DApprox b J H → +∞` as
`b → β` (`b ≠ β`). -/
theorem tendsto_specHeat2DApprox_atTop_of_crit {β J H : ℝ}
    (hβ : 0 < β) (hJ : 0 < J)
    (hcrit : Real.cosh (2 * β * H) * Real.exp (2 * β * J) = 1 + √2) :
    Tendsto (fun b : ℝ ↦ specHeat2DApprox b J H) (𝓝[≠] β) atTop := by
  have hη_ne := tendsto_eta2D_nhdsNE_crit hβ hJ hcrit
  have hη := hη_ne.mono_right nhdsWithin_le_nhds
  have hB_top : Tendsto (fun b : ℝ ↦ onsagerKernelB (eta2D b J H)) (𝓝[≠] β) atTop :=
    (tendsto_onsagerKernelB_atTop_crit.comp hη_ne).congr fun _ ↦ rfl
  have hA_fin : Tendsto (fun b : ℝ ↦ onsagerKernelA (eta2D b J H)) (𝓝[≠] β) (𝓝 √2) :=
    (tendsto_onsagerKernelA_crit.comp hη).congr fun _ ↦ rfl
  have hcoth2 : Tendsto (fun b : ℝ ↦ Real.coth (2 * eta2D b J H) ^ 2) (𝓝[≠] β) (𝓝 (√2 ^ 2)) :=
    ((tendsto_coth_two_mul_crit.pow 2).comp hη).congr fun _ ↦ rfl
  let P : ℝ → ℝ := fun b ↦
    ((2 / π) * b ^ 2 * detaDBeta b J H ^ 2 -
      (3 / (2 * π)) * b * (b * H) * Real.tanh (2 * (b * H)) * detaDBeta b J H) *
      Real.coth (2 * eta2D b J H) ^ 2
  have hP : Tendsto P (𝓝[≠] β)
      (𝓝 (((2 / π) * β ^ 2 * detaDBeta β J H ^ 2 -
        (3 / (2 * π)) * β * (β * H) * Real.tanh (2 * (β * H)) * detaDBeta β J H) * √2 ^ 2)) := by
    have hd := continuous_detaDBeta_beta J H
    have hc : Continuous fun b : ℝ ↦
        (2 / π) * b ^ 2 * detaDBeta b J H ^ 2 -
          (3 / (2 * π)) * b * (b * H) * Real.tanh (2 * (b * H)) * detaDBeta b J H := by fun_prop
    exact (hc.tendsto β |>.mono_left nhdsWithin_le_nhds).mul hcoth2
  have hP_pos : 0 < ((2 / π) * β ^ 2 * detaDBeta β J H ^ 2 -
      (3 / (2 * π)) * β * (β * H) * Real.tanh (2 * (β * H)) * detaDBeta β J H) * √2 ^ 2 := by
    have hHtanh : 0 ≤ H * Real.tanh (2 * β * H) := mul_tanh_two_mul_nonneg hβ.le H
    have hd1 : 0 < detaDBeta β J H := by rw [detaDBeta_def]; linarith
    have hd2 : 0 < J + (1 / 4) * (H * Real.tanh (2 * β * H)) := by linarith
    have hfac : (2 / π) * β ^ 2 * detaDBeta β J H ^ 2 -
        (3 / (2 * π)) * β * (β * H) * Real.tanh (2 * (β * H)) * detaDBeta β J H =
        (2 / π) * β ^ 2 * detaDBeta β J H * (J + (1 / 4) * (H * Real.tanh (2 * β * H))) := by
      simp only [detaDBeta_def, mul_assoc]; ring
    rw [hfac]
    have h2pos : 0 < √2 ^ 2 := by rw [Real.sq_sqrt zero_le_two]; positivity
    have hpi_pos : 0 < 2 / π := div_pos two_pos Real.pi_pos
    positivity
  have ht3 : Tendsto
      (fun b : ℝ ↦ ((b * H) ^ 2 / Real.cosh (2 * (b * H)) ^ 2) *
        (1 + (1 / 2 : ℝ) * onsagerKernelA (eta2D b J H)))
      (𝓝[≠] β)
      (𝓝 (((β * H) ^ 2 / Real.cosh (2 * (β * H)) ^ 2) * (1 + (1 / 2 : ℝ) * √2))) := by
    have hc : Continuous fun b : ℝ ↦ (b * H) ^ 2 / Real.cosh (2 * (b * H)) ^ 2 :=
      (by fun_prop : Continuous fun b : ℝ ↦ (b * H) ^ 2).div (by fun_prop)
        fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne'
    exact (hc.tendsto β |>.mono_left nhdsWithin_le_nhds).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add (hA_fin.const_mul (1 / 2 : ℝ)))
  refine ((Tendsto.pos_mul_atTop hP_pos hP hB_top).atTop_add ht3).congr fun b ↦ ?_
  simp only [P, specHeat2DApprox_def, onsagerKernelA_def, onsagerKernelB_def]
  ring

end Papers.arxiv_2607_16735
