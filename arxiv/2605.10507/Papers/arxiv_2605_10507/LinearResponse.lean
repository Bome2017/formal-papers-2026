module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.LinearResponse.Core
public import Papers.arxiv_2605_10507.LinearResponse.STF
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Probability.HypoellipticDiffusion.StationaryLangevin
public import PaperLib.Probability.HypoellipticDiffusion.FokkerPlanckAdjoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonequilibrium Linear Response, Green–Kubo Formulas, and Transport Coefficients (§3)

This module formalizes Section 3 (`\label{sec:transport_coefficients}`, L537–957) of
`arXiv:2605.10507`:
1. Nonequilibrium perturbations $\mathcal{L}_\eta = \mathcal{L}_0 + \eta \widetilde{\mathcal{L}}$
   (Table 1), linear response $\alpha = \lim_{\eta \to 0} \eta^{-1} \mathbb{E}_{\pi_\eta}[R]$,
   and empirical NEMD regression derivatives.
2. Rigorous derivation of all four conjugate responses $S = \widetilde{\mathcal{L}}^\star 1$
   (Table 2) by Lebesgue and Gaussian integration by parts against `canonicalPositionMeasure` and
   `canonicalPhaseMeasure`, plus $\int S\,\mathrm{d}\pi = 0$.
3. Steady-state perturbative expansion, Green–Kubo semigroup-resolvent representation on
   $L_0^2(\pi)$, and the iterated weak-expansion identity with alternating $(-1)^j$ signs.
4. Mobility and Einstein relation, sinusoidal transverse force (STF) shear viscosity via Fourier
   integration by parts, and atom-chain thermal transport with microscopic bulk energy continuity,
   stationary current constancy (connected to `ProbabilityTheory.BoundaryLangevinDiffusion`),
   and boundary conjugate flux.

## Source correspondence & errata

* §3.1–3.2 (exported via `LinearResponse.Core`, L543–798): nonequilibrium perturbations,
  Table 2 conjugates and IBP duality, `linearResponse_of_density_expansion`,
  `greenKubo_semigroup_eq_resolvent`, `weakExpansion_one_step`, `weakExpansion_iterated`.
* §3.3 (mobility, atom-chain thermal transport here; STF shear viscosity exported via
  `LinearResponse.STF`, L801–956): mobility and Einstein relation, STF shear viscosity, and
  atom-chain thermal transport.
* **Errata**: Equations (L789), (L794), and (L796) omit the alternating sign `(-1)^j` / `(-1)^k`
  and (L796) prints operator power `k + 1` in the remainder instead of `k`
  (`weakExpansion_one_step`, `weakExpansion_iterated`). Equation (L902) sums over `i = 1..n+1`
  instead of `i = 1..n` (`chainSymplecticGen`). Equation (L948) writes `\kappa_n = \int_0^\infty
  \mathbb{E}_\mu[J_n(t) S(0)]` omitting `1/2` from `\Delta T = 2\eta` in (L908)/(L942)
  (`thermalConductivity_eq_half_linearResponse`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff NNReal ENNReal InnerProductSpace Topology Interval

namespace Papers.arxiv_2605_10507


section MobilityAndEinstein

/-- Particle velocity flux observable $R(q, p) = m^{-1} F^\top p$ (L811). -/
noncomputable def mobilityObservable {d : ℕ} (m : ℝ) (F _q p : Fin d → ℝ) : ℝ :=
  m⁻¹ * ∑ i : Fin d, F i * p i

@[simp, grind =] lemma mobilityObservable_apply {d : ℕ} (m : ℝ) (F q p : Fin d → ℝ) :
    mobilityObservable m F q p = m⁻¹ * ∑ i : Fin d, F i * p i := rfl

/-- Conjugate response $S(q, p) = m^{-1} \beta F^\top p$ for constant forcing $F$ (L815). -/
noncomputable def mobilityConj {d : ℕ} (β m : ℝ) (F _q p : Fin d → ℝ) : ℝ :=
  β * m⁻¹ * ∑ i : Fin d, F i * p i

@[simp, grind =] lemma mobilityConj_apply {d : ℕ} (β m : ℝ) (F q p : Fin d → ℝ) :
    mobilityConj β m F q p = β * m⁻¹ * ∑ i : Fin d, F i * p i := rfl

theorem underdampedForceConj_const_diag {d : ℕ} (β m : ℝ) (F q p : Fin d → ℝ) :
    underdampedForceConj β (fun _ ↦ m) (fun _ ↦ F) q p = mobilityConj β m F q p := by
  rw [underdampedForceConj_apply, mobilityConj_apply]
  have heq : ∑ i : Fin d, F i * (p i / m) = m⁻¹ * ∑ i : Fin d, F i * p i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq, mul_assoc]

/-- Green–Kubo mobility $\alpha_F = \beta F^\top \mathfrak{C} F$ (L819). -/
noncomputable def mobilityGK {d : ℕ} (β : ℝ) (C : Matrix (Fin d) (Fin d) ℝ) (F : Fin d → ℝ) : ℝ :=
  β * ∑ i : Fin d, ∑ j : Fin d, F i * C i j * F j

@[simp, grind =] lemma mobilityGK_apply {d : ℕ} (β : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (F : Fin d → ℝ) :
    mobilityGK β C F = β * ∑ i : Fin d, ∑ j : Fin d, F i * C i j * F j := rfl

/-- Self-diffusion coefficient $\mathfrak{D} = \frac{1}{d} \mathrm{Tr}\,\mathfrak{C}$ (L833). -/
noncomputable def einsteinDiffCoeff {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d, C i i

@[simp, grind =] lemma einsteinDiffCoeff_apply {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) :
    einsteinDiffCoeff C = (d : ℝ)⁻¹ * ∑ i : Fin d, C i i := rfl

theorem mobilityGK_eq_integral_corr {d : ℕ} (β m : ℝ) (F : Fin d → ℝ)
    (corr : Fin d → Fin d → ℝ → ℝ)
    (hcorr : ∀ i j : Fin d, IntegrableOn (corr i j) (Set.Ioi 0)) :
    let C : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ m⁻¹ ^ 2 * ∫ t in Set.Ioi 0, corr i j t
    β * ∫ t in Set.Ioi (0 : ℝ), ∑ i : Fin d, ∑ j : Fin d, (m⁻¹ * F i) * (m⁻¹ * F j) * corr i j t =
      mobilityGK β C F := by
  intro C
  have hint_term : ∀ i j : Fin d, Integrable (fun t : ℝ ↦ (m⁻¹ * F i) * (m⁻¹ * F j) * corr i j t)
      (volume.restrict (Set.Ioi 0)) := fun i j ↦ (hcorr i j).integrable.const_mul _
  have hint_inner : ∀ i : Fin d,
      Integrable (fun t : ℝ ↦ ∑ j : Fin d, (m⁻¹ * F i) * (m⁻¹ * F j) * corr i j t)
        (volume.restrict (Set.Ioi 0)) := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_term i j
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_inner i]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint_term _ j, integral_const_mul,
    mobilityGK_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [C, Matrix.of_apply]; ring

theorem einsteinDiffCoeff_scalar {d : ℕ} (hd : 0 < d) (c : ℝ) :
    einsteinDiffCoeff (c • (1 : Matrix (Fin d) (Fin d) ℝ)) = c := by
  rw [einsteinDiffCoeff_apply]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp [Matrix.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hd_ne]

/-- **Einstein relation** $\alpha_F = \beta \mathfrak{D}$ (L833–835) for $\mathfrak{C} = c I_d$
and $|F| = 1$. -/
theorem mobilityGK_scalar_eq_beta_einsteinDiffCoeff {d : ℕ} (hd : 0 < d) (β c : ℝ)
    {F : Fin d → ℝ} (hF : ∑ i : Fin d, F i ^ 2 = 1) :
    mobilityGK β (c • (1 : Matrix (Fin d) (Fin d) ℝ)) F =
      β * einsteinDiffCoeff (c • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [einsteinDiffCoeff_scalar hd c, mobilityGK_apply]
  have hsum : ∑ i : Fin d, ∑ j : Fin d, F i * (c • (1 : Matrix (Fin d) (Fin d) ℝ)) i j * F j =
      c * ∑ i : Fin d, F i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : ∑ j : Fin d, F i * (c • (1 : Matrix (Fin d) (Fin d) ℝ)) i j * F j =
        ∑ j : Fin d, if i = j then F i * c * F i else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [Matrix.smul_apply]
      · simp [Matrix.smul_apply, hij]
    rw [hrow, Finset.sum_ite_eq]; simp; ring
  rw [hsum, hF, mul_one]

/-- Unperiodized displacement representation $Q_t - Q_0 = \int_0^t m^{-1} p_s\,\mathrm{d}s$
(L825). -/
theorem unperiodizedDisplacement_eq_integral {d : ℕ} (m : ℝ) {Q p : ℝ → Fin d → ℝ}
    (hp : Continuous p) (t : ℝ)
    (hderiv : ∀ s ∈ [[(0 : ℝ), t]], HasDerivAt Q (m⁻¹ • p s) s) :
    Q t - Q 0 = ∫ s in (0 : ℝ)..t, m⁻¹ • p s :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const (y := m⁻¹)).smul hp).intervalIntegrable 0 t)).symm

private lemma integral_Ioi_intervalIntegral_cesaro {F : ℝ → ℝ} {L : ℝ}
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_lim : Tendsto F atTop (𝓝 L)) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, F s) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hF_lim) (ε / 4) (by linarith)
  let M : ℝ := max M₀ 1
  have hM_ge : M₀ ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsub_int0M : IntervalIntegrable (fun s ↦ F s - L) volume 0 M :=
    ((hF_cont.mono Set.Icc_subset_Ici_self).sub
      (continuousOn_const (c := L))).intervalIntegrable_of_Icc hM_pos.le
  let K : ℝ := ∫ s in (0 : ℝ)..M, |F s - L|
  refine ⟨max M (2 * (K + 1) / ε), fun T hT ↦ ?_⟩
  have hTM : M ≤ T := le_trans (le_max_left _ _) hT
  have hT_pos : 0 < T := lt_of_lt_of_le hM_pos hTM
  have hT_big : 2 * (K + 1) / ε ≤ T := le_trans (le_max_right _ _) hT
  have hF_int0T : IntervalIntegrable F volume 0 T :=
    (hF_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT_pos.le
  have hsub_intMT : IntervalIntegrable (fun s ↦ F s - L) volume M T :=
    ((hF_cont.mono (fun (s : ℝ) (hs : s ∈ Set.Icc M T) ↦ hM_pos.le.trans hs.1)).sub
      (continuousOn_const (c := L))).intervalIntegrable_of_Icc hTM
  have hsplit : (T⁻¹ * ∫ s in (0 : ℝ)..T, F s) - L = T⁻¹ * ∫ s in (0 : ℝ)..T, (F s - L) := by
    have hL : ∫ _ in (0 : ℝ)..T, L = T * L := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [intervalIntegral.integral_sub hF_int0T intervalIntegrable_const, hL]
    field_simp [hT_pos.ne']
  rw [Real.dist_eq, hsplit, abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
  have hadd : ∫ s in (0 : ℝ)..T, (F s - L) =
      (∫ s in (0 : ℝ)..M, (F s - L)) + (∫ s in M..T, (F s - L)) :=
    (intervalIntegral.integral_add_adjacent_intervals hsub_int0M hsub_intMT).symm
  have hb1 : |∫ s in (0 : ℝ)..M, (F s - L)| ≤ K :=
    intervalIntegral.abs_integral_le_integral_abs hM_pos.le
  have hb2 : |∫ s in M..T, (F s - L)| ≤ (T - M) * (ε / 4) := by
    have h1 : |∫ s in M..T, (F s - L)| ≤ ∫ s in M..T, |F s - L| :=
      intervalIntegral.abs_integral_le_integral_abs hTM
    have hcont_abs : ContinuousOn (fun s ↦ |F s - L|) (Set.Icc M T) :=
      ContinuousOn.abs ((hF_cont.mono (fun (s : ℝ) (hs : s ∈ Set.Icc M T) ↦
        hM_pos.le.trans hs.1)).sub (continuousOn_const (c := L)))
    have h2 : ∫ s in M..T, |F s - L| ≤ ∫ _ in M..T, (ε / 4) :=
      intervalIntegral.integral_mono_on hTM (hcont_abs.intervalIntegrable_of_Icc hTM)
        intervalIntegrable_const fun s hs ↦ (hM₀ s (le_trans hM_ge hs.1)).le
    have h3 : ∫ _ in M..T, (ε / 4) = (T - M) * (ε / 4) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    exact h1.trans (h2.trans_eq h3)
  have htri : |∫ s in (0 : ℝ)..T, (F s - L)| ≤ K + (T - M) * (ε / 4) := by
    rw [hadd]; exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
  have hK_bound : T⁻¹ * K < ε / 2 := by
    rw [← div_eq_inv_mul, div_lt_iff₀ hT_pos]
    have h1 : 2 * (K + 1) ≤ T * ε := by rw [div_le_iff₀ hε] at hT_big; linarith
    linarith
  have hTM_bound : T⁻¹ * ((T - M) * (ε / 4)) ≤ ε / 4 := by
    have heq : T⁻¹ * ((T - M) * (ε / 4)) = ((T - M) / T) * (ε / 4) := by ring
    rw [heq]; refine mul_le_of_le_one_left (by linarith) ?_
    rw [div_le_one hT_pos]; linarith
  have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hT_pos.le)
  rw [mul_add] at hmul; linarith

/-- **Einstein relation limit from stationary velocity autocovariance** (L829–833). -/
theorem tendsto_msd_div_two_eq_integral {corr : ℝ → ℝ}
    (hcont : ContinuousOn corr (Set.Ici 0)) (hint : IntegrableOn corr (Set.Ioi 0)) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ *
      ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..T, corr |u - s|)
      atTop (𝓝 (∫ τ in Set.Ioi (0 : ℝ), corr τ)) := by
  let F : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, corr τ
  have hF_lim : Tendsto F atTop (𝓝 (∫ τ in Set.Ioi (0 : ℝ), corr τ)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hF_cont : ContinuousOn F (Set.Ici 0) := by
    intro s hs
    have hs0 : 0 ≤ s := Set.mem_Ici.mp hs
    have hint_s : IntervalIntegrable corr volume 0 (s + 1) :=
      (hcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (by linarith)
    have hc : ContinuousOn F (Set.Icc 0 (s + 1)) := by
      rw [← Set.uIcc_of_le (by linarith)]
      exact intervalIntegral.continuousOn_primitive_interval' hint_s (a := 0)
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
    have hsub : ContinuousWithinAt F (Set.Ici 0 ∩ Set.Iio (s + 1)) s :=
      (hc s ⟨hs0, by linarith⟩).mono fun y hy ↦ ⟨hy.1, hy.2.le⟩
    exact (continuousWithinAt_inter' (nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one s)))).mp hsub
  refine (integral_Ioi_intervalIntegral_cesaro hF_cont hF_lim).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hinner : ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∫ u in (0 : ℝ)..T, corr |u - s| = F s + F (T - s) := fun s hs ↦ by
    have hca : ContinuousOn (fun u ↦ corr |u - s|) (Set.Icc 0 T) :=
      hcont.comp (Continuous.abs (continuous_id.sub continuous_const)).continuousOn
        fun _ _ ↦ abs_nonneg _
    have hint1 : IntervalIntegrable (fun u ↦ corr |u - s|) volume 0 s :=
      (hca.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    have hint2 : IntervalIntegrable (fun u ↦ corr |u - s|) volume s T :=
      (hca.mono (Set.Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hs.2
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hL : ∫ u in (0 : ℝ)..s, corr |u - s| = F s := by
      have hc : ∫ u in (0 : ℝ)..s, corr |u - s| = ∫ u in (0 : ℝ)..s, corr (s - u) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hs.1] at hu
        rw [abs_of_nonpos (sub_nonpos.mpr hu.2), neg_sub]
      rw [hc, intervalIntegral.integral_comp_sub_left corr s, sub_self, sub_zero]
    have hR : ∫ u in s..T, corr |u - s| = F (T - s) := by
      have hc : ∫ u in s..T, corr |u - s| = ∫ u in s..T, corr (u - s) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hs.2] at hu
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
      rw [hc, intervalIntegral.integral_comp_sub_right corr s, sub_self]
    rw [hL, hR]
  have hcongr : ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..T, corr |u - s| =
      ∫ s in (0 : ℝ)..T, (F s + F (T - s)) :=
    intervalIntegral.integral_congr fun s hs ↦ hinner s (Set.uIcc_of_le hT.le ▸ hs)
  have hF_int1 : IntervalIntegrable F volume 0 T :=
    (hF_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
  have hF_int2 : IntervalIntegrable (fun s ↦ F (T - s)) volume 0 T :=
    (hF_cont.comp (continuous_const.sub continuous_id).continuousOn
      fun (s : ℝ) (hs : s ∈ Set.Icc 0 T) ↦ sub_nonneg.mpr hs.2).intervalIntegrable_of_Icc hT.le
  have hsub_eq : ∫ s in (0 : ℝ)..T, F (T - s) = ∫ s in (0 : ℝ)..T, F s := by
    rw [intervalIntegral.integral_comp_sub_left F T, sub_self, sub_zero]
  rw [hcongr, intervalIntegral.integral_add hF_int1 hF_int2, hsub_eq]
  field_simp [hT.ne']; ring

end MobilityAndEinstein

section AtomChainThermalTransport

private lemma coordPartial_const_of_update_eq {ι : Type*} [DecidableEq ι]
    (j : ι) (f : (ι → ℝ) → ℝ) (x : ι → ℝ)
    (h : ∀ t : ℝ, f (Function.update x j t) = f x) : coordPartial j f x = 0 := by
  rw [coordPartial_eq_deriv_update, (funext h : (fun t ↦ f (Function.update x j t)) = fun _ ↦ f x),
    deriv_const]

/-- Microscopic bond energy current $j_{i, i+1}(q, p) = -\frac{p_i + p_{i+1}}{2}
v'(q_{i+1} - q_i)$ (L918). -/
noncomputable def chainEnergyCurrent {N : ℕ} (v : ℝ → ℝ) (q p : Fin N → ℝ)
    (i : Fin (N - 1)) : ℝ :=
  -((p ⟨i.1, by omega⟩ + p ⟨i.1 + 1, by omega⟩) / 2) *
    deriv v (q ⟨i.1 + 1, by omega⟩ - q ⟨i.1, by omega⟩)

@[simp, grind =] lemma chainEnergyCurrent_apply {N : ℕ} (v : ℝ → ℝ) (q p : Fin N → ℝ)
    (i : Fin (N - 1)) :
    chainEnergyCurrent v q p i =
      -((p ⟨i.1, by omega⟩ + p ⟨i.1 + 1, by omega⟩) / 2) *
        deriv v (q ⟨i.1 + 1, by omega⟩ - q ⟨i.1, by omega⟩) := rfl

/-- Total bulk energy current $J_N(q, p) = \sum_{i=1}^{N-1} j_{i, i+1}(q, p)$ (L938). -/
noncomputable def totalChainCurrent (N : ℕ) (v : ℝ → ℝ) (q p : Fin N → ℝ) : ℝ :=
  ∑ i : Fin (N - 1), chainEnergyCurrent v q p i

@[simp, grind =] lemma totalChainCurrent_apply (N : ℕ) (v : ℝ → ℝ) (q p : Fin N → ℝ) :
    totalChainCurrent N v q p = ∑ i : Fin (N - 1), chainEnergyCurrent v q p i := rfl

/-- Hamiltonian Liouville operator $\mathcal{A}$ of an $N$-atom chain (L902, summing over $i = 1,
\dots, N$ rather than $n + 1$). -/
noncomputable def chainSymplecticGen {N : ℕ} (hN : 0 < N) (bc : ChainBoundary)
    (v : ℝ → ℝ) (m : Fin N → ℝ) (φ : (Fin N → ℝ) × (Fin N → ℝ) → ℝ)
    (q p : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N,
    ((p i / m i) * coordPartial i (fun q' ↦ φ (q', p)) q +
      (deriv v (chainPosition hN bc q (i.1 + 2) - q i) -
        deriv v (q i - chainPosition hN bc q i.1)) *
      coordPartial i (fun p' ↦ φ (q, p')) p)

/-- Boundary Ornstein–Uhlenbeck operator $\mathcal{S}_{T_{\mathrm{bath}}, i}$ (L904). -/
noncomputable def chainBoundaryOU {N : ℕ} (i : Fin N) (T_bath : ℝ)
    (φ : (Fin N → ℝ) × (Fin N → ℝ) → ℝ) (q p : Fin N → ℝ) : ℝ :=
  -(p i * coordPartial i (fun p' ↦ φ (q, p')) p) +
    T_bath * coordPartial i (coordPartial i (fun p' ↦ φ (q, p'))) p

/-- Thermal boundary perturbation $\widetilde{\mathcal{L}} = \gamma_L \partial_{p_1}^2 -
\gamma_R \partial_{p_N}^2$ (L910). -/
noncomputable def chainBoundaryPert (γL γR : ℝ) {N : ℕ} (hN : 0 < N)
    (φ : (Fin N → ℝ) × (Fin N → ℝ) → ℝ) (q p : Fin N → ℝ) : ℝ :=
  γL * coordPartial ⟨0, hN⟩ (coordPartial ⟨0, hN⟩ (fun p' ↦ φ (q, p'))) p -
    γR * coordPartial ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
      (coordPartial ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (fun p' ↦ φ (q, p'))) p

/-- Full boundary-driven atom-chain generator (L898). -/
noncomputable def chainFullGen {N : ℕ} (hN : 0 < N) (bc : ChainBoundary) (v : ℝ → ℝ)
    (m : Fin N → ℝ) (γL γR TL TR : ℝ) (φ : (Fin N → ℝ) × (Fin N → ℝ) → ℝ)
    (q p : Fin N → ℝ) : ℝ :=
  chainSymplecticGen hN bc v m φ q p +
    γL * chainBoundaryOU ⟨0, hN⟩ TL φ q p +
    γR * chainBoundaryOU ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ TR φ q p

/-- **Thermal perturbation decomposition** $\mathcal{L} = \mathcal{L}_0 + (\Delta T / 2)
\widetilde{\mathcal{L}}$ for $T_L = T + \Delta T / 2$, $T_R = T - \Delta T / 2$ (L908–910). -/
theorem chainFullGen_eq_decomp {N : ℕ} (hN : 0 < N) (bc : ChainBoundary) (v : ℝ → ℝ)
    (m : Fin N → ℝ) (γL γR T ΔT : ℝ) (φ : (Fin N → ℝ) × (Fin N → ℝ) → ℝ)
    (q p : Fin N → ℝ) :
    chainFullGen hN bc v m γL γR (T + ΔT / 2) (T - ΔT / 2) φ q p =
      chainFullGen hN bc v m γL γR T T φ q p +
        (ΔT / 2) * chainBoundaryPert γL γR hN φ q p := by
  simp only [chainFullGen, chainBoundaryOU, chainBoundaryPert]; ring

/-- **Microscopic bulk energy continuity** $\mathcal{A} e_i = j_{i-1, i} - j_{i, i+1}$ (L914). -/
theorem chainSymplecticGen_chainBulkEnergy_eq {N : ℕ} (hN : 0 < N) (bc : ChainBoundary)
    {v : ℝ → ℝ} (hv : Differentiable ℝ v) (i : Fin N) (hi1 : 1 ≤ i.1) (hi2 : i.1 + 1 < N)
    (q p : Fin N → ℝ) :
    chainSymplecticGen hN bc v (fun _ ↦ 1)
        (fun x ↦ chainBulkEnergy hN bc (fun _ ↦ 1) v x.1 x.2 i) q p =
      chainEnergyCurrent v q p ⟨i.1 - 1, by omega⟩ -
        chainEnergyCurrent v q p ⟨i.1, by omega⟩ := by
  let iPrev : Fin N := ⟨i.1 - 1, by omega⟩
  let iNext : Fin N := ⟨i.1 + 1, by omega⟩
  have hposL : ∀ q' : Fin N → ℝ, chainPosition hN bc q' i.1 = q' iPrev := fun q' ↦
    chainPosition_of_pos_le hN bc q' (by omega) (by omega)
  have hposR : ∀ q' : Fin N → ℝ, chainPosition hN bc q' (i.1 + 2) = q' iNext := fun q' ↦ by
    simpa [Nat.add_sub_cancel, iNext] using
      chainPosition_of_pos_le hN bc q' (i := i.1 + 2) (by omega) (by omega)
  have had_upd : ∀ (k a : Fin N), HasDerivAt (fun t : ℝ ↦ Function.update q k t a)
      (if k = a then 1 else 0) (q k) := fun k a ↦ by
    by_cases hka : k = a
    · subst hka
      have hfn : (fun t : ℝ ↦ Function.update q k t k) = fun t ↦ t := funext fun t ↦ by simp
      rw [hfn]; simp only [↓reduceIte]; exact hasDerivAt_id' (q k)
    · have hne : a ≠ k := fun h ↦ hka h.symm
      have hfn : (fun t : ℝ ↦ Function.update q k t a) = fun _ ↦ q a :=
        funext fun t ↦ Function.update_of_ne hne t q
      rw [hfn]; simpa [hka] using hasDerivAt_const (q k) (q a)
  have hd_q : ∀ k : Fin N,
      coordPartial k (fun q' ↦ chainBulkEnergy hN bc (fun _ ↦ 1) v q' p i) q =
        (if k = iPrev then -(1 / 2 : ℝ) * deriv v (q i - q iPrev) else 0) +
        (if k = i then (1 / 2 : ℝ) * (deriv v (q i - q iPrev) - deriv v (q iNext - q i)) else 0) +
        (if k = iNext then (1 / 2 : ℝ) * deriv v (q iNext - q i) else 0) := fun k ↦ by
    rw [coordPartial_eq_deriv_update]
    have hfun : (fun t : ℝ ↦ chainBulkEnergy hN bc (fun _ ↦ 1) v (Function.update q k t) p i) =
        fun t ↦ (p i) ^ 2 / 2 + (1 / 2 : ℝ) * (v (Function.update q k t i -
          Function.update q k t iPrev) + v (Function.update q k t iNext -
          Function.update q k t i)) := funext fun t ↦ by
      rw [chainBulkEnergy_apply, hposL, hposR]; ring
    rw [hfun]
    have hv1 : HasDerivAt (fun t ↦ v (Function.update q k t i - Function.update q k t iPrev))
        (deriv v (Function.update q k (q k) i - Function.update q k (q k) iPrev) *
          ((if k = i then 1 else 0) - if k = iPrev then 1 else 0)) (q k) :=
      (hv _).hasDerivAt.comp (q k) ((had_upd k i).sub (had_upd k iPrev))
    have hv2 : HasDerivAt (fun t ↦ v (Function.update q k t iNext - Function.update q k t i))
        (deriv v (Function.update q k (q k) iNext - Function.update q k (q k) i) *
          ((if k = iNext then 1 else 0) - if k = i then 1 else 0)) (q k) :=
      (hv _).hasDerivAt.comp (q k) ((had_upd k iNext).sub (had_upd k i))
    have htot := ((hv1.fun_add hv2).const_mul (1 / 2 : ℝ)).const_add ((p i) ^ 2 / 2)
    rw [htot.deriv]; simp only [Function.update_eq_self]
    by_cases hkP : k = iPrev <;> by_cases hki : k = i <;> by_cases hkN : k = iNext
    · exfalso; have h := congrArg Fin.val (hkP.symm.trans hki); simp [iPrev] at h; omega
    · exfalso; have h := congrArg Fin.val (hkP.symm.trans hki); simp [iPrev] at h; omega
    · exfalso; have h := congrArg Fin.val (hkP.symm.trans hkN); simp [iPrev, iNext] at h
    · simp only [eq_true hkP, eq_false hki, eq_false hkN, ↓reduceIte]; ring
    · exfalso; have h := congrArg Fin.val (hki.symm.trans hkN); simp [iNext] at h
    · simp only [eq_false hkP, eq_true hki, eq_false hkN, ↓reduceIte]; ring
    · simp only [eq_false hkP, eq_false hki, eq_true hkN, ↓reduceIte]; ring
    · simp only [eq_false hkP, eq_false hki, eq_false hkN, ↓reduceIte]; ring
  have hd_p : ∀ k : Fin N,
      coordPartial k (fun p' ↦ chainBulkEnergy hN bc (fun _ ↦ 1) v q p' i) p =
        if k = i then p i else 0 := fun k ↦ by
    by_cases hki : k = i
    · subst hki; rw [coordPartial_eq_deriv_update]
      have hfun : (fun t : ℝ ↦ chainBulkEnergy hN bc (fun _ ↦ 1) v q (Function.update p k t) k) =
          fun t ↦ t ^ 2 / 2 + (1 / 2 : ℝ) * (v (q k - chainPosition hN bc q k.1) +
            v (chainPosition hN bc q (k.1 + 2) - q k)) := funext fun t ↦ by
        rw [chainBulkEnergy_apply]; simp
      rw [hfun, ((((hasDerivAt_pow 2 (p k)).div_const 2).add_const _).congr_deriv
        (by ring)).deriv]; simp
    · simpa [hki] using coordPartial_const_of_update_eq k
        (fun p' ↦ chainBulkEnergy hN bc (fun _ ↦ 1) v q p' i) p fun t ↦ by
        rw [chainBulkEnergy_apply, chainBulkEnergy_apply,
          Function.update_of_ne (fun h ↦ hki h.symm)]
  rw [chainSymplecticGen, Finset.sum_add_distrib]
  have hsum_q : ∑ k : Fin N, (p k / 1) *
        coordPartial k (fun q' ↦ chainBulkEnergy hN bc (fun _ ↦ 1) v q' p i) q =
      p iPrev * (-(1 / 2 : ℝ) * deriv v (q i - q iPrev)) +
        p i * ((1 / 2 : ℝ) * (deriv v (q i - q iPrev) - deriv v (q iNext - q i))) +
        p iNext * ((1 / 2 : ℝ) * deriv v (q iNext - q i)) := by
    simp_rw [hd_q, div_one, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq']; simp
  have hsum_p : ∑ k : Fin N,
        (deriv v (chainPosition hN bc q (k.1 + 2) - q k) -
          deriv v (q k - chainPosition hN bc q k.1)) *
        coordPartial k (fun p' ↦ chainBulkEnergy hN bc (fun _ ↦ 1) v q p' i) p =
      (deriv v (q iNext - q i) - deriv v (q i - q iPrev)) * p i := by
    have heq : ∀ k : Fin N,
        (deriv v (chainPosition hN bc q (k.1 + 2) - q k) -
          deriv v (q k - chainPosition hN bc q k.1)) *
          coordPartial k (fun p' ↦ chainBulkEnergy hN bc (fun _ ↦ 1) v q p' i) p =
        if k = i then (deriv v (q iNext - q i) - deriv v (q i - q iPrev)) * p i else 0 := fun k ↦ by
      rw [hd_p k]
      by_cases hki : k = i
      · subst hki; simp [hposL q, hposR q]
      · simp [hki]
    rw [Finset.sum_congr rfl (fun k _ ↦ heq k), Finset.sum_ite_eq']; simp
  rw [hsum_q, hsum_p, chainEnergyCurrent_apply, chainEnergyCurrent_apply]
  have h1 : (⟨(⟨i.1 - 1, by omega⟩ : Fin (N - 1)).1, by omega⟩ : Fin N) = iPrev := rfl
  have h2 : (⟨(⟨i.1 - 1, by omega⟩ : Fin (N - 1)).1 + 1, show (i.1 - 1) + 1 < N by omega⟩ :
      Fin N) = i := by
    ext; change (i.1 - 1) + 1 = i.1; omega
  rw [h1, h2]; ring

/-- For interior atoms ($1 \le i$ and $i + 1 < N$), $\mathcal{L} e_i = j_{i-1, i} - j_{i, i+1}$. -/
theorem chainFullGen_chainBulkEnergy_eq {N : ℕ} (hN : 0 < N) (bc : ChainBoundary)
    {v : ℝ → ℝ} (hv : Differentiable ℝ v) (γL γR TL TR : ℝ)
    (i : Fin N) (hi1 : 1 ≤ i.1) (hi2 : i.1 + 1 < N) (q p : Fin N → ℝ) :
    chainFullGen hN bc v (fun _ ↦ 1) γL γR TL TR
        (fun x ↦ chainBulkEnergy hN bc (fun _ ↦ 1) v x.1 x.2 i) q p =
      chainEnergyCurrent v q p ⟨i.1 - 1, by omega⟩ -
        chainEnergyCurrent v q p ⟨i.1, by omega⟩ := by
  have hbou : ∀ (b : Fin N), b ≠ i → ∀ T_bath,
      chainBoundaryOU b T_bath
        (fun x ↦ chainBulkEnergy hN bc (fun _ ↦ 1) v x.1 x.2 i) q p = 0 := by
    intro b hbi T_bath
    have hcp0 : ∀ p' : Fin N → ℝ,
        coordPartial b (fun z ↦ chainBulkEnergy hN bc (fun _ ↦ 1) v q z i) p' = 0 := fun p' ↦
      coordPartial_const_of_update_eq b _ p' fun t ↦ by
        rw [chainBulkEnergy_apply, chainBulkEnergy_apply,
          Function.update_of_ne (fun h ↦ hbi h.symm)]
    dsimp only [chainBoundaryOU]
    rw [hcp0 p, show coordPartial b (fun z ↦ chainBulkEnergy hN bc (fun _ ↦ 1) v q z i) =
        fun _ ↦ 0 from funext hcp0, coordPartial_const]
    ring
  rw [chainFullGen,
    hbou ⟨0, hN⟩ (by intro h; have := congrArg Fin.val h; simp at this; omega) TL,
    hbou ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
      (by intro h; have := congrArg Fin.val h; simp at this; omega) TR,
    mul_zero, mul_zero, add_zero, add_zero]
  exact chainSymplecticGen_chainBulkEnergy_eq hN bc hv i hi1 hi2 q p

/-- **Stationary current constancy** (L944). -/
theorem integral_chainEnergyCurrent_const_of_stationary {N : ℕ} (hN : 2 ≤ N)
    (bc : ChainBoundary) {v : ℝ → ℝ} (hv : Differentiable ℝ v) (γL γR TL TR : ℝ)
    {μ_ss : Measure ((Fin N → ℝ) × (Fin N → ℝ))}
    (hstat : ∀ i : Fin N, 1 ≤ i.1 → i.1 + 1 < N →
      ∫ x, chainFullGen (by omega) bc v (fun _ ↦ 1) γL γR TL TR
        (fun y ↦ chainBulkEnergy (by omega) bc (fun _ ↦ 1) v y.1 y.2 i) x.1 x.2 ∂μ_ss = 0)
    (hJ_int : ∀ k : Fin (N - 1), Integrable (fun x ↦ chainEnergyCurrent v x.1 x.2 k) μ_ss) :
    (∀ k : Fin (N - 1),
      ∫ x, chainEnergyCurrent v x.1 x.2 k ∂μ_ss =
        ∫ x, chainEnergyCurrent v x.1 x.2 ⟨0, by omega⟩ ∂μ_ss) ∧
      ∫ x, totalChainCurrent N v x.1 x.2 ∂μ_ss =
        ((N - 1 : ℕ) : ℝ) * ∫ x, chainEnergyCurrent v x.1 x.2 ⟨0, by omega⟩ ∂μ_ss := by
  have hconst : ∀ k : Fin (N - 1),
      ∫ x, chainEnergyCurrent v x.1 x.2 k ∂μ_ss =
        ∫ x, chainEnergyCurrent v x.1 x.2 ⟨0, by omega⟩ ∂μ_ss := by
    intro k; rcases k with ⟨m, hm⟩
    induction m with
    | zero => rfl
    | succ r ih =>
      let i : Fin N := ⟨r + 1, by omega⟩
      have hs := hstat i (by simp [i]) (by simp [i]; omega)
      have heq : (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
          chainFullGen (by omega) bc v (fun _ ↦ 1) γL γR TL TR
            (fun y ↦ chainBulkEnergy (by omega) bc (fun _ ↦ 1) v y.1 y.2 i) x.1 x.2) =
          fun x ↦ chainEnergyCurrent v x.1 x.2 ⟨r, by omega⟩ -
            chainEnergyCurrent v x.1 x.2 ⟨r + 1, hm⟩ := funext fun x ↦
        chainFullGen_chainBulkEnergy_eq (by omega) bc hv γL γR TL TR i
          (Nat.le_add_left 1 r) (by dsimp only [i]; omega) x.1 x.2
      rw [heq, integral_sub (hJ_int ⟨r, by omega⟩) (hJ_int ⟨r + 1, hm⟩), sub_eq_zero] at hs
      exact hs.symm.trans (ih (by omega))
  refine ⟨hconst, ?_⟩
  simp_rw [totalChainCurrent_apply]; rw [integral_finsetSum Finset.univ fun k _ ↦ hJ_int k]
  simp_rw [hconst]; simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- $N$-atom harmonic chain (`2 ≤ N`) in momentum-stretch coordinates
`Fin N ⊕ Fin (N - 1) → ℝ` as a `ProbabilityTheory.BoundaryLangevinDiffusion`. -/
noncomputable def harmonicChainLangevin {N : ℕ} (hN : 2 ≤ N)
    (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus] (γB : ℝ) (hγB : 0 < γB) :
    BoundaryLangevinDiffusion (Fin N ⊕ Fin (N - 1)) Empty where
  A₀ x := Sum.elim
    (fun i : Fin N ↦
      (if hR : i.1 < N - 1 then x (Sum.inr ⟨i.1, hR⟩) else 0) -
        (if hL : 0 < i.1 then x (Sum.inr ⟨i.1 - 1, by omega⟩) else 0))
    (fun k : Fin (N - 1) ↦ x (Sum.inl ⟨k.1 + 1, by omega⟩) - x (Sum.inl ⟨k.1, by omega⟩))
  X := Empty.elim
  iMinus := Sum.inl ⟨0, by omega⟩
  iPlus := Sum.inl ⟨N - 1, by omega⟩
  iMinus_ne_iPlus := by
    intro h; have h0 := congrArg Fin.val (Sum.inl.inj h); simp at h0; omega
  TMinus := TMinus
  TPlus := TPlus
  TMinus_ne_zero := NeZero.ne TMinus
  TPlus_ne_zero := NeZero.ne TPlus
  scale := 1
  scale_pos := zero_lt_one
  γ := 0
  γ_nonneg := le_rfl
  γTilde := 2 * γB
  γTilde_pos := by positivity
  τExt := fun _ ↦ 0
  contDiff_τExt := contDiff_const
  contDiff_A₀ := by
    refine contDiff_pi.mpr fun j ↦ ?_
    rcases j with i | k
    · refine ContDiff.sub ?_ ?_
      · by_cases hR : i.1 < N - 1
        · simp only [hR, ↓reduceDIte]; exact contDiff_apply ℝ (fun _ ↦ ℝ) _
        · simp only [hR, ↓reduceDIte]; exact contDiff_const
      · by_cases hL : 0 < i.1
        · simp only [hL, ↓reduceDIte]; exact contDiff_apply ℝ (fun _ ↦ ℝ) _
        · simp only [hL, ↓reduceDIte]; exact contDiff_const
    · exact (contDiff_apply ℝ (fun _ ↦ ℝ) _).sub (contDiff_apply ℝ (fun _ ↦ ℝ) _)
  contDiff_X := fun k ↦ k.elim
  polyGrowth_A₀ := by
    refine ⟨2, 1, by norm_num, fun x ↦ ?_⟩
    rw [pow_one, pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    have hbd (m : Fin N ⊕ Fin (N - 1)) : |x m| ≤ ‖x‖ := norm_le_pi_norm x m
    rcases j with i | k
    · dsimp only [Sum.elim_inl]
      have ha : |if hR : i.1 < N - 1 then x (Sum.inr ⟨i.1, hR⟩) else 0| ≤ ‖x‖ := by
        by_cases hR : i.1 < N - 1 <;> simp [hR, hbd, norm_nonneg]
      have hb : |if hL : 0 < i.1 then x (Sum.inr ⟨i.1 - 1, by omega⟩) else 0| ≤ ‖x‖ := by
        by_cases hL : 0 < i.1 <;> simp [hL, hbd, norm_nonneg]
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans ((add_le_add ha hb).trans (by linarith))
    · dsimp only [Sum.elim_inr]; rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans ((add_le_add (hbd _) (hbd _)).trans (by linarith))
  polyGrowth_X := fun k ↦ k.elim
  polyGrowth_fderiv_X := fun k ↦ k.elim
  sum_coordPartial_A₀_eq_zero := fun x ↦ by
    refine Finset.sum_eq_zero fun j _ ↦ coordPartial_const_of_update_eq j _ x fun t ↦ ?_
    rcases j with i | k <;> simp
  sum_coordPartial_X_eq_zero := fun k ↦ k.elim
  sum_mul_X_eq_zero := fun k ↦ k.elim
  sum_mul_A₀_eq_zero := fun x ↦ by
    obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    subst hm; rw [Fintype.sum_sum_type]
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    have h1 : ∀ i : Fin (m + 1), x (Sum.inl i) *
          ((if hR : i.1 < m + 1 - 1 then x (Sum.inr ⟨i.1, hR⟩) else 0) -
            (if hL : 0 < i.1 then x (Sum.inr ⟨i.1 - 1, by omega⟩) else 0)) =
        (if hR : i.1 < m then x (Sum.inl i) * x (Sum.inr ⟨i.1, by omega⟩) else 0) -
          (if hL : 0 < i.1 then x (Sum.inl i) * x (Sum.inr ⟨i.1 - 1, by omega⟩) else 0) :=
      fun i ↦ by by_cases hR : i.1 < m <;> by_cases hL : 0 < i.1 <;>
        simp [hsub, hR, hL]; ring
    have hsum1 : ∑ i : Fin (m + 1), x (Sum.inl i) *
          ((if hR : i.1 < m + 1 - 1 then x (Sum.inr ⟨i.1, hR⟩) else 0) -
            (if hL : 0 < i.1 then x (Sum.inr ⟨i.1 - 1, by omega⟩) else 0)) =
        ∑ i : Fin (m + 1),
          ((if hR : i.1 < m then x (Sum.inl i) * x (Sum.inr ⟨i.1, by omega⟩) else 0) -
            (if hL : 0 < i.1 then x (Sum.inl i) * x (Sum.inr ⟨i.1 - 1, by omega⟩) else 0)) :=
      Finset.sum_congr rfl fun i _ ↦ h1 i
    change (∑ i : Fin (m + 1), x (Sum.inl i) *
        ((if hR : i.1 < m + 1 - 1 then x (Sum.inr ⟨i.1, hR⟩) else 0) -
          (if hL : 0 < i.1 then x (Sum.inr ⟨i.1 - 1, by omega⟩) else 0))) +
      (∑ k : Fin (m + 1 - 1),
        x (Sum.inr k) * (x (Sum.inl ⟨k.1 + 1, by omega⟩) - x (Sum.inl ⟨k.1, by omega⟩))) = 0
    rw [hsum1, Finset.sum_sub_distrib]
    have s1 : ∑ i : Fin (m + 1),
        (if hR : i.1 < m then x (Sum.inl i) * x (Sum.inr ⟨i.1, by omega⟩) else 0) =
        ∑ k : Fin m, x (Sum.inl k.castSucc) * x (Sum.inr k) := by
      rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc, Fin.val_last]
    have s2 : ∑ i : Fin (m + 1),
        (if hL : 0 < i.1 then x (Sum.inl i) * x (Sum.inr ⟨i.1 - 1, by omega⟩) else 0) =
        ∑ k : Fin m, x (Sum.inl k.succ) * x (Sum.inr k) := by
      rw [Fin.sum_univ_succ]; simp [Fin.val_succ]
    have s3 : ∑ k : Fin (m + 1 - 1),
        x (Sum.inr k) * (x (Sum.inl ⟨k.1 + 1, by omega⟩) - x (Sum.inl ⟨k.1, by omega⟩)) =
        ∑ k : Fin m, x (Sum.inr k) * (x (Sum.inl k.succ) - x (Sum.inl k.castSucc)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rfl
    rw [s1, s2, s3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ ↦ by ring

/-- Local microscopic energy assigned to site `i` in the harmonic oscillator chain, combining the
site kinetic energy `p_i^2 / 2` with half of each adjacent bond potential `r^2 / 4`. -/
noncomputable def harmonicSiteEnergy {N : ℕ} (i : Fin N) (x : Fin N ⊕ Fin (N - 1) → ℝ) : ℝ :=
  (x (Sum.inl i)) ^ 2 / 2 +
    (1 / 4 : ℝ) *
      ((if hL : 0 < i.1 then (x (Sum.inr ⟨i.1 - 1, by omega⟩)) ^ 2 else 0) +
        (if hR : i.1 < N - 1 then (x (Sum.inr ⟨i.1, hR⟩)) ^ 2 else 0))

/-- Energy flux across bond `k` from site `k` to site `k + 1` in the harmonic oscillator chain,
given by `-((p_k + p_{k+1}) / 2) * r_k`. -/
noncomputable def harmonicBondCurrent {N : ℕ} (k : Fin (N - 1))
    (x : Fin N ⊕ Fin (N - 1) → ℝ) : ℝ :=
  -((x (Sum.inl ⟨k.1, by omega⟩) + x (Sum.inl ⟨k.1 + 1, by omega⟩)) / 2) * x (Sum.inr k)

theorem isAdmissibleObservable_harmonicSiteEnergy {N : ℕ} (i : Fin N) :
    IsAdmissibleObservable (harmonicSiteEnergy i) := by
  have hsq : IsAdmissibleObservable (fun x : Fin N ⊕ Fin (N - 1) → ℝ ↦ (x (Sum.inl i)) ^ 2 / 2) :=
    by simpa [div_eq_inv_mul] using (isAdmissibleObservable_eval_sq (Sum.inl i)).const_mul (1 / 2)
  have hL : IsAdmissibleObservable (fun x : Fin N ⊕ Fin (N - 1) → ℝ ↦
      if hL : 0 < i.1 then (x (Sum.inr ⟨i.1 - 1, by omega⟩)) ^ 2 else 0) := by
    by_cases h : 0 < i.1
    · simpa [h] using isAdmissibleObservable_eval_sq
        (Sum.inr ⟨i.1 - 1, by omega⟩ : Fin N ⊕ Fin (N - 1))
    · simpa [h] using isAdmissibleObservable_const (E := Fin N ⊕ Fin (N - 1) → ℝ) 0
  have hR : IsAdmissibleObservable (fun x : Fin N ⊕ Fin (N - 1) → ℝ ↦
      if hR : i.1 < N - 1 then (x (Sum.inr ⟨i.1, hR⟩)) ^ 2 else 0) := by
    by_cases h : i.1 < N - 1
    · simpa [h] using isAdmissibleObservable_eval_sq
        (Sum.inr ⟨i.1, h⟩ : Fin N ⊕ Fin (N - 1))
    · simpa [h] using isAdmissibleObservable_const (E := Fin N ⊕ Fin (N - 1) → ℝ) 0
  exact hsq.add ((hL.add hR).const_mul (1 / 4))

theorem harmonicChainLangevin_unscaledGeneratorAt_siteEnergy_eq {N : ℕ} (hN : 2 ≤ N)
    (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus] (γB : ℝ) (hγB : 0 < γB)
    (i : Fin N) (hi1 : 1 ≤ i.1) (hi2 : i.1 + 1 < N) (x : Fin N ⊕ Fin (N - 1) → ℝ) :
    (harmonicChainLangevin hN TMinus TPlus γB hγB).unscaledGeneratorAt 0
        (harmonicSiteEnergy i) x =
      harmonicBondCurrent ⟨i.1 - 1, by omega⟩ x - harmonicBondCurrent ⟨i.1, by omega⟩ x := by
  let B := harmonicChainLangevin hN TMinus TPlus γB hγB
  have hF := isAdmissibleObservable_harmonicSiteEnergy i
  have hvec : vecFieldAct (B.driftAt 0) (harmonicSiteEnergy i) x =
      ∑ j : Fin N ⊕ Fin (N - 1), B.A₀ x j * coordPartial j (harmonicSiteEnergy i) x := by
    have hdrift : B.driftAt 0 = B.A₀ := by
      ext y j; simp [BoundaryLangevinDiffusion.driftAt_apply, B, harmonicChainLangevin]
    rw [hdrift, vecFieldAct_eq_sum_coordPartial (hF.contDiff.differentiable (by simp) x)]
  have hou_zero : ∀ (b : Fin N), b ≠ i → ∀ T : ℝ≥0,
      coordOrnsteinUhlenbeck (Sum.inl b) T (harmonicSiteEnergy i) x = 0 := fun b hbi T ↦ by
    have hcp0 : ∀ y, coordPartial (Sum.inl b) (harmonicSiteEnergy i) y = 0 := fun y ↦
      coordPartial_const_of_update_eq (Sum.inl b) _ y fun t ↦ by
        simp [harmonicSiteEnergy, Function.update_of_ne (fun h ↦ hbi (Sum.inl.inj h).symm)]
    have hcp2 : coordPartial (Sum.inl b) (coordPartial (Sum.inl b) (harmonicSiteEnergy i)) x = 0 :=
      by rw [show coordPartial (Sum.inl b) (harmonicSiteEnergy i) = fun _ ↦ 0 from funext hcp0,
        coordPartial_const]
    simp [coordOrnsteinUhlenbeck_apply, hcp0 x, hcp2]
  have hgen : B.unscaledGeneratorAt 0 (harmonicSiteEnergy i) x =
      vecFieldAct (B.driftAt 0) (harmonicSiteEnergy i) x := by
    rw [BoundaryLangevinDiffusion.unscaledGeneratorAt_apply]
    have hb1 := hou_zero ⟨0, by omega⟩
      (by intro h; have := congrArg Fin.val h; simp at this; omega) B.TMinus
    have hb2 := hou_zero ⟨N - 1, by omega⟩
      (by intro h; have := congrArg Fin.val h; simp at this; omega) B.TPlus
    have hbiM : B.iMinus = Sum.inl ⟨0, by omega⟩ := rfl
    have hbiP : B.iPlus = Sum.inl ⟨N - 1, by omega⟩ := rfl
    have hγ0 : B.γ = 0 := rfl
    rw [hbiM, hbiP, hb1, hb2, hγ0]; ring
  let kL : Fin (N - 1) := ⟨i.1 - 1, by omega⟩
  let kR : Fin (N - 1) := ⟨i.1, by omega⟩
  have hkLR : kL ≠ kR := fun h ↦ by have := congrArg Fin.val h; simp [kL, kR] at this; omega
  have hd_inl : ∀ j : Fin N, coordPartial (Sum.inl j) (harmonicSiteEnergy i) x =
      if j = i then x (Sum.inl i) else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji; rw [coordPartial_eq_deriv_update]
      have hfn : (fun t : ℝ ↦ harmonicSiteEnergy j (Function.update x (Sum.inl j) t)) =
          fun t ↦ t ^ 2 / 2 + (1 / 4 : ℝ) *
            ((x (Sum.inr ⟨j.1 - 1, by omega⟩)) ^ 2 + (x (Sum.inr ⟨j.1, by omega⟩)) ^ 2) := by
        ext t; dsimp only [harmonicSiteEnergy]
        simp only [(by omega : 0 < j.1), (by omega : j.1 < N - 1), ↓reduceDIte]
        rw [Function.update_self, Function.update_of_ne Sum.inr_ne_inl,
          Function.update_of_ne Sum.inr_ne_inl]
      rw [hfn, ((((hasDerivAt_pow 2 (x (Sum.inl j))).div_const 2).add_const _).congr_deriv
        (by ring)).deriv]; simp
    · simpa [hji] using coordPartial_const_of_update_eq (Sum.inl j) (harmonicSiteEnergy i) x fun t ↦
        by simp [harmonicSiteEnergy, Function.update_of_ne (fun h ↦ hji (Sum.inl.inj h).symm)]
  have had_inr : ∀ (k a : Fin (N - 1)), HasDerivAt
      (fun t : ℝ ↦ Function.update x (Sum.inr k) t (Sum.inr a)) (if k = a then 1 else 0)
      (x (Sum.inr k)) := fun k a ↦ by
    by_cases hk : k = a
    · subst hk
      have hfn : (fun t : ℝ ↦ Function.update x (Sum.inr k) t (Sum.inr k)) = fun t ↦ t :=
        funext fun t ↦ Function.update_self _ _ _
      rw [hfn]; simp only [↓reduceIte]; exact hasDerivAt_id' (x (Sum.inr k))
    · have hne : (Sum.inr a : Fin N ⊕ Fin (N - 1)) ≠ Sum.inr k :=
        fun h ↦ hk (Sum.inr.inj h).symm
      have hfn : (fun t : ℝ ↦ Function.update x (Sum.inr k) t (Sum.inr a)) =
          fun _ ↦ x (Sum.inr a) := funext fun t ↦ Function.update_of_ne hne t x
      rw [hfn]; simpa [hk] using hasDerivAt_const (x (Sum.inr k)) (x (Sum.inr a))
  have hd_inr : ∀ k : Fin (N - 1), coordPartial (Sum.inr k) (harmonicSiteEnergy i) x =
      (if k = kL then (1 / 2 : ℝ) * x (Sum.inr kL) else 0) +
      (if k = kR then (1 / 2 : ℝ) * x (Sum.inr kR) else 0) := fun k ↦ by
    rw [coordPartial_eq_deriv_update]
    have hfn : (fun t : ℝ ↦ harmonicSiteEnergy i (Function.update x (Sum.inr k) t)) =
        fun t ↦ (x (Sum.inl i)) ^ 2 / 2 + (1 / 4 : ℝ) *
          ((Function.update x (Sum.inr k) t (Sum.inr kL)) ^ 2 +
            (Function.update x (Sum.inr k) t (Sum.inr kR)) ^ 2) := funext fun t ↦ by
      dsimp only [harmonicSiteEnergy]
      rw [Function.update_of_ne Sum.inl_ne_inr]
      simp only [(by omega : 0 < i.1), (by omega : i.1 < N - 1), ↓reduceDIte]
      rfl
    rw [hfn]
    have hsqL : HasDerivAt (fun t ↦ (Function.update x (Sum.inr k) t (Sum.inr kL)) ^ 2)
        ((2 : ℝ) * Function.update x (Sum.inr k) (x (Sum.inr k)) (Sum.inr kL) *
          (if k = kL then 1 else 0)) (x (Sum.inr k)) := by
      simpa [pow_one] using (had_inr k kL).fun_pow 2
    have hsqR : HasDerivAt (fun t ↦ (Function.update x (Sum.inr k) t (Sum.inr kR)) ^ 2)
        ((2 : ℝ) * Function.update x (Sum.inr k) (x (Sum.inr k)) (Sum.inr kR) *
          (if k = kR then 1 else 0)) (x (Sum.inr k)) := by
      simpa [pow_one] using (had_inr k kR).fun_pow 2
    have htot := ((hsqL.fun_add hsqR).const_mul (1 / 4 : ℝ)).const_add ((x (Sum.inl i)) ^ 2 / 2)
    rw [htot.deriv]; simp only [Function.update_eq_self]
    by_cases h1 : k = kL <;> by_cases h2 : k = kR
    · exact absurd (h1.symm.trans h2) hkLR
    · simp only [eq_true h1, eq_false h2, ↓reduceIte]; ring
    · simp only [eq_false h1, eq_true h2, ↓reduceIte]; ring
    · simp only [eq_false h1, eq_false h2, ↓reduceIte]; ring
  rw [hgen, hvec, Fintype.sum_sum_type]
  have s_inl : ∑ j : Fin N, B.A₀ x (Sum.inl j) * coordPartial (Sum.inl j) (harmonicSiteEnergy i) x =
      (x (Sum.inr kR) - x (Sum.inr kL)) * x (Sum.inl i) := by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        B.A₀ x (Sum.inl j) * coordPartial (Sum.inl j) (harmonicSiteEnergy i) x =
        if j = i then (x (Sum.inr kR) - x (Sum.inr kL)) * x (Sum.inl i) else 0 := fun j _ ↦ by
      rw [hd_inl j]
      by_cases hji : j = i
      · subst hji
        have hA : B.A₀ x (Sum.inl j) = x (Sum.inr kR) - x (Sum.inr kL) := by
          dsimp only [B, harmonicChainLangevin, Sum.elim_inl]
          simp only [(by omega : j.1 < N - 1), (by omega : 0 < j.1), ↓reduceDIte]
          rfl
        simp [hA]
      · simp [hji]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp
  have s_inr : ∑ k : Fin (N - 1),
        B.A₀ x (Sum.inr k) * coordPartial (Sum.inr k) (harmonicSiteEnergy i) x =
      (x (Sum.inl i) - x (Sum.inl ⟨i.1 - 1, by omega⟩)) * ((1 / 2 : ℝ) * x (Sum.inr kL)) +
      (x (Sum.inl ⟨i.1 + 1, by omega⟩) - x (Sum.inl i)) * ((1 / 2 : ℝ) * x (Sum.inr kR)) := by
    simp_rw [hd_inr, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq']
    simp [B, harmonicChainLangevin, kL, kR, show (i.1 - 1) + 1 = i.1 by omega]
  rw [s_inl, s_inr, harmonicBondCurrent, harmonicBondCurrent]
  have heqL1 : (⟨kL.1 + 1, by omega⟩ : Fin N) = i := by ext; simp [kL]; omega
  rw [heqL1]; ring

/-- **Stationary current constancy via `ProbabilityTheory.IsGeneratorStationaryMeasure`**. -/
theorem integral_harmonicBondCurrent_eq_const {N : ℕ} (hN : 2 ≤ N)
    (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus] (γB : ℝ) (hγB : 0 < γB)
    {μ_ss : Measure (Fin N ⊕ Fin (N - 1) → ℝ)}
    (hstat : IsGeneratorStationaryMeasure (harmonicChainLangevin hN TMinus TPlus γB hγB) μ_ss)
    (hJ_int : ∀ k : Fin (N - 1), Integrable (harmonicBondCurrent k) μ_ss) :
    (∀ k : Fin (N - 1),
      ∫ x, harmonicBondCurrent k x ∂μ_ss =
        ∫ x, harmonicBondCurrent ⟨0, by omega⟩ x ∂μ_ss) ∧
      ∫ x, (∑ k : Fin (N - 1), harmonicBondCurrent k x) ∂μ_ss =
        ((N - 1 : ℕ) : ℝ) * ∫ x, harmonicBondCurrent ⟨0, by omega⟩ x ∂μ_ss := by
  have hconst : ∀ k : Fin (N - 1),
      ∫ x, harmonicBondCurrent k x ∂μ_ss =
        ∫ x, harmonicBondCurrent ⟨0, by omega⟩ x ∂μ_ss := by
    rcases lt_or_ge N 3 with hlt | hge
    · have hN2 : N = 2 := by omega
      subst hN2; intro k; rw [Fin.eq_zero k]; rfl
    · let E : ℕ → (Fin N ⊕ Fin (N - 1) → ℝ) → ℝ := fun m ↦
        if h : m + 1 < N - 1 then harmonicSiteEnergy ⟨m + 1, by omega⟩ else 0
      let J : ℕ → (Fin N ⊕ Fin (N - 1) → ℝ) → ℝ := fun m ↦
        if h : m < N - 1 then harmonicBondCurrent ⟨m, h⟩ else 0
      have hbal := hstat.integral_eq_const_of_unscaledGeneratorAt_sub (N := N - 3) (E := E) (J := J)
        (fun m hm ↦ by
          have hm' : m + 1 < N - 1 := by omega
          simpa [E, hm'] using isAdmissibleObservable_harmonicSiteEnergy ⟨m + 1, by omega⟩)
        (fun m hm ↦ by
          have hm' : m < N - 1 := by omega
          simpa [J, hm'] using hJ_int ⟨m, hm'⟩)
        (fun m hm x ↦ by
          have hm1 : m + 1 < N - 1 := by omega
          have hm0 : m < N - 1 := by omega
          simp only [E, J, hm1, hm0, ↓reduceDIte]
          simpa [Nat.add_sub_cancel] using
            harmonicChainLangevin_unscaledGeneratorAt_siteEnergy_eq hN TMinus TPlus γB hγB
              ⟨m + 1, by omega⟩ (by simp) (by simp; omega) x)
      intro k; simpa [J, k.isLt, show (0 : ℕ) < N - 1 by omega] using hbal k.1 (by omega)
  refine ⟨hconst, ?_⟩
  rw [integral_finsetSum Finset.univ fun k _ ↦ hJ_int k]
  simp_rw [hconst]; simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Thermal boundary conjugate flux
$S(q, p) = \frac{\gamma_L p_1^2 - \gamma_R p_N^2}{T^2} - \frac{\gamma_L - \gamma_R}{T}$ (L946). -/
noncomputable def chainThermalConj (γL γR T : ℝ) {N : ℕ} (hN : 0 < N)
    (_q p : Fin N → ℝ) : ℝ :=
  (γL * (p ⟨0, hN⟩) ^ 2 - γR * (p ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) ^ 2) / T ^ 2 -
    (γL - γR) / T

@[simp, grind =] lemma chainThermalConj_apply (γL γR T : ℝ) {N : ℕ} (hN : 0 < N)
    (q p : Fin N → ℝ) :
    chainThermalConj γL γR T hN q p =
      (γL * (p ⟨0, hN⟩) ^ 2 - γR * (p ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) ^ 2) / T ^ 2 -
        (γL - γR) / T := rfl

/-- **Boundary thermal conjugate flux by Gaussian IBP** (L946). -/
theorem integral_chainBoundaryPert_eq (γL γR : ℝ) {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {V : (Fin N → ℝ) → ℝ} {refPos : Measure (Fin N → ℝ)} [SFinite refPos] (href : refPos ≠ 0)
    (hV_int : Integrable (canonicalPositionDensity T⁻¹ V) refPos)
    {φ : (Fin N → ℝ) × (Fin N → ℝ) → ℝ}
    (hφ : ∀ q : Fin N → ℝ, ContDiff ℝ 2 (fun p ↦ φ (q, p)))
    (hφ_int : Integrable φ (canonicalPhaseMeasure T⁻¹ (fun _ ↦ 1) V refPos))
    (hp2φ : ∀ k : Fin N, Integrable (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
      (x.2 k) ^ 2 * φ x) (canonicalPhaseMeasure T⁻¹ (fun _ ↦ 1) V refPos))
    (hpdφ : ∀ k : Fin N, Integrable (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
      x.2 k * coordPartial k (fun p' ↦ φ (x.1, p')) x.2)
      (canonicalPhaseMeasure T⁻¹ (fun _ ↦ 1) V refPos))
    (hd2φ : ∀ k : Fin N, Integrable (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
      coordPartial k (coordPartial k (fun p' ↦ φ (x.1, p'))) x.2)
      (canonicalPhaseMeasure T⁻¹ (fun _ ↦ 1) V refPos)) :
    ∫ x, chainBoundaryPert γL γR hN φ x.1 x.2
        ∂(canonicalPhaseMeasure T⁻¹ (fun _ ↦ 1) V refPos) =
      ∫ x, φ x * chainThermalConj γL γR T hN x.1 x.2
        ∂(canonicalPhaseMeasure T⁻¹ (fun _ ↦ 1) V refPos) := by
  let β : ℝ := T⁻¹
  let M : Fin N → ℝ := fun _ ↦ 1
  have hβ : 0 < β := inv_pos.mpr hT
  have hM : ∀ i : Fin N, 0 < M i := fun _ ↦ zero_lt_one
  let ν := canonicalPositionMeasure β V refPos
  let G := momentumGaussianMeasure β M
  obtain ⟨hν_prob, hprod⟩ :=
    canonicalPhaseMeasure_eq_prod_canonicalPosition hβ hM href hV_int
  have hR_int : ∀ k : Fin N, Integrable (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
      φ x * ((x.2 k) ^ 2 / T ^ 2 - T⁻¹)) (ν.prod G) := fun k ↦
    (((hprod ▸ hp2φ k).div_const (T ^ 2)).sub ((hprod ▸ hφ_int).div_const T)).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply]; ring)
  have hcoord : ∀ k : Fin N,
      ∫ x : (Fin N → ℝ) × (Fin N → ℝ),
        coordPartial k (coordPartial k (fun p' ↦ φ (x.1, p'))) x.2 ∂(ν.prod G) =
      ∫ x : (Fin N → ℝ) × (Fin N → ℝ),
        φ x * ((x.2 k) ^ 2 / T ^ 2 - T⁻¹) ∂(ν.prod G) := fun k ↦ by
    have hL := hprod ▸ hd2φ k
    rw [integral_prod _ hL, integral_prod _ (hR_int k)]
    refine integral_congr_ae ?_
    filter_upwards [(hprod ▸ hφ_int).prod_right_ae, (hprod ▸ hp2φ k).prod_right_ae,
      (hprod ▸ hpdφ k).prod_right_ae, hL.prod_right_ae] with q hq0 hq1 hq2 hq3
    have hibp := integral_coordPartial_sq_momentumGaussian hβ hM k (hφ q) hq0 hq1 hq2 hq3
    simpa [G, M, β, div_one, inv_pow, div_eq_mul_inv, mul_comm] using hibp
  let iL : Fin N := ⟨0, hN⟩
  let iR : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  rw [hprod]
  have hLHS : ∫ x, chainBoundaryPert γL γR hN φ x.1 x.2 ∂(ν.prod G) =
      γL * ∫ x, coordPartial iL (coordPartial iL (fun p' ↦ φ (x.1, p'))) x.2 ∂(ν.prod G) -
        γR * ∫ x, coordPartial iR (coordPartial iR (fun p' ↦ φ (x.1, p'))) x.2 ∂(ν.prod G) := by
    simp_rw [chainBoundaryPert]
    rw [integral_sub ((hprod ▸ hd2φ iL).const_mul γL) ((hprod ▸ hd2φ iR).const_mul γR),
      integral_const_mul, integral_const_mul]
  have hRHS : ∫ x, φ x * chainThermalConj γL γR T hN x.1 x.2 ∂(ν.prod G) =
      γL * ∫ x, φ x * ((x.2 iL) ^ 2 / T ^ 2 - T⁻¹) ∂(ν.prod G) -
        γR * ∫ x, φ x * ((x.2 iR) ^ 2 / T ^ 2 - T⁻¹) ∂(ν.prod G) := by
    have heq : (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
          φ x * chainThermalConj γL γR T hN x.1 x.2) =
        fun x ↦ γL * (φ x * ((x.2 iL) ^ 2 / T ^ 2 - T⁻¹)) -
          γR * (φ x * ((x.2 iR) ^ 2 / T ^ 2 - T⁻¹)) := funext fun x ↦ by
      rw [chainThermalConj_apply]; ring
    rw [heq, integral_sub ((hR_int iL).const_mul γL) ((hR_int iR).const_mul γR),
      integral_const_mul, integral_const_mul]
  rw [hLHS, hRHS, hcoord iL, hcoord iR]

theorem integral_chainThermalConj_eq_zero (γL γR : ℝ) {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {V : (Fin N → ℝ) → ℝ} {refPos : Measure (Fin N → ℝ)} [SFinite refPos] (href : refPos ≠ 0)
    (hV_int : Integrable (canonicalPositionDensity T⁻¹ V) refPos) :
    ∫ x, chainThermalConj γL γR T hN x.1 x.2
        ∂(canonicalPhaseMeasure T⁻¹ (fun _ ↦ 1) V refPos) = 0 := by
  let β : ℝ := T⁻¹
  let M : Fin N → ℝ := fun _ ↦ 1
  have hβ : 0 < β := inv_pos.mpr hT
  have hM : ∀ i : Fin N, 0 < M i := fun _ ↦ zero_lt_one
  let ν := canonicalPositionMeasure β V refPos
  let G := momentumGaussianMeasure β M
  obtain ⟨hν_prob, hprod⟩ :=
    canonicalPhaseMeasure_eq_prod_canonicalPosition hβ hM href hV_int
  have hphase_prob : IsProbabilityMeasure (canonicalPhaseMeasure β M V refPos) := by
    rw [hprod]; exact Measure.prod.instIsProbabilityMeasure ν G
  have hp2_int : ∀ k : Fin N, Integrable (fun p : Fin N → ℝ ↦ (p k) ^ 2) G := fun k ↦
    ((memLp_id_gaussianReal' (μ := 0) (v := Real.toNNReal (M k / β)) 2
      (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun j ↦ gaussianReal 0 (Real.toNNReal (M j / β))) k)).integrable_sq
  have h0 : Integrable (fun _ : (Fin N → ℝ) × (Fin N → ℝ) ↦ (0 : ℝ))
      (canonicalPhaseMeasure β M V refPos) := integrable_zero _ ℝ _
  have hcp0 : ∀ k : Fin N, coordPartial k (fun _ : Fin N → ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := fun k ↦
    funext fun _ ↦ coordPartial_const k 1 _
  have h := integral_chainBoundaryPert_eq γL γR hT hN href hV_int (φ := fun _ ↦ (1 : ℝ))
    (fun _ ↦ contDiff_const) (integrable_const 1)
    (fun k ↦ by
      rw [hprod]
      simpa only [one_mul, mul_one] using (integrable_const (1 : ℝ) (μ := ν)).mul_prod (hp2_int k))
    (fun k ↦ by simpa only [hcp0, Pi.zero_apply, mul_zero] using h0)
    (fun k ↦ by simpa only [hcp0, coordPartial_const] using h0)
  simpa only [chainBoundaryPert, hcp0, coordPartial_const, mul_zero, sub_self, integral_zero,
    one_mul] using h.symm

/-- **Thermal conductivity factor-$1/2$ relation (L942 vs. L948)**. -/
theorem thermalConductivity_eq_half_linearResponse {N : ℕ}
    {μFam : ℝ → Measure ((Fin N → ℝ) × (Fin N → ℝ))} (v : ℝ → ℝ) {α : ℝ}
    (hzero : ∫ x, totalChainCurrent N v x.1 x.2 ∂(μFam 0) = 0)
    (hlim : Tendsto (fun η ↦ (∫ x, totalChainCurrent N v x.1 x.2 ∂(μFam η)) / η)
      (𝓝[≠] (0 : ℝ)) (𝓝 α)) :
    linearResponse (fun ΔT ↦ μFam (ΔT / 2)) (fun x ↦ totalChainCurrent N v x.1 x.2) =
      (1 / 2 : ℝ) * α := by
  have hhalf : Tendsto (fun ΔT : ℝ ↦ ΔT / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Tendsto (fun ΔT : ℝ ↦ ΔT / 2) (𝓝 0) (𝓝 (0 / 2)) :=
        (continuous_id.div_const 2).continuousAt
      simpa only [zero_div] using hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin] with ΔT hΔT
      exact div_ne_zero hΔT two_ne_zero
  have hcomp := (hlim.comp hhalf).const_mul (1 / 2 : ℝ)
  have hcomp' : Tendsto (fun ΔT ↦
      (∫ x, totalChainCurrent N v x.1 x.2 ∂(μFam (ΔT / 2))) / ΔT) (𝓝[≠] (0 : ℝ))
      (𝓝 ((1 / 2 : ℝ) * α)) := by
    refine hcomp.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with ΔT (hΔT : ΔT ≠ 0)
    change (1 / 2 : ℝ) * ((∫ x, totalChainCurrent N v x.1 x.2 ∂(μFam (ΔT / 2))) / (ΔT / 2)) = _
    field_simp [hΔT]
  refine linearResponse_eq_of_mean_zero_of_tendsto ?_ hcomp'
  rw [zero_div]; exact hzero

end AtomChainThermalTransport

end Papers.arxiv_2605_10507
