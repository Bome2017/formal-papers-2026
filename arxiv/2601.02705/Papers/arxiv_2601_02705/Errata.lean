module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kobayashi, Masakiyo Miyazawa,
   Yutaka Sakuma, "Diffusion limit for the stationary distribution of a history-dependent
   two-level M/M/1 queue", arXiv:2601.02705, https://arxiv.org/abs/2601.02705. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02705.DiffusionLimit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Corrections to Source Paper Errata

This module formalizes concrete Lean counterexamples on genuine `QueueState` and
`IsHeavyTraffic` objects documenting the mathematical discrepancies found in the compiled source
`main_all_2026_1_6_arxiv.tex` (`arXiv:2601.02705v1`), proved in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_02705.erratum_rem_closed_form_S22`: disproof of the Section 2
  closed-form expression for $\pi(\ell, k)$ on $S_{2,2}$ in Remark 2.1 (`rem:closed form`,
  line 355) and in the proof of Lemma 5.1 (lines 718–723).
- `Papers.arxiv_2601_02705.erratum_balance_zero_one_of_ld_eq_one`: disproof of `\eqn{sta2}`
  (line 287) when $\ell_d = 1$.
- `Papers.arxiv_2601_02705.erratum_varphi11_exponent` and
  `Papers.arxiv_2601_02705.erratum_psi11_boundary`: disproof of the $\ell_d^{(n)} + 1$
  exponent in `\eqn{varphi n 11}` (line 533) and of the unrestricted denominator in `\eqn{psi 11}`
  (line 381) at $\rho_1 e^\theta = 1$.
- `Papers.arxiv_2601_02705.erratum_lim_nu_all_borel`: disproof of universal Borel setwise
  convergence `\eqn{lim nu i,j}` (lines 520 and 678) using $E = \mathbb{Q} \subseteq \mathbb{R}$.
- `Papers.arxiv_2601_02705.erratum_lem_mean_dif_tail_shift` and
  `Papers.arxiv_2601_02705.erratum_appB_missing_theta`: counterexamples to the unshifted
  tail sum in Lemma 5.1 (line 727) and the missing $\theta$ in the exponential numerator of
  Appendix B (line 952).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2601_02705

/-! ### Item 1: Remark 2.1 (`rem:closed form`, line 355) and Lemma 5.1 proof (lines 718–723) -/

/-- Literal formula displayed in the closed-form remark for $(\ell, k) \in S_{2,2}$, with
exponents $\ell_u - \ell_d$ and $\ell - \ell_u + 1$. -/
def remClosedFormS22Source (ℓd ℓu ℓ : ℕ) (r1 r2 r12 pi0 : ℝ) : ℝ :=
  (if r1 ≠ 1 then (r1 ^ ℓu - r1 ^ (ℓu + 1)) / (1 - r1 ^ (ℓu - ℓd + 2))
   else 1 / ((ℓu - ℓd + 2 : ℕ) : ℝ)) *
    ((1 - r2 ^ (ℓu - ℓd)) / (1 - r2)) * r12 * r2 ^ (ℓ - ℓu + 1) * pi0

/-- Counterexample on the genuine state $(3, 2) \in S_{2,2}$ for $\ell_d = 1, \ell_u = 2,
\lambda_1 = \lambda_2 = 1, \mu_1 = \mu_2 = 2$: the formula with exponents $\ell_u - \ell_d$ and
$\ell - \ell_u + 1$ differs from `stationaryPi`. -/
theorem erratum_rem_closed_form_S22 :
    let x : QueueState 1 2 := QueueState.mk2 3 (by omega)
    x ∈ S22Set 1 2 ∧
      stationaryPi 1 2 1 1 2 2 x ≠
        remClosedFormS22Source 1 2 3 (rho1 1 2) (rho2 1 2) (rho12 1 2)
          (piZero 1 2 1 1 2 2) := by
  intro x
  refine ⟨mem_S22Set.mpr ⟨rfl, by simp [x]⟩, ?_⟩
  rw [stationaryPi_S22_eq 1 1 2 2 (mem_S22Set.mpr ⟨rfl, by simp [x]⟩)]
  simp only [x, QueueState.mk2_level, remClosedFormS22Source, rho1_apply, rho2_apply, rho12_apply]
  have hpi0 : 0 < piZero 1 2 1 1 2 2 :=
    piZero_pos (by omega) one_pos (by norm_num) (by norm_num) (by norm_num [rho2_apply])
  intro heq
  have hcancel := mul_right_cancel₀ hpi0.ne' heq
  norm_num at hcancel

/-! ### Item 2: Boundary balance equations `\eqn{sta2}`–`\eqn{sta3}` (lines 287–289) at
$\ell_d = 1$ -/

/-- Counterexample to the simplified boundary balance equation $\lambda_1 \pi(0, 1) = \mu_1
\pi(1, 1)$ when $\ell_d = 1$: for $\ell_d = 1 < \ell_u = 2$ and positive rates satisfying
$\rho_2 < 1$, `stationaryPi` satisfies `IsStationaryBalance`, yet $\lambda_1 \pi(0, 1) \neq
\mu_1 \pi(1, 1)$ because $(0, 1)$ also receives downward transitions from $(1, 2)$ at rate
$\mu_2$. -/
theorem erratum_balance_zero_one_of_ld_eq_one :
    IsStationaryBalance 1 2 1 1 2 2 (stationaryPi 1 2 1 1 2 2) ∧
      (1 : ℝ) * stationaryPi 1 2 1 1 2 2 (QueueState.mk1 0 (by omega)) ≠
        (2 : ℝ) * stationaryPi 1 2 1 1 2 2 (QueueState.mk1 1 (by omega)) := by
  have hbal : IsStationaryBalance 1 2 1 1 2 2 (stationaryPi 1 2 1 1 2 2) :=
    isStationaryBalance_stationaryPi (by omega) (by omega) one_pos (by norm_num) (by norm_num)
      (by norm_num [rho2_apply])
  refine ⟨hbal, ?_⟩
  have hres := isStationaryBalance_iff_balanceResidual.mp hbal (QueueState.mk1 0 (by omega))
  rw [balanceResidual_zero_one_eq_of_eq_one (by omega)] at hres
  have hpos : 0 < (2 : ℝ) * stationaryPi 1 2 1 1 2 2 (QueueState.mk2 1 le_rfl) :=
    mul_pos (by norm_num) (stationaryPi_pos (by omega) one_pos one_pos (by norm_num)
      (by norm_num) (by norm_num [rho2_apply]) _)
  linarith

/-! ### Item 3: Exponent in `\eqn{varphi n 11}` (line 533) and `\eqn{psi 11}` boundary (line 381) -/

/-- Counterexample to using exponent $\ell_d^{(n)} + 1$ in the scaled component MGF
$\varphi_{1,1}^{(n)}(\theta)$: at $n = 1, \ell_d = 1, \ell_u = 2, \lambda_1 = \lambda_2 = 1,
\mu_1 = \mu_2 = 2, \theta = 1$, the true $\varphi_{1,1}^{(1)}(1)$ equals $\pi(0, 1)$
whereas the expression with $\ell_d + 1$ equals $(1 + e/2)\pi(0, 1)$. -/
theorem erratum_varphi11_exponent :
    varphiComp11 1 1 2 1 1 2 2 1 ≠
      ((1 - (rho1 1 2 * Real.exp (1 / Real.sqrt 1)) ^ (1 + 1)) /
        (1 - rho1 1 2 * Real.exp (1 / Real.sqrt 1))) * piZero 1 2 1 1 2 2 := by
  have hpi0 : 0 < piZero 1 2 1 1 2 2 :=
    piZero_pos (by omega) one_pos (by norm_num) (by norm_num) (by norm_num [rho2_apply])
  have hre : rho1 1 2 * Real.exp (1 / Real.sqrt (1 : ℕ)) ≠ 1 := by
    rw [Nat.cast_one, Real.sqrt_one, div_one, rho1_apply]
    have hexp : 5 / 2 < Real.exp 1 := by
      have h2 := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by omega)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial,
        Nat.cast_one, div_one, pow_one, Nat.cast_ofNat] at h2
      have := (abs_le.mp h2).1
      norm_num at this
      linarith
    intro h0
    linarith
  simp only [Nat.cast_one, Real.sqrt_one, div_one] at hre ⊢
  rw [varphiComp11_eq_psiComp11]
  simp only [Nat.cast_one, Real.sqrt_one, div_one]
  rw [psiComp11_eq_of_mul_exp_ne_one (by omega) (by omega) one_pos one_pos (by norm_num)
      (by norm_num) (by norm_num [rho2_apply]) hre]
  intro heq
  have hcancel := mul_right_cancel₀ hpi0.ne' heq
  have h1re : 1 - rho1 1 2 * Real.exp 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hre)
  rw [div_eq_div_iff h1re h1re] at hcancel
  have hpow : (rho1 1 2 * Real.exp 1) ^ 1 = (rho1 1 2 * Real.exp 1) ^ (1 + 1) :=
    mul_right_cancel₀ h1re (by linarith)
  have hpos : 0 < rho1 1 2 * Real.exp 1 := by rw [rho1_apply]; positivity
  rw [pow_one, pow_succ] at hpow
  exact hre (mul_left_cancel₀ hpos.ne' (by linarith)).symm

/-- Counterexample showing the closed-form $\psi_{1,1}(\theta)$ ratio requires the side condition
$\rho_1 e^\theta \neq 1$: at $\rho_1 = 1/2$ and $\theta = \log 2$, $\rho_1 e^\theta = 1$, so
$\psi_{1,1}(\log 2) = \ell_d \pi(0, 1) > 0$, whereas $1 - \rho_1 e^\theta = 0$ makes the ratio
indeterminate in $\mathbb{R}$ (and $0$ under totalized division). -/
theorem erratum_psi11_boundary :
    rho1 1 2 * Real.exp (Real.log 2) = 1 ∧
      0 < psiComp11 1 2 1 1 2 2 (Real.log 2) ∧
      ((1 - (rho1 1 2 * Real.exp (Real.log 2)) ^ 1) /
        (1 - rho1 1 2 * Real.exp (Real.log 2))) * piZero 1 2 1 1 2 2 = 0 := by
  have hre : rho1 1 2 * Real.exp (Real.log 2) = 1 := by
    rw [rho1_apply, Real.exp_log (by norm_num)]; norm_num
  refine ⟨hre, ?_, ?_⟩
  · rw [psiComp11_eq_of_mul_exp_eq_one (by omega) (by omega) one_pos one_pos (by norm_num)
      (by norm_num) (by norm_num [rho2_apply]) hre]
    have hpi0 : 0 < piZero 1 2 1 1 2 2 :=
      piZero_pos (by omega) one_pos (by norm_num) (by norm_num) (by norm_num [rho2_apply])
    simpa using hpi0
  · rw [hre, one_pow, sub_self, zero_div, zero_mul]

/-! ### Item 4: Universal Borel convergence `\eqn{lim nu i,j}` (lines 520 and 678) -/

/-- Counterexample to setwise convergence $\nu_{1,1}^{(n)}(E) \to \nu_{1,1}(E)$ on arbitrary
Borel sets $E \in \mathcal{B}(\mathbb{R})$: along the `IsHeavyTraffic` system with $b_1 = 0,
b_2 = -1, \widetilde{\ell}_d = 1, \widetilde{\ell}_u = 2$ and $E = \mathbb{Q} \subseteq
\mathbb{R}$, $\nu_{1,1}(\mathbb{Q}) = 0$, yet along $n_m = (m + 1)^2$ every support point is
rational, so $\nu_{1,1}^{(n_m)}(\mathbb{Q}) = \nu_{1,1}^{(n_m)}(\mathbb{R}) \to
\nu_{1,1}(\mathbb{R}) > 0$. -/
theorem erratum_lim_nu_all_borel :
    ∃ (ℓd ℓu : ℕ → ℕ) (lam1 lam2 mu1 mu2 : ℕ → ℝ),
      IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 1 1 1 1 1 2 0 (-1) ∧
      let E : Set ℝ := Set.range ((↑) : ℚ → ℝ)
      MeasurableSet E ∧
      limitCompMeasure11 1 2 0 (-1) (rho12 1 1) E = 0 ∧
      ¬ Tendsto (fun n ↦ scaledCompMeasure11 n (ℓd n) (ℓu n)
          (lam1 n) (lam2 n) (mu1 n) (mu2 n) E)
        atTop (𝓝 (limitCompMeasure11 1 2 0 (-1) (rho12 1 1) E)) := by
  obtain ⟨ℓd, ℓu, lam1, lam2, mu1, mu2, hHT⟩ :=
    exists_isHeavyTraffic (b1 := 0) (b2 := -1) (ldTil := 1) (luTil := 2)
      (by norm_num) one_pos (by norm_num)
  refine ⟨ℓd, ℓu, lam1, lam2, mu1, mu2, hHT, ?_⟩
  let E : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hE_meas : MeasurableSet E := (Set.countable_range _).measurableSet
  have hvol : volume E = 0 := (Set.countable_range _).measure_zero volume
  have hlim0 : limitCompMeasure11 1 2 0 (-1) (rho12 1 1) E = 0 := by
    change (volume.withDensity fun x ↦ ENNReal.ofReal (f11 1 2 0 (-1) (rho12 1 1) x)) E = 0
    exact withDensity_absolutelyContinuous _ _ hvol
  refine ⟨hE_meas, hlim0, ?_⟩
  intro hten
  have hsub : Tendsto (fun m : ℕ ↦ scaledCompMeasure11 ((m + 1) ^ 2) (ℓd ((m + 1) ^ 2))
      (ℓu ((m + 1) ^ 2)) (lam1 ((m + 1) ^ 2)) (lam2 ((m + 1) ^ 2))
      (mu1 ((m + 1) ^ 2)) (mu2 ((m + 1) ^ 2)) E) atTop (𝓝 0) := by
    rw [← hlim0]
    exact hten.comp ((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  have h_eq_univ : ∀ m : ℕ,
      scaledCompMeasure11 ((m + 1) ^ 2) (ℓd ((m + 1) ^ 2)) (ℓu ((m + 1) ^ 2))
        (lam1 ((m + 1) ^ 2)) (lam2 ((m + 1) ^ 2)) (mu1 ((m + 1) ^ 2)) (mu2 ((m + 1) ^ 2)) E =
      scaledCompMeasure11 ((m + 1) ^ 2) (ℓd ((m + 1) ^ 2)) (ℓu ((m + 1) ^ 2))
        (lam1 ((m + 1) ^ 2)) (lam2 ((m + 1) ^ 2)) (mu1 ((m + 1) ^ 2)) (mu2 ((m + 1) ^ 2))
        Set.univ := by
    intro m
    rw [scaledCompMeasure11_def,
      Measure.map_apply (measurable_scaledQueueLengthRV _ _ _) hE_meas,
      Measure.map_apply (measurable_scaledQueueLengthRV _ _ _) MeasurableSet.univ]
    congr 1
    rw [Set.preimage_univ, Set.eq_univ_iff_forall]
    intro x
    refine ⟨(x.level : ℚ) / ((m + 1 : ℕ) : ℚ), ?_⟩
    rw [scaledQueueLengthRV_def, Nat.cast_pow, Real.sqrt_sq (by positivity)]
    push_cast; rfl
  have hsub_real : Tendsto (fun m : ℕ ↦ varphiComp11 ((m + 1) ^ 2) (ℓd ((m + 1) ^ 2))
      (ℓu ((m + 1) ^ 2)) (lam1 ((m + 1) ^ 2)) (lam2 ((m + 1) ^ 2))
      (mu1 ((m + 1) ^ 2)) (mu2 ((m + 1) ^ 2)) 0) atTop (𝓝 0) := by
    have hto := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hsub
    simp only [Function.comp_def, ENNReal.toReal_zero] at hto
    refine hto.congr fun m ↦ ?_
    rw [varphiComp11_zero, measureReal_def, h_eq_univ m]
  have hphi_sub : Tendsto (fun m : ℕ ↦ varphiComp11 ((m + 1) ^ 2) (ℓd ((m + 1) ^ 2))
      (ℓu ((m + 1) ^ 2)) (lam1 ((m + 1) ^ 2)) (lam2 ((m + 1) ^ 2))
      (mu1 ((m + 1) ^ 2)) (mu2 ((m + 1) ^ 2)) 0)
      atTop (𝓝 (limitComponentPhi11 1 2 0 (-1) (rho12 1 1) 0)) :=
    (hHT.tendsto_varphiComp11 (Or.inr rfl)).comp ((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  have hzero : limitComponentPhi11 1 2 0 (-1) (rho12 1 1) 0 = 0 :=
    tendsto_nhds_unique hphi_sub hsub_real
  have hpos : 0 < limitComponentPhi11 1 2 0 (-1) (rho12 1 1) 0 := by
    have h0 : limitComponentPhi11 1 2 0 (-1) (rho12 1 1) 0 =
        ∫ x, Real.exp ((0 : ℝ) * x) * f11 1 2 0 (-1) (rho12 1 1) x := rfl
    have hint := integral_f11 (ld := 1) (lu := 2) (b1 := 0) (b2 := -1) (r12 := rho12 1 1)
      (by norm_num)
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_one] at hint
    rw [h0]
    simp only [zero_mul, Real.exp_zero, one_mul, hint]
    exact limitC0_pos one_pos (by norm_num) (by norm_num) (by norm_num [rho12_apply])
  linarith

/-! ### Item 5: Tail sum shift in Lemma 5.1 (line 727) and Appendix B (line 952) -/

/-- Counterexample showing that summing $\ell \cdot \rho_2^{\ell - (\ell_u + 1)}$ over
$\ell \ge M$ without the geometric shift factor $\rho_2^{-(\ell_u + 1)}$ differs from the
unshifted geometric series evaluation. -/
theorem erratum_lem_mean_dif_tail_shift :
    let n : ℕ := 1
    let _ℓd : ℕ := 1
    let ℓu : ℕ := 2
    let r2 : ℝ := 1 / 2
    let M : ℕ := 3
    ∑' m : ℕ, ((M + m : ℕ) : ℝ) * r2 ^ (M + m - (ℓu + 1)) ≠
      ((M : ℝ) / ((n : ℝ) * (1 - r2)) * r2 ^ M +
        r2 ^ (M + 1) / ((n : ℝ) * (1 - r2) ^ 2)) := by
  intro n _ℓd ℓu r2 M
  have hsum : ∑' m : ℕ, ((M + m : ℕ) : ℝ) * r2 ^ (M + m - (ℓu + 1)) =
      (M : ℝ) / (1 - r2) + r2 / (1 - r2) ^ 2 := by
    have hgeom : Summable (fun m : ℕ ↦ (m : ℝ) * r2 ^ m) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one (r := r2) (by norm_num [r2])).summable
    have hts : ∑' m : ℕ, ((M + m : ℕ) : ℝ) * r2 ^ (M + m - (ℓu + 1)) =
        (M : ℝ) * (∑' m : ℕ, r2 ^ m) + ∑' m : ℕ, (m : ℝ) * r2 ^ m := by
      have hcongr : (fun m : ℕ ↦ ((M + m : ℕ) : ℝ) * r2 ^ (M + m - (ℓu + 1))) =
          fun m : ℕ ↦ (M : ℝ) * r2 ^ m + (m : ℝ) * r2 ^ m := by
        ext m; rw [show M + m - (ℓu + 1) = m by omega]; push_cast; ring
      rw [hcongr, ((summable_geometric_of_lt_one (by norm_num [r2])
        (by norm_num [r2])).mul_left (M : ℝ)).tsum_add hgeom, tsum_mul_left]
    rw [hts, tsum_geometric_of_lt_one (by norm_num [r2]) (by norm_num [r2]),
      (hasSum_coe_mul_geometric_of_norm_lt_one (r := r2) (by norm_num [r2])).tsum_eq]
    ring
  rw [hsum]
  norm_num [n, r2, M]

/-- Counterexample showing $(e^{\theta \widetilde{\ell}_d} - e^{\theta \widetilde{\ell}_u}) /
\theta$ differs from $(e^{\widetilde{\ell}_d} - e^{\widetilde{\ell}_u}) / \theta$ when the
parameter $\theta$ is omitted from the exponents. -/
theorem erratum_appB_missing_theta :
    let θ : ℝ := 2
    let ldTil : ℝ := 1
    let luTil : ℝ := 2
    Real.exp (θ * ldTil) * (luTil - ldTil) + (Real.exp (θ * ldTil) - Real.exp (θ * luTil)) / θ ≠
      Real.exp (θ * ldTil) * (luTil - ldTil) + (Real.exp ldTil - Real.exp luTil) / θ := by
  intro θ ldTil luTil heq
  have h1 : Real.exp (2 : ℝ) - Real.exp (4 : ℝ) = Real.exp 1 - Real.exp 2 := by
    dsimp [θ, ldTil, luTil] at heq; linarith
  have hbound0 : (27 / 10 : ℝ) < Real.exp 1 := by
    have h2 := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 6) (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial,
      Nat.cast_one, div_one, pow_one, Nat.cast_ofNat] at h2
    have := (abs_le.mp h2).1
    norm_num at this
    linarith
  have hbound1 : (7 : ℝ) < Real.exp 2 := by
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hbound2 : Real.exp 1 < 3 := by
    have h2 := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial,
      Nat.cast_one, div_one, pow_one, Nat.cast_ofNat] at h2
    have := (abs_le.mp h2).2
    norm_num at this
    linarith
  have hbound2sq : Real.exp 2 < 9 := by
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  nlinarith

end Papers.arxiv_2601_02705

end
