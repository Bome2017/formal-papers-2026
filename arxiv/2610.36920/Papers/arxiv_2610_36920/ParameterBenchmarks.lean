module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin R Nelson, Jonathan J Crofts,
   "Exploring Neural Dynamics with Time Delays: A Numerical and Bifurcation Analysis Approach",
   arXiv:2610.36920 (v1), https://arxiv.org/abs/2610.36920v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36920.Defs
public import Papers.arxiv_2610_36920.EquilibriaAndSpectrum
public import Papers.arxiv_2610_36920.HopfBifurcation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Certified Benchmark Analysis for the Rich and Gentle Wilson--Cowan Parameter Sets

Certified rational enclosures for equilibria, delayed Jacobian eigenvalues, critical Hopf
frequencies and delays, pre-Hopf stability, post-Hopf instability, delay-dependent stability,
and concrete simulation delay regimes for `richParams` and `gentleParams` in Martin R. Nelson
and Jonathan J. Crofts, *Exploring Neural Dynamics with Time Delays: A Numerical and Bifurcation
Analysis Approach* (`arXiv:2610.36920v1`, Table 3.1, Listings 1--3, Remark 3.1, Sections 4 & 6),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36920.richParams_equilibrium_bounds`, `richParams_eig_bounds`,
  `richParams_zero_delay_stable`, `richParams_hopfDelays_bounds`: symmetric equilibrium
  `u* = v* ∈ (0.0694, 0.0696)`, eigenvalues `η_s`, `η_a`, zero-delay stability, `τ_a < τ_s`.
* `Papers.arxiv_2610_36920.richParams_stable_below_hopf`, `richParams_unstable_above_hopf`,
  `richParams_isDelayDepStable`, `richParams_sample_delays`: stability classification and
  sample delays `τ ∈ {0.04, 0.05, 0.055, 0.060, 0.064, 0.068, 0.0735, 0.1}`.
* `Papers.arxiv_2610_36920.gentleParams_equilibrium_bounds`, `gentleParams_spectrum_bounds`,
  `gentleParams_zero_delay_stable`, `gentleParams_hopf_bounds`: nonsymmetric equilibrium
  `(u*, v*) ∈ (0.1860, 0.1870) × (0.1333, 0.1343)`, conjugate eigenvalues `η`, `ω`, `τ_c`.
* `Papers.arxiv_2610_36920.gentleParams_stable_below_hopf`, `gentleParams_unstable_above_hopf`,
  `gentleParams_isDelayDepStable`, `gentleParams_sample_delays`: stability classification and
  sample delays `τ ∈ {0.05, 0.12, 0.5}`.

## Source correspondence

* `DDEsSIAMRev.tex`: Table `\ref{tab:params}` (Table 3.1),
  Section `\ref{sec:WCHopf}` (`DDEsSIAMRev.tex:270`), Remark `\ref{rem:nonsym}`,
  Listings `\ref{lst:eulermap}`--`\ref{lst:hopfdelays}`, Sections `\ref{sec:NumSims}`,
  `\ref{sec:chaos}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36920

/-! ### 1. Certified Rational Enclosures for `exp`, `log`, `wcSigmoid`, and `arctan` -/

private noncomputable def expLower11 (x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
    x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 + x ^ 10 / 3628800

private noncomputable def expUpperQuarter7 (x : ℝ) : ℝ :=
  let y := x / 4
  (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 +
    y ^ 7 * (8 / 35280)) ^ 4

private lemma exp_gt_of_expLower11 (x m : ℝ) (hx : 0 ≤ x) (hm : m < expLower11 x) :
    m < Real.exp x := by
  have heq : expLower11 x = ∑ i ∈ Finset.range 11, x ^ i / (Nat.factorial i : ℝ) := by
    dsimp only [expLower11]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; ring
  rw [heq] at hm; exact lt_of_lt_of_le hm (Real.sum_le_exp_of_nonneg hx 11)

private lemma exp_lt_of_expUpperQuarter7 (x M : ℝ) (hx0 : 0 ≤ x) (hx4 : x ≤ 4)
    (hM : expUpperQuarter7 x < M) : Real.exp x < M := by
  have hy0 : 0 ≤ x / 4 := by linarith
  have habs : |x / 4| ≤ 1 := by rw [abs_of_nonneg hy0]; linarith
  have hdiff := (abs_sub_le_iff.mp (Real.exp_bound habs (by decide : 0 < 7))).1
  rw [abs_of_nonneg hy0] at hdiff
  have hsum : (∑ i ∈ Finset.range 7, (x / 4) ^ i / (Nat.factorial i : ℝ)) +
      (x / 4) ^ 7 * ((Nat.succ 7 : ℝ) / ((Nat.factorial 7 : ℝ) * 7)) =
      1 + (x / 4) + (x / 4) ^ 2 / 2 + (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24 +
        (x / 4) ^ 5 / 120 + (x / 4) ^ 6 / 720 + (x / 4) ^ 7 * (8 / 35280) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; ring
  have hexp4 : Real.exp x = (Real.exp (x / 4)) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hle : Real.exp x ≤ expUpperQuarter7 x := by
    rw [hexp4]; dsimp only [expUpperQuarter7]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith) 4
  exact lt_of_le_of_lt hle hM

private lemma wcSigmoid_gt_of_exp_lt {β z M : ℝ} (hexp : Real.exp (-β * z) < M) :
    1 / (1 + M) < wcSigmoid β z := by
  rw [wcSigmoid_eq]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

private lemma wcSigmoid_lt_of_exp_gt {β z m : ℝ} (hm : 0 ≤ m) (hexp : m < Real.exp (-β * z)) :
    wcSigmoid β z < 1 / (1 + m) := by
  rw [wcSigmoid_eq]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

private lemma log_Ioo_of_exp_bounds {r a b : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hb4 : b ≤ 4) (ha : r⁻¹ < expLower11 a) (hb : expUpperQuarter7 b < r⁻¹) :
    -a < Real.log r ∧ Real.log r < -b := by
  refine ⟨?_, ?_⟩
  · rw [← Real.log_exp (-a)]; refine Real.log_lt_log (Real.exp_pos (-a)) ?_
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos a) hr]; exact exp_gt_of_expLower11 a _ ha0 ha
  · rw [← Real.log_exp (-b)]; refine Real.log_lt_log hr ?_
    rw [Real.exp_neg, lt_inv_comm₀ hr (Real.exp_pos b)]
    exact exp_lt_of_expUpperQuarter7 b _ hb0 hb4 hb

private lemma arctan_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.arctan x < x := by
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope Real.arctan hx
    (fun t _ ↦ (Real.hasDerivAt_arctan t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (Real.hasDerivAt_arctan t).differentiableAt.differentiableWithinAt)
  rw [(Real.hasDerivAt_arctan c).deriv, Real.arctan_zero, sub_zero, sub_zero] at hc_eq
  have hc_pos : 0 < c := hc_mem.1
  have hslope : 1 / (1 + c ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith only [hc_pos]
  have hmul : Real.arctan x = (1 / (1 + c ^ 2)) * x := (div_eq_iff hx.ne').mp hc_eq.symm
  nlinarith only [hmul, hslope, hx]

private lemma sub_cube_div_three_lt_arctan_of_pos {x : ℝ} (hx : 0 < x) :
    x - x ^ 3 / 3 < Real.arctan x := by
  let g : ℝ → ℝ := fun t ↦ Real.arctan t - (t - t ^ 3 / 3)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t ^ 4 / (1 + t ^ 2)) t := by
    intro t
    have hpoly : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 3) (1 - 3 * t ^ 2 / 3) t :=
      (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)
    convert (Real.hasDerivAt_arctan t).sub hpoly using 1
    have hden : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hden]; ring
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g hx
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
  rw [(hg_deriv c).deriv, show g 0 = 0 by simp [g], sub_zero, sub_zero] at hc_eq
  have hc_pos : 0 < c := hc_mem.1
  have hmul : g x = (c ^ 4 / (1 + c ^ 2)) * x := (div_eq_iff hx.ne').mp hc_eq.symm
  have hgx_pos : 0 < g x := by
    rw [hmul]; exact mul_pos (div_pos (pow_pos hc_pos 4) (by positivity)) hx
  dsimp only [g] at hgx_pos; linarith

private lemma arctan_sub_arctan_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) / (1 + b ^ 2) ≤ Real.arctan b - Real.arctan a ∧
      Real.arctan b - Real.arctan a ≤ (b - a) / (1 + a ^ 2) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope Real.arctan hlt
      (fun t _ ↦ (Real.hasDerivAt_arctan t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (Real.hasDerivAt_arctan t).differentiableAt.differentiableWithinAt)
    rw [(Real.hasDerivAt_arctan c).deriv] at hc_eq
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hc_pos : 0 < c := lt_of_le_of_lt ha hc_mem.1
    have hmul : Real.arctan b - Real.arctan a = (b - a) * (1 / (1 + c ^ 2)) := by
      rw [mul_comm, ← div_eq_iff hba.ne']; exact hc_eq.symm
    have hlo : 1 / (1 + b ^ 2) ≤ 1 / (1 + c ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith only [hc_mem.2, hc_pos])
    have hhi : 1 / (1 + c ^ 2) ≤ 1 / (1 + a ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith only [ha, hc_mem.1])
    rw [hmul, div_eq_mul_one_div (b - a) (1 + b ^ 2), div_eq_mul_one_div (b - a) (1 + a ^ 2)]
    exact ⟨mul_le_mul_of_nonneg_left hlo hba.le, mul_le_mul_of_nonneg_left hhi hba.le⟩

private noncomputable def arctanRiemann (a b : ℝ) (N s : ℕ) : ℝ :=
  let h := (b - a) / (N : ℝ)
  ∑ k ∈ Finset.range N, h / (1 + (a + ((k + s : ℕ) : ℝ) * h) ^ 2)

private lemma arctan_sub_arctan_riemann {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (N : ℕ) (hN : 0 < N) :
    arctanRiemann a b N 1 ≤ Real.arctan b - Real.arctan a ∧
      Real.arctan b - Real.arctan a ≤ arctanRiemann a b N 0 := by
  dsimp only [arctanRiemann]
  set h : ℝ := (b - a) / (N : ℝ)
  have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  have hsum : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, h / (1 + (a + ((k + 1 : ℕ) : ℝ) * h) ^ 2)) ≤
        Real.arctan (a + (n : ℝ) * h) - Real.arctan a ∧
      Real.arctan (a + (n : ℝ) * h) - Real.arctan a ≤
        (∑ k ∈ Finset.range n, h / (1 + (a + (k : ℝ) * h) ^ 2)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hx0 : 0 ≤ a + (n : ℝ) * h := by positivity
      have hxy : a + (n : ℝ) * h ≤ a + ((n + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith only [hh]
      have hdiff : (a + ((n + 1 : ℕ) : ℝ) * h) - (a + (n : ℝ) * h) = h := by push_cast; ring
      have hb := arctan_sub_arctan_bounds hx0 hxy; rw [hdiff] at hb
      exact ⟨by linarith [ih.1, hb.1], by linarith [ih.2, hb.2]⟩
  have hend : a + (N : ℝ) * h = b := by
    dsimp only [h]; field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring
  have hN_res := hsum N; simp only [add_zero] at hN_res ⊢; rwa [hend] at hN_res

private lemma charPoly_zero_delay_re_neg {B : Matrix (Fin 2) (Fin 2) ℝ}
    {η₁ η₂ : ℂ} (hη₁ : η₁.re < 1) (hη₂ : η₂.re < 1)
    (hfac : ∀ τ : ℝ, ∀ z : ℂ,
      ODE.delayCharQuasipoly wcJac0Real B τ z =
        scalarCharPoly η₁ τ z * scalarCharPoly η₂ τ z) :
    ODE.IsDelayAsympStable wcJac0Real B 0 := by
  rw [ODE.isDelayAsympStable_iff]; intro z hz
  have hroot : ∀ {w : ℂ}, scalarCharPoly w 0 z = 0 → w.re < 1 → z.re < 0 := by
    intro w hw hre; rw [scalarCharPoly_def] at hw
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hw
    have hz_eq : z = w - 1 := by linear_combination hw
    rw [hz_eq, Complex.sub_re, Complex.one_re]; linarith
  rw [hfac 0 z, mul_eq_zero] at hz
  rcases hz with h1 | h2
  · exact hroot h1 hη₁
  · exact hroot h2 hη₂

private lemma norm_ofReal_gt_one_of_lt_neg_one {r : ℝ} (hr : r < -1) : 1 < ‖(r : ℂ)‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith

/-! ### 2. Rich Parameter Set (`richParams`, Table 3.1, Listing 3, Figs. 2, 4, 6, 7) -/

private lemma rich_g_anti : StrictAnti (fun u : ℝ ↦ wcSigmoid 60 (-3.5 * u + 0.2) - u) := by
  intro u₁ u₂ hu
  have hsig := wcSigmoid_strictMono (by norm_num : (0 : ℝ) < 60)
    (by linarith : -3.5 * u₂ + 0.2 < -3.5 * u₁ + 0.2)
  linarith

private lemma rich_g_lo_pos : (0.0694 : ℝ) < wcSigmoid 60 (-3.5 * 0.0694 + 0.2) := by
  have hexp_lt : Real.exp (-60 * (-3.5 * 0.0694 + 0.2)) < 13.4 := by
    rw [show -60 * (-3.5 * (0.0694 : ℝ) + 0.2) = 2.574 by norm_num]
    exact exp_lt_of_expUpperQuarter7 2.574 13.4 (by norm_num) (by norm_num)
      (by dsimp only [expUpperQuarter7]; norm_num)
  linarith [wcSigmoid_gt_of_exp_lt hexp_lt]

private lemma rich_g_hi_neg : wcSigmoid 60 (-3.5 * 0.0696 + 0.2) < (0.0696 : ℝ) := by
  have hexp_gt : (13.37 : ℝ) < Real.exp (-60 * (-3.5 * 0.0696 + 0.2)) := by
    rw [show -60 * (-3.5 * (0.0696 : ℝ) + 0.2) = 2.616 by norm_num]
    exact exp_gt_of_expLower11 2.616 13.37 (by norm_num) (by dsimp only [expLower11]; norm_num)
  linarith [wcSigmoid_lt_of_exp_gt (by norm_num : (0 : ℝ) ≤ 13.37) hexp_gt]

/-- Certified equilibrium enclosure for `richParams` (Table 3.1, Listing 3): any equilibrium
`(uStar, vStar)` satisfies `uStar = vStar` and `uStar ∈ (0.0694, 0.0696)` (`u* ≈ 0.0695`). -/
theorem richParams_equilibrium_bounds {uStar vStar : ℝ}
    (heq : IsWCEquilibrium richParams uStar vStar) :
    uStar = vStar ∧ uStar ∈ Set.Ioo (0.0694 : ℝ) (0.0696 : ℝ) := by
  obtain ⟨u₀, _, hu₀⟩ := exists_symm_isWCEquilibrium richParams richParams_isSymmetric
  obtain ⟨_, _, huniq⟩ := existsUnique_isWCEquilibrium_richParams
  have h1 : (uStar, vStar) = (u₀, u₀) :=
    (huniq (uStar, vStar) heq).trans (huniq (u₀, u₀) hu₀).symm
  have huv : uStar = vStar := (congrArg Prod.fst h1).trans (congrArg Prod.snd h1).symm
  subst huv
  have hfix : uStar = wcSigmoid 60 (-3.5 * uStar + 0.2) := by
    have hd := (isWCEquilibrium_diag_iff richParams_isSymmetric uStar).mp heq
    simp only [richParams_a, richParams_b, richParams_P, richParams_β] at hd
    convert hd using 2; ring
  have hlo : (0.0694 : ℝ) < uStar := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith [rich_g_lo_pos]
    · have hanti := rich_g_anti hlt; dsimp only at hanti; linarith [rich_g_lo_pos]
  have hhi : uStar < (0.0696 : ℝ) := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · linarith [rich_g_hi_neg]
    · have hanti := rich_g_anti hlt; dsimp only at hanti; linarith [rich_g_hi_neg]
  exact ⟨rfl, ⟨hlo, hhi⟩⟩

/-- Certified in-phase and anti-phase eigenvalue bounds for `richParams`:
`η_s ∈ (-13.601, -13.5625)` and `η_a ∈ (-33.031, -32.9375)`, both strictly less than `-1`. -/
theorem richParams_eig_bounds {uStar vStar : ℝ}
    (heq : IsWCEquilibrium richParams uStar vStar) :
    inPhaseEig richParams uStar ∈ Set.Ioo (-13.601 : ℝ) (-13.5625 : ℝ) ∧
      inPhaseEig richParams uStar < -1 ∧
      antiPhaseEig richParams uStar ∈ Set.Ioo (-33.031 : ℝ) (-32.9375 : ℝ) ∧
      antiPhaseEig richParams uStar < -1 := by
  obtain ⟨_, hu_lo, hu_hi⟩ := richParams_equilibrium_bounds heq
  have hk_lo : (3.875018 : ℝ) < 60 * uStar * (1 - uStar) := by nlinarith only [hu_lo, hu_hi]
  have hk_hi : 60 * uStar * (1 - uStar) < (3.885351 : ℝ) := by nlinarith only [hu_lo, hu_hi]
  have hs_eq : inPhaseEig richParams uStar = -3.5 * (60 * uStar * (1 - uStar)) := by
    rw [inPhaseEig_def]; simp only [richParams_a, richParams_b, richParams_β]; ring
  have ha_eq : antiPhaseEig richParams uStar = -8.5 * (60 * uStar * (1 - uStar)) := by
    rw [antiPhaseEig_def]; simp only [richParams_a, richParams_b, richParams_β]; ring
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩ <;> linarith

/-- Zero-delay asymptotic stability of the `richParams` equilibrium (`τ = 0`). -/
theorem richParams_zero_delay_stable {uStar vStar : ℝ}
    (heq : IsWCEquilibrium richParams uStar vStar) :
    ODE.IsDelayAsympStable wcJac0Real (wcJacDelayReal richParams uStar uStar) 0 := by
  obtain ⟨_, hs_lt, _, ha_lt⟩ := richParams_eig_bounds heq
  refine charPoly_zero_delay_re_neg ?_ ?_
    (delayCharQuasipoly_symmetric_eq_mul richParams richParams_isSymmetric uStar)
  · simp only [Complex.ofReal_re]; linarith
  · simp only [Complex.ofReal_re]; linarith

private lemma sub_cube_div_three_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    x - x ^ 3 / 3 ≤ y - y ^ 3 / 3 := by
  have hdiff : (y - y ^ 3 / 3) - (x - x ^ 3 / 3) =
      (y - x) * (1 - (y ^ 2 + y * x + x ^ 2) / 3) := by ring
  have hsq : y ^ 2 + y * x + x ^ 2 ≤ 3 := by nlinarith only [hx, hxy, hy1]
  have hprod : 0 ≤ (y - x) * (1 - (y ^ 2 + y * x + x ^ 2) / 3) :=
    mul_nonneg (sub_nonneg.mpr hxy) (by linarith)
  linarith

private lemma neg_real_hopfDelay0_bounds {r lo hi ω_lo ω_hi inv_lo inv_hi tan_lo tau_lo tau_hi : ℝ}
    (hr : r < -1) (hr_lo : lo < r) (hr_hi : r < hi) (hhi : hi < 0)
    (hω_lo_pos : 0 < ω_lo) (hω_hi_pos : 0 < ω_hi)
    (hinv_lo_pos : 0 < inv_lo) (hinv_hi_le : inv_hi ≤ 1)
    (htau_lo_pos : 0 < tau_lo) (htau_hi_pos : 0 < tau_hi)
    (hω_lo_sq : ω_lo ^ 2 ≤ hi ^ 2 - 1) (hω_hi_sq : lo ^ 2 - 1 ≤ ω_hi ^ 2)
    (hinv_lo_mul : inv_lo * ω_hi ≤ 1) (hinv_hi_mul : 1 ≤ inv_hi * ω_lo)
    (htan_lo_le : tan_lo ≤ inv_lo - inv_hi ^ 3 / 3)
    (htau_lo_mul : tau_lo * ω_hi ≤ 3.14 / 2 + tan_lo)
    (htau_hi_mul : 3.1416 / 2 + inv_hi ≤ tau_hi * ω_lo) :
    hopfDelay (r : ℂ) 0 ∈ Set.Ioo tau_lo tau_hi := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hnsq : Complex.normSq (r : ℂ) = r ^ 2 := by rw [Complex.normSq_ofReal, sq]
  have hω_sq : hopfFreq (r : ℂ) ^ 2 = r ^ 2 - 1 := by
    rw [hopfFreq_def, hnsq, Real.sq_sqrt (by nlinarith only [hr])]
  have hω_nn : 0 ≤ hopfFreq (r : ℂ) := hopfFreq_nonneg _
  have hω_lo : ω_lo < hopfFreq (r : ℂ) := by
    nlinarith only [hr_lo, hr_hi, hhi, hω_lo_pos, hω_lo_sq, hω_sq, hω_nn]
  have hω_hi : hopfFreq (r : ℂ) < ω_hi := by
    nlinarith only [hr_lo, hr_hi, hhi, hω_hi_pos, hω_hi_sq, hω_sq, hω_nn]
  have hinv_hi_pos : 0 < inv_hi := by nlinarith only [hω_lo_pos, hinv_hi_mul]
  have hinv_lo : inv_lo < 1 / hopfFreq (r : ℂ) := by
    rw [lt_div_iff₀ (by linarith)]; nlinarith only [hinv_lo_pos, hinv_lo_mul, hω_hi]
  have hinv_hi : 1 / hopfFreq (r : ℂ) < inv_hi := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith only [hinv_hi_pos, hinv_hi_mul, hω_lo]
  have htan_inv_lo : tan_lo < Real.arctan (1 / hopfFreq (r : ℂ)) := by
    have hb := sub_cube_div_three_lt_arctan_of_pos (by linarith : (0 : ℝ) < 1 / hopfFreq (r : ℂ))
    have hmono := sub_cube_div_three_mono hinv_lo_pos.le hinv_lo.le (le_trans hinv_hi.le hinv_hi_le)
    have hpow : (1 / hopfFreq (r : ℂ)) ^ 3 ≤ inv_hi ^ 3 :=
      pow_le_pow_left₀ (by linarith) hinv_hi.le 3
    linarith
  have htan_inv_hi : Real.arctan (1 / hopfFreq (r : ℂ)) < inv_hi :=
    lt_trans (arctan_lt_self_of_pos (by linarith)) hinv_hi
  have htan : Real.arctan (hopfFreq (r : ℂ)) =
      Real.pi / 2 - Real.arctan (1 / hopfFreq (r : ℂ)) := by
    have h1 := Real.arctan_inv_of_pos (by linarith : (0 : ℝ) < hopfFreq (r : ℂ))
    rw [one_div]; linarith
  have hτ_eq : hopfDelay (r : ℂ) 0 =
      (Real.pi / 2 + Real.arctan (1 / hopfFreq (r : ℂ))) / hopfFreq (r : ℂ) := by
    rw [hopfDelay_def, (hopfDelay_real_lt_neg_one_arg hr).1, htan]
    simp only [Int.cast_zero, mul_zero, add_zero]; congr 1; ring
  refine ⟨?_, ?_⟩
  · rw [hτ_eq, lt_div_iff₀ (by linarith)]
    nlinarith only [hpi_lo, htan_inv_lo, hω_hi, htau_lo_mul, htau_lo_pos]
  · rw [hτ_eq, div_lt_iff₀ (by linarith)]
    nlinarith only [hpi_hi, htan_inv_hi, hω_lo, htau_hi_mul, htau_hi_pos]

/-- Certified Hopf delay bounds for `richParams` (Listing 3, Table 3.1): the anti-phase Hopf
delay lies in `(0.0480, 0.0492)` (`τ ≈ 0.0486`) and precedes the in-phase Hopf delay in
`(0.1205, 0.1225)` (`τ ≈ 0.121`). -/
theorem richParams_hopfDelays_bounds {uStar vStar : ℝ}
    (heq : IsWCEquilibrium richParams uStar vStar) :
    hopfDelay (antiPhaseEig richParams uStar : ℂ) 0 ∈ Set.Ioo (0.0480 : ℝ) (0.0492 : ℝ) ∧
      hopfDelay (inPhaseEig richParams uStar : ℂ) 0 ∈ Set.Ioo (0.1205 : ℝ) (0.1225 : ℝ) ∧
      0 < hopfDelay (antiPhaseEig richParams uStar : ℂ) 0 ∧
      hopfDelay (antiPhaseEig richParams uStar : ℂ) 0 <
        hopfDelay (inPhaseEig richParams uStar : ℂ) 0 := by
  obtain ⟨⟨hs_lo, hs_hi⟩, hs_lt, ⟨ha_lo, ha_hi⟩, ha_lt⟩ := richParams_eig_bounds heq
  have hτa := neg_real_hopfDelay0_bounds ha_lt ha_lo ha_hi (by norm_num)
    (ω_lo := 32.922) (ω_hi := 33.016) (inv_lo := 0.03028) (inv_hi := 0.03038)
    (tan_lo := 0.03027) (tau_lo := 0.0480) (tau_hi := 0.0492) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hτs := neg_real_hopfDelay0_bounds hs_lt hs_lo hs_hi (by norm_num)
    (ω_lo := 13.525) (ω_hi := 13.565) (inv_lo := 0.07371) (inv_hi := 0.07394)
    (tan_lo := 0.07357) (tau_lo := 0.1205) (tau_hi := 0.1225) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hτa, hτs, by linarith [hτa.1], by linarith [hτa.2, hτs.1]⟩

private lemma neg_real_hopfDelay_neg_of_lt_zero {r : ℝ} (hr : r < -1) {j : ℤ} (hj : j < 0) :
    hopfDelay (r : ℂ) j < 0 := by
  have hω : 0 < hopfFreq (r : ℂ) :=
    (hopfFreq_pos_iff (r : ℂ)).mpr (norm_ofReal_gt_one_of_lt_neg_one hr)
  have hatan : 0 < Real.arctan (hopfFreq (r : ℂ)) := Real.arctan_pos.mpr hω
  have hj_le : (j : ℝ) ≤ -1 := by
    have h : (j : ℝ) ≤ ((-1 : ℤ) : ℝ) := Int.cast_le.mpr (by omega); norm_num at h; exact h
  rw [hopfDelay_def, (hopfDelay_real_lt_neg_one_arg hr).1]
  refine div_neg_of_neg_of_pos ?_ hω
  nlinarith only [Real.pi_pos, hatan, hj_le]

/-- Pre-Hopf asymptotic stability for `richParams`: the equilibrium is asymptotically stable for
every delay `0 ≤ τ < hopfDelay (antiPhaseEig richParams uStar : ℂ) 0`. -/
theorem richParams_stable_below_hopf {uStar vStar : ℝ}
    (heq : IsWCEquilibrium richParams uStar vStar) :
    ∀ τ ∈ Set.Ico (0 : ℝ) (hopfDelay (antiPhaseEig richParams uStar : ℂ) 0),
      ODE.IsDelayAsympStable wcJac0Real (wcJacDelayReal richParams uStar uStar) τ := by
  obtain ⟨_, hs_lt, _, ha_lt⟩ := richParams_eig_bounds heq
  obtain ⟨_, _, _, hτ_lt⟩ := richParams_hopfDelays_bounds heq
  have hbr : ∀ {r : ℝ}, r < -1 → hopfDelay (antiPhaseEig richParams uStar : ℂ) 0 ≤
      hopfDelay (r : ℂ) 0 → ∀ τ ∈ Set.Ico (0 : ℝ) (hopfDelay (antiPhaseEig richParams uStar : ℂ) 0),
      ∀ j : ℤ, τ ≠ hopfDelay (r : ℂ) j := by
    intro r hr h0 τ hτ j
    by_cases hj : 0 ≤ j
    · have hmono := (hopfDelay_strictMono (norm_ofReal_gt_one_of_lt_neg_one hr)).monotone hj
      linarith [hτ.2]
    · push Not at hj; linarith [hτ.1, neg_real_hopfDelay_neg_of_lt_zero hr hj]
  exact isDelayAsympStable_of_no_real_hopf_before (richParams_zero_delay_stable heq)
    (delayCharQuasipoly_symmetric_eq_mul richParams richParams_isSymmetric uStar)
    (hbr hs_lt hτ_lt.le) (hbr ha_lt le_rfl)

/-- Post-Hopf instability for `richParams`: for every delay strictly above the first anti-phase
Hopf delay, the equilibrium is unstable. -/
theorem richParams_unstable_above_hopf {uStar vStar : ℝ}
    (heq : IsWCEquilibrium richParams uStar vStar) :
    ∀ τ : ℝ, hopfDelay (antiPhaseEig richParams uStar : ℂ) 0 < τ →
      ¬ ODE.IsDelayAsympStable wcJac0Real (wcJacDelayReal richParams uStar uStar) τ := by
  obtain ⟨_, _, _, ha_lt⟩ := richParams_eig_bounds heq
  obtain ⟨_, _, hτa_pos, _⟩ := richParams_hopfDelays_bounds heq
  have hdet : (1 - wcJacDelayReal richParams uStar uStar).det ≠ 0 :=
    (delayCharQuasipoly_wcJac0_eval_zero_iff _ 0).not.mp
      (ODE.isDelayAsympStable_zero_eval_zero_ne_zero (richParams_zero_delay_stable heq) 0)
  exact not_isDelayAsympStable_forall_gt_hopfDelay_right hdet
    (delayCharQuasipoly_symmetric_eq_mul richParams richParams_isSymmetric uStar)
    (norm_ofReal_gt_one_of_lt_neg_one ha_lt) hτa_pos.le

/-- Delay-dependent stability of the `richParams` equilibrium. -/
theorem richParams_isDelayDepStable {uStar vStar : ℝ}
    (heq : IsWCEquilibrium richParams uStar vStar) :
    ODE.IsDelayDepStable wcJac0Real (wcJacDelayReal richParams uStar uStar) := by
  obtain ⟨_, _, _, ha_lt⟩ := richParams_eig_bounds heq
  obtain ⟨_, _, hτa_pos, _⟩ := richParams_hopfDelays_bounds heq
  exact isDelayDepStable_of_factored_hopfDelay_right (richParams_zero_delay_stable heq)
    (delayCharQuasipoly_symmetric_eq_mul richParams richParams_isSymmetric uStar)
    (norm_ofReal_gt_one_of_lt_neg_one ha_lt) hτa_pos.le

/-- Concrete delay evaluations for `richParams`: asymptotically stable at `τ = 0.04` and
unstable at `τ = 0.05` (`Listing 3`), `τ = 0.055` (`Fig. 4(a)`), `τ = 0.060` (`Fig. 7(a)`),
`τ = 0.064`, `τ = 0.068`, `τ = 0.0735`, and `τ = 0.1` (`Fig. 7`). -/
theorem richParams_sample_delays {uStar vStar : ℝ}
    (heq : IsWCEquilibrium richParams uStar vStar) :
    ODE.IsDelayAsympStable wcJac0Real (wcJacDelayReal richParams uStar uStar) 0.04 ∧
      ¬ ODE.IsDelayAsympStable wcJac0Real (wcJacDelayReal richParams uStar uStar) 0.05 ∧
      ¬ ODE.IsDelayAsympStable wcJac0Real (wcJacDelayReal richParams uStar uStar) 0.055 ∧
      ¬ ODE.IsDelayAsympStable wcJac0Real (wcJacDelayReal richParams uStar uStar) 0.060 ∧
      ¬ ODE.IsDelayAsympStable wcJac0Real (wcJacDelayReal richParams uStar uStar) 0.064 ∧
      ¬ ODE.IsDelayAsympStable wcJac0Real (wcJacDelayReal richParams uStar uStar) 0.068 ∧
      ¬ ODE.IsDelayAsympStable wcJac0Real (wcJacDelayReal richParams uStar uStar) 0.0735 ∧
      ¬ ODE.IsDelayAsympStable wcJac0Real (wcJacDelayReal richParams uStar uStar) 0.1 := by
  obtain ⟨⟨hτa_lo, hτa_hi⟩, _, _, _⟩ := richParams_hopfDelays_bounds heq
  have hstab := richParams_stable_below_hopf heq
  have hunst := richParams_unstable_above_hopf heq
  exact ⟨hstab 0.04 ⟨by norm_num, by linarith⟩, hunst 0.05 (by linarith),
    hunst 0.055 (by linarith), hunst 0.060 (by linarith), hunst 0.064 (by linarith),
    hunst 0.068 (by linarith), hunst 0.0735 (by linarith), hunst 0.1 (by linarith)⟩

/-! ### 3. Gentle Parameter Set (`gentleParams`, Table 3.1, Listings 1--2, Remark 3.1, Section 4) -/

private noncomputable def gentleRed (v : ℝ) : ℝ :=
  wcSigmoid 1 (Real.log (v / (1 - v)) - 12 * v + 2) -
    (Real.log (v / (1 - v)) - 2 * v + 4) / 10

private lemma gentle_eq_to_red {u v : ℝ} (heq : IsWCEquilibrium gentleParams u v) :
    v ∈ Set.Ioo (0 : ℝ) 1 ∧
      u = (Real.log (v / (1 - v)) - 2 * v + 4) / 10 ∧
      gentleRed v = 0 := by
  obtain ⟨hu, hv⟩ := (isWCEquilibrium_def gentleParams u v).mp heq
  simp only [gentleParams_a, gentleParams_b, gentleParams_c, gentleParams_d,
    gentleParams_P, gentleParams_Q, gentleParams_β] at hu hv
  have hv_pos : 0 < v := hv ▸ wcSigmoid_pos 1 _
  have hv_lt : v < 1 := hv ▸ wcSigmoid_lt_one 1 _
  have hpos : 0 < 1 + Real.exp (-1 * (10 * u + 2 * v + -4)) := by positivity
  have hv_prod : v + v * Real.exp (-1 * (10 * u + 2 * v + -4)) = 1 := by
    have hv' := hv; rw [wcSigmoid_eq] at hv'; field_simp [ne_of_gt hpos] at hv'
    rw [show -1 * (10 * u + 2 * v + -4) = -(10 * u + v * 2 + -4) by ring]; linear_combination hv'
  have hexp_neg : Real.exp (-(10 * u + 2 * v - 4)) = (1 - v) / v := by
    rw [show -(10 * u + 2 * v - 4) = -1 * (10 * u + 2 * v + -4) by ring,
      eq_div_iff (ne_of_gt hv_pos)]; linear_combination hv_prod
  have hexp : v / (1 - v) = Real.exp (10 * u + 2 * v - 4) := by
    rw [← inv_inv (Real.exp (10 * u + 2 * v - 4)), ← Real.exp_neg, hexp_neg, inv_div]
  have hlog : Real.log (v / (1 - v)) = 10 * u + 2 * v - 4 := by rw [hexp, Real.log_exp]
  have hu_eq : u = (Real.log (v / (1 - v)) - 2 * v + 4) / 10 := by linarith
  have harg : 10 * u + -10 * v + -2 = Real.log (v / (1 - v)) - 12 * v + 2 := by linarith
  refine ⟨⟨hv_pos, hv_lt⟩, hu_eq, ?_⟩
  dsimp only [gentleRed]; rw [← hu_eq, ← harg, ← hu, sub_self]

private lemma gentle_hasDerivAt_red {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    HasDerivAt gentleRed
      (let s := wcSigmoid 1 (Real.log (v / (1 - v)) - 12 * v + 2)
       s * (1 - s) * (1 / (v * (1 - v)) - 12) - (1 / (v * (1 - v)) - 2) / 10) v := by
  have h1v : 0 < 1 - v := sub_pos.mpr hv1
  have hquot : HasDerivAt (fun x : ℝ ↦ x / (1 - x))
      ((1 * (1 - v) - v * (-1)) / (1 - v) ^ 2) v :=
    (hasDerivAt_id v).div ((hasDerivAt_id v).const_sub 1) (ne_of_gt h1v)
  have hlog_comp := (Real.hasDerivAt_log (ne_of_gt (div_pos hv0 h1v))).comp v hquot
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / (1 - x))) (1 / (v * (1 - v))) v := by
    have hval : (v / (1 - v))⁻¹ * ((1 * (1 - v) - v * (-1)) / (1 - v) ^ 2) =
        1 / (v * (1 - v)) := by field_simp [ne_of_gt hv0, ne_of_gt h1v]; ring
    rwa [hval] at hlog_comp
  have hz1 : HasDerivAt (fun x : ℝ ↦ Real.log (x / (1 - x)) - 12 * x + 2)
      (1 / (v * (1 - v)) - 12) v := by
    simpa using (hlog.sub ((hasDerivAt_id v).const_mul 12)).add_const 2
  have hz2 : HasDerivAt (fun x : ℝ ↦ (Real.log (x / (1 - x)) - 2 * x + 4) / 10)
      ((1 / (v * (1 - v)) - 2) / 10) v := by
    simpa using (((hlog.sub ((hasDerivAt_id v).const_mul 2)).add_const 4).div_const 10)
  convert ((hasDerivAt_wcSigmoid 1 _).comp v hz1).sub hz2 using 1
  · rfl
  · dsimp only; ring

private lemma gentle_strictAntiOn_red : StrictAntiOn gentleRed (Set.Ioo (0.1 : ℝ) 0.9) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0.1 0.9) ?_ ?_
  · intro v hv
    exact (gentle_hasDerivAt_red (by linarith [hv.1])
      (by linarith [hv.2])).continuousAt.continuousWithinAt
  · intro v hv; rw [interior_Ioo] at hv
    rw [(gentle_hasDerivAt_red (by linarith [hv.1]) (by linarith [hv.2])).deriv]; dsimp only
    have hprod_gt : (0.09 : ℝ) < v * (1 - v) := by nlinarith only [hv.1, hv.2]
    have hW_lt : 1 / (v * (1 - v)) < 12 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have hW_ge : (4 : ℝ) ≤ 1 / (v * (1 - v)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [sq_nonneg (v - 1 / 2)]
    have hterm1 : wcSigmoid 1 (Real.log (v / (1 - v)) - 12 * v + 2) *
        (1 - wcSigmoid 1 (Real.log (v / (1 - v)) - 12 * v + 2)) *
        (1 / (v * (1 - v)) - 12) < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos (wcSigmoid_pos _ _) (sub_pos.mpr (wcSigmoid_lt_one _ _))) (sub_neg.mpr hW_lt)
    linarith

private lemma gentle_log_lo_bounds :
    (-1.86826 : ℝ) < Real.log ((0.13375 : ℝ) / (1 - 0.13375)) ∧
      Real.log ((0.13375 : ℝ) / (1 - 0.13375)) < (-1.86814 : ℝ) :=
  log_Ioo_of_exp_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [expLower11]; norm_num) (by dsimp only [expUpperQuarter7]; norm_num)

private lemma gentle_log_hi_bounds :
    (-1.86740 : ℝ) < Real.log ((0.13385 : ℝ) / (1 - 0.13385)) ∧
      Real.log ((0.13385 : ℝ) / (1 - 0.13385)) < (-1.86728 : ℝ) :=
  log_Ioo_of_exp_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [expLower11]; norm_num) (by dsimp only [expUpperQuarter7]; norm_num)

private lemma gentle_red_lo_pos : 0 < gentleRed 0.13375 := by
  obtain ⟨hlog_lo, hlog_hi⟩ := gentle_log_lo_bounds
  have hexp_lt :
      Real.exp (-1 * (Real.log ((0.13375 : ℝ) / (1 - 0.13375)) - 12 * 0.13375 + 2)) <
        4.36355 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith))
      (exp_lt_of_expUpperQuarter7 1.47326 4.36355 (by norm_num) (by norm_num)
        (by dsimp only [expUpperQuarter7]; norm_num))
  have hsig := wcSigmoid_gt_of_exp_lt hexp_lt
  dsimp only [gentleRed]; linarith

private lemma gentle_red_hi_neg : gentleRed 0.13385 < 0 := by
  obtain ⟨hlog_lo, hlog_hi⟩ := gentle_log_hi_bounds
  have hexp_gt : (4.36425 : ℝ) <
      Real.exp (-1 * (Real.log ((0.13385 : ℝ) / (1 - 0.13385)) - 12 * 0.13385 + 2)) :=
    lt_of_lt_of_le (exp_gt_of_expLower11 1.47348 4.36425 (by norm_num)
        (by dsimp only [expLower11]; norm_num))
      (Real.exp_le_exp.mpr (by linarith))
  have hsig := wcSigmoid_lt_of_exp_gt (by norm_num : (0 : ℝ) ≤ 4.36425) hexp_gt
  dsimp only [gentleRed]; linarith

private lemma gentleParams_equilibrium_tight_bounds {uStar vStar : ℝ}
    (heq : IsWCEquilibrium gentleParams uStar vStar) :
    uStar ∈ Set.Ioo (0.186404 : ℝ) (0.186522 : ℝ) ∧
      vStar ∈ Set.Ioo (0.13375 : ℝ) (0.13385 : ℝ) := by
  obtain ⟨hv_mem, hu_eq, hred⟩ := gentle_eq_to_red heq
  obtain ⟨hu_raw, hv_raw⟩ := (isWCEquilibrium_def gentleParams uStar vStar).mp heq
  simp only [gentleParams_a, gentleParams_b, gentleParams_c, gentleParams_d,
    gentleParams_P, gentleParams_Q, gentleParams_β] at hu_raw hv_raw
  have hu_pos : 0 < uStar := hu_raw ▸ wcSigmoid_pos 1 _
  have hv_wide : vStar ∈ Set.Ioo (0.1 : ℝ) 0.9 := by
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      have hstep : ∀ c M : ℝ, 0 ≤ c → c ≤ 3 → c ≤ 10 * uStar →
          expUpperQuarter7 (3 - c) < M → 10 / (1 + M) < 10 * uStar := by
        intro c M hc0 hc3 hcu hM
        have hMpos : 0 < M := lt_of_le_of_lt (by dsimp only [expUpperQuarter7]; positivity) hM
        have hexp : Real.exp (-1 * (10 * uStar + -10 * vStar + -2)) < M :=
          lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith))
            (exp_lt_of_expUpperQuarter7 (3 - c) M (by linarith) (by linarith) hM)
        have hsig := wcSigmoid_gt_of_exp_lt hexp
        rw [← hu_raw] at hsig; rw [div_lt_iff₀ (by linarith)] at hsig ⊢; linarith
      have h1 : (0.47 : ℝ) < 10 * uStar := lt_trans (by norm_num)
        (hstep 0 20.1 (by norm_num) (by norm_num) (by linarith)
          (by dsimp only [expUpperQuarter7]; norm_num))
      have h2 : (0.73 : ℝ) < 10 * uStar := lt_trans (by norm_num)
        (hstep 0.47 12.6 (by norm_num) (by norm_num) h1.le
          (by dsimp only [expUpperQuarter7]; norm_num))
      have h3 : (0.93 : ℝ) < 10 * uStar := lt_trans (by norm_num)
        (hstep 0.73 9.7 (by norm_num) (by norm_num) h2.le
          (by dsimp only [expUpperQuarter7]; norm_num))
      have h4 : (1.11 : ℝ) < 10 * uStar := lt_trans (by norm_num)
        (hstep 0.93 7.93 (by norm_num) (by norm_num) h3.le
          (by dsimp only [expUpperQuarter7]; norm_num))
      have h5 : (1.31 : ℝ) < 10 * uStar := lt_trans (by norm_num)
        (hstep 1.11 6.62 (by norm_num) (by norm_num) h4.le
          (by dsimp only [expUpperQuarter7]; norm_num))
      have h6 : (1.55 : ℝ) < 10 * uStar := lt_trans (by norm_num)
        (hstep 1.31 5.42 (by norm_num) (by norm_num) h5.le
          (by dsimp only [expUpperQuarter7]; norm_num))
      have h7 : (1.897 : ℝ) < 10 * uStar := lt_trans (by norm_num)
        (hstep 1.55 4.27 (by norm_num) (by norm_num) h6.le
          (by dsimp only [expUpperQuarter7]; norm_num))
      have hexp_v : Real.exp (-1 * (10 * uStar + 2 * vStar + -4)) < 8.2 :=
        lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith [hv_mem.1]))
          (exp_lt_of_expUpperQuarter7 2.103 8.2 (by norm_num) (by norm_num)
            (by dsimp only [expUpperQuarter7]; norm_num))
      linarith [wcSigmoid_gt_of_exp_lt hexp_v]
    · by_contra hge; push Not at hge
      have h1v : 0 < 1 - vStar := sub_pos.mpr hv_mem.2
      have hdiv : (0.9 : ℝ) / (1 - 0.9) ≤ vStar / (1 - vStar) := by
        rw [div_le_div_iff₀ (by norm_num) h1v]; linarith
      have hexp_lt : Real.exp 2.19 < (0.9 : ℝ) / (1 - 0.9) :=
        exp_lt_of_expUpperQuarter7 2.19 _ (by norm_num) (by norm_num)
          (by dsimp only [expUpperQuarter7]; norm_num)
      have hlog_gt : (2.19 : ℝ) < Real.log (vStar / (1 - vStar)) := by
        rw [← Real.log_exp 2.19]
        exact Real.log_lt_log (Real.exp_pos 2.19) (lt_of_lt_of_le hexp_lt hdiv)
      have hu_lt1 : uStar < 1 := hu_raw ▸ wcSigmoid_lt_one _ _
      have hu_lt_sig : uStar < wcSigmoid 1 (-1) := by
        rw [hu_raw]; exact wcSigmoid_strictMono zero_lt_one (by linarith)
      have hexp1 : (2.7 : ℝ) < Real.exp (-1 * (-1 : ℝ)) := by
        rw [show -1 * (-1 : ℝ) = 1 by ring]; linarith [Real.exp_one_gt_d9]
      linarith [wcSigmoid_lt_of_exp_gt (by norm_num : (0 : ℝ) ≤ 2.7) hexp1, hv_mem.2]
  have hv_lo : (0.13375 : ℝ) < vStar := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith [gentle_red_lo_pos]
    · have := gentle_strictAntiOn_red hv_wide ⟨by norm_num, by norm_num⟩ hlt
      linarith [gentle_red_lo_pos]
  have hv_hi : vStar < (0.13385 : ℝ) := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · linarith [gentle_red_hi_neg]
    · have := gentle_strictAntiOn_red ⟨by norm_num, by norm_num⟩ hv_wide hlt
      linarith [gentle_red_hi_neg]
  have h1v : 0 < 1 - vStar := sub_pos.mpr hv_mem.2
  have hdiv_lo : (0.13375 : ℝ) / (1 - 0.13375) < vStar / (1 - vStar) := by
    rw [div_lt_div_iff₀ (by norm_num) h1v]; linarith
  have hdiv_hi : vStar / (1 - vStar) < (0.13385 : ℝ) / (1 - 0.13385) := by
    rw [div_lt_div_iff₀ h1v (by norm_num)]; linarith
  have hlog_lo : (-1.86826 : ℝ) < Real.log (vStar / (1 - vStar)) :=
    lt_trans gentle_log_lo_bounds.1 (Real.log_lt_log (by norm_num) hdiv_lo)
  have hlog_hi : Real.log (vStar / (1 - vStar)) < (-1.86728 : ℝ) :=
    lt_trans (Real.log_lt_log (div_pos hv_mem.1 h1v) hdiv_hi) gentle_log_hi_bounds.2
  refine ⟨⟨?_, ?_⟩, ⟨hv_lo, hv_hi⟩⟩ <;> linarith

/-- Certified equilibrium enclosure for `gentleParams` (Table 3.1, Remark 3.1): any equilibrium
`(uStar, vStar)` satisfies `uStar ∈ (0.1860, 0.1870)` and `vStar ∈ (0.1333, 0.1343)`
(`(u*, v*) ≈ (0.1864, 0.1338)`). -/
theorem gentleParams_equilibrium_bounds {uStar vStar : ℝ}
    (heq : IsWCEquilibrium gentleParams uStar vStar) :
    uStar ∈ Set.Ioo (0.1860 : ℝ) (0.1870 : ℝ) ∧
      vStar ∈ Set.Ioo (0.1333 : ℝ) (0.1343 : ℝ) := by
  obtain ⟨⟨hu_lo, hu_hi⟩, ⟨hv_lo, hv_hi⟩⟩ := gentleParams_equilibrium_tight_bounds heq
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma gentleParams_tr_det_tight_bounds {uStar vStar : ℝ}
    (heq : IsWCEquilibrium gentleParams uStar vStar) :
    let B := wcJacDelayReal gentleParams uStar vStar
    (B 0 0 + B 1 1) ∈ Set.Ioo (1.7482 : ℝ) (1.7492 : ℝ) ∧
      (B 0 0 * B 1 1 - B 0 1 * B 1 0) ∈ Set.Ioo (2.1085 : ℝ) (2.1110 : ℝ) := by
  intro B
  obtain ⟨⟨hu_lo, hu_hi⟩, ⟨hv_lo, hv_hi⟩⟩ := gentleParams_equilibrium_tight_bounds heq
  have hku_lo : (0.151657 : ℝ) < uStar * (1 - uStar) := by nlinarith only [hu_lo, hu_hi]
  have hku_hi : uStar * (1 - uStar) < (0.151732 : ℝ) := by nlinarith only [hu_lo, hu_hi]
  have hkv_lo : (0.115860 : ℝ) < vStar * (1 - vStar) := by nlinarith only [hv_lo, hv_hi]
  have hkv_hi : vStar * (1 - vStar) < (0.115935 : ℝ) := by nlinarith only [hv_lo, hv_hi]
  have htr_eq : B 0 0 + B 1 1 = 10 * (uStar * (1 - uStar)) + 2 * (vStar * (1 - vStar)) := by
    dsimp only [B]; rw [wcJacDelayReal_00, wcJacDelayReal_11]
    simp only [gentleParams_a, gentleParams_d, gentleParams_β]; ring
  have hdet_eq : B 0 0 * B 1 1 - B 0 1 * B 1 0 =
      120 * (uStar * (1 - uStar)) * (vStar * (1 - vStar)) := by
    dsimp only [B]; rw [wcJacDelayReal_00, wcJacDelayReal_01, wcJacDelayReal_10, wcJacDelayReal_11]
    simp only [gentleParams_a, gentleParams_b, gentleParams_c, gentleParams_d, gentleParams_β]; ring
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩⟩ <;>
    · rw [hdet_eq]; nlinarith only [hku_lo, hku_hi, hkv_lo, hkv_hi]

private lemma gentleParams_eta_tight_bounds {uStar vStar : ℝ}
    (heq : IsWCEquilibrium gentleParams uStar vStar) {η : ℂ} (hη_im : 0 < η.im)
    (htr : η + starRingEnd ℂ η =
      ((wcJacDelayReal gentleParams uStar vStar 0 0 +
        wcJacDelayReal gentleParams uStar vStar 1 1 : ℝ) : ℂ))
    (hdet : η * starRingEnd ℂ η =
      ((wcJacDelayReal gentleParams uStar vStar 0 0 *
        wcJacDelayReal gentleParams uStar vStar 1 1 -
        wcJacDelayReal gentleParams uStar vStar 0 1 *
        wcJacDelayReal gentleParams uStar vStar 1 0 : ℝ) : ℂ)) :
    η.re ∈ Set.Ioo (0.8741 : ℝ) (0.8746 : ℝ) ∧
      η.im ∈ Set.Ioo (1.1591 : ℝ) (1.1606 : ℝ) ∧
      Complex.normSq η ∈ Set.Ioo (2.1085 : ℝ) (2.1110 : ℝ) := by
  obtain ⟨⟨htr_lo, htr_hi⟩, ⟨hdet_lo, hdet_hi⟩⟩ := gentleParams_tr_det_tight_bounds heq
  have htr_re := congrArg Complex.re htr
  simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re] at htr_re
  have hdet_re := congrArg Complex.re hdet
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re] at hdet_re
  have hnsq_eq : Complex.normSq η =
      wcJacDelayReal gentleParams uStar vStar 0 0 *
        wcJacDelayReal gentleParams uStar vStar 1 1 -
      wcJacDelayReal gentleParams uStar vStar 0 1 *
        wcJacDelayReal gentleParams uStar vStar 1 0 := by
    rw [Complex.normSq_apply]; linarith [hdet_re]
  have hre_lo : (0.8741 : ℝ) < η.re := by linarith
  have hre_hi : η.re < (0.8746 : ℝ) := by linarith
  have him_sq : η.im ^ 2 = Complex.normSq η - η.re ^ 2 := by rw [Complex.normSq_apply]; ring
  exact ⟨⟨hre_lo, hre_hi⟩,
    ⟨by nlinarith only [hη_im, hre_lo, hre_hi, hnsq_eq, hdet_lo, him_sq],
     by nlinarith only [hη_im, hre_lo, hre_hi, hnsq_eq, hdet_hi, him_sq]⟩,
    ⟨by linarith, by linarith⟩⟩

/-- Certified delayed Jacobian spectrum bounds for `gentleParams` (Table 3.1, Remark 3.1):
`B = wcJacDelayReal gentleParams uStar vStar` has trace in `(1.745, 1.753)`, determinant in
`(2.100, 2.119)`, negative discriminant, and complex conjugate eigenvalues `η, starRingEnd ℂ η`
with `η.im > 0`, `η.re ∈ (0.8725, 0.8765)`, `η.im ∈ (1.153, 1.167)`, and `1 < ‖η‖`
(`η ≈ 0.874 ± 1.160i`). -/
theorem gentleParams_spectrum_bounds {uStar vStar : ℝ}
    (heq : IsWCEquilibrium gentleParams uStar vStar) :
    let B := wcJacDelayReal gentleParams uStar vStar
    (B 0 0 + B 1 1) ∈ Set.Ioo (1.745 : ℝ) (1.753 : ℝ) ∧
      (B 0 0 * B 1 1 - B 0 1 * B 1 0) ∈ Set.Ioo (2.100 : ℝ) (2.119 : ℝ) ∧
      (B 0 0 + B 1 1) ^ 2 - 4 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) < 0 ∧
      ∃ η : ℂ, 0 < η.im ∧
        η + starRingEnd ℂ η = ((B 0 0 + B 1 1 : ℝ) : ℂ) ∧
        η * starRingEnd ℂ η = ((B 0 0 * B 1 1 - B 0 1 * B 1 0 : ℝ) : ℂ) ∧
        η.re ∈ Set.Ioo (0.8725 : ℝ) (0.8765 : ℝ) ∧
        η.im ∈ Set.Ioo (1.153 : ℝ) (1.167 : ℝ) ∧
        1 < ‖η‖ := by
  intro B
  obtain ⟨⟨htr_lo, htr_hi⟩, ⟨hdet_lo, hdet_hi⟩⟩ := gentleParams_tr_det_tight_bounds heq
  have hdisc : (B 0 0 + B 1 1) ^ 2 - 4 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) < 0 := by
    nlinarith only [htr_lo, htr_hi, hdet_lo]
  obtain ⟨η, hη_im, htr, hdet⟩ := exists_conj_eigenvalues_fin_two_of_neg_disc B hdisc
  obtain ⟨⟨hre_lo, hre_hi⟩, ⟨him_lo, him_hi⟩, ⟨hnsq_lo, _⟩⟩ :=
    gentleParams_eta_tight_bounds heq hη_im htr hdet
  have hnorm : 1 < ‖η‖ := by
    rw [Complex.normSq_eq_norm_sq] at hnsq_lo; nlinarith only [hnsq_lo, norm_nonneg η]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hdisc,
    η, hη_im, htr, hdet, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hnorm⟩

/-- Zero-delay asymptotic stability of the `gentleParams` equilibrium (`τ = 0`). -/
theorem gentleParams_zero_delay_stable {uStar vStar : ℝ}
    (heq : IsWCEquilibrium gentleParams uStar vStar) :
    ODE.IsDelayAsympStable wcJac0Real (wcJacDelayReal gentleParams uStar vStar) 0 := by
  obtain ⟨_, _, _, η, _, htr, hdet, ⟨_, hre_hi⟩, _, _⟩ := gentleParams_spectrum_bounds heq
  refine charPoly_zero_delay_re_neg ?_ ?_
    (delayCharQuasipoly_wcJac0Real_eq_mul (wcJacDelayReal gentleParams uStar vStar) htr hdet)
  · linarith
  · simp only [Complex.conj_re]; linarith

private lemma complex_arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.arg z = Real.arctan (z.im / z.re) := by
  have hz_ne : z ≠ 0 := by intro h0; simp [h0] at hz
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hcos_pos : 0 < Real.cos (Complex.arg z) := by
    rw [Complex.cos_arg hz_ne]; exact div_pos hz hnorm_pos
  have hmem := Complex.arg_mem_Ioc z
  have hgt_neg : -(Real.pi / 2) < Complex.arg z := by
    by_contra hle; push Not at hle
    have hcos_le : Real.cos (Complex.arg z) ≤ 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hmem.1])
    linarith
  have hlt_pos : Complex.arg z < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hcos_le : Real.cos (Complex.arg z) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [hmem.2])
    linarith
  have htan : Real.tan (Complex.arg z) = z.im / z.re := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hz_ne]
    field_simp [hnorm_pos.ne', hz.ne']
  rw [← htan]; exact (Real.arctan_tan hgt_neg hlt_pos).symm

/-- Certified Hopf frequency, oscillation period, critical delay, and mode-ordering bounds for
`gentleParams` (Table 3.1, Remark 3.1): `ω ∈ (1.045, 1.062)`, `2π / ω ∈ (5.91, 6.02)`,
`hopfDelay η 0 ∈ (0.1065, 0.1095)`, and every other Hopf delay of `η` or `starRingEnd ℂ η` is
either negative or strictly larger than `hopfDelay η 0`. -/
theorem gentleParams_hopf_bounds {uStar vStar : ℝ}
    (heq : IsWCEquilibrium gentleParams uStar vStar) {η : ℂ} (hη_im : 0 < η.im)
    (htr : η + starRingEnd ℂ η =
      ((wcJacDelayReal gentleParams uStar vStar 0 0 +
        wcJacDelayReal gentleParams uStar vStar 1 1 : ℝ) : ℂ))
    (hdet : η * starRingEnd ℂ η =
      ((wcJacDelayReal gentleParams uStar vStar 0 0 *
        wcJacDelayReal gentleParams uStar vStar 1 1 -
        wcJacDelayReal gentleParams uStar vStar 0 1 *
        wcJacDelayReal gentleParams uStar vStar 1 0 : ℝ) : ℂ)) :
    hopfFreq η ∈ Set.Ioo (1.045 : ℝ) (1.062 : ℝ) ∧
      2 * Real.pi / hopfFreq η ∈ Set.Ioo (5.91 : ℝ) (6.02 : ℝ) ∧
      hopfDelay η 0 ∈ Set.Ioo (0.1065 : ℝ) (0.1095 : ℝ) ∧
      (∀ j : ℤ, j < 0 → hopfDelay η j < 0) ∧
      (∀ j : ℤ, 1 ≤ j → hopfDelay η 0 < hopfDelay η j) ∧
      (∀ j : ℤ, j ≤ 0 → hopfDelay (starRingEnd ℂ η) j < 0) ∧
      (∀ j : ℤ, 1 ≤ j → hopfDelay η 0 < hopfDelay (starRingEnd ℂ η) j) := by
  obtain ⟨⟨hre_lo, hre_hi⟩, ⟨him_lo, him_hi⟩, ⟨hnsq_lo, hnsq_hi⟩⟩ :=
    gentleParams_eta_tight_bounds heq hη_im htr hdet
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hω_nn : 0 ≤ hopfFreq η := hopfFreq_nonneg η
  have hω_sq : hopfFreq η ^ 2 = Complex.normSq η - 1 := by
    rw [hopfFreq_def, Real.sq_sqrt (by linarith)]
  have hω_lo : (1.0528 : ℝ) < hopfFreq η := by nlinarith only [hnsq_lo, hω_sq, hω_nn]
  have hω_hi : hopfFreq η < (1.0541 : ℝ) := by nlinarith only [hnsq_hi, hω_sq, hω_nn]
  have hper_lo : (5.91 : ℝ) < 2 * Real.pi / hopfFreq η := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hper_hi : 2 * Real.pi / hopfFreq η < (6.02 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have harg_eq : Complex.arg η = Real.arctan (η.im / η.re) :=
    complex_arg_eq_arctan_of_re_pos (by linarith)
  have hq_lo : (1.3252 : ℝ) < η.im / η.re := by
    rw [lt_div_iff₀ (by linarith)]; nlinarith only [hre_hi, him_lo]
  have hq_hi : η.im / η.re < (1.3280 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith only [hre_lo, him_hi]
  have hdiff_lo : (0.11232 : ℝ) < Real.arctan (η.im / η.re) - Real.arctan (hopfFreq η) := by
    have h1 := Real.arctan_strictMono.monotone hq_lo.le
    have h2 := Real.arctan_strictMono.monotone hω_hi.le
    have hr := (arctan_sub_arctan_riemann (by norm_num : (0 : ℝ) ≤ 1.0541)
      (by norm_num : (1.0541 : ℝ) ≤ 1.3252) 60 (by decide)).1
    have hn : (0.11232 : ℝ) < arctanRiemann 1.0541 1.3252 60 1 := by
      dsimp only [arctanRiemann]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
    linarith
  have hdiff_hi : Real.arctan (η.im / η.re) - Real.arctan (hopfFreq η) < (0.11470 : ℝ) := by
    have h1 := Real.arctan_strictMono.monotone hq_hi.le
    have h2 := Real.arctan_strictMono.monotone hω_lo.le
    have hr := (arctan_sub_arctan_riemann (by norm_num : (0 : ℝ) ≤ 1.0528)
      (by norm_num : (1.0528 : ℝ) ≤ 1.3280) 60 (by decide)).2
    have hn : arctanRiemann 1.0528 1.3280 60 0 < (0.11470 : ℝ) := by
      dsimp only [arctanRiemann]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
    linarith
  have hτ0_eq : hopfDelay η 0 =
      (Real.arctan (η.im / η.re) - Real.arctan (hopfFreq η)) / hopfFreq η := by
    rw [hopfDelay_def, harg_eq]; simp only [Int.cast_zero, mul_zero, add_zero]
  have hτ0_lo : (0.1065 : ℝ) < hopfDelay η 0 := by
    rw [hτ0_eq, lt_div_iff₀ (by linarith)]; nlinarith only [hdiff_lo, hω_hi]
  have hτ0_hi : hopfDelay η 0 < (0.1095 : ℝ) := by
    rw [hτ0_eq, div_lt_iff₀ (by linarith)]; nlinarith only [hdiff_hi, hω_lo]
  have hnorm_η : 1 < ‖η‖ := by
    rw [Complex.normSq_eq_norm_sq] at hnsq_lo; nlinarith only [hnsq_lo, norm_nonneg η]
  have hnorm_conj : 1 < ‖starRingEnd ℂ η‖ := by rwa [Complex.norm_conj]
  have harg_lt_pi_half : Complex.arg η < Real.pi / 2 := by
    rw [harg_eq]; exact Real.arctan_lt_pi_div_two _
  have harg_pos : 0 < Complex.arg η := by
    rw [harg_eq]; exact Real.arctan_pos.mpr (by linarith)
  have harg_conj : Complex.arg (starRingEnd ℂ η) = -Complex.arg η := by
    rw [Complex.arg_conj]; exact ite_eq_right_iff.mpr fun h ↦ by linarith
  have hfreq_conj : hopfFreq (starRingEnd ℂ η) = hopfFreq η := by
    simp only [hopfFreq_def, Complex.normSq_conj]
  have hatan_pos : 0 < Real.arctan (hopfFreq η) := Real.arctan_pos.mpr (by linarith)
  refine ⟨⟨by linarith, by linarith⟩, ⟨hper_lo, hper_hi⟩, ⟨hτ0_lo, hτ0_hi⟩, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hj_le : (j : ℝ) ≤ -1 := by
      have h : (j : ℝ) ≤ ((-1 : ℤ) : ℝ) := Int.cast_le.mpr (by omega); norm_num at h; exact h
    rw [hopfDelay_def]; refine div_neg_of_neg_of_pos ?_ (by linarith)
    nlinarith only [harg_lt_pi_half, hatan_pos, hpi_lo, hj_le]
  · intro j hj; exact hopfDelay_strictMono hnorm_η (by omega : (0 : ℤ) < j)
  · intro j hj
    have hmono := (hopfDelay_strictMono hnorm_conj).monotone hj
    have hconj0 : hopfDelay (starRingEnd ℂ η) 0 < 0 := by
      rw [hopfDelay_def, harg_conj, hfreq_conj]; simp only [Int.cast_zero, mul_zero, add_zero]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  · intro j hj
    have hmono := (hopfDelay_strictMono hnorm_conj).monotone hj
    have hconj1 : hopfDelay η 0 < hopfDelay (starRingEnd ℂ η) 1 := by
      rw [hopfDelay_def, hopfDelay_def, harg_conj, hfreq_conj]
      simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_one, mul_one]
      exact div_lt_div_of_pos_right (by linarith) (by linarith)
    linarith

/-- Pre-Hopf asymptotic stability for `gentleParams`: the equilibrium is asymptotically stable
for every delay `0 ≤ τ < hopfDelay η 0`. -/
theorem gentleParams_stable_below_hopf {uStar vStar : ℝ}
    (heq : IsWCEquilibrium gentleParams uStar vStar) {η : ℂ} (hη_im : 0 < η.im)
    (htr : η + starRingEnd ℂ η =
      ((wcJacDelayReal gentleParams uStar vStar 0 0 +
        wcJacDelayReal gentleParams uStar vStar 1 1 : ℝ) : ℂ))
    (hdet : η * starRingEnd ℂ η =
      ((wcJacDelayReal gentleParams uStar vStar 0 0 *
        wcJacDelayReal gentleParams uStar vStar 1 1 -
        wcJacDelayReal gentleParams uStar vStar 0 1 *
        wcJacDelayReal gentleParams uStar vStar 1 0 : ℝ) : ℂ)) :
    ∀ τ ∈ Set.Ico (0 : ℝ) (hopfDelay η 0),
      ODE.IsDelayAsympStable wcJac0Real (wcJacDelayReal gentleParams uStar vStar) τ := by
  obtain ⟨_, _, _, hneg1, hpos1, hneg2, hpos2⟩ :=
    gentleParams_hopf_bounds heq hη_im htr hdet
  have hbr1 : ∀ τ ∈ Set.Ico (0 : ℝ) (hopfDelay η 0), ∀ j : ℤ, τ ≠ hopfDelay η j := by
    intro τ hτ j
    by_cases hj : j < 0
    · linarith [hτ.1, hneg1 j hj]
    · push Not at hj
      rcases eq_or_lt_of_le hj with rfl | hgt
      · linarith [hτ.2]
      · linarith [hτ.2, hpos1 j (by omega)]
  have hbr2 : ∀ τ ∈ Set.Ico (0 : ℝ) (hopfDelay η 0),
      ∀ j : ℤ, τ ≠ hopfDelay (starRingEnd ℂ η) j := by
    intro τ hτ j
    by_cases hj : j ≤ 0
    · linarith [hτ.1, hneg2 j hj]
    · push Not at hj; linarith [hτ.2, hpos2 j (by omega)]
  refine isDelayAsympStable_of_no_hopf_before (gentleParams_zero_delay_stable heq)
    (delayCharQuasipoly_wcJac0Real_eq_mul (wcJacDelayReal gentleParams uStar vStar) htr hdet)
    hbr1 hbr2 hbr2 (fun τ hτ j ↦ ?_)
  rw [starRingEnd_self_apply]; exact hbr1 τ hτ j

/-- Post-Hopf instability for `gentleParams`: for every delay `τ > hopfDelay η 0`, the
equilibrium is unstable. -/
theorem gentleParams_unstable_above_hopf {uStar vStar : ℝ}
    (heq : IsWCEquilibrium gentleParams uStar vStar) {η : ℂ} (hη_im : 0 < η.im)
    (htr : η + starRingEnd ℂ η =
      ((wcJacDelayReal gentleParams uStar vStar 0 0 +
        wcJacDelayReal gentleParams uStar vStar 1 1 : ℝ) : ℂ))
    (hdet : η * starRingEnd ℂ η =
      ((wcJacDelayReal gentleParams uStar vStar 0 0 *
        wcJacDelayReal gentleParams uStar vStar 1 1 -
        wcJacDelayReal gentleParams uStar vStar 0 1 *
        wcJacDelayReal gentleParams uStar vStar 1 0 : ℝ) : ℂ)) :
    ∀ τ : ℝ, hopfDelay η 0 < τ →
      ¬ ODE.IsDelayAsympStable wcJac0Real (wcJacDelayReal gentleParams uStar vStar) τ := by
  obtain ⟨_, _, ⟨hnsq_lo, _⟩⟩ := gentleParams_eta_tight_bounds heq hη_im htr hdet
  obtain ⟨_, _, ⟨hτ0_lo, _⟩, _, _, _, _⟩ := gentleParams_hopf_bounds heq hη_im htr hdet
  have hdet_ne : (1 - wcJacDelayReal gentleParams uStar vStar).det ≠ 0 :=
    (delayCharQuasipoly_wcJac0_eval_zero_iff _ 0).not.mp
      (ODE.isDelayAsympStable_zero_eval_zero_ne_zero (gentleParams_zero_delay_stable heq) 0)
  have hnorm : 1 < ‖η‖ := by
    rw [Complex.normSq_eq_norm_sq] at hnsq_lo; nlinarith only [hnsq_lo, norm_nonneg η]
  exact not_isDelayAsympStable_forall_gt_hopfDelay_left hdet_ne
    (delayCharQuasipoly_wcJac0Real_eq_mul (wcJacDelayReal gentleParams uStar vStar) htr hdet)
    hnorm (by linarith)

/-- Delay-dependent stability of the `gentleParams` equilibrium. -/
theorem gentleParams_isDelayDepStable {uStar vStar : ℝ}
    (heq : IsWCEquilibrium gentleParams uStar vStar) :
    ODE.IsDelayDepStable wcJac0Real (wcJacDelayReal gentleParams uStar vStar) := by
  obtain ⟨_, _, _, η, hη_im, htr, hdet, _, _, hnorm⟩ := gentleParams_spectrum_bounds heq
  obtain ⟨_, _, ⟨hτ0_lo, _⟩, _, _, _, _⟩ := gentleParams_hopf_bounds heq hη_im htr hdet
  exact isDelayDepStable_of_factored_hopfDelay_left (gentleParams_zero_delay_stable heq)
    (delayCharQuasipoly_wcJac0Real_eq_mul (wcJacDelayReal gentleParams uStar vStar) htr hdet)
    hnorm (by linarith)

/-- Concrete simulation delay evaluations for `gentleParams` (`eulermap.m` and `wc_dde23.m`,
Section 4): asymptotically stable at `τ = 0.05` and unstable at `τ = 0.12` and `τ = 0.5`. -/
theorem gentleParams_sample_delays {uStar vStar : ℝ}
    (heq : IsWCEquilibrium gentleParams uStar vStar) :
    ODE.IsDelayAsympStable wcJac0Real (wcJacDelayReal gentleParams uStar vStar) 0.05 ∧
      ¬ ODE.IsDelayAsympStable wcJac0Real (wcJacDelayReal gentleParams uStar vStar) 0.12 ∧
      ¬ ODE.IsDelayAsympStable wcJac0Real (wcJacDelayReal gentleParams uStar vStar) 0.5 := by
  obtain ⟨_, _, _, η, hη_im, htr, hdet, _, _, _⟩ := gentleParams_spectrum_bounds heq
  obtain ⟨_, _, ⟨hτ0_lo, hτ0_hi⟩, _, _, _, _⟩ := gentleParams_hopf_bounds heq hη_im htr hdet
  have hstab := gentleParams_stable_below_hopf heq hη_im htr hdet
  have hunst := gentleParams_unstable_above_hopf heq hη_im htr hdet
  exact ⟨hstab 0.05 ⟨by norm_num, by linarith⟩, hunst 0.12 (by linarith), hunst 0.5 (by linarith)⟩

end Papers.arxiv_2610_36920
