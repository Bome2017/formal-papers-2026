module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Ken Lu, "Analytical Charge Density
   Profile of Vortex Core in Weak-Coupling Superconductor", arXiv:2608.00226 (v1),
   https://arxiv.org/abs/2608.00226v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.BesselSecondKind
public import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
public import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics
public import Papers.arxiv_2608_00226.Wavefunctions

/-!
# Analytical Charge Density Profile of a Weak-Coupling Vortex Core

Formalization of Section III of Chi-Ken Lu, *"Analytical Charge Density Profile of Vortex Core
in Weak-Coupling Superconductor"*, `arXiv:2608.00226v1` (2026). All results are proved under
standard Lean axioms.

## Main declarations

* `hasSum_besselJ_sq_nat_succ`, `besselJ_zero_sq_add_two_mul_tsum`: the Bessel--Parseval
  completeness identity $J_0^2(x) + 2\sum_{\nu=1}^{\infty} J_\nu^2(x) = 1$.
* `innerChargeDensity`, `innerChargeDensity_eq_mode_sum`: closed-form in-core bound-state
  charge density $\delta n(r) = \langle C^2\rangle [1 - J_0^2(k_{\mathrm{F}} r)]$, its vanishing
  at $r = 0$, nonnegativity for $\langle C^2\rangle \ge 0$, and evaluation at the core edge
  $\xi = 2 E_{\mathrm{F}} / (\pi k_{\mathrm{F}} \Delta_\infty)$.
* `tendsto_one_sub_besselJ_zero_sq_div_sq`, `tendsto_innerChargeDensity_div_sq`,
  `near_axis_quarter_counterexample`: proof that $1 - J_0^2(x) = \frac{1}{2}x^2 + O(x^4)$ as
  $x \to 0$, resolving the factor-of-two discrepancy in the near-axis quadratic onset.
* `innerChargeDensityAsymp`, `exists_abs_one_sub_besselJ_zero_sq_sub_friedel_le`,
  `exists_abs_innerChargeDensity_sub_asymp_le`: large-argument $2k_{\mathrm{F}}$ Friedel
  oscillation asymptotic $1 - J_0^2(x) = 1 - \frac{1}{\pi x} - \frac{\sin(2x)}{\pi x} + O(x^{-2})$.
* `outerHoleMode`, `outerHoleMode_zero`, `outerHoleMode_phase_quadrature`,
  `outerHoleMode_wkbCycleAvg`, `outerChargeDensityEnvelopeSum`,
  `outerChargeDensityEnvelopeSum_eq_envelope`: linearized outer BKJT hole mode (`eq:outer_hole`),
  its closed form at $m = 0$, phase quadrature (`wkbOuterCycleAvg`), mode-summed outer envelope
  (`eq:outer_envsum`), and factorization at $\kappa_m \xi = 1/\pi$ across $N = k_{\mathrm{F}} \xi$
  modes to the closed-form outer envelope.
* `outerChargeDensityEnvelope`, `outerChargeDensityEnvelope_coreEdge`,
  `outerChargeDensityEnvelope_pos`, `outerChargeDensityEnvelope_coreEdge_lt`: outer bound-state
  charge-density envelope $\frac{2\langle C^2\rangle\xi}{\pi r} e^{-2(r-\xi)/(\pi\xi)}$ for
  $r > \xi$ and its core-edge value $2\langle C^2\rangle / \pi < \langle C^2\rangle$.

## Source correspondence

* `vortex_density_arxiv.tex` (`arXiv:2608.00226v1`, Section III):
  - `\label{eq:density_sum}`, `\label{eq:main}`:
    `hasSum_besselJ_sq_nat_succ`, `besselJ_zero_sq_add_two_mul_tsum`, `innerChargeDensity`,
    `innerChargeDensity_eq_mode_sum`, `innerChargeDensity_zero`, `innerChargeDensity_nonneg`,
    `innerChargeDensity_coreEdge`.
  - Section III.A near-axis onset (`vortex_density_arxiv.tex:625-627`):
    `tendsto_one_sub_besselJ_zero_sq_div_sq`, `tendsto_innerChargeDensity_div_sq`,
    `near_axis_quarter_counterexample`.
  - `\label{eq:friedel}`: `innerChargeDensityAsymp`,
    `exists_abs_one_sub_besselJ_zero_sq_sub_friedel_le`,
    `exists_abs_innerChargeDensity_sub_asymp_le`.
  - `\label{eq:outer_hole}`, `\label{eq:outer}`: `outerHoleMode`,
    `outerHoleMode_zero`, `outerHoleMode_wkbCycleAvg`, `outerHoleMode_phase_quadrature`,
    `outerChargeDensityEnvelopeSum`, `outerChargeDensityEnvelopeSum_eq_envelope`,
    `outerChargeDensityEnvelope`, `outerChargeDensityEnvelope_coreEdge`,
    `outerChargeDensityEnvelope_pos`, `outerChargeDensityEnvelope_coreEdge_lt`.

## Formalization Notes

* In `vortex_density_arxiv.tex:627`, expanding $J_0(x) = 1 - x^2/4 + O(x^4)$ gives
  $1 - J_0^2(x) \approx (k_{\mathrm{F}} r)^2 / 4$, omitting the factor of $2$ from squaring
  (compare $\frac{1}{2}(k_{\mathrm{F}} r)^2$ in Section IV.B, line 910);
  `near_axis_quarter_counterexample` proves $1 - J_0^2(x) \ne x^2/4$ for all $0 < x \le 1$, and
  `tendsto_innerChargeDensity_div_sq` proves the limit $1/2$.
-/

public section

namespace Papers.arxiv_2608_00226

open Filter Topology

/-! ### 1. Bessel--Parseval completeness identity -/

private def natToInt : ℕ → ℤ
  | 0 => 0
  | n + 1 => if n % 2 = 0 then ((n / 2 + 1 : ℕ) : ℤ) else Int.negSucc (n / 2)

private def intToNat : ℤ → ℕ
  | (0 : ℤ) => 0
  | ((m + 1 : ℕ) : ℤ) => 2 * m + 1
  | Int.negSucc m => 2 * m + 2

private def natIntEquiv : ℕ ≃ ℤ where
  toFun := natToInt
  invFun := intToNat
  left_inv n := by
    cases n with
    | zero => rfl
    | succ k =>
      simp only [natToInt]
      split_ifs with h
      · simp only [intToNat]
        omega
      · simp only [intToNat]
        omega
  right_inv z := by
    cases z with
    | ofNat k =>
      cases k with
      | zero => rfl
      | succ m =>
        simp [intToNat, natToInt]
    | negSucc m =>
      simp only [intToNat, natToInt]
      have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * m + 1) / 2 = m := by omega
      simp [hdiv]

private lemma besselJ_negSucc_sq (m : ℕ) (x : ℝ) :
    Real.besselJ ((Int.negSucc m : ℤ) : ℝ) x ^ 2 =
      Real.besselJ ((m + 1 : ℕ) : ℝ) x ^ 2 := by
  have hcast : ((Int.negSucc m : ℤ) : ℝ) = ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
    simp [Int.negSucc_eq]
  rw [hcast, Real.besselJ_neg_int ((m + 1 : ℕ) : ℤ) x, mul_pow]
  have hneg : ((-1 : ℝ) ^ ((m + 1 : ℕ) : ℤ)) ^ 2 = 1 := by
    rw [zpow_natCast, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hneg, one_mul]
  push_cast
  rfl

private lemma besselJ_natToInt_sq_zero (x : ℝ) :
    Real.besselJ (natToInt 0 : ℝ) x ^ 2 = Real.besselJ 0 x ^ 2 := by
  simp [natToInt]

private lemma besselJ_natToInt_sq_even (m : ℕ) (x : ℝ) :
    Real.besselJ (natToInt (2 * m + 1) : ℝ) x ^ 2 =
      Real.besselJ ((m + 1 : ℕ) : ℝ) x ^ 2 := by
  simp [natToInt]

private lemma besselJ_natToInt_sq_odd (m : ℕ) (x : ℝ) :
    Real.besselJ (natToInt (2 * m + 2) : ℝ) x ^ 2 =
      Real.besselJ ((m + 1 : ℕ) : ℝ) x ^ 2 := by
  have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp only [natToInt, hmod, hdiv, ite_false]
  exact besselJ_negSucc_sq m x

/-- The positive-order Bessel squares $\sum_{\nu=1}^{\infty} J_\nu^2(x)$ are summable with
sum $(1 - J_0^2(x)) / 2$. -/
theorem hasSum_besselJ_sq_nat_succ (x : ℝ) :
    HasSum (fun m : ℕ ↦ Real.besselJ ((m + 1 : ℕ) : ℝ) x ^ 2)
      ((1 - Real.besselJ 0 x ^ 2) / 2) := by
  have hint : HasSum (fun n : ℤ ↦ Real.besselJ (n : ℝ) x ^ 2) 1 :=
    Real.hasSum_besselJ_sq x
  have hnat : HasSum (fun n : ℕ ↦ Real.besselJ (natToInt n : ℝ) x ^ 2) 1 :=
    natIntEquiv.hasSum_iff.mpr hint
  have hnat' : HasSum (fun n : ℕ ↦ Real.besselJ (natToInt n : ℝ) x ^ 2)
      ((1 - Real.besselJ 0 x ^ 2) +
        ∑ i ∈ Finset.range 1, Real.besselJ (natToInt i : ℝ) x ^ 2) := by
    rw [Finset.sum_range_one, besselJ_natToInt_sq_zero]
    convert hnat using 1
    ring
  have htail : HasSum (fun k : ℕ ↦ Real.besselJ (natToInt (k + 1) : ℝ) x ^ 2)
      (1 - Real.besselJ 0 x ^ 2) :=
    (hasSum_nat_add_iff 1).mpr hnat'
  have hsum_pos : Summable (fun m : ℕ ↦ Real.besselJ ((m + 1 : ℕ) : ℝ) x ^ 2) := by
    have hcomp := htail.summable.comp_injective (i := fun m : ℕ ↦ 2 * m)
      (fun _ _ h ↦ by dsimp at h; omega)
    refine hcomp.congr fun m ↦ ?_
    simp [besselJ_natToInt_sq_even]
  have hpos := hsum_pos.hasSum
  have heven : HasSum (fun m : ℕ ↦ Real.besselJ (natToInt (2 * m + 1) : ℝ) x ^ 2)
      (∑' m : ℕ, Real.besselJ ((m + 1 : ℕ) : ℝ) x ^ 2) :=
    hpos.congr_fun fun m ↦ besselJ_natToInt_sq_even m x
  have hodd : HasSum (fun m : ℕ ↦ Real.besselJ (natToInt (2 * m + 1 + 1) : ℝ) x ^ 2)
      (∑' m : ℕ, Real.besselJ ((m + 1 : ℕ) : ℝ) x ^ 2) :=
    hpos.congr_fun fun m ↦ besselJ_natToInt_sq_odd m x
  have heq : (∑' m : ℕ, Real.besselJ ((m + 1 : ℕ) : ℝ) x ^ 2) +
      (∑' m : ℕ, Real.besselJ ((m + 1 : ℕ) : ℝ) x ^ 2) = 1 - Real.besselJ 0 x ^ 2 :=
    (heven.even_add_odd hodd).unique htail
  have hs : ∑' m : ℕ, Real.besselJ ((m + 1 : ℕ) : ℝ) x ^ 2 =
      (1 - Real.besselJ 0 x ^ 2) / 2 := by
    linarith
  rwa [← hs]

/-- **Bessel--Parseval completeness identity**: for every $x \in \mathbb{R}$,
$J_0^2(x) + 2\sum_{\nu=1}^{\infty} J_\nu^2(x) = 1$. -/
theorem besselJ_zero_sq_add_two_mul_tsum (x : ℝ) :
    Real.besselJ 0 x ^ 2 +
      2 * ∑' m : ℕ, Real.besselJ ((m + 1 : ℕ) : ℝ) x ^ 2 = 1 := by
  rw [(hasSum_besselJ_sq_nat_succ x).tsum_eq]
  ring

/-! ### 2. Closed-form in-core bound-state charge density -/

/-- Closed-form in-core bound-state charge density
$\delta n(r) = \langle C^2\rangle [1 - J_0^2(k_{\mathrm{F}} r)]$. -/
@[expose] noncomputable def innerChargeDensity (Csq kF r : ℝ) : ℝ :=
  Csq * (1 - Real.besselJ 0 (kF * r) ^ 2)

/-- Definitional unfolding of `innerChargeDensity`. -/
theorem innerChargeDensity_def (Csq kF r : ℝ) :
    innerChargeDensity Csq kF r = Csq * (1 - Real.besselJ 0 (kF * r) ^ 2) :=
  rfl

/-- Equivalence between the infinite positive-order Caroli--de Gennes--Matricon mode sum
$2\langle C^2\rangle \sum_{\nu=1}^{\infty} J_\nu^2(k_{\mathrm{F}} r)$ and the closed-form
in-core charge density `innerChargeDensity Csq kF r`. -/
theorem innerChargeDensity_eq_mode_sum (Csq kF r : ℝ) :
    Csq * (2 * ∑' m : ℕ, Real.besselJ ((m + 1 : ℕ) : ℝ) (kF * r) ^ 2) =
      innerChargeDensity Csq kF r := by
  have hid := besselJ_zero_sq_add_two_mul_tsum (kF * r)
  rw [innerChargeDensity_def]
  congr 1
  linarith

/-- The in-core bound-state charge density vanishes identically on the vortex axis $r = 0$. -/
@[simp]
theorem innerChargeDensity_zero (Csq kF : ℝ) :
    innerChargeDensity Csq kF 0 = 0 := by
  simp [innerChargeDensity_def]

/-- For $\langle C^2\rangle \ge 0$, the bare in-core bound-state charge density is everywhere
nonnegative. -/
theorem innerChargeDensity_nonneg {Csq : ℝ} (hC : 0 ≤ Csq) (kF r : ℝ) :
    0 ≤ innerChargeDensity Csq kF r := by
  rw [innerChargeDensity_def]
  have habs : |Real.besselJ ((0 : ℕ) : ℝ) (kF * r)| ≤ 1 :=
    Real.abs_besselJ_natCast_le_one 0 (kF * r)
  rw [Nat.cast_zero] at habs
  have hb := abs_le.mp habs
  have hsq : Real.besselJ 0 (kF * r) ^ 2 ≤ 1 := by nlinarith
  exact mul_nonneg hC (sub_nonneg.mpr hsq)

/-- Evaluation of the in-core bound-state charge density at the coherence-length core edge
$\xi = 2 E_{\mathrm{F}} / (\pi k_{\mathrm{F}} \Delta_\infty)$. -/
theorem innerChargeDensity_coreEdge (Csq EF kF ΔInf : ℝ) (hkF : kF ≠ 0) :
    innerChargeDensity Csq kF (2 * EF / (Real.pi * kF * ΔInf)) =
      Csq * (1 - Real.besselJ 0 (2 * EF / (Real.pi * ΔInf)) ^ 2) := by
  rw [innerChargeDensity_def]
  have harg : kF * (2 * EF / (Real.pi * kF * ΔInf)) = 2 * EF / (Real.pi * ΔInf) := by
    field_simp
  rw [harg]

/-! ### 3. Near-axis quadratic onset and quartic remainder bound -/

private noncomputable def besselJZeroTerm (x : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (x / 2) ^ (2 * j) / ((j.factorial : ℝ) * (j.factorial : ℝ))

private lemma hasSum_besselJZeroTerm (x : ℝ) :
    HasSum (besselJZeroTerm x) (Real.besselJ 0 x) := by
  have h := Real.hasSum_besselJ_natCast 0 x
  rw [Nat.cast_zero] at h
  refine h.congr_fun (fun j ↦ ?_)
  simp [besselJZeroTerm]

private lemma besselJZeroTerm_zero (x : ℝ) : besselJZeroTerm x 0 = 1 := by
  simp [besselJZeroTerm]

private lemma besselJZeroTerm_one (x : ℝ) : besselJZeroTerm x 1 = -(x ^ 2 / 4) := by
  simp [besselJZeroTerm]
  ring

private lemma two_pow_le_factorial_add_two (k : ℕ) : 2 ^ k ≤ (k + 2).factorial := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    nlinarith [show 2 ≤ k + 3 by omega]

private lemma abs_besselJZeroTerm_add_two_le {x : ℝ} (hx : |x| ≤ 1) (k : ℕ) :
    |besselJZeroTerm x (k + 2)| ≤ x ^ 4 / 16 * (1 / 4 : ℝ) ^ k := by
  have hxb := abs_le.mp hx
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hfac_ge : (2 : ℝ) ^ k ≤ ((k + 2).factorial : ℝ) := by
    exact_mod_cast two_pow_le_factorial_add_two k
  have hfac_sq : (4 : ℝ) ^ k ≤
      (((k + 2).factorial : ℝ) * ((k + 2).factorial : ℝ)) := by
    have hpow : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := hpow.symm
      _ ≤ ((k + 2).factorial : ℝ) * ((k + 2).factorial : ℝ) :=
        mul_self_le_mul_self (by positivity) hfac_ge
  have hhalf_sq : (x / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  have hhalf_pow : |(x / 2) ^ (2 * (k + 2))| ≤ (x / 2) ^ 4 := by
    have hexp : 2 * (k + 2) = 4 + 2 * k := by omega
    rw [hexp, pow_add, abs_mul, abs_of_nonneg (by positivity), pow_mul]
    have hpow_le : ((x / 2) ^ 2) ^ k ≤ 1 :=
      pow_le_one₀ (by positivity) (by linarith)
    have hnonneg : 0 ≤ (x / 2) ^ 4 := by positivity
    calc
      (x / 2) ^ 4 * |((x / 2) ^ 2) ^ k| = (x / 2) ^ 4 * ((x / 2) ^ 2) ^ k := by
        rw [abs_of_nonneg (by positivity)]
      _ ≤ (x / 2) ^ 4 * 1 := mul_le_mul_of_nonneg_left hpow_le hnonneg
      _ = (x / 2) ^ 4 := mul_one _
  have hden_pos : (0 : ℝ) < ((k + 2).factorial : ℝ) * ((k + 2).factorial : ℝ) := by
    positivity
  rw [besselJZeroTerm, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos hden_pos]
  have hnum : |(x / 2) ^ (2 * (k + 2))| ≤ x ^ 4 / 16 := by
    calc
      |(x / 2) ^ (2 * (k + 2))| ≤ (x / 2) ^ 4 := hhalf_pow
      _ = x ^ 4 / 16 := by ring
  calc
    |(x / 2) ^ (2 * (k + 2))| /
        (((k + 2).factorial : ℝ) * ((k + 2).factorial : ℝ)) ≤
      (x ^ 4 / 16) / (4 : ℝ) ^ k :=
      div_le_div₀ (by positivity) hnum (by positivity) hfac_sq
    _ = x ^ 4 / 16 * (1 / 4 : ℝ) ^ k := by
      rw [one_div, inv_pow, div_eq_mul_inv]

private lemma abs_besselJ_zero_sub_quadratic_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.besselJ 0 x - (1 - x ^ 2 / 4)| ≤ x ^ 4 / 12 := by
  have hsum := hasSum_besselJZeroTerm x
  have hsum' : HasSum (besselJZeroTerm x)
      ((Real.besselJ 0 x - (1 - x ^ 2 / 4)) + ∑ i ∈ Finset.range 2, besselJZeroTerm x i) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, besselJZeroTerm_zero, besselJZeroTerm_one]
    convert hsum using 1
    ring
  have hshift := (hasSum_nat_add_iff 2).mpr hsum'
  have hgeom : HasSum (fun k : ℕ ↦ x ^ 4 / 16 * (1 / 4 : ℝ) ^ k) (x ^ 4 / 12) := by
    have h0 := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
      (x ^ 4 / 16)
    convert h0 using 1
    ring
  have hbound_norm : ∀ k : ℕ, ‖besselJZeroTerm x (k + 2)‖ ≤ x ^ 4 / 16 * (1 / 4 : ℝ) ^ k := by
    intro k
    simpa [Real.norm_eq_abs] using abs_besselJZeroTerm_add_two_le hx k
  have hsum_norm : Summable (fun k : ℕ ↦ ‖besselJZeroTerm x (k + 2)‖) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_norm
  rw [← hshift.tsum_eq, ← Real.norm_eq_abs]
  calc
    ‖∑' k : ℕ, besselJZeroTerm x (k + 2)‖ ≤
        ∑' k : ℕ, ‖besselJZeroTerm x (k + 2)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, x ^ 4 / 16 * (1 / 4 : ℝ) ^ k :=
        hsum_norm.tsum_le_tsum hbound_norm hgeom.summable
    _ = x ^ 4 / 12 := hgeom.tsum_eq

/-- Near the vortex axis, $1 - J_0^2(x) = \frac{1}{2}x^2 + O(x^4)$ as $x \to 0$. -/
theorem tendsto_one_sub_besselJ_zero_sq_div_sq :
    Tendsto (fun x : ℝ ↦ (1 - Real.besselJ 0 x ^ 2) / x ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2)) := by
  have hlim : Tendsto (fun x : ℝ ↦ 1 / 2 - x ^ 2 / 3) (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2)) := by
    have hc : Continuous (fun x : ℝ ↦ 1 / 2 - x ^ 2 / 3) := by continuity
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_hi : Tendsto (fun x : ℝ ↦ 1 / 2 + x ^ 2 / 3) (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2)) := by
    have hc : Continuous (fun x : ℝ ↦ 1 / 2 + x ^ 2 / 3) := by continuity
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim hlim_hi ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with x hx0 hx1
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hx0
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx1
    have hxle : |x| ≤ 1 := hx1.le
    have hxb := abs_le.mp hxle
    have hxsq_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    have hxsq_le : x ^ 2 ≤ 1 := by nlinarith
    have hx4_nonneg : 0 ≤ x ^ 4 := by positivity
    have hx4_le_one : x ^ 4 ≤ 1 := by nlinarith
    set r := Real.besselJ 0 x - (1 - x ^ 2 / 4)
    have hr : |r| ≤ x ^ 4 / 12 := abs_besselJ_zero_sub_quadratic_le hxle
    have hr_bounds := abs_le.mp hr
    have hr2 : r ^ 2 ≤ x ^ 4 / 144 := by
      have h1 : r ^ 2 ≤ (x ^ 4 / 12) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (show 0 ≤ x ^ 4 / 12 by positivity)]
        exact hr)
      have h2 : (x ^ 4 / 12) ^ 2 = x ^ 4 * (x ^ 4 / 144) := by ring
      nlinarith
    have hrem_bound : x ^ 4 / 16 + 2 * (1 - x ^ 2 / 4) * r + r ^ 2 ≤ x ^ 4 / 3 := by
      nlinarith
    have hnum : (1 / 2 - x ^ 2 / 3) * x ^ 2 ≤ 1 - Real.besselJ 0 x ^ 2 := by
      have hid : 1 - Real.besselJ 0 x ^ 2 =
          x ^ 2 / 2 - (x ^ 4 / 16 + 2 * (1 - x ^ 2 / 4) * r + r ^ 2) := by
        have hJ : Real.besselJ 0 x = 1 - x ^ 2 / 4 + r := by simp [r]
        rw [hJ]
        ring
      nlinarith
    exact (le_div_iff₀ hxsq_pos).mpr hnum
  · filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with x hx0 hx1
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hx0
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx1
    have hxle : |x| ≤ 1 := hx1.le
    have hxb := abs_le.mp hxle
    have hxsq_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    have hxsq_le : x ^ 2 ≤ 1 := by nlinarith
    have hx4_nonneg : 0 ≤ x ^ 4 := by positivity
    set r := Real.besselJ 0 x - (1 - x ^ 2 / 4)
    have hr : |r| ≤ x ^ 4 / 12 := abs_besselJ_zero_sub_quadratic_le hxle
    have hr_bounds := abs_le.mp hr
    have hrem_low : -(x ^ 4 / 3) ≤ x ^ 4 / 16 + 2 * (1 - x ^ 2 / 4) * r + r ^ 2 := by
      nlinarith [sq_nonneg r]
    have hnum : 1 - Real.besselJ 0 x ^ 2 ≤ (1 / 2 + x ^ 2 / 3) * x ^ 2 := by
      have hid : 1 - Real.besselJ 0 x ^ 2 =
          x ^ 2 / 2 - (x ^ 4 / 16 + 2 * (1 - x ^ 2 / 4) * r + r ^ 2) := by
        have hJ : Real.besselJ 0 x = 1 - x ^ 2 / 4 + r := by simp [r]
        rw [hJ]
        ring
      nlinarith
    exact (div_le_iff₀ hxsq_pos).mpr hnum

/-- Near the vortex axis ($r \to 0$, $r \ne 0$), the in-core bound-state charge density has
quadratic onset $\delta n(r) / (\langle C^2\rangle (k_{\mathrm{F}} r)^2) \to 1 / 2$. -/
theorem tendsto_innerChargeDensity_div_sq {Csq kF : ℝ} (hC : Csq ≠ 0) (hkF : kF ≠ 0) :
    Tendsto (fun r : ℝ ↦ innerChargeDensity Csq kF r / (Csq * (kF * r) ^ 2))
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2)) := by
  have harg : Tendsto (fun r : ℝ ↦ kF * r) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun r : ℝ ↦ kF * r) := continuous_const.mul continuous_id
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin] with r hr
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hr ⊢
      exact mul_ne_zero hkF hr
  refine (tendsto_one_sub_besselJ_zero_sq_div_sq.comp harg).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hr
  simp only [Function.comp_apply, innerChargeDensity_def]
  rw [mul_div_mul_left _ _ hC]

/-- Explicit counterexample to the factor-of-four near-axis formula $1 - J_0^2(x) = x^2 / 4$:
for every $0 < x \le 1$ (for instance $x = 1/2$), $1 - J_0^2(x) \ne x^2 / 4$. -/
theorem near_axis_quarter_counterexample {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 - Real.besselJ 0 x ^ 2 ≠ x ^ 2 / 4 := by
  have hxabs : |x| ≤ 1 := by
    rw [abs_of_pos hx0]
    exact hx1
  have hxsq_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hxsq_le : x ^ 2 ≤ 1 := by nlinarith
  have hx4_nonneg : 0 ≤ x ^ 4 := by positivity
  have hx4_le : x ^ 4 ≤ x ^ 2 := by nlinarith
  set r := Real.besselJ 0 x - (1 - x ^ 2 / 4)
  have hr : |r| ≤ x ^ 4 / 12 := abs_besselJ_zero_sub_quadratic_le hxabs
  have hr_bounds := abs_le.mp hr
  have hr2 : r ^ 2 ≤ x ^ 2 / 144 := by
    have h1 : r ^ 2 ≤ (x ^ 4 / 12) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (show 0 ≤ x ^ 4 / 12 by positivity)]
      exact hr)
    have h2 : (x ^ 4 / 12) ^ 2 = x ^ 4 * (x ^ 4 / 144) := by ring
    nlinarith
  have hid : 1 - Real.besselJ 0 x ^ 2 =
      x ^ 2 / 2 - (x ^ 4 / 16 + 2 * (1 - x ^ 2 / 4) * r + r ^ 2) := by
    have hJ : Real.besselJ 0 x = 1 - x ^ 2 / 4 + r := by simp [r]
    rw [hJ]
    ring
  intro heq
  nlinarith

/-! ### 4. Large-argument Friedel oscillation asymptotic -/

/-- Large-argument Friedel-oscillation asymptotic profile for the in-core bound-state
charge density:
$\delta n_{\mathrm{asymp}}(r) = \langle C^2\rangle \left(1 - \frac{1}{\pi k_{\mathrm{F}} r}
- \frac{\sin(2 k_{\mathrm{F}} r)}{\pi k_{\mathrm{F}} r}\right)$. -/
@[expose] noncomputable def innerChargeDensityAsymp (Csq kF r : ℝ) : ℝ :=
  Csq * (1 - 1 / (Real.pi * kF * r) - Real.sin (2 * kF * r) / (Real.pi * kF * r))

/-- Definitional unfolding of `innerChargeDensityAsymp`. -/
theorem innerChargeDensityAsymp_def (Csq kF r : ℝ) :
    innerChargeDensityAsymp Csq kF r =
      Csq * (1 - 1 / (Real.pi * kF * r) - Real.sin (2 * kF * r) / (Real.pi * kF * r)) :=
  rfl

private noncomputable def hankelLeadZero (x : ℝ) : ℝ :=
  Real.sqrt (2 / (Real.pi * x)) * Real.cos (x - Real.pi / 4)

private lemma hankelLeadZero_sq {x : ℝ} (hx : 0 < x) :
    hankelLeadZero x ^ 2 = 1 / (Real.pi * x) + Real.sin (2 * x) / (Real.pi * x) := by
  rw [hankelLeadZero, mul_pow, Real.sq_sqrt (by positivity)]
  have hcos : Real.cos (x - Real.pi / 4) =
      Real.sqrt 2 / 2 * (Real.cos x + Real.sin x) := by
    rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  rw [hcos, mul_pow]
  have htrig : (Real.cos x + Real.sin x) ^ 2 = 1 + Real.sin (2 * x) := by
    have hsc := Real.sin_sq_add_cos_sq x
    have hs2 := Real.sin_two_mul x
    linarith [show (Real.cos x + Real.sin x) ^ 2 =
      Real.cos x ^ 2 + Real.sin x ^ 2 + 2 * Real.sin x * Real.cos x by ring]
  rw [htrig]
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsq2]
  ring

private lemma hankelCosApprox_zero_one (x : ℝ) :
    Real.hankelCosApprox 0 1 x =
      hankelLeadZero x +
        Real.sqrt (2 / (Real.pi * x)) * Real.sin (x - Real.pi / 4) * (8 * x)⁻¹ := by
  rw [Real.hankelCosApprox_def, Real.hankelPhase_def, Real.hankelEvenPoly_def,
    Real.hankelOddPoly_def]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, mul_zero, zero_div,
    sub_zero, Real.hankelCoeff_zero, inv_one, zero_add, Real.hankelCoeff_one, pow_one, zero_mul]
  rw [hankelLeadZero]
  ring

private lemma abs_hankelLeadZero_le {x : ℝ} (hx : 1 ≤ x) :
    |hankelLeadZero x| ≤ Real.sqrt (2 / Real.pi) * x ^ (-(1 / 2 : ℝ)) := by
  have hxpos : 0 < x := by linarith
  rw [hankelLeadZero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsqrt : Real.sqrt (2 / (Real.pi * x)) =
      Real.sqrt (2 / Real.pi) * x ^ (-(1 / 2 : ℝ)) := by
    rw [show 2 / (Real.pi * x) = (2 / Real.pi) * x⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (x⁻¹), ← Real.rpow_neg_one,
      ← Real.rpow_mul hxpos.le]
    norm_num
  rw [hsqrt]
  calc
    Real.sqrt (2 / Real.pi) * x ^ (-(1 / 2 : ℝ)) * |Real.cos (x - Real.pi / 4)| ≤
        Real.sqrt (2 / Real.pi) * x ^ (-(1 / 2 : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
    _ = Real.sqrt (2 / Real.pi) * x ^ (-(1 / 2 : ℝ)) := mul_one _

private lemma abs_besselJ_zero_sub_hankelLeadZero_le :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |Real.besselJ 0 x - hankelLeadZero x| ≤ C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hbound₁⟩ :=
    Real.exists_abs_besselJ_sub_hankelCosApprox_le (ν := 0) (by norm_num) 1
  refine ⟨C₁ + Real.sqrt (2 / Real.pi) / 8, by positivity, fun x hx ↦ ?_⟩
  have hxpos : 0 < x := by linarith
  have h1 := hbound₁ x hx
  have hexp1 : -(2 * ((1 : ℕ) : ℝ) + 1 / 2) = -(5 / 2 : ℝ) := by norm_num
  rw [hexp1] at h1
  have hrpow_le : x ^ (-(5 / 2 : ℝ)) ≤ x ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h8x_pos : 0 < 8 * x := by positivity
  have htail : |Real.hankelCosApprox 0 1 x - hankelLeadZero x| ≤
      Real.sqrt (2 / Real.pi) / 8 * x ^ (-(3 / 2 : ℝ)) := by
    rw [hankelCosApprox_zero_one, add_sub_cancel_left, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_inv, abs_of_pos h8x_pos]
    have hsqrt : Real.sqrt (2 / (Real.pi * x)) * |Real.sin (x - Real.pi / 4)| * (8 * x)⁻¹ ≤
        Real.sqrt (2 / (Real.pi * x)) * 1 * (8 * x)⁻¹ := by
      gcongr
      exact Real.abs_sin_le_one _
    have hrew : Real.sqrt (2 / (Real.pi * x)) * 1 * (8 * x)⁻¹ =
        Real.sqrt (2 / Real.pi) / 8 * x ^ (-(3 / 2 : ℝ)) := by
      rw [show 2 / (Real.pi * x) = (2 / Real.pi) * x⁻¹ by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (x⁻¹), ← Real.rpow_neg_one,
        ← Real.rpow_mul hxpos.le]
      have hinv8 : (8 * x)⁻¹ = (1 / 8 : ℝ) * x ^ (-1 : ℝ) := by
        rw [mul_inv, Real.rpow_neg_one]
        ring
      rw [hinv8]
      calc
        Real.sqrt (2 / Real.pi) * x ^ (-1 * (1 / 2 : ℝ)) * 1 *
            ((1 / 8 : ℝ) * x ^ (-1 : ℝ)) =
          (Real.sqrt (2 / Real.pi) / 8) *
            (x ^ (-1 * (1 / 2 : ℝ)) * x ^ (-1 : ℝ)) := by ring
        _ = Real.sqrt (2 / Real.pi) / 8 * x ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add hxpos]
          norm_num
    linarith
  have htri : |Real.besselJ 0 x - hankelLeadZero x| ≤
      |Real.besselJ 0 x - Real.hankelCosApprox 0 1 x| +
        |Real.hankelCosApprox 0 1 x - hankelLeadZero x| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (Real.besselJ 0 x - Real.hankelCosApprox 0 1 x)
        (Real.hankelCosApprox 0 1 x - hankelLeadZero x)
  calc
    |Real.besselJ 0 x - hankelLeadZero x| ≤
        C₁ * x ^ (-(5 / 2 : ℝ)) +
          Real.sqrt (2 / Real.pi) / 8 * x ^ (-(3 / 2 : ℝ)) := by linarith
    _ ≤ C₁ * x ^ (-(3 / 2 : ℝ)) +
          Real.sqrt (2 / Real.pi) / 8 * x ^ (-(3 / 2 : ℝ)) := by gcongr
    _ = (C₁ + Real.sqrt (2 / Real.pi) / 8) * x ^ (-(3 / 2 : ℝ)) := by ring

/-- Large-argument Friedel oscillation asymptotic: for $x \ge 1$,
$1 - J_0^2(x) = 1 - \frac{1}{\pi x} - \frac{\sin(2x)}{\pi x} + O(x^{-2})$. -/
theorem exists_abs_one_sub_besselJ_zero_sq_sub_friedel_le :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |(1 - Real.besselJ 0 x ^ 2) -
        (1 - 1 / (Real.pi * x) - Real.sin (2 * x) / (Real.pi * x))| ≤ C * x ^ (-2 : ℝ) := by
  obtain ⟨C₀, hC₀, hbound₀⟩ :=
    Real.exists_abs_besselJ_le_rpow_neg_half_of_hankel (ν := 0) (by norm_num)
  obtain ⟨C₂, hC₂, hbound₂⟩ := abs_besselJ_zero_sub_hankelLeadZero_le
  refine ⟨C₂ * (C₀ + Real.sqrt (2 / Real.pi)), by positivity, fun x hx ↦ ?_⟩
  have hxpos : 0 < x := by linarith
  have hdiff_eq :
      (1 - Real.besselJ 0 x ^ 2) -
        (1 - 1 / (Real.pi * x) - Real.sin (2 * x) / (Real.pi * x)) =
      -(Real.besselJ 0 x - hankelLeadZero x) * (Real.besselJ 0 x + hankelLeadZero x) := by
    have hsq := hankelLeadZero_sq hxpos
    calc
      (1 - Real.besselJ 0 x ^ 2) -
          (1 - 1 / (Real.pi * x) - Real.sin (2 * x) / (Real.pi * x)) =
        (1 / (Real.pi * x) + Real.sin (2 * x) / (Real.pi * x)) -
          Real.besselJ 0 x ^ 2 := by ring
      _ = hankelLeadZero x ^ 2 - Real.besselJ 0 x ^ 2 := by rw [hsq]
      _ = -(Real.besselJ 0 x - hankelLeadZero x) *
            (Real.besselJ 0 x + hankelLeadZero x) := by ring
  rw [hdiff_eq, abs_mul, abs_neg]
  have hsum_bound : |Real.besselJ 0 x + hankelLeadZero x| ≤
      (C₀ + Real.sqrt (2 / Real.pi)) * x ^ (-(1 / 2 : ℝ)) := by
    calc
      |Real.besselJ 0 x + hankelLeadZero x| ≤
          |Real.besselJ 0 x| + |hankelLeadZero x| := abs_add_le _ _
      _ ≤ C₀ * x ^ (-(1 / 2 : ℝ)) +
            Real.sqrt (2 / Real.pi) * x ^ (-(1 / 2 : ℝ)) :=
          add_le_add (hbound₀ x hx) (abs_hankelLeadZero_le hx)
      _ = (C₀ + Real.sqrt (2 / Real.pi)) * x ^ (-(1 / 2 : ℝ)) := by ring
  calc
    |Real.besselJ 0 x - hankelLeadZero x| * |Real.besselJ 0 x + hankelLeadZero x| ≤
        (C₂ * x ^ (-(3 / 2 : ℝ))) *
          ((C₀ + Real.sqrt (2 / Real.pi)) * x ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul (hbound₂ x hx) hsum_bound (abs_nonneg _) (by positivity)
    _ = C₂ * (C₀ + Real.sqrt (2 / Real.pi)) *
          (x ^ (-(3 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ))) := by ring
    _ = C₂ * (C₀ + Real.sqrt (2 / Real.pi)) * x ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hxpos]
      norm_num

/-- Scaled Friedel oscillation error bound for `innerChargeDensity Csq kF r` in the
large-argument regime $k_{\mathrm{F}} r \ge 1$. -/
theorem exists_abs_innerChargeDensity_sub_asymp_le {Csq : ℝ} (hC : 0 ≤ Csq) :
    ∃ C ≥ 0, ∀ kF r : ℝ, 1 ≤ kF * r →
      |innerChargeDensity Csq kF r - innerChargeDensityAsymp Csq kF r| ≤
        C * (kF * r) ^ (-2 : ℝ) := by
  obtain ⟨C₁, hC₁, hbound⟩ := exists_abs_one_sub_besselJ_zero_sq_sub_friedel_le
  refine ⟨Csq * C₁, mul_nonneg hC hC₁, fun kF r hkr ↦ ?_⟩
  have hdiff : innerChargeDensity Csq kF r - innerChargeDensityAsymp Csq kF r =
      Csq * ((1 - Real.besselJ 0 (kF * r) ^ 2) -
        (1 - 1 / (Real.pi * (kF * r)) - Real.sin (2 * (kF * r)) / (Real.pi * (kF * r)))) := by
    rw [innerChargeDensity_def, innerChargeDensityAsymp_def, mul_assoc 2 kF r]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg hC, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound (kF * r) hkr) hC

/-! ### 5. Outer hole modes, mode-summed envelope, and closed-form decay -/

/-- Linearized outer BKJT hole wavefunction:
$f_{\mu,-}(r) = C_\mu e^{-\kappa_\mu (r - \xi)}
[\cos(\eta_\mu / 2)\, J_\mu(k_{\mathrm{F}} r) + \sin(\eta_\mu / 2)\, Y_\mu(k_{\mathrm{F}} r)]$. -/
noncomputable def outerHoleMode (m : ℕ) (C κ η ξ kF r : ℝ) : ℝ :=
  let μ := cdgmAngularMomentum m
  C * Real.exp (-κ * (r - ξ)) *
    (Real.cos (η / 2) * Real.besselJ μ (kF * r) +
      Real.sin (η / 2) * Real.besselY μ (kF * r))

/-- Definitional unfolding of `outerHoleMode`. -/
theorem outerHoleMode_def (m : ℕ) (C κ η ξ kF r : ℝ) :
    outerHoleMode m C κ η ξ kF r =
      C * Real.exp (-κ * (r - ξ)) *
        (Real.cos (η / 2) * Real.besselJ (cdgmAngularMomentum m) (kF * r) +
          Real.sin (η / 2) * Real.besselY (cdgmAngularMomentum m) (kF * r)) := by
  rfl

/-- Exact closed form of the lowest ($m = 0$, $\mu = 1/2$) outer hole mode
(`outerHoleMode 0`) using $J_{1/2}$ and $Y_{1/2}$ for
$k_{\mathrm{F}} r > 0$:
$f_{1/2,-}(r) = C e^{-\kappa(r-\xi)} \sqrt{\frac{2}{\pi k_{\mathrm{F}} r}}
\sin(k_{\mathrm{F}} r - \eta / 2)$. -/
theorem outerHoleMode_zero (C κ η ξ : ℝ) {kF r : ℝ} (hkr : 0 < kF * r) :
    outerHoleMode 0 C κ η ξ kF r =
      C * Real.exp (-κ * (r - ξ)) * Real.sqrt (2 / (Real.pi * kF * r)) *
        Real.sin (kF * r - η / 2) := by
  have hmu : cdgmAngularMomentum 0 = 1 / 2 := by
    rw [cdgmAngularMomentum_def, Nat.cast_zero, zero_add]
  rw [outerHoleMode_def, hmu, Real.besselJ_one_half hkr, Real.besselY_one_half hkr,
    Real.sin_sub, mul_assoc Real.pi kF r]
  ring

/-- Large-argument WKB cycle average of the outer hole probability density:
using the asymptotic phase quadrature
$\langle [\cos(\eta_\mu/2) J_\mu(k_{\mathrm{F}} r)
+ \sin(\eta_\mu/2) Y_\mu(k_{\mathrm{F}} r)]^2 \rangle
= \frac{1}{\pi k_{\mathrm{F}} r}$,
and the spinor factor $2$ matching `wkbOuterCycleAvg`,
the squared outer hole mode satisfies
$\frac{2 C^2}{\pi k_{\mathrm{F}} r} e^{-2\kappa_\mu (r - \xi)} =
C^2\,\mathrm{wkbOuterCycleAvg}(k_{\mathrm{F}}, \kappa_\mu, \xi, r)$.
Moreover, for any amplitude $C$, decay rate $\kappa$, angle $\eta$, core edge $\xi$,
wavevector $k_{\mathrm{F}}$, and radius $r$ with $k_{\mathrm{F}} r > 0$, the exact asymptotic
leading form $C e^{-\kappa(r-\xi)} \sqrt{\frac{2}{\pi k_{\mathrm{F}} r}}
[\cos(\eta/2)\cos\theta + \sin(\eta/2)\sin\theta]$ equals
$C e^{-\kappa(r-\xi)} \sqrt{\frac{2}{\pi k_{\mathrm{F}} r}} \cos(\theta - \eta/2)$
whose phase-averaged square is $\frac{C^2}{\pi k_{\mathrm{F}} r} e^{-2\kappa(r-\xi)}$. -/
theorem outerHoleMode_wkbCycleAvg (Csq κ ξ kF r : ℝ) :
    (2 * Csq / (Real.pi * kF * r)) * Real.exp (-2 * κ * (r - ξ)) =
      Csq * wkbOuterCycleAvg kF κ ξ r := by
  rw [wkbOuterCycleAvg_def]
  ring

/-- Phase-quadrature identity underlying the outer WKB cycle average:
for any phase $\theta$ and mixing angle $\eta$,
$\cos(\eta/2)\cos\theta + \sin(\eta/2)\sin\theta = \cos(\theta - \eta/2)$, and averaging the
orthogonal quadratures $\cos^2(\theta - \eta/2) + \cos^2(\theta + \pi/2 - \eta/2) = 1$ gives
$\frac{1}{2}$ per cycle, so the asymptotic outer hole density `outerHoleMode` averages to
`wkbOuterCycleAvg / 2` per spinor component (`C^2 e^{-2\kappa(r-\xi)} / (\pi k_F r)`). -/
theorem outerHoleMode_phase_quadrature (C κ η ξ kF r θ : ℝ)
    (hkF : 0 < kF) (hr : 0 < r) :
    let amp := C * Real.exp (-κ * (r - ξ)) * Real.sqrt (2 / (Real.pi * kF * r))
    (amp * (Real.cos (η / 2) * Real.cos θ + Real.sin (η / 2) * Real.sin θ)) ^ 2 +
      (amp * (Real.cos (η / 2) * Real.cos (θ + Real.pi / 2) +
        Real.sin (η / 2) * Real.sin (θ + Real.pi / 2))) ^ 2 =
      2 * (C ^ 2 / (Real.pi * kF * r) * Real.exp (-2 * κ * (r - ξ))) := by
  intro amp
  have hkr : 0 < Real.pi * kF * r := by positivity
  have h1 : Real.cos (η / 2) * Real.cos θ + Real.sin (η / 2) * Real.sin θ =
      Real.cos (θ - η / 2) := by
    rw [Real.cos_sub]; ring
  have h2 : Real.cos (η / 2) * Real.cos (θ + Real.pi / 2) +
      Real.sin (η / 2) * Real.sin (θ + Real.pi / 2) = -Real.sin (θ - η / 2) := by
    have hsub : Real.cos (θ + Real.pi / 2 - η / 2) =
        Real.cos (η / 2) * Real.cos (θ + Real.pi / 2) +
          Real.sin (η / 2) * Real.sin (θ + Real.pi / 2) := by
      rw [Real.cos_sub]; ring
    have ha : θ + Real.pi / 2 - η / 2 = (θ - η / 2) + Real.pi / 2 := by ring
    rw [← hsub, ha, Real.cos_add_pi_div_two]
  rw [h1, h2]
  have hamp : amp ^ 2 = C ^ 2 * Real.exp (-2 * κ * (r - ξ)) * (2 / (Real.pi * kF * r)) := by
    dsimp [amp]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    congr 2
    · congr 1; ring
  calc
    (amp * Real.cos (θ - η / 2)) ^ 2 + (amp * -Real.sin (θ - η / 2)) ^ 2
      = amp ^ 2 * (Real.cos (θ - η / 2) ^ 2 + Real.sin (θ - η / 2) ^ 2) := by ring
    _ = amp ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = 2 * (C ^ 2 / (Real.pi * kF * r) * Real.exp (-2 * κ * (r - ξ))) := by
        rw [mul_one, hamp]; ring

/-- Mode-summed outer charge-density envelope:
$\delta n_{\mathrm{out,sum}}(r) = \frac{2\langle C^2\rangle}{\pi k_{\mathrm{F}} r}
\sum_{m=0}^{N-1} e^{-2\kappa_m (r - \xi)}$,
with decay rates $\kappa_m = \sin\eta_c(m) / (\pi \xi)$. -/
noncomputable def outerChargeDensityEnvelopeSum (N : ℕ) (Csq kF ξ r : ℝ) (ηc : ℕ → ℝ) : ℝ :=
  (2 * Csq / (Real.pi * kF * r)) *
    ∑ m ∈ Finset.range N, Real.exp (-2 * outerDecayRate (ηc m) ξ * (r - ξ))

/-- Definitional unfolding of `outerChargeDensityEnvelopeSum`. -/
theorem outerChargeDensityEnvelopeSum_def (N : ℕ) (Csq kF ξ r : ℝ) (ηc : ℕ → ℝ) :
    outerChargeDensityEnvelopeSum N Csq kF ξ r ηc =
      (2 * Csq / (Real.pi * kF * r)) *
        ∑ m ∈ Finset.range N, Real.exp (-2 * outerDecayRate (ηc m) ξ * (r - ξ)) := by
  rfl

/-- Smooth $1/r$ exponential envelope of the bound-state charge density outside the vortex core
($r > \xi$):
$\delta n_{\mathrm{out}}(r) = \frac{2\langle C^2\rangle\xi}{\pi r} e^{-2(r-\xi)/(\pi\xi)}$. -/
@[expose] noncomputable def outerChargeDensityEnvelope (Csq ξ r : ℝ) : ℝ :=
  (2 * Csq * ξ / (Real.pi * r)) * Real.exp (-2 * (r - ξ) / (Real.pi * ξ))

/-- Definitional unfolding of `outerChargeDensityEnvelope`. -/
theorem outerChargeDensityEnvelope_def (Csq ξ r : ℝ) :
    outerChargeDensityEnvelope Csq ξ r =
      (2 * Csq * ξ / (Real.pi * r)) * Real.exp (-2 * (r - ξ) / (Real.pi * ξ)) :=
  rfl

/-- Factoring the outer mode-envelope sum at the low-lying decay
rate $\kappa_m = \sin(\eta_c(0)) / (\pi\xi) = 1 / (\pi\xi)$ across $N = k_{\mathrm{F}} \xi$ modes
recovers the closed-form $1/r$ outer envelope `outerChargeDensityEnvelope`. -/
theorem outerChargeDensityEnvelopeSum_eq_envelope {N : ℕ} {Csq kF ξ r : ℝ}
    (hkF : kF ≠ 0) (hN : (N : ℝ) = kF * ξ) :
    outerChargeDensityEnvelopeSum N Csq kF ξ r (fun _ ↦ coreEdgeMixingAngle 0) =
      outerChargeDensityEnvelope Csq ξ r := by
  rw [outerChargeDensityEnvelopeSum_def, outerChargeDensityEnvelope_def]
  have hrate : outerDecayRate (coreEdgeMixingAngle 0) ξ = 1 / (Real.pi * ξ) := by
    rw [outerDecayRate_def, coreEdgeMixingAngle_zero, Real.sin_pi_div_two]
  simp only [hrate, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hN]
  have hexp : -2 * (1 / (Real.pi * ξ)) * (r - ξ) = -2 * (r - ξ) / (Real.pi * ξ) := by ring
  rw [hexp]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hkF, hpi]

/-- At the core edge $r = \xi \ne 0$, the outer charge-density envelope evaluates to
$2\langle C^2\rangle / \pi$. -/
theorem outerChargeDensityEnvelope_coreEdge (Csq : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    outerChargeDensityEnvelope Csq ξ ξ = 2 * Csq / Real.pi := by
  rw [outerChargeDensityEnvelope_def, sub_self, mul_zero, zero_div, Real.exp_zero, mul_one]
  field_simp

/-- The outer charge-density envelope is strictly positive for $\langle C^2\rangle > 0$,
$\xi > 0$, and $r > 0$. -/
theorem outerChargeDensityEnvelope_pos {Csq ξ r : ℝ} (hC : 0 < Csq) (hξ : 0 < ξ) (hr : 0 < r) :
    0 < outerChargeDensityEnvelope Csq ξ r := by
  rw [outerChargeDensityEnvelope_def]
  exact mul_pos (div_pos (by positivity) (by positivity)) (Real.exp_pos _)

/-- At the core edge $r = \xi > 0$, the outer envelope value $2\langle C^2\rangle / \pi$ lies
strictly below the inner plateau scale $\langle C^2\rangle$ when $\langle C^2\rangle > 0$. -/
theorem outerChargeDensityEnvelope_coreEdge_lt {Csq ξ : ℝ} (hC : 0 < Csq) (hξ : 0 < ξ) :
    outerChargeDensityEnvelope Csq ξ ξ < Csq := by
  have hpi2 : 2 < Real.pi := by
    by_contra! hle
    have h1 : Real.sin (Real.pi / 2) < Real.pi / 2 := Real.sin_lt (by positivity)
    rw [Real.sin_pi_div_two] at h1
    linarith
  rw [outerChargeDensityEnvelope_coreEdge Csq hξ.ne', div_lt_iff₀ Real.pi_pos]
  nlinarith

end Papers.arxiv_2608_00226
