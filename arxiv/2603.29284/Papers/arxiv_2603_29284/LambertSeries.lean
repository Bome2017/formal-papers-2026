module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi C. Bhat, B. R. Srivatsa Kumar, "On
   new identities connecting Ramanujan-Göllnitz-Gordon continued fraction and Ramanujan's
   continued fraction of order four", arXiv:2603.29284, https://arxiv.org/abs/2603.29284.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2603_29284.Eisenstein1Psi1

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Lambert Series, Divisor Sums, and the Section 4 Generalized Lambert Series $F_1(q)$

Formalization of the new mathematical content added in `arXiv:2603.29284v2`
(`Identities_on_RGGCF_and_RCF_4_ArXiv_2.tex`, Section 2
lines 109--126 and Section 4 lines 476--502) under standard Lean axioms.

## Main declarations

* Section 2 Lambert series and divisor-sum expansion: `lambertSeries`, `lambertSeries_def`,
  `lambertSeries_zero`, `one_div_one_sub_pow_eq_tsum`, `pow_div_one_sub_pow_eq_tsum`,
  `summable_norm_lambertSeries`, `summable_norm_divisorSum_mul_pow`,
  `lambertSeries_eq_tsum_divisors`, `lambertSeries_one_witness`.
* Section 4 generalized Lambert series $F_1(q)$ and bridges to `Eisenstein1Psi1`:
  `lambertF₁`, `lambertF₁_def`, `lambertF₁_zero`, `lambertF₁_neg`,
  `lambertF₁_eq_eisenstein_4_1_lhs`, `lambertF₁_eq_eta_H`, `lambertF₁_eq_eta_phi_psi`.
* Character $\chi(d)$ modulo $8$ and Fourier/divisor-sum coefficients: `chiModEight`,
  `printedF₁Coeff`, `lambertF₁Coeff`, `lambertF₁Coeff_def`,
  `summable_norm_lambertF₁Coeff_mul_pow`, `lambertF₁_eq_tsum`, `lambertF₁_eq_tsum_odd`.
* Euler derivative $q \frac{d}{dq} F_1(q)$ and Section 4 counterexample: `hasDerivAt_lambertF₁`,
  `mul_deriv_lambertF₁_eq_tsum`, `mul_deriv_lambertF₁_eq_tsum_odd`, `printedF₁Series`,
  `printedF₁Series_def`, `printedF₁DerivSeries`, `printedF₁DerivSeries_def`,
  `printedF₁Series_eq_add_sq`, `printedF₁DerivSeries_eq_add_sq`,
  `erratum_F1_fourier_counterexample`, `lambertF₁_deriv_witness`.

## Source correspondence

* `Identities_on_RGGCF_and_RCF_4_ArXiv_2.tex` (`arXiv:2603.29284v2`):
  - Section 2, lines 109--126: `lambertSeries` through `lambertSeries_eq_tsum_divisors`.
  - Section 4, lines 476--502: `lambertF₁`, `chiModEight`, repaired Fourier expansion
    `lambertF₁_eq_tsum` / `lambertF₁_eq_tsum_odd`, Euler derivative `mul_deriv_lambertF₁_eq_tsum`,
    and `erratum_F1_fourier_counterexample`.
-/

public section

namespace Papers.arxiv_2603_29284

open Complex Filter Topology

/-! ### Private analytic and arithmetic helpers -/

section Helpers

private lemma norm_pow_lt_one_pos' {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : 0 < n) :
    ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn.ne'

private lemma norm_one_sub_pow_ge {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    1 - ‖q‖ ≤ ‖1 - q ^ n‖ := by
  have htri := norm_sub_norm_le (1 : ℂ) (q ^ n)
  rw [norm_one, norm_pow] at htri
  have hle : ‖q‖ ^ n ≤ ‖q‖ := by
    simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg q) hq.le hn
  linarith

private lemma nat_sq_le_two_mul_two_pow : ∀ m : ℕ, m ^ 2 ≤ 2 * 2 ^ m
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | m + 5 => by
      have ih := nat_sq_le_two_mul_two_pow (m + 4)
      have h1 : (m + 5) ^ 2 ≤ 2 * (m + 4) ^ 2 := by
        calc (m + 5) ^ 2 = m ^ 2 + 10 * m + 25 := by ring
          _ ≤ (m ^ 2 + 10 * m + 25) + (m ^ 2 + 6 * m + 7) := Nat.le_add_right _ _
          _ = 2 * (m + 4) ^ 2 := by ring
      calc (m + 5) ^ 2 ≤ 2 * (m + 4) ^ 2 := h1
        _ ≤ 2 * (2 * 2 ^ (m + 4)) := Nat.mul_le_mul_left 2 ih
        _ = 2 * 2 ^ (m + 5) := by rw [pow_succ]; ring

end Helpers

/-! ### Section 2: Lambert series and divisor-sum expansion -/

section Section2

/-- General Lambert series $L(q) = \sum_{n=1}^{\infty} a_n \frac{q^n}{1 - q^n}$ indexed by
$n - 1 \in \mathbb{N}$ (so `a (n + 1)` is $a_{n+1}$). -/
noncomputable def lambertSeries (a : ℕ → ℂ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, a (n + 1) * (q ^ (n + 1) / (1 - q ^ (n + 1)))

/-- Defining formula for `lambertSeries`. -/
theorem lambertSeries_def (a : ℕ → ℂ) (q : ℂ) :
    lambertSeries a q = ∑' n : ℕ, a (n + 1) * (q ^ (n + 1) / (1 - q ^ (n + 1))) := by rfl

/-- Evaluation `lambertSeries a 0 = 0`. -/
@[simp] theorem lambertSeries_zero (a : ℕ → ℂ) : lambertSeries a 0 = 0 := by
  simp [lambertSeries_def]

/-- Geometric series expansion $(1 - q^n)^{-1} = \sum_{m=0}^{\infty} q^{mn}$ for
$\lVert q \rVert < 1$ and $n \ge 1$. -/
theorem one_div_one_sub_pow_eq_tsum {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    1 / (1 - q ^ n) = ∑' m : ℕ, q ^ (m * n) := by
  have hqn : ‖q ^ n‖ < 1 := norm_pow_lt_one_pos' hq (by omega)
  rw [one_div, ← tsum_geometric_of_norm_lt_one hqn]
  refine tsum_congr fun m ↦ ?_
  rw [← pow_mul, mul_comm]

/-- Shifted geometric series expansion $q^n / (1 - q^n) = \sum_{m=0}^{\infty} q^{(m+1)n}$ for
$\lVert q \rVert < 1$ and $n \ge 1$. -/
theorem pow_div_one_sub_pow_eq_tsum {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    q ^ n / (1 - q ^ n) = ∑' m : ℕ, q ^ ((m + 1) * n) := by
  have hqn : ‖q ^ n‖ < 1 := norm_pow_lt_one_pos' hq (by omega)
  have hsum : Summable fun m : ℕ ↦ q ^ (m * n) :=
    (summable_geometric_of_norm_lt_one hqn).congr fun m ↦ by rw [← pow_mul, mul_comm]
  rw [div_eq_mul_one_div, one_div_one_sub_pow_eq_tsum hq hn, ← hsum.tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [← pow_add, show n + m * n = (m + 1) * n by ring]

/-- Absolute convergence of `lambertSeries a q` under $\lVert q \rVert < 1$ and the sharp
condition $\sum_{n \ge 1} \lVert a_n \rVert \lVert q \rVert^n < \infty$. -/
theorem summable_norm_lambertSeries {a : ℕ → ℂ} {q : ℂ} (hq : ‖q‖ < 1)
    (ha : Summable fun n : ℕ ↦ ‖a (n + 1)‖ * ‖q‖ ^ (n + 1)) :
    Summable fun n : ℕ ↦ ‖a (n + 1) * (q ^ (n + 1) / (1 - q ^ (n + 1)))‖ := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (ha.mul_left (1 / (1 - ‖q‖)))
  have hden := norm_one_sub_pow_ge hq (Nat.succ_pos n)
  rw [norm_mul, norm_div, norm_pow]
  calc ‖a (n + 1)‖ * (‖q‖ ^ (n + 1) / ‖1 - q ^ (n + 1)‖)
      ≤ ‖a (n + 1)‖ * (‖q‖ ^ (n + 1) / (1 - ‖q‖)) := by gcongr
    _ = 1 / (1 - ‖q‖) * (‖a (n + 1)‖ * ‖q‖ ^ (n + 1)) := by ring

private lemma summable_norm_lambert_prod {a : ℕ → ℂ} {q : ℂ} (hq : ‖q‖ < 1)
    (ha : Summable fun n : ℕ ↦ ‖a (n + 1)‖ * ‖q‖ ^ (n + 1)) :
    Summable fun p : ℕ+ × ℕ+ ↦ ‖a (p.1 : ℕ) * q ^ ((p.1 : ℕ) * (p.2 : ℕ))‖ := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun d ↦ ?_, ?_⟩
  · have hqd : ‖(‖q‖ ^ (d : ℕ))‖ < 1 := by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg q) _)]
      exact pow_lt_one₀ (norm_nonneg q) hq d.2.ne'
    have hgeom : Summable fun m : ℕ+ ↦ (‖q‖ ^ (d : ℕ)) ^ (m : ℕ) :=
      (summable_geometric_of_norm_lt_one hqd).subtype _
    refine (hgeom.mul_left ‖a (d : ℕ)‖).congr fun m ↦ ?_
    rw [norm_mul, norm_pow, pow_mul]
  · have ha_pnat : Summable fun d : ℕ+ ↦ ‖a (d : ℕ)‖ * ‖q‖ ^ (d : ℕ) := by
      refine (ha.comp_injective (fun (d e : ℕ+) (h : (d : ℕ) - 1 = (e : ℕ) - 1) ↦
        Subtype.ext (Nat.pred_inj d.2 e.2 h))).congr fun d ↦ ?_
      have hd0 : 0 < (d : ℕ) := d.2
      rw [Function.comp_apply, show (d : ℕ) - 1 + 1 = (d : ℕ) by omega]
    refine Summable.of_nonneg_of_le (fun d ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun d ↦ ?_) (ha_pnat.mul_left (1 / (1 - ‖q‖)))
    have hqd : ‖(‖q‖ ^ (d : ℕ))‖ < 1 := by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg q) _)]
      exact pow_lt_one₀ (norm_nonneg q) hq d.2.ne'
    have hinner : ∑' m : ℕ+, ‖a (d : ℕ) * q ^ ((d : ℕ) * (m : ℕ))‖ =
        ‖a (d : ℕ)‖ * (‖q‖ ^ (d : ℕ) / (1 - ‖q‖ ^ (d : ℕ))) := by
      let g : ℕ+ → ℝ := fun m ↦ (‖q‖ ^ (d : ℕ)) ^ (m : ℕ)
      have hgs : Summable g := (summable_geometric_of_norm_lt_one hqd).subtype _
      have hg : ∑' m : ℕ+, g m = ‖q‖ ^ (d : ℕ) / (1 - ‖q‖ ^ (d : ℕ)) := by
        dsimp only [g]
        rw [tsum_pnat_eq_tsum_succ]
        have hs : Summable fun m : ℕ ↦ (‖q‖ ^ (d : ℕ)) ^ m := summable_geometric_of_norm_lt_one hqd
        rw [show (∑' m : ℕ, (‖q‖ ^ (d : ℕ)) ^ (m + 1)) =
            (‖q‖ ^ (d : ℕ)) * ∑' m : ℕ, (‖q‖ ^ (d : ℕ)) ^ m by
          rw [← hs.tsum_mul_left]; refine tsum_congr fun m ↦ by rw [pow_succ']]
        rw [tsum_geometric_of_norm_lt_one hqd, div_eq_mul_inv]
      rw [← hg, ← hgs.tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      dsimp only [g]
      rw [norm_mul, norm_pow, pow_mul]
    rw [hinner]
    have hden : 1 - ‖q‖ ≤ 1 - ‖q‖ ^ (d : ℕ) := by
      have hle : ‖q‖ ^ (d : ℕ) ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq.le d.2.ne'
      linarith
    calc ‖a (d : ℕ)‖ * (‖q‖ ^ (d : ℕ) / (1 - ‖q‖ ^ (d : ℕ)))
        ≤ ‖a (d : ℕ)‖ * (‖q‖ ^ (d : ℕ) / (1 - ‖q‖)) := by gcongr
      _ = 1 / (1 - ‖q‖) * (‖a (d : ℕ)‖ * ‖q‖ ^ (d : ℕ)) := by ring

private lemma summable_lambert_sigma {a : ℕ → ℂ} {q : ℂ} (hq : ‖q‖ < 1)
    (ha : Summable fun n : ℕ ↦ ‖a (n + 1)‖ * ‖q‖ ^ (n + 1)) :
    Summable fun x : (Σ N : ℕ+, Nat.divisorsAntidiagonal N) ↦
      ‖a x.2.1.1 * q ^ (x.1 : ℕ)‖ := by
  have hp := (sigmaAntidiagonalEquivProd.summable_iff).mpr (summable_norm_lambert_prod hq ha)
  refine hp.congr fun x ↦ ?_
  simp only [Function.comp_apply, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors,
    Equiv.coe_fn_mk, PNat.mk_coe, (Nat.mem_divisorsAntidiagonal.mp x.2.2).1]

/-- Absolute convergence of the divisor-sum power series
$\sum_{N=1}^{\infty} (\sum_{d \mid N} a_d) q^N$ under $\lVert q \rVert < 1$ and
$\sum_{n \ge 1} \lVert a_n \rVert \lVert q \rVert^n < \infty$. -/
theorem summable_norm_divisorSum_mul_pow {a : ℕ → ℂ} {q : ℂ} (hq : ‖q‖ < 1)
    (ha : Summable fun n : ℕ ↦ ‖a (n + 1)‖ * ‖q‖ ^ (n + 1)) :
    Summable fun N : ℕ ↦ ‖(∑ d ∈ (N + 1).divisors, a d) * q ^ (N + 1)‖ := by
  have hs := summable_lambert_sigma hq ha
  rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)] at hs
  have hpnat : Summable fun N : ℕ+ ↦ ‖(∑ d ∈ (N : ℕ).divisors, a d) * q ^ (N : ℕ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hs.2
    rw [tsum_fintype, Finset.univ_eq_attach,
      (N : ℕ).divisorsAntidiagonal.sum_attach (fun x ↦ ‖a x.1 * q ^ (N : ℕ)‖),
      Nat.sum_divisorsAntidiagonal (fun d _ ↦ ‖a d * q ^ (N : ℕ)‖), Finset.sum_mul]
    exact norm_sum_le _ _
  exact (hpnat.comp_injective Nat.succPNat_injective).congr fun N ↦ by
    simp [Nat.succPNat]

/-- Divisor-sum expansion of a Lambert series:
$\sum_{n=1}^{\infty} a_n \frac{q^n}{1 - q^n} = \sum_{N=1}^{\infty} (\sum_{d \mid N} a_d) q^N$. -/
theorem lambertSeries_eq_tsum_divisors {a : ℕ → ℂ} {q : ℂ} (hq : ‖q‖ < 1)
    (ha : Summable fun n : ℕ ↦ ‖a (n + 1)‖ * ‖q‖ ^ (n + 1)) :
    lambertSeries a q = ∑' N : ℕ, (∑ d ∈ (N + 1).divisors, a d) * q ^ (N + 1) := by
  let F : ℕ+ × ℕ+ → ℂ := fun p ↦ a (p.1 : ℕ) * q ^ ((p.1 : ℕ) * (p.2 : ℕ))
  have hF : Summable F := (summable_norm_lambert_prod hq ha).of_norm
  have hLHS : ∑' p : ℕ+ × ℕ+, F p = lambertSeries a q := by
    rw [hF.tsum_prod]
    dsimp only [F]
    rw [tsum_pnat_eq_tsum_succ (f := fun n ↦ ∑' c : ℕ+, a n * q ^ (n * (c : ℕ)))]
    refine tsum_congr fun n ↦ ?_
    rw [pow_div_one_sub_pow_eq_tsum hq (Nat.succ_pos n)]
    have hqn : ‖q ^ (n + 1)‖ < 1 := norm_pow_lt_one_pos' hq (Nat.succ_pos n)
    have hinner : Summable fun m : ℕ ↦ q ^ ((m + 1) * (n + 1)) := by
      refine ((summable_geometric_of_norm_lt_one hqn).comp_injective Nat.succ_injective).congr
        fun m ↦ ?_
      rw [Function.comp_apply, ← pow_mul, mul_comm]
    rw [tsum_pnat_eq_tsum_succ (f := fun m ↦ a (n + 1) * q ^ ((n + 1) * m)),
      ← hinner.tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [show (n + 1) * (m + 1) = (m + 1) * (n + 1) by ring]
  have hSigma : Summable (F ∘ sigmaAntidiagonalEquivProd) :=
    (sigmaAntidiagonalEquivProd.summable_iff).mpr hF
  have hRHS : ∑' p : ℕ+ × ℕ+, F p =
      ∑' N : ℕ, (∑ d ∈ (N + 1).divisors, a d) * q ^ (N + 1) := by
    rw [← sigmaAntidiagonalEquivProd.tsum_eq]
    change ∑' x, (F ∘ sigmaAntidiagonalEquivProd) x = _
    rw [hSigma.tsum_sigma]
    simp only [Function.comp_apply, F, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors,
      Equiv.coe_fn_mk, PNat.mk_coe, tsum_fintype, Finset.univ_eq_attach]
    rw [tsum_pnat_eq_tsum_succ (f := fun N ↦
        ∑ x ∈ N.divisorsAntidiagonal.attach, a x.1.1 * q ^ (x.1.1 * x.1.2))]
    refine tsum_congr fun N ↦ ?_
    rw [(N + 1).divisorsAntidiagonal.sum_attach (fun x ↦ a x.1 * q ^ (x.1 * x.2)),
      Finset.sum_congr rfl (fun x hx ↦ by rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]),
      Nat.sum_divisorsAntidiagonal (fun d _ ↦ a d * q ^ (N + 1)), Finset.sum_mul]
  exact hLHS.symm.trans hRHS

private lemma lambertSeries_one_half_ne_zero : lambertSeries (fun _ ↦ 1) (1 / 2) ≠ 0 := by
  let g : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1) / (1 - (1 / 2 : ℝ) ^ (n + 1))
  have hg_nonneg : ∀ n, 0 ≤ g n := fun n ↦ by
    have hp : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
    have hpow_pos : 0 < (1 / 2 : ℝ) ^ (n + 1) := pow_pos (by norm_num) _
    exact div_nonneg hpow_pos.le (by linarith)
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le hg_nonneg (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left 2)
    have hp : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
    have hpow_le : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    calc g n ≤ (1 / 2 : ℝ) ^ (n + 1) / (1 / 2) := by
          dsimp only [g]; gcongr; linarith
      _ = 2 * (1 / 2 : ℝ) ^ (n + 1) := by ring
      _ ≤ 2 * (1 / 2 : ℝ) ^ n := by gcongr
  have hre_pos : 0 < ∑' n : ℕ, g n := by
    have h0 : g 0 = 1 := by dsimp only [g]; norm_num
    exact lt_of_lt_of_le (by rw [h0]; norm_num) (hg_sum.le_tsum 0 fun k _ ↦ hg_nonneg k)
  have hcast : lambertSeries (fun _ ↦ 1) (1 / 2) = ((∑' n : ℕ, g n : ℝ) : ℂ) := by
    rw [lambertSeries_def, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    dsimp only [g]
    simp only [one_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [hcast]
  exact Complex.ofReal_ne_zero.mpr hre_pos.ne'

/-- Non-vacuity witness for `lambertSeries`: at $a \equiv 1$ and $q = 1/2$, the Lambert series
evaluates to the divisor-count generating function and is nonzero. -/
theorem lambertSeries_one_witness :
    lambertSeries (fun _ ↦ 1) (1 / 2) =
        ∑' N : ℕ, ((N + 1).divisors.card : ℂ) * (1 / 2 : ℂ) ^ (N + 1) ∧
      lambertSeries (fun _ ↦ 1) (1 / 2) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have ha : Summable fun n : ℕ ↦ ‖(1 : ℂ)‖ * ‖(1 / 2 : ℂ)‖ ^ (n + 1) := by
    have hs : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
      summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    refine (hs.comp_injective Nat.succ_injective).congr fun n ↦ ?_
    rw [Function.comp_apply, norm_one, one_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  refine ⟨?_, lambertSeries_one_half_ne_zero⟩
  have hid := lambertSeries_eq_tsum_divisors (a := fun _ ↦ (1 : ℂ)) (q := (1 / 2 : ℂ)) hq ha
  rw [hid]
  refine tsum_congr fun N ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

end Section2

/-! ### Section 4: Generalized Lambert series $F_1(q)$, character $\chi$, and bridges -/

section LambertF1

/-- Generalized Lambert series
$F_1(q) := \sum_{k=0}^{\infty} \frac{q^{2k+1} + q^{3(2k+1)} - q^{5(2k+1)} - q^{7(2k+1)}}
{1 - q^{8(2k+1)}}$ from Section 4 of `arXiv:2603.29284v2`. -/
noncomputable def lambertF₁ (q : ℂ) : ℂ :=
  ∑' k : ℕ, (q ^ (2 * k + 1) + q ^ (3 * (2 * k + 1)) -
    q ^ (5 * (2 * k + 1)) - q ^ (7 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1)))

/-- Defining series formula for `lambertF₁`. -/
theorem lambertF₁_def (q : ℂ) :
    lambertF₁ q = ∑' k : ℕ, (q ^ (2 * k + 1) + q ^ (3 * (2 * k + 1)) -
      q ^ (5 * (2 * k + 1)) - q ^ (7 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1))) := by rfl

/-- Evaluation `lambertF₁ 0 = 0`. -/
@[simp] theorem lambertF₁_zero : lambertF₁ 0 = 0 := by
  simp [lambertF₁_def]

/-- Oddness $F_1(-q) = -F_1(q)$ for all $q \in \mathbb{C}$. -/
theorem lambertF₁_neg (q : ℂ) : lambertF₁ (-q) = -lambertF₁ q := by
  rw [lambertF₁_def, lambertF₁_def, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  have h1 : (-q) ^ (2 * k + 1) = -(q ^ (2 * k + 1)) := (Odd.neg_pow (by exact ⟨k, rfl⟩) q)
  have h3 : (-q) ^ (3 * (2 * k + 1)) = -(q ^ (3 * (2 * k + 1))) :=
    (Odd.neg_pow (by exact ⟨3 * k + 1, by ring⟩) q)
  have h5 : (-q) ^ (5 * (2 * k + 1)) = -(q ^ (5 * (2 * k + 1))) :=
    (Odd.neg_pow (by exact ⟨5 * k + 2, by ring⟩) q)
  have h7 : (-q) ^ (7 * (2 * k + 1)) = -(q ^ (7 * (2 * k + 1))) :=
    (Odd.neg_pow (by exact ⟨7 * k + 3, by ring⟩) q)
  have h8 : (-q) ^ (8 * (2 * k + 1)) = q ^ (8 * (2 * k + 1)) :=
    (Even.neg_pow (by exact ⟨4 * (2 * k + 1), by ring⟩) q)
  rw [h1, h3, h5, h7, h8]
  ring

/-- Equality between `lambertF₁ q` and the difference of two odd-index series on the left-hand
side of Theorem 4.1 (`Eisenstein1Psi1.eisenstein_4_1_q`) for $\lVert q \rVert < 1$. -/
theorem lambertF₁_eq_eisenstein_4_1_lhs {q : ℂ} (hq : ‖q‖ < 1) :
    lambertF₁ q =
      (∑' k : ℕ, (q ^ (2 * k + 1) + q ^ (3 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1)))) -
        (∑' k : ℕ, (q ^ (5 * (2 * k + 1)) + q ^ (7 * (2 * k + 1))) /
          (1 - q ^ (8 * (2 * k + 1)))) := by
  have hl : Summable fun k : ℕ ↦
      (q ^ (2 * k + 1) + q ^ (3 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1))) :=
    (summable_norm_eisenstein_4_1_left hq).of_norm
  have hr : Summable fun k : ℕ ↦
      (q ^ (5 * (2 * k + 1)) + q ^ (7 * (2 * k + 1))) / (1 - q ^ (8 * (2 * k + 1))) :=
    (summable_norm_eisenstein_4_1_right hq).of_norm
  rw [← hl.tsum_sub hr, lambertF₁_def]
  refine tsum_congr fun k ↦ ?_
  ring

/-- Theorem 4.1 (`\eqref{E1}`) expressed in terms of `lambertF₁ (qParam τ)` on the upper
half-plane $\mathrm{Im}(\tau) > 0$. -/
theorem lambertF₁_eq_eta_H {τ : ℂ} (hτ : 0 < τ.im) :
    lambertF₁ (qParam τ) =
      (_root_.ModularForm.eta (16 * τ) ^ 4 / _root_.ModularForm.eta (8 * τ) ^ 2) *
        ((ramanujanH_sq (qParam τ))⁻¹ + ramanujanH_sq (qParam τ)) := by
  rw [lambertF₁_eq_eisenstein_4_1_lhs (qParam_pos_im hτ), eisenstein_4_1 hτ]

/-- Corollary 4.2 (`\eqref{E2}`) expressed in terms of `lambertF₁ (qParam τ)` on the upper
half-plane $\mathrm{Im}(\tau) > 0$. -/
theorem lambertF₁_eq_eta_phi_psi {τ : ℂ} (hτ : 0 < τ.im) :
    lambertF₁ (qParam τ) =
      (_root_.ModularForm.eta (16 * τ) ^ 4 / _root_.ModularForm.eta (8 * τ) ^ 2) *
        (ramanujanPhi (qParam τ ^ 2) / (qParam τ * ramanujanPsi (qParam τ ^ 8))) := by
  rw [lambertF₁_eq_eisenstein_4_1_lhs (qParam_pos_im hτ), eisenstein_4_2 hτ]

end LambertF1

/-! ### Character $\chi(d)$ modulo $8$ and divisor-sum coefficients -/

section CharacterAndCoeffs

/-- Character $\chi(d)$ modulo $8$ taking $+1$ for $d \equiv 1, 3 \pmod 8$, $-1$ for
$d \equiv 5, 7 \pmod 8$, and $0$ for even $d$. -/
def chiModEight (d : ℕ) : ℤ :=
  match d % 8 with
  | 1 => 1
  | 3 => 1
  | 5 => -1
  | 7 => -1
  | _ => 0

/-- Defining formula for `chiModEight`. -/
theorem chiModEight_def (d : ℕ) :
    chiModEight d = match d % 8 with
      | 1 => 1
      | 3 => 1
      | 5 => -1
      | 7 => -1
      | _ => 0 := by rfl

/-- Evaluation `chiModEight 0 = 0`. -/
@[simp] theorem chiModEight_zero : chiModEight 0 = 0 := by rfl

/-- Evaluation `chiModEight 1 = 1`. -/
@[simp] theorem chiModEight_one : chiModEight 1 = 1 := by rfl

/-- Evaluation `chiModEight d = 1` when $d \equiv 1 \pmod 8$. -/
theorem chiModEight_of_mod_eight_eq_one {d : ℕ} (hd : d % 8 = 1) : chiModEight d = 1 := by
  rw [chiModEight_def, hd]; rfl

/-- Evaluation `chiModEight d = 1` when $d \equiv 3 \pmod 8$. -/
theorem chiModEight_of_mod_eight_eq_three {d : ℕ} (hd : d % 8 = 3) : chiModEight d = 1 := by
  rw [chiModEight_def, hd]; rfl

/-- Evaluation `chiModEight d = -1` when $d \equiv 5 \pmod 8$. -/
theorem chiModEight_of_mod_eight_eq_five {d : ℕ} (hd : d % 8 = 5) : chiModEight d = -1 := by
  rw [chiModEight_def, hd]; rfl

/-- Evaluation `chiModEight d = -1` when $d \equiv 7 \pmod 8$. -/
theorem chiModEight_of_mod_eight_eq_seven {d : ℕ} (hd : d % 8 = 7) : chiModEight d = -1 := by
  rw [chiModEight_def, hd]; rfl

/-- Vanishing of `chiModEight d` for even $d$. -/
theorem chiModEight_of_even {d : ℕ} (hd : Even d) : chiModEight d = 0 := by
  rw [chiModEight_def]
  have hmod : d % 8 = 0 ∨ d % 8 = 2 ∨ d % 8 = 4 ∨ d % 8 = 6 := by
    obtain ⟨k, rfl⟩ := hd
    omega
  rcases hmod with h | h | h | h <;> rw [h] <;> rfl

/-- Uniform bound $\lvert \chi(d) \rvert \le 1$. -/
theorem abs_chiModEight_le_one (d : ℕ) : |chiModEight d| ≤ 1 := by
  rw [chiModEight_def]
  have hlt : d % 8 < 8 := Nat.mod_lt d (by norm_num)
  rcases (by omega : d % 8 = 0 ∨ d % 8 = 1 ∨ d % 8 = 2 ∨ d % 8 = 3 ∨
      d % 8 = 4 ∨ d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7) with
    h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- Periodicity `chiModEight (d + 8) = chiModEight d`. -/
@[simp] theorem chiModEight_add_eight (d : ℕ) : chiModEight (d + 8) = chiModEight d := by
  rw [chiModEight_def, chiModEight_def, Nat.add_mod_right]

/-- Printed divisor-sum coefficient $a(N) = \sum_{d \mid N,\, d\text{ odd}} \chi(d)$ from
`arXiv:2603.29284v2`. -/
def printedF₁Coeff (N : ℕ) : ℤ :=
  ∑ d ∈ N.divisors.filter Odd, chiModEight d

/-- Defining formula for `printedF₁Coeff`. -/
theorem printedF₁Coeff_def (N : ℕ) :
    printedF₁Coeff N = ∑ d ∈ N.divisors.filter Odd, chiModEight d := by rfl

/-- Evaluation `printedF₁Coeff 0 = 0`. -/
@[simp] theorem printedF₁Coeff_zero : printedF₁Coeff 0 = 0 := by rfl

/-- Evaluation `printedF₁Coeff 1 = 1`. -/
@[simp] theorem printedF₁Coeff_one : printedF₁Coeff 1 = 1 := by decide

/-- Since $\chi(d) = 0$ for even $d$, `printedF₁Coeff N` equals $\sum_{d \mid N} \chi(d)$. -/
theorem printedF₁Coeff_eq_sum_divisors (N : ℕ) :
    printedF₁Coeff N = ∑ d ∈ N.divisors, chiModEight d := by
  rw [printedF₁Coeff_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs with hd
  · rfl
  · exact (chiModEight_of_even (Nat.not_odd_iff_even.mp hd)).symm

/-- Doubling invariance `printedF₁Coeff (2 * N) = printedF₁Coeff N` for all $N \in \mathbb{N}$. -/
theorem printedF₁Coeff_two_mul (N : ℕ) : printedF₁Coeff (2 * N) = printedF₁Coeff N := by
  rcases eq_or_ne N 0 with rfl | hN
  · rfl
  · rw [printedF₁Coeff_def, printedF₁Coeff_def]
    congr 1
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or, hN, not_false_eq_true, and_true]
    refine ⟨fun ⟨hd, hodd⟩ ↦ ⟨?_, hodd⟩, fun ⟨hd, hodd⟩ ↦ ⟨dvd_mul_of_dvd_right hd 2, hodd⟩⟩
    exact (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hd

/-- Bound $\lvert \mathrm{printedF}_1\mathrm{Coeff}(N) \rvert \le N$. -/
theorem abs_printedF₁Coeff_le (N : ℕ) : |printedF₁Coeff N| ≤ N := by
  rw [printedF₁Coeff_eq_sum_divisors]
  calc |∑ d ∈ N.divisors, chiModEight d|
      ≤ ∑ d ∈ N.divisors, |chiModEight d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ N.divisors, (1 : ℤ) :=
        Finset.sum_le_sum fun d _ ↦ abs_chiModEight_le_one d
    _ = N.divisors.card := by simp
    _ ≤ N := Int.ofNat_le.mpr (Nat.card_divisors_le_self N)

/-- Repaired Fourier coefficient of $F_1(q)$: `printedF₁Coeff N` for odd $N$, and $0$ for
even $N$. -/
def lambertF₁Coeff (N : ℕ) : ℤ :=
  if Odd N then printedF₁Coeff N else 0

/-- Defining formula for `lambertF₁Coeff`. -/
theorem lambertF₁Coeff_def (N : ℕ) :
    lambertF₁Coeff N = if Odd N then printedF₁Coeff N else 0 := by rfl

/-- Evaluation `lambertF₁Coeff 0 = 0`. -/
@[simp] theorem lambertF₁Coeff_zero : lambertF₁Coeff 0 = 0 := by rfl

/-- Evaluation `lambertF₁Coeff 1 = 1`. -/
@[simp] theorem lambertF₁Coeff_one : lambertF₁Coeff 1 = 1 := by decide

/-- Divisor-quotient characterization `lambertF₁Coeff N = ∑ d ∈ N.divisors with Odd (N / d), χ(d)`.
-/
theorem lambertF₁Coeff_eq_sum_odd_quot (N : ℕ) :
    lambertF₁Coeff N = ∑ d ∈ N.divisors.filter (fun d ↦ Odd (N / d)), chiModEight d := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [lambertF₁Coeff_def]
    split_ifs with hodd
    · rw [printedF₁Coeff_eq_sum_divisors]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ ?_).symm
      exfalso
      apply hnot
      rw [Finset.mem_filter]
      refine ⟨hd, ?_⟩
      have hmul := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
      rw [← hmul] at hodd
      exact (Nat.odd_mul.mp hodd).1
    · symm
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [Finset.mem_filter] at hd
      have hmul := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd.1)
      have heven : Even N := Nat.not_odd_iff_even.mp hodd
      rw [← hmul] at heven
      have hd_even : Even d := by
        rcases Nat.even_mul.mp heven with hq | hd_e
        · exact absurd hq (Nat.not_even_iff_odd.mpr hd.2)
        · exact hd_e
      exact chiModEight_of_even hd_even

/-- Bound $\lvert \mathrm{lambertF}_1\mathrm{Coeff}(N) \rvert \le N$. -/
theorem abs_lambertF₁Coeff_le (N : ℕ) : |lambertF₁Coeff N| ≤ N := by
  rw [lambertF₁Coeff_def]
  split_ifs
  · exact abs_printedF₁Coeff_le N
  · simp

end CharacterAndCoeffs

/-! ### Repaired Fourier expansion of $F_1(q)$ -/

section FourierExpansion

/-- Absolute convergence of the repaired Fourier series of $F_1(q)$ for $\lVert q \rVert < 1$. -/
theorem summable_norm_lambertF₁Coeff_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun N : ℕ ↦ ‖(lambertF₁Coeff (N + 1) : ℂ) * q ^ (N + 1)‖ := by
  have hgeom : Summable fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * ‖q‖ ^ (N + 1) := by
    have hs := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖q‖) (by simpa using hq)
    refine (hs.comp_injective Nat.succ_injective).congr fun N ↦ ?_
    simp [pow_one]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hgeom
  rw [norm_mul, norm_pow, Complex.norm_intCast]
  have habs : |(lambertF₁Coeff (N + 1) : ℝ)| ≤ (N + 1 : ℕ) := by
    exact_mod_cast abs_lambertF₁Coeff_le (N + 1)
  have hle : (|(lambertF₁Coeff (N + 1) : ℝ)| : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := habs
  calc ‖(lambertF₁Coeff (N + 1) : ℝ)‖ * ‖q‖ ^ (N + 1)
      = |(lambertF₁Coeff (N + 1) : ℝ)| * ‖q‖ ^ (N + 1) := by rw [Real.norm_eq_abs]
    _ ≤ ((N + 1 : ℕ) : ℝ) * ‖q‖ ^ (N + 1) := by gcongr

private lemma sum_chiModEight_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    (q ^ n + q ^ (3 * n) - q ^ (5 * n) - q ^ (7 * n)) / (1 - q ^ (8 * n)) =
      ∑' d : ℕ+, (chiModEight (d : ℕ) : ℂ) * q ^ ((d : ℕ) * n) := by
  have hqn : ‖q ^ n‖ < 1 := norm_pow_lt_one_pos' hq hn
  let f : ℕ → ℂ := fun d ↦ (chiModEight d : ℂ) * q ^ (d * n)
  have hf_sum : Summable f := by
    have hqn' : ‖‖q‖ ^ n‖ < 1 := by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg q) _)]
      simpa [norm_pow] using hqn
    refine Summable.of_norm_bounded (summable_geometric_of_norm_lt_one hqn') fun d ↦ ?_
    dsimp only [f]
    rw [norm_mul, norm_pow, Complex.norm_intCast, mul_comm d n, pow_mul]
    have habs : |(chiModEight d : ℝ)| ≤ 1 := by exact_mod_cast abs_chiModEight_le_one d
    simpa [norm_pow] using
      mul_le_of_le_one_left (pow_nonneg (pow_nonneg (norm_nonneg q) n) d) habs
  have hf0 : f 0 = 0 := by simp [f]
  have hpnat : ∑' d : ℕ+, f d = ∑' d : ℕ, f d := by
    rw [tsum_pnat_eq_tsum_succ, hf_sum.tsum_eq_zero_add, hf0, zero_add]
  have hblock : ∑' d : ℕ, f d = ∑' m : ℕ, ∑ r : Fin 8, f (m * 8 + r) :=
    ((Nat.divModEquiv 8).symm.hasSum_iff.mpr hf_sum.hasSum).sum_fiberwise_of_fintype.tsum_eq.symm
  have hterm (m : ℕ) : (∑ r : Fin 8, f (m * 8 + r)) =
      q ^ ((8 * m + 1) * n) + q ^ ((8 * m + 3) * n) -
        q ^ ((8 * m + 5) * n) - q ^ ((8 * m + 7) * n) := by
    rw [Fin.sum_univ_eight]
    dsimp only [f]
    rw [show ((0 : Fin 8) : ℕ) = 0 from rfl, show ((1 : Fin 8) : ℕ) = 1 from rfl,
      show ((2 : Fin 8) : ℕ) = 2 from rfl, show ((3 : Fin 8) : ℕ) = 3 from rfl,
      show ((4 : Fin 8) : ℕ) = 4 from rfl, show ((5 : Fin 8) : ℕ) = 5 from rfl,
      show ((6 : Fin 8) : ℕ) = 6 from rfl, show ((7 : Fin 8) : ℕ) = 7 from rfl,
      chiModEight_of_even ⟨m * 4, by ring⟩,
      chiModEight_of_mod_eight_eq_one (by omega),
      chiModEight_of_even ⟨m * 4 + 1, by ring⟩,
      chiModEight_of_mod_eight_eq_three (by omega),
      chiModEight_of_even ⟨m * 4 + 2, by ring⟩,
      chiModEight_of_mod_eight_eq_five (by omega),
      chiModEight_of_even ⟨m * 4 + 3, by ring⟩,
      chiModEight_of_mod_eight_eq_seven (by omega)]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_one_mul,
      add_zero, zero_add]
    rw [show m * 8 + 1 = 8 * m + 1 by ring, show m * 8 + 3 = 8 * m + 3 by ring,
      show m * 8 + 5 = 8 * m + 5 by ring, show m * 8 + 7 = 8 * m + 7 by ring]
    ring
  have hs_res (r : ℕ) : Summable fun m : ℕ ↦ q ^ ((8 * m + r) * n) := by
    have hq8n : ‖q ^ (8 * n)‖ < 1 := norm_pow_lt_one_pos' hq (by omega)
    refine ((summable_geometric_of_norm_lt_one hq8n).mul_left (q ^ (r * n))).congr fun m ↦ ?_
    rw [← pow_mul, ← pow_add, show r * n + 8 * n * m = (8 * m + r) * n by ring]
  have hres (r : ℕ) : ∑' m : ℕ, q ^ ((8 * m + r) * n) = q ^ (r * n) / (1 - q ^ (8 * n)) := by
    have hq8n : ‖q ^ (8 * n)‖ < 1 := norm_pow_lt_one_pos' hq (by omega)
    have hg : Summable fun m : ℕ ↦ q ^ (m * (8 * n)) :=
      (summable_geometric_of_norm_lt_one hq8n).congr fun m ↦ by rw [← pow_mul, mul_comm]
    rw [div_eq_mul_one_div, one_div_one_sub_pow_eq_tsum hq (n := 8 * n) (by omega),
      ← hg.tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [← pow_add, show r * n + m * (8 * n) = (8 * m + r) * n by ring]
  rw [hpnat, hblock]
  simp_rw [hterm]
  rw [(((hs_res 1).add (hs_res 3)).sub (hs_res 5)).tsum_sub (hs_res 7),
    ((hs_res 1).add (hs_res 3)).tsum_sub (hs_res 5), (hs_res 1).tsum_add (hs_res 3),
    hres 1, hres 3, hres 5, hres 7]
  ring

private lemma summable_lambertF1_prod {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ+ × ℕ+ ↦
      (if Odd (p.2 : ℕ) then (chiModEight (p.1 : ℕ) : ℂ) else 0) *
        q ^ ((p.1 : ℕ) * (p.2 : ℕ)) := by
  have hdom : Summable fun p : ℕ+ × ℕ+ ↦ ‖q‖ ^ ((p.1 : ℕ) * (p.2 : ℕ)) := by
    have h0 := summable_prod_mul_pow 0 (r := ‖q‖) (by simpa using hq)
    refine h0.congr fun p ↦ ?_
    simp [pow_zero]
  refine Summable.of_norm_bounded hdom fun p ↦ ?_
  rw [norm_mul, norm_pow]
  have hc : ‖if Odd (p.2 : ℕ) then (chiModEight (p.1 : ℕ) : ℂ) else 0‖ ≤ 1 := by
    split_ifs
    · rw [Complex.norm_intCast]
      exact_mod_cast abs_chiModEight_le_one (p.1 : ℕ)
    · simp
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) _) hc

/-- Repaired Fourier series expansion of $F_1(q)$ for $\lVert q \rVert < 1$:
$F_1(q) = \sum_{N=1}^{\infty} \mathrm{lambertF}_1\mathrm{Coeff}(N)\, q^N$. -/
theorem lambertF₁_eq_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    lambertF₁ q = ∑' N : ℕ, (lambertF₁Coeff (N + 1) : ℂ) * q ^ (N + 1) := by
  let G : ℕ+ × ℕ+ → ℂ := fun p ↦
    (if Odd (p.2 : ℕ) then (chiModEight (p.1 : ℕ) : ℂ) else 0) *
      q ^ ((p.1 : ℕ) * (p.2 : ℕ))
  have hG : Summable G := summable_lambertF1_prod hq
  have hLHS : ∑' p : ℕ+ × ℕ+, G p = lambertF₁ q := by
    rw [← (Equiv.prodComm ℕ+ ℕ+).tsum_eq]
    simp_rw [Equiv.prodComm_apply]
    rw [hG.prod_symm.tsum_prod]
    have hinner (n : ℕ+) : (∑' d : ℕ+, G (d, n)) =
        if Odd (n : ℕ) then
          (q ^ (n : ℕ) + q ^ (3 * (n : ℕ)) - q ^ (5 * (n : ℕ)) - q ^ (7 * (n : ℕ))) /
            (1 - q ^ (8 * (n : ℕ)))
        else 0 := by
      split_ifs with hodd
      · refine (tsum_congr fun d ↦ ?_).trans (sum_chiModEight_mul_pow hq n.2).symm
        dsimp only [G]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h]
        rfl
      · refine (tsum_congr fun d ↦ ?_).trans tsum_zero
        dsimp only [G]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd, zero_mul]
    change (∑' n : ℕ+, ∑' d : ℕ+, G (d, n)) = _
    rw [tsum_congr fun n ↦ hinner n]
    let emb : ℕ → ℕ+ := fun k ↦ ⟨2 * k + 1, Nat.succ_pos _⟩
    have hemb : Function.Injective emb := fun k₁ k₂ h ↦ by
      have : 2 * k₁ + 1 = 2 * k₂ + 1 := congrArg PNat.val h
      omega
    rw [← hemb.tsum_eq (f := fun n : ℕ+ ↦ if Odd (n : ℕ) then
        (q ^ (n : ℕ) + q ^ (3 * (n : ℕ)) - q ^ (5 * (n : ℕ)) - q ^ (7 * (n : ℕ))) /
          (1 - q ^ (8 * (n : ℕ))) else 0) ?_]
    · rw [lambertF₁_def]
      refine tsum_congr fun k ↦ ?_
      dsimp only [emb]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl⟩ h]
      rfl
    · intro n hn
      rw [Function.mem_support] at hn
      have hodd : Odd (n : ℕ) := by
        by_contra hnot
        exact hn (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k, Subtype.ext hk.symm⟩
  have hSigma : Summable (G ∘ sigmaAntidiagonalEquivProd) :=
    (sigmaAntidiagonalEquivProd.summable_iff).mpr hG
  have hinner_N (N : ℕ+) :
      (∑' x : Nat.divisorsAntidiagonal N, (G ∘ sigmaAntidiagonalEquivProd) ⟨N, x⟩) =
        (lambertF₁Coeff (N : ℕ) : ℂ) * q ^ (N : ℕ) := by
    have hterm (x : Nat.divisorsAntidiagonal N) :
        (G ∘ sigmaAntidiagonalEquivProd) ⟨N, x⟩ =
          (if Odd x.1.2 then (chiModEight x.1.1 : ℂ) else 0) * q ^ (N : ℕ) := by
      have h1 : ((sigmaAntidiagonalEquivProd ⟨N, x⟩).1 : ℕ) = x.1.1 := rfl
      have h2 : ((sigmaAntidiagonalEquivProd ⟨N, x⟩).2 : ℕ) = x.1.2 := rfl
      dsimp only [Function.comp_apply, G]
      rw [h1, h2, (Nat.mem_divisorsAntidiagonal.mp x.2).1]
    rw [tsum_congr hterm, tsum_fintype, Finset.univ_eq_attach,
      (N : ℕ).divisorsAntidiagonal.sum_attach
        (fun x ↦ (if Odd x.2 then (chiModEight x.1 : ℂ) else 0) * q ^ (N : ℕ)),
      Nat.sum_divisorsAntidiagonal
        (fun d e ↦ (if Odd e then (chiModEight d : ℂ) else 0) * q ^ (N : ℕ)),
      ← Finset.sum_mul, lambertF₁Coeff_eq_sum_odd_quot, Finset.sum_filter, Int.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp
  have hRHS : ∑' p : ℕ+ × ℕ+, G p =
      ∑' N : ℕ, (lambertF₁Coeff (N + 1) : ℂ) * q ^ (N + 1) := by
    rw [← sigmaAntidiagonalEquivProd.tsum_eq]
    change ∑' x, (G ∘ sigmaAntidiagonalEquivProd) x = _
    rw [hSigma.tsum_sigma]
    simp_rw [hinner_N]
    exact tsum_pnat_eq_tsum_succ (f := fun N ↦ (lambertF₁Coeff N : ℂ) * q ^ N)
  exact hLHS.symm.trans hRHS

/-- Odd-index Fourier expansion of $F_1(q)$ for $\lVert q \rVert < 1$:
$F_1(q) = \sum_{k=0}^{\infty} \mathrm{printedF}_1\mathrm{Coeff}(2k + 1)\, q^{2k + 1}$. -/
theorem lambertF₁_eq_tsum_odd {q : ℂ} (hq : ‖q‖ < 1) :
    lambertF₁ q = ∑' k : ℕ, (printedF₁Coeff (2 * k + 1) : ℂ) * q ^ (2 * k + 1) := by
  rw [lambertF₁_eq_tsum hq]
  have hemb : Function.Injective (fun k : ℕ ↦ 2 * k) :=
    fun k₁ k₂ (h : 2 * k₁ = 2 * k₂) ↦ by omega
  rw [← hemb.tsum_eq (f := fun N : ℕ ↦ (lambertF₁Coeff (N + 1) : ℂ) * q ^ (N + 1)) ?_]
  · refine tsum_congr fun k ↦ ?_
    rw [lambertF₁Coeff_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl⟩ h]
  · intro N hn
    rw [Function.mem_support] at hn
    have hodd : Odd (N + 1) := by
      by_contra hnot
      exact hn (by simp [lambertF₁Coeff_def, hnot])
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, show (fun k : ℕ ↦ 2 * k) k = N by dsimp only; omega⟩

end FourierExpansion

/-! ### Euler derivative $q \frac{d}{dq} F_1(q)$ and Section 4 counterexample -/

section DerivativeAndErratum

private lemma summable_norm_lambertF1Deriv {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun N : ℕ ↦ ‖(((N + 1 : ℕ) : ℂ) * (lambertF₁Coeff (N + 1) : ℂ)) * q ^ N‖ := by
  have hgeom : Summable fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ 2 * ‖q‖ ^ N := by
    rcases eq_or_ne q 0 with rfl | hq0
    · refine summable_of_ne_finset_zero (s := {0}) fun N hN ↦ ?_
      simp only [Finset.mem_singleton] at hN
      simp [hN]
    · have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      have hs := summable_pow_mul_geometric_of_norm_lt_one 2 (r := ‖q‖) (by simpa using hq)
      refine ((hs.comp_injective Nat.succ_injective).mul_left (‖q‖⁻¹)).congr fun N ↦ ?_
      rw [Function.comp_apply, Nat.succ_eq_add_one, pow_succ' ‖q‖ N, mul_left_comm,
        inv_mul_cancel_left₀ hqpos.ne']
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hgeom
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_intCast]
  have habs : |(lambertF₁Coeff (N + 1) : ℝ)| ≤ (N + 1 : ℕ) := by
    exact_mod_cast abs_lambertF₁Coeff_le (N + 1)
  calc (((N + 1 : ℕ) : ℝ) * ‖(lambertF₁Coeff (N + 1) : ℝ)‖) * ‖q‖ ^ N
      ≤ (((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ)) * ‖q‖ ^ N := by
        rw [Real.norm_eq_abs]; gcongr
    _ = ((N + 1 : ℕ) : ℝ) ^ 2 * ‖q‖ ^ N := by ring

/-- Termwise complex differentiability of `lambertF₁` on $\lVert q \rVert < 1$. -/
theorem hasDerivAt_lambertF₁ {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt lambertF₁
      (∑' N : ℕ, (((N + 1 : ℕ) : ℂ) * (lambertF₁Coeff (N + 1) : ℂ)) * q ^ N) q := by
  let r : ℝ := (‖q‖ + 1) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg q]
  have hqr : ‖q‖ < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  let t : Set ℂ := Metric.ball 0 r
  have ht : IsOpen t := Metric.isOpen_ball
  have h't : IsPreconnected t := (convex_ball (0 : ℂ) r).isPreconnected
  have hq_mem : q ∈ t := by simpa [t, Metric.mem_ball, dist_zero_right] using hqr
  have h0_mem : (0 : ℂ) ∈ t := Metric.mem_ball_self hr_pos
  let g : ℕ → ℂ → ℂ := fun N z ↦ (lambertF₁Coeff (N + 1) : ℂ) * z ^ (N + 1)
  let g' : ℕ → ℂ → ℂ := fun N z ↦ (((N + 1 : ℕ) : ℂ) * (lambertF₁Coeff (N + 1) : ℂ)) * z ^ N
  let u : ℕ → ℝ := fun N ↦ ((N + 1 : ℕ) : ℝ) ^ 2 * r ^ N
  have hu : Summable u := by
    have hs := summable_pow_mul_geometric_of_norm_lt_one 2 (r := r)
      (by simpa [Real.norm_of_nonneg hr_pos.le] using hr1)
    refine ((hs.comp_injective Nat.succ_injective).mul_left r⁻¹).congr fun N ↦ ?_
    dsimp only [u]
    rw [Function.comp_apply, Nat.succ_eq_add_one, pow_succ' r N, mul_left_comm,
      inv_mul_cancel_left₀ hr_pos.ne']
  have hg : ∀ N z, z ∈ t → HasDerivAt (g N) (g' N z) z := fun N z _ ↦ by
    dsimp only [g, g']
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (hasDerivAt_pow (N + 1) z).const_mul (lambertF₁Coeff (N + 1) : ℂ)
  have hg' : ∀ N z, z ∈ t → ‖g' N z‖ ≤ u N := fun N z hz ↦ by
    have hzr : ‖z‖ < r := by simpa [t, Metric.mem_ball, dist_zero_right] using hz
    dsimp only [g', u]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_intCast]
    have habs : |(lambertF₁Coeff (N + 1) : ℝ)| ≤ (N + 1 : ℕ) := by
      exact_mod_cast abs_lambertF₁Coeff_le (N + 1)
    have hpow : ‖z‖ ^ N ≤ r ^ N := pow_le_pow_left₀ (norm_nonneg z) hzr.le N
    calc ((N + 1 : ℕ) : ℝ) * |(lambertF₁Coeff (N + 1) : ℝ)| * ‖z‖ ^ N
        ≤ ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * r ^ N := by gcongr
      _ = ((N + 1 : ℕ) : ℝ) ^ 2 * r ^ N := by ring
  have hg0 : Summable fun N ↦ g N 0 := by simp [g]
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu ht h't hg hg' h0_mem hg0 hq_mem
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [ht.mem_nhds hq_mem] with z hz
  have hzr : ‖z‖ < r := by simpa [t, Metric.mem_ball, dist_zero_right] using hz
  exact lambertF₁_eq_tsum (hzr.trans hr1)

/-- Repaired Euler-derivative expansion $q \frac{d}{dq} F_1(q) =
\sum_{N=1}^{\infty} N\,\mathrm{lambertF}_1\mathrm{Coeff}(N)\, q^N$ for $\lVert q \rVert < 1$. -/
theorem mul_deriv_lambertF₁_eq_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    q * deriv lambertF₁ q =
      ∑' N : ℕ, (((N + 1 : ℕ) : ℂ) * (lambertF₁Coeff (N + 1) : ℂ)) * q ^ (N + 1) := by
  have hs : Summable fun N : ℕ ↦
      (((N + 1 : ℕ) : ℂ) * (lambertF₁Coeff (N + 1) : ℂ)) * q ^ N :=
    (summable_norm_lambertF1Deriv hq).of_norm
  rw [(hasDerivAt_lambertF₁ hq).deriv, ← hs.tsum_mul_left]
  refine tsum_congr fun N ↦ ?_
  rw [pow_succ', mul_left_comm]

/-- Odd-index Euler-derivative expansion $q \frac{d}{dq} F_1(q) =
\sum_{k=0}^{\infty} (2k+1)\,\mathrm{printedF}_1\mathrm{Coeff}(2k+1)\, q^{2k+1}$ for
$\lVert q \rVert < 1$. -/
theorem mul_deriv_lambertF₁_eq_tsum_odd {q : ℂ} (hq : ‖q‖ < 1) :
    q * deriv lambertF₁ q =
      ∑' k : ℕ, (((2 * k + 1 : ℕ) : ℂ) * (printedF₁Coeff (2 * k + 1) : ℂ)) * q ^ (2 * k + 1) := by
  rw [mul_deriv_lambertF₁_eq_tsum hq]
  have hemb : Function.Injective (fun k : ℕ ↦ 2 * k) := fun k₁ k₂ (h : 2 * k₁ = 2 * k₂) ↦ by omega
  rw [← hemb.tsum_eq (f := fun N : ℕ ↦
      (((N + 1 : ℕ) : ℂ) * (lambertF₁Coeff (N + 1) : ℂ)) * q ^ (N + 1)) ?_]
  · refine tsum_congr fun k ↦ ?_
    rw [lambertF₁Coeff_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl⟩ h]
  · intro N hn
    rw [Function.mem_support] at hn
    have hodd : Odd (N + 1) := by
      by_contra hnot
      exact hn (by simp [lambertF₁Coeff_def, hnot])
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, show (fun k : ℕ ↦ 2 * k) k = N by dsimp only; omega⟩

/-- Printed Fourier series $\sum_{N=1}^{\infty} a(N) q^N$ with
$a(N) = \mathrm{printedF}_1\mathrm{Coeff}(N)$. -/
noncomputable def printedF₁Series (q : ℂ) : ℂ :=
  ∑' N : ℕ, (printedF₁Coeff (N + 1) : ℂ) * q ^ (N + 1)

/-- Defining formula for `printedF₁Series`. -/
theorem printedF₁Series_def (q : ℂ) :
    printedF₁Series q = ∑' N : ℕ, (printedF₁Coeff (N + 1) : ℂ) * q ^ (N + 1) := by rfl

/-- Evaluation `printedF₁Series 0 = 0`. -/
@[simp] theorem printedF₁Series_zero : printedF₁Series 0 = 0 := by
  simp [printedF₁Series_def]

/-- Printed Euler-derivative series $\sum_{N=1}^{\infty} N a(N) q^N$ with
$a(N) = \mathrm{printedF}_1\mathrm{Coeff}(N)$. -/
noncomputable def printedF₁DerivSeries (q : ℂ) : ℂ :=
  ∑' N : ℕ, (((N + 1 : ℕ) : ℂ) * (printedF₁Coeff (N + 1) : ℂ)) * q ^ (N + 1)

/-- Defining formula for `printedF₁DerivSeries`. -/
theorem printedF₁DerivSeries_def (q : ℂ) :
    printedF₁DerivSeries q =
      ∑' N : ℕ, (((N + 1 : ℕ) : ℂ) * (printedF₁Coeff (N + 1) : ℂ)) * q ^ (N + 1) := by rfl

/-- Evaluation `printedF₁DerivSeries 0 = 0`. -/
@[simp] theorem printedF₁DerivSeries_zero : printedF₁DerivSeries 0 = 0 := by
  simp [printedF₁DerivSeries_def]

private lemma summable_printedF1Series {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun N : ℕ ↦ (printedF₁Coeff (N + 1) : ℂ) * q ^ (N + 1) := by
  have hgeom : Summable fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * ‖q‖ ^ (N + 1) := by
    have hs := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖q‖) (by simpa using hq)
    refine (hs.comp_injective Nat.succ_injective).congr fun N ↦ ?_
    simp [pow_one]
  refine Summable.of_norm_bounded hgeom fun N ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_intCast]
  have habs : |(printedF₁Coeff (N + 1) : ℝ)| ≤ (N + 1 : ℕ) := by
    exact_mod_cast abs_printedF₁Coeff_le (N + 1)
  gcongr

private lemma summable_printedF1DerivSeries {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun N : ℕ ↦ (((N + 1 : ℕ) : ℂ) * (printedF₁Coeff (N + 1) : ℂ)) * q ^ (N + 1) := by
  have hgeom : Summable fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ 2 * ‖q‖ ^ (N + 1) := by
    have hs := summable_pow_mul_geometric_of_norm_lt_one 2 (r := ‖q‖) (by simpa using hq)
    exact hs.comp_injective Nat.succ_injective
  refine Summable.of_norm_bounded hgeom fun N ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_intCast]
  have habs : |(printedF₁Coeff (N + 1) : ℝ)| ≤ (N + 1 : ℕ) := by
    exact_mod_cast abs_printedF₁Coeff_le (N + 1)
  calc ((N + 1 : ℕ) : ℝ) * |(printedF₁Coeff (N + 1) : ℝ)| * ‖q‖ ^ (N + 1)
      ≤ ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * ‖q‖ ^ (N + 1) := by gcongr
    _ = ((N + 1 : ℕ) : ℝ) ^ 2 * ‖q‖ ^ (N + 1) := by ring

/-- Exact discrepancy relation for the printed Fourier series:
`printedF₁Series q = lambertF₁ q + printedF₁Series (q ^ 2)` for $\lVert q \rVert < 1$. -/
theorem printedF₁Series_eq_add_sq {q : ℂ} (hq : ‖q‖ < 1) :
    printedF₁Series q = lambertF₁ q + printedF₁Series (q ^ 2) := by
  have hs := summable_printedF1Series hq
  have hs_even : Summable fun k : ℕ ↦ (printedF₁Coeff (2 * k + 1) : ℂ) * q ^ (2 * k + 1) :=
    (hs.comp_injective (fun k₁ k₂ (h : 2 * k₁ = 2 * k₂) ↦ by omega)).congr fun k ↦ rfl
  have hs_odd : Summable fun k : ℕ ↦ (printedF₁Coeff (k + 1) : ℂ) * (q ^ 2) ^ (k + 1) :=
    summable_printedF1Series (norm_pow_lt_one_pos' hq (by norm_num))
  have hsplit : printedF₁Series q =
      ∑' k : ℕ, ((printedF₁Coeff (2 * k + 1) : ℂ) * q ^ (2 * k + 1) +
        (printedF₁Coeff (k + 1) : ℂ) * (q ^ 2) ^ (k + 1)) := by
    rw [printedF₁Series_def,
      ((Nat.divModEquiv 2).symm.hasSum_iff.mpr hs.hasSum).sum_fiberwise_of_fintype.tsum_eq.symm]
    refine tsum_congr fun k ↦ ?_
    simp only [Fin.sum_univ_two, Function.comp_apply, Nat.divModEquiv_symm_apply]
    change (printedF₁Coeff (k * 2 + 0 + 1) : ℂ) * q ^ (k * 2 + 0 + 1) +
        (printedF₁Coeff (k * 2 + 1 + 1) : ℂ) * q ^ (k * 2 + 1 + 1) = _
    rw [add_zero, show k * 2 + 1 = 2 * k + 1 by ring,
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
      printedF₁Coeff_two_mul, pow_mul q 2 (k + 1)]
  rw [hsplit, hs_even.tsum_add hs_odd, ← lambertF₁_eq_tsum_odd hq, ← printedF₁Series_def]

/-- Exact discrepancy relation for the printed Euler-derivative series:
`printedF₁DerivSeries q = q * deriv lambertF₁ q + 2 * printedF₁DerivSeries (q ^ 2)` for
$\lVert q \rVert < 1$. -/
theorem printedF₁DerivSeries_eq_add_sq {q : ℂ} (hq : ‖q‖ < 1) :
    printedF₁DerivSeries q = q * deriv lambertF₁ q + 2 * printedF₁DerivSeries (q ^ 2) := by
  have hs := summable_printedF1DerivSeries hq
  have hs_even : Summable fun k : ℕ ↦
      (((2 * k + 1 : ℕ) : ℂ) * (printedF₁Coeff (2 * k + 1) : ℂ)) * q ^ (2 * k + 1) :=
    (hs.comp_injective (fun k₁ k₂ (h : 2 * k₁ = 2 * k₂) ↦ by omega)).congr fun k ↦ rfl
  have hs_odd : Summable fun k : ℕ ↦
      (((k + 1 : ℕ) : ℂ) * (printedF₁Coeff (k + 1) : ℂ)) * (q ^ 2) ^ (k + 1) :=
    summable_printedF1DerivSeries (norm_pow_lt_one_pos' hq (by norm_num))
  have hsplit : printedF₁DerivSeries q =
      ∑' k : ℕ, ((((2 * k + 1 : ℕ) : ℂ) * (printedF₁Coeff (2 * k + 1) : ℂ)) * q ^ (2 * k + 1) +
        2 * ((((k + 1 : ℕ) : ℂ) * (printedF₁Coeff (k + 1) : ℂ)) * (q ^ 2) ^ (k + 1))) := by
    rw [printedF₁DerivSeries_def,
      ((Nat.divModEquiv 2).symm.hasSum_iff.mpr hs.hasSum).sum_fiberwise_of_fintype.tsum_eq.symm]
    refine tsum_congr fun k ↦ ?_
    simp only [Fin.sum_univ_two, Function.comp_apply, Nat.divModEquiv_symm_apply]
    change (((k * 2 + 0 + 1 : ℕ) : ℂ) * (printedF₁Coeff (k * 2 + 0 + 1) : ℂ)) *
          q ^ (k * 2 + 0 + 1) +
        (((k * 2 + 1 + 1 : ℕ) : ℂ) * (printedF₁Coeff (k * 2 + 1 + 1) : ℂ)) *
          q ^ (k * 2 + 1 + 1) = _
    rw [add_zero, show k * 2 + 1 = 2 * k + 1 by ring,
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
      printedF₁Coeff_two_mul, pow_mul q 2 (k + 1)]
    push_cast; ring
  rw [hsplit, hs_even.tsum_add (hs_odd.mul_left 2), hs_odd.tsum_mul_left,
    ← mul_deriv_lambertF₁_eq_tsum_odd hq, ← printedF₁DerivSeries_def]

private lemma printed_tail_bound (f : ℕ → ℂ) (hf : Summable f) (hf0 : f 0 = 1 / 16)
    (hbound : ∀ N : ℕ, ‖f (N + 1)‖ ≤ ((N + 2 : ℕ) : ℝ) ^ 2 * (1 / 16 : ℝ) ^ (N + 2)) :
    ∑' N : ℕ, f N ≠ 0 := by
  have hdom : Summable fun N : ℕ ↦ 2 * (1 / 8 : ℝ) ^ (N + 2) :=
    ((summable_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (2 * (1 / 8 : ℝ) ^ 2)).congr fun N ↦ by ring
  have hs_norm : Summable fun N : ℕ ↦ ‖f (N + 1)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hdom
    calc ‖f (N + 1)‖ ≤ ((N + 2 : ℕ) : ℝ) ^ 2 * (1 / 16 : ℝ) ^ (N + 2) := hbound N
      _ ≤ (2 * (2 : ℝ) ^ (N + 2)) * (1 / 16 : ℝ) ^ (N + 2) := by
          gcongr
          exact_mod_cast nat_sq_le_two_mul_two_pow (N + 2)
      _ = 2 * (1 / 8 : ℝ) ^ (N + 2) := by
          rw [mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 16 : ℝ) = 1 / 8 by norm_num]
  have hgeom_sum : ∑' N : ℕ, 2 * (1 / 8 : ℝ) ^ (N + 2) = 1 / 28 := by
    have hg := tsum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
    have hmul := (summable_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num)
      (by norm_num)).tsum_mul_left (2 * (1 / 8 : ℝ) ^ 2)
    rw [hg] at hmul
    convert hmul using 1
    · refine tsum_congr fun N ↦ by ring
    · norm_num
  have htail_lt : ‖∑' N : ℕ, f (N + 1)‖ < 1 / 16 := by
    calc ‖∑' N : ℕ, f (N + 1)‖
        ≤ ∑' N : ℕ, ‖f (N + 1)‖ := norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' N : ℕ, 2 * (1 / 8 : ℝ) ^ (N + 2) := by
          refine hs_norm.tsum_le_tsum (fun N ↦ ?_) hdom
          calc ‖f (N + 1)‖ ≤ ((N + 2 : ℕ) : ℝ) ^ 2 * (1 / 16 : ℝ) ^ (N + 2) := hbound N
            _ ≤ (2 * (2 : ℝ) ^ (N + 2)) * (1 / 16 : ℝ) ^ (N + 2) := by
                gcongr
                exact_mod_cast nat_sq_le_two_mul_two_pow (N + 2)
            _ = 2 * (1 / 8 : ℝ) ^ (N + 2) := by
                rw [mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 16 : ℝ) = 1 / 8 by norm_num]
      _ = 1 / 28 := hgeom_sum
      _ < 1 / 16 := by norm_num
  rw [hf.tsum_eq_zero_add, hf0]
  intro hzero
  have hneg : ∑' N : ℕ, f (N + 1) = -(1 / 16 : ℂ) := by linear_combination hzero
  rw [hneg, norm_neg] at htail_lt
  norm_num at htail_lt

private lemma lambertF1_quarter_ne_zero : lambertF₁ (1 / 4) ≠ 0 := by
  let g : ℕ → ℝ := fun k ↦
    ((1 / 4 : ℝ) ^ (2 * k + 1) + (1 / 4 : ℝ) ^ (3 * (2 * k + 1)) -
      (1 / 4 : ℝ) ^ (5 * (2 * k + 1)) - (1 / 4 : ℝ) ^ (7 * (2 * k + 1))) /
        (1 - (1 / 4 : ℝ) ^ (8 * (2 * k + 1)))
  have hg_eq (k : ℕ) : g k =
      (1 / 4 : ℝ) ^ (2 * k + 1) * (1 + (1 / 4 : ℝ) ^ (2 * (2 * k + 1))) /
        (1 + (1 / 4 : ℝ) ^ (4 * (2 * k + 1))) := by
    dsimp only [g]
    have hden1 : 1 - (1 / 4 : ℝ) ^ (8 * (2 * k + 1)) ≠ 0 :=
      sub_ne_zero.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)).ne'
    have hden2 : 1 + (1 / 4 : ℝ) ^ (4 * (2 * k + 1)) ≠ 0 := by positivity
    rw [show 3 * (2 * k + 1) = (2 * k + 1) * 3 by ring,
      show 5 * (2 * k + 1) = (2 * k + 1) * 5 by ring,
      show 7 * (2 * k + 1) = (2 * k + 1) * 7 by ring,
      show 8 * (2 * k + 1) = (2 * k + 1) * 8 by ring,
      show 2 * (2 * k + 1) = (2 * k + 1) * 2 by ring,
      show 4 * (2 * k + 1) = (2 * k + 1) * 4 by ring] at *
    simp only [pow_mul] at hden1 hden2 ⊢
    field_simp [hden1, hden2]
    ring
  have hg_pos (k : ℕ) : 0 < g k := by
    rw [hg_eq]
    positivity
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le (fun k ↦ (hg_pos k).le) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left 2)
    rw [hg_eq]
    have hx2 : (1 / 4 : ℝ) ^ (2 * (2 * k + 1)) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hxpow : (1 / 4 : ℝ) ^ (2 * k + 1) ≤ (1 / 4 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hden : 1 ≤ 1 + (1 / 4 : ℝ) ^ (4 * (2 * k + 1)) := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (4 * (2 * k + 1))]
    calc (1 / 4 : ℝ) ^ (2 * k + 1) * (1 + (1 / 4 : ℝ) ^ (2 * (2 * k + 1))) /
          (1 + (1 / 4 : ℝ) ^ (4 * (2 * k + 1)))
        ≤ (1 / 4 : ℝ) ^ (2 * k + 1) * (1 + 1) / 1 := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) zero_lt_one hden
      _ = 2 * (1 / 4 : ℝ) ^ (2 * k + 1) := by ring
      _ ≤ 2 * (1 / 4 : ℝ) ^ k := by gcongr
  have hre_pos : 0 < ∑' k : ℕ, g k :=
    (hg_pos 0).trans_le (hg_sum.le_tsum 0 fun k _ ↦ (hg_pos k).le)
  have hcast : lambertF₁ (1 / 4) = ((∑' k : ℕ, g k : ℝ) : ℂ) := by
    rw [lambertF₁_def, Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    dsimp only [g]
    push_cast
    ring
  rw [hcast]
  exact Complex.ofReal_ne_zero.mpr hre_pos.ne'

private lemma quarter_mul_deriv_lambertF1_ne_zero :
    (1 / 4 : ℂ) * deriv lambertF₁ (1 / 4) ≠ 0 := by
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  rw [mul_deriv_lambertF₁_eq_tsum hq]
  let f : ℕ → ℂ := fun N ↦
    (((N + 1 : ℕ) : ℂ) * (lambertF₁Coeff (N + 1) : ℂ)) * (1 / 4 : ℂ) ^ (N + 1)
  have hf_sum : Summable f := by
    have hs := summable_norm_lambertF1Deriv hq
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hs).of_norm
    dsimp only [f]
    rw [norm_mul, norm_pow (1 / 4 : ℂ) (N + 1), pow_succ ‖(1 / 4 : ℂ)‖ N, ← mul_assoc,
      ← norm_pow (1 / 4 : ℂ) N, ← norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (show ‖(1 / 4 : ℂ)‖ ≤ 1 by norm_num)
  have hs1 : Summable fun N : ℕ ↦ f (N + 1) := hf_sum.comp_injective Nat.succ_injective
  have hf0 : f 0 = 1 / 4 := by dsimp only [f]; norm_num
  have hf1 : f 1 = 0 := by dsimp only [f]; simp [lambertF₁Coeff_def]
  have hdecomp : ∑' N : ℕ, f N = 1 / 4 + ∑' N : ℕ, f (N + 2) := by
    rw [hf_sum.tsum_eq_zero_add, hs1.tsum_eq_zero_add, hf0, hf1, zero_add]
  have hfull : Summable fun m : ℕ ↦ (m : ℝ) ^ 2 * (1 / 4 : ℝ) ^ m := by
    simpa [Real.norm_of_nonneg] using
      summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 / 4 : ℝ)) (by norm_num)
  have htail1 : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (m + 1) :=
    (hfull.comp_injective Nat.succ_injective).congr fun m ↦ rfl
  have htail2 : Summable fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (m + 2) :=
    (htail1.comp_injective Nat.succ_injective).congr fun m ↦ rfl
  have htail3 : Summable fun m : ℕ ↦ ((m + 3 : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (m + 3) :=
    (htail2.comp_injective Nat.succ_injective).congr fun m ↦ rfl
  have htail_val : ∑' m : ℕ, ((m + 3 : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (m + 3) = 13 / 54 := by
    have hsum := tsum_sq_mul_geometric_of_norm_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
    rw [hfull.tsum_eq_zero_add, htail1.tsum_eq_zero_add, htail2.tsum_eq_zero_add] at hsum
    have h0 : ((0 : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 0 = 0 := by norm_num
    have h1 : ((0 + 1 : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (0 + 1) = 1 / 4 := by norm_num
    have h2 : ((0 + 2 : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (0 + 2) = 1 / 4 := by norm_num
    rw [h0, h1, h2] at hsum
    linarith
  have hbound (N : ℕ) : ‖f (N + 2)‖ ≤ ((N + 3 : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (N + 3) := by
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_intCast,
      show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
    have habs : |(lambertF₁Coeff (N + 3) : ℝ)| ≤ (N + 3 : ℕ) := by
      exact_mod_cast abs_lambertF₁Coeff_le (N + 3)
    calc ((N + 3 : ℕ) : ℝ) * |(lambertF₁Coeff (N + 3) : ℝ)| * (1 / 4 : ℝ) ^ (N + 3)
        ≤ ((N + 3 : ℕ) : ℝ) * ((N + 3 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (N + 3) := by gcongr
      _ = ((N + 3 : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (N + 3) := by ring
  have hs_norm : Summable fun N : ℕ ↦ ‖f (N + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound htail3
  have hlt : ‖∑' N : ℕ, f (N + 2)‖ < 1 / 4 := by
    calc ‖∑' N : ℕ, f (N + 2)‖
        ≤ ∑' N : ℕ, ‖f (N + 2)‖ := norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' N : ℕ, ((N + 3 : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (N + 3) :=
          hs_norm.tsum_le_tsum hbound htail3
      _ = 13 / 54 := htail_val
      _ < 1 / 4 := by norm_num
  change ∑' N : ℕ, f N ≠ 0
  rw [hdecomp]
  intro hzero
  have hneg : ∑' N : ℕ, f (N + 2) = -(1 / 4 : ℂ) := by linear_combination hzero
  rw [hneg, norm_neg] at hlt
  norm_num at hlt

/-- Explicit counterexample at $q = 1 / 4$ to the printed Fourier and Euler-derivative
formulas in Section 4 of `arXiv:2603.29284v2`: `printedF₁Coeff 2 = 1` whereas the true
coefficient `lambertF₁Coeff 2 = 0`, so both `lambertF₁ (1 / 4) ≠ printedF₁Series (1 / 4)` and
`(1 / 4 : ℂ) * deriv lambertF₁ (1 / 4) ≠ printedF₁DerivSeries (1 / 4)`. -/
theorem erratum_F1_fourier_counterexample :
    ‖(1 / 4 : ℂ)‖ < 1 ∧ printedF₁Coeff 2 = 1 ∧ lambertF₁Coeff 2 = 0 ∧
      lambertF₁ (1 / 4) ≠ 0 ∧ lambertF₁ (1 / 4) ≠ printedF₁Series (1 / 4) ∧
      (1 / 4 : ℂ) * deriv lambertF₁ (1 / 4) ≠ printedF₁DerivSeries (1 / 4) := by
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hq16 : ‖(1 / 16 : ℂ)‖ < 1 := by norm_num
  have hser16 : printedF₁Series (1 / 16) ≠ 0 := by
    refine printed_tail_bound _ (summable_printedF1Series hq16) (by norm_num) fun N ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_intCast,
      show ‖(1 / 16 : ℂ)‖ = (1 / 16 : ℝ) by norm_num]
    have habs : |(printedF₁Coeff (N + 2) : ℝ)| ≤ (N + 2 : ℕ) := by
      exact_mod_cast abs_printedF₁Coeff_le (N + 2)
    have h1 : (1 : ℝ) ≤ (N + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ N + 2)
    calc |(printedF₁Coeff (N + 2) : ℝ)| * (1 / 16 : ℝ) ^ (N + 2)
        ≤ ((N + 2 : ℕ) : ℝ) * 1 * (1 / 16 : ℝ) ^ (N + 2) := by rw [mul_one]; gcongr
      _ ≤ ((N + 2 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) * (1 / 16 : ℝ) ^ (N + 2) := by gcongr
      _ = ((N + 2 : ℕ) : ℝ) ^ 2 * (1 / 16 : ℝ) ^ (N + 2) := by ring
  have hdser16 : printedF₁DerivSeries (1 / 16) ≠ 0 := by
    refine printed_tail_bound _ (summable_printedF1DerivSeries hq16) (by norm_num) fun N ↦ ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_intCast,
      show ‖(1 / 16 : ℂ)‖ = (1 / 16 : ℝ) by norm_num]
    have habs : |(printedF₁Coeff (N + 2) : ℝ)| ≤ (N + 2 : ℕ) := by
      exact_mod_cast abs_printedF₁Coeff_le (N + 2)
    calc ((N + 2 : ℕ) : ℝ) * |(printedF₁Coeff (N + 2) : ℝ)| * (1 / 16 : ℝ) ^ (N + 2)
        ≤ ((N + 2 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) * (1 / 16 : ℝ) ^ (N + 2) := by gcongr
      _ = ((N + 2 : ℕ) : ℝ) ^ 2 * (1 / 16 : ℝ) ^ (N + 2) := by ring
  have hrel1 := printedF₁Series_eq_add_sq hq
  have hrel2 := printedF₁DerivSeries_eq_add_sq hq
  rw [show (1 / 4 : ℂ) ^ 2 = 1 / 16 by norm_num] at hrel1 hrel2
  refine ⟨hq, by decide, by decide, lambertF1_quarter_ne_zero, ?_, ?_⟩
  · intro heq
    apply hser16
    linear_combination -hrel1 - heq
  · intro heq
    apply hdser16
    have h2 : (2 : ℂ) * printedF₁DerivSeries (1 / 16) = 0 := by linear_combination -hrel2 - heq
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Non-vacuity witness at $q = 1 / 4$ for the repaired odd-index Fourier and Euler-derivative
expansions of `lambertF₁`. -/
theorem lambertF₁_deriv_witness :
    lambertF₁ (1 / 4) ≠ 0 ∧ (1 / 4 : ℂ) * deriv lambertF₁ (1 / 4) ≠ 0 ∧
      lambertF₁ (1 / 4) = ∑' k : ℕ, (printedF₁Coeff (2 * k + 1) : ℂ) * (1 / 4 : ℂ) ^ (2 * k + 1) ∧
      (1 / 4 : ℂ) * deriv lambertF₁ (1 / 4) =
        ∑' k : ℕ, (((2 * k + 1 : ℕ) : ℂ) * (printedF₁Coeff (2 * k + 1) : ℂ)) *
          (1 / 4 : ℂ) ^ (2 * k + 1) :=
  ⟨lambertF1_quarter_ne_zero, quarter_mul_deriv_lambertF1_ne_zero,
    lambertF₁_eq_tsum_odd (by norm_num), mul_deriv_lambertF₁_eq_tsum_odd (by norm_num)⟩

end DerivativeAndErratum

end Papers.arxiv_2603_29284
