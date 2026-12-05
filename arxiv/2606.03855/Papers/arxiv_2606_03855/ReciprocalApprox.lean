module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, Annie Cuyt,
   "Approximation by short exponential sums with geometric error decay based on Gauss
   quadrature", arXiv:2606.03855 (v2), https://arxiv.org/abs/2606.03855. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03855.LaguerreBounds

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Short Exponential Sum Approximation of `1 / (x + a)` on `[0, ∞)`

Formalizes Sections 2.1 and 2.2 of `arXiv:2606.03855v2`, developing Gauss–Laguerre exponential
sum approximations for `f_1(x) = 1 / (x + a)` with geometric error decay `ρ^(-2N)`:

1. **Gauss–Laguerre exponential sum & quadrature remainder** (Section 2.1.1):
   `laguerreExpSum N a b x` and its remainder identity `1 / (x + a) - laguerreExpSum N a b x =
   gaussLaguerreRemainder N (tildeG a b x)`.
2. **Peano–Stirling remainder bound** (Eq. (2.5) `\label{err0}`):
   `abs_gaussLaguerreRemainder_tildeG_le_peano`, `abs_gaussLaguerreRemainder_tildeG_le_stirling`,
   and the interval geometric decay bound `abs_gaussLaguerreRemainder_tildeG_le_geom_stirling`.
3. **Exact Laguerre series remainder & sharp geometric bound** (Theorem 2.1 `\label{theoer}`,
   Eqs. (2.6)–(2.7) `\label{errorexact}`):
   `gaussLaguerreRemainder_tildeG_eq_tsum` and `abs_gaussLaguerreRemainder_tildeG_le`.
4. **Truncated precomputed remainder bound** (Remark 2.2 `\label{rem1}`, Eq. (2.8) `\label{imp}`):
   `abs_gaussLaguerreRemainder_tildeG_le_truncated` and strict variant
   `abs_gaussLaguerreRemainder_tildeG_lt_truncated`.
5. **Consecutive-interval exponential sum approximation** (Section 2.1.2, Theorem 2.4
   `\label{theo2b}`, Eq. (2.9) `\label{approx2}`, and Remark 2.5 Eq. (2.10) `\label{approx1}`):
   `laguerreScaleParam`, `laguerreGridNode`, `laguerreIntervalExpSum`,
   `abs_one_div_add_sub_laguerreIntervalExpSum_le`, `stirlingScaleParam`,
   `abs_one_div_add_sub_stirlingExpSum_le`, and `stirling_step_lt_laguerreGridNode_step`.
6. **Coordinate transformation & interval-independent relative error** (Theorem 2.6
   `\label{theotrans}`, Eq. (2.11) `\label{relerr1}`):
   `laguerreIntervalExpSum_eq_scaled`, `abs_one_div_add_sub_laguerreIntervalExpSum_scaled_le`,
   `relError_one_div_add_eq_scaled`, and `abs_relError_one_div_add_le`.
7. **General base-interval rescaling principle** (Remark 2.7):
   `rescaled_expSum_approx_of_base`, `rescaled_expSum_approx_of_base_lt`.

## Main declarations

* `Papers.arxiv_2606_03855.laguerreExpSum`,
  `Papers.arxiv_2606_03855.one_div_add_sub_laguerreExpSum_eq_remainder`:
  Gauss–Laguerre exponential sum and quadrature remainder identity.
* `Papers.arxiv_2606_03855.abs_gaussLaguerreRemainder_tildeG_le_stirling`,
  `Papers.arxiv_2606_03855.abs_gaussLaguerreRemainder_tildeG_le_geom_stirling`:
  Peano–Stirling remainder bounds (Eq. (2.5)).
* `Papers.arxiv_2606_03855.gaussLaguerreRemainder_tildeG_eq_tsum`,
  `Papers.arxiv_2606_03855.laguerreRemainderConst`,
  `Papers.arxiv_2606_03855.abs_gaussLaguerreRemainder_tildeG_le`:
  Theorem 2.1 exact Laguerre series expansion and sharp remainder estimate.
* `Papers.arxiv_2606_03855.abs_gaussLaguerreRemainder_tildeG_le_truncated`:
  Remark 2.2 truncated series remainder bound (Eq. (2.8)).
* `Papers.arxiv_2606_03855.laguerreScaleParam`,
  `Papers.arxiv_2606_03855.laguerreGridNode`,
  `Papers.arxiv_2606_03855.laguerreIntervalExpSum`,
  `Papers.arxiv_2606_03855.abs_one_div_add_sub_laguerreIntervalExpSum_le`:
  Theorem 2.4 piecewise exponential sum approximation on `[b_j, b_{j+1}]`.
* `Papers.arxiv_2606_03855.laguerreIntervalExpSum_eq_scaled`,
  `Papers.arxiv_2606_03855.relError_one_div_add_eq_scaled`,
  `Papers.arxiv_2606_03855.abs_relError_one_div_add_le`:
  Theorem 2.6 normalized coordinate parameterization and interval-invariant relative error.
* `Papers.arxiv_2606_03855.rescaled_expSum_approx_of_base`,
  `Papers.arxiv_2606_03855.rescaled_expSum_approx_of_base_lt`:
  Remark 2.7 rescaling of arbitrary base-interval exponential sum approximations.

## Source correspondence (`arXiv:2606.03855v2`, `Exponential_quadrature_revisedb.tex`)

* Section 2.1–2.2, lines 279–614: Eqs. (2.5)–(2.11), Theorem 2.1,
  Remark 2.2, Theorem 2.4, Remark 2.5,
  Theorem 2.6, and Remark 2.7.

## Formalization notes

* In `arXiv:2606.03855v2` Eq. (2.5) (`\label{err0}`, lines 317–323), the strict inequality
  `< (√(π(N + 1/2)) / (4^N ab)) ((x + a)/(ab) - 1)^{2N}` requires `x > a(b - 1)` so that
  `((x + a)/(ab) - 1)^{2N} > 0` (at the endpoint `x = a(b - 1)` both sides equal `0`); substituting
  `(x + a)/(ab) - 1 ≤ 2/ρ` cancels `4^N` to give `< (√(π(N + 1/2)) / (ab)) ρ^{-2N}`, matching
  Eq. (2.10).
* In Eq. (2.8) (`\label{imp}`, lines 406–411), strict inequality `<` requires `x ≠ a(b - 1)` (at
  `x = a(b - 1)`, `1 - ab/(x + a) = 0` and both sides vanish).
-/

public section

noncomputable section

open Finset Filter MeasureTheory Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2606_03855

/-! ### Gauss–Laguerre Exponential Sum and Peano–Stirling Remainder Bound (Eq. (2.5)) -/

/-- The `N`-term Gauss–Laguerre exponential sum approximating `1 / (x + a)` with scale `b`:
`∑ k : Fin N, (w_{N,k}^{(L)} / (a * b)) * exp (-t_{N,k}^{(L)} * ((x + a) / (a * b) - 1))`. -/
@[expose] def laguerreExpSum (N : ℕ) (a b x : ℝ) : ℝ :=
  ∑ k : Fin N,
    (laguerreWeight N k / (a * b)) *
      Real.exp (-laguerreNode N k * ((x + a) / (a * b) - 1))

/-- Definitional expansion of `laguerreExpSum`. -/
theorem laguerreExpSum_def (N : ℕ) (a b x : ℝ) :
    laguerreExpSum N a b x =
      ∑ k : Fin N,
        (laguerreWeight N k / (a * b)) *
          Real.exp (-laguerreNode N k * ((x + a) / (a * b) - 1)) :=
  rfl

/-- Separation of `laguerreExpSum` into `x`-independent weights and `x`-dependent exponentials. -/
theorem laguerreExpSum_eq_sum_exp (N : ℕ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (x : ℝ) :
    laguerreExpSum N a b x =
      ∑ k : Fin N,
        (laguerreWeight N k / (a * b) *
          Real.exp (laguerreNode N k * (b - 1) / b)) *
          Real.exp (-laguerreNode N k * x / (a * b)) := by
  rw [laguerreExpSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp [ha, hb]
  ring

private lemma tildeG_eq (a b x s : ℝ) :
    tildeG a b x s = (1 / (a * b)) * Real.exp (-s * ((x + a) / (a * b) - 1)) :=
  rfl

/-- **Quadrature remainder identity for `1 / (x + a)`** (Section 2.1.1):
for `0 < a`, `0 < b`, and `0 < x + a`,
`1 / (x + a) - laguerreExpSum N a b x = gaussLaguerreRemainder N (tildeG a b x)`. -/
theorem one_div_add_sub_laguerreExpSum_eq_remainder (N : ℕ) {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hxa : 0 < x + a) :
    1 / (x + a) - laguerreExpSum N a b x = gaussLaguerreRemainder N (tildeG a b x) := by
  rw [gaussLaguerreRemainder_def, laguerreExpSum_def, one_div_add_eq_integral_tildeG ha hb hxa]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tildeG_eq]
  ring

private lemma iteratedDeriv_tildeG (a b x : ℝ) (m : ℕ) (s : ℝ) :
    iteratedDeriv m (tildeG a b x) s =
      (-((x + a) / (a * b) - 1)) ^ m * tildeG a b x s := by
  induction m generalizing s with
  | zero => simp [tildeG_eq]
  | succ m ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hd : HasDerivAt (fun u : ℝ ↦ (-((x + a) / (a * b) - 1)) ^ m * tildeG a b x u)
        ((-((x + a) / (a * b) - 1)) ^ m *
          ((1 / (a * b)) * (Real.exp (-s * ((x + a) / (a * b) - 1)) *
            (-((x + a) / (a * b) - 1))))) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -u * ((x + a) / (a * b) - 1))
          (-((x + a) / (a * b) - 1)) s := by
        simpa using ((hasDerivAt_id' s).neg.mul_const ((x + a) / (a * b) - 1))
      simp_rw [tildeG_eq]
      exact ((hlin.exp).const_mul (1 / (a * b))).const_mul _
    rw [hd.deriv, pow_succ, tildeG_eq]
    ring

private lemma integrableOn_tildeG_mul_exp_neg {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hxa : 0 < x + a) :
    IntegrableOn (fun s : ℝ ↦ tildeG a b x s * Real.exp (-s)) (Set.Ioi 0) := by
  have hab : 0 < a * b := mul_pos ha hb
  refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
    (a := 1) (r := (x + a) / (a * b)) zero_lt_one (div_pos hxa hab)).const_mul
    (1 / (a * b))).congr (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [tildeG_eq, sub_self, Real.rpow_zero, one_mul, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **Peano derivative bound for `tildeG a b x`** (Eq. (2.5) `\label{err0}`, first inequality):
for `1 ≤ N`, `0 < a`, `0 < b`, and `a * (b - 1) ≤ x`,
`|R_N(tildeG a b x)| ≤ ((N!)^2 / (2N)!) * (1 / (ab)) * ((x + a)/(ab) - 1)^{2N}`. -/
theorem abs_gaussLaguerreRemainder_tildeG_le_peano {N : ℕ} (hN : 1 ≤ N) {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : a * (b - 1) ≤ x) :
    |gaussLaguerreRemainder N (tildeG a b x)| ≤
      ((N.factorial : ℝ) ^ 2 / ((2 * N).factorial : ℝ)) *
        (1 / (a * b)) * ((x + a) / (a * b) - 1) ^ (2 * N) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hxa : 0 < x + a := by nlinarith
  have hr_nn : 0 ≤ (x + a) / (a * b) - 1 := by
    rw [sub_nonneg, le_div_iff₀ hab]
    linarith
  have hg : ContDiff ℝ (2 * N) (tildeG a b x) := by
    have hfn : tildeG a b x =
        fun s : ℝ ↦ (1 / (a * b)) * Real.exp (-s * ((x + a) / (a * b) - 1)) := by
      ext s; exact tildeG_eq a b x s
    rw [hfn]
    exact contDiff_const.mul
      (Real.contDiff_exp.comp (contDiff_id.neg.mul contDiff_const))
  refine (abs_gaussLaguerreRemainder_le hN hg.contDiffOn (integrableOn_tildeG_mul_exp_neg ha hb hxa)
    (M := (1 / (a * b)) * ((x + a) / (a * b) - 1) ^ (2 * N)) ?_).trans_eq (by ring)
  intro s hs
  rw [iteratedDeriv_tildeG, tildeG_eq, abs_mul, abs_pow, abs_neg, abs_of_nonneg hr_nn,
    abs_mul, abs_of_pos (one_div_pos.mpr hab), abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (-s * ((x + a) / (a * b) - 1)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  calc ((x + a) / (a * b) - 1) ^ (2 * N) *
          ((1 / (a * b)) * Real.exp (-s * ((x + a) / (a * b) - 1)))
      ≤ ((x + a) / (a * b) - 1) ^ (2 * N) * ((1 / (a * b)) * 1) := by gcongr
    _ = (1 / (a * b)) * ((x + a) / (a * b) - 1) ^ (2 * N) := by ring

/-- **Peano–Stirling remainder bound for `tildeG a b x`** (Eq. (2.5) `\label{err0}`):
for `1 ≤ N`, `0 < a`, `0 < b`, and `a * (b - 1) < x`,
`|R_N(tildeG a b x)| ≤ ((N!)^2 / (2N)!) * (1 / (ab)) * ((x + a)/(ab) - 1)^{2N}
  < (√(π(N + 1/2)) / (4^N ab)) * ((x + a)/(ab) - 1)^{2N}`. -/
theorem abs_gaussLaguerreRemainder_tildeG_le_stirling {N : ℕ} (hN : 1 ≤ N) {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : a * (b - 1) < x) :
    |gaussLaguerreRemainder N (tildeG a b x)| ≤
        ((N.factorial : ℝ) ^ 2 / ((2 * N).factorial : ℝ)) *
          (1 / (a * b)) * ((x + a) / (a * b) - 1) ^ (2 * N) ∧
      ((N.factorial : ℝ) ^ 2 / ((2 * N).factorial : ℝ)) *
          (1 / (a * b)) * ((x + a) / (a * b) - 1) ^ (2 * N) <
        (Real.sqrt (Real.pi * ((N : ℝ) + 1 / 2)) / (4 ^ N * a * b)) *
          ((x + a) / (a * b) - 1) ^ (2 * N) := by
  refine ⟨abs_gaussLaguerreRemainder_tildeG_le_peano hN ha hb hx.le, ?_⟩
  have hab : 0 < a * b := mul_pos ha hb
  have hr_pos : 0 < (x + a) / (a * b) - 1 := by
    rw [sub_pos, lt_div_iff₀ hab]
    linarith
  have hfac_pos : 0 < (1 / (a * b)) * ((x + a) / (a * b) - 1) ^ (2 * N) := by positivity
  have hmul := mul_lt_mul_of_pos_right (factorial_sq_div_two_mul_factorial_lt N) hfac_pos
  rw [mul_assoc]
  refine hmul.trans_eq ?_
  ring

/-- **Geometric Stirling remainder bound on `[a(b - 1), 2ab / ρ + a(b - 1)]`** (Section 2.1.1):
for `1 ≤ N`, `0 < a`, `0 < b`, `1 < ρ`, and `x ∈ [a(b - 1), 2ab / ρ + a(b - 1)]`,
`|R_N(tildeG a b x)| < (√(π(N + 1/2)) / (ab)) * ρ^(-2N)`. -/
theorem abs_gaussLaguerreRemainder_tildeG_le_geom_stirling {N : ℕ} (hN : 1 ≤ N)
    {a b ρ x : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 1 < ρ)
    (hx : x ∈ Set.Icc (a * (b - 1)) (2 * a * b / ρ + a * (b - 1))) :
    |gaussLaguerreRemainder N (tildeG a b x)| <
      (Real.sqrt (Real.pi * ((N : ℝ) + 1 / 2)) / (a * b)) * ρ⁻¹ ^ (2 * N) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
  · have h0 := abs_gaussLaguerreRemainder_tildeG_le_peano hN ha hb le_rfl
    have hpow0 : ((a * (b - 1) + a) / (a * b) - 1) ^ (2 * N) = 0 := by
      have hsub : (a * (b - 1) + a) / (a * b) - 1 = 0 := by
        field_simp [hab.ne']
        ring
      rw [hsub, zero_pow (by positivity)]
    rw [hpow0, mul_zero] at h0
    exact h0.trans_lt (by positivity)
  · have hst := (abs_gaussLaguerreRemainder_tildeG_le_stirling hN ha hb hx_gt).1.trans_lt
      (abs_gaussLaguerreRemainder_tildeG_le_stirling hN ha hb hx_gt).2
    have hr_nn : 0 ≤ (x + a) / (a * b) - 1 := by
      rw [sub_nonneg, le_div_iff₀ hab]
      linarith
    have hr_le : (x + a) / (a * b) - 1 ≤ 2 / ρ := by
      rw [sub_le_iff_le_add, div_le_iff₀ hab]
      have h2 : x ≤ 2 * a * b / ρ + a * (b - 1) := hx.2
      calc x + a ≤ 2 * a * b / ρ + a * (b - 1) + a := by linarith
        _ = (2 / ρ + 1) * (a * b) := by ring
    have hpow_le : ((x + a) / (a * b) - 1) ^ (2 * N) ≤ 4 ^ N * ρ⁻¹ ^ (2 * N) := by
      calc ((x + a) / (a * b) - 1) ^ (2 * N)
          ≤ (2 / ρ) ^ (2 * N) := pow_le_pow_left₀ hr_nn hr_le (2 * N)
        _ = 4 ^ N * ρ⁻¹ ^ (2 * N) := by
            rw [div_eq_mul_inv, mul_pow, pow_mul]
            norm_num
    refine hst.trans_le ?_
    have hpref_nn : 0 ≤ Real.sqrt (Real.pi * ((N : ℝ) + 1 / 2)) / (4 ^ N * a * b) := by
      positivity
    calc (Real.sqrt (Real.pi * ((N : ℝ) + 1 / 2)) / (4 ^ N * a * b)) *
            ((x + a) / (a * b) - 1) ^ (2 * N)
        ≤ (Real.sqrt (Real.pi * ((N : ℝ) + 1 / 2)) / (4 ^ N * a * b)) *
            (4 ^ N * ρ⁻¹ ^ (2 * N)) := mul_le_mul_of_nonneg_left hpow_le hpref_nn
      _ = (Real.sqrt (Real.pi * ((N : ℝ) + 1 / 2)) / (a * b)) * ρ⁻¹ ^ (2 * N) := by
          field_simp [hab.ne']

/-- **Boundary equality witness for Eq. (2.5)** (`Exponential_quadrature_revisedb.tex:317-323`):
at `N = 1, a = 1, b = 2, x = 1`, all standing hypotheses `1 ≤ N`, `0 < a`, `0 < b`, and
`a * (b - 1) ≤ x` of Eq. (2.5) hold, while both strict `<` inequalities fail because
`((x + a) / (a * b) - 1) ^ (2 * N) = 0`. -/
theorem eq_2_5_strict_lt_boundary_witness :
    (1 : ℕ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (1 : ℝ) * ((2 : ℝ) - 1) ≤ 1 ∧
      ¬ (((1 : ℕ).factorial : ℝ) ^ 2 / ((2 * 1 : ℕ).factorial : ℝ) * (1 / ((1 : ℝ) * 2)) *
          (((1 : ℝ) + 1) / ((1 : ℝ) * 2) - 1) ^ (2 * 1) <
        Real.sqrt (Real.pi * ((1 : ℝ) + 1 / 2)) / (4 ^ 1 * (1 * 2)) *
          (((1 : ℝ) + 1) / ((1 : ℝ) * 2) - 1) ^ (2 * 1)) ∧
      ¬ (‖gaussLaguerreRemainder 1 (tildeG 1 2 1)‖ <
        Real.sqrt (Real.pi * ((1 : ℝ) + 1 / 2)) / (4 ^ 1 * (1 * 2)) *
          (((1 : ℝ) + 1) / ((1 : ℝ) * 2) - 1) ^ (2 * 1)) := by
  have hpow : ((((1 : ℝ) + 1) / ((1 : ℝ) * 2) - 1) ^ (2 * 1)) = 0 := by norm_num
  refine ⟨le_rfl, zero_lt_one, by norm_num, by norm_num, ?_, ?_⟩
  · rw [hpow, mul_zero, mul_zero]
    exact lt_irrefl 0
  · rw [hpow, mul_zero]
    exact not_lt.mpr (norm_nonneg _)

/-! ### Exact Laguerre Series Remainder and Sharp Geometric Bound (Theorem 2.1 & Remark 2.2) -/

/-- **Exact Laguerre polynomial series representation of `R_N(tildeG a b x)`**
(Theorem 2.1 `\label{theoer}`, Eq. (2.6) `\label{errorexact}`):
for `1 ≤ N`, `0 < a`, `0 < b`, and `a * (b / 2 - 1) < x`,
`R_N(tildeG a b x) = (-1 / (x + a)) * (1 - ab / (x + a))^{2N} *
  ∑' n, (1 - ab / (x + a))^n * ∑ k : Fin N, w_{N,k}^{(L)} * L_{n + 2N}(t_{N,k}^{(L)})`. -/
theorem gaussLaguerreRemainder_tildeG_eq_tsum {N : ℕ} (hN : 1 ≤ N) {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : a * (b / 2 - 1) < x) :
    gaussLaguerreRemainder N (tildeG a b x) =
      (-1 / (x + a)) * (1 - a * b / (x + a)) ^ (2 * N) *
        ∑' n : ℕ, (1 - a * b / (x + a)) ^ n *
          ∑ k : Fin N, laguerreWeight N k *
            (Polynomial.genLaguerre ℝ 0 (n + 2 * N)).eval (laguerreNode N k) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hxa : 0 < x + a := by linarith
  set z : ℝ := 1 - a * b / (x + a)
  have hz_lt1 : z < 1 := by
    dsimp only [z]
    rw [sub_lt_self_iff]
    exact div_pos hab hxa
  have hz_gt_neg1 : -1 < z := by
    dsimp only [z]
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hxa]
    linarith
  have hz : |z| < 1 := abs_lt.mpr ⟨hz_gt_neg1, hz_lt1⟩
  let gTerm : ℕ → ℝ → ℝ := fun n s ↦
    ((1 / (x + a)) * z ^ n * (Polynomial.genLaguerre ℝ 0 n).eval s) * Real.exp (-s)
  let bound : ℕ → ℝ → ℝ := fun n s ↦
    (1 / (x + a)) * |z| ^ n * Real.exp (-s / 2)
  have hgTerm_int : ∀ n : ℕ, IntegrableOn (gTerm n) (Set.Ioi 0) := by
    intro n
    refine ((Polynomial.integrableOn_poly_mul_laguerreWeight
      (by norm_num : (-1 : ℝ) < 0) (Polynomial.genLaguerre ℝ 0 n)).const_mul
      ((1 / (x + a)) * z ^ n)).congr (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [gTerm]
    simp only [Real.rpow_zero, one_mul]
    ring
  have hexp_half_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s / 2)) (Set.Ioi 0) := by
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      (a := 1) (r := 1 / 2) zero_lt_one (by norm_num)).congr_fun ?_ measurableSet_Ioi
    intro s _
    dsimp only
    rw [sub_self, Real.rpow_zero, one_mul]
    congr 1
    ring
  have h_bound : ∀ n : ℕ, ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖gTerm n s‖ ≤ bound n s := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_pos : (0 : ℝ) < s := hs
    dsimp only [gTerm, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hxa),
      abs_pow, abs_of_pos (Real.exp_pos (-s))]
    have hexp_split : Real.exp (-s) = Real.exp (-s / 2) * Real.exp (-s / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_split]
    have hsz := szego_exp_neg_half_mul_abs_eval_laguerre_le n hs_pos.le
    calc (1 / (x + a)) * |z| ^ n * |(Polynomial.genLaguerre ℝ 0 n).eval s| *
            (Real.exp (-s / 2) * Real.exp (-s / 2))
        = (1 / (x + a)) * |z| ^ n *
            (Real.exp (-s / 2) * |(Polynomial.genLaguerre ℝ 0 n).eval s|) *
            Real.exp (-s / 2) := by ring
      _ ≤ (1 / (x + a)) * |z| ^ n * 1 * Real.exp (-s / 2) := by gcongr
      _ = (1 / (x + a)) * |z| ^ n * Real.exp (-s / 2) := by ring
  have hbound_sum : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))), Summable (fun n ↦ bound n s) := by
    filter_upwards with s
    exact ((summable_geometric_of_abs_lt_one (by rwa [abs_abs])).mul_left
      (1 / (x + a))).mul_right (Real.exp (-s / 2))
  have hbound_int : Integrable (fun s : ℝ ↦ ∑' n : ℕ, bound n s)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine (hexp_half_int.const_mul ((1 / (x + a)) * (1 - |z|)⁻¹)).congr ?_
    filter_upwards with s
    dsimp only [bound]
    rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_abs_lt_one (by rwa [abs_abs])]
  have h_lim : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      HasSum (fun n ↦ gTerm n s) (tildeG a b x s * Real.exp (-s)) := by
    filter_upwards with s
    exact (hasSum_laguerre_tildeG ha hb hx s).mul_right (Real.exp (-s))
  have hint_hasSum : HasSum (fun n : ℕ ↦ ∫ s in Set.Ioi (0 : ℝ), gTerm n s)
      (∫ s in Set.Ioi (0 : ℝ), tildeG a b x s * Real.exp (-s)) :=
    hasSum_integral_of_dominated_convergence bound
      (fun n ↦ (hgTerm_int n).aestronglyMeasurable) h_bound hbound_sum hbound_int h_lim
  let qTerm : ℕ → ℝ := fun n ↦
    ∑ k : Fin N, laguerreWeight N k *
      ((1 / (x + a)) * z ^ n * (Polynomial.genLaguerre ℝ 0 n).eval (laguerreNode N k))
  have hquad_hasSum : HasSum qTerm
      (∑ k : Fin N, laguerreWeight N k * tildeG a b x (laguerreNode N k)) :=
    hasSum_sum fun k (_ : k ∈ Finset.univ) ↦
      (hasSum_laguerre_tildeG ha hb hx (laguerreNode N k)).mul_left (laguerreWeight N k)
  let diffTerm : ℕ → ℝ := fun n ↦ (∫ s in Set.Ioi (0 : ℝ), gTerm n s) - qTerm n
  have hdiff_hasSum : HasSum diffTerm (gaussLaguerreRemainder N (tildeG a b x)) := by
    rw [gaussLaguerreRemainder_def]
    exact hint_hasSum.sub hquad_hasSum
  have hinit_zero : ∀ n ∈ Finset.range (2 * N), diffTerm n = 0 := by
    intro n hn
    rw [Finset.mem_range] at hn
    dsimp only [diffTerm, gTerm, qTerm]
    have hfn : (fun s : ℝ ↦
        ((1 / (x + a)) * z ^ n * (Polynomial.genLaguerre ℝ 0 n).eval s) * Real.exp (-s)) =
        fun s : ℝ ↦ ((1 / (x + a)) * z ^ n) *
          ((Polynomial.genLaguerre ℝ 0 n).eval s * Real.exp (-s)) := by
      ext s; ring
    have hdeg : (Polynomial.genLaguerre ℝ 0 n).natDegree ≤ 2 * N - 1 := by
      rw [Polynomial.natDegree_genLaguerre]
      omega
    rw [hfn, integral_const_mul, integral_poly_mul_exp_neg_eq_sum_laguerreWeight hN hdeg,
      Finset.mul_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hdiff_hasSum' : HasSum diffTerm
      ((gaussLaguerreRemainder N (tildeG a b x) - ∑ n ∈ Finset.range (2 * N), diffTerm n) +
        ∑ n ∈ Finset.range (2 * N), diffTerm n) := by
    simpa only [sub_add_cancel] using hdiff_hasSum
  have hshift := (hasSum_nat_add_iff (2 * N)).mpr hdiff_hasSum'
  rw [Finset.sum_eq_zero hinit_zero, sub_zero] at hshift
  have htail_eq : (fun n : ℕ ↦ diffTerm (n + 2 * N)) =
      fun n : ℕ ↦
        ((-1 / (x + a)) * z ^ (2 * N)) *
          (z ^ n * ∑ k : Fin N, laguerreWeight N k *
            (Polynomial.genLaguerre ℝ 0 (n + 2 * N)).eval (laguerreNode N k)) := by
    ext n
    dsimp only [diffTerm, gTerm, qTerm]
    have hfn : (fun s : ℝ ↦
        ((1 / (x + a)) * z ^ (n + 2 * N) *
          (Polynomial.genLaguerre ℝ 0 (n + 2 * N)).eval s) * Real.exp (-s)) =
        fun s : ℝ ↦ ((1 / (x + a)) * z ^ (n + 2 * N)) *
          ((1 : ℝ[X]).eval s * (Polynomial.genLaguerre ℝ 0 (n + 2 * N)).eval s *
            (s ^ (0 : ℝ) * Real.exp (-s))) := by
      ext s
      simp only [Polynomial.eval_one, Real.rpow_zero, one_mul]
      ring
    have hlt : (1 : ℝ[X]).natDegree < n + 2 * N := by
      simp only [Polynomial.natDegree_one]
      omega
    rw [hfn, integral_const_mul,
      Polynomial.integral_poly_mul_genLaguerre_eq_zero (by norm_num : (-1 : ℝ) < 0) hlt,
      mul_zero, zero_sub, pow_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [htail_eq] at hshift
  rw [← hshift.tsum_eq, tsum_mul_left]

/-- The piecewise constant `c` in Theorem 2.1 Eq. (2.7):
`2 / (a * b)` when `a * (b - 1) ≤ x`, and `2 / (2 * (x + a) - a * b)` otherwise. -/
@[expose] def laguerreRemainderConst (a b x : ℝ) : ℝ :=
  if a * (b - 1) ≤ x then 2 / (a * b) else 2 / (2 * (x + a) - a * b)

/-- Definitional expansion of `laguerreRemainderConst`. -/
theorem laguerreRemainderConst_def (a b x : ℝ) :
    laguerreRemainderConst a b x =
      if a * (b - 1) ≤ x then 2 / (a * b) else 2 / (2 * (x + a) - a * b) :=
  rfl

/-- `laguerreRemainderConst` simplifies to `2 / (a * b)` for `a * (b - 1) ≤ x`. -/
theorem laguerreRemainderConst_of_le {a b x : ℝ} (hx : a * (b - 1) ≤ x) :
    laguerreRemainderConst a b x = 2 / (a * b) :=
  ite_eq_left_iff.mpr (fun h ↦ absurd hx h)

/-- `laguerreRemainderConst` simplifies to `2 / (2 * (x + a) - a * b)` for `x < a * (b - 1)`. -/
theorem laguerreRemainderConst_of_lt {a b x : ℝ} (hx : x < a * (b - 1)) :
    laguerreRemainderConst a b x = 2 / (2 * (x + a) - a * b) :=
  ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx))

/-- Closed-form identity `laguerreRemainderConst a b x = (2 / (x + a)) / (1 - |1 - ab / (x + a)|)`
for `0 < a`, `0 < b`, and `a * (b / 2 - 1) < x`. -/
theorem laguerreRemainderConst_eq_two_div {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : a * (b / 2 - 1) < x) :
    laguerreRemainderConst a b x = (2 / (x + a)) / (1 - |1 - a * b / (x + a)|) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hxa : 0 < x + a := by linarith
  by_cases hle : a * (b - 1) ≤ x
  · rw [laguerreRemainderConst_of_le hle]
    have hz_nn : 0 ≤ 1 - a * b / (x + a) := by
      rw [sub_nonneg, div_le_one hxa]
      linarith
    rw [abs_of_nonneg hz_nn, sub_sub_cancel]
    field_simp [hab.ne', hxa.ne']
  · push Not at hle
    rw [laguerreRemainderConst_of_lt hle]
    have hz_neg : 1 - a * b / (x + a) < 0 := by
      rw [sub_lt_zero, one_lt_div hxa]
      linarith
    rw [abs_of_neg hz_neg]
    have hden' : x * 2 + a * 2 - a * b ≠ 0 := by linarith
    rw [show 2 * (x + a) - a * b = x * 2 + a * 2 - a * b by ring]
    field_simp [hden', hxa.ne']
    congr 1
    ring

private lemma abs_sum_laguerreWeight_mul_eval_lt_two {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    |∑ k : Fin N, laguerreWeight N k *
        (Polynomial.genLaguerre ℝ 0 m).eval (laguerreNode N k)| < 2 := by
  calc |∑ k : Fin N, laguerreWeight N k *
          (Polynomial.genLaguerre ℝ 0 m).eval (laguerreNode N k)|
      ≤ ∑ k : Fin N, |laguerreWeight N k *
          (Polynomial.genLaguerre ℝ 0 m).eval (laguerreNode N k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin N, laguerreWeight N k * Real.exp (laguerreNode N k / 2) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_of_pos (laguerreWeight_pos N k)]
        refine mul_le_mul_of_nonneg_left ?_ (laguerreWeight_pos N k).le
        have hsz := szego_exp_neg_half_mul_abs_eval_laguerre_le m (laguerreNode_pos N k).le
        have hexp : Real.exp (-(laguerreNode N k / 2)) * Real.exp (laguerreNode N k / 2) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc |(Polynomial.genLaguerre ℝ 0 m).eval (laguerreNode N k)|
            = (Real.exp (-laguerreNode N k / 2) *
                |(Polynomial.genLaguerre ℝ 0 m).eval (laguerreNode N k)|) *
                Real.exp (laguerreNode N k / 2) := by
              rw [neg_div, mul_comm (Real.exp _), mul_assoc, hexp, mul_one]
          _ ≤ 1 * Real.exp (laguerreNode N k / 2) := by gcongr
          _ = Real.exp (laguerreNode N k / 2) := one_mul _
    _ < 2 := sum_laguerreWeight_mul_exp_half_lt_two hN

private lemma abs_one_sub_div_lt_one {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : a * (b / 2 - 1) < x) :
    |1 - a * b / (x + a)| < 1 := by
  have hab : 0 < a * b := mul_pos ha hb
  have hxa : 0 < x + a := by linarith
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hxa]
    linarith
  · rw [sub_lt_self_iff]
    exact div_pos hab hxa

/-- **Sharp geometric error bound for `R_N(tildeG a b x)`**
(Theorem 2.1 `\label{theoer}`, Eq. (2.7) `\label{err1}`):
for `1 ≤ N`, `0 < a`, `0 < b`, and `a * (b / 2 - 1) < x`,
`|R_N(tildeG a b x)| ≤ laguerreRemainderConst a b x * (1 - ab / (x + a))^{2N}`. -/
theorem abs_gaussLaguerreRemainder_tildeG_le {N : ℕ} (hN : 1 ≤ N) {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : a * (b / 2 - 1) < x) :
    |gaussLaguerreRemainder N (tildeG a b x)| ≤
      laguerreRemainderConst a b x * (1 - a * b / (x + a)) ^ (2 * N) := by
  have hxa : 0 < x + a := by linarith [mul_pos ha hb]
  set z : ℝ := 1 - a * b / (x + a)
  have hz : |z| < 1 := abs_one_sub_div_lt_one ha hb hx
  let inner : ℕ → ℝ := fun n ↦
    ∑ k : Fin N, laguerreWeight N k *
      (Polynomial.genLaguerre ℝ 0 (n + 2 * N)).eval (laguerreNode N k)
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖z ^ n * inner n‖) := by
    refine ((summable_geometric_of_abs_lt_one (by rwa [abs_abs])).mul_left 2).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (abs_sum_laguerreWeight_mul_eval_lt_two hN (n + 2 * N)).le
      (pow_nonneg (abs_nonneg z) n)
  have htsum_le : |∑' n : ℕ, z ^ n * inner n| ≤ 2 * (1 - |z|)⁻¹ := by
    calc |∑' n : ℕ, z ^ n * inner n|
        = ‖∑' n : ℕ, z ^ n * inner n‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n : ℕ, ‖z ^ n * inner n‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, 2 * |z| ^ n := by
          refine hnorm_sum.tsum_le_tsum (fun n ↦ ?_)
            ((summable_geometric_of_abs_lt_one (by rwa [abs_abs])).mul_left 2)
          rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm 2]
          exact mul_le_mul_of_nonneg_left
            (abs_sum_laguerreWeight_mul_eval_lt_two hN (n + 2 * N)).le
            (pow_nonneg (abs_nonneg z) n)
      _ = 2 * (1 - |z|)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_abs_lt_one (by rwa [abs_abs])]
  have hz2N : z ^ (2 * N) = |z| ^ (2 * N) := by
    rw [pow_mul, pow_mul, sq_abs]
  rw [gaussLaguerreRemainder_tildeG_eq_tsum hN ha hb hx, abs_mul, abs_mul, abs_div, abs_neg,
    abs_one, abs_of_pos hxa, abs_pow, laguerreRemainderConst_eq_two_div ha hb hx]
  calc (1 / (x + a)) * |z| ^ (2 * N) * |∑' n : ℕ, z ^ n * inner n|
      ≤ (1 / (x + a)) * |z| ^ (2 * N) * (2 * (1 - |z|)⁻¹) := by gcongr
    _ = ((2 / (x + a)) / (1 - |z|)) * z ^ (2 * N) := by
        rw [hz2N, div_eq_mul_inv]
        ring

/-- **Strict truncated precomputed remainder bound** (Remark 2.2 Eq. (2.8)) for `x ≠ a * (b - 1)`:
strict inequality holds whenever `1 - ab / (x + a) ≠ 0`. -/
theorem abs_gaussLaguerreRemainder_tildeG_lt_truncated {N : ℕ} (hN : 1 ≤ N) {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : a * (b / 2 - 1) < x) (hne : x ≠ a * (b - 1)) (K : ℕ) :
    |gaussLaguerreRemainder N (tildeG a b x)| <
      laguerreRemainderConst a b x * |1 - a * b / (x + a)| ^ (2 * N + K) +
        (1 / (x + a)) * ∑ n ∈ Finset.range K,
          |1 - a * b / (x + a)| ^ (2 * N + n) *
            |∑ k : Fin N, laguerreWeight N k *
              (Polynomial.genLaguerre ℝ 0 (n + 2 * N)).eval (laguerreNode N k)| := by
  have hxa : 0 < x + a := by linarith [mul_pos ha hb]
  set z : ℝ := 1 - a * b / (x + a)
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hne
    dsimp only [z] at hz0
    have h1 : a * b / (x + a) = 1 := by linarith
    rw [div_eq_one_iff_eq hxa.ne'] at h1
    linarith
  have hz : |z| < 1 := abs_one_sub_div_lt_one ha hb hx
  let inner : ℕ → ℝ := fun n ↦
    ∑ k : Fin N, laguerreWeight N k *
      (Polynomial.genLaguerre ℝ 0 (n + 2 * N)).eval (laguerreNode N k)
  have hsumm : Summable (fun n : ℕ ↦ z ^ n * inner n) := by
    refine Summable.of_norm (((summable_geometric_of_abs_lt_one (by rwa [abs_abs])).mul_left
      (2 : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (abs_sum_laguerreWeight_mul_eval_lt_two hN (n + 2 * N)).le
      (pow_nonneg (abs_nonneg z) n)
  have hsplit : ∑' n : ℕ, z ^ n * inner n =
      (∑ n ∈ Finset.range K, z ^ n * inner n) +
        z ^ K * ∑' m : ℕ, z ^ m * inner (m + K) := by
    rw [← hsumm.sum_add_tsum_nat_add K, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun m ↦ ?_
    rw [pow_add]
    ring
  have hnorm_tail : Summable (fun m : ℕ ↦ ‖z ^ m * inner (m + K)‖) := by
    refine ((summable_geometric_of_abs_lt_one (by rwa [abs_abs])).mul_left 2).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm 2]
    exact mul_le_mul_of_nonneg_left
      (abs_sum_laguerreWeight_mul_eval_lt_two hN (m + K + 2 * N)).le
      (pow_nonneg (abs_nonneg z) m)
  have htail_lt : |∑' m : ℕ, z ^ m * inner (m + K)| < 2 * (1 - |z|)⁻¹ := by
    have h0_lt : ‖z ^ 0 * inner (0 + K)‖ < 2 * |z| ^ 0 := by
      simp only [pow_zero, one_mul, mul_one, Real.norm_eq_abs]
      exact abs_sum_laguerreWeight_mul_eval_lt_two hN (0 + K + 2 * N)
    calc |∑' m : ℕ, z ^ m * inner (m + K)|
        = ‖∑' m : ℕ, z ^ m * inner (m + K)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖z ^ m * inner (m + K)‖ := norm_tsum_le_tsum_norm hnorm_tail
      _ < ∑' m : ℕ, 2 * |z| ^ m := by
          refine Summable.tsum_lt_tsum (i := 0) (fun m ↦ ?_) h0_lt hnorm_tail
            ((summable_geometric_of_abs_lt_one (by rwa [abs_abs])).mul_left 2)
          rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm 2]
          exact mul_le_mul_of_nonneg_left
            (abs_sum_laguerreWeight_mul_eval_lt_two hN (m + K + 2 * N)).le
            (pow_nonneg (abs_nonneg z) m)
      _ = 2 * (1 - |z|)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_abs_lt_one (by rwa [abs_abs])]
  have hzK_pos : 0 < |z| ^ K := pow_pos (abs_pos.mpr hz_ne) K
  have hsum_lt : |∑' n : ℕ, z ^ n * inner n| <
      (∑ n ∈ Finset.range K, |z| ^ n * |inner n|) + |z| ^ K * (2 * (1 - |z|)⁻¹) := by
    rw [hsplit]
    calc |(∑ n ∈ Finset.range K, z ^ n * inner n) + z ^ K * ∑' m : ℕ, z ^ m * inner (m + K)|
        ≤ |∑ n ∈ Finset.range K, z ^ n * inner n| +
            |z ^ K * ∑' m : ℕ, z ^ m * inner (m + K)| := abs_add_le _ _
      _ ≤ (∑ n ∈ Finset.range K, |z| ^ n * |inner n|) +
            |z| ^ K * |∑' m : ℕ, z ^ m * inner (m + K)| := by
          have hfin : |∑ n ∈ Finset.range K, z ^ n * inner n| ≤
              ∑ n ∈ Finset.range K, |z| ^ n * |inner n| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun n _ ↦ by rw [abs_mul, abs_pow])
          rw [abs_mul, abs_pow]
          gcongr
      _ < (∑ n ∈ Finset.range K, |z| ^ n * |inner n|) + |z| ^ K * (2 * (1 - |z|)⁻¹) := by
          gcongr
  have hpref_pos : 0 < (1 / (x + a)) * |z| ^ (2 * N) :=
    mul_pos (one_div_pos.mpr hxa) (pow_pos (abs_pos.mpr hz_ne) (2 * N))
  rw [gaussLaguerreRemainder_tildeG_eq_tsum hN ha hb hx, abs_mul, abs_mul, abs_div, abs_neg,
    abs_one, abs_of_pos hxa, abs_pow, laguerreRemainderConst_eq_two_div ha hb hx]
  calc (1 / (x + a)) * |z| ^ (2 * N) * |∑' n : ℕ, z ^ n * inner n|
      < (1 / (x + a)) * |z| ^ (2 * N) *
          ((∑ n ∈ Finset.range K, |z| ^ n * |inner n|) + |z| ^ K * (2 * (1 - |z|)⁻¹)) :=
        mul_lt_mul_of_pos_left hsum_lt hpref_pos
    _ = ((2 / (x + a)) / (1 - |z|)) * |z| ^ (2 * N + K) +
          (1 / (x + a)) * ∑ n ∈ Finset.range K, |z| ^ (2 * N + n) * |inner n| := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_comm]
        congr 1
        · rw [pow_add |z| (2 * N) K, div_eq_mul_inv]
          ring
        · refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [pow_add |z| (2 * N) n]
          ring

/-- **Truncated precomputed remainder bound**
(Remark 2.2 `\label{rem1}`, Eq. (2.8) `\label{imp}`):
for `1 ≤ N`, `0 < a`, `0 < b`, `a * (b / 2 - 1) < x`, and `K : ℕ`,
`|R_N(tildeG a b x)| ≤ laguerreRemainderConst a b x * |1 - ab / (x + a)|^{2N + K} +
  (1 / (x + a)) * ∑ n ∈ range K, |1 - ab / (x + a)|^{2N + n} *
    |∑ k : Fin N, w_{N,k}^{(L)} * L_{n + 2N}(t_{N,k}^{(L)})|`. -/
theorem abs_gaussLaguerreRemainder_tildeG_le_truncated {N : ℕ} (hN : 1 ≤ N) {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : a * (b / 2 - 1) < x) (K : ℕ) :
    |gaussLaguerreRemainder N (tildeG a b x)| ≤
      laguerreRemainderConst a b x * |1 - a * b / (x + a)| ^ (2 * N + K) +
        (1 / (x + a)) * ∑ n ∈ Finset.range K,
          |1 - a * b / (x + a)| ^ (2 * N + n) *
            |∑ k : Fin N, laguerreWeight N k *
              (Polynomial.genLaguerre ℝ 0 (n + 2 * N)).eval (laguerreNode N k)| := by
  rcases eq_or_ne x (a * (b - 1)) with rfl | hne
  · have hab : 0 < a * b := mul_pos ha hb
    have h0 := abs_gaussLaguerreRemainder_tildeG_le_peano hN ha hb le_rfl
    have hpow0 : ((a * (b - 1) + a) / (a * b) - 1) ^ (2 * N) = 0 := by
      have hsub : (a * (b - 1) + a) / (a * b) - 1 = 0 := by
        field_simp [hab.ne']
        ring
      rw [hsub, zero_pow (by positivity)]
    rw [hpow0, mul_zero] at h0
    have hrem0 : |gaussLaguerreRemainder N (tildeG a b (a * (b - 1)))| = 0 :=
      le_antisymm h0 (abs_nonneg _)
    rw [hrem0]
    have hxa : 0 < a * (b - 1) + a := by linarith
    have hc : 0 ≤ laguerreRemainderConst a b (a * (b - 1)) := by
      rw [laguerreRemainderConst_of_le le_rfl]
      positivity
    positivity
  · exact (abs_gaussLaguerreRemainder_tildeG_lt_truncated hN ha hb hx hne K).le

/-- **Boundary equality witness for Remark 2.2 Eq. (2.8)**
(`Exponential_quadrature_revisedb.tex:406-411`):
for every `K : ℕ`, at `N = 1, a = 1, b = 2, x = 1`, all standing hypotheses `1 ≤ N`, `0 < a`,
`0 < b`, and `a * (b / 2 - 1) < x` of Theorem 2.1 / Remark 2.2 hold, yet strict `<` in Eq. (2.8)
fails because `1 - a * b / (x + a) = 0`. -/
theorem rem_2_2_strict_lt_boundary_witness (K : ℕ) :
    (1 : ℕ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (1 : ℝ) * ((2 : ℝ) / 2 - 1) < 1 ∧
      ¬ (‖gaussLaguerreRemainder 1 (tildeG 1 2 1)‖ <
        laguerreRemainderConst 1 2 1 * |1 - (1 : ℝ) * 2 / (1 + 1)| ^ (2 * 1 + K) +
          (1 / ((1 : ℝ) + 1)) * ∑ n ∈ Finset.range K,
            |1 - (1 : ℝ) * 2 / (1 + 1)| ^ (2 * 1 + n) *
              |∑ k : Fin 1, laguerreWeight 1 k *
                (Polynomial.genLaguerre ℝ 0 (n + 2 * 1)).eval (laguerreNode 1 k)|) := by
  refine ⟨le_rfl, zero_lt_one, by norm_num, by norm_num, ?_⟩
  have hz0 : 1 - (1 : ℝ) * 2 / (1 + 1) = 0 := by norm_num
  have hsum0 :
      ∑ n ∈ Finset.range K,
        |1 - (1 : ℝ) * 2 / (1 + 1)| ^ (2 * 1 + n) *
          |∑ k : Fin 1, laguerreWeight 1 k *
            (Polynomial.genLaguerre ℝ 0 (n + 2 * 1)).eval (laguerreNode 1 k)| = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [hz0, abs_zero, zero_pow (by omega), zero_mul]
  have hrhs0 :
      laguerreRemainderConst 1 2 1 * |1 - (1 : ℝ) * 2 / (1 + 1)| ^ (2 * 1 + K) +
        (1 / ((1 : ℝ) + 1)) * ∑ n ∈ Finset.range K,
          |1 - (1 : ℝ) * 2 / (1 + 1)| ^ (2 * 1 + n) *
            |∑ k : Fin 1, laguerreWeight 1 k *
              (Polynomial.genLaguerre ℝ 0 (n + 2 * 1)).eval (laguerreNode 1 k)| = 0 := by
    rw [hsum0, mul_zero, hz0, abs_zero, zero_pow (by omega), mul_zero, add_zero]
  rw [hrhs0]
  exact not_lt.mpr (norm_nonneg _)

/-! ### Consecutive-Interval Exponential Sum Approximation (Theorem 2.4 & Remark 2.5) -/

/-- The scale parameter `a_j := ((ρ + 1) / ρ) * ((ρ + 1) / (ρ - 1)) ^ j` for `j : ℤ`
(Theorem 2.4 `\label{theo2b}`). -/
@[expose] def laguerreScaleParam (ρ : ℝ) (j : ℤ) : ℝ :=
  ((ρ + 1) / ρ) * ((ρ + 1) / (ρ - 1)) ^ j

/-- Definitional expansion of `laguerreScaleParam`. -/
theorem laguerreScaleParam_def (ρ : ℝ) (j : ℤ) :
    laguerreScaleParam ρ j = ((ρ + 1) / ρ) * ((ρ + 1) / (ρ - 1)) ^ j :=
  rfl

/-- Positivity of `laguerreScaleParam ρ j` for `1 < ρ`. -/
theorem laguerreScaleParam_pos {ρ : ℝ} (hρ : 1 < ρ) (j : ℤ) :
    0 < laguerreScaleParam ρ j := by
  rw [laguerreScaleParam_def]
  have h1 : 0 < (ρ + 1) / ρ := by positivity
  have h2 : 0 < (ρ + 1) / (ρ - 1) := div_pos (by linarith) (by linarith)
  exact mul_pos h1 (zpow_pos h2 j)

/-- Step identity `a_{j+1} = a_j * ((ρ + 1) / (ρ - 1))` for `1 < ρ`. -/
theorem laguerreScaleParam_add_one {ρ : ℝ} (hρ : 1 < ρ) (j : ℤ) :
    laguerreScaleParam ρ (j + 1) = laguerreScaleParam ρ j * ((ρ + 1) / (ρ - 1)) := by
  have hne : (ρ + 1) / (ρ - 1) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
  rw [laguerreScaleParam_def, laguerreScaleParam_def, zpow_add_one₀ hne]
  ring

/-- Step identity `a_{j-1} = a_j * ((ρ - 1) / (ρ + 1))` for `1 < ρ`. -/
theorem laguerreScaleParam_sub_one {ρ : ℝ} (hρ : 1 < ρ) (j : ℤ) :
    laguerreScaleParam ρ (j - 1) = laguerreScaleParam ρ j * ((ρ - 1) / (ρ + 1)) := by
  have hne : (ρ + 1) / (ρ - 1) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
  rw [laguerreScaleParam_def, laguerreScaleParam_def, zpow_sub_one₀ hne]
  field_simp [hne]

/-- The interval breakpoint `b_j := a * (((ρ + 1) / (ρ - 1)) ^ j - 1)` for `j : ℕ`
(Theorem 2.4 `\label{theo2b}`). -/
@[expose] def laguerreGridNode (a ρ : ℝ) (j : ℕ) : ℝ :=
  a * (((ρ + 1) / (ρ - 1)) ^ j - 1)

/-- Definitional expansion of `laguerreGridNode`. -/
theorem laguerreGridNode_def (a ρ : ℝ) (j : ℕ) :
    laguerreGridNode a ρ j = a * (((ρ + 1) / (ρ - 1)) ^ j - 1) :=
  rfl

/-- The zeroth grid node `laguerreGridNode a ρ 0` is `0`. -/
@[simp]
theorem laguerreGridNode_zero (a ρ : ℝ) : laguerreGridNode a ρ 0 = 0 := by
  simp [laguerreGridNode_def]

/-- Expression of `laguerreGridNode a ρ j` in terms of `laguerreScaleParam ρ j`. -/
theorem laguerreGridNode_eq_scaleParam {a ρ : ℝ} (hρ : 1 < ρ) (j : ℕ) :
    laguerreGridNode a ρ j = a * ((ρ / (ρ + 1)) * laguerreScaleParam ρ j - 1) := by
  rw [laguerreGridNode_def, laguerreScaleParam_def, zpow_natCast]
  field_simp [(by linarith : ρ + 1 ≠ 0), (by linarith : ρ ≠ 0)]

/-- Length of the `j`-th interval `b_{j+1} - b_j = (2 * a / (ρ - 1)) * ((ρ + 1) / (ρ - 1)) ^ j`. -/
theorem laguerreGridNode_succ_sub {a ρ : ℝ} (hρ : 1 < ρ) (j : ℕ) :
    laguerreGridNode a ρ (j + 1) - laguerreGridNode a ρ j =
      (2 * a / (ρ - 1)) * ((ρ + 1) / (ρ - 1)) ^ j := by
  have hsub : ρ - 1 ≠ 0 := by linarith
  rw [laguerreGridNode_def, laguerreGridNode_def, pow_succ]
  field_simp [hsub]
  ring

/-- The interval-adapted `N`-term Gauss–Laguerre exponential sum on `[b_j, b_{j+1}]`
(Theorem 2.4 Eq. (2.9) `\label{approx2}`). -/
@[expose] def laguerreIntervalExpSum (N : ℕ) (a ρ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∑ k : Fin N,
    (laguerreWeight N k / (a * laguerreScaleParam ρ j) *
      Real.exp (laguerreNode N k * (laguerreScaleParam ρ j - 1) /
        laguerreScaleParam ρ j)) *
      Real.exp (-laguerreNode N k * x / (a * laguerreScaleParam ρ j))

/-- Definitional expansion of `laguerreIntervalExpSum`. -/
theorem laguerreIntervalExpSum_def (N : ℕ) (a ρ : ℝ) (j : ℕ) (x : ℝ) :
    laguerreIntervalExpSum N a ρ j x =
      ∑ k : Fin N,
        (laguerreWeight N k / (a * laguerreScaleParam ρ j) *
          Real.exp (laguerreNode N k * (laguerreScaleParam ρ j - 1) /
            laguerreScaleParam ρ j)) *
          Real.exp (-laguerreNode N k * x / (a * laguerreScaleParam ρ j)) :=
  rfl

/-- `laguerreIntervalExpSum N a ρ j x` coincides with
`laguerreExpSum N a (laguerreScaleParam ρ j) x`. -/
theorem laguerreIntervalExpSum_eq_laguerreExpSum (N : ℕ) {ρ a : ℝ} (hρ : 1 < ρ) (ha : 0 < a)
    (j : ℕ) (x : ℝ) :
    laguerreIntervalExpSum N a ρ j x = laguerreExpSum N a (laguerreScaleParam ρ j) x :=
  (laguerreExpSum_eq_sum_exp N ha.ne' (laguerreScaleParam_pos hρ j).ne' x).symm

/-- **Piecewise exponential sum approximation of `1 / (x + a)` on `[b_j, b_{j+1}]`**
(Theorem 2.4 `\label{theo2b}`, Eq. (2.9) `\label{approx2}`):
for `1 ≤ N`, `1 < ρ`, `0 < a`, `j : ℕ`, and `x ∈ [b_j, b_{j+1}]`,
`|1 / (x + a) - laguerreIntervalExpSum N a ρ j x|
  ≤ (2 / (a * a_{j-1})) * (1 - a * a_j / (x + a))^{2N}
  ≤ (2 / (a * a_{j-1})) * ρ^{-2N}`. -/
theorem abs_one_div_add_sub_laguerreIntervalExpSum_le {N : ℕ} (hN : 1 ≤ N)
    {ρ a : ℝ} (hρ : 1 < ρ) (ha : 0 < a) (j : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (laguerreGridNode a ρ j) (laguerreGridNode a ρ (j + 1))) :
    |1 / (x + a) - laguerreIntervalExpSum N a ρ j x| ≤
        (2 / (a * laguerreScaleParam ρ ((j : ℤ) - 1))) *
          (1 - a * laguerreScaleParam ρ j / (x + a)) ^ (2 * N) ∧
      (2 / (a * laguerreScaleParam ρ ((j : ℤ) - 1))) *
          (1 - a * laguerreScaleParam ρ j / (x + a)) ^ (2 * N) ≤
        (2 / (a * laguerreScaleParam ρ ((j : ℤ) - 1))) * ρ⁻¹ ^ (2 * N) := by
  set aj : ℝ := laguerreScaleParam ρ (j : ℤ)
  have haj : 0 < aj := laguerreScaleParam_pos hρ j
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hρ1 : 0 < ρ - 1 := by linarith
  have hq_pos : 0 < (ρ + 1) / (ρ - 1) := by positivity
  have hx_lo : a * ((ρ + 1) / (ρ - 1)) ^ j ≤ x + a := by
    have h1 := hx.1
    rw [laguerreGridNode_def] at h1
    linarith
  have hx_hi : x + a ≤ a * ((ρ + 1) / (ρ - 1)) ^ (j + 1) := by
    have h2 := hx.2
    rw [laguerreGridNode_def] at h2
    linarith
  have hxa : 0 < x + a := lt_of_lt_of_le (by positivity) hx_lo
  have hratio_hi : a * aj / (x + a) ≤ (ρ + 1) / ρ := by
    rw [div_le_div_iff₀ hxa hρ_pos]
    dsimp only [aj]
    rw [laguerreScaleParam_def, zpow_natCast]
    have hmul := mul_le_mul_of_nonneg_left hx_lo (le_of_lt (by positivity : 0 < ρ + 1))
    calc a * (((ρ + 1) / ρ) * ((ρ + 1) / (ρ - 1)) ^ j) * ρ
        = (ρ + 1) * (a * ((ρ + 1) / (ρ - 1)) ^ j) := by
          field_simp [hρ_pos.ne']
      _ ≤ (ρ + 1) * (x + a) := hmul
  have hratio_lo : (ρ - 1) / ρ ≤ a * aj / (x + a) := by
    rw [div_le_div_iff₀ hρ_pos hxa]
    dsimp only [aj]
    rw [laguerreScaleParam_def, zpow_natCast]
    have hmul := mul_le_mul_of_nonneg_left hx_hi hρ1.le
    calc (ρ - 1) * (x + a)
        ≤ (ρ - 1) * (a * ((ρ + 1) / (ρ - 1)) ^ (j + 1)) := hmul
      _ = a * (((ρ + 1) / ρ) * ((ρ + 1) / (ρ - 1)) ^ j) * ρ := by
          rw [pow_succ]
          field_simp [hρ1.ne', hρ_pos.ne']
  have hz_abs : |1 - a * aj / (x + a)| ≤ ρ⁻¹ := by
    rw [abs_le, inv_eq_one_div]
    refine ⟨?_, ?_⟩
    · have : (ρ + 1) / ρ = 1 + 1 / ρ := by field_simp [hρ_pos.ne']
      linarith
    · have : (ρ - 1) / ρ = 1 - 1 / ρ := by field_simp [hρ_pos.ne']
      linarith
  have hx_dom : a * (aj / 2 - 1) < x := by
    have hlt2 : a * aj / (x + a) < 2 := by
      have : (ρ + 1) / ρ < 2 := by rw [div_lt_iff₀ hρ_pos]; linarith
      linarith
    rw [div_lt_iff₀ hxa] at hlt2
    linarith
  rw [laguerreIntervalExpSum_eq_laguerreExpSum N hρ ha j x,
    one_div_add_sub_laguerreExpSum_eq_remainder N ha haj hxa]
  have h1 := abs_gaussLaguerreRemainder_tildeG_le hN ha haj hx_dom
  have hz2N_nn : 0 ≤ (1 - a * aj / (x + a)) ^ (2 * N) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) N
  have hc_le : laguerreRemainderConst a aj x ≤
      2 / (a * laguerreScaleParam ρ ((j : ℤ) - 1)) := by
    rw [laguerreRemainderConst_eq_two_div ha haj hx_dom]
    have hden_pos : 0 < 1 - ρ⁻¹ := by
      rw [sub_pos, inv_lt_one_iff₀]
      exact Or.inr hρ
    have hden_le : 1 - ρ⁻¹ ≤ 1 - |1 - a * aj / (x + a)| := sub_le_sub_left hz_abs 1
    have hstep1 : (2 / (x + a)) / (1 - |1 - a * aj / (x + a)|) ≤
        (2 / (x + a)) / (1 - ρ⁻¹) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    have hstep2 : (2 / (x + a)) / (1 - ρ⁻¹) ≤
        (2 / (a * ((ρ + 1) / (ρ - 1)) ^ j)) / (1 - ρ⁻¹) :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_two (by positivity) hx_lo) hden_pos.le
    refine (hstep1.trans hstep2).trans_eq ?_
    rw [laguerreScaleParam_sub_one hρ j, laguerreScaleParam_def, zpow_natCast]
    field_simp [ha.ne', hρ_pos.ne', hρ1.ne', (by linarith : ρ + 1 ≠ 0)]
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right hc_le hz2N_nn), ?_⟩
  have hpref_nn : 0 ≤ 2 / (a * laguerreScaleParam ρ ((j : ℤ) - 1)) :=
    div_nonneg zero_le_two (mul_pos ha (laguerreScaleParam_pos hρ _)).le
  refine mul_le_mul_of_nonneg_left ?_ hpref_nn
  have hz2N_abs : (1 - a * aj / (x + a)) ^ (2 * N) = |1 - a * aj / (x + a)| ^ (2 * N) := by
    rw [pow_mul, pow_mul, sq_abs]
  rw [hz2N_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hz_abs (2 * N)

/-- The Stirling-based scale parameter `c_j := (2 / ρ + 1) ^ j` (Remark 2.5 Eq. (2.10)). -/
@[expose] def stirlingScaleParam (ρ : ℝ) (j : ℕ) : ℝ :=
  (2 / ρ + 1) ^ j

/-- Definitional expansion of `stirlingScaleParam`. -/
theorem stirlingScaleParam_def (ρ : ℝ) (j : ℕ) :
    stirlingScaleParam ρ j = (2 / ρ + 1) ^ j :=
  rfl

/-- **Peano–Stirling piecewise exponential sum approximation**
(Remark 2.5 Eq. (2.10) `\label{approx1}`):
for `1 ≤ N`, `1 < ρ`, `0 < a`, `j : ℕ`, and `x ∈ [a(c_j - 1), a(c_{j+1} - 1)]`,
`|1 / (x + a) - laguerreExpSum N a (stirlingScaleParam ρ j) x|
  ≤ (√(π(N + 1/2)) / (a * c_j)) * ρ^{-2N}`. -/
theorem abs_one_div_add_sub_stirlingExpSum_le {N : ℕ} (hN : 1 ≤ N)
    {ρ a : ℝ} (hρ : 1 < ρ) (ha : 0 < a) (j : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (a * (stirlingScaleParam ρ j - 1))
      (a * (stirlingScaleParam ρ (j + 1) - 1))) :
    |1 / (x + a) - laguerreExpSum N a (stirlingScaleParam ρ j) x| ≤
      (Real.sqrt (Real.pi * ((N : ℝ) + 1 / 2)) / (a * stirlingScaleParam ρ j)) *
        ρ⁻¹ ^ (2 * N) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hcj : 0 < stirlingScaleParam ρ j := by
    rw [stirlingScaleParam_def]
    positivity
  have hxa : 0 < x + a := by
    have h1 := hx.1
    rw [stirlingScaleParam_def] at h1
    have hpow : 0 < (2 / ρ + 1) ^ j := by positivity
    nlinarith
  have hx' : x ∈ Set.Icc (a * (stirlingScaleParam ρ j - 1))
      (2 * a * stirlingScaleParam ρ j / ρ + a * (stirlingScaleParam ρ j - 1)) := by
    refine ⟨hx.1, hx.2.trans_eq ?_⟩
    rw [stirlingScaleParam_def, stirlingScaleParam_def, pow_succ]
    field_simp [hρ_pos.ne']
    ring
  rw [one_div_add_sub_laguerreExpSum_eq_remainder N ha hcj hxa]
  exact (abs_gaussLaguerreRemainder_tildeG_le_geom_stirling hN ha hcj hρ hx').le

/-- **Scale-parameter dominance `c_j < a_j`**
(Remark 2.5, `Exponential_quadrature_revisedb.tex:477`):
`stirlingScaleParam ρ j < laguerreScaleParam ρ j` holds for all `1 < ρ` (and hence in
particular for `2 < ρ`) and every `j : ℕ`. -/
theorem stirlingScaleParam_lt_laguerreScaleParam {ρ : ℝ} (hρ : 1 < ρ) (j : ℕ) :
    stirlingScaleParam ρ j < laguerreScaleParam ρ j := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hρ1 : 0 < ρ - 1 := by linarith
  have hpref_lt : (1 : ℝ) < (ρ + 1) / ρ := by
    rw [one_lt_div hρ_pos]
    linarith
  have hbase_le : ((ρ + 2) / ρ) ^ j ≤ ((ρ + 1) / (ρ - 1)) ^ j := by
    refine pow_le_pow_left₀ (by positivity) ?_ j
    rw [div_le_div_iff₀ hρ_pos hρ1]
    nlinarith
  calc stirlingScaleParam ρ j
      = 1 * ((ρ + 2) / ρ) ^ j := by
          rw [stirlingScaleParam_def, one_mul]
          congr 1
          field_simp [hρ_pos.ne']
          ring
    _ < ((ρ + 1) / ρ) * ((ρ + 1) / (ρ - 1)) ^ j :=
          mul_lt_mul_of_nonneg_of_pos hpref_lt hbase_le (by positivity) (by positivity)
    _ = laguerreScaleParam ρ j := by
          rw [laguerreScaleParam_def, zpow_natCast]

/-- **Strict interval-length dominance for `ρ > 2`**
(Remark 2.5, unnumbered display at `Exponential_quadrature_revisedb.tex:477-479`):
the interval lengths `b_{j+1} - b_j` of Theorem 2.4 strictly exceed the Stirling-based interval
lengths `a (c_{j+1} - c_j)` for every `j : ℕ`. -/
theorem stirling_step_lt_laguerreGridNode_step {ρ a : ℝ} (hρ : 2 < ρ) (ha : 0 < a) (j : ℕ) :
    a * (stirlingScaleParam ρ (j + 1) - stirlingScaleParam ρ j) <
      laguerreGridNode a ρ (j + 1) - laguerreGridNode a ρ j := by
  have hρ_pos : 0 < ρ := by linarith
  have hρ1 : 0 < ρ - 1 := by linarith
  have hst_eq : a * (stirlingScaleParam ρ (j + 1) - stirlingScaleParam ρ j) =
      (2 * a / ρ) * ((ρ + 2) / ρ) ^ j := by
    rw [stirlingScaleParam_def, stirlingScaleParam_def, pow_succ]
    have hbase : 2 / ρ + 1 = (ρ + 2) / ρ := by field_simp [hρ_pos.ne']; ring
    rw [hbase]
    field_simp [hρ_pos.ne']
    ring
  rw [hst_eq, laguerreGridNode_succ_sub (by linarith : 1 < ρ)]
  have hpref_lt : 2 * a / ρ < 2 * a / (ρ - 1) :=
    div_lt_div_of_pos_left (by positivity) hρ1 (by linarith)
  have hbase_le : ((ρ + 2) / ρ) ^ j ≤ ((ρ + 1) / (ρ - 1)) ^ j := by
    refine pow_le_pow_left₀ (by positivity) ?_ j
    rw [div_le_div_iff₀ hρ_pos hρ1]
    nlinarith
  exact mul_lt_mul_of_nonneg_of_pos hpref_lt hbase_le (by positivity) (by positivity)

/-! ### Coordinate Transformation and Interval-Invariant Relative Error (Theorem 2.6) -/

private lemma x_add_a_div_scale_eq {ρ a : ℝ} (hρ : 1 < ρ) (ha : 0 < a) (j : ℕ) (x : ℝ) :
    let xTilde := (x - laguerreGridNode a ρ j) /
      (laguerreGridNode a ρ (j + 1) - laguerreGridNode a ρ j)
    (x + a) / (a * laguerreScaleParam ρ j) =
      (ρ / (ρ + 1)) * (1 + 2 * xTilde / (ρ - 1)) := by
  intro xTilde
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hρ1 : 0 < ρ - 1 := by linarith
  have hstep_pos : 0 < laguerreGridNode a ρ (j + 1) - laguerreGridNode a ρ j := by
    rw [laguerreGridNode_succ_sub hρ]
    positivity
  have hx_eq : x = laguerreGridNode a ρ j +
      xTilde * (laguerreGridNode a ρ (j + 1) - laguerreGridNode a ρ j) := by
    dsimp only [xTilde]
    field_simp [hstep_pos.ne']
    ring
  have haj_pos : 0 < laguerreScaleParam ρ j := laguerreScaleParam_pos hρ j
  rw [hx_eq, laguerreGridNode_succ_sub hρ, laguerreGridNode_eq_scaleParam hρ j,
    laguerreScaleParam_def, zpow_natCast]
  field_simp [ha.ne', haj_pos.ne', hρ_pos.ne', hρ1.ne', (by linarith : ρ + 1 ≠ 0)]
  ring

private lemma one_sub_scale_div_x_add_a_eq {ρ a : ℝ} (hρ : 1 < ρ) (ha : 0 < a)
    (j : ℕ) {x : ℝ} (hxa : x + a ≠ 0) :
    let xTilde := (x - laguerreGridNode a ρ j) /
      (laguerreGridNode a ρ (j + 1) - laguerreGridNode a ρ j)
    1 - a * laguerreScaleParam ρ j / (x + a) =
      (ρ * (2 * xTilde - 1) + 1) / (ρ * (2 * xTilde - 1) + ρ ^ 2) := by
  intro xTilde
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hρ1 : 0 < ρ - 1 := by linarith
  have haj_pos : 0 < laguerreScaleParam ρ j := laguerreScaleParam_pos hρ j
  have hratio := x_add_a_div_scale_eq hρ ha j x
  dsimp only [xTilde] at hratio ⊢
  set u : ℝ := (x - laguerreGridNode a ρ j) /
    (laguerreGridNode a ρ (j + 1) - laguerreGridNode a ρ j)
  have hinv : a * laguerreScaleParam ρ j / (x + a) =
      ((x + a) / (a * laguerreScaleParam ρ j))⁻¹ := by
    rw [inv_div]
  rw [hinv, hratio]
  have hden1 : ρ - 1 + 2 * u ≠ 0 := by
    intro h0
    have hratio0 : (ρ / (ρ + 1)) * (1 + 2 * u / (ρ - 1)) = 0 := by
      have : 1 + 2 * u / (ρ - 1) = (ρ - 1 + 2 * u) / (ρ - 1) := by
        field_simp [hρ1.ne']
      rw [this, h0, zero_div, mul_zero]
    rw [← hratio] at hratio0
    exact div_ne_zero hxa (mul_pos ha haj_pos).ne' hratio0
  have hden_rhs : ρ * (2 * u - 1) + ρ ^ 2 = ρ * (ρ - 1 + 2 * u) := by ring
  rw [hden_rhs]
  field_simp [hρ_pos.ne', hρ1.ne', (by linarith : ρ + 1 ≠ 0), hden1]
  ring

/-- **Normalized-coordinate representation of `laguerreIntervalExpSum`**
(Theorem 2.6 `\label{theotrans}`):
up to the prefactor `1 / (a * a_j)`, the approximating exponential sum depends only on the
normalized coordinate `x̃ := (x - b_j) / (b_{j+1} - b_j)` and not on `j`. -/
theorem laguerreIntervalExpSum_eq_scaled (N : ℕ) {ρ a : ℝ} (hρ : 1 < ρ) (ha : 0 < a)
    (j : ℕ) (x : ℝ) :
    let xTilde := (x - laguerreGridNode a ρ j) /
      (laguerreGridNode a ρ (j + 1) - laguerreGridNode a ρ j)
    laguerreIntervalExpSum N a ρ j x =
      (1 / (a * laguerreScaleParam ρ j)) *
        ∑ k : Fin N, laguerreWeight N k *
          Real.exp (-laguerreNode N k * ((1 / (ρ + 1)) * (2 * ρ * xTilde / (ρ - 1) - 1))) := by
  intro xTilde
  have hρ1 : 0 < ρ - 1 := by linarith
  have hratio := x_add_a_div_scale_eq hρ ha j x
  dsimp only [xTilde] at hratio ⊢
  rw [laguerreIntervalExpSum_eq_laguerreExpSum N hρ ha j x, laguerreExpSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp_arg : (x + a) / (a * laguerreScaleParam ρ j) - 1 =
      (1 / (ρ + 1)) * (2 * ρ * ((x - laguerreGridNode a ρ j) /
        (laguerreGridNode a ρ (j + 1) - laguerreGridNode a ρ j)) / (ρ - 1) - 1) := by
    rw [hratio]
    field_simp [hρ1.ne', (by linarith : ρ + 1 ≠ 0)]
    ring
  rw [hexp_arg]
  ring

/-- **Error bound in normalized coordinates `x̃ ∈ [0, 1]`**
(Theorem 2.6 `\label{theotrans}`). -/
theorem abs_one_div_add_sub_laguerreIntervalExpSum_scaled_le {N : ℕ} (hN : 1 ≤ N)
    {ρ a : ℝ} (hρ : 1 < ρ) (ha : 0 < a) (j : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (laguerreGridNode a ρ j) (laguerreGridNode a ρ (j + 1))) :
    let xTilde := (x - laguerreGridNode a ρ j) /
      (laguerreGridNode a ρ (j + 1) - laguerreGridNode a ρ j)
    |1 / (x + a) -
        (1 / (a * laguerreScaleParam ρ j)) *
          ∑ k : Fin N, laguerreWeight N k *
            Real.exp (-laguerreNode N k * ((1 / (ρ + 1)) * (2 * ρ * xTilde / (ρ - 1) - 1)))| ≤
        (2 / (a * laguerreScaleParam ρ ((j : ℤ) - 1))) *
          ((ρ * (2 * xTilde - 1) + 1) / (ρ * (2 * xTilde - 1) + ρ ^ 2)) ^ (2 * N) ∧
      (2 / (a * laguerreScaleParam ρ ((j : ℤ) - 1))) *
          ((ρ * (2 * xTilde - 1) + 1) / (ρ * (2 * xTilde - 1) + ρ ^ 2)) ^ (2 * N) ≤
        (2 / (a * laguerreScaleParam ρ ((j : ℤ) - 1))) * ρ⁻¹ ^ (2 * N) := by
  intro xTilde
  have hρ1 : 0 < ρ - 1 := by linarith
  have hxa : 0 < x + a := by
    have h1 := hx.1
    rw [laguerreGridNode_def] at h1
    have hq : 0 < ((ρ + 1) / (ρ - 1)) ^ j := by positivity
    nlinarith
  have hsc := laguerreIntervalExpSum_eq_scaled N hρ ha j x
  have hrat := one_sub_scale_div_x_add_a_eq hρ ha j hxa.ne'
  have hmain := abs_one_div_add_sub_laguerreIntervalExpSum_le hN hρ ha j hx
  dsimp only [xTilde] at hsc hrat ⊢
  rw [← hsc, ← hrat]
  exact hmain

/-- **Interval-independence of the relative error**
(Theorem 2.6 `\label{theotrans}`, Eq. (2.11) `\label{relerr1}`):
for `x + a ≠ 0`, the relative error
`(1 / (x + a) - laguerreIntervalExpSum N a ρ j x) / (1 / (x + a))`
depends only on `x̃ := (x - b_j) / (b_{j+1} - b_j)` and is independent of `j`. -/
theorem relError_one_div_add_eq_scaled (N : ℕ) {ρ a : ℝ} (hρ : 1 < ρ) (ha : 0 < a)
    (j : ℕ) {x : ℝ} (hxa : x + a ≠ 0) :
    let xTilde := (x - laguerreGridNode a ρ j) /
      (laguerreGridNode a ρ (j + 1) - laguerreGridNode a ρ j)
    (1 / (x + a) - laguerreIntervalExpSum N a ρ j x) / (1 / (x + a)) =
      1 - (ρ / (ρ + 1)) * (1 + 2 * xTilde / (ρ - 1)) *
        ∑ k : Fin N, laguerreWeight N k *
          Real.exp (-laguerreNode N k * ((1 / (ρ + 1)) * (2 * ρ * xTilde / (ρ - 1) - 1))) := by
  intro xTilde
  have hsc := laguerreIntervalExpSum_eq_scaled N hρ ha j x
  have hratio := x_add_a_div_scale_eq hρ ha j x
  dsimp only [xTilde] at hsc hratio ⊢
  have hinv_ne : (1 / (x + a)) ≠ 0 := one_div_ne_zero hxa
  have hpref : (1 / (a * laguerreScaleParam ρ j)) / (1 / (x + a)) =
      (x + a) / (a * laguerreScaleParam ρ j) := by
    rw [one_div, one_div, inv_div_inv]
  rw [sub_div, div_self hinv_ne, hsc, mul_div_right_comm, hpref, hratio]

/-- **Interval-independent relative error bound** (Theorem 2.6 `\label{theotrans}`, p. 8):
for `1 ≤ N`, `1 < ρ`, `0 < a`, `j : ℕ`, and `x ∈ [b_j, b_{j+1}]`,
`|(1 / (x + a) - laguerreIntervalExpSum N a ρ j x) / (1 / (x + a))|
  ≤ (2 * ρ / (ρ - 1)) * (1 + 2 * x̃ / (ρ - 1)) *
      ((ρ * (2 * x̃ - 1) + 1) / (ρ * (2 * x̃ - 1) + ρ^2))^{2N}`. -/
theorem abs_relError_one_div_add_le {N : ℕ} (hN : 1 ≤ N)
    {ρ a : ℝ} (hρ : 1 < ρ) (ha : 0 < a) (j : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (laguerreGridNode a ρ j) (laguerreGridNode a ρ (j + 1))) :
    let xTilde := (x - laguerreGridNode a ρ j) /
      (laguerreGridNode a ρ (j + 1) - laguerreGridNode a ρ j)
    |(1 / (x + a) - laguerreIntervalExpSum N a ρ j x) / (1 / (x + a))| ≤
      (2 * ρ / (ρ - 1)) * (1 + 2 * xTilde / (ρ - 1)) *
        ((ρ * (2 * xTilde - 1) + 1) / (ρ * (2 * xTilde - 1) + ρ ^ 2)) ^ (2 * N) := by
  intro xTilde
  have hρ1 : 0 < ρ - 1 := by linarith
  have hxa : 0 < x + a := by
    have h1 := hx.1
    rw [laguerreGridNode_def] at h1
    have hq : 0 < ((ρ + 1) / (ρ - 1)) ^ j := by positivity
    nlinarith
  have haj_pos : 0 < laguerreScaleParam ρ j := laguerreScaleParam_pos hρ j
  have hmain := (abs_one_div_add_sub_laguerreIntervalExpSum_le hN hρ ha j hx).1
  have hrat := one_sub_scale_div_x_add_a_eq hρ ha j hxa.ne'
  have hratio := x_add_a_div_scale_eq hρ ha j x
  dsimp only [xTilde] at hrat hratio ⊢
  rw [abs_div, abs_of_pos (one_div_pos.mpr hxa), one_div, div_inv_eq_mul]
  calc |(x + a)⁻¹ - laguerreIntervalExpSum N a ρ j x| * (x + a)
      = |1 / (x + a) - laguerreIntervalExpSum N a ρ j x| * (x + a) := by rw [one_div]
    _ ≤ ((2 / (a * laguerreScaleParam ρ ((j : ℤ) - 1))) *
          (1 - a * laguerreScaleParam ρ j / (x + a)) ^ (2 * N)) * (x + a) :=
        mul_le_mul_of_nonneg_right hmain hxa.le
    _ = ((2 / (a * laguerreScaleParam ρ ((j : ℤ) - 1))) * (x + a)) *
          ((ρ * (2 * ((x - laguerreGridNode a ρ j) /
            (laguerreGridNode a ρ (j + 1) - laguerreGridNode a ρ j)) - 1) + 1) /
          (ρ * (2 * ((x - laguerreGridNode a ρ j) /
            (laguerreGridNode a ρ (j + 1) - laguerreGridNode a ρ j)) - 1) + ρ ^ 2)) ^ (2 * N) := by
        rw [hrat]
        ring
    _ = (2 * ρ / (ρ - 1)) * (1 + 2 * ((x - laguerreGridNode a ρ j) /
          (laguerreGridNode a ρ (j + 1) - laguerreGridNode a ρ j)) / (ρ - 1)) *
          ((ρ * (2 * ((x - laguerreGridNode a ρ j) /
            (laguerreGridNode a ρ (j + 1) - laguerreGridNode a ρ j)) - 1) + 1) /
          (ρ * (2 * ((x - laguerreGridNode a ρ j) /
            (laguerreGridNode a ρ (j + 1) - laguerreGridNode a ρ j)) - 1) + ρ ^ 2)) ^ (2 * N) := by
        congr 1
        rw [laguerreScaleParam_sub_one hρ j]
        have hx_val : x + a =
            (a * laguerreScaleParam ρ j) * ((ρ / (ρ + 1)) *
              (1 + 2 * ((x - laguerreGridNode a ρ j) /
                (laguerreGridNode a ρ (j + 1) - laguerreGridNode a ρ j)) / (ρ - 1))) := by
          rw [← hratio]
          field_simp [ha.ne', haj_pos.ne']
        rw [hx_val]
        field_simp [ha.ne', haj_pos.ne', hρ1.ne', (by linarith : ρ + 1 ≠ 0)]

/-! ### General Base-Interval Rescaling Principle (Remark 2.7) -/

private lemma rescaled_expSum_error_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {N : ℕ} (c T : Fin N → ℝ) (j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (a * (((b + a) / a) ^ j - 1)) (a * (((b + a) / a) ^ (j + 1) - 1))) :
    let α_j := ((b + a) / a) ^ j
    let y := x / α_j - a * (1 - 1 / α_j)
    0 < α_j ∧ y ∈ Set.Icc (0 : ℝ) b ∧
      |1 / (x + a) - (1 / α_j) * ∑ k : Fin N,
          c k * Real.exp (-T k * (x / α_j - a * (1 - 1 / α_j)))| =
        (1 / α_j) * |1 / (y + a) - ∑ k : Fin N, c k * Real.exp (-T k * y)| := by
  intro α_j y
  have hα_pos : 0 < α_j := by
    dsimp only [α_j]
    positivity
  have hy_mem : y ∈ Set.Icc (0 : ℝ) b := by
    refine ⟨?_, ?_⟩
    · dsimp only [y]
      rw [sub_nonneg, le_div_iff₀ hα_pos]
      calc a * (1 - 1 / α_j) * α_j = a * (α_j - 1) := by field_simp [hα_pos.ne']
        _ ≤ x := hx.1
    · dsimp only [y]
      rw [sub_le_iff_le_add, div_le_iff₀ hα_pos]
      calc x ≤ a * (((b + a) / a) ^ (j + 1) - 1) := hx.2
        _ = (b + a * (1 - 1 / α_j)) * α_j := by
            dsimp only [α_j]
            rw [pow_succ]
            field_simp [ha.ne', hα_pos.ne']
            ring
  have hya : y + a = (x + a) / α_j := by
    dsimp only [y]
    field_simp [hα_pos.ne']
    ring
  have hx_pos : 0 < x + a := by
    have h1 : a * (α_j - 1) ≤ x := hx.1
    nlinarith
  have h_id : 1 / (x + a) = (1 / α_j) * (1 / (y + a)) := by
    rw [hya]
    field_simp [hα_pos.ne', hx_pos.ne']
  refine ⟨hα_pos, hy_mem, ?_⟩
  rw [h_id, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hα_pos)]

/-- **Rescaling of arbitrary base-interval exponential sum approximations (non-strict bound)**
(Remark 2.7): given an exponential sum approximation of `1 / (y + a)` on `[0, b]` with error
`≤ ε`, setting `α_j := ((b + a) / a) ^ j` and `β_j := a * (α_j - 1)` produces an exponential sum
approximation of `1 / (x + a)` on `[β_j, a * (((b + a) / a) ^ (j + 1) - 1)]` with error
`≤ ε / α_j`. -/
theorem rescaled_expSum_approx_of_base {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    {N : ℕ} {c T : Fin N → ℝ}
    (hbase : ∀ y ∈ Set.Icc (0 : ℝ) b,
      |1 / (y + a) - ∑ k : Fin N, c k * Real.exp (-T k * y)| ≤ ε)
    (j : ℕ) :
    let α_j := ((b + a) / a) ^ j
    let β_j := a * (α_j - 1)
    ∀ x ∈ Set.Icc β_j (a * (((b + a) / a) ^ (j + 1) - 1)),
      |1 / (x + a) - (1 / α_j) * ∑ k : Fin N,
          c k * Real.exp (-T k * (x / α_j - a * (1 - 1 / α_j)))| ≤ ε / α_j := by
  intro α_j β_j x hx
  obtain ⟨hα_pos, hy_mem, herr⟩ := rescaled_expSum_error_eq ha hb c T j hx
  rw [herr]
  calc (1 / α_j) * |1 / ((x / α_j - a * (1 - 1 / α_j)) + a) -
          ∑ k : Fin N, c k * Real.exp (-T k * (x / α_j - a * (1 - 1 / α_j)))|
      ≤ (1 / α_j) * ε := mul_le_mul_of_nonneg_left (hbase _ hy_mem) (by positivity)
    _ = ε / α_j := by ring

/-- **Rescaling of arbitrary base-interval exponential sum approximations (strict bound)**
(Remark 2.7, `Exponential_quadrature_revisedb.tex:593-613`):
given an exponential sum approximation of `1 / (y + a)` on `[0, b]` with strict error `< ε`,
setting `α_j := ((b + a) / a) ^ j` and `β_j := a * (α_j - 1)` produces an exponential sum
approximation of `1 / (x + a)` on `[β_j, a * (((b + a) / a) ^ (j + 1) - 1)]` with strict error
`< ε / α_j`. -/
theorem rescaled_expSum_approx_of_base_lt {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    {N : ℕ} {c T : Fin N → ℝ}
    (hbase : ∀ y ∈ Set.Icc (0 : ℝ) b,
      |1 / (y + a) - ∑ k : Fin N, c k * Real.exp (-T k * y)| < ε)
    (j : ℕ) :
    let α_j := ((b + a) / a) ^ j
    let β_j := a * (α_j - 1)
    ∀ x ∈ Set.Icc β_j (a * (((b + a) / a) ^ (j + 1) - 1)),
      |1 / (x + a) - (1 / α_j) * ∑ k : Fin N,
          c k * Real.exp (-T k * (x / α_j - a * (1 - 1 / α_j)))| < ε / α_j := by
  intro α_j β_j x hx
  obtain ⟨hα_pos, hy_mem, herr⟩ := rescaled_expSum_error_eq ha hb c T j hx
  rw [herr]
  calc (1 / α_j) * |1 / ((x / α_j - a * (1 - 1 / α_j)) + a) -
          ∑ k : Fin N, c k * Real.exp (-T k * (x / α_j - a * (1 - 1 / α_j)))|
      < (1 / α_j) * ε := mul_lt_mul_of_pos_left (hbase _ hy_mem) (one_div_pos.mpr hα_pos)
    _ = ε / α_j := by ring

/-! ### Intended-Domain Non-Vacuity Check -/

/-- **Intended-domain non-vacuity check for Section 2.1–2.2 (Theorems 2.4 and 2.6)**:
instantiates `abs_one_div_add_sub_laguerreIntervalExpSum_le` and `abs_relError_one_div_add_le`
for Example 2.8 (`N = 8, ρ = 4, a = 1, j = 0, x = 0`) and Example 2.9
(`N = 10, ρ = 3, a = 1, j = 1, x = 1`). -/
theorem reciprocalApprox_example_nonvacuous :
    |1 / ((0 : ℝ) + 1) - laguerreIntervalExpSum 8 1 4 0 0| ≤
        (8 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ 16 ∧
      |(1 / ((0 : ℝ) + 1) - laguerreIntervalExpSum 8 1 4 0 0) / (1 / ((0 : ℝ) + 1))| ≤
        (8 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ 16 ∧
      |1 / ((1 : ℝ) + 1) - laguerreIntervalExpSum 10 1 3 1 1| ≤
        (3 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ 20 ∧
      |(1 / ((1 : ℝ) + 1) - laguerreIntervalExpSum 10 1 3 1 1) / (1 / ((1 : ℝ) + 1))| ≤
        3 * (3 : ℝ)⁻¹ ^ 20 := by
  have hb0_4 : laguerreGridNode 1 4 0 = 0 := laguerreGridNode_zero 1 4
  have hb1_4_nn : 0 ≤ laguerreGridNode 1 4 1 := by
    rw [laguerreGridNode_def]
    norm_num
  have hx_8 : (0 : ℝ) ∈ Set.Icc (laguerreGridNode 1 4 0) (laguerreGridNode 1 4 (0 + 1)) :=
    ⟨le_of_eq hb0_4, hb1_4_nn⟩
  have h24_8 :
      |1 / ((0 : ℝ) + 1) - laguerreIntervalExpSum 8 1 4 0 0| ≤
        (8 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ 16 := by
    have h := abs_one_div_add_sub_laguerreIntervalExpSum_le (N := 8) (by norm_num) (ρ := 4)
      (a := 1) (by norm_num) zero_lt_one 0 hx_8
    refine (h.1.trans h.2).trans_eq (congrArg (· * (4 : ℝ)⁻¹ ^ 16) ?_)
    rw [Nat.cast_zero, laguerreScaleParam_sub_one (by norm_num : (1 : ℝ) < 4) 0,
      laguerreScaleParam_def, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, zpow_natCast, pow_zero]
    norm_num
  have h26_8 :
      |(1 / ((0 : ℝ) + 1) - laguerreIntervalExpSum 8 1 4 0 0) / (1 / ((0 : ℝ) + 1))| ≤
        (8 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ 16 := by
    have h := abs_relError_one_div_add_le (N := 8) (by norm_num) (ρ := 4) (a := 1)
      (by norm_num) zero_lt_one 0 hx_8
    dsimp only at h
    have hxt : ((0 : ℝ) - laguerreGridNode 1 4 0) /
        (laguerreGridNode 1 4 (0 + 1) - laguerreGridNode 1 4 0) = 0 := by
      rw [laguerreGridNode_zero, sub_self, zero_div]
    rw [hxt] at h
    refine h.trans_eq ?_
    have hpre : (2 * (4 : ℝ) / (4 - 1)) * (1 + 2 * 0 / (4 - 1)) = 8 / 3 := by norm_num
    have hbase :
        ((4 : ℝ) * (2 * 0 - 1) + 1) / ((4 : ℝ) * (2 * 0 - 1) + 4 ^ 2) = -(4 : ℝ)⁻¹ := by
      norm_num
    rw [hpre, hbase, pow_mul, show (-(4 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ ^ 2 by ring]
    exact congrArg ((8 / 3 : ℝ) * ·) ((pow_mul (4 : ℝ)⁻¹ 2 8).symm)
  have hb1_3 : laguerreGridNode 1 3 1 = 1 := by
    rw [laguerreGridNode_def]
    norm_num
  have hb2_3 : laguerreGridNode 1 3 (1 + 1) = 3 := by
    rw [laguerreGridNode_def]
    norm_num
  have hx_10 : (1 : ℝ) ∈ Set.Icc (laguerreGridNode 1 3 1) (laguerreGridNode 1 3 (1 + 1)) := by
    rw [hb1_3, hb2_3]
    exact ⟨le_rfl, by norm_num⟩
  have h24_10 :
      |1 / ((1 : ℝ) + 1) - laguerreIntervalExpSum 10 1 3 1 1| ≤
        (3 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ 20 := by
    have h := abs_one_div_add_sub_laguerreIntervalExpSum_le (N := 10) (by norm_num) (ρ := 3)
      (a := 1) (by norm_num) zero_lt_one 1 hx_10
    refine (h.1.trans h.2).trans_eq (congrArg (· * (3 : ℝ)⁻¹ ^ 20) ?_)
    rw [Nat.cast_one, sub_self, laguerreScaleParam_def,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, zpow_natCast, pow_zero]
    norm_num
  have h26_10 :
      |(1 / ((1 : ℝ) + 1) - laguerreIntervalExpSum 10 1 3 1 1) / (1 / ((1 : ℝ) + 1))| ≤
        3 * (3 : ℝ)⁻¹ ^ 20 := by
    have h := abs_relError_one_div_add_le (N := 10) (by norm_num) (ρ := 3) (a := 1)
      (by norm_num) zero_lt_one 1 hx_10
    dsimp only at h
    have hxt : ((1 : ℝ) - laguerreGridNode 1 3 1) /
        (laguerreGridNode 1 3 (1 + 1) - laguerreGridNode 1 3 1) = 0 := by
      rw [hb1_3, hb2_3]
      norm_num
    rw [hxt] at h
    refine h.trans_eq ?_
    have hpre : (2 * (3 : ℝ) / (3 - 1)) * (1 + 2 * 0 / (3 - 1)) = 3 := by norm_num
    have hbase :
        ((3 : ℝ) * (2 * 0 - 1) + 1) / ((3 : ℝ) * (2 * 0 - 1) + 3 ^ 2) = -(3 : ℝ)⁻¹ := by
      norm_num
    rw [hpre, hbase, pow_mul, show (-(3 : ℝ)⁻¹) ^ 2 = (3 : ℝ)⁻¹ ^ 2 by ring]
    exact congrArg ((3 : ℝ) * ·) ((pow_mul (3 : ℝ)⁻¹ 2 10).symm)
  exact ⟨h24_8, h26_8, h24_10, h26_10⟩

end Papers.arxiv_2606_03855
