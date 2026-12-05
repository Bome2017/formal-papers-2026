module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taylor Daniels, Timothy Huber, James
   McLaughlin, Dongxi Ye, "The $p$-Dissection of a Product of Quintuple Products",
   arXiv:2603.04666, https://arxiv.org/abs/2603.04666, DOI:
   https://doi.org/10.1007/s40993-026-00794-3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04666.Defs

/-!
# Section 2: Preliminaries and Key Dissection Lemma

Formal Laurent (`ℤ⸨X⸩` / `R⸨X⸩`) and analytic (`[NormedField 𝕜] [CompleteSpace 𝕜]`, `‖q‖ < 1`,
`q ≠ 0`) identities for Section 2 of `arXiv:2603.04666v1` (*The $p$-Dissection of a Product of
Quintuple Products* by Taylor Daniels, Timothy Huber, James McLaughlin, and Dongxi Ye).

## Main declarations

* Shifts and vanishing: `thetaBracket_shift_pm`, `quintupleSeries_shift_int`,
  `thetaBracket_shift_paramSigma`..`thetaBracket_neg_sub_shift_paramSigma`,
  `thetaBracket_zpow_shift_pm`, `quintupleProd_zpow_shift_int`,
  `thetaBracket_eq_zero_of_modEq_zero`, `quintupleSeries_eq_zero_of_modEq_zero`,
  `thetaBracket_zpow_eq_zero_of_modEq_zero`, `quintupleProd_zpow_eq_zero_of_modEq_zero`.
* Liu--Yang and four-theta identities: `liuYang_two_square`, `liuYang_two_square_series`,
  `thetaBracket_sub_eq_add_two_mul`, `quintuplePairSeries_eq_mul_sub`..`tsum_coeffA_eq_four_theta`,
  `thetaBracket_liuYang_three_p`, `thetaBracket_liuYang_three_p_zpow`.
* Expansions, periodicity, and dissection: `summandCA`..`summandCD_modEq`,
  `dvd_paramAlpha`..`dvd_paramXi`, `rComponentTerm_eq_summands`..`rComponentTerm_modEq`,
  `quintuplePairSeries_eq_sum_rComponentTerm`, `modEq_of_coeff_rComponentTerm_ne_zero`,
  `dissectComponent_rComponentTerm`, `dissectComponent_quintuplePairSeries_eq_rComponentTerm`,
  `hasAbsLaurentSum_rComponentTerm`, `quintupleProd_pair_eq_sum_rComponent`, `tsum_rComponent_eq`,
  `rComponent_counterexample_of_dvd`.

## Source correspondence and errata

Corresponds to `pDissectionQuintuple.tex` (`arXiv:2603.04666v1`,
lines 448--789): `\label{lem:Shifts}` (`\eqref{eq:jtpShift}`, `\eqref{eq:QQShift}`),
`\label{cor:<qx,qy>=0}`, `\label{lwt1}` (`\eqref{lwt1eq1}`), `\eqref{qpideqa}`,
`\eqref{eq:LY-Simplified}`, `\eqref{QQa}`, `\label{expancor}`
(`\eqref{qtppexpansca}`--`\eqref{qtppexpanscd}`), `\label{k+p}`, and `\label{lem:rComponent}`
(`\eqref{eq:rComponent0}`). In `\label{lem:rComponent}` (p.~6), when $p \mid b$, $3 b \kappa m
\equiv r \pmod p$ has $p$ solutions at $r = 0$, so the $0$-component vanishes while a single
`rComponentTerm` need not (`rComponent_counterexample_of_dvd`);
`quintuplePairSeries_eq_sum_rComponentTerm` holds for all $b \in \mathbb{Z}$, and
`dissectComponent_quintuplePairSeries_eq_rComponentTerm` (`tsum_rComponent_eq`) holds under
$\neg\, (p : \mathbb{Z}) \mid b$.
-/

public section
namespace Papers.arxiv_2603_04666

open scoped LaurentSeries PowerSeries
open HahnSeries (single)
open LaurentSeries (thetaBracket quintupleSeries dissectComponent)
open QSeries (quintupleProd HasAbsLaurentSum hasAbsLaurentSum_single hasAbsLaurentSum_add
  hasAbsLaurentSum_sub hasAbsLaurentSum_mul hasAbsLaurentSum_sum hasAbsLaurentSum_thetaBracket
  hasAbsLaurentSum_dissectComponent)

/-! ### Part 1: Shift Relations and Vanishing Laws -/

private lemma int_units_zpow_neg (u : ℤˣ) (t : ℤ) : (u ^ (-t) : ℤˣ) = u ^ t := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · exact zpow_neg (-1 : ℤˣ) t ▸ inv_eq_of_mul_eq_one_right (by
      rw [← zpow_add, ← two_mul, zpow_mul, show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide, one_zpow])
private lemma ediv_two_mul_right {a : ℤ} (ha : (2 : ℤ) ∣ a) (y : ℤ) : a * y / 2 = y * (a / 2) := by
  obtain ⟨c, rfl⟩ := ha
  rw [show 2 * c * y = 2 * (c * y) by ring, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0),
    Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]; ring
private lemma tri_mul_ediv_two (t y : ℤ) : t * (t - 1) * y / 2 = y * (t * (t - 1) / 2) :=
  ediv_two_mul_right (Int.even_mul_pred_self t).two_dvd y
private lemma pent_mul_ediv_two (t y : ℤ) : t * (3 * t - 1) * y / 2 = y * (t * (3 * t - 1) / 2) :=
  ediv_two_mul_right (by
    rw [show t * (3 * t - 1) = t * (t - 1) + 2 * t ^ 2 by ring]
    exact dvd_add (Int.even_mul_pred_self t).two_dvd (dvd_mul_right 2 _)) y

/-- Formal sign-indexed theta-bracket shift law. -/
theorem thetaBracket_shift_pm (ε : ℤˣ) (x : ℤ) (y : ℕ+) (t : ℤ) :
    thetaBracket ε (x + t * (y : ℤ)) y =
      single (-t * x - t * (t - 1) * (y : ℤ) / 2) (((-ε) ^ t : ℤˣ).val) * thetaBracket ε x y := by
  rw [LaurentSeries.thetaBracket_shift, int_units_zpow_neg, tri_mul_ediv_two,
    show -(t * x + (y : ℤ) * (t * (t - 1) / 2)) = -t * x - (y : ℤ) * (t * (t - 1) / 2) by ring]

/-- Formal quintuple-series shift law. -/
theorem quintupleSeries_shift_int {R : Type*} [CommRing R] (x : ℤ) (y : ℕ+) (t : ℤ) :
    quintupleSeries (R := R) (x + t * (y : ℤ)) y =
      single (-3 * t * x - t * (3 * t - 1) * (y : ℤ) / 2) 1 * quintupleSeries x y := by
  rw [LaurentSeries.quintupleSeries_shift, pent_mul_ediv_two,
    show -(3 * t * x + (y : ℤ) * (t * (3 * t - 1) / 2)) =
      -3 * t * x - (y : ℤ) * (t * (3 * t - 1) / 2) by ring]

/-- Formal forward shift in base $y = 3 p^2$ via $\sigma_t = t(t - 1) y / 2$. -/
theorem thetaBracket_shift_paramSigma (p : ℕ+) (ε : ℤˣ) (x t : ℤ) :
    thetaBracket ε (x + t * paramY p) (paramYPos p) =
      single (-t * x - paramSigma p t) (((-ε) ^ t : ℤˣ).val) *
        thetaBracket ε x (paramYPos p) := by
  rw [← coe_int_paramYPos p, thetaBracket_shift_pm, coe_int_paramYPos p, tri_mul_ediv_two,
    paramSigma_def, mul_comm (paramY p)]

/-- Formal backward shift in base $y = 3 p^2$ via $\sigma_t = t(t - 1) y / 2$. -/
theorem thetaBracket_sub_shift_paramSigma (p : ℕ+) (ε : ℤˣ) (x t : ℤ) :
    thetaBracket ε (x - t * paramY p) (paramYPos p) =
      single (t * (x - paramY p) - paramSigma p t) (((-ε) ^ t : ℤˣ).val) *
        thetaBracket ε x (paramYPos p) := by
  rw [show x - t * paramY p = x + (-t) * paramY p by ring, thetaBracket_shift_paramSigma,
    int_units_zpow_neg, paramSigma_neg,
    show - -t * x - (t * paramY p + paramSigma p t) = t * (x - paramY p) - paramSigma p t by ring]

/-- Forward `paramSigma` shift specialized to $\varepsilon = -1$. -/
theorem thetaBracket_neg_shift_paramSigma (p : ℕ+) (x t : ℤ) :
    thetaBracket (-1 : ℤˣ) (x + t * paramY p) (paramYPos p) =
      single (-t * x - paramSigma p t) 1 * thetaBracket (-1 : ℤˣ) x (paramYPos p) := by
  simpa [show -(-1 : ℤˣ) = 1 by decide] using thetaBracket_shift_paramSigma p (-1 : ℤˣ) x t

/-- Backward `paramSigma` shift specialized to $\varepsilon = -1$. -/
theorem thetaBracket_neg_sub_shift_paramSigma (p : ℕ+) (x t : ℤ) :
    thetaBracket (-1 : ℤˣ) (x - t * paramY p) (paramYPos p) =
      single (t * (x - paramY p) - paramSigma p t) 1 * thetaBracket (-1 : ℤˣ) x (paramYPos p) := by
  simpa [show -(-1 : ℤˣ) = 1 by decide] using thetaBracket_sub_shift_paramSigma p (-1 : ℤˣ) x t

/-- Formal vanishing of $\langle X^x; X^y \rangle_\infty$ when $x \equiv 0 \pmod y$. -/
theorem thetaBracket_eq_zero_of_modEq_zero {R : Type*} [CommRing R] {x : ℤ} {y : ℕ+}
    (hx : x ≡ 0 [ZMOD (y : ℤ)]) : thetaBracket (1 : Rˣ) x y = 0 := by
  obtain ⟨t, rfl⟩ := Int.modEq_zero_iff_dvd.mp hx
  exact mul_comm (y : ℤ) t ▸ LaurentSeries.thetaBracket_mul_y_one y t

/-- Formal vanishing of $Q(X^x, X^y)$ when $x \equiv 0 \pmod y$. -/
theorem quintupleSeries_eq_zero_of_modEq_zero {R : Type*} [CommRing R] {x : ℤ} {y : ℕ+}
    (hx : x ≡ 0 [ZMOD (y : ℤ)]) : quintupleSeries (R := R) x y = 0 := by
  obtain ⟨t, rfl⟩ := Int.modEq_zero_iff_dvd.mp hx
  exact mul_comm (y : ℤ) t ▸ LaurentSeries.quintupleSeries_mul_y y t

section ShiftsAnalytic
variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Analytic sign-indexed theta-bracket shift law for `‖q‖ < 1` and `q ≠ 0`. -/
theorem thetaBracket_zpow_shift_pm {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ε : ℤˣ) (x : ℤ)
    (y : ℕ+) (t : ℤ) : QSeries.thetaBracket ((ε.val : 𝕜) * q ^ (x + t * (y : ℤ))) (q ^ (y : ℕ)) =
      (-(ε.val : 𝕜)) ^ t * q ^ (-t * x - t * (t - 1) * (y : ℤ) / 2) *
        QSeries.thetaBracket ((ε.val : 𝕜) * q ^ x) (q ^ (y : ℕ)) := by
  have hε : (ε.val : 𝕜) ≠ 0 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  have hsign : (-(ε.val : 𝕜)) ^ (-t) = (-(ε.val : 𝕜)) ^ t := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [Units.val_one, Int.cast_one, zpow_neg, ← inv_zpow, inv_neg, inv_one]
    · simp
  rw [QSeries.thetaBracket_zpow_shift hq hq0 hε x y t, hsign, tri_mul_ediv_two,
    show -(t * x + (y : ℤ) * (t * (t - 1) / 2)) = -t * x - (y : ℤ) * (t * (t - 1) / 2) by ring]

/-- Analytic quintuple-product shift law for `‖q‖ < 1` and `q ≠ 0`. -/
theorem quintupleProd_zpow_shift_int {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (x : ℤ) (y : ℕ+)
    (t : ℤ) : quintupleProd (q ^ (x + t * (y : ℤ))) (q ^ (y : ℕ)) =
      q ^ (-3 * t * x - t * (3 * t - 1) * (y : ℤ) / 2) * quintupleProd (q ^ x) (q ^ (y : ℕ)) := by
  rw [QSeries.quintupleProd_zpow_shift hq hq0 x y t, pent_mul_ediv_two,
    show -(3 * t * x + (y : ℤ) * (t * (3 * t - 1) / 2)) =
      -3 * t * x - (y : ℤ) * (t * (3 * t - 1) / 2) by ring]

/-- Analytic vanishing of $\langle q^x; q^y \rangle_\infty$ when $x \equiv 0 \pmod y$. -/
theorem thetaBracket_zpow_eq_zero_of_modEq_zero {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    {x : ℤ} {y : ℕ+} (hx : x ≡ 0 [ZMOD (y : ℤ)]) :
    QSeries.thetaBracket (q ^ x) (q ^ (y : ℕ)) = 0 :=
  QSeries.thetaBracket_zpow_eq_zero hq hq0 (Int.modEq_zero_iff_dvd.mp hx)

/-- Analytic vanishing of $Q(q^x, q^y)$ when $x \equiv 0 \pmod y$. -/
theorem quintupleProd_zpow_eq_zero_of_modEq_zero {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    {x : ℤ} {y : ℕ+} (hx : x ≡ 0 [ZMOD (y : ℤ)]) : quintupleProd (q ^ x) (q ^ (y : ℕ)) = 0 :=
  QSeries.quintupleProd_zpow_eq_zero hq hq0 (Int.modEq_zero_iff_dvd.mp hx)

end ShiftsAnalytic

/-! ### Part 2: Liu--Yang Identity and Four-Theta Decomposition -/

/-- Formal Liu--Yang two-square theta-product identity for $p = m^2 + n^2$ with $\gcd(m, n) = 1$. -/
theorem liuYang_two_square_series {R : Type*} [CommRing R] (p : ℕ+) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hcop : IsCoprime m n) (u v : Rˣ) (A B : ℤ) (c : ℕ+) :
    thetaBracket (-u) A c * thetaBracket (-v) B c = ∑ k ∈ Finset.range (p : ℕ),
      single ((k : ℤ) * A + (c : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) / 2)) ((u ^ (k : ℤ) : Rˣ).val) *
        thetaBracket (-(u ^ m * v ^ n)) ((c : ℤ) * (k : ℤ) * m +
          (m * (2 * A - (c : ℤ)) + n * (2 * B - (c : ℤ)) + (c : ℤ) * (p : ℤ)) / 2) (c * p) *
        thetaBracket (-(u ^ n * v ^ (-m))) ((c : ℤ) * (k : ℤ) * n +
          (n * (2 * A - (c : ℤ)) - m * (2 * B - (c : ℤ)) + (c : ℤ) * (p : ℤ)) / 2) (c * p) :=
  LaurentSeries.thetaBracket_liuYang m n p hmn hcop u v A B c

/-- Reflection rewrite $\langle -X^{p - 3 x}; X^{3 p} \rangle_\infty =
\langle -X^{3 x + 2 p}; X^{3 p} \rangle_\infty$. -/
theorem thetaBracket_sub_eq_add_two_mul {R : Type*} [CommRing R] (p : ℕ+) (x : ℤ) :
    thetaBracket (-1 : Rˣ) ((p : ℤ) - 3 * x) (3 * p) =
      thetaBracket (-1 : Rˣ) (3 * x + 2 * (p : ℤ)) (3 * p) := by
  have hr := LaurentSeries.thetaBracket_reflect (-1 : Rˣ) ((p : ℤ) - 3 * x) (3 * p)
  rw [show (-1 : Rˣ)⁻¹ = (-1 : Rˣ) by ext; simp,
    show ((3 * p : ℕ+) : ℤ) - ((p : ℤ) - 3 * x) = 3 * x + 2 * (p : ℤ) by push_cast; ring] at hr
  exact hr.symm

/-- Factored theta-difference decomposition of $Q(X^{b m}, X^p) Q(X^{b n}, X^p)$. -/
theorem quintuplePairSeries_eq_mul_sub (p : ℕ+) (m n b : ℤ) : quintuplePairSeries p m n b =
    (thetaBracket (-1 : ℤˣ) ((p : ℤ) + 3 * b * m) (3 * p) -
        single (b * m) 1 * thetaBracket (-1 : ℤˣ) ((p : ℤ) - 3 * b * m) (3 * p)) *
      (thetaBracket (-1 : ℤˣ) ((p : ℤ) + 3 * b * n) (3 * p) -
        single (b * n) 1 * thetaBracket (-1 : ℤˣ) ((p : ℤ) - 3 * b * n) (3 * p)) := by
  rw [quintuplePairSeries_def, LaurentSeries.quintupleSeries_def, LaurentSeries.quintupleSeries_def,
    show (p : ℤ) - 3 * b * m = (p : ℤ) - 3 * (b * m) by ring,
    show (p : ℤ) - 3 * b * n = (p : ℤ) - 3 * (b * n) by ring,
    thetaBracket_sub_eq_add_two_mul, thetaBracket_sub_eq_add_two_mul,
    show (p : ℤ) + 3 * b * m = 3 * (b * m) + (p : ℤ) by ring,
    show (p : ℤ) + 3 * b * n = 3 * (b * n) + (p : ℤ) by ring]

/-- Four-term formal theta-bracket expansion of $Q(X^{b m}, X^p) Q(X^{b n}, X^p)$. -/
theorem quintuplePairSeries_eq_four_theta (p : ℕ+) (m n b : ℤ) : quintuplePairSeries p m n b =
    thetaBracket (-1 : ℤˣ) (3 * b * m + (p : ℤ)) (3 * p) *
        thetaBracket (-1 : ℤˣ) (3 * b * n + (p : ℤ)) (3 * p) -
      single (b * n) 1 * (thetaBracket (-1 : ℤˣ) (3 * b * m + (p : ℤ)) (3 * p) *
        thetaBracket (-1 : ℤˣ) (3 * b * n + 2 * (p : ℤ)) (3 * p)) -
      single (b * m) 1 * (thetaBracket (-1 : ℤˣ) (3 * b * m + 2 * (p : ℤ)) (3 * p) *
        thetaBracket (-1 : ℤˣ) (3 * b * n + (p : ℤ)) (3 * p)) +
      single (b * m + b * n) 1 * (thetaBracket (-1 : ℤˣ) (3 * b * m + 2 * (p : ℤ)) (3 * p) *
        thetaBracket (-1 : ℤˣ) (3 * b * n + 2 * (p : ℤ)) (3 * p)) := by
  rw [quintuplePairSeries_def, LaurentSeries.quintupleSeries_def, LaurentSeries.quintupleSeries_def,
    show 3 * (b * m) = 3 * b * m by ring, show 3 * (b * n) = 3 * b * n by ring]
  set T₂ := thetaBracket (-1 : ℤˣ) (3 * b * m + 2 * (p : ℤ)) (3 * p)
  set U₂ := thetaBracket (-1 : ℤˣ) (3 * b * n + 2 * (p : ℤ)) (3 * p)
  have hmul : (single (b * m) (1 : ℤ) * T₂) * (single (b * n) 1 * U₂) =
      single (b * m + b * n) 1 * (T₂ * U₂) := by
    rw [show (single (b * m) (1 : ℤ) * T₂) * (single (b * n) 1 * U₂) =
        (single (b * m) 1 * single (b * n) 1) * (T₂ * U₂) by ring,
      HahnSeries.single_mul_single, mul_one]
  rw [sub_mul, mul_sub, mul_sub, hmul]; ring

/-- Formal Liu--Yang expansion in base $X^{3 p}$ for $p = m^2 + n^2$ with $\gcd(m, n) = 1$. -/
theorem thetaBracket_liuYang_three_p (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hcop : IsCoprime m n) (A B : ℤ) :
    thetaBracket (-1 : ℤˣ) A (3 * p) * thetaBracket (-1 : ℤˣ) B (3 * p) =
      ∑ k ∈ Finset.range (p : ℕ),
        single ((k : ℤ) * A + 3 * (p : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) / 2)) 1 *
          (thetaBracket (-1 : ℤˣ) (3 * (k : ℤ) * m * (p : ℤ) +
              (m * (2 * A - 3 * (p : ℤ)) + n * (2 * B - 3 * (p : ℤ)) + 3 * (p : ℤ) ^ 2) / 2)
              (paramYPos p) *
            thetaBracket (-1 : ℤˣ) (3 * (k : ℤ) * n * (p : ℤ) +
              (n * (2 * A - 3 * (p : ℤ)) - m * (2 * B - 3 * (p : ℤ)) + 3 * (p : ℤ) ^ 2) / 2)
              (paramYPos p)) := by
  rw [LaurentSeries.thetaBracket_liuYang m n p hmn hcop (1 : ℤˣ) (1 : ℤˣ) A B (3 * p),
    show ((3 * p : ℕ+) : ℤ) = 3 * (p : ℤ) by push_cast; rfl,
    show (3 * p) * p = paramYPos p by rw [paramYPos_def]]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [one_zpow, mul_one, Units.val_one]
  rw [mul_assoc, show 3 * (p : ℤ) * (k : ℤ) * m = 3 * (k : ℤ) * m * (p : ℤ) by ring,
    show 3 * (p : ℤ) * (k : ℤ) * n = 3 * (k : ℤ) * n * (p : ℤ) by ring,
    show 3 * (p : ℤ) * (p : ℤ) = 3 * (p : ℤ) ^ 2 by ring]

section LiuYangAnalytic
variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma hasAbs_theta3p {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (p : ℕ+) (e : ℤ) :
    HasAbsLaurentSum (thetaBracket (-1 : ℤˣ) e (3 * p)) q
      (QSeries.thetaBracket (-q ^ e) (q ^ (3 * (p : ℕ)))) := by
  have h := hasAbsLaurentSum_thetaBracket hq hq0 (-1 : ℤˣ) e (3 * p)
  rwa [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
    show ((3 * p : ℕ+) : ℕ) = 3 * (p : ℕ) by push_cast; rfl] at h

/-- Analytic Liu--Yang two-square identity for `‖q‖ < 1`, `q ≠ 0`, `u ≠ 0`, `v ≠ 0`. -/
theorem liuYang_two_square {q u v : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hcop : IsCoprime m n) :
    QSeries.thetaBracket (-u * q) (q ^ 2) * QSeries.thetaBracket (-v * q) (q ^ 2) =
      ∑ k ∈ Finset.range (p : ℕ), q ^ (k ^ 2) * u ^ k *
        QSeries.thetaBracket (-u ^ m * v ^ n * q ^ (2 * (k : ℤ) * m + (p : ℤ)))
          (q ^ (2 * (p : ℕ))) *
        QSeries.thetaBracket (-u ^ n * v ^ (-m) * q ^ (2 * (k : ℤ) * n + (p : ℤ)))
          (q ^ (2 * (p : ℕ))) :=
  QSeries.thetaBracket_liuYang hq hq0 hu hv m n p hmn hcop

/-- Factored analytic theta-difference decomposition of $Q(q^{b m}, q^p) Q(q^{b n}, q^p)$. -/
theorem quintupleProd_pair_eq_mul_sub {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (p : ℕ+) (m n b : ℤ) :
    quintupleProd (q ^ (b * m)) (q ^ (p : ℕ)) * quintupleProd (q ^ (b * n)) (q ^ (p : ℕ)) =
      (QSeries.thetaBracket (-q ^ ((p : ℤ) + 3 * b * m)) (q ^ (3 * (p : ℕ))) -
          q ^ (b * m) * QSeries.thetaBracket (-q ^ ((p : ℤ) - 3 * b * m)) (q ^ (3 * (p : ℕ)))) *
        (QSeries.thetaBracket (-q ^ ((p : ℤ) + 3 * b * n)) (q ^ (3 * (p : ℕ))) -
          q ^ (b * n) * QSeries.thetaBracket (-q ^ ((p : ℤ) - 3 * b * n)) (q ^ (3 * (p : ℕ)))) := by
  have h1 := quintuplePairSeries_eq_mul_sub p m n b ▸
    hasAbsLaurentSum_quintuplePairSeries hq hq0 p m n b
  have hs (e : ℤ) : HasAbsLaurentSum (single e 1) q (q ^ e) := by
    simpa using hasAbsLaurentSum_single e 1 q
  have hT := hasAbs_theta3p hq hq0 p
  exact h1.2.unique (hasAbsLaurentSum_mul hq0
    (hasAbsLaurentSum_sub (hT ((p : ℤ) + 3 * b * m))
      (hasAbsLaurentSum_mul hq0 (hs (b * m)) (hT ((p : ℤ) - 3 * b * m))))
    (hasAbsLaurentSum_sub (hT ((p : ℤ) + 3 * b * n))
      (hasAbsLaurentSum_mul hq0 (hs (b * n)) (hT ((p : ℤ) - 3 * b * n))))).2

/-- Expanded four-term analytic theta-bracket identity for $Q(q^{b m}, q^p) Q(q^{b n}, q^p)$. -/
theorem quintupleProd_pair_eq_four_theta {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (p : ℕ+) (m n b : ℤ) :
    quintupleProd (q ^ (b * m)) (q ^ (p : ℕ)) * quintupleProd (q ^ (b * n)) (q ^ (p : ℕ)) =
      QSeries.thetaBracket (-q ^ (3 * b * m + (p : ℤ))) (q ^ (3 * (p : ℕ))) *
          QSeries.thetaBracket (-q ^ (3 * b * n + (p : ℤ))) (q ^ (3 * (p : ℕ))) -
        q ^ (b * n) * (QSeries.thetaBracket (-q ^ (3 * b * m + (p : ℤ))) (q ^ (3 * (p : ℕ))) *
          QSeries.thetaBracket (-q ^ (3 * b * n + 2 * (p : ℤ))) (q ^ (3 * (p : ℕ)))) -
        q ^ (b * m) * (QSeries.thetaBracket (-q ^ (3 * b * m + 2 * (p : ℤ))) (q ^ (3 * (p : ℕ))) *
          QSeries.thetaBracket (-q ^ (3 * b * n + (p : ℤ))) (q ^ (3 * (p : ℕ)))) +
        q ^ (b * m + b * n) * (QSeries.thetaBracket (-q ^ (3 * b * m + 2 * (p : ℤ)))
          (q ^ (3 * (p : ℕ))) * QSeries.thetaBracket (-q ^ (3 * b * n + 2 * (p : ℤ)))
            (q ^ (3 * (p : ℕ)))) := by
  have h1 := quintuplePairSeries_eq_four_theta p m n b ▸
    hasAbsLaurentSum_quintuplePairSeries hq hq0 p m n b
  have hs (e : ℤ) : HasAbsLaurentSum (single e 1) q (q ^ e) := by
    simpa using hasAbsLaurentSum_single e 1 q
  have hT := hasAbs_theta3p hq hq0 p
  exact h1.2.unique (hasAbsLaurentSum_add (hasAbsLaurentSum_sub (hasAbsLaurentSum_sub
      (hasAbsLaurentSum_mul hq0 (hT (3 * b * m + (p : ℤ))) (hT (3 * b * n + (p : ℤ))))
      (hasAbsLaurentSum_mul hq0 (hs (b * n)) (hasAbsLaurentSum_mul hq0
        (hT (3 * b * m + (p : ℤ))) (hT (3 * b * n + 2 * (p : ℤ))))))
    (hasAbsLaurentSum_mul hq0 (hs (b * m)) (hasAbsLaurentSum_mul hq0
      (hT (3 * b * m + 2 * (p : ℤ))) (hT (3 * b * n + (p : ℤ))))))
    (hasAbsLaurentSum_mul hq0 (hs (b * m + b * n)) (hasAbsLaurentSum_mul hq0
      (hT (3 * b * m + 2 * (p : ℤ))) (hT (3 * b * n + 2 * (p : ℤ)))))).2

/-- Analytic `tsum` expansion of $\sum_{t \in \mathbb{Z}} a_t q^t$ into four theta products. -/
theorem tsum_coeffA_eq_four_theta {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (p : ℕ+) (m n b : ℤ) :
    (∑' t : ℤ, (coeffA p m n b t : 𝕜) * q ^ t) =
      QSeries.thetaBracket (-q ^ (3 * b * m + (p : ℤ))) (q ^ (3 * (p : ℕ))) *
          QSeries.thetaBracket (-q ^ (3 * b * n + (p : ℤ))) (q ^ (3 * (p : ℕ))) -
        q ^ (b * n) * (QSeries.thetaBracket (-q ^ (3 * b * m + (p : ℤ))) (q ^ (3 * (p : ℕ))) *
          QSeries.thetaBracket (-q ^ (3 * b * n + 2 * (p : ℤ))) (q ^ (3 * (p : ℕ)))) -
        q ^ (b * m) * (QSeries.thetaBracket (-q ^ (3 * b * m + 2 * (p : ℤ))) (q ^ (3 * (p : ℕ))) *
          QSeries.thetaBracket (-q ^ (3 * b * n + (p : ℤ))) (q ^ (3 * (p : ℕ)))) +
        q ^ (b * m + b * n) * (QSeries.thetaBracket (-q ^ (3 * b * m + 2 * (p : ℤ)))
          (q ^ (3 * (p : ℕ))) * QSeries.thetaBracket (-q ^ (3 * b * n + 2 * (p : ℤ)))
            (q ^ (3 * (p : ℕ)))) := by
  rw [tsum_coeffA_eq hq hq0 p m n b, quintupleProd_pair_eq_four_theta hq hq0 p m n b]

/-- Analytic Liu--Yang specialization in base $q^{3 p}$ for $p = m^2 + n^2$, $\gcd(m, n) = 1$. -/
theorem thetaBracket_liuYang_three_p_zpow {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (p : ℕ+) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hcop : IsCoprime m n) (A B : ℤ) :
    QSeries.thetaBracket (-q ^ A) (q ^ (3 * (p : ℕ))) *
        QSeries.thetaBracket (-q ^ B) (q ^ (3 * (p : ℕ))) =
      ∑ k ∈ Finset.range (p : ℕ),
        q ^ ((k : ℤ) * A + 3 * (p : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) / 2)) *
          (QSeries.thetaBracket (-q ^ (3 * (k : ℤ) * m * (p : ℤ) +
              (m * (2 * A - 3 * (p : ℤ)) + n * (2 * B - 3 * (p : ℤ)) + 3 * (p : ℤ) ^ 2) / 2))
              (q ^ (paramYPos p : ℕ)) *
            QSeries.thetaBracket (-q ^ (3 * (k : ℤ) * n * (p : ℤ) +
              (n * (2 * A - 3 * (p : ℤ)) - m * (2 * B - 3 * (p : ℤ)) + 3 * (p : ℤ) ^ 2) / 2))
              (q ^ (paramYPos p : ℕ))) := by
  have h := QSeries.thetaBracket_liuYang_zpow hq hq0 m n p hmn hcop A B (3 * p)
  rw [show ((3 * p : ℕ+) : ℕ) = 3 * (p : ℕ) by push_cast; rfl,
    show (3 * p) * p = paramYPos p by rw [paramYPos_def],
    show ((3 * (p : ℕ) : ℕ) : ℤ) = 3 * (p : ℤ) by push_cast; rfl] at h
  rw [h]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, show 3 * (p : ℤ) * (k : ℤ) * m = 3 * (k : ℤ) * m * (p : ℤ) by ring,
    show 3 * (p : ℤ) * (k : ℤ) * n = 3 * (k : ℤ) * n * (p : ℤ) by ring,
    show 3 * (p : ℤ) * (p : ℤ) = 3 * (p : ℤ) ^ 2 by ring]

end LiuYangAnalytic

/-! ### Part 3: Four Theta-Pair Expansions and Modulo-$p$ Periodicity -/

/-- Summand $X^{\gamma_k} \langle -X^{\alpha_k}, -X^{\beta_k}; X^y \rangle_\infty$. -/
noncomputable def summandCA (p : ℕ+) (m n b k : ℤ) : ℤ⸨X⸩ :=
  single (paramGamma p m b k) 1 * (thetaBracket (-1 : ℤˣ) (paramAlpha p m n b k) (paramYPos p) *
    thetaBracket (-1 : ℤˣ) (paramBeta p m n k) (paramYPos p))
/-- Definitional unfolding of `summandCA`. -/
theorem summandCA_def (p : ℕ+) (m n b k : ℤ) : summandCA p m n b k =
    single (paramGamma p m b k) 1 * (thetaBracket (-1 : ℤˣ) (paramAlpha p m n b k) (paramYPos p) *
      thetaBracket (-1 : ℤˣ) (paramBeta p m n k) (paramYPos p)) := by rfl

/-- Summand $X^{\gamma_k} \langle -X^{\alpha_k + n p}, -X^{\beta_k - m p}; X^y \rangle_\infty$. -/
noncomputable def summandCB (p : ℕ+) (m n b k : ℤ) : ℤ⸨X⸩ :=
  single (paramGamma p m b k) 1 *
    (thetaBracket (-1 : ℤˣ) (paramAlpha p m n b k + n * (p : ℤ)) (paramYPos p) *
      thetaBracket (-1 : ℤˣ) (paramBeta p m n k - m * (p : ℤ)) (paramYPos p))
/-- Definitional unfolding of `summandCB`. -/
theorem summandCB_def (p : ℕ+) (m n b k : ℤ) : summandCB p m n b k =
    single (paramGamma p m b k) 1 *
      (thetaBracket (-1 : ℤˣ) (paramAlpha p m n b k + n * (p : ℤ)) (paramYPos p) *
        thetaBracket (-1 : ℤˣ) (paramBeta p m n k - m * (p : ℤ)) (paramYPos p)) := by rfl

/-- Summand $X^{\gamma_k + p k} \langle -X^{\alpha_k + m p}, -X^{\beta_k + n p}; X^y \rangle$. -/
noncomputable def summandCC (p : ℕ+) (m n b k : ℤ) : ℤ⸨X⸩ :=
  single (paramGamma p m b k + (p : ℤ) * k) 1 *
    (thetaBracket (-1 : ℤˣ) (paramAlpha p m n b k + m * (p : ℤ)) (paramYPos p) *
      thetaBracket (-1 : ℤˣ) (paramBeta p m n k + n * (p : ℤ)) (paramYPos p))
/-- Definitional unfolding of `summandCC`. -/
theorem summandCC_def (p : ℕ+) (m n b k : ℤ) : summandCC p m n b k =
    single (paramGamma p m b k + (p : ℤ) * k) 1 *
      (thetaBracket (-1 : ℤˣ) (paramAlpha p m n b k + m * (p : ℤ)) (paramYPos p) *
        thetaBracket (-1 : ℤˣ) (paramBeta p m n k + n * (p : ℤ)) (paramYPos p)) := by rfl

/-- Summand $X^{\gamma_k + p k} \langle -X^{\alpha_k + (m+n)p}, -X^{\beta_k - (m-n)p}; X^y
\rangle$. -/
noncomputable def summandCD (p : ℕ+) (m n b k : ℤ) : ℤ⸨X⸩ :=
  single (paramGamma p m b k + (p : ℤ) * k) 1 *
    (thetaBracket (-1 : ℤˣ) (paramAlpha p m n b k + (m + n) * (p : ℤ)) (paramYPos p) *
      thetaBracket (-1 : ℤˣ) (paramBeta p m n k - (m - n) * (p : ℤ)) (paramYPos p))
/-- Definitional unfolding of `summandCD`. -/
theorem summandCD_def (p : ℕ+) (m n b k : ℤ) : summandCD p m n b k =
    single (paramGamma p m b k + (p : ℤ) * k) 1 *
      (thetaBracket (-1 : ℤˣ) (paramAlpha p m n b k + (m + n) * (p : ℤ)) (paramYPos p) *
        thetaBracket (-1 : ℤˣ) (paramBeta p m n k - (m - n) * (p : ℤ)) (paramYPos p)) := by rfl

private lemma exp_liuYang_pair (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (b δ₁ δ₂ k : ℤ) :
    k * (3 * b * m + (1 + δ₁) * (p : ℤ)) + 3 * (p : ℤ) * (k * (k - 1) / 2) =
        paramGamma p m b k + δ₁ * (p : ℤ) * k ∧
      3 * k * m * (p : ℤ) + (m * (2 * (3 * b * m + (1 + δ₁) * (p : ℤ)) - 3 * (p : ℤ)) +
          n * (2 * (3 * b * n + (1 + δ₂) * (p : ℤ)) - 3 * (p : ℤ)) + 3 * (p : ℤ) ^ 2) / 2 =
        paramAlpha p m n b k + (δ₁ * m + δ₂ * n) * (p : ℤ) ∧
      3 * k * n * (p : ℤ) + (n * (2 * (3 * b * m + (1 + δ₁) * (p : ℤ)) - 3 * (p : ℤ)) -
          m * (2 * (3 * b * n + (1 + δ₂) * (p : ℤ)) - 3 * (p : ℤ)) + 3 * (p : ℤ) ^ 2) / 2 =
        paramBeta p m n k + (δ₁ * n - δ₂ * m) * (p : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · have ht := Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd
    have hg := two_mul_paramGamma p m b k
    linarith [show 2 * (k * (3 * b * m + (1 + δ₁) * (p : ℤ)) + 3 * (p : ℤ) * (k * (k - 1) / 2)) =
      2 * (paramGamma p m b k + δ₁ * (p : ℤ) * k) by linear_combination 3 * (p : ℤ) * ht - hg]
  · have h1 := two_mul_paramAlpha hmn b k
    have hN : m * (2 * (3 * b * m + (1 + δ₁) * (p : ℤ)) - 3 * (p : ℤ)) +
        n * (2 * (3 * b * n + (1 + δ₂) * (p : ℤ)) - 3 * (p : ℤ)) + 3 * (p : ℤ) ^ 2 =
        (3 * (p : ℤ) - m - n) * (p : ℤ) + 2 * (3 * b * (p : ℤ) + (δ₁ * m + δ₂ * n) * (p : ℤ)) := by
      linear_combination -6 * b * hmn
    linarith [Int.mul_ediv_cancel' (hN ▸ dvd_add (two_dvd_three_mul_sub_sum hmn)
      (dvd_mul_right 2 _))]
  · have h2 := two_mul_paramBeta hmn k
    have hN : n * (2 * (3 * b * m + (1 + δ₁) * (p : ℤ)) - 3 * (p : ℤ)) -
        m * (2 * (3 * b * n + (1 + δ₂) * (p : ℤ)) - 3 * (p : ℤ)) + 3 * (p : ℤ) ^ 2 =
        (3 * (p : ℤ) + m - n) * (p : ℤ) + 2 * ((δ₁ * n - δ₂ * m) * (p : ℤ)) := by ring
    linarith [Int.mul_ediv_cancel' (hN ▸ dvd_add (two_dvd_three_mul_add_sub hmn)
      (dvd_mul_right 2 _))]

/-- First formal Liu--Yang theta-pair expansion. -/
theorem expansion_ca (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hcop : IsCoprime m n)
    (b : ℤ) : thetaBracket (-1 : ℤˣ) (3 * b * m + (p : ℤ)) (3 * p) *
      thetaBracket (-1 : ℤˣ) (3 * b * n + (p : ℤ)) (3 * p) =
      ∑ k ∈ Finset.range (p : ℕ), summandCA p m n b k := by
  rw [show 3 * b * m + (p : ℤ) = 3 * b * m + (1 + 0) * (p : ℤ) by ring,
    show 3 * b * n + (p : ℤ) = 3 * b * n + (1 + 0) * (p : ℤ) by ring,
    thetaBracket_liuYang_three_p p hmn hcop]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨hg, ha, hb⟩ := exp_liuYang_pair p hmn b 0 0 k; rw [hg, ha, hb, summandCA_def]; simp

/-- Second formal Liu--Yang theta-pair expansion. -/
theorem expansion_cb (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hcop : IsCoprime m n)
    (b : ℤ) : thetaBracket (-1 : ℤˣ) (3 * b * m + (p : ℤ)) (3 * p) *
      thetaBracket (-1 : ℤˣ) (3 * b * n + 2 * (p : ℤ)) (3 * p) =
      ∑ k ∈ Finset.range (p : ℕ), summandCB p m n b k := by
  rw [show 3 * b * m + (p : ℤ) = 3 * b * m + (1 + 0) * (p : ℤ) by ring,
    show 3 * b * n + 2 * (p : ℤ) = 3 * b * n + (1 + 1) * (p : ℤ) by ring,
    thetaBracket_liuYang_three_p p hmn hcop]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨hg, ha, hb⟩ := exp_liuYang_pair p hmn b 0 1 k
  rw [hg, ha, hb, summandCB_def]; simp [sub_eq_add_neg, neg_mul]

/-- Third formal Liu--Yang theta-pair expansion. -/
theorem expansion_cc (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hcop : IsCoprime m n)
    (b : ℤ) : thetaBracket (-1 : ℤˣ) (3 * b * m + 2 * (p : ℤ)) (3 * p) *
      thetaBracket (-1 : ℤˣ) (3 * b * n + (p : ℤ)) (3 * p) =
      ∑ k ∈ Finset.range (p : ℕ), summandCC p m n b k := by
  rw [show 3 * b * m + 2 * (p : ℤ) = 3 * b * m + (1 + 1) * (p : ℤ) by ring,
    show 3 * b * n + (p : ℤ) = 3 * b * n + (1 + 0) * (p : ℤ) by ring,
    thetaBracket_liuYang_three_p p hmn hcop]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨hg, ha, hb⟩ := exp_liuYang_pair p hmn b 1 0 k; rw [hg, ha, hb, summandCC_def]; simp

/-- Fourth formal Liu--Yang theta-pair expansion. -/
theorem expansion_cd (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hcop : IsCoprime m n)
    (b : ℤ) : thetaBracket (-1 : ℤˣ) (3 * b * m + 2 * (p : ℤ)) (3 * p) *
      thetaBracket (-1 : ℤˣ) (3 * b * n + 2 * (p : ℤ)) (3 * p) =
      ∑ k ∈ Finset.range (p : ℕ), summandCD p m n b k := by
  rw [show 3 * b * m + 2 * (p : ℤ) = 3 * b * m + (1 + 1) * (p : ℤ) by ring,
    show 3 * b * n + 2 * (p : ℤ) = 3 * b * n + (1 + 1) * (p : ℤ) by ring,
    thetaBracket_liuYang_three_p p hmn hcop]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨hg, ha, hb⟩ := exp_liuYang_pair p hmn b 1 1 k
  rw [hg, ha, hb, summandCD_def, one_mul, one_mul, one_mul,
    show paramBeta p m n k - (m - n) * (p : ℤ) = paramBeta p m n k + (n - m) * (p : ℤ) by ring]

section ExpansionsAnalytic
variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Analytic counterpart of `expansion_ca` for `‖q‖ < 1` and `q ≠ 0`. -/
theorem expansion_ca_zpow {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (p : ℕ+) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hcop : IsCoprime m n) (b : ℤ) :
    QSeries.thetaBracket (-q ^ (3 * b * m + (p : ℤ))) (q ^ (3 * (p : ℕ))) *
        QSeries.thetaBracket (-q ^ (3 * b * n + (p : ℤ))) (q ^ (3 * (p : ℕ))) =
      ∑ k ∈ Finset.range (p : ℕ), q ^ paramGamma p m b k *
        (QSeries.thetaBracket (-q ^ paramAlpha p m n b k) (q ^ (paramYPos p : ℕ)) *
          QSeries.thetaBracket (-q ^ paramBeta p m n k) (q ^ (paramYPos p : ℕ))) := by
  rw [show 3 * b * m + (p : ℤ) = 3 * b * m + (1 + 0) * (p : ℤ) by ring,
    show 3 * b * n + (p : ℤ) = 3 * b * n + (1 + 0) * (p : ℤ) by ring,
    thetaBracket_liuYang_three_p_zpow hq hq0 p hmn hcop]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨hg, ha, hb⟩ := exp_liuYang_pair p hmn b 0 0 k; rw [hg, ha, hb]; simp

/-- Analytic counterpart of `expansion_cb` for `‖q‖ < 1` and `q ≠ 0`. -/
theorem expansion_cb_zpow {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (p : ℕ+) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hcop : IsCoprime m n) (b : ℤ) :
    QSeries.thetaBracket (-q ^ (3 * b * m + (p : ℤ))) (q ^ (3 * (p : ℕ))) *
        QSeries.thetaBracket (-q ^ (3 * b * n + 2 * (p : ℤ))) (q ^ (3 * (p : ℕ))) =
      ∑ k ∈ Finset.range (p : ℕ), q ^ paramGamma p m b k *
        (QSeries.thetaBracket (-q ^ (paramAlpha p m n b k + n * (p : ℤ)))
          (q ^ (paramYPos p : ℕ)) * QSeries.thetaBracket
            (-q ^ (paramBeta p m n k - m * (p : ℤ))) (q ^ (paramYPos p : ℕ))) := by
  rw [show 3 * b * m + (p : ℤ) = 3 * b * m + (1 + 0) * (p : ℤ) by ring,
    show 3 * b * n + 2 * (p : ℤ) = 3 * b * n + (1 + 1) * (p : ℤ) by ring,
    thetaBracket_liuYang_three_p_zpow hq hq0 p hmn hcop]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨hg, ha, hb⟩ := exp_liuYang_pair p hmn b 0 1 k
  rw [hg, ha, hb]; simp [sub_eq_add_neg, neg_mul]

/-- Analytic counterpart of `expansion_cc` for `‖q‖ < 1` and `q ≠ 0`. -/
theorem expansion_cc_zpow {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (p : ℕ+) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hcop : IsCoprime m n) (b : ℤ) :
    QSeries.thetaBracket (-q ^ (3 * b * m + 2 * (p : ℤ))) (q ^ (3 * (p : ℕ))) *
        QSeries.thetaBracket (-q ^ (3 * b * n + (p : ℤ))) (q ^ (3 * (p : ℕ))) =
      ∑ k ∈ Finset.range (p : ℕ), q ^ (paramGamma p m b k + (p : ℤ) * k) *
        (QSeries.thetaBracket (-q ^ (paramAlpha p m n b k + m * (p : ℤ)))
          (q ^ (paramYPos p : ℕ)) * QSeries.thetaBracket
            (-q ^ (paramBeta p m n k + n * (p : ℤ))) (q ^ (paramYPos p : ℕ))) := by
  rw [show 3 * b * m + 2 * (p : ℤ) = 3 * b * m + (1 + 1) * (p : ℤ) by ring,
    show 3 * b * n + (p : ℤ) = 3 * b * n + (1 + 0) * (p : ℤ) by ring,
    thetaBracket_liuYang_three_p_zpow hq hq0 p hmn hcop]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨hg, ha, hb⟩ := exp_liuYang_pair p hmn b 1 0 k; rw [hg, ha, hb]; simp

/-- Analytic counterpart of `expansion_cd` for `‖q‖ < 1` and `q ≠ 0`. -/
theorem expansion_cd_zpow {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (p : ℕ+) {m n : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hcop : IsCoprime m n) (b : ℤ) :
    QSeries.thetaBracket (-q ^ (3 * b * m + 2 * (p : ℤ))) (q ^ (3 * (p : ℕ))) *
        QSeries.thetaBracket (-q ^ (3 * b * n + 2 * (p : ℤ))) (q ^ (3 * (p : ℕ))) =
      ∑ k ∈ Finset.range (p : ℕ), q ^ (paramGamma p m b k + (p : ℤ) * k) *
        (QSeries.thetaBracket (-q ^ (paramAlpha p m n b k + (m + n) * (p : ℤ)))
          (q ^ (paramYPos p : ℕ)) * QSeries.thetaBracket
            (-q ^ (paramBeta p m n k - (m - n) * (p : ℤ))) (q ^ (paramYPos p : ℕ))) := by
  rw [show 3 * b * m + 2 * (p : ℤ) = 3 * b * m + (1 + 1) * (p : ℤ) by ring,
    show 3 * b * n + 2 * (p : ℤ) = 3 * b * n + (1 + 1) * (p : ℤ) by ring,
    thetaBracket_liuYang_three_p_zpow hq hq0 p hmn hcop]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨hg, ha, hb⟩ := exp_liuYang_pair p hmn b 1 1 k
  rw [hg, ha, hb, one_mul, one_mul, one_mul,
    show paramBeta p m n k - (m - n) * (p : ℤ) = paramBeta p m n k + (n - m) * (p : ℤ) by ring]

end ExpansionsAnalytic

private lemma shifted_summand_add_p (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (b u v : ℤ) (e : ℤ → ℤ) (he : ∀ k : ℤ, e (k + (p : ℤ)) - e k =
      paramGamma p m b (k + (p : ℤ)) - paramGamma p m b k + (m * u + n * v) * (p : ℤ)) (k : ℤ) :
    single (e (k + (p : ℤ))) 1 *
        (thetaBracket (-1 : ℤˣ) (paramAlpha p m n b (k + (p : ℤ)) + u * (p : ℤ)) (paramYPos p) *
          thetaBracket (-1 : ℤˣ) (paramBeta p m n (k + (p : ℤ)) + v * (p : ℤ)) (paramYPos p)) =
      single (e k) 1 *
        (thetaBracket (-1 : ℤˣ) (paramAlpha p m n b k + u * (p : ℤ)) (paramYPos p) *
          thetaBracket (-1 : ℤˣ) (paramBeta p m n k + v * (p : ℤ)) (paramYPos p)) := by
  rw [show paramAlpha p m n b (k + (p : ℤ)) + u * (p : ℤ) =
        (paramAlpha p m n b k + u * (p : ℤ)) + m * paramY p by rw [paramAlpha_add_p hmn b k]; ring,
    show paramBeta p m n (k + (p : ℤ)) + v * (p : ℤ) =
        (paramBeta p m n k + v * (p : ℤ)) + n * paramY p by rw [paramBeta_add_p hmn k]; ring,
    thetaBracket_neg_shift_paramSigma, thetaBracket_neg_shift_paramSigma]
  set T₁ := thetaBracket (-1 : ℤˣ) (paramAlpha p m n b k + u * (p : ℤ)) (paramYPos p)
  set T₂ := thetaBracket (-1 : ℤˣ) (paramBeta p m n k + v * (p : ℤ)) (paramYPos p)
  set E₁ := -m * (paramAlpha p m n b k + u * (p : ℤ)) - paramSigma p m
  set E₂ := -n * (paramBeta p m n k + v * (p : ℤ)) - paramSigma p n
  rw [show single (e (k + (p : ℤ))) (1 : ℤ) * ((single E₁ 1 * T₁) * (single E₂ 1 * T₂)) =
      (single (e (k + (p : ℤ))) (1 : ℤ) * single E₁ 1 * single E₂ 1) * (T₁ * T₂) by ring,
    HahnSeries.single_mul_single, mul_one, HahnSeries.single_mul_single, mul_one]
  suffices hE : e (k + (p : ℤ)) + E₁ + E₂ = e k by rw [hE]
  have hg1 := two_mul_paramGamma p m b (k + (p : ℤ)); have hg0 := two_mul_paramGamma p m b k
  have ha := two_mul_paramAlpha hmn b k; have hb := two_mul_paramBeta hmn k
  have hsm := paramY_def p ▸ two_mul_paramSigma p m
  have hsn := paramY_def p ▸ two_mul_paramSigma p n; have hek := he k
  linarith [show 2 * (e (k + (p : ℤ)) + E₁ + E₂) = 2 * e k by
    dsimp only [E₁, E₂]; linear_combination 2 * hek + hg1 - hg0 - m * ha - hsm - n * hb - hsn +
      (p : ℤ) * (3 * (p : ℤ) + 6 * k - 1) * hmn]

private lemma eq_of_add_period {α : Type*} {f : ℤ → α} {d : ℤ}
    (hadd : ∀ k : ℤ, f (k + d) = f k) {k₁ k₂ : ℤ} (hmod : k₁ ≡ k₂ [ZMOD d]) : f k₁ = f k₂ := by
  have hnat (a : ℤ) (n : ℕ) : f (a + d * (n : ℤ)) = f a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, show a + d * ((n : ℤ) + 1) = (a + d * (n : ℤ)) + d by ring, hadd, ih]
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod.symm
  rcases le_or_gt 0 t with ht0 | htn
  · rw [show k₁ = k₂ + d * (t.toNat : ℤ) by rw [Int.toNat_of_nonneg ht0]; linarith, hnat]
  · rw [← hnat k₁ (-t).toNat, Int.toNat_of_nonneg (by omega), show k₁ + d * (-t) = k₂ by linarith]

/-- Invariance of `summandCA` under $k \mapsto k + p$ when $p = m^2 + n^2$. -/
theorem summandCA_add_p (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (b k : ℤ) :
    summandCA p m n b (k + (p : ℤ)) = summandCA p m n b k := by
  simpa [summandCA_def] using
    shifted_summand_add_p p hmn b 0 0 (paramGamma p m b) (fun _ ↦ by ring) k
/-- Invariance of `summandCA` under $k \mapsto k - p$ when $p = m^2 + n^2$. -/
theorem summandCA_sub_p (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (b k : ℤ) :
    summandCA p m n b (k - (p : ℤ)) = summandCA p m n b k := by
  rw [← summandCA_add_p p hmn b (k - (p : ℤ)), sub_add_cancel]
/-- Congruence invariance of `summandCA` modulo $p$ when $p = m^2 + n^2$. -/
theorem summandCA_modEq (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (b : ℤ)
    {k₁ k₂ : ℤ} (hk : k₁ ≡ k₂ [ZMOD (p : ℤ)]) : summandCA p m n b k₁ = summandCA p m n b k₂ :=
  eq_of_add_period (summandCA_add_p p hmn b) hk

/-- Invariance of `summandCB` under $k \mapsto k + p$ when $p = m^2 + n^2$. -/
theorem summandCB_add_p (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (b k : ℤ) :
    summandCB p m n b (k + (p : ℤ)) = summandCB p m n b k := by
  simpa [summandCB_def, sub_eq_add_neg, neg_mul] using
    shifted_summand_add_p p hmn b n (-m) (paramGamma p m b) (fun _ ↦ by ring) k
/-- Invariance of `summandCB` under $k \mapsto k - p$ when $p = m^2 + n^2$. -/
theorem summandCB_sub_p (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (b k : ℤ) :
    summandCB p m n b (k - (p : ℤ)) = summandCB p m n b k := by
  rw [← summandCB_add_p p hmn b (k - (p : ℤ)), sub_add_cancel]
/-- Congruence invariance of `summandCB` modulo $p$ when $p = m^2 + n^2$. -/
theorem summandCB_modEq (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (b : ℤ)
    {k₁ k₂ : ℤ} (hk : k₁ ≡ k₂ [ZMOD (p : ℤ)]) : summandCB p m n b k₁ = summandCB p m n b k₂ :=
  eq_of_add_period (summandCB_add_p p hmn b) hk

/-- Invariance of `summandCC` under $k \mapsto k + p$ when $p = m^2 + n^2$. -/
theorem summandCC_add_p (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (b k : ℤ) :
    summandCC p m n b (k + (p : ℤ)) = summandCC p m n b k := by
  rw [summandCC_def, summandCC_def]
  exact shifted_summand_add_p p hmn b m n (fun j ↦ paramGamma p m b j + (p : ℤ) * j)
    (fun _ ↦ by linear_combination (p : ℤ) * hmn) k
/-- Invariance of `summandCC` under $k \mapsto k - p$ when $p = m^2 + n^2$. -/
theorem summandCC_sub_p (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (b k : ℤ) :
    summandCC p m n b (k - (p : ℤ)) = summandCC p m n b k := by
  rw [← summandCC_add_p p hmn b (k - (p : ℤ)), sub_add_cancel]
/-- Congruence invariance of `summandCC` modulo $p$ when $p = m^2 + n^2$. -/
theorem summandCC_modEq (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (b : ℤ)
    {k₁ k₂ : ℤ} (hk : k₁ ≡ k₂ [ZMOD (p : ℤ)]) : summandCC p m n b k₁ = summandCC p m n b k₂ :=
  eq_of_add_period (summandCC_add_p p hmn b) hk

/-- Invariance of `summandCD` under $k \mapsto k + p$ when $p = m^2 + n^2$. -/
theorem summandCD_add_p (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (b k : ℤ) :
    summandCD p m n b (k + (p : ℤ)) = summandCD p m n b k := by
  rw [summandCD_def, summandCD_def,
    show paramBeta p m n (k + (p : ℤ)) - (m - n) * (p : ℤ) =
      paramBeta p m n (k + (p : ℤ)) + -(m - n) * (p : ℤ) by ring,
    show paramBeta p m n k - (m - n) * (p : ℤ) =
      paramBeta p m n k + -(m - n) * (p : ℤ) by ring]
  exact shifted_summand_add_p p hmn b (m + n) (-(m - n))
    (fun j ↦ paramGamma p m b j + (p : ℤ) * j) (fun _ ↦ by linear_combination (p : ℤ) * hmn) k
/-- Invariance of `summandCD` under $k \mapsto k - p$ when $p = m^2 + n^2$. -/
theorem summandCD_sub_p (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (b k : ℤ) :
    summandCD p m n b (k - (p : ℤ)) = summandCD p m n b k := by
  rw [← summandCD_add_p p hmn b (k - (p : ℤ)), sub_add_cancel]
/-- Congruence invariance of `summandCD` modulo $p$ when $p = m^2 + n^2$. -/
theorem summandCD_modEq (p : ℕ+) {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (b : ℤ)
    {k₁ k₂ : ℤ} (hk : k₁ ≡ k₂ [ZMOD (p : ℤ)]) : summandCD p m n b k₁ = summandCD p m n b k₂ :=
  eq_of_add_period (summandCD_add_p p hmn b) hk

/-! ### Part 4: Key Dissection Lemma, Residue Support, and Boundary Counterexample -/

/-- Exact divisibility $p \mid \alpha_k$ whenever $p = m^2 + n^2$. -/
theorem dvd_paramAlpha {p : ℕ} {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (b k : ℤ) :
    (p : ℤ) ∣ paramAlpha p m n b k := by
  rw [paramAlpha_def, ediv_two_mul_right (by
    rw [show 3 * (p : ℤ) - m - n =
      2 * (p : ℤ) + m * (m - 1) + n * (n - 1) + ((p : ℤ) - m ^ 2 - n ^ 2) by ring,
      show (p : ℤ) - m ^ 2 - n ^ 2 = 0 by linarith, add_zero]
    exact dvd_add (dvd_add (dvd_mul_right 2 _) (Int.even_mul_pred_self m).two_dvd)
      (Int.even_mul_pred_self n).two_dvd)]
  exact ⟨3 * b + 3 * k * m + (3 * (p : ℤ) - m - n) / 2, by ring⟩

/-- Exact divisibility $p \mid \beta_k$ whenever $p = m^2 + n^2$. -/
theorem dvd_paramBeta {p : ℕ} {m n : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (k : ℤ) :
    (p : ℤ) ∣ paramBeta p m n k := by
  have h := dvd_paramAlpha (p := p) (m := -m) (n := n) (by rw [neg_sq]; exact hmn) 0 k
  have heq : 3 * k * -m * (p : ℤ) + (3 * (p : ℤ) - -m - n) * (p : ℤ) / 2 =
      paramBeta p m n k - 3 * k * (m + n) * (p : ℤ) := by rw [paramBeta_def, sub_neg_eq_add]; ring
  rw [paramAlpha_def, mul_zero, zero_mul, zero_add, heq] at h
  obtain ⟨c, hc⟩ := h; exact ⟨c + 3 * k * (m + n), by linarith⟩

private lemma six_dvd_one_add_mul_paramS_mul {p : ℕ} (hp2 : p % 2 = 1) {m μ : ℤ}
    (hμ : 3 * m * μ ≡ 1 [ZMOD p]) : (6 : ℤ) ∣ (1 + (p : ℤ) * paramS p m μ) * paramS p m μ := by
  set s := paramS p m μ; have hpZ : (p : ℤ) % 2 = 1 := by omega
  have h1ps : 1 + (p : ℤ) * s = 3 * (m * μ) := by linear_combination one_add_mul_paramS hμ
  have hev : (2 : ℤ) ∣ (1 + (p : ℤ) * s) * s := by
    rcases Int.emod_two_eq_zero_or_one s with hs0 | hs1
    · obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero hs0
      exact ⟨(1 + (p : ℤ) * (2 * c)) * c, by rw [hc]; ring⟩
    · obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero (show (1 + (p : ℤ) * s) % 2 = 0 by
        rw [Int.add_emod, Int.mul_emod, hpZ, hs1]; norm_num)
      exact ⟨c * s, by rw [hc]; ring⟩
  exact IsCoprime.mul_dvd (by decide) hev (⟨m * μ * s, by rw [h1ps]; ring⟩ : (3 : ℤ) ∣ _)

/-- Exact divisibility $p \mid \delta$ when $p$ is odd and $3 m \mu \equiv 1 \pmod p$. -/
theorem dvd_paramDelta {p : ℕ} (hp2 : p % 2 = 1) {m μ : ℤ} (hμ : 3 * m * μ ≡ 1 [ZMOD p])
    (n b : ℤ) : (p : ℤ) ∣ paramDelta p n b (paramS p m μ) := by
  obtain ⟨d, hd⟩ := six_dvd_one_add_mul_paramS_mul hp2 hμ
  rw [paramDelta_def, show (1 + (p : ℤ) * paramS p m μ) * (p : ℤ) ^ 2 * paramS p m μ =
      6 * (d * (p : ℤ) ^ 2) by linear_combination (p : ℤ) ^ 2 * hd,
    Int.mul_ediv_cancel_left _ (by decide : (6 : ℤ) ≠ 0)]
  exact ⟨-b * n * paramS p m μ + d * (p : ℤ), by ring⟩

/-- Exact divisibility $p \mid \xi$ when $p$ is odd and $3 m \mu \equiv 1 \pmod p$. -/
theorem dvd_paramXi {p : ℕ} (hp2 : p % 2 = 1) {m μ : ℤ} (hμ : 3 * m * μ ≡ 1 [ZMOD p]) (b κ : ℤ) :
    (p : ℤ) ∣ paramXi p m b (paramS p m μ) κ := by
  obtain ⟨d, hd⟩ := six_dvd_one_add_mul_paramS_mul hp2 hμ
  rw [paramXi_def, show (1 + (p : ℤ) * paramS p m μ) * (p : ℤ) ^ 2 * paramS p m μ =
      6 * (d * (p : ℤ) ^ 2) by linear_combination (p : ℤ) ^ 2 * hd,
    Int.mul_ediv_cancel_left _ (by decide : (6 : ℤ) ≠ 0)]
  exact ⟨-b * m * paramS p m μ - κ * (p : ℤ) * paramS p m μ + d * (p : ℤ), by ring⟩

private lemma exp_shift_cb {p : ℕ} (hp2 : p % 2 = 1) {m n μ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hμ : 3 * m * μ ≡ 1 [ZMOD p]) (b κ : ℤ) :
    b * n + paramGamma p m b (κ - n * μ) +
        (μ * (paramBeta p m n κ + m * paramS p m μ * (p : ℤ) ^ 2 - paramY p) - paramSigma p μ) =
      paramGamma p m b κ + paramDelta p n b (paramS p m μ) := by
  set s := paramS p m μ
  have hg1 := two_mul_paramGamma p m b (κ - n * μ); have hg0 := two_mul_paramGamma p m b κ
  have hb0 := two_mul_paramBeta hmn κ; have hsμ := paramY_def p ▸ two_mul_paramSigma p μ
  have hd := six_mul_paramDelta hp2 hμ n b; have hms := mul_paramS_eq hμ; rw [paramY_def]
  linarith [show 6 * (b * n + paramGamma p m b (κ - n * μ) +
      (μ * (paramBeta p m n κ + m * s * (p : ℤ) ^ 2 - 3 * (p : ℤ) ^ 2) - paramSigma p μ)) =
      6 * (paramGamma p m b κ + paramDelta p n b s) by
    linear_combination 3 * hg1 - 3 * hg0 + 3 * μ * hb0 - 3 * hsμ - hd -
      9 * μ ^ 2 * (p : ℤ) * hmn + (6 * b * n + (p : ℤ) * (3 * m * μ - (p : ℤ) * s)) * hms]

private lemma exp_shift_cc {p : ℕ} (hp2 : p % 2 = 1) {m μ : ℤ} (hμ : 3 * m * μ ≡ 1 [ZMOD p])
    (b κ : ℤ) : b * m + (paramGamma p m b (κ - m * μ) + (p : ℤ) * (κ - m * μ)) =
      paramGamma p m b κ + paramXi p m b (paramS p m μ) κ := by
  set s := paramS p m μ
  have hg1 := two_mul_paramGamma p m b (κ - m * μ); have hg0 := two_mul_paramGamma p m b κ
  have hx := six_mul_paramXi hp2 hμ b κ; have hms := mul_paramS_eq hμ
  linarith [show 6 * (b * m + (paramGamma p m b (κ - m * μ) + (p : ℤ) * (κ - m * μ))) =
      6 * (paramGamma p m b κ + paramXi p m b s κ) by
    linear_combination 3 * hg1 - 3 * hg0 - hx +
      (6 * b * m + 6 * κ * (p : ℤ) - (p : ℤ) * (3 * m * μ + (p : ℤ) * s)) * hms]

/-- Unconditional termwise identity rewriting the four shifted summands into `rComponentTerm`. -/
theorem rComponentTerm_eq_summands (p : ℕ+) (hp2 : (p : ℕ) % 2 = 1) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b κ : ℤ) :
    summandCA p m n b κ - single (b * n) 1 * summandCB p m n b (κ - n * μ) -
        single (b * m) 1 * summandCC p m n b (κ - m * μ) +
        single (b * m + b * n) 1 * summandCD p m n b (κ - m * μ - n * μ) =
      rComponentTerm p m n b (paramS p m μ) κ := by
  set s := paramS p m μ; have hms := mul_paramS_eq hμ
  have ha_cb : paramAlpha p m n b (κ - n * μ) + n * (p : ℤ) =
      paramAlpha p m n b κ - n * s * (p : ℤ) ^ 2 := by
    rw [paramAlpha_def, paramAlpha_def]; linear_combination n * (p : ℤ) * hms
  have hb_cb : paramBeta p m n (κ - n * μ) - m * (p : ℤ) =
      (paramBeta p m n κ + m * s * (p : ℤ) ^ 2) - μ * paramY p := by
    rw [paramBeta_def, paramBeta_def, paramY_def]
    linear_combination 3 * μ * (p : ℤ) * hmn - m * (p : ℤ) * hms
  have ha_cc : paramAlpha p m n b (κ - m * μ) + m * (p : ℤ) =
      paramAlpha p m n b κ - m * s * (p : ℤ) ^ 2 := by
    rw [paramAlpha_def, paramAlpha_def]; linear_combination m * (p : ℤ) * hms
  have hb_cc : paramBeta p m n (κ - m * μ) + n * (p : ℤ) =
      paramBeta p m n κ - n * s * (p : ℤ) ^ 2 := by
    rw [paramBeta_def, paramBeta_def]; linear_combination n * (p : ℤ) * hms
  have ha_cd : paramAlpha p m n b (κ - m * μ - n * μ) + (m + n) * (p : ℤ) =
      paramAlpha p m n b κ - m * s * (p : ℤ) ^ 2 - n * s * (p : ℤ) ^ 2 := by
    rw [paramAlpha_def, paramAlpha_def]; linear_combination (m + n) * (p : ℤ) * hms
  have hb_cd : paramBeta p m n (κ - m * μ - n * μ) - (m - n) * (p : ℤ) =
      (paramBeta p m n κ + m * s * (p : ℤ) ^ 2 - n * s * (p : ℤ) ^ 2) - μ * paramY p := by
    rw [paramBeta_def, paramBeta_def, paramY_def]
    linear_combination 3 * μ * (p : ℤ) * hmn - (m - n) * (p : ℤ) * hms
  have he_cd : (b * m + b * n) +
      (paramGamma p m b (κ - m * μ - n * μ) + (p : ℤ) * (κ - m * μ - n * μ)) +
      (μ * (paramBeta p m n κ + m * s * (p : ℤ) ^ 2 - n * s * (p : ℤ) ^ 2 - paramY p) -
        paramSigma p μ) = paramGamma p m b κ + paramDelta p n b s + paramXi p m b s κ := by
    linarith [exp_shift_cb hp2 hmn hμ b (κ - m * μ), exp_shift_cc hp2 hμ b κ,
      congrArg (μ * ·) hb_cc]
  have hs2 (e₁ e₂ : ℤ) (x : ℤ⸨X⸩) : single e₁ (1 : ℤ) * (single e₂ 1 * x) =
      single (e₁ + e₂) 1 * x := by rw [← mul_assoc, HahnSeries.single_mul_single, mul_one]
  have hs3 (e₁ e₂ e₃ : ℤ) (x y : ℤ⸨X⸩) :
      single e₁ (1 : ℤ) * (single e₂ 1 * (x * (single e₃ 1 * y))) =
        single (e₁ + e₂ + e₃) 1 * (x * y) := by
    rw [show single e₁ (1 : ℤ) * (single e₂ 1 * (x * (single e₃ 1 * y))) =
        (single e₁ (1 : ℤ) * single e₂ 1 * single e₃ 1) * (x * y) by ring,
      HahnSeries.single_mul_single, mul_one, HahnSeries.single_mul_single, mul_one]
  rw [summandCA_def, summandCB_def, summandCC_def, summandCD_def, rComponentTerm_def, ha_cb, hb_cb,
    ha_cc, hb_cc, ha_cd, hb_cd, thetaBracket_neg_sub_shift_paramSigma,
    thetaBracket_neg_sub_shift_paramSigma, hs3, hs2, hs3, exp_shift_cb hp2 hmn hμ b κ,
    exp_shift_cc hp2 hμ b κ, he_cd]

/-- Invariance of `rComponentTerm` under $\kappa \mapsto \kappa + p$. -/
theorem rComponentTerm_add_p (p : ℕ+) (hp2 : (p : ℕ) % 2 = 1) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b κ : ℤ) :
    rComponentTerm p m n b (paramS p m μ) (κ + (p : ℤ)) =
      rComponentTerm p m n b (paramS p m μ) κ := by
  have h4 : summandCD p m n b (κ + (p : ℤ) - m * μ - n * μ) =
      summandCD p m n b (κ - m * μ - n * μ) := by
    rw [show κ + (p : ℤ) - m * μ - n * μ = (κ - m * μ - n * μ) + (p : ℤ) by ring,
      summandCD_add_p p hmn]
  rw [← rComponentTerm_eq_summands p hp2 hmn hμ, ← rComponentTerm_eq_summands p hp2 hmn hμ, h4,
    summandCA_add_p p hmn,
    show κ + (p : ℤ) - n * μ = (κ - n * μ) + (p : ℤ) by ring, summandCB_add_p p hmn,
    show κ + (p : ℤ) - m * μ = (κ - m * μ) + (p : ℤ) by ring, summandCC_add_p p hmn]
/-- Invariance of `rComponentTerm` under $\kappa \mapsto \kappa - p$. -/
theorem rComponentTerm_sub_p (p : ℕ+) (hp2 : (p : ℕ) % 2 = 1) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b κ : ℤ) :
    rComponentTerm p m n b (paramS p m μ) (κ - (p : ℤ)) =
      rComponentTerm p m n b (paramS p m μ) κ := by
  rw [← rComponentTerm_add_p p hp2 hmn hμ b (κ - (p : ℤ)), sub_add_cancel]
/-- Congruence invariance of `rComponentTerm` modulo $p$. -/
theorem rComponentTerm_modEq (p : ℕ+) (hp2 : (p : ℕ) % 2 = 1) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b : ℤ)
    {κ₁ κ₂ : ℤ} (hκ : κ₁ ≡ κ₂ [ZMOD (p : ℤ)]) :
    rComponentTerm p m n b (paramS p m μ) κ₁ = rComponentTerm p m n b (paramS p m μ) κ₂ :=
  eq_of_add_period (rComponentTerm_add_p p hp2 hmn hμ b) hκ

private lemma sum_range_sub_of_modEq {M : Type*} [AddCommMonoid M] (p : ℕ+) {f : ℤ → M}
    (hmod : ∀ {k₁ k₂ : ℤ}, k₁ ≡ k₂ [ZMOD (p : ℤ)] → f k₁ = f k₂) (c : ℤ) :
    ∑ k ∈ Finset.range (p : ℕ), f k = ∑ κ ∈ Finset.range (p : ℕ), f ((κ : ℤ) - c) := by
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast p.pos
  have hmem (z : ℤ) : (z % (p : ℤ)).toNat ∈ Finset.range (p : ℕ) := by
    rw [Finset.mem_range]
    have := Int.emod_nonneg z hp_pos.ne'; have := Int.emod_lt_of_pos z hp_pos; omega
  have hinv (d : ℤ) (j : ℕ) (hj : j ∈ Finset.range (p : ℕ)) :
      (((((j : ℤ) + d) % (p : ℤ)).toNat : ℤ) - d) % (p : ℤ) = j := by
    rw [Finset.mem_range] at hj; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp_pos.ne')]
    have hm : (((j : ℤ) + d) % (p : ℤ) - d) ≡ (j : ℤ) [ZMOD (p : ℤ)] := by
      simpa using (Int.mod_modEq ((j : ℤ) + d) (p : ℤ)).sub_right d
    rw [hm, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hj)]
  symm; refine Finset.sum_nbij' (fun κ ↦ (((κ : ℤ) - c) % (p : ℤ)).toNat)
    (fun k ↦ (((k : ℤ) + c) % (p : ℤ)).toNat) (fun κ _ ↦ hmem _) (fun k _ ↦ hmem _)
    (fun κ hκ ↦ ?_) (fun k hk ↦ ?_) (fun κ _ ↦ hmod ?_)
  · simpa [sub_eq_add_neg] using congrArg Int.toNat (hinv (-c) κ hκ)
  · simpa using congrArg Int.toNat (hinv c k hk)
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp_pos.ne')]; exact (Int.mod_modEq _ _).symm

/-- **Unconditional summed $p$-dissection formula**: for a prime $p \equiv 1 \pmod 4$ with
$p = m^2 + n^2$, $3 m \mu \equiv 1 \pmod p$, and *every* $b \in \mathbb{Z}$,
$Q(X^{b m}, X^p) Q(X^{b n}, X^p)$ equals the sum of `rComponentTerm` over $0 \le \kappa < p$. -/
theorem quintuplePairSeries_eq_sum_rComponentTerm (p : ℕ+) (hp : (p : ℕ).Prime)
    (hp4 : (p : ℕ) % 4 = 1) {m n μ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b : ℤ) : quintuplePairSeries p m n b =
      ∑ κ ∈ Finset.range (p : ℕ), rComponentTerm p m n b (paramS p m μ) κ := by
  have hcop := isCoprime_of_sq_add_sq_eq_prime hp hmn
  rw [quintuplePairSeries_eq_four_theta, expansion_ca p hmn hcop, expansion_cb p hmn hcop,
    expansion_cc p hmn hcop, expansion_cd p hmn hcop,
    sum_range_sub_of_modEq p (fun hk ↦ summandCB_modEq p hmn b hk) (n * μ),
    sum_range_sub_of_modEq p (fun hk ↦ summandCC_modEq p hmn b hk) (m * μ),
    sum_range_sub_of_modEq p (fun hk ↦ summandCD_modEq p hmn b hk) (m * μ + n * μ),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [show (κ : ℤ) - (m * μ + n * μ) = (κ : ℤ) - m * μ - n * μ by ring]
  exact rComponentTerm_eq_summands p (by omega) hmn hμ b κ

private lemma exists_expand_rComponentTerm (p : ℕ+) (hp2 : (p : ℕ) % 2 = 1) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b κ : ℤ) :
    ∃ g : ℤ⸨X⸩, rComponentTerm p m n b (paramS p m μ) κ =
      single (paramGamma p m b κ) 1 * LaurentSeries.expand ℤ p g := by
  set s := paramS p m μ
  obtain ⟨a, ha⟩ := dvd_paramAlpha hmn b κ; obtain ⟨bt, hbt⟩ := dvd_paramBeta hmn κ
  obtain ⟨d, hd⟩ := dvd_paramDelta hp2 hμ n b; obtain ⟨x, hx⟩ := dvd_paramXi hp2 hμ b κ
  have hy : paramYPos p = p * (3 * p) := PNat.eq (by rw [coe_nat_paramYPos]; push_cast; ring)
  have htb (c : ℤ) : thetaBracket (-1 : ℤˣ) ((p : ℤ) * c) (paramYPos p) =
      LaurentSeries.expand ℤ p (thetaBracket (-1 : ℤˣ) c (3 * p)) := by
    rw [hy, LaurentSeries.thetaBracket_expand]
  have hshift (q : ℤ) (h : ℤ⸨X⸩) :
      single (paramGamma p m b κ + (p : ℤ) * q) (1 : ℤ) * LaurentSeries.expand ℤ p h =
        single (paramGamma p m b κ) 1 * LaurentSeries.expand ℤ p (single q 1 * h) := by
    rw [map_mul, LaurentSeries.expand_single, ← mul_assoc, HahnSeries.single_mul_single, mul_one]
  refine ⟨thetaBracket (-1 : ℤˣ) a (3 * p) * thetaBracket (-1 : ℤˣ) bt (3 * p) -
      single d 1 * (thetaBracket (-1 : ℤˣ) (a - n * s * (p : ℤ)) (3 * p) *
        thetaBracket (-1 : ℤˣ) (bt + m * s * (p : ℤ)) (3 * p)) -
      single x 1 * (thetaBracket (-1 : ℤˣ) (a - m * s * (p : ℤ)) (3 * p) *
        thetaBracket (-1 : ℤˣ) (bt - n * s * (p : ℤ)) (3 * p)) +
      single (d + x) 1 * (thetaBracket (-1 : ℤˣ) (a - m * s * (p : ℤ) - n * s * (p : ℤ)) (3 * p) *
        thetaBracket (-1 : ℤˣ) (bt + m * s * (p : ℤ) - n * s * (p : ℤ)) (3 * p)), ?_⟩
  have hadd (c u : ℤ) : (p : ℤ) * c + u * (p : ℤ) ^ 2 = (p : ℤ) * (c + u * (p : ℤ)) := by ring
  have hsub (c u : ℤ) : (p : ℤ) * c - u * (p : ℤ) ^ 2 = (p : ℤ) * (c - u * (p : ℤ)) := by ring
  simp only [rComponentTerm_def, ha, hbt, hadd, hsub, htb, ← map_mul]
  rw [show paramGamma p m b κ + paramDelta p n b s + paramXi p m b s κ =
      paramGamma p m b κ + (p : ℤ) * (d + x) by linarith, hd, hx, hshift, hshift, hshift]
  simp only [map_add, map_sub]; ring

/-- Residue support of `rComponentTerm`: every nonzero coefficient $N$ satisfies
$N \equiv 3 b \kappa m \pmod p$. -/
theorem modEq_of_coeff_rComponentTerm_ne_zero (p : ℕ+) (hp2 : (p : ℕ) % 2 = 1) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b κ : ℤ) {N : ℤ}
    (hN : (rComponentTerm p m n b (paramS p m μ) κ).coeff N ≠ 0) :
    N ≡ 3 * b * κ * m [ZMOD (p : ℤ)] := by
  obtain ⟨g, hg⟩ := exists_expand_rComponentTerm p hp2 hmn hμ b κ
  rw [hg, HahnSeries.coeff_single_mul, one_mul] at hN
  have hdvd : (p : ℤ) ∣ (N - paramGamma p m b κ) := by
    by_contra hndvd; exact hN (LaurentSeries.coeff_expand_of_not_dvd p g hndvd)
  exact (Int.modEq_iff_dvd.mpr hdvd).symm.trans (paramGamma_modEq p m b κ)

/-- Residue-component projection of `rComponentTerm` modulo $p$. -/
theorem dissectComponent_rComponentTerm (p : ℕ+) (hp2 : (p : ℕ) % 2 = 1) {m n μ : ℤ}
    (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b κ r : ℤ) :
    dissectComponent p r (rComponentTerm p m n b (paramS p m μ) κ) =
      if 3 * b * κ * m ≡ r [ZMOD (p : ℤ)] then rComponentTerm p m n b (paramS p m μ) κ else 0 := by
  obtain ⟨g, hg⟩ := exists_expand_rComponentTerm p hp2 hmn hμ b κ
  rw [hg, LaurentSeries.dissectComponent_single_mul_expand]
  have hiff : (p : ℤ) ∣ (paramGamma p m b κ - r) ↔ 3 * b * κ * m ≡ r [ZMOD (p : ℤ)] := by
    rw [← dvd_sub_comm, ← Int.modEq_iff_dvd]
    exact ⟨(paramGamma_modEq p m b κ).symm.trans, (paramGamma_modEq p m b κ).trans⟩
  simp only [hiff]

/-- **Repaired formal $r$-component dissection formula** under $\neg\, (p : \mathbb{Z}) \mid b$. -/
theorem dissectComponent_quintuplePairSeries_eq_rComponentTerm (p : ℕ+) (hp : (p : ℕ).Prime)
    (hp4 : (p : ℕ) % 4 = 1) {m n μ b r κ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (hb : ¬ ((p : ℕ) : ℤ) ∣ b)
    (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)]) :
    dissectComponent p r (quintuplePairSeries p m n b) =
      rComponentTerm p m n b (paramS p m μ) κ := by
  set pN : ℕ := (p : ℕ); have hp2 : pN % 2 = 1 := by omega
  have hp5 : 5 ≤ pN := by have := hp.two_le; by_contra hlt; interval_cases pN <;> omega
  have hpZ : Prime (pN : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hndvd_3 : ¬ (pN : ℤ) ∣ 3 := fun h3 ↦ by
    have : pN ≤ 3 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h3); omega
  have hndvd_m := not_dvd_left_of_sq_add_sq_eq_prime hp hmn
  have hp_pos : (0 : ℤ) < pN := by exact_mod_cast p.pos
  let κ₀ : ℕ := (κ % (pN : ℤ)).toNat
  have hκ₀_eq : (κ₀ : ℤ) = κ % (pN : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg κ hp_pos.ne')
  have hκ₀_mem : κ₀ ∈ Finset.range pN := by
    rw [Finset.mem_range]; have := Int.emod_lt_of_pos κ hp_pos; omega
  have hκ₀_mod : (κ₀ : ℤ) ≡ κ [ZMOD (pN : ℤ)] := hκ₀_eq ▸ Int.mod_modEq κ (pN : ℤ)
  have hκ₀_r := ((hκ₀_mod.mul_left (3 * b)).mul_right m).trans hκ
  rw [quintuplePairSeries_eq_sum_rComponentTerm p hp hp4 hmn hμ b,
    LaurentSeries.dissectComponent_sum, Finset.sum_eq_single κ₀]
  · rw [dissectComponent_rComponentTerm p hp2 hmn hμ, ite_eq_left hκ₀_r]
    exact rComponentTerm_modEq p hp2 hmn hμ b hκ₀_mod
  · intro j hj hj_ne; rw [dissectComponent_rComponentTerm p hp2 hmn hμ, ite_eq_right]; intro hj_r
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp (hj_r.trans hκ₀_r.symm)
    have hdvd : (pN : ℤ) ∣ 3 * b * m * ((j : ℤ) - (κ₀ : ℤ)) := ⟨-c, by linarith⟩
    have hdvd_diff : (pN : ℤ) ∣ (j : ℤ) - (κ₀ : ℤ) := by
      rcases hpZ.dvd_or_dvd hdvd with h3bm | hdiff
      · rcases hpZ.dvd_or_dvd h3bm with h3b | hm
        · exact (hpZ.dvd_or_dvd h3b).elim (absurd · hndvd_3) (absurd · hb)
        · exact absurd hm hndvd_m
      · exact hdiff
    obtain ⟨t, ht⟩ := hdvd_diff; rw [Finset.mem_range] at hj hκ₀_mem
    have ht0 : t = 0 := by nlinarith
    rw [ht0, mul_zero] at ht; exact hj_ne (by omega)
  · exact absurd hκ₀_mem

section RComponentAnalytic
variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Absolute Laurent evaluation bridge for `rComponentTerm` for `‖q‖ < 1` and `q ≠ 0`. -/
theorem hasAbsLaurentSum_rComponentTerm {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (p : ℕ+) (m n b s κ : ℤ) : HasAbsLaurentSum (rComponentTerm p m n b s κ) q
      (q ^ paramGamma p m b κ * (QSeries.thetaBracket (-q ^ paramAlpha p m n b κ)
          (q ^ (paramYPos p : ℕ)) * QSeries.thetaBracket (-q ^ paramBeta p m n κ)
            (q ^ (paramYPos p : ℕ))) -
        q ^ (paramGamma p m b κ + paramDelta p n b s) * (QSeries.thetaBracket
          (-q ^ (paramAlpha p m n b κ - n * s * (p : ℤ) ^ 2)) (q ^ (paramYPos p : ℕ)) *
            QSeries.thetaBracket (-q ^ (paramBeta p m n κ + m * s * (p : ℤ) ^ 2))
              (q ^ (paramYPos p : ℕ))) -
        q ^ (paramGamma p m b κ + paramXi p m b s κ) * (QSeries.thetaBracket
          (-q ^ (paramAlpha p m n b κ - m * s * (p : ℤ) ^ 2)) (q ^ (paramYPos p : ℕ)) *
            QSeries.thetaBracket (-q ^ (paramBeta p m n κ - n * s * (p : ℤ) ^ 2))
              (q ^ (paramYPos p : ℕ))) +
        q ^ (paramGamma p m b κ + paramDelta p n b s + paramXi p m b s κ) *
          (QSeries.thetaBracket (-q ^ (paramAlpha p m n b κ - m * s * (p : ℤ) ^ 2 -
              n * s * (p : ℤ) ^ 2)) (q ^ (paramYPos p : ℕ)) *
            QSeries.thetaBracket (-q ^ (paramBeta p m n κ + m * s * (p : ℤ) ^ 2 -
              n * s * (p : ℤ) ^ 2)) (q ^ (paramYPos p : ℕ)))) := by
  rw [rComponentTerm_def]
  have htb (e : ℤ) : HasAbsLaurentSum (thetaBracket (-1 : ℤˣ) e (paramYPos p)) q
      (QSeries.thetaBracket (-q ^ e) (q ^ (paramYPos p : ℕ))) := by
    have h := hasAbsLaurentSum_thetaBracket hq hq0 (-1 : ℤˣ) e (paramYPos p)
    rwa [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
  have hs (e : ℤ) : HasAbsLaurentSum (single e 1) q (q ^ e) := by
    simpa using hasAbsLaurentSum_single e 1 q
  exact hasAbsLaurentSum_add (hasAbsLaurentSum_sub (hasAbsLaurentSum_sub
    (hasAbsLaurentSum_mul hq0 (hs _) (hasAbsLaurentSum_mul hq0 (htb _) (htb _)))
    (hasAbsLaurentSum_mul hq0 (hs _) (hasAbsLaurentSum_mul hq0 (htb _) (htb _))))
    (hasAbsLaurentSum_mul hq0 (hs _) (hasAbsLaurentSum_mul hq0 (htb _) (htb _))))
    (hasAbsLaurentSum_mul hq0 (hs _) (hasAbsLaurentSum_mul hq0 (htb _) (htb _)))

/-- Analytic unconditional summed $p$-dissection formula for `‖q‖ < 1` and `q ≠ 0`. -/
theorem quintupleProd_pair_eq_sum_rComponent {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (p : ℕ+)
    (hp : (p : ℕ).Prime) (hp4 : (p : ℕ) % 4 = 1) {m n μ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (b : ℤ) :
    quintupleProd (q ^ (b * m)) (q ^ (p : ℕ)) * quintupleProd (q ^ (b * n)) (q ^ (p : ℕ)) =
      ∑ κ ∈ Finset.range (p : ℕ), (let s := paramS p m μ
        q ^ paramGamma p m b κ * (QSeries.thetaBracket (-q ^ paramAlpha p m n b κ)
            (q ^ (paramYPos p : ℕ)) * QSeries.thetaBracket (-q ^ paramBeta p m n κ)
              (q ^ (paramYPos p : ℕ))) -
          q ^ (paramGamma p m b κ + paramDelta p n b s) * (QSeries.thetaBracket
            (-q ^ (paramAlpha p m n b κ - n * s * (p : ℤ) ^ 2)) (q ^ (paramYPos p : ℕ)) *
              QSeries.thetaBracket (-q ^ (paramBeta p m n κ + m * s * (p : ℤ) ^ 2))
                (q ^ (paramYPos p : ℕ))) -
          q ^ (paramGamma p m b κ + paramXi p m b s κ) * (QSeries.thetaBracket
            (-q ^ (paramAlpha p m n b κ - m * s * (p : ℤ) ^ 2)) (q ^ (paramYPos p : ℕ)) *
              QSeries.thetaBracket (-q ^ (paramBeta p m n κ - n * s * (p : ℤ) ^ 2))
                (q ^ (paramYPos p : ℕ))) +
          q ^ (paramGamma p m b κ + paramDelta p n b s + paramXi p m b s κ) *
            (QSeries.thetaBracket (-q ^ (paramAlpha p m n b κ - m * s * (p : ℤ) ^ 2 -
                n * s * (p : ℤ) ^ 2)) (q ^ (paramYPos p : ℕ)) *
              QSeries.thetaBracket (-q ^ (paramBeta p m n κ + m * s * (p : ℤ) ^ 2 -
                n * s * (p : ℤ) ^ 2)) (q ^ (paramYPos p : ℕ)))) := by
  have h1 := quintuplePairSeries_eq_sum_rComponentTerm p hp hp4 hmn hμ b ▸
    hasAbsLaurentSum_quintuplePairSeries hq hq0 p m n b
  exact h1.2.unique (hasAbsLaurentSum_sum (Finset.range (p : ℕ))
    (fun κ _ ↦ hasAbsLaurentSum_rComponentTerm hq hq0 p m n b (paramS p m μ) κ)).2

/-- Repaired analytic $r$-component dissection formula under $\neg\, (p : \mathbb{Z}) \mid b$. -/
theorem tsum_rComponent_eq {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (p : ℕ+) (hp : (p : ℕ).Prime)
    (hp4 : (p : ℕ) % 4 = 1) {m n μ b r κ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hμ : 3 * m * μ ≡ 1 [ZMOD (p : ℕ)]) (hb : ¬ ((p : ℕ) : ℤ) ∣ b)
    (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)]) :
    (∑' t : ℤ, (coeffA p m n b ((p : ℤ) * t + r) : 𝕜) * q ^ ((p : ℤ) * t + r)) =
      q ^ paramGamma p m b κ * (QSeries.thetaBracket (-q ^ paramAlpha p m n b κ)
          (q ^ (paramYPos p : ℕ)) * QSeries.thetaBracket (-q ^ paramBeta p m n κ)
            (q ^ (paramYPos p : ℕ))) -
        q ^ (paramGamma p m b κ + paramDelta p n b (paramS p m μ)) *
          (QSeries.thetaBracket (-q ^ (paramAlpha p m n b κ - n * paramS p m μ * (p : ℤ) ^ 2))
            (q ^ (paramYPos p : ℕ)) * QSeries.thetaBracket
              (-q ^ (paramBeta p m n κ + m * paramS p m μ * (p : ℤ) ^ 2))
              (q ^ (paramYPos p : ℕ))) -
        q ^ (paramGamma p m b κ + paramXi p m b (paramS p m μ) κ) *
          (QSeries.thetaBracket (-q ^ (paramAlpha p m n b κ - m * paramS p m μ * (p : ℤ) ^ 2))
            (q ^ (paramYPos p : ℕ)) * QSeries.thetaBracket
              (-q ^ (paramBeta p m n κ - n * paramS p m μ * (p : ℤ) ^ 2))
              (q ^ (paramYPos p : ℕ))) +
        q ^ (paramGamma p m b κ + paramDelta p n b (paramS p m μ) +
            paramXi p m b (paramS p m μ) κ) *
          (QSeries.thetaBracket (-q ^ (paramAlpha p m n b κ - m * paramS p m μ * (p : ℤ) ^ 2 -
              n * paramS p m μ * (p : ℤ) ^ 2)) (q ^ (paramYPos p : ℕ)) *
            QSeries.thetaBracket (-q ^ (paramBeta p m n κ + m * paramS p m μ * (p : ℤ) ^ 2 -
              n * paramS p m μ * (p : ℤ) ^ 2)) (q ^ (paramYPos p : ℕ))) := by
  have h1 := hasAbsLaurentSum_dissectComponent p r
    (hasAbsLaurentSum_quintuplePairSeries hq hq0 p m n b); simp_rw [coeff_quintuplePairSeries] at h1
  rw [dissectComponent_quintuplePairSeries_eq_rComponentTerm p hp hp4 hmn hμ hb hκ] at h1
  exact h1.2.unique (hasAbsLaurentSum_rComponentTerm hq hq0 p m n b (paramS p m μ) κ).2

end RComponentAnalytic

/-! #### Boundary Counterexample when $p \mid b$ -/

private lemma theta75_support_ge {x M : ℤ} (hx0 : M ≤ 0) (hx1 : M ≤ -x + 75) (hx3 : x ≤ 105)
    (hx_nn : 0 ≤ x) {a : ℤ} (ha : (thetaBracket (-1 : ℤˣ) x 75).coeff a ≠ 0) : M ≤ a := by
  by_contra hlt; push Not at hlt; apply ha; rw [LaurentSeries.coeff_thetaBracket]
  refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ite_eq_right fun heq ↦ ?_
  rw [show ((75 : ℕ+) : ℤ) = 75 from rfl] at heq
  have ht := Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd
  have hbound : M ≤ k * x + 75 * (k * (k - 1) / 2) := by
    rcases lt_trichotomy k (-1) with hk | rfl | hk
    · have := mul_nonneg (show 0 ≤ -k - 2 by omega) (show 0 ≤ 225 - x by omega)
      have := mul_nonneg (show 0 ≤ -k - 2 by omega) (show 0 ≤ -k + 1 by omega); nlinarith
    · rw [show (-1 : ℤ) * (-1 - 1) / 2 = 1 by decide]; linarith
    · have hk0 : 0 ≤ k := by omega
      have := mul_nonneg hk0 hx_nn
      have : 0 ≤ k * (k - 1) := by rcases eq_or_lt_of_le hk0 with rfl | hk1 <;> nlinarith
      nlinarith
  linarith

private lemma coeff_rComponentTerm_5_2_1_5 :
    (rComponentTerm 5 2 1 5 (paramS 5 2 1) 0).coeff (-30) = 1 := by
  rw [show paramS 5 2 1 = 1 by rw [paramS_def]; decide, rComponentTerm_def,
    show ((5 : ℕ+) : ℕ) = 5 by rfl, show paramAlpha 5 2 1 5 0 = 105 by rw [paramAlpha_def]; decide,
    show paramBeta 5 2 1 0 = 40 by rw [paramBeta_def]; decide,
    show paramGamma 5 2 5 0 = 0 by rw [paramGamma_def]; decide,
    show paramDelta 5 1 5 1 = 0 by rw [paramDelta_def]; decide,
    show paramXi 5 2 5 1 0 = -25 by rw [paramXi_def]; decide,
    show paramYPos 5 = 75 by rw [paramYPos_def]; decide]; norm_num only [Nat.cast_ofNat]
  have hsup (x M : ℤ) (h0 : M ≤ 0) (h1 : M ≤ -x + 75) (h3 : x ≤ 105) (h4 : 0 ≤ x) :=
    fun a ↦ theta75_support_ge h0 h1 h3 h4 (a := a)
  have hmul0 (x₁ x₂ M₁ M₂ N : ℤ) (h1 : ∀ a, (thetaBracket (-1 : ℤˣ) x₁ 75).coeff a ≠ 0 → M₁ ≤ a)
      (h2 : ∀ b, (thetaBracket (-1 : ℤˣ) x₂ 75).coeff b ≠ 0 → M₂ ≤ b) (hN : N - M₂ < M₁) :
      (thetaBracket (-1 : ℤˣ) x₁ 75 * thetaBracket (-1 : ℤˣ) x₂ 75).coeff N = 0 := by
    rw [LaurentSeries.coeff_mul_eq_sum_Icc _ _ M₁ M₂ N h1 h2, Finset.Icc_eq_empty (by omega)]; simp
  have ht2 := hmul0 80 90 (-5) (-15) (-30)
    (hsup 80 (-5) (by decide) (by decide) (by decide) (by decide))
    (hsup 90 (-15) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have ht3 := hmul0 55 15 0 0 (-5) (hsup 55 0 (by decide) (by decide) (by decide) (by decide))
    (hsup 15 0 (by decide) (by decide) (by decide) (by decide)) (by decide)
  have ht4 := hmul0 30 65 0 0 (-5) (hsup 30 0 (by decide) (by decide) (by decide) (by decide))
    (hsup 65 0 (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hc_one (x e k₀ : ℤ) (hmod : (2 * x) % 75 ≠ 0) (he : k₀ * x + 75 * (k₀ * (k₀ - 1) / 2) = e)
      (hmain : (∑ k ∈ ({k₀} : Finset ℤ), if k * x + (75 : ℤ) * (k * (k - 1) / 2) = e then
        (((1 : ℤˣ) ^ k : ℤˣ).val : ℤ) else 0) = 1) : (thetaBracket (-1 : ℤˣ) x 75).coeff e = 1 := by
    rw [LaurentSeries.coeff_thetaBracket, finsum_eq_sum_of_support_subset _ (s := {k₀})]
    · simpa [show -(-1 : ℤˣ) = 1 by decide] using hmain
    · intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_singleton]
      by_contra hne; apply hk; rw [ite_eq_right]; intro heq
      have ht := Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd
      have ht₀ := Int.mul_ediv_cancel' (Int.even_mul_pred_self k₀).two_dvd
      rw [show ((75 : ℕ+) : ℤ) = 75 from rfl] at heq
      rcases mul_eq_zero.mp (show (k - k₀) * (2 * x + 75 * (k + k₀ - 1)) = 0 by linarith) with h | h
      · exact hne (by omega)
      · exact hmod (by omega)
  have ht1 : (thetaBracket (-1 : ℤˣ) 105 75 * thetaBracket (-1 : ℤˣ) 40 75).coeff (-30) = 1 := by
    rw [LaurentSeries.coeff_mul_eq_sum_Icc _ _ (-30) 0 (-30)
      (hsup 105 (-30) (by decide) (by decide) (by decide) (by decide))
      (hsup 40 0 (by decide) (by decide) (by decide) (by decide))]
    simp [hc_one 105 (-30) (-1) (by decide) (by decide) (by decide),
      hc_one 40 0 0 (by decide) (by decide) (by decide)]
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul]
  norm_num [ht1, ht2, ht3, ht4]

/-- Counterexample showing that the un-repaired single-$\kappa$ $r$-component formula fails when
$p \mid b$ ($p = 5$, $m = 2$, $n = 1$, $b = 5$, $r = 0$, $\kappa = 0$, $\mu = 1$). -/
theorem rComponent_counterexample_of_dvd :
    Nat.Prime 5 ∧ 5 % 4 = 1 ∧ (5 : ℤ) = 2 ^ 2 + 1 ^ 2 ∧ (0 : ℤ) < 5 ∧
      3 * (2 : ℤ) * 1 ≡ 1 [ZMOD 5] ∧ 3 * (5 : ℤ) * 0 * 2 ≡ 0 [ZMOD 5] ∧
      dissectComponent 5 0 (quintuplePairSeries 5 2 1 5) = 0 ∧
      (rComponentTerm 5 2 1 5 (paramS 5 2 1) 0).coeff (-30) = 1 ∧
      dissectComponent 5 0 (quintuplePairSeries 5 2 1 5) ≠
        rComponentTerm 5 2 1 5 (paramS 5 2 1) 0 := by
  have hzero : dissectComponent 5 0 (quintuplePairSeries 5 2 1 5) = 0 := by
    rw [quintuplePairSeries_eq_zero_of_dvd 5 2 1 (by decide : ((5 : ℕ+) : ℤ) ∣ 5),
      LaurentSeries.dissectComponent_zero]
  have hc := coeff_rComponentTerm_5_2_1_5
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, hzero, hc, fun heq ↦ ?_⟩
  have h0 := congrArg (·.coeff (-30)) heq; rw [hzero, HahnSeries.coeff_zero, hc] at h0
  exact zero_ne_one h0
end Papers.arxiv_2603_04666
