module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "The finitude of the
   fibers of the complementary Bell numbers", arXiv:2608.00575,
   https://arxiv.org/abs/2608.00575. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.MahlerBasis
public import TauCeti.RingTheory.PowerSeries.TateAlgebra
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Strassmann

/-!
# $2$-adic Tate Algebra, Strassmann's Theorem, and Binomial Series Bounds

This module develops the $2$-adic analytic preliminaries and binomial polynomial estimates for
arXiv:2608.00575 under standard Lean axioms. Starting from the field $\mathbb{Q}_2$ of $2$-adic
numbers and its unit ball $\mathbb{Z}_2$ of $2$-adic integers, we formalize the normalized additive
$2$-adic valuation, $2$-adic absolute value, unique $2^m u$ unit decomposition, integer divisibility
characterizations, the one-variable Tate algebra $\mathbb{Q}_2\langle z \rangle$ with its Gauss
norm and evaluation homomorphism on $\mathbb{Z}_2$, Strassmann's zero-bound theorem together with
constant-shift degree invariance for nonconstant series, and Gauss-norm bounds for integer-scaled
binomial polynomials $\binom{z}{r}$ derived via Legendre's factorial valuation formula.

## Main declarations

* `Papers.arxiv_2608_00575.addValuation_padicTwo_zero`,
  `Papers.arxiv_2608_00575.addValuation_padicTwo_eq`,
  `Papers.arxiv_2608_00575.norm_padicTwo_eq_of_ne_zero`,
  `Papers.arxiv_2608_00575.norm_padicTwo_eq`,
  `Papers.arxiv_2608_00575.norm_ratCast_padicTwo_eq`,
  `Papers.arxiv_2608_00575.dist_padicTwo_eq`,
  `Papers.arxiv_2608_00575.mem_padicIntTwo_iff`: additive $2$-adic valuation on $\mathbb{Q}_2$
  with $\nu_2(0) = +\infty$, piecewise formula for $|\cdot|_2$, $2$-adic metric $d_2(x, y) =
  |x - y|_2$, and unit-ball characterization of $\mathbb{Z}_2$.
* `Papers.arxiv_2608_00575.valuation_eq_of_eq_zpow_mul_unit_padicTwo`,
  `Papers.arxiv_2608_00575.existsUnique_zpow_mul_unit_padicTwo`: unique decomposition
  $x = 2^m u$ with $m = \nu_2(x) \in \mathbb{Z}$ and $u \in \mathbb{Z}_2^\times$ for $x \neq 0$.
* `Papers.arxiv_2608_00575.two_pow_dvd_int_iff_norm_padicTwo_le`,
  `Papers.arxiv_2608_00575.two_pow_dvd_int_iff_le_addValuation`: equivalences between $2^m \mid z$
  in $\mathbb{Z}$, $|z|_2 \le 2^{-m}$, and $m \le \nu_2(z)$.
* `Papers.arxiv_2608_00575.TateAlgebraTwo`,
  `Papers.arxiv_2608_00575.mem_isRestricted_one_iff`,
  `Papers.arxiv_2608_00575.norm_coeff_le_norm`,
  `Papers.arxiv_2608_00575.norm_tateAlgebraTwo_le_iff`,
  `Papers.arxiv_2608_00575.exists_norm_eq_coeff_norm`,
  `Papers.arxiv_2608_00575.exists_norm_eq_two_zpow_neg_min_valuation`,
  `Papers.arxiv_2608_00575.norm_add_le_max_tateAlgebraTwo`,
  `Papers.arxiv_2608_00575.completeSpace_tateAlgebraTwo`: the one-variable Tate algebra
  $\mathbb{Q}_2\langle z \rangle$, coefficient-decay characterization, maximum-norm and
  minimum-valuation descriptions of the Gauss norm, ultrametric inequality, and completeness.
* `Papers.arxiv_2608_00575.evalTateTwo`,
  `Papers.arxiv_2608_00575.evalTateTwoHom`,
  `Papers.arxiv_2608_00575.hasSum_evalTateTwo`,
  `Papers.arxiv_2608_00575.tendsto_partialSum_evalTateTwo`,
  `Papers.arxiv_2608_00575.norm_evalTateTwo_le`,
  `Papers.arxiv_2608_00575.norm_evalTateTwo_sub_le`,
  `Papers.arxiv_2608_00575.continuous_evalTateTwo_left`,
  `Papers.arxiv_2608_00575.hasSum_evalTateTwo_of_hasSum`: evaluation of elements of
  $\mathbb{Q}_2\langle z \rangle$ on $\mathbb{Z}_2$, partial-sum convergence, and Gauss-norm
  domination $|G(y)|_2 \le \|G\|_{\mathrm{G}}$.
* `Papers.arxiv_2608_00575.strassmannMax`,
  `Papers.arxiv_2608_00575.strassmannDeg`,
  `Papers.arxiv_2608_00575.isDistinguished_strassmannDeg`,
  `Papers.arxiv_2608_00575.strassmannDeg_spec`,
  `Papers.arxiv_2608_00575.strassmannDeg_eq_iff`,
  `Papers.arxiv_2608_00575.encard_zeros_le_strassmannDeg`,
  `Papers.arxiv_2608_00575.finite_zeros_of_ne_zero`: Strassmann's theorem bounding the number of
  zeros in $\mathbb{Z}_2$ of a nonzero series $G \in \mathbb{Q}_2\langle z \rangle$ by $N(G)$.
* `Papers.arxiv_2608_00575.sub_constantCoeff_ne_zero_iff`,
  `Papers.arxiv_2608_00575.sub_constantCoeff_ne_zero_of_evalTateTwo_ne`,
  `Papers.arxiv_2608_00575.sub_algebraMap_ne_zero_of_sub_constantCoeff_ne_zero`,
  `Papers.arxiv_2608_00575.strassmannDeg_sub_algebraMap_le`,
  `Papers.arxiv_2608_00575.encard_zeros_sub_algebraMap_le`: nonconstancy criteria and uniform
  Strassmann degree bound across all constant shifts $F - c$.
* `Papers.arxiv_2608_00575.binomPoly`,
  `Papers.arxiv_2608_00575.binomTate`,
  `Papers.arxiv_2608_00575.evalTateTwo_binomTate`,
  `Papers.arxiv_2608_00575.evalTateTwo_binomTate_natCast`,
  `Papers.arxiv_2608_00575.padicValNat_two_factorial_eq_sum`,
  `Papers.arxiv_2608_00575.padicValNat_two_factorial_le_pred`,
  `Papers.arxiv_2608_00575.norm_inv_factorial_padicTwo_eq`,
  `Papers.arxiv_2608_00575.norm_inv_factorial_padicTwo_le`,
  `Papers.arxiv_2608_00575.norm_binomTate_le`,
  `Papers.arxiv_2608_00575.le_addValuation_coeff_intCast_smul_binomTate`,
  `Papers.arxiv_2608_00575.norm_intCast_smul_binomTate_le`,
  `Papers.arxiv_2608_00575.summable_intCast_smul_binomTate`,
  `Papers.arxiv_2608_00575.hasSum_evalTateTwo_tsum_intCast_smul_binomTate`,
  `Papers.arxiv_2608_00575.evalTateTwo_tsum_intCast_smul_binomTate_natCast`: binomial
  polynomials $\binom{z}{r}$ in $\mathbb{Q}_2\langle z \rangle$, Legendre's $2$-adic factorial
  formula, the $2^{-(r + 1)}$ Gauss-norm estimate for $2^{2r}$-divisible integer multiples of
  $\binom{z}{r}$, and evaluation of the resulting convergent Mahler--Newton series.

## Source correspondence

Source file: `ComplementaryV197.tex`:

* Section 2.2 (`\label{prelim2adic}`, lines 369–391):
  * `\label{2adicabs}` — `addValuation_padicTwo_zero`, `addValuation_padicTwo_eq`,
    `norm_padicTwo_eq_of_ne_zero`, `norm_padicTwo_eq`, `norm_ratCast_padicTwo_eq`,
    `dist_padicTwo_eq`, `mem_padicIntTwo_iff`, `valuation_eq_of_eq_zpow_mul_unit_padicTwo`,
    `existsUnique_zpow_mul_unit_padicTwo`, `two_pow_dvd_int_iff_norm_padicTwo_le`,
    `two_pow_dvd_int_iff_le_addValuation`.
* Section 2.2 (`\label{prelim2adic}`, lines 392–459):
  * `\label{defineTate}` — `TateAlgebraTwo`, `mem_isRestricted_one_iff`.
  * `\label{defineGauss}`, `\label{alternativenorm}`, `\label{ultrametric}` —
    `norm_coeff_le_norm`, `norm_tateAlgebraTwo_le_iff`, `exists_norm_eq_coeff_norm`,
    `exists_norm_eq_two_zpow_neg_min_valuation`, `norm_add_le_max_tateAlgebraTwo`,
    `completeSpace_tateAlgebraTwo`.
  * `\label{defineGy}`, `\label{dominateGauss}` (and `\label{split2G}`) —
    `evalTateTwo`, `evalTateTwoHom`, `hasSum_evalTateTwo`, `tendsto_partialSum_evalTateTwo`,
    `norm_evalTateTwo_le`, `norm_evalTateTwo_sub_le`, `continuous_evalTateTwo_left`,
    `hasSum_evalTateTwo_of_hasSum`.
* Section 2.3 (Strassmann's Theorem, lines 460–472):
  * `strassmannMax`, `strassmannDeg`, `isDistinguished_strassmannDeg`, `strassmannDeg_spec`,
    `strassmannDeg_eq_iff`, `encard_zeros_le_strassmannDeg`, `finite_zeros_of_ne_zero`,
    `sub_constantCoeff_ne_zero_iff`, `sub_constantCoeff_ne_zero_of_evalTateTwo_ne`,
    `sub_algebraMap_ne_zero_of_sub_constantCoeff_ne_zero`, `strassmannDeg_sub_algebraMap_le`,
    `encard_zeros_sub_algebraMap_le`.
* Section 3 binomial-series preliminaries (lines 526–613):
  * `\label{fromLegendre}` — `padicValNat_two_factorial_eq_sum`,
    `padicValNat_two_factorial_le_pred`, `norm_inv_factorial_padicTwo_eq`,
    `norm_inv_factorial_padicTwo_le`.
  * `\label{boundnuDelta}`, `\label{boundGauss}`, `\label{defineFaz}`, `\label{definecalF}`,
    `\label{finiteforF}` — `binomPoly`, `binomTate`, `evalTateTwo_binomTate`,
    `evalTateTwo_binomTate_natCast`, `norm_binomTate_le`,
    `le_addValuation_coeff_intCast_smul_binomTate`, `norm_intCast_smul_binomTate_le`,
    `summable_intCast_smul_binomTate`, `hasSum_evalTateTwo_tsum_intCast_smul_binomTate`,
    `evalTateTwo_tsum_intCast_smul_binomTate_natCast`.
-/

public section

namespace Papers.arxiv_2608_00575

/-! ### 1. $2$-adic valuation, norm, metric, and unique unit decomposition -/

/-- For every nonzero $x \in \mathbb{Q}_2$, the $2$-adic norm equals $2^{-\nu_2(x)}$. -/
theorem norm_padicTwo_eq_of_ne_zero {x : ℚ_[2]} (hx : x ≠ 0) :
    ‖x‖ = (2 : ℝ) ^ (-x.valuation) := by
  simpa using Padic.norm_eq_zpow_neg_valuation hx

/-- The normalized additive $2$-adic valuation takes the value $\top$ ($+\infty$) at $0$. -/
theorem addValuation_padicTwo_zero : Padic.addValuation (0 : ℚ_[2]) = ⊤ :=
  Padic.addValuation.map_zero

/-- Piecewise formula for the additive $2$-adic valuation on $\mathbb{Q}_2$: $\top$ at $0$ and
`(x.valuation : WithTop ℤ)` for $x \neq 0$. -/
theorem addValuation_padicTwo_eq (x : ℚ_[2]) [Decidable (x = 0)] :
    Padic.addValuation x = if x = 0 then ⊤ else (x.valuation : WithTop ℤ) := by
  split_ifs with hx
  · rw [hx, addValuation_padicTwo_zero]
  · exact Padic.addValuation.apply hx

/-- Piecewise formula for the $2$-adic norm on $\mathbb{Q}_2$: $|0|_2 = 0$ and
$|x|_2 = 2^{-\nu_2(x)}$ for $x \neq 0$. -/
theorem norm_padicTwo_eq (x : ℚ_[2]) [Decidable (x = 0)] :
    ‖x‖ = if x = 0 then 0 else (2 : ℝ) ^ (-x.valuation) := by
  split_ifs with hx
  · simp [hx]
  · exact norm_padicTwo_eq_of_ne_zero hx

/-- Piecewise formula for the $2$-adic norm of a rational number embedded in $\mathbb{Q}_2$. -/
theorem norm_ratCast_padicTwo_eq (q : ℚ) :
    ‖(q : ℚ_[2])‖ = if q = 0 then 0 else (2 : ℝ) ^ (-padicValRat 2 q) := by
  split_ifs with hq
  · simp [hq]
  · rw [norm_padicTwo_eq_of_ne_zero (Rat.cast_ne_zero.mpr hq), Padic.valuation_ratCast]

/-- The $2$-adic metric on $\mathbb{Q}_2$ satisfies $d_2(x, y) = |x - y|_2$. -/
theorem dist_padicTwo_eq (x y : ℚ_[2]) : dist x y = ‖x - y‖ :=
  dist_eq_norm x y

/-- Membership in the subring $\mathbb{Z}_2 \subseteq \mathbb{Q}_2$ of $2$-adic integers is
equivalent to having $2$-adic norm at most $1$. -/
theorem mem_padicIntTwo_iff (x : ℚ_[2]) : x ∈ PadicInt.subring 2 ↔ ‖x‖ ≤ 1 :=
  Iff.rfl

private lemma norm_coe_padicInt_le_one (y : ℤ_[2]) : ‖(y : ℚ_[2])‖ ≤ 1 :=
  (PadicInt.norm_coe y).trans_le (PadicInt.norm_le_one y)

private lemma valuation_coe_unit_padicTwo (u : ℤ_[2]ˣ) :
    ((u : ℤ_[2]) : ℚ_[2]).valuation = 0 := by
  have hnorm : ‖((u : ℤ_[2]) : ℚ_[2])‖ = 1 := by
    rw [PadicInt.norm_coe, PadicInt.norm_units]
  have hne : ((u : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  rw [norm_padicTwo_eq_of_ne_zero hne] at hnorm
  have h0 : (2 : ℝ) ^ (-((u : ℤ_[2]) : ℚ_[2]).valuation) = (2 : ℝ) ^ (0 : ℤ) := by
    simpa using hnorm
  exact neg_eq_zero.mp ((zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective h0)

/-- Whenever $x = 2^m u$ in $\mathbb{Q}_2$ with $m \in \mathbb{Z}$ and $u \in \mathbb{Z}_2^\times$,
the exponent $m$ equals the $2$-adic valuation $x.\mathrm{valuation}$. -/
theorem valuation_eq_of_eq_zpow_mul_unit_padicTwo {x : ℚ_[2]} {m : ℤ} {u : ℤ_[2]ˣ}
    (h : x = (2 : ℚ_[2]) ^ m * ((u : ℤ_[2]) : ℚ_[2])) :
    x.valuation = m := by
  have h2 : (2 : ℚ_[2]) ^ m ≠ 0 := zpow_ne_zero m (by norm_num)
  have hu : ((u : ℤ_[2]) : ℚ_[2]) ≠ 0 := PadicInt.coe_ne_zero.mpr (Units.ne_zero u)
  have hvu : ((u : ℤ_[2]) : ℚ_[2]).valuation = 0 := valuation_coe_unit_padicTwo u
  have hv2 : Padic.valuation (2 : ℚ_[2]) = 1 := by simp
  rw [h, Padic.valuation_mul h2 hu, hvu, add_zero, Padic.valuation_zpow, hv2, mul_one]

/-- Every nonzero $2$-adic number $x \in \mathbb{Q}_2$ admits a unique decomposition
$x = 2^m u$ with $m \in \mathbb{Z}$ and $u \in \mathbb{Z}_2^\times$. -/
theorem existsUnique_zpow_mul_unit_padicTwo {x : ℚ_[2]} (hx : x ≠ 0) :
    ∃! mu : ℤ × ℤ_[2]ˣ, x = (2 : ℚ_[2]) ^ mu.1 * ((mu.2 : ℤ_[2]) : ℚ_[2]) := by
  have h2ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  set m : ℤ := x.valuation
  set v : ℚ_[2] := (2 : ℚ_[2]) ^ (-m) * x
  have hv_norm : ‖v‖ = 1 := by
    have hnorm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
    rw [norm_mul, norm_zpow, hnorm2, inv_zpow, ← zpow_neg, neg_neg,
      norm_padicTwo_eq_of_ne_zero hx, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      add_neg_cancel, zpow_zero]
  refine ⟨(m, PadicInt.mkUnits hv_norm), ?_, ?_⟩
  · dsimp only
    rw [PadicInt.mkUnits_eq hv_norm, ← mul_assoc, ← zpow_add₀ h2ne, add_neg_cancel, zpow_zero,
      one_mul]
  · rintro ⟨m', u'⟩ hmu'
    have hm' : m' = m := (valuation_eq_of_eq_zpow_mul_unit_padicTwo hmu').symm
    subst hm'
    have hu' : ((u' : ℤ_[2]) : ℚ_[2]) = ((PadicInt.mkUnits hv_norm : ℤ_[2]) : ℚ_[2]) := by
      apply mul_left_cancel₀ (zpow_ne_zero m h2ne)
      rw [← hmu', PadicInt.mkUnits_eq hv_norm, ← mul_assoc, ← zpow_add₀ h2ne, add_neg_cancel,
        zpow_zero, one_mul]
    exact Prod.ext rfl (Units.ext (PadicInt.coe_inj.mp hu'))

/-- An integer $z \in \mathbb{Z}$ is divisible by $2^m$ if and only if $|z|_2 \le 2^{-m}$ in
$\mathbb{Q}_2$. -/
theorem two_pow_dvd_int_iff_norm_padicTwo_le (m : ℕ) (z : ℤ) :
    (2 : ℤ) ^ m ∣ z ↔ ‖(z : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) :=
  (Padic.norm_int_le_pow_iff_dvd (p := 2) z m).symm

/-- An integer $z \in \mathbb{Z}$ is divisible by $2^m$ if and only if its additive $2$-adic
valuation in `WithTop ℤ` is at least $m$. -/
theorem two_pow_dvd_int_iff_le_addValuation (m : ℕ) (z : ℤ) :
    (2 : ℤ) ^ m ∣ z ↔ ((m : ℤ) : WithTop ℤ) ≤ Padic.addValuation (z : ℚ_[2]) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hzq : (z : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr hz
    rw [two_pow_dvd_int_iff_norm_padicTwo_le, norm_padicTwo_eq_of_ne_zero hzq,
      zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2), neg_le_neg_iff,
      Padic.addValuation.apply hzq, WithTop.coe_le_coe]

/-! ### 2. One-variable Tate algebra $\mathbb{Q}_2\langle z \rangle$, Gauss norm, and evaluation -/

/-- The one-variable Tate algebra $\mathbb{Q}_2\langle z \rangle$ of formal power series over
$\mathbb{Q}_2$ whose coefficients converge to $0$ in the $2$-adic norm, realized as the unit-radius
restricted power series subring `PowerSeries.IsRestricted.subring (R := ℚ_[2]) (1 : ℝ)`. -/
abbrev TateAlgebraTwo : Type :=
  PowerSeries.IsRestricted.subring (R := ℚ_[2]) (1 : ℝ)

private lemma coe_tateAlgebraTwo_ne_zero {F : TateAlgebraTwo} (hF : F ≠ 0) :
    (F : PowerSeries ℚ_[2]) ≠ 0 :=
  fun h ↦ hF (Subtype.ext h)

/-- A formal power series $F \in \mathbb{Q}_2\llbracket z \rrbracket$ belongs to the Tate algebra
$\mathbb{Q}_2\langle z \rangle$ if and only if its coefficient norms $\|b_j\|_2$ tend to $0$ as
$j \to \infty$. -/
theorem mem_isRestricted_one_iff (F : PowerSeries ℚ_[2]) :
    F ∈ PowerSeries.IsRestricted.subring (R := ℚ_[2]) (1 : ℝ) ↔
      Filter.Tendsto (fun j ↦ ‖F.coeff j‖) Filter.atTop (nhds 0) := by
  change F.IsRestricted (1 : ℝ) ↔ _
  simp [PowerSeries.isRestricted_iff']

/-- Every coefficient of $F \in \mathbb{Q}_2\langle z \rangle$ has $2$-adic norm bounded by the
Gauss norm $\|F\|_{\mathrm{G}}$. -/
theorem norm_coeff_le_norm (F : TateAlgebraTwo) (j : ℕ) :
    ‖(F : PowerSeries ℚ_[2]).coeff j‖ ≤ ‖F‖ := by
  simpa using TauCeti.PowerSeries.norm_coeff_mul_pow_le F j

/-- The Gauss norm of $F \in \mathbb{Q}_2\langle z \rangle$ is at most $r$ if and only if every
coefficient norm $\|b_j\|_2$ is at most $r$. -/
theorem norm_tateAlgebraTwo_le_iff (F : TateAlgebraTwo) (r : ℝ) :
    ‖F‖ ≤ r ↔ ∀ j : ℕ, ‖(F : PowerSeries ℚ_[2]).coeff j‖ ≤ r := by
  simpa using TauCeti.PowerSeries.norm_le_iff (f := F) (r := r)

/-- For every $F \in \mathbb{Q}_2\langle z \rangle$, the Gauss norm $\|F\|_{\mathrm{G}}$ is
attained as the maximum of the coefficient norms $\|b_j\|_2$. -/
theorem exists_norm_eq_coeff_norm (F : TateAlgebraTwo) :
    ∃ j : ℕ, ‖F‖ = ‖(F : PowerSeries ℚ_[2]).coeff j‖ ∧
      ∀ k : ℕ, ‖(F : PowerSeries ℚ_[2]).coeff k‖ ≤ ‖F‖ := by
  rcases eq_or_ne F 0 with rfl | hF
  · exact ⟨0, by simp, fun _ ↦ by simp⟩
  · obtain ⟨j, hj⟩ :=
      TauCeti.PowerSeries.exists_isDistinguished zero_lt_one F.2 (coe_tateAlgebraTwo_ne_zero hF)
    refine ⟨j, ?_, norm_coeff_le_norm F⟩
    simpa [← TauCeti.PowerSeries.norm_eq_gaussNorm] using hj.norm_coeff_mul_pow_eq.symm

/-- Equivalent minimum-valuation formula for the Gauss norm of a nonzero series
$F \in \mathbb{Q}_2\langle z \rangle$: there is an index $j$ with $b_j \neq 0$ attaining the
minimum valuation among all nonzero coefficients, and $\|F\|_{\mathrm{G}} = 2^{-\nu_2(b_j)}$. -/
theorem exists_norm_eq_two_zpow_neg_min_valuation {F : TateAlgebraTwo} (hF : F ≠ 0) :
    ∃ j : ℕ, (F : PowerSeries ℚ_[2]).coeff j ≠ 0 ∧
      ‖F‖ = (2 : ℝ) ^ (-((F : PowerSeries ℚ_[2]).coeff j).valuation) ∧
      ∀ k : ℕ, (F : PowerSeries ℚ_[2]).coeff k ≠ 0 →
        ((F : PowerSeries ℚ_[2]).coeff j).valuation ≤
          ((F : PowerSeries ℚ_[2]).coeff k).valuation := by
  obtain ⟨j, hj⟩ :=
    TauCeti.PowerSeries.exists_isDistinguished zero_lt_one F.2 (coe_tateAlgebraTwo_ne_zero hF)
  have hcj : (F : PowerSeries ℚ_[2]).coeff j ≠ 0 := hj.coeff_ne_zero
  have hnorm_eq : ‖F‖ = ‖(F : PowerSeries ℚ_[2]).coeff j‖ := by
    simpa [← TauCeti.PowerSeries.norm_eq_gaussNorm] using hj.norm_coeff_mul_pow_eq.symm
  refine ⟨j, hcj, hnorm_eq.trans (norm_padicTwo_eq_of_ne_zero hcj), fun k hck ↦ ?_⟩
  have hle : ‖(F : PowerSeries ℚ_[2]).coeff k‖ ≤ ‖(F : PowerSeries ℚ_[2]).coeff j‖ :=
    (norm_coeff_le_norm F k).trans_eq hnorm_eq
  rw [norm_padicTwo_eq_of_ne_zero hck, norm_padicTwo_eq_of_ne_zero hcj,
    zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2), neg_le_neg_iff] at hle
  exact hle

/-- Ultrametric triangle inequality for the Gauss norm on $\mathbb{Q}_2\langle z \rangle$. -/
theorem norm_add_le_max_tateAlgebraTwo (F G : TateAlgebraTwo) :
    ‖F + G‖ ≤ max ‖F‖ ‖G‖ :=
  IsUltrametricDist.norm_add_le_max F G

/-- The Tate algebra $\mathbb{Q}_2\langle z \rangle$ is complete with respect to the Gauss norm. -/
theorem completeSpace_tateAlgebraTwo : CompleteSpace TateAlgebraTwo :=
  inferInstance

/-- Evaluation $G(y) \in \mathbb{Q}_2$ of a restricted power series
$G \in \mathbb{Q}_2\langle z \rangle$ at a $2$-adic integer $y \in \mathbb{Z}_2$. -/
noncomputable def evalTateTwo (G : TateAlgebraTwo) (y : ℤ_[2]) : ℚ_[2] :=
  (G : PowerSeries ℚ_[2]).evalAt (y : ℚ_[2])

/-- Definitional expansion of `evalTateTwo` in terms of `PowerSeries.evalAt`. -/
theorem evalTateTwo_def (G : TateAlgebraTwo) (y : ℤ_[2]) :
    evalTateTwo G y = (G : PowerSeries ℚ_[2]).evalAt (y : ℚ_[2]) := by
  rfl

/-- Evaluation at $y \in \mathbb{Z}_2$ bundled as a ring homomorphism
$\mathbb{Q}_2\langle z \rangle \to+* \mathbb{Q}_2$. -/
noncomputable def evalTateTwoHom (y : ℤ_[2]) : TateAlgebraTwo →+* ℚ_[2] :=
  PowerSeries.IsRestricted.evalAtHom ℚ_[2] (norm_coe_padicInt_le_one y)

@[simp, grind =]
theorem evalTateTwoHom_apply (y : ℤ_[2]) (G : TateAlgebraTwo) :
    evalTateTwoHom y G = evalTateTwo G y := by
  rw [evalTateTwoHom, PowerSeries.IsRestricted.evalAtHom_apply, evalTateTwo_def]

@[simp, grind =]
theorem evalTateTwo_zero (y : ℤ_[2]) : evalTateTwo 0 y = 0 := by
  rw [← evalTateTwoHom_apply, map_zero]

@[simp, grind =]
theorem evalTateTwo_one (y : ℤ_[2]) : evalTateTwo 1 y = 1 := by
  rw [← evalTateTwoHom_apply, map_one]

@[simp, grind =]
theorem evalTateTwo_add (F G : TateAlgebraTwo) (y : ℤ_[2]) :
    evalTateTwo (F + G) y = evalTateTwo F y + evalTateTwo G y := by
  simpa only [evalTateTwoHom_apply] using map_add (evalTateTwoHom y) F G

@[simp, grind =]
theorem evalTateTwo_sub (F G : TateAlgebraTwo) (y : ℤ_[2]) :
    evalTateTwo (F - G) y = evalTateTwo F y - evalTateTwo G y := by
  simpa only [evalTateTwoHom_apply] using map_sub (evalTateTwoHom y) F G

@[simp, grind =]
theorem evalTateTwo_neg (G : TateAlgebraTwo) (y : ℤ_[2]) :
    evalTateTwo (-G) y = -evalTateTwo G y := by
  simpa only [evalTateTwoHom_apply] using map_neg (evalTateTwoHom y) G

@[simp, grind =]
theorem evalTateTwo_mul (F G : TateAlgebraTwo) (y : ℤ_[2]) :
    evalTateTwo (F * G) y = evalTateTwo F y * evalTateTwo G y := by
  simpa only [evalTateTwoHom_apply] using map_mul (evalTateTwoHom y) F G

@[simp, grind =]
theorem evalTateTwo_natCast (n : ℕ) (y : ℤ_[2]) :
    evalTateTwo (n : TateAlgebraTwo) y = n := by
  rw [← evalTateTwoHom_apply, map_natCast]

@[simp, grind =]
theorem evalTateTwo_intCast (z : ℤ) (y : ℤ_[2]) :
    evalTateTwo (z : TateAlgebraTwo) y = z := by
  rw [← evalTateTwoHom_apply, map_intCast]

@[simp, grind =]
theorem evalTateTwo_algebraMap (c : ℚ_[2]) (y : ℤ_[2]) :
    evalTateTwo (algebraMap ℚ_[2] TateAlgebraTwo c) y = c := by
  simp [evalTateTwo_def]

@[simp, grind =]
theorem evalTateTwo_smul (c : ℚ_[2]) (G : TateAlgebraTwo) (y : ℤ_[2]) :
    evalTateTwo (c • G) y = c * evalTateTwo G y := by
  rw [Algebra.smul_def, evalTateTwo_mul, evalTateTwo_algebraMap]

@[simp, grind =]
theorem evalTateTwo_sum {ι : Type*} (s : Finset ι) (f : ι → TateAlgebraTwo) (y : ℤ_[2]) :
    evalTateTwo (∑ i ∈ s, f i) y = ∑ i ∈ s, evalTateTwo (f i) y := by
  simpa only [evalTateTwoHom_apply] using map_sum (evalTateTwoHom y) f s

@[simp, grind =]
theorem evalTateTwo_at_zero (G : TateAlgebraTwo) :
    evalTateTwo G 0 = (G : PowerSeries ℚ_[2]).constantCoeff := by
  simp [evalTateTwo_def]

/-- For $G \in \mathbb{Q}_2\langle z \rangle$ and $y \in \mathbb{Z}_2$, the series
$\sum_{j=0}^\infty b_j y^j$ converges unconditionally to $G(y)$ in $\mathbb{Q}_2$. -/
theorem hasSum_evalTateTwo (G : TateAlgebraTwo) (y : ℤ_[2]) :
    HasSum (fun j ↦ (G : PowerSeries ℚ_[2]).coeff j * (y : ℚ_[2]) ^ j) (evalTateTwo G y) := by
  simpa only [smul_eq_mul, evalTateTwo_def] using
    PowerSeries.IsRestricted.hasSum_evalAt G.2 (norm_coe_padicInt_le_one y)

/-- Partial sums $G_N(y) = \sum_{j=0}^N b_j y^j$ converge in $\mathbb{Q}_2$ to $G(y)$ as
$N \to \infty$ for every $G \in \mathbb{Q}_2\langle z \rangle$ and $y \in \mathbb{Z}_2$. -/
theorem tendsto_partialSum_evalTateTwo (G : TateAlgebraTwo) (y : ℤ_[2]) :
    Filter.Tendsto
      (fun N ↦ ∑ j ∈ Finset.range (N + 1), (G : PowerSeries ℚ_[2]).coeff j * (y : ℚ_[2]) ^ j)
      Filter.atTop (nhds (evalTateTwo G y)) :=
  (hasSum_evalTateTwo G y).tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)

/-- Gauss-norm domination of evaluation on $\mathbb{Z}_2$: $|G(y)|_2 \le \|G\|_{\mathrm{G}}$ for
every $G \in \mathbb{Q}_2\langle z \rangle$ and $y \in \mathbb{Z}_2$. -/
theorem norm_evalTateTwo_le (G : TateAlgebraTwo) (y : ℤ_[2]) :
    ‖evalTateTwo G y‖ ≤ ‖G‖ := by
  rw [evalTateTwo_def, TauCeti.PowerSeries.norm_eq_gaussNorm]
  exact PowerSeries.norm_evalAt_le_gaussNorm
    (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted G.2) (norm_coe_padicInt_le_one y)

/-- Evaluation on $\mathbb{Z}_2$ is $1$-Lipschitz in the Gauss norm:
$|F(y) - G(y)|_2 \le \|F - G\|_{\mathrm{G}}$. -/
theorem norm_evalTateTwo_sub_le (F G : TateAlgebraTwo) (y : ℤ_[2]) :
    ‖evalTateTwo F y - evalTateTwo G y‖ ≤ ‖F - G‖ := by
  rw [← evalTateTwo_sub]
  exact norm_evalTateTwo_le (F - G) y

/-- Pointwise evaluation at $y \in \mathbb{Z}_2$ is continuous on $\mathbb{Q}_2\langle z \rangle$
with respect to the Gauss norm. -/
theorem continuous_evalTateTwo_left (y : ℤ_[2]) :
    Continuous (fun G : TateAlgebraTwo ↦ evalTateTwo G y) := by
  refine Metric.continuous_iff.mpr fun G ε hε ↦ ⟨ε, hε, fun F hFG ↦ ?_⟩
  rw [dist_eq_norm] at hFG ⊢
  exact (norm_evalTateTwo_sub_le F G y).trans_lt hFG

/-- Termwise evaluation at $y \in \mathbb{Z}_2$ commutes with convergent series in
$\mathbb{Q}_2\langle z \rangle$. -/
theorem hasSum_evalTateTwo_of_hasSum {ι : Type*} {f : ι → TateAlgebraTwo} {F : TateAlgebraTwo}
    (h : HasSum f F) (y : ℤ_[2]) :
    HasSum (fun i ↦ evalTateTwo (f i) y) (evalTateTwo F y) := by
  let φ : TateAlgebraTwo →+ ℚ_[2] :=
    { toFun := fun G ↦ evalTateTwo G y
      map_zero' := evalTateTwo_zero y
      map_add' := fun A B ↦ evalTateTwo_add A B y }
  exact h.map φ (continuous_evalTateTwo_left y)

/-! ### 3. Strassmann's theorem and constant-shift invariance -/

/-- The maximum coefficient norm $M(G) = \|G\|_{\mathrm{G}}$ of
$G \in \mathbb{Q}_2\langle z \rangle$ in the statement of Strassmann's theorem. -/
noncomputable def strassmannMax (G : TateAlgebraTwo) : ℝ :=
  ‖G‖

/-- Definitional equality $M(G) = \|G\|_{\mathrm{G}}$. -/
theorem strassmannMax_def (G : TateAlgebraTwo) : strassmannMax G = ‖G‖ := by
  rfl

/-- The Strassmann degree $N(G) = \max\{j \ge 0 : |b_j|_2 = M(G)\}$ of a nonzero series
$G \in \mathbb{Q}_2\langle z \rangle$. -/
noncomputable def strassmannDeg (G : TateAlgebraTwo) (hG : G ≠ 0) : ℕ :=
  (TauCeti.PowerSeries.exists_isDistinguished zero_lt_one G.2
    (coe_tateAlgebraTwo_ne_zero hG)).choose

/-- A nonzero series $G \in \mathbb{Q}_2\langle z \rangle$ is distinguished of degree
`strassmannDeg G hG` at radius $1$. -/
theorem isDistinguished_strassmannDeg (G : TateAlgebraTwo) (hG : G ≠ 0) :
    TauCeti.PowerSeries.IsDistinguished (1 : ℝ) (strassmannDeg G hG) (G : PowerSeries ℚ_[2]) :=
  (TauCeti.PowerSeries.exists_isDistinguished zero_lt_one G.2
    (coe_tateAlgebraTwo_ne_zero hG)).choose_spec

/-- Defining property of $N(G) = \text{`strassmannDeg G hG`}$: the coefficient in degree $N(G)$
attains $M(G)$ and every coefficient of strictly higher degree has strictly smaller norm. -/
theorem strassmannDeg_spec (G : TateAlgebraTwo) (hG : G ≠ 0) :
    ‖(G : PowerSeries ℚ_[2]).coeff (strassmannDeg G hG)‖ = strassmannMax G ∧
      ∀ j : ℕ, strassmannDeg G hG < j →
        ‖(G : PowerSeries ℚ_[2]).coeff j‖ < strassmannMax G := by
  have hd := isDistinguished_strassmannDeg G hG
  refine ⟨?_, fun j hj ↦ ?_⟩
  · simpa [strassmannMax_def, ← TauCeti.PowerSeries.norm_eq_gaussNorm] using
      hd.norm_coeff_mul_pow_eq
  · simpa [strassmannMax_def, ← TauCeti.PowerSeries.norm_eq_gaussNorm] using
      hd.norm_coeff_mul_pow_lt j hj

/-- Uniqueness characterization of `strassmannDeg G hG`. -/
theorem strassmannDeg_eq_iff (G : TateAlgebraTwo) (hG : G ≠ 0) (n : ℕ) :
    strassmannDeg G hG = n ↔
      ‖(G : PowerSeries ℚ_[2]).coeff n‖ = strassmannMax G ∧
        ∀ j : ℕ, n < j → ‖(G : PowerSeries ℚ_[2]).coeff j‖ < strassmannMax G := by
  refine ⟨fun h ↦ h ▸ strassmannDeg_spec G hG, fun ⟨heq, hlt⟩ ↦ ?_⟩
  have hn : TauCeti.PowerSeries.IsDistinguished (1 : ℝ) n (G : PowerSeries ℚ_[2]) :=
    ⟨by simpa [strassmannMax_def, ← TauCeti.PowerSeries.norm_eq_gaussNorm] using heq,
     fun j hj ↦ by
       simpa [strassmannMax_def, ← TauCeti.PowerSeries.norm_eq_gaussNorm] using hlt j hj⟩
  exact (isDistinguished_strassmannDeg G hG).unique hn

/-- **Strassmann's theorem** on $\mathbb{Z}_2$: a nonzero series
$G \in \mathbb{Q}_2\langle z \rangle$ has at most $N(G)$ distinct zeros in $\mathbb{Z}_2$. -/
theorem encard_zeros_le_strassmannDeg (G : TateAlgebraTwo) (hG : G ≠ 0) :
    {y : ℤ_[2] | evalTateTwo G y = 0}.encard ≤ strassmannDeg G hG := by
  have hinj : Function.Injective ((↑) : ℤ_[2] → ℚ_[2]) := fun _ _ h ↦ PadicInt.coe_inj.mp h
  have himg :
      (((↑) : ℤ_[2] → ℚ_[2]) '' {y : ℤ_[2] | evalTateTwo G y = 0}).encard =
        {y : ℤ_[2] | evalTateTwo G y = 0}.encard :=
    hinj.encard_image _
  rw [← himg]
  have hsub : ((↑) : ℤ_[2] → ℚ_[2]) '' {y : ℤ_[2] | evalTateTwo G y = 0} ⊆
      {x : ℚ_[2] | ‖x‖ ≤ (1 : ℝ) ∧ (G : PowerSeries ℚ_[2]).evalAt x = 0} := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨norm_coe_padicInt_le_one y, evalTateTwo_def G y ▸ hy⟩
  exact (Set.encard_le_encard hsub).trans
    ((isDistinguished_strassmannDeg G hG).encard_setOf_evalAt_eq_zero_le G.2)

/-- Every nonzero series $G \in \mathbb{Q}_2\langle z \rangle$ has only finitely many zeros in
$\mathbb{Z}_2$. -/
theorem finite_zeros_of_ne_zero {G : TateAlgebraTwo} (hG : G ≠ 0) :
    {y : ℤ_[2] | evalTateTwo G y = 0}.Finite :=
  Set.finite_of_encard_le_coe (encard_zeros_le_strassmannDeg G hG)

/-- Subtracting the constant coefficient from $F \in \mathbb{Q}_2\langle z \rangle$ yields a nonzero
series if and only if $F$ has a nonzero coefficient in some positive degree $j \ge 1$. -/
theorem sub_constantCoeff_ne_zero_iff (F : TateAlgebraTwo) :
    F - algebraMap ℚ_[2] TateAlgebraTwo ((F : PowerSeries ℚ_[2]).constantCoeff) ≠ 0 ↔
      ∃ j ≥ 1, (F : PowerSeries ℚ_[2]).coeff j ≠ 0 := by
  constructor
  · intro hne
    by_contra! hall
    apply hne
    apply Subtype.ext
    ext j
    simp only [AddSubgroupClass.coe_sub, ZeroMemClass.coe_zero,
      TauCeti.PowerSeries.coe_algebraMap_isRestrictedSubring, Algebra.algebraMap_self_apply,
      map_sub, map_zero]
    rcases eq_or_ne j 0 with rfl | hj
    · simp [PowerSeries.coeff_zero_eq_constantCoeff]
    · simp [PowerSeries.coeff_C, hj, hall j (Nat.one_le_iff_ne_zero.mpr hj)]
  · rintro ⟨j, hj, hcj⟩ h0
    apply hcj
    have hcoeff := congrArg (PowerSeries.coeff j ∘ Subtype.val) h0
    have hj0 : j ≠ 0 := by omega
    simpa [TauCeti.PowerSeries.coe_algebraMap_isRestrictedSubring, PowerSeries.coeff_C, hj0] using
      hcoeff

/-- If $F \in \mathbb{Q}_2\langle z \rangle$ takes distinct values at two points of $\mathbb{Z}_2$,
then $F$ is nonconstant, i.e., subtracting its constant coefficient leaves a nonzero series. -/
theorem sub_constantCoeff_ne_zero_of_evalTateTwo_ne {F : TateAlgebraTwo} {y₁ y₂ : ℤ_[2]}
    (hne : evalTateTwo F y₁ ≠ evalTateTwo F y₂) :
    F - algebraMap ℚ_[2] TateAlgebraTwo ((F : PowerSeries ℚ_[2]).constantCoeff) ≠ 0 := by
  intro h0
  have heq : F = algebraMap ℚ_[2] TateAlgebraTwo ((F : PowerSeries ℚ_[2]).constantCoeff) :=
    sub_eq_zero.mp h0
  apply hne
  rw [heq, evalTateTwo_algebraMap, evalTateTwo_algebraMap]

/-- If $F \in \mathbb{Q}_2\langle z \rangle$ is nonconstant, then $F - c$ is nonzero in
$\mathbb{Q}_2\langle z \rangle$ for every scalar $c \in \mathbb{Q}_2$. -/
theorem sub_algebraMap_ne_zero_of_sub_constantCoeff_ne_zero {F : TateAlgebraTwo}
    (hF : F - algebraMap ℚ_[2] TateAlgebraTwo ((F : PowerSeries ℚ_[2]).constantCoeff) ≠ 0)
    (c : ℚ_[2]) :
    F - algebraMap ℚ_[2] TateAlgebraTwo c ≠ 0 := by
  obtain ⟨j, hj, hcj⟩ := (sub_constantCoeff_ne_zero_iff F).mp hF
  intro h0
  apply hcj
  have hcoeff := congrArg (PowerSeries.coeff j ∘ Subtype.val) h0
  have hj0 : j ≠ 0 := by omega
  simpa [TauCeti.PowerSeries.coe_algebraMap_isRestrictedSubring, PowerSeries.coeff_C, hj0] using
    hcoeff

/-- Constant-shift Strassmann degree bound: for any nonconstant
$F \in \mathbb{Q}_2\langle z \rangle$ and every $c \in \mathbb{Q}_2$, the Strassmann degree of
$F - c$ never exceeds that of $F - F(0)$. -/
theorem strassmannDeg_sub_algebraMap_le {F : TateAlgebraTwo}
    (hF : F - algebraMap ℚ_[2] TateAlgebraTwo ((F : PowerSeries ℚ_[2]).constantCoeff) ≠ 0)
    (c : ℚ_[2]) :
    strassmannDeg (F - algebraMap ℚ_[2] TateAlgebraTwo c)
        (sub_algebraMap_ne_zero_of_sub_constantCoeff_ne_zero hF c) ≤
      strassmannDeg
        (F - algebraMap ℚ_[2] TateAlgebraTwo ((F : PowerSeries ℚ_[2]).constantCoeff)) hF := by
  set F₀ := F - algebraMap ℚ_[2] TateAlgebraTwo ((F : PowerSeries ℚ_[2]).constantCoeff)
  set G := F - algebraMap ℚ_[2] TateAlgebraTwo c
  have hG : G ≠ 0 := sub_algebraMap_ne_zero_of_sub_constantCoeff_ne_zero hF c
  set s := strassmannDeg F₀ hF
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hc0 : (F₀ : PowerSeries ℚ_[2]).coeff s = 0 := by
      rw [hs0]
      simp [F₀, TauCeti.PowerSeries.coe_algebraMap_isRestrictedSubring,
        PowerSeries.coeff_zero_eq_constantCoeff]
    exact (isDistinguished_strassmannDeg F₀ hF).coeff_ne_zero hc0
  have hcoeff_eq {k : ℕ} (hk : k ≠ 0) :
      (G : PowerSeries ℚ_[2]).coeff k = (F₀ : PowerSeries ℚ_[2]).coeff k := by
    simp [G, F₀, TauCeti.PowerSeries.coe_algebraMap_isRestrictedSubring, PowerSeries.coeff_C, hk]
  have hnorm_le : strassmannMax F₀ ≤ strassmannMax G := by
    rw [← (strassmannDeg_spec F₀ hF).1, ← hcoeff_eq hs_ne, strassmannMax_def]
    exact norm_coeff_le_norm G s
  refine (isDistinguished_strassmannDeg G hG).le_of_forall_lt fun m hm ↦ ?_
  have hm_ne : m ≠ 0 := by omega
  have hlt : ‖(G : PowerSeries ℚ_[2]).coeff m‖ < strassmannMax G := by
    rw [hcoeff_eq hm_ne]
    exact ((strassmannDeg_spec F₀ hF).2 m hm).trans_le hnorm_le
  simpa [strassmannMax_def, ← TauCeti.PowerSeries.norm_eq_gaussNorm] using hlt

/-- Uniform fiber cardinality bound on $\mathbb{Z}_2$: for any nonconstant
$F \in \mathbb{Q}_2\langle z \rangle$ and every $c \in \mathbb{Q}_2$, the fiber
$\{y \in \mathbb{Z}_2 : F(y) = c\}$ has cardinality at most $N(F - F(0))$. -/
theorem encard_zeros_sub_algebraMap_le {F : TateAlgebraTwo}
    (hF : F - algebraMap ℚ_[2] TateAlgebraTwo ((F : PowerSeries ℚ_[2]).constantCoeff) ≠ 0)
    (c : ℚ_[2]) :
    {y : ℤ_[2] | evalTateTwo F y = c}.encard ≤
      strassmannDeg
        (F - algebraMap ℚ_[2] TateAlgebraTwo ((F : PowerSeries ℚ_[2]).constantCoeff)) hF := by
  have hset : {y : ℤ_[2] | evalTateTwo F y = c} =
      {y : ℤ_[2] | evalTateTwo (F - algebraMap ℚ_[2] TateAlgebraTwo c) y = 0} := by
    ext y
    simp [sub_eq_zero]
  rw [hset]
  exact (encard_zeros_le_strassmannDeg _
    (sub_algebraMap_ne_zero_of_sub_constantCoeff_ne_zero hF c)).trans
    (Nat.cast_le.mpr (strassmannDeg_sub_algebraMap_le hF c))

/-! ### 4. Binomial polynomials $\binom{z}{r}$ in $\mathbb{Q}_2\langle z \rangle$ and Legendre -/

/-- The degree-$r$ binomial polynomial
$\binom{z}{r} = (r!)^{-1} z(z - 1)\cdots(z - r + 1) \in \mathbb{Q}_2[z]$. -/
noncomputable def binomPoly (r : ℕ) : Polynomial ℚ_[2] :=
  (r.factorial : ℚ_[2])⁻¹ • (descPochhammer ℤ r).map (Int.castRingHom ℚ_[2])

/-- Definitional expansion of `binomPoly`. -/
theorem binomPoly_def (r : ℕ) :
    binomPoly r =
      (r.factorial : ℚ_[2])⁻¹ • (descPochhammer ℤ r).map (Int.castRingHom ℚ_[2]) := by
  rfl

@[simp, grind =]
theorem binomPoly_zero : binomPoly 0 = 1 := by
  simp [binomPoly_def]

@[simp, grind =]
theorem binomPoly_one : binomPoly 1 = Polynomial.X := by
  simp [binomPoly_def]

/-- The binomial polynomial $\binom{z}{r}$ viewed as an element of the Tate algebra
$\mathbb{Q}_2\langle z \rangle$. -/
noncomputable def binomTate (r : ℕ) : TateAlgebraTwo :=
  ⟨(binomPoly r : PowerSeries ℚ_[2]), TauCeti.PowerSeries.isRestricted_polynomial _⟩

/-- Definitional expansion of `binomTate`. -/
theorem binomTate_def (r : ℕ) :
    binomTate r =
      ⟨(binomPoly r : PowerSeries ℚ_[2]), TauCeti.PowerSeries.isRestricted_polynomial _⟩ := by
  rfl

@[simp, grind =]
theorem coe_binomTate (r : ℕ) :
    ((binomTate r : TateAlgebraTwo) : PowerSeries ℚ_[2]) = (binomPoly r : PowerSeries ℚ_[2]) := by
  rfl

@[simp, grind =]
theorem binomTate_zero : binomTate 0 = 1 := by
  apply Subtype.ext
  simp

/-- Evaluating `binomTate r` at any $2$-adic integer $y \in \mathbb{Z}_2$ yields the $2$-adic
binomial coefficient `Ring.choose y r` coerced to $\mathbb{Q}_2$. -/
theorem evalTateTwo_binomTate (r : ℕ) (y : ℤ_[2]) :
    evalTateTwo (binomTate r) y = ((Ring.choose y r : ℤ_[2]) : ℚ_[2]) := by
  rw [evalTateTwo_def, coe_binomTate, PowerSeries.evalAt_coe, Polynomial.coe_aeval_eq_eval,
    binomPoly_def, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_map]
  have hhom : PadicInt.Coe.ringHom.comp RingHom.smulOneHom = Int.castRingHom ℚ_[2] :=
    Subsingleton.elim _ _
  have hZ : (descPochhammer ℤ r).smeval y = r.factorial • Ring.choose y r :=
    Ring.descPochhammer_eq_factorial_smul_choose y r
  have heval : Polynomial.eval₂ (Int.castRingHom ℚ_[2]) (y : ℚ_[2]) (descPochhammer ℤ r) =
      (r.factorial : ℚ_[2]) * ((Ring.choose y r : ℤ_[2]) : ℚ_[2]) := by
    have hmap := congrArg PadicInt.Coe.ringHom hZ
    rw [← Polynomial.eval₂_smulOneHom_eq_smeval, Polynomial.hom_eval₂, hhom,
      PadicInt.Coe.ringHom_apply, map_nsmul, nsmul_eq_mul, PadicInt.Coe.ringHom_apply] at hmap
    exact hmap
  have hfac : (r.factorial : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  rw [heval, inv_mul_cancel_left₀ hfac]

/-- Evaluating `binomTate r` at a natural number $m \in \mathbb{N} \subseteq \mathbb{Z}_2$ yields
the classical binomial coefficient $\binom{m}{r}$. -/
@[simp, grind =]
theorem evalTateTwo_binomTate_natCast (r m : ℕ) :
    evalTateTwo (binomTate r) (m : ℤ_[2]) = (m.choose r : ℚ_[2]) := by
  rw [evalTateTwo_binomTate, Ring.choose_natCast, PadicInt.coe_natCast]

/-- **Legendre's formula** at the prime $2$:
$\nu_2(r!) = \sum_{\ell=1}^r \lfloor r / 2^\ell \rfloor$. -/
theorem padicValNat_two_factorial_eq_sum (r : ℕ) :
    padicValNat 2 r.factorial = ∑ l ∈ Finset.Icc 1 r, r / 2 ^ l := by
  have hlog : Nat.log 2 r < r + 1 := by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · rw [Nat.log_lt_iff_lt_pow (by omega) hr]
      exact (Nat.lt_pow_self (by omega)).trans
        (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self r))
  have hI : Finset.Ico 1 (r + 1) = Finset.Icc 1 r := by
    ext l
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [Nat.padicValNat_def, multiplicity_factorial (p := 2) hlog, hI]

/-- Upper bound $\nu_2(r!) \le r - 1$ for every positive integer $r \ge 1$. -/
theorem padicValNat_two_factorial_le_pred {r : ℕ} (hr : 1 ≤ r) :
    padicValNat 2 r.factorial ≤ r - 1 := by
  rw [Nat.padicValNat_def]
  have hlt : multiplicity 2 r.factorial < r :=
    multiplicity_factorial_lt_of_ne_zero 2 (by omega)
  omega

/-- Exact $2$-adic norm of $(r!)^{-1}$ in $\mathbb{Q}_2$: $\|(r!)^{-1}\|_2 = 2^{\nu_2(r!)}$. -/
theorem norm_inv_factorial_padicTwo_eq (r : ℕ) :
    ‖((r.factorial : ℚ_[2])⁻¹)‖ = (2 : ℝ) ^ (padicValNat 2 r.factorial) := by
  have hfac : (r.factorial : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  rw [norm_inv, norm_padicTwo_eq_of_ne_zero hfac, Padic.valuation_natCast,
    ← Nat.padicValNat_def, ← zpow_neg, neg_neg, zpow_natCast]

/-- For every integer $r \ge 1$, the $2$-adic norm of $(r!)^{-1}$ satisfies
$\|(r!)^{-1}\|_2 \le 2^{r - 1}$. -/
theorem norm_inv_factorial_padicTwo_le {r : ℕ} (hr : 1 ≤ r) :
    ‖((r.factorial : ℚ_[2])⁻¹)‖ ≤ (2 : ℝ) ^ (r - 1) := by
  rw [norm_inv_factorial_padicTwo_eq]
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (padicValNat_two_factorial_le_pred hr)

/-- The Gauss norm of the binomial polynomial $\binom{z}{r} \in \mathbb{Q}_2\langle z \rangle$ is
bounded above by $\|(r!)^{-1}\|_2$. -/
theorem norm_binomTate_le (r : ℕ) :
    ‖binomTate r‖ ≤ ‖((r.factorial : ℚ_[2])⁻¹)‖ := by
  rw [norm_tateAlgebraTwo_le_iff]
  intro j
  rw [coe_binomTate, Polynomial.coeff_coe, binomPoly_def, Polynomial.smul_eq_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_map, Int.coe_castRingHom, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)

/-- Gauss-norm bound for integer-scaled binomial polynomials: whenever $r \ge 1$ and $2^{2r} \mid d$
in $\mathbb{Z}$, one has $\|d \binom{z}{r}\|_{\mathrm{G}} \le 2^{-(r + 1)}$. -/
theorem norm_intCast_smul_binomTate_le {r : ℕ} (hr : 1 ≤ r) {d : ℤ}
    (hd : (2 : ℤ) ^ (2 * r) ∣ d) :
    ‖(d : ℚ_[2]) • binomTate r‖ ≤ (2 : ℝ) ^ (-(r + 1 : ℤ)) := by
  have hd_norm : ‖(d : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-((2 * r : ℕ) : ℤ)) :=
    (two_pow_dvd_int_iff_norm_padicTwo_le (2 * r) d).mp hd
  have hb_norm : ‖binomTate r‖ ≤ (2 : ℝ) ^ ((r - 1 : ℕ) : ℤ) := by
    rw [zpow_natCast]
    exact (norm_binomTate_le r).trans (norm_inv_factorial_padicTwo_le hr)
  calc
    ‖(d : ℚ_[2]) • binomTate r‖
        ≤ ‖(d : ℚ_[2])‖ * ‖binomTate r‖ := norm_smul_le _ _
    _ ≤ (2 : ℝ) ^ (-((2 * r : ℕ) : ℤ)) * (2 : ℝ) ^ ((r - 1 : ℕ) : ℤ) :=
        mul_le_mul hd_norm hb_norm (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ (-((2 * r : ℕ) : ℤ) + ((r - 1 : ℕ) : ℤ)) :=
        (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _).symm
    _ = (2 : ℝ) ^ (-(r + 1 : ℤ)) := by
        congr 1
        omega

/-- Coefficientwise additive $2$-adic valuation bound: whenever $r \ge 1$ and $2^{2r} \mid d$,
every power-series coefficient of $d \binom{z}{r}$ has additive $2$-adic valuation at least
$r + 1$. -/
theorem le_addValuation_coeff_intCast_smul_binomTate {r : ℕ} (hr : 1 ≤ r) {d : ℤ}
    (hd : (2 : ℤ) ^ (2 * r) ∣ d) (j : ℕ) :
    ((r + 1 : ℤ) : WithTop ℤ) ≤
      Padic.addValuation
        ((((d : ℚ_[2]) • binomTate r : TateAlgebraTwo) : PowerSeries ℚ_[2]).coeff j) := by
  set c := (((d : ℚ_[2]) • binomTate r : TateAlgebraTwo) : PowerSeries ℚ_[2]).coeff j
  rcases eq_or_ne c 0 with hc | hc
  · rw [hc, addValuation_padicTwo_zero]
    exact le_top
  · have hle : ‖c‖ ≤ (2 : ℝ) ^ (-(r + 1 : ℤ)) :=
      (norm_coeff_le_norm ((d : ℚ_[2]) • binomTate r) j).trans
        (norm_intCast_smul_binomTate_le hr hd)
    rw [norm_padicTwo_eq_of_ne_zero hc,
      zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2), neg_le_neg_iff] at hle
    rw [Padic.addValuation.apply hc, WithTop.coe_le_coe]
    exact hle

/-- Any integer sequence $(c_r)_{r \ge 0}$ satisfying $2^{2r} \mid c_r$ for all $r \ge 1$ defines a
Gauss-norm summable Mahler--Newton series $\sum_{r=0}^\infty c_r \binom{z}{r}$ in
$\mathbb{Q}_2\langle z \rangle$. -/
theorem summable_intCast_smul_binomTate {c : ℕ → ℤ}
    (hc : ∀ r : ℕ, 1 ≤ r → (2 : ℤ) ^ (2 * r) ∣ c r) :
    Summable (fun r ↦ (c r : ℚ_[2]) • binomTate r) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  have hgeom : Filter.Tendsto (fun r : ℕ ↦ ((2 : ℝ)⁻¹) ^ (r + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp
      (Filter.tendsto_add_atTop_nat 1)
  refine squeeze_zero_norm' ?_ hgeom
  filter_upwards [Filter.eventually_ge_atTop 1] with r hr
  refine (norm_intCast_smul_binomTate_le hr (hc r hr)).trans_eq ?_
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  push_cast
  rfl

/-- Evaluating $\sum_{r=0}^\infty c_r \binom{z}{r} \in \mathbb{Q}_2\langle z \rangle$ at any
$y \in \mathbb{Z}_2$ sums the $2$-adic series $\sum_{r=0}^\infty c_r \binom{y}{r}$ in
$\mathbb{Q}_2$. -/
theorem hasSum_evalTateTwo_tsum_intCast_smul_binomTate {c : ℕ → ℤ}
    (hc : ∀ r : ℕ, 1 ≤ r → (2 : ℤ) ^ (2 * r) ∣ c r) (y : ℤ_[2]) :
    HasSum (fun r ↦ (c r : ℚ_[2]) * ((Ring.choose y r : ℤ_[2]) : ℚ_[2]))
      (evalTateTwo (∑' r, (c r : ℚ_[2]) • binomTate r) y) := by
  simpa only [evalTateTwo_smul, evalTateTwo_binomTate] using
    hasSum_evalTateTwo_of_hasSum (summable_intCast_smul_binomTate hc).hasSum y

/-- At any natural number $m \in \mathbb{N} \subseteq \mathbb{Z}_2$, the Mahler--Newton series
$\sum_{r=0}^\infty c_r \binom{z}{r} \in \mathbb{Q}_2\langle z \rangle$ evaluates to the finite sum
$\sum_{r=0}^m c_r \binom{m}{r}$. -/
theorem evalTateTwo_tsum_intCast_smul_binomTate_natCast {c : ℕ → ℤ}
    (hc : ∀ r : ℕ, 1 ≤ r → (2 : ℤ) ^ (2 * r) ∣ c r) (m : ℕ) :
    evalTateTwo (∑' r, (c r : ℚ_[2]) • binomTate r) (m : ℤ_[2]) =
      ∑ r ∈ Finset.range (m + 1), (c r : ℚ_[2]) * (m.choose r : ℚ_[2]) := by
  have hsum := hasSum_evalTateTwo_tsum_intCast_smul_binomTate hc (m : ℤ_[2])
  rw [← hsum.tsum_eq, tsum_eq_sum (s := Finset.range (m + 1))]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Ring.choose_natCast, PadicInt.coe_natCast]
  · intro r hr
    have hmr : m < r := by
      rw [Finset.mem_range, not_lt] at hr
      omega
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hmr]
    simp

end Papers.arxiv_2608_00575
