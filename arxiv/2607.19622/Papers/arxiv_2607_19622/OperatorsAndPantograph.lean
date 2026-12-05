module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Negative-index
   $u$-deformed homogeneous functions and Ramanujan partial theta functions", arXiv:2607.19622v1,
   https://arxiv.org/abs/2607.19622. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19622.DeformedHomogeneous

/-!
# Deformed $q$-Exponential Operator and Pantograph $q$-Difference Equations

Formalization of Sections 4 and 5 of `arXiv:2607.19622v1` (Ronald Orozco López, *Negative-index
$u$-deformed homogeneous functions and Ramanujan partial theta functions*), realizing
$\mathrm{R}_\alpha(x, y; u \mid q)$ via the $u$-deformed $q$-exponential operator
$\mathcal{E}(y D_{q,x} \mid u)$ acting on $x^\alpha$ and deriving pantograph-type and
proportional functional-difference equations along with their polynomial, negative-index partial
theta, and Cauchy specializations.

## Main declarations

* `deformedQExpOpTerm`, `deformedQExpOp`, `formalDeformedQExpOp`, `deformedQExpOp_zero_y`,
  `deformedQExpOp_zero_u`, `formalDeformedQExpOp_zero_u`.
* `deformedQExpOpTerm_cpow`, `formalDeformedQExpOp_cpow`, `summable_deformedQExpOpTerm_cpow_iff`,
  `deformedQExpOp_cpow`, `deformedQExpOp_cpow_natCast_eq_sum`,
  `differentiable_deformedQExpOp_cpow_of_lt`, `differentiableOn_deformedQExpOp_cpow_of_eq`,
  `not_summable_deformedQExpOpTerm_cpow_of_gt`.
* `formalPantograph_first`, `pantograph_first`, `formalPantograph_second`, `pantograph_second`,
  `pantograph_theorem`, `formalPantograph_diff_inv`, `pantograph_diff_inv`.
* `formalProportionalFuncDiff`, `proportionalFuncDiff_of_summable`, `proportionalFuncDiff`,
  `proportionalFuncDiff_example_one`, `errata_example2_prefactor_counterexample`,
  `formalPartialTheta_pantograph`, `partialTheta_pantograph`,
  `formalProportionalFuncDiff_cauchy`, `proportionalFuncDiff_cauchy`.

## Source correspondence

* Section 4 (`main.tex` lines 572–648): `deformedQExpOp`, `formalDeformedQExpOp`,
  `deformedQExpOp_zero_u` and `formalDeformedQExpOp_zero_u` (lines 587–593), Proposition 3
  (`\label{prop_translation}`, `deformedQExpOp_cpow`, `formalDeformedQExpOp_cpow`, lines 597–607),
  and the polynomial/analytic continuation remark (lines 645–647).
* Section 5 (`main.tex` lines 649–843): Theorem 2 (`\label{eqn_gpfde2}`,
  `pantograph_first`, `pantograph_second`, `pantograph_theorem`, lines 653–679), difference-form
  equation (`pantograph_diff_inv`, lines 761–767), proportional functional-difference equation
  (`\label{eqn_PFD}`, `proportionalFuncDiff`, lines 772–780), Example 1
  (`proportionalFuncDiff_example_one`, lines 782–796), Example 2 (`partialTheta_pantograph`,
  lines 798–821), and Example 3 (`\label{eqn_prod_alpha}`, `proportionalFuncDiff_cauchy`,
  lines 823–840).

## Formalization Notes

* In the first display of Example 2 (`main.tex` lines 801–805 of `arXiv:2607.19622v1`), the
  formula $\mathrm{R}_{-1}(x, y; u \mid q) = \Theta(-y / (q x), u / q)$ omits the prefactor
  $x^{-1}$ that appears in the proof of Theorem 3 (`main.tex` line 889) and in the inverse
  formula of Example 5 (`main.tex` line 982). For $x = 2$, $y = 0$, $q = 1 / 2$, $u = 1 / 4$,
  one has $\mathrm{R}_{-1}(2, 0; 1 / 4 \mid 1 / 2) = 1 / 2 \ne 1 = \Theta(0, 1 / 2)$
  (`errata_example2_prefactor_counterexample`). Multiplying the proportional functional-difference
  equation by $x$ cancels the $x^{-1}$ prefactor, so the partial theta
  identity in the second display of Example 2 (`main.tex` lines 809–816) holds as stated for
  all $x \ne 0$ (`partialTheta_pantograph`).
-/

@[expose] public section

open scoped PowerSeries

namespace Papers.arxiv_2607_19622

/-! ### Private algebraic and summability helpers -/

private lemma pantograph_choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

private lemma pantograph_choose_two_add_two_ne_zero (k : ℕ) : (k + 2).choose 2 ≠ 0 := by
  rw [pantograph_choose_two_succ (k + 1), pantograph_choose_two_succ k]; omega

private lemma pantograph_norm_ofReal_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_of_nonneg hq0.le]; exact hq1

private lemma pantograph_qPochhammer_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    TauCeti.qPochhammer (q : ℂ) (q : ℂ) n ≠ 0 :=
  QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one (pantograph_norm_ofReal_lt_one hq0 hq1) n

private lemma pantograph_one_sub_pow_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    1 - (q : ℂ) ^ (k + 1) ≠ 0 := by
  have hlt : ‖(q : ℂ) ^ (k + 1)‖ < 1 := by
    rw [norm_pow, Complex.norm_of_nonneg hq0.le]
    exact pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)
  intro h; rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma pantograph_cpow_ne_zero {z : ℂ} (hz : z ≠ 0) (β : ℂ) : z ^ β ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hz]; exact Complex.exp_ne_zero _

private lemma pantograph_mul_cpow_eq_cpow_add_one {x : ℂ} (hx : x ≠ 0) (β : ℂ) :
    x * x ^ β = x ^ (β + 1) := by
  calc x * x ^ β = x ^ (1 : ℂ) * x ^ β := by rw [Complex.cpow_one]
    _ = x ^ (β + 1) := by rw [← Complex.cpow_add _ _ hx, add_comm]

private lemma pantograph_norm_cpow_one_sub {q : ℝ} (hq0 : 0 < q) (α : ℂ) :
    ‖(q : ℂ) ^ (1 - α)‖ = q * ‖(q : ℂ) ^ (-α)‖ := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [show (1 : ℂ) - α = 1 + (-α) by ring, Complex.cpow_add 1 (-α) hqC, Complex.cpow_one,
    norm_mul, Complex.norm_of_nonneg hq0.le]

private lemma pantograph_tsum_of_succ_decomp {f g₁ g₂ : ℕ → ℂ} {c₁ c₂ : ℂ}
    (hs1 : Summable g₁) (hs2 : Summable g₂) (h0 : f 0 = c₁ * g₁ 0)
    (hsucc : ∀ k : ℕ, f (k + 1) = c₁ * g₁ (k + 1) + c₂ * g₂ k) :
    ∑' k : ℕ, f k = c₁ * (∑' k : ℕ, g₁ k) + c₂ * (∑' k : ℕ, g₂ k) := by
  have hs1' : HasSum (fun k : ℕ ↦ c₁ * g₁ (k + 1)) (c₁ * (∑' k : ℕ, g₁ k) - f 0) := by
    simpa only [Finset.sum_range_one, h0] using (hasSum_nat_add_iff' 1).mpr (hs1.hasSum.mul_left c₁)
  have hcomb := (hs1'.add (hs2.hasSum.mul_left c₂)).congr_fun hsucc
  have hfull : HasSum f (c₁ * (∑' k : ℕ, g₁ k) + c₂ * (∑' k : ℕ, g₂ k)) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]; convert hcomb using 1; ring
  exact hfull.tsum_eq

private lemma pantograph_cpow_sub_one_eq_pow {q : ℝ} (hq0 : 0 < q) {α : ℂ}
    (h1 : 1 - (q : ℂ) ^ α ≠ 0) {n : ℕ} (hn : (q : ℂ) ^ α = (q : ℂ) ^ n) :
    (q : ℂ) ^ (α - 1) = (q : ℂ) ^ (n - 1) := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rcases n with _ | m
  · exfalso; apply h1; rw [hn, pow_zero, sub_self]
  · rw [Complex.cpow_sub α 1 hqC, Complex.cpow_one, hn, Nat.add_sub_cancel, pow_succ,
      mul_div_cancel_right₀ _ hqC]

/-! ### Section 4: Deformed $q$-exponential operator realization -/

section DeformedQExpOperator

/-- The $n$-th term $u^{\binom{n}{2}} \frac{y^n}{(q; q)_n} (D_{q,x}^n f)(x)$ of the deformed
$q$-exponential operator series $\mathcal{E}(y D_{q,x} \mid u)\{f(x)\}$. -/
noncomputable def deformedQExpOpTerm (u y : ℂ) (q : ℝ) (f : ℂ → ℂ) (x : ℂ) (n : ℕ) : ℂ :=
  u ^ (n.choose 2) * (y ^ n / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) *
    ((jacksonDiff (q : ℂ))^[n] f x)

/-- Defining formula for `deformedQExpOpTerm`. -/
theorem deformedQExpOpTerm_def (u y : ℂ) (q : ℝ) (f : ℂ → ℂ) (x : ℂ) (n : ℕ) :
    deformedQExpOpTerm u y q f x n =
      u ^ (n.choose 2) * (y ^ n / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) *
        ((jacksonDiff (q : ℂ))^[n] f x) := rfl

/-- The deformed $q$-exponential operator $\mathcal{E}(y D_{q,x} \mid u)\{f(x)\} =
\sum_{n = 0}^\infty u^{\binom{n}{2}} \frac{y^n}{(q; q)_n} D_{q,x}^n f(x)$. -/
noncomputable def deformedQExpOp (u y : ℂ) (q : ℝ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∑' n : ℕ, deformedQExpOpTerm u y q f x n

/-- Defining `tsum` formula for `deformedQExpOp`. -/
theorem deformedQExpOp_def (u y : ℂ) (q : ℝ) (f : ℂ → ℂ) (x : ℂ) :
    deformedQExpOp u y q f x = ∑' n : ℕ, deformedQExpOpTerm u y q f x n := rfl

/-- Formal power series in `ℂ⟦X⟧` representing $\mathcal{E}(X D_{q,x} \mid u)\{f(x)\}$. -/
noncomputable def formalDeformedQExpOp (u : ℂ) (q : ℝ) (f : ℂ → ℂ) (x : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    u ^ (n.choose 2) * (((jacksonDiff (q : ℂ))^[n] f x) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n)

/-- Defining formula for `formalDeformedQExpOp`. -/
theorem formalDeformedQExpOp_def (u : ℂ) (q : ℝ) (f : ℂ → ℂ) (x : ℂ) :
    formalDeformedQExpOp u q f x =
      PowerSeries.mk fun n ↦
        u ^ (n.choose 2) *
          (((jacksonDiff (q : ℂ))^[n] f x) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) := rfl

/-- Coefficient evaluation for `formalDeformedQExpOp`. -/
@[simp, grind =] theorem coeff_formalDeformedQExpOp (u : ℂ) (q : ℝ) (f : ℂ → ℂ) (x : ℂ) (n : ℕ) :
    PowerSeries.coeff n (formalDeformedQExpOp u q f x) =
      u ^ (n.choose 2) *
        (((jacksonDiff (q : ℂ))^[n] f x) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient $[X^0] \mathcal{E}(X D_{q,x} \mid u)\{f(x)\} = f(x)$. -/
@[simp, grind =] theorem constantCoeff_formalDeformedQExpOp (u : ℂ) (q : ℝ) (f : ℂ → ℂ)
    (x : ℂ) : PowerSeries.constantCoeff (formalDeformedQExpOp u q f x) = f x := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_formalDeformedQExpOp]; simp

/-- Relation between `deformedQExpOpTerm` and `formalDeformedQExpOp` coefficients. -/
theorem deformedQExpOpTerm_eq_coeff_mul_pow (u y : ℂ) (q : ℝ) (f : ℂ → ℂ) (x : ℂ) (n : ℕ) :
    deformedQExpOpTerm u y q f x n =
      PowerSeries.coeff n (formalDeformedQExpOp u q f x) * y ^ n := by
  rw [deformedQExpOpTerm_def, coeff_formalDeformedQExpOp]; ring

/-- At index `n = 0`, `deformedQExpOpTerm u y q f x 0 = f x` (including at $u = 0$). -/
@[simp, grind =] theorem deformedQExpOpTerm_zero (u y : ℂ) (q : ℝ) (f : ℂ → ℂ) (x : ℂ) :
    deformedQExpOpTerm u y q f x 0 = f x := by
  simp [deformedQExpOpTerm_def]

/-- At index `n = 1`, `deformedQExpOpTerm u y q f x 1 = y * D_q f(x) / (1 - q)`. -/
theorem deformedQExpOpTerm_one (u y : ℂ) (q : ℝ) (f : ℂ → ℂ) (x : ℂ) :
    deformedQExpOpTerm u y q f x 1 = y * jacksonDiff (q : ℂ) f x / (1 - (q : ℂ)) := by
  simp only [deformedQExpOpTerm_def, show (1 : ℕ).choose 2 = 0 from rfl, pow_zero, one_mul,
    pow_one, TauCeti.qPochhammer_one, Function.iterate_one]
  ring

/-- At scale $y = 0$, $\mathcal{E}(0 \mid u)\{f(x)\} = f(x)$. -/
@[simp, grind =] theorem deformedQExpOp_zero_y (u : ℂ) (q : ℝ) (f : ℂ → ℂ) (x : ℂ) :
    deformedQExpOp u 0 q f x = f x := by
  rw [deformedQExpOp_def, tsum_eq_single 0 (fun k hk ↦ by
    simp [deformedQExpOpTerm_def, zero_pow hk]), deformedQExpOpTerm_zero]

/-- Specialization at $u = 0$ ($0^0 = 1$):
`formalDeformedQExpOp 0 q f x = C (f x) + C (D_q f(x) / (1 - q)) * X`. -/
theorem formalDeformedQExpOp_zero_u (q : ℝ) (f : ℂ → ℂ) (x : ℂ) :
    formalDeformedQExpOp 0 q f x =
      PowerSeries.C (f x) + PowerSeries.C (jacksonDiff (q : ℂ) f x / (1 - (q : ℂ))) *
        PowerSeries.X := by
  ext (_ | _ | k)
  · simp
  · simp
  · simp [zero_pow (pantograph_choose_two_add_two_ne_zero k)]

/-- Specialization at $u = 0$ ($0^0 = 1$):
$\mathcal{E}(y D_{q,x} \mid 0)\{f(x)\} = f(x) + y D_q f(x) / (1 - q)$. -/
theorem deformedQExpOp_zero_u (y : ℂ) (q : ℝ) (f : ℂ → ℂ) (x : ℂ) :
    deformedQExpOp 0 y q f x = f x + y * jacksonDiff (q : ℂ) f x / (1 - (q : ℂ)) := by
  rw [deformedQExpOp_def, tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, deformedQExpOpTerm_zero,
      deformedQExpOpTerm_one]
  · intro k hk; rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp [deformedQExpOpTerm_def, zero_pow (pantograph_choose_two_add_two_ne_zero m)]

/-- Termwise operator realization on complex powers: the $n$-th term of
$\mathcal{E}(y D_{q,x} \mid u)\{x^\alpha\}$ equals the $n$-th term of
$\mathrm{R}_\alpha(x, y; u \mid q)$. -/
theorem deformedQExpOpTerm_cpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ} (hx : x ≠ 0)
    (u α y : ℂ) (n : ℕ) :
    deformedQExpOpTerm u y q (fun t : ℂ ↦ t ^ α) x n = deformedHomogeneousTerm α x y u q n := by
  have hqqn := pantograph_qPochhammer_ne_zero hq0 hq1 n
  rw [deformedQExpOpTerm_def, jacksonDiff_iter_cpow hq0 hq1.ne n α hx, deformedHomogeneousTerm_def]
  field_simp [hqqn]

/-- Formal operator realization: $\mathcal{E}(X D_{q,x} \mid u)\{x^\alpha\} =
\mathrm{R}_\alpha(x, X; u \mid q)$ in `ℂ⟦X⟧`. -/
theorem formalDeformedQExpOp_cpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ} (hx : x ≠ 0)
    (u α : ℂ) :
    formalDeformedQExpOp u q (fun t : ℂ ↦ t ^ α) x = formalDeformedHomogeneous α x u q := by
  ext n
  have hqqn := pantograph_qPochhammer_ne_zero hq0 hq1 n
  rw [coeff_formalDeformedQExpOp, coeff_formalDeformedHomogeneous,
    jacksonDiff_iter_cpow hq0 hq1.ne n α hx]
  field_simp [hqqn]

/-- Equivalence of absolute summability between $\mathcal{E}(y D_{q,x} \mid u)\{x^\alpha\}$ and
$\mathrm{R}_\alpha(x, y; u \mid q)$. -/
theorem summable_norm_deformedQExpOpTerm_cpow_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx : x ≠ 0) (u α y : ℂ) :
    Summable (fun n : ℕ ↦ ‖deformedQExpOpTerm u y q (fun t : ℂ ↦ t ^ α) x n‖) ↔
      Summable (fun n : ℕ ↦ ‖deformedHomogeneousTerm α x y u q n‖) := by
  simp only [deformedQExpOpTerm_cpow hq0 hq1 hx]

/-- Equivalence of series summability between $\mathcal{E}(y D_{q,x} \mid u)\{x^\alpha\}$ and
$\mathrm{R}_\alpha(x, y; u \mid q)$. -/
theorem summable_deformedQExpOpTerm_cpow_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx : x ≠ 0) (u α y : ℂ) :
    Summable (deformedQExpOpTerm u y q (fun t : ℂ ↦ t ^ α) x) ↔
      Summable (deformedHomogeneousTerm α x y u q) := by
  rw [funext (deformedQExpOpTerm_cpow hq0 hq1 hx u α y)]

/-- Analytic operator realization: $\mathcal{E}(y D_{q,x} \mid u)\{x^\alpha\} =
\mathrm{R}_\alpha(x, y; u \mid q)$ for $0 < q < 1$ and $x \ne 0$. -/
theorem deformedQExpOp_cpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ} (hx : x ≠ 0)
    (u α y : ℂ) :
    deformedQExpOp u y q (fun t : ℂ ↦ t ^ α) x = deformedHomogeneous α x y u q := by
  rw [deformedQExpOp_def, deformedHomogeneous_def]
  exact tsum_congr (deformedQExpOpTerm_cpow hq0 hq1 hx u α y)

/-- Summability of the operator series $\mathcal{E}(y D_{q,x} \mid u)\{x^\alpha\}$ across all
three convergence regimes. -/
theorem summable_deformedQExpOpTerm_cpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x α y u : ℂ}
    (hx : x ≠ 0) (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < ‖(q : ℂ) ^ (-α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n)) :
    Summable (deformedQExpOpTerm u y q (fun t : ℂ ↦ t ^ α) x) :=
  (summable_deformedQExpOpTerm_cpow_iff hq0 hq1 hx u α y).mpr
    (summable_deformedHomogeneousTerm hq0 hq1 hx h)

/-- Polynomial operator realization at nonnegative integer order $n \in \mathbb{N}$. -/
theorem deformedQExpOp_cpow_natCast_eq_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {x : ℂ} (hx : x ≠ 0) (y u : ℂ) :
    deformedQExpOp u y q (fun t : ℂ ↦ t ^ (n : ℂ)) x =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom (q : ℂ) n k * u ^ (k.choose 2) * x ^ (n - k) * y ^ k := by
  rw [deformedQExpOp_cpow hq0 hq1 hx, deformedHomogeneous_natCast_eq_sum hq0 hq1]

/-- Entireness of $y \mapsto \mathcal{E}(y D_{q,x} \mid u)\{x^n\}$ for $n \in \mathbb{N}$ and
$x \ne 0$. -/
theorem differentiable_deformedQExpOp_cpow_natCast {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {x : ℂ} (hx : x ≠ 0) (u : ℂ) :
    Differentiable ℂ (fun y ↦ deformedQExpOp u y q (fun t : ℂ ↦ t ^ (n : ℂ)) x) := by
  rw [funext fun y ↦ deformedQExpOp_cpow hq0 hq1 hx u (n : ℂ) y]
  exact differentiable_deformedHomogeneous_natCast hq0 hq1 n x u

/-- Entireness of $y \mapsto \mathcal{E}(y D_{q,x} \mid u)\{x^\alpha\}$ when $\lVert u \rVert < q$
and $x \ne 0$. -/
theorem differentiable_deformedQExpOp_cpow_of_lt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x : ℂ} (hx : x ≠ 0) (α : ℂ) {u : ℂ} (hu : ‖u‖ < q) :
    Differentiable ℂ (fun y ↦ deformedQExpOp u y q (fun t : ℂ ↦ t ^ α) x) := by
  rw [funext fun y ↦ deformedQExpOp_cpow hq0 hq1 hx u α y]
  exact differentiable_deformedHomogeneous_of_lt hq0 hq1 α x hu

/-- Holomorphy of $y \mapsto \mathcal{E}(y D_{q,x} \mid u)\{x^\alpha\}$ on
$\{y \in \mathbb{C} \mid \lVert y / x \rVert < \lVert q^{-\alpha} \rVert\}$ at threshold
$\lVert u \rVert = q$. -/
theorem differentiableOn_deformedQExpOp_cpow_of_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x : ℂ} (hx : x ≠ 0) (α : ℂ) {u : ℂ} (hu : ‖u‖ = q) :
    DifferentiableOn ℂ (fun y ↦ deformedQExpOp u y q (fun t : ℂ ↦ t ^ α) x)
      {y : ℂ | ‖y / x‖ < ‖(q : ℂ) ^ (-α)‖} := by
  rw [funext fun y ↦ deformedQExpOp_cpow hq0 hq1 hx u α y]
  exact differentiableOn_deformedHomogeneous_of_eq hq0 hq1 α hx hu

/-- Super-threshold divergence of $\mathcal{E}(y D_{q,x} \mid u)\{x^\alpha\}$ for $y \ne 0$ when
$q < \lVert u \rVert$ and $\forall n \in \mathbb{N},\, q^\alpha \ne q^n$. -/
theorem not_summable_deformedQExpOpTerm_cpow_of_gt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α x y u : ℂ} (hx : x ≠ 0) (hu : q < ‖u‖) (hα : ∀ n : ℕ, (q : ℂ) ^ α ≠ (q : ℂ) ^ n)
    (hy : y ≠ 0) : ¬ Summable (deformedQExpOpTerm u y q (fun t : ℂ ↦ t ^ α) x) := by
  rw [summable_deformedQExpOpTerm_cpow_iff hq0 hq1 hx u α y]
  exact not_summable_deformedHomogeneousTerm_of_gt hq0 hq1 hx hu hα hy

end DeformedQExpOperator

/-! ### Section 5: Pantograph-type $q$-difference equations -/

section PantographEquations

/-- First formal pantograph-type $q$-difference equation in `ℂ⟦X⟧`:
$x (D_{q,x} F_\alpha)(x, q X) + X (D_{q,x} F_\alpha)(x, u X) = (1 - q^\alpha) F_\alpha(x, X)$. -/
theorem formalPantograph_first {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α : ℂ) {x : ℂ}
    (hx : x ≠ 0) (u : ℂ) :
    x • PowerSeries.rescale (q : ℂ)
          (x⁻¹ • (formalDeformedHomogeneous α x u q -
            formalDeformedHomogeneous α ((q : ℂ) * x) u q)) +
        PowerSeries.X * PowerSeries.rescale u
          (x⁻¹ • (formalDeformedHomogeneous α x u q -
            formalDeformedHomogeneous α ((q : ℂ) * x) u q)) =
      (1 - (q : ℂ) ^ α) • formalDeformedHomogeneous α x u q := by
  rw [formalDeformedHomogeneous_sub_mul_q hq0 α hx u]
  have hrec := congrArg ((1 - (q : ℂ) ^ α) • ·)
    (formalDeformedHomogeneous_add_one_first hq0 hq1 (α - 1) hx u)
  rw [sub_add_cancel] at hrec
  rw [hrec]
  ext k
  simp only [map_add, PowerSeries.coeff_smul, PowerSeries.coeff_rescale, smul_eq_mul]
  rcases k with _ | k
  · simp only [PowerSeries.coeff_zero_X_mul, add_zero]; ring
  · simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_smul, smul_eq_mul]; ring

/-- First analytic pantograph-type $q$-difference equation:
$x (D_{q,x} F_\alpha)(x, q y) + y (D_{q,x} F_\alpha)(x, u y) = (1 - q^\alpha) F_\alpha(x, y)$. -/
theorem pantograph_first {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α x y u : ℂ} (hx : x ≠ 0)
    (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < ‖(q : ℂ) ^ (-α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n)) :
    x * jacksonDiff (q : ℂ) (fun t ↦ deformedHomogeneous α t ((q : ℂ) * y) u q) x +
        y * jacksonDiff (q : ℂ) (fun t ↦ deformedHomogeneous α t (u * y) u q) x =
      (1 - (q : ℂ) ^ α) * deformedHomogeneous α x y u q := by
  have hnorm : ‖(q : ℂ) ^ (1 - α)‖ = q * ‖(q : ℂ) ^ (-α)‖ := pantograph_norm_cpow_one_sub hq0 α
  have hq_cond : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖((q : ℂ) * y) / x‖ < ‖(q : ℂ) ^ (1 - α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n) :=
    h.imp id (Or.imp (fun ⟨hu, hy⟩ ↦ ⟨hu, by
      rw [hnorm, mul_div_assoc, norm_mul, Complex.norm_of_nonneg hq0.le]
      exact mul_lt_mul_of_pos_left hy hq0⟩) id)
  have hu_cond : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖(u * y) / x‖ < ‖(q : ℂ) ^ (1 - α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n) :=
    h.imp id (Or.imp (fun ⟨hu, hy⟩ ↦ ⟨hu, by
      rw [hnorm, mul_div_assoc, norm_mul, hu]
      exact mul_lt_mul_of_pos_left hy hq0⟩) id)
  rw [jacksonDiff_deformedHomogeneous_first hq0 hq1 hx hq_cond,
    jacksonDiff_deformedHomogeneous_first hq0 hq1 hx hu_cond]
  by_cases h1 : 1 - (q : ℂ) ^ α = 0
  · simp [h1]
  · have hsub : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < ‖(q : ℂ) ^ (-(α - 1) - 1)‖) ∨
        (∃ m : ℕ, (q : ℂ) ^ (α - 1) = (q : ℂ) ^ m) := by
      rcases h with hu | ⟨hu, hy⟩ | ⟨n, hn⟩
      · exact Or.inl hu
      · refine Or.inr (Or.inl ⟨hu, ?_⟩)
        simpa only [show -(α - 1) - 1 = -α by ring] using hy
      · exact Or.inr (Or.inr ⟨n - 1, pantograph_cpow_sub_one_eq_pow hq0 h1 hn⟩)
    have hrec := deformedHomogeneous_add_one_first hq0 hq1 hx hsub
    rw [sub_add_cancel] at hrec
    linear_combination (1 - (q : ℂ) ^ α) * hrec.symm

/-- Second formal pantograph-type $q$-difference equation in `ℂ⟦X⟧`:
$x (D_{q,X} F_\alpha)(x, u^{-1} X) + q^{\alpha - 1} X (D_{q,X} F_\alpha)(x, q^{-1} X) =
(1 - q^\alpha) F_\alpha(x, X)$. -/
theorem formalPantograph_second {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α : ℂ) {x u : ℂ}
    (hx : x ≠ 0) (hu : u ≠ 0) :
    x • PowerSeries.rescale u⁻¹
          (formalJacksonDiff (q : ℂ) (formalDeformedHomogeneous α x u q)) +
        (q : ℂ) ^ (α - 1) • (PowerSeries.X * PowerSeries.rescale ((q : ℂ)⁻¹)
          (formalJacksonDiff (q : ℂ) (formalDeformedHomogeneous α x u q))) =
      (1 - (q : ℂ) ^ α) • formalDeformedHomogeneous α x u q := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hJ := formalJacksonDiff_formalDeformedHomogeneous hq0 hq1 α x u
  rw [hJ]
  ext (_ | k)
  · simp only [map_add, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_X_mul, smul_eq_mul, mul_zero, add_zero, pow_zero, one_mul,
      coeff_formalDeformedHomogeneous, genQBinom_zero, Nat.cast_zero, sub_zero]
    have hmul_x : x * x ^ (α - 1) = x ^ α := by
      rw [← sub_add_cancel α 1, ← pantograph_mul_cpow_eq_cpow_add_one hx (α - 1),
        sub_add_cancel]
    rw [show (0 : ℕ).choose 2 = 0 from rfl, pow_zero, one_mul, one_mul, mul_left_comm x, hmul_x]
  · have hqqk1 := pantograph_qPochhammer_ne_zero hq0 hq1 (k + 1)
    simp only [map_add, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_succ_X_mul, smul_eq_mul, coeff_formalDeformedHomogeneous]
    have hpas := genQBinom_add_one_succ hqC (α - 1) hqqk1
    rw [sub_add_cancel] at hpas
    have hu_inv : (u⁻¹) ^ (k + 1) * u ^ (k + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hu, one_pow]
    have hq_pow : (q : ℂ) ^ (α - 1) * ((q : ℂ)⁻¹) ^ k = (q : ℂ) ^ (α - ((k + 1 : ℕ) : ℂ)) := by
      rw [inv_pow, ← Complex.cpow_natCast (q : ℂ) k, ← Complex.cpow_neg,
        ← Complex.cpow_add _ _ hqC]
      congr 1; push_cast; ring
    have hchoose : (k + 1).choose 2 = k.choose 2 + k := pantograph_choose_two_succ k
    have hx1 : x * x ^ (α - 1 - ((k + 1 : ℕ) : ℂ)) = x ^ (α - ((k + 1 : ℕ) : ℂ)) := by
      rw [show α - 1 - ((k + 1 : ℕ) : ℂ) = α - ((k + 1 : ℕ) : ℂ) - 1 by ring,
        pantograph_mul_cpow_eq_cpow_add_one hx, sub_add_cancel]
    have hx2 : x ^ (α - 1 - (k : ℂ)) = x ^ (α - ((k + 1 : ℕ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hpas, hchoose, pow_add u (k.choose 2) k, hx2]
    calc x * ((u⁻¹) ^ (k + 1) * ((1 - (q : ℂ) ^ α) *
            (u ^ (k + 1) * (genQBinom (q : ℂ) (α - 1) (k + 1) * (u ^ (k.choose 2) * u ^ k) *
              x ^ (α - 1 - ((k + 1 : ℕ) : ℂ)))))) +
          (q : ℂ) ^ (α - 1) * (((q : ℂ)⁻¹) ^ k * ((1 - (q : ℂ) ^ α) *
            (u ^ k * (genQBinom (q : ℂ) (α - 1) k * u ^ (k.choose 2) *
              x ^ (α - ((k + 1 : ℕ) : ℂ))))))
        = (1 - (q : ℂ) ^ α) * (((u⁻¹) ^ (k + 1) * u ^ (k + 1)) *
            genQBinom (q : ℂ) (α - 1) (k + 1) * (u ^ (k.choose 2) * u ^ k) *
              (x * x ^ (α - 1 - ((k + 1 : ℕ) : ℂ))) +
            ((q : ℂ) ^ (α - 1) * ((q : ℂ)⁻¹) ^ k) * genQBinom (q : ℂ) (α - 1) k *
              (u ^ (k.choose 2) * u ^ k) * x ^ (α - ((k + 1 : ℕ) : ℂ))) := by ring
      _ = (1 - (q : ℂ) ^ α) * ((genQBinom (q : ℂ) (α - 1) (k + 1) +
            (q : ℂ) ^ (α - ((k + 1 : ℕ) : ℂ)) * genQBinom (q : ℂ) (α - 1) k) *
              (u ^ (k.choose 2) * u ^ k) * x ^ (α - ((k + 1 : ℕ) : ℂ))) := by
          rw [hu_inv, one_mul, hx1, hq_pow]; ring

/-- Second analytic pantograph-type $q$-difference equation:
$x (D_{q,y} F_\alpha)(x, u^{-1} y) + q^{\alpha - 1} y (D_{q,y} F_\alpha)(x, q^{-1} y) =
(1 - q^\alpha) F_\alpha(x, y)$. -/
theorem pantograph_second {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α x y u : ℂ} (hx : x ≠ 0)
    (hu : u ≠ 0) (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < q * ‖(q : ℂ) ^ (-α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n)) :
    x * jacksonDiff (q : ℂ) (fun w ↦ deformedHomogeneous α x w u q) (u⁻¹ * y) +
        (q : ℂ) ^ (α - 1) * y *
          jacksonDiff (q : ℂ) (fun w ↦ deformedHomogeneous α x w u q) ((q : ℂ)⁻¹ * y) =
      (1 - (q : ℂ) ^ α) * deformedHomogeneous α x y u q := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hu_cond : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖(u⁻¹ * y) / x‖ < ‖(q : ℂ) ^ (-α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n) :=
    h.imp id (Or.imp (fun ⟨hu_eq, hy⟩ ↦ ⟨hu_eq, by
      rw [mul_div_assoc, norm_mul, norm_inv, hu_eq]
      exact (inv_mul_lt_iff₀ hq0).mpr hy⟩) id)
  have hq_cond : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖((q : ℂ)⁻¹ * y) / x‖ < ‖(q : ℂ) ^ (-α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n) :=
    h.imp id (Or.imp (fun ⟨hu_eq, hy⟩ ↦ ⟨hu_eq, by
      rw [mul_div_assoc, norm_mul, norm_inv, Complex.norm_of_nonneg hq0.le]
      exact (inv_mul_lt_iff₀ hq0).mpr hy⟩) id)
  rw [jacksonDiff_deformedHomogeneous_second hq0 hq1 hx hu_cond,
    jacksonDiff_deformedHomogeneous_second hq0 hq1 hx hq_cond,
    show u * (u⁻¹ * y) = y by rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]]
  by_cases h1 : 1 - (q : ℂ) ^ α = 0
  · simp [h1]
  · have hnorm_sub : ‖(q : ℂ) ^ (-(α - 1))‖ = q * ‖(q : ℂ) ^ (-α)‖ := by
      rw [show -(α - 1) = 1 - α by ring]; exact pantograph_norm_cpow_one_sub hq0 α
    have hsub1 : Summable (deformedHomogeneousTerm (α - 1) x y u q) := by
      refine summable_deformedHomogeneousTerm hq0 hq1 hx ?_
      rcases h with hu_lt | ⟨hu_eq, hy⟩ | ⟨n, hn⟩
      · exact Or.inl hu_lt
      · exact Or.inr (Or.inl ⟨hu_eq, by rwa [hnorm_sub]⟩)
      · exact Or.inr (Or.inr ⟨n - 1, pantograph_cpow_sub_one_eq_pow hq0 h1 hn⟩)
    have hsub2 : Summable (deformedHomogeneousTerm (α - 1) x (u * ((q : ℂ)⁻¹ * y)) u q) := by
      refine summable_deformedHomogeneousTerm hq0 hq1 hx ?_
      rcases h with hu_lt | ⟨hu_eq, hy⟩ | ⟨n, hn⟩
      · exact Or.inl hu_lt
      · refine Or.inr (Or.inl ⟨hu_eq, ?_⟩)
        rw [hnorm_sub, show u * ((q : ℂ)⁻¹ * y) / x = (u * (q : ℂ)⁻¹) * (y / x) by ring,
          norm_mul, norm_mul, norm_inv, hu_eq, Complex.norm_of_nonneg hq0.le,
          mul_inv_cancel₀ hq0.ne', one_mul]
        exact hy
      · exact Or.inr (Or.inr ⟨n - 1, pantograph_cpow_sub_one_eq_pow hq0 h1 hn⟩)
    have hrec : deformedHomogeneous α x y u q =
        x * deformedHomogeneous (α - 1) x y u q +
          (q : ℂ) ^ (α - 1) * y * deformedHomogeneous (α - 1) x (u * ((q : ℂ)⁻¹ * y)) u q := by
      rw [deformedHomogeneous_def, deformedHomogeneous_def, deformedHomogeneous_def]
      refine pantograph_tsum_of_succ_decomp hsub1 hsub2
        (by simp [pantograph_mul_cpow_eq_cpow_add_one hx (α - 1)]) fun k ↦ ?_
      have hqqk1 := pantograph_qPochhammer_ne_zero hq0 hq1 (k + 1)
      have hpas := genQBinom_add_one_succ hqC (α - 1) hqqk1
      rw [sub_add_cancel] at hpas
      have hq_pow : (q : ℂ) ^ (α - 1) * ((q : ℂ)⁻¹) ^ k = (q : ℂ) ^ (α - ((k + 1 : ℕ) : ℂ)) := by
        rw [inv_pow, ← Complex.cpow_natCast (q : ℂ) k, ← Complex.cpow_neg,
          ← Complex.cpow_add _ _ hqC]
        congr 1; push_cast; ring
      have hx1 : x * x ^ (α - 1 - ((k + 1 : ℕ) : ℂ)) = x ^ (α - ((k + 1 : ℕ) : ℂ)) := by
        rw [show α - 1 - ((k + 1 : ℕ) : ℂ) = α - ((k + 1 : ℕ) : ℂ) - 1 by ring,
          pantograph_mul_cpow_eq_cpow_add_one hx, sub_add_cancel]
      have hx2 : x ^ (α - 1 - (k : ℂ)) = x ^ (α - ((k + 1 : ℕ) : ℂ)) := by
        congr 1; push_cast; ring
      simp only [deformedHomogeneousTerm_def]
      rw [hpas, pantograph_choose_two_succ k, pow_add u (k.choose 2) k, pow_succ' y k,
        mul_pow u ((q : ℂ)⁻¹ * y) k, mul_pow ((q : ℂ)⁻¹) y k, hx2, ← hx1, ← hq_pow]
      ring
    linear_combination (1 - (q : ℂ) ^ α) * hrec.symm

/-- Bundled pantograph $q$-difference system for
$F_\alpha(x, y) = \mathrm{R}_\alpha(x, y; u \mid q)$ on the joint analytic domain
$\lVert u \rVert < q$ or $(\lVert u \rVert = q \land \lVert y / x \rVert < \lVert q^{1 - \alpha}
\rVert)$ or $\exists n,\, q^\alpha = q^n$. -/
theorem pantograph_theorem {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α x y u : ℂ} (hx : x ≠ 0)
    (hu : u ≠ 0) (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < ‖(q : ℂ) ^ (1 - α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n)) :
    (x * jacksonDiff (q : ℂ) (fun t ↦ deformedHomogeneous α t ((q : ℂ) * y) u q) x +
        y * jacksonDiff (q : ℂ) (fun t ↦ deformedHomogeneous α t (u * y) u q) x =
      (1 - (q : ℂ) ^ α) * deformedHomogeneous α x y u q) ∧
    (x * jacksonDiff (q : ℂ) (fun w ↦ deformedHomogeneous α x w u q) (u⁻¹ * y) +
        (q : ℂ) ^ (α - 1) * y *
          jacksonDiff (q : ℂ) (fun w ↦ deformedHomogeneous α x w u q) ((q : ℂ)⁻¹ * y) =
      (1 - (q : ℂ) ^ α) * deformedHomogeneous α x y u q) ∧
    deformedHomogeneous α x 0 u q = x ^ α := by
  have hnorm : ‖(q : ℂ) ^ (1 - α)‖ = q * ‖(q : ℂ) ^ (-α)‖ := pantograph_norm_cpow_one_sub hq0 α
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hpos : 0 < ‖(q : ℂ) ^ (-α)‖ := norm_pos_iff.mpr (pantograph_cpow_ne_zero hqC (-α))
  have h1 : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < ‖(q : ℂ) ^ (-α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n) :=
    h.imp id (Or.imp (fun ⟨hu_eq, hy⟩ ↦
      ⟨hu_eq, by rw [hnorm] at hy; exact hy.trans (mul_lt_of_lt_one_left hpos hq1)⟩) id)
  have h2 : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < q * ‖(q : ℂ) ^ (-α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n) :=
    h.imp id (Or.imp (fun ⟨hu_eq, hy⟩ ↦ ⟨hu_eq, by rwa [← hnorm]⟩) id)
  exact ⟨pantograph_first hq0 hq1 hx h1, pantograph_second hq0 hq1 hx hu h2,
    deformedHomogeneous_zero_y α x u q⟩

/-- Formal difference-form pantograph equation in `ℂ⟦X⟧`:
$u x F_\alpha(x, u^{-1} X) - u x F_\alpha(x, q u^{-1} X) + q^\alpha X F_\alpha(x, q^{-1} X) -
X F_\alpha(x, X) = 0$. -/
theorem formalPantograph_diff_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α : ℂ) {x u : ℂ}
    (hx : x ≠ 0) (hu : u ≠ 0) :
    (u * x) • PowerSeries.rescale u⁻¹ (formalDeformedHomogeneous α x u q) -
        (u * x) • PowerSeries.rescale ((q : ℂ) * u⁻¹) (formalDeformedHomogeneous α x u q) +
        (q : ℂ) ^ α • (PowerSeries.X *
          PowerSeries.rescale ((q : ℂ)⁻¹) (formalDeformedHomogeneous α x u q)) -
        PowerSeries.X * formalDeformedHomogeneous α x u q = 0 := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hP := formalPantograph_second hq0 hq1 α hx hu
  ext (_ | k)
  · simp only [map_sub, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_X_mul, smul_eq_mul, pow_zero, one_mul, mul_zero,
      add_zero, map_zero, sub_self]
  · have hk := congrArg (PowerSeries.coeff k) hP
    simp only [map_add, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
      coeff_formalJacksonDiff, smul_eq_mul] at hk
    rcases k with _ | m
    · simp only [PowerSeries.coeff_zero_X_mul, Nat.zero_add, pow_zero, pow_one, one_mul,
        mul_zero, add_zero] at hk
      simp only [map_sub, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
        PowerSeries.coeff_succ_X_mul, smul_eq_mul, Nat.zero_add, pow_zero, pow_one,
        one_mul, map_zero]
      have hu_inv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
      calc (u * x) * (u⁻¹ * PowerSeries.coeff 1 (formalDeformedHomogeneous α x u q)) -
            (u * x) * ((q : ℂ) * u⁻¹ * PowerSeries.coeff 1 (formalDeformedHomogeneous α x u q)) +
            (q : ℂ) ^ α * PowerSeries.coeff 0 (formalDeformedHomogeneous α x u q) -
            PowerSeries.coeff 0 (formalDeformedHomogeneous α x u q)
          = (u * u⁻¹) * (x * ((1 - (q : ℂ)) *
              PowerSeries.coeff 1 (formalDeformedHomogeneous α x u q))) -
            (1 - (q : ℂ) ^ α) * PowerSeries.coeff 0 (formalDeformedHomogeneous α x u q) := by ring
        _ = 0 := by rw [hu_inv, one_mul, hk]; ring
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, coeff_formalJacksonDiff,
        show m + 1 + 1 = m + 2 by omega] at hk
      simp only [map_sub, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
        PowerSeries.coeff_succ_X_mul, smul_eq_mul, map_zero]
      have hq_exp : (q : ℂ) ^ (α - 1) * (q : ℂ) = (q : ℂ) ^ α := by
        rw [Complex.cpow_sub α 1 hqC, Complex.cpow_one, div_mul_cancel₀ _ hqC]
      have hu_pow : u * (u⁻¹) ^ (m + 2) = (u⁻¹) ^ (m + 1) := by
        rw [pow_succ' u⁻¹ (m + 1), ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
      have hq_pow' : (q : ℂ) * ((q : ℂ)⁻¹) ^ (m + 1) = ((q : ℂ)⁻¹) ^ m := by
        rw [pow_succ' (q : ℂ)⁻¹ m, ← mul_assoc, mul_inv_cancel₀ hqC, one_mul]
      have hF1 : (u * x) * ((u⁻¹) ^ (m + 2) * PowerSeries.coeff (m + 2)
            (formalDeformedHomogeneous α x u q)) -
          (u * x) * (((q : ℂ) * u⁻¹) ^ (m + 2) * PowerSeries.coeff (m + 2)
            (formalDeformedHomogeneous α x u q)) =
          x * ((u⁻¹) ^ (m + 1) * ((1 - (q : ℂ) ^ (m + 2)) *
            PowerSeries.coeff (m + 2) (formalDeformedHomogeneous α x u q))) := by
        rw [mul_pow (q : ℂ) u⁻¹ (m + 2)]
        linear_combination (x * PowerSeries.coeff (m + 2) (formalDeformedHomogeneous α x u q) *
          (1 - (q : ℂ) ^ (m + 2))) * hu_pow
      have hF2 : (q : ℂ) ^ α * (((q : ℂ)⁻¹) ^ (m + 1) * PowerSeries.coeff (m + 1)
            (formalDeformedHomogeneous α x u q)) -
          PowerSeries.coeff (m + 1) (formalDeformedHomogeneous α x u q) =
          (q : ℂ) ^ (α - 1) * (((q : ℂ)⁻¹) ^ m * ((1 - (q : ℂ) ^ (m + 1)) *
            PowerSeries.coeff (m + 1) (formalDeformedHomogeneous α x u q))) -
          (1 - (q : ℂ) ^ α) * PowerSeries.coeff (m + 1) (formalDeformedHomogeneous α x u q) := by
        have h1 : (q : ℂ) ^ (α - 1) * (((q : ℂ)⁻¹) ^ m *
              ((q : ℂ) ^ (m + 1) * PowerSeries.coeff (m + 1) (formalDeformedHomogeneous α x u q))) =
            (q : ℂ) ^ α * PowerSeries.coeff (m + 1) (formalDeformedHomogeneous α x u q) := by
          calc (q : ℂ) ^ (α - 1) * (((q : ℂ)⁻¹) ^ m *
                ((q : ℂ) ^ (m + 1) * PowerSeries.coeff (m + 1) (formalDeformedHomogeneous α x u q)))
              = (q : ℂ) ^ (α - 1) * (((q : ℂ) * (((q : ℂ)⁻¹) ^ m * (q : ℂ) ^ m)) *
                  PowerSeries.coeff (m + 1) (formalDeformedHomogeneous α x u q)) := by
                rw [pow_succ' (q : ℂ) m]; ring
            _ = (q : ℂ) ^ (α - 1) * (q : ℂ) *
                  PowerSeries.coeff (m + 1) (formalDeformedHomogeneous α x u q) := by
                rw [← mul_pow, inv_mul_cancel₀ hqC, one_pow, mul_one]; ring
            _ = (q : ℂ) ^ α * PowerSeries.coeff (m + 1) (formalDeformedHomogeneous α x u q) := by
                rw [hq_exp]
        have h2 : (q : ℂ) ^ (α - 1) * (((q : ℂ)⁻¹) ^ m *
              PowerSeries.coeff (m + 1) (formalDeformedHomogeneous α x u q)) =
            (q : ℂ) ^ α * (((q : ℂ)⁻¹) ^ (m + 1) *
              PowerSeries.coeff (m + 1) (formalDeformedHomogeneous α x u q)) := by
          rw [← hq_pow', ← hq_exp]; ring
        linear_combination h1 - h2
      rw [hF1, add_sub_assoc, hF2]; linear_combination hk

/-- Analytic difference-form pantograph equation:
$u x \mathrm{R}_\alpha(x, u^{-1} y; u \mid q) - u x \mathrm{R}_\alpha(x, q u^{-1} y; u \mid q) +
q^\alpha y \mathrm{R}_\alpha(x, q^{-1} y; u \mid q) - y \mathrm{R}_\alpha(x, y; u \mid q) = 0$. -/
theorem pantograph_diff_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α x y u : ℂ} (hx : x ≠ 0)
    (hu : u ≠ 0) (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < q * ‖(q : ℂ) ^ (-α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n)) :
    u * x * deformedHomogeneous α x (u⁻¹ * y) u q -
        u * x * deformedHomogeneous α x ((q : ℂ) * u⁻¹ * y) u q +
        (q : ℂ) ^ α * y * deformedHomogeneous α x ((q : ℂ)⁻¹ * y) u q -
        y * deformedHomogeneous α x y u q = 0 := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have hP := pantograph_second hq0 hq1 hx hu h
    have huy : u⁻¹ * y ≠ 0 := mul_ne_zero (inv_ne_zero hu) hy
    have hqy : (q : ℂ)⁻¹ * y ≠ 0 := mul_ne_zero (inv_ne_zero hqC) hy
    rw [jacksonDiff_of_ne_zero huy, jacksonDiff_of_ne_zero hqy,
      show (q : ℂ) * ((q : ℂ)⁻¹ * y) = y by rw [← mul_assoc, mul_inv_cancel₀ hqC, one_mul]] at hP
    have hmul := congrArg (y * ·) hP
    have hq_exp : (q : ℂ) * (q : ℂ) ^ (α - 1) = (q : ℂ) ^ α := by
      rw [mul_comm, Complex.cpow_sub α 1 hqC, Complex.cpow_one, div_mul_cancel₀ _ hqC]
    have h1 : y * (x * ((deformedHomogeneous α x (u⁻¹ * y) u q -
          deformedHomogeneous α x ((q : ℂ) * (u⁻¹ * y)) u q) / (u⁻¹ * y))) =
        u * x * deformedHomogeneous α x (u⁻¹ * y) u q -
          u * x * deformedHomogeneous α x ((q : ℂ) * u⁻¹ * y) u q := by
      rw [mul_assoc (q : ℂ) u⁻¹ y]; field_simp [hu, hy]
    set A := deformedHomogeneous α x ((q : ℂ)⁻¹ * y) u q
    set B := deformedHomogeneous α x y u q
    have h2 : y * ((q : ℂ) ^ (α - 1) * y * ((A - B) / ((q : ℂ)⁻¹ * y))) =
        (q : ℂ) ^ α * y * A - (q : ℂ) ^ α * y * B := by
      have h2' : y * ((q : ℂ) ^ (α - 1) * y * ((A - B) / ((q : ℂ)⁻¹ * y))) =
          ((q : ℂ) * (q : ℂ) ^ (α - 1)) * y * (A - B) := by field_simp [hqC, hy]
      rw [h2', hq_exp]; ring
    rw [mul_add, h1, h2] at hmul
    linear_combination hmul

/-- Formal proportional functional-difference equation in `ℂ⟦X⟧` (valid for all $u \in \mathbb{C}$,
including $u = 0$):
$x F_\alpha(x, q X) - x F_\alpha(x, q^2 X) + q^{\alpha + 1} X F_\alpha(x, u X) -
q X F_\alpha(x, u q X) = 0$. -/
theorem formalProportionalFuncDiff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α : ℂ) {x : ℂ}
    (hx : x ≠ 0) (u : ℂ) :
    x • PowerSeries.rescale (q : ℂ) (formalDeformedHomogeneous α x u q) -
        x • PowerSeries.rescale ((q : ℂ) ^ 2) (formalDeformedHomogeneous α x u q) +
        (q : ℂ) ^ (α + 1) • (PowerSeries.X *
          PowerSeries.rescale u (formalDeformedHomogeneous α x u q)) -
        (q : ℂ) • (PowerSeries.X *
          PowerSeries.rescale (u * (q : ℂ)) (formalDeformedHomogeneous α x u q)) = 0 := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  ext (_ | k)
  · simp only [map_sub, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_X_mul, smul_eq_mul, pow_zero, one_mul, mul_zero,
      add_zero, map_zero, sub_self]
  · simp only [map_sub, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_succ_X_mul, smul_eq_mul, coeff_formalDeformedHomogeneous, map_zero]
    have h1q : 1 - (q : ℂ) ^ (k + 1) ≠ 0 := pantograph_one_sub_pow_ne_zero hq0 hq1 k
    have hsucc : (1 - (q : ℂ) ^ (k + 1)) * genQBinom (q : ℂ) α (k + 1) =
        (1 - (q : ℂ) ^ (α - (k : ℂ))) * genQBinom (q : ℂ) α k := by
      rw [genQBinom_succ, mul_comm (genQBinom (q : ℂ) α k), ← mul_assoc, mul_div_cancel₀ _ h1q]
    have hq_exp : (q : ℂ) ^ (α + 1) = (q : ℂ) ^ (k + 1) * (q : ℂ) ^ (α - (k : ℂ)) := by
      rw [← Complex.cpow_natCast (q : ℂ) (k + 1), ← Complex.cpow_add _ _ hqC]
      congr 1; push_cast; ring
    have hx_exp : x * x ^ (α - ((k + 1 : ℕ) : ℂ)) = x ^ (α - (k : ℂ)) := by
      rw [show α - ((k + 1 : ℕ) : ℂ) = α - (k : ℂ) - 1 by push_cast; ring,
        pantograph_mul_cpow_eq_cpow_add_one hx, sub_add_cancel]
    have hq_sq : ((q : ℂ) ^ 2) ^ (k + 1) = (q : ℂ) ^ (k + 1) * (q : ℂ) ^ (k + 1) := by ring
    rw [hq_sq, pantograph_choose_two_succ k, pow_add u (k.choose 2) k, mul_pow u (q : ℂ) k,
      hq_exp]
    calc x * ((q : ℂ) ^ (k + 1) * (genQBinom (q : ℂ) α (k + 1) * (u ^ (k.choose 2) * u ^ k) *
            x ^ (α - ((k + 1 : ℕ) : ℂ)))) -
          x * ((q : ℂ) ^ (k + 1) * (q : ℂ) ^ (k + 1) * (genQBinom (q : ℂ) α (k + 1) *
            (u ^ (k.choose 2) * u ^ k) * x ^ (α - ((k + 1 : ℕ) : ℂ)))) +
          (q : ℂ) ^ (k + 1) * (q : ℂ) ^ (α - (k : ℂ)) * (u ^ k *
            (genQBinom (q : ℂ) α k * u ^ (k.choose 2) * x ^ (α - (k : ℂ)))) -
          (q : ℂ) * (u ^ k * (q : ℂ) ^ k *
            (genQBinom (q : ℂ) α k * u ^ (k.choose 2) * x ^ (α - (k : ℂ))))
        = (q : ℂ) ^ (k + 1) * u ^ (k.choose 2) * u ^ k *
            (((1 - (q : ℂ) ^ (k + 1)) * genQBinom (q : ℂ) α (k + 1)) *
              (x * x ^ (α - ((k + 1 : ℕ) : ℂ))) -
              (1 - (q : ℂ) ^ (α - (k : ℂ))) * genQBinom (q : ℂ) α k * x ^ (α - (k : ℂ))) := by
          rw [pow_succ' (q : ℂ) k]; ring
      _ = 0 := by rw [hsucc, hx_exp]; ring

/-- Proportional functional-difference equation under explicit summability of the four shifted
series. -/
theorem proportionalFuncDiff_of_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α x y u : ℂ}
    (hx : x ≠ 0)
    (hs1 : Summable (deformedHomogeneousTerm α x ((q : ℂ) * y) u q))
    (hs2 : Summable (deformedHomogeneousTerm α x ((q : ℂ) ^ 2 * y) u q))
    (hs3 : Summable (deformedHomogeneousTerm α x (u * y) u q))
    (hs4 : Summable (deformedHomogeneousTerm α x (u * (q : ℂ) * y) u q)) :
    x * deformedHomogeneous α x ((q : ℂ) * y) u q -
        x * deformedHomogeneous α x ((q : ℂ) ^ 2 * y) u q +
        (q : ℂ) ^ (α + 1) * y * deformedHomogeneous α x (u * y) u q -
        (q : ℂ) * y * deformedHomogeneous α x (u * (q : ℂ) * y) u q = 0 := by
  have hL12 : HasSum
      (fun k : ℕ ↦ x * deformedHomogeneousTerm α x ((q : ℂ) * y) u q k -
        x * deformedHomogeneousTerm α x ((q : ℂ) ^ 2 * y) u q k)
      (x * deformedHomogeneous α x ((q : ℂ) * y) u q -
        x * deformedHomogeneous α x ((q : ℂ) ^ 2 * y) u q) := by
    rw [deformedHomogeneous_def, deformedHomogeneous_def]
    exact (hs1.hasSum.mul_left x).sub (hs2.hasSum.mul_left x)
  have hL12_shift : HasSum
      (fun k : ℕ ↦ x * deformedHomogeneousTerm α x ((q : ℂ) * y) u q (k + 1) -
        x * deformedHomogeneousTerm α x ((q : ℂ) ^ 2 * y) u q (k + 1))
      (x * deformedHomogeneous α x ((q : ℂ) * y) u q -
        x * deformedHomogeneous α x ((q : ℂ) ^ 2 * y) u q) := by
    simpa only [Finset.sum_range_one, deformedHomogeneousTerm_zero, sub_self, sub_zero] using
      (hasSum_nat_add_iff' 1).mpr hL12
  have hL34 : HasSum
      (fun k : ℕ ↦ (q : ℂ) ^ (α + 1) * y * deformedHomogeneousTerm α x (u * y) u q k -
        (q : ℂ) * y * deformedHomogeneousTerm α x (u * (q : ℂ) * y) u q k)
      ((q : ℂ) ^ (α + 1) * y * deformedHomogeneous α x (u * y) u q -
        (q : ℂ) * y * deformedHomogeneous α x (u * (q : ℂ) * y) u q) := by
    rw [deformedHomogeneous_def, deformedHomogeneous_def]
    exact (hs3.hasSum.mul_left ((q : ℂ) ^ (α + 1) * y)).sub (hs4.hasSum.mul_left ((q : ℂ) * y))
  have hsum := hL12_shift.add hL34
  have hzero : ∀ k : ℕ,
      (x * deformedHomogeneousTerm α x ((q : ℂ) * y) u q (k + 1) -
          x * deformedHomogeneousTerm α x ((q : ℂ) ^ 2 * y) u q (k + 1)) +
        ((q : ℂ) ^ (α + 1) * y * deformedHomogeneousTerm α x (u * y) u q k -
          (q : ℂ) * y * deformedHomogeneousTerm α x (u * (q : ℂ) * y) u q k) = 0 := by
    intro k
    have hc := congrArg (PowerSeries.coeff (k + 1)) (formalProportionalFuncDiff hq0 hq1 α hx u)
    simp only [map_sub, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_succ_X_mul, smul_eq_mul, map_zero] at hc
    rw [deformedHomogeneousTerm_eq_coeff_mul_pow, deformedHomogeneousTerm_eq_coeff_mul_pow,
      deformedHomogeneousTerm_eq_coeff_mul_pow, deformedHomogeneousTerm_eq_coeff_mul_pow,
      mul_pow (q : ℂ) y (k + 1), mul_pow ((q : ℂ) ^ 2) y (k + 1), mul_pow u y k,
      mul_pow (u * (q : ℂ)) y k, pow_succ y k]
    linear_combination y ^ (k + 1) * hc
  have htot := hsum.congr_fun (fun k ↦ (hzero k).symm)
  simpa only [add_sub_assoc] using htot.unique hasSum_zero

/-- Analytic proportional functional-difference equation:
$x \mathrm{R}_\alpha(x, q y; u \mid q) - x \mathrm{R}_\alpha(x, q^2 y; u \mid q) +
q^{\alpha + 1} y \mathrm{R}_\alpha(x, u y; u \mid q) -
q y \mathrm{R}_\alpha(x, u q y; u \mid q) = 0$. -/
theorem proportionalFuncDiff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α x y u : ℂ} (hx : x ≠ 0)
    (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < q⁻¹ * ‖(q : ℂ) ^ (-α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n)) :
    x * deformedHomogeneous α x ((q : ℂ) * y) u q -
        x * deformedHomogeneous α x ((q : ℂ) ^ 2 * y) u q +
        (q : ℂ) ^ (α + 1) * y * deformedHomogeneous α x (u * y) u q -
        (q : ℂ) * y * deformedHomogeneous α x (u * (q : ℂ) * y) u q = 0 := by
  have h1 : Summable (deformedHomogeneousTerm α x ((q : ℂ) * y) u q) :=
    summable_deformedHomogeneousTerm hq0 hq1 hx (h.imp id (Or.imp (fun ⟨hu, hy⟩ ↦ ⟨hu, by
      rw [mul_div_assoc, norm_mul, Complex.norm_of_nonneg hq0.le]
      exact (lt_inv_mul_iff₀ hq0).mp hy⟩) id))
  have h2 : Summable (deformedHomogeneousTerm α x ((q : ℂ) ^ 2 * y) u q) :=
    summable_deformedHomogeneousTerm hq0 hq1 hx (h.imp id (Or.imp (fun ⟨hu, hy⟩ ↦ ⟨hu, by
      rw [mul_div_assoc, norm_mul, norm_pow, Complex.norm_of_nonneg hq0.le, sq, mul_assoc]
      have hle : q * (q * ‖y / x‖) ≤ q * ‖y / x‖ :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hq1.le) hq0.le
      exact hle.trans_lt ((lt_inv_mul_iff₀ hq0).mp hy)⟩) id))
  have h3 : Summable (deformedHomogeneousTerm α x (u * y) u q) :=
    summable_deformedHomogeneousTerm hq0 hq1 hx (h.imp id (Or.imp (fun ⟨hu, hy⟩ ↦ ⟨hu, by
      rw [mul_div_assoc, norm_mul, hu]
      exact (lt_inv_mul_iff₀ hq0).mp hy⟩) id))
  have h4 : Summable (deformedHomogeneousTerm α x (u * (q : ℂ) * y) u q) :=
    summable_deformedHomogeneousTerm hq0 hq1 hx (h.imp id (Or.imp (fun ⟨hu, hy⟩ ↦ ⟨hu, by
      rw [mul_div_assoc, norm_mul, norm_mul, hu, Complex.norm_of_nonneg hq0.le, mul_assoc]
      have hle : q * (q * ‖y / x‖) ≤ q * ‖y / x‖ :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hq1.le) hq0.le
      exact hle.trans_lt ((lt_inv_mul_iff₀ hq0).mp hy)⟩) id))
  exact proportionalFuncDiff_of_summable hq0 hq1 hx h1 h2 h3 h4

/-- Polynomial specialization at order $\alpha = 1$: $\mathrm{R}_1(x, y; u \mid q) = x + y$
and $x (x + q y) - x (x + q^2 y) + q^2 y (x + u y) - q y (x + u q y) = 0$. -/
theorem proportionalFuncDiff_example_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx : x ≠ 0) (y u : ℂ) :
    deformedHomogeneous 1 x y u q = x + y ∧
      x * (x + (q : ℂ) * y) - x * (x + (q : ℂ) ^ 2 * y) +
        (q : ℂ) ^ 2 * y * (x + u * y) - (q : ℂ) * y * (x + u * (q : ℂ) * y) = 0 := by
  have h1 := deformedHomogeneous_one_order hq1.ne x
  have hP := proportionalFuncDiff hq0 hq1 (α := 1) (y := y) (u := u) hx
    (Or.inr (Or.inr ⟨1, by simp⟩))
  rw [show (1 : ℂ) + 1 = (2 : ℕ) by norm_num, Complex.cpow_natCast,
    h1 ((q : ℂ) * y) u, h1 ((q : ℂ) ^ 2 * y) u, h1 (u * y) u, h1 (u * (q : ℂ) * y) u] at hP
  exact ⟨h1 y u, hP⟩

/-- Counterexample showing that at $\alpha = -1$ the identity $\mathrm{R}_{-1}(x, y; u \mid q) =
\Theta(-y / (q x), u / q)$ omits the prefactor $x^{-1}$: for $q = 1 / 2$, $u = 1 / 4$, $x = 2$,
$y = 0$, one has $\mathrm{R}_{-1}(2, 0; 1 / 4 \mid 1 / 2) = 1 / 2 \ne 1 = \Theta(0, 1 / 2)$. -/
theorem errata_example2_prefactor_counterexample :
    let q : ℝ := 1 / 2
    let u : ℂ := 1 / 4
    let x : ℂ := 2
    let y : ℂ := 0
    0 < q ∧ q < 1 ∧ ‖u‖ < q ∧ x ≠ 0 ∧ u ≠ 0 ∧
      deformedHomogeneous (-1) x y u q ≠ partialTheta (-(y / ((q : ℂ) * x))) (u / (q : ℂ)) := by
  intro q u x y
  have hq0 : 0 < q := by dsimp [q]; norm_num
  have hq1 : q < 1 := by dsimp [q]; norm_num
  have hu_lt : ‖u‖ < q := by
    dsimp only [u, q]
    have h4 : ‖((1 / 4 : ℝ) : ℂ)‖ = (1 / 4 : ℝ) := Complex.norm_of_nonneg (by norm_num)
    push_cast at h4; rw [h4]; norm_num
  refine ⟨hq0, hq1, hu_lt, by dsimp [x]; norm_num, by dsimp [u]; norm_num, ?_⟩
  rw [deformedHomogeneous_zero_y, show y = 0 from rfl, zero_div, neg_zero, partialTheta_zero_left]
  dsimp [x]; rw [Complex.cpow_neg_one]; norm_num

/-- Formal Ramanujan partial theta pantograph identity in `ℂ⟦X⟧`:
$x \Theta(-X / x, u / q) - x \Theta(-q X / x, u / q) + X \Theta(-u X / (q x), u / q) -
q X \Theta(-u X / x, u / q) = 0$. -/
theorem formalPartialTheta_pantograph {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ} (hx : x ≠ 0)
    (u : ℂ) :
    x • PowerSeries.rescale (-x⁻¹) (formalPartialTheta (u / (q : ℂ))) -
        x • PowerSeries.rescale (-((q : ℂ) / x)) (formalPartialTheta (u / (q : ℂ))) +
        PowerSeries.X * PowerSeries.rescale (-(u / ((q : ℂ) * x)))
          (formalPartialTheta (u / (q : ℂ))) -
        (q : ℂ) • (PowerSeries.X * PowerSeries.rescale (-(u / x))
          (formalPartialTheta (u / (q : ℂ)))) = 0 := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hP := congrArg (x • ·) (formalProportionalFuncDiff hq0 hq1 (-1) hx u)
  rw [formalDeformedHomogeneous_neg_one hq0 hq1 hx u] at hP
  have hinv_x : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  ext k
  have hk := congrArg (PowerSeries.coeff k) hP
  simp only [map_sub, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_rescale, map_zero,
    smul_eq_mul] at hk
  rcases k with _ | m
  · simp only [map_sub, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_X_mul, smul_eq_mul, pow_zero, one_mul, mul_zero,
      add_zero, map_zero, sub_self]
  · simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
      smul_eq_mul] at hk
    simp only [map_sub, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_succ_X_mul, smul_eq_mul, map_zero]
    rw [show (-1 : ℂ) + 1 = 0 by norm_num, Complex.cpow_zero, one_mul] at hk
    have h1 : -x⁻¹ = (q : ℂ) * -(1 / ((q : ℂ) * x)) := by field_simp [hqC, hx]
    have h2 : -((q : ℂ) / x) = (q : ℂ) ^ 2 * -(1 / ((q : ℂ) * x)) := by field_simp [hqC, hx]
    have h3 : -(u / ((q : ℂ) * x)) = u * -(1 / ((q : ℂ) * x)) := by field_simp [hqC, hx]
    have h4 : -(u / x) = u * (q : ℂ) * -(1 / ((q : ℂ) * x)) := by field_simp [hqC, hx]
    rw [h1, h2, h3, h4, mul_pow, mul_pow, mul_pow, mul_pow]
    linear_combination hk -
      (x * ((q : ℂ) ^ (m + 1) * (-(1 / ((q : ℂ) * x))) ^ (m + 1) *
          PowerSeries.coeff (m + 1) (formalPartialTheta (u / (q : ℂ)))) -
        x * (((q : ℂ) ^ 2) ^ (m + 1) * (-(1 / ((q : ℂ) * x))) ^ (m + 1) *
          PowerSeries.coeff (m + 1) (formalPartialTheta (u / (q : ℂ)))) +
        u ^ m * (-(1 / ((q : ℂ) * x))) ^ m * PowerSeries.coeff m
          (formalPartialTheta (u / (q : ℂ))) -
        (q : ℂ) * ((u * (q : ℂ)) ^ m * (-(1 / ((q : ℂ) * x))) ^ m *
          PowerSeries.coeff m (formalPartialTheta (u / (q : ℂ))))) * hinv_x

/-- Analytic Ramanujan partial theta pantograph identity:
$x \Theta(-y / x, u / q) - x \Theta(-q y / x, u / q) + y \Theta(-u y / (q x), u / q) -
q y \Theta(-u y / x, u / q) = 0$. -/
theorem partialTheta_pantograph {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ} (hx : x ≠ 0)
    (y u : ℂ) (h : ‖u‖ < q ∨ (u = (q : ℂ) ∧ ‖y / x‖ < 1)) :
    x * partialTheta (-(y / x)) (u / (q : ℂ)) -
        x * partialTheta (-(((q : ℂ) * y) / x)) (u / (q : ℂ)) +
        y * partialTheta (-((u * y) / ((q : ℂ) * x))) (u / (q : ℂ)) -
        (q : ℂ) * y * partialTheta (-((u * y) / x)) (u / (q : ℂ)) = 0 := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hcond : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < q⁻¹ * ‖(q : ℂ) ^ (-(-1 : ℂ))‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ (-1 : ℂ) = (q : ℂ) ^ n) := by
    rcases h with hu | ⟨rfl, hy⟩
    · exact Or.inl hu
    · refine Or.inr (Or.inl ⟨Complex.norm_of_nonneg hq0.le, ?_⟩)
      simpa only [neg_neg, Complex.cpow_one, Complex.norm_of_nonneg hq0.le,
        inv_mul_cancel₀ hq0.ne'] using hy
  have hP := congrArg (x * ·) (proportionalFuncDiff hq0 hq1 (α := -1) (y := y) (u := u) hx hcond)
  rw [mul_zero, deformedHomogeneous_neg_one hq0 hq1 hx, deformedHomogeneous_neg_one hq0 hq1 hx,
    deformedHomogeneous_neg_one hq0 hq1 hx, deformedHomogeneous_neg_one hq0 hq1 hx,
    show (-1 : ℂ) + 1 = 0 by norm_num, Complex.cpow_zero, one_mul] at hP
  have h1 : -(((q : ℂ) * y) / ((q : ℂ) * x)) = -(y / x) := by field_simp [hqC, hx]
  have h2 : -(((q : ℂ) ^ 2 * y) / ((q : ℂ) * x)) = -(((q : ℂ) * y) / x) := by field_simp [hqC, hx]
  have h3 : -((u * (q : ℂ) * y) / ((q : ℂ) * x)) = -((u * y) / x) := by field_simp [hqC, hx]
  rw [h1, h2, h3] at hP
  linear_combination hP -
    (x * partialTheta (-(y / x)) (u / (q : ℂ)) -
      x * partialTheta (-(((q : ℂ) * y) / x)) (u / (q : ℂ)) +
      y * partialTheta (-((u * y) / ((q : ℂ) * x))) (u / (q : ℂ)) -
      (q : ℂ) * y * partialTheta (-((u * y) / x)) (u / (q : ℂ))) *
      (mul_inv_cancel₀ hx)

/-- Formal Cauchy specialization ($u = q$) of the proportional functional-difference equation:
$(x + q^{\alpha + 1} X) F_\alpha(x, q X) = (x + q X) F_\alpha(x, q^2 X)$ in `ℂ⟦X⟧`. -/
theorem formalProportionalFuncDiff_cauchy {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α : ℂ) {x : ℂ}
    (hx : x ≠ 0) :
    (PowerSeries.C x + PowerSeries.C ((q : ℂ) ^ (α + 1)) * PowerSeries.X) *
        PowerSeries.rescale (q : ℂ) (formalDeformedHomogeneous α x (q : ℂ) q) =
      (PowerSeries.C x + PowerSeries.C (q : ℂ) * PowerSeries.X) *
        PowerSeries.rescale ((q : ℂ) ^ 2) (formalDeformedHomogeneous α x (q : ℂ) q) := by
  have hP := formalProportionalFuncDiff hq0 hq1 α hx (q : ℂ)
  rw [show (q : ℂ) * (q : ℂ) = (q : ℂ) ^ 2 by ring] at hP
  apply eq_of_sub_eq_zero
  rw [← hP]
  ext k
  simp only [add_mul, map_add, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, smul_eq_mul, mul_assoc]
  ring

/-- Analytic Cauchy specialization ($u = q$) of the proportional functional-difference equation:
$(x + q^{\alpha + 1} y) \mathrm{R}_\alpha(x, q y; q \mid q) =
(x + q y) \mathrm{R}_\alpha(x, q^2 y; q \mid q)$. -/
theorem proportionalFuncDiff_cauchy {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α x y : ℂ} (hx : x ≠ 0)
    (h : ‖y / x‖ < q⁻¹ * ‖(q : ℂ) ^ (-α)‖ ∨ (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n)) :
    (x + (q : ℂ) ^ (α + 1) * y) * deformedHomogeneous α x ((q : ℂ) * y) (q : ℂ) q =
      (x + (q : ℂ) * y) * deformedHomogeneous α x ((q : ℂ) ^ 2 * y) (q : ℂ) q := by
  have hcond : ‖(q : ℂ)‖ < q ∨ (‖(q : ℂ)‖ = q ∧ ‖y / x‖ < q⁻¹ * ‖(q : ℂ) ^ (-α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n) :=
    h.elim (fun hy ↦ Or.inr (Or.inl ⟨Complex.norm_of_nonneg hq0.le, hy⟩))
      (fun hn ↦ Or.inr (Or.inr hn))
  have hP := proportionalFuncDiff hq0 hq1 hx hcond
  rw [show (q : ℂ) * (q : ℂ) * y = (q : ℂ) ^ 2 * y by ring] at hP
  linear_combination hP

end PantographEquations

end Papers.arxiv_2607_19622
