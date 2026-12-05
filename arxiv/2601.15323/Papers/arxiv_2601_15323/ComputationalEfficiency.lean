module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Cadenas R., Yorman J. Mendoza N,
   "A new iterative three-point method for solving systems of nonlinear equations",
   arXiv:2601.15323 (v1), https://arxiv.org/abs/2601.15323. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic

/-!
# Computational Cost and Ostrowski Efficiency Analysis

Formalization of the computational cost and Ostrowski efficiency index comparison for the
three-point iterative scheme $\Phi^{(6)}_1$ against the fifth-order scheme $\Phi^{(5)}_1$ of
Cordero et al. (2009) and the sixth-order scheme $\Phi^{(6)}_2$ of Cordero et al. (2010), all
proved under standard Lean axioms.

## Main declarations

- **General Ostrowski efficiency framework**:
  `computationalCost`, `ostrowskiEfficiency`, `efficiencyRatio`, `efficiencyRatio_eq_log_div`,
  `one_lt_efficiencyRatio_iff`, `one_lt_efficiencyRatio_iff_lt_ostrowskiEfficiency`,
  `efficiencyRatio_eq_one_iff`, `efficiencyRatio_lt_one_iff`.
- **Operation counts, cost functions, and efficiency indices**:
  `opsPhi6_1`, `opsPhi6_1_eq_lu_count`, `costPhi6_1`, `costPhi5_1`, `costPhi6_2`,
  `efficiencyPhi6_1`, `efficiencyPhi5_1`, `efficiencyPhi6_2`, `costPhi6_1_pos`, `costPhi5_1_pos`,
  `costPhi6_2_pos`.
- **Efficiency comparison between $\Phi^{(6)}_1$ and $\Phi^{(5)}_1$**:
  `boundaryG`, `costPhi5_1_mul_log_sub_costPhi6_1_mul_log`,
  `efficiencyRatio_phi6_1_phi5_1_gt_one_iff`, `efficiencyRatio_phi6_1_phi5_1_eq_one_iff`,
  `efficiencyRatio_phi6_1_phi5_1_lt_one_iff`, `efficiencyPhi5_1_lt_efficiencyPhi6_1_iff`,
  `boundaryG_neg_of_ge_21`, `affirmation_phi6_1_more_efficient_phi5_1`,
  `affirmation_efficiencyRatio_phi6_1_phi5_1_gt_one`,
  `exists_efficiencyPhi6_1_lt_efficiencyPhi5_1_at_20`.
- **Same-order comparison between $\Phi^{(6)}_1$ and $\Phi^{(6)}_2$**:
  `boundaryF`, `costPhi6_1_sub_costPhi6_2`, `boundaryF_ge_18`, `costPhi6_2_lt_costPhi6_1`,
  `efficiencyPhi6_1_lt_efficiencyPhi6_2`, `efficiencyRatio_phi6_1_phi6_2_lt_one`.
- **Generic multivariate order-5 comparison**:
  `costPhi6_1_sub_costPhi5_1`, `costPhi5_1_lt_costPhi6_1`,
  `orderFive_efficiencyPhi6_1_lt_efficiencyPhi5_1`,
  `orderFive_efficiencyRatio_phi6_1_phi5_1_lt_one`.

## Source correspondence

- `ARTICULO_YORMAN__CARLOSARXIV.tex` (`arXiv:2601.15323v1`,
  Section 5, lines 442--544):
  - General computational cost and Ostrowski efficiency index (lines 443--448):
    `computationalCost`, `ostrowskiEfficiency`.
  - LU decomposition and triangular-system operation count for $\Phi^{(6)}_1$ (lines 450--456):
    `opsPhi6_1`, `opsPhi6_1_eq_lu_count`.
  - Cost and efficiency formulas `\label{CC1}`, `\label{CC2}`, `\label{CC3}` (lines 459--461,
    491--492): `costPhi6_1`, `costPhi5_1`, `costPhi6_2`, `efficiencyPhi6_1`, `efficiencyPhi5_1`,
    `efficiencyPhi6_2`.
  - Efficiency ratio $R^{p,q}_{i,j}$ (lines 496--498): `efficiencyRatio`,
    `efficiencyRatio_eq_log_div`, `one_lt_efficiencyRatio_iff`.
  - Boundary function $g(n, \mu_1, l)$, equations `\label{BC}` and `\label{BC2}`, and
    Affirmation for $n \ge 21$ (lines 500--524): `boundaryG`,
    `efficiencyRatio_phi6_1_phi5_1_gt_one_iff`, `boundaryG_neg_of_ge_21`,
    `affirmation_phi6_1_more_efficient_phi5_1`, `exists_efficiencyPhi6_1_lt_efficiencyPhi5_1_at_20`.
  - Same-order comparison with $\Phi^{(6)}_2$ via $f(n, l) \ge 18$ (lines 526--544):
    `boundaryF`, `costPhi6_1_sub_costPhi6_2`, `boundaryF_ge_18`, `costPhi6_2_lt_costPhi6_1`,
    `efficiencyPhi6_1_lt_efficiencyPhi6_2`.

## Formalization notes

The operation counts, cost formulas (`CC1`, `CC2`, `CC3`), threshold inequality (`n ≥ 21`), and
same-order comparison (`n ≥ 2`, `l ≥ 1`) in Section 5 of `arXiv:2601.15323v1` are algebraically
sound as stated for the defined cost and efficiency expressions. Because the vector scheme
$\Phi^{(6)}_1$ has generic multivariate convergence order $5$ for $n \ge 2$ (attaining order $6$
for $n = 1$ or when the second Fréchet derivative bilinear map is associative), the order-$5$
Ostrowski index $5^{1 / C^{(6)}_1}$ is also recorded alongside $6^{1 / C^{(6)}_1}$.
-/

@[expose] public section

namespace Papers.arxiv_2601_15323

noncomputable section

/-! ### 1. General Ostrowski Efficiency Framework -/

/-- Total computational cost per iteration for an $n$-dimensional nonlinear system solver,
combining $P_0(n)$ scalar function evaluations of weight $\mu_0$, $P_1(n)$ scalar Jacobian
evaluations of weight $\mu_1$, and $P(l, n)$ multiplicative/divisive arithmetic operations where
each division counts as $l$ multiplications. -/
def computationalCost (P₀ P₁ : ℕ → ℝ) (P : ℝ → ℕ → ℝ) (μ₀ μ₁ l : ℝ) (n : ℕ) : ℝ :=
  P₀ n * μ₀ + P₁ n * μ₁ + P l n

/-- Unfolding lemma for `computationalCost`. -/
theorem computationalCost_def (P₀ P₁ : ℕ → ℝ) (P : ℝ → ℕ → ℝ) (μ₀ μ₁ l : ℝ) (n : ℕ) :
    computationalCost P₀ P₁ P μ₀ μ₁ l n = P₀ n * μ₀ + P₁ n * μ₁ + P l n :=
  rfl

/-- Ostrowski efficiency index $E = p^{1 / C}$ of an iterative method with convergence order $p$
and per-iteration computational cost $C$. -/
def ostrowskiEfficiency (p : ℝ) (C : ℝ) : ℝ :=
  p ^ (1 / C)

/-- Unfolding lemma for `ostrowskiEfficiency`. -/
theorem ostrowskiEfficiency_def (p : ℝ) (C : ℝ) :
    ostrowskiEfficiency p C = p ^ (1 / C) :=
  rfl

/-- Positivity of `ostrowskiEfficiency p C` for positive order $p > 0$. -/
theorem ostrowskiEfficiency_pos {p C : ℝ} (hp : 0 < p) :
    0 < ostrowskiEfficiency p C :=
  Real.rpow_pos_of_pos hp (1 / C)

/-- For order $p > 1$ and positive cost $C > 0$, `ostrowskiEfficiency p C > 1`. -/
theorem one_lt_ostrowskiEfficiency {p C : ℝ} (hp : 1 < p) (hC : 0 < C) :
    1 < ostrowskiEfficiency p C :=
  Real.one_lt_rpow hp (one_div_pos.mpr hC)

/-- Natural logarithm of `ostrowskiEfficiency p C` for positive order $p > 0$. -/
theorem log_ostrowskiEfficiency {p C : ℝ} (hp : 0 < p) :
    Real.log (ostrowskiEfficiency p C) = Real.log p / C := by
  rw [ostrowskiEfficiency_def, Real.log_rpow hp, one_div_mul_eq_div]

/-- For order $p > 1$ and positive costs $0 < C_1 < C_2$, the lower-cost method has strictly
greater Ostrowski efficiency index. -/
theorem ostrowskiEfficiency_lt_ostrowskiEfficiency_of_lt_cost {p C₁ C₂ : ℝ}
    (hp : 1 < p) (hC₁ : 0 < C₁) (hC : C₁ < C₂) :
    ostrowskiEfficiency p C₂ < ostrowskiEfficiency p C₁ :=
  Real.rpow_lt_rpow_of_exponent_lt hp (one_div_lt_one_div_of_lt hC₁ hC)

/-- Ostrowski efficiency ratio $R^{p,q} = (C_q \log p) / (C_p \log q)$ comparing a method of
order $p$ and cost $C_p$ against a method of order $q$ and cost $C_q$. -/
def efficiencyRatio (p q Cp Cq : ℝ) : ℝ :=
  (Cq * Real.log p) / (Cp * Real.log q)

/-- Unfolding lemma for `efficiencyRatio`. -/
theorem efficiencyRatio_def (p q Cp Cq : ℝ) :
    efficiencyRatio p q Cp Cq = (Cq * Real.log p) / (Cp * Real.log q) :=
  rfl

/-- For orders $p, q > 1$ and positive costs $C_p, C_q > 0$, `efficiencyRatio p q Cp Cq` equals
the ratio of logarithms $\log(p^{1/C_p}) / \log(q^{1/C_q})$. -/
theorem efficiencyRatio_eq_log_div {p q Cp Cq : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hCp : 0 < Cp) (hCq : 0 < Cq) :
    efficiencyRatio p q Cp Cq =
      Real.log (ostrowskiEfficiency p Cp) / Real.log (ostrowskiEfficiency q Cq) := by
  rw [efficiencyRatio_def, log_ostrowskiEfficiency (zero_lt_one.trans hp),
    log_ostrowskiEfficiency (zero_lt_one.trans hq)]
  have hlogq : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  field_simp [hCp.ne', hCq.ne', hlogq]

/-- Equivalence between $R^{p,q} > 1$ and $E_q < E_p$ for $p, q > 1$ and $C_p, C_q > 0$. -/
theorem one_lt_efficiencyRatio_iff_lt_ostrowskiEfficiency {p q Cp Cq : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hCp : 0 < Cp) (hCq : 0 < Cq) :
    1 < efficiencyRatio p q Cp Cq ↔ ostrowskiEfficiency q Cq < ostrowskiEfficiency p Cp := by
  have hEq : 0 < ostrowskiEfficiency q Cq := ostrowskiEfficiency_pos (zero_lt_one.trans hq)
  have hEp : 0 < ostrowskiEfficiency p Cp := ostrowskiEfficiency_pos (zero_lt_one.trans hp)
  have hlogEq : 0 < Real.log (ostrowskiEfficiency q Cq) :=
    Real.log_pos (one_lt_ostrowskiEfficiency hq hCq)
  rw [efficiencyRatio_eq_log_div hp hq hCp hCq, one_lt_div hlogEq, Real.log_lt_log_iff hEq hEp]

/-- Strict inequality equivalence between `ostrowskiEfficiency` and cross-multiplied logarithms
for $p, q > 1$ and $C_p, C_q > 0$. -/
theorem ostrowskiEfficiency_lt_ostrowskiEfficiency_iff {p q Cp Cq : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hCp : 0 < Cp) (hCq : 0 < Cq) :
    ostrowskiEfficiency q Cq < ostrowskiEfficiency p Cp ↔ Cp * Real.log q < Cq * Real.log p := by
  have hEq : 0 < ostrowskiEfficiency q Cq := ostrowskiEfficiency_pos (zero_lt_one.trans hq)
  have hEp : 0 < ostrowskiEfficiency p Cp := ostrowskiEfficiency_pos (zero_lt_one.trans hp)
  rw [← Real.log_lt_log_iff hEq hEp,
    log_ostrowskiEfficiency (zero_lt_one.trans hq),
    log_ostrowskiEfficiency (zero_lt_one.trans hp),
    div_lt_div_iff₀ hCq hCp, mul_comm (Real.log q) Cp, mul_comm (Real.log p) Cq]

/-- Cross-multiplication characterization of $R^{p,q} > 1$ for $p, q > 1$ and $C_p, C_q > 0$. -/
theorem one_lt_efficiencyRatio_iff {p q Cp Cq : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hCp : 0 < Cp) (hCq : 0 < Cq) :
    1 < efficiencyRatio p q Cp Cq ↔ Cp * Real.log q < Cq * Real.log p :=
  (one_lt_efficiencyRatio_iff_lt_ostrowskiEfficiency hp hq hCp hCq).trans
    (ostrowskiEfficiency_lt_ostrowskiEfficiency_iff hp hq hCp hCq)

/-- Boundary characterization $R^{p,q} = 1 \iff C_p \log q = C_q \log p$ for $p, q > 1$ and
$C_p, C_q > 0$. -/
theorem efficiencyRatio_eq_one_iff {p q Cp Cq : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hCp : 0 < Cp) (hCq : 0 < Cq) :
    efficiencyRatio p q Cp Cq = 1 ↔ Cp * Real.log q = Cq * Real.log p := by
  have hlogEq : Real.log (ostrowskiEfficiency q Cq) ≠ 0 :=
    (Real.log_pos (one_lt_ostrowskiEfficiency hq hCq)).ne'
  rw [efficiencyRatio_eq_log_div hp hq hCp hCq, div_eq_one_iff_eq hlogEq,
    log_ostrowskiEfficiency (zero_lt_one.trans hp),
    log_ostrowskiEfficiency (zero_lt_one.trans hq),
    div_eq_div_iff hCp.ne' hCq.ne', eq_comm, mul_comm (Real.log q) Cp, mul_comm (Real.log p) Cq]

/-- Equivalence between $R^{p,q} < 1$ and $E_p < E_q$ for $p, q > 1$ and $C_p, C_q > 0$. -/
theorem efficiencyRatio_lt_one_iff_ostrowskiEfficiency_lt {p q Cp Cq : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hCp : 0 < Cp) (hCq : 0 < Cq) :
    efficiencyRatio p q Cp Cq < 1 ↔ ostrowskiEfficiency p Cp < ostrowskiEfficiency q Cq := by
  have hEq : 0 < ostrowskiEfficiency q Cq := ostrowskiEfficiency_pos (zero_lt_one.trans hq)
  have hEp : 0 < ostrowskiEfficiency p Cp := ostrowskiEfficiency_pos (zero_lt_one.trans hp)
  have hlogEq : 0 < Real.log (ostrowskiEfficiency q Cq) :=
    Real.log_pos (one_lt_ostrowskiEfficiency hq hCq)
  rw [efficiencyRatio_eq_log_div hp hq hCp hCq, div_lt_one hlogEq, Real.log_lt_log_iff hEp hEq]

/-- Characterization of $R^{p,q} < 1 \iff C_q \log p < C_p \log q$ for $p, q > 1$ and
$C_p, C_q > 0$. -/
theorem efficiencyRatio_lt_one_iff {p q Cp Cq : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hCp : 0 < Cp) (hCq : 0 < Cq) :
    efficiencyRatio p q Cp Cq < 1 ↔ Cq * Real.log p < Cp * Real.log q :=
  (efficiencyRatio_lt_one_iff_ostrowskiEfficiency_lt hp hq hCp hCq).trans
    (ostrowskiEfficiency_lt_ostrowskiEfficiency_iff hq hp hCq hCp)

/-! ### 2. Explicit Operation Counts and Cost Functions -/

/-- Number of product-equivalent arithmetic operations $P(l, n) = \frac{n}{2}(2n^2 + 15n - 3 +
3l(n + 1))$ per iteration of the three-point method $\Phi^{(6)}_1$. -/
def opsPhi6_1 (l : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / 2 * (2 * n ^ 2 + 15 * n - 3 + 3 * l * (n + 1))

/-- Unfolding lemma for `opsPhi6_1`. -/
theorem opsPhi6_1_def (l : ℝ) (n : ℕ) :
    opsPhi6_1 l n = (n : ℝ) / 2 * (2 * n ^ 2 + 15 * n - 3 + 3 * l * (n + 1)) :=
  rfl

/-- Exact accounting of `opsPhi6_1` from three LU decompositions, six triangular system solves,
five matrix-vector products, one scalar-matrix product, and one scalar-vector product. -/
theorem opsPhi6_1_eq_lu_count (n : ℕ) (l : ℝ) :
    opsPhi6_1 l n =
      3 * ((n : ℝ) * (n - 1) * (2 * n - 1) / 6 + n * (n - 1)) + 6 * n ^ 2 + n +
        l * (3 * (n * (n - 1) / 2) + 3 * n) := by
  unfold opsPhi6_1
  ring

/-- Per-iteration computational cost $C^{(6)}_1(\mu_0, \mu_1, l, n)$ of $\Phi^{(6)}_1$. -/
def costPhi6_1 (μ₀ μ₁ l : ℝ) (n : ℕ) : ℝ :=
  2 * n * μ₀ + 2 * n ^ 2 * μ₁ + opsPhi6_1 l n

/-- Unfolding lemma for `costPhi6_1`. -/
theorem costPhi6_1_def (μ₀ μ₁ l : ℝ) (n : ℕ) :
    costPhi6_1 μ₀ μ₁ l n = 2 * n * μ₀ + 2 * n ^ 2 * μ₁ + opsPhi6_1 l n :=
  rfl

/-- `costPhi6_1` as an instance of `computationalCost` with $P_0(n) = 2n$ and $P_1(n) = 2n^2$. -/
theorem costPhi6_1_eq_computationalCost (μ₀ μ₁ l : ℝ) (n : ℕ) :
    costPhi6_1 μ₀ μ₁ l n =
      computationalCost (fun m => 2 * (m : ℝ)) (fun m => 2 * (m : ℝ) ^ 2) opsPhi6_1 μ₀ μ₁ l n :=
  rfl

/-- Per-iteration computational cost $C^{(5)}_1(\mu_0, \mu_1, l, n)$ of the fifth-order
three-point method $\Phi^{(5)}_1$. -/
def costPhi5_1 (μ₀ μ₁ l : ℝ) (n : ℕ) : ℝ :=
  2 * n * μ₀ + 2 * n ^ 2 * μ₁ + (n : ℝ) / 2 * (2 * n ^ 2 + 9 * n - 3 + 3 * l * (n + 1))

/-- Unfolding lemma for `costPhi5_1`. -/
theorem costPhi5_1_def (μ₀ μ₁ l : ℝ) (n : ℕ) :
    costPhi5_1 μ₀ μ₁ l n =
      2 * n * μ₀ + 2 * n ^ 2 * μ₁ + (n : ℝ) / 2 * (2 * n ^ 2 + 9 * n - 3 + 3 * l * (n + 1)) :=
  rfl

/-- Per-iteration computational cost $C^{(6)}_2(\mu_0, \mu_1, l, n)$ of the sixth-order
three-point method $\Phi^{(6)}_2$. -/
def costPhi6_2 (μ₀ μ₁ l : ℝ) (n : ℕ) : ℝ :=
  2 * n * μ₀ + 2 * n ^ 2 * μ₁ + (n : ℝ) / 3 * (2 * n ^ 2 + 18 * n + 4 + 3 * l * (n + 1))

/-- Unfolding lemma for `costPhi6_2`. -/
theorem costPhi6_2_def (μ₀ μ₁ l : ℝ) (n : ℕ) :
    costPhi6_2 μ₀ μ₁ l n =
      2 * n * μ₀ + 2 * n ^ 2 * μ₁ + (n : ℝ) / 3 * (2 * n ^ 2 + 18 * n + 4 + 3 * l * (n + 1)) :=
  rfl

/-- Ostrowski efficiency index $E^{(6)}_1 = 6^{1 / C^{(6)}_1}$ of $\Phi^{(6)}_1$. -/
def efficiencyPhi6_1 (μ₀ μ₁ l : ℝ) (n : ℕ) : ℝ :=
  ostrowskiEfficiency 6 (costPhi6_1 μ₀ μ₁ l n)

/-- Unfolding lemma for `efficiencyPhi6_1`. -/
theorem efficiencyPhi6_1_def (μ₀ μ₁ l : ℝ) (n : ℕ) :
    efficiencyPhi6_1 μ₀ μ₁ l n = ostrowskiEfficiency 6 (costPhi6_1 μ₀ μ₁ l n) :=
  rfl

/-- Ostrowski efficiency index $E^{(5)}_1 = 5^{1 / C^{(5)}_1}$ of $\Phi^{(5)}_1$. -/
def efficiencyPhi5_1 (μ₀ μ₁ l : ℝ) (n : ℕ) : ℝ :=
  ostrowskiEfficiency 5 (costPhi5_1 μ₀ μ₁ l n)

/-- Unfolding lemma for `efficiencyPhi5_1`. -/
theorem efficiencyPhi5_1_def (μ₀ μ₁ l : ℝ) (n : ℕ) :
    efficiencyPhi5_1 μ₀ μ₁ l n = ostrowskiEfficiency 5 (costPhi5_1 μ₀ μ₁ l n) :=
  rfl

/-- Ostrowski efficiency index $E^{(6)}_2 = 6^{1 / C^{(6)}_2}$ of $\Phi^{(6)}_2$. -/
def efficiencyPhi6_2 (μ₀ μ₁ l : ℝ) (n : ℕ) : ℝ :=
  ostrowskiEfficiency 6 (costPhi6_2 μ₀ μ₁ l n)

/-- Unfolding lemma for `efficiencyPhi6_2`. -/
theorem efficiencyPhi6_2_def (μ₀ μ₁ l : ℝ) (n : ℕ) :
    efficiencyPhi6_2 μ₀ μ₁ l n = ostrowskiEfficiency 6 (costPhi6_2 μ₀ μ₁ l n) :=
  rfl

/-- Strict positivity of `costPhi6_1` for $n \ge 2$, $\mu_0 > 0$, $\mu_1 > 0$, and $l \ge 1$. -/
theorem costPhi6_1_pos {n : ℕ} {μ₀ μ₁ l : ℝ}
    (hn : 2 ≤ n) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hl : 1 ≤ l) :
    0 < costPhi6_1 μ₀ μ₁ l n := by
  have hn' : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  unfold costPhi6_1 opsPhi6_1
  have h1 : 0 < 2 * (n : ℝ) * μ₀ := by positivity
  have h2 : 0 < 2 * (n : ℝ) ^ 2 * μ₁ := by positivity
  have h3 : 0 < (n : ℝ) / 2 * (2 * n ^ 2 + 15 * n - 3 + 3 * l * (n + 1)) := by nlinarith
  linarith

/-- Strict positivity of `costPhi5_1` for $n \ge 2$, $\mu_0 > 0$, $\mu_1 > 0$, and $l \ge 1$. -/
theorem costPhi5_1_pos {n : ℕ} {μ₀ μ₁ l : ℝ}
    (hn : 2 ≤ n) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hl : 1 ≤ l) :
    0 < costPhi5_1 μ₀ μ₁ l n := by
  have hn' : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  unfold costPhi5_1
  have h1 : 0 < 2 * (n : ℝ) * μ₀ := by positivity
  have h2 : 0 < 2 * (n : ℝ) ^ 2 * μ₁ := by positivity
  have h3 : 0 < (n : ℝ) / 2 * (2 * n ^ 2 + 9 * n - 3 + 3 * l * (n + 1)) := by nlinarith
  linarith

/-- Strict positivity of `costPhi6_2` for $n \ge 2$, $\mu_0 > 0$, $\mu_1 > 0$, and $l \ge 1$. -/
theorem costPhi6_2_pos {n : ℕ} {μ₀ μ₁ l : ℝ}
    (hn : 2 ≤ n) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hl : 1 ≤ l) :
    0 < costPhi6_2 μ₀ μ₁ l n := by
  have hn' : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  unfold costPhi6_2
  have h1 : 0 < 2 * (n : ℝ) * μ₀ := by positivity
  have h2 : 0 < 2 * (n : ℝ) ^ 2 * μ₁ := by positivity
  have h3 : 0 < (n : ℝ) / 3 * (2 * n ^ 2 + 18 * n + 4 + 3 * l * (n + 1)) := by nlinarith
  linarith

/-! ### 3. Comparing $\Phi^{(6)}_1$ with $\Phi^{(5)}_1$ -/

/-- Boundary function $g(n, \mu_1, l)$ separating the efficiency regions $R^{6,5}_{1,1} > 1$
and $R^{6,5}_{1,1} < 1$ via $\mu_0 = g(n, \mu_1, l)$. -/
def boundaryG (n : ℕ) (μ₁ l : ℝ) : ℝ :=
  (4 * n * (Real.log 5 - Real.log 6) * μ₁ + 2 * n ^ 2 * (Real.log 5 - Real.log 6) +
    3 * n * (5 * Real.log 5 - 3 * Real.log 6) + 3 * (Real.log 6 - Real.log 5) +
    3 * n * (Real.log 5 - Real.log 6) * l + 3 * (Real.log 5 - Real.log 6) * l) /
    (4 * (Real.log 6 - Real.log 5))

/-- Unfolding lemma for `boundaryG`. -/
theorem boundaryG_def (n : ℕ) (μ₁ l : ℝ) :
    boundaryG n μ₁ l =
      (4 * n * (Real.log 5 - Real.log 6) * μ₁ + 2 * n ^ 2 * (Real.log 5 - Real.log 6) +
        3 * n * (5 * Real.log 5 - 3 * Real.log 6) + 3 * (Real.log 6 - Real.log 5) +
        3 * n * (Real.log 5 - Real.log 6) * l + 3 * (Real.log 5 - Real.log 6) * l) /
        (4 * (Real.log 6 - Real.log 5)) :=
  rfl

private lemma log_five_lt_log_six : Real.log 5 < Real.log 6 :=
  Real.log_lt_log (by norm_num) (by norm_num)

private lemma ten_mul_log_five_lt_nine_mul_log_six : 10 * Real.log 5 < 9 * Real.log 6 := by
  have hpow : (5 : ℝ) ^ 10 < (6 : ℝ) ^ 9 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  simpa only [Real.log_pow, Nat.cast_ofNat] using hlog

private lemma twenty_six_mul_log_six_lt_twenty_nine_mul_log_five :
    26 * Real.log 6 < 29 * Real.log 5 := by
  have hpow : (6 : ℝ) ^ 26 < (5 : ℝ) ^ 29 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  simpa only [Real.log_pow, Nat.cast_ofNat] using hlog

/-- Exact algebraic factorization of $C^{(5)}_1 \log 6 - C^{(6)}_1 \log 5$ in terms of
$\mu_0 - g(n, \mu_1, l)$. -/
theorem costPhi5_1_mul_log_sub_costPhi6_1_mul_log (μ₀ μ₁ l : ℝ) (n : ℕ) :
    costPhi5_1 μ₀ μ₁ l n * Real.log 6 - costPhi6_1 μ₀ μ₁ l n * Real.log 5 =
      2 * (n : ℝ) * (Real.log 6 - Real.log 5) * (μ₀ - boundaryG n μ₁ l) := by
  have hne : Real.log 6 - Real.log 5 ≠ 0 := sub_ne_zero.mpr log_five_lt_log_six.ne'
  unfold costPhi5_1 costPhi6_1 opsPhi6_1 boundaryG
  field_simp [hne]
  ring

/-- Equivalence $R^{6,5}_{1,1} > 1 \iff g(n, \mu_1, l) < \mu_0$ for $n \ge 2$, $\mu_0, \mu_1 > 0$,
and $l \ge 1$. -/
theorem efficiencyRatio_phi6_1_phi5_1_gt_one_iff {n : ℕ} {μ₀ μ₁ l : ℝ}
    (hn : 2 ≤ n) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hl : 1 ≤ l) :
    1 < efficiencyRatio 6 5 (costPhi6_1 μ₀ μ₁ l n) (costPhi5_1 μ₀ μ₁ l n) ↔
      boundaryG n μ₁ l < μ₀ := by
  have hC6 : 0 < costPhi6_1 μ₀ μ₁ l n := costPhi6_1_pos hn hμ₀ hμ₁ hl
  have hC5 : 0 < costPhi5_1 μ₀ μ₁ l n := costPhi5_1_pos hn hμ₀ hμ₁ hl
  rw [one_lt_efficiencyRatio_iff (by norm_num) (by norm_num) hC6 hC5, ← sub_pos,
    costPhi5_1_mul_log_sub_costPhi6_1_mul_log]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log 6 - Real.log 5 := sub_pos.mpr log_five_lt_log_six
  have hfac : 0 < 2 * (n : ℝ) * (Real.log 6 - Real.log 5) := by positivity
  rw [mul_pos_iff_of_pos_left hfac, sub_pos]

/-- Boundary equivalence $R^{6,5}_{1,1} = 1 \iff \mu_0 = g(n, \mu_1, l)$ for $n \ge 2$,
$\mu_0, \mu_1 > 0$, and $l \ge 1$. -/
theorem efficiencyRatio_phi6_1_phi5_1_eq_one_iff {n : ℕ} {μ₀ μ₁ l : ℝ}
    (hn : 2 ≤ n) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hl : 1 ≤ l) :
    efficiencyRatio 6 5 (costPhi6_1 μ₀ μ₁ l n) (costPhi5_1 μ₀ μ₁ l n) = 1 ↔
      μ₀ = boundaryG n μ₁ l := by
  have hC6 : 0 < costPhi6_1 μ₀ μ₁ l n := costPhi6_1_pos hn hμ₀ hμ₁ hl
  have hC5 : 0 < costPhi5_1 μ₀ μ₁ l n := costPhi5_1_pos hn hμ₀ hμ₁ hl
  rw [efficiencyRatio_eq_one_iff (by norm_num) (by norm_num) hC6 hC5, eq_comm, ← sub_eq_zero,
    costPhi5_1_mul_log_sub_costPhi6_1_mul_log]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log 6 - Real.log 5 := sub_pos.mpr log_five_lt_log_six
  have hfac : 2 * (n : ℝ) * (Real.log 6 - Real.log 5) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hfac, sub_eq_zero]

/-- Equivalence $R^{6,5}_{1,1} < 1 \iff \mu_0 < g(n, \mu_1, l)$ for $n \ge 2$, $\mu_0, \mu_1 > 0$,
and $l \ge 1$. -/
theorem efficiencyRatio_phi6_1_phi5_1_lt_one_iff {n : ℕ} {μ₀ μ₁ l : ℝ}
    (hn : 2 ≤ n) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hl : 1 ≤ l) :
    efficiencyRatio 6 5 (costPhi6_1 μ₀ μ₁ l n) (costPhi5_1 μ₀ μ₁ l n) < 1 ↔
      μ₀ < boundaryG n μ₁ l := by
  have hC6 : 0 < costPhi6_1 μ₀ μ₁ l n := costPhi6_1_pos hn hμ₀ hμ₁ hl
  have hC5 : 0 < costPhi5_1 μ₀ μ₁ l n := costPhi5_1_pos hn hμ₀ hμ₁ hl
  rw [efficiencyRatio_lt_one_iff (by norm_num) (by norm_num) hC6 hC5, ← sub_neg,
    costPhi5_1_mul_log_sub_costPhi6_1_mul_log]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log 6 - Real.log 5 := sub_pos.mpr log_five_lt_log_six
  have hfac : 0 < 2 * (n : ℝ) * (Real.log 6 - Real.log 5) := by positivity
  exact ⟨fun h => sub_neg.mp (neg_of_mul_neg_right h hfac.le),
    fun h => mul_neg_of_pos_of_neg hfac (sub_neg.mpr h)⟩

/-- Equivalence $E^{(5)}_1 < E^{(6)}_1 \iff g(n, \mu_1, l) < \mu_0$ for $n \ge 2$,
$\mu_0, \mu_1 > 0$, and $l \ge 1$. -/
theorem efficiencyPhi5_1_lt_efficiencyPhi6_1_iff {n : ℕ} {μ₀ μ₁ l : ℝ}
    (hn : 2 ≤ n) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hl : 1 ≤ l) :
    efficiencyPhi5_1 μ₀ μ₁ l n < efficiencyPhi6_1 μ₀ μ₁ l n ↔
      boundaryG n μ₁ l < μ₀ := by
  have hC6 : 0 < costPhi6_1 μ₀ μ₁ l n := costPhi6_1_pos hn hμ₀ hμ₁ hl
  have hC5 : 0 < costPhi5_1 μ₀ μ₁ l n := costPhi5_1_pos hn hμ₀ hμ₁ hl
  rw [efficiencyPhi5_1_def, efficiencyPhi6_1_def,
    ← one_lt_efficiencyRatio_iff_lt_ostrowskiEfficiency (by norm_num) (by norm_num) hC6 hC5,
    efficiencyRatio_phi6_1_phi5_1_gt_one_iff hn hμ₀ hμ₁ hl]

/-- Negativity of the boundary function $g(n, \mu_1, l) < 0$ for all $n \ge 21$, $\mu_1 > 0$,
and $l \ge 1$. -/
theorem boundaryG_neg_of_ge_21 {n : ℕ} {μ₁ l : ℝ}
    (hn : 21 ≤ n) (hμ₁ : 0 < μ₁) (hl : 1 ≤ l) :
    boundaryG n μ₁ l < 0 := by
  have hn21 : (21 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hdiff : Real.log 5 - Real.log 6 < 0 := sub_neg.mpr log_five_lt_log_six
  have hden : 0 < 4 * (Real.log 6 - Real.log 5) := by linarith
  have h109 := ten_mul_log_five_lt_nine_mul_log_six
  have hlinear : (n + 9) * Real.log 5 < (n + 6) * Real.log 6 := by
    have h9 : 9 * ((n + 9) * Real.log 5) < 9 * ((n + 6) * Real.log 6) := by
      have ha : 9 * ((n + 9) * Real.log 5) ≤ (10 * n + 60) * Real.log 5 := by nlinarith
      have hb : (10 * n + 60) * Real.log 5 < (n + 6) * (9 * Real.log 6) := by nlinarith
      linarith
    linarith
  have hnum_eq :
      4 * n * (Real.log 5 - Real.log 6) * μ₁ + 2 * n ^ 2 * (Real.log 5 - Real.log 6) +
        3 * n * (5 * Real.log 5 - 3 * Real.log 6) + 3 * (Real.log 6 - Real.log 5) +
        3 * n * (Real.log 5 - Real.log 6) * l + 3 * (Real.log 5 - Real.log 6) * l =
      4 * n * (Real.log 5 - Real.log 6) * μ₁ +
        3 * (n + 1) * (Real.log 5 - Real.log 6) * (l - 1) +
        2 * n * ((n + 9) * Real.log 5 - (n + 6) * Real.log 6) := by
    ring
  have ht1 : 4 * (n : ℝ) * (Real.log 5 - Real.log 6) * μ₁ < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hdiff) hμ₁
  have ht2 : 3 * ((n : ℝ) + 1) * (Real.log 5 - Real.log 6) * (l - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff.le)
      (sub_nonneg.mpr hl)
  have ht3 : 2 * (n : ℝ) * ((n + 9) * Real.log 5 - (n + 6) * Real.log 6) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlinear)
  unfold boundaryG
  rw [hnum_eq]
  exact div_neg_of_neg_of_pos (by linarith) hden

/-- For all system dimensions $n \ge 21$ and parameters $\mu_0, \mu_1 > 0$, $l \ge 1$, the
sixth-order index $E^{(6)}_1$ strictly exceeds $E^{(5)}_1$. -/
theorem affirmation_phi6_1_more_efficient_phi5_1 {n : ℕ} {μ₀ μ₁ l : ℝ}
    (hn : 21 ≤ n) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hl : 1 ≤ l) :
    efficiencyPhi5_1 μ₀ μ₁ l n < efficiencyPhi6_1 μ₀ μ₁ l n := by
  rw [efficiencyPhi5_1_lt_efficiencyPhi6_1_iff (by omega) hμ₀ hμ₁ hl]
  exact (boundaryG_neg_of_ge_21 hn hμ₁ hl).trans hμ₀

/-- For all $n \ge 21$ and $\mu_0, \mu_1 > 0$, $l \ge 1$, the efficiency ratio satisfies
$R^{6,5}_{1,1} > 1$. -/
theorem affirmation_efficiencyRatio_phi6_1_phi5_1_gt_one {n : ℕ} {μ₀ μ₁ l : ℝ}
    (hn : 21 ≤ n) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hl : 1 ≤ l) :
    1 < efficiencyRatio 6 5 (costPhi6_1 μ₀ μ₁ l n) (costPhi5_1 μ₀ μ₁ l n) := by
  rw [efficiencyRatio_phi6_1_phi5_1_gt_one_iff (by omega) hμ₀ hμ₁ hl]
  exact (boundaryG_neg_of_ge_21 hn hμ₁ hl).trans hμ₀

/-- Sharpness of the threshold $n = 21$: at $n = 20$, there exist $\mu_0, \mu_1 > 0$ and
$l \ge 1$ such that $E^{(6)}_1 < E^{(5)}_1$. -/
theorem exists_efficiencyPhi6_1_lt_efficiencyPhi5_1_at_20 :
    ∃ μ₀ > 0, ∃ μ₁ > 0, ∃ l ≥ 1,
      efficiencyPhi6_1 μ₀ μ₁ l 20 < efficiencyPhi5_1 μ₀ μ₁ l 20 := by
  have hlog : 0 < Real.log 6 - Real.log 5 := sub_pos.mpr log_five_lt_log_six
  have h2629 : 0 < 29 * Real.log 5 - 26 * Real.log 6 :=
    sub_pos.mpr twenty_six_mul_log_six_lt_twenty_nine_mul_log_five
  let μ₁ : ℝ := (29 * Real.log 5 - 26 * Real.log 6) / (4 * (Real.log 6 - Real.log 5))
  have hμ₁ : 0 < μ₁ := by positivity
  have hg20 : boundaryG 20 μ₁ 1 =
      5 * (29 * Real.log 5 - 26 * Real.log 6) / (Real.log 6 - Real.log 5) := by
    unfold boundaryG
    dsimp only [μ₁]
    push_cast
    field_simp [hlog.ne']
    ring
  have hg20_pos : 0 < boundaryG 20 μ₁ 1 := by
    rw [hg20]
    positivity
  let μ₀ : ℝ := boundaryG 20 μ₁ 1 / 2
  have hμ₀ : 0 < μ₀ := by positivity
  have hμ₀_lt : μ₀ < boundaryG 20 μ₁ 1 := by
    dsimp only [μ₀]
    linarith
  refine ⟨μ₀, hμ₀, μ₁, hμ₁, 1, le_rfl, ?_⟩
  have hC6 : 0 < costPhi6_1 μ₀ μ₁ 1 20 := costPhi6_1_pos (by omega) hμ₀ hμ₁ le_rfl
  have hC5 : 0 < costPhi5_1 μ₀ μ₁ 1 20 := costPhi5_1_pos (by omega) hμ₀ hμ₁ le_rfl
  rw [efficiencyPhi6_1_def, efficiencyPhi5_1_def,
    ← efficiencyRatio_lt_one_iff_ostrowskiEfficiency_lt (by norm_num) (by norm_num) hC6 hC5,
    efficiencyRatio_phi6_1_phi5_1_lt_one_iff (by omega) hμ₀ hμ₁ le_rfl]
  exact hμ₀_lt

/-! ### 4. Same-Order Comparison Between $\Phi^{(6)}_1$ and $\Phi^{(6)}_2$ -/

/-- Auxiliary polynomial $f(n, l) = 2n^2 + 9n + 3l(n + 1) - 17$ governing the cost difference
between $\Phi^{(6)}_1$ and $\Phi^{(6)}_2$. -/
def boundaryF (n : ℕ) (l : ℝ) : ℝ :=
  2 * n ^ 2 + 9 * n + 3 * l * (n + 1) - 17

/-- Unfolding lemma for `boundaryF`. -/
theorem boundaryF_def (n : ℕ) (l : ℝ) :
    boundaryF n l = 2 * n ^ 2 + 9 * n + 3 * l * (n + 1) - 17 :=
  rfl

/-- Exact cost difference $C^{(6)}_1 - C^{(6)}_2 = \frac{n}{6} f(n, l)$. -/
theorem costPhi6_1_sub_costPhi6_2 (μ₀ μ₁ l : ℝ) (n : ℕ) :
    costPhi6_1 μ₀ μ₁ l n - costPhi6_2 μ₀ μ₁ l n = (n : ℝ) / 6 * boundaryF n l := by
  unfold costPhi6_1 costPhi6_2 opsPhi6_1 boundaryF
  ring

/-- Lower bound $f(n, l) \ge 18$ for all $n \ge 2$ and $l \ge 1$. -/
theorem boundaryF_ge_18 {n : ℕ} {l : ℝ} (hn : 2 ≤ n) (hl : 1 ≤ l) :
    18 ≤ boundaryF n l := by
  have hn' : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  unfold boundaryF
  nlinarith

/-- Strict cost ordering $C^{(6)}_2 < C^{(6)}_1$ for all $n \ge 2$ and $l \ge 1$. -/
theorem costPhi6_2_lt_costPhi6_1 {n : ℕ} {μ₀ μ₁ l : ℝ} (hn : 2 ≤ n) (hl : 1 ≤ l) :
    costPhi6_2 μ₀ μ₁ l n < costPhi6_1 μ₀ μ₁ l n := by
  rw [← sub_pos, costPhi6_1_sub_costPhi6_2]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hf : 18 ≤ boundaryF n l := boundaryF_ge_18 hn hl
  positivity

/-- Strict same-order efficiency ordering $E^{(6)}_1 < E^{(6)}_2$ for all $n \ge 2$,
$\mu_0, \mu_1 > 0$, and $l \ge 1$. -/
theorem efficiencyPhi6_1_lt_efficiencyPhi6_2 {n : ℕ} {μ₀ μ₁ l : ℝ}
    (hn : 2 ≤ n) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hl : 1 ≤ l) :
    efficiencyPhi6_1 μ₀ μ₁ l n < efficiencyPhi6_2 μ₀ μ₁ l n := by
  rw [efficiencyPhi6_1_def, efficiencyPhi6_2_def]
  exact ostrowskiEfficiency_lt_ostrowskiEfficiency_of_lt_cost
    (by norm_num) (costPhi6_2_pos hn hμ₀ hμ₁ hl) (costPhi6_2_lt_costPhi6_1 hn hl)

/-- Same-order efficiency ratio inequality $R^{6,6}_{1,2} < 1$ for all $n \ge 2$,
$\mu_0, \mu_1 > 0$, and $l \ge 1$. -/
theorem efficiencyRatio_phi6_1_phi6_2_lt_one {n : ℕ} {μ₀ μ₁ l : ℝ}
    (hn : 2 ≤ n) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hl : 1 ≤ l) :
    efficiencyRatio 6 6 (costPhi6_1 μ₀ μ₁ l n) (costPhi6_2 μ₀ μ₁ l n) < 1 := by
  have hC6_1 : 0 < costPhi6_1 μ₀ μ₁ l n := costPhi6_1_pos hn hμ₀ hμ₁ hl
  have hC6_2 : 0 < costPhi6_2 μ₀ μ₁ l n := costPhi6_2_pos hn hμ₀ hμ₁ hl
  rw [efficiencyRatio_lt_one_iff_ostrowskiEfficiency_lt (by norm_num) (by norm_num) hC6_1 hC6_2]
  exact efficiencyPhi6_1_lt_efficiencyPhi6_2 hn hμ₀ hμ₁ hl

/-! ### 5. Generic Multivariate Order-5 Comparison -/

/-- Exact cost excess $C^{(6)}_1 - C^{(5)}_1 = 3n^2$ resulting from one additional matrix
inversion and three additional matrix-vector products per iteration. -/
theorem costPhi6_1_sub_costPhi5_1 (μ₀ μ₁ l : ℝ) (n : ℕ) :
    costPhi6_1 μ₀ μ₁ l n - costPhi5_1 μ₀ μ₁ l n = 3 * (n : ℝ) ^ 2 := by
  unfold costPhi6_1 costPhi5_1 opsPhi6_1
  ring

/-- Strict cost ordering $C^{(5)}_1 < C^{(6)}_1$ for all $n \ge 2$. -/
theorem costPhi5_1_lt_costPhi6_1 {n : ℕ} {μ₀ μ₁ l : ℝ} (hn : 2 ≤ n) :
    costPhi5_1 μ₀ μ₁ l n < costPhi6_1 μ₀ μ₁ l n := by
  rw [← sub_pos, costPhi6_1_sub_costPhi5_1]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  positivity

/-- When both $\Phi^{(6)}_1$ and $\Phi^{(5)}_1$ are evaluated at their generic multivariate
convergence order $5$ for $n \ge 2$, $\Phi^{(5)}_1$ has strictly higher Ostrowski efficiency
index for all $\mu_0, \mu_1 > 0$ and $l \ge 1$. -/
theorem orderFive_efficiencyPhi6_1_lt_efficiencyPhi5_1 {n : ℕ} {μ₀ μ₁ l : ℝ}
    (hn : 2 ≤ n) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hl : 1 ≤ l) :
    ostrowskiEfficiency 5 (costPhi6_1 μ₀ μ₁ l n) <
      ostrowskiEfficiency 5 (costPhi5_1 μ₀ μ₁ l n) :=
  ostrowskiEfficiency_lt_ostrowskiEfficiency_of_lt_cost
    (by norm_num) (costPhi5_1_pos hn hμ₀ hμ₁ hl) (costPhi5_1_lt_costPhi6_1 hn)

/-- Corresponding order-5 Ostrowski efficiency ratio $R^{5,5} < 1$ for all $n \ge 2$,
$\mu_0, \mu_1 > 0$, and $l \ge 1$. -/
theorem orderFive_efficiencyRatio_phi6_1_phi5_1_lt_one {n : ℕ} {μ₀ μ₁ l : ℝ}
    (hn : 2 ≤ n) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hl : 1 ≤ l) :
    efficiencyRatio 5 5 (costPhi6_1 μ₀ μ₁ l n) (costPhi5_1 μ₀ μ₁ l n) < 1 := by
  have hC6 : 0 < costPhi6_1 μ₀ μ₁ l n := costPhi6_1_pos hn hμ₀ hμ₁ hl
  have hC5 : 0 < costPhi5_1 μ₀ μ₁ l n := costPhi5_1_pos hn hμ₀ hμ₁ hl
  rw [efficiencyRatio_lt_one_iff_ostrowskiEfficiency_lt (by norm_num) (by norm_num) hC6 hC5]
  exact orderFive_efficiencyPhi6_1_lt_efficiencyPhi5_1 hn hμ₀ hμ₁ hl

end

end Papers.arxiv_2601_15323
