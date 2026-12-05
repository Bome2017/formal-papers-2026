module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Mayr, Amira Meddah, Irene Tubikanec,
   "Stochastic compliance/evasion dynamics in tax models: a piecewise deterministic Markov
   process approach", arXiv:2605.23919 (v1), https://arxiv.org/abs/2605.23919. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Tax Evasion Kinetic ODE Model

This module formalizes Section 2 of Mayr, Meddah, and Tubikanec
(`arXiv:2605.23919v1`), recalling the deterministic kinetic tax evasion model of Bertotti and
Modanese:

- `TaxState`, `taxSimplex`, `convex_taxSimplex`, `totalPopulation`, `globalIncome`,
  `sectorPopulation`: population state space $\mathcal{X} \subset \mathbb{R}^{n \times m}$ and
  conserved observables.
- `canonicalPaymentProb`, `canonicalPaymentProb_interior`: canonical class-dependent payment
  probabilities $p_{h,l}$ and all boundary, self-class, and interior formulas (`\eqref{paym_prob}`,
  Table 1 `\label{tab:paymentProbs}`).
- `TaxEconomy`, `effectiveTaxRate`, `exchangeCoeff`, `exchangeCoeff_nonneg`,
  `exchangeCoeff_le_one`, `redistributionTerm`, `taxVectorField`:
  effective tax rates $\theta_{j,\alpha} = \theta^{\mathrm{ev}}(\alpha)\tau_j$, direct-exchange
  transition coefficients $C^{(j,\alpha)}_{(h,\beta);(l,\vartheta)}$ summing to $1$ (and lying in
  $[0, 1]$ when $S \le \min_j (r_{j+1} - r_j)$), redistribution terms
  $T^{(j,\alpha)}_{(h,\beta);(l,\vartheta)}(x)$ summing to $0$, and the right-hand side vector
  field of the $n \times m$-dimensional ODE system.
- `sum_taxVectorField_eq_zero`, `sectorPopulation_taxVectorField_eq_zero`,
  `globalIncome_taxVectorField_eq_zero`: algebraic conservation of total population mass,
  evasion-sector population shares, and global income by the ODE vector field.

## Source correspondence

* `main.tex` (`arXiv:2605.23919v1`):
  * Section 2:
    * `\eqref{State_space}`: `TaxState`, `taxSimplex`, `convex_taxSimplex`,
      `mem_taxSimplex_iff`, `totalPopulation`, `globalIncome`, `sectorPopulation`.
    * `\eqref{paym_prob}` and Table 1: `canonicalPaymentProb`,
      `canonicalPaymentProb_zero_left`, `canonicalPaymentProb_right_last`,
      `canonicalPaymentProb_diag`, `canonicalPaymentProb_to_poorest`,
      `canonicalPaymentProb_from_richest`, `canonicalPaymentProb_interior`.
    * `\eqref{frac-pay}`: `TaxEconomy`, `effectiveTaxRate`.
    * `\eqref{population_eq}` and `\eqref{eq:T-redistribution}`: `downwardRate`, `upwardRate`,
      `exchangeCoeff`, `sum_exchangeCoeff_eq_one`, `exchangeCoeff_nonneg`,
      `exchangeCoeff_le_one`, `redistributionTerm`, `sum_redistributionTerm_eq_zero`,
      `taxVectorField`, `sum_taxVectorField_eq_zero`, `globalIncome_taxVectorField_eq_zero`.
  * Section 4 introduction (`main.tex:468`): `sectorPopulation_taxVectorField_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_23919

open Finset

/-- Population fraction state $x = (x_j^\alpha)_{j=1,\dots,n;\,\alpha=1,\dots,m}$ across
$n$ income classes and $m$ evasion sectors. -/
abbrev TaxState (n m : ℕ) := Fin n × Fin m → ℝ

/-- Simplex state space
$\mathcal{X} = \{x \in \mathbb{R}^{n \times m} \mid x_j^\alpha \ge 0,\
\sum_{j,\alpha} x_j^\alpha = 1\}$, defined as the image of
`Convexity.StdSimplex ℝ (Fin n × Fin m)`. -/
def taxSimplex (n m : ℕ) : Set (TaxState n m) :=
  Set.range (fun t : Convexity.StdSimplex ℝ (Fin n × Fin m) ↦ (t.weights : TaxState n m))

theorem taxSimplex_def (n m : ℕ) :
    taxSimplex n m =
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin n × Fin m) ↦ (t.weights : TaxState n m)) := by
  unfold taxSimplex
  rfl

@[simp, grind =]
theorem mem_taxSimplex_iff {n m : ℕ} {x : TaxState n m} :
    x ∈ taxSimplex n m ↔
      (∀ (j : Fin n) (α : Fin m), 0 ≤ x (j, α)) ∧
        ∑ j : Fin n, ∑ α : Fin m, x (j, α) = 1 := by
  unfold taxSimplex
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Prod.forall,
    Fintype.sum_prod_type]

/-- Convexity of the simplex state space `taxSimplex n m` in $\mathbb{R}^{n \times m}$. -/
theorem convex_taxSimplex {n m : ℕ} : Convex ℝ (taxSimplex n m) := by
  intro x hx y hy a b ha hb hab
  rw [mem_taxSimplex_iff] at hx hy ⊢
  refine ⟨fun j α ↦ add_nonneg (mul_nonneg ha (hx.1 j α)) (mul_nonneg hb (hy.1 j α)), ?_⟩
  simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hx.2, hy.2, mul_one, mul_one, hab]

/-- Total population fraction $\sum_{j=1}^n \sum_{\alpha=1}^m x_j^\alpha$. -/
def totalPopulation {n m : ℕ} (x : TaxState n m) : ℝ :=
  ∑ j : Fin n, ∑ α : Fin m, x (j, α)

theorem totalPopulation_def {n m : ℕ} (x : TaxState n m) :
    totalPopulation x = ∑ j : Fin n, ∑ α : Fin m, x (j, α) := by
  unfold totalPopulation
  rfl

/-- Every state in `taxSimplex n m` has total population equal to $1$. -/
theorem totalPopulation_eq_one_of_mem {n m : ℕ} {x : TaxState n m} (hx : x ∈ taxSimplex n m) :
    totalPopulation x = 1 :=
  (mem_taxSimplex_iff.mp hx).2

/-- Every entry of a state in `taxSimplex n m` is non-negative. -/
theorem nonneg_of_mem_taxSimplex {n m : ℕ} {x : TaxState n m} (hx : x ∈ taxSimplex n m)
    (j : Fin n) (α : Fin m) :
    0 ≤ x (j, α) :=
  (mem_taxSimplex_iff.mp hx).1 j α

/-- Global (average) population income $\mu(x) = \sum_{j=1}^n r_j \sum_{\alpha=1}^m x_j^\alpha$. -/
def globalIncome {n m : ℕ} (r : Fin n → ℝ) (x : TaxState n m) : ℝ :=
  ∑ j : Fin n, r j * ∑ α : Fin m, x (j, α)

theorem globalIncome_def {n m : ℕ} (r : Fin n → ℝ) (x : TaxState n m) :
    globalIncome r x = ∑ j : Fin n, r j * ∑ α : Fin m, x (j, α) := by
  unfold globalIncome
  rfl

/-- Total population fraction $\sum_{j=1}^n x_j^\alpha$ belonging to evasion sector $\alpha$. -/
def sectorPopulation {n m : ℕ} (α : Fin m) (x : TaxState n m) : ℝ :=
  ∑ j : Fin n, x (j, α)

theorem sectorPopulation_def {n m : ℕ} (α : Fin m) (x : TaxState n m) :
    sectorPopulation α x = ∑ j : Fin n, x (j, α) := by
  unfold sectorPopulation
  rfl

/-- Canonical class-dependent payment probability $p_{h,l}$ combining
$\min\{r_h, r_l\} / (4 r_n)$ for distinct interior classes with $\min\{r_h, r_l\} / (2 r_n)$ on
the diagonal, to the poorest class, or from the richest class, and $0$ when the poorest class pays
or the richest class receives. -/
noncomputable def canonicalPaymentProb {n : ℕ} (hn : 2 ≤ n) (r : Fin n → ℝ)
    (h l : Fin n) : ℝ :=
  let rn := r ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  if h.val = 0 ∨ l.val + 1 = n then 0
  else if h = l ∨ l.val = 0 ∨ h.val + 1 = n then min (r h) (r l) / (2 * rn)
  else min (r h) (r l) / (4 * rn)

/-- Non-negativity of `canonicalPaymentProb` when all class average incomes are positive. -/
theorem canonicalPaymentProb_nonneg {n : ℕ} (hn : 2 ≤ n) {r : Fin n → ℝ}
    (hr_pos : ∀ j, 0 < r j) (h l : Fin n) :
    0 ≤ canonicalPaymentProb hn r h l := by
  unfold canonicalPaymentProb
  dsimp only
  split_ifs
  · exact le_rfl
  · exact div_nonneg (le_min (hr_pos h).le (hr_pos l).le) (by linarith [hr_pos ⟨n - 1, by omega⟩])
  · exact div_nonneg (le_min (hr_pos h).le (hr_pos l).le) (by linarith [hr_pos ⟨n - 1, by omega⟩])

/-- Upper bound $p_{h,l} \le 1 / 2$ for `canonicalPaymentProb` under positive monotone class
incomes. -/
theorem canonicalPaymentProb_le_half {n : ℕ} (hn : 2 ≤ n) {r : Fin n → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r) (h l : Fin n) :
    canonicalPaymentProb hn r h l ≤ 1 / 2 := by
  unfold canonicalPaymentProb
  dsimp only
  set last : Fin n := ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  have hrn : 0 < r last := hr_pos last
  have hle_rn : min (r h) (r l) ≤ r last :=
    le_trans (min_le_left _ _) (hr_mono (Nat.le_pred_of_lt h.isLt))
  split_ifs
  · norm_num
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have hmin0 : 0 ≤ min (r h) (r l) := le_min (hr_pos h).le (hr_pos l).le
    linarith

/-- Upper bound $p_{h,l} \le 1$ for `canonicalPaymentProb` under positive monotone class incomes. -/
theorem canonicalPaymentProb_le_one {n : ℕ} (hn : 2 ≤ n) {r : Fin n → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r) (h l : Fin n) :
    canonicalPaymentProb hn r h l ≤ 1 := by
  linarith [canonicalPaymentProb_le_half hn hr_pos hr_mono h l]

/-- Pairwise exclusivity $p_{h,l} + p_{l,h} \le 1$ for `canonicalPaymentProb` under positive
monotone class incomes. -/
theorem canonicalPaymentProb_add_symm_le_one {n : ℕ} (hn : 2 ≤ n) {r : Fin n → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_mono : Monotone r) (h l : Fin n) :
    canonicalPaymentProb hn r h l + canonicalPaymentProb hn r l h ≤ 1 := by
  linarith [canonicalPaymentProb_le_half hn hr_pos hr_mono h l,
    canonicalPaymentProb_le_half hn hr_pos hr_mono l h]

/-- Individuals in the poorest income class never act as payers: $p_{1,l} = 0$. -/
theorem canonicalPaymentProb_zero_left {n : ℕ} (hn : 2 ≤ n) (r : Fin n → ℝ) (l : Fin n) :
    canonicalPaymentProb hn r ⟨0, by omega⟩ l = 0 := by
  unfold canonicalPaymentProb
  simp

/-- Individuals in the richest income class never act as recipients: $p_{h,n} = 0$. -/
theorem canonicalPaymentProb_right_last {n : ℕ} (hn : 2 ≤ n) (r : Fin n → ℝ) (h : Fin n) :
    canonicalPaymentProb hn r h ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 0 := by
  unfold canonicalPaymentProb
  dsimp only
  have hlast : (⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ : Fin n).val + 1 = n := by
    simp; omega
  simp [hlast]

/-- Self-class interaction payment probability $p_{j,j} = r_j / (2 r_n)$ for interior classes
$0 < j < n - 1$. -/
theorem canonicalPaymentProb_diag {n : ℕ} (hn : 2 ≤ n) (r : Fin n → ℝ) (j : Fin n)
    (hj0 : 0 < j.val) (hjn : j.val + 1 < n) :
    canonicalPaymentProb hn r j j =
      r j / (2 * r ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩) := by
  unfold canonicalPaymentProb
  dsimp only
  have h1 : ¬(j.val = 0 ∨ j.val + 1 = n) := by omega
  simp [h1]

/-- Payment probability to the poorest class $p_{h,1} = r_1 / (2 r_n)$ for $h > 0$ under monotone
class incomes. -/
theorem canonicalPaymentProb_to_poorest {n : ℕ} (hn : 2 ≤ n) {r : Fin n → ℝ}
    (hr_mono : Monotone r) (h : Fin n) (hh0 : 0 < h.val) :
    canonicalPaymentProb hn r h ⟨0, by omega⟩ =
      r ⟨0, by omega⟩ / (2 * r ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩) := by
  unfold canonicalPaymentProb
  dsimp only
  have h1 : ¬(h.val = 0 ∨ (0 : ℕ) + 1 = n) := by omega
  have hmin : min (r h) (r ⟨0, by omega⟩) = r ⟨0, by omega⟩ :=
    min_eq_right (hr_mono (Nat.zero_le _))
  simp [h1, hmin]

/-- Payment probability from the richest class $p_{n,l} = r_l / (2 r_n)$ for $l < n - 1$ under
monotone class incomes. -/
theorem canonicalPaymentProb_from_richest {n : ℕ} (hn : 2 ≤ n) {r : Fin n → ℝ}
    (hr_mono : Monotone r) (l : Fin n) (hln : l.val + 1 < n) :
    canonicalPaymentProb hn r ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ l =
      r l / (2 * r ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩) := by
  unfold canonicalPaymentProb
  dsimp only
  have hlast : (⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ : Fin n).val + 1 = n := by
    simp; omega
  have h1 : ¬((n - 1 : ℕ) = 0 ∨ l.val + 1 = n) := by omega
  have hmin : min (r ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩) (r l) = r l :=
    min_eq_right (hr_mono (Nat.le_pred_of_lt l.isLt))
  simp [hlast, h1, hmin]

/-- Interior payment probability $p_{h,l} = \min\{r_h, r_l\} / (4 r_n)$ for distinct interior
classes $0 < h < n - 1$ and $0 < l < n - 1$. -/
theorem canonicalPaymentProb_interior {n : ℕ} (hn : 2 ≤ n) (r : Fin n → ℝ) (h l : Fin n)
    (hh0 : 0 < h.val) (hhn : h.val + 1 < n) (hl0 : 0 < l.val) (hln : l.val + 1 < n)
    (hne : h ≠ l) :
    canonicalPaymentProb hn r h l =
      min (r h) (r l) / (4 * r ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩) := by
  unfold canonicalPaymentProb
  dsimp only
  have h1 : ¬(h.val = 0 ∨ l.val + 1 = n) := by omega
  have h2 : ¬(h = l ∨ l.val = 0 ∨ h.val + 1 = n) := by
    rintro (rfl | hl | hh)
    · exact hne rfl
    · omega
    · omega
  simp [h1, h2]

/-- Economic and kinetic parameters of the $n \times m$-dimensional Bertotti–Modanese tax
evasion model with class incomes $0 < r_1 < \dots < r_n$, statutory tax rates $\tau_j \in [0, 1]$,
sector compliance factors $\theta^{\mathrm{ev}}(\alpha) \in [0, 1]$, payment probabilities
$p_{h,l}$, and transaction size $S > 0$. -/
@[ext]
structure TaxEconomy (n m : ℕ) where
  /-- At least two income classes ($n \ge 2$). -/
  hn : 2 ≤ n
  /-- At least two evasion sectors ($m \ge 2$). -/
  hm : 2 ≤ m
  /-- Average incomes $0 < r_1 < \dots < r_n$. -/
  r : Fin n → ℝ
  /-- Positivity of class average incomes. -/
  r_pos : ∀ j : Fin n, 0 < r j
  /-- Strict monotonicity of class average incomes. -/
  r_strictMono : StrictMono r
  /-- Statutory tax rates $\tau_j \in [0, 1]$. -/
  τ : Fin n → ℝ
  /-- Non-negativity of statutory tax rates. -/
  τ_nonneg : ∀ j : Fin n, 0 ≤ τ j
  /-- Upper bound $\tau_j \le 1$. -/
  τ_le_one : ∀ j : Fin n, τ j ≤ 1
  /-- Sector compliance parameters $\theta^{\mathrm{ev}}(\alpha) \in [0, 1]$. -/
  θEv : Fin m → ℝ
  /-- Non-negativity of compliance parameters. -/
  θEv_nonneg : ∀ α : Fin m, 0 ≤ θEv α
  /-- Upper bound $\theta^{\mathrm{ev}}(\alpha) \le 1$. -/
  θEv_le_one : ∀ α : Fin m, θEv α ≤ 1
  /-- Pairwise payment probabilities $p_{h,l}$. -/
  p : Fin n → Fin n → ℝ
  /-- Non-negativity of payment probabilities. -/
  p_nonneg : ∀ h l : Fin n, 0 ≤ p h l
  /-- Upper bound $p_{h,l} \le 1$. -/
  p_le_one : ∀ h l : Fin n, p h l ≤ 1
  /-- Pairwise payment exclusivity $p_{h,l} + p_{l,h} \le 1$. -/
  p_add_symm_le_one : ∀ h l : Fin n, p h l + p l h ≤ 1
  /-- Poorest class never acts as payer ($p_{1,l} = 0$). -/
  p_zero_left : ∀ l : Fin n, p ⟨0, by omega⟩ l = 0
  /-- Richest class never acts as recipient ($p_{h,n} = 0$). -/
  p_right_last : ∀ h : Fin n, p h ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 0
  /-- Monetary transaction amount $S > 0$. -/
  S : ℝ
  /-- Positivity of the transaction amount. -/
  S_pos : 0 < S

/-- Effective tax rate $\theta_{j,\alpha} = \theta^{\mathrm{ev}}(\alpha)\tau_j$ paid by individuals
in income class $j$ and evasion sector $\alpha$. -/
def effectiveTaxRate {n m : ℕ} (params : TaxEconomy n m) (j : Fin n) (α : Fin m) : ℝ :=
  params.θEv α * params.τ j

theorem effectiveTaxRate_def {n m : ℕ} (params : TaxEconomy n m) (j : Fin n) (α : Fin m) :
    effectiveTaxRate params j α = params.θEv α * params.τ j := by
  unfold effectiveTaxRate; rfl

/-- Non-negativity of the effective tax rate $\theta_{j,\alpha} \ge 0$. -/
theorem effectiveTaxRate_nonneg {n m : ℕ} (params : TaxEconomy n m)
    (j : Fin n) (α : Fin m) :
    0 ≤ effectiveTaxRate params j α :=
  mul_nonneg (params.θEv_nonneg α) (params.τ_nonneg j)

/-- Upper bound $\theta_{j,\alpha} \le 1$ on the effective tax rate. -/
theorem effectiveTaxRate_le_one {n m : ℕ} (params : TaxEconomy n m)
    (j : Fin n) (α : Fin m) :
    effectiveTaxRate params j α ≤ 1 := by
  calc
    params.θEv α * params.τ j ≤ 1 * params.τ j :=
      mul_le_mul_of_nonneg_right (params.θEv_le_one α) (params.τ_nonneg j)
    _ ≤ 1 := by linarith [params.τ_le_one j]

/-- Downward class-transition rate $p_{h,l}\frac{S(1-\theta_{l,\vartheta})}{r_h - r_{h-1}}$
for $h > 0$. -/
noncomputable def downwardRate {n m : ℕ} (params : TaxEconomy n m)
    (h l : Fin n) (ϑ : Fin m) : ℝ :=
  if hh : 0 < h.val then
    params.p h l * (params.S * (1 - effectiveTaxRate params l ϑ)) /
      (params.r h - params.r ⟨h.val - 1, by omega⟩)
  else 0

/-- Upward class-transition rate $p_{l,h}\frac{S(1-\theta_{h,\beta})}{r_{h+1} - r_h}$
for $h + 1 < n$. -/
noncomputable def upwardRate {n m : ℕ} (params : TaxEconomy n m)
    (h : Fin n) (β : Fin m) (l : Fin n) : ℝ :=
  if hh : h.val + 1 < n then
    params.p l h * (params.S * (1 - effectiveTaxRate params h β)) /
      (params.r ⟨h.val + 1, hh⟩ - params.r h)
  else 0

/-- Non-negativity of the downward class-transition rate. -/
theorem downwardRate_nonneg {n m : ℕ} (params : TaxEconomy n m)
    (h l : Fin n) (ϑ : Fin m) :
    0 ≤ downwardRate params h l ϑ := by
  unfold downwardRate
  split_ifs with hh
  · have hnum : 0 ≤ params.p h l * (params.S * (1 - effectiveTaxRate params l ϑ)) :=
      mul_nonneg (params.p_nonneg h l)
        (mul_nonneg params.S_pos.le (sub_nonneg.mpr (effectiveTaxRate_le_one params l ϑ)))
    have hden : 0 < params.r h - params.r ⟨h.val - 1, by omega⟩ :=
      sub_pos.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega)))
    exact div_nonneg hnum hden.le
  · exact le_rfl

/-- Non-negativity of the upward class-transition rate. -/
theorem upwardRate_nonneg {n m : ℕ} (params : TaxEconomy n m)
    (h : Fin n) (β : Fin m) (l : Fin n) :
    0 ≤ upwardRate params h β l := by
  unfold upwardRate
  split_ifs with hh
  · have hnum : 0 ≤ params.p l h * (params.S * (1 - effectiveTaxRate params h β)) :=
      mul_nonneg (params.p_nonneg l h)
        (mul_nonneg params.S_pos.le (sub_nonneg.mpr (effectiveTaxRate_le_one params h β)))
    have hden : 0 < params.r ⟨h.val + 1, hh⟩ - params.r h :=
      sub_pos.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega)))
    exact div_nonneg hnum hden.le
  · exact le_rfl

/-- Direct-exchange transition coefficient $C^{(j,\alpha)}_{(h,\beta);(l,\vartheta)}$
describing the propensity for an $(h,\beta)$-agent to transition to $(j,\alpha)$ after an
interaction with an $(l,\vartheta)$-agent. -/
noncomputable def exchangeCoeff {n m : ℕ} (params : TaxEconomy n m)
    (j : Fin n) (α : Fin m) (h : Fin n) (β : Fin m) (l : Fin n) (ϑ : Fin m) : ℝ :=
  if α = β then
    (if j.val + 1 = h.val then downwardRate params h l ϑ else 0) +
    (if j.val = h.val + 1 then upwardRate params h β l else 0) +
    (if j = h then 1 - upwardRate params h β l - downwardRate params h l ϑ else 0)
  else 0

theorem exchangeCoeff_def {n m : ℕ} (params : TaxEconomy n m)
    (j : Fin n) (α : Fin m) (h : Fin n) (β : Fin m) (l : Fin n) (ϑ : Fin m) :
    exchangeCoeff params j α h β l ϑ =
      if α = β then
        (if j.val + 1 = h.val then downwardRate params h l ϑ else 0) +
        (if j.val = h.val + 1 then upwardRate params h β l else 0) +
        (if j = h then 1 - upwardRate params h β l - downwardRate params h l ϑ else 0)
      else 0 := by
  unfold exchangeCoeff
  rfl

private lemma sum_ite_pred_fn {n : ℕ} (h : Fin n) (f : Fin n → ℝ) :
    (∑ j : Fin n, if j.val + 1 = h.val then f j else 0) =
      if hh : 0 < h.val then f ⟨h.val - 1, by omega⟩ else 0 := by
  by_cases hh : 0 < h.val
  · simp only [hh, ↓reduceDIte]
    have h1 : (∑ j : Fin n, if j = ⟨h.val - 1, by omega⟩ then f j else 0) =
        f ⟨h.val - 1, by omega⟩ := by simp
    convert h1 using 2 with j
    simp only [Fin.ext_iff]
    have hiff : j.val + 1 = h.val ↔ j.val = h.val - 1 := ⟨fun a ↦ by omega, fun a ↦ by omega⟩
    simp only [hiff]
  · simp only [hh, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have : j.val + 1 ≠ h.val := by have := h.isLt; omega
    simp [this]

private lemma sum_ite_succ_fn {n : ℕ} (h : Fin n) (f : Fin n → ℝ) :
    (∑ j : Fin n, if j.val = h.val + 1 then f j else 0) =
      if hh : h.val + 1 < n then f ⟨h.val + 1, hh⟩ else 0 := by
  by_cases hh : h.val + 1 < n
  · simp only [hh, ↓reduceDIte]
    have h1 : (∑ j : Fin n, if j = ⟨h.val + 1, hh⟩ then f j else 0) =
        f ⟨h.val + 1, hh⟩ := by simp
    convert h1 using 2 with j
    simp only [Fin.ext_iff]
  · simp only [hh, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have : j.val ≠ h.val + 1 := by omega
    simp [this]

private lemma sum_telescoping_fin {n : ℕ} (a : ℕ → ℝ) (ha0 : a 0 = 0) (han : a n = 0) :
    (∑ j : Fin n, (a j.val - a (j.val + 1))) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ a k - a (k + 1)), Finset.sum_range_sub' a n, ha0, han,
    sub_self]

/-- Normalization condition
$\sum_{j=1}^n \sum_{\alpha=1}^m C^{(j,\alpha)}_{(h,\beta);(l,\vartheta)} = 1$. -/
theorem sum_exchangeCoeff_eq_one {n m : ℕ} (params : TaxEconomy n m)
    (h : Fin n) (β : Fin m) (l : Fin n) (ϑ : Fin m) :
    ∑ j : Fin n, ∑ α : Fin m, exchangeCoeff params j α h β l ϑ = 1 := by
  have hα : ∀ j : Fin n, ∑ α : Fin m, exchangeCoeff params j α h β l ϑ =
      (if j.val + 1 = h.val then downwardRate params h l ϑ else 0) +
      (if j.val = h.val + 1 then upwardRate params h β l else 0) +
      (if j = h then 1 - upwardRate params h β l - downwardRate params h l ϑ else 0) := by
    intro j; simp [exchangeCoeff]
  simp_rw [hα, Finset.sum_add_distrib, sum_ite_pred_fn, sum_ite_succ_fn]
  have hself : (∑ j : Fin n,
      if j = h then 1 - upwardRate params h β l - downwardRate params h l ϑ else 0) =
      1 - upwardRate params h β l - downwardRate params h l ϑ := by simp
  rw [hself]
  have hdown : (if hh : 0 < h.val then downwardRate params h l ϑ else 0) =
      downwardRate params h l ϑ := by
    by_cases hh : 0 < h.val <;> simp [downwardRate, hh]
  have hup : (if hh : h.val + 1 < n then upwardRate params h β l else 0) =
      upwardRate params h β l := by
    by_cases hh : h.val + 1 < n <;> simp [upwardRate, hh]
  rw [hdown, hup]
  ring

/-- When the transaction amount $S$ does not exceed any adjacent class-income gap $r_{k+1} - r_k$,
every direct-exchange transition coefficient $C^{(j,\alpha)}_{(h,\beta);(l,\vartheta)}$ is
non-negative. -/
theorem exchangeCoeff_nonneg {n m : ℕ} (params : TaxEconomy n m)
    (hS : ∀ k : Fin n, ∀ hk : k.val + 1 < n, params.S ≤ params.r ⟨k.val + 1, hk⟩ - params.r k)
    (j : Fin n) (α : Fin m) (h : Fin n) (β : Fin m) (l : Fin n) (ϑ : Fin m) :
    0 ≤ exchangeCoeff params j α h β l ϑ := by
  rw [exchangeCoeff_def]
  by_cases hα : α = β
  · simp only [hα, ↓reduceIte]
    by_cases hjh : j = h
    · subst hjh
      have h1 : ¬(j.val + 1 = j.val) := by omega
      have h2 : ¬(j.val = j.val + 1) := by omega
      simp only [h1, h2, ↓reduceIte, zero_add]
      have hup_le : upwardRate params j β l ≤ params.p l j := by
        unfold upwardRate
        split_ifs with hh
        · have hden : 0 < params.r ⟨j.val + 1, hh⟩ - params.r j :=
            sub_pos.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega)))
          have h1mθ : 1 - effectiveTaxRate params j β ≤ 1 :=
            sub_le_self 1 (effectiveTaxRate_nonneg params j β)
          have hS_le : params.S * (1 - effectiveTaxRate params j β) ≤
              params.r ⟨j.val + 1, hh⟩ - params.r j :=
            (mul_le_of_le_one_right params.S_pos.le h1mθ).trans (hS j hh)
          rw [mul_div_assoc]
          exact mul_le_of_le_one_right (params.p_nonneg l j) ((div_le_one hden).mpr hS_le)
        · exact params.p_nonneg l j
      have hdown_le : downwardRate params j l ϑ ≤ params.p j l := by
        unfold downwardRate
        split_ifs with hh
        · let prev : Fin n := ⟨j.val - 1, by omega⟩
          have hprev : prev.val + 1 < n := by dsimp [prev]; omega
          have hnext_eq : (⟨prev.val + 1, hprev⟩ : Fin n) = j := by ext; dsimp [prev]; omega
          have hden : 0 < params.r j - params.r prev :=
            sub_pos.mpr (params.r_strictMono (show prev < j from Fin.mk_lt_mk.mpr (by omega)))
          have h1mθ : 1 - effectiveTaxRate params l ϑ ≤ 1 :=
            sub_le_self 1 (effectiveTaxRate_nonneg params l ϑ)
          have hgap : params.S ≤ params.r j - params.r prev := by
            have := hS prev hprev
            rwa [hnext_eq] at this
          have hS_le : params.S * (1 - effectiveTaxRate params l ϑ) ≤
              params.r j - params.r prev :=
            (mul_le_of_le_one_right params.S_pos.le h1mθ).trans hgap
          rw [mul_div_assoc]
          exact mul_le_of_le_one_right (params.p_nonneg j l) ((div_le_one hden).mpr hS_le)
        · exact params.p_nonneg j l
      linarith [params.p_add_symm_le_one l j]
    · simp only [hjh, ↓reduceIte, add_zero]
      have hd : 0 ≤ if j.val + 1 = h.val then downwardRate params h l ϑ else 0 := by
        split_ifs
        · exact downwardRate_nonneg params h l ϑ
        · exact le_rfl
      have hu : 0 ≤ if j.val = h.val + 1 then upwardRate params h β l else 0 := by
        split_ifs
        · exact upwardRate_nonneg params h β l
        · exact le_rfl
      linarith
  · simp [hα]

/-- When $S$ does not exceed any adjacent class-income gap $r_{k+1} - r_k$, every direct-exchange
transition coefficient satisfies $C^{(j,\alpha)}_{(h,\beta);(l,\vartheta)} \le 1$. -/
theorem exchangeCoeff_le_one {n m : ℕ} (params : TaxEconomy n m)
    (hS : ∀ k : Fin n, ∀ hk : k.val + 1 < n, params.S ≤ params.r ⟨k.val + 1, hk⟩ - params.r k)
    (j : Fin n) (α : Fin m) (h : Fin n) (β : Fin m) (l : Fin n) (ϑ : Fin m) :
    exchangeCoeff params j α h β l ϑ ≤ 1 := by
  have h1 : exchangeCoeff params j α h β l ϑ ≤
      ∑ α' : Fin m, exchangeCoeff params j α' h β l ϑ :=
    Finset.single_le_sum (fun α' _ ↦ exchangeCoeff_nonneg params hS j α' h β l ϑ)
      (Finset.mem_univ α)
  have h2 : (∑ α' : Fin m, exchangeCoeff params j α' h β l ϑ) ≤
      ∑ j' : Fin n, ∑ α' : Fin m, exchangeCoeff params j' α' h β l ϑ :=
    Finset.single_le_sum
      (fun j' _ ↦ Finset.sum_nonneg fun α' _ ↦ exchangeCoeff_nonneg params hS j' α' h β l ϑ)
      (Finset.mem_univ j)
  exact (h1.trans h2).trans_eq (sum_exchangeCoeff_eq_one params h β l ϑ)

/-- Taxation and redistribution variation $T^{(j,\alpha)}_{(h,\beta);(l,\vartheta)}(x)$ combining
per-capita uniform redistribution and the non-richest payer boundary correction. -/
noncomputable def redistributionTerm {n m : ℕ} (params : TaxEconomy n m)
    (j : Fin n) (α : Fin m) (h : Fin n) (β : Fin m) (l : Fin n) (ϑ : Fin m)
    (x : TaxState n m) : ℝ :=
  let tot := totalPopulation x
  let nonRich := ∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0
  let taxRev := params.p h l * params.S * effectiveTaxRate params l ϑ
  let unifFlow :=
    (if hj : 0 < j.val then
      x (⟨j.val - 1, by omega⟩, α) / (params.r j - params.r ⟨j.val - 1, by omega⟩)
    else 0) -
    (if hj : j.val + 1 < n then
      x (j, α) / (params.r ⟨j.val + 1, hj⟩ - params.r j)
    else 0)
  let bdryCorr :=
    (if hh : h.val = j.val + 1 ∧ α = β then
      1 / (params.r h - params.r j)
    else 0) -
    (if hh : h = j ∧ α = β ∧ 0 < j.val then
      1 / (params.r h - params.r ⟨j.val - 1, by omega⟩)
    else 0)
  (taxRev / tot) * unifFlow + taxRev * (nonRich / tot) * bdryCorr

theorem redistributionTerm_def {n m : ℕ} (params : TaxEconomy n m)
    (j : Fin n) (α : Fin m) (h : Fin n) (β : Fin m) (l : Fin n) (ϑ : Fin m)
    (x : TaxState n m) :
    redistributionTerm params j α h β l ϑ x =
      let tot := totalPopulation x
      let nonRich := ∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0
      let taxRev := params.p h l * params.S * effectiveTaxRate params l ϑ
      let unifFlow :=
        (if hj : 0 < j.val then
          x (⟨j.val - 1, by omega⟩, α) / (params.r j - params.r ⟨j.val - 1, by omega⟩)
        else 0) -
        (if hj : j.val + 1 < n then
          x (j, α) / (params.r ⟨j.val + 1, hj⟩ - params.r j)
        else 0)
      let bdryCorr :=
        (if hh : h.val = j.val + 1 ∧ α = β then
          1 / (params.r h - params.r j)
        else 0) -
        (if hh : h = j ∧ α = β ∧ 0 < j.val then
          1 / (params.r h - params.r ⟨j.val - 1, by omega⟩)
        else 0)
      (taxRev / tot) * unifFlow + taxRev * (nonRich / tot) * bdryCorr := by
  unfold redistributionTerm
  rfl

/-- Zero-sum conservation property
$\sum_{j=1}^n \sum_{\alpha=1}^m T^{(j,\alpha)}_{(h,\beta);(l,\vartheta)}(x) = 0$. -/
theorem sum_redistributionTerm_eq_zero {n m : ℕ} (params : TaxEconomy n m)
    (h : Fin n) (β : Fin m) (l : Fin n) (ϑ : Fin m) (x : TaxState n m) :
    ∑ j : Fin n, ∑ α : Fin m, redistributionTerm params j α h β l ϑ x = 0 := by
  unfold redistributionTerm
  dsimp only
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hunif : ∑ j : Fin n, ∑ α : Fin m,
      ((if hj : 0 < j.val then
          x (⟨j.val - 1, by omega⟩, α) / (params.r j - params.r ⟨j.val - 1, by omega⟩)
        else 0) -
       (if hj : j.val + 1 < n then
          x (j, α) / (params.r ⟨j.val + 1, hj⟩ - params.r j)
        else 0)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    let a : ℕ → ℝ := fun k ↦
      if hk : 0 < k ∧ k < n then
        x (⟨k - 1, by omega⟩, α) / (params.r ⟨k, hk.2⟩ - params.r ⟨k - 1, by omega⟩)
      else 0
    have ha0 : a 0 = 0 := by simp [a]
    have han : a n = 0 := by simp [a]
    have hterm : ∀ j : Fin n,
        ((if hj : 0 < j.val then
            x (⟨j.val - 1, by omega⟩, α) / (params.r j - params.r ⟨j.val - 1, by omega⟩)
          else 0) -
         (if hj : j.val + 1 < n then
            x (j, α) / (params.r ⟨j.val + 1, hj⟩ - params.r j)
          else 0)) = a j.val - a (j.val + 1) := by
      intro j
      congr 1
      · by_cases hj : 0 < j.val
        · have hk : 0 < j.val ∧ j.val < n := ⟨hj, j.isLt⟩
          simp [hj, a]
        · simp [hj, a]
      · by_cases hj : j.val + 1 < n
        · have hk : 0 < j.val + 1 ∧ j.val + 1 < n := ⟨by omega, hj⟩
          simp [hj, a]
        · simp [hj, a]
    simp_rw [hterm]
    exact sum_telescoping_fin a ha0 han
  have hbdry : ∑ j : Fin n, ∑ α : Fin m,
      ((if hh : h.val = j.val + 1 ∧ α = β then 1 / (params.r h - params.r j) else 0) -
       (if hh : h = j ∧ α = β ∧ 0 < j.val then
          1 / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0)) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    have h1 : (∑ j : Fin n, ∑ α : Fin m,
        if hh : h.val = j.val + 1 ∧ α = β then 1 / (params.r h - params.r j) else 0) =
        ∑ j : Fin n, if j.val + 1 = h.val then 1 / (params.r h - params.r j) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.val + 1 = h.val
      · have heq : h.val = j.val + 1 := hj.symm
        have hstep : (∑ α : Fin m,
            if hh : h.val = j.val + 1 ∧ α = β then 1 / (params.r h - params.r j) else 0) =
            ∑ α : Fin m, if α = β then 1 / (params.r h - params.r j) else 0 :=
          Finset.sum_congr rfl fun α _ ↦ by
            by_cases hα : α = β <;> simp [heq, hα]
        rw [hstep]
        simp [hj]
      · have hne : h.val ≠ j.val + 1 := Ne.symm hj
        simp [hj, hne]
    have h2 : (∑ j : Fin n, ∑ α : Fin m,
        if hh : h = j ∧ α = β ∧ 0 < j.val then
          1 / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0) =
        ∑ j : Fin n, if h = j ∧ 0 < j.val then
          1 / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : h = j ∧ 0 < j.val
      · have hstep : (∑ α : Fin m,
            if hh : h = j ∧ α = β ∧ 0 < j.val then
              1 / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0) =
            ∑ α : Fin m, if α = β then
              1 / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0 :=
          Finset.sum_congr rfl fun α _ ↦ by
            by_cases hα : α = β <;> simp [hj, hα]
        rw [hstep]
        simp [hj]
      · have hne : ∀ α : Fin m, ¬(h = j ∧ α = β ∧ 0 < j.val) :=
          fun α ⟨h1, _, h2⟩ ↦ hj ⟨h1, h2⟩
        simp [hj, hne]
    rw [h1, h2, sum_ite_pred_fn]
    have h2' : (∑ j : Fin n, if h = j ∧ 0 < j.val then
          1 / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0) =
        if hh : 0 < h.val then 1 / (params.r h - params.r ⟨h.val - 1, by omega⟩) else 0 := by
      by_cases hh : 0 < h.val
      · simp only [hh, ↓reduceDIte]
        have hs : (∑ j : Fin n, if j = h then
            1 / (params.r h - params.r ⟨h.val - 1, by omega⟩) else 0) =
            1 / (params.r h - params.r ⟨h.val - 1, by omega⟩) := by simp
        convert hs using 2 with j
        by_cases hj : j = h
        · subst hj; simp [hh]
        · have hv : h ≠ j := Ne.symm hj
          simp [hj, hv]
      · simp only [hh, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hv : ¬(h = j ∧ 0 < j.val) := by rintro ⟨rfl, hj⟩; exact hh hj
        simp [hv]
    rw [h2', sub_self]
  rw [hunif, hbdry]
  ring

/-- Right-hand side vector field $v_j^\alpha(x)$ of the $n \times m$-dimensional Bertotti–Modanese
tax evasion ODE. -/
noncomputable def taxVectorField {n m : ℕ} (params : TaxEconomy n m)
    (x : TaxState n m) : TaxState n m :=
  fun p ↦
    (∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
      (exchangeCoeff params p.1 p.2 h β l ϑ + redistributionTerm params p.1 p.2 h β l ϑ x) *
        x (h, β) * x (l, ϑ)) -
    x p * totalPopulation x

theorem taxVectorField_def {n m : ℕ} (params : TaxEconomy n m)
    (x : TaxState n m) (p : Fin n × Fin m) :
    taxVectorField params x p =
      (∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
        (exchangeCoeff params p.1 p.2 h β l ϑ + redistributionTerm params p.1 p.2 h β l ϑ x) *
          x (h, β) * x (l, ϑ)) -
      x p * totalPopulation x := by
  unfold taxVectorField
  rfl

/-- Total population mass has zero time derivative along `taxVectorField` everywhere. -/
theorem sum_taxVectorField_eq_zero {n m : ℕ} (params : TaxEconomy n m)
    (x : TaxState n m) :
    ∑ j : Fin n, ∑ α : Fin m, taxVectorField params x (j, α) = 0 := by
  unfold taxVectorField
  simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hin : (∑ j : Fin n, ∑ α : Fin m, ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
      (exchangeCoeff params j α h β l ϑ + redistributionTerm params j α h β l ϑ x) *
        x (h, β) * x (l, ϑ)) =
      totalPopulation x * totalPopulation x := by
    have hswap1 : ∀ (f : (Fin n × Fin m) → (Fin n × Fin m) → ℝ),
        (∑ j : Fin n, ∑ α : Fin m, ∑ h : Fin n, ∑ β : Fin m, f (j, α) (h, β)) =
          ∑ h : Fin n, ∑ β : Fin m, ∑ j : Fin n, ∑ α : Fin m, f (j, α) (h, β) := by
      intro f
      have h1 : (∑ j : Fin n, ∑ α : Fin m, ∑ h : Fin n, ∑ β : Fin m, f (j, α) (h, β)) =
          ∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m, f p q := by
        rw [← Fintype.sum_prod_type (fun p : Fin n × Fin m ↦ ∑ h : Fin n, ∑ β : Fin m, f p (h, β))]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Fintype.sum_prod_type (fun q : Fin n × Fin m ↦ f p q)]
      have h2 : (∑ h : Fin n, ∑ β : Fin m, ∑ j : Fin n, ∑ α : Fin m, f (j, α) (h, β)) =
          ∑ q : Fin n × Fin m, ∑ p : Fin n × Fin m, f p q := by
        rw [← Fintype.sum_prod_type (fun q : Fin n × Fin m ↦ ∑ j : Fin n, ∑ α : Fin m, f (j, α) q)]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← Fintype.sum_prod_type (fun p : Fin n × Fin m ↦ f p q)]
      rw [h1, h2]
      exact Finset.sum_comm
    have hcomm : (∑ j : Fin n, ∑ α : Fin m, ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
        (exchangeCoeff params j α h β l ϑ + redistributionTerm params j α h β l ϑ x) *
          x (h, β) * x (l, ϑ)) =
        ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
          ((∑ j : Fin n, ∑ α : Fin m, exchangeCoeff params j α h β l ϑ) +
            (∑ j : Fin n, ∑ α : Fin m, redistributionTerm params j α h β l ϑ x)) *
            x (h, β) * x (l, ϑ) := by
      rw [hswap1 (fun p q ↦ ∑ l : Fin n, ∑ ϑ : Fin m,
        (exchangeCoeff params p.1 p.2 q.1 q.2 l ϑ +
          redistributionTerm params p.1 p.2 q.1 q.2 l ϑ x) * x q * x (l, ϑ))]
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      rw [hswap1 (fun p q ↦
        (exchangeCoeff params p.1 p.2 h β q.1 q.2 +
          redistributionTerm params p.1 p.2 h β q.1 q.2 x) * x (h, β) * x q)]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun ϑ _ ↦ ?_
      have hinner : ∀ j : Fin n, (∑ α : Fin m,
          (exchangeCoeff params j α h β l ϑ + redistributionTerm params j α h β l ϑ x) *
            x (h, β) * x (l, ϑ)) =
          ((∑ α : Fin m, exchangeCoeff params j α h β l ϑ) +
            (∑ α : Fin m, redistributionTerm params j α h β l ϑ x)) *
            x (h, β) * x (l, ϑ) := by
        intro j
        have hpt : ∀ α : Fin m,
            (exchangeCoeff params j α h β l ϑ + redistributionTerm params j α h β l ϑ x) *
              x (h, β) * x (l, ϑ) =
            exchangeCoeff params j α h β l ϑ * (x (h, β) * x (l, ϑ)) +
              redistributionTerm params j α h β l ϑ x * (x (h, β) * x (l, ϑ)) := by
          intro α; ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      simp_rw [hinner]
      have hout : ∀ j : Fin n,
          ((∑ α : Fin m, exchangeCoeff params j α h β l ϑ) +
            (∑ α : Fin m, redistributionTerm params j α h β l ϑ x)) *
            x (h, β) * x (l, ϑ) =
          (∑ α : Fin m, exchangeCoeff params j α h β l ϑ) * (x (h, β) * x (l, ϑ)) +
            (∑ α : Fin m, redistributionTerm params j α h β l ϑ x) * (x (h, β) * x (l, ϑ)) := by
        intro j; ring
      simp_rw [hout, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    rw [hcomm]
    simp_rw [sum_exchangeCoeff_eq_one, sum_redistributionTerm_eq_zero]
    unfold totalPopulation
    simp only [add_zero, one_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hin]
  unfold totalPopulation
  ring

private lemma sum_r_exchangeCoeff {n m : ℕ} (params : TaxEconomy n m)
    (h : Fin n) (β : Fin m) (l : Fin n) (ϑ : Fin m) :
    ∑ j : Fin n, params.r j * ∑ α : Fin m, exchangeCoeff params j α h β l ϑ =
      params.r h + params.p l h * params.S * (1 - effectiveTaxRate params h β) -
        params.p h l * params.S * (1 - effectiveTaxRate params l ϑ) := by
  have hα : ∀ j : Fin n, ∑ α : Fin m, exchangeCoeff params j α h β l ϑ =
      (if j.val + 1 = h.val then downwardRate params h l ϑ else 0) +
      (if j.val = h.val + 1 then upwardRate params h β l else 0) +
      (if j = h then 1 - upwardRate params h β l - downwardRate params h l ϑ else 0) := by
    intro j; simp [exchangeCoeff]
  simp_rw [hα, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    sum_ite_pred_fn, sum_ite_succ_fn]
  have hself : (∑ j : Fin n,
      if j = h then params.r j * (1 - upwardRate params h β l - downwardRate params h l ϑ)
      else 0) =
      params.r h * (1 - upwardRate params h β l - downwardRate params h l ϑ) := by simp
  rw [hself]
  have hup_sub : (if hh : h.val + 1 < n then
        params.r ⟨h.val + 1, hh⟩ * upwardRate params h β l else 0) -
      params.r h * upwardRate params h β l =
      params.p l h * params.S * (1 - effectiveTaxRate params h β) := by
    by_cases hh : h.val + 1 < n
    · simp only [hh, ↓reduceDIte, upwardRate]
      have hne : params.r ⟨h.val + 1, hh⟩ - params.r h ≠ 0 :=
        sub_ne_zero.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega))).ne'
      field_simp
    · have hlast : h = ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
        ext; simp; omega
      simp [upwardRate, hlast, params.p_right_last]
  have hdown_sub : (if hh : 0 < h.val then
        params.r ⟨h.val - 1, by omega⟩ * downwardRate params h l ϑ else 0) -
      params.r h * downwardRate params h l ϑ =
      -(params.p h l * params.S * (1 - effectiveTaxRate params l ϑ)) := by
    by_cases hh : 0 < h.val
    · simp only [hh, ↓reduceDIte, downwardRate]
      have hne : params.r h - params.r ⟨h.val - 1, by omega⟩ ≠ 0 :=
        sub_ne_zero.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega))).ne'
      field_simp
      ring
    · have hzero : h = ⟨0, by omega⟩ := by ext; simp; omega
      simp [downwardRate, hzero, params.p_zero_left]
  linarith

private noncomputable def weightedRedistTele {n m : ℕ} (params : TaxEconomy n m)
    (x : TaxState n m) (α : Fin m) (k : ℕ) : ℝ :=
  if hk : 0 < k ∧ k < n then
    params.r ⟨k, hk.2⟩ * x (⟨k - 1, by omega⟩, α) /
      (params.r ⟨k, hk.2⟩ - params.r ⟨k - 1, by omega⟩)
  else 0

private lemma sub_mul_div_eq (a b c : ℝ) (hab : a - b ≠ 0) :
    a * c / (a - b) - b * c / (a - b) = c := by
  field_simp

private lemma div_sub_div_eq_neg_one (a b : ℝ) (hab : a - b ≠ 0) :
    b / (a - b) - a / (a - b) = -1 := by
  field_simp
  ring

private lemma sum_r_redistributionTerm {n m : ℕ} (params : TaxEconomy n m)
    (h : Fin n) (β : Fin m) (l : Fin n) (ϑ : Fin m) (x : TaxState n m) :
    ∑ j : Fin n, params.r j * ∑ α : Fin m, redistributionTerm params j α h β l ϑ x = 0 := by
  unfold redistributionTerm
  dsimp only
  simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  have hunif_r : ∑ j : Fin n, params.r j * ∑ α : Fin m,
      (params.p h l * params.S * effectiveTaxRate params l ϑ / totalPopulation x) *
        ((if hj : 0 < j.val then
            x (⟨j.val - 1, by omega⟩, α) / (params.r j - params.r ⟨j.val - 1, by omega⟩)
          else 0) -
         (if hj : j.val + 1 < n then
            x (j, α) / (params.r ⟨j.val + 1, hj⟩ - params.r j)
          else 0)) =
      params.p h l * params.S * effectiveTaxRate params l ϑ *
        ((∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0) /
          totalPopulation x) := by
    have hfactor : ∀ (j : Fin n) (α : Fin m),
        params.r j * ((params.p h l * params.S * effectiveTaxRate params l ϑ / totalPopulation x) *
          ((if hj : 0 < j.val then
              x (⟨j.val - 1, by omega⟩, α) / (params.r j - params.r ⟨j.val - 1, by omega⟩)
            else 0) -
           (if hj : j.val + 1 < n then
              x (j, α) / (params.r ⟨j.val + 1, hj⟩ - params.r j)
            else 0))) =
        (params.p h l * params.S * effectiveTaxRate params l ϑ / totalPopulation x) *
          ((if hj : 0 < j.val then
              params.r j * x (⟨j.val - 1, by omega⟩, α) /
                (params.r j - params.r ⟨j.val - 1, by omega⟩)
            else 0) -
           (if hj : j.val + 1 < n then
              params.r j * x (j, α) / (params.r ⟨j.val + 1, hj⟩ - params.r j)
            else 0)) := by
      intro j α; split_ifs <;> ring
    simp_rw [Finset.mul_sum, hfactor, ← Finset.mul_sum]
    have htele_r : (∑ j : Fin n, ∑ α : Fin m,
        ((if hj : 0 < j.val then
            params.r j * x (⟨j.val - 1, by omega⟩, α) /
              (params.r j - params.r ⟨j.val - 1, by omega⟩)
          else 0) -
         (if hj : j.val + 1 < n then
            params.r ⟨j.val + 1, hj⟩ * x (j, α) / (params.r ⟨j.val + 1, hj⟩ - params.r j)
          else 0))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      have ha0 : weightedRedistTele params x α 0 = 0 := by simp [weightedRedistTele]
      have han : weightedRedistTele params x α n = 0 := by simp [weightedRedistTele]
      have hterm : ∀ j : Fin n,
          ((if hj : 0 < j.val then
              params.r j * x (⟨j.val - 1, by omega⟩, α) /
                (params.r j - params.r ⟨j.val - 1, by omega⟩)
            else 0) -
           (if hj : j.val + 1 < n then
              params.r ⟨j.val + 1, hj⟩ * x (j, α) / (params.r ⟨j.val + 1, hj⟩ - params.r j)
            else 0)) =
            weightedRedistTele params x α j.val - weightedRedistTele params x α (j.val + 1) := by
        intro j
        congr 1
        · by_cases hj : 0 < j.val
          · have hk : 0 < j.val ∧ j.val < n := ⟨hj, j.isLt⟩
            simp [hj, weightedRedistTele, hk]
          · simp [hj, weightedRedistTele]
        · by_cases hj : j.val + 1 < n
          · have hk : 0 < j.val + 1 ∧ j.val + 1 < n := ⟨by omega, hj⟩
            simp [hj, weightedRedistTele, hk]
          · simp [hj, weightedRedistTele]
      simp_rw [hterm]
      exact sum_telescoping_fin (weightedRedistTele params x α) ha0 han
    have hdiff : (∑ j : Fin n, ∑ α : Fin m,
        ((if hj : 0 < j.val then
            params.r j * x (⟨j.val - 1, by omega⟩, α) /
              (params.r j - params.r ⟨j.val - 1, by omega⟩)
          else 0) -
         (if hj : j.val + 1 < n then
            params.r j * x (j, α) / (params.r ⟨j.val + 1, hj⟩ - params.r j)
          else 0))) =
        ∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0 := by
      have hpt : ∀ j : Fin n,
          (∑ α : Fin m,
            ((if hj : 0 < j.val then
                params.r j * x (⟨j.val - 1, by omega⟩, α) /
                  (params.r j - params.r ⟨j.val - 1, by omega⟩)
              else 0) -
             (if hj : j.val + 1 < n then
                params.r j * x (j, α) / (params.r ⟨j.val + 1, hj⟩ - params.r j)
              else 0))) -
          (∑ α : Fin m,
            ((if hj : 0 < j.val then
                params.r j * x (⟨j.val - 1, by omega⟩, α) /
                  (params.r j - params.r ⟨j.val - 1, by omega⟩)
              else 0) -
             (if hj : j.val + 1 < n then
                params.r ⟨j.val + 1, hj⟩ * x (j, α) / (params.r ⟨j.val + 1, hj⟩ - params.r j)
              else 0))) =
          if j.val + 1 < n then ∑ α : Fin m, x (j, α) else 0 := by
        intro j
        rw [← Finset.sum_sub_distrib]
        by_cases hj : j.val + 1 < n
        · simp only [hj, ↓reduceDIte]
          have hne : params.r ⟨j.val + 1, hj⟩ - params.r j ≠ 0 :=
            sub_ne_zero.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega))).ne'
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [sub_sub_sub_cancel_left]
          exact sub_mul_div_eq (params.r ⟨j.val + 1, hj⟩) (params.r j) (x (j, α)) hne
        · simp only [hj, ↓reduceDIte, sub_self, Finset.sum_const_zero, ↓reduceIte]
      calc
        (∑ j : Fin n, ∑ α : Fin m,
            ((if hj : 0 < j.val then
                params.r j * x (⟨j.val - 1, by omega⟩, α) /
                  (params.r j - params.r ⟨j.val - 1, by omega⟩)
              else 0) -
             (if hj : j.val + 1 < n then
                params.r j * x (j, α) / (params.r ⟨j.val + 1, hj⟩ - params.r j)
              else 0)))
          = (∑ j : Fin n, ∑ α : Fin m,
              ((if hj : 0 < j.val then
                  params.r j * x (⟨j.val - 1, by omega⟩, α) /
                    (params.r j - params.r ⟨j.val - 1, by omega⟩)
                else 0) -
               (if hj : j.val + 1 < n then
                  params.r j * x (j, α) / (params.r ⟨j.val + 1, hj⟩ - params.r j)
                else 0))) -
            (∑ j : Fin n, ∑ α : Fin m,
              ((if hj : 0 < j.val then
                  params.r j * x (⟨j.val - 1, by omega⟩, α) /
                    (params.r j - params.r ⟨j.val - 1, by omega⟩)
                else 0) -
               (if hj : j.val + 1 < n then
                  params.r ⟨j.val + 1, hj⟩ * x (j, α) / (params.r ⟨j.val + 1, hj⟩ - params.r j)
                else 0))) := by rw [htele_r, sub_zero]
        _ = ∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0 := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ hpt j
    rw [hdiff]
    ring
  have hbdry_r : ∑ j : Fin n, params.r j * ∑ α : Fin m,
      params.p h l * params.S * effectiveTaxRate params l ϑ *
        ((∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0) /
          totalPopulation x) *
        ((if hh : h.val = j.val + 1 ∧ α = β then 1 / (params.r h - params.r j) else 0) -
         (if hh : h = j ∧ α = β ∧ 0 < j.val then
            1 / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0)) =
      -(params.p h l * params.S * effectiveTaxRate params l ϑ *
        ((∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0) /
          totalPopulation x)) := by
    have hfactor : ∀ (j : Fin n) (α : Fin m),
        params.r j * (params.p h l * params.S * effectiveTaxRate params l ϑ *
          ((∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0) /
            totalPopulation x) *
          ((if hh : h.val = j.val + 1 ∧ α = β then 1 / (params.r h - params.r j) else 0) -
           (if hh : h = j ∧ α = β ∧ 0 < j.val then
              1 / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0))) =
        (params.p h l * params.S * effectiveTaxRate params l ϑ *
          ((∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0) /
            totalPopulation x)) *
          ((if hh : h.val = j.val + 1 ∧ α = β then
              params.r j / (params.r h - params.r j) else 0) -
           (if hh : h = j ∧ α = β ∧ 0 < j.val then
              params.r j / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0)) := by
      intro j α; split_ifs <;> ring
    simp_rw [Finset.mul_sum, hfactor, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have h1 : (∑ j : Fin n, ∑ α : Fin m,
        if hh : h.val = j.val + 1 ∧ α = β then
          params.r j / (params.r h - params.r j) else 0) =
        ∑ j : Fin n, if j.val + 1 = h.val then
          params.r j / (params.r h - params.r j) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.val + 1 = h.val
      · have heq : h.val = j.val + 1 := hj.symm
        have hstep : (∑ α : Fin m,
            if hh : h.val = j.val + 1 ∧ α = β then
              params.r j / (params.r h - params.r j) else 0) =
            ∑ α : Fin m, if α = β then params.r j / (params.r h - params.r j) else 0 :=
          Finset.sum_congr rfl fun α _ ↦ by
            by_cases hα : α = β <;> simp [heq, hα]
        rw [hstep]
        simp [hj]
      · have hne : h.val ≠ j.val + 1 := Ne.symm hj
        simp [hj, hne]
    have h2 : (∑ j : Fin n, ∑ α : Fin m,
        if hh : h = j ∧ α = β ∧ 0 < j.val then
          params.r j / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0) =
        ∑ j : Fin n, if h = j ∧ 0 < j.val then
          params.r j / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : h = j ∧ 0 < j.val
      · have hstep : (∑ α : Fin m,
            if hh : h = j ∧ α = β ∧ 0 < j.val then
              params.r j / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0) =
            ∑ α : Fin m, if α = β then
              params.r j / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0 :=
          Finset.sum_congr rfl fun α _ ↦ by
            by_cases hα : α = β <;> simp [hj, hα]
        rw [hstep]
        simp [hj]
      · have hne : ∀ α : Fin m, ¬(h = j ∧ α = β ∧ 0 < j.val) :=
          fun α ⟨h1, _, h2⟩ ↦ hj ⟨h1, h2⟩
        simp [hj, hne]
    rw [h1, h2, sum_ite_pred_fn]
    by_cases hh : 0 < h.val
    · have h2' : (∑ j : Fin n, if h = j ∧ 0 < j.val then
          params.r j / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0) =
          params.r h / (params.r h - params.r ⟨h.val - 1, by omega⟩) := by
        have hs : (∑ j : Fin n, if j = h then
            params.r h / (params.r h - params.r ⟨h.val - 1, by omega⟩) else 0) =
            params.r h / (params.r h - params.r ⟨h.val - 1, by omega⟩) := by simp
        convert hs using 2 with j
        by_cases hj : j = h
        · subst hj; simp [hh]
        · have hv : h ≠ j := Ne.symm hj
          simp [hj, hv]
      simp only [hh, ↓reduceDIte, h2']
      have hne : params.r h - params.r ⟨h.val - 1, by omega⟩ ≠ 0 :=
        sub_ne_zero.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega))).ne'
      have hsub := div_sub_div_eq_neg_one (params.r h) (params.r ⟨h.val - 1, by omega⟩) hne
      calc
        (params.p h l * params.S * effectiveTaxRate params l ϑ *
            ((∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0) /
              totalPopulation x)) *
          (params.r ⟨h.val - 1, by omega⟩ / (params.r h - params.r ⟨h.val - 1, by omega⟩) -
            params.r h / (params.r h - params.r ⟨h.val - 1, by omega⟩))
          = (params.p h l * params.S * effectiveTaxRate params l ϑ *
              ((∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0) /
                totalPopulation x)) * (-1) := by rw [hsub]
        _ = -(params.p h l * params.S * effectiveTaxRate params l ϑ *
              ((∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0) /
                totalPopulation x)) := by ring
    · have hzero : h = ⟨0, by omega⟩ := by ext; simp; omega
      simp [hzero, params.p_zero_left]
  rw [hunif_r, hbdry_r, add_neg_cancel]

/-- Global income has zero time derivative along `taxVectorField`. -/
theorem globalIncome_taxVectorField_eq_zero {n m : ℕ} (params : TaxEconomy n m)
    (x : TaxState n m) :
    ∑ j : Fin n, params.r j * ∑ α : Fin m, taxVectorField params x (j, α) = 0 := by
  unfold taxVectorField
  dsimp only
  simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  have h_in : (∑ j : Fin n, ∑ α : Fin m, ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
      params.r j * ((exchangeCoeff params j α h β l ϑ + redistributionTerm params j α h β l ϑ x) *
        x (h, β) * x (l, ϑ))) =
      ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
        (params.r h + params.p l h * params.S * (1 - effectiveTaxRate params h β) -
          params.p h l * params.S * (1 - effectiveTaxRate params l ϑ)) *
          x (h, β) * x (l, ϑ) := by
    have hpair : ∀ (f : (Fin n × Fin m) → (Fin n × Fin m) → ℝ),
        (∑ j : Fin n, ∑ α : Fin m, ∑ h : Fin n, ∑ β : Fin m, f (j, α) (h, β)) =
          ∑ h : Fin n, ∑ β : Fin m, ∑ j : Fin n, ∑ α : Fin m, f (j, α) (h, β) := by
      intro f
      have h1 : (∑ j : Fin n, ∑ α : Fin m, ∑ h : Fin n, ∑ β : Fin m, f (j, α) (h, β)) =
          ∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m, f p q := by
        rw [← Fintype.sum_prod_type (fun p : Fin n × Fin m ↦ ∑ h : Fin n, ∑ β : Fin m, f p (h, β))]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Fintype.sum_prod_type (fun q : Fin n × Fin m ↦ f p q)]
      have h2 : (∑ h : Fin n, ∑ β : Fin m, ∑ j : Fin n, ∑ α : Fin m, f (j, α) (h, β)) =
          ∑ q : Fin n × Fin m, ∑ p : Fin n × Fin m, f p q := by
        rw [← Fintype.sum_prod_type (fun q : Fin n × Fin m ↦ ∑ j : Fin n, ∑ α : Fin m, f (j, α) q)]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← Fintype.sum_prod_type (fun p : Fin n × Fin m ↦ f p q)]
      rw [h1, h2]
      exact Finset.sum_comm
    have hcomm : (∑ j : Fin n, ∑ α : Fin m, ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
        params.r j * ((exchangeCoeff params j α h β l ϑ + redistributionTerm params j α h β l ϑ x) *
          x (h, β) * x (l, ϑ))) =
        ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
          ((∑ j : Fin n, params.r j * ∑ α : Fin m, exchangeCoeff params j α h β l ϑ) +
            (∑ j : Fin n, params.r j * ∑ α : Fin m, redistributionTerm params j α h β l ϑ x)) *
            x (h, β) * x (l, ϑ) := by
      rw [hpair (fun p q ↦ ∑ l : Fin n, ∑ ϑ : Fin m,
        params.r p.1 * ((exchangeCoeff params p.1 p.2 q.1 q.2 l ϑ +
          redistributionTerm params p.1 p.2 q.1 q.2 l ϑ x) * x q * x (l, ϑ)))]
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      rw [hpair (fun p q ↦
        params.r p.1 * ((exchangeCoeff params p.1 p.2 h β q.1 q.2 +
          redistributionTerm params p.1 p.2 h β q.1 q.2 x) * x (h, β) * x q))]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun ϑ _ ↦ ?_
      have hinner : ∀ j : Fin n, (∑ α : Fin m,
          params.r j * ((exchangeCoeff params j α h β l ϑ +
            redistributionTerm params j α h β l ϑ x) * x (h, β) * x (l, ϑ))) =
          ((params.r j * ∑ α : Fin m, exchangeCoeff params j α h β l ϑ) +
            (params.r j * ∑ α : Fin m, redistributionTerm params j α h β l ϑ x)) *
            x (h, β) * x (l, ϑ) := by
        intro j
        have hpt : ∀ α : Fin m,
            params.r j * ((exchangeCoeff params j α h β l ϑ +
              redistributionTerm params j α h β l ϑ x) * x (h, β) * x (l, ϑ)) =
            (params.r j * exchangeCoeff params j α h β l ϑ) * (x (h, β) * x (l, ϑ)) +
              (params.r j * redistributionTerm params j α h β l ϑ x) * (x (h, β) * x (l, ϑ)) := by
          intro α; ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      simp_rw [hinner]
      have hout : ∀ j : Fin n,
          ((params.r j * ∑ α : Fin m, exchangeCoeff params j α h β l ϑ) +
            (params.r j * ∑ α : Fin m, redistributionTerm params j α h β l ϑ x)) *
            x (h, β) * x (l, ϑ) =
          (params.r j * ∑ α : Fin m, exchangeCoeff params j α h β l ϑ) * (x (h, β) * x (l, ϑ)) +
            (params.r j * ∑ α : Fin m, redistributionTerm params j α h β l ϑ x) *
              (x (h, β) * x (l, ϑ)) := by
        intro j; ring
      simp_rw [hout, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    rw [hcomm]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun ϑ _ ↦ ?_
    rw [sum_r_exchangeCoeff, sum_r_redistributionTerm, add_zero]
  have h_symm : (∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
      (params.p l h * params.S * (1 - effectiveTaxRate params h β) -
        params.p h l * params.S * (1 - effectiveTaxRate params l ϑ)) *
        x (h, β) * x (l, ϑ)) = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hswap : (∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
        params.p l h * params.S * (1 - effectiveTaxRate params h β) * x (h, β) * x (l, ϑ)) =
        ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
          params.p h l * params.S * (1 - effectiveTaxRate params l ϑ) * x (h, β) * x (l, ϑ) := by
      have h1 : (∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
          params.p l h * params.S * (1 - effectiveTaxRate params h β) * x (h, β) * x (l, ϑ)) =
          ∑ p : Fin n × Fin m, ∑ q : Fin n × Fin m,
            params.p q.1 p.1 * params.S * (1 - effectiveTaxRate params p.1 p.2) * x p * x q := by
        rw [← Fintype.sum_prod_type (fun p : Fin n × Fin m ↦ ∑ l : Fin n, ∑ ϑ : Fin m,
          params.p l p.1 * params.S * (1 - effectiveTaxRate params p.1 p.2) * x p * x (l, ϑ))]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Fintype.sum_prod_type (fun q : Fin n × Fin m ↦
          params.p q.1 p.1 * params.S * (1 - effectiveTaxRate params p.1 p.2) * x p * x q)]
      have h2 : (∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
          params.p h l * params.S * (1 - effectiveTaxRate params l ϑ) * x (h, β) * x (l, ϑ)) =
          ∑ q : Fin n × Fin m, ∑ p : Fin n × Fin m,
            params.p q.1 p.1 * params.S * (1 - effectiveTaxRate params p.1 p.2) * x p * x q := by
        rw [← Fintype.sum_prod_type (fun q : Fin n × Fin m ↦ ∑ l : Fin n, ∑ ϑ : Fin m,
          params.p q.1 l * params.S * (1 - effectiveTaxRate params l ϑ) * x q * x (l, ϑ))]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← Fintype.sum_prod_type (fun p : Fin n × Fin m ↦
          params.p q.1 p.1 * params.S * (1 - effectiveTaxRate params p.1 p.2) * x q * x p)]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [h1, h2]
      exact Finset.sum_comm
    rw [hswap, sub_self]
  have h_out : (∑ j : Fin n, ∑ α : Fin m, params.r j * (x (j, α) * totalPopulation x)) =
      ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
        params.r h * x (h, β) * x (l, ϑ) := by
    unfold totalPopulation
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun ϑ _ ↦ by ring
  simp_rw [Finset.mul_sum]
  rw [h_in, h_out]
  simp_rw [← Finset.sum_sub_distrib]
  have hdiff_r : (∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
      ((params.r h + params.p l h * params.S * (1 - effectiveTaxRate params h β) -
          params.p h l * params.S * (1 - effectiveTaxRate params l ϑ)) * x (h, β) * x (l, ϑ) -
        params.r h * x (h, β) * x (l, ϑ))) =
      ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
        (params.p l h * params.S * (1 - effectiveTaxRate params h β) -
          params.p h l * params.S * (1 - effectiveTaxRate params l ϑ)) *
          x (h, β) * x (l, ϑ) := by
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun ϑ _ ↦ by ring
  rw [hdiff_r, h_symm]

private lemma sum_class_exchangeCoeff {n m : ℕ} (params : TaxEconomy n m)
    (α : Fin m) (h : Fin n) (β : Fin m) (l : Fin n) (ϑ : Fin m) :
    ∑ j : Fin n, exchangeCoeff params j α h β l ϑ = if α = β then 1 else 0 := by
  by_cases hα : α = β
  · simp only [exchangeCoeff, hα, ↓reduceIte, Finset.sum_add_distrib,
      sum_ite_pred_fn, sum_ite_succ_fn]
    have hself : (∑ j : Fin n,
        if j = h then 1 - upwardRate params h β l - downwardRate params h l ϑ else 0) =
        1 - upwardRate params h β l - downwardRate params h l ϑ := by simp
    have hdown : (if hh : 0 < h.val then downwardRate params h l ϑ else 0) =
        downwardRate params h l ϑ := by
      by_cases hh : 0 < h.val <;> simp [downwardRate, hh]
    have hup : (if hh : h.val + 1 < n then upwardRate params h β l else 0) =
        upwardRate params h β l := by
      by_cases hh : h.val + 1 < n <;> simp [upwardRate, hh]
    rw [hself, hdown, hup]
    ring
  · simp [exchangeCoeff, hα]

private lemma sum_class_redistributionTerm_eq_zero {n m : ℕ} (params : TaxEconomy n m)
    (α : Fin m) (h : Fin n) (β : Fin m) (l : Fin n) (ϑ : Fin m) (x : TaxState n m) :
    ∑ j : Fin n, redistributionTerm params j α h β l ϑ x = 0 := by
  unfold redistributionTerm
  dsimp only
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hunif : ∑ j : Fin n,
      ((if hj : 0 < j.val then
          x (⟨j.val - 1, by omega⟩, α) / (params.r j - params.r ⟨j.val - 1, by omega⟩)
        else 0) -
       (if hj : j.val + 1 < n then
          x (j, α) / (params.r ⟨j.val + 1, hj⟩ - params.r j)
        else 0)) = 0 := by
    let a : ℕ → ℝ := fun k ↦
      if hk : 0 < k ∧ k < n then
        x (⟨k - 1, by omega⟩, α) / (params.r ⟨k, hk.2⟩ - params.r ⟨k - 1, by omega⟩)
      else 0
    have ha0 : a 0 = 0 := by simp [a]
    have han : a n = 0 := by simp [a]
    have hterm : ∀ j : Fin n,
        ((if hj : 0 < j.val then
            x (⟨j.val - 1, by omega⟩, α) / (params.r j - params.r ⟨j.val - 1, by omega⟩)
          else 0) -
         (if hj : j.val + 1 < n then
            x (j, α) / (params.r ⟨j.val + 1, hj⟩ - params.r j)
          else 0)) = a j.val - a (j.val + 1) := by
      intro j
      congr 1
      · by_cases hj : 0 < j.val <;> simp [hj, a]
      · by_cases hj : j.val + 1 < n
        · have hk : 0 < j.val + 1 ∧ j.val + 1 < n := ⟨by omega, hj⟩
          simp [hj, a]
        · simp [hj, a]
    simp_rw [hterm]
    exact sum_telescoping_fin a ha0 han
  have hbdry : ∑ j : Fin n,
      ((if hh : h.val = j.val + 1 ∧ α = β then 1 / (params.r h - params.r j) else 0) -
       (if hh : h = j ∧ α = β ∧ 0 < j.val then
          1 / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0)) = 0 := by
    by_cases hα : α = β
    · rw [Finset.sum_sub_distrib]
      have h1 : (∑ j : Fin n,
          if hh : h.val = j.val + 1 ∧ α = β then 1 / (params.r h - params.r j) else 0) =
          if hh : 0 < h.val then 1 / (params.r h - params.r ⟨h.val - 1, by omega⟩) else 0 := by
        rw [← sum_ite_pred_fn h (fun j ↦ 1 / (params.r h - params.r j))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.val + 1 = h.val
        · rw [dite_eq_left ⟨hj.symm, hα⟩, ite_eq_left hj]
        · have hnot : ¬(h.val = j.val + 1 ∧ α = β) := fun hc ↦ hj hc.1.symm
          rw [dite_eq_right hnot, ite_eq_right hj]
      have h2 : (∑ j : Fin n,
          if hh : h = j ∧ α = β ∧ 0 < j.val then
            1 / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0) =
          if hh : 0 < h.val then 1 / (params.r h - params.r ⟨h.val - 1, by omega⟩) else 0 := by
        by_cases hh : 0 < h.val
        · rw [dite_eq_left hh]
          have hs : (∑ j : Fin n, if j = h then
              1 / (params.r h - params.r ⟨h.val - 1, by omega⟩) else 0) =
              1 / (params.r h - params.r ⟨h.val - 1, by omega⟩) := by simp
          rw [← hs]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j = h
          · subst hj; rw [dite_eq_left ⟨rfl, hα, hh⟩, ite_eq_left rfl]
          · have hnot : ¬(h = j ∧ α = β ∧ 0 < j.val) := fun hc ↦ hj hc.1.symm
            rw [dite_eq_right hnot, ite_eq_right hj]
        · rw [dite_eq_right hh]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hnot : ¬(h = j ∧ α = β ∧ 0 < j.val) := by rintro ⟨rfl, _, hj⟩; exact hh hj
          exact dite_eq_right hnot
      rw [h1, h2, sub_self]
    · simp [hα]
  rw [hunif, hbdry]
  ring

/-- Each evasion sector's population share $\sum_{j=1}^n x_j^\alpha$ has zero time derivative
along `taxVectorField`, because direct exchange and tax redistribution preserve every agent's
evasion sector $\alpha$. -/
theorem sectorPopulation_taxVectorField_eq_zero {n m : ℕ} (params : TaxEconomy n m)
    (α : Fin m) (x : TaxState n m) :
    ∑ j : Fin n, taxVectorField params x (j, α) = 0 := by
  unfold taxVectorField
  simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hin : (∑ j : Fin n, ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
      (exchangeCoeff params j α h β l ϑ + redistributionTerm params j α h β l ϑ x) *
        x (h, β) * x (l, ϑ)) =
      (∑ j : Fin n, x (j, α)) * totalPopulation x := by
    rw [Finset.sum_comm]
    have hstep1 : ∀ h : Fin n, (∑ j : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
        (exchangeCoeff params j α h β l ϑ + redistributionTerm params j α h β l ϑ x) *
          x (h, β) * x (l, ϑ)) =
        ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
          ((∑ j : Fin n, exchangeCoeff params j α h β l ϑ) +
            (∑ j : Fin n, redistributionTerm params j α h β l ϑ x)) *
            x (h, β) * x (l, ϑ) := by
      intro h
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ϑ _ ↦ ?_
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp_rw [hstep1, sum_class_exchangeCoeff, sum_class_redistributionTerm_eq_zero, add_zero]
    unfold totalPopulation
    have hβ : ∀ h : Fin n, (∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
        (if α = β then (1 : ℝ) else 0) * x (h, β) * x (l, ϑ)) =
        x (h, α) * ∑ l : Fin n, ∑ ϑ : Fin m, x (l, ϑ) := by
      intro h
      have hs : (∑ β : Fin m, if β = α then
          x (h, β) * ∑ l : Fin n, ∑ ϑ : Fin m, x (l, ϑ) else 0) =
          x (h, α) * ∑ l : Fin n, ∑ ϑ : Fin m, x (l, ϑ) := by simp
      rw [← hs]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      by_cases hαβ : β = α
      · subst hαβ
        simp only [↓reduceIte, one_mul, Finset.mul_sum]
      · have hne : α ≠ β := Ne.symm hαβ
        simp [hαβ, hne]
    simp_rw [hβ, ← Finset.sum_mul]
  rw [hin, sub_self]

end Papers.arxiv_2605_23919

end
