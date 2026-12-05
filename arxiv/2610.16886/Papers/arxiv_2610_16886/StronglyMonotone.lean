module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezra Greenberg, Nicolas Loizou,
   "Extragradient and Past Extragradient Methods for $(L_0,L_1)$-Lipschitz Variational
   Inequalities", arXiv:2610.16886, https://arxiv.org/abs/2610.16886v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2610_16886.Stepsizes
import Mathlib.Topology.Order.IntermediateValue

/-!
# Linear Convergence Guarantees for Strongly Monotone Variational Inequalities

Linear convergence guarantees for the Extragradient (EG) and Past Extragradient (PEG) methods on
constrained $\mu$-strongly monotone $\alpha$-symmetric $(L_0, L_1)$-Lipschitz variational
inequalities using $\mu$-agnostic adaptive stepsizes, refined two-regime unconstrained
$1$-symmetric iteration complexity bounds free of exponential dependence on $\|x_0 - x^*\|$, and
solution-set convexity and uniqueness properties, formalized under standard Lean axioms.

## Main declarations

- **Solution-set structure**: `convex_setOf_isVariationalInequalitySol`,
  `eq_of_isVariationalInequalitySol_of_stronglyMonotone`.
- **Constrained strongly monotone Extragradient**: `existsUnique_nu_eg_stronglyMonotone_one`,
  `eg_stronglyMonotone_gamma_mul_mu_le`, `eg_stronglyMonotone_norm_sub_sq_succ_le`,
  `eg_stronglyMonotone_norm_sub_le`, `eg_stronglyMonotone_convergence`.
- **Unconstrained $1$-symmetric strongly monotone Extragradient refinement**:
  `existsUnique_nu_eg_stronglyMonotone_unconstrained`, `eg_stronglyMonotone_unconstrained_step`,
  `eg_stronglyMonotone_unconstrained_rate`, `eg_stronglyMonotone_unconstrained_complexity`.
- **Constrained strongly monotone Past Extragradient**: `existsUnique_nu_peg_stronglyMonotone_one`,
  `peg_stronglyMonotone_gamma_mul_mu_le`, `peg_stronglyMonotone_lyapunov_succ_le`,
  `peg_stronglyMonotone_lyapunov_le`, `peg_stronglyMonotone_convergence`.
- **Unconstrained $1$-symmetric strongly monotone Past Extragradient refinement**:
  `existsUnique_nu_peg_stronglyMonotone_unconstrained`, `peg_stronglyMonotone_unconstrained_step`,
  `peg_stronglyMonotone_unconstrained_rate`, `peg_stronglyMonotone_unconstrained_complexity`.

## Source correspondence

Formalizes `arXiv:2610.16886v1` (`main.tex`, Section 1 line 148,
Section 3.2 & Appendix E.2, lines 537--610 and 1443--1635):
- Section 1 (`main.tex:148`): `convex_setOf_isVariationalInequalitySol`,
  `eq_of_isVariationalInequalitySol_of_stronglyMonotone`.
- Theorem 3.4 (`\label{thm: EG sm}`,
  `main.tex:541-547, 1445-1486`): `existsUnique_nu_eg_stronglyMonotone_one`,
  `eg_stronglyMonotone_gamma_mul_mu_le`, `eg_stronglyMonotone_norm_sub_sq_succ_le`,
  `eg_stronglyMonotone_norm_sub_le`, `eg_stronglyMonotone_convergence`.
- Corollary 3.5 (`\label{cor: eg usm}`,
  `main.tex:565-570, 1490-1541`): `existsUnique_nu_eg_stronglyMonotone_unconstrained`,
  `eg_stronglyMonotone_unconstrained_step`, `eg_stronglyMonotone_unconstrained_rate`,
  `eg_stronglyMonotone_unconstrained_complexity`.
- Theorem 3.6 (`\label{thm: popov sm}`,
  `main.tex:583-589, 1545-1577`): `existsUnique_nu_peg_stronglyMonotone_one`,
  `peg_stronglyMonotone_gamma_mul_mu_le`, `peg_stronglyMonotone_lyapunov_succ_le`,
  `peg_stronglyMonotone_lyapunov_le`, `peg_stronglyMonotone_convergence`.
- Corollary 3.7 (`\label{cor: popov sm}`, `main.tex:602-609, 1580-1634`):
  `existsUnique_nu_peg_stronglyMonotone_unconstrained`, `peg_stronglyMonotone_unconstrained_step`,
  `peg_stronglyMonotone_unconstrained_rate`, `peg_stronglyMonotone_unconstrained_complexity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16886

open Finset GameTheory MonotoneOperator Set
open scoped RealInnerProductSpace

/-! ### Solution-Set Convexity and Uniqueness -/

section SolutionSetProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a continuous monotone operator $F$ on a convex set $U$, the variational inequality solution
set $\{x \in E : \mathrm{IsVariationalInequalitySol}\; U\; F\; x\}$ is convex. -/
theorem convex_setOf_isVariationalInequalitySol {U : Set E} (hconv : Convex ℝ U) {F : E → E}
    (hmono : IsMonotoneOperatorOn U F) (hcont : ContinuousOn F U) :
    Convex ℝ {x : E | IsVariationalInequalitySol U F x} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  change IsVariationalInequalitySol U F _ at hx₁ hx₂ ⊢
  rw [isVariationalInequalitySol_iff_minty hconv hmono hcont] at hx₁ hx₂ ⊢
  refine ⟨hconv hx₁.1 hx₂.1 ha hb hab, fun y hy ↦ ?_⟩
  have hsub : y - (a • x₁ + b • x₂) = a • (y - x₁) + b • (y - x₂) := by
    calc
      y - (a • x₁ + b • x₂) = (a + b) • y - (a • x₁ + b • x₂) := by rw [hab, one_smul]
      _ = a • (y - x₁) + b • (y - x₂) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg ha (hx₁.2 y hy)) (mul_nonneg hb (hx₂.2 y hy))

/-- Uniqueness of variational inequality solutions for any $\mu$-strongly monotone operator with
$\mu > 0$. -/
theorem eq_of_isVariationalInequalitySol_of_stronglyMonotone {U : Set E} {μ : ℝ} {F : E → E}
    (hsm : IsStronglyMonotoneOperatorOn U μ F) (hμ : 0 < μ) {x₁ x₂ : E}
    (hx₁ : IsVariationalInequalitySol U F x₁) (hx₂ : IsVariationalInequalitySol U F x₂) :
    x₁ = x₂ :=
  eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
    (hsm.isStrictlyMonotoneOperatorOn hμ) hx₁ hx₂

end SolutionSetProperties

/-! ### Auxiliary Scalar Root and Two-Regime Contraction Lemmas -/

section ScalarHelpers

private lemma existsUnique_pos_root_linear_sq_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃! ν : ℝ, 0 < ν ∧ 1 - a * ν - b * ν ^ 2 * Real.exp (2 * ν) = 0 := by
  let g : ℝ → ℝ := fun x ↦ a * x + b * x ^ 2 * Real.exp (2 * x)
  have hsmono : StrictMonoOn g (Set.Ici 0) := by
    intro x hx y hy hxy
    dsimp only [g]
    have hx0 : 0 ≤ x := hx
    have hexp : Real.exp (2 * x) ≤ Real.exp (2 * y) := Real.exp_le_exp.mpr (by linarith)
    have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
    have hterm2 : b * x ^ 2 * Real.exp (2 * x) ≤ b * y ^ 2 * Real.exp (2 * y) := by
      have h1 : b * x ^ 2 ≤ b * y ^ 2 := mul_le_mul_of_nonneg_left hsq hb.le
      exact mul_le_mul h1 hexp (Real.exp_nonneg _) (by positivity)
    linarith [mul_lt_mul_of_pos_left hxy ha]
  have hcont : Continuous g := by fun_prop
  let R := 1 / a
  have hR_pos : 0 < R := one_div_pos.mpr ha
  have hg0 : g 0 = 0 := by simp [g]
  have hgR : 1 ≤ g R := by
    dsimp only [g, R]
    have h1 : a * (1 / a) = 1 := mul_one_div_cancel ha.ne'
    have h2 : 0 ≤ b * (1 / a) ^ 2 * Real.exp (2 * (1 / a)) := by positivity
    linarith
  obtain ⟨ν, ⟨hν0, _⟩, hν_eq⟩ :=
    intermediate_value_Icc hR_pos.le hcont.continuousOn ⟨by linarith, hgR⟩
  have hν_pos : 0 < ν := by
    rcases eq_or_lt_of_le hν0 with rfl | hpos
    · exfalso; linarith
    · exact hpos
  refine ⟨ν, ⟨hν_pos, by dsimp only [g] at hν_eq; linarith⟩, ?_⟩
  rintro ν' ⟨hν'_pos, hν'_eq⟩
  have hg' : g ν' = 1 := by dsimp only [g]; linarith
  exact hsmono.injOn hν'_pos.le hν_pos.le (hg'.trans hν_eq.symm)

private lemma cNu_one_sq_eq (ν : ℝ) : cNu 1 ν ^ 2 = ν ^ 2 * Real.exp (2 * ν) := by
  rw [cNu_of_eq_one rfl, mul_pow, sq (Real.exp ν), ← Real.exp_add, two_mul]

private lemma step_rate_bounds {ν μ D : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 4) (hμ : 0 < μ)
    (hD : μ ≤ D) :
    0 < ν * μ / (2 * D) ∧ ν * μ / (2 * D) < 1 := by
  have hD_pos : 0 < D := hμ.trans_le hD
  refine ⟨by positivity, ?_⟩
  have hle : ν * μ / (2 * D) ≤ ν / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

private lemma geom_unroll {V : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hstep : ∀ k, V (k + 1) ≤ r * V k) (k : ℕ) :
    V k ≤ r ^ k * V 0 := by
  induction k with
  | zero => simp
  | succ m ihm =>
    calc
      V (m + 1) ≤ r * V m := hstep m
      _ ≤ r * (r ^ m * V 0) := mul_le_mul_of_nonneg_left ihm hr
      _ = r ^ (m + 1) * V 0 := by rw [pow_succ']; ring

private lemma two_regime_rate {V : ℕ → ℝ} {P : ℕ → Prop} {δ q : ℝ}
    (hV_nn : ∀ k, 0 ≤ V k) (hδ : 0 < δ) (hq0 : 0 < q) (hq1 : q < 1)
    (hmono : ∀ k, V (k + 1) ≤ V k)
    (hcase1 : ∀ k, P k → V (k + 1) ≤ V k - δ)
    (hcase2 : ∀ k, ¬ P k → V (k + 1) ≤ (1 - q) * V k) (k : ℕ) :
    V k ≤ (1 - q) ^ (k - ⌊V 0 / δ⌋₊) * V 0 := by
  classical
  have h1q_nn : 0 ≤ 1 - q := by linarith
  have h1q_le : 1 - q ≤ 1 := by linarith
  have hind : ∀ m,
      V m ≤ (1 - q) ^ ((Finset.range m).filter (fun j ↦ ¬ P j)).card * V 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hPm : P m
      · simp only [hPm, not_true_eq_false, ↓reduceIte]
        exact (hmono m).trans ihm
      · simp only [hPm, not_false_eq_true, ↓reduceIte]
        have hm_notMem : m ∉ (Finset.range m).filter (fun j ↦ ¬ P j) := by simp
        rw [Finset.card_insert_of_notMem hm_notMem]
        calc
          V (m + 1) ≤ (1 - q) * V m := hcase2 m hPm
          _ ≤ (1 - q) * ((1 - q) ^ ((Finset.range m).filter (fun j ↦ ¬ P j)).card * V 0) :=
            mul_le_mul_of_nonneg_left ihm h1q_nn
          _ = (1 - q) ^ (((Finset.range m).filter (fun j ↦ ¬ P j)).card + 1) * V 0 := by
            rw [pow_succ']; ring
  have hcard_all : ∀ m,
      ((Finset.range m).filter P).card + ((Finset.range m).filter (fun j ↦ ¬ P j)).card = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
      by_cases hPm : P m
      · have hm1 : m ∉ (Finset.range m).filter P := by simp
        simp only [hPm, not_true_eq_false, ↓reduceIte, Finset.card_insert_of_notMem hm1]
        omega
      · have hm2 : m ∉ (Finset.range m).filter (fun j ↦ ¬ P j) := by simp
        simp only [hPm, not_false_eq_true, ↓reduceIte, Finset.card_insert_of_notMem hm2]
        omega
  have htel_all : ∀ m, ∑ j ∈ Finset.range m, (V j - V (j + 1)) = V 0 - V m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
  let S₁ := (Finset.range k).filter P
  let S₂ := (Finset.range k).filter (fun j ↦ ¬ P j)
  have hcard_sum : S₁.card + S₂.card = k := hcard_all k
  have htel : ∑ j ∈ Finset.range k, (V j - V (j + 1)) = V 0 - V k := htel_all k
  have hsub_sum : (S₁.card : ℝ) * δ ≤ V 0 := by
    have h1 : (S₁.card : ℝ) * δ ≤ ∑ j ∈ S₁, (V j - V (j + 1)) := by
      calc
        (S₁.card : ℝ) * δ = ∑ _j ∈ S₁, δ := by simp [nsmul_eq_mul]
        _ ≤ ∑ j ∈ S₁, (V j - V (j + 1)) :=
          Finset.sum_le_sum fun j hj ↦ by linarith [hcase1 j (Finset.mem_filter.mp hj).2]
    have h2 : ∑ j ∈ S₁, (V j - V (j + 1)) ≤ ∑ j ∈ Finset.range k, (V j - V (j + 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset P (Finset.range k))
        fun j _ _ ↦ sub_nonneg.mpr (hmono j)
    linarith [hV_nn k]
  have hS₁_le : S₁.card ≤ ⌊V 0 / δ⌋₊ :=
    Nat.le_floor ((le_div_iff₀ hδ).mpr hsub_sum)
  have hsub_card : k - ⌊V 0 / δ⌋₊ ≤ S₂.card := by omega
  have hpow : (1 - q) ^ S₂.card ≤ (1 - q) ^ (k - ⌊V 0 / δ⌋₊) :=
    pow_le_pow_of_le_one h1q_nn h1q_le hsub_card
  exact (hind k).trans (mul_le_mul_of_nonneg_right hpow (hV_nn 0))

private lemma exp_nat_mul_eq_pow_real (x : ℝ) (n : ℕ) :
    Real.exp ((n : ℝ) * x) = Real.exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; rw [add_mul, one_mul, Real.exp_add, pow_succ, ih]

private lemma complexity_of_two_regime_rate {V : ℕ → ℝ} {A q ε : ℝ} {K : ℕ}
    (hV0_pos : 0 < V 0) (hA_nn : 0 ≤ A)
    (hq0 : 0 < q) (hq1 : q < 1) (hε : 0 < ε)
    (hmono : ∀ k, V (k + 1) ≤ V k)
    (hrate : ∀ k, V k ≤ (1 - q) ^ (k - ⌊A * V 0⌋₊) * V 0)
    (hK : ⌊A * V 0⌋ + ⌈(1 / q) * Real.log (V 0 / ε)⌉ ≤ (K : ℤ)) :
    V K ≤ ε ∧ V (K + 1) ≤ ε := by
  have h0_all : ∀ m, V m ≤ V 0 := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ihm => exact (hmono m).trans ihm
  have hVK : V K ≤ ε := by
    rcases le_or_gt (V 0) ε with hle | hgt
    · exact (h0_all K).trans hle
    · have hX_nn : 0 ≤ A * V 0 := mul_nonneg hA_nn hV0_pos.le
      have hlog_pos : 0 < Real.log (V 0 / ε) := Real.log_pos ((one_lt_div hε).mpr hgt)
      let Y := (1 / q) * Real.log (V 0 / ε)
      have hY_pos : 0 < Y := by dsimp only [Y]; positivity
      have hfl : ⌊A * V 0⌋ = (⌊A * V 0⌋₊ : ℤ) := (Int.natCast_floor_eq_floor hX_nn).symm
      have hcl : ⌈Y⌉ = (⌈Y⌉₊ : ℤ) := (Int.natCast_ceil_eq_ceil hY_pos.le).symm
      rw [hfl, hcl] at hK
      have hK_nat : ⌊A * V 0⌋₊ + ⌈Y⌉₊ ≤ K := by exact_mod_cast hK
      have hsub : ⌈Y⌉₊ ≤ K - ⌊A * V 0⌋₊ := by omega
      have h1q_nn : 0 ≤ 1 - q := by linarith
      have h1q_le : 1 - q ≤ 1 := by linarith
      have hpow1 : (1 - q) ^ (K - ⌊A * V 0⌋₊) ≤ (1 - q) ^ ⌈Y⌉₊ :=
        pow_le_pow_of_le_one h1q_nn h1q_le hsub
      have h1q_exp : 1 - q ≤ Real.exp (-q) := by
        linarith [Real.add_one_le_exp (-q)]
      have hpow2 : (1 - q) ^ ⌈Y⌉₊ ≤ Real.exp (-(q * (⌈Y⌉₊ : ℝ))) := by
        calc
          (1 - q) ^ ⌈Y⌉₊ ≤ Real.exp (-q) ^ ⌈Y⌉₊ := pow_le_pow_left₀ h1q_nn h1q_exp _
          _ = Real.exp ((⌈Y⌉₊ : ℝ) * (-q)) := (exp_nat_mul_eq_pow_real (-q) ⌈Y⌉₊).symm
          _ = Real.exp (-(q * (⌈Y⌉₊ : ℝ))) := by ring_nf
      have hY_le : Y ≤ (⌈Y⌉₊ : ℝ) := Nat.le_ceil Y
      have hqY : Real.log (V 0 / ε) ≤ q * (⌈Y⌉₊ : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hY_le hq0.le
        dsimp only [Y] at hm
        rwa [show q * (1 / q * Real.log (V 0 / ε)) = Real.log (V 0 / ε) by
          field_simp [hq0.ne']] at hm
      have hexp_le : Real.exp (-(q * (⌈Y⌉₊ : ℝ))) ≤ ε / V 0 := by
        have hneg : -(q * (⌈Y⌉₊ : ℝ)) ≤ Real.log (ε / V 0) := by
          rw [Real.log_div hV0_pos.ne' hε.ne'] at hqY
          rw [Real.log_div hε.ne' hV0_pos.ne']
          linarith
        exact (Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_log (div_pos hε hV0_pos))
      calc
        V K ≤ (1 - q) ^ (K - ⌊A * V 0⌋₊) * V 0 := hrate K
        _ ≤ (ε / V 0) * V 0 :=
          mul_le_mul_of_nonneg_right ((hpow1.trans hpow2).trans hexp_le) hV0_pos.le
        _ = ε := div_mul_cancel₀ ε hV0_pos.ne'
  exact ⟨hVK, (hmono K).trans hVK⟩

end ScalarHelpers

/-! ### Constrained Strongly Monotone Extragradient Convergence -/

section EGStronglyMonotone

/-- Existence and uniqueness of the maximal stepsize scaling $\nu > 0$ satisfying
$1 - 2\nu - \nu^2 e^{2\nu} = 0$ ($\nu \approx 0.36$). -/
theorem existsUnique_nu_eg_stronglyMonotone_one :
    ∃! ν : ℝ, 0 < ν ∧ 1 - 2 * ν - ν ^ 2 * Real.exp (2 * ν) = 0 := by
  simpa [one_mul] using existsUnique_pos_root_linear_sq_exp (a := 2) (b := 1) two_pos zero_lt_one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma nu_lt_one_of_eg_sm_cond {α ν : ℝ} (hν : 0 < ν)
    (hcond : if α = 1 then 0 ≤ 1 - 2 * ν - ν ^ 2 * Real.exp (2 * ν) else 0 ≤ 1 - ν - ν ^ 2) :
    ν < 1 := by
  split_ifs at hcond with hα
  · have hpos : 0 < ν ^ 2 * Real.exp (2 * ν) := by positivity
    linarith
  · have hpos : 0 < ν ^ 2 := sq_pos_of_pos hν
    linarith

/-- Pointwise upper bound $\gamma_{k, \mathrm{EG}} \mu \le \nu$ (when $\alpha = 1$) and
$\gamma_{k, \mathrm{EG}} \mu \le \nu / 2$ (when $\alpha \in (0, 1)$) for $\mu$-strongly monotone
Extragradient iterates on a nontrivial convex set $U$. -/
theorem eg_stronglyMonotone_gamma_mul_mu_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (hnt : U.Nontrivial) {α L₀ L₁ ν μ : ℝ} {F : E → E} {x0 : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hsm : IsStronglyMonotoneOperatorOn U μ F)
    (hμ : 0 < μ) (hx0 : x0 ∈ U) (hν : 0 < ν) (k : ℕ) :
    egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k * μ ≤ if α = 1 then ν else ν / 2 := by
  let xk := egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k
  have hxk : xk ∈ U := egSeq_mem hne hcomp hconv α L₀ L₁ ν F hx0 k
  rw [egGamma_def]
  rcases eq_or_lt_of_le hF.alpha_le_one with rfl | hα
  · simp only [↓reduceIte, egStepsize_of_eq_one rfl]
    have hmu_le := mu_le_of_stronglyMonotone_one hconv hnt hF hsm hxk
    have hden_pos : 0 < L₀ + L₁ * ‖F xk‖ := hμ.trans_le hmu_le
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    exact mul_le_mul_of_nonneg_left hmu_le hν.le
  · simp only [hα.ne, ↓reduceIte, egStepsize_of_ne_one hα.ne]
    have hmu_le := mu_le_of_stronglyMonotone_lt_one hconv hnt hF hα hsm hxk
    have hK₂_nn := l0l1K2_nonneg hα.le hF.L1_nonneg
    have hA_ge : 2 * l0l1K1 α L₁ ≤ egAuxA α L₁ := by
      rw [egAuxA_def]
      have : 0 ≤ (2 : ℝ) ^ (1 - α) * (l0l1K2 α L₁) ^ (1 - α) := by positivity
      linarith
    have hden_ge :
        2 * μ ≤ 2 * l0l1K0 α L₀ + egAuxA α L₁ * ‖F xk‖ ^ α := by
      have hf_nn : 0 ≤ ‖F xk‖ ^ α := by positivity
      nlinarith
    have hden_pos : 0 < 2 * l0l1K0 α L₀ + egAuxA α L₁ * ‖F xk‖ ^ α := by linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos two_pos]
    nlinarith

/-- Single-step contraction $\|x_{k+1} - x^*\|^2 \le (1 - \gamma_k \mu) \|x_k - x^*\|^2$ for
Extragradient on $\mu$-strongly monotone $\alpha$-symmetric $(L_0, L_1)$-Lipschitz variational
inequalities. -/
theorem eg_stronglyMonotone_norm_sub_sq_succ_le {U : Set E} (hne : U.Nonempty)
    (hcomp : IsComplete U) (hconv : Convex ℝ U) (hnt : U.Nontrivial)
    {α L₀ L₁ ν μ : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hsm : IsStronglyMonotoneOperatorOn U μ F)
    (hμ : 0 < μ) (hx0 : x0 ∈ U) (hxStar : IsVariationalInequalitySol U F xStar) (hν : 0 < ν)
    (hν_cond : if α = 1 then 0 ≤ 1 - 2 * ν - ν ^ 2 * Real.exp (2 * ν) else 0 ≤ 1 - ν - ν ^ 2)
    (k : ℕ) :
    ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 (k + 1) - xStar‖ ^ 2 ≤
      (1 - egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k * μ) *
        ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar‖ ^ 2 := by
  have hν1 : ν < 1 := nu_lt_one_of_eg_sm_cond hν hν_cond
  have hd := eg_descent hne hcomp hconv hF hsm hμ.le hx0 hxStar.mem hν hν1 zero_lt_one k
  let γk := egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k
  have hγ_nn : 0 ≤ γk :=
    egGamma_nonneg hne hcomp hconv hF.alpha_le_one hF.L0_nonneg hF.L1_nonneg hν.le F x0 k
  have hvi : 0 ≤ 2 * γk * ⟪F xStar, egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar⟫ :=
    mul_nonneg (mul_nonneg zero_le_two hγ_nn)
      (hxStar.inner_nonneg (egExtrap_mem U hne hcomp hconv α L₀ L₁ ν F x0 k))
  have hgmu := eg_stronglyMonotone_gamma_mul_mu_le hne hcomp hconv hnt hF hsm hμ hx0 hν k
  have hcoeff_nn : 0 ≤ 1 - cNu α ν ^ 2 - 2 * γk * μ := by
    rcases eq_or_lt_of_le hF.alpha_le_one with rfl | hα
    · simp only [↓reduceIte] at hν_cond hgmu
      rw [cNu_one_sq_eq]
      linarith
    · simp only [hα.ne, ↓reduceIte] at hν_cond hgmu
      rw [cNu_of_ne_one hα.ne]
      linarith
  have hhalf_nn :
      0 ≤ (1 - cNu α ν ^ 2 - 2 * γk * μ) *
        ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 :=
    mul_nonneg hcoeff_nn (sq_nonneg _)
  have h1 : 1 - 2 * γk * μ / (1 + 1) = 1 - γk * μ := by ring
  have h2 : 1 - cNu α ν ^ 2 - 2 * γk * μ / 1 = 1 - cNu α ν ^ 2 - 2 * γk * μ := by ring
  change ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 (k + 1) - xStar‖ ^ 2 ≤
    (1 - 2 * γk * μ / (1 + 1)) * ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar‖ ^ 2 -
      (1 - cNu α ν ^ 2 - 2 * γk * μ / 1) *
        ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 -
      2 * γk * ⟪F xStar, egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar⟫ at hd
  rw [h1, h2] at hd
  linarith

/-- Boundedness $\|x_k - x^*\| \le \|x_0 - x^*\|$ of Extragradient iterates on $\mu$-strongly
monotone $\alpha$-symmetric $(L_0, L_1)$-Lipschitz variational inequalities. -/
theorem eg_stronglyMonotone_norm_sub_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (hnt : U.Nontrivial) {α L₀ L₁ ν μ : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hsm : IsStronglyMonotoneOperatorOn U μ F)
    (hμ : 0 < μ) (hx0 : x0 ∈ U) (hxStar : IsVariationalInequalitySol U F xStar) (hν : 0 < ν)
    (hν_cond : if α = 1 then 0 ≤ 1 - 2 * ν - ν ^ 2 * Real.exp (2 * ν) else 0 ≤ 1 - ν - ν ^ 2)
    (k : ℕ) :
    ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar‖ ≤ ‖x0 - xStar‖ := by
  have hsq : ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar‖ ^ 2 ≤ ‖x0 - xStar‖ ^ 2 := by
    induction k with
    | zero => simp
    | succ m ihm =>
      have hstep :=
        eg_stronglyMonotone_norm_sub_sq_succ_le hne hcomp hconv hnt hF hsm hμ hx0 hxStar hν
          hν_cond m
      have hγ_nn :=
        egGamma_nonneg hne hcomp hconv hF.alpha_le_one hF.L0_nonneg hF.L1_nonneg hν.le F x0 m
      have hle1 : 1 - egGamma U hne hcomp hconv α L₀ L₁ ν F x0 m * μ ≤ 1 := by
        nlinarith
      exact hstep.trans ((mul_le_of_le_one_left (sq_nonneg _) hle1).trans ihm)
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

private lemma egLowerGamma_le_egGamma_of_sm {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (hnt : U.Nontrivial) {α L₀ L₁ ν μ : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hsm : IsStronglyMonotoneOperatorOn U μ F)
    (hμ : 0 < μ) (hx0 : x0 ∈ U) (hxStar : xStar ∈ U) (hν : 0 < ν)
    (hbdd : ∀ k, ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar‖ ≤ ‖x0 - xStar‖) (k : ℕ) :
    egLowerGamma α L₀ L₁ ν F x0 xStar ≤ egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k := by
  rcases eq_or_lt_of_le hF.L1_nonneg with hL₁0 | hL₁_pos
  · subst hL₁0
    rw [egGamma_def]
    rcases eq_or_lt_of_le hF.alpha_le_one with rfl | hα
    · rw [egLowerGamma_of_eq_one rfl, egStepsize_of_eq_one rfl]
      simp
    · rw [egLowerGamma_of_ne_one hα.ne, egStepsize_of_ne_one hα.ne]
      have h1α : 0 < 1 - α := sub_pos.mpr hα
      have hinv : 0 < 1 / (1 - α) := one_div_pos.mpr h1α
      have hk1 : l0l1K1 α 0 = 0 := by simp [l0l1K1_def]
      have hk2 : l0l1K2 α 0 = 0 := by
        rw [l0l1K2_eq_one_div_sub hF.alpha_pos, Real.zero_rpow hinv.ne']
        ring
      have hA0 : egAuxA α 0 = 0 := by
        rw [egAuxA_def, hk1, hk2, Real.zero_rpow h1α.ne']
        ring
      simp [hA0]
  · exact eg_stepsize_lower_bound_of_stronglyMonotone hne hcomp hconv hnt hF hsm hμ hx0 hxStar
      hL₁_pos hν hbdd k

/-- Linear convergence $\|x_k - x^*\|^2 \le (1 - \underline{\gamma} \mu)^k \|x_0 - x^*\|^2$ of the
Extragradient method on constrained $\mu$-strongly monotone $\alpha$-symmetric
$(L_0, L_1)$-Lipschitz variational inequalities using $\mu$-agnostic adaptive stepsizes. -/
theorem eg_stronglyMonotone_convergence {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (hnt : U.Nontrivial) {α L₀ L₁ ν μ : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hsm : IsStronglyMonotoneOperatorOn U μ F)
    (hμ : 0 < μ) (hx0 : x0 ∈ U) (hxStar : IsVariationalInequalitySol U F xStar) (hν : 0 < ν)
    (hν_cond : if α = 1 then 0 ≤ 1 - 2 * ν - ν ^ 2 * Real.exp (2 * ν) else 0 ≤ 1 - ν - ν ^ 2)
    (k : ℕ) :
    ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar‖ ^ 2 ≤
      (1 - egLowerGamma α L₀ L₁ ν F x0 xStar * μ) ^ k * ‖x0 - xStar‖ ^ 2 := by
  have hν1 : ν < 1 := nu_lt_one_of_eg_sm_cond hν hν_cond
  have hbdd :=
    eg_stronglyMonotone_norm_sub_le hne hcomp hconv hnt hF hsm hμ hx0 hxStar hν hν_cond
  have hγ_lb : ∀ j, egLowerGamma α L₀ L₁ ν F x0 xStar ≤
      egGamma U hne hcomp hconv α L₀ L₁ ν F x0 j :=
    egLowerGamma_le_egGamma_of_sm hne hcomp hconv hnt hF hsm hμ hx0 hxStar.mem hν hbdd
  have hgmu0 := eg_stronglyMonotone_gamma_mul_mu_le hne hcomp hconv hnt hF hsm hμ hx0 hν 0
  have hγ0_mu_lt : egGamma U hne hcomp hconv α L₀ L₁ ν F x0 0 * μ < 1 := by
    split_ifs at hgmu0 <;> linarith
  have hug_mu_le :
      egLowerGamma α L₀ L₁ ν F x0 xStar * μ ≤
        egGamma U hne hcomp hconv α L₀ L₁ ν F x0 0 * μ :=
    mul_le_mul_of_nonneg_right (hγ_lb 0) hμ.le
  have hr_nn : 0 ≤ 1 - egLowerGamma α L₀ L₁ ν F x0 xStar * μ := by linarith
  have hstep : ∀ j,
      ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 (j + 1) - xStar‖ ^ 2 ≤
        (1 - egLowerGamma α L₀ L₁ ν F x0 xStar * μ) *
          ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 j - xStar‖ ^ 2 := fun j ↦ by
    have hs :=
      eg_stronglyMonotone_norm_sub_sq_succ_le hne hcomp hconv hnt hF hsm hμ hx0 hxStar hν
        hν_cond j
    have hle_r :
        1 - egGamma U hne hcomp hconv α L₀ L₁ ν F x0 j * μ ≤
          1 - egLowerGamma α L₀ L₁ ν F x0 xStar * μ := by
      nlinarith [hγ_lb j]
    exact hs.trans (mul_le_mul_of_nonneg_right hle_r (sq_nonneg _))
  simpa using geom_unroll
    (V := fun j ↦ ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 j - xStar‖ ^ 2) hr_nn hstep k

end EGStronglyMonotone

/-! ### Unconstrained $1$-Symmetric Strongly Monotone Extragradient Refinement -/

section EGUnconstrainedStronglyMonotone

/-- Existence and uniqueness of the stepsize parameter $\nu > 0$ satisfying
$1 - 4\nu - 2\nu^2 e^{2\nu} = 0$ ($\nu \approx 0.21$). -/
theorem existsUnique_nu_eg_stronglyMonotone_unconstrained :
    ∃! ν : ℝ, 0 < ν ∧ 1 - 4 * ν - 2 * ν ^ 2 * Real.exp (2 * ν) = 0 :=
  existsUnique_pos_root_linear_sq_exp (by norm_num) two_pos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Nontrivial E]

omit [CompleteSpace E] in
private lemma mu_le_L0_unconstrained_one {L₀ L₁ μ : ℝ} {F : E → E} {xStar : E}
    (hF : IsL0L1LipschitzOn Set.univ 1 L₀ L₁ F)
    (hsm : IsStronglyMonotoneOperatorOn Set.univ μ F)
    (hxStar : IsVariationalInequalitySol Set.univ F xStar) :
    μ ≤ L₀ := by
  have hnt : (Set.univ : Set E).Nontrivial := Set.nontrivial_univ
  have h := mu_le_of_stronglyMonotone_one convex_univ hnt hF hsm (Set.mem_univ xStar)
  rw [isVariationalInequalitySol_univ_iff.mp hxStar, norm_zero, mul_zero, add_zero] at h
  exact h

/-- Refined single-step unconstrained descent
$\|x_{k+1} - x^*\|^2 \le (1 - \gamma_k \mu)\|x_k - x^*\|^2 - \frac{1}{2}\gamma_k^2 \|F(x_k)\|^2$
for $1$-symmetric $\mu$-strongly monotone Extragradient when $1 - 4\nu - 2\nu^2 e^{2\nu} = 0$. -/
theorem eg_stronglyMonotone_unconstrained_step {L₀ L₁ ν μ : ℝ} {F : E → E} {xStar : E}
    (hF : IsL0L1LipschitzOn Set.univ 1 L₀ L₁ F)
    (hsm : IsStronglyMonotoneOperatorOn Set.univ μ F) (hμ : 0 < μ)
    (hxStar : IsVariationalInequalitySol Set.univ F xStar)
    (hν_pos : 0 < ν) (hν_eq : 1 - 4 * ν - 2 * ν ^ 2 * Real.exp (2 * ν) = 0)
    (x0 : E) (k : ℕ) :
    ‖egSeq Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ 1 L₀ L₁ ν F x0
        (k + 1) - xStar‖ ^ 2 ≤
      (1 - egGamma Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
          1 L₀ L₁ ν F x0 k * μ) *
        ‖egSeq Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
          1 L₀ L₁ ν F x0 k - xStar‖ ^ 2 -
      (1 / 2) *
        egGamma Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
          1 L₀ L₁ ν F x0 k ^ 2 *
        ‖F (egSeq Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
          1 L₀ L₁ ν F x0 k)‖ ^ 2 := by
  let hne : (Set.univ : Set E).Nonempty := Set.univ_nonempty
  let hcomp : IsComplete (Set.univ : Set E) := isClosed_univ.isComplete
  let hconv : Convex ℝ (Set.univ : Set E) := convex_univ
  have hnt : (Set.univ : Set E).Nontrivial := Set.nontrivial_univ
  have hν1 : ν < 1 := by
    have : 0 < 2 * ν ^ 2 * Real.exp (2 * ν) := by positivity
    linarith
  have hd := eg_descent hne hcomp hconv hF hsm hμ.le (Set.mem_univ x0) hxStar.mem hν_pos hν1
    zero_lt_one k
  let xk := egSeq Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k
  let γk := egGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k
  have hγ_nn : 0 ≤ γk :=
    egGamma_nonneg hne hcomp hconv le_rfl hF.L0_nonneg hF.L1_nonneg hν_pos.le F x0 k
  have hF0 : F xStar = 0 := isVariationalInequalitySol_univ_iff.mp hxStar
  have hgmu : γk * μ ≤ ν := by
    simpa using eg_stronglyMonotone_gamma_mul_mu_le hne hcomp hconv hnt hF hsm hμ
      (Set.mem_univ x0) hν_pos k
  have hhalf_eq :
      ‖xk - egExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k‖ ^ 2 = γk ^ 2 * ‖F xk‖ ^ 2 := by
    rw [egExtrap_def, hilbertProjection_univ_eq, sub_sub_cancel, norm_smul,
      Real.norm_of_nonneg hγ_nn, mul_pow]
  have hcoeff : 1 / 2 ≤ 1 - cNu 1 ν ^ 2 - 2 * γk * μ := by
    rw [cNu_one_sq_eq]; linarith
  have h1 : 1 - 2 * γk * μ / (1 + 1) = 1 - γk * μ := by ring
  have h2 : 1 - cNu 1 ν ^ 2 - 2 * γk * μ / 1 = 1 - cNu 1 ν ^ 2 - 2 * γk * μ := by ring
  change ‖egSeq Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 (k + 1) - xStar‖ ^ 2 ≤
    (1 - 2 * γk * μ / (1 + 1)) * ‖xk - xStar‖ ^ 2 -
      (1 - cNu 1 ν ^ 2 - 2 * γk * μ / 1) *
        ‖xk - egExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k‖ ^ 2 -
      2 * γk * ⟪F xStar, egExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k - xStar⟫ at hd
  rw [h1, h2, hhalf_eq, hF0, inner_zero_left, mul_zero, sub_zero] at hd
  have hprod : (1 / 2) * (γk ^ 2 * ‖F xk‖ ^ 2) ≤
      (1 - cNu 1 ν ^ 2 - 2 * γk * μ) * (γk ^ 2 * ‖F xk‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hcoeff (by positivity)
  linarith

/-- Two-regime unconstrained Extragradient rate
$\|x_k - x^*\|^2 \le \left(1 - \frac{\nu \mu}{2 L_0}\right)^{k - \lfloor \frac{8 L_1^2}{\nu^2}
\|x_0 - x^*\|^2 \rfloor_+} \|x_0 - x^*\|^2$ without exponential dependence on $\|x_0 - x^*\|$. -/
theorem eg_stronglyMonotone_unconstrained_rate {L₀ L₁ ν μ : ℝ} {F : E → E} {xStar : E}
    (hF : IsL0L1LipschitzOn Set.univ 1 L₀ L₁ F)
    (hsm : IsStronglyMonotoneOperatorOn Set.univ μ F) (hμ : 0 < μ)
    (hxStar : IsVariationalInequalitySol Set.univ F xStar)
    (hν_pos : 0 < ν) (hν_eq : 1 - 4 * ν - 2 * ν ^ 2 * Real.exp (2 * ν) = 0)
    (x0 : E) (k : ℕ) :
    ‖egSeq Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ 1 L₀ L₁ ν F x0 k -
        xStar‖ ^ 2 ≤
      (1 - ν * μ / (2 * L₀)) ^ (k - ⌊(8 * L₁ ^ 2 / ν ^ 2) * ‖x0 - xStar‖ ^ 2⌋₊) *
        ‖x0 - xStar‖ ^ 2 := by
  let hne : (Set.univ : Set E).Nonempty := Set.univ_nonempty
  let hcomp : IsComplete (Set.univ : Set E) := isClosed_univ.isComplete
  let hconv : Convex ℝ (Set.univ : Set E) := convex_univ
  have hL₀_ge_mu : μ ≤ L₀ := mu_le_L0_unconstrained_one hF hsm hxStar
  have hL₀_pos : 0 < L₀ := hμ.trans_le hL₀_ge_mu
  have hν_lt_quarter : ν < 1 / 4 := by
    have : 0 < 2 * ν ^ 2 * Real.exp (2 * ν) := by positivity
    linarith
  let q := ν * μ / (2 * L₀)
  obtain ⟨hq0, hq1⟩ := step_rate_bounds hν_pos hν_lt_quarter hμ hL₀_ge_mu
  let V : ℕ → ℝ := fun j ↦
    ‖egSeq Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j - xStar‖ ^ 2
  have hV0 : V 0 = ‖x0 - xStar‖ ^ 2 := by simp [V]
  have hmono : ∀ j, V (j + 1) ≤ V j := fun j ↦ by
    have hs := eg_stronglyMonotone_unconstrained_step hF hsm hμ hxStar hν_pos hν_eq x0 j
    have hγ_nn :=
      egGamma_nonneg hne hcomp hconv le_rfl hF.L0_nonneg hF.L1_nonneg hν_pos.le F x0 j
    have h1 : 0 ≤ egGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j * μ * V j := by
      dsimp only [V]; positivity
    have h2 : 0 ≤ (1 / 2) * egGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j ^ 2 *
        ‖F (egSeq Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j)‖ ^ 2 := by positivity
    dsimp only [V] at hs ⊢
    linarith
  have hcase2 : ∀ j, L₁ * ‖F (egSeq Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j)‖ ≤ L₀ →
      V (j + 1) ≤ (1 - q) * V j := fun j hj ↦ by
    have hs := eg_stronglyMonotone_unconstrained_step hF hsm hμ hxStar hν_pos hν_eq x0 j
    let xj := egSeq Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j
    have hden_pos : 0 < L₀ + L₁ * ‖F xj‖ := by have := hF.L1_nonneg; positivity
    have hγ_ge : ν / (2 * L₀) ≤ egGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j := by
      rw [egGamma_def, egStepsize_of_eq_one rfl]
      exact div_le_div_of_nonneg_left hν_pos.le hden_pos (by linarith)
    have hle_r : 1 - egGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j * μ ≤ 1 - q := by
      dsimp only [q]
      have hm := mul_le_mul_of_nonneg_right hγ_ge hμ.le
      rw [div_mul_eq_mul_div] at hm
      linarith
    have hsq_nn : 0 ≤ (1 / 2) * egGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j ^ 2 *
        ‖F xj‖ ^ 2 := by positivity
    dsimp only [V] at hs ⊢
    exact (by linarith : V (j + 1) ≤
      (1 - egGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j * μ) * V j).trans
      (mul_le_mul_of_nonneg_right hle_r (sq_nonneg _))
  rcases eq_or_lt_of_le hF.L1_nonneg with hL₁0 | hL₁_pos
  · subst hL₁0
    have hstep_all : ∀ j, V (j + 1) ≤ (1 - q) * V j := fun j ↦
      hcase2 j (by simp [hL₀_pos.le])
    have hun := geom_unroll (by linarith) hstep_all k
    simpa [V, hV0] using hun
  · let δ := ν ^ 2 / (8 * L₁ ^ 2)
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    let P : ℕ → Prop := fun j ↦
      L₀ < L₁ * ‖F (egSeq Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j)‖
    have hcase1 : ∀ j, P j → V (j + 1) ≤ V j - δ := fun j hj ↦ by
      dsimp only [P] at hj
      have hs := eg_stronglyMonotone_unconstrained_step hF hsm hμ hxStar hν_pos hν_eq x0 j
      let xj := egSeq Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j
      have hFx_pos : 0 < ‖F xj‖ := by
        by_contra! h0
        have : ‖F xj‖ = 0 := le_antisymm h0 (norm_nonneg _)
        rw [this, mul_zero] at hj; linarith
      have hden_pos : 0 < L₀ + L₁ * ‖F xj‖ := by positivity
      have hγF_ge : ν / (2 * L₁) ≤
          egGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j * ‖F xj‖ := by
        rw [egGamma_def, egStepsize_of_eq_one rfl, div_mul_eq_mul_div,
          div_le_div_iff₀ (by positivity) hden_pos]
        nlinarith
      have hsq_ge : δ ≤ (1 / 2) *
          egGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j ^ 2 * ‖F xj‖ ^ 2 := by
        have hmul := mul_self_le_mul_self (by positivity) hγF_ge
        dsimp only [δ]
        have hlhs : (ν / (2 * L₁)) * (ν / (2 * L₁)) = ν ^ 2 / (4 * L₁ ^ 2) := by
          field_simp [hL₁_pos.ne']; ring
        rw [hlhs] at hmul
        have hrhs : (egGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j * ‖F xj‖) *
            (egGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j * ‖F xj‖) =
            egGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j ^ 2 * ‖F xj‖ ^ 2 := by ring
        rw [hrhs] at hmul
        have hhalf := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        linarith [show (1 / 2 : ℝ) * (ν ^ 2 / (4 * L₁ ^ 2)) = ν ^ 2 / (8 * L₁ ^ 2) by ring]
      have hγ_nn :=
        egGamma_nonneg hne hcomp hconv le_rfl hF.L0_nonneg hL₁_pos.le hν_pos.le F x0 j
      have h1 : 0 ≤ egGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j * μ * V j := by
        dsimp only [V]; positivity
      dsimp only [V] at hs ⊢
      linarith
    have htr := two_regime_rate (V := V) (P := P) (q := q) (fun j ↦ sq_nonneg _) hδ_pos hq0 hq1
      hmono hcase1 (fun j hj ↦ hcase2 j (le_of_not_gt hj)) k
    have hdiv_eq : V 0 / δ = (8 * L₁ ^ 2 / ν ^ 2) * ‖x0 - xStar‖ ^ 2 := by
      rw [hV0]; dsimp only [δ]; field_simp [hν_pos.ne', hL₁_pos.ne']
    rwa [hdiv_eq, hV0] at htr

/-- Unconstrained iteration complexity bound without exponential dependence on $\|x_0 - x^*\|$
for $1$-symmetric $\mu$-strongly monotone Extragradient when $1 - 4\nu - 2\nu^2 e^{2\nu} = 0$:
whenever $x_0 \neq x^*$, $\varepsilon > 0$, and
$\lfloor \frac{8 L_1^2}{\nu^2} \|x_0 - x^*\|^2 \rfloor +
\lceil \frac{2 L_0}{\nu \mu} \log \frac{\|x_0 - x^*\|^2}{\varepsilon} \rceil \le K$, both
$\|x_K - x^*\|^2 \le \varepsilon$ and $\|x_{K+1} - x^*\|^2 \le \varepsilon$ hold. -/
theorem eg_stronglyMonotone_unconstrained_complexity {L₀ L₁ ν μ ε : ℝ} {F : E → E}
    {x0 xStar : E} {K : ℕ}
    (hF : IsL0L1LipschitzOn Set.univ 1 L₀ L₁ F)
    (hsm : IsStronglyMonotoneOperatorOn Set.univ μ F) (hμ : 0 < μ)
    (hxStar : IsVariationalInequalitySol Set.univ F xStar)
    (hν_pos : 0 < ν) (hν_eq : 1 - 4 * ν - 2 * ν ^ 2 * Real.exp (2 * ν) = 0)
    (hx0 : x0 ≠ xStar) (hε : 0 < ε)
    (hK : ⌊(8 * L₁ ^ 2 / ν ^ 2) * ‖x0 - xStar‖ ^ 2⌋ +
        ⌈(2 * L₀ / (ν * μ)) * Real.log (‖x0 - xStar‖ ^ 2 / ε)⌉ ≤ (K : ℤ)) :
    ‖egSeq Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ 1 L₀ L₁ ν F x0 K -
        xStar‖ ^ 2 ≤ ε ∧
      ‖egSeq Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ 1 L₀ L₁ ν F x0
          (K + 1) - xStar‖ ^ 2 ≤ ε := by
  let hne : (Set.univ : Set E).Nonempty := Set.univ_nonempty
  let hcomp : IsComplete (Set.univ : Set E) := isClosed_univ.isComplete
  let hconv : Convex ℝ (Set.univ : Set E) := convex_univ
  have hnt : (Set.univ : Set E).Nontrivial := Set.nontrivial_univ
  have hL₀_ge_mu : μ ≤ L₀ := mu_le_L0_unconstrained_one hF hsm hxStar
  have hL₀_pos : 0 < L₀ := hμ.trans_le hL₀_ge_mu
  have hν_lt_quarter : ν < 1 / 4 := by
    have : 0 < 2 * ν ^ 2 * Real.exp (2 * ν) := by positivity
    linarith
  let q := ν * μ / (2 * L₀)
  obtain ⟨hq0, hq1⟩ := step_rate_bounds hν_pos hν_lt_quarter hμ hL₀_ge_mu
  let V : ℕ → ℝ := fun j ↦
    ‖egSeq Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j - xStar‖ ^ 2
  have hV0 : V 0 = ‖x0 - xStar‖ ^ 2 := by simp [V]
  have hV0_pos : 0 < V 0 := by
    rw [hV0]; exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx0))
  have hν_cond : 0 ≤ 1 - 2 * ν - ν ^ 2 * Real.exp (2 * ν) := by linarith
  have hmono : ∀ j, V (j + 1) ≤ V j := fun j ↦ by
    have hs := eg_stronglyMonotone_norm_sub_sq_succ_le hne hcomp hconv hnt hF hsm hμ
      (Set.mem_univ x0) hxStar hν_pos (by simp [hν_cond]) j
    have hγ_nn :=
      egGamma_nonneg hne hcomp hconv le_rfl hF.L0_nonneg hF.L1_nonneg hν_pos.le F x0 j
    exact hs.trans (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith))
  have hrate : ∀ j, V j ≤ (1 - q) ^ (j - ⌊(8 * L₁ ^ 2 / ν ^ 2) * V 0⌋₊) * V 0 := fun j ↦ by
    rw [hV0]
    exact eg_stronglyMonotone_unconstrained_rate hF hsm hμ hxStar hν_pos hν_eq x0 j
  have h1q_inv : 1 / q = 2 * L₀ / (ν * μ) := by
    dsimp only [q]; field_simp [hν_pos.ne', hμ.ne', hL₀_pos.ne']
  have hK' : ⌊(8 * L₁ ^ 2 / ν ^ 2) * V 0⌋ + ⌈(1 / q) * Real.log (V 0 / ε)⌉ ≤ (K : ℤ) := by
    rwa [hV0, h1q_inv]
  exact complexity_of_two_regime_rate (V := V) (A := 8 * L₁ ^ 2 / ν ^ 2) (q := q)
    hV0_pos (by positivity) hq0 hq1 hε hmono hrate hK'

end EGUnconstrainedStronglyMonotone

/-! ### Constrained Strongly Monotone Past Extragradient Convergence -/

section PEGStronglyMonotone

/-- Existence and uniqueness of the maximal stepsize scaling $\nu > 0$ satisfying
$1 - 2\nu - 4\nu^2 e^{2\nu} = 0$ ($\nu \approx 0.26$). -/
theorem existsUnique_nu_peg_stronglyMonotone_one :
    ∃! ν : ℝ, 0 < ν ∧ 1 - 2 * ν - 4 * ν ^ 2 * Real.exp (2 * ν) = 0 :=
  existsUnique_pos_root_linear_sq_exp two_pos (by norm_num)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise upper bound $\gamma_{k, \mathrm{PEG}} \mu \le \nu$ for $\mu$-strongly monotone Past
Extragradient iterates on a nontrivial convex set $U$. -/
theorem peg_stronglyMonotone_gamma_mul_mu_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (hnt : U.Nontrivial) {α L₀ L₁ ν μ : ℝ} {F : E → E} {x0 : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hL₁ : 0 < L₁)
    (hsm : IsStronglyMonotoneOperatorOn U μ F) (hμ : 0 < μ)
    (hx0 : x0 ∈ U) (hν : 0 < ν) (k : ℕ) :
    pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k * μ ≤ ν := by
  let xk := pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k
  let xPrev := pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k
  have hxPrev : xPrev ∈ U := pegPrevExtrap_mem hne hcomp hconv α L₀ L₁ ν F hx0 k
  rw [pegGamma_def]
  rcases eq_or_lt_of_le hF.alpha_le_one with rfl | hα
  · rw [pegStepsize_of_eq_one rfl]
    have hmu_le := mu_le_of_stronglyMonotone_one hconv hnt hF hsm hxPrev
    have hd0_pos : 0 < L₀ + L₁ * ‖F xPrev‖ := hμ.trans_le hmu_le
    have hexp_ge : 1 ≤ Real.exp (L₁ * ‖xk - xPrev‖) := Real.one_le_exp (by positivity)
    have hden_ge : μ ≤ (L₀ + L₁ * ‖F xPrev‖) * Real.exp (L₁ * ‖xk - xPrev‖) :=
      hmu_le.trans (le_mul_of_one_le_right hd0_pos.le hexp_ge)
    have hden_pos : 0 < (L₀ + L₁ * ‖F xPrev‖) * Real.exp (L₁ * ‖xk - xPrev‖) :=
      hμ.trans_le hden_ge
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    exact mul_le_mul_of_nonneg_left hden_ge hν.le
  · rw [pegStepsize_of_ne_one hα.ne]
    have hmu_le := mu_le_of_stronglyMonotone_lt_one hconv hnt hF hα hsm hxPrev
    have hK₁_pos := l0l1K1_pos α hL₁
    have hK₂_nn := l0l1K2_nonneg hα.le hL₁.le
    have hs_nn : 0 ≤ pegAuxS α L₁ ν F xk xPrev := by rw [pegAuxS_def]; positivity
    have hterm3_nn : 0 ≤ l0l1K2 α L₁ * (pegAuxS α L₁ ν F xk xPrev) ^ l0l1Exp α := by positivity
    have hden_ge :
        μ ≤ l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xPrev‖ ^ α +
          l0l1K2 α L₁ * (pegAuxS α L₁ ν F xk xPrev) ^ l0l1Exp α := by linarith
    have hden_pos : 0 < l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xPrev‖ ^ α +
        l0l1K2 α L₁ * (pegAuxS α L₁ ν F xk xPrev) ^ l0l1Exp α := hμ.trans_le hden_ge
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    exact mul_le_mul_of_nonneg_left hden_ge hν.le

/-- Single-step Past Extragradient Lyapunov descent
$R_{k+1}(x^*) \le (1 - \gamma_k \mu) R_k(x^*) - (1 - 2\nu - 4 C_\nu^2) \|x_k - \hat{x}_k\|^2 -
(1 - \nu - 4 C_\nu^2) \|x_k - \hat{x}_{k-1}\|^2$ for $\mu$-strongly monotone operators. -/
theorem peg_stronglyMonotone_lyapunov_succ_le {U : Set E} (hne : U.Nonempty)
    (hcomp : IsComplete U) (hconv : Convex ℝ U) (hnt : U.Nontrivial)
    {α L₀ L₁ ν μ : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hL₁ : 0 < L₁)
    (hsm : IsStronglyMonotoneOperatorOn U μ F) (hμ : 0 < μ)
    (hx0 : x0 ∈ U) (hxStar : IsVariationalInequalitySol U F xStar) (hν : 0 < ν) (k : ℕ) :
    pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar (k + 1) ≤
      (1 - pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k * μ) *
        pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar k -
      (1 - 2 * ν - 4 * cNu α ν ^ 2) *
        ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 -
      (1 - ν - 4 * cNu α ν ^ 2) *
        ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 := by
  have hd := peg_descent hne hcomp hconv hF hL₁ hsm hμ.le hx0 hxStar.mem hν zero_lt_one k
  let γk := pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k
  have hγ_nn : 0 ≤ γk :=
    pegGamma_nonneg hne hcomp hconv hF.alpha_le_one hF.L0_nonneg hL₁.le hν.le F x0 k
  have hvi : 0 ≤ 2 * γk * ⟪F xStar, pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar⟫ :=
    mul_nonneg (mul_nonneg zero_le_two hγ_nn)
      (hxStar.inner_nonneg (pegExtrap_mem U hne hcomp hconv α L₀ L₁ ν F x0 k))
  have hgmu := peg_stronglyMonotone_gamma_mul_mu_le hne hcomp hconv hnt hF hL₁ hsm hμ hx0 hν k
  have h1 : 1 - 2 * γk * μ / (1 + 1) = 1 - γk * μ := by ring
  have h2 : 1 - 4 * cNu α ν ^ 2 - 2 * γk * μ / 1 = 1 - 4 * cNu α ν ^ 2 - 2 * γk * μ := by ring
  have h3 : 4 * cNu α ν ^ 2 - 1 + 2 * γk * μ / (1 + 1) = 4 * cNu α ν ^ 2 - 1 + γk * μ := by ring
  change pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar (k + 1) ≤
    (1 - 2 * γk * μ / (1 + 1)) * pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar k -
      (1 - 4 * cNu α ν ^ 2 - 2 * γk * μ / 1) *
        ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 +
      (4 * cNu α ν ^ 2 - 1 + 2 * γk * μ / (1 + 1)) *
        ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 -
      2 * γk * ⟪F xStar, pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar⟫ at hd
  rw [h1, h2, h3] at hd
  have ht1 : (1 - 2 * ν - 4 * cNu α ν ^ 2) *
      ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
        pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 ≤
      (1 - 4 * cNu α ν ^ 2 - 2 * γk * μ) *
        ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have ht2 : (4 * cNu α ν ^ 2 - 1 + γk * μ) *
      ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
        pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 ≤
      -(1 - ν - 4 * cNu α ν ^ 2) *
        ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- Uniform Lyapunov bound $R_k(x^*) \le R_0(x^*)$ for Past Extragradient iterates on
$\mu$-strongly monotone $\alpha$-symmetric $(L_0, L_1)$-Lipschitz variational inequalities when
$1 - 2\nu - 4 C_\nu^2 \ge 0$. -/
theorem peg_stronglyMonotone_lyapunov_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (hnt : U.Nontrivial) {α L₀ L₁ ν μ : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hL₁ : 0 < L₁)
    (hsm : IsStronglyMonotoneOperatorOn U μ F) (hμ : 0 < μ)
    (hx0 : x0 ∈ U) (hxStar : IsVariationalInequalitySol U F xStar)
    (hν : 0 < ν) (hν_cond : 0 ≤ 1 - 2 * ν - 4 * cNu α ν ^ 2) (k : ℕ) :
    pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar k ≤
      pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar 0 := by
  induction k with
  | zero => exact le_rfl
  | succ m ihm =>
    have hs := peg_stronglyMonotone_lyapunov_succ_le hne hcomp hconv hnt hF hL₁ hsm hμ hx0 hxStar
      hν m
    have ht1 : 0 ≤ (1 - 2 * ν - 4 * cNu α ν ^ 2) *
        ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 m -
          pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 m‖ ^ 2 :=
      mul_nonneg hν_cond (sq_nonneg _)
    have ht2 : 0 ≤ (1 - ν - 4 * cNu α ν ^ 2) *
        ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 m -
          pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 m‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hγ_nn :=
      pegGamma_nonneg hne hcomp hconv hF.alpha_le_one hF.L0_nonneg hL₁.le hν.le F x0 m
    have hR_nn : 0 ≤ pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar m := by
      rw [pegLyapunov_def]; positivity
    have hstep1 : pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar (m + 1) ≤
        (1 - pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 m * μ) *
          pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar m := by linarith
    exact hstep1.trans ((mul_le_of_le_one_left hR_nn (by nlinarith)).trans ihm)

/-- Linear Lyapunov convergence $R_k(x^*) \le (1 - \underline{\gamma} \mu)^k R_0(x^*)$ of the Past
Extragradient method on constrained $\mu$-strongly monotone $\alpha$-symmetric
$(L_0, L_1)$-Lipschitz variational inequalities using $\mu$-agnostic adaptive stepsizes when
$1 - 2\nu - 4 C_\nu^2 \ge 0$. -/
theorem peg_stronglyMonotone_convergence {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) (hnt : U.Nontrivial) {α L₀ L₁ ν μ : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hL₁ : 0 < L₁)
    (hsm : IsStronglyMonotoneOperatorOn U μ F) (hμ : 0 < μ)
    (hx0 : x0 ∈ U) (hxStar : IsVariationalInequalitySol U F xStar)
    (hν : 0 < ν) (hν_cond : 0 ≤ 1 - 2 * ν - 4 * cNu α ν ^ 2) (k : ℕ) :
    pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar k ≤
      (1 - pegLowerGamma α L₀ L₁ ν F x0 xStar * μ) ^ k *
        pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar 0 := by
  have hc_pos : 0 < cNu α ν := cNu_pos hν
  have hcNu1 : cNu α ν < 1 := by nlinarith
  have hν_lt_half : ν < 1 / 2 := by nlinarith
  have hR := peg_stronglyMonotone_lyapunov_le hne hcomp hconv hnt hF hL₁ hsm hμ hx0 hxStar hν
    hν_cond
  have hγ_lb : ∀ j, pegLowerGamma α L₀ L₁ ν F x0 xStar ≤
      pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 j :=
    peg_stepsize_lower_bound_of_stronglyMonotone hne hcomp hconv hnt hF hsm hμ hL₁ hx0 hxStar.mem
      hν hcNu1 hR
  have hgmu0 := peg_stronglyMonotone_gamma_mul_mu_le hne hcomp hconv hnt hF hL₁ hsm hμ hx0 hν 0
  have hug_mu_le :
      pegLowerGamma α L₀ L₁ ν F x0 xStar * μ ≤
        pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 0 * μ :=
    mul_le_mul_of_nonneg_right (hγ_lb 0) hμ.le
  have hr_nn : 0 ≤ 1 - pegLowerGamma α L₀ L₁ ν F x0 xStar * μ := by linarith
  have hstep : ∀ j,
      pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar (j + 1) ≤
        (1 - pegLowerGamma α L₀ L₁ ν F x0 xStar * μ) *
          pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar j := fun j ↦ by
    have hs := peg_stronglyMonotone_lyapunov_succ_le hne hcomp hconv hnt hF hL₁ hsm hμ hx0 hxStar
      hν j
    have ht1 : 0 ≤ (1 - 2 * ν - 4 * cNu α ν ^ 2) *
        ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 j -
          pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 j‖ ^ 2 :=
      mul_nonneg hν_cond (sq_nonneg _)
    have ht2 : 0 ≤ (1 - ν - 4 * cNu α ν ^ 2) *
        ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 j -
          pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 j‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hR_nn : 0 ≤ pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar j := by
      rw [pegLyapunov_def]; positivity
    have hle_r :
        1 - pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 j * μ ≤
          1 - pegLowerGamma α L₀ L₁ ν F x0 xStar * μ := by
      nlinarith [hγ_lb j]
    exact (by linarith : pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar (j + 1) ≤
      (1 - pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 j * μ) *
        pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar j).trans
      (mul_le_mul_of_nonneg_right hle_r hR_nn)
  exact geom_unroll hr_nn hstep k

end PEGStronglyMonotone

/-! ### Unconstrained $1$-Symmetric Strongly Monotone Past Extragradient Refinement -/

section PEGUnconstrainedStronglyMonotone

/-- Existence and uniqueness of the stepsize parameter $\nu > 0$ satisfying
$1 - 4\nu - 8\nu^2 e^{2\nu} = 0$ ($\nu \approx 0.17$). -/
theorem existsUnique_nu_peg_stronglyMonotone_unconstrained :
    ∃! ν : ℝ, 0 < ν ∧ 1 - 4 * ν - 8 * ν ^ 2 * Real.exp (2 * ν) = 0 :=
  existsUnique_pos_root_linear_sq_exp (by norm_num) (by norm_num)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Nontrivial E]

/-- Refined single-step unconstrained Lyapunov descent
$R_{k+1}(x^*) \le (1 - \gamma_k \mu) R_k(x^*) - \frac{1}{2} \gamma_k^2 \|F(\hat{x}_{k-1})\|^2$
for $1$-symmetric $\mu$-strongly monotone Past Extragradient when
$1 - 4\nu - 8\nu^2 e^{2\nu} = 0$. -/
theorem peg_stronglyMonotone_unconstrained_step {L₀ L₁ ν μ : ℝ} {F : E → E} {xStar : E}
    (hF : IsL0L1LipschitzOn Set.univ 1 L₀ L₁ F) (hL₁ : 0 < L₁)
    (hsm : IsStronglyMonotoneOperatorOn Set.univ μ F) (hμ : 0 < μ)
    (hxStar : IsVariationalInequalitySol Set.univ F xStar)
    (hν_pos : 0 < ν) (hν_eq : 1 - 4 * ν - 8 * ν ^ 2 * Real.exp (2 * ν) = 0)
    (x0 : E) (k : ℕ) :
    pegLyapunov Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ 1 L₀ L₁ ν F
        x0 xStar (k + 1) ≤
      (1 - pegGamma Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
          1 L₀ L₁ ν F x0 k * μ) *
        pegLyapunov Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ 1 L₀ L₁ ν F
          x0 xStar k -
      (1 / 2) *
        pegGamma Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
          1 L₀ L₁ ν F x0 k ^ 2 *
        ‖F (pegPrevExtrap Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
          1 L₀ L₁ ν F x0 k)‖ ^ 2 := by
  let hne : (Set.univ : Set E).Nonempty := Set.univ_nonempty
  let hcomp : IsComplete (Set.univ : Set E) := isClosed_univ.isComplete
  let hconv : Convex ℝ (Set.univ : Set E) := convex_univ
  have hnt : (Set.univ : Set E).Nontrivial := Set.nontrivial_univ
  have hs := peg_stronglyMonotone_lyapunov_succ_le hne hcomp hconv hnt hF hL₁ hsm hμ
    (Set.mem_univ x0) hxStar hν_pos k
  let xk := pegSeq Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k
  let xPrev := pegPrevExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k
  let γk := pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k
  have hγ_nn : 0 ≤ γk :=
    pegGamma_nonneg hne hcomp hconv le_rfl hF.L0_nonneg hL₁.le hν_pos.le F x0 k
  have hhalf_eq :
      ‖xk - pegExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 k‖ ^ 2 =
        γk ^ 2 * ‖F xPrev‖ ^ 2 := by
    rw [pegExtrap_def, hilbertProjection_univ_eq, sub_sub_cancel, norm_smul,
      Real.norm_of_nonneg hγ_nn, mul_pow]
  have hc1 : 1 - 2 * ν - 4 * cNu 1 ν ^ 2 = 1 / 2 := by rw [cNu_one_sq_eq]; linarith
  have hc2 : 0 ≤ (1 - ν - 4 * cNu 1 ν ^ 2) * ‖xk - xPrev‖ ^ 2 := by
    rw [cNu_one_sq_eq]; exact mul_nonneg (by linarith) (sq_nonneg _)
  rw [hhalf_eq, hc1] at hs
  linarith

private lemma peg_unconstrained_nu_bounds {ν : ℝ} (hν_pos : 0 < ν)
    (hν_eq : 1 - 4 * ν - 8 * ν ^ 2 * Real.exp (2 * ν) = 0) :
    ν < 1 / 4 ∧ ν * Real.exp ν < 1 := by
  have hlt : ν < 1 / 4 := by
    have : 0 < 8 * ν ^ 2 * Real.exp (2 * ν) := by positivity
    linarith
  refine ⟨hlt, ?_⟩
  have hsq : (ν * Real.exp ν) ^ 2 < 1 := by
    rw [← cNu_of_eq_one rfl, cNu_one_sq_eq]; linarith
  by_contra! hge
  nlinarith

/-- Two-regime unconstrained Past Extragradient Lyapunov rate without exponential dependence on
$\|x_0 - x^*\|$ when $1 - 4\nu - 8\nu^2 e^{2\nu} = 0$. -/
theorem peg_stronglyMonotone_unconstrained_rate {L₀ L₁ ν μ : ℝ} {F : E → E} {xStar : E}
    (hF : IsL0L1LipschitzOn Set.univ 1 L₀ L₁ F) (hL₁ : 0 < L₁)
    (hsm : IsStronglyMonotoneOperatorOn Set.univ μ F) (hμ : 0 < μ)
    (hxStar : IsVariationalInequalitySol Set.univ F xStar)
    (hν_pos : 0 < ν) (hν_eq : 1 - 4 * ν - 8 * ν ^ 2 * Real.exp (2 * ν) = 0)
    (x0 : E) (k : ℕ) :
    let Eν := Real.exp (ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν))
    let R0 := pegLyapunov Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
      1 L₀ L₁ ν F x0 xStar 0
    pegLyapunov Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ 1 L₀ L₁ ν F
        x0 xStar k ≤
      (1 - ν * μ / (2 * L₀ * Eν)) ^
        (k - ⌊(8 * L₁ ^ 2 / ν ^ 2) *
          Real.exp (2 * ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν)) * R0⌋₊) * R0 := by
  intro Eν R0
  obtain ⟨hν_lt_quarter, hcNu1⟩ := peg_unconstrained_nu_bounds hν_pos hν_eq
  let hne : (Set.univ : Set E).Nonempty := Set.univ_nonempty
  let hcomp : IsComplete (Set.univ : Set E) := isClosed_univ.isComplete
  let hconv : Convex ℝ (Set.univ : Set E) := convex_univ
  have hL₀_ge_mu : μ ≤ L₀ := mu_le_L0_unconstrained_one hF hsm hxStar
  have hL₀_pos : 0 < L₀ := hμ.trans_le hL₀_ge_mu
  have h1c : 0 < 1 - ν * Real.exp ν := sub_pos.mpr hcNu1
  have hEν_pos : 0 < Eν := Real.exp_pos _
  have hEν_ge1 : 1 ≤ Eν := Real.one_le_exp (by positivity)
  have hEν_sq : Eν ^ 2 = Real.exp (2 * ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν)) := by
    dsimp only [Eν]
    rw [sq, ← Real.exp_add, show ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν) +
      ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν) =
      2 * ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν) by ring]
  let q := ν * μ / (2 * L₀ * Eν)
  have hmu_le_L0E : μ ≤ L₀ * Eν := hL₀_ge_mu.trans (le_mul_of_one_le_right hL₀_pos.le hEν_ge1)
  have hq_bounds := step_rate_bounds hν_pos hν_lt_quarter hμ hmu_le_L0E
  have hq0 : 0 < q := by dsimp only [q]; convert hq_bounds.1 using 2; ring
  have hq1 : q < 1 := by dsimp only [q]; convert hq_bounds.2 using 2; ring
  let V : ℕ → ℝ := fun j ↦
    pegLyapunov Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 xStar j
  have hV_nn : ∀ j, 0 ≤ V j := fun j ↦ by dsimp only [V]; rw [pegLyapunov_def]; positivity
  have hmono : ∀ j, V (j + 1) ≤ V j := fun j ↦ by
    have hs := peg_stronglyMonotone_unconstrained_step hF hL₁ hsm hμ hxStar hν_pos hν_eq x0 j
    have hγ_nn :=
      pegGamma_nonneg hne hcomp hconv le_rfl hF.L0_nonneg hL₁.le hν_pos.le F x0 j
    have h1 : 0 ≤ pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j * μ * V j :=
      mul_nonneg (mul_nonneg hγ_nn hμ.le) (hV_nn j)
    have h2 : 0 ≤ (1 / 2) * pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j ^ 2 *
        ‖F (pegPrevExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j)‖ ^ 2 := by positivity
    dsimp only [V] at hs ⊢
    linarith
  have hexp_step_le : ∀ j,
      Real.exp (L₁ * ‖pegSeq Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j -
        pegPrevExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j‖) ≤ Eν := fun j ↦ by
    have hd := peg_prev_step_norm_le_one hne hcomp hconv hF hL₁ (Set.mem_univ x0) hν_pos hcNu1 j
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hd hL₁.le).trans_eq
      (by field_simp [hL₁.ne', h1c.ne']))
  let δ := ν ^ 2 / (8 * L₁ ^ 2 * Eν ^ 2)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let P : ℕ → Prop := fun j ↦
    L₀ < L₁ * ‖F (pegPrevExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j)‖
  have hcase1 : ∀ j, P j → V (j + 1) ≤ V j - δ := fun j hj ↦ by
    dsimp only [P] at hj
    have hs := peg_stronglyMonotone_unconstrained_step hF hL₁ hsm hμ hxStar hν_pos hν_eq x0 j
    let xj := pegSeq Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j
    let xPrev := pegPrevExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j
    have hFx_pos : 0 < ‖F xPrev‖ := by
      by_contra! h0
      have : ‖F xPrev‖ = 0 := le_antisymm h0 (norm_nonneg _)
      rw [this, mul_zero] at hj; linarith
    have hd0_pos : 0 < L₀ + L₁ * ‖F xPrev‖ := by positivity
    have hden_pos : 0 < (L₀ + L₁ * ‖F xPrev‖) * Real.exp (L₁ * ‖xj - xPrev‖) :=
      mul_pos hd0_pos (Real.exp_pos _)
    have hden_le :
        (L₀ + L₁ * ‖F xPrev‖) * Real.exp (L₁ * ‖xj - xPrev‖) ≤
          (2 * L₁ * ‖F xPrev‖) * Eν :=
      mul_le_mul (by linarith) (hexp_step_le j) (Real.exp_nonneg _) (by positivity)
    have hγF_ge : ν / (2 * L₁ * Eν) ≤
        pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j * ‖F xPrev‖ := by
      rw [pegGamma_def, pegStepsize_of_eq_one rfl, div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity) hden_pos]
      calc
        ν * ((L₀ + L₁ * ‖F xPrev‖) * Real.exp (L₁ * ‖xj - xPrev‖))
          ≤ ν * ((2 * L₁ * ‖F xPrev‖) * Eν) := mul_le_mul_of_nonneg_left hden_le hν_pos.le
        _ = ν * ‖F xPrev‖ * (2 * L₁ * Eν) := by ring
    have hsq_ge : δ ≤ (1 / 2) *
        pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j ^ 2 * ‖F xPrev‖ ^ 2 := by
      have hmul := mul_self_le_mul_self (by positivity) hγF_ge
      dsimp only [δ]
      have hlhs : (ν / (2 * L₁ * Eν)) * (ν / (2 * L₁ * Eν)) = ν ^ 2 / (4 * L₁ ^ 2 * Eν ^ 2) := by
        field_simp [hL₁.ne', hEν_pos.ne']; ring
      have hrhs : (pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j * ‖F xPrev‖) *
          (pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j * ‖F xPrev‖) =
          pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j ^ 2 * ‖F xPrev‖ ^ 2 := by ring
      rw [hlhs, hrhs] at hmul
      have hhalf := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      linarith [show (1 / 2 : ℝ) * (ν ^ 2 / (4 * L₁ ^ 2 * Eν ^ 2)) =
        ν ^ 2 / (8 * L₁ ^ 2 * Eν ^ 2) by ring]
    have hγ_nn :=
      pegGamma_nonneg hne hcomp hconv le_rfl hF.L0_nonneg hL₁.le hν_pos.le F x0 j
    have h1 : 0 ≤ pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j * μ * V j :=
      mul_nonneg (mul_nonneg hγ_nn hμ.le) (hV_nn j)
    dsimp only [V] at hs ⊢
    linarith
  have hcase2 : ∀ j, ¬ P j → V (j + 1) ≤ (1 - q) * V j := fun j hj ↦ by
    have hj_le : L₁ * ‖F (pegPrevExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j)‖ ≤ L₀ :=
      le_of_not_gt hj
    have hs := peg_stronglyMonotone_unconstrained_step hF hL₁ hsm hμ hxStar hν_pos hν_eq x0 j
    let xj := pegSeq Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j
    let xPrev := pegPrevExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j
    have hd0_pos : 0 < L₀ + L₁ * ‖F xPrev‖ := by positivity
    have hden_pos : 0 < (L₀ + L₁ * ‖F xPrev‖) * Real.exp (L₁ * ‖xj - xPrev‖) :=
      mul_pos hd0_pos (Real.exp_pos _)
    have hden_le :
        (L₀ + L₁ * ‖F xPrev‖) * Real.exp (L₁ * ‖xj - xPrev‖) ≤ 2 * L₀ * Eν :=
      mul_le_mul (by linarith) (hexp_step_le j) (Real.exp_nonneg _) (by positivity)
    have hγ_ge : ν / (2 * L₀ * Eν) ≤ pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j := by
      rw [pegGamma_def, pegStepsize_of_eq_one rfl]
      exact div_le_div_of_nonneg_left hν_pos.le hden_pos hden_le
    have hle_r : 1 - pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j * μ ≤ 1 - q := by
      dsimp only [q]
      have hm := mul_le_mul_of_nonneg_right hγ_ge hμ.le
      rw [div_mul_eq_mul_div] at hm
      linarith
    have hsq_nn : 0 ≤ (1 / 2) * pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j ^ 2 *
        ‖F xPrev‖ ^ 2 := by positivity
    dsimp only [V] at hs ⊢
    exact (by linarith : V (j + 1) ≤
      (1 - pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j * μ) * V j).trans
      (mul_le_mul_of_nonneg_right hle_r (hV_nn j))
  have htr := two_regime_rate (V := V) (P := P) (q := q) hV_nn hδ_pos hq0 hq1 hmono hcase1 hcase2 k
  have hdiv_eq : V 0 / δ =
      (8 * L₁ ^ 2 / ν ^ 2) * Real.exp (2 * ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν)) * R0 := by
    change R0 / (ν ^ 2 / (8 * L₁ ^ 2 * Eν ^ 2)) = _
    rw [hEν_sq]
    field_simp [hν_pos.ne', hL₁.ne', (Real.exp_pos _).ne']
  rwa [hdiv_eq] at htr

/-- Unconstrained Lyapunov iteration complexity bound without exponential dependence on
$\|x_0 - x^*\|$ for $1$-symmetric $\mu$-strongly monotone Past Extragradient when
$1 - 4\nu - 8\nu^2 e^{2\nu} = 0$: whenever $x_0 \neq x^*$, $\varepsilon > 0$, and
$\lfloor \frac{8 L_1^2}{\nu^2} \exp(\frac{2\nu^2 e^\nu}{1 - \nu e^\nu}) R_0 \rfloor +
\lceil \frac{2 L_0}{\nu \mu} \exp(\frac{\nu^2 e^\nu}{1 - \nu e^\nu})
\log \frac{R_0}{\varepsilon} \rceil \le K$, both $R_K(x^*) \le \varepsilon$ and
$R_{K+1}(x^*) \le \varepsilon$ hold. -/
theorem peg_stronglyMonotone_unconstrained_complexity {L₀ L₁ ν μ ε : ℝ} {F : E → E}
    {x0 xStar : E} {K : ℕ}
    (hF : IsL0L1LipschitzOn Set.univ 1 L₀ L₁ F) (hL₁ : 0 < L₁)
    (hsm : IsStronglyMonotoneOperatorOn Set.univ μ F) (hμ : 0 < μ)
    (hxStar : IsVariationalInequalitySol Set.univ F xStar)
    (hν_pos : 0 < ν) (hν_eq : 1 - 4 * ν - 8 * ν ^ 2 * Real.exp (2 * ν) = 0)
    (hx0 : x0 ≠ xStar) (hε : 0 < ε)
    (hK :
      let R0 := pegLyapunov Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ
        1 L₀ L₁ ν F x0 xStar 0
      ⌊(8 * L₁ ^ 2 / ν ^ 2) *
          Real.exp (2 * ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν)) * R0⌋ +
        ⌈(2 * L₀ / (ν * μ)) * Real.exp (ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν)) *
          Real.log (R0 / ε)⌉ ≤ (K : ℤ)) :
    pegLyapunov Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ 1 L₀ L₁ ν F
        x0 xStar K ≤ ε ∧
      pegLyapunov Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ 1 L₀ L₁ ν F
        x0 xStar (K + 1) ≤ ε := by
  obtain ⟨hν_lt_quarter, hcNu1⟩ := peg_unconstrained_nu_bounds hν_pos hν_eq
  have hL₀_ge_mu : μ ≤ L₀ := mu_le_L0_unconstrained_one hF hsm hxStar
  have hL₀_pos : 0 < L₀ := hμ.trans_le hL₀_ge_mu
  let hne : (Set.univ : Set E).Nonempty := Set.univ_nonempty
  let hcomp : IsComplete (Set.univ : Set E) := isClosed_univ.isComplete
  let hconv : Convex ℝ (Set.univ : Set E) := convex_univ
  let Eν := Real.exp (ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν))
  have hEν_pos : 0 < Eν := Real.exp_pos _
  have hEν_ge1 : 1 ≤ Eν := Real.one_le_exp (by have := sub_pos.mpr hcNu1; positivity)
  let q := ν * μ / (2 * L₀ * Eν)
  have hmu_le_L0E : μ ≤ L₀ * Eν := hL₀_ge_mu.trans (le_mul_of_one_le_right hL₀_pos.le hEν_ge1)
  have hq_bounds := step_rate_bounds hν_pos hν_lt_quarter hμ hmu_le_L0E
  have hq0 : 0 < q := by dsimp only [q]; convert hq_bounds.1 using 2; ring
  have hq1 : q < 1 := by dsimp only [q]; convert hq_bounds.2 using 2; ring
  let V : ℕ → ℝ := fun j ↦
    pegLyapunov Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 xStar j
  have hV_nn : ∀ j, 0 ≤ V j := fun j ↦ by dsimp only [V]; rw [pegLyapunov_def]; positivity
  have hV0_pos : 0 < V 0 := by
    dsimp only [V]
    rw [pegLyapunov_zero]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx0))
  have hmono : ∀ j, V (j + 1) ≤ V j := fun j ↦ by
    have hs := peg_stronglyMonotone_unconstrained_step hF hL₁ hsm hμ hxStar hν_pos hν_eq x0 j
    have hγ_nn :=
      pegGamma_nonneg hne hcomp hconv le_rfl hF.L0_nonneg hL₁.le hν_pos.le F x0 j
    have h1 : 0 ≤ pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j * μ * V j :=
      mul_nonneg (mul_nonneg hγ_nn hμ.le) (hV_nn j)
    have h2 : 0 ≤ (1 / 2) * pegGamma Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j ^ 2 *
        ‖F (pegPrevExtrap Set.univ hne hcomp hconv 1 L₀ L₁ ν F x0 j)‖ ^ 2 := by positivity
    dsimp only [V] at hs ⊢
    linarith
  let A := (8 * L₁ ^ 2 / ν ^ 2) * Real.exp (2 * ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν))
  have hrate : ∀ j, V j ≤ (1 - q) ^ (j - ⌊A * V 0⌋₊) * V 0 := fun j ↦
    peg_stronglyMonotone_unconstrained_rate hF hL₁ hsm hμ hxStar hν_pos hν_eq x0 j
  have h1q_inv : 1 / q = (2 * L₀ / (ν * μ)) * Eν := by
    dsimp only [q]; field_simp [hν_pos.ne', hμ.ne', hL₀_pos.ne', hEν_pos.ne']
  have hK' : ⌊A * V 0⌋ + ⌈(1 / q) * Real.log (V 0 / ε)⌉ ≤ (K : ℤ) := by
    dsimp only [A, V, Eν] at h1q_inv ⊢
    dsimp only at hK
    rwa [h1q_inv]
  exact complexity_of_two_regime_rate (V := V) (A := A) (q := q) hV0_pos (by positivity)
    hq0 hq1 hε hmono hrate hK'

end PEGUnconstrainedStronglyMonotone

end Papers.arxiv_2610_16886
