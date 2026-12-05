module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Virginia Worf, "MA(1)
   processes with Laplace innovations conditioned to stay positive", arXiv:2609.08794v1,
   https://arxiv.org/abs/2609.08794v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2609_08794.MarkovPrelims
public import Papers.arxiv_2609_08794.QSpecialFunctions

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars

/-!
# Negative-$\theta$ Recursion, Explicit Persistence Probabilities, and Radius of Convergence

Establishes the explicit finite-sum representation of the started persistence probabilities
$p_n^{\xi, y}(\theta)$ for $\theta < 0$ and $\xi \in (0, 1)$, together with the auxiliary
sequences $\alpha_n$, $r_i^n$, $s_i^n$, and $q_n$, their parity/geometric closed-form relations,
exponential coefficient bounds giving positive convergence radii for $R^j(z)$, $S^j(z)$, and
$Q(z)$, and the independence of the radius of convergence of $\hat{P}_{\xi, y, \theta}(z)$ from
the starting point $y \in \mathbb{R}$.

## Main declarations

- `negAlpha`: recursive exponent sequence $\alpha_n$ with $\alpha_0 = 0$, $\alpha_1 = \theta$, and
  $\alpha_{n+1} = (1 - \alpha_n)\theta$, plus its closed forms and $q$-integer identity
  $1 - \alpha_n = [n+1]_{-\theta}$.
- `negRec`, `negR`, `negS`, `negQ`: mutually recursive coefficient sequences $r_i^n$, $s_i^n$,
  and $q_n$, together with exact closed-form relations for `negR θ ξ (i + d) i` and
  `negS θ ξ (i + d) i`.
- `pers_prob_neg_theta`, `persistenceProbStarted_eq_neg_theta_nonpos`,
  `persistenceProbStarted_eq_neg_theta_nonneg`: explicit representation of
  `persistenceProbStarted ξ θ y n` for $\theta < 0$, $\xi \in (0, 1)$, and $n \ge 1$, plus
  `negQ θ ξ n = persistenceProbStarted ξ θ 0 n`.
- `negRSeries`, `negSSeries`, `negQSeries`: complex generating power series $R^j(z)$, $S^j(z)$,
  and $Q(z)$ with exponential coefficient bounds, summability, and analyticity on disks around
  `0`.
- `roc_P_not_depending_on_y`: uniform two-sided persistence probability bounds and equivalence of
  the radius of convergence of $\hat{P}_{\xi, y, \theta}(z)$ with that of
  $\hat{P}_{\xi, 0, \theta}(z)$ for all $y \in \mathbb{R}$.

## Source correspondence

Corresponds to Section 4.1 (`\label{pers_prob_neg_theta}` and Remark) and Section 4.2
(`\label{roc_P_not_depending_on_y}`) of `arXiv:2609.08794`.

-/

public section

namespace Papers.arxiv_2609_08794

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-! ### Auxiliary sequence `negAlpha` and $q$-analogue identities -/

/-- Auxiliary sequence $\alpha_n$ for the $\theta < 0$ persistence recursion, with $\alpha_0 = 0$,
$\alpha_1 = \theta$, and $\alpha_{n+1} = (1 - \alpha_n)\theta$. -/
def negAlpha (θ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 - negAlpha θ n) * θ

lemma negAlpha_def (θ : ℝ) (n : ℕ) :
    negAlpha θ n = match n with
      | 0 => 0
      | k + 1 => (1 - negAlpha θ k) * θ := by cases n <;> rfl

@[simp] lemma negAlpha_zero (θ : ℝ) : negAlpha θ 0 = 0 := by rw [negAlpha_def]
@[simp] lemma negAlpha_one (θ : ℝ) : negAlpha θ 1 = θ := by rw [negAlpha_def]; simp

lemma negAlpha_succ (θ : ℝ) (n : ℕ) :
    negAlpha θ (n + 1) = (1 - negAlpha θ n) * θ := by rw [negAlpha_def]

lemma negAlpha_eq_neg_sum (θ : ℝ) (n : ℕ) :
    negAlpha θ n = -∑ i ∈ Finset.range n, (-θ) ^ (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [negAlpha_succ, ih, Finset.sum_range_succ']
    have hterm : ∑ i ∈ Finset.range n, (-θ) ^ (i + 1) * θ =
        -∑ i ∈ Finset.range n, (-θ) ^ (i + 1 + 1) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
    rw [sub_neg_eq_add, add_mul, one_mul, Finset.sum_mul, hterm]
    simp only [zero_add, pow_one]; ring

lemma negAlpha_neg_of_neg {θ : ℝ} (hθ : θ < 0) (n : ℕ) : negAlpha θ (n + 1) < 0 := by
  rw [negAlpha_eq_neg_sum, neg_lt_zero, Finset.sum_range_succ']
  have h1 : 0 < (-θ) ^ (0 + 1) := pow_pos (neg_pos.mpr hθ) 1
  have hrest : 0 ≤ ∑ i ∈ Finset.range n, (-θ) ^ (i + 1 + 1) :=
    Finset.sum_nonneg fun i _ ↦ pow_nonneg (neg_pos.mpr hθ).le _
  linarith

lemma negAlpha_neg {θ : ℝ} (hθ : θ < 0) {n : ℕ} (hn : 1 ≤ n) : negAlpha θ n < 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact negAlpha_neg_of_neg hθ k

lemma negAlpha_nonpos {θ : ℝ} (hθ : θ < 0) (n : ℕ) : negAlpha θ n ≤ 0 := by
  cases n with | zero => simp | succ k => exact (negAlpha_neg_of_neg hθ k).le

lemma one_sub_negAlpha_eq_qInt (θ : ℝ) (n : ℕ) :
    1 - negAlpha θ n = QAnalogue.qInt (-θ) (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [negAlpha_succ, QAnalogue.qInt_succ', ← ih]; ring

lemma one_le_one_sub_negAlpha {θ : ℝ} (hθ : θ < 0) (n : ℕ) : 1 ≤ 1 - negAlpha θ n := by
  linarith [negAlpha_nonpos hθ n]

lemma one_lt_one_sub_negAlpha {θ : ℝ} (hθ : θ < 0) {n : ℕ} (hn : 1 ≤ n) :
    1 < 1 - negAlpha θ n := by linarith [negAlpha_neg hθ hn]

lemma one_sub_negAlpha_pos {θ : ℝ} (hθ : θ < 0) (n : ℕ) : 0 < 1 - negAlpha θ n :=
  zero_lt_one.trans_le (one_le_one_sub_negAlpha hθ n)

lemma qFactorial_neg_succ (θ : ℝ) (j : ℕ) :
    QAnalogue.qFactorial (-θ) (j + 1) = QAnalogue.qFactorial (-θ) j * (1 - negAlpha θ j) := by
  rw [QAnalogue.qFactorial_succ, one_sub_negAlpha_eq_qInt]

lemma qFactorial_succ_eq_prod_one_sub_negAlpha (θ : ℝ) (j : ℕ) :
    QAnalogue.qFactorial (-θ) (j + 1) = ∏ m ∈ Finset.Icc 1 j, (1 - negAlpha θ m) := by
  induction j with
  | zero => simp
  | succ j ih => rw [qFactorial_neg_succ, ih, Finset.prod_Icc_succ_top (Nat.succ_pos j)]

lemma qFactorial_eq_prod_one_sub_negAlpha (θ : ℝ) (j : ℕ) :
    QAnalogue.qFactorial (-θ) j = ∏ m ∈ Finset.Icc 1 (j - 1), (1 - negAlpha θ m) := by
  cases j with
  | zero => simp
  | succ k => simpa [Nat.add_sub_cancel] using qFactorial_succ_eq_prod_one_sub_negAlpha θ k

lemma one_le_qFactorial_neg {θ : ℝ} (hθ : θ < 0) (j : ℕ) :
    1 ≤ QAnalogue.qFactorial (-θ) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [qFactorial_neg_succ]
    exact one_le_mul_of_one_le_of_one_le ih (one_le_one_sub_negAlpha hθ j)

lemma qFactorial_neg_pos {θ : ℝ} (hθ : θ < 0) (j : ℕ) :
    0 < QAnalogue.qFactorial (-θ) j := zero_lt_one.trans_le (one_le_qFactorial_neg hθ j)

lemma negAlpha_eq_of_ne_neg_one {θ : ℝ} (hθ : θ ≠ -1) (n : ℕ) :
    negAlpha θ n = θ * (1 - (-θ) ^ n) / (1 + θ) := by
  have h1θ : 1 + θ ≠ 0 := by intro h; apply hθ; linarith
  have hmul : (1 + θ) * negAlpha θ n = θ * (1 - (-θ) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [negAlpha_succ]
      calc (1 + θ) * ((1 - negAlpha θ n) * θ)
          = (1 + θ) * θ - θ * ((1 + θ) * negAlpha θ n) := by ring
        _ = (1 + θ) * θ - θ * (θ * (1 - (-θ) ^ n)) := by rw [ih]
        _ = θ * (1 - (-θ) ^ (n + 1)) := by rw [pow_succ]; ring
  exact eq_div_of_mul_eq h1θ (by rw [mul_comm, hmul])

lemma negAlpha_neg_one (n : ℕ) : negAlpha (-1) n = -(n : ℝ) := by
  rw [negAlpha_eq_neg_sum]; simp

/-! ### Mutual recursion for `negR`, `negS`, `negQ` and closed-form relations -/

/-- Bundled mutual recursion defining `(negR θ ξ n, negS θ ξ n, negQ θ ξ n)` for $n \in \mathbb{N}$
matching `Laplace.tex` Lemma 4.1 (`n ≥ 1`, `1 ≤ i ≤ n`; zero outside). -/
noncomputable def negRec (θ ξ : ℝ) : ℕ → (ℕ → ℝ) × (ℕ → ℝ) × ℝ
  | 0 => (fun _ ↦ 0, fun _ ↦ 0, 0)
  | 1 => (fun i ↦ if i = 1 then 1 - ξ else 0, fun i ↦ if i = 1 then ξ else 0, 1 - ξ)
  | k + 2 =>
    let prev := negRec θ ξ (k + 1)
    let rnn :=
      (∑ j ∈ Finset.Icc 1 (k + 1),
        (-1 : ℝ) ^ (j - 1) * ξ ^ (j - 1) * (1 - ξ) * prev.2.1 (k + 2 - j) /
          QAnalogue.qFactorial (-θ) j) + prev.2.2 * (1 - ξ)
    let qn :=
      rnn - ∑ j ∈ Finset.Icc 1 (k + 1),
        (-1 : ℝ) ^ (j - 1) * ξ ^ (j - 1) * (1 - ξ) * prev.2.1 (k + 2 - j) /
          QAnalogue.qFactorial (-θ) (j + 1)
    let rFun : ℕ → ℝ := fun i ↦
      if i = k + 2 then rnn
      else if 1 ≤ i ∧ i < k + 2 then (ξ / (1 - ξ)) ^ (k + 1 - i) * prev.2.1 i
      else 0
    let sFun : ℕ → ℝ := fun i ↦
      if i = k + 2 then 0
      else if 1 ≤ i ∧ i < k + 2 then -(((1 - ξ) / ξ) ^ (k + 1 - i)) * prev.1 i
      else 0
    (rFun, sFun, qn)

/-- Coefficient $r_i^n$ in the $\theta < 0$ persistence representation. -/
noncomputable def negR (θ ξ : ℝ) (n i : ℕ) : ℝ := (negRec θ ξ n).1 i

/-- Coefficient $s_i^n$ in the $\theta < 0$ persistence representation. -/
noncomputable def negS (θ ξ : ℝ) (n i : ℕ) : ℝ := (negRec θ ξ n).2.1 i

/-- Constant term $q_n$ in the $\theta < 0$ persistence representation. -/
noncomputable def negQ (θ ξ : ℝ) (n : ℕ) : ℝ := (negRec θ ξ n).2.2

lemma negR_def (θ ξ : ℝ) (n i : ℕ) : negR θ ξ n i = (negRec θ ξ n).1 i := by unfold negR; rfl
lemma negS_def (θ ξ : ℝ) (n i : ℕ) : negS θ ξ n i = (negRec θ ξ n).2.1 i := by unfold negS; rfl
lemma negQ_def (θ ξ : ℝ) (n : ℕ) : negQ θ ξ n = (negRec θ ξ n).2.2 := by unfold negQ; rfl

@[simp] lemma negR_zero (θ ξ : ℝ) (i : ℕ) : negR θ ξ 0 i = 0 := by rw [negR_def, negRec]
@[simp] lemma negS_zero (θ ξ : ℝ) (i : ℕ) : negS θ ξ 0 i = 0 := by rw [negS_def, negRec]
@[simp] lemma negQ_zero (θ ξ : ℝ) : negQ θ ξ 0 = 0 := by rw [negQ_def, negRec]
@[simp] lemma negR_one_one (θ ξ : ℝ) : negR θ ξ 1 1 = 1 - ξ := by rw [negR_def, negRec]; simp
@[simp] lemma negS_one_one (θ ξ : ℝ) : negS θ ξ 1 1 = ξ := by rw [negS_def, negRec]; simp
@[simp] lemma negQ_one (θ ξ : ℝ) : negQ θ ξ 1 = 1 - ξ := by rw [negQ_def, negRec]

lemma negR_one_of_ne (θ ξ : ℝ) {i : ℕ} (hi : i ≠ 1) : negR θ ξ 1 i = 0 := by
  rw [negR_def, negRec]; simp [hi]

lemma negS_one_of_ne (θ ξ : ℝ) {i : ℕ} (hi : i ≠ 1) : negS θ ξ 1 i = 0 := by
  rw [negS_def, negRec]; simp [hi]

@[simp] lemma negR_zero_right (θ ξ : ℝ) (n : ℕ) : negR θ ξ n 0 = 0 := by
  rcases n with _ | _ | k
  · simp
  · exact negR_one_of_ne θ ξ (by omega)
  · rw [negR_def, negRec]; simp

@[simp] lemma negS_zero_right (θ ξ : ℝ) (n : ℕ) : negS θ ξ n 0 = 0 := by
  rcases n with _ | _ | k
  · simp
  · exact negS_one_of_ne θ ξ (by omega)
  · rw [negS_def, negRec]; simp

lemma negR_of_gt (θ ξ : ℝ) {n i : ℕ} (hi : n < i) : negR θ ξ n i = 0 := by
  rcases n with _ | _ | k
  · simp
  · exact negR_one_of_ne θ ξ (by omega)
  · rw [negR_def, negRec]; dsimp only; split_ifs <;> first | rfl | omega

lemma negS_of_gt (θ ξ : ℝ) {n i : ℕ} (hi : n < i) : negS θ ξ n i = 0 := by
  rcases n with _ | _ | k
  · simp
  · exact negS_one_of_ne θ ξ (by omega)
  · rw [negS_def, negRec]; dsimp only; split_ifs <;> first | rfl | omega

lemma negS_diag (θ ξ : ℝ) {n : ℕ} (hn : 2 ≤ n) : negS θ ξ n n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [negS_def, negRec]; simp

lemma negR_of_lt (θ ξ : ℝ) {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    negR θ ξ n i = (ξ / (1 - ξ)) ^ (n - i - 1) * negS θ ξ (n - 1) i := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega); subst hk
  rw [negR_def, negRec]; dsimp only
  split_ifs with h1 h2
  · omega
  · rw [show k + 2 - i - 1 = k + 1 - i by omega, show k + 2 - 1 = k + 1 by omega, negS_def]
  · exfalso; exact h2 ⟨hi, hin⟩

lemma negS_of_lt (θ ξ : ℝ) {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    negS θ ξ n i = -(((1 - ξ) / ξ) ^ (n - i - 1)) * negR θ ξ (n - 1) i := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega); subst hk
  rw [negS_def, negRec]; dsimp only
  split_ifs with h1 h2
  · omega
  · rw [show k + 2 - i - 1 = k + 1 - i by omega, show k + 2 - 1 = k + 1 by omega, negR_def]
  · exfalso; exact h2 ⟨hi, hin⟩

lemma negR_diag_succ (θ ξ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    negR θ ξ (n + 1) (n + 1) =
      (∑ j ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (j - 1) * ξ ^ (j - 1) * (1 - ξ) * negS θ ξ n (n + 1 - j) /
          QAnalogue.qFactorial (-θ) j) + negQ θ ξ n * (1 - ξ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [negR_def, negRec]; simp only [↓reduceIte, negS_def, negQ_def]

lemma negQ_succ (θ ξ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    negQ θ ξ (n + 1) =
      negR θ ξ (n + 1) (n + 1) -
        ∑ j ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (j - 1) * ξ ^ (j - 1) * (1 - ξ) * negS θ ξ n (n + 1 - j) /
            QAnalogue.qFactorial (-θ) (j + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [negQ_def, negR_diag_succ θ ξ hn, negRec]; simp only [negS_def, negQ_def]

private lemma negR_negS_even_aux (θ : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {i : ℕ} (hi : 1 ≤ i) (m : ℕ) :
    negR θ ξ (i + 2 * m) i = (-1 : ℝ) ^ m * (((1 - ξ) / ξ)⁻¹) ^ m * negR θ ξ i i ∧
      negS θ ξ (i + 2 * m) i = (-1 : ℝ) ^ m * ((1 - ξ) / ξ) ^ m * negS θ ξ i i := by
  set γ : ℝ := (1 - ξ) / ξ
  have hγ_ne : γ ≠ 0 := (div_pos (sub_pos.mpr hξ1) hξ0).ne'
  have hinv_eq : ξ / (1 - ξ) = γ⁻¹ := (inv_div (1 - ξ) ξ).symm
  induction m with
  | zero => simp
  | succ m ih =>
    have hR1 : negR θ ξ (i + (2 * m + 1)) i = (γ⁻¹) ^ (2 * m) * negS θ ξ (i + 2 * m) i := by
      rw [negR_of_lt θ ξ hi (by omega), hinv_eq,
        show i + (2 * m + 1) - i - 1 = 2 * m by omega,
        show i + (2 * m + 1) - 1 = i + 2 * m by omega]
    have hS1 : negS θ ξ (i + (2 * m + 1)) i = -(γ ^ (2 * m)) * negR θ ξ (i + 2 * m) i := by
      rw [negS_of_lt θ ξ hi (by omega),
        show i + (2 * m + 1) - i - 1 = 2 * m by omega,
        show i + (2 * m + 1) - 1 = i + 2 * m by omega]
    have hR2 : negR θ ξ (i + 2 * (m + 1)) i =
        (γ⁻¹) ^ (2 * m + 1) * negS θ ξ (i + (2 * m + 1)) i := by
      rw [negR_of_lt θ ξ hi (by omega), hinv_eq,
        show i + 2 * (m + 1) - i - 1 = 2 * m + 1 by omega,
        show i + 2 * (m + 1) - 1 = i + (2 * m + 1) by omega]
    have hS2 : negS θ ξ (i + 2 * (m + 1)) i =
        -(γ ^ (2 * m + 1)) * negR θ ξ (i + (2 * m + 1)) i := by
      rw [negS_of_lt θ ξ hi (by omega),
        show i + 2 * (m + 1) - i - 1 = 2 * m + 1 by omega,
        show i + 2 * (m + 1) - 1 = i + (2 * m + 1) by omega]
    have hcancel1 : (γ⁻¹) ^ (2 * m + 1) * γ ^ (2 * m) = γ⁻¹ := by
      rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ hγ_ne, one_pow, mul_one]
    have hcancel2 : γ ^ (2 * m + 1) * (γ⁻¹) ^ (2 * m) = γ := by
      rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ hγ_ne, one_pow, mul_one]
    constructor
    · rw [hR2, hS1, ih.1]
      calc (γ⁻¹) ^ (2 * m + 1) * (-(γ ^ (2 * m)) * ((-1 : ℝ) ^ m * (γ⁻¹) ^ m * negR θ ξ i i))
          = -((γ⁻¹) ^ (2 * m + 1) * γ ^ (2 * m)) * (-1 : ℝ) ^ m * (γ⁻¹) ^ m * negR θ ξ i i := by
            ring
        _ = (-1 : ℝ) ^ (m + 1) * (γ⁻¹) ^ (m + 1) * negR θ ξ i i := by
            rw [hcancel1, pow_succ' (-1 : ℝ) m, pow_succ' (γ⁻¹) m]; ring
    · rw [hS2, hR1, ih.2]
      calc -(γ ^ (2 * m + 1)) * ((γ⁻¹) ^ (2 * m) * ((-1 : ℝ) ^ m * γ ^ m * negS θ ξ i i))
          = -(γ ^ (2 * m + 1) * (γ⁻¹) ^ (2 * m)) * (-1 : ℝ) ^ m * γ ^ m * negS θ ξ i i := by
            ring
        _ = (-1 : ℝ) ^ (m + 1) * γ ^ (m + 1) * negS θ ξ i i := by
            rw [hcancel2, pow_succ' (-1 : ℝ) m, pow_succ' γ m]; ring

lemma negR_add_two_mul (θ : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {i : ℕ} (hi : 1 ≤ i) (m : ℕ) :
    negR θ ξ (i + 2 * m) i =
      (-1 : ℝ) ^ m * ((1 - ξ) / ξ) ^ (-(m : ℤ)) * negR θ ξ i i := by
  rw [(negR_negS_even_aux θ hξ0 hξ1 hi m).1, zpow_neg, zpow_natCast, ← inv_pow]

lemma negS_add_two_mul (θ : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {i : ℕ} (hi : 1 ≤ i) (m : ℕ) :
    negS θ ξ (i + 2 * m) i =
      (-1 : ℝ) ^ m * ((1 - ξ) / ξ) ^ m * negS θ ξ i i :=
  (negR_negS_even_aux θ hξ0 hξ1 hi m).2

lemma negR_add_two_mul_add_one (θ : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {i : ℕ} (hi : 1 ≤ i) (m : ℕ) :
    negR θ ξ (i + (2 * m + 1)) i =
      (-1 : ℝ) ^ m * ((1 - ξ) / ξ) ^ (-(m : ℤ)) * negS θ ξ i i := by
  set γ : ℝ := (1 - ξ) / ξ
  have hγ_ne : γ ≠ 0 := (div_pos (sub_pos.mpr hξ1) hξ0).ne'
  rw [negR_of_lt θ ξ hi (by omega), show i + (2 * m + 1) - i - 1 = 2 * m by omega,
    show i + (2 * m + 1) - 1 = i + 2 * m by omega, negS_add_two_mul θ hξ0 hξ1 hi m,
    ← inv_div (1 - ξ) ξ, zpow_neg, zpow_natCast, ← inv_pow]
  have hcancel : (γ⁻¹) ^ (2 * m) * γ ^ m = (γ⁻¹) ^ m := by
    rw [show 2 * m = m + m by omega, pow_add, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hγ_ne, one_pow, mul_one]
  calc (γ⁻¹) ^ (2 * m) * ((-1 : ℝ) ^ m * γ ^ m * negS θ ξ i i)
      = (-1 : ℝ) ^ m * ((γ⁻¹) ^ (2 * m) * γ ^ m) * negS θ ξ i i := by ring
    _ = (-1 : ℝ) ^ m * (γ⁻¹) ^ m * negS θ ξ i i := by rw [hcancel]

lemma negS_add_two_mul_add_one (θ : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {i : ℕ} (hi : 1 ≤ i) (m : ℕ) :
    negS θ ξ (i + (2 * m + 1)) i =
      (-1 : ℝ) ^ (m + 1) * ((1 - ξ) / ξ) ^ m * negR θ ξ i i := by
  set γ : ℝ := (1 - ξ) / ξ
  have hγ_ne : γ ≠ 0 := (div_pos (sub_pos.mpr hξ1) hξ0).ne'
  rw [negS_of_lt θ ξ hi (by omega), show i + (2 * m + 1) - i - 1 = 2 * m by omega,
    show i + (2 * m + 1) - 1 = i + 2 * m by omega, negR_add_two_mul θ hξ0 hξ1 hi m,
    zpow_neg, zpow_natCast, ← inv_pow]
  have hcancel : γ ^ (2 * m) * (γ⁻¹) ^ m = γ ^ m := by
    rw [show 2 * m = m + m by omega, pow_add, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hγ_ne, one_pow, mul_one]
  calc -(γ ^ (2 * m)) * ((-1 : ℝ) ^ m * (γ⁻¹) ^ m * negR θ ξ i i)
      = -((-1 : ℝ) ^ m) * (γ ^ (2 * m) * (γ⁻¹) ^ m) * negR θ ξ i i := by ring
    _ = (-1 : ℝ) ^ (m + 1) * γ ^ m * negR θ ξ i i := by rw [hcancel, pow_succ']; ring

lemma negS_add_two_mul_of_two_le (θ : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {i : ℕ} (hi : 2 ≤ i) (m : ℕ) : negS θ ξ (i + 2 * m) i = 0 := by
  rw [negS_add_two_mul θ hξ0 hξ1 (by omega) m, negS_diag θ ξ hi, mul_zero]

lemma negR_add_two_mul_add_one_of_two_le (θ : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {i : ℕ} (hi : 2 ≤ i) (m : ℕ) : negR θ ξ (i + (2 * m + 1)) i = 0 := by
  rw [negR_add_two_mul_add_one θ hξ0 hξ1 (by omega) m, negS_diag θ ξ hi, mul_zero]

lemma negS_one_add_two_mul (θ : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (m : ℕ) :
    negS θ ξ (1 + 2 * m) 1 = (-1 : ℝ) ^ m * ((1 - ξ) / ξ) ^ m * ξ := by
  rw [negS_add_two_mul θ hξ0 hξ1 le_rfl m, negS_one_one]

lemma negR_one_add_two_mul_add_one (θ : ℝ) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (m : ℕ) :
    negR θ ξ (1 + (2 * m + 1)) 1 = (-1 : ℝ) ^ m * ((1 - ξ) / ξ) ^ (-(m : ℤ)) * ξ := by
  rw [negR_add_two_mul_add_one θ hξ0 hξ1 le_rfl m, negS_one_one]

private lemma finset_Icc_one_succ (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert 1 ((Finset.Icc 1 n).image (· + 1)) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
  constructor
  · intro ⟨hk1, hkn⟩
    rcases eq_or_lt_of_le hk1 with rfl | hgt
    · exact Or.inl rfl
    · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
  · rintro (rfl | ⟨j, ⟨hj1, hjn⟩, rfl⟩) <;> omega

private lemma sub_one_pow_mul_div_pow {ξ : ℝ} (h1ξ : 1 - ξ ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    (ξ - 1) ^ j * (ξ / (1 - ξ)) ^ (j - 1) =
      -((-1 : ℝ) ^ (j - 1) * ξ ^ (j - 1) * (1 - ξ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Nat.add_sub_cancel, div_pow, show ξ - 1 = -(1 - ξ) from by ring, neg_pow,
    pow_succ' (1 - ξ) d]
  field_simp [h1ξ]; rw [pow_succ']; ring

lemma negQ_eq_sum_negR (θ : ℝ) {ξ : ℝ} (hξ1 : ξ ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    negQ θ ξ n =
      ∑ j ∈ Finset.Icc 1 n,
        (ξ - 1) ^ (j - 1) * negR θ ξ n (n - j + 1) / QAnalogue.qFactorial (-θ) j := by
  have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ1.symm
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn2; subst hm
    rw [negQ_succ θ ξ (by omega), finset_Icc_one_succ (m + 1), Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ_injective h)]
    simp only [Nat.sub_self, pow_zero, one_mul, QAnalogue.qFactorial_one_right, div_one]
    have hsum :
        (∑ j ∈ Finset.Icc 1 (m + 1),
          (ξ - 1) ^ (j + 1 - 1) * negR θ ξ (m + 2) (m + 2 - (j + 1) + 1) /
            QAnalogue.qFactorial (-θ) (j + 1)) =
          -∑ j ∈ Finset.Icc 1 (m + 1),
            (-1 : ℝ) ^ (j - 1) * ξ ^ (j - 1) * (1 - ξ) *
              negS θ ξ (m + 1) (m + 1 + 1 - j) / QAnalogue.qFactorial (-θ) (j + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjm : j ≤ m + 1 := (Finset.mem_Icc.mp hj).2
      rw [negR_of_lt θ ξ (by omega) (by omega),
        show m + 2 - (m + 2 - (j + 1) + 1) - 1 = j - 1 by omega,
        show m + 2 - 1 = m + 1 from rfl,
        show m + 2 - (j + 1) + 1 = m + 1 + 1 - j by omega, Nat.add_sub_cancel]
      calc (ξ - 1) ^ j * ((ξ / (1 - ξ)) ^ (j - 1) * negS θ ξ (m + 1) (m + 1 + 1 - j)) /
            QAnalogue.qFactorial (-θ) (j + 1)
          = ((ξ - 1) ^ j * (ξ / (1 - ξ)) ^ (j - 1)) * negS θ ξ (m + 1) (m + 1 + 1 - j) /
            QAnalogue.qFactorial (-θ) (j + 1) := by ring
        _ = -((-1 : ℝ) ^ (j - 1) * ξ ^ (j - 1) * (1 - ξ) *
            negS θ ξ (m + 1) (m + 1 + 1 - j) / QAnalogue.qFactorial (-θ) (j + 1)) := by
            rw [sub_one_pow_mul_div_pow h1ξ hj1]; ring
    rw [hsum, show m + 2 - 1 + 1 = m + 2 from rfl, ← sub_eq_add_neg]

/-! ### Lemma 4.1 (`pers_prob_neg_theta`): explicit persistence formula for $\theta < 0$ -/

private lemma iOi_ae_eq_Ioo_union_Ioi {a : ℝ} (ha : a ≤ 0) :
    Ioi a =ᵐ[volume] (Ioo a 0 ∪ Ioi 0) := by
  have hdiff : Ioi a \ {0} = Ioo a 0 ∪ Ioi 0 := by
    ext x; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, mem_union, mem_Ioo]
    constructor
    · rintro ⟨hax, hx0⟩; rcases lt_or_gt_of_ne hx0 with h | h
      · exact Or.inl ⟨hax, h⟩
      · exact Or.inr h
    · rintro (⟨hax, hx0⟩ | hx0)
      · exact ⟨hax, ne_of_lt hx0⟩
      · exact ⟨lt_of_le_of_lt ha hx0, ne_of_gt hx0⟩
  rw [← hdiff]
  exact (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton 0))).symm

private lemma integral_exp_sub_exp_mul_Ioi {a : ℝ} (ha : a < 0) (b : ℝ) :
    ∫ x in Ioi b, (Real.exp (-x) - Real.exp ((a - 1) * x)) =
      Real.exp (-b) - Real.exp ((a - 1) * b) / (1 - a) := by
  have ha1 : a - 1 < 0 := by linarith
  rw [integral_sub (integrableOn_exp_neg_Ioi b) (integrableOn_exp_mul_Ioi ha1 b),
    integral_exp_neg_Ioi, integral_exp_mul_Ioi ha1 b]
  have h1 : -Real.exp ((a - 1) * b) / (a - 1) = Real.exp ((a - 1) * b) / (1 - a) := by
    field_simp [(by linarith : 1 - a ≠ 0), ha1.ne]; ring
  rw [h1]

private lemma integral_exp_mul_Ioo_zero {a b : ℝ} (ha : 0 < a) (hb : b ≤ 0) :
    ∫ x in Ioo b 0, Real.exp (a * x) = (1 - Real.exp (a * b)) / a := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hb]
  have hderiv : ∀ x ∈ Set.uIcc b 0,
      HasDerivAt (fun t ↦ Real.exp (a * t) / a) (Real.exp (a * x)) x := fun x _ ↦ by
    simpa [mul_div_cancel_right₀ _ ha.ne'] using (((hasDerivAt_id x).const_mul a).exp).div_const a
  have hint : IntervalIntegrable (fun t ↦ Real.exp (a * t)) volume b 0 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable b 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, Real.exp_zero]; ring

private lemma pers_prob_neg_theta_both {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ n : ℕ, 1 ≤ n →
      (∀ y ≤ 0,
        persistenceProbStarted ξ θ y n =
          ∑ j ∈ Finset.Icc 1 n,
            (ξ - 1) ^ (j - 1) * negR θ ξ n (n - j + 1) / QAnalogue.qFactorial (-θ) j *
              Real.exp (-negAlpha θ j * y)) ∧
      (∀ y ≥ 0,
        persistenceProbStarted ξ θ y n =
          (∑ j ∈ Finset.Icc 1 n,
            (-ξ) ^ (j - 1) * negS θ ξ n (n - j + 1) / QAnalogue.qFactorial (-θ) j *
              (1 - Real.exp (negAlpha θ j * y))) + negQ θ ξ n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    constructor
    · intro y hy
      rw [persistenceProbStarted_one hξ0.le hξ1.le θ y,
        integral_laplaceDensity_Ioi_of_nonneg ξ (mul_nonneg_of_nonpos_of_nonpos hθ.le hy)]
      simp [neg_mul]
    · intro y hy
      rw [persistenceProbStarted_one hξ0.le hξ1.le θ y,
        integral_laplaceDensity_Ioi_of_nonpos ξ (mul_nonpos_of_nonpos_of_nonneg hθ.le hy)]
      simp
  | succ n hn ih =>
    have h1ξ : 1 - ξ ≠ 0 := (sub_pos.mpr hξ1).ne'
    have hnot : (1 : ℕ) ∉ (Finset.Icc 1 n).image (· + 1) := by simp
    have hnonpos :
        ∀ y ≤ 0,
          persistenceProbStarted ξ θ y (n + 1) =
            ∑ j ∈ Finset.Icc 1 (n + 1),
              (ξ - 1) ^ (j - 1) * negR θ ξ (n + 1) (n + 1 - j + 1) /
                QAnalogue.qFactorial (-θ) j * Real.exp (-negAlpha θ j * y) := by
      intro y hy
      have hθy : 0 ≤ θ * y := mul_nonneg_of_nonpos_of_nonpos hθ.le hy
      rw [persistenceProbStarted_succ hξ0.le hξ1.le θ y n]
      let gTerm : ℕ → ℝ → ℝ := fun j x ↦
        (-ξ) ^ (j - 1) * (1 - ξ) * negS θ ξ n (n - j + 1) / QAnalogue.qFactorial (-θ) j *
          (Real.exp (-x) - Real.exp ((negAlpha θ j - 1) * x))
      let gTail : ℝ → ℝ := fun x ↦ negQ θ ξ n * (1 - ξ) * Real.exp (-x)
      have hcongr :
          EqOn (fun x ↦ persistenceProbStarted ξ θ x n * laplaceDensity ξ x)
            (fun x ↦ (∑ j ∈ Finset.Icc 1 n, gTerm j x) + gTail x) (Ioi (θ * y)) := by
        intro x hx
        have hx_pos : 0 < x := lt_of_le_of_lt hθy hx
        dsimp only
        rw [ih.2 x hx_pos.le, laplaceDensity_of_pos ξ hx_pos, add_mul, Finset.sum_mul]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) (by dsimp only [gTail]; ring)
        dsimp only [gTerm]
        have hexp :
            (1 - Real.exp (negAlpha θ j * x)) * ((1 - ξ) * Real.exp (-x)) =
              (1 - ξ) * (Real.exp (-x) - Real.exp ((negAlpha θ j - 1) * x)) := by
          rw [sub_mul, one_mul, mul_sub, mul_left_comm (Real.exp _), ← Real.exp_add,
            show negAlpha θ j * x + -x = (negAlpha θ j - 1) * x by ring]
        rw [mul_assoc, hexp]; ring
      have hgTerm_int :
          ∀ j ∈ Finset.Icc 1 n, IntegrableOn (gTerm j) (Ioi (θ * y)) volume := fun j hj ↦
        ((integrableOn_exp_neg_Ioi (θ * y)).sub
          (integrableOn_exp_mul_Ioi (by linarith [negAlpha_neg hθ (Finset.mem_Icc.mp hj).1])
            (θ * y))).const_mul _
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        integral_add (integrable_finsetSum _ hgTerm_int)
          ((integrableOn_exp_neg_Ioi (θ * y)).const_mul _),
        integral_finsetSum _ hgTerm_int]
      have hterm_val :
          ∀ j ∈ Finset.Icc 1 n,
            ∫ x in Ioi (θ * y), gTerm j x =
              (-ξ) ^ (j - 1) * (1 - ξ) * negS θ ξ n (n - j + 1) /
                  QAnalogue.qFactorial (-θ) j * Real.exp (-negAlpha θ 1 * y) -
                (-ξ) ^ (j - 1) * (1 - ξ) * negS θ ξ n (n - j + 1) /
                  QAnalogue.qFactorial (-θ) (j + 1) * Real.exp (-negAlpha θ (j + 1) * y) := by
        intro j hj
        dsimp only [gTerm]
        rw [integral_const_mul,
          integral_exp_sub_exp_mul_Ioi (negAlpha_neg hθ (Finset.mem_Icc.mp hj).1) (θ * y),
          show -(θ * y) = -negAlpha θ 1 * y by simp,
          show (negAlpha θ j - 1) * (θ * y) = -negAlpha θ (j + 1) * y by
            rw [negAlpha_succ]; ring,
          qFactorial_neg_succ]
        field_simp [(one_sub_negAlpha_pos hθ j).ne', (qFactorial_neg_pos hθ j).ne']
      have htail_val :
          ∫ x in Ioi (θ * y), gTail x = negQ θ ξ n * (1 - ξ) * Real.exp (-negAlpha θ 1 * y) := by
        dsimp only [gTail]; rw [integral_const_mul, integral_exp_neg_Ioi]; simp [neg_mul]
      rw [Finset.sum_congr rfl hterm_val, htail_val, Finset.sum_sub_distrib, ← Finset.sum_mul,
        finset_Icc_one_succ n, Finset.sum_insert hnot,
        Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ_injective h)]
      simp only [Nat.sub_self, pow_zero, one_mul, QAnalogue.qFactorial_one_right, div_one]
      have hfirst :
          ((∑ j ∈ Finset.Icc 1 n,
              (-ξ) ^ (j - 1) * (1 - ξ) * negS θ ξ n (n - j + 1) /
                QAnalogue.qFactorial (-θ) j) + negQ θ ξ n * (1 - ξ)) *
            Real.exp (-negAlpha θ 1 * y) =
            negR θ ξ (n + 1) (n + 1) * Real.exp (-negAlpha θ 1 * y) := by
        congr 1; rw [negR_diag_succ θ ξ hn]; congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
        rw [show n - j + 1 = n + 1 - j by omega, neg_eq_neg_one_mul ξ, mul_pow]
      have hsecond :
          (∑ j ∈ Finset.Icc 1 n,
            (-ξ) ^ (j - 1) * (1 - ξ) * negS θ ξ n (n - j + 1) /
              QAnalogue.qFactorial (-θ) (j + 1) * Real.exp (-negAlpha θ (j + 1) * y)) =
            -∑ j ∈ Finset.Icc 1 n,
              (ξ - 1) ^ ((j + 1) - 1) * negR θ ξ (n + 1) (n + 1 - (j + 1) + 1) /
                QAnalogue.qFactorial (-θ) (j + 1) * Real.exp (-negAlpha θ (j + 1) * y) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
        rw [Nat.add_sub_cancel, negR_of_lt θ ξ (by omega) (by omega),
          show n + 1 - (j + 1) + 1 = n - j + 1 by omega,
          show n + 1 - (n - j + 1) - 1 = j - 1 by omega, show n + 1 - 1 = n from rfl,
          neg_eq_neg_one_mul ξ, mul_pow]
        calc (-1 : ℝ) ^ (j - 1) * ξ ^ (j - 1) * (1 - ξ) * negS θ ξ n (n - j + 1) /
              QAnalogue.qFactorial (-θ) (j + 1) * Real.exp (-negAlpha θ (j + 1) * y)
            = -(-((-1 : ℝ) ^ (j - 1) * ξ ^ (j - 1) * (1 - ξ))) * negS θ ξ n (n - j + 1) /
              QAnalogue.qFactorial (-θ) (j + 1) * Real.exp (-negAlpha θ (j + 1) * y) := by ring
          _ = -((ξ - 1) ^ j * (ξ / (1 - ξ)) ^ (j - 1)) * negS θ ξ n (n - j + 1) /
              QAnalogue.qFactorial (-θ) (j + 1) * Real.exp (-negAlpha θ (j + 1) * y) := by
              rw [sub_one_pow_mul_div_pow h1ξ hj1]
          _ = -((ξ - 1) ^ j * ((ξ / (1 - ξ)) ^ (j - 1) * negS θ ξ n (n - j + 1)) /
              QAnalogue.qFactorial (-θ) (j + 1) * Real.exp (-negAlpha θ (j + 1) * y)) := by ring
      rw [show n + 1 - 1 + 1 = n + 1 by omega]
      simp only [Nat.succ_eq_add_one]
      rw [sub_add_eq_add_sub, ← add_mul, hfirst, hsecond, sub_neg_eq_add]
    refine ⟨hnonpos, fun y hy ↦ ?_⟩
    have hθy : θ * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hθ.le hy
    have hint_full :
        Integrable (fun x ↦ persistenceProbStarted ξ θ x n * laplaceDensity ξ x) volume := by
      refine (integrable_laplaceDensity ξ).mono'
        ((measurable_persistenceProbStarted hξ0.le hξ1.le θ n).mul
          (measurable_laplaceDensity ξ)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (persistenceProbStarted_nonneg _ _ _ _)
        (laplaceDensity_nonneg hξ0.le hξ1.le x))]
      exact mul_le_of_le_one_left (laplaceDensity_nonneg hξ0.le hξ1.le x)
        (persistenceProbStarted_le_one hξ0.le hξ1.le θ x n)
    rw [persistenceProbStarted_succ hξ0.le hξ1.le θ y n,
      setIntegral_congr_set (iOi_ae_eq_Ioo_union_Ioi hθy),
      setIntegral_union
        (disjoint_left.mpr fun x (hx1 : x ∈ Ioo (θ * y) 0) (hx2 : x ∈ Ioi 0) ↦
          not_lt_of_gt hx2 hx1.2)
        measurableSet_Ioi hint_full.integrableOn hint_full.integrableOn]
    have hIoi0 :
        ∫ x in Ioi 0, persistenceProbStarted ξ θ x n * laplaceDensity ξ x = negQ θ ξ (n + 1) := by
      have hp0 :
          ∫ x in Ioi 0, persistenceProbStarted ξ θ x n * laplaceDensity ξ x =
            persistenceProbStarted ξ θ 0 (n + 1) := by
        rw [persistenceProbStarted_succ hξ0.le hξ1.le θ 0 n, mul_zero]
      rw [hp0, hnonpos 0 le_rfl, negQ_eq_sum_negR θ hξ1.ne (by omega)]; simp
    let fTerm : ℕ → ℝ → ℝ := fun j x ↦
      ξ * (ξ - 1) ^ (j - 1) * negR θ ξ n (n - j + 1) / QAnalogue.qFactorial (-θ) j *
        Real.exp ((1 - negAlpha θ j) * x)
    have hcongr_Ioo :
        EqOn (fun x ↦ persistenceProbStarted ξ θ x n * laplaceDensity ξ x)
          (fun x ↦ ∑ j ∈ Finset.Icc 1 n, fTerm j x) (Ioo (θ * y) 0) := by
      intro x hx; dsimp only
      rw [ih.1 x hx.2.le, laplaceDensity_of_neg ξ hx.2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [fTerm]
      have hexp : Real.exp (-negAlpha θ j * x) * (ξ * Real.exp x) =
          ξ * Real.exp ((1 - negAlpha θ j) * x) := by
        rw [mul_comm ξ, ← mul_assoc, ← Real.exp_add]; ring_nf
      rw [mul_assoc, hexp]; ring
    have hfTerm_int :
        ∀ j ∈ Finset.Icc 1 n, IntegrableOn (fTerm j) (Ioo (θ * y) 0) volume := fun j _ ↦
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hIoo :
        ∫ x in Ioo (θ * y) 0, persistenceProbStarted ξ θ x n * laplaceDensity ξ x =
          ∑ j ∈ Finset.Icc 1 n,
            (-ξ) ^ j * negS θ ξ (n + 1) (n - j + 1) / QAnalogue.qFactorial (-θ) (j + 1) *
              (1 - Real.exp (negAlpha θ (j + 1) * y)) := by
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr_Ioo, integral_finsetSum _ hfTerm_int]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      have h1aj : 0 < 1 - negAlpha θ j := one_sub_negAlpha_pos hθ j
      dsimp only [fTerm]
      rw [integral_const_mul, integral_exp_mul_Ioo_zero h1aj hθy,
        show (1 - negAlpha θ j) * (θ * y) = negAlpha θ (j + 1) * y by rw [negAlpha_succ]; ring,
        qFactorial_neg_succ, negS_of_lt θ ξ (by omega) (by omega),
        show n + 1 - (n - j + 1) - 1 = j - 1 by omega, show n + 1 - 1 = n from rfl]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      rw [Nat.add_sub_cancel, div_pow, show ξ - 1 = -(1 - ξ) from by ring, neg_pow,
        neg_eq_neg_one_mul ξ, mul_pow, pow_succ' (-1 : ℝ) d, pow_succ' ξ d]
      field_simp [hξ0.ne', h1aj.ne', (qFactorial_neg_pos hθ _).ne']
    rw [hIoo, hIoi0]
    congr 1
    rw [finset_Icc_one_succ n, Finset.sum_insert hnot,
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ_injective h),
      show n + 1 - 1 + 1 = n + 1 by omega, negS_diag θ ξ (by omega)]
    simp only [mul_zero, zero_div, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [show n + 1 - (j + 1) + 1 = n - j + 1 by omega]

/-- Lemma 4.1 (`pers_prob_neg_theta`, Case $y \le 0$): explicit finite-sum representation of
$p_n^{\xi, y}(\theta)$ for $\theta < 0$, $\xi \in (0, 1)$, $n \ge 1$, and $y \le 0$. -/
theorem persistenceProbStarted_eq_neg_theta_nonpos {θ ξ : ℝ} (hθ : θ < 0)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : y ≤ 0) :
    persistenceProbStarted ξ θ y n =
      ∑ j ∈ Finset.Icc 1 n,
        (ξ - 1) ^ (j - 1) * negR θ ξ n (n - j + 1) / QAnalogue.qFactorial (-θ) j *
          Real.exp (-negAlpha θ j * y) :=
  (pers_prob_neg_theta_both hθ hξ0 hξ1 n hn).1 y hy

/-- Lemma 4.1 (`pers_prob_neg_theta`, Case $y \ge 0$): explicit finite-sum representation of
$p_n^{\xi, y}(\theta)$ for $\theta < 0$, $\xi \in (0, 1)$, $n \ge 1$, and $y \ge 0$. -/
theorem persistenceProbStarted_eq_neg_theta_nonneg {θ ξ : ℝ} (hθ : θ < 0)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    persistenceProbStarted ξ θ y n =
      (∑ j ∈ Finset.Icc 1 n,
        (-ξ) ^ (j - 1) * negS θ ξ n (n - j + 1) / QAnalogue.qFactorial (-θ) j *
          (1 - Real.exp (negAlpha θ j * y))) + negQ θ ξ n :=
  (pers_prob_neg_theta_both hθ hξ0 hξ1 n hn).2 y hy

/-- Lemma 4.1 (`pers_prob_neg_theta`, Lemma 9 of `[AR]`): explicit formula for
$p_n^{\xi, y}(\theta)$ for $\theta < 0$, $\xi \in (0, 1)$, and $n \ge 1$. -/
theorem pers_prob_neg_theta {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (∀ y ≤ 0,
      persistenceProbStarted ξ θ y n =
        ∑ j ∈ Finset.Icc 1 n,
          (ξ - 1) ^ (j - 1) * negR θ ξ n (n - j + 1) / QAnalogue.qFactorial (-θ) j *
            Real.exp (-negAlpha θ j * y)) ∧
    (∀ y ≥ 0,
      persistenceProbStarted ξ θ y n =
        (∑ j ∈ Finset.Icc 1 n,
          (-ξ) ^ (j - 1) * negS θ ξ n (n - j + 1) / QAnalogue.qFactorial (-θ) j *
            (1 - Real.exp (negAlpha θ j * y))) + negQ θ ξ n) :=
  pers_prob_neg_theta_both hθ hξ0 hξ1 n hn

lemma negQ_eq_persistenceProbStarted_zero {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    negQ θ ξ n = persistenceProbStarted ξ θ 0 n := by
  rw [persistenceProbStarted_eq_neg_theta_nonneg hθ hξ0 hξ1 hn le_rfl]; simp

lemma negQ_nonneg {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (n : ℕ) :
    0 ≤ negQ θ ξ n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [negQ_eq_persistenceProbStarted_zero hθ hξ0 hξ1 (Nat.succ_pos k)]
    exact persistenceProbStarted_nonneg _ _ _ _

lemma negQ_le_one {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (n : ℕ) :
    negQ θ ξ n ≤ 1 := by
  cases n with
  | zero => simp
  | succ k =>
    rw [negQ_eq_persistenceProbStarted_zero hθ hξ0 hξ1 (Nat.succ_pos k)]
    exact persistenceProbStarted_le_one hξ0.le hξ1.le θ 0 (k + 1)

/-! ### Exponential bounds, series definitions, and positive convergence radii -/

/-- Generating series $R^j(z) = \sum_{n=1}^\infty r_n^{n+j-1} z^n$ (indexed from $n + 1 \ge 1$). -/
noncomputable def negRSeries (θ ξ : ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (negR θ ξ (n + j) (n + 1) : ℂ) * z ^ (n + 1)

/-- Generating series $S^j(z) = \sum_{n=1}^\infty s_n^{n+j-1} z^n$ (indexed from $n + 1 \ge 1$). -/
noncomputable def negSSeries (θ ξ : ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (negS θ ξ (n + j) (n + 1) : ℂ) * z ^ (n + 1)

/-- Generating series $Q(z) = \sum_{n=1}^\infty q_n z^n$ (indexed from $n + 1 \ge 1$). -/
noncomputable def negQSeries (θ ξ : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (negQ θ ξ (n + 1) : ℂ) * z ^ (n + 1)

lemma negRSeries_def (θ ξ : ℝ) (j : ℕ) (z : ℂ) :
    negRSeries θ ξ j z = ∑' n : ℕ, (negR θ ξ (n + j) (n + 1) : ℂ) * z ^ (n + 1) := by
  unfold negRSeries; rfl

lemma negSSeries_def (θ ξ : ℝ) (j : ℕ) (z : ℂ) :
    negSSeries θ ξ j z = ∑' n : ℕ, (negS θ ξ (n + j) (n + 1) : ℂ) * z ^ (n + 1) := by
  unfold negSSeries; rfl

lemma negQSeries_def (θ ξ : ℝ) (z : ℂ) :
    negQSeries θ ξ z = ∑' n : ℕ, (negQ θ ξ (n + 1) : ℂ) * z ^ (n + 1) := by
  unfold negQSeries; rfl

@[simp] lemma negRSeries_zero (θ ξ : ℝ) (j : ℕ) : negRSeries θ ξ j 0 = 0 := by
  simp [negRSeries_def]

@[simp] lemma negSSeries_zero (θ ξ : ℝ) (j : ℕ) : negSSeries θ ξ j 0 = 0 := by
  simp [negSSeries_def]

@[simp] lemma negQSeries_zero (θ ξ : ℝ) : negQSeries θ ξ 0 = 0 := by
  simp [negQSeries_def]

lemma abs_negR_diag_le_two_pow {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ n : ℕ, 1 ≤ n → |negR θ ξ n n| ≤ (2 : ℝ) ^ n := by
  have hγ_pos : 0 < (1 - ξ) / ξ := div_pos (sub_pos.mpr hξ1) hξ0
  have h1ξ_pos : 0 < 1 - ξ := sub_pos.mpr hξ1
  have hprod_le1 : ξ * (1 - ξ) ≤ 1 := by nlinarith
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [negR_one_one, abs_of_pos h1ξ_pos, pow_one]; linarith
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hk1 : 1 ≤ k := by omega
      rw [negR_diag_succ θ ξ hk1]
      have hterm_le :
          ∀ j ∈ Finset.Icc 1 k,
            |(-1 : ℝ) ^ (j - 1) * ξ ^ (j - 1) * (1 - ξ) * negS θ ξ k (k + 1 - j) /
                QAnalogue.qFactorial (-θ) j| ≤
              (if j = k then (1 : ℝ) else 0) +
                (if Odd (j - 1) then |negR θ ξ (k + 1 - j) (k + 1 - j)| else 0) := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
        have hfac_ge1 : 1 ≤ QAnalogue.qFactorial (-θ) j := one_le_qFactorial_neg hθ j
        have hdiv :
            |(-1 : ℝ) ^ (j - 1) * ξ ^ (j - 1) * (1 - ξ) * negS θ ξ k (k + 1 - j) /
                QAnalogue.qFactorial (-θ) j| ≤
              ξ ^ (j - 1) * (1 - ξ) * |negS θ ξ k (k + 1 - j)| := by
          rw [abs_div, abs_of_pos (zero_lt_one.trans_le hfac_ge1),
            div_le_iff₀ (zero_lt_one.trans_le hfac_ge1)]
          simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos hξ0, abs_of_pos h1ξ_pos]
          exact le_mul_of_one_le_right (by positivity) hfac_ge1
        let i := k + 1 - j
        have hi1 : 1 ≤ i := by omega
        have hk_eq : k = i + (j - 1) := by omega
        rcases Nat.even_or_odd (j - 1) with hev | hodd
        · obtain ⟨m, hm⟩ := hev
          have hj_eq : j - 1 = 2 * m := by omega
          have hmul_eq : ξ ^ (j - 1) * ((1 - ξ) / ξ) ^ m = (ξ * (1 - ξ)) ^ m := by
            rw [hj_eq, two_mul, pow_add, div_pow, mul_pow, mul_assoc,
              mul_div_cancel₀ _ (pow_ne_zero m hξ0.ne')]
          have hS_abs :
              ξ ^ (j - 1) * (1 - ξ) * |negS θ ξ k i| =
                (ξ * (1 - ξ)) ^ m * (1 - ξ) * |negS θ ξ i i| := by
            rw [show negS θ ξ k i = (-1 : ℝ) ^ m * ((1 - ξ) / ξ) ^ m * negS θ ξ i i by
                rw [hk_eq, hj_eq]; exact negS_add_two_mul θ hξ0 hξ1 hi1 m,
              abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
              abs_of_pos hγ_pos]
            calc ξ ^ (j - 1) * (1 - ξ) * (((1 - ξ) / ξ) ^ m * |negS θ ξ i i|)
                = (ξ ^ (j - 1) * ((1 - ξ) / ξ) ^ m) * (1 - ξ) * |negS θ ξ i i| := by ring
              _ = (ξ * (1 - ξ)) ^ m * (1 - ξ) * |negS θ ξ i i| := by rw [hmul_eq]
          have hle1 : ξ ^ (j - 1) * (1 - ξ) * |negS θ ξ k i| ≤ if j = k then (1 : ℝ) else 0 := by
            rcases eq_or_lt_of_le hi1 with hi_eq | hi_ge2
            · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd (by omega) hne), hS_abs, ← hi_eq,
                negS_one_one, abs_of_pos hξ0]
              have hm_le : (ξ * (1 - ξ)) ^ m ≤ 1 := pow_le_one₀ (by positivity) hprod_le1
              calc (ξ * (1 - ξ)) ^ m * (1 - ξ) * ξ ≤ 1 * 1 * 1 :=
                    mul_le_mul (mul_le_mul hm_le (by linarith) (by positivity) zero_le_one)
                      hξ1.le hξ0.le (by positivity)
                _ = 1 := by ring
            · rw [hS_abs, negS_diag θ ξ hi_ge2, abs_zero, mul_zero]; split_ifs <;> norm_num
          exact hdiv.trans (hle1.trans (le_add_of_nonneg_right (by split_ifs <;> positivity)))
        · obtain ⟨m, hm⟩ := hodd
          have hmul_eq : ξ ^ (j - 1) * ((1 - ξ) / ξ) ^ m = ξ * (ξ * (1 - ξ)) ^ m := by
            rw [hm, two_mul, add_assoc, pow_add, pow_succ', div_pow, mul_pow]
            have hξm : ξ ^ m ≠ 0 := pow_ne_zero m hξ0.ne'
            field_simp [hξm]
          have hm_le : (ξ * (1 - ξ)) ^ m ≤ 1 := pow_le_one₀ (by positivity) hprod_le1
          have hprod : ξ * (1 - ξ) * (ξ * (1 - ξ)) ^ m ≤ 1 := by
            calc ξ * (1 - ξ) * (ξ * (1 - ξ)) ^ m ≤ 1 * 1 := by gcongr
              _ = 1 := one_mul 1
          have hle2 : ξ ^ (j - 1) * (1 - ξ) * |negS θ ξ k i| ≤ |negR θ ξ i i| := by
            rw [show negS θ ξ k i =
                  (-1 : ℝ) ^ (m + 1) * ((1 - ξ) / ξ) ^ m * negR θ ξ i i by
                rw [hk_eq, hm]; exact negS_add_two_mul_add_one θ hξ0 hξ1 hi1 m,
              abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
              abs_of_pos hγ_pos,
              show ξ ^ (j - 1) * (1 - ξ) * (((1 - ξ) / ξ) ^ m * |negR θ ξ i i|) =
                (ξ ^ (j - 1) * ((1 - ξ) / ξ) ^ m) * (1 - ξ) * |negR θ ξ i i| by ring,
              hmul_eq]
            calc ξ * (ξ * (1 - ξ)) ^ m * (1 - ξ) * |negR θ ξ i i|
                = (ξ * (1 - ξ) * (ξ * (1 - ξ)) ^ m) * |negR θ ξ i i| := by ring
              _ ≤ 1 * |negR θ ξ i i| := mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
              _ = |negR θ ξ i i| := one_mul _
          have hodd_ite :
              (if Odd (j - 1) then |negR θ ξ i i| else 0) = |negR θ ξ i i| :=
            ite_eq_left_iff.mpr fun hne ↦ absurd ⟨m, hm⟩ hne
          refine hdiv.trans (hle2.trans ?_)
          rw [hodd_ite]
          exact le_add_of_nonneg_left (by split_ifs <;> norm_num)
      have h1_sum : (∑ j ∈ Finset.Icc 1 k, if j = k then (1 : ℝ) else 0) ≤ 1 := by
        rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
      have h2_sum :
          (∑ j ∈ Finset.Icc 1 k, if Odd (j - 1) then |negR θ ξ (k + 1 - j) (k + 1 - j)| else 0) ≤
            (2 : ℝ) ^ (k + 1) - 2 := by
        have hstep1 :
            (∑ j ∈ Finset.Icc 1 k,
              if Odd (j - 1) then |negR θ ξ (k + 1 - j) (k + 1 - j)| else 0) ≤
              ∑ j ∈ Finset.Icc 1 k, (2 : ℝ) ^ (k + 1 - j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
          split_ifs
          · exact ih (k + 1 - j) (by omega) (by omega)
          · positivity
        have hbij :
            ∑ j ∈ Finset.Icc 1 k, (2 : ℝ) ^ (k + 1 - j) =
              ∑ m ∈ Finset.Icc 1 k, (2 : ℝ) ^ m :=
          Finset.sum_bij (fun j _ ↦ k + 1 - j)
            (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
            (fun a ha b hb hab ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
            (fun m hm ↦ by
              simp only [Finset.mem_Icc] at hm
              exact ⟨k + 1 - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
            (fun _ _ ↦ rfl)
        have hgeom : ∑ m ∈ Finset.Icc 1 k, (2 : ℝ) ^ m = (2 : ℝ) ^ (k + 1) - 2 := by
          clear * -
          induction k with
          | zero => simp
          | succ k ihk => rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ihk, pow_succ]; ring
        exact hstep1.trans_eq (hbij.trans hgeom)
      have hq_bound : |negQ θ ξ k * (1 - ξ)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (negQ_nonneg hθ hξ0 hξ1 k), abs_of_pos h1ξ_pos]
        nlinarith [negQ_nonneg hθ hξ0 hξ1 k, negQ_le_one hθ hξ0 hξ1 k]
      calc
        |(∑ j ∈ Finset.Icc 1 k,
              (-1 : ℝ) ^ (j - 1) * ξ ^ (j - 1) * (1 - ξ) * negS θ ξ k (k + 1 - j) /
                QAnalogue.qFactorial (-θ) j) + negQ θ ξ k * (1 - ξ)|
          ≤ (∑ j ∈ Finset.Icc 1 k,
              |(-1 : ℝ) ^ (j - 1) * ξ ^ (j - 1) * (1 - ξ) * negS θ ξ k (k + 1 - j) /
                QAnalogue.qFactorial (-θ) j|) + |negQ θ ξ k * (1 - ξ)| :=
            (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
        _ ≤ (∑ j ∈ Finset.Icc 1 k,
              ((if j = k then (1 : ℝ) else 0) +
                (if Odd (j - 1) then |negR θ ξ (k + 1 - j) (k + 1 - j)| else 0))) + 1 :=
            add_le_add (Finset.sum_le_sum hterm_le) hq_bound
        _ = (∑ j ∈ Finset.Icc 1 k, if j = k then (1 : ℝ) else 0) +
              (∑ j ∈ Finset.Icc 1 k,
                if Odd (j - 1) then |negR θ ξ (k + 1 - j) (k + 1 - j)| else 0) + 1 := by
            rw [Finset.sum_add_distrib]
        _ ≤ 1 + ((2 : ℝ) ^ (k + 1) - 2) + 1 := add_le_add (add_le_add h1_sum h2_sum) le_rfl
        _ = (2 : ℝ) ^ (k + 1) := by ring

lemma exists_exp_bound_negR_diag {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ r₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → |negR θ ξ n n| ≤ C * r₀⁻¹ ^ n := by
  refine ⟨1 / 2, by norm_num, 1, one_pos, fun n hn ↦ ?_⟩
  simpa [one_div, inv_inv, one_mul] using abs_negR_diag_le_two_pow hθ hξ0 hξ1 n hn

private lemma summable_and_analyticOnNhd_shifted_series {c : ℕ → ℝ} {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) (hbound : ∀ n : ℕ, |c n| ≤ C * R ^ (n + 1)) :
    (∀ z : ℂ, ‖z‖ < R⁻¹ → Summable fun n : ℕ ↦ (c n : ℂ) * z ^ (n + 1)) ∧
      AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' n : ℕ, (c n : ℂ) * z ^ (n + 1)) (Metric.ball 0 R⁻¹) := by
  have hsumm : ∀ z : ℂ, ‖z‖ < R⁻¹ → Summable fun n : ℕ ↦ (c n : ℂ) * z ^ (n + 1) := by
    intro z hz
    have hRz_lt : R * ‖z‖ < 1 :=
      (mul_lt_mul_of_pos_left hz hR).trans_eq (mul_inv_cancel₀ hR.ne')
    have hgeom : Summable fun n : ℕ ↦ C * (R * ‖z‖) ^ (n + 1) :=
      ((summable_geometric_of_lt_one (mul_nonneg hR.le (norm_nonneg z)) hRz_lt).comp_injective
        Nat.succ_injective).mul_left C
    refine Summable.of_norm_bounded hgeom fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, mul_pow]
    calc |c n| * ‖z‖ ^ (n + 1)
        ≤ (C * R ^ (n + 1)) * ‖z‖ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg (norm_nonneg z) (n + 1))
      _ = C * (R ^ (n + 1) * ‖z‖ ^ (n + 1)) := by ring
  refine ⟨hsumm, ?_⟩
  let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | n + 1 => (c n : ℂ)
  let rNN : NNReal := ⟨R⁻¹, (inv_pos.mpr hR).le⟩
  have hrNN_pos : (0 : NNReal) < rNN := inv_pos.mpr hR
  have hrNN_le : (rNN : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    cases k with
    | zero => simp [a, hC]
    | succ n =>
      have hn : ‖a (n + 1)‖ = |c n| := by simp [a, Complex.norm_real, Real.norm_eq_abs]
      rw [hn]
      change |c n| * (R⁻¹) ^ (n + 1) ≤ C
      calc |c n| * (R⁻¹) ^ (n + 1)
          ≤ (C * R ^ (n + 1)) * (R⁻¹) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg (inv_nonneg.mpr hR.le) (n + 1))
        _ = C * (R * R⁻¹) ^ (n + 1) := by rw [mul_pow]; ring
        _ = C := by rw [mul_inv_cancel₀ hR.ne', one_pow, mul_one]
  have hps :
      HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalars ℂ a).sum
        (FormalMultilinearSeries.ofScalars ℂ a) 0 (rNN : ENNReal) :=
    ((FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall
      ((ENNReal.coe_pos.mpr hrNN_pos).trans_le hrNN_le)).mono
      (ENNReal.coe_pos.mpr hrNN_pos) hrNN_le
  have hsub : Metric.ball (0 : ℂ) R⁻¹ ⊆ Metric.eball 0 (rNN : ENNReal) := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact ENNReal.coe_lt_coe.mpr hz
  refine (hps.analyticOnNhd.mono hsub).congr Metric.isOpen_ball fun z hz ↦ ?_
  have hhas : HasSum (fun k : ℕ ↦ a k * z ^ k)
      ((FormalMultilinearSeries.ofScalars ℂ a).sum z) := by
    simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
      hps.hasSum (hsub hz)
  rw [← hasSum_nat_add_iff' 1] at hhas
  exact (by simpa [a] using hhas : HasSum (fun n : ℕ ↦ (c n : ℂ) * z ^ (n + 1))
    ((FormalMultilinearSeries.ofScalars ℂ a).sum z)).tsum_eq.symm

private lemma abs_negS_diag_le_two_pow {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (θ : ℝ) (n : ℕ) :
    |negS θ ξ (n + 1) (n + 1)| ≤ (2 : ℝ) ^ (n + 1) := by
  cases n with
  | zero => rw [zero_add, negS_one_one, abs_of_pos hξ0, pow_one]; linarith
  | succ k => rw [negS_diag θ ξ (by omega), abs_zero]; positivity

private lemma abs_negR_le_bound {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (j n : ℕ) :
    |negR θ ξ (n + j) (n + 1)| ≤
      ((1 - ξ) / ξ) ^ (-(((j - 1) / 2 : ℕ) : ℤ)) * (2 : ℝ) ^ (n + 1) := by
  have hγ_pos : 0 < (1 - ξ) / ξ := div_pos (sub_pos.mpr hξ1) hξ0
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [negR_of_gt θ ξ (by omega), abs_zero]
    exact mul_nonneg (zpow_nonneg hγ_pos.le _) (by positivity)
  · rw [show n + j = (n + 1) + (j - 1) by omega]
    rcases Nat.even_or_odd (j - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h2m : j - 1 = 2 * m := by omega
      have hdiv : (j - 1) / 2 = m := by omega
      rw [hdiv, h2m, negR_add_two_mul θ hξ0 hξ1 (by omega) m, abs_mul, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, abs_zpow, abs_of_pos hγ_pos]
      exact mul_le_mul_of_nonneg_left
        (abs_negR_diag_le_two_pow hθ hξ0 hξ1 (n + 1) (by omega)) (zpow_nonneg hγ_pos.le _)
    · have hdiv : (j - 1) / 2 = m := by omega
      rw [hdiv, hm, negR_add_two_mul_add_one θ hξ0 hξ1 (by omega) m, abs_mul, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, abs_zpow, abs_of_pos hγ_pos]
      exact mul_le_mul_of_nonneg_left (abs_negS_diag_le_two_pow hξ0 hξ1 θ n)
        (zpow_nonneg hγ_pos.le _)

private lemma abs_negS_le_bound {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (j n : ℕ) :
    |negS θ ξ (n + j) (n + 1)| ≤ ((1 - ξ) / ξ) ^ ((j - 1) / 2) * (2 : ℝ) ^ (n + 1) := by
  have hγ_pos : 0 < (1 - ξ) / ξ := div_pos (sub_pos.mpr hξ1) hξ0
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [negS_of_gt θ ξ (by omega), abs_zero]; positivity
  · rw [show n + j = (n + 1) + (j - 1) by omega]
    rcases Nat.even_or_odd (j - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h2m : j - 1 = 2 * m := by omega
      have hdiv : (j - 1) / 2 = m := by omega
      rw [hdiv, h2m, negS_add_two_mul θ hξ0 hξ1 (by omega) m, abs_mul, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_of_pos hγ_pos]
      exact mul_le_mul_of_nonneg_left (abs_negS_diag_le_two_pow hξ0 hξ1 θ n)
        (pow_nonneg hγ_pos.le _)
    · have hdiv : (j - 1) / 2 = m := by omega
      rw [hdiv, hm, negS_add_two_mul_add_one θ hξ0 hξ1 (by omega) m, abs_mul, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_of_pos hγ_pos]
      exact mul_le_mul_of_nonneg_left
        (abs_negR_diag_le_two_pow hθ hξ0 hξ1 (n + 1) (by omega)) (pow_nonneg hγ_pos.le _)

lemma summable_negRSeries_of_norm_lt_half {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    Summable fun n : ℕ ↦ (negR θ ξ (n + j) (n + 1) : ℂ) * z ^ (n + 1) := by
  have hγ_pos : 0 < (1 - ξ) / ξ := div_pos (sub_pos.mpr hξ1) hξ0
  exact (summable_and_analyticOnNhd_shifted_series
    (c := fun n ↦ negR θ ξ (n + j) (n + 1))
    (zpow_pos hγ_pos _).le two_pos (abs_negR_le_bound hθ hξ0 hξ1 j)).1 z
    (by simpa [one_div] using hz)

lemma summable_negSSeries_of_norm_lt_half {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    Summable fun n : ℕ ↦ (negS θ ξ (n + j) (n + 1) : ℂ) * z ^ (n + 1) := by
  have hγ_pos : 0 < (1 - ξ) / ξ := div_pos (sub_pos.mpr hξ1) hξ0
  exact (summable_and_analyticOnNhd_shifted_series
    (c := fun n ↦ negS θ ξ (n + j) (n + 1))
    (pow_pos hγ_pos _).le two_pos (abs_negS_le_bound hθ hξ0 hξ1 j)).1 z
    (by simpa [one_div] using hz)

lemma summable_negQSeries_of_norm_lt_one {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ (negQ θ ξ (n + 1) : ℂ) * z ^ (n + 1) := by
  have hbound : ∀ n : ℕ, |negQ θ ξ (n + 1)| ≤ (1 : ℝ) * (1 : ℝ) ^ (n + 1) := fun n ↦ by
    rw [abs_of_nonneg (negQ_nonneg hθ hξ0 hξ1 (n + 1)), one_pow, one_mul]
    exact negQ_le_one hθ hξ0 hξ1 (n + 1)
  exact (summable_and_analyticOnNhd_shifted_series
    (c := fun n ↦ negQ θ ξ (n + 1)) zero_le_one one_pos hbound).1 z (by simpa using hz)

lemma analyticOnNhd_negRSeries_ball {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (j : ℕ) : AnalyticOnNhd ℂ (negRSeries θ ξ j) (Metric.ball 0 (1 / 2)) := by
  have hγ_pos : 0 < (1 - ξ) / ξ := div_pos (sub_pos.mpr hξ1) hξ0
  have h := (summable_and_analyticOnNhd_shifted_series
    (c := fun n ↦ negR θ ξ (n + j) (n + 1))
    (zpow_pos hγ_pos _).le two_pos (abs_negR_le_bound hθ hξ0 hξ1 j)).2
  rw [show negRSeries θ ξ j =
    fun z : ℂ ↦ ∑' n : ℕ, (negR θ ξ (n + j) (n + 1) : ℂ) * z ^ (n + 1) from
      funext (negRSeries_def θ ξ j)]
  simpa [one_div] using h

lemma analyticOnNhd_negSSeries_ball {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (j : ℕ) : AnalyticOnNhd ℂ (negSSeries θ ξ j) (Metric.ball 0 (1 / 2)) := by
  have hγ_pos : 0 < (1 - ξ) / ξ := div_pos (sub_pos.mpr hξ1) hξ0
  have h := (summable_and_analyticOnNhd_shifted_series
    (c := fun n ↦ negS θ ξ (n + j) (n + 1))
    (pow_pos hγ_pos _).le two_pos (abs_negS_le_bound hθ hξ0 hξ1 j)).2
  rw [show negSSeries θ ξ j =
    fun z : ℂ ↦ ∑' n : ℕ, (negS θ ξ (n + j) (n + 1) : ℂ) * z ^ (n + 1) from
      funext (negSSeries_def θ ξ j)]
  simpa [one_div] using h

lemma analyticOnNhd_negQSeries_ball {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    AnalyticOnNhd ℂ (negQSeries θ ξ) (Metric.ball 0 1) := by
  have hbound : ∀ n : ℕ, |negQ θ ξ (n + 1)| ≤ (1 : ℝ) * (1 : ℝ) ^ (n + 1) := fun n ↦ by
    rw [abs_of_nonneg (negQ_nonneg hθ hξ0 hξ1 (n + 1)), one_pow, one_mul]
    exact negQ_le_one hθ hξ0 hξ1 (n + 1)
  have h := (summable_and_analyticOnNhd_shifted_series
    (c := fun n ↦ negQ θ ξ (n + 1)) zero_le_one one_pos hbound).2
  rw [show negQSeries θ ξ =
    fun z : ℂ ↦ ∑' n : ℕ, (negQ θ ξ (n + 1) : ℂ) * z ^ (n + 1) from
      funext (negQSeries_def θ ξ)]
  simpa using h

theorem exists_radius_negRSeries_negSSeries_negQSeries {θ ξ : ℝ}
    (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (j : ℕ) :
    ∃ r > (0 : ℝ),
      (∀ z : ℂ, ‖z‖ < r →
        Summable (fun n : ℕ ↦ (negR θ ξ (n + j) (n + 1) : ℂ) * z ^ (n + 1)) ∧
        Summable (fun n : ℕ ↦ (negS θ ξ (n + j) (n + 1) : ℂ) * z ^ (n + 1)) ∧
        Summable (fun n : ℕ ↦ (negQ θ ξ (n + 1) : ℂ) * z ^ (n + 1))) ∧
      AnalyticOnNhd ℂ (negRSeries θ ξ j) (Metric.ball 0 r) ∧
      AnalyticOnNhd ℂ (negSSeries θ ξ j) (Metric.ball 0 r) ∧
      AnalyticOnNhd ℂ (negQSeries θ ξ) (Metric.ball 0 r) := by
  refine ⟨1 / 2, by norm_num, fun z hz ↦ ?_,
    analyticOnNhd_negRSeries_ball hθ hξ0 hξ1 j,
    analyticOnNhd_negSSeries_ball hθ hξ0 hξ1 j,
    (analyticOnNhd_negQSeries_ball hθ hξ0 hξ1).mono
      (Metric.ball_subset_ball (by norm_num))⟩
  exact ⟨summable_negRSeries_of_norm_lt_half hθ hξ0 hξ1 j hz,
    summable_negSSeries_of_norm_lt_half hθ hξ0 hξ1 j hz,
    summable_negQSeries_of_norm_lt_one hθ hξ0 hξ1 (hz.trans (by norm_num))⟩

/-! ### Lemma 4.6 (`roc_P_not_depending_on_y`): radius of convergence independent of $y$ -/

private lemma integrable_persistenceProbStarted_mul_laplace' {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (θ : ℝ) (n : ℕ) :
    Integrable (fun y ↦ persistenceProbStarted ξ θ y n * laplaceDensity ξ y) volume := by
  refine (integrable_laplaceDensity ξ).mono'
    ((measurable_persistenceProbStarted hξ0 hξ1 θ n).mul
      (measurable_laplaceDensity ξ)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (persistenceProbStarted_nonneg ξ θ y n)
    (laplaceDensity_nonneg hξ0 hξ1 y))]
  exact mul_le_of_le_one_left (laplaceDensity_nonneg hξ0 hξ1 y)
    (persistenceProbStarted_le_one hξ0 hξ1 θ y n)

lemma persistenceProbStarted_zero_le_of_pos {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {y : ℝ} (hy : 0 < y) (n : ℕ) :
    persistenceProbStarted ξ θ 0 n ≤ persistenceProbStarted ξ θ y n :=
  persistenceProbStarted_mono_of_theta_neg hξ0.le hξ1.le hθ n hy.le

lemma persistenceProbStarted_le_of_pos {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {y : ℝ} (hy : 0 < y) (n : ℕ) :
    persistenceProbStarted ξ θ y n ≤
      Real.exp y / (1 - ξ) * persistenceProbStarted ξ θ 0 (n + 1) := by
  have hint := integrable_persistenceProbStarted_mul_laplace' hξ0.le hξ1.le θ n
  have h1 :
      persistenceProbStarted ξ θ y n * ((1 - ξ) * Real.exp (-y)) ≤
        ∫ t in Ioi y, persistenceProbStarted ξ θ t n * laplaceDensity ξ t := by
    rw [← integral_laplaceDensity_Ioi_of_nonneg ξ hy.le, ← integral_const_mul]
    refine setIntegral_mono_on
      ((integrable_laplaceDensity ξ).integrableOn.const_mul _) hint.integrableOn
      measurableSet_Ioi fun t ht ↦ mul_le_mul_of_nonneg_right
        (persistenceProbStarted_mono_of_theta_neg hξ0.le hξ1.le hθ n ht.le)
        (laplaceDensity_nonneg hξ0.le hξ1.le t)
  have h2 :
      ∫ t in Ioi y, persistenceProbStarted ξ θ t n * laplaceDensity ξ t ≤
        persistenceProbStarted ξ θ 0 (n + 1) := by
    rw [persistenceProbStarted_succ hξ0.le hξ1.le θ 0 n, mul_zero]
    refine setIntegral_mono_set hint.integrableOn
      (ae_of_all _ fun t ↦ mul_nonneg (persistenceProbStarted_nonneg _ _ _ _)
        (laplaceDensity_nonneg hξ0.le hξ1.le t))
      (Eventually.of_forall fun t ht ↦ hy.trans ht)
  have h1ξ_pos : 0 < 1 - ξ := sub_pos.mpr hξ1
  have hdiv := (le_div_iff₀ (mul_pos h1ξ_pos (Real.exp_pos (-y)))).mpr (h1.trans h2)
  refine hdiv.trans_eq ?_
  rw [Real.exp_neg]; field_simp [h1ξ_pos.ne', (Real.exp_pos y).ne']

lemma persistenceProbStarted_le_zero_of_nonpos {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {y : ℝ} (hy : y ≤ 0) (n : ℕ) :
    persistenceProbStarted ξ θ y n ≤ persistenceProbStarted ξ θ 0 n :=
  persistenceProbStarted_mono_of_theta_neg hξ0.le hξ1.le hθ n hy

lemma persistenceProbStarted_succ_ge_of_nonpos {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {y : ℝ} (hy : y ≤ 0) (n : ℕ) :
    (1 - ξ) * Real.exp (-θ * y) * persistenceProbStarted ξ θ 0 n ≤
      persistenceProbStarted ξ θ y (n + 1) := by
  have hθy : 0 ≤ θ * y := mul_nonneg_of_nonpos_of_nonpos hθ.le hy
  have hint := integrable_persistenceProbStarted_mul_laplace' hξ0.le hξ1.le θ n
  have heval :
      (1 - ξ) * Real.exp (-θ * y) * persistenceProbStarted ξ θ 0 n =
        ∫ t in Ioi (θ * y), persistenceProbStarted ξ θ 0 n * laplaceDensity ξ t := by
    rw [integral_const_mul, integral_laplaceDensity_Ioi_of_nonneg ξ hθy, neg_mul]; ring
  rw [heval, persistenceProbStarted_succ hξ0.le hξ1.le θ y n]
  refine setIntegral_mono_on
    ((integrable_laplaceDensity ξ).integrableOn.const_mul _) hint.integrableOn
    measurableSet_Ioi fun t ht ↦ mul_le_mul_of_nonneg_right
      (persistenceProbStarted_mono_of_theta_neg hξ0.le hξ1.le hθ n (hθy.trans ht.le))
      (laplaceDensity_nonneg hξ0.le hξ1.le t)

lemma summable_persistenceProbStarted_mul_pow_iff {θ ξ : ℝ} (hθ : θ < 0)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (y : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun n : ℕ ↦ persistenceProbStarted ξ θ y n * r ^ n) ↔
      Summable (fun n : ℕ ↦ persistenceProbStarted ξ θ 0 n * r ^ n) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hzero : ∀ x : ℝ,
        Summable (fun n : ℕ ↦ persistenceProbStarted ξ θ x n * (0 : ℝ) ^ n) := fun x ↦ by
      refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      simp only [Finset.mem_singleton] at hn; simp [zero_pow hn]
    exact ⟨fun _ ↦ hzero 0, fun _ ↦ hzero y⟩
  · rcases lt_or_ge 0 y with hy | hy
    · constructor
      · intro hs
        exact Summable.of_nonneg_of_le
          (fun n ↦ mul_nonneg (persistenceProbStarted_nonneg _ _ _ _) (pow_nonneg hr n))
          (fun n ↦ mul_le_mul_of_nonneg_right
            (persistenceProbStarted_zero_le_of_pos hθ hξ0 hξ1 hy n) (pow_nonneg hr n)) hs
      · intro hs
        refine Summable.of_nonneg_of_le
          (fun n ↦ mul_nonneg (persistenceProbStarted_nonneg _ _ _ _) (pow_nonneg hr n))
          (fun n ↦ ?_)
          (((summable_nat_add_iff 1).mpr hs).mul_left (Real.exp y / ((1 - ξ) * r)))
        refine (mul_le_mul_of_nonneg_right
          (persistenceProbStarted_le_of_pos hθ hξ0 hξ1 hy n) (pow_nonneg hr n)).trans_eq ?_
        rw [pow_succ]; field_simp [(sub_pos.mpr hξ1).ne', hr_pos.ne']
    · constructor
      · intro hs
        have hc_pos : 0 < (1 - ξ) * Real.exp (-θ * y) * r :=
          mul_pos (mul_pos (sub_pos.mpr hξ1) (Real.exp_pos (-θ * y))) hr_pos
        refine Summable.of_nonneg_of_le
          (fun n ↦ mul_nonneg (persistenceProbStarted_nonneg _ _ _ _) (pow_nonneg hr n))
          (fun n ↦ (le_inv_mul_iff₀ hc_pos).mpr ?_)
          (((summable_nat_add_iff 1).mpr hs).mul_left (((1 - ξ) * Real.exp (-θ * y) * r)⁻¹))
        calc (1 - ξ) * Real.exp (-θ * y) * r * (persistenceProbStarted ξ θ 0 n * r ^ n)
            = (1 - ξ) * Real.exp (-θ * y) * persistenceProbStarted ξ θ 0 n * r ^ (n + 1) := by
              rw [pow_succ]; ring
          _ ≤ persistenceProbStarted ξ θ y (n + 1) * r ^ (n + 1) :=
              mul_le_mul_of_nonneg_right
                (persistenceProbStarted_succ_ge_of_nonpos hθ hξ0 hξ1 hy n)
                (pow_nonneg hr (n + 1))
      · intro hs
        exact Summable.of_nonneg_of_le
          (fun n ↦ mul_nonneg (persistenceProbStarted_nonneg _ _ _ _) (pow_nonneg hr n))
          (fun n ↦ mul_le_mul_of_nonneg_right
            (persistenceProbStarted_le_zero_of_nonpos hθ hξ0 hξ1 hy n) (pow_nonneg hr n)) hs

lemma summable_norm_persistenceGF_iff {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (y : ℝ) (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖(persistenceProbStarted ξ θ y n : ℂ) * z ^ n‖) ↔
      Summable (fun n : ℕ ↦ ‖(persistenceProbStarted ξ θ 0 n : ℂ) * z ^ n‖) := by
  have heq : ∀ x : ℝ,
      (fun n : ℕ ↦ ‖(persistenceProbStarted ξ θ x n : ℂ) * z ^ n‖) =
        fun n : ℕ ↦ persistenceProbStarted ξ θ x n * ‖z‖ ^ n := fun x ↦ funext fun n ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (persistenceProbStarted_nonneg _ _ _ _),
      norm_pow]
  rw [heq y, heq 0]
  exact summable_persistenceProbStarted_mul_pow_iff hθ hξ0 hξ1 y (norm_nonneg z)

/-- Lemma 4.6 (`roc_P_not_depending_on_y`): for $\theta < 0$ and $\xi \in (0, 1)$, the generating
function $\hat{P}_{\xi, y, \theta}(z)$ has the same radius of convergence as
$\hat{P}_{\xi, 0, \theta}(z)$ for every $y \in \mathbb{R}$. -/
theorem roc_P_not_depending_on_y {θ ξ : ℝ} (hθ : θ < 0) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (y : ℝ) (R : ℝ) :
    (∀ z : ℂ, ‖z‖ < R → Summable fun n : ℕ ↦ (persistenceProbStarted ξ θ y n : ℂ) * z ^ n) ↔
      (∀ z : ℂ, ‖z‖ < R → Summable fun n : ℕ ↦ (persistenceProbStarted ξ θ 0 n : ℂ) * z ^ n) := by
  have hdir : ∀ y₁ y₂ : ℝ,
      (∀ z : ℂ, ‖z‖ < R → Summable fun n : ℕ ↦ (persistenceProbStarted ξ θ y₁ n : ℂ) * z ^ n) →
      (∀ z : ℂ, ‖z‖ < R → Summable fun n : ℕ ↦ (persistenceProbStarted ξ θ y₂ n : ℂ) * z ^ n) := by
    intro y₁ y₂ h yz hyz
    have hr_norm : ‖(‖yz‖ : ℂ)‖ < R := by
      simpa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg yz)] using hyz
    have hsR : Summable fun n : ℕ ↦ persistenceProbStarted ξ θ y₁ n * ‖yz‖ ^ n := by
      refine (Complex.reCLM.summable (h (‖yz‖ : ℂ) hr_norm)).congr fun n ↦ ?_
      change ((persistenceProbStarted ξ θ y₁ n : ℂ) * (‖yz‖ : ℂ) ^ n).re =
        persistenceProbStarted ξ θ y₁ n * ‖yz‖ ^ n
      norm_cast
    have hsR2 : Summable fun n : ℕ ↦ persistenceProbStarted ξ θ y₂ n * ‖yz‖ ^ n :=
      (summable_persistenceProbStarted_mul_pow_iff hθ hξ0 hξ1 y₂ (norm_nonneg yz)).mpr
        ((summable_persistenceProbStarted_mul_pow_iff hθ hξ0 hξ1 y₁ (norm_nonneg yz)).mp hsR)
    refine Summable.of_norm (hsR2.congr fun n ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (persistenceProbStarted_nonneg _ _ _ _),
      norm_pow]
  exact ⟨hdir y 0, hdir 0 y⟩

end Papers.arxiv_2609_08794
