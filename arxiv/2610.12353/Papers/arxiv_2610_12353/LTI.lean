module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Parham Oveissi and Ankit Goel, "Asymptotically Vanishing Excitation Without Loss of Parameter
Convergence", arXiv:2610.12353 (v1), https://arxiv.org/abs/2610.12353. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_12353.RLS
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Order.Compact

/-!
# Discrete-Time SISO LTI Systems, Impulse Response, and Minimal Non-Cancellation

This module formalizes the $n$th-order strictly proper discrete-time SISO LTI plant
$$y_k = -a_1 y_{k-1} - \cdots - a_n y_{k-n} + b_1 u_{k-1} + \cdots + b_n u_{k-n}$$
from Section II.A and Appendix A.4 of Oveissi and Goel, *Asymptotically Vanishing Excitation
Without Loss of Parameter Convergence* (`arXiv:2610.12353`): its regression representation
$y_k = \phi_k^\top \theta$, causal impulse response and BIBO stability regressor bounds, exact
causal past/future regressor decomposition, and the pole-zero non-cancellation theorem for minimal
plants.

## Main declarations

* `Papers.«arxiv-2610.12353».SISOPlant`: canonical $n$th-order strictly proper discrete-time
  SISO LTI system with denominator coefficients `a : Fin n → ℝ`, numerator coefficients
  `b : Fin n → ℝ`, monic denominator polynomial `denomPoly`, numerator polynomial `numerPoly`,
  parameter vector `paramVec`, and minimality predicate `IsMinimal` (`0 < n` and coprime
  polynomials).
* `Papers.«arxiv-2610.12353».SISOPlant.output`, `Papers.«arxiv-2610.12353».regressorVec`,
  `Papers.«arxiv-2610.12353».SISOPlant.output_eq_dotProduct_paramVec`: causal difference equation,
  $2n$-dimensional regressor $\phi_k = (-y_{k-1},\ldots,-y_{k-n},u_{k-1},\ldots,u_{k-n})^\top$,
  and exact regression identity $y_k = \phi_k^\top \theta$.
* `Papers.«arxiv-2610.12353».SISOPlant.impulse`,
  `Papers.«arxiv-2610.12353».SISOPlant.output_eq_sum_impulse`,
  `Papers.«arxiv-2610.12353».SISOPlant.IsStable`,
  `Papers.«arxiv-2610.12353».SISOPlant.abs_output_le_of_isStable`,
  `Papers.«arxiv-2610.12353».SISOPlant.regressor_norm_sq_le_of_isStable`: causal impulse response,
  convolution representation, $\ell^1$ BIBO stability, and uniform regressor norm bound
  $\|\phi_k\|_2^2 \le B$ under bounded inputs.
* `Papers.«arxiv-2610.12353».SISOPlant.channelCoeff`,
  `Papers.«arxiv-2610.12353».SISOPlant.dotProduct_regressor_split`: causal past/future decomposition
  $v^\top \phi_i = m_i + \sum_{l=k}^{i-1} c_{i-l}(v) u_l$.
* `Papers.«arxiv-2610.12353».SISOPlant.eq_zero_of_forall_channelCoeff_eq_zero`,
  `Papers.«arxiv-2610.12353».SISOPlant.exists_pos_channelCoeff_sum_min`: coprime pole-zero
  non-cancellation lemma establishing
  $\min_{\|v\|_2=1} \sum_{d=1}^{2n} (2n + 1 - d)\, c_d(v)^2 > 0$ for every minimal $n$th-order
  plant.

## Source correspondence

Corresponds to `2026_09_13_main.tex`:
* Section II.A, Equations `\label{eq:system}`–`\label{eq:regression}`: `SISOPlant`, `output`,
  `regressorVec`, `output_eq_dotProduct_paramVec`.
* Appendix `\label{proof:information_bound}` (deterministic LTI impulse-response, BIBO stability,
  causal channel decomposition, and minimal non-cancellation steps): `impulse`,
  `output_eq_sum_impulse`, `regressor_norm_sq_le_of_isStable`, `channelCoeff`,
  `dotProduct_regressor_split`, `eq_zero_of_forall_channelCoeff_eq_zero`,
  `exists_pos_channelCoeff_sum_min`.
-/

@[expose] public section

namespace Papers.arxiv_2610_12353

open Filter Finset Matrix Polynomial Topology
open scoped MatrixOrder

/-! ### Discrete-Time SISO LTI Plants and Regression Representation -/

section SISOPlant

/-- An $n$th-order strictly proper discrete-time SISO LTI transfer function
$$G(q) = \frac{b_1 q^{n-1} + \cdots + b_n}{q^n + a_1 q^{n-1} + \cdots + a_n}$$
parameterized by its denominator coefficients `a : Fin n → ℝ` and numerator coefficients
`b : Fin n → ℝ`. -/
@[ext]
structure SISOPlant (n : ℕ) where
  /-- Denominator coefficients $(a_1, \ldots, a_n)$ of $q^n + a_1 q^{n-1} + \cdots + a_n$. -/
  a : Fin n → ℝ
  /-- Numerator coefficients $(b_1, \ldots, b_n)$ of $b_1 q^{n-1} + \cdots + b_n$. -/
  b : Fin n → ℝ

variable {n : ℕ}

/-- Monic denominator polynomial $A(q) = q^n + \sum_{j=0}^{n-1} a_{j+1} q^{n-1-j}$ of a SISO
plant. -/
noncomputable def SISOPlant.denomPoly (G : SISOPlant n) : Polynomial ℝ :=
  Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (G.a j) * Polynomial.X ^ (n - 1 - j.1)

/-- Definitional expansion of `SISOPlant.denomPoly`. -/
theorem SISOPlant.denomPoly_def (G : SISOPlant n) :
    G.denomPoly =
      Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (G.a j) * Polynomial.X ^ (n - 1 - j.1) := rfl

/-- Numerator polynomial $B(q) = \sum_{j=0}^{n-1} b_{j+1} q^{n-1-j}$ of a SISO plant. -/
noncomputable def SISOPlant.numerPoly (G : SISOPlant n) : Polynomial ℝ :=
  ∑ j : Fin n, Polynomial.C (G.b j) * Polynomial.X ^ (n - 1 - j.1)

/-- Definitional expansion of `SISOPlant.numerPoly`. -/
theorem SISOPlant.numerPoly_def (G : SISOPlant n) :
    G.numerPoly = ∑ j : Fin n, Polynomial.C (G.b j) * Polynomial.X ^ (n - 1 - j.1) := rfl

/-- A SISO LTI plant `G` of order `n` is *minimal* (has no pole-zero cancellations) when $n > 0$
and its denominator and numerator polynomials are coprime in $\mathbb{R}[q]$. -/
def SISOPlant.IsMinimal (G : SISOPlant n) : Prop :=
  0 < n ∧ IsCoprime G.denomPoly G.numerPoly

/-- Definitional expansion of `SISOPlant.IsMinimal`. -/
theorem SISOPlant.isMinimal_def (G : SISOPlant n) :
    G.IsMinimal = (0 < n ∧ IsCoprime G.denomPoly G.numerPoly) := rfl

/-- Characterization of `SISOPlant.IsMinimal`. -/
@[simp, grind =]
theorem SISOPlant.isMinimal_iff (G : SISOPlant n) :
    G.IsMinimal ↔ 0 < n ∧ IsCoprime G.denomPoly G.numerPoly := Iff.rfl

/-- Parameter vector $\theta = (a_1, \ldots, a_n, b_1, \ldots, b_n)^\top \in \mathbb{R}^{2n}$,
indexed by `Fin n ⊕ Fin n`. -/
def SISOPlant.paramVec (G : SISOPlant n) : Fin n ⊕ Fin n → ℝ
  | Sum.inl j => G.a j
  | Sum.inr j => G.b j

/-- Evaluation of `paramVec` on left (denominator) coordinates. -/
@[simp, grind =]
theorem SISOPlant.paramVec_inl (G : SISOPlant n) (j : Fin n) :
    G.paramVec (Sum.inl j) = G.a j := rfl

/-- Evaluation of `paramVec` on right (numerator) coordinates. -/
@[simp, grind =]
theorem SISOPlant.paramVec_inr (G : SISOPlant n) (j : Fin n) :
    G.paramVec (Sum.inr j) = G.b j := rfl

/-- Zero-initial-state output $y_k$ of the difference equation
$$y_k = -\sum_{j=1}^n a_j y_{k-j} + \sum_{j=1}^n b_j u_{k-j}$$
with $y_t = u_t = 0$ for negative indices $t < 0$. -/
def SISOPlant.output (G : SISOPlant n) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    ∑ j : Fin n,
      (if j.1 ≤ k then -G.a j * G.output u (k - j.1) + G.b j * u (k - j.1) else 0)
termination_by k => k

/-- At `k = 0`, the zero-initial-state causal output vanishes. -/
@[simp, grind =]
theorem SISOPlant.output_zero (G : SISOPlant n) (u : ℕ → ℝ) : G.output u 0 = 0 := by
  rw [SISOPlant.output]

/-- Recursive step equation for `SISOPlant.output` at `k + 1`. -/
theorem SISOPlant.output_succ (G : SISOPlant n) (u : ℕ → ℝ) (k : ℕ) :
    G.output u (k + 1) =
      ∑ j : Fin n,
        (if j.1 ≤ k then -G.a j * G.output u (k - j.1) + G.b j * u (k - j.1) else 0) := by
  rw [SISOPlant.output]

/-- The $2n$-dimensional regressor $\phi_k = (-y_{k-1},\ldots,-y_{k-n},u_{k-1},\ldots,u_{k-n})^\top$
associated with input $u$ and output $y$ (with zero padding for $k - 1 - j < 0$). -/
def regressorVec (n : ℕ) (u y : ℕ → ℝ) (k : ℕ) : Fin n ⊕ Fin n → ℝ
  | Sum.inl j => if j.1 < k then -y (k - 1 - j.1) else 0
  | Sum.inr j => if j.1 < k then u (k - 1 - j.1) else 0

/-- Evaluation of `regressorVec` on output-delay coordinates `Sum.inl j`. -/
@[simp, grind =]
theorem regressorVec_inl (n : ℕ) (u y : ℕ → ℝ) (k : ℕ) (j : Fin n) :
    regressorVec n u y k (Sum.inl j) = if j.1 < k then -y (k - 1 - j.1) else 0 := rfl

/-- Evaluation of `regressorVec` on input-delay coordinates `Sum.inr j`. -/
@[simp, grind =]
theorem regressorVec_inr (n : ℕ) (u y : ℕ → ℝ) (k : ℕ) (j : Fin n) :
    regressorVec n u y k (Sum.inr j) = if j.1 < k then u (k - 1 - j.1) else 0 := rfl

/-- At `k = 0`, the causal zero-padded regressor vector is identically `0`. -/
@[simp, grind =]
theorem regressorVec_zero_right (n : ℕ) (u y : ℕ → ℝ) :
    regressorVec n u y 0 = 0 := by
  ext (j | j) <;> simp

/-- For identically zero input and output sequences, `regressorVec` is `0` at every step `k`. -/
@[simp, grind =]
theorem regressorVec_zero_signals (n : ℕ) (k : ℕ) :
    regressorVec n (fun _ ↦ 0) (fun _ ↦ 0) k = 0 := by
  ext (j | j) <;> simp

/-- **Regression identity** (`\label{eq:regression}`): for every $k \in \mathbb{N}$, the causal
output satisfies $y_k = \phi_k^\top \theta$. -/
theorem SISOPlant.output_eq_dotProduct_paramVec (G : SISOPlant n) (u : ℕ → ℝ) (k : ℕ) :
    G.output u k = regressorVec n u (G.output u) k ⬝ᵥ G.paramVec := by
  rw [dotProduct, Fintype.sum_sum_type]
  cases k with
  | zero =>
    simp [SISOPlant.output_zero]
  | succ k =>
    rw [SISOPlant.output_succ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt : j.1 < k + 1 ↔ j.1 ≤ k := Nat.lt_succ_iff
    simp only [regressorVec_inl, regressorVec_inr, SISOPlant.paramVec_inl, SISOPlant.paramVec_inr,
      hlt, Nat.add_sub_cancel_right]
    split_ifs <;> ring

/-- Linearity of `SISOPlant.output` in the input sequence:
$G(q)(c_1 u_1 + c_2 u_2) = c_1 G(q)u_1 + c_2 G(q)u_2$. -/
theorem SISOPlant.output_add_smul (G : SISOPlant n) (c₁ c₂ : ℝ) (u₁ u₂ : ℕ → ℝ) (k : ℕ) :
    G.output (fun t ↦ c₁ * u₁ t + c₂ * u₂ t) k =
      c₁ * G.output u₁ k + c₂ * G.output u₂ k := by
  induction k using Nat.strong_induction_on with | ind k ih =>
    cases k with
    | zero => simp [SISOPlant.output_zero]
    | succ k =>
      rw [SISOPlant.output_succ, SISOPlant.output_succ, SISOPlant.output_succ,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j.1 ≤ k
      · have ihj := ih (k - j.1) (by omega)
        simp only [hjk, ↓reduceIte, ihj]
        ring
      · simp [hjk]

/-- Linearity of the regressor in the input sequence:
$\phi_k(c_1 u_1 + c_2 u_2) = c_1 \phi_k(u_1) + c_2 \phi_k(u_2)$. -/
theorem SISOPlant.regressor_add_smul (G : SISOPlant n) (c₁ c₂ : ℝ) (u₁ u₂ : ℕ → ℝ) (k : ℕ) :
    regressorVec n (fun t ↦ c₁ * u₁ t + c₂ * u₂ t)
        (G.output (fun t ↦ c₁ * u₁ t + c₂ * u₂ t)) k =
      c₁ • regressorVec n u₁ (G.output u₁) k + c₂ • regressorVec n u₂ (G.output u₂) k := by
  ext (j | j)
  · simp only [regressorVec_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rw [G.output_add_smul]; ring
    · ring
  · simp only [regressorVec_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

/-- Causal impulse response sequence $g_d = (G(q)\delta)_d$ where $\delta_0 = 1$ and
$\delta_t = 0$ for $t \ne 0$. Notice $g_0 = 0$ (strictly proper) and $g_1 = b_1$ (for $n \ge 1$). -/
def SISOPlant.impulse (G : SISOPlant n) : ℕ → ℝ :=
  G.output (fun t ↦ if t = 0 then 1 else 0)

/-- At $d = 0$, the strictly proper impulse response vanishes: $g_0 = 0$. -/
@[simp, grind =]
theorem SISOPlant.impulse_zero (G : SISOPlant n) : G.impulse 0 = 0 :=
  G.output_zero _

/-- Causal convolution representation of the plant output:
$y_k = \sum_{l=0}^{k-1} g_{k-l} u_l$. -/
theorem SISOPlant.output_eq_sum_impulse (G : SISOPlant n) (u : ℕ → ℝ) (k : ℕ) :
    G.output u k = ∑ l ∈ Finset.range k, G.impulse (k - l) * u l := by
  have heq : ∀ K t : ℕ, t < K →
      u t = ∑ l ∈ Finset.range K, u l * (if t = l then (1 : ℝ) else 0) := by
    intro K t ht
    rw [Finset.sum_eq_single t]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · intro ht'; exact (ht' (Finset.mem_range.mpr ht)).elim
  have hzero_before : ∀ l s : ℕ, s ≤ l →
      G.output (fun r ↦ if r = l then 1 else 0) s = 0 := by
    intro l s
    induction s using Nat.strong_induction_on with | ind s ihs =>
      intro hsl
      cases s with
      | zero => exact G.output_zero _
      | succ s =>
        rw [SISOPlant.output_succ]
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        by_cases h1' : j'.1 ≤ s
        · have hs' := ihs (s - j'.1) (by omega) (by omega)
          have h2' : s - j'.1 ≠ l := by omega
          simp only [h1', ↓reduceIte, hs', mul_zero, h2', zero_add]
        · simp only [h1', ↓reduceIte]
  have hshift : ∀ t l : ℕ, l ≤ t →
      G.output (fun s ↦ if s = l then 1 else 0) t = G.impulse (t - l) := by
    intro t
    induction t using Nat.strong_induction_on with | ind t iht =>
      intro l hlt
      by_cases hl0 : l = 0
      · subst hl0; simp [SISOPlant.impulse]
      · by_cases hlt_eq : l = t
        · subst hlt_eq
          rw [Nat.sub_self, G.impulse_zero]
          exact hzero_before l l le_rfl
        · have hl_lt : l < t := lt_of_le_of_ne hlt hlt_eq
          cases t with
          | zero => omega
          | succ t =>
            rw [SISOPlant.output_succ]
            have htl : t + 1 - l = (t - l) + 1 := by omega
            rw [htl, SISOPlant.impulse, SISOPlant.output_succ]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hjk : j.1 ≤ t - l
            · have hjt : j.1 ≤ t := by omega
              have ihj := iht (t - j.1) (by omega) l (by omega)
              have hind : (t - j.1) - l = (t - l) - j.1 := by omega
              have hdelta : (if t - j.1 = l then (1 : ℝ) else 0) =
                  if (t - l) - j.1 = 0 then 1 else 0 := by
                by_cases hEq : t - j.1 = l
                · have hEq' : (t - l) - j.1 = 0 := by omega
                  simp [hEq, hEq']
                · have hEq' : (t - l) - j.1 ≠ 0 := by omega
                  simp [hEq, hEq']
              simp only [hjt, ↓reduceIte, hjk, ihj, hind, hdelta]
              rfl
            · have h1 : ¬ (t - j.1 = l) := by omega
              by_cases hjt : j.1 ≤ t
              · have hz := hzero_before l (t - j.1) (by omega)
                simp only [hjt, ↓reduceIte, hjk, hz, mul_zero, zero_add, h1]
              · simp only [hjt, ↓reduceIte, hjk]
  have hlin_sum : ∀ (K : ℕ) (c : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (t : ℕ),
      G.output (fun s ↦ ∑ l ∈ Finset.range K, c l * v l s) t =
        ∑ l ∈ Finset.range K, c l * G.output (v l) t := by
    intro K c v t
    induction K with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      induction t using Nat.strong_induction_on with | ind t iht =>
        cases t with
        | zero => exact G.output_zero _
        | succ t =>
          rw [SISOPlant.output_succ]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hjt
          · rw [iht (t - j.1) (by omega)]; ring
          · rfl
    | succ K ihK =>
      have hfn : (fun s ↦ ∑ l ∈ Finset.range (K + 1), c l * v l s) =
          fun s ↦ 1 * (∑ l ∈ Finset.range K, c l * v l s) + c K * v K s := by
        ext s; rw [Finset.sum_range_succ, one_mul]
      rw [hfn, G.output_add_smul, one_mul, ihK, Finset.sum_range_succ]
  have htrunc : ∀ (u₁ u₂ : ℕ → ℝ) (t : ℕ), (∀ s < t, u₁ s = u₂ s) →
      G.output u₁ t = G.output u₂ t := by
    intro u₁ u₂ t
    induction t using Nat.strong_induction_on with | ind t iht =>
      intro hu
      cases t with
      | zero => simp [SISOPlant.output_zero]
      | succ t =>
        rw [SISOPlant.output_succ, SISOPlant.output_succ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hjt
        · rw [iht (t - j.1) (by omega) (fun s hs ↦ hu s (by omega)), hu (t - j.1) (by omega)]
        · rfl
  rw [htrunc u (fun s ↦ ∑ l ∈ Finset.range k, u l * (if s = l then (1 : ℝ) else 0)) k (heq k)]
  rw [hlin_sum k u (fun l s ↦ if s = l then (1 : ℝ) else 0) k]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [hshift k l (Finset.mem_range.mp hl).le, mul_comm]

/-- A discrete-time SISO plant `G` is *asymptotically (BIBO) stable* if its impulse response is
absolutely summable: $\sum_{d=0}^{\infty} |g_d| < \infty$. -/
def SISOPlant.IsStable (G : SISOPlant n) : Prop :=
  Summable (fun d ↦ |G.impulse d|)

/-- Definitional expansion of `SISOPlant.IsStable`. -/
theorem SISOPlant.isStable_def (G : SISOPlant n) :
    G.IsStable = Summable (fun d ↦ |G.impulse d|) := rfl

/-- Uniform output bound from BIBO stability: if $|u_t| \le U$ for all $t$, then
$|y_k| \le (\sum_{d=0}^\infty |g_d|) U$ for all $k$. -/
theorem SISOPlant.abs_output_le_of_isStable (G : SISOPlant n) (hG : G.IsStable)
    {u : ℕ → ℝ} {U : ℝ} (hU : 0 ≤ U) (hu : ∀ t, |u t| ≤ U) (k : ℕ) :
    |G.output u k| ≤ (∑' d, |G.impulse d|) * U := by
  rw [G.output_eq_sum_impulse u k]
  calc |∑ l ∈ Finset.range k, G.impulse (k - l) * u l|
      ≤ ∑ l ∈ Finset.range k, |G.impulse (k - l) * u l| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l ∈ Finset.range k, |G.impulse (k - l)| * |u l| := by
        refine Finset.sum_congr rfl fun l _ ↦ abs_mul _ _
    _ ≤ ∑ l ∈ Finset.range k, |G.impulse (k - l)| * U := by
        refine Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left (hu l) (abs_nonneg _)
    _ = (∑ l ∈ Finset.range k, |G.impulse (k - l)|) * U := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑' d, |G.impulse d|) * U := by
        refine mul_le_mul_of_nonneg_right ?_ hU
        have hperm : ∑ l ∈ Finset.range k, |G.impulse (k - l)| =
            ∑ d ∈ Finset.Icc 1 k, |G.impulse d| := by
          refine Finset.sum_bij (fun l _ ↦ k - l) ?_ ?_ ?_ ?_
          · intro l hl
            rw [Finset.mem_range] at hl
            rw [Finset.mem_Icc]
            omega
          · intro l₁ hl₁ l₂ hl₂ heq
            rw [Finset.mem_range] at hl₁ hl₂
            omega
          · intro d hd
            rw [Finset.mem_Icc] at hd
            exact ⟨k - d, Finset.mem_range.mpr (by omega), by omega⟩
          · intro l _; rfl
        rw [hperm]
        exact hG.sum_le_tsum (Finset.Icc 1 k) (fun _ _ ↦ abs_nonneg _)

/-- Uniform squared Euclidean norm bound on the regressor under a bounded input and BIBO stability:
if $|u_t| \le U$ for all $t$, then $\|\phi_k\|_2^2 \le n (C_G^2 + 1) U^2$ where
$C_G = \sum_{d=0}^\infty |g_d|$. -/
theorem SISOPlant.regressor_norm_sq_le_of_isStable (G : SISOPlant n) (hG : G.IsStable)
    {u : ℕ → ℝ} {U : ℝ} (hU : 0 ≤ U) (hu : ∀ t, |u t| ≤ U) (k : ℕ) :
    (regressorVec n u (G.output u) k ⬝ᵥ regressorVec n u (G.output u) k) ≤
      (n : ℝ) * ((∑' d, |G.impulse d|) ^ 2 + 1) * U ^ 2 := by
  let C : ℝ := ∑' d, |G.impulse d|
  have hC : 0 ≤ C := tsum_nonneg fun _ ↦ abs_nonneg _
  rw [dotProduct, Fintype.sum_sum_type]
  have hleft : ∑ j : Fin n, regressorVec n u (G.output u) k (Sum.inl j) *
      regressorVec n u (G.output u) k (Sum.inl j) ≤ (n : ℝ) * (C * U) ^ 2 := by
    calc ∑ j : Fin n, regressorVec n u (G.output u) k (Sum.inl j) *
          regressorVec n u (G.output u) k (Sum.inl j)
        ≤ ∑ _j : Fin n, (C * U) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [regressorVec_inl, ← sq]
          split_ifs
          · rw [neg_sq, ← sq_abs]
            exact sq_le_sq'
              (by linarith [abs_nonneg (G.output u (k - 1 - j.1)), mul_nonneg hC hU,
                G.abs_output_le_of_isStable hG hU hu (k - 1 - j.1)])
              (G.abs_output_le_of_isStable hG hU hu (k - 1 - j.1))
          · rw [zero_pow two_ne_zero]; positivity
      _ = (n : ℝ) * (C * U) ^ 2 := by simp
  have hright : ∑ j : Fin n, regressorVec n u (G.output u) k (Sum.inr j) *
      regressorVec n u (G.output u) k (Sum.inr j) ≤ (n : ℝ) * U ^ 2 := by
    calc ∑ j : Fin n, regressorVec n u (G.output u) k (Sum.inr j) *
          regressorVec n u (G.output u) k (Sum.inr j)
        ≤ ∑ _j : Fin n, U ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [regressorVec_inr, ← sq]
          split_ifs
          · rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (u (k - 1 - j.1)), hU, hu (k - 1 - j.1)])
              (hu (k - 1 - j.1))
          · rw [zero_pow two_ne_zero]; positivity
      _ = (n : ℝ) * U ^ 2 := by simp
  calc ∑ a₁ : Fin n, regressorVec n u (G.output u) k (Sum.inl a₁) *
          regressorVec n u (G.output u) k (Sum.inl a₁) +
        ∑ a₂ : Fin n, regressorVec n u (G.output u) k (Sum.inr a₂) *
          regressorVec n u (G.output u) k (Sum.inr a₂)
      ≤ (n : ℝ) * (C * U) ^ 2 + (n : ℝ) * U ^ 2 := add_le_add hleft hright
    _ = (n : ℝ) * (C ^ 2 + 1) * U ^ 2 := by ring

/-- Impulse-response channel coefficients $c_d(v)$ for a linear combination $v^\top \phi_i$
at lag $d \ge 1$: for $v = (v_y, v_u) \in \mathbb{R}^{2n}$,
$$c_d(v) = -\sum_{j=0}^{\min(n-1, d-1)} v_y(j)\,g_{d-1-j} +
\begin{cases} v_u(d-1) & \text{if } d - 1 < n, \\ 0 & \text{otherwise.} \end{cases}$$ -/
def SISOPlant.channelCoeff (G : SISOPlant n) (v : Fin n ⊕ Fin n → ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0
  else
    -(∑ j : Fin n, if j.1 ≤ d - 1 then v (Sum.inl j) * G.impulse (d - 1 - j.1) else 0) +
      ∑ j : Fin n, if j.1 = d - 1 then v (Sum.inr j) else 0

/-- Homogeneity of `SISOPlant.channelCoeff` with respect to scalar multiplication of `v`. -/
@[simp, grind =]
theorem SISOPlant.channelCoeff_smul (G : SISOPlant n) (c : ℝ) (v : Fin n ⊕ Fin n → ℝ) (d : ℕ) :
    G.channelCoeff (c • v) d = c * G.channelCoeff v d := by
  unfold SISOPlant.channelCoeff
  split_ifs
  · ring
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_add, mul_neg, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Continuity of the channel coefficient $v \mapsto c_d(v)$ on $\mathbb{R}^{2n}$. -/
theorem SISOPlant.continuous_channelCoeff (G : SISOPlant n) (d : ℕ) :
    Continuous (fun v : Fin n ⊕ Fin n → ℝ ↦ G.channelCoeff v d) := by
  have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → (Fin n ⊕ Fin n → ℝ) → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun v ↦ ∑ i ∈ s, f i v) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  unfold SISOPlant.channelCoeff
  split_ifs
  · exact continuous_const
  · refine Continuous.add (Continuous.neg ?_) ?_
    · refine hsum Finset.univ _ fun j _ ↦ ?_
      split_ifs
      · exact (continuous_apply _).mul continuous_const
      · exact continuous_const
    · refine hsum Finset.univ _ fun j _ ↦ ?_
      split_ifs
      · exact continuous_apply _
      · exact continuous_const

/-- Exact causal decomposition of $v^\top \phi_i$ across a time split $k \le i$:
splitting $u = u_{\text{past}} + u_{\text{fut}}$ where $u_{\text{fut}}(t) = 0$ for $t < k$ and
$u_{\text{past}}(t) = 0$ for $t \ge k$ gives
$$v^\top \phi_i(u) = v^\top \phi_i(u_{\text{past}}) + \sum_{l=k}^{i-1} c_{i-l}(v) u_l.$$ -/
theorem SISOPlant.dotProduct_regressor_split (G : SISOPlant n) (v : Fin n ⊕ Fin n → ℝ)
    (u : ℕ → ℝ) (k i : ℕ) :
    v ⬝ᵥ regressorVec n u (G.output u) i =
      v ⬝ᵥ regressorVec n (fun t ↦ if t < k then u t else 0)
          (G.output (fun t ↦ if t < k then u t else 0)) i +
        ∑ l ∈ Finset.Ico k i, G.channelCoeff v (i - l) * u l := by
  let uPast : ℕ → ℝ := fun t ↦ if t < k then u t else 0
  let uFut : ℕ → ℝ := fun t ↦ if k ≤ t then u t else 0
  have hu : u = fun t ↦ 1 * uPast t + 1 * uFut t := by
    ext t; simp only [uPast, uFut, one_mul]; split_ifs <;> linarith
  have hreg : regressorVec n u (G.output u) i =
      regressorVec n uPast (G.output uPast) i + regressorVec n uFut (G.output uFut) i := by
    conv_lhs => rw [hu]
    rw [G.regressor_add_smul 1 1 uPast uFut i, one_smul, one_smul]
  rw [hreg, dotProduct_add]
  congr 1
  have hfut_out : ∀ t, G.output uFut t =
      ∑ l ∈ Finset.Ico k t, G.impulse (t - l) * u l := by
    intro t
    rw [G.output_eq_sum_impulse uFut t]
    by_cases hkt : k ≤ t
    · rw [← Finset.sum_range_add_sum_Ico _ hkt]
      have hzero : ∑ l ∈ Finset.range k, G.impulse (t - l) * uFut l = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          have hlk : l < k := Finset.mem_range.mp hl
          simp [uFut, not_le.mpr hlk]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hkl : k ≤ l := (Finset.mem_Ico.mp hl).1
      simp [uFut, hkl]
    · have hzero : ∀ l ∈ Finset.range t, G.impulse (t - l) * uFut l = 0 := fun l hl ↦ by
        have hlt : l < t := Finset.mem_range.mp hl
        have hlk : ¬ (k ≤ l) := by omega
        simp [uFut, hlk]
      rw [Finset.sum_eq_zero hzero, Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
  rw [dotProduct, Fintype.sum_sum_type]
  have hL : ∑ j : Fin n, v (Sum.inl j) * regressorVec n uFut (G.output uFut) i (Sum.inl j) =
      ∑ l ∈ Finset.Ico k i,
        -(∑ j : Fin n, if j.1 ≤ i - l - 1 then
          v (Sum.inl j) * G.impulse (i - l - 1 - j.1) else 0) * u l := by
    calc ∑ j : Fin n, v (Sum.inl j) * regressorVec n uFut (G.output uFut) i (Sum.inl j)
        = ∑ j : Fin n, if j.1 < i then
            -(v (Sum.inl j) * ∑ l ∈ Finset.Ico k (i - 1 - j.1),
              G.impulse (i - 1 - j.1 - l) * u l) else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [regressorVec_inl]
          split_ifs with hj
          · rw [hfut_out]; ring
          · ring
      _ = ∑ j : Fin n, ∑ l ∈ Finset.Ico k i,
            (if j.1 ≤ i - l - 1 then
              -(v (Sum.inl j) * G.impulse (i - l - 1 - j.1)) * u l else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j.1 < i
          · simp only [hj, ↓reduceIte]
            have hm_le : i - j.1 ≤ i := by omega
            have hle_eq : ∀ l ∈ Finset.Ico k (i - j.1),
                -(v (Sum.inl j) * (G.impulse (i - 1 - j.1 - l) * u l)) =
                if j.1 ≤ i - l - 1 then
                  -(v (Sum.inl j) * G.impulse (i - l - 1 - j.1)) * u l else 0 := by
              intro l hl
              rw [Finset.mem_Ico] at hl
              have hcond : j.1 ≤ i - l - 1 := by omega
              have hind : i - 1 - j.1 - l = i - l - 1 - j.1 := by omega
              simp only [hcond, ↓reduceIte, hind]
              ring
            by_cases hkm : k ≤ i - 1 - j.1
            · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
              have hkm' : k ≤ i - j.1 := by omega
              have hsplit := Finset.sum_Ico_consecutive
                (fun l ↦ if j.1 ≤ i - l - 1 then
                  -(v (Sum.inl j) * G.impulse (i - l - 1 - j.1)) * u l else 0) hkm' hm_le
              rw [← hsplit]
              have htail : ∑ l ∈ Finset.Ico (i - j.1) i,
                  (if j.1 ≤ i - l - 1 then
                    -(v (Sum.inl j) * G.impulse (i - l - 1 - j.1)) * u l else 0) = 0 :=
                Finset.sum_eq_zero fun l hl ↦ by
                  rw [Finset.mem_Ico] at hl
                  have hnot : ¬ (j.1 ≤ i - l - 1) := by omega
                  simp only [hnot, ↓reduceIte]
              rw [htail, add_zero]
              have hlast : (Finset.Ico k (i - j.1)).sum
                  (fun l ↦ if j.1 ≤ i - l - 1 then
                    -(v (Sum.inl j) * G.impulse (i - l - 1 - j.1)) * u l else 0) =
                  ∑ l ∈ Finset.Ico k (i - 1 - j.1),
                    (if j.1 ≤ i - l - 1 then
                      -(v (Sum.inl j) * G.impulse (i - l - 1 - j.1)) * u l else 0) := by
                have hsub : i - j.1 = (i - 1 - j.1) + 1 := by omega
                rw [hsub, Finset.sum_Ico_succ_top hkm]
                have hzero_top : (if j.1 ≤ i - (i - 1 - j.1) - 1 then
                    -(v (Sum.inl j) * G.impulse (i - (i - 1 - j.1) - 1 - j.1)) * u (i - 1 - j.1)
                    else 0) = 0 := by
                  have h0 : i - (i - 1 - j.1) - 1 - j.1 = 0 := by omega
                  rw [h0, G.impulse_zero]; split_ifs <;> ring
                rw [hzero_top, add_zero]
              rw [hlast]
              refine Finset.sum_congr rfl fun l hl ↦ hle_eq l (Finset.mem_Ico.mpr
                ⟨(Finset.mem_Ico.mp hl).1, by have := (Finset.mem_Ico.mp hl).2; omega⟩)
            · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, mul_zero, neg_zero]
              symm
              exact Finset.sum_eq_zero fun l hl ↦ by
                rw [Finset.mem_Ico] at hl
                have hnot : ¬ (j.1 ≤ i - l - 1) := by omega
                simp only [hnot, ↓reduceIte]
          · simp only [hj, ↓reduceIte]
            symm
            exact Finset.sum_eq_zero fun l hl ↦ by
              rw [Finset.mem_Ico] at hl
              have hnot : ¬ (j.1 ≤ i - l - 1) := by omega
              simp only [hnot, ↓reduceIte]
      _ = ∑ l ∈ Finset.Ico k i,
            -(∑ j : Fin n, if j.1 ≤ i - l - 1 then
              v (Sum.inl j) * G.impulse (i - l - 1 - j.1) else 0) * u l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← Finset.sum_neg_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
  have hR : ∑ j : Fin n, v (Sum.inr j) * regressorVec n uFut (G.output uFut) i (Sum.inr j) =
      ∑ l ∈ Finset.Ico k i,
        (∑ j : Fin n, if j.1 = i - l - 1 then v (Sum.inr j) else 0) * u l := by
    calc ∑ j : Fin n, v (Sum.inr j) * regressorVec n uFut (G.output uFut) i (Sum.inr j)
        = ∑ j : Fin n, ∑ l ∈ Finset.Ico k i,
            (if j.1 = i - l - 1 then v (Sum.inr j) * u l else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [regressorVec_inr]
          by_cases hj : j.1 < i
          · by_cases hkl : k ≤ i - 1 - j.1
            · have hmem : i - 1 - j.1 ∈ Finset.Ico k i := Finset.mem_Ico.mpr ⟨hkl, by omega⟩
              simp only [hj, ↓reduceIte]
              rw [Finset.sum_eq_single (i - 1 - j.1)]
              · have heq : j.1 = i - (i - 1 - j.1) - 1 := by omega
                rw [ite_eq_left_iff.mpr (fun h ↦ (h heq).elim)]
                simp only [uFut, hkl, ↓reduceIte]
              · intro l hl hne
                rw [Finset.mem_Ico] at hl
                have hnot : ¬ (j.1 = i - l - 1) := by omega
                simp only [hnot, ↓reduceIte]
              · intro hnot; exact (hnot hmem).elim
            · have hk_gt : ¬ (k ≤ i - 1 - j.1) := hkl
              simp only [hj, ↓reduceIte, uFut, hk_gt, mul_zero]
              symm
              exact Finset.sum_eq_zero fun l hl ↦ by
                rw [Finset.mem_Ico] at hl
                have hnot : ¬ (j.1 = i - l - 1) := by omega
                simp only [hnot, ↓reduceIte]
          · simp only [hj, ↓reduceIte, mul_zero]
            symm
            exact Finset.sum_eq_zero fun l hl ↦ by
              rw [Finset.mem_Ico] at hl
              have hnot : ¬ (j.1 = i - l - 1) := by omega
              simp only [hnot, ↓reduceIte]
      _ = ∑ l ∈ Finset.Ico k i,
            (∑ j : Fin n, if j.1 = i - l - 1 then v (Sum.inr j) else 0) * u l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
  rw [hL, hR, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Ico] at hl
  have hne : i - l ≠ 0 := by omega
  unfold SISOPlant.channelCoeff
  simp only [hne, ↓reduceIte]
  ring

/-! ### Impulse Response Recurrence and Coprime Non-Cancellation -/

/-- Exact ARX difference-equation recurrence satisfied by `G.impulse`:
for any $t \ge 1$, $g_t = -\sum_{j=0}^{n-1} a_j g_{t-1-j} + b_{t-1}$ (where $g_s = 0$ for
$s < 0$ and $b_s = 0$ for $s \ge n$). -/
theorem SISOPlant.impulse_succ (G : SISOPlant n) (t : ℕ) :
    G.impulse (t + 1) =
      -(∑ j : Fin n, if j.1 ≤ t then G.a j * G.impulse (t - j.1) else 0) +
        (∑ j : Fin n, if j.1 = t then G.b j else 0) := by
  unfold SISOPlant.impulse
  rw [SISOPlant.output_succ]
  have h1 : ∀ j : Fin n,
      (if j.1 ≤ t then -G.a j * G.output (fun s ↦ if s = 0 then 1 else 0) (t - j.1) +
        G.b j * (if t - j.1 = 0 then 1 else 0) else 0) =
      -(if j.1 ≤ t then G.a j * G.output (fun s ↦ if s = 0 then 1 else 0) (t - j.1) else 0) +
        (if j.1 = t then G.b j else 0) := by
    intro j
    by_cases hj : j.1 ≤ t
    · by_cases hjeq : j.1 = t
      · have h0 : t - j.1 = 0 := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hj).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h h0).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hjeq).elim)]
        ring
      · have h0 : t - j.1 ≠ 0 := by omega
        simp only [hj, ↓reduceIte, h0, hjeq, mul_zero, add_zero, neg_mul]
    · have hne : j.1 ≠ t := by omega
      simp only [hj, hne, ↓reduceIte]
      ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib]

private lemma poly_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff ℝ k) f s

private lemma coeff_rev_sum (c : Fin n → ℝ) (j : ℕ) :
    (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (n - 1 - i.1)).coeff j =
      if h : j < n then c ⟨n - 1 - j, by omega⟩ else 0 := by
  rw [poly_finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hlt : j < n
  · simp only [hlt, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨n - 1 - j, by omega⟩]
    · have heq : j = n - 1 - (⟨n - 1 - j, by omega⟩ : Fin n).1 := by simp; omega
      rw [ite_eq_left_iff.mpr (fun h ↦ (h heq).elim)]
    · intro i _ hne
      have hneq : j ≠ n - 1 - i.1 := by
        intro hcon
        apply hne
        ext
        have hi := i.2
        have h1 : (⟨n - 1 - j, by omega⟩ : Fin n).1 = n - 1 - j := rfl
        omega
      simp only [hneq, ↓reduceIte]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  · simp only [hlt, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hneq : j ≠ n - 1 - i.1 := by have hi := i.2; omega
    simp only [hneq, ↓reduceIte]

/-- **Non-cancellation theorem for minimal SISO plants**
(Appendix `\label{proof:information_bound}`):
if $G(q)$ is minimal of order $n > 0$ (coprime polynomials $A(q), B(q)$) and $v \in \mathbb{R}^{2n}$
satisfies $c_1(v) = \cdots = c_{2n}(v) = 0$, then $v = 0$. -/
theorem SISOPlant.eq_zero_of_forall_channelCoeff_eq_zero (G : SISOPlant n)
    (hG : G.IsMinimal) {v : Fin n ⊕ Fin n → ℝ}
    (hv : ∀ d : ℕ, 1 ≤ d → d ≤ 2 * n → G.channelCoeff v d = 0) :
    v = 0 := by
  have hn : 0 < n := hG.1
  have hcop : IsCoprime G.denomPoly G.numerPoly := hG.2
  let Py : Polynomial ℝ :=
    ∑ j : Fin n, Polynomial.C (v (Sum.inl j)) * Polynomial.X ^ (n - 1 - j.1)
  let Pu : Polynomial ℝ :=
    ∑ j : Fin n, Polynomial.C (v (Sum.inr j)) * Polynomial.X ^ (n - 1 - j.1)
  let W : Polynomial ℝ := G.denomPoly * Pu - G.numerPoly * Py
  have hdegA : G.denomPoly.natDegree = n := by
    have hlt : (∑ j : Fin n, Polynomial.C (G.a j) * Polynomial.X ^ (n - 1 - j.1)).natDegree <
        n := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      refine Finset.sup_lt_iff hn |>.mpr fun j _ ↦ ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le (G.a j) (n - 1 - j.1)).trans_lt (by omega)
    rw [SISOPlant.denomPoly, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by simpa [Polynomial.natDegree_X_pow] using hlt), Polynomial.natDegree_X_pow]
  have hmonicA : G.denomPoly.Monic := by
    have hlt : (∑ j : Fin n, Polynomial.C (G.a j) * Polynomial.X ^ (n - 1 - j.1)).degree <
        (Polynomial.X ^ n : Polynomial ℝ).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ ↦ ?_
      refine (Polynomial.degree_C_mul_X_pow_le (n - 1 - j.1) (G.a j)).trans_lt ?_
      exact Nat.cast_lt.mpr (by omega)
    exact (Polynomial.monic_X_pow n).add_of_left hlt
  have hdegPy : Py.natDegree < n := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    refine Finset.sup_lt_iff hn |>.mpr fun j _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ (n - 1 - j.1)).trans_lt (by omega)
  have hdegPu : Pu.natDegree < n := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    refine Finset.sup_lt_iff hn |>.mpr fun j _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ (n - 1 - j.1)).trans_lt (by omega)
  have hdegW : ∀ k : ℕ, 2 * n ≤ k → W.coeff k = 0 := by
    intro k hk
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have h1 : (G.denomPoly * Pu).natDegree < 2 * n := by
      by_cases hPu0 : Pu = 0
      · simp [hPu0]; omega
      · exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
    have h2 : (G.numerPoly * Py).natDegree < 2 * n := by
      have hdegB : G.numerPoly.natDegree < n := by
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        refine Finset.sup_lt_iff hn |>.mpr fun j _ ↦ ?_
        exact (Polynomial.natDegree_C_mul_X_pow_le _ (n - 1 - j.1)).trans_lt (by omega)
      exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
    exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt h1 h2) |>.trans_le hk
  have hcoeff_denom : ∀ j : ℕ,
      G.denomPoly.coeff j = if j = n then 1 else if hj : j < n then
        G.a ⟨n - 1 - j, by omega⟩ else 0 := by
    intro j
    rw [SISOPlant.denomPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_rev_sum]
    by_cases hjn : j = n
    · simp [hjn]
    · simp [hjn]
  have hcoeff_numer : ∀ j : ℕ,
      G.numerPoly.coeff j = if hj : j < n then G.b ⟨n - 1 - j, by omega⟩ else 0 :=
    fun j ↦ coeff_rev_sum G.b j
  have hcoeff_Py : ∀ j : ℕ,
      Py.coeff j = if hj : j < n then v (Sum.inl ⟨n - 1 - j, by omega⟩) else 0 :=
    fun j ↦ coeff_rev_sum (fun i ↦ v (Sum.inl i)) j
  have hcoeff_Pu : ∀ j : ℕ,
      Pu.coeff j = if hj : j < n then v (Sum.inr ⟨n - 1 - j, by omega⟩) else 0 :=
    fun j ↦ coeff_rev_sum (fun i ↦ v (Sum.inr i)) j
  let aCoeff : ℕ → ℝ :=
    fun r ↦ if r = 0 then 1 else if hr : r - 1 < n then G.a ⟨r - 1, hr⟩ else 0
  let bCoeff : ℕ → ℝ :=
    fun r ↦ if r = 0 then 0 else if hr : r - 1 < n then G.b ⟨r - 1, hr⟩ else 0
  let vyCoeff : ℕ → ℝ := fun r ↦ if hr : r < n then v (Sum.inl ⟨r, hr⟩) else 0
  let vuCoeff : ℕ → ℝ := fun r ↦ if hr : r < n then v (Sum.inr ⟨r, hr⟩) else 0
  have himp_conv : ∀ d : ℕ, 1 ≤ d →
      ∑ s ∈ Finset.range d, aCoeff s * G.impulse (d - s) = bCoeff d := by
    intro d hd
    cases d with
    | zero => omega
    | succ t =>
      have hsucc := G.impulse_succ t
      rw [Finset.sum_range_succ', Nat.sub_zero]
      simp only [aCoeff, ↓reduceIte, one_mul]
      rw [hsucc]
      have ha_eq : ∑ x ∈ Finset.range t, (if x + 1 = 0 then (1 : ℝ) else
          if hr : x + 1 - 1 < n then G.a ⟨x + 1 - 1, hr⟩ else 0) * G.impulse (t + 1 - (x + 1)) =
          ∑ j : Fin n, if j.1 ≤ t then G.a j * G.impulse (t - j.1) else 0 := by
        have hstep : ∑ x ∈ Finset.range t, (if x + 1 = 0 then (1 : ℝ) else
            if hr : x + 1 - 1 < n then G.a ⟨x + 1 - 1, hr⟩ else 0) *
              G.impulse (t + 1 - (x + 1)) =
            ∑ x ∈ Finset.range t,
              (if hr : x < n then G.a ⟨x, hr⟩ * G.impulse (t - x) else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have h1 : x + 1 ≠ 0 := Nat.succ_ne_zero x
          have h2 : x + 1 - 1 = x := by omega
          have h3 : t + 1 - (x + 1) = t - x := by omega
          simp only [h1, ↓reduceIte, h2, h3]
          split_ifs <;> ring
        rw [hstep]
        have hfin : ∑ j : Fin n, (if j.1 ≤ t then G.a j * G.impulse (t - j.1) else 0) =
            ∑ j : Fin n, (if j.1 < t then G.a j * G.impulse (t - j.1) else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjt : j.1 = t
          · simp [hjt, G.impulse_zero]
          · by_cases hjle : j.1 ≤ t
            · have hjlt : j.1 < t := lt_of_le_of_ne hjle hjt
              simp [hjle, hjlt]
            · have hjnot : ¬ (j.1 < t) := by omega
              simp [hjle, hjnot]
        rw [hfin]
        have hL : (∑ j : Fin n, if j.1 < t then G.a j * G.impulse (t - j.1) else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < t),
              G.a j * G.impulse (t - j.1) := (Finset.sum_filter _ _).symm
        have hR : (∑ x ∈ Finset.range t,
            if hx : x < n then G.a ⟨x, hx⟩ * G.impulse (t - x) else 0) =
            ∑ x ∈ (Finset.range t).filter (fun x ↦ x < n),
              aCoeff (x + 1) * G.impulse (t - x) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : x < n
          · simp only [aCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, hx, ↓reduceDIte]
          · simp only [hx, ↓reduceDIte, ↓reduceIte]
        rw [hL, hR]
        symm
        refine Finset.sum_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_range.mpr hj.2, j.2⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro x hx
          rw [Finset.mem_filter, Finset.mem_range] at hx
          exact ⟨⟨x, hx.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩, rfl⟩
        · intro j _
          simp only [aCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, j.2, ↓reduceDIte]
      have hb_eq : (∑ j : Fin n, if j.1 = t then G.b j else 0) = bCoeff (t + 1) := by
        simp only [bCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        by_cases ht : t < n
        · simp only [ht, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨t, ht⟩]
          · simp
          · intro j _ hne; exact ite_eq_right_iff.mpr fun h ↦ (hne (Fin.ext h)).elim
          · intro habs; exact (habs (Finset.mem_univ _)).elim
        · simp only [ht, ↓reduceDIte]
          exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      rw [ha_eq, hb_eq]
      ring
  have hchan_eq : ∀ d : ℕ, 1 ≤ d →
      G.channelCoeff v d =
        -(∑ r ∈ Finset.range (d - 1), vyCoeff r * G.impulse (d - 1 - r)) + vuCoeff (d - 1) := by
    intro d hd
    unfold SISOPlant.channelCoeff
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    have hL' : (∑ j : Fin n, if j.1 ≤ d - 1 then v (Sum.inl j) * G.impulse (d - 1 - j.1) else 0) =
        ∑ r ∈ Finset.range (d - 1), vyCoeff r * G.impulse (d - 1 - r) := by
      have hfin : (∑ j : Fin n,
          if j.1 ≤ d - 1 then v (Sum.inl j) * G.impulse (d - 1 - j.1) else 0) =
          ∑ j : Fin n, if j.1 < d - 1 then v (Sum.inl j) * G.impulse (d - 1 - j.1) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.1 = d - 1
        · simp [hj, G.impulse_zero]
        · by_cases hle : j.1 ≤ d - 1
          · have hlt : j.1 < d - 1 := lt_of_le_of_ne hle hj
            simp [hle, hlt]
          · have hnot : ¬ (j.1 < d - 1) := by omega
            simp [hle, hnot]
      rw [hfin]
      have hL1 : (∑ j : Fin n, if j.1 < d - 1 then v (Sum.inl j) * G.impulse (d - 1 - j.1) else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < d - 1),
            v (Sum.inl j) * G.impulse (d - 1 - j.1) := (Finset.sum_filter _ _).symm
      have hR1 : (∑ r ∈ Finset.range (d - 1), vyCoeff r * G.impulse (d - 1 - r)) =
          ∑ r ∈ (Finset.range (d - 1)).filter (fun r ↦ r < n),
            vyCoeff r * G.impulse (d - 1 - r) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : r < n
        · simp [vyCoeff, hr]
        · simp [vyCoeff, hr]
      rw [hL1, hR1]
      refine Finset.sum_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_range.mpr hj.2, j.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        exact ⟨⟨r, hr.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.1⟩, rfl⟩
      · intro j _; simp [vyCoeff, j.2]
    have hR' : (∑ j : Fin n, if j.1 = d - 1 then v (Sum.inr j) else 0) = vuCoeff (d - 1) := by
      dsimp only [vuCoeff]
      by_cases hd1 : d - 1 < n
      · simp only [hd1, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨d - 1, hd1⟩]
        · simp
        · intro j _ hne; exact ite_eq_right_iff.mpr fun h ↦ (hne (Fin.ext h)).elim
        · intro habs; exact (habs (Finset.mem_univ _)).elim
      · simp only [hd1, ↓reduceDIte]
        exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hL', hR']
  have ha_rev : ∀ i : ℕ, i ≤ n → G.denomPoly.coeff i = aCoeff (n - i) := by
    intro i hi
    rw [hcoeff_denom i]
    by_cases hin : i = n
    · subst hin; simp [aCoeff]
    · have hil : i < n := lt_of_le_of_ne hi hin
      have h1 : n - 1 - i < n := by omega
      have h2 : n - i ≠ 0 := by omega
      have h3 : n - i - 1 < n := by omega
      have h4 : (⟨n - 1 - i, h1⟩ : Fin n) = ⟨n - i - 1, h3⟩ := Fin.ext (by simp; omega)
      simp [hin, hil, aCoeff, h2, h3, h4]
  have hb_rev : ∀ i : ℕ, i < n → G.numerPoly.coeff i = bCoeff (n - i) := by
    intro i hi
    rw [hcoeff_numer i]
    have h2 : n - i ≠ 0 := by omega
    have h3 : n - i - 1 < n := by omega
    have h4 : (⟨n - 1 - i, by omega⟩ : Fin n) = ⟨n - i - 1, h3⟩ := Fin.ext (by simp; omega)
    simp [hi, bCoeff, h2, h3, h4]
  have hpy_rev : ∀ i : ℕ, i < n → Py.coeff i = vyCoeff (n - 1 - i) := by
    intro i hi; rw [hcoeff_Py i]; simp [hi, vyCoeff, show n - 1 - i < n by omega]
  have hpu_rev : ∀ i : ℕ, i < n → Pu.coeff i = vuCoeff (n - 1 - i) := by
    intro i hi; rw [hcoeff_Pu i]; simp [hi, vuCoeff, show n - 1 - i < n by omega]
  have hW_coeff_eq : ∀ k : ℕ, k < 2 * n →
      W.coeff (2 * n - 1 - k) =
        ∑ s ∈ Finset.range (k + 1), aCoeff s * G.channelCoeff v (k + 1 - s) := by
    intro k hk
    have hAPu : (G.denomPoly * Pu).coeff (2 * n - 1 - k) =
        ∑ s ∈ Finset.range (k + 1), aCoeff s * vuCoeff (k - s) := by
      rw [Polynomial.coeff_mul]
      have hL_filt :
          ∑ x ∈ Finset.antidiagonal (2 * n - 1 - k), G.denomPoly.coeff x.1 * Pu.coeff x.2 =
          ∑ x ∈ (Finset.antidiagonal (2 * n - 1 - k)).filter (fun x ↦ x.1 ≤ n ∧ x.2 < n),
            aCoeff (n - x.1) * vuCoeff (n - 1 - x.2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h1 : x.1 ≤ n
        · by_cases h2 : x.2 < n
          · simp [h1, h2, ha_rev x.1 h1, hpu_rev x.2 h2]
          · have hp0 : Pu.coeff x.2 = 0 := by
              rw [hcoeff_Pu x.2, dite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
            simp [h1, h2, hp0]
        · have ha0 : G.denomPoly.coeff x.1 = 0 := by
            rw [hcoeff_denom x.1, ite_eq_right_iff.mpr (fun h ↦ by omega),
              dite_eq_right_iff.mpr (fun h ↦ by omega)]
          simp [h1, ha0]
      have hR_filt : ∑ s ∈ Finset.range (k + 1), aCoeff s * vuCoeff (k - s) =
          ∑ s ∈ (Finset.range (k + 1)).filter (fun s ↦ s ≤ n ∧ k - s < n),
            aCoeff s * vuCoeff (k - s) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases h1 : s ≤ n
        · by_cases h2 : k - s < n
          · simp [h1, h2]
          · simp [vuCoeff, h1, h2]
        · have ha0 : aCoeff s = 0 := by
            simp only [aCoeff]
            rw [ite_eq_right_iff.mpr (fun h ↦ by omega), dite_eq_right_iff.mpr (fun h ↦ by omega)]
          simp [h1, ha0]
      rw [hL_filt, hR_filt]
      refine Finset.sum_bij (fun x _ ↦ n - x.1) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ⟨by omega, by omega⟩⟩
      · intro x₁ hx₁ x₂ hx₂ h
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx₁ hx₂
        ext <;> omega
      · intro s hs
        rw [Finset.mem_filter, Finset.mem_range] at hs
        refine ⟨(n - s, n - 1 - (k - s)), ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_antidiagonal]
        refine ⟨by omega, ⟨by omega, by omega⟩⟩
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
        have heq : n - 1 - x.2 = k - (n - x.1) := by omega
        rw [heq]
    have hBPy : (G.numerPoly * Py).coeff (2 * n - 1 - k) =
        ∑ r ∈ Finset.range k, bCoeff (k - r) * vyCoeff r := by
      rw [Polynomial.coeff_mul]
      have hL_filt :
          ∑ x ∈ Finset.antidiagonal (2 * n - 1 - k), G.numerPoly.coeff x.1 * Py.coeff x.2 =
          ∑ x ∈ (Finset.antidiagonal (2 * n - 1 - k)).filter (fun x ↦ x.1 < n ∧ x.2 < n),
            bCoeff (n - x.1) * vyCoeff (n - 1 - x.2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h1 : x.1 < n
        · by_cases h2 : x.2 < n
          · simp [h1, h2, hb_rev x.1 h1, hpy_rev x.2 h2]
          · have hp0 : Py.coeff x.2 = 0 := by
              rw [hcoeff_Py x.2, dite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
            simp [h1, h2, hp0]
        · have hb0 : G.numerPoly.coeff x.1 = 0 := by
            rw [hcoeff_numer x.1, dite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
          simp [h1, hb0]
      have hR_filt : ∑ r ∈ Finset.range k, bCoeff (k - r) * vyCoeff r =
          ∑ r ∈ (Finset.range k).filter (fun r ↦ r < n ∧ k - r - 1 < n),
            bCoeff (k - r) * vyCoeff r := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrk : r < k := Finset.mem_range.mp hr
        by_cases h1 : r < n
        · by_cases h2 : k - r - 1 < n
          · simp [h1, h2]
          · have hb0 : bCoeff (k - r) = 0 := by
              have hne0 : k - r ≠ 0 := by omega
              have hnlt : ¬ (k - r - 1 < n) := h2
              simp only [bCoeff, hne0, ↓reduceIte, hnlt, ↓reduceDIte]
            simp [h1, h2, hb0]
        · simp [vyCoeff, h1]
      rw [hL_filt, hR_filt]
      refine Finset.sum_bij (fun x _ ↦ n - 1 - x.2) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ⟨by omega, by omega⟩⟩
      · intro x₁ hx₁ x₂ hx₂ h
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx₁ hx₂
        ext <;> omega
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_range] at hx
        refine ⟨(n - (k - x), n - 1 - x), ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_antidiagonal]
        refine ⟨by omega, ⟨by omega, by omega⟩⟩
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
        have heq : n - x.1 = k - (n - 1 - x.2) := by omega
        rw [heq]
    rw [Polynomial.coeff_sub, hAPu, hBPy]
    have hvu : ∀ s ∈ Finset.range (k + 1),
        vuCoeff (k - s) = G.channelCoeff v (k + 1 - s) +
          ∑ r ∈ Finset.range (k - s), vyCoeff r * G.impulse (k - s - r) := fun s hs ↦ by
      have hsk : s < k + 1 := Finset.mem_range.mp hs
      have hc := hchan_eq (k + 1 - s) (by omega)
      have hsub1 : k + 1 - s - 1 = k - s := by omega
      rw [hsub1] at hc
      linarith
    have hsum1 : ∑ s ∈ Finset.range (k + 1), aCoeff s * vuCoeff (k - s) =
        ∑ s ∈ Finset.range (k + 1), aCoeff s * G.channelCoeff v (k + 1 - s) +
          ∑ s ∈ Finset.range (k + 1), aCoeff s *
            ∑ r ∈ Finset.range (k - s), vyCoeff r * G.impulse (k - s - r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [hvu s hs, mul_add]
    rw [hsum1, add_sub_assoc]
    suffices hconv : ∑ s ∈ Finset.range (k + 1), aCoeff s *
        ∑ r ∈ Finset.range (k - s), vyCoeff r * G.impulse (k - s - r) =
        ∑ r ∈ Finset.range k, bCoeff (k - r) * vyCoeff r by
      rw [hconv, sub_self, add_zero]
    have hL2 : ∑ s ∈ Finset.range (k + 1), aCoeff s *
        ∑ r ∈ Finset.range (k - s), vyCoeff r * G.impulse (k - s - r) =
        ∑ s ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (k + 1),
          (if s + r < k then aCoeff s * (vyCoeff r * G.impulse (k - s - r)) else 0) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsk : s < k + 1 := Finset.mem_range.mp hs
      rw [Finset.mul_sum]
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun r ↦ if s + r < k then aCoeff s * (vyCoeff r * G.impulse (k - s - r)) else 0)
        (show k - s ≤ k + 1 by omega)
      rw [← hsplit]
      have h1 : ∑ r ∈ Finset.range (k - s),
          (if s + r < k then aCoeff s * (vyCoeff r * G.impulse (k - s - r)) else 0) =
          ∑ r ∈ Finset.range (k - s), aCoeff s * (vyCoeff r * G.impulse (k - s - r)) :=
        Finset.sum_congr rfl fun r hr ↦
          ite_eq_left_iff.mpr fun h ↦ by exfalso; have := Finset.mem_range.mp hr; omega
      have h2 : ∑ r ∈ Finset.Ico (k - s) (k + 1),
          (if s + r < k then aCoeff s * (vyCoeff r * G.impulse (k - s - r)) else 0) = 0 :=
        Finset.sum_eq_zero fun r hr ↦
          ite_eq_right_iff.mpr fun h ↦ by exfalso; have := (Finset.mem_Ico.mp hr).1; omega
      rw [h1, h2, add_zero]
    rw [hL2, Finset.sum_comm]
    have hR2 : ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1),
          (if s + r < k then aCoeff s * (vyCoeff r * G.impulse (k - s - r)) else 0) =
        ∑ r ∈ Finset.range k,
          (∑ s ∈ Finset.range (k - r), aCoeff s * G.impulse ((k - r) - s)) * vyCoeff r := by
      rw [Finset.sum_range_succ]
      have htop : ∑ s ∈ Finset.range (k + 1),
          (if s + k < k then aCoeff s * (vyCoeff k * G.impulse (k - s - k)) else 0) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      rw [htop, add_zero]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrk : r < k := Finset.mem_range.mp hr
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun s ↦ if s + r < k then aCoeff s * (vyCoeff r * G.impulse (k - s - r)) else 0)
        (show k - r ≤ k + 1 by omega)
      rw [← hsplit]
      have h1 : ∑ s ∈ Finset.range (k - r),
          (if s + r < k then aCoeff s * (vyCoeff r * G.impulse (k - s - r)) else 0) =
          (∑ s ∈ Finset.range (k - r), aCoeff s * G.impulse (k - r - s)) * vyCoeff r := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsr : s + r < k := by have := Finset.mem_range.mp hs; omega
        have hind : k - s - r = k - r - s := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hsr).elim), hind]; ring
      have h2 : ∑ s ∈ Finset.Ico (k - r) (k + 1),
          (if s + r < k then aCoeff s * (vyCoeff r * G.impulse (k - s - r)) else 0) = 0 :=
        Finset.sum_eq_zero fun s hs ↦
          ite_eq_right_iff.mpr fun h ↦ by exfalso; have := (Finset.mem_Ico.mp hs).1; omega
      rw [h1, h2, add_zero]
    rw [hR2]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk : r < k := Finset.mem_range.mp hr
    rw [himp_conv (k - r) (by omega)]
  have hW_zero : W = 0 := by
    ext m
    rw [Polynomial.coeff_zero]
    by_cases hm : m < 2 * n
    · have hk : 2 * n - 1 - m < 2 * n := by omega
      have hmeq : 2 * n - 1 - (2 * n - 1 - m) = m := by omega
      rw [← hmeq, hW_coeff_eq (2 * n - 1 - m) hk]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsk : s < 2 * n - 1 - m + 1 := Finset.mem_range.mp hs
      have h1 : 1 ≤ 2 * n - 1 - m + 1 - s := by omega
      have h2 : 2 * n - 1 - m + 1 - s ≤ 2 * n := by omega
      rw [hv _ h1 h2, mul_zero]
    · exact hdegW m (le_of_not_gt hm)
  have hmul_eq : G.denomPoly * Pu = G.numerPoly * Py := sub_eq_zero.mp hW_zero
  have hdvd_Py : G.denomPoly ∣ Py := by
    refine hcop.dvd_of_dvd_mul_left ⟨Pu, ?_⟩
    rw [hmul_eq, mul_comm]
  have hPy_zero : Py = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd_Py hne
    omega
  have hPu_zero : Pu = 0 := by
    have hmul0 : G.denomPoly * Pu = 0 := by rw [hmul_eq, hPy_zero, mul_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left hmonicA.ne_zero
  ext (j | j)
  · have hjlt : n - 1 - j.1 < n := by have hj := j.2; omega
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff (n - 1 - j.1)) hPy_zero
    rw [hcoeff_Py (n - 1 - j.1), Polynomial.coeff_zero] at hc
    simp only [hjlt, ↓reduceDIte] at hc
    have heq : (⟨n - 1 - (n - 1 - j.1), by omega⟩ : Fin n) = j :=
      Fin.ext (by simp; have hj := j.2; omega)
    simpa [heq] using hc
  · have hjlt : n - 1 - j.1 < n := by have hj := j.2; omega
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff (n - 1 - j.1)) hPu_zero
    rw [hcoeff_Pu (n - 1 - j.1), Polynomial.coeff_zero] at hc
    simp only [hjlt, ↓reduceDIte] at hc
    have heq : (⟨n - 1 - (n - 1 - j.1), by omega⟩ : Fin n) = j :=
      Fin.ext (by simp; have hj := j.2; omega)
    simpa [heq] using hc

/-- **Positive minimum over the unit sphere** (Appendix `\label{proof:information_bound}`):
for a minimal $n$th-order plant $G(q)$ and horizon $N = 2n + 1$, the continuous nonnegative
function $v \mapsto \sum_{d=1}^{2n} (2n + 1 - d)\, c_d(v)^2$ attains a strictly positive
minimum $r > 0$ on the Euclidean unit sphere $\{v \in \mathbb{R}^{2n} : v \cdot v = 1\}$. -/
theorem SISOPlant.exists_pos_channelCoeff_sum_min (G : SISOPlant n) (hG : G.IsMinimal) :
    ∃ r : ℝ, 0 < r ∧
      ∀ v : Fin n ⊕ Fin n → ℝ, v ⬝ᵥ v = 1 →
        r ≤ ∑ d ∈ Finset.Icc 1 (2 * n), ((2 * n + 1 - d : ℕ) : ℝ) * G.channelCoeff v d ^ 2 := by
  let S : Set (Fin n ⊕ Fin n → ℝ) := {v | v ⬝ᵥ v = 1}
  let F : (Fin n ⊕ Fin n → ℝ) → ℝ :=
    fun v ↦ ∑ d ∈ Finset.Icc 1 (2 * n), ((2 * n + 1 - d : ℕ) : ℝ) * G.channelCoeff v d ^ 2
  have hS_closed : IsClosed S := by
    have hcont : Continuous (fun v : Fin n ⊕ Fin n → ℝ ↦ v ⬝ᵥ v) := by
      rw [show (fun v : Fin n ⊕ Fin n → ℝ ↦ v ⬝ᵥ v) =
          fun v ↦ ∑ i : Fin n ⊕ Fin n, v i * v i from rfl]
      have hsum1 : ∀ (s : Finset (Fin n ⊕ Fin n))
          (f : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n → ℝ) → ℝ),
          (∀ i ∈ s, Continuous (f i)) → Continuous (fun v ↦ ∑ i ∈ s, f i v) := by
        intro s f hf
        classical
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty] using continuous_const
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hf a (Finset.mem_insert_self a s)).add
            (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      exact hsum1 Finset.univ (fun i v ↦ v i * v i)
        fun i _ ↦ (continuous_apply i).mul (continuous_apply i)
    exact isClosed_eq hcont continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n ⊕ Fin n → ℝ)]
    refine ⟨1, fun v hv ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
    have hsq : v i ^ 2 ≤ v ⬝ᵥ v := by
      have h1 := Finset.single_le_sum (f := fun j ↦ v j * v j)
        (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
      simpa only [sq, dotProduct] using h1
    rw [hv] at hsq
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    exact hsq
  have hS_compact : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hS_nonempty : S.Nonempty := by
    refine ⟨fun p ↦ match p with
      | Sum.inl j => if j.1 = 0 then 1 else 0
      | Sum.inr _ => 0, ?_⟩
    have h0 : (⟨0, hG.1⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    simp only [S, Set.mem_ofPred_eq, dotProduct, Fintype.sum_sum_type, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single ⟨0, hG.1⟩]
    · simp
    · intro j _ hne
      have hj0 : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp [hj0]
    · intro habs; exact (habs h0).elim
  have hF_cont : Continuous F := by
    have hsum2 : ∀ (s : Finset ℕ) (f : ℕ → (Fin n ⊕ Fin n → ℝ) → ℝ),
        (∀ i ∈ s, Continuous (f i)) → Continuous (fun v ↦ ∑ i ∈ s, f i v) := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using continuous_const
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hsum2 (Finset.Icc 1 (2 * n))
      (fun d v ↦ ((2 * n + 1 - d : ℕ) : ℝ) * G.channelCoeff v d ^ 2)
      fun d _ ↦ continuous_const.mul ((G.continuous_channelCoeff d).pow 2)
  obtain ⟨v₀, hv₀S, hv₀_min⟩ := hS_compact.exists_isMinOn hS_nonempty hF_cont.continuousOn
  have hv₀_pos : 0 < F v₀ := by
    have hnn : 0 ≤ F v₀ := Finset.sum_nonneg fun d _ ↦ by positivity
    refine lt_of_le_of_ne hnn ?_
    intro h0
    have hsum0 : F v₀ = 0 := h0.symm
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun d _ ↦ by positivity)] at hsum0
    have hcoeff0 : ∀ d : ℕ, 1 ≤ d → d ≤ 2 * n → G.channelCoeff v₀ d = 0 := fun d hd1 hd2 ↦ by
      have hd_mem : d ∈ Finset.Icc 1 (2 * n) := Finset.mem_Icc.mpr ⟨hd1, hd2⟩
      have hterm := hsum0 d hd_mem
      have hpos_wt : (0 : ℝ) < ((2 * n + 1 - d : ℕ) : ℝ) :=
        by exact_mod_cast (by omega : 0 < 2 * n + 1 - d)
      have hsq0 : G.channelCoeff v₀ d ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left hpos_wt.ne'
      exact sq_eq_zero_iff.mp hsq0
    have hv₀0 : v₀ = 0 := G.eq_zero_of_forall_channelCoeff_eq_zero hG hcoeff0
    have hdot : v₀ ⬝ᵥ v₀ = 1 := hv₀S
    rw [hv₀0, dotProduct_zero] at hdot
    norm_num at hdot
  exact ⟨F v₀, hv₀_pos, fun v hv ↦ hv₀_min hv⟩

end SISOPlant

end Papers.arxiv_2610_12353
