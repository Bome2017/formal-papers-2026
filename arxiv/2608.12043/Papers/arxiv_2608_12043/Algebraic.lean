module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "Direct Acceleration of Stochastic Root-Finding Without Variance
Reduction and Regularization", arXiv:2608.12043, https://arxiv.org/abs/2608.12043. Original paper
copyright (c) 2026 TaeHo Yoon and Nicolas Loizou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic

/-!
# Sequence-Driven Dual-OHM Trajectory and Convex Representation (`arXiv:2608.12043`)

Purely algebraic core of the Dual Optimal Halpern Method (Dual-OHM) and its stochastic extension
(S-Dual-OHM) from Yoon and Loizou (`arXiv:2608.12043`), valid on arbitrary real inner product
spaces without any stochasticity or operator-regularity assumptions:

- General sequence-driven Dual-OHM trajectory `Papers.arxiv_2608_12043.dualOHMSeq` for an
  arbitrary sequence of step operators $T_k : E \to E$.
- Convex representation (`Papers.arxiv_2608_12043.dualOHMSeq_eq_convex_comb`,
  `Papers.arxiv_2608_12043.dualOHMSeq_eq_convex_comb_split`, Lemma A.1 /
  `lemma:convex-representation`) expressing $x_k$ as a convex combination of $x_0$ and $T_t(x_t)$
  for $0 \le t < k$, with exact weight sums (`Papers.arxiv_2608_12043.sum_dualOHMWeight_eq`).
- Exact algebraic weight identities for the leave-one-out recursion
  (`Papers.arxiv_2608_12043.loo_weight_base_eq`,
  `Papers.arxiv_2608_12043.loo_weight_sum_one`,
  `Papers.arxiv_2608_12043.loo_weight_sum_two`,
  `Papers.arxiv_2608_12043.loo_weight_recursion_step`).
- Finite sub-convex Jensen inequality for squared Hilbert norms
  (`Papers.arxiv_2608_12043.norm_sum_smul_sq_le`).

## Main declarations

- `Papers.arxiv_2608_12043.dualOHMSeq`, `Papers.arxiv_2608_12043.dualOHMSeq_def`,
  `Papers.arxiv_2608_12043.dualOHMSeq_zero`, `Papers.arxiv_2608_12043.dualOHMSeq_one`,
  `Papers.arxiv_2608_12043.dualOHMSeq_succ_succ`,
  `Papers.arxiv_2608_12043.dualOHMSeq_congr`
- `Papers.arxiv_2608_12043.dualOHMWeight`, `Papers.arxiv_2608_12043.dualOHMWeight_def`,
  `Papers.arxiv_2608_12043.dualOHMWeight_last`, `Papers.arxiv_2608_12043.dualOHMWeight_lt`,
  `Papers.arxiv_2608_12043.dualOHMWeight_nonneg`,
  `Papers.arxiv_2608_12043.sum_dualOHMWeight_eq`,
  `Papers.arxiv_2608_12043.sum_dualOHMWeight_le_one`,
  `Papers.arxiv_2608_12043.sum_inv_sub_mul_sub_eq`
- `Papers.arxiv_2608_12043.dualOHMSeq_eq_convex_comb`,
  `Papers.arxiv_2608_12043.dualOHMSeq_eq_convex_comb_split`
- `Papers.arxiv_2608_12043.loo_weight_base_eq`,
  `Papers.arxiv_2608_12043.loo_weight_sum_one`,
  `Papers.arxiv_2608_12043.loo_weight_sum_two`,
  `Papers.arxiv_2608_12043.loo_weight_recursion_step`
- `Papers.arxiv_2608_12043.norm_sum_smul_sq_le`

## Source correspondence

- Equation `eqn:stochastic-Dual-OHM` (`arxiv.tex`, line 346):
  `Papers.arxiv_2608_12043.dualOHMSeq`.
- Lemma A.1 (`lemma:convex-representation`, `arxiv.tex`, lines 847–866):
  `Papers.arxiv_2608_12043.dualOHMSeq_eq_convex_comb`,
  `Papers.arxiv_2608_12043.dualOHMSeq_eq_convex_comb_split`.
- Lemma A.2 algebraic steps (`arxiv.tex`, lines 901, 916, 935–948):
  `Papers.arxiv_2608_12043.sum_dualOHMWeight_eq`,
  `Papers.arxiv_2608_12043.loo_weight_base_eq`,
  `Papers.arxiv_2608_12043.loo_weight_sum_one`,
  `Papers.arxiv_2608_12043.loo_weight_sum_two`,
  `Papers.arxiv_2608_12043.loo_weight_recursion_step`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_12043

open Finset
open scoped InnerProductSpace BigOperators

/-! ### General Sequence-Driven Dual-OHM Trajectory -/

section DualOHMSeqDef

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Sequence-driven Dual-OHM iterates for horizon $N \in \mathbb{N}$, operator sequence
$T : \mathbb{N} \to E \to E$, and initial point $x_0 \in E$, defined with the convention
$T_{-1}(x_{-1}) = x_0$:
$x_0$, $x_1 = x_0 + \frac{N-1}{N}(T_0(x_0) - x_0)$, and
$x_{k+2} = x_{k+1} + \frac{N - (k+1) - 1}{N - (k+1)} (T_{k+1}(x_{k+1}) - T_k(x_k))$. -/
noncomputable def dualOHMSeq (N : ℕ) (T : ℕ → E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | 1 => x₀ + (((N : ℝ) - 1) / (N : ℝ)) • (T 0 x₀ - x₀)
  | k + 2 =>
    dualOHMSeq N T x₀ (k + 1) +
      (((N : ℝ) - ((k + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - ((k + 1 : ℕ) : ℝ))) •
        (T (k + 1) (dualOHMSeq N T x₀ (k + 1)) - T k (dualOHMSeq N T x₀ k))

/-- Stepwise definitional characterization of `dualOHMSeq`. -/
theorem dualOHMSeq_def (N : ℕ) (T : ℕ → E → E) (x₀ : E) :
    ∀ k : ℕ, dualOHMSeq N T x₀ k =
      match k with
      | 0 => x₀
      | 1 => x₀ + (((N : ℝ) - 1) / (N : ℝ)) • (T 0 x₀ - x₀)
      | m + 2 =>
        dualOHMSeq N T x₀ (m + 1) +
          (((N : ℝ) - ((m + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - ((m + 1 : ℕ) : ℝ))) •
            (T (m + 1) (dualOHMSeq N T x₀ (m + 1)) - T m (dualOHMSeq N T x₀ m))
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- Initial value of `dualOHMSeq` at $k = 0$. -/
@[simp, grind =]
theorem dualOHMSeq_zero (N : ℕ) (T : ℕ → E → E) (x₀ : E) :
    dualOHMSeq N T x₀ 0 = x₀ :=
  rfl

/-- First step of `dualOHMSeq` at $k = 1$. -/
@[simp, grind =]
theorem dualOHMSeq_one (N : ℕ) (T : ℕ → E → E) (x₀ : E) :
    dualOHMSeq N T x₀ 1 = x₀ + (((N : ℝ) - 1) / (N : ℝ)) • (T 0 x₀ - x₀) :=
  rfl

/-- Recursive step of `dualOHMSeq` at $k + 2$. -/
@[simp, grind =]
theorem dualOHMSeq_succ_succ (N : ℕ) (T : ℕ → E → E) (x₀ : E) (k : ℕ) :
    dualOHMSeq N T x₀ (k + 2) =
      dualOHMSeq N T x₀ (k + 1) +
        (((N : ℝ) - ((k + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - ((k + 1 : ℕ) : ℝ))) •
          (T (k + 1) (dualOHMSeq N T x₀ (k + 1)) - T k (dualOHMSeq N T x₀ k)) :=
  rfl

/-- Causal congruence for `dualOHMSeq`: iterate $x_k$ depends only on the operators $T_t$
for $t < k$. -/
theorem dualOHMSeq_congr {N : ℕ} {T₁ T₂ : ℕ → E → E} {x₀ : E} {k : ℕ}
    (h : ∀ t < k, ∀ x : E, T₁ t x = T₂ t x) :
    dualOHMSeq N T₁ x₀ k = dualOHMSeq N T₂ x₀ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 =>
      rw [dualOHMSeq_one, dualOHMSeq_one, h 0 (by omega) x₀]
    | m + 2 =>
      rw [dualOHMSeq_succ_succ, dualOHMSeq_succ_succ]
      have h1 : dualOHMSeq N T₁ x₀ (m + 1) = dualOHMSeq N T₂ x₀ (m + 1) :=
        ih (m + 1) (by omega) fun t ht ↦ h t (by omega)
      have h0 : dualOHMSeq N T₁ x₀ m = dualOHMSeq N T₂ x₀ m :=
        ih m (by omega) fun t ht ↦ h t (by omega)
      rw [h1, h0, h (m + 1) (by omega), h m (by omega)]

end DualOHMSeqDef

/-! ### Convex Representation Weights and Identities (Lemma A.1 & Lemma A.2) -/

section Weights

/-- Convex combination weights $w_{k,t}$ for the Dual-OHM representation of $x_k$ (Lemma A.1):
$w_{k, k-1} = \frac{N - k}{N - k + 1}$ and $w_{k, t} = \frac{1}{(N - t - 1)(N - t)}$ for
$0 \le t \le k - 2$. -/
noncomputable def dualOHMWeight (N k t : ℕ) : ℝ :=
  if t + 1 = k then ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - (k : ℝ) + 1)
  else 1 / (((N : ℝ) - (t : ℝ) - 1) * ((N : ℝ) - (t : ℝ)))

/-- Definitional expansion of `dualOHMWeight`. -/
theorem dualOHMWeight_def (N k t : ℕ) :
    dualOHMWeight N k t =
      if t + 1 = k then ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - (k : ℝ) + 1)
      else 1 / (((N : ℝ) - (t : ℝ) - 1) * ((N : ℝ) - (t : ℝ))) :=
  rfl

/-- Evaluation of `dualOHMWeight` at $t = m$ for $k = m + 1$. -/
@[simp, grind =]
theorem dualOHMWeight_succ (N m : ℕ) :
    dualOHMWeight N (m + 1) m =
      ((N : ℝ) - ((m + 1 : ℕ) : ℝ)) / ((N : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) := by
  simp [dualOHMWeight_def]

/-- Evaluation of `dualOHMWeight` at the last index $t = k - 1$. -/
@[simp, grind =]
theorem dualOHMWeight_last (N k : ℕ) (hk : 1 ≤ k) :
    dualOHMWeight N k (k - 1) = ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - (k : ℝ) + 1) := by
  have h : k - 1 + 1 = k := by omega
  simp [dualOHMWeight_def, h]

/-- Evaluation of `dualOHMWeight` at $t$ with $t + 1 < k$. -/
theorem dualOHMWeight_lt (N k t : ℕ) (ht : t + 1 < k) :
    dualOHMWeight N k t = 1 / (((N : ℝ) - (t : ℝ) - 1) * ((N : ℝ) - (t : ℝ))) := by
  have h : t + 1 ≠ k := by omega
  simp [dualOHMWeight_def, h]

/-- Nonnegativity of `dualOHMWeight N k t` for $t < k < N$. -/
theorem dualOHMWeight_nonneg {N k t : ℕ} (hkN : k < N) (htk : t < k) :
    0 ≤ dualOHMWeight N k t := by
  rw [dualOHMWeight_def]
  split_ifs with h
  · have h1 : (0 : ℝ) ≤ (N : ℝ) - (k : ℝ) := by
      have : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN.le
      linarith
    have h2 : (0 : ℝ) ≤ (N : ℝ) - (k : ℝ) + 1 := by linarith
    exact div_nonneg h1 h2
  · have ht1 : (t : ℝ) + 1 ≤ (N : ℝ) := by
      have : t + 1 ≤ N := by omega
      exact_mod_cast this
    have h1 : (0 : ℝ) ≤ (N : ℝ) - (t : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) ≤ (N : ℝ) - (t : ℝ) := by linarith
    exact div_nonneg zero_le_one (mul_nonneg h1 h2)

/-- Telescoping sum of interior weights
$\sum_{t=a}^{b-1} \frac{1}{(N - t - 1)(N - t)} = \frac{1}{N - b} - \frac{1}{N - a}$
for $a \le b < N$. -/
theorem sum_inv_sub_mul_sub_eq {N a b : ℕ} (hab : a ≤ b) (hbN : b < N) :
    ∑ t ∈ Finset.Ico a b, 1 / (((N : ℝ) - (t : ℝ) - 1) * ((N : ℝ) - (t : ℝ))) =
      1 / ((N : ℝ) - (b : ℝ)) - 1 / ((N : ℝ) - (a : ℝ)) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have ham : a ≤ m := by omega
      have hmN : m < N := by omega
      rw [Finset.sum_Ico_succ_top ham, ih ham hmN]
      have hm1 : (N : ℝ) - (m : ℝ) ≠ 0 := by
        have : (m : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hmN
        linarith
      have hlt_cast : ((m : ℝ) + 1) < (N : ℝ) := by
        have : ((m + 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hbN
        simpa using this
      have hm2' : (N : ℝ) - ((m : ℝ) + 1) ≠ 0 := by linarith
      have hm2'' : (N : ℝ) - (m : ℝ) - 1 ≠ 0 := by linarith
      push_cast
      field_simp [hm1, hm2', hm2'']
      ring

/-- Total sum of weights $\sum_{t=0}^{k-1} w_{k,t} = 1 - \frac{1}{N}$ for $1 \le k < N$. -/
theorem sum_dualOHMWeight_eq {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) :
    ∑ t ∈ Finset.range k, dualOHMWeight N k t = 1 - 1 / (N : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Finset.sum_range_succ, dualOHMWeight_succ]
  have hsum :
      ∑ t ∈ Finset.range m, dualOHMWeight N (m + 1) t =
        ∑ t ∈ Finset.Ico 0 m, 1 / (((N : ℝ) - (t : ℝ) - 1) * ((N : ℝ) - (t : ℝ))) := by
    rw [Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_range] at ht
    exact dualOHMWeight_lt N (m + 1) t (by omega)
  rw [hsum, sum_inv_sub_mul_sub_eq (Nat.zero_le m) (by omega)]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmN : (N : ℝ) - (m : ℝ) ≠ 0 := by
    have : (m : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
    linarith
  push_cast
  have hden : (N : ℝ) - ((m : ℝ) + 1) + 1 = (N : ℝ) - (m : ℝ) := by ring
  rw [hden]
  field_simp [hN0, hmN]
  ring

/-- Upper bound $\sum_{t=0}^{k-1} w_{k,t} \le 1$ for $1 \le k < N$. -/
theorem sum_dualOHMWeight_le_one {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) :
    ∑ t ∈ Finset.range k, dualOHMWeight N k t ≤ 1 := by
  rw [sum_dualOHMWeight_eq hk hkN]
  have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  linarith

/-- Base-case algebraic identity at $k = s + 1$ for the leave-one-out stability recursion
(Lemma A.2, `arxiv.tex`, line 916). -/
theorem loo_weight_base_eq {N s : ℕ} (hs : s + 1 < N) (νsq : ℝ) :
    dualOHMWeight N (s + 1) s * (2 * νsq) =
      νsq * (1 + ((N : ℝ) - ((s + 1 : ℕ) : ℝ)) * ((N : ℝ) - ((s + 1 : ℕ) : ℝ) - 1) /
        (((N : ℝ) - (s : ℝ)) * ((N : ℝ) - (s : ℝ) - 1))) := by
  rw [dualOHMWeight_succ]
  have hNs : (N : ℝ) - (s : ℝ) ≠ 0 := by
    have : (s : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
    linarith
  have hNs1 : (N : ℝ) - (s : ℝ) - 1 ≠ 0 := by
    have : (s : ℝ) + 1 < (N : ℝ) := by exact_mod_cast hs
    linarith
  push_cast
  have hden : (N : ℝ) - ((s : ℝ) + 1) + 1 = (N : ℝ) - (s : ℝ) := by ring
  rw [hden]
  field_simp [hNs, hNs1]
  ring

/-- First leave-one-out weight sum identity (Lemma A.2, `arxiv.tex`, line 937):
$2 w_{\ell, s} + \sum_{t = s + 1}^{\ell - 1} w_{\ell, t}
= 1 - \frac{1}{N - s} + \frac{1}{(N - s)(N - s - 1)}$ for $s + 2 \le \ell < N$. -/
theorem loo_weight_sum_one {N s l : ℕ} (hsl : s + 2 ≤ l) (hlN : l < N) :
    2 * dualOHMWeight N l s + ∑ t ∈ Finset.Ico (s + 1) l, dualOHMWeight N l t =
      1 - 1 / ((N : ℝ) - (s : ℝ)) + 1 / (((N : ℝ) - (s : ℝ)) * ((N : ℝ) - (s : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [Finset.sum_Ico_succ_top (by omega : s + 1 ≤ m),
    dualOHMWeight_lt N (m + 1) s (by omega), dualOHMWeight_succ]
  have hsum :
      ∑ t ∈ Finset.Ico (s + 1) m, dualOHMWeight N (m + 1) t =
        ∑ t ∈ Finset.Ico (s + 1) m, 1 / (((N : ℝ) - (t : ℝ) - 1) * ((N : ℝ) - (t : ℝ))) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Ico] at ht
    exact dualOHMWeight_lt N (m + 1) t (by omega)
  rw [hsum, sum_inv_sub_mul_sub_eq (by omega : s + 1 ≤ m) (by omega : m < N)]
  have hNs : (N : ℝ) - (s : ℝ) ≠ 0 := by
    have : (s : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
    linarith
  have hNs1 : (N : ℝ) - (s : ℝ) - 1 ≠ 0 := by
    have : (s : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (show s + 1 < N by omega)
    linarith
  have hNm : (N : ℝ) - (m : ℝ) ≠ 0 := by
    have : (m : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
    linarith
  push_cast
  have hden1 : (N : ℝ) - ((m : ℝ) + 1) + 1 = (N : ℝ) - (m : ℝ) := by ring
  have hden2 : (N : ℝ) - ((s : ℝ) + 1) = (N : ℝ) - (s : ℝ) - 1 := by ring
  rw [hden1, hden2]
  field_simp [hNs, hNs1, hNm]
  ring

/-- Second leave-one-out weight sum identity (Lemma A.2, `arxiv.tex`, lines 941–942):
$\sum_{t = s + 1}^{\ell - 1} w_{\ell, t} (N - t)(N - t - 1)
= (N - s - 2) + (N - \ell)(N - \ell - 1)$ for $s + 2 \le \ell < N$. -/
theorem loo_weight_sum_two {N s l : ℕ} (hsl : s + 2 ≤ l) (hlN : l < N) :
    ∑ t ∈ Finset.Ico (s + 1) l,
      dualOHMWeight N l t * ((N : ℝ) - (t : ℝ)) * ((N : ℝ) - (t : ℝ) - 1) =
        ((N : ℝ) - (s : ℝ) - 2) + ((N : ℝ) - (l : ℝ)) * ((N : ℝ) - (l : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [Finset.sum_Ico_succ_top (by omega : s + 1 ≤ m), dualOHMWeight_succ]
  have hsum :
      ∑ t ∈ Finset.Ico (s + 1) m,
        dualOHMWeight N (m + 1) t * ((N : ℝ) - (t : ℝ)) * ((N : ℝ) - (t : ℝ) - 1) =
          ∑ _t ∈ Finset.Ico (s + 1) m, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Ico] at ht
    rw [dualOHMWeight_lt N (m + 1) t (by omega)]
    have hNt : (N : ℝ) - (t : ℝ) ≠ 0 := by
      have : (t : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith
    have hNt1 : (N : ℝ) - (t : ℝ) - 1 ≠ 0 := by
      have : (t : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (show t + 1 < N by omega)
      linarith
    field_simp [hNt, hNt1]
  rw [hsum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  have hcast : ((m - (s + 1) : ℕ) : ℝ) = (m : ℝ) - ((s : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega : s + 1 ≤ m)]
    push_cast
    ring
  rw [hcast]
  have hNm : (N : ℝ) - (m : ℝ) ≠ 0 := by
    have : (m : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
    linarith
  push_cast
  have hden : (N : ℝ) - ((m : ℝ) + 1) + 1 = (N : ℝ) - (m : ℝ) := by ring
  rw [hden]
  field_simp [hNm]
  ring

/-- Combined algebraic induction step for the leave-one-out stability recursion
(Lemma A.2, `arxiv.tex`, lines 932–948). -/
theorem loo_weight_recursion_step {N s l : ℕ} (hsl : s + 2 ≤ l) (hlN : l < N) (νsq : ℝ) :
    2 * dualOHMWeight N l s * νsq +
      ∑ t ∈ Finset.Ico (s + 1) l,
        dualOHMWeight N l t *
          (νsq * (1 + ((N : ℝ) - (t : ℝ)) * ((N : ℝ) - (t : ℝ) - 1) /
            (((N : ℝ) - (s : ℝ)) * ((N : ℝ) - (s : ℝ) - 1)))) =
      νsq * (1 + ((N : ℝ) - (l : ℝ)) * ((N : ℝ) - (l : ℝ) - 1) /
        (((N : ℝ) - (s : ℝ)) * ((N : ℝ) - (s : ℝ) - 1))) := by
  have hsplit :
      ∑ t ∈ Finset.Ico (s + 1) l,
        dualOHMWeight N l t *
          (νsq * (1 + ((N : ℝ) - (t : ℝ)) * ((N : ℝ) - (t : ℝ) - 1) /
            (((N : ℝ) - (s : ℝ)) * ((N : ℝ) - (s : ℝ) - 1)))) =
        νsq * (∑ t ∈ Finset.Ico (s + 1) l, dualOHMWeight N l t) +
        (νsq / (((N : ℝ) - (s : ℝ)) * ((N : ℝ) - (s : ℝ) - 1))) *
          ∑ t ∈ Finset.Ico (s + 1) l,
            dualOHMWeight N l t * ((N : ℝ) - (t : ℝ)) * ((N : ℝ) - (t : ℝ) - 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [hsplit]
  have h1 := loo_weight_sum_one hsl hlN
  have h2 := loo_weight_sum_two hsl hlN
  have hcomb :
      2 * dualOHMWeight N l s * νsq +
        νsq * ∑ t ∈ Finset.Ico (s + 1) l, dualOHMWeight N l t =
        νsq * (2 * dualOHMWeight N l s + ∑ t ∈ Finset.Ico (s + 1) l, dualOHMWeight N l t) := by
    ring
  rw [← add_assoc, hcomb, h1, h2]
  have hNs : (N : ℝ) - (s : ℝ) ≠ 0 := by
    have : (s : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
    linarith
  have hNs1 : (N : ℝ) - (s : ℝ) - 1 ≠ 0 := by
    have : (s : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (show s + 1 < N by omega)
    linarith
  field_simp [hNs, hNs1]
  ring

end Weights

/-! ### Convex Representation Theorem (Lemma A.1) -/

section ConvexRepresentation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Convex representation of Dual-OHM iterates** (Lemma A.1, `lemma:convex-representation`):
for $1 \le k < N$,
$x_k = \frac{1}{N} x_0 + \sum_{t=0}^{k-1} w_{k,t} T_t(x_t)$. -/
theorem dualOHMSeq_eq_convex_comb {N : ℕ} (T : ℕ → E → E) (x₀ : E) {k : ℕ}
    (hk : 1 ≤ k) (hkN : k < N) :
    dualOHMSeq N T x₀ k =
      (1 / (N : ℝ)) • x₀ +
        ∑ t ∈ Finset.range k, dualOHMWeight N k t • T t (dualOHMSeq N T x₀ t) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [dualOHMSeq_one, Finset.sum_range_one, dualOHMWeight_succ]
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc1 : (1 : ℝ) - ((N : ℝ) - 1) / (N : ℝ) = 1 / (N : ℝ) := by
        field_simp [hN0]
        ring
      have hc2 : (((N : ℝ) - ((0 + 1 : ℕ) : ℝ)) / ((N : ℝ) - ((0 + 1 : ℕ) : ℝ) + 1)) =
          ((N : ℝ) - 1) / (N : ℝ) := by
        push_cast
        ring
      rw [hc2, smul_sub, dualOHMSeq_zero]
      calc x₀ + ((((N : ℝ) - 1) / (N : ℝ)) • T 0 x₀ - (((N : ℝ) - 1) / (N : ℝ)) • x₀)
          = (1 : ℝ) • x₀ - (((N : ℝ) - 1) / (N : ℝ)) • x₀ +
              (((N : ℝ) - 1) / (N : ℝ)) • T 0 x₀ := by
            rw [one_smul]
            abel
        _ = (1 - ((N : ℝ) - 1) / (N : ℝ)) • x₀ + (((N : ℝ) - 1) / (N : ℝ)) • T 0 x₀ := by
            rw [sub_smul]
        _ = (1 / (N : ℝ)) • x₀ + (((N : ℝ) - 1) / (N : ℝ)) • T 0 x₀ := by rw [hc1]
    | succ r =>
      have hih := ih (by omega) (by omega)
      rw [dualOHMSeq_succ_succ]
      nth_rw 1 [hih]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hpre :
          ∑ t ∈ Finset.range r, dualOHMWeight N (r + 1) t • T t (dualOHMSeq N T x₀ t) =
            ∑ t ∈ Finset.range r, dualOHMWeight N (r + 2) t • T t (dualOHMSeq N T x₀ t) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.mem_range] at ht
        rw [dualOHMWeight_lt N (r + 1) t (by omega), dualOHMWeight_lt N (r + 2) t (by omega)]
      rw [hpre, dualOHMWeight_succ, dualOHMWeight_lt N (r + 2) r (by omega), dualOHMWeight_succ]
      have hNr : (N : ℝ) - (r : ℝ) ≠ 0 := by
        have : (r : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
      have hNr1 : (N : ℝ) - (r : ℝ) - 1 ≠ 0 := by
        have : (r : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (show r + 1 < N by omega)
        linarith
      have hcoef1 :
          (((N : ℝ) - ((r + 1 : ℕ) : ℝ)) / ((N : ℝ) - ((r + 1 : ℕ) : ℝ) + 1)) -
            (((N : ℝ) - ((r + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - ((r + 1 : ℕ) : ℝ))) =
          1 / (((N : ℝ) - (r : ℝ) - 1) * ((N : ℝ) - (r : ℝ))) := by
        push_cast
        have hden1 : (N : ℝ) - ((r : ℝ) + 1) + 1 = (N : ℝ) - (r : ℝ) := by ring
        have hden2 : (N : ℝ) - ((r : ℝ) + 1) = (N : ℝ) - (r : ℝ) - 1 := by ring
        rw [hden1, hden2]
        field_simp [hNr, hNr1]
        ring
      have hcoef2 :
          (((N : ℝ) - ((r + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - ((r + 1 : ℕ) : ℝ))) =
            (((N : ℝ) - ((r + 2 : ℕ) : ℝ)) / ((N : ℝ) - ((r + 2 : ℕ) : ℝ) + 1)) := by
        push_cast
        ring
      rw [smul_sub]
      calc (1 / (N : ℝ)) • x₀ +
              ((∑ t ∈ Finset.range r, dualOHMWeight N (r + 2) t • T t (dualOHMSeq N T x₀ t)) +
                (((N : ℝ) - ((r + 1 : ℕ) : ℝ)) / ((N : ℝ) - ((r + 1 : ℕ) : ℝ) + 1)) •
                  T r (dualOHMSeq N T x₀ r)) +
              ((((N : ℝ) - ((r + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - ((r + 1 : ℕ) : ℝ))) •
                  T (r + 1) (dualOHMSeq N T x₀ (r + 1)) -
                (((N : ℝ) - ((r + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - ((r + 1 : ℕ) : ℝ))) •
                  T r (dualOHMSeq N T x₀ r))
          = (1 / (N : ℝ)) • x₀ +
              ((∑ t ∈ Finset.range r, dualOHMWeight N (r + 2) t • T t (dualOHMSeq N T x₀ t)) +
                ((((N : ℝ) - ((r + 1 : ℕ) : ℝ)) / ((N : ℝ) - ((r + 1 : ℕ) : ℝ) + 1)) -
                  (((N : ℝ) - ((r + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - ((r + 1 : ℕ) : ℝ)))) •
                  T r (dualOHMSeq N T x₀ r) +
                (((N : ℝ) - ((r + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - ((r + 1 : ℕ) : ℝ))) •
                  T (r + 1) (dualOHMSeq N T x₀ (r + 1))) := by
            rw [sub_smul]
            abel
        _ = _ := by rw [hcoef1, hcoef2]

/-- Split form of Lemma A.1 (`eq:convex-representation`, `arxiv.tex`, line 852):
$x_k = \frac{1}{N} x_0 + \sum_{t=0}^{k-2} \frac{1}{(N - t - 1)(N - t)} T_t(x_t)
+ \frac{N - k}{N - k + 1} T_{k-1}(x_{k-1})$ for $1 \le k < N$. -/
theorem dualOHMSeq_eq_convex_comb_split {N : ℕ} (T : ℕ → E → E) (x₀ : E) {k : ℕ}
    (hk : 1 ≤ k) (hkN : k < N) :
    dualOHMSeq N T x₀ k =
      (1 / (N : ℝ)) • x₀ +
        (∑ t ∈ Finset.range (k - 1),
          (1 / (((N : ℝ) - (t : ℝ) - 1) * ((N : ℝ) - (t : ℝ)))) • T t (dualOHMSeq N T x₀ t)) +
        (((N : ℝ) - (k : ℝ)) / ((N : ℝ) - (k : ℝ) + 1)) •
          T (k - 1) (dualOHMSeq N T x₀ (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [dualOHMSeq_eq_convex_comb T x₀ hk hkN, Finset.sum_range_succ, Nat.succ_sub_one,
    dualOHMWeight_succ, add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_range] at ht
  rw [dualOHMWeight_lt N (m + 1) t (by omega)]

end ConvexRepresentation

/-! ### Finite Sub-Convex Jensen Inequality for Squared Norms -/

section SubConvexJensen

/-- Finite sub-convex Jensen inequality for squared norms: if $w_i \ge 0$ for all $i \in s$
and $\sum_{i \in s} w_i \le 1$, then
$\left\| \sum_{i \in s} w_i v_i \right\|^2 \le \sum_{i \in s} w_i \|v_i\|^2$. -/
theorem norm_sum_smul_sq_le {ι E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i ≤ 1)
    (v : ι → E) :
    ‖∑ i ∈ s, w i • v i‖ ^ 2 ≤ ∑ i ∈ s, w i * ‖v i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, w i • v i‖ ≤ ∑ i ∈ s, w i * ‖v i‖ := by
    calc ‖∑ i ∈ s, w i • v i‖
        ≤ ∑ i ∈ s, ‖w i • v i‖ := norm_sum_le s _
      _ = ∑ i ∈ s, w i * ‖v i‖ := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hw i hi)]
  have hcs : (∑ i ∈ s, w i * ‖v i‖) ^ 2 ≤
      (∑ i ∈ s, w i) * ∑ i ∈ s, w i * ‖v i‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (w i))
      (fun i ↦ Real.sqrt (w i) * ‖v i‖)
    have hlhs : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * ‖v i‖) =
        ∑ i ∈ s, w i * ‖v i‖ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
    have hrhs1 : ∑ i ∈ s, Real.sqrt (w i) ^ 2 = ∑ i ∈ s, w i :=
      Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hw i hi)
    have hrhs2 : ∑ i ∈ s, (Real.sqrt (w i) * ‖v i‖) ^ 2 = ∑ i ∈ s, w i * ‖v i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hw i hi)]
    rwa [hlhs, hrhs1, hrhs2] at h
  have hnonneg : 0 ≤ ∑ i ∈ s, w i * ‖v i‖ ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  calc ‖∑ i ∈ s, w i • v i‖ ^ 2
      ≤ (∑ i ∈ s, w i * ‖v i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * ‖v i‖ ^ 2 := hcs
    _ ≤ 1 * ∑ i ∈ s, w i * ‖v i‖ ^ 2 := mul_le_mul_of_nonneg_right hw_sum hnonneg
    _ = ∑ i ∈ s, w i * ‖v i‖ ^ 2 := one_mul _

end SubConvexJensen

end Papers.arxiv_2608_12043
