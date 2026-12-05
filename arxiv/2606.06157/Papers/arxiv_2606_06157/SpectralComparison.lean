module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinying Tang, Wenqian Zhang, "Spectral
   radius and maximum matching covered graphs with bounded matching number", arXiv:2606.06157
   (v1), https://arxiv.org/abs/2606.06157v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06157.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Spectral Radius Comparisons for `arXiv:2606.06157`

This module formalizes the polynomial comparison inequalities for the adjacency spectral radii
of the extremal graphs $G_0$, $H_b$, and $H_0$ in Section 3 of Tang–Zhang (`arXiv:2606.06157`,
`paper.tex:249-431`), under standard Lean axioms:

- **Case 1 (`n ≤ 3 * k + 6`)**: establishes $n - k - 2 < \rho(G_0)$, decomposes
  $\Phi_{H_b}(x)$ modulo $\Phi_{G_0}(x)$ with remainder factor `case1RemainderFactor`, proves
  `case1RemainderFactor n k b x > 0` for $x > n - k - 2$ (repairing the strict endpoint
  claim $h(n - k - 2) > 0$ at $n = 9, k = 1, b = 2$ where $h(n - k - 2) = 0$), and concludes
  $\rho(H_b) < \rho(G_0)$ for $2 \le b < (n - k) / 2$.
- **Case 2 (`n ≥ 3 * k + 8`)**: factors $\Phi_{H_b}(x) - \Phi_{H_0}(x) = (b - 2) q(x)$ via
  `case2DiffFactor`, proves $q(x) > 0$ for $x > n - k - 2$, and concludes
  $\rho(H_b) < \rho(H_0)$ for $2 < b \le (n - k) / 2$.

## Main declarations

- `adjSpectralRadius_G0Graph_gt`
- `case1RemainderFactor`, `case1RemainderFactor_def`, `case1RemainderFactor_apply`
- `eval_phiHb_eq_mul_phiG0_add_case1Remainder`, `case1RemainderFactor_at_endpoint_nonneg`
- `case1RemainderFactor_at_k1_b2_n9_eq_zero`, `exists_case1RemainderFactor_eq_zero`
- `case1RemainderFactor_pos_of_gt`, `adjSpectralRadius_HbGraph_lt_G0Graph`
- `case2DiffFactor`, `case2DiffFactor_def`, `case2DiffFactor_apply`
- `eval_phiHb_sub_eval_phiH0`, `case2DiffFactor_pos_of_gt`, `adjSpectralRadius_HbGraph_lt_H0Graph`
-/

public section

namespace Papers.arxiv_2606_06157

open SimpleGraph Polynomial

/-! ### 1. Case 1 (`n ≤ 3 * k + 6`) -/

section Case1

/-- Strict lower bound `(n : ℝ) - k - 2 < (G0Graph n k).adjSpectralRadius` for `1 ≤ k`,
`k + 4 ≤ n ≤ 3 * k + 6`, and `2 ∣ n - k` (`paper.tex:274-304`). -/
theorem adjSpectralRadius_G0Graph_gt {n k : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n)
    (hn_ub : n ≤ 3 * k + 6) (hpar : 2 ∣ n - k) :
    (n : ℝ) - (k : ℝ) - 2 < (G0Graph n k).adjSpectralRadius := by
  rw [adjSpectralRadius_G0Graph_eq (by omega) hpar]
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_lb_r : (k : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ub_r : (n : ℝ) ≤ 3 * (k : ℝ) + 6 := by exact_mod_cast hn_ub
  have hprod : ((n : ℝ) - ((k : ℝ) + 4)) * ((n : ℝ) - (3 * (k : ℝ) + 6)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hlin : 2 * (n : ℝ) - 10 * (k : ℝ) - 16 < 0 := by linarith
  have hid :
      ((n : ℝ) - (k : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) ^ 2 - (k : ℝ) ^ 2) -
        (3 * ((n : ℝ) - (k : ℝ) - 2)) ^ 2 =
      -4 * (((n : ℝ) - ((k : ℝ) + 4)) * ((n : ℝ) - (3 * (k : ℝ) + 6)) +
        2 * (n : ℝ) - 10 * (k : ℝ) - 16) := by ring
  have hsq :
      (3 * ((n : ℝ) - (k : ℝ) - 2)) ^ 2 <
        ((n : ℝ) - (k : ℝ) - 2) ^ 2 + 4 * ((n : ℝ) ^ 2 - (k : ℝ) ^ 2) := by linarith
  have hsqrt := Real.lt_sqrt_of_sq_lt hsq
  linarith

/-- The linear remainder factor $h(x) = (4k + 4b - 4)x + 8b(b + k - 1) - n^2 + k^2$
(`paper.tex:321`). -/
noncomputable def case1RemainderFactor (n k b : ℕ) (x : ℝ) : ℝ :=
  (4 * (k : ℝ) + 4 * (b : ℝ) - 4) * x + 8 * (b : ℝ) * ((b : ℝ) + (k : ℝ) - 1) -
    (n : ℝ) ^ 2 + (k : ℝ) ^ 2

/-- Definitional unfolding of `case1RemainderFactor`. -/
theorem case1RemainderFactor_def (n k b : ℕ) :
    case1RemainderFactor n k b = fun x ↦
      (4 * (k : ℝ) + 4 * (b : ℝ) - 4) * x + 8 * (b : ℝ) * ((b : ℝ) + (k : ℝ) - 1) -
        (n : ℝ) ^ 2 + (k : ℝ) ^ 2 := by rfl

/-- Pointwise evaluation of `case1RemainderFactor`. -/
@[simp] theorem case1RemainderFactor_apply (n k b : ℕ) (x : ℝ) :
    case1RemainderFactor n k b x =
      (4 * (k : ℝ) + 4 * (b : ℝ) - 4) * x + 8 * (b : ℝ) * ((b : ℝ) + (k : ℝ) - 1) -
        (n : ℝ) ^ 2 + (k : ℝ) ^ 2 := by rfl

/-- Polynomial division identity $\Phi_{H_b}(x) = (x - \frac{n-k-2b}{2})\Phi_{G_0}(x) +
\frac{n-k-2b}{8} h(x)$ (`paper.tex:309, 335`). -/
theorem eval_phiHb_eq_mul_phiG0_add_case1Remainder (n k b : ℕ) (x : ℝ) :
    (phiHb n k b).eval x =
      (x - ((n : ℝ) - (k : ℝ) - 2 * (b : ℝ)) / 2) * (phiG0 n k).eval x +
        (((n : ℝ) - (k : ℝ) - 2 * (b : ℝ)) / 8) * case1RemainderFactor n k b x := by
  rw [eval_phiHb, eval_phiG0, case1RemainderFactor_apply]
  ring

/-- Nonnegativity of $h(n - k - 2)$ on the interval $2b + k + 2 \le n \le 3k + 6$ for $k \ge 1$
and $b \ge 2$ (`paper.tex:328-331`). -/
theorem case1RemainderFactor_at_endpoint_nonneg {n k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b)
    (hbn : 2 * b + k + 2 ≤ n) (hn_ub : n ≤ 3 * k + 6) :
    0 ≤ case1RemainderFactor n k b ((n : ℝ) - (k : ℝ) - 2) := by
  set u : ℝ := 2 * (b : ℝ) + (k : ℝ) + 2
  set v : ℝ := 3 * (k : ℝ) + 6
  set N : ℝ := (n : ℝ)
  set K : ℝ := (k : ℝ)
  set B : ℝ := (b : ℝ)
  let f : ℝ → ℝ := fun y ↦
    (4 * K + 4 * B - 4) * (y - K - 2) + 8 * B * (B + K - 1) - y ^ 2 + K ^ 2
  have hk_r : (1 : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast hk
  have hb_r : (2 : ℝ) ≤ B := by dsimp only [B]; exact_mod_cast hb
  have hun : u ≤ N := by dsimp only [u, N, K, B]; exact_mod_cast hbn
  have hnv : N ≤ v := by dsimp only [v, N, K]; exact_mod_cast hn_ub
  have hfN : case1RemainderFactor n k b (N - K - 2) = f N := by
    rw [case1RemainderFactor_apply]
  have hfu : 16 ≤ f u := by
    have hsq : 0 ≤ (B - 2) ^ 2 := sq_nonneg (B - 2)
    have hprod : 0 ≤ (B - 2) * (K - 1) := mul_nonneg (by linarith) (by linarith)
    have hid :
        f u = 12 * (B - 2) ^ 2 + 12 * ((B - 2) * (K - 1)) +
          36 * (B - 2) + 20 * (K - 1) + 16 := by
      dsimp only [f, u]; ring
    linarith
  have hfv : 0 ≤ f v := by
    have hsq : 0 ≤ (B - 2) ^ 2 := sq_nonneg (B - 2)
    have hprod : 0 ≤ (K - 1) * (16 * (B - 2) + 4) := mul_nonneg (by linarith) (by linarith)
    have hid :
        f v = (K - 1) * (16 * (B - 2) + 4) + 8 * (B - 2) ^ 2 + 56 * (B - 2) := by
      dsimp only [f, v]; ring
    linarith
  rw [hfN]
  rcases eq_or_lt_of_le (hun.trans hnv) with huv | huv
  · have hNu : N = u := le_antisymm (huv ▸ hnv) hun
    rw [hNu]; linarith
  · have hquad : 0 ≤ (v - u) * (v - N) * (N - u) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hterm1 : 0 ≤ (v - N) * f u := mul_nonneg (by linarith) (by linarith)
    have hterm2 : 0 ≤ (N - u) * f v := mul_nonneg (by linarith) hfv
    have hinterp :
        (v - u) * f N = (v - u) * (v - N) * (N - u) + (v - N) * f u + (N - u) * f v := by
      dsimp only [f]; ring
    have hmul : 0 ≤ (v - u) * f N := by linarith
    exact nonneg_of_mul_nonneg_right hmul (by linarith)

/-- Erratum 2 concrete counterexample (`paper.tex:332`): at `n = 9`, `k = 1`, `b = 2`, the
endpoint value `h(n - k - 2)` equals `0` rather than being strictly positive. -/
theorem case1RemainderFactor_at_k1_b2_n9_eq_zero :
    case1RemainderFactor 9 1 2 ((9 : ℝ) - 1 - 2) = 0 := by
  rw [case1RemainderFactor_apply]
  norm_num

/-- Erratum 2 witness (`paper.tex:332`): all standing and Case 1 hypotheses hold at
`n = 9, k = 1, b = 2`, while `h(n - k - 2) = 0`, refuting `h(n - k - 2) > 0`. -/
theorem exists_case1RemainderFactor_eq_zero :
    ∃ n k b : ℕ, 1 ≤ k ∧ 2 ≤ b ∧ b < (n - k) / 2 ∧ 2 * b + k + 2 ≤ n ∧ n ≤ 3 * k + 6 ∧
      2 ∣ n - k ∧ case1RemainderFactor n k b ((n : ℝ) - (k : ℝ) - 2) = 0 :=
  ⟨9, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide,
    by rw [case1RemainderFactor_apply]; norm_num⟩

/-- Sharp repair of `paper.tex:332`: since $h(n - k - 2) \ge 0$ and the slope $4k + 4b - 4 > 0$,
$h(x) > 0$ holds strictly for every $x > n - k - 2$. -/
theorem case1RemainderFactor_pos_of_gt {n k b : ℕ} {x : ℝ} (hk : 1 ≤ k) (hb : 2 ≤ b)
    (hbn : 2 * b + k + 2 ≤ n) (hn_ub : n ≤ 3 * k + 6) (hx : (n : ℝ) - (k : ℝ) - 2 < x) :
    0 < case1RemainderFactor n k b x := by
  have h0 := case1RemainderFactor_at_endpoint_nonneg hk hb hbn hn_ub
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hslope : 0 < 4 * (k : ℝ) + 4 * (b : ℝ) - 4 := by linarith
  have hstep :
      case1RemainderFactor n k b x - case1RemainderFactor n k b ((n : ℝ) - (k : ℝ) - 2) =
        (4 * (k : ℝ) + 4 * (b : ℝ) - 4) * (x - ((n : ℝ) - (k : ℝ) - 2)) := by
    rw [case1RemainderFactor_apply, case1RemainderFactor_apply]
    ring
  have hpos := mul_pos hslope (sub_pos.mpr hx)
  linarith

/-- Case 1 spectral comparison (`paper.tex:257, 338-339`): for $1 \le k$, $n \le 3k + 6$ with
$2 \mid n - k$, and $2 \le b < (n - k) / 2$, $\rho(H_b) < \rho(G_0)$. -/
theorem adjSpectralRadius_HbGraph_lt_G0Graph {n k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b)
    (hbn : b < (n - k) / 2) (hn_ub : n ≤ 3 * k + 6) (hpar : 2 ∣ n - k) :
    (HbGraph n k b).adjSpectralRadius < (G0Graph n k).adjSpectralRadius := by
  have hbn2 : 2 * b + k + 2 ≤ n := by omega
  have hn4 : k + 4 ≤ n := by omega
  apply adjSpectralRadius_lt_of_phiHb_pos hk (by omega) (by omega)
  intro x hx
  have hr_gt := adjSpectralRadius_G0Graph_gt hk hn4 hn_ub hpar
  have hx_gt : (n : ℝ) - (k : ℝ) - 2 < x := hr_gt.trans_le hx
  have hphiG0 := eval_phiG0_nonneg_of_ge_adjSpectralRadius (by omega) hpar hx
  have hh := case1RemainderFactor_pos_of_gt hk hb hbn2 hn_ub hx_gt
  have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbn2_r : 2 * (b : ℝ) + (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hbn2
  have hlin_nn : 0 ≤ x - ((n : ℝ) - (k : ℝ) - 2 * (b : ℝ)) / 2 := by linarith
  have hrem_pos : 0 < ((n : ℝ) - (k : ℝ) - 2 * (b : ℝ)) / 8 := by linarith
  rw [eval_phiHb_eq_mul_phiG0_add_case1Remainder]
  linarith [mul_nonneg hlin_nn hphiG0, mul_pos hrem_pos hh]

end Case1

/-! ### 2. Case 2 (`n ≥ 3 * k + 8`) -/

section Case2

/-- The quadratic difference factor
$q(x) = x^2 - (b + k)x - 2b^2 + (n - 3k - 2)b + n + kn - k^2 - 5k - 4$ (`paper.tex:381`). -/
noncomputable def case2DiffFactor (n k b : ℕ) (x : ℝ) : ℝ :=
  x ^ 2 - ((b : ℝ) + (k : ℝ)) * x - 2 * (b : ℝ) ^ 2 +
    ((n : ℝ) - 3 * (k : ℝ) - 2) * (b : ℝ) + (n : ℝ) + (k : ℝ) * (n : ℝ) -
    (k : ℝ) ^ 2 - 5 * (k : ℝ) - 4

/-- Definitional unfolding of `case2DiffFactor`. -/
theorem case2DiffFactor_def (n k b : ℕ) :
    case2DiffFactor n k b = fun x ↦
      x ^ 2 - ((b : ℝ) + (k : ℝ)) * x - 2 * (b : ℝ) ^ 2 +
        ((n : ℝ) - 3 * (k : ℝ) - 2) * (b : ℝ) + (n : ℝ) + (k : ℝ) * (n : ℝ) -
        (k : ℝ) ^ 2 - 5 * (k : ℝ) - 4 := by rfl

/-- Pointwise evaluation of `case2DiffFactor`. -/
@[simp] theorem case2DiffFactor_apply (n k b : ℕ) (x : ℝ) :
    case2DiffFactor n k b x =
      x ^ 2 - ((b : ℝ) + (k : ℝ)) * x - 2 * (b : ℝ) ^ 2 +
        ((n : ℝ) - 3 * (k : ℝ) - 2) * (b : ℝ) + (n : ℝ) + (k : ℝ) * (n : ℝ) -
        (k : ℝ) ^ 2 - 5 * (k : ℝ) - 4 := by rfl

/-- Polynomial factorization $\Phi_{H_b}(x) - \Phi_{H_0}(x) = (b - 2) q(x)$
(`paper.tex:374-384`). -/
theorem eval_phiHb_sub_eval_phiH0 (n k b : ℕ) (x : ℝ) :
    (phiHb n k b).eval x - (phiH0 n k).eval x = ((b : ℝ) - 2) * case2DiffFactor n k b x := by
  rw [eval_phiHb, eval_phiH0, case2DiffFactor_apply]
  ring

/-- Positivity of $q(x)$ for $x > n - k - 2$ when $k \ge 1$, $3 \le b$, $2b + k \le n$, and
$n \ge 3k + 8$ (`paper.tex:385-417`). -/
theorem case2DiffFactor_pos_of_gt {n k b : ℕ} {x : ℝ} (hk : 1 ≤ k) (hb : 3 ≤ b)
    (hbn : 2 * b + k ≤ n) (hn_lb : 3 * k + 8 ≤ n) (hx : (n : ℝ) - (k : ℝ) - 2 < x) :
    0 < case2DiffFactor n k b x := by
  set N : ℝ := (n : ℝ)
  set K : ℝ := (k : ℝ)
  set B : ℝ := (b : ℝ)
  set u : ℝ := 3
  set v : ℝ := (N - K) / 2
  let g : ℝ → ℝ := fun y ↦ N ^ 2 - (2 * K + 3) * N + K ^ 2 + K - 2 * K * y - 2 * y ^ 2
  have hk_r : 1 ≤ K := by dsimp only [K]; exact_mod_cast hk
  have hb_r : 3 ≤ B := by dsimp only [B]; exact_mod_cast hb
  have hbn_r : 2 * B + K ≤ N := by dsimp only [N, K, B]; exact_mod_cast hbn
  have hn_lb_r : 3 * K + 8 ≤ N := by dsimp only [N, K]; exact_mod_cast hn_lb
  have hgu : 8 ≤ g u := by
    have ht_sq : 0 ≤ (N - (3 * K + 8)) ^ 2 := sq_nonneg (N - (3 * K + 8))
    have ht_lin : 0 ≤ (4 * K + 13) * (N - (3 * K + 8)) :=
      mul_nonneg (by linarith) (by linarith)
    have hK_sq : 0 ≤ K ^ 2 := sq_nonneg K
    have hid :
        g u = 4 * K ^ 2 + 18 * K + 22 + (N - (3 * K + 8)) ^ 2 +
          (4 * K + 13) * (N - (3 * K + 8)) := by
      dsimp only [g, u]; ring
    linarith
  have hgv : 8 ≤ g v := by
    have ht_sq : 0 ≤ (N - (3 * K + 8)) ^ 2 := sq_nonneg (N - (3 * K + 8))
    have ht_lin : 0 ≤ (2 * K + 10) * (N - (3 * K + 8)) :=
      mul_nonneg (by linarith) (by linarith)
    have hid :
        g v = 8 + ((N - (3 * K + 8)) ^ 2 + (2 * K + 10) * (N - (3 * K + 8))) / 2 := by
      dsimp only [g, v]; ring
    linarith
  have hvu : 2 ≤ v - u := by dsimp only [v, u]; linarith
  have hvb : 0 ≤ v - B := by dsimp only [v]; linarith
  have hbu : 0 ≤ B - u := by dsimp only [u]; linarith
  have hquad : 0 ≤ 2 * (v - u) * (v - B) * (B - u) :=
    mul_nonneg (mul_nonneg (by linarith) hvb) hbu
  have h1 : 8 * (v - B) ≤ (v - B) * g u := by
    have := mul_le_mul_of_nonneg_left hgu hvb; linarith
  have h2 : 8 * (B - u) ≤ (B - u) * g v := by
    have := mul_le_mul_of_nonneg_left hgv hbu; linarith
  have hinterp :
      (v - u) * g B = 2 * (v - u) * (v - B) * (B - u) + (v - B) * g u + (B - u) * g v := by
    dsimp only [g]; ring
  have hmul : 8 * (v - u) ≤ (v - u) * g B := by linarith
  have hgB : 8 ≤ g B := by
    by_contra! hlt
    have := mul_lt_mul_of_pos_left hlt (by linarith : 0 < v - u)
    linarith
  have h_at_end : 0 < case2DiffFactor n k b (N - K - 2) := by
    have heq : case2DiffFactor n k b (N - K - 2) = g B := by
      rw [case2DiffFactor_apply]; dsimp only [g, N, K, B]; ring
    linarith
  have hdiff :
      case2DiffFactor n k b x - case2DiffFactor n k b (N - K - 2) =
        (x - (N - K - 2)) * (x + (N - K - 2) - (B + K)) := by
    rw [case2DiffFactor_apply, case2DiffFactor_apply]; dsimp only [N, K, B]; ring
  have hx' : N - K - 2 < x := hx
  have hsum : 0 < x + (N - K - 2) - (B + K) := by linarith
  have hstep : 0 < (x - (N - K - 2)) * (x + (N - K - 2) - (B + K)) :=
    mul_pos (sub_pos.mpr hx') hsum
  linarith

/-- Case 2 spectral comparison (`paper.tex:352, 418-431`): for $1 \le k$, $n \ge 3k + 8$, and
$2 < b \le (n - k) / 2$, $\rho(H_b) < \rho(H_0)$. -/
theorem adjSpectralRadius_HbGraph_lt_H0Graph {n k b : ℕ} (hk : 1 ≤ k) (hb : 2 < b)
    (hbn : b ≤ (n - k) / 2) (hn_lb : 3 * k + 8 ≤ n) :
    (HbGraph n k b).adjSpectralRadius < (H0Graph n k).adjSpectralRadius := by
  have hb3 : 3 ≤ b := hb
  have hbn0 : 2 * b + k ≤ n := by omega
  have hn4 : k + 4 ≤ n := by omega
  apply adjSpectralRadius_lt_of_phiHb_pos hk (by omega) hbn0
  intro x hx
  have hr_gt := adjSpectralRadius_H0Graph_gt hk hn4
  have hx_gt : (n : ℝ) - (k : ℝ) - 2 < x := hr_gt.trans_le hx
  have hphiH0 := eval_phiH0_nonneg_of_ge_adjSpectralRadius hk hn4 hx
  have hq := case2DiffFactor_pos_of_gt hk hb3 hbn0 hn_lb hx_gt
  have hb_r : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
  have hpos := mul_pos (by linarith : 0 < (b : ℝ) - 2) hq
  rw [← eval_phiHb_sub_eval_phiH0] at hpos
  linarith

end Case2

end Papers.arxiv_2606_06157
