module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Jaewook J. Suh, Edward Duc Hien
   Nguyen, Bicheng Ying, Shiqian Ma, "Toward a Systematic Understanding and Interactive Search
   of Lyapunov-Style Proofs in Optimization", arXiv:2606.26077,
   https://arxiv.org/abs/2606.26077. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26077.ProximalMonotone
public import Papers.arxiv_2606_26077.Theory

/-!
# New Lyapunov-Style Analyses for Proximal Monotone Inclusion Algorithms

Formalization, verified under standard Lean axioms, of the two new proximal monotone and strongly
monotone inclusion analyses in Sections 5.3 and 5.4 of Yoon, Suh, Nguyen, Ying, and Ma
(`arXiv:2606.26077`), generalized from $\mathbb{R}^d$ to arbitrary complete real inner product
spaces $H$:

1. **PPM** (Section 5.3, Theorem 3): standard proximal point method $x_{k+1} = J_A(x_k)$,
   shifted three-term Lyapunov function $\widetilde{V}_k$, exact one-step difference identity,
   full telescoped PEP certificate (`ppm_full_pep_certificate`), monotonicity, and tight
   $\frac{1}{N+1}\left(\frac{N}{N+1}\right)^N$ last-iterate squared residual rate (`ppm_rate`,
   `ppm_rate_inv`).
2. **Dual-OC-Halpern** (Section 5.4, Theorem 4): novel dual optimal contractive Halpern method on
   the shared Cayley operator `cayleyOp`, anti-diagonal multiplier reciprocity with OC-Halpern
   (`dualOcLambda_eq_ocHalpernLambda`), shifted Lyapunov function vanishing at $N - 1$, exact
   one-step difference identity, full telescoped PEP certificate
   (`dualOcHalpern_full_pep_certificate`), and exact optimal $\Gamma_N^{-2}$ operator and
   contractive fixed-point rates (`dualOcHalpern_rate`, `dualOcHalpernFixedPoint_rate`).

## Main declarations

- PPM: `ppmIter`, `ppmRes`, `ppmS`, `ppmLambdaStep`, `ppmLambdaStar`, `ppmAlpha`, `ppmLyapunov`,
  `ppmLyapunov_zero`, `ppmLyapunov_sub_succ`, `ppmLyapunov_last_eq`, `ppm_full_pep_certificate`,
  `ppmLyapunov_last_ge`, `ppm_rate`, `ppm_rate_inv`.
- Dual-OC-Halpern: `dualOcConstant`, `dualOcLambda`, `dualOcLambda_eq_ocHalpernLambda`,
  `dualOcHalpernIter`, `dualOcHalpernTPrev`, `dualOcHalpernX`, `dualOcHalpernRes`,
  `dualOcLyapunov`, `dualOcLyapunov_last`, `dualOcLyapunov_sub_succ`,
  `dualOcLyapunov_zero_eq`, `dualOcHalpern_full_pep_certificate`, `dualOcHalpern_rate`,
  `dualOcHalpernFixedPointIter`, `dualOcHalpernFixedPointIter_cayleyOp`,
  `dualOcHalpernFixedPoint_rate`.

## Source correspondence

Anchored to `sections/5_new_lyapunov_analyses.tex`:
- `\label{section:ppm}` (`\label{alg:ppm}`, Theorem 3).
- `\label{section:dual-oc-halpern}` (`\label{alg:dual-oc-halpern}`,
  Theorem 4).

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace
open MonotoneOperator

namespace Papers.arxiv_2606_26077

/-! ### Section 5.3: Proximal Point Method (PPM) -/

section Ppm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Proximal point method (PPM) iterate sequence $x_{k+1} = J_A(x_k)$. -/
noncomputable def ppmIter (A : H → Set H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => resolvent A 1 (ppmIter A x₀ k)

/-- Definitional equation for `ppmIter` at index `0`. -/
@[simp, grind =] theorem ppmIter_zero (A : H → Set H) (x₀ : H) : ppmIter A x₀ 0 = x₀ := rfl

/-- Recursive step equation for `ppmIter`. -/
@[simp, grind =] theorem ppmIter_succ (A : H → Set H) (x₀ : H) (k : ℕ) :
    ppmIter A x₀ (k + 1) = resolvent A 1 (ppmIter A x₀ k) := rfl

/-- Selected operator residual $g_k = x_{k-1} - x_k$ of PPM for $k \ge 1$ (and `0` at `k = 0`). -/
noncomputable def ppmRes (A : H → Set H) (x₀ : H) : ℕ → H
  | 0 => 0
  | k + 1 => ppmIter A x₀ k - ppmIter A x₀ (k + 1)

/-- Evaluation of `ppmRes` at successor indices. -/
@[simp, grind =] theorem ppmRes_succ (A : H → Set H) (x₀ : H) (k : ℕ) :
    ppmRes A x₀ (k + 1) = ppmIter A x₀ k - ppmIter A x₀ (k + 1) := rfl

/-- For maximally monotone $A$, `ppmRes A x₀ k ∈ A (ppmIter A x₀ k)` for all $k \ge 1$. -/
theorem ppmRes_mem [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    ppmRes A x₀ k ∈ A (ppmIter A x₀ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa using hA.sub_resolvent_mem zero_lt_one (ppmIter A x₀ m)

/-- Sum-of-squares vector $s_i = \frac{N}{N+1}(x_{i-1} - x_\star) - \frac{2N}{N+1}(x_i - x_\star)
+ (x_{i+1} - x_\star)$ for $i \ge 1$. -/
noncomputable def ppmS (A : H → Set H) (N : ℕ) (x₀ xStar : H) : ℕ → H
  | 0 => 0
  | i + 1 =>
    ((N : ℝ) / (N + 1 : ℝ)) • (ppmIter A x₀ i - xStar) -
      (2 * (N : ℝ) / (N + 1 : ℝ)) • (ppmIter A x₀ (i + 1) - xStar) +
      (ppmIter A x₀ (i + 2) - xStar)

/-- Consecutive monotonicity multiplier $\lambda_{i,i+1}$ for PPM. -/
noncomputable def ppmLambdaStep (N i : ℕ) : ℝ :=
  2 * ((N : ℝ) / (N + 1 : ℝ)) ^ (N - i) * ((i : ℝ) / (N + 1 : ℝ))

/-- Anchor monotonicity multiplier $\lambda_{i,\star}$ for PPM. -/
noncomputable def ppmLambdaStar (N i : ℕ) : ℝ :=
  2 * ((N : ℝ) / (N + 1 : ℝ)) ^ (N - i) * (((N - i : ℕ) : ℝ) / (N + 1 : ℝ) ^ 2)

/-- Sum-of-squares multiplier $\alpha_i$ for PPM. -/
noncomputable def ppmAlpha (N i : ℕ) : ℝ :=
  ((N : ℝ) / (N + 1 : ℝ)) ^ (N - i) * ((i : ℝ) / (N : ℝ))

/-- Shifted Lyapunov function $\widetilde{V}_k$ for PPM with horizon $N$. -/
noncomputable def ppmLyapunov (A : H → Set H) (N : ℕ) (x₀ xStar : H) (k : ℕ) : ℝ :=
  ((N : ℝ) / (N + 1 : ℝ)) ^ (N - k) *
    (((k : ℝ) * ((N : ℝ) - 1) / ((N : ℝ) * (N + 1 : ℝ))) * ‖ppmRes A x₀ (k + 1)‖ ^ 2 +
      (2 * (k : ℝ) / ((N : ℝ) * (N + 1 : ℝ))) *
        ⟪ppmRes A x₀ (k + 1), ppmIter A x₀ k - xStar⟫_ℝ +
      (((N : ℝ) - k) / ((N : ℝ) * (N + 1 : ℝ))) * ‖ppmIter A x₀ k - xStar‖ ^ 2)

/-- Initial value of the PPM Lyapunov function:
$\widetilde{V}_0 = \frac{1}{N+1}\left(\frac{N}{N+1}\right)^N \|x_0 - x_\star\|^2$ for $N \ge 1$.
-/
theorem ppmLyapunov_zero (A : H → Set H) {N : ℕ} (hN : 1 ≤ N) (x₀ xStar : H) :
    ppmLyapunov A N x₀ xStar 0 =
      (1 / (N + 1 : ℝ)) * ((N : ℝ) / (N + 1 : ℝ)) ^ N * ‖x₀ - xStar‖ ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [ppmLyapunov]
  simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, zero_div, mul_zero, sub_zero, zero_add,
    ppmIter_zero]
  field_simp

/-- Exact one-step Lyapunov difference identity for PPM ($k < N$). -/
theorem ppmLyapunov_sub_succ (A : H → Set H) {N : ℕ} (x₀ xStar : H) {k : ℕ} (hk : k < N) :
    ppmLyapunov A N x₀ xStar k - ppmLyapunov A N x₀ xStar (k + 1) =
      ppmLambdaStep N (k + 1) *
          ⟪ppmRes A x₀ (k + 1) - ppmRes A x₀ (k + 2),
            ppmIter A x₀ (k + 1) - ppmIter A x₀ (k + 2)⟫_ℝ +
        ppmLambdaStar N (k + 1) * ⟪ppmRes A x₀ (k + 1), ppmIter A x₀ (k + 1) - xStar⟫_ℝ +
        ppmAlpha N (k + 1) * ‖ppmS A N x₀ xStar (k + 1)‖ ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  set u := ppmIter A x₀ k - xStar
  set g₁ := ppmRes A x₀ (k + 1); set g₂ := ppmRes A x₀ (k + 2)
  have hx1 : ppmIter A x₀ (k + 1) - xStar = u + (-1 : ℝ) • g₁ := by
    have hg : ppmIter A x₀ (k + 1) = ppmIter A x₀ k - g₁ := by simp [g₁]
    rw [hg]; dsimp [u]; module
  have hx2 : ppmIter A x₀ (k + 2) - xStar = u + (-1 : ℝ) • g₁ + (-1 : ℝ) • g₂ := by
    have hg : ppmIter A x₀ (k + 2) = ppmIter A x₀ (k + 1) - g₂ := by simp [g₂]
    rw [hg, show ppmIter A x₀ (k + 1) - g₂ - xStar =
      (ppmIter A x₀ (k + 1) - xStar) - g₂ by abel, hx1]; module
  have hx12 : ppmIter A x₀ (k + 1) - ppmIter A x₀ (k + 2) = g₂ := by simp [g₂]
  have hg12 : g₁ - g₂ = g₁ + (-1 : ℝ) • g₂ := by module
  have hs : ppmS A N x₀ xStar (k + 1) =
      ((N : ℝ) / ((N : ℝ) + 1)) • u +
        (-(2 * (N : ℝ) / ((N : ℝ) + 1))) • (u + (-1 : ℝ) • g₁) +
        (u + (-1 : ℝ) • g₁ + (-1 : ℝ) • g₂) := by
    rw [ppmS, show ppmIter A x₀ k - xStar = u from rfl, hx1, hx2]; module
  have hsub_cast : ((N - (k + 1) : ℕ) : ℝ) = (N : ℝ) - ((k : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega : k + 1 ≤ N), Nat.cast_add, Nat.cast_one]
  dsimp only [ppmLyapunov, ppmLambdaStep, ppmLambdaStar, ppmAlpha]
  rw [show N - k = (N - (k + 1)) + 1 by omega, pow_succ', hsub_cast,
    show (k + 1) + 1 = k + 2 from rfl,
    show ppmRes A x₀ (k + 1) = g₁ from rfl, show ppmRes A x₀ (k + 2) = g₂ from rfl,
    show ppmIter A x₀ k - xStar = u from rfl,
    hx1, hx12, hs, hg12]
  push_cast
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_comm g₁ u, real_inner_comm g₂ u, real_inner_comm g₂ g₁]
  field_simp; ring

/-- Terminal value of the shifted PPM Lyapunov function at step $N \ge 1$:
$\widetilde{V}_N = \|g_{N+1}\|^2 + \frac{2}{N+1}\langle g_{N+1}, x_{N+1} - x_\star\rangle$. -/
theorem ppmLyapunov_last_eq (A : H → Set H) {N : ℕ} (hN : 1 ≤ N) (x₀ xStar : H) :
    ppmLyapunov A N x₀ xStar N =
      ‖ppmRes A x₀ (N + 1)‖ ^ 2 +
        (2 / (N + 1 : ℝ)) * ⟪ppmRes A x₀ (N + 1), ppmIter A x₀ (N + 1) - xStar⟫_ℝ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hV : ppmLyapunov A N x₀ xStar N =
      ((N : ℝ) - 1) / ((N : ℝ) + 1) * ‖ppmRes A x₀ (N + 1)‖ ^ 2 +
        (2 / ((N : ℝ) + 1)) * ⟪ppmRes A x₀ (N + 1), ppmIter A x₀ N - xStar⟫_ℝ := by
    dsimp only [ppmLyapunov]
    rw [Nat.sub_self, pow_zero, one_mul, sub_self, zero_div, zero_mul, add_zero]; field_simp
  have hsplit : ppmIter A x₀ N - xStar =
      ppmRes A x₀ (N + 1) + (ppmIter A x₀ (N + 1) - xStar) := by
    simp [ppmRes_succ]
  rw [hV, hsplit, inner_add_right, real_inner_self_eq_norm_sq]
  field_simp; ring

/-- Exact full PEP identity for PPM at horizon $N \ge 1$, obtained by telescoping the one-step
Lyapunov differences over $0 \le k < N$. -/
theorem ppm_full_pep_certificate (A : H → Set H) {N : ℕ} (hN : 1 ≤ N) (x₀ xStar : H) :
    ‖ppmRes A x₀ (N + 1)‖ ^ 2 -
        (1 / (N + 1 : ℝ)) * ((N : ℝ) / (N + 1 : ℝ)) ^ N * ‖x₀ - xStar‖ ^ 2 =
      -(∑ i ∈ Finset.Ico 1 (N + 1), ppmLambdaStep N i *
          ⟪ppmRes A x₀ i - ppmRes A x₀ (i + 1),
            ppmIter A x₀ i - ppmIter A x₀ (i + 1)⟫_ℝ) -
        (∑ i ∈ Finset.Ico 1 (N + 1), ppmLambdaStar N i *
          ⟪ppmRes A x₀ i, ppmIter A x₀ i - xStar⟫_ℝ) -
        (2 / (N + 1 : ℝ)) * ⟪ppmRes A x₀ (N + 1), ppmIter A x₀ (N + 1) - xStar⟫_ℝ -
        ∑ i ∈ Finset.Ico 1 (N + 1), ppmAlpha N i * ‖ppmS A N x₀ xStar i‖ ^ 2 := by
  have htel : ∀ m : ℕ, m ≤ N →
      ppmLyapunov A N x₀ xStar 0 - ppmLyapunov A N x₀ xStar m =
        ∑ k ∈ Finset.range m,
          (ppmLambdaStep N (k + 1) *
              ⟪ppmRes A x₀ (k + 1) - ppmRes A x₀ (k + 2),
                ppmIter A x₀ (k + 1) - ppmIter A x₀ (k + 2)⟫_ℝ +
            ppmLambdaStar N (k + 1) *
              ⟪ppmRes A x₀ (k + 1), ppmIter A x₀ (k + 1) - xStar⟫_ℝ +
            ppmAlpha N (k + 1) * ‖ppmS A N x₀ xStar (k + 1)‖ ^ 2) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hmN : m < N := by omega
      rw [Finset.sum_range_succ, ← ih hmN.le]
      linarith [ppmLyapunov_sub_succ A x₀ xStar hmN]
  have hN_tel := htel N le_rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hN_tel
  have hIco : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.Ico 1 (N + 1), f i =
      ∑ k ∈ Finset.range N, f (k + 1) := fun f ↦ by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm 1 k]
  rw [hIco, hIco, hIco]
  linarith [hN_tel, ppmLyapunov_zero A hN x₀ xStar, ppmLyapunov_last_eq A hN x₀ xStar]

/-- One-step monotonicity $\widetilde{V}_{k+1} \le \widetilde{V}_k$ for PPM ($k < N$). -/
theorem ppmLyapunov_succ_le [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {N : ℕ} {x₀ xStar : H} (hx : xStar ∈ zeroSet A) {k : ℕ} (hk : k < N) :
    ppmLyapunov A N x₀ xStar (k + 1) ≤ ppmLyapunov A N x₀ xStar k := by
  have hm1 := hA.isSetMonotone (ppmRes_mem hA x₀ (Nat.succ_pos k))
    (ppmRes_mem hA x₀ (Nat.succ_pos (k + 1)))
  have hm2 := hA.isSetMonotone (ppmRes_mem hA x₀ (Nat.succ_pos k)) hx
  rw [real_inner_comm] at hm1 hm2; rw [sub_zero] at hm2
  have h1 : 0 ≤ ppmLambdaStep N (k + 1) := by dsimp [ppmLambdaStep]; positivity
  have h2 : 0 ≤ ppmLambdaStar N (k + 1) := by dsimp [ppmLambdaStar]; positivity
  have h3 : 0 ≤ ppmAlpha N (k + 1) := by dsimp [ppmAlpha]; positivity
  linarith [ppmLyapunov_sub_succ A x₀ xStar hk, mul_nonneg h1 hm1, mul_nonneg h2 hm2,
    mul_nonneg h3 (sq_nonneg ‖ppmS A N x₀ xStar (k + 1)‖)]

/-- Terminal lower bound $\|g_{N+1}\|^2 \le \widetilde{V}_N$ for PPM ($N \ge 1$). -/
theorem ppmLyapunov_last_ge [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {N : ℕ} (hN : 1 ≤ N) {x₀ xStar : H} (hx : xStar ∈ zeroSet A) :
    ‖ppmRes A x₀ (N + 1)‖ ^ 2 ≤ ppmLyapunov A N x₀ xStar N := by
  have hmono : 0 ≤ ⟪ppmRes A x₀ (N + 1), ppmIter A x₀ (N + 1) - xStar⟫_ℝ := by
    have hm := hA.isSetMonotone (ppmRes_mem hA x₀ (Nat.succ_pos N)) hx
    rwa [sub_zero, real_inner_comm] at hm
  have h2 : 0 ≤ (2 / (N + 1 : ℝ)) * ⟪ppmRes A x₀ (N + 1), ppmIter A x₀ (N + 1) - xStar⟫_ℝ :=
    mul_nonneg (by positivity) hmono
  linarith [ppmLyapunov_last_eq A hN x₀ xStar]

/-- Tight last-iterate squared residual rate for PPM:
$\|g_{N+1}\|^2 \le \frac{1}{N+1}\left(\frac{N}{N+1}\right)^N \|x_0 - x_\star\|^2$. -/
theorem ppm_rate [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {N : ℕ} (hN : 1 ≤ N) {x₀ xStar : H} (hx : xStar ∈ zeroSet A) :
    ‖ppmRes A x₀ (N + 1)‖ ^ 2 ≤
      (1 / (N + 1 : ℝ)) * ((N : ℝ) / (N + 1 : ℝ)) ^ N * ‖x₀ - xStar‖ ^ 2 := by
  have hmono : ∀ k : ℕ, k ≤ N → ppmLyapunov A N x₀ xStar k ≤ ppmLyapunov A N x₀ xStar 0 := by
    intro k hk; induction k with | zero => exact le_rfl | succ k ih =>
      exact (ppmLyapunov_succ_le hA hx hk).trans (ih (by omega))
  exact (ppmLyapunov_last_ge hA hN hx).trans
    ((hmono N le_rfl).trans_eq (ppmLyapunov_zero A hN x₀ xStar))

/-- Equivalent rate formulation for PPM:
$\|g_{N+1}\|^2 \le \frac{1}{(1 + 1/N)^N (N + 1)} \|x_0 - x_\star\|^2$. -/
theorem ppm_rate_inv [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {N : ℕ} (hN : 1 ≤ N) {x₀ xStar : H} (hx : xStar ∈ zeroSet A) :
    ‖ppmRes A x₀ (N + 1)‖ ^ 2 ≤
      (1 / ((1 + 1 / (N : ℝ)) ^ N * (N + 1 : ℝ))) * ‖x₀ - xStar‖ ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (1 / (N + 1 : ℝ)) * ((N : ℝ) / (N + 1 : ℝ)) ^ N =
      1 / ((1 + 1 / (N : ℝ)) ^ N * (N + 1 : ℝ)) := by
    rw [show 1 + 1 / (N : ℝ) = ((N : ℝ) + 1) / (N : ℝ) by field_simp, div_pow, div_pow]
    field_simp
  rw [← heq]; exact ppm_rate hA hN hx

end Ppm

/-! ### Section 5.4: Dual Optimal Contractive Halpern (Dual-OC-Halpern) -/

section DualOcHalpern

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Normalization constant $C_N = \frac{\gamma^2(1 + \gamma^{-N})}{(1 + \gamma)^2}$ for
Dual-OC-Halpern ($\gamma = 1 + 2\mu$). -/
noncomputable def dualOcConstant (μ : ℝ) (N : ℕ) : ℝ :=
  let γ : ℝ := 1 + 2 * μ
  γ ^ 2 * (1 + 1 / γ ^ N) / (1 + γ) ^ 2

/-- Definitional unfolding of `dualOcConstant`. -/
theorem dualOcConstant_def (μ : ℝ) (N : ℕ) :
    dualOcConstant μ N =
      (1 + 2 * μ) ^ 2 * (1 + 1 / (1 + 2 * μ) ^ N) / (1 + (1 + 2 * μ)) ^ 2 := rfl

/-- Strong-monotonicity multiplier $\lambda_{j,N}$ for Dual-OC-Halpern. -/
noncomputable def dualOcLambda (μ : ℝ) (N j : ℕ) : ℝ :=
  let γ : ℝ := 1 + 2 * μ
  2 * (1 + 1 / γ ^ N) / (1 + γ) *
    (γ ^ (2 * (N - j)) / (ocPhi μ (N - j) * ocPhi μ (N - j - 1)))

/-- Definitional unfolding of `dualOcLambda`. -/
theorem dualOcLambda_def (μ : ℝ) (N j : ℕ) :
    dualOcLambda μ N j =
      2 * (1 + 1 / (1 + 2 * μ) ^ N) / (1 + (1 + 2 * μ)) *
        ((1 + 2 * μ) ^ (2 * (N - j)) / (ocPhi μ (N - j) * ocPhi μ (N - j - 1))) := rfl

/-- Anti-diagonal multiplier reciprocity between Dual-OC-Halpern and OC-Halpern for
$1 \le k < N$: $\lambda_{k,N} = \frac{4}{\Gamma_N^2 \lambda_{N-k,N-k+1}^{\mathrm{(OC)}}}$. -/
theorem dualOcLambda_eq_ocHalpernLambda {μ : ℝ} (hμ : 0 ≤ μ) {N k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k < N) :
    dualOcLambda μ N k = (4 / (ocGamma μ N) ^ 2) / ocHalpernLambda μ N (N - k) := by
  have hN : 1 ≤ N := hk1.trans hkN.le
  set γ : ℝ := 1 + 2 * μ
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have h1γ : 0 < 1 + γ := by positivity
  have h1γN : 0 < 1 + 1 / γ ^ N := by positivity
  have hΓ : 0 < ocGamma μ N := by linarith [one_le_ocGamma hμ hN]
  have hφ1 : 0 < ocPhi μ (N - k) := by linarith [one_le_ocPhi μ (N - k)]
  have hφ2 : 0 < ocPhi μ (N - k - 1) := by linarith [one_le_ocPhi μ (N - k - 1)]
  rw [dualOcLambda_def, ocHalpernLambda_def, show 1 + 2 * μ = γ from rfl]
  field_simp; ring

/-- Dual optimal contractive Halpern (Dual-OC-Halpern) sequence $y_k$ with horizon $N$ and
$T(y_{-1}) = y_0$. -/
noncomputable def dualOcHalpernIter (A : H → Set H) (μ : ℝ) (N : ℕ) (y₀ : H) : ℕ → H
  | 0 => y₀
  | 1 => y₀ + (1 - 1 / ocPhi μ (N - 1)) • (cayleyOp A μ y₀ - y₀)
  | k + 2 =>
    let yk1 := dualOcHalpernIter A μ N y₀ (k + 1)
    let yk := dualOcHalpernIter A μ N y₀ k
    yk1 + (1 - 1 / ocPhi μ (N - (k + 1) - 1)) • (cayleyOp A μ yk1 - cayleyOp A μ yk)

/-- Previous contractive iterate $T(y_{k-1})$, with $T(y_{-1}) = y_0$. -/
noncomputable def dualOcHalpernTPrev (A : H → Set H) (μ : ℝ) (N : ℕ) (y₀ : H) : ℕ → H
  | 0 => y₀
  | k + 1 => cayleyOp A μ (dualOcHalpernIter A μ N y₀ k)

/-- Definitional equation for `dualOcHalpernIter` at index `0`. -/
@[simp, grind =] theorem dualOcHalpernIter_zero (A : H → Set H) (μ : ℝ) (N : ℕ) (y₀ : H) :
    dualOcHalpernIter A μ N y₀ 0 = y₀ := rfl

/-- Definitional equation for `dualOcHalpernTPrev` at index `0`. -/
@[simp, grind =] theorem dualOcHalpernTPrev_zero (A : H → Set H) (μ : ℝ) (N : ℕ) (y₀ : H) :
    dualOcHalpernTPrev A μ N y₀ 0 = y₀ := rfl

/-- Evaluation of `dualOcHalpernTPrev` at successor indices. -/
@[simp, grind =] theorem dualOcHalpernTPrev_succ (A : H → Set H) (μ : ℝ) (N : ℕ) (y₀ : H)
    (k : ℕ) :
    dualOcHalpernTPrev A μ N y₀ (k + 1) = cayleyOp A μ (dualOcHalpernIter A μ N y₀ k) := rfl

/-- Uniform recursive step equation for `dualOcHalpernIter`. -/
theorem dualOcHalpernIter_succ (A : H → Set H) (μ : ℝ) (N : ℕ) (y₀ : H) (k : ℕ) :
    dualOcHalpernIter A μ N y₀ (k + 1) =
      dualOcHalpernIter A μ N y₀ k + (1 - 1 / ocPhi μ (N - k - 1)) •
        (cayleyOp A μ (dualOcHalpernIter A μ N y₀ k) - dualOcHalpernTPrev A μ N y₀ k) := by
  cases k <;> simp [dualOcHalpernIter, dualOcHalpernTPrev]

/-- Proximal iterate $x_k$ of Dual-OC-Halpern ($x_0 = y_0$, $x_{k+1} = J_A(y_k)$). -/
noncomputable def dualOcHalpernX (A : H → Set H) (μ : ℝ) (N : ℕ) (y₀ : H) : ℕ → H
  | 0 => y₀
  | k + 1 => resolvent A 1 (dualOcHalpernIter A μ N y₀ k)

/-- Recursive formula for `dualOcHalpernX` at successor indices. -/
@[simp, grind =] theorem dualOcHalpernX_succ (A : H → Set H) (μ : ℝ) (N : ℕ) (y₀ : H) (k : ℕ) :
    dualOcHalpernX A μ N y₀ (k + 1) = resolvent A 1 (dualOcHalpernIter A μ N y₀ k) := rfl

/-- Selected operator residual $\tilde{A} x_k = y_{k-1} - x_k$ of Dual-OC-Halpern for $k \ge 1$.
-/
noncomputable def dualOcHalpernRes (A : H → Set H) (μ : ℝ) (N : ℕ) (y₀ : H) : ℕ → H
  | 0 => 0
  | k + 1 => dualOcHalpernIter A μ N y₀ k - dualOcHalpernX A μ N y₀ (k + 1)

/-- Evaluation of `dualOcHalpernRes` at successor indices. -/
@[simp, grind =] theorem dualOcHalpernRes_succ (A : H → Set H) (μ : ℝ) (N : ℕ) (y₀ : H)
    (k : ℕ) :
    dualOcHalpernRes A μ N y₀ (k + 1) =
      dualOcHalpernIter A μ N y₀ k - dualOcHalpernX A μ N y₀ (k + 1) := rfl

/-- For maximally monotone $A$, `dualOcHalpernRes A μ N y₀ k ∈ A (dualOcHalpernX A μ N y₀ k)`
for $k \ge 1$. -/
theorem dualOcHalpernRes_mem [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    (μ : ℝ) (N : ℕ) (y₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    dualOcHalpernRes A μ N y₀ k ∈ A (dualOcHalpernX A μ N y₀ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa using hA.sub_resolvent_mem zero_lt_one (dualOcHalpernIter A μ N y₀ m)

/-- Shifted Lyapunov function $\widetilde{V}_k$ for Dual-OC-Halpern with horizon $N$. -/
noncomputable def dualOcLyapunov (A : H → Set H) (μ : ℝ) (N : ℕ) (y₀ : H) (k : ℕ) : ℝ :=
  dualOcConstant μ N *
    (-(ocPhi μ (N - k) / (ocPhi μ (N - k) - 1)) *
        ‖dualOcHalpernIter A μ N y₀ k - dualOcHalpernIter A μ N y₀ (N - 1)‖ ^ 2 +
      2 * ⟪dualOcHalpernIter A μ N y₀ k - dualOcHalpernIter A μ N y₀ (N - 1),
        dualOcHalpernTPrev A μ N y₀ k - dualOcHalpernTPrev A μ N y₀ N⟫_ℝ -
      ((ocPhi μ (N - k - 1) - 1) / ocPhi μ (N - k - 1)) *
        ‖dualOcHalpernTPrev A μ N y₀ k - dualOcHalpernTPrev A μ N y₀ N‖ ^ 2)

/-- Terminal value of the shifted Dual-OC-Halpern Lyapunov function: $\widetilde{V}_{N-1} = 0$. -/
@[simp, grind =] theorem dualOcLyapunov_last (A : H → Set H) (μ : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (y₀ : H) :
    dualOcLyapunov A μ N y₀ (N - 1) = 0 := by
  dsimp only [dualOcLyapunov]
  rw [show N - (N - 1) - 1 = 0 by omega, ocPhi_zero, sub_self, norm_zero, inner_zero_left]
  ring

private lemma dualOc_pair_eq (A : H → Set H) {μ : ℝ} (hμ : 0 ≤ μ) {N : ℕ} (hN : 1 ≤ N)
    (y₀ : H) (k : ℕ) :
    let γ : ℝ := 1 + 2 * μ
    let u : H := dualOcHalpernIter A μ N y₀ k - dualOcHalpernIter A μ N y₀ (N - 1)
    let w : H := dualOcHalpernTPrev A μ N y₀ (k + 1) - dualOcHalpernTPrev A μ N y₀ N
    dualOcHalpernRes A μ N y₀ (k + 1) - dualOcHalpernRes A μ N y₀ N =
        (γ / (1 + γ)) • u + (-γ / (1 + γ)) • w ∧
      dualOcHalpernX A μ N y₀ (k + 1) - dualOcHalpernX A μ N y₀ N =
        (1 / (1 + γ)) • u + (γ / (1 + γ)) • w := by
  intro γ u w
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have h1γ : 1 + γ ≠ 0 := by positivity
  have hpred : (N - 1 : ℕ) + 1 = N := Nat.sub_add_cancel hN
  have haux : ∀ {t : ℝ}, t ≠ 0 → 1 + t ≠ 0 →
      1 + 1 / t = (1 + t) / t ∧ (t / (1 + t)) * ((1 + t) / t) = 1 ∧
        1 / (1 + t) - (t / (1 + t)) * (1 / t) = 0 ∧ (t / (1 + t)) * (1 + 1 / t) = 1 :=
    fun {t} ht ht1 ↦ ⟨by field_simp; ring, by field_simp, by field_simp; ring, by field_simp; ring⟩
  obtain ⟨h1d, hc12, hc1, hc2⟩ := haux hγ.ne' h1γ
  have hg : ∀ j : ℕ, dualOcHalpernRes A μ N y₀ (j + 1) =
      (γ / (1 + γ)) • (dualOcHalpernIter A μ N y₀ j - dualOcHalpernTPrev A μ N y₀ (j + 1)) := by
    intro j
    rw [dualOcHalpernRes_succ, dualOcHalpernX_succ, dualOcHalpernTPrev_succ, cayleyOp_apply,
      show 1 + 2 * μ = γ from rfl]
    set y := dualOcHalpernIter A μ N y₀ j; set x := resolvent A 1 y
    have hdiff : y - ((1 + 1 / γ) • x - (1 / γ) • y) = ((1 + γ) / γ) • (y - x) := by
      calc _ = (1 + 1 / γ) • (y - x) := by module
        _ = _ := by rw [h1d]
    rw [hdiff, smul_smul, hc12, one_smul]
  have hx : ∀ j : ℕ, dualOcHalpernX A μ N y₀ (j + 1) =
      (1 / (1 + γ)) • dualOcHalpernIter A μ N y₀ j +
        (γ / (1 + γ)) • dualOcHalpernTPrev A μ N y₀ (j + 1) := by
    intro j
    rw [dualOcHalpernX_succ, dualOcHalpernTPrev_succ, cayleyOp_apply,
      show 1 + 2 * μ = γ from rfl]
    set y := dualOcHalpernIter A μ N y₀ j; set x := resolvent A 1 y
    calc x = (1 / (1 + γ) - (γ / (1 + γ)) * (1 / γ)) • y +
          ((γ / (1 + γ)) * (1 + 1 / γ)) • x := by rw [hc1, hc2, zero_smul, zero_add, one_smul]
      _ = _ := by module
  have hgN := (congrArg (dualOcHalpernRes A μ N y₀) hpred.symm).trans (by rw [hg (N - 1), hpred])
  have hxN := (congrArg (dualOcHalpernX A μ N y₀) hpred.symm).trans (by rw [hx (N - 1), hpred])
  rw [hg k, hgN, hx k, hxN]; dsimp only [u, w]; constructor <;> module

/-- Exact one-step Lyapunov difference identity for Dual-OC-Halpern ($0 \le k \le N - 2$). -/
theorem dualOcLyapunov_sub_succ (A : H → Set H) {μ : ℝ} (hμ : 0 ≤ μ) {N : ℕ} (y₀ : H)
    {k : ℕ} (hk : k + 1 < N) :
    dualOcLyapunov A μ N y₀ k - dualOcLyapunov A μ N y₀ (k + 1) =
      dualOcLambda μ N (k + 1) *
        (⟪dualOcHalpernRes A μ N y₀ (k + 1) - dualOcHalpernRes A μ N y₀ N,
            dualOcHalpernX A μ N y₀ (k + 1) - dualOcHalpernX A μ N y₀ N⟫_ℝ -
          μ * ‖dualOcHalpernX A μ N y₀ (k + 1) - dualOcHalpernX A μ N y₀ N‖ ^ 2) := by
  have hN : 1 ≤ N := by omega
  set γ : ℝ := 1 + 2 * μ; have hγ : 0 < γ := by dsimp [γ]; linarith
  have h1γ : 1 + γ ≠ 0 := by positivity
  set m : ℕ := N - k - 2; set φ : ℝ := ocPhi μ m
  have hφ_pos : 0 < φ := by linarith [one_le_ocPhi μ m]
  have hm0 : N - (k + 1) - 1 = m := by omega
  have hm1 : N - k - 1 = m + 1 := by omega
  have hm2 : N - k = m + 2 := by omega
  have hm1' : N - (k + 1) = m + 1 := by omega
  have hφ0 : ocPhi μ m = φ := rfl
  have hφ1 : ocPhi μ (m + 1) = 1 + γ ^ 2 * φ := ocPhi_succ μ m
  have hφ2 : ocPhi μ (m + 2) = 1 + γ ^ 2 * (1 + γ ^ 2 * φ) := by
    rw [ocPhi_succ μ (m + 1), hφ1]
  have hpow : γ ^ (2 * (m + 1)) = (1 + γ ^ 2 * φ) - φ := by rw [← ocPhi_succ_sub μ m, hφ1]
  set u := dualOcHalpernIter A μ N y₀ k - dualOcHalpernIter A μ N y₀ (N - 1)
  set v := dualOcHalpernTPrev A μ N y₀ k - dualOcHalpernTPrev A μ N y₀ N
  set w := dualOcHalpernTPrev A μ N y₀ (k + 1) - dualOcHalpernTPrev A μ N y₀ N
  have hu1 : dualOcHalpernIter A μ N y₀ (k + 1) - dualOcHalpernIter A μ N y₀ (N - 1) =
      u + (-(γ ^ 2 * φ / (1 + γ ^ 2 * φ))) • v + (γ ^ 2 * φ / (1 + γ ^ 2 * φ)) • w := by
    rw [dualOcHalpernIter_succ, ← dualOcHalpernTPrev_succ, hm1, hφ1,
      show 1 - 1 / (1 + γ ^ 2 * φ) = γ ^ 2 * φ / (1 + γ ^ 2 * φ) by field_simp; ring]
    dsimp [u, v, w]; module
  obtain ⟨hg_eq, hx_eq⟩ := dualOc_pair_eq A hμ hN y₀ k
  have hμ_sub : μ = (γ - 1) / 2 := by dsimp [γ]; ring
  rw [show μ * ‖dualOcHalpernX A μ N y₀ (k + 1) - dualOcHalpernX A μ N y₀ N‖ ^ 2 =
      ((γ - 1) / 2) * ‖dualOcHalpernX A μ N y₀ (k + 1) - dualOcHalpernX A μ N y₀ N‖ ^ 2 by
    rw [hμ_sub]]
  dsimp only [dualOcLyapunov, dualOcLambda, dualOcConstant]
  rw [hm0, hm1, hm2, hm1', show 1 + 2 * μ = γ from rfl, hpow, hφ2, hφ1, hφ0,
    show 1 + γ ^ 2 * φ - 1 = γ ^ 2 * φ by ring,
    show 1 + γ ^ 2 * (1 + γ ^ 2 * φ) - 1 = γ ^ 2 * (1 + γ ^ 2 * φ) by ring,
    show dualOcHalpernIter A μ N y₀ k - dualOcHalpernIter A μ N y₀ (N - 1) = u from rfl,
    show dualOcHalpernTPrev A μ N y₀ k - dualOcHalpernTPrev A μ N y₀ N = v from rfl,
    show dualOcHalpernTPrev A μ N y₀ (k + 1) - dualOcHalpernTPrev A μ N y₀ N = w from rfl,
    hu1, hg_eq, hx_eq]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v u, real_inner_comm w u, real_inner_comm w v]
  field_simp; ring

/-- One-step monotonicity $\widetilde{V}_{k+1} \le \widetilde{V}_k$ for Dual-OC-Halpern
($0 \le k \le N - 2$). -/
theorem dualOcLyapunov_succ_le [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {μ : ℝ} (hμ : 0 ≤ μ) (hstrong : IsSetStronglyMonotone μ A) {N : ℕ} (y₀ : H) {k : ℕ}
    (hk : k + 1 < N) :
    dualOcLyapunov A μ N y₀ (k + 1) ≤ dualOcLyapunov A μ N y₀ k := by
  have hN : 1 ≤ N := by omega
  have hm := hstrong (dualOcHalpernRes_mem hA μ N y₀ (Nat.succ_pos k))
    (dualOcHalpernRes_mem hA μ N y₀ hN)
  rw [real_inner_comm] at hm
  have hlam : 0 ≤ dualOcLambda μ N (k + 1) := by
    dsimp only [dualOcLambda]
    have hγ : 0 ≤ 1 + 2 * μ := by linarith
    have h5 : 0 ≤ 1 + 1 / (1 + 2 * μ) ^ N :=
      add_nonneg zero_le_one (div_nonneg zero_le_one (pow_nonneg hγ _))
    have h1 : 0 ≤ ocPhi μ (N - (k + 1)) := by linarith [one_le_ocPhi μ (N - (k + 1))]
    have h2 : 0 ≤ ocPhi μ (N - (k + 1) - 1) := by linarith [one_le_ocPhi μ (N - (k + 1) - 1)]
    exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two h5) (by linarith))
      (div_nonneg (pow_nonneg hγ _) (mul_nonneg h1 h2))
  linarith [dualOcLyapunov_sub_succ A hμ y₀ hk, mul_nonneg hlam (sub_nonneg.mpr hm)]

/-- Nonnegativity $0 \le \widetilde{V}_k$ of the Dual-OC-Halpern Lyapunov function for $k < N$. -/
theorem dualOcLyapunov_nonneg [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {μ : ℝ} (hμ : 0 ≤ μ) (hstrong : IsSetStronglyMonotone μ A) {N : ℕ} (y₀ : H) {k : ℕ}
    (hk : k < N) :
    0 ≤ dualOcLyapunov A μ N y₀ k := by
  have hN : 1 ≤ N := by omega
  obtain ⟨m, _⟩ := Nat.exists_eq_add_of_le (show k ≤ N - 1 by omega)
  induction m generalizing k with
  | zero => rw [show k = N - 1 by omega, dualOcLyapunov_last A μ hN]
  | succ m ih =>
    have hlt : k + 1 < N := by omega
    exact (ih hlt (by omega)).trans (dualOcLyapunov_succ_le hA hμ hstrong y₀ hlt)

/-- Simplified expression for $-\widetilde{V}_0$ of Dual-OC-Halpern at horizon $N \ge 1$. -/
theorem dualOcLyapunov_zero_eq (A : H → Set H) {μ : ℝ} (hμ : 0 ≤ μ) {N : ℕ} (hN : 1 ≤ N)
    (y₀ : H) :
    let γ : ℝ := 1 + 2 * μ;
    let Γ : ℝ := ocGamma μ N;
    -dualOcLyapunov A μ N y₀ 0 =
      (1 + 1 / γ ^ N) * ‖dualOcHalpernRes A μ N y₀ N‖ ^ 2 -
        (2 / (Γ * γ ^ N)) * ⟪dualOcHalpernRes A μ N y₀ N, y₀ - dualOcHalpernX A μ N y₀ N⟫_ℝ -
        (2 * μ / (Γ * γ ^ N)) * ‖y₀ - dualOcHalpernX A μ N y₀ N‖ ^ 2 := by
  intro γ Γ
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have h1γ : 1 + γ ≠ 0 := by positivity
  have hΓ : 0 < Γ := by linarith [one_le_ocGamma hμ hN]
  have hpred : (N - 1 : ℕ) + 1 = N := Nat.sub_add_cancel hN
  set u := y₀ - dualOcHalpernX A μ N y₀ N; set g := dualOcHalpernRes A μ N y₀ N
  have hgN : g = dualOcHalpernIter A μ N y₀ (N - 1) - dualOcHalpernX A μ N y₀ N := by
    dsimp [g]; rw [congrArg (dualOcHalpernRes A μ N y₀) hpred.symm, dualOcHalpernRes_succ,
      congrArg (dualOcHalpernX A μ N y₀) hpred.symm, hpred]
  have hy0 : dualOcHalpernIter A μ N y₀ 0 - dualOcHalpernIter A μ N y₀ (N - 1) =
      u + (-1 : ℝ) • g := by rw [dualOcHalpernIter_zero, hgN]; dsimp [u]; module
  have hT0 : dualOcHalpernTPrev A μ N y₀ 0 - dualOcHalpernTPrev A μ N y₀ N = u + (1 / γ) • g := by
    have hTN : dualOcHalpernTPrev A μ N y₀ N = dualOcHalpernX A μ N y₀ N - (1 / γ) • g := by
      rw [congrArg (dualOcHalpernTPrev A μ N y₀) hpred.symm, dualOcHalpernTPrev_succ,
        cayleyOp_apply, ← dualOcHalpernX_succ, ← congrArg (dualOcHalpernX A μ N y₀) hpred.symm,
        hgN]
      module
    rw [dualOcHalpernTPrev_zero, hTN]; dsimp [u]; module
  have hphi_eq : ocPhi μ (N - 1) = (1 + γ ^ N) * Γ / (1 + γ) := by
    have hp := mul_ocPhi_pred_eq μ hN; field_simp; linarith [hp]
  have hphiN : ocPhi μ N = 1 + γ ^ 2 * ocPhi μ (N - 1) := by
    rw [congrArg (ocPhi μ) hpred.symm, ocPhi_succ]
  have h2μ : 2 * μ = γ - 1 := by dsimp [γ]; ring
  rw [show (2 * μ / (Γ * γ ^ N)) * ‖u‖ ^ 2 = ((γ - 1) / (Γ * γ ^ N)) * ‖u‖ ^ 2 by rw [h2μ]]
  dsimp only [dualOcLyapunov, dualOcConstant]
  rw [Nat.sub_zero, hy0, hT0, hphiN, hphi_eq, show 1 + 2 * μ = γ from rfl]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm g u]
  have hnz1 : 1 + γ ^ N ≠ 0 := by positivity
  have hnz2 : 1 + γ ^ 2 * ((1 + γ ^ N) * Γ / (1 + γ)) - 1 ≠ 0 := by
    rw [add_sub_cancel_left]; positivity
  field_simp; ring

/-- Exact full PEP identity for Dual-OC-Halpern at horizon $N \ge 1$, obtained by telescoping
the shifted Lyapunov differences from $0$ to $N - 1$. -/
theorem dualOcHalpern_full_pep_certificate (A : H → Set H) {μ : ℝ} (hμ : 0 ≤ μ)
    {N : ℕ} (hN : 1 ≤ N) (y₀ xStar : H) :
    ‖dualOcHalpernRes A μ N y₀ N‖ ^ 2 -
        (1 / (ocGamma μ N) ^ 2) * ‖y₀ - xStar‖ ^ 2 =
      -(∑ k ∈ Finset.Ico 1 N, dualOcLambda μ N k *
          (⟪dualOcHalpernRes A μ N y₀ k - dualOcHalpernRes A μ N y₀ N,
              dualOcHalpernX A μ N y₀ k - dualOcHalpernX A μ N y₀ N⟫_ℝ -
            μ * ‖dualOcHalpernX A μ N y₀ k - dualOcHalpernX A μ N y₀ N‖ ^ 2)) -
        (2 / ocGamma μ N) *
          (⟪dualOcHalpernRes A μ N y₀ N, dualOcHalpernX A μ N y₀ N - xStar⟫_ℝ -
            μ * ‖dualOcHalpernX A μ N y₀ N - xStar‖ ^ 2) -
        (((1 + 2 * μ) ^ N)⁻¹ / (ocGamma μ N) ^ 2) *
          ‖ocGamma μ N • dualOcHalpernRes A μ N y₀ N +
            (dualOcHalpernX A μ N y₀ N - y₀) -
            (1 + 2 * μ) ^ N • (dualOcHalpernX A μ N y₀ N - xStar)‖ ^ 2 := by
  set γ : ℝ := 1 + 2 * μ; set Γ : ℝ := ocGamma μ N
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hΓ : 0 < Γ := by linarith [one_le_ocGamma hμ hN]
  have htel : ∀ m : ℕ, m ≤ N - 1 →
      dualOcLyapunov A μ N y₀ 0 - dualOcLyapunov A μ N y₀ m =
        ∑ j ∈ Finset.range m, dualOcLambda μ N (j + 1) *
          (⟪dualOcHalpernRes A μ N y₀ (j + 1) - dualOcHalpernRes A μ N y₀ N,
              dualOcHalpernX A μ N y₀ (j + 1) - dualOcHalpernX A μ N y₀ N⟫_ℝ -
            μ * ‖dualOcHalpernX A μ N y₀ (j + 1) - dualOcHalpernX A μ N y₀ N‖ ^ 2) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hmN : m + 1 < N := by omega
      rw [Finset.sum_range_succ, ← ih (by omega)]
      linarith [dualOcLyapunov_sub_succ A hμ y₀ hmN]
  have hV0_sum : -dualOcLyapunov A μ N y₀ 0 =
      -(∑ k ∈ Finset.Ico 1 N, dualOcLambda μ N k *
          (⟪dualOcHalpernRes A μ N y₀ k - dualOcHalpernRes A μ N y₀ N,
              dualOcHalpernX A μ N y₀ k - dualOcHalpernX A μ N y₀ N⟫_ℝ -
            μ * ‖dualOcHalpernX A μ N y₀ k - dualOcHalpernX A μ N y₀ N‖ ^ 2)) := by
    have h := htel (N - 1) le_rfl
    rw [dualOcLyapunov_last A μ hN y₀, sub_zero] at h
    rw [h, Finset.sum_Ico_eq_sum_range]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.add_comm 1 j]
  have hid := oc_terminal_identity N hN hμ (dualOcHalpernRes A μ N y₀ N)
    (y₀ - dualOcHalpernX A μ N y₀ N) (dualOcHalpernX A μ N y₀ N - xStar)
  dsimp only at hid
  rw [show (y₀ - dualOcHalpernX A μ N y₀ N) + (dualOcHalpernX A μ N y₀ N - xStar) =
      y₀ - xStar by abel, ← dualOcLyapunov_zero_eq A hμ hN y₀, hV0_sum] at hid
  have hvec : Γ • dualOcHalpernRes A μ N y₀ N +
      (-1 : ℝ) • (y₀ - dualOcHalpernX A μ N y₀ N) +
      (-γ ^ N) • (dualOcHalpernX A μ N y₀ N - xStar) =
      Γ • dualOcHalpernRes A μ N y₀ N + (dualOcHalpernX A μ N y₀ N - y₀) -
        γ ^ N • (dualOcHalpernX A μ N y₀ N - xStar) := by module
  have hcoef : 1 / (γ ^ N * Γ ^ 2) = (γ ^ N)⁻¹ / Γ ^ 2 := by field_simp
  rw [hvec, hcoef] at hid
  exact hid

/-- Tight last-iterate squared residual rate for Dual-OC-Halpern under $\mu$-strong monotonicity
($\mu \ge 0$):
$\|\tilde{A} x_N\|^2 \le \frac{1}{\Gamma_N^2}\|y_0 - x_\star\|^2$. -/
theorem dualOcHalpern_rate [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {μ : ℝ} (hμ : 0 ≤ μ) (hstrong : IsSetStronglyMonotone μ A)
    {N : ℕ} (hN : 1 ≤ N) {y₀ xStar : H} (hx : xStar ∈ zeroSet A) :
    ‖dualOcHalpernRes A μ N y₀ N‖ ^ 2 ≤ (1 / (ocGamma μ N) ^ 2) * ‖y₀ - xStar‖ ^ 2 := by
  set γ : ℝ := 1 + 2 * μ; set Γ : ℝ := ocGamma μ N
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hΓ : 0 < Γ := by linarith [one_le_ocGamma hμ hN]
  have hid := oc_terminal_identity N hN hμ (dualOcHalpernRes A μ N y₀ N)
    (y₀ - dualOcHalpernX A μ N y₀ N) (dualOcHalpernX A μ N y₀ N - xStar)
  dsimp only at hid
  rw [show (y₀ - dualOcHalpernX A μ N y₀ N) + (dualOcHalpernX A μ N y₀ N - xStar) =
      y₀ - xStar by abel, ← dualOcLyapunov_zero_eq A hμ hN y₀] at hid
  have hV0 := dualOcLyapunov_nonneg hA hμ hstrong y₀ hN
  have hm : 0 ≤ ⟪dualOcHalpernRes A μ N y₀ N, dualOcHalpernX A μ N y₀ N - xStar⟫_ℝ -
      μ * ‖dualOcHalpernX A μ N y₀ N - xStar‖ ^ 2 := by
    have hst := hstrong (dualOcHalpernRes_mem hA μ N y₀ hN) hx
    rw [sub_zero, real_inner_comm] at hst; linarith
  have hgam : 0 ≤ 2 / Γ := by positivity
  have hsq : 0 ≤ (1 / (γ ^ N * Γ ^ 2)) *
      ‖Γ • dualOcHalpernRes A μ N y₀ N + (-1 : ℝ) • (y₀ - dualOcHalpernX A μ N y₀ N) +
        (-γ ^ N) • (dualOcHalpernX A μ N y₀ N - xStar)‖ ^ 2 := by positivity
  linarith [mul_nonneg hgam hm]

/-- Contractive fixed-point form of Dual-OC-Halpern for a single-valued operator $T$. -/
noncomputable def dualOcHalpernFixedPointIter (T : H → H) (μ : ℝ) (N : ℕ) (y₀ : H) : ℕ → H
  | 0 => y₀
  | 1 => y₀ + (1 - 1 / ocPhi μ (N - 1)) • (T y₀ - y₀)
  | k + 2 =>
    let yk1 := dualOcHalpernFixedPointIter T μ N y₀ (k + 1)
    let yk := dualOcHalpernFixedPointIter T μ N y₀ k
    yk1 + (1 - 1 / ocPhi μ (N - (k + 1) - 1)) • (T yk1 - T yk)

/-- Definitional equation for `dualOcHalpernFixedPointIter` at index `0`. -/
@[simp, grind =] theorem dualOcHalpernFixedPointIter_zero (T : H → H) (μ : ℝ) (N : ℕ) (y₀ : H) :
    dualOcHalpernFixedPointIter T μ N y₀ 0 = y₀ := rfl

/-- Definitional equation for `dualOcHalpernFixedPointIter` at index `1`. -/
@[simp, grind =] theorem dualOcHalpernFixedPointIter_one (T : H → H) (μ : ℝ) (N : ℕ) (y₀ : H) :
    dualOcHalpernFixedPointIter T μ N y₀ 1 =
      y₀ + (1 - 1 / ocPhi μ (N - 1)) • (T y₀ - y₀) := rfl

/-- Recursive step equation for `dualOcHalpernFixedPointIter` at index `k + 2`. -/
@[simp, grind =] theorem dualOcHalpernFixedPointIter_add_two (T : H → H) (μ : ℝ) (N : ℕ)
    (y₀ : H) (k : ℕ) :
    dualOcHalpernFixedPointIter T μ N y₀ (k + 2) =
      dualOcHalpernFixedPointIter T μ N y₀ (k + 1) +
        (1 - 1 / ocPhi μ (N - (k + 1) - 1)) •
          (T (dualOcHalpernFixedPointIter T μ N y₀ (k + 1)) -
            T (dualOcHalpernFixedPointIter T μ N y₀ k)) := rfl

/-- For `T = cayleyOp A μ`, `dualOcHalpernFixedPointIter` coincides with `dualOcHalpernIter`. -/
theorem dualOcHalpernFixedPointIter_cayleyOp (A : H → Set H) (μ : ℝ) (N : ℕ) (y₀ : H) (k : ℕ) :
    dualOcHalpernFixedPointIter (cayleyOp A μ) μ N y₀ k = dualOcHalpernIter A μ N y₀ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · rfl
    · rfl
    · simp only [dualOcHalpernFixedPointIter_add_two, dualOcHalpernIter]
      rw [ih (k + 1) (by omega), ih k (by omega)]

/-- Tight last-iterate fixed-point residual rate for Dual-OC-Halpern on any
$(1 + 2\mu)^{-1}$-Lipschitz operator $T : H \to H$ ($\mu \ge 0$) with a fixed point $y_\star$:
$\|y_{N-1} - T(y_{N-1})\|^2 \le \left(\frac{1 + (1 + 2\mu)^{-1}}{\Gamma_N}\right)^2
\|y_0 - y_\star\|^2$. -/
theorem dualOcHalpernFixedPoint_rate [CompleteSpace H] {μ : ℝ} (hμ : 0 ≤ μ)
    {T : H → H} (hT : ∀ x y : H, ‖T x - T y‖ ≤ (1 / (1 + 2 * μ)) * ‖x - y‖)
    {N : ℕ} (hN : 1 ≤ N) {y₀ yStar : H} (hy : Function.IsFixedPt T yStar) :
    ‖dualOcHalpernFixedPointIter T μ N y₀ (N - 1) -
        T (dualOcHalpernFixedPointIter T μ N y₀ (N - 1))‖ ^ 2 ≤
      ((1 + 1 / (1 + 2 * μ)) / ocGamma μ N) ^ 2 * ‖y₀ - yStar‖ ^ 2 := by
  let A := cayleyInverseOp T μ
  obtain ⟨hmax, hstrong, _, hTcay, hfix⟩ := isMaximalMonotone_cayleyInverseOp hμ hT
  have hpred : (N - 1 : ℕ) + 1 = N := Nat.sub_add_cancel hN
  have hresN : dualOcHalpernFixedPointIter T μ N y₀ (N - 1) -
      T (dualOcHalpernFixedPointIter T μ N y₀ (N - 1)) =
      (1 + 1 / (1 + 2 * μ)) • dualOcHalpernRes A μ N y₀ N := by
    have hT0 : dualOcHalpernFixedPointIter T μ N y₀ (N - 1) -
        T (dualOcHalpernFixedPointIter T μ N y₀ (N - 1)) =
        dualOcHalpernFixedPointIter (cayleyOp A μ) μ N y₀ (N - 1) -
          cayleyOp A μ (dualOcHalpernFixedPointIter (cayleyOp A μ) μ N y₀ (N - 1)) := by
      rw [hTcay]
    rw [hT0, dualOcHalpernFixedPointIter_cayleyOp, sub_cayleyOp_eq, proxResidual_apply,
      ← dualOcHalpernX_succ, ← dualOcHalpernRes_succ, hpred]
  have hc_nn : 0 ≤ 1 + 1 / (1 + 2 * μ) := by
    have : 0 < 1 + 2 * μ := by linarith
    positivity
  have hnorm : ‖dualOcHalpernFixedPointIter T μ N y₀ (N - 1) -
      T (dualOcHalpernFixedPointIter T μ N y₀ (N - 1))‖ ^ 2 =
      (1 + 1 / (1 + 2 * μ)) ^ 2 * ‖dualOcHalpernRes A μ N y₀ N‖ ^ 2 := by
    rw [hresN, norm_smul, Real.norm_of_nonneg hc_nn, mul_pow]
  have hrate := dualOcHalpern_rate hmax hμ hstrong hN ((hfix yStar).mp hy) (y₀ := y₀)
  calc ‖dualOcHalpernFixedPointIter T μ N y₀ (N - 1) -
          T (dualOcHalpernFixedPointIter T μ N y₀ (N - 1))‖ ^ 2
      = (1 + 1 / (1 + 2 * μ)) ^ 2 * ‖dualOcHalpernRes A μ N y₀ N‖ ^ 2 := hnorm
    _ ≤ (1 + 1 / (1 + 2 * μ)) ^ 2 * ((1 / (ocGamma μ N) ^ 2) * ‖y₀ - yStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hrate (sq_nonneg _)
    _ = ((1 + 1 / (1 + 2 * μ)) / ocGamma μ N) ^ 2 * ‖y₀ - yStar‖ ^ 2 := by ring

end DualOcHalpern

end Papers.arxiv_2606_26077
