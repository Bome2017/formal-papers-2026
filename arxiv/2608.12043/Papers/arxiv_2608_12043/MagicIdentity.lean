module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "Direct Acceleration of Stochastic Root-Finding Without Variance
Reduction and Regularization", arXiv:2608.12043, https://arxiv.org/abs/2608.12043. Original paper
copyright (c) 2026 TaeHo Yoon and Nicolas Loizou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_12043.Algebraic

import Mathlib.Tactic

/-!
# Dual-OHM Magic Identity and Primal OHM Comparison (`arXiv:2608.12043`)

Exact algebraic telescoping identities for sequence-driven Dual-OHM and primal OHM trajectories
from Section 4.1 and Appendix A of Yoon and Loizou (`arXiv:2608.12043`):

- **Lemma 4.2** (`lemma:stochastic-Dual-OHM-magic-identity`): exact Dual-OHM magic identity
  (`Papers.arxiv_2608_12043.dualOHMSeq_magic_identity`), exact sum of weights
  $\sum_{j=1}^{N-1} \lambda_{N, j} = \alpha (N - 1) / 2$
  (`Papers.arxiv_2608_12043.sum_dualOHMLambda_eq`), and resulting last-iterate residual bounds
  (`Papers.arxiv_2608_12043.norm_sq_le_of_magic_identity_bound`,
  `Papers.arxiv_2608_12043.norm_sq_le_of_magic_identity_nonneg`).
- **Section 4.1.1** (`section:intuitive-explanation`): primal OHM comparison sequence
  `Papers.arxiv_2608_12043.ohmSeq`, weights
  $\nu_{j+1, j} = \alpha j (j + 1) / (2 N)$ (`Papers.arxiv_2608_12043.ohmNu`), weight sum
  $\sum_{j=1}^{N-1} \nu_{j+1, j} = \alpha (N - 1)(N + 1) / 6$
  (`Papers.arxiv_2608_12043.sum_ohmNu_eq`), and primal OHM identity
  (`Papers.arxiv_2608_12043.ohmSeq_magic_identity`).

## Main declarations

- `Papers.arxiv_2608_12043.dualOHMLambda`, `Papers.arxiv_2608_12043.dualOHMLambda_def`,
  `Papers.arxiv_2608_12043.dualOHMLambda_nonneg`,
  `Papers.arxiv_2608_12043.sum_dualOHMLambda_eq`
- `Papers.arxiv_2608_12043.dualOHMQ`, `Papers.arxiv_2608_12043.dualOHMQ_def`,
  `Papers.arxiv_2608_12043.dualOHMSeq_magic_identity`,
  `Papers.arxiv_2608_12043.norm_sq_le_of_magic_identity_bound`,
  `Papers.arxiv_2608_12043.norm_sq_le_of_magic_identity_nonneg`
- `Papers.arxiv_2608_12043.ohmSeq`, `Papers.arxiv_2608_12043.ohmSeq_zero`,
  `Papers.arxiv_2608_12043.ohmSeq_succ`, `Papers.arxiv_2608_12043.ohmNu`,
  `Papers.arxiv_2608_12043.ohmNu_def`, `Papers.arxiv_2608_12043.sum_ohmNu_eq`,
  `Papers.arxiv_2608_12043.ohmSeq_magic_identity`

## Source correspondence

- Lemma 4.2 (`lemma:stochastic-Dual-OHM-magic-identity`, `arxiv.tex`, lines 368–378 & 663–822):
  `Papers.arxiv_2608_12043.dualOHMSeq_magic_identity`,
  `Papers.arxiv_2608_12043.sum_dualOHMLambda_eq`.
- Equation `eqn:deterministic-case-final-bound` (`arxiv.tex`, lines 382–388):
  `Papers.arxiv_2608_12043.norm_sq_le_of_magic_identity_nonneg`.
- Section 4.1.1 (`section:intuitive-explanation`, `arxiv.tex`, lines 422–428):
  `Papers.arxiv_2608_12043.ohmSeq`, `Papers.arxiv_2608_12043.ohmNu`,
  `Papers.arxiv_2608_12043.sum_ohmNu_eq`, `Papers.arxiv_2608_12043.ohmSeq_magic_identity`.
-/

@[expose] public section

namespace Papers.arxiv_2608_12043

open Finset
open scoped InnerProductSpace BigOperators

/-! ### Dual-OHM Magic Identity (Lemma 4.2) -/

section MagicIdentity

/-- Weights $\lambda_{N, j} = \frac{N \alpha}{2 (N - j)(N - j + 1)}$ appearing in Lemma 4.2. -/
noncomputable def dualOHMLambda (N j : ℕ) (α : ℝ) : ℝ :=
  (N : ℝ) * α / (2 * ((N : ℝ) - (j : ℝ)) * ((N : ℝ) - (j : ℝ) + 1))

/-- Definitional expansion of `dualOHMLambda`. -/
theorem dualOHMLambda_def (N j : ℕ) (α : ℝ) :
    dualOHMLambda N j α = (N : ℝ) * α / (2 * ((N : ℝ) - (j : ℝ)) * ((N : ℝ) - (j : ℝ) + 1)) :=
  rfl

/-- Nonnegativity of $\lambda_{N, j}$ for $1 \le j < N$ and $\alpha \ge 0$. -/
theorem dualOHMLambda_nonneg {N j : ℕ} (hjN : j < N) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ dualOHMLambda N j α := by
  rw [dualOHMLambda_def]
  have h1 : (0 : ℝ) ≤ (N : ℝ) - (j : ℝ) := by
    have : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hjN.le
    linarith
  have h2 : (0 : ℝ) ≤ (N : ℝ) - (j : ℝ) + 1 := by linarith
  positivity

/-- Exact sum of Dual-OHM weights (`arxiv.tex`, line 412 & 422):
$\sum_{j=1}^{N-1} \lambda_{N, j} = \frac{\alpha (N - 1)}{2}$ for $N \ge 1$. -/
theorem sum_dualOHMLambda_eq {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    ∑ j ∈ Finset.Icc 1 (N - 1), dualOHMLambda N j α = α * ((N : ℝ) - 1) / 2 := by
  have hreindex :
      ∑ j ∈ Finset.Icc 1 (N - 1), dualOHMLambda N j α =
        ((N : ℝ) * α / 2) *
          ∑ t ∈ Finset.Ico 0 (N - 1), 1 / (((N : ℝ) - (t : ℝ) - 1) * ((N : ℝ) - (t : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_Ico]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro t ht
      rw [Finset.mem_Ico] at ht
      exact ⟨t + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [dualOHMLambda_def]
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      have hNj : (N : ℝ) - (j : ℝ) ≠ 0 := by
        have : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
      have hNj1 : (N : ℝ) - (j : ℝ) + 1 ≠ 0 := by
        have : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
      rw [hcast]
      have heq1 : (N : ℝ) - ((j : ℝ) - 1) - 1 = (N : ℝ) - (j : ℝ) := by ring
      have heq2 : (N : ℝ) - ((j : ℝ) - 1) = (N : ℝ) - (j : ℝ) + 1 := by ring
      rw [heq1, heq2]
      field_simp [hNj, hNj1]
  rw [hreindex, sum_inv_sub_mul_sub_eq (Nat.zero_le _) (by omega : N - 1 < N)]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcastN : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  rw [hcastN, Nat.cast_zero, sub_zero]
  have h1 : (N : ℝ) - ((N : ℝ) - 1) = 1 := by ring
  rw [h1]
  field_simp [hN0]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cocoercivity quadratic form
$\mathcal{Q}_\alpha(x, y; F_x, F_y) = \langle x - y, F_x - F_y \rangle
  - \frac{\alpha}{2} \|F_x - F_y\|^2$
appearing in Lemma 4.2 (`arxiv.tex`, line 376). -/
noncomputable def dualOHMQ (α : ℝ) (x y Fx Fy : E) : ℝ :=
  ⟪x - y, Fx - Fy⟫_ℝ - (α / 2) * ‖Fx - Fy‖ ^ 2

/-- Definitional expansion of `dualOHMQ`. -/
theorem dualOHMQ_def (α : ℝ) (x y Fx Fy : E) :
    dualOHMQ α x y Fx Fy = ⟪x - y, Fx - Fy⟫_ℝ - (α / 2) * ‖Fx - Fy‖ ^ 2 :=
  rfl

/-- Purely algebraic single-step potential identity in the proof of Lemma 4.2
(`arxiv.tex`, lines 734–752). -/
private lemma potential_step_identity {m : ℝ} (hm : m ≠ 0) (hm1 : m - 1 ≠ 0)
    (w_k d_k p_k : E) :
    let w_next : E := ((m - 1) / m) • w_k - (2 / m) • d_k
    let p_next : E := p_k - w_next - (2 : ℝ) • d_k
    (-(m - 1) / m * ‖w_k‖ ^ 2 + (2 / m) * ⟪w_k, p_k⟫_ℝ) -
      (-(m - 2) / (m - 1) * ‖w_next‖ ^ 2 + (2 / (m - 1)) * ⟪w_next, p_next⟫_ℝ) =
      (4 / (m * (m - 1))) * (⟪p_k, d_k⟫_ℝ - ‖d_k‖ ^ 2) := by
  intro w_next p_next
  have hw_sq : ‖w_next‖ ^ 2 =
      ((m - 1) / m) ^ 2 * ‖w_k‖ ^ 2 - 2 * ((m - 1) / m) * (2 / m) * ⟪w_k, d_k⟫_ℝ +
        (2 / m) ^ 2 * ‖d_k‖ ^ 2 := by
    dsimp only [w_next]
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have hw_p : ⟪w_next, p_next⟫_ℝ =
      ⟪w_next, p_k⟫_ℝ - ‖w_next‖ ^ 2 - 2 * ⟪w_next, d_k⟫_ℝ := by
    dsimp only [p_next]
    rw [inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
  have hw_pk : ⟪w_next, p_k⟫_ℝ = ((m - 1) / m) * ⟪w_k, p_k⟫_ℝ - (2 / m) * ⟪d_k, p_k⟫_ℝ := by
    dsimp only [w_next]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have hw_dk : ⟪w_next, d_k⟫_ℝ = ((m - 1) / m) * ⟪w_k, d_k⟫_ℝ - (2 / m) * ‖d_k‖ ^ 2 := by
    dsimp only [w_next]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hw_p, hw_pk, hw_dk, hw_sq, real_inner_comm d_k p_k]
  field_simp [hm, hm1]
  ring

/-- **Dual-OHM magic identity** (Lemma 4.2, `lemma:stochastic-Dual-OHM-magic-identity`,
`arxiv.tex`, lines 368–378 & 663–822): for any horizon $N \ge 1$, step-size $\alpha \in \mathbb{R}$,
operator sequence $\widehat{F}_k : E \to E$, terminal evaluation $F_{\mathrm{term}} : E \to E$,
and initial point $x_0 \in E$, with $T_k(x) = x - \alpha \widehat{F}_k(x)$ and
$x_k = \mathrm{dualOHMSeq}(N, T, x_0, k)$,
$$\frac{(N - 1) \alpha^2}{4} \|F_{\mathrm{term}}(x_{N-1})\|^2
  + \frac{\alpha}{2} \langle F_{\mathrm{term}}(x_{N-1}), x_{N-1} - x_0 \rangle
  + \sum_{j=1}^{N-1} \lambda_{N, j} \,
      \mathcal{Q}_\alpha(x_{j-1}, x_{N-1}; \widehat{F}_{j-1}(x_{j-1}), F_{\mathrm{term}}(x_{N-1}))
  = 0.$$ -/
theorem dualOHMSeq_magic_identity {N : ℕ} (hN : 1 ≤ N) (α : ℝ)
    (Fhat : ℕ → E → E) (Fterm : E → E) (x₀ : E) :
    let T : ℕ → E → E := fun k x ↦ x - α • Fhat k x
    let x : ℕ → E := dualOHMSeq N T x₀
    ((N : ℝ) - 1) * α ^ 2 / 4 * ‖Fterm (x (N - 1))‖ ^ 2 +
      (α / 2) * ⟪Fterm (x (N - 1)), x (N - 1) - x₀⟫_ℝ +
      ∑ j ∈ Finset.Icc 1 (N - 1),
        dualOHMLambda N j α *
          dualOHMQ α (x (j - 1)) (x (N - 1))
            (Fhat (j - 1) (x (j - 1))) (Fterm (x (N - 1))) = 0 := by
  intro T x
  rcases eq_or_lt_of_le hN with rfl | hN2
  · simp [x]
  · let g : ℕ → E := fun k ↦ (α / 2) • Fhat k (x k)
    let gN : E := (α / 2) • Fterm (x (N - 1))
    let z : ℕ → E := fun k ↦
      match k with
      | 0 => 0
      | m + 1 => T m (x m) - x (m + 1)
    have hT_eq : ∀ k : ℕ, T k (x k) = x k - (2 : ℝ) • g k := fun k ↦ by
      dsimp only [T, g]
      rw [smul_smul, show (2 : ℝ) * (α / 2) = α by ring]
    have hz_rec : ∀ k : ℕ, k + 1 < N →
        z (k + 1) = (((N : ℝ) - (k : ℝ) - 1) / ((N : ℝ) - (k : ℝ))) • z k -
          (2 / ((N : ℝ) - (k : ℝ))) • g k := fun k hk ↦ by
      have hNk : (N : ℝ) - (k : ℝ) ≠ 0 := by
        have : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
      have h1a : 1 - ((N : ℝ) - (k : ℝ) - 1) / ((N : ℝ) - (k : ℝ)) = 1 / ((N : ℝ) - (k : ℝ)) := by
        field_simp [hNk]
        ring
      cases k with
      | zero =>
        change T 0 (x 0) - x 1 =
          (((N : ℝ) - (0 : ℕ) - 1) / ((N : ℝ) - (0 : ℕ))) • (0 : E) -
            (2 / ((N : ℝ) - (0 : ℕ))) • g 0
        rw [smul_zero, zero_sub]
        have hx1 : x 1 = x₀ + (((N : ℝ) - 1) / (N : ℝ)) • (T 0 x₀ - x₀) := dualOHMSeq_one N T x₀
        have hx0 : x 0 = x₀ := dualOHMSeq_zero N T x₀
        have hT0 : T 0 x₀ - x₀ = -((2 : ℝ) • g 0) := by
          have := hT_eq 0
          rw [hx0] at this
          rw [this]
          abel
        rw [hx1, hx0]
        calc T 0 x₀ - (x₀ + (((N : ℝ) - 1) / (N : ℝ)) • (T 0 x₀ - x₀))
            = (1 : ℝ) • (T 0 x₀ - x₀) - (((N : ℝ) - 1) / (N : ℝ)) • (T 0 x₀ - x₀) := by
              rw [one_smul]
              abel
          _ = (1 - ((N : ℝ) - 1) / (N : ℝ)) • (T 0 x₀ - x₀) := by rw [sub_smul]
          _ = (1 / (N : ℝ)) • (-((2 : ℝ) • g 0)) := by
              rw [Nat.cast_zero, sub_zero] at h1a
              rw [h1a, hT0]
          _ = -((2 / ((N : ℝ) - (0 : ℕ))) • g 0) := by
              rw [Nat.cast_zero, sub_zero, smul_neg, smul_smul]
              ring_nf
      | succ m =>
        change T (m + 1) (x (m + 1)) - x (m + 2) =
          (((N : ℝ) - ((m + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - ((m + 1 : ℕ) : ℝ))) •
            (T m (x m) - x (m + 1)) -
            (2 / ((N : ℝ) - ((m + 1 : ℕ) : ℝ))) • g (m + 1)
        have hx2 : x (m + 2) = x (m + 1) +
            (((N : ℝ) - ((m + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - ((m + 1 : ℕ) : ℝ))) •
              (T (m + 1) (x (m + 1)) - T m (x m)) := dualOHMSeq_succ_succ N T x₀ m
        set a : ℝ := ((N : ℝ) - ((m + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - ((m + 1 : ℕ) : ℝ))
        have h1a' : 1 - a = 1 / ((N : ℝ) - ((m + 1 : ℕ) : ℝ)) := h1a
        rw [hx2]
        have hlin : T (m + 1) (x (m + 1)) -
              (x (m + 1) + a • (T (m + 1) (x (m + 1)) - T m (x m))) =
            (1 - a) • (T (m + 1) (x (m + 1)) - x (m + 1)) +
              a • (T m (x m) - x (m + 1)) := by
          module
        calc T (m + 1) (x (m + 1)) -
                (x (m + 1) + a • (T (m + 1) (x (m + 1)) - T m (x m)))
            = (1 - a) • (T (m + 1) (x (m + 1)) - x (m + 1)) +
                a • (T m (x m) - x (m + 1)) := hlin
          _ = (1 / ((N : ℝ) - ((m + 1 : ℕ) : ℝ))) • (-((2 : ℝ) • g (m + 1))) +
                a • (T m (x m) - x (m + 1)) := by
              rw [h1a', hT_eq (m + 1)]
              have hsub : x (m + 1) - (2 : ℝ) • g (m + 1) - x (m + 1) = -((2 : ℝ) • g (m + 1)) := by
                abel
              rw [hsub]
          _ = a • (T m (x m) - x (m + 1)) -
                (2 / ((N : ℝ) - ((m + 1 : ℕ) : ℝ))) • g (m + 1) := by
              rw [smul_neg, smul_smul, show (1 / ((N : ℝ) - ((m + 1 : ℕ) : ℝ))) * 2 =
                2 / ((N : ℝ) - ((m + 1 : ℕ) : ℝ)) by ring]
              abel
    have hx_rec : ∀ k : ℕ, x (k + 1) = x k - (2 : ℝ) • g k - z (k + 1) := fun k ↦ by
      have hz1 : z (k + 1) = T k (x k) - x (k + 1) := rfl
      rw [hz1, hT_eq k]
      abel
    let w : ℕ → E := fun k ↦ z k + (2 : ℝ) • gN
    let p : ℕ → E := fun k ↦ x k - x (N - 1)
    let V : ℕ → ℝ := fun k ↦
      -(((N : ℝ) - (k : ℝ) - 1) / ((N : ℝ) - (k : ℝ))) * ‖w k‖ ^ 2 +
        (2 / ((N : ℝ) - (k : ℝ))) * ⟪w k, p k⟫_ℝ
    have hV_step : ∀ k ∈ Finset.range (N - 1),
        V k - V (k + 1) =
          (4 / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - (k : ℝ) - 1))) *
            (⟪p k, g k - gN⟫_ℝ - ‖g k - gN‖ ^ 2) := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      set m : ℝ := (N : ℝ) - (k : ℝ)
      have hm : m ≠ 0 := by
        have : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
        dsimp only [m]
        linarith
      have hm1 : m - 1 ≠ 0 := by
        have : (k : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (show k + 1 < N by omega)
        dsimp only [m]
        linarith
      have hw_rec : w (k + 1) = ((m - 1) / m) • w k - (2 / m) • (g k - gN) := by
        have hzk : z (k + 1) = ((m - 1) / m) • z k - (2 / m) • g k := hz_rec k (by omega)
        have h2 : (2 : ℝ) = ((m - 1) / m) * 2 + 2 / m := by field_simp [hm]; ring
        have haux : ∀ (u v c₁ : E) (r s : ℝ), (2 : ℝ) = r * 2 + s →
            r • u - s • v + (2 : ℝ) • c₁ = r • (u + (2 : ℝ) • c₁) - s • (v - c₁) := by
          intro u v c₁ r s hrs
          nth_rw 1 [hrs]
          module
        change z (k + 1) + (2 : ℝ) • gN =
          ((m - 1) / m) • (z k + (2 : ℝ) • gN) - (2 / m) • (g k - gN)
        rw [hzk]
        exact haux (z k) (g k) gN ((m - 1) / m) (2 / m) h2
      have hp_rec : p (k + 1) = p k - w (k + 1) - (2 : ℝ) • (g k - gN) := by
        dsimp only [p, w]
        rw [hx_rec k, smul_sub]
        abel
      have hV_k : V k = -(m - 1) / m * ‖w k‖ ^ 2 + (2 / m) * ⟪w k, p k⟫_ℝ := by
        dsimp only [V, m]
        ring
      have hV_next : V (k + 1) =
          -(m - 2) / (m - 1) * ‖w (k + 1)‖ ^ 2 + (2 / (m - 1)) * ⟪w (k + 1), p (k + 1)⟫_ℝ := by
        dsimp only [V, m]
        push_cast
        have h1 : (N : ℝ) - ((k : ℝ) + 1) - 1 = (N : ℝ) - (k : ℝ) - 2 := by ring
        have h2 : (N : ℝ) - ((k : ℝ) + 1) = (N : ℝ) - (k : ℝ) - 1 := by ring
        rw [h1, h2]
        ring
      rw [hV_k, hV_next, hp_rec, hw_rec]
      exact potential_step_identity hm hm1 (w k) (g k - gN) (p k)
    have htele : ∑ k ∈ Finset.range (N - 1), (V k - V (k + 1)) = V 0 - V (N - 1) := by
      have h := Finset.sum_range_sub' V (N - 1)
      simpa using h
    have hV_end : V (N - 1) = 0 := by
      dsimp only [V, p]
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN, Nat.cast_one]
      rw [hcast, sub_self, inner_zero_right, mul_zero, add_zero]
      have h0 : (N : ℝ) - ((N : ℝ) - 1) - 1 = 0 := by ring
      rw [h0, zero_div, neg_zero, zero_mul]
    have hV_zero : V 0 =
        -(4 / (N : ℝ)) * (((N : ℝ) - 1) * ‖gN‖ ^ 2 + ⟪gN, x (N - 1) - x₀⟫_ℝ) := by
      have hx0 : x 0 = x₀ := dualOHMSeq_zero N T x₀
      dsimp only [V, w, p, z]
      rw [zero_add, Nat.cast_zero, sub_zero, hx0, norm_smul, Real.norm_ofNat,
        mul_pow, real_inner_smul_left]
      have hneg : x₀ - x (N - 1) = -(x (N - 1) - x₀) := by abel
      rw [hneg, inner_neg_right]
      ring
    have hsum_eq :
        V 0 = ∑ j ∈ Finset.Icc 1 (N - 1),
          (4 / (((N : ℝ) - (j : ℝ) + 1) * ((N : ℝ) - (j : ℝ)))) *
            (⟪x (j - 1) - x (N - 1), g (j - 1) - gN⟫_ℝ - ‖g (j - 1) - gN‖ ^ 2) := by
      have h1 : V 0 = ∑ k ∈ Finset.range (N - 1), (V k - V (k + 1)) := by
        rw [htele, hV_end, sub_zero]
      rw [h1, Finset.sum_congr rfl hV_step]
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro k₁ _ k₂ _ heq
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        simp only [Nat.add_sub_cancel, p]
        push_cast
        have h1 : (N : ℝ) - ((k : ℝ) + 1) + 1 = (N : ℝ) - (k : ℝ) := by ring
        have h2 : (N : ℝ) - ((k : ℝ) + 1) = (N : ℝ) - (k : ℝ) - 1 := by ring
        rw [h1, h2]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm1 : -(N : ℝ) / 4 * V 0 =
        ((N : ℝ) - 1) * α ^ 2 / 4 * ‖Fterm (x (N - 1))‖ ^ 2 +
          (α / 2) * ⟪Fterm (x (N - 1)), x (N - 1) - x₀⟫_ℝ := by
      rw [hV_zero]
      dsimp only [gN]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
      field_simp [hN0]
      ring
    have hterm2 : (N : ℝ) / 4 * V 0 =
        ∑ j ∈ Finset.Icc 1 (N - 1),
          dualOHMLambda N j α *
            dualOHMQ α (x (j - 1)) (x (N - 1)) (Fhat (j - 1) (x (j - 1))) (Fterm (x (N - 1))) := by
      rw [hsum_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hNj : (N : ℝ) - (j : ℝ) ≠ 0 := by
        have : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
      have hNj1 : (N : ℝ) - (j : ℝ) + 1 ≠ 0 := by
        have : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
      rw [dualOHMLambda_def, dualOHMQ_def]
      dsimp only [g, gN]
      rw [← smul_sub, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [hNj, hNj1]
    linarith

/-- Deterministic last-iterate bound from Lemma 4.2 (`eqn:deterministic-case-final-bound`,
`arxiv.tex`, lines 380–388): if the residual term satisfies
$\frac{(N-1)\alpha^2}{4}\|F(x_{N-1})\|^2
  + \frac{\alpha}{2}\langle F(x_{N-1}), x_{N-1} - x_0\rangle \le C$
and $\langle F(x_{N-1}), x_{N-1} - x_\star\rangle \ge \frac{\alpha}{2}\|F(x_{N-1})\|^2$
with $N \ge 1$ and $\alpha > 0$, then
$\|F(x_{N-1})\|^2 \le \frac{4\|x_0 - x_\star\|^2}{\alpha^2 N^2} + \frac{8 C}{\alpha^2 N}$. -/
theorem norm_sq_le_of_magic_identity_bound {N : ℕ} (hN : 1 ≤ N) {α C : ℝ} (hα : 0 < α)
    {x₀ xStar xN FxN : E}
    (hmain : ((N : ℝ) - 1) * α ^ 2 / 4 * ‖FxN‖ ^ 2 + (α / 2) * ⟪FxN, xN - x₀⟫_ℝ ≤ C)
    (hcoc : (α / 2) * ‖FxN‖ ^ 2 ≤ ⟪FxN, xN - xStar⟫_ℝ) :
    ‖FxN‖ ^ 2 ≤ 4 * ‖x₀ - xStar‖ ^ 2 / (α ^ 2 * (N : ℝ) ^ 2) + 8 * C / (α ^ 2 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit : xN - x₀ = (xN - xStar) + (xStar - x₀) := by abel
  have hinner : ⟪FxN, xN - x₀⟫_ℝ = ⟪FxN, xN - xStar⟫_ℝ + ⟪FxN, xStar - x₀⟫_ℝ := by
    rw [hsplit, inner_add_right]
  have hyoung : -((N : ℝ) * α ^ 2 / 8 * ‖FxN‖ ^ 2 + 1 / (2 * (N : ℝ)) * ‖x₀ - xStar‖ ^ 2) ≤
      (α / 2) * ⟪FxN, xStar - x₀⟫_ℝ := by
    have hcs : -‖FxN‖ * ‖xStar - x₀‖ ≤ ⟪FxN, xStar - x₀⟫_ℝ := by
      have h := abs_real_inner_le_norm FxN (xStar - x₀)
      linarith [(abs_le.mp h).1]
    have hnorm : ‖xStar - x₀‖ = ‖x₀ - xStar‖ := norm_sub_rev xStar x₀
    rw [hnorm] at hcs
    have hsq : 0 ≤ (Real.sqrt (N : ℝ) * (α / 2) * ‖FxN‖ -
        1 / Real.sqrt (N : ℝ) * ‖x₀ - xStar‖) ^ 2 := sq_nonneg _
    have hsqrtN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    have hsq_exp :
        (Real.sqrt (N : ℝ) * (α / 2) * ‖FxN‖ - 1 / Real.sqrt (N : ℝ) * ‖x₀ - xStar‖) ^ 2 =
        (N : ℝ) * α ^ 2 / 4 * ‖FxN‖ ^ 2 - α * ‖FxN‖ * ‖x₀ - xStar‖ +
          1 / (N : ℝ) * ‖x₀ - xStar‖ ^ 2 := by
      have hs2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
      calc (Real.sqrt (N : ℝ) * (α / 2) * ‖FxN‖ - 1 / Real.sqrt (N : ℝ) * ‖x₀ - xStar‖) ^ 2
          = Real.sqrt (N : ℝ) ^ 2 * (α / 2) ^ 2 * ‖FxN‖ ^ 2 -
              2 * (Real.sqrt (N : ℝ) * (1 / Real.sqrt (N : ℝ))) * (α / 2) *
                (‖FxN‖ * ‖x₀ - xStar‖) +
              (1 / Real.sqrt (N : ℝ)) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by ring
        _ = (N : ℝ) * α ^ 2 / 4 * ‖FxN‖ ^ 2 - α * ‖FxN‖ * ‖x₀ - xStar‖ +
              1 / (N : ℝ) * ‖x₀ - xStar‖ ^ 2 := by
            rw [hs2, one_div_pow, hs2, mul_one_div_cancel hsqrtN]
            ring
    have hhalf_sq : 0 ≤ (N : ℝ) * α ^ 2 / 8 * ‖FxN‖ ^ 2 -
        (α / 2) * (‖FxN‖ * ‖x₀ - xStar‖) + 1 / (2 * (N : ℝ)) * ‖x₀ - xStar‖ ^ 2 := by
      have hdiv2 : 1 / (2 * (N : ℝ)) = (1 / (N : ℝ)) / 2 := by ring
      rw [hdiv2]
      linarith
    have hmul_cs : -(α / 2) * (‖FxN‖ * ‖x₀ - xStar‖) ≤ (α / 2) * ⟪FxN, xStar - x₀⟫_ℝ := by
      nlinarith
    linarith
  have hcomb : (N : ℝ) * α ^ 2 / 8 * ‖FxN‖ ^ 2 ≤ 1 / (2 * (N : ℝ)) * ‖x₀ - xStar‖ ^ 2 + C := by
    rw [hinner] at hmain
    have hcoc' : (α / 2) * ((α / 2) * ‖FxN‖ ^ 2) ≤ (α / 2) * ⟪FxN, xN - xStar⟫_ℝ :=
      mul_le_mul_of_nonneg_left hcoc (by positivity)
    linarith
  have hdenom : (0 : ℝ) < (N : ℝ) * α ^ 2 / 8 := by positivity
  have hdiv : ‖FxN‖ ^ 2 ≤ (1 / (2 * (N : ℝ)) * ‖x₀ - xStar‖ ^ 2 + C) / ((N : ℝ) * α ^ 2 / 8) :=
    (le_div_iff₀' hdenom).mpr hcomb
  have heq : (1 / (2 * (N : ℝ)) * ‖x₀ - xStar‖ ^ 2 + C) / ((N : ℝ) * α ^ 2 / 8) =
      4 * ‖x₀ - xStar‖ ^ 2 / (α ^ 2 * (N : ℝ) ^ 2) + 8 * C / (α ^ 2 * (N : ℝ)) := by
    field_simp [hNpos.ne', hα.ne']
    ring
  rwa [heq] at hdiv

/-- Specialized deterministic bound when $C = 0$ (`eqn:deterministic-case-final-bound`). -/
theorem norm_sq_le_of_magic_identity_nonneg {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    {x₀ xStar xN FxN : E}
    (hmain : ((N : ℝ) - 1) * α ^ 2 / 4 * ‖FxN‖ ^ 2 + (α / 2) * ⟪FxN, xN - x₀⟫_ℝ ≤ 0)
    (hcoc : (α / 2) * ‖FxN‖ ^ 2 ≤ ⟪FxN, xN - xStar⟫_ℝ) :
    ‖FxN‖ ^ 2 ≤ 4 * ‖x₀ - xStar‖ ^ 2 / (α ^ 2 * (N : ℝ) ^ 2) := by
  simpa using norm_sq_le_of_magic_identity_bound hN hα hmain hcoc

end MagicIdentity

/-! ### Primal OHM Comparison Identity (Section 4.1.1) -/

section OHMComparison

/-- Sequence-driven primal OHM iterates:
$x_0$, $x_{k+1} = \frac{1}{k+2} x_0 + \frac{k+1}{k+2} T_k(x_k)$. -/
noncomputable def ohmSeq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℕ → E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => (1 / ((k : ℝ) + 2)) • x₀ + (((k : ℝ) + 1) / ((k : ℝ) + 2)) • T k (ohmSeq T x₀ k)

/-- Initial value of `ohmSeq` at $k = 0$. -/
@[simp, grind =]
theorem ohmSeq_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (T : ℕ → E → E) (x₀ : E) :
    ohmSeq T x₀ 0 = x₀ :=
  rfl

/-- Recursive step of `ohmSeq` at $k + 1$. -/
@[simp, grind =]
theorem ohmSeq_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℕ → E → E) (x₀ : E) (k : ℕ) :
    ohmSeq T x₀ (k + 1) =
      (1 / ((k : ℝ) + 2)) • x₀ + (((k : ℝ) + 1) / ((k : ℝ) + 2)) • T k (ohmSeq T x₀ k) :=
  rfl

/-- Weights $\nu_{j+1, j} = \frac{\alpha j (j + 1)}{2 N}$ appearing in the primal OHM comparison
identity (`arxiv.tex`, line 427). -/
noncomputable def ohmNu (N j : ℕ) (α : ℝ) : ℝ :=
  α * (j : ℝ) * ((j : ℝ) + 1) / (2 * (N : ℝ))

/-- Definitional expansion of `ohmNu`. -/
theorem ohmNu_def (N j : ℕ) (α : ℝ) :
    ohmNu N j α = α * (j : ℝ) * ((j : ℝ) + 1) / (2 * (N : ℝ)) :=
  rfl

/-- Sum of primal OHM comparison weights (`arxiv.tex`, line 428):
$\sum_{j=1}^{N-1} \nu_{j+1, j} = \frac{\alpha (N - 1)(N + 1)}{6}$ for $N \ge 1$. -/
theorem sum_ohmNu_eq {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    ∑ j ∈ Finset.Icc 1 (N - 1), ohmNu N j α = α * ((N : ℝ) - 1) * ((N : ℝ) + 1) / 6 := by
  have hsum_nat : ∀ m : ℕ,
      ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * ((j : ℝ) + 1) =
        (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / 3 := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      push_cast
      ring
  have hfactor : ∑ j ∈ Finset.Icc 1 (N - 1), ohmNu N j α =
      (α / (2 * (N : ℝ))) * ∑ j ∈ Finset.Icc 1 (N - 1), (j : ℝ) * ((j : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ohmNu_def]
    ring
  rw [hfactor, hsum_nat (N - 1)]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  rw [hcast]
  field_simp [hN0]
  ring

/-- Primal OHM algebraic identity from Section 4.1.1 (`arxiv.tex`, lines 424–427):
with $T_k(x) = x - \alpha \widehat{F}_k(x)$ and $x_k = \mathrm{ohmSeq}(T, x_0, k)$,
$$\frac{(N - 1) \alpha^2}{4} \|\widehat{F}_{N-1}(x_{N-1})\|^2
  + \frac{\alpha}{2} \langle \widehat{F}_{N-1}(x_{N-1}), x_{N-1} - x_0 \rangle
  + \sum_{j=1}^{N-1} \nu_{j+1, j} \,
      \mathcal{Q}_\alpha(x_{j-1}, x_j; \widehat{F}_{j-1}(x_{j-1}), \widehat{F}_j(x_j)) = 0.$$ -/
theorem ohmSeq_magic_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (α : ℝ) (Fhat : ℕ → E → E) (x₀ : E) :
    let T : ℕ → E → E := fun k x ↦ x - α • Fhat k x
    let x : ℕ → E := ohmSeq T x₀
    ((N : ℝ) - 1) * α ^ 2 / 4 * ‖Fhat (N - 1) (x (N - 1))‖ ^ 2 +
      (α / 2) * ⟪Fhat (N - 1) (x (N - 1)), x (N - 1) - x₀⟫_ℝ +
      ∑ j ∈ Finset.Icc 1 (N - 1),
        ohmNu N j α *
          dualOHMQ α (x (j - 1)) (x j) (Fhat (j - 1) (x (j - 1))) (Fhat j (x j)) = 0 := by
  intro T x
  let Φ : ℕ → ℝ := fun k ↦
    ((k : ℝ) * ((k : ℝ) + 1) * α ^ 2 / 4) * ‖Fhat k (x k)‖ ^ 2 +
      (((k : ℝ) + 1) * α / 2) * ⟪Fhat k (x k), x k - x₀⟫_ℝ
  have hstep : ∀ k : ℕ,
      Φ (k + 1) - Φ k =
        -(α * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) *
          dualOHMQ α (x k) (x (k + 1)) (Fhat k (x k)) (Fhat (k + 1) (x (k + 1))) := fun k ↦ by
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hxk1 : x (k + 1) - x₀ =
        (((k : ℝ) + 1) / ((k : ℝ) + 2)) • (x k - x₀ - α • Fhat k (x k)) := by
      have hs : x (k + 1) = (1 / ((k : ℝ) + 2)) • x₀ +
          (((k : ℝ) + 1) / ((k : ℝ) + 2)) • (x k - α • Fhat k (x k)) := ohmSeq_succ T x₀ k
      have h1 : (1 : ℝ) - 1 / ((k : ℝ) + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
        field_simp [hk2]
        ring
      rw [hs, smul_sub, smul_sub, smul_sub]
      calc (1 / ((k : ℝ) + 2)) • x₀ +
              ((((k : ℝ) + 1) / ((k : ℝ) + 2)) • x k -
                (((k : ℝ) + 1) / ((k : ℝ) + 2)) • (α • Fhat k (x k))) - x₀
          = (((k : ℝ) + 1) / ((k : ℝ) + 2)) • x k -
              (1 - 1 / ((k : ℝ) + 2)) • x₀ -
              (((k : ℝ) + 1) / ((k : ℝ) + 2)) • (α • Fhat k (x k)) := by
            rw [sub_smul, one_smul]
            abel
        _ = _ := by rw [h1]
    have hdiff : x k - x (k + 1) =
        (1 / ((k : ℝ) + 2)) • (x k - x₀) +
          ((((k : ℝ) + 1) / ((k : ℝ) + 2)) * α) • Fhat k (x k) := by
      have hrel : x k - x (k + 1) = (x k - x₀) - (x (k + 1) - x₀) := by abel
      rw [hrel, hxk1, smul_sub, smul_smul]
      have h1 : (1 : ℝ) - ((k : ℝ) + 1) / ((k : ℝ) + 2) = 1 / ((k : ℝ) + 2) := by
        field_simp [hk2]
        ring
      calc (x k - x₀) -
              ((((k : ℝ) + 1) / ((k : ℝ) + 2)) • (x k - x₀) -
                ((((k : ℝ) + 1) / ((k : ℝ) + 2)) * α) • Fhat k (x k))
          = (1 - ((k : ℝ) + 1) / ((k : ℝ) + 2)) • (x k - x₀) +
              ((((k : ℝ) + 1) / ((k : ℝ) + 2)) * α) • Fhat k (x k) := by
            rw [sub_smul, one_smul]
            abel
        _ = _ := by rw [h1]
    dsimp only [Φ]
    rw [dualOHMQ_def, hxk1, hdiff]
    have h1 : ⟪Fhat (k + 1) (x (k + 1)),
        (((k : ℝ) + 1) / ((k : ℝ) + 2)) • (x k - x₀ - α • Fhat k (x k))⟫_ℝ =
        (((k : ℝ) + 1) / ((k : ℝ) + 2)) *
          (⟪Fhat (k + 1) (x (k + 1)), x k - x₀⟫_ℝ -
            α * ⟪Fhat (k + 1) (x (k + 1)), Fhat k (x k)⟫_ℝ) := by
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right]
    have h2 : ⟪(1 / ((k : ℝ) + 2)) • (x k - x₀) +
        ((((k : ℝ) + 1) / ((k : ℝ) + 2)) * α) • Fhat k (x k),
        Fhat k (x k) - Fhat (k + 1) (x (k + 1))⟫_ℝ =
        (1 / ((k : ℝ) + 2)) *
          (⟪Fhat k (x k), x k - x₀⟫_ℝ - ⟪Fhat (k + 1) (x (k + 1)), x k - x₀⟫_ℝ) +
        ((((k : ℝ) + 1) / ((k : ℝ) + 2)) * α) *
          (‖Fhat k (x k)‖ ^ 2 - ⟪Fhat (k + 1) (x (k + 1)), Fhat k (x k)⟫_ℝ) := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_comm (x k - x₀) (Fhat k (x k)),
        real_inner_comm (x k - x₀) (Fhat (k + 1) (x (k + 1))),
        real_inner_comm (Fhat k (x k)) (Fhat (k + 1) (x (k + 1)))]
    have h3 : ‖Fhat k (x k) - Fhat (k + 1) (x (k + 1))‖ ^ 2 =
        ‖Fhat k (x k)‖ ^ 2 - 2 * ⟪Fhat (k + 1) (x (k + 1)), Fhat k (x k)⟫_ℝ +
          ‖Fhat (k + 1) (x (k + 1))‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm (Fhat k (x k)) (Fhat (k + 1) (x (k + 1)))]
    rw [h1, h2, h3]
    push_cast
    field_simp [hk2]
    ring
  have htele : Φ (N - 1) - Φ 0 =
      ∑ k ∈ Finset.range (N - 1), (Φ (k + 1) - Φ k) :=
    (Finset.sum_range_sub Φ (N - 1)).symm
  have hΦ0 : Φ 0 = 0 := by
    dsimp only [Φ]
    simp [x]
  have hsum :
      ∑ k ∈ Finset.range (N - 1), (Φ (k + 1) - Φ k) =
        -(N : ℝ) * ∑ j ∈ Finset.Icc 1 (N - 1),
          ohmNu N j α *
            dualOHMQ α (x (j - 1)) (x j) (Fhat (j - 1) (x (j - 1))) (Fhat j (x j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ heq
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      rw [hstep k, ohmNu_def]
      simp only [Nat.add_sub_cancel]
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hN0]
      ring
  have hΦN : Φ (N - 1) =
      (N : ℝ) * (((N : ℝ) - 1) * α ^ 2 / 4 * ‖Fhat (N - 1) (x (N - 1))‖ ^ 2 +
        (α / 2) * ⟪Fhat (N - 1) (x (N - 1)), x (N - 1) - x₀⟫_ℝ) := by
    dsimp only [Φ]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN, Nat.cast_one]
    rw [hcast]
    ring
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htotal : (N : ℝ) * (((N : ℝ) - 1) * α ^ 2 / 4 * ‖Fhat (N - 1) (x (N - 1))‖ ^ 2 +
      (α / 2) * ⟪Fhat (N - 1) (x (N - 1)), x (N - 1) - x₀⟫_ℝ +
      ∑ j ∈ Finset.Icc 1 (N - 1),
        ohmNu N j α *
          dualOHMQ α (x (j - 1)) (x j) (Fhat (j - 1) (x (j - 1))) (Fhat j (x j))) = 0 := by
    linarith
  exact (mul_eq_zero.mp htotal).resolve_left hN0

end OHMComparison

end Papers.arxiv_2608_12043
