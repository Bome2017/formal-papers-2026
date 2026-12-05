module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily Stodolsky, "A Nonmonotone
   Real-Rootedness Set for Symmetric Imaginary Shifts", arXiv:2608.19240,
   https://arxiv.org/abs/2608.19240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Order.Interval.Set.Defs
public import Papers.arxiv_2608_19240.Defs
public import Papers.arxiv_2608_19240.SturmCertificate

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-Rooted Tail, Set-Theoretic Consequences, and Main Theorem for `arXiv:2608.19240`

This module formalizes Section 5 (*The classical real-rooted tail*), Section 6 (*Consequences and
scope*), and headline Theorem 2.1 of Stodolsky (`arXiv:2608.19240`):

1. Elementary conjugate-pair squared modulus `pairModSq` and the exact difference identity
   `g(y + ω) - g(y - ω) = 8 y ω (y^2 + ω^2 + (x - β)^2 - γ^2) > 0` for `y > 0` and `|γ| ≤ ω`.
2. Strict upper-half-plane inequality `‖F(z - iω)‖ < ‖F(z + iω)‖` for `ω ≥ 11/25` and `Im z > 0`,
   combined with conjugation symmetry of `A_ω`, establishing `[11/25, ∞) ⊆ ΩF`.
3. Non-monotonicity and non-interval structure: `¬ IsUpperSet ΩF` and `¬ Set.OrdConnected ΩF`.
4. Headline Theorem 2.1 (`thm_main`) combining every assertion of `\label{thm:main}`.

## Main declarations

- `Papers.arxiv_2608_19240.pairModSq`, `pairModSq_sub`, `pairModSq_lt_of_pos`: Section 5
  conjugate-pair squared modulus identity and positivity.
- `Papers.arxiv_2608_19240.norm_F_sub_lt_add`: strict modulus inequality
  `‖F(z - iω)‖ < ‖F(z + iω)‖` for `ω ≥ 11/25` and `Im z > 0`.
- `Papers.arxiv_2608_19240.tail_subset_ΩF`: `[11/25, ∞) ⊆ ΩF`.
- `Papers.arxiv_2608_19240.not_isUpperSet_ΩF`, `not_ordConnected_ΩF`: Section 6 consequences.
- `Papers.arxiv_2608_19240.thm_main`: Theorem 2.1.
-/

public section

namespace Papers.arxiv_2608_19240

open Polynomial Complex

/-! ### Section 5: Elementary proof of the real-rooted tail `[11 / 25, ∞) ⊆ ΩF` -/

/-- The squared modulus `g(s) = (a + (s - γ)^2)(a + (s + γ)^2)` with `a = (x - β)^2` contributed
by one conjugate zero pair `β ± iγ` at imaginary coordinate `s` (Section 5). -/
def pairModSq (β γ x s : ℝ) : ℝ :=
  ((x - β) ^ 2 + (s - γ) ^ 2) * ((x - β) ^ 2 + (s + γ) ^ 2)

/-- Definitional unfolding of `pairModSq`. -/
theorem pairModSq_def (β γ x s : ℝ) :
    pairModSq β γ x s = ((x - β) ^ 2 + (s - γ) ^ 2) * ((x - β) ^ 2 + (s + γ) ^ 2) := by rfl

/-- `pairModSq β γ z.re z.im` is the squared modulus of `(z - β)^2 + γ^2`. -/
theorem normSq_quad_pair (β γ : ℝ) (z : ℂ) :
    Complex.normSq ((z - (β : ℂ)) ^ 2 + (γ : ℂ) ^ 2) = pairModSq β γ z.re z.im := by
  rw [pairModSq_def]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `pairModSq` is always nonnegative. -/
theorem pairModSq_nonneg (β γ x s : ℝ) : 0 ≤ pairModSq β γ x s := by
  rw [pairModSq_def]
  positivity

/-- Exact subtraction identity `g(y + ω) - g(y - ω) = 8 y ω (y^2 + ω^2 + (x - β)^2 - γ^2)`
(Section 5). -/
theorem pairModSq_sub (β γ x y ω : ℝ) :
    pairModSq β γ x (y + ω) - pairModSq β γ x (y - ω) =
      8 * y * ω * (y ^ 2 + ω ^ 2 + (x - β) ^ 2 - γ ^ 2) := by
  rw [pairModSq_def, pairModSq_def]
  ring

/-- Strict increase `g(y - ω) < g(y + ω)` whenever `y > 0`, `ω > 0`, and `|γ| ≤ ω`. -/
theorem pairModSq_lt_of_pos {β γ x y ω : ℝ} (hy : 0 < y) (hω : 0 < ω) (hγ : |γ| ≤ ω) :
    pairModSq β γ x (y - ω) < pairModSq β γ x (y + ω) := by
  have hγsq : γ ^ 2 ≤ ω ^ 2 := by
    rw [← sq_abs γ]
    exact pow_le_pow_left₀ (abs_nonneg γ) hγ 2
  have hinner : 0 < y ^ 2 + ω ^ 2 + (x - β) ^ 2 - γ ^ 2 := by
    have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy
    have hx2 : 0 ≤ (x - β) ^ 2 := sq_nonneg _
    linarith
  have hdiff : 0 < pairModSq β γ x (y + ω) - pairModSq β γ x (y - ω) := by
    rw [pairModSq_sub]
    positivity
  linarith

private lemma mul_four_lt_mul_four {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄)
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (h₃ : a₃ < b₃) (h₄ : a₄ < b₄) :
    a₁ * a₂ * a₃ * a₄ < b₁ * b₂ * b₃ * b₄ := by
  have h12 : a₁ * a₂ < b₁ * b₂ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₁.le ha₂)
      (mul_lt_mul_of_pos_left h₂ (lt_of_le_of_lt ha₁ h₁))
  have ha12 : 0 ≤ a₁ * a₂ := mul_nonneg ha₁ ha₂
  have h123 : a₁ * a₂ * a₃ < b₁ * b₂ * b₃ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right h12.le ha₃)
      (mul_lt_mul_of_pos_left h₃ (lt_of_le_of_lt ha12 h12))
  have ha123 : 0 ≤ a₁ * a₂ * a₃ := mul_nonneg ha12 ha₃
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h123.le ha₄)
    (mul_lt_mul_of_pos_left h₄ (lt_of_le_of_lt ha123 h123))

/-- For `ω ≥ 11 / 25` and `z` in the open upper half-plane (`Im z > 0`),
`‖F(z - iω)‖ < ‖F(z + iω)‖` (Section 5). -/
theorem norm_F_sub_lt_add {ω : ℝ} (hω : 11 / 25 ≤ ω) {z : ℂ} (hz : 0 < z.im) :
    ‖F.eval (z - I * ω)‖ < ‖F.eval (z + I * ω)‖ := by
  have hωpos : 0 < ω := by linarith
  have hnormSq_eval (s : ℝ) (w : ℂ) (hre : w.re = z.re) (him : w.im = s) :
      Complex.normSq (F.eval w) =
        pairModSq (1 / 50) (7 / 25) z.re s *
        pairModSq (-1 / 50) (7 / 25) z.re s *
        pairModSq (3 / 5) (11 / 25) z.re s *
        pairModSq (-3 / 5) (11 / 25) z.re s := by
    rw [eval_F]
    simp only [map_mul]
    have h1 := normSq_quad_pair (1 / 50) (7 / 25) w
    have h2 := normSq_quad_pair (-1 / 50) (7 / 25) w
    have h3 := normSq_quad_pair (3 / 5) (11 / 25) w
    have h4 := normSq_quad_pair (-3 / 5) (11 / 25) w
    rw [hre, him] at h1 h2 h3 h4
    have hc1 : ((w - 1 / 50) ^ 2 + (7 / 25 : ℂ) ^ 2) =
        (w - ((1 / 50 : ℝ) : ℂ)) ^ 2 + ((7 / 25 : ℝ) : ℂ) ^ 2 := by push_cast; ring
    have hc2 : ((w + 1 / 50) ^ 2 + (7 / 25 : ℂ) ^ 2) =
        (w - ((-1 / 50 : ℝ) : ℂ)) ^ 2 + ((7 / 25 : ℝ) : ℂ) ^ 2 := by push_cast; ring
    have hc3 : ((w - 3 / 5) ^ 2 + (11 / 25 : ℂ) ^ 2) =
        (w - ((3 / 5 : ℝ) : ℂ)) ^ 2 + ((11 / 25 : ℝ) : ℂ) ^ 2 := by push_cast; ring
    have hc4 : ((w + 3 / 5) ^ 2 + (11 / 25 : ℂ) ^ 2) =
        (w - ((-3 / 5 : ℝ) : ℂ)) ^ 2 + ((11 / 25 : ℝ) : ℂ) ^ 2 := by push_cast; ring
    rw [hc1, hc2, hc3, hc4, h1, h2, h3, h4]
  have hsub := hnormSq_eval (z.im - ω) (z - I * ω)
    (by simp [Complex.sub_re, Complex.mul_re]) (by simp [Complex.sub_im, Complex.mul_im])
  have hadd := hnormSq_eval (z.im + ω) (z + I * ω)
    (by simp [Complex.add_re, Complex.mul_re]) (by simp [Complex.add_im, Complex.mul_im])
  have hlt_sq : Complex.normSq (F.eval (z - I * ω)) < Complex.normSq (F.eval (z + I * ω)) := by
    rw [hsub, hadd]
    exact mul_four_lt_mul_four
      (pairModSq_nonneg _ _ _ _) (pairModSq_nonneg _ _ _ _)
      (pairModSq_nonneg _ _ _ _) (pairModSq_nonneg _ _ _ _)
      (pairModSq_lt_of_pos hz hωpos (by norm_num; linarith))
      (pairModSq_lt_of_pos hz hωpos (by norm_num; linarith))
      (pairModSq_lt_of_pos hz hωpos (by norm_num; linarith))
      (pairModSq_lt_of_pos hz hωpos (by norm_num; linarith))
  have hsq : ‖F.eval (z - I * ω)‖ ^ 2 < ‖F.eval (z + I * ω)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    exact hlt_sq
  nlinarith [norm_nonneg (F.eval (z - I * ω)), norm_nonneg (F.eval (z + I * ω))]

/-- The classical real-rooted tail `[11 / 25, ∞) ⊆ ΩF` (Section 5). -/
theorem tail_subset_ΩF : Set.Ici (11 / 25 : ℝ) ⊆ ΩF := by
  intro ω hω
  rw [Set.mem_Ici] at hω
  rw [mem_ΩF]
  refine ⟨by linarith, fun z hz ↦ ?_⟩
  have hno_upper : ∀ w : ℂ, 0 < w.im → (A ω).eval w ≠ 0 := by
    intro w hw hAw
    rw [eval_A] at hAw
    have hsum : F.eval (w + I * ω) + F.eval (w - I * ω) = 0 := by
      have := congrArg (· * (2 : ℂ)) hAw
      simpa using this
    have heq : F.eval (w + I * ω) = -F.eval (w - I * ω) := eq_neg_of_add_eq_zero_left hsum
    have hnorm := congrArg norm heq
    rw [norm_neg] at hnorm
    exact (norm_F_sub_lt_add hω hw).ne' hnorm
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · exfalso
    have hconj_pos : 0 < (star z).im := by simp [hneg]
    have hconj_zero : (A ω).eval (star z) = 0 := by
      rw [eval_A_conj, hz, star_zero]
    exact hno_upper (star z) hconj_pos hconj_zero
  · exact hzero
  · exact absurd hz (hno_upper z hpos)

/-! ### Section 6: Non-up-set and non-interval consequences -/

/-- `ΩF` is not an up-set in `ℝ` (since `6 / 25 ∈ ΩF`, `6 / 25 ≤ 3 / 10`, and `3 / 10 ∉ ΩF`). -/
theorem not_isUpperSet_ΩF : ¬ IsUpperSet ΩF := by
  intro hup
  exact not_mem_ΩF_3_10 (hup (show (6 / 25 : ℝ) ≤ 3 / 10 by norm_num) mem_ΩF_6_25)

/-- `ΩF` is not an interval (`Set.OrdConnected`), since `6 / 25, 12 / 25 ∈ ΩF` while the
intermediate point `3 / 10 ∉ ΩF`. -/
theorem not_ordConnected_ΩF : ¬ Set.OrdConnected ΩF := by
  intro hord
  exact not_mem_ΩF_3_10
    (hord.out mem_ΩF_6_25 mem_ΩF_12_25 ⟨by norm_num, by norm_num⟩)

/-! ### Theorem 2.1 -/

/-- **Theorem 2.1** (`\label{thm:main}`, `nonmonotone_imaginary_shifts.tex:175-191`):
The polynomial `F` of Eq. (1) is real and even, every zero of `F` lies in `|Im z| ≤ 11 / 25`,
`6 / 25 ∈ ΩF`, `3 / 10 ∉ ΩF`, `12 / 25 ∈ ΩF`, the respective numbers of distinct real zeros of
`A_ω` are `8`, `4`, and `8`, the tail `[11 / 25, ∞)` is contained in `ΩF`, and consequently `ΩF`
is neither an up-set nor an interval. -/
theorem thm_main :
    (∀ k : ℕ, (F.coeff k).im = 0) ∧
    F.comp (-X) = F ∧
    (∀ z : ℂ, F.eval z = 0 → |z.im| ≤ 11 / 25) ∧
    (6 / 25 : ℝ) ∈ ΩF ∧
    (3 / 10 : ℝ) ∉ ΩF ∧
    (12 / 25 : ℝ) ∈ ΩF ∧
    Set.ncard {x : ℝ | (A (6 / 25)).eval (x : ℂ) = 0} = 8 ∧
    Set.ncard {x : ℝ | (A (3 / 10)).eval (x : ℂ) = 0} = 4 ∧
    Set.ncard {x : ℝ | (A (12 / 25)).eval (x : ℂ) = 0} = 8 ∧
    Set.Ici (11 / 25 : ℝ) ⊆ ΩF ∧
    ¬ IsUpperSet ΩF ∧
    ¬ Set.OrdConnected ΩF :=
  ⟨F_coeff_im_eq_zero,
   F_even,
   fun _ hz ↦ F_zeros_in_strip hz,
   mem_ΩF_6_25,
   not_mem_ΩF_3_10,
   mem_ΩF_12_25,
   ncard_real_zeros_A_6_25,
   ncard_real_zeros_A_3_10,
   ncard_real_zeros_A_12_25,
   tail_subset_ΩF,
   not_isUpperSet_ΩF,
   not_ordConnected_ΩF⟩

end Papers.arxiv_2608_19240
