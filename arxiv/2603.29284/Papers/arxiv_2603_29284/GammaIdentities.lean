module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi C. Bhat, B. R. Srivatsa Kumar, "On
   new identities connecting Ramanujan-Göllnitz-Gordon continued fraction and Ramanujan's
   continued fraction of order four", arXiv:2603.29284, https://arxiv.org/abs/2603.29284.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29284.JacobiThetaEight

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Octic Gamma-Product Identities Connecting RGGCF and the Continued Fraction of Order Four

Complete formalization of Section 3 (`Theorem 3.1 (i)--(vi)` and intermediate equations
`\eqref{3.1.0}`--`\eqref{3.1.14}`, `\eqref{fab1}`, `\eqref{fab2}`) of `arXiv:2603.29284v2`
(`arXiv:2603.29284`) under standard Lean axioms, both globally on the upper half-plane
$\mathrm{Im}(\tau) > 0$ via canonical holomorphic root branches and unconditionally with literal
`Complex.cpow` on the positive imaginary axis $\tau = i t$ ($t > 0$).

## Main declarations

* `coeffB₁`, `coeffB₁_def`, `coeffB₂`, `coeffB₂_def`, `coeffB₃`, `coeffB₃_def`,
  `coeffB₁_mod_eight`, `coeffB₂_mod_eight`, `coeffB₃_mod_eight`.
* `ramanujanF_neg_sq_fourteen`, `ramanujanF_neg_six_ten`.
* `gamma₁_sub_gamma₃_eq_tsum`, `tsum_coeffB₁_eq`, `tsum_coeffB₁_eq_ramanujanF`,
  `gamma₁_sub_gamma₃`, `gamma₁_sq_gamma₂_gamma₃_sub`.
* `one_add_beta₃_gamma₃_sub_eq_tsum`, `tsum_coeffB₂_eq`, `tsum_coeffB₂_eq_ramanujanF`,
  `one_add_beta₃_gamma₃_sub`, `one_add_beta₃_gamma₁_gamma₂_gamma₃_sq_sub`.
* `beta₃_gamma₃_sub_beta₁_gamma₁_eq_tsum`, `tsum_coeffB₃_eq`, `tsum_coeffB₃_eq_ramanujanF`,
  `beta₃_gamma₃_sub_beta₁_gamma₁`, `beta₃_gamma₁_gamma₂_gamma₃_sq_sub`.
* `theorem_3_1_i`--`theorem_3_1_vi`, `theorem_3_1_i_imag_cpow`--`theorem_3_1_vi_imag_cpow`,
  `erratum_theorem_3_1_i_sign_counterexample`, `theorem_3_1_witness_at_two_I`.

## Source correspondence

* `Identities_on_RGGCF_and_RCF_4_ArXiv_2.tex`
  (`arXiv:2603.29284v2`):
  Theorem 3.1 (`\eqref{O1-O3}`, `\eqref{O1+O3}`, `\eqref{33O3-11O1}`, `\eqref{11O1+33O3}`,
  `\eqref{3O3-1O1}`, `\eqref{1O1+3O3}`) and proof equations `\eqref{3.1.0}`--`\eqref{3.1.14}`,
  `\eqref{fab1}`, `\eqref{fab2}`.

## Formalization Notes

* In `arXiv:2603.29284v2`, substituting `\eqref{fab1}`
  ($f(-q^2, -q^{14}) = f(q^{20}, q^{44}) - q^2 f(q^{12}, q^{52})$) into `\eqref{3.1.1}`
  ($2\sqrt{2} q^{9/8} (q^2 f(q^{12}, q^{52}) - f(q^{20}, q^{44}))$) yields
  $-2\sqrt{2} q^{9/8} f(-q^2, -q^{14})$, with a minus sign that was omitted in `\eqref{3.1.2}`,
  `\eqref{3.1.3}`, `\eqref{3.1.4}`, and Theorem 3.1 (i) (`\eqref{O1-O3}`). Parts (ii)--(vi) hold
  exactly as printed; see `erratum_theorem_3_1_i_sign_counterexample` for a verified counterexample
  to the printed sign at $\tau = 2i$.
-/

public section

namespace Papers.arxiv_2603_29284

open Complex
open scoped Real

/-! ### Trigonometric coefficients $\mathfrak{B}_1, \mathfrak{B}_2, \mathfrak{B}_3$ modulo $8$ -/

section TrigCoeffs

/-- First octic trigonometric coefficient
$\mathfrak{B}_1(k) = \sin((2k+1)\pi/8)/\sin(\pi/8) - \sin((2k+1)3\pi/8)/\sin(3\pi/8)$. -/
noncomputable def coeffB₁ (k : ℕ) : ℂ :=
  Complex.sin ((2 * k + 1 : ℂ) * (π / 8)) / Complex.sin (π / 8) -
    Complex.sin ((2 * k + 1 : ℂ) * (3 * π / 8)) / Complex.sin (3 * π / 8)
/-- Defining formula for `coeffB₁`. -/
theorem coeffB₁_def (k : ℕ) : coeffB₁ k =
    Complex.sin ((2 * k + 1 : ℂ) * (π / 8)) / Complex.sin (π / 8) -
      Complex.sin ((2 * k + 1 : ℂ) * (3 * π / 8)) / Complex.sin (3 * π / 8) := by rfl

/-- Second octic trigonometric coefficient $\mathfrak{B}_2(k) =
(1+\beta_3)\sin((2k+1)3\pi/8)/\sin(3\pi/8) - (1+\beta_1)\sin((2k+1)\pi/8)/\sin(\pi/8)$. -/
noncomputable def coeffB₂ (k : ℕ) : ℂ :=
  (1 + beta₃) * Complex.sin ((2 * k + 1 : ℂ) * (3 * π / 8)) / Complex.sin (3 * π / 8) -
    (1 + beta₁) * Complex.sin ((2 * k + 1 : ℂ) * (π / 8)) / Complex.sin (π / 8)
/-- Defining formula for `coeffB₂`. -/
theorem coeffB₂_def (k : ℕ) : coeffB₂ k =
    (1 + beta₃) * Complex.sin ((2 * k + 1 : ℂ) * (3 * π / 8)) / Complex.sin (3 * π / 8) -
      (1 + beta₁) * Complex.sin ((2 * k + 1 : ℂ) * (π / 8)) / Complex.sin (π / 8) := by rfl

/-- Third octic trigonometric coefficient $\mathfrak{B}_3(k) =
\beta_3\sin((2k+1)3\pi/8)/\sin(3\pi/8) - \beta_1\sin((2k+1)\pi/8)/\sin(\pi/8)$. -/
noncomputable def coeffB₃ (k : ℕ) : ℂ :=
  beta₃ * Complex.sin ((2 * k + 1 : ℂ) * (3 * π / 8)) / Complex.sin (3 * π / 8) -
    beta₁ * Complex.sin ((2 * k + 1 : ℂ) * (π / 8)) / Complex.sin (π / 8)
/-- Defining formula for `coeffB₃`. -/
theorem coeffB₃_def (k : ℕ) : coeffB₃ k =
    beta₃ * Complex.sin ((2 * k + 1 : ℂ) * (3 * π / 8)) / Complex.sin (3 * π / 8) -
      beta₁ * Complex.sin ((2 * k + 1 : ℂ) * (π / 8)) / Complex.sin (π / 8) := by rfl

private noncomputable def sinRatio₁ (k : ℕ) : ℂ :=
  Complex.sin ((2 * k + 1 : ℂ) * (π / 8)) / Complex.sin (π / 8)
private noncomputable def sinRatio₃ (k : ℕ) : ℂ :=
  Complex.sin ((2 * k + 1 : ℂ) * (3 * π / 8)) / Complex.sin (3 * π / 8)

private lemma coeffB₁_eq_sinRatio (k : ℕ) : coeffB₁ k = sinRatio₁ k - sinRatio₃ k := by rfl
private lemma coeffB₂_eq_sinRatio (k : ℕ) :
    coeffB₂ k = (1 + beta₃) * sinRatio₃ k - (1 + beta₁) * sinRatio₁ k := by
  rw [coeffB₂_def]; dsimp only [sinRatio₁, sinRatio₃]; ring
private lemma coeffB₃_eq_sinRatio (k : ℕ) :
    coeffB₃ k = beta₃ * sinRatio₃ k - beta₁ * sinRatio₁ k := by
  rw [coeffB₃_def]; dsimp only [sinRatio₁, sinRatio₃]; ring

private lemma csin_pi_div_eight_ne_zero : Complex.sin (π / 8) ≠ 0 := by
  intro h; have hp := complex_sin_pi_div_eight_mul_two_mul_three; rw [h] at hp; norm_num at hp
private lemma csin_three_pi_div_eight_ne_zero : Complex.sin (3 * π / 8) ≠ 0 := by
  intro h; have hp := complex_sin_pi_div_eight_mul_two_mul_three; rw [h] at hp; norm_num at hp

private lemma cos_pi_div_eight_eq_mul_sin :
    Real.cos (π / 8) = (Real.sqrt 2 + 1) * Real.sin (π / 8) := by
  have hs_pos : 0 < Real.sin (π / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hc_pos : 0 < Real.cos (π / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h2sc : 2 * Real.sin (π / 8) * Real.cos (π / 8) = Real.sqrt 2 / 2 := by
    rw [← Real.sin_two_mul, show (2 * (π / 8) : ℝ) = π / 4 by ring, Real.sin_pi_div_four]
  have hc2s2 : Real.cos (π / 8) ^ 2 - Real.sin (π / 8) ^ 2 = Real.sqrt 2 / 2 := by
    rw [← Real.cos_two_mul', show (2 * (π / 8) : ℝ) = π / 4 by ring, Real.cos_pi_div_four]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hfac : (Real.cos (π / 8) - (Real.sqrt 2 + 1) * Real.sin (π / 8)) *
      (Real.cos (π / 8) + (Real.sqrt 2 - 1) * Real.sin (π / 8)) = 0 := by
    linear_combination hc2s2 - h2sc - Real.sin (π / 8) ^ 2 * hsq2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
    (ne_of_gt (by nlinarith [Real.sqrt_nonneg 2, hsq2])))

private lemma sinRatio₁_add_four (k : ℕ) : sinRatio₁ (k + 4) = -sinRatio₁ k := by
  dsimp only [sinRatio₁]; rw [show (2 * ((k + 4 : ℕ) : ℂ) + 1) * (π / 8) =
    (2 * (k : ℂ) + 1) * (π / 8) + π by push_cast; ring, Complex.sin_add_pi, neg_div]
private lemma sinRatio₃_add_four (k : ℕ) : sinRatio₃ (k + 4) = -sinRatio₃ k := by
  dsimp only [sinRatio₃]; rw [show (2 * ((k + 4 : ℕ) : ℂ) + 1) * (3 * π / 8) =
    ((2 * (k : ℂ) + 1) * (3 * π / 8) + π) + 2 * π by push_cast; ring,
    Complex.sin_add_two_pi, Complex.sin_add_pi, neg_div]
private lemma periodic_eight_of_add_four {f : ℕ → ℂ} (hf : ∀ k, f (k + 4) = -f k) (l r : ℕ) :
    f (8 * l + r) = f r := by
  induction l with
  | zero => simp
  | succ l ih => rw [show 8 * (l + 1) + r = (8 * l + r + 4) + 4 by omega, hf, hf, neg_neg, ih]
private lemma coeffB₁_add_four (k : ℕ) : coeffB₁ (k + 4) = -coeffB₁ k := by
  rw [coeffB₁_eq_sinRatio, coeffB₁_eq_sinRatio, sinRatio₁_add_four, sinRatio₃_add_four]; ring
private lemma coeffB₂_add_four (k : ℕ) : coeffB₂ (k + 4) = -coeffB₂ k := by
  rw [coeffB₂_eq_sinRatio, coeffB₂_eq_sinRatio, sinRatio₁_add_four, sinRatio₃_add_four]; ring
private lemma coeffB₃_add_four (k : ℕ) : coeffB₃ (k + 4) = -coeffB₃ k := by
  rw [coeffB₃_eq_sinRatio, coeffB₃_eq_sinRatio, sinRatio₁_add_four, sinRatio₃_add_four]; ring

private lemma sinRatio_base :
    sinRatio₁ 0 = 1 ∧ sinRatio₃ 0 = 1 ∧
      sinRatio₁ 1 = (Real.sqrt 2 : ℂ) + 1 ∧ sinRatio₃ 1 = 1 - (Real.sqrt 2 : ℂ) ∧
      sinRatio₁ 2 = (Real.sqrt 2 : ℂ) + 1 ∧ sinRatio₃ 2 = 1 - (Real.sqrt 2 : ℂ) ∧
      sinRatio₁ 3 = 1 ∧ sinRatio₃ 3 = 1 := by
  have hs3_eq : Complex.sin (3 * π / 8) = ((Real.sqrt 2 : ℂ) + 1) * Complex.sin (π / 8) := by
    have hr : Real.sin (3 * π / 8) = (Real.sqrt 2 + 1) * Real.sin (π / 8) := by
      rw [show (3 * π / 8 : ℝ) = π / 2 - π / 8 by ring, Real.sin_pi_div_two_sub,
        cos_pi_div_eight_eq_mul_sin]
    simpa only [Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_ofNat] using congrArg (fun x : ℝ ↦ (x : ℂ)) hr
  have hs1_eq : -Complex.sin (π / 8) = (1 - (Real.sqrt 2 : ℂ)) * Complex.sin (3 * π / 8) := by
    have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
    rw [hs3_eq]; linear_combination Complex.sin (π / 8) * hsq
  refine ⟨by dsimp [sinRatio₁]; simp [div_self csin_pi_div_eight_ne_zero],
    by dsimp [sinRatio₃]; simp [div_self csin_three_pi_div_eight_ne_zero], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [sinRatio₁]; rw [show (2 * (1 : ℕ) + 1 : ℂ) * (π / 8) = 3 * π / 8 by push_cast; ring,
      hs3_eq, mul_div_cancel_right₀ _ csin_pi_div_eight_ne_zero]
  · dsimp only [sinRatio₃]; rw [show (2 * (1 : ℕ) + 1 : ℂ) * (3 * π / 8) = π / 8 + π by
      push_cast; ring, Complex.sin_add_pi, hs1_eq,
      mul_div_cancel_right₀ _ csin_three_pi_div_eight_ne_zero]
  · dsimp only [sinRatio₁]; rw [show (2 * (2 : ℕ) + 1 : ℂ) * (π / 8) = π - 3 * π / 8 by
      push_cast; ring, Complex.sin_pi_sub, hs3_eq,
      mul_div_cancel_right₀ _ csin_pi_div_eight_ne_zero]
  · dsimp only [sinRatio₃]; rw [show (2 * (2 : ℕ) + 1 : ℂ) * (3 * π / 8) = -(π / 8) + 2 * π by
      push_cast; ring, Complex.sin_add_two_pi, Complex.sin_neg, hs1_eq,
      mul_div_cancel_right₀ _ csin_three_pi_div_eight_ne_zero]
  · dsimp only [sinRatio₁]; rw [show (2 * (3 : ℕ) + 1 : ℂ) * (π / 8) = π - π / 8 by push_cast; ring,
      Complex.sin_pi_sub, div_self csin_pi_div_eight_ne_zero]
  · dsimp only [sinRatio₃]; rw [show (2 * (3 : ℕ) + 1 : ℂ) * (3 * π / 8) =
      (π - 3 * π / 8) + 2 * π by push_cast; ring, Complex.sin_add_two_pi, Complex.sin_pi_sub,
      div_self csin_three_pi_div_eight_ne_zero]

private lemma mod_eight_table_of_base {f : ℕ → ℂ} (hf : ∀ k, f (k + 4) = -f k)
    {v0 v1 v2 v3 v4 v5 v6 v7 : ℂ} (h0 : f 0 = v0) (h1 : f 1 = v1) (h2 : f 2 = v2) (h3 : f 3 = v3)
    (h4 : -v0 = v4) (h5 : -v1 = v5) (h6 : -v2 = v6) (h7 : -v3 = v7) (l : ℕ) :
    f (8 * l) = v0 ∧ f (8 * l + 1) = v1 ∧ f (8 * l + 2) = v2 ∧ f (8 * l + 3) = v3 ∧
      f (8 * l + 4) = v4 ∧ f (8 * l + 5) = v5 ∧ f (8 * l + 6) = v6 ∧ f (8 * l + 7) = v7 := by
  have hp := periodic_eight_of_add_four hf l
  exact ⟨by simpa [h0] using hp 0, by rw [hp 1, h1], by rw [hp 2, h2], by rw [hp 3, h3],
    by rw [hp 4, hf 0, h0, h4], by rw [hp 5, hf 1, h1, h5],
    by rw [hp 6, hf 2, h2, h6], by rw [hp 7, hf 3, h3, h7]⟩

/-- Complete residue-class evaluation table of `coeffB₁ (8 * l + r)` for $0 \le r \le 7$. -/
theorem coeffB₁_mod_eight (l : ℕ) :
    coeffB₁ (8 * l) = 0 ∧ coeffB₁ (8 * l + 1) = 2 * (Real.sqrt 2 : ℂ) ∧
      coeffB₁ (8 * l + 2) = 2 * (Real.sqrt 2 : ℂ) ∧ coeffB₁ (8 * l + 3) = 0 ∧
      coeffB₁ (8 * l + 4) = 0 ∧ coeffB₁ (8 * l + 5) = -2 * (Real.sqrt 2 : ℂ) ∧
      coeffB₁ (8 * l + 6) = -2 * (Real.sqrt 2 : ℂ) ∧ coeffB₁ (8 * l + 7) = 0 := by
  obtain ⟨h01, h03, h11, h13, h21, h23, h31, h33⟩ := sinRatio_base
  exact mod_eight_table_of_base coeffB₁_add_four
    (by rw [coeffB₁_eq_sinRatio, h01, h03]; ring) (by rw [coeffB₁_eq_sinRatio, h11, h13]; ring)
    (by rw [coeffB₁_eq_sinRatio, h21, h23]; ring) (by rw [coeffB₁_eq_sinRatio, h31, h33]; ring)
    (by ring) (by ring) (by ring) (by ring) l

/-- Complete residue-class evaluation table of `coeffB₂ (8 * l + r)` for $0 \le r \le 7$. -/
theorem coeffB₂_mod_eight (l : ℕ) :
    coeffB₂ (8 * l) = 2 * (Real.sqrt 2 : ℂ) ∧ coeffB₂ (8 * l + 1) = 0 ∧
      coeffB₂ (8 * l + 2) = 0 ∧ coeffB₂ (8 * l + 3) = 2 * (Real.sqrt 2 : ℂ) ∧
      coeffB₂ (8 * l + 4) = -2 * (Real.sqrt 2 : ℂ) ∧ coeffB₂ (8 * l + 5) = 0 ∧
      coeffB₂ (8 * l + 6) = 0 ∧ coeffB₂ (8 * l + 7) = -2 * (Real.sqrt 2 : ℂ) := by
  obtain ⟨h01, h03, h11, h13, h21, h23, h31, h33⟩ := sinRatio_base
  exact mod_eight_table_of_base coeffB₂_add_four
    (by rw [coeffB₂_eq_sinRatio, h01, h03, beta₁_def, beta₃_def]; ring)
    (by rw [coeffB₂_eq_sinRatio, h11, h13, beta₁_def, beta₃_def]; ring)
    (by rw [coeffB₂_eq_sinRatio, h21, h23, beta₁_def, beta₃_def]; ring)
    (by rw [coeffB₂_eq_sinRatio, h31, h33, beta₁_def, beta₃_def]; ring)
    (by ring) (by ring) (by ring) (by ring) l

/-- Complete residue-class evaluation table of `coeffB₃ (8 * l + r)` for $0 \le r \le 7$. -/
theorem coeffB₃_mod_eight (l : ℕ) :
    coeffB₃ (8 * l) = 2 * (Real.sqrt 2 : ℂ) ∧ coeffB₃ (8 * l + 1) = 2 * (Real.sqrt 2 : ℂ) ∧
      coeffB₃ (8 * l + 2) = 2 * (Real.sqrt 2 : ℂ) ∧ coeffB₃ (8 * l + 3) = 2 * (Real.sqrt 2 : ℂ) ∧
      coeffB₃ (8 * l + 4) = -2 * (Real.sqrt 2 : ℂ) ∧ coeffB₃ (8 * l + 5) = -2 * (Real.sqrt 2 : ℂ) ∧
      coeffB₃ (8 * l + 6) = -2 * (Real.sqrt 2 : ℂ) ∧
      coeffB₃ (8 * l + 7) = -2 * (Real.sqrt 2 : ℂ) := by
  obtain ⟨h01, h03, h11, h13, h21, h23, h31, h33⟩ := sinRatio_base
  exact mod_eight_table_of_base coeffB₃_add_four
    (by rw [coeffB₃_eq_sinRatio, h01, h03, beta₁_def, beta₃_def]; ring)
    (by rw [coeffB₃_eq_sinRatio, h11, h13, beta₁_def, beta₃_def]; ring)
    (by rw [coeffB₃_eq_sinRatio, h21, h23, beta₁_def, beta₃_def]; ring)
    (by rw [coeffB₃_eq_sinRatio, h31, h33, beta₁_def, beta₃_def]; ring)
    (by ring) (by ring) (by ring) (by ring) l

end TrigCoeffs

/-! ### Mod-8 bilateral dissection and proof equations `\eqref{fab1}`--`\eqref{3.1.14}` -/

section DissectionAndProofSteps

private lemma norm_pow_lt_one_of_pos {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ‖q ^ n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn

/-- Specialization $f(-q^2, -q^{14}) = f(q^{20}, q^{44}) - q^2 f(q^{12}, q^{52})$ ($\|q\| < 1$). -/
theorem ramanujanF_neg_sq_fourteen {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanF (-(q ^ 2)) (-(q ^ 14)) =
      ramanujanF (q ^ 20) (q ^ 44) - q ^ 2 * ramanujanF (q ^ 12) (q ^ 52) := by
  rcases eq_or_ne q 0 with rfl | hq0; · simp
  have h := ramanujanF_neg_neg (γ := q ^ 2) (δ := q ^ 14)
    (by rw [show q ^ 2 * q ^ 14 = q ^ 16 by ring]; exact norm_pow_lt_one_of_pos hq (by norm_num))
    (pow_ne_zero 2 hq0)
  rwa [show (q ^ 2) ^ 3 * q ^ 14 = q ^ 20 by ring, show q ^ 2 * (q ^ 14) ^ 3 = q ^ 44 by ring,
    show q ^ 14 / q ^ 2 = q ^ 12 by field_simp [hq0],
    show (q ^ 2) ^ 5 * (q ^ 14) ^ 3 = q ^ 52 by ring] at h

/-- Specialization $f(-q^6, -q^{10}) = f(q^{28}, q^{36}) - q^6 f(q^4, q^{60})$ ($\|q\| < 1$). -/
theorem ramanujanF_neg_six_ten {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanF (-(q ^ 6)) (-(q ^ 10)) =
      ramanujanF (q ^ 28) (q ^ 36) - q ^ 6 * ramanujanF (q ^ 4) (q ^ 60) := by
  rcases eq_or_ne q 0 with rfl | hq0; · simp
  have h := ramanujanF_neg_neg (γ := q ^ 6) (δ := q ^ 10)
    (by rw [show q ^ 6 * q ^ 10 = q ^ 16 by ring]; exact norm_pow_lt_one_of_pos hq (by norm_num))
    (pow_ne_zero 6 hq0)
  rwa [show (q ^ 6) ^ 3 * q ^ 10 = q ^ 28 by ring, show q ^ 6 * (q ^ 10) ^ 3 = q ^ 36 by ring,
    show q ^ 10 / q ^ 6 = q ^ 4 by field_simp [hq0],
    show (q ^ 6) ^ 5 * (q ^ 10) ^ 3 = q ^ 60 by ring] at h

private lemma linear_comb_gamma₁_gamma₃_eq_tsum {τ : ℂ} (hτ : 0 < τ.im) (a₁ a₃ : ℂ) :
    Summable (fun k : ℕ ↦ (-1 : ℂ) ^ k * (a₁ * sinRatio₁ k + a₃ * sinRatio₃ k) *
        cexp (2 * π * I * τ * ((2 * k + 1 : ℂ) ^ 2 / 8))) ∧
      a₁ * gamma₁ (qParam τ) + a₃ * gamma₃ (qParam τ) =
        cexp (-2 * π * I * τ / 12) / _root_.ModularForm.eta τ *
          ∑' k : ℕ, (-1 : ℂ) ^ k * (a₁ * sinRatio₁ k + a₃ * sinRatio₃ k) *
            cexp (2 * π * I * τ * ((2 * k + 1 : ℂ) ^ 2 / 8)) := by
  have hs1 := (summable_norm_jacobiTheta₁ hτ (π / 8)).of_norm
  have hs3 := (summable_norm_jacobiTheta₁ hτ (3 * π / 8)).of_norm
  have hcomb := (hs1.mul_left (a₁ / Complex.sin (π / 8))).add
    (hs3.mul_left (a₃ / Complex.sin (3 * π / 8)))
  have hterm : ∀ k : ℕ, a₁ / Complex.sin (π / 8) *
        ((-1 : ℂ) ^ k * cexp (2 * π * I * τ * ((2 * k + 1 : ℂ) ^ 2 / 8)) *
          Complex.sin ((2 * k + 1 : ℂ) * (π / 8))) +
      a₃ / Complex.sin (3 * π / 8) *
        ((-1 : ℂ) ^ k * cexp (2 * π * I * τ * ((2 * k + 1 : ℂ) ^ 2 / 8)) *
          Complex.sin ((2 * k + 1 : ℂ) * (3 * π / 8))) =
      (-1 : ℂ) ^ k * (a₁ * sinRatio₁ k + a₃ * sinRatio₃ k) *
        cexp (2 * π * I * τ * ((2 * k + 1 : ℂ) ^ 2 / 8)) := fun k ↦ by
    dsimp only [sinRatio₁, sinRatio₃]; ring
  refine ⟨hcomb.congr hterm, ?_⟩
  rw [(hcomb.hasSum.congr_fun fun k ↦ (hterm k).symm).tsum_eq,
    (hs1.mul_left _).tsum_add (hs3.mul_left _), tsum_mul_left, tsum_mul_left,
    gamma₁_eq_jacobiTheta₁_div_eta hτ, gamma₃_eq_jacobiTheta₁_div_eta hτ,
    jacobiTheta₁_def (π / 8) τ, jacobiTheta₁_def (3 * π / 8) τ]
  field_simp [eta_ne_zero_of_im_pos hτ, csin_pi_div_eight_ne_zero, csin_three_pi_div_eight_ne_zero]
  ring_nf

private lemma summable_coeff_tsum {τ : ℂ} (hτ : 0 < τ.im) (B : ℕ → ℂ) (a₁ a₃ : ℂ)
    (hB : ∀ k, a₁ * sinRatio₁ k + a₃ * sinRatio₃ k = B k) :
    Summable fun k : ℕ ↦ (-1 : ℂ) ^ k * B k * cexp (2 * π * I * τ * ((2 * k + 1 : ℂ) ^ 2 / 8)) :=
  (linear_comb_gamma₁_gamma₃_eq_tsum hτ a₁ a₃).1.congr fun k ↦ by rw [hB k]

private lemma tsum_nat_mod_eight {g : ℕ → ℂ} (hg : Summable g) :
    (∑' k : ℕ, g k) = (∑' l : ℕ, g (8 * l)) + (∑' l : ℕ, g (8 * l + 1)) +
      (∑' l : ℕ, g (8 * l + 2)) + (∑' l : ℕ, g (8 * l + 3)) + (∑' l : ℕ, g (8 * l + 4)) +
      (∑' l : ℕ, g (8 * l + 5)) + (∑' l : ℕ, g (8 * l + 6)) + (∑' l : ℕ, g (8 * l + 7)) := by
  have hs : ∀ (a b : ℕ), a ≠ 0 → Summable fun n : ℕ ↦ g (a * n + b) := fun a b ha ↦
    hg.comp_injective (i := fun n ↦ a * n + b) fun x y hxy ↦ by
      dsimp only at hxy; exact mul_left_cancel₀ ha (by omega : a * x = a * y)
  have h2 : ∀ f : ℕ → ℂ, Summable f →
      (∑' n : ℕ, f n) = (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) := fun f hf ↦
    (tsum_even_add_odd
      ((hf.comp_injective (mul_right_injective₀ two_ne_zero)).congr fun _ ↦ rfl)
      ((hf.comp_injective (i := fun k ↦ 2 * k + 1) fun _ _ h ↦ by dsimp only at h; omega).congr
        fun _ ↦ rfl)).symm
  rw [h2 g hg, h2 (fun k ↦ g (2 * k)) (by simpa using hs 2 0 two_ne_zero),
    h2 (fun k ↦ g (2 * k + 1)) (hs 2 1 two_ne_zero)]
  simp only [show ∀ k : ℕ, 2 * (2 * k) = 4 * k by intro k; ring,
    show ∀ k : ℕ, 2 * (2 * k + 1) = 4 * k + 2 by intro k; ring, add_assoc]
  rw [h2 (fun k ↦ g (4 * k)) (by simpa using hs 4 0 (by norm_num)),
    h2 (fun k ↦ g (4 * k + 2)) (hs 4 2 (by norm_num)),
    h2 (fun k ↦ g (4 * k + 1)) (hs 4 1 (by norm_num)),
    h2 (fun k ↦ g (4 * k + 3)) (hs 4 3 (by norm_num))]
  simp only [show ∀ l : ℕ, 4 * (2 * l) = 8 * l by intro l; ring,
    show ∀ l : ℕ, 4 * (2 * l + 1) = 8 * l + 4 by intro l; ring, add_assoc]; ring

private lemma bilateral_sixteen_exp_eq_ramanujanF {τ : ℂ} (hτ : 0 < τ.im) {c a d : ℕ}
    (hca : 32 + 4 * c = a) (hcd : 4 * c + d = 32) :
    (∑' l : ℕ, cexp (2 * π * I * τ * ((16 * (l : ℂ) + c) ^ 2 / 8))) +
      (∑' l : ℕ, cexp (2 * π * I * τ * ((16 * (l : ℂ) + (16 - c : ℕ)) ^ 2 / 8))) =
      cexp (2 * π * I * τ * ((c : ℂ) ^ 2 / 8)) * ramanujanF (qParam τ ^ d) (qParam τ ^ a) := by
  have hc_lt : c ≤ 16 := by omega
  let q : ℂ := qParam τ
  let fint : ℤ → ℂ := fun m ↦ cexp (2 * π * I * τ * ((16 * (m : ℂ) + c) ^ 2 / 8))
  have hqa_qd : ‖q ^ a * q ^ d‖ < 1 := by
    rw [← pow_add]; exact norm_pow_lt_one_of_pos (qParam_pos_im hτ) (by omega)
  have hterm : ∀ m : ℤ, fint m = cexp (2 * π * I * τ * ((c : ℂ) ^ 2 / 8)) *
      ((q ^ a) ^ (m * (m + 1) / 2) * (q ^ d) ^ (m * (m - 1) / 2)) := fun m ↦ by
    have h1 := Int.mul_ediv_cancel' (show (2 : ℤ) ∣ m * (m + 1) by
      rw [mul_comm]; simpa using (Int.even_mul_pred_self (m + 1)).two_dvd)
    have h2 := Int.mul_ediv_cancel' (Int.even_mul_pred_self m).two_dvd
    have hid : (a : ℤ) * (m * (m + 1) / 2) + (d : ℤ) * (m * (m - 1) / 2) =
        32 * m ^ 2 + 4 * (c : ℤ) * m := by
      rw [show (a : ℤ) = 32 + 4 * (c : ℤ) by exact_mod_cast hca.symm,
        show (d : ℤ) = 32 - 4 * (c : ℤ) by omega]; nlinarith
    dsimp only [fint, q]; rw [qParam_def, show ((16 * (m : ℂ) + c) ^ 2 / 8 : ℂ) = (c : ℂ) ^ 2 / 8 +
        (((a : ℤ) * (m * (m + 1) / 2) + (d : ℤ) * (m * (m - 1) / 2) : ℤ) : ℂ) by
      rw [hid]; push_cast; ring, mul_add, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add]
    exact congrArg cexp (by push_cast; ring)
  have hs_int : Summable fint :=
    ((summable_ramanujanF hqa_qd).mul_left
      (cexp (2 * π * I * τ * ((c : ℂ) ^ 2 / 8)))).congr fun m ↦ (hterm m).symm
  have hpos_eq : ∀ l : ℕ, fint l = cexp (2 * π * I * τ * ((16 * (l : ℂ) + c) ^ 2 / 8)) := fun l ↦ by
    dsimp only [fint]; rw [Int.cast_natCast]
  have hneg_eq : ∀ l : ℕ, fint (-(l + 1 : ℤ)) =
      cexp (2 * π * I * τ * ((16 * (l : ℂ) + (16 - c : ℕ)) ^ 2 / 8)) := fun l ↦ by
    dsimp only [fint]; refine congrArg cexp ?_; rw [Nat.cast_sub hc_lt]; push_cast; ring
  have hs_pos := (hs_int.comp_injective (i := Nat.cast) Nat.cast_injective).congr hpos_eq
  have hs_neg := (hs_int.comp_injective (i := fun l : ℕ ↦ -(l + 1 : ℤ)) fun _ _ h ↦ by
    dsimp only at h; omega).congr hneg_eq
  have hpair := hs_int.hasSum.nat_add_neg_add_one.congr_fun fun l ↦ by rw [hpos_eq l, hneg_eq l]
  rw [(hs_pos.hasSum.add hs_neg.hasSum).unique hpair, tsum_congr hterm, tsum_mul_left,
    ← ramanujanF_def, ramanujanF_symm (q ^ a) (q ^ d)]

private lemma tsum_antiperiodic_eight {τ : ℂ} (hτ : 0 < τ.im) {B : ℕ → ℂ}
    (hs : Summable fun k : ℕ ↦
      (-1 : ℂ) ^ k * B k * cexp (2 * π * I * τ * ((2 * k + 1 : ℂ) ^ 2 / 8)))
    (hp : ∀ l r, B (8 * l + r) = B r) (ha : ∀ r, B (r + 4) = -B r)
    (hsym03 : B 3 = B 0) (hsym12 : B 2 = B 1) :
    (∑' k : ℕ, (-1 : ℂ) ^ k * B k * cexp (2 * π * I * τ * ((2 * k + 1 : ℂ) ^ 2 / 8))) =
      cexp (2 * π * I * τ / 8) *
        (B 0 * ramanujanF (qParam τ ^ 28) (qParam τ ^ 36) -
          B 1 * qParam τ * ramanujanF (qParam τ ^ 20) (qParam τ ^ 44) +
          B 2 * qParam τ ^ 3 * ramanujanF (qParam τ ^ 12) (qParam τ ^ 52) -
          B 3 * qParam τ ^ 6 * ramanujanF (qParam τ ^ 4) (qParam τ ^ 60)) := by
  have hsign : ∀ (l r : ℕ), (-1 : ℂ) ^ (8 * l + r) = (-1 : ℂ) ^ r := fun l r ↦ by
    rw [pow_add, show 8 * l = 2 * (4 * l) by ring, pow_mul, neg_one_sq, one_pow, one_mul]
  have hrew : ∀ r : ℕ, (∑' l : ℕ, (-1 : ℂ) ^ (8 * l + r) * B (8 * l + r) *
        cexp (2 * π * I * τ * ((2 * ((8 * l + r : ℕ) : ℂ) + 1) ^ 2 / 8))) =
      ((-1 : ℂ) ^ r * B r) *
        ∑' l : ℕ, cexp (2 * π * I * τ * ((16 * (l : ℂ) + (2 * r + 1 : ℕ)) ^ 2 / 8)) := fun r ↦ by
    rw [← tsum_mul_left]; refine tsum_congr fun l ↦ ?_
    rw [hsign l r, hp l r, show (2 * ((8 * l + r : ℕ) : ℂ) + 1) =
      16 * (l : ℂ) + ((2 * r + 1 : ℕ) : ℂ) by push_cast; ring]
  rw [tsum_nat_mod_eight hs, show (∑' l : ℕ, (-1 : ℂ) ^ (8 * l) * B (8 * l) *
        cexp (2 * π * I * τ * ((2 * ((8 * l : ℕ) : ℂ) + 1) ^ 2 / 8))) =
      B 0 * ∑' l : ℕ, cexp (2 * π * I * τ * ((16 * (l : ℂ) + (1 : ℕ)) ^ 2 / 8)) by
      simpa using hrew 0, hrew 1, hrew 2, hrew 3, hrew 4, hrew 5, hrew 6, hrew 7,
    ha 0, ha 1, ha 2, ha 3, hsym03, hsym12]
  have hb1 := bilateral_sixteen_exp_eq_ramanujanF hτ (c := 1) (a := 36) (d := 28)
    (by norm_num) (by norm_num)
  have hb3 := bilateral_sixteen_exp_eq_ramanujanF hτ (c := 3) (a := 44) (d := 20)
    (by norm_num) (by norm_num)
  have hb5 := bilateral_sixteen_exp_eq_ramanujanF hτ (c := 5) (a := 52) (d := 12)
    (by norm_num) (by norm_num)
  have hb7 := bilateral_sixteen_exp_eq_ramanujanF hτ (c := 7) (a := 60) (d := 4)
    (by norm_num) (by norm_num)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at hb1 hb3 hb5 hb7 ⊢
  have hexp (c m : ℕ) (hcm : c ^ 2 = 1 + 8 * m) :
      cexp (2 * π * I * τ * (((c : ℕ) : ℂ) ^ 2 / 8)) =
        cexp (2 * π * I * τ / 8) * qParam τ ^ m := by
    rw [qParam_def, ← Complex.exp_nat_mul, ← Complex.exp_add,
      show (((c : ℕ) : ℂ) ^ 2) = (((c ^ 2 : ℕ) : ℂ)) by push_cast; ring, hcm]
    exact congrArg cexp (by push_cast; ring)
  rw [hexp 1 0 (by norm_num), pow_zero, mul_one] at hb1
  rw [hexp 3 1 (by norm_num), pow_one] at hb3
  rw [hexp 5 3 (by norm_num)] at hb5; rw [hexp 7 6 (by norm_num)] at hb7
  linear_combination B 0 * hb1 - B 1 * hb3 + B 1 * hb5 - B 0 * hb7

/-- Theta-series expansion of $\Gamma_1(q(\tau)) - \Gamma_3(q(\tau))$ via `coeffB₁`. -/
theorem gamma₁_sub_gamma₃_eq_tsum {τ : ℂ} (hτ : 0 < τ.im) :
    gamma₁ (qParam τ) - gamma₃ (qParam τ) = cexp (-2 * π * I * τ / 12) / _root_.ModularForm.eta τ *
      ∑' k : ℕ, (-1 : ℂ) ^ k * coeffB₁ k * cexp (2 * π * I * τ * ((2 * k + 1 : ℂ) ^ 2 / 8)) := by
  have h := (linear_comb_gamma₁_gamma₃_eq_tsum hτ 1 (-1)).2
  rw [one_mul, neg_one_mul, ← sub_eq_add_neg] at h
  exact h.trans (congrArg (_ * ·) (tsum_congr fun k ↦ by rw [coeffB₁_eq_sinRatio]; ring))

/-- Dissected `ramanujanF` evaluation of the `coeffB₁` theta series for $\mathrm{Im}(\tau) > 0$. -/
theorem tsum_coeffB₁_eq {τ : ℂ} (hτ : 0 < τ.im) :
    (∑' k : ℕ, (-1 : ℂ) ^ k * coeffB₁ k * cexp (2 * π * I * τ * ((2 * k + 1 : ℂ) ^ 2 / 8))) =
      2 * (Real.sqrt 2 : ℂ) * cexp (2 * π * I * τ * (9 / 8)) *
        (qParam τ ^ 2 * ramanujanF (qParam τ ^ 12) (qParam τ ^ 52) -
          ramanujanF (qParam τ ^ 20) (qParam τ ^ 44)) := by
  have hs := summable_coeff_tsum hτ coeffB₁ 1 (-1) fun k ↦ by rw [coeffB₁_eq_sinRatio]; ring
  obtain ⟨hb0, hb1, hb2, hb3, _, _, _, _⟩ := coeffB₁_mod_eight 0
  simp only [mul_zero, zero_add] at hb0 hb1 hb2 hb3
  rw [tsum_antiperiodic_eight hτ hs (periodic_eight_of_add_four coeffB₁_add_four) coeffB₁_add_four
      (hb3.trans hb0.symm) (hb2.trans hb1.symm), hb0, hb1, hb2, hb3,
    show cexp (2 * π * I * τ * (9 / 8)) = cexp (2 * π * I * τ / 8) * qParam τ by
      rw [qParam_def, ← Complex.exp_add]; exact congrArg cexp (by ring)]; ring

/-- Closed-form `coeffB₁` theta series via $f(-q^2, -q^{14})$ (repaired minus sign). -/
theorem tsum_coeffB₁_eq_ramanujanF {τ : ℂ} (hτ : 0 < τ.im) :
    (∑' k : ℕ, (-1 : ℂ) ^ k * coeffB₁ k * cexp (2 * π * I * τ * ((2 * k + 1 : ℂ) ^ 2 / 8))) =
      -2 * (Real.sqrt 2 : ℂ) * cexp (2 * π * I * τ * (9 / 8)) *
        ramanujanF (-(qParam τ ^ 2)) (-(qParam τ ^ 14)) := by
  rw [tsum_coeffB₁_eq hτ, ramanujanF_neg_sq_fourteen (qParam_pos_im hτ)]; ring

/-- Repaired difference identity $\Gamma_1(q) - \Gamma_3(q) =
-2\sqrt{2} q^{25/24} f(-q^2, -q^{14}) / \eta(\tau)$ on $\mathrm{Im}(\tau) > 0$. -/
theorem gamma₁_sub_gamma₃ {τ : ℂ} (hτ : 0 < τ.im) :
    gamma₁ (qParam τ) - gamma₃ (qParam τ) =
      -2 * (Real.sqrt 2 : ℂ) * cexp (2 * π * I * τ * (25 / 24)) / _root_.ModularForm.eta τ *
        ramanujanF (-(qParam τ ^ 2)) (-(qParam τ ^ 14)) := by
  rw [gamma₁_sub_gamma₃_eq_tsum hτ, tsum_coeffB₁_eq_ramanujanF hτ,
    show cexp (2 * π * I * τ * (25 / 24)) =
      cexp (-2 * π * I * τ / 12) * cexp (2 * π * I * τ * (9 / 8)) by
      rw [← Complex.exp_add]; exact congrArg cexp (by ring)]; ring

/-- Product-scaled difference identity for $\Gamma_1^2 \Gamma_2 \Gamma_3 -
\Gamma_1 \Gamma_2 \Gamma_3^2$ (repaired sign) on $\mathrm{Im}(\tau) > 0$. -/
theorem gamma₁_sq_gamma₂_gamma₃_sub {τ : ℂ} (hτ : 0 < τ.im) :
    gamma₁ (qParam τ) ^ 2 * gamma₂ (qParam τ) * gamma₃ (qParam τ) -
      gamma₁ (qParam τ) * gamma₂ (qParam τ) * gamma₃ (qParam τ) ^ 2 =
      -2 * (Real.sqrt 2 : ℂ) * cexp (2 * π * I * τ * (19 / 24)) * _root_.ModularForm.eta (8 * τ) /
        (_root_.ModularForm.eta τ * _root_.ModularForm.eta (2 * τ)) *
        ramanujanF (-(qParam τ ^ 2)) (-(qParam τ ^ 14)) := by
  calc _ = (gamma₁ (qParam τ) - gamma₃ (qParam τ)) *
          (gamma₁ (qParam τ) * gamma₂ (qParam τ) * gamma₃ (qParam τ)) := by ring
    _ = _ := by
      rw [gamma₁_sub_gamma₃ hτ, gamma₁_mul_gamma₂_mul_gamma₃ hτ, ← div_div,
        show cexp (2 * π * I * τ * (19 / 24)) =
          cexp (2 * π * I * τ * (25 / 24)) * cexp (-2 * π * I * τ / 4) by
          rw [← Complex.exp_add]; exact congrArg cexp (by ring)]; ring

/-- Series expansion of $(1 + \beta_3)\Gamma_3(q) - (1 + \beta_1)\Gamma_1(q)$ via `coeffB₂`. -/
theorem one_add_beta₃_gamma₃_sub_eq_tsum {τ : ℂ} (hτ : 0 < τ.im) :
    (1 + beta₃) * gamma₃ (qParam τ) - (1 + beta₁) * gamma₁ (qParam τ) =
      cexp (-2 * π * I * τ / 12) / _root_.ModularForm.eta τ *
        ∑' k : ℕ, (-1 : ℂ) ^ k * coeffB₂ k * cexp (2 * π * I * τ * ((2 * k + 1 : ℂ) ^ 2 / 8)) := by
  have h := (linear_comb_gamma₁_gamma₃_eq_tsum hτ (-(1 + beta₁)) (1 + beta₃)).2
  rw [show -(1 + beta₁) * gamma₁ (qParam τ) + (1 + beta₃) * gamma₃ (qParam τ) =
    (1 + beta₃) * gamma₃ (qParam τ) - (1 + beta₁) * gamma₁ (qParam τ) by ring] at h
  exact h.trans (congrArg (_ * ·) (tsum_congr fun k ↦ by rw [coeffB₂_eq_sinRatio]; ring))

/-- Dissected `ramanujanF` evaluation of the `coeffB₂` theta series for $\mathrm{Im}(\tau) > 0$. -/
theorem tsum_coeffB₂_eq {τ : ℂ} (hτ : 0 < τ.im) :
    (∑' k : ℕ, (-1 : ℂ) ^ k * coeffB₂ k * cexp (2 * π * I * τ * ((2 * k + 1 : ℂ) ^ 2 / 8))) =
      2 * (Real.sqrt 2 : ℂ) * cexp (2 * π * I * τ / 8) *
        (ramanujanF (qParam τ ^ 28) (qParam τ ^ 36) -
          qParam τ ^ 6 * ramanujanF (qParam τ ^ 4) (qParam τ ^ 60)) := by
  have hs := summable_coeff_tsum hτ coeffB₂ (-(1 + beta₁)) (1 + beta₃) fun k ↦ by
    rw [coeffB₂_eq_sinRatio]; ring
  obtain ⟨hb0, hb1, hb2, hb3, _, _, _, _⟩ := coeffB₂_mod_eight 0
  simp only [mul_zero, zero_add] at hb0 hb1 hb2 hb3
  rw [tsum_antiperiodic_eight hτ hs (periodic_eight_of_add_four coeffB₂_add_four) coeffB₂_add_four
      (hb3.trans hb0.symm) (hb2.trans hb1.symm), hb0, hb1, hb2, hb3]; ring

/-- Closed-form `coeffB₂` theta series via $f(-q^6, -q^{10})$ on $\mathrm{Im}(\tau) > 0$. -/
theorem tsum_coeffB₂_eq_ramanujanF {τ : ℂ} (hτ : 0 < τ.im) :
    (∑' k : ℕ, (-1 : ℂ) ^ k * coeffB₂ k * cexp (2 * π * I * τ * ((2 * k + 1 : ℂ) ^ 2 / 8))) =
      2 * (Real.sqrt 2 : ℂ) * cexp (2 * π * I * τ / 8) *
        ramanujanF (-(qParam τ ^ 6)) (-(qParam τ ^ 10)) := by
  rw [tsum_coeffB₂_eq hτ, ramanujanF_neg_six_ten (qParam_pos_im hτ)]

/-- Difference identity $(1 + \beta_3)\Gamma_3(q) - (1 + \beta_1)\Gamma_1(q) =
2\sqrt{2} q^{1/24} f(-q^6, -q^{10}) / \eta(\tau)$ on $\mathrm{Im}(\tau) > 0$. -/
theorem one_add_beta₃_gamma₃_sub {τ : ℂ} (hτ : 0 < τ.im) :
    (1 + beta₃) * gamma₃ (qParam τ) - (1 + beta₁) * gamma₁ (qParam τ) =
      2 * (Real.sqrt 2 : ℂ) * cexp (2 * π * I * τ / 24) / _root_.ModularForm.eta τ *
        ramanujanF (-(qParam τ ^ 6)) (-(qParam τ ^ 10)) := by
  rw [one_add_beta₃_gamma₃_sub_eq_tsum hτ, tsum_coeffB₂_eq_ramanujanF hτ,
    show cexp (2 * π * I * τ / 24) = cexp (-2 * π * I * τ / 12) * cexp (2 * π * I * τ / 8) by
      rw [← Complex.exp_add]; exact congrArg cexp (by ring)]; ring

/-- Product-scaled identity for $(1 + \beta_3)\Gamma_1 \Gamma_2 \Gamma_3^2 -
(1 + \beta_1)\Gamma_1^2 \Gamma_2 \Gamma_3$ on $\mathrm{Im}(\tau) > 0$. -/
theorem one_add_beta₃_gamma₁_gamma₂_gamma₃_sq_sub {τ : ℂ} (hτ : 0 < τ.im) :
    (1 + beta₃) * gamma₁ (qParam τ) * gamma₂ (qParam τ) * gamma₃ (qParam τ) ^ 2 -
      (1 + beta₁) * gamma₁ (qParam τ) ^ 2 * gamma₂ (qParam τ) * gamma₃ (qParam τ) =
      2 * (Real.sqrt 2 : ℂ) * cexp (-2 * π * I * τ * (5 / 24)) * _root_.ModularForm.eta (8 * τ) /
        (_root_.ModularForm.eta τ * _root_.ModularForm.eta (2 * τ)) *
        ramanujanF (-(qParam τ ^ 6)) (-(qParam τ ^ 10)) := by
  calc _ = ((1 + beta₃) * gamma₃ (qParam τ) - (1 + beta₁) * gamma₁ (qParam τ)) *
          (gamma₁ (qParam τ) * gamma₂ (qParam τ) * gamma₃ (qParam τ)) := by ring
    _ = _ := by
      rw [one_add_beta₃_gamma₃_sub hτ, gamma₁_mul_gamma₂_mul_gamma₃ hτ, ← div_div,
        show cexp (-2 * π * I * τ * (5 / 24)) =
          cexp (2 * π * I * τ / 24) * cexp (-2 * π * I * τ / 4) by
          rw [← Complex.exp_add]; exact congrArg cexp (by ring)]; ring

/-- Theta-series expansion of $\beta_3\Gamma_3(q) - \beta_1\Gamma_1(q)$ via `coeffB₃`. -/
theorem beta₃_gamma₃_sub_beta₁_gamma₁_eq_tsum {τ : ℂ} (hτ : 0 < τ.im) :
    beta₃ * gamma₃ (qParam τ) - beta₁ * gamma₁ (qParam τ) =
      cexp (-2 * π * I * τ / 12) / _root_.ModularForm.eta τ *
        ∑' k : ℕ, (-1 : ℂ) ^ k * coeffB₃ k * cexp (2 * π * I * τ * ((2 * k + 1 : ℂ) ^ 2 / 8)) := by
  have h := (linear_comb_gamma₁_gamma₃_eq_tsum hτ (-beta₁) beta₃).2
  rw [show -beta₁ * gamma₁ (qParam τ) + beta₃ * gamma₃ (qParam τ) =
    beta₃ * gamma₃ (qParam τ) - beta₁ * gamma₁ (qParam τ) by ring] at h
  exact h.trans (congrArg (_ * ·) (tsum_congr fun k ↦ by rw [coeffB₃_eq_sinRatio]; ring))

/-- Dissected `ramanujanF` evaluation of the `coeffB₃` theta series for $\mathrm{Im}(\tau) > 0$. -/
theorem tsum_coeffB₃_eq {τ : ℂ} (hτ : 0 < τ.im) :
    (∑' k : ℕ, (-1 : ℂ) ^ k * coeffB₃ k * cexp (2 * π * I * τ * ((2 * k + 1 : ℂ) ^ 2 / 8))) =
      2 * (Real.sqrt 2 : ℂ) * cexp (2 * π * I * τ / 8) *
        (ramanujanF (qParam τ ^ 28) (qParam τ ^ 36) -
          qParam τ * ramanujanF (qParam τ ^ 20) (qParam τ ^ 44) +
          qParam τ ^ 3 * ramanujanF (qParam τ ^ 12) (qParam τ ^ 52) -
          qParam τ ^ 6 * ramanujanF (qParam τ ^ 4) (qParam τ ^ 60)) := by
  have hs := summable_coeff_tsum hτ coeffB₃ (-beta₁) beta₃ fun k ↦ by rw [coeffB₃_eq_sinRatio]; ring
  obtain ⟨hb0, hb1, hb2, hb3, _, _, _, _⟩ := coeffB₃_mod_eight 0
  simp only [mul_zero, zero_add] at hb0 hb1 hb2 hb3
  rw [tsum_antiperiodic_eight hτ hs (periodic_eight_of_add_four coeffB₃_add_four) coeffB₃_add_four
      (hb3.trans hb0.symm) (hb2.trans hb1.symm), hb0, hb1, hb2, hb3]; ring

/-- Closed-form `coeffB₃` theta series via $f(-q^6, -q^{10}) - q f(-q^2, -q^{14})$. -/
theorem tsum_coeffB₃_eq_ramanujanF {τ : ℂ} (hτ : 0 < τ.im) :
    (∑' k : ℕ, (-1 : ℂ) ^ k * coeffB₃ k * cexp (2 * π * I * τ * ((2 * k + 1 : ℂ) ^ 2 / 8))) =
      2 * (Real.sqrt 2 : ℂ) * cexp (2 * π * I * τ / 8) *
        (ramanujanF (-(qParam τ ^ 6)) (-(qParam τ ^ 10)) -
          qParam τ * ramanujanF (-(qParam τ ^ 2)) (-(qParam τ ^ 14))) := by
  rw [tsum_coeffB₃_eq hτ, ramanujanF_neg_six_ten (qParam_pos_im hτ),
    ramanujanF_neg_sq_fourteen (qParam_pos_im hτ)]; ring

/-- Weighted difference identity for $\beta_3\Gamma_3(q) - \beta_1\Gamma_1(q)$ on $\mathbb{H}$. -/
theorem beta₃_gamma₃_sub_beta₁_gamma₁ {τ : ℂ} (hτ : 0 < τ.im) :
    beta₃ * gamma₃ (qParam τ) - beta₁ * gamma₁ (qParam τ) =
      2 * (Real.sqrt 2 : ℂ) * cexp (2 * π * I * τ / 24) / _root_.ModularForm.eta τ *
        (ramanujanF (-(qParam τ ^ 6)) (-(qParam τ ^ 10)) -
          qParam τ * ramanujanF (-(qParam τ ^ 2)) (-(qParam τ ^ 14))) := by
  rw [beta₃_gamma₃_sub_beta₁_gamma₁_eq_tsum hτ, tsum_coeffB₃_eq_ramanujanF hτ,
    show cexp (2 * π * I * τ / 24) = cexp (-2 * π * I * τ / 12) * cexp (2 * π * I * τ / 8) by
      rw [← Complex.exp_add]; exact congrArg cexp (by ring)]; ring

/-- Product-scaled weighted identity for $\beta_3\Gamma_1 \Gamma_2 \Gamma_3^2 -
\beta_1\Gamma_1^2 \Gamma_2 \Gamma_3$ on $\mathrm{Im}(\tau) > 0$. -/
theorem beta₃_gamma₁_gamma₂_gamma₃_sq_sub {τ : ℂ} (hτ : 0 < τ.im) :
    beta₃ * gamma₁ (qParam τ) * gamma₂ (qParam τ) * gamma₃ (qParam τ) ^ 2 -
      beta₁ * gamma₁ (qParam τ) ^ 2 * gamma₂ (qParam τ) * gamma₃ (qParam τ) =
      2 * (Real.sqrt 2 : ℂ) * cexp (-2 * π * I * τ * (5 / 24)) * _root_.ModularForm.eta (8 * τ) /
        (_root_.ModularForm.eta τ * _root_.ModularForm.eta (2 * τ)) *
        (ramanujanF (-(qParam τ ^ 6)) (-(qParam τ ^ 10)) -
          qParam τ * ramanujanF (-(qParam τ ^ 2)) (-(qParam τ ^ 14))) := by
  calc _ = (beta₃ * gamma₃ (qParam τ) - beta₁ * gamma₁ (qParam τ)) *
          (gamma₁ (qParam τ) * gamma₂ (qParam τ) * gamma₃ (qParam τ)) := by ring
    _ = _ := by
      rw [beta₃_gamma₃_sub_beta₁_gamma₁ hτ, gamma₁_mul_gamma₂_mul_gamma₃ hτ, ← div_div,
        show cexp (-2 * π * I * τ * (5 / 24)) =
          cexp (2 * π * I * τ / 24) * cexp (-2 * π * I * τ / 4) by
          rw [← Complex.exp_add]; exact congrArg cexp (by ring)]; ring

end DissectionAndProofSteps

/-! ### Canonical root bridges, main identities `(i)`--`(vi)`, and imaginary-axis `cpow` forms -/

section MainIdentities

private lemma logQPochhammerInf_octic_identity {q : ℂ} (hq : ‖q‖ < 1) :
    (1 / 2 : ℂ) * logQPochhammerInf (q ^ 4) (q ^ 4) + (1 / 4 : ℂ) * logQPochhammerInf q q -
      (3 / 4 : ℂ) * logQPochhammerInf (q ^ 2) (q ^ 2) +
      (1 / 4 : ℂ) * (logQPochhammerInf (-(q ^ 2)) (q ^ 2) - logQPochhammerInf (-q) (q ^ 2)) =
      logQPochhammerInf (q ^ 4) (q ^ 4) - logQPochhammerInf (q ^ 2) (q ^ 2) +
        (1 / 2 : ℂ) * (logQPochhammerInf q (q ^ 8) + logQPochhammerInf (q ^ 3) (q ^ 8) +
          logQPochhammerInf (q ^ 5) (q ^ 8) + logQPochhammerInf (q ^ 7) (q ^ 8)) := by
  have hq2 := norm_pow_lt_one_of_pos hq two_ne_zero
  have hq4 := norm_pow_lt_one_of_pos hq (n := 4) (by norm_num)
  have he1 := logQPochhammerInf_eq_add_even_odd q hq
  have he2 := logQPochhammerInf_eq_add_even_odd (q ^ 2) hq2
  have he3 := logQPochhammerInf_eq_add_even_odd q hq2
  have he4 := logQPochhammerInf_eq_add_even_odd q hq4
  have he5 := logQPochhammerInf_eq_add_even_odd (q ^ 3) hq4
  have hs1 := logQPochhammerInf_sq_eq_add_neg (u := q) hq hq2
  have hs2 := logQPochhammerInf_sq_eq_add_neg (u := q ^ 2) hq2 hq2
  rw [show q * q = q ^ 2 by ring] at he1; rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at he2 hs1 hs2 he3
  rw [show q ^ 2 * q ^ 2 = q ^ 4 by ring] at he2; rw [show q * q ^ 2 = q ^ 3 by ring] at he3
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring] at he4 he5; rw [show q * q ^ 4 = q ^ 5 by ring] at he4
  rw [show q ^ 3 * q ^ 4 = q ^ 7 by ring] at he5
  linear_combination (1 / 4 : ℂ) * he1 + (1 / 4 : ℂ) * he2 + (1 / 2 : ℂ) * he3 +
    (1 / 2 : ℂ) * he4 + (1 / 2 : ℂ) * he5 + (1 / 4 : ℂ) * hs1 - (1 / 4 : ℂ) * hs2

private lemma qParam_mul_nat {τ : ℂ} (m : ℕ) : qParam ((m : ℂ) * τ) = qParam τ ^ m := by
  rw [qParam_def, qParam_def, ← Complex.exp_nat_mul]; exact congrArg cexp (by ring)

private lemma cexp_pi_I_mul_sq (τ : ℂ) : cexp (π * I * τ) ^ 2 = qParam τ := by
  rw [qParam_def, ← Complex.exp_nat_mul]; refine congrArg cexp ?_; push_cast; ring

private lemma etaHolPow_mul_ramanujanHSqrt_mul_fourthRoot {τ : ℂ} (hτ : 0 < τ.im) :
    cexp (-3 * π * I * τ / 16) * etaHolPow (1 / 2) (4 * τ) * etaHolPow (1 / 4) τ *
      _root_.ModularForm.eta (8 * τ) /
      (_root_.ModularForm.eta (τ / 2) * etaHolPow (3 / 4) (2 * τ)) *
      ramanujanHSqrt τ * ramanujanIFourthRoot τ =
      cexp (7 * π * I * τ / 8) * _root_.ModularForm.eta (4 * τ) /
        (_root_.ModularForm.eta (τ / 2) * _root_.ModularForm.eta (2 * τ)) *
        ramanujanF (-qParam τ) (-(qParam τ ^ 7)) := by
  let q : ℂ := qParam τ; have hq : ‖q‖ < 1 := qParam_pos_im hτ
  have hq7 := norm_pow_lt_one_of_pos hq (n := 7) (by norm_num)
  have hq8 := norm_pow_lt_one_of_pos hq (n := 8) (by norm_num)
  have hqp2 : qParam (2 * τ) = q ^ 2 := by simpa using qParam_mul_nat (τ := τ) 2
  have hqp4 : qParam (4 * τ) = q ^ 4 := by simpa using qParam_mul_nat (τ := τ) 4
  have hf17 : ramanujanF (-q) (-(q ^ 7)) = cexp (logQPochhammerInf q (q ^ 8) +
      logQPochhammerInf (q ^ 7) (q ^ 8) + logQPochhammerInf (q ^ 8) (q ^ 8)) := by
    rw [ramanujanF_eq_qPochhammerInf (by rwa [neg_mul_neg, show q * q ^ 7 = q ^ 8 by ring]),
      show -q * -(q ^ 7) = q ^ 8 by ring, neg_neg, neg_neg, Complex.exp_add, Complex.exp_add,
      cexp_logQPochhammerInf hq hq8, cexp_logQPochhammerInf hq7 hq8,
      cexp_logQPochhammerInf hq8 hq8]
  have heta (m : ℕ) (hm : 0 < (m : ℝ)) : _root_.ModularForm.eta ((m : ℂ) * τ) =
      cexp (2 * π * I * ((m : ℂ) * τ) / 24 + logQPochhammerInf (q ^ m) (q ^ m)) := by
    rw [← etaHolPow_one (by simpa using mul_pos hm hτ), etaHolPow_def, qParam_mul_nat]
    exact congrArg cexp (by ring)
  have hcomb : cexp (-3 * π * I * τ / 16) * etaHolPow (1 / 2) (4 * τ) *
      etaHolPow (1 / 4) τ * _root_.ModularForm.eta (8 * τ) / etaHolPow (3 / 4) (2 * τ) *
      ramanujanHSqrt τ * ramanujanIFourthRoot τ = cexp (7 * π * I * τ / 8) *
        _root_.ModularForm.eta (4 * τ) / _root_.ModularForm.eta (2 * τ) *
        ramanujanF (-q) (-(q ^ 7)) := by
    rw [etaHolPow_def (1 / 2) (4 * τ), etaHolPow_def (1 / 4) τ, etaHolPow_def (3 / 4) (2 * τ),
      hqp4, hqp2, show (8 * τ : ℂ) = (8 : ℕ) * τ by norm_num, heta 8 (by norm_num),
      show (4 * τ : ℂ) = (4 : ℕ) * τ by norm_num, heta 4 (by norm_num),
      show (2 * τ : ℂ) = (2 : ℕ) * τ by norm_num, heta 2 (by norm_num),
      hf17, ramanujanHSqrt_def, ramanujanIFourthRoot_def]
    simp only [← Complex.exp_add, ← Complex.exp_sub]; dsimp only [q]; push_cast
    exact congrArg cexp (by linear_combination logQPochhammerInf_octic_identity hq)
  linear_combination (_root_.ModularForm.eta (τ / 2))⁻¹ * hcomb

private lemma etaHolPow_div_ramanujanHSqrt_mul_fourthRoot {τ : ℂ} (hτ : 0 < τ.im) :
    cexp (-3 * π * I * τ / 16) * etaHolPow (1 / 2) (4 * τ) * etaHolPow (1 / 4) τ *
      _root_.ModularForm.eta (8 * τ) /
      (_root_.ModularForm.eta (τ / 2) * etaHolPow (3 / 4) (2 * τ)) *
      (ramanujanIFourthRoot τ / ramanujanHSqrt τ) =
      cexp (-π * I * τ / 8) * _root_.ModularForm.eta (4 * τ) /
        (_root_.ModularForm.eta (τ / 2) * _root_.ModularForm.eta (2 * τ)) *
        ramanujanF (-(qParam τ ^ 3)) (-(qParam τ ^ 5)) := by
  let q : ℂ := qParam τ; have hq : ‖q‖ < 1 := qParam_pos_im hτ
  have hs2 : cexp (π * I * τ) ^ 2 = q := cexp_pi_I_mul_sq τ
  have hHsq := ramanujanHSqrt_sq hτ; rw [ramanujanH_sq_def,
    show cexp (π * I * τ) ^ 14 = q ^ 7 by rw [show 14 = 2 * 7 by rfl, pow_mul, hs2],
    show cexp (π * I * τ) ^ 6 = q ^ 3 by rw [show 6 = 2 * 3 by rfl, pow_mul, hs2],
    show cexp (π * I * τ) ^ 10 = q ^ 5 by rw [show 10 = 2 * 5 by rfl, pow_mul, hs2], hs2] at hHsq
  have hf35_ne := ramanujanF_ne_zero_of_norm_lt_one (γ := -(qParam τ ^ 3)) (δ := -(qParam τ ^ 5))
    (by rw [norm_neg]; exact norm_pow_lt_one_of_pos hq (by norm_num))
    (by rw [norm_neg]; exact norm_pow_lt_one_of_pos hq (by norm_num))
  have hexp : cexp (7 * π * I * τ / 8) = cexp (-π * I * τ / 8) * cexp (π * I * τ) := by
    rw [← Complex.exp_add]; exact congrArg cexp (by ring)
  refine mul_right_cancel₀ (pow_ne_zero 2 (ramanujanHSqrt_ne_zero τ)) ?_
  calc _ = cexp (-3 * π * I * τ / 16) * etaHolPow (1 / 2) (4 * τ) * etaHolPow (1 / 4) τ *
          _root_.ModularForm.eta (8 * τ) /
          (_root_.ModularForm.eta (τ / 2) * etaHolPow (3 / 4) (2 * τ)) *
          ramanujanHSqrt τ * ramanujanIFourthRoot τ := by field_simp [ramanujanHSqrt_ne_zero τ]
    _ = cexp (7 * π * I * τ / 8) * _root_.ModularForm.eta (4 * τ) /
          (_root_.ModularForm.eta (τ / 2) * _root_.ModularForm.eta (2 * τ)) *
          ramanujanF (-q) (-(q ^ 7)) := etaHolPow_mul_ramanujanHSqrt_mul_fourthRoot hτ
    _ = _ := by
        rw [hHsq, hexp]; dsimp only [q]
        field_simp [hf35_ne, eta_ne_zero_of_im_pos (by simpa using div_pos hτ two_pos),
          eta_ne_zero_of_im_pos (by simpa using mul_pos two_pos hτ)]

private lemma qParam_div_two_eq (τ : ℂ) : qParam (τ / 2) = cexp (π * I * τ) := by
  rw [qParam_def]; exact congrArg cexp (by ring)

private lemma cancel_gamma₂_quotient {τ L C X : ℂ} (A B : ℂ) (hτ : 0 < τ.im)
    (hAB : cexp A = cexp B * cexp (-π * I * τ / 12))
    (hprod : L * gamma₂ (cexp (π * I * τ)) = C * cexp A * _root_.ModularForm.eta (4 * τ) /
        (_root_.ModularForm.eta (τ / 2) * _root_.ModularForm.eta τ) * X) :
    L = C * (cexp B * _root_.ModularForm.eta (4 * τ) /
      (_root_.ModularForm.eta (τ / 2) * _root_.ModularForm.eta (2 * τ)) * X) := by
  have hτ2 : 0 < (τ / 2).im := by simpa using div_pos hτ two_pos
  have h2τ : 0 < (2 * τ).im := by simpa using mul_pos two_pos hτ
  have hs := qParam_div_two_eq τ; have hg2_eq := gamma₂_qParam_eq_eta hτ2
  have hg2_ne : gamma₂ (cexp (π * I * τ)) ≠ 0 := hs ▸ gamma₂_ne_zero (qParam_pos_im hτ2)
  rw [hs, show -2 * π * I * (τ / 2) / 12 = -π * I * τ / 12 by ring,
    show 4 * (τ / 2) = 2 * τ by ring, show 2 * (τ / 2) = τ by ring] at hg2_eq
  refine mul_right_cancel₀ hg2_ne ?_; rw [hprod, hg2_eq, hAB]
  field_simp [eta_ne_zero_of_im_pos hτ2, eta_ne_zero_of_im_pos hτ]
  exact (mul_div_cancel_right₀ _ (mul_comm (2 : ℂ) τ ▸ eta_ne_zero_of_im_pos h2τ)).symm

/-- First octic gamma-product identity connecting $\mathfrak{H}(q)$ and $\mathfrak{I}(q)$ on
$\mathrm{Im}(\tau) > 0$ (incorporating the repaired $-2\sqrt{2}$ sign). -/
theorem theorem_3_1_i {τ : ℂ} (hτ : 0 < τ.im) :
    gamma₁ (cexp (π * I * τ)) ^ 2 * gamma₃ (cexp (π * I * τ)) -
      gamma₁ (cexp (π * I * τ)) * gamma₃ (cexp (π * I * τ)) ^ 2 =
      -2 * (Real.sqrt 2 : ℂ) * cexp (-3 * π * I * τ / 16) *
        etaHolPow (1 / 2) (4 * τ) * etaHolPow (1 / 4) τ * _root_.ModularForm.eta (8 * τ) /
        (_root_.ModularForm.eta (τ / 2) * etaHolPow (3 / 4) (2 * τ)) *
        ramanujanHSqrt τ * ramanujanIFourthRoot τ := by
  let s : ℂ := cexp (π * I * τ); have hs2 : s ^ 2 = qParam τ := cexp_pi_I_mul_sq τ
  have hsub := gamma₁_sq_gamma₂_gamma₃_sub (by simpa using div_pos hτ two_pos : 0 < (τ / 2).im)
  rw [qParam_div_two_eq, show 8 * (τ / 2) = 4 * τ by ring, show 2 * (τ / 2) = τ by ring,
    show 2 * π * I * (τ / 2) * (19 / 24) = 19 * π * I * τ / 24 by ring,
    show cexp (π * I * τ) = s from rfl, hs2,
    show s ^ 14 = qParam τ ^ 7 by rw [show 14 = 2 * 7 by rfl, pow_mul, hs2],
    show gamma₁ s ^ 2 * gamma₂ s * gamma₃ s - gamma₁ s * gamma₂ s * gamma₃ s ^ 2 =
      (gamma₁ s ^ 2 * gamma₃ s - gamma₁ s * gamma₃ s ^ 2) * gamma₂ s by ring] at hsub
  have hval := cancel_gamma₂_quotient (19 * π * I * τ / 24) (7 * π * I * τ / 8) hτ
    (by rw [← Complex.exp_add]; exact congrArg cexp (by ring)) hsub
  change gamma₁ s ^ 2 * gamma₃ s - gamma₁ s * gamma₃ s ^ 2 = _
  rw [hval, ← etaHolPow_mul_ramanujanHSqrt_mul_fourthRoot hτ]; ring

/-- Third octic gamma-product identity connecting $\mathfrak{H}(q)$ and $\mathfrak{I}(q)$. -/
theorem theorem_3_1_iii {τ : ℂ} (hτ : 0 < τ.im) :
    (1 + beta₃) * gamma₁ (cexp (π * I * τ)) * gamma₃ (cexp (π * I * τ)) ^ 2 -
      (1 + beta₁) * gamma₁ (cexp (π * I * τ)) ^ 2 * gamma₃ (cexp (π * I * τ)) =
      2 * (Real.sqrt 2 : ℂ) * cexp (-3 * π * I * τ / 16) * etaHolPow (1 / 2) (4 * τ) *
        etaHolPow (1 / 4) τ * _root_.ModularForm.eta (8 * τ) /
        (_root_.ModularForm.eta (τ / 2) * etaHolPow (3 / 4) (2 * τ)) *
        (ramanujanIFourthRoot τ / ramanujanHSqrt τ) := by
  let s : ℂ := cexp (π * I * τ); have hs2 : s ^ 2 = qParam τ := cexp_pi_I_mul_sq τ
  have hsub := one_add_beta₃_gamma₁_gamma₂_gamma₃_sq_sub
    (by simpa using div_pos hτ two_pos : 0 < (τ / 2).im)
  rw [qParam_div_two_eq, show 8 * (τ / 2) = 4 * τ by ring, show 2 * (τ / 2) = τ by ring,
    show -2 * π * I * (τ / 2) * (5 / 24) = -5 * π * I * τ / 24 by ring,
    show cexp (π * I * τ) = s from rfl,
    show s ^ 6 = qParam τ ^ 3 by rw [show 6 = 2 * 3 by rfl, pow_mul, hs2],
    show s ^ 10 = qParam τ ^ 5 by rw [show 10 = 2 * 5 by rfl, pow_mul, hs2],
    show (1 + beta₃) * gamma₁ s * gamma₂ s * gamma₃ s ^ 2 -
        (1 + beta₁) * gamma₁ s ^ 2 * gamma₂ s * gamma₃ s =
      ((1 + beta₃) * gamma₁ s * gamma₃ s ^ 2 - (1 + beta₁) * gamma₁ s ^ 2 * gamma₃ s) *
        gamma₂ s by ring] at hsub
  have hval := cancel_gamma₂_quotient (-5 * π * I * τ / 24) (-π * I * τ / 8) hτ
    (by rw [← Complex.exp_add]; exact congrArg cexp (by ring)) hsub
  change (1 + beta₃) * gamma₁ s * gamma₃ s ^ 2 - (1 + beta₁) * gamma₁ s ^ 2 * gamma₃ s = _
  rw [hval, ← etaHolPow_div_ramanujanHSqrt_mul_fourthRoot hτ]; ring

/-- Second octic gamma-product identity connecting $\mathfrak{H}(q)$ and $\mathfrak{I}(q)$. -/
theorem theorem_3_1_ii {τ : ℂ} (hτ : 0 < τ.im) :
    gamma₁ (cexp (π * I * τ)) ^ 2 * gamma₃ (cexp (π * I * τ)) +
      gamma₁ (cexp (π * I * τ)) * gamma₃ (cexp (π * I * τ)) ^ 2 =
      2 * cexp (-3 * π * I * τ / 16) * etaHolPow (1 / 2) (4 * τ) *
        etaHolPow (1 / 4) τ * _root_.ModularForm.eta (8 * τ) /
        (_root_.ModularForm.eta (τ / 2) * etaHolPow (3 / 4) (2 * τ)) *
        (ramanujanIFourthRoot τ / ramanujanHSqrt τ -
          ramanujanHSqrt τ * ramanujanIFourthRoot τ) := by
  have h1 := theorem_3_1_i hτ; have h3 := theorem_3_1_iii hτ; rw [beta₁_def, beta₃_def] at h3
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity : Real.sqrt 2 ≠ 0)) ?_
  linear_combination h1 + h3

/-- Fourth octic gamma-product identity connecting $\mathfrak{H}(q)$ and $\mathfrak{I}(q)$. -/
theorem theorem_3_1_iv {τ : ℂ} (hτ : 0 < τ.im) :
    (1 + beta₁) * gamma₁ (cexp (π * I * τ)) ^ 2 * gamma₃ (cexp (π * I * τ)) +
      (1 + beta₃) * gamma₁ (cexp (π * I * τ)) * gamma₃ (cexp (π * I * τ)) ^ 2 =
      2 * cexp (-3 * π * I * τ / 16) * etaHolPow (1 / 2) (4 * τ) *
        etaHolPow (1 / 4) τ * _root_.ModularForm.eta (8 * τ) /
        (_root_.ModularForm.eta (τ / 2) * etaHolPow (3 / 4) (2 * τ)) *
        (ramanujanIFourthRoot τ / ramanujanHSqrt τ +
          ramanujanHSqrt τ * ramanujanIFourthRoot τ) := by
  have h1 := theorem_3_1_i hτ; have h2 := theorem_3_1_ii hτ
  have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  rw [beta₁_def, beta₃_def]
  linear_combination h2 - (Real.sqrt 2 : ℂ) * h1 +
    2 * (cexp (-3 * π * I * τ / 16) * etaHolPow (1 / 2) (4 * τ) * etaHolPow (1 / 4) τ *
      _root_.ModularForm.eta (8 * τ) /
      (_root_.ModularForm.eta (τ / 2) * etaHolPow (3 / 4) (2 * τ)) *
      ramanujanHSqrt τ * ramanujanIFourthRoot τ) * hsq

/-- Fifth octic gamma-product identity connecting $\mathfrak{H}(q)$ and $\mathfrak{I}(q)$. -/
theorem theorem_3_1_v {τ : ℂ} (hτ : 0 < τ.im) :
    beta₃ * gamma₁ (cexp (π * I * τ)) * gamma₃ (cexp (π * I * τ)) ^ 2 -
      beta₁ * gamma₁ (cexp (π * I * τ)) ^ 2 * gamma₃ (cexp (π * I * τ)) =
      2 * (Real.sqrt 2 : ℂ) * cexp (-3 * π * I * τ / 16) * etaHolPow (1 / 2) (4 * τ) *
        etaHolPow (1 / 4) τ * _root_.ModularForm.eta (8 * τ) /
        (_root_.ModularForm.eta (τ / 2) * etaHolPow (3 / 4) (2 * τ)) *
        (ramanujanIFourthRoot τ / ramanujanHSqrt τ -
          ramanujanHSqrt τ * ramanujanIFourthRoot τ) := by
  let s : ℂ := cexp (π * I * τ); have hs2 : s ^ 2 = qParam τ := cexp_pi_I_mul_sq τ
  have hsub := beta₃_gamma₁_gamma₂_gamma₃_sq_sub
    (by simpa using div_pos hτ two_pos : 0 < (τ / 2).im)
  rw [qParam_div_two_eq, show 8 * (τ / 2) = 4 * τ by ring, show 2 * (τ / 2) = τ by ring,
    show -2 * π * I * (τ / 2) * (5 / 24) = -5 * π * I * τ / 24 by ring,
    show cexp (π * I * τ) = s from rfl, show s ^ 2 = qParam τ from hs2,
    show s ^ 6 = qParam τ ^ 3 by rw [show 6 = 2 * 3 by rfl, pow_mul, hs2],
    show s ^ 10 = qParam τ ^ 5 by rw [show 10 = 2 * 5 by rfl, pow_mul, hs2],
    show s ^ 14 = qParam τ ^ 7 by rw [show 14 = 2 * 7 by rfl, pow_mul, hs2],
    show beta₃ * gamma₁ s * gamma₂ s * gamma₃ s ^ 2 -
        beta₁ * gamma₁ s ^ 2 * gamma₂ s * gamma₃ s =
      (beta₃ * gamma₁ s * gamma₃ s ^ 2 - beta₁ * gamma₁ s ^ 2 * gamma₃ s) *
        gamma₂ s by ring] at hsub
  have hval := cancel_gamma₂_quotient (-5 * π * I * τ / 24) (-π * I * τ / 8) hτ
    (by rw [← Complex.exp_add]; exact congrArg cexp (by ring)) hsub
  have hexp : cexp (-π * I * τ / 8) * s = cexp (7 * π * I * τ / 8) := by
    dsimp only [s]; rw [← Complex.exp_add]; exact congrArg cexp (by ring)
  change beta₃ * gamma₁ s * gamma₃ s ^ 2 - beta₁ * gamma₁ s ^ 2 * gamma₃ s = _
  rw [hval, mul_sub, show cexp (-π * I * τ / 8) * _root_.ModularForm.eta (4 * τ) /
        (_root_.ModularForm.eta (τ / 2) * _root_.ModularForm.eta (2 * τ)) *
        (s * ramanujanF (-qParam τ) (-(qParam τ ^ 7))) =
      (cexp (-π * I * τ / 8) * s) * _root_.ModularForm.eta (4 * τ) /
        (_root_.ModularForm.eta (τ / 2) * _root_.ModularForm.eta (2 * τ)) *
        ramanujanF (-qParam τ) (-(qParam τ ^ 7)) by ring, hexp,
    ← etaHolPow_div_ramanujanHSqrt_mul_fourthRoot hτ,
    ← etaHolPow_mul_ramanujanHSqrt_mul_fourthRoot hτ]; ring

/-- Sixth octic gamma-product identity connecting $\mathfrak{H}(q)$ and $\mathfrak{I}(q)$. -/
theorem theorem_3_1_vi {τ : ℂ} (hτ : 0 < τ.im) :
    beta₁ * gamma₁ (cexp (π * I * τ)) ^ 2 * gamma₃ (cexp (π * I * τ)) +
      beta₃ * gamma₁ (cexp (π * I * τ)) * gamma₃ (cexp (π * I * τ)) ^ 2 =
      4 * cexp (-3 * π * I * τ / 16) * etaHolPow (1 / 2) (4 * τ) *
        etaHolPow (1 / 4) τ * _root_.ModularForm.eta (8 * τ) /
        (_root_.ModularForm.eta (τ / 2) * etaHolPow (3 / 4) (2 * τ)) *
        ramanujanHSqrt τ * ramanujanIFourthRoot τ := by
  have h1 := theorem_3_1_i hτ
  have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  rw [beta₁_def, beta₃_def]
  linear_combination -(Real.sqrt 2 : ℂ) * h1 +
    2 * (cexp (-3 * π * I * τ / 16) * etaHolPow (1 / 2) (4 * τ) * etaHolPow (1 / 4) τ *
      _root_.ModularForm.eta (8 * τ) /
      (_root_.ModularForm.eta (τ / 2) * etaHolPow (3 / 4) (2 * τ)) *
      ramanujanHSqrt τ * ramanujanIFourthRoot τ) * hsq

private lemma ofReal_eq_of_im_zero {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) := Complex.ext rfl hz
private lemma im_I_mul_ofReal_pos {x : ℝ} (hx : 0 < x) : 0 < (I * (x : ℂ)).im := by simp [hx]

private lemma imag_prefactor_eq_cpow {t : ℝ} (ht : 0 < t) :
    cexp (-3 * π * I * (I * (t : ℂ)) / 16) * etaHolPow (1 / 2) (4 * (I * (t : ℂ))) *
      etaHolPow (1 / 4) (I * (t : ℂ)) * _root_.ModularForm.eta (8 * (I * (t : ℂ))) /
      (_root_.ModularForm.eta ((I * (t : ℂ)) / 2) * etaHolPow (3 / 4) (2 * (I * (t : ℂ)))) =
      qParam (I * (t : ℂ)) ^ (-3 / 32 : ℂ) *
        _root_.ModularForm.eta (4 * (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
        _root_.ModularForm.eta (I * (t : ℂ)) ^ (1 / 4 : ℂ) *
        _root_.ModularForm.eta (8 * (I * (t : ℂ))) / (_root_.ModularForm.eta ((I * (t : ℂ)) / 2) *
          _root_.ModularForm.eta (2 * (I * (t : ℂ))) ^ (3 / 4 : ℂ)) := by
  rw [cexp_neg_three_sixteenth_imag_eq_cpow t, etaHolPow_imag_eq_cpow ht (1 / 4),
    show 4 * (I * (t : ℂ)) = I * ((4 * t : ℝ) : ℂ) by push_cast; ring,
    etaHolPow_imag_eq_cpow (mul_pos (by norm_num : (0 : ℝ) < 4) ht) (1 / 2),
    show 2 * (I * (t : ℂ)) = I * ((2 * t : ℝ) : ℂ) by push_cast; ring,
    etaHolPow_imag_eq_cpow (mul_pos two_pos ht) (3 / 4)]

/-- Literal `Complex.cpow` first octic identity on $\tau = it$ ($t > 0$, repaired sign). -/
theorem theorem_3_1_i_imag_cpow {t : ℝ} (ht : 0 < t) :
    gamma₁ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 * gamma₃ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) -
      gamma₁ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) *
        gamma₃ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 =
      -2 * (Real.sqrt 2 : ℂ) * qParam (I * (t : ℂ)) ^ (-3 / 32 : ℂ) *
        _root_.ModularForm.eta (4 * (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
        _root_.ModularForm.eta (I * (t : ℂ)) ^ (1 / 4 : ℂ) *
        _root_.ModularForm.eta (8 * (I * (t : ℂ))) / (_root_.ModularForm.eta ((I * (t : ℂ)) / 2) *
          _root_.ModularForm.eta (2 * (I * (t : ℂ))) ^ (3 / 4 : ℂ)) *
        ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
        ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ) := by
  rw [← cexp_half_imag_eq_cpow t, theorem_3_1_i (im_I_mul_ofReal_pos ht),
    ramanujanHSqrt_imag_eq_cpow ht, ramanujanIFourthRoot_imag_eq_cpow ht]
  linear_combination (-2 * (Real.sqrt 2 : ℂ) * ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
    ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ)) * imag_prefactor_eq_cpow ht

/-- Literal `Complex.cpow` second octic identity on $\tau = it$ ($t > 0$). -/
theorem theorem_3_1_ii_imag_cpow {t : ℝ} (ht : 0 < t) :
    gamma₁ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 * gamma₃ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
      gamma₁ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) *
        gamma₃ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 =
      2 * qParam (I * (t : ℂ)) ^ (-3 / 32 : ℂ) *
        _root_.ModularForm.eta (4 * (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
        _root_.ModularForm.eta (I * (t : ℂ)) ^ (1 / 4 : ℂ) *
        _root_.ModularForm.eta (8 * (I * (t : ℂ))) / (_root_.ModularForm.eta ((I * (t : ℂ)) / 2) *
          _root_.ModularForm.eta (2 * (I * (t : ℂ))) ^ (3 / 4 : ℂ)) *
        (ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ) /
          ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ) -
          ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
            ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ)) := by
  rw [← cexp_half_imag_eq_cpow t, theorem_3_1_ii (im_I_mul_ofReal_pos ht),
    ramanujanHSqrt_imag_eq_cpow ht, ramanujanIFourthRoot_imag_eq_cpow ht]
  linear_combination (2 * (ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ) /
    ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ) -
    ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
      ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ))) * imag_prefactor_eq_cpow ht

/-- Literal `Complex.cpow` third octic identity on $\tau = it$ ($t > 0$). -/
theorem theorem_3_1_iii_imag_cpow {t : ℝ} (ht : 0 < t) :
    (1 + beta₃) * gamma₁ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) *
      gamma₃ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 -
      (1 + beta₁) * gamma₁ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 *
        gamma₃ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) =
      2 * (Real.sqrt 2 : ℂ) * qParam (I * (t : ℂ)) ^ (-3 / 32 : ℂ) *
        _root_.ModularForm.eta (4 * (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
        _root_.ModularForm.eta (I * (t : ℂ)) ^ (1 / 4 : ℂ) *
        _root_.ModularForm.eta (8 * (I * (t : ℂ))) / (_root_.ModularForm.eta ((I * (t : ℂ)) / 2) *
          _root_.ModularForm.eta (2 * (I * (t : ℂ))) ^ (3 / 4 : ℂ)) *
        (ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ) /
          ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ)) := by
  rw [← cexp_half_imag_eq_cpow t, theorem_3_1_iii (im_I_mul_ofReal_pos ht),
    ramanujanHSqrt_imag_eq_cpow ht, ramanujanIFourthRoot_imag_eq_cpow ht]
  linear_combination (2 * (Real.sqrt 2 : ℂ) * (ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ) /
    ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ))) * imag_prefactor_eq_cpow ht

/-- Literal `Complex.cpow` fourth octic identity on $\tau = it$ ($t > 0$). -/
theorem theorem_3_1_iv_imag_cpow {t : ℝ} (ht : 0 < t) :
    (1 + beta₁) * gamma₁ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 *
      gamma₃ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
      (1 + beta₃) * gamma₁ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) *
        gamma₃ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 =
      2 * qParam (I * (t : ℂ)) ^ (-3 / 32 : ℂ) *
        _root_.ModularForm.eta (4 * (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
        _root_.ModularForm.eta (I * (t : ℂ)) ^ (1 / 4 : ℂ) *
        _root_.ModularForm.eta (8 * (I * (t : ℂ))) / (_root_.ModularForm.eta ((I * (t : ℂ)) / 2) *
          _root_.ModularForm.eta (2 * (I * (t : ℂ))) ^ (3 / 4 : ℂ)) *
        (ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ) /
          ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ) +
          ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
            ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ)) := by
  rw [← cexp_half_imag_eq_cpow t, theorem_3_1_iv (im_I_mul_ofReal_pos ht),
    ramanujanHSqrt_imag_eq_cpow ht, ramanujanIFourthRoot_imag_eq_cpow ht]
  linear_combination (2 * (ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ) /
    ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ) +
    ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
      ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ))) * imag_prefactor_eq_cpow ht

/-- Literal `Complex.cpow` fifth octic identity on $\tau = it$ ($t > 0$). -/
theorem theorem_3_1_v_imag_cpow {t : ℝ} (ht : 0 < t) :
    beta₃ * gamma₁ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) *
      gamma₃ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 -
      beta₁ * gamma₁ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 *
        gamma₃ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) =
      2 * (Real.sqrt 2 : ℂ) * qParam (I * (t : ℂ)) ^ (-3 / 32 : ℂ) *
        _root_.ModularForm.eta (4 * (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
        _root_.ModularForm.eta (I * (t : ℂ)) ^ (1 / 4 : ℂ) *
        _root_.ModularForm.eta (8 * (I * (t : ℂ))) / (_root_.ModularForm.eta ((I * (t : ℂ)) / 2) *
          _root_.ModularForm.eta (2 * (I * (t : ℂ))) ^ (3 / 4 : ℂ)) *
        (ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ) /
          ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ) -
          ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
            ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ)) := by
  rw [← cexp_half_imag_eq_cpow t, theorem_3_1_v (im_I_mul_ofReal_pos ht),
    ramanujanHSqrt_imag_eq_cpow ht, ramanujanIFourthRoot_imag_eq_cpow ht]
  linear_combination (2 * (Real.sqrt 2 : ℂ) * (ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ) /
    ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ) -
    ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
      ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ))) * imag_prefactor_eq_cpow ht

/-- Literal `Complex.cpow` sixth octic identity on $\tau = it$ ($t > 0$). -/
theorem theorem_3_1_vi_imag_cpow {t : ℝ} (ht : 0 < t) :
    beta₁ * gamma₁ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 *
      gamma₃ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) +
      beta₃ * gamma₁ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) *
        gamma₃ (qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 =
      4 * qParam (I * (t : ℂ)) ^ (-3 / 32 : ℂ) *
        _root_.ModularForm.eta (4 * (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
        _root_.ModularForm.eta (I * (t : ℂ)) ^ (1 / 4 : ℂ) *
        _root_.ModularForm.eta (8 * (I * (t : ℂ))) / (_root_.ModularForm.eta ((I * (t : ℂ)) / 2) *
          _root_.ModularForm.eta (2 * (I * (t : ℂ))) ^ (3 / 4 : ℂ)) *
        ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
        ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ) := by
  rw [← cexp_half_imag_eq_cpow t, theorem_3_1_vi (im_I_mul_ofReal_pos ht),
    ramanujanHSqrt_imag_eq_cpow ht, ramanujanIFourthRoot_imag_eq_cpow ht]
  linear_combination (4 * ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
    ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ)) * imag_prefactor_eq_cpow ht

/-! ### Source-erratum counterexample and simultaneous non-vacuity witness at $\tau = 2i$ -/

private lemma product_root_at_imag_re_pos {t : ℝ} (ht : 0 < t) :
    0 < (qParam (I * (t : ℂ)) ^ (-3 / 32 : ℂ) *
      _root_.ModularForm.eta (4 * (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
      _root_.ModularForm.eta (I * (t : ℂ)) ^ (1 / 4 : ℂ) *
      _root_.ModularForm.eta (8 * (I * (t : ℂ))) / (_root_.ModularForm.eta ((I * (t : ℂ)) / 2) *
        _root_.ModularForm.eta (2 * (I * (t : ℂ))) ^ (3 / 4 : ℂ)) *
      ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ) *
      ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ)).re := by
  rw [← ramanujanHSqrt_imag_eq_cpow ht, ← ramanujanIFourthRoot_imag_eq_cpow ht,
    ← imag_prefactor_eq_cpow ht]
  have hc : cexp (-3 * π * I * (I * (t : ℂ)) / 16) = ((Real.exp (3 * π * t / 16) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; refine congrArg cexp ?_
    rw [show -3 * π * I * (I * (t : ℂ)) / 16 = (-3 * π * t / 16 : ℂ) * I ^ 2 by ring, I_sq]
    push_cast; ring
  have he4 := etaHolPow_imag_re_pos_and_im_zero (mul_pos (by norm_num : (0 : ℝ) < 4) ht) (1 / 2)
  have he8 := etaHolPow_imag_re_pos_and_im_zero (mul_pos (by norm_num : (0 : ℝ) < 8) ht) 1
  have he1 := etaHolPow_imag_re_pos_and_im_zero ht (1 / 4)
  have heh := etaHolPow_imag_re_pos_and_im_zero (div_pos ht two_pos) 1
  have he2 := etaHolPow_imag_re_pos_and_im_zero (mul_pos two_pos ht) (3 / 4)
  have hH := ramanujanHSqrt_imag_re_pos_and_im_zero ht
  have hI := ramanujanIFourthRoot_imag_re_pos_and_im_zero ht
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
    show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num,
    show 4 * (I * (t : ℂ)) = I * ((4 * t : ℝ) : ℂ) by push_cast; ring,
    show 8 * (I * (t : ℂ)) = I * ((8 * t : ℝ) : ℂ) by push_cast; ring,
    show (I * (t : ℂ)) / 2 = I * ((t / 2 : ℝ) : ℂ) by push_cast; ring,
    show 2 * (I * (t : ℂ)) = I * ((2 * t : ℝ) : ℂ) by push_cast; ring,
    ← etaHolPow_one (im_I_mul_ofReal_pos (by positivity : 0 < 8 * t)),
    ← etaHolPow_one (im_I_mul_ofReal_pos (by positivity : 0 < t / 2)),
    show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, hc, ofReal_eq_of_im_zero he4.2,
    ofReal_eq_of_im_zero he1.2, ofReal_eq_of_im_zero he8.2, ofReal_eq_of_im_zero heh.2,
    ofReal_eq_of_im_zero he2.2, ofReal_eq_of_im_zero hH.2, ofReal_eq_of_im_zero hI.2]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  have := he4.1; have := he1.1; have := he8.1; have := heh.1; have := he2.1
  have := hH.1; have := hI.1; positivity

/-- Concrete counterexample at $\tau = 2i$ ($\mathrm{Im}(2i) = 2 > 0$) refuting the un-negated
$+2\sqrt{2}$ sign printed in the first identity of Section 3:
1. With principal `Complex.cpow`, `(lhs).re < 0 < (rhsPrinted).re`, so `lhs ≠ rhsPrinted`;
2. Meanwhile, the sixth identity holds as printed at $\tau = 2i$ with nonzero value;
3. For **any** complex root choices $P, H_2, I_4 \in \mathbb{C}$ with $P H_2 I_4 \ne 0$,
   `lhs = 2√2 P H₂ I₄` and the sixth identity (`= 4 P H₂ I₄`) cannot both hold at $\tau = 2i$. -/
theorem erratum_theorem_3_1_i_sign_counterexample :
    let τ : ℂ := 2 * I; let q : ℂ := qParam τ; let s : ℂ := q ^ (1 / 2 : ℂ)
    let lhs : ℂ := gamma₁ s ^ 2 * gamma₃ s - gamma₁ s * gamma₃ s ^ 2
    let rhsPrinted : ℂ := 2 * (Real.sqrt 2 : ℂ) * q ^ (-3 / 32 : ℂ) *
      _root_.ModularForm.eta (4 * τ) ^ (1 / 2 : ℂ) * _root_.ModularForm.eta τ ^ (1 / 4 : ℂ) *
      _root_.ModularForm.eta (8 * τ) /
      (_root_.ModularForm.eta (τ / 2) * _root_.ModularForm.eta (2 * τ) ^ (3 / 4 : ℂ)) *
      ramanujanH q ^ (1 / 2 : ℂ) * ramanujanI q ^ (1 / 4 : ℂ)
    let rhsSix : ℂ := 4 * q ^ (-3 / 32 : ℂ) *
      _root_.ModularForm.eta (4 * τ) ^ (1 / 2 : ℂ) * _root_.ModularForm.eta τ ^ (1 / 4 : ℂ) *
      _root_.ModularForm.eta (8 * τ) /
      (_root_.ModularForm.eta (τ / 2) * _root_.ModularForm.eta (2 * τ) ^ (3 / 4 : ℂ)) *
      ramanujanH q ^ (1 / 2 : ℂ) * ramanujanI q ^ (1 / 4 : ℂ)
    0 < τ.im ∧ lhs.re < 0 ∧ 0 < rhsPrinted.re ∧ lhs ≠ rhsPrinted ∧
      (beta₁ * gamma₁ s ^ 2 * gamma₃ s + beta₃ * gamma₁ s * gamma₃ s ^ 2 = rhsSix ∧ rhsSix ≠ 0) ∧
      (∀ P H₂ I₄ : ℂ, P * H₂ * I₄ ≠ 0 → ¬ (lhs = 2 * (Real.sqrt 2 : ℂ) * P * H₂ * I₄ ∧
        beta₁ * gamma₁ s ^ 2 * gamma₃ s + beta₃ * gamma₁ s * gamma₃ s ^ 2 = 4 * P * H₂ * I₄)) := by
  intro τ q s lhs rhsPrinted rhsSix
  have h2I : τ = I * ((2 : ℝ) : ℂ) := by dsimp only [τ]; push_cast; ring
  have hpos := product_root_at_imag_re_pos (t := 2) two_pos
  have hi := theorem_3_1_i_imag_cpow (t := 2) two_pos
  have hvi := theorem_3_1_vi_imag_cpow (t := 2) two_pos; rw [← h2I] at hpos hi hvi
  let W : ℂ := q ^ (-3 / 32 : ℂ) * _root_.ModularForm.eta (4 * τ) ^ (1 / 2 : ℂ) *
    _root_.ModularForm.eta τ ^ (1 / 4 : ℂ) * _root_.ModularForm.eta (8 * τ) /
    (_root_.ModularForm.eta (τ / 2) * _root_.ModularForm.eta (2 * τ) ^ (3 / 4 : ℂ)) *
    ramanujanH q ^ (1 / 2 : ℂ) * ramanujanI q ^ (1 / 4 : ℂ)
  have hrhs_pos : 0 < rhsPrinted.re := by
    rw [show rhsPrinted = ((2 * Real.sqrt 2 : ℝ) : ℂ) * W by
        dsimp only [rhsPrinted, W]; push_cast; ring, Complex.re_ofReal_mul]; positivity
  have hlhs_neg : lhs.re < 0 := by
    rw [show lhs = -rhsPrinted by dsimp only [lhs, rhsPrinted, s, q]; linear_combination hi,
      Complex.neg_re]; linarith
  have hsix_eq : beta₁ * gamma₁ s ^ 2 * gamma₃ s + beta₃ * gamma₁ s * gamma₃ s ^ 2 = rhsSix := by
    dsimp only [rhsSix, s, q]; linear_combination hvi
  have hsix_ne : rhsSix ≠ 0 := fun h0 ↦ lt_irrefl 0 <| h0 ▸ Complex.zero_re ▸ show 0 < rhsSix.re by
    rw [show rhsSix = ((4 : ℝ) : ℂ) * W by dsimp only [rhsSix, W]; push_cast; ring,
      Complex.re_ofReal_mul]; positivity
  refine ⟨by dsimp only [τ]; simp, hlhs_neg, hrhs_pos, fun heq ↦ by rw [heq] at hlhs_neg; linarith,
    ⟨hsix_eq, hsix_ne⟩, fun P H₂ I₄ hne ⟨hA, hB⟩ ↦ ?_⟩
  rw [beta₁_def, beta₃_def] at hB; dsimp only [lhs] at hA
  have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  have h8 : (8 : ℂ) * (P * H₂ * I₄) = 0 := by
    linear_combination -(Real.sqrt 2 : ℂ) * hA - hB - 2 * (P * H₂ * I₄) * hsq
  exact hne (mul_left_cancel₀ (by norm_num : (8 : ℂ) ≠ 0) (h8.trans (mul_zero 8).symm))

/-- Concrete non-vacuity witness at $\tau = 2i$ verifying that all six octic gamma-product
identities hold simultaneously on the upper half-plane with nonzero values. -/
theorem theorem_3_1_witness_at_two_I :
    let τ : ℂ := I * ((2 : ℝ) : ℂ); let q : ℂ := qParam τ; let s : ℂ := q ^ (1 / 2 : ℂ)
    let P : ℂ := q ^ (-3 / 32 : ℂ) * _root_.ModularForm.eta (4 * τ) ^ (1 / 2 : ℂ) *
      _root_.ModularForm.eta τ ^ (1 / 4 : ℂ) * _root_.ModularForm.eta (8 * τ) /
      (_root_.ModularForm.eta (τ / 2) * _root_.ModularForm.eta (2 * τ) ^ (3 / 4 : ℂ))
    let H₂ : ℂ := ramanujanH q ^ (1 / 2 : ℂ); let I₄ : ℂ := ramanujanI q ^ (1 / 4 : ℂ)
    P * H₂ * I₄ ≠ 0 ∧
      gamma₁ s ^ 2 * gamma₃ s - gamma₁ s * gamma₃ s ^ 2 = -2 * (Real.sqrt 2 : ℂ) * P * H₂ * I₄ ∧
      gamma₁ s ^ 2 * gamma₃ s + gamma₁ s * gamma₃ s ^ 2 = 2 * P * (I₄ / H₂ - H₂ * I₄) ∧
      (1 + beta₃) * gamma₁ s * gamma₃ s ^ 2 - (1 + beta₁) * gamma₁ s ^ 2 * gamma₃ s =
        2 * (Real.sqrt 2 : ℂ) * P * (I₄ / H₂) ∧
      (1 + beta₁) * gamma₁ s ^ 2 * gamma₃ s + (1 + beta₃) * gamma₁ s * gamma₃ s ^ 2 =
        2 * P * (I₄ / H₂ + H₂ * I₄) ∧
      beta₃ * gamma₁ s * gamma₃ s ^ 2 - beta₁ * gamma₁ s ^ 2 * gamma₃ s =
        2 * (Real.sqrt 2 : ℂ) * P * (I₄ / H₂ - H₂ * I₄) ∧
      beta₁ * gamma₁ s ^ 2 * gamma₃ s + beta₃ * gamma₁ s * gamma₃ s ^ 2 = 4 * P * H₂ * I₄ := by
  intro τ q s P H₂ I₄
  have hpos := product_root_at_imag_re_pos (t := 2) two_pos
  have hne : P * H₂ * I₄ ≠ 0 := fun h0 ↦ by
    change (P * H₂ * I₄).re > 0 at hpos; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  exact ⟨hne, by linear_combination theorem_3_1_i_imag_cpow (t := 2) two_pos,
    by linear_combination theorem_3_1_ii_imag_cpow (t := 2) two_pos,
    by linear_combination theorem_3_1_iii_imag_cpow (t := 2) two_pos,
    by linear_combination theorem_3_1_iv_imag_cpow (t := 2) two_pos,
    by linear_combination theorem_3_1_v_imag_cpow (t := 2) two_pos,
    by linear_combination theorem_3_1_vi_imag_cpow (t := 2) two_pos⟩

end MainIdentities

end Papers.arxiv_2603_29284
