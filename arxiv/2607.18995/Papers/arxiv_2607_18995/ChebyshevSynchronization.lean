module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Regenauer-Lieb, Francois Nicot, Amir
   Saker, "Topological Foundations of Multi-Field Instabilities in Continua: Part 1: Foundations
   Part 2:Analytical Formulation for 1-D Spin Chains Part 3: Numerical Upscaling",
   arXiv:2607.18995 (v1), https://arxiv.org/abs/2607.18995. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2607_18995.ToeplitzSpectrum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Chebyshev $U_N$ Roots, $N = 6$ Frequency Irrationality, and Phase Drift

Root characterization of normalized Toeplitz eigenvalues via Chebyshev polynomials of the second
kind $U_N$, pairwise irrationality of all $N = 6$ positive eigenfrequencies, and strict positivity
of the finite-horizon synchronization residual in Part 3 of `arXiv:2607.18995v1`, proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.18995».roots_chebyshev_U_eq_image_toeplitzEigval`,
  `Papers.«arxiv-2607.18995».eval_chebyshev_U_toeplitz_cos`,
  `Papers.«arxiv-2607.18995».eval_chebyshev_U_six_cos_pi_div_seven`,
  `Papers.«arxiv-2607.18995».eval_chebyshev_U_seven_cos_pi_div_seven`
* `Papers.«arxiv-2607.18995».ω₆`, `Papers.«arxiv-2607.18995».ω₆_def`,
  `Papers.«arxiv-2607.18995».ω₆_eq_norm_toeplitzEigval`, `Papers.«arxiv-2607.18995».ω₆_pos`,
  `Papers.«arxiv-2607.18995».irrational_ω₆_div`
* `Papers.«arxiv-2607.18995».phaseSyncResidual`,
  `Papers.«arxiv-2607.18995».phaseSyncResidual_ω₆_pos`,
  `Papers.«arxiv-2607.18995».phaseSyncResidual_ω₆_two_pos`

## Source correspondence

* `Paper3_Upscaling.tex` (`arXiv:2607.18995v1`, §4.2): `\label{sec:sim2}`,
  `\label{eq:toeplitz_spectrum}`.
* `Paper3_Upscaling_Supplement.tex` (`arXiv:2607.18995v1`, §S2): `\label{app:quadprec}`.

## Formalization notes

In `Paper3_Upscaling.tex` (§4.2, line 233) and `Paper3_Upscaling_Supplement.tex` (§S2, lines 70,
77) of `arXiv:2607.18995v1`, prose refers to the normalized $N = 6$ Toeplitz cosines
$\cos(j\pi/7)$ ($j = 1, \dots, 6$) as roots of the Chebyshev polynomial of the second kind of
degree $7$. Since $U_n(\cos\theta)\sin\theta = \sin((n+1)\theta)$, the $N$ values
$\cos(j\pi/(N+1))$ are the exact roots of $U_N$ of degree $N$ ($U_6$ of degree $6$ for $N = 6$,
whereas $U_7(\cos(\pi/7)) = -1$). All substantive $N = 6$ irrationality and dense-torus
non-closure results hold unchanged. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_18995

open Polynomial

/-- For $\gamma \neq 0$, the roots of the $N$-th Chebyshev polynomial of the second kind $U_N$
over $\mathbb{R}$ are the normalized Toeplitz cosines $(\lambda_j / (2i\gamma)).\mathrm{re}$. -/
theorem roots_chebyshev_U_eq_image_toeplitzEigval {γ : ℝ} (hγ : γ ≠ 0) (N : ℕ) :
    (Polynomial.Chebyshev.U ℝ N).roots =
      (Finset.univ.image
        (fun j : Fin N ↦ (toeplitzEigval N γ j / (2 * Complex.I * (γ : ℂ))).re)).val := by
  rw [Polynomial.Chebyshev.roots_U_real N]
  have hfactor : (2 * Complex.I * (γ : ℂ)) ≠ 0 := by simp [Complex.I_ne_zero, hγ]
  have hre : ∀ j : Fin N, (toeplitzEigval N γ j / (2 * Complex.I * (γ : ℂ))).re =
      Real.cos (((j : ℕ) + 1 : ℝ) * Real.pi / ((N : ℝ) + 1)) := fun j ↦ by
    rw [toeplitzEigval_eq_ofReal_cos, mul_div_cancel_left₀ _ hfactor, Complex.ofReal_re]
  rw [eq_comm, Finset.val_inj]; ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, hre]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.1, j.2, hj⟩, fun ⟨k, hk, hxk⟩ ↦ ⟨⟨k, hk⟩, hxk⟩⟩

/-- Every normalized Toeplitz cosine $\cos((j+1)\pi/(N+1))$ is a root of $U_N$. -/
theorem eval_chebyshev_U_toeplitz_cos (N : ℕ) (j : Fin N) :
    (Polynomial.Chebyshev.U ℝ N).eval
      (Real.cos (((j : ℕ) + 1 : ℝ) * Real.pi / (N + 1 : ℝ))) = 0 := by
  set θ : ℝ := ((j : ℕ) + 1 : ℝ) * Real.pi / (N + 1 : ℝ)
  have hIoo : θ ∈ Set.Ioo 0 Real.pi := by
    refine ⟨by dsimp [θ]; positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
    have hj : ((j : ℕ) + 1 : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right j.2 1
    nlinarith [Real.pi_pos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hIoo.1 hIoo.2
  have hU := Polynomial.Chebyshev.U_real_cos θ N
  have hmul : (((N : ℤ) + 1 : ℝ) * θ) = (((j : ℕ) + 1 : ℕ) : ℝ) * Real.pi := by
    dsimp [θ]; push_cast; rw [mul_div_cancel₀ _ (by positivity)]
  rw [hmul, Real.sin_nat_mul_pi] at hU
  exact (mul_eq_zero.mp hU).resolve_right hsin.ne'

/-- For $N = 6$, $U_6$ has degree $6$ and vanishes at $\cos(j\pi/7)$ for all $1 \le j \le 6$. -/
theorem eval_chebyshev_U_six_cos_pi_div_seven :
    (Polynomial.Chebyshev.U ℝ 6).natDegree = 6 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 6 →
        (Polynomial.Chebyshev.U ℝ 6).eval (Real.cos ((j : ℝ) * Real.pi / 7)) = 0 := by
  refine ⟨Polynomial.Chebyshev.natDegree_U_natCast ℝ 6, fun j hj₁ hj₂ ↦ ?_⟩
  have h := eval_chebyshev_U_toeplitz_cos 6 ⟨j - 1, by omega⟩
  have hjcast : ((((⟨j - 1, by omega⟩ : Fin 6) : ℕ) + 1 : ℝ)) = (j : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hj₁
  rw [hjcast] at h; norm_num at h; exact h

/-- Evaluation of the seventh Chebyshev polynomial of the second kind at $\cos(\pi/7)$:
$U_7(\cos(\pi/7)) = -1$. -/
theorem eval_chebyshev_U_seven_cos_pi_div_seven :
    (Polynomial.Chebyshev.U ℝ 7).eval (Real.cos (Real.pi / 7)) = -1 := by
  have hU := Polynomial.Chebyshev.U_real_cos (Real.pi / 7) 7
  have hsin_pos : 0 < Real.sin (Real.pi / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hang : (((7 : ℤ) + 1 : ℝ) * (Real.pi / 7)) = Real.pi / 7 + Real.pi := by push_cast; ring
  rw [hang, Real.sin_add_pi] at hU
  exact mul_right_cancel₀ hsin_pos.ne' (by linarith)

/-- Three positive eigenfrequencies $\omega_m = 2|\gamma|\cos((m+1)\pi/7)$
($m \in \mathrm{Fin}\,3$) of the $N = 6$ uniform Toeplitz Stable Layer. -/
noncomputable def ω₆ (γ : ℝ) (m : Fin 3) : ℝ :=
  2 * |γ| * Real.cos (((m : ℕ) + 1 : ℝ) * Real.pi / 7)

theorem ω₆_def (γ : ℝ) :
    ω₆ γ = fun m : Fin 3 ↦ 2 * |γ| * Real.cos (((m : ℕ) + 1 : ℝ) * Real.pi / 7) := by rfl

@[simp]
theorem ω₆_apply (γ : ℝ) (m : Fin 3) :
    ω₆ γ m = 2 * |γ| * Real.cos (((m : ℕ) + 1 : ℝ) * Real.pi / 7) := by rfl

private lemma cos_ω₆_pos (m : Fin 3) : 0 < Real.cos (((m : ℕ) + 1 : ℝ) * Real.pi / 7) := by
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · linarith [Real.pi_pos, show (0 : ℝ) < (((m : ℕ) + 1 : ℝ) * Real.pi / 7) by positivity]
  · have hm : ((m : ℕ) + 1 : ℝ) ≤ 3 := by exact_mod_cast m.2
    rw [div_lt_div_iff₀ (by norm_num) two_pos]; nlinarith [Real.pi_pos]

/-- Each positive $N = 6$ frequency `ω₆ γ m` equals the norm of `toeplitzEigval 6 γ ⟨m, _⟩`. -/
theorem ω₆_eq_norm_toeplitzEigval (γ : ℝ) (m : Fin 3) :
    ω₆ γ m = ‖toeplitzEigval 6 γ ⟨m.1, by omega⟩‖ := by
  rw [ω₆_apply, norm_toeplitzEigval]
  have hden : (((6 : ℕ) : ℝ) + 1) = 7 := by norm_num
  change 2 * |γ| * Real.cos (((m : ℕ) + 1 : ℝ) * Real.pi / 7) =
    2 * |γ| * |Real.cos (((m : ℕ) + 1 : ℝ) * Real.pi / (((6 : ℕ) : ℝ) + 1))|
  rw [hden, abs_of_nonneg (cos_ω₆_pos m).le]

/-- Strict positivity of the three $N = 6$ frequencies `ω₆ γ m` when $\gamma \neq 0$. -/
theorem ω₆_pos {γ : ℝ} (hγ : γ ≠ 0) (m : Fin 3) : 0 < ω₆ γ m :=
  mul_pos (mul_pos two_pos (abs_pos.mpr hγ)) (cos_ω₆_pos m)

private lemma two_cos_two_pi_div_seven_identities :
    let y := 2 * Real.cos (2 * Real.pi / 7)
    y ^ 3 + y ^ 2 - 2 * y - 1 = 0 ∧ 2 * Real.cos (Real.pi / 7) = y ^ 2 + y - 1 ∧
      2 * Real.cos (3 * Real.pi / 7) = 2 - y ^ 2 := by
  intro y
  set α : ℝ := 2 * Real.pi / 7; set c : ℝ := Real.cos α
  have hy : y = 2 * c := rfl
  have h43 : Real.cos (2 * (2 * α)) = Real.cos (3 * α) := by
    rw [show 2 * (2 * α) = 2 * Real.pi - 3 * α by dsimp [α]; ring, Real.cos_two_pi_sub]
  have h2α : Real.cos (2 * α) = 2 * c ^ 2 - 1 := Real.cos_two_mul α
  have h4α : Real.cos (2 * (2 * α)) = 2 * (2 * c ^ 2 - 1) ^ 2 - 1 := by
    rw [Real.cos_two_mul (2 * α), h2α]
  have h3α : Real.cos (3 * α) = 4 * c ^ 3 - 3 * c := Real.cos_three_mul α
  have hquartic : (y - 2) * (y ^ 3 + y ^ 2 - 2 * y - 1) = 0 := by
    rw [hy]; linear_combination 2 * (h43.symm.trans h4α).symm + 2 * h3α
  have hc_lt : c < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by dsimp [α]; positivity, by dsimp [α]; linarith [Real.pi_pos]⟩ (by dsimp [α]; positivity)
  have hcubic : y ^ 3 + y ^ 2 - 2 * y - 1 = 0 :=
    (mul_eq_zero.mp hquartic).resolve_left (by linarith)
  have hcos1 : 2 * Real.cos (Real.pi / 7) = y ^ 2 + y - 1 := by
    rw [show Real.pi / 7 = Real.pi - 3 * α by dsimp [α]; ring, Real.cos_pi_sub, h3α,
      show 2 * -(4 * c ^ 3 - 3 * c) = -(y ^ 3 - 3 * y) by rw [hy]; ring]
    linear_combination -hcubic
  have hcos3 : 2 * Real.cos (3 * Real.pi / 7) = 2 - y ^ 2 := by
    rw [show 3 * Real.pi / 7 = Real.pi - 2 * α by dsimp [α]; ring, Real.cos_pi_sub, h2α, hy]; ring
  exact ⟨hcubic, hcos1, hcos3⟩

private lemma cubic_heptagon_ne_zero (r : ℚ) : r ^ 3 + r ^ 2 - 2 * r - 1 ≠ 0 := by
  intro hr
  set a : ℤ := r.num; set b : ℤ := (r.den : ℤ)
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  rw [show r = (a : ℚ) / (b : ℚ) by simpa [a, b] using (Rat.num_div_den r).symm] at hr
  have hclear : (a : ℚ) ^ 3 + (a : ℚ) ^ 2 * (b : ℚ) - 2 * (a : ℚ) * (b : ℚ) ^ 2 - (b : ℚ) ^ 3 =
      0 := by field_simp at hr; linear_combination hr
  have hint : a ^ 3 + a ^ 2 * b - 2 * a * b ^ 2 - b ^ 3 = 0 := by exact_mod_cast hclear
  have hnot_even : ¬(a % 2 = 0 ∧ b % 2 = 0) := fun ⟨ha2, hb2⟩ ↦ by
    have hdg : (2 : ℕ) ∣ Nat.gcd a.natAbs r.den := Nat.dvd_gcd
      (Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero ha2))
      (Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero hb2))
    rw [r.reduced] at hdg; omega
  set qa : ℤ := a / 2; set ra : ℤ := a % 2; set qb : ℤ := b / 2; set rb : ℤ := b % 2
  have hmod : (a ^ 3 + a ^ 2 * b - 2 * a * b ^ 2 - b ^ 3) - (ra ^ 3 + ra ^ 2 * rb - rb ^ 3) =
      2 * (4 * qa ^ 3 + 6 * qa ^ 2 * ra + 3 * qa * ra ^ 2 + 4 * qa ^ 2 * qb + 2 * qa ^ 2 * rb +
        4 * qa * ra * qb + 2 * qa * ra * rb + ra ^ 2 * qb - (2 * qa + ra) * (2 * qb + rb) ^ 2 -
        4 * qb ^ 3 - 6 * qb ^ 2 * rb - 3 * qb * rb ^ 2) := by
    conv_lhs => rw [show a = 2 * qa + ra by omega, show b = 2 * qb + rb by omega]
    ring
  rcases Int.emod_two_eq_zero_or_one a with ha0 | ha1 <;>
    rcases Int.emod_two_eq_zero_or_one b with hb0' | hb1
  · exact hnot_even ⟨ha0, hb0'⟩
  · change ra = 0 at ha0; change rb = 1 at hb1; rw [hint, ha0, hb1] at hmod; omega
  · change ra = 1 at ha1; change rb = 0 at hb0'; rw [hint, ha1, hb0'] at hmod; omega
  · change ra = 1 at ha1; change rb = 1 at hb1; rw [hint, ha1, hb1] at hmod; omega

private lemma rat_quadratic_two_cos_two_pi_div_seven_eq_zero {A B C : ℚ}
    (h : (A : ℝ) * (2 * Real.cos (2 * Real.pi / 7)) ^ 2 +
      (B : ℝ) * (2 * Real.cos (2 * Real.pi / 7)) + (C : ℝ) = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  set y : ℝ := 2 * Real.cos (2 * Real.pi / 7)
  have hcubic : y ^ 3 + y ^ 2 - 2 * y - 1 = 0 := two_cos_two_pi_div_seven_identities.1
  have hirr : Irrational y := fun ⟨r, hr⟩ ↦ by
    have hval : ((r ^ 3 + r ^ 2 - 2 * r - 1 : ℚ) : ℝ) = 0 := by push_cast; rw [hr]; exact hcubic
    exact cubic_heptagon_ne_zero r (Rat.cast_eq_zero.mp hval)
  by_cases hA : A = 0
  · subst hA; simp only [Rat.cast_zero, zero_mul, zero_add] at h
    by_cases hB : B = 0
    · subst hB; simp only [Rat.cast_zero, zero_mul, zero_add] at h
      exact ⟨rfl, rfl, Rat.cast_eq_zero.mp h⟩
    · exact False.elim <| hirr ⟨-C / B, by
        push_cast; rw [div_eq_iff (Rat.cast_ne_zero.mpr hB)]; linarith⟩
  · exfalso
    set b : ℚ := B / A; set c : ℚ := C / A
    have hmonic : y ^ 2 + (b : ℝ) * y + (c : ℝ) = 0 := by
      have hAR : (A : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hA
      dsimp [b, c]; push_cast; field_simp; linarith
    have hrem : ((b ^ 2 - b - c - 2 : ℚ) : ℝ) * y + ((b * c - c - 1 : ℚ) : ℝ) = 0 := by
      push_cast; linear_combination hcubic - (y + 1 - (b : ℝ)) * hmonic
    by_cases hlin : b ^ 2 - b - c - 2 = 0
    · rw [hlin, Rat.cast_zero, zero_mul, zero_add] at hrem
      have hconst : b * c - c - 1 = 0 := Rat.cast_eq_zero.mp hrem
      exact cubic_heptagon_ne_zero (b - 1) (by linear_combination (b - 1) * hlin + hconst)
    · exact hirr ⟨-(b * c - c - 1) / (b ^ 2 - b - c - 2), by
        rw [Rat.cast_div, Rat.cast_neg, div_eq_iff (Rat.cast_ne_zero.mpr hlin)]; linarith⟩

private lemma ω₆_ratio_eq {γ : ℝ} (hγ : γ ≠ 0) (a b : Fin 3) : ω₆ γ a / ω₆ γ b =
    (2 * Real.cos (((a : ℕ) + 1 : ℝ) * Real.pi / 7)) /
      (2 * Real.cos (((b : ℕ) + 1 : ℝ) * Real.pi / 7)) := by
  rw [ω₆_apply, ω₆_apply,
    show 2 * |γ| * Real.cos (((a : ℕ) + 1 : ℝ) * Real.pi / 7) =
      |γ| * (2 * Real.cos (((a : ℕ) + 1 : ℝ) * Real.pi / 7)) by ring,
    show 2 * |γ| * Real.cos (((b : ℕ) + 1 : ℝ) * Real.pi / 7) =
      |γ| * (2 * Real.cos (((b : ℕ) + 1 : ℝ) * Real.pi / 7)) by ring,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hγ)]

/-- Irrationality of the first-to-slowest $N = 6$ frequency ratio $\omega_1 / \omega_3$ for
$\gamma \neq 0$. -/
theorem irrational_ω₆_zero_div_two {γ : ℝ} (hγ : γ ≠ 0) : Irrational (ω₆ γ 0 / ω₆ γ 2) := by
  rintro ⟨q, hq⟩
  obtain ⟨_, hcos1, hcos3⟩ := two_cos_two_pi_div_seven_identities
  set y : ℝ := 2 * Real.cos (2 * Real.pi / 7)
  have hcos3_ne : Real.cos (3 * Real.pi / 7) ≠ 0 := by
    have hp := (cos_ω₆_pos 2).ne'; norm_num at hp; exact hp
  rw [ω₆_ratio_eq hγ] at hq; norm_num at hq; rw [hcos1, hcos3] at hq
  have hmul := (div_eq_iff (by rw [← hcos3]; exact mul_ne_zero two_ne_zero hcos3_ne)).mp hq.symm
  have hquad : ((1 + q : ℚ) : ℝ) * y ^ 2 + ((1 : ℚ) : ℝ) * y + ((-1 - 2 * q : ℚ) : ℝ) = 0 := by
    push_cast; linarith
  exact one_ne_zero (rat_quadratic_two_cos_two_pi_div_seven_eq_zero hquad).2.1

/-- Irrationality of the middle-to-slowest $N = 6$ frequency ratio $\omega_2 / \omega_3$ for
$\gamma \neq 0$. -/
theorem irrational_ω₆_one_div_two {γ : ℝ} (hγ : γ ≠ 0) : Irrational (ω₆ γ 1 / ω₆ γ 2) := by
  rintro ⟨q, hq⟩
  obtain ⟨_, _, hcos3⟩ := two_cos_two_pi_div_seven_identities
  set y : ℝ := 2 * Real.cos (2 * Real.pi / 7)
  have hcos3_ne : Real.cos (3 * Real.pi / 7) ≠ 0 := by
    have hp := (cos_ω₆_pos 2).ne'; norm_num at hp; exact hp
  rw [ω₆_ratio_eq hγ] at hq; norm_num at hq
  rw [show 2 * Real.cos (2 * Real.pi / 7) = y from rfl, hcos3] at hq
  have hmul := (div_eq_iff (by rw [← hcos3]; exact mul_ne_zero two_ne_zero hcos3_ne)).mp hq.symm
  have hquad : (q : ℝ) * y ^ 2 + ((1 : ℚ) : ℝ) * y + ((-2 * q : ℚ) : ℝ) = 0 := by
    push_cast; linarith
  exact one_ne_zero (rat_quadratic_two_cos_two_pi_div_seven_eq_zero hquad).2.1

/-- Irrationality of the first-to-middle $N = 6$ frequency ratio $\omega_1 / \omega_2$ for
$\gamma \neq 0$. -/
theorem irrational_ω₆_zero_div_one {γ : ℝ} (hγ : γ ≠ 0) : Irrational (ω₆ γ 0 / ω₆ γ 1) := by
  rintro ⟨q, hq⟩
  obtain ⟨_, hcos1, _⟩ := two_cos_two_pi_div_seven_identities
  set y : ℝ := 2 * Real.cos (2 * Real.pi / 7)
  have hcos2_ne : Real.cos (2 * Real.pi / 7) ≠ 0 := by
    have hp := (cos_ω₆_pos 1).ne'; norm_num at hp; exact hp
  rw [ω₆_ratio_eq hγ] at hq; norm_num at hq
  rw [hcos1, show 2 * Real.cos (2 * Real.pi / 7) = y from rfl] at hq
  have hmul := (div_eq_iff (mul_ne_zero two_ne_zero hcos2_ne)).mp hq.symm
  have hquad : ((1 : ℚ) : ℝ) * y ^ 2 + ((1 - q : ℚ) : ℝ) * y + ((-1 : ℚ) : ℝ) = 0 := by
    push_cast; linarith
  exact one_ne_zero (rat_quadratic_two_cos_two_pi_div_seven_eq_zero hquad).1

/-- Complete pairwise irrationality of all distinct $N = 6$ positive eigenfrequency ratios for
$\gamma \neq 0$. -/
theorem irrational_ω₆_div {γ : ℝ} (hγ : γ ≠ 0) {a b : Fin 3} (hab : a ≠ b) :
    Irrational (ω₆ γ a / ω₆ γ b) := by
  have hinv : ∀ {x : ℝ}, Irrational x → Irrational x⁻¹ := fun hx ⟨q, hq⟩ ↦ by
    by_cases hq0 : q = 0
    · subst hq0; simp only [Rat.cast_zero, eq_comm, inv_eq_zero] at hq; exact hx.ne_zero hq
    · exact hx ⟨q⁻¹, by rw [Rat.cast_inv, hq, inv_inv]⟩
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl hab
    | exact irrational_ω₆_zero_div_one hγ
    | exact irrational_ω₆_zero_div_two hγ
    | exact irrational_ω₆_one_div_two hγ
    | (rw [← inv_div]; exact hinv (irrational_ω₆_zero_div_one hγ))
    | (rw [← inv_div]; exact hinv (irrational_ω₆_zero_div_two hγ))
    | (rw [← inv_div]; exact hinv (irrational_ω₆_one_div_two hγ))

/-- Cumulative multi-frequency phase-synchronization residual
$\epsilon_k = \sum_{m=1}^2 |k(\omega_m/\omega_3) - \mathrm{round}(k(\omega_m/\omega_3))|$
after $k$ slow cycles of $\omega_3$. -/
noncomputable def phaseSyncResidual (k : ℕ) (ω₁ ω₂ ω₃ : ℝ) : ℝ :=
  |(k : ℝ) * (ω₁ / ω₃) - (round ((k : ℝ) * (ω₁ / ω₃)) : ℝ)| +
    |(k : ℝ) * (ω₂ / ω₃) - (round ((k : ℝ) * (ω₂ / ω₃)) : ℝ)|

theorem phaseSyncResidual_def (k : ℕ) (ω₁ ω₂ ω₃ : ℝ) : phaseSyncResidual k ω₁ ω₂ ω₃ =
    |(k : ℝ) * (ω₁ / ω₃) - (round ((k : ℝ) * (ω₁ / ω₃)) : ℝ)| +
      |(k : ℝ) * (ω₂ / ω₃) - (round ((k : ℝ) * (ω₂ / ω₃)) : ℝ)| := by rfl

@[simp]
theorem phaseSyncResidual_apply (k : ℕ) (ω₁ ω₂ ω₃ : ℝ) : phaseSyncResidual k ω₁ ω₂ ω₃ =
    |(k : ℝ) * (ω₁ / ω₃) - (round ((k : ℝ) * (ω₁ / ω₃)) : ℝ)| +
      |(k : ℝ) * (ω₂ / ω₃) - (round ((k : ℝ) * (ω₂ / ω₃)) : ℝ)| := by rfl

private lemma mul_sub_round_ne_zero_of_irrational {x : ℝ} (hx : Irrational x) {k : ℕ}
    (hk : 1 ≤ k) : (k : ℝ) * x - (round ((k : ℝ) * x) : ℝ) ≠ 0 := fun h0 ↦
  hx ⟨(round ((k : ℝ) * x) : ℚ) / (k : ℚ), by
    push_cast; rw [div_eq_iff (by positivity : (k : ℝ) ≠ 0)]; linarith⟩

/-- Strict positivity of the $N = 6$ phase-synchronization residual for every $\gamma \neq 0$ and
every positive slow-cycle count $k \ge 1$. -/
theorem phaseSyncResidual_ω₆_pos {γ : ℝ} (hγ : γ ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    0 < phaseSyncResidual k (ω₆ γ 0) (ω₆ γ 1) (ω₆ γ 2) := by
  rw [phaseSyncResidual_def]
  exact add_pos
    (abs_pos.mpr (mul_sub_round_ne_zero_of_irrational (irrational_ω₆_zero_div_two hγ) hk))
    (abs_pos.mpr (mul_sub_round_ne_zero_of_irrational (irrational_ω₆_one_div_two hγ) hk))

/-- Specialization to coupling $\gamma = 2$: no positive integer cycle count $k \ge 1$ achieves
zero phase-synchronization residual. -/
theorem phaseSyncResidual_ω₆_two_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < phaseSyncResidual k (ω₆ 2 0) (ω₆ 2 1) (ω₆ 2 2) :=
  phaseSyncResidual_ω₆_pos two_ne_zero hk

end Papers.arxiv_2607_18995
