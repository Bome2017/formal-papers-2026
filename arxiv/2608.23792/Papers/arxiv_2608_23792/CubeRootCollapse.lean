module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "Collapsing Fifty
   Dilogarithm Arguments to Five Terms over $\mathbb{Q}\bigl(u,\sqrt{4-3u^{2}}\bigr)$",
   arXiv:2608.23792 (v1), https://arxiv.org/abs/2608.23792. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23792.BlockRecombination
public import Papers.arxiv_2608_23792.QuarticBases
public import Papers.arxiv_2608_23792.RogersDilogarithm

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Cube-Root Conjugate-Pair Collapse and Supercritical Radical Limits

This module formalizes the $n = 3$ cube-root distribution relation for the principal complex
dilogarithm $\mathrm{Li}_2$, the exact algebraic conjugate-pair cube-root criterion (including a
counterexample to the printed radius sign in Lemma ), and the upper-half-plane
radical limits and conjugate-pair evaluations at the totally real $\mathbb{Q}(\sqrt{33})$ quartic
ladder parameters $u_1, u_2 > 2 / \sqrt{3}$ in Lean under standard Lean axioms:
* the primitive cube roots of unity `omegaPos`, `omegaNeg` ($e^{\pm 2\pi i / 3}$) and their
  algebraic and half-angle exponential identities;
* the closed-unit-disk $n = 3$ distribution relation
  $\mathrm{Li}_2(z) + \mathrm{Li}_2(z e^{2\pi i / 3}) + \mathrm{Li}_2(z e^{-2\pi i / 3}) =
  \frac{1}{3}\mathrm{Li}_2(z^3)$, together with its conjugate-pair collapse forms;
* the exact algebraic equivalence characterizing when $\{(a + w)/h, (a - w)/h\} =
  \{\rho e^{2\pi i / 3}, \rho e^{-2\pi i / 3}\}$ ($w / a = \pm i\sqrt{3}$ and $\rho = -2a / h$),
  and a counterexample disproving the printed radius sign $\rho = 2a / h$;
* the upper-half-plane boundary limit $\lim_{\varepsilon \to 0^+} r(u + i\varepsilon) =
  -i\sqrt{3u^2 - 4}$ for $u > 2 / \sqrt{3}$, algebraic relations for $(u_1, \rho_1)$ and
  $(u_2, \rho_2)$, radical ratios, and all four conjugate-pair collapse evaluations.

## Main declarations

* `Papers.arxiv_2608_23792.omegaPos`, `Papers.arxiv_2608_23792.omegaNeg`,
  `Papers.arxiv_2608_23792.exp_pi_div_three`, `Papers.arxiv_2608_23792.omega_alg`
* `Papers.arxiv_2608_23792.polylog_two_cube_root_distribution`,
  `Papers.arxiv_2608_23792.polylog_two_cube_roots_complex`,
  `Papers.arxiv_2608_23792.polylog_two_cube_roots_of_abs_le_one`,
  `Papers.arxiv_2608_23792.polylog_two_cube_roots`,
  `Papers.arxiv_2608_23792.conjugate_pair_eq_cube_roots_neg_iff`,
  `Papers.arxiv_2608_23792.conjugate_pair_eq_cube_roots_pos_iff`,
  `Papers.arxiv_2608_23792.conjugate_pair_eq_cube_roots_iff`,
  `Papers.arxiv_2608_23792.cube_radius_sign_counterexample`
* `Papers.arxiv_2608_23792.supercritical_bounds`,
  `Papers.arxiv_2608_23792.tendsto_polylog_two_of_slit`,
  `Papers.arxiv_2608_23792.tendsto_clog_of_slit`,
  `Papers.arxiv_2608_23792.tendsto_radR_of_two_div_sqrt_three_lt`,
  `Papers.arxiv_2608_23792.ladder1_alg`, `Papers.arxiv_2608_23792.ladder2_alg`,
  `Papers.arxiv_2608_23792.ladderParamU1_radical_ratio`,
  `Papers.arxiv_2608_23792.ladderParamU2_radical_ratio`,
  `Papers.arxiv_2608_23792.ladder1_cube_root_args`,
  `Papers.arxiv_2608_23792.ladder2_cube_root_args`,
  `Papers.arxiv_2608_23792.ladderParamU1_conjugate_pair_neg`,
  `Papers.arxiv_2608_23792.ladderParamU1_conjugate_pair_pos`,
  `Papers.arxiv_2608_23792.ladderParamU2_conjugate_pair_neg`,
  `Papers.arxiv_2608_23792.ladderParamU2_conjugate_pair_pos`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.23792`), Section
, Subsection 8.2 (lines 989--1011) and the radical/conjugate-pair setup of
Subsection 8.3 (lines 1012--1058): Lemma  and Displays `\eqref{eq:cubecond}`,
`\eqref{eq:ladcond}`.

## Formalization notes

In `arXiv:2608.23792v1`, Lemma  (line 1009) writes $\rho = 2a(u) / h(u)$ when
$b(u)\sqrt{k(u)} / a(u) = \pm i\sqrt{3}$. Since $e^{2\pi i / 3} + e^{-2\pi i / 3} = -1$ whereas
$f_+ + f_- = 2a(u) / h(u)$, the radius matching $\rho e^{\pm 2\pi i / 3}$ is $\rho = -2a(u) / h(u)$
(`conjugate_pair_eq_cube_roots_iff`, `cube_radius_sign_counterexample`). Subsection 8.3 uses the
corrected sign $\rho_1 = -2(u_1^2 - 2) / (-(u_1 + 1)u_1) > 0$, so Subsection 8.3 holds verbatim.
-/

public section

namespace Papers.arxiv_2608_23792

open Complex Filter Set TauCeti.Polylog
open scoped Real Topology

/-! ### Subsection 8.2: Cube-Root Distribution and Conjugate-Pair Collapse -/

/-- The primitive cube root of unity $\omega_+ = e^{2\pi i / 3}$. -/
noncomputable def omegaPos : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

/-- Definitional unfolding of `omegaPos`. -/
theorem omegaPos_def : omegaPos = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3) := by rfl

/-- The primitive cube root of unity $\omega_- = e^{-2\pi i / 3}$. -/
noncomputable def omegaNeg : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * Complex.I / 3)

/-- Definitional unfolding of `omegaNeg`. -/
theorem omegaNeg_def : omegaNeg = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I / 3) := by rfl

private lemma omegaPos_eq : omegaPos = (-1 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2 := by
  rw [omegaPos_def, show 2 * (Real.pi : ℂ) * Complex.I / 3 =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

private lemma omegaNeg_eq : omegaNeg = (-1 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2 := by
  rw [omegaNeg_def, show -2 * (Real.pi : ℂ) * Complex.I / 3 =
      ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

/-- Half-angle identities $e^{i\pi / 3} = -\omega_-$ and $e^{-i\pi / 3} = -\omega_+$. -/
theorem exp_pi_div_three :
    Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) = -omegaNeg ∧
      Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) = -omegaPos := by
  have hp : Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      (1 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring
  have hn : Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) =
      (1 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2 := by
    rw [show -(((Real.pi / 3 : ℝ) : ℂ) * Complex.I) = ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring
  rw [hp, hn, omegaPos_eq, omegaNeg_eq]; exact ⟨by ring, by ring⟩

private lemma norm_omega : ‖omegaPos‖ = 1 ∧ ‖omegaNeg‖ = 1 :=
  ⟨by rw [omegaPos_def, show 2 * (Real.pi : ℂ) * Complex.I / 3 =
        ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _,
   by rw [omegaNeg_def, show -2 * (Real.pi : ℂ) * Complex.I / 3 =
        ((-2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _⟩

/-- Basic algebraic identities satisfied by `omegaPos` and `omegaNeg`. -/
theorem omega_alg :
    omegaPos + omegaNeg = -1 ∧ omegaPos - omegaNeg = Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) ∧
      omegaPos * omegaNeg = 1 ∧ omegaPos ^ 2 = omegaNeg ∧ omegaNeg ^ 2 = omegaPos ∧
      omegaPos ^ 3 = 1 ∧ omegaNeg ^ 3 = 1 := by
  set s : ℂ := Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)
  have hs2 : s ^ 2 = -3 := by
    dsimp [s]; rw [mul_pow, Complex.I_sq, show (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  rw [omegaPos_eq, omegaNeg_eq]
  exact ⟨by ring, by ring, by linear_combination -(1 / 4 : ℂ) * hs2,
    by linear_combination (1 / 4 : ℂ) * hs2, by linear_combination (1 / 4 : ℂ) * hs2,
    by linear_combination ((-3 + s) / 8) * hs2, by linear_combination ((-3 - s) / 8) * hs2⟩

private lemma eq_of_hasSum_group_three {u v : ℕ → ℂ} {S T : ℂ}
    (hu : HasSum u S) (hv : HasSum v T)
    (huv : ∀ m : ℕ, u (3 * m) + u (3 * m + 1) + u (3 * m + 2) = v m) : S = T := by
  have hsum : ∀ M : ℕ, (∑ k ∈ Finset.range (3 * M), u k) = ∑ m ∈ Finset.range M, v m := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 3 * (M + 1) = 3 * M + 1 + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
        show ∑ m ∈ Finset.range M, v m + u (3 * M) + u (3 * M + 1) + u (3 * M + 2) =
          ∑ m ∈ Finset.range M, v m + (u (3 * M) + u (3 * M + 1) + u (3 * M + 2)) by ring, huv M]
  exact tendsto_nhds_unique (funext hsum ▸ hu.tendsto_sum_nat.comp
    (StrictMono.tendsto_atTop fun a b h ↦ by omega)) hv.tendsto_sum_nat

/-- Closed-unit-disk $n = 3$ distribution relation for the principal complex dilogarithm:
for $\|z\| \le 1$,
$\mathrm{Li}_2(z) + \mathrm{Li}_2(z e^{2\pi i / 3}) + \mathrm{Li}_2(z e^{-2\pi i / 3}) =
\frac{1}{3}\mathrm{Li}_2(z^3)$. -/
theorem polylog_two_cube_root_distribution {z : ℂ} (hz : ‖z‖ ≤ 1) :
    polylog 2 z + polylog 2 (z * Complex.exp (2 * Real.pi * Complex.I / 3)) +
        polylog 2 (z * Complex.exp (-2 * Real.pi * Complex.I / 3)) =
      (1 / 3 : ℂ) * polylog 2 (z ^ 3) := by
  change polylog 2 z + polylog 2 (z * omegaPos) + polylog 2 (z * omegaNeg) =
    (1 / 3 : ℂ) * polylog 2 (z ^ 3)
  obtain ⟨hsum_om, _, _, hsq_pos, hsq_neg, hcub_pos, hcub_neg⟩ := omega_alg
  have hz_pos : ‖z * omegaPos‖ ≤ 1 := by rw [norm_mul, norm_omega.1, mul_one]; exact hz
  have hz_neg : ‖z * omegaNeg‖ ≤ 1 := by rw [norm_mul, norm_omega.2, mul_one]; exact hz
  have hz3 : ‖z ^ 3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz
  refine eq_of_hasSum_group_three
    (((hasSum_polylog_two hz).add (hasSum_polylog_two hz_pos)).add (hasSum_polylog_two hz_neg))
    ((hasSum_polylog_two hz3).mul_left (1 / 3 : ℂ)) fun m ↦ ?_
  have h1 : omegaPos ^ (3 * m + 1) = omegaPos ∧ omegaNeg ^ (3 * m + 1) = omegaNeg ∧
      omegaPos ^ (3 * m + 1 + 1) = omegaNeg ∧ omegaNeg ^ (3 * m + 1 + 1) = omegaPos ∧
      omegaPos ^ (3 * m + 2 + 1) = 1 ∧ omegaNeg ^ (3 * m + 2 + 1) = 1 :=
    ⟨by rw [pow_add, pow_mul, hcub_pos, one_pow, one_mul, pow_one],
     by rw [pow_add, pow_mul, hcub_neg, one_pow, one_mul, pow_one],
     by rw [show 3 * m + 1 + 1 = 3 * m + 2 by omega, pow_add, pow_mul, hcub_pos, one_pow,
          one_mul, hsq_pos],
     by rw [show 3 * m + 1 + 1 = 3 * m + 2 by omega, pow_add, pow_mul, hcub_neg, one_pow,
          one_mul, hsq_neg],
     by rw [show 3 * m + 2 + 1 = 3 * (m + 1) by omega, pow_mul, hcub_pos, one_pow],
     by rw [show 3 * m + 2 + 1 = 3 * (m + 1) by omega, pow_mul, hcub_neg, one_pow]⟩
  have hm1_ne : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  simp only [mul_pow, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2, mul_one]
  have ht0 : z ^ (3 * m + 1) / (((3 * m : ℕ) : ℂ) + 1) ^ 2 +
      z ^ (3 * m + 1) * omegaPos / (((3 * m : ℕ) : ℂ) + 1) ^ 2 +
      z ^ (3 * m + 1) * omegaNeg / (((3 * m : ℕ) : ℂ) + 1) ^ 2 = 0 := by
    linear_combination (z ^ (3 * m + 1) / (((3 * m : ℕ) : ℂ) + 1) ^ 2) * hsum_om
  have ht1 : z ^ (3 * m + 1 + 1) / (((3 * m + 1 : ℕ) : ℂ) + 1) ^ 2 +
      z ^ (3 * m + 1 + 1) * omegaNeg / (((3 * m + 1 : ℕ) : ℂ) + 1) ^ 2 +
      z ^ (3 * m + 1 + 1) * omegaPos / (((3 * m + 1 : ℕ) : ℂ) + 1) ^ 2 = 0 := by
    linear_combination (z ^ (3 * m + 1 + 1) / (((3 * m + 1 : ℕ) : ℂ) + 1) ^ 2) * hsum_om
  rw [ht0, ht1, zero_add, zero_add,
    show z ^ (3 * m + 2 + 1) = (z ^ 3) ^ (m + 1) by
      rw [show 3 * m + 2 + 1 = 3 * (m + 1) by omega, pow_mul],
    show ((3 * m + 2 : ℕ) : ℂ) + 1 = 3 * ((m : ℂ) + 1) by push_cast; ring]
  field_simp [hm1_ne]; ring

/-- Closed-unit-disk cube-root pair identity for the principal complex dilogarithm:
for $\|z\| \le 1$,
$\mathrm{Li}_2(z e^{2\pi i / 3}) + \mathrm{Li}_2(z e^{-2\pi i / 3}) =
-\mathrm{Li}_2(z) + \frac{1}{3}\mathrm{Li}_2(z^3)$. -/
theorem polylog_two_cube_roots_complex {z : ℂ} (hz : ‖z‖ ≤ 1) :
    polylog 2 (z * Complex.exp (2 * Real.pi * Complex.I / 3)) +
        polylog 2 (z * Complex.exp (-2 * Real.pi * Complex.I / 3)) =
      -polylog 2 z + (1 / 3 : ℂ) * polylog 2 (z ^ 3) := by
  linear_combination polylog_two_cube_root_distribution hz

/-- Real-parameter cube-root pair collapse on $[-1, 1]$: for $|\rho| \le 1$,
$\mathrm{Li}_2(\rho e^{2\pi i / 3}) + \mathrm{Li}_2(\rho e^{-2\pi i / 3}) =
-\mathrm{Li}_2(\rho) + \frac{1}{3}\mathrm{Li}_2(\rho^3)$. -/
theorem polylog_two_cube_roots_of_abs_le_one {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    polylog 2 ((ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3)) +
        polylog 2 ((ρ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 3)) =
      -polylog 2 (ρ : ℂ) + (1 / 3 : ℂ) * polylog 2 ((ρ ^ 3 : ℝ) : ℂ) := by
  simpa [Complex.ofReal_pow] using
    polylog_two_cube_roots_complex (z := (ρ : ℂ)) (by simpa [Complex.norm_real] using hρ)

/-- Cube-root conjugate-pair identity for $0 < \rho < 1$:
$\mathrm{Li}_2(\rho e^{2\pi i / 3}) + \mathrm{Li}_2(\rho e^{-2\pi i / 3}) =
-\mathrm{Li}_2(\rho) + \frac{1}{3}\mathrm{Li}_2(\rho^3)$. -/
theorem polylog_two_cube_roots {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    polylog 2 ((ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3)) +
        polylog 2 ((ρ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 3)) =
      -polylog 2 (ρ : ℂ) + (1 / 3 : ℂ) * polylog 2 ((ρ ^ 3 : ℝ) : ℂ) :=
  polylog_two_cube_roots_of_abs_le_one (abs_le.mpr ⟨by linarith, hρ1.le⟩)

/-- Ordered algebraic criterion for $(a + w) / h = \rho e^{2\pi i / 3}$ and
$(a - w) / h = \rho e^{-2\pi i / 3}$ when $a \neq 0$ and $h \neq 0$. -/
theorem conjugate_pair_eq_cube_roots_neg_iff {a w h ρ : ℂ} (ha : a ≠ 0) (hh : h ≠ 0) :
    (a + w) / h = ρ * Complex.exp (2 * Real.pi * Complex.I / 3) ∧
        (a - w) / h = ρ * Complex.exp (-2 * Real.pi * Complex.I / 3) ↔
      w / a = -Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) ∧ ρ = -2 * a / h := by
  change (a + w) / h = ρ * omegaPos ∧ (a - w) / h = ρ * omegaNeg ↔
    w / a = -Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) ∧ ρ = -2 * a / h
  constructor
  · rintro ⟨h1, h2⟩
    have hsum : 2 * a / h = -ρ := by
      have hs : (a + w) / h + (a - w) / h = ρ * (omegaPos + omegaNeg) := by
        linear_combination h1 + h2
      rw [omega_alg.1, show (a + w) / h + (a - w) / h = 2 * a / h by ring] at hs
      linear_combination hs
    have hρ : ρ = -2 * a / h := by rw [neg_mul, neg_div]; linear_combination hsum
    have hdiff : 2 * w / h = ρ * (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) := by
      have hd : (a + w) / h - (a - w) / h = ρ * (omegaPos - omegaNeg) := by
        linear_combination h1 - h2
      rwa [omega_alg.2.1, show (a + w) / h - (a - w) / h = 2 * w / h by ring] at hd
    rw [hρ] at hdiff; refine ⟨(div_eq_iff ha).mpr ?_, hρ⟩
    field_simp [hh] at hdiff; linear_combination hdiff
  · rintro ⟨hw, rfl⟩
    rw [(div_eq_iff ha).mp hw, omegaPos_eq, omegaNeg_eq]
    exact ⟨by field_simp [hh]; ring, by field_simp [hh]; ring⟩

/-- Ordered algebraic criterion for $(a + w) / h = \rho e^{-2\pi i / 3}$ and
$(a - w) / h = \rho e^{2\pi i / 3}$ when $a \neq 0$ and $h \neq 0$. -/
theorem conjugate_pair_eq_cube_roots_pos_iff {a w h ρ : ℂ} (ha : a ≠ 0) (hh : h ≠ 0) :
    (a + w) / h = ρ * Complex.exp (-2 * Real.pi * Complex.I / 3) ∧
        (a - w) / h = ρ * Complex.exp (2 * Real.pi * Complex.I / 3) ↔
      w / a = Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) ∧ ρ = -2 * a / h := by
  have h := conjugate_pair_eq_cube_roots_neg_iff (a := a) (w := -w) (h := h) (ρ := ρ) ha hh
  rw [show a + -w = a - w by ring, show a - -w = a + w by ring, neg_div, and_comm] at h
  rw [h]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination -h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linear_combination -h1, h2⟩⟩

private lemma pair_set_eq_iff {α : Type*} (x₁ x₂ y₁ y₂ : α) :
    ({x₁, x₂} : Set α) = {y₁, y₂} ↔ (x₁ = y₁ ∧ x₂ = y₂) ∨ (x₁ = y₂ ∧ x₂ = y₁) := by
  constructor
  · intro h
    simp only [Set.ext_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    have hx1 := (h x₁).mp (Or.inl rfl)
    have hx2 := (h x₂).mp (Or.inr rfl)
    have hy1 := (h y₁).mpr (Or.inl rfl)
    have hy2 := (h y₂).mpr (Or.inr rfl)
    rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [Set.pair_comm]

/-- Exact algebraic characterization of when a conjugate pair $\{(a + w) / h, (a - w) / h\}$
coincides with the scaled primitive cube roots of unity $\{\rho e^{2\pi i / 3},
\rho e^{-2\pi i / 3}\}$: for $a \neq 0$ and $h \neq 0$, this holds if and only if
$w / a = \pm i\sqrt{3}$ and $\rho = -2a / h$. -/
theorem conjugate_pair_eq_cube_roots_iff {a w h ρ : ℂ} (ha : a ≠ 0) (hh : h ≠ 0) :
    ({(a + w) / h, (a - w) / h} : Set ℂ) =
        {ρ * Complex.exp (2 * Real.pi * Complex.I / 3),
          ρ * Complex.exp (-2 * Real.pi * Complex.I / 3)} ↔
      (w / a = Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) ∨
          w / a = -Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) ∧
        ρ = -2 * a / h := by
  rw [pair_set_eq_iff, conjugate_pair_eq_cube_roots_neg_iff ha hh,
    conjugate_pair_eq_cube_roots_pos_iff ha hh]
  tauto

/-- Concrete witness demonstrating that setting $\rho_{\mathrm{lit}} = 2a / h$ instead of
$-2a / h$ when $w / a = i\sqrt{3}$ does not yield the cube-root evaluation
$-\mathrm{Li}_2(\rho_{\mathrm{lit}}) + \frac{1}{3}\mathrm{Li}_2(\rho_{\mathrm{lit}}^3)$:
for $a = 1$, $w = i\sqrt{3}$, $h = 4$, one has $\rho_{\mathrm{lit}} = 1 / 2 \in (0, 1)$, while
$\mathrm{Li}_2((a + w) / h) + \mathrm{Li}_2((a - w) / h) \neq
-\mathrm{Li}_2(1 / 2) + \frac{1}{3}\mathrm{Li}_2(1 / 8)$. -/
theorem cube_radius_sign_counterexample :
    let a : ℂ := 1; let w : ℂ := Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)
    let h : ℂ := 4; let ρ_lit : ℝ := 1 / 2
    w / a = Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) ∧ (ρ_lit : ℂ) = 2 * a / h ∧
      0 < ρ_lit ∧ ρ_lit < 1 ∧
      polylog 2 ((a + w) / h) + polylog 2 ((a - w) / h) ≠
        -polylog 2 (ρ_lit : ℂ) + (1 / 3 : ℂ) * polylog 2 ((ρ_lit ^ 3 : ℝ) : ℂ) := by
  intro a w h ρ_lit
  refine ⟨by simp [a, w], by dsimp [a, h, ρ_lit]; norm_num, by norm_num [ρ_lit],
    by norm_num [ρ_lit], ?_⟩
  obtain ⟨hp, hn⟩ := (conjugate_pair_eq_cube_roots_pos_iff (a := a) (w := w) (h := h)
    (ρ := (-1 / 2 : ℂ)) (by norm_num [a]) (by norm_num [h])).mpr
    ⟨by simp [a, w], by dsimp [a, h]; norm_num⟩
  have hlhs : polylog 2 ((a + w) / h) + polylog 2 ((a - w) / h) =
      -polylog 2 ((-1 / 2 : ℝ) : ℂ) + (1 / 3 : ℂ) * polylog 2 (((-1 / 2 : ℝ) ^ 3 : ℝ) : ℂ) := by
    rw [hp, hn, add_comm]
    simpa using polylog_two_cube_roots_of_abs_le_one (ρ := -1 / 2) (by norm_num)
  have hdup : ∀ x : ℝ, |x| ≤ 1 →
      MultipleZeta.polylog 2 x + MultipleZeta.polylog 2 (-x) =
        (1 / 2 : ℝ) * MultipleZeta.polylog 2 (x ^ 2) := fun x hx ↦ by
    have hc := polylog_two_add_polylog_two_neg (z := (x : ℂ))
      (by simpa [Complex.norm_real] using hx)
    have hx2 : |x ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
    rw [show (-(x : ℂ)) = ((-x : ℝ) : ℂ) by push_cast; rfl,
      show (x : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_multipleZeta_polylog_two_eq hx,
      ← ofReal_multipleZeta_polylog_two_eq (by simpa using hx),
      ← ofReal_multipleZeta_polylog_two_eq hx2] at hc
    exact Complex.ofReal_injective (by push_cast; exact hc)
  intro heq
  rw [hlhs, ← ofReal_multipleZeta_polylog_two_eq (by norm_num),
    ← ofReal_multipleZeta_polylog_two_eq (by norm_num),
    ← ofReal_multipleZeta_polylog_two_eq (by norm_num [ρ_lit]),
    ← ofReal_multipleZeta_polylog_two_eq (by norm_num [ρ_lit])] at heq
  have hre := congrArg Complex.re heq
  simp only [ρ_lit, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hre
  rw [show ((1 / 3 : ℂ)).re = 1 / 3 by norm_num,
    show ((-1 / 2 : ℝ)) ^ 3 = -(1 / 8 : ℝ) by norm_num,
    show ((1 / 2 : ℝ)) ^ 3 = 1 / 8 by norm_num] at hre
  have hd1 := hdup (1 / 2) (by norm_num); have hd2 := hdup (1 / 8) (by norm_num)
  have hb_half_lo : (1 / 2 : ℝ) ≤ MultipleZeta.polylog 2 (1 / 2) :=
    MultipleZeta.self_le_polylog_two (by norm_num) (by norm_num)
  have hb_hi : ∀ x : ℝ, 0 ≤ x → x < 1 → MultipleZeta.polylog 2 x ≤ x + x ^ 2 := fun x hx0 hx1 ↦ by
    have h := MultipleZeta.polylog_two_sub_sum_Icc_le hx0 hx1.le (n := 1) le_rfl
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.cast_one, one_pow,
      div_one] at h
    rw [show (1 + 1 : ℕ) = 2 from rfl] at h; linarith
  have hb_qtr_hi := hb_hi (1 / 4) (by norm_num) (by norm_num)
  have hb_eighth_hi := hb_hi (1 / 8) (by norm_num) (by norm_num)
  have hb_64_lo : 0 ≤ MultipleZeta.polylog 2 ((1 / 8 : ℝ) ^ 2) :=
    (by norm_num : (0 : ℝ) ≤ (1 / 8) ^ 2).trans
      (MultipleZeta.self_le_polylog_two (by norm_num) (by norm_num))
  norm_num at hd1 hd2 hb_qtr_hi hb_eighth_hi hb_64_lo hre; linarith

/-! ### Subsection 8.3: Supercritical Radical Limits and Conjugate-Pair Evaluations -/

/-- Supercritical lower bounds for $u > 2 / \sqrt{3}$: $u > 0$, $u > 1$, and $3u^2 - 4 > 0$. -/
theorem supercritical_bounds {u : ℝ} (hu : 2 / Real.sqrt 3 < u) :
    0 < u ∧ 1 < u ∧ 0 < 3 * u ^ 2 - 4 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hu_pos : 0 < u := (div_pos zero_lt_two hs3_pos).trans hu
  have hsq : (2 / Real.sqrt 3) ^ 2 < u ^ 2 :=
    pow_lt_pow_left₀ hu (div_nonneg zero_le_two hs3_pos.le) two_ne_zero
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq
  exact ⟨hu_pos, by nlinarith, by linarith⟩

/-- Composition of `polylog 2` with a filter limit landing off $[1, \infty)$. -/
theorem tendsto_polylog_two_of_slit {l : Filter ℝ} {g : ℝ → ℂ} {w : ℂ}
    (hg : Tendsto g l (𝓝 w)) (hw : 1 - w ∈ Complex.slitPlane) :
    Tendsto (fun ε : ℝ ↦ polylog 2 (g ε)) l (𝓝 (polylog 2 w)) :=
  (continuousOn_polylog_two_slit.continuousAt
    ((Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)).mem_nhds
      hw)).tendsto.comp hg

/-- Composition of `Complex.log` with a filter limit landing in `Complex.slitPlane`. -/
theorem tendsto_clog_of_slit {l : Filter ℝ} {g : ℝ → ℂ} {w : ℂ}
    (hg : Tendsto g l (𝓝 w)) (hw : w ∈ Complex.slitPlane) :
    Tendsto (fun ε : ℝ ↦ Complex.log (g ε)) l (𝓝 (Complex.log w)) :=
  (Complex.differentiableAt_log hw).continuousAt.tendsto.comp hg

/-- Upper-half-plane boundary limit of `radR` on the supercritical ray $u > 2 / \sqrt{3}$:
as $\varepsilon \to 0^+$, $r(u + i\varepsilon) \to -i\sqrt{3u^2 - 4}$. -/
theorem tendsto_radR_of_two_div_sqrt_three_lt {u : ℝ} (hu : 2 / Real.sqrt 3 < u) :
    Tendsto (fun ε : ℝ ↦ radR ((u : ℂ) + Complex.I * (ε : ℂ))) (𝓝[>] 0)
      (𝓝 (-Complex.I * ((Real.sqrt (3 * u ^ 2 - 4) : ℝ) : ℂ))) := by
  obtain ⟨hu_pos, _, hdisc_pos⟩ := supercritical_bounds hu
  set x : ℝ := 3 * u ^ 2 - 4
  have hx_slit : ((x : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hdisc_pos)
  have hx_ne : ((x : ℝ) : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hx_slit
  let g : ℝ → ℂ := fun ε ↦ 3 * ((u : ℂ) + Complex.I * (ε : ℂ)) ^ 2 - 4
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg0 : g 0 = ((x : ℝ) : ℂ) := by dsimp [g, x]; push_cast; ring
  have hlog_lim : Tendsto (fun ε : ℝ ↦ Complex.log (g ε)) (𝓝[>] 0)
      (𝓝 (Complex.log ((x : ℝ) : ℂ))) :=
    tendsto_clog_of_slit (hg0 ▸ hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hx_slit
  have hexp_lim : Tendsto (fun ε : ℝ ↦
      -Complex.I * Complex.exp ((1 / 2 : ℂ) * Complex.log (g ε))) (𝓝[>] 0)
      (𝓝 (-Complex.I * Complex.exp ((1 / 2 : ℂ) * Complex.log ((x : ℝ) : ℂ)))) :=
    ((Complex.continuous_exp.continuousAt.tendsto.comp
      (hlog_lim.const_mul (1 / 2 : ℂ))).const_mul (-Complex.I))
  have hval : Complex.exp ((1 / 2 : ℂ) * Complex.log ((x : ℝ) : ℂ)) =
      ((Real.sqrt x : ℝ) : ℂ) := by
    rw [← cpow_half_eq_exp_half_log hx_ne,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hdisc_pos.le (1 / 2), ← Real.sqrt_eq_rpow]
  rw [hval] at hexp_lim
  refine hexp_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : 0 < ε := hε
  have hg_ne : g ε ≠ 0 := fun h0 ↦ Complex.slitPlane_ne_zero
    (four_sub_three_sq_mem_slitPlane (u := (u : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε_pos.ne']))
    (by dsimp [g] at h0; linear_combination -h0)
  have hrad := radIR_eq_neg_radR (u := (u : ℂ) + Complex.I * (ε : ℂ))
    (mem_blockDomain_iff.mpr ⟨by simp [hε_pos], by simp [hu_pos.le]⟩)
  rw [radIR_def] at hrad; dsimp [g]
  rw [← cpow_half_eq_exp_half_log hg_ne]; linear_combination -hrad

private lemma radR_ofReal_of_two_div_sqrt_three_lt {u : ℝ} (hu : 2 / Real.sqrt 3 < u) :
    radR (u : ℂ) = Complex.I * ((Real.sqrt (3 * u ^ 2 - 4) : ℝ) : ℂ) := by
  obtain ⟨_, _, hdisc_pos⟩ := supercritical_bounds hu
  set x : ℝ := 3 * u ^ 2 - 4
  have hz_eq : 4 - 3 * (u : ℂ) ^ 2 = ((x : ℝ) : ℂ) * (-1 : ℂ) := by dsimp [x]; push_cast; ring
  have hz_ne : 4 - 3 * (u : ℂ) ^ 2 ≠ 0 := by
    rw [hz_eq]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hdisc_pos.ne') (by norm_num)
  have hsq : radR (u : ℂ) ^ 2 = (Complex.I * ((Real.sqrt x : ℝ) : ℂ)) ^ 2 := by
    rw [radR_sq, mul_pow, Complex.I_sq, show (((Real.sqrt x : ℝ) : ℂ)) ^ 2 = ((x : ℝ) : ℂ) by
      exact_mod_cast Real.sq_sqrt hdisc_pos.le]; dsimp [x]; push_cast; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have him : 0 < (radR (u : ℂ)).im := by
      rw [radR_def, cpow_half_eq_exp_half_log hz_ne, hz_eq,
        Complex.log_ofReal_mul hdisc_pos (by norm_num), Complex.log_neg_one, Complex.exp_im,
        show ((1 / 2 : ℂ) * (((Real.log x : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I)).im =
          Real.pi / 2 by simp [Complex.mul_im, Complex.add_im]; ring,
        Real.sin_pi_div_two, mul_one]
      exact Real.exp_pos _
    rw [h] at him
    simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add] at him
    linarith [Real.sqrt_pos.mpr hdisc_pos]

/-- Algebraic parametrization and radical identities for the larger quartic ladder pair
$(u_1, \rho_1)$. -/
theorem ladder1_alg :
    let u₁ := ladderParamU1; let ρ₁ := ladderRadiusRho1
    u₁ = (1 + ρ₁ ^ 2) / (1 - ρ₁ ^ 2) ∧ ρ₁ ^ 4 + ρ₁ ^ 3 - 6 * ρ₁ ^ 2 + ρ₁ + 1 = 0 ∧
      (1 + ρ₁ ^ 2) * (1 - ρ₁ + ρ₁ ^ 2) = 2 * (1 - ρ₁ ^ 2) ^ 2 ∧
      (1 + ρ₁ ^ 2) * (1 + ρ₁ + ρ₁ ^ 2) = 8 * ρ₁ ^ 2 ∧ 0 < u₁ ^ 2 - 2 ∧
      u₁ ^ 2 - 2 = ρ₁ * (1 + ρ₁ ^ 2) / (1 - ρ₁ ^ 2) ^ 2 ∧
      Real.sqrt (3 * u₁ ^ 2 - 4) = Real.sqrt 3 * (u₁ ^ 2 - 2) := by
  intro u₁ ρ₁
  have hρ_Ioo := ladderRadiusRho1_mem_Ioo
  have h1mρ2 : 0 < 1 - ρ₁ ^ 2 := by nlinarith [hρ_Ioo.1, hρ_Ioo.2]
  obtain ⟨hu1_pos, _, _⟩ := supercritical_bounds two_div_sqrt_three_lt_ladderParamU1
  have hu_eq : u₁ = (1 + ρ₁ ^ 2) / (1 - ρ₁ ^ 2) := by
    have hmul := (eq_div_iff (by linarith : u₁ + 1 ≠ 0)).mp sq_ladderRadiusRho1
    rw [eq_div_iff h1mρ2.ne']; linear_combination -hmul
  have hQ : ρ₁ ^ 4 + ρ₁ ^ 3 - 6 * ρ₁ ^ 2 + ρ₁ + 1 = 0 := by
    have h := aeval_ladderRadiusRho1; rw [quarticBaseD4Plus_def] at h
    simpa only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, map_one, map_ofNat] using h
  have hu2_m2 : u₁ ^ 2 - 2 = ρ₁ * (1 + ρ₁ ^ 2) / (1 - ρ₁ ^ 2) ^ 2 := by
    rw [hu_eq]; field_simp [h1mρ2.ne']; linear_combination -hQ
  have hu2_pos : 0 < u₁ ^ 2 - 2 := by
    rw [hu2_m2]; exact div_pos (mul_pos hρ_Ioo.1 (by positivity)) (sq_pos_of_pos h1mρ2)
  have hrad_eq : Real.sqrt (3 * u₁ ^ 2 - 4) = Real.sqrt 3 * (u₁ ^ 2 - 2) := by
    have h1 : 3 * u₁ ^ 2 - 4 = (Real.sqrt 3 * (u₁ ^ 2 - 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      linear_combination -ladderParamU1_quartic
    rw [h1, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 3) hu2_pos.le)]
  exact ⟨hu_eq, hQ, by linear_combination -hQ, by linear_combination hQ, hu2_pos, hu2_m2, hrad_eq⟩

/-- Algebraic parametrization and radical identities for the smaller quartic ladder pair
$(u_2, \rho_2)$. -/
theorem ladder2_alg :
    let u₂ := ladderParamU2; let ρ₂ := ladderRadiusRho2
    u₂ = (1 + ρ₂ ^ 2) / (1 - ρ₂ ^ 2) ∧ ρ₂ ^ 4 - ρ₂ ^ 3 - 6 * ρ₂ ^ 2 - ρ₂ + 1 = 0 ∧
      (1 + ρ₂ ^ 2) * (1 + ρ₂ + ρ₂ ^ 2) = 2 * (1 - ρ₂ ^ 2) ^ 2 ∧
      (1 + ρ₂ ^ 2) * (1 - ρ₂ + ρ₂ ^ 2) = 8 * ρ₂ ^ 2 ∧ u₂ ^ 2 - 2 < 0 ∧
      u₂ ^ 2 - 2 = -ρ₂ * (1 + ρ₂ ^ 2) / (1 - ρ₂ ^ 2) ^ 2 ∧
      Real.sqrt (3 * u₂ ^ 2 - 4) = Real.sqrt 3 * (2 - u₂ ^ 2) := by
  intro u₂ ρ₂
  have hρ_Ioo := ladderRadiusRho2_mem_Ioo
  have h1mρ2 : 0 < 1 - ρ₂ ^ 2 := by nlinarith [hρ_Ioo.1, hρ_Ioo.2]
  obtain ⟨hu2_pos, _, _⟩ := supercritical_bounds two_div_sqrt_three_lt_ladderParamU2
  have hu_eq : u₂ = (1 + ρ₂ ^ 2) / (1 - ρ₂ ^ 2) := by
    have hmul := (eq_div_iff (by linarith : u₂ + 1 ≠ 0)).mp sq_ladderRadiusRho2
    rw [eq_div_iff h1mρ2.ne']; linear_combination -hmul
  have hQ : ρ₂ ^ 4 - ρ₂ ^ 3 - 6 * ρ₂ ^ 2 - ρ₂ + 1 = 0 := by
    have h := aeval_ladderRadiusRho2; rw [quarticBaseD4Minus_def] at h
    simpa only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, map_one, map_ofNat] using h
  have hu2_m2 : u₂ ^ 2 - 2 = -ρ₂ * (1 + ρ₂ ^ 2) / (1 - ρ₂ ^ 2) ^ 2 := by
    rw [hu_eq]; field_simp [h1mρ2.ne']; linear_combination -hQ
  have hu2_neg : u₂ ^ 2 - 2 < 0 := by
    rw [hu2_m2]; exact div_neg_of_neg_of_pos (by nlinarith [hρ_Ioo.1]) (sq_pos_of_pos h1mρ2)
  have hrad_eq : Real.sqrt (3 * u₂ ^ 2 - 4) = Real.sqrt 3 * (2 - u₂ ^ 2) := by
    have h1 : 3 * u₂ ^ 2 - 4 = (Real.sqrt 3 * (2 - u₂ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      linear_combination -ladderParamU2_quartic
    rw [h1, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 3) (by linarith))]
  exact ⟨hu_eq, hQ, by linear_combination -hQ, by linear_combination hQ, hu2_neg, hu2_m2, hrad_eq⟩

/-- Radical-to-rational ratio at the larger positive root `ladderParamU1`:
the principal value `radR u₁` satisfies `radR u₁ / (u₁^2 - 2) = i\sqrt{3}`, while the
upper-half-plane boundary limit $-i\sqrt{3u_1^2 - 4}$ satisfies
$(-i\sqrt{3u_1^2 - 4}) / (u_1^2 - 2) = -i\sqrt{3}$. -/
theorem ladderParamU1_radical_ratio :
    radR (ladderParamU1 : ℂ) / ((ladderParamU1 : ℂ) ^ 2 - 2) =
        Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) ∧
      (-Complex.I * ((Real.sqrt (3 * ladderParamU1 ^ 2 - 4) : ℝ) : ℂ)) /
          ((ladderParamU1 : ℂ) ^ 2 - 2) =
        -Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) := by
  obtain ⟨_, _, _, _, hu2_pos, _, hrad_eq⟩ := ladder1_alg
  have hne : (ladderParamU1 : ℂ) ^ 2 - 2 ≠ 0 := by
    rw [show (ladderParamU1 : ℂ) ^ 2 - 2 = ((ladderParamU1 ^ 2 - 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hu2_pos.ne'
  rw [radR_ofReal_of_two_div_sqrt_three_lt two_div_sqrt_three_lt_ladderParamU1, hrad_eq]
  push_cast; exact ⟨by field_simp [hne], by field_simp [hne]⟩

/-- Radical-to-rational ratio at the smaller positive root `ladderParamU2`:
the principal value `radR u₂` satisfies `radR u₂ / (u₂^2 - 2) = -i\sqrt{3}` (the upper sign of
$\mp i\sqrt{3}$), while the upper-half-plane boundary limit $-i\sqrt{3u_2^2 - 4}$ satisfies
$(-i\sqrt{3u_2^2 - 4}) / (u_2^2 - 2) = i\sqrt{3}$. -/
theorem ladderParamU2_radical_ratio :
    radR (ladderParamU2 : ℂ) / ((ladderParamU2 : ℂ) ^ 2 - 2) =
        -Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) ∧
      (-Complex.I * ((Real.sqrt (3 * ladderParamU2 ^ 2 - 4) : ℝ) : ℂ)) /
          ((ladderParamU2 : ℂ) ^ 2 - 2) =
        Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) := by
  obtain ⟨_, _, _, _, hu2_neg, _, hrad_eq⟩ := ladder2_alg
  have hne : (ladderParamU2 : ℂ) ^ 2 - 2 ≠ 0 := by
    rw [show (ladderParamU2 : ℂ) ^ 2 - 2 = ((ladderParamU2 ^ 2 - 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hu2_neg.ne
  rw [radR_ofReal_of_two_div_sqrt_three_lt two_div_sqrt_three_lt_ladderParamU2, hrad_eq]
  push_cast; exact ⟨by field_simp [hne]; ring, by field_simp [hne]; ring⟩

/-- Cube-root identifications for the four conjugate-pair arguments at `ladderParamU1`. -/
theorem ladder1_cube_root_args :
    let u₁ : ℂ := (ladderParamU1 : ℂ); let ρ₁ : ℂ := (ladderRadiusRho1 : ℂ)
    let r₁ : ℂ := -Complex.I * ((Real.sqrt (3 * ladderParamU1 ^ 2 - 4) : ℝ) : ℂ)
    (u₁ ^ 2 - r₁ - 2) / (-(u₁ + 1) * u₁) = ρ₁ * omegaNeg ∧
      (u₁ ^ 2 + r₁ - 2) / (-(u₁ + 1) * u₁) = ρ₁ * omegaPos ∧
      (u₁ ^ 2 - r₁ - 2) / ((u₁ + 1) * u₁) = (-ρ₁) * omegaNeg ∧
      (u₁ ^ 2 + r₁ - 2) / ((u₁ + 1) * u₁) = (-ρ₁) * omegaPos := by
  intro u₁ ρ₁ r₁
  obtain ⟨hu_eq, _, _, _, hu2_pos, hu2_m2, _⟩ := ladder1_alg
  obtain ⟨hu_pos, _, _⟩ := supercritical_bounds two_div_sqrt_three_lt_ladderParamU1
  have hρ_Ioo := ladderRadiusRho1_mem_Ioo
  have h1mρ2 : (1 - ladderRadiusRho1 ^ 2 : ℝ) ≠ 0 := by nlinarith [hρ_Ioo.1, hρ_Ioo.2]
  have ha : u₁ ^ 2 - 2 ≠ 0 := by
    rw [show u₁ ^ 2 - 2 = ((ladderParamU1 ^ 2 - 2 : ℝ) : ℂ) by dsimp [u₁]; push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hu2_pos.ne'
  have hh_pos : (u₁ + 1) * u₁ ≠ 0 := by
    dsimp [u₁]; exact mul_ne_zero (by exact_mod_cast (by linarith : ladderParamU1 + 1 ≠ 0))
      (Complex.ofReal_ne_zero.mpr hu_pos.ne')
  have hh_neg : -(u₁ + 1) * u₁ ≠ 0 := by rw [neg_mul]; exact neg_ne_zero.mpr hh_pos
  have hratio_rho : -2 * (u₁ ^ 2 - 2) / (-(u₁ + 1) * u₁) = ρ₁ := by
    have hreal : -2 * (ladderParamU1 ^ 2 - 2) / (-(ladderParamU1 + 1) * ladderParamU1) =
        ladderRadiusRho1 := by
      rw [hu2_m2, hu_eq]; field_simp [h1mρ2, (by positivity : (1 + ladderRadiusRho1 ^ 2) ≠ 0)]; ring
    dsimp [u₁, ρ₁]; exact_mod_cast hreal
  obtain ⟨hp1, hp2⟩ := (conjugate_pair_eq_cube_roots_neg_iff
    (a := u₁ ^ 2 - 2) (w := r₁) (h := -(u₁ + 1) * u₁) (ρ := ρ₁) ha hh_neg).mpr
    ⟨ladderParamU1_radical_ratio.2, hratio_rho.symm⟩
  obtain ⟨hq1, hq2⟩ := (conjugate_pair_eq_cube_roots_neg_iff
    (a := u₁ ^ 2 - 2) (w := r₁) (h := (u₁ + 1) * u₁) (ρ := -ρ₁) ha hh_pos).mpr
    ⟨ladderParamU1_radical_ratio.2, by rw [← hratio_rho]; field_simp [hh_pos, hh_neg]⟩
  rw [show u₁ ^ 2 - r₁ - 2 = (u₁ ^ 2 - 2) - r₁ by ring,
    show u₁ ^ 2 + r₁ - 2 = (u₁ ^ 2 - 2) + r₁ by ring]
  exact ⟨hp2, hp1, hq2, hq1⟩

/-- Cube-root identifications for the four conjugate-pair arguments at `ladderParamU2`. -/
theorem ladder2_cube_root_args :
    let u₂ : ℂ := (ladderParamU2 : ℂ); let ρ₂ : ℂ := (ladderRadiusRho2 : ℂ)
    let r₂ : ℂ := -Complex.I * ((Real.sqrt (3 * ladderParamU2 ^ 2 - 4) : ℝ) : ℂ)
    (u₂ ^ 2 - r₂ - 2) / (-(u₂ + 1) * u₂) = (-ρ₂) * omegaPos ∧
      (u₂ ^ 2 + r₂ - 2) / (-(u₂ + 1) * u₂) = (-ρ₂) * omegaNeg ∧
      (u₂ ^ 2 - r₂ - 2) / ((u₂ + 1) * u₂) = ρ₂ * omegaPos ∧
      (u₂ ^ 2 + r₂ - 2) / ((u₂ + 1) * u₂) = ρ₂ * omegaNeg := by
  intro u₂ ρ₂ r₂
  obtain ⟨hu_eq, _, _, _, hu2_neg, hu2_m2, _⟩ := ladder2_alg
  obtain ⟨hu_pos, _, _⟩ := supercritical_bounds two_div_sqrt_three_lt_ladderParamU2
  have hρ_Ioo := ladderRadiusRho2_mem_Ioo
  have h1mρ2 : (1 - ladderRadiusRho2 ^ 2 : ℝ) ≠ 0 := by nlinarith [hρ_Ioo.1, hρ_Ioo.2]
  have ha : u₂ ^ 2 - 2 ≠ 0 := by
    rw [show u₂ ^ 2 - 2 = ((ladderParamU2 ^ 2 - 2 : ℝ) : ℂ) by dsimp [u₂]; push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hu2_neg.ne
  have hh_pos : (u₂ + 1) * u₂ ≠ 0 := by
    dsimp [u₂]; exact mul_ne_zero (by exact_mod_cast (by linarith : ladderParamU2 + 1 ≠ 0))
      (Complex.ofReal_ne_zero.mpr hu_pos.ne')
  have hh_neg : -(u₂ + 1) * u₂ ≠ 0 := by rw [neg_mul]; exact neg_ne_zero.mpr hh_pos
  have hratio_rho : -2 * (u₂ ^ 2 - 2) / (-(u₂ + 1) * u₂) = -ρ₂ := by
    have hreal : -2 * (ladderParamU2 ^ 2 - 2) / (-(ladderParamU2 + 1) * ladderParamU2) =
        -ladderRadiusRho2 := by
      rw [hu2_m2, hu_eq]; field_simp [h1mρ2, (by positivity : (1 + ladderRadiusRho2 ^ 2) ≠ 0)]; ring
    dsimp [u₂, ρ₂]; exact_mod_cast hreal
  obtain ⟨hp1, hp2⟩ := (conjugate_pair_eq_cube_roots_pos_iff
    (a := u₂ ^ 2 - 2) (w := r₂) (h := -(u₂ + 1) * u₂) (ρ := -ρ₂) ha hh_neg).mpr
    ⟨ladderParamU2_radical_ratio.2, hratio_rho.symm⟩
  obtain ⟨hq1, hq2⟩ := (conjugate_pair_eq_cube_roots_pos_iff
    (a := u₂ ^ 2 - 2) (w := r₂) (h := (u₂ + 1) * u₂) (ρ := ρ₂) ha hh_pos).mpr
    ⟨ladderParamU2_radical_ratio.2, by
      have hneg := congrArg Neg.neg hratio_rho; rw [neg_neg] at hneg
      rw [← hneg]; field_simp [hh_pos, hh_neg]⟩
  rw [show u₂ ^ 2 - r₂ - 2 = (u₂ ^ 2 - 2) - r₂ by ring,
    show u₂ ^ 2 + r₂ - 2 = (u₂ ^ 2 - 2) + r₂ by ring]
  exact ⟨hp2, hp1, hq2, hq1⟩

/-- First conjugate-pair collapse at the larger root `ladderParamU1` and `ladderRadiusRho1`:
with $r_1 = -i\sqrt{3u_1^2 - 4}$,
$\mathrm{Li}_2\bigl(\frac{u_1^2 - r_1 - 2}{-(u_1 + 1)u_1}\bigr) +
\mathrm{Li}_2\bigl(\frac{u_1^2 + r_1 - 2}{-(u_1 + 1)u_1}\bigr) =
-\mathrm{Li}_2(\rho_1) + \frac{1}{3}\mathrm{Li}_2(\rho_1^3)$. -/
theorem ladderParamU1_conjugate_pair_neg :
    let u₁ : ℂ := (ladderParamU1 : ℂ); let ρ₁ : ℂ := (ladderRadiusRho1 : ℂ)
    let r₁ : ℂ := -Complex.I * ((Real.sqrt (3 * ladderParamU1 ^ 2 - 4) : ℝ) : ℂ)
    polylog 2 ((u₁ ^ 2 - r₁ - 2) / (-(u₁ + 1) * u₁)) +
        polylog 2 ((u₁ ^ 2 + r₁ - 2) / (-(u₁ + 1) * u₁)) =
      -polylog 2 ρ₁ + (1 / 3 : ℂ) * polylog 2 (ρ₁ ^ 3) := by
  intro u₁ ρ₁ r₁; obtain ⟨h1, h2, _, _⟩ := ladder1_cube_root_args
  have hρ := ladderRadiusRho1_mem_Ioo; rw [h1, h2, add_comm]
  simpa [ρ₁, omegaPos_def, omegaNeg_def, Complex.ofReal_pow] using
    polylog_two_cube_roots hρ.1 hρ.2

/-- Second conjugate-pair collapse at the larger root `ladderParamU1` and `ladderRadiusRho1`:
with $r_1 = -i\sqrt{3u_1^2 - 4}$,
$\mathrm{Li}_2\bigl(\frac{u_1^2 - r_1 - 2}{(u_1 + 1)u_1}\bigr) +
\mathrm{Li}_2\bigl(\frac{u_1^2 + r_1 - 2}{(u_1 + 1)u_1}\bigr) =
-\mathrm{Li}_2(-\rho_1) + \frac{1}{3}\mathrm{Li}_2(-\rho_1^3)$. -/
theorem ladderParamU1_conjugate_pair_pos :
    let u₁ : ℂ := (ladderParamU1 : ℂ); let ρ₁ : ℂ := (ladderRadiusRho1 : ℂ)
    let r₁ : ℂ := -Complex.I * ((Real.sqrt (3 * ladderParamU1 ^ 2 - 4) : ℝ) : ℂ)
    polylog 2 ((u₁ ^ 2 - r₁ - 2) / ((u₁ + 1) * u₁)) +
        polylog 2 ((u₁ ^ 2 + r₁ - 2) / ((u₁ + 1) * u₁)) =
      -polylog 2 (-ρ₁) + (1 / 3 : ℂ) * polylog 2 (-ρ₁ ^ 3) := by
  intro u₁ ρ₁ r₁; obtain ⟨_, _, h3, h4⟩ := ladder1_cube_root_args
  have hρ := ladderRadiusRho1_mem_Ioo
  have habs : |-ladderRadiusRho1| ≤ 1 := by rw [abs_neg, abs_of_pos hρ.1]; exact hρ.2.le
  rw [h3, h4, add_comm, show -ρ₁ ^ 3 = (-ρ₁) ^ 3 by ring]
  simpa [ρ₁, omegaPos_def, omegaNeg_def, Complex.ofReal_pow] using
    polylog_two_cube_roots_of_abs_le_one habs

/-- First conjugate-pair collapse at the smaller root `ladderParamU2` and `ladderRadiusRho2`,
interchanging the roles of $\rho_2$ and $-\rho_2$: with $r_2 = -i\sqrt{3u_2^2 - 4}$,
$\mathrm{Li}_2\bigl(\frac{u_2^2 - r_2 - 2}{-(u_2 + 1)u_2}\bigr) +
\mathrm{Li}_2\bigl(\frac{u_2^2 + r_2 - 2}{-(u_2 + 1)u_2}\bigr) =
-\mathrm{Li}_2(-\rho_2) + \frac{1}{3}\mathrm{Li}_2(-\rho_2^3)$. -/
theorem ladderParamU2_conjugate_pair_neg :
    let u₂ : ℂ := (ladderParamU2 : ℂ); let ρ₂ : ℂ := (ladderRadiusRho2 : ℂ)
    let r₂ : ℂ := -Complex.I * ((Real.sqrt (3 * ladderParamU2 ^ 2 - 4) : ℝ) : ℂ)
    polylog 2 ((u₂ ^ 2 - r₂ - 2) / (-(u₂ + 1) * u₂)) +
        polylog 2 ((u₂ ^ 2 + r₂ - 2) / (-(u₂ + 1) * u₂)) =
      -polylog 2 (-ρ₂) + (1 / 3 : ℂ) * polylog 2 (-ρ₂ ^ 3) := by
  intro u₂ ρ₂ r₂; obtain ⟨h1, h2, _, _⟩ := ladder2_cube_root_args
  have hρ := ladderRadiusRho2_mem_Ioo
  have habs : |-ladderRadiusRho2| ≤ 1 := by rw [abs_neg, abs_of_pos hρ.1]; exact hρ.2.le
  rw [h1, h2, show -ρ₂ ^ 3 = (-ρ₂) ^ 3 by ring]
  simpa [ρ₂, omegaPos_def, omegaNeg_def, Complex.ofReal_pow] using
    polylog_two_cube_roots_of_abs_le_one habs

/-- Second conjugate-pair collapse at the smaller root `ladderParamU2` and `ladderRadiusRho2`:
with $r_2 = -i\sqrt{3u_2^2 - 4}$,
$\mathrm{Li}_2\bigl(\frac{u_2^2 - r_2 - 2}{(u_2 + 1)u_2}\bigr) +
\mathrm{Li}_2\bigl(\frac{u_2^2 + r_2 - 2}{(u_2 + 1)u_2}\bigr) =
-\mathrm{Li}_2(\rho_2) + \frac{1}{3}\mathrm{Li}_2(\rho_2^3)$. -/
theorem ladderParamU2_conjugate_pair_pos :
    let u₂ : ℂ := (ladderParamU2 : ℂ); let ρ₂ : ℂ := (ladderRadiusRho2 : ℂ)
    let r₂ : ℂ := -Complex.I * ((Real.sqrt (3 * ladderParamU2 ^ 2 - 4) : ℝ) : ℂ)
    polylog 2 ((u₂ ^ 2 - r₂ - 2) / ((u₂ + 1) * u₂)) +
        polylog 2 ((u₂ ^ 2 + r₂ - 2) / ((u₂ + 1) * u₂)) =
      -polylog 2 ρ₂ + (1 / 3 : ℂ) * polylog 2 (ρ₂ ^ 3) := by
  intro u₂ ρ₂ r₂; obtain ⟨_, _, h3, h4⟩ := ladder2_cube_root_args
  have hρ := ladderRadiusRho2_mem_Ioo; rw [h3, h4]
  simpa [ρ₂, omegaPos_def, omegaNeg_def, Complex.ofReal_pow] using
    polylog_two_cube_roots hρ.1 hρ.2

end Papers.arxiv_2608_23792
