module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomasz Kobos and Marin Varivoda, "A Complex Analogue of Spencer's Six Standard Deviations Theorem
and the Complex Banach--Mazur Distance", arXiv:2602.12868 (v1), https://arxiv.org/abs/2602.12868.
Original paper copyright (c) 2026 Tomasz Kobos and Marin Varivoda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2602_12868/README.md. -/

public import PaperLib.Combinatorics.Discrepancy.ComplexSpencer
public import Papers.arxiv_2602_12868.GridOrbits
public import Papers.arxiv_2602_12868.ToricBodies

/-!
# Three-Dimensional Case of the Complex Spencer Conjecture

Formalization of the main proof of Section 4 of Tomasz Kobos and Marin
Varivoda, *A Complex Analogue of Spencer's Six Standard Deviations Theorem and the Complex
Banach--Mazur Distance* (`arXiv:2602.12868v1`): non-coverability of Classes $2$, $3$, and $4$
by a single open toric body, the Class $1$ coverability characterization, impossibility of
covering the torus by three open toric bodies, and the proof of
`Discrepancy.ComplexSpencerConjectureAt 3`.

The six symmetries of the $9$-point grid and the four-orbit partition of all $126$ four-element
grid subsets are formalized in `Papers.arxiv_2602_12868.GridOrbits` and re-exported here via
`public import`.

## Main declarations

- **Non-coverability of Classes 2, 3, and 4**:
  `Papers.arxiv_2602_12868.not_isGridCoverable_rep2Grid`,
  `Papers.arxiv_2602_12868.not_isGridCoverable_rep3Grid`,
  `Papers.arxiv_2602_12868.not_isGridCoverable_rep4Grid`,
  `Papers.arxiv_2602_12868.not_isGridCoverable_of_mem_class234`,
  `Papers.arxiv_2602_12868.isGridCoverable_iff_mem_class1Grid`,
  `Papers.arxiv_2602_12868.card_le_four_of_isGridCoverable`.
- **Main three-dimensional theorems**:
  `Papers.arxiv_2602_12868.torus_not_subset_three_toricBodies`,
  `Papers.arxiv_2602_12868.complexSpencerConjectureAt_three`.
- **Re-exported from `Papers.arxiv_2602_12868.GridOrbits`**:
  `Papers.arxiv_2602_12868.gridTransformEquiv`, `Papers.arxiv_2602_12868.IsGridCoverable`,
  `Papers.arxiv_2602_12868.isGridCoverable_map_gridTransformEquiv`,
  `Papers.arxiv_2602_12868.isGridCoverable_map_gridTransformEquiv_symm`,
  `Papers.arxiv_2602_12868.rep1Grid`–`rep4Grid`,
  `Papers.arxiv_2602_12868.class1Grid`–`class4Grid`,
  `Papers.arxiv_2602_12868.grid4_mem_classes`,
  `Papers.arxiv_2602_12868.class1Grid_inter_nonempty`,
  `Papers.arxiv_2602_12868.exists_mem_class234_of_card_five`.

## Source correspondence

- Section 4 (`\label{sec3d}`, `lines 580–643` of `PaperArxiv.tex`, `arXiv:2602.12868v1`):
  `isGridCoverable_iff_mem_class1Grid`, `card_le_four_of_isGridCoverable`,
  `torus_not_subset_three_toricBodies`, and `complexSpencerConjectureAt_three` (building on
  `Papers.arxiv_2602_12868.GridOrbits`).
- Class 2 (`lines 644–646`): `not_isGridCoverable_rep2Grid`.
- Class 3 (`lines 649–704`): `not_isGridCoverable_rep3Grid`.
- Class 4 (`lines 707–789`): `not_isGridCoverable_rep4Grid`.

## Formalization Notes

- **Class 4, type 2 subcase (`PaperArxiv.tex`, `arXiv:2602.12868v1`, `lines 743–747`)**: When
  $x \ge 0$, $y \ge 0$ (so $z = x + y \ge 0$), $t > 1/2$, and $-1/2 < w < 1/2$, the paper
  applies inequalities $1$ and $3$ to conclude $-z > (-b + \sqrt{3(4-b^2)})/4 \ge 1/2$.
  However, $-z \le 0$ in this branch, whereas inequality $3$ ($4z^2 - 4bwz + b^2 > 3$) with
  $z \ge 0$ and $-1/2 \le w$ instead yields $z > 1/2$, which does not contradict $x > 1/2$
  (indeed inequalities $1$–$3$ are jointly satisfiable here; see
  `Papers.arxiv_2602_12868.erratum_lines743_747_counterexample` in `Errata.lean`). In the
  formalization, this case is closed directly from inequalities $1$ and $4$ via the elliptic-pair
  obstruction on $(x, y)$ and $(w, t)$.
- **Class 4, type 1 subcase (`PaperArxiv.tex`, `arXiv:2602.12868v1`, `line 786`)**: For $y < 0$,
  the paper asserts that $t = \cos\psi$ and $w = \cos(\psi - 2\pi/3)$ cannot both lie in the
  closed interval $[-1/2, 1/2]$ and branches on $t \notin [-1/2, 1/2]$. At boundary angles
  such as $\psi = \pi/3$ ($t = w = 1/2$) or $\psi = 4\pi/3$ ($t = w = -1/2$), both values lie
  in $[-1/2, 1/2]$. The intended exclusion is the open interval $(-1/2, 1/2)$, so at least one
  of $t, w$ belongs to $[-1, 1] \setminus (-1/2, 1/2)$, matching the hypothesis of
  `Papers.arxiv_2602_12868.not_exists_angle_opposite_sign_quad_ineq`.
-/

namespace Papers.arxiv_2602_12868

public section

private lemma cInner_fin3 (x y : Fin 3 → ℂ) :
    cInner x y = x 0 * star (y 0) + x 1 * star (y 1) + x 2 * star (y 2) := by
  rw [cInner_def, Fin.sum_univ_three, add_assoc]

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-! ### Class 2 Non-Coverability -/

private lemma parseval_dft_rows (u v w : ℂ) :
    ‖u + v + w‖ ^ 2 + ‖u + v * omega3 ^ 2 + w * omega3‖ ^ 2 +
      ‖u + v * omega3 + w * omega3 ^ 2‖ ^ 2 =
    3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have hs3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [norm_sq_eq_re_sq_add_im_sq, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, omega3_re, omega3_im, omega3_sq_re, omega3_sq_im]
  ring_nf; rw [hs3]; ring

/-- The Class 2 representative $\{(0, 0), (1, 2), (2, 1), (1, 0)\}$ is not coverable by any
single open toric body. -/
theorem not_isGridCoverable_rep2Grid : ¬ IsGridCoverable rep2Grid := by
  rintro ⟨a, ha1, haS⟩
  have homega4 : star (omega3 ^ 2) = omega3 := by
    rw [star_pow, star_omega3, show (omega3 ^ 2) ^ 2 = omega3 ^ 3 * omega3 by ring,
      omega3_cube, one_mul]
  have h00 : 3 < ‖a 0 + a 1 + a 2‖ ^ 2 := by
    simpa [cInner_fin3] using mem_toricBody_iff_sq.mp (haS (0, 0) (by decide))
  have h12 : 3 < ‖a 0 + a 1 * omega3 ^ 2 + a 2 * omega3‖ ^ 2 := by
    simpa [cInner_fin3, ZMod.val_one, pow_one, star_omega3,
      show (2 : ZMod 3).val = 2 by decide, homega4] using
      mem_toricBody_iff_sq.mp (haS (1, 2) (by decide))
  have h21 : 3 < ‖a 0 + a 1 * omega3 + a 2 * omega3 ^ 2‖ ^ 2 := by
    simpa [cInner_fin3, ZMod.val_one, pow_one, star_omega3,
      show (2 : ZMod 3).val = 2 by decide, homega4] using
      mem_toricBody_iff_sq.mp (haS (2, 1) (by decide))
  have hsum_le : ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 + ‖a 2‖ ^ 2 ≤ 3 := by
    nlinarith [norm_nonneg (a 0), norm_nonneg (a 1), norm_nonneg (a 2), ha1 0, ha1 1, ha1 2]
  linarith [parseval_dft_rows (a 0) (a 1) (a 2)]

/-! ### Trigonometric and Elliptic Obstructions for Classes 3 and 4 -/

private lemma norm_sq_add_three_eq (z₀ z₁ z₂ : ℂ) :
    ‖z₀ + z₁ + z₂‖ ^ 2 = ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 +
      2 * (z₀ * star z₁).re + 2 * (z₀ * star z₂).re + 2 * (z₁ * star z₂).re := by
  simp only [norm_sq_eq_re_sq_add_im_sq, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma re_exp_mul_star_exp (θ₁ θ₂ : ℝ) :
    (Complex.exp (Complex.I * θ₁) * star (Complex.exp (Complex.I * θ₂))).re =
      Real.cos (θ₁ - θ₂) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [← Complex.exp_add, show Complex.I * (θ₁ : ℂ) + -Complex.I * (θ₂ : ℂ) =
      ((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma norm_exp_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]
  exact Complex.norm_exp_ofReal_mul_I θ

private lemma norm_sq_exp_mid_real (b θ₀ θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * θ₀) + (b : ℂ) * Complex.exp (Complex.I * θ₁) +
        Complex.exp (Complex.I * θ₂)‖ ^ 2 =
      2 + b ^ 2 + 2 * b * (Real.cos (θ₀ - θ₁) + Real.cos (θ₁ - θ₂)) +
        2 * Real.cos (θ₀ - θ₂) := by
  rw [norm_sq_add_three_eq]
  have hn0 := norm_exp_ofReal θ₀; have hn2 := norm_exp_ofReal θ₂
  have hn1 : ‖(b : ℂ) * Complex.exp (Complex.I * θ₁)‖ ^ 2 = b ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_ofReal, mul_one, sq_abs]
  have hr01 : (Complex.exp (Complex.I * θ₀) * star ((b : ℂ) * Complex.exp (Complex.I * θ₁))).re =
      b * Real.cos (θ₀ - θ₁) := by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm (starRingEnd ℂ _), ← mul_assoc,
      mul_comm (Complex.exp (Complex.I * θ₀)), mul_assoc, Complex.re_ofReal_mul]
    exact congrArg (b * ·) (re_exp_mul_star_exp θ₀ θ₁)
  have hr12 : ((b : ℂ) * Complex.exp (Complex.I * θ₁) * star (Complex.exp (Complex.I * θ₂))).re =
      b * Real.cos (θ₁ - θ₂) := by rw [mul_assoc, Complex.re_ofReal_mul, re_exp_mul_star_exp]
  rw [hn0, one_pow, hn1, hn2, one_pow, hr01, re_exp_mul_star_exp, hr12]; ring

private lemma norm_sq_real_first_exp (b θ₁ θ₂ : ℝ) :
    ‖(b : ℂ) + Complex.exp (Complex.I * θ₁) + Complex.exp (Complex.I * θ₂)‖ ^ 2 =
      2 + b ^ 2 + 2 * b * (Real.cos θ₁ + Real.cos θ₂) + 2 * Real.cos (θ₁ - θ₂) := by
  have h := norm_sq_exp_mid_real b θ₁ 0 θ₂
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, sub_zero, zero_sub,
    Real.cos_neg] at h
  rwa [add_comm (Complex.exp (Complex.I * θ₁)) (b : ℂ)] at h

private lemma star_omega3_pow_eq_exp (k : ℕ) :
    star (omega3 ^ k) = Complex.exp (Complex.I * ((-(k : ℝ) * (2 * Real.pi / 3) : ℝ) : ℂ)) := by
  rw [omega3_def, ← Complex.exp_nat_mul, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_div₀, map_mul, Complex.conj_natCast, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat]; push_cast; ring

private lemma exists_scaled_real_coord {v : Fin 3 → ℂ} {j₀ : Fin 3} (hj₀ : ∀ k ≠ j₀, ‖v k‖ = 1) :
    ∃ v' : Fin 3 → ℂ, v' j₀ = (‖v j₀‖ : ℂ) ∧ (∀ k ≠ j₀, ‖v' k‖ = 1) ∧
      toricBody v' = toricBody v := by
  let u : ℂ := if v j₀ = 0 then 1 else star (v j₀) / (‖v j₀‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    dsimp [u]; split_ifs with h
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  have hmc : starRingEnd ℂ (v j₀) * v j₀ = (‖v j₀‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj']
  refine ⟨fun j ↦ u * v j, ?_, fun k hk ↦ by rw [norm_mul, hu, hj₀ k hk, one_mul], ?_⟩
  · dsimp [u]; split_ifs with h
    · simp [h]
    · rw [div_mul_eq_mul_div, hmc, pow_two,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]
  · ext θ; rw [mem_toricBody_iff, mem_toricBody_iff, show cInner (fun j ↦ u * v j) (toricPoint θ) =
      u * cInner v (toricPoint θ) by simp only [cInner_def, Finset.mul_sum, mul_assoc],
      norm_mul, hu, one_mul]

private lemma exists_exp_eq_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ θ : ℝ, z = Complex.exp (Complex.I * θ) := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨z, mem_sphere_zero_iff_norm.mpr (by simpa using hz)⟩
  have hcoe : Complex.exp (Complex.I * θ) = z := by
    simpa [Circle.coe_exp, mul_comm] using congrArg Subtype.val hθ
  exact ⟨θ, hcoe.symm⟩

private lemma quad_ineq_of_cos_add_sub {b γ ψ : ℝ}
    (h : 3 < 2 + b ^ 2 + 2 * b * (Real.cos (γ + ψ) + Real.cos (γ - ψ)) +
      2 * Real.cos (2 * γ)) :
    3 < 4 * Real.cos γ ^ 2 + 4 * b * Real.cos ψ * Real.cos γ + b ^ 2 := by
  rw [Real.cos_add, Real.cos_sub, Real.cos_two_mul] at h; linarith

private lemma quad_cos_add_sub {b γ ψ A B C : ℝ}
    (h : 3 < 2 + b ^ 2 + 2 * b * (Real.cos A + Real.cos B) + 2 * Real.cos C)
    (hA : Real.cos (γ + ψ) = Real.cos A) (hB : Real.cos (γ - ψ) = Real.cos B)
    (hC : Real.cos (2 * γ) = Real.cos C) :
    3 < 4 * Real.cos γ ^ 2 + 4 * b * Real.cos ψ * Real.cos γ + b ^ 2 := by
  rw [← hA, ← hB, ← hC] at h; exact quad_ineq_of_cos_add_sub h

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private lemma cos_sub_two_pi_div_three_sq_add (γ : ℝ) :
    Real.cos γ ^ 2 + Real.cos γ * Real.cos (γ - 2 * Real.pi / 3) +
      Real.cos (γ - 2 * Real.pi / 3) ^ 2 = 3 / 4 := by
  rw [Real.cos_sub, cos_two_pi_div_three, sin_two_pi_div_three]
  have hs3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsc : Real.sin γ ^ 2 + Real.cos γ ^ 2 = 1 := Real.sin_sq_add_cos_sq γ
  ring_nf; rw [hs3]; linear_combination (3 / 4 : ℝ) * hsc

private lemma cos_add_two_pi_div_three_sq_add (γ : ℝ) :
    Real.cos γ ^ 2 + Real.cos γ * Real.cos (γ + 2 * Real.pi / 3) +
      Real.cos (γ + 2 * Real.pi / 3) ^ 2 = 3 / 4 := by
  have h := cos_sub_two_pi_div_three_sq_add (-γ)
  rwa [Real.cos_neg, show -γ - 2 * Real.pi / 3 = -(γ + 2 * Real.pi / 3) by ring, Real.cos_neg] at h

private lemma cos_add_cos_add_two_pi_div_three (γ : ℝ) :
    Real.cos γ + Real.cos (γ + 2 * Real.pi / 3) = Real.cos (γ + Real.pi / 3) := by
  rw [Real.cos_add, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three,
    Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

private lemma not_both_mem_Ioo_half_of_elliptic {u v : ℝ} (h : u ^ 2 + u * v + v ^ 2 = 3 / 4) :
    ¬ (u ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧ v ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
  rintro ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩; nlinarith

private lemma not_exists_quad_elliptic {b u v p q : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (huv : u ^ 2 + u * v + v ^ 2 = 3 / 4) (hpq : p ^ 2 + p * q + q ^ 2 = 3 / 4)
    (huq : 3 < 4 * u ^ 2 + 4 * b * p * u + b ^ 2)
    (hvq : 3 < 4 * v ^ 2 + 4 * b * q * v + b ^ 2) : False := by
  have hu_pos : 0 < u := by
    by_contra! h; have h0 : u = 0 := le_antisymm h hu0; subst h0; nlinarith
  have hv_pos : 0 < v := by
    by_contra! h; have h0 : v = 0 := le_antisymm h hv0; subst h0; nlinarith
  have hb_pos : 0 < b := by
    by_contra! h; have h0 : b = 0 := le_antisymm h hb0; subst h0; nlinarith
  have hu2_lt : u ^ 2 < 3 / 4 := by nlinarith
  have hv2_lt : v ^ 2 < 3 / 4 := by nlinarith
  let U : ℝ := (1 - 2 * u ^ 2) / (2 * u); let V : ℝ := (1 - 2 * v ^ 2) / (2 * v)
  have hlower : ∀ t r : ℝ, 0 < t → t ^ 2 < 3 / 4 →
      3 < 4 * t ^ 2 + 4 * b * r * t + b ^ 2 → (1 - 2 * t ^ 2) / (2 * t) < r := by
    intro t r ht ht2 hq
    have hid : (3 - b ^ 2 - 4 * t ^ 2) - 2 * b * (1 - 2 * t ^ 2) =
        (1 - b) * (3 + b - 4 * t ^ 2) := by ring
    have hnn : 0 ≤ (1 - b) * (3 + b - 4 * t ^ 2) := by nlinarith
    have hmul : 4 * b * t * ((1 - 2 * t ^ 2) / (2 * t)) < 4 * b * r * t := by
      rw [show 4 * b * t * ((1 - 2 * t ^ 2) / (2 * t)) = 2 * b * (1 - 2 * t ^ 2) by
        field_simp [ht.ne']; ring]; linarith
    have hbt : 0 < 4 * b * t := by positivity
    nlinarith
  have hU_lt : U < p := hlower u p hu_pos hu2_lt huq
  have hV_lt : V < q := hlower v q hv_pos hv2_lt hvq
  have hlin_pos : ∀ x y : ℝ, 0 < x → 0 < y → x ^ 2 + x * y + y ^ 2 = 3 / 4 →
      0 < 2 * ((1 - 2 * x ^ 2) / (2 * x)) + (1 - 2 * y ^ 2) / (2 * y) := by
    intro x y hx hy hxy
    have hid : 6 * y * (1 - 2 * x ^ 2) + 3 * x * (1 - 2 * y ^ 2) -
        (4 * x ^ 3 + 6 * x * y ^ 2 + 8 * y ^ 3) =
        -(4 * x + 8 * y) * (x ^ 2 + x * y + y ^ 2 - 3 / 4) := by ring
    rw [hxy, sub_self, mul_zero, sub_eq_zero] at hid
    have hcalc : 6 * x * y * (2 * ((1 - 2 * x ^ 2) / (2 * x)) + (1 - 2 * y ^ 2) / (2 * y)) =
        4 * x ^ 3 + 6 * x * y ^ 2 + 8 * y ^ 3 := by field_simp [hx.ne', hy.ne']; linarith
    have hxy_pos : 0 < 6 * x * y := by positivity
    nlinarith [show 0 < 4 * x ^ 3 + 6 * x * y ^ 2 + 8 * y ^ 3 by positivity]
  have h2UV : 0 < 2 * U + V := hlin_pos u v hu_pos hv_pos huv
  have hU2V : 0 < U + 2 * V := by
    simpa [add_comm] using hlin_pos v u hv_pos hu_pos (by linarith)
  have hUV_ge : 3 / 4 ≤ U ^ 2 + U * V + V ^ 2 := by
    have hid : v ^ 2 * (1 - 2 * u ^ 2) ^ 2 + u * v * (1 - 2 * u ^ 2) * (1 - 2 * v ^ 2) +
        u ^ 2 * (1 - 2 * v ^ 2) ^ 2 - 3 * u ^ 2 * v ^ 2 - (u - v) ^ 2 * (1 + 2 * u * v) =
        (4 * u ^ 2 * v ^ 2 - 4 * u * v) * (u ^ 2 + u * v + v ^ 2 - 3 / 4) := by ring
    rw [huv, sub_self, mul_zero, sub_eq_zero] at hid
    have hcalc : 4 * u ^ 2 * v ^ 2 * (U ^ 2 + U * V + V ^ 2 - 3 / 4) =
        (u - v) ^ 2 * (1 + 2 * u * v) := by
      dsimp [U, V]; field_simp [hu_pos.ne', hv_pos.ne']; linarith
    have hnn : 0 ≤ (u - v) ^ 2 * (1 + 2 * u * v) := by positivity
    nlinarith [show 0 < 4 * u ^ 2 * v ^ 2 by positivity]
  have hdiff : p ^ 2 + p * q + q ^ 2 - (U ^ 2 + U * V + V ^ 2) =
      (p - U) * (2 * U + V) + (q - V) * (U + 2 * V) +
        ((p - U) ^ 2 + (p - U) * (q - V) + (q - V) ^ 2) := by ring
  nlinarith [show 0 < (p - U) ^ 2 + (p - U) * (q - V) + (q - V) ^ 2 by positivity]

private lemma cInner_mid_real_sq {b α β : ℝ} (p : ZMod 3 × ZMod 3) :
    ‖cInner ![Complex.exp (Complex.I * α), (b : ℂ), Complex.exp (-Complex.I * β)]
        (toricPoint (gridPoint p))‖ ^ 2 =
      2 + b ^ 2 + 2 * b * (Real.cos (α + (p.1.val : ℝ) * (2 * Real.pi / 3)) +
          Real.cos (β - (p.1.val : ℝ) * (2 * Real.pi / 3) + (p.2.val : ℝ) * (2 * Real.pi / 3))) +
        2 * Real.cos (α + β + (p.2.val : ℝ) * (2 * Real.pi / 3)) := by
  simp only [cInner_fin3, toricPoint_gridPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, star_one, mul_one, star_omega3_pow_eq_exp]
  have h1 : Complex.exp (Complex.I * ((-(p.1.val : ℝ) * (2 * Real.pi / 3) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ↑(-(p.1.val : ℝ) * (2 * Real.pi / 3))) := rfl
  have hneg : Complex.exp (-Complex.I * (β : ℂ)) *
      Complex.exp (Complex.I * ((-(p.2.val : ℝ) * (2 * Real.pi / 3) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ↑(-β - (p.2.val : ℝ) * (2 * Real.pi / 3))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, hneg, norm_sq_exp_mid_real]; congr 2 <;> [ring_nf; ring_nf]

private lemma cInner_first_real_sq {b α β : ℝ} (p : ZMod 3 × ZMod 3) :
    ‖cInner ![(b : ℂ), Complex.exp (-Complex.I * α), Complex.exp (Complex.I * β)]
        (toricPoint (gridPoint p))‖ ^ 2 =
      2 + b ^ 2 + 2 * b * (Real.cos (α + (p.1.val : ℝ) * (2 * Real.pi / 3)) +
          Real.cos (β - (p.2.val : ℝ) * (2 * Real.pi / 3))) +
        2 * Real.cos (α + β + (p.1.val : ℝ) * (2 * Real.pi / 3) -
          (p.2.val : ℝ) * (2 * Real.pi / 3)) := by
  simp only [cInner_fin3, toricPoint_gridPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, star_one, mul_one, star_omega3_pow_eq_exp]
  have h1 : Complex.exp (-Complex.I * (α : ℂ)) *
      Complex.exp (Complex.I * ((-(p.1.val : ℝ) * (2 * Real.pi / 3) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ↑(-α - (p.1.val : ℝ) * (2 * Real.pi / 3))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (Complex.I * (β : ℂ)) *
      Complex.exp (Complex.I * ((-(p.2.val : ℝ) * (2 * Real.pi / 3) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ↑(β - (p.2.val : ℝ) * (2 * Real.pi / 3))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, h2, norm_sq_real_first_exp, ← Real.cos_neg (-α - (p.1.val : ℝ) * (2 * Real.pi / 3)),
    ← Real.cos_neg (-α - (p.1.val : ℝ) * (2 * Real.pi / 3) -
      (β - (p.2.val : ℝ) * (2 * Real.pi / 3)))]
  congr 2 <;> [ring_nf; ring_nf]

private lemma exists_mid_real_angles {S : Finset (ZMod 3 × ZMod 3)} {v : Fin 3 → ℂ}
    (hv1 : ∀ j, ‖v j‖ ≤ 1) (hv0 : ‖v 0‖ = 1) (hv2 : ‖v 2‖ = 1)
    (hvS : ∀ p ∈ S, gridPoint p ∈ toricBody v) :
    ∃ b α β : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ ∀ p ∈ S,
      3 < 2 + b ^ 2 + 2 * b * (Real.cos (α + (p.1.val : ℝ) * (2 * Real.pi / 3)) +
          Real.cos (β - (p.1.val : ℝ) * (2 * Real.pi / 3) + (p.2.val : ℝ) * (2 * Real.pi / 3))) +
        2 * Real.cos (α + β + (p.2.val : ℝ) * (2 * Real.pi / 3)) := by
  have hj1 : ∀ k ≠ (1 : Fin 3), ‖v k‖ = 1 := fun k hk ↦ by fin_cases k <;> simp_all
  obtain ⟨v', hv'1, hv'norm, hbody⟩ := exists_scaled_real_coord hj1
  obtain ⟨α, hα⟩ := exists_exp_eq_of_norm_one (hv'norm 0 (by decide))
  obtain ⟨β', hβ'⟩ := exists_exp_eq_of_norm_one (hv'norm 2 (by decide))
  refine ⟨‖v 1‖, α, -β', norm_nonneg _, hv1 1, fun p hp ↦ ?_⟩
  have hm := mem_toricBody_iff_sq.mp (hbody ▸ hvS p hp)
  have hv'vec : v' = ![Complex.exp (Complex.I * α), (‖v 1‖ : ℂ),
      Complex.exp (-Complex.I * ((-β' : ℝ) : ℂ))] := by
    ext j; fin_cases j
    · exact hα
    · exact hv'1
    · dsimp; rw [hβ']; congr 1; push_cast; ring
  rwa [hv'vec, cInner_mid_real_sq] at hm

/-! ### Class 3 Non-Coverability -/

private lemma class3_min_le_neg_half (ψ : ℝ) :
    min (Real.cos (ψ - Real.pi / 3))
      (min (-Real.cos ψ) (Real.cos (ψ + Real.pi / 3))) ≤ -(1 / 2) := by
  set z := Real.cos (ψ - Real.pi / 3); set nt := -Real.cos ψ; set w := Real.cos (ψ + Real.pi / 3)
  have hsum : z + nt + w = 0 := by
    dsimp [z, nt, w]; rw [Real.cos_sub, Real.cos_add, Real.cos_pi_div_three]; ring
  have hsq : z ^ 2 + nt ^ 2 + w ^ 2 = 3 / 2 := by
    dsimp [z, nt, w]; rw [Real.cos_sub, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hs3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [hs3, Real.sin_sq_add_cos_sq ψ]
  by_contra! hgt
  have hz : 0 < z + 1 / 2 := by linarith [(lt_min_iff.mp hgt).1]
  have hnt : 0 < nt + 1 / 2 := by linarith [(lt_min_iff.mp (lt_min_iff.mp hgt).2).1]
  have hw : 0 < w + 1 / 2 := by linarith [(lt_min_iff.mp (lt_min_iff.mp hgt).2).2]
  nlinarith [hsum, hsq]

private lemma cos_add_pi_sub (a b : ℝ) : Real.cos (a + Real.pi - b) = -Real.cos (a - b) := by
  rw [show a + Real.pi - b = a - b + Real.pi by ring, Real.cos_add_pi]

private lemma cos_add_pi_add (a b : ℝ) : Real.cos (a + Real.pi + b) = -Real.cos (a + b) := by
  rw [add_right_comm, Real.cos_add_pi]

private lemma class3_trig_contra {b : ℝ} (γ ψ : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h1 : 3 < 4 * Real.cos γ ^ 2 - 4 * b * Real.cos ψ * Real.cos γ + b ^ 2)
    (h2 : 3 < 4 * Real.cos γ ^ 2 + 4 * b * Real.cos (ψ - Real.pi / 3) * Real.cos γ + b ^ 2)
    (h3 : 3 < 4 * Real.cos γ ^ 2 + 4 * b * Real.cos (ψ + Real.pi / 3) * Real.cos γ + b ^ 2)
    (h4 : 3 < 4 * Real.cos (γ - 2 * Real.pi / 3) ^ 2 +
      4 * b * Real.cos (ψ + Real.pi / 3) * Real.cos (γ - 2 * Real.pi / 3) + b ^ 2) :
    False := by
  wlog hx0 : 0 ≤ Real.cos γ generalizing γ ψ
  · have hx0' := not_le.mp hx0
    refine this (γ + Real.pi) (ψ + Real.pi) ?_ ?_ ?_ ?_ ?_ <;>
      { simp only [Real.cos_add_pi, cos_add_pi_sub, cos_add_pi_add, neg_sq, mul_neg, neg_mul,
          neg_neg]; linarith }
  set x := Real.cos γ; set y := Real.cos (γ - 2 * Real.pi / 3); set w := Real.cos (ψ + Real.pi / 3)
  have hbx : 0 ≤ b * x := mul_nonneg hb0 hx0
  have hxquad : 3 < 4 * x ^ 2 - 2 * b * x + b ^ 2 := by
    rcases min_le_iff.mp (class3_min_le_neg_half ψ) with hz | hntw
    · nlinarith
    · rcases min_le_iff.mp hntw with hnt | hw <;> nlinarith
  rcases le_or_gt 0 y with hy0 | hy0
  · have hx_gt : (b + 3) / 4 < x := by
      have hid : 4 * x ^ 2 - 2 * b * x + b ^ 2 - 3 =
          4 * (x - (b + 3) / 4) * (x + (3 - b) / 4) + 3 * (b ^ 2 - 1) / 4 := by ring
      have hb2 : 3 * (b ^ 2 - 1) / 4 ≤ 0 := by nlinarith
      have hpos : 0 < x + (3 - b) / 4 := by linarith
      nlinarith
    have hy_gt : (-b + √3) / 2 < y := by
      have hw1 : w ≤ 1 := Real.cos_le_one _; have hby : 0 ≤ b * y := mul_nonneg hb0 hy0
      have hsq : 3 < (2 * y + b) ^ 2 := by nlinarith
      have hs3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [show 0 ≤ √3 by positivity, show 0 ≤ 2 * y + b by linarith]
    have hxy : x ^ 2 + x * y + y ^ 2 = 3 / 4 := cos_sub_two_pi_div_three_sq_add γ
    have hs3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1s3 : 1 < √3 := by nlinarith [hs3, Real.sqrt_nonneg 3]
    have hlower : ((b + 3) / 4) ^ 2 + ((b + 3) / 4) * ((-b + √3) / 2) +
        ((-b + √3) / 2) ^ 2 < 3 / 4 := by nlinarith
    have hcalc : ((b + 3) / 4) ^ 2 + ((b + 3) / 4) * ((-b + √3) / 2) +
        ((-b + √3) / 2) ^ 2 - 3 / 4 = 3 / 16 * ((b - √3) ^ 2 + 2 * √3) := by
      ring_nf; rw [hs3]; ring
    nlinarith [sq_nonneg (b - √3), Real.sqrt_nonneg 3]
  · have hsign : Real.cos γ * Real.cos (γ - 2 * Real.pi / 3) ≤ 0 := by nlinarith
    by_cases hw : -(1 / 2) ≤ w
    · refine not_exists_angle_opposite_sign_quad_ineq (r := -(1 / 2)) ⟨hb0, hb1⟩
        ⟨⟨by norm_num, by norm_num⟩, by simp only [Set.mem_Ioo]; norm_num⟩ ⟨γ, hsign, ?_, ?_⟩
      · change 3 < 4 * x ^ 2 + 4 * b * -(1 / 2) * x + b ^ 2; linarith
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hb0 hy0.le]
    · push Not at hw
      exact not_exists_angle_opposite_sign_quad_ineq ⟨hb0, hb1⟩
        ⟨Real.cos_mem_Icc _, fun hIoo ↦ by linarith [hIoo.1]⟩ ⟨γ, hsign, h3, h4⟩

/-- The Class 3 representative $\{(0, 0), (1, 0), (2, 0), (1, 1)\}$ is not coverable by any
single open toric body. -/
theorem not_isGridCoverable_rep3Grid : ¬ IsGridCoverable rep3Grid := by
  rintro ⟨a, ha1, haS⟩
  have ha0 : a ≠ 0 := fun h0 ↦ by
    have hm := mem_toricBody_iff_sq.mp (haS (0, 0) (by decide))
    rw [h0, cInner_zero_left, norm_zero] at hm; norm_num at hm
  obtain ⟨v, hv1, hv_card, ha_sub⟩ := exists_atMostOne_lt_one_toricBody_subset ha0 ha1
  have hvS : ∀ p ∈ rep3Grid, gridPoint p ∈ toricBody v := fun p hp ↦ ha_sub (haS p hp)
  have hv_lt1 : ‖v 1‖ < 1 := norm_one_lt_one_of_horizontal_line_subset_toricBody hv1
    ⟨hvS (0, 0) (by decide), hvS (1, 0) (by decide), hvS (2, 0) (by decide)⟩
  have hj1 : ∀ k ≠ (1 : Fin 3), ‖v k‖ = 1 := fun k hk ↦
    le_antisymm (hv1 k) (not_lt.mp fun hlt ↦ hk (Finset.card_le_one.mp hv_card k
      (by simp [hlt]) 1 (by simp [hv_lt1])))
  obtain ⟨b, α, β, hb0, hb1, hmem_sq⟩ :=
    exists_mid_real_angles hv1 (hj1 0 (by decide)) (hj1 2 (by decide)) hvS
  have hc00 := hmem_sq (0, 0) (by decide); have hc10 := hmem_sq (1, 0) (by decide)
  have hc20 := hmem_sq (2, 0) (by decide); have hc11 := hmem_sq (1, 1) (by decide)
  simp only [ZMod.val_zero, ZMod.val_one, show (2 : ZMod 3).val = 2 by decide, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, zero_mul, add_zero, sub_zero] at hc00 hc10 hc20 hc11
  let γ : ℝ := (α + β) / 2 + Real.pi; let ψ : ℝ := (α - β) / 2
  refine class3_trig_contra γ ψ hb0 hb1 ?_ ?_ ?_ ?_
  · have h := quad_cos_add_sub hc00
      (by rw [show γ + (ψ + Real.pi) = α + 2 * Real.pi by ring, Real.cos_add_two_pi])
      (congrArg Real.cos (by ring))
      (by rw [show 2 * γ = α + β + 2 * Real.pi by ring, Real.cos_add_two_pi])
    rw [show Real.cos (ψ + Real.pi) = -Real.cos ψ from Real.cos_add_pi ψ] at h; linarith
  · exact quad_cos_add_sub hc10 (congrArg Real.cos (by ring))
      (by rw [show γ - (ψ - Real.pi / 3) = β - (1 : ℝ) * (2 * Real.pi / 3) + 2 * Real.pi by ring,
        Real.cos_add_two_pi])
      (by rw [show 2 * γ = α + β + 2 * Real.pi by ring, Real.cos_add_two_pi])
  · exact quad_cos_add_sub hc20 (congrArg Real.cos (by ring))
      (by rw [show γ - (ψ + Real.pi / 3) = β - (2 : ℝ) * (2 * Real.pi / 3) + 2 * Real.pi by ring,
        Real.cos_add_two_pi])
      (by rw [show 2 * γ = α + β + 2 * Real.pi by ring, Real.cos_add_two_pi])
  · exact quad_cos_add_sub hc11 (congrArg Real.cos (by ring))
      (congrArg Real.cos (by ring)) (congrArg Real.cos (by ring))

/-! ### Class 4 Non-Coverability -/

private lemma class4_type2_trig_contra {b : ℝ} (γ ψ : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h1 : 3 < 4 * Real.cos γ ^ 2 + 4 * b * Real.cos (ψ + 2 * Real.pi / 3) * Real.cos γ + b ^ 2)
    (h2 : 3 < 4 * Real.cos γ ^ 2 + 4 * b * Real.cos (ψ + 4 * Real.pi / 3) * Real.cos γ + b ^ 2)
    (h3 : 3 < 4 * Real.cos (γ + Real.pi / 3) ^ 2 -
      4 * b * Real.cos (ψ + 2 * Real.pi / 3) * Real.cos (γ + Real.pi / 3) + b ^ 2)
    (h4 : 3 < 4 * Real.cos (γ + 2 * Real.pi / 3) ^ 2 +
      4 * b * Real.cos (ψ + 4 * Real.pi / 3) * Real.cos (γ + 2 * Real.pi / 3) + b ^ 2) :
    False := by
  wlog hx0 : 0 ≤ Real.cos γ generalizing γ ψ
  · have hx0' := not_le.mp hx0
    refine this (γ + Real.pi) (ψ + Real.pi) ?_ ?_ ?_ ?_ ?_ <;>
      { simp only [Real.cos_add_pi, cos_add_pi_add, neg_sq, mul_neg, neg_mul, neg_neg]; linarith }
  set x := Real.cos γ; set y := Real.cos (γ + 2 * Real.pi / 3)
  set z := Real.cos (γ + Real.pi / 3); set w := Real.cos (ψ + 2 * Real.pi / 3)
  set t := Real.cos (ψ + 4 * Real.pi / 3)
  have hxy : x ^ 2 + x * y + y ^ 2 = 3 / 4 := cos_add_two_pi_div_three_sq_add γ
  have hwt : w ^ 2 + w * t + t ^ 2 = 3 / 4 := by
    simpa [w, t, add_assoc, show (2 : ℝ) * Real.pi / 3 + 2 * Real.pi / 3 = 4 * Real.pi / 3 by ring]
      using cos_add_two_pi_div_three_sq_add (ψ + 2 * Real.pi / 3)
  have hxyz : x + y = z := cos_add_cos_add_two_pi_div_three γ
  rcases le_or_gt 0 y with hy0 | hy0
  · exact not_exists_quad_elliptic hb0 hb1 hx0 hy0 hxy hwt h1 h4
  · rcases lt_or_ge z 0 with hz0 | hz0
    · have hxz : x ^ 2 + x * (-z) + (-z) ^ 2 = 3 / 4 := by rw [← hxyz]; linear_combination hxy
      have htw : t ^ 2 + t * w + w ^ 2 = 3 / 4 := by linarith
      have h3' : 3 < 4 * (-z) ^ 2 + 4 * b * w * (-z) + b ^ 2 := by linarith
      exact not_exists_quad_elliptic hb0 hb1 hx0 (by linarith) hxz htw h2 h3'
    · by_cases ht : t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
      · have hw : w ∉ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
          fun hw ↦ not_both_mem_Ioo_half_of_elliptic hwt ⟨hw, ht⟩
        refine not_exists_angle_opposite_sign_quad_ineq ⟨hb0, hb1⟩ ⟨Real.cos_mem_Icc _, hw⟩
          ⟨γ, ?_, h1, ?_⟩
        · rw [show γ - 2 * Real.pi / 3 = γ + Real.pi / 3 - Real.pi by ring, Real.cos_sub_pi]
          nlinarith
        · rw [show γ - 2 * Real.pi / 3 = γ + Real.pi / 3 - Real.pi by ring, Real.cos_sub_pi]
          linarith
      · refine not_exists_angle_opposite_sign_quad_ineq ⟨hb0, hb1⟩ ⟨Real.cos_mem_Icc _, ht⟩
          ⟨-γ, ?_, ?_, ?_⟩
        · rw [Real.cos_neg, show -γ - 2 * Real.pi / 3 = -(γ + 2 * Real.pi / 3) by ring,
            Real.cos_neg]; nlinarith
        · rwa [Real.cos_neg]
        · rwa [show -γ - 2 * Real.pi / 3 = -(γ + 2 * Real.pi / 3) by ring, Real.cos_neg]

private lemma class4_type2_not_coverable {v : Fin 3 → ℂ} (hv1 : ∀ j, ‖v j‖ ≤ 1)
    (hv0 : ‖v 0‖ = 1) (hv2 : ‖v 2‖ = 1)
    (hvS : ∀ p ∈ rep4Grid, gridPoint p ∈ toricBody v) : False := by
  obtain ⟨b, α, β, hb0, hb1, hmem_sq⟩ := exists_mid_real_angles hv1 hv0 hv2 hvS
  have hc10 := hmem_sq (1, 0) (by decide); have hc20 := hmem_sq (2, 0) (by decide)
  have hc01 := hmem_sq (0, 1) (by decide); have hc02 := hmem_sq (0, 2) (by decide)
  simp only [ZMod.val_zero, ZMod.val_one, show (2 : ZMod 3).val = 2 by decide, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, zero_mul, add_zero, sub_zero] at hc10 hc20 hc01 hc02
  let γ : ℝ := (α + β) / 2; let ψ : ℝ := (α - β) / 2
  refine class4_type2_trig_contra γ ψ hb0 hb1 ?_ ?_ ?_ ?_
  · exact quad_cos_add_sub hc10 (congrArg Real.cos (by ring)) (congrArg Real.cos (by ring))
      (congrArg Real.cos (by ring))
  · exact quad_cos_add_sub hc20 (congrArg Real.cos (by ring)) (congrArg Real.cos (by ring))
      (congrArg Real.cos (by ring))
  · have hq := quad_cos_add_sub hc01 (γ := γ + Real.pi / 3) (ψ := ψ - Real.pi / 3)
      (congrArg Real.cos (by ring)) (congrArg Real.cos (by ring)) (congrArg Real.cos (by ring))
    rwa [show ψ - Real.pi / 3 = ψ + 2 * Real.pi / 3 - Real.pi by ring, Real.cos_sub_pi,
      mul_neg, neg_mul, ← sub_eq_add_neg] at hq
  · exact quad_cos_add_sub hc02
      (by rw [show (γ + 2 * Real.pi / 3) + (ψ + 4 * Real.pi / 3) = α + 2 * Real.pi by ring,
        Real.cos_add_two_pi])
      (by rw [show (γ + 2 * Real.pi / 3) - (ψ + 4 * Real.pi / 3) =
        β + (2 : ℝ) * (2 * Real.pi / 3) - 2 * Real.pi by ring, Real.cos_sub_two_pi])
      (congrArg Real.cos (by ring))

private lemma class4_type1_trig_contra {b : ℝ} (γ ψ : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h1 : 3 < 4 * Real.cos γ ^ 2 + 4 * b * Real.cos ψ * Real.cos γ + b ^ 2)
    (h2 : 3 < 4 * Real.cos γ ^ 2 + 4 * b * Real.cos (ψ - 2 * Real.pi / 3) * Real.cos γ + b ^ 2)
    (h3 : 3 < 4 * Real.cos (γ - 2 * Real.pi / 3) ^ 2 +
      4 * b * Real.cos ψ * Real.cos (γ - 2 * Real.pi / 3) + b ^ 2)
    (h4 : 3 < 4 * Real.cos (γ - 2 * Real.pi / 3) ^ 2 +
      4 * b * Real.cos (ψ - 2 * Real.pi / 3) * Real.cos (γ - 2 * Real.pi / 3) + b ^ 2) :
    False := by
  wlog hx0 : 0 ≤ Real.cos γ generalizing γ ψ
  · have hx0' := not_le.mp hx0
    refine this (γ + Real.pi) (ψ + Real.pi) ?_ ?_ ?_ ?_ ?_ <;>
      { simp only [Real.cos_add_pi, cos_add_pi_sub, neg_sq, mul_neg, neg_mul, neg_neg]; linarith }
  set x := Real.cos γ; set y := Real.cos (γ - 2 * Real.pi / 3)
  set t := Real.cos ψ; set w := Real.cos (ψ - 2 * Real.pi / 3)
  have hxy : x ^ 2 + x * y + y ^ 2 = 3 / 4 := cos_sub_two_pi_div_three_sq_add γ
  have htw : t ^ 2 + t * w + w ^ 2 = 3 / 4 := cos_sub_two_pi_div_three_sq_add ψ
  rcases le_or_gt 0 y with hy0 | hy0
  · exact not_exists_quad_elliptic hb0 hb1 hx0 hy0 hxy htw h1 h4
  · have hsign : Real.cos γ * Real.cos (γ - 2 * Real.pi / 3) ≤ 0 := by nlinarith
    by_cases ht : t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
    · have hw : w ∉ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
        fun hw ↦ not_both_mem_Ioo_half_of_elliptic htw ⟨ht, hw⟩
      exact not_exists_angle_opposite_sign_quad_ineq ⟨hb0, hb1⟩ ⟨Real.cos_mem_Icc _, hw⟩
        ⟨γ, hsign, h2, h4⟩
    · exact not_exists_angle_opposite_sign_quad_ineq ⟨hb0, hb1⟩ ⟨Real.cos_mem_Icc _, ht⟩
        ⟨γ, hsign, h1, h3⟩

/-- The Class 4 representative $\{(1, 0), (2, 0), (0, 1), (0, 2)\}$ is not coverable by any
single open toric body. -/
theorem not_isGridCoverable_rep4Grid : ¬ IsGridCoverable rep4Grid := by
  rintro ⟨a, ha1, haS⟩
  have ha0 : a ≠ 0 := fun h0 ↦ by
    have hm := mem_toricBody_iff_sq.mp (haS (1, 0) (by decide))
    rw [h0, cInner_zero_left, norm_zero] at hm; norm_num at hm
  obtain ⟨v, hv1, hv_card, ha_sub⟩ := exists_atMostOne_lt_one_toricBody_subset ha0 ha1
  have hvS : ∀ p ∈ rep4Grid, gridPoint p ∈ toricBody v := fun p hp ↦ ha_sub (haS p hp)
  obtain ⟨j₀, hj₀⟩ := exists_isToricBodyType v
  have hv_norm : ∀ k ≠ j₀, ‖v k‖ = 1 := fun k hk ↦
    le_antisymm (hv1 k) (not_lt.mp fun hlt ↦ hk (Finset.card_le_one.mp hv_card k (by simp [hlt])
      j₀ (by simp [((isToricBodyType_def j₀ v).mp hj₀ k).trans_lt hlt])))
  have hj0 : j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 := by fin_cases j₀ <;> simp
  rcases hj0 with rfl | rfl | rfl
  · obtain ⟨v', hv'0, hv'norm, hbody⟩ := exists_scaled_real_coord hv_norm
    have hv'S : ∀ p ∈ rep4Grid, gridPoint p ∈ toricBody v' := fun p hp ↦ hbody ▸ hvS p hp
    set b : ℝ := ‖v 0‖
    obtain ⟨α', hα'⟩ := exists_exp_eq_of_norm_one (hv'norm 1 (by decide))
    obtain ⟨β, hβ⟩ := exists_exp_eq_of_norm_one (hv'norm 2 (by decide))
    let α : ℝ := -α'
    have hv'vec : v' = ![(b : ℂ), Complex.exp (-Complex.I * α), Complex.exp (Complex.I * β)] := by
      ext j; fin_cases j <;> simp [hv'0, hα', hβ, α, b]
    have hmem_sq : ∀ p ∈ rep4Grid,
        3 < 2 + b ^ 2 + 2 * b * (Real.cos (α + (p.1.val : ℝ) * (2 * Real.pi / 3)) +
            Real.cos (β - (p.2.val : ℝ) * (2 * Real.pi / 3))) +
          2 * Real.cos (α + β + (p.1.val : ℝ) * (2 * Real.pi / 3) -
            (p.2.val : ℝ) * (2 * Real.pi / 3)) := fun p hp ↦ by
      have hm := mem_toricBody_iff_sq.mp (hv'S p hp); rwa [hv'vec, cInner_first_real_sq] at hm
    have hc10 := hmem_sq (1, 0) (by decide); have hc20 := hmem_sq (2, 0) (by decide)
    have hc01 := hmem_sq (0, 1) (by decide); have hc02 := hmem_sq (0, 2) (by decide)
    simp only [ZMod.val_zero, ZMod.val_one, show (2 : ZMod 3).val = 2 by decide, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, zero_mul, add_zero, sub_zero] at hc10 hc20 hc01 hc02
    let γ : ℝ := (α + β) / 2 + Real.pi / 3; let ψ : ℝ := (α - β) / 2 + Real.pi / 3
    refine class4_type1_trig_contra γ ψ (norm_nonneg _) (hv1 0) ?_ ?_ ?_ ?_
    · exact quad_cos_add_sub hc10 (congrArg Real.cos (by ring)) (congrArg Real.cos (by ring))
        (congrArg Real.cos (by ring))
    · exact quad_cos_add_sub hc02 (congrArg Real.cos (by ring))
        (by rw [show γ - (ψ - 2 * Real.pi / 3) =
          β - (2 : ℝ) * (2 * Real.pi / 3) + 2 * Real.pi by ring, Real.cos_add_two_pi])
        (by rw [show 2 * γ = α + β - (2 : ℝ) * (2 * Real.pi / 3) + 2 * Real.pi by ring,
          Real.cos_add_two_pi])
    · exact quad_cos_add_sub hc01 (congrArg Real.cos (by ring)) (congrArg Real.cos (by ring))
        (congrArg Real.cos (by ring))
    · exact quad_cos_add_sub hc20
        (by rw [show (γ - 2 * Real.pi / 3) + (ψ - 2 * Real.pi / 3) =
          α + (2 : ℝ) * (2 * Real.pi / 3) - 2 * Real.pi by ring, Real.cos_sub_two_pi])
        (congrArg Real.cos (by ring))
        (by rw [show 2 * (γ - 2 * Real.pi / 3) =
          α + β + (2 : ℝ) * (2 * Real.pi / 3) - 2 * Real.pi by ring, Real.cos_sub_two_pi])
  · exact class4_type2_not_coverable hv1 (hv_norm 0 (by decide)) (hv_norm 2 (by decide)) hvS
  · refine class4_type2_not_coverable (v := ![v 0, v 2, v 1])
      (fun j ↦ by fin_cases j <;> simp [hv1]) (hv_norm 0 (by decide)) (hv_norm 1 (by decide))
      fun p hp ↦ ?_
    have hswap : (p.2, p.1) ∈ rep4Grid := by revert p hp; decide
    have hmem := mem_toricBody_iff.mp (hvS (p.2, p.1) hswap)
    simp only [cInner_fin3, toricPoint_gridPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, star_one, mul_one] at hmem
    rw [mem_toricBody_iff]
    simp only [cInner_fin3, toricPoint_gridPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, star_one, mul_one]
    convert hmem using 2; ring

/-! ### Non-Coverability of Classes 2–4 and Cardinality Bound -/

/-- No subset in Class 2, Class 3, or Class 4 is coverable by a single open toric body. -/
theorem not_isGridCoverable_of_mem_class234 {S : Finset (ZMod 3 × ZMod 3)}
    (hS : S ∈ class2Grid ∨ S ∈ class3Grid ∨ S ∈ class4Grid) : ¬ IsGridCoverable S := by
  rcases hS with h2 | h3 | h4
  · exact not_isGridCoverable_of_mem_class2Grid not_isGridCoverable_rep2Grid h2
  · exact not_isGridCoverable_of_mem_class3Grid not_isGridCoverable_rep3Grid h3
  · exact not_isGridCoverable_of_mem_class4Grid not_isGridCoverable_rep4Grid h4

/-- A $4$-element subset of $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ is coverable
by a single open toric body if and only if it belongs to Class 1. -/
theorem isGridCoverable_iff_mem_class1Grid {S : Finset (ZMod 3 × ZMod 3)} (hS : S.card = 4) :
    IsGridCoverable S ↔ S ∈ class1Grid :=
  ⟨fun hcov ↦ (grid4_mem_classes hS).resolve_right
    fun h234 ↦ not_isGridCoverable_of_mem_class234 h234 hcov,
    isGridCoverable_of_mem_class1Grid⟩

/-- Any grid subset coverable by a single open toric body has cardinality at most $4$. -/
theorem card_le_four_of_isGridCoverable {S : Finset (ZMod 3 × ZMod 3)}
    (hS : IsGridCoverable S) : S.card ≤ 4 := by
  by_contra! hgt
  obtain ⟨S5, hS5sub, hS5card⟩ := Finset.exists_subset_card_eq hgt
  obtain ⟨T, hTS5, hTcls⟩ := exists_mem_class234_of_card_five hS5card
  exact not_isGridCoverable_of_mem_class234 hTcls (isGridCoverable_mono (hTS5.trans hS5sub) hS)

/-! ### Main Three-Dimensional Theorems -/

/-- Three open toric bodies cannot cover the two-dimensional torus $\mathbb{T}$. -/
theorem torus_not_subset_three_toricBodies (a₁ a₂ a₃ : Fin 3 → ℂ)
    (ha₁ : ∀ j, ‖a₁ j‖ ≤ 1) (ha₂ : ∀ j, ‖a₂ j‖ ≤ 1) (ha₃ : ∀ j, ‖a₃ j‖ ≤ 1) :
    ¬ (Set.univ ⊆ toricBody a₁ ∪ toricBody a₂ ∪ toricBody a₃) := by
  classical
  intro hcov
  have hx3 : ∃ x : Fin 3 → ℂ, IsUnimodularVec x ∧
      (Finset.univ.filter fun p : ZMod 3 × ZMod 3 ↦
        gridPoint p ∈ toricBody (fun j ↦ a₃ j * x j)).card ≤ 1 := by
    by_cases ha30 : a₃ = 0
    · let x₀ : Fin 3 → ℂ := fun _ ↦ 1
      refine ⟨x₀, fun _ ↦ by simp [x₀], ?_⟩
      have hemp : (Finset.univ.filter fun p : ZMod 3 × ZMod 3 ↦
          gridPoint p ∈ toricBody (fun j ↦ a₃ j * x₀ j)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ hmem; rw [mem_toricBody_iff, ha30] at hmem
        simp only [Pi.zero_apply, zero_mul] at hmem
        rw [show (fun _ : Fin 3 ↦ (0 : ℂ)) = 0 from rfl, cInner_zero_left, norm_zero] at hmem
        linarith [Real.sqrt_nonneg 3]
      omega
    · exact exists_unimodular_mul_toricBody_inter_grid_card_le_one ha30 ha₃
  obtain ⟨x, hx, hS3card⟩ := hx3; obtain ⟨φ, hφ⟩ := exists_torus_shift_mul_unimodular hx
  let b₁ : Fin 3 → ℂ := fun j ↦ a₁ j * x j; let b₂ : Fin 3 → ℂ := fun j ↦ a₂ j * x j
  let b₃ : Fin 3 → ℂ := fun j ↦ a₃ j * x j
  have hb₁ : ∀ j, ‖b₁ j‖ ≤ 1 := fun j ↦ by
    rw [norm_mul, (isUnimodularVec_def.mp hx) j, mul_one]; exact ha₁ j
  have hb₂ : ∀ j, ‖b₂ j‖ ≤ 1 := fun j ↦ by
    rw [norm_mul, (isUnimodularVec_def.mp hx) j, mul_one]; exact ha₂ j
  let S₁ : Finset (ZMod 3 × ZMod 3) := Finset.univ.filter fun p ↦ gridPoint p ∈ toricBody b₁
  let S₂ : Finset (ZMod 3 × ZMod 3) := Finset.univ.filter fun p ↦ gridPoint p ∈ toricBody b₂
  let S₃ : Finset (ZMod 3 × ZMod 3) := Finset.univ.filter fun p ↦ gridPoint p ∈ toricBody b₃
  have hcov_grid : S₁ ∪ S₂ ∪ S₃ = Finset.univ := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      S₁, S₂, S₃, b₁, b₂, b₃, hφ]
    exact hcov (Set.mem_univ (gridPoint p + φ))
  have huniv_card : (Finset.univ : Finset (ZMod 3 × ZMod 3)).card = 9 := by decide
  have hS12_card : 8 ≤ (S₁ ∪ S₂).card := by
    have hle := Finset.card_union_le (S₁ ∪ S₂) S₃; rw [hcov_grid, huniv_card] at hle
    have : S₃.card ≤ 1 := hS3card; omega
  have hS1_cov : IsGridCoverable S₁ := ⟨b₁, hb₁, fun p hp ↦ (Finset.mem_filter.mp hp).2⟩
  have hS2_cov : IsGridCoverable S₂ := ⟨b₂, hb₂, fun p hp ↦ (Finset.mem_filter.mp hp).2⟩
  have hS1_le : S₁.card ≤ 4 := card_le_four_of_isGridCoverable hS1_cov
  have hS2_le : S₂.card ≤ 4 := card_le_four_of_isGridCoverable hS2_cov
  have hS12_le : (S₁ ∪ S₂).card ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
  have hS1_eq : S₁.card = 4 := by omega
  have hS2_eq : S₂.card = 4 := by omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    have hi := Finset.card_union_add_card_inter S₁ S₂; omega
  have hS1_cls1 : S₁ ∈ class1Grid := (isGridCoverable_iff_mem_class1Grid hS1_eq).mp hS1_cov
  have hS2_cls1 : S₂ ∈ class1Grid := (isGridCoverable_iff_mem_class1Grid hS2_eq).mp hS2_cov
  obtain ⟨p, hp⟩ := class1Grid_inter_nonempty hS1_cls1 hS2_cls1
  exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hp).2

/-- The three-dimensional case of the Complex Spencer Conjecture. -/
theorem complexSpencerConjectureAt_three : Discrepancy.ComplexSpencerConjectureAt 3 := by
  rw [Discrepancy.complexSpencerConjectureAt_iff]
  intro a ha
  have hnot := torus_not_subset_three_toricBodies (a 0) (a 1) (a 2) (ha 0) (ha 1) (ha 2)
  rw [Set.not_subset] at hnot
  obtain ⟨θ, _, hθ⟩ := hnot
  simp only [Set.mem_union, mem_toricBody_iff, not_or, not_lt] at hθ
  refine ⟨toricPoint θ, fun j ↦ (isUnimodularVec_def.mp (isUnimodularVec_toricPoint θ)) j,
    fun i ↦ ?_⟩
  rw [show ∑ j, toricPoint θ j * star (a i j) = cInner (toricPoint θ) (a i) from
    (cInner_def _ _).symm, norm_cInner_comm, show √((3 : ℕ) : ℝ) = √3 by norm_num]
  fin_cases i <;> [exact hθ.1.1; exact hθ.1.2; exact hθ.2]

end

end Papers.arxiv_2602_12868
