module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victory C. Obieke, Ameh Emmanuel Sunday,
   "An Energy Stable Approach for Learning Derivative Operators from Noisy Data for Maxwells
   Equations", arXiv:2601.01902 (v7), https://arxiv.org/abs/2601.01902. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01902.SpectralCFL

/-!
# Staggered and Scalar Leapfrog CFL Stability, Crank–Nicolson Time Integration, and Dispersion

Supplementary staggered and scalar leapfrog CFL stability, Crank–Nicolson discrete
energy-preservation, and Fourier Cayley-amplification dispersion analysis for the semi-discrete
Maxwell system of Section 2.2 (`\eqref{eq:stencil}`–`\eqref{eq:energy}`) of Victory C. Obieke
and Ameh Emmanuel Sunday, *An Energy-Stable Approach for Learning Derivative Operators from Noisy
Data for Maxwell's Equations* (`arXiv:2601.01902v7`, `main_inline_references.tex`).

## Main declarations

* **Staggered and scalar leapfrog CFL stability**:
  `Papers.arxiv_2601_01902.IsStaggeredLeapfrogMode`,
  `Papers.arxiv_2601_01902.staggeredLeapfrogMode_second_order_eq_zero`,
  `Papers.arxiv_2601_01902.staggeredModeInvariant`,
  `Papers.arxiv_2601_01902.coercive_staggeredModeInvariant`,
  `Papers.arxiv_2601_01902.bounded_of_isStaggeredLeapfrogMode_lt_two`,
  `Papers.arxiv_2601_01902.bounded_staggeredLeapfrogMode_of_cfl`,
  `Papers.arxiv_2601_01902.exists_staggeredLeapfrogMode_unbounded_of_two_lt`,
  `Papers.arxiv_2601_01902.exists_staggeredLeapfrogMode_unbounded_at_two`,
  `Papers.arxiv_2601_01902.IsScalarLeapfrog`,
  `Papers.arxiv_2601_01902.scalarLeapfrogInvariant`,
  `Papers.arxiv_2601_01902.bounded_of_isScalarLeapfrog_lt_one`, and
  `Papers.arxiv_2601_01902.exists_scalarLeapfrog_unbounded_at_one`.
* **Crank–Nicolson time stepping and modal dispersion**:
  `Papers.arxiv_2601_01902.IsCrankNicolsonStep`,
  `Papers.arxiv_2601_01902.isCrankNicolsonStep_iff_diff_quotient`,
  `Papers.arxiv_2601_01902.isUnit_det_one_sub_smul_of_transpose_eq_neg`,
  `Papers.arxiv_2601_01902.cnStep`,
  `Papers.arxiv_2601_01902.existsUnique_isCrankNicolsonStep`,
  `Papers.arxiv_2601_01902.dotProduct_eq_of_isCrankNicolsonStep`,
  `Papers.arxiv_2601_01902.discreteEnergy_eq_of_isCrankNicolsonStep`,
  `Papers.arxiv_2601_01902.discreteEnergy_cnStep_iterate`,
  `Papers.arxiv_2601_01902.cnDispersionFactor`,
  `Papers.arxiv_2601_01902.norm_cnDispersionFactor_eq_one`,
  `Papers.arxiv_2601_01902.norm_cnDispersionFactor_stencilSymbol_eq_one`,
  `Papers.arxiv_2601_01902.isUnit_det_one_sub_half_dt_maxwellFourierBlock`,
  `Papers.arxiv_2601_01902.cnCayleyBlock_mulVec_pos`, and
  `Papers.arxiv_2601_01902.cnCayleyBlock_mulVec_neg`.
* **Intended-domain trajectory and sharpness witnesses**:
  `Papers.arxiv_2601_01902.staggeredLeapfrogMode_cfl_trajectory_witness`,
  `Papers.arxiv_2601_01902.scalarLeapfrog_lt_one_trajectory_witness`,
  `Papers.arxiv_2601_01902.nonvacuity_spectral_cn_four_one`, and
  `Papers.arxiv_2601_01902.norm_cnDispersionFactor_ne_one_witness`.

## Source correspondence

* Supplementary time-integration analysis for the skew-adjoint semi-discrete Maxwell system of
  Section 2.2 (`sec:stencils`, `\eqref{eq:semidiscrete}`–`\eqref{eq:energy}`):
  * Staggered and scalar leapfrog CFL stability: `IsStaggeredLeapfrogMode`,
    `staggeredModeInvariant`, `bounded_of_isStaggeredLeapfrogMode_lt_two`,
    `bounded_staggeredLeapfrogMode_of_cfl`, `exists_staggeredLeapfrogMode_unbounded_of_two_lt`,
    `exists_staggeredLeapfrogMode_unbounded_at_two`, `IsScalarLeapfrog`,
    `bounded_of_isScalarLeapfrog_lt_one`, `exists_scalarLeapfrog_unbounded_at_one`.
  * Implicit Crank–Nicolson update and unconditional discrete energy conservation:
    `IsCrankNicolsonStep`, `isCrankNicolsonStep_iff_diff_quotient`,
    `isUnit_det_one_sub_smul_of_transpose_eq_neg`, `cnStep`,
    `existsUnique_isCrankNicolsonStep`, `dotProduct_eq_of_isCrankNicolsonStep`,
    `discreteEnergy_eq_of_isCrankNicolsonStep`, `discreteEnergy_cnStep_iterate`.
  * Modal Crank–Nicolson Cayley amplification factor
    (`\mu_{\mathrm{CN}} = (1 + \frac{\Delta t}{2}\lambda) / (1 - \frac{\Delta t}{2}\lambda)`)
    and $2 \times 2$ block Cayley action: `cnDispersionFactor`, `one_sub_half_dt_mul_ne_zero`,
    `norm_cnDispersionFactor_eq_one`, `norm_cnDispersionFactor_stencilSymbol_eq_one`,
    `isUnit_det_one_sub_half_dt_maxwellFourierBlock`,
    `cnCayleyBlock_mulVec_pos`, `cnCayleyBlock_mulVec_neg`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_01902

open scoped BigOperators Matrix ZMod

/-! ### Staggered vs. Scalar Leapfrog Stability and CFL Condition -/

section LeapfrogCFL

private lemma sq_eq_neg_norm_sq_of_re_eq_zero {z : ℂ} (hz : z.re = 0) :
    z ^ 2 = -((‖z‖ : ℂ) ^ 2) := by
  let y : ℝ := z.im
  have hzy : z = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [hz, y]
  have hnorm : ‖z‖ = |y| := by
    rw [hzy, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have habs : ((|y| : ℝ) : ℂ) ^ 2 = (y : ℂ) ^ 2 := by
    have h := congrArg Complex.ofReal (sq_abs y); push_cast at h; exact h
  rw [hnorm, habs, hzy]
  ring_nf; rw [Complex.I_sq]; ring

private lemma conj_eq_neg_of_re_eq_zero {z : ℂ} (hz : z.re = 0) :
    starRingEnd ℂ z = -z := by
  apply Complex.ext <;> simp [hz]

/-- Staggered Yee/Verlet leapfrog recurrence on a single Fourier mode with symbol `μ` and time
step `dt`: `E^{n+1} - E^n = \Delta t \, \mu H^n` and `H^{n+1} - H^n = \Delta t \, \mu E^{n+1}`. -/
def IsStaggeredLeapfrogMode (dt : ℝ) (μ : ℂ) (E H : ℕ → ℂ) : Prop :=
  ∀ n : ℕ,
    E (n + 1) - E n = (dt : ℂ) * μ * H n ∧ H (n + 1) - H n = (dt : ℂ) * μ * E (n + 1)

/-- Definitional characterization of `Papers.arxiv_2601_01902.IsStaggeredLeapfrogMode`. -/
theorem isStaggeredLeapfrogMode_def (dt : ℝ) (μ : ℂ) (E H : ℕ → ℂ) :
    IsStaggeredLeapfrogMode dt μ E H =
      (∀ n : ℕ,
        E (n + 1) - E n = (dt : ℂ) * μ * H n ∧ H (n + 1) - H n = (dt : ℂ) * μ * E (n + 1)) :=
  by rfl

/-- Unfolding characterization of `Papers.arxiv_2601_01902.IsStaggeredLeapfrogMode`. -/
@[simp, grind =]
theorem isStaggeredLeapfrogMode_iff (dt : ℝ) (μ : ℂ) (E H : ℕ → ℂ) :
    IsStaggeredLeapfrogMode dt μ E H ↔
      ∀ n : ℕ,
        E (n + 1) - E n = (dt : ℂ) * μ * H n ∧ H (n + 1) - H n = (dt : ℂ) * μ * E (n + 1) :=
  by rfl

/-- Elimination of `H` in `IsStaggeredLeapfrogMode` when `μ.re = 0` yields the second-order wave
recurrence `E^{n+2} - (2 - (\Delta t ‖\mu‖)^2) E^{n+1} + E^n = 0`. -/
theorem staggeredLeapfrogMode_second_order_eq_zero {dt : ℝ} {μ : ℂ} {E H : ℕ → ℂ}
    (hsol : IsStaggeredLeapfrogMode dt μ E H) (hμ : μ.re = 0) (n : ℕ) :
    E (n + 2) - ((2 - (dt * ‖μ‖) ^ 2 : ℝ) : ℂ) * E (n + 1) + E n = 0 := by
  have hE0 := (hsol n).1
  have hH0 := (hsol n).2
  have hE1 := (hsol (n + 1)).1
  have hdiff : E (n + 2) - 2 * E (n + 1) + E n = ((dt : ℂ) * μ) ^ 2 * E (n + 1) := by
    calc
      E (n + 2) - 2 * E (n + 1) + E n = (E (n + 2) - E (n + 1)) - (E (n + 1) - E n) := by ring
      _ = (dt : ℂ) * μ * (H (n + 1) - H n) := by rw [hE1, hE0]; ring
      _ = ((dt : ℂ) * μ) ^ 2 * E (n + 1) := by rw [hH0]; ring
  have hμsq : ((dt : ℂ) * μ) ^ 2 = -(((dt * ‖μ‖) ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, sq_eq_neg_norm_sq_of_re_eq_zero hμ]; push_cast; ring
  rw [hμsq] at hdiff
  push_cast at hdiff ⊢
  linear_combination hdiff

/-- Quadratic invariant `‖e₁‖^2 + ‖e₀‖^2 - c \mathrm{Re}(e₁ \overline{e₀})` for the two-step
recurrence `e₂ - c e₁ + e₀ = 0`. -/
noncomputable def staggeredModeInvariant (c : ℝ) (e₁ e₀ : ℂ) : ℝ :=
  ‖e₁‖ ^ 2 + ‖e₀‖ ^ 2 - c * (e₁ * starRingEnd ℂ e₀).re

/-- Definitional characterization of `Papers.arxiv_2601_01902.staggeredModeInvariant`. -/
theorem staggeredModeInvariant_def (c : ℝ) (e₁ e₀ : ℂ) :
    staggeredModeInvariant c e₁ e₀ = ‖e₁‖ ^ 2 + ‖e₀‖ ^ 2 - c * (e₁ * starRingEnd ℂ e₀).re :=
  by rfl

/-- Exact one-step conservation of `staggeredModeInvariant c` along `e₂ - c e₁ + e₀ = 0`. -/
theorem staggeredModeInvariant_step_eq (c : ℝ) {e₂ e₁ e₀ : ℂ}
    (hrec : e₂ - (c : ℂ) * e₁ + e₀ = 0) :
    staggeredModeInvariant c e₂ e₁ = staggeredModeInvariant c e₁ e₀ := by
  have he₂ : e₂ = (c : ℂ) * e₁ - e₀ := by linear_combination hrec
  rw [he₂]
  simp only [staggeredModeInvariant_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Exact multi-step conservation of `staggeredModeInvariant` along `IsStaggeredLeapfrogMode`
when `μ.re = 0`. -/
theorem staggeredModeInvariant_const_of_isStaggeredLeapfrogMode {dt : ℝ} {μ : ℂ}
    {E H : ℕ → ℂ} (hsol : IsStaggeredLeapfrogMode dt μ E H) (hμ : μ.re = 0) (n : ℕ) :
    staggeredModeInvariant (2 - (dt * ‖μ‖) ^ 2) (E (n + 1)) (E n) =
      staggeredModeInvariant (2 - (dt * ‖μ‖) ^ 2) (E 1) (E 0) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    exact (staggeredModeInvariant_step_eq _
      (staggeredLeapfrogMode_second_order_eq_zero hsol hμ k)).trans ih

/-- Coercivity lower bound `(1 - |c| / 2) (‖e₁‖^2 + ‖e₀‖^2) ≤ staggeredModeInvariant c e₁ e₀`,
which is strictly positive-definite whenever `|c| < 2`. -/
theorem coercive_staggeredModeInvariant (c : ℝ) (e₁ e₀ : ℂ) :
    (1 - |c| / 2) * (‖e₁‖ ^ 2 + ‖e₀‖ ^ 2) ≤ staggeredModeInvariant c e₁ e₀ := by
  have hre : |(e₁ * starRingEnd ℂ e₀).re| ≤ ‖e₁‖ * ‖e₀‖ :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
  have hamgm : 2 * (‖e₁‖ * ‖e₀‖) ≤ ‖e₁‖ ^ 2 + ‖e₀‖ ^ 2 := by nlinarith [sq_nonneg (‖e₁‖ - ‖e₀‖)]
  have hprod : c * (e₁ * starRingEnd ℂ e₀).re ≤ (|c| / 2) * (‖e₁‖ ^ 2 + ‖e₀‖ ^ 2) := calc
    c * (e₁ * starRingEnd ℂ e₀).re ≤ |c| * |(e₁ * starRingEnd ℂ e₀).re| := by
        rw [← abs_mul]; exact le_abs_self _
    _ ≤ |c| * (‖e₁‖ * ‖e₀‖) := mul_le_mul_of_nonneg_left hre (abs_nonneg c)
    _ ≤ (|c| / 2) * (‖e₁‖ ^ 2 + ‖e₀‖ ^ 2) := by
        have h := mul_le_mul_of_nonneg_left (by linarith : ‖e₁‖ * ‖e₀‖ ≤ (‖e₁‖ ^ 2 + ‖e₀‖ ^ 2) / 2)
          (abs_nonneg c)
        linarith
  rw [staggeredModeInvariant_def]
  linarith

/-- Uniform modal boundedness of `E` and `H` for `IsStaggeredLeapfrogMode dt μ E H` whenever
`μ.re = 0`, `0 < dt`, and `dt * ‖μ‖ < 2`. -/
theorem bounded_of_isStaggeredLeapfrogMode_lt_two {dt : ℝ} {μ : ℂ} {E H : ℕ → ℂ}
    (hsol : IsStaggeredLeapfrogMode dt μ E H) (hμ : μ.re = 0)
    (hdt : 0 < dt) (hcfl : dt * ‖μ‖ < 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖E n‖ ≤ B ∧ ‖H n‖ ≤ B := by
  by_cases hμ0 : μ = 0
  · subst hμ0
    have hEconst (n : ℕ) : E n = E 0 := by
      induction n with
      | zero => rfl
      | succ k ih =>
        have hk := (hsol k).1; simp only [mul_zero, zero_mul, sub_eq_zero] at hk; exact hk.trans ih
    have hHconst (n : ℕ) : H n = H 0 := by
      induction n with
      | zero => rfl
      | succ k ih =>
        have hk := (hsol k).2; simp only [mul_zero, zero_mul, sub_eq_zero] at hk; exact hk.trans ih
    refine ⟨max ‖E 0‖ ‖H 0‖, le_trans (norm_nonneg _) (le_max_left _ _), fun n ↦ ?_⟩
    rw [hEconst n, hHconst n]; exact ⟨le_max_left _ _, le_max_right _ _⟩
  · let s : ℝ := dt * ‖μ‖
    have hs_pos : 0 < s := mul_pos hdt (norm_pos_iff.mpr hμ0)
    let c : ℝ := 2 - s ^ 2
    have habs_c : |c| < 2 := abs_lt.mpr ⟨by dsimp [c]; nlinarith, by dsimp [c]; nlinarith⟩
    have hden_pos : 0 < 1 - |c| / 2 := by linarith
    let I₀ : ℝ := staggeredModeInvariant c (E 1) (E 0)
    let BE : ℝ := Real.sqrt (I₀ / (1 - |c| / 2))
    have hE_le (n : ℕ) : ‖E n‖ ≤ BE := by
      have hinv := staggeredModeInvariant_const_of_isStaggeredLeapfrogMode hsol hμ n
      have hcoerc := coercive_staggeredModeInvariant c (E (n + 1)) (E n)
      rw [hinv] at hcoerc
      have hsq : ‖E n‖ ^ 2 ≤ I₀ / (1 - |c| / 2) :=
        (by nlinarith [sq_nonneg ‖E (n + 1)‖] : ‖E n‖ ^ 2 ≤ ‖E (n + 1)‖ ^ 2 + ‖E n‖ ^ 2).trans
          ((le_div_iff₀ hden_pos).mpr (by linarith))
      exact Real.le_sqrt_of_sq_le hsq
    let BH : ℝ := 2 * BE / s
    have hH_le (n : ℕ) : ‖H n‖ ≤ BH := by
      have hnorm : s * ‖H n‖ = ‖E (n + 1) - E n‖ := by
        rw [(hsol n).1, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdt]
      have htri : ‖E (n + 1) - E n‖ ≤ 2 * BE :=
        (norm_sub_le _ _).trans (by linarith [hE_le (n + 1), hE_le n])
      exact (le_div_iff₀ hs_pos).mpr (by linarith)
    exact ⟨max BE BH, le_trans (Real.sqrt_nonneg _) (le_max_left _ _), fun n ↦
      ⟨(hE_le n).trans (le_max_left _ _), (hH_le n).trans (le_max_right _ _)⟩⟩

/-- Staggered-leapfrog CFL theorem: if `IsSkewStencil w`, `0 < dt`, and
`dt * maxWaveSpeed w < 2`, then for every wavenumber `θ : ℝ` all solutions of
`IsStaggeredLeapfrogMode dt (stencilSymbol w θ) E H` are uniformly bounded in time. -/
theorem bounded_staggeredLeapfrogMode_of_cfl {R : ℕ} {w : StencilIdx R → ℝ}
    (hw : IsSkewStencil w) {dt : ℝ} (hdt : 0 < dt) (hcfl : dt * maxWaveSpeed w < 2)
    (θ : ℝ) {E H : ℕ → ℂ} (hsol : IsStaggeredLeapfrogMode dt (stencilSymbol w θ) E H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖E n‖ ≤ B ∧ ‖H n‖ ≤ B := by
  have hθ_cfl : dt * ‖stencilSymbol w θ‖ < 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_stencilSymbol_le_maxWaveSpeed w θ) hdt.le) hcfl
  exact bounded_of_isStaggeredLeapfrogMode_lt_two hsol (stencilSymbol_re_eq_zero hw θ) hdt hθ_cfl

private lemma exists_pow_gt_of_one_lt {r : ℝ} (hr : 1 < r) (B : ℝ) :
    ∃ n : ℕ, B < r ^ n := by
  have hbernoulli (n : ℕ) : 1 + (n : ℝ) * (r - 1) ≤ r ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      have hk0 : 0 ≤ (k : ℝ) * (r - 1) ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _)
      calc
        1 + ((k + 1 : ℕ) : ℝ) * (r - 1) =
            (1 + (k : ℝ) * (r - 1)) * r - (k : ℝ) * (r - 1) ^ 2 := by push_cast; ring
        _ ≤ (1 + (k : ℝ) * (r - 1)) * r := by linarith
        _ ≤ r ^ (k + 1) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (r - 1))
  exact ⟨n, by linarith [(div_lt_iff₀ (by linarith : 0 < r - 1)).mp hn, hbernoulli n]⟩

/-- Instability of `IsStaggeredLeapfrogMode` beyond the CFL threshold: whenever `μ.re = 0`,
`0 < dt`, and `2 < dt * ‖μ‖`, there exists an exponentially growing mode `(E, H)`. -/
theorem exists_staggeredLeapfrogMode_unbounded_of_two_lt {dt : ℝ} {μ : ℂ}
    (hμ : μ.re = 0) (hdt : 0 < dt) (hgt : 2 < dt * ‖μ‖) :
    ∃ E H : ℕ → ℂ, IsStaggeredLeapfrogMode dt μ E H ∧ ∀ B : ℝ, ∃ n : ℕ, B < ‖E n‖ := by
  let s : ℝ := dt * ‖μ‖
  let b : ℝ := s ^ 2 - 2
  have hb_gt : 2 < b := by dsimp [b]; nlinarith
  let r : ℝ := -(b + Real.sqrt (b ^ 2 - 4)) / 2
  have hr_abs : 1 < |r| := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (b ^ 2 - 4) := Real.sqrt_nonneg _
    rw [abs_of_neg (by dsimp [r]; linarith)]; dsimp [r]; linarith
  have hr_quad : r ^ 2 + b * r + 1 = 0 := by
    have hsq : Real.sqrt (b ^ 2 - 4) ^ 2 = b ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    dsimp [r]; nlinarith [hsq]
  have hμ0 : μ ≠ 0 := fun h0 ↦ by simp only [h0, norm_zero, mul_zero] at hgt; linarith
  let d : ℂ := (dt : ℂ) * μ
  have hd_ne : d ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hdt.ne') hμ0
  let E : ℕ → ℂ := fun n ↦ (r : ℂ) ^ n
  let H : ℕ → ℂ := fun n ↦ (((r : ℂ) - 1) / d) * (r : ℂ) ^ n
  refine ⟨E, H, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_⟩
    · change (r : ℂ) ^ (n + 1) - (r : ℂ) ^ n = d * ((((r : ℂ) - 1) / d) * (r : ℂ) ^ n)
      rw [← mul_assoc, mul_div_cancel₀ _ hd_ne, pow_succ]
      ring
    · have hd_sq : d ^ 2 = -((s : ℂ) ^ 2) := by
        dsimp [d, s]; rw [mul_pow, sq_eq_neg_norm_sq_of_re_eq_zero hμ]; push_cast; ring
      have hrℂ : ((r : ℂ) - 1) ^ 2 = d ^ 2 * (r : ℂ) := by
        rw [hd_sq]
        have hqℂ : (r : ℂ) ^ 2 + ((s : ℂ) ^ 2 - 2) * (r : ℂ) + 1 = 0 := by exact_mod_cast hr_quad
        linear_combination hqℂ
      change (((r : ℂ) - 1) / d) * (r : ℂ) ^ (n + 1) - (((r : ℂ) - 1) / d) * (r : ℂ) ^ n =
        d * (r : ℂ) ^ (n + 1)
      have hfactor : (((r : ℂ) - 1) / d) * (r : ℂ) ^ (n + 1) - (((r : ℂ) - 1) / d) * (r : ℂ) ^ n =
          (((r : ℂ) - 1) ^ 2 / d) * (r : ℂ) ^ n := by rw [pow_succ]; ring
      rw [hfactor, hrℂ, sq d, mul_assoc d d (r : ℂ), mul_div_cancel_left₀ _ hd_ne, pow_succ]
      ring
  · intro B
    obtain ⟨n, hn⟩ := exists_pow_gt_of_one_lt hr_abs B
    exact ⟨n, by dsimp [E]; rwa [norm_pow, Complex.norm_real, Real.norm_eq_abs]⟩

/-- Boundary-endpoint linear-growth instability of `IsStaggeredLeapfrogMode` at `dt * ‖μ‖ = 2`:
for `dt = 1`, `μ = 2 \mathrm{i}`, the repeated-root mode `E n = (-1)^n (2n + 1)`,
`H n = (-1)^n (2n + 2) \mathrm{i}` solves `IsStaggeredLeapfrogMode 1 (2 * I) E H` and grows
linearly (`‖E n‖ = 2n + 1 → ∞`). -/
theorem exists_staggeredLeapfrogMode_unbounded_at_two :
    ∃ E H : ℕ → ℂ, IsStaggeredLeapfrogMode 1 (2 * Complex.I) E H ∧ ∀ B : ℝ, ∃ n : ℕ, B < ‖E n‖ := by
  let E : ℕ → ℂ := fun n ↦ (((-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) : ℝ) : ℂ)
  let H : ℕ → ℂ := fun n ↦ (((-1 : ℝ) ^ n * (2 * (n : ℝ) + 2) : ℝ) : ℂ) * Complex.I
  refine ⟨E, H, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_⟩
    · dsimp [E, H]
      push_cast
      rw [pow_succ (-1 : ℂ) n]
      calc
        (-1 : ℂ) ^ n * (-1 : ℂ) * (2 * ((n : ℂ) + 1) + 1) - (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) =
            (-1 : ℂ) ^ n * ((n : ℂ) + 1) * (-4 : ℂ) := by ring
        _ = (-1 : ℂ) ^ n * ((n : ℂ) + 1) * (4 * Complex.I ^ 2) := by rw [Complex.I_sq]; ring
        _ = 1 * (2 * Complex.I) * ((-1 : ℂ) ^ n * (2 * (n : ℂ) + 2) * Complex.I) := by ring
    · dsimp [E, H]
      push_cast
      rw [pow_succ (-1 : ℂ) n]
      ring
  · intro B
    obtain ⟨n, hn⟩ := exists_nat_gt B
    refine ⟨n, ?_⟩
    have hnorm : ‖E n‖ = |(-1 : ℝ) ^ n * (2 * (n : ℝ) + 1)| := by
      dsimp [E]
      rw [Complex.norm_real, Real.norm_eq_abs]
    have habs : |(-1 : ℝ) ^ n * (2 * (n : ℝ) + 1)| = 2 * (n : ℝ) + 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity)]
    rw [hnorm, habs]
    linarith

/-- Classical two-step scalar leapfrog (explicit midpoint) recurrence
`u^{n+2} = u^n + 2 \Delta t \, \lambda u^{n+1}` for the scalar test equation `\dot{u} = \lambda u`.
-/
def IsScalarLeapfrog (dt : ℝ) (lam : ℂ) (u : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, u (n + 2) = u n + (2 * (dt : ℂ)) * lam * u (n + 1)

/-- Definitional characterization of `Papers.arxiv_2601_01902.IsScalarLeapfrog`. -/
theorem isScalarLeapfrog_def (dt : ℝ) (lam : ℂ) (u : ℕ → ℂ) :
    IsScalarLeapfrog dt lam u =
      (∀ n : ℕ, u (n + 2) = u n + (2 * (dt : ℂ)) * lam * u (n + 1)) :=
  by rfl

/-- Unfolding characterization of `Papers.arxiv_2601_01902.IsScalarLeapfrog`. -/
@[simp, grind =]
theorem isScalarLeapfrog_iff (dt : ℝ) (lam : ℂ) (u : ℕ → ℂ) :
    IsScalarLeapfrog dt lam u ↔
      ∀ n : ℕ, u (n + 2) = u n + (2 * (dt : ℂ)) * lam * u (n + 1) :=
  by rfl

/-- Quadratic invariant `‖u₁‖^2 + ‖u₀‖^2 - 2 α \mathrm{Im}(u₁ \overline{u₀})` for scalar
leapfrog `u₂ = u₀ + 2 \mathrm{i} α u₁`. -/
noncomputable def scalarLeapfrogInvariant (α : ℝ) (u₁ u₀ : ℂ) : ℝ :=
  ‖u₁‖ ^ 2 + ‖u₀‖ ^ 2 - 2 * α * (u₁ * starRingEnd ℂ u₀).im

/-- Definitional characterization of `Papers.arxiv_2601_01902.scalarLeapfrogInvariant`. -/
theorem scalarLeapfrogInvariant_def (α : ℝ) (u₁ u₀ : ℂ) :
    scalarLeapfrogInvariant α u₁ u₀ =
      ‖u₁‖ ^ 2 + ‖u₀‖ ^ 2 - 2 * α * (u₁ * starRingEnd ℂ u₀).im :=
  by rfl

/-- Exact conservation of `scalarLeapfrogInvariant (dt * ω)` along
`IsScalarLeapfrog dt (Complex.I * ω) u`. -/
theorem scalarLeapfrogInvariant_const {dt ω : ℝ} {u : ℕ → ℂ}
    (hsol : IsScalarLeapfrog dt (Complex.I * (ω : ℂ)) u) (n : ℕ) :
    scalarLeapfrogInvariant (dt * ω) (u (n + 1)) (u n) =
      scalarLeapfrogInvariant (dt * ω) (u 1) (u 0) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    refine Eq.trans ?_ ih
    rw [hsol k]
    simp only [scalarLeapfrogInvariant_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring

/-- Coercivity `(1 - |α|) (‖u₁‖^2 + ‖u₀‖^2) ≤ scalarLeapfrogInvariant α u₁ u₀`, strictly
positive-definite for `|α| < 1`. -/
theorem coercive_scalarLeapfrogInvariant (α : ℝ) (u₁ u₀ : ℂ) :
    (1 - |α|) * (‖u₁‖ ^ 2 + ‖u₀‖ ^ 2) ≤ scalarLeapfrogInvariant α u₁ u₀ := by
  have him : |(u₁ * starRingEnd ℂ u₀).im| ≤ ‖u₁‖ * ‖u₀‖ :=
    (Complex.abs_im_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
  have hamgm : 2 * (‖u₁‖ * ‖u₀‖) ≤ ‖u₁‖ ^ 2 + ‖u₀‖ ^ 2 := by nlinarith [sq_nonneg (‖u₁‖ - ‖u₀‖)]
  have hprod : 2 * α * (u₁ * starRingEnd ℂ u₀).im ≤ |α| * (‖u₁‖ ^ 2 + ‖u₀‖ ^ 2) := by
    have h1 : 2 * α * (u₁ * starRingEnd ℂ u₀).im ≤ 2 * |α| * |(u₁ * starRingEnd ℂ u₀).im| := by
      have h := le_abs_self (2 * α * (u₁ * starRingEnd ℂ u₀).im)
      have heq : |2 * α * (u₁ * starRingEnd ℂ u₀).im| =
          2 * |α| * |(u₁ * starRingEnd ℂ u₀).im| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h2 := mul_le_mul_of_nonneg_left him (by positivity : 0 ≤ 2 * |α|)
    have h3 := mul_le_mul_of_nonneg_left hamgm (abs_nonneg α)
    linarith
  rw [scalarLeapfrogInvariant_def]; linarith

/-- Uniform boundedness of classical scalar leapfrog `IsScalarLeapfrog dt (Complex.I * ω) u`
under the true scalar stability condition `|dt * ω| < 1`. -/
theorem bounded_of_isScalarLeapfrog_lt_one {dt ω : ℝ} (hstab : |dt * ω| < 1)
    {u : ℕ → ℂ} (hsol : IsScalarLeapfrog dt (Complex.I * (ω : ℂ)) u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖u n‖ ≤ B := by
  let α : ℝ := dt * ω
  have hden_pos : 0 < 1 - |α| := by dsimp [α]; linarith
  let I₀ : ℝ := scalarLeapfrogInvariant α (u 1) (u 0)
  refine ⟨Real.sqrt (I₀ / (1 - |α|)), Real.sqrt_nonneg _, fun n ↦ ?_⟩
  have hcoerc := coercive_scalarLeapfrogInvariant α (u (n + 1)) (u n)
  rw [scalarLeapfrogInvariant_const hsol n] at hcoerc
  exact Real.le_sqrt_of_sq_le
    ((by nlinarith [sq_nonneg ‖u (n + 1)‖] : ‖u n‖ ^ 2 ≤ ‖u (n + 1)‖ ^ 2 + ‖u n‖ ^ 2).trans
      ((le_div_iff₀ hden_pos).mpr (by linarith)))

/-- Boundary-endpoint linear-growth instability of scalar leapfrog at `dt * |ω| = 1`: for
`dt = 1`, `ω = 1` (`\lambda = \mathrm{i} \omega = \mathrm{i}`), the repeated-root mode
`y n = (n + 1) \mathrm{i}^n` solves `IsScalarLeapfrog 1 Complex.I y` and grows linearly
(`‖y n‖ = n + 1 → ∞`). -/
theorem exists_scalarLeapfrog_unbounded_at_one :
    ∃ y : ℕ → ℂ, IsScalarLeapfrog 1 Complex.I y ∧ ∀ B : ℝ, ∃ n : ℕ, B < ‖y n‖ := by
  let y : ℕ → ℂ := fun n ↦ ((n + 1 : ℝ) : ℂ) * Complex.I ^ n
  refine ⟨y, ?_, ?_⟩
  · intro n
    dsimp [y]
    rw [pow_add Complex.I n 2, pow_succ Complex.I n]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · intro B
    obtain ⟨n, hn⟩ := exists_nat_gt B
    refine ⟨n, ?_⟩
    have hnorm : ‖y n‖ = (n : ℝ) + 1 := by
      dsimp [y]
      rw [norm_mul, Complex.norm_real, norm_pow, Complex.norm_I, one_pow, mul_one,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hnorm]
    linarith

end LeapfrogCFL

/-! ### Crank–Nicolson Time Integration and Fourier Dispersion -/

section CrankNicolson

/-- Implicit Crank–Nicolson one-step relation `(I - \frac{\Delta t}{2} A) u₁ =
(I + \frac{\Delta t}{2} A) u₀` for `\dot{u} = A u`. -/
def IsCrankNicolsonStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (dt : ℝ) (u₀ u₁ : ι → ℝ) : Prop :=
  (1 - (dt / 2) • A) *ᵥ u₁ = (1 + (dt / 2) • A) *ᵥ u₀

/-- Definitional characterization of `Papers.arxiv_2601_01902.IsCrankNicolsonStep`. -/
theorem isCrankNicolsonStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (dt : ℝ) (u₀ u₁ : ι → ℝ) :
    IsCrankNicolsonStep A dt u₀ u₁ =
      ((1 - (dt / 2) • A) *ᵥ u₁ = (1 + (dt / 2) • A) *ᵥ u₀) :=
  by rfl

/-- Unfolding characterization of `Papers.arxiv_2601_01902.IsCrankNicolsonStep`. -/
@[simp, grind =]
theorem isCrankNicolsonStep_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (dt : ℝ) (u₀ u₁ : ι → ℝ) :
    IsCrankNicolsonStep A dt u₀ u₁ ↔
      (1 - (dt / 2) • A) *ᵥ u₁ = (1 + (dt / 2) • A) *ᵥ u₀ :=
  by rfl

private lemma sub_eq_midpoint_mulVec_of_isCrankNicolsonStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {dt : ℝ} {u₀ u₁ : ι → ℝ} :
    IsCrankNicolsonStep A dt u₀ u₁ ↔ u₁ - u₀ = (dt / 2) • (A *ᵥ (u₁ + u₀)) := by
  rw [isCrankNicolsonStep_iff, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, smul_add]
  constructor <;> intro h <;> ext i
  · have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  · have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith

/-- Equivalence of `IsCrankNicolsonStep` with the compact difference-quotient midpoint form
`\frac{u₁ - u₀}{\Delta t} = A \frac{u₁ + u₀}{2}` when `dt ≠ 0`. -/
theorem isCrankNicolsonStep_iff_diff_quotient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {dt : ℝ} (hdt : dt ≠ 0) (u₀ u₁ : ι → ℝ) :
    IsCrankNicolsonStep A dt u₀ u₁ ↔
      dt⁻¹ • (u₁ - u₀) = A *ᵥ ((1 / 2 : ℝ) • (u₁ + u₀)) := by
  rw [sub_eq_midpoint_mulVec_of_isCrankNicolsonStep, Matrix.mulVec_smul]
  constructor <;> intro h <;> ext i
  · have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    calc
      dt⁻¹ * (u₁ i - u₀ i) = dt⁻¹ * (dt / 2 * (A *ᵥ (u₁ + u₀)) i) := by rw [hi]
      _ = 1 / 2 * (A *ᵥ (u₁ + u₀)) i := by field_simp [hdt]
  · have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    calc
      u₁ i - u₀ i = dt * (dt⁻¹ * (u₁ i - u₀ i)) := by field_simp [hdt]
      _ = dt * (1 / 2 * (A *ᵥ (u₁ + u₀)) i) := by rw [hi]
      _ = dt / 2 * (A *ᵥ (u₁ + u₀)) i := by ring

private lemma mulVec_dotProduct_self_eq_zero_of_transpose_eq_neg {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) (v : ι → ℝ) :
    (A *ᵥ v) ⬝ᵥ v = 0 := by
  have hanti : (A *ᵥ v) ⬝ᵥ v = -((A *ᵥ v) ⬝ᵥ v) := calc
    (A *ᵥ v) ⬝ᵥ v = v ⬝ᵥ (Aᵀ *ᵥ v) := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = v ⬝ᵥ ((-A) *ᵥ v) := by rw [hA]
    _ = -(v ⬝ᵥ (A *ᵥ v)) := by rw [Matrix.neg_mulVec, dotProduct_neg]
    _ = -((A *ᵥ v) ⬝ᵥ v) := by rw [dotProduct_comm]
  linarith

/-- Unconditional nonsingularity of `1 - c • A` for every skew-symmetric matrix `Aᵀ = -A` and
every scalar `c : ℝ`. -/
theorem isUnit_det_one_sub_smul_of_transpose_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) (c : ℝ) :
    IsUnit (1 - c • A).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hdot : ((1 - c • A) *ᵥ v) ⬝ᵥ v = v ⬝ᵥ v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_dotProduct, smul_dotProduct,
      mulVec_dotProduct_self_eq_zero_of_transpose_eq_neg hA v, smul_zero, sub_zero]
  rw [hv0, zero_dotProduct] at hdot
  apply hv_ne
  ext i
  have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ v j * v j := fun j _ ↦ mul_self_nonneg (v j)
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdot.symm i
    (Finset.mem_univ i))

/-- Explicit Crank–Nicolson update operator `(I - \frac{\Delta t}{2} A)⁻¹ (I + \frac{\Delta t}{2}
A) u₀`. -/
noncomputable def cnStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (dt : ℝ) (u₀ : ι → ℝ) : ι → ℝ :=
  (1 - (dt / 2) • A)⁻¹ *ᵥ ((1 + (dt / 2) • A) *ᵥ u₀)

/-- Definitional characterization of `Papers.arxiv_2601_01902.cnStep`. -/
theorem cnStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (dt : ℝ) (u₀ : ι → ℝ) :
    cnStep A dt u₀ = (1 - (dt / 2) • A)⁻¹ *ᵥ ((1 + (dt / 2) • A) *ᵥ u₀) :=
  by rfl

/-- Whenever `Aᵀ = -A`, `cnStep A dt u₀` satisfies `IsCrankNicolsonStep A dt u₀`. -/
theorem cnStep_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) (dt : ℝ) (u₀ : ι → ℝ) :
    IsCrankNicolsonStep A dt u₀ (cnStep A dt u₀) := by
  have hunit := isUnit_det_one_sub_smul_of_transpose_eq_neg hA (dt / 2)
  rw [isCrankNicolsonStep_iff, cnStep_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Whenever `Aᵀ = -A`, `IsCrankNicolsonStep A dt u₀ u₁` holds if and only if
`u₁ = cnStep A dt u₀`. -/
theorem isCrankNicolsonStep_iff_eq_cnStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) (dt : ℝ) (u₀ u₁ : ι → ℝ) :
    IsCrankNicolsonStep A dt u₀ u₁ ↔ u₁ = cnStep A dt u₀ := by
  refine ⟨fun hstep ↦ ?_, fun heq ↦ heq ▸ cnStep_spec hA dt u₀⟩
  have hunit := isUnit_det_one_sub_smul_of_transpose_eq_neg hA (dt / 2)
  rw [isCrankNicolsonStep_iff] at hstep
  calc
    u₁ = ((1 - (dt / 2) • A)⁻¹ * (1 - (dt / 2) • A)) *ᵥ u₁ := by
        rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    _ = (1 - (dt / 2) • A)⁻¹ *ᵥ ((1 - (dt / 2) • A) *ᵥ u₁) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = cnStep A dt u₀ := by rw [hstep, cnStep_def]

/-- Unique solvability of the Crank–Nicolson update for any skew-symmetric matrix `Aᵀ = -A` and
any time step `dt : ℝ`. -/
theorem existsUnique_isCrankNicolsonStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) (dt : ℝ) (u₀ : ι → ℝ) :
    ∃! u₁ : ι → ℝ, IsCrankNicolsonStep A dt u₀ u₁ :=
  ⟨cnStep A dt u₀, cnStep_spec hA dt u₀,
    fun _ hstep ↦ (isCrankNicolsonStep_iff_eq_cnStep hA dt u₀ _).mp hstep⟩

/-- Exact Euclidean norm-square conservation `u₁ ⬝ᵥ u₁ = u₀ ⬝ᵥ u₀` for any Crank–Nicolson step
of a skew-symmetric matrix `Aᵀ = -A` and any `dt : ℝ`. -/
theorem dotProduct_eq_of_isCrankNicolsonStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : Aᵀ = -A) {dt : ℝ} {u₀ u₁ : ι → ℝ}
    (hstep : IsCrankNicolsonStep A dt u₀ u₁) :
    u₁ ⬝ᵥ u₁ = u₀ ⬝ᵥ u₀ := by
  have hmid := sub_eq_midpoint_mulVec_of_isCrankNicolsonStep.mp hstep
  have hdiff : (u₁ - u₀) ⬝ᵥ (u₁ + u₀) = (u₁ ⬝ᵥ u₁) - (u₀ ⬝ᵥ u₀) := by
    rw [sub_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm u₀ u₁]
    ring
  have hrhs : ((dt / 2) • (A *ᵥ (u₁ + u₀))) ⬝ᵥ (u₁ + u₀) = 0 := by
    rw [smul_dotProduct, mulVec_dotProduct_self_eq_zero_of_transpose_eq_neg hA (u₁ + u₀),
      smul_zero]
  rw [hmid] at hdiff
  linarith

private lemma discreteEnergy_eq_half_dx_dotProduct_elim {N : ℕ} [NeZero N] (dx : ℝ)
    (E H : ZMod N → ℝ) :
    discreteEnergy dx E H = (dx / 2) * (Sum.elim H E ⬝ᵥ Sum.elim H E) := by
  simp only [discreteEnergy_def, discreteL2NormSq_def, discreteL2Inner_def, dotProduct,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

/-- Unconditional one-step discrete electromagnetic energy conservation: for any
skew-symmetric stencil `IsSkewStencil w`, grid spacing `dx : ℝ`, and time step `dt : ℝ`, any
Crank–Nicolson step of `maxwellBlockMatrix (convMatrix w)` preserves `discreteEnergy dx` exactly. -/
theorem discreteEnergy_eq_of_isCrankNicolsonStep {N R : ℕ} [NeZero N] (dx dt : ℝ)
    {w : StencilIdx R → ℝ} (hw : IsSkewStencil w) {E₀ H₀ E₁ H₁ : ZMod N → ℝ}
    (hstep : IsCrankNicolsonStep (maxwellBlockMatrix (convMatrix w)) dt
      (Sum.elim H₀ E₀) (Sum.elim H₁ E₁)) :
    discreteEnergy dx E₁ H₁ = discreteEnergy dx E₀ H₀ := by
  have hA : (maxwellBlockMatrix (convMatrix (N := N) w))ᵀ =
      -maxwellBlockMatrix (convMatrix (N := N) w) :=
    transpose_maxwellBlockMatrix_eq_neg (transpose_convMatrix_eq_neg_of_isSkewStencil hw)
  rw [discreteEnergy_eq_half_dx_dotProduct_elim, discreteEnergy_eq_half_dx_dotProduct_elim,
    dotProduct_eq_of_isCrankNicolsonStep hA hstep]

/-- Multi-step unconditional discrete electromagnetic energy conservation for iterated
Crank–Nicolson updates `(cnStep (maxwellBlockMatrix (convMatrix w)) dt)^[n] (Sum.elim H₀ E₀)` for
all `dt : ℝ` and all `n : ℕ`. -/
theorem discreteEnergy_cnStep_iterate {N R : ℕ} [NeZero N] (dx dt : ℝ)
    {w : StencilIdx R → ℝ} (hw : IsSkewStencil w) (E₀ H₀ : ZMod N → ℝ) (n : ℕ) :
    let U := (cnStep (maxwellBlockMatrix (convMatrix w)) dt)^[n] (Sum.elim H₀ E₀)
    discreteEnergy dx (U ∘ Sum.inr) (U ∘ Sum.inl) = discreteEnergy dx E₀ H₀ := by
  have hA : (maxwellBlockMatrix (convMatrix (N := N) w))ᵀ =
      -maxwellBlockMatrix (convMatrix (N := N) w) :=
    transpose_maxwellBlockMatrix_eq_neg (transpose_convMatrix_eq_neg_of_isSkewStencil hw)
  induction n with
  | zero =>
    dsimp only [Function.iterate_zero_apply]
    have hinr : Sum.elim H₀ E₀ ∘ Sum.inr = E₀ := funext fun _ ↦ rfl
    have hinl : Sum.elim H₀ E₀ ∘ Sum.inl = H₀ := funext fun _ ↦ rfl
    rw [hinr, hinl]
  | succ k ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    let Uk := (cnStep (maxwellBlockMatrix (convMatrix w)) dt)^[k] (Sum.elim H₀ E₀)
    let Uk1 := cnStep (maxwellBlockMatrix (convMatrix w)) dt Uk
    have hUk : Sum.elim (Uk ∘ Sum.inl) (Uk ∘ Sum.inr) = Uk := by ext x; cases x <;> rfl
    have hUk1 : Sum.elim (Uk1 ∘ Sum.inl) (Uk1 ∘ Sum.inr) = Uk1 := by ext x; cases x <;> rfl
    have hstep : IsCrankNicolsonStep (maxwellBlockMatrix (convMatrix w)) dt
        (Sum.elim (Uk ∘ Sum.inl) (Uk ∘ Sum.inr))
        (Sum.elim (Uk1 ∘ Sum.inl) (Uk1 ∘ Sum.inr)) := by
      rw [hUk, hUk1]; exact cnStep_spec hA dt Uk
    exact (discreteEnergy_eq_of_isCrankNicolsonStep dx dt hw hstep).trans ih

/-- Fourier dispersion (Cayley amplification) factor `\mu_{\mathrm{CN}} = (1 + \frac{\Delta t}{2}
\lambda) / (1 - \frac{\Delta t}{2} \lambda)` of one Crank–Nicolson step for a mode with eigenvalue
`lam`. -/
noncomputable def cnDispersionFactor (dt : ℝ) (lam : ℂ) : ℂ :=
  (1 + ((dt / 2 : ℝ) : ℂ) * lam) / (1 - ((dt / 2 : ℝ) : ℂ) * lam)

/-- Definitional characterization of `Papers.arxiv_2601_01902.cnDispersionFactor`. -/
theorem cnDispersionFactor_def (dt : ℝ) (lam : ℂ) :
    cnDispersionFactor dt lam =
      (1 + ((dt / 2 : ℝ) : ℂ) * lam) / (1 - ((dt / 2 : ℝ) : ℂ) * lam) :=
  by rfl

/-- Nonvanishing of the Crank–Nicolson denominator `1 - \frac{\Delta t}{2} \lambda` whenever
`lam.re = 0`. -/
theorem one_sub_half_dt_mul_ne_zero (dt : ℝ) {lam : ℂ} (hlam : lam.re = 0) :
    1 - ((dt / 2 : ℝ) : ℂ) * lam ≠ 0 := by
  intro h0; have hre := congrArg Complex.re h0; simp [hlam] at hre

/-- Exact unit modulus `‖cnDispersionFactor dt lam‖ = 1` (zero numerical dissipation) for every
purely imaginary eigenvalue `lam.re = 0` and every `dt : ℝ`. -/
theorem norm_cnDispersionFactor_eq_one (dt : ℝ) {lam : ℂ} (hlam : lam.re = 0) :
    ‖cnDispersionFactor dt lam‖ = 1 := by
  let z : ℂ := 1 + ((dt / 2 : ℝ) : ℂ) * lam
  have hconj : starRingEnd ℂ z = 1 - ((dt / 2 : ℝ) : ℂ) * lam := by
    dsimp [z]
    rw [map_add, map_one, map_mul, Complex.conj_ofReal, conj_eq_neg_of_re_eq_zero hlam, mul_neg,
      sub_eq_add_neg]
  have hz_ne : z ≠ 0 := fun h0 ↦ by have hre := congrArg Complex.re h0; simp [z, hlam] at hre
  rw [cnDispersionFactor_def, ← hconj, norm_div, Complex.norm_conj]
  exact div_self (norm_ne_zero_iff.mpr hz_ne)

/-- Scalar modal Crank–Nicolson step characterization: when `lam.re = 0`,
`(1 - \frac{\Delta t}{2}\lambda) u₁ = (1 + \frac{\Delta t}{2}\lambda) u₀` holds iff
`u₁ = cnDispersionFactor dt lam * u₀`. -/
theorem cnDispersionFactor_mul_eq_iff (dt : ℝ) {lam : ℂ} (hlam : lam.re = 0) (u₀ u₁ : ℂ) :
    (1 - ((dt / 2 : ℝ) : ℂ) * lam) * u₁ = (1 + ((dt / 2 : ℝ) : ℂ) * lam) * u₀ ↔
      u₁ = cnDispersionFactor dt lam * u₀ := by
  have hden := one_sub_half_dt_mul_ne_zero dt hlam
  rw [cnDispersionFactor_def]
  constructor <;> intro h
  · rw [← mul_div_cancel_left₀ u₁ hden, h, mul_div_right_comm]
  · rw [h]; field_simp [hden]

/-- For any skew-symmetric stencil `IsSkewStencil w`, `cnDispersionFactor dt (stencilSymbol w θ)`
has exact unit modulus `1` for all `dt, θ : ℝ`. -/
theorem norm_cnDispersionFactor_stencilSymbol_eq_one {R : ℕ} {w : StencilIdx R → ℝ}
    (hw : IsSkewStencil w) (dt θ : ℝ) :
    ‖cnDispersionFactor dt (stencilSymbol w θ)‖ = 1 :=
  norm_cnDispersionFactor_eq_one dt (stencilSymbol_re_eq_zero hw θ)

/-- Determinant formula `det (1 - (dt / 2) • maxwellFourierBlock μ) = 1 + (dt / 2 * ‖μ‖) ^ 2`
when `μ.re = 0`. -/
theorem det_one_sub_half_dt_maxwellFourierBlock (dt : ℝ) {μ : ℂ} (hμ : μ.re = 0) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) - ((dt / 2 : ℝ) : ℂ) • maxwellFourierBlock μ).det =
      (((1 + (dt / 2 * ‖μ‖) ^ 2 : ℝ) : ℂ)) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, Fin.isValue, ite_true, Matrix.smul_apply,
    maxwellFourierBlock_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ite_false, smul_eq_mul]
  have hsq : (((dt / 2 : ℝ) : ℂ) * μ) ^ 2 = -(((dt / 2 * ‖μ‖) ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, sq_eq_neg_norm_sq_of_re_eq_zero hμ]; push_cast; ring
  have h1 : (1 - ((dt / 2 : ℝ) : ℂ) * 0) * (1 - ((dt / 2 : ℝ) : ℂ) * 0) -
      (0 - ((dt / 2 : ℝ) : ℂ) * μ) * (0 - ((dt / 2 : ℝ) : ℂ) * μ) =
      1 - (((dt / 2 : ℝ) : ℂ) * μ) ^ 2 := by ring
  rw [h1, hsq]
  push_cast
  ring

/-- Unconditional nonsingularity of `1 - (dt / 2) • maxwellFourierBlock μ` whenever `μ.re = 0`:
`IsUnit (det (1 - (dt / 2) • maxwellFourierBlock μ))`. -/
theorem isUnit_det_one_sub_half_dt_maxwellFourierBlock (dt : ℝ) {μ : ℂ} (hμ : μ.re = 0) :
    IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℂ) - ((dt / 2 : ℝ) : ℂ) • maxwellFourierBlock μ).det := by
  rw [isUnit_iff_ne_zero, det_one_sub_half_dt_maxwellFourierBlock dt hμ, ne_eq,
    Complex.ofReal_eq_zero]
  positivity

private lemma cnCayleyBlock_mulVec_eigen {dt : ℝ} {μ lam : ℂ}
    (hunit : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ((dt / 2 : ℝ) : ℂ) • maxwellFourierBlock μ).det)
    (hden : 1 - ((dt / 2 : ℝ) : ℂ) * lam ≠ 0)
    {v : Fin 2 → ℂ} (hv : maxwellFourierBlock μ *ᵥ v = lam • v) :
    ((1 - ((dt / 2 : ℝ) : ℂ) • maxwellFourierBlock μ)⁻¹ *
      (1 + ((dt / 2 : ℝ) : ℂ) • maxwellFourierBlock μ)) *ᵥ v =
      cnDispersionFactor dt lam • v := by
  let c : ℂ := ((dt / 2 : ℝ) : ℂ)
  let M : Matrix (Fin 2) (Fin 2) ℂ := maxwellFourierBlock μ
  have hplus : (1 + c • M) *ᵥ v = (1 + c * lam) • v := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv, smul_smul, add_smul, one_smul]
  have hminus : (1 - c • M) *ᵥ (cnDispersionFactor dt lam • v) = (1 + c * lam) • v := by
    rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv,
      smul_smul]
    have hv_sub : v - (c * lam) • v = (1 - c * lam) • v := by rw [sub_smul, one_smul]
    rw [hv_sub, smul_smul, cnDispersionFactor_def]
    dsimp [c]
    rw [div_mul_cancel₀ _ hden]
  calc
    ((1 - c • M)⁻¹ * (1 + c • M)) *ᵥ v = (1 - c • M)⁻¹ *ᵥ ((1 + c • M) *ᵥ v) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    _ = (1 - c • M)⁻¹ *ᵥ ((1 - c • M) *ᵥ (cnDispersionFactor dt lam • v)) := by rw [hplus, hminus]
    _ = ((1 - c • M)⁻¹ * (1 - c • M)) *ᵥ (cnDispersionFactor dt lam • v) :=
      Matrix.mulVec_mulVec _ _ _
    _ = cnDispersionFactor dt lam • v := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-- Eigenvalue action of the $2 \times 2$ Crank–Nicolson Cayley amplification matrix on the
symmetric Fourier mode `![1, 1]`: when `μ.re = 0`, `![1, 1]` is an eigenvector with eigenvalue
`cnDispersionFactor dt μ`. -/
theorem cnCayleyBlock_mulVec_pos (dt : ℝ) {μ : ℂ} (hμ : μ.re = 0) :
    ((1 - ((dt / 2 : ℝ) : ℂ) • maxwellFourierBlock μ)⁻¹ *
      (1 + ((dt / 2 : ℝ) : ℂ) • maxwellFourierBlock μ)) *ᵥ ![1, 1] =
      cnDispersionFactor dt μ • ![1, 1] :=
  cnCayleyBlock_mulVec_eigen (isUnit_det_one_sub_half_dt_maxwellFourierBlock dt hμ)
    (one_sub_half_dt_mul_ne_zero dt hμ) (maxwellFourierBlock_eigen_pos μ)

/-- Eigenvalue action of the $2 \times 2$ Crank–Nicolson Cayley amplification matrix on the
antisymmetric Fourier mode `![1, -1]`: when `μ.re = 0`, `![1, -1]` is an eigenvector with
eigenvalue `cnDispersionFactor dt (-μ)`. -/
theorem cnCayleyBlock_mulVec_neg (dt : ℝ) {μ : ℂ} (hμ : μ.re = 0) :
    ((1 - ((dt / 2 : ℝ) : ℂ) • maxwellFourierBlock μ)⁻¹ *
      (1 + ((dt / 2 : ℝ) : ℂ) • maxwellFourierBlock μ)) *ᵥ ![1, -1] =
      cnDispersionFactor dt (-μ) • ![1, -1] :=
  cnCayleyBlock_mulVec_eigen (isUnit_det_one_sub_half_dt_maxwellFourierBlock dt hμ)
    (one_sub_half_dt_mul_ne_zero dt (by simp [hμ])) (maxwellFourierBlock_eigen_neg μ)

end CrankNicolson

/-! ### Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive non-degenerate trajectory witness for `bounded_staggeredLeapfrogMode_of_cfl` on
`N = 4`, `R = 1`, `w = centeredDiffStencil (1 / 4)`, `dt = 1 / 4`, and Fourier mode `k = 1`:
`dt * maxWaveSpeed w = 1 < 2`, and the explicit oscillatory mode `E n = \zeta^n`,
`H n = -\mathrm{i}(\zeta - 1)\zeta^n` with `\zeta = \frac{1 + \mathrm{i}\sqrt{3}}{2}` solves
`IsStaggeredLeapfrogMode (1 / 4) (stencilSymbol w (modeAngle 4 1)) E H` with `E 1 ≠ E 0` and
uniform bound `‖E n‖ ≤ 1 ∧ ‖H n‖ ≤ 1`. -/
theorem staggeredLeapfrogMode_cfl_trajectory_witness :
    let w : StencilIdx 1 → ℝ := centeredDiffStencil (1 / 4)
    let dt : ℝ := 1 / 4
    let μ : ℂ := stencilSymbol w (modeAngle 4 1)
    let ζ : ℂ := (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
    let E : ℕ → ℂ := fun n ↦ ζ ^ n
    let H : ℕ → ℂ := fun n ↦ (-Complex.I * (ζ - 1)) * ζ ^ n
    IsSkewStencil w ∧
      0 < dt ∧
      dt * maxWaveSpeed w = 1 ∧
      dt * maxWaveSpeed w < 2 ∧
      IsStaggeredLeapfrogMode dt μ E H ∧
      E 1 ≠ E 0 ∧
      ∀ n : ℕ, ‖E n‖ ≤ 1 ∧ ‖H n‖ ≤ 1 := by
  let w : StencilIdx 1 → ℝ := centeredDiffStencil (1 / 4)
  let dt : ℝ := 1 / 4
  let μ : ℂ := stencilSymbol w (modeAngle 4 1)
  let ζ : ℂ := (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
  let E : ℕ → ℂ := fun n ↦ ζ ^ n
  let H : ℕ → ℂ := fun n ↦ (-Complex.I * (ζ - 1)) * ζ ^ n
  have hw : IsSkewStencil w := isSkewStencil_centeredDiffStencil (1 / 4)
  have hcmax : maxWaveSpeed w = 4 := by rw [maxWaveSpeed_centeredDiffStencil]; norm_num
  have hmode : modeAngle 4 1 = Real.pi / 2 := by
    rw [modeAngle_apply, show (1 : ZMod 4).val = 1 by decide]; push_cast; ring
  have hμ : μ = 4 * Complex.I := by
    dsimp [μ]
    rw [hmode, stencilSymbol_centeredDiffStencil, Real.sin_pi_div_two]
    push_cast; ring
  have hdt_mul : (dt : ℂ) * μ = Complex.I := by
    rw [hμ]; dsimp [dt]; push_cast; ring
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hζ_quad : ζ ^ 2 - ζ + 1 = 0 := by
    dsimp [ζ]
    calc
      ((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 2 -
          (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 + 1 =
          (Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2 + 3) / 4 := by ring
      _ = 0 := by rw [Complex.I_sq, hsq3]; ring
  have hnorm_ζ : ‖ζ‖ = 1 := by
    have hre : ζ.re = 1 / 2 := by simp [ζ]
    have him : ζ.im = Real.sqrt 3 / 2 := by simp [ζ]
    rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
    have hsum : (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      ring_nf; rw [h3]; norm_num
    rw [hsum, Real.sqrt_one]
  refine ⟨hw, by norm_num [dt], by rw [hcmax]; norm_num [dt], by rw [hcmax]; norm_num [dt],
    ?_, ?_, ?_⟩
  · intro n
    rw [hdt_mul]
    refine ⟨?_, ?_⟩
    · dsimp [E, H]
      rw [pow_succ ζ n]
      calc
        ζ ^ n * ζ - ζ ^ n = (1 : ℂ) * (ζ - 1) * ζ ^ n := by ring
        _ = (-Complex.I ^ 2) * (ζ - 1) * ζ ^ n := by rw [Complex.I_sq]; ring
        _ = Complex.I * ((-Complex.I * (ζ - 1)) * ζ ^ n) := by ring
    · dsimp [E, H]
      rw [pow_succ ζ n]
      have hsub : ζ ^ 2 - ζ = -1 := by linear_combination hζ_quad
      calc
        (-Complex.I * (ζ - 1)) * (ζ ^ n * ζ) - (-Complex.I * (ζ - 1)) * ζ ^ n =
            -Complex.I * ((ζ ^ 2 - ζ) - ζ + 1) * ζ ^ n := by ring
        _ = -Complex.I * (-1 - ζ + 1) * ζ ^ n := by rw [hsub]
        _ = Complex.I * (ζ ^ n * ζ) := by ring
  · intro h01
    have hζ1 : ζ = 1 := by simpa [E] using h01
    have him := congrArg Complex.im hζ1
    simp [ζ] at him
  · intro n
    have hEn : ‖E n‖ = 1 := by dsimp [E]; rw [norm_pow, hnorm_ζ, one_pow]
    have hζm1 : ‖ζ - 1‖ = 1 := by
      have hsub : ζ - 1 = (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by dsimp [ζ]; ring
      have hre : (ζ - 1).re = -1 / 2 := by rw [hsub]; simp
      have him : (ζ - 1).im = Real.sqrt 3 / 2 := by rw [hsub]; simp
      rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
      have hsum : (-1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        ring_nf; rw [h3]; norm_num
      rw [hsum, Real.sqrt_one]
    have hHn : ‖H n‖ = 1 := by
      dsimp [H]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, hζm1, norm_pow, hnorm_ζ,
        one_pow, mul_one]
    exact ⟨hEn.le, hHn.le⟩

/-- Positive non-degenerate trajectory witness for `bounded_of_isScalarLeapfrog_lt_one` at
`ω = 1`, `dt = 1 / 2`: `|dt * ω| = 1 / 2 < 1`, and the explicit geometric mode
`y n = (\frac{\mathrm{i} + \sqrt{3}}{2})^n` solves `IsScalarLeapfrog (1 / 2) (Complex.I * 1) y`
with `y 1 ≠ y 0` and exact unit modulus `‖y n‖ = 1` for all `n : ℕ`. -/
theorem scalarLeapfrog_lt_one_trajectory_witness :
    let dt : ℝ := 1 / 2
    let ω : ℝ := 1
    let ζ : ℂ := (Complex.I + (Real.sqrt 3 : ℂ)) / 2
    let y : ℕ → ℂ := fun n ↦ ζ ^ n
    |dt * ω| = 1 / 2 ∧
      |dt * ω| < 1 ∧
      IsScalarLeapfrog dt (Complex.I * (ω : ℂ)) y ∧
      y 1 ≠ y 0 ∧
      ∀ n : ℕ, ‖y n‖ ≤ 1 := by
  let dt : ℝ := 1 / 2
  let ω : ℝ := 1
  let ζ : ℂ := (Complex.I + (Real.sqrt 3 : ℂ)) / 2
  let y : ℕ → ℂ := fun n ↦ ζ ^ n
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hnorm_ζ : ‖ζ‖ = 1 := by
    have hre : ζ.re = Real.sqrt 3 / 2 := by simp [ζ]
    have him : ζ.im = 1 / 2 := by simp [ζ]
    rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
    have hsum : (Real.sqrt 3 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      ring_nf; rw [h3]; norm_num
    rw [hsum, Real.sqrt_one]
  refine ⟨by norm_num [dt, ω], by norm_num [dt, ω], ?_, ?_, ?_⟩
  · intro n
    have hchar : ζ ^ 2 = 1 + (2 * (dt : ℂ)) * (Complex.I * (ω : ℂ)) * ζ := by
      dsimp [ζ, dt, ω]
      push_cast
      calc
        ((Complex.I + (Real.sqrt 3 : ℂ)) / 2) ^ 2 =
            (Complex.I ^ 2 + 2 * Complex.I * (Real.sqrt 3 : ℂ) + (Real.sqrt 3 : ℂ) ^ 2) / 4 := by
          ring
        _ = (2 + 2 * Complex.I * (Real.sqrt 3 : ℂ)) / 4 := by
          rw [Complex.I_sq, hsq3]; ring
        _ = 1 + 2 * (1 / 2 : ℂ) * (Complex.I * 1) * ((Complex.I + (Real.sqrt 3 : ℂ)) / 2) := by
          ring_nf; rw [Complex.I_sq]; ring
    dsimp only [y]
    rw [pow_add ζ n 2, hchar, pow_succ]
    ring
  · intro h01
    have hζ1 : ζ = 1 := by simpa [y] using h01
    have him := congrArg Complex.im hζ1
    simp [ζ] at him
  · intro n
    dsimp [y]
    rw [norm_pow, hnorm_ζ, one_pow]

/-- Intended-domain non-vacuity witness on `N = 4`, `R = 1`, `dx = 1 / 4`: the centered-difference
stencil `w = centeredDiffStencil (1 / 4)` satisfies `IsSkewStencil w`, `maxWaveSpeed w = 4`,
`stencilSymbol w (modeAngle 4 1) = 4 \mathrm{i}`, and under a large Crank–Nicolson step `dt = 1`
(exceeding the explicit CFL limit `2 / maxWaveSpeed w = 1 / 2`) produces a non-stationary discrete
trajectory conserving `discreteEnergy (1 / 4)` identically across all `n : ℕ`. -/
theorem nonvacuity_spectral_cn_four_one :
    let w : StencilIdx 1 → ℝ := centeredDiffStencil (1 / 4)
    IsSkewStencil w ∧
      maxWaveSpeed w = 4 ∧
      stencilSymbol w (modeAngle 4 1) = 4 * Complex.I ∧
      ‖cnDispersionFactor 1 (stencilSymbol w (modeAngle 4 1))‖ = 1 ∧
      ∃ E₀ H₀ : ZMod 4 → ℝ,
        let U := fun n ↦ (cnStep (maxwellBlockMatrix (convMatrix w)) 1)^[n] (Sum.elim H₀ E₀)
        (∀ n : ℕ, discreteEnergy (1 / 4) (U n ∘ Sum.inr) (U n ∘ Sum.inl) = 1 / 8) ∧
          U 1 ≠ U 0 := by
  let w : StencilIdx 1 → ℝ := centeredDiffStencil (1 / 4)
  have hw : IsSkewStencil w := isSkewStencil_centeredDiffStencil (1 / 4)
  have hcmax : maxWaveSpeed w = 4 := by rw [maxWaveSpeed_centeredDiffStencil]; norm_num
  have hmode : modeAngle 4 1 = Real.pi / 2 := by
    rw [modeAngle_apply, show (1 : ZMod 4).val = 1 by decide]; push_cast; ring
  have hsym : stencilSymbol w (modeAngle 4 1) = 4 * Complex.I := by
    rw [hmode, stencilSymbol_centeredDiffStencil, Real.sin_pi_div_two]; push_cast; ring
  let E₀ : ZMod 4 → ℝ := Pi.single 0 1
  let H₀ : ZMod 4 → ℝ := 0
  refine ⟨hw, hcmax, hsym, norm_cnDispersionFactor_stencilSymbol_eq_one hw 1 (modeAngle 4 1),
    E₀, H₀, ?_, ?_⟩
  · intro n
    rw [discreteEnergy_cnStep_iterate (1 / 4) 1 hw E₀ H₀ n, discreteEnergy_def,
      discreteL2NormSq_zero, mul_zero, add_zero, discreteL2NormSq_def, discreteL2Inner_def,
      dotProduct, Fintype.sum_eq_single (0 : ZMod 4)
        (fun i hi ↦ by simp [E₀, Pi.single_eq_of_ne hi])]
    simp only [E₀, Pi.single_eq_same]; norm_num
  · intro hstat
    have hA : (maxwellBlockMatrix (convMatrix (N := 4) w))ᵀ =
        -maxwellBlockMatrix (convMatrix (N := 4) w) :=
      transpose_maxwellBlockMatrix_eq_neg (transpose_convMatrix_eq_neg_of_isSkewStencil hw)
    have hstep := cnStep_spec hA 1 (Sum.elim H₀ E₀)
    change cnStep (maxwellBlockMatrix (convMatrix w)) 1 (Sum.elim H₀ E₀) = Sum.elim H₀ E₀ at hstat
    rw [hstat, sub_eq_midpoint_mulVec_of_isCrankNicolsonStep, sub_self] at hstep
    have hev := congrFun hstep (Sum.inl 3)
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
      show Sum.elim H₀ E₀ + Sum.elim H₀ E₀ = Sum.elim (H₀ + H₀) (E₀ + E₀) by
        ext x; cases x <;> rfl,
      maxwellBlockMatrix_mulVec_elim, Sum.elim_inl] at hev
    have hmul : (convMatrix w *ᵥ (E₀ + E₀)) 3 = 4 := by
      rw [convMatrix_mulVec, convOp_apply, ← Equiv.sum_comp (stencilEquivFin 1), Fin.sum_univ_three]
      simp only [stencilEquivFin_apply, stencilIdxToZMod_apply, w, centeredDiffStencil_apply,
        Fin.val_zero, Fin.val_one, Fin.val_two, E₀, Pi.add_apply]
      norm_num
      rw [show (4 : ZMod 4) = 0 by decide]
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (2 : ZMod 4) ≠ 0 by decide)]
      norm_num
    rw [hmul] at hev
    norm_num at hev

/-- Sharpness of `lam.re = 0` in `norm_cnDispersionFactor_eq_one`: for `dt = 2` and real positive
eigenvalue `lam = 1 / 2`, `‖cnDispersionFactor 2 (1 / 2)‖ = 3 ≠ 1`. -/
theorem norm_cnDispersionFactor_ne_one_witness :
    ‖cnDispersionFactor 2 (1 / 2 : ℂ)‖ = 3 ∧ ‖cnDispersionFactor 2 (1 / 2 : ℂ)‖ ≠ 1 := by
  have hval : cnDispersionFactor 2 (1 / 2 : ℂ) = 3 := by rw [cnDispersionFactor_def]; norm_num
  rw [hval, show ‖(3 : ℂ)‖ = 3 by norm_num]
  exact ⟨rfl, by norm_num⟩

end Witnesses

end Papers.arxiv_2601_01902
