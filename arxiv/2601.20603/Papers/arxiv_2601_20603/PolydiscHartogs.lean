module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter V Dovbush, Steven G Krantz, "A
   Canonical Characterization of Normal Functions", arXiv:2601.20603,
   https://arxiv.org/abs/2601.20603. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.HartogsLemma

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Multivariable Hartogs's Lemma on Polydiscs and Complex Euclidean Space

Proves the multivariable polydisc area-average submean inequality for the logarithmic modulus
deficit and Hartogs's lemma for holomorphic sequences with arbitrary growth exponents `m : ℕ → ℕ`,
both on `(Fin n → ℂ)` and on `EuclideanSpace ℂ (Fin n)`.

## Main declarations

* `logModulusDeficitPi`, `logModulusDeficitPi_def`,
  `logModulusDeficitPi_apply`, `logModulusDeficitPi_slice`,
  `logModulusDeficitPi_cons`: the nonnegative extended-real logarithmic modulus deficit
  on `Fin n → ℂ` and its coordinate-slice identifications.
* `lintegral_ball_pi_logModulusDeficitPi_le`: polydisc submean inequality for
  `logModulusDeficitPi` of holomorphic functions, proved by induction on the dimension `n` via
  `MeasurableEquiv.piFinSuccAbove`, Tonelli's theorem, and
  `Complex.lintegral_ball_logModulusDeficit_le`.
* `eventually_forall_norm_le_of_limsup_norm_le_pi`: multivariable Hartogs's lemma on
  `Fin n → ℂ` for sequences of holomorphic functions with growth exponents `m : ℕ → ℕ`.
* `eventually_forall_norm_le_of_limsup_norm_le_euclidean`: multivariable Hartogs's lemma on
  `EuclideanSpace ℂ (Fin n)`, obtained by transport along `EuclideanSpace.equiv (Fin n) ℂ`.

## Source correspondence

Supports the multivariable Hartogs power-series convergence argument in
`separate-normality.tex` (`arXiv:2601.20603`, Section 3).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20603

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

/-! ### Logarithmic modulus deficit on polydiscs -/

section PolydiscDeficit

/-- The nonnegative extended-real logarithmic modulus deficit
`((Real.log B : EReal) - ENNReal.log (ENNReal.ofReal ‖f z‖)).toENNReal` of `f : (Fin n → ℂ) → ℂ`
relative to a scale `B : ℝ`. -/
noncomputable def logModulusDeficitPi {n : ℕ} (f : (Fin n → ℂ) → ℂ) (B : ℝ)
    (z : Fin n → ℂ) : ℝ≥0∞ :=
  (((Real.log B : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖f z‖)).toENNReal

/-- Definitional unfolding of `logModulusDeficitPi`. -/
theorem logModulusDeficitPi_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (B : ℝ) (z : Fin n → ℂ) :
    logModulusDeficitPi f B z =
      (((Real.log B : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖f z‖)).toENNReal :=
  rfl

@[simp, grind =]
theorem logModulusDeficitPi_apply {n : ℕ} (f : (Fin n → ℂ) → ℂ) (B : ℝ) (z : Fin n → ℂ) :
    logModulusDeficitPi f B z =
      (((Real.log B : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖f z‖)).toENNReal :=
  rfl

/-- Slicing `logModulusDeficitPi` along the zeroth coordinate agrees with the one-variable
`Complex.logModulusDeficit`. -/
theorem logModulusDeficitPi_slice {n : ℕ} (f : (Fin (n + 1) → ℂ) → ℂ) (B : ℝ)
    (w₀ : ℂ) (w' : Fin n → ℂ) :
    logModulusDeficitPi f B (Fin.cons w₀ w') =
      logModulusDeficit (fun ζ ↦ f (Fin.cons ζ w')) B w₀ := by
  rw [logModulusDeficitPi_def, logModulusDeficit_def]

/-- Fixing the zeroth coordinate of `f : (Fin (n + 1) → ℂ) → ℂ` reduces `logModulusDeficitPi` to
the `n`-variable deficit of the remaining coordinates. -/
theorem logModulusDeficitPi_cons {n : ℕ} (f : (Fin (n + 1) → ℂ) → ℂ) (B : ℝ)
    (w₀ : ℂ) (w' : Fin n → ℂ) :
    logModulusDeficitPi (fun y ↦ f (Fin.cons w₀ y)) B w' =
      logModulusDeficitPi f B (Fin.cons w₀ w') := by
  rw [logModulusDeficitPi_def, logModulusDeficitPi_def]

private lemma continuous_const_sub_ereal (c : ℝ) :
    Continuous (fun x : EReal ↦ (c : EReal) - x) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have hadd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) ((c : EReal), -x) :=
    EReal.continuousAt_add (.inl (EReal.coe_ne_top c)) (.inl (EReal.coe_ne_bot c))
  have hcomp : ContinuousAt (fun y : EReal ↦ ((c : EReal), -y)) x :=
    continuousAt_const.prodMk continuous_neg.continuousAt
  simpa only [sub_eq_add_neg, Function.comp_def] using ContinuousAt.comp
    (f := fun y : EReal ↦ ((c : EReal), -y)) hadd hcomp

private lemma continuousOn_logModulusDeficitPi {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    {s : Set (Fin n → ℂ)} (hg : ContinuousOn g s) (B : ℝ) :
    ContinuousOn (logModulusDeficitPi g B) s := by
  have hlog : ContinuousOn (fun z ↦ ENNReal.log (ENNReal.ofReal ‖g z‖)) s :=
    ENNReal.continuous_log.comp_continuousOn
      (ENNReal.continuous_ofReal.comp_continuousOn hg.norm)
  exact EReal.continuous_toENNReal.comp_continuousOn
    ((continuous_const_sub_ereal (Real.log B)).comp_continuousOn hlog)

private lemma logModulusDeficitPi_of_ne_zero {n : ℕ} {g : (Fin n → ℂ) → ℂ} {B : ℝ}
    {z : Fin n → ℂ} (hgz : g z ≠ 0) :
    logModulusDeficitPi g B z = ENNReal.ofReal (Real.log B - Real.log ‖g z‖) := by
  rw [logModulusDeficitPi_def, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hgz),
    ← EReal.coe_sub, EReal.real_coe_toENNReal]

private lemma ofReal_sub_le_logModulusDeficitPi {n : ℕ} {g : (Fin n → ℂ) → ℂ} {B C : ℝ}
    {z : Fin n → ℂ} (hgz : ‖g z‖ ≤ C) :
    ENNReal.ofReal (Real.log B - Real.log C) ≤ logModulusDeficitPi g B z := by
  by_cases h0 : g z = 0
  · simp [h0]
  · rw [logModulusDeficitPi_of_ne_zero h0]
    exact ENNReal.ofReal_le_ofReal
      (sub_le_sub_left (Real.log_le_log (norm_pos_iff.2 h0) hgz) _)

private lemma norm_le_of_ofReal_sub_le_logModulusDeficitPi {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    {B C : ℝ} {z : Fin n → ℂ} (hC : 0 < C) (hgzB : ‖g z‖ ≤ B)
    (hle : ENNReal.ofReal (Real.log B - Real.log C) ≤ logModulusDeficitPi g B z) :
    ‖g z‖ ≤ C := by
  by_cases h0 : g z = 0
  · simp [h0, hC.le]
  · rw [logModulusDeficitPi_of_ne_zero h0] at hle
    have hlog_gz : Real.log ‖g z‖ ≤ Real.log B := Real.log_le_log (norm_pos_iff.2 h0) hgzB
    have hsub : Real.log B - Real.log C ≤ Real.log B - Real.log ‖g z‖ :=
      (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hlog_gz)).1 hle
    have hlog_le : Real.log ‖g z‖ ≤ Real.log C := by linarith
    exact (Real.log_le_log_iff (norm_pos_iff.2 h0) hC).1 hlog_le

private lemma measurable_indicator_logModulusDeficitPi {n : ℕ} {U s : Set (Fin n → ℂ)}
    {g : (Fin n → ℂ) → ℂ} (B : ℝ) (hs : MeasurableSet s) (hsU : s ⊆ U)
    (hg : ContinuousOn g U) :
    Measurable (s.indicator (logModulusDeficitPi g B)) := by
  classical
  let g_ext : (Fin n → ℂ) → ℂ := s.indicator g
  have hg_ext_meas : Measurable g_ext :=
    (hg.mono hsU).measurable_piecewise continuous_zero.continuousOn hs
  have hF_eq : s.indicator (logModulusDeficitPi g B) =
      s.indicator (logModulusDeficitPi g_ext B) := by
    ext w
    by_cases hw : w ∈ s <;> simp [g_ext, hw]
  rw [hF_eq]
  refine Measurable.indicator ?_ hs
  exact EReal.continuous_toENNReal.measurable.comp
    ((continuous_const_sub_ereal (Real.log B)).measurable.comp
      (ENNReal.continuous_log.measurable.comp
        (ENNReal.continuous_ofReal.measurable.comp hg_ext_meas.norm)))

private lemma continuous_cons_left {n : ℕ} (y : Fin n → ℂ) :
    Continuous (fun ζ : ℂ ↦ (Fin.cons ζ y : Fin (n + 1) → ℂ)) := by
  refine continuous_pi fun i ↦ ?_
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; fun_prop
  | succ j => simp only [Fin.cons_succ]; fun_prop

private lemma continuous_cons_right {n : ℕ} (w₀ : ℂ) :
    Continuous (fun y : Fin n → ℂ ↦ (Fin.cons w₀ y : Fin (n + 1) → ℂ)) := by
  refine continuous_pi fun i ↦ ?_
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; fun_prop
  | succ j => simp only [Fin.cons_succ]; fun_prop

private lemma differentiable_cons_left {n : ℕ} (y : Fin n → ℂ) :
    Differentiable ℂ (fun ζ : ℂ ↦ (Fin.cons ζ y : Fin (n + 1) → ℂ)) := by
  refine differentiable_pi.2 fun i ↦ ?_
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; fun_prop
  | succ j => simp only [Fin.cons_succ]; fun_prop

private lemma differentiable_cons_right {n : ℕ} (w₀ : ℂ) :
    Differentiable ℂ (fun y : Fin n → ℂ ↦ (Fin.cons w₀ y : Fin (n + 1) → ℂ)) := by
  refine differentiable_pi.2 fun i ↦ ?_
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; fun_prop
  | succ j => simp only [Fin.cons_succ]; fun_prop

/-- **Polydisc area-average submean inequality for the logarithmic modulus deficit.** If
`g : (Fin n → ℂ) → ℂ` is holomorphic on an open set `U` containing `closedBall z R` (`0 < R`) and
satisfies `‖g w‖ ≤ B` on `ball z R`, then the `n`-complex-dimensional Lebesgue integral of
`logModulusDeficitPi g B` over the polydisc `ball z R` is at most `(π R²) ^ n` times its value at
the center `z`. -/
theorem lintegral_ball_pi_logModulusDeficitPi_le {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    {z : Fin n → ℂ} {R B : ℝ} (hR : 0 < R) (hsub : closedBall z R ⊆ U)
    (hbdd : ∀ w ∈ ball z R, ‖g w‖ ≤ B) :
    (∫⁻ w in ball z R, logModulusDeficitPi g B w) ≤
      ENNReal.ofReal ((Real.pi * R ^ 2) ^ n) * logModulusDeficitPi g B z := by
  induction n with
  | zero =>
    have hcongr : (∫⁻ w in ball z R, logModulusDeficitPi g B w) =
        ∫⁻ _ in ball z R, logModulusDeficitPi g B z :=
      setLIntegral_congr_fun measurableSet_ball fun w _ ↦
        congrArg (logModulusDeficitPi g B) (Subsingleton.elim w z)
    rw [hcongr, setLIntegral_const, volume_pi_ball z hR, Fintype.prod_empty, pow_zero,
      ENNReal.ofReal_one, one_mul, mul_one]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
    have he : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0).symm
    have he_symm : ∀ p : ℂ × (Fin n → ℂ), e.symm p = Fin.cons p.1 p.2 := fun p ↦ by
      simp [e]
    have hpre : e.symm ⁻¹' ball z R = ball (z 0) R ×ˢ ball (Fin.tail z) R := by
      ext ⟨w₀, w'⟩
      simp only [mem_preimage, he_symm, mem_prod, ball_pi _ hR, mem_univ_pi,
        Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      rfl
    have he_cont : Continuous (e.symm : ℂ × (Fin n → ℂ) → Fin (n + 1) → ℂ) := by
      simp_rw [funext he_symm]
      refine continuous_pi fun i ↦ ?_
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; fun_prop
      | succ j => simp only [Fin.cons_succ]; fun_prop
    have hcont_prod : ContinuousOn (fun p : ℂ × (Fin n → ℂ) ↦ logModulusDeficitPi g B (e.symm p))
        (ball (z 0) R ×ˢ ball (Fin.tail z) R) := by
      refine (continuousOn_logModulusDeficitPi hg.continuousOn B).comp he_cont.continuousOn
        fun p hp ↦ ?_
      have hp_ball : e.symm p ∈ ball z R := by simpa only [← hpre, mem_preimage] using hp
      exact hsub (ball_subset_closedBall hp_ball)
    have hae : AEMeasurable (fun p : ℂ × (Fin n → ℂ) ↦ logModulusDeficitPi g B (e.symm p))
        ((volume.prod volume).restrict (ball (z 0) R ×ˢ ball (Fin.tail z) R)) :=
      hcont_prod.aemeasurable (measurableSet_ball.prod measurableSet_ball)
    have hcons_cl : ∀ {w₀ : ℂ} {y : Fin n → ℂ},
        w₀ ∈ closedBall (z 0) R → y ∈ closedBall (Fin.tail z) R →
          Fin.cons w₀ y ∈ closedBall z R := by
      intro w₀ y hw₀ hy
      rw [closedBall_pi _ hR.le, mem_univ_pi] at hy
      rw [closedBall_pi _ hR.le, mem_univ_pi, Fin.forall_fin_succ]
      exact ⟨hw₀, hy⟩
    have hcons_ball : ∀ {w₀ : ℂ} {y : Fin n → ℂ},
        w₀ ∈ ball (z 0) R → y ∈ ball (Fin.tail z) R → Fin.cons w₀ y ∈ ball z R := by
      intro w₀ y hw₀ hy
      rw [ball_pi _ hR, mem_univ_pi] at hy
      rw [ball_pi _ hR, mem_univ_pi, Fin.forall_fin_succ]
      exact ⟨hw₀, hy⟩
    have hinner : ∀ w₀ ∈ ball (z 0) R,
        (∫⁻ w' in ball (Fin.tail z) R, logModulusDeficitPi g B (e.symm (w₀, w'))) ≤
          ENNReal.ofReal ((Real.pi * R ^ 2) ^ n) *
            logModulusDeficit (fun ζ ↦ g (Fin.cons ζ (Fin.tail z))) B w₀ := by
      intro w₀ hw₀
      let U' : Set (Fin n → ℂ) := {y | Fin.cons w₀ y ∈ U}
      have hU' : IsOpen U' := hU.preimage (continuous_cons_right w₀)
      have hg' : DifferentiableOn ℂ (fun y ↦ g (Fin.cons w₀ y)) U' :=
        hg.comp (differentiable_cons_right w₀).differentiableOn fun _ hy ↦ hy
      have hsub' : closedBall (Fin.tail z) R ⊆ U' := fun y hy ↦
        hsub (hcons_cl (ball_subset_closedBall hw₀) hy)
      have hbdd' : ∀ y ∈ ball (Fin.tail z) R, ‖g (Fin.cons w₀ y)‖ ≤ B := fun y hy ↦
        hbdd _ (hcons_ball hw₀ hy)
      have hcongr : (∫⁻ w' in ball (Fin.tail z) R, logModulusDeficitPi g B (e.symm (w₀, w'))) =
          ∫⁻ w' in ball (Fin.tail z) R, logModulusDeficitPi (fun y ↦ g (Fin.cons w₀ y)) B w' :=
        setLIntegral_congr_fun measurableSet_ball fun w' _ ↦ by
          rw [he_symm, logModulusDeficitPi_cons]
      rw [hcongr]
      refine (ih hU' hg' hsub' hbdd').trans_eq ?_
      rw [logModulusDeficitPi_cons, logModulusDeficitPi_slice]
    let U₀ : Set ℂ := {ζ | Fin.cons ζ (Fin.tail z) ∈ U}
    have hU₀ : IsOpen U₀ := hU.preimage (continuous_cons_left (Fin.tail z))
    have hg₀ : DifferentiableOn ℂ (fun ζ ↦ g (Fin.cons ζ (Fin.tail z))) U₀ :=
      hg.comp (differentiable_cons_left (Fin.tail z)).differentiableOn fun _ hζ ↦ hζ
    have hsub₀ : closedBall (z 0) R ⊆ U₀ := fun ζ hζ ↦
      hsub (hcons_cl hζ (mem_closedBall_self hR.le))
    have hbdd₀ : ∀ ζ ∈ ball (z 0) R, ‖g (Fin.cons ζ (Fin.tail z))‖ ≤ B := fun ζ hζ ↦
      hbdd _ (hcons_ball hζ (mem_ball_self hR))
    have houter := lintegral_ball_logModulusDeficit_le hU₀ hg₀ hR hsub₀ hbdd₀
    calc (∫⁻ w in ball z R, logModulusDeficitPi g B w)
        = ∫⁻ p in ball (z 0) R ×ˢ ball (Fin.tail z) R,
            logModulusDeficitPi g B (e.symm p) ∂volume.prod volume := by
          rw [← he.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding
            (logModulusDeficitPi g B) (ball z R), hpre]
      _ = ∫⁻ w₀ in ball (z 0) R,
            ∫⁻ w' in ball (Fin.tail z) R, logModulusDeficitPi g B (e.symm (w₀, w')) :=
          setLIntegral_prod _ hae
      _ ≤ ∫⁻ w₀ in ball (z 0) R, ENNReal.ofReal ((Real.pi * R ^ 2) ^ n) *
            logModulusDeficit (fun ζ ↦ g (Fin.cons ζ (Fin.tail z))) B w₀ :=
          setLIntegral_mono' measurableSet_ball hinner
      _ = ENNReal.ofReal ((Real.pi * R ^ 2) ^ n) *
            ∫⁻ w₀ in ball (z 0) R,
              logModulusDeficit (fun ζ ↦ g (Fin.cons ζ (Fin.tail z))) B w₀ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((Real.pi * R ^ 2) ^ n) *
            (ENNReal.ofReal (Real.pi * R ^ 2) *
              logModulusDeficit (fun ζ ↦ g (Fin.cons ζ (Fin.tail z))) B (z 0)) :=
          mul_le_mul_right houter _
      _ = ENNReal.ofReal ((Real.pi * R ^ 2) ^ (n + 1)) * logModulusDeficitPi g B z := by
          rw [← logModulusDeficitPi_slice, Fin.cons_self_tail, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← pow_succ]

end PolydiscDeficit

/-! ### Multivariable Hartogs's lemma on `Fin n → ℂ` and `EuclideanSpace ℂ (Fin n)` -/

section MultivariableHartogs

private lemma exists_delta_for_hartogs_pi (n : ℕ) {R A B : ℝ} (hR : 0 < R) (hAB : A < B) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ < R ∧ A < ((R - 2 * δ) / (R - δ)) ^ (2 * n) * B := by
  by_cases hB : B ≤ 0
  · refine ⟨R / 4, by positivity, by linarith, ?_⟩
    have hq : (R - 2 * (R / 4)) / (R - R / 4) = (2 : ℝ) / 3 := by
      field_simp [hR.ne']
      ring
    rw [hq]
    have hpow_le : ((2 : ℝ) / 3) ^ (2 * n) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    nlinarith
  · push Not at hB
    have htend : Tendsto (fun δ : ℝ ↦ ((R - 2 * δ) / (R - δ)) ^ (2 * n) * B)
        (𝓝[>] 0) (𝓝 B) := by
      have hcont : ContinuousAt (fun δ : ℝ ↦ ((R - 2 * δ) / (R - δ)) ^ (2 * n) * B) 0 := by
        have hne : R - (0 : ℝ) ≠ 0 := by simpa using hR.ne'
        fun_prop (disch := assumption)
      have hval : ((R - 2 * (0 : ℝ)) / (R - 0)) ^ (2 * n) * B = B := by
        rw [mul_zero, sub_zero, div_self hR.ne', one_pow, one_mul]
      have ht := (hcont.continuousWithinAt (s := Ioi 0)).tendsto
      rwa [hval] at ht
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        0 < δ ∧ 2 * δ < R ∧ A < ((R - 2 * δ) / (R - δ)) ^ (2 * n) * B := by
      have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (0 : ℝ) < δ := self_mem_nhdsWithin
      have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 2 * δ < R := by
        have hc : ContinuousAt (fun δ : ℝ ↦ 2 * δ) 0 := by fun_prop
        exact hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by simpa using hR))
      exact h1.and (h2.and (htend.eventually (lt_mem_nhds hAB)))
    exact hev.exists

private lemma norm_le_of_threshold_lt_scaled_deficit_pi {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    {M c A : ℝ} {m : ℕ} {z : Fin n → ℂ} (hm_pos : 0 < m) (hc : 0 < c) (hA : 0 < A)
    (hgz : ‖g z‖ ≤ M ^ m)
    (hlt : ENNReal.ofReal (A * (Real.log M - Real.log c)) <
      ENNReal.ofReal A * (ENNReal.ofReal (m : ℝ)⁻¹ * logModulusDeficitPi g (M ^ m) z)) :
    ‖g z‖ ≤ c ^ m := by
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos
  rw [ENNReal.ofReal_mul hA.le] at hlt
  have hlt_def : ENNReal.ofReal (Real.log M - Real.log c) <
      ENNReal.ofReal (m : ℝ)⁻¹ * logModulusDeficitPi g (M ^ m) z :=
    (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hA).ne' ENNReal.ofReal_ne_top).1 hlt
  have hdef_m : ENNReal.ofReal (Real.log (M ^ m) - Real.log (c ^ m)) ≤
      logModulusDeficitPi g (M ^ m) z := by
    have hmul := mul_le_mul_right hlt_def.le (ENNReal.ofReal (m : ℝ))
    have hrhs : ENNReal.ofReal (m : ℝ) *
        (ENNReal.ofReal (m : ℝ)⁻¹ * logModulusDeficitPi g (M ^ m) z) =
        logModulusDeficitPi g (M ^ m) z := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hm_real_pos.le,
        mul_inv_cancel₀ hm_real_pos.ne', ENNReal.ofReal_one, one_mul]
    have hlhs : ENNReal.ofReal (m : ℝ) * ENNReal.ofReal (Real.log M - Real.log c) =
        ENNReal.ofReal (Real.log (M ^ m) - Real.log (c ^ m)) := by
      rw [← ENNReal.ofReal_mul hm_real_pos.le, Real.log_pow, Real.log_pow]; ring_nf
    exact hlhs ▸ hrhs ▸ hmul
  exact norm_le_of_ofReal_sub_le_logModulusDeficitPi (pow_pos hc m) hgz hdef_m

private lemma local_eventually_forall_norm_le_ball_pi {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {f : ℕ → (Fin n → ℂ) → ℂ} (hf : ∀ k, DifferentiableOn ℂ (f k) U)
    {m : ℕ → ℕ} (hm_pos : ∀ k, 1 ≤ m k) (hm_top : Tendsto m atTop atTop)
    {M r : ℝ} (hM : 0 < M) (hr : 0 ≤ r)
    (hbdd : ∀ᶠ k in atTop, ∀ z ∈ U, ‖f k z‖ ≤ M ^ (m k))
    (hpt : ∀ z ∈ U, ∀ η > 0, ∀ᶠ k in atTop, ‖f k z‖ ≤ (r + η) ^ (m k))
    {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ball z₀ δ ⊆ U ∧ ∀ᶠ k in atTop, ∀ z ∈ ball z₀ δ, ‖f k z‖ ≤ (r + ε) ^ (m k) := by
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
  by_cases hMr : M ≤ r + ε
  · refine ⟨R, hR, ball_subset_closedBall.trans hRU, ?_⟩
    filter_upwards [hbdd] with k hk z hz
    exact (hk z (ball_subset_closedBall.trans hRU hz)).trans
      (pow_le_pow_left₀ hM.le hMr (m k))
  push Not at hMr
  have hrε4_pos : 0 < r + ε / 4 := by linarith
  have hlog_strict : Real.log M - Real.log (r + ε / 2) < Real.log M - Real.log (r + ε / 4) := by
    linarith [Real.log_lt_log hrε4_pos (by linarith : r + ε / 4 < r + ε / 2)]
  obtain ⟨δ, hδ_pos, h2δR, hδ_ineq⟩ := exists_delta_for_hartogs_pi n hR hlog_strict
  have hδU : ball z₀ δ ⊆ U :=
    (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hRU)
  refine ⟨δ, hδ_pos, hδU, ?_⟩
  let B_in : Set (Fin n → ℂ) := ball z₀ (R - 2 * δ)
  have hR2δ_pos : 0 < R - 2 * δ := by linarith
  have hRδ_pos : 0 < R - δ := by linarith
  have hB_in_U : B_in ⊆ U :=
    (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hRU)
  let u : ℕ → (Fin n → ℂ) → ℝ≥0∞ := fun k w ↦
    B_in.indicator (fun w ↦
      ENNReal.ofReal (m k : ℝ)⁻¹ * logModulusDeficitPi (f k) (M ^ m k) w) w
  have hu_meas : ∀ k, Measurable (u k) := fun k ↦ by
    have heq : u k = fun w ↦
        ENNReal.ofReal (m k : ℝ)⁻¹ * B_in.indicator (logModulusDeficitPi (f k) (M ^ m k)) w := by
      ext w; by_cases hw : w ∈ B_in <;> simp [u, hw]
    rw [heq]
    exact measurable_const.mul
      (measurable_indicator_logModulusDeficitPi (M ^ m k) measurableSet_ball hB_in_U
        (hf k).continuousOn)
  have hliminf_pt : ∀ w, B_in.indicator
      (fun _ ↦ ENNReal.ofReal (Real.log M - Real.log (r + ε / 4))) w ≤
      liminf (fun k ↦ u k w) atTop := by
    intro w
    by_cases hw : w ∈ B_in
    · rw [indicator_of_mem hw]
      refine le_liminf_of_le (f := atTop) (u := fun k ↦ u k w) (h := ?_)
      filter_upwards [hm_top.eventually_gt_atTop 0, hpt w (hB_in_U hw) (ε / 4) (by positivity)]
        with k hk_pos hfk
      simp only [u, indicator_of_mem hw]
      have hmul := mul_le_mul_right (ofReal_sub_le_logModulusDeficitPi (B := M ^ m k) hfk)
        (ENNReal.ofReal (m k : ℝ)⁻¹)
      have hm_real_pos : (0 : ℝ) < m k := Nat.cast_pos.2 hk_pos
      have hlhs : ENNReal.ofReal (m k : ℝ)⁻¹ *
          ENNReal.ofReal (Real.log (M ^ m k) - Real.log ((r + ε / 4) ^ m k)) =
          ENNReal.ofReal (Real.log M - Real.log (r + ε / 4)) := by
        rw [Real.log_pow, Real.log_pow, ← ENNReal.ofReal_mul (inv_nonneg.2 hm_real_pos.le)]
        congr 1; field_simp [hm_real_pos.ne']
      exact hlhs ▸ hmul
    · simp [hw]
  have hvol_Bin : volume B_in = ENNReal.ofReal ((Real.pi * (R - 2 * δ) ^ 2) ^ n) := by
    dsimp only [B_in]
    rw [volume_pi_ball z₀ hR2δ_pos]
    simp only [Complex.volume_ball, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_pow hR2δ_pos.le, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal, mul_comm]
  have hfatou : ENNReal.ofReal ((Real.pi * (R - 2 * δ) ^ 2) ^ n) *
      ENNReal.ofReal (Real.log M - Real.log (r + ε / 4)) ≤
      liminf (fun k ↦ ∫⁻ w, u k w) atTop := by
    calc ENNReal.ofReal ((Real.pi * (R - 2 * δ) ^ 2) ^ n) *
            ENNReal.ofReal (Real.log M - Real.log (r + ε / 4))
        = ENNReal.ofReal (Real.log M - Real.log (r + ε / 4)) * volume B_in := by
          rw [hvol_Bin, mul_comm]
      _ = ∫⁻ w, B_in.indicator
            (fun _ ↦ ENNReal.ofReal (Real.log M - Real.log (r + ε / 4))) w :=
          (lintegral_indicator_const measurableSet_ball _).symm
      _ ≤ ∫⁻ w, liminf (fun k ↦ u k w) atTop := lintegral_mono hliminf_pt
      _ ≤ liminf (fun k ↦ ∫⁻ w, u k w) atTop := lintegral_liminf_le hu_meas
  let threshold : ℝ := (Real.pi * (R - δ) ^ 2) ^ n * (Real.log M - Real.log (r + ε / 2))
  have hthresh_lt : ENNReal.ofReal threshold <
      ENNReal.ofReal ((Real.pi * (R - 2 * δ) ^ 2) ^ n) *
        ENNReal.ofReal (Real.log M - Real.log (r + ε / 4)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ?_).2 ?_
    · refine mul_nonneg (by positivity) ?_
      linarith [Real.log_lt_log (by linarith : 0 < r + ε / 2) (by linarith : r + ε / 2 < M)]
    · dsimp only [threshold]
      have hpow_rel : (Real.pi * (R - 2 * δ) ^ 2) ^ n =
          (Real.pi * (R - δ) ^ 2) ^ n * ((R - 2 * δ) / (R - δ)) ^ (2 * n) := by
        rw [pow_mul, ← mul_pow]
        congr 1
        field_simp [hRδ_pos.ne']
      rw [hpow_rel, mul_assoc]
      exact mul_lt_mul_of_pos_left hδ_ineq (by positivity)
  have hev_int : ∀ᶠ k in atTop, ENNReal.ofReal threshold < ∫⁻ w, u k w :=
    eventually_lt_of_lt_liminf (hthresh_lt.trans_le hfatou)
  filter_upwards [hbdd, hev_int] with k hk_bdd hk_int z hz
  have hz_in : B_in ⊆ ball z (R - δ) := by
    intro w hw
    rw [mem_ball] at hw hz ⊢
    calc dist w z ≤ dist w z₀ + dist z₀ z := dist_triangle w z₀ z
      _ = dist w z₀ + dist z z₀ := by rw [dist_comm z₀ z]
      _ < (R - 2 * δ) + δ := add_lt_add hw hz
      _ = R - δ := by ring
  have hz_cl : closedBall z (R - δ) ⊆ U :=
    (closedBall_subset_closedBall' (by linarith [mem_ball.1 hz])).trans hRU
  have harea := lintegral_ball_pi_logModulusDeficitPi_le hU (hf k) hRδ_pos hz_cl
    fun w hw ↦ hk_bdd w (hz_cl (ball_subset_closedBall hw))
  have hu_le : ∫⁻ w, u k w ≤
      ENNReal.ofReal ((Real.pi * (R - δ) ^ 2) ^ n) *
        (ENNReal.ofReal (m k : ℝ)⁻¹ * logModulusDeficitPi (f k) (M ^ m k) z) := by
    calc ∫⁻ w, u k w
        = ∫⁻ w in B_in,
            ENNReal.ofReal (m k : ℝ)⁻¹ * logModulusDeficitPi (f k) (M ^ m k) w :=
          lintegral_indicator measurableSet_ball _
      _ = ENNReal.ofReal (m k : ℝ)⁻¹ * ∫⁻ w in B_in, logModulusDeficitPi (f k) (M ^ m k) w :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (m k : ℝ)⁻¹ *
            ∫⁻ w in ball z (R - δ), logModulusDeficitPi (f k) (M ^ m k) w :=
          mul_le_mul_right (lintegral_mono_set hz_in) _
      _ ≤ ENNReal.ofReal (m k : ℝ)⁻¹ *
            (ENNReal.ofReal ((Real.pi * (R - δ) ^ 2) ^ n) *
              logModulusDeficitPi (f k) (M ^ m k) z) :=
          mul_le_mul_right harea _
      _ = ENNReal.ofReal ((Real.pi * (R - δ) ^ 2) ^ n) *
            (ENNReal.ofReal (m k : ℝ)⁻¹ * logModulusDeficitPi (f k) (M ^ m k) z) := by ring
  have hnorm_half : ‖f k z‖ ≤ (r + ε / 2) ^ m k :=
    norm_le_of_threshold_lt_scaled_deficit_pi (hm_pos k) (by linarith) (by positivity)
      (hk_bdd z (hδU hz)) (hk_int.trans_le hu_le)
  exact hnorm_half.trans (pow_le_pow_left₀ (by linarith) (by linarith) (m k))

/-- **Multivariable Hartogs's lemma on `Fin n → ℂ`.** Let `U ⊆ Fin n → ℂ` be open, `K ⊆ U` be
compact, `f : ℕ → (Fin n → ℂ) → ℂ` be a sequence of functions holomorphic on `U`, and `m : ℕ → ℕ`
be a sequence of exponents satisfying `1 ≤ m k` and `m k → ∞`. Suppose there exist `M > 0` and
`r ≥ 0` such that eventually `‖f k z‖ ≤ M ^ (m k)` for all `z ∈ U`, while for each individual
`z ∈ U` and every `η > 0`, eventually `‖f k z‖ ≤ (r + η) ^ (m k)`. Then for every `ε > 0`,
eventually `‖f k z‖ ≤ (r + ε) ^ (m k)` uniformly for all `z ∈ K`. -/
theorem eventually_forall_norm_le_of_limsup_norm_le_pi {n : ℕ} {U K : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {f : ℕ → (Fin n → ℂ) → ℂ}
    (hf : ∀ k, DifferentiableOn ℂ (f k) U) {m : ℕ → ℕ} (hm_pos : ∀ k, 1 ≤ m k)
    (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop) {M r : ℝ} (hM : 0 < M) (hr : 0 ≤ r)
    (hbdd : ∀ᶠ k in Filter.atTop, ∀ z ∈ U, ‖f k z‖ ≤ M ^ (m k))
    (hpt : ∀ z ∈ U, ∀ η > 0, ∀ᶠ k in Filter.atTop, ‖f k z‖ ≤ (r + η) ^ (m k))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop, ∀ z ∈ K, ‖f k z‖ ≤ (r + ε) ^ (m k) := by
  have hloc : ∀ z ∈ K, ∃ δ > 0, ball z δ ⊆ U ∧
      ∀ᶠ k in atTop, ∀ w ∈ ball z δ, ‖f k w‖ ≤ (r + ε) ^ (m k) :=
    fun z hz ↦ local_eventually_forall_norm_le_ball_pi hU hf hm_pos hm_top hM hr hbdd hpt
      (hKU hz) hε
  choose! δ hδ_pos _ hδ_ev using hloc
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun z ↦ ball z (δ z))
    fun z hz ↦ ball_mem_nhds z (hδ_pos z hz)
  have hall : ∀ᶠ k in atTop, ∀ z ∈ t, ∀ w ∈ ball z (δ z), ‖f k w‖ ≤ (r + ε) ^ (m k) :=
    (eventually_all_finset t).2 fun z hz ↦ hδ_ev z (htK z hz)
  filter_upwards [hall] with k hk w hw
  obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.1 (hcover hw)
  exact hk z hzt w hwz

/-- **Multivariable Hartogs's lemma on `EuclideanSpace ℂ (Fin n)`.** Obtained from
`eventually_forall_norm_le_of_limsup_norm_le_pi` by transporting along
`EuclideanSpace.equiv (Fin n) ℂ`. -/
theorem eventually_forall_norm_le_of_limsup_norm_le_euclidean
    {n : ℕ} {U K : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {f : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : ∀ k, DifferentiableOn ℂ (f k) U) {m : ℕ → ℕ} (hm_pos : ∀ k, 1 ≤ m k)
    (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop) {M r : ℝ} (hM : 0 < M) (hr : 0 ≤ r)
    (hbdd : ∀ᶠ k in Filter.atTop, ∀ z ∈ U, ‖f k z‖ ≤ M ^ (m k))
    (hpt : ∀ z ∈ U, ∀ η > 0, ∀ᶠ k in Filter.atTop, ‖f k z‖ ≤ (r + η) ^ (m k))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop, ∀ z ∈ K, ‖f k z‖ ≤ (r + ε) ^ (m k) := by
  let e := EuclideanSpace.equiv (Fin n) ℂ
  let U' : Set (Fin n → ℂ) := e.symm ⁻¹' U
  let K' : Set (Fin n → ℂ) := e '' K
  have hU' : IsOpen U' := hU.preimage e.symm.continuous
  have hK' : IsCompact K' := hK.image e.continuous
  have hK'U' : K' ⊆ U' := by
    rintro w ⟨z, hz, rfl⟩
    change e.symm (e z) ∈ U
    simpa [e.symm_apply_apply] using hKU hz
  let g : ℕ → (Fin n → ℂ) → ℂ := fun k w ↦ f k (e.symm w)
  have hg : ∀ k, DifferentiableOn ℂ (g k) U' := fun k ↦
    (hf k).comp e.symm.differentiable.differentiableOn fun _ hw ↦ hw
  have hg_bdd : ∀ᶠ k in atTop, ∀ w ∈ U', ‖g k w‖ ≤ M ^ (m k) :=
    hbdd.mono fun k hk w hw ↦ hk (e.symm w) hw
  have hg_pt : ∀ w ∈ U', ∀ η > 0, ∀ᶠ k in atTop, ‖g k w‖ ≤ (r + η) ^ (m k) :=
    fun w hw η hη ↦ hpt (e.symm w) hw η hη
  have hev := eventually_forall_norm_le_of_limsup_norm_le_pi hU' hK' hK'U' hg hm_pos hm_top
    hM hr hg_bdd hg_pt hε
  filter_upwards [hev] with k hk z hz
  simpa [g, e.symm_apply_apply] using hk (e z) (mem_image_of_mem e hz)

end MultivariableHartogs

end Papers.arxiv_2601_20603
