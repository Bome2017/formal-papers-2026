module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Lee, Daniel Appelö, "Filon Methods
   for Highly Oscillatory Controlled Quantum Systems", arXiv:2607.13580 (v2),
   https://arxiv.org/abs/2607.13580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.HermiteFilon

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.Polynomial

/-!
# Scalar Two-Point Hermite–Filon Quadrature

Formalization of Section 3.1 (`\label{sec:scalar-filon-quadrature}`) of Lee and Appelö,
*Filon Methods for Highly Oscillatory Controlled Quantum Systems* (`arXiv:2607.13580v2`):

1. **Quadrature constants, frequency-step scale, and interval supremum norm**:
   `Papers.arxiv_2607_13580.filonConstant`, `Papers.arxiv_2607_13580.filonScaleMin`, and
   `Papers.arxiv_2607_13580.intervalSupNorm`.
2. **Two-point Hermite cardinal interpolation and quadrature equivalence**:
   endpoint derivative conditions
   `Papers.arxiv_2607_13580.scalarFilon_cardinal_endpoint_deriv`,
   `Papers.arxiv_2607_13580.scalarFilon_hermite_endpoint_deriv`, and integral representation
   `Papers.arxiv_2607_13580.scalarFilon_eq_oscExpIntegral_hermite`.
3. **Combined timestep and frequency error bounds and polynomial exactness**:
   `Papers.arxiv_2607_13580.scalarFilon_accuracy`,
   `Papers.arxiv_2607_13580.scalarFilon_accuracy_of_ne_zero`,
   `Papers.arxiv_2607_13580.scalarFilon_accuracy_bound`,
   `Papers.arxiv_2607_13580.scalarFilon_poly_exact`, and
   `Papers.arxiv_2607_13580.scalarFilon_poly_exact_on`.

## Main declarations

* `Papers.arxiv_2607_13580.filonConstant`, `Papers.arxiv_2607_13580.filonScaleMin`,
  `Papers.arxiv_2607_13580.intervalSupNorm`: asymptotic error constant
  $C_s = 1 + 2/(s+1)!$, guarded scale factor $\min(\Delta t^{s+2}, |\omega|^{-s-2})$, and
  compact-interval supremum norm $\|g\|_{L^\infty([a,b])}$.
* `Papers.arxiv_2607_13580.scalarFilon_cardinal_endpoint_deriv`,
  `Papers.arxiv_2607_13580.scalarFilon_hermite_endpoint_deriv`: Kronecker-delta endpoint
  conditions for Hermite cardinal polynomials and complex two-point Hermite interpolants on
  `[t₀, t₁]`.
* `Papers.arxiv_2607_13580.scalarFilon_eq_oscExpIntegral_hermite`: equivalence between rescaled
  Filon quadrature and the oscillatory integral of the two-point Hermite interpolant.
* `Papers.arxiv_2607_13580.scalarFilon_accuracy`,
  `Papers.arxiv_2607_13580.scalarFilon_accuracy_of_ne_zero`,
  `Papers.arxiv_2607_13580.scalarFilon_accuracy_bound`: combined $\Delta t$ and $|\omega|^{-1}$
  error bounds for $C^{2s+2}[t_0, t_1]$ envelopes.
* `Papers.arxiv_2607_13580.scalarFilon_poly_exact`,
  `Papers.arxiv_2607_13580.scalarFilon_poly_exact_on`: exactness of order-`s` Filon quadrature
  on complex polynomials of degree at most `2 * s + 1`.

## Source correspondence

* `main.tex` (`arXiv:2607.13580v2`, `\label{sec:scalar-filon-quadrature}`, lines 221–315):
  - `\eqref{eq:hermite-polynomial}`: `scalarFilon_cardinal_endpoint_deriv`,
    `scalarFilon_hermite_endpoint_deriv`.
  - `\eqref{eq:scalar-filon-quadrature}`: `scalarFilon_eq_oscExpIntegral_hermite`.
  - `\label{thm:scalar-filon-accuracy}` (`\eqref{eq:scalar-filon-convergence}`): `filonConstant`,
    `filonScaleMin`, `intervalSupNorm`, `scalarFilon_accuracy`,
    `scalarFilon_accuracy_of_ne_zero`, `scalarFilon_accuracy_bound`.
    At $\omega = 0$, the quantity $\min(\Delta t^{s+2}, |\omega|^{-s-2})$ is interpreted via its
    $\omega \to 0$ limit $\Delta t^{s+2}$, recorded explicitly in
    `Papers.arxiv_2607_13580.filonScaleMin`.
  - Polynomial exactness (`line 314`): `scalarFilon_poly_exact`, `scalarFilon_poly_exact_on`.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2607_13580

private lemma real_poly_contDiff (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval x) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using p.contDiff_aeval (𝕜 := ℝ) n

/-- Dimensionless Filon quadrature error constant $C_s = 1 + \frac{2}{(s+1)!}$. -/
noncomputable def filonConstant (s : ℕ) : ℝ :=
  1 + 2 / ((s + 1).factorial : ℝ)

theorem filonConstant_def (s : ℕ) :
    filonConstant s = 1 + 2 / ((s + 1).factorial : ℝ) :=
  rfl

theorem one_le_filonConstant (s : ℕ) : 1 ≤ filonConstant s := by
  rw [filonConstant_def]
  have hnonneg : (0 : ℝ) ≤ 2 / ((s + 1).factorial : ℝ) := by positivity
  linarith

theorem filonConstant_pos (s : ℕ) : 0 < filonConstant s :=
  lt_of_lt_of_le zero_lt_one (one_le_filonConstant s)

theorem filonConstant_nonneg (s : ℕ) : 0 ≤ filonConstant s :=
  (filonConstant_pos s).le

/-- Guarded Filon scale factor $\min(\Delta t^{s+2}, |\omega|^{-s-2})$ returning
$\Delta t^{s+2}$ when $\omega = 0$ (avoiding Lean's totalized `|0|⁻¹ = 0`). -/
noncomputable def filonScaleMin (Δt : ℝ) (s : ℕ) (ω : ℝ) : ℝ :=
  if ω = 0 then Δt ^ (s + 2) else min (Δt ^ (s + 2)) (|ω|⁻¹ ^ (s + 2))

theorem filonScaleMin_def (Δt : ℝ) (s : ℕ) (ω : ℝ) :
    filonScaleMin Δt s ω =
      if ω = 0 then Δt ^ (s + 2) else min (Δt ^ (s + 2)) (|ω|⁻¹ ^ (s + 2)) :=
  rfl

@[simp]
theorem filonScaleMin_zero (Δt : ℝ) (s : ℕ) :
    filonScaleMin Δt s 0 = Δt ^ (s + 2) := by
  simp [filonScaleMin_def]

@[simp]
theorem filonScaleMin_of_ne_zero (Δt : ℝ) (s : ℕ) {ω : ℝ} (hω : ω ≠ 0) :
    filonScaleMin Δt s ω = min (Δt ^ (s + 2)) (|ω|⁻¹ ^ (s + 2)) := by
  simp [filonScaleMin_def, hω]

theorem filonScaleMin_le_left (Δt : ℝ) (s : ℕ) (ω : ℝ) :
    filonScaleMin Δt s ω ≤ Δt ^ (s + 2) := by
  by_cases hω : ω = 0
  · simp [hω]
  · simp [hω]

theorem filonScaleMin_le_right (Δt : ℝ) (s : ℕ) {ω : ℝ} (hω : ω ≠ 0) :
    filonScaleMin Δt s ω ≤ |ω|⁻¹ ^ (s + 2) := by
  simp [hω]

theorem filonScaleMin_nonneg {Δt : ℝ} (hΔt : 0 ≤ Δt) (s : ℕ) (ω : ℝ) :
    0 ≤ filonScaleMin Δt s ω := by
  by_cases hω : ω = 0
  · subst hω; rw [filonScaleMin_zero]; positivity
  · rw [filonScaleMin_of_ne_zero Δt s hω]; positivity

theorem filonScaleMin_mono_freq (Δt : ℝ) (s : ℕ) {ω₁ ω₂ : ℝ} (hω : |ω₁| ≤ |ω₂|) :
    filonScaleMin Δt s ω₂ ≤ filonScaleMin Δt s ω₁ := by
  by_cases h1 : ω₁ = 0
  · rw [h1, filonScaleMin_zero]
    exact filonScaleMin_le_left Δt s ω₂
  · have h1_pos : 0 < |ω₁| := abs_pos.mpr h1
    have h2_pos : 0 < |ω₂| := lt_of_lt_of_le h1_pos hω
    have h2 : ω₂ ≠ 0 := abs_pos.mp h2_pos
    rw [filonScaleMin_of_ne_zero Δt s h1, filonScaleMin_of_ne_zero Δt s h2]
    refine min_le_min_left _ (pow_le_pow_left₀ (by positivity) ?_ (s + 2))
    exact inv_anti₀ h1_pos hω

theorem filonScaleMin_eq_ennreal_toReal {Δt : ℝ} (hΔt : 0 ≤ Δt) (s : ℕ) (ω : ℝ) :
    filonScaleMin Δt s ω =
      (min (ENNReal.ofReal Δt ^ (s + 2)) ((ENNReal.ofReal |ω|)⁻¹ ^ (s + 2))).toReal := by
  by_cases hω : ω = 0
  · subst hω
    have htop : (ENNReal.ofReal |(0 : ℝ)|)⁻¹ ^ (s + 2) = ⊤ := by
      simp [abs_zero, ENNReal.ofReal_zero, ENNReal.inv_zero,
        ENNReal.top_pow (Nat.succ_ne_zero (s + 1))]
    rw [filonScaleMin_zero, htop, min_top_right, ← ENNReal.ofReal_pow hΔt,
      ENNReal.toReal_ofReal (by positivity)]
  · have hω_pos : 0 < |ω| := abs_pos.mpr hω
    rw [filonScaleMin_of_ne_zero Δt s hω, ← ENNReal.ofReal_inv_of_pos hω_pos,
      ← ENNReal.ofReal_pow hΔt, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_min, ENNReal.toReal_ofReal]
    positivity

/-- Supremum norm $\|g\|_{L^\infty([a, b])} = \sup_{t \in [a, b]} \|g(t)\|$ on `[a, b]`. -/
noncomputable def intervalSupNorm (a b : ℝ) (g : ℝ → ℂ) : ℝ :=
  sSup ((fun t ↦ ‖g t‖) '' Set.Icc a b)

theorem intervalSupNorm_def (a b : ℝ) (g : ℝ → ℂ) :
    intervalSupNorm a b g = sSup ((fun t ↦ ‖g t‖) '' Set.Icc a b) :=
  rfl

theorem intervalSupNorm_nonneg (a b : ℝ) (g : ℝ → ℂ) :
    0 ≤ intervalSupNorm a b g := by
  rw [intervalSupNorm_def]
  refine Real.sSup_nonneg ?_
  rintro x ⟨t, _, rfl⟩
  exact norm_nonneg (g t)

@[simp]
theorem intervalSupNorm_zero (a b : ℝ) :
    intervalSupNorm a b (fun _ ↦ 0) = 0 := by
  rw [intervalSupNorm_def]
  rcases Set.eq_empty_or_nonempty (Set.Icc a b) with hempty | ⟨t, ht⟩
  · simp [hempty]
  · have himg : ((fun _ : ℝ ↦ ‖(0 : ℂ)‖) '' Set.Icc a b) = {0} := by
      ext x
      simp only [norm_zero, Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; exact ⟨t, ht, rfl⟩
    rw [himg, csSup_singleton]

theorem norm_le_intervalSupNorm_of_continuousOn {a b : ℝ} {g : ℝ → ℂ}
    (hg : ContinuousOn g (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖g t‖ ≤ intervalSupNorm a b g := by
  rw [intervalSupNorm_def]
  exact le_csSup (isCompact_Icc.bddAbove_image hg.norm) ⟨t, ht, rfl⟩

theorem intervalSupNorm_le_of_le {a b M : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hM : ∀ t ∈ Set.Icc a b, ‖g t‖ ≤ M) :
    intervalSupNorm a b g ≤ M := by
  rw [intervalSupNorm_def]
  refine csSup_le ⟨‖g a‖, a, Set.left_mem_Icc.mpr hab, rfl⟩ ?_
  rintro x ⟨t, ht, rfl⟩
  exact hM t ht

theorem intervalSupNorm_const_mul {a b : ℝ} (c : ℂ) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    intervalSupNorm a b (fun t ↦ c * g t) = ‖c‖ * intervalSupNorm a b g := by
  rcases le_or_gt a b with hab | hab
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      refine le_antisymm ?_ ?_
      · refine intervalSupNorm_le_of_le hab fun t ht ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_intervalSupNorm_of_continuousOn hg ht)
          (norm_nonneg c)
      · rw [← le_div_iff₀' hc_pos]
        refine intervalSupNorm_le_of_le hab fun t ht ↦ ?_
        rw [le_div_iff₀' hc_pos, ← norm_mul]
        exact norm_le_intervalSupNorm_of_continuousOn (continuousOn_const.mul hg) ht
  · have hempty : Set.Icc a b = ∅ := Set.Icc_eq_empty_of_lt hab
    simp [intervalSupNorm_def, hempty]

theorem intervalSupNorm_congr {a b : ℝ} {g₁ g₂ : ℝ → ℂ}
    (h : ∀ t ∈ Set.Icc a b, g₁ t = g₂ t) :
    intervalSupNorm a b g₁ = intervalSupNorm a b g₂ := by
  rw [intervalSupNorm_def, intervalSupNorm_def]
  congr 1
  ext x
  simp only [Set.mem_image]
  constructor <;> rintro ⟨t, ht, rfl⟩
  · exact ⟨t, ht, by rw [h t ht]⟩
  · exact ⟨t, ht, by rw [h t ht]⟩

/-- Cardinal polynomial endpoint derivative conditions for two-point Hermite interpolation on
`[t₀, t₁]` (`t₀ < t₁`): for `0 ≤ k ≤ s`, $\ell_{\mathrm{E},j}^{(k)}(t_0) = \delta_{kj}$,
$\ell_{\mathrm{E},j}^{(k)}(t_1) = 0$, $\ell_{\mathrm{I},j}^{(k)}(t_0) = 0$, and
$\ell_{\mathrm{I},j}^{(k)}(t_1) = \delta_{kj}$. -/
theorem scalarFilon_cardinal_endpoint_deriv {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s j : ℕ)
    {k : ℕ} (hk : k ≤ s) :
    iteratedDerivWithin k
        (fun t ↦ (Quadrature.hermiteCardinalLeft t₀ t₁ s j).eval t)
        (Set.Icc t₀ t₁) t₀ = (if k = j then 1 else 0) ∧
    iteratedDerivWithin k
        (fun t ↦ (Quadrature.hermiteCardinalLeft t₀ t₁ s j).eval t)
        (Set.Icc t₀ t₁) t₁ = 0 ∧
    iteratedDerivWithin k
        (fun t ↦ (Quadrature.hermiteCardinalRight t₀ t₁ s j).eval t)
        (Set.Icc t₀ t₁) t₀ = 0 ∧
    iteratedDerivWithin k
        (fun t ↦ (Quadrature.hermiteCardinalRight t₀ t₁ s j).eval t)
        (Set.Icc t₀ t₁) t₁ = (if k = j then 1 else 0) := by
  have hu : UniqueDiffOn ℝ (Set.Icc t₀ t₁) := uniqueDiffOn_Icc ht
  have ht0 : t₀ ∈ Set.Icc t₀ t₁ := Set.left_mem_Icc.mpr ht.le
  have ht1 : t₁ ∈ Set.Icc t₀ t₁ := Set.right_mem_Icc.mpr ht.le
  rw [iteratedDerivWithin_eq_iteratedDeriv hu (real_poly_contDiff _ _).contDiffAt ht0,
    iteratedDerivWithin_eq_iteratedDeriv hu (real_poly_contDiff _ _).contDiffAt ht1,
    iteratedDerivWithin_eq_iteratedDeriv hu (real_poly_contDiff _ _).contDiffAt ht0,
    iteratedDerivWithin_eq_iteratedDeriv hu (real_poly_contDiff _ _).contDiffAt ht1,
    Quadrature.hermiteCardinalLeft_def, Quadrature.hermiteCardinalRight_def]
  exact ⟨Quadrature.iteratedDeriv_eval_twoPointHermitePoly_left ht.ne s _ _ hk,
    Quadrature.iteratedDeriv_eval_twoPointHermitePoly_right ht.ne s _ _ hk,
    Quadrature.iteratedDeriv_eval_twoPointHermitePoly_left ht.ne s _ _ hk,
    Quadrature.iteratedDeriv_eval_twoPointHermitePoly_right ht.ne s _ _ hk⟩

/-- Endpoint derivative interpolation for complex two-point Hermite interpolants on `[t₀, t₁]`
(`t₀ < t₁`): for `0 ≤ k ≤ s`, $(p_{\mathrm{H}}^s)^{(k)}(t_0) = f^{(k)}(t_0)$ and
$(p_{\mathrm{H}}^s)^{(k)}(t_1) = f^{(k)}(t_1)$. -/
theorem scalarFilon_hermite_endpoint_deriv {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ)
    (f : ℝ → ℂ) {k : ℕ} (hk : k ≤ s) :
    iteratedDerivWithin k (Quadrature.twoPointHermite t₀ t₁ s f) (Set.Icc t₀ t₁) t₀ =
      iteratedDerivWithin k f (Set.Icc t₀ t₁) t₀ ∧
    iteratedDerivWithin k (Quadrature.twoPointHermite t₀ t₁ s f) (Set.Icc t₀ t₁) t₁ =
      iteratedDerivWithin k f (Set.Icc t₀ t₁) t₁ := by
  have hu : UniqueDiffOn ℝ (Set.Icc t₀ t₁) := uniqueDiffOn_Icc ht
  have ht0 : t₀ ∈ Set.Icc t₀ t₁ := Set.left_mem_Icc.mpr ht.le
  have ht1 : t₁ ∈ Set.Icc t₀ t₁ := Set.right_mem_Icc.mpr ht.le
  let da : ℕ → ℂ := fun j ↦ iteratedDerivWithin j f (Set.Icc t₀ t₁) t₀
  let db : ℕ → ℂ := fun j ↦ iteratedDerivWithin j f (Set.Icc t₀ t₁) t₁
  have hfn : Quadrature.twoPointHermite t₀ t₁ s f =
      ∑ j ∈ Finset.range (s + 1), fun t : ℝ ↦
        (Quadrature.hermiteCardinalLeft t₀ t₁ s j).eval t • da j +
          (Quadrature.hermiteCardinalRight t₀ t₁ s j).eval t • db j := by
    ext t
    rw [Quadrature.twoPointHermite_def, Finset.sum_apply]
  have hcd_term : ∀ j ∈ Finset.range (s + 1),
      ContDiffOn ℝ k (fun t : ℝ ↦
        (Quadrature.hermiteCardinalLeft t₀ t₁ s j).eval t • da j +
          (Quadrature.hermiteCardinalRight t₀ t₁ s j).eval t • db j) (Set.Icc t₀ t₁) :=
    fun j _ ↦ (((real_poly_contDiff _ _).smul contDiff_const).add
      ((real_poly_contDiff _ _).smul contDiff_const)).contDiffOn
  have hsmul_deriv : ∀ (p : ℝ[X]) (c : ℂ) {x : ℝ}, x ∈ Set.Icc t₀ t₁ →
      iteratedDerivWithin k (fun t : ℝ ↦ p.eval t • c) (Set.Icc t₀ t₁) x =
        iteratedDerivWithin k (fun t : ℝ ↦ p.eval t) (Set.Icc t₀ t₁) x • c := by
    intro p c x hx
    let φ : ℝ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℝ |>.smulRight c
    have hφ : (fun t : ℝ ↦ p.eval t • c) = fun t : ℝ ↦ φ (p.eval t) := by
      ext t; simp [φ]
    rw [hφ, Quadrature.iteratedDerivWithin_clm_comp ht φ
      (real_poly_contDiff p k).contDiffOn hx]
    simp [φ]
  have hterm_at : ∀ {x : ℝ} (hx : x ∈ Set.Icc t₀ t₁), ∀ j ∈ Finset.range (s + 1),
      iteratedDerivWithin k (fun t : ℝ ↦
        (Quadrature.hermiteCardinalLeft t₀ t₁ s j).eval t • da j +
          (Quadrature.hermiteCardinalRight t₀ t₁ s j).eval t • db j) (Set.Icc t₀ t₁) x =
        iteratedDerivWithin k
            (fun t ↦ (Quadrature.hermiteCardinalLeft t₀ t₁ s j).eval t)
            (Set.Icc t₀ t₁) x • da j +
          iteratedDerivWithin k
            (fun t ↦ (Quadrature.hermiteCardinalRight t₀ t₁ s j).eval t)
            (Set.Icc t₀ t₁) x • db j := by
    intro x hx j _
    have h1 : ContDiffOn ℝ k
        (fun t : ℝ ↦ (Quadrature.hermiteCardinalLeft t₀ t₁ s j).eval t • da j)
        (Set.Icc t₀ t₁) :=
      ((real_poly_contDiff _ _).smul contDiff_const).contDiffOn
    have h2 : ContDiffOn ℝ k
        (fun t : ℝ ↦ (Quadrature.hermiteCardinalRight t₀ t₁ s j).eval t • db j)
        (Set.Icc t₀ t₁) :=
      ((real_poly_contDiff _ _).smul contDiff_const).contDiffOn
    change iteratedDerivWithin k
        ((fun t : ℝ ↦ (Quadrature.hermiteCardinalLeft t₀ t₁ s j).eval t • da j) +
          (fun t : ℝ ↦ (Quadrature.hermiteCardinalRight t₀ t₁ s j).eval t • db j))
        (Set.Icc t₀ t₁) x = _
    rw [iteratedDerivWithin_add hx hu (h1 x hx) (h2 x hx),
      hsmul_deriv _ _ hx, hsmul_deriv _ _ hx]
  have hk_mem : k ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  constructor
  · rw [hfn, iteratedDerivWithin_sum ht0 hu fun j hj ↦ hcd_term j hj t₀ ht0]
    have hsum0 : (∑ j ∈ Finset.range (s + 1),
        iteratedDerivWithin k (fun t : ℝ ↦
          (Quadrature.hermiteCardinalLeft t₀ t₁ s j).eval t • da j +
            (Quadrature.hermiteCardinalRight t₀ t₁ s j).eval t • db j)
          (Set.Icc t₀ t₁) t₀) =
        ∑ j ∈ Finset.range (s + 1), if j = k then da k else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hL0, _, hR0, _⟩ := scalarFilon_cardinal_endpoint_deriv ht s j hk
      rw [hterm_at ht0 j hj, hL0, hR0, zero_smul, add_zero]
      by_cases hjk : k = j
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
    rw [hsum0, Finset.sum_ite_eq']
    simp [hk_mem, da]
  · rw [hfn, iteratedDerivWithin_sum ht1 hu fun j hj ↦ hcd_term j hj t₁ ht1]
    have hsum1 : (∑ j ∈ Finset.range (s + 1),
        iteratedDerivWithin k (fun t : ℝ ↦
          (Quadrature.hermiteCardinalLeft t₀ t₁ s j).eval t • da j +
            (Quadrature.hermiteCardinalRight t₀ t₁ s j).eval t • db j)
          (Set.Icc t₀ t₁) t₁) =
        ∑ j ∈ Finset.range (s + 1), if j = k then db k else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨_, hL1, _, hR1⟩ := scalarFilon_cardinal_endpoint_deriv ht s j hk
      rw [hterm_at ht1 j hj, hL1, hR1, zero_smul, zero_add]
      by_cases hjk : k = j
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
    rw [hsum1, Finset.sum_ite_eq']
    simp [hk_mem, db]

/-- Equivalence between the two-point Hermite–Filon quadrature rule and the oscillatory integral
of the two-point Hermite interpolant on `[t₀, t₁]` (`t₀ < t₁`). -/
theorem scalarFilon_eq_oscExpIntegral_hermite {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ) (ω : ℝ)
    (f : ℝ → ℂ) :
    Quadrature.filonQuad t₀ t₁ s ω f =
      Quadrature.oscExpIntegral t₀ t₁ ω (Quadrature.twoPointHermite t₀ t₁ s f) :=
  Quadrature.filonQuad_eq_oscExpIntegral_twoPointHermite ht s ω f

/-- **Combined scalar Filon quadrature error bound** (`\label{thm:scalar-filon-accuracy}`,
`\eqref{eq:scalar-filon-convergence}`): for any `ω : ℝ`, `t₀ < t₁`, and
`f ∈ C^{2s+2}[t₀, t₁]`,
$\|I_\omega[f] - \mathcal{Q}_\omega^s[f]\| \le
C_s \|f^{(2s+2)}\|_{L^\infty([t_0, t_1])} (t_1 - t_0)^{s+1}
\min\bigl((t_1 - t_0)^{s+2}, |\omega|^{-s-2}\bigr)$. -/
theorem scalarFilon_accuracy {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ) (ω : ℝ) {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ (2 * s + 2) f (Set.Icc t₀ t₁)) :
    ‖Quadrature.oscExpIntegral t₀ t₁ ω f - Quadrature.filonQuad t₀ t₁ s ω f‖ ≤
      filonConstant s *
        intervalSupNorm t₀ t₁ (iteratedDerivWithin (2 * s + 2) f (Set.Icc t₀ t₁)) *
        (t₁ - t₀) ^ (s + 1) * filonScaleMin (t₁ - t₀) s ω := by
  set M : ℝ := intervalSupNorm t₀ t₁ (iteratedDerivWithin (2 * s + 2) f (Set.Icc t₀ t₁))
  have hcont : ContinuousOn (iteratedDerivWithin (2 * s + 2) f (Set.Icc t₀ t₁))
      (Set.Icc t₀ t₁) :=
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc ht)
  have hM : ∀ t ∈ Set.Icc t₀ t₁,
      ‖iteratedDerivWithin (2 * s + 2) f (Set.Icc t₀ t₁) t‖ ≤ M :=
    fun t ht_mem ↦ norm_le_intervalSupNorm_of_continuousOn hcont ht_mem
  by_cases hω : ω = 0
  · subst hω
    rw [filonScaleMin_zero]
    have hM0 : 0 ≤ M := intervalSupNorm_nonneg t₀ t₁ _
    have hdt_pos : 0 < t₁ - t₀ := sub_pos.mpr ht
    have hfac_le : (1 : ℝ) / ((2 * s + 2).factorial : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      exact_mod_cast Nat.factorial_pos (2 * s + 2)
    calc ‖Quadrature.oscExpIntegral t₀ t₁ 0 f - Quadrature.filonQuad t₀ t₁ s 0 f‖
        ≤ M / ((2 * s + 2).factorial : ℝ) * (t₁ - t₀) ^ (2 * s + 3) :=
            Quadrature.norm_oscExpIntegral_sub_filonQuad_le_timestep ht s 0 hf hM
      _ = (1 / ((2 * s + 2).factorial : ℝ)) * M * (t₁ - t₀) ^ (s + 1) * (t₁ - t₀) ^ (s + 2) := by
            rw [show 2 * s + 3 = (s + 1) + (s + 2) by omega, pow_add]
            ring
      _ ≤ filonConstant s * M * (t₁ - t₀) ^ (s + 1) * (t₁ - t₀) ^ (s + 2) := by
            gcongr
            exact hfac_le.trans (one_le_filonConstant s)
  · rw [filonScaleMin_of_ne_zero (t₁ - t₀) s hω, filonConstant_def]
    exact Quadrature.norm_oscExpIntegral_sub_filonQuad_le ht s hω hf hM

/-- Nonzero-frequency specialization of `Papers.arxiv_2607_13580.scalarFilon_accuracy` with
literal `min ((t₁ - t₀) ^ (s + 2)) (|ω|⁻¹ ^ (s + 2))`. -/
theorem scalarFilon_accuracy_of_ne_zero {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ) {ω : ℝ}
    (hω : ω ≠ 0) {f : ℝ → ℂ} (hf : ContDiffOn ℝ (2 * s + 2) f (Set.Icc t₀ t₁)) :
    ‖Quadrature.oscExpIntegral t₀ t₁ ω f - Quadrature.filonQuad t₀ t₁ s ω f‖ ≤
      filonConstant s *
        intervalSupNorm t₀ t₁ (iteratedDerivWithin (2 * s + 2) f (Set.Icc t₀ t₁)) *
        (t₁ - t₀) ^ (s + 1) * min ((t₁ - t₀) ^ (s + 2)) (|ω|⁻¹ ^ (s + 2)) := by
  simpa [filonScaleMin_of_ne_zero _ _ hω] using scalarFilon_accuracy ht s ω hf

/-- Explicit-bound variant of `Papers.arxiv_2607_13580.scalarFilon_accuracy` given an upper
bound `M` on $\|f^{(2s+2)}\|$ over `[t₀, t₁]`. -/
theorem scalarFilon_accuracy_bound {t₀ t₁ M : ℝ} (ht : t₀ < t₁) (s : ℕ) (ω : ℝ)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ (2 * s + 2) f (Set.Icc t₀ t₁))
    (hM : ∀ t ∈ Set.Icc t₀ t₁,
      ‖iteratedDerivWithin (2 * s + 2) f (Set.Icc t₀ t₁) t‖ ≤ M) :
    ‖Quadrature.oscExpIntegral t₀ t₁ ω f - Quadrature.filonQuad t₀ t₁ s ω f‖ ≤
      filonConstant s * M * (t₁ - t₀) ^ (s + 1) * filonScaleMin (t₁ - t₀) s ω := by
  have hsup : intervalSupNorm t₀ t₁ (iteratedDerivWithin (2 * s + 2) f (Set.Icc t₀ t₁)) ≤ M :=
    intervalSupNorm_le_of_le ht.le hM
  have hC : 0 ≤ filonConstant s := filonConstant_nonneg s
  have hdt : 0 ≤ (t₁ - t₀) ^ (s + 1) := pow_nonneg (sub_pos.mpr ht).le _
  have hsc : 0 ≤ filonScaleMin (t₁ - t₀) s ω :=
    filonScaleMin_nonneg (sub_pos.mpr ht).le s ω
  exact (scalarFilon_accuracy ht s ω hf).trans (by gcongr)

/-- Exactness of order-`s` Filon quadrature on complex polynomials of degree at most `2 * s + 1`. -/
theorem scalarFilon_poly_exact {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ) (ω : ℝ) {p : ℂ[X]}
    (hdeg : p.degree ≤ 2 * s + 1) :
    Quadrature.filonQuad t₀ t₁ s ω (fun t : ℝ ↦ p.eval (t : ℂ)) =
      Quadrature.oscExpIntegral t₀ t₁ ω (fun t : ℝ ↦ p.eval (t : ℂ)) :=
  Quadrature.filonQuad_poly_eq ht s ω
    (Polynomial.natDegree_le_of_degree_le (by exact_mod_cast hdeg))

/-- Exactness of order-`s` Filon quadrature for any integrand agreeing on `[t₀, t₁]` with a
complex polynomial of degree at most `2 * s + 1`. -/
theorem scalarFilon_poly_exact_on {t₀ t₁ : ℝ} (ht : t₀ < t₁) (s : ℕ) (ω : ℝ)
    {f : ℝ → ℂ} {p : ℂ[X]} (hdeg : p.degree ≤ 2 * s + 1)
    (hf : ∀ t ∈ Set.Icc t₀ t₁, f t = p.eval (t : ℂ)) :
    Quadrature.filonQuad t₀ t₁ s ω f = Quadrature.oscExpIntegral t₀ t₁ ω f := by
  have hquad : Quadrature.filonQuad t₀ t₁ s ω f =
      Quadrature.filonQuad t₀ t₁ s ω (fun t : ℝ ↦ p.eval (t : ℂ)) := by
    rw [Quadrature.filonQuad_def, Quadrature.filonQuad_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDerivWithin_congr hf (Set.left_mem_Icc.mpr ht.le),
      iteratedDerivWithin_congr hf (Set.right_mem_Icc.mpr ht.le)]
  have hint : Quadrature.oscExpIntegral t₀ t₁ ω f =
      Quadrature.oscExpIntegral t₀ t₁ ω (fun t : ℝ ↦ p.eval (t : ℂ)) := by
    rw [Quadrature.oscExpIntegral_def, Quadrature.oscExpIntegral_def]
    refine intervalIntegral.integral_congr fun t ht_mem ↦ ?_
    rw [Set.uIcc_of_le ht.le] at ht_mem
    rw [hf t ht_mem]
  rw [hquad, hint, scalarFilon_poly_exact ht s ω hdeg]

end Papers.arxiv_2607_13580
