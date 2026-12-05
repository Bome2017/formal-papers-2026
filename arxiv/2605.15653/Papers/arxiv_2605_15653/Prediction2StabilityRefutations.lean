module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Hamblin, Victor Calo, Klaus
   Regenauer-Lieb, "Thermodynamic Invariants of Coupled Channels: A Many-Channel
   Tolman-Ehrenfest Effect", arXiv:2605.15653 (v1), https://arxiv.org/abs/2605.15653v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15653.Prediction1Dilatancy
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Prediction 2 Case-2 Stability and Critical-State Refutations

Formalizes the three Case-2 refutations for Prediction 2 (`main.tex:225-231, 238`,
`eq:Ruppeiner-stability`, SM S5) under standard Lean axioms only:
1. `det_nonneg_not_posSemidef_witness`, `refute_det_nonneg_iff_posSemidef`:
   $\det g \ge 0$ is not equivalent to $g \succeq 0$ (repaired in `CouplingAndSylvester.lean` by
   `posSemidef_twoByTwo_iff`).
2. `cauchySchwarz_dilatancy_bound_witness`, `refute_cauchySchwarz_dilatancy_bound`:
   the SM S5 Cauchy--Schwarz bound $D \le \sqrt{g_{\sigma\sigma}/g_{VV}}\,\chi/\mathcal{A}$ fails
   on concave entropy surfaces.
3. `max_zeta_at_det_zero_witness`, `refute_max_zeta_iff_det_zero`:
   $\det g = 0$ does not characterize maximal $|\zeta_V - 1|$ along level-set arcs.

## Source correspondence
- `main.tex:225-231, 238`, SM S5: Prediction 2 refutations.
-/

namespace Papers.arxiv_2605_15653

public section

noncomputable section

open Matrix
open scoped RealInnerProductSpace

private def convexQuadEntropy (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  quadEntropy 10 10 (-(1 / 2)) (-(1 / 2)) 0 q

/-- Explicit counterexample witness showing `0 ≤ (ruppeinerMetric S q).det` does NOT imply
`(ruppeinerMetric S q).PosSemidef`, even with positive conjugate intensities on an open
$C^2$ domain: $S(q) = 10 q_0 + 10 q_1 + \frac{1}{2}(q_0^2 + q_1^2)$ on `Metric.ball 0 1` has
$g = -I_2$ with $\det g = 1 \ge 0$. -/
theorem det_nonneg_not_posSemidef_witness :
    ∃ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (q : EuclideanSpace ℝ (Fin 2)),
      IsOpen Ω ∧ ContDiffOn ℝ 2 S Ω ∧ q ∈ Ω ∧
      (∀ x ∈ Ω, ∀ i : Fin 2, 0 < beta S i x) ∧
      0 ≤ (ruppeinerMetric S q).det ∧ ¬ (ruppeinerMetric S q).PosSemidef := by
  have hS_eq : convexQuadEntropy = quadEntropy 10 10 (-(1 / 2)) (-(1 / 2)) 0 := rfl
  have hmat : ∀ q, ruppeinerMetric convexQuadEntropy q = Matrix.diagonal ![(-1 : ℝ), -1] := by
    intro q; rw [hS_eq, quadEntropy_ruppeinerMetric]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨convexQuadEntropy, Metric.ball 0 1, 0, Metric.isOpen_ball,
    (quadEntropy_contDiff 10 10 (-(1 / 2)) (-(1 / 2)) 0).contDiffOn,
    Metric.mem_ball_self zero_lt_one, ?_, ?_, ?_⟩
  · intro x hx i
    have hb0 := (abs_lt.mp (ball_coord_abs_lt hx 0)).1
    have hb1 := (abs_lt.mp (ball_coord_abs_lt hx 1)).1
    rw [hS_eq]; fin_cases i <;> dsimp
    · rw [quadEntropy_beta_zero]; linarith
    · rw [quadEntropy_beta_one]; linarith
  · rw [hmat, Matrix.det_diagonal]; norm_num
  · rw [hmat, Matrix.posSemidef_diagonal_iff]; intro h; have := h 0; norm_num at this

/-- Case-2 refutation of `eq:Ruppeiner-stability` (`main.tex:225-231`): non-negativity of the
$2 \times 2$ determinant $\det g \ge 0$ is NOT equivalent to positive semidefiniteness of the
Ruppeiner metric $g$. -/
theorem refute_det_nonneg_iff_posSemidef :
    ¬ (∀ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        (q : EuclideanSpace ℝ (Fin 2)),
        IsOpen Ω → ContDiffOn ℝ 2 S Ω → q ∈ Ω →
        (∀ x ∈ Ω, ∀ i : Fin 2, 0 < beta S i x) →
        ((ruppeinerMetric S q).PosSemidef ↔ 0 ≤ (ruppeinerMetric S q).det)) := by
  intro h
  obtain ⟨S, Ω, q, hΩ, hS, hq, hβ, hdet, hnpsd⟩ := det_nonneg_not_posSemidef_witness
  exact hnpsd ((h S Ω q hΩ hS hq hβ).mpr hdet)

private def anisoDecoupledEntropy (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  quadEntropy 10 10 100 (1 / 100) 0 q

private lemma isConcaveEntropyOn_anisoDecoupledEntropy :
    IsConcaveEntropyOn anisoDecoupledEntropy (Metric.ball 0 (1 / 25)) := by
  have hS_eq : anisoDecoupledEntropy = quadEntropy 10 10 100 (1 / 100) 0 := rfl
  rw [isConcaveEntropyOn_iff, hS_eq]
  refine ⟨Metric.isOpen_ball, (quadEntropy_contDiff 10 10 100 (1 / 100) 0).contDiffOn,
    fun q hq ↦ ⟨?_, ?_⟩⟩
  · have hb0 := (abs_lt.mp (ball_coord_abs_lt hq 0)).2
    have hb1 := (abs_lt.mp (ball_coord_abs_lt hq 1)).2
    intro i; fin_cases i <;> dsimp
    · rw [quadEntropy_beta_zero]; linarith
    · rw [quadEntropy_beta_one]; linarith
  · rw [quadEntropy_ruppeinerMetric]
    have hdiag : Matrix.of ![![2 * (100 : ℝ), -(0 : ℝ)], ![-(0 : ℝ), 2 * (1 / 100)]] =
        Matrix.diagonal ![(200 : ℝ), 1 / 50] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

private def anisoLevelCurve (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  trigCurve (1 / 20) (-(3 / 80 : ℝ)) (19999 / 4000) 500 (-(19999 / 40 : ℝ)) (-(15 / 4 : ℝ)) s

private lemma anisoLevelCurve_entropy_const (s : ℝ) :
    anisoDecoupledEntropy (anisoLevelCurve s) = anisoDecoupledEntropy (anisoLevelCurve 0) := by
  have hval : ∀ u : ℝ, anisoDecoupledEntropy (anisoLevelCurve u) =
      (1 / 4 + 2500 : ℝ) - ((3 / 8 : ℝ) ^ 2 + (19999 / 400 : ℝ) ^ 2) := by
    intro u
    rw [anisoDecoupledEntropy, quadEntropy_def, anisoLevelCurve, trigCurve_apply_zero,
      trigCurve_apply_one]
    have htrig : (Real.cos u) ^ 2 + (Real.sin u) ^ 2 = 1 := Real.cos_sq_add_sin_sq u
    calc
      10 * (1 / 20 + -(3 / 80) * Real.cos u + 19999 / 4000 * Real.sin u) +
          10 * (500 + -(19999 / 40) * Real.cos u + -(15 / 4) * Real.sin u) -
          100 * (1 / 20 + -(3 / 80) * Real.cos u + 19999 / 4000 * Real.sin u) ^ 2 -
          1 / 100 * (500 + -(19999 / 40) * Real.cos u + -(15 / 4) * Real.sin u) ^ 2 +
          0 * _ * _
        = (1 / 4 + 2500 : ℝ) -
            ((3 / 8 : ℝ) ^ 2 + (19999 / 400 : ℝ) ^ 2) * ((Real.cos u) ^ 2 + (Real.sin u) ^ 2) := by
          ring
      _ = (1 / 4 + 2500 : ℝ) - ((3 / 8 : ℝ) ^ 2 + (19999 / 400 : ℝ) ^ 2) := by
          rw [htrig, mul_one]
  rw [hval s, hval 0]

private lemma anisoLevelCurve_mem_ball {s : ℝ}
    (hs : s ∈ Set.Icc (-1 / 100000 : ℝ) (1 / 100000)) :
    anisoLevelCurve s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 25) := by
  have hcos_abs : |Real.cos s - 1| ≤ 1 / 20000000000 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one s))]
    have hssq : s ^ 2 ≤ (1 / 100000 : ℝ) ^ 2 := by nlinarith [hs.1, hs.2]
    linarith [one_sub_cos_le_half_sq s]
  have hsin_abs : |Real.sin s| ≤ 1 / 100000 :=
    (Real.abs_sin_le_abs).trans (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
  have h0_diff : |anisoLevelCurve s 0 - 1 / 80| ≤ 1 / 1000 := by
    have h0_eq : anisoLevelCurve s 0 - 1 / 80 =
        -(3 / 80 : ℝ) * (Real.cos s - 1) + (19999 / 4000 : ℝ) * Real.sin s := by
      rw [anisoLevelCurve, trigCurve_apply_zero]; ring
    rw [h0_eq]
    have hle := abs_lin_comb_le (by norm_num : |-(3 / 80 : ℝ)| ≤ 3 / 80)
      (by norm_num : |(19999 / 4000 : ℝ)| ≤ 19999 / 4000) hcos_abs hsin_abs
    linarith
  have h1_diff : |anisoLevelCurve s 1 - 1 / 40| ≤ 1 / 1000 := by
    have h1_eq : anisoLevelCurve s 1 - 1 / 40 =
        -(19999 / 40 : ℝ) * (Real.cos s - 1) + -(15 / 4 : ℝ) * Real.sin s := by
      rw [anisoLevelCurve, trigCurve_apply_one]; ring
    rw [h1_eq]
    have hle := abs_lin_comb_le (by norm_num : |-(19999 / 40 : ℝ)| ≤ 19999 / 40)
      (by norm_num : |-(15 / 4 : ℝ)| ≤ 15 / 4) hcos_abs hsin_abs
    linarith
  have h0_b : |anisoLevelCurve s 0| ≤ 1 / 50 := by
    have := abs_le.mp h0_diff; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1_b : |anisoLevelCurve s 1| ≤ 3 / 100 := by
    have := abs_le.mp h1_diff; exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact norm_sq_lt_of_abs_le h0_b h1_b (by norm_num) (by norm_num)

/-- Counterexample witness for the Cauchy--Schwarz dilatancy upper bound of SM S5:
on `anisoDecoupledEntropy` over `Metric.ball 0 (1/25)` at `(1/80, 1/40)`,
$\sqrt{g_{11}/g_{00}}(\chi/\mathcal{A}) = \frac{1}{100}(\chi/\mathcal{A}) < 2(\chi/\mathcal{A}) =
D$. -/
theorem cauchySchwarz_dilatancy_bound_witness :
    ∃ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b t : ℝ),
      IsConcaveEntropyOn S Ω ∧
      a < b ∧ t ∈ Set.Icc a b ∧
      (∀ s ∈ Set.Icc a b, γ s ∈ Ω) ∧
      (∀ s ∈ Set.Icc a b, DifferentiableAt ℝ γ s) ∧
      ContinuousOn (deriv γ) (Set.Icc a b) ∧
      (∀ s ∈ Set.Icc a b, HasDerivAt (fun u ↦ S (γ u)) 0 s) ∧
      0 < γ t 0 ∧ 0 < γ t 1 ∧ (deriv γ t) 1 ≠ 0 ∧
      Real.sqrt (ruppeinerMetric S (γ t) 1 1 / ruppeinerMetric S (γ t) 0 0) *
          (temp S 0 (γ t) / temp S 1 (γ t)) <
        dilatancyRatio (γ t 0) (γ t 1) ((deriv γ t) 0) ((deriv γ t) 1) := by
  have hlev : ∀ s ∈ Set.Icc (-1 / 100000 : ℝ) (1 / 100000),
      HasDerivAt (fun u ↦ anisoDecoupledEntropy (anisoLevelCurve u)) 0 s := by
    intro s _
    have hc : (fun u ↦ anisoDecoupledEntropy (anisoLevelCurve u)) =
        fun _ ↦ anisoDecoupledEntropy (anisoLevelCurve 0) := by
      ext u; exact anisoLevelCurve_entropy_const u
    rw [hc]; exact hasDerivAt_const s _
  have hq0 : anisoLevelCurve 0 0 = 1 / 80 := by
    rw [anisoLevelCurve, trigCurve_apply_zero]; simp; norm_num
  have hq1 : anisoLevelCurve 0 1 = 1 / 40 := by
    rw [anisoLevelCurve, trigCurve_apply_one]; simp; norm_num
  have hd1 : (deriv anisoLevelCurve 0) 1 = -(15 / 4 : ℝ) := by
    change (deriv (trigCurve (1 / 20) (-(3 / 80 : ℝ)) (19999 / 4000) 500
      (-(19999 / 40 : ℝ)) (-(15 / 4 : ℝ))) 0) 1 = -(15 / 4 : ℝ)
    rw [(trigCurve_hasDerivAt _ _ _ _ _ _ 0).deriv]; simp
  have hd1_ne : (deriv anisoLevelCurve 0) 1 ≠ 0 := by rw [hd1]; norm_num
  have hmem0 : anisoLevelCurve 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 25) :=
    anisoLevelCurve_mem_ball ⟨by norm_num, by norm_num⟩
  have hD : dilatancyRatio (anisoLevelCurve 0 0) (anisoLevelCurve 0 1)
      ((deriv anisoLevelCurve 0) 0) ((deriv anisoLevelCurve 0) 1) =
      2 * (temp anisoDecoupledEntropy 0 (anisoLevelCurve 0) /
        temp anisoDecoupledEntropy 1 (anisoLevelCurve 0)) := by
    have hβ0 := (isConcaveEntropyOn_anisoDecoupledEntropy.beta_pos hmem0 0).ne'
    have hβ1 := (isConcaveEntropyOn_anisoDecoupledEntropy.beta_pos hmem0 1).ne'
    have hex := (dilatancy_exact_levelSet isConcaveEntropyOn_anisoDecoupledEntropy.isOpen
      isConcaveEntropyOn_anisoDecoupledEntropy.contDiffOn hmem0
      (trigCurve_hasDerivAt _ _ _ _ _ _ 0).differentiableAt
      (hlev 0 ⟨by norm_num, by norm_num⟩) hβ0 hβ1
      (by rw [hq0]; norm_num) (by rw [hq1]; norm_num) hd1_ne).2.2
    rw [hex, hq0, hq1]; norm_num
  have hsqrt : Real.sqrt (ruppeinerMetric anisoDecoupledEntropy (anisoLevelCurve 0) 1 1 /
      ruppeinerMetric anisoDecoupledEntropy (anisoLevelCurve 0) 0 0) = 1 / 100 := by
    have hS_eq : anisoDecoupledEntropy = quadEntropy 10 10 100 (1 / 100) 0 := rfl
    rw [hS_eq, quadEntropy_ruppeinerMetric]
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hnum : (2 * (1 / 100 : ℝ)) / (2 * 100) = (1 / 100 : ℝ) ^ 2 := by norm_num
    rw [hnum, Real.sqrt_sq (by norm_num)]
  have hTpos : 0 < temp anisoDecoupledEntropy 0 (anisoLevelCurve 0) /
      temp anisoDecoupledEntropy 1 (anisoLevelCurve 0) := by
    rw [temp_def, temp_def]
    exact div_pos (inv_pos.mpr (isConcaveEntropyOn_anisoDecoupledEntropy.beta_pos hmem0 0))
      (inv_pos.mpr (isConcaveEntropyOn_anisoDecoupledEntropy.beta_pos hmem0 1))
  refine ⟨anisoDecoupledEntropy, Metric.ball 0 (1 / 25), anisoLevelCurve,
    -1 / 100000, 1 / 100000, 0, isConcaveEntropyOn_anisoDecoupledEntropy,
    by norm_num, ⟨by norm_num, by norm_num⟩,
    fun _ hs ↦ anisoLevelCurve_mem_ball hs,
    fun s _ ↦ (trigCurve_hasDerivAt _ _ _ _ _ _ s).differentiableAt,
    (trigCurve_contDeriv _ _ _ _ _ _).continuousOn, hlev,
    by rw [hq0]; norm_num, by rw [hq1]; norm_num, hd1_ne, ?_⟩
  rw [hsqrt, hD]; linarith

/-- Case-2 refutation of SM S5 (lines 146--147): the Cauchy--Schwarz upper bound
$D \le \sqrt{g_{\sigma\sigma}/g_{VV}}\,\chi/\mathcal{A}$ does NOT hold in general for concave
entropy surfaces. -/
theorem refute_cauchySchwarz_dilatancy_bound :
    ¬ (∀ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b t : ℝ),
        IsConcaveEntropyOn S Ω →
        a < b → t ∈ Set.Icc a b →
        (∀ s ∈ Set.Icc a b, γ s ∈ Ω) →
        (∀ s ∈ Set.Icc a b, DifferentiableAt ℝ γ s) →
        ContinuousOn (deriv γ) (Set.Icc a b) →
        (∀ s ∈ Set.Icc a b, HasDerivAt (fun u ↦ S (γ u)) 0 s) →
        0 < γ t 0 → 0 < γ t 1 → (deriv γ t) 1 ≠ 0 →
        dilatancyRatio (γ t 0) (γ t 1) ((deriv γ t) 0) ((deriv γ t) 1) ≤
          Real.sqrt (ruppeinerMetric S (γ t) 1 1 / ruppeinerMetric S (γ t) 0 0) *
            (temp S 0 (γ t) / temp S 1 (γ t))) := by
  intro h
  obtain ⟨S, Ω, γ, a, b, t, hS, hab, ht, hγΩ, hγd, hγc, hlev, hV, hσ, hdσ, hlt⟩ :=
    cauchySchwarz_dilatancy_bound_witness
  linarith [h S Ω γ a b t hS hab ht hγΩ hγd hγc hlev hV hσ hdσ]

private def quarticDegenerateEntropy (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  10 * q 0 - (q 0) ^ 4 / 12 + 10 * q 1 - (q 1) ^ 2

private lemma quarticDegenerateEntropy_hasFDerivAt (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt quarticDegenerateEntropy
      ((10 - (q 0) ^ 3 / 3) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (10 - 2 * q 1) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) q := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p0 q := by
    simpa [p0] using p0.hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p1 q := by
    simpa [p1] using p1.hasFDerivAt
  have hS := (((h0.const_mul 10).sub ((h0.pow 4).const_mul (1 / 12 : ℝ))).add
    (h1.const_mul 10)).sub (h1.pow 2)
  have hS' : HasFDerivAt quarticDegenerateEntropy _ q :=
    hS.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp [quarticDegenerateEntropy, div_eq_mul_inv]; ring)
  convert hS' using 1; ext v; simp [p0, p1]; ring

private lemma quarticDegenerateEntropy_contDiff : ContDiff ℝ 2 quarticDegenerateEntropy := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hc0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by
    simpa [p0] using p0.contDiff (𝕜 := ℝ) (n := 2)
  have hc1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := by
    simpa [p1] using p1.contDiff (𝕜 := ℝ) (n := 2)
  have hfun : quarticDegenerateEntropy = fun x : EuclideanSpace ℝ (Fin 2) ↦
      10 * x 0 - (1 / 12 : ℝ) * (x 0) ^ 4 + 10 * x 1 - (x 1) ^ 2 := by
    ext x; simp [quarticDegenerateEntropy, div_eq_mul_inv]; ring
  rw [hfun]
  exact (((contDiff_const.mul hc0).sub (contDiff_const.mul (hc0.pow 4))).add
    (contDiff_const.mul hc1)).sub (hc1.pow 2)

private lemma beta_quarticDegenerateEntropy_zero (q : EuclideanSpace ℝ (Fin 2)) :
    beta quarticDegenerateEntropy 0 q = 10 - (q 0) ^ 3 / 3 := by
  rw [beta_def, (quarticDegenerateEntropy_hasFDerivAt q).fderiv]; simp

private lemma ruppeinerMetric_quarticDegenerateEntropy (q : EuclideanSpace ℝ (Fin 2)) :
    ruppeinerMetric quarticDegenerateEntropy q = Matrix.diagonal ![(q 0) ^ 2, (2 : ℝ)] := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hfd : fderiv ℝ quarticDegenerateEntropy = fun x ↦
      (10 - (x 0) ^ 3 / 3) • p0 + (10 - 2 * x 1) • p1 := by
    ext x v; rw [(quarticDegenerateEntropy_hasFDerivAt x).fderiv]
  have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p0 q := by
    simpa [p0] using p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p1 q := by
    simpa [p1] using p1.hasFDerivAt
  have hf0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 10 - (x 0) ^ 3 / 3)
      ((-(q 0) ^ 2) • p0) q := by
    have h0 := ((hp0.pow 3).const_mul (1 / 3 : ℝ)).const_sub (10 : ℝ)
    have h0' : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 10 - (x 0) ^ 3 / 3) _ q :=
      h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp; ring)
    convert h0' using 1; ext v; simp; ring
  have hf1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 10 - 2 * x 1) ((-2 : ℝ) • p1) q := by
    convert ((hp1.const_mul (2 : ℝ)).const_sub (10 : ℝ)) using 1; ext v; simp
  have hfd2 : HasFDerivAt (fderiv ℝ quarticDegenerateEntropy)
      (((-(q 0) ^ 2) • p0).smulRight p0 + ((-2 : ℝ) • p1).smulRight p1) q := by
    rw [hfd]; exact (hf0.smul_const p0).add (hf1.smul_const p1)
  ext i j
  rw [ruppeinerMetric_apply, hfd2.fderiv]
  fin_cases i <;> fin_cases j <;> simp [p0, p1, ContinuousLinearMap.smulRight_apply]

private def quarticLevelCurve (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  s • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
    (5 - Real.sqrt (25 + 10 * s - s ^ 4 / 12)) •
      (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))

private lemma quarticLevelCurve_apply_zero (s : ℝ) : quarticLevelCurve s 0 = s := by
  simp [quarticLevelCurve]

private lemma quarticLevelCurve_apply_one (s : ℝ) :
    quarticLevelCurve s 1 = 5 - Real.sqrt (25 + 10 * s - s ^ 4 / 12) := by
  simp [quarticLevelCurve]

private lemma quartic_radicand_bounds {s : ℝ} (hs : s ∈ Set.Icc (-1 / 20 : ℝ) (1 / 20)) :
    (49 / 10 : ℝ) ^ 2 < 25 + 10 * s - s ^ 4 / 12 ∧
      25 + 10 * s - s ^ 4 / 12 < (51 / 10 : ℝ) ^ 2 := by
  have hs4 : s ^ 4 ≤ (1 / 20 : ℝ) ^ 4 := by
    have hsq : s ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith [hs.1, hs.2]
    nlinarith [sq_nonneg s]
  have hs4_nn : 0 ≤ s ^ 4 := by positivity
  constructor <;> linarith [hs.1, hs.2]

private lemma quarticLevelCurve_hasDerivAt {s : ℝ}
    (hs : s ∈ Set.Icc (-1 / 20 : ℝ) (1 / 20)) :
    HasDerivAt quarticLevelCurve
      ((EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        (-(10 - s ^ 3 / 3) / (2 * Real.sqrt (25 + 10 * s - s ^ 4 / 12))) •
          (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) s := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hrad_pos : 0 < 25 + 10 * s - s ^ 4 / 12 :=
    lt_trans (by norm_num) (quartic_radicand_bounds hs).1
  have hrad : HasDerivAt (fun u : ℝ ↦ 25 + 10 * u - u ^ 4 / 12) (10 - s ^ 3 / 3) s := by
    have hr := (((hasDerivAt_id s).const_mul (10 : ℝ)).const_add (25 : ℝ)).sub
      ((hasDerivAt_pow 4 s).div_const 12)
    have hr' : HasDerivAt (fun u : ℝ ↦ 25 + 10 * u - u ^ 4 / 12)
        (10 * 1 - (4 : ℕ) * s ^ (4 - 1) / 12) s := by
      convert hr using 1; ext u; simp
    convert hr' using 1; simp; ring
  have hsqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (25 + 10 * u - u ^ 4 / 12))
      ((1 / (2 * Real.sqrt (25 + 10 * s - s ^ 4 / 12))) * (10 - s ^ 3 / 3)) s :=
    (Real.hasDerivAt_sqrt hrad_pos.ne').comp s hrad
  have h1 : HasDerivAt (fun u : ℝ ↦ 5 - Real.sqrt (25 + 10 * u - u ^ 4 / 12))
      (-(10 - s ^ 3 / 3) / (2 * Real.sqrt (25 + 10 * s - s ^ 4 / 12))) s := by
    have h1' : HasDerivAt (fun u : ℝ ↦ 5 - Real.sqrt (25 + 10 * u - u ^ 4 / 12))
        (-(1 / (2 * Real.sqrt (25 + 10 * s - s ^ 4 / 12)) * (10 - s ^ 3 / 3))) s :=
      (hsqrt.const_sub (5 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp)
    convert h1' using 1; ring
  have h0 : HasDerivAt (fun u : ℝ ↦ u • e0) e0 s := by
    simpa using (hasDerivAt_id s).smul_const e0
  exact show HasDerivAt quarticLevelCurve _ s from h0.add (h1.smul_const e1)

private lemma quarticLevelCurve_contDerivOn :
    ContinuousOn (deriv quarticLevelCurve) (Set.Icc (-1 / 20 : ℝ) (1 / 20)) := by
  have hrad_c : Continuous (fun s : ℝ ↦ 25 + 10 * s - s ^ 4 / 12) := by continuity
  have hnum_c : Continuous (fun s : ℝ ↦ -(10 - s ^ 3 / 3)) := by continuity
  have hden_c : Continuous (fun s : ℝ ↦ 2 * Real.sqrt (25 + 10 * s - s ^ 4 / 12)) :=
    continuous_const.mul hrad_c.sqrt
  have hcoef_c : ContinuousOn (fun s : ℝ ↦
      -(10 - s ^ 3 / 3) / (2 * Real.sqrt (25 + 10 * s - s ^ 4 / 12)))
      (Set.Icc (-1 / 20 : ℝ) (1 / 20)) := by
    refine ContinuousOn.div hnum_c.continuousOn hden_c.continuousOn fun s hs ↦ ?_
    have hpos : 0 < 25 + 10 * s - s ^ 4 / 12 :=
      lt_trans (by norm_num) (quartic_radicand_bounds hs).1
    positivity
  exact (continuousOn_const.add (hcoef_c.smul continuousOn_const)).congr fun s hs ↦
    (quarticLevelCurve_hasDerivAt hs).deriv

private lemma quarticLevelCurve_mem_ball {s : ℝ}
    (hs : s ∈ Set.Icc (-1 / 20 : ℝ) (1 / 20)) :
    quarticLevelCurve s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hb := quartic_radicand_bounds hs
  have hlo : (49 / 10 : ℝ) < Real.sqrt (25 + 10 * s - s ^ 4 / 12) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 49 / 10)]
    exact Real.sqrt_lt_sqrt (by positivity) hb.1
  have hhi : Real.sqrt (25 + 10 * s - s ^ 4 / 12) < 51 / 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 51 / 10)]
    exact Real.sqrt_lt_sqrt (lt_trans (by positivity) hb.1).le hb.2
  have h0_abs : |quarticLevelCurve s 0| ≤ 1 / 20 := by
    rw [quarticLevelCurve_apply_zero]; exact abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  have h1_abs : |quarticLevelCurve s 1| ≤ 1 / 10 := by
    rw [quarticLevelCurve_apply_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact norm_sq_lt_of_abs_le h0_abs h1_abs (by norm_num) zero_le_one

/-- Counterexample witness showing `det g = 0` does NOT characterize maximal `|ζ_V - 1|`
(`main.tex:231, 238`): on $S(q) = 10 q_0 - q_0^4/12 + 10 q_1 - q_1^2$ over `Metric.ball 0 1`,
$g = \mathrm{diag}(q_0^2, 2)$ is positive semidefinite everywhere, $\det g = 0$ at the interior
point $t_0 = 0$ of the level-set arc on $[-1/20, 1/20]$, yet $|\zeta_0(0) - 1| <
|\zeta_0(1/20) - 1|$ where $\det g(\gamma(1/20)) > 0$. -/
theorem max_zeta_at_det_zero_witness :
    ∃ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b t₀ t₁ : ℝ),
      IsOpen Ω ∧ ContDiffOn ℝ 2 S Ω ∧
      (∀ q ∈ Ω, ∀ i : Fin 2, 0 < beta S i q) ∧
      (∀ q ∈ Ω, (ruppeinerMetric S q).PosSemidef) ∧
      a < b ∧ t₀ ∈ Set.Icc a b ∧ t₁ ∈ Set.Icc a b ∧
      (∀ s ∈ Set.Icc a b, γ s ∈ Ω) ∧
      (∀ s ∈ Set.Icc a b, DifferentiableAt ℝ γ s) ∧
      ContinuousOn (deriv γ) (Set.Icc a b) ∧
      (∀ s ∈ Set.Icc a b, HasDerivAt (fun u ↦ S (γ u)) 0 s) ∧
      (ruppeinerMetric S (γ t₀)).det = 0 ∧
      0 < (ruppeinerMetric S (γ t₁)).det ∧
      |zetaAlongPath S 0 1 γ a t₀ - 1| < |zetaAlongPath S 0 1 γ a t₁ - 1| := by
  have hβ_pos : ∀ q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ i : Fin 2,
      0 < beta quarticDegenerateEntropy i q := by
    intro q hq i
    have hb0 := abs_lt.mp (ball_coord_abs_lt hq 0)
    have hb1 := abs_lt.mp (ball_coord_abs_lt hq 1)
    rw [beta_def, (quarticDegenerateEntropy_hasFDerivAt q).fderiv]
    fin_cases i <;> dsimp <;> simp
    · have h3 : (q 0) ^ 3 ≤ 1 := by
        have hsq : (q 0) ^ 2 ≤ 1 := by nlinarith
        nlinarith
      linarith
    · linarith [hb1.2]
  have hpsd : ∀ q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (ruppeinerMetric quarticDegenerateEntropy q).PosSemidef := by
    intro q _
    rw [ruppeinerMetric_quarticDegenerateEntropy, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i
    · exact sq_nonneg (q 0)
    · norm_num
  have hS_zero : ∀ u ∈ Set.Ioo (-1 / 10 : ℝ) (1 / 10),
      quarticDegenerateEntropy (quarticLevelCurve u) = 0 := by
    intro u hu
    have hrad : 0 ≤ 25 + 10 * u - u ^ 4 / 12 := by
      have hsq : u ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith [hu.1, hu.2]
      have h4 : u ^ 4 ≤ (1 / 10 : ℝ) ^ 4 := by nlinarith [sq_nonneg u]
      linarith [hu.1, hu.2]
    rw [quarticDegenerateEntropy, quarticLevelCurve_apply_zero, quarticLevelCurve_apply_one]
    have hsq : (Real.sqrt (25 + 10 * u - u ^ 4 / 12)) ^ 2 = 25 + 10 * u - u ^ 4 / 12 :=
      Real.sq_sqrt hrad
    nlinarith [hsq]
  have hlev : ∀ s ∈ Set.Icc (-1 / 20 : ℝ) (1 / 20),
      HasDerivAt (fun u ↦ quarticDegenerateEntropy (quarticLevelCurve u)) 0 s := by
    intro s hs
    have hnhds : Set.Ioo (-1 / 10 : ℝ) (1 / 10) ∈ nhds s :=
      isOpen_Ioo.mem_nhds ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds hS_zero)
  have hzeta : ∀ t ∈ Set.Icc (-1 / 20 : ℝ) (1 / 20),
      zetaAlongPath quarticDegenerateEntropy 0 1 quarticLevelCurve (-1 / 20) t =
        (10 - t ^ 3 / 3) / (10 + 1 / 24000 : ℝ) := by
    intro t ht
    have hu : ∀ s ∈ Set.uIcc (-1 / 20 : ℝ) t, s ∈ Set.Icc (-1 / 20 : ℝ) (1 / 20) := by
      intro s hs; rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
    have hrat := zetaAlongPath_eq_ratio_of_pos Metric.isOpen_ball
      quarticDegenerateEntropy_contDiff.contDiffOn
      (fun s hs ↦ hβ_pos _ (quarticLevelCurve_mem_ball (hu s hs)) 0)
      (fun s hs ↦ quarticLevelCurve_mem_ball (hu s hs))
      (fun s hs ↦ (quarticLevelCurve_hasDerivAt (hu s hs)).differentiableAt)
      (quarticLevelCurve_contDerivOn.mono hu)
      (fun s hs ↦ hlev s (hu s hs)) (i := 0) (lam := 1)
    rw [hrat, beta_quarticDegenerateEntropy_zero, beta_quarticDegenerateEntropy_zero,
      quarticLevelCurve_apply_zero, quarticLevelCurve_apply_zero]
    norm_num
  refine ⟨quarticDegenerateEntropy, Metric.ball 0 1, quarticLevelCurve,
    -1 / 20, 1 / 20, 0, 1 / 20, Metric.isOpen_ball,
    quarticDegenerateEntropy_contDiff.contDiffOn, hβ_pos, hpsd,
    by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    fun _ hs ↦ quarticLevelCurve_mem_ball hs,
    fun _ hs ↦ (quarticLevelCurve_hasDerivAt hs).differentiableAt,
    quarticLevelCurve_contDerivOn, hlev, ?_, ?_, ?_⟩
  · rw [ruppeinerMetric_quarticDegenerateEntropy, Matrix.det_diagonal, quarticLevelCurve_apply_zero]
    norm_num
  · rw [ruppeinerMetric_quarticDegenerateEntropy, Matrix.det_diagonal, quarticLevelCurve_apply_zero]
    norm_num
  · rw [hzeta 0 ⟨by norm_num, by norm_num⟩, hzeta (1 / 20) ⟨by norm_num, by norm_num⟩]
    norm_num

/-- Case-2 refutation of `main.tex:231, 238`: $\det g = 0$ does NOT characterize points of
maximal $|\zeta_V - 1|$ along entropy level-set arcs of positive-semidefinite concave
surfaces. -/
theorem refute_max_zeta_iff_det_zero :
    ¬ (∀ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b t₀ : ℝ),
        IsOpen Ω → ContDiffOn ℝ 2 S Ω →
        (∀ q ∈ Ω, ∀ i : Fin 2, 0 < beta S i q) →
        (∀ q ∈ Ω, (ruppeinerMetric S q).PosSemidef) →
        a < b → t₀ ∈ Set.Icc a b →
        (∀ s ∈ Set.Icc a b, γ s ∈ Ω) →
        (∀ s ∈ Set.Icc a b, DifferentiableAt ℝ γ s) →
        ContinuousOn (deriv γ) (Set.Icc a b) →
        (∀ s ∈ Set.Icc a b, HasDerivAt (fun u ↦ S (γ u)) 0 s) →
        ((ruppeinerMetric S (γ t₀)).det = 0 ↔
          ∀ t ∈ Set.Icc a b,
            |zetaAlongPath S 0 1 γ a t - 1| ≤ |zetaAlongPath S 0 1 γ a t₀ - 1|)) := by
  intro h
  obtain ⟨S, Ω, γ, a, b, t₀, t₁, hΩ, hS, hβ, hpsd, hab, ht₀, ht₁,
    hγΩ, hγd, hγc, hlev, hdet0, _, hlt⟩ := max_zeta_at_det_zero_witness
  have hmax := (h S Ω γ a b t₀ hΩ hS hβ hpsd hab ht₀ hγΩ hγd hγc hlev).mp hdet0
  linarith [hmax t₁ ht₁]

end

end

end Papers.arxiv_2605_15653
