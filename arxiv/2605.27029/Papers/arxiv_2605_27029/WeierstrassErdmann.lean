module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rafael López,
"Generalization of Newton's minimal resistance problem to Riemannian surfaces",
arXiv:2605.27029 (v1), https://arxiv.org/abs/2605.27029.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2605_27029.LocalMinimizers

/-!
# Weierstrass–Erdmann Corner Conditions and Non-Existence of Broken or Low-Slope Minimizers

Formalization of Section 5 (`\label{s5}`: Theorem 5.1 `\label{t41}` / `\label{we}`,
Corollary 5.2 `\label{co52}`, and Theorem 5.3 `\label{t42}`) of Rafael López, *Generalization
of Newton's minimal resistance problem to Riemannian surfaces*, `arXiv:2605.27029v1`, proved under
standard Lean axioms.

## Main declarations

- **Piecewise-`C¹` local-minimization API & Weierstrass–Erdmann corner conditions (Theorem 5.1)**:
  `Papers.arxiv_2605_27029.GeodesicSurface.IsWeakPiecewiseGraphLocalMinOn`,
  `Papers.arxiv_2605_27029.GeodesicSurface.graphMomentum_eq_of_isPiecewiseWeakLocalMin`,
  `Papers.arxiv_2605_27029.GeodesicSurface.weierstrassErdmann_of_isBrokenWeakLocalMin`,
  `Papers.arxiv_2605_27029.GeodesicSurface.weierstrassErdmann_ratio_iff`,
  `Papers.arxiv_2605_27029.GeodesicSurface.weierstrassErdmann_iff_eq`,
  `Papers.arxiv_2605_27029.GeodesicSurface.smooth_pi_div_three_satisfies_weierstrassErdmann`,
  `Papers.arxiv_2605_27029.weierstrassErdmann_counterexample_one_three`,
  `Papers.arxiv_2605_27029.weierstrassErdmann_broken_curve_counterexample`.
- **Absence of interior corners (Corollary 5.2)**:
  `Papers.arxiv_2605_27029.GeodesicSurface.no_positive_corner_of_legendre`,
  `Papers.arxiv_2605_27029.GeodesicSurface.smooth_at_of_isBrokenWeakLocalMin`,
  `Papers.arxiv_2605_27029.GeodesicSurface.not_isBrokenWeakLocalMin_of_corner`,
  `Papers.arxiv_2605_27029.GeodesicSurface.smooth_at_of_piecewiseWeakLocalMin_of_pos`,
  `Papers.arxiv_2605_27029.GeodesicSurface.not_isWeakPiecewiseGraphLocalMin_of_pos_corner`.
- **Weierstrass excess & failure of strong local minimality for low slopes (Theorem 5.3)**:
  `Papers.arxiv_2605_27029.GeodesicSurface.weierstrassExcess`,
  `Papers.arxiv_2605_27029.GeodesicSurface.weierstrassExcess_eq`,
  `Papers.arxiv_2605_27029.GeodesicSurface.weierstrassExcess_zero_nonpos_of_lt`,
  `Papers.arxiv_2605_27029.GeodesicSurface.weierstrassExcess_neg_of_lt`,
  `Papers.arxiv_2605_27029.GeodesicSurface.not_isStrongLocalMin_of_exists_deriv_lt_warping`,
  `Papers.arxiv_2605_27029.GeodesicSurface.not_isStrongLocalMin_of_isGraphExtremal_lt`,
  `Papers.arxiv_2605_27029.GeodesicSurface.eqOn_const_of_mem_admissibleMonotone`,
  `Papers.arxiv_2605_27029.GeodesicSurface.isStrongLocalMinOn_const`.

## Formalization Notes

- **Spurious corner relation in Theorem 5.1**: Theorem 5.1 states
  that a piecewise-`C¹` extremal with nonzero one-sided slopes `p, q` has a corner iff
  `p * q = f(u(v₀))^2 / 3`. Dividing the Hamiltonian continuity equation by the momentum
  continuity equation introduces spurious roots where the ratios match while both `graphMomentum`
  and `graphHamiltonian` strictly jump (`weierstrassErdmann_counterexample_one_three`,
  `weierstrassErdmann_broken_curve_counterexample`). The simultaneous Weierstrass–Erdmann system
  holds iff `p = q` (`weierstrassErdmann_iff_eq`), while `p * q = f(u₀)^2 / 3` also holds at a
  smooth critical-angle point `p = q = f(u₀) / √3`
  (`smooth_pi_div_three_satisfies_weierstrassErdmann`).
- **Endpoint monotonicity hypothesis in Theorem 5.3**: When `u v₀ = u v₁`, the
  monotone admissible class `S.AdmissibleMonotone u₀ u₀ v₀ v₁` reduces to the constant profile
  (`isStrongLocalMinOn_const`), which is trivially a strong local minimizer; ruling out strong
  local minimizers requires `0 < u'(v*) < f(u(v*))` (or `u v₀ < u v₁` for graph extremals).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace Papers.arxiv_2605_27029

private lemma isPiecewiseC1On_join {u : ℝ → ℝ} {v₀ v_c v₁ : ℝ} (hv₀c : v₀ ≤ v_c)
    (hvc₁ : v_c ≤ v₁) (huL : ContDiffOn ℝ 1 u (Icc v₀ v_c))
    (huR : ContDiffOn ℝ 1 u (Icc v_c v₁)) : TauCeti.IsPiecewiseC1On u v₀ v₁ :=
  (TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hv₀c])).trans
    (TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hvc₁]))

private lemma intervalIntegrable_sub_Icc {φ : ℝ → ℝ} {v₀ a b v₁ : ℝ}
    (ha : v₀ ≤ a) (hab : a ≤ b) (hb : b ≤ v₁) (hi : IntervalIntegrable φ volume v₀ v₁) :
    IntervalIntegrable φ volume a b :=
  hi.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]; exact Icc_subset_Icc ha hb)

namespace GeodesicSurface

/-! ### Piecewise-`C¹` graph local-minimum predicates and interval helpers -/

section PiecewiseLocalMin

variable (S : GeodesicSurface)

/-- Weak local minimizer of `S.resistance` on `[v₀, v₁]` among fixed-endpoint piecewise-`C¹`
graph profiles (vertical variations only). -/
def IsWeakPiecewiseGraphLocalMinOn (u : ℝ → ℝ) (v₀ v₁ : ℝ) : Prop :=
  ∃ δ > 0, ∀ w : ℝ → ℝ, TauCeti.IsPiecewiseC1On w v₀ v₁ →
    (∀ v ∈ Icc v₀ v₁, w v ∈ S.radialDomain) → w v₀ = u v₀ → w v₁ = u v₁ →
    (∀ v ∈ Icc v₀ v₁, |w v - u v| < δ) →
    (∀ v ∈ Ioo v₀ v₁, DifferentiableAt ℝ w v → DifferentiableAt ℝ u v →
      |deriv w v - deriv u v| < δ) →
    S.resistance u v₀ v₁ ≤ S.resistance w v₀ v₁

theorem isWeakPiecewiseGraphLocalMinOn_def (u : ℝ → ℝ) (v₀ v₁ : ℝ) :
    S.IsWeakPiecewiseGraphLocalMinOn u v₀ v₁ =
      (∃ δ > 0, ∀ w : ℝ → ℝ, TauCeti.IsPiecewiseC1On w v₀ v₁ →
        (∀ v ∈ Icc v₀ v₁, w v ∈ S.radialDomain) → w v₀ = u v₀ → w v₁ = u v₁ →
        (∀ v ∈ Icc v₀ v₁, |w v - u v| < δ) →
        (∀ v ∈ Ioo v₀ v₁, DifferentiableAt ℝ w v → DifferentiableAt ℝ u v →
          |deriv w v - deriv u v| < δ) →
        S.resistance u v₀ v₁ ≤ S.resistance w v₀ v₁) := by rfl

@[simp, grind =] theorem isWeakPiecewiseGraphLocalMinOn_iff {u : ℝ → ℝ} {v₀ v₁ : ℝ} :
    S.IsWeakPiecewiseGraphLocalMinOn u v₀ v₁ ↔
      ∃ δ > 0, ∀ w : ℝ → ℝ, TauCeti.IsPiecewiseC1On w v₀ v₁ →
        (∀ v ∈ Icc v₀ v₁, w v ∈ S.radialDomain) → w v₀ = u v₀ → w v₁ = u v₁ →
        (∀ v ∈ Icc v₀ v₁, |w v - u v| < δ) →
        (∀ v ∈ Ioo v₀ v₁, DifferentiableAt ℝ w v → DifferentiableAt ℝ u v →
          |deriv w v - deriv u v| < δ) →
        S.resistance u v₀ v₁ ≤ S.resistance w v₀ v₁ := by exact Iff.rfl

end PiecewiseLocalMin

section PiecewiseLocalMinDot

variable {S : GeodesicSurface}

/-- Strict piecewise weak local minimizer implies weak piecewise graph local minimizer when
`v₀ ≤ v₁`. -/
theorem IsStrictPiecewiseWeakLocalMinOn.isWeakPiecewiseGraphLocalMinOn {u : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hv : v₀ ≤ v₁) (h : S.IsStrictPiecewiseWeakLocalMinOn u v₀ v₁) :
    S.IsWeakPiecewiseGraphLocalMinOn u v₀ v₁ := by
  obtain ⟨δ, hδ, hmin⟩ := S.isStrictPiecewiseWeakLocalMinOn_iff.mp h
  refine S.isWeakPiecewiseGraphLocalMinOn_iff.mpr ⟨δ, hδ, fun w hw hdom h0 h1 hC0 hC1 ↦ ?_⟩
  by_cases heq : EqOn w u (Icc v₀ v₁)
  · rw [S.resistance_congr heq hv]
  · exact (hmin w hw hdom h0 h1 hC0 hC1 heq).le

/-- Parametric broken weak local minimizer implies vertical weak piecewise graph local
minimizer (via `β = id`). -/
theorem IsBrokenWeakLocalMinOn.isWeakPiecewiseGraphLocalMinOn {u : ℝ → ℝ} {v₀ v₁ : ℝ}
    (h : S.IsBrokenWeakLocalMinOn u v₀ v₁) : S.IsWeakPiecewiseGraphLocalMinOn u v₀ v₁ := by
  obtain ⟨δ, hδ, hmin⟩ := S.isBrokenWeakLocalMinOn_iff.mp h
  refine S.isWeakPiecewiseGraphLocalMinOn_iff.mpr ⟨δ, hδ, fun w hw hdom h0 h1 hC0 hC1 ↦ ?_⟩
  have hle := hmin w (fun t : ℝ ↦ t) hw (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_id)
    hdom h0 h1 rfl rfl hC0 hC1 (fun _ _ ↦ by simpa) (fun _ _ _ ↦ by simp [hδ])
  rwa [S.resistanceParametric_graph] at hle

private lemma deriv_eq_of_ev_within {wt u : ℝ → ℝ} {s : Set ℝ} {v : ℝ}
    (hs : UniqueDiffWithinAt ℝ s v) (hdwt : DifferentiableAt ℝ wt v)
    (hdu : DifferentiableAt ℝ u v) (hev : wt =ᶠ[𝓝[s] v] u) (hv : wt v = u v) :
    deriv wt v = deriv u v :=
  (hdwt.hasDerivAt.hasDerivWithinAt.derivWithin hs).symm.trans
    ((hdu.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq hev hv).derivWithin hs)

/-- Restricting a piecewise-`C¹` graph weak local minimizer to the left `C¹` piece `[v₀, v_c]`
yields a `C¹` weak local minimizer on `[v₀, v_c]`. -/
theorem IsWeakPiecewiseGraphLocalMinOn.isWeakLocalMinOn_left {u : ℝ → ℝ} {v₀ v_c v₁ : ℝ}
    (hmin : S.IsWeakPiecewiseGraphLocalMinOn u v₀ v₁) (hv₀c : v₀ < v_c) (hvc₁ : v_c < v₁)
    (huL : ContDiffOn ℝ 1 u (Icc v₀ v_c)) (huR : ContDiffOn ℝ 1 u (Icc v_c v₁))
    (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) : S.IsWeakLocalMinOn u v₀ v_c := by
  obtain ⟨δ, hδ, hmin⟩ := S.isWeakPiecewiseGraphLocalMinOn_iff.mp hmin
  refine S.isWeakLocalMinOn_iff.mpr ⟨δ, hδ, fun w hw hw_dom hw0 hwc hC0 hC1 ↦ ?_⟩
  let wt : ℝ → ℝ := fun v ↦ if v ≤ v_c then w v else u v
  have hwt_pw : TauCeti.IsPiecewiseC1On wt v₀ v₁ :=
    (TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hv₀c.le])).if_le
      (TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hvc₁.le])) hv₀c.le hvc₁.le hwc
  have hwt_dom : ∀ v ∈ Icc v₀ v₁, wt v ∈ S.radialDomain := fun v hv ↦ by
    dsimp [wt]; split_ifs with hle; exacts [hw_dom v ⟨hv.1, hle⟩, hdom v hv]
  have hwt_C0 : ∀ v ∈ Icc v₀ v₁, |wt v - u v| < δ := fun v hv ↦ by
    dsimp [wt]; split_ifs with hle; exacts [hC0 v ⟨hv.1, hle⟩, by simpa using hδ]
  have hwt_C1 : ∀ v ∈ Ioo v₀ v₁, DifferentiableAt ℝ wt v → DifferentiableAt ℝ u v →
      |deriv wt v - deriv u v| < δ := fun v hv hdwt hdu ↦ by
    rcases lt_or_ge v v_c with hlt | hge
    · have hev : wt =ᶠ[𝓝 v] w := by filter_upwards [gt_mem_nhds hlt] with t ht; simp [wt, ht.le]
      have hnb := Icc_mem_nhds hv.1 hlt
      rw [hev.deriv_eq, ← derivWithin_of_mem_nhds hnb, ← derivWithin_of_mem_nhds hnb]
      exact hC1 v ⟨hv.1.le, hlt.le⟩
    · have hev : wt =ᶠ[𝓝[Ioi v] v] u := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : v < t)
        simp [wt, not_le.mpr (hge.trans_lt ht)]
      have hwt_v : wt v = u v := by
        rcases hge.eq_or_lt with rfl | hgt <;> simp [wt, not_le.mpr, *]
      simpa [deriv_eq_of_ev_within (uniqueDiffWithinAt_Ioi v) hdwt hdu hev hwt_v] using hδ
  have hle := hmin wt hwt_pw hwt_dom (by simp [wt, hv₀c.le, hw0])
    (by simp [wt, not_le.mpr hvc₁]) hwt_C0 hwt_C1
  rw [S.resistance_split (isPiecewiseC1On_join hv₀c.le hvc₁.le huL huR) hdom hv₀c.le hvc₁.le,
    S.resistance_split hwt_pw hwt_dom hv₀c.le hvc₁.le,
    S.resistance_congr (fun v hv ↦ by simp [wt, hv.2] : EqOn wt w _) hv₀c.le,
    S.resistance_congr (fun v hv ↦ by
      rcases hv.1.eq_or_lt with rfl | hlt <;> simp [wt, not_le.mpr, *] :
      EqOn wt u _) hvc₁.le] at hle
  linarith

/-- Restricting a piecewise-`C¹` graph weak local minimizer to the right `C¹` piece `[v_c, v₁]`
yields a `C¹` weak local minimizer on `[v_c, v₁]`. -/
theorem IsWeakPiecewiseGraphLocalMinOn.isWeakLocalMinOn_right {u : ℝ → ℝ} {v₀ v_c v₁ : ℝ}
    (hmin : S.IsWeakPiecewiseGraphLocalMinOn u v₀ v₁) (hv₀c : v₀ < v_c) (hvc₁ : v_c < v₁)
    (huL : ContDiffOn ℝ 1 u (Icc v₀ v_c)) (huR : ContDiffOn ℝ 1 u (Icc v_c v₁))
    (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) : S.IsWeakLocalMinOn u v_c v₁ := by
  obtain ⟨δ, hδ, hmin⟩ := S.isWeakPiecewiseGraphLocalMinOn_iff.mp hmin
  refine S.isWeakLocalMinOn_iff.mpr ⟨δ, hδ, fun w hw hw_dom hwc hw1 hC0 hC1 ↦ ?_⟩
  let wt : ℝ → ℝ := fun v ↦ if v ≤ v_c then u v else w v
  have hwt_pw : TauCeti.IsPiecewiseC1On wt v₀ v₁ :=
    (TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hv₀c.le])).if_le
      (TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hvc₁.le]))
      hv₀c.le hvc₁.le hwc.symm
  have hwt_dom : ∀ v ∈ Icc v₀ v₁, wt v ∈ S.radialDomain := fun v hv ↦ by
    dsimp [wt]; split_ifs with hle; exacts [hdom v hv, hw_dom v ⟨le_of_not_ge hle, hv.2⟩]
  have hwt_C0 : ∀ v ∈ Icc v₀ v₁, |wt v - u v| < δ := fun v hv ↦ by
    dsimp [wt]; split_ifs with hle; exacts [by simpa using hδ, hC0 v ⟨le_of_not_ge hle, hv.2⟩]
  have hwt_C1 : ∀ v ∈ Ioo v₀ v₁, DifferentiableAt ℝ wt v → DifferentiableAt ℝ u v →
      |deriv wt v - deriv u v| < δ := fun v hv hdwt hdu ↦ by
    rcases le_or_gt v v_c with hle | hgt
    · have hev : wt =ᶠ[𝓝[Iio v] v] u := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t < v); simp [wt, ht.le.trans hle]
      simpa [deriv_eq_of_ev_within (uniqueDiffWithinAt_Iio v) hdwt hdu hev
        (by simp [wt, hle])] using hδ
    · have hev : wt =ᶠ[𝓝 v] w := by
        filter_upwards [lt_mem_nhds hgt] with t ht; simp [wt, not_le.mpr ht]
      have hnb := Icc_mem_nhds hgt hv.2
      rw [hev.deriv_eq, ← derivWithin_of_mem_nhds hnb, ← derivWithin_of_mem_nhds hnb]
      exact hC1 v ⟨hgt.le, hv.2.le⟩
  have hle := hmin wt hwt_pw hwt_dom (by simp [wt, hv₀c.le])
    (by simp [wt, not_le.mpr hvc₁, hw1]) hwt_C0 hwt_C1
  rw [S.resistance_split (isPiecewiseC1On_join hv₀c.le hvc₁.le huL huR) hdom hv₀c.le hvc₁.le,
    S.resistance_split hwt_pw hwt_dom hv₀c.le hvc₁.le,
    S.resistance_congr (fun v hv ↦ by simp [wt, hv.2] : EqOn wt u _) hv₀c.le,
    S.resistance_congr (fun v hv ↦ by
      rcases hv.1.eq_or_lt with rfl | hlt <;> simp [wt, not_le.mpr, *] :
      EqOn wt w _) hvc₁.le] at hle
  linarith

end PiecewiseLocalMinDot

/-! ### Weierstrass–Erdmann corner conditions and absence of corners (Theorem 5.1, Cor 5.2) -/

section WeierstrassErdmann

variable (S : GeodesicSurface)

private def tentBump (v_c r t : ℝ) : ℝ := max 0 (r - |t - v_c|)

private lemma lipschitz_tentBump (v_c r : ℝ) : LipschitzWith 1 (tentBump v_c r) := by
  intro x y; rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  dsimp [tentBump]; rw [Real.dist_eq, Real.dist_eq, max_comm 0, max_comm 0]
  calc |max (r - |x - v_c|) 0 - max (r - |y - v_c|) 0|
      ≤ |(r - |x - v_c|) - (r - |y - v_c|)| := abs_max_sub_max_le_abs _ _ _
    _ = abs (|y - v_c| - |x - v_c|) := by rw [sub_sub_sub_cancel_left]
    _ ≤ |(y - v_c) - (x - v_c)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |x - y| := by rw [show (y - v_c) - (x - v_c) = -(x - y) by ring, abs_neg]

private lemma tentBump_deriv_bounds (v_c r t : ℝ) : |deriv (tentBump v_c r) t| ≤ 1 := by
  simpa only [Real.norm_eq_abs, NNReal.coe_one] using
    norm_deriv_le_of_lipschitz (lipschitz_tentBump v_c r)

private lemma tentBump_eq_piecewise {v_c r : ℝ} (hr : 0 < r) (t : ℝ) :
    tentBump v_c r t = if t ≤ v_c - r then 0 else if t ≤ v_c then t - (v_c - r)
      else if t ≤ v_c + r then (v_c + r) - t else 0 := by
  dsimp [tentBump]; split_ifs with h1 h2 h3
  · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]

private lemma tentBump_mul_lt {v_c r ε η t : ℝ} (hr : 0 < r) (hε : |ε| * r < η) :
    |ε * tentBump v_c r t| < η := by
  have hb : 0 ≤ tentBump v_c r t ∧ tentBump v_c r t ≤ r :=
    ⟨le_max_left _ _, max_le hr.le (by linarith [abs_nonneg (t - v_c)])⟩
  rw [abs_mul, abs_of_nonneg hb.1]
  exact (mul_le_mul_of_nonneg_left hb.2 (abs_nonneg _)).trans_lt hε

private lemma tentBump_eq_zero_ends {v₀ v_c v₁ r : ℝ} (hr : 0 < r) (h1 : v₀ < v_c - r)
    (h2 : v_c + r < v₁) : tentBump v_c r v₀ = 0 ∧ tentBump v_c r v₁ = 0 :=
  ⟨by rw [tentBump_eq_piecewise hr, ite_eq_left h1.le], by
    rw [tentBump_eq_piecewise hr, ite_eq_right (not_le.mpr (by linarith)),
      ite_eq_right (not_le.mpr (by linarith)), ite_eq_right (not_le.mpr h2)]⟩

private lemma isPiecewiseC1On_tentBump {v₀ v_c v₁ r : ℝ} (hr : 0 < r)
    (h1 : v₀ < v_c - r) (h2 : v_c + r < v₁) : TauCeti.IsPiecewiseC1On (tentBump v_c r) v₀ v₁ := by
  rw [funext (tentBump_eq_piecewise hr)]
  exact (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const).if_le
    ((TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiffOn_id.sub contDiffOn_const)).if_le
      ((TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiffOn_const.sub contDiffOn_id)).if_le
        (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const) (by linarith) h2.le (by simp))
      (by linarith) (by linarith) (by simp [show v_c ≤ v_c + r by linarith]))
    h1.le (by linarith) (by simp [show v_c - r ≤ v_c by linarith])

private lemma eq_zero_of_linear_add_sq {Δ C εmax : ℝ} (hεmax : 0 < εmax) (hC : 0 < C)
    (hineq : ∀ ε : ℝ, |ε| < εmax → 0 ≤ ε * Δ + C * ε ^ 2) : Δ = 0 := by
  by_contra hne
  let s : ℝ := if 0 < Δ then -1 else 1
  let r : ℝ := min (εmax / 2) (|Δ| / (2 * C))
  have hr : 0 < r := lt_min (half_pos hεmax) (div_pos (abs_pos.mpr hne) (by positivity))
  have h0 := hineq (s * r) (by
    rw [abs_mul, show |s| = 1 by dsimp [s]; split_ifs <;> norm_num, one_mul, abs_of_pos hr]
    linarith [min_le_left (εmax / 2) (|Δ| / (2 * C))])
  have hsΔ : s * Δ = -|Δ| := by
    dsimp [s]; split_ifs with hp
    · rw [abs_of_pos hp]; ring
    · rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt hp) hne)]; ring
  have hs2 : (s * r) ^ 2 = r ^ 2 := by dsimp [s]; split_ifs <;> ring
  have hCr : C * r ≤ |Δ| / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq (by field_simp [hC.ne'])
  rw [mul_right_comm, hsΔ, hs2] at h0; nlinarith [abs_pos.mpr hne]

private lemma tentBump_pert_deriv_le {f : ℝ → ℝ} {v_c r ε t : ℝ} (hdf : DifferentiableAt ℝ f t)
    (hdg : DifferentiableAt ℝ (fun x ↦ f x + ε * tentBump v_c r x) t) :
    |deriv (fun x ↦ f x + ε * tentBump v_c r x) t - deriv f t| ≤ |ε| := by
  by_cases hε0 : ε = 0; · simp [hε0]
  have hdt : DifferentiableAt ℝ (tentBump v_c r) t := by
    rw [show tentBump v_c r = fun x ↦ ε⁻¹ * ((f x + ε * tentBump v_c r x) - f x) from
      funext fun x ↦ by field_simp [hε0]; ring]
    exact (hdg.sub hdf).const_mul ε⁻¹
  rw [(hdf.hasDerivAt.fun_add (hdt.hasDerivAt.const_mul ε)).deriv, add_sub_cancel_left, abs_mul]
  exact (mul_le_mul_of_nonneg_left (tentBump_deriv_bounds v_c r t) (abs_nonneg _)).trans_eq
    (mul_one _)

private lemma integral_sub_const_abs_le {f : ℝ → ℝ} {a b v_c d : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hball : ∀ x ∈ Icc a b, |f x - f v_c| ≤ d) :
    |∫ v in a..b, (f v - f v_c)| ≤ (b - a) * d := by
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun v ↦ f v - f v_c) hab
  have h2 := intervalIntegral.integral_mono_on (μ := volume) hab
    ((hf.intervalIntegrable_of_Icc (μ := volume) hab).sub intervalIntegrable_const).abs
    intervalIntegrable_const hball
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2; exact h1.trans h2

private lemma eq_of_symmetric_avg_eq {fL fR : ℝ → ℝ} {v₀ v_c v₁ : ℝ}
    (hv₀c : v₀ < v_c) (hvc₁ : v_c < v₁)
    (hfL : ContinuousOn fL (Icc v₀ v_c)) (hfR : ContinuousOn fR (Icc v_c v₁))
    (heq : ∀ r > 0, v₀ < v_c - r → v_c + r < v₁ →
      ∫ v in (v_c - r)..v_c, fL v = ∫ v in v_c..(v_c + r), fR v) : fL v_c = fR v_c := by
  by_contra hne; let d := |fL v_c - fR v_c|; have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨rL, hrL, hballL⟩ := Metric.continuousWithinAt_iff.mp
    (hfL v_c ⟨hv₀c.le, le_rfl⟩) (d / 4) (by positivity)
  obtain ⟨rR, hrR, hballR⟩ := Metric.continuousWithinAt_iff.mp
    (hfR v_c ⟨le_rfl, hvc₁.le⟩) (d / 4) (by positivity)
  let r : ℝ := min (min (rL / 2) (rR / 2)) (min ((v_c - v₀) / 2) ((v₁ - v_c) / 2))
  have hr : 0 < r := lt_min (lt_min (half_pos hrL) (half_pos hrR))
    (lt_min (half_pos (sub_pos.mpr hv₀c)) (half_pos (sub_pos.mpr hvc₁)))
  have hrL2 : r ≤ rL / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hrR2 : r ≤ rR / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr1 : v₀ < v_c - r := by
    have : r ≤ (v_c - v₀) / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hr2 : v_c + r < v₁ := by
    have : r ≤ (v₁ - v_c) / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith
  have hfL' := hfL.mono (Icc_subset_Icc hr1.le le_rfl)
  have hfR' := hfR.mono (Icc_subset_Icc le_rfl hr2.le)
  have hbdL := integral_sub_const_abs_le (by linarith) hfL' fun v hm ↦
    (hballL ⟨hr1.le.trans hm.1, hm.2⟩
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hm.1, hm.2])).le
  have hbdR := integral_sub_const_abs_le (by linarith) hfR' fun v hm ↦
    (hballR ⟨hm.1, hm.2.trans hr2.le⟩
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hm.1, hm.2])).le
  rw [sub_sub_cancel] at hbdL; rw [add_sub_cancel_left] at hbdR
  have hdiff : r * (fL v_c - fR v_c) =
      (∫ v in v_c..(v_c + r), (fR v - fR v_c)) - (∫ v in (v_c - r)..v_c, (fL v - fL v_c)) := by
    rw [intervalIntegral.integral_sub (hfR'.intervalIntegrable_of_Icc (μ := volume) (by linarith))
        intervalIntegrable_const,
      intervalIntegral.integral_sub (hfL'.intervalIntegrable_of_Icc (μ := volume) (by linarith))
        intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
      heq r hr hr1 hr2]; ring
  have htri := abs_sub (∫ v in v_c..(v_c + r), (fR v - fR v_c))
    (∫ v in (v_c - r)..v_c, (fL v - fL v_c))
  rw [← hdiff, abs_mul, abs_of_pos hr] at htri; nlinarith

private lemma integral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, f t = g t) : ∫ t in a..b, f t = ∫ t in a..b, g t := by
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le hab, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  exact Filter.mem_of_superset
    (compl_mem_ae_iff.mpr ((Set.finite_singleton b).measure_zero volume))
    fun t hne hm ↦ h t ⟨hm.1, lt_of_le_of_ne hm.2 hne⟩

private lemma integral_split_three {φ : ℝ → ℝ} {v₀ a b v₁ : ℝ}
    (ha : v₀ ≤ a) (hab : a ≤ b) (hb : b ≤ v₁) (hi : IntervalIntegrable φ volume v₀ v₁) :
    ∫ t in v₀..v₁, φ t = (∫ t in v₀..a, φ t) + (∫ t in a..b, φ t) + (∫ t in b..v₁, φ t) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub_Icc le_rfl ha (hab.trans hb) hi)
      (intervalIntegrable_sub_Icc ha (hab.trans hb) le_rfl hi),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub_Icc ha hab hb hi)
      (intervalIntegrable_sub_Icc (ha.trans hab) hb le_rfl hi), add_assoc]

private lemma integral_split_four {φ : ℝ → ℝ} {v₀ v_c v₁ r : ℝ} (hr : 0 < r)
    (hr1 : v₀ < v_c - r) (hr2 : v_c + r < v₁) (hi : IntervalIntegrable φ volume v₀ v₁)
    (h1 : ∫ t in v₀..(v_c - r), φ t = 0) (h4 : ∫ t in (v_c + r)..v₁, φ t = 0) :
    ∫ t in v₀..v₁, φ t = (∫ t in (v_c - r)..v_c, φ t) + (∫ t in v_c..(v_c + r), φ t) := by
  have hsp := integral_split_three hr1.le (by linarith : v_c - r ≤ v_c + r) hr2.le hi
  have hmid : ∫ t in (v_c - r)..(v_c + r), φ t =
      (∫ t in (v_c - r)..v_c, φ t) + (∫ t in v_c..(v_c + r), φ t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub_Icc hr1.le (by linarith) (by linarith) hi)
      (intervalIntegrable_sub_Icc (by linarith) (by linarith) hr2.le hi)).symm
  linarith

private lemma mul_lt_of_abs_lt_div_add_one {ε r η : ℝ} (hr : 0 < r)
    (hε : |ε| < η / (r + 1)) : |ε| * r < η :=
  ((mul_le_mul_of_nonneg_left (by linarith : r ≤ r + 1) (abs_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right hε (by positivity))).trans_eq (div_mul_cancel₀ _ (by positivity))

private lemma potentialIntegrand_quad_bound {M a s : ℝ} (hM : 0 < M) (ha : |a| ≤ M)
    (hs : |s| ≤ 1) :
    potentialIntegrand (a + s) - potentialIntegrand a ≤
      s * (-2 * a / (1 + a ^ 2) ^ 2) + (3 * M ^ 2 + 2 * M + 1) * s ^ 2 := by
  have hd1 : 1 + (a + s) ^ 2 ≠ 0 := by positivity
  have hd2 : 1 + a ^ 2 ≠ 0 := by positivity
  have h1 : potentialIntegrand (a + s) - potentialIntegrand a - s * (-2 * a / (1 + a ^ 2) ^ 2) =
      s ^ 2 * (3 * a ^ 2 + 2 * a * s - 1) / ((1 + (a + s) ^ 2) * (1 + a ^ 2) ^ 2) := by
    simp only [potentialIntegrand_apply]; field_simp [hd1, hd2]; ring
  have ha2 : a ^ 2 ≤ M ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have has : a * s ≤ M := (le_abs_self _).trans
    ((abs_mul a s).trans_le ((mul_le_mul ha hs (abs_nonneg _) hM.le).trans_eq (mul_one M)))
  have hden : 1 ≤ (1 + (a + s) ^ 2) * (1 + a ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (a + s), sq_nonneg a]
  have hpos : 0 ≤ (3 * M ^ 2 + 2 * M + 1) * s ^ 2 := by positivity
  rw [← sub_le_iff_le_add', h1, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left
    (by linarith : 3 * a ^ 2 + 2 * a * s - 1 ≤ 3 * M ^ 2 + 2 * M + 1) (sq_nonneg s),
    mul_le_mul_of_nonneg_left hden hpos]

private lemma paramLagrangian_reparam_quad_bound {M a s : ℝ} (ha : |a| ≤ M) (hs : |s| ≤ 1 / 2) :
    (1 + s) ^ 3 / (a ^ 2 + (1 + s) ^ 2) - 1 / (1 + a ^ 2) ≤
      s * ((1 + 3 * a ^ 2) / (1 + a ^ 2) ^ 2) + 4 * M ^ 2 * (4 * M ^ 2 + 2) * s ^ 2 := by
  have h1s : 1 / 2 ≤ 1 + s := by linarith [(abs_le.mp hs).1]
  have hd1 : a ^ 2 + (1 + s) ^ 2 ≠ 0 := by nlinarith
  have hd2 : 1 + a ^ 2 ≠ 0 := by positivity
  have hid : (1 + s) ^ 3 / (a ^ 2 + (1 + s) ^ 2) - 1 / (1 + a ^ 2) -
      s * ((1 + 3 * a ^ 2) / (1 + a ^ 2) ^ 2) =
      s ^ 2 * a ^ 2 * (3 * a ^ 2 - 1 + s * (a ^ 2 - 1)) /
        ((a ^ 2 + (1 + s) ^ 2) * (1 + a ^ 2) ^ 2) := by field_simp [hd1, hd2]; ring
  have ha2 : a ^ 2 ≤ M ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hden : 1 / 4 ≤ (a ^ 2 + (1 + s) ^ 2) * (1 + a ^ 2) ^ 2 := by
    nlinarith [sq_nonneg a, show 1 / 4 ≤ a ^ 2 + (1 + s) ^ 2 by nlinarith [sq_nonneg a]]
  have hnum : 3 * a ^ 2 - 1 + s * (a ^ 2 - 1) ≤ 4 * M ^ 2 + 2 := by
    have h2 : |a ^ 2 - 1| ≤ M ^ 2 + 1 :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg a), abs_one]; linarith)
    have h3 := (le_abs_self (s * (a ^ 2 - 1))).trans
      ((abs_mul s _).trans_le (mul_le_mul hs h2 (abs_nonneg _) (by norm_num)))
    linarith [sq_nonneg M]
  have h1 : s ^ 2 * a ^ 2 * (3 * a ^ 2 - 1 + s * (a ^ 2 - 1)) ≤
      s ^ 2 * M ^ 2 * (4 * M ^ 2 + 2) :=
    (mul_le_mul_of_nonneg_left hnum (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 (sq_nonneg s)) (by positivity))
  have h2 : 0 ≤ 4 * M ^ 2 * (4 * M ^ 2 + 2) * s ^ 2 := by positivity
  rw [← sub_le_iff_le_add', hid, div_le_iff₀ (by linarith)]; nlinarith

private lemma tentBump_local_derivs {v_c r : ℝ} (hr : 0 < r) :
    (∀ t < v_c - r, tentBump v_c r =ᶠ[𝓝 t] 0) ∧ (∀ t > v_c + r, tentBump v_c r =ᶠ[𝓝 t] 0) ∧
    (∀ t ∈ Ioo (v_c - r) v_c, HasDerivAt (tentBump v_c r) 1 t) ∧
    (∀ t ∈ Ioo v_c (v_c + r), HasDerivAt (tentBump v_c r) (-1) t) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · filter_upwards [gt_mem_nhds ht] with x hx; simp [tentBump_eq_piecewise hr, hx.le]
  · filter_upwards [lt_mem_nhds ht] with x hx
    simp [tentBump_eq_piecewise hr, not_le.mpr (by linarith : v_c - r < x),
      not_le.mpr (by linarith : v_c < x), not_le.mpr hx]
  · exact ((hasDerivAt_id' t).sub_const (v_c - r)).congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      simp [tentBump_eq_piecewise hr, not_le.mpr hx.1, hx.2.le]
  · exact (((hasDerivAt_id' t).const_sub (v_c + r)).congr_deriv (by ring)).congr_of_eventuallyEq
      <| by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
        simp [tentBump_eq_piecewise hr, not_le.mpr (by linarith [hx.1] : v_c - r < x),
          not_le.mpr hx.1, hx.2.le]

private lemma exists_piecewise_potential_bound {S : GeodesicSurface} {u : ℝ → ℝ}
    {v₀ v_c v₁ : ℝ} (hv₀c : v₀ < v_c) (hvc₁ : v_c < v₁)
    (huL : ContDiffOn ℝ 1 u (Icc v₀ v_c)) (huR : ContDiffOn ℝ 1 u (Icc v_c v₁))
    (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain) :
    let y := S.radialPotential (u v₀) ∘ u
    let yL' := derivWithin y (Icc v₀ v_c); let yR' := derivWithin y (Icc v_c v₁)
    ∃ M > 0, TauCeti.IsPiecewiseC1On u v₀ v₁ ∧ TauCeti.IsPiecewiseC1On y v₀ v₁ ∧
      ContDiffOn ℝ 1 y (Icc v₀ v_c) ∧ ContDiffOn ℝ 1 y (Icc v_c v₁) ∧
      ContinuousOn yL' (Icc v₀ v_c) ∧ ContinuousOn yR' (Icc v_c v₁) ∧
      (yL' v_c = derivWithin u (Icc v₀ v_c) v_c / S.warping (u v_c)) ∧
      (yR' v_c = derivWithin u (Icc v_c v₁) v_c / S.warping (u v_c)) ∧
      (S.resistance u v₀ v₁ = ∫ v in v₀..v₁, potentialIntegrand (deriv y v)) ∧
      IntervalIntegrable (fun v ↦ potentialIntegrand (deriv y v)) volume v₀ v₁ ∧
      (∀ t ∈ Icc v₀ v_c, |yL' t| ≤ M) ∧ (∀ t ∈ Icc v_c v₁, |yR' t| ≤ M) := by
  have hv : v₀ < v₁ := hv₀c.trans hvc₁
  let u₀ := u v₀; have hu₀ : u₀ ∈ S.radialDomain := hdom v₀ ⟨le_rfl, hv.le⟩
  have huvc : u v_c ∈ S.radialDomain := hdom v_c ⟨hv₀c.le, hvc₁.le⟩
  let y := S.radialPotential u₀ ∘ u
  have hu_pw := isPiecewiseC1On_join hv₀c.le hvc₁.le huL huR
  have hy_pw := S.isPiecewiseC1On_radialPotential_comp hv.le hu_pw hu₀ hdom
  have hyL : ContDiffOn ℝ 1 y (Icc v₀ v_c) :=
    ((S.contDiffOn_radialPotential hu₀).of_le (by simp)).comp huL
      fun v hm ↦ hdom v ⟨hm.1, hm.2.trans hvc₁.le⟩
  have hyR : ContDiffOn ℝ 1 y (Icc v_c v₁) :=
    ((S.contDiffOn_radialPotential hu₀).of_le (by simp)).comp huR
      fun v hm ↦ hdom v ⟨hv₀c.le.trans hm.1, hm.2⟩
  have hsL := uniqueDiffOn_Icc hv₀c; have hsR := uniqueDiffOn_Icc hvc₁
  let yL' := derivWithin y (Icc v₀ v_c); let yR' := derivWithin y (Icc v_c v₁)
  have hyL'_c : ContinuousOn yL' (Icc v₀ v_c) := hyL.continuousOn_derivWithin hsL le_rfl
  have hyR'_c : ContinuousOn yR' (Icc v_c v₁) := hyR.continuousOn_derivWithin hsR le_rfl
  obtain ⟨vML, _, hML⟩ := isCompact_Icc.exists_isMaxOn ⟨v₀, left_mem_Icc.mpr hv₀c.le⟩ hyL'_c.abs
  obtain ⟨vMR, _, hMR⟩ := isCompact_Icc.exists_isMaxOn ⟨v_c, left_mem_Icc.mpr hvc₁.le⟩ hyR'_c.abs
  let M : ℝ := max |yL' vML| |yR' vMR| + 1
  have hpy : yL' v_c = derivWithin u (Icc v₀ v_c) v_c / S.warping (u v_c) := by
    simpa only [yL', y, div_eq_inv_mul] using
      ((S.hasDerivAt_radialPotential hu₀ huvc).comp_hasDerivWithinAt v_c
        (huL.differentiableOn one_ne_zero v_c ⟨hv₀c.le, le_rfl⟩).hasDerivWithinAt).derivWithin
          (hsL v_c ⟨hv₀c.le, le_rfl⟩)
  have hqy : yR' v_c = derivWithin u (Icc v_c v₁) v_c / S.warping (u v_c) := by
    simpa only [yR', y, div_eq_inv_mul] using
      ((S.hasDerivAt_radialPotential hu₀ huvc).comp_hasDerivWithinAt v_c
        (huR.differentiableOn one_ne_zero v_c ⟨le_rfl, hvc₁.le⟩).hasDerivWithinAt).derivWithin
          (hsR v_c ⟨le_rfl, hvc₁.le⟩)
  have hres_u : S.resistance u v₀ v₁ = ∫ v in v₀..v₁, potentialIntegrand (deriv y v) := by
    simpa only [potentialIntegrand_apply] using
      S.resistance_eq_potential_integral hv.le hu_pw hu₀ hdom
  exact ⟨M, by positivity, hu_pw, hy_pw, hyL, hyR, hyL'_c, hyR'_c, hpy, hqy, hres_u,
    GeodesicSurface.intervalIntegrable_potentialIntegrand_pw hy_pw,
    fun t ht ↦ (hML ht).trans (by linarith [le_max_left |yL' vML| |yR' vMR|]),
    fun t ht ↦ (hMR ht).trans (by linarith [le_max_right |yL' vML| |yR' vMR|])⟩

private lemma eq_of_symm_quad_var {F yL' yR' : ℝ → ℝ} {v₀ v_c v₁ K : ℝ}
    (hv₀c : v₀ < v_c) (hvc₁ : v_c < v₁) (hK : 0 < K)
    (hF : Continuous F) (hyL' : ContinuousOn yL' (Icc v₀ v_c))
    (hyR' : ContinuousOn yR' (Icc v_c v₁))
    (hvar : ∀ r > 0, v₀ < v_c - r → v_c + r < v₁ → ∃ εmax > 0, ∀ ε : ℝ, |ε| < εmax →
      ∃ ψL ψR : ℝ → ℝ, IntervalIntegrable ψL volume (v_c - r) v_c ∧
        IntervalIntegrable ψR volume v_c (v_c + r) ∧
        0 ≤ (∫ v in (v_c - r)..v_c, ψL v) + (∫ v in v_c..(v_c + r), ψR v) ∧
        (∀ v ∈ Icc (v_c - r) v_c, ψL v ≤ ε * F (yL' v) + K * ε ^ 2) ∧
        (∀ v ∈ Icc v_c (v_c + r), ψR v ≤ -ε * F (yR' v) + K * ε ^ 2)) :
    F (yL' v_c) = F (yR' v_c) := by
  refine eq_of_symmetric_avg_eq hv₀c hvc₁
    (hF.comp_continuousOn hyL' : ContinuousOn (fun v ↦ F (yL' v)) _)
    (hF.comp_continuousOn hyR' : ContinuousOn (fun v ↦ F (yR' v)) _) fun r hr hr1 hr2 ↦ ?_
  dsimp only [Function.comp_apply]; refine sub_eq_zero.mp ?_
  obtain ⟨εmax, hεmax, hquad⟩ := hvar r hr hr1 hr2
  refine eq_zero_of_linear_add_sq hεmax (by positivity : 0 < 2 * r * K) fun ε hε ↦ ?_
  obtain ⟨ψL, ψR, hiψL, hiψR, hnonneg, hbdL, hbdR⟩ := hquad ε hε
  have hintL := ((hF.comp_continuousOn hyL').mono
    (Icc_subset_Icc hr1.le le_rfl)).intervalIntegrable_of_Icc (μ := volume) (by linarith)
  have hintR := ((hF.comp_continuousOn hyR').mono
    (Icc_subset_Icc le_rfl hr2.le)).intervalIntegrable_of_Icc (μ := volume) (by linarith)
  have hL := (intervalIntegral.integral_mono_on (by linarith : v_c - r ≤ v_c) hiψL
    ((hintL.const_mul ε).add intervalIntegrable_const) hbdL).trans_eq (by
      rw [intervalIntegral.integral_add (hintL.const_mul ε) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul])
  have hR := (intervalIntegral.integral_mono_on (by linarith : v_c ≤ v_c + r) hiψR
    ((hintR.const_mul (-ε)).add intervalIntegrable_const) hbdR).trans_eq (by
      rw [intervalIntegral.integral_add (hintR.const_mul (-ε)) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul])
  dsimp only [Function.comp_apply] at hL hR; linarith

/-- **Momentum continuity for vertical piecewise-`C¹` graph local minimizers.** If `u` is `C¹`
on `[v₀, v_c]` and `[v_c, v₁]` (`v₀ < v_c < v₁`), maps `[v₀, v₁]` into `S.radialDomain`, and is
a vertical piecewise-`C¹` weak local minimizer on `[v₀, v₁]`, then `S.graphMomentum` agrees
across `v_c`. -/
theorem graphMomentum_eq_of_isPiecewiseWeakLocalMin {u : ℝ → ℝ} {v₀ v_c v₁ : ℝ}
    (hv₀c : v₀ < v_c) (hvc₁ : v_c < v₁)
    (huL : ContDiffOn ℝ 1 u (Icc v₀ v_c)) (huR : ContDiffOn ℝ 1 u (Icc v_c v₁))
    (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain)
    (hmin : S.IsWeakPiecewiseGraphLocalMinOn u v₀ v₁) :
    S.graphMomentum (u v_c) (derivWithin u (Icc v₀ v_c) v_c) =
      S.graphMomentum (u v_c) (derivWithin u (Icc v_c v₁) v_c) := by
  have hv : v₀ < v₁ := hv₀c.trans hvc₁
  let u₀ := u v₀; have hu₀ : u₀ ∈ S.radialDomain := hdom v₀ ⟨le_rfl, hv.le⟩
  have huvc : u v_c ∈ S.radialDomain := hdom v_c ⟨hv₀c.le, hvc₁.le⟩
  let y := S.radialPotential u₀ ∘ u
  let yL' := derivWithin y (Icc v₀ v_c); let yR' := derivWithin y (Icc v_c v₁)
  have hsL := uniqueDiffOn_Icc hv₀c; have hsR := uniqueDiffOn_Icc hvc₁
  obtain ⟨M, hM, hu_pw, hy_pw, hyL, hyR, hyL'_c, hyR'_c, hpy, hqy, hres_u, hiy, hML', hMR'⟩ :=
    exists_piecewise_potential_bound hv₀c hvc₁ huL huR hdom
  obtain ⟨δ, hδ, hmin⟩ := S.isWeakPiecewiseGraphLocalMinOn_iff.mp hmin
  have hf := S.warping_ne_zero huvc
  obtain ⟨η, hη, hpull⟩ := S.exists_pullback_nbhd_of_potential hv
    (by simpa only [uIcc_of_le hv.le] using hu_pw.continuousOn) hdom hδ hM
  let g' : ℝ → ℝ := fun a ↦ -2 * a / (1 + a ^ 2) ^ 2
  have hg'_c : Continuous g' := (continuous_const.mul continuous_id).div
    ((continuous_const.add (continuous_id.pow 2)).pow 2) fun _ ↦ by positivity
  have hmom_y : g' (yL' v_c) = g' (yR' v_c) := by
    refine eq_of_symm_quad_var hv₀c hvc₁ (by positivity : 0 < 3 * M ^ 2 + 2 * M + 1) hg'_c
      hyL'_c hyR'_c fun r hr hr1 hr2 ↦ ?_
    obtain ⟨htL0, htR0, hdtL, hdtR⟩ := tentBump_local_derivs hr
    refine ⟨min 1 (min (η / (r + 1)) η),
      lt_min one_pos (lt_min (by positivity) hη), fun ε hε ↦ ?_⟩
    have hε1 : |ε| ≤ 1 := (hε.trans_le (min_le_left _ _)).le
    have hεη : |ε| < η := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hεr : |ε| * r < η :=
      mul_lt_of_abs_lt_div_add_one hr (hε.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    let z : ℝ → ℝ := fun v ↦ y v + ε * tentBump v_c r v
    have hz_pw : TauCeti.IsPiecewiseC1On z v₀ v₁ :=
      hy_pw.add ((isPiecewiseC1On_tentBump hr hr1 hr2).const_smul ε)
    have hz_C0 : ∀ v ∈ Icc v₀ v₁, |z v - y v| < η := fun v _ ↦ by
      rw [show z v - y v = ε * tentBump v_c r v by dsimp [z]; ring]; exact tentBump_mul_lt hr hεr
    obtain ⟨hz_U, hw_dom, hw_C0, hw_dC1⟩ := hpull z hz_C0
    let w := S.invRadialPotential u₀ ∘ z
    have hw_pw : TauCeti.IsPiecewiseC1On w v₀ v₁ :=
      ((S.contDiffOn_invRadialPotential hu₀).of_le (by simp)).comp_isPiecewiseC1On hz_pw
        (by rw [uIcc_of_le hv.le]; exact hz_U)
    obtain ⟨ht0, ht1⟩ := tentBump_eq_zero_ends hr hr1 hr2
    have hw_C1 : ∀ v ∈ Ioo v₀ v₁, DifferentiableAt ℝ w v → DifferentiableAt ℝ u v →
        |deriv w v - deriv u v| < δ := fun v hm hdw hdu ↦ by
      have hm' := Ioo_subset_Icc_self hm
      have hdy := (S.hasDerivAt_radialPotential hu₀ (hdom v hm')).differentiableAt.comp v hdu
      have hdz : DifferentiableAt ℝ z v :=
        ((S.hasDerivAt_radialPotential hu₀ (hw_dom v hm')).differentiableAt.comp v
          hdw).congr_of_eventuallyEq <| by
          filter_upwards [Icc_mem_nhds hm.1 hm.2] with t ht
          exact (S.radialPotential_invRadialPotential (hz_U t ht)).symm
      have hdw_eq :=
        ((S.hasDerivAt_invRadialPotential hu₀ (hz_U v hm')).comp v hdz.hasDerivAt).deriv
      have hdu_eq : deriv u v = S.warping (u v) * deriv y v := by
        rw [S.deriv_radialPotential_comp hu₀ (hdom v hm') hdu,
          mul_div_cancel₀ _ (S.warping_ne_zero (hdom v hm'))]
      rw [hdw_eq, hdu_eq]
      refine hw_dC1 v hm' _ _ ((tentBump_pert_deriv_le hdy hdz).trans_lt hεη) ?_
      rcases le_or_gt v v_c with hle | hgt
      · rw [← (hdy.hasDerivAt.hasDerivWithinAt (s := Icc v₀ v_c)).derivWithin
          (hsL v ⟨hm.1.le, hle⟩)]; exact hML' v ⟨hm.1.le, hle⟩
      · rw [← (hdy.hasDerivAt.hasDerivWithinAt (s := Icc v_c v₁)).derivWithin
          (hsR v ⟨hgt.le, hm.2.le⟩)]; exact hMR' v ⟨hgt.le, hm.2.le⟩
    have hw0 : w v₀ = u v₀ := by
      simpa only [w, z, ht0, mul_zero, add_zero, Function.comp_apply, y] using
        S.invRadialPotential_radialPotential hu₀ hu₀
    have hw1 : w v₁ = u v₁ := by
      simpa only [w, z, ht1, mul_zero, add_zero, Function.comp_apply, y] using
        S.invRadialPotential_radialPotential hu₀ (hdom v₁ ⟨hv.le, le_rfl⟩)
    have hmin_w := hmin w hw_pw hw_dom hw0 hw1 hw_C0 hw_C1
    have hsplit : S.resistance w v₀ v₁ - S.resistance u v₀ v₁ =
        (∫ v in (v_c - r)..v_c,
          (potentialIntegrand (yL' v + ε) - potentialIntegrand (yL' v))) +
        (∫ v in v_c..(v_c + r),
          (potentialIntegrand (yR' v + (-ε)) - potentialIntegrand (yR' v))) := by
      rw [S.resistance_invRadialPotential_comp hu₀ hv.le hz_pw hz_U, hres_u,
        ← intervalIntegral.integral_sub
          (GeodesicSurface.intervalIntegrable_potentialIntegrand_pw hz_pw) hiy,
        integral_split_four hr hr1 hr2
          ((GeodesicSurface.intervalIntegrable_potentialIntegrand_pw hz_pw).sub hiy)]
      · congr 1
        · refine integral_congr_Ioo (by linarith) fun v hIoo ↦ ?_
          have hdy := (hyL.differentiableOn one_ne_zero).differentiableAt
            (Icc_mem_nhds (hr1.trans hIoo.1) hIoo.2)
          rw [show deriv z v = deriv y v + ε by
            simpa only [mul_one] using (hdy.hasDerivAt.fun_add ((hdtL v hIoo).const_mul ε)).deriv,
            ← derivWithin_of_mem_nhds (Icc_mem_nhds (hr1.trans hIoo.1) hIoo.2)]
        · refine integral_congr_Ioo (by linarith) fun v hIoo ↦ ?_
          have hdy := (hyR.differentiableOn one_ne_zero).differentiableAt
            (Icc_mem_nhds hIoo.1 (hIoo.2.trans hr2))
          rw [show deriv z v = deriv y v + (-ε) by
            simpa only [mul_neg, mul_one] using
              (hdy.hasDerivAt.fun_add ((hdtR v hIoo).const_mul ε)).deriv,
            ← derivWithin_of_mem_nhds (Icc_mem_nhds hIoo.1 (hIoo.2.trans hr2))]
      · exact (integral_congr_Ioo hr1.le fun v hm ↦ by
          have heq : z =ᶠ[𝓝 v] y := by filter_upwards [htL0 v hm.2] with t ht; simp [z, ht]
          rw [heq.deriv_eq, sub_self]).trans intervalIntegral.integral_zero
      · exact (integral_congr_Ioo hr2.le fun v hm ↦ by
          have heq : z =ᶠ[𝓝 v] y := by filter_upwards [htR0 v hm.1] with t ht; simp [z, ht]
          rw [heq.deriv_eq, sub_self]).trans intervalIntegral.integral_zero
    have hcψ : ∀ {y' : ℝ → ℝ} {s : Set ℝ} {ε' : ℝ}, ContinuousOn y' s →
        ContinuousOn (fun v ↦ potentialIntegrand (y' v + ε') - potentialIntegrand (y' v)) s :=
      fun hy' ↦ (continuous_potentialIntegrand.comp_continuousOn (hy'.add continuousOn_const)).sub
        (continuous_potentialIntegrand.comp_continuousOn hy')
    refine ⟨_, _,
      ((hcψ hyL'_c).mono (Icc_subset_Icc hr1.le le_rfl)).intervalIntegrable_of_Icc
        (μ := volume) (by linarith),
      ((hcψ (ε' := -ε) hyR'_c).mono (Icc_subset_Icc le_rfl hr2.le)).intervalIntegrable_of_Icc
        (μ := volume) (by linarith),
      by linarith,
      fun v hm ↦ potentialIntegrand_quad_bound hM (hML' v ⟨hr1.le.trans hm.1, hm.2⟩) hε1,
      fun v hm ↦ by
        dsimp only [g', yR', y, u₀]
        exact (potentialIntegrand_quad_bound hM (hMR' v ⟨hm.1, hm.2.trans hr2.le⟩)
          (by rwa [abs_neg])).trans_eq (by ring)⟩
  rw [S.graphMomentum_eq huvc, S.graphMomentum_eq huvc]
  dsimp only [yL', yR'] at hmom_y; rw [hpy, hqy] at hmom_y
  have hgm : ∀ d, -2 * (S.warping (u v_c)) ^ 2 * d / ((S.warping (u v_c)) ^ 2 + d ^ 2) ^ 2 =
      g' (d / S.warping (u v_c)) / S.warping (u v_c) := fun d ↦ by
    have hd : (S.warping (u v_c)) ^ 2 + d ^ 2 ≠ 0 := by positivity
    dsimp [g']; field_simp [hf, hd]
  rw [hgm, hgm, hmom_y]

/-- **Variational derivation of the Weierstrass–Erdmann corner conditions (Theorem 5.1).**
If `u` is `C¹` on `[v₀, v_c]` and `[v_c, v₁]` (`v₀ < v_c < v₁`), maps `[v₀, v₁]` into
`S.radialDomain`, and is a parametric piecewise-`C¹` weak local minimizer on `[v₀, v₁]`, then both
`S.graphMomentum` and `S.graphHamiltonian` agree across `v_c`. -/
theorem weierstrassErdmann_of_isBrokenWeakLocalMin {u : ℝ → ℝ} {v₀ v_c v₁ : ℝ}
    (hv₀c : v₀ < v_c) (hvc₁ : v_c < v₁)
    (huL : ContDiffOn ℝ 1 u (Icc v₀ v_c)) (huR : ContDiffOn ℝ 1 u (Icc v_c v₁))
    (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain)
    (hmin : S.IsBrokenWeakLocalMinOn u v₀ v₁) :
    let p := derivWithin u (Icc v₀ v_c) v_c
    let q := derivWithin u (Icc v_c v₁) v_c
    S.graphMomentum (u v_c) p = S.graphMomentum (u v_c) q ∧
      S.graphHamiltonian (u v_c) p = S.graphHamiltonian (u v_c) q := by
  refine ⟨S.graphMomentum_eq_of_isPiecewiseWeakLocalMin hv₀c hvc₁ huL huR hdom
    hmin.isWeakPiecewiseGraphLocalMinOn, ?_⟩
  have hv : v₀ < v₁ := hv₀c.trans hvc₁
  let u₀ := u v₀; have hu₀ : u₀ ∈ S.radialDomain := hdom v₀ ⟨le_rfl, hv.le⟩
  have huvc : u v_c ∈ S.radialDomain := hdom v_c ⟨hv₀c.le, hvc₁.le⟩
  let y := S.radialPotential u₀ ∘ u
  let yL' := derivWithin y (Icc v₀ v_c); let yR' := derivWithin y (Icc v_c v₁)
  obtain ⟨M, hM, hu_pw, hy_pw, _, _, hyL'_c, hyR'_c, hpy, hqy, hres_u, hiy, hML', hMR'⟩ :=
    exists_piecewise_potential_bound hv₀c hvc₁ huL huR hdom
  obtain ⟨δ, hδ, hmin⟩ := S.isBrokenWeakLocalMinOn_iff.mp hmin
  have hf := S.warping_ne_zero huvc
  let H : ℝ → ℝ := fun a ↦ (1 + 3 * a ^ 2) / (1 + a ^ 2) ^ 2
  have hH_c : Continuous H :=
    (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).div
      ((continuous_const.add (continuous_id.pow 2)).pow 2) fun _ ↦ by positivity
  have hham_y : H (yL' v_c) = H (yR' v_c) := by
    refine eq_of_symm_quad_var hv₀c hvc₁ (by positivity : 0 < 4 * M ^ 2 * (4 * M ^ 2 + 2))
      hH_c hyL'_c hyR'_c fun r hr hr1 hr2 ↦ ?_
    obtain ⟨htL0, htR0, hdtL, hdtR⟩ := tentBump_local_derivs hr
    refine ⟨min (1 / 2) (min (δ / (r + 1)) δ),
      lt_min (by norm_num) (lt_min (by positivity) hδ), fun ε hε ↦ ?_⟩
    have hεhalf : |ε| ≤ 1 / 2 := (hε.trans_le (min_le_left _ _)).le
    let β : ℝ → ℝ := fun t ↦ t + ε * tentBump v_c r t
    have hβ_pw : TauCeti.IsPiecewiseC1On β v₀ v₁ :=
      (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_id).add
        ((isPiecewiseC1On_tentBump hr hr1 hr2).const_smul ε)
    obtain ⟨hβ0, hβ1⟩ := tentBump_eq_zero_ends hr hr1 hr2
    have hεr : |ε| * r < δ :=
      mul_lt_of_abs_lt_div_add_one hr (hε.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hβ_C0 : ∀ t ∈ Icc v₀ v₁, |β t - t| < δ := fun t _ ↦ by
      rw [show β t - t = ε * tentBump v_c r t by dsimp [β]; ring]; exact tentBump_mul_lt hr hεr
    have hβ_dbound : ∀ t, DifferentiableAt ℝ β t → |deriv β t - 1| ≤ |ε| := fun t hdβ ↦ by
      simpa only [deriv_id''] using
        tentBump_pert_deriv_le (hasDerivAt_id' t).differentiableAt hdβ
    have hmin_β := hmin u β hu_pw hβ_pw hdom rfl rfl (by simp [β, hβ0]) (by simp [β, hβ1])
      (fun _ _ ↦ by simpa) (fun _ _ _ _ ↦ by simpa) hβ_C0 fun t _ hdβ ↦
        (hβ_dbound t hdβ).trans_lt (hε.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hres_β : S.resistanceParametric (fun t ↦ (u t, β t)) v₀ v₁ =
        ∫ t in v₀..v₁, (deriv β t) ^ 3 / ((deriv y t) ^ 2 + (deriv β t) ^ 2) := by
      rw [S.resistanceParametric_def]; refine intervalIntegral.integral_congr_ae_restrict ?_
      rw [uIoc_of_le hv.le, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      refine Filter.mem_of_superset (compl_mem_ae_iff.mpr
        ((Set.Finite.insert v_c (Set.finite_singleton v₁)).measure_zero volume)) fun t ht hm ↦ ?_
      have ht1 : t ≠ v_c ∧ t ≠ v₁ :=
        ⟨fun h ↦ ht (h ▸ Set.mem_insert _ _), fun h ↦ ht (h ▸ Set.mem_insert_of_mem _ rfl)⟩
      have hdu : DifferentiableAt ℝ u t := by
        rcases lt_or_gt_of_ne ht1.1 with hlt | hgt
        · exact (huL.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hm.1 hlt)
        · exact (huR.differentiableOn one_ne_zero).differentiableAt
            (Icc_mem_nhds hgt (lt_of_le_of_ne hm.2 ht1.2))
      change S.paramLagrangian (u t) (deriv u t) (deriv β t) = _
      rw [S.paramLagrangian_apply, S.deriv_radialPotential_comp hu₀ (hdom t ⟨hm.1.le, hm.2⟩) hdu]
      field_simp [S.warping_ne_zero (hdom t ⟨hm.1.le, hm.2⟩)]
    have hiβ : IntervalIntegrable
        (fun t ↦ (deriv β t) ^ 3 / ((deriv y t) ^ 2 + (deriv β t) ^ 2)) volume v₀ v₁ := by
      let fβ := hβ_pw.intervalIntegrable_deriv.aestronglyMeasurable_restrict_uIoc
      refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun'
        ((fβ.pow 3).div₀
          ((hy_pw.intervalIntegrable_deriv.aestronglyMeasurable_restrict_uIoc.pow 2).add
            (fβ.pow 2))) ?_
      change ∀ᵐ t ∂volume.restrict (uIoc v₀ v₁),
        ‖(deriv β t) ^ 3 / ((deriv y t) ^ 2 + (deriv β t) ^ 2)‖ ≤ 2
      rw [uIoc_of_le hv.le, ae_restrict_iff' measurableSet_Ioc]
      obtain ⟨pβ, hpβ⟩ := hβ_pw.exists_finset_differentiableAt
      rw [min_eq_left hv.le, max_eq_right hv.le] at hpβ
      refine Filter.mem_of_superset (compl_mem_ae_iff.mpr
        (((Set.finite_singleton v₁).union pβ.finite_toSet).measure_zero volume)) fun t ht hm ↦ ?_
      have hbd := (hβ_dbound t (hpβ t ⟨⟨hm.1, lt_of_le_of_ne hm.2 fun h ↦ ht (Or.inl h)⟩,
        fun h ↦ ht (Or.inr h)⟩)).trans hεhalf
      have hb_pos : 0 < deriv β t := by linarith [(abs_le.mp hbd).1]
      have hb_le : deriv β t ≤ 2 := by linarith [(abs_le.mp hbd).2]
      rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (deriv y t)]
    have hsplit : S.resistanceParametric (fun t ↦ (u t, β t)) v₀ v₁ - S.resistance u v₀ v₁ =
        (∫ t in (v_c - r)..v_c,
          ((1 + ε) ^ 3 / ((yL' t) ^ 2 + (1 + ε) ^ 2) - 1 / (1 + (yL' t) ^ 2))) +
        (∫ t in v_c..(v_c + r),
          ((1 - ε) ^ 3 / ((yR' t) ^ 2 + (1 - ε) ^ 2) - 1 / (1 + (yR' t) ^ 2))) := by
      rw [hres_β, hres_u, ← intervalIntegral.integral_sub hiβ hiy,
        integral_split_four hr hr1 hr2 (hiβ.sub hiy)]
      · congr 1
        · refine integral_congr_Ioo (by linarith) fun t hIoo ↦ ?_
          rw [show deriv β t = 1 + ε by
            simpa only [mul_one] using
              ((hasDerivAt_id' t).fun_add ((hdtL t hIoo).const_mul ε)).deriv,
            ← derivWithin_of_mem_nhds (Icc_mem_nhds (hr1.trans hIoo.1) hIoo.2),
            potentialIntegrand_apply]
        · refine integral_congr_Ioo (by linarith) fun t hIoo ↦ ?_
          rw [show deriv β t = 1 - ε by
            simpa only [mul_neg, mul_one, ← sub_eq_add_neg] using
              ((hasDerivAt_id' t).fun_add ((hdtR t hIoo).const_mul ε)).deriv,
            ← derivWithin_of_mem_nhds (Icc_mem_nhds hIoo.1 (hIoo.2.trans hr2)),
            potentialIntegrand_apply]
      · exact (integral_congr_Ioo hr1.le fun t hm ↦ by
          have heq : β =ᶠ[𝓝 t] id := by filter_upwards [htL0 t hm.2] with x hx; simp [β, hx]
          rw [heq.deriv_eq, deriv_id, potentialIntegrand_apply]; ring).trans
            intervalIntegral.integral_zero
      · exact (integral_congr_Ioo hr2.le fun t hm ↦ by
          have heq : β =ᶠ[𝓝 t] id := by filter_upwards [htR0 t hm.1] with x hx; simp [β, hx]
          rw [heq.deriv_eq, deriv_id, potentialIntegrand_apply]; ring).trans
            intervalIntegral.integral_zero
    have hcψ : ∀ {y' : ℝ → ℝ} {s : Set ℝ} {c : ℝ}, ContinuousOn y' s → 0 < c ^ 2 →
        ContinuousOn (fun t ↦ c ^ 3 / (y' t ^ 2 + c ^ 2) - 1 / (1 + y' t ^ 2)) s :=
      fun hy' hc2 ↦ (continuousOn_const.div ((hy'.pow 2).add continuousOn_const)
          fun _ _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) hc2).ne').sub
        (continuousOn_const.div (continuousOn_const.add (hy'.pow 2))
          fun _ _ ↦ (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne')
    have h1ε : 0 < (1 + ε) ^ 2 := sq_pos_of_pos (by linarith [(abs_le.mp hεhalf).1])
    have h1nε : 0 < (1 - ε) ^ 2 := sq_pos_of_pos (by linarith [(abs_le.mp hεhalf).2])
    refine ⟨_, _,
      ((hcψ hyL'_c h1ε).mono (Icc_subset_Icc hr1.le le_rfl)).intervalIntegrable_of_Icc
        (μ := volume) (by linarith),
      ((hcψ hyR'_c h1nε).mono (Icc_subset_Icc le_rfl hr2.le)).intervalIntegrable_of_Icc
        (μ := volume) (by linarith),
      by linarith,
      fun t ht ↦ paramLagrangian_reparam_quad_bound (hML' t ⟨hr1.le.trans ht.1, ht.2⟩) hεhalf,
      fun t ht ↦ by
        dsimp only [H, yR', y, u₀]; rw [sub_eq_add_neg 1 ε]
        exact (paramLagrangian_reparam_quad_bound (hMR' t ⟨ht.1, ht.2.trans hr2.le⟩)
          (by rwa [abs_neg])).trans_eq (by ring)⟩
  rw [S.graphHamiltonian_eq huvc, S.graphHamiltonian_eq huvc]
  dsimp only [yL', yR'] at hham_y; rw [hpy, hqy] at hham_y
  have hHm : ∀ d, (S.warping (u v_c)) ^ 2 * ((S.warping (u v_c)) ^ 2 + 3 * d ^ 2) /
      ((S.warping (u v_c)) ^ 2 + d ^ 2) ^ 2 = H (d / S.warping (u v_c)) := fun d ↦ by
    have hd : (S.warping (u v_c)) ^ 2 + d ^ 2 ≠ 0 := by positivity
    dsimp [H]; field_simp [hf, hd]
  rw [hHm, hHm, hham_y]

/-- **Ratio equation of Theorem 5.1.** For `u₀ ∈ S.radialDomain`
and nonzero slopes `p ≠ 0`, `q ≠ 0`, equality of the Hamiltonian-to-momentum ratios
`H(u₀, p) / p_u(u₀, p) = H(u₀, q) / p_u(u₀, q)` holds iff
`p = q ∨ p * q = (S.warping u₀) ^ 2 / 3`. -/
theorem weierstrassErdmann_ratio_iff {u₀ p q : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    S.graphHamiltonian u₀ p / S.graphMomentum u₀ p =
      S.graphHamiltonian u₀ q / S.graphMomentum u₀ q ↔
      p = q ∨ p * q = (S.warping u₀) ^ 2 / 3 := by
  rw [S.graphMomentum_eq hu₀, S.graphMomentum_eq hu₀,
    S.graphHamiltonian_eq hu₀, S.graphHamiltonian_eq hu₀]
  set f := S.warping u₀; have hf : f ≠ 0 := S.warping_ne_zero hu₀
  have hrat : ∀ {x : ℝ}, x ≠ 0 → f ^ 2 * (f ^ 2 + 3 * x ^ 2) / (f ^ 2 + x ^ 2) ^ 2 /
      (-2 * f ^ 2 * x / (f ^ 2 + x ^ 2) ^ 2) = -(f ^ 2 + 3 * x ^ 2) / (2 * x) := fun {x} hx ↦ by
    have hxd : f ^ 2 + x ^ 2 ≠ 0 := by positivity
    field_simp [hf, hx, hxd]
  rw [hrat hp, hrat hq]; constructor
  · intro h
    have h1 : (p - q) * (3 * p * q - f ^ 2) = 0 := by field_simp [hp, hq] at h; linarith
    exact (mul_eq_zero.mp h1).imp sub_eq_zero.mp fun h3 ↦ by linarith
  · rintro (rfl | hpq); · rfl
    · rw [show f ^ 2 = 3 * p * q by linarith]; field_simp [hp, hq]; ring

/-- **Exact solution of the full Weierstrass–Erdmann system.** On `S.radialDomain`, for all
`p, q : ℝ`, simultaneous continuity of `graphMomentum` and `graphHamiltonian` holds if and only
if `p = q`. -/
theorem weierstrassErdmann_iff_eq {u₀ p q : ℝ} (hu₀ : u₀ ∈ S.radialDomain) :
    (S.graphMomentum u₀ p = S.graphMomentum u₀ q ∧
        S.graphHamiltonian u₀ p = S.graphHamiltonian u₀ q) ↔ p = q := by
  refine ⟨fun ⟨hmom, hham⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
  rw [S.graphMomentum_eq hu₀, S.graphMomentum_eq hu₀] at hmom
  rw [S.graphHamiltonian_eq hu₀, S.graphHamiltonian_eq hu₀] at hham
  set f := S.warping u₀; have hf2 := S.warping_sq_pos hu₀
  have hp_d : 0 < f ^ 2 + p ^ 2 := by positivity
  have hq_d : 0 < f ^ 2 + q ^ 2 := by positivity
  have hm1 : p * (f ^ 2 + q ^ 2) ^ 2 = q * (f ^ 2 + p ^ 2) ^ 2 := by
    field_simp [hp_d.ne', hq_d.ne'] at hmom; nlinarith
  by_cases hp : p = 0
  · subst hp; simp only [zero_mul] at hm1
    exact ((mul_eq_zero.mp hm1.symm).resolve_right (pow_ne_zero 2 hp_d.ne')).symm
  · by_cases hq : q = 0
    · subst hq; simp only [zero_mul] at hm1
      exact (mul_eq_zero.mp hm1).resolve_right (pow_ne_zero 2 hq_d.ne')
    · have hh1 : (f ^ 2 + 3 * p ^ 2) * (f ^ 2 + q ^ 2) ^ 2 =
          (f ^ 2 + 3 * q ^ 2) * (f ^ 2 + p ^ 2) ^ 2 := by
        field_simp [hp_d.ne', hq_d.ne'] at hham; nlinarith
      have hfac : (p - q) * (3 * p * q - f ^ 2) * (f ^ 2 + p ^ 2) ^ 2 = 0 := by
        linear_combination p * hh1 - (f ^ 2 + 3 * p ^ 2) * hm1
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (pow_ne_zero 2 hp_d.ne'))
        with hsub | h3
      · exact sub_eq_zero.mp hsub
      · have hcube : p * q * (q - p) ^ 3 = 0 := by
          rw [show f ^ 2 = 3 * p * q by linarith] at hm1; linear_combination hm1
        have hqp :=
          eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hcube).resolve_left (mul_ne_zero hp hq))
        linarith

/-- **Smooth `π/3` boundary witness for Theorem 5.1.** At `p = S.warping u₀ / √3`, the product
relation `p * p = (S.warping u₀) ^ 2 / 3` and both Weierstrass–Erdmann equations hold
smoothly. -/
theorem smooth_pi_div_three_satisfies_weierstrassErdmann {u₀ : ℝ} (hu₀ : u₀ ∈ S.radialDomain) :
    let p := S.warping u₀ / √3
    p ≠ 0 ∧ p * p = (S.warping u₀) ^ 2 / 3 ∧
      S.graphMomentum u₀ p = S.graphMomentum u₀ p ∧
      S.graphHamiltonian u₀ p = S.graphHamiltonian u₀ p := by
  dsimp only; have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨div_ne_zero (S.warping_ne_zero hu₀) hs3.ne', ?_, rfl, rfl⟩
  rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- **Algebraic core of Corollary 5.2.** If `p > 0`, `q > 0`, `f^2 ≤ 3 p^2`,
`f^2 ≤ 3 q^2`, and `p * q = f^2 / 3`, then `p = q`. -/
theorem no_positive_corner_of_legendre {f p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hlp : f ^ 2 ≤ 3 * p ^ 2) (hlq : f ^ 2 ≤ 3 * q ^ 2) (hwe : p * q = f ^ 2 / 3) :
    p = q := by
  have hprod : (3 * p ^ 2) * (3 * q ^ 2) = f ^ 2 * f ^ 2 := by
    rw [show (3 * p ^ 2) * (3 * q ^ 2) = (3 * (p * q)) ^ 2 by ring,
      show 3 * (p * q) = f ^ 2 by linarith]; ring
  have hp_eq : 3 * p ^ 2 = f ^ 2 := le_antisymm (by nlinarith) hlp
  have hq_eq : 3 * q ^ 2 = f ^ 2 := le_antisymm (by nlinarith) hlq
  nlinarith

/-- **Corollary 5.2 (`\label{co52}`, absence of interior corners for broken weak local
minimizers).** Any parametric piecewise-`C¹` weak local minimizer `u` with `C¹` pieces on
`[v₀, v_c]` and `[v_c, v₁]` has equal one-sided slopes at `v_c`. -/
theorem smooth_at_of_isBrokenWeakLocalMin {u : ℝ → ℝ} {v₀ v_c v₁ : ℝ}
    (hv₀c : v₀ < v_c) (hvc₁ : v_c < v₁)
    (huL : ContDiffOn ℝ 1 u (Icc v₀ v_c)) (huR : ContDiffOn ℝ 1 u (Icc v_c v₁))
    (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain)
    (hmin : S.IsBrokenWeakLocalMinOn u v₀ v₁) :
    derivWithin u (Icc v₀ v_c) v_c = derivWithin u (Icc v_c v₁) v_c :=
  (S.weierstrassErdmann_iff_eq (hdom v_c ⟨hv₀c.le, hvc₁.le⟩)).mp
    (S.weierstrassErdmann_of_isBrokenWeakLocalMin hv₀c hvc₁ huL huR hdom hmin)

/-- **Contrapositive of Corollary 5.2.** A broken profile with unequal
one-sided slopes at `v_c` cannot be a parametric piecewise-`C¹` weak local minimizer. -/
theorem not_isBrokenWeakLocalMin_of_corner {u : ℝ → ℝ} {v₀ v_c v₁ : ℝ}
    (hv₀c : v₀ < v_c) (hvc₁ : v_c < v₁)
    (huL : ContDiffOn ℝ 1 u (Icc v₀ v_c)) (huR : ContDiffOn ℝ 1 u (Icc v_c v₁))
    (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain)
    (hcorner : derivWithin u (Icc v₀ v_c) v_c ≠ derivWithin u (Icc v_c v₁) v_c) :
    ¬ S.IsBrokenWeakLocalMinOn u v₀ v₁ := fun hmin ↦
  hcorner (S.smooth_at_of_isBrokenWeakLocalMin hv₀c hvc₁ huL huR hdom hmin)

private lemma strictMonoOn_potentialIntegrand_deriv :
    StrictMonoOn (fun s : ℝ ↦ -2 * s / (1 + s ^ 2) ^ 2) (Ici (1 / √3)) := by
  let g' : ℝ → ℝ := fun s ↦ -2 * s / (1 + s ^ 2) ^ 2
  have hd : ∀ s : ℝ, HasDerivAt g' (2 * (3 * s ^ 2 - 1) / (1 + s ^ 2) ^ 3) s := fun s ↦ by
    have hd_num : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) s :=
      ((hasDerivAt_id s).const_mul (-2)).congr_deriv (by ring)
    have hd_den : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ 2) (4 * s * (1 + s ^ 2)) s :=
      (((hasDerivAt_pow 2 s).const_add 1).pow 2).congr_deriv (by push_cast; ring)
    refine (hd_num.div hd_den (by positivity)).congr_deriv ?_
    have hden : 1 + s ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hc : Continuous g' := (continuous_const.mul continuous_id).div
    ((continuous_const.add (continuous_id.pow 2)).pow 2) fun _ ↦ by positivity
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn fun s hs ↦ ?_
  rw [interior_Ici] at hs; rw [(hd s).deriv]
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (1 / √3) ^ 2 < s ^ 2 := by nlinarith [div_pos one_pos hs3, (mem_Ioi.mp hs)]
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq
  exact div_pos (mul_pos two_pos (by linarith)) (by positivity)

/-- **Corollary 5.2 (vertical piecewise-`C¹` graph minimizer version).** Any vertical
piecewise-`C¹` graph weak local minimizer `u` with `C¹` pieces on `[v₀, v_c]` and `[v_c, v₁]`
and strictly positive one-sided slopes at `v_c` must be smooth at `v_c`. -/
theorem smooth_at_of_piecewiseWeakLocalMin_of_pos {u : ℝ → ℝ} {v₀ v_c v₁ : ℝ}
    (hv₀c : v₀ < v_c) (hvc₁ : v_c < v₁)
    (huL : ContDiffOn ℝ 1 u (Icc v₀ v_c)) (huR : ContDiffOn ℝ 1 u (Icc v_c v₁))
    (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain)
    (hmin : S.IsWeakPiecewiseGraphLocalMinOn u v₀ v₁)
    (hp_pos : 0 < derivWithin u (Icc v₀ v_c) v_c)
    (hq_pos : 0 < derivWithin u (Icc v_c v₁) v_c) :
    derivWithin u (Icc v₀ v_c) v_c = derivWithin u (Icc v_c v₁) v_c := by
  have huvc : u v_c ∈ S.radialDomain := hdom v_c ⟨hv₀c.le, hvc₁.le⟩
  have hlegL := S.legendre_nonneg_of_isWeakLocalMin hv₀c huL
    (fun v hv ↦ hdom v ⟨hv.1, hv.2.trans hvc₁.le⟩)
    (hmin.isWeakLocalMinOn_left hv₀c hvc₁ huL huR hdom) v_c ⟨hv₀c.le, le_rfl⟩
  have hlegR := S.legendre_nonneg_of_isWeakLocalMin hvc₁ huR
    (fun v hv ↦ hdom v ⟨hv₀c.le.trans hv.1, hv.2⟩)
    (hmin.isWeakLocalMinOn_right hv₀c hvc₁ huL huR hdom) v_c ⟨le_rfl, hvc₁.le⟩
  have hmom := S.graphMomentum_eq_of_isPiecewiseWeakLocalMin hv₀c hvc₁ huL huR hdom hmin
  rw [S.graphMomentum_eq huvc, S.graphMomentum_eq huvc] at hmom
  set f := S.warping (u v_c); have hf := S.warping_pos (u v_c) huvc
  set p := derivWithin u (Icc v₀ v_c) v_c; set q := derivWithin u (Icc v_c v₁) v_c
  have hge_s : ∀ {d}, 0 < d → f ^ 2 ≤ 3 * d ^ 2 → 1 / √3 ≤ d / f := fun {d} hd hleg ↦ by
    have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : (1 / √3) ^ 2 ≤ (d / f) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        div_pow, le_div_iff₀ (sq_pos_of_pos hf)]; linarith
    nlinarith [div_pos hd hf, div_pos one_pos hs3]
  have hsL := hge_s hp_pos (by linarith); have hsR := hge_s hq_pos (by linarith)
  set s := p / f; set t := q / f
  have hgm : ∀ x, -2 * f ^ 2 * (f * x) / (f ^ 2 + (f * x) ^ 2) ^ 2 =
      (-2 * x / (1 + x ^ 2) ^ 2) / f := fun x ↦ by
    have hx : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp [hf.ne', hx]
  rw [show p = f * s from (mul_div_cancel₀ p hf.ne').symm,
    show q = f * t from (mul_div_cancel₀ q hf.ne').symm, hgm s, hgm t] at hmom
  have hrat :=
    strictMonoOn_potentialIntegrand_deriv.injOn hsL hsR ((div_left_inj₀ hf.ne').mp hmom)
  calc p = f * s := (mul_div_cancel₀ p hf.ne').symm
    _ = f * t := by rw [hrat]
    _ = q := mul_div_cancel₀ q hf.ne'

/-- **Contrapositive of Corollary 5.2 (vertical piecewise-`C¹` version).** A broken profile
with unequal strictly positive one-sided slopes at `v_c` cannot be a vertical piecewise-`C¹`
graph weak local minimizer. -/
theorem not_isWeakPiecewiseGraphLocalMin_of_pos_corner {u : ℝ → ℝ} {v₀ v_c v₁ : ℝ}
    (hv₀c : v₀ < v_c) (hvc₁ : v_c < v₁)
    (huL : ContDiffOn ℝ 1 u (Icc v₀ v_c)) (huR : ContDiffOn ℝ 1 u (Icc v_c v₁))
    (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain)
    (hp_pos : 0 < derivWithin u (Icc v₀ v_c) v_c)
    (hq_pos : 0 < derivWithin u (Icc v_c v₁) v_c)
    (hcorner : derivWithin u (Icc v₀ v_c) v_c ≠ derivWithin u (Icc v_c v₁) v_c) :
    ¬ S.IsWeakPiecewiseGraphLocalMinOn u v₀ v₁ := fun hmin ↦
  hcorner (S.smooth_at_of_piecewiseWeakLocalMin_of_pos hv₀c hvc₁ huL huR hdom hmin hp_pos hq_pos)

end WeierstrassErdmann

/-! ### Weierstrass excess and non-existence of strong local minimizers (Theorem 5.3) -/

section WeierstrassExcess

variable (S : GeodesicSurface)

/-- Weierstrass excess function
$\mathcal{E}(u, p, q) = \mathcal{L}(u, q) - \mathcal{L}(u, p) -
(q - p)\frac{\partial \mathcal{L}}{\partial u'}(u, p)$. -/
def weierstrassExcess (u p q : ℝ) : ℝ :=
  S.graphLagrangian u q - S.graphLagrangian u p - (q - p) * S.graphMomentum u p

theorem weierstrassExcess_def :
    S.weierstrassExcess = fun u p q ↦
      S.graphLagrangian u q - S.graphLagrangian u p - (q - p) * S.graphMomentum u p := by rfl

@[simp, grind =] theorem weierstrassExcess_apply (u p q : ℝ) :
    S.weierstrassExcess u p q =
      S.graphLagrangian u q - S.graphLagrangian u p - (q - p) * S.graphMomentum u p := by rfl

/-- Exact rational factorization of `S.weierstrassExcess` on `S.radialDomain`:
$\mathcal{E}(u, p, q) =
\frac{f(u)^2 (p - q)^2 (p^2 + 2pq - f(u)^2)}{(f(u)^2 + q^2)(f(u)^2 + p^2)^2}$. -/
theorem weierstrassExcess_eq {u : ℝ} (hu : u ∈ S.radialDomain) (p q : ℝ) :
    S.weierstrassExcess u p q =
      (S.warping u) ^ 2 * (p - q) ^ 2 * (p ^ 2 + 2 * p * q - (S.warping u) ^ 2) /
        (((S.warping u) ^ 2 + q ^ 2) * ((S.warping u) ^ 2 + p ^ 2) ^ 2) := by
  rw [weierstrassExcess_apply, S.graphLagrangian_apply, S.graphLagrangian_apply,
    S.graphMomentum_eq hu]
  have hdp : (S.warping u) ^ 2 + p ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (S.warping_sq_pos hu) (sq_nonneg p)).ne'
  have hdq : (S.warping u) ^ 2 + q ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (S.warping_sq_pos hu) (sq_nonneg q)).ne'
  rw [add_comm (p ^ 2), add_comm (q ^ 2)]; field_simp [hdp, hdq]; ring

/-- Non-positivity of `S.weierstrassExcess u p 0` when `0 ≤ p < S.warping u`. -/
theorem weierstrassExcess_zero_nonpos_of_lt {u p : ℝ} (hu : u ∈ S.radialDomain)
    (hp0 : 0 ≤ p) (hp : p < S.warping u) :
    S.weierstrassExcess u p 0 ≤ 0 := by
  rw [S.weierstrassExcess_eq hu]
  have hf := S.warping_pos u hu
  have hsub : p ^ 2 + 2 * p * 0 - (S.warping u) ^ 2 ≤ 0 := by nlinarith
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub)
    (by positivity)

/-- Negativity of `S.weierstrassExcess u p q` at `q = 0` and for small positive `q ∈ (0, p)`
whenever `0 < p < S.warping u`. -/
theorem weierstrassExcess_neg_of_lt {u p : ℝ} (hu : u ∈ S.radialDomain)
    (hp0 : 0 < p) (hp : p < S.warping u) :
    S.weierstrassExcess u p 0 < 0 ∧ ∃ q ∈ Ioo 0 p, S.weierstrassExcess u p q < 0 := by
  have hw := S.warping_sq_pos hu
  have hf2 : 0 < (S.warping u) ^ 2 - p ^ 2 := by nlinarith [S.warping_pos u hu]
  refine ⟨?_, ?_⟩
  · rw [S.weierstrassExcess_eq hu]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos hw (sq_pos_of_pos (sub_pos.mpr hp0))) (by linarith)) (by positivity)
  · let q : ℝ := min (p / 2) (((S.warping u) ^ 2 - p ^ 2) / (4 * p))
    have hq_pos : 0 < q := lt_min (half_pos hp0) (div_pos hf2 (by positivity))
    have hq_lt : q < p := (min_le_left _ _).trans_lt (half_lt_self hp0)
    refine ⟨q, ⟨hq_pos, hq_lt⟩, ?_⟩
    rw [S.weierstrassExcess_eq hu]
    have h2pq : 2 * p * q ≤ ((S.warping u) ^ 2 - p ^ 2) / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (by field_simp [hp0.ne']; ring)
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos hw (sq_pos_of_pos (sub_pos.mpr hq_lt))) (by linarith)) (by positivity)

/-- **Variational Theorem 5.3:** If a monotone `C¹` profile `u` on `[v₀, v₁]`
(`v₀ < v₁`) satisfies `0 < u'(v*) < f(u(v*))` at some `v* ∈ [v₀, v₁]`, then `u` is not a
strong local minimizer in `S.AdmissibleMonotone (u v₀) (u v₁) v₀ v₁`. -/
theorem not_isStrongLocalMin_of_exists_deriv_lt_warping {u : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hv : v₀ < v₁) (hu : ContDiffOn ℝ 1 u (Icc v₀ v₁))
    (hdom : ∀ v ∈ Icc v₀ v₁, u v ∈ S.radialDomain)
    (hmono : MonotoneOn u (Icc v₀ v₁))
    (hex : ∃ vstar ∈ Icc v₀ v₁, 0 < derivWithin u (Icc v₀ v₁) vstar ∧
      derivWithin u (Icc v₀ v₁) vstar < S.warping (u vstar)) :
    ¬ S.IsStrongLocalMinOn u v₀ v₁ := by
  intro hmin
  obtain ⟨δ, hδ, hmin⟩ := S.isStrongLocalMinOn_iff.mp hmin
  obtain ⟨vstar, hvstar, hpos, hlt⟩ := hex
  let u₀ := u v₀; have hu₀ : u₀ ∈ S.radialDomain := hdom v₀ ⟨le_rfl, hv.le⟩
  let y := S.radialPotential u₀ ∘ u
  have hu_pw : TauCeti.IsPiecewiseC1On u v₀ v₁ :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hv.le])
  have hy_cd : ContDiffOn ℝ 1 y (Icc v₀ v₁) :=
    ((S.contDiffOn_radialPotential hu₀).of_le (by simp)).comp hu hdom
  have hy_pw : TauCeti.IsPiecewiseC1On y v₀ v₁ :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hv.le])
  have hs_u := uniqueDiffOn_Icc hv; have hy'_c := hy_cd.continuousOn_derivWithin hs_u le_rfl
  have hy'_eq : ∀ v ∈ Icc v₀ v₁,
      derivWithin y (Icc v₀ v₁) v = derivWithin u (Icc v₀ v₁) v / S.warping (u v) := fun v hm ↦ by
    simpa only [y, div_eq_inv_mul] using
      ((S.hasDerivAt_radialPotential hu₀ (hdom v hm)).comp_hasDerivWithinAt v
        (hu.differentiableOn one_ne_zero v hm).hasDerivWithinAt).derivWithin (hs_u v hm)
  have hy'_star_pos : 0 < derivWithin y (Icc v₀ v₁) vstar := by
    rw [hy'_eq vstar hvstar]; exact div_pos hpos (S.warping_pos _ (hdom vstar hvstar))
  have hy'_star_lt : derivWithin y (Icc v₀ v₁) vstar < 1 := by
    rw [hy'_eq vstar hvstar]; exact (div_lt_one (S.warping_pos _ (hdom vstar hvstar))).mpr hlt
  let ε₀ := min (derivWithin y (Icc v₀ v₁) vstar / 2) ((1 - derivWithin y (Icc v₀ v₁) vstar) / 2)
  have hε₀ : 0 < ε₀ := lt_min (half_pos hy'_star_pos) (half_pos (sub_pos.mpr hy'_star_lt))
  obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hy'_c vstar hvstar) ε₀ hε₀
  obtain ⟨η, hη, hpull⟩ := S.exists_pullback_nbhd_of_potential hv hu.continuousOn hdom hδ one_pos
  let θ := min (1 / 2 : ℝ) (r / (4 * (v₁ - v₀)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hr (by linarith))
  let c₀ := (v₀ + v₁) / 2; let vm := (1 - θ) * vstar + θ * c₀
  have hvm_Ioo : vm ∈ Ioo v₀ v₁ :=
    ⟨by dsimp [vm, c₀]; nlinarith [hvstar.1, min_le_left (1 / 2 : ℝ) (r / (4 * (v₁ - v₀)))],
      by dsimp [vm, c₀]; nlinarith [hvstar.2, min_le_left (1 / 2 : ℝ) (r / (4 * (v₁ - v₀)))]⟩
  have hvm_dist : |vm - vstar| ≤ r / 4 := by
    rw [show vm - vstar = θ * (c₀ - vstar) by dsimp [vm]; ring, abs_mul, abs_of_pos hθ_pos]
    have hc_bd : |c₀ - vstar| ≤ v₁ - v₀ := by
      rw [abs_le]; dsimp [c₀]; constructor <;> linarith [hvstar.1, hvstar.2]
    exact (mul_le_mul (min_le_right _ _) hc_bd (abs_nonneg _) (by positivity)).trans_eq
      (by field_simp [(sub_pos.mpr hv).ne'])
  let ρ := min (min (r / 4) (η / 4)) (min ((vm - v₀) / 2) ((v₁ - vm) / 2))
  have hρ : 0 < ρ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (half_pos (sub_pos.mpr hvm_Ioo.1)) (half_pos (sub_pos.mpr hvm_Ioo.2)))
  have hρ_r : ρ ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_η : ρ ≤ η / 4 := (min_le_left _ _).trans (min_le_right _ _)
  let a := vm - ρ; let b := vm + ρ
  have ha_gt : v₀ < a := by
    have : ρ ≤ (vm - v₀) / 2 := (min_le_right _ _).trans (min_le_left _ _); dsimp [a]; linarith
  have hb_lt : b < v₁ := by
    have : ρ ≤ (v₁ - vm) / 2 := (min_le_right _ _).trans (min_le_right _ _); dsimp [b]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hab_sub : Icc a b ⊆ Ioo v₀ v₁ := fun v hm ↦ ⟨ha_gt.trans_le hm.1, hm.2.trans_lt hb_lt⟩
  have hy_deriv_bd : ∀ v ∈ Icc a b, 0 < deriv y v ∧ deriv y v < 1 := fun v hm ↦ by
    have hdist : dist v vstar < r := by
      rw [Real.dist_eq, show v - vstar = (v - vm) + (vm - vstar) by ring]
      have hv_vm : |v - vm| ≤ r / 4 := by rw [abs_le]; constructor <;> linarith [hm.1, hm.2]
      exact (abs_add_le _ _).trans_lt (by linarith)
    have hval := abs_lt.mp (hball (Ioo_subset_Icc_self (hab_sub hm)) hdist)
    have hε1 : ε₀ ≤ derivWithin y (Icc v₀ v₁) vstar / 2 := min_le_left _ _
    have hε2 : ε₀ ≤ (1 - derivWithin y (Icc v₀ v₁) vstar) / 2 := min_le_right _ _
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds (hab_sub hm).1 (hab_sub hm).2)]
    exact ⟨by linarith, by linarith⟩
  have hy_ab_pw : TauCeti.IsPiecewiseC1On y a b := hy_pw.mono
    (by rw [uIcc_of_le hab.le, uIcc_of_le hv.le]; exact Icc_subset_Icc ha_gt.le hb_lt.le)
  have hftc_ab := IsPiecewiseC1On.integral_deriv_eq_sub hab.le hy_ab_pw
  have hdy_cont_ab : ContinuousOn (deriv y) (Icc a b) :=
    (hy'_c.mono (Icc_subset_Icc ha_gt.le hb_lt.le)).congr fun v hm ↦
      (derivWithin_of_mem_nhds (Icc_mem_nhds (hab_sub hm).1 (hab_sub hm).2)).symm
  have hvm_ab : vm ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hΔy_pos : 0 < y b - y a := hftc_ab ▸ intervalIntegral.integral_pos hab hdy_cont_ab
    (fun v hm ↦ (hy_deriv_bd v (Ioc_subset_Icc_self hm)).1.le)
    ⟨vm, Ioo_subset_Icc_self hvm_ab, (hy_deriv_bd vm (Ioo_subset_Icc_self hvm_ab)).1⟩
  have hΔy_lt : y b - y a < b - a := by
    have h1 : 0 < ∫ v in a..b, (1 - deriv y v) := intervalIntegral.integral_pos hab
      (continuousOn_const.sub hdy_cont_ab)
      (fun v hm ↦ sub_nonneg.mpr (hy_deriv_bd v (Ioc_subset_Icc_self hm)).2.le)
      ⟨vm, Ioo_subset_Icc_self hvm_ab,
        sub_pos.mpr (hy_deriv_bd vm (Ioo_subset_Icc_self hvm_ab)).2⟩
    rw [intervalIntegral.integral_sub intervalIntegrable_const hy_ab_pw.intervalIntegrable_deriv,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, hftc_ab] at h1; linarith
  let c : ℝ := b - (y b - y a)
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  let z : ℝ → ℝ := fun v ↦
    if v ≤ a then y v else if v ≤ c then y a else if v ≤ b then y a + (v - c) else y v
  have hz_pw : TauCeti.IsPiecewiseC1On z v₀ v₁ :=
    (hy_pw.mono (by
      rw [uIcc_of_le ha_gt.le, uIcc_of_le hv.le]
      exact Icc_subset_Icc_right (by linarith))).if_le
      ((TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const).if_le
        ((TauCeti.IsPiecewiseC1On.of_contDiffOn
          (contDiffOn_const.add (contDiffOn_id.sub contDiffOn_const))).if_le
          (hy_pw.mono (by
            rw [uIcc_of_le hb_lt.le, uIcc_of_le hv.le]
            exact Icc_subset_Icc_left (by linarith)))
          hcb.le hb_lt.le (by dsimp [c]; ring))
        hac.le (hcb.le.trans hb_lt.le) (by simp [hcb.le]))
      ha_gt.le (hac.le.trans (hcb.le.trans hb_lt.le)) (by simp [hac.le])
  have hy_mono : MonotoneOn y (Icc v₀ v₁) := fun x hx t ht hxt ↦
    (S.strictMonoOn_radialPotential hu₀).monotoneOn (hdom x hx) (hdom t ht) (hmono hx ht hxt)
  have hz_L : ∀ v ≤ a, z v = y v := fun v hva ↦ ite_eq_left hva
  have hz_R : ∀ v, b ≤ v → z v = y v := fun v hbv ↦ by
    rcases hbv.eq_or_lt with rfl | hgt
    · simp only [z, not_le.mpr hab, not_le.mpr hcb, le_rfl, ↓reduceIte, c]; ring
    · simp [z, not_le.mpr (hab.trans hgt), not_le.mpr (hcb.trans hgt), not_le.mpr hgt]
  have hz_mid : ∀ x t, a ≤ x → x ≤ t → t ≤ b → z x ≤ z t := fun x t hax hxt htb ↦ by
    rcases hax.eq_or_lt with rfl | hxa
    · dsimp only [z]; rw [ite_eq_left le_rfl]; split_ifs with hta htc
      · rw [le_antisymm hta hxt]
      · exact le_rfl
      · linarith
    · dsimp only [z]
      rw [ite_eq_right (not_le.mpr hxa), ite_eq_right (not_le.mpr (hxa.trans_le hxt))]
      split_ifs <;> linarith
  have hz_C0 : ∀ v ∈ Icc v₀ v₁, |z v - y v| < η := fun v hv_m ↦ by
    by_cases hva : v ≤ a; · simp [hz_L v hva, hη]
    by_cases hvb : b ≤ v; · simp [hz_R v hvb, hη]
    have h1 : y a ≤ y v ∧ y v ≤ y b :=
      ⟨hy_mono ⟨ha_gt.le, hab.le.trans hb_lt.le⟩ hv_m (not_le.mp hva).le,
        hy_mono hv_m ⟨ha_gt.le.trans hab.le, hb_lt.le⟩ (not_le.mp hvb).le⟩
    have h2 : y a ≤ z v ∧ z v ≤ y b :=
      ⟨(hz_L a le_rfl) ▸ hz_mid a v le_rfl (not_le.mp hva).le (not_le.mp hvb).le,
        (hz_R b le_rfl) ▸ hz_mid v b (not_le.mp hva).le (not_le.mp hvb).le le_rfl⟩
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨hz_U, hw_dom, hw_C0, -⟩ := hpull z hz_C0
  let w := S.invRadialPotential u₀ ∘ z
  have ha_m : a ∈ Icc v₀ v₁ := ⟨ha_gt.le, hab.le.trans hb_lt.le⟩
  have hb_m : b ∈ Icc v₀ v₁ := ⟨ha_gt.le.trans hab.le, hb_lt.le⟩
  have hz_mono : MonotoneOn z (Icc v₀ v₁) := fun x hx t ht hxt ↦ by
    by_cases hxa : x ≤ a
    · rw [hz_L x hxa]
      by_cases hta : t ≤ a; · rw [hz_L t hta]; exact hy_mono hx ht hxt
      · by_cases htb : t ≤ b
        · exact (hy_mono hx ha_m hxa).trans
            ((hz_L a le_rfl) ▸ hz_mid a t le_rfl (not_le.mp hta).le htb)
        · rw [hz_R t (not_le.mp htb).le]; exact hy_mono hx ht hxt
    · by_cases hxb : x ≤ b
      · by_cases htb : t ≤ b; · exact hz_mid x t (not_le.mp hxa).le hxt htb
        · rw [hz_R t (not_le.mp htb).le]
          exact ((hz_mid x b (not_le.mp hxa).le hxb le_rfl).trans_eq (hz_R b le_rfl)).trans
            (hy_mono hb_m ht (not_le.mp htb).le)
      · rw [hz_R x (not_le.mp hxb).le, hz_R t ((not_le.mp hxb).le.trans hxt)]
        exact hy_mono hx ht hxt
  have hw_pw : TauCeti.IsPiecewiseC1On w v₀ v₁ :=
    ((S.contDiffOn_invRadialPotential hu₀).of_le (by simp)).comp_isPiecewiseC1On hz_pw
      (by rw [uIcc_of_le hv.le]; exact hz_U)
  have hw_mono : MonotoneOn w (Icc v₀ v₁) := fun x hx t ht hxt ↦
    (S.strictMonoOn_invRadialPotential hu₀).monotoneOn (hz_U x hx) (hz_U t ht) (hz_mono hx ht hxt)
  have hw0 : w v₀ = u v₀ := by
    simpa only [w, z, ha_gt.le, ↓reduceIte, Function.comp_apply, y] using
      S.invRadialPotential_radialPotential hu₀ hu₀
  have hw1 : w v₁ = u v₁ := by
    simp [w, z, not_le.mpr (hcb.trans hb_lt), not_le.mpr hb_lt, y,
      S.invRadialPotential_radialPotential hu₀ (hdom v₁ ⟨hv.le, le_rfl⟩)]
  have hle_res := hmin w ⟨hw_pw, hw_dom, hw_mono, hw0, hw1⟩ hw_C0
  have hres_u : S.resistance u v₀ v₁ = ∫ v in v₀..v₁, potentialIntegrand (deriv y v) := by
    simpa only [potentialIntegrand_apply] using
      S.resistance_eq_potential_integral hv.le hu_pw hu₀ hdom
  have hres_w : S.resistance w v₀ v₁ = ∫ v in v₀..v₁, potentialIntegrand (deriv z v) :=
    S.resistance_invRadialPotential_comp hu₀ hv.le hz_pw hz_U
  have hiy := GeodesicSurface.intervalIntegrable_potentialIntegrand_pw hy_pw
  have hiz := GeodesicSurface.intervalIntegrable_potentialIntegrand_pw hz_pw
  have hL_eq : ∫ v in v₀..a, potentialIntegrand (deriv z v) =
      ∫ v in v₀..a, potentialIntegrand (deriv y v) := integral_congr_Ioo ha_gt.le fun v hm ↦ by
    have heq : z =ᶠ[𝓝 v] y := by filter_upwards [gt_mem_nhds hm.2] with t ht; simp [z, ht.le]
    rw [heq.deriv_eq]
  have hR_eq : ∫ v in b..v₁, potentialIntegrand (deriv z v) =
      ∫ v in b..v₁, potentialIntegrand (deriv y v) := integral_congr_Ioo hb_lt.le fun v hm ↦ by
    have heq : z =ᶠ[𝓝 v] y := by
      filter_upwards [lt_mem_nhds hm.1] with t ht
      simp [z, not_le.mpr (hab.trans ht), not_le.mpr (hcb.trans ht), not_le.mpr ht]
    rw [heq.deriv_eq]
  have hz_ac : ∫ v in a..c, potentialIntegrand (deriv z v) = c - a :=
    (integral_congr_Ioo (g := fun _ ↦ (1 : ℝ)) hac.le fun v hm ↦ by
      have heq : z =ᶠ[𝓝 v] fun _ ↦ y a := by
        filter_upwards [Ioo_mem_nhds hm.1 hm.2] with t ht; simp [z, not_le.mpr ht.1, ht.2.le]
      rw [heq.deriv_eq, deriv_const]; norm_num).trans (by simp)
  have hz_cb : ∫ v in c..b, potentialIntegrand (deriv z v) = (b - c) / 2 :=
    (integral_congr_Ioo (g := fun _ ↦ (1 / 2 : ℝ)) hcb.le fun v hm ↦ by
      have heq : z =ᶠ[𝓝 v] fun t ↦ y a + (t - c) := by
        filter_upwards [Ioo_mem_nhds hm.1 hm.2] with t ht
        simp [z, not_le.mpr (hac.trans ht.1), not_le.mpr ht.1, ht.2.le]
      have hd : deriv (fun t ↦ y a + (t - c)) v = 1 := by
        simpa only [zero_add, sub_zero] using
          ((hasDerivAt_const v (y a)).fun_add ((hasDerivAt_id' v).sub_const c)).deriv
      rw [heq.deriv_eq, hd]; norm_num).trans (by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have hz_ab : ∫ v in a..b, potentialIntegrand (deriv z v) = (b - a) - (y b - y a) / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sub_Icc ha_gt.le hac.le (hcb.le.trans hb_lt.le) hiz)
        (intervalIntegrable_sub_Icc (ha_gt.le.trans hac.le) hcb.le hb_lt.le hiz),
      hz_ac, hz_cb]
    dsimp [c]; ring
  have haff_ab : ∫ v in a..b, (1 - deriv y v / 2) = (b - a) - (y b - y a) / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hy_ab_pw.intervalIntegrable_deriv.div_const 2),
      intervalIntegral.integral_const, intervalIntegral.integral_div, hftc_ab,
      smul_eq_mul, mul_one]
  have hdiff_ab : 0 < (∫ v in a..b, potentialIntegrand (deriv y v)) -
      ∫ v in a..b, potentialIntegrand (deriv z v) := by
    rw [hz_ab, ← haff_ab, ← intervalIntegral.integral_sub
      (intervalIntegrable_sub_Icc ha_gt.le hab.le hb_lt.le hiy)
      (intervalIntegrable_const.sub (hy_ab_pw.intervalIntegrable_deriv.div_const 2)),
      intervalIntegral.integral_congr fun v _ ↦ potentialIntegrand_sub_affine (deriv y v)]
    refine intervalIntegral.integral_pos hab
      ((hdy_cont_ab.mul ((hdy_cont_ab.sub continuousOn_const).pow 2)).div
        (continuousOn_const.mul (continuousOn_const.add (hdy_cont_ab.pow 2)))
        fun _ _ ↦ by positivity)
      (fun v hm ↦ by have h0 := (hy_deriv_bd v (Ioc_subset_Icc_self hm)).1.le; positivity)
      ⟨vm, Ioo_subset_Icc_self hvm_ab, by
        have hbd := hy_deriv_bd vm (Ioo_subset_Icc_self hvm_ab)
        exact div_pos (mul_pos hbd.1 (sq_pos_iff.mpr (sub_ne_zero.mpr hbd.2.ne))) (by positivity)⟩
  have hsp_y := integral_split_three ha_gt.le hab.le hb_lt.le hiy
  have hsp_z := integral_split_three ha_gt.le hab.le hb_lt.le hiz
  linarith [hle_res, hres_u, hres_w, hsp_y, hsp_z, hL_eq, hR_eq, hdiff_ab]

/-- **Theorem 5.3 (`\label{t42}`, graph-extremal form):** Any strictly increasing graph extremal
`u` on `[v₀, v₁]` (`u v₀ < u v₁`) whose slope satisfies `u'(v*) < f(u(v*))` at some point
`v* ∈ [v₀, v₁]` fails to be a strong local minimizer in
`S.AdmissibleMonotone (u v₀) (u v₁) v₀ v₁`. -/
theorem not_isStrongLocalMin_of_isGraphExtremal_lt {u : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hext : S.IsGraphExtremal u v₀ v₁) (hinc : u v₀ < u v₁)
    (hex : ∃ vstar ∈ Icc v₀ v₁, derivWithin u (Icc v₀ v₁) vstar < S.warping (u vstar)) :
    ¬ S.IsStrongLocalMinOn u v₀ v₁ := by
  obtain ⟨hv, hcd2, hdom, k, hk⟩ := S.isGraphExtremal_iff_const_slope.mp hext
  have hcd1 : ContDiffOn ℝ 1 u (Icc v₀ v₁) := hcd2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hu_pw : TauCeti.IsPiecewiseC1On u v₀ v₁ :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hv.le])
  have hk_pos : 0 < k := by
    by_contra hk_le; push Not at hk_le
    have hneg_mono : MonotoneOn (fun x ↦ (-1 : ℝ) • u x) (Icc v₀ v₁) := by
      refine (IsPiecewiseC1On.monotoneOn_iff_deriv_nonneg hv.le (hu_pw.const_smul (-1))).mpr
        fun v hv_o _ ↦ ?_
      have hdu :=
        (hcd1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hv_o.1 hv_o.2)
      have hdn : HasDerivAt (fun x ↦ (-1 : ℝ) • u x) (-deriv u v) v := by
        simpa only [smul_eq_mul] using (hdu.hasDerivAt.const_mul (-1 : ℝ)).congr_deriv (by ring)
      rw [hdn.deriv, ← derivWithin_of_mem_nhds (Icc_mem_nhds hv_o.1 hv_o.2),
        hk v (Ioo_subset_Icc_self hv_o)]
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hk_le
        (S.warping_pos _ (hdom v (Ioo_subset_Icc_self hv_o))).le)
    have hle := hneg_mono ⟨le_rfl, hv.le⟩ ⟨hv.le, le_rfl⟩ hv.le
    dsimp only [smul_eq_mul, neg_mul, one_mul] at hle; linarith
  have hmono : MonotoneOn u (Icc v₀ v₁) := by
    refine (IsPiecewiseC1On.monotoneOn_iff_deriv_nonneg hv.le hu_pw).mpr fun v hv_o _ ↦ ?_
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hv_o.1 hv_o.2), hk v (Ioo_subset_Icc_self hv_o)]
    exact mul_nonneg hk_pos.le (S.warping_pos _ (hdom v (Ioo_subset_Icc_self hv_o))).le
  obtain ⟨vstar, hvstar, hlt⟩ := hex
  have hpos : 0 < derivWithin u (Icc v₀ v₁) vstar := by
    rw [hk vstar hvstar]; exact mul_pos hk_pos (S.warping_pos _ (hdom vstar hvstar))
  exact S.not_isStrongLocalMin_of_exists_deriv_lt_warping
    hv hcd1 hdom hmono ⟨vstar, hvstar, hpos, hlt⟩

/-- Equal-endpoint degeneracy of `S.AdmissibleMonotone`: when `u₀ = u₁` and `v₀ ≤ v₁`, every
member of `S.AdmissibleMonotone u₀ u₀ v₀ v₁` is constant on `[v₀, v₁]`. -/
theorem eqOn_const_of_mem_admissibleMonotone {u : ℝ → ℝ} {u₀ v₀ v₁ : ℝ} (hv : v₀ ≤ v₁)
    (hu : u ∈ S.AdmissibleMonotone u₀ u₀ v₀ v₁) : EqOn u (fun _ ↦ u₀) (Icc v₀ v₁) := by
  obtain ⟨_, _, hmono, hu0, hu1⟩ := S.mem_admissibleMonotone_iff.mp hu
  intro v hv_m
  exact le_antisymm ((hmono hv_m ⟨hv, le_rfl⟩ hv_m.2).trans_eq hu1)
    (hu0 ▸ hmono ⟨le_rfl, hv⟩ hv_m hv_m.1)

/-- Equal-endpoint strong local minimality: for `v₀ ≤ v₁`, the constant profile `fun _ ↦ u₀` is
trivially a strong local minimizer in `S.AdmissibleMonotone u₀ u₀ v₀ v₁`. -/
theorem isStrongLocalMinOn_const {u₀ v₀ v₁ : ℝ} (hv : v₀ ≤ v₁) :
    S.IsStrongLocalMinOn (fun _ ↦ u₀) v₀ v₁ := by
  refine S.isStrongLocalMinOn_iff.mpr ⟨1, one_pos, fun w hw _ ↦ ?_⟩
  exact (S.resistance_congr (S.eqOn_const_of_mem_admissibleMonotone hv hw).symm hv).le

end WeierstrassExcess

end GeodesicSurface

/-! ### Concrete Euclidean counterexamples for Theorem 5.1 -/

private lemma isGraphExtremal_congr {S : GeodesicSurface} {u₁ u₂ : ℝ → ℝ} {v₀ v₁ : ℝ}
    (heq : EqOn u₁ u₂ (Icc v₀ v₁)) (h : S.IsGraphExtremal u₁ v₀ v₁) :
    S.IsGraphExtremal u₂ v₀ v₁ := by
  obtain ⟨hv, hcd, hdom, k, hk⟩ := S.isGraphExtremal_iff_const_slope.mp h
  refine S.isGraphExtremal_iff_const_slope.mpr ⟨hv, hcd.congr heq.symm,
    fun v hm ↦ heq hm ▸ hdom v hm, k, fun v hm ↦ ?_⟩
  rw [derivWithin_congr heq.symm (heq hm).symm, ← heq hm]; exact hk v hm

/-- **Pointwise erratum counterexample for Theorem 5.1:** On
`euclideanGeodesicSurface` at `u₀ = 3`, the nonzero distinct slopes `p = 1, q = 3` satisfy
`p * q = f(u₀)^2 / 3` and matching Hamiltonian-to-momentum ratios, yet violate both momentum
continuity and Hamiltonian continuity. -/
theorem weierstrassErdmann_counterexample_one_three :
    let S := euclideanGeodesicSurface
    (3 : ℝ) ∈ S.radialDomain ∧ (1 : ℝ) ≠ 0 ∧ (3 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 3 ∧
      (1 : ℝ) * 3 = (S.warping 3) ^ 2 / 3 ∧
      S.graphHamiltonian 3 1 / S.graphMomentum 3 1 =
        S.graphHamiltonian 3 3 / S.graphMomentum 3 3 ∧
      S.graphMomentum 3 1 ≠ S.graphMomentum 3 3 ∧
      S.graphHamiltonian 3 1 ≠ S.graphHamiltonian 3 3 := by
  have h3 : (3 : ℝ) ∈ euclideanGeodesicSurface.radialDomain := by
    rw [euclideanGeodesicSurface_radialDomain]; norm_num
  refine ⟨h3, by norm_num, by norm_num, by norm_num, by simp; norm_num, ?_, ?_, ?_⟩
  · exact (euclideanGeodesicSurface.weierstrassErdmann_ratio_iff h3 (by norm_num)
      (by norm_num)).mpr (Or.inr (by simp; norm_num))
  · rw [euclideanGeodesicSurface.graphMomentum_eq h3,
      euclideanGeodesicSurface.graphMomentum_eq h3]; simp; norm_num
  · rw [euclideanGeodesicSurface.graphHamiltonian_eq h3,
      euclideanGeodesicSurface.graphHamiltonian_eq h3]; simp; norm_num

/-- **Broken-extremal curve erratum counterexample for Theorem 5.1:**
Joining the two Euclidean graph extremals `u₁(v) = 3 exp(v / 3)` on `[-1, 0]` (`p = 1`) and
`u₂(v) = 3 exp(v)` on `[0, 1]` (`q = 3`) produces a continuous piecewise-`C¹` profile in
`euclideanGeodesicSurface.radialDomain` with `u(0) = 3` and `p * q = f(u(0))^2 / 3` whose
Hamiltonian-to-momentum ratios match at `v = 0`, yet both `graphMomentum` and `graphHamiltonian`
strictly jump at `v = 0`, ruling out both parametric and vertical piecewise-`C¹` weak local
minimality. -/
theorem weierstrassErdmann_broken_curve_counterexample :
    let S := euclideanGeodesicSurface
    let u : ℝ → ℝ := fun v ↦
      if v ≤ 0 then euclideanSpiral 3 (1 / 3) v else euclideanSpiral 3 1 v
    let p := derivWithin u (Icc (-1) 0) 0
    let q := derivWithin u (Icc 0 1) 0
    TauCeti.IsPiecewiseC1On u (-1) 1 ∧ (∀ v ∈ Icc (-1 : ℝ) 1, u v ∈ S.radialDomain) ∧
      S.IsGraphExtremal u (-1) 0 ∧ S.IsGraphExtremal u 0 1 ∧
      u 0 = 3 ∧ p = 1 ∧ q = 3 ∧
      p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q ∧ p * q = (S.warping (u 0)) ^ 2 / 3 ∧
      S.graphHamiltonian (u 0) p / S.graphMomentum (u 0) p =
        S.graphHamiltonian (u 0) q / S.graphMomentum (u 0) q ∧
      S.graphMomentum (u 0) p ≠ S.graphMomentum (u 0) q ∧
      S.graphHamiltonian (u 0) p ≠ S.graphHamiltonian (u 0) q ∧
      ¬ S.IsBrokenWeakLocalMinOn u (-1) 1 ∧
      ¬ S.IsWeakPiecewiseGraphLocalMinOn u (-1) 1 := by
  dsimp only
  set S := euclideanGeodesicSurface
  set u : ℝ → ℝ := fun v ↦
    if v ≤ 0 then euclideanSpiral 3 (1 / 3) v else euclideanSpiral 3 1 v
  have hu0 : u 0 = 3 := by simp [u, euclideanSpiral_apply]
  have heqL : EqOn u (euclideanSpiral 3 (1 / 3)) (Icc (-1) 0) := fun v hv ↦ ite_eq_left hv.2
  have heqR : EqOn u (euclideanSpiral 3 1) (Icc 0 1) := fun v hv ↦ by
    rcases hv.1.eq_or_lt with rfl | hgt <;> simp [u, euclideanSpiral_apply, not_le.mpr, *]
  have hextL : S.IsGraphExtremal u (-1) 0 := isGraphExtremal_congr heqL.symm
    (isGraphExtremal_euclideanSpiral (by norm_num) (by norm_num : (-1 : ℝ) < 0)).1
  have hextR : S.IsGraphExtremal u 0 1 := isGraphExtremal_congr heqR.symm
    (isGraphExtremal_euclideanSpiral (by norm_num) (by norm_num : (0 : ℝ) < 1)).1
  obtain ⟨_, hcd2L, hdomL, _, _⟩ := S.isGraphExtremal_iff_const_slope.mp hextL
  obtain ⟨_, hcd2R, hdomR, _, _⟩ := S.isGraphExtremal_iff_const_slope.mp hextR
  have huL := hcd2L.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have huR := hcd2R.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hu_pw :=
    isPiecewiseC1On_join (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) huL huR
  have hdom : ∀ v ∈ Icc (-1 : ℝ) 1, u v ∈ S.radialDomain := fun v hv ↦ by
    rcases le_or_gt v 0 with hle | hgt
    · exact hdomL v ⟨hv.1, hle⟩
    · exact hdomR v ⟨hgt.le, hv.2⟩
  have hp : derivWithin u (Icc (-1) 0) 0 = 1 := by
    rw [derivWithin_congr heqL (heqL ⟨by norm_num, le_rfl⟩)]
    have hd : HasDerivAt (euclideanSpiral 3 (1 / 3)) 1 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_mul (1 / 3 : ℝ)).congr_deriv
        (mul_one (1 / 3 : ℝ))).exp.const_mul (3 : ℝ)).congr_deriv (by simp)
    exact hd.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) 0 ⟨by norm_num, le_rfl⟩)
  have hq : derivWithin u (Icc 0 1) 0 = 3 := by
    rw [derivWithin_congr heqR (heqR ⟨le_rfl, by norm_num⟩)]
    have hd : HasDerivAt (euclideanSpiral 3 1) 3 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_mul (1 : ℝ)).congr_deriv
        (mul_one (1 : ℝ))).exp.const_mul (3 : ℝ)).congr_deriv (by simp)
    exact hd.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 0 ⟨le_rfl, by norm_num⟩)
  obtain ⟨_, hp0, hq0, hne, hprod, hratio, hmom, hham⟩ :=
    weierstrassErdmann_counterexample_one_three
  have hu0' :
      (if (0 : ℝ) ≤ 0 then euclideanSpiral 3 (1 / 3) 0 else euclideanSpiral 3 1 0) = 3 := hu0
  exact ⟨hu_pw, hdom, hextL, hextR, hu0, hp, hq, by rw [hp]; exact hp0, by rw [hq]; exact hq0,
    by rw [hp, hq]; exact hne, by rw [hu0', hp, hq]; exact hprod,
    by rw [hu0', hp, hq]; exact hratio, by rw [hu0', hp, hq]; exact hmom,
    by rw [hu0', hp, hq]; exact hham,
    S.not_isBrokenWeakLocalMin_of_corner (by norm_num) (by norm_num) huL huR hdom
      (by rw [hp, hq]; norm_num),
    S.not_isWeakPiecewiseGraphLocalMin_of_pos_corner (by norm_num) (by norm_num) huL huR hdom
      (by rw [hp]; norm_num) (by rw [hq]; norm_num) (by rw [hp, hq]; norm_num)⟩

end Papers.arxiv_2605_27029
