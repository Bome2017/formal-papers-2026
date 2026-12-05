module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bagherian, "Axiomatic Foundation of
   Quantum-Inspired Distance Metrics", arXiv:2603.00406 (v1), https://arxiv.org/abs/2603.00406.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00406.AxiomConsequences

/-!
# Characterization of Projective Metrics, Additivity Rigidity, and Superposition Sensitivity

Formalization of Maryam Bagherian's "Axiomatic Foundation of Quantum-Inspired Distance Metrics"
(`arXiv:2603.00406v1`, Subsection 4.1: unitary reduction, additivity rigidity, metric uniqueness
of the Fubini–Study distance, and superposition sensitivity of overlap profiles) under standard
Lean axioms:

1. **Unitary reduction and strict monotonicity**: radial Fubini–Study factorization
   `d([ψ], [φ]) = g(d_FS([ψ], [φ]))` (`unitary_reduction`), positivity and subadditivity for
   unitarily invariant metrics (`unitary_reduction_metric_pos`), the non-monotone metric
   counterexample `nonMonotoneUnitaryMetric` without two-level geodesic additivity, and strict
   monotonicity under two-level geodesic additivity (`unitary_reduction_strictMonoOn`).
2. **Additivity rigidity**: exact interval additivity `g(θ₁ + θ₂) = g(θ₁) + g(θ₂)` on `[0, π / 2]`
   and Cauchy linearity `d = c d_FS` (`additivity_rigidity_profile`, `additivity_rigidity`).
3. **Metric uniqueness of the Fubini–Study distance**: axiomatic metric characterization up to a
   positive scalar multiple (`fubiniStudy_uniqueness_metric_iff`).
4. **Superposition sensitivity of overlap-decreasing profiles**: explicit overlap formula on
   orthogonal two-level subspaces (`innerNorm_superposition`) and strict positivity on distinct
   coherent superpositions of orthogonal rays (`isSuperpositionSensitive_ofOverlapProfile`).

Smooth Riemannian metrics, unitary Riemannian rigidity, combined Fubini–Study uniqueness, and the
pure-state Bures radial reparameterization from Subsection 4.1 are formalized in
`Papers.«arxiv-2603.00406».RiemannianRigidity`.

## Main declarations

- `Papers.arxiv-2603.00406.eqOn_Icc_of_eq_fubiniStudyDist_profile`,
  `Papers.arxiv-2603.00406.unitary_reduction`,
  `Papers.arxiv-2603.00406.unitary_reduction_metric_pos`.
- `Papers.arxiv-2603.00406.nonMonotoneProfile`,
  `Papers.arxiv-2603.00406.nonMonotoneUnitaryMetric`,
  `Papers.arxiv-2603.00406.isProjectiveMetric_nonMonotoneUnitaryMetric`,
  `Papers.arxiv-2603.00406.nonMonotoneUnitaryMetric_counterexample`,
  `Papers.arxiv-2603.00406.unitary_reduction_strictMonoOn`.
- `Papers.arxiv-2603.00406.additivity_rigidity_profile`,
  `Papers.arxiv-2603.00406.additivity_rigidity`.
- `Papers.arxiv-2603.00406.fubiniStudy_uniqueness_metric_iff`.
- `Papers.arxiv-2603.00406.innerNorm_superposition`,
  `Papers.arxiv-2603.00406.isSuperpositionSensitive_ofOverlapProfile`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.00406v1`), Subsection 4.1
(`\label{subsec:char}`, lines 1191–1302, 1343–1352, and 1441–1469):

- `\label{thm:unitary_reduction}` (lines 1191–1236): `eqOn_Icc_of_eq_fubiniStudyDist_profile`,
  `unitary_reduction`, `unitary_reduction_metric_pos`, `nonMonotoneProfile`,
  `nonMonotoneUnitaryMetric`, `isProjectiveMetric_nonMonotoneUnitaryMetric`,
  `nonMonotoneUnitaryMetric_counterexample`, `unitary_reduction_strictMonoOn`.
- `\label{thm:additivity_rigidity}` (lines 1237–1302): `additivity_rigidity_profile`,
  `additivity_rigidity`.
- `\label{cor:fs_uniqueness}`(i) (lines 1343–1352): `fubiniStudy_uniqueness_metric_iff`.
- `\label{thm:superposition-char}` (lines 1441–1469): `innerNorm_superposition`,
  `isSuperpositionSensitive_ofOverlapProfile`.

## Formalization notes

In Theorem IV.1 (`main.tex`, `arXiv:2603.00406v1`, line 1205 and lines
1234–1235), the final sentence states that if $d$ is a unitarily invariant metric on
$\mathcal{P}(\mathcal{H})$, then the radial profile $g : [0, \pi / 2] \to \mathbb{R}_{\ge 0}$ is
strictly increasing, citing Theorem III.10 (`overlap_monotone`), which additionally
assumes Two-Level Geodesic Additivity. Without Two-Level Geodesic Additivity,
$d(p, q) = \sin((3 / 2) d_{\mathrm{FS}}(p, q))$ (`nonMonotoneUnitaryMetric`) is a genuine
unitarily invariant metric on $\mathbb{C}P^n$ for every $n \ge 1$, yet its profile
$g(\theta) = \sin(3\theta / 2)$ satisfies $g(\pi / 3) = 1 > \sqrt{2} / 2 = g(\pi / 2)$
(`nonMonotoneUnitaryMetric_counterexample`). Including `IsTwoLevelGeodesicAdditive d` restores
strict monotonicity (`unitary_reduction_strictMonoOn`).
-/

public section

noncomputable section

open Set
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2603_00406

/-! ### 1. Unitary Reduction and Non-Monotone Metric Counterexample -/

section UnitaryReduction

private lemma standard_geodesic_ray {n : ℕ} (hn : 1 ≤ n) :
    ∃ γ : ℝ → TauCeti.ComplexProjectiveSpace n,
      (∀ {θ₁ θ₂ : ℝ}, θ₁ ≤ θ₂ → θ₂ - θ₁ ≤ Real.pi / 2 →
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist (γ θ₁) (γ θ₂) = θ₂ - θ₁) ∧
      (∀ {θ₁ θ₂ θ₃ : ℝ}, 0 ≤ θ₁ → θ₁ ≤ θ₂ → θ₂ ≤ θ₃ → θ₃ ≤ Real.pi / 2 →
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist (γ θ₁) (γ θ₃) =
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist (γ θ₁) (γ θ₂) +
            TauCeti.ComplexProjectiveSpace.fubiniStudyDist (γ θ₂) (γ θ₃)) := by
  let v₁ : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single 0 1
  let v₂ : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single ⟨1, Nat.succ_lt_succ hn⟩ 1
  have hv₁ : ‖v₁‖ = 1 := by simp [v₁]
  have hv₂ : ‖v₂‖ = 1 := by simp [v₂]
  have horth : ⟪v₁, v₂⟫_ℂ = 0 := by simp [v₁, v₂, EuclideanSpace.inner_single_right]
  exact ⟨twoLevelGeodesicRay hv₁ hv₂ horth,
    fun h12 hpi ↦ fubiniStudyDist_twoLevelGeodesicRay hv₁ hv₂ horth h12 hpi,
    fun h0 h12 h23 h3 ↦ fubiniStudyDist_twoLevelGeodesicRay_additive hv₁ hv₂ horth h0 h12 h23 h3⟩

/-- Any two radial Fubini–Study profiles representing the same distance on `ℂPⁿ` (`1 ≤ n`)
coincide on `[0, π / 2]`. -/
theorem eqOn_Icc_of_eq_fubiniStudyDist_profile {n : ℕ} (hn : 1 ≤ n)
    {d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ}
    {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ∀ p q, d p q = g₁ (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q))
    (hg₂ : ∀ p q, d p q = g₂ (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q)) :
    EqOn g₁ g₂ (Icc 0 (Real.pi / 2)) := by
  obtain ⟨γ, hγ_fs, _⟩ := standard_geodesic_ray hn
  intro θ hθ
  have hfs : TauCeti.ComplexProjectiveSpace.fubiniStudyDist (γ 0) (γ θ) = θ := by
    rw [hγ_fs hθ.1 (by linarith [hθ.2]), sub_zero]
  rw [← hfs, ← hg₁ (γ 0) (γ θ), hg₂ (γ 0) (γ θ)]

/-- Unitary reduction: every nonnegative unitarily invariant function `d` on `ℂPⁿ` (which is
automatically ray well-defined on nonzero Hilbert-space vectors) factors through the Fubini–Study
distance via a nonnegative radial profile `g : ℝ → ℝ` on `[0, π / 2]`. -/
theorem unitary_reduction {n : ℕ}
    {d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ}
    (hd0 : IsNonnegDist d) (hunit : IsUnitaryInvariantDist d) :
    IsRayWellDefinedOnNeZero (fun ψ φ : {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0} ↦
        d (TauCeti.ComplexProjectiveSpace.ofNeZero ψ.1 ψ.2)
          (TauCeti.ComplexProjectiveSpace.ofNeZero φ.1 φ.2)) ∧
      ∃ g : ℝ → ℝ,
        (∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 ≤ g θ) ∧
        ∀ p q : TauCeti.ComplexProjectiveSpace n,
          d p q = g (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) := by
  refine ⟨isRayWellDefinedOnNeZero_comp_ofNeZero d, ?_⟩
  obtain ⟨f, hf0, hf⟩ := overlap_dependence hunit
  refine ⟨fun θ ↦ f (Real.cos θ), fun θ hθ ↦ hf0 hd0 (Real.cos θ)
    ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩, Real.cos_le_one θ⟩,
    fun p q ↦ ?_⟩
  rw [hf p q, ← TauCeti.ComplexProjectiveSpace.cos_fubiniStudyDist p q]

/-- Without geodesic additivity, every radial profile `g` representing a unitarily invariant metric
`d` on `ℂPⁿ` (`1 ≤ n`) satisfies `g 0 = 0`, `g θ > 0` on `(0, π / 2]`, and subadditivity on
`[0, π / 2]`. -/
theorem unitary_reduction_metric_pos {n : ℕ} (hn : 1 ≤ n)
    {d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ}
    (hmet : IsProjectiveMetric d) (hunit : IsUnitaryInvariantDist d) :
    ∃ g : ℝ → ℝ,
      (∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 ≤ g θ) ∧
      (∀ p q : TauCeti.ComplexProjectiveSpace n,
        d p q = g (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q)) ∧
      g 0 = 0 ∧
      (∀ θ ∈ Ioc (0 : ℝ) (Real.pi / 2), 0 < g θ) ∧
      ∀ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → 0 ≤ θ₂ → θ₁ + θ₂ ≤ Real.pi / 2 →
        g (θ₁ + θ₂) ≤ g θ₁ + g θ₂ := by
  obtain ⟨hd0, _, hnd, htri⟩ := (isProjectiveMetric_iff d).mp hmet
  obtain ⟨_, g, hg0, hg⟩ := unitary_reduction hd0 hunit
  obtain ⟨γ, hγ_fs, _⟩ := standard_geodesic_ray hn
  refine ⟨g, hg0, hg, ?_, ?_, ?_⟩
  · have hself : d (γ 0) (γ 0) = 0 := ((isNonDegenerateDist_def d).mp hnd _ _).mpr rfl
    rwa [hg (γ 0) (γ 0), TauCeti.ComplexProjectiveSpace.fubiniStudyDist_self] at hself
  · intro θ hθ
    have hfs : TauCeti.ComplexProjectiveSpace.fubiniStudyDist (γ 0) (γ θ) = θ := by
      rw [hγ_fs hθ.1.le (by linarith [hθ.2]), sub_zero]
    have hne : γ 0 ≠ γ θ := fun heq ↦ by
      rw [heq, TauCeti.ComplexProjectiveSpace.fubiniStudyDist_self] at hfs; linarith [hθ.1]
    have hdpos : 0 < d (γ 0) (γ θ) := lt_of_le_of_ne ((isNonnegDist_def d).mp hd0 _ _)
      (fun h0 ↦ hne (((isNonDegenerateDist_def d).mp hnd _ _).mp h0.symm))
    rwa [hg (γ 0) (γ θ), hfs] at hdpos
  · intro θ₁ θ₂ h1 h2 h12
    have h := (isTriangleDist_def d).mp htri (γ 0) (γ θ₁) (γ (θ₁ + θ₂))
    rwa [hg (γ 0) (γ (θ₁ + θ₂)), hg (γ 0) (γ θ₁), hg (γ θ₁) (γ (θ₁ + θ₂)),
      hγ_fs (by linarith) (by linarith), sub_zero, hγ_fs h1 (by linarith), sub_zero,
      hγ_fs (by linarith) (by linarith), add_sub_cancel_left] at h

/-- Non-monotone radial profile `g(θ) = sin((3 / 2) θ)` on `[0, π / 2]`. -/
def nonMonotoneProfile (θ : ℝ) : ℝ :=
  Real.sin ((3 / 2 : ℝ) * θ)

/-- Definitional unfolding of `nonMonotoneProfile`. -/
theorem nonMonotoneProfile_def (θ : ℝ) :
    nonMonotoneProfile θ = Real.sin ((3 / 2 : ℝ) * θ) := by
  unfold nonMonotoneProfile; rfl

/-- Projective metric `d(p, q) = sin((3 / 2) d_FS(p, q))` on `ℂPⁿ`, which is unitarily invariant
and satisfies all metric axioms yet has a non-monotone radial profile on `[0, π / 2]`. -/
def nonMonotoneUnitaryMetric (n : ℕ) (p q : TauCeti.ComplexProjectiveSpace n) : ℝ :=
  nonMonotoneProfile (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q)

/-- Definitional unfolding of `nonMonotoneUnitaryMetric`. -/
theorem nonMonotoneUnitaryMetric_def (n : ℕ) (p q : TauCeti.ComplexProjectiveSpace n) :
    nonMonotoneUnitaryMetric n p q =
      nonMonotoneProfile (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) := by
  unfold nonMonotoneUnitaryMetric; rfl

private lemma sin_le_sin_add_sin_of_triangle_ordered {x y z : ℝ}
    (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx_ub : x ≤ 3 * Real.pi / 4)
    (hz_ub : z ≤ 3 * Real.pi / 4)
    (hz_le : z ≤ x + y) (hx_le : x ≤ z + y) :
    Real.sin z ≤ Real.sin x + Real.sin y := by
  have hpi := Real.pi_pos
  have hx0 : 0 ≤ x := hy0.trans hyx
  rcases le_or_gt x (Real.pi / 2) with hx_pi2 | hx_gt
  · rcases le_or_gt (x + y) (Real.pi / 2) with hxy_le | hxy_gt
    · have h1 : Real.sin z ≤ Real.sin (x + y) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hxy_le hz_le
      rw [Real.sin_add] at h1
      have hsx := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith)
      have hsy := Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith)
      nlinarith [Real.cos_le_one x, Real.cos_le_one y]
    · have hsub_le : Real.pi / 2 - x ≤ y := by linarith
      have hsin_ge : Real.cos x ≤ Real.sin y := by
        rw [← Real.sin_pi_div_two_sub]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (hyx.trans hx_pi2) hsub_le
      have hsx := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith)
      have hcx := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hx_pi2⟩
      have hsq : 1 ≤ (Real.sin x + Real.cos x) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq x]
      have h1 : 1 ≤ Real.sin x + Real.cos x := by nlinarith
      linarith [Real.sin_le_one z]
  · rcases le_or_gt (Real.pi / 4) y with hy_pi4 | hy_lt
    · have hs_ge : ∀ t : ℝ, Real.pi / 4 ≤ t → t ≤ 3 * Real.pi / 4 → Real.sqrt 2 / 2 ≤ Real.sin t :=
        fun t ht1 ht2 ↦ by
          rw [← Real.sin_pi_div_four]
          rcases le_or_gt t (Real.pi / 2) with hle | hgt
          · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle ht1
          · rw [← Real.sin_pi_sub t]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have h1 := hs_ge x (by linarith) hx_ub
      have h2 := hs_ge y hy_pi4 (hyx.trans hx_ub)
      have hrt2 : 1 < Real.sqrt 2 := by
        nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [Real.sin_le_one z]
    · rcases le_or_gt (x - Real.pi / 2) y with hxy_diff | hxy_lt
      · have hsin_ge : -Real.cos x ≤ Real.sin y := by
          have hid : Real.sin (x - Real.pi / 2) = -Real.cos x := by
            rw [show x - Real.pi / 2 = -(Real.pi / 2 - x) by ring, Real.sin_neg,
              Real.sin_pi_div_two_sub]
          rw [← hid]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hxy_diff
        have hsx := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith)
        have hcx_le : Real.cos x ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le hx_gt.le (by linarith)
        have hsq : 1 ≤ (Real.sin x - Real.cos x) ^ 2 := by
          nlinarith [Real.sin_sq_add_cos_sq x]
        have h1 : 1 ≤ Real.sin x - Real.cos x := by nlinarith
        linarith [Real.sin_le_one z]
      · have hz_ge : x - y ≤ z := by linarith
        have hsin_z : Real.sin z ≤ Real.sin (x - y) := by
          rw [← Real.sin_pi_sub z, ← Real.sin_pi_sub (x - y)]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
        rw [Real.sin_sub] at hsin_z
        have hsx := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith)
        have hsy := Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith)
        nlinarith [Real.cos_le_one y, Real.neg_one_le_cos x]

private lemma sin_le_sin_add_sin_of_triangle {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx_ub : x ≤ 3 * Real.pi / 4)
    (hy0 : 0 ≤ y) (hy_ub : y ≤ 3 * Real.pi / 4)
    (hz_ub : z ≤ 3 * Real.pi / 4)
    (hz_le : z ≤ x + y) (hx_le : x ≤ z + y) (hy_le : y ≤ z + x) :
    Real.sin z ≤ Real.sin x + Real.sin y := by
  rcases le_total y x with hyx | hxy
  · exact sin_le_sin_add_sin_of_triangle_ordered hy0 hyx hx_ub hz_ub hz_le hx_le
  · rw [add_comm (Real.sin x)]
    exact sin_le_sin_add_sin_of_triangle_ordered hx0 hxy hy_ub hz_ub (by linarith) hy_le

/-- `nonMonotoneUnitaryMetric n` is a unitarily invariant projective metric (and quantum-inspired
metric) on `ℂPⁿ` for every `n`. -/
theorem isProjectiveMetric_nonMonotoneUnitaryMetric (n : ℕ) :
    IsProjectiveMetric (nonMonotoneUnitaryMetric n) ∧
      IsUnitaryInvariantDist (nonMonotoneUnitaryMetric n) ∧
      IsQuantumInspiredMetric (nonMonotoneUnitaryMetric n) := by
  have hpi := Real.pi_pos
  have hnonneg : IsNonnegDist (nonMonotoneUnitaryMetric n) := (isNonnegDist_def _).mpr fun p q ↦ by
    rw [nonMonotoneUnitaryMetric_def, nonMonotoneProfile_def]
    exact Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p q])
      (by linarith [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two p q])
  have hsymm : IsSymmDist (nonMonotoneUnitaryMetric n) := (isSymmDist_def _).mpr fun p q ↦ by
    rw [nonMonotoneUnitaryMetric_def, nonMonotoneUnitaryMetric_def,
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist_comm]
  have hnd : IsNonDegenerateDist (nonMonotoneUnitaryMetric n) :=
    (isNonDegenerateDist_def _).mpr fun p q ↦ by
      rw [nonMonotoneUnitaryMetric_def, nonMonotoneProfile_def]
      refine ⟨fun h0 ↦ ?_, fun hpq ↦ by subst hpq; simp⟩
      by_contra hne
      have hpos := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_pos_iff.mpr hne
      have hub := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two p q
      linarith [Real.sin_pos_of_pos_of_lt_pi (x := (3 / 2 : ℝ) *
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) (by linarith) (by linarith)]
  have htri : IsTriangleDist (nonMonotoneUnitaryMetric n) :=
    (isTriangleDist_def _).mpr fun p q r ↦ by
      rw [nonMonotoneUnitaryMetric_def, nonMonotoneUnitaryMetric_def, nonMonotoneUnitaryMetric_def,
        nonMonotoneProfile_def, nonMonotoneProfile_def, nonMonotoneProfile_def]
      have hpq0 := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p q
      have hqr0 := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg q r
      have hpq1 := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two p q
      have hqr1 := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two q r
      have hpr1 := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two p r
      have ht1 := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle p q r
      have ht2 : TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q ≤
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist p r +
            TauCeti.ComplexProjectiveSpace.fubiniStudyDist q r := by
        simpa only [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_comm r q] using
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle p r q
      have ht3 : TauCeti.ComplexProjectiveSpace.fubiniStudyDist q r ≤
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist p r +
            TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q := by
        have h := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle q p r
        rwa [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_comm q p, add_comm] at h
      exact sin_le_sin_add_sin_of_triangle
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)
  have hunit : IsUnitaryInvariantDist (nonMonotoneUnitaryMetric n) :=
    (isUnitaryInvariantDist_def _).mpr fun U p q ↦ by
      rw [nonMonotoneUnitaryMetric_def, nonMonotoneUnitaryMetric_def,
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist_smul]
  have hsup : IsSuperpositionSensitive (nonMonotoneUnitaryMetric n) :=
    isSuperpositionSensitive_of_isNonnegDist_isNonDegenerateDist _ hnonneg hnd
  have hqid : IsQuantumInspiredDist (nonMonotoneUnitaryMetric n) :=
    (isQuantumInspiredDist_def _).mpr ⟨hnonneg, hunit, hsup⟩
  exact ⟨(isProjectiveMetric_iff _).mpr ⟨hnonneg, hsymm, hnd, htri⟩, hunit,
    (isQuantumInspiredMetric_def _).mpr ⟨hqid, hnd, htri⟩⟩

/-- Value of `nonMonotoneProfile` at `π / 3`: `g(π / 3) = 1`. -/
theorem nonMonotoneProfile_pi_div_three :
    nonMonotoneProfile (Real.pi / 3) = 1 := by
  rw [nonMonotoneProfile_def, show (3 / 2 : ℝ) * (Real.pi / 3) = Real.pi / 2 by ring,
    Real.sin_pi_div_two]

/-- Value of `nonMonotoneProfile` at `π / 2`: `g(π / 2) = √2 / 2`. -/
theorem nonMonotoneProfile_pi_div_two :
    nonMonotoneProfile (Real.pi / 2) = Real.sqrt 2 / 2 := by
  rw [nonMonotoneProfile_def, show (3 / 2 : ℝ) * (Real.pi / 2) = Real.pi - Real.pi / 4 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_four]

/-- Counterexample to strict monotonicity without Two-Level Geodesic Additivity: for `1 ≤ n`,
`nonMonotoneUnitaryMetric n` is a unitarily invariant projective metric on `ℂPⁿ`, yet no
representing radial profile on `[0, π / 2]` is monotone, and concrete rays at Fubini–Study angles
`π / 3 < π / 2` reverse distance order. -/
theorem nonMonotoneUnitaryMetric_counterexample {n : ℕ} (hn : 1 ≤ n) :
    IsProjectiveMetric (nonMonotoneUnitaryMetric n) ∧
      IsUnitaryInvariantDist (nonMonotoneUnitaryMetric n) ∧
      ¬ MonotoneOn nonMonotoneProfile (Icc 0 (Real.pi / 2)) ∧
      ¬ StrictMonoOn nonMonotoneProfile (Icc 0 (Real.pi / 2)) ∧
      ¬ IsTwoLevelGeodesicAdditive (nonMonotoneUnitaryMetric n) ∧
      (∀ g : ℝ → ℝ,
        (∀ p q : TauCeti.ComplexProjectiveSpace n,
          nonMonotoneUnitaryMetric n p q =
            g (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q)) →
        ¬ MonotoneOn g (Icc 0 (Real.pi / 2))) ∧
      ∃ p q₁ q₂ : TauCeti.ComplexProjectiveSpace n,
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q₁ = Real.pi / 3 ∧
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q₂ = Real.pi / 2 ∧
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q₁ <
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q₂ ∧
        nonMonotoneUnitaryMetric n p q₂ < nonMonotoneUnitaryMetric n p q₁ := by
  have hpi := Real.pi_pos
  obtain ⟨hm, hu, _⟩ := isProjectiveMetric_nonMonotoneUnitaryMetric n
  have hrt2_lt : Real.sqrt 2 / 2 < 1 := by
    have hlt : Real.sqrt 2 < 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hnot_mono : ¬ MonotoneOn nonMonotoneProfile (Icc 0 (Real.pi / 2)) := fun hmono ↦ by
    have hle := hmono ⟨by positivity, by linarith⟩ ⟨by positivity, le_rfl⟩
      (by linarith : Real.pi / 3 ≤ Real.pi / 2)
    rw [nonMonotoneProfile_pi_div_three, nonMonotoneProfile_pi_div_two] at hle
    linarith
  obtain ⟨γ, hγ_fs, hγ_add⟩ := standard_geodesic_ray hn
  have hfs1 : TauCeti.ComplexProjectiveSpace.fubiniStudyDist (γ 0) (γ (Real.pi / 3)) =
      Real.pi / 3 := by rw [hγ_fs (by positivity) (by linarith), sub_zero]
  have hfs2 : TauCeti.ComplexProjectiveSpace.fubiniStudyDist (γ 0) (γ (Real.pi / 2)) =
      Real.pi / 2 := by rw [hγ_fs (by positivity) (by linarith), sub_zero]
  refine ⟨hm, hu, hnot_mono, fun hs ↦ hnot_mono hs.monotoneOn, ?_, ?_,
    γ 0, γ (Real.pi / 3), γ (Real.pi / 2), hfs1, hfs2, by linarith, ?_⟩
  · intro hgeo
    have hadd := (isTwoLevelGeodesicAdditive_def _).mp hgeo
      (γ 0) (γ (Real.pi / 3)) (γ (Real.pi / 2))
      (hγ_add le_rfl (by positivity) (by linarith) le_rfl)
    have hpos : 0 ≤ nonMonotoneUnitaryMetric n (γ (Real.pi / 3)) (γ (Real.pi / 2)) :=
      (isNonnegDist_def _).mp ((isProjectiveMetric_iff _).mp hm).1 _ _
    rw [nonMonotoneUnitaryMetric_def, nonMonotoneUnitaryMetric_def, hfs1, hfs2,
      nonMonotoneProfile_pi_div_three, nonMonotoneProfile_pi_div_two] at hadd
    linarith
  · intro g hg hmono
    have heq := eqOn_Icc_of_eq_fubiniStudyDist_profile hn hg (nonMonotoneUnitaryMetric_def n)
    exact hnot_mono (hmono.congr heq)
  · rw [nonMonotoneUnitaryMetric_def, nonMonotoneUnitaryMetric_def, hfs1, hfs2,
      nonMonotoneProfile_pi_div_three, nonMonotoneProfile_pi_div_two]
    exact hrt2_lt

/-- Repaired unitary reduction for metrics: for `1 ≤ n`, any unitarily invariant projective metric
`d` on `ℂPⁿ` satisfying Two-Level Geodesic Additivity admits a radial profile `g` on `[0, π / 2]`
with `g 0 = 0` and `StrictMonoOn g (Icc 0 (π / 2))` (and every representing profile shares these
properties). -/
theorem unitary_reduction_strictMonoOn {n : ℕ} (hn : 1 ≤ n)
    {d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ}
    (hmet : IsProjectiveMetric d) (hunit : IsUnitaryInvariantDist d)
    (hgeo : IsTwoLevelGeodesicAdditive d) :
    (∃ g : ℝ → ℝ,
      (∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 ≤ g θ) ∧
      g 0 = 0 ∧
      StrictMonoOn g (Icc 0 (Real.pi / 2)) ∧
      ∀ p q : TauCeti.ComplexProjectiveSpace n,
        d p q = g (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q)) ∧
    ∀ g' : ℝ → ℝ,
      (∀ p q : TauCeti.ComplexProjectiveSpace n,
        d p q = g' (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q)) →
      g' 0 = 0 ∧ StrictMonoOn g' (Icc 0 (Real.pi / 2)) := by
  obtain ⟨_, _, hnd, htri⟩ := (isProjectiveMetric_iff d).mp hmet
  obtain ⟨f, hf, hf1, hfpos, hfanti, _⟩ :=
    classification_quantum_inspired_metrics hn hunit hnd hgeo htri
  let g : ℝ → ℝ := fun θ ↦ f (Real.cos θ)
  have hg_rep :
      ∀ p q, d p q = g (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q) := fun p q ↦ by
    rw [hf p q, ← TauCeti.ComplexProjectiveSpace.cos_fubiniStudyDist p q]
  have hg0 : g 0 = 0 := by simp [g, hf1]
  have hg_nonneg : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 ≤ g θ := fun θ hθ ↦ by
    dsimp [g]
    rcases (Real.cos_le_one θ).eq_or_lt with h1 | hlt
    · rw [h1, hf1]
    · exact (hfpos _ ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩, hlt⟩).le
  have hg_strict : StrictMonoOn g (Icc 0 (Real.pi / 2)) := fun θ₁ hθ₁ θ₂ hθ₂ hlt ↦ by
    dsimp [g]
    exact hfanti
      ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ₂.1], hθ₂.2⟩, Real.cos_le_one _⟩
      ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ₁.1], hθ₁.2⟩, Real.cos_le_one _⟩
      (Real.cos_lt_cos_of_nonneg_of_le_pi hθ₁.1 (by linarith [Real.pi_pos, hθ₂.2]) hlt)
  refine ⟨⟨g, hg_nonneg, hg0, hg_strict, hg_rep⟩, fun g' hg' ↦ ?_⟩
  have heq := eqOn_Icc_of_eq_fubiniStudyDist_profile hn hg_rep hg'
  refine ⟨(heq ⟨le_rfl, (half_pos Real.pi_pos).le⟩).symm.trans hg0, fun a ha b hb hab ↦ ?_⟩
  rw [← heq ha, ← heq hb]
  exact hg_strict ha hb hab

end UnitaryReduction

/-! ### 2. Additivity Rigidity -/

section AdditivityRigidity

private lemma cauchy_linear_on_Icc {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hnonneg : ∀ θ ∈ Icc 0 L, 0 ≤ g θ)
    (hadd : ∀ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → 0 ≤ θ₂ → θ₁ + θ₂ ≤ L → g (θ₁ + θ₂) = g θ₁ + g θ₂) :
    ∀ θ ∈ Icc 0 L, g θ = (g L / L) * θ := by
  have hg0 : g 0 = 0 := by
    have h := hadd 0 0 le_rfl le_rfl (by linarith)
    rw [add_zero] at h; linarith
  have hmono : MonotoneOn g (Icc 0 L) := fun a ha b hb hab ↦ by
    have h := hadd a (b - a) ha.1 (sub_nonneg.mpr hab) (by linarith [hb.2])
    rw [add_sub_cancel] at h
    linarith [hnonneg (b - a) ⟨sub_nonneg.mpr hab, by linarith [ha.1, hb.2]⟩]
  have hnat : ∀ (k : ℕ) {t : ℝ}, 0 ≤ t → (k : ℝ) * t ≤ L → g ((k : ℝ) * t) = (k : ℝ) * g t := by
    intro k
    induction k with
    | zero => intro t _ _; simp [hg0]
    | succ k ih =>
      intro t ht hkt
      push_cast at hkt ⊢
      have hk0 : 0 ≤ (k : ℝ) * t := mul_nonneg (Nat.cast_nonneg k) ht
      rw [show ((k : ℝ) + 1) * t = (k : ℝ) * t + t by ring, hadd _ _ hk0 ht (by linarith),
        ih ht (by linarith)]
      ring
  have hgrid : ∀ {N k : ℕ}, 1 ≤ N → k ≤ N →
      g ((k : ℝ) * (L / (N : ℝ))) = (g L / L) * ((k : ℝ) * (L / (N : ℝ))) := by
    intro N k hN hk
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht0 : 0 ≤ L / (N : ℝ) := div_nonneg hL.le hNpos.le
    have hNL : g L = (N : ℝ) * g (L / (N : ℝ)) := by
      have h := hnat N ht0 (by rw [mul_div_cancel₀ L hNpos.ne'])
      rwa [mul_div_cancel₀ L hNpos.ne'] at h
    have hk_le : (k : ℝ) * (L / (N : ℝ)) ≤ L := by
      have hkN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
      calc (k : ℝ) * (L / (N : ℝ)) ≤ (N : ℝ) * (L / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hkN ht0
        _ = L := mul_div_cancel₀ L hNpos.ne'
    rw [hnat k ht0 hk_le, hNL]
    field_simp [hL.ne', hNpos.ne']
  let c : ℝ := g L / L
  have hc0 : 0 ≤ c := div_nonneg (hnonneg L ⟨hL.le, le_rfl⟩) hL.le
  intro θ hθ
  rcases hθ.1.eq_or_lt with rfl | hθ_pos
  · simp [hg0]
  rcases hθ.2.eq_or_lt with heq | hθ_lt
  · rw [heq]; exact (div_mul_cancel₀ (g L) hL.ne').symm
  change g θ = c * θ
  refine le_antisymm ?_ ?_
  · by_contra hgt
    push Not at hgt
    set δ : ℝ := g θ - c * θ
    have hδ : 0 < δ := sub_pos.mpr hgt
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (max (L / (L - θ)) (g L / δ)))
    have hN1_real : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    have hN1 : 1 ≤ N := by exact_mod_cast hN1_real.le
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN_L : L / (L - θ) < (N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN_gt
    have hN_δ : g L / δ < (N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN_gt
    let k : ℕ := ⌊(N : ℝ) * θ / L⌋₊
    have hx0 : 0 ≤ (N : ℝ) * θ / L := by positivity
    have hkx : (k : ℝ) ≤ (N : ℝ) * θ / L := Nat.floor_le hx0
    have hxk1 : (N : ℝ) * θ / L < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk1_lt_N : (k : ℝ) + 1 < (N : ℝ) := by
      have h1 : L < (N : ℝ) * (L - θ) := (div_lt_iff₀ (sub_pos.mpr hθ_lt)).mp hN_L
      have h2 : (N : ℝ) * θ / L + 1 < (N : ℝ) := by
        rw [div_add_one hL.ne', div_lt_iff₀ hL]; linarith
      linarith
    have hk1_le : k + 1 ≤ N := by
      have hlt : k + 1 < N := by exact_mod_cast hk1_lt_N
      exact hlt.le
    let xR : ℝ := ((k + 1 : ℕ) : ℝ) * (L / (N : ℝ))
    have hθ_le_xR : θ ≤ xR := by
      dsimp [xR]; push_cast
      have hmul := mul_lt_mul_of_pos_right hxk1 (div_pos hL hNpos)
      have hlhs : ((N : ℝ) * θ / L) * (L / (N : ℝ)) = θ := by field_simp [hL.ne', hNpos.ne']
      linarith
    have hxR_le_L : xR ≤ L := by
      dsimp [xR]
      have hkN : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk1_le
      calc ((k + 1 : ℕ) : ℝ) * (L / (N : ℝ)) ≤ (N : ℝ) * (L / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hkN (div_nonneg hL.le hNpos.le)
        _ = L := mul_div_cancel₀ L hNpos.ne'
    have hg_le : g θ ≤ c * xR := by
      calc g θ ≤ g xR := hmono hθ ⟨hθ_pos.le.trans hθ_le_xR, hxR_le_L⟩ hθ_le_xR
        _ = c * xR := hgrid hN1 hk1_le
    have hxR_sub : xR - θ ≤ L / (N : ℝ) := by
      dsimp [xR]; push_cast
      have hmul := mul_le_mul_of_nonneg_right hkx (div_nonneg hL.le hNpos.le)
      have hlhs : ((N : ℝ) * θ / L) * (L / (N : ℝ)) = θ := by field_simp [hL.ne', hNpos.ne']
      linarith
    have hdiff : δ ≤ g L / (N : ℝ) := by
      calc δ = g θ - c * θ := rfl
        _ ≤ c * (xR - θ) := by linarith
        _ ≤ c * (L / (N : ℝ)) := mul_le_mul_of_nonneg_left hxR_sub hc0
        _ = g L / (N : ℝ) := by dsimp [c]; field_simp [hL.ne', hNpos.ne']
    have hlt_gL : g L < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN_δ
    have hle_gL : (N : ℝ) * δ ≤ g L := (le_div_iff₀' hNpos).mp hdiff
    linarith
  · by_contra hlt
    push Not at hlt
    set δ : ℝ := c * θ - g θ
    have hδ : 0 < δ := sub_pos.mpr hlt
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (g L / δ))
    have hN1_real : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    have hN1 : 1 ≤ N := by exact_mod_cast hN1_real.le
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN_δ : g L / δ < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    let k : ℕ := ⌊(N : ℝ) * θ / L⌋₊
    have hx0 : 0 ≤ (N : ℝ) * θ / L := by positivity
    have hkx : (k : ℝ) ≤ (N : ℝ) * θ / L := Nat.floor_le hx0
    have hxk1 : (N : ℝ) * θ / L < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_le_N : k ≤ N := by
      have hkN_real : (k : ℝ) ≤ (N : ℝ) := by
        calc (k : ℝ) ≤ (N : ℝ) * θ / L := hkx
          _ ≤ (N : ℝ) * L / L := by gcongr
          _ = (N : ℝ) := mul_div_cancel_right₀ (N : ℝ) hL.ne'
      exact Nat.cast_le.mp hkN_real
    let xL : ℝ := (k : ℝ) * (L / (N : ℝ))
    have hxL0 : 0 ≤ xL := by dsimp [xL]; positivity
    have hxL_le_θ : xL ≤ θ := by
      dsimp [xL]
      have hmul := mul_le_mul_of_nonneg_right hkx (div_nonneg hL.le hNpos.le)
      have hrhs : ((N : ℝ) * θ / L) * (L / (N : ℝ)) = θ := by field_simp [hL.ne', hNpos.ne']
      linarith
    have hcxL_le : c * xL ≤ g θ := by
      calc c * xL = g xL := (hgrid hN1 hk_le_N).symm
        _ ≤ g θ := hmono ⟨hxL0, hxL_le_θ.trans hθ_lt.le⟩ hθ hxL_le_θ
    have hθ_sub : θ - xL ≤ L / (N : ℝ) := by
      dsimp [xL]
      have hmul := mul_lt_mul_of_pos_right hxk1 (div_pos hL hNpos)
      have hlhs : ((N : ℝ) * θ / L) * (L / (N : ℝ)) = θ := by field_simp [hL.ne', hNpos.ne']
      linarith
    have hdiff : δ ≤ g L / (N : ℝ) := by
      calc δ = c * θ - g θ := rfl
        _ ≤ c * (θ - xL) := by linarith
        _ ≤ c * (L / (N : ℝ)) := mul_le_mul_of_nonneg_left hθ_sub hc0
        _ = g L / (N : ℝ) := by dsimp [c]; field_simp [hL.ne', hNpos.ne']
    have hlt_gL : g L < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN_δ
    have hle_gL : (N : ℝ) * δ ≤ g L := (le_div_iff₀' hNpos).mp hdiff
    linarith

/-- Additivity rigidity for radial profiles: for `1 ≤ n`, if `d` is a unitarily invariant
projective metric on `ℂPⁿ` satisfying Two-Level Geodesic Additivity and `g` is any representing
profile (`d p q = g(d_FS(p, q))`), then `g` is additive on `[0, π / 2]` and linear (`g θ = c θ`)
for a unique constant `c > 0`, giving `d = c d_FS`. -/
theorem additivity_rigidity_profile {n : ℕ} (hn : 1 ≤ n)
    {d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ}
    (hmet : IsProjectiveMetric d) (hunit : IsUnitaryInvariantDist d)
    (hgeo : IsTwoLevelGeodesicAdditive d)
    {g : ℝ → ℝ}
    (hg : ∀ p q : TauCeti.ComplexProjectiveSpace n,
      d p q = g (TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q)) :
    (∀ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → 0 ≤ θ₂ → θ₁ + θ₂ ≤ Real.pi / 2 →
      g (θ₁ + θ₂) = g θ₁ + g θ₂) ∧
    ∃! c : ℝ, 0 < c ∧
      (∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), g θ = c * θ) ∧
      ∀ p q : TauCeti.ComplexProjectiveSpace n,
        d p q = c * TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q := by
  obtain ⟨g₀, hg₀_nonneg, hg₀_rep, _, hg₀_pos, _⟩ := unitary_reduction_metric_pos hn hmet hunit
  have heq := eqOn_Icc_of_eq_fubiniStudyDist_profile hn hg hg₀_rep
  obtain ⟨γ, hγ_fs, hγ_add⟩ := standard_geodesic_ray hn
  have hadd : ∀ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → 0 ≤ θ₂ → θ₁ + θ₂ ≤ Real.pi / 2 →
      g (θ₁ + θ₂) = g θ₁ + g θ₂ := fun θ₁ θ₂ h1 h2 h12 ↦ by
    have h := (isTwoLevelGeodesicAdditive_def d).mp hgeo (γ 0) (γ θ₁) (γ (θ₁ + θ₂))
      (hγ_add le_rfl h1 (by linarith) h12)
    rwa [hg (γ 0) (γ (θ₁ + θ₂)), hg (γ 0) (γ θ₁), hg (γ θ₁) (γ (θ₁ + θ₂)),
      hγ_fs (by linarith) (by linarith), sub_zero, hγ_fs h1 (by linarith), sub_zero,
      hγ_fs (by linarith) (by linarith), add_sub_cancel_left] at h
  have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hg_nonneg : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 ≤ g θ := fun θ hθ ↦ by
    rw [heq hθ]; exact hg₀_nonneg θ hθ
  have hlin := cauchy_linear_on_Icc hpi2 hg_nonneg hadd
  set c : ℝ := g (Real.pi / 2) / (Real.pi / 2)
  have hg_pi2 : 0 < g (Real.pi / 2) := by
    rw [heq ⟨hpi2.le, le_rfl⟩]; exact hg₀_pos (Real.pi / 2) ⟨hpi2, le_rfl⟩
  have hc_pos : 0 < c := div_pos hg_pi2 hpi2
  refine ⟨hadd, c, ⟨hc_pos, hlin, fun p q ↦ ?_⟩, ?_⟩
  · rw [hg p q]
    exact hlin _ ⟨TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p q,
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two p q⟩
  · rintro c' ⟨_, hc'_g, _⟩
    have h1 := hc'_g (Real.pi / 2) ⟨hpi2.le, le_rfl⟩
    have h2 := hlin (Real.pi / 2) ⟨hpi2.le, le_rfl⟩
    exact mul_right_cancel₀ hpi2.ne' (h1.symm.trans h2)

/-- Additivity rigidity: for `1 ≤ n`, every unitarily invariant projective metric `d` on `ℂPⁿ`
satisfying Two-Level Geodesic Additivity equals `c * fubiniStudyDist` for a unique constant
`c > 0`. -/
theorem additivity_rigidity {n : ℕ} (hn : 1 ≤ n)
    {d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ}
    (hmet : IsProjectiveMetric d) (hunit : IsUnitaryInvariantDist d)
    (hgeo : IsTwoLevelGeodesicAdditive d) :
    ∃! c : ℝ, 0 < c ∧
      ∀ p q : TauCeti.ComplexProjectiveSpace n,
        d p q = c * TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q := by
  obtain ⟨hd0, _, _, _⟩ := (isProjectiveMetric_iff d).mp hmet
  obtain ⟨_, g, _, hg⟩ := unitary_reduction hd0 hunit
  obtain ⟨_, c, ⟨hc_pos, _, hcd⟩, _⟩ := additivity_rigidity_profile hn hmet hunit hgeo hg
  refine ⟨c, ⟨hc_pos, hcd⟩, ?_⟩
  rintro c' ⟨_, hc'_d⟩
  obtain ⟨γ, hγ_fs, _⟩ := standard_geodesic_ray hn
  have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hfs : TauCeti.ComplexProjectiveSpace.fubiniStudyDist (γ 0) (γ (Real.pi / 2)) =
      Real.pi / 2 := by rw [hγ_fs hpi2.le (by linarith), sub_zero]
  have h1 := hcd (γ 0) (γ (Real.pi / 2))
  have h2 := hc'_d (γ 0) (γ (Real.pi / 2))
  rw [hfs] at h1 h2
  exact mul_right_cancel₀ hpi2.ne' (h2.symm.trans h1)

end AdditivityRigidity

/-! ### 3. Metric Uniqueness of the Fubini–Study Distance -/

section MetricUniqueness

/-- Uniqueness of the Fubini–Study projective distance up to a positive constant (`1 ≤ n`): a
function `d` on `ℂPⁿ` is a unitarily invariant projective metric satisfying Two-Level Geodesic
Additivity if and only if `d = c * fubiniStudyDist` for some `c > 0`. -/
theorem fubiniStudy_uniqueness_metric_iff {n : ℕ} (hn : 1 ≤ n)
    (d : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n → ℝ) :
    (IsProjectiveMetric d ∧ IsUnitaryInvariantDist d ∧ IsTwoLevelGeodesicAdditive d) ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ p q : TauCeti.ComplexProjectiveSpace n,
          d p q = c * TauCeti.ComplexProjectiveSpace.fubiniStudyDist p q := by
  refine ⟨fun ⟨hmet, hunit, hgeo⟩ ↦ ?_, fun ⟨c, hc, hd⟩ ↦ ?_⟩
  · obtain ⟨c, ⟨hc, hd⟩, _⟩ := additivity_rigidity hn hmet hunit hgeo
    exact ⟨c, hc, hd⟩
  · have hnonneg : IsNonnegDist d := (isNonnegDist_def d).mpr fun p q ↦ by
      rw [hd p q]
      exact mul_nonneg hc.le (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg p q)
    have hsymm : IsSymmDist d := (isSymmDist_def d).mpr fun p q ↦ by
      rw [hd p q, hd q p, TauCeti.ComplexProjectiveSpace.fubiniStudyDist_comm]
    have hnd : IsNonDegenerateDist d := (isNonDegenerateDist_def d).mpr fun p q ↦ by
      rw [hd p q, mul_eq_zero, or_iff_right hc.ne',
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist_eq_zero_iff]
    have htri : IsTriangleDist d := (isTriangleDist_def d).mpr fun p q r ↦ by
      rw [hd p r, hd p q, hd q r, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle p q r) hc.le
    have hunit : IsUnitaryInvariantDist d := (isUnitaryInvariantDist_def d).mpr fun U p q ↦ by
      rw [hd (U • p) (U • q), hd p q, TauCeti.ComplexProjectiveSpace.fubiniStudyDist_smul]
    have hgeo : IsTwoLevelGeodesicAdditive d :=
      (isTwoLevelGeodesicAdditive_def d).mpr fun p q r hfs ↦ by
        rw [hd p r, hd p q, hd q r, hfs, mul_add]
    exact ⟨(isProjectiveMetric_iff d).mpr ⟨hnonneg, hsymm, hnd, htri⟩, hunit, hgeo⟩

end MetricUniqueness

/-! ### 4. Superposition Sensitivity of Strictly Decreasing Overlap Profiles -/

section SuperpositionSensitivity

/-- Explicit Hermitian overlap of two normalized superpositions `α • v₁ + β • v₂` and
`α' • v₁ + β' • v₂` of orthogonal unit vectors `v₁, v₂`. -/
theorem innerNorm_superposition {n : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (n + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (horth : ⟪v₁, v₂⟫_ℂ = 0)
    {α β α' β' : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (hnorm' : ‖α'‖ ^ 2 + ‖β'‖ ^ 2 = 1) :
    TauCeti.ComplexProjectiveSpace.innerNorm
        (TauCeti.ComplexProjectiveSpace.ofNeZero (α • v₁ + β • v₂)
          (superposition_ne_zero hv₁ hv₂ horth hnorm))
        (TauCeti.ComplexProjectiveSpace.ofNeZero (α' • v₁ + β' • v₂)
          (superposition_ne_zero hv₁ hv₂ horth hnorm')) =
      ‖conj α * α' + conj β * β'‖ := by
  have h11 : ⟪v₁, v₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv₁]; norm_num
  have h22 : ⟪v₂, v₂⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv₂]; norm_num
  have h21 : ⟪v₂, v₁⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  rw [innerNorm_ofNeZero, norm_superposition_eq_one hv₁ hv₂ horth hnorm,
    norm_superposition_eq_one hv₁ hv₂ horth hnorm', mul_one, div_one,
    inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_smul_right, h11, horth, h21, h22]
  simp only [mul_one, mul_zero, add_zero, zero_add]

/-- Superposition sensitivity of strictly decreasing overlap profiles: if `f : ℝ → ℝ` is
nonnegative and strictly decreasing on `[0, 1]`, then `ofOverlapProfile n f` (`d(p, q) =
f(|⟨ψ|φ⟩|)`) satisfies Superposition Sensitivity (`IsSuperpositionSensitive`) and is a
quantum-inspired distance (`IsQuantumInspiredDist`). -/
theorem isSuperpositionSensitive_ofOverlapProfile {n : ℕ} {f : ℝ → ℝ}
    (hnonneg : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ f r)
    (hanti : StrictAntiOn f (Icc (0 : ℝ) 1)) :
    IsSuperpositionSensitive (ofOverlapProfile n f) ∧
      IsQuantumInspiredDist (ofOverlapProfile n f) := by
  have hpos : ∀ r ∈ Ico (0 : ℝ) 1, 0 < f r := fun r hr ↦
    lt_of_le_of_lt (hnonneg 1 ⟨zero_le_one, le_rfl⟩)
      (hanti ⟨hr.1, hr.2.le⟩ ⟨zero_le_one, le_rfl⟩ hr.2)
  have hsup : IsSuperpositionSensitive (ofOverlapProfile n f) := by
    rw [isSuperpositionSensitive_def]
    intro v₁ v₂ hv₁ hv₂ horth α β α' β' hnorm hnorm' hne
    rw [ofOverlapProfile_def]
    exact hpos _ ⟨TauCeti.ComplexProjectiveSpace.innerNorm_nonneg _ _,
      TauCeti.ComplexProjectiveSpace.innerNorm_lt_one_iff.mpr hne⟩
  have hnn : IsNonnegDist (ofOverlapProfile n f) := (isNonnegDist_def _).mpr fun p q ↦ by
    rw [ofOverlapProfile_def]
    exact hnonneg _ ⟨TauCeti.ComplexProjectiveSpace.innerNorm_nonneg p q,
      TauCeti.ComplexProjectiveSpace.innerNorm_le_one p q⟩
  have hunit : IsUnitaryInvariantDist (ofOverlapProfile n f) :=
    (isUnitaryInvariantDist_def _).mpr fun U p q ↦ by
      rw [ofOverlapProfile_def, ofOverlapProfile_def,
        TauCeti.ComplexProjectiveSpace.innerNorm_smul]
  exact ⟨hsup, (isQuantumInspiredDist_def _).mpr ⟨hnn, hunit, hsup⟩⟩

end SuperpositionSensitivity

end Papers.arxiv_2603_00406
