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

public import Papers.arxiv_2601_20603.KobayashiNormality
public import Papers.arxiv_2601_20603.MeromorphicNormality
public import Papers.arxiv_2601_20603.MultivariableMarty

import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Radial Restrictions of Normal Holomorphic Functions on the Complex Unit Ball

Formalizes the radial-restriction analysis of normal holomorphic functions in Section 3 of
Peter V. Dovbush and Steven G. Krantz, *A Canonical Characterization of Normal Functions*
(`arXiv:2601.20603`, `separate-normality.tex`):

1. **Line restrictions through the origin (`restrictOriginLine`)**: for
   `f : EuclideanSpace ℂ (Fin n) → ℂ` and `c : EuclideanSpace ℂ (Fin n)`, defines `ζ ↦ f (ζ • c)`,
   proves holomorphy and meromorphy on `Metric.ball (0 : ℂ) 1` whenever `‖c‖ ≤ 1`, and proves that
   `IsNormalMeromorphic` and `IsNormalOnDomain · (Metric.ball (0 : ℂ) 1)` coincide for holomorphic
   functions on the unit disc.
2. **Forward direction of radial normality
   (`isNormalMeromorphic_restrictOriginLine_of_isNormalOnUnitBall`)**:
   if `f` is a normal holomorphic function on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`, then
   for every unit vector `c ∈ Metric.sphere 0 1`, `restrictOriginLine f c` is normal on
   `Metric.ball (0 : ℂ) 1`. In dimension `n ≤ 1`, the converse also holds
   (`isNormalOnUnitBall_iff_forall_sphere_isNormalMeromorphic_of_le_one`).
3. **Counterexample to the converse for all `n ≥ 2` (`radialNormalCounterexample`,
   `exists_not_isNormalOnUnitBall_forall_sphere_isNormalMeromorphic`)**:
   for every `n ≥ 2`, the holomorphic function `f(z) = z₁ / (1 - z₀)` on
   `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` has bounded—hence normal—restriction to every
   complex line through the origin, yet fails to be normal on the unit ball.

## Main declarations

* `restrictOriginLine`, `restrictOriginLine_def`, `restrictOriginLine_apply`,
  `mapsTo_smul_unitBall`, `differentiableOn_restrictOriginLine`, `meromorphicOn_restrictOriginLine`
* `isNormalMeromorphic_iff_isNormalOnDomain_ball`
* `isNormalMeromorphic_restrictOriginLine_of_isNormalOnUnitBall`,
  `isNormalOnDomain_restrictOriginLine_of_isNormalOnUnitBall`,
  `isNormalOnUnitBall_iff_forall_sphere_isNormalMeromorphic_of_le_one`
* `radialNormalCounterexample`, `radialNormalCounterexample_def`,
  `radialNormalCounterexample_apply`, `differentiableOn_radialNormalCounterexample`,
  `bounded_restrictOriginLine_radialNormalCounterexample`,
  `isNormalMeromorphic_restrictOriginLine_radialNormalCounterexample`,
  `not_isNormalOnUnitBall_radialNormalCounterexample`,
  `not_isNormalOnDomain_radialNormalCounterexample`,
  `exists_not_isNormalOnUnitBall_forall_sphere_isNormalMeromorphic`

## Source correspondence

Corresponds to `separate-normality.tex` (`arXiv:2601.20603v2`,
Section 3, Theorem 3.3  part (a), `lines 376–404`).

## Formalization notes

In `separate-normality.tex` (`arXiv:2601.20603v2`, `lines 380,
386–401`), part (a) of Theorem 3.3 asserts an equivalence between
normality of a holomorphic function `f` on `𝔹` and normality of its restrictions to every complex
line through the origin. The forward implication holds in all dimensions and the converse holds for
`n ≤ 1`, while the converse does not hold for `n ≥ 2`: `radialNormalCounterexample n hn`
(`z ↦ z₁ / (1 - z₀)`) is holomorphic on `𝔹ⁿ` and bounded (hence normal) on every complex line
through the origin, yet is not normal on `𝔹ⁿ`. See `Papers/arxiv_2601_20603/README.md`
(`## Formalization Notes`) and the repaired radial-orbit characterization in
`SeparateNormality.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2601_20603

open Complex Filter Metric Set
open PaperLib.Complex
open scoped Topology

section LineRestriction

/-- Restriction of `f : EuclideanSpace ℂ (Fin n) → ℂ` to the complex line through the origin in
direction `c`, given by `ζ ↦ f (ζ • c)`. -/
def restrictOriginLine {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (c : EuclideanSpace ℂ (Fin n)) : ℂ → ℂ :=
  fun ζ ↦ f (ζ • c)

/-- Definitional unfolding of `restrictOriginLine`. -/
theorem restrictOriginLine_def {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (c : EuclideanSpace ℂ (Fin n)) :
    restrictOriginLine f c = fun ζ ↦ f (ζ • c) := by
  rfl

/-- Evaluation of `restrictOriginLine`. -/
@[simp, grind =]
theorem restrictOriginLine_apply {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (c : EuclideanSpace ℂ (Fin n)) (ζ : ℂ) :
    restrictOriginLine f c ζ = f (ζ • c) := by
  rfl

/-- If `‖c‖ ≤ 1`, the map `ζ ↦ ζ • c` sends `Metric.ball (0 : ℂ) 1` into
`Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`. -/
theorem mapsTo_smul_unitBall {n : ℕ} {c : EuclideanSpace ℂ (Fin n)} (hc : ‖c‖ ≤ 1) :
    MapsTo (fun ζ : ℂ ↦ ζ • c) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  intro ζ hζ
  rw [mem_ball_zero_iff] at hζ ⊢
  rw [norm_smul]
  calc ‖ζ‖ * ‖c‖ ≤ ‖ζ‖ * 1 := mul_le_mul_of_nonneg_left hc (norm_nonneg ζ)
    _ < 1 := by simpa using hζ

/-- Restricting a holomorphic function on the Euclidean unit ball to a complex line through the
origin in a direction `c` with `‖c‖ ≤ 1` yields a holomorphic function on the open unit disc. -/
theorem differentiableOn_restrictOriginLine {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {c : EuclideanSpace ℂ (Fin n)} (hc : ‖c‖ ≤ 1) :
    DifferentiableOn ℂ (restrictOriginLine f c) (Metric.ball (0 : ℂ) 1) := by
  rw [restrictOriginLine_def]
  exact hf.comp (differentiable_id.smul_const c).differentiableOn (mapsTo_smul_unitBall hc)

/-- Restricting a holomorphic function on the Euclidean unit ball to a complex line through the
origin in a direction `c` with `‖c‖ ≤ 1` yields a meromorphic function on the open unit disc. -/
theorem meromorphicOn_restrictOriginLine {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {c : EuclideanSpace ℂ (Fin n)} (hc : ‖c‖ ≤ 1) :
    MeromorphicOn (restrictOriginLine f c) (Metric.ball (0 : ℂ) 1) :=
  ((differentiableOn_restrictOriginLine hf hc).analyticOnNhd isOpen_ball).meromorphicOn

/-- On the open unit disc `Metric.ball (0 : ℂ) 1`, a holomorphic function `g : ℂ → ℂ` is normal in
the Lehto–Virtanen meromorphic sense (`IsNormalMeromorphic`) if and only if it is normal in the
Kobayashi-metric sense (`IsNormalOnDomain`). -/
theorem isNormalMeromorphic_iff_isNormalOnDomain_ball {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) :
    IsNormalMeromorphic g ↔ IsNormalOnDomain g (Metric.ball (0 : ℂ) 1) := by
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) := hg.analyticOnNhd isOpen_ball
  rw [isNormalMeromorphic_iff_analyticAt_bound hg_an.meromorphicOn, isNormalOnDomain_iff]
  constructor
  · rintro ⟨B, hB⟩
    let B' : ℝ := max B 0
    refine ⟨B' ^ 2, fun ζ hζ v ↦ ?_⟩
    have hgζ : AnalyticAt ℂ g ζ := hg_an ζ hζ
    have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by
      rw [mem_ball_zero_iff] at hζ
      nlinarith [norm_nonneg ζ]
    have hle : (1 - ‖ζ‖ ^ 2) * ‖deriv g ζ‖ / (1 + ‖g ζ‖ ^ 2) ≤ B' :=
      (hB ζ hζ hgζ).trans (le_max_left B 0)
    have hrat : ‖deriv g ζ‖ / (1 + ‖g ζ‖ ^ 2) ≤ B' / (1 - ‖ζ‖ ^ 2) := by
      rw [le_div_iff₀ h1ζ]
      calc ‖deriv g ζ‖ / (1 + ‖g ζ‖ ^ 2) * (1 - ‖ζ‖ ^ 2)
            = (1 - ‖ζ‖ ^ 2) * ‖deriv g ζ‖ / (1 + ‖g ζ‖ ^ 2) := by ring
        _ ≤ B' := hle
    have hsq : (‖deriv g ζ‖ / (1 + ‖g ζ‖ ^ 2)) ^ 2 ≤ (B' / (1 - ‖ζ‖ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hrat 2
    rw [Complex.re_leviForm_log_one_add_norm_sq_self hgζ.contDiffAt v,
      Complex.kobayashiMetric_ball_zero_one_complex hζ v,
      fderiv_eq_smul_deriv, smul_eq_mul, norm_mul, mul_pow]
    calc ‖v‖ ^ 2 * ‖deriv g ζ‖ ^ 2 / (1 + ‖g ζ‖ ^ 2) ^ 2
          = ‖v‖ ^ 2 * (‖deriv g ζ‖ / (1 + ‖g ζ‖ ^ 2)) ^ 2 := by rw [div_pow]; ring
      _ ≤ ‖v‖ ^ 2 * (B' / (1 - ‖ζ‖ ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = B' ^ 2 * (‖v‖ / (1 - ‖ζ‖ ^ 2)) ^ 2 := by rw [div_pow, div_pow]; ring
  · rintro ⟨C, hC⟩
    let C' : ℝ := max C 0
    refine ⟨Real.sqrt C', fun ζ hζ hgζ ↦ ?_⟩
    have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by
      rw [mem_ball_zero_iff] at hζ
      nlinarith [norm_nonneg ζ]
    have hle := hC ζ hζ 1
    rw [Complex.re_leviForm_log_one_add_norm_sq_self hgζ.contDiffAt 1,
      Complex.kobayashiMetric_ball_zero_one_complex hζ 1,
      fderiv_eq_smul_deriv, smul_eq_mul, one_mul, norm_one] at hle
    have hle' : ‖deriv g ζ‖ ^ 2 / (1 + ‖g ζ‖ ^ 2) ^ 2 ≤ C' * (1 / (1 - ‖ζ‖ ^ 2)) ^ 2 :=
      hle.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
    have hsq : ((1 - ‖ζ‖ ^ 2) * ‖deriv g ζ‖ / (1 + ‖g ζ‖ ^ 2)) ^ 2 ≤ (Real.sqrt C') ^ 2 := by
      rw [Real.sq_sqrt (le_max_right C 0)]
      have hmul := mul_le_mul_of_nonneg_left hle' (sq_nonneg (1 - ‖ζ‖ ^ 2))
      have hlhs : (1 - ‖ζ‖ ^ 2) ^ 2 * (‖deriv g ζ‖ ^ 2 / (1 + ‖g ζ‖ ^ 2) ^ 2) =
          ((1 - ‖ζ‖ ^ 2) * ‖deriv g ζ‖ / (1 + ‖g ζ‖ ^ 2)) ^ 2 := by
        rw [div_pow, mul_pow]
        ring
      have hrhs : (1 - ‖ζ‖ ^ 2) ^ 2 * (C' * (1 / (1 - ‖ζ‖ ^ 2)) ^ 2) = C' := by
        field_simp [h1ζ.ne']
      rwa [hlhs, hrhs] at hmul
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg C') hsq

end LineRestriction

section ForwardAndLowDim

private lemma bergmanInner_smul_unit {n : ℕ} {c : EuclideanSpace ℂ (Fin n)} (hc : ‖c‖ = 1)
    {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    bergmanInner (ζ • c) c c = ((n : ℝ) + 1) / (1 - ‖ζ‖ ^ 2) ^ 2 := by
  have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by
    rw [mem_ball_zero_iff] at hζ
    nlinarith [norm_nonneg ζ]
  have hnorm_smul : ‖ζ • c‖ = ‖ζ‖ := by rw [norm_smul, hc, mul_one]
  have hinner : ‖inner ℂ (ζ • c) c‖ = ‖ζ‖ := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, hc]
    simp
  rw [bergmanInner_self_eq, hnorm_smul, hinner, hc, one_pow, mul_one]
  field_simp [h1ζ.ne']
  ring

/-- **Forward direction of radial normality on the unit ball**: if `f` is holomorphic and normal
on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`, then for every unit vector
`c ∈ Metric.sphere 0 1`, its restriction `restrictOriginLine f c` to the complex line through the
origin in direction `c` is normal on the unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem isNormalMeromorphic_restrictOriginLine_of_isNormalOnUnitBall {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hnorm : IsNormalOnUnitBall f) {c : EuclideanSpace ℂ (Fin n)}
    (hc : c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    IsNormalMeromorphic (restrictOriginLine f c) := by
  have hc1 : ‖c‖ = 1 := by simpa using hc
  obtain ⟨C, hC⟩ := (isNormalOnUnitBall_iff_exists_leviForm_le_mul_bergmanInner hf).mp hnorm
  let C' : ℝ := max C 0
  have hM_nn : 0 ≤ Real.sqrt (C' * ((n : ℝ) + 1)) := Real.sqrt_nonneg _
  rw [isNormalMeromorphic_iff_analyticAt_bound (meromorphicOn_restrictOriginLine hf hc1.le)]
  refine ⟨Real.sqrt (C' * ((n : ℝ) + 1)), fun ζ hζ _ ↦ ?_⟩
  have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by
    rw [mem_ball_zero_iff] at hζ
    nlinarith [norm_nonneg ζ]
  have hζc : ζ • c ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
    mapsTo_smul_unitBall hc1.le hζ
  have hf_at : AnalyticAt ℂ f (ζ • c) :=
    hf.analyticAt_of_finiteDimensional (isOpen_ball.mem_nhds hζc)
  have hline : HasDerivAt (fun w : ℂ ↦ w • c) c ζ := by
    simpa using (hasDerivAt_id ζ).smul_const c
  have hderiv : deriv (restrictOriginLine f c) ζ = fderiv ℂ f (ζ • c) c := by
    rw [restrictOriginLine_def]
    exact (hf_at.differentiableAt.hasFDerivAt.comp_hasDerivAt ζ hline).deriv
  have hlf := hC (ζ • c) hζc c
  rw [Complex.re_leviForm_log_one_add_norm_sq_self hf_at.contDiffAt c,
    bergmanInner_smul_unit hc1 hζ] at hlf
  have hlf' : ‖deriv (restrictOriginLine f c) ζ‖ ^ 2 /
      (1 + ‖restrictOriginLine f c ζ‖ ^ 2) ^ 2 ≤
      C' * (((n : ℝ) + 1) / (1 - ‖ζ‖ ^ 2) ^ 2) := by
    rw [hderiv, restrictOriginLine_apply]
    exact hlf.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  have hsq : ((1 - ‖ζ‖ ^ 2) * ‖deriv (restrictOriginLine f c) ζ‖ /
      (1 + ‖restrictOriginLine f c ζ‖ ^ 2)) ^ 2 ≤ (Real.sqrt (C' * ((n : ℝ) + 1))) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hlf' (sq_nonneg (1 - ‖ζ‖ ^ 2))
    have hlhs : (1 - ‖ζ‖ ^ 2) ^ 2 * (‖deriv (restrictOriginLine f c) ζ‖ ^ 2 /
        (1 + ‖restrictOriginLine f c ζ‖ ^ 2) ^ 2) =
        ((1 - ‖ζ‖ ^ 2) * ‖deriv (restrictOriginLine f c) ζ‖ /
          (1 + ‖restrictOriginLine f c ζ‖ ^ 2)) ^ 2 := by
      rw [div_pow, mul_pow]
      ring
    have hrhs : (1 - ‖ζ‖ ^ 2) ^ 2 * (C' * (((n : ℝ) + 1) / (1 - ‖ζ‖ ^ 2) ^ 2)) =
        C' * ((n : ℝ) + 1) := by
      field_simp [h1ζ.ne']
    rwa [hlhs, hrhs] at hmul
  exact le_of_pow_le_pow_left₀ two_ne_zero hM_nn hsq

/-- Kobayashi-metric domain form of
`isNormalMeromorphic_restrictOriginLine_of_isNormalOnUnitBall`. -/
theorem isNormalOnDomain_restrictOriginLine_of_isNormalOnUnitBall {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hnorm : IsNormalOnUnitBall f) {c : EuclideanSpace ℂ (Fin n)}
    (hc : c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    IsNormalOnDomain (restrictOriginLine f c) (Metric.ball (0 : ℂ) 1) := by
  have hc1 : ‖c‖ = 1 := by simpa using hc
  exact (isNormalMeromorphic_iff_isNormalOnDomain_ball
    (differentiableOn_restrictOriginLine hf hc1.le)).mp
    (isNormalMeromorphic_restrictOriginLine_of_isNormalOnUnitBall hf hnorm hc)

/-- In dimension `n ≤ 1`, normality of a holomorphic function `f` on the unit ball is equivalent to
normality of its restrictions to every complex line through the origin. -/
theorem isNormalOnUnitBall_iff_forall_sphere_isNormalMeromorphic_of_le_one {n : ℕ} (hn : n ≤ 1)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    IsNormalOnUnitBall f ↔
      ∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        IsNormalMeromorphic (restrictOriginLine f c) := by
  refine ⟨fun hnorm _ hc ↦
    isNormalMeromorphic_restrictOriginLine_of_isNormalOnUnitBall hf hnorm hc, fun hrad ↦ ?_⟩
  rw [isNormalOnUnitBall_iff_exists_leviForm_le_mul_bergmanInner hf]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · refine ⟨0, fun z hz v ↦ ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    have hf_at : AnalyticAt ℂ f z := hf.analyticAt_of_finiteDimensional (isOpen_ball.mem_nhds hz)
    rw [Complex.re_leviForm_log_one_add_norm_sq_self hf_at.contDiffAt 0, map_zero, norm_zero,
      zero_pow two_ne_zero, zero_div, zero_mul]
  · let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 (1 : ℂ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have he₀_sph : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 := by
      simpa [mem_sphere_zero_iff_norm] using he₀_norm
    have hnorm0 : IsNormalMeromorphic (restrictOriginLine f e₀) := hrad e₀ he₀_sph
    obtain ⟨B, hB⟩ := (isNormalMeromorphic_iff_analyticAt_bound
      (meromorphicOn_restrictOriginLine hf he₀_norm.le)).mp hnorm0
    let B' : ℝ := max B 0
    refine ⟨B' ^ 2 / 2, fun z hz v ↦ ?_⟩
    have hz_eq : z = z 0 • e₀ := by
      ext i
      rw [Fin.eq_zero i]
      simp [e₀]
    have hv_eq : v = v 0 • e₀ := by
      ext i
      rw [Fin.eq_zero i]
      simp [e₀]
    have hz_norm : ‖z‖ = ‖z 0‖ := by
      conv_lhs => rw [hz_eq]
      rw [norm_smul, he₀_norm, mul_one]
    have hv_norm : ‖v‖ = ‖v 0‖ := by
      conv_lhs => rw [hv_eq]
      rw [norm_smul, he₀_norm, mul_one]
    have hz0_ball : z 0 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hz ⊢
      rwa [hz_norm] at hz
    have h1z0 : 0 < 1 - ‖z 0‖ ^ 2 := by
      rw [mem_ball_zero_iff] at hz0_ball
      nlinarith [norm_nonneg (z 0)]
    have hf_at : AnalyticAt ℂ f z := hf.analyticAt_of_finiteDimensional (isOpen_ball.mem_nhds hz)
    have hg_an : AnalyticAt ℂ (restrictOriginLine f e₀) (z 0) :=
      ((differentiableOn_restrictOriginLine hf he₀_norm.le).analyticOnNhd isOpen_ball) (z 0)
        hz0_ball
    have hline : HasDerivAt (fun w : ℂ ↦ w • e₀) e₀ (z 0) := by
      simpa using (hasDerivAt_id (z 0)).smul_const e₀
    have hderiv_e₀ : deriv (restrictOriginLine f e₀) (z 0) = fderiv ℂ f z e₀ := by
      have hfd : HasFDerivAt f (fderiv ℂ f z) (z 0 • e₀) := by
        simpa only [← hz_eq] using hf_at.differentiableAt.hasFDerivAt
      rw [restrictOriginLine_def]
      exact (hfd.comp_hasDerivAt (z 0) hline).deriv
    have hfd_v : fderiv ℂ f z v = v 0 * deriv (restrictOriginLine f e₀) (z 0) := by
      conv_lhs => rw [hv_eq]
      rw [(fderiv ℂ f z).map_smul, smul_eq_mul, hderiv_e₀]
    have hberg_v : bergmanInner z v v = 2 * ‖v 0‖ ^ 2 / (1 - ‖z 0‖ ^ 2) ^ 2 := by
      have hinner : ‖inner ℂ z v‖ = ‖z 0‖ * ‖v 0‖ := by
        conv_lhs => rw [hz_eq, hv_eq]
        rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, he₀_norm]
        simp [mul_comm]
      rw [bergmanInner_self_eq, hz_norm, hv_norm, hinner]
      push_cast
      field_simp [h1z0.ne']
      ring
    have hB_pt : (1 - ‖z 0‖ ^ 2) * ‖deriv (restrictOriginLine f e₀) (z 0)‖ /
        (1 + ‖f z‖ ^ 2) ≤ B' := by
      have hpt := (hB (z 0) hz0_ball hg_an).trans (le_max_left B 0)
      simpa only [restrictOriginLine_apply, ← hz_eq] using hpt
    have hrat : ‖deriv (restrictOriginLine f e₀) (z 0)‖ / (1 + ‖f z‖ ^ 2) ≤
        B' / (1 - ‖z 0‖ ^ 2) := by
      rw [le_div_iff₀ h1z0]
      calc ‖deriv (restrictOriginLine f e₀) (z 0)‖ / (1 + ‖f z‖ ^ 2) * (1 - ‖z 0‖ ^ 2)
            = (1 - ‖z 0‖ ^ 2) * ‖deriv (restrictOriginLine f e₀) (z 0)‖ / (1 + ‖f z‖ ^ 2) := by
              ring
        _ ≤ B' := hB_pt
    have hsq : (‖deriv (restrictOriginLine f e₀) (z 0)‖ / (1 + ‖f z‖ ^ 2)) ^ 2 ≤
        (B' / (1 - ‖z 0‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hrat 2
    rw [Complex.re_leviForm_log_one_add_norm_sq_self hf_at.contDiffAt v, hfd_v, norm_mul,
      mul_pow, hberg_v]
    calc ‖v 0‖ ^ 2 * ‖deriv (restrictOriginLine f e₀) (z 0)‖ ^ 2 / (1 + ‖f z‖ ^ 2) ^ 2
          = ‖v 0‖ ^ 2 * (‖deriv (restrictOriginLine f e₀) (z 0)‖ / (1 + ‖f z‖ ^ 2)) ^ 2 := by
            rw [div_pow]; ring
      _ ≤ ‖v 0‖ ^ 2 * (B' / (1 - ‖z 0‖ ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = B' ^ 2 / 2 * (2 * ‖v 0‖ ^ 2 / (1 - ‖z 0‖ ^ 2) ^ 2) := by rw [div_pow]; ring

end ForwardAndLowDim

section HigherDimCounterexample

/-- Explicit counterexample in dimension `n ≥ 2` to the converse of radial normality:
`radialNormalCounterexample n hn z = z₁ / (1 - z₀)`. It is holomorphic on the open Euclidean unit
ball `𝔹ⁿ`, its restriction to every complex line through the origin is bounded (hence normal) on
`𝔻`, yet it fails to be normal on `𝔹ⁿ`. -/
noncomputable def radialNormalCounterexample (n : ℕ) (hn : 2 ≤ n)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  z ⟨1, by omega⟩ / (1 - z ⟨0, by omega⟩)

/-- Definitional unfolding of `radialNormalCounterexample`. -/
theorem radialNormalCounterexample_def (n : ℕ) (hn : 2 ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    radialNormalCounterexample n hn z = z ⟨1, by omega⟩ / (1 - z ⟨0, by omega⟩) := by
  rfl

/-- Evaluation of `radialNormalCounterexample`. -/
@[simp, grind =]
theorem radialNormalCounterexample_apply (n : ℕ) (hn : 2 ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    radialNormalCounterexample n hn z = z ⟨1, by omega⟩ / (1 - z ⟨0, by omega⟩) := by
  rfl

/-- `radialNormalCounterexample n hn` is holomorphic on the open unit ball
`Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`. -/
theorem differentiableOn_radialNormalCounterexample (n : ℕ) (hn : 2 ≤ n) :
    DifferentiableOn ℂ (radialNormalCounterexample n hn)
      (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  have h0 : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ z ⟨0, by omega⟩) :=
    (EuclideanSpace.proj (𝕜 := ℂ) (⟨0, by omega⟩ : Fin n)).differentiable
  have h1 : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ z ⟨1, by omega⟩) :=
    (EuclideanSpace.proj (𝕜 := ℂ) (⟨1, by omega⟩ : Fin n)).differentiable
  have hfun : radialNormalCounterexample n hn =
      fun z : EuclideanSpace ℂ (Fin n) ↦ z ⟨1, by omega⟩ * (1 - z ⟨0, by omega⟩)⁻¹ :=
    funext fun z ↦ by rw [radialNormalCounterexample_apply, div_eq_mul_inv]
  rw [hfun]
  intro z hz
  have hden : DifferentiableAt ℂ (fun w : EuclideanSpace ℂ (Fin n) ↦ 1 - w ⟨0, by omega⟩) z :=
    (differentiableAt_const (1 : ℂ)).sub (h0 z)
  have hne : (1 : ℂ) - z ⟨0, by omega⟩ ≠ 0 := by
    intro hzero
    have hz0 : z ⟨0, by omega⟩ = 1 := (sub_eq_zero.mp hzero).symm
    have hle : ‖z ⟨0, by omega⟩‖ ≤ ‖z‖ := PiLp.norm_apply_le z ⟨0, by omega⟩
    rw [hz0, norm_one] at hle
    linarith [mem_ball_zero_iff.mp hz]
  exact ((h1 z).mul ((differentiableAt_inv hne).comp z hden)).differentiableWithinAt

private lemma norm_coord_zero_lt_one_of_coord_one_ne_zero {n : ℕ} (hn : 2 ≤ n)
    {c : EuclideanSpace ℂ (Fin n)} (hc : ‖c‖ = 1) (hc1 : c ⟨1, by omega⟩ ≠ 0) :
    ‖c ⟨0, by omega⟩‖ < 1 := by
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    exact Nat.zero_ne_one hval
  have hsum_sq : ∑ i : Fin n, ‖c i‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq c
    rw [hc, one_pow] at h
    exact h.symm
  have hpair_le : ‖c ⟨0, by omega⟩‖ ^ 2 + ‖c ⟨1, by omega⟩‖ ^ 2 ≤ ∑ i : Fin n, ‖c i‖ ^ 2 := by
    have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ sq_nonneg ‖c i‖
    rwa [Finset.sum_pair hne] at hle
  have hpos1 : 0 < ‖c ⟨1, by omega⟩‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc1)
  have hsq_lt : ‖c ⟨0, by omega⟩‖ ^ 2 < 1 := by linarith
  nlinarith [norm_nonneg (c ⟨0, by omega⟩)]

/-- The restriction of `radialNormalCounterexample n hn` to every complex line through the origin
is bounded on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem bounded_restrictOriginLine_radialNormalCounterexample (n : ℕ) (hn : 2 ≤ n)
    {c : EuclideanSpace ℂ (Fin n)} (hc : c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ∃ M : ℝ, ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      ‖restrictOriginLine (radialNormalCounterexample n hn) c ζ‖ ≤ M := by
  have hc_norm : ‖c‖ = 1 := by simpa using hc
  by_cases hc1 : c ⟨1, by omega⟩ = 0
  · refine ⟨0, fun ζ _ ↦ ?_⟩
    simp [hc1]
  · have hc0_lt : ‖c ⟨0, by omega⟩‖ < 1 :=
      norm_coord_zero_lt_one_of_coord_one_ne_zero hn hc_norm hc1
    have hden_pos : 0 < 1 - ‖c ⟨0, by omega⟩‖ := sub_pos.mpr hc0_lt
    refine ⟨‖c ⟨1, by omega⟩‖ / (1 - ‖c ⟨0, by omega⟩‖), fun ζ hζ ↦ ?_⟩
    have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have hden_ge : 1 - ‖c ⟨0, by omega⟩‖ ≤ ‖1 - ζ * c ⟨0, by omega⟩‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (ζ * c ⟨0, by omega⟩)
      rw [norm_one, norm_mul] at hrev
      have hmul : ‖ζ‖ * ‖c ⟨0, by omega⟩‖ ≤ ‖c ⟨0, by omega⟩‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hζ_lt.le
      linarith
    rw [restrictOriginLine_apply, radialNormalCounterexample_apply, PiLp.smul_apply,
      PiLp.smul_apply, smul_eq_mul, smul_eq_mul, norm_div, norm_mul]
    have hnum_le : ‖ζ‖ * ‖c ⟨1, by omega⟩‖ ≤ ‖c ⟨1, by omega⟩‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hζ_lt.le
    calc ‖ζ‖ * ‖c ⟨1, by omega⟩‖ / ‖1 - ζ * c ⟨0, by omega⟩‖
          ≤ ‖c ⟨1, by omega⟩‖ / ‖1 - ζ * c ⟨0, by omega⟩‖ :=
            div_le_div_of_nonneg_right hnum_le (norm_nonneg _)
      _ ≤ ‖c ⟨1, by omega⟩‖ / (1 - ‖c ⟨0, by omega⟩‖) :=
            div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_ge

/-- The restriction of `radialNormalCounterexample n hn` to every complex line through the origin
is normal on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem isNormalMeromorphic_restrictOriginLine_radialNormalCounterexample (n : ℕ) (hn : 2 ≤ n)
    {c : EuclideanSpace ℂ (Fin n)} (hc : c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    IsNormalMeromorphic (restrictOriginLine (radialNormalCounterexample n hn) c) := by
  have hc_norm : ‖c‖ = 1 := by simpa using hc
  have hmer := meromorphicOn_restrictOriginLine
    (differentiableOn_radialNormalCounterexample n hn) hc_norm.le
  rw [isNormalMeromorphic_iff_analyticAt_bound hmer]
  by_cases hc1 : c ⟨1, by omega⟩ = 0
  · refine ⟨0, fun ζ _ _ ↦ ?_⟩
    have hfun : restrictOriginLine (radialNormalCounterexample n hn) c = fun _ ↦ 0 := by
      ext w
      simp [hc1]
    rw [hfun, deriv_const, norm_zero, mul_zero, zero_div]
  · have hc0_lt : ‖c ⟨0, by omega⟩‖ < 1 :=
      norm_coord_zero_lt_one_of_coord_one_ne_zero hn hc_norm hc1
    have hden_pos : 0 < 1 - ‖c ⟨0, by omega⟩‖ := sub_pos.mpr hc0_lt
    refine ⟨‖c ⟨1, by omega⟩‖ / (1 - ‖c ⟨0, by omega⟩‖) ^ 2, fun ζ hζ _ ↦ ?_⟩
    have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have hden_ge : 1 - ‖c ⟨0, by omega⟩‖ ≤ ‖1 - ζ * c ⟨0, by omega⟩‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (ζ * c ⟨0, by omega⟩)
      rw [norm_one, norm_mul] at hrev
      have hmul : ‖ζ‖ * ‖c ⟨0, by omega⟩‖ ≤ ‖c ⟨0, by omega⟩‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hζ_lt.le
      linarith
    have hden_ne : 1 - ζ * c ⟨0, by omega⟩ ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le hden_pos hden_ge)
    have hfun : restrictOriginLine (radialNormalCounterexample n hn) c =
        fun w : ℂ ↦ (w * c ⟨1, by omega⟩) / (1 - w * c ⟨0, by omega⟩) := by
      ext w
      simp
    have hnum_d : HasDerivAt (fun w : ℂ ↦ w * c ⟨1, by omega⟩) (c ⟨1, by omega⟩) ζ := by
      simpa using (hasDerivAt_id ζ).mul_const (c ⟨1, by omega⟩)
    have hden_d : HasDerivAt (fun w : ℂ ↦ 1 - w * c ⟨0, by omega⟩) (-(c ⟨0, by omega⟩)) ζ := by
      have hsub := ((hasDerivAt_id ζ).mul_const (c ⟨0, by omega⟩)).const_sub (1 : ℂ)
      simpa using hsub
    have hquot_d : HasDerivAt (fun w : ℂ ↦ (w * c ⟨1, by omega⟩) / (1 - w * c ⟨0, by omega⟩))
        ((c ⟨1, by omega⟩ * (1 - ζ * c ⟨0, by omega⟩) -
          (ζ * c ⟨1, by omega⟩) * -(c ⟨0, by omega⟩)) / (1 - ζ * c ⟨0, by omega⟩) ^ 2) ζ :=
      hnum_d.fun_div hden_d hden_ne
    have hd_val : deriv (restrictOriginLine (radialNormalCounterexample n hn) c) ζ =
        c ⟨1, by omega⟩ / (1 - ζ * c ⟨0, by omega⟩) ^ 2 := by
      rw [hfun, hquot_d.deriv]
      congr 1
      ring
    have hderiv_le : ‖deriv (restrictOriginLine (radialNormalCounterexample n hn) c) ζ‖ ≤
        ‖c ⟨1, by omega⟩‖ / (1 - ‖c ⟨0, by omega⟩‖) ^ 2 := by
      rw [hd_val, norm_div, norm_pow]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hden_pos)
        (pow_le_pow_left₀ hden_pos.le hden_ge 2)
    have h1ζ_le : 1 - ‖ζ‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖ζ‖]
    have h1ζ_nn : 0 ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    have h1f_ge : 1 ≤ 1 + ‖restrictOriginLine (radialNormalCounterexample n hn) c ζ‖ ^ 2 := by
      linarith [sq_nonneg ‖restrictOriginLine (radialNormalCounterexample n hn) c ζ‖]
    calc (1 - ‖ζ‖ ^ 2) * ‖deriv (restrictOriginLine (radialNormalCounterexample n hn) c) ζ‖ /
            (1 + ‖restrictOriginLine (radialNormalCounterexample n hn) c ζ‖ ^ 2)
          ≤ (1 - ‖ζ‖ ^ 2) * ‖deriv (restrictOriginLine (radialNormalCounterexample n hn) c) ζ‖ :=
            div_le_self (mul_nonneg h1ζ_nn (norm_nonneg _)) h1f_ge
      _ ≤ 1 * ‖deriv (restrictOriginLine (radialNormalCounterexample n hn) c) ζ‖ :=
            mul_le_mul_of_nonneg_right h1ζ_le (norm_nonneg _)
      _ = ‖deriv (restrictOriginLine (radialNormalCounterexample n hn) c) ζ‖ := one_mul _
      _ ≤ ‖c ⟨1, by omega⟩‖ / (1 - ‖c ⟨0, by omega⟩‖) ^ 2 := hderiv_le

/-- In every dimension `n ≥ 2`, `radialNormalCounterexample n hn` is **not** normal on the open
Euclidean unit ball `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`. -/
theorem not_isNormalOnUnitBall_radialNormalCounterexample (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsNormalOnUnitBall (radialNormalCounterexample n hn) := by
  intro hnorm
  have hf := differentiableOn_radialNormalCounterexample n hn
  obtain ⟨C, hC⟩ := (isNormalOnUnitBall_iff_exists_leviForm_le_mul_bergmanInner hf).mp hnorm
  let K : ℝ := max C 0 * ((n : ℝ) + 1) + 1
  have hK_ge : 1 ≤ K := by
    dsimp only [K]
    have : 0 ≤ max C 0 * ((n : ℝ) + 1) := by positivity
    linarith
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge
  let r : ℝ := 1 - (2 * K)⁻¹
  have h1mr_eq : 1 - r = (2 * K)⁻¹ := by dsimp only [r]; ring
  have h1mr_pos : 0 < 1 - r := by rw [h1mr_eq]; positivity
  have hr_ge : (1 / 2 : ℝ) ≤ r := by
    dsimp only [r]
    have hinv : (2 * K)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two (by linarith)
    linarith
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_ge
  have hr_lt : r < 1 := by linarith
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := by
    intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    exact Nat.zero_ne_one hval
  let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i₀ (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i₁ (1 : ℂ)
  let z : EuclideanSpace ℂ (Fin n) := (r : ℂ) • e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have h01 : e₀ i₁ = 0 := by simp [e₀, hi_ne.symm]
  have h10 : e₁ i₀ = 0 := by simp [e₁, hi_ne]
  have h00 : e₀ i₀ = 1 := by simp [e₀]
  have h11 : e₁ i₁ = 1 := by simp [e₁]
  have hz_norm : ‖z‖ = r := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, he₀_norm, mul_one]
  have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    rw [mem_ball_zero_iff, hz_norm]; exact hr_lt
  have hfz : radialNormalCounterexample n hn z = 0 := by
    rw [radialNormalCounterexample_apply, PiLp.smul_apply, smul_eq_mul]
    change (r : ℂ) * e₀ i₁ / (1 - z i₀) = 0
    rw [h01, mul_zero, zero_div]
  have hf_at : AnalyticAt ℂ (radialNormalCounterexample n hn) z :=
    hf.analyticAt_of_finiteDimensional (isOpen_ball.mem_nhds hz_ball)
  have hslice_eq : (fun t : ℂ ↦ radialNormalCounterexample n hn (z + t • e₁)) =
      fun t : ℂ ↦ t * (1 - (r : ℂ))⁻¹ := by
    ext t
    rw [radialNormalCounterexample_apply, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    change ((r : ℂ) * e₀ i₁ + t * e₁ i₁) / (1 - ((r : ℂ) * e₀ i₀ + t * e₁ i₀)) =
      t * (1 - (r : ℂ))⁻¹
    rw [h01, h10, h00, h11]
    simp [div_eq_mul_inv]
  have hline : HasDerivAt (fun t : ℂ ↦ z + t • e₁) e₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const e₁).const_add z
  have hfd_e₁ : fderiv ℂ (radialNormalCounterexample n hn) z e₁ = (1 - (r : ℂ))⁻¹ := by
    have hfz_fd : HasFDerivAt (radialNormalCounterexample n hn)
        (fderiv ℂ (radialNormalCounterexample n hn) z) (z + (0 : ℂ) • e₁) := by
      simpa using hf_at.differentiableAt.hasFDerivAt
    have hd1 : HasDerivAt (fun t : ℂ ↦ radialNormalCounterexample n hn (z + t • e₁))
        (fderiv ℂ (radialNormalCounterexample n hn) z e₁) 0 := by
      simpa only [Function.comp_def] using hfz_fd.comp_hasDerivAt (0 : ℂ) hline
    have hd2 : HasDerivAt (fun t : ℂ ↦ t * (1 - (r : ℂ))⁻¹) ((1 - (r : ℂ))⁻¹) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const ((1 - (r : ℂ))⁻¹)
    rw [hslice_eq] at hd1
    exact hd1.unique hd2
  have hinner_zero : inner ℂ z e₁ = 0 := by
    rw [inner_smul_left, EuclideanSpace.inner_single_right]
    change (starRingEnd ℂ) (r : ℂ) * (1 * (starRingEnd ℂ) (e₀ i₁)) = 0
    rw [h01, map_zero, mul_zero, mul_zero]
  have hberg : bergmanInner z e₁ e₁ = ((n : ℝ) + 1) / (1 - r ^ 2) := by
    rw [bergmanInner_self_eq, hz_norm, he₁_norm, hinner_zero, norm_zero, zero_pow two_ne_zero,
      mul_zero, add_zero, one_pow, mul_one, div_eq_mul_inv]
  have hlf := hC z hz_ball e₁
  rw [Complex.re_leviForm_log_one_add_norm_sq_self hf_at.contDiffAt e₁, hfd_e₁, hfz, norm_zero,
    zero_pow two_ne_zero, add_zero, one_pow, div_one, norm_inv, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg h1mr_pos.le, inv_pow, hberg]
    at hlf
  have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hlf' : ((1 - r) ^ 2)⁻¹ ≤ max C 0 * (((n : ℝ) + 1) / (1 - r ^ 2)) :=
    hlf.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (div_nonneg (by positivity) h1mr2_pos.le))
  have hmul := mul_le_mul_of_nonneg_left hlf'
    (mul_nonneg (sq_nonneg (1 - r)) (show 0 ≤ 1 + r by linarith))
  have hfact : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
  have hlhs : (1 - r) ^ 2 * (1 + r) * ((1 - r) ^ 2)⁻¹ = 1 + r := by
    field_simp [h1mr_pos.ne']
  have hrhs : (1 - r) ^ 2 * (1 + r) * (max C 0 * (((n : ℝ) + 1) / (1 - r ^ 2))) =
      max C 0 * ((n : ℝ) + 1) * (1 - r) := by
    rw [hfact]
    field_simp [h1mr_pos.ne', (show 1 + r ≠ 0 by linarith)]
  rw [hlhs, hrhs] at hmul
  have hbound : max C 0 * ((n : ℝ) + 1) * (1 - r) ≤ 1 / 2 := by
    rw [h1mr_eq]
    calc max C 0 * ((n : ℝ) + 1) * (2 * K)⁻¹
          ≤ K * (2 * K)⁻¹ :=
            mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (by positivity)
      _ = 1 / 2 := by field_simp [hK_pos.ne']
  linarith

/-- Kobayashi-metric domain form of `not_isNormalOnUnitBall_radialNormalCounterexample`. -/
theorem not_isNormalOnDomain_radialNormalCounterexample (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsNormalOnDomain (radialNormalCounterexample n hn)
      (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  rw [isNormalOnDomain_unitBall_iff_isNormalOnUnitBall
    (differentiableOn_radialNormalCounterexample n hn)]
  exact not_isNormalOnUnitBall_radialNormalCounterexample n hn

/-- **Summary counterexample for all `n ≥ 2`**: there exists a holomorphic function on the open
Euclidean unit ball `𝔹ⁿ` whose restriction to every complex line through the origin is normal on
`𝔻`, yet which is not normal on `𝔹ⁿ`. -/
theorem exists_not_isNormalOnUnitBall_forall_sphere_isNormalMeromorphic {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : EuclideanSpace ℂ (Fin n) → ℂ,
      DifferentiableOn ℂ f (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) ∧
      (∀ c ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        IsNormalMeromorphic (restrictOriginLine f c)) ∧
      ¬ IsNormalOnUnitBall f :=
  ⟨radialNormalCounterexample n hn,
    differentiableOn_radialNormalCounterexample n hn,
    fun _ hc ↦ isNormalMeromorphic_restrictOriginLine_radialNormalCounterexample n hn hc,
    not_isNormalOnUnitBall_radialNormalCounterexample n hn⟩

end HigherDimCounterexample

end Papers.arxiv_2601_20603
