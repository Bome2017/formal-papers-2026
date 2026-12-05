module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Spherical Surface Measure, Hyperplane Slice Nullity, and Rademacher on the Sphere

This module develops the spherical measure `sphereMeasure n` on the unit sphere
`UnitSphere n = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`, establishes nullity of
hyperplane slices (`sphereMeasure_inner_eq_zero`), and proves Rademacher differentiability of
Lipschitz functions on the sphere via their 1-homogeneous radial extensions `radialHomog`,
together with the quadratic-root uniqueness lemma for supporting hyperboloids and ellipsoids.

## Main declarations

* `UnitSphere`: the unit sphere `S^{n-1} ⊂ EuclideanSpace ℝ (Fin n)`, with `nonempty_unitSphere`.
* `sphereMeasure`: the canonical spherical measure `(volume).toSphere` on `UnitSphere n`, with
  `sphereMeasure_def`, `sphereMeasure_univ_ne_top`, `sphereMeasure_univ_pos`, and
  `sphereMeasure_mono_null`.
* `sphereMeasure_eq_zero_of_shell_null`: nullity on `UnitSphere n` from nullity of an open
  radial shell in `EuclideanSpace ℝ (Fin n)` (without measurability assumptions).
* `sphereMeasure_inner_eq_zero` and `infinite_inner_image_of_sphereMeasure_pos`: for `2 ≤ n`,
  hyperplane slices `{x | ⟪x, m⟫ = c}` have `sphereMeasure n`-measure zero, so any set of
  positive measure takes infinitely many inner-product values with any unit vector `m`.
* `radialHomog`, `radialHomog_zero`, `radialHomog_of_ne_zero`, `radialHomog_coe`,
  `radialHomog_smul`, `radialHomog_smul_sphere`, `differentiableAt_radialHomog_smul_iff`,
  `lipschitzOnWith_radialHomog_shell_of_bound`, `lipschitzOnWith_radialHomog_shell`,
  `locallyLipschitzOn_radialHomog`, `ae_differentiableAt_radialHomog`: 1-homogeneous radial
  extension and almost-everywhere Fréchet differentiability via Rademacher's theorem.
* `hasFDerivAt_norm_sub_inner`, `fderiv_norm_sub_inner_unitSphere`,
  `unique_supporting_of_differentiableAt_radialHomog`,
  `unique_supporting_hyperboloid_of_differentiableAt`,
  `unique_supporting_ellipsoid_of_differentiableAt`: Fréchet derivative of supporting quadric
  potentials and uniqueness of supporting parameters `(m, b)` at differentiable points.

## Source correspondence

Supports Sections 3–5 of Haokun Sui and Feida Jiang, "Far field refraction problem with loss of
energy in negative refractive index material", arXiv:2603.11092v1 (specifically nullity of the
singular set via Rademacher's theorem in Lemmas `lem3.1`, `lem4.1`, Remark `rem3.1`, Remark
`rem4.2`, and the hyperplane-slice argument in Theorems `thm3.3`, `thm4.2`).

## Source notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_2603_11092

/-! ### Unit Sphere and Canonical Spherical Measure -/

/-- The unit sphere `S^{n-1}` inside `EuclideanSpace ℝ (Fin n)`. -/
abbrev UnitSphere (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-- The canonical spherical measure on `UnitSphere n`, induced by Lebesgue volume on
`EuclideanSpace ℝ (Fin n)` via `MeasureTheory.Measure.toSphere`. -/
noncomputable def sphereMeasure (n : ℕ) : Measure (UnitSphere n) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definition unfolding lemma for `sphereMeasure`. -/
theorem sphereMeasure_def (n : ℕ) :
    sphereMeasure n = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  rfl

/-- `sphereMeasure n` is a finite measure on `UnitSphere n`. -/
instance instIsFiniteMeasureSphereMeasure (n : ℕ) : IsFiniteMeasure (sphereMeasure n) :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)

/-- Every nonempty open subset of `UnitSphere n` has positive `sphereMeasure n`. -/
instance instIsOpenPosMeasureSphereMeasure (n : ℕ) : (sphereMeasure n).IsOpenPosMeasure :=
  inferInstanceAs ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.IsOpenPosMeasure)

/-- The total spherical measure of `UnitSphere n` is finite. -/
theorem sphereMeasure_univ_ne_top (n : ℕ) : sphereMeasure n Set.univ ≠ ⊤ :=
  measure_ne_top _ _

/-- When `1 ≤ n`, `UnitSphere n` is nonempty. -/
theorem nonempty_unitSphere {n : ℕ} (hn : 1 ≤ n) : Nonempty (UnitSphere n) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩⟩

/-- When `1 ≤ n`, the total spherical measure of `UnitSphere n` is strictly positive. -/
theorem sphereMeasure_univ_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sphereMeasure n Set.univ :=
  isOpen_univ.measure_pos (sphereMeasure n)
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩, Set.mem_univ _⟩

/-- Subset monotonicity of null sets for `sphereMeasure`. -/
theorem sphereMeasure_mono_null {n : ℕ} {s t : Set (UnitSphere n)} (hst : s ⊆ t)
    (ht : sphereMeasure n t = 0) : sphereMeasure n s = 0 :=
  measure_mono_null hst ht

/-! ### Shell Nullity Criterion and Hyperplane Slices -/

/-- If a nontrivial radial shell `(a, b) • s` (`0 < a < b`) has Lebesgue measure zero in
`EuclideanSpace ℝ (Fin n)`, then `s` has `sphereMeasure n`-measure zero (without any
measurability assumption on `s`). -/
theorem sphereMeasure_eq_zero_of_shell_null {n : ℕ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {s : Set (UnitSphere n)}
    (hvol : (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (Set.Ioo a b • (Subtype.val '' s)) = 0) :
    sphereMeasure n s = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let I : Set (Set.Ioi (0 : ℝ)) := Subtype.val ⁻¹' Set.Ioo a b
  have hI_meas : MeasurableSet I :=
    measurableSet_Ioo.preimage continuous_subtype_val.measurable
  have hI_pos : 0 < Measure.volumeIoiPow (n - 1) I := by
    rw [Measure.volumeIoiPow, withDensity_apply _ hI_meas]
    let c : ℝ≥0∞ := ENNReal.ofReal (a ^ (n - 1))
    have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (pow_pos ha _)
    have hle : c * (Measure.comap Subtype.val volume) I ≤
        ∫⁻ r in I, ENNReal.ofReal (r.1 ^ (n - 1)) ∂(Measure.comap Subtype.val volume) := by
      rw [← setLIntegral_const (μ := Measure.comap Subtype.val volume) I c]
      exact lintegral_mono_ae (ae_restrict_of_forall_mem hI_meas fun r hr ↦
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le hr.1.le _))
    have hembI : MeasurableEmbedding (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ioi
    have him : Subtype.val '' I = Set.Ioo a b := by
      ext x
      exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, ha.trans hx.1⟩, hx, rfl⟩⟩
    have hcomapI : (Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) volume) I =
        ENNReal.ofReal (b - a) := by
      rw [hembI.comap_apply, him, Real.volume_Ioo]
    rw [hcomapI] at hle
    exact lt_of_lt_of_le (ENNReal.mul_pos hc_pos.ne' (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
      hle
  obtain ⟨A, hsA, hA_meas, hA_vol⟩ := exists_measurable_superset_of_null hvol
  have hemb0 : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set E) → E) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl
  have hcomapA : (volume.comap (Subtype.val : ({0}ᶜ : Set E) → E)) (Subtype.val ⁻¹' A) = 0 := by
    rw [hemb0.comap_apply]
    exact measure_mono_null (Set.image_preimage_subset _ _) hA_vol
  let B : Set (UnitSphere n × Set.Ioi (0 : ℝ)) :=
    (homeomorphUnitSphereProd E).symm ⁻¹' (Subtype.val ⁻¹' A)
  have hB_meas : MeasurableSet B :=
    (hA_meas.preimage continuous_subtype_val.measurable).preimage
      (homeomorphUnitSphereProd E).symm.continuous.measurable
  have hmp : MeasurePreserving (homeomorphUnitSphereProd E)
      ((volume : Measure E).comap Subtype.val)
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    have h := Measure.measurePreserving_homeomorphUnitSphereProd (μ := (volume : Measure E))
    rwa [finrank_euclideanSpace_fin] at h
  have hB_vol : ((sphereMeasure n).prod (Measure.volumeIoiPow (n - 1))) B = 0 := by
    have hpre : homeomorphUnitSphereProd E ⁻¹' B = Subtype.val ⁻¹' A := by
      ext z
      simp [B]
    rw [sphereMeasure_def, ← hmp.measure_preimage hB_meas.nullMeasurableSet, hpre, hcomapA]
  have hsI_sub : s ×ˢ I ⊆ B := by
    rintro ⟨x, r⟩ ⟨hx, hr⟩
    refine hsA ⟨r.1, hr, (x : E), ⟨x, hx, rfl⟩, ?_⟩
    simp [homeomorphUnitSphereProd_symm_apply_coe]
  have hprod0 : ((sphereMeasure n).prod (Measure.volumeIoiPow (n - 1))) (s ×ˢ I) = 0 :=
    measure_mono_null hsI_sub hB_vol
  rw [Measure.prod_prod, mul_eq_zero] at hprod0
  exact hprod0.resolve_right hI_pos.ne'

/-- For `2 ≤ n`, any hyperplane slice `{x : UnitSphere n | ⟪x, m⟫_ℝ = c}` has
`sphereMeasure n`-measure zero. -/
theorem sphereMeasure_inner_eq_zero {n : ℕ} (hn : 2 ≤ n) (m : UnitSphere n) (c : ℝ) :
    sphereMeasure n {x : UnitSphere n |
      ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ = c} = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (UnitSphere n) := {x : UnitSphere n | ⟪(x : E), (m : E)⟫_ℝ = c}
  apply sphereMeasure_eq_zero_of_shell_null
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  rcases lt_trichotomy (|c|) 1 with hlt | heq | hgt
  · cases n with
    | zero => omega
    | succ k =>
      let v : Fin (k + 1) → E := fun _ ↦ (m : E)
      have hv : Orthonormal ℝ (({0} : Set (Fin (k + 1))).domRestrict v) := by
        refine ⟨fun ⟨i, hi⟩ ↦ by simp [Set.domRestrict_apply, v], ?_⟩
        intro ⟨i, hi⟩ ⟨j, hj⟩ hij
        exfalso
        exact hij (Subtype.ext ((Set.mem_singleton_iff.mp hi).trans
          (Set.mem_singleton_iff.mp hj).symm))
      obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [E])
      have hb0 : b 0 = (m : E) := hb 0 (Set.mem_singleton 0)
      let e : E ≃ᵐ (ℝ × (Fin k → ℝ)) :=
        b.repr.toMeasurableEquiv.trans
          ((MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm.trans
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0))
      have hmp_e : MeasurePreserving e volume (volume.prod volume) :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).comp
          ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k + 1))).comp
            b.measurePreserving_repr)
      let g : (Fin k → ℝ) → ℝ := fun w ↦ c * Real.sqrt ((∑ j : Fin k, w j ^ 2) / (1 - c ^ 2))
      let G : Set (ℝ × (Fin k → ℝ)) := {p | p.1 = g p.2}
      have hg_cont : Continuous g := by fun_prop
      have hG_meas : MeasurableSet G :=
        (isClosed_eq continuous_fst (hg_cont.comp continuous_snd)).measurableSet
      have hG_vol : (volume.prod volume) G = 0 := by
        rw [Measure.prod_apply_symm hG_meas]
        refine lintegral_eq_zero_iff' ?_ |>.mpr (ae_of_all _ fun w ↦ ?_)
        · exact (measurable_measure_prodMk_right hG_meas).aemeasurable
        · have hpre : (fun t ↦ (t, w)) ⁻¹' G = {g w} := by
            ext t
            simp [G]
          dsimp only
          rw [hpre, Real.volume_singleton]
          rfl
      have heG_vol : (volume : Measure E) (e ⁻¹' G) = 0 := by
        rwa [hmp_e.measure_preimage hG_meas.nullMeasurableSet]
      have hsub : Set.Ioo (1 / 2 : ℝ) 1 • (Subtype.val '' S) ⊆ e ⁻¹' G := by
        rintro _ ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
        change (e (r • (x : E))).1 = g (e (r • (x : E))).2
        have hfst : (e (r • (x : E))).1 = r * c := by
          have h0 : (e (r • (x : E))).1 = b.repr (r • (x : E)) 0 := rfl
          rw [h0, b.repr_apply_apply, hb0, inner_smul_right, real_inner_comm]
          have hx' : ⟪(x : E), (m : E)⟫_ℝ = c := hx
          rw [hx']
        have hnorm_sq : r ^ 2 =
            (e (r • (x : E))).1 ^ 2 + ∑ j : Fin k, ((e (r • (x : E))).2 j) ^ 2 := by
          have h1 : r ^ 2 = ‖r • (x : E)‖ ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hr.1]),
              norm_eq_of_mem_sphere, mul_one]
          rw [h1, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
          simp only [Real.norm_eq_abs, sq_abs]
          rfl
        have hsum_eq : ∑ j : Fin k, ((e (r • (x : E))).2 j) ^ 2 = r ^ 2 * (1 - c ^ 2) := by
          rw [hfst] at hnorm_sq
          linarith
        have hden_pos : 0 < 1 - c ^ 2 := by
          have hcsq : c ^ 2 < 1 := by nlinarith [sq_abs c, abs_nonneg c]
          linarith
        have hdiv : (∑ j : Fin k, ((e (r • (x : E))).2 j) ^ 2) / (1 - c ^ 2) = r ^ 2 := by
          rw [hsum_eq, mul_div_cancel_right₀ _ hden_pos.ne']
        simp only [g, hdiv, Real.sqrt_sq (by linarith [hr.1] : 0 ≤ r), hfst, mul_comm]
      exact measure_mono_null hsub heG_vol
  · have hcsq : c ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
    let spanM : Submodule ℝ E := Submodule.span ℝ {(m : E)}
    have hne_top : spanM ≠ ⊤ := by
      intro htop
      have hrank : Module.finrank ℝ spanM ≤ 1 := by
        simpa [spanM] using finrank_span_le_card ({(m : E)} : Set E)
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hrank
      omega
    have hsub : Set.Ioo (1 / 2 : ℝ) 1 • (Subtype.val '' S) ⊆ (spanM : Set E) := by
      rintro _ ⟨r, _, _, ⟨x, hx, rfl⟩, rfl⟩
      have hx_in : ⟪(x : E), (m : E)⟫_ℝ = c := hx
      have hsq0 : ‖(x : E) - c • (m : E)‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, inner_smul_right, hx_in]
        linarith
      have hxm : (x : E) = c • (m : E) := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
      dsimp only
      rw [hxm, smul_smul]
      exact Submodule.smul_mem spanM (r * c) (Submodule.subset_span (Set.mem_singleton _))
    exact measure_mono_null hsub (Measure.addHaar_submodule volume spanM hne_top)
  · have hS_empty : {x : UnitSphere n | ⟪(x : E), (m : E)⟫_ℝ = c} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hle := abs_real_inner_le_norm (x : E) (m : E)
      rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, hx] at hle
      linarith
    simp [hS_empty]

/-- For `2 ≤ n`, any subset of `UnitSphere n` with positive `sphereMeasure n`-measure takes
infinitely many inner-product values against any given unit vector `m`. -/
theorem infinite_inner_image_of_sphereMeasure_pos {n : ℕ} (hn : 2 ≤ n)
    {s : Set (UnitSphere n)} (hs : 0 < sphereMeasure n s) (m : UnitSphere n) :
    ((fun x : UnitSphere n ↦
      ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ) '' s).Infinite := by
  intro hfin
  let D := (fun x : UnitSphere n ↦
    ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ) '' s
  have hsub : s ⊆ ⋃ c ∈ D, {x : UnitSphere n |
      ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ = c} := by
    intro x hx
    exact Set.mem_biUnion ⟨x, hx, rfl⟩ rfl
  have hnull : sphereMeasure n (⋃ c ∈ D, {x : UnitSphere n |
      ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ = c}) = 0 :=
    (measure_biUnion_null_iff hfin.countable).mpr fun c _ ↦
      sphereMeasure_inner_eq_zero hn m c
  exact hs.ne' (measure_mono_null hsub hnull)

/-! ### 1-Homogeneous Radial Extension and Rademacher on the Sphere -/

/-- The 1-homogeneous radial extension of `f : UnitSphere n → ℝ` to `EuclideanSpace ℝ (Fin n)`,
vanishing at `0`. -/
noncomputable def radialHomog {n : ℕ} (f : UnitSphere n → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hy : y = 0 then 0
  else ‖y‖ * f ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)])⟩

/-- Evaluation of `radialHomog f` at `0`. -/
@[simp]
theorem radialHomog_zero {n : ℕ} (f : UnitSphere n → ℝ) :
    radialHomog f 0 = 0 := by
  simp [radialHomog]

/-- Evaluation of `radialHomog f` at a nonzero vector `y`. -/
theorem radialHomog_of_ne_zero {n : ℕ} (f : UnitSphere n → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    radialHomog f y = ‖y‖ * f ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)])⟩ := by
  simp [radialHomog, hy]

/-- On `UnitSphere n`, `radialHomog f` restricts to `f`. -/
@[simp]
theorem radialHomog_coe {n : ℕ} (f : UnitSphere n → ℝ) (x : UnitSphere n) :
    radialHomog f (x : EuclideanSpace ℝ (Fin n)) = f x := by
  have hx : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := ne_zero_of_mem_unit_sphere x
  rw [radialHomog_of_ne_zero f hx]
  have hsub : (⟨‖(x : EuclideanSpace ℝ (Fin n))‖⁻¹ • (x : EuclideanSpace ℝ (Fin n)),
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩ : UnitSphere n) = x := by
    ext i
    simp
  rw [congrArg f hsub, norm_eq_of_mem_sphere, one_mul]

/-- Positive 1-homogeneity of `radialHomog f`. -/
theorem radialHomog_smul {n : ℕ} (f : UnitSphere n → ℝ) {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin n)) :
    radialHomog f (r • y) = r * radialHomog f y := by
  by_cases hy : y = 0
  · subst hy
    simp
  · have hry : r • y ≠ 0 := smul_ne_zero hr.ne' hy
    have hnorm : ‖r • y‖ = r * ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hvec : ‖r • y‖⁻¹ • (r • y) = ‖y‖⁻¹ • y := by
      rw [hnorm, mul_inv, mul_comm r⁻¹ ‖y‖⁻¹, smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
    rw [radialHomog_of_ne_zero f hry, radialHomog_of_ne_zero f hy]
    have hsub : (⟨‖r • y‖⁻¹ • (r • y), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hry)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hry)])⟩ : UnitSphere n) =
        ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)])⟩ :=
      Subtype.ext hvec
    rw [congrArg f hsub, hnorm, mul_assoc]

/-- Evaluation of `radialHomog f` on a positive scalar multiple of a unit sphere vector. -/
@[simp]
theorem radialHomog_smul_sphere {n : ℕ} (f : UnitSphere n → ℝ) {r : ℝ} (hr : 0 < r)
    (x : UnitSphere n) :
    radialHomog f (r • (x : EuclideanSpace ℝ (Fin n))) = r * f x := by
  rw [radialHomog_smul f hr, radialHomog_coe]

/-- Scaling invariance of Fréchet differentiability for `radialHomog f`. -/
theorem differentiableAt_radialHomog_smul_iff {n : ℕ} (f : UnitSphere n → ℝ) {r : ℝ}
    (hr : 0 < r) (y : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (radialHomog f) (r • y) ↔ DifferentiableAt ℝ (radialHomog f) y := by
  constructor
  · intro h
    have heq : radialHomog f = fun z ↦ r⁻¹ * radialHomog f (r • z) := by
      ext z
      rw [radialHomog_smul f hr z, inv_mul_cancel_left₀ hr.ne']
    rw [heq]
    have hsmul : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ r • z) y :=
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).differentiableAt
    exact (h.comp y hsmul).const_mul r⁻¹
  · intro h
    have hr' : 0 < r⁻¹ := inv_pos.mpr hr
    have heq : radialHomog f = fun z ↦ r * radialHomog f (r⁻¹ • z) := by
      ext z
      rw [radialHomog_smul f hr' z, mul_inv_cancel_left₀ hr.ne']
    rw [heq]
    have hsmul : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ r⁻¹ • z) (r • y) :=
      (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).differentiableAt
    have h' : DifferentiableAt ℝ (radialHomog f) (r⁻¹ • (r • y)) := by
      simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using h
    exact (h'.comp (r • y) hsmul).const_mul r

private lemma norm_smul_sub_unit_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {x₁ x₂ : E} (hx₁ : ‖x₁‖ = 1) (hx₂ : ‖x₂‖ = 1) :
    r₂ * ‖x₁ - x₂‖ ≤ 2 * ‖r₁ • x₁ - r₂ • x₂‖ := by
  have hvec : r₂ • (x₁ - x₂) = (r₂ - r₁) • x₁ + (r₁ • x₁ - r₂ • x₂) := by
    rw [smul_sub, sub_smul]
    abel
  have hn1 : ‖r₁ • x₁‖ = r₁ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₁, hx₁, mul_one]
  have hn2 : ‖r₂ • x₂‖ = r₂ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₂, hx₂, mul_one]
  have hsub : |r₂ - r₁| ≤ ‖r₁ • x₁ - r₂ • x₂‖ := by
    simpa [hn1, hn2, norm_sub_rev] using abs_norm_sub_norm_le (r₂ • x₂) (r₁ • x₁)
  calc
    r₂ * ‖x₁ - x₂‖ = ‖r₂ • (x₁ - x₂)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₂]
    _ = ‖(r₂ - r₁) • x₁ + (r₁ • x₁ - r₂ • x₂)‖ := by rw [hvec]
    _ ≤ ‖(r₂ - r₁) • x₁‖ + ‖r₁ • x₁ - r₂ • x₂‖ := norm_add_le _ _
    _ = |r₂ - r₁| + ‖r₁ • x₁ - r₂ • x₂‖ := by rw [norm_smul, Real.norm_eq_abs, hx₁, mul_one]
    _ ≤ ‖r₁ • x₁ - r₂ • x₂‖ + ‖r₁ • x₁ - r₂ • x₂‖ := by gcongr
    _ = 2 * ‖r₁ • x₁ - r₂ • x₂‖ := (two_mul _).symm

/-- If `f : UnitSphere n → ℝ` is `K`-Lipschitz on `U` and bounded in absolute value by `M` on `U`,
then `radialHomog f` is Lipschitz on any positive radial shell `Set.Ioo a b • (Subtype.val '' U)`
with constant `Real.toNNReal (M + 2 * K)`. -/
theorem lipschitzOnWith_radialHomog_shell_of_bound {n : ℕ} {f : UnitSphere n → ℝ} {K : ℝ≥0}
    {U : Set (UnitSphere n)} (hf : LipschitzOnWith K f U) {M : ℝ} (hM : ∀ x ∈ U, |f x| ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) :
    LipschitzOnWith (Real.toNNReal (M + 2 * (K : ℝ))) (radialHomog f)
      (Set.Ioo a b • (Subtype.val '' U)) := by
  refine LipschitzOnWith.of_dist_le' ?_
  rintro _ ⟨r₁, hr₁, _, ⟨x₁, hx₁, rfl⟩, rfl⟩ _ ⟨r₂, hr₂, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt ha hr₁.1
  have hr₂_pos : 0 < r₂ := lt_of_le_of_lt ha hr₂.1
  rw [radialHomog_smul_sphere f hr₁_pos x₁, radialHomog_smul_sphere f hr₂_pos x₂,
    Real.dist_eq, dist_eq_norm]
  have h1 : r₁ * f x₁ - r₂ * f x₂ = (r₁ - r₂) * f x₁ + r₂ * (f x₁ - f x₂) := by ring
  have hnorm₁ : ‖r₁ • (x₁ : EuclideanSpace ℝ (Fin n))‖ = r₁ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₁_pos, norm_eq_of_mem_sphere, mul_one]
  have hnorm₂ : ‖r₂ • (x₂ : EuclideanSpace ℝ (Fin n))‖ = r₂ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₂_pos, norm_eq_of_mem_sphere, mul_one]
  have hr_diff : |r₁ - r₂| ≤ ‖r₁ • (x₁ : EuclideanSpace ℝ (Fin n)) -
      r₂ • (x₂ : EuclideanSpace ℝ (Fin n))‖ := by
    simpa [hnorm₁, hnorm₂] using abs_norm_sub_norm_le
      (r₁ • (x₁ : EuclideanSpace ℝ (Fin n))) (r₂ • (x₂ : EuclideanSpace ℝ (Fin n)))
  have hfx_diff : |f x₁ - f x₂| ≤ (K : ℝ) * ‖(x₁ : EuclideanSpace ℝ (Fin n)) -
      (x₂ : EuclideanSpace ℝ (Fin n))‖ := by
    simpa [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] using hf.dist_le_mul x₁ hx₁ x₂ hx₂
  have hx_mul : r₂ * ‖(x₁ : EuclideanSpace ℝ (Fin n)) - (x₂ : EuclideanSpace ℝ (Fin n))‖ ≤
      2 * ‖r₁ • (x₁ : EuclideanSpace ℝ (Fin n)) - r₂ • (x₂ : EuclideanSpace ℝ (Fin n))‖ :=
    norm_smul_sub_unit_le hr₁_pos hr₂_pos (norm_eq_of_mem_sphere x₁) (norm_eq_of_mem_sphere x₂)
  calc
    |r₁ * f x₁ - r₂ * f x₂| = |(r₁ - r₂) * f x₁ + r₂ * (f x₁ - f x₂)| := by rw [h1]
    _ ≤ |(r₁ - r₂) * f x₁| + |r₂ * (f x₁ - f x₂)| := abs_add_le _ _
    _ = |r₁ - r₂| * |f x₁| + r₂ * |f x₁ - f x₂| := by
      rw [abs_mul, abs_mul, abs_of_pos hr₂_pos]
    _ ≤ ‖r₁ • (x₁ : EuclideanSpace ℝ (Fin n)) - r₂ • (x₂ : EuclideanSpace ℝ (Fin n))‖ * M +
        r₂ * ((K : ℝ) * ‖(x₁ : EuclideanSpace ℝ (Fin n)) -
          (x₂ : EuclideanSpace ℝ (Fin n))‖) := by
      gcongr
      exact hM x₁ hx₁
    _ = M * ‖r₁ • (x₁ : EuclideanSpace ℝ (Fin n)) - r₂ • (x₂ : EuclideanSpace ℝ (Fin n))‖ +
        (K : ℝ) * (r₂ * ‖(x₁ : EuclideanSpace ℝ (Fin n)) -
          (x₂ : EuclideanSpace ℝ (Fin n))‖) := by ring
    _ ≤ M * ‖r₁ • (x₁ : EuclideanSpace ℝ (Fin n)) - r₂ • (x₂ : EuclideanSpace ℝ (Fin n))‖ +
        (K : ℝ) * (2 * ‖r₁ • (x₁ : EuclideanSpace ℝ (Fin n)) -
          r₂ • (x₂ : EuclideanSpace ℝ (Fin n))‖) := by
      gcongr
    _ = (M + 2 * (K : ℝ)) *
        ‖r₁ • (x₁ : EuclideanSpace ℝ (Fin n)) - r₂ • (x₂ : EuclideanSpace ℝ (Fin n))‖ := by ring

/-- Any `LipschitzOnWith K f U` on a subset `U` of `UnitSphere n` automatically gives a
Lipschitz extension `radialHomog f` on any nonnegative radial shell `Set.Ioo a b • (↑) '' U`. -/
theorem lipschitzOnWith_radialHomog_shell {n : ℕ} {f : UnitSphere n → ℝ} {K : ℝ≥0}
    {U : Set (UnitSphere n)} (hf : LipschitzOnWith K f U) {a b : ℝ} (ha : 0 ≤ a) :
    ∃ K' : ℝ≥0, LipschitzOnWith K' (radialHomog f) (Set.Ioo a b • (Subtype.val '' U)) := by
  by_cases hU : U.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hU
    refine ⟨Real.toNNReal (2 * (K : ℝ) + |f x₀| + 2 * (K : ℝ)),
      lipschitzOnWith_radialHomog_shell_of_bound hf (fun x hx ↦ ?_) ha⟩
    have hdist : dist x x₀ ≤ 2 := by
      rw [Subtype.dist_eq, dist_eq_norm]
      calc
        ‖(x : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))‖
            ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ + ‖(x₀ : EuclideanSpace ℝ (Fin n))‖ :=
          norm_sub_le _ _
        _ = 2 := by rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]; norm_num
    have hlip : |f x - f x₀| ≤ (K : ℝ) * 2 := by
      have h := hf.dist_le_mul x hx x₀ hx₀
      rw [Real.dist_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_left hdist K.2)
    calc
      |f x| = |(f x - f x₀) + f x₀| := by ring_nf
      _ ≤ |f x - f x₀| + |f x₀| := abs_add_le _ _
      _ ≤ 2 * (K : ℝ) + |f x₀| := by linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hU
    subst hU
    simp

/-- If `f` is `K`-Lipschitz on `U : Set (UnitSphere n)`, then `radialHomog f` is locally Lipschitz
on the open shell `Set.Ioo (1 / 2 : ℝ) 2 • (Subtype.val '' U)`. -/
theorem locallyLipschitzOn_radialHomog {n : ℕ} {f : UnitSphere n → ℝ} {K : ℝ≥0}
    {U : Set (UnitSphere n)} (hf : LipschitzOnWith K f U) :
    LocallyLipschitzOn (Set.Ioo (1 / 2 : ℝ) 2 • (Subtype.val '' U)) (radialHomog f) := by
  obtain ⟨K', hK'⟩ := lipschitzOnWith_radialHomog_shell hf (a := 1 / 2) (b := 2) (by norm_num)
  exact fun _ _ ↦ ⟨K', _, self_mem_nhdsWithin, hK'⟩

/-- **Rademacher's theorem on the sphere**: if `f : UnitSphere n → ℝ` is Lipschitz on an open set
`U : Set (UnitSphere n)`, then `radialHomog f` is Fréchet differentiable at `x` for
`sphereMeasure n`-almost every `x ∈ U`. -/
theorem ae_differentiableAt_radialHomog {n : ℕ} {U : Set (UnitSphere n)}
    (hU : IsOpen U) {f : UnitSphere n → ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f U) :
    ∀ᵐ x ∂(sphereMeasure n), x ∈ U →
      DifferentiableAt ℝ (radialHomog f) (x : EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let V : Set E := Set.Ioo (1 / 2 : ℝ) 2 • (Subtype.val '' U)
  have hV_open : IsOpen V :=
    isOpen_Ioo.smul_sphere one_ne_zero (by norm_num) hU
  obtain ⟨K', hK'⟩ := lipschitzOnWith_radialHomog_shell hf (a := 1 / 2) (b := 2) (by norm_num)
  have hrad : ∀ᵐ y ∂(volume : Measure E), y ∈ V → DifferentiableAt ℝ (radialHomog f) y := by
    filter_upwards [hK'.ae_differentiableWithinAt_of_mem (μ := volume)] with y hy hyV
    exact (hy hyV).differentiableAt (hV_open.mem_nhds hyV)
  let N : Set E := {y ∈ V | ¬ DifferentiableAt ℝ (radialHomog f) y}
  have hN_vol : (volume : Measure E) N = 0 := by
    rw [ae_iff] at hrad
    convert hrad using 2
    ext y
    simp [N, not_imp]
  let S : Set (UnitSphere n) :=
    {x ∈ U | ¬ DifferentiableAt ℝ (radialHomog f) (x : E)}
  have hsub : Set.Ioo (1 / 2 : ℝ) 2 • (Subtype.val '' S) ⊆ N := by
    rintro _ ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨⟨r, hr, _, ⟨x, hx.1, rfl⟩, rfl⟩, ?_⟩
    rw [differentiableAt_radialHomog_smul_iff f (by linarith [hr.1] : 0 < r) (x : E)]
    exact hx.2
  have hS_null : sphereMeasure n S = 0 :=
    sphereMeasure_eq_zero_of_shell_null (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 2) (measure_mono_null hsub hN_vol)
  rw [ae_iff]
  convert hS_null using 2
  ext x
  simp [S, not_imp]

/-! ### Derivatives of Quadric Potentials and Uniqueness of Supporting Quadrics -/

private theorem hasFDerivAt_norm_of_ne_zero {n : ℕ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hcomp := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').hasFDerivAt.comp y hsq
  have heq : (Real.sqrt ∘ fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) = fun z ↦ ‖z‖ := by
    ext z
    exact Real.sqrt_sq (norm_nonneg z)
  rw [heq] at hcomp
  have hder : (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt (‖y‖ ^ 2)))).comp
      (2 • innerSL ℝ y) = ‖y‖⁻¹ • innerSL ℝ y := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.sqrt_sq hpos.le,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hpos.ne']
  rwa [hder] at hcomp

/-- Fréchet derivative of the supporting quadric potential `z ↦ (‖z‖ - κ * ⟪m, z⟫_ℝ) / b` at
any nonzero `y : EuclideanSpace ℝ (Fin n)`. -/
theorem hasFDerivAt_norm_sub_inner {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) (κ b : ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖ - κ * ⟪m, z⟫_ℝ) / b)
      (innerSL ℝ (b⁻¹ • (‖y‖⁻¹ • y - κ • m))) y := by
  have hinner : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪m, z⟫_ℝ) (innerSL ℝ m) y :=
    (innerSL ℝ m).hasFDerivAt
  have hcomb := ((hasFDerivAt_norm_of_ne_zero hy).sub (hinner.const_mul κ)).mul_const b⁻¹
  have hder : b⁻¹ • (‖y‖⁻¹ • innerSL ℝ y - κ • innerSL ℝ m) =
      innerSL ℝ (b⁻¹ • (‖y‖⁻¹ • y - κ • m)) := by
    ext v
    simp only [smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul,
      inner_smul_left, inner_sub_left, RCLike.conj_to_real]
  rw [hder] at hcomb
  exact hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
    simp [div_eq_mul_inv])

/-- Exact Fréchet derivative of `z ↦ (‖z‖ - κ * ⟪m, z⟫_ℝ) / b` at a unit sphere point
`x : UnitSphere n`. -/
theorem fderiv_norm_sub_inner_unitSphere {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) (κ b : ℝ)
    (x : UnitSphere n) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖ - κ * ⟪m, z⟫_ℝ) / b)
      (x : EuclideanSpace ℝ (Fin n)) =
      innerSL ℝ (b⁻¹ • ((x : EuclideanSpace ℝ (Fin n)) - κ • m)) := by
  have hx : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := ne_zero_of_mem_unit_sphere x
  have h := hasFDerivAt_norm_sub_inner m κ b hx
  rw [norm_eq_of_mem_sphere, inv_one, one_smul] at h
  exact h.fderiv

/-- **Uniqueness of supporting quadrics at differentiable points**:
Let `κ < 0`, `κ ≠ -1`, `U ⊆ UnitSphere n` open, `x₀ ∈ U`, and suppose `radialHomog f` is Fréchet
differentiable at `x₀`. If two parameter pairs `(m₁, b₁)` and `(m₂, b₂)` (`b₁, b₂ > 0`,
`κ ≤ ⟪x₀, m_i⟫_ℝ`) both touch `f` at `x₀` and simultaneously lie above `f` on `U` (hyperboloid
case) or both lie below `f` on `U` (ellipsoid case), then `m₁ = m₂ ∧ b₁ = b₂`. -/
theorem unique_supporting_of_differentiableAt_radialHomog {n : ℕ} {κ : ℝ}
    (hκ : κ < 0) (hκ_ne : κ ≠ -1) {U : Set (UnitSphere n)} (hU : IsOpen U)
    {x₀ : UnitSphere n} (hx₀ : x₀ ∈ U) {f : UnitSphere n → ℝ}
    (hf : DifferentiableAt ℝ (radialHomog f) (x₀ : EuclideanSpace ℝ (Fin n)))
    {m₁ m₂ : UnitSphere n} {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hm₁ : κ ≤ ⟪(x₀ : EuclideanSpace ℝ (Fin n)), (m₁ : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (hm₂ : κ ≤ ⟪(x₀ : EuclideanSpace ℝ (Fin n)), (m₂ : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (h₁ : f x₀ = (1 - κ * ⟪(m₁ : EuclideanSpace ℝ (Fin n)),
      (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ) / b₁)
    (h₂ : f x₀ = (1 - κ * ⟪(m₂ : EuclideanSpace ℝ (Fin n)),
      (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ) / b₂)
    (h_ext :
      (∀ x ∈ U, f x ≤ (1 - κ * ⟪(m₁ : EuclideanSpace ℝ (Fin n)),
          (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) / b₁ ∧
        f x ≤ (1 - κ * ⟪(m₂ : EuclideanSpace ℝ (Fin n)),
          (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) / b₂) ∨
      (∀ x ∈ U, (1 - κ * ⟪(m₁ : EuclideanSpace ℝ (Fin n)),
          (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) / b₁ ≤ f x ∧
        (1 - κ * ⟪(m₂ : EuclideanSpace ℝ (Fin n)),
          (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) / b₂ ≤ f x)) :
    m₁ = m₂ ∧ b₁ = b₂ := by
  let E := EuclideanSpace ℝ (Fin n)
  let V : Set E := Set.Ioi (0 : ℝ) • (Subtype.val '' U)
  have hV_open : IsOpen V := isOpen_Ioi.smul_sphere one_ne_zero (by simp) hU
  have hx₀V : (x₀ : E) ∈ V := ⟨1, Set.mem_Ioi.mpr one_pos, (x₀ : E), ⟨x₀, hx₀, rfl⟩, one_smul _ _⟩
  let g : UnitSphere n → ℝ → E → ℝ := fun m b z ↦ (‖z‖ - κ * ⟪(m : E), z⟫_ℝ) / b
  have hg_homog : ∀ m b {r : ℝ} (_hr : 0 < r) (x : UnitSphere n),
      g m b (r • (x : E)) = r * ((1 - κ * ⟪(m : E), (x : E)⟫_ℝ) / b) := by
    intro m b r hr x
    simp only [g, norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere, mul_one,
      inner_smul_right]
    ring
  have hf_eq : ∀ (m : UnitSphere n) (b : ℝ),
      f x₀ = (1 - κ * ⟪(m : E), (x₀ : E)⟫_ℝ) / b →
      ((∀ x ∈ U, f x ≤ (1 - κ * ⟪(m : E), (x : E)⟫_ℝ) / b) ∨
        (∀ x ∈ U, (1 - κ * ⟪(m : E), (x : E)⟫_ℝ) / b ≤ f x)) →
      fderiv ℝ (radialHomog f) (x₀ : E) =
        innerSL ℝ (b⁻¹ • ((x₀ : E) - κ • (m : E))) := by
    intro m b htouch hside
    have hdiff_sub : HasFDerivAt (fun z : E ↦ g m b z - radialHomog f z)
        (innerSL ℝ (b⁻¹ • ((x₀ : E) - κ • (m : E))) - fderiv ℝ (radialHomog f) (x₀ : E))
        (x₀ : E) := by
      have hg0 := hasFDerivAt_norm_sub_inner (m : E) κ b (ne_zero_of_mem_unit_sphere x₀)
      rw [norm_eq_of_mem_sphere, inv_one, one_smul] at hg0
      exact hg0.sub hf.hasFDerivAt
    have hval0 : g m b (x₀ : E) - radialHomog f (x₀ : E) = 0 := by
      have h1 : g m b (x₀ : E) = (1 - κ * ⟪(m : E), (x₀ : E)⟫_ℝ) / b := by
        simpa using hg_homog m b one_pos x₀
      rw [h1, radialHomog_coe, htouch, sub_self]
    have hderiv0 : innerSL ℝ (b⁻¹ • ((x₀ : E) - κ • (m : E))) -
        fderiv ℝ (radialHomog f) (x₀ : E) = 0 := by
      rcases hside with hle | hge
      · have hmin : IsLocalMin (fun z : E ↦ g m b z - radialHomog f z) (x₀ : E) := by
          refine Filter.eventually_of_mem (hV_open.mem_nhds hx₀V) ?_
          rintro _ ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
          dsimp only
          rw [hval0, hg_homog m b hr x, radialHomog_smul_sphere f hr x, sub_nonneg]
          exact mul_le_mul_of_nonneg_left (hle x hx) hr.le
        exact hmin.hasFDerivAt_eq_zero hdiff_sub
      · have hmax : IsLocalMax (fun z : E ↦ g m b z - radialHomog f z) (x₀ : E) := by
          refine Filter.eventually_of_mem (hV_open.mem_nhds hx₀V) ?_
          rintro _ ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
          dsimp only
          rw [hval0, hg_homog m b hr x, radialHomog_smul_sphere f hr x, sub_nonpos]
          exact mul_le_mul_of_nonneg_left (hge x hx) hr.le
        exact hmax.hasFDerivAt_eq_zero hdiff_sub
    exact (sub_eq_zero.mp hderiv0).symm
  have hd₁ := hf_eq m₁ b₁ h₁ (h_ext.imp (fun h x hx ↦ (h x hx).1) (fun h x hx ↦ (h x hx).1))
  have hd₂ := hf_eq m₂ b₂ h₂ (h_ext.imp (fun h x hx ↦ (h x hx).2) (fun h x hx ↦ (h x hx).2))
  let w : E := b₁⁻¹ • ((x₀ : E) - κ • (m₁ : E))
  have hw_eq : b₂⁻¹ • ((x₀ : E) - κ • (m₂ : E)) = w := innerSL_inj.mp (hd₂.symm.trans hd₁)
  have hbw₁ : b₁ • w = (x₀ : E) - κ • (m₁ : E) := by
    simp only [w, smul_smul, mul_inv_cancel₀ hb₁.ne', one_smul]
  have hbw₂ : b₂ • w = (x₀ : E) - κ • (m₂ : E) := by
    rw [← hw_eq, smul_smul, mul_inv_cancel₀ hb₂.ne', one_smul]
  have hquad : ∀ m : UnitSphere n, ∀ b : ℝ, b • w = (x₀ : E) - κ • (m : E) →
      b ^ 2 * ‖w‖ ^ 2 - 2 * b * ⟪(x₀ : E), w⟫_ℝ + (1 - κ ^ 2) = 0 := by
    intro m b hbw
    have hkm : κ • (m : E) = (x₀ : E) - b • w := by
      rw [hbw]
      abel
    have hsq := congrArg (fun z : E ↦ ‖z‖ ^ 2) hkm
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_eq_of_mem_sphere, mul_one,
      norm_sub_sq_real, inner_smul_right] at hsq
    linarith
  have hq₁ := hquad m₁ b₁ hbw₁
  have hq₂ := hquad m₂ b₂ hbw₂
  have hsub_quad : (b₁ - b₂) * ((b₁ + b₂) * ‖w‖ ^ 2 - 2 * ⟪(x₀ : E), w⟫_ℝ) = 0 := by
    linarith
  have hlin_nn : ∀ m : UnitSphere n, ∀ b : ℝ, 0 < b → κ ≤ ⟪(x₀ : E), (m : E)⟫_ℝ →
      b • w = (x₀ : E) - κ • (m : E) → 0 ≤ b * ‖w‖ ^ 2 - ⟪(x₀ : E), w⟫_ℝ := by
    intro m b hb hm hbw
    have hmul : b * (b * ‖w‖ ^ 2 - ⟪(x₀ : E), w⟫_ℝ) = κ * (κ - ⟪(x₀ : E), (m : E)⟫_ℝ) := by
      have h1 : b * (b * ‖w‖ ^ 2) = ‖b • w‖ ^ 2 := by
        conv_rhs => rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb, mul_pow]
        ring
      have h2 : b * ⟪(x₀ : E), w⟫_ℝ = ⟪(x₀ : E), b • w⟫_ℝ := (inner_smul_right _ _ _).symm
      rw [mul_sub, h1, h2, hbw, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      ring
    have hrhs : 0 ≤ κ * (κ - ⟪(x₀ : E), (m : E)⟫_ℝ) :=
      mul_nonneg_of_nonpos_of_nonpos hκ.le (sub_nonpos.mpr hm)
    rw [← hmul] at hrhs
    exact nonneg_of_mul_nonneg_right hrhs hb
  have h1_nn := hlin_nn m₁ b₁ hb₁ hm₁ hbw₁
  have h2_nn := hlin_nn m₂ b₂ hb₂ hm₂ hbw₂
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, smul_zero, eq_comm, sub_eq_zero] at hbw₁
    have hn1 := congrArg norm hbw₁
    rw [norm_eq_of_mem_sphere, norm_smul, Real.norm_eq_abs, abs_of_neg hκ,
      norm_eq_of_mem_sphere, mul_one] at hn1
    exact hκ_ne (by linarith)
  have hwnorm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  have hb_eq : b₁ = b₂ := by
    by_cases hsum : (b₁ + b₂) * ‖w‖ ^ 2 - 2 * ⟪(x₀ : E), w⟫_ℝ = 0
    · have h1_zero : b₁ * ‖w‖ ^ 2 - ⟪(x₀ : E), w⟫_ℝ = 0 := by linarith
      have h2_zero : b₂ * ‖w‖ ^ 2 - ⟪(x₀ : E), w⟫_ℝ = 0 := by linarith
      have hmul : (b₁ - b₂) * ‖w‖ ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hwnorm_pos.ne')
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hsub_quad).resolve_right hsum)
  refine ⟨?_, hb_eq⟩
  have hkm_eq : κ • (m₁ : E) = κ • (m₂ : E) := by
    have hbw_eq : b₁ • w = b₂ • w := by rw [hb_eq]
    rw [hbw₁, hbw₂] at hbw_eq
    exact sub_right_injective hbw_eq
  exact Subtype.ext (smul_right_injective E hκ.ne hkm_eq)

/-- Uniqueness of supporting semi-hyperboloids at differentiable points of `ρ⁻¹` when `κ < -1`. -/
theorem unique_supporting_hyperboloid_of_differentiableAt {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {U : Set (UnitSphere n)} (hU : IsOpen U) {x₀ : UnitSphere n} (hx₀ : x₀ ∈ U)
    {ρ : UnitSphere n → ℝ}
    (hf : DifferentiableAt ℝ (radialHomog (fun x ↦ (ρ x)⁻¹)) (x₀ : EuclideanSpace ℝ (Fin n)))
    {m₁ m₂ : UnitSphere n} {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hden₁ : ∀ x ∈ U, 0 < 1 - κ * ⟪(m₁ : EuclideanSpace ℝ (Fin n)),
      (x : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (hden₂ : ∀ x ∈ U, 0 < 1 - κ * ⟪(m₂ : EuclideanSpace ℝ (Fin n)),
      (x : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (h₁eq : ρ x₀ = b₁ / (1 - κ * ⟪(m₁ : EuclideanSpace ℝ (Fin n)),
      (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ))
    (h₂eq : ρ x₀ = b₂ / (1 - κ * ⟪(m₂ : EuclideanSpace ℝ (Fin n)),
      (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ))
    (h₁le : ∀ x ∈ U, b₁ / (1 - κ * ⟪(m₁ : EuclideanSpace ℝ (Fin n)),
      (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) ≤ ρ x)
    (h₂le : ∀ x ∈ U, b₂ / (1 - κ * ⟪(m₂ : EuclideanSpace ℝ (Fin n)),
      (x : EuclideanSpace ℝ (Fin n))⟫_ℝ) ≤ ρ x) :
    m₁ = m₂ ∧ b₁ = b₂ := by
  have hm_ge : ∀ m : UnitSphere n,
      κ ≤ ⟪(x₀ : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
    intro m
    have hcs := abs_real_inner_le_norm (x₀ : EuclideanSpace ℝ (Fin n))
      (m : EuclideanSpace ℝ (Fin n))
    rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one] at hcs
    linarith [(abs_le.mp hcs).1]
  refine unique_supporting_of_differentiableAt_radialHomog (by linarith) (by linarith) hU hx₀ hf
    hb₁ hb₂ (hm_ge m₁) (hm_ge m₂) ?_ ?_ (Or.inl fun x hx ↦ ⟨?_, ?_⟩)
  · rw [h₁eq, inv_div]
  · rw [h₂eq, inv_div]
  · have hd := hden₁ x hx
    simpa [inv_div] using inv_anti₀ (div_pos hb₁ hd) (h₁le x hx)
  · have hd := hden₂ x hx
    simpa [inv_div] using inv_anti₀ (div_pos hb₂ hd) (h₂le x hx)

/-- Uniqueness of supporting semi-ellipsoids at differentiable points of `ρ⁻¹` when `-1 < κ < 0`. -/
theorem unique_supporting_ellipsoid_of_differentiableAt {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ)
    (hκ₀ : κ < 0) {U : Set (UnitSphere n)} (hU : IsOpen U) {x₀ : UnitSphere n} (hx₀ : x₀ ∈ U)
    {ρ : UnitSphere n → ℝ} (hρ : ∀ x ∈ U, 0 < ρ x)
    (hf : DifferentiableAt ℝ (radialHomog (fun x ↦ (ρ x)⁻¹)) (x₀ : EuclideanSpace ℝ (Fin n)))
    {m₁ m₂ : UnitSphere n} {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hm₁ : κ ≤ ⟪(x₀ : EuclideanSpace ℝ (Fin n)), (m₁ : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (hm₂ : κ ≤ ⟪(x₀ : EuclideanSpace ℝ (Fin n)), (m₂ : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    (h₁eq : ρ x₀ = b₁ / (1 - κ * ⟪(m₁ : EuclideanSpace ℝ (Fin n)),
      (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ))
    (h₂eq : ρ x₀ = b₂ / (1 - κ * ⟪(m₂ : EuclideanSpace ℝ (Fin n)),
      (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ))
    (h₁ge : ∀ x ∈ U, ρ x ≤ b₁ / (1 - κ * ⟪(m₁ : EuclideanSpace ℝ (Fin n)),
      (x : EuclideanSpace ℝ (Fin n))⟫_ℝ))
    (h₂ge : ∀ x ∈ U, ρ x ≤ b₂ / (1 - κ * ⟪(m₂ : EuclideanSpace ℝ (Fin n)),
      (x : EuclideanSpace ℝ (Fin n))⟫_ℝ)) :
    m₁ = m₂ ∧ b₁ = b₂ := by
  refine unique_supporting_of_differentiableAt_radialHomog hκ₀ (by linarith) hU hx₀ hf
    hb₁ hb₂ hm₁ hm₂ ?_ ?_ (Or.inr fun x hx ↦ ⟨?_, ?_⟩)
  · rw [h₁eq, inv_div]
  · rw [h₂eq, inv_div]
  · simpa [inv_div] using inv_anti₀ (hρ x hx) (h₁ge x hx)
  · simpa [inv_div] using inv_anti₀ (hρ x hx) (h₂ge x hx)

end Papers.arxiv_2603_11092
