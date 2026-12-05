module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Dong, Prakirt Raj Jhunjhunwala, Yash
   Kanoria, "Right-Sizing Communication and Recommendation Set Size in AI-Assisted Search",
   arXiv:2605.23944 (v1), https://arxiv.org/abs/2605.23944v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_23944.FidelityKL
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Parallel-Orthogonal Preference Decomposition and Scalar Objective Representation

This module formalizes the parallel-orthogonal decomposition of preferences and recommendations
relative to the communicated message $\mathbf{m}$, conditional independence and equatorial
uniformity of uncommunicated components, and the scalar integral representation of expected menu
utility and net payoff in Dong, Jhunjhunwala, and Kanoria, *Right-Sizing Communication and
Recommendation Set Size in AI-Assisted Search* (`arXiv:2605.23944v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23944.OrthSubspace`, `Papers.arxiv_2605_23944.OrthSphere`,
  `Papers.arxiv_2605_23944.orthSphereToFeatureSphere`,
  `Papers.arxiv_2605_23944.sphereFromDecomp`, `Papers.arxiv_2605_23944.orthSphereComponent`,
  `Papers.arxiv_2605_23944.orthComponent`: equatorial sphere and preference decomposition.
* `Papers.arxiv_2605_23944.map_msgFidelity_orthSphereComponent_posteriorMeasure`,
  `Papers.arxiv_2605_23944.orthInner`, `Papers.arxiv_2605_23944.scalarDecompMeasure`,
  `Papers.arxiv_2605_23944.map_posterior_prod_menu_eq_scalarDecompMeasure`:
  conditional product law and mutual independence of $(W, (W_i)_{i < n}, (X_i)_{i < n})$.
* `Papers.arxiv_2605_23944.scalarItemUtility`, `Papers.arxiv_2605_23944.scalarMenuMaxUtility`,
  `Papers.arxiv_2605_23944.expectedMenuUtility_eq_integral_scalarDecompMeasure`,
  `Papers.arxiv_2605_23944.payoff_eq_integral_scalarDecompMeasure`: scalar objective reduction.

## Source correspondence

Section 2.1 (`sec:decomposition`), `eq:h_decomposition`, `eq:util_representation`,
Lemma 1(i)--(ii) (`lem:prelim_results`), and Appendix A.1 (`sec:proof_lem_prelims`).
-/

public section
noncomputable section
namespace Papers.arxiv_2605_23944

open MeasureTheory ProbabilityTheory InformationTheory Real Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Orthogonal subspace, equatorial sphere, and spherical reconstruction -/

/-- Hyperplane `(ℝ ∙ m)ᗮ` orthogonal to message `m : FeatureSphere d`. -/
abbrev OrthSubspace {d : ℕ} (m : FeatureSphere d) : Submodule ℝ (FeatureSpace d) :=
  (ℝ ∙ (m : FeatureSpace d))ᗮ

/-- Equatorial unit $(d-2)$-sphere inside `OrthSubspace m`. -/
abbrev OrthSphere {d : ℕ} (m : FeatureSphere d) : Type := Metric.sphere (0 : OrthSubspace m) 1

/-- The real dimension of `OrthSubspace m` is `d - 1`. -/
theorem finrank_orthSubspace {d : ℕ} (m : FeatureSphere d) :
    Module.finrank ℝ (OrthSubspace m) = d - 1 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (m : FeatureSpace d))
  rw [finrank_featureSpace, finrank_span_singleton (ne_zero_of_mem_sphere one_ne_zero m)] at hsum
  change 1 + Module.finrank ℝ (OrthSubspace m) = d at hsum; omega

private lemma nontrivial_orthSubspace {d : ℕ} (hd : 2 ≤ d) (m : FeatureSphere d) :
    Nontrivial (OrthSubspace m) := by
  refine Module.finrank_pos_iff (R := ℝ).mp ?_; rw [finrank_orthSubspace]; omega

/-- Isometric inclusion of the equatorial sphere `OrthSphere m` into `FeatureSphere d`. -/
def orthSphereToFeatureSphere {d : ℕ} (m : FeatureSphere d) (y : OrthSphere m) :
    FeatureSphere d :=
  ⟨((y : OrthSubspace m) : FeatureSpace d), by
    rw [mem_sphere_zero_iff_norm, Submodule.norm_coe]; exact norm_eq_of_mem_sphere y⟩

@[simp]
theorem coe_orthSphereToFeatureSphere {d : ℕ} (m : FeatureSphere d) (y : OrthSphere m) :
    (orthSphereToFeatureSphere m y : FeatureSpace d) =
      ((y : OrthSubspace m) : FeatureSpace d) := by rfl

/-- The image of `orthSphereToFeatureSphere m` is the equatorial sphere orthogonal to `m`. -/
theorem range_orthSphereToFeatureSphere {d : ℕ} (m : FeatureSphere d) :
    Set.range (orthSphereToFeatureSphere m) =
      {y : FeatureSphere d | ⟪(m : FeatureSpace d), (y : FeatureSpace d)⟫ = 0} := by
  ext z; refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.1.2,
    fun hz ↦ ⟨⟨⟨(z : FeatureSpace d), Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hz⟩,
      by rw [mem_sphere_zero_iff_norm]; exact norm_eq_of_mem_sphere z⟩, by ext1; rfl⟩⟩

/-- Reconstruction map $(v, \mathbf{y}) \mapsto v \mathbf{m} + \sqrt{1 - v^2}\,\mathbf{y}$ on
$[-1, 1] \times \mathcal{S}(\mathbf{m})$ (and $\mathbf{m}$ otherwise). -/
def sphereFromDecomp {d : ℕ} (m : FeatureSphere d) (v : ℝ) (y : OrthSphere m) : FeatureSphere d :=
  if hv : v ∈ Icc (-1 : ℝ) 1 then
    ⟨v • (m : FeatureSpace d) + sqrt (1 - v ^ 2) • ((y : OrthSubspace m) : FeatureSpace d), by
      rw [mem_sphere_zero_iff_norm, ← Real.sqrt_sq (norm_nonneg _)]
      have horth : ⟪v • (m : FeatureSpace d),
          Real.sqrt (1 - v ^ 2) • ((y : OrthSubspace m) : FeatureSpace d)⟫ = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.1.2, mul_zero, mul_zero]
      suffices h : ‖v • (m : FeatureSpace d) +
          Real.sqrt (1 - v ^ 2) • ((y : OrthSubspace m) : FeatureSpace d)‖ ^ 2 = 1 by
        rw [h, Real.sqrt_one]
      rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul,
        norm_eq_of_mem_sphere m, Submodule.norm_coe, norm_eq_of_mem_sphere y, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sq_sqrt (by nlinarith [hv.1, hv.2])]; ring⟩
  else m

/-- Ambient coordinates of `sphereFromDecomp m v y` when `v ∈ Set.Icc (-1) 1`. -/
theorem coe_sphereFromDecomp_of_mem {d : ℕ} (m : FeatureSphere d) {v : ℝ}
    (hv : v ∈ Set.Icc (-1 : ℝ) 1) (y : OrthSphere m) :
    (sphereFromDecomp m v y : FeatureSpace d) = v • (m : FeatureSpace d) +
      Real.sqrt (1 - v ^ 2) • ((y : OrthSubspace m) : FeatureSpace d) := by
  simp [sphereFromDecomp, hv]

/-- Joint measurability of `sphereFromDecomp m` in `(v, y) : ℝ × OrthSphere m`. -/
theorem measurable_sphereFromDecomp {d : ℕ} (m : FeatureSphere d) :
    Measurable (fun p : ℝ × OrthSphere m ↦ sphereFromDecomp m p.1 p.2) := by
  set g : ℝ × OrthSphere m → FeatureSpace d := fun p ↦ if p.1 ∈ Icc (-1 : ℝ) 1 then
    p.1 • (m : FeatureSpace d) +
      sqrt (1 - p.1 ^ 2) • ((p.2 : OrthSubspace m) : FeatureSpace d) else (m : FeatureSpace d)
  have hg : Measurable g :=
    Measurable.ite (measurableSet_Icc.preimage measurable_fst) (by fun_prop) measurable_const
  have heq : (fun p : ℝ × OrthSphere m ↦ (sphereFromDecomp m p.1 p.2 : FeatureSpace d)) = g := by
    funext p; by_cases hp : p.1 ∈ Set.Icc (-1 : ℝ) 1 <;>
      simp only [sphereFromDecomp, g, hp, ↓reduceDIte, ↓reduceIte]
  exact Measurable.subtype_mk (heq ▸ hg)

/-! ### Parallel-orthogonal decomposition of sphere vectors and utility -/

private def defaultOrthDir {d : ℕ} (hd : 2 ≤ d) (m : FeatureSphere d) : OrthSphere m :=
  have := nontrivial_orthSubspace hd m
  let h := exists_ne (0 : OrthSubspace m)
  ⟨NormedSpace.normalize h.choose,
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize h.choose_spec)⟩

/-- Normalized orthogonal component in `OrthSphere m` when `2 ≤ d`. -/
def orthSphereComponent {d : ℕ} (hd : 2 ≤ d) (m x : FeatureSphere d) : OrthSphere m :=
  TauCeti.sphereDirection (defaultOrthDir hd m)
    ((OrthSubspace m).orthogonalProjectionOnto (x : FeatureSpace d))

@[fun_prop]
private lemma measurable_orthSphereComponent {d : ℕ} (hd : 2 ≤ d) (m : FeatureSphere d) :
    Measurable (orthSphereComponent hd m) :=
  (TauCeti.measurable_sphereDirection _).comp (by fun_prop)

/-- Ambient orthogonal unit component perpendicular to `m` (and `0` when `d < 2`). -/
def orthComponent {d : ℕ} (m x : FeatureSphere d) : FeatureSpace d :=
  if hd : 2 ≤ d then ((orthSphereComponent hd m x : OrthSubspace m) : FeatureSpace d) else 0

/-- Ambient coercion formula for `orthComponent m x` when `2 ≤ d`. -/
theorem orthComponent_eq_coe_orthSphereComponent {d : ℕ} (hd : 2 ≤ d) (m x : FeatureSphere d) :
    orthComponent m x = ((orthSphereComponent hd m x : OrthSubspace m) : FeatureSpace d) := by
  simp [orthComponent, hd]

@[fun_prop]
private lemma measurable_orthComponent {d : ℕ} (m : FeatureSphere d) :
    Measurable (orthComponent m) := by
  by_cases hd : 2 ≤ d
  · rw [show orthComponent m = fun x ↦ ((orthSphereComponent hd m x : OrthSubspace m) :
        FeatureSpace d) from funext fun x ↦ orthComponent_eq_coe_orthSphereComponent hd m x]
    fun_prop
  · rw [show orthComponent m = fun _ ↦ (0 : FeatureSpace d) from
        funext fun x ↦ by simp [orthComponent, hd]]; exact measurable_const

private lemma coe_orthogonalProjectionOnto_orthSubspace {d : ℕ} (m : FeatureSphere d)
    (z : FeatureSpace d) :
    (((OrthSubspace m).orthogonalProjectionOnto z : OrthSubspace m) : FeatureSpace d) =
      z - ⟪(m : FeatureSpace d), z⟫ • (m : FeatureSpace d) := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere m)]
private lemma norm_orthogonalProjectionOnto_orthSubspace {d : ℕ} (m x : FeatureSphere d) :
    ‖(OrthSubspace m).orthogonalProjectionOnto (x : FeatureSpace d)‖ =
      Real.sqrt (1 - (msgFidelity m x) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]; congr 1
  rw [← Submodule.norm_coe, coe_orthogonalProjectionOnto_orthSubspace, norm_sub_sq_real,
    norm_eq_of_mem_sphere x, norm_smul, norm_eq_of_mem_sphere m, mul_one, real_inner_smul_right,
    real_inner_comm (m : FeatureSpace d) (x : FeatureSpace d), msgFidelity_eq_inner,
    Real.norm_eq_abs, sq_abs]; ring

/-- The orthogonal component `orthComponent m x` is orthogonal to `m`. -/
theorem inner_orthComponent_eq_zero {d : ℕ} (m x : FeatureSphere d) :
    ⟪(m : FeatureSpace d), orthComponent m x⟫ = 0 := by
  by_cases hd : 2 ≤ d
  · rw [orthComponent_eq_coe_orthSphereComponent hd]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (orthSphereComponent hd m x).1.2
  · simp [orthComponent, hd]

/-- For `2 ≤ d`, `orthComponent m x` has unit Euclidean norm. -/
theorem norm_orthComponent {d : ℕ} (hd : 2 ≤ d) (m x : FeatureSphere d) :
    ‖orthComponent m x‖ = 1 := by
  rw [orthComponent_eq_coe_orthSphereComponent hd, Submodule.norm_coe]
  exact norm_eq_of_mem_sphere (orthSphereComponent hd m x)

/-- Parallel-orthogonal decomposition of any sphere vector relative to message `m` for `2 ≤ d`. -/
theorem featureSphere_eq_msgFidelity_add_orthComponent {d : ℕ} (hd : 2 ≤ d)
    (m x : FeatureSphere d) :
    (x : FeatureSpace d) = msgFidelity m x • (m : FeatureSpace d) +
      Real.sqrt (1 - (msgFidelity m x) ^ 2) • orthComponent m x := by
  rw [orthComponent_eq_coe_orthSphereComponent hd, orthSphereComponent,
    ← norm_orthogonalProjectionOnto_orthSubspace m x, ← Submodule.coe_smul,
    TauCeti.norm_smul_sphereDirection, coe_orthogonalProjectionOnto_orthSubspace,
    msgFidelity_eq_inner]; abel

/-- Inner-product utility of a reconstructed sphere point `sphereFromDecomp m v y` against `h`. -/
theorem productUtility_sphereFromDecomp {d : ℕ} (hd : 2 ≤ d) (m h : FeatureSphere d) {v : ℝ}
    (hv : v ∈ Set.Icc (-1 : ℝ) 1) (y : OrthSphere m) :
    productUtility h (sphereFromDecomp m v y) = msgFidelity m h * v +
      Real.sqrt (1 - (msgFidelity m h) ^ 2) * Real.sqrt (1 - v ^ 2) *
        ⟪(orthSphereComponent hd m h : OrthSubspace m), (y : OrthSubspace m)⟫ := by
  rw [productUtility_apply, featureSphere_eq_msgFidelity_add_orthComponent hd m h,
    coe_sphereFromDecomp_of_mem m hv y, orthComponent_eq_coe_orthSphereComponent hd m h]
  have hm : ⟪(m : FeatureSpace d), (m : FeatureSpace d)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere m, one_pow]
  have hmh :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (orthSphereComponent hd m h).1.2
  have hmy := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.1.2
  have hhm : ⟪((orthSphereComponent hd m h : OrthSubspace m) : FeatureSpace d),
      (m : FeatureSpace d)⟫ = 0 := by rw [real_inner_comm, hmh]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hm, hmy, hhm, Submodule.coe_inner]; ring

/-- Decomposed product utility representation relative to message `m` for `2 ≤ d`. -/
theorem productUtility_eq_msgFidelity_add_orthComponent {d : ℕ} (hd : 2 ≤ d)
    (m h θ : FeatureSphere d) :
    productUtility h θ = msgFidelity m h * msgFidelity m θ +
      Real.sqrt (1 - (msgFidelity m h) ^ 2) * Real.sqrt (1 - (msgFidelity m θ) ^ 2) *
        ⟪orthComponent m h, orthComponent m θ⟫ := by
  have hθ : θ = sphereFromDecomp m (msgFidelity m θ) (orthSphereComponent hd m θ) := by
    ext1; rw [coe_sphereFromDecomp_of_mem m (abs_le.mp (abs_msgFidelity_le_one m θ)),
      ← orthComponent_eq_coe_orthSphereComponent hd m θ,
      ← featureSphere_eq_msgFidelity_add_orthComponent hd m θ]
  conv_lhs => rw [hθ]
  rw [productUtility_sphereFromDecomp hd m h (abs_le.mp (abs_msgFidelity_le_one m θ)),
    (OrthSubspace m).coe_inner, ← orthComponent_eq_coe_orthSphereComponent hd m h,
    ← orthComponent_eq_coe_orthSphereComponent hd m θ]

/-! ### Joint law and independence of message fidelity and equatorial component -/

private lemma sphereDirection_smul_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : Metric.sphere (0 : F) 1) {σ : ℝ} (hσ : 0 < σ) (x : F) :
    TauCeti.sphereDirection e (σ • x) = TauCeti.sphereDirection e x := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rw [show σ • x = (σ * ‖x‖) • (TauCeti.sphereDirection e x : F) by
    rw [← smul_smul, TauCeti.norm_smul_sphereDirection],
    TauCeti.sphereDirection_smul_of_pos e (mul_pos hσ (norm_pos_iff.mpr hx))]
private lemma map_prodAssoc_symm {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μa : Measure α) (μb : Measure β) (μc : Measure γ)
    [SFinite μa] [SFinite μb] [SFinite μc] :
    (μa.prod (μb.prod μc)).map MeasurableEquiv.prodAssoc.symm = (μa.prod μb).prod μc := by
  rw [← Measure.prodAssoc_prod, Measure.map_map (by fun_prop) (by fun_prop)]; simp
private lemma map_msgFidelity_orthSphereComponent_priorMeasure {d : ℕ} (hd : 2 ≤ d)
    (m : FeatureSphere d) :
    (priorMeasure d).map (fun x ↦ (msgFidelity m x, orthSphereComponent hd m x)) =
      ((priorMeasure d).map (msgFidelity m)).prod
        (TauCeti.Probability.uniformSphereMeasure (OrthSubspace m)) := by
  let e := defaultOrthDir hd m; let V : Submodule ℝ (FeatureSpace d) := ℝ ∙ (m : FeatureSpace d)
  let K : Bool → Submodule ℝ (FeatureSpace d) := fun b ↦ if b then V else OrthSubspace m
  have hK : Pairwise fun i j ↦ K i ⟂ K j := fun i j hij ↦ by
    cases i <;> cases j <;> first | exact absurd rfl hij | exact V.isOrtho_orthogonal_right.symm |
      exact V.isOrtho_orthogonal_right
  have hindep : IndepFun V.orthogonalProjectionOnto (OrthSubspace m).orthogonalProjectionOnto
      (stdGaussian (FeatureSpace d)) := by
    simpa [K] using (TauCeti.Probability.iIndepFun_orthogonalProjectionOnto_stdGaussian K
      hK).indepFun (by decide : true ≠ false)
  have hpair : (stdGaussian (FeatureSpace d)).map
      (fun z ↦ (V.orthogonalProjectionOnto z, (OrthSubspace m).orthogonalProjectionOnto z)) =
      (stdGaussian V).prod (stdGaussian (OrthSubspace m)) :=
    (hindep.hasLaw_prod ⟨by fun_prop, V.map_orthogonalProjectionOnto_stdGaussian⟩
      ⟨by fun_prop, (OrthSubspace m).map_orthogonalProjectionOnto_stdGaussian⟩).map_eq
  let μY := TauCeti.Probability.uniformSphereMeasure (OrthSubspace m)
  let μR := TauCeti.Probability.chiMeasure (Module.finrank ℝ (OrthSubspace m)) 1
  have := nontrivial_orthSubspace hd m
  have : IsProbabilityMeasure μR := TauCeti.Probability.isProbabilityMeasure_chiMeasure
    (Nat.cast_nonneg (Module.finrank ℝ (OrthSubspace m))) one_pos
  set ψ : V × ℝ → ℝ := fun q ↦ if q = (0, 0) then 1
    else (Real.sqrt (‖q.1‖ ^ 2 + q.2 ^ 2))⁻¹ * ⟪(m : FeatureSpace d), (q.1 : FeatureSpace d)⟫
  have hψ : Measurable ψ :=
    Measurable.ite (measurableSet_singleton (0, 0)) measurable_const (by fun_prop)
  have hswap : (stdGaussian (OrthSubspace m)).map (fun y ↦ (‖y‖, TauCeti.sphereDirection e y)) =
      μR.prod μY := by
    have h := congrArg (Measure.map Prod.swap)
      (TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e)
    rwa [Measure.map_map measurable_swap ((TauCeti.measurable_sphereDirection e).prodMk
      measurable_norm), Measure.prod_swap] at h
  have hstep1 : ((stdGaussian V).prod (stdGaussian (OrthSubspace m))).map
      (fun p : V × OrthSubspace m ↦ (ψ (p.1, ‖p.2‖), TauCeti.sphereDirection e p.2)) =
      (((stdGaussian V).prod μR).map ψ).prod μY := by
    have hcomp : (fun p : V × OrthSubspace m ↦ (ψ (p.1, ‖p.2‖), TauCeti.sphereDirection e p.2)) =
        Prod.map ψ id ∘ ⇑MeasurableEquiv.prodAssoc.symm ∘
          Prod.map id (fun y ↦ (‖y‖, TauCeti.sphereDirection e y)) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map _ _ measurable_id
        (measurable_norm.prodMk (TauCeti.measurable_sphereDirection e)),
      Measure.map_id, hswap, map_prodAssoc_symm,
      ← Measure.map_prod_map _ _ hψ measurable_id, Measure.map_id]
  have hpt : (fun x ↦ (msgFidelity m x, orthSphereComponent hd m x)) ∘ TauCeti.sphereDirection m =
      (fun p : V × OrthSubspace m ↦ (ψ (p.1, ‖p.2‖), TauCeti.sphereDirection e p.2)) ∘
        fun z ↦ (V.orthogonalProjectionOnto z, (OrthSubspace m).orthogonalProjectionOnto z) := by
    funext z; dsimp only [Function.comp_apply]
    set z₁ := V.orthogonalProjectionOnto z; set z₂ := (OrthSubspace m).orthogonalProjectionOnto z
    have hz_sum : (z₁ : FeatureSpace d) + (z₂ : FeatureSpace d) = z := by
      simp [z₁, z₂, V, OrthSubspace, Submodule.coe_orthogonalProjectionOnto_apply]
    rcases eq_or_ne z 0 with rfl | hz
    · exact Prod.ext (by simp [z₁, z₂, ψ, msgFidelity_eq_inner, norm_eq_of_mem_sphere m])
        (by simp [orthSphereComponent, z₂, e,
          Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero])
    · have hq0 : (z₁, ‖z₂‖) ≠ (0, 0) := fun h ↦ hz (by
        rw [← hz_sum]; simp [(Prod.mk.inj h).1, norm_eq_zero.mp (Prod.mk.inj h).2])
      have hnorm_sq : ‖z‖ ^ 2 = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 := by
        rw [← hz_sum, norm_add_sq_real, V.isOrtho_orthogonal_right.inner_eq z₁.2 z₂.2, mul_zero,
          add_zero, Submodule.norm_coe, Submodule.norm_coe]
      have hdir : (TauCeti.sphereDirection m z : FeatureSpace d) = ‖z‖⁻¹ • z := by
        rw [TauCeti.coe_sphereDirection_of_ne_zero m hz, NormedSpace.normalize]
      refine Prod.ext ?_ (by dsimp only; rw [orthSphereComponent, hdir, map_smul,
        sphereDirection_smul_pos e (inv_pos.mpr (norm_pos_iff.mpr hz))])
      dsimp only [ψ]
      rw [msgFidelity_eq_inner, hdir, real_inner_smul_right, ← Real.sqrt_sq (norm_nonneg z),
        hnorm_sq, ← hz_sum, inner_add_right,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp z₂.2, add_zero, ite_eq_right hq0]
  have hjoint : (priorMeasure d).map (fun x ↦ (msgFidelity m x, orthSphereComponent hd m x)) =
      (((stdGaussian V).prod μR).map ψ).prod μY := by
    rw [priorMeasure_def, ← TauCeti.Probability.stdGaussian_map_sphereDirection m,
      Measure.map_map ((measurable_msgFidelity m).prodMk (measurable_orthSphereComponent hd m))
        (TauCeti.measurable_sphereDirection m),
      hpt, ← Measure.map_map (by fun_prop) (by fun_prop), hpair, hstep1]
  have hfst : (priorMeasure d).map (msgFidelity m) = ((stdGaussian V).prod μR).map ψ := by
    have h := congrArg (Measure.map Prod.fst) hjoint
    rwa [Measure.map_map measurable_fst ((measurable_msgFidelity m).prodMk
      (measurable_orthSphereComponent hd m)), Measure.map_fst_prod, measure_univ, one_smul] at h
  rw [hjoint, ← hfst]

private lemma tilted_fst_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : α → ℝ} (hg : Measurable g) (hg_int : Integrable (fun a ↦ Real.exp (g a)) μ) :
    (μ.prod ν).tilted (fun p ↦ g p.1) = (μ.tilted g).prod ν := by
  have hZ : (∫ p : α × β, Real.exp (g p.1) ∂μ.prod ν) = ∫ a, Real.exp (g a) ∂μ := by
    rw [integral_prod _ (hg_int.comp_fst ν)]; simp
  rw [Measure.tilted, Measure.tilted, hZ, prod_withDensity_left (by fun_prop)]

/-- Joint law of `(msgFidelity m, orthSphereComponent hd m)` under `posteriorMeasure m κ`. -/
theorem map_msgFidelity_orthSphereComponent_posteriorMeasure {d : ℕ} (hd : 2 ≤ d)
    (m : FeatureSphere d) {κ : ℝ} (hκ : 0 ≤ κ) :
    (posteriorMeasure m κ).map (fun x ↦ (msgFidelity m x, orthSphereComponent hd m x)) =
      (fidelityMeasure d κ).prod (TauCeti.Probability.uniformSphereMeasure (OrthSubspace m)) := by
  have := isProbabilityMeasure_priorMeasure (by omega : 1 ≤ d)
  have := nontrivial_orthSubspace hd m
  let Φ := fun x : FeatureSphere d ↦ (msgFidelity m x, orthSphereComponent hd m x)
  have hΦ : Measurable Φ :=
    (measurable_msgFidelity m).prodMk (measurable_orthSphereComponent hd m)
  have hpost0 : posteriorMeasure m κ = (priorMeasure d).tilted (fun x ↦ κ * msgFidelity m x) := by
    rw [posteriorMeasure_def, TauCeti.Probability.vonMisesFisherMeasure_of_nonneg m hκ,
      TauCeti.Probability.vonMisesFisherNaturalMeasure_def, priorMeasure_def]
    congr 1; ext x; simp [msgFidelity_eq_inner, real_inner_smul_left]
  have hexp_int : Integrable (fun w : ℝ ↦ Real.exp (κ * w))
      ((priorMeasure d).map (msgFidelity m)) := by
    rw [integrable_map_measure (by fun_prop) (measurable_msgFidelity m).aemeasurable]
    simp_rw [Function.comp_def, msgFidelity_eq_inner, ← real_inner_smul_left, priorMeasure_def]
    exact TauCeti.Probability.integrable_exp_inner_uniformSphereMeasure _
  have : IsProbabilityMeasure ((priorMeasure d).map (msgFidelity m)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_msgFidelity m).aemeasurable).mpr
      inferInstance
  have hpost : posteriorMeasure m κ =
      (priorMeasure d).tilted ((fun p : ℝ × OrthSphere m ↦ κ * p.1) ∘ Φ) := hpost0
  rw [hpost, Measure.map_tilted _ hΦ (by fun_prop),
    map_msgFidelity_orthSphereComponent_priorMeasure hd m,
    tilted_fst_prod _ _ (by fun_prop) hexp_int]; congr 1
  rw [← Measure.map_tilted _ (measurable_msgFidelity m) (by fun_prop)]
  change ((priorMeasure d).tilted (fun x ↦ κ * msgFidelity m x)).map (msgFidelity m) = _
  rw [← hpost0, map_msgFidelity_posteriorMeasure hd m κ]

/-- Under `posteriorMeasure m κ` (`2 ≤ d`, `0 ≤ κ`), `orthSphereComponent hd m` is uniform. -/
theorem map_orthSphereComponent_posteriorMeasure {d : ℕ} (hd : 2 ≤ d) (m : FeatureSphere d)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    (posteriorMeasure m κ).map (orthSphereComponent hd m) =
      TauCeti.Probability.uniformSphereMeasure (OrthSubspace m) := by
  have := isProbabilityMeasure_fidelityMeasure hd hκ
  have h := congrArg (Measure.map Prod.snd)
    (map_msgFidelity_orthSphereComponent_posteriorMeasure hd m hκ)
  rwa [Measure.map_map measurable_snd
    ((measurable_msgFidelity m).prodMk (measurable_orthSphereComponent hd m)),
    Measure.map_snd_prod, measure_univ, one_smul] at h

/-- Posterior independence of `msgFidelity m` and `orthSphereComponent hd m`. -/
theorem indepFun_msgFidelity_orthSphereComponent {d : ℕ} (hd : 2 ≤ d) (m : FeatureSphere d)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ProbabilityTheory.IndepFun (msgFidelity m) (orthSphereComponent hd m)
      (posteriorMeasure m κ) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_msgFidelity m).aemeasurable
    (measurable_orthSphereComponent hd m).aemeasurable,
    map_msgFidelity_orthSphereComponent_posteriorMeasure hd m hκ,
    map_msgFidelity_posteriorMeasure hd m κ, map_orthSphereComponent_posteriorMeasure hd m hκ]

/-- Posterior independence of `msgFidelity m` and `orthComponent m`. -/
theorem indepFun_msgFidelity_orthComponent {d : ℕ} (hd : 2 ≤ d) (m : FeatureSphere d)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ProbabilityTheory.IndepFun (msgFidelity m) (orthComponent m) (posteriorMeasure m κ) := by
  rw [show orthComponent m = (fun y : OrthSphere m ↦ ((y : OrthSubspace m) : FeatureSpace d)) ∘
      orthSphereComponent hd m from
    funext fun x ↦ orthComponent_eq_coe_orthSphereComponent hd m x]
  exact (indepFun_msgFidelity_orthSphereComponent hd m hκ).comp measurable_id (by fun_prop)

/-! ### Mutual independence and law of orthogonal inner products -/

/-- Orthogonal inner product $X_i = \langle \mathbf{Y}, \mathbf{Y}_i \rangle$ between the user's
and the $i$-th recommendation's uncommunicated preference components. -/
def orthInner {d n : ℕ} (m : FeatureSphere d) (i : Fin n)
    (p : FeatureSphere d × (Fin n → FeatureSphere d)) : ℝ :=
  ⟪orthComponent m p.1, orthComponent m (p.2 i)⟫

theorem orthInner_def {d n : ℕ} (m : FeatureSphere d) (i : Fin n)
    (p : FeatureSphere d × (Fin n → FeatureSphere d)) :
    orthInner m i p = ⟪orthComponent m p.1, orthComponent m (p.2 i)⟫ := by rfl

@[fun_prop]
private lemma measurable_orthInner {d n : ℕ} (m : FeatureSphere d) (i : Fin n) :
    Measurable (orthInner m i) :=
  continuous_inner.measurable.comp (((measurable_orthComponent m).comp measurable_fst).prodMk
    ((measurable_orthComponent m).comp ((measurable_pi_apply i).comp measurable_snd)))

private lemma map_unzip_pi_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.pi (fun _ : Fin n ↦ μ.prod ν)).map
        (fun f : Fin n → α × β ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) =
      (Measure.pi (fun _ : Fin n ↦ μ)).prod (Measure.pi (fun _ : Fin n ↦ ν)) := by
  let U := fun f : Fin n → α × β ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
  have hU : Measurable U := by fun_prop
  symm; refine Measure.prod_eq_generateFrom _root_.generateFrom_pi _root_.generateFrom_pi
    isPiSystem_pi isPiSystem_pi
    (Measure.FiniteSpanningSetsIn.pi fun _ ↦ μ.toFiniteSpanningSetsIn)
    (Measure.FiniteSpanningSetsIn.pi fun _ ↦ ν.toFiniteSpanningSetsIn) ?_
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rw [Measure.map_apply hU ((MeasurableSet.univ_pi fun i ↦ hs i trivial).prod
    (MeasurableSet.univ_pi fun i ↦ ht i trivial)),
    show U ⁻¹' ((Set.univ.pi s) ×ˢ (Set.univ.pi t)) = Set.univ.pi (fun i ↦ s i ×ˢ t i) by
      ext f; simp [U, forall_and],
    Measure.pi_pi, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Measure.prod_prod _ _
private lemma map_prodProdProdComm {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μa : Measure α) (μb : Measure β) (μc : Measure γ)
    (μd : Measure δ) [SFinite μb] [SFinite μc] [SFinite μd] :
    ((μa.prod μb).prod (μc.prod μd)).map (fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) =
      (μa.prod μc).prod (μb.prod μd) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  let g : (α × β) × γ × δ → ℝ≥0∞ := fun q ↦ f ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hg : Measurable g := hf.comp (by fun_prop)
  rw [lintegral_map hf (by fun_prop), lintegral_prod g hg.aemeasurable,
    lintegral_prod f hf.aemeasurable,
    lintegral_prod (fun x : α × β ↦ ∫⁻ y, g (x, y) ∂μc.prod μd)
      hg.lintegral_prod_right'.aemeasurable,
    lintegral_prod (fun x : α × γ ↦ ∫⁻ y, f (x, y) ∂μb.prod μd)
      hf.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  have h1 : ∀ b : β, (∫⁻ y, g ((a, b), y) ∂μc.prod μd) =
      ∫⁻ c, ∫⁻ d, f ((a, c), (b, d)) ∂μd ∂μc := fun b ↦
    lintegral_prod _ (hg.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have h2 : ∀ c : γ, (∫⁻ y, f ((a, c), y) ∂μb.prod μd) =
      ∫⁻ b, ∫⁻ d, f ((a, c), (b, d)) ∂μd ∂μb := fun c ↦
    lintegral_prod _ (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable
  let hbc : (β × γ) × δ → ℝ≥0∞ := fun q ↦ f ((a, q.1.2), (q.1.1, q.2))
  have hhbc : Measurable hbc := hf.comp (by fun_prop)
  simp_rw [h1, h2]; exact lintegral_lintegral_swap hhbc.lintegral_prod_right'.aemeasurable

/-- Under uniform equatorial sampling of `(y, ys)` in dimension `3 ≤ d`, the inner products
`i ↦ ⟪y, ys i⟫` are i.i.d. with law `fidelityMeasure (d - 1) 0`. -/
theorem map_inner_equatorial_prod_pi {d n : ℕ} (hd : 3 ≤ d) (m : FeatureSphere d) :
    ((TauCeti.Probability.uniformSphereMeasure (OrthSubspace m)).prod
        (Measure.pi (fun _ : Fin n ↦
          TauCeti.Probability.uniformSphereMeasure (OrthSubspace m)))).map
        (fun q : OrthSphere m × (Fin n → OrthSphere m) ↦
          fun i : Fin n ↦ ⟪(q.1 : OrthSubspace m), (q.2 i : OrthSubspace m)⟫) =
      Measure.pi (fun _ : Fin n ↦ fidelityMeasure (d - 1) 0) := by
  let μY := TauCeti.Probability.uniformSphereMeasure (OrthSubspace m)
  have := nontrivial_orthSubspace (by omega : 2 ≤ d) m
  have : IsProbabilityMeasure μY := inferInstance
  have hd_orth : 2 ≤ Module.finrank ℝ (OrthSubspace m) := by rw [finrank_orthSubspace]; omega
  let Ψ : OrthSphere m × (Fin n → OrthSphere m) → (Fin n → ℝ) :=
    fun q i ↦ ⟪(q.1 : OrthSubspace m), (q.2 i : OrthSubspace m)⟫
  have hΨ : Measurable Ψ := measurable_pi_iff.mpr fun i ↦ continuous_inner.measurable.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd)))
  have hcond : ∀ y : OrthSphere m, (Measure.pi (fun _ : Fin n ↦ μY)).map
      (fun ys i ↦ ⟪(y : OrthSubspace m), (ys i : OrthSubspace m)⟫) =
      Measure.pi (fun _ : Fin n ↦ fidelityMeasure (d - 1) 0) := fun y ↦ by
    let fy : OrthSphere m → ℝ := fun z ↦ ⟪(y : OrthSubspace m), (z : OrthSubspace m)⟫
    change (Measure.pi fun _ : Fin n ↦ μY).map (fun ys i ↦ fy (ys i)) = _
    rw [Measure.pi_map_pi (fun _ : Fin n ↦ by fun_prop)]; congr 1; ext i : 1
    rw [show μY = TauCeti.Probability.vonMisesFisherMeasure y 0 by
      rw [TauCeti.Probability.vonMisesFisherMeasure_of_nonneg y le_rfl, zero_smul,
        TauCeti.Probability.vonMisesFisherNaturalMeasure_zero],
      TauCeti.Probability.map_inner_vonMisesFisherMeasure_eq_withDensity hd_orth y 0,
      finrank_orthSubspace, fidelityMeasure_def]; congr 1; ext w
    rw [fidelityPDF_def, TauCeti.Probability.vonMisesFisherProjectionPDF_eq_ofReal]
  ext s hs; rw [Measure.map_apply hΨ hs, Measure.prod_apply (hΨ hs)]
  have hconst : (fun y : OrthSphere m ↦
      Measure.pi (fun _ : Fin n ↦ μY) (Prod.mk y ⁻¹' (Ψ ⁻¹' s))) =
      fun _ ↦ Measure.pi (fun _ : Fin n ↦ fidelityMeasure (d - 1) 0) s := by
    funext y
    let gy : (Fin n → OrthSphere m) → (Fin n → ℝ) :=
      fun ys i ↦ ⟪(y : OrthSubspace m), (ys i : OrthSubspace m)⟫
    have hgy : Measurable gy := measurable_pi_iff.mpr fun i ↦ continuous_inner.measurable.comp
      (measurable_const.prodMk (measurable_subtype_coe.comp (measurable_pi_apply i)))
    change Measure.pi (fun _ : Fin n ↦ μY) (gy ⁻¹' s) = _
    rw [← Measure.map_apply hgy hs, hcond y]
  rw [hconst, lintegral_const, measure_univ, mul_one]

/-- Scalar product law of `(W, (W_i)_{i < n}, (X_i)_{i < n})` on
`ℝ × (Fin n → ℝ) × (Fin n → ℝ)` with independent marginals $p_{\kappa, d}$ and $p_{0, d-1}$. -/
def scalarDecompMeasure (d : ℕ) (κ : ℝ) (n : ℕ) : Measure (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) :=
  (fidelityMeasure d κ).prod ((Measure.pi (fun _ : Fin n ↦ fidelityMeasure d κ)).prod
    (Measure.pi (fun _ : Fin n ↦ fidelityMeasure (d - 1) 0)))

theorem scalarDecompMeasure_def (d : ℕ) (κ : ℝ) (n : ℕ) :
    scalarDecompMeasure d κ n = (fidelityMeasure d κ).prod
      ((Measure.pi (fun _ : Fin n ↦ fidelityMeasure d κ)).prod
        (Measure.pi (fun _ : Fin n ↦ fidelityMeasure (d - 1) 0))) := by rfl

/-- For `3 ≤ d` and `0 ≤ κ`, `scalarDecompMeasure d κ n` is a probability measure. -/
theorem isProbabilityMeasure_scalarDecompMeasure {d : ℕ} (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ)
    (n : ℕ) : IsProbabilityMeasure (scalarDecompMeasure d κ n) := by
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) hκ
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  rw [scalarDecompMeasure_def]; infer_instance

private lemma measurable_scalarDecompTuple {d n : ℕ} (m : FeatureSphere d) :
    Measurable (fun p : FeatureSphere d × (Fin n → FeatureSphere d) ↦
      (msgFidelity m p.1, (fun i ↦ msgFidelity m (p.2 i), fun i ↦ orthInner m i p))) :=
  ((measurable_msgFidelity m).comp measurable_fst).prodMk
    ((measurable_pi_iff.mpr fun i ↦
      (measurable_msgFidelity m).comp ((measurable_pi_apply i).comp measurable_snd)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_orthInner m i))

/-- Joint posterior-menu law of `(W, (W_i)_i, (X_i)_i)` equals `scalarDecompMeasure d κ n`. -/
theorem map_posterior_prod_menu_eq_scalarDecompMeasure {d n : ℕ} (hd : 3 ≤ d)
    (m : FeatureSphere d) {κ : ℝ} (hκ : 0 ≤ κ) :
    ((posteriorMeasure m κ).prod (menuMeasure m κ n)).map
        (fun p ↦ (msgFidelity m p.1,
          (fun i ↦ msgFidelity m (p.2 i), fun i ↦ orthInner m i p))) =
      scalarDecompMeasure d κ n := by
  have hd2 : 2 ≤ d := by omega
  have := nontrivial_orthSubspace hd2 m
  let μW := fidelityMeasure d κ
  let μY := TauCeti.Probability.uniformSphereMeasure (OrthSubspace m)
  have : IsProbabilityMeasure μY := inferInstance
  have := isProbabilityMeasure_posteriorMeasure m hκ
  have := isProbabilityMeasure_menuMeasure m hκ n
  have := isProbabilityMeasure_fidelityMeasure hd2 hκ
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  let φ := fun x : FeatureSphere d ↦ (msgFidelity m x, orthSphereComponent hd2 m x)
  have hφ : Measurable φ :=
    (measurable_msgFidelity m).prodMk (measurable_orthSphereComponent hd2 m)
  let U := fun f : Fin n → ℝ × OrthSphere m ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
  have hU : Measurable U := by fun_prop
  let R : (ℝ × OrthSphere m) × ((Fin n → ℝ) × (Fin n → OrthSphere m)) →
      (ℝ × (Fin n → ℝ)) × (OrthSphere m × (Fin n → OrthSphere m)) :=
    fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hR : Measurable R := by fun_prop
  let Ψ : OrthSphere m × (Fin n → OrthSphere m) → (Fin n → ℝ) :=
    fun q i ↦ ⟪(q.1 : OrthSubspace m), (q.2 i : OrthSubspace m)⟫
  have hΨ : Measurable Ψ := measurable_pi_iff.mpr fun i ↦ continuous_inner.measurable.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd)))
  have hφ_pi : Measurable (fun (θs : Fin n → FeatureSphere d) i ↦ φ (θs i)) :=
    measurable_pi_iff.mpr fun i ↦ hφ.comp (measurable_pi_apply i)
  have hmenu_map : (menuMeasure m κ n).map (U ∘ fun θs i ↦ φ (θs i)) =
      (Measure.pi (fun _ : Fin n ↦ μW)).prod (Measure.pi (fun _ : Fin n ↦ μY)) := by
    rw [menuMeasure_def, ← Measure.map_map hU hφ_pi, Measure.pi_map_pi (fun _ ↦ hφ.aemeasurable)]
    dsimp only [φ]; simp_rw [map_msgFidelity_orthSphereComponent_posteriorMeasure hd2 m hκ]
    exact map_unzip_pi_prod μW μY n
  have hcomp : (fun p : FeatureSphere d × (Fin n → FeatureSphere d) ↦
      (msgFidelity m p.1, (fun i ↦ msgFidelity m (p.2 i), fun i ↦ orthInner m i p))) =
      ⇑MeasurableEquiv.prodAssoc ∘ Prod.map id Ψ ∘ R ∘ Prod.map φ (U ∘ fun θs i ↦ φ (θs i)) := by
    funext ⟨h, θs⟩; refine Prod.ext rfl (Prod.ext rfl (funext fun i ↦ ?_))
    simp only [Function.comp_apply, Prod.map_apply, id_eq, R, U, φ, Ψ, orthInner_def,
      orthComponent_eq_coe_orthSphereComponent hd2, Submodule.coe_inner]; rfl
  rw [hcomp, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
      ((measurable_id.prodMap hΨ).comp (hR.comp (hφ.prodMap (hU.comp hφ_pi)))),
    ← Measure.map_map (measurable_id.prodMap hΨ) (hR.comp (hφ.prodMap (hU.comp hφ_pi))),
    ← Measure.map_map hR (hφ.prodMap (hU.comp hφ_pi)),
    ← Measure.map_prod_map _ _ hφ (hU.comp hφ_pi),
    map_msgFidelity_orthSphereComponent_posteriorMeasure hd2 m hκ, hmenu_map,
    map_prodProdProdComm μW μY (Measure.pi fun _ ↦ μW) (Measure.pi fun _ ↦ μY),
    ← Measure.map_prod_map _ _ measurable_id hΨ, Measure.map_id,
    map_inner_equatorial_prod_pi hd m, Measure.prodAssoc_prod, scalarDecompMeasure_def]

private lemma map_orthInner_pi {d n : ℕ} (hd : 3 ≤ d) (m : FeatureSphere d) {κ : ℝ} (hκ : 0 ≤ κ) :
    ((posteriorMeasure m κ).prod (menuMeasure m κ n)).map (fun p i ↦ orthInner m i p) =
      Measure.pi (fun _ : Fin n ↦ fidelityMeasure (d - 1) 0) := by
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) hκ
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  have h := congrArg (Measure.map (Prod.snd ∘ Prod.snd :
      ℝ × (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)))
    (map_posterior_prod_menu_eq_scalarDecompMeasure (n := n) hd m hκ)
  rwa [Measure.map_map (measurable_snd.comp measurable_snd) (measurable_scalarDecompTuple m),
    scalarDecompMeasure_def, ← Measure.map_map measurable_snd measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ,
    one_smul] at h

/-- Conditional on `m` (`3 ≤ d`, `0 ≤ κ`), `(W, (W_i)_i)` and `(X_i)_i` are independent. -/
theorem indepFun_msgFidelity_orthInner_posterior_prod_menu {d n : ℕ} (hd : 3 ≤ d)
    (m : FeatureSphere d) {κ : ℝ} (hκ : 0 ≤ κ) :
    ProbabilityTheory.IndepFun
      (fun p : FeatureSphere d × (Fin n → FeatureSphere d) ↦
        (msgFidelity m p.1, fun i ↦ msgFidelity m (p.2 i)))
      (fun p i ↦ orthInner m i p) ((posteriorMeasure m κ).prod (menuMeasure m κ n)) := by
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) hκ
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  have hm1 : Measurable (fun p : FeatureSphere d × (Fin n → FeatureSphere d) ↦
      (msgFidelity m p.1, fun i ↦ msgFidelity m (p.2 i))) :=
    ((measurable_msgFidelity m).comp measurable_fst).prodMk (measurable_pi_iff.mpr fun i ↦
      (measurable_msgFidelity m).comp ((measurable_pi_apply i).comp measurable_snd))
  have hm2 : Measurable (fun (p : FeatureSphere d × (Fin n → FeatureSphere d)) i ↦
      orthInner m i p) := measurable_pi_iff.mpr fun i ↦ measurable_orthInner m i
  let eAssoc := MeasurableEquiv.prodAssoc (α := ℝ) (β := Fin n → ℝ) (γ := Fin n → ℝ)
  have hjoint : ((posteriorMeasure m κ).prod (menuMeasure m κ n)).map
      (fun p ↦ ((msgFidelity m p.1, fun i ↦ msgFidelity m (p.2 i)), fun i ↦ orthInner m i p)) =
      ((fidelityMeasure d κ).prod (Measure.pi (fun _ : Fin n ↦ fidelityMeasure d κ))).prod
        (Measure.pi (fun _ : Fin n ↦ fidelityMeasure (d - 1) 0)) := by
    have h := congrArg (Measure.map eAssoc.symm)
      (map_posterior_prod_menu_eq_scalarDecompMeasure (n := n) hd m hκ)
    rwa [Measure.map_map eAssoc.symm.measurable (measurable_scalarDecompTuple m),
      scalarDecompMeasure_def, map_prodAssoc_symm] at h
  have hfst : ((posteriorMeasure m κ).prod (menuMeasure m κ n)).map
      (fun p ↦ (msgFidelity m p.1, fun i ↦ msgFidelity m (p.2 i))) =
      (fidelityMeasure d κ).prod (Measure.pi (fun _ : Fin n ↦ fidelityMeasure d κ)) := by
    have h := congrArg (Measure.map Prod.fst) hjoint
    rwa [Measure.map_map measurable_fst (hm1.prodMk hm2), Measure.map_fst_prod, measure_univ,
      one_smul] at h
  rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable, hjoint, hfst,
    map_orthInner_pi hd m hκ]

/-- Conditional on `m` (`3 ≤ d`, `0 ≤ κ`), `orthInner m i` has law `fidelityMeasure (d - 1) 0`. -/
theorem map_orthInner_posterior_prod_menu {d n : ℕ} (hd : 3 ≤ d) (m : FeatureSphere d) {κ : ℝ}
    (hκ : 0 ≤ κ) (i : Fin n) :
    ((posteriorMeasure m κ).prod (menuMeasure m κ n)).map (orthInner m i) =
      fidelityMeasure (d - 1) 0 := by
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  have h := congrArg (Measure.map (fun f : Fin n → ℝ ↦ f i)) (map_orthInner_pi hd m hκ)
  rwa [Measure.map_map (measurable_pi_apply i)
    (measurable_pi_iff.mpr fun j ↦ measurable_orthInner m j),
    (measurePreserving_eval (fun _ : Fin n ↦ fidelityMeasure (d - 1) 0) i).map_eq] at h

/-- Conditional on `m` (`3 ≤ d`, `0 ≤ κ`), `{orthInner m i | i}` are mutually independent. -/
theorem iIndepFun_orthInner_posterior_prod_menu {d n : ℕ} (hd : 3 ≤ d) (m : FeatureSphere d)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ProbabilityTheory.iIndepFun (orthInner m)
      ((posteriorMeasure m κ).prod (menuMeasure m κ n)) := by
  have := isProbabilityMeasure_posteriorMeasure m hκ
  have := isProbabilityMeasure_menuMeasure m hκ n
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (measurable_orthInner m i).aemeasurable),
    map_orthInner_pi hd m hκ]; simp_rw [map_orthInner_posterior_prod_menu hd m hκ]

/-! ### Decomposed scalar objective representation -/

/-- Scalar item utility $w w_i + \sqrt{1 - w^2}\sqrt{1 - w_i^2}\, x_i$. -/
def scalarItemUtility (w wi xi : ℝ) : ℝ :=
  w * wi + Real.sqrt (1 - w ^ 2) * Real.sqrt (1 - wi ^ 2) * xi

theorem scalarItemUtility_def : scalarItemUtility =
    fun w wi xi : ℝ ↦ w * wi + Real.sqrt (1 - w ^ 2) * Real.sqrt (1 - wi ^ 2) * xi := by rfl

@[simp]
theorem scalarItemUtility_apply (w wi xi : ℝ) : scalarItemUtility w wi xi =
    w * wi + Real.sqrt (1 - w ^ 2) * Real.sqrt (1 - wi ^ 2) * xi := by rfl

private lemma abs_scalarItemUtility_le_one {w wi xi : ℝ} (hw : |w| ≤ 1) (hwi : |wi| ≤ 1)
    (hxi : |xi| ≤ 1) : |scalarItemUtility w wi xi| ≤ 1 := by
  rw [scalarItemUtility_apply]
  set a : ℝ := Real.sqrt (1 - w ^ 2); set b : ℝ := Real.sqrt (1 - wi ^ 2)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _; have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 1 - w ^ 2 := Real.sq_sqrt (by nlinarith [abs_le.mp hw])
  have hb2 : b ^ 2 = 1 - wi ^ 2 := Real.sq_sqrt (by nlinarith [abs_le.mp hwi])
  have htri : |w * wi + a * b * xi| ≤ |w| * |wi| + a * b := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0]
    nlinarith [mul_nonneg ha0 hb0]
  nlinarith [sq_nonneg (|w| * b - |wi| * a), sq_abs w, sq_abs wi, ha2, hb2]

/-- Maximum decomposed menu utility on `s : ℝ × (Fin n → ℝ) × (Fin n → ℝ)` (`0` when `n = 0`). -/
def scalarMenuMaxUtility (n : ℕ) (s : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  if hn : 0 < n then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (fun i ↦ scalarItemUtility s.1 (s.2.1 i) (s.2.2 i)) else 0

/-- For `0 < n`, `scalarMenuMaxUtility n s` equals `Finset.univ.sup'` over the $n$ items. -/
theorem scalarMenuMaxUtility_of_pos {n : ℕ} (hn : 0 < n) (s : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) :
    scalarMenuMaxUtility n s = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      (fun i ↦ scalarItemUtility s.1 (s.2.1 i) (s.2.2 i)) := by simp [scalarMenuMaxUtility, hn]

@[simp]
theorem scalarMenuMaxUtility_zero (s : ℝ × (Fin 0 → ℝ) × (Fin 0 → ℝ)) :
    scalarMenuMaxUtility 0 s = 0 := by simp [scalarMenuMaxUtility]

@[simp]
theorem scalarMenuMaxUtility_one (s : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    scalarMenuMaxUtility 1 s = scalarItemUtility s.1 (s.2.1 0) (s.2.2 0) := by
  rw [scalarMenuMaxUtility_of_pos zero_lt_one]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i; rfl)
    (Finset.le_sup' (fun i : Fin 1 ↦ scalarItemUtility s.1 (s.2.1 i) (s.2.2 i))
      (Finset.mem_univ 0))

/-- Bound `|scalarMenuMaxUtility n s| ≤ 1` when all coordinates lie in `[-1, 1]`. -/
theorem abs_scalarMenuMaxUtility_le_one {n : ℕ} {s : ℝ × (Fin n → ℝ) × (Fin n → ℝ)}
    (hw : |s.1| ≤ 1) (hwi : ∀ i, |s.2.1 i| ≤ 1) (hxi : ∀ i, |s.2.2 i| ≤ 1) :
    |scalarMenuMaxUtility n s| ≤ 1 := by
  by_cases hn : 0 < n
  · rw [scalarMenuMaxUtility_of_pos hn, abs_le]
    refine ⟨(abs_le.mp (abs_scalarItemUtility_le_one hw (hwi ⟨0, hn⟩) (hxi ⟨0, hn⟩))).1.trans
      (Finset.le_sup' (fun i : Fin n ↦ scalarItemUtility s.1 (s.2.1 i) (s.2.2 i))
        (Finset.mem_univ ⟨0, hn⟩)), Finset.sup'_le _ _ fun i _ ↦
      (abs_le.mp (abs_scalarItemUtility_le_one hw (hwi i) (hxi i))).2⟩
  · simp [scalarMenuMaxUtility, hn]

private lemma measurable_finset_sup'_real {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (hs : s.Nonempty) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Measurable (g i)) :
    Measurable (fun a ↦ s.sup' hs (fun i ↦ g i a)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hg i (Finset.mem_singleton_self i)
  | cons i t _ htn ih =>
    simp_rw [Finset.sup'_cons htn]
    exact (hg i (Finset.mem_cons_self i t)).max (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

/-- Measurability of `scalarMenuMaxUtility n` on `ℝ × (Fin n → ℝ) × (Fin n → ℝ)`. -/
@[fun_prop]
theorem measurable_scalarMenuMaxUtility {n : ℕ} : Measurable (scalarMenuMaxUtility n) := by
  by_cases hn : 0 < n
  · rw [show scalarMenuMaxUtility n = fun s ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          (fun i ↦ scalarItemUtility s.1 (s.2.1 i) (s.2.2 i)) from
      funext fun s ↦ scalarMenuMaxUtility_of_pos hn s]
    refine measurable_finset_sup'_real _ _ fun i _ ↦ ?_
    have hwi : Measurable (fun s : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ s.2.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
    have hxi : Measurable (fun s : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ s.2.2 i) :=
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
    simp only [scalarItemUtility_apply]; fun_prop
  · rw [show scalarMenuMaxUtility n = fun _ ↦ 0 from funext fun s ↦ by
      simp [scalarMenuMaxUtility, hn]]; exact measurable_const

/-- Scalar integral representation of `expectedMenuUtility d κ n` for `3 ≤ d` and `0 ≤ κ`. -/
theorem expectedMenuUtility_eq_integral_scalarDecompMeasure {d n : ℕ} (hd : 3 ≤ d) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    expectedMenuUtility d κ n = ∫ s, scalarMenuMaxUtility n s ∂scalarDecompMeasure d κ n := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have := isProbabilityMeasure_priorMeasure hd1
  rw [expectedMenuUtility_def, interactionMeasure_eq_bind_posterior_prod_menu hd1 hκ n]
  set f : FeatureSphere d × FeatureSphere d × (Fin n → FeatureSphere d) → ℝ :=
    fun ω ↦ menuMaxUtility ω.1 ω.2.2
  have hf_meas : Measurable f :=
    measurable_menuMaxUtility_of_measurable measurable_fst (measurable_snd.comp measurable_snd)
  have hprob := isProbabilityMeasure_interactionMeasure hd1 hκ n
  rw [interactionMeasure_eq_bind_posterior_prod_menu hd1 hκ n] at hprob
  have hf_int : Integrable f ((priorMeasure d).bind (fun m ↦
      ((posteriorMeasure m κ).prod (menuMeasure m κ n)).map (fun q ↦ (q.1, m, q.2)))) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs, f] using abs_menuMaxUtility_le_one ω.1 ω.2.2)
  rw [Measure.integral_bind (measurable_posterior_prod_menu hκ n).aemeasurable hf_int]
  have hinner : ∀ m : FeatureSphere d,
      (∫ ω, f ω ∂(((posteriorMeasure m κ).prod (menuMeasure m κ n)).map
        (fun q ↦ (q.1, m, q.2)))) =
      ∫ s, scalarMenuMaxUtility n s ∂scalarDecompMeasure d κ n := fun m ↦ by
    rw [integral_map (by fun_prop) hf_meas.aestronglyMeasurable]
    have hpt : ∀ q : FeatureSphere d × (Fin n → FeatureSphere d), f (q.1, m, q.2) =
        scalarMenuMaxUtility n (msgFidelity m q.1,
          (fun j ↦ msgFidelity m (q.2 j), fun j ↦ orthInner m j q)) := fun q ↦ by
      by_cases hn : 0 < n
      · dsimp only [f]; rw [menuMaxUtility_of_pos hn, scalarMenuMaxUtility_of_pos hn]
        refine Finset.sup'_congr _ rfl fun i _ ↦ ?_
        dsimp only; rw [productUtility_eq_msgFidelity_add_orthComponent hd2 m q.1 (q.2 i),
          ← orthInner_def, scalarItemUtility_apply]
      · cases Nat.eq_zero_of_not_pos hn; simp [f]
    simp_rw [hpt]; rw [← integral_map (measurable_scalarDecompTuple m).aemeasurable
      measurable_scalarMenuMaxUtility.aestronglyMeasurable,
      map_posterior_prod_menu_eq_scalarDecompMeasure hd m hκ]
  simp_rw [hinner]; simp [integral_const, probReal_univ]

/-- Scalar representation of `payoff d lam_s lam_c κ n` for `3 ≤ d` and `0 ≤ κ`. -/
theorem payoff_eq_integral_scalarDecompMeasure {d n : ℕ} (hd : 3 ≤ d) (lam_s lam_c : ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    payoff d lam_s lam_c κ n =
      (∫ s, scalarMenuMaxUtility n s ∂scalarDecompMeasure d κ n) - lam_s * Real.log (n : ℝ) -
        lam_c * (κ * (∫ w, w * fidelityPDF d κ w) -
          Real.log (vmfNormalizer d 0 / vmfNormalizer d κ)) := by
  rw [payoff_def, expectedMenuUtility_eq_integral_scalarDecompMeasure hd hκ,
    expectedCommKL_eq (by omega : 2 ≤ d) hκ]

end Papers.arxiv_2605_23944
end
end
