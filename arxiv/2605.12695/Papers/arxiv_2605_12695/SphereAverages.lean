module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Bychkov, V. V. Ryzhikov, "Singular
   geometric averages for ergodic multiflows", arXiv:2605.12695,
   https://arxiv.org/abs/2605.12695v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2605_12695.ConvolutionPowers
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Ergodic Averages over Expanding Spheres (Theorem 5)

Formalization of **Theorem 5** from I. V. Bychkov and V. V. Ryzhikov, *Singular geometric averages
for ergodic multiflows*, `arXiv:2605.12695v1` (`univ11111.tex`,
lines 84–88 / 182–186):

1. **Normalized spherical surface measures**: the normalized Haar/surface probability measure
   `unitSphereProbMeasure d` on the unit sphere $S^d \subset \mathbb{R}^{d+1}$, its ambient
   pushforward `unitSphereMeasure d`, and the uniform surface measure `sphereSurfaceMeasure d c R`
   on the sphere of center $c \in \mathbb{R}^{d+1}$ and radius $R$.
2. **Hemisphere graph charts and absolute continuity of $\nu^{\ast 2}$**: parametrizing the upper
   and lower hemispheres of $S^d$ over the unit ball $B^d \subset \mathbb{R}^d$, proving that the
   equator has surface measure zero and that for every $d \ge 1$ the two-fold convolution power
   $(\mathrm{unitSphereMeasure}\,d)^{\ast 2}$ is absolutely continuous with respect to Lebesgue
   measure on $\mathbb{R}^{d+1}$.
3. **Theorem 5**: for every $d \ge 1$, every sequence of centers $c_j \in \mathbb{R}^{d+1}$, and
   every sequence of radii $R_j \to +\infty$, the uniform spherical surface measures on
   $S(c_j, R_j)$ form a universal sequence for $(d+1)$-parameter ergodic measure-preserving flows
   in $L^1(\mu)$.
-/

public section

namespace Papers.arxiv_2605_12695

open Filter Function MeasureTheory PaperLib.MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

universe u

/-! ### 1. Normalized Spherical Surface Measures -/

section SphereMeasures

/-- Normalized surface probability measure on the unit sphere
$S^d \subset \mathbb{R}^{d+1}$. -/
noncomputable def unitSphereProbMeasure (d : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere

lemma unitSphereProbMeasure_def (d : ℕ) :
    unitSphereProbMeasure d =
      ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere Set.univ)⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by rfl

instance isProbabilityMeasure_unitSphereProbMeasure (d : ℕ) :
    IsProbabilityMeasure (unitSphereProbMeasure d) where
  measure_univ := by
    have hne : (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere ≠ 0 :=
      Measure.toSphere_ne_zero volume
    have huniv_ne : (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere Set.univ ≠ 0 :=
      mt Measure.measure_univ_eq_zero.mp hne
    rw [unitSphereProbMeasure_def, smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel huniv_ne (measure_ne_top _ _)]

/-- Normalized surface measure on the unit sphere $S^d$ viewed as a Borel probability measure on
$\mathbb{R}^{d+1}$. -/
noncomputable def unitSphereMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
  (unitSphereProbMeasure d).map Subtype.val

lemma unitSphereMeasure_def (d : ℕ) :
    unitSphereMeasure d = (unitSphereProbMeasure d).map Subtype.val := by rfl

instance isProbabilityMeasure_unitSphereMeasure (d : ℕ) :
    IsProbabilityMeasure (unitSphereMeasure d) :=
  ⟨by rw [unitSphereMeasure_def, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- Uniform surface probability measure on the $d$-dimensional sphere of center
$c \in \mathbb{R}^{d+1}$ and radius $R \in \mathbb{R}$. -/
noncomputable def sphereSurfaceMeasure (d : ℕ) (c : EuclideanSpace ℝ (Fin (d + 1))) (R : ℝ) :
    Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
  (unitSphereMeasure d).map (fun x ↦ c + R • x)

lemma sphereSurfaceMeasure_def (d : ℕ) (c : EuclideanSpace ℝ (Fin (d + 1))) (R : ℝ) :
    sphereSurfaceMeasure d c R = (unitSphereMeasure d).map (fun x ↦ c + R • x) := by rfl

instance isProbabilityMeasure_sphereSurfaceMeasure (d : ℕ)
    (c : EuclideanSpace ℝ (Fin (d + 1))) (R : ℝ) :
    IsProbabilityMeasure (sphereSurfaceMeasure d c R) :=
  ⟨by rw [sphereSurfaceMeasure_def,
    Measure.map_apply (f := fun x ↦ c + R • x)
      ((measurable_const_add c).comp (measurable_const_smul R)) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- Decomposing `sphereSurfaceMeasure d c R` into radial dilation followed by translation. -/
theorem sphereSurfaceMeasure_eq_map_add_map_smul (d : ℕ)
    (c : EuclideanSpace ℝ (Fin (d + 1))) (R : ℝ) :
    sphereSurfaceMeasure d c R =
      ((unitSphereMeasure d).map (fun x ↦ R • x)).map (fun y ↦ c + y) := by
  rw [sphereSurfaceMeasure_def, Measure.map_map (measurable_const_add c) (measurable_const_smul R)]
  rfl

/-- Expressing `addActionMeasureAvg` along `sphereSurfaceMeasure d c R` as an integral over the
unit sphere `Metric.sphere 0 1` against `unitSphereProbMeasure d`. -/
theorem addActionMeasureAvg_sphereSurfaceMeasure_eq {d : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : EuclideanSpace ℝ (Fin (d + 1)) → X → X}
    (hT : IsMeasurePreservingAddAction T μ)
    (c : EuclideanSpace ℝ (Fin (d + 1))) (R : ℝ) {f : X → ℝ} (hf : Measurable f) (x : X) :
    addActionMeasureAvg (sphereSurfaceMeasure d c R) T f x =
      ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        f (T (c + R • (ω : EuclideanSpace ℝ (Fin (d + 1)))) x) ∂unitSphereProbMeasure d := by
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ f (T y x)) :=
    hf.comp (hT.measurable_uncurry.comp (measurable_id.prodMk measurable_const))
  have haff : Measurable (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ c + R • y) :=
    (measurable_const_add c).comp (measurable_const_smul R)
  rw [addActionMeasureAvg_def, sphereSurfaceMeasure_def, unitSphereMeasure_def,
    Measure.map_map haff measurable_subtype_coe,
    integral_map (haff.comp measurable_subtype_coe).aemeasurable hmeas.aestronglyMeasurable]
  rfl

end SphereMeasures

/-! ### 2. Hemisphere Graph Charts and Equator Nullity -/

section HemisphereCharts

/-- Graph parametrization $u \mapsto (u_0, \dots, u_{d-1}, \sigma \sqrt{1 - \|u\|^2})$ of the
upper ($\sigma = 1$) or lower ($\sigma = -1$) hemisphere of $S^d \subset \mathbb{R}^{d+1}$. -/
noncomputable def hemisphereChart (d : ℕ) (σ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc u.ofLp (σ * Real.sqrt (1 - ‖u‖ ^ 2)))

lemma hemisphereChart_def (d : ℕ) (σ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    hemisphereChart d σ u =
      WithLp.toLp 2 (Fin.snoc u.ofLp (σ * Real.sqrt (1 - ‖u‖ ^ 2))) := by rfl

@[simp, grind =] lemma hemisphereChart_apply_castSucc (d : ℕ) (σ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    hemisphereChart d σ u (Fin.castSucc i) = u i := by
  simp [hemisphereChart_def]

@[simp, grind =] lemma hemisphereChart_apply_last (d : ℕ) (σ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    hemisphereChart d σ u (Fin.last d) = σ * Real.sqrt (1 - ‖u‖ ^ 2) := by
  simp [hemisphereChart_def]

private lemma norm_sq_toLp_snoc {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    ‖(WithLp.toLp 2 (Fin.snoc u.ofLp z) : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 =
      ‖u‖ ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_eq_init_add_last {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖x‖ ^ 2 = ‖(WithLp.toLp 2 (Fin.init x.ofLp) : EuclideanSpace ℝ (Fin d))‖ ^ 2 +
      (x (Fin.last d)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [Real.norm_eq_abs, sq_abs, Fin.init]

/-- For $\sigma \in \{1, -1\}$ and $u \in B^d$, `hemisphereChart d σ u` lies on the unit sphere
$S^d$. -/
lemma hemisphereChart_mem_sphere {d : ℕ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.ball 0 1) :
    hemisphereChart d σ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hu_lt : ‖u‖ ^ 2 < 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hu
    nlinarith [norm_nonneg u]
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsq : ‖hemisphereChart d σ u‖ ^ 2 = 1 := by
    rw [hemisphereChart_def, norm_sq_toLp_snoc, mul_pow, hσ_sq, one_mul,
      Real.sq_sqrt (by linarith)]
    ring
  nlinarith [norm_nonneg (hemisphereChart d σ u)]

/-- Any point $x \in S^d$ with $x_d \neq 0$ lies in the image of the open unit ball $B^d$ under
either the northern ($\sigma = 1$) or southern ($\sigma = -1$) hemisphere chart. -/
lemma exists_hemisphereChart_of_mem_sphere {d : ℕ}
    {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (hx_last : x (Fin.last d) ≠ 0) :
    ∃ (σ : ℝ) (u : EuclideanSpace ℝ (Fin d)),
      (σ = 1 ∨ σ = -1) ∧ u ∈ Metric.ball 0 1 ∧ hemisphereChart d σ u = x := by
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Fin.init x.ofLp)
  have hx_norm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hsplit : 1 = ‖u‖ ^ 2 + (x (Fin.last d)) ^ 2 := by
    have h := norm_sq_eq_init_add_last x; rw [hx_norm, one_pow] at h; exact h
  have hu_mem : u ∈ Metric.ball 0 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    have hpos : 0 < (x (Fin.last d)) ^ 2 := sq_pos_of_ne_zero hx_last
    nlinarith [norm_nonneg u]
  have hsqrt : Real.sqrt (1 - ‖u‖ ^ 2) = |x (Fin.last d)| := by
    rw [show 1 - ‖u‖ ^ 2 = (x (Fin.last d)) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  have hrecon : ∀ σ : ℝ, σ * Real.sqrt (1 - ‖u‖ ^ 2) = x (Fin.last d) →
      hemisphereChart d σ u = x := fun σ hlast ↦ by
    ext k; refine Fin.lastCases ?_ ?_ k
    · rw [hemisphereChart_apply_last]; exact hlast
    · intro i; rw [hemisphereChart_apply_castSucc]; rfl
  rcases lt_or_gt_of_ne hx_last with hneg | hpos
  · refine ⟨-1, u, Or.inr rfl, hu_mem, hrecon (-1) ?_⟩
    rw [hsqrt, abs_of_neg hneg]; ring
  · refine ⟨1, u, Or.inl rfl, hu_mem, hrecon 1 ?_⟩
    rw [hsqrt, abs_of_pos hpos, one_mul]

/-- The equator $\{x \in S^d : x_d = 0\}$ has `volume.toSphere` measure zero. -/
theorem volume_toSphere_equator_eq_zero (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 | x.1 (Fin.last d) = 0} = 0 := by
  let eqSet : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    {x | x.1 (Fin.last d) = 0}
  have heq_meas : MeasurableSet eqSet :=
    isClosed_eq ((PiLp.continuous_apply 2 _ (Fin.last d)).comp continuous_subtype_val)
      continuous_const |>.measurableSet
  rw [Measure.toSphere_apply' volume heq_meas]
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
    { carrier := {y | y (Fin.last d) = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b) (Fin.last d) = 0
        have ha0 : a (Fin.last d) = 0 := ha
        have hb0 : b (Fin.last d) = 0 := hb
        simp [ha0, hb0]
      smul_mem' := fun c {a} ha ↦ by
        change (c • a) (Fin.last d) = 0
        have ha0 : a (Fin.last d) = 0 := ha
        simp [ha0] }
  have hH_ne : H ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (Fin.last d) (1 : ℝ) ∈ H := htop ▸ Submodule.mem_top
    change EuclideanSpace.single (Fin.last d) (1 : ℝ) (Fin.last d) = 0 at hmem
    simp at hmem
  have hsub : Ioo (0 : ℝ) 1 • ((Subtype.val : _ → EuclideanSpace ℝ (Fin (d + 1))) '' eqSet) ⊆
      (H : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    rintro _ ⟨r, _, _, ⟨x, hx, rfl⟩, rfl⟩
    change (r • (x : EuclideanSpace ℝ (Fin (d + 1)))) (Fin.last d) = 0
    have hx0 : x.1 (Fin.last d) = 0 := hx
    simp [hx0]
  rw [measure_mono_null hsub (Measure.addHaar_submodule volume H hH_ne), mul_zero]

private noncomputable def splitLastCLE (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ where
  toFun y := (WithLp.toLp 2 (Fin.init y.ofLp), y (Fin.last d))
  invFun p := WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2)
  map_add' x y := by
    ext <;> simp [Fin.init]
  map_smul' c x := by
    ext <;> simp [Fin.init]
  left_inv y := by
    ext k; refine Fin.lastCases ?_ ?_ k <;> simp [Fin.init]
  right_inv p := by
    ext i
    · simp [Fin.init]
    · simp
  continuous_toFun :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦
      PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.castSucc i))).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d))
  continuous_invFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) ↦ ℝ)).comp (continuous_pi fun k ↦ by
      refine Fin.lastCases ?_ ?_ k
      · simpa only [Fin.snoc_last] using continuous_snd
      · intro i
        have hsnoc : (fun a : EuclideanSpace ℝ (Fin d) × ℝ ↦
            Fin.snoc (α := fun _ ↦ ℝ) a.1.ofLp a.2 i.castSucc) = fun a ↦ a.1 i := by
          ext a; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) a.2 a.1.ofLp i
        rw [hsnoc]
        exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_fst)

private lemma splitLastCLE_fst (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    (splitLastCLE d y).1 = WithLp.toLp 2 (Fin.init y.ofLp) := rfl

private lemma splitLastCLE_snd (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    (splitLastCLE d y).2 = y (Fin.last d) := rfl

private lemma measurePreserving_splitLastCLE (d : ℕ) :
    MeasurePreserving (splitLastCLE d) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (@WithLp.ofLp 2 (Fin (d + 1) → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin (d + 1))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d))
      volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)
  have h3 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin d))
  have h4 : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × EuclideanSpace ℝ (Fin d) ≃ᵐ _)
      (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  convert h4.comp (h3.comp (h2.comp h1)) using 1
  ext y
  · simp [MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr, MeasurableEquiv.prodComm]
    rfl
  · simp [MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr, MeasurableEquiv.prodComm]
    rfl

private lemma continuous_hemisphereChart (d : ℕ) (σ : ℝ) : Continuous (hemisphereChart d σ) := by
  have hlast : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ σ * Real.sqrt (1 - ‖u‖ ^ 2) :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2)))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  refine Fin.lastCases ?_ ?_ k
  · simpa [hemisphereChart_def] using hlast
  · intro i; simpa [hemisphereChart_def] using PiLp.continuous_apply 2 _ i

private lemma differentiableOn_hemisphereChart {d : ℕ} (σ : ℝ) :
    DifferentiableOn ℝ (hemisphereChart d σ) (Metric.ball 0 1) := by
  intro u hu
  have hu_lt : ‖u‖ ^ 2 < 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hu
    nlinarith [norm_nonneg u]
  have hnorm_diff : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) u := by
    have hsum : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) =
        fun v ↦ ∑ i : Fin d, v i * v i := by
      ext v
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq]
    rw [hsum]
    have hsum' : DifferentiableAt ℝ
        (∑ i : Fin d, (fun v : EuclideanSpace ℝ (Fin d) ↦ v i * v i)) u :=
      DifferentiableAt.sum fun i _ ↦
        DifferentiableAt.mul (a := fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
          (b := fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
          ((PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ)
            i).toContinuousLinearMap.differentiableAt (x := u))
          ((PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ)
            i).toContinuousLinearMap.differentiableAt (x := u))
    convert hsum' using 1
    ext v
    simp
  have hinner : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin d) ↦ 1 - ‖v‖ ^ 2) u :=
    (differentiableAt_const _).sub hnorm_diff
  have hsqrt : DifferentiableAt ℝ
      (fun v : EuclideanSpace ℝ (Fin d) ↦ σ * Real.sqrt (1 - ‖v‖ ^ 2)) u :=
    (differentiableAt_const σ).mul
      ((Real.contDiffAt_sqrt (by linarith : 1 - ‖u‖ ^ 2 ≠ 0)).differentiableAt
        one_ne_zero |>.comp u hinner)
  have hpi : DifferentiableAt ℝ
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        (Fin.snoc v.ofLp (σ * Real.sqrt (1 - ‖v‖ ^ 2)) : Fin (d + 1) → ℝ)) u := by
    rw [differentiableAt_pi]; intro k
    refine Fin.lastCases ?_ ?_ k
    · simpa [Fin.snoc_last] using hsqrt
    · intro i
      have hproj : (fun x : EuclideanSpace ℝ (Fin d) ↦
          (Fin.snoc x.ofLp (σ * Real.sqrt (1 - ‖x‖ ^ 2)) : Fin (d + 1) → ℝ)
            (Fin.castSucc i)) =
          ⇑((PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).toContinuousLinearMap) := by
        ext x; simp [Fin.snoc_castSucc]
      rw [hproj]
      exact (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).toContinuousLinearMap.differentiableAt
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 1) ↦ ℝ)).symm.differentiableAt.comp
    u hpi).differentiableWithinAt

private lemma volume_toSphere_hemisphere_null {d : ℕ} (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    {E : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hE : MeasurableSet E)
    (hchart : volume (Metric.ball 0 1 ∩ hemisphereChart d σ ⁻¹' E) = 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
        x.1 ∈ E ∧ (if σ = 1 then 0 < x.1 (Fin.last d) else x.1 (Fin.last d) < 0)} = 0 := by
  let S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    {x | x.1 ∈ E ∧ (if σ = 1 then 0 < x.1 (Fin.last d) else x.1 (Fin.last d) < 0)}
  have hS_meas : MeasurableSet S := by
    change MeasurableSet ((Subtype.val ⁻¹' E) ∩
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
        if σ = 1 then 0 < x.1 (Fin.last d) else x.1 (Fin.last d) < 0})
    refine (hE.preimage measurable_subtype_coe).inter ?_
    split_ifs with h1
    · exact (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ (Fin.last d)).comp
        continuous_subtype_val)).measurableSet
    · exact (isOpen_lt ((PiLp.continuous_apply 2 _ (Fin.last d)).comp
        continuous_subtype_val) continuous_const).measurableSet
  rw [Measure.toSphere_apply' volume hS_meas]
  let A : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1 ∩ hemisphereChart d σ ⁻¹' E
  let K : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    (splitLastCLE d) ⁻¹' (A ×ˢ Ioo (0 : ℝ) 1)
  have hK_vol : volume K = 0 := by
    rw [(measurePreserving_splitLastCLE d).measure_preimage_emb
      (splitLastCLE d).toHomeomorph.toMeasurableEquiv.measurableEmbedding]
    rw [Measure.prod_prod, hchart, zero_mul]
  let ψ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun y ↦ (splitLastCLE d y).2 • hemisphereChart d σ (splitLastCLE d y).1
  have hψ_diff : DifferentiableOn ℝ ψ ((splitLastCLE d) ⁻¹' (Metric.ball 0 1 ×ˢ Set.univ)) := by
    intro y hy
    have h1 : DifferentiableAt ℝ (fun z ↦ (splitLastCLE d z).2) y :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).differentiableAt.comp y
        (splitLastCLE d).differentiableAt
    have hfst : DifferentiableWithinAt ℝ (fun z ↦ (splitLastCLE d z).1)
        ((splitLastCLE d) ⁻¹' (Metric.ball 0 1 ×ˢ Set.univ)) y :=
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).differentiableAt.comp y
        (splitLastCLE d).differentiableAt).differentiableWithinAt
    have h2 : DifferentiableWithinAt ℝ (fun z ↦ hemisphereChart d σ (splitLastCLE d z).1)
        ((splitLastCLE d) ⁻¹' (Metric.ball 0 1 ×ˢ Set.univ)) y :=
      DifferentiableWithinAt.comp (g := hemisphereChart d σ) (f := fun z ↦ (splitLastCLE d z).1) y
        ((differentiableOn_hemisphereChart σ) (splitLastCLE d y).1 hy.1) hfst (fun z hz ↦ hz.1)
    exact h1.differentiableWithinAt.smul h2
  have hK_sub : K ⊆ (splitLastCLE d) ⁻¹' (Metric.ball 0 1 ×ˢ Set.univ) :=
    preimage_mono (prod_mono inter_subset_left (subset_univ _))
  have hcone_sub : Ioo (0 : ℝ) 1 • ((Subtype.val : _ → EuclideanSpace ℝ (Fin (d + 1))) '' S) ⊆
      ψ '' K := by
    rintro _ ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
    have hx_ne : x.1 (Fin.last d) ≠ 0 := by
      have hsign := hx.2
      split_ifs at hsign <;> linarith
    obtain ⟨σ', u, hσ', hu_mem, hu_eq⟩ := exists_hemisphereChart_of_mem_sphere x.2 hx_ne
    have hσ_eq : σ' = σ := by
      have hsign := hx.2
      have hlast : σ' * Real.sqrt (1 - ‖u‖ ^ 2) = x.1 (Fin.last d) := by
        rw [← hu_eq, hemisphereChart_apply_last]
      have hsqrt_pos : 0 < Real.sqrt (1 - ‖u‖ ^ 2) := by
        rw [Metric.mem_ball, dist_zero_right] at hu_mem
        exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg u])
      rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
      · rfl
      · simp only [↓reduceIte] at hsign; nlinarith
      · norm_num at hsign; nlinarith
      · rfl
    subst hσ_eq
    refine ⟨(splitLastCLE d).symm (u, r), ?_, ?_⟩
    · change splitLastCLE d ((splitLastCLE d).symm (u, r)) ∈ A ×ˢ Ioo (0 : ℝ) 1
      rw [(splitLastCLE d).apply_symm_apply]
      exact ⟨⟨hu_mem, by change hemisphereChart d σ' u ∈ E; rw [hu_eq]; exact hx.1⟩, hr⟩
    · simp only [ψ, (splitLastCLE d).apply_symm_apply, hu_eq]
  rw [measure_mono_null hcone_sub
    (MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hψ_diff.mono hK_sub) hK_vol), mul_zero]

/-- **Hemisphere domination**: the normalized unit sphere measure on $\mathbb{R}^{d+1}$ is
absolutely continuous with respect to the sum of the pushforwards of Lebesgue measure on $B^d$
under the northern and southern hemisphere graph charts. -/
theorem unitSphereMeasure_absolutelyContinuous_hemisphereCharts (d : ℕ) :
    unitSphereMeasure d ≪
      (volume.restrict (Metric.ball 0 1)).map (hemisphereChart d 1) +
        (volume.restrict (Metric.ball 0 1)).map (hemisphereChart d (-1)) := by
  refine Measure.AbsolutelyContinuous.mk fun E₀ hE₀_meas hE₀_null ↦ ?_
  have h1_null : volume (Metric.ball 0 1 ∩ hemisphereChart d 1 ⁻¹' E₀) = 0 := by
    have h : ((volume.restrict (Metric.ball 0 1)).map (hemisphereChart d 1)) E₀ +
        ((volume.restrict (Metric.ball 0 1)).map (hemisphereChart d (-1))) E₀ = 0 := hE₀_null
    have hmap := Measure.map_apply (μ := volume.restrict (Metric.ball 0 1))
      (continuous_hemisphereChart d 1).measurable hE₀_meas
    rw [Measure.restrict_apply ((continuous_hemisphereChart d 1).measurable hE₀_meas),
      inter_comm] at hmap
    rw [← hmap]
    exact (add_eq_zero.mp h).1
  have h2_null : volume (Metric.ball 0 1 ∩ hemisphereChart d (-1) ⁻¹' E₀) = 0 := by
    have h : ((volume.restrict (Metric.ball 0 1)).map (hemisphereChart d 1)) E₀ +
        ((volume.restrict (Metric.ball 0 1)).map (hemisphereChart d (-1))) E₀ = 0 := hE₀_null
    have hmap := Measure.map_apply (μ := volume.restrict (Metric.ball 0 1))
      (continuous_hemisphereChart d (-1)).measurable hE₀_meas
    rw [Measure.restrict_apply ((continuous_hemisphereChart d (-1)).measurable hE₀_meas),
      inter_comm] at hmap
    rw [← hmap]
    exact (add_eq_zero.mp h).2
  rw [unitSphereMeasure_def, Measure.map_apply measurable_subtype_coe hE₀_meas,
    unitSphereProbMeasure_def, smul_apply, smul_eq_mul]
  suffices hsph : (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
      (Subtype.val ⁻¹' E₀) = 0 by
    rw [hsph, mul_zero]
  let S_eq : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    {x | x.1 (Fin.last d) = 0}
  let S_pos : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    {x | x.1 ∈ E₀ ∧ (if (1 : ℝ) = 1 then 0 < x.1 (Fin.last d) else x.1 (Fin.last d) < 0)}
  let S_neg : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    {x | x.1 ∈ E₀ ∧ (if (-1 : ℝ) = 1 then 0 < x.1 (Fin.last d) else x.1 (Fin.last d) < 0)}
  have hcover : Subtype.val ⁻¹' E₀ ⊆ S_eq ∪ S_pos ∪ S_neg := by
    intro x hx
    rcases lt_trichotomy (x.1 (Fin.last d)) 0 with hlt | heq | hgt
    · exact Or.inr ⟨hx, by norm_num [hlt]⟩
    · exact Or.inl (Or.inl heq)
    · exact Or.inl (Or.inr ⟨hx, by norm_num [hgt]⟩)
  refine measure_mono_null hcover (measure_union_null (measure_union_null ?_ ?_) ?_)
  · exact volume_toSphere_equator_eq_zero d
  · exact volume_toSphere_hemisphere_null 1 (Or.inl rfl) hE₀_meas h1_null
  · exact volume_toSphere_hemisphere_null (-1) (Or.inr rfl) hE₀_meas h2_null

end HemisphereCharts

/-! ### 3. Absolute Continuity of Two-Fold Spherical Convolution Power ($d \ge 1$) -/

section ConvolutionAbsoluteContinuity

private lemma conv_absolutelyContinuous_of_absolutelyContinuous
    {G : Type*} [AddCommMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G]
    {μ₁ μ₂ ν₁ ν₂ : Measure G} [SFinite μ₂] [SFinite ν₂]
    (h₁ : μ₁ ≪ ν₁) (h₂ : μ₂ ≪ ν₂) :
    μ₁ ∗ μ₂ ≪ ν₁ ∗ ν₂ := by
  refine Measure.AbsolutelyContinuous.mk fun E hE hnull ↦ ?_
  rw [← setLIntegral_one, ← lintegral_indicator hE] at hnull ⊢
  change ∫⁻ a, E.indicator (1 : G → ℝ≥0∞) a ∂(μ₁ ∗ μ₂) = 0
  change ∫⁻ a, E.indicator (1 : G → ℝ≥0∞) a ∂(ν₁ ∗ ν₂) = 0 at hnull
  rw [Measure.lintegral_conv
    ((measurable_one : Measurable (1 : G → ℝ≥0∞)).indicator hE)] at hnull ⊢
  have hprod_eq : ∀ (α β : Measure G) [SFinite β],
      ∫⁻ x, ∫⁻ y, E.indicator (1 : G → ℝ≥0∞) (x + y) ∂β ∂α =
      ∫⁻ p : G × G, E.indicator (1 : G → ℝ≥0∞) (p.1 + p.2) ∂(α.prod β) := fun α β _ ↦
    (lintegral_prod (fun p : G × G ↦ E.indicator (1 : G → ℝ≥0∞) (p.1 + p.2))
      (((measurable_one : Measurable (1 : G → ℝ≥0∞)).indicator hE).comp
        measurable_add).aemeasurable).symm
  rw [hprod_eq] at hnull ⊢
  change ∫⁻ p : G × G, E.indicator (1 : G → ℝ≥0∞) (p.1 + p.2) ∂(μ₁.prod μ₂) = 0
  change ∫⁻ p : G × G, E.indicator (1 : G → ℝ≥0∞) (p.1 + p.2) ∂(ν₁.prod ν₂) = 0 at hnull
  have hprod : μ₁.prod μ₂ ≪ ν₁.prod ν₂ := h₁.prod h₂
  have hcomp_eq : ∀ p : G × G, E.indicator (1 : G → ℝ≥0∞) (p.1 + p.2) =
      ((E.indicator (1 : G → ℝ≥0∞)) ∘ fun p : G × G ↦ p.1 + p.2) p :=
    fun _ ↦ rfl
  simp_rw [hcomp_eq] at hnull ⊢
  rw [lintegral_eq_zero_iff
    (((measurable_one : Measurable (1 : G → ℝ≥0∞)).indicator hE).comp measurable_add)]
    at hnull ⊢
  exact hprod.ae_eq hnull

private lemma det_fderiv_snoc_last {n : ℕ} {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hg : DifferentiableAt ℝ g y) :
    (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (WithLp.toLp 2 (Fin.snoc (Fin.init z.ofLp) (g z)) : EuclideanSpace ℝ (Fin (n + 1)))) y).det =
      fderiv ℝ g y (EuclideanSpace.single (Fin.last n) 1) := by
  set G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun z ↦ WithLp.toLp 2 (Fin.snoc (Fin.init z.ofLp) (g z))
  let D : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin (n + 1) ↦ Fin.lastCases (fderiv ℝ g y)
        (fun i ↦ (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ)
          (Fin.castSucc i)).toContinuousLinearMap) k)
  have hG : HasFDerivAt G D y := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)).symm.hasFDerivAt.comp y ?_
    rw [hasFDerivAt_pi]; intro k
    refine Fin.lastCases ?_ ?_ k
    · simpa [Fin.snoc_last] using hg.hasFDerivAt
    · intro i
      have hproj : (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
          Fin.snoc (Fin.init z.ofLp) (g z) (Fin.castSucc i)) =
          ⇑((PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ)
            (Fin.castSucc i)).toContinuousLinearMap) := by
        ext z; simp [Fin.snoc_castSucc, Fin.init]
      rw [hproj]
      simpa [Fin.lastCases_castSucc] using (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ)
        (Fin.castSucc i)).toContinuousLinearMap.hasFDerivAt
  have hfderiv : fderiv ℝ G y = D := hG.fderiv
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
  let M := LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ G y).toLinearMap
  have hM_entry : ∀ i j : Fin (n + 1), M i j = (fderiv ℝ G y (b j)) i := fun i j ↦ by
    simp [M, LinearMap.toMatrix_apply, b]
  have hM_tri : M.IsLowerTriangular := by
    intro i j hij
    have hi_ne_last : i ≠ Fin.last n := by
      intro hlast; subst hlast; exact not_lt.mpr (Fin.le_last j) hij
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi_ne_last
    have hij_ne : i'.castSucc ≠ j := ne_of_lt hij
    rw [hM_entry, hfderiv]
    simp [D, b, EuclideanSpace.basisFun_apply, hij_ne]
  have hdetM : M.det = fderiv ℝ g y (EuclideanSpace.single (Fin.last n) 1) := by
    rw [Matrix.det_of_isLowerTriangular M hM_tri, Fin.prod_univ_castSucc]
    have hdiag_cast : ∀ i : Fin n, M (Fin.castSucc i) (Fin.castSucc i) = 1 := fun i ↦ by
      rw [hM_entry, hfderiv]
      simp [D, b, EuclideanSpace.basisFun_apply]
    have hdiag_last : M (Fin.last n) (Fin.last n) =
        fderiv ℝ g y (EuclideanSpace.single (Fin.last n) 1) := by
      rw [hM_entry, hfderiv]
      simp [D, b, EuclideanSpace.basisFun_apply]
    simp [hdiag_cast, hdiag_last]
  exact hdetM

private noncomputable def shearFirstLastCLE (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 2)) where
  toFun z := WithLp.toLp 2 (fun i : Fin (k + 2) ↦
    if i = 0 then z 0 + z (Fin.last (k + 1)) else z i)
  invFun y := WithLp.toLp 2 (fun i : Fin (k + 2) ↦
    if i = 0 then y 0 - y (Fin.last (k + 1)) else y i)
  map_add' x y := by
    ext i; simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  left_inv z := by
    ext i
    by_cases h0 : i = 0
    · subst h0; simp
    · simp [h0]
  right_inv y := by
    ext i
    by_cases h0 : i = 0
    · subst h0; simp
    · simp [h0]
  continuous_toFun :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      split_ifs
      · exact (PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ (Fin.last (k + 1)))
      · exact PiLp.continuous_apply 2 _ i)
  continuous_invFun :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      split_ifs
      · exact (PiLp.continuous_apply 2 _ 0).sub (PiLp.continuous_apply 2 _ (Fin.last (k + 1)))
      · exact PiLp.continuous_apply 2 _ i)

private lemma det_shearFirstLastCLE (k : ℕ) :
    (shearFirstLastCLE k).toContinuousLinearMap.det = 1 := by
  let b := EuclideanSpace.basisFun (Fin (k + 2)) ℝ
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
  let M := LinearMap.toMatrix b.toBasis b.toBasis
    (shearFirstLastCLE k).toContinuousLinearMap.toLinearMap
  have hM_entry : ∀ i j : Fin (k + 2), M i j = (shearFirstLastCLE k (b j)) i := fun i j ↦ by
    simp [M, LinearMap.toMatrix_apply, b]
  have hM_tri : M.IsUpperTriangular := by
    intro i j hij
    have hi_ne_zero : i ≠ 0 := by
      intro h0; subst h0; exact not_lt.mpr (Fin.zero_le j) hij
    have hij_ne : i ≠ j := ne_of_gt hij
    rw [hM_entry]
    simp [shearFirstLastCLE, hi_ne_zero, b, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, hij_ne]
  rw [Matrix.det_of_isUpperTriangular hM_tri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [hM_entry]
  by_cases hi0 : i = 0
  · subst hi0; simp [shearFirstLastCLE, b, EuclideanSpace.basisFun_apply]
  · simp [shearFirstLastCLE, hi0, b, EuclideanSpace.basisFun_apply]

private lemma norm_sq_cons {k : ℕ} (t : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    ‖(WithLp.toLp 2 (Fin.cons t w.ofLp) : EuclideanSpace ℝ (Fin (k + 1)))‖ ^ 2 =
      t ^ 2 + ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [Real.norm_eq_abs, sq_abs]

private noncomputable def chartSumMap {k : ℕ} (σ₁ σ₂ : ℝ) (w : EuclideanSpace ℝ (Fin k))
    (z : EuclideanSpace ℝ (Fin (k + 2))) : EuclideanSpace ℝ (Fin (k + 2)) :=
  hemisphereChart (k + 1) σ₁ (splitLastCLE (k + 1) z).1 +
    hemisphereChart (k + 1) σ₂ (WithLp.toLp 2 (Fin.cons (splitLastCLE (k + 1) z).2 w.ofLp))

private noncomputable def chartSumDet {k : ℕ} (σ₁ σ₂ : ℝ) (w : EuclideanSpace ℝ (Fin k))
    (z : EuclideanSpace ℝ (Fin (k + 2))) : ℝ :=
  σ₁ * (splitLastCLE (k + 1) z).1 0 / Real.sqrt (1 - ‖(splitLastCLE (k + 1) z).1‖ ^ 2) -
    σ₂ * (splitLastCLE (k + 1) z).2 /
      Real.sqrt (1 - ((splitLastCLE (k + 1) z).2 ^ 2 + ‖w‖ ^ 2))

private lemma continuous_chartSumMap {k : ℕ} (σ₁ σ₂ : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    Continuous (chartSumMap σ₁ σ₂ w) := by
  refine ((continuous_hemisphereChart (k + 1) σ₁).comp
    (continuous_fst.comp (splitLastCLE (k + 1)).continuous)).add
    ((continuous_hemisphereChart (k + 1) σ₂).comp ?_)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  refine Fin.cases ?_ ?_ j
  · exact continuous_snd.comp (splitLastCLE (k + 1)).continuous
  · intro i; exact continuous_const

private lemma chartSumMap_contDiff_and_det {k : ℕ} (σ₁ σ₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin k)) :
    let Ω : Set (EuclideanSpace ℝ (Fin (k + 2))) :=
      (splitLastCLE (k + 1)) ⁻¹' (Metric.ball 0 1 ×ˢ {t : ℝ | t ^ 2 + ‖w‖ ^ 2 < 1})
    (∀ z ∈ Ω, ContDiffAt ℝ 1 (chartSumMap σ₁ σ₂ w) z) ∧
      (∀ z ∈ Ω, (fderiv ℝ (chartSumMap σ₁ σ₂ w) z).det = chartSumDet σ₁ σ₂ w z) := by
  intro Ω
  let cw : EuclideanSpace ℝ (Fin (k + 2)) :=
    WithLp.toLp 2 (Fin.cons 0 (Fin.snoc w.ofLp 0))
  let A : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2)) :=
    fun z ↦ shearFirstLastCLE k z + cw
  let π₁ : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (k + 1))) ℝ).comp
      (splitLastCLE (k + 1)).toContinuousLinearMap
  let g : EuclideanSpace ℝ (Fin (k + 2)) → ℝ := fun y ↦
    σ₁ * Real.sqrt (1 - ‖π₁ ((shearFirstLastCLE k).symm (y - cw))‖ ^ 2) +
      σ₂ * Real.sqrt (1 - ((y (Fin.last (k + 1))) ^ 2 + ‖w‖ ^ 2))
  let G : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2)) :=
    fun y ↦ WithLp.toLp 2 (Fin.snoc (Fin.init y.ofLp) (g y))
  have hΦ_eq : chartSumMap σ₁ σ₂ w = G ∘ A := by
    ext z j
    have hA_sub : A z - cw = shearFirstLastCLE k z := add_sub_cancel_right _ _
    have hA_last : (A z) (Fin.last (k + 1)) = z (Fin.last (k + 1)) := by
      have h0 : (Fin.last (k + 1) : Fin (k + 2)) ≠ 0 := by simp
      simp [A, cw, shearFirstLastCLE, h0]
    have hπ₁ : π₁ ((shearFirstLastCLE k).symm (A z - cw)) = (splitLastCLE (k + 1) z).1 := by
      rw [hA_sub, (shearFirstLastCLE k).symm_apply_apply]; rfl
    have hg_Az : g (A z) =
        σ₁ * Real.sqrt (1 - ‖(splitLastCLE (k + 1) z).1‖ ^ 2) +
          σ₂ * Real.sqrt (1 - ((splitLastCLE (k + 1) z).2 ^ 2 + ‖w‖ ^ 2)) := by
      dsimp only [g]; rw [hπ₁, hA_last, splitLastCLE_snd]
    refine Fin.lastCases ?_ ?_ j
    · simp only [chartSumMap, comp_apply, G, WithLp.ofLp_toLp, Fin.snoc_last, hg_Az,
        WithLp.ofLp_add, Pi.add_apply, hemisphereChart_apply_last, norm_sq_cons]
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp [chartSumMap, hemisphereChart_def, G, A, cw, shearFirstLastCLE,
          splitLastCLE_fst, splitLastCLE_snd, Fin.init, Fin.castSucc_zero]
      · intro r
        change (chartSumMap σ₁ σ₂ w z) r.succ.castSucc = ((G ∘ A) z) r.succ.castSucc
        have hcast : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ) (y : ℝ) (q : Fin m),
            Fin.snoc (α := fun _ ↦ ℝ) f y (q.castSucc.succ) = f q.succ := fun m f y q ↦ by
          change Fin.snoc (α := fun _ ↦ ℝ) f y q.succ.castSucc = f q.succ
          exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) y f q.succ
        simp [chartSumMap, hemisphereChart_def, G, A, cw, shearFirstLastCLE,
          splitLastCLE_fst, splitLastCLE_snd, Fin.init, Fin.cons_succ, Fin.succ_ne_zero, hcast]
  have h_pos_on_Ω : ∀ z ∈ Ω,
      0 < 1 - ‖(splitLastCLE (k + 1) z).1‖ ^ 2 ∧
        0 < 1 - ((splitLastCLE (k + 1) z).2 ^ 2 + ‖w‖ ^ 2) := by
    intro z hz
    have hu_lt : ‖(splitLastCLE (k + 1) z).1‖ ^ 2 < 1 := by
      have hb := hz.1; rw [Metric.mem_ball, dist_zero_right] at hb
      nlinarith [norm_nonneg (splitLastCLE (k + 1) z).1]
    have ht_lt : (splitLastCLE (k + 1) z).2 ^ 2 + ‖w‖ ^ 2 < 1 := hz.2
    exact ⟨by linarith, by linarith⟩
  have hg_contDiff : ∀ z ∈ Ω, ContDiffAt ℝ 1 g (A z) := by
    intro z hz
    obtain ⟨hpos1, hpos2⟩ := h_pos_on_Ω z hz
    have hA_sub : A z - cw = shearFirstLastCLE k z := add_sub_cancel_right _ _
    have hA_last : (A z) (Fin.last (k + 1)) = z (Fin.last (k + 1)) := by
      have h0 : (Fin.last (k + 1) : Fin (k + 2)) ≠ 0 := by simp
      simp [A, cw, shearFirstLastCLE, h0]
    let L₁ : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
      π₁.comp (shearFirstLastCLE k).symm.toContinuousLinearMap
    have hinner1 : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin (k + 2)) ↦
        1 - ‖L₁ (y - cw)‖ ^ 2) (A z) := by
      have hsum : (fun y : EuclideanSpace ℝ (Fin (k + 2)) ↦ 1 - ‖L₁ (y - cw)‖ ^ 2) =
          fun y ↦ 1 - ∑ i : Fin (k + 1), (L₁ (y - cw) i) ^ 2 := by
        ext y
        congr 1
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hsum]
      refine contDiffAt_const.sub (ContDiffAt.sum fun i _ ↦ ?_)
      have hcoord : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin (k + 2)) ↦ L₁ (y - cw) i) (A z) :=
        (((PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin (k + 1) ↦ ℝ) i).toContinuousLinearMap.comp
          L₁).contDiff.contDiffAt (n := 1)).comp (A z) (contDiffAt_id.sub contDiffAt_const)
      exact hcoord.pow 2
    have hterm1 : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin (k + 2)) ↦
        σ₁ * Real.sqrt (1 - ‖π₁ ((shearFirstLastCLE k).symm (y - cw))‖ ^ 2)) (A z) := by
      change ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin (k + 2)) ↦
        σ₁ * Real.sqrt (1 - ‖L₁ (y - cw)‖ ^ 2)) (A z)
      refine contDiffAt_const.mul ((Real.contDiffAt_sqrt ?_).comp (A z) hinner1)
      have hval : L₁ (A z - cw) = (splitLastCLE (k + 1) z).1 := by
        change π₁ ((shearFirstLastCLE k).symm (A z - cw)) = (splitLastCLE (k + 1) z).1
        rw [hA_sub, (shearFirstLastCLE k).symm_apply_apply]; rfl
      rw [hval]; exact hpos1.ne'
    let pLast : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ :=
      (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).toContinuousLinearMap
    have hlast_cd : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin (k + 2)) ↦ y (Fin.last (k + 1)))
        (A z) := pLast.contDiff.contDiffAt
    have hinner2 : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin (k + 2)) ↦
        1 - ((y (Fin.last (k + 1))) ^ 2 + ‖w‖ ^ 2)) (A z) :=
      contDiffAt_const.sub ((hlast_cd.pow 2).add contDiffAt_const)
    have hterm2 : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin (k + 2)) ↦
        σ₂ * Real.sqrt (1 - ((y (Fin.last (k + 1))) ^ 2 + ‖w‖ ^ 2))) (A z) := by
      refine contDiffAt_const.mul ((Real.contDiffAt_sqrt ?_).comp (A z) hinner2)
      change 1 - ((A z) (Fin.last (k + 1)) ^ 2 + ‖w‖ ^ 2) ≠ 0
      rw [splitLastCLE_snd] at hpos2
      rw [hA_last]; exact hpos2.ne'
    exact hterm1.add hterm2
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hΦ_eq]
    have hA_cd : ContDiffAt ℝ 1 A z :=
      ((shearFirstLastCLE k).contDiff.contDiffAt).add contDiffAt_const
    have hG_cd : ContDiffAt ℝ 1 G (A z) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin (k + 2) ↦ ℝ)).symm.contDiff.contDiffAt.comp (A z) ?_
      rw [contDiffAt_pi]; intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa [Fin.snoc_last] using hg_contDiff z hz
      · intro i
        have hproj : (fun x : EuclideanSpace ℝ (Fin (k + 2)) ↦
            Fin.snoc (Fin.init x.ofLp) (g x) (Fin.castSucc i)) =
            ⇑((PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin (k + 2) ↦ ℝ)
              (Fin.castSucc i)).toContinuousLinearMap) := by
          ext x; simp [Fin.snoc_castSucc, Fin.init]
        rw [hproj]
        exact (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin (k + 2) ↦ ℝ)
          (Fin.castSucc i)).toContinuousLinearMap.contDiff.contDiffAt
    exact hG_cd.comp z hA_cd
  · rw [hΦ_eq]
    obtain ⟨hpos1, hpos2⟩ := h_pos_on_Ω z hz
    let u := (splitLastCLE (k + 1) z).1
    let t := (splitLastCLE (k + 1) z).2
    have hA_deriv : HasFDerivAt A (shearFirstLastCLE k).toContinuousLinearMap z := by
      simpa [A] using (shearFirstLastCLE k).hasFDerivAt.add_const cw
    have hg_diff : DifferentiableAt ℝ g (A z) := (hg_contDiff z hz).differentiableAt one_ne_zero
    have hG_diff : DifferentiableAt ℝ G (A z) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (k + 2) ↦ ℝ)).symm.differentiableAt.comp
        (A z) ?_
      rw [differentiableAt_pi]; intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa [Fin.snoc_last] using hg_diff
      · intro i
        have hproj : (fun x : EuclideanSpace ℝ (Fin (k + 2)) ↦
            Fin.snoc (Fin.init x.ofLp) (g x) (Fin.castSucc i)) =
            ⇑((PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin (k + 2) ↦ ℝ)
              (Fin.castSucc i)).toContinuousLinearMap) := by
          ext x; simp [Fin.snoc_castSucc, Fin.init]
        rw [hproj]
        exact (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin (k + 2) ↦ ℝ)
          (Fin.castSucc i)).toContinuousLinearMap.differentiableAt
    have hΦ_fderiv : fderiv ℝ (G ∘ A) z =
        (fderiv ℝ G (A z)).comp (shearFirstLastCLE k).toContinuousLinearMap :=
      (hG_diff.hasFDerivAt.comp z hA_deriv).fderiv
    rw [hΦ_fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, ← ContinuousLinearMap.det, ← ContinuousLinearMap.det,
      det_shearFirstLastCLE, mul_one, det_fderiv_snoc_last hg_diff]
    let e_last : EuclideanSpace ℝ (Fin (k + 2)) := EuclideanSpace.single (Fin.last (k + 1)) 1
    have hcurve : HasDerivAt (fun s : ℝ ↦ g (A z + s • e_last)) (chartSumDet σ₁ σ₂ w z) 0 := by
      have hcurve_eq : (fun s : ℝ ↦ g (A z + s • e_last)) = fun s : ℝ ↦
          σ₁ * Real.sqrt (1 - (‖u‖ ^ 2 - 2 * s * u 0 + s ^ 2)) +
            σ₂ * Real.sqrt (1 - ((t + s) ^ 2 + ‖w‖ ^ 2)) := by
        ext s
        have hsub : A z + s • e_last - cw = shearFirstLastCLE k z + s • e_last := by
          simp [A, add_sub_right_comm]
        have hlin : (shearFirstLastCLE k).symm (A z + s • e_last - cw) =
            z + s • (shearFirstLastCLE k).symm e_last := by
          rw [hsub, map_add, map_smul, (shearFirstLastCLE k).symm_apply_apply]
        have h_inv_elast : (shearFirstLastCLE k).symm e_last =
            -(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 2))) + e_last := by
          apply (shearFirstLastCLE k).injective
          rw [map_add, map_neg, (shearFirstLastCLE k).apply_symm_apply]
          ext i
          have h0_ne_last : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by simp
          by_cases hi0 : i = 0
          · subst hi0
            simp [shearFirstLastCLE, e_last, h0_ne_last]
          · simp [shearFirstLastCLE, e_last, hi0]
        have hπ₁_s : π₁ ((shearFirstLastCLE k).symm (A z + s • e_last - cw)) =
            u - s • EuclideanSpace.single 0 1 := by
          rw [hlin, h_inv_elast, map_add, map_smul, map_add, map_neg]
          ext i
          simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, WithLp.ofLp_sub,
            Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
          have h1 : (π₁ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 2)))) i =
              (EuclideanSpace.single (0 : Fin (k + 1)) 1) i := by
            simp only [π₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
              ContinuousLinearEquiv.coe_coe, splitLastCLE_fst, WithLp.ofLp_toLp, Fin.init]
            by_cases hi0 : i = 0
            · subst hi0; simp
            · simp [hi0]
          have h2 : (π₁ e_last) i = 0 := by
            simp [π₁, splitLastCLE_fst, Fin.init, e_last, Fin.castSucc_ne_last]
          have h3 : (π₁ z) i = u i := rfl
          rw [h1, h2, h3]
          ring
        have hnorm_s : ‖u - s • (EuclideanSpace.single (0 : Fin (k + 1)) 1 :
            EuclideanSpace ℝ (Fin (k + 1)))‖ ^ 2 = ‖u‖ ^ 2 - 2 * s * u 0 + s ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
            Fin.sum_univ_succ]
          have htail : ∑ i : Fin k,
              ‖(u - s • (EuclideanSpace.single (0 : Fin (k + 1)) 1 :
                EuclideanSpace ℝ (Fin (k + 1)))) (Fin.succ i)‖ ^ 2 =
              ∑ i : Fin k, ‖u (Fin.succ i)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp
          rw [htail]
          simp [Real.norm_eq_abs, sq_abs]
          ring
        have hlast_s : (A z + s • e_last) (Fin.last (k + 1)) = t + s := by
          have h0 : (Fin.last (k + 1) : Fin (k + 2)) ≠ 0 := by simp
          dsimp only [t]
          rw [splitLastCLE_snd]
          simp [A, cw, shearFirstLastCLE, e_last, h0]
        simp only [g, hπ₁_s, hnorm_s, hlast_s]
      rw [hcurve_eq]
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - (‖u‖ ^ 2 - 2 * s * u 0 + s ^ 2)) (2 * u 0) 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s * u 0) (2 * u 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (u 0)
        refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
          (((hasDerivAt_const (0 : ℝ) (‖u‖ ^ 2)).sub h1).add
            ((hasDerivAt_id (0 : ℝ)).pow 2))).congr_deriv ?_
        norm_num
      have hd1_sqrt : HasDerivAt
          (fun s : ℝ ↦ σ₁ * Real.sqrt (1 - (‖u‖ ^ 2 - 2 * s * u 0 + s ^ 2)))
          (σ₁ * u 0 / Real.sqrt (1 - ‖u‖ ^ 2)) 0 := by
        have h := (Real.hasDerivAt_sqrt (by simpa using hpos1.ne')).comp (0 : ℝ) hd1
        refine (h.const_mul σ₁).congr_deriv ?_
        have h0 : 1 - (‖u‖ ^ 2 - 2 * 0 * u 0 + 0 ^ 2) = 1 - ‖u‖ ^ 2 := by ring
        rw [h0]
        field_simp [Real.sqrt_ne_zero'.mpr hpos1]
      have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - ((t + s) ^ 2 + ‖w‖ ^ 2)) (-2 * t) 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add t
        convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
          ((h1.pow 2).add (hasDerivAt_const (0 : ℝ) (‖w‖ ^ 2))) using 1
        norm_num
      have hd2_sqrt : HasDerivAt
          (fun s : ℝ ↦ σ₂ * Real.sqrt (1 - ((t + s) ^ 2 + ‖w‖ ^ 2)))
          (-(σ₂ * t / Real.sqrt (1 - (t ^ 2 + ‖w‖ ^ 2)))) 0 := by
        have h := (Real.hasDerivAt_sqrt (by simpa using hpos2.ne')).comp (0 : ℝ) hd2
        refine (h.const_mul σ₂).congr_deriv ?_
        have h0 : 1 - ((t + 0) ^ 2 + ‖w‖ ^ 2) = 1 - (t ^ 2 + ‖w‖ ^ 2) := by ring
        rw [h0]
        field_simp [Real.sqrt_ne_zero'.mpr hpos2]
      convert hd1_sqrt.add hd2_sqrt using 1
      simp only [chartSumDet, u, t, sub_eq_add_neg]
    have hcomp : HasDerivAt (fun s : ℝ ↦ g (A z + s • e_last))
        (fderiv ℝ g (A z) e_last) 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ A z + s • e_last) e_last 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_last).const_add (A z)
      have hAz : A z + (0 : ℝ) • e_last = A z := by simp
      have hg0 : HasFDerivAt g (fderiv ℝ g (A z)) (A z + (0 : ℝ) • e_last) := by
        rw [hAz]; exact hg_diff.hasFDerivAt
      refine (hg0.comp_hasDerivAt (0 : ℝ) hline).congr_deriv ?_
      simp
    exact hcomp.unique hcurve

private lemma volume_chartSumDet_zero_eq_zero {k : ℕ} {σ₁ σ₂ : ℝ}
    (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) {w : EuclideanSpace ℝ (Fin k)} (hw : ‖w‖ ^ 2 < 1) :
    let Ω : Set (EuclideanSpace ℝ (Fin (k + 2))) :=
      (splitLastCLE (k + 1)) ⁻¹' (Metric.ball 0 1 ×ˢ {t : ℝ | t ^ 2 + ‖w‖ ^ 2 < 1})
    volume {z ∈ Ω | chartSumDet σ₁ σ₂ w z = 0} = 0 := by
  intro Ω
  let Z : Set (EuclideanSpace ℝ (Fin (k + 2))) := {z ∈ Ω | chartSumDet σ₁ σ₂ w z = 0}
  have hIw_open : IsOpen {t : ℝ | t ^ 2 + ‖w‖ ^ 2 < 1} :=
    isOpen_lt ((continuous_pow 2).add continuous_const) continuous_const
  have hΩ_open : IsOpen Ω :=
    (Metric.isOpen_ball.prod hIw_open).preimage (splitLastCLE (k + 1)).continuous
  have h_pos_on_Ω : ∀ z ∈ Ω,
      0 < 1 - ‖(splitLastCLE (k + 1) z).1‖ ^ 2 ∧
        0 < 1 - ((splitLastCLE (k + 1) z).2 ^ 2 + ‖w‖ ^ 2) := by
    intro z hz
    have hu_lt : ‖(splitLastCLE (k + 1) z).1‖ ^ 2 < 1 := by
      have hb := hz.1; rw [Metric.mem_ball, dist_zero_right] at hb
      nlinarith [norm_nonneg (splitLastCLE (k + 1) z).1]
    have ht_lt : (splitLastCLE (k + 1) z).2 ^ 2 + ‖w‖ ^ 2 < 1 := hz.2
    exact ⟨by linarith, by linarith⟩
  have hdet_cont : Continuous (fun z : Ω ↦ chartSumDet σ₁ σ₂ w z.1) := by
    refine Continuous.sub ?_ ?_
    · refine Continuous.div ?_ ?_ (fun z ↦ Real.sqrt_ne_zero'.mpr (h_pos_on_Ω z.1 z.2).1)
      · exact continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp
          (continuous_fst.comp ((splitLastCLE (k + 1)).continuous.comp continuous_subtype_val)))
      · exact Real.continuous_sqrt.comp (continuous_const.sub
          ((continuous_fst.comp ((splitLastCLE (k + 1)).continuous.comp
            continuous_subtype_val)).norm.pow 2))
    · refine Continuous.div ?_ ?_ (fun z ↦ Real.sqrt_ne_zero'.mpr (h_pos_on_Ω z.1 z.2).2)
      · exact continuous_const.mul
          (continuous_snd.comp ((splitLastCLE (k + 1)).continuous.comp continuous_subtype_val))
      · exact Real.continuous_sqrt.comp (continuous_const.sub
          (((continuous_snd.comp ((splitLastCLE (k + 1)).continuous.comp
            continuous_subtype_val)).pow 2).add continuous_const))
  have hZ_meas : MeasurableSet Z := by
    have hZ_eq : Z = Subtype.val '' {z : Ω | chartSumDet σ₁ σ₂ w z.1 = 0} := by
      ext z; simp [Z, and_comm]
    rw [hZ_eq]
    exact (MeasurableEmbedding.subtype_coe hΩ_open.measurableSet).measurableSet_image.mpr
      (isClosed_singleton.preimage hdet_cont).measurableSet
  change volume Z = 0
  have hmp := measurePreserving_splitLastCLE (k + 1)
  have hpre_eq : (splitLastCLE (k + 1)) ⁻¹' ((splitLastCLE (k + 1)).symm ⁻¹' Z) = Z := by
    ext z; simp
  rw [← hpre_eq, hmp.measure_preimage_emb
    (splitLastCLE (k + 1)).toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  rw [Measure.prod_apply (hZ_meas.preimage (splitLastCLE (k + 1)).symm.continuous.measurable)]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun u ↦ ?_)
  let c : ℝ := σ₁ * u 0 / Real.sqrt (1 - ‖u‖ ^ 2)
  let r : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
  let t₀ : ℝ := σ₂ * c * r / Real.sqrt (1 + c ^ 2)
  have hfiber_sub : Prod.mk u ⁻¹' ((splitLastCLE (k + 1)).symm ⁻¹' Z) ⊆ {t₀} := by
    intro t ht
    change (splitLastCLE (k + 1)).symm (u, t) ∈ Z at ht
    simp only [Z, Ω, mem_ofPred_eq, mem_preimage, (splitLastCLE (k + 1)).apply_symm_apply,
      mem_prod, chartSumDet] at ht
    obtain ⟨⟨_, ht_mem⟩, hdet0⟩ := ht
    have hpos2 : 0 < 1 - (t ^ 2 + ‖w‖ ^ 2) := by linarith
    have hsqrt2_pos : 0 < Real.sqrt (1 - (t ^ 2 + ‖w‖ ^ 2)) := Real.sqrt_pos.mpr hpos2
    have hσ₂_sq : σ₂ ^ 2 = 1 := by rcases hσ₂ with rfl | rfl <;> norm_num
    have heq1 : σ₂ * t = c * Real.sqrt (1 - (t ^ 2 + ‖w‖ ^ 2)) := by
      have hdiv : σ₂ * t / Real.sqrt (1 - (t ^ 2 + ‖w‖ ^ 2)) = c := by linarith
      exact (div_eq_iff hsqrt2_pos.ne').mp hdiv
    have hsq : t ^ 2 = c ^ 2 * (1 - (t ^ 2 + ‖w‖ ^ 2)) := by
      have h := congrArg (fun x : ℝ ↦ x ^ 2) heq1
      rw [mul_pow, hσ₂_sq, one_mul, mul_pow, Real.sq_sqrt hpos2.le] at h
      exact h
    have h1c_pos : 0 < 1 + c ^ 2 := by positivity
    have ht_sq : t ^ 2 = c ^ 2 * (1 - ‖w‖ ^ 2) / (1 + c ^ 2) := by
      have hlin : (1 + c ^ 2) * t ^ 2 = c ^ 2 * (1 - ‖w‖ ^ 2) := by linarith
      exact eq_div_of_mul_eq h1c_pos.ne' (by linarith)
    have hrem : 1 - (t ^ 2 + ‖w‖ ^ 2) = (1 - ‖w‖ ^ 2) / (1 + c ^ 2) := by
      rw [ht_sq]; field_simp [h1c_pos.ne']; ring
    have hsqrt_rem : Real.sqrt (1 - (t ^ 2 + ‖w‖ ^ 2)) = r / Real.sqrt (1 + c ^ 2) := by
      rw [hrem, Real.sqrt_div (by linarith)]
    have ht_val : t = σ₂ * (σ₂ * t) := by
      rw [← mul_assoc, ← sq, hσ₂_sq, one_mul]
    rw [mem_singleton_iff, ht_val, heq1, hsqrt_rem]
    simp only [t₀]; ring
  exact measure_mono_null hfiber_sub (measure_singleton t₀)

private lemma slice_chart_sum_null {k : ℕ} {σ₁ σ₂ : ℝ}
    (hσ₂ : σ₂ = 1 ∨ σ₂ = -1)
    {w : EuclideanSpace ℝ (Fin k)} (hw : ‖w‖ ^ 2 < 1)
    {E : Set (EuclideanSpace ℝ (Fin (k + 2)))} (hE_meas : MeasurableSet E) (hE_vol : volume E = 0) :
    ∫⁻ u in Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      ∫⁻ t in {t : ℝ | t ^ 2 + ‖w‖ ^ 2 < 1},
        E.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞)
          (hemisphereChart (k + 1) σ₁ u +
            hemisphereChart (k + 1) σ₂ (WithLp.toLp 2 (Fin.cons t w.ofLp)))
          ∂volume ∂volume = 0 := by
  let B : Set (EuclideanSpace ℝ (Fin (k + 1))) := Metric.ball 0 1
  let Iw : Set ℝ := {t : ℝ | t ^ 2 + ‖w‖ ^ 2 < 1}
  let Ω : Set (EuclideanSpace ℝ (Fin (k + 2))) := (splitLastCLE (k + 1)) ⁻¹' (B ×ˢ Iw)
  let Φ := chartSumMap σ₁ σ₂ w
  let detVal := chartSumDet σ₁ σ₂ w
  obtain ⟨hΦ_cd_Ω, hdet_eq⟩ := chartSumMap_contDiff_and_det σ₁ σ₂ w
  have hIw_open : IsOpen Iw :=
    isOpen_lt ((continuous_pow 2).add continuous_const) continuous_const
  have hΩ_open : IsOpen Ω :=
    (Metric.isOpen_ball.prod hIw_open).preimage (splitLastCLE (k + 1)).continuous
  let Z : Set (EuclideanSpace ℝ (Fin (k + 2))) := {z ∈ Ω | detVal z = 0}
  have hZ_vol : volume Z = 0 := volume_chartSumDet_zero_eq_zero hσ₂ hw
  let U : Set (EuclideanSpace ℝ (Fin (k + 2))) := Ω \ Z
  have hU_open : IsOpen U := by
    have hdet_cont : Continuous (fun z : Ω ↦ detVal z.1) := by
      have h_pos : ∀ z ∈ Ω,
          0 < 1 - ‖(splitLastCLE (k + 1) z).1‖ ^ 2 ∧
            0 < 1 - ((splitLastCLE (k + 1) z).2 ^ 2 + ‖w‖ ^ 2) := fun z hz ↦ by
        have hb := hz.1; rw [Metric.mem_ball, dist_zero_right] at hb
        have ht : (splitLastCLE (k + 1) z).2 ^ 2 + ‖w‖ ^ 2 < 1 := hz.2
        exact ⟨by nlinarith [norm_nonneg (splitLastCLE (k + 1) z).1], by linarith⟩
      refine Continuous.sub ?_ ?_
      · refine Continuous.div ?_ ?_ (fun z ↦ Real.sqrt_ne_zero'.mpr (h_pos z.1 z.2).1)
        · exact continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp
            (continuous_fst.comp ((splitLastCLE (k + 1)).continuous.comp continuous_subtype_val)))
        · exact Real.continuous_sqrt.comp (continuous_const.sub
            ((continuous_fst.comp ((splitLastCLE (k + 1)).continuous.comp
              continuous_subtype_val)).norm.pow 2))
      · refine Continuous.div ?_ ?_ (fun z ↦ Real.sqrt_ne_zero'.mpr (h_pos z.1 z.2).2)
        · exact continuous_const.mul
            (continuous_snd.comp ((splitLastCLE (k + 1)).continuous.comp continuous_subtype_val))
        · exact Real.continuous_sqrt.comp (continuous_const.sub
            (((continuous_snd.comp ((splitLastCLE (k + 1)).continuous.comp
              continuous_subtype_val)).pow 2).add continuous_const))
    have hU_eq : U = Subtype.val '' ({z : Ω | detVal z.1 = 0}ᶜ) := by
      ext z
      refine ⟨fun ⟨hzΩ, hnotZ⟩ ↦ ⟨⟨z, hzΩ⟩, fun h0 ↦ hnotZ ⟨hzΩ, h0⟩, rfl⟩, ?_⟩
      rintro ⟨⟨z', hzΩ⟩, hne, rfl⟩
      exact ⟨hzΩ, fun ⟨_, h0⟩ ↦ hne h0⟩
    rw [hU_eq]
    exact hΩ_open.isOpenMap_subtype_val _ (isClosed_singleton.preimage hdet_cont).isOpen_compl
  have hae_U : ∀ᵐ z ∂(volume.restrict U),
      E.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞) (Φ z) = 0 := by
    have hcover_ex : ∀ z ∈ U, ∃ V : Set (EuclideanSpace ℝ (Fin (k + 2))),
        IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ InjOn Φ V := fun z hz ↦ by
      have hdet_ne : (fderiv ℝ Φ z).det ≠ 0 := by
        rw [hdet_eq z hz.1]
        exact fun h0 ↦ hz.2 ⟨hz.1, h0⟩
      let f' : EuclideanSpace ℝ (Fin (k + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
        (fderiv ℝ Φ z).toContinuousLinearEquivOfDetNeZero hdet_ne
      have hf' : HasFDerivAt Φ (f' : _ →L[ℝ] _) z := by
        simpa [f'] using ((hΦ_cd_Ω z hz.1).differentiableAt one_ne_zero).hasFDerivAt
      let φ := (hΦ_cd_Ω z hz.1).toOpenPartialHomeomorph Φ hf' one_ne_zero
      refine ⟨φ.source ∩ U, φ.open_source.inter hU_open,
        ⟨(hΦ_cd_Ω z hz.1).mem_toOpenPartialHomeomorph_source hf' one_ne_zero, hz⟩,
        inter_subset_right, φ.injOn.mono inter_subset_left⟩
    let ℱ : Set (Set (EuclideanSpace ℝ (Fin (k + 2)))) :=
      {V | IsOpen V ∧ V ⊆ U ∧ InjOn Φ V}
    have hℱ_union : ⋃₀ ℱ = U := by
      ext z; refine ⟨fun ⟨V, hV, hzV⟩ ↦ hV.2.1 hzV, fun hz ↦ ?_⟩
      obtain ⟨V, hV_open, hzV, hVU, hV_inj⟩ := hcover_ex z hz
      exact ⟨V, ⟨hV_open, hVU, hV_inj⟩, hzV⟩
    obtain ⟨𝒯, h𝒯_count, h𝒯_sub, h𝒯_union⟩ :=
      TopologicalSpace.isOpen_sUnion_countable ℱ (fun V hV ↦ hV.1)
    rw [hℱ_union] at h𝒯_union
    have hV_null : ∀ V ∈ 𝒯, ∀ᵐ z ∂(volume.restrict V),
        E.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞) (Φ z) = 0 := by
      intro V hV
      obtain ⟨hV_open, hVU, hV_inj⟩ := h𝒯_sub hV
      have hΦ_deriv : ∀ z ∈ V, HasFDerivWithinAt Φ (fderiv ℝ Φ z) V z := fun z hz ↦
        ((hΦ_cd_Ω z (hVU hz).1).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
      have hcov := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar
        (μ := volume) hV_open.measurableSet.nullMeasurableSet hΦ_deriv hV_inj
      have hΦ_aemeas : AEMeasurable Φ
          ((volume.restrict V).withDensity fun z ↦ ENNReal.ofReal |(fderiv ℝ Φ z).det|) :=
        (continuous_chartSumMap σ₁ σ₂ w).aemeasurable.mono_ac
          (withDensity_absolutelyContinuous _ _)
      have hlint0 : ∫⁻ z in V, ENNReal.ofReal |(fderiv ℝ Φ z).det| *
          E.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞) (Φ z) ∂volume = 0 := by
        change ∫⁻ z in V, ((fun x ↦ ENNReal.ofReal |(fderiv ℝ Φ x).det|) *
          (E.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞) ∘ Φ)) z ∂volume = 0
        rw [← setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _ _ _
          hV_open.measurableSet]
        · rw [restrict_withDensity hV_open.measurableSet]
          have h1 := lintegral_map'
            ((measurable_one : Measurable
              (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞)).indicator hE_meas).aemeasurable
            hΦ_aemeas
          rw [hcov] at h1
          have h2 : ∫⁻ y in Φ '' V,
              E.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞) y ∂volume = 0 := by
            rw [lintegral_indicator hE_meas]
            simp only [Pi.one_apply, lintegral_const, MeasurableSet.univ, Measure.restrict_apply,
              univ_inter, one_mul]
            exact le_antisymm ((Measure.restrict_apply_le _ _).trans hE_vol.le) zero_le
          exact h1.symm.trans h2
        · exact Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
        · exact aemeasurable_ofReal_abs_det_fderivWithin volume hV_open.measurableSet hΦ_deriv
      have hprod_aemeas : AEMeasurable (fun z ↦ ENNReal.ofReal |(fderiv ℝ Φ z).det| *
          E.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞) (Φ z)) (volume.restrict V) :=
        (aemeasurable_ofReal_abs_det_fderivWithin volume hV_open.measurableSet hΦ_deriv).mul
          (((measurable_one : Measurable
            (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞)).indicator hE_meas).comp_aemeasurable
            (continuous_chartSumMap σ₁ σ₂ w).aemeasurable)
      rw [lintegral_eq_zero_iff' hprod_aemeas] at hlint0
      filter_upwards [ae_restrict_mem hV_open.measurableSet, hlint0] with z hzV hprod0
      have hdet_pos : ENNReal.ofReal |(fderiv ℝ Φ z).det| ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_pos, hdet_eq z (hVU hzV).1]
        exact fun h0 ↦ (hVU hzV).2 ⟨(hVU hzV).1, h0⟩
      exact (mul_eq_zero.mp hprod0).resolve_left hdet_pos
    have hcount_ae : ∀ᵐ z ∂volume, ∀ V ∈ 𝒯, z ∈ V →
        E.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞) (Φ z) = 0 := by
      rw [ae_ball_iff h𝒯_count]
      intro V hV
      exact (ae_restrict_iff' (h𝒯_sub hV).1.measurableSet).mp (hV_null V hV)
    rw [ae_restrict_iff' hU_open.measurableSet]
    filter_upwards [hcount_ae] with z hz hzU
    rw [← h𝒯_union, mem_sUnion] at hzU
    obtain ⟨V, hV, hzV⟩ := hzU
    exact hz V hV hzV
  have hae_Ω : ∀ᵐ z ∂(volume.restrict Ω),
      E.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞) (Φ z) = 0 := by
    have hΩ_sub : Ω ⊆ U ∪ Z := fun z hz ↦ by
      by_cases hdet : detVal z = 0
      · exact Or.inr ⟨hz, hdet⟩
      · exact Or.inl ⟨hz, fun hmem ↦ hdet hmem.2⟩
    have hrest : volume.restrict Ω ≤ volume.restrict U + volume.restrict Z :=
      (Measure.restrict_mono hΩ_sub le_rfl).trans (Measure.restrict_union_le U Z)
    have hZ_restrict : volume.restrict Z = 0 := Measure.restrict_eq_zero.mpr hZ_vol
    rw [hZ_restrict, add_zero] at hrest
    exact ae_mono hrest hae_U
  have hΩ_lint : ∫⁻ z in Ω,
      E.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞) (Φ z) ∂volume = 0 :=
    lintegral_eq_zero_of_ae_eq_zero hae_Ω
  have hprod_lint : ∫⁻ p in B ×ˢ Iw,
      E.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞)
        (Φ ((splitLastCLE (k + 1)).symm p)) ∂(volume.prod volume) = 0 := by
    rw [← lintegral_indicator (Metric.isOpen_ball.prod hIw_open).measurableSet]
    have hmp := measurePreserving_splitLastCLE (k + 1)
    let gp : EuclideanSpace ℝ (Fin (k + 1)) × ℝ → ℝ≥0∞ :=
      (B ×ˢ Iw).indicator fun p ↦
        E.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞)
          (Φ ((splitLastCLE (k + 1)).symm p))
    have hcomp := hmp.lintegral_comp_emb
      (splitLastCLE (k + 1)).toHomeomorph.toMeasurableEquiv.measurableEmbedding gp
    have hfun : gp ∘ splitLastCLE (k + 1) =
        Ω.indicator fun z ↦
          E.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞) (Φ z) := by
      ext z
      by_cases hz : z ∈ Ω
      · have hz' : splitLastCLE (k + 1) z ∈ B ×ˢ Iw := hz
        simp [gp, hz, hz']
      · have hz' : splitLastCLE (k + 1) z ∉ B ×ˢ Iw := hz
        simp [gp, hz, hz']
    change ∫⁻ a, (gp ∘ splitLastCLE (k + 1)) a ∂volume =
      ∫⁻ b, gp b ∂(volume.prod volume) at hcomp
    rw [hfun, lintegral_indicator hΩ_open.measurableSet] at hcomp
    dsimp only [gp] at hcomp
    exact hcomp.symm.trans hΩ_lint
  have hprod_aemeas : AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin (k + 1)) × ℝ ↦
        E.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞)
          (Φ ((splitLastCLE (k + 1)).symm p)))
      ((volume.prod volume).restrict (B ×ˢ Iw)) :=
    (((measurable_one : Measurable
      (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞)).indicator hE_meas).comp
      ((continuous_chartSumMap σ₁ σ₂ w).comp
        (splitLastCLE (k + 1)).symm.continuous).measurable).aemeasurable
  rw [setLIntegral_prod _ hprod_aemeas] at hprod_lint
  refine (lintegral_congr_ae (Eventually.of_forall fun u ↦ ?_)).trans hprod_lint
  refine setLIntegral_congr_fun hIw_open.measurableSet fun t _ ↦ ?_
  have happ : splitLastCLE (k + 1) ((splitLastCLE (k + 1)).symm (u, t)) = (u, t) :=
    (splitLastCLE (k + 1)).apply_symm_apply (u, t)
  simp only [Φ, chartSumMap, happ]

private noncomputable def splitFirstCLE (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k) where
  toFun v := (v 0, WithLp.toLp 2 (Fin.tail v.ofLp))
  invFun p := WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp)
  map_add' x y := by ext <;> simp [Fin.tail]
  map_smul' c x := by ext <;> simp [Fin.tail]
  left_inv v := by
    ext j; refine Fin.cases ?_ ?_ j <;> simp [Fin.tail]
  right_inv p := by
    ext i
    · simp
    · simp [Fin.tail]
  continuous_toFun :=
    (PiLp.continuous_apply 2 _ 0).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        PiLp.continuous_apply 2 _ (Fin.succ i)))
  continuous_invFun :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
      refine Fin.cases ?_ ?_ j
      · exact continuous_fst
      · intro i; exact (PiLp.continuous_apply 2 _ i).comp continuous_snd)

private lemma measurePreserving_splitFirstCLE (k : ℕ) :
    MeasurePreserving (splitFirstCLE k) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (@WithLp.ofLp 2 (Fin (k + 1) → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin (k + 1))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0)
      volume (volume.prod volume : Measure (ℝ × (Fin k → ℝ))) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
  have h3 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin k → ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin k))
  have h123 : MeasurePreserving (⇑(splitFirstCLE k)) volume (volume.prod volume) := by
    convert h3.comp (h2.comp h1) using 1
    ext v
    · simp [splitFirstCLE, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr]
    · simp [splitFirstCLE, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr, Fin.tail]
  exact h123

private lemma conv_hemisphereChart_absolutelyContinuous {k : ℕ} {σ₁ σ₂ : ℝ}
    (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) :
    ((volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)).map
        (hemisphereChart (k + 1) σ₁)) ∗
      ((volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)).map
        (hemisphereChart (k + 1) σ₂)) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun E₀ hE₀_meas hE₀_vol ↦ ?_
  let B : Set (EuclideanSpace ℝ (Fin (k + 1))) := Metric.ball 0 1
  let φ₁ := hemisphereChart (k + 1) σ₁
  let φ₂ := hemisphereChart (k + 1) σ₂
  have hφ₁_meas : Measurable φ₁ := (continuous_hemisphereChart (k + 1) σ₁).measurable
  have hφ₂_meas : Measurable φ₂ := (continuous_hemisphereChart (k + 1) σ₂).measurable
  have hadd_pair_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin (k + 2)) × EuclideanSpace ℝ (Fin (k + 2)) ↦ p.1 + p.2) :=
    (continuous_fst.add continuous_snd).measurable
  have hconv_eq : ((volume.restrict B).map φ₁ ∗ (volume.restrict B).map φ₂) E₀ =
      ∫⁻ u in B, ∫⁻ v in B,
        E₀.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞) (φ₁ u + φ₂ v) ∂volume ∂volume := by
    rw [← setLIntegral_one, ← lintegral_indicator hE₀_meas]
    change ∫⁻ a, E₀.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞) a
      ∂((volume.restrict B).map φ₁ ∗ (volume.restrict B).map φ₂) = _
    rw [Measure.lintegral_conv
      ((measurable_one : Measurable
        (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞)).indicator hE₀_meas)]
    rw [lintegral_map
      (f := fun x ↦ ∫⁻ y, E₀.indicator
        (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞) (x + y) ∂((volume.restrict B).map φ₂))
      (((measurable_one : Measurable
        (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞)).indicator hE₀_meas).comp
          hadd_pair_meas).lintegral_prod_right'
      hφ₁_meas]
    refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u _ ↦ ?_
    have hadd_meas : Measurable fun y : EuclideanSpace ℝ (Fin (k + 2)) ↦ φ₁ u + y :=
      (continuous_const.add continuous_id).measurable
    exact lintegral_map
      (((measurable_one : Measurable (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞)).indicator
        hE₀_meas).comp hadd_meas) hφ₂_meas
  rw [hconv_eq]
  have hmp := measurePreserving_splitFirstCLE k
  have hinner_rewrite : ∀ u : EuclideanSpace ℝ (Fin (k + 1)),
      ∫⁻ v in B,
        E₀.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞) (φ₁ u + φ₂ v) ∂volume =
        ∫⁻ w : EuclideanSpace ℝ (Fin k),
          ∫⁻ t in {t : ℝ | t ^ 2 + ‖w‖ ^ 2 < 1},
            E₀.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞)
              (φ₁ u + φ₂ (WithLp.toLp 2 (Fin.cons t w.ofLp))) ∂volume ∂volume := by
    intro u
    let g_u : ℝ × EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
      ((splitFirstCLE k).symm ⁻¹' B).indicator fun p ↦
        E₀.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞)
          (φ₁ u + φ₂ ((splitFirstCLE k).symm p))
    have hg_u_meas : Measurable g_u :=
      (((measurable_one : Measurable
        (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞)).indicator hE₀_meas).comp
        ((continuous_const.add (continuous_hemisphereChart (k + 1) σ₂)).comp
          (splitFirstCLE k).symm.continuous).measurable).indicator
        (Metric.isOpen_ball.measurableSet.preimage (splitFirstCLE k).symm.continuous.measurable)
    have hcomp := hmp.lintegral_comp_emb
      (splitFirstCLE k).toHomeomorph.toMeasurableEquiv.measurableEmbedding g_u
    have hfun_u : g_u ∘ splitFirstCLE k =
        B.indicator fun v ↦
          E₀.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞) (φ₁ u + φ₂ v) := by
      ext v
      by_cases hv : v ∈ B
      · have hv' : splitFirstCLE k v ∈ (splitFirstCLE k).symm ⁻¹' B := by simp [hv]
        simp [g_u, hv, hv']
      · have hv' : splitFirstCLE k v ∉ (splitFirstCLE k).symm ⁻¹' B := by simp [hv]
        simp [g_u, hv, hv']
    change ∫⁻ a, (g_u ∘ splitFirstCLE k) a ∂volume =
      ∫⁻ b, g_u b ∂(volume.prod volume) at hcomp
    rw [hfun_u, lintegral_indicator Metric.isOpen_ball.measurableSet] at hcomp
    have hunc : Function.uncurry (fun x y ↦ g_u (x, y)) = g_u := by ext ⟨x, y⟩; rfl
    rw [hcomp, lintegral_prod _ hg_u_meas.aemeasurable,
      lintegral_lintegral_swap (hunc ▸ hg_u_meas.aemeasurable)]
    refine lintegral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    have hsymm_eq : ∀ t : ℝ, (splitFirstCLE k).symm (t, w) = WithLp.toLp 2 (Fin.cons t w.ofLp) := by
      intro t
      apply (splitFirstCLE k).injective
      rw [(splitFirstCLE k).apply_symm_apply]
      ext <;> simp [splitFirstCLE]
    have hset : {t : ℝ | (splitFirstCLE k).symm (t, w) ∈ B} = {t : ℝ | t ^ 2 + ‖w‖ ^ 2 < 1} := by
      ext t
      simp only [B, mem_ofPred_eq, hsymm_eq, Metric.mem_ball, dist_zero_right]
      have hsq := norm_sq_cons t w
      have hnn :=
        norm_nonneg (WithLp.toLp 2 (Fin.cons t w.ofLp) : EuclideanSpace ℝ (Fin (k + 1)))
      exact ⟨fun ht ↦ by nlinarith, fun ht ↦ by nlinarith⟩
    have hmeas_w : MeasurableSet {t : ℝ | t ^ 2 + ‖w‖ ^ 2 < 1} :=
      (isOpen_lt ((continuous_pow 2).add continuous_const) continuous_const).measurableSet
    rw [← lintegral_indicator hmeas_w]
    refine lintegral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [g_u]
    by_cases ht : t ^ 2 + ‖w‖ ^ 2 < 1
    · have ht' : (t, w) ∈ (splitFirstCLE k).symm ⁻¹' B := by
        rw [mem_preimage, hsymm_eq, Metric.mem_ball, dist_zero_right]
        have hsq := norm_sq_cons t w
        have hnn :=
          norm_nonneg (WithLp.toLp 2 (Fin.cons t w.ofLp) : EuclideanSpace ℝ (Fin (k + 1)))
        nlinarith
      rw [Set.indicator_of_mem ht',
        Set.indicator_of_mem (show t ∈ {t : ℝ | t ^ 2 + ‖w‖ ^ 2 < 1} from ht), hsymm_eq]
    · have ht' : (t, w) ∉ (splitFirstCLE k).symm ⁻¹' B := by
        rw [mem_preimage, hsymm_eq, Metric.mem_ball, dist_zero_right]
        have hsq := norm_sq_cons t w
        have hnn :=
          norm_nonneg (WithLp.toLp 2 (Fin.cons t w.ofLp) : EuclideanSpace ℝ (Fin (k + 1)))
        nlinarith
      rw [Set.indicator_of_notMem ht',
        Set.indicator_of_notMem (show t ∉ {t : ℝ | t ^ 2 + ‖w‖ ^ 2 < 1} from ht)]
  simp_rw [hinner_rewrite]
  have hopen_set : IsOpen
      {p : (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin k)) × ℝ |
        p.2 ^ 2 + ‖p.1.2‖ ^ 2 < 1} :=
    isOpen_lt ((continuous_snd.pow 2).add
      ((continuous_snd.comp continuous_fst).norm.pow 2)) continuous_const
  have hcons_cont : Continuous
      (fun p : (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin k)) × ℝ ↦
        (WithLp.toLp 2 (Fin.cons p.2 p.1.2.ofLp) : EuclideanSpace ℝ (Fin (k + 1)))) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
      refine Fin.cases ?_ ?_ j
      · exact continuous_snd
      · intro i; exact (PiLp.continuous_apply 2 _ i).comp (continuous_snd.comp continuous_fst))
  let H : (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin k)) × ℝ → ℝ≥0∞ :=
    ({p : (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin k)) × ℝ |
      p.2 ^ 2 + ‖p.1.2‖ ^ 2 < 1}).indicator fun p ↦
      E₀.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞)
        (φ₁ p.1.1 + φ₂ (WithLp.toLp 2 (Fin.cons p.2 p.1.2.ofLp)))
  have hH_meas : Measurable H :=
    (((measurable_one : Measurable
      (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞)).indicator hE₀_meas).comp
      ((hφ₁_meas.comp (continuous_fst.comp continuous_fst).measurable).add
        (hφ₂_meas.comp hcons_cont.measurable))).indicator hopen_set.measurableSet
  have hinner_ind : ∀ (u : EuclideanSpace ℝ (Fin (k + 1))) (w : EuclideanSpace ℝ (Fin k)),
      ∫⁻ t in {t : ℝ | t ^ 2 + ‖w‖ ^ 2 < 1},
        E₀.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞)
          (φ₁ u + φ₂ (WithLp.toLp 2 (Fin.cons t w.ofLp))) ∂volume =
      ∫⁻ t : ℝ, H ((u, w), t) ∂volume := by
    intro u w
    have hmeas_w : MeasurableSet {t : ℝ | t ^ 2 + ‖w‖ ^ 2 < 1} :=
      (isOpen_lt ((continuous_pow 2).add continuous_const) continuous_const).measurableSet
    rw [← lintegral_indicator hmeas_w]
    refine lintegral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ^ 2 + ‖w‖ ^ 2 < 1 <;> simp [H, ht]
  simp_rw [hinner_ind]
  rw [lintegral_lintegral_swap (hH_meas.lintegral_prod_right'.aemeasurable)]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  by_cases hw : ‖w‖ ^ 2 < 1
  · have hback : ∫⁻ u in B, ∫⁻ t : ℝ, H ((u, w), t) ∂volume ∂volume =
        ∫⁻ u in B, ∫⁻ t in {t : ℝ | t ^ 2 + ‖w‖ ^ 2 < 1},
          E₀.indicator (1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞)
            (φ₁ u + φ₂ (WithLp.toLp 2 (Fin.cons t w.ofLp))) ∂volume ∂volume :=
      setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u _ ↦ (hinner_ind u w).symm
    rw [hback]
    exact slice_chart_sum_null hσ₂ hw hE₀_meas hE₀_vol
  · have hzero : ∀ u : EuclideanSpace ℝ (Fin (k + 1)), ∫⁻ t : ℝ, H ((u, w), t) ∂volume = 0 := by
      intro u
      have hemp_set : ∀ t : ℝ, ¬ (t ^ 2 + ‖w‖ ^ 2 < 1) := fun t ↦ by nlinarith [sq_nonneg t]
      simp [H, hemp_set]
    simp [hzero]

/-- **Two-fold convolution power of the spherical surface measure**: for every $d \ge 1$, the
convolution square $(\mathrm{unitSphereMeasure}\,d)^{\ast 2}$ is absolutely continuous with
respect to Lebesgue measure on $\mathbb{R}^{d+1}$. -/
theorem convolutionPower_two_unitSphereMeasure_absolutelyContinuous {d : ℕ} (hd : 1 ≤ d) :
    (unitSphereMeasure d).convolutionPower 2 ≪ volume := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d - 1, by omega⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, Measure.convolutionPower_succ, Measure.convolutionPower_one]
  let ν₁ : Measure (EuclideanSpace ℝ (Fin (k + 2))) :=
    (volume.restrict (Metric.ball 0 1)).map (hemisphereChart (k + 1) 1)
  let ν₂ : Measure (EuclideanSpace ℝ (Fin (k + 2))) :=
    (volume.restrict (Metric.ball 0 1)).map (hemisphereChart (k + 1) (-1))
  have hdom : unitSphereMeasure (k + 1) ≪ ν₁ + ν₂ :=
    unitSphereMeasure_absolutelyContinuous_hemisphereCharts (k + 1)
  refine (conv_absolutelyContinuous_of_absolutelyContinuous hdom hdom).trans ?_
  rw [Measure.add_conv, Measure.conv_add, Measure.conv_add]
  have h11 : ν₁ ∗ ν₁ ≪ volume := conv_hemisphereChart_absolutelyContinuous (Or.inl rfl)
  have h12 : ν₁ ∗ ν₂ ≪ volume := conv_hemisphereChart_absolutelyContinuous (Or.inr rfl)
  have h21 : ν₂ ∗ ν₁ ≪ volume := conv_hemisphereChart_absolutelyContinuous (Or.inl rfl)
  have h22 : ν₂ ∗ ν₂ ≪ volume := conv_hemisphereChart_absolutelyContinuous (Or.inr rfl)
  refine Measure.AbsolutelyContinuous.mk fun E _ hvol ↦ ?_
  simp [h11 hvol, h12 hvol, h21 hvol, h22 hvol]

/-- For every $d \ge 1$, the normalized surface measure `unitSphereMeasure d` on
$S^d \subset \mathbb{R}^{d+1}$ is universal for ergodic $(d+1)$-parameter multiflows. -/
theorem isUniversalMeasure_unitSphereMeasure {d : ℕ} (hd : 1 ≤ d) :
    IsUniversalMeasure.{u} (unitSphereMeasure d) :=
  isUniversalMeasure_of_convolutionPower (unitSphereMeasure d) (n := 2)
    (isUniversalMeasure_of_absolutelyContinuous _
      (convolutionPower_two_unitSphereMeasure_absolutelyContinuous hd))

end ConvolutionAbsoluteContinuity

/-! ### 4. Theorem 5: Expanding Spheres in $\mathbb{R}^{d+1}$ ($d \ge 1$) -/

section Theorem5

/-- **Theorem 5** (`arXiv:2605.12695v1`, lines 84–88 / 182–186): for every $d \ge 1$, every
sequence of sphere centers $c_j \in \mathbb{R}^{d+1}$, and every sequence of radii
$R_j \to +\infty$, the sequence of uniform surface probability measures on the spheres
$S(c_j, R_j) \subset \mathbb{R}^{d+1}$ is a universal measure sequence for ergodic
$(d+1)$-parameter flows. -/
theorem isUniversalMeasureSeq_sphereSurfaceMeasure {d : ℕ} (hd : 1 ≤ d)
    (c : ℕ → EuclideanSpace ℝ (Fin (d + 1))) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    IsUniversalMeasureSeq.{u, 0} (fun j ↦ sphereSurfaceMeasure d (c j) (R j)) := by
  have heq : (fun j ↦ sphereSurfaceMeasure d (c j) (R j)) =
      fun j ↦ ((unitSphereMeasure d).map (fun x ↦ R j • x)).map (c j + ·) :=
    funext fun j ↦ sphereSurfaceMeasure_eq_map_add_map_smul d (c j) (R j)
  rw [heq]
  exact ((isUniversalMeasure_iff_forall_seq.mp
    (isUniversalMeasure_unitSphereMeasure.{u} hd)).2 R hR).map_const_add c

/-- **Theorem 5** ($L^1(\mu)$ convergence form): for every $d \ge 1$, every ergodic
$\mu$-preserving $(d+1)$-parameter flow $T$ on a probability space $(X, \mu)$, every observable
$f \in L^1(\mu)$, and any sequence of spheres $S(c_j, R_j) \subset \mathbb{R}^{d+1}$ with
$R_j \to +\infty$, the uniform spherical averages of $f$ converge to $\int f\,\mathrm{d}\mu$ in
$L^1(\mu)$. -/
theorem tendsto_sphereSurfaceMeasure_l1 {d : ℕ} (hd : 1 ≤ d)
    (c : ℕ → EuclideanSpace ℝ (Fin (d + 1))) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : EuclideanSpace ℝ (Fin (d + 1)) → X → X)
    (hT : IsMeasurePreservingAddAction T μ) (herg : IsErgodicAddAction T μ)
    (f : X → ℝ) (hf : Integrable f μ) :
    Tendsto (fun j : ℕ ↦
      ∫ x, |addActionMeasureAvg (sphereSurfaceMeasure d (c j) (R j)) T f x - ∫ y, f y ∂μ| ∂μ)
      atTop (𝓝 0) :=
  (isUniversalMeasureSeq_sphereSurfaceMeasure hd c R hR).tendsto_l1 hT herg hf

/-- `eLpNorm`-$1$ convergence formulation of **Theorem 5** for expanding $d$-spheres in
$\mathbb{R}^{d+1}$. -/
theorem tendsto_sphereSurfaceMeasure_eLpNorm_one {d : ℕ} (hd : 1 ≤ d)
    (c : ℕ → EuclideanSpace ℝ (Fin (d + 1))) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : EuclideanSpace ℝ (Fin (d + 1)) → X → X)
    (hT : IsMeasurePreservingAddAction T μ) (herg : IsErgodicAddAction T μ)
    (f : X → ℝ) (hf : Integrable f μ) :
    Tendsto (fun j : ℕ ↦
      eLpNorm (fun x ↦ addActionMeasureAvg (sphereSurfaceMeasure d (c j) (R j)) T f x -
        ∫ y, f y ∂μ) 1 μ) atTop (𝓝 0) :=
  (isUniversalMeasureSeq_sphereSurfaceMeasure hd c R hR).tendsto_eLpNorm_one hT herg hf

/-- `ErgodicVAdd` formulation of **Theorem 5** for expanding $d$-spheres in
$\mathbb{R}^{d+1}$. -/
theorem tendsto_sphereSurfaceMeasure_vadd_l1 {d : ℕ} (hd : 1 ≤ d)
    (c : ℕ → EuclideanSpace ℝ (Fin (d + 1))) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    {X : Type u} [MeasurableSpace X] [AddAction (EuclideanSpace ℝ (Fin (d + 1))) X]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin (d + 1))) X] (μ : Measure X) [IsProbabilityMeasure μ]
    [ErgodicVAdd (EuclideanSpace ℝ (Fin (d + 1))) X μ] (f : X → ℝ) (hf : Integrable f μ) :
    Tendsto (fun j : ℕ ↦
      ∫ x, |addActionMeasureAvg (sphereSurfaceMeasure d (c j) (R j)) (fun g y ↦ g +ᵥ y) f x -
        ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0) :=
  (isUniversalMeasureSeq_sphereSurfaceMeasure hd c R hR).tendsto_vadd μ hf

end Theorem5

end Papers.arxiv_2605_12695
