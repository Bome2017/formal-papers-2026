module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Kishore Nori, "Adaptive
   anisotropic composite quadratures for residual minimisation in neural PDE approximations",
   arXiv:2605.00308, https://arxiv.org/abs/2605.00308. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00308.RelaxedPoisson
import PaperLib.NumericalAnalysis.Quadrature.TensorBox.Basic
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Linear Transport Boundary-Trapping and `H¹` Non-Coercivity Counterexamples

Formalization of two structural counterexamples on the 2D open unit disk $B_1 = B(0, 1)$
clarifying the Section 2 linear transport discussion in
`analysis.tex` (`lines 105–117`):

* `unitDiskOutwardNormal`, `isBoundaryOutwardNormal_unitDisk`, `rotVelocityField`,
  `transport_solenoidal_not_wellPosed_unitDisk`: for the $C^\infty$ divergence-free tangent
  rotation $\boldsymbol{\beta}(x_0, x_1) = (-x_1, x_0)$ on $B_1$, the inflow boundary vanishes
  ($\Gamma_- = \emptyset$), the weighted boundary $L^2$ space is subsingleton, and the nonzero
  constant function $1$ lies in the kernel of both `(advectionDerivativeL, tr)` (for every
  continuous linear trace operator `tr` on `AdvectionGraphSpace`) and `transportResidualH1Op`. Thus
  well-posedness of Section 2 requires a non-trapping / Friedrichs inflow hypothesis beyond bounded
  Lipschitz $\Omega$ and solenoidal $\boldsymbol{\beta}$.
* `unitVelocityE0`, `transportResidualH1Op_not_coercive_unitDisk`: even for the non-trapping
  constant solenoidal field $\boldsymbol{\beta} = e_0$ (with nonempty inflow boundary at
  $(-1, 0)$), the transverse polynomial modes $u_k(x) = x_1^{k^2}$ satisfy $\boldsymbol{\beta}
  \cdot \nabla u_k = 0$ and uniformly bounded inflow trace $\le \sqrt{\sigma(\partial B_1)}$ while
  $\|u_k\|_{W^{1,2}(B_1)} \to \infty$, proving `transportResidualH1Op` is not coercive or
  well-posed for any $\gamma$.

## Source correspondence

* `analysis.tex`, Section 2 (`lines 105–117`):
  `unitDiskOutwardNormal`, `isBoundaryOutwardNormal_unitDisk`, `rotVelocityField`,
  `transport_solenoidal_not_wellPosed_unitDisk`, `unitVelocityE0`,
  `transportResidualH1Op_not_coercive_unitDisk`.

## Formalization Notes

* `analysis.tex:105–117` (`arXiv:2605.00308`): presents the linear
  transport setting under bounded Lipschitz $\Omega$ and solenoidal $\boldsymbol{\beta}$ without
  a non-trapping / Friedrichs hypothesis; `transport_solenoidal_not_wellPosed_unitDisk` proves
  failure of uniqueness and well-posedness for `rotVelocityField` on `B(0, 1)`, and
  `transportResidualH1Op_not_coercive_unitDisk` proves failure of $H^1$ coercivity even under
  non-trapping $\boldsymbol{\beta} = e_0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_00308

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Outward unit normal field `n(x) = x` on `frontier (unitDiskOpens : Set E2)`. -/
def unitDiskOutwardNormal : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x

theorem unitDiskOutwardNormal_def :
    unitDiskOutwardNormal = fun x : EuclideanSpace ℝ (Fin 2) ↦ x := rfl

@[simp, grind =] theorem unitDiskOutwardNormal_apply (x : EuclideanSpace ℝ (Fin 2)) :
    unitDiskOutwardNormal x = x := rfl

/-- `unitDiskOutwardNormal` satisfies `IsBoundaryOutwardNormal` on `unitDiskOpens`. -/
theorem isBoundaryOutwardNormal_unitDisk :
    IsBoundaryOutwardNormal (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))
      unitDiskOutwardNormal := by
  rw [unitDiskOutwardNormal_def, unitDiskOpens_def]
  simpa using isBoundaryOutwardNormal_ball one_pos (0 : E2)

private def rotVelocityCLM : E2 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![-x 1, x 0]
      map_add' := fun x y ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

/-- Smooth divergence-free tangent rotational velocity `β(x₀, x₁) = (-x₁, x₀)` on `ℝ²`. -/
def rotVelocityField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 1, x 0]

theorem rotVelocityField_def :
    rotVelocityField = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-x 1, x 0] := rfl

@[simp, grind =] theorem rotVelocityField_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rotVelocityField x = WithLp.toLp 2 ![-x 1, x 0] := rfl

private lemma rotVelocityField_norm (x : E2) : ‖rotVelocityField x‖ = ‖x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rotVelocityField_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

private lemma rotVelocityField_inner_self (x : E2) :
    ⟪rotVelocityField x, unitDiskOutwardNormal x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp_rw [RCLike.inner_apply, conj_trivial]
  simp only [rotVelocityField_apply, unitDiskOutwardNormal_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem rotVelocityField_contDiff :
    ContDiffOn ℝ 1 rotVelocityField (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [show rotVelocityField = rotVelocityCLM from funext fun _ ↦ rfl]
  exact rotVelocityCLM.contDiff.contDiffOn

theorem rotVelocityField_bdd :
    ∃ C : ℝ, ∀ x ∈ (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))), ‖rotVelocityField x‖ ≤ C :=
  ⟨1, fun x hx ↦ by
    rw [rotVelocityField_norm]; exact (mem_ball_zero_iff.mp hx).le⟩

theorem rotVelocityField_solenoidal : IsSolenoidalOn unitDiskOpens rotVelocityField :=
  isSolenoidalOn_of_trace_fderiv_eq_zero rotVelocityField_contDiff fun x _ ↦ by
    have hfd : fderiv ℝ rotVelocityField x = rotVelocityCLM := by
      rw [show rotVelocityField = rotVelocityCLM from funext fun _ ↦ rfl]
      exact rotVelocityCLM.hasFDerivAt.fderiv
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [hfd, LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_two]
    change ⟪b 0, rotVelocityCLM (b 0)⟫_ℝ + ⟪b 1, rotVelocityCLM (b 1)⟫_ℝ = 0
    simp [PiLp.inner_apply, rotVelocityCLM, b]

theorem rotVelocityField_outward_bdd :
    ∃ C : ℝ, ∀ x ∈ frontier (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))),
      |⟪rotVelocityField x, unitDiskOutwardNormal x⟫_ℝ| ≤ C :=
  ⟨0, fun x _ ↦ by rw [rotVelocityField_inner_self, abs_zero]⟩

/-- **Counterexample to `analysis.tex:105–117` without a non-trapping hypothesis**: for the smooth
solenoidal rotation `rotVelocityField` on `unitDiskOpens`, `Γ_- = ∅`, the weighted boundary `L²`
space vanishes (`Subsingleton`), constant `1 ≠ 0` lies in the kernel of `(advectionDerivativeL,
tr)` for every continuous linear trace `tr` on `AdvectionGraphSpace` and of `transportResidualH1Op`,
and neither operator satisfies `IsWellPosedResidualOp` for any `γ`. -/
theorem transport_solenoidal_not_wellPosed_unitDisk :
    inflowBoundary unitDiskOpens rotVelocityField unitDiskOutwardNormal = ∅ ∧
      inflowSurfaceMeasure unitDiskOpens rotVelocityField unitDiskOutwardNormal = 0 ∧
      Subsingleton (Lp ℝ 2
        (inflowSurfaceMeasure unitDiskOpens rotVelocityField unitDiskOutwardNormal)) ∧
      (∃ u : AdvectionGraphSpace unitDiskOpens rotVelocityField, u ≠ 0 ∧
        advectionDerivativeL unitDiskOpens rotVelocityField u = 0 ∧
        ∀ (tr : AdvectionGraphSpace unitDiskOpens rotVelocityField →L[ℝ] Lp ℝ 2
          (inflowSurfaceMeasure unitDiskOpens rotVelocityField unitDiskOutwardNormal)) (γ : ℝ),
          weightedProdResidualOp (advectionDerivativeL unitDiskOpens rotVelocityField) tr γ u = 0 ∧
          ¬ ∃ C_T α : ℝ, IsWellPosedResidualOp (weightedProdResidualOp
            (advectionDerivativeL unitDiskOpens rotVelocityField) tr γ) C_T α) ∧
      (∀ γ : ℝ, (∃ u : W1p volume unitDiskOpens 2, u ≠ 0 ∧
          transportResidualH1Op zero_lt_two isBoundedLipschitzDomain_unitDisk rotVelocityField
            unitDiskOutwardNormal rotVelocityField_contDiff rotVelocityField_bdd
            rotVelocityField_solenoidal rotVelocityField_outward_bdd γ u = 0) ∧
        ¬ ∃ C_T α : ℝ, IsWellPosedResidualOp (transportResidualH1Op zero_lt_two
          isBoundedLipschitzDomain_unitDisk rotVelocityField unitDiskOutwardNormal
          rotVelocityField_contDiff rotVelocityField_bdd rotVelocityField_solenoidal
          rotVelocityField_outward_bdd γ) C_T α) := by
  let S := (unitDiskOpens : Set E2)
  let μ := volume.restrict S
  let ν := inflowSurfaceMeasure unitDiskOpens rotVelocityField unitDiskOutwardNormal
  have hGamma : inflowBoundary unitDiskOpens rotVelocityField unitDiskOutwardNormal = ∅ := by
    ext x; rw [mem_inflowBoundary_iff, rotVelocityField_inner_self]; simp
  have hnu0 : ν = 0 := by
    have hzero : (fun x ↦ ENNReal.ofReal
        (if ⟪rotVelocityField x, unitDiskOutwardNormal x⟫_ℝ < 0 then
          |⟪rotVelocityField x, unitDiskOutwardNormal x⟫_ℝ| else 0)) = 0 := by
      ext x
      rw [rotVelocityField_inner_self x]
      simp
    change (euclideanSurfaceMeasure S).withDensity (fun x ↦ ENNReal.ofReal
      (if ⟪rotVelocityField x, unitDiskOutwardNormal x⟫_ℝ < 0 then
        |⟪rotVelocityField x, unitDiskOutwardNormal x⟫_ℝ| else 0)) = 0
    rw [hzero, withDensity_zero]
  have hsub : Subsingleton (Lp ℝ 2 ν) :=
    ⟨fun f g ↦ Lp.ext (ae_iff.mpr
      ((congrArg (fun m : Measure E2 ↦ m {a | ¬ (f : E2 → ℝ) a = g a}) hnu0).trans (by simp)))⟩
  have hfin : volume S < ⊤ := measure_ball_lt_top
  let u₁ : W1p volume unitDiskOpens 2 := constW1p hfin 1
  have hne_ae : (ae μ).NeBot := ae_neBot.mpr (by
    rw [ne_eq, Measure.restrict_eq_zero]
    exact (unitDiskOpens.isOpen.measure_pos volume ⟨0, mem_ball_self one_pos⟩).ne')
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ by
    have hv := congrArg W1p.valueL h
    rw [map_zero, W1p.valueL_apply] at hv
    have h10 : (fun _ : E2 ↦ (1 : ℝ)) =ᵐ[μ] 0 :=
      (value_constW1p_ae hfin 1).symm.trans (hv ▸ Lp.coeFn_zero ℝ 2 μ)
    obtain ⟨_, hx⟩ := h10.exists
    norm_num at hx
  let u_gr : AdvectionGraphSpace unitDiskOpens rotVelocityField := advectionOfW1pL unitDiskOpens
    rotVelocityField rotVelocityField_contDiff rotVelocityField_bdd rotVelocityField_solenoidal u₁
  have hu_gr_ne : u_gr ≠ 0 := fun h ↦ by
    have hv := congrArg (advectionValueL unitDiskOpens rotVelocityField) h
    rw [map_zero] at hv
    have h10 : (fun _ : E2 ↦ (1 : ℝ)) =ᵐ[μ] 0 := by
      filter_upwards [value_constW1p_ae hfin 1, Lp.coeFn_zero ℝ 2 μ] with x h1 h0
      have hx_val : W1p.value u₁ x = (0 : Lp ℝ 2 μ) x := by
        have := congrArg (fun f : Lp ℝ 2 μ ↦ f x) hv
        simpa [u_gr, advectionValueL_apply, advectionOfW1pL_apply] using this
      rw [← h1, hx_val, h0, Pi.zero_apply]
    obtain ⟨_, hx⟩ := h10.exists
    norm_num at hx
  have hadv0 : advectionDerivativeL unitDiskOpens rotVelocityField u_gr = 0 := Lp.ext <| by
    filter_upwards [advectionDerivativeL_advectionOfW1pL_ae unitDiskOpens rotVelocityField
        rotVelocityField_contDiff rotVelocityField_bdd rotVelocityField_solenoidal u₁,
      Lp.coeFn_zero ℝ 2 μ, Lp.coeFn_zero E2 2 μ] with x hx hz0 hg0
    rw [hx, gradient_constW1p, hg0, Pi.zero_apply, inner_zero_right, hz0, Pi.zero_apply]
  refine ⟨hGamma, hnu0, hsub, ⟨u_gr, hu_gr_ne, hadv0, fun tr γ ↦ ?_⟩, fun γ ↦ ?_⟩
  · have htr0 : tr u_gr = 0 := @Subsingleton.elim _ hsub (tr u_gr) 0
    have hw0 : weightedProdResidualOp (advectionDerivativeL unitDiskOpens rotVelocityField)
        tr γ u_gr = 0 := by
      refine (WithLp.ext_iff _).mpr (Prod.ext ?_ ?_)
      · exact hadv0
      · change Real.sqrt γ • tr u_gr = 0
        rw [htr0, smul_zero]
    refine ⟨hw0, ?_⟩
    rintro ⟨C_T, α, hwp⟩
    have hcoer := hwp.le_norm_apply u_gr
    rw [hw0, norm_zero] at hcoer
    exact (mul_pos hwp.lower_pos (norm_pos_iff.mpr hu_gr_ne)).not_ge hcoer
  · have htr0 : inflowTraceOfW1pL zero_lt_two isBoundedLipschitzDomain_unitDisk rotVelocityField
        unitDiskOutwardNormal rotVelocityField_outward_bdd u₁ = 0 :=
      @Subsingleton.elim _ hsub _ 0
    have hw0 : transportResidualH1Op zero_lt_two isBoundedLipschitzDomain_unitDisk rotVelocityField
        unitDiskOutwardNormal rotVelocityField_contDiff rotVelocityField_bdd
        rotVelocityField_solenoidal rotVelocityField_outward_bdd γ u₁ = 0 := by
      refine (WithLp.ext_iff _).mpr (Prod.ext ?_ ?_)
      · exact hadv0
      · change Real.sqrt γ • inflowTraceOfW1pL zero_lt_two isBoundedLipschitzDomain_unitDisk
          rotVelocityField unitDiskOutwardNormal rotVelocityField_outward_bdd u₁ = 0
        rw [htr0, smul_zero]
    refine ⟨⟨u₁, hu₁_ne, hw0⟩, ?_⟩
    rintro ⟨C_T, α, hwp⟩
    have hcoer := hwp.le_norm_apply u₁
    rw [hw0, norm_zero] at hcoer
    exact (mul_pos hwp.lower_pos (norm_pos_iff.mpr hu₁_ne)).not_ge hcoer

/-- Constant non-trapping unit velocity `β = e₀` on `EuclideanSpace ℝ (Fin 2)`. -/
def unitVelocityE0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![1, 0]

theorem unitVelocityE0_def :
    unitVelocityE0 = fun _ : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![1, 0] := rfl

@[simp, grind =] theorem unitVelocityE0_apply (x : EuclideanSpace ℝ (Fin 2)) :
    unitVelocityE0 x = WithLp.toLp 2 ![1, 0] := rfl

theorem unitVelocityE0_contDiff :
    ContDiffOn ℝ 1 unitVelocityE0 (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) :=
  contDiffOn_const

theorem unitVelocityE0_bdd :
    ∃ C : ℝ, ∀ x ∈ (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))), ‖unitVelocityE0 x‖ ≤ C :=
  ⟨1, fun _ _ ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [unitVelocityE0_apply]⟩

theorem unitVelocityE0_solenoidal : IsSolenoidalOn unitDiskOpens unitVelocityE0 :=
  isSolenoidalOn_of_trace_fderiv_eq_zero unitVelocityE0_contDiff fun x _ ↦ by
    have hfd : fderiv ℝ unitVelocityE0 x = 0 :=
      (hasFDerivAt_const (WithLp.toLp 2 ![1, 0]) x).fderiv
    rw [hfd]; simp

theorem unitVelocityE0_outward_bdd :
    ∃ C : ℝ, ∀ x ∈ frontier (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))),
      |⟪unitVelocityE0 x, unitDiskOutwardNormal x⟫_ℝ| ≤ C :=
  ⟨1, fun x hx ↦ (abs_real_inner_le_norm (unitVelocityE0 x) (unitDiskOutwardNormal x)).trans <| by
    have h1 : ‖unitVelocityE0 x‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [unitVelocityE0_apply]
    have h2 : ‖unitDiskOutwardNormal x‖ = 1 := by
      rw [unitDiskOutwardNormal_apply]
      rwa [unitDiskOpens_def, frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hx
    rw [h1, h2, mul_one]⟩

private lemma bernoulli_ge_one_sub_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * t ≤ (1 - t) ^ m
  | 0 => by simp
  | m + 1 => by
      have hrem : 1 - ((m + 1 : ℕ) : ℝ) * t ≤ (1 - (m : ℝ) * t) * (1 - t) := by
        push_cast; nlinarith [sq_nonneg t, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg t)]
      exact hrem.trans ((mul_le_mul_of_nonneg_right (bernoulli_ge_one_sub_mul ht0 ht1 m)
        (sub_nonneg.mpr ht1)).trans_eq (pow_succ _ _).symm)

private lemma norm_pair_le_snd_of_fst_eq_zero_tc {Y₁ Y₂ : Type*} [NormedAddCommGroup Y₁]
    [NormedAddCommGroup Y₂] {a : Y₁} {b : Y₂} (ha : a = 0) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖b‖ :=
  le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [ha]) (norm_nonneg b)

private lemma inflow_le_euclidean_unitVelocityE0 :
    inflowSurfaceMeasure unitDiskOpens unitVelocityE0 unitDiskOutwardNormal ≤
      euclideanSurfaceMeasure (unitDiskOpens : Set E2) :=
  Measure.le_iff.mpr fun s hs ↦ by
    rw [inflowSurfaceMeasure_def, withDensity_apply _ hs, ← setLIntegral_one]
    refine setLIntegral_mono_ae' hs ?_
    filter_upwards [ae_mem_frontier_euclideanSurfaceMeasure unitDiskOpens] with x hx _
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    split_ifs
    · refine (abs_real_inner_le_norm (unitVelocityE0 x) (unitDiskOutwardNormal x)).trans ?_
      have h1 : ‖unitVelocityE0 x‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [unitVelocityE0_apply]
      have h2 : ‖unitDiskOutwardNormal x‖ = 1 := by
        rw [unitDiskOutwardNormal_apply]
        rwa [unitDiskOpens_def, frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hx
      rw [h1, h2, mul_one]
    · exact zero_le_one

private lemma unitVelocityE0_mode_grad_lower (k : ℕ) (hk : 1 ≤ k) :
    let S := (unitDiskOpens : Set E2)
    let f : E2 → ℝ := fun x ↦ (x 1) ^ (k ^ 2)
    (9 / 256 : ℝ) * (k : ℝ) ≤ ∫ x in S, ‖∇ f x‖ ^ 2 := by
  intro S f
  let n : ℕ := k ^ 2
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hn_pos_nat : 1 ≤ n := one_le_pow₀ hk
  have hn_pos : (0 : ℝ) < n := by positivity
  have hf_fderiv : ∀ x : E2, fderiv ℝ f x =
      ((n : ℝ) * (x 1) ^ (n - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 := fun x ↦ by
    have hfd := (hasDerivAt_pow n (x 1)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
    exact hfd.fderiv
  have hf_grad : ∀ x : E2, ∇ f x =
      ((n : ℝ) * (x 1) ^ (n - 1)) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := fun x ↦ by
    apply (InnerProductSpace.toDual ℝ E2).injective
    rw [toDual_gradient, hf_fderiv x]
    ext v
    simp only [smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      EuclideanSpace.basisFun_inner, mul_assoc]
    rfl
  let a₀ : Fin 2 → ℝ := ![-(1 / (4 * (k : ℝ))), 1 - 1 / (4 * (k : ℝ) ^ 2)]
  let b₀ : Fin 2 → ℝ := ![1 / (4 * (k : ℝ)), 1 - 1 / (8 * (k : ℝ) ^ 2)]
  let B : Set E2 := (FiniteElement.openBox a₀ b₀ : Set E2)
  have hab : ∀ i : Fin 2, a₀ i ≤ b₀ i := Fin.forall_fin_two.mpr
    ⟨by
      simp only [a₀, b₀, Matrix.cons_val_zero]
      have hp : (0 : ℝ) < 1 / (4 * (k : ℝ)) := by positivity
      linarith only [hp],
     by
      simp only [a₀, b₀, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h84 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (4 * (k : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hk_pos])
      linarith only [h84]⟩
  have hB_sub : B ⊆ S := fun x hx ↦ by
    rw [show B = (FiniteElement.openBox a₀ b₀ : Set E2) from rfl,
      SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hx
    have hx0 := hx 0; have hx1 := hx 1
    simp only [a₀, b₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      at hx0 hx1
    change x ∈ ball (0 : E2) 1
    rw [mem_ball_zero_iff]
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, one_pow]
    have hx0_sq : x 0 ^ 2 < (1 / (4 * (k : ℝ))) ^ 2 :=
      sq_lt_sq' (by linarith only [hx0.1]) hx0.2
    have h4k_le : 1 / (4 * (k : ℝ) ^ 2) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num)
        (by have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1; linarith only [hk2])
    have hx1_nn : 0 ≤ x 1 := by linarith only [hx1.1, h4k_le]
    have hx1_lt : x 1 < 1 - 1 / (8 * (k : ℝ) ^ 2) := hx1.2
    have h8k_le : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num)
        (by have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1; linarith only [hk2])
    have hx1_sq : x 1 ^ 2 < (1 - 1 / (8 * (k : ℝ) ^ 2)) ^ 2 :=
      sq_lt_sq' (by linarith only [hx1_nn, h8k_le]) hx1_lt
    have hgap : (1 / (4 * (k : ℝ))) ^ 2 + (1 - 1 / (8 * (k : ℝ) ^ 2)) ^ 2 =
        1 - (12 * (k : ℝ) ^ 2 - 1) / (64 * (k : ℝ) ^ 4) := by
      have hk2 : (k : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hk_pos.ne'
      have hk4 : (k : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 hk_pos.ne'
      field_simp [hk_pos.ne', hk2, hk4]; ring
    have hgap_pos : 0 < (12 * (k : ℝ) ^ 2 - 1) / (64 * (k : ℝ) ^ 4) :=
      div_pos (by nlinarith only [hk1]) (by positivity)
    linarith only [hx0_sq, hx1_sq, hgap, hgap_pos]
  have hB_meas : MeasurableSet B := (FiniteElement.openBox a₀ b₀).isOpen.measurableSet
  have hB_fin : volume B < ⊤ := (FiniteElement.volume_openBox_ne_top a₀ b₀).lt_top
  have hvol_B : (volume B).toReal = 1 / (16 * (k : ℝ) ^ 3) := by
    rw [show B = _ from rfl, FiniteElement.volume_openBox_of_le hab, Fin.prod_univ_two,
      ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr (hab 0)) (sub_nonneg.mpr (hab 1)))]
    simp only [a₀, b₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hd0 : (1 : ℝ) / (4 * (k : ℝ)) - -(1 / (4 * (k : ℝ))) = 1 / (2 * (k : ℝ)) := by ring
    have hd1 : (1 : ℝ) - 1 / (8 * (k : ℝ) ^ 2) - (1 - 1 / (4 * (k : ℝ) ^ 2)) =
        1 / (8 * (k : ℝ) ^ 2) := by ring
    rw [hd0, hd1]
    ring
  have hgrad_int : IntegrableOn (fun x : E2 ↦ ‖∇ f x‖ ^ 2) S volume := by
    have hcont : Continuous fun x : E2 ↦ ‖∇ f x‖ ^ 2 := by
      have heq : (fun x : E2 ↦ ‖∇ f x‖ ^ 2) = fun x : E2 ↦ ((n : ℝ) * (x 1) ^ (n - 1)) ^ 2 := by
        ext x
        rw [hf_grad x, norm_smul, Real.norm_eq_abs,
          (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 1, mul_one, sq_abs]
      rw [heq]
      exact (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.pow
        (n - 1))).pow 2
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      (ball_subset_closedBall : ball (0 : E2) 1 ⊆ closedBall 0 1)
  have hpt : ∀ x ∈ B, (9 / 16 : ℝ) * (k : ℝ) ^ 4 ≤ ‖∇ f x‖ ^ 2 := by
    intro x hx
    rw [show B = (FiniteElement.openBox a₀ b₀ : Set E2) from rfl,
      SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hx
    have hx1 := hx 1
    simp only [a₀, b₀, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx1
    let t : ℝ := 1 / (4 * (k : ℝ) ^ 2)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      dsimp [t]; rw [div_le_one (by positivity)]; nlinarith only [hk1]
    have hr_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hbern : (3 / 4 : ℝ) ≤ (1 - t) ^ n := by
      have hb := bernoulli_ge_one_sub_mul ht0 ht1 n
      have hn_cast : (n : ℝ) = (k : ℝ) ^ 2 := by simp [n]
      have hnt : (n : ℝ) * t = 1 / 4 := by
        dsimp [t]; rw [hn_cast]
        calc (k : ℝ) ^ 2 * (1 / (4 * (k : ℝ) ^ 2)) = (1 / 4) * ((k : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
              ring
          _ = 1 / 4 := by rw [div_self (pow_ne_zero 2 hk_pos.ne'), mul_one]
      linarith only [hb, hnt]
    have hpow_le : (1 - t) ^ n ≤ (1 - t) ^ (n - 1) := by
      have := mul_le_mul_of_nonneg_left (sub_le_self 1 ht0)
        (pow_nonneg hr_nn (n - 1))
      rwa [mul_one, ← pow_succ, Nat.sub_add_cancel hn_pos_nat] at this
    have hx1_pow : (3 / 4 : ℝ) ≤ (x 1) ^ (n - 1) :=
      hbern.trans (hpow_le.trans (pow_le_pow_left₀ hr_nn hx1.1.le (n - 1)))
    have hn_cast : (n : ℝ) = (k : ℝ) ^ 2 := by simp [n]
    have hlin : (3 / 4 : ℝ) * (k : ℝ) ^ 2 ≤ (n : ℝ) * (x 1) ^ (n - 1) := by
      rw [hn_cast]; nlinarith only [hx1_pow, hk_pos]
    rw [hf_grad x, norm_smul, Real.norm_eq_abs,
      (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 1, mul_one, sq_abs]
    have hsq := pow_le_pow_left₀ (by positivity) hlin 2
    have hsq_eq : ((3 / 4 : ℝ) * (k : ℝ) ^ 2) ^ 2 = (9 / 16 : ℝ) * (k : ℝ) ^ 4 := by ring
    linarith only [hsq, hsq_eq]
  have hconst : ∫ _ in B, (9 / 16 : ℝ) * (k : ℝ) ^ 4 = (9 / 256 : ℝ) * (k : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_B]
    calc (1 / (16 * (k : ℝ) ^ 3)) * ((9 / 16 : ℝ) * (k : ℝ) ^ 4)
        = (9 / 256 : ℝ) * ((k : ℝ) ^ 3 / (k : ℝ) ^ 3) * (k : ℝ) := by ring
      _ = (9 / 256 : ℝ) * (k : ℝ) := by
          rw [div_self (pow_ne_zero 3 hk_pos.ne'), mul_one]
  calc (9 / 256 : ℝ) * (k : ℝ)
      = ∫ _ in B, (9 / 16 : ℝ) * (k : ℝ) ^ 4 := hconst.symm
    _ ≤ ∫ x in B, ‖∇ f x‖ ^ 2 := setIntegral_mono_on (integrableOn_const hB_fin.ne)
        (hgrad_int.mono_set hB_sub) hB_meas hpt
    _ ≤ ∫ x in S, ‖∇ f x‖ ^ 2 := setIntegral_mono_set hgrad_int
        (ae_of_all _ fun _ ↦ sq_nonneg _) hB_sub.eventuallySubset

private lemma unitVelocityE0_mode (k : ℕ) (hk : 1 ≤ k) :
    let σ := euclideanSurfaceMeasure (unitDiskOpens : Set E2)
    ∃ u : W1p volume unitDiskOpens 2,
      advectionDerivativeL unitDiskOpens unitVelocityE0 (advectionOfW1pL unitDiskOpens
        unitVelocityE0 unitVelocityE0_contDiff unitVelocityE0_bdd unitVelocityE0_solenoidal u) = 0 ∧
      ‖inflowTraceOfW1pL zero_lt_two isBoundedLipschitzDomain_unitDisk unitVelocityE0
        unitDiskOutwardNormal unitVelocityE0_outward_bdd u‖ ≤ Real.sqrt (σ Set.univ).toReal ∧
      Real.sqrt ((9 / 256 : ℝ) * (k : ℝ)) ≤ ‖u‖ := by
  intro σ
  let S := (unitDiskOpens : Set E2)
  let μ := volume.restrict S
  let ν := inflowSurfaceMeasure unitDiskOpens unitVelocityE0 unitDiskOutwardNormal
  have hle_σ : ν ≤ σ := inflow_le_euclidean_unitVelocityE0
  have hσ_fin : IsFiniteMeasure σ :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain
      isBoundedLipschitzDomain_unitDisk
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_of_le σ hle_σ
  let n : ℕ := k ^ 2
  let f : E2 → ℝ := fun x ↦ (x 1) ^ n
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff (n := (⊤ : ℕ∞))).pow n
  have hf_fderiv : ∀ x : E2, fderiv ℝ f x =
      ((n : ℝ) * (x 1) ^ (n - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 := fun x ↦ by
    have hfd := (hasDerivAt_pow n (x 1)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
    exact hfd.fderiv
  have hf_grad : ∀ x : E2, ∇ f x =
      ((n : ℝ) * (x 1) ^ (n - 1)) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := fun x ↦ by
    apply (InnerProductSpace.toDual ℝ E2).injective
    rw [toDual_gradient, hf_fderiv x]
    ext v
    simp only [smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      EuclideanSpace.basisFun_inner, mul_assoc]
    rfl
  obtain ⟨u, hu_val, hu_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := unitDiskOpens) (p := 2) isOpen_univ
    ((hf_cd.contDiffOn).of_le (WithTop.coe_le_coe.mpr le_top)) (isCompact_closedBall 0 1)
    (ball_subset_closedBall : ball (0 : E2) 1 ⊆ closedBall 0 1) (subset_univ _)
  have hadv0 : advectionDerivativeL unitDiskOpens unitVelocityE0 (advectionOfW1pL unitDiskOpens
      unitVelocityE0 unitVelocityE0_contDiff unitVelocityE0_bdd unitVelocityE0_solenoidal u) =
      0 := Lp.ext <| by
    filter_upwards [advectionDerivativeL_advectionOfW1pL_ae unitDiskOpens unitVelocityE0
        unitVelocityE0_contDiff unitVelocityE0_bdd unitVelocityE0_solenoidal u, hu_grad,
      Lp.coeFn_zero ℝ 2 μ] with x hx1 hxg hx0
    rw [hx1, hxg, hf_grad x, real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
    simp_rw [RCLike.inner_apply, conj_trivial]
    simp only [Fin.isValue, EuclideanSpace.basisFun_apply, ne_eq, zero_ne_one, not_false_eq_true,
      PiLp.single_eq_of_ne, unitVelocityE0_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      Matrix.cons_val_zero, mul_one, PiLp.single_eq_same, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, ZeroMemClass.coe_zero]
    exact hx0.symm
  have htr_le : ‖inflowTraceOfW1pL zero_lt_two isBoundedLipschitzDomain_unitDisk unitVelocityE0
      unitDiskOutwardNormal unitVelocityE0_outward_bdd u‖ ≤ Real.sqrt (σ Set.univ).toReal := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [← Lp.integral_norm_sq_eq_norm_sq, Real.sq_sqrt ENNReal.toReal_nonneg]
    have htr_ae := (inflowTraceOfW1pL_ae zero_lt_two isBoundedLipschitzDomain_unitDisk
      unitVelocityE0 unitDiskOutwardNormal unitVelocityE0_outward_bdd u).trans
      ((withDensity_absolutelyContinuous _ _).ae_eq
        (frontierTraceEuclidL_ae_eq_of_continuousOn zero_lt_two
          isBoundedLipschitzDomain_unitDisk hf_cd.continuous.continuousOn hu_val))
    have hle_int : ∫ x, ‖inflowTraceOfW1pL zero_lt_two isBoundedLipschitzDomain_unitDisk
        unitVelocityE0 unitDiskOutwardNormal unitVelocityE0_outward_bdd u x‖ ^ 2 ∂ν ≤
        ∫ _ : E2, (1 : ℝ) ∂ν := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
        (integrable_const (1 : ℝ)) ?_
      filter_upwards [htr_ae, ae_mono hle_σ (ae_mem_frontier_euclideanSurfaceMeasure
        unitDiskOpens)] with x hx1 hxfr
      have hx_fr : x ∈ frontier (ball (0 : E2) 1) := hxfr
      rw [frontier_ball (0 : E2) one_ne_zero, mem_sphere_zero_iff_norm] at hx_fr
      rw [hx1, Real.norm_eq_abs, sq_abs]
      have hx1_le : |x 1| ≤ 1 := (PiLp.norm_apply_le x 1).trans_eq hx_fr
      have hf_le : |f x| ≤ 1 := by
        dsimp only [f]; rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) hx1_le n).trans_eq (one_pow n)
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hf_le 2
    have hν_le : (ν Set.univ).toReal ≤ (σ Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top σ Set.univ) (hle_σ Set.univ)
    have hrhs_int : ∫ _ : E2, (1 : ℝ) ∂ν = (ν Set.univ).toReal := by
      rw [integral_const, smul_eq_mul, mul_one, Measure.real_def]
    exact (hle_int.trans_eq hrhs_int).trans hν_le
  have hnorm_u : Real.sqrt ((9 / 256 : ℝ) * (k : ℝ)) ≤ ‖u‖ := by
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg u, ?_⟩
    have hgrad_norm_sq : ‖W1p.gradient u‖ ^ 2 = ∫ x in S, ‖∇ f x‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hu_grad] with x hxg; rw [hxg]
    have hint_ge := unitVelocityE0_mode_grad_lower k hk
    have hu_ge := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
    linarith only [hint_ge, hgrad_norm_sq, hu_ge, sq_nonneg ‖W1p.value u‖]
  exact ⟨u, hadv0, htr_le, hnorm_u⟩

/-- **Non-trapping `H¹(Ω)` transport operator fails coercivity on `unitDiskOpens`**: for the
constant solenoidal velocity `unitVelocityE0 = (1, 0)` (which has nonempty inflow boundary at
`(-1, 0)`), the transverse polynomial modes `u_k(x) = x₁^{k²}` satisfy `β · ∇ u_k = 0` and
uniformly bounded inflow trace `≤ √σ(∂B₁)`, while `‖u_k‖_{W^{1,2}} → ∞`, so
`transportResidualH1Op` is non-coercive and not `IsWellPosedResidualOp` for any `γ`. -/
theorem transportResidualH1Op_not_coercive_unitDisk :
    (inflowBoundary unitDiskOpens unitVelocityE0 unitDiskOutwardNormal).Nonempty ∧
      ∀ γ : ℝ,
        (¬ ∃ α : ℝ, 0 < α ∧ ∀ u : W1p volume unitDiskOpens 2,
          α * ‖u‖ ≤ ‖transportResidualH1Op zero_lt_two isBoundedLipschitzDomain_unitDisk
            unitVelocityE0 unitDiskOutwardNormal unitVelocityE0_contDiff unitVelocityE0_bdd
            unitVelocityE0_solenoidal unitVelocityE0_outward_bdd γ u‖) ∧
        ¬ ∃ C_T α : ℝ, IsWellPosedResidualOp (transportResidualH1Op zero_lt_two
          isBoundedLipschitzDomain_unitDisk unitVelocityE0 unitDiskOutwardNormal
          unitVelocityE0_contDiff unitVelocityE0_bdd unitVelocityE0_solenoidal
          unitVelocityE0_outward_bdd γ) C_T α := by
  let S := (unitDiskOpens : Set E2)
  let μ := volume.restrict S
  let σ := euclideanSurfaceMeasure S
  have hne_inflow :
      (inflowBoundary unitDiskOpens unitVelocityE0 unitDiskOutwardNormal).Nonempty := by
    refine ⟨WithLp.toLp 2 ![-1, 0], (mem_inflowBoundary_iff _ _ _ _).mpr ⟨?_, ?_⟩⟩
    · rw [unitDiskOpens_def, frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm,
        EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp_rw [RCLike.inner_apply, conj_trivial]; norm_num [unitVelocityE0_apply]
  let M₀ : ℝ := Real.sqrt (σ Set.univ).toReal
  refine ⟨hne_inflow, fun γ ↦ ?_⟩
  have hnot_coer : ¬ ∃ α : ℝ, 0 < α ∧ ∀ u : W1p volume unitDiskOpens 2,
      α * ‖u‖ ≤ ‖transportResidualH1Op zero_lt_two isBoundedLipschitzDomain_unitDisk unitVelocityE0
        unitDiskOutwardNormal unitVelocityE0_contDiff unitVelocityE0_bdd unitVelocityE0_solenoidal
        unitVelocityE0_outward_bdd γ u‖ := by
    rintro ⟨α, hα, hcoer⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ((256 / 9 : ℝ) * ((|Real.sqrt γ| * M₀ / α) ^ 2 + 1))
    let k' := max k 1
    obtain ⟨u, hadv0, htr_le, hnorm_u⟩ := unitVelocityE0_mode k' (le_max_right _ _)
    have hnorm_op : ‖transportResidualH1Op zero_lt_two isBoundedLipschitzDomain_unitDisk
        unitVelocityE0 unitDiskOutwardNormal unitVelocityE0_contDiff unitVelocityE0_bdd
        unitVelocityE0_solenoidal unitVelocityE0_outward_bdd γ u‖ ≤ |Real.sqrt γ| * M₀ := by
      have happ : transportResidualH1Op zero_lt_two isBoundedLipschitzDomain_unitDisk unitVelocityE0
          unitDiskOutwardNormal unitVelocityE0_contDiff unitVelocityE0_bdd unitVelocityE0_solenoidal
          unitVelocityE0_outward_bdd γ u = WithLp.toLp 2 ((0 : Lp ℝ 2 μ),
          Real.sqrt γ • inflowTraceOfW1pL zero_lt_two isBoundedLipschitzDomain_unitDisk
            unitVelocityE0 unitDiskOutwardNormal unitVelocityE0_outward_bdd u) := by
        rw [transportResidualH1Op_apply, hadv0]
      rw [happ]
      exact (norm_pair_le_snd_of_fst_eq_zero_tc rfl).trans
        (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left htr_le (abs_nonneg _))
    have hle_ratio : ‖u‖ ≤ |Real.sqrt γ| * M₀ / α :=
      (le_div_iff₀' hα).mpr ((hcoer u).trans hnorm_op)
    have hsq : (9 / 256 : ℝ) * (k' : ℝ) ≤ (|Real.sqrt γ| * M₀ / α) ^ 2 := by
      have hsq_u := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hnorm_u.trans hle_ratio) 2
      have hpos_k : 0 ≤ (9 / 256 : ℝ) * (k' : ℝ) := by positivity
      rwa [Real.sq_sqrt hpos_k] at hsq_u
    have hk_le : (k : ℝ) ≤ (k' : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    nlinarith
  refine ⟨hnot_coer, ?_⟩
  rintro ⟨C_T, α, hwp⟩
  exact hnot_coer ⟨α, hwp.lower_pos, hwp.le_norm_apply⟩

end Papers.arxiv_2605_00308
