module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Kun Xu, "Wave-Particle
   Decomposition for Kinetic Equations I: Theory and Numerics", arXiv:2606.26915 (v1),
   https://arxiv.org/abs/2606.26915v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Basic
public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz

/-!
# Wave-Particle Decomposition: Characteristic Kernel, Wave, and Particle Equations

Formalizes Section 2.1–2.3 of Liu and Xu (`arXiv:2606.26915v1`, `wpd.tex` lines 98–338):
* Material derivative along a molecular trajectory
  $D_t = \partial_t + \boldsymbol{\xi} \cdot \nabla$
  (`trajectoryDerivative`, Eq. `(eq:DT_def)`),
* Cumulative collision frequency $\Phi(\sigma) = \int_0^\sigma \tau_\nu^{-1}\,\mathrm{d}\nu$
  (`cumulativeCollisionFreq`, Eq. `(eq:Phi_def)`),
* Relaxation kernel $K(\sigma; \boldsymbol{x}, \boldsymbol{\xi}, t)$ (`relaxationKernel`,
  Eq. `(eq:kernel)`),
* Lemma 1 (`lem:kernel`, Eq. `(eq:kernel_identity)`): exact differential identity
  $D_t K(\sigma) + \partial_\sigma K(\sigma) = -K(\sigma) / \tau_0$,
* Analytical wave operator $\mathcal{W}_{\mathcal{T}}$ (`waveOperator`, Eq. `(eq:wave_def)`),
  surviving particle free-transport operator $\mathcal{P}_{\mathcal{T}}$ (`particleOperator`,
  Eq. `(eq:P_def)`), and characteristic integral representation (`eq:integral_solution_T`),
* Proposition 1 (`prop:wave_evol`, Eqs. `(eq:W_evol)`, `(eq:BL_def)`): exact wave evolution
  equation $D_t \mathcal{W}_{\mathcal{T}} + \mathcal{W}_{\mathcal{T}} / \tau_0
  = \mathcal{G}_0 / \tau_0 - \mathcal{B}_{\mathcal{T}}$,
* Particle evolution equation (`eq:P_evol`, `(eq:wp_conservative_system)`) and forward
  flight-time relative speed (`eq:horizon_relative_speed`).
-/

namespace Papers.arxiv_2606_26915

open MeasureTheory Set Filter Topology intervalIntegral

public section

/-- Material derivative along a molecular trajectory $D_t = \partial_t + \boldsymbol{\xi} \cdot
\nabla$, defined via differentiation along the characteristic $s \mapsto (\boldsymbol{x} +
s\boldsymbol{\xi}, t + s)$ at $s = 0$ (`wpd.tex`, Eq. `(eq:DT_def)`). -/
noncomputable def trajectoryDerivative {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ f (x + s • ξ) (t + s)) 0

theorem trajectoryDerivative_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    trajectoryDerivative f x ξ t = deriv (fun s : ℝ ↦ f (x + s • ξ) (t + s)) 0 := by
  unfold trajectoryDerivative; rfl

/-- Along a characteristic, $D_t f(\boldsymbol{x}, t) = \partial_t f(\boldsymbol{x}, t) +
\mathrm{D}_{\boldsymbol{x}} f(\boldsymbol{x}, t)(\boldsymbol{\xi})$ whenever $f$ is Fréchet
differentiable at $(\boldsymbol{x}, t)$. -/
theorem hasDerivAt_characteristic {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {df : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ}
    {x ξ : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : HasFDerivAt (Function.uncurry f) df (x, t)) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • ξ) (t + s)) (df (ξ, 1)) 0 := by
  have hpath : HasDerivAt (fun s : ℝ ↦ (x + s • ξ, t + s)) (ξ, (1 : ℝ)) 0 := by
    have hx : HasDerivAt (fun s : ℝ ↦ x + s • ξ) ξ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x
    have ht : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add t
    exact hx.prodMk ht
  have hcomp : HasDerivAt ((Function.uncurry f) ∘ fun s : ℝ ↦ (x + s • ξ, t + s))
      (df (ξ, 1)) 0 :=
    hf.comp_hasDerivAt_of_eq 0 hpath (by simp)
  simpa [Function.comp_def] using hcomp

theorem trajectoryDerivative_eq_fderiv {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {df : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ}
    {x ξ : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : HasFDerivAt (Function.uncurry f) df (x, t)) :
    trajectoryDerivative f x ξ t = df (ξ, 1) := by
  rw [trajectoryDerivative_def]
  exact (hasDerivAt_characteristic hf).deriv

/-- Partial-derivative expansion (`wpd.tex`, Eqs. `(eq:kinetic_relaxation)` and `(eq:DT_def)`):
$$D_t f(\boldsymbol{x}, t) = \partial_t f(\boldsymbol{x}, t)
  + \sum_{l=1}^d \xi_l\,\partial_{x_l} f(\boldsymbol{x}, t).$$ -/
theorem trajectoryDerivative_eq_time_add_space_deriv {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {df : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ}
    {x ξ : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : HasFDerivAt (Function.uncurry f) df (x, t)) :
    trajectoryDerivative f x ξ t =
      deriv (f x) t +
        ∑ l : Fin d, ξ.ofLp l *
          deriv (fun s : ℝ ↦ f (x + s • EuclideanSpace.single l 1) t) 0 := by
  rw [trajectoryDerivative_eq_fderiv hf]
  have ht : HasDerivAt (f x) (df (0, 1)) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    simpa [Function.comp_def] using hf.comp_hasDerivAt t hp
  have hx : ∀ l : Fin d,
      HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single l 1) t)
        (df (EuclideanSpace.single l 1, 0)) 0 := fun l ↦ by
    have hxl : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single l (1 : ℝ))
        (EuclideanSpace.single l 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single l (1 : ℝ))).const_add x
    have hp : HasDerivAt (fun s : ℝ ↦ (x + s • EuclideanSpace.single l 1, t))
        (EuclideanSpace.single l 1, (0 : ℝ)) 0 :=
      hxl.prodMk (hasDerivAt_const (0 : ℝ) t)
    simpa [Function.comp_def] using hf.comp_hasDerivAt_of_eq 0 hp (by simp)
  rw [ht.deriv]
  simp_rw [fun l ↦ (hx l).deriv]
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    df.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)
  have hsplit : ((ξ, (1 : ℝ)) : EuclideanSpace ℝ (Fin d) × ℝ) = (0, 1) + (ξ, 0) := by
    ext <;> simp
  have hξ : ξ = ∑ l : Fin d, ξ.ofLp l • EuclideanSpace.single l (1 : ℝ) := by
    ext m
    rw [WithLp.ofLp_sum]
    simp [Pi.single_apply]
  calc
    df (ξ, 1) = df (0, 1) + L ξ := by
      rw [hsplit, map_add]; rfl
    _ = df (0, 1) + ∑ l : Fin d, ξ.ofLp l * df (EuclideanSpace.single l 1, 0) := by
      congr 1
      conv_lhs => rw [hξ]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [L.map_smul, smul_eq_mul]
      rfl

/-- Fundamental retarded-point identity (`wpd.tex`, line 208): for
$g(\sigma; \boldsymbol{x}, t) = h(\boldsymbol{x} - \sigma\boldsymbol{\xi}, t - \sigma)$,
$D_t g(\sigma) = -\partial_\sigma g(\sigma)$. -/
theorem hasDerivAt_retarded_characteristic {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {dh : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ}
    {x ξ : EuclideanSpace ℝ (Fin d)} {t σ : ℝ}
    (hh : HasFDerivAt (Function.uncurry h) dh (x - σ • ξ, t - σ)) :
    HasDerivAt (fun s : ℝ ↦ h ((x + s • ξ) - σ • ξ) ((t + s) - σ)) (dh (ξ, 1)) 0 ∧
      HasDerivAt (fun u : ℝ ↦ h (x - u • ξ) (t - u)) (-dh (ξ, 1)) σ := by
  refine ⟨?_, ?_⟩
  · have hshift : (fun s : ℝ ↦ h ((x + s • ξ) - σ • ξ) ((t + s) - σ)) =
        fun s : ℝ ↦ h ((x - σ • ξ) + s • ξ) ((t - σ) + s) := by
      ext s
      congr 1 <;> abel
    rw [hshift]
    exact hasDerivAt_characteristic hh
  · have hpath : HasDerivAt (fun u : ℝ ↦ (x - u • ξ, t - u)) (-ξ, (-1 : ℝ)) σ := by
      have hx : HasDerivAt (fun u : ℝ ↦ x - u • ξ) (-ξ) σ := by
        simpa using ((hasDerivAt_id σ).smul_const ξ).const_sub x
      have ht : HasDerivAt (fun u : ℝ ↦ t - u) (-1) σ := by
        simpa using (hasDerivAt_id σ).const_sub t
      exact hx.prodMk ht
    have hcomp : HasDerivAt ((Function.uncurry h) ∘ fun u : ℝ ↦ (x - u • ξ, t - u))
        (dh (-ξ, -1)) σ := by
      simpa using hh.comp_hasDerivAt σ hpath
    have hneg : dh (-ξ, -1) = -dh (ξ, 1) := by
      have hpair : ((-ξ, (-1 : ℝ)) : EuclideanSpace ℝ (Fin d) × ℝ) = -(ξ, (1 : ℝ)) := rfl
      rw [hpair, map_neg]
    rw [hneg] at hcomp
    simpa [Function.comp_def] using hcomp

theorem trajectoryDerivative_retarded_add_deriv {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {dh : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ}
    {x ξ : EuclideanSpace ℝ (Fin d)} {t σ : ℝ}
    (hh : HasFDerivAt (Function.uncurry h) dh (x - σ • ξ, t - σ)) :
    trajectoryDerivative (fun y s ↦ h (y - σ • ξ) (s - σ)) x ξ t +
      deriv (fun u : ℝ ↦ h (x - u • ξ) (t - u)) σ = 0 := by
  obtain ⟨h1, h2⟩ := hasDerivAt_retarded_characteristic hh
  rw [trajectoryDerivative_def, h1.deriv, h2.deriv, add_neg_cancel]

/-- Cumulative collision frequency along the backward molecular path
(`wpd.tex`, Eq. `(eq:Phi_def)`):
$\Phi(\sigma) = \int_0^\sigma \frac{1}{\tau(\boldsymbol{x} - \nu\boldsymbol{\xi}, t - \nu)}\,
\mathrm{d}\nu$. -/
noncomputable def cumulativeCollisionFreq {d : ℕ}
    (τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t σ : ℝ) : ℝ :=
  ∫ ν in (0 : ℝ)..σ, (τ (x - ν • ξ) (t - ν))⁻¹

theorem cumulativeCollisionFreq_def {d : ℕ}
    (τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t σ : ℝ) :
    cumulativeCollisionFreq τ x ξ t σ = ∫ ν in (0 : ℝ)..σ, (τ (x - ν • ξ) (t - ν))⁻¹ := by
  unfold cumulativeCollisionFreq; rfl

@[simp]
theorem cumulativeCollisionFreq_zero {d : ℕ}
    (τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    cumulativeCollisionFreq τ x ξ t 0 = 0 := by
  unfold cumulativeCollisionFreq
  exact integral_same

/-- Backward flight-time derivative $\partial_\sigma \Phi(\sigma) = 1 / \tau_\sigma$
(`wpd.tex`, line 145). -/
theorem hasDerivAt_cumulativeCollisionFreq {d : ℕ}
    {τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hτ_cont : Continuous (Function.uncurry τ))
    (hτ_pos : ∀ y s, 0 < τ y s)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t σ : ℝ) :
    HasDerivAt (cumulativeCollisionFreq τ x ξ t)
      (τ (x - σ • ξ) (t - σ))⁻¹ σ := by
  have hcont : Continuous (fun ν : ℝ ↦ (τ (x - ν • ξ) (t - ν))⁻¹) := by
    refine Continuous.inv₀ ?_ (fun ν ↦ ne_of_gt (hτ_pos _ _))
    exact hτ_cont.comp ((continuous_const.sub (continuous_id.smul continuous_const)).prodMk
      (continuous_const.sub continuous_id))
  exact integral_hasDerivAt_right (hcont.intervalIntegrable 0 σ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 σ)) hcont.continuousAt

/-- Trajectory derivative of the cumulative collision frequency (`wpd.tex`, line 215):
$D_t \Phi(\sigma) = \frac{1}{\tau_0} - \frac{1}{\tau_\sigma}$. -/
theorem hasDerivAt_cumulativeCollisionFreq_characteristic {d : ℕ}
    {τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hτ : ContDiff ℝ 1 (Function.uncurry τ))
    (hτ_pos : ∀ y s, 0 < τ y s)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t σ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cumulativeCollisionFreq τ (x + s • ξ) ξ (t + s) σ)
      ((τ x t)⁻¹ - (τ (x - σ • ξ) (t - σ))⁻¹) 0 := by
  have hτ_diff : Differentiable ℝ (Function.uncurry τ) := hτ.differentiable one_ne_zero
  have hτ_cont : Continuous (Function.uncurry τ) := hτ_diff.continuous
  let df : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun p ↦ fderiv ℝ (Function.uncurry τ) p (ξ, 1)
  have hdf_cont : Continuous df :=
    ((hτ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  let F : ℝ → ℝ → ℝ := fun ν s ↦ (τ ((x + s • ξ) - ν • ξ) ((t + s) - ν))⁻¹
  let Ft : ℝ → ℝ → ℝ := fun ν s ↦
    -(df ((x + s • ξ) - ν • ξ, (t + s) - ν) /
      (τ ((x + s • ξ) - ν • ξ) ((t + s) - ν)) ^ 2)
  have hpos_eval : ∀ ν s : ℝ, 0 < τ ((x + s • ξ) - ν • ξ) ((t + s) - ν) := fun ν s ↦ hτ_pos _ _
  have hF_cont : Continuous (Function.uncurry F) := by
    refine Continuous.inv₀ ?_ (fun p ↦ ne_of_gt (hpos_eval p.1 p.2))
    exact hτ_cont.comp
      (((continuous_const.add (continuous_snd.smul continuous_const)).sub
          (continuous_fst.smul continuous_const)).prodMk
        ((continuous_const.add continuous_snd).sub continuous_fst))
  have hFt_cont : Continuous (Function.uncurry Ft) := by
    refine Continuous.neg (Continuous.div ?_ ?_
      (fun p ↦ pow_ne_zero 2 (ne_of_gt (hpos_eval p.1 p.2))))
    · exact hdf_cont.comp
        (((continuous_const.add (continuous_snd.smul continuous_const)).sub
            (continuous_fst.smul continuous_const)).prodMk
          ((continuous_const.add continuous_snd).sub continuous_fst))
    · exact (hτ_cont.comp
        (((continuous_const.add (continuous_snd.smul continuous_const)).sub
            (continuous_fst.smul continuous_const)).prodMk
          ((continuous_const.add continuous_snd).sub continuous_fst))).pow 2
  let A : ℝ := min 0 σ
  let B : ℝ := max 0 σ
  have hderiv : ∀ ν ∈ Icc A B, ∀ s ∈ Icc ((0 : ℝ) - 1) ((0 : ℝ) + 1),
      HasDerivAt (fun r ↦ F ν r) (Ft ν s) s := by
    intro ν _ s _
    have hpt : HasFDerivAt (Function.uncurry τ)
        (fderiv ℝ (Function.uncurry τ) ((x + s • ξ) - ν • ξ, (t + s) - ν))
        ((x + s • ξ) - ν • ξ, (t + s) - ν) := (hτ_diff _).hasFDerivAt
    have hshift : (fun r : ℝ ↦ τ ((x + r • ξ) - ν • ξ) ((t + r) - ν)) =
        fun r : ℝ ↦ τ (((x + s • ξ) - ν • ξ) + (r - s) • ξ) (((t + s) - ν) + (r - s)) := by
      ext r
      congr 1
      · module
      · ring
    have hlin : HasDerivAt (fun r : ℝ ↦ (((x + s • ξ) - ν • ξ) + (r - s) • ξ,
        ((t + s) - ν) + (r - s))) (ξ, (1 : ℝ)) s := by
      have hx : HasDerivAt (fun r : ℝ ↦ ((x + s • ξ) - ν • ξ) + (r - s) • ξ) ξ s := by
        simpa using (((hasDerivAt_id s).sub_const s).smul_const ξ).const_add ((x + s • ξ) - ν • ξ)
      have ht : HasDerivAt (fun r : ℝ ↦ ((t + s) - ν) + (r - s)) 1 s := by
        simpa using ((hasDerivAt_id s).sub_const s).const_add ((t + s) - ν)
      exact hx.prodMk ht
    have hnum : HasDerivAt (fun r : ℝ ↦ τ ((x + r • ξ) - ν • ξ) ((t + r) - ν))
        (df ((x + s • ξ) - ν • ξ, (t + s) - ν)) s := by
      rw [hshift]
      simpa [Function.comp_def, df] using hpt.comp_hasDerivAt_of_eq s hlin (by simp)
    exact (HasDerivAt.inv hnum (ne_of_gt (hpos_eval ν s))).congr_deriv
      (by dsimp only [Ft]; ring)
  have hleib := hasDerivAt_integral_upper_of_continuousOn
    (s := fun _ : ℝ ↦ σ) (A := A) (B := B) (t₀ := 0) zero_lt_one
    hF_cont.continuousOn hFt_cont.continuousOn hderiv
    ⟨min_le_left 0 σ, le_max_left 0 σ⟩
    (Eventually.of_forall fun _ ↦ ⟨min_le_right 0 σ, le_max_right 0 σ⟩)
    (hasDerivAt_const (0 : ℝ) σ)
  simp only [mul_zero, zero_add] at hleib
  have hint_eval : (∫ ν in (0 : ℝ)..σ, Ft ν 0) =
      (τ x t)⁻¹ - (τ (x - σ • ξ) (t - σ))⁻¹ := by
    let G_anti : ℝ → ℝ := fun ν ↦ -(τ (x - ν • ξ) (t - ν))⁻¹
    have hG_deriv : ∀ ν ∈ uIcc (0 : ℝ) σ, HasDerivAt G_anti (Ft ν 0) ν := by
      intro ν _
      have hpt : HasFDerivAt (Function.uncurry τ)
          (fderiv ℝ (Function.uncurry τ) (x - ν • ξ, t - ν)) (x - ν • ξ, t - ν) :=
        (hτ_diff _).hasFDerivAt
      have hlin : HasDerivAt (fun u : ℝ ↦ (x - u • ξ, t - u)) (-ξ, (-1 : ℝ)) ν := by
        have hx : HasDerivAt (fun u : ℝ ↦ x - u • ξ) (-ξ) ν := by
          simpa using ((hasDerivAt_id ν).smul_const ξ).const_sub x
        have ht : HasDerivAt (fun u : ℝ ↦ t - u) (-1) ν := by
          simpa using (hasDerivAt_id ν).const_sub t
        exact hx.prodMk ht
      have hnum : HasDerivAt (fun u : ℝ ↦ τ (x - u • ξ) (t - u))
          (-df (x - ν • ξ, t - ν)) ν := by
        have hcomp := hpt.comp_hasDerivAt ν hlin
        have hneg : fderiv ℝ (Function.uncurry τ) (x - ν • ξ, t - ν) (-ξ, -1) =
            -df (x - ν • ξ, t - ν) := by
          have hpair : ((-ξ, (-1 : ℝ)) : EuclideanSpace ℝ (Fin d) × ℝ) = -(ξ, (1 : ℝ)) := rfl
          rw [hpair, map_neg]
        rw [hneg] at hcomp
        simpa [Function.comp_def] using hcomp
      have hinv := (HasDerivAt.inv hnum (ne_of_gt (hτ_pos (x - ν • ξ) (t - ν)))).neg
      convert hinv using 1
      dsimp only [Ft, df]
      simp only [zero_smul, add_zero]
      ring
    have hint_Ft : IntervalIntegrable (fun ν ↦ Ft ν 0) volume 0 σ :=
      (hFt_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 σ
    rw [integral_eq_sub_of_hasDerivAt hG_deriv hint_Ft]
    simp [G_anti, sub_eq_add_neg, add_comm]
  rw [hint_eval] at hleib
  simpa [cumulativeCollisionFreq, F] using hleib

theorem trajectoryDerivative_cumulativeCollisionFreq {d : ℕ}
    {τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hτ : ContDiff ℝ 1 (Function.uncurry τ))
    (hτ_pos : ∀ y s, 0 < τ y s)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t σ : ℝ) :
    trajectoryDerivative (fun y s ↦ cumulativeCollisionFreq τ y ξ s σ) x ξ t =
      (τ x t)⁻¹ - (τ (x - σ • ξ) (t - σ))⁻¹ := by
  rw [trajectoryDerivative_def]
  exact (hasDerivAt_cumulativeCollisionFreq_characteristic hτ hτ_pos x ξ t σ).deriv

/-- Relaxation kernel along the backward trajectory (`wpd.tex`, Eq. `(eq:kernel)`):
$K(\sigma; \boldsymbol{x}, \boldsymbol{\xi}, t)
= \frac{\mathcal{G}(\boldsymbol{x} - \sigma\boldsymbol{\xi}, \boldsymbol{\xi}, t - \sigma)}
  {\tau(\boldsymbol{x} - \sigma\boldsymbol{\xi}, t - \sigma)} e^{-\Phi(\sigma)}$. -/
noncomputable def relaxationKernel {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t σ : ℝ) : ℝ :=
  (G (x - σ • ξ) ξ (t - σ) / τ (x - σ • ξ) (t - σ)) *
    Real.exp (-cumulativeCollisionFreq τ x ξ t σ)

theorem relaxationKernel_def {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t σ : ℝ) :
    relaxationKernel G τ x ξ t σ =
      (G (x - σ • ξ) ξ (t - σ) / τ (x - σ • ξ) (t - σ)) *
        Real.exp (-cumulativeCollisionFreq τ x ξ t σ) := by
  unfold relaxationKernel; rfl

@[simp]
theorem relaxationKernel_zero {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    relaxationKernel G τ x ξ t 0 = G x ξ t / τ x t := by
  simp [relaxationKernel]

/-- **Lemma 1** (`lem:kernel`, `wpd.tex` Eq. `(eq:kernel_identity)`):
The relaxation kernel $K(\sigma)$ satisfies the exact differential identity
$$D_t K(\sigma) + \frac{\partial K(\sigma)}{\partial \sigma} = -\frac{K(\sigma)}{\tau_0}$$
without frozen coefficients. -/
theorem trajectoryDerivative_add_deriv_relaxationKernel {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)}
    (hG : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ G p.1 ξ p.2))
    (hτ : ContDiff ℝ 1 (Function.uncurry τ))
    (hτ_pos : ∀ y s, 0 < τ y s)
    (x : EuclideanSpace ℝ (Fin d)) (t σ : ℝ) :
    trajectoryDerivative (fun y s ↦ relaxationKernel G τ y ξ s σ) x ξ t +
      deriv (fun u : ℝ ↦ relaxationKernel G τ x ξ t u) σ =
      -(relaxationKernel G τ x ξ t σ / τ x t) := by
  have hτ_diff : Differentiable ℝ (Function.uncurry τ) := hτ.differentiable one_ne_zero
  let g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y s ↦ G y ξ s / τ y s
  have hg_cd : ContDiff ℝ 1 (Function.uncurry g) :=
    ContDiff.div hG hτ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ne_of_gt (hτ_pos p.1 p.2))
  have hg_diff : Differentiable ℝ (Function.uncurry g) := hg_cd.differentiable one_ne_zero
  let p₀ : EuclideanSpace ℝ (Fin d) × ℝ := (x - σ • ξ, t - σ)
  have hhg : HasFDerivAt (Function.uncurry g) (fderiv ℝ (Function.uncurry g) p₀) p₀ :=
    (hg_diff p₀).hasFDerivAt
  obtain ⟨hg_char, hg_sig⟩ := hasDerivAt_retarded_characteristic (ξ := ξ) hhg
  have hPhi_char := hasDerivAt_cumulativeCollisionFreq_characteristic hτ hτ_pos x ξ t σ
  have hPhi_sig := hasDerivAt_cumulativeCollisionFreq hτ_diff.continuous hτ_pos x ξ t σ
  have hexp_char : HasDerivAt
      (fun s : ℝ ↦ Real.exp (-cumulativeCollisionFreq τ (x + s • ξ) ξ (t + s) σ))
      (Real.exp (-cumulativeCollisionFreq τ x ξ t σ) *
        (-((τ x t)⁻¹ - (τ (x - σ • ξ) (t - σ))⁻¹))) 0 := by
    simpa using (hPhi_char.neg).exp
  have hexp_sig : HasDerivAt
      (fun u : ℝ ↦ Real.exp (-cumulativeCollisionFreq τ x ξ t u))
      (Real.exp (-cumulativeCollisionFreq τ x ξ t σ) * (-(τ (x - σ • ξ) (t - σ))⁻¹)) σ := by
    simpa using (hPhi_sig.neg).exp
  have hK_char : HasDerivAt (fun s : ℝ ↦ relaxationKernel G τ (x + s • ξ) ξ (t + s) σ)
      (fderiv ℝ (Function.uncurry g) p₀ (ξ, 1) * Real.exp (-cumulativeCollisionFreq τ x ξ t σ) +
        g (x - σ • ξ) (t - σ) * (Real.exp (-cumulativeCollisionFreq τ x ξ t σ) *
          (-((τ x t)⁻¹ - (τ (x - σ • ξ) (t - σ))⁻¹)))) 0 := by
    have hm := HasDerivAt.mul hg_char hexp_char
    simpa only [Pi.mul_def, relaxationKernel, g, zero_smul, add_zero] using hm
  have hK_sig : HasDerivAt (fun u : ℝ ↦ relaxationKernel G τ x ξ t u)
      ((-fderiv ℝ (Function.uncurry g) p₀ (ξ, 1)) * Real.exp (-cumulativeCollisionFreq τ x ξ t σ) +
        g (x - σ • ξ) (t - σ) * (Real.exp (-cumulativeCollisionFreq τ x ξ t σ) *
          (-(τ (x - σ • ξ) (t - σ))⁻¹))) σ := by
    have hm := HasDerivAt.mul hg_sig hexp_sig
    simpa only [Pi.mul_def, relaxationKernel, g] using hm
  rw [trajectoryDerivative_def, hK_char.deriv, hK_sig.deriv]
  simp only [relaxationKernel, g, div_eq_mul_inv]
  ring

/-- Analytical wave operator (`wpd.tex`, Eq. `(eq:wave_def)`):
$\mathcal{W}_{\mathcal{T}}(\boldsymbol{x}, \boldsymbol{\xi}, t)
= \int_0^{\mathcal{T}(\boldsymbol{x}, \boldsymbol{\xi}, t)}
  \frac{\mathcal{G}_\sigma}{\tau_\sigma} e^{-\Phi(\sigma)}\,\mathrm{d}\sigma$. -/
noncomputable def waveOperator {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..(T x ξ t), relaxationKernel G τ x ξ t σ

theorem waveOperator_def {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    waveOperator G τ T x ξ t = ∫ σ in (0 : ℝ)..(T x ξ t), relaxationKernel G τ x ξ t σ := by
  unfold waveOperator; rfl

/-- Surviving particle free-transport operator (`wpd.tex`, Eq. `(eq:P_def)`):
$\mathcal{P}_{\mathcal{T}}(\boldsymbol{x}, \boldsymbol{\xi}, t)
= e^{-\Phi(\mathcal{T})} f(\boldsymbol{x} - \mathcal{T}\boldsymbol{\xi},
  \boldsymbol{\xi}, t - \mathcal{T})$. -/
noncomputable def particleOperator {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  Real.exp (-cumulativeCollisionFreq τ x ξ t (T x ξ t)) *
    f (x - T x ξ t • ξ) ξ (t - T x ξ t)

theorem particleOperator_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    particleOperator f τ T x ξ t =
      Real.exp (-cumulativeCollisionFreq τ x ξ t (T x ξ t)) *
        f (x - T x ξ t • ξ) ξ (t - T x ξ t) := by
  unfold particleOperator; rfl

/-- Local-horizon boundary flux in flight-time space (`wpd.tex`, Eqs. `(eq:BL_def)` and
`(eq:source_term)`):
$\mathcal{B}_{\mathcal{T}}(\boldsymbol{x}, \boldsymbol{\xi}, t)
= K(\mathcal{T}; \boldsymbol{x}, \boldsymbol{\xi}, t)(1 - D_t \mathcal{T})$. -/
noncomputable def horizonBoundaryFlux {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  relaxationKernel G τ x ξ t (T x ξ t) *
    (1 - trajectoryDerivative (fun y s ↦ T y ξ s) x ξ t)

theorem horizonBoundaryFlux_def {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    horizonBoundaryFlux G τ T x ξ t =
      relaxationKernel G τ x ξ t (T x ξ t) *
        (1 - trajectoryDerivative (fun y s ↦ T y ξ s) x ξ t) := by
  unfold horizonBoundaryFlux; rfl

/-- Characteristic integral solution (`wpd.tex`, Eq. `(eq:integral_solution_T)`) and exact
wave-particle decomposition $f = \mathcal{W}_{\mathcal{T}} + \mathcal{P}_{\mathcal{T}}$
(`wpd.tex`, Eq. `(eq:wp_decomposition)`): if $f$ satisfies the relaxation equation
$D_t f + f / \tau = \mathcal{G} / \tau$ along the backward characteristic, then
$f = \mathcal{W}_{\mathcal{T}} + \mathcal{P}_{\mathcal{T}}$ for any admissible horizon
$\mathcal{T}$. -/
theorem eq_waveOperator_add_particleOperator {d : ℕ}
    {f G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    {x ξ : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hG_cont : Continuous (fun σ : ℝ ↦ G (x - σ • ξ) ξ (t - σ)))
    (hτ_cont : Continuous (Function.uncurry τ))
    (hτ_pos : ∀ y s, 0 < τ y s)
    (hf_char : ∀ σ ∈ uIcc (0 : ℝ) (T x ξ t),
      HasDerivAt (fun u : ℝ ↦ f (x - u • ξ) ξ (t - u))
        ((f (x - σ • ξ) ξ (t - σ) - G (x - σ • ξ) ξ (t - σ)) / τ (x - σ • ξ) (t - σ)) σ) :
    f x ξ t = waveOperator G τ T x ξ t + particleOperator f τ T x ξ t := by
  let ψ : ℝ → ℝ := fun σ ↦
    Real.exp (-cumulativeCollisionFreq τ x ξ t σ) * f (x - σ • ξ) ξ (t - σ)
  have hPhi_deriv : ∀ σ : ℝ,
      HasDerivAt (cumulativeCollisionFreq τ x ξ t) (τ (x - σ • ξ) (t - σ))⁻¹ σ :=
    hasDerivAt_cumulativeCollisionFreq hτ_cont hτ_pos x ξ t
  have hψ_deriv : ∀ σ ∈ uIcc (0 : ℝ) (T x ξ t),
      HasDerivAt ψ (-relaxationKernel G τ x ξ t σ) σ := by
    intro σ hσ
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-cumulativeCollisionFreq τ x ξ t u))
        (Real.exp (-cumulativeCollisionFreq τ x ξ t σ) * (-(τ (x - σ • ξ) (t - σ))⁻¹)) σ := by
      simpa using ((hPhi_deriv σ).neg).exp
    have hprod := hexp.mul (hf_char σ hσ)
    convert hprod using 1
    dsimp only [relaxationKernel]
    field_simp
    ring
  have hK_cont : Continuous (fun σ : ℝ ↦ relaxationKernel G τ x ξ t σ) := by
    refine Continuous.mul (Continuous.div hG_cont ?_ (fun σ ↦ ne_of_gt (hτ_pos _ _))) ?_
    · exact hτ_cont.comp ((continuous_const.sub (continuous_id.smul continuous_const)).prodMk
        (continuous_const.sub continuous_id))
    · exact Real.continuous_exp.comp
        (continuous_iff_continuousAt.mpr (fun σ ↦ (hPhi_deriv σ).continuousAt)).neg
  have hint_K : IntervalIntegrable (fun σ ↦ -relaxationKernel G τ x ξ t σ) volume 0 (T x ξ t) :=
    hK_cont.neg.intervalIntegrable 0 (T x ξ t)
  have hftc := integral_eq_sub_of_hasDerivAt hψ_deriv hint_K
  rw [intervalIntegral.integral_neg] at hftc
  have h0 : ψ 0 = f x ξ t := by simp [ψ]
  have hT_val : ψ (T x ξ t) = particleOperator f τ T x ξ t := rfl
  rw [h0, hT_val] at hftc
  unfold waveOperator
  linarith

private lemma continuous_cumulativeCollisionFreq_joint {d : ℕ}
    {τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hτ_cont : Continuous (Function.uncurry τ))
    (hτ_pos : ∀ y s, 0 < τ y s)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦
      cumulativeCollisionFreq τ (x + p.2 • ξ) ξ (t + p.2) p.1) := by
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
  let H : ℝ → ℝ → ℝ := fun ν r ↦ (τ ((x + r • ξ) - ν • ξ) ((t + r) - ν))⁻¹
  have hH_cont : Continuous (Function.uncurry H) := by
    refine Continuous.inv₀ ?_ (fun q ↦ ne_of_gt (hτ_pos _ _))
    exact hτ_cont.comp
      (((continuous_const.add (continuous_snd.smul continuous_const)).sub
          (continuous_fst.smul continuous_const)).prodMk
        ((continuous_const.add continuous_snd).sub continuous_fst))
  have hH_int : ∀ a b r : ℝ, IntervalIntegrable (fun ν ↦ H ν r) volume a b := fun a b r ↦
    (hH_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ ∫ ν in (0 : ℝ)..p₀.1, H ν q.2) p₀ := by
    let A0 : ℝ := min 0 p₀.1
    let B0 : ℝ := max 0 p₀.1
    have hc1 : ContinuousOn (fun r : ℝ ↦ ∫ ν in (0 : ℝ)..p₀.1, H ν r)
        (Icc (p₀.2 - 1) (p₀.2 + 1)) :=
      continuousOn_integral_upper_of_continuousOn (A := A0) (B := B0)
        hH_cont.continuousOn ⟨min_le_left 0 p₀.1, le_max_left 0 p₀.1⟩
        continuousOn_const (fun _ _ ↦ ⟨min_le_right 0 p₀.1, le_max_right 0 p₀.1⟩)
    exact (hc1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).comp
      continuous_snd.continuousAt
  have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ ∫ ν in p₀.1..q.1, H ν q.2) p₀ := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hH_cont.continuousOn (s := Icc (p₀.1 - 1) (p₀.1 + 1) ×ˢ Icc (p₀.2 - 1) (p₀.2 + 1)))
    let M₁ : ℝ := max M 1
    have hM₁ : 0 < M₁ := by positivity
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / M₁), lt_min zero_lt_one (div_pos hε hM₁), fun q hq ↦ ?_⟩
    have hq_dist : max (dist q.1 p₀.1) (dist q.2 p₀.2) < min 1 (ε / M₁) := by
      simpa only [Prod.dist_eq] using Metric.mem_ball.mp hq
    have hq1 : |q.1 - p₀.1| < 1 := (max_lt_iff.mp (hq_dist.trans_le (min_le_left _ _))).1
    have hq2 : |q.2 - p₀.2| < 1 := (max_lt_iff.mp (hq_dist.trans_le (min_le_left _ _))).2
    have hq1_eps : |q.1 - p₀.1| < ε / M₁ :=
      (max_lt_iff.mp (hq_dist.trans_le (min_le_right _ _))).1
    rw [integral_same, dist_zero_right]
    calc ‖∫ ν in p₀.1..q.1, H ν q.2‖
        ≤ M₁ * |q.1 - p₀.1| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun ν hν ↦ ?_
          have hν_u := mem_uIcc.mp (uIoc_subset_uIcc hν)
          rw [abs_lt] at hq1 hq2
          have hmem : (ν, q.2) ∈ Icc (p₀.1 - 1) (p₀.1 + 1) ×ˢ Icc (p₀.2 - 1) (p₀.2 + 1) := by
            refine ⟨?_, ⟨by linarith, by linarith⟩⟩
            rcases hν_u with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> constructor <;> linarith
          exact (hM (ν, q.2) hmem).trans (le_max_left M 1)
      _ < M₁ * (ε / M₁) := mul_lt_mul_of_pos_left hq1_eps hM₁
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hM₁)
  have hsum : (fun q : ℝ × ℝ ↦ cumulativeCollisionFreq τ (x + q.2 • ξ) ξ (t + q.2) q.1) =
      (fun q : ℝ × ℝ ↦ ∫ ν in (0 : ℝ)..p₀.1, H ν q.2) +
        (fun q : ℝ × ℝ ↦ ∫ ν in p₀.1..q.1, H ν q.2) := by
    ext q
    exact (integral_add_adjacent_intervals (hH_int 0 p₀.1 q.2) (hH_int p₀.1 q.1 q.2)).symm
  rw [hsum]
  exact h1.add h2

private lemma integral_deriv_relaxationKernel {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)}
    (hG : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ G p.1 ξ p.2))
    (hτ : ContDiff ℝ 1 (Function.uncurry τ))
    (hτ_pos : ∀ y s, 0 < τ y s)
    (x : EuclideanSpace ℝ (Fin d)) (t b : ℝ) :
    (∫ σ in (0 : ℝ)..b, deriv (fun u : ℝ ↦ relaxationKernel G τ x ξ t u) σ) =
      relaxationKernel G τ x ξ t b - G x ξ t / τ x t := by
  have hτ_diff : Differentiable ℝ (Function.uncurry τ) := hτ.differentiable one_ne_zero
  have hτ_cont : Continuous (Function.uncurry τ) := hτ_diff.continuous
  let g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y s ↦ G y ξ s / τ y s
  have hg_cd : ContDiff ℝ 1 (Function.uncurry g) :=
    ContDiff.div hG hτ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ne_of_gt (hτ_pos p.1 p.2))
  have hg_diff : Differentiable ℝ (Function.uncurry g) := hg_cd.differentiable one_ne_zero
  let dg : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun p ↦ fderiv ℝ (Function.uncurry g) p (ξ, 1)
  have hdg_cont : Continuous dg :=
    (hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hK_deriv : ∀ σ : ℝ,
      HasDerivAt (fun u : ℝ ↦ relaxationKernel G τ x ξ t u)
        ((-dg (x - σ • ξ, t - σ)) * Real.exp (-cumulativeCollisionFreq τ x ξ t σ) +
          g (x - σ • ξ) (t - σ) * (Real.exp (-cumulativeCollisionFreq τ x ξ t σ) *
            (-(τ (x - σ • ξ) (t - σ))⁻¹))) σ := by
    intro σ
    have hpt : HasFDerivAt (Function.uncurry g)
        (fderiv ℝ (Function.uncurry g) (x - σ • ξ, t - σ)) (x - σ • ξ, t - σ) :=
      (hg_diff _).hasFDerivAt
    obtain ⟨_, hg_s⟩ := hasDerivAt_retarded_characteristic (ξ := ξ) hpt
    have hPhi_s := hasDerivAt_cumulativeCollisionFreq hτ_cont hτ_pos x ξ t σ
    have hm := HasDerivAt.mul hg_s (hPhi_s.neg.exp)
    simpa only [Pi.mul_def, Pi.neg_def, relaxationKernel, g, dg] using hm
  have hcont_dK : Continuous (fun σ : ℝ ↦
      (-dg (x - σ • ξ, t - σ)) * Real.exp (-cumulativeCollisionFreq τ x ξ t σ) +
        g (x - σ • ξ) (t - σ) * (Real.exp (-cumulativeCollisionFreq τ x ξ t σ) *
          (-(τ (x - σ • ξ) (t - σ))⁻¹))) := by
    have h1 : Continuous (fun σ : ℝ ↦ -dg (x - σ • ξ, t - σ)) :=
      (hdg_cont.comp ((continuous_const.sub (continuous_id.smul continuous_const)).prodMk
        (continuous_const.sub continuous_id))).neg
    have h2 : Continuous (fun σ : ℝ ↦ g (x - σ • ξ) (t - σ)) :=
      (hg_diff.continuous).comp ((continuous_const.sub (continuous_id.smul continuous_const)).prodMk
        (continuous_const.sub continuous_id))
    have h3 : Continuous (fun σ : ℝ ↦ Real.exp (-cumulativeCollisionFreq τ x ξ t σ)) :=
      Real.continuous_exp.comp
        (continuous_iff_continuousAt.mpr
          (fun σ ↦ (hasDerivAt_cumulativeCollisionFreq hτ_cont hτ_pos x ξ t σ).continuousAt)).neg
    have h4 : Continuous (fun σ : ℝ ↦ -(τ (x - σ • ξ) (t - σ))⁻¹) :=
      ((hτ_cont.comp ((continuous_const.sub (continuous_id.smul continuous_const)).prodMk
        (continuous_const.sub continuous_id))).inv₀ (fun _ ↦ ne_of_gt (hτ_pos _ _))).neg
    exact (h1.mul h3).add (h2.mul (h3.mul h4))
  have hderiv_eq : ∀ σ : ℝ, deriv (fun u : ℝ ↦ relaxationKernel G τ x ξ t u) σ =
      (-dg (x - σ • ξ, t - σ)) * Real.exp (-cumulativeCollisionFreq τ x ξ t σ) +
        g (x - σ • ξ) (t - σ) * (Real.exp (-cumulativeCollisionFreq τ x ξ t σ) *
          (-(τ (x - σ • ξ) (t - σ))⁻¹)) := fun σ ↦ (hK_deriv σ).deriv
  rw [integral_eq_sub_of_hasDerivAt (fun σ _ ↦ by rw [hderiv_eq σ]; exact hK_deriv σ)
    (hcont_dK.intervalIntegrable 0 b |>.congr fun σ _ ↦ (hderiv_eq σ).symm),
    relaxationKernel_zero]

/-- Characteristic differentiability and exact derivative of the wave operator
(`wpd.tex`, Proof of Proposition 1). -/
theorem hasDerivAt_waveOperator {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x ξ : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hG : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ G p.1 ξ p.2))
    (hτ : ContDiff ℝ 1 (Function.uncurry τ))
    (hτ_pos : ∀ y s, 0 < τ y s)
    (hT_char : DifferentiableAt ℝ (fun r : ℝ ↦ T (x + r • ξ) ξ (t + r)) 0) :
    HasDerivAt (fun r : ℝ ↦ waveOperator G τ T (x + r • ξ) ξ (t + r))
      (G x ξ t / τ x t - horizonBoundaryFlux G τ T x ξ t -
        waveOperator G τ T x ξ t / τ x t) 0 := by
  have hτ_diff : Differentiable ℝ (Function.uncurry τ) := hτ.differentiable one_ne_zero
  have hτ_cont : Continuous (Function.uncurry τ) := hτ_diff.continuous
  let g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y s ↦ G y ξ s / τ y s
  have hg_cd : ContDiff ℝ 1 (Function.uncurry g) :=
    ContDiff.div hG hτ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ne_of_gt (hτ_pos p.1 p.2))
  have hg_diff : Differentiable ℝ (Function.uncurry g) := hg_cd.differentiable one_ne_zero
  let dg : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun p ↦ fderiv ℝ (Function.uncurry g) p (ξ, 1)
  have hdg_cont : Continuous dg :=
    (hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hPhi_joint_cont := continuous_cumulativeCollisionFreq_joint hτ_cont hτ_pos x ξ t
  let F : ℝ → ℝ → ℝ := fun σ r ↦ relaxationKernel G τ (x + r • ξ) ξ (t + r) σ
  let Ft : ℝ → ℝ → ℝ := fun σ r ↦
    dg ((x + r • ξ) - σ • ξ, (t + r) - σ) *
        Real.exp (-cumulativeCollisionFreq τ (x + r • ξ) ξ (t + r) σ) +
      g ((x + r • ξ) - σ • ξ) ((t + r) - σ) *
        (Real.exp (-cumulativeCollisionFreq τ (x + r • ξ) ξ (t + r) σ) *
          (-((τ (x + r • ξ) (t + r))⁻¹ - (τ ((x + r • ξ) - σ • ξ) ((t + r) - σ))⁻¹)))
  have hF_cont : Continuous (Function.uncurry F) := by
    refine Continuous.mul ?_ (Real.continuous_exp.comp hPhi_joint_cont.neg)
    exact (hg_diff.continuous).comp
      (((continuous_const.add (continuous_snd.smul continuous_const)).sub
          (continuous_fst.smul continuous_const)).prodMk
        ((continuous_const.add continuous_snd).sub continuous_fst))
  have hFt_cont : Continuous (Function.uncurry Ft) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ dg ((x + p.2 • ξ) - p.1 • ξ, (t + p.2) - p.1)) :=
      hdg_cont.comp
        (((continuous_const.add (continuous_snd.smul continuous_const)).sub
            (continuous_fst.smul continuous_const)).prodMk
          ((continuous_const.add continuous_snd).sub continuous_fst))
    have h2 : Continuous (fun p : ℝ × ℝ ↦ g ((x + p.2 • ξ) - p.1 • ξ) ((t + p.2) - p.1)) :=
      (hg_diff.continuous).comp
        (((continuous_const.add (continuous_snd.smul continuous_const)).sub
            (continuous_fst.smul continuous_const)).prodMk
          ((continuous_const.add continuous_snd).sub continuous_fst))
    have h3 : Continuous (fun p : ℝ × ℝ ↦
        Real.exp (-cumulativeCollisionFreq τ (x + p.2 • ξ) ξ (t + p.2) p.1)) :=
      Real.continuous_exp.comp hPhi_joint_cont.neg
    have h4 : Continuous (fun p : ℝ × ℝ ↦
        -((τ (x + p.2 • ξ) (t + p.2))⁻¹ - (τ ((x + p.2 • ξ) - p.1 • ξ) ((t + p.2) - p.1))⁻¹)) := by
      refine Continuous.neg (Continuous.sub ?_ ?_)
      · exact (hτ_cont.comp ((continuous_const.add (continuous_snd.smul continuous_const)).prodMk
          (continuous_const.add continuous_snd))).inv₀ (fun _ ↦ ne_of_gt (hτ_pos _ _))
      · exact (hτ_cont.comp
          (((continuous_const.add (continuous_snd.smul continuous_const)).sub
              (continuous_fst.smul continuous_const)).prodMk
            ((continuous_const.add continuous_snd).sub continuous_fst))).inv₀
          (fun _ ↦ ne_of_gt (hτ_pos _ _))
    exact (h1.mul h3).add (h2.mul (h3.mul h4))
  let s : ℝ → ℝ := fun r ↦ T (x + r • ξ) ξ (t + r)
  let s' : ℝ := trajectoryDerivative (fun y r ↦ T y ξ r) x ξ t
  have hs : HasDerivAt s s' 0 := by
    simpa [s, s', trajectoryDerivative_def] using hT_char.hasDerivAt
  let A : ℝ := min 0 (s 0 - 1)
  let B : ℝ := max 0 (s 0 + 1)
  have hs_mem : ∀ᶠ r in 𝓝 (0 : ℝ), s r ∈ Icc A B := by
    have hball : ∀ᶠ r in 𝓝 (0 : ℝ), dist (s r) (s 0) < 1 :=
      Metric.tendsto_nhds.mp hs.continuousAt.tendsto 1 zero_lt_one
    refine hball.mono fun r hr ↦ ?_
    rw [Real.dist_eq, abs_lt] at hr
    exact ⟨min_le_of_right_le (by linarith), le_max_of_le_right (by linarith)⟩
  have hderiv_r : ∀ σ ∈ Icc A B, ∀ r ∈ Icc ((0 : ℝ) - 1) ((0 : ℝ) + 1),
      HasDerivAt (fun u ↦ F σ u) (Ft σ r) r := by
    intro σ _ r _
    let xr := x + r • ξ
    let tr := t + r
    have hpt : HasFDerivAt (Function.uncurry g)
        (fderiv ℝ (Function.uncurry g) (xr - σ • ξ, tr - σ)) (xr - σ • ξ, tr - σ) :=
      (hg_diff _).hasFDerivAt
    have hshift : (fun u : ℝ ↦ g ((x + u • ξ) - σ • ξ) ((t + u) - σ)) =
        fun u : ℝ ↦ g ((xr - σ • ξ) + (u - r) • ξ) ((tr - σ) + (u - r)) := by
      ext u
      have hx_eq : (x + u • ξ) - σ • ξ = (xr - σ • ξ) + (u - r) • ξ := by dsimp only [xr]; module
      have ht_eq : (t + u) - σ = (tr - σ) + (u - r) := by dsimp only [tr]; ring
      rw [hx_eq, ht_eq]
    have hlin : HasDerivAt (fun u : ℝ ↦ ((xr - σ • ξ) + (u - r) • ξ, (tr - σ) + (u - r)))
        (ξ, (1 : ℝ)) r := by
      have hx : HasDerivAt (fun u : ℝ ↦ (xr - σ • ξ) + (u - r) • ξ) ξ r := by
        simpa using (((hasDerivAt_id r).sub_const r).smul_const ξ).const_add (xr - σ • ξ)
      have ht : HasDerivAt (fun u : ℝ ↦ (tr - σ) + (u - r)) 1 r := by
        simpa using ((hasDerivAt_id r).sub_const r).const_add (tr - σ)
      exact hx.prodMk ht
    have hg_u : HasDerivAt (fun u : ℝ ↦ g ((x + u • ξ) - σ • ξ) ((t + u) - σ))
        (dg (xr - σ • ξ, tr - σ)) r := by
      rw [hshift]
      simpa [Function.comp_def, dg] using hpt.comp_hasDerivAt_of_eq r hlin (by simp)
    have hPhi_u0 := hasDerivAt_cumulativeCollisionFreq_characteristic hτ hτ_pos xr ξ tr σ
    have hPhi_shift : (fun u : ℝ ↦ cumulativeCollisionFreq τ (x + u • ξ) ξ (t + u) σ) =
        fun u : ℝ ↦ cumulativeCollisionFreq τ (xr + (u - r) • ξ) ξ (tr + (u - r)) σ := by
      ext u
      have hx_eq : x + u • ξ = xr + (u - r) • ξ := by dsimp only [xr]; module
      have ht_eq : t + u = tr + (u - r) := by dsimp only [tr]; ring
      rw [hx_eq, ht_eq]
    have hPhi_u : HasDerivAt (fun u : ℝ ↦ cumulativeCollisionFreq τ (x + u • ξ) ξ (t + u) σ)
        ((τ xr tr)⁻¹ - (τ (xr - σ • ξ) (tr - σ))⁻¹) r := by
      rw [hPhi_shift]
      simpa [Function.comp_def] using
        hPhi_u0.comp_of_eq r ((hasDerivAt_id r).sub_const r) (by simp)
    have hexp_u : HasDerivAt
        (fun u : ℝ ↦ Real.exp (-cumulativeCollisionFreq τ (x + u • ξ) ξ (t + u) σ))
        (Real.exp (-cumulativeCollisionFreq τ xr ξ tr σ) *
          (-((τ xr tr)⁻¹ - (τ (xr - σ • ξ) (tr - σ))⁻¹))) r := by
      simpa using (hPhi_u.neg).exp
    have hm := HasDerivAt.mul hg_u hexp_u
    simpa only [Pi.mul_def, F, Ft, relaxationKernel, g, xr, tr] using hm
  have hleib := hasDerivAt_integral_upper_of_continuousOn
    (s := s) (A := A) (B := B) (t₀ := 0) zero_lt_one
    hF_cont.continuousOn hFt_cont.continuousOn hderiv_r
    ⟨min_le_left 0 (s 0 - 1), le_max_left 0 (s 0 + 1)⟩ hs_mem hs
  have hFt0 : ∀ σ : ℝ,
      Ft σ 0 = trajectoryDerivative (fun y r ↦ relaxationKernel G τ y ξ r σ) x ξ t := by
    intro σ
    have hpt : HasFDerivAt (Function.uncurry g)
        (fderiv ℝ (Function.uncurry g) (x - σ • ξ, t - σ)) (x - σ • ξ, t - σ) :=
      (hg_diff _).hasFDerivAt
    obtain ⟨hg_c, _⟩ := hasDerivAt_retarded_characteristic (ξ := ξ) hpt
    have hPhi_c := hasDerivAt_cumulativeCollisionFreq_characteristic hτ hτ_pos x ξ t σ
    have hm : HasDerivAt (fun r : ℝ ↦ relaxationKernel G τ (x + r • ξ) ξ (t + r) σ) (Ft σ 0) 0 := by
      simpa only [Pi.mul_def, Pi.neg_apply, Ft, relaxationKernel, g, dg, zero_smul, add_zero] using
        hg_c.mul (hPhi_c.neg.exp)
    rw [trajectoryDerivative_def, hm.deriv]
  have hK_ftc := integral_deriv_relaxationKernel hG hτ hτ_pos x t (T x ξ t)
  have hcont_dK : Continuous (fun σ : ℝ ↦ Ft σ 0) := by
    simpa only [Function.comp_def, Function.uncurry, id_eq] using
      hFt_cont.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))
  have hcont_K : Continuous (fun σ : ℝ ↦ relaxationKernel G τ x ξ t σ) := by
    simpa only [Function.comp_def, Function.uncurry, id_eq, F, zero_smul, add_zero] using
      hF_cont.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))
  have hDtK_int : (∫ σ in (0 : ℝ)..(T x ξ t), Ft σ 0) =
      (G x ξ t / τ x t - relaxationKernel G τ x ξ t (T x ξ t)) -
        waveOperator G τ T x ξ t / τ x t := by
    have h1 : IntervalIntegrable
        (fun σ ↦ deriv (fun u : ℝ ↦ relaxationKernel G τ x ξ t u) σ) volume 0 (T x ξ t) := by
      refine ((hcont_K.div_const (τ x t)).neg.sub hcont_dK).intervalIntegrable 0 (T x ξ t) |>.congr
        fun σ _ ↦ ?_
      simp only [Pi.sub_apply, Pi.neg_apply]
      have hlem := trajectoryDerivative_add_deriv_relaxationKernel hG hτ hτ_pos x t σ
      rw [← hFt0 σ] at hlem
      linarith
    have h2 : IntervalIntegrable
        (fun σ ↦ relaxationKernel G τ x ξ t σ / τ x t) volume 0 (T x ξ t) :=
      (hcont_K.div_const (τ x t)).intervalIntegrable 0 (T x ξ t)
    have h_eq : (fun σ : ℝ ↦ Ft σ 0) =
        fun σ : ℝ ↦ -deriv (fun u : ℝ ↦ relaxationKernel G τ x ξ t u) σ -
          relaxationKernel G τ x ξ t σ / τ x t := by
      ext σ
      have hlem := trajectoryDerivative_add_deriv_relaxationKernel hG hτ hτ_pos x t σ
      rw [← hFt0 σ] at hlem
      linarith
    have hsub := intervalIntegral.integral_sub h1.neg h2
    simp only [Pi.neg_apply, intervalIntegral.integral_neg, hK_ftc] at hsub
    rw [h_eq, hsub]
    unfold waveOperator
    rw [intervalIntegral.integral_div]
    ring
  have hfn_eq : (fun r : ℝ ↦ waveOperator G τ T (x + r • ξ) ξ (t + r)) =
      fun r ↦ ∫ σ in (0 : ℝ)..(s r), F σ r := rfl
  rw [hfn_eq]
  refine hleib.congr_deriv ?_
  have hF_s0 : F (s 0) 0 = relaxationKernel G τ x ξ t (T x ξ t) := by simp [F, s]
  have hs0_eq : s 0 = T x ξ t := by simp [s]
  rw [hF_s0, hs0_eq, hDtK_int]
  unfold horizonBoundaryFlux
  dsimp only [s']
  ring

/-- **Proposition 1** (`prop:wave_evol`, `wpd.tex` Eqs. `(eq:W_evol)` and `(eq:BL_def)`):
For any admissible horizon $\mathcal{T}$ differentiable along the trajectory, the wave
operator satisfies
$$D_t \mathcal{W}_{\mathcal{T}} + \frac{\mathcal{W}_{\mathcal{T}}}{\tau_0}
= \frac{\mathcal{G}_0}{\tau_0} - \mathcal{B}_{\mathcal{T}}.$$ -/
theorem waveOperator_evolution {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x ξ : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hG : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ G p.1 ξ p.2))
    (hτ : ContDiff ℝ 1 (Function.uncurry τ))
    (hτ_pos : ∀ y s, 0 < τ y s)
    (hT_char : DifferentiableAt ℝ (fun r : ℝ ↦ T (x + r • ξ) ξ (t + r)) 0) :
    trajectoryDerivative (fun y s ↦ waveOperator G τ T y ξ s) x ξ t +
      waveOperator G τ T x ξ t / τ x t =
      G x ξ t / τ x t - horizonBoundaryFlux G τ T x ξ t := by
  rw [trajectoryDerivative_def, (hasDerivAt_waveOperator hG hτ hτ_pos hT_char).deriv]
  ring

/-- Particle evolution equation (`wpd.tex`, Eqs. `(eq:P_evol)` and `(eq:wp_conservative_system)`):
if $f$ solves the kinetic relaxation equation $D_t f + f / \tau = \mathcal{G} / \tau$, then the
surviving particle free-transport operator $\mathcal{P}_{\mathcal{T}}$ satisfies
$$D_t \mathcal{P}_{\mathcal{T}} + \frac{\mathcal{P}_{\mathcal{T}}}{\tau_0}
= \mathcal{B}_{\mathcal{T}}.$$ -/
theorem particleOperator_evolution {d : ℕ}
    {f G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x ξ : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hG : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ G p.1 ξ p.2))
    (hτ : ContDiff ℝ 1 (Function.uncurry τ))
    (hτ_pos : ∀ y s, 0 < τ y s)
    (hT_char : DifferentiableAt ℝ (fun r : ℝ ↦ T (x + r • ξ) ξ (t + r)) 0)
    (hf_diff : Differentiable ℝ (Function.uncurry fun z r ↦ f z ξ r))
    (hf_eq : ∀ y s,
      trajectoryDerivative (fun z r ↦ f z ξ r) y ξ s + f y ξ s / τ y s = G y ξ s / τ y s) :
    trajectoryDerivative (fun y s ↦ particleOperator f τ T y ξ s) x ξ t +
      particleOperator f τ T x ξ t / τ x t = horizonBoundaryFlux G τ T x ξ t := by
  have hτ_cont : Continuous (Function.uncurry τ) := (hτ.differentiable one_ne_zero).continuous
  have hsplit : ∀ y s, f y ξ s = waveOperator G τ T y ξ s + particleOperator f τ T y ξ s := by
    intro y s
    have hG_ret : Continuous (fun σ : ℝ ↦ G (y - σ • ξ) ξ (s - σ)) :=
      hG.continuous.comp ((continuous_const.sub (continuous_id.smul continuous_const)).prodMk
        (continuous_const.sub continuous_id))
    refine eq_waveOperator_add_particleOperator T hG_ret hτ_cont hτ_pos fun σ _ ↦ ?_
    let pσ : EuclideanSpace ℝ (Fin d) × ℝ := (y - σ • ξ, s - σ)
    have hpt : HasFDerivAt (Function.uncurry fun z r ↦ f z ξ r)
        (fderiv ℝ (Function.uncurry fun z r ↦ f z ξ r) pσ) pσ := (hf_diff pσ).hasFDerivAt
    obtain ⟨_, hf_sig⟩ := hasDerivAt_retarded_characteristic (h := fun z r ↦ f z ξ r) (ξ := ξ) hpt
    have hdt_val := trajectoryDerivative_eq_fderiv (ξ := ξ) hpt
    have heq_σ := hf_eq (y - σ • ξ) (s - σ)
    have hτ_ne : τ (y - σ • ξ) (s - σ) ≠ 0 := ne_of_gt (hτ_pos _ _)
    refine hf_sig.congr_deriv ?_
    rw [← hdt_val]
    have hmul :
        trajectoryDerivative (fun z r ↦ f z ξ r) (y - σ • ξ) ξ (s - σ) *
          τ (y - σ • ξ) (s - σ) + f (y - σ • ξ) ξ (s - σ) = G (y - σ • ξ) ξ (s - σ) := by
      have h1 := congrArg (· * τ (y - σ • ξ) (s - σ)) heq_σ
      simp only [add_mul, div_mul_cancel₀ _ hτ_ne] at h1
      exact h1
    field_simp
    linarith
  have hf_char : HasDerivAt (fun r : ℝ ↦ f (x + r • ξ) ξ (t + r))
      (trajectoryDerivative (fun y s ↦ f y ξ s) x ξ t) 0 := by
    have hpt := (hf_diff (x, t)).hasFDerivAt
    rw [trajectoryDerivative_eq_fderiv (ξ := ξ) hpt]
    exact hasDerivAt_characteristic hpt
  have hW_char := hasDerivAt_waveOperator hG hτ hτ_pos hT_char
  have hdP : HasDerivAt (fun r : ℝ ↦ particleOperator f τ T (x + r • ξ) ξ (t + r))
      (trajectoryDerivative (fun y s ↦ f y ξ s) x ξ t -
        (G x ξ t / τ x t - horizonBoundaryFlux G τ T x ξ t -
          waveOperator G τ T x ξ t / τ x t)) 0 := by
    refine (hf_char.sub hW_char).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    dsimp only [Pi.sub_apply]
    linarith [hsplit (x + r • ξ) (t + r)]
  rw [trajectoryDerivative_def, hdP.deriv]
  have hP_val : particleOperator f τ T x ξ t = f x ξ t - waveOperator G τ T x ξ t := by
    linarith [hsplit x t]
  rw [hP_val, sub_div]
  linarith [hf_eq x t]

/-- Forward molecular flight-time relative speed (`wpd.tex`, Eq. `(eq:horizon_relative_speed)`):
$$\left.\frac{\mathrm{d}}{\mathrm{d}s}\bigl[s - \mathcal{T}(\boldsymbol{x} + s\boldsymbol{\xi},
  \boldsymbol{\xi}, t + s)\bigr]\right|_{s = 0} = 1 - D_t \mathcal{T}.$$ -/
theorem hasDerivAt_forward_horizon_gap {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x ξ : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hT_char : DifferentiableAt ℝ (fun s : ℝ ↦ T (x + s • ξ) ξ (t + s)) 0) :
    HasDerivAt (fun s : ℝ ↦ s - T (x + s • ξ) ξ (t + s))
      (1 - trajectoryDerivative (fun y r ↦ T y ξ r) x ξ t) 0 := by
  rw [trajectoryDerivative_def]
  exact (hasDerivAt_id (0 : ℝ)).sub hT_char.hasDerivAt

end

end Papers.arxiv_2606_26915
