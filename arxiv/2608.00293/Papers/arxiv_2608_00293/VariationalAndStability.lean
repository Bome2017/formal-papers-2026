module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchuan Yang, Selim Esedoglu, "A
   Phase-Field Method for Curvature Flow of Networks with Triple Junction Drag",
   arXiv:2608.00293, https://arxiv.org/abs/2608.00293. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00293.Mobility
public import Papers.arxiv_2608_00293.PeriodicBox
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Continuous Modica–Mortola Energy Dissipation Law

Formalizes under standard Lean axioms the continuous Modica–Mortola energy dissipation identity and
non-positivity (`\eqref{eq:energydissipation}`) on periodic squares $[-L, L]^2$.

## Main declarations

- `energy_dissipation_identity`, `energy_dissipation_nonpos`: differentiation of
  `modicaMortolaEnergy` under the integral sign with periodic integration by parts, concluding
  $\frac{d}{dt} E_\varepsilon(u) \le 0$ directly from $A_W, \varepsilon, m_{TJ} > 0$ via
  `Mobility.mobilityMatrix_quad_nonneg`.

## Source correspondence

- `4-ourmodel.tex` (`\eqref{eq:dragphasefield}`,
  `\eqref{eq:energydissipation}`, `\eqref{eq:mm}`).
-/

public section

namespace Papers.arxiv_2608_00293

open scoped BigOperators Matrix Gradient

/-- Exact Modica–Mortola energy dissipation identity (`\eqref{eq:energydissipation}`) obtained by
differentiating `modicaMortolaEnergy` on the periodic square $\Omega = [-L, L]^2$ and applying
periodic integration by parts along any smooth solution of `\eqref{eq:dragphasefield}`:
$$\frac{d}{dt}\Big|_{t=t_0} E_\varepsilon(u(\cdot, t)) = -\varepsilon \int_\Omega
  \left\langle \Delta u - \varepsilon^{-2} \nabla W(u),\,
  M(\nabla u)(\Delta u - \varepsilon^{-2} \nabla W(u)) \right\rangle dx.$$ -/
theorem energy_dissipation_identity {d : ℕ}
    (A_W eps m_TJ L t₀ : ℝ) (heps : eps ≠ 0)
    (W : EuclideanSpace ℝ (Fin d) → ℝ) (hW : ContDiff ℝ 1 W)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin d))
    (hu : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2))
    (hper : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ, ∀ b : Fin 2,
      u (x + (2 * L) • EuclideanSpace.single b 1) t = u x t)
    (hPDE : ∀ x ∈ (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
        (Set.Icc (-L) L ×ˢ Set.Icc (-L) L),
      deriv (fun t ↦ u x t) t₀ =
        (mobilityMatrix A_W eps m_TJ (spatialGradMatrix (fun y ↦ u y t₀) x)).toEuclideanLin
          (spatialLaplacian (fun y ↦ u y t₀) x - (1 / eps ^ 2) • gradient W (u x t₀))) :
    let Ω := (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
      (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)
    let gradW_u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ gradient W (u x t₀)
    HasDerivAt
      (fun t ↦ modicaMortolaEnergy MeasureTheory.volume eps Ω W
        (fun x ↦ u x t) (fun x ↦ spatialGradMatrix (fun y ↦ u y t) x))
      (-eps * ∫ x in Ω,
        (∑ a : Fin d, ∑ b : Fin d,
          (spatialLaplacian (fun y ↦ u y t₀) x - (1 / eps ^ 2) • gradW_u x) a *
            mobilityMatrix A_W eps m_TJ (spatialGradMatrix (fun y ↦ u y t₀) x) a b *
            (spatialLaplacian (fun y ↦ u y t₀) x - (1 / eps ^ 2) • gradW_u x) b)
          ∂MeasureTheory.volume)
      t₀ := by
  intro Ω gradW_u
  by_cases hL : 0 ≤ L
  swap
  · have hΩ_empty : Ω = ∅ := by
      ext x
      simp only [Ω, Set.mem_image, Set.mem_prod, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_exists, not_and]
      intro p hp
      linarith [hp.1.1, hp.1.2]
    have hfun : (fun t ↦ modicaMortolaEnergy MeasureTheory.volume eps Ω W
        (fun x ↦ u x t) (fun x ↦ spatialGradMatrix (fun y ↦ u y t) x)) = fun _ ↦ 0 := by
      funext t
      rw [modicaMortolaEnergy_def, hΩ_empty, MeasureTheory.setIntegral_empty]
    have hder : (-eps * ∫ x in Ω,
        (∑ a : Fin d, ∑ b : Fin d,
          (spatialLaplacian (fun y ↦ u y t₀) x - (1 / eps ^ 2) • gradW_u x) a *
            mobilityMatrix A_W eps m_TJ (spatialGradMatrix (fun y ↦ u y t₀) x) a b *
            (spatialLaplacian (fun y ↦ u y t₀) x - (1 / eps ^ 2) • gradW_u x) b)
          ∂MeasureTheory.volume) = 0 := by
      rw [hΩ_empty, MeasureTheory.setIntegral_empty, mul_zero]
    rw [hfun, hder]
    exact hasDerivAt_const t₀ 0
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun b ↦ EuclideanSpace.single b 1
  have hu_diff : Differentiable ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2) :=
    hu.differentiable (by norm_num)
  have hfu_diff : Differentiable ℝ
      (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2)) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)
  have hfu_cont : Continuous (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2)) :=
    hu.continuous_fderiv (by norm_num)
  have hfu2_cont : Continuous
      (fderiv ℝ (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2))) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  have hut_eq : ∀ x t : _,
      deriv (fun τ ↦ u x τ) t =
        fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2) (x, t) (0, 1) := by
    intro x t
    have ha : HasDerivAt (fun τ ↦ (x, τ)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact ((hu_diff (x, t)).hasFDerivAt.comp_hasDerivAt t ha).deriv
  have hux_eq : ∀ x t b,
      fderiv ℝ (fun y ↦ u y t) x (e b) =
        fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2) (x, t) (e b, 0) := by
    intro x t b
    have hfx : HasFDerivAt (fun y ↦ (y, t))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hc := (hu_diff (x, t)).hasFDerivAt.comp x hfx
    have hfun : ((fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2) ∘ fun y ↦ (y, t)) =
        fun y ↦ u y t := rfl
    rw [hfun] at hc
    rw [hc.fderiv]
    rfl
  have hux_hasDeriv : ∀ x t b,
      HasDerivAt (fun τ ↦ fderiv ℝ (fun y ↦ u y τ) x (e b))
        (fderiv ℝ (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2))
          (x, t) (0, 1) (e b, 0)) t := by
    intro x t b
    have ha : HasDerivAt (fun τ ↦ (x, τ)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hd := (hfu_diff (x, t)).hasFDerivAt.comp_hasDerivAt t ha
    have hc := hd.clm_apply (hasDerivAt_const t (e b, (0 : ℝ)))
    have hcongr : (fun τ ↦ fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2)
        (x, τ) (e b, 0)) = fun τ ↦ fderiv ℝ (fun y ↦ u y τ) x (e b) :=
      funext fun τ ↦ (hux_eq x τ b).symm
    change HasDerivAt (fun τ ↦ fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2)
      (x, τ) (e b, 0))
      ((fderiv ℝ (fderiv ℝ fun q ↦ u q.1 q.2) (x, t) (0, 1)) (e b, 0) +
        fderiv ℝ (fun q ↦ u q.1 q.2) (x, t) 0) t at hc
    simp only [map_zero, add_zero] at hc
    rwa [hcongr] at hc
  have hut_hasFDeriv : ∀ x t,
      HasFDerivAt (fun y ↦ deriv (fun τ ↦ u y τ) t)
        (ContinuousLinearMap.comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (0, 1))
          ((fderiv ℝ (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2)) (x, t)).comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))) x := by
    intro x t
    have hfx : HasFDerivAt (fun y ↦ (y, t))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hc := (hfu_diff (x, t)).hasFDerivAt.comp x hfx
    have ha := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))).hasFDerivAt.comp x hc
    have hcongr : (⇑((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))) (0, 1)) ∘
        (fderiv ℝ fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2) ∘ fun y ↦ (y, t)) =
        fun y ↦ deriv (fun τ ↦ u y τ) t :=
      funext fun y ↦ (hut_eq y t).symm
    rwa [hcongr] at ha
  have hSymm_xt : ∀ x t b,
      fderiv ℝ (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2))
          (x, t) (0, 1) (e b, 0) =
        fderiv ℝ (fun y ↦ deriv (fun τ ↦ u y τ) t) x (e b) := by
    intro x t b
    have hs := ((hu.contDiffAt (x := (x, t))).isSymmSndFDerivAt (by norm_num)).eq
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) (e b, (0 : ℝ))
    rw [hs, (hut_hasFDeriv x t).fderiv]
    rfl
  let integrand : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦
    (eps / 2) * (∑ a : Fin d, ∑ b : Fin 2, (spatialGradMatrix (fun y ↦ u y t) x a b) ^ 2) +
      (1 / eps) * W (u x t)
  let derivIntegrand : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦
    eps * (∑ a : Fin d, ∑ b : Fin 2,
      spatialGradMatrix (fun y ↦ u y t) x a b *
        spatialGradMatrix (fun y ↦ deriv (fun τ ↦ u y τ) t) x a b) +
      (1 / eps) * fderiv ℝ W (u x t) (deriv (fun τ ↦ u x τ) t)
  have hModicaEq : ∀ t, modicaMortolaEnergy MeasureTheory.volume eps Ω W
      (fun x ↦ u x t) (fun x ↦ spatialGradMatrix (fun y ↦ u y t) x) =
      ∫ x in Ω, integrand t x ∂MeasureTheory.volume := by
    intro t
    rw [modicaMortolaEnergy_def]
    refine MeasureTheory.setIntegral_congr_fun (box_measurableSet L) fun x _ ↦ ?_
    simp [integrand, frobenius_norm_sq_eq_sum]
  have h_pt_deriv : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ,
      HasDerivAt (fun τ ↦ integrand τ x) (derivIntegrand t x) t := by
    intro x t
    have hut_at : HasDerivAt (fun τ ↦ u x τ) (deriv (fun τ ↦ u x τ) t) t := by
      have ha : HasDerivAt (fun τ ↦ (x, τ)) (0, 1) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      have hc := (hu_diff (x, t)).hasFDerivAt.comp_hasDerivAt t ha
      rwa [← hut_eq x t] at hc
    have hgrad_d : HasDerivAt
        (fun τ ↦ ∑ a : Fin d, ∑ b : Fin 2, (spatialGradMatrix (fun y ↦ u y τ) x a b) ^ 2)
        (2 * ∑ a : Fin d, ∑ b : Fin 2,
          spatialGradMatrix (fun y ↦ u y t) x a b *
            spatialGradMatrix (fun y ↦ deriv (fun τ ↦ u y τ) t) x a b) t := by
      have hsq : ∀ a : Fin d, ∀ b : Fin 2,
          HasDerivAt (fun τ ↦ (spatialGradMatrix (fun y ↦ u y τ) x a b) ^ 2)
            (2 * (spatialGradMatrix (fun y ↦ u y t) x a b *
              spatialGradMatrix (fun y ↦ deriv (fun τ ↦ u y τ) t) x a b)) t := by
        intro a b
        have hc := ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp_hasDerivAt t
          (hux_hasDeriv x t b)).pow 2
        have hcomp : fderiv ℝ (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2))
            (x, t) (0, 1) (e b, 0) a =
            spatialGradMatrix (fun y ↦ deriv (fun τ ↦ u y τ) t) x a b := by
          rw [hSymm_xt x t b]
          rfl
        have hc_eq : ((⇑(EuclideanSpace.proj (𝕜 := ℝ) a) ∘
            fun τ ↦ fderiv ℝ (fun y ↦ u y τ) x (e b)) ^ 2) =
            fun τ ↦ (spatialGradMatrix (fun y ↦ u y τ) x a b) ^ 2 := by
          funext τ
          rfl
        rw [hc_eq] at hc
        convert hc using 1
        simp only [EuclideanSpace.coe_proj, e, spatialGradMatrix_apply, hcomp]
        norm_num
        ring
      have hsum : HasDerivAt
          (fun τ ↦ ∑ a : Fin d, ∑ b : Fin 2, (spatialGradMatrix (fun y ↦ u y τ) x a b) ^ 2)
          (∑ a : Fin d, ∑ b : Fin 2,
            2 * (spatialGradMatrix (fun y ↦ u y t) x a b *
              spatialGradMatrix (fun y ↦ deriv (fun τ ↦ u y τ) t) x a b)) t :=
        HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ hsq a b
      have hmul_sum : 2 * ∑ a : Fin d, ∑ b : Fin 2,
          spatialGradMatrix (fun y ↦ u y t) x a b *
            spatialGradMatrix (fun y ↦ deriv (fun τ ↦ u y τ) t) x a b =
          ∑ a : Fin d, ∑ b : Fin 2,
            2 * (spatialGradMatrix (fun y ↦ u y t) x a b *
              spatialGradMatrix (fun y ↦ deriv (fun τ ↦ u y τ) t) x a b) := by
        simp_rw [Finset.mul_sum]
      rwa [hmul_sum]
    have hW_d : HasDerivAt (fun τ ↦ W (u x τ))
        (fderiv ℝ W (u x t) (deriv (fun τ ↦ u x τ) t)) t :=
      (hW.differentiable (by norm_num) (u x t)).hasFDerivAt.comp_hasDerivAt t hut_at
    have hfull := (hgrad_d.const_mul (eps / 2)).add (hW_d.const_mul (1 / eps))
    convert hfull using 1
    simp [derivIntegrand]
    ring
  have hF_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ integrand p.1 p.2) := by
    have hgrad_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        ∑ a : Fin d, ∑ b : Fin 2, (spatialGradMatrix (fun y ↦ u y p.1) p.2 a b) ^ 2) :=
      continuous_sum_univ _ fun a ↦ continuous_sum_univ _ fun b ↦ by
        have hcomp : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
            fderiv ℝ (fun y ↦ u y p.1) p.2 (e b) a) := by
          simp_rw [hux_eq]
          exact (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
            ((hfu_cont.comp (continuous_snd.prodMk continuous_fst)).clm_apply continuous_const)
        exact hcomp.pow 2
    have hu_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ u p.2 p.1) :=
      hu.continuous.comp (continuous_snd.prodMk continuous_fst)
    exact (continuous_const.mul hgrad_c).add
      (continuous_const.mul ((hW.continuous (n := 1)).comp hu_c))
  have hd_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ derivIntegrand p.1 p.2) := by
    have hgrad_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        ∑ a : Fin d, ∑ b : Fin 2,
          spatialGradMatrix (fun y ↦ u y p.1) p.2 a b *
            spatialGradMatrix (fun y ↦ deriv (fun τ ↦ u y τ) p.1) p.2 a b) :=
      continuous_sum_univ _ fun a ↦ continuous_sum_univ _ fun b ↦ by
        have hc1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
            spatialGradMatrix (fun y ↦ u y p.1) p.2 a b) := by
          have hcongr : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
              spatialGradMatrix (fun y ↦ u y p.1) p.2 a b) =
              fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
                fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2)
                  (p.2, p.1) (e b, 0) a := by
            funext ⟨t, x⟩
            simp [spatialGradMatrix_apply, ← hux_eq x t b, e]
          rw [hcongr]
          exact (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
            ((hfu_cont.comp (continuous_snd.prodMk continuous_fst)).clm_apply continuous_const)
        have hc2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
            spatialGradMatrix (fun y ↦ deriv (fun τ ↦ u y τ) p.1) p.2 a b) := by
          have hcongr : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
              spatialGradMatrix (fun y ↦ deriv (fun τ ↦ u y τ) p.1) p.2 a b) =
              fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
                fderiv ℝ (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2))
                  (p.2, p.1) (0, 1) (e b, 0) a := by
            funext ⟨t, x⟩
            simp [spatialGradMatrix_apply, ← hSymm_xt x t b, e]
          rw [hcongr]
          exact (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
            (((hfu2_cont.comp (continuous_snd.prodMk continuous_fst)).clm_apply
              continuous_const).clm_apply continuous_const)
        exact hc1.mul hc2
    have hW_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ W (u p.2 p.1) (deriv (fun τ ↦ u p.2 τ) p.1)) := by
      have hu_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ u p.2 p.1) :=
        hu.continuous.comp (continuous_snd.prodMk continuous_fst)
      have hfW_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ W (u p.2 p.1)) :=
        (hW.continuous_fderiv (by norm_num)).comp hu_c
      have hut_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          deriv (fun τ ↦ u p.2 τ) p.1) := by
        simp_rw [hut_eq]
        exact (hfu_cont.comp (continuous_snd.prodMk continuous_fst)).clm_apply continuous_const
      exact hfW_c.clm_apply hut_c
    exact (continuous_const.mul hgrad_c).add (continuous_const.mul hW_c)
  let δ : ℝ := 1
  have hδ : (0 : ℝ) < δ := zero_lt_one
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t₀ - δ) (b := t₀ + δ)).prod
    (box_isCompact L)).image hd_cont.abs |>.bddAbove
  let bound : ℝ := max C 0
  have hs : Set.Ioo (t₀ - δ) (t₀ + δ) ∈ nhds t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ t in nhds t₀, MeasureTheory.AEStronglyMeasurable (integrand t)
      (MeasureTheory.volume.restrict Ω) := by
    filter_upwards [hs] with t _
    exact (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.aestronglyMeasurable
      (box_measurableSet L)
  have hF_int : MeasureTheory.Integrable (integrand t₀) (MeasureTheory.volume.restrict Ω) :=
    (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (box_isCompact L)
  have hd_meas : MeasureTheory.AEStronglyMeasurable (derivIntegrand t₀)
      (MeasureTheory.volume.restrict Ω) :=
    (hd_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.aestronglyMeasurable
      (box_measurableSet L)
  have h_bound : ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω),
      ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ‖derivIntegrand t x‖ ≤ bound := by
    refine (MeasureTheory.ae_restrict_mem (box_measurableSet L)).mono fun x hx t ht ↦ ?_
    exact le_trans (hC ⟨(t, x), ⟨⟨ht.1.le, ht.2.le⟩, hx⟩, rfl⟩) (le_max_left _ _)
  have h_bound_int : MeasureTheory.Integrable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ bound)
      (MeasureTheory.volume.restrict Ω) :=
    MeasureTheory.integrableOn_const (box_volume_ne_top L) (by finiteness)
  have h_diff_ae : ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω),
      ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), HasDerivAt (fun τ ↦ integrand τ x)
        (derivIntegrand t x) t :=
    Filter.Eventually.of_forall fun x t _ ↦ h_pt_deriv x t
  have hParam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hd_meas
    h_bound h_bound_int h_diff_ae).2
  have hu0_c2 : ContDiff ℝ 2 (fun y ↦ u y t₀) :=
    hu.comp (contDiff_id.prodMk contDiff_const)
  have hut0_c1 : ContDiff ℝ 1 (fun y ↦ deriv (fun τ ↦ u y τ) t₀) := by
    have heq : (fun y ↦ deriv (fun τ ↦ u y τ) t₀) = fun y ↦
        fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2) (y, t₀) (0, 1) :=
      funext fun y ↦ hut_eq y t₀
    rw [heq]
    have hcd := (hu.fderiv_right (m := 1) (by norm_num)).comp
      (contDiff_id.prodMk (contDiff_const (c := t₀)))
    exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))).contDiff.comp hcd
  have hper_ut0 : ∀ x b, deriv (fun τ ↦ u (x + (2 * L) • e b) τ) t₀ =
      deriv (fun τ ↦ u x τ) t₀ := fun x b ↦ by
    congr 1
    funext τ
    exact hper x τ b
  have hibp := periodic_box_ibp_component hL (fun y ↦ u y t₀) (fun y ↦ deriv (fun τ ↦ u y τ) t₀)
    hu0_c2 hut0_c1 (fun x b ↦ hper x t₀ b) hper_ut0
  have hW_inner'' : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ W (u x t₀) (deriv (fun τ ↦ u x τ) t₀) =
        inner ℝ (gradW_u x) (deriv (fun τ ↦ u x τ) t₀) := by
    intro x
    have hgrad := (hW.differentiable (by norm_num) (u x t₀)).hasGradientAt
    have hfd := hgrad.hasFDerivAt
    have h1 := ((hW.differentiable (by norm_num) (u x t₀)).hasFDerivAt).unique hfd
    have h2 : fderiv ℝ W (u x t₀) (deriv (fun τ ↦ u x τ) t₀) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient W (u x t₀)))
          (deriv (fun τ ↦ u x τ) t₀) := by
      rw [h1]
    simp [gradW_u, h2]
  have h1_int : MeasureTheory.IntegrableOn (fun x ↦ eps * ∑ a : Fin d, ∑ b : Fin 2,
      spatialGradMatrix (fun y ↦ u y t₀) x a b *
        spatialGradMatrix (fun y ↦ deriv (fun τ ↦ u y τ) t₀) x a b) Ω MeasureTheory.volume := by
    have hcont : Continuous (fun x ↦ eps * ∑ a : Fin d, ∑ b : Fin 2,
        spatialGradMatrix (fun y ↦ u y t₀) x a b *
          spatialGradMatrix (fun y ↦ deriv (fun τ ↦ u y τ) t₀) x a b) :=
      continuous_const.mul (continuous_sum_univ _ fun a ↦ continuous_sum_univ _ fun b ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
          ((hu0_c2.continuous_fderiv (by norm_num)).clm_apply continuous_const)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
            ((hut0_c1.continuous_fderiv (by norm_num)).clm_apply continuous_const)))
    exact hcont.continuousOn.integrableOn_compact (box_isCompact L)
  have h2_int : MeasureTheory.IntegrableOn (fun x ↦
      (1 / eps) * fderiv ℝ W (u x t₀) (deriv (fun τ ↦ u x τ) t₀)) Ω MeasureTheory.volume := by
    have hcont : Continuous (fun x ↦
        (1 / eps) * fderiv ℝ W (u x t₀) (deriv (fun τ ↦ u x τ) t₀)) :=
      continuous_const.mul
        (((hW.continuous_fderiv (by norm_num)).comp hu0_c2.continuous).clm_apply
          hut0_c1.continuous)
    exact hcont.continuousOn.integrableOn_compact (box_isCompact L)
  have hlap_u0_cont : Continuous (spatialLaplacian (fun y ↦ u y t₀)) :=
    continuous_sum_univ _ fun b ↦
      continuous_snd_dir_deriv (fun y ↦ u y t₀) hu0_c2 (EuclideanSpace.single b 1)
  have hsum_int : (∫ x in Ω, derivIntegrand t₀ x ∂MeasureTheory.volume) =
      -eps * ∫ x in Ω,
        inner ℝ (spatialLaplacian (fun y ↦ u y t₀) x - (1 / eps ^ 2) • gradW_u x)
          (deriv (fun τ ↦ u x τ) t₀) ∂MeasureTheory.volume := by
    have h2_i0 : MeasureTheory.IntegrableOn
        (fun x ↦ fderiv ℝ W (u x t₀) (deriv (fun τ ↦ u x τ) t₀)) Ω MeasureTheory.volume :=
      (((hW.continuous_fderiv (by norm_num)).comp hu0_c2.continuous).clm_apply
        hut0_c1.continuous).continuousOn.integrableOn_compact (box_isCompact L)
    have hsplit : (∫ x in Ω, derivIntegrand t₀ x ∂MeasureTheory.volume) =
        eps * (∫ x in Ω, ∑ a : Fin d, ∑ b : Fin 2,
            spatialGradMatrix (fun y ↦ u y t₀) x a b *
              spatialGradMatrix (fun y ↦ deriv (fun τ ↦ u y τ) t₀) x a b ∂MeasureTheory.volume) +
          (1 / eps) * (∫ x in Ω, fderiv ℝ W (u x t₀) (deriv (fun τ ↦ u x τ) t₀)
            ∂MeasureTheory.volume) := by
      rw [show (fun x ↦ derivIntegrand t₀ x) = fun x ↦
          eps * (∑ a : Fin d, ∑ b : Fin 2,
            spatialGradMatrix (fun y ↦ u y t₀) x a b *
              spatialGradMatrix (fun y ↦ deriv (fun τ ↦ u y τ) t₀) x a b) +
            (1 / eps) * fderiv ℝ W (u x t₀) (deriv (fun τ ↦ u x τ) t₀) from rfl]
      rw [MeasureTheory.integral_add h1_int h2_int]
      have ha1 : (∫ x in Ω, eps * ∑ a : Fin d, ∑ b : Fin 2,
          spatialGradMatrix (fun y ↦ u y t₀) x a b *
            spatialGradMatrix (fun y ↦ deriv (fun τ ↦ u y τ) t₀) x a b ∂MeasureTheory.volume) =
          eps * ∫ x in Ω, ∑ a : Fin d, ∑ b : Fin 2,
            spatialGradMatrix (fun y ↦ u y t₀) x a b *
              spatialGradMatrix (fun y ↦ deriv (fun τ ↦ u y τ) t₀) x a b ∂MeasureTheory.volume :=
        MeasureTheory.integral_const_mul eps _
      have ha2 : (∫ x in Ω, (1 / eps) * fderiv ℝ W (u x t₀) (deriv (fun τ ↦ u x τ) t₀)
          ∂MeasureTheory.volume) =
          (1 / eps) * ∫ x in Ω, fderiv ℝ W (u x t₀) (deriv (fun τ ↦ u x τ) t₀)
            ∂MeasureTheory.volume :=
        MeasureTheory.integral_const_mul (1 / eps) _
      rw [ha1, ha2]
    rw [hsplit, hibp]
    have hlap_i : MeasureTheory.IntegrableOn (fun x ↦
        inner ℝ (spatialLaplacian (fun y ↦ u y t₀) x) (deriv (fun τ ↦ u x τ) t₀))
        Ω MeasureTheory.volume :=
      (hlap_u0_cont.inner hut0_c1.continuous).continuousOn.integrableOn_compact (box_isCompact L)
    have hW_i : MeasureTheory.IntegrableOn (fun x ↦
        inner ℝ (gradW_u x) (deriv (fun τ ↦ u x τ) t₀)) Ω MeasureTheory.volume := by
      have hcongr : (fun x ↦ inner ℝ (gradW_u x) (deriv (fun τ ↦ u x τ) t₀)) =
          fun x ↦ fderiv ℝ W (u x t₀) (deriv (fun τ ↦ u x τ) t₀) :=
        funext fun x ↦ (hW_inner'' x).symm
      rw [hcongr]
      exact h2_i0
    have hcomb : (∫ x in Ω,
        inner ℝ (spatialLaplacian (fun y ↦ u y t₀) x - (1 / eps ^ 2) • gradW_u x)
          (deriv (fun τ ↦ u x τ) t₀) ∂MeasureTheory.volume) =
        (∫ x in Ω, inner ℝ (spatialLaplacian (fun y ↦ u y t₀) x) (deriv (fun τ ↦ u x τ) t₀)
          ∂MeasureTheory.volume) -
        (1 / eps ^ 2) * ∫ x in Ω, inner ℝ (gradW_u x) (deriv (fun τ ↦ u x τ) t₀)
          ∂MeasureTheory.volume := by
      have hpt : (fun x ↦
          inner ℝ (spatialLaplacian (fun y ↦ u y t₀) x - (1 / eps ^ 2) • gradW_u x)
            (deriv (fun τ ↦ u x τ) t₀)) =
          fun x ↦ inner ℝ (spatialLaplacian (fun y ↦ u y t₀) x) (deriv (fun τ ↦ u x τ) t₀) -
            (1 / eps ^ 2) * inner ℝ (gradW_u x) (deriv (fun τ ↦ u x τ) t₀) := by
        ext x
        rw [inner_sub_left, real_inner_smul_left]
      rw [hpt, MeasureTheory.integral_sub hlap_i (hW_i.const_mul (1 / eps ^ 2)),
        MeasureTheory.integral_const_mul]
    rw [hcomb]
    simp_rw [hW_inner'']
    field_simp [heps]
    ring
  have hRHS :
      (∫ x in Ω, inner ℝ (spatialLaplacian (fun y ↦ u y t₀) x - (1 / eps ^ 2) • gradW_u x)
          (deriv (fun τ ↦ u x τ) t₀) ∂MeasureTheory.volume) =
        ∫ x in Ω,
          (∑ a : Fin d, ∑ b : Fin d,
            (spatialLaplacian (fun y ↦ u y t₀) x - (1 / eps ^ 2) • gradW_u x) a *
              mobilityMatrix A_W eps m_TJ (spatialGradMatrix (fun y ↦ u y t₀) x) a b *
              (spatialLaplacian (fun y ↦ u y t₀) x - (1 / eps ^ 2) • gradW_u x) b)
          ∂MeasureTheory.volume := by
    refine MeasureTheory.setIntegral_congr_fun (box_measurableSet L) fun x hx ↦ ?_
    rw [hPDE x hx, inner_toEuclideanLin_eq_sum]
  rw [← hRHS, ← hsum_int]
  have hfun : (fun t ↦ modicaMortolaEnergy MeasureTheory.volume eps Ω W
      (fun x ↦ u x t) (fun x ↦ spatialGradMatrix (fun y ↦ u y t) x)) =
      fun t ↦ ∫ x in Ω, integrand t x ∂MeasureTheory.volume :=
    funext hModicaEq
  rwa [hfun]

/-- Energy dissipation non-positivity (`\eqref{eq:energydissipation}`) derived directly from
`0 < A_W`, `0 < eps`, and `0 < m_TJ` via `Mobility.mobilityMatrix_quad_nonneg`:
$$\frac{d}{dt}\Big|_{t=t_0} E_\varepsilon(u(\cdot, t)) \le 0.$$ -/
theorem energy_dissipation_nonpos {d : ℕ}
    (A_W eps m_TJ L t₀ : ℝ)
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ)
    (W : EuclideanSpace ℝ (Fin d) → ℝ) (hW : ContDiff ℝ 1 W)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin d))
    (hu : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2))
    (hper : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ, ∀ b : Fin 2,
      u (x + (2 * L) • EuclideanSpace.single b 1) t = u x t)
    (hPDE : ∀ x ∈ (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
        (Set.Icc (-L) L ×ˢ Set.Icc (-L) L),
      deriv (fun t ↦ u x t) t₀ =
        (mobilityMatrix A_W eps m_TJ (spatialGradMatrix (fun y ↦ u y t₀) x)).toEuclideanLin
          (spatialLaplacian (fun y ↦ u y t₀) x - (1 / eps ^ 2) • gradient W (u x t₀))) :
    let Ω := (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
      (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)
    HasDerivAt
      (fun t ↦ modicaMortolaEnergy MeasureTheory.volume eps Ω W
        (fun x ↦ u x t) (fun x ↦ spatialGradMatrix (fun y ↦ u y t) x))
      (-eps * ∫ x in Ω,
        (∑ a : Fin d, ∑ b : Fin d,
          (spatialLaplacian (fun y ↦ u y t₀) x - (1 / eps ^ 2) • gradient W (u x t₀)) a *
            mobilityMatrix A_W eps m_TJ (spatialGradMatrix (fun y ↦ u y t₀) x) a b *
            (spatialLaplacian (fun y ↦ u y t₀) x - (1 / eps ^ 2) • gradient W (u x t₀)) b)
          ∂MeasureTheory.volume)
      t₀ ∧
      -eps * ∫ x in Ω,
        (∑ a : Fin d, ∑ b : Fin d,
          (spatialLaplacian (fun y ↦ u y t₀) x - (1 / eps ^ 2) • gradient W (u x t₀)) a *
            mobilityMatrix A_W eps m_TJ (spatialGradMatrix (fun y ↦ u y t₀) x) a b *
            (spatialLaplacian (fun y ↦ u y t₀) x - (1 / eps ^ 2) • gradient W (u x t₀)) b)
          ∂MeasureTheory.volume ≤ 0 := by
  intro Ω
  refine ⟨energy_dissipation_identity A_W eps m_TJ L t₀ heps.ne' W hW u hu hper hPDE, ?_⟩
  have hnn : 0 ≤ ∫ x in Ω,
      (∑ a : Fin d, ∑ b : Fin d,
        (spatialLaplacian (fun y ↦ u y t₀) x - (1 / eps ^ 2) • gradient W (u x t₀)) a *
          mobilityMatrix A_W eps m_TJ (spatialGradMatrix (fun y ↦ u y t₀) x) a b *
          (spatialLaplacian (fun y ↦ u y t₀) x - (1 / eps ^ 2) • gradient W (u x t₀)) b)
      ∂MeasureTheory.volume := by
    refine MeasureTheory.setIntegral_nonneg (box_measurableSet L) fun x _ ↦ ?_
    exact mobilityMatrix_quad_nonneg hA heps hm (spatialGradMatrix (fun y ↦ u y t₀) x) _
  nlinarith

end Papers.arxiv_2608_00293
