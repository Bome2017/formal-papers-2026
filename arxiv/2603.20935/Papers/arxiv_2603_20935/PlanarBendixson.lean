module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Periodic
   solutions of nonlinear control systems with switching: a Lie-algebraic and contraction
   approach", arXiv:2603.20935 (v3), https://arxiv.org/abs/2603.20935, DOI:
   https://doi.org/10.1109/LCSYS.2026.3712781. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20935.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.Complex.Conformal.SimplyConnected

import PaperLib.Analysis.ODE.Bendixson
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Green.Jordan

/-!
# Planar Complexification, Periodic Extension, and Autonomous Bendixson–Dulac Theory

Planar Bendixson–Dulac infrastructure for `arXiv:2603.20935v3` (*Periodic solutions of nonlinear
control systems with switching: a Lie-algebraic and contraction approach*):

1. **Planar complex isomorphism & divergence bridge**: continuous linear equivalence
   `euclideanTwoEquivComplex : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ`, coordinate-projection
   identities, and equivalence between `divergence` (`jacobianMatrix` trace) and complex partial
   derivatives `∂ₓ X + ∂ᵧ Y` (`divergence_eq_complex_div`, `divergence_smul_eq_complex_div`).
2. **Global periodic extension & minimal-period Jordan curve extraction**: extending a closed
   `[0, T]` ODE trajectory `y` (`y 0 = y T`) via `periodicExtension T y` to a global `HasDerivAt`
   solution on `ℝ` (`hasDerivAt_periodicExtension_of_hasDerivWithinAt_Icc`), and extracting a
   minimal positive period `T₀ ∈ (0, T]` on which `x` is injective on `[0, T₀)`
   (`exists_minimalPeriod_injective_of_nonconst_periodic`) via forward and time-reversed ODE
   uniqueness (`eqOn_Ici_of_contDiffOn_open`, proved directly from Mathlib's
   `ODE_solution_unique_of_mem_Icc_right`).
3. **Generalized almost-everywhere Bendixson–Dulac criterion & equilibrium equivalences**:
   non-existence of non-constant periodic orbits on simply connected open planar domains `D` when
   `divergence (ρ • F) > 0` or `< 0` a.e. on `D` (`not_nonconst_periodic_of_ae_div_smul_pos`,
   `not_nonconst_periodic_of_ae_div_smul_neg`), and fixed-point equilibrium characterizations
   `HasFlowValue D F T x₀ x₀ ↔ F x₀ = 0` (`hasFlowValue_fixed_iff_eq_zero_of_ae_div_smul_pos`,
   `_neg`, and `ρ = ±1` specializations `_of_ae_div_pos`, `_of_ae_div_neg`).

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 3: engine for Corollary 1 (`\label{cor1}`, `L261-269` in
  `arXiv:2603.20935v3`, `\eqref{divcond}`) and its constant-multiplier specialization (`ρ ≡ ±1`,
  Section 4.1 `L556`; `v1` Theorem 2 and Remark 2).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2603_20935

noncomputable section

/-! ### 1. Planar Complexification and Divergence Bridge -/

section PlanarComplexBridge

private def planarIsoComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' c x := by apply Complex.ext <;> simp
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv z := by
    apply Complex.ext <;> rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    dsimp
    ring

/-- Continuous `ℝ`-linear equivalence `EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ` sending
`x ↦ ⟨x 0, x 1⟩` with inverse `z ↦ WithLp.toLp 2 ![z.re, z.im]`. -/
def euclideanTwoEquivComplex : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  planarIsoComplex.toContinuousLinearEquiv

@[simp]
theorem euclideanTwoEquivComplex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanTwoEquivComplex x = ⟨x 0, x 1⟩ := by
  rfl

@[simp]
theorem euclideanTwoEquivComplex_symm_apply (z : ℂ) :
    euclideanTwoEquivComplex.symm z = WithLp.toLp 2 ![z.re, z.im] := by
  rfl

/-- First coordinate of `euclideanTwoEquivComplex.symm z`. -/
theorem euclideanTwoEquivComplex_symm_apply_zero (z : ℂ) :
    euclideanTwoEquivComplex.symm z 0 = z.re := by
  rfl

/-- Second coordinate of `euclideanTwoEquivComplex.symm z`. -/
theorem euclideanTwoEquivComplex_symm_apply_one (z : ℂ) :
    euclideanTwoEquivComplex.symm z 1 = z.im := by
  rfl

/-- `euclideanTwoEquivComplex` preserves simple connectivity of subsets. -/
theorem isSimplyConnected_image_euclideanTwoEquivComplex_iff
    {D : Set (EuclideanSpace ℝ (Fin 2))} :
    IsSimplyConnected (euclideanTwoEquivComplex '' D) ↔ IsSimplyConnected D :=
  euclideanTwoEquivComplex.toHomeomorph.isSimplyConnected_image

/-- Negating a vector field negates its spatial divergence. -/
theorem divergence_neg {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    divergence (fun y ↦ -F y) x = -divergence F x := by
  have hfn : (fun y ↦ -F y) = -F := rfl
  rw [divergence_eq_trace, divergence_eq_trace, hfn, fderiv_neg]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (-(fderiv ℝ F x).toLinearMap) = _
  rw [map_neg]

/-- Spatial divergence of a differentiable vector field `F : ℝ² → ℝ²` equals the complexified
partial-derivative sum `∂ₓ X + ∂ᵧ Y`. -/
theorem divergence_eq_complex_div
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {z : ℂ}
    (hF : DifferentiableAt ℝ F (euclideanTwoEquivComplex.symm z)) :
    divergence F (euclideanTwoEquivComplex.symm z) =
      fderiv ℝ (fun w ↦ F (euclideanTwoEquivComplex.symm w) 0) z 1 +
        fderiv ℝ (fun w ↦ F (euclideanTwoEquivComplex.symm w) 1) z Complex.I := by
  let e := euclideanTwoEquivComplex
  let eCLM : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := e.symm
  have hcomp : ∀ i : Fin 2,
      HasFDerivAt (fun w ↦ F (e.symm w) i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp ((fderiv ℝ F (e.symm z)).comp eCLM)) z := by
    intro i
    have h1 : HasFDerivAt (fun w ↦ F (e.symm w)) ((fderiv ℝ F (e.symm z)).comp eCLM) z :=
      hF.hasFDerivAt.comp z eCLM.hasFDerivAt
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z h1
  have h1_eq : eCLM 1 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i
    · change euclideanTwoEquivComplex.symm 1 0 = (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0
      rw [euclideanTwoEquivComplex_symm_apply_zero]
      simp
    · change euclideanTwoEquivComplex.symm 1 1 = (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1
      rw [euclideanTwoEquivComplex_symm_apply_one]
      simp
  have hI_eq : eCLM Complex.I = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i
    · change euclideanTwoEquivComplex.symm Complex.I 0 =
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0
      rw [euclideanTwoEquivComplex_symm_apply_zero]
      simp
    · change euclideanTwoEquivComplex.symm Complex.I 1 =
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1
      rw [euclideanTwoEquivComplex_symm_apply_one]
      simp
  rw [(hcomp 0).fderiv, (hcomp 1).fderiv]
  simp only [ContinuousLinearMap.comp_apply, h1_eq, hI_eq]
  rw [divergence_def, Matrix.trace_fin_two, jacobianMatrix_apply, jacobianMatrix_apply]
  rfl

/-- Spatial divergence of `y ↦ ρ y • F y` equals `∂ₓ (ρ X) + ∂ᵧ (ρ Y)` on `ℂ`. -/
theorem divergence_smul_eq_complex_div
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} {z : ℂ}
    (hρ : DifferentiableAt ℝ ρ (euclideanTwoEquivComplex.symm z))
    (hF : DifferentiableAt ℝ F (euclideanTwoEquivComplex.symm z)) :
    divergence (fun y ↦ ρ y • F y) (euclideanTwoEquivComplex.symm z) =
      fderiv ℝ (fun w ↦ ρ (euclideanTwoEquivComplex.symm w) *
          F (euclideanTwoEquivComplex.symm w) 0) z 1 +
        fderiv ℝ (fun w ↦ ρ (euclideanTwoEquivComplex.symm w) *
          F (euclideanTwoEquivComplex.symm w) 1) z Complex.I := by
  have hdiv := divergence_eq_complex_div (F := fun y ↦ ρ y • F y) (hρ.smul hF)
  simpa only [PiLp.smul_apply, smul_eq_mul] using hdiv

end PlanarComplexBridge

/-! ### 2. Periodic Extension and Minimal-Period Jordan Curve Extraction -/

section PeriodicExtensionAndMinimalPeriod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When `u 0 = u τ` (`0 < τ`), `periodicExtension τ u` agrees with `u` on the closed interval
`Icc 0 τ`. -/
theorem periodicExtension_eqOn_Icc {V : Type*} {τ : ℝ} (hτ : 0 < τ) {u : ℝ → V}
    (hu0τ : u 0 = u τ) :
    EqOn (periodicExtension τ u) u (Icc 0 τ) := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hper := (periodicExtension_periodic hτ.ne' u 0).symm
    rw [zero_add] at hper
    rw [← hper, periodicExtension_eqOn_Ico hτ u ⟨le_rfl, hτ⟩, hu0τ]
  · exact periodicExtension_eqOn_Ico hτ u ⟨ht.1, hlt⟩

/-- Extending a closed `[0, T]` solution (`0 < T`, `y 0 = y T`) of `y' = F(y)` via
`periodicExtension T y` yields a global `HasDerivAt` solution of `y' = F(y)` on `ℝ`. -/
theorem hasDerivAt_periodicExtension_of_hasDerivWithinAt_Icc
    {F : E → E} {T : ℝ} (hT : 0 < T) {y : ℝ → E} (hy0T : y 0 = y T)
    (hy_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t) :
    ∀ t : ℝ, HasDerivAt (periodicExtension T y) (F (periodicExtension T y t)) t := by
  let yPer := periodicExtension T y
  have hper : Function.Periodic yPer T := periodicExtension_periodic hT.ne' y
  have hyPer_zero : yPer 0 = y 0 := periodicExtension_eqOn_Ico hT y ⟨le_rfl, hT⟩
  have hderiv_Ico : ∀ r ∈ Ico 0 T, HasDerivAt yPer (F (yPer r)) r := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hpos
    · have hIcc_GE : Icc (0 : ℝ) T ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE hT
      have hIco_GE : Ico (0 : ℝ) T ∈ 𝓝[≥] (0 : ℝ) := by
        have h1 : Ici (0 : ℝ) ∩ Ioo (-1 : ℝ) T ∈ 𝓝[≥] (0 : ℝ) :=
          Filter.inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num) hT))
        exact Filter.mem_of_superset h1 fun s hs ↦ ⟨hs.1, hs.2.2⟩
      have hd_GE : HasDerivWithinAt yPer (F (yPer 0)) (Ici 0) 0 := by
        have hd0 := (hy_deriv 0 ⟨le_rfl, hT.le⟩).mono_of_mem_nhdsWithin hIcc_GE
        have hev : yPer =ᶠ[𝓝[≥] (0 : ℝ)] y :=
          eventually_of_mem hIco_GE fun s hs ↦ periodicExtension_eqOn_Ico hT y hs
        rw [hyPer_zero]
        exact hd0.congr_of_eventuallyEq hev hyPer_zero
      have hIcc_LE : Icc (-T) (0 : ℝ) ∈ 𝓝[≤] (0 : ℝ) := Icc_mem_nhdsLE (neg_lt_zero.mpr hT)
      have hIoc_LE : Ioc (-T) (0 : ℝ) ∈ 𝓝[≤] (0 : ℝ) := Ioc_mem_nhdsLE (neg_lt_zero.mpr hT)
      have hd_LE : HasDerivWithinAt yPer (F (yPer 0)) (Iic 0) 0 := by
        have hmaps : MapsTo (fun s ↦ s + T) (Icc (-T) 0) (Icc 0 T) := fun s hs ↦
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hshift_deriv :
            HasDerivWithinAt (fun s ↦ y (s + T)) (F (y T)) (Icc (-T) 0) 0 := by
          have hy_deriv_0T :
              HasDerivWithinAt y (F (y (0 + T))) (Icc 0 T) (0 + T) := by
            simpa only [zero_add] using hy_deriv T ⟨hT.le, le_rfl⟩
          have hdT := hy_deriv_0T.scomp (0 : ℝ)
            ((hasDerivAt_id' (0 : ℝ)).add_const T).hasDerivWithinAt hmaps
          simpa only [Function.comp_def, zero_add, one_smul] using hdT
        have hshift_LE : HasDerivWithinAt (fun s ↦ y (s + T)) (F (y T)) (Iic 0) 0 :=
          hshift_deriv.mono_of_mem_nhdsWithin hIcc_LE
        have hev_LE : yPer =ᶠ[𝓝[≤] (0 : ℝ)] fun s ↦ y (s + T) := by
          refine eventually_of_mem hIoc_LE fun s hs ↦ ?_
          dsimp only
          rcases eq_or_lt_of_le hs.2 with rfl | hslt
          · rw [zero_add, hyPer_zero, hy0T]
          · have hsT : s + T ∈ Ico 0 T := ⟨by linarith [hs.1], by linarith⟩
            have hper_s : yPer (s + T) = yPer s := hper s
            rw [← hper_s]
            exact periodicExtension_eqOn_Ico hT y hsT
        have h0_eq : yPer 0 = y (0 + T) := by rw [zero_add, hyPer_zero, hy0T]
        have hF_eq : F (yPer 0) = F (y T) := by rw [hyPer_zero, hy0T]
        rw [hF_eq]
        exact hshift_LE.congr_of_eventuallyEq hev_LE h0_eq
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
      exact hd_LE.union hd_GE
    · have hIoo_nhds : Ioo 0 T ∈ 𝓝 r := Ioo_mem_nhds hpos hr.2
      have hd_y : HasDerivAt y (F (y r)) r :=
        (hy_deriv r (Ico_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hpos hr.2)
      have hev : yPer =ᶠ[𝓝 r] y :=
        eventually_of_mem hIoo_nhds fun s hs ↦
          periodicExtension_eqOn_Ico hT y (Ioo_subset_Ico_self hs)
      have hr_eq : yPer r = y r := periodicExtension_eqOn_Ico hT y hr
      rw [hr_eq]
      exact hd_y.congr_of_eventuallyEq hev
  intro t
  let k : ℤ := ⌊t / T⌋
  let r : ℝ := t - (k : ℝ) * T
  have hr_mem : r ∈ Ico 0 T := by
    refine ⟨?_, ?_⟩
    · have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (t / T)) hT.le
      rw [div_mul_cancel₀ _ hT.ne'] at hfl
      dsimp [r]; linarith
    · have hfl := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / T)) hT
      rw [div_mul_cancel₀ _ hT.ne'] at hfl
      dsimp [r]; linarith
  have hd_r := hderiv_Ico r hr_mem
  have hcomp : HasDerivAt (fun s ↦ yPer (s - (k : ℝ) * T)) (F (yPer r)) t := by
    have hd := hd_r.scomp t ((hasDerivAt_id' t).sub_const ((k : ℝ) * T))
    simpa only [Function.comp_def, one_smul] using hd
  have hfun_eq : (fun s ↦ yPer (s - (k : ℝ) * T)) = yPer := by
    ext s
    have h1 := (hper.int_mul k (s - (k : ℝ) * T)).symm
    simpa [sub_add_cancel] using h1
  have hval_eq : yPer r = yPer t := by
    have h1 := (hper.int_mul k r).symm
    simpa [r, sub_add_cancel] using h1
  rw [hfun_eq, hval_eq] at hcomp
  exact hcomp

private lemma eqOn_Ici_of_contDiffOn_open {U : Set E} (hU : IsOpen U) {v : E → E}
    (hv : ContDiffOn ℝ 1 v U) {γ₁ γ₂ : ℝ → E}
    (hγ₁ : ∀ t ∈ Ici (0 : ℝ), γ₁ t ∈ U ∧ HasDerivWithinAt γ₁ (v (γ₁ t)) (Ici 0) t)
    (hγ₂ : ∀ t ∈ Ici (0 : ℝ), γ₂ t ∈ U ∧ HasDerivWithinAt γ₂ (v (γ₂ t)) (Ici 0) t)
    (h0 : γ₁ 0 = γ₂ 0) :
    EqOn γ₁ γ₂ (Ici 0) := by
  let S : Set ℝ := {t ∈ Ici (0 : ℝ) | γ₁ t ≠ γ₂ t}
  by_cases hS : S.Nonempty
  · exfalso
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
    let t₀ : ℝ := sInf S
    have ht₀_nonneg : 0 ≤ t₀ := le_csInf hS fun _ ht ↦ ht.1
    have hIco : ∀ r ∈ Ico (0 : ℝ) t₀, γ₁ r = γ₂ r := fun r hr ↦
      by_contra fun hne ↦ absurd (csInf_le hS_bdd ⟨hr.1, hne⟩) hr.2.not_ge
    have hγ₁_cont : ContinuousOn γ₁ (Ici 0) := fun s hs ↦ (hγ₁ s hs).2.continuousWithinAt
    have hγ₂_cont : ContinuousOn γ₂ (Ici 0) := fun s hs ↦ (hγ₂ s hs).2.continuousWithinAt
    have ht₀_eq : γ₁ t₀ = γ₂ t₀ := by
      rcases eq_or_lt_of_le ht₀_nonneg with hzero | hpos
      · simpa only [← hzero] using h0
      · have hev : γ₁ =ᶠ[𝓝[<] t₀] γ₂ :=
          eventually_of_mem (Ioo_mem_nhdsLT hpos) fun r hr ↦ hIco r ⟨hr.1.le, hr.2⟩
        have hsub_nhds : 𝓝[<] t₀ ≤ 𝓝[Ici (0 : ℝ)] t₀ :=
          nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hpos) fun _ hr ↦ hr.1.le)
        exact tendsto_nhds_unique_of_eventuallyEq
          ((hγ₁_cont t₀ ht₀_nonneg).mono_left hsub_nhds)
          ((hγ₂_cont t₀ ht₀_nonneg).mono_left hsub_nhds) hev
    have hx₀ : γ₁ t₀ ∈ U := (hγ₁ t₀ ht₀_nonneg).1
    obtain ⟨K, s, hs_nhds, hs_lip⟩ := (hv.contDiffAt (hU.mem_nhds hx₀)).exists_lipschitzOnWith
    have hmem₁ : ∀ᶠ r in 𝓝[Ici (0 : ℝ)] t₀, γ₁ r ∈ s :=
      (hγ₁_cont t₀ ht₀_nonneg).preimage_mem_nhdsWithin hs_nhds
    have hmem₂ : ∀ᶠ r in 𝓝[Ici (0 : ℝ)] t₀, γ₂ r ∈ s :=
      (hγ₂_cont t₀ ht₀_nonneg).preimage_mem_nhdsWithin (ht₀_eq ▸ hs_nhds)
    have hmem_Ici : ∀ᶠ r in 𝓝[≥] t₀, γ₁ r ∈ s ∧ γ₂ r ∈ s :=
      (hmem₁.and hmem₂).filter_mono (nhdsWithin_mono t₀ (Ici_subset_Ici.mpr ht₀_nonneg))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmem_Ici
    set b : ℝ := t₀ + δ / 2 with hb
    have hr_mem : ∀ r ∈ Icc t₀ b, γ₁ r ∈ s ∧ γ₂ r ∈ s := fun r hr ↦ by
      refine hball ⟨?_, hr.1⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
      linarith [hr.2, hb]
    have hIcc_eq : EqOn γ₁ γ₂ (Icc t₀ b) :=
      ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ v) (s := fun _ ↦ s)
        (fun _ _ ↦ hs_lip)
        (hγ₁_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀_nonneg)))
        (fun r hr ↦ (hγ₁ r (ht₀_nonneg.trans hr.1)).2.mono
          (Ici_subset_Ici.mpr (ht₀_nonneg.trans hr.1)))
        (fun r hr ↦ (hr_mem r (Ico_subset_Icc_self hr)).1)
        (hγ₂_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀_nonneg)))
        (fun r hr ↦ (hγ₂ r (ht₀_nonneg.trans hr.1)).2.mono
          (Ici_subset_Ici.mpr (ht₀_nonneg.trans hr.1)))
        (fun r hr ↦ (hr_mem r (Ico_subset_Icc_self hr)).2)
        ht₀_eq
    have hb_le : b ≤ t₀ := le_csInf hS fun r hr ↦ by
      by_contra hlt
      push Not at hlt
      rcases lt_or_ge r t₀ with hr_lt | hr_ge
      · exact hr.2 (hIco r ⟨hr.1, hr_lt⟩)
      · exact hr.2 (hIcc_eq ⟨hr_ge, hlt.le⟩)
    linarith [half_pos hδ, hb]
  · intro t ht
    by_contra hne
    exact hS ⟨t, ht, hne⟩

private lemma shift_eq_of_eq_autonomous {D : Set E} (hD : IsOpen D) {F : E → E}
    (hF : ContDiffOn ℝ 1 F D) {x : ℝ → E} (hx_mem : ∀ t : ℝ, x t ∈ D)
    (hx_deriv : ∀ t : ℝ, HasDerivAt x (F (x t)) t) {a b : ℝ} (hab : x a = x b) :
    ∀ t : ℝ, x (t + a) = x (t + b) := by
  have hfwd : EqOn (fun t ↦ x (t + a)) (fun t ↦ x (t + b)) (Ici 0) := by
    refine eqOn_Ici_of_contDiffOn_open hD hF ?_ ?_ (by simpa only [zero_add] using hab)
    · intro t _
      refine ⟨hx_mem _, ?_⟩
      have hd := (hx_deriv (t + a)).scomp t ((hasDerivAt_id' t).add_const a)
      simpa only [Function.comp_def, one_smul] using hd.hasDerivWithinAt
    · intro t _
      refine ⟨hx_mem _, ?_⟩
      have hd := (hx_deriv (t + b)).scomp t ((hasDerivAt_id' t).add_const b)
      simpa only [Function.comp_def, one_smul] using hd.hasDerivWithinAt
  have hbwd : EqOn (fun t ↦ x (a - t)) (fun t ↦ x (b - t)) (Ici 0) := by
    refine eqOn_Ici_of_contDiffOn_open hD hF.neg ?_ ?_ (by simpa only [sub_zero] using hab)
    · intro t _
      refine ⟨hx_mem _, ?_⟩
      have hd := (hx_deriv (a - t)).scomp t ((hasDerivAt_id' t).const_sub a)
      have hderiv : HasDerivAt (fun s ↦ x (a - s)) (-F (x (a - t))) t := by
        simpa only [Function.comp_def, neg_smul, one_smul] using hd
      exact hderiv.hasDerivWithinAt
    · intro t _
      refine ⟨hx_mem _, ?_⟩
      have hd := (hx_deriv (b - t)).scomp t ((hasDerivAt_id' t).const_sub b)
      have hderiv : HasDerivAt (fun s ↦ x (b - s)) (-F (x (b - t))) t := by
        simpa only [Function.comp_def, neg_smul, one_smul] using hd
      exact hderiv.hasDerivWithinAt
  intro t
  rcases le_or_gt 0 t with ht | ht
  · exact hfwd ht
  · have hnt : 0 ≤ -t := by linarith
    have heq := hbwd hnt
    simpa [sub_neg_eq_add, add_comm] using heq

/-- **Minimal-period Jordan curve extraction**: any non-constant `T`-periodic (`0 < T`) solution
`x : ℝ → E` of a `C¹` autonomous ODE `x' = F(x)` inside an open set `D` admits a minimal period
`T₀ ∈ Ioc 0 T` such that `x` is `T₀`-periodic, `x 0 = x T₀`, and `InjOn x (Ico 0 T₀)`. -/
theorem exists_minimalPeriod_injective_of_nonconst_periodic
    {D : Set E} (hD : IsOpen D) {F : E → E} (hF : ContDiffOn ℝ 1 F D)
    {T : ℝ} (hT : 0 < T) {x : ℝ → E} (hx_mem : ∀ t : ℝ, x t ∈ D)
    (hx_deriv : ∀ t : ℝ, HasDerivAt x (F (x t)) t)
    (hx_per : Function.Periodic x T) (hx_nc : ∃ t : ℝ, x t ≠ x 0) :
    ∃ T₀ ∈ Ioc 0 T, Function.Periodic x T₀ ∧ x 0 = x T₀ ∧ InjOn x (Ico 0 T₀) := by
  let P : Set ℝ := {p : ℝ | 0 < p ∧ x p = x 0}
  have hxT0 : x T = x 0 := by simpa only [zero_add] using hx_per 0
  have hTP : T ∈ P := ⟨hT, hxT0⟩
  have hP_ne : P.Nonempty := ⟨T, hTP⟩
  have hP_bdd : BddBelow P := ⟨0, fun _ hp ↦ hp.1.le⟩
  let T₀ : ℝ := sInf P
  have hT₀_nonneg : 0 ≤ T₀ := le_csInf hP_ne fun _ hp ↦ hp.1.le
  have hT₀_le : T₀ ≤ T := csInf_le hP_bdd hTP
  have hshift : ∀ {a b : ℝ}, x a = x b → ∀ t : ℝ, x (t + a) = x (t + b) :=
    fun hab ↦ shift_eq_of_eq_autonomous hD hF hx_mem hx_deriv hab
  have hper_of_eq : ∀ {p : ℝ}, x p = x 0 → Function.Periodic x p := by
    intro p hp t
    simpa only [add_zero] using hshift hp t
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
  have hT₀_pos : 0 < T₀ := by
    refine lt_of_le_of_ne hT₀_nonneg fun hzero ↦ ?_
    obtain ⟨tstar, htstar⟩ := hx_nc
    apply htstar
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.continuousAt_iff.mp (hx_cont.continuousAt (x := tstar)) ε hε
    have hlt_inf : sInf P < δ := by
      change T₀ < δ
      rw [← hzero]
      exact hδ_pos
    obtain ⟨p, hpP, hp_lt⟩ := (csInf_lt_iff hP_bdd hP_ne).mp hlt_inf
    let k : ℤ := ⌊tstar / p⌋
    let s : ℝ := (k : ℝ) * p
    have hs_dist : dist s tstar < δ := by
      have hfl1 := mul_le_mul_of_nonneg_right (Int.floor_le (tstar / p)) hpP.1.le
      have hfl2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (tstar / p)) hpP.1
      rw [div_mul_cancel₀ _ hpP.1.ne'] at hfl1 hfl2
      rw [Real.dist_eq, abs_lt]
      refine ⟨?_, ?_⟩ <;> dsimp [s] <;> linarith
    have hxs0 : x s = x 0 := (hper_of_eq hpP.2).int_mul_eq k
    have hd_lt := hball hs_dist
    rw [hxs0] at hd_lt
    rw [dist_comm]
    exact hd_lt.le
  have hT₀_mem : T₀ ∈ P := by
    let S : Set ℝ := {p : ℝ | T₀ / 2 ≤ p ∧ x p = x 0}
    have hPS : P = S := by
      ext p
      refine ⟨fun hp ↦ ⟨by linarith [csInf_le hP_bdd hp], hp.2⟩,
        fun hp ↦ ⟨lt_of_lt_of_le (half_pos hT₀_pos) hp.1, hp.2⟩⟩
    have hS_closed : IsClosed S :=
      isClosed_Ici.inter (isClosed_eq hx_cont continuous_const)
    have hS_ne : S.Nonempty := hPS ▸ hP_ne
    have hS_bdd : BddBelow S := hPS ▸ hP_bdd
    have hsInf_S : sInf S ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    rwa [← hPS] at hsInf_S
  refine ⟨T₀, ⟨hT₀_pos, hT₀_le⟩, hper_of_eq hT₀_mem.2, hT₀_mem.2.symm, ?_⟩
  intro a ha b hb hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hdiff_eq : x (b - a) = x 0 := by
      have h1 := hshift hab (-a)
      simpa [neg_add_eq_sub] using h1.symm
    have hdiff_mem : b - a ∈ P := ⟨sub_pos.mpr hlt, hdiff_eq⟩
    have hle : T₀ ≤ b - a := csInf_le hP_bdd hdiff_mem
    linarith [ha.1, hb.2]
  · rfl
  · have hdiff_eq : x (a - b) = x 0 := by
      have h1 := hshift hab.symm (-b)
      simpa [neg_add_eq_sub] using h1.symm
    have hdiff_mem : a - b ∈ P := ⟨sub_pos.mpr hgt, hdiff_eq⟩
    have hle : T₀ ≤ a - b := csInf_le hP_bdd hdiff_mem
    linarith [hb.1, ha.2]

end PeriodicExtensionAndMinimalPeriod

/-! ### 3. Generalized Bendixson–Dulac Non-Existence of Non-Constant Periodic Orbits -/

section PlanarBendixsonDulac

/-- **Bendixson–Dulac criterion (a.e. positive divergence)**: on a simply connected open set
`D ⊆ EuclideanSpace ℝ (Fin 2)` with `C¹` vector field `F` and `C¹` Dulac multiplier `ρ`, if
`0 < divergence (fun y ↦ ρ y • F y) x` for almost every `x ∈ D`, then no `T`-periodic (`0 < T`)
solution of `γ' = F(γ)` staying in `D` is non-constant. -/
theorem not_nonconst_periodic_of_ae_div_smul_pos
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F D)
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ContDiffOn ℝ 1 ρ D)
    (hdiv : ∀ᵐ x ∂volume.restrict D, 0 < divergence (fun y ↦ ρ y • F y) x)
    {T : ℝ} (hT : 0 < T) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_mem : ∀ t : ℝ, γ t ∈ D) (hγ_deriv : ∀ t : ℝ, HasDerivAt γ (F (γ t)) t)
    (hγ_per : Function.Periodic γ T) :
    ¬ ∃ t : ℝ, γ t ≠ γ 0 := by
  intro hnc
  obtain ⟨T₀, hT₀, _, hγ0T₀, hinj₀⟩ :=
    exists_minimalPeriod_injective_of_nonconst_periodic hD_open hF hT hγ_mem hγ_deriv hγ_per hnc
  let e := euclideanTwoEquivComplex
  let U : Set ℂ := e '' D
  have hU_open : IsOpen U := e.toHomeomorph.isOpenMap D hD_open
  have hU_sc : IsSimplyConnected U :=
    isSimplyConnected_image_euclideanTwoEquivComplex_iff.mpr hD_sc
  let γC : ℝ → ℂ := fun t ↦ e (γ t)
  have hγC_closed : γC 0 = γC T₀ := congrArg e hγ0T₀
  have hγC_inj : InjOn γC (Ico 0 T₀) := fun a ha b hb hab ↦ hinj₀ ha hb (e.injective hab)
  have hγC_eq_mk : γC = fun t ↦ (⟨γ t 0, γ t 1⟩ : ℂ) :=
    funext fun t ↦ euclideanTwoEquivComplex_apply (γ t)
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ_deriv t).continuousAt
  have hFγ_cont : Continuous (fun t ↦ F (γ t)) :=
    hF.continuousOn.comp_continuous hγ_cont hγ_mem
  let pr (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    { toFun := fun v ↦ v i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous }
  have hγC_ac : AbsolutelyContinuousOnInterval γC 0 T₀ := by
    rw [hγC_eq_mk]
    exact ODE.absolutelyContinuousOnInterval_mk_complex_of_hasDerivAt hT₀.1.le
      (z' := fun t ↦ F (γ t) 0) (m' := fun t ↦ F (γ t) 1)
      (fun t _ ↦ ⟨(pr 0).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t),
        (pr 1).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)⟩)
      ((pr 0).continuous.comp hFγ_cont).continuousOn
      ((pr 1).continuous.comp hFγ_cont).continuousOn
  have hcurve_sub : γC '' uIcc 0 T₀ ⊆ U := by
    rintro _ ⟨t, _, rfl⟩
    exact ⟨γ t, hγ_mem t, rfl⟩
  have hregion : TauCeti.filledHull (γC '' uIcc 0 T₀) ⊆ U :=
    (TauCeti.filledHull_mono hcurve_sub).trans (hU_sc.filledHull_subset hU_open)
  have hmaps_U : MapsTo (fun w : ℂ ↦ e.symm w) U D := by
    rintro w ⟨x, hxD, rfl⟩
    dsimp only
    rw [e.symm_apply_apply]
    exact hxD
  have hρC1 : ContDiffOn ℝ 1 (fun w ↦ ρ (e.symm w)) U :=
    hρ.comp e.symm.contDiff.contDiffOn hmaps_U
  have hFC1 : ContDiffOn ℝ 1 (fun w ↦ F (e.symm w)) U :=
    hF.comp e.symm.contDiff.contDiffOn hmaps_U
  have hF0C1 : ContDiffOn ℝ 1 (fun w ↦ F (e.symm w) 0) U :=
    (pr 0).contDiff.contDiffOn.comp hFC1 (mapsTo_univ _ _)
  have hF1C1 : ContDiffOn ℝ 1 (fun w ↦ F (e.symm w) 1) U :=
    (pr 1).contDiff.contDiffOn.comp hFC1 (mapsTo_univ _ _)
  let X : ℂ → ℝ := fun w ↦ ρ (e.symm w) * F (e.symm w) 0
  let Y : ℂ → ℝ := fun w ↦ ρ (e.symm w) * F (e.symm w) 1
  have hXC1 : ContDiffOn ℝ 1 X U := hρC1.mul hF0C1
  have hYC1 : ContDiffOn ℝ 1 Y U := hρC1.mul hF1C1
  let D_fill : Set ℂ := TauCeti.filledHull (γC '' uIcc 0 T₀) \ (γC '' uIcc 0 T₀)
  let divC : ℂ → ℝ := fun z ↦ fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I
  obtain ⟨_, hdiv_int, hgreen⟩ :=
    TauCeti.Green.green_ac_flux_jordan hT₀.1 hγC_ac hγC_closed hγC_inj hU_open hregion hXC1 hYC1
  have hderiv_γC : ∀ t : ℝ, deriv γC t = ⟨F (γ t) 0, F (γ t) 1⟩ := fun t ↦ by
    have hd : HasDerivAt γC (e (F (γ t))) t :=
      e.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    rw [hd.deriv, euclideanTwoEquivComplex_apply]
  have hsymm_γC : ∀ t : ℝ, e.symm (γC t) = γ t := fun t ↦ e.symm_apply_apply (γ t)
  have hflux_zero : (∫ t in (0 : ℝ)..T₀, X (γC t) * (deriv γC t).im -
      Y (γC t) * (deriv γC t).re) = 0 := by
    have hfun : (fun t ↦ X (γC t) * (deriv γC t).im - Y (γC t) * (deriv γC t).re) =
        fun _ ↦ (0 : ℝ) := by
      ext t
      dsimp only [X, Y]
      rw [hderiv_γC t, hsymm_γC t]
      ring
    rw [hfun, intervalIntegral.integral_zero]
  have hσ_ne : (TauCeti.Contour.jordanSign γC 0 T₀ : ℝ) ≠ 0 := by
    rcases hγC_ac.jordanSign_eq_one_or_neg_one hT₀.1 hγC_closed hγC_inj with h | h <;> simp [h]
  have hint_zero : ∫ z in D_fill, divC z = 0 :=
    (mul_eq_zero.mp (by simpa [D_fill, divC, hflux_zero] using hgreen.symm)).resolve_left hσ_ne
  have hDU : D_fill ⊆ U := sdiff_subset.trans hregion
  have hdiv_eq : ∀ z ∈ D_fill, divC z = divergence (fun y ↦ ρ y • F y) (e.symm z) := by
    intro z hz
    have hmemD : e.symm z ∈ D := hmaps_U (hDU hz)
    have hρ_diff : DifferentiableAt ℝ ρ (e.symm z) :=
      (hρ.differentiableOn one_ne_zero).differentiableAt (hD_open.mem_nhds hmemD)
    have hF_diff : DifferentiableAt ℝ F (e.symm z) :=
      (hF.differentiableOn one_ne_zero).differentiableAt (hD_open.mem_nhds hmemD)
    exact (divergence_smul_eq_complex_div hρ_diff hF_diff).symm
  have hqmp : QuasiMeasurePreserving (planarIsoComplex.symm) volume volume :=
    planarIsoComplex.symm.measurePreserving.quasiMeasurePreserving
  have hdiv_ae_all : ∀ᵐ x ∂volume, x ∈ D → 0 < divergence (fun y ↦ ρ y • F y) x :=
    (ae_restrict_iff' hD_open.measurableSet).mp hdiv
  have hdiv_ae_pull :
      ∀ᵐ z ∂volume, e.symm z ∈ D → 0 < divergence (fun y ↦ ρ y • F y) (e.symm z) :=
    hqmp.ae hdiv_ae_all
  have hD_fill_meas : MeasurableSet D_fill :=
    (isCompact_uIcc.image_of_continuousOn hγC_ac.continuousOn).isClosed
      |>.isOpen_filledHull_sdiff.measurableSet
  have hpos_ae : ∀ᵐ z ∂volume.restrict D_fill, 0 < divC z := by
    rw [ae_restrict_iff' hD_fill_meas]
    filter_upwards [hdiv_ae_pull] with z hz hz_fill
    rw [hdiv_eq z hz_fill]
    exact hz (hmaps_U (hDU hz_fill))
  have hnonneg : 0 ≤ᵐ[volume.restrict D_fill] divC :=
    hpos_ae.mono fun _ hz ↦ hz.le
  have hpos_int : 0 < ∫ z in D_fill, divC z := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnonneg hdiv_int]
    have hnull_compl : (volume.restrict D_fill) (Function.support divC)ᶜ = 0 := by
      rw [ae_iff] at hpos_ae
      refine measure_mono_null (fun z hz ↦ ?_) hpos_ae
      intro hlt
      exact hz (Function.mem_support.mpr hlt.ne')
    have hle : volume D_fill ≤ (volume.restrict D_fill) (Function.support divC) := by
      have huniv : (volume.restrict D_fill) univ ≤
          (volume.restrict D_fill) (Function.support divC) +
            (volume.restrict D_fill) (Function.support divC)ᶜ :=
        (measure_mono (le_of_eq (Set.union_compl_self (Function.support divC)).symm)).trans
          (measure_union_le _ _)
      rw [Measure.restrict_apply_univ, hnull_compl, add_zero] at huniv
      exact huniv
    exact (ODE.volume_filledHull_sdiff_pos hT₀.1 hγC_ac hγC_closed hγC_inj).trans_le hle
  linarith

/-- **Bendixson–Dulac criterion (a.e. negative divergence)**: symmetric negative-divergence
form of `not_nonconst_periodic_of_ae_div_smul_pos`. -/
theorem not_nonconst_periodic_of_ae_div_smul_neg
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F D)
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ContDiffOn ℝ 1 ρ D)
    (hdiv : ∀ᵐ x ∂volume.restrict D, divergence (fun y ↦ ρ y • F y) x < 0)
    {T : ℝ} (hT : 0 < T) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_mem : ∀ t : ℝ, γ t ∈ D) (hγ_deriv : ∀ t : ℝ, HasDerivAt γ (F (γ t)) t)
    (hγ_per : Function.Periodic γ T) :
    ¬ ∃ t : ℝ, γ t ≠ γ 0 := by
  have hdiv_neg : ∀ᵐ x ∂volume.restrict D, 0 < divergence (fun y ↦ (-ρ y) • F y) x := by
    filter_upwards [hdiv] with x hx
    have heq : (fun y ↦ (-ρ y) • F y) = fun y ↦ -(ρ y • F y) := by
      ext y i; simp
    rw [heq, divergence_neg]
    linarith
  exact not_nonconst_periodic_of_ae_div_smul_pos hD_open hD_sc hF hρ.neg hdiv_neg hT hγ_mem
    hγ_deriv hγ_per

/-- **Bendixson's criterion (a.e. positive divergence, `ρ ≡ 1`)**. -/
theorem not_nonconst_periodic_of_ae_div_pos
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F D)
    (hdiv : ∀ᵐ x ∂volume.restrict D, 0 < divergence F x)
    {T : ℝ} (hT : 0 < T) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_mem : ∀ t : ℝ, γ t ∈ D) (hγ_deriv : ∀ t : ℝ, HasDerivAt γ (F (γ t)) t)
    (hγ_per : Function.Periodic γ T) :
    ¬ ∃ t : ℝ, γ t ≠ γ 0 :=
  not_nonconst_periodic_of_ae_div_smul_pos (ρ := fun _ ↦ (1 : ℝ)) hD_open hD_sc hF
    contDiffOn_const (by simpa only [one_smul] using hdiv) hT hγ_mem hγ_deriv hγ_per

/-- **Bendixson's criterion (a.e. negative divergence, `ρ ≡ -1`)**. -/
theorem not_nonconst_periodic_of_ae_div_neg
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F D)
    (hdiv : ∀ᵐ x ∂volume.restrict D, divergence F x < 0)
    {T : ℝ} (hT : 0 < T) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_mem : ∀ t : ℝ, γ t ∈ D) (hγ_deriv : ∀ t : ℝ, HasDerivAt γ (F (γ t)) t)
    (hγ_per : Function.Periodic γ T) :
    ¬ ∃ t : ℝ, γ t ≠ γ 0 :=
  not_nonconst_periodic_of_ae_div_smul_neg (ρ := fun _ ↦ (1 : ℝ)) hD_open hD_sc hF
    contDiffOn_const (by simpa only [one_smul] using hdiv) hT hγ_mem hγ_deriv hγ_per

end PlanarBendixsonDulac

/-! ### 4. Autonomous Planar Equilibrium Equivalences -/

section AutonomousEquilibrium

/-- Every `T`-periodic (`0 < T`) solution `y` on `[0, T]` inside `D` of a planar `C¹` autonomous
ODE satisfying `div(ρ F) > 0` a.e. on simply connected open `D` starts at an equilibrium
`F x₀ = 0`. -/
theorem eq_zero_of_periodic_autonomous_of_ae_div_smul_pos
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F D)
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ContDiffOn ℝ 1 ρ D)
    (hdiv : ∀ᵐ x ∂volume.restrict D, 0 < divergence (fun y ↦ ρ y • F y) x)
    {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin 2)} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy0 : y 0 = x₀) (hyT : y T = x₀) (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ D)
    (hy_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t) :
    F x₀ = 0 := by
  let yPer := periodicExtension T y
  have hy0T : y 0 = y T := hy0.trans hyT.symm
  have hmem_all : ∀ t : ℝ, yPer t ∈ D :=
    periodicExtension_mem hT fun t ht ↦ hy_mem t (Ico_subset_Icc_self ht)
  have hderiv_all : ∀ t : ℝ, HasDerivAt yPer (F (yPer t)) t :=
    hasDerivAt_periodicExtension_of_hasDerivWithinAt_Icc hT hy0T hy_deriv
  have hper : Function.Periodic yPer T := periodicExtension_periodic hT.ne' y
  have hno_nc := not_nonconst_periodic_of_ae_div_smul_pos hD_open hD_sc hF hρ hdiv hT hmem_all
    hderiv_all hper
  have hyPer0 : yPer 0 = x₀ := (periodicExtension_eqOn_Ico hT y ⟨le_rfl, hT⟩).trans hy0
  have hconst : yPer = fun _ ↦ x₀ := by
    funext t
    have ht := not_exists.mp hno_nc t
    rw [not_ne_iff] at ht
    exact ht.trans hyPer0
  have hd0 : HasDerivAt (fun _ : ℝ ↦ x₀) (F x₀) 0 := by
    have h0 := hderiv_all 0
    rw [hyPer0, hconst] at h0
    exact h0
  exact hd0.unique (hasDerivAt_const (0 : ℝ) x₀)

/-- Negative-divergence counterpart of `eq_zero_of_periodic_autonomous_of_ae_div_smul_pos`. -/
theorem eq_zero_of_periodic_autonomous_of_ae_div_smul_neg
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F D)
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ContDiffOn ℝ 1 ρ D)
    (hdiv : ∀ᵐ x ∂volume.restrict D, divergence (fun y ↦ ρ y • F y) x < 0)
    {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin 2)} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy0 : y 0 = x₀) (hyT : y T = x₀) (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ D)
    (hy_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t) :
    F x₀ = 0 := by
  have hdiv_neg : ∀ᵐ x ∂volume.restrict D, 0 < divergence (fun y ↦ (-ρ y) • F y) x := by
    filter_upwards [hdiv] with x hx
    have heq : (fun y ↦ (-ρ y) • F y) = fun y ↦ -(ρ y • F y) := by
      ext y i; simp
    rw [heq, divergence_neg]
    linarith
  exact eq_zero_of_periodic_autonomous_of_ae_div_smul_pos hD_open hD_sc hF hρ.neg hdiv_neg hT hy0
    hyT hy_mem hy_deriv

/-- Positive-divergence specialization (`ρ ≡ 1`) of
`eq_zero_of_periodic_autonomous_of_ae_div_smul_pos`. -/
theorem eq_zero_of_periodic_autonomous_of_ae_div_pos
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F D)
    (hdiv : ∀ᵐ x ∂volume.restrict D, 0 < divergence F x)
    {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin 2)} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy0 : y 0 = x₀) (hyT : y T = x₀) (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ D)
    (hy_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t) :
    F x₀ = 0 :=
  eq_zero_of_periodic_autonomous_of_ae_div_smul_pos (ρ := fun _ ↦ (1 : ℝ)) hD_open hD_sc hF
    contDiffOn_const (by simpa only [one_smul] using hdiv) hT hy0 hyT hy_mem hy_deriv

/-- Negative-divergence specialization (`ρ ≡ -1`) of
`eq_zero_of_periodic_autonomous_of_ae_div_smul_neg`. -/
theorem eq_zero_of_periodic_autonomous_of_ae_div_neg
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F D)
    (hdiv : ∀ᵐ x ∂volume.restrict D, divergence F x < 0)
    {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin 2)} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy0 : y 0 = x₀) (hyT : y T = x₀) (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ D)
    (hy_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t) :
    F x₀ = 0 :=
  eq_zero_of_periodic_autonomous_of_ae_div_smul_neg (ρ := fun _ ↦ (1 : ℝ)) hD_open hD_sc hF
    contDiffOn_const (by simpa only [one_smul] using hdiv) hT hy0 hyT hy_mem hy_deriv

/-- **Autonomous planar Bendixson–Dulac equilibrium equivalence (a.e. positive divergence)**:
for `0 < T` and `x₀ ∈ D`, `HasFlowValue D F T x₀ x₀ ↔ F x₀ = 0`. -/
theorem hasFlowValue_fixed_iff_eq_zero_of_ae_div_smul_pos
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F D)
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ContDiffOn ℝ 1 ρ D)
    (hdiv : ∀ᵐ x ∂volume.restrict D, 0 < divergence (fun y ↦ ρ y • F y) x)
    {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ D) :
    HasFlowValue D F T x₀ x₀ ↔ F x₀ = 0 := by
  rw [hasFlowValue_def]
  constructor
  · rintro ⟨_, y, hy0, hyT, _, hyD, hy_deriv⟩
    exact eq_zero_of_periodic_autonomous_of_ae_div_smul_pos hD_open hD_sc hF hρ hdiv hT hy0 hyT
      hyD hy_deriv
  · intro hFx₀
    refine ⟨hT.le, fun _ ↦ x₀, rfl, rfl, continuousOn_const, fun _ _ ↦ hx₀, fun s _ ↦ ?_⟩
    rw [hFx₀]
    exact (hasDerivAt_const s x₀).hasDerivWithinAt

/-- **Autonomous planar Bendixson–Dulac equilibrium equivalence (a.e. negative divergence)**:
for `0 < T` and `x₀ ∈ D`, `HasFlowValue D F T x₀ x₀ ↔ F x₀ = 0`. -/
theorem hasFlowValue_fixed_iff_eq_zero_of_ae_div_smul_neg
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F D)
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ContDiffOn ℝ 1 ρ D)
    (hdiv : ∀ᵐ x ∂volume.restrict D, divergence (fun y ↦ ρ y • F y) x < 0)
    {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ D) :
    HasFlowValue D F T x₀ x₀ ↔ F x₀ = 0 := by
  rw [hasFlowValue_def]
  constructor
  · rintro ⟨_, y, hy0, hyT, _, hyD, hy_deriv⟩
    exact eq_zero_of_periodic_autonomous_of_ae_div_smul_neg hD_open hD_sc hF hρ hdiv hT hy0 hyT
      hyD hy_deriv
  · intro hFx₀
    refine ⟨hT.le, fun _ ↦ x₀, rfl, rfl, continuousOn_const, fun _ _ ↦ hx₀, fun s _ ↦ ?_⟩
    rw [hFx₀]
    exact (hasDerivAt_const s x₀).hasDerivWithinAt

/-- **Bendixson equilibrium equivalence (`ρ ≡ 1`, a.e. positive divergence)** (Corollary 1
`\label{cor1}`, `L261-269` / `L556` in `arXiv:2603.20935v3`; `v1` `\label{rem2}`). -/
theorem hasFlowValue_fixed_iff_eq_zero_of_ae_div_pos
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F D)
    (hdiv : ∀ᵐ x ∂volume.restrict D, 0 < divergence F x)
    {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ D) :
    HasFlowValue D F T x₀ x₀ ↔ F x₀ = 0 :=
  hasFlowValue_fixed_iff_eq_zero_of_ae_div_smul_pos (ρ := fun _ ↦ (1 : ℝ)) hD_open hD_sc hF
    contDiffOn_const (by simpa only [one_smul] using hdiv) hT hx₀

/-- **Bendixson equilibrium equivalence (`ρ ≡ -1`, a.e. negative divergence)** (Corollary 1
`\label{cor1}`, `L261-269` / `L556` in `arXiv:2603.20935v3`; `v1` `\label{rem2}`). -/
theorem hasFlowValue_fixed_iff_eq_zero_of_ae_div_neg
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D) (hD_sc : IsSimplyConnected D)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiffOn ℝ 1 F D)
    (hdiv : ∀ᵐ x ∂volume.restrict D, divergence F x < 0)
    {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ D) :
    HasFlowValue D F T x₀ x₀ ↔ F x₀ = 0 :=
  hasFlowValue_fixed_iff_eq_zero_of_ae_div_smul_neg (ρ := fun _ ↦ (1 : ℝ)) hD_open hD_sc hF
    contDiffOn_const (by simpa only [one_smul] using hdiv) hT hx₀

end AutonomousEquilibrium

end
end Papers.arxiv_2603_20935
