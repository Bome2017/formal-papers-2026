module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Miao, Changjian Xie,
   "Improved Energy Stable Symmetric Gauss-Seidel Projection Method for Micromagnetics
   Simulations", arXiv:2606.28113 (v1), https://arxiv.org/abs/2606.28113.
   Original paper copyright (c) 2026 Yingxi Miao and Changjian Xie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_28113.Model

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# 1D Integration by Parts and Variational Energy Dissipation (`arXiv:2606.28113` §2)

Formalization of the one-dimensional integration-by-parts formula under homogeneous Neumann
boundary conditions and the exact variational free-energy dissipation identity and monotonicity
theorem along smooth solutions of the Landau–Lifshitz–Gilbert (LLG) equation on the unit
interval `[0, 1]` from Section 2 of Yingxi Miao and Changjian Xie,
*Improved Energy Stable Symmetric Gauss-Seidel Projection Method for Micromagnetics Simulations*
(`arXiv:2606.28113v1`).

## Main declarations

- `Papers.arxiv_2606_28113.intervalIntegral_deriv_dotProduct_deriv_eq_neg`,
  `Papers.arxiv_2606_28113.intervalIntegral_deriv_dotProduct_deriv_eq_neg_of_neumann`.
- `Papers.arxiv_2606_28113.variationalFreeEnergy1D_hasDerivAt`,
  `Papers.arxiv_2606_28113.variationalFreeEnergy_unitCube_one_hasDerivAt`,
  `Papers.arxiv_2606_28113.variationalFreeEnergy_unitCube_one_deriv_nonpos`,
  `Papers.arxiv_2606_28113.variationalFreeEnergy_unitCube_one_antitoneOn`.

## Source correspondence

Corresponds to `draft1_simulation_v1.tex`, Section 2
(, `lines 174–198`): energy variation `h_eff = -δ E_var / δ m` and physical
energy transfer / dissipation under nonnegative Gilbert damping `α ≥ 0` and homogeneous Neumann
boundary conditions `\eqref{boundary-large}`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Topology Interval

namespace Papers.arxiv_2606_28113

/-! ### 1. 1D integration by parts and variational energy dissipation -/

section EnergyDissipation1D

private lemma hasDerivAt_proj_apply {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : Fin 3) :
    HasDerivAt (fun s ↦ f s i) (f' i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_dotProduct {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ}
    {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ v s) (u' ⬝ᵥ v t + u t ⬝ᵥ v') t := by
  have h0 := (hasDerivAt_proj_apply hu 0).mul (hasDerivAt_proj_apply hv 0)
  have h1 := (hasDerivAt_proj_apply hu 1).mul (hasDerivAt_proj_apply hv 1)
  have h2 := (hasDerivAt_proj_apply hu 2).mul (hasDerivAt_proj_apply hv 2)
  simp only [dotProduct, Fin.sum_univ_three]
  convert (h0.add h1).add h2 using 1
  ring

private lemma hasDerivAt_coord_of_differentiableAt {f : ℝ → Fin 3 → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    HasDerivAt (fun y ↦ f y i) (deriv f x i) x :=
  hasDerivAt_proj_apply hf.hasDerivAt i

private lemma continuousOn_coord_of_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X}
    {f : X → Fin 3 → ℝ} (hf : ContinuousOn f s) (i : Fin 3) :
    ContinuousOn (fun x ↦ f x i) s :=
  (continuous_apply i).comp_continuousOn hf

private lemma continuousOn_dotProduct {X : Type*} [TopologicalSpace X] {s : Set X}
    {u v : X → Fin 3 → ℝ} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ u x ⬝ᵥ v x) s := by
  simp_rw [dotProduct, Fin.sum_univ_three]
  exact (((continuousOn_coord_of_continuousOn hu 0).mul
      (continuousOn_coord_of_continuousOn hv 0)).add
    ((continuousOn_coord_of_continuousOn hu 1).mul
      (continuousOn_coord_of_continuousOn hv 1))).add
    ((continuousOn_coord_of_continuousOn hu 2).mul
      (continuousOn_coord_of_continuousOn hv 2))

private lemma intervalIntegral_fin3_sum {g : Fin 3 → ℝ → ℝ}
    (hg : ∀ i : Fin 3, IntervalIntegrable (g i) volume 0 1) :
    ∫ x in (0 : ℝ)..1, ∑ i : Fin 3, g i x = ∑ i : Fin 3, ∫ x in (0 : ℝ)..1, g i x := by
  simp_rw [Fin.sum_univ_three]
  rw [intervalIntegral.integral_add ((hg 0).add (hg 1)) (hg 2),
    intervalIntegral.integral_add (hg 0) (hg 1)]

/-- 1D integration by parts on `[0, 1]` for `Fin 3 → ℝ`-valued fields under homogeneous Neumann
boundary conditions `deriv u 0 = 0` and `deriv u 1 = 0`. -/
theorem intervalIntegral_deriv_dotProduct_deriv_eq_neg {u v : ℝ → Fin 3 → ℝ}
    (hdu_cont : ContinuousOn (deriv u) (Set.Icc 0 1))
    (hv_cont : ContinuousOn v (Set.Icc 0 1))
    (hdu_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv u) x)
    (hv_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ v x)
    (hddu_cont : ContinuousOn (deriv (deriv u)) (Set.Icc 0 1))
    (hdv_cont : ContinuousOn (deriv v) (Set.Icc 0 1))
    (hu0 : deriv u 0 = 0) (hu1 : deriv u 1 = 0) :
    ∫ x in (0 : ℝ)..1, deriv u x ⬝ᵥ deriv v x =
      -(∫ x in (0 : ℝ)..1, deriv (deriv u) x ⬝ᵥ v x) := by
  have hint1 : ∀ i : Fin 3,
      IntervalIntegrable (fun x ↦ deriv u x i * deriv v x i) volume 0 1 := fun i ↦
    ((continuousOn_coord_of_continuousOn hdu_cont i).mul
      (continuousOn_coord_of_continuousOn hdv_cont i)).intervalIntegrable_of_Icc (by norm_num)
  have hint2 : ∀ i : Fin 3,
      IntervalIntegrable (fun x ↦ deriv (deriv u) x i * v x i) volume 0 1 := fun i ↦
    ((continuousOn_coord_of_continuousOn hddu_cont i).mul
      (continuousOn_coord_of_continuousOn hv_cont i)).intervalIntegrable_of_Icc (by norm_num)
  have hcomp : ∀ i : Fin 3,
      ∫ x in (0 : ℝ)..1, deriv u x i * deriv v x i =
        -(∫ x in (0 : ℝ)..1, deriv (deriv u) x i * v x i) := fun i ↦ by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1)
      (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
        continuousOn_coord_of_continuousOn hdu_cont i)
      (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
        continuousOn_coord_of_continuousOn hv_cont i)
      (fun x hx ↦ hasDerivAt_coord_of_differentiableAt (hdu_diff x (by simpa using hx)) i)
      (fun x hx ↦ hasDerivAt_coord_of_differentiableAt (hv_diff x (by simpa using hx)) i)
      ((continuousOn_coord_of_continuousOn hddu_cont i).intervalIntegrable_of_Icc (by norm_num))
      ((continuousOn_coord_of_continuousOn hdv_cont i).intervalIntegrable_of_Icc (by norm_num))
    simpa [hu0, hu1] using hibp
  simp_rw [dotProduct]
  rw [intervalIntegral_fin3_sum hint1, intervalIntegral_fin3_sum hint2,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hcomp i

/-- 1D integration by parts stated directly in terms of `HasUnitCubeNeumannBC (lift1D u)`. -/
theorem intervalIntegral_deriv_dotProduct_deriv_eq_neg_of_neumann {u v : ℝ → Fin 3 → ℝ}
    (hdu_cont : ContinuousOn (deriv u) (Set.Icc 0 1))
    (hv_cont : ContinuousOn v (Set.Icc 0 1))
    (hdu_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv u) x)
    (hv_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ v x)
    (hddu_cont : ContinuousOn (deriv (deriv u)) (Set.Icc 0 1))
    (hdv_cont : ContinuousOn (deriv v) (Set.Icc 0 1))
    (hbc : HasUnitCubeNeumannBC (lift1D u)) :
    ∫ x in (0 : ℝ)..1, deriv u x ⬝ᵥ deriv v x =
      -(∫ x in (0 : ℝ)..1, deriv (deriv u) x ⬝ᵥ v x) := by
  obtain ⟨_, _, hu0, hu1⟩ := (hasUnitCubeNeumannBC_lift1D_iff u).mp hbc
  exact intervalIntegral_deriv_dotProduct_deriv_eq_neg
    hdu_cont hv_cont hdu_diff hv_diff hddu_cont hdv_cont hu0 hu1

private lemma hasDerivAt_uncurry_fst {m : ℝ → ℝ → Fin 3 → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hm : ContDiffOn ℝ 2 (Function.uncurry m) (U ×ˢ V))
    {t x : ℝ} (ht : t ∈ U) (hx : x ∈ V) :
    HasDerivAt (fun s ↦ m s x) (fderiv ℝ (Function.uncurry m) (t, x) (1, 0)) t := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry m) (t, x) :=
    (hm.contDiffAt ((hU.prod hV).mem_nhds ⟨ht, hx⟩)).differentiableAt (by norm_num)
  exact hdiff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private lemma hasDerivAt_uncurry_snd {m : ℝ → ℝ → Fin 3 → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hm : ContDiffOn ℝ 2 (Function.uncurry m) (U ×ˢ V))
    {t x : ℝ} (ht : t ∈ U) (hx : x ∈ V) :
    HasDerivAt (m t) (fderiv ℝ (Function.uncurry m) (t, x) (0, 1)) x := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry m) (t, x) :=
    (hm.contDiffAt ((hU.prod hV).mem_nhds ⟨ht, hx⟩)).differentiableAt (by norm_num)
  exact hdiff.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

private lemma hasDerivAt_sndFDeriv_fst {F : ℝ × ℝ → Fin 3 → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hF1 : ContDiffOn ℝ 1 (fderiv ℝ F) (U ×ˢ V))
    {t x : ℝ} (ht : t ∈ U) (hx : x ∈ V) (w : ℝ × ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ F (s, x) w)
      (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) w) t := by
  have hf1_at : DifferentiableAt ℝ (fderiv ℝ F) (t, x) :=
    (hF1.contDiffAt ((hU.prod hV).mem_nhds ⟨ht, hx⟩)).differentiableAt (by norm_num)
  exact (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) w).hasFDerivAt.comp_hasDerivAt t
    (hf1_at.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)))

private lemma hasDerivAt_sndFDeriv_snd {F : ℝ × ℝ → Fin 3 → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hF1 : ContDiffOn ℝ 1 (fderiv ℝ F) (U ×ˢ V))
    {t x : ℝ} (ht : t ∈ U) (hx : x ∈ V) (w : ℝ × ℝ) :
    HasDerivAt (fun y ↦ fderiv ℝ F (t, y) w)
      (fderiv ℝ (fderiv ℝ F) (t, x) (0, 1) w) x := by
  have hf1_at : DifferentiableAt ℝ (fderiv ℝ F) (t, x) :=
    (hF1.contDiffAt ((hU.prod hV).mem_nhds ⟨ht, hx⟩)).differentiableAt (by norm_num)
  exact (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) w).hasFDerivAt.comp_hasDerivAt x
    (hf1_at.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x)))

private lemma clairaut_mixed_deriv {m : ℝ → ℝ → Fin 3 → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hm : ContDiffOn ℝ 2 (Function.uncurry m) (U ×ˢ V))
    {t₀ x : ℝ} (ht₀ : t₀ ∈ U) (hx : x ∈ V) :
    deriv (fun s ↦ deriv (m s) x) t₀ = deriv (fun y ↦ deriv (fun s ↦ m s y) t₀) x := by
  let F := Function.uncurry m
  have hF1 : ContDiffOn ℝ 1 (fderiv ℝ F) (U ×ˢ V) :=
    hm.fderiv_of_isOpen (hU.prod hV) (by norm_num)
  have hev1 : (fun s ↦ deriv (m s) x) =ᶠ[𝓝 t₀] (fun s ↦ fderiv ℝ F (s, x) (0, 1)) := by
    filter_upwards [hU.mem_nhds ht₀] with s hs
    exact (hasDerivAt_uncurry_snd hU hV hm hs hx).deriv
  have hev2 : (fun y ↦ deriv (fun s ↦ m s y) t₀) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ F (t₀, y) (1, 0)) := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact (hasDerivAt_uncurry_fst hU hV hm ht₀ hy).deriv
  have hsymm : IsSymmSndFDerivAt ℝ F (t₀, x) :=
    (hm.contDiffAt ((hU.prod hV).mem_nhds ⟨ht₀, hx⟩)).isSymmSndFDerivAt (by norm_num)
  rw [hev1.deriv_eq, (hasDerivAt_sndFDeriv_fst hU hV hF1 ht₀ hx (0, 1)).deriv,
    hev2.deriv_eq, (hasDerivAt_sndFDeriv_snd hU hV hF1 ht₀ hx (1, 0)).deriv, hsymm.eq]

private lemma intervalIntegral_hasDerivAt_of_continuousOn (F F' : ℝ → ℝ → ℝ) {t₀ : ℝ}
    {U : Set ℝ} (hU : IsOpen U) (ht₀ : t₀ ∈ U)
    (hF_cont : ContinuousOn (Function.uncurry F) (U ×ˢ Set.Icc (0 : ℝ) 1))
    (hF_deriv : ∀ t ∈ U, ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ F s x) (F' t x) t)
    (hF'_cont : ContinuousOn (Function.uncurry F') (U ×ˢ Set.Icc (0 : ℝ) 1)) :
    HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..1, F t x) (∫ x in (0 : ℝ)..1, F' t₀ x) t₀ := by
  have huicc : [[(0 : ℝ), 1]] = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le (by norm_num)
  have hfd_eq : ∀ p ∈ U ×ˢ Set.Icc (0 : ℝ) 1,
      fderiv ℝ (fun s ↦ F s p.2) p.1 =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F' p.1 p.2) := fun p hp ↦
    (hF_deriv p.1 hp.1 p.2 hp.2).hasFDerivAt.fderiv
  have hcont_fderiv : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ F y p.2) p.1)
      (U ×ˢ [[(0 : ℝ), 1]]) := by
    rw [huicc]
    refine ContinuousOn.congr ?_ hfd_eq
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn
      hF'_cont
  have hdiff_on : ∀ x ∈ [[(0 : ℝ), 1]], DifferentiableOn ℝ (fun t ↦ F t x) U := fun x hx t ht ↦
    (hF_deriv t ht x (huicc ▸ hx)).differentiableAt.differentiableWithinAt
  have hfd := (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (hU.mem_nhds ht₀) (huicc ▸ hF_cont) hdiff_on hcont_fderiv).hasDerivAt
  have hint_fderiv : IntervalIntegrable (fun x ↦ fderiv ℝ (fun s ↦ F s x) t₀) volume 0 1 :=
    (hcont_fderiv.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦
      ⟨ht₀, huicc ▸ hx⟩).intervalIntegrable_of_Icc (by norm_num)
  have hval : ∫ x in (0 : ℝ)..1, fderiv ℝ (fun s ↦ F s x) t₀ 1 =
      ∫ x in (0 : ℝ)..1, F' t₀ x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [hfd_eq (t₀, x) ⟨ht₀, huicc ▸ hx⟩]
    simp
  rw [ContinuousLinearMap.intervalIntegral_apply hint_fderiv (1 : ℝ), hval] at hfd
  exact hfd

private lemma continuousOn_sndFDeriv_apply {F : ℝ × ℝ → Fin 3 → ℝ} {T V : Set ℝ}
    (hT : IsOpen T) (hV : IsOpen V) (hIcc : Set.Icc (0 : ℝ) 1 ⊆ V)
    (hF1 : ContDiffOn ℝ 1 (fderiv ℝ F) (T ×ˢ V)) (v w : ℝ × ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ F) p v w) (T ×ˢ Set.Icc 0 1) := by
  have hle : (0 : WithTop ℕ∞) + 1 ≤ 1 := by norm_num
  have hF2 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ F)) (T ×ˢ V) :=
    hF1.fderiv_of_isOpen (hT.prod hV) hle
  exact ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) w).continuous.comp
    ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] (Fin 3 → ℝ)) v).continuous)).comp_continuousOn
      (hF2.continuousOn.mono (Set.prod_mono_right hIcc))

/-- Exact 1D variational energy dissipation identity: for a `C^2` solution `m` to the LLG
equation on `unitCube 1` with `h_s = 0`, time-independent external field `h_e`, and homogeneous
Neumann boundary condition at `t₀`,
`d/dt variationalFreeEnergy1D ε Q 0 h_e (m t) = -α * ∫ x in 0..1, |m(t₀, x) × h_eff(t₀, x)|²`. -/
theorem variationalFreeEnergy1D_hasDerivAt {T V : Set ℝ} {t₀ ε Q α : ℝ}
    (hT : IsOpen T) (hV : IsOpen V) (ht₀ : t₀ ∈ T) (hIcc : Set.Icc (0 : ℝ) 1 ⊆ V)
    {h_e : ℝ → Fin 3 → ℝ} (hh_e : ContinuousOn h_e (Set.Icc 0 1))
    {m : ℝ → ℝ → Fin 3 → ℝ} (hm : ContDiffOn ℝ 2 (Function.uncurry m) (T ×ˢ V))
    (hbc : HasUnitCubeNeumannBC (lift1D (m t₀)))
    (hsol : IsLLGSolution (unitCube 1) T α
      (fun t ↦ effectiveField ε Q 0 (lift1D h_e) (lift1D (m t))) (fun t ↦ lift1D (m t))) :
    HasDerivAt (fun t ↦ variationalFreeEnergy1D ε Q 0 h_e (m t))
      (-α * ∫ x in (0 : ℝ)..1,
        vec3NormSq (m t₀ x ⨯₃ effectiveField1D ε Q 0 h_e (m t₀) x)) t₀ := by
  let F := Function.uncurry m
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ F) (T ×ˢ V) :=
    hm.fderiv_of_isOpen (hT.prod hV) (by norm_num)
  have hf1_cont : ContinuousOn (fderiv ℝ F) (T ×ˢ Set.Icc 0 1) :=
    hf1.continuousOn.mono (Set.prod_mono_right hIcc)
  have hm_cont : ContinuousOn F (T ×ˢ Set.Icc 0 1) :=
    (hm.of_le (by norm_num : (0 : WithTop ℕ∞) ≤ 2)).continuousOn.mono (Set.prod_mono_right hIcc)
  have hmt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ m s p.2) p.1)
      (T ×ˢ Set.Icc 0 1) :=
    ContinuousOn.congr
      ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
        hf1_cont)
      fun p hp ↦ (hasDerivAt_uncurry_fst hT hV hm hp.1 (hIcc hp.2)).deriv
  have hmx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (m p.1) p.2) (T ×ˢ Set.Icc 0 1) :=
    ContinuousOn.congr
      ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
        hf1_cont)
      fun p hp ↦ (hasDerivAt_uncurry_snd hT hV hm hp.1 (hIcc hp.2)).deriv
  have hdt_dx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ deriv (m s) p.2) p.1)
      (T ×ˢ Set.Icc 0 1) := by
    refine ContinuousOn.congr (continuousOn_sndFDeriv_apply hT hV hIcc hf1 (1, 0) (0, 1))
      fun p hp ↦ ?_
    have hev : (fun s ↦ deriv (m s) p.2) =ᶠ[𝓝 p.1] (fun s ↦ fderiv ℝ F (s, p.2) (0, 1)) := by
      filter_upwards [hT.mem_nhds hp.1] with s hs
      exact (hasDerivAt_uncurry_snd hT hV hm hs (hIcc hp.2)).deriv
    rw [hev.deriv_eq, (hasDerivAt_sndFDeriv_fst hT hV hf1 hp.1 (hIcc hp.2) (0, 1)).deriv]
  have hd_ex : HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..1, vec3NormSq (deriv (m t) x))
      (∫ x in (0 : ℝ)..1, 2 * (deriv (m t₀) x ⬝ᵥ deriv (fun s ↦ deriv (m s) x) t₀)) t₀ := by
    refine intervalIntegral_hasDerivAt_of_continuousOn
      (fun t x ↦ vec3NormSq (deriv (m t) x))
      (fun t x ↦ 2 * (deriv (m t) x ⬝ᵥ deriv (fun s ↦ deriv (m s) x) t))
      hT ht₀ (continuousOn_dotProduct hmx_cont hmx_cont) ?_
      (continuousOn_const.mul (continuousOn_dotProduct hmx_cont hdt_dx_cont))
    intro t ht x hx
    have hev : (fun s ↦ deriv (m s) x) =ᶠ[𝓝 t] (fun s ↦ fderiv ℝ F (s, x) (0, 1)) := by
      filter_upwards [hT.mem_nhds ht] with s hs
      exact (hasDerivAt_uncurry_snd hT hV hm hs (hIcc hx)).deriv
    have hd0 := (hasDerivAt_sndFDeriv_fst hT hV hf1 ht (hIcc hx) (0, 1)).congr_of_eventuallyEq hev
    have hder : HasDerivAt (fun s ↦ deriv (m s) x) (deriv (fun s ↦ deriv (m s) x) t) t := by
      rw [hd0.deriv]; exact hd0
    exact hasDerivAt_vec3NormSq hder
  have hd_an : HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..1, (m t x 1) ^ 2 + (m t x 2) ^ 2)
      (∫ x in (0 : ℝ)..1,
        2 * (![0, m t₀ x 1, m t₀ x 2] ⬝ᵥ deriv (fun s ↦ m s x) t₀)) t₀ := by
    refine intervalIntegral_hasDerivAt_of_continuousOn
      (fun t x ↦ (m t x 1) ^ 2 + (m t x 2) ^ 2)
      (fun t x ↦ 2 * (![0, m t x 1, m t x 2] ⬝ᵥ deriv (fun s ↦ m s x) t)) hT ht₀
      ((((continuous_apply 1).comp_continuousOn hm_cont).pow 2).add
        (((continuous_apply 2).comp_continuousOn hm_cont).pow 2)) ?_ ?_
    · intro t ht x hx
      have hdm : HasDerivAt (fun s ↦ m s x) (deriv (fun s ↦ m s x) t) t := by
        have h0 := hasDerivAt_uncurry_fst hT hV hm ht (hIcc hx); rwa [h0.deriv]
      have hsum := ((hasDerivAt_proj_apply hdm 1).pow 2).add ((hasDerivAt_proj_apply hdm 2).pow 2)
      have heq : 2 * m t x 1 ^ (2 - 1) * deriv (fun s ↦ m s x) t 1 +
          2 * m t x 2 ^ (2 - 1) * deriv (fun s ↦ m s x) t 2 =
          2 * (![0, m t x 1, m t x 2] ⬝ᵥ deriv (fun s ↦ m s x) t) := by
        rw [dotProduct, Fin.sum_univ_three]; simp [Matrix.cons_val]; ring
      simp only [Nat.cast_ofNat] at hsum
      rw [heq] at hsum
      exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    · have hdot : ContinuousOn (fun p : ℝ × ℝ ↦
          m p.1 p.2 1 * deriv (fun s ↦ m s p.2) p.1 1 +
            m p.1 p.2 2 * deriv (fun s ↦ m s p.2) p.1 2) (T ×ˢ Set.Icc 0 1) :=
        (((continuous_apply 1).comp_continuousOn hm_cont).mul
          ((continuous_apply 1).comp_continuousOn hmt_cont)).add
          (((continuous_apply 2).comp_continuousOn hm_cont).mul
            ((continuous_apply 2).comp_continuousOn hmt_cont))
      refine continuousOn_const.mul (ContinuousOn.congr hdot fun p _ ↦ ?_)
      rw [dotProduct, Fin.sum_univ_three]; simp [Matrix.cons_val]
  have hd_ze : HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..1, h_e x ⬝ᵥ m t x)
      (∫ x in (0 : ℝ)..1, h_e x ⬝ᵥ deriv (fun s ↦ m s x) t₀) t₀ := by
    refine intervalIntegral_hasDerivAt_of_continuousOn
      (fun t x ↦ h_e x ⬝ᵥ m t x) (fun t x ↦ h_e x ⬝ᵥ deriv (fun s ↦ m s x) t) hT ht₀
      (continuousOn_dotProduct (hh_e.comp continuousOn_snd fun _ hp ↦ hp.2) hm_cont) ?_
      (continuousOn_dotProduct (hh_e.comp continuousOn_snd fun _ hp ↦ hp.2) hmt_cont)
    intro t ht x hx
    have hdm : HasDerivAt (fun s ↦ m s x) (deriv (fun s ↦ m s x) t) t := by
      have h0 := hasDerivAt_uncurry_fst hT hV hm ht (hIcc hx); rwa [h0.deriv]
    simpa using hasDerivAt_dotProduct (hasDerivAt_const t (h_e x)) hdm
  have htot := (((hd_ex.const_mul (ε / 2)).add (hd_an.const_mul (Q / 2))).sub
    (hasDerivAt_const t₀ (0 : ℝ))).sub hd_ze
  have htot' : HasDerivAt (fun t ↦ variationalFreeEnergy1D ε Q 0 h_e (m t))
      (((ε / 2) * ∫ x in (0 : ℝ)..1,
          2 * (deriv (m t₀) x ⬝ᵥ deriv (fun s ↦ deriv (m s) x) t₀)) +
        (Q / 2) * (∫ x in (0 : ℝ)..1,
          2 * (![0, m t₀ x 1, m t₀ x 2] ⬝ᵥ deriv (fun s ↦ m s x) t₀)) - 0 -
        (∫ x in (0 : ℝ)..1, h_e x ⬝ᵥ deriv (fun s ↦ m s x) t₀)) t₀ := by
    convert htot using 1; ext t; simp [variationalFreeEnergy1D_def]
  let dt_m : ℝ → Fin 3 → ℝ := fun x ↦ deriv (fun s ↦ m s x) t₀
  have hdu_cont : ContinuousOn (deriv (m t₀)) (Set.Icc 0 1) :=
    hmx_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht₀, hx⟩
  have hv_cont : ContinuousOn dt_m (Set.Icc 0 1) :=
    hmt_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht₀, hx⟩
  have hdu_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv (m t₀)) x := fun x hx ↦ by
    have hev : deriv (m t₀) =ᶠ[𝓝 x] (fun y ↦ fderiv ℝ F (t₀, y) (0, 1)) := by
      filter_upwards [hV.mem_nhds (hIcc (Set.Ioo_subset_Icc_self hx))] with y hy
      exact (hasDerivAt_uncurry_snd hT hV hm ht₀ hy).deriv
    exact (hasDerivAt_sndFDeriv_snd hT hV hf1 ht₀ (hIcc (Set.Ioo_subset_Icc_self hx))
      (0, 1)).differentiableAt.congr_of_eventuallyEq hev
  have hv_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ dt_m x := fun x hx ↦ by
    have hev : dt_m =ᶠ[𝓝 x] (fun y ↦ fderiv ℝ F (t₀, y) (1, 0)) := by
      filter_upwards [hV.mem_nhds (hIcc (Set.Ioo_subset_Icc_self hx))] with y hy
      exact (hasDerivAt_uncurry_fst hT hV hm ht₀ hy).deriv
    exact (hasDerivAt_sndFDeriv_snd hT hV hf1 ht₀ (hIcc (Set.Ioo_subset_Icc_self hx))
      (1, 0)).differentiableAt.congr_of_eventuallyEq hev
  have hddu_cont : ContinuousOn (deriv (deriv (m t₀))) (Set.Icc 0 1) := by
    have hc := (continuousOn_sndFDeriv_apply hT hV hIcc hf1 (0, 1) (0, 1)).comp
      (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht₀, hx⟩
    refine ContinuousOn.congr hc fun x hx ↦ ?_
    have hev : deriv (m t₀) =ᶠ[𝓝 x] (fun y ↦ fderiv ℝ F (t₀, y) (0, 1)) := by
      filter_upwards [hV.mem_nhds (hIcc hx)] with y hy
      exact (hasDerivAt_uncurry_snd hT hV hm ht₀ hy).deriv
    rw [hev.deriv_eq, (hasDerivAt_sndFDeriv_snd hT hV hf1 ht₀ (hIcc hx) (0, 1)).deriv]
    rfl
  have hdv_cont : ContinuousOn (deriv dt_m) (Set.Icc 0 1) :=
    ContinuousOn.congr
      (hdt_dx_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht₀, hx⟩)
      fun x hx ↦ (clairaut_mixed_deriv hT hV hm ht₀ (hIcc hx)).symm
  have hibp := intervalIntegral_deriv_dotProduct_deriv_eq_neg_of_neumann
    hdu_cont hv_cont hdu_diff hv_diff hddu_cont hdv_cont hbc
  have hex_congr : (∫ x in (0 : ℝ)..1, 2 * (deriv (m t₀) x ⬝ᵥ deriv (fun s ↦ deriv (m s) x) t₀)) =
      2 * ∫ x in (0 : ℝ)..1, deriv (m t₀) x ⬝ᵥ deriv dt_m x := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [clairaut_mixed_deriv hT hV hm ht₀ (hIcc hx)]
  have han_congr :
      (∫ x in (0 : ℝ)..1, 2 * (![0, m t₀ x 1, m t₀ x 2] ⬝ᵥ deriv (fun s ↦ m s x) t₀)) =
      2 * ∫ x in (0 : ℝ)..1, ![0, m t₀ x 1, m t₀ x 2] ⬝ᵥ dt_m x :=
    intervalIntegral.integral_const_mul _ _
  have hint_ex : IntervalIntegrable (fun x ↦ deriv (deriv (m t₀)) x ⬝ᵥ dt_m x) volume 0 1 :=
    (continuousOn_dotProduct hddu_cont hv_cont).intervalIntegrable_of_Icc (by norm_num)
  have hint_an : IntervalIntegrable (fun x ↦ ![0, m t₀ x 1, m t₀ x 2] ⬝ᵥ dt_m x) volume 0 1 := by
    have hm_t₀ := hm_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨ht₀, hx⟩
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (ContinuousOn.congr
      ((((continuous_apply 1).comp_continuousOn hm_t₀).mul
        ((continuous_apply 1).comp_continuousOn hv_cont)).add
        (((continuous_apply 2).comp_continuousOn hm_t₀).mul
          ((continuous_apply 2).comp_continuousOn hv_cont))) fun x _ ↦ ?_)
    rw [dotProduct, Fin.sum_univ_three]; simp [Matrix.cons_val]; rfl
  have hint_ze : IntervalIntegrable (fun x ↦ h_e x ⬝ᵥ dt_m x) volume 0 1 :=
    (continuousOn_dotProduct hh_e hv_cont).intervalIntegrable_of_Icc (by norm_num)
  have hdt_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      dt_m x = llgRhs α (m t₀ x) (effectiveField1D ε Q 0 h_e (m t₀) x) := fun x hx ↦ by
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
    have hllg := hsol t₀ ht₀ y (fun i ↦ by fin_cases i; exact hx)
    dsimp only at hllg
    have hlift : (fun s ↦ lift1D (m s) y) = (fun s ↦ m s x) :=
      funext fun s ↦ lift1D_apply (m s) y
    rw [← lift1D_zero, hlift, effectiveField_lift1D] at hllg
    exact hllg.deriv
  have hsum_eq :
      (ε / 2) * (∫ x in (0 : ℝ)..1, 2 * (deriv (m t₀) x ⬝ᵥ deriv (fun s ↦ deriv (m s) x) t₀)) +
        (Q / 2) * (∫ x in (0 : ℝ)..1,
          2 * (![0, m t₀ x 1, m t₀ x 2] ⬝ᵥ deriv (fun s ↦ m s x) t₀)) - 0 -
        (∫ x in (0 : ℝ)..1, h_e x ⬝ᵥ deriv (fun s ↦ m s x) t₀) =
      -α * ∫ x in (0 : ℝ)..1, vec3NormSq (m t₀ x ⨯₃ effectiveField1D ε Q 0 h_e (m t₀) x) := by
    rw [hex_congr, han_congr, hibp]
    have h1 : (ε / 2) * (2 * -(∫ x in (0 : ℝ)..1, deriv (deriv (m t₀)) x ⬝ᵥ dt_m x)) =
        -(∫ x in (0 : ℝ)..1, ε * (deriv (deriv (m t₀)) x ⬝ᵥ dt_m x)) := by
      rw [intervalIntegral.integral_const_mul]; ring
    have h2 : (Q / 2) * (2 * ∫ x in (0 : ℝ)..1, ![0, m t₀ x 1, m t₀ x 2] ⬝ᵥ dt_m x) =
        -(∫ x in (0 : ℝ)..1, (-Q) * (![0, m t₀ x 1, m t₀ x 2] ⬝ᵥ dt_m x)) := by
      rw [intervalIntegral.integral_const_mul]; ring
    rw [sub_zero, h1, h2]
    have hi1 := hint_ex.const_mul ε
    have hi2 := hint_an.const_mul (-Q)
    have hneg : -(∫ x in (0 : ℝ)..1, ε * (deriv (deriv (m t₀)) x ⬝ᵥ dt_m x)) +
          -(∫ x in (0 : ℝ)..1, (-Q) * (![0, m t₀ x 1, m t₀ x 2] ⬝ᵥ dt_m x)) -
          (∫ x in (0 : ℝ)..1, h_e x ⬝ᵥ dt_m x) =
        -((∫ x in (0 : ℝ)..1, ε * (deriv (deriv (m t₀)) x ⬝ᵥ dt_m x)) +
          (∫ x in (0 : ℝ)..1, (-Q) * (![0, m t₀ x 1, m t₀ x 2] ⬝ᵥ dt_m x)) +
          (∫ x in (0 : ℝ)..1, h_e x ⬝ᵥ dt_m x)) := by ring
    rw [hneg, ← intervalIntegral.integral_add hi1 hi2,
      ← intervalIntegral.integral_add (hi1.add hi2) hint_ze,
      ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hpt : (ε * (deriv (deriv (m t₀)) x ⬝ᵥ dt_m x) +
        (-Q) * (![0, m t₀ x 1, m t₀ x 2] ⬝ᵥ dt_m x)) + h_e x ⬝ᵥ dt_m x =
        effectiveField1D ε Q 0 h_e (m t₀) x ⬝ᵥ dt_m x := by
      rw [effectiveField1D_def, iteratedDeriv_succ, iteratedDeriv_one]
      simp only [Pi.zero_apply, add_zero, sub_eq_add_neg]
      rw [add_dotProduct, add_dotProduct, neg_dotProduct, smul_dotProduct, smul_dotProduct,
        smul_eq_mul, smul_eq_mul]
      ring
    rw [hpt, hdt_eq x hx, dotProduct_comm, llgRhs_dot_h_eff, neg_mul]
  exact hsum_eq ▸ htot'

/-- Exact 1D variational energy dissipation identity stated for
`variationalFreeEnergy (unitCube 1)`. -/
theorem variationalFreeEnergy_unitCube_one_hasDerivAt {T V : Set ℝ} {t₀ ε Q α : ℝ}
    (hT : IsOpen T) (hV : IsOpen V) (ht₀ : t₀ ∈ T) (hIcc : Set.Icc (0 : ℝ) 1 ⊆ V)
    {h_e : ℝ → Fin 3 → ℝ} (hh_e : ContinuousOn h_e (Set.Icc 0 1))
    {m : ℝ → ℝ → Fin 3 → ℝ} (hm : ContDiffOn ℝ 2 (Function.uncurry m) (T ×ˢ V))
    (hbc : HasUnitCubeNeumannBC (lift1D (m t₀)))
    (hsol : IsLLGSolution (unitCube 1) T α
      (fun t ↦ effectiveField ε Q 0 (lift1D h_e) (lift1D (m t))) (fun t ↦ lift1D (m t))) :
    HasDerivAt
      (fun t ↦ variationalFreeEnergy (unitCube 1) ε Q 0 (lift1D h_e) (lift1D (m t)))
      (-α * ∫ x in (0 : ℝ)..1,
        vec3NormSq (m t₀ x ⨯₃ effectiveField1D ε Q 0 h_e (m t₀) x)) t₀ := by
  have heq : (fun t ↦ variationalFreeEnergy (unitCube 1) ε Q 0 (lift1D h_e) (lift1D (m t))) =
      fun t ↦ variationalFreeEnergy1D ε Q 0 h_e (m t) := by
    ext t; rw [← lift1D_zero, variationalFreeEnergy_unitCube_one_eq]
  rw [heq]
  exact variationalFreeEnergy1D_hasDerivAt hT hV ht₀ hIcc hh_e hm hbc hsol

/-- Nonpositivity of the variational free-energy time derivative for `0 ≤ α`. -/
theorem variationalFreeEnergy_unitCube_one_deriv_nonpos {α : ℝ} (hα : 0 ≤ α)
    {m : ℝ → ℝ → Fin 3 → ℝ} {h_e : ℝ → Fin 3 → ℝ} (t₀ ε Q : ℝ) :
    -α * ∫ x in (0 : ℝ)..1, vec3NormSq (m t₀ x ⨯₃ effectiveField1D ε Q 0 h_e (m t₀) x) ≤ 0 := by
  have hint : 0 ≤ ∫ x in (0 : ℝ)..1,
      vec3NormSq (m t₀ x ⨯₃ effectiveField1D ε Q 0 h_e (m t₀) x) :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ vec3NormSq_nonneg _
  nlinarith

/-- Monotonicity (non-increasingness in time) of `variationalFreeEnergy` on a convex open time
interval `T` for `0 ≤ α`. -/
theorem variationalFreeEnergy_unitCube_one_antitoneOn {T V : Set ℝ} {ε Q α : ℝ}
    (hT : IsOpen T) (hT_conv : Convex ℝ T) (hV : IsOpen V) (hIcc : Set.Icc (0 : ℝ) 1 ⊆ V)
    (hα : 0 ≤ α) {h_e : ℝ → Fin 3 → ℝ} (hh_e : ContinuousOn h_e (Set.Icc 0 1))
    {m : ℝ → ℝ → Fin 3 → ℝ} (hm : ContDiffOn ℝ 2 (Function.uncurry m) (T ×ˢ V))
    (hbc : ∀ t ∈ T, HasUnitCubeNeumannBC (lift1D (m t)))
    (hsol : IsLLGSolution (unitCube 1) T α
      (fun t ↦ effectiveField ε Q 0 (lift1D h_e) (lift1D (m t))) (fun t ↦ lift1D (m t))) :
    AntitoneOn
      (fun t ↦ variationalFreeEnergy (unitCube 1) ε Q 0 (lift1D h_e) (lift1D (m t))) T := by
  refine antitoneOn_of_deriv_nonpos hT_conv ?_ ?_ ?_
  · exact fun t ht ↦ (variationalFreeEnergy_unitCube_one_hasDerivAt hT hV ht hIcc hh_e hm
      (hbc t ht) hsol).continuousAt.continuousWithinAt
  · exact fun t ht ↦ (variationalFreeEnergy_unitCube_one_hasDerivAt hT hV (interior_subset ht)
      hIcc hh_e hm (hbc t (interior_subset ht)) hsol).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht_mem : t ∈ T := interior_subset ht
    have hd := variationalFreeEnergy_unitCube_one_hasDerivAt hT hV ht_mem hIcc hh_e hm
      (hbc t ht_mem) hsol
    rw [hd.deriv]
    exact variationalFreeEnergy_unitCube_one_deriv_nonpos hα t ε Q

end EnergyDissipation1D

end Papers.arxiv_2606_28113
