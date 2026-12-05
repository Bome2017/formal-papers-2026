module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, "The Naito--Okuda--Ouyang Biconcave
   Red Blood Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force
   Residues", arXiv:2609.28278, https://arxiv.org/abs/2609.28278. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28278.PlaneDivergence

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Integral First Variations of Surface Area and Oriented Volume

Formalization of parametric compact-support set-integral differentiation and the first-variation
formulas for surface area and oriented volume in Section 2.1.2 (line 146) of Hao Wu,
*The Naito--Okuda--Ouyang Biconcave Red Blood Cell Profile as a Finite-Energy Unbranched Weak
Immersion with Point-Force Residues* (`JCP_rev10b-3-2-2.tex`,
`arXiv:2609.28278`).

## Main declarations

- **Parametric differentiation and variation bounds**: `hasDerivAt_setIntegral_compactSupport`,
  `exists_pos_delta_additiveVariation`.
- **First variations of surface area**: `hasDerivAt_surfaceArea_additiveVariation`,
  `hasDerivAt_surfaceArea_normalVariation`.
- **First variations of oriented volume**: `hasDerivAt_orientedVolume_additiveVariation`,
  `hasDerivAt_orientedVolume_normalVariation`.

## Source correspondence

- Section 2.1.2 (`\label{sec:variation}`, line 146): `\delta A = -\int 2H \eta\, dA` and
  `\delta V = \int \eta\, dA` (along both additive variations `X + t V` and normal variations
  `X + t η n`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set
open scoped Topology

/-! ### Vector algebra and directional derivative helpers -/

private lemma space3_inner_eq (u v : Space3) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

private lemma space3Cross_add_left (u₁ u₂ v : Space3) :
    space3Cross (u₁ + u₂) v = space3Cross u₁ v + space3Cross u₂ v := by
  ext i; fin_cases i <;> simp [space3Cross_def] <;> ring

private lemma space3Cross_add_right (u v₁ v₂ : Space3) :
    space3Cross u (v₁ + v₂) = space3Cross u v₁ + space3Cross u v₂ := by
  ext i; fin_cases i <;> simp [space3Cross_def] <;> ring

private lemma space3Cross_smul_left (c : ℝ) (u v : Space3) :
    space3Cross (c • u) v = c • space3Cross u v := by
  ext i; fin_cases i <;> simp [space3Cross_def] <;> ring

private lemma space3Cross_smul_right (c : ℝ) (u v : Space3) :
    space3Cross u (c • v) = c • space3Cross u v := by
  ext i; fin_cases i <;> simp [space3Cross_def] <;> ring

private lemma space3Cross_self (u : Space3) : space3Cross u u = 0 := by
  ext i; fin_cases i <;> simp [space3Cross_def] <;> ring

private lemma space3Cross_antisymm (u v : Space3) :
    space3Cross u v + space3Cross v u = 0 := by
  ext i; fin_cases i <;> simp [space3Cross_def] <;> ring

private lemma space3_triple_anticyc_left (a b c : Space3) :
    inner ℝ a (space3Cross b c) = -inner ℝ b (space3Cross a c) := by
  simp only [space3_inner_eq, space3Cross_apply_zero, space3Cross_apply_one, space3Cross_apply_two]
  ring

private lemma space3_triple_anticyc_right (a b c : Space3) :
    inner ℝ a (space3Cross b c) = -inner ℝ c (space3Cross b a) := by
  simp only [space3_inner_eq, space3Cross_apply_zero, space3Cross_apply_one, space3Cross_apply_two]
  ring

private lemma space3Vec_zero : space3Vec 0 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

private lemma space3Cross_norm_le (u v : Space3) : ‖space3Cross u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖space3Cross u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    have h1 : ‖space3Cross u v‖ ^ 2 =
        (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
          (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, space3_inner_eq]
      simp only [space3Cross_apply_zero, space3Cross_apply_one, space3Cross_apply_two]
      ring
    have hu : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, space3_inner_eq]; ring
    have hv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, space3_inner_eq]; ring
    rw [mul_pow, hu, hv, h1]
    nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg u) (norm_nonneg v))).2

private lemma hasDerivAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane2 → F} {x : Plane2} (hf : DifferentiableAt ℝ f x) (v : Plane2) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (fderiv ℝ f x v) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt 0 hline

private lemma fderiv_apply_symm_local {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) x u = fderiv ℝ (fun y ↦ fderiv ℝ f y u) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ f y v) x =
      (ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ f y u) x =
      (ContinuousLinearMap.apply ℝ F u).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ F u).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [h1, h2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq u v

private lemma partial_additiveVariation_local {X V : Plane2 → Space3} {x : Plane2}
    (hX : DifferentiableAt ℝ X x) (hV : DifferentiableAt ℝ V x) (t : ℝ) (i : Fin 2) :
    fderiv ℝ (additiveVariation X V t) x (planeBasisVec i) =
      fderiv ℝ X x (planeBasisVec i) + t • fderiv ℝ V x (planeBasisVec i) := by
  have hfun : additiveVariation X V t = X + t • V := by
    ext y c; simp [additiveVariation_def]
  rw [hfun, (hX.hasFDerivAt.add (hV.hasFDerivAt.const_smul t)).fderiv]
  rfl

private lemma hasDerivAt_space3Cross_line {u v : ℝ → Space3} {u' v' : Space3} {t₀ : ℝ}
    (hu : HasDerivAt u u' t₀) (hv : HasDerivAt v v' t₀) :
    HasDerivAt (fun t ↦ space3Cross (u t) (v t))
      (space3Cross u' (v t₀) + space3Cross (u t₀) v') t₀ := by
  let proj : Fin 3 → Space3 →L[ℝ] ℝ := fun c ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
  have huc : ∀ c : Fin 3, HasDerivAt (fun t ↦ u t c) (u' c) t₀ := fun c ↦
    (proj c).hasFDerivAt.comp_hasDerivAt t₀ hu
  have hvc : ∀ c : Fin 3, HasDerivAt (fun t ↦ v t c) (v' c) t₀ := fun c ↦
    (proj c).hasFDerivAt.comp_hasDerivAt t₀ hv
  have h0_eq : (fun t ↦ space3Cross (u t) (v t) 0) = fun t ↦ u t 1 * v t 2 - u t 2 * v t 1 :=
    funext fun t ↦ space3Cross_apply_zero _ _
  have h1_eq : (fun t ↦ space3Cross (u t) (v t) 1) = fun t ↦ u t 2 * v t 0 - u t 0 * v t 2 :=
    funext fun t ↦ space3Cross_apply_one _ _
  have h2_eq : (fun t ↦ space3Cross (u t) (v t) 2) = fun t ↦ u t 0 * v t 1 - u t 1 * v t 0 :=
    funext fun t ↦ space3Cross_apply_two _ _
  have h0 : HasDerivAt (fun t ↦ space3Cross (u t) (v t) 0)
      ((space3Cross u' (v t₀) + space3Cross (u t₀) v') 0) t₀ := by
    rw [h0_eq]
    refine (((huc 1).mul (hvc 2)).sub ((huc 2).mul (hvc 1))).congr_deriv ?_
    simp only [PiLp.add_apply, space3Cross_apply_zero]
    ring
  have h1 : HasDerivAt (fun t ↦ space3Cross (u t) (v t) 1)
      ((space3Cross u' (v t₀) + space3Cross (u t₀) v') 1) t₀ := by
    rw [h1_eq]
    refine (((huc 2).mul (hvc 0)).sub ((huc 0).mul (hvc 2))).congr_deriv ?_
    simp only [PiLp.add_apply, space3Cross_apply_one]
    ring
  have h2 : HasDerivAt (fun t ↦ space3Cross (u t) (v t) 2)
      ((space3Cross u' (v t₀) + space3Cross (u t₀) v') 2) t₀ := by
    rw [h2_eq]
    refine (((huc 0).mul (hvc 1)).sub ((huc 1).mul (hvc 0))).congr_deriv ?_
    simp only [PiLp.add_apply, space3Cross_apply_two]
    ring
  have hfun : (fun t ↦ space3Cross (u t) (v t)) = fun t ↦
      (space3Cross (u t) (v t) 0 • space3Vec 1 0 0 +
        space3Cross (u t) (v t) 1 • space3Vec 0 1 0) +
        space3Cross (u t) (v t) 2 • space3Vec 0 0 1 := by
    ext t c
    fin_cases c <;> simp [space3Cross_def]
  have hrhs : space3Cross u' (v t₀) + space3Cross (u t₀) v' =
      ((space3Cross u' (v t₀) + space3Cross (u t₀) v') 0 • space3Vec 1 0 0 +
        (space3Cross u' (v t₀) + space3Cross (u t₀) v') 1 • space3Vec 0 1 0) +
        (space3Cross u' (v t₀) + space3Cross (u t₀) v') 2 • space3Vec 0 0 1 := by
    ext c
    fin_cases c <;> simp
  rw [hfun, hrhs]
  exact ((h0.smul_const (space3Vec 1 0 0)).add (h1.smul_const (space3Vec 0 1 0))).add
    (h2.smul_const (space3Vec 0 0 1))

private lemma continuousOn_space3Cross {u v : Plane2 → Space3} {U : Set Plane2}
    (hu : ContinuousOn u U) (hv : ContinuousOn v U) :
    ContinuousOn (fun y ↦ space3Cross (u y) (v y)) U := by
  have hcomp : ∀ (f : Plane2 → Space3) (hf : ContinuousOn f U) (c : Fin 3),
      ContinuousOn (fun y ↦ f y c) U := by
    intro f hf c
    let proj : Space3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
    exact proj.continuous.comp_continuousOn hf
  have hc : (fun y ↦ space3Cross (u y) (v y)) = fun y ↦
      ((u y 1 * v y 2 - u y 2 * v y 1) • space3Vec 1 0 0 +
        (u y 2 * v y 0 - u y 0 * v y 2) • space3Vec 0 1 0) +
        (u y 0 * v y 1 - u y 1 * v y 0) • space3Vec 0 0 1 := by
    ext y i
    fin_cases i <;> simp [space3Cross_def]
  rw [hc]
  exact (((((hcomp u hu 1).mul (hcomp v hv 2)).sub ((hcomp u hu 2).mul (hcomp v hv 1))).smul
      continuousOn_const).add
    ((((hcomp u hu 2).mul (hcomp v hv 0)).sub ((hcomp u hu 0).mul (hcomp v hv 2))).smul
      continuousOn_const)).add
    ((((hcomp u hu 0).mul (hcomp v hv 1)).sub ((hcomp u hu 1).mul (hcomp v hv 0))).smul
      continuousOn_const)

private lemma contDiffAt_space3Cross {u v : Plane2 → Space3} {y : Plane2}
    {n : WithTop ℕ∞} (hu : ContDiffAt ℝ n u y) (hv : ContDiffAt ℝ n v y) :
    ContDiffAt ℝ n (fun z ↦ space3Cross (u z) (v z)) y := by
  have hcomp : ∀ (f : Plane2 → Space3) (hf : ContDiffAt ℝ n f y) (c : Fin 3),
      ContDiffAt ℝ n (fun z ↦ f z c) y := by
    intro f hf c
    let proj : Space3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
    exact proj.contDiff.contDiffAt.comp y hf
  have hc : (fun z ↦ space3Cross (u z) (v z)) = fun z ↦
      ((u z 1 * v z 2 - u z 2 * v z 1) • space3Vec 1 0 0 +
        (u z 2 * v z 0 - u z 0 * v z 2) • space3Vec 0 1 0) +
        (u z 0 * v z 1 - u z 1 * v z 0) • space3Vec 0 0 1 := by
    ext z i
    fin_cases i <;> simp [space3Cross_def]
  rw [hc]
  exact (((((hcomp u hu 1).mul (hcomp v hv 2)).sub ((hcomp u hu 2).mul (hcomp v hv 1))).smul
      contDiffAt_const).add
    ((((hcomp u hu 2).mul (hcomp v hv 0)).sub ((hcomp u hu 0).mul (hcomp v hv 2))).smul
      contDiffAt_const)).add
    ((((hcomp u hu 0).mul (hcomp v hv 1)).sub ((hcomp u hu 1).mul (hcomp v hv 0))).smul
      contDiffAt_const)

/-! ### Parametric differentiation and uniform variation bounds -/

/-- Dominated differentiation of a compactly supported parameter-dependent set integral over `S`
at `t = 0`. -/
theorem hasDerivAt_setIntegral_compactSupport {U S K : Set Plane2}
    (hU : IsOpen U) (hS : MeasurableSet S) (hUS : U ⊆ S) (hK : IsCompact K) (hKU : K ⊆ U)
    {G Gt : ℝ → Plane2 → ℝ} {δ B : ℝ} (hδ : 0 < δ)
    (hInt0 : IntegrableOn (G 0) S)
    (hG_eq : ∀ x ∉ K, ∀ t : ℝ, G t x = G 0 x)
    (hGt_zero : ∀ x ∈ U, x ∉ K → Gt 0 x = 0)
    (hG_cont : ∀ t ∈ Ioo (-δ) δ, ContinuousOn (G t) U)
    (hGt0_cont : ContinuousOn (Gt 0) U)
    (hderiv : ∀ x ∈ K, ∀ t ∈ Ioo (-δ) δ, HasDerivAt (fun s ↦ G s x) (Gt t x) t)
    (hbound : ∀ x ∈ K, ∀ t ∈ Ioo (-δ) δ, ‖Gt t x‖ ≤ B) :
    HasDerivAt (fun t ↦ ∫ x in S, G t x) (∫ x in U, Gt 0 x) 0 := by
  classical
  let F : ℝ → Plane2 → ℝ := fun t x ↦ G t x - G 0 x
  let F' : ℝ → Plane2 → ℝ := fun t x ↦ if x ∈ K then Gt t x else 0
  let bnd : Plane2 → ℝ := fun x ↦ if x ∈ K then max B 0 else 0
  have hInt_of_cont_zero : ∀ {φ : Plane2 → ℝ},
      ContinuousOn φ U → (∀ x ∉ K, φ x = 0) → IntegrableOn φ S := by
    intro φ hφ hφ0
    have hK_int : IntegrableOn φ K := (hφ.mono hKU).integrableOn_compact hK
    have hSK_int : IntegrableOn φ (S \ K) := by
      refine integrableOn_zero.congr_fun ?_ (hS.diff hK.isClosed.measurableSet)
      intro x hx
      exact (hφ0 x hx.2).symm
    have hunion : K ∪ (S \ K) = S := union_sdiff_cancel (hKU.trans hUS)
    rw [← hunion]
    exact hK_int.union hSK_int
  have hF_int0 : Integrable (F 0) (volume.restrict S) := by
    have h0 : F 0 = 0 := by ext x; simp [F]
    rw [h0]
    exact integrable_zero _ _ _
  have hF_int : ∀ t ∈ Ioo (-δ) δ, Integrable (F t) (volume.restrict S) := fun t ht ↦
    hInt_of_cont_zero ((hG_cont t ht).sub (hG_cont 0 ⟨by linarith, hδ⟩))
      fun x hx ↦ by simp [F, hG_eq x hx t]
  have hs : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hδ
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (volume.restrict S) :=
    Eventually.mono hs fun t ht ↦ (hF_int t ht).aestronglyMeasurable
  have hF'_int0_K : IntegrableOn (F' 0) K := by
    refine ((hGt0_cont.mono hKU).integrableOn_compact hK).congr_fun ?_ hK.isClosed.measurableSet
    intro x hx
    dsimp only [F']
    split_ifs
    rfl
  have hF'_int0_SK : IntegrableOn (F' 0) (S \ K) := by
    refine integrableOn_zero.congr_fun ?_ (hS.diff hK.isClosed.measurableSet)
    intro x hx
    simp only [F', hx.2, ↓reduceIte]
  have hF'_int0_S : IntegrableOn (F' 0) S := by
    have hunion : K ∪ (S \ K) = S := union_sdiff_cancel (hKU.trans hUS)
    rw [← hunion]
    exact hF'_int0_K.union hF'_int0_SK
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict S) := hF'_int0_S.aestronglyMeasurable
  have hbound_int : Integrable bnd (volume.restrict S) := by
    have hK_bnd : IntegrableOn bnd K := by
      refine (integrableOn_const (C := max B 0) (hs := hK.measure_lt_top.ne)
        (hC := by simp)).congr_fun ?_ hK.isClosed.measurableSet
      intro x hx
      simp only [bnd, hx, ↓reduceIte]
    have hSK_bnd : IntegrableOn bnd (S \ K) := by
      refine integrableOn_zero.congr_fun ?_ (hS.diff hK.isClosed.measurableSet)
      intro x hx
      simp only [bnd, hx.2, ↓reduceIte]
    have hunion : K ∪ (S \ K) = S := union_sdiff_cancel (hKU.trans hUS)
    rw [← hunion]
    exact hK_bnd.union hSK_bnd
  have h_bound : ∀ᵐ x ∂volume.restrict S, ∀ t ∈ Ioo (-δ) δ, ‖F' t x‖ ≤ bnd x :=
    Eventually.of_forall fun x t ht ↦ by
      dsimp only [F', bnd]
      split_ifs with hx
      · exact (hbound x hx t ht).trans (le_max_left B 0)
      · simp only [norm_zero, le_rfl]
  have h_diff : ∀ᵐ x ∂volume.restrict S, ∀ t ∈ Ioo (-δ) δ, HasDerivAt (F · x) (F' t x) t :=
    Eventually.of_forall fun x t ht ↦ by
      dsimp only [F']
      split_ifs with hx
      · exact (hderiv x hx t ht).sub_const (G 0 x)
      · refine (hasDerivAt_const t 0).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
        simp [F, hG_eq x hx s]
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int0 hF'_meas
    h_bound hbound_int h_diff).2
  have hadd := hparam.add_const (∫ x in S, G 0 x)
  have hev_int : (fun t ↦ ∫ x in S, G t x) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ (∫ x in S, F t x) + ∫ x in S, G 0 x := by
    filter_upwards [hs] with t ht
    rw [← integral_add (hF_int t ht) hInt0]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [F, Pi.add_apply]
    ring
  have hEq_rhs : ∫ x in S, F' 0 x = ∫ x in U, Gt 0 x := by
    have hunionS : K ∪ (S \ K) = S := union_sdiff_cancel (hKU.trans hUS)
    have hunionU : K ∪ (U \ K) = U := union_sdiff_cancel hKU
    have hGt_K : IntegrableOn (Gt 0) K := (hGt0_cont.mono hKU).integrableOn_compact hK
    have hGt_UK : IntegrableOn (Gt 0) (U \ K) := by
      refine integrableOn_zero.congr_fun ?_ (hU.sdiff hK.isClosed).measurableSet
      intro x hx
      exact (hGt_zero x hx.1 hx.2).symm
    have h1 : ∫ x in S, F' 0 x = ∫ x in K, Gt 0 x := by
      rw [← hunionS, setIntegral_union disjoint_sdiff_self_right
        (hS.diff hK.isClosed.measurableSet) hF'_int0_K hF'_int0_SK]
      have hA : ∫ x in K, F' 0 x = ∫ x in K, Gt 0 x := by
        refine setIntegral_congr_fun hK.isClosed.measurableSet fun x hx ↦ ?_
        simp only [F', hx, ↓reduceIte]
      have hB : ∫ x in S \ K, F' 0 x = 0 := by
        rw [setIntegral_congr_fun (hS.diff hK.isClosed.measurableSet) (g := fun _ ↦ 0)
          fun x hx ↦ by simp only [F', hx.2, ↓reduceIte], integral_zero]
      rw [hA, hB, add_zero]
    have h2 : ∫ x in U, Gt 0 x = ∫ x in K, Gt 0 x := by
      rw [← hunionU, setIntegral_union disjoint_sdiff_self_right
        (hU.sdiff hK.isClosed).measurableSet hGt_K hGt_UK]
      have hB : ∫ x in U \ K, Gt 0 x = 0 := by
        rw [setIntegral_congr_fun (hU.sdiff hK.isClosed).measurableSet fun x hx ↦
          hGt_zero x hx.1 hx.2, integral_zero]
      rw [hB, add_zero]
    rw [h1, h2]
  rw [hEq_rhs] at hadd
  exact hadd.congr_of_eventuallyEq hev_int

/-- Uniform nondegeneracy and first-derivative bounds on compact `K ⊆ U` for small additive
variations `X + t V`. -/
theorem exists_pos_delta_additiveVariation {U K : Set Plane2}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {X : Plane2 → Space3} (hX : ContDiffOn ℝ 1 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0)
    {V : Plane2 → Space3} (hV : ContDiff ℝ 1 V) :
    ∃ δ > 0, ∃ m₀ > 0, ∃ M₁ > 0,
      (∀ x ∈ K, ∀ t ∈ Ioo (-δ) δ, m₀ ≤ areaDensity (additiveVariation X V t) x) ∧
      (∀ x ∈ K, ∀ i : Fin 2,
        ‖fderiv ℝ X x (planeBasisVec i)‖ ≤ M₁ ∧ ‖fderiv ℝ V x (planeBasisVec i)‖ ≤ M₁) := by
  have hc_dX : ∀ i : Fin 2, ContinuousOn (fun x ↦ ‖fderiv ℝ X x (planeBasisVec i)‖) U := by
    intro i x hxU
    have h1 : ContDiffAt ℝ 0 (fderiv ℝ X) x :=
      (hX.contDiffAt (hU.mem_nhds hxU)).fderiv_right (by norm_num)
    exact ((h1.continuousAt.clm_apply continuousAt_const).norm).continuousWithinAt
  have hc_dV : ∀ i : Fin 2, Continuous (fun x ↦ ‖fderiv ℝ V x (planeBasisVec i)‖) := fun i ↦
    ((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm
  obtain ⟨C₀, hC₀⟩ := (hK.image_of_continuousOn ((hc_dX 0).mono hKU)).bddAbove
  obtain ⟨C₁, hC₁⟩ := (hK.image_of_continuousOn ((hc_dX 1).mono hKU)).bddAbove
  obtain ⟨D₀, hD₀⟩ := (hK.image (hc_dV 0)).bddAbove
  obtain ⟨D₁, hD₁⟩ := (hK.image (hc_dV 1)).bddAbove
  set M₁ : ℝ := max (max (max C₀ C₁) (max D₀ D₁)) 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₁_bd : ∀ x ∈ K, ∀ i : Fin 2,
      ‖fderiv ℝ X x (planeBasisVec i)‖ ≤ M₁ ∧ ‖fderiv ℝ V x (planeBasisVec i)‖ ≤ M₁ := by
    intro x hxK i
    have hx_le : ‖fderiv ℝ X x (planeBasisVec i)‖ ≤ M₁ := by
      fin_cases i
      · exact (hC₀ (mem_image_of_mem _ hxK)).trans
          ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
      · exact (hC₁ (mem_image_of_mem _ hxK)).trans
          ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    have hv_le : ‖fderiv ℝ V x (planeBasisVec i)‖ ≤ M₁ := by
      fin_cases i
      · exact (hD₀ (mem_image_of_mem _ hxK)).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      · exact (hD₁ (mem_image_of_mem _ hxK)).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    exact ⟨hx_le, hv_le⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, M₁, hM₁_pos, fun _ hxK ↦ False.elim hxK, ?_⟩
    intro _ hxK
    exact False.elim hxK
  · have hX_1 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) X U := by convert hX; norm_num
    have hc_ρ : ContinuousOn (areaDensity X) U :=
      (contDiffOn_areaDensity hU hX_1 hx).continuousOn
    obtain ⟨x₀, hx₀K, hx₀min⟩ := hK.exists_isMinOn hKne (hc_ρ.mono hKU)
    set m : ℝ := areaDensity X x₀
    have hm_pos : 0 < m :=
      lt_of_le_of_ne (by dsimp only [m]; rw [areaDensity_def]; exact norm_nonneg _)
        (hx x₀ (hKU hx₀K)).symm
    set δ : ℝ := min 1 (m / (6 * M₁ ^ 2))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hm_pos (by positivity))
    refine ⟨δ, hδ_pos, m / 2, half_pos hm_pos, M₁, hM₁_pos, ?_, hM₁_bd⟩
    intro x hxK t ht
    have hm_x : m ≤ areaDensity X x := hx₀min hxK
    have hX_diff : DifferentiableAt ℝ X x :=
      (hX.contDiffAt (hU.mem_nhds (hKU hxK))).differentiableAt one_ne_zero
    have hV_diff : DifferentiableAt ℝ V x := hV.differentiable one_ne_zero x
    let c0 := space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1))
    let c1 := space3Cross (fderiv ℝ V x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1)) +
      space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ V x (planeBasisVec 1))
    let c2 := space3Cross (fderiv ℝ V x (planeBasisVec 0)) (fderiv ℝ V x (planeBasisVec 1))
    have hcross : space3Cross (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 0))
        (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 1)) =
        c0 + (t • c1 + t ^ 2 • c2) := by
      rw [partial_additiveVariation_local hX_diff hV_diff t 0,
        partial_additiveVariation_local hX_diff hV_diff t 1,
        space3Cross_add_left, space3Cross_add_right, space3Cross_add_right,
        space3Cross_smul_left, space3Cross_smul_right, space3Cross_smul_left,
        space3Cross_smul_right, smul_smul, ← sq]
      dsimp only [c0, c1, c2]
      rw [smul_add]
      module
    have htabs : |t| < δ := abs_lt.mpr ht
    have ht1 : |t| ≤ 1 := htabs.le.trans (min_le_left _ _)
    have ht2 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
    have hbd1 : ‖c1‖ ≤ 2 * M₁ ^ 2 := by
      have h0x := (hM₁_bd x hxK 0).1
      have h1x := (hM₁_bd x hxK 1).1
      have h0v := (hM₁_bd x hxK 0).2
      have h1v := (hM₁_bd x hxK 1).2
      have ha :
          ‖space3Cross (fderiv ℝ V x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1))‖ ≤
            M₁ * M₁ :=
        (space3Cross_norm_le _ _).trans (by gcongr)
      have hb :
          ‖space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ V x (planeBasisVec 1))‖ ≤
            M₁ * M₁ :=
        (space3Cross_norm_le _ _).trans (by gcongr)
      calc ‖c1‖ ≤ ‖space3Cross (fderiv ℝ V x (planeBasisVec 0))
              (fderiv ℝ X x (planeBasisVec 1))‖ +
            ‖space3Cross (fderiv ℝ X x (planeBasisVec 0))
              (fderiv ℝ V x (planeBasisVec 1))‖ := norm_add_le _ _
        _ ≤ M₁ * M₁ + M₁ * M₁ := add_le_add ha hb
        _ = 2 * M₁ ^ 2 := by ring
    have hbd2 : ‖c2‖ ≤ M₁ ^ 2 := by
      have hc2 :=
        space3Cross_norm_le (fderiv ℝ V x (planeBasisVec 0)) (fderiv ℝ V x (planeBasisVec 1))
      have h0v := (hM₁_bd x hxK 0).2
      have h1v := (hM₁_bd x hxK 1).2
      calc ‖c2‖ ≤ ‖fderiv ℝ V x (planeBasisVec 0)‖ * ‖fderiv ℝ V x (planeBasisVec 1)‖ := hc2
        _ ≤ M₁ * M₁ := by gcongr
        _ = M₁ ^ 2 := by ring
    have hpert : ‖t • c1 + t ^ 2 • c2‖ ≤ m / 2 := by
      calc ‖t • c1 + t ^ 2 • c2‖
          ≤ ‖t • c1‖ + ‖t ^ 2 • c2‖ := norm_add_le _ _
        _ = |t| * ‖c1‖ + |t| ^ 2 * ‖c2‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
        _ ≤ |t| * (2 * M₁ ^ 2) + |t| * M₁ ^ 2 := by gcongr
        _ = |t| * (3 * M₁ ^ 2) := by ring
        _ ≤ (m / (6 * M₁ ^ 2)) * (3 * M₁ ^ 2) := by
            gcongr; exact htabs.le.trans (min_le_right _ _)
        _ = m / 2 := by field_simp; norm_num
    have htri : ‖c0‖ - ‖t • c1 + t ^ 2 • c2‖ ≤ ‖c0 + (t • c1 + t ^ 2 • c2)‖ := by
      have h := norm_add_le (c0 + (t • c1 + t ^ 2 • c2)) (-(t • c1 + t ^ 2 • c2))
      rw [add_neg_cancel_right, norm_neg] at h
      linarith
    rw [areaDensity_def, hcross]
    have hc0 : ‖c0‖ = areaDensity X x := (areaDensity_def X x).symm
    linarith

private lemma hasDerivAt_areaDensity_additiveVariation_at {X V : Plane2 → Space3} {x : Plane2}
    (hX : DifferentiableAt ℝ X x) (hV : DifferentiableAt ℝ V x) (t₀ : ℝ)
    (ht₀ : areaDensity (additiveVariation X V t₀) x ≠ 0) :
    HasDerivAt (fun t ↦ areaDensity (additiveVariation X V t) x)
      (inner ℝ (unitNormal (additiveVariation X V t₀) x)
        (space3Cross (fderiv ℝ V x (planeBasisVec 0))
            (fderiv ℝ (additiveVariation X V t₀) x (planeBasisVec 1)) +
          space3Cross (fderiv ℝ (additiveVariation X V t₀) x (planeBasisVec 0))
            (fderiv ℝ V x (planeBasisVec 1)))) t₀ := by
  let c0 := space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1))
  let c1 := space3Cross (fderiv ℝ V x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1)) +
    space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ V x (planeBasisVec 1))
  let c2 := space3Cross (fderiv ℝ V x (planeBasisVec 0)) (fderiv ℝ V x (planeBasisVec 1))
  let u : ℝ → Space3 := fun t ↦ c0 + t • c1 + t ^ 2 • c2
  have hu_eq : ∀ t : ℝ,
      space3Cross (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 0))
        (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 1)) = u t := by
    intro t
    rw [partial_additiveVariation_local hX hV t 0, partial_additiveVariation_local hX hV t 1,
      space3Cross_add_left, space3Cross_add_right, space3Cross_add_right,
      space3Cross_smul_left, space3Cross_smul_right, space3Cross_smul_left,
      space3Cross_smul_right, smul_smul, ← sq]
    dsimp only [u, c0, c1, c2]
    rw [smul_add]
    module
  have hu_deriv : HasDerivAt u (c1 + (2 * t₀) • c2) t₀ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ c0 + t • c1) c1 t₀ := by
      simpa using ((hasDerivAt_id t₀).smul_const c1).const_add c0
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 • c2) ((2 * t₀) • c2) t₀ := by
      simpa using ((hasDerivAt_id t₀).pow 2).smul_const c2
    exact h1.add h2
  have hnorm_deriv : HasDerivAt (fun t ↦ Real.sqrt (inner ℝ (u t) (u t)))
      (inner ℝ ((‖u t₀‖)⁻¹ • u t₀) (c1 + (2 * t₀) • c2)) t₀ := by
    have hpos : 0 < inner ℝ (u t₀) (u t₀) := by
      rw [real_inner_self_eq_norm_sq, ← hu_eq t₀]
      exact sq_pos_of_ne_zero (by simpa [areaDensity_def] using ht₀)
    have hsq := hu_deriv.inner ℝ hu_deriv
    refine (hsq.sqrt hpos.ne').congr_deriv ?_
    have hnorm0 : ‖u t₀‖ ≠ 0 := by simpa [areaDensity_def, hu_eq t₀] using ht₀
    have hrt : Real.sqrt (inner ℝ (u t₀) (u t₀)) = ‖u t₀‖ := by
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    have hcomm := real_inner_comm (c1 + (2 * t₀) • c2) (u t₀)
    rw [hrt, ← hcomm, real_inner_smul_left]
    field_simp [hnorm0]
    ring
  have hfun : (fun t ↦ areaDensity (additiveVariation X V t) x) =
      fun t ↦ Real.sqrt (inner ℝ (u t) (u t)) := by
    ext t
    rw [areaDensity_def, hu_eq t, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hfun]
  refine hnorm_deriv.congr_deriv ?_
  have hunit : (‖u t₀‖)⁻¹ • u t₀ = unitNormal (additiveVariation X V t₀) x := by
    rw [unitNormal_def, areaDensity_def, hu_eq t₀]
  have hvec : c1 + (2 * t₀) • c2 =
      space3Cross (fderiv ℝ V x (planeBasisVec 0))
          (fderiv ℝ (additiveVariation X V t₀) x (planeBasisVec 1)) +
        space3Cross (fderiv ℝ (additiveVariation X V t₀) x (planeBasisVec 0))
          (fderiv ℝ V x (planeBasisVec 1)) := by
    rw [partial_additiveVariation_local hX hV t₀ 0, partial_additiveVariation_local hX hV t₀ 1,
      space3Cross_add_right, space3Cross_add_left, space3Cross_smul_right,
      space3Cross_smul_left]
    dsimp only [c1, c2]
    module
  rw [hunit, hvec]

private lemma space3_tangent_normal_decomp {X : Plane2 → Space3} {x : Plane2}
    (hx : areaDensity X x ≠ 0) (v : Space3) :
    v = (∑ k : Fin 2, (∑ l : Fin 2, (immersionMetric X x)⁻¹ k l *
        inner ℝ v (fderiv ℝ X x (planeBasisVec l))) • fderiv ℝ X x (planeBasisVec k)) +
      inner ℝ v (unitNormal X x) • unitNormal X x := by
  let vnorm := inner ℝ v (unitNormal X x) • unitNormal X x
  let vtan := ∑ k : Fin 2, (∑ l : Fin 2, (immersionMetric X x)⁻¹ k l *
    inner ℝ v (fderiv ℝ X x (planeBasisVec l))) • fderiv ℝ X x (planeBasisVec k)
  let d := (v - vnorm) - vtan
  have hdet : (immersionMetric X x).det ≠ 0 := ((det_immersionMetric_pos_iff X x).mpr hx).ne'
  have hginv : (immersionMetric X x)⁻¹ * immersionMetric X x = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hd_u : ∀ i : Fin 2, inner ℝ d (fderiv ℝ X x (planeBasisVec i)) = 0 := by
    intro i
    dsimp only [d, vnorm, vtan]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
    have hi0 := unitNormal_inner_partial_eq_zero X x i
    rw [hi0, mul_zero, sub_zero, sum_inner]
    simp_rw [real_inner_smul_left, ← immersionMetric_apply]
    have hinv_sym := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1)
      (immersionMetric_symm X x).inv.eq
    change (immersionMetric X x)⁻¹ 1 0 = (immersionMetric X x)⁻¹ 0 1 at hinv_sym
    have hid : ∀ l : Fin 2,
        (∑ k : Fin 2, (immersionMetric X x)⁻¹ l k * immersionMetric X x k i) =
          if l = i then 1 else 0 := fun l ↦ by
      have hm := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M l i) hginv
      simpa [Matrix.mul_apply, Matrix.one_apply] using hm
    have hmul : ∑ k : Fin 2, (∑ l : Fin 2, (immersionMetric X x)⁻¹ k l *
        inner ℝ v (fderiv ℝ X x (planeBasisVec l))) * immersionMetric X x k i =
        inner ℝ v (fderiv ℝ X x (planeBasisVec i)) := by
      have hswap : ∑ k : Fin 2, (∑ l : Fin 2, (immersionMetric X x)⁻¹ k l *
          inner ℝ v (fderiv ℝ X x (planeBasisVec l))) * immersionMetric X x k i =
          ∑ l : Fin 2, (∑ k : Fin 2, (immersionMetric X x)⁻¹ l k * immersionMetric X x k i) *
            inner ℝ v (fderiv ℝ X x (planeBasisVec l)) := by
        fin_cases i <;> simp only [Fin.sum_univ_two] <;> rw [hinv_sym] <;> ring
      rw [hswap]
      simp only [hid, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hd_n : inner ℝ d (unitNormal X x) = 0 := by
    dsimp only [d, vnorm, vtan]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, unitNormal_inner_self hx, mul_one,
      sub_self, zero_sub, sum_inner]
    simp only [real_inner_smul_left, neg_eq_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [real_inner_comm, unitNormal_inner_partial_eq_zero, mul_zero]
  have hcross_sq : ‖space3Cross d (unitNormal X x)‖ ^ 2 = 0 := by
    have hbac : space3Cross d
        (space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1))) = 0 := by
      have hbac' : ∀ a b c : Space3,
          space3Cross a (space3Cross b c) = inner ℝ a c • b - inner ℝ a b • c := by
        intro a b c; ext j; fin_cases j <;> simp [space3_inner_eq, space3Cross_def] <;> ring
      rw [hbac', hd_u 0, hd_u 1, zero_smul, zero_smul, sub_zero]
    have h0 : space3Cross d (unitNormal X x) = 0 := by
      rw [unitNormal_def, space3Cross_smul_right, hbac, smul_zero]
    rw [h0, norm_zero, zero_pow (by decide)]
  have hnorm_d : ‖d‖ ^ 2 = 0 := by
    have h1 : ‖space3Cross d (unitNormal X x)‖ ^ 2 =
        ‖d‖ ^ 2 * ‖unitNormal X x‖ ^ 2 - (inner ℝ d (unitNormal X x)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      simp only [space3_inner_eq, space3Cross_apply_zero, space3Cross_apply_one,
        space3Cross_apply_two]
      ring
    rw [hcross_sq, unitNormal_norm_eq_one hx, one_pow, mul_one, hd_n, zero_pow (by decide),
      sub_zero] at h1
    exact h1.symm
  have hd0 : d = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_d)
  have hsub : v - vnorm = vtan := sub_eq_zero.mp hd0
  exact eq_add_of_sub_eq hsub

/-! ### Integral first variation of surface area -/

/-- First variation of `surfaceArea` along an additive compactly supported variation `X + t V`:
`δ_V A = -∫ 2H ⟨V, n⟩ dA`. -/
theorem hasDerivAt_surfaceArea_additiveVariation {U S : Set Plane2}
    (hU : IsOpen U) (hS : MeasurableSet S) (hUS : U ⊆ S)
    {X : Plane2 → Space3} (hX : ContDiffOn ℝ 2 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0)
    {V : Plane2 → Space3} (hV : ContDiff ℝ 1 V) (hc : HasCompactSupport V)
    (hsupp : tsupport V ⊆ U) (hInt : IntegrableOn (areaDensity X) S) :
    HasDerivAt (fun t ↦ surfaceArea S (additiveVariation X V t))
      (-∫ x in U, twoMeanCurvature X x * inner ℝ (V x) (unitNormal X x) *
        areaDensity X x) 0 := by
  classical
  let K := tsupport V
  have hK : IsCompact K := hc.isCompact
  have hX_1 : ContDiffOn ℝ 1 X U := hX.of_le (by norm_num)
  have hX_sum : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) X U := by convert hX; norm_num
  obtain ⟨δ, hδ_pos, m₀, hm₀_pos, M₁, _, hm₀_bd, hM₁_bd⟩ :=
    exists_pos_delta_additiveVariation hU hK hsupp hX_1 hx hV
  let G : ℝ → Plane2 → ℝ := fun t x ↦ areaDensity (additiveVariation X V t) x
  let Gt : ℝ → Plane2 → ℝ := fun t x ↦
    inner ℝ (unitNormal (additiveVariation X V t) x)
      (space3Cross (fderiv ℝ V x (planeBasisVec 0))
          (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 1)) +
        space3Cross (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 0))
          (fderiv ℝ V x (planeBasisVec 1)))
  have hG_eq : ∀ x ∉ K, ∀ t : ℝ, G t x = G 0 x := by
    intro x hxK t
    have hV0 : V =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxK
    have hev : additiveVariation X V t =ᶠ[𝓝 x] X := by
      filter_upwards [hV0] with y hy
      simp [additiveVariation_def, hy]
    simp only [G, areaDensity_def, hev.fderiv_eq, additiveVariation_zero]
  have hGt_zero : ∀ x ∈ U, x ∉ K → Gt 0 x = 0 := by
    intro x _ hxK
    have hV0 : V =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxK
    simp [Gt, hV0.fderiv_eq, space3Cross_def, space3Vec_zero]
  have hG_cont : ∀ t ∈ Ioo (-δ) δ, ContinuousOn (G t) U := by
    intro t _
    have hpart_cont : ∀ i : Fin 2, ContinuousOn
        (fun y ↦ fderiv ℝ (additiveVariation X V t) y (planeBasisVec i)) U := by
      intro i x hxU
      have hXat : ContDiffAt ℝ 0 (fderiv ℝ X) x :=
        (hX_1.contDiffAt (hU.mem_nhds hxU)).fderiv_right (by norm_num)
      have hVat : ContDiffAt ℝ 0 (fderiv ℝ V) x := hV.contDiffAt.fderiv_right (by norm_num)
      have hev : (fun y ↦ fderiv ℝ (additiveVariation X V t) y (planeBasisVec i)) =ᶠ[𝓝 x]
          fun y ↦ fderiv ℝ X y (planeBasisVec i) + t • fderiv ℝ V y (planeBasisVec i) := by
        filter_upwards [hU.mem_nhds hxU] with y hyU
        exact partial_additiveVariation_local
          ((hX_1.contDiffAt (hU.mem_nhds hyU)).differentiableAt one_ne_zero)
          (hV.differentiable one_ne_zero y) t i
      refine ContinuousAt.continuousWithinAt (ContinuousAt.congr_of_eventuallyEq ?_ hev)
      exact (hXat.continuousAt.clm_apply continuousAt_const).add
        ((hVat.continuousAt.clm_apply continuousAt_const).const_smul t)
    have hfun : G t = fun y ↦ ‖space3Cross (fderiv ℝ (additiveVariation X V t) y (planeBasisVec 0))
        (fderiv ℝ (additiveVariation X V t) y (planeBasisVec 1))‖ :=
      funext fun y ↦ areaDensity_def _ y
    rw [hfun]
    exact (continuousOn_space3Cross (hpart_cont 0) (hpart_cont 1)).norm
  have hGt0_cont : ContinuousOn (Gt 0) U := by
    have hn : ContinuousOn (unitNormal X) U := (contDiffOn_unitNormal hU hX_sum hx).continuousOn
    have hdX : ∀ i : Fin 2, ContinuousOn (fun y ↦ fderiv ℝ X y (planeBasisVec i)) U := by
      intro i x hxU
      have h1 : ContDiffAt ℝ 0 (fderiv ℝ X) x :=
        (hX_1.contDiffAt (hU.mem_nhds hxU)).fderiv_right (by norm_num)
      exact (h1.continuousAt.clm_apply continuousAt_const).continuousWithinAt
    have hdV : ∀ i : Fin 2, ContinuousOn (fun y ↦ fderiv ℝ V y (planeBasisVec i)) U := fun i ↦
      ((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
    have hc1 := continuousOn_space3Cross (hdV 0) (hdX 1)
    have hc2 := continuousOn_space3Cross (hdX 0) (hdV 1)
    have heq : Gt 0 = fun y ↦ inner ℝ (unitNormal X y)
        (space3Cross (fderiv ℝ V y (planeBasisVec 0)) (fderiv ℝ X y (planeBasisVec 1)) +
          space3Cross (fderiv ℝ X y (planeBasisVec 0)) (fderiv ℝ V y (planeBasisVec 1))) := by
      ext y; simp [Gt, additiveVariation_zero]
    rw [heq]
    exact hn.inner (hc1.add hc2)
  have hderiv : ∀ x ∈ K, ∀ t ∈ Ioo (-δ) δ, HasDerivAt (fun s ↦ G s x) (Gt t x) t := by
    intro x hxK t ht
    have hXat := (hX.contDiffAt (hU.mem_nhds (hsupp hxK))).differentiableAt (by norm_num)
    have hVat := hV.differentiable one_ne_zero x
    have hne : areaDensity (additiveVariation X V t) x ≠ 0 :=
      (hm₀_pos.trans_le (hm₀_bd x hxK t ht)).ne'
    exact hasDerivAt_areaDensity_additiveVariation_at hXat hVat t hne
  have hbound : ∀ x ∈ K, ∀ t ∈ Ioo (-δ) δ,
      ‖Gt t x‖ ≤ 2 * (1 + δ) * M₁ ^ 2 := by
    intro x hxK t ht
    have hne : areaDensity (additiveVariation X V t) x ≠ 0 :=
      (hm₀_pos.trans_le (hm₀_bd x hxK t ht)).ne'
    have hn1 : ‖unitNormal (additiveVariation X V t) x‖ = 1 := unitNormal_norm_eq_one hne
    have hXat := (hX.contDiffAt (hU.mem_nhds (hsupp hxK))).differentiableAt (by norm_num)
    have hVat := hV.differentiable one_ne_zero x
    have hbd_Xt : ∀ i : Fin 2,
        ‖fderiv ℝ (additiveVariation X V t) x (planeBasisVec i)‖ ≤ (1 + δ) * M₁ := fun i ↦ by
      rw [partial_additiveVariation_local hXat hVat t i]
      calc ‖fderiv ℝ X x (planeBasisVec i) + t • fderiv ℝ V x (planeBasisVec i)‖
          ≤ ‖fderiv ℝ X x (planeBasisVec i)‖ + ‖t • fderiv ℝ V x (planeBasisVec i)‖ :=
            norm_add_le _ _
        _ = ‖fderiv ℝ X x (planeBasisVec i)‖ + |t| * ‖fderiv ℝ V x (planeBasisVec i)‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ M₁ + δ * M₁ := by
            have := (hM₁_bd x hxK i).1
            have := (hM₁_bd x hxK i).2
            have htabs : |t| ≤ δ := (abs_lt.mpr ht).le
            gcongr
        _ = (1 + δ) * M₁ := by ring
    have hc1 : ‖space3Cross (fderiv ℝ V x (planeBasisVec 0))
          (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 1))‖ ≤ M₁ * ((1 + δ) * M₁) := by
      have hle := space3Cross_norm_le (fderiv ℝ V x (planeBasisVec 0))
        (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 1))
      have h0v := (hM₁_bd x hxK 0).2
      have h1x := hbd_Xt 1
      calc _ ≤ ‖fderiv ℝ V x (planeBasisVec 0)‖ *
              ‖fderiv ℝ (additiveVariation X V t) x (planeBasisVec 1)‖ := hle
        _ ≤ M₁ * ((1 + δ) * M₁) := by gcongr
    have hc2 : ‖space3Cross (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 0))
          (fderiv ℝ V x (planeBasisVec 1))‖ ≤ ((1 + δ) * M₁) * M₁ := by
      have hle := space3Cross_norm_le (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 0))
        (fderiv ℝ V x (planeBasisVec 1))
      have h0x := hbd_Xt 0
      have h1v := (hM₁_bd x hxK 1).2
      calc _ ≤ ‖fderiv ℝ (additiveVariation X V t) x (planeBasisVec 0)‖ *
              ‖fderiv ℝ V x (planeBasisVec 1)‖ := hle
        _ ≤ ((1 + δ) * M₁) * M₁ := by gcongr
    have hsum_le : ‖space3Cross (fderiv ℝ V x (planeBasisVec 0))
          (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 1)) +
        space3Cross (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 0))
          (fderiv ℝ V x (planeBasisVec 1))‖ ≤ 2 * (1 + δ) * M₁ ^ 2 := by
      calc _ ≤ ‖space3Cross (fderiv ℝ V x (planeBasisVec 0))
                (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 1))‖ +
              ‖space3Cross (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 0))
                (fderiv ℝ V x (planeBasisVec 1))‖ := norm_add_le _ _
        _ ≤ M₁ * ((1 + δ) * M₁) + ((1 + δ) * M₁) * M₁ := add_le_add hc1 hc2
        _ = 2 * (1 + δ) * M₁ ^ 2 := by ring
    calc ‖Gt t x‖ = |inner ℝ (unitNormal (additiveVariation X V t) x) _| := Real.norm_eq_abs _
      _ ≤ ‖unitNormal (additiveVariation X V t) x‖ * _ := abs_real_inner_le_norm _ _
      _ = 1 * _ := by rw [hn1]
      _ ≤ 2 * (1 + δ) * M₁ ^ 2 := by linarith [hsum_le]
  have hparam := hasDerivAt_setIntegral_compactSupport hU hS hUS hK hsupp hδ_pos
    (by simpa [G, additiveVariation_zero] using hInt) hG_eq hGt_zero hG_cont hGt0_cont hderiv
    hbound
  have hsurf : (fun t ↦ surfaceArea S (additiveVariation X V t)) = fun t ↦ ∫ x in S, G t x :=
    funext fun t ↦ surfaceArea_def S (additiveVariation X V t)
  rw [hsurf]
  let η : Plane2 → ℝ := fun y ↦ inner ℝ (V y) (unitNormal X y)
  let w : Fin 2 → Plane2 → ℝ := fun k y ↦
    ∑ l : Fin 2, (immersionMetric X y)⁻¹ k l * inner ℝ (V y) (fderiv ℝ X y (planeBasisVec l))
  let flux : Fin 2 → Plane2 → ℝ := fun k y ↦
    if y ∈ U then areaDensity X y * w k y else 0
  have hflux_zero : ∀ k : Fin 2, ∀ y ∉ K, flux k y = 0 := fun k y hyK ↦ by
    by_cases hyU : y ∈ U
    · have hV0 : V =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyK
      dsimp only [flux, w]
      split_ifs
      simp [hV0.eq_of_nhds]
    · dsimp only [flux]; split_ifs; rfl
  have hflux_supp : ∀ k : Fin 2, HasCompactSupport (flux k) := fun k ↦
    HasCompactSupport.of_support_subset_isCompact hK fun y hy ↦ by
      by_contra hnot; exact hy (hflux_zero k y hnot)
  have hflux_cd : ∀ k : Fin 2, ContDiff ℝ 1 (flux k) := by
    intro k
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyU : y ∈ U
    · have hev : flux k =ᶠ[𝓝 y] fun z ↦ areaDensity X z * w k z := by
        filter_upwards [hU.mem_nhds hyU] with z hz
        dsimp only [flux]; split_ifs; rfl
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hρ := (contDiffOn_areaDensity hU hX_sum hx).contDiffAt (hU.mem_nhds hyU)
      have hginv := fun l ↦ (contDiffOn_inv_immersionMetric hU hX hx k l).contDiffAt
        (hU.mem_nhds hyU)
      have hdX : ContDiffAt ℝ 1 (fderiv ℝ X) y :=
        (hX.contDiffAt (hU.mem_nhds hyU)).fderiv_right (by norm_num)
      have hV1 : ContDiffAt ℝ 1 V y := hV.contDiffAt
      exact hρ.mul (ContDiffAt.sum fun l _ ↦
        (hginv l).mul (hV1.inner ℝ (hdX.clm_apply contDiffAt_const)))
    · have hy_not : y ∉ K := fun hm ↦ hyU (hsupp hm)
      have hev : flux k =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport V).isOpen_compl.mem_nhds hy_not] with z hz
        exact hflux_zero k z hz
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  have hdiv0 := integral_div_plane2_eq_zero (hflux_cd 0) (hflux_cd 1) (hflux_supp 0) (hflux_supp 1)
  have hcomp_out : ∀ y ∉ U, fderiv ℝ (flux 0) y (planeBasisVec 0) +
      fderiv ℝ (flux 1) y (planeBasisVec 1) = 0 := by
    intro y hy
    have hy_not : y ∉ K := fun hm ↦ hy (hsupp hm)
    have h0 : flux 0 =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport V).isOpen_compl.mem_nhds hy_not] with z hz
      exact hflux_zero 0 z hz
    have h1 : flux 1 =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport V).isOpen_compl.mem_nhds hy_not] with z hz
      exact hflux_zero 1 z hz
    simp [h0.fderiv_eq, h1.fderiv_eq]
  have hdiv_U :
      ∫ y in U, (fderiv ℝ (flux 0) y (planeBasisVec 0) +
        fderiv ℝ (flux 1) y (planeBasisVec 1)) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcomp_out, hdiv0]
  have hid_U : EqOn (fun x ↦ Gt 0 x)
      (fun x ↦ (-twoMeanCurvature X x * η x * areaDensity X x) +
        (fderiv ℝ (flux 0) x (planeBasisVec 0) + fderiv ℝ (flux 1) x (planeBasisVec 1))) U := by
    intro x hxU
    dsimp only [Gt]
    rw [additiveVariation_zero]
    let Vtan : Plane2 → Space3 := fun y ↦ ∑ k : Fin 2, w k y • fderiv ℝ X y (planeBasisVec k)
    let Vnorm : Plane2 → Space3 := fun y ↦ η y • unitNormal X y
    have hV_split : ∀ y ∈ U, V y = Vtan y + Vnorm y := fun y hyU ↦
      space3_tangent_normal_decomp (hx y hyU) (V y)
    have hXat := hX.contDiffAt (hU.mem_nhds hxU)
    have hXdiff := hXat.differentiableAt (by norm_num)
    have hn_cd : ContDiffAt ℝ 1 (unitNormal X) x :=
      (contDiffOn_unitNormal hU hX_sum hx).contDiffAt (hU.mem_nhds hxU)
    have hη_cd : ContDiffAt ℝ 1 η x := hV.contDiffAt.inner ℝ hn_cd
    have hη_diff := hη_cd.differentiableAt one_ne_zero
    have hw_cd : ∀ k : Fin 2, ContDiffAt ℝ 1 (w k) x := fun k ↦
      ContDiffAt.sum fun l _ ↦
        ((contDiffOn_inv_immersionMetric hU hX hx k l).contDiffAt (hU.mem_nhds hxU)).mul
          (hV.contDiffAt.inner ℝ
            ((hXat.fderiv_right (by norm_num)).clm_apply contDiffAt_const))
    have hw_diff : ∀ k : Fin 2, DifferentiableAt ℝ (w k) x := fun k ↦
      (hw_cd k).differentiableAt one_ne_zero
    have hVtan_diff : DifferentiableAt ℝ Vtan x := by
      have h01 : Vtan = (fun y ↦ w 0 y • fderiv ℝ X y (planeBasisVec 0)) +
          fun y ↦ w 1 y • fderiv ℝ X y (planeBasisVec 1) := by
        ext y i; simp [Vtan, Fin.sum_univ_two]
      rw [h01]
      have hdX : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec i)) x :=
        fun i ↦ ((hXat.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
          (differentiableAt_const _)
      exact ((hw_diff 0).smul (hdX 0)).add ((hw_diff 1).smul (hdX 1))
    have hVnorm_diff : DifferentiableAt ℝ Vnorm x :=
      hη_diff.smul (hn_cd.differentiableAt one_ne_zero)
    have hdV_split : ∀ i : Fin 2,
        fderiv ℝ V x (planeBasisVec i) =
          fderiv ℝ Vtan x (planeBasisVec i) + fderiv ℝ Vnorm x (planeBasisVec i) := by
      intro i
      have hev : V =ᶠ[𝓝 x] Vtan + Vnorm := by
        filter_upwards [hU.mem_nhds hxU] with y hy
        exact hV_split y hy
      have hfd := (hVtan_diff.hasFDerivAt.add hVnorm_diff.hasFDerivAt).fderiv
      rw [hev.fderiv_eq, hfd]
      rfl
    have hnorm_val :
        inner ℝ (unitNormal X x)
          (space3Cross (fderiv ℝ Vnorm x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1)) +
            space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ Vnorm x (planeBasisVec 1))) =
          -twoMeanCurvature X x * η x * areaDensity X x := by
      have h1 := hasDerivAt_areaDensity_additiveVariation_at hXdiff hVnorm_diff 0
        (by simpa [additiveVariation_zero] using hx x hxU)
      have h2 := hasDerivAt_areaDensity_normalVariation hXat hη_diff (hx x hxU)
      have heq : (fun t ↦ areaDensity (additiveVariation X Vnorm t) x) =
          fun t ↦ areaDensity (normalVariation X η t) x := by
        ext t; congr 1; ext y; rw [normalVariation_def, additiveVariation_def]
      rw [heq] at h1
      simpa [additiveVariation_zero] using h1.unique h2
    have htan_val :
        inner ℝ (unitNormal X x)
          (space3Cross (fderiv ℝ Vtan x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1)) +
            space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ Vtan x (planeBasisVec 1))) =
          fderiv ℝ (flux 0) x (planeBasisVec 0) + fderiv ℝ (flux 1) x (planeBasisVec 1) := by
      have hdX : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec i)) x :=
        fun i ↦ ((hXat.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
          (differentiableAt_const _)
      have hVtan_fderiv : ∀ i : Fin 2, fderiv ℝ Vtan x (planeBasisVec i) =
          (fderiv ℝ (w 0) x (planeBasisVec i) • fderiv ℝ X x (planeBasisVec 0) +
            w 0 x • fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec 0)) x (planeBasisVec i)) +
          (fderiv ℝ (w 1) x (planeBasisVec i) • fderiv ℝ X x (planeBasisVec 1) +
            w 1 x • fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec 1)) x (planeBasisVec i)) := by
        intro i
        have h01 : Vtan = (w 0 • fun y ↦ fderiv ℝ X y (planeBasisVec 0)) +
            (w 1 • fun y ↦ fderiv ℝ X y (planeBasisVec 1)) := by
          ext y c; simp [Vtan, Fin.sum_univ_two]
        have hfd := (((hw_diff 0).hasFDerivAt.smul (hdX 0).hasFDerivAt).add
          ((hw_diff 1).hasFDerivAt.smul (hdX 1).hasFDerivAt)).fderiv
        rw [h01, hfd]
        simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply]
        module
      let D : Plane2 → Space3 := fun y ↦
        space3Cross (fderiv ℝ X y (planeBasisVec 0)) (fderiv ℝ X y (planeBasisVec 1))
      have hρ_inner : inner ℝ (unitNormal X x) (D x) = areaDensity X x := by
        have hD : D x = areaDensity X x • unitNormal X x := by
          rw [unitNormal_def, smul_inv_smul₀ (hx x hxU)]
        rw [hD, real_inner_smul_right, unitNormal_inner_self (hx x hxU), mul_one]
      have hn_diff : DifferentiableAt ℝ (unitNormal X) x := hn_cd.differentiableAt one_ne_zero
      have hρ_cd := (contDiffOn_areaDensity hU hX_sum hx).contDiffAt (hU.mem_nhds hxU)
      have hρ_diff : DifferentiableAt ℝ (areaDensity X) x := hρ_cd.differentiableAt one_ne_zero
      have hD_diff : DifferentiableAt ℝ D x := by
        have hX1 : ContDiffAt ℝ 1 (fderiv ℝ X) x := hXat.fderiv_right (by norm_num)
        exact (contDiffAt_space3Cross (hX1.clm_apply contDiffAt_const)
          (hX1.clm_apply contDiffAt_const)).differentiableAt one_ne_zero
      have hn_orth : ∀ i : Fin 2,
          inner ℝ (unitNormal X x) (fderiv ℝ (unitNormal X) x (planeBasisVec i)) = 0 := by
        intro i
        have hline : HasDerivAt (fun s : ℝ ↦ x + s • planeBasisVec i) (planeBasisVec i) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (planeBasisVec i)).const_add x
        have hconst : (fun s : ℝ ↦ inner ℝ (unitNormal X (x + s • planeBasisVec i))
            (unitNormal X (x + s • planeBasisVec i))) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
          have htend : Tendsto (fun s : ℝ ↦ x + s • planeBasisVec i) (𝓝 0) (𝓝 x) :=
            hline.continuousAt.tendsto.mono_right (by simp)
          filter_upwards [htend.eventually (hU.mem_nhds hxU)] with s hs
          exact unitNormal_inner_self (hx _ hs)
        have hn_l := hasDerivAt_line hn_diff (planeBasisVec i)
        have heq0 := (hn_l.inner ℝ hn_l).unique
          ((hasDerivAt_const (0 : ℝ) 1).congr_of_eventuallyEq hconst)
        simp only [zero_smul, add_zero] at heq0
        have hcomm := real_inner_comm (fderiv ℝ (unitNormal X) x (planeBasisVec i)) (unitNormal X x)
        linarith
      have hD_fderiv : ∀ i : Fin 2, fderiv ℝ D x (planeBasisVec i) =
          space3Cross (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec 0)) x (planeBasisVec i))
            (fderiv ℝ X x (planeBasisVec 1)) +
          space3Cross (fderiv ℝ X x (planeBasisVec 0))
            (fderiv ℝ (fun y ↦ fderiv ℝ X y (planeBasisVec 1)) x (planeBasisVec i)) := by
        intro i
        have hc_l := hasDerivAt_space3Cross_line (hasDerivAt_line (hdX 0) (planeBasisVec i))
          (hasDerivAt_line (hdX 1) (planeBasisVec i))
        simp only [zero_smul, add_zero] at hc_l
        exact (hasDerivAt_line hD_diff (planeBasisVec i)).unique hc_l
      have hD_smul : ∀ i : Fin 2,
          inner ℝ (unitNormal X x) (fderiv ℝ D x (planeBasisVec i)) =
            fderiv ℝ (areaDensity X) x (planeBasisVec i) := by
        intro i
        have hev_D : D =ᶠ[𝓝 x] areaDensity X • unitNormal X := by
          filter_upwards [hU.mem_nhds hxU] with y hy
          dsimp only [D]
          change space3Cross (fderiv ℝ X y (planeBasisVec 0)) (fderiv ℝ X y (planeBasisVec 1)) =
            areaDensity X y • unitNormal X y
          rw [unitNormal_def, smul_inv_smul₀ (hx y hy)]
        have hfd := (hρ_diff.hasFDerivAt.smul hn_diff.hasFDerivAt).fderiv
        rw [hev_D.fderiv_eq, hfd]
        simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
          inner_add_right, real_inner_smul_right, unitNormal_inner_self (hx x hxU), hn_orth i]
        ring
      have hflux_fderiv : ∀ k : Fin 2,
          fderiv ℝ (flux k) x (planeBasisVec k) =
            fderiv ℝ (areaDensity X) x (planeBasisVec k) * w k x +
              areaDensity X x * fderiv ℝ (w k) x (planeBasisVec k) := by
        intro k
        have hev : flux k =ᶠ[𝓝 x] areaDensity X * w k := by
          filter_upwards [hU.mem_nhds hxU] with y hy
          dsimp only [flux]; split_ifs; rfl
        have hfd := (hρ_diff.hasFDerivAt.mul (hw_diff k).hasFDerivAt).fderiv
        rw [hev.fderiv_eq, hfd]
        simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have hsymX := fderiv_apply_symm_local hXat (planeBasisVec 0) (planeBasisVec 1)
      have h0d : inner ℝ (unitNormal X x) (space3Cross (fderiv ℝ X x (planeBasisVec 0))
          (fderiv ℝ X x (planeBasisVec 0))) = 0 := by
        rw [space3Cross_self, inner_zero_right]
      have h1d : inner ℝ (unitNormal X x) (space3Cross (fderiv ℝ X x (planeBasisVec 1))
          (fderiv ℝ X x (planeBasisVec 1))) = 0 := by
        rw [space3Cross_self, inner_zero_right]
      have hdD0 := hD_fderiv 0
      have hdD1 := hD_fderiv 1
      have hiD0 := hD_smul 0
      have hiD1 := hD_smul 1
      rw [hdD0, hsymX] at hiD0
      rw [hdD1] at hiD1
      rw [hVtan_fderiv 0, hVtan_fderiv 1, hflux_fderiv 0, hflux_fderiv 1, hsymX]
      simp only [space3Cross_add_left, space3Cross_add_right, space3Cross_smul_left,
        space3Cross_smul_right, inner_add_right, real_inner_smul_right]
      rw [h0d, h1d]
      have hD0_val : inner ℝ (unitNormal X x) (space3Cross (fderiv ℝ X x (planeBasisVec 0))
          (fderiv ℝ X x (planeBasisVec 1))) = areaDensity X x := hρ_inner
      rw [hD0_val]
      simp only [inner_add_right] at hiD0 hiD1
      rw [← hiD0, ← hiD1]
      ring
    rw [hdV_split 0, hdV_split 1, space3Cross_add_left, space3Cross_add_right]
    have hrearr :
        inner ℝ (unitNormal X x)
          ((space3Cross (fderiv ℝ Vtan x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1)) +
              space3Cross (fderiv ℝ Vnorm x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1))) +
            (space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ Vtan x (planeBasisVec 1)) +
              space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ Vnorm x (planeBasisVec 1)))) =
        inner ℝ (unitNormal X x)
            (space3Cross (fderiv ℝ Vtan x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1)) +
              space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ Vtan x (planeBasisVec 1))) +
          inner ℝ (unitNormal X x)
            (space3Cross (fderiv ℝ Vnorm x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1)) +
              space3Cross (fderiv ℝ X x (planeBasisVec 0))
                (fderiv ℝ Vnorm x (planeBasisVec 1))) := by
      simp only [inner_add_right]; ring
    rw [hrearr, htan_val, hnorm_val]
    ring
  have hmain_int : IntegrableOn
      (fun x ↦ -twoMeanCurvature X x * η x * areaDensity X x) U := by
    have hη_cont : ContinuousOn η U :=
      hV.continuous.continuousOn.inner (contDiffOn_unitNormal hU hX_sum hx).continuousOn
    have hcont : ContinuousOn (fun x ↦ -twoMeanCurvature X x * η x * areaDensity X x) U :=
      (((continuousOn_twoMeanCurvature hU hX hx).neg).mul hη_cont).mul
        (contDiffOn_areaDensity hU hX_sum hx).continuousOn
    have hK_int : IntegrableOn (fun x ↦ -twoMeanCurvature X x * η x * areaDensity X x) K :=
      (hcont.mono hsupp).integrableOn_compact hK
    have hUK_int : IntegrableOn
        (fun x ↦ -twoMeanCurvature X x * η x * areaDensity X x) (U \ K) := by
      refine integrableOn_zero.congr_fun ?_ (hU.sdiff hK.isClosed).measurableSet
      intro x hxUK
      have hV0 := notMem_tsupport_iff_eventuallyEq.mp hxUK.2
      exact Eq.symm (by simp [η, hV0.eq_of_nhds])
    rw [← union_sdiff_cancel hsupp]
    exact hK_int.union hUK_int
  have hdiv_int : IntegrableOn (fun x ↦ fderiv ℝ (flux 0) x (planeBasisVec 0) +
      fderiv ℝ (flux 1) x (planeBasisVec 1)) U := by
    have hcdiv : Continuous (fun y ↦ fderiv ℝ (flux 0) y (planeBasisVec 0) +
        fderiv ℝ (flux 1) y (planeBasisVec 1)) :=
      (((hflux_cd 0).continuous_fderiv one_ne_zero).clm_apply continuous_const).add
        (((hflux_cd 1).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hsupp_div : HasCompactSupport (fun y ↦ fderiv ℝ (flux 0) y (planeBasisVec 0) +
        fderiv ℝ (flux 1) y (planeBasisVec 1)) :=
      (((hflux_supp 0).fderiv ℝ).comp_left
          (g := fun L : Plane2 →L[ℝ] ℝ ↦ L (planeBasisVec 0)) rfl).add
        (((hflux_supp 1).fderiv ℝ).comp_left
          (g := fun L : Plane2 →L[ℝ] ℝ ↦ L (planeBasisVec 1)) rfl)
    exact (hcdiv.integrable_of_hasCompactSupport hsupp_div).integrableOn
  have heq_int : ∫ x in U, Gt 0 x =
      -∫ x in U, twoMeanCurvature X x * inner ℝ (V x) (unitNormal X x) * areaDensity X x := by
    rw [setIntegral_congr_fun hU.measurableSet fun x hxU ↦ hid_U hxU,
      integral_add hmain_int hdiv_int, hdiv_U, add_zero, ← integral_neg]
    refine setIntegral_congr_fun hU.measurableSet fun x _ ↦ ?_
    dsimp only [η]
    ring
  rw [heq_int] at hparam
  exact hparam

/-- First variation of `surfaceArea` along a normal variation `X + t η n` (`\eqref{eq:Hvar}`
integrated, line 146): `δ_η A = -∫ 2H η dA`. -/
theorem hasDerivAt_surfaceArea_normalVariation {U S : Set Plane2}
    (hU : IsOpen U) (hS : MeasurableSet S) (hUS : U ⊆ S)
    {X : Plane2 → Space3} (hX : ContDiffOn ℝ 2 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0)
    {η : Plane2 → ℝ} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hsupp : tsupport η ⊆ U) (hInt : IntegrableOn (areaDensity X) S) :
    HasDerivAt (fun t ↦ surfaceArea S (normalVariation X η t))
      (-∫ x in U, twoMeanCurvature X x * η x * areaDensity X x) 0 := by
  have hX_sum : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) X U := by convert hX; norm_num
  have hV_cd : ContDiff ℝ 1 (fun y ↦ η y • unitNormal X y) :=
    contDiff_normalVec hU hX_sum hx hη hsupp
  have hV_supp : HasCompactSupport (fun y ↦ η y • unitNormal X y) :=
    hasCompactSupport_normalVec hc
  have hV_tsupp : tsupport (fun y ↦ η y • unitNormal X y) ⊆ U :=
    (tsupport_normalVec_subset X η).trans hsupp
  have hadd := hasDerivAt_surfaceArea_additiveVariation hU hS hUS hX hx hV_cd hV_supp hV_tsupp hInt
  have hnorm_eq : (fun t ↦ surfaceArea S (normalVariation X η t)) =
      fun t ↦ surfaceArea S (additiveVariation X (fun y ↦ η y • unitNormal X y) t) := by
    ext t; congr 1; ext y; rw [normalVariation_def, additiveVariation_def]
  rw [hnorm_eq]
  refine hadd.congr_deriv ?_
  congr 1
  refine setIntegral_congr_fun hU.measurableSet fun x hxU ↦ ?_
  rw [real_inner_smul_left, unitNormal_inner_self (hx x hxU), mul_one]

/-! ### Integral first variation of oriented volume -/

/-- First variation of `orientedVolume` along an additive compactly supported variation `X + t V`:
`δ_V Vol = ∫ ⟨V, n⟩ dA`. -/
theorem hasDerivAt_orientedVolume_additiveVariation {U S : Set Plane2}
    (hU : IsOpen U) (hS : MeasurableSet S) (hUS : U ⊆ S)
    {X : Plane2 → Space3} (hX : ContDiffOn ℝ 2 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0)
    {V : Plane2 → Space3} (hV : ContDiff ℝ 1 V) (hc : HasCompactSupport V)
    (hsupp : tsupport V ⊆ U)
    (hInt : IntegrableOn (fun x ↦
      inner ℝ (X x) (space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1))))
      S) :
    HasDerivAt (fun t ↦ orientedVolume S (additiveVariation X V t))
      (∫ x in U, inner ℝ (V x) (unitNormal X x) * areaDensity X x) 0 := by
  classical
  let K := tsupport V
  have hK : IsCompact K := hc.isCompact
  have hX_1 : ContDiffOn ℝ 1 X U := hX.of_le (by norm_num)
  have hX_sum : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) X U := by convert hX; norm_num
  let c0 : Plane2 → Space3 := fun x ↦
    space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1))
  let c1 : Plane2 → Space3 := fun x ↦
    space3Cross (fderiv ℝ V x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1)) +
      space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ V x (planeBasisVec 1))
  let c2 : Plane2 → Space3 := fun x ↦
    space3Cross (fderiv ℝ V x (planeBasisVec 0)) (fderiv ℝ V x (planeBasisVec 1))
  let g0 : Plane2 → ℝ := fun x ↦ inner ℝ (X x) (c0 x)
  let g1 : Plane2 → ℝ := fun x ↦ inner ℝ (V x) (c0 x) + inner ℝ (X x) (c1 x)
  let g2 : Plane2 → ℝ := fun x ↦ inner ℝ (V x) (c1 x) + inner ℝ (X x) (c2 x)
  let g3 : Plane2 → ℝ := fun x ↦ inner ℝ (V x) (c2 x)
  have hpoly : ∀ (t : ℝ) (x : Plane2),
      inner ℝ (additiveVariation X V t x)
          (space3Cross (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 0))
            (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 1))) =
        g0 x + t * g1 x + t ^ 2 * g2 x + t ^ 3 * g3 x := by
    intro t x
    by_cases hxU : x ∈ U
    · have hXd : DifferentiableAt ℝ X x :=
        (hX_1.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
      have hVd : DifferentiableAt ℝ V x := hV.differentiable one_ne_zero x
      have hcr : space3Cross (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 0))
          (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 1)) =
          c0 x + t • c1 x + t ^ 2 • c2 x := by
        rw [partial_additiveVariation_local hXd hVd t 0,
          partial_additiveVariation_local hXd hVd t 1,
          space3Cross_add_left, space3Cross_add_right, space3Cross_add_right,
          space3Cross_smul_left, space3Cross_smul_right, space3Cross_smul_left,
          space3Cross_smul_right, smul_smul, pow_two]
        dsimp only [c0, c1, c2]
        rw [smul_add]
        module
      rw [additiveVariation_def, hcr, inner_add_left, inner_add_right, inner_add_right,
        inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right]
      dsimp only [g0, g1, g2, g3]
      ring
    · have hxK : x ∉ K := fun hm ↦ hxU (hsupp hm)
      have hV0 : V =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxK
      have hev : additiveVariation X V t =ᶠ[𝓝 x] X := by
        filter_upwards [hV0] with y hy
        simp [additiveVariation_def, hy]
      have hVpt : V x = 0 := hV0.eq_of_nhds
      have hfdV : fderiv ℝ V x = 0 := by simp [hV0.fderiv_eq]
      simp [g0, g1, g2, g3, c0, c1, c2, hVpt, hfdV, hev.fderiv_eq, additiveVariation_def,
        space3Cross_def, space3Vec_zero]
  have hdX : ∀ i : Fin 2, ContinuousOn (fun y ↦ fderiv ℝ X y (planeBasisVec i)) U := by
    intro i x hxU
    have h1 : ContDiffAt ℝ 0 (fderiv ℝ X) x :=
      (hX_1.contDiffAt (hU.mem_nhds hxU)).fderiv_right (by norm_num)
    exact (h1.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hdV : ∀ i : Fin 2, ContinuousOn (fun y ↦ fderiv ℝ V y (planeBasisVec i)) U := fun i ↦
    ((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  have hc0_cont : ContinuousOn c0 U := continuousOn_space3Cross (hdX 0) (hdX 1)
  have hc1_cont : ContinuousOn c1 U :=
    (continuousOn_space3Cross (hdV 0) (hdX 1)).add (continuousOn_space3Cross (hdX 0) (hdV 1))
  have hc2_cont : ContinuousOn c2 U := continuousOn_space3Cross (hdV 0) (hdV 1)
  have hvanish : ∀ (φ : Plane2 → ℝ), ContinuousOn φ U → (∀ x ∉ K, φ x = 0) →
      IntegrableOn φ S ∧ ∫ x in S, φ x = ∫ x in U, φ x := by
    intro φ hφ hφ0
    have hK_int : IntegrableOn φ K := (hφ.mono hsupp).integrableOn_compact hK
    have hSK_int : IntegrableOn φ (S \ K) := by
      refine integrableOn_zero.congr_fun ?_ (hS.diff hK.isClosed.measurableSet)
      intro x hx
      exact (hφ0 x hx.2).symm
    have hUK_int : IntegrableOn φ (U \ K) := by
      refine integrableOn_zero.congr_fun ?_ (hU.sdiff hK.isClosed).measurableSet
      intro x hx
      exact (hφ0 x hx.2).symm
    refine ⟨?_, ?_⟩
    · rw [← union_sdiff_cancel (hsupp.trans hUS)]
      exact hK_int.union hSK_int
    · have hSK0 : ∫ x in S \ K, φ x = 0 := by
        rw [setIntegral_congr_fun (hS.diff hK.isClosed.measurableSet) (g := fun _ ↦ 0)
          fun x hx ↦ hφ0 x hx.2, integral_zero]
      have hUK0 : ∫ x in U \ K, φ x = 0 := by
        rw [setIntegral_congr_fun (hU.sdiff hK.isClosed).measurableSet (g := fun _ ↦ 0)
          fun x hx ↦ hφ0 x hx.2, integral_zero]
      rw [← union_sdiff_cancel (hsupp.trans hUS), setIntegral_union disjoint_sdiff_self_right
        (hS.diff hK.isClosed.measurableSet) hK_int hSK_int, hSK0, add_zero]
      rw [← union_sdiff_cancel hsupp, setIntegral_union disjoint_sdiff_self_right
        (hU.sdiff hK.isClosed).measurableSet hK_int hUK_int, hUK0, add_zero]
  have hzero_k : ∀ x ∉ K, g1 x = 0 ∧ g2 x = 0 ∧ g3 x = 0 := fun x hxK ↦ by
    have hV0 : V =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxK
    have hVpt : V x = 0 := hV0.eq_of_nhds
    have hfdV : fderiv ℝ V x = 0 := by simp [hV0.fderiv_eq]
    simp [g1, g2, g3, c1, c2, hVpt, hfdV, space3Cross_def, space3Vec_zero]
  have hg1_cont : ContinuousOn g1 U :=
    (hV.continuous.continuousOn.inner hc0_cont).add (hX_1.continuousOn.inner hc1_cont)
  have hg2_cont : ContinuousOn g2 U :=
    (hV.continuous.continuousOn.inner hc1_cont).add (hX_1.continuousOn.inner hc2_cont)
  have hg3_cont : ContinuousOn g3 U := hV.continuous.continuousOn.inner hc2_cont
  obtain ⟨hg1_int, hg1_eq⟩ := hvanish g1 hg1_cont fun x hxK ↦ (hzero_k x hxK).1
  obtain ⟨hg2_int, _⟩ := hvanish g2 hg2_cont fun x hxK ↦ (hzero_k x hxK).2.1
  obtain ⟨hg3_int, _⟩ := hvanish g3 hg3_cont fun x hxK ↦ (hzero_k x hxK).2.2
  have hg0_int : IntegrableOn g0 S := hInt
  have hpoly_int : ∀ t : ℝ,
      orientedVolume S (additiveVariation X V t) =
        (1 / 3 : ℝ) * ((∫ x in S, g0 x) + t * (∫ x in U, g1 x) +
          t ^ 2 * (∫ x in S, g2 x) + t ^ 3 * (∫ x in S, g3 x)) := by
    intro t
    rw [orientedVolume_def]
    congr 1
    have hfun : (fun x ↦ inner ℝ (additiveVariation X V t x)
        (space3Cross (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 0))
          (fderiv ℝ (additiveVariation X V t) x (planeBasisVec 1)))) =
        fun x ↦ g0 x + t * g1 x + t ^ 2 * g2 x + t ^ 3 * g3 x :=
      funext (hpoly t)
    rw [hfun]
    have i1 : Integrable (fun x ↦ t * g1 x) (volume.restrict S) := hg1_int.const_mul t
    have i2 : Integrable (fun x ↦ t ^ 2 * g2 x) (volume.restrict S) := hg2_int.const_mul (t ^ 2)
    have i3 : Integrable (fun x ↦ t ^ 3 * g3 x) (volume.restrict S) := hg3_int.const_mul (t ^ 3)
    have i01 : Integrable (fun x ↦ g0 x + t * g1 x) (volume.restrict S) := hg0_int.add i1
    have i012 : Integrable (fun x ↦ g0 x + t * g1 x + t ^ 2 * g2 x) (volume.restrict S) :=
      i01.add i2
    rw [integral_add i012 i3, integral_add i01 i2, integral_add hg0_int i1,
      integral_const_mul, integral_const_mul, integral_const_mul, hg1_eq]
  let flux₀ : Plane2 → ℝ := fun y ↦
    if y ∈ U then inner ℝ (X y) (space3Cross (V y) (fderiv ℝ X y (planeBasisVec 1))) else 0
  let flux₁ : Plane2 → ℝ := fun y ↦
    if y ∈ U then inner ℝ (X y) (space3Cross (fderiv ℝ X y (planeBasisVec 0)) (V y)) else 0
  have hflux₀_zero : ∀ y ∉ K, flux₀ y = 0 := fun y hyK ↦ by
    dsimp only [flux₀]; split_ifs
    · have hV0 := notMem_tsupport_iff_eventuallyEq.mp hyK
      simp [hV0.eq_of_nhds, space3Cross_def, space3Vec_zero]
    · rfl
  have hflux₁_zero : ∀ y ∉ K, flux₁ y = 0 := fun y hyK ↦ by
    dsimp only [flux₁]; split_ifs
    · have hV0 := notMem_tsupport_iff_eventuallyEq.mp hyK
      simp [hV0.eq_of_nhds, space3Cross_def, space3Vec_zero]
    · rfl
  have hflux₀_supp : HasCompactSupport flux₀ :=
    HasCompactSupport.of_support_subset_isCompact hK fun y hy ↦ by
      by_contra hnot; exact hy (hflux₀_zero y hnot)
  have hflux₁_supp : HasCompactSupport flux₁ :=
    HasCompactSupport.of_support_subset_isCompact hK fun y hy ↦ by
      by_contra hnot; exact hy (hflux₁_zero y hnot)
  have hflux₀_cd : ContDiff ℝ 1 flux₀ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyU : y ∈ U
    · have hev : flux₀ =ᶠ[𝓝 y] fun z ↦
          inner ℝ (X z) (space3Cross (V z) (fderiv ℝ X z (planeBasisVec 1))) := by
        filter_upwards [hU.mem_nhds hyU] with z hz; dsimp only [flux₀]; split_ifs; rfl
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hX2 : ContDiffAt ℝ 2 X y := hX.contDiffAt (hU.mem_nhds hyU)
      have hX1 : ContDiffAt ℝ 1 (fderiv ℝ X) y := hX2.fderiv_right (by norm_num)
      have hc := contDiffAt_space3Cross hV.contDiffAt
        (hX1.clm_apply (contDiffAt_const (c := planeBasisVec 1)))
      exact (hX2.of_le (by norm_num)).inner ℝ hc
    · have hy_not : y ∉ K := fun hm ↦ hyU (hsupp hm)
      have hev : flux₀ =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport V).isOpen_compl.mem_nhds hy_not] with z hz
        exact hflux₀_zero z hz
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  have hflux₁_cd : ContDiff ℝ 1 flux₁ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyU : y ∈ U
    · have hev : flux₁ =ᶠ[𝓝 y] fun z ↦
          inner ℝ (X z) (space3Cross (fderiv ℝ X z (planeBasisVec 0)) (V z)) := by
        filter_upwards [hU.mem_nhds hyU] with z hz; dsimp only [flux₁]; split_ifs; rfl
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hX2 : ContDiffAt ℝ 2 X y := hX.contDiffAt (hU.mem_nhds hyU)
      have hX1 : ContDiffAt ℝ 1 (fderiv ℝ X) y := hX2.fderiv_right (by norm_num)
      have hc := contDiffAt_space3Cross
        (hX1.clm_apply (contDiffAt_const (c := planeBasisVec 0))) hV.contDiffAt
      exact (hX2.of_le (by norm_num)).inner ℝ hc
    · have hy_not : y ∉ K := fun hm ↦ hyU (hsupp hm)
      have hev : flux₁ =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport V).isOpen_compl.mem_nhds hy_not] with z hz
        exact hflux₁_zero z hz
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  have hdiv0 := integral_div_plane2_eq_zero hflux₀_cd hflux₁_cd hflux₀_supp hflux₁_supp
  have hcomp_out : ∀ y ∉ U,
      fderiv ℝ flux₀ y (planeBasisVec 0) + fderiv ℝ flux₁ y (planeBasisVec 1) = 0 := by
    intro y hy
    have hy_not : y ∉ K := fun hm ↦ hy (hsupp hm)
    have h0 : flux₀ =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport V).isOpen_compl.mem_nhds hy_not] with z hz
      exact hflux₀_zero z hz
    have h1 : flux₁ =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport V).isOpen_compl.mem_nhds hy_not] with z hz
      exact hflux₁_zero z hz
    simp [h0.fderiv_eq, h1.fderiv_eq]
  have hdiv_U :
      ∫ y in U, (fderiv ℝ flux₀ y (planeBasisVec 0) + fderiv ℝ flux₁ y (planeBasisVec 1)) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcomp_out, hdiv0]
  have hdiv_id : EqOn (fun y ↦ g1 y) (fun y ↦ 3 * (inner ℝ (V y) (unitNormal X y) *
      areaDensity X y) +
      (fderiv ℝ flux₀ y (planeBasisVec 0) + fderiv ℝ flux₁ y (planeBasisVec 1))) U := by
    intro y hyU
    have hX2 := hX.contDiffAt (hU.mem_nhds hyU)
    have hXd := hX2.differentiableAt (by norm_num)
    have hVd := hV.differentiable one_ne_zero y
    have hdX : ∀ i : Fin 2, DifferentiableAt ℝ (fun z ↦ fderiv ℝ X z (planeBasisVec i)) y :=
      fun i ↦ ((hX2.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _)
    have hf0 : fderiv ℝ flux₀ y (planeBasisVec 0) =
        inner ℝ (fderiv ℝ X y (planeBasisVec 0))
          (space3Cross (V y) (fderiv ℝ X y (planeBasisVec 1))) +
        inner ℝ (X y)
          (space3Cross (fderiv ℝ V y (planeBasisVec 0)) (fderiv ℝ X y (planeBasisVec 1)) +
            space3Cross (V y) (fderiv ℝ (fun z ↦ fderiv ℝ X z (planeBasisVec 1)) y
              (planeBasisVec 0))) := by
      have hev : flux₀ =ᶠ[𝓝 y] fun z ↦
          inner ℝ (X z) (space3Cross (V z) (fderiv ℝ X z (planeBasisVec 1))) := by
        filter_upwards [hU.mem_nhds hyU] with z hz; dsimp only [flux₀]; split_ifs; rfl
      have htend : Tendsto (fun s : ℝ ↦ y + s • planeBasisVec 0) (𝓝 0) (𝓝 y) := by
        have hc : ContinuousAt (fun s : ℝ ↦ y + s • planeBasisVec 0) 0 :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        simpa using hc.tendsto
      have hcr_l := hasDerivAt_space3Cross_line (hasDerivAt_line hVd (planeBasisVec 0))
        (hasDerivAt_line (hdX 1) (planeBasisVec 0))
      have hfl_l := hasDerivAt_line (hflux₀_cd.differentiable one_ne_zero y) (planeBasisVec 0)
      have hin_l := ((hasDerivAt_line hXd (planeBasisVec 0)).inner ℝ hcr_l).congr_of_eventuallyEq
        (htend.eventually hev)
      have heq := hfl_l.unique hin_l
      simp only [zero_smul, add_zero] at heq
      rw [heq, add_comm]
    have hf1 : fderiv ℝ flux₁ y (planeBasisVec 1) =
        inner ℝ (fderiv ℝ X y (planeBasisVec 1))
          (space3Cross (fderiv ℝ X y (planeBasisVec 0)) (V y)) +
        inner ℝ (X y)
          (space3Cross (fderiv ℝ (fun z ↦ fderiv ℝ X z (planeBasisVec 0)) y (planeBasisVec 1))
              (V y) +
            space3Cross (fderiv ℝ X y (planeBasisVec 0)) (fderiv ℝ V y (planeBasisVec 1))) := by
      have hev : flux₁ =ᶠ[𝓝 y] fun z ↦
          inner ℝ (X z) (space3Cross (fderiv ℝ X z (planeBasisVec 0)) (V z)) := by
        filter_upwards [hU.mem_nhds hyU] with z hz; dsimp only [flux₁]; split_ifs; rfl
      have htend : Tendsto (fun s : ℝ ↦ y + s • planeBasisVec 1) (𝓝 0) (𝓝 y) := by
        have hc : ContinuousAt (fun s : ℝ ↦ y + s • planeBasisVec 1) 0 :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        simpa using hc.tendsto
      have hcr_l := hasDerivAt_space3Cross_line (hasDerivAt_line (hdX 0) (planeBasisVec 1))
        (hasDerivAt_line hVd (planeBasisVec 1))
      have hfl_l := hasDerivAt_line (hflux₁_cd.differentiable one_ne_zero y) (planeBasisVec 1)
      have hin_l := ((hasDerivAt_line hXd (planeBasisVec 1)).inner ℝ hcr_l).congr_of_eventuallyEq
        (htend.eventually hev)
      have heq := hfl_l.unique hin_l
      simp only [zero_smul, add_zero] at heq
      rw [heq, add_comm]
    have hsymX := fderiv_apply_symm_local hX2 (planeBasisVec 0) (planeBasisVec 1)
    have hcy0 := space3_triple_anticyc_left (fderiv ℝ X y (planeBasisVec 0)) (V y)
      (fderiv ℝ X y (planeBasisVec 1))
    have hcy1 := space3_triple_anticyc_right (fderiv ℝ X y (planeBasisVec 1))
      (fderiv ℝ X y (planeBasisVec 0)) (V y)
    have hanti := space3Cross_antisymm (V y)
      (fderiv ℝ (fun z ↦ fderiv ℝ X z (planeBasisVec 0)) y (planeBasisVec 1))
    have hc0_eq : c0 y = areaDensity X y • unitNormal X y := by
      dsimp only [c0]
      rw [unitNormal_def, smul_inv_smul₀ (hx y hyU)]
    have hcy0' : inner ℝ (fderiv ℝ X y (planeBasisVec 0))
        (space3Cross (V y) (fderiv ℝ X y (planeBasisVec 1))) =
        -(areaDensity X y * inner ℝ (V y) (unitNormal X y)) := by
      rw [hcy0, show space3Cross (fderiv ℝ X y (planeBasisVec 0))
        (fderiv ℝ X y (planeBasisVec 1)) = c0 y from rfl, hc0_eq, real_inner_smul_right]
    have hcy1' : inner ℝ (fderiv ℝ X y (planeBasisVec 1))
        (space3Cross (fderiv ℝ X y (planeBasisVec 0)) (V y)) =
        -(areaDensity X y * inner ℝ (V y) (unitNormal X y)) := by
      rw [hcy1, show space3Cross (fderiv ℝ X y (planeBasisVec 0))
        (fderiv ℝ X y (planeBasisVec 1)) = c0 y from rfl, hc0_eq, real_inner_smul_right]
    dsimp only [g1, c1]
    rw [hf0, hf1, hsymX, hcy0', hcy1', hc0_eq, real_inner_smul_right]
    simp only [inner_add_right]
    have hcancel :
        inner ℝ (X y) (space3Cross (V y)
          (fderiv ℝ (fun z ↦ fderiv ℝ X z (planeBasisVec 0)) y (planeBasisVec 1))) +
        inner ℝ (X y) (space3Cross
          (fderiv ℝ (fun z ↦ fderiv ℝ X z (planeBasisVec 0)) y (planeBasisVec 1)) (V y)) = 0 := by
      rw [← inner_add_right, hanti, inner_zero_right]
    linarith
  have hmain_int : IntegrableOn (fun y ↦ inner ℝ (V y) (unitNormal X y) * areaDensity X y) U := by
    have hcont : ContinuousOn (fun y ↦ inner ℝ (V y) (unitNormal X y) * areaDensity X y) U :=
      (hV.continuous.continuousOn.inner (contDiffOn_unitNormal hU hX_sum hx).continuousOn).mul
        (contDiffOn_areaDensity hU hX_sum hx).continuousOn
    have hK_int : IntegrableOn (fun y ↦ inner ℝ (V y) (unitNormal X y) * areaDensity X y) K :=
      (hcont.mono hsupp).integrableOn_compact hK
    have hUK_int : IntegrableOn
        (fun y ↦ inner ℝ (V y) (unitNormal X y) * areaDensity X y) (U \ K) := by
      refine integrableOn_zero.congr_fun ?_ (hU.sdiff hK.isClosed).measurableSet
      intro y hyUK
      have hV0 := notMem_tsupport_iff_eventuallyEq.mp hyUK.2
      exact Eq.symm (by simp [hV0.eq_of_nhds])
    rw [← union_sdiff_cancel hsupp]
    exact hK_int.union hUK_int
  have hdiv_int : IntegrableOn (fun y ↦
      fderiv ℝ flux₀ y (planeBasisVec 0) + fderiv ℝ flux₁ y (planeBasisVec 1)) U := by
    have hcdiv : Continuous (fun y ↦
        fderiv ℝ flux₀ y (planeBasisVec 0) + fderiv ℝ flux₁ y (planeBasisVec 1)) :=
      ((hflux₀_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
        ((hflux₁_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hsupp_div : HasCompactSupport (fun y ↦
        fderiv ℝ flux₀ y (planeBasisVec 0) + fderiv ℝ flux₁ y (planeBasisVec 1)) :=
      ((hflux₀_supp.fderiv ℝ).comp_left
          (g := fun L : Plane2 →L[ℝ] ℝ ↦ L (planeBasisVec 0)) rfl).add
        ((hflux₁_supp.fderiv ℝ).comp_left
          (g := fun L : Plane2 →L[ℝ] ℝ ↦ L (planeBasisVec 1)) rfl)
    exact (hcdiv.integrable_of_hasCompactSupport hsupp_div).integrableOn
  have hg1_val : ∫ x in U, g1 x =
      3 * ∫ x in U, inner ℝ (V x) (unitNormal X x) * areaDensity X x := by
    rw [setIntegral_congr_fun hU.measurableSet fun x hxU ↦ hdiv_id hxU,
      integral_add (hmain_int.const_mul 3) hdiv_int, hdiv_U, add_zero, integral_const_mul]
  have hpoly_deriv : HasDerivAt
      (fun t : ℝ ↦ (1 / 3 : ℝ) * ((∫ x in S, g0 x) + t * (∫ x in U, g1 x) +
        t ^ 2 * (∫ x in S, g2 x) + t ^ 3 * (∫ x in S, g3 x)))
      ((1 / 3 : ℝ) * (∫ x in U, g1 x)) 0 := by
    have h0 := hasDerivAt_const (0 : ℝ) (∫ x in S, g0 x)
    have h1 : HasDerivAt (fun t : ℝ ↦ t * (∫ x in U, g1 x)) (∫ x in U, g1 x) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (∫ x in U, g1 x)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (∫ x in S, g2 x)) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (∫ x in S, g2 x)
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 * (∫ x in S, g3 x)) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 3).mul_const (∫ x in S, g3 x)
    have hall := (((h0.add h1).add h2).add h3).const_mul (1 / 3 : ℝ)
    convert hall using 1
    ring
  rw [show (fun t ↦ orientedVolume S (additiveVariation X V t)) =
      fun t ↦ (1 / 3 : ℝ) * ((∫ x in S, g0 x) + t * (∫ x in U, g1 x) +
        t ^ 2 * (∫ x in S, g2 x) + t ^ 3 * (∫ x in S, g3 x)) from funext hpoly_int]
  convert hpoly_deriv using 1
  rw [hg1_val]
  ring

/-- First variation of `orientedVolume` along a normal variation `X + t η n` (line 146):
`δ_η Vol = ∫ η dA`. -/
theorem hasDerivAt_orientedVolume_normalVariation {U S : Set Plane2}
    (hU : IsOpen U) (hS : MeasurableSet S) (hUS : U ⊆ S)
    {X : Plane2 → Space3} (hX : ContDiffOn ℝ 2 X U) (hx : ∀ x ∈ U, areaDensity X x ≠ 0)
    {η : Plane2 → ℝ} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hsupp : tsupport η ⊆ U)
    (hInt : IntegrableOn (fun x ↦
      inner ℝ (X x) (space3Cross (fderiv ℝ X x (planeBasisVec 0)) (fderiv ℝ X x (planeBasisVec 1))))
      S) :
    HasDerivAt (fun t ↦ orientedVolume S (normalVariation X η t))
      (∫ x in U, η x * areaDensity X x) 0 := by
  have hX_sum : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) X U := by convert hX; norm_num
  have hV_cd : ContDiff ℝ 1 (fun y ↦ η y • unitNormal X y) :=
    contDiff_normalVec hU hX_sum hx hη hsupp
  have hV_supp : HasCompactSupport (fun y ↦ η y • unitNormal X y) :=
    hasCompactSupport_normalVec hc
  have hV_tsupp : tsupport (fun y ↦ η y • unitNormal X y) ⊆ U :=
    (tsupport_normalVec_subset X η).trans hsupp
  have hadd := hasDerivAt_orientedVolume_additiveVariation hU hS hUS hX hx hV_cd hV_supp hV_tsupp
    hInt
  have hnorm_eq : (fun t ↦ orientedVolume S (normalVariation X η t)) =
      fun t ↦ orientedVolume S (additiveVariation X (fun y ↦ η y • unitNormal X y) t) := by
    ext t; congr 1; ext y; rw [normalVariation_def, additiveVariation_def]
  rw [hnorm_eq]
  refine hadd.congr_deriv ?_
  refine setIntegral_congr_fun hU.measurableSet fun x hxU ↦ ?_
  rw [real_inner_smul_left, unitNormal_inner_self (hx x hxU), mul_one]

end Papers.arxiv_2609_28278
