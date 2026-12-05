module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, "On the computation of fold
   and cusp bifurcations in mass action networks via dual equations", arXiv:2609.07265,
   https://arxiv.org/abs/2609.07265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07265.Example664AltEq

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Fold and Cusp Reduction and Concrete Witnesses for Example `\label{ex664}`

Complete bifurcation equivalence and worked witnesses for Example `\label{ex664}` in Section 2 of
Murad Banaji, *"On the computation of fold and cusp bifurcations in mass action networks via dual
equations"* (`arXiv:2609.07265`), under standard Lean axioms inside
`namespace Papers.arxiv_2609_07265`.

## Main declarations
- `ex664_altEq_fold_cusp_iff`: unconditional equivalence of fold and cusp bifurcations between
  `stoichRestrictedMap ex664Network x₀` at `(0, k₀)` and the polynomial alternative system
  `ex664AltEq (ex664Z *ᵥ x₀)` at `(z₀, ex664Theta k₀)`.
- `ex664_cubic_fold_cusp_iff`: equivalence of Conditions B0, B1, B2–B5, and all fold and cusp
  bifurcation predicates between `ex664AltEq K` and the reduced cubic `ex664Cubic K` together
  with explicit polynomial derivative conditions.
- `ex664_equilibrium_reduction_iff`, `ex664_posEquilibrium_to_cubic`: full bidirectional reduction
  between positive equilibria of `ex664Network` and solutions of `ex664Cubic K = 0` on
  $(0, 1) \times \mathbb{R}^2_+ \times \mathbb{R}^6_+$.
- `ex664_unfolded_cusp_witness`, `ex664_unfolded_fold_witness`: concrete numerical positive
  equilibria of `ex664Network` exhibiting an unfolded cusp bifurcation and an unfolded fold
  bifurcation.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 2, Example
  `\label{ex664}` and equation `\label{eq664}` (lines 174–208).

## Formalization Notes
None (minor prose index note logged in `Example664AltEq` and `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Filter Finset Matrix ODE Set Topology
open scoped ContDiff Matrix

/-! ## Part 1: Bridge Between `stoichRestrictedMap ex664Network` and `ex664AltEq` -/

section AltEqBridge

private lemma ex664_fSq_prefactor_eq (K : Fin 2 → ℝ) (hdim : 0 + 2 = 1 + 1)
    {p : (Fin 2 → ℝ) × (Fin 6 → ℝ)} (ha0 : 0 < p.1 0) (ha1 : p.1 0 < 1)
    (hm0 : 0 < p.1 1) (hk : p.2 ∈ PosOrthant 6) :
    let fSq := altEqMap ex664CS ex664W ex664G ex664Q ex664Z K hdim
    ex664AltEq K (p.1, ex664Theta p.2) =
      ![(1 - p.1 0) * fSq p 0, p.1 0 * fSq p 1] := by
  intro fSq
  let α : Fin 1 → ℝ := fun _ ↦ p.1 0
  let μ : Fin 1 → ℝ := fun _ ↦ p.1 1
  have hα : α ∈ ex664CS.domain := (mem_ex664CS_domain_iff α).mpr ⟨ha0, ha1⟩
  have hμ : μ ∈ PosOrthant 1 := mem_posOrthant_iff.mpr fun _ ↦ hm0
  have hpair : (prodFinEquivL 1 1).symm p.1 = (α, μ) := by
    rw [prodFinEquivL_symm_apply]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> (rw [Fin.eq_zero i]; rfl)
  have hfsq (r : Fin 2) : fSq p r =
      (ex664Z *ᵥ equilibriumParam ex664CS ex664G ex664Q (α, μ) p.2 - K) r := by
    dsimp only [fSq]
    rw [altEqMap_def, castFinEquivL_apply,
      show Fin.cast hdim.symm r = Fin.natAdd 0 r from Fin.ext (Nat.zero_add _).symm,
      prodFinEquivL_apply_natAdd, altEqBlockMap_snd, hpair]
  have hc := ex664_equilibriumParam_coords hα hμ hk
  have h1a : 1 - p.1 0 ≠ 0 := (sub_pos.mpr ha1).ne'
  have ha0_ne : p.1 0 ≠ 0 := ha0.ne'
  have hk0 := posOrthant_ne_zero hk 0; have hk1 := posOrthant_ne_zero hk 1
  have hk2 := posOrthant_ne_zero hk 2; have hk3 := posOrthant_ne_zero hk 3
  have hk4 := posOrthant_ne_zero hk 4; have hk5 := posOrthant_ne_zero hk 5
  have h0_eq : ex664AltEq K (p.1, ex664Theta p.2) 0 = (1 - p.1 0) * fSq p 0 := by
    have h0 : fSq p 0 = (p.2 2 / p.2 3) * (p.1 0 / (1 - p.1 0)) + p.1 1 / p.2 5 - K 0 := by
      rw [hfsq 0]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, hc, α, μ]
    have ht4 : ex664Theta p.2 4 = p.2 2 / p.2 3 := by simp
    have ht5 : ex664Theta p.2 5 = 1 / p.2 5 := by simp
    rw [ex664AltEq_apply]; dsimp only [Matrix.cons_val_zero]
    rw [ht4, ht5, h0]; field_simp
  have h1_eq : ex664AltEq K (p.1, ex664Theta p.2) 1 = p.1 0 * fSq p 1 := by
    have h1 : fSq p 1 = p.1 0 * p.1 1 / p.2 0 + p.1 1 / p.2 1 +
        (1 - p.1 0) * p.1 1 / p.2 2 +
        (p.2 3 / (p.2 2 * p.2 4)) * ((1 - p.1 0) ^ 2 / p.1 0) * p.1 1 - K 1 := by
      rw [hfsq 1]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, hc, α, μ]
    have ht0 : ex664Theta p.2 0 = 1 / p.2 0 := by simp
    have ht1 : ex664Theta p.2 1 = 1 / p.2 1 := by simp
    have ht2 : ex664Theta p.2 2 = 1 / p.2 2 := by simp
    have ht3 : ex664Theta p.2 3 = p.2 3 / (p.2 2 * p.2 4) := by simp
    rw [ex664AltEq_apply]; dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [ht0, ht1, ht2, ht3, h1]; field_simp
  rw [funext_iff, Fin.forall_fin_two]
  exact ⟨by simp only [Matrix.cons_val_zero]; exact h0_eq,
    by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; exact h1_eq⟩

private lemma ex664_altEq_prefactor_nhds (K : Fin 2 → ℝ) (hdim : 0 + 2 = 1 + 1)
    {z₀ : Fin 2 → ℝ} (ha0 : 0 < z₀ 0) (ha1 : z₀ 0 < 1) (hm0 : 0 < z₀ 1)
    {k₀ : Fin 6 → ℝ} (hk₀ : k₀ ∈ PosOrthant 6) :
    let fSq := altEqMap ex664CS ex664W ex664G ex664Q ex664Z K hdim
    let M : (Fin 2 → ℝ) × (Fin 6 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := fun p ↦
      ContinuousLinearMap.pi
        ![ContinuousLinearMap.proj 0, (0 : (Fin 2 → ℝ) →L[ℝ] ℝ)] +
        (p.1 0) • ContinuousLinearMap.pi
          ![-ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1]
    ∀ᶠ p in 𝓝 (z₀, k₀), ex664AltEq K (p.1, ex664Theta p.2) = M p (fSq p) := by
  intro fSq M
  have hopen_z : IsOpen {z : Fin 2 → ℝ | (0 < z 0 ∧ z 0 < 1) ∧ 0 < z 1} :=
    ((isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)).inter
      (isOpen_lt continuous_const (continuous_apply 1))
  filter_upwards [(hopen_z.prod (isOpen_posOrthant 6)).mem_nhds ⟨⟨⟨ha0, ha1⟩, hm0⟩, hk₀⟩]
    with p ⟨⟨⟨hpa0, hpa1⟩, hpm0⟩, hpk⟩
  rw [ex664_fSq_prefactor_eq K hdim hpa0 hpa1 hpm0 hpk, funext_iff, Fin.forall_fin_two]
  constructor
  · simp [M]; ring
  · simp [M, -mul_eq_mul_left_iff]; ring

private def ex664PrefactorEquiv {z₀ : Fin 2 → ℝ} (ha0 : z₀ 0 ≠ 0) (ha1 : 1 - z₀ 0 ≠ 0) :
    (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ ![(1 - z₀ 0) * v 0, z₀ 0 * v 1]
      invFun := fun w ↦ ![(1 - z₀ 0)⁻¹ * w 0, (z₀ 0)⁻¹ * w 1]
      left_inv := fun v ↦ by
        ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ ha1, inv_mul_cancel_left₀ ha0]
      right_inv := fun w ↦ by
        ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ ha1, mul_inv_cancel_left₀ ha0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma contDiffAt_ex664AltEq (K : Fin 2 → ℝ) (p₀ : (Fin 2 → ℝ) × (Fin 6 → ℝ)) :
    ContDiffAt ℝ 3 (ex664AltEq K) p₀ := by
  rw [contDiffAt_pi, Fin.forall_fin_two]
  have ha : ContDiff ℝ 3 (fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) ↦ p.1 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 6 → ℝ))).contDiff
  have hm : ContDiff ℝ 3 (fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) ↦ p.1 1) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 6 → ℝ))).contDiff
  have ht : ∀ j : Fin 6, ContDiff ℝ 3 (fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) ↦ p.2 j) := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 6 → ℝ))).contDiff
  have h0 : ContDiffAt ℝ 3 (fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) ↦ ex664AltEq K p 0) p₀ :=
    ((((ht 4).mul ha).add (((ht 5).mul ((contDiff_const (c := (1 : ℝ))).sub ha)).mul hm)).sub
      ((contDiff_const (c := K 0)).mul ((contDiff_const (c := (1 : ℝ))).sub
        ha))).contDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
      simp [ex664AltEq_apply])
  have h1 : ContDiffAt ℝ 3 (fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) ↦ ex664AltEq K p 1) p₀ :=
    ((((((ht 0).mul (ha.pow 2)).add ((ht 1).mul ha)).add
      (((ht 2).mul ha).mul ((contDiff_const (c := (1 : ℝ))).sub ha))).add
      ((ht 3).mul (((contDiff_const (c := (1 : ℝ))).sub ha).pow 2))).mul hm |>.sub
      ((contDiff_const (c := K 1)).mul ha)).contDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ by simp [ex664AltEq_apply])
  exact ⟨h0, h1⟩

private lemma contDiffAt_ex664Theta_1 {k₀ : Fin 6 → ℝ} (hk₀ : k₀ ∈ PosOrthant 6) :
    ContDiffAt ℝ 1 ex664Theta k₀ := by
  have hk0 := posOrthant_ne_zero hk₀ 0; have hk1 := posOrthant_ne_zero hk₀ 1
  have hk2 := posOrthant_ne_zero hk₀ 2; have hk3 := posOrthant_ne_zero hk₀ 3
  have hk4 := posOrthant_ne_zero hk₀ 4; have hk5 := posOrthant_ne_zero hk₀ 5
  have hproj : ∀ j : Fin 6, ContDiffAt ℝ 1 (fun k : Fin 6 → ℝ ↦ k j) k₀ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j).contDiff.contDiffAt
  rw [contDiffAt_pi]; intro i; fin_cases i
  · exact ((hproj 0).inv hk0).congr_of_eventuallyEq (Eventually.of_forall fun k ↦ by simp)
  · exact ((hproj 1).inv hk1).congr_of_eventuallyEq (Eventually.of_forall fun k ↦ by simp)
  · exact ((hproj 2).inv hk2).congr_of_eventuallyEq (Eventually.of_forall fun k ↦ by simp)
  · exact ((hproj 3).div ((hproj 2).mul (hproj 4)) (mul_ne_zero hk2 hk4)).congr_of_eventuallyEq
      (Eventually.of_forall fun k ↦ by simp)
  · exact ((hproj 2).div (hproj 3) hk3).congr_of_eventuallyEq
      (Eventually.of_forall fun k ↦ by simp)
  · exact ((hproj 5).inv hk5).congr_of_eventuallyEq (Eventually.of_forall fun k ↦ by simp)

private lemma surjective_fderiv_ex664Theta_aux {k₀ : Fin 6 → ℝ} (hk₀ : k₀ ∈ PosOrthant 6) :
    Function.Surjective (fderiv ℝ ex664Theta k₀) := by
  have hθ₀ : ex664Theta k₀ ∈ PosOrthant 6 := ex664Theta_mem_posOrthant hk₀
  have h0 := posOrthant_ne_zero hθ₀ 0; have h1 := posOrthant_ne_zero hθ₀ 1
  have h2 := posOrthant_ne_zero hθ₀ 2; have h3 := posOrthant_ne_zero hθ₀ 3
  have h4 := posOrthant_ne_zero hθ₀ 4; have h5 := posOrthant_ne_zero hθ₀ 5
  have hproj : ∀ j : Fin 6, ContDiffAt ℝ 1 (fun θ : Fin 6 → ℝ ↦ θ j) (ex664Theta k₀) := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j).contDiff.contDiffAt
  have hcdInv : ContDiffAt ℝ 1 ex664ThetaInv (ex664Theta k₀) := by
    rw [contDiffAt_pi]; intro i; fin_cases i
    · exact ((hproj 0).inv h0).congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ by simp)
    · exact ((hproj 1).inv h1).congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ by simp)
    · exact ((hproj 2).inv h2).congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ by simp)
    · exact (((hproj 2).mul (hproj 4)).inv (mul_ne_zero h2 h4)).congr_of_eventuallyEq
        (Eventually.of_forall fun θ ↦ by simp)
    · exact (((hproj 3).mul (hproj 4)).inv (mul_ne_zero h3 h4)).congr_of_eventuallyEq
        (Eventually.of_forall fun θ ↦ by simp)
    · exact ((hproj 5).inv h5).congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ by simp)
  have hcomp : id =ᶠ[𝓝 (ex664Theta k₀)] ex664Theta ∘ ex664ThetaInv := by
    filter_upwards [(isOpen_posOrthant 6).mem_nhds hθ₀] with θ hθ
    exact (ex664Theta_right_inv hθ).symm
  have hda1 : DifferentiableAt ℝ ex664Theta (ex664ThetaInv (ex664Theta k₀)) := by
    rw [ex664Theta_left_inv hk₀]
    exact (contDiffAt_ex664Theta_1 hk₀).differentiableAt one_ne_zero
  have hda2 := hcdInv.differentiableAt one_ne_zero
  have hid := ((hda1.hasFDerivAt.comp (ex664Theta k₀) hda2.hasFDerivAt).congr_of_eventuallyEq
    hcomp).fderiv
  rw [ex664Theta_left_inv hk₀, fderiv_id] at hid
  intro y; refine ⟨fderiv ℝ ex664ThetaInv (ex664Theta k₀) y, ?_⟩
  simpa using DFunLike.congr_fun hid.symm y

/-- Equivalence of Conditions B0 and B1, and of all nondegenerate and unfolded fold and cusp
bifurcations, between `stoichRestrictedMap ex664Network x₀` at `(0, k₀)` and `ex664AltEq K`
at `(z₀, ex664Theta k₀)`. -/
theorem ex664_altEq_fold_cusp_iff {x₀ k₀ : Fin 6 → ℝ}
    (hx₀ : x₀ ∈ PosOrthant 6) (hk₀ : k₀ ∈ PosOrthant 6)
    {α₀ : Fin 1 → ℝ} (hα₀ : α₀ ∈ ex664CS.domain)
    {μ₀ : Fin 1 → ℝ} (hμ₀ : μ₀ ∈ PosOrthant 1)
    (hFx : equilibriumParam ex664CS ex664G ex664Q (α₀, μ₀) k₀ = x₀)
    (hzero : altEqBlockMap ex664CS ex664W ex664G ex664Q ex664Z (ex664Z *ᵥ x₀)
      ((α₀, μ₀), k₀) = 0) :
    let K := ex664Z *ᵥ x₀
    let z₀ := prodFinEquivL 1 1 (α₀, μ₀)
    let θ₀ := ex664Theta k₀
    (SatisfiesB0 (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
      SatisfiesB0 (ex664AltEq K) (z₀, θ₀)) ∧
    (SatisfiesB1 (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
      SatisfiesB1 (ex664AltEq K) (z₀, θ₀)) ∧
    (HasNondegenerateFoldAt (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
      HasNondegenerateFoldAt (ex664AltEq K) (z₀, θ₀)) ∧
    (HasUnfoldedFoldAt (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
      HasUnfoldedFoldAt (ex664AltEq K) (z₀, θ₀)) ∧
    (IsPotentialCuspPointAt (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
      IsPotentialCuspPointAt (ex664AltEq K) (z₀, θ₀)) ∧
    (HasNondegenerateCuspAt (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
      HasNondegenerateCuspAt (ex664AltEq K) (z₀, θ₀)) ∧
    (HasUnfoldedCuspAt (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
      HasUnfoldedCuspAt (ex664AltEq K) (z₀, θ₀)) := by
  intro K z₀ θ₀
  have hdim : 0 + 2 = 1 + 1 := rfl
  let fSq := altEqMap ex664CS ex664W ex664G ex664Q ex664Z K hdim
  let fPre : (Fin 2 → ℝ) × (Fin 6 → ℝ) → Fin 2 → ℝ := fun p ↦ ex664AltEq K (p.1, ex664Theta p.2)
  let M : (Fin 2 → ℝ) × (Fin 6 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := fun p ↦
    ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, (0 : (Fin 2 → ℝ) →L[ℝ] ℝ)] +
      (p.1 0) • ContinuousLinearMap.pi
        ![-ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1]
  have ⟨hα₀_0, hα₀_1⟩ := (mem_ex664CS_domain_iff α₀).mp hα₀
  have hz₀_0 : 0 < z₀ 0 := by
    have : z₀ 0 = α₀ 0 := prodFinEquivL_apply_castAdd 1 1 (α₀, μ₀) 0
    rwa [this]
  have hz₀_0' : z₀ 0 < 1 := by
    have : z₀ 0 = α₀ 0 := prodFinEquivL_apply_castAdd 1 1 (α₀, μ₀) 0
    rwa [this]
  have hz₀_1 : 0 < z₀ 1 := by
    have : z₀ 1 = μ₀ 0 := prodFinEquivL_apply_natAdd 1 1 (α₀, μ₀) 0
    rw [this]; exact mem_posOrthant_iff.mp hμ₀ 0
  have heq_M : ∀ᶠ p in 𝓝 (z₀, k₀), fPre p = M p (fSq p) :=
    ex664_altEq_prefactor_nhds K hdim hz₀_0 hz₀_0' hz₀_1 hk₀
  let eM := ex664PrefactorEquiv hz₀_0.ne' (sub_pos.mpr hz₀_0').ne'
  have heM : eM.toContinuousLinearMap = M (z₀, k₀) := by
    ext v i; fin_cases i
    · simp [eM, ex664PrefactorEquiv, M]; ring
    · simp [eM, ex664PrefactorEquiv, M]
  have hM_cd : ContDiffAt ℝ 3 M (z₀, k₀) := by
    have hproj : ContDiff ℝ 3 (fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) ↦ p.1 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 6 → ℝ))).contDiff
    exact (contDiff_const.add (hproj.smul contDiff_const)).contDiffAt
  have hsymm : (prodFinEquivL 1 1).symm z₀ = (α₀, μ₀) :=
    (prodFinEquivL 1 1).symm_apply_apply (α₀, μ₀)
  have hfSq0 : fSq (z₀, k₀) = 0 :=
    (altEqMap_eq_zero_iff ex664CS ex664W ex664G ex664Q ex664Z K hdim (z₀, k₀)).mpr
      (by rwa [hsymm])
  have hfPre0 : fPre (z₀, k₀) = 0 := by rw [heq_M.self_of_nhds, hfSq0, map_zero]
  have halt0 : ex664AltEq K (z₀, θ₀) = 0 := hfPre0
  have hfSq_cd : ContDiffAt ℝ 3 fSq (z₀, k₀) :=
    (contDiffAt_altEqMap ex664CS ex664W ex664G ex664Q ex664Z K hdim
      (hsymm.symm ▸ hα₀) (hsymm.symm ▸ hμ₀) hk₀).of_le (by norm_num)
  have hθ_cd : ContDiffAt ℝ 1 ex664Theta k₀ := contDiffAt_ex664Theta_1 hk₀
  have hθ_surj : Function.Surjective (fderiv ℝ ex664Theta k₀) :=
    surjective_fderiv_ex664Theta_aux hk₀
  have hB0_res_sq : SatisfiesB0 (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
      SatisfiesB0 fSq (z₀, k₀) := by
    have h := satisfiesB0_stoichRestrictedMap_iff_altEqMap networkFactorsOver_ex664 ex664CS K
      isSolvabilityMatrix_ex664 isSourceKernelMatrix_ex664 isAugGenInverse_ex664
      isConservationMatrix_ex664 hdim (hsymm.symm ▸ hα₀) (hsymm.symm ▸ hμ₀) hk₀ hfSq0
    rwa [hsymm, hFx] at h
  have hB0_sq_pre : SatisfiesB0 fSq (z₀, k₀) ↔ SatisfiesB0 fPre (z₀, k₀) :=
    (prefactorSlice_satisfiesB0 heq_M hfSq0 heM (hfSq_cd.of_le (by norm_num))
      (hM_cd.of_le (by norm_num))).symm
  have hB0_pre_alt : SatisfiesB0 fPre (z₀, k₀) ↔ SatisfiesB0 (ex664AltEq K) (z₀, θ₀) :=
    reparam_satisfiesB0 (Eventually.of_forall fun _ ↦ rfl :
      ∀ᶠ p in 𝓝 (z₀, k₀), fPre p = ex664AltEq K (p.1, ex664Theta p.2))
  have hB0_iff : SatisfiesB0 (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
      SatisfiesB0 (ex664AltEq K) (z₀, θ₀) := hB0_res_sq.trans (hB0_sq_pre.trans hB0_pre_alt)
  have hθ₀_pos : θ₀ ∈ PosOrthant 6 := ex664Theta_mem_posOrthant hk₀
  have heq_m : massActionMap ex664Network (x₀, k₀) = 0 := by
    have hm := (equilibriumParam_mapsTo_equilibria networkFactorsOver_ex664 ex664CS K
      isSolvabilityMatrix_ex664 isSourceKernelMatrix_ex664 isAugGenInverse_ex664 hk₀
      ⟨⟨hα₀, hμ₀⟩, hzero⟩).2
    dsimp only at hm; rwa [hFx] at hm
  have h0g : stoichRestrictedMap ex664Network x₀ (0, k₀) = 0 := by
    ext i; simpa [coe_stoichRestrictedMap] using congrFun heq_m i
  have hdeg_of_B0 : SatisfiesB0 (stoichRestrictedMap ex664Network x₀) (0, k₀) →
      IsDegenerateEquilibrium ex664Network x₀ k₀ := fun hB0g ↦ by
    obtain ⟨q, hq_ker, hq_ne⟩ := hB0g.exists_ne_zero_mem_ker
    exact (isDegenerateEquilibrium_iff ex664Network).mpr
      ⟨hx₀, hk₀, heq_m, q, hq_ne, (mem_ker_stateJac_stoichRestrictedMap_iff _ _ _ q).mp hq_ker⟩
  have hB1_iff : SatisfiesB1 (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
      SatisfiesB1 (ex664AltEq K) (z₀, θ₀) :=
    ⟨fun h ↦ ex664_altEq_satisfiesB1_of_satisfiesB0 hz₀_0 hz₀_0' hθ₀_pos
      (congrFun halt0 0) (hB0_iff.mp h.satisfiesB0),
     fun h ↦ ex664_satisfiesB1_of_degenerate (hdeg_of_B0 (hB0_iff.mpr h.satisfiesB0))⟩
  have hchain :
      (SatisfiesB0 (ex664AltEq K) (z₀, θ₀) →
        (SatisfiesB2 (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
          SatisfiesB2 (ex664AltEq K) (z₀, θ₀)) ∧
        (SatisfiesB3 (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
          SatisfiesB3 (ex664AltEq K) (z₀, θ₀)) ∧
        (SatisfiesB2 (ex664AltEq K) (z₀, θ₀) →
          (SatisfiesB4 (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
            SatisfiesB4 (ex664AltEq K) (z₀, θ₀)) ∧
          (SatisfiesB5 (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
            SatisfiesB5 (ex664AltEq K) (z₀, θ₀)))) := fun hB0_alt ↦ by
    have hB0_pre := hB0_pre_alt.mpr hB0_alt
    have hB0_sq := hB0_sq_pre.mpr hB0_pre
    have hm := foldcuspmain_altEqMap networkFactorsOver_ex664 ex664CS K
      isSolvabilityMatrix_ex664 isSourceKernelMatrix_ex664 isAugGenInverse_ex664
      isConservationMatrix_ex664 hdim (hsymm.symm ▸ hα₀) (hsymm.symm ▸ hμ₀) hk₀ hfSq0 hB0_sq
    rw [hsymm, hFx] at hm
    have hB2_p := prefactorSlice_satisfiesB2 heq_M hfSq0 heM (hfSq_cd.of_le (by norm_num))
      (hM_cd.of_le (by norm_num))
    have hB3_p := prefactorSlice_satisfiesB3 heq_M hfSq0 heM (hfSq_cd.of_le (by norm_num))
      (hM_cd.of_le (by norm_num))
    have hB4_p := prefactorSlice_satisfiesB4 heq_M hfSq0 heM hfSq_cd hM_cd
    have hB5_p := prefactorSlice_satisfiesB5 heq_M hfSq0 heM (hfSq_cd.of_le (by norm_num))
      (hM_cd.of_le (by norm_num))
    have hrep := reparam_fold_cusp (Eventually.of_forall fun _ ↦ rfl :
        ∀ᶠ p in 𝓝 (z₀, k₀), fPre p = ex664AltEq K (p.1, ex664Theta p.2))
      ((contDiffAt_ex664AltEq K (z₀, θ₀)).of_le (by norm_num)) hθ_cd hθ_surj
    have hB2 : SatisfiesB2 (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
        SatisfiesB2 (ex664AltEq K) (z₀, θ₀) := hm.1.trans (hB2_p.trans hrep.2.2.1)
    have hB3 : SatisfiesB3 (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
        SatisfiesB3 (ex664AltEq K) (z₀, θ₀) := hm.2.2.1.trans (hB3_p.trans hrep.2.2.2.1)
    refine ⟨hB2, hB3, fun hB2_alt ↦ ⟨?_, ?_⟩⟩
    · have hB2_sq := (hB2_p.trans hrep.2.2.1).mpr hB2_alt
      exact (hm.2.2.2.1 hB2_sq).trans (hB4_p.trans hrep.2.2.2.2.1)
    · have hB2_sq := (hB2_p.trans hrep.2.2.1).mpr hB2_alt
      have hB2_pre := hB2_p.mp hB2_sq
      exact (hm.2.2.2.2.2.1 hB2_sq).trans (hB5_p.trans (hrep.2.2.2.2.2.1 hB0_pre hB2_pre))
  refine ⟨hB0_iff, hB1_iff, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hasNondegenerateFoldAt_iff, h0g, halt0, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ let h1' := hB1_iff.mp h1;
        ⟨h1', fun h ↦ h2 ((hchain h1'.satisfiesB0).1.mpr h)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hB1_iff.mpr h1, fun h ↦ h2 ((hchain h1.satisfiesB0).1.mp h)⟩⟩
  · simp only [hasUnfoldedFoldAt_iff, hasNondegenerateFoldAt_iff, h0g, halt0, true_and]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ let h1' := hB1_iff.mp h1; let hc := hchain h1'.satisfiesB0;
        ⟨⟨h1', fun h ↦ h2 (hc.1.mpr h)⟩, hc.2.1.mp h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ let hc := hchain h1.satisfiesB0;
        ⟨⟨hB1_iff.mpr h1, fun h ↦ h2 (hc.1.mp h)⟩, hc.2.1.mpr h3⟩⟩
  · simp only [isPotentialCuspPointAt_iff, h0g, halt0, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ let h1' := hB1_iff.mp h1; ⟨h1', (hchain h1'.satisfiesB0).1.mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hB1_iff.mpr h1, (hchain h1.satisfiesB0).1.mpr h2⟩⟩
  · simp only [hasNondegenerateCuspAt_iff, isPotentialCuspPointAt_iff, h0g, halt0, true_and]
    exact ⟨fun ⟨⟨h1, h2⟩, h4⟩ ↦ let h1' := hB1_iff.mp h1; let hc := hchain h1'.satisfiesB0;
        let h2' := hc.1.mp h2; ⟨⟨h1', h2'⟩, (hc.2.2 h2').1.mp h4⟩,
      fun ⟨⟨h1, h2⟩, h4⟩ ↦ let hc := hchain h1.satisfiesB0;
        ⟨⟨hB1_iff.mpr h1, hc.1.mpr h2⟩, (hc.2.2 h2).1.mpr h4⟩⟩
  · simp only [hasUnfoldedCuspAt_iff, hasNondegenerateCuspAt_iff, isPotentialCuspPointAt_iff,
      h0g, halt0, true_and]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, h4⟩, h5⟩ ↦ let h1' := hB1_iff.mp h1;
        let hc := hchain h1'.satisfiesB0; let h2' := hc.1.mp h2;
        ⟨⟨⟨h1', h2'⟩, (hc.2.2 h2').1.mp h4⟩, (hc.2.2 h2').2.mp h5⟩,
      fun ⟨⟨⟨h1, h2⟩, h4⟩, h5⟩ ↦ let hc := hchain h1.satisfiesB0;
        ⟨⟨⟨hB1_iff.mpr h1, hc.1.mpr h2⟩, (hc.2.2 h2).1.mpr h4⟩, (hc.2.2 h2).2.mpr h5⟩⟩

end AltEqBridge

/-! ## Part 2: Reduction from `ex664AltEq` to `ex664Cubic` -/

section CubicBridge

private lemma satisfiesB1_of_stateJac_eq_zero_fin1 {m : ℕ}
    {f : (Fin 1 → ℝ) × (Fin m → ℝ) → Fin 1 → ℝ} {p₀ : (Fin 1 → ℝ) × (Fin m → ℝ)}
    (hJ : stateJac f p₀ = 0) : SatisfiesB1 f p₀ := by
  rw [satisfiesB1_iff, hJ, ContinuousLinearMap.toLinearMap_zero, LinearMap.charpoly_zero,
    show Module.finrank ℝ (Fin 1 → ℝ) = 1 from by simp, pow_one,
    Polynomial.rootMultiplicity_eq_natTrailingDegree']
  exact ⟨by simp, fun w hw ↦ by simp [Complex.I_ne_zero, hw]⟩

private def ex664DomainEquiv : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ≃L[ℝ] (Fin 2 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ ![p.1 0, p.2 0]
      invFun := fun z ↦ (fun _ ↦ z 0, fun _ ↦ z 1)
      left_inv := fun ⟨u, v⟩ ↦ Prod.ext
        (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)
        (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)
      right_inv := fun z ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private lemma ex664DomainEquiv_apply (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    ex664DomainEquiv p = ![p.1 0, p.2 0] := rfl

private def ex664TargetSwapEquiv : (Fin 2 → ℝ) ≃L[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (fun _ ↦ v 1, fun _ ↦ v 0)
      invFun := fun p ↦ ![p.2 0, p.1 0]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨u, v⟩ ↦ Prod.ext
        (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)
        (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma ex664_elimReduced_eq_mul_cubic (K : Fin 2 → ℝ)
    {α : Fin 1 → ℝ} (ha1 : α 0 < 1) {θ : Fin 6 → ℝ} (hθ : θ ∈ PosOrthant 6) :
    let f_hat : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × (Fin 6 → ℝ) → Fin 1 → ℝ :=
      fun p ↦ fun _ ↦ ex664AltEq K (ex664DomainEquiv p.1, p.2) 1
    let φ : (Fin 1 → ℝ) × (Fin 6 → ℝ) → Fin 1 → ℝ :=
      fun q ↦ fun _ ↦ ex664MuPhi K (q.1 0) q.2
    ex664Cubic K (α, θ) = (θ 5 * (1 - α 0)) • elimReduced f_hat φ (α, θ) := by
  intro f_hat φ
  have h1a : 1 - α 0 ≠ 0 := (sub_pos.mpr ha1).ne'
  have hθ5 : θ 5 ≠ 0 := posOrthant_ne_zero hθ 5
  ext i; rw [Fin.eq_zero i]
  rw [Pi.smul_apply, smul_eq_mul, elimReduced_apply]
  have ha_eq : α = fun _ ↦ α 0 := funext fun j ↦ by rw [Fin.eq_zero j]
  rw [ha_eq, ex664Cubic_eq_factored]
  simp only [f_hat, φ, ex664AltEq_apply, ex664DomainEquiv_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero, ex664MuPhi_def]
  field_simp [hθ5, h1a]

/-- Complete equivalence of Conditions B0–B5, all fold and cusp bifurcation predicates, and
explicit cubic derivative criteria between `ex664AltEq K` at `(z₀, θ₀)` and `ex664Cubic K` at
`(fun _ ↦ z₀ 0, θ₀)`. -/
theorem ex664_cubic_fold_cusp_iff (K : Fin 2 → ℝ) {z₀ : Fin 2 → ℝ}
    (ha0 : 0 < z₀ 0) (ha1 : z₀ 0 < 1) {θ₀ : Fin 6 → ℝ} (hθ₀ : θ₀ ∈ PosOrthant 6)
    (hzero : ex664AltEq K (z₀, θ₀) = 0) :
    let α₀ : Fin 1 → ℝ := fun _ ↦ z₀ 0
    (ex664Cubic K (α₀, θ₀) = 0) ∧
    (SatisfiesB0 (ex664AltEq K) (z₀, θ₀) ↔ SatisfiesB0 (ex664Cubic K) (α₀, θ₀)) ∧
    (SatisfiesB1 (ex664AltEq K) (z₀, θ₀) ↔ SatisfiesB1 (ex664Cubic K) (α₀, θ₀)) ∧
    (SatisfiesB2 (ex664AltEq K) (z₀, θ₀) ↔ SatisfiesB2 (ex664Cubic K) (α₀, θ₀)) ∧
    (∀ i : Fin 6,
      SatisfiesB3By (ex664AltEq K) (z₀, θ₀) i ↔ SatisfiesB3By (ex664Cubic K) (α₀, θ₀) i) ∧
    (SatisfiesB3 (ex664AltEq K) (z₀, θ₀) ↔ SatisfiesB3 (ex664Cubic K) (α₀, θ₀)) ∧
    (SatisfiesB4 (ex664AltEq K) (z₀, θ₀) ↔ SatisfiesB4 (ex664Cubic K) (α₀, θ₀)) ∧
    (∀ i j : Fin 6,
      SatisfiesB5By (ex664AltEq K) (z₀, θ₀) i j ↔ SatisfiesB5By (ex664Cubic K) (α₀, θ₀) i j) ∧
    (SatisfiesB5 (ex664AltEq K) (z₀, θ₀) ↔ SatisfiesB5 (ex664Cubic K) (α₀, θ₀)) ∧
    (HasNondegenerateFoldAt (ex664AltEq K) (z₀, θ₀) ↔
      HasNondegenerateFoldAt (ex664Cubic K) (α₀, θ₀)) ∧
    (HasUnfoldedFoldAt (ex664AltEq K) (z₀, θ₀) ↔
      HasUnfoldedFoldAt (ex664Cubic K) (α₀, θ₀)) ∧
    (IsPotentialCuspPointAt (ex664AltEq K) (z₀, θ₀) ↔
      IsPotentialCuspPointAt (ex664Cubic K) (α₀, θ₀)) ∧
    (HasNondegenerateCuspAt (ex664AltEq K) (z₀, θ₀) ↔
      HasNondegenerateCuspAt (ex664Cubic K) (α₀, θ₀)) ∧
    (HasUnfoldedCuspAt (ex664AltEq K) (z₀, θ₀) ↔
      HasUnfoldedCuspAt (ex664Cubic K) (α₀, θ₀)) ∧
    (HasNondegenerateFoldAt (ex664Cubic K) (α₀, θ₀) ↔
      ex664CubicDAlpha K (z₀ 0) θ₀ = 0 ∧ ex664CubicDAlpha2 K (z₀ 0) θ₀ ≠ 0) ∧
    (HasUnfoldedFoldAt (ex664Cubic K) (α₀, θ₀) ↔
      ex664CubicDAlpha K (z₀ 0) θ₀ = 0 ∧ ex664CubicDAlpha2 K (z₀ 0) θ₀ ≠ 0 ∧
        ∃ i : Fin 6, ex664CubicDTheta K (z₀ 0) θ₀ i ≠ 0) ∧
    (HasNondegenerateCuspAt (ex664Cubic K) (α₀, θ₀) ↔
      ex664CubicDAlpha K (z₀ 0) θ₀ = 0 ∧ ex664CubicDAlpha2 K (z₀ 0) θ₀ = 0 ∧
        ex664CubicDAlpha3 K θ₀ ≠ 0) ∧
    (HasUnfoldedCuspAt (ex664Cubic K) (α₀, θ₀) ↔
      ex664CubicDAlpha K (z₀ 0) θ₀ = 0 ∧ ex664CubicDAlpha2 K (z₀ 0) θ₀ = 0 ∧
        ex664CubicDAlpha3 K θ₀ ≠ 0 ∧
        ∃ i j : Fin 6, ex664CubicDAlphaTheta K (z₀ 0) θ₀ i * ex664CubicDTheta K (z₀ 0) θ₀ j -
          ex664CubicDAlphaTheta K (z₀ 0) θ₀ j * ex664CubicDTheta K (z₀ 0) θ₀ i ≠ 0) := by
  intro α₀
  let μ₀ : Fin 1 → ℝ := fun _ ↦ z₀ 1
  have hz₀_eq : ex664DomainEquiv (α₀, μ₀) = z₀ := by ext i; fin_cases i <;> rfl
  let f_hat : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × (Fin 6 → ℝ) → Fin 1 → ℝ :=
    fun p ↦ fun _ ↦ ex664AltEq K (ex664DomainEquiv p.1, p.2) 1
  let g_hat : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × (Fin 6 → ℝ) → Fin 1 → ℝ :=
    fun p ↦ fun _ ↦ ex664AltEq K (ex664DomainEquiv p.1, p.2) 0
  let F_prod : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × (Fin 6 → ℝ) → (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
    fun p ↦ (f_hat p, g_hat p)
  let φ : (Fin 1 → ℝ) × (Fin 6 → ℝ) → Fin 1 → ℝ :=
    fun q ↦ fun _ ↦ ex664MuPhi K (q.1 0) q.2
  have heq_clm : ∀ᶠ p in 𝓝 ((α₀, μ₀), θ₀),
      F_prod p = ex664TargetSwapEquiv (ex664AltEq K (ex664DomainEquiv p.1, p.2)) :=
    Eventually.of_forall fun _ ↦ rfl
  have hF_cd : ContDiffAt ℝ 3
      (fun p : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × (Fin 6 → ℝ) ↦
        ex664AltEq K (ex664DomainEquiv p.1, p.2)) ((α₀, μ₀), θ₀) :=
    (contDiffAt_ex664AltEq K (ex664DomainEquiv (α₀, μ₀), θ₀)).comp ((α₀, μ₀), θ₀)
      ((ex664DomainEquiv.contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have hf_cd : ContDiffAt ℝ 3 f_hat ((α₀, μ₀), θ₀) :=
    (contDiffAt_pi.mpr fun _ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
      1).contDiff.contDiffAt.comp _ hF_cd)
  have hg_cd : ContDiffAt ℝ 3 g_hat ((α₀, μ₀), θ₀) :=
    (contDiffAt_pi.mpr fun _ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
      0).contDiff.contDiffAt.comp _ hF_cd)
  have h1a : 1 - z₀ 0 ≠ 0 := (sub_pos.mpr ha1).ne'
  have hθ5 : θ₀ 5 ≠ 0 := posOrthant_ne_zero hθ₀ 5
  have hdenom : θ₀ 5 * (1 - z₀ 0) ≠ 0 := mul_ne_zero hθ5 h1a
  have hφ_cd : ContDiffAt ℝ 3 φ (α₀, θ₀) := by
    rw [contDiffAt_pi]; intro _
    have ha' : ContDiffAt ℝ 3 (fun q : (Fin 1 → ℝ) × (Fin 6 → ℝ) ↦ q.1 0) (α₀, θ₀) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 6 → ℝ))).contDiff.contDiffAt
    have ht4 : ContDiffAt ℝ 3 (fun q : (Fin 1 → ℝ) × (Fin 6 → ℝ) ↦ q.2 4) (α₀, θ₀) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 4).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 6 → ℝ))).contDiff.contDiffAt
    have ht5 : ContDiffAt ℝ 3 (fun q : (Fin 1 → ℝ) × (Fin 6 → ℝ) ↦ q.2 5) (α₀, θ₀) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 5).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 6 → ℝ))).contDiff.contDiffAt
    exact ((((contDiffAt_const (c := K 0)).mul ((contDiffAt_const (c := (1 : ℝ))).sub ha')).sub
      (ht4.mul ha')).div (ht5.mul ((contDiffAt_const (c := (1 : ℝ))).sub ha'))
      hdenom).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [φ, ex664MuPhi_def])
  have hφ0 : φ (α₀, θ₀) = μ₀ := by
    have hz0 := congrFun hzero 0
    simp only [ex664AltEq_apply, Matrix.cons_val_zero, Pi.zero_apply] at hz0
    ext i; rw [Fin.eq_zero i]
    change ex664MuPhi K (z₀ 0) θ₀ = z₀ 1
    rw [ex664MuPhi_def, div_eq_iff hdenom]; linarith
  have hg_phi : ∀ᶠ q in 𝓝 (α₀, θ₀), g_hat ((q.1, φ q), q.2) = 0 := by
    have hopen : IsOpen ({α : Fin 1 → ℝ | α 0 < 1} ×ˢ PosOrthant 6) :=
      (isOpen_lt (continuous_apply 0) continuous_const).prod (isOpen_posOrthant 6)
    filter_upwards [hopen.mem_nhds ⟨ha1, hθ₀⟩] with q ⟨hq1, hqθ⟩
    ext i; rw [Fin.eq_zero i, Pi.zero_apply]
    have h1 : 1 - q.1 0 ≠ 0 := (sub_pos.mpr hq1).ne'
    have h5 : q.2 5 ≠ 0 := posOrthant_ne_zero hqθ 5
    dsimp only [g_hat, φ]
    rw [ex664AltEq_apply, ex664DomainEquiv_apply, Matrix.cons_val_zero, ex664MuPhi_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [mul_ne_zero h5 h1]; ring
  let e_gy : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ) :=
    (LinearEquiv.smulOfNeZero ℝ (Fin 1 → ℝ) (θ₀ 5 * (1 - z₀ 0)) hdenom).toContinuousLinearEquiv
  have he_gy : e_gy.toContinuousLinearMap = fderiv ℝ (fun μ ↦ g_hat ((α₀, μ), θ₀)) μ₀ := by
    have hlin : (fun μ : Fin 1 → ℝ ↦ g_hat ((α₀, μ), θ₀)) = fun μ ↦
        e_gy μ + fun _ ↦ θ₀ 4 * z₀ 0 - K 0 * (1 - z₀ 0) := by
      ext μ i; rw [Fin.eq_zero i]
      simp [g_hat, ex664AltEq_apply, ex664DomainEquiv_apply, α₀, e_gy]; ring
    rw [hlin]
    exact ((e_gy.toContinuousLinearMap.hasFDerivAt).add_const _).fderiv.symm
  have hred0 : elimReduced f_hat φ (α₀, θ₀) = 0 := by
    rw [elimReduced_apply, hφ0]
    ext i; rw [Fin.eq_zero i]
    simpa [f_hat, hz₀_eq] using congrFun hzero 1
  have hcubic0 : ex664Cubic K (α₀, θ₀) = 0 := by
    rw [ex664_elimReduced_eq_mul_cubic K ha1 hθ₀, hred0, smul_zero]
  let M_c : (Fin 1 → ℝ) × (Fin 6 → ℝ) → (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := fun q ↦
    (q.2 5 * (1 - q.1 0)) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)
  have heq_M : ∀ᶠ q in 𝓝 (α₀, θ₀), ex664Cubic K q = M_c q (elimReduced f_hat φ q) := by
    have hopen : IsOpen ({α : Fin 1 → ℝ | α 0 < 1} ×ˢ PosOrthant 6) :=
      (isOpen_lt (continuous_apply 0) continuous_const).prod (isOpen_posOrthant 6)
    filter_upwards [hopen.mem_nhds ⟨ha1, hθ₀⟩] with q ⟨hq1, hqθ⟩
    exact ex664_elimReduced_eq_mul_cubic K hq1 hqθ
  have hMc_cd : ContDiffAt ℝ 3 M_c (α₀, θ₀) := by
    have hproj1 : ContDiff ℝ 3 (fun q : (Fin 1 → ℝ) × (Fin 6 → ℝ) ↦ q.1 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 6 → ℝ))).contDiff
    have hproj5 : ContDiff ℝ 3 (fun q : (Fin 1 → ℝ) × (Fin 6 → ℝ) ↦ q.2 5) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 5).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 6 → ℝ))).contDiff
    exact ((hproj5.mul (contDiff_const.sub hproj1)).smul contDiff_const).contDiffAt
  have heMc : e_gy.toContinuousLinearMap = M_c (α₀, θ₀) := by
    ext v i; simp [e_gy, M_c, α₀]
  have hred_cd : ContDiffAt ℝ 3 (elimReduced f_hat φ) (α₀, θ₀) := by
    have hf_cd' : ContDiffAt ℝ 3 f_hat ((α₀, φ (α₀, θ₀)), θ₀) := hφ0 ▸ hf_cd
    have hcomp := hf_cd'.comp (α₀, θ₀) ((contDiffAt_fst.prodMk hφ_cd).prodMk contDiffAt_snd)
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ elimReduced_apply f_hat φ q)
  have hB0_1 := (clmEquiv_satisfiesB0 (e₁ := ex664DomainEquiv)
    (e₂ := ex664TargetSwapEquiv) heq_clm).symm
  rw [hz₀_eq] at hB0_1
  have hB0_2 := elimination_reduced_satisfiesB0 hf_cd hg_cd hφ_cd hφ0 hg_phi he_gy
  have hB0_3 := prefactorSlice_satisfiesB0 heq_M hred0 heMc (hred_cd.of_le (by norm_num))
    (hMc_cd.of_le (by norm_num))
  have hB0_iff : SatisfiesB0 (ex664AltEq K) (z₀, θ₀) ↔ SatisfiesB0 (ex664Cubic K) (α₀, θ₀) :=
    hB0_1.trans (hB0_2.trans hB0_3.symm)
  have hB1_iff : SatisfiesB1 (ex664AltEq K) (z₀, θ₀) ↔ SatisfiesB1 (ex664Cubic K) (α₀, θ₀) :=
    ⟨fun h ↦ by
        have hb0 := hB0_iff.mp h.satisfiesB0
        have hda := (ex664Cubic_satisfiesB0_iff K α₀ θ₀).mp hb0
        exact satisfiesB1_of_stateJac_eq_zero_fin1 (by rw [ex664Cubic_stateJac_eq, hda, zero_smul]),
     fun h ↦ ex664_altEq_satisfiesB1_of_satisfiesB0 ha0 ha1 hθ₀ (congrFun hzero 0)
       (hB0_iff.mpr h.satisfiesB0)⟩
  have hB2_1 := (clmEquiv_satisfiesB2 (e₁ := ex664DomainEquiv)
    (e₂ := ex664TargetSwapEquiv) heq_clm).symm
  rw [hz₀_eq] at hB2_1
  have hB2_iff : SatisfiesB2 (ex664AltEq K) (z₀, θ₀) ↔ SatisfiesB2 (ex664Cubic K) (α₀, θ₀) :=
    hB2_1.trans ((elimination_reduced_satisfiesB2 hf_cd hg_cd hφ_cd hφ0 hg_phi he_gy).trans
      (prefactorSlice_satisfiesB2 heq_M hred0 heMc (hred_cd.of_le (by norm_num))
        (hMc_cd.of_le (by norm_num))))
  have hB3by_iff : ∀ i : Fin 6,
      SatisfiesB3By (ex664AltEq K) (z₀, θ₀) i ↔ SatisfiesB3By (ex664Cubic K) (α₀, θ₀) i :=
    fun i ↦ by
      have h1 := (clmEquiv_satisfiesB3By (e₁ := ex664DomainEquiv)
        (e₂ := ex664TargetSwapEquiv) heq_clm i).symm
      rw [hz₀_eq] at h1
      exact h1.trans ((elimination_reduced_satisfiesB3By hf_cd hg_cd hφ_cd hφ0 hg_phi he_gy i).trans
        (prefactorSlice_satisfiesB3By heq_M hred0 heMc (hred_cd.of_le (by norm_num))
          (hMc_cd.of_le (by norm_num)) i))
  have hB3_iff : SatisfiesB3 (ex664AltEq K) (z₀, θ₀) ↔ SatisfiesB3 (ex664Cubic K) (α₀, θ₀) := by
    simp only [satisfiesB3_iff, hB3by_iff]
  have hB4_1 := (clmEquiv_satisfiesB4 (e₁ := ex664DomainEquiv)
    (e₂ := ex664TargetSwapEquiv) heq_clm).symm
  rw [hz₀_eq] at hB4_1
  have hB4_iff : SatisfiesB4 (ex664AltEq K) (z₀, θ₀) ↔ SatisfiesB4 (ex664Cubic K) (α₀, θ₀) :=
    hB4_1.trans ((elimination_reduced_satisfiesB4 hf_cd hg_cd hφ_cd hφ0 hg_phi he_gy).trans
      (prefactorSlice_satisfiesB4 heq_M hred0 heMc hred_cd hMc_cd))
  have hB5by_iff : ∀ i j : Fin 6,
      SatisfiesB5By (ex664AltEq K) (z₀, θ₀) i j ↔ SatisfiesB5By (ex664Cubic K) (α₀, θ₀) i j :=
    fun i j ↦ by
      have h1 := (clmEquiv_satisfiesB5By (e₁ := ex664DomainEquiv)
        (e₂ := ex664TargetSwapEquiv) heq_clm i j).symm
      rw [hz₀_eq] at h1
      exact h1.trans
        ((elimination_reduced_satisfiesB5By hf_cd hg_cd hφ_cd hφ0 hg_phi he_gy i j).trans
        (prefactorSlice_satisfiesB5By heq_M hred0 heMc (hred_cd.of_le (by norm_num))
          (hMc_cd.of_le (by norm_num)) i j))
  have hB5_iff : SatisfiesB5 (ex664AltEq K) (z₀, θ₀) ↔ SatisfiesB5 (ex664Cubic K) (α₀, θ₀) := by
    simp only [satisfiesB5_iff, hB5by_iff]
  have hnf_iff : HasNondegenerateFoldAt (ex664AltEq K) (z₀, θ₀) ↔
      HasNondegenerateFoldAt (ex664Cubic K) (α₀, θ₀) := by
    simp only [hasNondegenerateFoldAt_iff, hzero, hcubic0, hB1_iff, hB2_iff]
  have huf_iff : HasUnfoldedFoldAt (ex664AltEq K) (z₀, θ₀) ↔
      HasUnfoldedFoldAt (ex664Cubic K) (α₀, θ₀) := by
    simp only [hasUnfoldedFoldAt_iff, hnf_iff, hB3_iff]
  have hpc_iff : IsPotentialCuspPointAt (ex664AltEq K) (z₀, θ₀) ↔
      IsPotentialCuspPointAt (ex664Cubic K) (α₀, θ₀) := by
    simp only [isPotentialCuspPointAt_iff, hzero, hcubic0, hB1_iff, hB2_iff]
  have hnc_iff : HasNondegenerateCuspAt (ex664AltEq K) (z₀, θ₀) ↔
      HasNondegenerateCuspAt (ex664Cubic K) (α₀, θ₀) := by
    simp only [hasNondegenerateCuspAt_iff, hpc_iff, hB4_iff]
  have huc_iff : HasUnfoldedCuspAt (ex664AltEq K) (z₀, θ₀) ↔
      HasUnfoldedCuspAt (ex664Cubic K) (α₀, θ₀) := by
    simp only [hasUnfoldedCuspAt_iff, hnc_iff, hB5_iff]
  have hB1_cub_iff : SatisfiesB1 (ex664Cubic K) (α₀, θ₀) ↔
      ex664CubicDAlpha K (z₀ 0) θ₀ = 0 :=
    ⟨fun h ↦ (ex664Cubic_satisfiesB0_iff K α₀ θ₀).mp h.satisfiesB0,
     fun h ↦ satisfiesB1_of_stateJac_eq_zero_fin1 (by
       rw [ex664Cubic_stateJac_eq]; change ex664CubicDAlpha K (z₀ 0) θ₀ • _ = 0
       rw [h, zero_smul])⟩
  have hcrit_nf : HasNondegenerateFoldAt (ex664Cubic K) (α₀, θ₀) ↔
      ex664CubicDAlpha K (z₀ 0) θ₀ = 0 ∧ ex664CubicDAlpha2 K (z₀ 0) θ₀ ≠ 0 := by
    rw [hasNondegenerateFoldAt_iff, hB1_cub_iff]
    refine ⟨fun ⟨_, ha, h2⟩ ↦ ⟨ha, fun h20 ↦ h2 ((ex664Cubic_conditions_iff K α₀ θ₀ ha).1.mpr
        h20)⟩,
      fun ⟨ha, h2⟩ ↦ ⟨hcubic0, ha, fun h2' ↦ h2 ((ex664Cubic_conditions_iff K α₀ θ₀ ha).1.mp
        h2')⟩⟩
  have hcrit_uf : HasUnfoldedFoldAt (ex664Cubic K) (α₀, θ₀) ↔
      ex664CubicDAlpha K (z₀ 0) θ₀ = 0 ∧ ex664CubicDAlpha2 K (z₀ 0) θ₀ ≠ 0 ∧
        ∃ i : Fin 6, ex664CubicDTheta K (z₀ 0) θ₀ i ≠ 0 := by
    rw [hasUnfoldedFoldAt_iff, hcrit_nf]
    refine ⟨fun ⟨h, hb3⟩ ↦ ⟨h.1, h.2, ?_⟩, fun ⟨ha, h2, hb3⟩ ↦ ⟨⟨ha, h2⟩, ?_⟩⟩
    · rcases satisfiesB3_iff.mp hb3 with ⟨i, hi⟩
      exact ⟨i, (ex664Cubic_conditions_iff K α₀ θ₀ h.1).2.1 i |>.mp hi⟩
    · rcases hb3 with ⟨i, hi⟩
      exact satisfiesB3_iff.mpr ⟨i, (ex664Cubic_conditions_iff K α₀ θ₀ ha).2.1 i |>.mpr hi⟩
  have hcrit_nc : HasNondegenerateCuspAt (ex664Cubic K) (α₀, θ₀) ↔
      ex664CubicDAlpha K (z₀ 0) θ₀ = 0 ∧ ex664CubicDAlpha2 K (z₀ 0) θ₀ = 0 ∧
        ex664CubicDAlpha3 K θ₀ ≠ 0 := by
    rw [hasNondegenerateCuspAt_iff, isPotentialCuspPointAt_iff, hB1_cub_iff]
    constructor
    · rintro ⟨⟨_, ha, hb2⟩, hb4⟩
      have h2 := (ex664Cubic_conditions_iff K α₀ θ₀ ha).1.mp hb2
      have h3 := ((ex664Cubic_conditions_iff K α₀ θ₀ ha).2.2 h2).1.mp hb4
      exact ⟨ha, h2, h3⟩
    · rintro ⟨ha, h2, h3⟩
      have hb2 := (ex664Cubic_conditions_iff K α₀ θ₀ ha).1.mpr h2
      have hb4 := ((ex664Cubic_conditions_iff K α₀ θ₀ ha).2.2 h2).1.mpr h3
      exact ⟨⟨hcubic0, ha, hb2⟩, hb4⟩
  have hcrit_uc : HasUnfoldedCuspAt (ex664Cubic K) (α₀, θ₀) ↔
      ex664CubicDAlpha K (z₀ 0) θ₀ = 0 ∧ ex664CubicDAlpha2 K (z₀ 0) θ₀ = 0 ∧
        ex664CubicDAlpha3 K θ₀ ≠ 0 ∧
        ∃ i j : Fin 6, ex664CubicDAlphaTheta K (z₀ 0) θ₀ i * ex664CubicDTheta K (z₀ 0) θ₀ j -
          ex664CubicDAlphaTheta K (z₀ 0) θ₀ j * ex664CubicDTheta K (z₀ 0) θ₀ i ≠ 0 := by
    rw [hasUnfoldedCuspAt_iff, hcrit_nc]
    refine ⟨fun ⟨h, hb5⟩ ↦ ⟨h.1, h.2.1, h.2.2, ?_⟩,
      fun ⟨ha, h2, h3, hb5⟩ ↦ ⟨⟨ha, h2, h3⟩, ?_⟩⟩
    · rcases satisfiesB5_iff.mp hb5 with ⟨i, j, hij⟩
      exact ⟨i, j, ((ex664Cubic_conditions_iff K α₀ θ₀ h.1).2.2 h.2.1).2 i j |>.mp hij⟩
    · rcases hb5 with ⟨i, j, hij⟩
      exact satisfiesB5_iff.mpr ⟨i, j,
        ((ex664Cubic_conditions_iff K α₀ θ₀ ha).2.2 h2).2 i j |>.mpr hij⟩
  exact ⟨hcubic0, hB0_iff, hB1_iff, hB2_iff, hB3by_iff, hB3_iff, hB4_iff, hB5by_iff, hB5_iff,
    hnf_iff, huf_iff, hpc_iff, hnc_iff, huc_iff, hcrit_nf, hcrit_uf, hcrit_nc, hcrit_uc⟩

end CubicBridge

/-! ## Part 3: Full Reduction of Positive Equilibria and Worked Witnesses -/

section FullReductionAndWitnesses

/-- **Example `\label{ex664}` forward equilibrium reduction**: any positive equilibrium
$(x_0, \kappa_0) \in \mathbb{R}^6_+ \times \mathbb{R}^6_+$ of `ex664Network` maps uniquely to a
solution $(\alpha_0, \mu_0, K, \theta_0)$ with $K = Z x_0 \in \mathbb{R}^2_+$,
$\theta_0 = \Theta(\kappa_0) \in \mathbb{R}^6_+$, $\alpha_0 \in (0, 1)$,
$\mu_0 = \phi(\alpha_0, K, \theta_0) > 0$, `ex664Cubic K (fun _ ↦ α₀, θ₀) = 0`, and exact
equivalence of nondegenerate/unfolded fold and cusp bifurcations between
`stoichRestrictedMap ex664Network x₀` at `(0, k₀)`, `ex664Cubic K` at `(fun _ ↦ α₀, θ₀)`,
and the explicit cubic derivative criteria. -/
theorem ex664_equilibrium_reduction_iff {x₀ k₀ : Fin 6 → ℝ}
    (hx₀ : x₀ ∈ PosOrthant 6) (hk₀ : k₀ ∈ PosOrthant 6)
    (heq : massActionMap ex664Network (x₀, k₀) = 0) :
    let K := ex664Z *ᵥ x₀
    let θ₀ := ex664Theta k₀
    ∃ p : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      p.1 ∈ ex664CS.domain ∧ p.2 ∈ PosOrthant 1 ∧
        equilibriumParam ex664CS ex664G ex664Q p k₀ = x₀ ∧
        (∀ q : (Fin 1 → ℝ) × (Fin 1 → ℝ),
          q.1 ∈ ex664CS.domain → q.2 ∈ PosOrthant 1 →
            equilibriumParam ex664CS ex664G ex664Q q k₀ = x₀ → q = p) ∧
        let a := p.1 0
        K ∈ PosOrthant 2 ∧ θ₀ ∈ PosOrthant 6 ∧ p.2 0 = ex664MuPhi K a θ₀ ∧
        ex664AltEq K (![a, p.2 0], θ₀) = 0 ∧
        ex664Cubic K (p.1, θ₀) = 0 ∧
        (HasNondegenerateFoldAt (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
          ex664CubicDAlpha K a θ₀ = 0 ∧ ex664CubicDAlpha2 K a θ₀ ≠ 0) ∧
        (HasUnfoldedFoldAt (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
          HasNondegenerateFoldAt (stoichRestrictedMap ex664Network x₀) (0, k₀)) ∧
        (HasNondegenerateCuspAt (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
          ex664CubicDAlpha K a θ₀ = 0 ∧ ex664CubicDAlpha2 K a θ₀ = 0 ∧
            ex664CubicDAlpha3 K θ₀ ≠ 0) ∧
        (HasUnfoldedCuspAt (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
          HasNondegenerateCuspAt (stoichRestrictedMap ex664Network x₀) (0, k₀)) := by
  intro K θ₀
  have hbij := equilibriumParam_bijOn networkFactorsOver_ex664 ex664CS (Z := ex664Z) K
    isSolvabilityMatrix_ex664 isSourceKernelMatrix_ex664 isAugGenInverse_ex664 hk₀
  have hx_mem : x₀ ∈ {x ∈ posStoichClass ex664Z K | massActionMap ex664Network (x, k₀) = 0} :=
    ⟨(mem_posStoichClass_iff _ _ _).mpr ⟨hx₀, rfl⟩, heq⟩
  obtain ⟨⟨α₀, μ₀⟩, ⟨⟨hα₀, hμ₀⟩, hzero⟩, hFx⟩ := hbij.2.2 hx_mem
  have ⟨hα₀_0, hα₀_1⟩ := (mem_ex664CS_domain_iff α₀).mp hα₀
  have hK_pos : K ∈ PosOrthant 2 := by
    rw [mem_posOrthant_iff] at hx₀ ⊢
    rw [Fin.forall_fin_two]
    dsimp only [K]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, ex664Z_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero]
    exact ⟨add_pos (hx₀ 4) (hx₀ 5), by linarith [hx₀ 0, hx₀ 1, hx₀ 2, hx₀ 3]⟩
  have hθ_pos : θ₀ ∈ PosOrthant 6 := ex664Theta_mem_posOrthant hk₀
  have hdim : 0 + 2 = 1 + 1 := rfl
  let z₀ := prodFinEquivL 1 1 (α₀, μ₀)
  have hsymm : (prodFinEquivL 1 1).symm z₀ = (α₀, μ₀) :=
    (prodFinEquivL 1 1).symm_apply_apply (α₀, μ₀)
  have hz0 : z₀ 0 = α₀ 0 := prodFinEquivL_apply_castAdd 1 1 (α₀, μ₀) 0
  have hz1 : z₀ 1 = μ₀ 0 := prodFinEquivL_apply_natAdd 1 1 (α₀, μ₀) 0
  have hz₀_alt : z₀ = ![α₀ 0, μ₀ 0] := by ext i; fin_cases i <;> simp [hz0, hz1]
  have halt_zero : ex664AltEq K (z₀, θ₀) = 0 := by
    have hz0_lt0 : 0 < (z₀, k₀).1 0 := by change 0 < z₀ 0; rwa [hz0]
    have hz0_lt1 : (z₀, k₀).1 0 < 1 := by change z₀ 0 < 1; rwa [hz0]
    have hz1_pos : 0 < (z₀, k₀).1 1 := by
      change 0 < z₀ 1; rw [hz1]; exact mem_posOrthant_iff.mp hμ₀ 0
    have h01 := ex664_fSq_prefactor_eq K hdim hz0_lt0 hz0_lt1 hz1_pos hk₀ (p := (z₀, k₀))
    have hfsq0 : altEqMap ex664CS ex664W ex664G ex664Q ex664Z K hdim (z₀, k₀) = 0 :=
      (altEqMap_eq_zero_iff ex664CS ex664W ex664G ex664Q ex664Z K hdim (z₀, k₀)).mpr
        (by rwa [hsymm])
    dsimp only at h01
    rw [hfsq0] at h01
    change ex664AltEq K (z₀, θ₀) = _ at h01
    rw [h01]; ext i; fin_cases i <;> simp
  have hmu_phi : μ₀ 0 = ex664MuPhi K (α₀ 0) θ₀ := by
    have hz0' := congrFun halt_zero 0
    simp only [ex664AltEq_apply, hz₀_alt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at hz0'
    have h1a : 1 - α₀ 0 ≠ 0 := (sub_pos.mpr hα₀_1).ne'
    have h5 : θ₀ 5 ≠ 0 := posOrthant_ne_zero hθ_pos 5
    rw [ex664MuPhi_def, eq_div_iff (mul_ne_zero h5 h1a)]; linarith
  have hbridge := ex664_altEq_fold_cusp_iff hx₀ hk₀ hα₀ hμ₀ hFx hzero
  have hcub := ex664_cubic_fold_cusp_iff K (z₀ := z₀) (by rw [hz0]; exact hα₀_0)
    (by rw [hz0]; exact hα₀_1) hθ_pos (by simpa [hz₀_alt] using halt_zero)
  dsimp only at hcub
  have ha_eq : (fun _ : Fin 1 ↦ z₀ 0) = α₀ := funext fun i ↦ by rw [Fin.eq_zero i, hz0]
  have hcub0 : ex664Cubic K (α₀, θ₀) = 0 := ha_eq ▸ hcub.1
  have hcub0' : ex664Cubic K (fun _ ↦ α₀ 0, θ₀) = 0 :=
    (funext fun i ↦ by rw [Fin.eq_zero i] : α₀ = fun _ ↦ α₀ 0) ▸ hcub0
  have hauto := ex664Cubic_auto_unfolding hK_pos hα₀_0 hα₀_1 hθ_pos hcub0'
  rw [ha_eq, hz0] at hcub
  refine ⟨(α₀, μ₀), hα₀, hμ₀, hFx, ?_, hK_pos, hθ_pos, hmu_phi, by simpa [hz₀_alt] using halt_zero,
      hcub0, ?_, ?_, ?_, ?_⟩
  · rintro ⟨α, μ⟩ hα hμ hFx'
    have hsolv : vecMatPow (ex664CS.toFun α) ex664W = vecMatPow k₀ ex664W :=
      funext fun i ↦ Fin.elim0 i
    have halt : altEqBlockMap ex664CS ex664W ex664G ex664Q ex664Z K ((α, μ), k₀) = 0 :=
      (altEqBlockMap_eq_zero_iff ex664CS ex664W ex664G ex664Q ex664Z K (α, μ) k₀).mpr
        ⟨hsolv, by rw [hFx']⟩
    exact hbij.2.1 ⟨⟨hα, hμ⟩, halt⟩ ⟨⟨hα₀, hμ₀⟩, hzero⟩ (hFx'.trans hFx.symm)
  · exact hbridge.2.2.1.trans (hcub.2.2.2.2.2.2.2.2.2.1.trans hcub.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · constructor
    · exact fun h ↦ (hasUnfoldedFoldAt_iff.mp h).1
    · intro hnf
      have hcub_nf := hcub.2.2.2.2.2.2.2.2.2.1.mp (hbridge.2.2.1.mp hnf)
      have hcub_crit := hcub.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mp hcub_nf
      exact hbridge.2.2.2.1.mpr (hcub.2.2.2.2.2.2.2.2.2.2.1.mpr
        (hcub.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr
          ⟨hcub_crit.1, hcub_crit.2, 1, hauto.1.ne'⟩))
  · exact hbridge.2.2.2.2.2.1.trans
      (hcub.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hcub.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · constructor
    · exact fun h ↦ (hasUnfoldedCuspAt_iff.mp h).1
    · intro hnc
      have hcub_nc := hcub.2.2.2.2.2.2.2.2.2.2.2.2.1.mp (hbridge.2.2.2.2.2.1.mp hnc)
      have hcub_crit := hcub.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mp hcub_nc
      exact hbridge.2.2.2.2.2.2.mpr (hcub.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr
        (hcub.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.mpr
          ⟨hcub_crit.1, hcub_crit.2.1, hcub_crit.2.2, 0, 1, hauto.2.ne'⟩))

/-- **Example `\label{ex664}` reverse cubic-to-equilibrium realization**: any solution
$(\alpha_0, K, \theta_0) \in (0, 1) \times \mathbb{R}^2_+ \times \mathbb{R}^6_+$ of
`ex664Cubic K (fun _ ↦ α₀, θ₀) = 0` lifts uniquely to a positive equilibrium
$(x_0, \kappa_0)$ of `ex664Network` on $S_K$ with exact fold and cusp criteria on
`stoichRestrictedMap ex664Network x₀`. -/
theorem ex664_posEquilibrium_to_cubic {K : Fin 2 → ℝ} (hK : K ∈ PosOrthant 2)
    {α₀ : ℝ} (hα₀_0 : 0 < α₀) (hα₀_1 : α₀ < 1) {θ₀ : Fin 6 → ℝ} (hθ₀ : θ₀ ∈ PosOrthant 6)
    (hzero : ex664Cubic K (fun _ ↦ α₀, θ₀) = 0) :
    let αv : Fin 1 → ℝ := fun _ ↦ α₀
    let μv : Fin 1 → ℝ := fun _ ↦ ex664MuPhi K α₀ θ₀
    let k₀ := ex664ThetaInv θ₀
    let x₀ := equilibriumParam ex664CS ex664G ex664Q (αv, μv) k₀
    k₀ ∈ PosOrthant 6 ∧ x₀ ∈ PosOrthant 6 ∧ ex664Z *ᵥ x₀ = K ∧
      massActionMap ex664Network (x₀, k₀) = 0 ∧
      (HasNondegenerateFoldAt (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
        ex664CubicDAlpha K α₀ θ₀ = 0 ∧ ex664CubicDAlpha2 K α₀ θ₀ ≠ 0) ∧
      (HasUnfoldedFoldAt (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
        ex664CubicDAlpha K α₀ θ₀ = 0 ∧ ex664CubicDAlpha2 K α₀ θ₀ ≠ 0) ∧
      (HasNondegenerateCuspAt (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
        ex664CubicDAlpha K α₀ θ₀ = 0 ∧ ex664CubicDAlpha2 K α₀ θ₀ = 0 ∧
          ex664CubicDAlpha3 K θ₀ ≠ 0) ∧
      (HasUnfoldedCuspAt (stoichRestrictedMap ex664Network x₀) (0, k₀) ↔
        ex664CubicDAlpha K α₀ θ₀ = 0 ∧ ex664CubicDAlpha2 K α₀ θ₀ = 0 ∧
          ex664CubicDAlpha3 K θ₀ ≠ 0) := by
  intro αv μv k₀ x₀
  have hk₀ : k₀ ∈ PosOrthant 6 := ex664ThetaInv_mem_posOrthant hθ₀
  have hmu_alt := ex664_mu_pos_of_cubic_eq_zero hK hα₀_0 hα₀_1 hθ₀ hzero
  have hαv : αv ∈ ex664CS.domain := (mem_ex664CS_domain_iff αv).mpr ⟨hα₀_0, hα₀_1⟩
  have hμv : μv ∈ PosOrthant 1 := mem_posOrthant_iff.mpr fun _ ↦ hmu_alt.1
  have hx₀ : x₀ ∈ PosOrthant 6 := equilibriumParam_mem_posOrthant ex664CS ex664G ex664Q hαv hμv hk₀
  have hdim : 0 + 2 = 1 + 1 := rfl
  let z₀ := prodFinEquivL 1 1 (αv, μv)
  have hsymm : (prodFinEquivL 1 1).symm z₀ = (αv, μv) :=
    (prodFinEquivL 1 1).symm_apply_apply (αv, μv)
  have hz0 : z₀ 0 = α₀ := prodFinEquivL_apply_castAdd 1 1 (αv, μv) 0
  have hz1 : z₀ 1 = ex664MuPhi K α₀ θ₀ := prodFinEquivL_apply_natAdd 1 1 (αv, μv) 0
  have hz₀_eq : z₀ = ![α₀, ex664MuPhi K α₀ θ₀] := by ext i; fin_cases i <;> simp [hz0, hz1]
  have hθ_eq : ex664Theta k₀ = θ₀ := ex664Theta_right_inv hθ₀
  have hz0_lt0 : 0 < z₀ 0 := by rw [hz0]; exact hα₀_0
  have hz0_lt1 : z₀ 0 < 1 := by rw [hz0]; exact hα₀_1
  have hz1_pos : 0 < z₀ 1 := by rw [hz1]; exact hmu_alt.1
  have hpref := ex664_fSq_prefactor_eq K hdim hz0_lt0 hz0_lt1 hz1_pos hk₀ (p := (z₀, k₀))
  have hfsq0 : altEqMap ex664CS ex664W ex664G ex664Q ex664Z K hdim (z₀, k₀) = 0 := by
    have hpeq : ex664AltEq K (z₀, ex664Theta k₀) = 0 := by
      rw [hz₀_eq, hθ_eq]; exact hmu_alt.2
    rw [hpeq] at hpref
    have h0 := congrFun hpref 0; have h1 := congrFun hpref 1
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext i; fin_cases i
    · exact (mul_eq_zero.mp h0.symm).resolve_left (sub_pos.mpr hz0_lt1).ne'
    · exact (mul_eq_zero.mp h1.symm).resolve_left hz0_lt0.ne'
  have hzero_blk : altEqBlockMap ex664CS ex664W ex664G ex664Q ex664Z K ((αv, μv), k₀) = 0 := by
    have h := (altEqMap_eq_zero_iff ex664CS ex664W ex664G ex664Q ex664Z K hdim (z₀, k₀)).mp hfsq0
    rwa [hsymm] at h
  have hZx : ex664Z *ᵥ x₀ = K := by
    have h := (altEqBlockMap_eq_zero_iff ex664CS ex664W ex664G ex664Q ex664Z K (αv, μv) k₀).mp
      hzero_blk
    exact h.2
  have hmap := equilibriumParam_mapsTo_equilibria networkFactorsOver_ex664 ex664CS K
    isSolvabilityMatrix_ex664 isSourceKernelMatrix_ex664 isAugGenInverse_ex664 hk₀
    ⟨⟨hαv, hμv⟩, hzero_blk⟩
  obtain ⟨⟨α₁, μ₁⟩, hα₁, hμ₁, hFx₁, huniq, -, -, -, -, -, hnf, huf, hnc, huc⟩ :=
    ex664_equilibrium_reduction_iff hx₀ hk₀ hmap.2
  have heqp : (αv, μv) = (α₁, μ₁) := huniq (αv, μv) hαv hμv rfl
  have hα_val : (α₁, μ₁).1 0 = α₀ := by
    simpa [αv] using congrFun (congrArg Prod.fst heqp).symm 0
  rw [hZx, hθ_eq, hα_val] at hnf hnc
  exact ⟨hk₀, hx₀, hZx, hmap.2, hnf, huf.trans hnf, hnc, huc.trans hnc⟩

/-- Concrete unfolded cusp bifurcation witness for Example `\label{ex664}` at
$\alpha_0 = 1/2$, $K = (1, 1)$, $\theta_0 = (36/5, 9/5, 1, 1, 1/9, 256/45)$, giving
$f(\alpha) = (1 - 2\alpha)^3$, $\kappa_0 = (5/36, 5/9, 1, 9, 9, 45/256)$, and
$x_0 = (9/16, 9/32, 5/64, 5/64, 1/9, 8/9)$. -/
theorem ex664_unfolded_cusp_witness :
    let x₀ : Fin 6 → ℝ := ![9 / 16, 9 / 32, 5 / 64, 5 / 64, 1 / 9, 8 / 9]
    let k₀ : Fin 6 → ℝ := ![5 / 36, 5 / 9, 1, 9, 9, 45 / 256]
    x₀ ∈ PosOrthant 6 ∧ k₀ ∈ PosOrthant 6 ∧
      ex664Z *ᵥ x₀ = ![1, 1] ∧ massActionMap ex664Network (x₀, k₀) = 0 ∧
      HasUnfoldedCuspAt (stoichRestrictedMap ex664Network x₀) (0, k₀) := by
  intro x₀ k₀
  let K : Fin 2 → ℝ := ![1, 1]
  let α₀ : ℝ := 1 / 2
  let θ₀ : Fin 6 → ℝ := ![36 / 5, 9 / 5, 1, 1, 1 / 9, 256 / 45]
  have hK : K ∈ PosOrthant 2 := by rw [mem_posOrthant_iff]; intro i; fin_cases i <;> norm_num [K]
  have hθ₀ : θ₀ ∈ PosOrthant 6 := by rw [mem_posOrthant_iff]; intro i; fin_cases i <;> norm_num [θ₀]
  have hcub0 : ex664Cubic K (fun _ ↦ α₀, θ₀) = 0 := by
    ext i; rw [Fin.eq_zero i]
    simp [ex664Cubic_apply, ex664P3_def, ex664P2_def, ex664P1_def, ex664P0_def, K, α₀, θ₀]
    norm_num
  have hpos := ex664_posEquilibrium_to_cubic hK (by norm_num : (0 : ℝ) < α₀)
    (by norm_num : α₀ < 1) hθ₀ hcub0
  dsimp only at hpos
  have hk_eq : ex664ThetaInv θ₀ = k₀ := by
    ext i; fin_cases i <;> simp [ex664ThetaInv_apply, θ₀, k₀]
  have hmu_eq : ex664MuPhi K α₀ θ₀ = 5 / 32 := by
    simp [ex664MuPhi_def, K, α₀, θ₀]; norm_num
  have hmu_pos : 0 < ex664MuPhi K α₀ θ₀ := by rw [hmu_eq]; norm_num
  have hx_eq : equilibriumParam ex664CS ex664G ex664Q
      (fun _ ↦ α₀, fun _ ↦ ex664MuPhi K α₀ θ₀) (ex664ThetaInv θ₀) = x₀ := by
    rw [ex664_equilibriumParam_coords ((mem_ex664CS_domain_iff _).mpr
        ⟨by norm_num [α₀], by norm_num [α₀]⟩)
      (mem_posOrthant_iff.mpr fun _ ↦ hmu_pos)
      (ex664ThetaInv_mem_posOrthant hθ₀), hk_eq, hmu_eq]
    ext i; fin_cases i <;> simp [α₀, k₀, x₀] <;> norm_num
  rw [hx_eq, hk_eq] at hpos
  refine ⟨hpos.2.1, hpos.1, hpos.2.2.1, hpos.2.2.2.1, hpos.2.2.2.2.2.2.2.mpr ⟨?_, ?_, ?_⟩⟩
  · simp [ex664CubicDAlpha_def, ex664P3_def, ex664P2_def, ex664P1_def, K, α₀, θ₀]; norm_num
  · simp [ex664CubicDAlpha2_def, ex664P3_def, ex664P2_def, K, α₀, θ₀]; norm_num
  · simp [ex664CubicDAlpha3_def, ex664P3_def, K, θ₀]; norm_num

/-- Concrete unfolded fold bifurcation witness for Example `\label{ex664}` at
$\alpha_0 = 1/2$, $K = (1, 1)$, $\theta_0 = (54/5, 36/5, 1, 1, 1/9, 544/45)$, giving
$f(\alpha) = (1 - 2\alpha)^2 (1 - 3\alpha)$, $\kappa_0 = (5/54, 5/36, 1, 9, 9, 45/544)$, and
$x_0 = (27/68, 9/17, 5/136, 5/136, 1/9, 8/9)$. -/
theorem ex664_unfolded_fold_witness :
    let x₀ : Fin 6 → ℝ := ![27 / 68, 9 / 17, 5 / 136, 5 / 136, 1 / 9, 8 / 9]
    let k₀ : Fin 6 → ℝ := ![5 / 54, 5 / 36, 1, 9, 9, 45 / 544]
    x₀ ∈ PosOrthant 6 ∧ k₀ ∈ PosOrthant 6 ∧
      ex664Z *ᵥ x₀ = ![1, 1] ∧ massActionMap ex664Network (x₀, k₀) = 0 ∧
      HasUnfoldedFoldAt (stoichRestrictedMap ex664Network x₀) (0, k₀) := by
  intro x₀ k₀
  let K : Fin 2 → ℝ := ![1, 1]
  let α₀ : ℝ := 1 / 2
  let θ₀ : Fin 6 → ℝ := ![54 / 5, 36 / 5, 1, 1, 1 / 9, 544 / 45]
  have hK : K ∈ PosOrthant 2 := by rw [mem_posOrthant_iff]; intro i; fin_cases i <;> norm_num [K]
  have hθ₀ : θ₀ ∈ PosOrthant 6 := by rw [mem_posOrthant_iff]; intro i; fin_cases i <;> norm_num [θ₀]
  have hcub0 : ex664Cubic K (fun _ ↦ α₀, θ₀) = 0 := by
    ext i; rw [Fin.eq_zero i]
    simp [ex664Cubic_apply, ex664P3_def, ex664P2_def, ex664P1_def, ex664P0_def, K, α₀, θ₀]
    norm_num
  have hpos := ex664_posEquilibrium_to_cubic hK (by norm_num : (0 : ℝ) < α₀)
    (by norm_num : α₀ < 1) hθ₀ hcub0
  dsimp only at hpos
  have hk_eq : ex664ThetaInv θ₀ = k₀ := by
    ext i; fin_cases i <;> simp [ex664ThetaInv_apply, θ₀, k₀]
  have hmu_eq : ex664MuPhi K α₀ θ₀ = 5 / 68 := by
    simp [ex664MuPhi_def, K, α₀, θ₀]; norm_num
  have hmu_pos : 0 < ex664MuPhi K α₀ θ₀ := by rw [hmu_eq]; norm_num
  have hx_eq : equilibriumParam ex664CS ex664G ex664Q
      (fun _ ↦ α₀, fun _ ↦ ex664MuPhi K α₀ θ₀) (ex664ThetaInv θ₀) = x₀ := by
    rw [ex664_equilibriumParam_coords ((mem_ex664CS_domain_iff _).mpr
        ⟨by norm_num [α₀], by norm_num [α₀]⟩)
      (mem_posOrthant_iff.mpr fun _ ↦ hmu_pos)
      (ex664ThetaInv_mem_posOrthant hθ₀), hk_eq, hmu_eq]
    ext i; fin_cases i <;> simp [α₀, k₀, x₀] <;> norm_num
  rw [hx_eq, hk_eq] at hpos
  refine ⟨hpos.2.1, hpos.1, hpos.2.2.1, hpos.2.2.2.1, hpos.2.2.2.2.2.1.mpr ⟨?_, ?_⟩⟩
  · simp [ex664CubicDAlpha_def, ex664P3_def, ex664P2_def, ex664P1_def, K, α₀, θ₀]; norm_num
  · simp [ex664CubicDAlpha2_def, ex664P3_def, ex664P2_def, K, α₀, θ₀]; norm_num

end FullReductionAndWitnesses

end Papers.arxiv_2609_07265
