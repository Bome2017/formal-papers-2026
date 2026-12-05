module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Boarotto, "Strong Legendre
   regularity and short-time analysis of abnormal curves", arXiv:2610.10813,
   https://arxiv.org/abs/2610.10813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_10813.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Simplices, Directional Derivatives, and Coordinate Volterra Expansions (`arXiv:2610.10813`)

Formalization of standard iterated simplices and Fubini/norm estimates, directional vector-field
action `vfApply`, and coordinate Volterra
expansions up to order 2, using standard Lean axioms.

## Source correspondence

* `Legendre_paper.tex`: Section 2.1.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open Filter Function MeasureTheory Set
open scoped ContDiff Manifold NNReal Topology

public section

section Helpers

private lemma contDiffOn_fderiv_of_isOpen {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} {f : F → G}
    {U : Set F} (hU : IsOpen U) (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) :
    ContDiffOn ℝ n (fderiv ℝ f) U := by
  have hf' : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f U := by exact_mod_cast hf
  exact hf'.fderiv_of_isOpen hU le_rfl

private lemma continuousOn_fderiv_of_contDiffOn {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G}
    {U : Set F} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (fderiv ℝ f) U :=
  (contDiffOn_fderiv_of_isOpen (n := 0) hU hf).continuousOn

private lemma clm_intervalIntegrable_comp {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {g : ℝ → F} {a b : ℝ} (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun τ ↦ L (g τ)) volume a b :=
  ⟨L.integrable_comp hg.1, L.integrable_comp hg.2⟩

end Helpers

/-! ### 1. Standard simplices and iterated simplex integrals -/

section Simplices

/-- The 2-simplex `Σ₂(t) = {(τ₂, τ₁) ∈ ℝ² | 0 ≤ τ₂ ≤ τ₁ ≤ t}`. -/
def simplex2 (t : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ t}

lemma simplex2_def (t : ℝ) :
    simplex2 t = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ t} := by rfl

@[simp, grind =]
lemma mem_simplex2 (t τ₂ τ₁ : ℝ) :
    (τ₂, τ₁) ∈ simplex2 t ↔ 0 ≤ τ₂ ∧ τ₂ ≤ τ₁ ∧ τ₁ ≤ t := by
  simp only [simplex2_def, mem_ofPred_eq]

/-- The 3-simplex `Σ₃(t) = {(τ₃, τ₂, τ₁) ∈ ℝ³ | 0 ≤ τ₃ ≤ τ₂ ≤ τ₁ ≤ t}`. -/
def simplex3 (t : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ t}

lemma simplex3_def (t : ℝ) :
    simplex3 t = {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ t} := by rfl

@[simp, grind =]
lemma mem_simplex3 (t τ₃ τ₂ τ₁ : ℝ) :
    (τ₃, τ₂, τ₁) ∈ simplex3 t ↔ 0 ≤ τ₃ ∧ τ₃ ≤ τ₂ ∧ τ₂ ≤ τ₁ ∧ τ₁ ≤ t := by
  simp only [simplex3_def, mem_ofPred_eq]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Iterated integral over `Σ₂(t)`: `∫ τ₁ in 0..t, ∫ τ₂ in 0..τ₁, f τ₂ τ₁`, matching the
right-chronological orientation where `τ₂` is the innermost variable. -/
def simplex2Integral (t : ℝ) (f : ℝ → ℝ → F) : F :=
  ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..τ₁, f τ₂ τ₁

lemma simplex2Integral_def (t : ℝ) (f : ℝ → ℝ → F) :
    simplex2Integral t f = ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..τ₁, f τ₂ τ₁ := by rfl

@[simp, grind =]
lemma simplex2Integral_apply (t : ℝ) (f : ℝ → ℝ → F) :
    simplex2Integral t f = ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..τ₁, f τ₂ τ₁ := by rfl

/-- Iterated integral over `Σ₃(t)`:
`∫ τ₁ in 0..t, ∫ τ₂ in 0..τ₁, ∫ τ₃ in 0..τ₂, f τ₃ τ₂ τ₁`. -/
def simplex3Integral (t : ℝ) (f : ℝ → ℝ → ℝ → F) : F :=
  ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..τ₁, ∫ τ₃ in (0 : ℝ)..τ₂, f τ₃ τ₂ τ₁

lemma simplex3Integral_def (t : ℝ) (f : ℝ → ℝ → ℝ → F) :
    simplex3Integral t f =
      ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..τ₁, ∫ τ₃ in (0 : ℝ)..τ₂, f τ₃ τ₂ τ₁ := by rfl

@[simp, grind =]
lemma simplex3Integral_apply (t : ℝ) (f : ℝ → ℝ → ℝ → F) :
    simplex3Integral t f =
      ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..τ₁, ∫ τ₃ in (0 : ℝ)..τ₂, f τ₃ τ₂ τ₁ := by rfl

lemma simplex2Integral_add {t : ℝ} {f g : ℝ → ℝ → F}
    (hf : IntervalIntegrable (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, f τ₂ τ₁) volume 0 t)
    (hg : IntervalIntegrable (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, g τ₂ τ₁) volume 0 t)
    (h_inner : ∀ τ₁ ∈ uIoc 0 t,
      IntervalIntegrable (fun τ₂ ↦ f τ₂ τ₁) volume 0 τ₁ ∧
      IntervalIntegrable (fun τ₂ ↦ g τ₂ τ₁) volume 0 τ₁) :
    simplex2Integral t (fun τ₂ τ₁ ↦ f τ₂ τ₁ + g τ₂ τ₁) =
      simplex2Integral t f + simplex2Integral t g := by
  simp only [simplex2Integral_apply]
  rw [← intervalIntegral.integral_add hf hg]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with τ₁ hτ₁
  exact intervalIntegral.integral_add (h_inner τ₁ hτ₁).1 (h_inner τ₁ hτ₁).2

lemma simplex2Integral_const_smul (t : ℝ) (c : ℝ) (f : ℝ → ℝ → F) :
    simplex2Integral t (fun τ₂ τ₁ ↦ c • f τ₂ τ₁) = c • simplex2Integral t f := by
  simp only [simplex2Integral_apply, intervalIntegral.integral_smul]

/-- **Fubini swap on `Σ₂(t)`**: under joint integrability on `[0, t] × [0, t]`,
`∫_{τ₁=0}^t ∫_{τ₂=0}^{τ₁} f τ₂ τ₁ = ∫_{τ₂=0}^t ∫_{τ₁=τ₂}^t f τ₂ τ₁`. -/
theorem simplex2Integral_swap {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ → F}
    (hf : IntegrableOn (Function.uncurry f) (Icc 0 t ×ˢ Icc 0 t)) :
    simplex2Integral t f = ∫ τ₂ in (0 : ℝ)..t, ∫ τ₁ in τ₂..t, f τ₂ τ₁ := by
  rw [simplex2Integral_apply, intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le ht]
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) t)
  let g : ℝ → ℝ → F := fun τ₁ τ₂ ↦ if τ₂ ≤ τ₁ then f τ₂ τ₁ else 0
  have hg_eq_ind : Function.uncurry g =
      {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ f p.2 p.1) := by
    ext ⟨τ₁, τ₂⟩
    simp [g, Set.indicator]
  have hf_ioc : IntegrableOn (fun p : ℝ × ℝ ↦ f p.2 p.1) (Ioc 0 t ×ˢ Ioc 0 t) := by
    have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
      Measure.measurePreserving_swap
    have hpre : Prod.swap ⁻¹' (Icc 0 t ×ˢ Icc 0 t) = Icc 0 t ×ˢ Icc 0 t := by
      ext ⟨a, b⟩; simp [and_comm]
    have hmpr := hmp.restrict_preimage (s := Icc 0 t ×ˢ Icc 0 t)
      (measurableSet_Icc.prod measurableSet_Icc)
    rw [hpre] at hmpr
    have hsw : IntegrableOn (fun p : ℝ × ℝ ↦ f p.2 p.1) (Icc 0 t ×ˢ Icc 0 t) :=
      hmpr.integrable_comp_of_integrable hf
    exact hsw.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hg_int : Integrable (Function.uncurry g) (μ.prod μ) := by
    rw [hg_eq_ind, show μ.prod μ = volume.restrict (Ioc 0 t ×ˢ Ioc 0 t) from
      Measure.prod_restrict (Ioc 0 t) (Ioc 0 t)]
    exact hf_ioc.indicator (measurableSet_le measurable_snd measurable_fst)
  have hswap := MeasureTheory.integral_integral_swap hg_int
  have hlhs : (∫ τ₁ in Ioc 0 t, ∫ τ₂ in (0 : ℝ)..τ₁, f τ₂ τ₁) = ∫ τ₁, ∫ τ₂, g τ₁ τ₂ ∂μ ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun τ₁ hτ₁ ↦ ?_
    rw [intervalIntegral.integral_of_le hτ₁.1.le]
    have h_ind : (fun τ₂ ↦ g τ₁ τ₂) = (Iic τ₁).indicator (fun τ₂ ↦ f τ₂ τ₁) := by
      ext τ₂; simp [g, Set.indicator]
    rw [h_ind, MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    have hinter : Iic τ₁ ∩ Ioc 0 t = Ioc 0 τ₁ := by
      ext τ₂; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hτ₁.2⟩⟩
    rw [hinter]
  have hrhs : (∫ τ₂ in Ioc 0 t, ∫ τ₁ in τ₂..t, f τ₂ τ₁) = ∫ τ₂, ∫ τ₁, g τ₁ τ₂ ∂μ ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun τ₂ hτ₂ ↦ ?_
    rw [intervalIntegral.integral_of_le hτ₂.2]
    have h_ind : (fun τ₁ ↦ g τ₁ τ₂) = (Ici τ₂).indicator (fun τ₁ ↦ f τ₂ τ₁) := by
      ext τ₁; simp [g, Set.indicator]
    rw [h_ind, MeasureTheory.integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici]
    have hinter : Ici τ₂ ∩ Ioc 0 t = Icc τ₂ t := by
      ext τ₁; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hτ₂.1.trans_le h1, h2⟩⟩
    rw [hinter, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact hlhs.trans (hswap.trans hrhs.symm)

/-- Triangle norm bound for `simplex2Integral`. -/
theorem norm_simplex2Integral_le {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ → F}
    (hf_outer : IntervalIntegrable (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, f τ₂ τ₁) volume 0 t)
    (hf_norm : IntervalIntegrable (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, ‖f τ₂ τ₁‖) volume 0 t) :
    ‖simplex2Integral t f‖ ≤ ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..τ₁, ‖f τ₂ τ₁‖ := by
  rw [simplex2Integral_apply]
  refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
  refine intervalIntegral.integral_mono_ae_restrict ht hf_outer.norm hf_norm ?_
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ₁ hτ₁
  exact intervalIntegral.norm_integral_le_integral_norm hτ₁.1.le

/-- Cube norm bound for `simplex2Integral`. -/
theorem norm_simplex2Integral_le_cube {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ → F}
    (hf_outer : IntervalIntegrable (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, f τ₂ τ₁) volume 0 t)
    (hf_norm : IntervalIntegrable (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, ‖f τ₂ τ₁‖) volume 0 t)
    (hf_cube : IntervalIntegrable (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..t, ‖f τ₂ τ₁‖) volume 0 t)
    (hf_slice : ∀ τ₁ ∈ Ioc 0 t, IntervalIntegrable (fun τ₂ ↦ ‖f τ₂ τ₁‖) volume 0 t) :
    ‖simplex2Integral t f‖ ≤ ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..t, ‖f τ₂ τ₁‖ := by
  refine (norm_simplex2Integral_le ht hf_outer hf_norm).trans ?_
  refine intervalIntegral.integral_mono_ae_restrict ht hf_norm hf_cube ?_
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ₁ hτ₁
  exact intervalIntegral.integral_mono_interval le_rfl hτ₁.1.le
    hτ₁.2 (Eventually.of_forall fun _ ↦ norm_nonneg _) (hf_slice τ₁ hτ₁)

/-- Triangle norm bound for `simplex3Integral`. -/
theorem norm_simplex3Integral_le {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ → ℝ → F}
    (hf_outer : IntervalIntegrable
      (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, ∫ τ₃ in (0 : ℝ)..τ₂, f τ₃ τ₂ τ₁) volume 0 t)
    (hf_mid : IntervalIntegrable
      (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, ‖∫ τ₃ in (0 : ℝ)..τ₂, f τ₃ τ₂ τ₁‖) volume 0 t)
    (hf_norm : IntervalIntegrable
      (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, ∫ τ₃ in (0 : ℝ)..τ₂, ‖f τ₃ τ₂ τ₁‖) volume 0 t)
    (hf_inner_int : ∀ τ₁ ∈ Ioc 0 t,
      IntervalIntegrable (fun τ₂ ↦ ∫ τ₃ in (0 : ℝ)..τ₂, f τ₃ τ₂ τ₁) volume 0 τ₁ ∧
      IntervalIntegrable (fun τ₂ ↦ ∫ τ₃ in (0 : ℝ)..τ₂, ‖f τ₃ τ₂ τ₁‖) volume 0 τ₁) :
    ‖simplex3Integral t f‖ ≤
      ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..τ₁, ∫ τ₃ in (0 : ℝ)..τ₂, ‖f τ₃ τ₂ τ₁‖ := by
  rw [simplex3Integral_apply]
  refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
  refine (intervalIntegral.integral_mono_ae_restrict ht hf_outer.norm hf_mid ?_).trans
    (intervalIntegral.integral_mono_ae_restrict ht hf_mid hf_norm ?_)
  · rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ₁ hτ₁
    exact intervalIntegral.norm_integral_le_integral_norm hτ₁.1.le
  · rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ₁ hτ₁
    refine intervalIntegral.integral_mono_ae_restrict hτ₁.1.le (hf_inner_int τ₁ hτ₁).1.norm
      (hf_inner_int τ₁ hτ₁).2 ?_
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ₂ hτ₂
    exact intervalIntegral.norm_integral_le_integral_norm hτ₂.1.le

/-- Cube norm bound for `simplex3Integral`. -/
theorem norm_simplex3Integral_le_cube {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ → ℝ → F}
    (hf_outer : IntervalIntegrable
      (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, ∫ τ₃ in (0 : ℝ)..τ₂, f τ₃ τ₂ τ₁) volume 0 t)
    (hf_mid : IntervalIntegrable
      (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, ‖∫ τ₃ in (0 : ℝ)..τ₂, f τ₃ τ₂ τ₁‖) volume 0 t)
    (hf_norm : IntervalIntegrable
      (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, ∫ τ₃ in (0 : ℝ)..τ₂, ‖f τ₃ τ₂ τ₁‖) volume 0 t)
    (hf_cube : IntervalIntegrable
      (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..t, ∫ τ₃ in (0 : ℝ)..t, ‖f τ₃ τ₂ τ₁‖) volume 0 t)
    (hf_inner_int : ∀ τ₁ ∈ Ioc 0 t,
      IntervalIntegrable (fun τ₂ ↦ ∫ τ₃ in (0 : ℝ)..τ₂, f τ₃ τ₂ τ₁) volume 0 τ₁ ∧
      IntervalIntegrable (fun τ₂ ↦ ∫ τ₃ in (0 : ℝ)..τ₂, ‖f τ₃ τ₂ τ₁‖) volume 0 τ₁ ∧
      IntervalIntegrable (fun τ₂ ↦ ∫ τ₃ in (0 : ℝ)..t, ‖f τ₃ τ₂ τ₁‖) volume 0 t)
    (hf_slice3 : ∀ τ₁ ∈ Ioc 0 t, ∀ τ₂ ∈ Ioc 0 t,
      IntervalIntegrable (fun τ₃ ↦ ‖f τ₃ τ₂ τ₁‖) volume 0 t) :
    ‖simplex3Integral t f‖ ≤
      ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..t, ∫ τ₃ in (0 : ℝ)..t, ‖f τ₃ τ₂ τ₁‖ := by
  refine (norm_simplex3Integral_le ht hf_outer hf_mid hf_norm
    (fun τ₁ hτ₁ ↦ ⟨(hf_inner_int τ₁ hτ₁).1, (hf_inner_int τ₁ hτ₁).2.1⟩)).trans ?_
  refine intervalIntegral.integral_mono_ae_restrict ht hf_norm hf_cube ?_
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ₁ hτ₁
  refine (intervalIntegral.integral_mono_ae_restrict hτ₁.1.le (hf_inner_int τ₁ hτ₁).2.1
    ((hf_inner_int τ₁ hτ₁).2.2.mono_set (by
      rw [uIcc_of_le hτ₁.1.le, uIcc_of_le ht]
      exact Icc_subset_Icc_right hτ₁.2)) ?_).trans ?_
  · rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ₂ hτ₂
    exact intervalIntegral.integral_mono_interval le_rfl
      hτ₂.1.le (hτ₂.2.trans hτ₁.2) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hf_slice3 τ₁ hτ₁ τ₂ ⟨hτ₂.1, hτ₂.2.trans hτ₁.2⟩)
  · exact intervalIntegral.integral_mono_interval le_rfl hτ₁.1.le hτ₁.2
      (Eventually.of_forall fun _ ↦ intervalIntegral.integral_nonneg ht fun _ _ ↦ norm_nonneg _)
      (hf_inner_int τ₁ hτ₁).2.2

end Simplices

/-! ### 2. Directional derivative `vfApply` and coordinate Volterra expansions -/

section VolterraExpansions

section VfApplyDefs

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Directional derivative `(g f)(x) = Df(x)(g(x))` of a map `f : F → G` along `g : F → F`. -/
def vfApply (g : F → F) (f : F → G) (x : F) : G :=
  fderiv ℝ f x (g x)

lemma vfApply_def (g : F → F) (f : F → G) :
    vfApply g f = fun x ↦ fderiv ℝ f x (g x) := by rfl

@[grind =]
lemma vfApply_apply (g : F → F) (f : F → G) (x : F) :
    vfApply g f x = fderiv ℝ f x (g x) := by rfl

@[simp]
lemma vfApply_add_left (g₁ g₂ : F → F) (f : F → G) (x : F) :
    vfApply (fun y ↦ g₁ y + g₂ y) f x = vfApply g₁ f x + vfApply g₂ f x := by
  simp [vfApply, map_add]

@[simp]
lemma vfApply_smul_left (c : F → ℝ) (g : F → F) (f : F → G) (x : F) :
    vfApply (fun y ↦ c y • g y) f x = c x • vfApply g f x := by
  simp [vfApply, map_smul]

lemma vfApply_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → F → F) (f : F → G)
    (x : F) :
    vfApply (fun y ↦ ∑ i ∈ s, c i • g i y) f x = ∑ i ∈ s, c i • vfApply (g i) f x := by
  simp [vfApply, map_sum, map_smul]

@[simp]
lemma vfApply_clm (L : F →L[ℝ] G) (g : F → F) (x : F) :
    vfApply g L x = L (g x) := by
  simp [vfApply, L.fderiv]

@[simp]
lemma vfApply_id (g : F → F) (x : F) :
    vfApply g id x = g x := by
  simp [vfApply]

lemma vfApply_sub_eq_lieBracket {f : F → G} {g₁ g₂ : F → F} {x : F}
    (hf : ContDiffAt ℝ 2 f x) (hg₁ : DifferentiableAt ℝ g₁ x) (hg₂ : DifferentiableAt ℝ g₂ x) :
    vfApply g₁ (vfApply g₂ f) x - vfApply g₂ (vfApply g₁ f) x =
      vfApply (VectorField.lieBracket ℝ g₁ g₂) f x := by
  simp only [vfApply]
  exact (VectorField.fderiv_apply_lieBracket hf (by simp) hg₁ hg₂).symm

lemma contDiffOn_vfApply {U : Set F} (hU : IsOpen U) {n : ℕ} {g : F → F} {f : F → G}
    (hg : ContDiffOn ℝ n g U) (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) :
    ContDiffOn ℝ n (vfApply g f) U := by
  have hfd : ContDiffOn ℝ n (fderiv ℝ f) U := contDiffOn_fderiv_of_isOpen hU hf
  simpa only [vfApply_def] using hfd.clm_apply hg

end VfApplyDefs

section VolterraProofs

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace F] in
private lemma continuousOn_of_eq_add_intervalIntegral {t : ℝ} (ht : 0 ≤ t) {y : ℝ → F} {y₀ : F}
    {h : ℝ → F} (hh_int : IntegrableOn h (Icc 0 t))
    (hy_sol : ∀ s ∈ Icc 0 t, y s = y₀ + ∫ τ in (0 : ℝ)..s, h τ) :
    ContinuousOn y (Icc 0 t) := by
  have hcont := (intervalIntegral.continuousOn_primitive_interval
    (uIcc_of_le ht ▸ hh_int)).const_add y₀
  rw [uIcc_of_le ht] at hcont
  exact hcont.congr fun s hs ↦ hy_sol s hs

/-- **Order-0 Volterra (FTC) identity**: for an integral trajectory `y s = y₀ + ∫₀^s Z τ (y τ)`
staying in an open set `U`, `f (y s) - f y₀ = ∫₀^s vfApply (Z τ) f (y τ)` for `C¹` `f`. -/
theorem volterra_expansion_zero {t : ℝ} (ht : 0 ≤ t) {U : Set F} (hU : IsOpen U) {Z : ℝ → F → F}
    {y : ℝ → F} {y₀ : F} (hy_mem : ∀ τ ∈ Icc 0 t, y τ ∈ U)
    (hZy_int : IntegrableOn (fun τ ↦ Z τ (y τ)) (Icc 0 t))
    (hy_sol : ∀ s ∈ Icc 0 t, y s = y₀ + ∫ τ in (0 : ℝ)..s, Z τ (y τ))
    {f : F → G} (hf : ContDiffOn ℝ 1 f U) {s : ℝ} (hs : s ∈ Icc 0 t) :
    f (y s) - f y₀ = ∫ τ in (0 : ℝ)..s, vfApply (Z τ) f (y τ) := by
  have hy0 : y 0 = y₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hy_sol 0 (left_mem_Icc.mpr ht)
  have hy_cont := continuousOn_of_eq_add_intervalIntegral ht hZy_int hy_sol
  have hy_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := y) ht hZy_int).mpr fun r hr ↦ by rw [hy0]; exact hy_sol r hr
  have hf_at : ∀ x ∈ y '' uIcc 0 t, ContDiffAt ℝ 1 f x := by
    rintro _ ⟨τ, hτ, rfl⟩
    rw [uIcc_of_le ht] at hτ
    exact hf.contDiffAt (hU.mem_nhds (hy_mem τ hτ))
  have hfy_ac := (hy_ac.1.comp_of_contDiffAt hf_at).mono
    (by rw [uIcc_of_le hs.1, uIcc_of_le ht]; exact Icc_subset_Icc_right hs.2)
  have hfd_cont : ContinuousOn (fun τ ↦ fderiv ℝ f (y τ)) (Icc 0 t) :=
    (continuousOn_fderiv_of_contDiffOn hU hf).comp hy_cont hy_mem
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hfd_cont
  have hvf_int : IntegrableOn (fun τ ↦ vfApply (Z τ) f (y τ)) (Icc 0 t) := by
    refine (hZy_int.norm.const_mul (max B 0)).mono' ?_ ?_
    · exact (ContinuousLinearMap.id ℝ (F →L[ℝ] G)).aestronglyMeasurable_comp₂
        (hfd_cont.aestronglyMeasurable measurableSet_Icc) hZy_int.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact ((fderiv ℝ f (y τ)).le_opNorm (Z τ (y τ))).trans
        (mul_le_mul_of_nonneg_right ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _))
  have h_deriv : ∀ᵐ τ ∂volume.restrict (Icc 0 s),
      HasDerivAt (fun r ↦ f (y r)) (vfApply (Z τ) f (y τ)) τ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hy_ac.2,
      ae_restrict_mem measurableSet_Icc] with τ hτd hτs
    have hτt : τ ∈ Icc 0 t := Icc_subset_Icc_right hs.2 hτs
    have hfd_at : HasFDerivAt f (fderiv ℝ f (y τ)) (y τ) :=
      ((hf.contDiffAt (hU.mem_nhds (hy_mem τ hτt))).differentiableAt one_ne_zero).hasFDerivAt
    exact hfd_at.comp_hasDerivAt τ hτd
  have hres := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hs.1 (hvf_int.mono_set (Icc_subset_Icc_right hs.2))).mp ⟨hfy_ac, h_deriv⟩) s
    (right_mem_Icc.mpr hs.1)
  rw [Function.comp_apply, Function.comp_apply, hy0] at hres
  exact sub_eq_iff_eq_add'.mpr hres

/-- **Order-1 coordinate Volterra expansion (`\label{eq:Volterra_expansion}`, `N = 1`)**:
`f (y t) - f y₀ = ∫₀ᵗ (Z τ₁ f)(y₀) dτ₁ + ∫_{Σ₂(t)} (Z τ₂ (Z τ₁ f))(y τ₂) dτ₂ dτ₁`. -/
theorem volterra_expansion_one {t : ℝ} (ht : 0 ≤ t) {U : Set F} (hU : IsOpen U) {Z : ℝ → F → F}
    {y : ℝ → F} {y₀ : F} (hy_mem : ∀ τ ∈ Icc 0 t, y τ ∈ U)
    (hZy_int : IntegrableOn (fun τ ↦ Z τ (y τ)) (Icc 0 t))
    (hZy0_int : IntegrableOn (fun τ ↦ Z τ y₀) (Icc 0 t))
    (hy_sol : ∀ s ∈ Icc 0 t, y s = y₀ + ∫ τ in (0 : ℝ)..s, Z τ (y τ))
    (hZ : ∀ τ ∈ Icc 0 t, ContDiffOn ℝ 1 (Z τ) U) {f : F → G} (hf : ContDiffOn ℝ 2 f U) :
    f (y t) - f y₀ = (∫ τ₁ in (0 : ℝ)..t, vfApply (Z τ₁) f y₀) +
      simplex2Integral t (fun τ₂ τ₁ ↦ vfApply (Z τ₂) (vfApply (Z τ₁) f) (y τ₂)) := by
  have hy0 : y 0 = y₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hy_sol 0 (left_mem_Icc.mpr ht)
  have hy_cont := continuousOn_of_eq_add_intervalIntegral ht hZy_int hy_sol
  have h1 : ContDiffOn ℝ 1 f U := hf.of_le (by norm_num)
  have hstep0 := volterra_expansion_zero ht hU hy_mem hZy_int hy_sol h1 (right_mem_Icc.mpr ht)
  have hinner : ∀ τ₁ ∈ Icc 0 t, vfApply (Z τ₁) f (y τ₁) =
      vfApply (Z τ₁) f y₀ + ∫ τ₂ in (0 : ℝ)..τ₁, vfApply (Z τ₂) (vfApply (Z τ₁) f) (y τ₂) :=
    fun τ₁ hτ₁ ↦ eq_add_of_sub_eq' (volterra_expansion_zero ht hU hy_mem hZy_int hy_sol
      (contDiffOn_vfApply hU (hZ τ₁ hτ₁) hf) hτ₁)
  have hfd_cont : ContinuousOn (fun τ₁ ↦ fderiv ℝ f (y τ₁)) (Icc 0 t) :=
    (continuousOn_fderiv_of_contDiffOn hU h1).comp hy_cont hy_mem
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hfd_cont
  have hI1 : IntervalIntegrable (fun τ₁ ↦ vfApply (Z τ₁) f (y τ₁)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    refine (hZy_int.norm.const_mul (max B 0)).mono'
      ((ContinuousLinearMap.id ℝ (F →L[ℝ] G)).aestronglyMeasurable_comp₂
        (hfd_cont.aestronglyMeasurable measurableSet_Icc) hZy_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact ((fderiv ℝ f (y τ)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _))
  have hI0 : IntervalIntegrable (fun τ₁ ↦ vfApply (Z τ₁) f y₀) volume 0 t :=
    clm_intervalIntegrable_comp (fderiv ℝ f y₀)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hZy0_int)
  have hI2 : IntervalIntegrable
      (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, vfApply (Z τ₂) (vfApply (Z τ₁) f) (y τ₂)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    refine ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (hI1.sub hI0)).congr_fun
      (fun τ₁ hτ₁ ↦ sub_eq_iff_eq_add'.mpr (hinner τ₁ hτ₁)) measurableSet_Icc
  rw [hstep0, simplex2Integral_apply, ← intervalIntegral.integral_add hI0 hI2]
  refine intervalIntegral.integral_congr fun τ₁ hτ₁ ↦ ?_
  rw [uIcc_of_le ht] at hτ₁
  exact hinner τ₁ hτ₁

/-- **Order-1 Volterra expansion for the trajectory itself** (`f = id`):
`y t - y₀ = ∫₀ᵗ Z τ₁ y₀ dτ₁ +
simplex2Integral t (fun τ₂ τ₁ ↦ fderiv ℝ (Z τ₁) (y τ₂) (Z τ₂ (y τ₂)))`. -/
theorem volterra_expansion_one_vec {t : ℝ} (ht : 0 ≤ t) {U : Set F} (hU : IsOpen U)
    {Z : ℝ → F → F} {y : ℝ → F} {y₀ : F} (hy_mem : ∀ τ ∈ Icc 0 t, y τ ∈ U)
    (hZy_int : IntegrableOn (fun τ ↦ Z τ (y τ)) (Icc 0 t))
    (hZy0_int : IntegrableOn (fun τ ↦ Z τ y₀) (Icc 0 t))
    (hy_sol : ∀ s ∈ Icc 0 t, y s = y₀ + ∫ τ in (0 : ℝ)..s, Z τ (y τ))
    (hZ : ∀ τ ∈ Icc 0 t, ContDiffOn ℝ 1 (Z τ) U) :
    y t - y₀ = (∫ τ₁ in (0 : ℝ)..t, Z τ₁ y₀) +
      simplex2Integral t (fun τ₂ τ₁ ↦ fderiv ℝ (Z τ₁) (y τ₂) (Z τ₂ (y τ₂))) := by
  have h := volterra_expansion_one ht hU hy_mem hZy_int hZy0_int hy_sol hZ
    (contDiff_id.contDiffOn (s := U))
  have hid : ∀ τ₁, vfApply (Z τ₁) (id : F → F) = Z τ₁ :=
    fun τ₁ ↦ funext fun x ↦ vfApply_id _ x
  simp only [id_eq, vfApply_id, hid] at h
  simp only [vfApply_apply] at h
  exact h

/-- **Order-2 coordinate Volterra expansion (`\label{eq:Volterra_expansion}`, `N = 2`)**:
`f (y t) = f y₀ + ∫₀ᵗ (Z τ₁ f)(y₀) + ∫_{Σ₂(t)} (Z τ₂ (Z τ₁ f))(y₀) +
∫_{Σ₃(t)} (Z τ₃ (Z τ₂ (Z τ₁ f)))(y τ₃)`. -/
theorem volterra_expansion_two {t : ℝ} (ht : 0 ≤ t) {U : Set F} (hU : IsOpen U) {Z : ℝ → F → F}
    {y : ℝ → F} {y₀ : F} (hy_mem : ∀ τ ∈ Icc 0 t, y τ ∈ U)
    (hZy_int : IntegrableOn (fun τ ↦ Z τ (y τ)) (Icc 0 t))
    (hZy0_int : IntegrableOn (fun τ ↦ Z τ y₀) (Icc 0 t))
    (hDZ_int : IntegrableOn (fun τ ↦ fderiv ℝ (Z τ) y₀) (Icc 0 t))
    (hy_sol : ∀ s ∈ Icc 0 t, y s = y₀ + ∫ τ in (0 : ℝ)..s, Z τ (y τ))
    (hZ : ∀ τ ∈ Icc 0 t, ContDiffOn ℝ 2 (Z τ) U) {f : F → G} (hf : ContDiffOn ℝ 3 f U) :
    f (y t) = f y₀ + (∫ τ₁ in (0 : ℝ)..t, vfApply (Z τ₁) f y₀) +
      simplex2Integral t (fun τ₂ τ₁ ↦ vfApply (Z τ₂) (vfApply (Z τ₁) f) y₀) +
      simplex3Integral t
        (fun τ₃ τ₂ τ₁ ↦ vfApply (Z τ₃) (vfApply (Z τ₂) (vfApply (Z τ₁) f)) (y τ₃)) := by
  have hy0 : y 0 = y₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hy_sol 0 (left_mem_Icc.mpr ht)
  have hy0U : y₀ ∈ U := hy0 ▸ hy_mem 0 (left_mem_Icc.mpr ht)
  have hy_cont := continuousOn_of_eq_add_intervalIntegral ht hZy_int hy_sol
  have h2 : ContDiffOn ℝ 2 f U := hf.of_le (by norm_num)
  have h1 : ContDiffOn ℝ 1 f U := hf.of_le (by norm_num)
  have hZ1 : ∀ τ ∈ Icc 0 t, ContDiffOn ℝ 1 (Z τ) U := fun τ hτ ↦ (hZ τ hτ).of_le (by norm_num)
  have hv1 := volterra_expansion_one ht hU hy_mem hZy_int hZy0_int hy_sol hZ1 h2
  have hstep1 : ∀ τ₁ ∈ Icc 0 t,
      (∫ τ₂ in (0 : ℝ)..τ₁, vfApply (Z τ₂) (vfApply (Z τ₁) f) (y τ₂)) =
      (∫ τ₂ in (0 : ℝ)..τ₁, vfApply (Z τ₂) (vfApply (Z τ₁) f) y₀) +
        ∫ τ₂ in (0 : ℝ)..τ₁, ∫ τ₃ in (0 : ℝ)..τ₂,
          vfApply (Z τ₃) (vfApply (Z τ₂) (vfApply (Z τ₁) f)) (y τ₃) := fun τ₁ hτ₁ ↦ by
    have hg₁ : ContDiffOn ℝ 2 (vfApply (Z τ₁) f) U := contDiffOn_vfApply hU (hZ τ₁ hτ₁) hf
    have h_inner : ∀ τ₂ ∈ Icc 0 τ₁,
        vfApply (Z τ₂) (vfApply (Z τ₁) f) (y τ₂) =
        vfApply (Z τ₂) (vfApply (Z τ₁) f) y₀ +
          ∫ τ₃ in (0 : ℝ)..τ₂, vfApply (Z τ₃) (vfApply (Z τ₂) (vfApply (Z τ₁) f)) (y τ₃) :=
      fun τ₂ hτ₂ ↦ eq_add_of_sub_eq' (volterra_expansion_zero ht hU hy_mem hZy_int hy_sol
        (contDiffOn_vfApply hU (hZ1 τ₂ ⟨hτ₂.1, hτ₂.2.trans hτ₁.2⟩) hg₁)
        ⟨hτ₂.1, hτ₂.2.trans hτ₁.2⟩)
    have hfd_cont : ContinuousOn (fun τ₂ ↦ fderiv ℝ (vfApply (Z τ₁) f) (y τ₂)) (Icc 0 τ₁) :=
      (continuousOn_fderiv_of_contDiffOn hU (hg₁.of_le (by norm_num))).comp
        (hy_cont.mono (Icc_subset_Icc_right hτ₁.2))
        (fun τ₂ hτ₂ ↦ hy_mem τ₂ ⟨hτ₂.1, hτ₂.2.trans hτ₁.2⟩)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hfd_cont
    have hI1 : IntervalIntegrable (fun τ₂ ↦ vfApply (Z τ₂) (vfApply (Z τ₁) f) (y τ₂))
        volume 0 τ₁ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτ₁.1]
      refine ((hZy_int.mono_set (Icc_subset_Icc_right hτ₁.2)).norm.const_mul (max B 0)).mono'
        ((ContinuousLinearMap.id ℝ (F →L[ℝ] G)).aestronglyMeasurable_comp₂
          (hfd_cont.aestronglyMeasurable measurableSet_Icc)
          (hZy_int.mono_set (Icc_subset_Icc_right hτ₁.2)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ₂ hτ₂
      exact ((fderiv ℝ (vfApply (Z τ₁) f) (y τ₂)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hB τ₂ hτ₂).trans (le_max_left B 0)) (norm_nonneg _))
    have hI0 : IntervalIntegrable (fun τ₂ ↦ vfApply (Z τ₂) (vfApply (Z τ₁) f) y₀)
        volume 0 τ₁ :=
      clm_intervalIntegrable_comp (fderiv ℝ (vfApply (Z τ₁) f) y₀)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ₁.1).mpr
          (hZy0_int.mono_set (Icc_subset_Icc_right hτ₁.2)))
    have hI2 : IntervalIntegrable (fun τ₂ ↦ ∫ τ₃ in (0 : ℝ)..τ₂,
        vfApply (Z τ₃) (vfApply (Z τ₂) (vfApply (Z τ₁) f)) (y τ₃)) volume 0 τ₁ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτ₁.1]
      refine ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ₁.1).mp (hI1.sub hI0)).congr_fun
        (fun τ₂ hτ₂ ↦ sub_eq_iff_eq_add'.mpr (h_inner τ₂ hτ₂)) measurableSet_Icc
    rw [← intervalIntegral.integral_add hI0 hI2]
    exact intervalIntegral.integral_congr fun τ₂ hτ₂ ↦
      h_inner τ₂ (uIcc_of_le hτ₁.1 ▸ hτ₂)
  have houter1 : IntervalIntegrable
      (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, vfApply (Z τ₂) (vfApply (Z τ₁) f) (y τ₂)) volume 0 t := by
    have hfd_cont : ContinuousOn (fun τ₁ ↦ fderiv ℝ f (y τ₁)) (Icc 0 t) :=
      (continuousOn_fderiv_of_contDiffOn hU h1).comp hy_cont hy_mem
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hfd_cont
    have hI1 : IntervalIntegrable (fun τ₁ ↦ vfApply (Z τ₁) f (y τ₁)) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
      refine (hZy_int.norm.const_mul (max B 0)).mono'
        ((ContinuousLinearMap.id ℝ (F →L[ℝ] G)).aestronglyMeasurable_comp₂
          (hfd_cont.aestronglyMeasurable measurableSet_Icc)
          hZy_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact ((fderiv ℝ f (y τ)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _))
    have hI0 : IntervalIntegrable (fun τ₁ ↦ vfApply (Z τ₁) f y₀) volume 0 t :=
      clm_intervalIntegrable_comp (fderiv ℝ f y₀)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hZy0_int)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    refine ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (hI1.sub hI0)).congr_fun
      (fun τ₁ hτ₁ ↦ volterra_expansion_zero ht hU hy_mem hZy_int hy_sol
        (contDiffOn_vfApply hU (hZ1 τ₁ hτ₁) h2) hτ₁) measurableSet_Icc
  have houter0 : IntervalIntegrable
      (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, vfApply (Z τ₂) (vfApply (Z τ₁) f) y₀) volume 0 t := by
    have hfd_eq : ∀ τ₁ ∈ Icc 0 t,
        fderiv ℝ (vfApply (Z τ₁) f) y₀ =
          (fderiv ℝ (fderiv ℝ f) y₀).flip (Z τ₁ y₀) +
            (fderiv ℝ f y₀).comp (fderiv ℝ (Z τ₁) y₀) := fun τ₁ hτ₁ ↦ by
      have hf2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y₀) y₀ :=
        ((h2.fderiv_of_isOpen hU (by norm_num)).contDiffAt (hU.mem_nhds hy0U)
          |>.differentiableAt one_ne_zero).hasFDerivAt
      have hZ_d : HasFDerivAt (Z τ₁) (fderiv ℝ (Z τ₁) y₀) y₀ :=
        (((hZ1 τ₁ hτ₁).contDiffAt (hU.mem_nhds hy0U)).differentiableAt one_ne_zero).hasFDerivAt
      rw [vfApply_def, (hf2.clm_apply hZ_d).fderiv, add_comm]
    have hprim_cont : ContinuousOn (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, Z τ₂ y₀) (Icc 0 t) := by
      have h := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le ht ▸ hZy0_int)
      rwa [uIcc_of_le ht] at h
    obtain ⟨M_p, hM_p⟩ := isCompact_Icc.exists_bound_of_continuousOn hprim_cont
    let L_op : F →L[ℝ] (F →L[ℝ] G) := (fderiv ℝ (fderiv ℝ f) y₀).flip
    have h_fder_int : IntegrableOn (fun τ₁ ↦ fderiv ℝ (vfApply (Z τ₁) f) y₀) (Icc 0 t) := by
      have hsum : IntegrableOn
          (fun τ₁ ↦ L_op (Z τ₁ y₀) + (fderiv ℝ f y₀).comp (fderiv ℝ (Z τ₁) y₀)) (Icc 0 t) :=
        (L_op.integrable_comp hZy0_int).add
          ((ContinuousLinearMap.compL ℝ F F G (fderiv ℝ f y₀)).integrable_comp hDZ_int)
      exact hsum.congr ((ae_restrict_iff' measurableSet_Icc).mpr
        (Eventually.of_forall fun τ₁ hτ₁ ↦ (hfd_eq τ₁ hτ₁).symm))
    have hcomm : ∀ τ₁ ∈ Icc 0 t,
        fderiv ℝ (vfApply (Z τ₁) f) y₀ (∫ τ₂ in (0 : ℝ)..τ₁, Z τ₂ y₀) =
          ∫ τ₂ in (0 : ℝ)..τ₁, vfApply (Z τ₂) (vfApply (Z τ₁) f) y₀ := fun τ₁ hτ₁ ↦ by
      have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ₁.1).mpr
        (hZy0_int.mono_set (Icc_subset_Icc_right hτ₁.2))
      exact ((fderiv ℝ (vfApply (Z τ₁) f) y₀).intervalIntegral_comp_comm hi).symm
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    refine (h_fder_int.norm.mul_const (max M_p 0)).mono' ?_ ?_
    · have hm : AEStronglyMeasurable
          (fun τ₁ ↦ fderiv ℝ (vfApply (Z τ₁) f) y₀ (∫ τ₂ in (0 : ℝ)..τ₁, Z τ₂ y₀))
          (volume.restrict (Icc 0 t)) :=
        (ContinuousLinearMap.id ℝ (F →L[ℝ] G)).aestronglyMeasurable_comp₂
          h_fder_int.aestronglyMeasurable (hprim_cont.aestronglyMeasurable measurableSet_Icc)
      exact hm.congr ((ae_restrict_iff' measurableSet_Icc).mpr
        (Eventually.of_forall fun τ₁ hτ₁ ↦ hcomm τ₁ hτ₁))
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with τ₁ hτ₁
      rw [← hcomm τ₁ hτ₁]
      exact ((fderiv ℝ (vfApply (Z τ₁) f) y₀).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((hM_p τ₁ hτ₁).trans (le_max_left M_p 0)) (norm_nonneg _))
  have houter2 : IntervalIntegrable (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, ∫ τ₃ in (0 : ℝ)..τ₂,
      vfApply (Z τ₃) (vfApply (Z τ₂) (vfApply (Z τ₁) f)) (y τ₃)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    refine ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp
      (houter1.sub houter0)).congr_fun
      (fun τ₁ hτ₁ ↦ sub_eq_iff_eq_add'.mpr (hstep1 τ₁ hτ₁)) measurableSet_Icc
  have hs2 : simplex2Integral t (fun τ₂ τ₁ ↦ vfApply (Z τ₂) (vfApply (Z τ₁) f) (y τ₂)) =
      simplex2Integral t (fun τ₂ τ₁ ↦ vfApply (Z τ₂) (vfApply (Z τ₁) f) y₀) +
      simplex3Integral t
        (fun τ₃ τ₂ τ₁ ↦ vfApply (Z τ₃) (vfApply (Z τ₂) (vfApply (Z τ₁) f)) (y τ₃)) := by
    rw [simplex2Integral_apply, simplex2Integral_apply, simplex3Integral_apply,
      ← intervalIntegral.integral_add houter0 houter2]
    exact intervalIntegral.integral_congr fun τ₁ hτ₁ ↦ hstep1 τ₁ (uIcc_of_le ht ▸ hτ₁)
  rw [hs2] at hv1
  rw [sub_eq_iff_eq_add] at hv1
  rw [hv1]
  abel

end VolterraProofs

end VolterraExpansions

end

end Papers.arxiv_2610_10813
