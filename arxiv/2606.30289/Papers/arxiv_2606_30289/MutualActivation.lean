module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torkel E Loman, Alexander P Browning, Ruth
   E Baker, "Structural functional identifiability and model discovery in differential equation
   models", arXiv:2606.30289, https://arxiv.org/abs/2606.30289. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30289.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.Real

/-!
# Mutual Activation Loop Models and Differential-Algebra Identifiability

This module formalizes the differential-algebra input-output elimination examples and mutual
activation loop identifiability results of Loman, Browning, and Baker, *Structural functional
identifiability and model discovery in differential equation models* (`arXiv:2606.30289`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_30289.linear4VectorField`,
  `Papers.arxiv_2606_30289.linear4KnownDVectorField`: planar four-parameter linear ODE system
  and its known-`d` specialization, second-order input-output identity, global identifiability of
  `a + d` and `a * d - b * c`, and non-identifiability of individual parameters.
* `Papers.arxiv_2606_30289.g_prime_equality`,
  `Papers.arxiv_2606_30289.constant_g_prime_reduced`,
  `Papers.arxiv_2606_30289.constant_g_prime`: linear-combination functional equation lemmas for
  eliminated inverse-function derivatives.
* `Papers.arxiv_2606_30289.mutualAct1VectorField`: single-parameter mutual activation loop
  model and global structural identifiability when either `X₂` or `X₁` is observed.
* `Papers.arxiv_2606_30289.mutualAct2VectorField`: two-parameter mutual activation loop model,
  global structural identifiability for non-affine locally invertible `f` when `X₁` is observed,
  affine-case observational equivalence and fixed-slope local identifiability, non-identifiability
  and invariant combinations when `X₂` is observed, and global identifiability under known initial
  conditions.

## Source correspondence

* Introductory four-parameter linear system (`main.tex`,
  lines 247–256): `linear4_input_output_eq`, `linear4_sum_globallyIdentifiable`,
  `linear4_det_globallyIdentifiable`, `linear4_sameObservedOutputs_iff`,
  `linear4_a_globallyNonIdentifiable`, `linear4_b_globallyNonIdentifiable`,
  `linear4_c_globallyNonIdentifiable`, `linear4_d_globallyNonIdentifiable`,
  `linear4KnownD_a_globallyIdentifiable`, `linear4KnownD_bc_globallyIdentifiable`,
  `linear4KnownD_scale_sameObservedOutputs`, `linear4KnownD_b_globallyNonIdentifiable`,
  `linear4KnownD_c_globallyNonIdentifiable`.
* `prop:diffalg_one_parameter_identifiability`, `prop:diffalg_case1`, `prop:diffalg_case2`,
  `eq:diffalg_model1_Yobs_dY2dt2` (`main.tex`, lines 260–301,
  689–721): `mutualAct1_snd_input_output_eq`, `mutualAct1_case1_f_globallyIdentifiable`,
  `mutualAct1_case1_d_globallyIdentifiable`, `mutualAct1_case2_f_globallyIdentifiable`,
  `mutualAct1_case2_d_globallyIdentifiable`.
* `lemma:g_prime_equality`, `lemma:constant_g_prime` (`main.tex`,
  lines 730–762): `g_prime_equality`, `constant_g_prime_reduced`, `constant_g_prime`.
* `prop:diffalg_two_parameter_identifiability`, `prop:diffalg_case3`, `prop:diffalg_case4`,
  `eq:diffalg_case4_nonident_expr`, `appendix:proof_case4_known_initial_conditions`
  (`main.tex`, lines 304–360, 764–820):
  `mutualAct2_case3_nonAffine_f_globallyIdentifiable`,
  `mutualAct2_case3_nonAffine_c_globallyIdentifiable`,
  `mutualAct2_case3_nonAffine_d_globallyIdentifiable`,
  `mutualAct2_case3_affine_sameObservedOutputs_iff`,
  `mutualAct2_case3_affine_fixedSlope_f_locallyIdentifiable`,
  `mutualAct2_case3_affine_fixedSlope_c_locallyIdentifiable`,
  `mutualAct2_case3_affine_fixedSlope_d_locallyIdentifiable`,
  `mutualAct2_case4_sameObservedOutputs`, `mutualAct2_case4_sum_globallyIdentifiable`,
  `mutualAct2_case4_entangled_globallyIdentifiable`,
  `mutualAct2_case4_f_structurallyNonIdentifiableOn`,
  `mutualAct2_knownIC_f_globallyIdentifiable`, `mutualAct2_knownIC_c_globallyIdentifiable`,
  `mutualAct2_knownIC_d_globallyIdentifiable`.

## Formalization Notes

* In `prop:diffalg_two_parameter_identifiability`(i) (`prop:diffalg_case3`, lines 316, 764–798):
  (1) `d ≠ 0` is required alongside `c ≠ 0` (see `README.md#formalization-notes`).
  (2) When `f` is affine `f(y) = s * y + t` (`s ≠ 0`), every `X₁` trajectory satisfies
  `X₁'' + (c + d) X₁' + (c d - s) X₁ - d t = 0`, so `X₁''` does not vary independently of
  `(X₁, X₁')`; over unrestricted locally invertible `f`, `c + d`, `c d - s`, and `d t` are the
  exact invariants and `c` fails local identifiability, whereas fixing the slope `s` (`g₁' = g₂'`,
  line 782) recovers the two-candidate equivalence class and local identifiability.
-/

public section

namespace Papers.arxiv_2606_30289

open Set Filter Topology
open scoped ContDiff ENNReal

section PrivateHelpers

private lemma hasFDerivAt_affine_fst (α β γ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1, α * q.1 + β * q.2 + γ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (α • ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul α).add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul β)).add_const γ)

private lemma hasFDerivAt_linear_snd (α : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 + α * q.2, q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + α • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.add
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul α))).prodMk
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

private lemma eq_deriv_of_hasDerivAt_on_open {g h : ℝ → ℝ} {J : Set ℝ} {t L : ℝ}
    (hJ : IsOpen J) (ht : t ∈ J) (heq : ∀ s ∈ J, g s = h s) (hh : HasDerivAt h L t) :
    deriv g t = L :=
  (hh.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hJ.mem_nhds ht) heq)).deriv

private lemma exists_ne_eq_of_mapsTo_countable {φ : ℝ → ℝ} {S : Set ℝ}
    (hS : S.Countable) (hmap : ∀ x, φ x ∈ S) :
    ∃ x₁ x₂ : ℝ, x₁ ≠ x₂ ∧ φ x₁ = φ x₂ := by
  classical
  by_contra hno
  push Not at hno
  let ψ : ℝ → S := fun x ↦ ⟨φ x, hmap x⟩
  have hinj : Function.Injective ψ := fun x₁ x₂ heq ↦
    by_contra fun hne ↦ hno x₁ x₂ hne (congrArg Subtype.val heq)
  have : Countable S := hS.to_subtype
  have : Countable ℝ := hinj.countable
  exact Cardinal.not_countable_real (Set.to_countable univ)

private lemma sameObservedOutputs_comp_param {P₁ P₂ X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {F : P₂ → X → X} (ι : P₁ → P₂) {H : X → Y} {icObs : X → Z} {θ₁ θ₂ : P₁} :
    SameObservedOutputs (fun θ ↦ F (ι θ)) H icObs θ₁ θ₂ ↔
      SameObservedOutputs F H icObs (ι θ₁) (ι θ₂) := by
  simp only [sameObservedOutputs_iff]

end PrivateHelpers

section LinearFourParameter

/-- Vector field of the planar linear ODE `X₁' = -a X₁ + b X₂`, `X₂' = c X₁ - d X₂`. -/
def linear4VectorField (θ : ℝ × ℝ × ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-θ.1 * p.1 + θ.2.1 * p.2, θ.2.2.1 * p.1 - θ.2.2.2 * p.2)

theorem linear4VectorField_def (θ : ℝ × ℝ × ℝ × ℝ) :
    linear4VectorField θ =
      fun p : ℝ × ℝ ↦ (-θ.1 * p.1 + θ.2.1 * p.2, θ.2.2.1 * p.1 - θ.2.2.2 * p.2) := by rfl

@[simp] theorem linear4VectorField_apply (θ : ℝ × ℝ × ℝ × ℝ) (p : ℝ × ℝ) :
    linear4VectorField θ p = (-θ.1 * p.1 + θ.2.1 * p.2, θ.2.2.1 * p.1 - θ.2.2.2 * p.2) := by rfl

private lemma contDiff_linear4VectorField (θ : ℝ × ℝ × ℝ × ℝ) :
    ContDiff ℝ 1 (linear4VectorField θ) := by
  rw [linear4VectorField_def]
  exact ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).prodMk
    ((contDiff_const.mul contDiff_fst).sub (contDiff_const.mul contDiff_snd))

/-- Second-order input-output equation `X₁'' + (a + d) X₁' + (a d - b c) X₁ = 0`. -/
theorem linear4_input_output_eq (θ : ℝ × ℝ × ℝ × ℝ) {J : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsAutonomousSolutionOn (linear4VectorField θ) J γ) {t : ℝ} (ht : t ∈ J) :
    deriv (deriv (Prod.fst ∘ γ)) t + (θ.1 + θ.2.2.2) * deriv (Prod.fst ∘ γ) t +
      (θ.1 * θ.2.2.2 - θ.2.1 * θ.2.2.1) * (γ t).1 = 0 := by
  have hd1 : ∀ s ∈ J, deriv (Prod.fst ∘ γ) s = -θ.1 * (γ s).1 + θ.2.1 * (γ s).2 :=
    fun s hs ↦ (hγ.hasDerivAt_fst hs).deriv
  have hd2 := ((hγ.hasDerivAt_fst ht).const_mul (-θ.1)).add
    ((hγ.hasDerivAt_snd ht).const_mul θ.2.1)
  rw [eq_deriv_of_hasDerivAt_on_open hγ.isOpen ht hd1 hd2, hd1 t ht]
  simp only [linear4VectorField_apply]; ring

private lemma linear4_invariants_of_sameObservedOutputs {θ₁ θ₂ : ℝ × ℝ × ℝ × ℝ}
    (hb₁ : θ₁.2.1 ≠ 0)
    (hsame : SameObservedOutputs linear4VectorField Prod.fst Prod.fst θ₁ θ₂) :
    θ₁.1 + θ₁.2.2.2 = θ₂.1 + θ₂.2.2.2 ∧
      θ₁.1 * θ₁.2.2.2 - θ₁.2.1 * θ₁.2.2.1 = θ₂.1 * θ₂.2.2.2 - θ₂.2.1 * θ₂.2.2.1 := by
  have hjet : ∀ x₀ v₀ : ℝ,
      -(θ₁.1 + θ₁.2.2.2) * v₀ - (θ₁.1 * θ₁.2.2.2 - θ₁.2.1 * θ₁.2.2.1) * x₀ =
        -(θ₂.1 + θ₂.2.2.2) * v₀ - (θ₂.1 * θ₂.2.2.2 - θ₂.2.1 * θ₂.2.2.1) * x₀ := fun x₀ v₀ ↦ by
    obtain ⟨J, γ₁, γ₂, hγ₁, hγ₁0, hγ₂, _, hout⟩ := hsame.exists_trajectory_from
      (contDiff_linear4VectorField θ₁) (x₀, (v₀ + θ₁.1 * x₀) / θ₁.2.1)
    obtain ⟨hx0, hdx0, hddx0⟩ := eq_jet2_of_eqOn_open_zero (y₁ := Prod.fst ∘ γ₂)
      (y₂ := Prod.fst ∘ γ₁) hγ₁.isOpen hγ₁.zero_mem (fun t ht ↦ hout t ht)
    have hio₁ := linear4_input_output_eq θ₁ hγ₁ hγ₁.zero_mem
    have hio₂ := linear4_input_output_eq θ₂ hγ₂ hγ₂.zero_mem
    have hv₁ : deriv (Prod.fst ∘ γ₁) 0 = v₀ := by
      have hd := (hγ₁.hasDerivAt_fst hγ₁.zero_mem).deriv
      change deriv (Prod.fst ∘ γ₁) 0 = _ at hd
      rw [hd, hγ₁0]; dsimp only [linear4VectorField]; field_simp [hb₁]; ring
    have hx₁ : (γ₁ 0).1 = x₀ := congrArg Prod.fst hγ₁0
    change (γ₂ 0).1 = (γ₁ 0).1 at hx0
    rw [hx0, hx₁, hdx0, hv₁, hddx0] at hio₂; rw [hx₁, hv₁] at hio₁; linarith
  exact ⟨by linarith [hjet 0 1], by linarith [hjet 1 0]⟩

/-- When `b₁ ≠ 0`, `a + d` is globally structurally identifiable from `X₁`. -/
theorem linear4_sum_globallyIdentifiable {θ₁ : ℝ × ℝ × ℝ × ℝ} (hb₁ : θ₁.2.1 ≠ 0) :
    IsGloballyIdentifiable univ linear4VectorField Prod.fst Prod.fst
      (fun θ ↦ θ.1 + θ.2.2.2) θ₁ :=
  isGloballyIdentifiable_iff.mpr
    ⟨mem_univ _, fun _ _ hsame ↦ (linear4_invariants_of_sameObservedOutputs hb₁ hsame).1⟩

/-- When `b₁ ≠ 0`, `a * d - b * c` is globally structurally identifiable from `X₁`. -/
theorem linear4_det_globallyIdentifiable {θ₁ : ℝ × ℝ × ℝ × ℝ} (hb₁ : θ₁.2.1 ≠ 0) :
    IsGloballyIdentifiable univ linear4VectorField Prod.fst Prod.fst
      (fun θ ↦ θ.1 * θ.2.2.2 - θ.2.1 * θ.2.2.1) θ₁ :=
  isGloballyIdentifiable_iff.mpr
    ⟨mem_univ _, fun _ _ hsame ↦ (linear4_invariants_of_sameObservedOutputs hb₁ hsame).2⟩

private lemma linear4_conj {θ₁ θ₂ : ℝ × ℝ × ℝ × ℝ} (hb₂ : θ₂.2.1 ≠ 0)
    (hsum : θ₁.1 + θ₁.2.2.2 = θ₂.1 + θ₂.2.2.2)
    (hdet : θ₁.1 * θ₁.2.2.2 - θ₁.2.1 * θ₁.2.2.1 = θ₂.1 * θ₂.2.2.2 - θ₂.2.1 * θ₂.2.2.1)
    (p : ℝ × ℝ) :
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (((θ₂.1 - θ₁.1) / θ₂.2.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (θ₁.2.1 / θ₂.2.1) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (linear4VectorField θ₁ p) =
    linear4VectorField θ₂ (p.1, (θ₂.1 - θ₁.1) / θ₂.2.1 * p.1 + θ₁.2.1 / θ₂.2.1 * p.2 + 0) := by
  ext
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', linear4VectorField]
    field_simp [hb₂]; ring
  · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, linear4VectorField]
    field_simp [hb₂]
    have h1 := congrArg (· * p.1) hdet
    have h2 := congrArg (· * (θ₁.2.1 * p.2)) hsum
    have h3 := congrArg (· * (θ₁.1 * p.1)) hsum
    ring_nf at h1 h2 h3 ⊢; linarith

/-- Configurations with `b₁ ≠ 0` and `b₂ ≠ 0` sharing `a + d` and `a * d - b * c` produce
identical observed `X₁` outputs. -/
theorem linear4_sameObservedOutputs_of_invariants {θ₁ θ₂ : ℝ × ℝ × ℝ × ℝ}
    (hb₁ : θ₁.2.1 ≠ 0) (hb₂ : θ₂.2.1 ≠ 0)
    (hsum : θ₁.1 + θ₁.2.2.2 = θ₂.1 + θ₂.2.2.2)
    (hdet : θ₁.1 * θ₁.2.2.2 - θ₁.2.1 * θ₁.2.2.1 = θ₂.1 * θ₂.2.2.2 - θ₂.2.1 * θ₂.2.2.1) :
    SameObservedOutputs linear4VectorField Prod.fst Prod.fst θ₁ θ₂ :=
  sameObservedOutputs_of_conjugacy
    (fun p ↦ hasFDerivAt_affine_fst ((θ₂.1 - θ₁.1) / θ₂.2.1) (θ₁.2.1 / θ₂.2.1) 0 p)
    (fun p ↦ hasFDerivAt_affine_fst ((θ₁.1 - θ₂.1) / θ₁.2.1) (θ₂.2.1 / θ₁.2.1) 0 p)
    (linear4_conj hb₂ hsum hdet) (linear4_conj hb₁ hsum.symm hdet.symm)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Exact characterization of `SameObservedOutputs` on `{θ | b ≠ 0}` for `linear4VectorField`. -/
theorem linear4_sameObservedOutputs_iff {θ₁ θ₂ : ℝ × ℝ × ℝ × ℝ}
    (hb₁ : θ₁.2.1 ≠ 0) (hb₂ : θ₂.2.1 ≠ 0) :
    SameObservedOutputs linear4VectorField Prod.fst Prod.fst θ₁ θ₂ ↔
      θ₁.1 + θ₁.2.2.2 = θ₂.1 + θ₂.2.2.2 ∧
        θ₁.1 * θ₁.2.2.2 - θ₁.2.1 * θ₁.2.2.1 = θ₂.1 * θ₂.2.2.2 - θ₂.2.1 * θ₂.2.2.1 :=
  ⟨linear4_invariants_of_sameObservedOutputs hb₁,
    fun ⟨hs, hd⟩ ↦ linear4_sameObservedOutputs_of_invariants hb₁ hb₂ hs hd⟩

private lemma linear4_exists_perturbed {θ₁ : ℝ × ℝ × ℝ × ℝ} (hb₁ : θ₁.2.1 ≠ 0) :
    ∃ θ₂ : ℝ × ℝ × ℝ × ℝ, SameObservedOutputs linear4VectorField Prod.fst Prod.fst θ₁ θ₂ ∧
      θ₁.1 ≠ θ₂.1 ∧ θ₁.2.2.1 ≠ θ₂.2.2.1 ∧ θ₁.2.2.2 ≠ θ₂.2.2.2 := by
  let δ : ℝ := |θ₁.2.2.2 - θ₁.1| + 1
  let a₂ : ℝ := θ₁.1 + δ
  let d₂ : ℝ := θ₁.2.2.2 - δ
  let c₂ : ℝ := θ₁.2.2.1 + (a₂ * d₂ - θ₁.1 * θ₁.2.2.2) / θ₁.2.1
  have hδ_pos : 0 < δ := by positivity
  refine ⟨(a₂, θ₁.2.1, c₂, d₂),
    linear4_sameObservedOutputs_of_invariants hb₁ hb₁ (by dsimp only [a₂, d₂]; ring)
      (by dsimp only [c₂]; field_simp [hb₁]; ring),
    by dsimp only [a₂]; linarith, fun hc ↦ ?_, by dsimp only [d₂]; linarith⟩
  have hdiv : (a₂ * d₂ - θ₁.1 * θ₁.2.2.2) / θ₁.2.1 = 0 := by dsimp only [c₂] at hc; linarith
  have hnum : a₂ * d₂ - θ₁.1 * θ₁.2.2.2 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hb₁
  have hlt : θ₁.2.2.2 - θ₁.1 < δ := by dsimp only [δ]; linarith [le_abs_self (θ₁.2.2.2 - θ₁.1)]
  rw [show a₂ * d₂ - θ₁.1 * θ₁.2.2.2 = δ * (θ₁.2.2.2 - θ₁.1 - δ) by dsimp only [a₂, d₂]; ring]
    at hnum
  nlinarith

/-- Individual parameter `a` is globally non-identifiable when `b₁ ≠ 0`. -/
theorem linear4_a_globallyNonIdentifiable {θ₁ : ℝ × ℝ × ℝ × ℝ} (hb₁ : θ₁.2.1 ≠ 0) :
    IsGloballyNonIdentifiable univ linear4VectorField Prod.fst Prod.fst (fun θ ↦ θ.1) θ₁ := by
  obtain ⟨θ₂, hs, ha, _, _⟩ := linear4_exists_perturbed hb₁
  exact isGloballyNonIdentifiable_iff.mpr ⟨mem_univ _, θ₂, mem_univ _, hs, ha⟩

/-- Individual parameter `b` is globally non-identifiable when `b₁ ≠ 0`. -/
theorem linear4_b_globallyNonIdentifiable {θ₁ : ℝ × ℝ × ℝ × ℝ} (hb₁ : θ₁.2.1 ≠ 0) :
    IsGloballyNonIdentifiable univ linear4VectorField Prod.fst Prod.fst (fun θ ↦ θ.2.1) θ₁ :=
  isGloballyNonIdentifiable_iff.mpr ⟨mem_univ _, (θ₁.1, 2 * θ₁.2.1, θ₁.2.2.1 / 2, θ₁.2.2.2),
    mem_univ _, linear4_sameObservedOutputs_of_invariants hb₁ (mul_ne_zero two_ne_zero hb₁) rfl
      (by ring), fun h ↦ hb₁ (by linarith)⟩

/-- Individual parameter `c` is globally non-identifiable when `b₁ ≠ 0`. -/
theorem linear4_c_globallyNonIdentifiable {θ₁ : ℝ × ℝ × ℝ × ℝ} (hb₁ : θ₁.2.1 ≠ 0) :
    IsGloballyNonIdentifiable univ linear4VectorField Prod.fst Prod.fst (fun θ ↦ θ.2.2.1) θ₁ := by
  obtain ⟨θ₂, hs, _, hc, _⟩ := linear4_exists_perturbed hb₁
  exact isGloballyNonIdentifiable_iff.mpr ⟨mem_univ _, θ₂, mem_univ _, hs, hc⟩

/-- Individual parameter `d` is globally non-identifiable when `b₁ ≠ 0`. -/
theorem linear4_d_globallyNonIdentifiable {θ₁ : ℝ × ℝ × ℝ × ℝ} (hb₁ : θ₁.2.1 ≠ 0) :
    IsGloballyNonIdentifiable univ linear4VectorField Prod.fst Prod.fst (fun θ ↦ θ.2.2.2) θ₁ := by
  obtain ⟨θ₂, hs, _, _, hd⟩ := linear4_exists_perturbed hb₁
  exact isGloballyNonIdentifiable_iff.mpr ⟨mem_univ _, θ₂, mem_univ _, hs, hd⟩

/-- Three-parameter specialization `(a, b, c)` of `linear4VectorField` with known `d`. -/
def linear4KnownDVectorField (d : ℝ) (θ : ℝ × ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  linear4VectorField (θ.1, θ.2.1, θ.2.2, d) p

theorem linear4KnownDVectorField_def (d : ℝ) (θ : ℝ × ℝ × ℝ) :
    linear4KnownDVectorField d θ = linear4VectorField (θ.1, θ.2.1, θ.2.2, d) := by rfl

@[simp] theorem linear4KnownDVectorField_apply (d : ℝ) (θ : ℝ × ℝ × ℝ) (p : ℝ × ℝ) :
    linear4KnownDVectorField d θ p = (-θ.1 * p.1 + θ.2.1 * p.2, θ.2.2 * p.1 - d * p.2) := by rfl

/-- When `d` is known and `b₁ ≠ 0`, `a` becomes globally structurally identifiable from `X₁`. -/
theorem linear4KnownD_a_globallyIdentifiable (d : ℝ) {θ₁ : ℝ × ℝ × ℝ} (hb₁ : θ₁.2.1 ≠ 0) :
    IsGloballyIdentifiable univ (linear4KnownDVectorField d) Prod.fst Prod.fst
      (fun θ ↦ θ.1) θ₁ := by
  refine isGloballyIdentifiable_iff.mpr ⟨mem_univ _, fun θ₂ _ hsame ↦ ?_⟩
  have hsame' := (sameObservedOutputs_comp_param (F := linear4VectorField)
    (fun θ : ℝ × ℝ × ℝ ↦ (θ.1, θ.2.1, θ.2.2, d))).mp hsame
  linarith [(linear4_invariants_of_sameObservedOutputs hb₁ hsame').1]

/-- When `d` is known and `b₁ ≠ 0`, `b * c` becomes globally identifiable from `X₁`. -/
theorem linear4KnownD_bc_globallyIdentifiable (d : ℝ) {θ₁ : ℝ × ℝ × ℝ} (hb₁ : θ₁.2.1 ≠ 0) :
    IsGloballyIdentifiable univ (linear4KnownDVectorField d) Prod.fst Prod.fst
      (fun θ ↦ θ.2.1 * θ.2.2) θ₁ := by
  refine isGloballyIdentifiable_iff.mpr ⟨mem_univ _, fun θ₂ _ hsame ↦ ?_⟩
  have hsame' := (sameObservedOutputs_comp_param (F := linear4VectorField)
    (fun θ : ℝ × ℝ × ℝ ↦ (θ.1, θ.2.1, θ.2.2, d))).mp hsame
  obtain ⟨hsum, hdet⟩ := linear4_invariants_of_sameObservedOutputs hb₁ hsame'
  have ha : θ₁.1 = θ₂.1 := by dsimp only at hsum; linarith
  dsimp only at hdet; rw [ha] at hdet; linarith

/-- Rescaling `(b, c) ↦ (k * b, c / k)` (`k ≠ 0`) preserves observed `X₁` outputs. -/
theorem linear4KnownD_scale_sameObservedOutputs (d : ℝ) (θ : ℝ × ℝ × ℝ) {k : ℝ} (hk : k ≠ 0) :
    SameObservedOutputs (linear4KnownDVectorField d) Prod.fst Prod.fst
      θ (θ.1, k * θ.2.1, θ.2.2 / k) := by
  refine sameObservedOutputs_of_conjugacy
    (fun p ↦ hasFDerivAt_affine_fst 0 k⁻¹ 0 p) (fun p ↦ hasFDerivAt_affine_fst 0 k 0 p)
    (fun p ↦ ?_) (fun p ↦ ?_) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) <;>
  · ext <;>
    · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        linear4KnownDVectorField_apply]
      field_simp [hk]; ring

/-- Even when `d` is known, `b` remains globally non-identifiable whenever `b₁ ≠ 0`. -/
theorem linear4KnownD_b_globallyNonIdentifiable (d : ℝ) {θ₁ : ℝ × ℝ × ℝ} (hb₁ : θ₁.2.1 ≠ 0) :
    IsGloballyNonIdentifiable univ (linear4KnownDVectorField d) Prod.fst Prod.fst
      (fun θ ↦ θ.2.1) θ₁ :=
  isGloballyNonIdentifiable_iff.mpr ⟨mem_univ _, (θ₁.1, 2 * θ₁.2.1, θ₁.2.2 / 2), mem_univ _,
    linear4KnownD_scale_sameObservedOutputs d θ₁ two_ne_zero, fun h ↦ hb₁ (by linarith)⟩

/-- Even when `d` is known, `c` remains globally non-identifiable whenever `c₁ ≠ 0`. -/
theorem linear4KnownD_c_globallyNonIdentifiable (d : ℝ) {θ₁ : ℝ × ℝ × ℝ} (hc₁ : θ₁.2.2 ≠ 0) :
    IsGloballyNonIdentifiable univ (linear4KnownDVectorField d) Prod.fst Prod.fst
      (fun θ ↦ θ.2.2) θ₁ :=
  isGloballyNonIdentifiable_iff.mpr ⟨mem_univ _, (θ₁.1, 2 * θ₁.2.1, θ₁.2.2 / 2), mem_univ _,
    linear4KnownD_scale_sameObservedOutputs d θ₁ two_ne_zero, fun h ↦ hc₁ (by linarith)⟩

end LinearFourParameter

section InverseDerivativeLemmas

/-- If `g₁'(dx₁ + d₁ * x₁) = g₂'(dx₁ + d₂ * x₁)` for all `x₁, dx₁ : ℝ` with `d₁ ≠ 0`, then either
`d₁ = d₂` or both `g₁'` and `g₂'` are constant. -/
theorem g_prime_equality {g₁' g₂' : ℝ → ℝ} {d₁ d₂ : ℝ} (hd₁ : d₁ ≠ 0)
    (heq : ∀ x₁ dx₁ : ℝ, g₁' (dx₁ + d₁ * x₁) = g₂' (dx₁ + d₂ * x₁)) :
    d₁ = d₂ ∨ ((∃ c₁ : ℝ, ∀ u : ℝ, g₁' u = c₁) ∧ (∃ c₂ : ℝ, ∀ u : ℝ, g₂' u = c₂)) := by
  by_cases hd : d₁ = d₂
  · exact Or.inl hd
  · right
    have hr : 1 - d₂ / d₁ ≠ 0 := fun h0 ↦ hd ((div_eq_one_iff_eq hd₁).mp (by linarith)).symm
    have hg₂ : ∀ w : ℝ, g₂' w = g₁' 0 := fun w ↦ by
      let s : ℝ := w / (1 - d₂ / d₁)
      have h := heq (-s / d₁) s
      rw [show s + d₁ * (-s / d₁) = 0 by field_simp [hd₁]; ring,
        show s + d₂ * (-s / d₁) = w from
          (show s + d₂ * (-s / d₁) = s * (1 - d₂ / d₁) by field_simp [hd₁]; ring).trans
            (div_mul_cancel₀ w hr)] at h
      exact h.symm
    refine ⟨⟨g₁' 0, fun u ↦ ?_⟩, ⟨g₁' 0, hg₂⟩⟩
    have h0 := heq 0 u
    simp only [mul_zero, add_zero] at h0
    exact h0.trans (hg₂ u)

private lemma eq_affine_of_deriv_const {g : ℝ → ℝ} {a : ℝ}
    (hg : Differentiable ℝ g) (hderiv : ∀ u : ℝ, deriv g u = a) (u : ℝ) :
    g u = a * u + g 0 := by
  have hh' : ∀ y, HasDerivAt (fun z ↦ g z - a * z) 0 y := fun y ↦ by
    have ha' : HasDerivAt (fun z : ℝ ↦ a * z) a y :=
      ((hasDerivAt_id' y).const_mul a).congr_deriv (mul_one a)
    have hsub := (hderiv y ▸ (hg y).hasDerivAt).sub ha'
    rwa [sub_self] at hsub
  have hconst := is_const_of_deriv_eq_zero
    (fun y ↦ (hh' y).differentiableAt) (fun y ↦ (hh' y).deriv) u 0
  linarith

/-- Trajectory form of the constant-`g'` lemma when `g₁' = g₂' = a ≠ 0` and `d₁ ≠ 0`. -/
theorem constant_g_prime_reduced {g₁ g₂ : ℝ → ℝ} {a d₁ d₂ : ℝ} (ha : a ≠ 0) (hd₁ : d₁ ≠ 0)
    (hg₁ : Differentiable ℝ g₁) (hg₂ : Differentiable ℝ g₂)
    (hderiv₁ : ∀ u : ℝ, deriv g₁ u = a) (hderiv₂ : ∀ u : ℝ, deriv g₂ u = a)
    (heq : ∀ x₁ dx₁ : ℝ,
      d₁ * (a * dx₁ + g₁ (dx₁ + d₁ * x₁)) = d₂ * (a * dx₁ + g₂ (dx₁ + d₂ * x₁))) :
    d₁ = d₂ ∧ g₁ = g₂ := by
  have hpoly : ∀ x₁ dx₁ : ℝ, 2 * a * d₁ * dx₁ + a * d₁ ^ 2 * x₁ + d₁ * g₁ 0 =
      2 * a * d₂ * dx₁ + a * d₂ ^ 2 * x₁ + d₂ * g₂ 0 := fun x₁ dx₁ ↦ by
    have h := heq x₁ dx₁
    rw [eq_affine_of_deriv_const hg₁ hderiv₁, eq_affine_of_deriv_const hg₂ hderiv₂] at h
    linarith
  have h00 := hpoly 0 0
  have hd_eq : d₁ = d₂ := sub_eq_zero.mp ((mul_eq_zero.mp
    (show 2 * a * (d₁ - d₂) = 0 by linarith [hpoly 0 1])).resolve_left
      (mul_ne_zero two_ne_zero ha))
  rw [hd_eq] at h00
  have hb_eq : g₁ 0 = g₂ 0 := sub_eq_zero.mp
    ((mul_eq_zero.mp (show d₂ * (g₁ 0 - g₂ 0) = 0 by linarith)).resolve_left (hd_eq ▸ hd₁))
  refine ⟨hd_eq, funext fun u ↦ ?_⟩
  rw [eq_affine_of_deriv_const hg₁ hderiv₁, eq_affine_of_deriv_const hg₂ hderiv₂, hb_eq]

/-- Full second-derivative form of the constant-`g'` lemma with `deriv g₁ 0 ≠ 0` and `d₁ ≠ 0`. -/
theorem constant_g_prime {g₁ g₂ : ℝ → ℝ} {d₁ d₂ : ℝ} (hd₁ : d₁ ≠ 0)
    (hg₁ : Differentiable ℝ g₁) (hg₂ : Differentiable ℝ g₂)
    (hc₁ : ∃ a₁ : ℝ, ∀ u : ℝ, deriv g₁ u = a₁) (hc₂ : ∃ a₂ : ℝ, ∀ u : ℝ, deriv g₂ u = a₂)
    (ha : deriv g₁ 0 ≠ 0)
    (heq : ∀ x₁ dx₁ ddx₁ : ℝ,
      ddx₁ * deriv g₁ (dx₁ + d₁ * x₁) +
          d₁ * (dx₁ * deriv g₁ (dx₁ + d₁ * x₁) + g₁ (dx₁ + d₁ * x₁)) =
        ddx₁ * deriv g₂ (dx₁ + d₂ * x₁) +
          d₂ * (dx₁ * deriv g₂ (dx₁ + d₂ * x₁) + g₂ (dx₁ + d₂ * x₁))) :
    d₁ = d₂ ∧ g₁ = g₂ := by
  obtain ⟨a₁, ha₁⟩ := hc₁; obtain ⟨a₂, ha₂⟩ := hc₂
  have ha_eq : a₁ = a₂ := by
    have h0 := heq 0 0 0; have h1 := heq 0 0 1
    simp only [ha₁, ha₂, zero_mul, one_mul, zero_add] at h0 h1; linarith
  refine constant_g_prime_reduced (ha₁ 0 ▸ ha) hd₁ hg₁ hg₂ ha₁ (fun u ↦ (ha₂ u).trans ha_eq.symm)
    fun x₁ dx₁ ↦ ?_
  have h := heq x₁ dx₁ 0
  simp only [ha₁, ha₂, ← ha_eq, zero_mul, zero_add] at h
  convert h using 2 <;> ring

end InverseDerivativeLemmas

section MutualActivationModelsAndSndObs

/-- Vector field of the single-parameter mutual activation model `(f(X₂) - d X₁, X₁ - d X₂)`. -/
def mutualAct1VectorField (θ : (ℝ → ℝ) × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (θ.1 p.2 - θ.2 * p.1, p.1 - θ.2 * p.2)

theorem mutualAct1VectorField_def (θ : (ℝ → ℝ) × ℝ) :
    mutualAct1VectorField θ = fun p : ℝ × ℝ ↦ (θ.1 p.2 - θ.2 * p.1, p.1 - θ.2 * p.2) := by rfl

@[simp] theorem mutualAct1VectorField_apply (θ : (ℝ → ℝ) × ℝ) (p : ℝ × ℝ) :
    mutualAct1VectorField θ p = (θ.1 p.2 - θ.2 * p.1, p.1 - θ.2 * p.2) := by rfl

/-- `C¹` admissible configuration space for `mutualAct1VectorField`. -/
def mutualAct1Admissible : Set ((ℝ → ℝ) × ℝ) := {θ | ContDiff ℝ 1 θ.1}

theorem mutualAct1Admissible_def :
    mutualAct1Admissible = {θ : (ℝ → ℝ) × ℝ | ContDiff ℝ 1 θ.1} := by rfl

@[simp] theorem mem_mutualAct1Admissible_iff {θ : (ℝ → ℝ) × ℝ} :
    θ ∈ mutualAct1Admissible ↔ ContDiff ℝ 1 θ.1 := by rfl

/-- Locally invertible admissible configuration space for `mutualAct1VectorField`. -/
def mutualAct1InvAdmissible : Set ((ℝ → ℝ) × ℝ) := {θ | IsLocallyInvertible θ.1}

theorem mutualAct1InvAdmissible_def :
    mutualAct1InvAdmissible = {θ : (ℝ → ℝ) × ℝ | IsLocallyInvertible θ.1} := by rfl

@[simp] theorem mem_mutualAct1InvAdmissible_iff {θ : (ℝ → ℝ) × ℝ} :
    θ ∈ mutualAct1InvAdmissible ↔ IsLocallyInvertible θ.1 := by rfl

/-- Vector field of the two-parameter mutual activation model `(f(X₂) - c X₁, X₁ - d X₂)`. -/
def mutualAct2VectorField (θ : (ℝ → ℝ) × ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (θ.1 p.2 - θ.2.1 * p.1, p.1 - θ.2.2 * p.2)

theorem mutualAct2VectorField_def (θ : (ℝ → ℝ) × ℝ × ℝ) :
    mutualAct2VectorField θ = fun p : ℝ × ℝ ↦ (θ.1 p.2 - θ.2.1 * p.1, p.1 - θ.2.2 * p.2) := by rfl

@[simp] theorem mutualAct2VectorField_apply (θ : (ℝ → ℝ) × ℝ × ℝ) (p : ℝ × ℝ) :
    mutualAct2VectorField θ p = (θ.1 p.2 - θ.2.1 * p.1, p.1 - θ.2.2 * p.2) := by rfl

/-- `C¹` admissible configuration space for `mutualAct2VectorField`. -/
def mutualAct2Admissible : Set ((ℝ → ℝ) × ℝ × ℝ) := {θ | ContDiff ℝ 1 θ.1}

theorem mutualAct2Admissible_def :
    mutualAct2Admissible = {θ : (ℝ → ℝ) × ℝ × ℝ | ContDiff ℝ 1 θ.1} := by rfl

@[simp] theorem mem_mutualAct2Admissible_iff {θ : (ℝ → ℝ) × ℝ × ℝ} :
    θ ∈ mutualAct2Admissible ↔ ContDiff ℝ 1 θ.1 := by rfl

/-- Locally invertible admissible configuration space for `mutualAct2VectorField`. -/
def mutualAct2InvAdmissible : Set ((ℝ → ℝ) × ℝ × ℝ) := {θ | IsLocallyInvertible θ.1}

theorem mutualAct2InvAdmissible_def :
    mutualAct2InvAdmissible = {θ : (ℝ → ℝ) × ℝ × ℝ | IsLocallyInvertible θ.1} := by rfl

@[simp] theorem mem_mutualAct2InvAdmissible_iff {θ : (ℝ → ℝ) × ℝ × ℝ} :
    θ ∈ mutualAct2InvAdmissible ↔ IsLocallyInvertible θ.1 := by rfl

/-- Fixed-slope locally invertible admissible space for the affine subcase of `mutualAct2`. -/
def mutualAct2FixedSlopeAdmissible (s : ℝ) : Set ((ℝ → ℝ) × ℝ × ℝ) :=
  {θ | IsLocallyInvertible θ.1 ∧ deriv θ.1 0 = s}

theorem mutualAct2FixedSlopeAdmissible_def (s : ℝ) :
    mutualAct2FixedSlopeAdmissible s =
      {θ : (ℝ → ℝ) × ℝ × ℝ | IsLocallyInvertible θ.1 ∧ deriv θ.1 0 = s} := by rfl

@[simp] theorem mem_mutualAct2FixedSlopeAdmissible_iff {s : ℝ} {θ : (ℝ → ℝ) × ℝ × ℝ} :
    θ ∈ mutualAct2FixedSlopeAdmissible s ↔ IsLocallyInvertible θ.1 ∧ deriv θ.1 0 = s := by rfl

private lemma contDiff_mutualAct2VectorField {θ : (ℝ → ℝ) × ℝ × ℝ} (hf : ContDiff ℝ 1 θ.1) :
    ContDiff ℝ 1 (mutualAct2VectorField θ) := by
  rw [mutualAct2VectorField_def]
  exact ((hf.comp contDiff_snd).sub (contDiff_const.mul contDiff_fst)).prodMk
    (contDiff_fst.sub (contDiff_const.mul contDiff_snd))

/-- Second-order input-output identity `X₂'' = -(c + d) X₂' + f(X₂) - c d X₂`. -/
theorem mutualAct2_snd_input_output_eq (θ : (ℝ → ℝ) × ℝ × ℝ) {J : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsAutonomousSolutionOn (mutualAct2VectorField θ) J γ) {t : ℝ} (ht : t ∈ J) :
    deriv (deriv (Prod.snd ∘ γ)) t =
      -(θ.2.1 + θ.2.2) * deriv (Prod.snd ∘ γ) t + θ.1 (γ t).2 - θ.2.1 * θ.2.2 * (γ t).2 := by
  have hd1 : ∀ s ∈ J, deriv (Prod.snd ∘ γ) s = (γ s).1 - θ.2.2 * (γ s).2 :=
    fun s hs ↦ (hγ.hasDerivAt_snd hs).deriv
  have hd2 := (hγ.hasDerivAt_fst ht).sub ((hγ.hasDerivAt_snd ht).const_mul θ.2.2)
  rw [eq_deriv_of_hasDerivAt_on_open hγ.isOpen ht hd1 hd2, hd1 t ht]
  simp only [mutualAct2VectorField_apply]; ring

/-- Second-order input-output identity `X₂'' = -2 d X₂' - d ^ 2 X₂ + f(X₂)`. -/
theorem mutualAct1_snd_input_output_eq (θ : (ℝ → ℝ) × ℝ) {J : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsAutonomousSolutionOn (mutualAct1VectorField θ) J γ) {t : ℝ} (ht : t ∈ J) :
    deriv (deriv (Prod.snd ∘ γ)) t =
      -2 * θ.2 * deriv (Prod.snd ∘ γ) t - θ.2 ^ 2 * (γ t).2 + θ.1 (γ t).2 := by
  linarith [mutualAct2_snd_input_output_eq (θ.1, θ.2, θ.2) hγ ht]

private lemma mutualAct2_snd_invariants_of_sameObservedOutputs {θ₁ θ₂ : (ℝ → ℝ) × ℝ × ℝ}
    (hf₁ : ContDiff ℝ 1 θ₁.1)
    (hsame : SameObservedOutputs mutualAct2VectorField Prod.snd Prod.snd θ₁ θ₂) :
    θ₁.2.1 + θ₁.2.2 = θ₂.2.1 + θ₂.2.2 ∧
      ∀ y : ℝ, θ₁.1 y - θ₁.2.1 * θ₁.2.2 * y = θ₂.1 y - θ₂.2.1 * θ₂.2.2 * y := by
  have hjet : ∀ y₀ v₀ : ℝ,
      -(θ₁.2.1 + θ₁.2.2) * v₀ + θ₁.1 y₀ - θ₁.2.1 * θ₁.2.2 * y₀ =
        -(θ₂.2.1 + θ₂.2.2) * v₀ + θ₂.1 y₀ - θ₂.2.1 * θ₂.2.2 * y₀ := fun y₀ v₀ ↦ by
    obtain ⟨J, γ₁, γ₂, hγ₁, hγ₁0, hγ₂, _, hout⟩ :=
      hsame.exists_trajectory_from (contDiff_mutualAct2VectorField hf₁) (v₀ + θ₁.2.2 * y₀, y₀)
    obtain ⟨hy0, hdy0, hddy0⟩ := eq_jet2_of_eqOn_open_zero (y₁ := Prod.snd ∘ γ₂)
      (y₂ := Prod.snd ∘ γ₁) hγ₁.isOpen hγ₁.zero_mem (fun t ht ↦ hout t ht)
    have hio₁ := mutualAct2_snd_input_output_eq θ₁ hγ₁ hγ₁.zero_mem
    have hio₂ := mutualAct2_snd_input_output_eq θ₂ hγ₂ hγ₂.zero_mem
    have hv₁ : deriv (Prod.snd ∘ γ₁) 0 = v₀ := by
      have hd := (hγ₁.hasDerivAt_snd hγ₁.zero_mem).deriv
      change deriv (Prod.snd ∘ γ₁) 0 = _ at hd
      rw [hd, hγ₁0]; dsimp only [mutualAct2VectorField]; ring
    have hy₁ : (γ₁ 0).2 = y₀ := congrArg Prod.snd hγ₁0
    change (γ₂ 0).2 = (γ₁ 0).2 at hy0
    rw [hy0, hy₁, hdy0, hv₁, hddy0] at hio₂; rw [hy₁, hv₁] at hio₁; linarith
  exact ⟨by linarith [hjet 0 0, hjet 0 1], fun y ↦ by linarith [hjet y 0]⟩

/-- When only `X₂` is observed in `mutualAct1VectorField`, `f` is globally identifiable. -/
theorem mutualAct1_case1_f_globallyIdentifiable {θ₁ : (ℝ → ℝ) × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct1Admissible) :
    IsGloballyIdentifiable mutualAct1Admissible mutualAct1VectorField Prod.snd Prod.snd
      Prod.fst θ₁ := by
  refine isGloballyIdentifiable_iff.mpr ⟨hθ₁, fun θ₂ _ hsame ↦ funext fun y ↦ ?_⟩
  have hsame' := (sameObservedOutputs_comp_param (F := mutualAct2VectorField)
    (fun θ : (ℝ → ℝ) × ℝ ↦ (θ.1, θ.2, θ.2))).mp hsame
  obtain ⟨hsum, hent⟩ :=
    mutualAct2_snd_invariants_of_sameObservedOutputs (mem_mutualAct1Admissible_iff.mp hθ₁) hsame'
  have hd : θ₁.2 = θ₂.2 := by dsimp only at hsum; linarith
  have hy := hent y; dsimp only at hy; rw [hd] at hy; linarith

/-- When only `X₂` is observed in `mutualAct1VectorField`, `d` is globally identifiable. -/
theorem mutualAct1_case1_d_globallyIdentifiable {θ₁ : (ℝ → ℝ) × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct1Admissible) :
    IsGloballyIdentifiable mutualAct1Admissible mutualAct1VectorField Prod.snd Prod.snd
      Prod.snd θ₁ := by
  refine isGloballyIdentifiable_iff.mpr ⟨hθ₁, fun θ₂ _ hsame ↦ ?_⟩
  have hsame' := (sameObservedOutputs_comp_param (F := mutualAct2VectorField)
    (fun θ : (ℝ → ℝ) × ℝ ↦ (θ.1, θ.2, θ.2))).mp hsame
  obtain ⟨hsum, _⟩ :=
    mutualAct2_snd_invariants_of_sameObservedOutputs (mem_mutualAct1Admissible_iff.mp hθ₁) hsame'
  dsimp only at hsum; linarith

/-- Explicit one-parameter family of observationally equivalent triples when `X₂` is observed. -/
theorem mutualAct2_case4_sameObservedOutputs (f₁ : ℝ → ℝ) (c₁ d₁ c₂ : ℝ) :
    SameObservedOutputs mutualAct2VectorField Prod.snd Prod.snd (f₁, c₁, d₁)
      (fun x ↦ f₁ x + (c₂ * c₁ + c₂ * d₁ - c₂ ^ 2 - c₁ * d₁) * x, c₂, c₁ + d₁ - c₂) := by
  let d₂ : ℝ := c₁ + d₁ - c₂
  refine sameObservedOutputs_of_conjugacy
    (fun p ↦ hasFDerivAt_linear_snd (d₂ - d₁) p) (fun p ↦ hasFDerivAt_linear_snd (d₁ - d₂) p)
    (fun p ↦ ?_) (fun p ↦ ?_) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) <;>
  · ext <;>
    · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        mutualAct2VectorField_apply]
      dsimp only [d₂]; ring

/-- When only `X₂` is observed in `mutualAct2VectorField`, `c + d` is globally identifiable. -/
theorem mutualAct2_case4_sum_globallyIdentifiable {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2Admissible) :
    IsGloballyIdentifiable mutualAct2Admissible mutualAct2VectorField Prod.snd Prod.snd
      (fun θ ↦ θ.2.1 + θ.2.2) θ₁ :=
  isGloballyIdentifiable_iff.mpr ⟨hθ₁, fun _ _ hsame ↦
    (mutualAct2_snd_invariants_of_sameObservedOutputs
      (mem_mutualAct2Admissible_iff.mp hθ₁) hsame).1⟩

/-- When only `X₂` is observed in `mutualAct2VectorField`, `x ↦ f(x) - c * d * x` is globally
identifiable. -/
theorem mutualAct2_case4_entangled_globallyIdentifiable {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2Admissible) :
    IsGloballyIdentifiable mutualAct2Admissible mutualAct2VectorField Prod.snd Prod.snd
      (fun θ x ↦ θ.1 x - θ.2.1 * θ.2.2 * x) θ₁ :=
  isGloballyIdentifiable_iff.mpr ⟨hθ₁, fun _ _ hsame ↦ funext
    (mutualAct2_snd_invariants_of_sameObservedOutputs
      (mem_mutualAct2Admissible_iff.mp hθ₁) hsame).2⟩

/-- When only `X₂` is observed in `mutualAct2VectorField`, `f` is structurally non-identifiable on
every bounded evaluation domain `S ⊆ ℝ`. -/
theorem mutualAct2_case4_f_structurallyNonIdentifiableOn {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2Admissible) {S : Set ℝ} (hS : Bornology.IsBounded S) :
    IsStructurallyNonIdentifiableOn mutualAct2Admissible mutualAct2VectorField Prod.snd Prod.snd
      Prod.fst S θ₁ := by
  rw [isStructurallyNonIdentifiableOn_iff, isLocallyIdentifiableOn_iff]
  refine ⟨hθ₁, fun ⟨_, ε, hε, hloc⟩ ↦ ?_⟩
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hS
  let M : ℝ := max r 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have hS_le : ∀ x ∈ S, |x| ≤ M := fun x hx ↦ by
    have hm := hr hx; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
    exact hm.trans (le_max_left r 1)
  let gap : ℝ := if θ₁.2.2 = θ₁.2.1 then 1 else |θ₁.2.2 - θ₁.2.1| / 2
  have hgap_pos : 0 < gap := by
    dsimp only [gap]; split_ifs with heq
    · exact zero_lt_one
    · exact half_pos (abs_sub_pos.mpr heq)
  let B : ℝ := |θ₁.2.2 - θ₁.2.1| + 1
  have hB_pos : 0 < B := by positivity
  let δ : ℝ := min gap (ε / (4 * B * M))
  have hδ_pos : 0 < δ := lt_min hgap_pos (div_pos hε (by positivity))
  let c₂ : ℝ := θ₁.2.1 + δ
  let κ : ℝ := c₂ * θ₁.2.1 + c₂ * θ₁.2.2 - c₂ ^ 2 - θ₁.2.1 * θ₁.2.2
  let f₂ : ℝ → ℝ := fun x ↦ θ₁.1 x + κ * x
  have hθ₂ : (f₂, c₂, θ₁.2.1 + θ₁.2.2 - c₂) ∈ mutualAct2Admissible :=
    mem_mutualAct2Admissible_iff.mpr
      ((mem_mutualAct2Admissible_iff.mp hθ₁).add (contDiff_const.mul contDiff_id))
  have hsame : SameObservedOutputs mutualAct2VectorField Prod.snd Prod.snd θ₁
      (f₂, c₂, θ₁.2.1 + θ₁.2.2 - c₂) := by
    rcases θ₁ with ⟨f₁, c₁, d₁⟩; exact mutualAct2_case4_sameObservedOutputs f₁ c₁ d₁ c₂
  have hκ_eq : κ = δ * (θ₁.2.2 - θ₁.2.1 - δ) := by dsimp only [κ, c₂]; ring
  have hκ_ne : κ ≠ 0 := by
    rw [hκ_eq]; refine mul_ne_zero hδ_pos.ne' ?_
    have hδ_le_gap : δ ≤ gap := min_le_left _ _
    dsimp only [gap] at hδ_le_gap; split_ifs at hδ_le_gap with heq
    · rw [heq]; linarith
    · intro hsub
      have h1 : θ₁.2.2 - θ₁.2.1 = δ := by linarith
      have h2 : |θ₁.2.2 - θ₁.2.1| = δ := by rw [h1, abs_of_pos hδ_pos]
      linarith [abs_sub_pos.mpr heq]
  have hκ_bound : |κ| * M < ε := by
    rw [hκ_eq, abs_mul, abs_of_pos hδ_pos]
    have hδ_le_B : δ ≤ B := by
      have hδ_le_gap : δ ≤ gap := min_le_left _ _
      dsimp only [gap, B] at hδ_le_gap ⊢
      split_ifs at hδ_le_gap with heq <;> linarith [abs_nonneg (θ₁.2.2 - θ₁.2.1)]
    have hsub_le2 : |θ₁.2.2 - θ₁.2.1 - δ| ≤ 2 * B := by
      have h1 := abs_sub (θ₁.2.2 - θ₁.2.1) δ
      rw [abs_of_pos hδ_pos] at h1; dsimp only [B] at hδ_le_B ⊢; linarith
    have hδ_le : δ * (4 * B * M) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le2 hδ_pos.le) hM_pos.le]
  have hsup : supEdistOn S θ₁.1 f₂ < ENNReal.ofReal ε := by
    refine supEdistOn_lt_ofReal_of_le (mul_nonneg (abs_nonneg κ) hM_pos.le) hκ_bound fun x hx ↦ ?_
    rw [show θ₁.1 x - f₂ x = -κ * x by dsimp only [f₂]; ring, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (hS_le x hx) (abs_nonneg κ)
  have h1 := congrFun (hloc _ hθ₂ hsame hsup) 1
  dsimp only [f₂] at h1; exact hκ_ne (by linarith)

/-- When only `X₂` is observed in `mutualAct2VectorField`, `f` is globally non-identifiable. -/
theorem mutualAct2_case4_f_globallyNonIdentifiable {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2Admissible) :
    IsGloballyNonIdentifiable mutualAct2Admissible mutualAct2VectorField Prod.snd Prod.snd
      Prod.fst θ₁ :=
  (mutualAct2_case4_f_structurallyNonIdentifiableOn hθ₁
    Bornology.isBounded_empty).isGloballyNonIdentifiable

/-- When only `X₂` is observed in `mutualAct2VectorField`, `c` is globally non-identifiable. -/
theorem mutualAct2_case4_c_globallyNonIdentifiable {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2Admissible) :
    IsGloballyNonIdentifiable mutualAct2Admissible mutualAct2VectorField Prod.snd Prod.snd
      (fun θ ↦ θ.2.1) θ₁ := by
  rcases θ₁ with ⟨f₁, c₁, d₁⟩; let c₂ : ℝ := c₁ + 1
  exact isGloballyNonIdentifiable_iff.mpr ⟨hθ₁,
    (fun x ↦ f₁ x + (c₂ * c₁ + c₂ * d₁ - c₂ ^ 2 - c₁ * d₁) * x, c₂, c₁ + d₁ - c₂),
    mem_mutualAct2Admissible_iff.mpr
      ((mem_mutualAct2Admissible_iff.mp hθ₁).add (contDiff_const.mul contDiff_id)),
    mutualAct2_case4_sameObservedOutputs f₁ c₁ d₁ c₂, by dsimp only [c₂]; linarith⟩

/-- When only `X₂` is observed in `mutualAct2VectorField`, `d` is globally non-identifiable. -/
theorem mutualAct2_case4_d_globallyNonIdentifiable {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2Admissible) :
    IsGloballyNonIdentifiable mutualAct2Admissible mutualAct2VectorField Prod.snd Prod.snd
      (fun θ ↦ θ.2.2) θ₁ := by
  rcases θ₁ with ⟨f₁, c₁, d₁⟩; let c₂ : ℝ := c₁ + 1
  exact isGloballyNonIdentifiable_iff.mpr ⟨hθ₁,
    (fun x ↦ f₁ x + (c₂ * c₁ + c₂ * d₁ - c₂ ^ 2 - c₁ * d₁) * x, c₂, c₁ + d₁ - c₂),
    mem_mutualAct2Admissible_iff.mpr
      ((mem_mutualAct2Admissible_iff.mp hθ₁).add (contDiff_const.mul contDiff_id)),
    mutualAct2_case4_sameObservedOutputs f₁ c₁ d₁ c₂, by dsimp only [c₂]; linarith⟩

private lemma mutualAct2_knownIC_eq_of_sameObservedOutputs {θ₁ θ₂ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2Admissible)
    (hsame : SameObservedOutputs mutualAct2VectorField Prod.snd id θ₁ θ₂) : θ₁ = θ₂ := by
  have hf₁ := mem_mutualAct2Admissible_iff.mp hθ₁
  obtain ⟨J, γ₁, γ₂, hγ₁, hγ₁0, hγ₂, hic, hout⟩ :=
    hsame.exists_trajectory_from (contDiff_mutualAct2VectorField hf₁) (0, 1)
  obtain ⟨_, hdy0, _⟩ := eq_jet2_of_eqOn_open_zero (y₁ := Prod.snd ∘ γ₂) (y₂ := Prod.snd ∘ γ₁)
    hγ₁.isOpen hγ₁.zero_mem (fun t ht ↦ hout t ht)
  have hd1 : deriv (Prod.snd ∘ γ₁) 0 = -θ₁.2.2 := by
    have hd := (hγ₁.hasDerivAt_snd hγ₁.zero_mem).deriv
    change deriv (Prod.snd ∘ γ₁) 0 = _ at hd
    rw [hd, hγ₁0]; dsimp only [mutualAct2VectorField]; ring
  have hd2 : deriv (Prod.snd ∘ γ₂) 0 = -θ₂.2.2 := by
    have hd := (hγ₂.hasDerivAt_snd hγ₂.zero_mem).deriv
    change deriv (Prod.snd ∘ γ₂) 0 = _ at hd; change γ₂ 0 = (0, 1) at hic
    rw [hd, hic]; dsimp only [mutualAct2VectorField]; ring
  have hd_eq : θ₁.2.2 = θ₂.2.2 := by linarith
  obtain ⟨hsum, hent⟩ := mutualAct2_snd_invariants_of_sameObservedOutputs hf₁
    (hsame.map_obs id Prod.snd)
  have hc_eq : θ₁.2.1 = θ₂.2.1 := by linarith
  have hf_eq : θ₁.1 = θ₂.1 := funext fun y ↦ by
    have hy := hent y; rw [hc_eq, hd_eq] at hy; linarith
  rcases θ₁ with ⟨f₁, c₁, d₁⟩; rcases θ₂ with ⟨f₂, c₂, d₂⟩
  dsimp only at hf_eq hc_eq hd_eq; rw [hf_eq, hc_eq, hd_eq]

/-- With `X₂` observed and known initial state (`icObs = id`), `f` is globally identifiable. -/
theorem mutualAct2_knownIC_f_globallyIdentifiable {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2Admissible) :
    IsGloballyIdentifiable mutualAct2Admissible mutualAct2VectorField Prod.snd id Prod.fst θ₁ :=
  isGloballyIdentifiable_iff.mpr ⟨hθ₁, fun _ _ hsame ↦
    congrArg Prod.fst (mutualAct2_knownIC_eq_of_sameObservedOutputs hθ₁ hsame)⟩

/-- With `X₂` observed and known initial state (`icObs = id`), `c` is globally identifiable. -/
theorem mutualAct2_knownIC_c_globallyIdentifiable {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2Admissible) :
    IsGloballyIdentifiable mutualAct2Admissible mutualAct2VectorField Prod.snd id
      (fun θ ↦ θ.2.1) θ₁ :=
  isGloballyIdentifiable_iff.mpr ⟨hθ₁, fun _ _ hsame ↦
    congrArg (fun θ ↦ θ.2.1) (mutualAct2_knownIC_eq_of_sameObservedOutputs hθ₁ hsame)⟩

/-- With `X₂` observed and known initial state (`icObs = id`), `d` is globally identifiable. -/
theorem mutualAct2_knownIC_d_globallyIdentifiable {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2Admissible) :
    IsGloballyIdentifiable mutualAct2Admissible mutualAct2VectorField Prod.snd id
      (fun θ ↦ θ.2.2) θ₁ :=
  isGloballyIdentifiable_iff.mpr ⟨hθ₁, fun _ _ hsame ↦
    congrArg (fun θ ↦ θ.2.2) (mutualAct2_knownIC_eq_of_sameObservedOutputs hθ₁ hsame)⟩

end MutualActivationModelsAndSndObs

section MutualActivationFstObs

private lemma deriv_affine (s t y : ℝ) : deriv (fun z : ℝ ↦ s * z + t) y = s :=
  (((hasDerivAt_id' y).const_mul s).add_const t).deriv.trans (mul_one s)

private lemma mutualAct2_fst_deriv2_eq {θ : (ℝ → ℝ) × ℝ × ℝ} (hf : ContDiff ℝ 1 θ.1)
    {J : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsAutonomousSolutionOn (mutualAct2VectorField θ) J γ) {t : ℝ} (ht : t ∈ J) :
    deriv (deriv (Prod.fst ∘ γ)) t =
      deriv θ.1 (γ t).2 * ((γ t).1 - θ.2.2 * (γ t).2) -
        θ.2.1 * (θ.1 (γ t).2 - θ.2.1 * (γ t).1) := by
  have hd1 : ∀ s ∈ J, deriv (Prod.fst ∘ γ) s = θ.1 (γ s).2 - θ.2.1 * (γ s).1 :=
    fun s hs ↦ (hγ.hasDerivAt_fst hs).deriv
  have hf' := (hf.differentiable one_ne_zero (γ t).2).hasDerivAt
  exact eq_deriv_of_hasDerivAt_on_open hγ.isOpen ht hd1
    ((hf'.comp t (hγ.hasDerivAt_snd ht)).sub ((hγ.hasDerivAt_fst ht).const_mul θ.2.1))

private def jet2Rel (f₁ f₂ : ℝ → ℝ) (c₁ d₁ c₂ d₂ x₁ y₁ y₂ : ℝ) : Prop :=
  deriv f₂ y₂ * (x₁ - d₂ * y₂) - c₂ * (f₁ y₁ - c₁ * x₁) =
    deriv f₁ y₁ * (x₁ - d₁ * y₁) - c₁ * (f₁ y₁ - c₁ * x₁)

private lemma isClosed_jet2Rel {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (c₁ d₁ c₂ d₂ : ℝ) :
    IsClosed {q : (ℝ × ℝ) × ℝ | jet2Rel f₁ f₂ c₁ d₁ c₂ d₂ q.1.1 q.1.2 q.2} := by
  have hx₁ : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) := continuous_fst.comp continuous_fst
  have hy₁ : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) := continuous_snd.comp continuous_fst
  exact isClosed_eq
    ((((hf₂.continuous_deriv le_rfl).comp continuous_snd).mul
        (hx₁.sub (continuous_const.mul continuous_snd))).sub
      (continuous_const.mul ((hf₁.continuous.comp hy₁).sub (continuous_const.mul hx₁))))
    ((((hf₁.continuous_deriv le_rfl).comp hy₁).mul (hx₁.sub (continuous_const.mul hy₁))).sub
      (continuous_const.mul ((hf₁.continuous.comp hy₁).sub (continuous_const.mul hx₁))))

private lemma mutualAct2_fst_jet_match {f₁ f₂ : ℝ → ℝ} {c₁ d₁ c₂ d₂ : ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (hsame : SameObservedOutputs mutualAct2VectorField Prod.fst Prod.fst
      (f₁, c₁, d₁) (f₂, c₂, d₂)) (x₁ y₁ : ℝ) :
    ∃ y₂ : ℝ, f₂ y₂ = f₁ y₁ + (c₂ - c₁) * x₁ ∧ jet2Rel f₁ f₂ c₁ d₁ c₂ d₂ x₁ y₁ y₂ := by
  obtain ⟨J, γ₁, γ₂, hγ₁, hγ₁0, hγ₂, hic, hout⟩ :=
    hsame.exists_trajectory_from (contDiff_mutualAct2VectorField hf₁) (x₁, y₁)
  obtain ⟨_, hdx0, hddx0⟩ := eq_jet2_of_eqOn_open_zero (y₁ := Prod.fst ∘ γ₂) (y₂ := Prod.fst ∘ γ₁)
    hγ₁.isOpen hγ₁.zero_mem (fun t ht ↦ hout t ht)
  have hx₂0 : (γ₂ 0).1 = x₁ := hic
  have hd₁ := (hγ₁.hasDerivAt_fst hγ₁.zero_mem).deriv
  have hd₂ := (hγ₂.hasDerivAt_fst hγ₂.zero_mem).deriv
  change deriv (Prod.fst ∘ γ₁) 0 = _ at hd₁; change deriv (Prod.fst ∘ γ₂) 0 = _ at hd₂
  rw [hd₁, hd₂, hγ₁0] at hdx0; dsimp only [mutualAct2VectorField] at hdx0; rw [hx₂0] at hdx0
  refine ⟨(γ₂ 0).2, by linarith, ?_⟩
  rw [mutualAct2_fst_deriv2_eq hf₂ hγ₂ hγ₂.zero_mem,
    mutualAct2_fst_deriv2_eq hf₁ hγ₁ hγ₁.zero_mem, hγ₁0] at hddx0
  dsimp only [jet2Rel] at hddx0 ⊢; rw [hx₂0, hdx0] at hddx0; exact hddx0

private lemma mutualAct2_c_eq_of_nonAffine {f₁ f₂ : ℝ → ℝ} {c₁ d₁ c₂ d₂ : ℝ}
    (hf₁ : IsLocallyInvertible f₁) (hf₂ : IsLocallyInvertible f₂) (hnaff : ¬ IsAffineRealFun f₁)
    (hsame : SameObservedOutputs mutualAct2VectorField Prod.fst Prod.fst
      (f₁, c₁, d₁) (f₂, c₂, d₂)) : c₁ = c₂ := by
  by_contra hc_ne
  have hδ : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hc_ne)
  obtain ⟨a₁, b₁, hab₁, hreg₁⟩ := hf₁.exists_Ioo_deriv_and_second_deriv_ne_zero hnaff
  obtain ⟨α₁, β₁, α₂, β₂, q₁, q₂, η, hαβ₁, haα₂, hαβ₂, hβb₁, hq_reg, hη⟩ :=
    exists_open_rect_local_branch hf₁ hf₂ hab₁ (fun y hy ↦ (hreg₁ y hy).1) (c₂ - c₁)
      (isClosed_jet2Rel hf₁.contDiff hf₂.contDiff c₁ d₁ c₂ d₂)
      (fun x₁ y₁ _ ↦ mutualAct2_fst_jet_match hf₁.contDiff hf₂.contDiff hsame x₁ y₁)
  obtain ⟨y_m, ρ, v_a, step, z_a, z_b, hstep, hym_I, hI_ab, hrel⟩ :
      ∃ y_m ρ v_a step z_a z_b : ℝ, 0 < step ∧ y_m ∈ Ioo (y_m - ρ) (y_m + ρ) ∧
        (∀ y ∈ Ioo (y_m - ρ) (y_m + ρ), y ∈ Ioo a₁ b₁) ∧
        ∀ y ∈ Ioo (y_m - ρ) (y_m + ρ),
          jet2Rel f₁ f₂ c₁ d₁ c₂ d₂ ((v_a - f₁ y) / (c₂ - c₁)) y z_a ∧
            jet2Rel f₁ f₂ c₁ d₁ c₂ d₂ ((v_a - f₁ y) / (c₂ - c₁) + step) y z_b := by
    let δ : ℝ := c₂ - c₁
    let x_m : ℝ := (α₁ + β₁) / 2
    let y_m : ℝ := (α₂ + β₂) / 2
    let step : ℝ := (β₁ - α₁) / 6
    have hstep : 0 < step := by dsimp only [step]; linarith
    let v_a : ℝ := f₁ y_m + δ * x_m
    obtain ⟨ρ₀, hρ₀, hball_f₁⟩ := Metric.continuousAt_iff.mp
      hf₁.contDiff.continuous.continuousAt (|δ| * step) (mul_pos (abs_pos.mpr hδ) hstep)
    let ρ : ℝ := min ρ₀ ((β₂ - α₂) / 2)
    have hρ : 0 < ρ := lt_min hρ₀ (by linarith)
    have hym_I : y_m ∈ Ioo (y_m - ρ) (y_m + ρ) := ⟨by linarith, by linarith⟩
    have hI_sub : ∀ y ∈ Ioo (y_m - ρ) (y_m + ρ), y ∈ Ioo α₂ β₂ := fun y hy ↦ by
      have hle : ρ ≤ (β₂ - α₂) / 2 := min_le_right _ _
      dsimp only [y_m] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hx_mem : ∀ y ∈ Ioo (y_m - ρ) (y_m + ρ),
        (v_a - f₁ y) / δ ∈ Ioo α₁ β₁ ∧ (v_a - f₁ y) / δ + step ∈ Ioo α₁ β₁ := fun y hy ↦ by
      have hdist_y : dist y y_m < ρ₀ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1, min_le_left ρ₀ ((β₂ - α₂) / 2)],
          by linarith [hy.2, min_le_left ρ₀ ((β₂ - α₂) / 2)]⟩
      have hf_lt : |f₁ y - f₁ y_m| < |δ| * step := by simpa [Real.dist_eq] using hball_f₁ hdist_y
      have hxa_abs : |(v_a - f₁ y) / δ - x_m| < step := by
        rw [show (v_a - f₁ y) / δ - x_m = (f₁ y_m - f₁ y) / δ by
          dsimp only [v_a, δ]; field_simp [hδ]; ring, abs_div, abs_sub_comm]
        exact (div_lt_iff₀ (abs_pos.mpr hδ)).mpr (by linarith)
      rw [abs_lt] at hxa_abs
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [x_m, step] at hxa_abs ⊢ <;> linarith
    let z_a : ℝ := η ((v_a - f₁ y_m) / δ) y_m
    let z_b : ℝ := η ((v_a - f₁ y_m) / δ + step) y_m
    have hza_s := hη _ (hx_mem y_m hym_I).1 y_m (hI_sub y_m hym_I)
    have hzb_s := hη _ (hx_mem y_m hym_I).2 y_m (hI_sub y_m hym_I)
    have hinj₂ := injOn_Icc_of_deriv_ne_zero hf₂.contDiff hq_reg
    refine ⟨y_m, ρ, v_a, step, z_a, z_b, hstep, hym_I,
      fun y hy ↦ ⟨lt_of_le_of_lt haα₂ (hI_sub y hy).1, lt_of_lt_of_le (hI_sub y hy).2 hβb₁⟩,
      fun y hy ↦ ?_⟩
    have ha := hη _ (hx_mem y hy).1 y (hI_sub y hy)
    have hb := hη _ (hx_mem y hy).2 y (hI_sub y hy)
    rw [hinj₂ ha.1 hza_s.1
      (by rw [ha.2.1, hza_s.2.1]; dsimp only [δ]; field_simp [hδ]; ring)] at ha
    rw [hinj₂ hb.1 hzb_s.1
      (by rw [hb.2.1, hzb_s.2.1]; dsimp only [δ]; field_simp [hδ]; ring)] at hb
    exact ⟨ha.2.2, hb.2.2⟩
  obtain ⟨K₁, K₂, hdf₁_aff⟩ :
      ∃ K₁ K₂ : ℝ, ∀ y ∈ Ioo (y_m - ρ) (y_m + ρ), deriv f₁ y = K₁ * f₁ y + K₂ := by
    refine ⟨-(deriv f₂ z_b - deriv f₂ z_a) * (c₂ - c₁)⁻¹ * step⁻¹,
      (deriv f₂ z_b * (v_a * (c₂ - c₁)⁻¹ + step - d₂ * z_b) -
        deriv f₂ z_a * (v_a * (c₂ - c₁)⁻¹ - d₂ * z_a) + c₂ * c₁ * step) * step⁻¹ - c₁ ^ 2,
      fun y hy ↦ ?_⟩
    obtain ⟨hra, hrb⟩ := hrel y hy
    dsimp only [jet2Rel] at hra hrb; rw [div_eq_mul_inv] at hra hrb
    have hsub : step * (deriv f₁ y -
        (-(deriv f₂ z_b - deriv f₂ z_a) * (c₂ - c₁)⁻¹ * step⁻¹ * f₁ y +
          ((deriv f₂ z_b * (v_a * (c₂ - c₁)⁻¹ + step - d₂ * z_b) -
            deriv f₂ z_a * (v_a * (c₂ - c₁)⁻¹ - d₂ * z_a) + c₂ * c₁ * step) * step⁻¹ - c₁ ^ 2))) =
        0 := by
      have hlin : (deriv f₂ z_b * ((v_a - f₁ y) * (c₂ - c₁)⁻¹ + step - d₂ * z_b) -
          c₂ * (f₁ y - c₁ * ((v_a - f₁ y) * (c₂ - c₁)⁻¹ + step))) -
          (deriv f₂ z_a * ((v_a - f₁ y) * (c₂ - c₁)⁻¹ - d₂ * z_a) -
            c₂ * (f₁ y - c₁ * ((v_a - f₁ y) * (c₂ - c₁)⁻¹))) =
          (deriv f₁ y * ((v_a - f₁ y) * (c₂ - c₁)⁻¹ + step - d₁ * y) -
            c₁ * (f₁ y - c₁ * ((v_a - f₁ y) * (c₂ - c₁)⁻¹ + step))) -
          (deriv f₁ y * ((v_a - f₁ y) * (c₂ - c₁)⁻¹ - d₁ * y) -
            c₁ * (f₁ y - c₁ * ((v_a - f₁ y) * (c₂ - c₁)⁻¹))) := by linarith
      have hss : step * step⁻¹ = 1 := mul_inv_cancel₀ hstep.ne'
      linear_combination -hlin +
        ((deriv f₂ z_b - deriv f₂ z_a) * (c₂ - c₁)⁻¹ * f₁ y -
          (deriv f₂ z_b * (v_a * (c₂ - c₁)⁻¹ + step - d₂ * z_b) -
            deriv f₂ z_a * (v_a * (c₂ - c₁)⁻¹ - d₂ * z_a) + c₂ * c₁ * step)) * hss
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hstep.ne')
  by_cases hK₁ : K₁ = 0
  · have hconst : ∀ y ∈ Ioo (y_m - ρ) (y_m + ρ), deriv f₁ y = K₂ := fun y hy ↦ by
      rw [hdf₁_aff y hy, hK₁, zero_mul, zero_add]
    exact (hreg₁ y_m (hI_ab y_m hym_I)).2
      (eq_deriv_of_hasDerivAt_on_open isOpen_Ioo hym_I hconst (hasDerivAt_const y_m K₂))
  · obtain ⟨w, hw_def, hw_eq, hw_ne, hw_deriv⟩ :
        ∃ w : ℝ → ℝ, (∀ y, w y = K₁ * f₁ y + K₂) ∧
          (∀ y ∈ Ioo (y_m - ρ) (y_m + ρ), w y = deriv f₁ y) ∧
          (∀ y ∈ Ioo (y_m - ρ) (y_m + ρ), w y ≠ 0) ∧
          ∀ y ∈ Ioo (y_m - ρ) (y_m + ρ), HasDerivAt w (K₁ * w y) y := by
      refine ⟨fun y ↦ K₁ * f₁ y + K₂, fun _ ↦ rfl, fun y hy ↦ (hdf₁_aff y hy).symm,
        fun y hy ↦ by dsimp only; rw [← hdf₁_aff y hy]; exact (hreg₁ y (hI_ab y hy)).1,
        fun y hy ↦ ?_⟩
      exact ((hdf₁_aff y hy ▸ (hf₁.contDiff.differentiable one_ne_zero y).hasDerivAt).const_mul
        K₁).add_const K₂
    obtain ⟨L₂, L₁, L₀, hL₂_ne, hmul⟩ :
        ∃ L₂ L₁ L₀ : ℝ, L₂ ≠ 0 ∧ ∀ y ∈ Ioo (y_m - ρ) (y_m + ρ),
          d₁ * y * w y = L₂ * (w y * w y) + L₁ * w y + L₀ := by
      let δi : ℝ := (c₂ - c₁)⁻¹; let ki : ℝ := K₁⁻¹; let m_a : ℝ := deriv f₂ z_a
      refine ⟨-(ki * δi),
        v_a * δi + K₂ * ki * δi + (c₂ - c₁) * (ki + c₁ * ki * δi) - m_a * (-ki * δi),
        (c₂ - c₁) * (-K₂ * ki - c₁ * (v_a * δi + K₂ * ki * δi)) -
          m_a * (v_a * δi + K₂ * ki * δi - d₂ * z_a),
        neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hK₁) (inv_ne_zero hδ)), fun y hy ↦ ?_⟩
      obtain ⟨hra, _⟩ := hrel y hy; dsimp only [jet2Rel] at hra
      have hfw : f₁ y = (w y - K₂) * ki := by
        rw [hw_def y]; dsimp only [ki]; field_simp [hK₁]; ring
      rw [← hw_eq y hy, hfw, show (v_a - ((w y - K₂) * ki)) / (c₂ - c₁) =
        (v_a - (w y - K₂) * ki) * δi from div_eq_mul_inv _ _] at hra
      dsimp only [m_a] at hra ⊢; linear_combination hra
    have hquad_zero : ∀ y ∈ Ioo (y_m - ρ) (y_m + ρ),
        L₂ * K₁ * (w y * w y) - d₁ * w y - L₀ * K₁ = 0 := fun y hy ↦ by
      have hw' := hw_deriv y hy
      have hd_lhs := ((hasDerivAt_id' y).const_mul d₁).mul hw'
      have hd_rhs := (((hw'.mul hw').const_mul L₂).add (hw'.const_mul L₁)).add_const L₀
      have hdeq := hd_lhs.deriv.symm.trans
        (eq_deriv_of_hasDerivAt_on_open isOpen_Ioo hy hmul hd_rhs)
      linear_combination -hdeq + K₁ * hmul y hy
    have hlin_const : ∀ y ∈ Ioo (y_m - ρ) (y_m + ρ), 2 * L₂ * K₁ * w y = d₁ := fun y hy ↦ by
      have hw' := hw_deriv y hy
      have hd_q :=
        (((hw'.mul hw').const_mul (L₂ * K₁)).sub (hw'.const_mul d₁)).sub_const (L₀ * K₁)
      have hd0 := (hasDerivAt_const y (0 : ℝ)).deriv.symm.trans
        (eq_deriv_of_hasDerivAt_on_open isOpen_Ioo hy (fun z hz ↦ (hquad_zero z hz).symm) hd_q)
      exact sub_eq_zero.mp ((mul_eq_zero.mp
        (show (2 * L₂ * K₁ * w y - d₁) * (K₁ * w y) = 0 by linarith)).resolve_right
          (mul_ne_zero hK₁ (hw_ne y hy)))
    have hzero_ym : 0 = 2 * L₂ * K₁ * (K₁ * w y_m) :=
      (hasDerivAt_const y_m d₁).deriv.symm.trans
        (eq_deriv_of_hasDerivAt_on_open isOpen_Ioo hym_I (fun z hz ↦ (hlin_const z hz).symm)
          ((hw_deriv y_m hym_I).const_mul (2 * L₂ * K₁)))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hL₂_ne) hK₁)
      (mul_ne_zero hK₁ (hw_ne y_m hym_I)) hzero_ym.symm

private lemma mutualAct2_eq_of_c_eq {f₁ f₂ : ℝ → ℝ} {c₁ d₁ d₂ : ℝ}
    (hf₁ : IsLocallyInvertible f₁) (hf₂ : IsLocallyInvertible f₂) (hd₁ : d₁ ≠ 0)
    (hsame : SameObservedOutputs mutualAct2VectorField Prod.fst Prod.fst
      (f₁, c₁, d₁) (f₂, c₁, d₂)) : d₁ = d₂ ∧ f₁ = f₂ := by
  obtain ⟨y₀, -, hy₀⟩ := Metric.dense_iff.mp hf₁.dense_deriv_ne_zero 0 1 zero_lt_one
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hf₁.isOpen_deriv_ne_zero y₀ hy₀
  have hreg₁ : ∀ y ∈ Ioo (y₀ - r / 2) (y₀ + r / 2), deriv f₁ y ≠ 0 := fun y hy ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨α₁, β₁, α₂, β₂, q₁, q₂, η, hαβ₁, haα₂, hαβ₂, hβb₁, hq_reg, hη⟩ :=
    exists_open_rect_local_branch hf₁ hf₂ (show y₀ - r / 2 < y₀ + r / 2 by linarith) hreg₁ 0
      (isClosed_jet2Rel hf₁.contDiff hf₂.contDiff c₁ d₁ c₁ d₂) (fun x₁ y₁ _ ↦ by
        simpa using mutualAct2_fst_jet_match hf₁.contDiff hf₂.contDiff hsame x₁ y₁)
  let x_a : ℝ := (2 * α₁ + β₁) / 3; let x_b : ℝ := (α₁ + 2 * β₁) / 3
  have hxa : x_a ∈ Ioo α₁ β₁ := ⟨by dsimp only [x_a]; linarith, by dsimp only [x_a]; linarith⟩
  have hxb : x_b ∈ Ioo α₁ β₁ := ⟨by dsimp only [x_b]; linarith, by dsimp only [x_b]; linarith⟩
  have hxab_ne : x_b - x_a ≠ 0 := by dsimp only [x_a, x_b]; linarith
  let g₂ : ℝ → ℝ := fun y ↦ η x_a y
  have hinj₂ := injOn_Icc_of_deriv_ne_zero hf₂.contDiff hq_reg
  have hg₂_props : ∀ y ∈ Ioo α₂ β₂,
      f₂ (g₂ y) = f₁ y ∧ deriv f₂ (g₂ y) = deriv f₁ y ∧ d₂ * g₂ y = d₁ * y := fun y hy ↦ by
    have ha := hη x_a hxa y hy; have hb := hη x_b hxb y hy
    have hfg : f₂ (g₂ y) = f₁ y := by simpa using ha.2.1
    have hfb : f₂ (η x_b y) = f₁ y := by simpa using hb.2.1
    have hra := ha.2.2; have hrb := hb.2.2
    rw [hinj₂ hb.1 ha.1 (hfb.trans hfg.symm)] at hrb
    dsimp only [jet2Rel, g₂] at hra hrb ⊢
    have hdf : deriv f₂ (η x_a y) = deriv f₁ y := sub_eq_zero.mp
      ((mul_eq_zero.mp (show (deriv f₂ (η x_a y) - deriv f₁ y) * (x_b - x_a) = 0 by linarith))
        |>.resolve_right hxab_ne)
    rw [hdf] at hra
    have hy_reg := hreg₁ y ⟨lt_of_le_of_lt haα₂ hy.1, lt_of_lt_of_le hy.2 hβb₁⟩
    exact ⟨hfg, hdf, sub_eq_zero.mp ((mul_eq_zero.mp
      (show deriv f₁ y * (d₂ * η x_a y - d₁ * y) = 0 by linarith)).resolve_left hy_reg)⟩
  let y_1 : ℝ := (2 * α₂ + β₂) / 3; let y_2 : ℝ := (α₂ + 2 * β₂) / 3
  have hy1 : y_1 ∈ Ioo α₂ β₂ := ⟨by dsimp only [y_1]; linarith, by dsimp only [y_1]; linarith⟩
  have hy2 : y_2 ∈ Ioo α₂ β₂ := ⟨by dsimp only [y_2]; linarith, by dsimp only [y_2]; linarith⟩
  have hd₂_ne : d₂ ≠ 0 := fun hd₂0 ↦ by
    have h1 := (hg₂_props y_1 hy1).2.2; have h2 := (hg₂_props y_2 hy2).2.2
    rw [hd₂0, zero_mul] at h1 h2
    exact mul_ne_zero hd₁ (show y_2 - y_1 ≠ 0 by dsimp only [y_1, y_2]; linarith) (by linarith)
  have hf_scale : ∀ y ∈ Ioo α₂ β₂, f₁ y = f₂ (d₁ / d₂ * y) := fun y hy ↦ by
    obtain ⟨hfg, _, hd_y⟩ := hg₂_props y hy
    rw [← (show g₂ y = d₁ / d₂ * y by field_simp [hd₂_ne]; linarith), hfg]
  have hd_eq : d₁ = d₂ := by
    obtain ⟨_, hdf_y1, hd_y1⟩ := hg₂_props y_1 hy1
    have hf₂' := (hf₂.contDiff.differentiable one_ne_zero (d₁ / d₂ * y_1)).hasDerivAt
    have hlin' : HasDerivAt (fun z : ℝ ↦ d₁ / d₂ * z) (d₁ / d₂) y_1 := by
      simpa using (hasDerivAt_id y_1).const_mul (d₁ / d₂)
    have hdeq := eq_deriv_of_hasDerivAt_on_open isOpen_Ioo hy1 hf_scale (hf₂'.comp y_1 hlin')
    rw [← (show g₂ y_1 = d₁ / d₂ * y_1 by field_simp [hd₂_ne]; linarith), hdf_y1] at hdeq
    have hy1_reg := hreg₁ y_1 ⟨lt_of_le_of_lt haα₂ hy1.1, lt_of_lt_of_le hy1.2 hβb₁⟩
    exact (div_eq_one_iff_eq hd₂_ne).mp (sub_eq_zero.mp
      ((mul_eq_zero.mp (show deriv f₁ y_1 * (d₁ / d₂ - 1) = 0 by linarith)).resolve_left hy1_reg))
  subst hd_eq; refine ⟨rfl, ?_⟩
  have hreg_eq : ∀ y₁ ∈ {y : ℝ | deriv f₁ y ≠ 0}, f₁ y₁ = f₂ y₁ := fun y₁ hy₁ ↦ by
    choose φ hφ using fun x₁ : ℝ ↦ by
      simpa using mutualAct2_fst_jet_match hf₁.contDiff hf₂.contDiff hsame x₁ y₁
    obtain ⟨x₁, x₁', hxx', hφ_eq⟩ := exists_ne_eq_of_mapsTo_countable
      (hf₂.countable_preimage (f₁ y₁)) (fun x ↦ (hφ x).1)
    have hr1 := (hφ x₁).2; have hr2 := (hφ x₁').2
    rw [hφ_eq] at hr1; dsimp only [jet2Rel] at hr1 hr2
    have hdf : deriv f₂ (φ x₁') = deriv f₁ y₁ := sub_eq_zero.mp
      ((mul_eq_zero.mp (show (deriv f₂ (φ x₁') - deriv f₁ y₁) * (x₁ - x₁') = 0 by linarith))
        |>.resolve_right (sub_ne_zero.mpr hxx'))
    rw [hdf] at hr2
    have hφ_y₁ : φ x₁' = y₁ := sub_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp (show deriv f₁ y₁ * (d₁ * (φ x₁' - y₁)) = 0 by linarith)).resolve_left
        hy₁)).resolve_left hd₁)
    exact (hφ x₁').1.symm.trans (congrArg f₂ hφ_y₁)
  exact funext fun y ↦ (isClosed_eq hf₁.contDiff.continuous hf₂.contDiff.continuous
    |>.closure_subset_iff.mpr hreg_eq) (hf₁.dense_deriv_ne_zero y)

/-- When `X₁` is observed in `mutualAct2VectorField`, `f` is globally identifiable for every
non-affine locally invertible `f₁` with `d₁ ≠ 0`. -/
theorem mutualAct2_case3_nonAffine_f_globallyIdentifiable {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2InvAdmissible) (hnaff : ¬ IsAffineRealFun θ₁.1) (hd₁ : θ₁.2.2 ≠ 0) :
    IsGloballyIdentifiable mutualAct2InvAdmissible mutualAct2VectorField Prod.fst Prod.fst
      Prod.fst θ₁ := by
  refine isGloballyIdentifiable_iff.mpr ⟨hθ₁, fun θ₂ hθ₂ hsame ↦ ?_⟩
  rcases θ₁ with ⟨f₁, c₁, d₁⟩; rcases θ₂ with ⟨f₂, c₂, d₂⟩
  have hf₁ := mem_mutualAct2InvAdmissible_iff.mp hθ₁
  have hf₂ := mem_mutualAct2InvAdmissible_iff.mp hθ₂
  have hc_eq := mutualAct2_c_eq_of_nonAffine hf₁ hf₂ hnaff hsame
  subst hc_eq; exact (mutualAct2_eq_of_c_eq hf₁ hf₂ hd₁ hsame).2

/-- When `X₁` is observed in `mutualAct2VectorField`, `c` is globally identifiable for every
non-affine locally invertible `f₁`. -/
theorem mutualAct2_case3_nonAffine_c_globallyIdentifiable {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2InvAdmissible) (hnaff : ¬ IsAffineRealFun θ₁.1) :
    IsGloballyIdentifiable mutualAct2InvAdmissible mutualAct2VectorField Prod.fst Prod.fst
      (fun θ ↦ θ.2.1) θ₁ := by
  refine isGloballyIdentifiable_iff.mpr ⟨hθ₁, fun θ₂ hθ₂ hsame ↦ ?_⟩
  rcases θ₁ with ⟨f₁, c₁, d₁⟩; rcases θ₂ with ⟨f₂, c₂, d₂⟩
  exact mutualAct2_c_eq_of_nonAffine (mem_mutualAct2InvAdmissible_iff.mp hθ₁)
    (mem_mutualAct2InvAdmissible_iff.mp hθ₂) hnaff hsame

/-- When `X₁` is observed in `mutualAct2VectorField`, `d` is globally identifiable for every
non-affine locally invertible `f₁` with `d₁ ≠ 0`. -/
theorem mutualAct2_case3_nonAffine_d_globallyIdentifiable {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2InvAdmissible) (hnaff : ¬ IsAffineRealFun θ₁.1) (hd₁ : θ₁.2.2 ≠ 0) :
    IsGloballyIdentifiable mutualAct2InvAdmissible mutualAct2VectorField Prod.fst Prod.fst
      (fun θ ↦ θ.2.2) θ₁ := by
  refine isGloballyIdentifiable_iff.mpr ⟨hθ₁, fun θ₂ hθ₂ hsame ↦ ?_⟩
  rcases θ₁ with ⟨f₁, c₁, d₁⟩; rcases θ₂ with ⟨f₂, c₂, d₂⟩
  have hf₁ := mem_mutualAct2InvAdmissible_iff.mp hθ₁
  have hf₂ := mem_mutualAct2InvAdmissible_iff.mp hθ₂
  have hc_eq := mutualAct2_c_eq_of_nonAffine hf₁ hf₂ hnaff hsame
  subst hc_eq; exact (mutualAct2_eq_of_c_eq hf₁ hf₂ hd₁ hsame).1

private lemma mutualAct2_affine_invariants_of_sameObservedOutputs
    {s₁ t₁ c₁ d₁ c₂ d₂ : ℝ} {f₂ : ℝ → ℝ} (hs₁ : s₁ ≠ 0) (hf₂ : IsLocallyInvertible f₂)
    (hsame : SameObservedOutputs mutualAct2VectorField Prod.fst Prod.fst
      (fun y ↦ s₁ * y + t₁, c₁, d₁) (f₂, c₂, d₂)) :
    ∃ s₂ t₂ : ℝ, s₂ ≠ 0 ∧ (∀ y, f₂ y = s₂ * y + t₂) ∧
      c₁ + d₁ = c₂ + d₂ ∧ c₁ * d₁ - s₁ = c₂ * d₂ - s₂ ∧ d₁ * t₁ = d₂ * t₂ := by
  have hf₁ : IsLocallyInvertible (fun y ↦ s₁ * y + t₁) := isLocallyInvertible_affine hs₁ t₁
  have hjet : ∀ x₁ y₂ : ℝ,
      deriv f₂ y₂ * (x₁ - d₂ * y₂) - c₂ * (f₂ y₂ - c₂ * x₁) =
        -(c₁ + d₁) * (f₂ y₂ - c₂ * x₁) - (c₁ * d₁ - s₁) * x₁ + d₁ * t₁ := fun x₁ y₂ ↦ by
    obtain ⟨y₁, hfy, hr⟩ := mutualAct2_fst_jet_match hf₂.contDiff hf₁.contDiff hsame.symm x₁ y₂
    dsimp only [jet2Rel] at hr; rw [deriv_affine s₁ t₁ y₁] at hr
    rw [show s₁ * (x₁ - d₁ * y₁) = s₁ * x₁ - d₁ * (s₁ * y₁) by ring,
      show s₁ * y₁ = f₂ y₂ - c₂ * x₁ + c₁ * x₁ - t₁ by linarith] at hr
    linarith
  let s₂ : ℝ := (c₁ + d₁) * c₂ - c₂ ^ 2 - c₁ * d₁ + s₁
  have hdf₂ : ∀ y₂ : ℝ, deriv f₂ y₂ = s₂ := fun y₂ ↦ by
    dsimp only [s₂]; linarith [hjet 0 y₂, hjet 1 y₂]
  let t₂ : ℝ := f₂ 0
  have hf₂_eq : ∀ y : ℝ, f₂ y = s₂ * y + t₂ :=
    eq_affine_of_deriv_const (hf₂.contDiff.differentiable one_ne_zero) hdf₂
  have hs₂ : s₂ ≠ 0 := fun hs₂0 ↦
    hf₂.not_const ⟨t₂, fun y ↦ by rw [hf₂_eq y, hs₂0, zero_mul, zero_add]⟩
  have h0y : ∀ y₂ : ℝ, -(c₂ + d₂) * s₂ * y₂ - c₂ * t₂ =
      -(c₁ + d₁) * s₂ * y₂ - (c₁ + d₁) * t₂ + d₁ * t₁ := fun y₂ ↦ by
    have h := hjet 0 y₂; rw [hdf₂ y₂, hf₂_eq y₂] at h; linarith
  have hsum : c₁ + d₁ = c₂ + d₂ := sub_eq_zero.mp
    ((mul_eq_zero.mp (show (c₁ + d₁ - (c₂ + d₂)) * s₂ = 0 by linarith [h0y 0, h0y 1]))
      |>.resolve_right hs₂)
  have hdet : c₁ * d₁ - s₁ = c₂ * d₂ - s₂ := by dsimp only [s₂]; rw [hsum]; ring
  have hconst := h0y 0; rw [hsum] at hconst
  exact ⟨s₂, t₂, hs₂, hf₂_eq, hsum, hdet, by linarith⟩

private lemma mutualAct2_affine_conj {s₁ t₁ c₁ d₁ s₂ t₂ c₂ d₂ : ℝ} (hs₂ : s₂ ≠ 0)
    (hsum : c₁ + d₁ = c₂ + d₂) (hdet : c₁ * d₁ - s₁ = c₂ * d₂ - s₂) (hint : d₁ * t₁ = d₂ * t₂)
    (p : ℝ × ℝ) :
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (((c₂ - c₁) / s₂) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (s₁ / s₂) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (mutualAct2VectorField (fun y ↦ s₁ * y + t₁, c₁, d₁) p) =
    mutualAct2VectorField (fun y ↦ s₂ * y + t₂, c₂, d₂)
      (p.1, (c₂ - c₁) / s₂ * p.1 + s₁ / s₂ * p.2 + (t₁ - t₂) / s₂) := by
  ext
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      mutualAct2VectorField_apply]
    field_simp [hs₂]; ring
  · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      mutualAct2VectorField_apply]
    field_simp [hs₂]
    have h1 := congrArg (· * p.1) hdet; have h2 := congrArg (· * (s₁ * p.2)) hsum
    have h3 := congrArg (· * (c₁ * p.1)) hsum; have h4 := congrArg (· * t₁) hsum
    ring_nf at h1 h2 h3 h4 hint ⊢; linarith

/-- Affine configurations with nonzero slopes sharing `c + d`, `c * d - s`, and `d * t` produce
identical observed `X₁` outputs. -/
theorem mutualAct2_case3_affine_sameObservedOutputs_of_invariants
    {s₁ t₁ c₁ d₁ s₂ t₂ c₂ d₂ : ℝ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hsum : c₁ + d₁ = c₂ + d₂) (hdet : c₁ * d₁ - s₁ = c₂ * d₂ - s₂) (hint : d₁ * t₁ = d₂ * t₂) :
    SameObservedOutputs mutualAct2VectorField Prod.fst Prod.fst
      (fun y ↦ s₁ * y + t₁, c₁, d₁) (fun y ↦ s₂ * y + t₂, c₂, d₂) :=
  sameObservedOutputs_of_conjugacy
    (fun p ↦ hasFDerivAt_affine_fst ((c₂ - c₁) / s₂) (s₁ / s₂) ((t₁ - t₂) / s₂) p)
    (fun p ↦ hasFDerivAt_affine_fst ((c₁ - c₂) / s₁) (s₂ / s₁) ((t₂ - t₁) / s₁) p)
    (mutualAct2_affine_conj hs₂ hsum hdet hint)
    (mutualAct2_affine_conj hs₁ hsum.symm hdet.symm hint.symm)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Exact characterization of `SameObservedOutputs` on `mutualAct2InvAdmissible` when `f₁` is
affine `f₁(y) = s₁ * y + t₁` (`s₁ ≠ 0`). -/
theorem mutualAct2_case3_affine_sameObservedOutputs_iff
    {s₁ t₁ c₁ d₁ c₂ d₂ : ℝ} {f₂ : ℝ → ℝ} (hs₁ : s₁ ≠ 0) (hf₂ : IsLocallyInvertible f₂) :
    SameObservedOutputs mutualAct2VectorField Prod.fst Prod.fst
      (fun y ↦ s₁ * y + t₁, c₁, d₁) (f₂, c₂, d₂) ↔
      ∃ s₂ t₂ : ℝ, s₂ ≠ 0 ∧ (∀ y, f₂ y = s₂ * y + t₂) ∧
        c₁ + d₁ = c₂ + d₂ ∧ c₁ * d₁ - s₁ = c₂ * d₂ - s₂ ∧ d₁ * t₁ = d₂ * t₂ := by
  refine ⟨mutualAct2_affine_invariants_of_sameObservedOutputs hs₁ hf₂, ?_⟩
  rintro ⟨s₂, t₂, hs₂, hf₂_eq, hsum, hdet, hint⟩
  rw [funext hf₂_eq]
  exact mutualAct2_case3_affine_sameObservedOutputs_of_invariants hs₁ hs₂ hsum hdet hint

/-- In the affine subcase of `mutualAct2VectorField` with `X₁` observed, `c + d` is globally
identifiable. -/
theorem mutualAct2_case3_affine_sum_globallyIdentifiable {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2InvAdmissible) (haff : IsAffineRealFun θ₁.1) :
    IsGloballyIdentifiable mutualAct2InvAdmissible mutualAct2VectorField Prod.fst Prod.fst
      (fun θ ↦ θ.2.1 + θ.2.2) θ₁ := by
  refine isGloballyIdentifiable_iff.mpr ⟨hθ₁, fun θ₂ hθ₂ hsame ↦ ?_⟩
  rcases θ₁ with ⟨f₁, c₁, d₁⟩; rcases θ₂ with ⟨f₂, c₂, d₂⟩
  have hf₁ := mem_mutualAct2InvAdmissible_iff.mp hθ₁
  obtain ⟨s₁, t₁, hft₁⟩ := isAffineRealFun_iff.mp haff
  have hf₁_eq : f₁ = fun y ↦ s₁ * y + t₁ := funext hft₁
  rw [hf₁_eq] at hf₁ hsame
  have hs₁ : s₁ ≠ 0 := fun hs0 ↦ hf₁.not_const ⟨t₁, fun y ↦ by simp [hs0]⟩
  obtain ⟨_, _, _, _, hsum, _, _⟩ := mutualAct2_affine_invariants_of_sameObservedOutputs hs₁
    (mem_mutualAct2InvAdmissible_iff.mp hθ₂) hsame
  exact hsum

/-- In the affine subcase of `mutualAct2VectorField` with `X₁` observed, `c * d - deriv f 0` is
globally identifiable. -/
theorem mutualAct2_case3_affine_detSubSlope_globallyIdentifiable {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2InvAdmissible) (haff : IsAffineRealFun θ₁.1) :
    IsGloballyIdentifiable mutualAct2InvAdmissible mutualAct2VectorField Prod.fst Prod.fst
      (fun θ ↦ θ.2.1 * θ.2.2 - deriv θ.1 0) θ₁ := by
  refine isGloballyIdentifiable_iff.mpr ⟨hθ₁, fun θ₂ hθ₂ hsame ↦ ?_⟩
  rcases θ₁ with ⟨f₁, c₁, d₁⟩; rcases θ₂ with ⟨f₂, c₂, d₂⟩
  have hf₁ := mem_mutualAct2InvAdmissible_iff.mp hθ₁
  have hf₂ := mem_mutualAct2InvAdmissible_iff.mp hθ₂
  obtain ⟨s₁, t₁, hft₁⟩ := isAffineRealFun_iff.mp haff
  have hf₁_eq : f₁ = fun y ↦ s₁ * y + t₁ := funext hft₁
  rw [hf₁_eq] at hf₁ hsame ⊢
  have hs₁ : s₁ ≠ 0 := fun hs0 ↦ hf₁.not_const ⟨t₁, fun y ↦ by simp [hs0]⟩
  obtain ⟨s₂, t₂, _, hf₂_eq, _, hdet, _⟩ :=
    mutualAct2_affine_invariants_of_sameObservedOutputs hs₁ hf₂ hsame
  dsimp only at hf₂_eq ⊢
  rw [deriv_affine s₁ t₁ 0, funext hf₂_eq, deriv_affine s₂ t₂ 0]
  exact hdet

private lemma mutualAct1_case2_eq_of_sameObservedOutputs {θ₁ θ₂ : (ℝ → ℝ) × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct1InvAdmissible) (hθ₂ : θ₂ ∈ mutualAct1InvAdmissible) (hd₁ : θ₁.2 ≠ 0)
    (hsame : SameObservedOutputs mutualAct1VectorField Prod.fst Prod.fst θ₁ θ₂) : θ₁ = θ₂ := by
  rcases θ₁ with ⟨f₁, d₁⟩; rcases θ₂ with ⟨f₂, d₂⟩; dsimp only at hd₁
  have hf₁ := mem_mutualAct1InvAdmissible_iff.mp hθ₁
  have hf₂ := mem_mutualAct1InvAdmissible_iff.mp hθ₂
  have hsame' := (sameObservedOutputs_comp_param (F := mutualAct2VectorField)
    (fun θ : (ℝ → ℝ) × ℝ ↦ (θ.1, θ.2, θ.2))).mp hsame
  by_cases haff : IsAffineRealFun f₁
  · obtain ⟨s₁, t₁, hft₁⟩ := isAffineRealFun_iff.mp haff
    have hf₁_eq : f₁ = fun y ↦ s₁ * y + t₁ := funext hft₁
    rw [hf₁_eq] at hf₁ hsame' ⊢
    have hs₁ : s₁ ≠ 0 := fun hs0 ↦ hf₁.not_const ⟨t₁, fun y ↦ by simp [hs0]⟩
    obtain ⟨s₂, t₂, _, hf₂_eq, hsum, hdet, hint⟩ :=
      mutualAct2_affine_invariants_of_sameObservedOutputs hs₁ hf₂ hsame'
    have hd_eq : d₁ = d₂ := by linarith
    subst hd_eq
    have hs_eq : s₁ = s₂ := by linarith
    have ht_eq : t₁ = t₂ := sub_eq_zero.mp
      ((mul_eq_zero.mp (show d₁ * (t₁ - t₂) = 0 by linarith)).resolve_left hd₁)
    subst hs_eq; subst ht_eq; exact Prod.ext (funext hf₂_eq).symm rfl
  · have hc_eq := mutualAct2_c_eq_of_nonAffine hf₁ hf₂ haff hsame'
    subst hc_eq; exact Prod.ext (mutualAct2_eq_of_c_eq hf₁ hf₂ hd₁ hsame').2 rfl

/-- When only `X₁` is observed in `mutualAct1VectorField` and `d₁ ≠ 0`, `f` is globally
identifiable across `mutualAct1InvAdmissible` (both affine and non-affine `f₁`). -/
theorem mutualAct1_case2_f_globallyIdentifiable {θ₁ : (ℝ → ℝ) × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct1InvAdmissible) (hd₁ : θ₁.2 ≠ 0) :
    IsGloballyIdentifiable mutualAct1InvAdmissible mutualAct1VectorField Prod.fst Prod.fst
      Prod.fst θ₁ :=
  isGloballyIdentifiable_iff.mpr ⟨hθ₁, fun _ hθ₂ hsame ↦
    congrArg Prod.fst (mutualAct1_case2_eq_of_sameObservedOutputs hθ₁ hθ₂ hd₁ hsame)⟩

/-- When only `X₁` is observed in `mutualAct1VectorField` and `d₁ ≠ 0`, `d` is globally
identifiable across `mutualAct1InvAdmissible` (both affine and non-affine `f₁`). -/
theorem mutualAct1_case2_d_globallyIdentifiable {θ₁ : (ℝ → ℝ) × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct1InvAdmissible) (hd₁ : θ₁.2 ≠ 0) :
    IsGloballyIdentifiable mutualAct1InvAdmissible mutualAct1VectorField Prod.fst Prod.fst
      Prod.snd θ₁ :=
  isGloballyIdentifiable_iff.mpr ⟨hθ₁, fun _ hθ₂ hsame ↦
    congrArg Prod.snd (mutualAct1_case2_eq_of_sameObservedOutputs hθ₁ hθ₂ hd₁ hsame)⟩

/-- On unrestricted `mutualAct2InvAdmissible`, when `f₁(y) = s₁ * y + t₁` (`s₁ ≠ 0, d₁ ≠ 0`), `c`
fails local identifiability because varying the slope absorbs perturbations of `(c, d)`. -/
theorem mutualAct2_case3_affine_c_not_locallyIdentifiable {s₁ t₁ c₁ d₁ : ℝ}
    (hs₁ : s₁ ≠ 0) (hd₁ : d₁ ≠ 0) :
    ¬ IsScalarLocallyIdentifiable mutualAct2InvAdmissible mutualAct2VectorField Prod.fst Prod.fst
      (fun θ ↦ θ.2.1) (fun y ↦ s₁ * y + t₁, c₁, d₁) := by
  rw [isScalarLocallyIdentifiable_iff]; rintro ⟨_, ε, hε, hloc⟩
  let B : ℝ := |d₁ - c₁| + 1
  have hB : 0 < B := by positivity
  let R : ℝ := min (|d₁| / 2) (min 1 (|s₁| / (2 * B)))
  have hR : 0 < R := lt_min (half_pos (abs_pos.mpr hd₁))
    (lt_min zero_lt_one (div_pos (abs_pos.mpr hs₁) (by positivity)))
  let δ : ℝ := min (ε / 2) R
  have hδ : 0 < δ := lt_min (half_pos hε) hR
  have hδR : δ ≤ R := min_le_right (ε / 2) R
  let c₂ : ℝ := c₁ + δ; let d₂ : ℝ := d₁ - δ
  have hd₂ : d₂ ≠ 0 := fun h0 ↦ by
    have hd_eq : d₁ = δ := by dsimp only [d₂] at h0; linarith
    have habs : |d₁| = δ := by rw [hd_eq, abs_of_pos hδ]
    linarith [hδR.trans (min_le_left (|d₁| / 2) (min 1 (|s₁| / (2 * B))))]
  let s₂ : ℝ := s₁ + c₂ * d₂ - c₁ * d₁
  have hs₂ : s₂ ≠ 0 := fun hs₂0 ↦ by
    have hdiff : s₂ - s₁ = δ * (d₁ - c₁ - δ) := by dsimp only [s₂, c₂, d₂]; ring
    have hR2 : δ ≤ min 1 (|s₁| / (2 * B)) := hδR.trans (min_le_right _ _)
    have hδ1 : δ ≤ 1 := hR2.trans (min_le_left _ _)
    have hδB : δ * (2 * B) ≤ |s₁| :=
      (le_div_iff₀ (by positivity)).mp (hR2.trans (min_le_right _ _))
    have hsub_le : |d₁ - c₁ - δ| ≤ B := by
      have h1 := abs_sub (d₁ - c₁) δ; rw [abs_of_pos hδ] at h1; dsimp only [B]; linarith
    have hlt : |s₂ - s₁| < |s₁| := by
      rw [hdiff, abs_mul, abs_of_pos hδ]
      linarith [mul_le_mul_of_nonneg_left hsub_le hδ.le, mul_pos hδ hB]
    rw [hs₂0, zero_sub, abs_neg] at hlt; exact lt_irrefl _ hlt
  let t₂ : ℝ := d₁ * t₁ / d₂
  have hθ₂ : (fun y ↦ s₂ * y + t₂, c₂, d₂) ∈ mutualAct2InvAdmissible :=
    mem_mutualAct2InvAdmissible_iff.mpr (isLocallyInvertible_affine hs₂ t₂)
  have hsame := mutualAct2_case3_affine_sameObservedOutputs_of_invariants
    (t₁ := t₁) (c₁ := c₁) (d₁ := d₁) (t₂ := t₂) (c₂ := c₂) (d₂ := d₂) hs₁ hs₂
    (by dsimp only [c₂, d₂]; ring) (by dsimp only [s₂]; ring)
    (by dsimp only [t₂]; field_simp [hd₂])
  have hclose : |c₁ - c₂| < ε := by
    rw [show c₁ - c₂ = -δ by dsimp only [c₂]; ring, abs_neg, abs_of_pos hδ]
    linarith [min_le_left (ε / 2) R]
  have heq := hloc _ hθ₂ hsame hclose; dsimp only [c₂] at heq; linarith

/-- Swapping `(c₁, d₁) ↦ (d₁, c₁)` with intercept `t₁ * d₁ / c₁` preserves `X₁` outputs. -/
theorem mutualAct2_case3_affine_swap_sameObservedOutputs {s₁ t₁ c₁ d₁ : ℝ}
    (hs₁ : s₁ ≠ 0) (hc₁ : c₁ ≠ 0) :
    SameObservedOutputs mutualAct2VectorField Prod.fst Prod.fst
      (fun y ↦ s₁ * y + t₁, c₁, d₁) (fun y ↦ s₁ * y + t₁ * d₁ / c₁, d₁, c₁) :=
  mutualAct2_case3_affine_sameObservedOutputs_of_invariants
    (t₁ := t₁) (c₁ := c₁) (d₁ := d₁) (t₂ := t₁ * d₁ / c₁) (c₂ := d₁) (d₂ := c₁)
    hs₁ hs₁ (add_comm c₁ d₁) (by ring) (by field_simp [hc₁])

private lemma mutualAct2_affine_fixedSlope_two_candidates {θ₁ θ₂ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2FixedSlopeAdmissible (deriv θ₁.1 0))
    (hθ₂ : θ₂ ∈ mutualAct2FixedSlopeAdmissible (deriv θ₁.1 0))
    (haff : IsAffineRealFun θ₁.1) (hc₁ : θ₁.2.1 ≠ 0) (hd₁ : θ₁.2.2 ≠ 0)
    (hsame : SameObservedOutputs mutualAct2VectorField Prod.fst Prod.fst θ₁ θ₂) :
    θ₂ = θ₁ ∨ θ₂ = (fun y ↦ deriv θ₁.1 0 * y + θ₁.1 0 * θ₁.2.2 / θ₁.2.1, θ₁.2.2, θ₁.2.1) := by
  rcases θ₁ with ⟨f₁, c₁, d₁⟩; rcases θ₂ with ⟨f₂, c₂, d₂⟩
  obtain ⟨hf₁, _⟩ := mem_mutualAct2FixedSlopeAdmissible_iff.mp hθ₁
  obtain ⟨hf₂, hsl₂⟩ := mem_mutualAct2FixedSlopeAdmissible_iff.mp hθ₂
  dsimp only at haff hc₁ hd₁ hf₁ hf₂ hsl₂ ⊢
  obtain ⟨s₁, t₁, hft₁⟩ := isAffineRealFun_iff.mp haff
  have hf₁_eq : f₁ = fun y ↦ s₁ * y + t₁ := funext hft₁
  have hs₁_eq : deriv f₁ 0 = s₁ := by rw [hf₁_eq]; exact deriv_affine s₁ t₁ 0
  have ht₁_eq : f₁ 0 = t₁ := by rw [hft₁ 0]; ring
  have hs₁ : s₁ ≠ 0 := fun hs0 ↦ by
    rw [hf₁_eq] at hf₁; exact hf₁.not_const ⟨t₁, fun y ↦ by simp [hs0]⟩
  rw [hf₁_eq] at hsame
  obtain ⟨s₂, t₂, _, hf₂_eq, hsum, hdet, hint⟩ :=
    mutualAct2_affine_invariants_of_sameObservedOutputs hs₁ hf₂ hsame
  have hs₂_deriv : deriv f₂ 0 = s₂ := by rw [funext hf₂_eq]; exact deriv_affine s₂ t₂ 0
  have hs_eq : s₂ = s₁ := hs₂_deriv.symm.trans (hsl₂.trans hs₁_eq)
  subst hs_eq
  have hquad : (c₂ - c₁) * (c₂ - d₁) = 0 := by
    have hprod : c₁ * d₁ = c₂ * d₂ := by linarith
    rw [show d₂ = c₁ + d₁ - c₂ by linarith] at hprod; linarith
  rcases mul_eq_zero.mp hquad with hc_eq | hc_swap
  · left
    have hc₂ : c₂ = c₁ := sub_eq_zero.mp hc_eq
    have hd₂ : d₂ = d₁ := by linarith
    rw [hd₂] at hint
    have ht₂ : t₂ = t₁ := sub_eq_zero.mp
      ((mul_eq_zero.mp (show d₁ * (t₂ - t₁) = 0 by linarith)).resolve_left hd₁)
    rw [hc₂, hd₂]; subst ht₂; exact Prod.ext ((funext hf₂_eq).trans hf₁_eq.symm) rfl
  · right
    have hc₂ : c₂ = d₁ := sub_eq_zero.mp hc_swap
    have hd₂ : d₂ = c₁ := by linarith
    rw [hd₂] at hint
    have ht₂ : t₂ = t₁ * d₁ / c₁ := by field_simp [hc₁]; linarith
    rw [hc₂, hd₂, hs₁_eq, ht₁_eq]; subst ht₂; exact Prod.ext (funext hf₂_eq) rfl

/-- When the slope of `f` is fixed and `c₁ ≠ 0, d₁ ≠ 0`, `f` is locally structurally identifiable
in the affine subcase of `mutualAct2VectorField`. -/
theorem mutualAct2_case3_affine_fixedSlope_f_locallyIdentifiable {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2InvAdmissible) (haff : IsAffineRealFun θ₁.1)
    (hc₁ : θ₁.2.1 ≠ 0) (hd₁ : θ₁.2.2 ≠ 0) :
    IsLocallyIdentifiable (mutualAct2FixedSlopeAdmissible (deriv θ₁.1 0))
      mutualAct2VectorField Prod.fst Prod.fst Prod.fst θ₁ := by
  have hθ₁' : θ₁ ∈ mutualAct2FixedSlopeAdmissible (deriv θ₁.1 0) :=
    mem_mutualAct2FixedSlopeAdmissible_iff.mpr ⟨mem_mutualAct2InvAdmissible_iff.mp hθ₁, rfl⟩
  refine isLocallyIdentifiable_of_two_candidates hθ₁'
    (fun y ↦ deriv θ₁.1 0 * y + θ₁.1 0 * θ₁.2.2 / θ₁.2.1) fun θ₂ hθ₂ hsame ↦ ?_
  rcases mutualAct2_affine_fixedSlope_two_candidates hθ₁' hθ₂ haff hc₁ hd₁ hsame with h1 | h2
  · exact Or.inl (congrArg Prod.fst h1)
  · exact Or.inr (congrArg Prod.fst h2)

/-- When the slope of `f` is fixed and `c₁ ≠ 0, d₁ ≠ 0`, `c` is locally structurally identifiable
in the affine subcase of `mutualAct2VectorField`. -/
theorem mutualAct2_case3_affine_fixedSlope_c_locallyIdentifiable {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2InvAdmissible) (haff : IsAffineRealFun θ₁.1)
    (hc₁ : θ₁.2.1 ≠ 0) (hd₁ : θ₁.2.2 ≠ 0) :
    IsScalarLocallyIdentifiable (mutualAct2FixedSlopeAdmissible (deriv θ₁.1 0))
      mutualAct2VectorField Prod.fst Prod.fst (fun θ ↦ θ.2.1) θ₁ := by
  have hθ₁' : θ₁ ∈ mutualAct2FixedSlopeAdmissible (deriv θ₁.1 0) :=
    mem_mutualAct2FixedSlopeAdmissible_iff.mpr ⟨mem_mutualAct2InvAdmissible_iff.mp hθ₁, rfl⟩
  refine isScalarLocallyIdentifiable_of_two_candidates hθ₁' θ₁.2.2 fun θ₂ hθ₂ hsame ↦ ?_
  rcases mutualAct2_affine_fixedSlope_two_candidates hθ₁' hθ₂ haff hc₁ hd₁ hsame with h1 | h2
  · exact Or.inl (congrArg (fun θ ↦ θ.2.1) h1)
  · exact Or.inr (congrArg (fun θ ↦ θ.2.1) h2)

/-- When the slope of `f` is fixed and `c₁ ≠ 0, d₁ ≠ 0`, `d` is locally structurally identifiable
in the affine subcase of `mutualAct2VectorField`. -/
theorem mutualAct2_case3_affine_fixedSlope_d_locallyIdentifiable {θ₁ : (ℝ → ℝ) × ℝ × ℝ}
    (hθ₁ : θ₁ ∈ mutualAct2InvAdmissible) (haff : IsAffineRealFun θ₁.1)
    (hc₁ : θ₁.2.1 ≠ 0) (hd₁ : θ₁.2.2 ≠ 0) :
    IsScalarLocallyIdentifiable (mutualAct2FixedSlopeAdmissible (deriv θ₁.1 0))
      mutualAct2VectorField Prod.fst Prod.fst (fun θ ↦ θ.2.2) θ₁ := by
  have hθ₁' : θ₁ ∈ mutualAct2FixedSlopeAdmissible (deriv θ₁.1 0) :=
    mem_mutualAct2FixedSlopeAdmissible_iff.mpr ⟨mem_mutualAct2InvAdmissible_iff.mp hθ₁, rfl⟩
  refine isScalarLocallyIdentifiable_of_two_candidates hθ₁' θ₁.2.1 fun θ₂ hθ₂ hsame ↦ ?_
  rcases mutualAct2_affine_fixedSlope_two_candidates hθ₁' hθ₂ haff hc₁ hd₁ hsame with h1 | h2
  · exact Or.inl (congrArg (fun θ ↦ θ.2.2) h1)
  · exact Or.inr (congrArg (fun θ ↦ θ.2.2) h2)

end MutualActivationFstObs

end Papers.arxiv_2606_30289
