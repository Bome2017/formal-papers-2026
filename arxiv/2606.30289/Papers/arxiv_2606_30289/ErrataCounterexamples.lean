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

public import Papers.arxiv_2606_30289.MutualActivation
public import Papers.arxiv_2606_30289.NonIdentifiabilityTypes
public import Papers.arxiv_2606_30289.Applications
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Source-Discrepancy Counterexamples and Intended-Domain Non-Vacuity Benchmarks

Establishes genuine-carrier counterexamples for the boundary regimes documented in
`README.md#formalization-notes` and instantiates the main structural identifiability and
non-identifiability theorems of Loman, Browning, and Baker, *Structural functional
identifiability and model discovery in differential equation models* (`arXiv:2606.30289`), on
concrete smooth nonlinear models under standard Lean axioms.

## Main declarations and source correspondence

* `errataNonAffineDiffeo`, `isLocallyInvertible_errataNonAffineDiffeo`,
  `not_isAffineRealFun_errataNonAffineDiffeo`, `mutualAct2_case3_d_zero_nonAffine_counterexample`,
  `mutualAct2_case3_d_zero_affine_counterexample`,
  `mutualAct2_case3_affine_unknownSlope_counterexample`,
  `mutualAct2_sinPerturb_joint_identifiable` (`prop:diffalg_case3`, `main.tex` 316, 782–794).
* `mutualAct1_sin_joint_identifiable` (`prop:diffalg_one_parameter_identifiability`, 269–300).
* `pureScaling_sinPerturb_nonIdentifiable`, `hillGRN_concrete_joint_identifiable`
  (`prop:pure_nonident`, `sec:local_global`, `main.tex` 402–435).
* `crn_fst_affine_d_counterexample`, `crn_cubicMassAction_joint_identifiable`
  (`prop:chemical reaction network`, `prop:chemical reaction network_Xobs`, `main.tex` 460–947).
* `lv2_both_linear_counterexample`, `lv2_both_gamma_zero_counterexample`,
  `lv2_classicalPredatorPrey_joint_identifiable` (`prop:LV2_observability`, `main.tex` 505–1003).

## Formalization Notes

All Part A theorems provide self-contained genuine-carrier counterexamples for the boundary
hypotheses recorded in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_30289

open Set Filter Topology
open scoped ContDiff ENNReal

section ErrataCounterexamples

/-- Smooth non-affine diffeomorphism `x ↦ x + (1 / 2) * sin x` on `ℝ` with positive derivative. -/
noncomputable def errataNonAffineDiffeo (x : ℝ) : ℝ := x + (1 / 2 : ℝ) * Real.sin x
theorem errataNonAffineDiffeo_def :
    errataNonAffineDiffeo = fun x : ℝ ↦ x + (1 / 2 : ℝ) * Real.sin x := by rfl
@[simp] theorem errataNonAffineDiffeo_apply (x : ℝ) :
    errataNonAffineDiffeo x = x + (1 / 2 : ℝ) * Real.sin x := by rfl

private lemma hasDerivAt_errataNonAffineDiffeo (x : ℝ) :
    HasDerivAt errataNonAffineDiffeo (1 + (1 / 2 : ℝ) * Real.cos x) x := by
  rw [errataNonAffineDiffeo_def]
  exact (hasDerivAt_id x).add ((Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ))

private lemma deriv_errataNonAffineDiffeo_pos (x : ℝ) : 0 < deriv errataNonAffineDiffeo x := by
  rw [(hasDerivAt_errataNonAffineDiffeo x).deriv]; linarith [Real.neg_one_le_cos x]

/-- `errataNonAffineDiffeo` is locally invertible across `ℝ`. -/
theorem isLocallyInvertible_errataNonAffineDiffeo :
    IsLocallyInvertible errataNonAffineDiffeo := by
  refine isLocallyInvertible_of_deriv_ne_zero ?_ fun x ↦ (deriv_errataNonAffineDiffeo_pos x).ne'
  rw [errataNonAffineDiffeo_def]; exact contDiff_id.add (contDiff_const.mul Real.contDiff_sin)

/-- `errataNonAffineDiffeo` is not an affine function on `ℝ`. -/
theorem not_isAffineRealFun_errataNonAffineDiffeo : ¬ IsAffineRealFun errataNonAffineDiffeo := by
  intro haff
  obtain ⟨a, ha⟩ :=
    (isAffineRealFun_iff_deriv_const isLocallyInvertible_errataNonAffineDiffeo.contDiff).mp haff
  have h0 := ha 0; have hpi := ha Real.pi
  rw [(hasDerivAt_errataNonAffineDiffeo 0).deriv, Real.cos_zero] at h0
  rw [(hasDerivAt_errataNonAffineDiffeo Real.pi).deriv, Real.cos_pi] at hpi; linarith

private lemma sameObservedOutputs_mutualAct2_d_zero_shift (f : ℝ → ℝ) (c k : ℝ) :
    SameObservedOutputs mutualAct2VectorField Prod.fst Prod.fst
      (f, c, (0 : ℝ)) (fun x ↦ f (x + k), c, (0 : ℝ)) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hΦ : ∀ p : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1, q.2 - k)) L p := fun p ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub_const k)
  have hΨ : ∀ p : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1, q.2 + k)) L p := fun p ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.add_const k)
  refine sameObservedOutputs_of_conjugacy hΦ hΨ (fun p ↦ ?_) (fun p ↦ ?_)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) <;>
  · ext <;> simp [L, mutualAct2VectorField_apply]

private lemma isLocallyInvertible_errataNonAffineDiffeo_shift (k : ℝ) :
    IsLocallyInvertible (fun x : ℝ ↦ errataNonAffineDiffeo (x + k)) := by
  refine isLocallyInvertible_of_deriv_ne_zero
    (isLocallyInvertible_errataNonAffineDiffeo.contDiff_two.comp
      (contDiff_id.add contDiff_const)) fun x ↦ ?_
  have hd := (hasDerivAt_errataNonAffineDiffeo (x + k)).comp x ((hasDerivAt_id' x).add_const k)
  change deriv (errataNonAffineDiffeo ∘ fun y ↦ y + k) x ≠ 0
  rw [hd.deriv]; linarith [Real.neg_one_le_cos (x + k)]

/-- At `d = 0` with `c = 1 ≠ 0` and non-affine locally invertible `f = errataNonAffineDiffeo`,
`f` is structurally non-identifiable when only `X₁` is observed in `mutualAct2VectorField`. -/
theorem mutualAct2_case3_d_zero_nonAffine_counterexample :
    let θ₁ : (ℝ → ℝ) × ℝ × ℝ := (errataNonAffineDiffeo, (1 : ℝ), (0 : ℝ))
    θ₁ ∈ mutualAct2InvAdmissible ∧ θ₁.2.1 ≠ 0 ∧ ¬ IsAffineRealFun θ₁.1 ∧
      IsStructurallyNonIdentifiable mutualAct2InvAdmissible mutualAct2VectorField
        Prod.fst Prod.fst Prod.fst θ₁ := by
  intro θ₁
  have hθ₁ : θ₁ ∈ mutualAct2InvAdmissible :=
    mem_mutualAct2InvAdmissible_iff.mpr isLocallyInvertible_errataNonAffineDiffeo
  refine ⟨hθ₁, one_ne_zero, not_isAffineRealFun_errataNonAffineDiffeo, ?_⟩
  rw [isStructurallyNonIdentifiable_iff, isLocallyIdentifiable_iff]
  refine ⟨hθ₁, fun ⟨_, ε, hε, hloc⟩ ↦ ?_⟩
  let k : ℝ := ε / 3; have hk_pos : 0 < k := by dsimp only [k]; linarith
  let θ₂ : (ℝ → ℝ) × ℝ × ℝ := (fun x ↦ errataNonAffineDiffeo (x + k), (1 : ℝ), (0 : ℝ))
  have hθ₂ : θ₂ ∈ mutualAct2InvAdmissible :=
    mem_mutualAct2InvAdmissible_iff.mpr (isLocallyInvertible_errataNonAffineDiffeo_shift k)
  have hsame := sameObservedOutputs_mutualAct2_d_zero_shift errataNonAffineDiffeo 1 k
  have hsup : supEdistOn univ θ₁.1 θ₂.1 < ENNReal.ofReal ε := by
    refine supEdistOn_lt_ofReal_of_le (δ := (3 / 2 : ℝ) * k)
      (by positivity) (by dsimp only [k]; linarith) fun x _ ↦ ?_
    have hsin : |Real.sin x - Real.sin (x + k)| ≤ k := by
      have hb := Real.abs_sin_sub_sin_le x (x + k)
      rwa [show x - (x + k) = -k by ring, abs_neg, abs_of_pos hk_pos] at hb
    rw [show θ₁.1 x - θ₂.1 x = -k + (1 / 2 : ℝ) * (Real.sin x - Real.sin (x + k)) by
      dsimp only [θ₁, θ₂]; simp only [errataNonAffineDiffeo_apply]; ring]
    have htri := abs_add_le (-k) ((1 / 2 : ℝ) * (Real.sin x - Real.sin (x + k)))
    rw [abs_neg, abs_of_pos hk_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
    linarith
  have hinj := injOn_Ioo_of_deriv_ne_zero isLocallyInvertible_errataNonAffineDiffeo.contDiff
    (a := -1) (b := k + 1) fun y _ ↦ (deriv_errataNonAffineDiffeo_pos y).ne'
  have h0k : (0 : ℝ) = k := hinj ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by simpa [θ₁, θ₂] using congrFun (hloc θ₂ hθ₂ hsame hsup) 0)
  linarith

private lemma isLocallyInvertible_id : IsLocallyInvertible (id : ℝ → ℝ) := by
  rw [show (id : ℝ → ℝ) = fun x ↦ (1 : ℝ) * x + 0 from funext fun _ ↦ by simp]
  exact isLocallyInvertible_affine one_ne_zero 0

/-- At `d = 0` with `c = 1 ≠ 0` and affine locally invertible `f = id`, `f` is likewise
structurally non-identifiable over `ℝ` when only `X₁` is observed. -/
theorem mutualAct2_case3_d_zero_affine_counterexample :
    let θ₁ : (ℝ → ℝ) × ℝ × ℝ := (id, (1 : ℝ), (0 : ℝ))
    θ₁ ∈ mutualAct2InvAdmissible ∧ θ₁.2.1 ≠ 0 ∧ IsAffineRealFun θ₁.1 ∧
      IsStructurallyNonIdentifiable mutualAct2InvAdmissible mutualAct2VectorField
        Prod.fst Prod.fst Prod.fst θ₁ := by
  intro θ₁; have hθ₁ := (mem_mutualAct2InvAdmissible_iff (θ := θ₁)).mpr isLocallyInvertible_id
  refine ⟨hθ₁, one_ne_zero, isAffineRealFun_iff.mpr ⟨1, 0, fun x ↦ by simp [θ₁]⟩, ?_⟩
  rw [isStructurallyNonIdentifiable_iff, isLocallyIdentifiable_iff]
  refine ⟨hθ₁, fun ⟨_, ε, hε, hloc⟩ ↦ ?_⟩
  let k : ℝ := ε / 2; have hk_pos : 0 < k := half_pos hε
  let θ₂ : (ℝ → ℝ) × ℝ × ℝ := (fun x ↦ id (x + k), (1 : ℝ), (0 : ℝ))
  have hθ₂ : θ₂ ∈ mutualAct2InvAdmissible := by
    rw [mem_mutualAct2InvAdmissible_iff]; dsimp only [θ₂]
    rw [show (fun x : ℝ ↦ id (x + k)) = fun x ↦ (1 : ℝ) * x + k from funext fun _ ↦ by simp]
    exact isLocallyInvertible_affine one_ne_zero k
  have hsup : supEdistOn univ θ₁.1 θ₂.1 < ENNReal.ofReal ε := by
    refine supEdistOn_lt_ofReal_of_le hk_pos.le (half_lt_self hε) fun x _ ↦ ?_
    rw [show θ₁.1 x - θ₂.1 x = -k by dsimp only [θ₁, θ₂, id]; ring, abs_neg, abs_of_pos hk_pos]
  have h0 := congrFun (hloc θ₂ hθ₂ (sameObservedOutputs_mutualAct2_d_zero_shift id 1 k) hsup) 0
  dsimp only [θ₁, θ₂, id] at h0; linarith

/-- On unrestricted `mutualAct2InvAdmissible` at `θ₁ = (id, 2, 1)` (`c = 2 ≠ 0`, `d = 1 ≠ 0`),
the slope `deriv f 0` is globally non-identifiable, `c` is not locally identifiable, and `f` is
structurally non-identifiable on `[-1, 1]`. -/
theorem mutualAct2_case3_affine_unknownSlope_counterexample :
    let θ₁ : (ℝ → ℝ) × ℝ × ℝ := (id, (2 : ℝ), (1 : ℝ))
    θ₁ ∈ mutualAct2InvAdmissible ∧ θ₁.2.1 ≠ 0 ∧ θ₁.2.2 ≠ 0 ∧
      IsGloballyNonIdentifiable mutualAct2InvAdmissible mutualAct2VectorField
        Prod.fst Prod.fst (fun θ ↦ deriv θ.1 0) θ₁ ∧
      ¬ IsScalarLocallyIdentifiable mutualAct2InvAdmissible mutualAct2VectorField
        Prod.fst Prod.fst (fun θ ↦ θ.2.1) θ₁ ∧
      IsStructurallyNonIdentifiableOn mutualAct2InvAdmissible mutualAct2VectorField
        Prod.fst Prod.fst Prod.fst (Set.Icc (-1) 1) θ₁ := by
  intro θ₁
  have hid_aff : (id : ℝ → ℝ) = fun y ↦ (1 : ℝ) * y + 0 := funext fun _ ↦ by simp
  have hθ₁ := (mem_mutualAct2InvAdmissible_iff (θ := θ₁)).mpr isLocallyInvertible_id
  refine ⟨hθ₁, two_ne_zero, one_ne_zero, ?_, ?_, ?_⟩
  · rw [isGloballyNonIdentifiable_iff]
    let θ₂ : (ℝ → ℝ) × ℝ × ℝ := (fun y ↦ (5 / 4 : ℝ) * y + 0, (3 / 2 : ℝ), (3 / 2 : ℝ))
    have hsame : SameObservedOutputs mutualAct2VectorField Prod.fst Prod.fst θ₁ θ₂ := by
      change SameObservedOutputs mutualAct2VectorField Prod.fst Prod.fst (id, 2, 1) θ₂
      rw [hid_aff]; exact mutualAct2_case3_affine_sameObservedOutputs_of_invariants
        one_ne_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨hθ₁, θ₂, mem_mutualAct2InvAdmissible_iff.mpr
      (isLocallyInvertible_affine (by norm_num) 0), hsame, ?_⟩
    have hd₂ : HasDerivAt (fun y : ℝ ↦ (5 / 4 : ℝ) * y + 0) (5 / 4 : ℝ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (5 / 4 : ℝ)).add_const 0
    dsimp only [θ₁, θ₂]; rw [deriv_id, hd₂.deriv]; norm_num
  · change ¬ IsScalarLocallyIdentifiable mutualAct2InvAdmissible mutualAct2VectorField
      Prod.fst Prod.fst (fun θ ↦ θ.2.1) (id, 2, 1)
    rw [hid_aff]; exact mutualAct2_case3_affine_c_not_locallyIdentifiable one_ne_zero one_ne_zero
  · rw [isStructurallyNonIdentifiableOn_iff, isLocallyIdentifiableOn_iff]
    refine ⟨hθ₁, fun ⟨_, ε, hε, hloc⟩ ↦ ?_⟩
    let δ : ℝ := min (1 / 2) (ε / 2); have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _; have hδ_eps : δ ≤ ε / 2 := min_le_right _ _
    let s₂ : ℝ := 1 + δ * (1 - δ)
    have hs₂_gt : 1 < s₂ := by dsimp only [s₂]; nlinarith
    have hs₂_ne : s₂ ≠ 0 := by linarith
    let θ₂ : (ℝ → ℝ) × ℝ × ℝ := (fun y ↦ s₂ * y + 0, 2 - δ, 1 + δ)
    have hsame : SameObservedOutputs mutualAct2VectorField Prod.fst Prod.fst θ₁ θ₂ := by
      change SameObservedOutputs mutualAct2VectorField Prod.fst Prod.fst (id, 2, 1) θ₂
      rw [hid_aff]; exact mutualAct2_case3_affine_sameObservedOutputs_of_invariants
        one_ne_zero hs₂_ne (by ring) (by dsimp only [s₂]; ring) (by ring)
    have hsup : supEdistOn (Icc (-1) 1) θ₁.1 θ₂.1 < ENNReal.ofReal ε := by
      refine supEdistOn_lt_ofReal_of_le (δ := δ) hδ_pos.le
        (lt_of_le_of_lt hδ_eps (half_lt_self hε)) fun y hy ↦ ?_
      have hy_abs : |y| ≤ 1 := abs_le.mpr hy
      have hgap_pos : 0 < δ * (1 - δ) := by nlinarith
      rw [show θ₁.1 y - θ₂.1 y = -(δ * (1 - δ)) * y by dsimp only [θ₁, θ₂, s₂, id]; ring,
        abs_mul, abs_neg, abs_of_pos hgap_pos]
      nlinarith [abs_nonneg y]
    have h1 := congrFun (hloc θ₂ (mem_mutualAct2InvAdmissible_iff.mpr
      (isLocallyInvertible_affine hs₂_ne 0)) hsame hsup) 1
    dsimp only [θ₁, θ₂, id] at h1; linarith

/-- In `crnVectorField` with only `X₁` observed, the affine locally invertible configurations
`θ₁ = (x ↦ x, 3)` and `θ₂ = (x ↦ 2 * x, 2)` have positive distinct degradation rates `3 ≠ 2` yet
produce identical observed `X₁` outputs, so `d` is globally non-identifiable at `θ₁`. -/
theorem crn_fst_affine_d_counterexample :
    let θ₁ : (ℝ → ℝ) × ℝ := (fun x : ℝ ↦ x, (3 : ℝ))
    let θ₂ : (ℝ → ℝ) × ℝ := (fun x : ℝ ↦ 2 * x, (2 : ℝ))
    θ₁ ∈ crnInvAdmissible ∧ θ₂ ∈ crnInvAdmissible ∧ 0 < θ₁.2 ∧ 0 < θ₂.2 ∧
      SameObservedOutputs crnVectorField Prod.fst Prod.fst θ₁ θ₂ ∧ θ₁.2 ≠ θ₂.2 ∧
      IsGloballyNonIdentifiable crnInvAdmissible crnVectorField
        Prod.fst Prod.fst Prod.snd θ₁ := by
  intro θ₁ θ₂
  have hθ₁ : θ₁ ∈ crnInvAdmissible := by
    rw [mem_crnInvAdmissible]; dsimp only [θ₁]
    rw [show (fun x : ℝ ↦ x) = fun x ↦ (1 : ℝ) * x + 0 from funext fun _ ↦ by ring]
    exact isLocallyInvertible_affine one_ne_zero 0
  have hθ₂ : θ₂ ∈ crnInvAdmissible := by
    rw [mem_crnInvAdmissible]; dsimp only [θ₂]
    rw [show (fun x : ℝ ↦ 2 * x) = fun x ↦ (2 : ℝ) * x + 0 from funext fun _ ↦ by ring]
    exact isLocallyInvertible_affine two_ne_zero 0
  let Φ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((-(1 / 2 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let Ψ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hsame : SameObservedOutputs crnVectorField Prod.fst Prod.fst θ₁ θ₂ :=
    sameObservedOutputs_of_conjugacy (Φ := fun p ↦ Φ p) (Ψ := fun p ↦ Ψ p)
      (Φ' := fun _ ↦ Φ) (Ψ' := fun _ ↦ Ψ) (fun _ ↦ Φ.hasFDerivAt) (fun _ ↦ Ψ.hasFDerivAt)
      (fun p ↦ by ext <;> simp [Φ, θ₁, θ₂, crnVectorField_apply] <;> ring)
      (fun p ↦ by ext <;> simp [Ψ, θ₁, θ₂, crnVectorField_apply] <;> ring)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hd_ne : θ₁.2 ≠ θ₂.2 := by dsimp only [θ₁, θ₂]; norm_num
  exact ⟨hθ₁, hθ₂, by norm_num, by norm_num, hsame, hd_ne,
    isGloballyNonIdentifiable_iff.mpr ⟨hθ₁, θ₂, hθ₂, hsame, hd_ne⟩⟩

/-- In `lv2VectorField` under full-state observation `(H = id, icObs = id)`, the homogeneous
linear interaction `f₁(x₁, x₂) = x₁ + x₂` with `(α₁, γ₁, δ₁) = (1, 1, 1)` (`γ₁ ≠ 0`) produces
identical trajectories to `f₂(x₁, x₂) = (1 / 2) * x₁ + x₂` with `(α₂, γ₂, δ₂) = (3 / 2, 2, 0)`,
so every component `f`, `α`, `γ`, `δ` is globally non-identifiable. -/
theorem lv2_both_linear_counterexample :
    let θ₁ : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ := (fun p : ℝ × ℝ ↦ p.1 + p.2, (1 : ℝ), (1 : ℝ), (1 : ℝ))
    let θ₂ : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ :=
      (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 + p.2, (3 / 2 : ℝ), (2 : ℝ), (0 : ℝ))
    θ₁ ∈ lv2Admissible ∧ θ₂ ∈ lv2Admissible ∧ θ₁.2.2.1 ≠ 0 ∧
      SameObservedOutputs lv2VectorField id id θ₁ θ₂ ∧
      θ₁.1 ≠ θ₂.1 ∧ θ₁.2.1 ≠ θ₂.2.1 ∧ θ₁.2.2.1 ≠ θ₂.2.2.1 ∧ θ₁.2.2.2 ≠ θ₂.2.2.2 ∧
      IsGloballyNonIdentifiable lv2Admissible lv2VectorField id id (fun θ ↦ θ.1) θ₁ ∧
      IsGloballyNonIdentifiable lv2Admissible lv2VectorField id id (fun θ ↦ θ.2.1) θ₁ ∧
      IsGloballyNonIdentifiable lv2Admissible lv2VectorField id id (fun θ ↦ θ.2.2.1) θ₁ ∧
      IsGloballyNonIdentifiable lv2Admissible lv2VectorField id id (fun θ ↦ θ.2.2.2) θ₁ := by
  intro θ₁ θ₂; have hθ₁ := (mem_lv2Admissible (θ := θ₁)).mpr (contDiff_fst.add contDiff_snd)
  have hθ₂ : θ₂ ∈ lv2Admissible :=
    mem_lv2Admissible.mpr ((contDiff_const.mul contDiff_fst).add contDiff_snd)
  have hsame : SameObservedOutputs lv2VectorField id id θ₁ θ₂ :=
    sameObservedOutputs_of_vectorField_eq id id fun p ↦ Prod.ext
      (by simp [θ₁, θ₂, lv2VectorField_apply]; ring)
      (by simp [θ₁, θ₂, lv2VectorField_apply]; ring)
  have hf_ne : θ₁.1 ≠ θ₂.1 := fun heq ↦ by
    have h10 := congrFun heq (1, 0); dsimp only [θ₁, θ₂] at h10; norm_num at h10
  have hα_ne : θ₁.2.1 ≠ θ₂.2.1 := (by norm_num); have hγ_ne : θ₁.2.2.1 ≠ θ₂.2.2.1 := by norm_num
  exact ⟨hθ₁, hθ₂, one_ne_zero, hsame, hf_ne, hα_ne, hγ_ne, one_ne_zero,
    isGloballyNonIdentifiable_iff.mpr ⟨hθ₁, θ₂, hθ₂, hsame, hf_ne⟩,
    isGloballyNonIdentifiable_iff.mpr ⟨hθ₁, θ₂, hθ₂, hsame, hα_ne⟩,
    isGloballyNonIdentifiable_iff.mpr ⟨hθ₁, θ₂, hθ₂, hsame, hγ_ne⟩,
    isGloballyNonIdentifiable_iff.mpr ⟨hθ₁, θ₂, hθ₂, hsame, one_ne_zero⟩⟩

private lemma not_isHomogeneousLinear2_neg_mul :
    ¬ IsHomogeneousLinear2 (fun p : ℝ × ℝ ↦ -p.1 * p.2) := by
  intro hlin; obtain ⟨a, b, hab⟩ := isHomogeneousLinear2_iff.mp hlin
  have h10 := hab (1, 0); have h01 := hab (0, 1); have h11 := hab (1, 1)
  dsimp only at h10 h01 h11; linarith

/-- In `lv2VectorField` under full-state observation `(H = id, icObs = id)` at `γ = 0`, even the
nonlinear bilinear interaction `f₁(x₁, x₂) = -x₁ * x₂` with `(α₁, δ₁) = (1, -1)` produces
identical trajectories to `f₂(x₁, x₂) = -x₁ * x₂ + x₁` with `(α₂, δ₂) = (0, -1)`. -/
theorem lv2_both_gamma_zero_counterexample :
    let θ₁ : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ := (fun p : ℝ × ℝ ↦ -p.1 * p.2, (1 : ℝ), (0 : ℝ), (-1 : ℝ))
    let θ₂ : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ :=
      (fun p : ℝ × ℝ ↦ -p.1 * p.2 + p.1, (0 : ℝ), (0 : ℝ), (-1 : ℝ))
    θ₁ ∈ lv2Admissible ∧ θ₂ ∈ lv2Admissible ∧ ¬ IsHomogeneousLinear2 θ₁.1 ∧
      SameObservedOutputs lv2VectorField id id θ₁ θ₂ ∧ θ₁.1 ≠ θ₂.1 ∧ θ₁.2.1 ≠ θ₂.2.1 := by
  intro θ₁ θ₂
  have hθ₁ := (mem_lv2Admissible (θ := θ₁)).mpr ((contDiff_fst.neg).mul contDiff_snd)
  have hθ₂ : θ₂ ∈ lv2Admissible :=
    mem_lv2Admissible.mpr (((contDiff_fst.neg).mul contDiff_snd).add contDiff_fst)
  have hsame : SameObservedOutputs lv2VectorField id id θ₁ θ₂ :=
    sameObservedOutputs_of_vectorField_eq id id fun p ↦ Prod.ext
      (by simp [θ₁, θ₂, lv2VectorField_apply]; ring) (by simp [θ₁, θ₂, lv2VectorField_apply])
  have hf_ne : θ₁.1 ≠ θ₂.1 := fun heq ↦ by
    have h10 := congrFun heq (1, 0); dsimp only [θ₁, θ₂] at h10; norm_num at h10
  exact ⟨hθ₁, hθ₂, not_isHomogeneousLinear2_neg_mul, hsame, hf_ne, one_ne_zero⟩

end ErrataCounterexamples

section IntendedDomainBenchmarks

/-- Joint non-vacuity benchmark for `mutualAct1VectorField` at the non-injective periodic function
`f = Real.sin` and `d = 1`: both `f` and `d` are globally identifiable under `X₂` or `X₁`. -/
theorem mutualAct1_sin_joint_identifiable :
    let θ₁ : (ℝ → ℝ) × ℝ := (Real.sin, (1 : ℝ))
    θ₁ ∈ mutualAct1InvAdmissible ∧ ¬ Function.Injective θ₁.1 ∧
      IsGloballyIdentifiable mutualAct1Admissible mutualAct1VectorField
        Prod.snd Prod.snd Prod.fst θ₁ ∧
      IsGloballyIdentifiable mutualAct1Admissible mutualAct1VectorField
        Prod.snd Prod.snd Prod.snd θ₁ ∧
      IsGloballyIdentifiable mutualAct1InvAdmissible mutualAct1VectorField
        Prod.fst Prod.fst Prod.fst θ₁ ∧
      IsGloballyIdentifiable mutualAct1InvAdmissible mutualAct1VectorField
        Prod.fst Prod.fst Prod.snd θ₁ := by
  intro θ₁
  have hθ₁_inv := (mem_mutualAct1InvAdmissible_iff (θ := θ₁)).mpr isLocallyInvertible_sin
  have hθ₁_adm := (mem_mutualAct1Admissible_iff (θ := θ₁)).mpr Real.contDiff_sin
  refine ⟨hθ₁_inv, fun hinj ↦ Real.pi_ne_zero (hinj (by simp [θ₁, Real.sin_pi, Real.sin_zero])),
    mutualAct1_case1_f_globallyIdentifiable hθ₁_adm,
    mutualAct1_case1_d_globallyIdentifiable hθ₁_adm,
    mutualAct1_case2_f_globallyIdentifiable hθ₁_inv one_ne_zero,
    mutualAct1_case2_d_globallyIdentifiable hθ₁_inv one_ne_zero⟩

/-- Joint non-vacuity benchmark for `mutualAct2VectorField` at `(errataNonAffineDiffeo, 2, 1)`:
all three components `f`, `c`, and `d` are globally identifiable when `X₁` is observed. -/
theorem mutualAct2_sinPerturb_joint_identifiable :
    let θ₁ : (ℝ → ℝ) × ℝ × ℝ := (errataNonAffineDiffeo, (2 : ℝ), (1 : ℝ))
    θ₁ ∈ mutualAct2InvAdmissible ∧ ¬ IsAffineRealFun θ₁.1 ∧
      IsGloballyIdentifiable mutualAct2InvAdmissible mutualAct2VectorField
        Prod.fst Prod.fst Prod.fst θ₁ ∧
      IsGloballyIdentifiable mutualAct2InvAdmissible mutualAct2VectorField
        Prod.fst Prod.fst (fun θ ↦ θ.2.1) θ₁ ∧
      IsGloballyIdentifiable mutualAct2InvAdmissible mutualAct2VectorField
        Prod.fst Prod.fst (fun θ ↦ θ.2.2) θ₁ := by
  intro θ₁
  have hθ₁ : θ₁ ∈ mutualAct2InvAdmissible :=
    mem_mutualAct2InvAdmissible_iff.mpr isLocallyInvertible_errataNonAffineDiffeo
  have hnaff := not_isAffineRealFun_errataNonAffineDiffeo
  exact ⟨hθ₁, hnaff, mutualAct2_case3_nonAffine_f_globallyIdentifiable hθ₁ hnaff one_ne_zero,
    mutualAct2_case3_nonAffine_c_globallyIdentifiable hθ₁ hnaff,
    mutualAct2_case3_nonAffine_d_globallyIdentifiable hθ₁ hnaff one_ne_zero⟩

/-- Joint non-vacuity benchmark for `pureScalingVectorField` at `errataNonAffineDiffeo`: the
nonlinear locally invertible function is structurally non-identifiable on `[-1, 1]` and globally
non-identifiable when only `X₁` is observed. -/
theorem pureScaling_sinPerturb_nonIdentifiable :
    errataNonAffineDiffeo ∈ pureScalingAdmissible ∧ ¬ IsAffineRealFun errataNonAffineDiffeo ∧
      IsStructurallyNonIdentifiableOn pureScalingAdmissible pureScalingVectorField
        Prod.fst Prod.fst id (Set.Icc (-1) 1) errataNonAffineDiffeo ∧
      IsGloballyNonIdentifiable pureScalingAdmissible pureScalingVectorField
        Prod.fst Prod.fst id errataNonAffineDiffeo := by
  have hf := mem_pureScalingAdmissible_iff.mpr isLocallyInvertible_errataNonAffineDiffeo
  exact ⟨hf, not_isAffineRealFun_errataNonAffineDiffeo,
    pureScaling_isStructurallyNonIdentifiableOn hf (by norm_num),
    pureScaling_isGloballyNonIdentifiable hf⟩

/-- Joint non-vacuity benchmark for `hillGRNVectorField` at `(K, d) = (2, 1)`: `d` and `K ^ 2` are
globally identifiable, while `K` is locally identifiable yet globally non-identifiable. -/
theorem hillGRN_concrete_joint_identifiable :
    let p₁ : ℝ × ℝ := ((2 : ℝ), (1 : ℝ))
    IsGloballyIdentifiable {p : ℝ × ℝ | p.1 ≠ 0} hillGRNVectorField id id Prod.snd p₁ ∧
      IsGloballyIdentifiable {p : ℝ × ℝ | p.1 ≠ 0} hillGRNVectorField id id (fun p ↦ p.1 ^ 2) p₁ ∧
      IsScalarLocallyIdentifiable {p : ℝ × ℝ | p.1 ≠ 0} hillGRNVectorField id id Prod.fst p₁ ∧
      IsGloballyNonIdentifiable {p : ℝ × ℝ | p.1 ≠ 0} hillGRNVectorField id id Prod.fst p₁ :=
  ⟨hillGRN_isGloballyIdentifiable_d two_ne_zero, hillGRN_isGloballyIdentifiable_K_sq two_ne_zero,
   hillGRN_isScalarLocallyIdentifiable_K two_ne_zero,
   hillGRN_isGloballyNonIdentifiable_K two_ne_zero⟩

/-- Joint non-vacuity benchmark for `crnVectorField` induced by the nonlinear mass-action rate
`g(x) = 1 + x ^ 2` (`f(x) = x + x ^ 3`, `d = 2`): `(f, d)` is globally identifiable under `X₂`,
while under `X₁` `d` is globally identifiable and `f` is structurally non-identifiable on
`[-1, 1]` (and globally identifiable under known initial conditions). -/
theorem crn_cubicMassAction_joint_identifiable :
    let g : ℝ → ℝ := fun x ↦ 1 + x ^ 2
    let θ₁ : (ℝ → ℝ) × ℝ := (fun x ↦ x + x ^ 3, (2 : ℝ))
    crnMassActionVectorField g 2 = crnVectorField θ₁ ∧ θ₁ ∈ crnInvAdmissible ∧
      ¬ IsAffineRealFun θ₁.1 ∧
      IsGloballyIdentifiable crnAdmissible crnVectorField Prod.snd Prod.snd id θ₁ ∧
      IsGloballyIdentifiable crnInvAdmissible crnVectorField Prod.fst Prod.fst Prod.snd θ₁ ∧
      IsStructurallyNonIdentifiableOn crnInvAdmissible crnVectorField
        Prod.fst Prod.fst Prod.fst (Set.Icc (-1) 1) θ₁ ∧
      IsGloballyIdentifiable crnAdmissible crnVectorField Prod.fst id id θ₁ := by
  intro g θ₁
  have hma : crnMassActionVectorField g 2 = crnVectorField θ₁ := by
    rw [crnMassActionVectorField_eq_crnVectorField]
    exact congrArg (fun f ↦ crnVectorField (f, 2)) (funext fun x ↦ by dsimp only [g, θ₁]; ring)
  have hinv : IsLocallyInvertible θ₁.1 := by
    refine isLocallyInvertible_of_deriv_ne_zero (contDiff_id.add (contDiff_id.pow 3)) fun x ↦ ?_
    have hd : HasDerivAt (fun y : ℝ ↦ y + y ^ 3) (1 + 3 * x ^ 2) x :=
      (hasDerivAt_id x).add (by simpa using hasDerivAt_pow 3 x)
    rw [show θ₁.1 = fun y : ℝ ↦ y + y ^ 3 from rfl, hd.deriv]; nlinarith [sq_nonneg x]
  have hθ₁_inv := (mem_crnInvAdmissible (θ := θ₁)).mpr hinv
  have hθ₁_adm := (mem_crnAdmissible (θ := θ₁)).mpr hinv.contDiff
  have hnaff : ¬ IsAffineRealFun θ₁.1 := by
    intro haff; obtain ⟨a, b, hab⟩ := isAffineRealFun_iff.mp haff
    have h0 := hab 0; have h1 := hab 1; have h2 := hab 2; dsimp only [θ₁] at h0 h1 h2; linarith
  exact ⟨hma, hθ₁_inv, hnaff,
    crn_snd_globallyIdentifiable_of_not_affine hθ₁_adm hnaff (by norm_num),
    crn_fst_globallyIdentifiable_d_of_not_affine hθ₁_inv hnaff,
    crn_fst_nonIdentifiableOn_Icc_f hθ₁_inv (by norm_num),
    crn_fst_knownIC_globallyIdentifiable hθ₁_adm⟩

/-- Joint non-vacuity benchmark for `lv2VectorField` at the classical predator–prey system
`f(x₁, x₂) = -x₁ * x₂`, `α = 1`, `γ = 1`, `δ = -1`: `(f, α, γ, δ)` is globally identifiable under
full-state observation `id`, whereas `f` is globally non-identifiable under `X₁` or `X₂` alone. -/
theorem lv2_classicalPredatorPrey_joint_identifiable :
    let θ₁ : (ℝ × ℝ → ℝ) × ℝ × ℝ × ℝ := (fun p : ℝ × ℝ ↦ -p.1 * p.2, (1 : ℝ), (1 : ℝ), (-1 : ℝ))
    θ₁ ∈ lv2Admissible ∧ ¬ IsHomogeneousLinear2 θ₁.1 ∧
      IsGloballyIdentifiable lv2Admissible lv2VectorField id id id θ₁ ∧
      IsGloballyNonIdentifiable lv2Admissible lv2VectorField Prod.fst Prod.fst (fun θ ↦ θ.1) θ₁ ∧
      IsGloballyNonIdentifiable lv2Admissible lv2VectorField
        Prod.snd Prod.snd (fun θ ↦ θ.1) θ₁ := by
  intro θ₁; have hθ₁ := (mem_lv2Admissible (θ := θ₁)).mpr ((contDiff_fst.neg).mul contDiff_snd)
  have hglob : IsGloballyIdentifiable lv2Admissible lv2VectorField id id id θ₁ := by
    have hb := lv2_id_globallyIdentifiable_bilinear
      (α₁ := 1) (β := 1) (γ₁ := 1) (δ₁ := -1) one_ne_zero one_ne_zero
    rwa [show (fun p : ℝ × ℝ ↦ -(1 : ℝ) * p.1 * p.2) = fun p : ℝ × ℝ ↦ -p.1 * p.2 from
      funext fun p ↦ by ring] at hb
  exact ⟨hθ₁, not_isHomogeneousLinear2_neg_mul, hglob,
    lv2_fst_globallyNonIdentifiable_f hθ₁, lv2_snd_globallyNonIdentifiable_f hθ₁⟩

end IntendedDomainBenchmarks

end Papers.arxiv_2606_30289
