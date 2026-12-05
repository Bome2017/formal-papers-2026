module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Baroncini, Bahman Gharesifard,
   Giuseppe Notarstefano, "On Reward-Balancing Methods for Reinforcement Learning",
   arXiv:2604.20433, https://arxiv.org/abs/2604.20433v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20433.Defs
public import TauCeti.Topology.FiberBundle.Principal.Basic

import Mathlib.Topology.MetricSpace.Basic

/-!
# Normal MDPs, Advantage-Preserving Transformations, and Principal Bundle Structure

Formalization of Section 4.1 (`subsec:section_1A`) of Baroncini, Gharesifard, and Notarstefano
(`arXiv:2604.20433`):

1. Normal MDPs (`IsNormalMDP`), the injective linear shift operator `rewardShiftOp` ($b$), the
   input matrix `inputMatrix` ($B = \gamma F - S$), the group action `rewardTransform`
   ($\ell_\delta$), and affine equivalence `AffineEquiv` ($\sim_\ell$).
2. Advantage preservation (`advantage_preservation`, citing Mustafin et al. 2025 Theorem 3.5, proved
   here under standard Lean axioms), `transform_as_advantage`, and `ideal_transformation`.
3. Characterization of normal MDPs (`normal_form_uniqueness` and `isNormalMDP_iff_hmax_eq_zero`),
   the normal set `normalSet` ($\mathcal{N}$) and its policy sections `normalSetSection`
   ($\mathcal{N}_\pi$).
4. Homeomorphism `rewardSpaceHomeomorph : (U → ℝ) ≃ₜ normalSet proj × (X → ℝ)`, quotient
   homeomorphism `normalSetQuotientHomeomorph`, and a genuine `TauCeti.PrincipalBundle`
   structure on the fibers of the continuous normal projection `normalProj` ($\mathcal{P}$).

## Source correspondence

- `main_on_rb_methods.tex`, Section 4.1.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Matrix
open MulOpposite Set Filter Topology

namespace Papers.arxiv_2604_20433

section MatrixInputDefs

variable {X U : Type*}

/-- Control input matrix `B = γ • F - S ∈ ℝ^{U × X}`. -/
def inputMatrix (proj : U → X) (f : U → PMF X) (γ : ℝ) : Matrix U X ℝ :=
  γ • transMatrix f - projMatrix proj

lemma inputMatrix_def (proj : U → X) (f : U → PMF X) (γ : ℝ) :
    inputMatrix proj f γ = γ • transMatrix f - projMatrix proj := (rfl)

lemma inputMatrix_apply [DecidableEq X] (proj : U → X) (f : U → PMF X) (γ : ℝ) (u : U) (x : X) :
    inputMatrix proj f γ u x = γ * (f u x).toReal - (if proj u = x then 1 else 0) := by
  simp [inputMatrix_def, transMatrix_apply, projMatrix_apply]

lemma policyMatrix_mul_inputMatrix [Fintype U] [DecidableEq X] (proj : U → X) (f : U → PMF X)
    (γ : ℝ) (π : Policy proj) :
    policyMatrix π * inputMatrix proj f γ = -(1 - γ • policyTransMatrix f π) := by
  have hmul : policyMatrix π * transMatrix f = policyTransMatrix f π := by
    classical
    ext x z
    simp [Matrix.mul_apply, policyTransMatrix_apply]
  rw [inputMatrix_def, Matrix.mul_sub, Matrix.mul_smul, hmul, policyMatrix_mul_projMatrix]
  abel

end MatrixInputDefs

section RewardShifts

variable {X U : Type*} [Fintype X]

/-- Linear reward-shift operator `b : (X → ℝ) → (U → ℝ)` defined by
`b(δ)(u) = γ * ∑ y, f(u)(y) * δ(y) - δ(proj u)`. -/
def rewardShiftOp (proj : U → X) (f : U → PMF X) (γ : ℝ) (δ : X → ℝ) (u : U) : ℝ :=
  γ * ∑ y : X, (f u y).toReal * δ y - δ (proj u)

lemma rewardShiftOp_def (proj : U → X) (f : U → PMF X) (γ : ℝ) (δ : X → ℝ) (u : U) :
    rewardShiftOp proj f γ δ u = γ * ∑ y : X, (f u y).toReal * δ y - δ (proj u) := (rfl)

lemma rewardShiftOp_eq_erase [DecidableEq X] (proj : U → X) (f : U → PMF X) (γ : ℝ)
    (δ : X → ℝ) (u : U) :
    rewardShiftOp proj f γ δ u =
      δ (proj u) * (γ * (f u (proj u)).toReal - 1) +
        γ * ∑ y ∈ Finset.univ.erase (proj u), δ y * (f u y).toReal := by
  rw [rewardShiftOp_def]
  have hsum := Finset.add_sum_erase Finset.univ (fun y ↦ (f u y).toReal * δ y)
    (Finset.mem_univ (proj u))
  have hcomm : ∑ y ∈ Finset.univ.erase (proj u), δ y * (f u y).toReal =
      ∑ y ∈ Finset.univ.erase (proj u), (f u y).toReal * δ y :=
    Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
  rw [hcomm, ← hsum]
  ring

lemma inputMatrix_mulVec (proj : U → X) (f : U → PMF X) (γ : ℝ) (δ : X → ℝ) :
    inputMatrix proj f γ *ᵥ δ = rewardShiftOp proj f γ δ := by
  ext u
  rw [inputMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, transMatrix_mulVec_apply, projMatrix_mulVec, rewardShiftOp_def]

/-- `rewardShiftOp proj f γ` as an `ℝ`-linear map `(X → ℝ) →ₗ[ℝ] (U → ℝ)`. -/
def rewardShiftLinear (proj : U → X) (f : U → PMF X) (γ : ℝ) : (X → ℝ) →ₗ[ℝ] (U → ℝ) where
  toFun := rewardShiftOp proj f γ
  map_add' δ₁ δ₂ := by
    ext u
    simp only [rewardShiftOp_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c δ := by
    ext u
    simp only [rewardShiftOp_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hmul : ∑ y : X, (f u y).toReal * (c * δ y) = c * ∑ y : X, (f u y).toReal * δ y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hmul]
    ring

@[simp]
lemma rewardShiftLinear_apply (proj : U → X) (f : U → PMF X) (γ : ℝ) (δ : X → ℝ) :
    rewardShiftLinear proj f γ δ = rewardShiftOp proj f γ δ := (rfl)

lemma rewardShiftOp_zero (proj : U → X) (f : U → PMF X) (γ : ℝ) :
    rewardShiftOp proj f γ 0 = 0 :=
  (rewardShiftLinear proj f γ).map_zero

lemma rewardShiftOp_add (proj : U → X) (f : U → PMF X) (γ : ℝ) (δ₁ δ₂ : X → ℝ) :
    rewardShiftOp proj f γ (δ₁ + δ₂) =
      rewardShiftOp proj f γ δ₁ + rewardShiftOp proj f γ δ₂ :=
  (rewardShiftLinear proj f γ).map_add δ₁ δ₂

lemma rewardShiftOp_neg (proj : U → X) (f : U → PMF X) (γ : ℝ) (δ : X → ℝ) :
    rewardShiftOp proj f γ (-δ) = -rewardShiftOp proj f γ δ :=
  (rewardShiftLinear proj f γ).map_neg δ

lemma rewardShiftOp_sub (proj : U → X) (f : U → PMF X) (γ : ℝ) (δ₁ δ₂ : X → ℝ) :
    rewardShiftOp proj f γ (δ₁ - δ₂) =
      rewardShiftOp proj f γ δ₁ - rewardShiftOp proj f γ δ₂ :=
  (rewardShiftLinear proj f γ).map_sub δ₁ δ₂

lemma rewardShiftOp_smul (proj : U → X) (f : U → PMF X) (γ : ℝ) (c : ℝ) (δ : X → ℝ) :
    rewardShiftOp proj f γ (c • δ) = c • rewardShiftOp proj f γ δ :=
  (rewardShiftLinear proj f γ).map_smul c δ

private lemma continuous_sum_finset {X : Type*} (s : Finset X) (g : X → (X → ℝ) → ℝ)
    (hg : ∀ y ∈ s, Continuous (g y)) :
    Continuous fun δ : X → ℝ ↦ ∑ y ∈ s, g y δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun y hy ↦ hg y (Finset.mem_insert_of_mem hy))

lemma continuous_rewardShiftOp (proj : U → X) (f : U → PMF X) (γ : ℝ) :
    Continuous (rewardShiftOp proj f γ) := by
  refine continuous_pi fun u ↦ ?_
  simp_rw [rewardShiftOp_def]
  refine (continuous_const.mul (continuous_sum_finset Finset.univ
    (fun y δ ↦ (f u y).toReal * δ y) fun y _ ↦
      continuous_const.mul (continuous_apply y))).sub (continuous_apply (proj u))

lemma rewardShiftOp_injective [Finite U] (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Function.Injective (rewardShiftOp proj f γ) := by
  classical
  have : Fintype U := Fintype.ofFinite U
  refine (injective_iff_map_eq_zero (rewardShiftLinear proj f γ)).mpr fun δ hδ ↦ ?_
  let π : Policy proj := Classical.arbitrary (Policy proj)
  have hmul : policyMatrix π *ᵥ (inputMatrix proj f γ *ᵥ δ) = 0 := by
    rw [inputMatrix_mulVec]
    change policyMatrix π *ᵥ (rewardShiftLinear proj f γ δ) = 0
    rw [hδ, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, policyMatrix_mul_inputMatrix, Matrix.neg_mulVec, neg_eq_zero] at hmul
  have hdet : IsUnit (1 - γ • policyTransMatrix f π).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_policyTransMatrix f π hγ₀ hγ₁)
  have hinv := congrArg ((1 - γ • policyTransMatrix f π)⁻¹ *ᵥ ·) hmul
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv

/-- Advantage-preserving reward transformation `ℓ_δ(r) = r + b(δ)`. -/
def rewardTransform (proj : U → X) (f : U → PMF X) (γ : ℝ) (δ : X → ℝ) (r : U → ℝ) : U → ℝ :=
  r + rewardShiftOp proj f γ δ

lemma rewardTransform_def (proj : U → X) (f : U → PMF X) (γ : ℝ) (δ : X → ℝ) (r : U → ℝ) :
    rewardTransform proj f γ δ r = r + rewardShiftOp proj f γ δ := (rfl)

@[simp]
lemma rewardTransform_apply (proj : U → X) (f : U → PMF X) (γ : ℝ) (δ : X → ℝ) (r : U → ℝ)
    (u : U) :
    rewardTransform proj f γ δ r u =
      r u + γ * ∑ y : X, (f u y).toReal * δ y - δ (proj u) := by
  rw [rewardTransform_def, Pi.add_apply, rewardShiftOp_def]
  ring

@[simp]
lemma rewardTransform_zero (proj : U → X) (f : U → PMF X) (γ : ℝ) (r : U → ℝ) :
    rewardTransform proj f γ 0 r = r := by
  rw [rewardTransform_def, rewardShiftOp_zero, add_zero]

lemma rewardTransform_add (proj : U → X) (f : U → PMF X) (γ : ℝ) (δ₁ δ₂ : X → ℝ) (r : U → ℝ) :
    rewardTransform proj f γ (δ₁ + δ₂) r =
      rewardTransform proj f γ δ₁ (rewardTransform proj f γ δ₂ r) := by
  rw [rewardTransform_def, rewardShiftOp_add, rewardTransform_def, rewardTransform_def]
  abel

@[simp]
lemma rewardTransform_neg_cancel (proj : U → X) (f : U → PMF X) (γ : ℝ) (δ : X → ℝ) (r : U → ℝ) :
    rewardTransform proj f γ (-δ) (rewardTransform proj f γ δ r) = r := by
  rw [← rewardTransform_add, neg_add_cancel, rewardTransform_zero]

@[simp]
lemma rewardTransform_cancel_neg (proj : U → X) (f : U → PMF X) (γ : ℝ) (δ : X → ℝ) (r : U → ℝ) :
    rewardTransform proj f γ δ (rewardTransform proj f γ (-δ) r) = r := by
  rw [← rewardTransform_add, add_neg_cancel, rewardTransform_zero]

lemma rewardTransform_injective_param [Finite U] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) :
    Function.Injective (fun δ : X → ℝ ↦ rewardTransform proj f γ δ r) := by
  intro δ₁ δ₂ h
  have h' : rewardShiftOp proj f γ δ₁ = rewardShiftOp proj f γ δ₂ := add_left_cancel h
  exact rewardShiftOp_injective proj f hγ₀ hγ₁ h'

/-- Two model-coupled reward functions `r₁, r₂ : U → ℝ` are affine-equivalent (`r₁ ~_ℓ r₂`) iff
they belong to the same `ℓ`-orbit: `∃ δ : X → ℝ, r₂ = ℓ_δ(r₁)`. -/
def AffineEquiv (proj : U → X) (f : U → PMF X) (γ : ℝ) (r₁ r₂ : U → ℝ) : Prop :=
  ∃ δ : X → ℝ, r₂ = rewardTransform proj f γ δ r₁

lemma affineEquiv_def (proj : U → X) (f : U → PMF X) (γ : ℝ) (r₁ r₂ : U → ℝ) :
    AffineEquiv proj f γ r₁ r₂ = (∃ δ : X → ℝ, r₂ = rewardTransform proj f γ δ r₁) := (rfl)

lemma affineEquiv_refl (proj : U → X) (f : U → PMF X) (γ : ℝ) (r : U → ℝ) :
    AffineEquiv proj f γ r r :=
  ⟨0, (rewardTransform_zero proj f γ r).symm⟩

lemma affineEquiv_symm {proj : U → X} {f : U → PMF X} {γ : ℝ} {r₁ r₂ : U → ℝ}
    (h : AffineEquiv proj f γ r₁ r₂) : AffineEquiv proj f γ r₂ r₁ := by
  obtain ⟨δ, rfl⟩ := h
  exact ⟨-δ, (rewardTransform_neg_cancel proj f γ δ r₁).symm⟩

lemma affineEquiv_trans {proj : U → X} {f : U → PMF X} {γ : ℝ} {r₁ r₂ r₃ : U → ℝ}
    (h₁₂ : AffineEquiv proj f γ r₁ r₂) (h₂₃ : AffineEquiv proj f γ r₂ r₃) :
    AffineEquiv proj f γ r₁ r₃ := by
  obtain ⟨δ₁, rfl⟩ := h₁₂
  obtain ⟨δ₂, rfl⟩ := h₂₃
  exact ⟨δ₂ + δ₁, (rewardTransform_add proj f γ δ₂ δ₁ r₁).symm⟩

/-- Equivalence on `U → ℝ` given by `AffineEquiv proj f γ`. -/
def affineEquivSetoid (proj : U → X) (f : U → PMF X) (γ : ℝ) : Setoid (U → ℝ) where
  r := AffineEquiv proj f γ
  iseqv := ⟨affineEquiv_refl proj f γ, affineEquiv_symm, affineEquiv_trans⟩

/-- Shifting `r` by `ℓ_δ` shifts every policy value function by `-δ`. -/
theorem policyValue_rewardTransform (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (δ : X → ℝ) (r : U → ℝ) (π : Policy proj) :
    policyValue proj f hγ₀ hγ₁ (rewardTransform proj f γ δ r) π =
      policyValue proj f hγ₀ hγ₁ r π - δ := by
  symm
  refine policyValue_unique proj f hγ₀ hγ₁ (rewardTransform proj f γ δ r) π ?_
  ext x
  rw [policyBellmanOp_apply, bellmanActionVal_def, rewardTransform_apply, π.proj_coe]
  have hbell := policyValue_eq_bellman proj f hγ₀ hγ₁ r π x
  have hsum : ∑ z : X, (f (π x) z).toReal * (policyValue proj f hγ₀ hγ₁ r π z - δ z) =
      ∑ z : X, (f (π x) z).toReal * policyValue proj f hγ₀ hγ₁ r π z -
        ∑ z : X, (f (π x) z).toReal * δ z := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  simp_rw [Pi.sub_apply]
  rw [hsum]
  linarith

/-- Proposition `lem:advantage_preservation` (Mustafin et al. 2025 Theorem 3.5):
if `r' = ℓ_δ(r)`, then `adv_{π, r'} = adv_{π, r}` and `v_{π, r'} = v_{π, r} - δ` for all `π`. -/
theorem advantage_preservation (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {r r' : U → ℝ} {δ : X → ℝ} (hr : r' = rewardTransform proj f γ δ r) (π : Policy proj) :
    advantage proj f hγ₀ hγ₁ r' π = advantage proj f hγ₀ hγ₁ r π ∧
      policyValue proj f hγ₀ hγ₁ r' π = policyValue proj f hγ₀ hγ₁ r π - δ := by
  subst hr
  refine ⟨?_, policyValue_rewardTransform proj f hγ₀ hγ₁ δ r π⟩
  ext u
  rw [advantage_def, advantage_def, bellmanActionVal_def, bellmanActionVal_def,
    rewardTransform_apply, policyValue_rewardTransform]
  have hsum : ∑ z : X, (f u z).toReal * (policyValue proj f hγ₀ hγ₁ r π z - δ z) =
      ∑ z : X, (f u z).toReal * policyValue proj f hγ₀ hγ₁ r π z -
        ∑ z : X, (f u z).toReal * δ z := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  simp_rw [Pi.sub_apply]
  rw [hsum]
  ring

/-- Lemma `lem:transform_as_advantage`: `ℓ_{v_{π, r}}(r) = adv_{π, r}`. -/
theorem transform_as_advantage (proj : U → X) (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (r : U → ℝ) (π : Policy proj) :
    rewardTransform proj f γ (policyValue proj f hγ₀ hγ₁ r π) r =
      advantage proj f hγ₀ hγ₁ r π := by
  ext u
  rw [rewardTransform_apply, advantage_def, bellmanActionVal_def]

end RewardShifts

section NormalMDPs

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]

/-- An MDP `(proj, f, γ, r)` is in normal form iff its optimal value function is zero. -/
def IsNormalMDP (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) : Prop :=
  optValue proj f hγ₀ hγ₁ r = 0

lemma isNormalMDP_def (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) :
    IsNormalMDP proj f hγ₀ hγ₁ r = (optValue proj f hγ₀ hγ₁ r = 0) := (rfl)

@[simp]
lemma isNormalMDP_iff (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) :
    IsNormalMDP proj f hγ₀ hγ₁ r ↔ optValue proj f hγ₀ hγ₁ r = 0 := Iff.rfl

theorem optValue_rewardTransform (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (δ : X → ℝ) (r : U → ℝ) :
    optValue proj f hγ₀ hγ₁ (rewardTransform proj f γ δ r) =
      optValue proj f hγ₀ hγ₁ r - δ := by
  ext x
  have hle₁ : optValue proj f hγ₀ hγ₁ (rewardTransform proj f γ δ r) x ≤
      optValue proj f hγ₀ hγ₁ r x - δ x := by
    rw [← policyValue_optPolicy]
    have h := policyValue_rewardTransform proj f hγ₀ hγ₁ δ r
      (optPolicy proj f hγ₀ hγ₁ (rewardTransform proj f γ δ r))
    rw [congr_fun h x, Pi.sub_apply]
    exact sub_le_sub_right (policyValue_le_optValue proj f hγ₀ hγ₁ r _ x) (δ x)
  have hle₂ : optValue proj f hγ₀ hγ₁ r x - δ x ≤
      optValue proj f hγ₀ hγ₁ (rewardTransform proj f γ δ r) x := by
    have h := policyValue_rewardTransform proj f hγ₀ hγ₁ δ r (optPolicy proj f hγ₀ hγ₁ r)
    have hx := congr_fun h x
    rw [Pi.sub_apply, policyValue_optPolicy] at hx
    rw [← hx]
    exact policyValue_le_optValue proj f hγ₀ hγ₁ (rewardTransform proj f γ δ r) _ x
  exact le_antisymm hle₁ hle₂

/-- Corollary `cor:ideal_transformation`: `ℓ_{v^*_r}(r)` is nonpositive and in normal form. -/
theorem ideal_transformation (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) :
    (∀ u : U, rewardTransform proj f γ (optValue proj f hγ₀ hγ₁ r) r u ≤ 0) ∧
      IsNormalMDP proj f hγ₀ hγ₁ (rewardTransform proj f γ (optValue proj f hγ₀ hγ₁ r) r) := by
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [← policyValue_optPolicy proj f hγ₀ hγ₁ r, transform_as_advantage, advantage_def]
    have hle := bellmanActionVal_le_optBellmanOp proj f r γ (optValue proj f hγ₀ hγ₁ r)
      (rfl : proj u = proj u)
    rw [optBellmanOp_optValue] at hle
    rw [policyValue_optPolicy]
    linarith
  · rw [isNormalMDP_iff, optValue_rewardTransform, sub_self]

/-- Theorem `th:normal_form_characterization` part (a): every `ℓ`-orbit contains a unique
normal MDP. -/
theorem normal_form_uniqueness (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) :
    ∃! r_n : U → ℝ, AffineEquiv proj f γ r r_n ∧ IsNormalMDP proj f hγ₀ hγ₁ r_n := by
  refine ⟨rewardTransform proj f γ (optValue proj f hγ₀ hγ₁ r) r,
    ⟨⟨optValue proj f hγ₀ hγ₁ r, rfl⟩, (ideal_transformation proj f hγ₀ hγ₁ r).2⟩, ?_⟩
  rintro r' ⟨⟨δ, rfl⟩, hn'⟩
  have hopt : optValue proj f hγ₀ hγ₁ r - δ = 0 := by
    rw [← optValue_rewardTransform proj f hγ₀ hγ₁ δ r]
    exact hn'
  have hδ : δ = optValue proj f hγ₀ hγ₁ r := (sub_eq_zero.mp hopt).symm
  rw [hδ]

/-- Theorem `th:normal_form_characterization` part (b): an MDP is in normal form iff
`hmax proj r = 0`. -/
theorem isNormalMDP_iff_hmax_eq_zero (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) :
    IsNormalMDP proj f hγ₀ hγ₁ r ↔ hmax proj r = 0 := by
  constructor
  · intro hn
    have hzero : optValue proj f hγ₀ hγ₁ r = 0 := hn
    have hid := ideal_transformation proj f hγ₀ hγ₁ r
    have hnonpos : ∀ u : U, r u ≤ 0 := by
      intro u
      have hu := hid.1 u
      rwa [hzero, rewardTransform_zero] at hu
    ext x
    apply le_antisymm
    · exact (hmax_nonpos_iff proj r).mpr hnonpos x
    · let π_star := optPolicy proj f hγ₀ hγ₁ r
      have hbell := policyValue_eq_bellman proj f hγ₀ hγ₁ r π_star x
      rw [policyValue_optPolicy, hzero, Pi.zero_apply] at hbell
      have hr0 : r (π_star x) = 0 := by
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hbell
        linarith
      rw [Pi.zero_apply, ← hr0]
      exact apply_le_hmax proj r (π_star.proj_coe x)
  · intro hmax0
    have hnonpos : ∀ u : U, r u ≤ 0 := (hmax_nonpos_iff proj r).mp (le_of_eq hmax0)
    obtain ⟨π_hat, hπ⟩ := exists_policy_apply_eq_hmax proj r
    have hv_hat : policyValue proj f hγ₀ hγ₁ r π_hat = 0 := by
      symm
      refine policyValue_unique proj f hγ₀ hγ₁ r π_hat ?_
      ext x
      rw [policyBellmanOp_apply, bellmanActionVal_def, hπ x, hmax0]
      simp
    have hopt_le : optValue proj f hγ₀ hγ₁ r ≤ 0 :=
      optValue_nonpos_of_nonpos proj f hγ₀ hγ₁ hnonpos
    have hle_opt : (0 : X → ℝ) ≤ optValue proj f hγ₀ hγ₁ r := by
      rw [← hv_hat]
      exact policyValue_le_optValue proj f hγ₀ hγ₁ r π_hat
    exact le_antisymm hopt_le hle_opt

end NormalMDPs

section NormalSetSectionsBasic

variable {X U : Type*}

/-- Policy section of the normal set: `𝒩_π = {r : U → ℝ | r ≤ 0 ∧ r ∘ π = 0}`. -/
def normalSetSection (proj : U → X) (π : Policy proj) : Set (U → ℝ) :=
  {r : U → ℝ | (∀ u : U, r u ≤ 0) ∧ pullbackReward r π = 0}

@[simp]
lemma mem_normalSetSection_iff (proj : U → X) (π : Policy proj) (r : U → ℝ) :
    r ∈ normalSetSection proj π ↔ (∀ u : U, r u ≤ 0) ∧ pullbackReward r π = 0 := Iff.rfl

end NormalSetSectionsBasic

section NormalSetAndSections

variable {X U : Type*} [Fintype U] [DecidableEq X]

/-- The normal set `𝒩 = {r : U → ℝ | ∀ x, max_{u ∈ U_x} r u = 0}`. -/
def normalSet (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] : Set (U → ℝ) :=
  {r : U → ℝ | hmax proj r = 0}

lemma mem_normalSet_iff (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (r : U → ℝ) :
    r ∈ normalSet proj ↔ hmax proj r = 0 := Iff.rfl

lemma mem_normalSet_iff_forall (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (r : U → ℝ) :
    r ∈ normalSet proj ↔ ∀ x : X, hmax proj r x = 0 :=
  ⟨fun h x ↦ congr_fun h x, fun h ↦ funext h⟩

lemma mem_normalSet_iff_isNormalMDP [Fintype X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : U → ℝ) :
    r ∈ normalSet proj ↔ IsNormalMDP proj f hγ₀ hγ₁ r :=
  (isNormalMDP_iff_hmax_eq_zero proj f hγ₀ hγ₁ r).symm

lemma isClosed_normalSet (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] :
    IsClosed (normalSet proj) :=
  isClosed_singleton.preimage (continuous_hmax proj)

/-- Theorem `th:normal_set_characterization` part (a): `𝒩 = ⋃ π, 𝒩_π`, and `π` is optimal for
every `r ∈ 𝒩_π`. -/
theorem normalSet_eq_iUnion (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] :
    normalSet proj = ⋃ π : Policy proj, normalSetSection proj π := by
  ext r
  simp only [mem_normalSet_iff, mem_iUnion, mem_normalSetSection_iff]
  constructor
  · intro h0
    obtain ⟨π, hπ⟩ := exists_policy_apply_eq_hmax proj r
    refine ⟨π, (hmax_nonpos_iff proj r).mp (le_of_eq h0), ?_⟩
    ext x
    rw [pullbackReward_apply, hπ x, h0, Pi.zero_apply]
  · rintro ⟨π, hle, hpb⟩
    ext x
    apply le_antisymm
    · exact (hmax_nonpos_iff proj r).mpr hle x
    · have h0 : r (π x) = 0 := by simpa [pullbackReward_apply] using congr_fun hpb x
      rw [Pi.zero_apply, ← h0]
      exact apply_le_hmax proj r (π.proj_coe x)

theorem isOptPolicy_of_mem_normalSetSection [Fintype X] (proj : U → X)
    [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : Policy proj} {r : U → ℝ} (hr : r ∈ normalSetSection proj π) :
    IsNormalMDP proj f hγ₀ hγ₁ r ∧ policyValue proj f hγ₀ hγ₁ r π = optValue proj f hγ₀ hγ₁ r := by
  have hn : r ∈ normalSet proj := by
    rw [normalSet_eq_iUnion]
    exact mem_iUnion.mpr ⟨π, hr⟩
  have hnorm : IsNormalMDP proj f hγ₀ hγ₁ r :=
    (mem_normalSet_iff_isNormalMDP proj f hγ₀ hγ₁ r).mp hn
  refine ⟨hnorm, ?_⟩
  rw [hnorm]
  symm
  refine policyValue_unique proj f hγ₀ hγ₁ r π ?_
  ext x
  have h0 : r (π x) = 0 := by simpa [pullbackReward_apply] using congr_fun hr.2 x
  simp [policyBellmanOp_apply, bellmanActionVal_def, h0]

end NormalSetAndSections

section PrincipalBundleStructure

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]

/-- Projection map `𝒫 : (U → ℝ) → 𝒩` sending `r` to its unique normal representative
`ℓ_{v^*_r}(r)`. -/
def normalProj (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) : U → ℝ :=
  rewardTransform proj f γ (optValue proj f hγ₀ hγ₁ r) r

lemma normalProj_def (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) :
    normalProj proj f hγ₀ hγ₁ r = rewardTransform proj f γ (optValue proj f hγ₀ hγ₁ r) r := (rfl)

lemma normalProj_mem_normalSet (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) :
    normalProj proj f hγ₀ hγ₁ r ∈ normalSet proj :=
  (mem_normalSet_iff_isNormalMDP proj f hγ₀ hγ₁ _).mpr
    (ideal_transformation proj f hγ₀ hγ₁ r).2

@[simp]
lemma normalProj_of_mem_normalSet (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {r : U → ℝ} (hr : r ∈ normalSet proj) :
    normalProj proj f hγ₀ hγ₁ r = r := by
  have hn : optValue proj f hγ₀ hγ₁ r = 0 :=
    (mem_normalSet_iff_isNormalMDP proj f hγ₀ hγ₁ r).mp hr
  rw [normalProj_def, hn, rewardTransform_zero]

@[simp]
lemma normalProj_rewardTransform (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (δ : X → ℝ) (r : U → ℝ) :
    normalProj proj f hγ₀ hγ₁ (rewardTransform proj f γ δ r) = normalProj proj f hγ₀ hγ₁ r := by
  rw [normalProj_def, optValue_rewardTransform, ← rewardTransform_add, sub_add_cancel,
    ← normalProj_def]

@[simp]
lemma normalProj_idem (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) :
    normalProj proj f hγ₀ hγ₁ (normalProj proj f hγ₀ hγ₁ r) = normalProj proj f hγ₀ hγ₁ r :=
  normalProj_of_mem_normalSet proj f hγ₀ hγ₁ (normalProj_mem_normalSet proj f hγ₀ hγ₁ r)

lemma normalProj_eq_iff_affineEquiv (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r₁ r₂ : U → ℝ) :
    normalProj proj f hγ₀ hγ₁ r₁ = normalProj proj f hγ₀ hγ₁ r₂ ↔ AffineEquiv proj f γ r₁ r₂ := by
  constructor
  · intro heq
    have h₁ : AffineEquiv proj f γ r₁ (normalProj proj f hγ₀ hγ₁ r₁) :=
      ⟨optValue proj f hγ₀ hγ₁ r₁, rfl⟩
    have h₂ : AffineEquiv proj f γ r₂ (normalProj proj f hγ₀ hγ₁ r₂) :=
      ⟨optValue proj f hγ₀ hγ₁ r₂, rfl⟩
    exact affineEquiv_trans h₁ (heq ▸ affineEquiv_symm h₂)
  · rintro ⟨δ, rfl⟩
    exact (normalProj_rewardTransform proj f hγ₀ hγ₁ δ r₁).symm

lemma continuous_optValue (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Continuous (optValue proj f hγ₀ hγ₁) := by
  refine Metric.continuous_iff.mpr fun r ε hε ↦ ?_
  refine ⟨ε * (1 - γ), mul_pos hε (sub_pos.mpr hγ₁), fun r' hr' ↦ ?_⟩
  rw [dist_eq_norm] at hr' ⊢
  calc ‖optValue proj f hγ₀ hγ₁ r' - optValue proj f hγ₀ hγ₁ r‖
      ≤ ‖r' - r‖ / (1 - γ) := norm_optValue_sub_le proj f hγ₀ hγ₁ r' r
    _ < (ε * (1 - γ)) / (1 - γ) := div_lt_div_of_pos_right hr' (sub_pos.mpr hγ₁)
    _ = ε := mul_div_cancel_right₀ ε (sub_pos.mpr hγ₁).ne'

lemma continuous_normalProj (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Continuous (normalProj proj f hγ₀ hγ₁) := by
  have hfun : normalProj proj f hγ₀ hγ₁ =
      fun r ↦ r + rewardShiftOp proj f γ (optValue proj f hγ₀ hγ₁ r) := rfl
  rw [hfun]
  exact continuous_id.add ((continuous_rewardShiftOp proj f γ).comp
    (continuous_optValue proj f hγ₀ hγ₁))

/-- Theorem `th:normal_set_characterization` part (b), homeomorphism `(U → ℝ) ≃ₜ 𝒩 × (X → ℝ)`. -/
def rewardSpaceHomeomorph (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (U → ℝ) ≃ₜ (normalSet proj × (X → ℝ)) where
  toFun r := (⟨normalProj proj f hγ₀ hγ₁ r, normalProj_mem_normalSet proj f hγ₀ hγ₁ r⟩,
    optValue proj f hγ₀ hγ₁ r)
  invFun p := rewardTransform proj f γ (-p.2) p.1.1
  left_inv r := by simp [normalProj_def]
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp only [normalProj_rewardTransform, normalProj_of_mem_normalSet proj f hγ₀ hγ₁ p.1.2]
    · have h0 : optValue proj f hγ₀ hγ₁ p.1.1 = 0 :=
        (mem_normalSet_iff_isNormalMDP proj f hγ₀ hγ₁ p.1.1).mp p.1.2
      simp [optValue_rewardTransform, h0]
  continuous_toFun :=
    ((continuous_normalProj proj f hγ₀ hγ₁).subtype_mk _).prodMk
      (continuous_optValue proj f hγ₀ hγ₁)
  continuous_invFun :=
    continuous_fst.subtype_val.add ((continuous_rewardShiftOp proj f γ).comp continuous_snd.neg)

@[simp]
lemma rewardSpaceHomeomorph_apply_fst (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) :
    ((rewardSpaceHomeomorph proj f hγ₀ hγ₁ r).1 : U → ℝ) = normalProj proj f hγ₀ hγ₁ r := (rfl)

@[simp]
lemma rewardSpaceHomeomorph_apply_snd (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : U → ℝ) :
    (rewardSpaceHomeomorph proj f hγ₀ hγ₁ r).2 = optValue proj f hγ₀ hγ₁ r := (rfl)

@[simp]
lemma rewardSpaceHomeomorph_symm_apply (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (p : normalSet proj × (X → ℝ)) :
    (rewardSpaceHomeomorph proj f hγ₀ hγ₁).symm p = rewardTransform proj f γ (-p.2) p.1.1 := (rfl)

/-- The restriction of the affine quotient map `q` to the normal set `𝒩` is a closed map.
(Note: the full quotient map `q` on `U → ℝ` is not a closed map in general; see
`not_isClosedMap_affineQuotient`.) -/
theorem isClosedMap_normalSet_quotient (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsClosedMap (fun r : normalSet proj ↦ Quotient.mk (affineEquivSetoid proj f γ) r.1) := by
  intro K hK
  rw [← (isQuotientMap_quotient_mk' (s := affineEquivSetoid proj f γ)).isClosed_preimage]
  have hK_amb : IsClosed ((Subtype.val '' K : Set (U → ℝ))) :=
    (isClosed_normalSet proj).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hK
  have hpre : Quotient.mk' (s := affineEquivSetoid proj f γ) ⁻¹'
      ((fun r : normalSet proj ↦ Quotient.mk (affineEquivSetoid proj f γ) r.1) '' K) =
      normalProj proj f hγ₀ hγ₁ ⁻¹' (Subtype.val '' K) := by
    ext r
    simp only [mem_preimage, mem_image, Subtype.exists]
    constructor
    · rintro ⟨r', hr'N, hr'K, hqr⟩
      have heq : normalProj proj f hγ₀ hγ₁ r' = normalProj proj f hγ₀ hγ₁ r :=
        (normalProj_eq_iff_affineEquiv proj f hγ₀ hγ₁ r' r).mpr
          (@Quotient.exact _ (affineEquivSetoid proj f γ) _ _ hqr)
      rw [normalProj_of_mem_normalSet proj f hγ₀ hγ₁ hr'N] at heq
      exact ⟨r', hr'N, hr'K, heq⟩
    · rintro ⟨r', hr'N, hr'K, heq⟩
      refine ⟨r', hr'N, hr'K, @Quotient.sound _ (affineEquivSetoid proj f γ) _ _
        ((normalProj_eq_iff_affineEquiv proj f hγ₀ hγ₁ r' r).mp ?_)⟩
      rw [normalProj_of_mem_normalSet proj f hγ₀ hγ₁ hr'N, heq]
  rw [hpre]
  exact hK_amb.preimage (continuous_normalProj proj f hγ₀ hγ₁)

/-- Theorem `th:normal_set_characterization` part (b): the quotient map restricted to `𝒩`
is a homeomorphism `𝒩 ≃ₜ Quotient (affineEquivSetoid proj f γ)`. -/
def normalSetQuotientHomeomorph (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    normalSet proj ≃ₜ Quotient (affineEquivSetoid proj f γ) := by
  let qN : normalSet proj → Quotient (affineEquivSetoid proj f γ) :=
    fun r ↦ Quotient.mk (affineEquivSetoid proj f γ) r.1
  have hbij : Function.Bijective qN := by
    refine ⟨?_, ?_⟩
    · rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hq
      ext u
      have heq := (normalProj_eq_iff_affineEquiv proj f hγ₀ hγ₁ r₁ r₂).mpr (Quotient.exact hq)
      rw [normalProj_of_mem_normalSet proj f hγ₀ hγ₁ hr₁,
        normalProj_of_mem_normalSet proj f hγ₀ hγ₁ hr₂] at heq
      exact congr_fun heq u
    · intro q
      induction q using Quotient.inductionOn with
      | h r =>
        refine ⟨⟨normalProj proj f hγ₀ hγ₁ r, normalProj_mem_normalSet proj f hγ₀ hγ₁ r⟩, ?_⟩
        exact Quotient.sound ((normalProj_eq_iff_affineEquiv proj f hγ₀ hγ₁ _ r).mp (by simp))
  let e : normalSet proj ≃ Quotient (affineEquivSetoid proj f γ) := Equiv.ofBijective qN hbij
  refine ⟨e, (continuous_quotient_mk').comp continuous_subtype_val, ?_⟩
  refine continuous_iff_isClosed.mpr fun K hK ↦ ?_
  have himg : e.invFun ⁻¹' K = qN '' K := by
    ext q
    simp only [mem_preimage, mem_image]
    change e.symm q ∈ K ↔ ∃ r ∈ K, qN r = q
    constructor
    · intro h
      exact ⟨e.symm q, h, e.apply_symm_apply q⟩
    · rintro ⟨r, hrK, rfl⟩
      change e.symm (e r) ∈ K
      rwa [Equiv.symm_apply_apply]
  rw [himg]
  exact isClosedMap_normalSet_quotient proj f hγ₀ hγ₁ K hK

/-- Counterexample showing that the full quotient map `q : (U → ℝ) → Quotient` is not a closed
map on general closed subsets `C ⊆ (U → ℝ)`, even for a 1-state 2-action MDP with `γ = 0`. -/
theorem not_isClosedMap_affineQuotient :
    let proj : Fin 2 → Fin 1 := fun _ ↦ 0
    let f : Fin 2 → PMF (Fin 1) := fun _ ↦ PMF.pure 0
    ¬ IsClosedMap (Quotient.mk (affineEquivSetoid proj f 0)) := by
  intro proj f hclosed
  let C : Set (Fin 2 → ℝ) := {r | 0 ≤ r 0 ∧ (r 1 - r 0) * r 0 = 1}
  have hC : IsClosed C :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_eq (((continuous_apply 1).sub (continuous_apply 0)).mul (continuous_apply 0))
        continuous_const)
  have hqC : IsClosed (Quotient.mk (affineEquivSetoid proj f 0) '' C) := hclosed C hC
  have hpre : Quotient.mk (affineEquivSetoid proj f 0) ⁻¹'
      (Quotient.mk (affineEquivSetoid proj f 0) '' C) =
      {r : Fin 2 → ℝ | 0 < r 1 - r 0} := by
    ext r
    simp only [mem_preimage, mem_image, Quotient.eq, C]
    constructor
    · rintro ⟨r', ⟨hr'0, hr'eq⟩, haff⟩
      obtain ⟨δ, rfl⟩ := haff
      have hdiff : rewardTransform proj f 0 δ r' 1 - rewardTransform proj f 0 δ r' 0 =
          r' 1 - r' 0 := by
        simp [rewardTransform_apply, proj]
      change 0 < rewardTransform proj f 0 δ r' 1 - rewardTransform proj f 0 δ r' 0
      rw [hdiff]
      by_contra hle
      have hle' : r' 1 - r' 0 ≤ 0 := not_lt.mp hle
      have hprod : (r' 1 - r' 0) * r' 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' hr'0
      linarith
    · intro hpos
      have hpos' : 0 < r 1 - r 0 := hpos
      let c := r 1 - r 0
      let r' : Fin 2 → ℝ := ![1 / c, c + 1 / c]
      refine ⟨r', ⟨div_nonneg zero_le_one hpos'.le, ?_⟩, ⟨fun _ ↦ 1 / c - r 0, ?_⟩⟩
      · simp only [r', Matrix.cons_val_one, Matrix.cons_val_zero, add_sub_cancel_right]
        exact mul_one_div_cancel hpos'.ne'
      · ext i
        fin_cases i
        · simp [rewardTransform_apply, r', proj]
        · simp [rewardTransform_apply, r', proj, c]; ring
  have hopen_pre : IsClosed {r : Fin 2 → ℝ | 0 < r 1 - r 0} := by
    rw [← hpre]
    exact hqC.preimage continuous_quotient_mk'
  have h0 : (0 : Fin 2 → ℝ) ∈ closure {r : Fin 2 → ℝ | 0 < r 1 - r 0} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let rε : Fin 2 → ℝ := ![0, ε / 2]
    refine ⟨rε, ?_, ?_⟩
    · change 0 < rε 1 - rε 0
      simp only [rε, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero]
      linarith
    · rw [dist_eq_norm, zero_sub, norm_neg]
      have hle : ‖rε‖ ≤ ε / 2 := (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun i ↦ by
        fin_cases i
        · simp [rε, (half_pos hε).le]
        · simp [rε, Real.norm_eq_abs, abs_of_pos hε]
      linarith
  rw [hopen_pre.closure_eq] at h0
  change 0 < (0 : Fin 2 → ℝ) 1 - (0 : Fin 2 → ℝ) 0 at h0
  simp at h0

/-- Additive group `(X → ℝ)` packaged as a multiplicative topological group `RewardShiftGroup X`
for constructing the `TauCeti.PrincipalBundle` structure on reward space. -/
@[ext]
structure RewardShiftGroup (X : Type*) where
  /-- Underlying state-space shift function `δ : X → ℝ`. -/
  val : X → ℝ

instance (X : Type*) : Group (RewardShiftGroup X) where
  mul a b := ⟨a.val + b.val⟩
  one := ⟨0⟩
  inv a := ⟨-a.val⟩
  mul_assoc a b c := RewardShiftGroup.ext (add_assoc a.val b.val c.val)
  one_mul a := RewardShiftGroup.ext (zero_add a.val)
  mul_one a := RewardShiftGroup.ext (add_zero a.val)
  inv_mul_cancel a := RewardShiftGroup.ext (neg_add_cancel a.val)

@[simp]
lemma RewardShiftGroup.one_val (X : Type*) : (1 : RewardShiftGroup X).val = 0 := rfl

@[simp]
lemma RewardShiftGroup.mul_val {X : Type*} (a b : RewardShiftGroup X) :
    (a * b).val = a.val + b.val := rfl

@[simp]
lemma RewardShiftGroup.inv_val {X : Type*} (a : RewardShiftGroup X) :
    a⁻¹.val = -a.val := rfl

instance (X : Type*) : TopologicalSpace (RewardShiftGroup X) :=
  TopologicalSpace.induced RewardShiftGroup.val inferInstance

lemma continuous_rewardShiftGroup_val (X : Type*) : Continuous (@RewardShiftGroup.val X) :=
  continuous_induced_dom

instance (X : Type*) : IsTopologicalGroup (RewardShiftGroup X) where
  continuous_mul :=
    continuous_induced_rng.mpr (by
      change Continuous fun p : RewardShiftGroup X × RewardShiftGroup X ↦ p.1.val + p.2.val
      exact (continuous_rewardShiftGroup_val X).comp continuous_fst |>.add
        ((continuous_rewardShiftGroup_val X).comp continuous_snd))
  continuous_inv :=
    continuous_induced_rng.mpr (by
      change Continuous fun a : RewardShiftGroup X ↦ -a.val
      exact (continuous_rewardShiftGroup_val X).neg)

/-- Fiber of rewards in the same `ℓ`-orbit over a normal reward `r_n ∈ 𝒩`. -/
@[expose]
def NormalFiber (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r_n : normalSet proj) : Type _ :=
  {r : U → ℝ // normalProj proj f hγ₀ hγ₁ r = r_n.1}

instance (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r_n : normalSet proj) :
    TopologicalSpace (NormalFiber proj f hγ₀ hγ₁ r_n) :=
  inferInstanceAs (TopologicalSpace {r : U → ℝ // normalProj proj f hγ₀ hγ₁ r = r_n.1})

instance (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r_n : normalSet proj) :
    MulAction (RewardShiftGroup X)ᵐᵒᵖ (NormalFiber proj f hγ₀ hγ₁ r_n) where
  smul g r := ⟨rewardTransform proj f γ (-g.unop.val) r.1, by simp [r.2]⟩
  one_smul r := by
    apply Subtype.ext
    change rewardTransform proj f γ (-0) r.1 = r.1
    simp
  mul_smul g₁ g₂ r := by
    apply Subtype.ext
    change rewardTransform proj f γ (-(g₂.unop.val + g₁.unop.val)) r.1 =
      rewardTransform proj f γ (-g₁.unop.val) (rewardTransform proj f γ (-g₂.unop.val) r.1)
    rw [neg_add, add_comm (-g₂.unop.val), rewardTransform_add]

@[simp]
lemma normalFiber_smul_val (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r_n : normalSet proj) (g : RewardShiftGroup X)
    (r : NormalFiber proj f hγ₀ hγ₁ r_n) :
    (op g • r).1 = rewardTransform proj f γ (-g.val) r.1 := rfl

instance (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    TopologicalSpace (Bundle.TotalSpace (RewardShiftGroup X) (NormalFiber proj f hγ₀ hγ₁)) :=
  TopologicalSpace.induced (fun p ↦ p.snd.1) inferInstance

/-- Global equivariant trivialization of `NormalFiber` over `normalSet proj`. -/
@[expose]
def normalTrivialization (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Bundle.Trivialization (RewardShiftGroup X)
      (@Bundle.TotalSpace.proj (normalSet proj) (RewardShiftGroup X)
        (NormalFiber proj f hγ₀ hγ₁)) where
  toFun p := (p.proj, ⟨optValue proj f hγ₀ hγ₁ p.snd.1⟩)
  invFun q := ⟨q.1, ⟨rewardTransform proj f γ (-q.2.val) q.1.1, by
    rw [normalProj_rewardTransform, normalProj_of_mem_normalSet proj f hγ₀ hγ₁ q.1.2]⟩⟩
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' p _ := by
    rcases p with ⟨r_n, r⟩
    have hval : rewardTransform proj f γ (-optValue proj f hγ₀ hγ₁ r.1) r_n.1 = r.1 := by
      have h1 : rewardTransform proj f γ (-optValue proj f hγ₀ hγ₁ r.1) r_n.1 =
          rewardTransform proj f γ (-optValue proj f hγ₀ hγ₁ r.1)
            (normalProj proj f hγ₀ hγ₁ r.1) :=
        congrArg (rewardTransform proj f γ (-optValue proj f hγ₀ hγ₁ r.1)) r.2.symm
      rw [h1, normalProj_def]
      exact rewardTransform_neg_cancel proj f γ (optValue proj f hγ₀ hγ₁ r.1) r.1
    exact Bundle.TotalSpace.ext rfl (Subtype.heq_iff_coe_eq (fun _ ↦ Iff.rfl) |>.mpr hval)
  right_inv' q _ := by
    refine Prod.ext rfl (RewardShiftGroup.ext ?_)
    have h0 : optValue proj f hγ₀ hγ₁ q.1.1 = 0 :=
      (mem_normalSet_iff_isNormalMDP proj f hγ₀ hγ₁ q.1.1).mp q.1.2
    simp [optValue_rewardTransform, h0]
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.prodMk ?_ ?_)
    · have hproj :
          (@Bundle.TotalSpace.proj (normalSet proj) (RewardShiftGroup X)
            (NormalFiber proj f hγ₀ hγ₁)) =
          fun p ↦ ⟨normalProj proj f hγ₀ hγ₁ p.snd.1,
            normalProj_mem_normalSet proj f hγ₀ hγ₁ _⟩ := by
        ext p u
        exact congr_fun p.snd.2.symm u
      change Continuous (@Bundle.TotalSpace.proj (normalSet proj) (RewardShiftGroup X)
        (NormalFiber proj f hγ₀ hγ₁))
      rw [hproj]
      exact ((continuous_normalProj proj f hγ₀ hγ₁).comp continuous_induced_dom).subtype_mk _
    · exact continuous_induced_rng.mpr (by
        change Continuous fun p : Bundle.TotalSpace (RewardShiftGroup X)
            (NormalFiber proj f hγ₀ hγ₁) ↦ optValue proj f hγ₀ hγ₁ p.snd.1
        exact (continuous_optValue proj f hγ₀ hγ₁).comp continuous_induced_dom)
  continuousOn_invFun := by
    refine Continuous.continuousOn (continuous_induced_rng.mpr ?_)
    change Continuous fun q : normalSet proj × RewardShiftGroup X ↦
      rewardTransform proj f γ (-q.2.val) q.1.1
    have hinv : (fun q : normalSet proj × RewardShiftGroup X ↦
        rewardTransform proj f γ (-q.2.val) q.1.1) =
        fun q ↦ q.1.1 + rewardShiftOp proj f γ (-q.2.val) := rfl
    rw [hinv]
    exact continuous_fst.subtype_val.add ((continuous_rewardShiftOp proj f γ).comp
      ((continuous_rewardShiftGroup_val X).comp continuous_snd).neg)
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := univ_prod_univ.symm
  proj_toFun _ _ := rfl

@[simp]
lemma normalTrivialization_apply (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (p : Bundle.TotalSpace (RewardShiftGroup X) (NormalFiber proj f hγ₀ hγ₁)) :
    normalTrivialization proj f hγ₀ hγ₁ p = (p.proj, ⟨optValue proj f hγ₀ hγ₁ p.snd.1⟩) := rfl

instance instFiberBundleNormalFiber (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    FiberBundle (RewardShiftGroup X) (NormalFiber proj f hγ₀ hγ₁) where
  totalSpaceMk_isInducing' r_n := by
    let g : Bundle.TotalSpace (RewardShiftGroup X) (NormalFiber proj f hγ₀ hγ₁) → (U → ℝ) :=
      fun p ↦ p.snd.1
    have hg : Topology.IsInducing g := Topology.IsInducing.induced g
    have hsub : Topology.IsInducing (g ∘ Bundle.TotalSpace.mk r_n) :=
      Topology.IsInducing.subtypeVal (t := {r : U → ℝ | normalProj proj f hγ₀ hγ₁ r = r_n.1})
    exact (hg.of_comp_iff (f := Bundle.TotalSpace.mk r_n)).mp hsub
  trivializationAtlas' := {normalTrivialization proj f hγ₀ hγ₁}
  trivializationAt' _ := normalTrivialization proj f hγ₀ hγ₁
  mem_baseSet_trivializationAt' _ := mem_univ _
  trivialization_mem_atlas' _ := mem_singleton _

/-- Theorem `th:normal_set_characterization` part (b): the reward space fibered over `normalSet`
with fibers `NormalFiber` is a genuine `TauCeti.PrincipalBundle` under the `RewardShiftGroup X`
action. -/
instance normalPrincipalBundle (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)]
    (f : U → PMF X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    TauCeti.PrincipalBundle (RewardShiftGroup X) (NormalFiber proj f hγ₀ hγ₁) where
  isEquivariant_trivialization' e he := by
    have heq : e = normalTrivialization proj f hγ₀ hγ₁ := by
      have h := he.out
      change e ∈ ({normalTrivialization proj f hγ₀ hγ₁} : Set _) at h
      exact mem_singleton_iff.mp h
    subst heq
    refine ⟨fun r_n _ r g ↦ ?_⟩
    ext x
    simp [normalTrivialization_apply, optValue_rewardTransform]

/-- Canonical homeomorphism between the total space of `NormalFiber` and `(U → ℝ)`, identifying
`Bundle.TotalSpace.proj` with `normalProj`. -/
def normalTotalSpaceHomeomorph (proj : U → X) [∀ x, Nonempty (ActionFiber proj x)] (f : U → PMF X)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Bundle.TotalSpace (RewardShiftGroup X) (NormalFiber proj f hγ₀ hγ₁) ≃ₜ (U → ℝ) where
  toFun p := p.snd.1
  invFun r := ⟨⟨normalProj proj f hγ₀ hγ₁ r, normalProj_mem_normalSet proj f hγ₀ hγ₁ r⟩,
    ⟨r, rfl⟩⟩
  left_inv p := by
    rcases p with ⟨r_n, r⟩
    exact Bundle.TotalSpace.ext (Subtype.ext r.2)
      ((Subtype.heq_iff_coe_eq (fun y ↦ by simp [r.2])).mpr rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

end PrincipalBundleStructure

end Papers.arxiv_2604_20433

end
