module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghwan Lee, "Spectral Analysis of
   Heavy-Ball Q-value Iteration", arXiv:2607.22627, https://arxiv.org/abs/2607.22627. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22627.StandardQVI
public import PaperLib.Dynamics.FixedPoint.MonotoneMap.QuadraticJury
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import PaperLib.LinearAlgebra.Matrix.JointSpectralLyapunov
import PaperLib.LinearAlgebra.Matrix.JointSpectralContinuity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Heavy-Ball Q-Value Iteration: Exact SLS, Companion Spectral Radius, and Global Improvement

Formalizes Sections 5–6, Appendix A.6–A.9, and Appendix B.11–B.20 of `arXiv:2607.22627` for
heavy-ball Q-value iteration (`hbQVIUpdate`) on finite discounted MDPs under standard Lean axioms
(`lem:hb-fixed-point-unchanged` through `thm:hb-global-jsr-improvement`, and
`prop:hb-jsr-upper-bound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2607_22627

open Filter PaperLib
open scoped BigOperators Matrix NNReal Topology Matrix.Norms.Operator Kronecker

/-! ### 1. Heavy-Ball QVI Update, Augmented Map, Fixed Point, and Exact SLS -/

section HeavyBallQVIUpdate

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Heavy-ball QVI update
`Q_{k+1} = (1 - α + η) Q_k - η Q_{k-1} + α F(Q_k)` (`eq:simple-heavy-ball`). -/
def hbQVIUpdate (P : S → A → PMF S) (r : S → A → S → ℝ) (γ α η : ℝ)
    (Q Qprev : S × A → ℝ) : S × A → ℝ :=
  (1 - α + η) • Q - η • Qprev + α • bellmanOptOp P r γ Q
/-- Definitional unfolding of `hbQVIUpdate`. -/
lemma hbQVIUpdate_def (P : S → A → PMF S) (r : S → A → S → ℝ) (γ α η : ℝ)
    (Q Qprev : S × A → ℝ) :
    hbQVIUpdate P r γ α η Q Qprev = (1 - α + η) • Q - η • Qprev + α • bellmanOptOp P r γ Q :=
  (rfl)
/-- Pointwise evaluation formula for `hbQVIUpdate`. -/
@[simp] lemma hbQVIUpdate_apply (P : S → A → PMF S) (r : S → A → S → ℝ) (γ α η : ℝ)
    (Q Qprev : S × A → ℝ) (sa : S × A) :
    hbQVIUpdate P r γ α η Q Qprev sa =
      (1 - α + η) * Q sa - η * Qprev sa + α * bellmanOptOp P r γ Q sa := (rfl)

/-- Residual form `Q_{k+1} = Q_k + α (F(Q_k) - Q_k) + η (Q_k - Q_{k-1})`
(`eq:simple-heavy-ball`). -/
theorem hbQVIUpdate_eq_bellman_residual (P : S → A → PMF S) (r : S → A → S → ℝ) (γ α η : ℝ)
    (Q Qprev : S × A → ℝ) :
    hbQVIUpdate P r γ α η Q Qprev =
      Q + α • (bellmanOptOp P r γ Q - Q) + η • (Q - Qprev) := by
  ext sa; simp [hbQVIUpdate_apply]; ring

/-- Zero-momentum reduction `hbQVIUpdate P r γ α 0 Q Qprev = stdQVIUpdate P r γ α Q`. -/
@[simp] theorem hbQVIUpdate_zero_momentum (P : S → A → PMF S) (r : S → A → S → ℝ) (γ α : ℝ)
    (Q Qprev : S × A → ℝ) : hbQVIUpdate P r γ α 0 Q Qprev = stdQVIUpdate P r γ α Q := by
  ext sa; simp [hbQVIUpdate_apply, stdQVIUpdate_apply]

/-- Relation `hbQVIUpdate P r γ α η Q Qprev = stdQVIUpdate P r γ α Q + η • (Q - Qprev)`. -/
theorem hbQVIUpdate_eq_stdQVIUpdate_add (P : S → A → PMF S) (r : S → A → S → ℝ) (γ α η : ℝ)
    (Q Qprev : S × A → ℝ) :
    hbQVIUpdate P r γ α η Q Qprev = stdQVIUpdate P r γ α Q + η • (Q - Qprev) := by
  ext sa; simp [hbQVIUpdate_apply, stdQVIUpdate_apply]; ring

/-- `(optQValue, optQValue)` is invariant under `hbQVIUpdate`. -/
@[simp] theorem hbQVIUpdate_optQValue (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (α η : ℝ) :
    hbQVIUpdate P r γ α η (optQValue P r hγ₀ hγ₁) (optQValue P r hγ₀ hγ₁) =
      optQValue P r hγ₀ hγ₁ := by
  rw [hbQVIUpdate_eq_stdQVIUpdate_add, stdQVIUpdate_optQValue, sub_self, smul_zero, add_zero]

/-- Augmented first-order heavy-ball map `g(x, y) = ((1 - α + η) x - η y + α F(x), x)`. -/
def hbAugMap (P : S → A → PMF S) (r : S → A → S → ℝ) (γ α η : ℝ)
    (xy : (S × A → ℝ) × (S × A → ℝ)) : (S × A → ℝ) × (S × A → ℝ) :=
  (hbQVIUpdate P r γ α η xy.1 xy.2, xy.1)
/-- Definitional unfolding of `hbAugMap`. -/
lemma hbAugMap_def (P : S → A → PMF S) (r : S → A → S → ℝ) (γ α η : ℝ)
    (xy : (S × A → ℝ) × (S × A → ℝ)) :
    hbAugMap P r γ α η xy = (hbQVIUpdate P r γ α η xy.1 xy.2, xy.1) := (rfl)
/-- Evaluation formula for `hbAugMap`. -/
@[simp] lemma hbAugMap_apply (P : S → A → PMF S) (r : S → A → S → ℝ) (γ α η : ℝ)
    (x y : S × A → ℝ) : hbAugMap P r γ α η (x, y) = (hbQVIUpdate P r γ α η x y, x) := (rfl)

/-- Fixed points of the augmented heavy-ball map `hbAugMap` are precisely `(Q★, Q★)`
(`lem:hb-fixed-point-unchanged`). -/
theorem hbAugMap_isFixedPt_iff (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {α : ℝ} (hα : α ≠ 0) (η : ℝ)
    (xy : (S × A → ℝ) × (S × A → ℝ)) :
    hbAugMap P r γ α η xy = xy ↔ xy = (optQValue P r hγ₀ hγ₁, optQValue P r hγ₀ hγ₁) := by
  rcases xy with ⟨x, y⟩
  refine ⟨fun hfix ↦ ?_, fun heq ↦ by rw [heq, hbAugMap_apply, hbQVIUpdate_optQValue]⟩
  have h1 : hbQVIUpdate P r γ α η x y = x := congrArg Prod.fst hfix
  obtain rfl : x = y := congrArg Prod.snd hfix
  rw [hbQVIUpdate_eq_bellman_residual, sub_self, smul_zero, add_zero, add_eq_left,
    smul_eq_zero] at h1
  rcases h1 with rfl | hbell
  · exact (hα rfl).elim
  · rw [eq_optQValue_of_fixedPt P r hγ₀ hγ₁ (sub_eq_zero.mp hbell)]

end HeavyBallQVIUpdate

section HeavyBallQVISLS

variable {S A : Type*} [Fintype S] [DecidableEq S] [DecidableEq A]

/-- Heavy-ball QVI error mode matrix
`A_μ^{HB} = [[(1 - α + η) I + α γ P Π^μ, -η I], [I, 0]]` (`lem:hb-exact-sls`). -/
def hbQVIStep (P : S → A → PMF S) (γ α η : ℝ) (μ : S → PMF A) :
    Matrix ((S × A) ⊕ (S × A)) ((S × A) ⊕ (S × A)) ℝ :=
  Matrix.fromBlocks (stdQVIStep P γ α μ + η • 1) (-η • 1) 1 0
/-- Definitional unfolding of `hbQVIStep`. -/
lemma hbQVIStep_def (P : S → A → PMF S) (γ α η : ℝ) (μ : S → PMF A) :
    hbQVIStep P γ α η μ = Matrix.fromBlocks (stdQVIStep P γ α μ + η • 1) (-η • 1) 1 0 := (rfl)
/-- Upper-left block of `hbQVIStep`. -/
@[simp] lemma hbQVIStep_toBlocks₁₁ (P : S → A → PMF S) (γ α η : ℝ) (μ : S → PMF A) :
    (hbQVIStep P γ α η μ).toBlocks₁₁ = stdQVIStep P γ α μ + η • 1 := by simp [hbQVIStep_def]
/-- Upper-right block of `hbQVIStep`. -/
@[simp] lemma hbQVIStep_toBlocks₁₂ (P : S → A → PMF S) (γ α η : ℝ) (μ : S → PMF A) :
    (hbQVIStep P γ α η μ).toBlocks₁₂ = -η • 1 := by simp [hbQVIStep_def]
/-- Lower-left block of `hbQVIStep`. -/
@[simp] lemma hbQVIStep_toBlocks₂₁ (P : S → A → PMF S) (γ α η : ℝ) (μ : S → PMF A) :
    (hbQVIStep P γ α η μ).toBlocks₂₁ = 1 := by simp [hbQVIStep_def]
/-- Lower-right block of `hbQVIStep`. -/
@[simp] lemma hbQVIStep_toBlocks₂₂ (P : S → A → PMF S) (γ α η : ℝ) (μ : S → PMF A) :
    (hbQVIStep P γ α η μ).toBlocks₂₂ = 0 := by simp [hbQVIStep_def]

/-- Deterministic-policy heavy-ball QVI mode `A_π^{HB}`. -/
def hbQVIDetStep (P : S → A → PMF S) (γ α η : ℝ) (π : S → A) :
    Matrix ((S × A) ⊕ (S × A)) ((S × A) ⊕ (S × A)) ℝ :=
  hbQVIStep P γ α η (fun s ↦ PMF.pure (π s))
/-- Definitional unfolding of `hbQVIDetStep`. -/
lemma hbQVIDetStep_def (P : S → A → PMF S) (γ α η : ℝ) (π : S → A) :
    hbQVIDetStep P γ α η π = hbQVIStep P γ α η (fun s ↦ PMF.pure (π s)) := (rfl)
/-- Block form of `hbQVIDetStep` in terms of `stdQVIDetStep`. -/
theorem hbQVIDetStep_eq (P : S → A → PMF S) (γ α η : ℝ) (π : S → A) :
    hbQVIDetStep P γ α η π =
      Matrix.fromBlocks (stdQVIDetStep P γ α π + η • 1) (-η • 1) 1 0 := by
  rw [hbQVIDetStep_def, hbQVIStep_def, stdQVIDetStep_def]

/-- Deterministic heavy-ball QVI switching family
`𝒜^{HB} = {A_π^{HB} : π ∈ Θ}` (`eq:hb-mode-set`). -/
def hbQVIFamily (P : S → A → PMF S) (γ α η : ℝ) :
    Set (Matrix ((S × A) ⊕ (S × A)) ((S × A) ⊕ (S × A)) ℝ) :=
  Set.range (hbQVIDetStep P γ α η)
/-- Definitional unfolding of `hbQVIFamily`. -/
lemma hbQVIFamily_def (P : S → A → PMF S) (γ α η : ℝ) :
    hbQVIFamily P γ α η = Set.range (hbQVIDetStep P γ α η) := (rfl)
/-- Membership characterization for `hbQVIFamily`. -/
@[simp] lemma mem_hbQVIFamily_iff (P : S → A → PMF S) (γ α η : ℝ)
    (M : Matrix ((S × A) ⊕ (S × A)) ((S × A) ⊕ (S × A)) ℝ) :
    M ∈ hbQVIFamily P γ α η ↔ ∃ π : S → A, hbQVIDetStep P γ α η π = M := Iff.rfl
/-- `hbQVIFamily` is finite when `S` and `A` are finite. -/
theorem hbQVIFamily_finite [Finite A] (P : S → A → PMF S) (γ α η : ℝ) :
    (hbQVIFamily P γ α η).Finite := Set.finite_range _
/-- `hbQVIFamily` is bounded in operator norm. -/
theorem isBounded_hbQVIFamily [Fintype A] (P : S → A → PMF S) (γ α η : ℝ) :
    Bornology.IsBounded (hbQVIFamily P γ α η) := (hbQVIFamily_finite P γ α η).isBounded
/-- `hbQVIFamily` is compact. -/
theorem isCompact_hbQVIFamily [Finite A] (P : S → A → PMF S) (γ α η : ℝ) :
    IsCompact (hbQVIFamily P γ α η) := (hbQVIFamily_finite P γ α η).isCompact
/-- `hbQVIFamily` is nonempty when `A` is nonempty. -/
theorem hbQVIFamily_nonempty [Nonempty A] (P : S → A → PMF S) (γ α η : ℝ) :
    (hbQVIFamily P γ α η).Nonempty :=
  ⟨hbQVIDetStep P γ α η (fun _ ↦ Classical.arbitrary A), _, rfl⟩

private def lagBlockAffine (ι : Type*) [DecidableEq ι] (η : ℝ) :
    Matrix ι ι ℝ →ᵃ[ℝ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ where
  toFun M := Matrix.fromBlocks (M + η • 1) (-η • 1) 1 0
  linear :=
    { toFun := fun M ↦ Matrix.fromBlocks M 0 0 0
      map_add' := fun _ _ ↦ by simp [Matrix.fromBlocks_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.fromBlocks_smul] }
  map_vadd' _ _ := by
    simp [vadd_eq_add, Matrix.fromBlocks_add, add_assoc, add_comm, add_left_comm]

/-- Every stochastic heavy-ball mode `A_μ^{HB}` lies in `co(𝒜^{HB})` (`lem:hb-exact-sls`). -/
theorem hbQVIStep_mem_convexHull [Finite A] (P : S → A → PMF S) (γ α η : ℝ) (μ : S → PMF A) :
    hbQVIStep P γ α η μ ∈ convexHull ℝ (hbQVIFamily P γ α η) :=
  convexHull_min
    (by
      rintro _ hM; obtain ⟨π, rfl⟩ := (mem_stdQVIFamily_iff _ _ _ _).mp hM
      exact subset_convexHull ℝ _ ⟨π, hbQVIDetStep_eq P γ α η π⟩)
    ((convex_convexHull ℝ (hbQVIFamily P γ α η)).affine_preimage (lagBlockAffine (S × A) η))
    (stdQVIStep_mem_convexHull P γ α μ)

/-- Exact SLS error representation for heavy-ball QVI (`lem:hb-exact-sls`). -/
theorem hbQVI_error_eq [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (α η : ℝ) (Q Qprev : S × A → ℝ) :
    let Qstar := optQValue P r hγ₀ hγ₁
    let μ := bellmanDiffSelector Q Qstar
    Sum.elim (hbQVIUpdate P r γ α η Q Qprev - Qstar) (Q - Qstar) =
      hbQVIStep P γ α η μ *ᵥ Sum.elim (Q - Qstar) (Qprev - Qstar) := by
  intro Qstar μ
  rw [hbQVIStep_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, ← stdQVI_error_eq P r hγ₀ hγ₁ α Q]
  ext (sa | sa) <;> [(simp [hbQVIUpdate_eq_stdQVIUpdate_add, sub_eq_add_neg]; ring); simp]

/-- Trajectory backward-product error representation for heavy-ball QVI iterates. -/
theorem hbQVI_error_trajectory_eq [Fintype A] [Nonempty A] (P : S → A → PMF S)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (α η : ℝ)
    {Q : ℕ → S × A → ℝ} (hQ : ∀ k, Q (k + 2) = hbQVIUpdate P r γ α η (Q (k + 1)) (Q k))
    (k : ℕ) :
    let Qstar := optQValue P r hγ₀ hγ₁
    let Aseq := fun t ↦ hbQVIStep P γ α η (bellmanDiffSelector (Q (t + 1)) Qstar)
    Sum.elim (Q (k + 1) - Qstar) (Q k - Qstar) =
      PaperLib.Matrix.backwardProd Aseq k 0 *ᵥ Sum.elim (Q 1 - Qstar) (Q 0 - Qstar) :=
  PaperLib.Matrix.eq_backwardProd_mulVec_of_succ (t₀ := 0)
    (x := fun t ↦ Sum.elim (Q (t + 1) - optQValue P r hγ₀ hγ₁) (Q t - optQValue P r hγ₀ hγ₁))
    (fun t _ ↦ by
      rw [show t + 1 + 1 = t + 2 by ring, hQ t]
      exact hbQVI_error_eq P r hγ₀ hγ₁ α η (Q (t + 1)) (Q t))
    (Nat.zero_le k)

end HeavyBallQVISLS

/-! ### 2. Common Eigenvector Companion Matrices and Jury Criterion -/

section CommonEigenvectorCompanion

/-- Lower-bound companion matrix `C_η^- = [[1 - α(1 - γ) + η, -η], [1, 0]]`
(`eq:common-eigenvector-companion`). -/
def companionMinus (γ α η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - α * (1 - γ) + η, -η; 1, 0]
/-- Definitional unfolding of `companionMinus`. -/
lemma companionMinus_def (γ α η : ℝ) :
    companionMinus γ α η = !![1 - α * (1 - γ) + η, -η; 1, 0] := (rfl)
/-- Top-left entry of `companionMinus`. -/
@[simp] lemma companionMinus_zero_zero (γ α η : ℝ) :
    companionMinus γ α η 0 0 = 1 - α * (1 - γ) + η := by rw [companionMinus_def]; rfl
/-- Top-right entry of `companionMinus`. -/
@[simp] lemma companionMinus_zero_one (γ α η : ℝ) :
    companionMinus γ α η 0 1 = -η := by rw [companionMinus_def]; rfl
/-- Bottom-left entry of `companionMinus`. -/
@[simp] lemma companionMinus_one_zero (γ α η : ℝ) :
    companionMinus γ α η 1 0 = 1 := by rw [companionMinus_def]; rfl
/-- Bottom-right entry of `companionMinus`. -/
@[simp] lemma companionMinus_one_one (γ α η : ℝ) :
    companionMinus γ α η 1 1 = 0 := by rw [companionMinus_def]; rfl

/-- Upper-bound companion matrix `C_η^+ = [[1 - α(1 - γ) + η, η], [1, 0]]`
(`prop:hb-jsr-upper-bound`). -/
def companionPlus (γ α η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - α * (1 - γ) + η, η; 1, 0]
/-- Definitional unfolding of `companionPlus`. -/
lemma companionPlus_def (γ α η : ℝ) :
    companionPlus γ α η = !![1 - α * (1 - γ) + η, η; 1, 0] := (rfl)
/-- Top-left entry of `companionPlus`. -/
@[simp] lemma companionPlus_zero_zero (γ α η : ℝ) :
    companionPlus γ α η 0 0 = 1 - α * (1 - γ) + η := by rw [companionPlus_def]; rfl
/-- Top-right entry of `companionPlus`. -/
@[simp] lemma companionPlus_zero_one (γ α η : ℝ) :
    companionPlus γ α η 0 1 = η := by rw [companionPlus_def]; rfl
/-- Bottom-left entry of `companionPlus`. -/
@[simp] lemma companionPlus_one_zero (γ α η : ℝ) :
    companionPlus γ α η 1 0 = 1 := by rw [companionPlus_def]; rfl
/-- Bottom-right entry of `companionPlus`. -/
@[simp] lemma companionPlus_one_one (γ α η : ℝ) :
    companionPlus γ α η 1 1 = 0 := by rw [companionPlus_def]; rfl

/-- Augmented common-eigenvector invariant subspace
`𝒮_1^{HB} = {[x 1; y 1] : x, y ∈ ℝ}` (`eq:hb-common-eigenvector-subspace`). -/
def commonEigSubspace (S A : Type*) : Submodule ℝ (((S × A) ⊕ (S × A)) → ℝ) where
  carrier := {v | ∃ x y : ℝ, v = Sum.elim (x • onesVec (S × A)) (y • onesVec (S × A))}
  add_mem' := by
    rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
    exact ⟨x₁ + x₂, y₁ + y₂, by ext (sa | sa) <;> simp⟩
  zero_mem' := ⟨0, 0, by ext (sa | sa) <;> simp⟩
  smul_mem' := by rintro c _ ⟨x, y, rfl⟩; exact ⟨c * x, c * y, by ext (sa | sa) <;> simp⟩
/-- Definitional carrier unfolding of `commonEigSubspace`. -/
lemma commonEigSubspace_def (S A : Type*) :
    (commonEigSubspace S A : Set (((S × A) ⊕ (S × A)) → ℝ)) =
      {v | ∃ x y : ℝ, v = Sum.elim (x • onesVec (S × A)) (y • onesVec (S × A))} := (rfl)
/-- Membership characterization for `commonEigSubspace`. -/
@[simp] theorem mem_commonEigSubspace_iff {S A : Type*} (v : ((S × A) ⊕ (S × A)) → ℝ) :
    v ∈ commonEigSubspace S A ↔
      ∃ x y : ℝ, v = Sum.elim (x • onesVec (S × A)) (y • onesVec (S × A)) := Iff.rfl

/-- Index equivalence `Fin 2 × (S × A) ≃ (S × A) ⊕ (S × A)` for the Kronecker representation of
the heavy-ball companion action on `commonEigSubspace`. -/
def hbIndexEquiv (S A : Type*) : Fin 2 × (S × A) ≃ (S × A) ⊕ (S × A) where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun := Sum.elim (fun sa ↦ (0, sa)) (fun sa ↦ (1, sa))
  left_inv p := by rcases p with ⟨i, sa⟩; fin_cases i <;> rfl
  right_inv s := by rcases s with sa | sa <;> rfl

/-- Action of `hbQVIStep P γ α η μ` on `[x 1; y 1]` (`lem:hb-common-eigenvector-invariance`). -/
theorem hbQVIStep_mulVec_commonEig {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : S → A → PMF S) (γ α η : ℝ) (μ : S → PMF A)
    (x y : ℝ) :
    hbQVIStep P γ α η μ *ᵥ Sum.elim (x • onesVec (S × A)) (y • onesVec (S × A)) =
      Sum.elim (((1 - α * (1 - γ) + η) * x - η * y) • onesVec (S × A))
        (x • onesVec (S × A)) := by
  simp only [hbQVIStep_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, stdQVIStep_mulVec_ones,
    Matrix.one_mulVec, Matrix.zero_mulVec]
  ext (sa | sa) <;> [(simp; ring); simp]

/-- Kronecker-product relation `A_μ^{HB} [x 1; y 1] = (C_η^- ⊗ I_n) [x 1; y 1]`. -/
theorem hbQVIStep_mulVec_commonEig_kronecker {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : S → A → PMF S) (γ α η : ℝ) (μ : S → PMF A)
    (x y : ℝ) :
    hbQVIStep P γ α η μ *ᵥ Sum.elim (x • onesVec (S × A)) (y • onesVec (S × A)) =
      ((companionMinus γ α η ⊗ₖ (1 : Matrix (S × A) (S × A) ℝ)).submatrix
        (hbIndexEquiv S A).symm (hbIndexEquiv S A).symm) *ᵥ
        Sum.elim (x • onesVec (S × A)) (y • onesVec (S × A)) := by
  rw [hbQVIStep_mulVec_commonEig]
  ext (sa | sa) <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hbIndexEquiv,
    sub_eq_add_neg, Matrix.one_apply]

/-- Invariance of `commonEigSubspace` under every `hbQVIStep P γ α η μ`
(`eq:hb-common-eigenvector-invariance`, `lem:hb-common-eigenvector-invariance`). -/
theorem hbQVIStep_mapsTo_commonEigSubspace {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : S → A → PMF S) (γ α η : ℝ) (μ : S → PMF A)
    {v : ((S × A) ⊕ (S × A)) → ℝ} (hv : v ∈ commonEigSubspace S A) :
    hbQVIStep P γ α η μ *ᵥ v ∈ commonEigSubspace S A := by
  obtain ⟨x, y, rfl⟩ := (mem_commonEigSubspace_iff v).mp hv
  rw [hbQVIStep_mulVec_commonEig]
  exact (mem_commonEigSubspace_iff _).mpr ⟨(1 - α * (1 - γ) + η) * x - η * y, x, rfl⟩

/-- Common-eigenvector scalar and companion-matrix recursion for heavy-ball QVI
(`lem:hb-common-eigenvector-recursion`). -/
theorem hbQVI_common_eigenvector_recursion {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (α η : ℝ) {Q Qprev : S × A → ℝ} {a aprev : ℝ}
    (ha : Q - optQValue P r hγ₀ hγ₁ = a • onesVec (S × A))
    (haprev : Qprev - optQValue P r hγ₀ hγ₁ = aprev • onesVec (S × A)) :
    let anext := (1 - α * (1 - γ) + η) * a - η * aprev
    hbQVIUpdate P r γ α η Q Qprev - optQValue P r hγ₀ hγ₁ = anext • onesVec (S × A) ∧
      ![anext, a] = companionMinus γ α η *ᵥ ![a, aprev] := by
  classical
  have herr := congrArg (fun f : ((S × A) ⊕ (S × A)) → ℝ ↦ fun sa ↦ f (Sum.inl sa))
    (hbQVI_error_eq P r hγ₀ hγ₁ α η Q Qprev)
  rw [ha, haprev, hbQVIStep_mulVec_commonEig] at herr
  refine ⟨by simpa only [Sum.elim_inl] using herr, ?_⟩
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- Characteristic polynomial of `companionMinus γ α η` (`eq:hb-common-eigenvector-poly`). -/
theorem companionMinus_charpoly (γ α η : ℝ) :
    (companionMinus γ α η).charpoly =
      Dynamics.monicQuadraticPoly (-(1 - α * (1 - γ) + η)) η := by
  rw [Matrix.charpoly_fin_two, Dynamics.monicQuadraticPoly_def, Matrix.trace_fin_two,
    Matrix.det_fin_two]
  simp [sub_eq_add_neg]; ring

private lemma norm_sum_elim_onesVec {ι : Type*} [Fintype ι] [Nonempty ι] (v : Fin 2 → ℝ) :
    ‖Sum.elim (v 0 • onesVec ι) (v 1 • onesVec ι)‖ = ‖v‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun r ↦ ?_)
  · rintro (i | i) <;> simpa [onesVec_apply] using norm_le_pi_norm v _
  · fin_cases r
    · simpa [onesVec_apply] using
        norm_le_pi_norm (Sum.elim (v 0 • onesVec ι) (v 1 • onesVec ι)) (Sum.inl i₀)
    · simpa [onesVec_apply] using
        norm_le_pi_norm (Sum.elim (v 0 • onesVec ι) (v 1 • onesVec ι)) (Sum.inr i₀)

private lemma linfty_opNorm_le_of_mulVec_norm_le {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) {C : ℝ} (hC : 0 ≤ C) (hM : ∀ v : n → ℝ, ‖M *ᵥ v‖ ≤ C * ‖v‖) :
    ‖M‖ ≤ C := by
  classical
  rw [Matrix.linfty_opNorm_def]
  let cNN : ℝ≥0 := ⟨C, hC⟩
  change ((Finset.univ.sup fun i : m ↦ ∑ j : n, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤ (cNN : ℝ)
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  let v : n → ℝ := fun j ↦ if M i j < 0 then -1 else 1
  have hv : ‖v‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by dsimp [v]; split_ifs <;> norm_num
  have hsum : ∑ j : n, (‖M i j‖₊ : ℝ) = (M *ᵥ v) i := by
    simp only [coe_nnNorm, Real.norm_eq_abs, Matrix.mulVec, dotProduct, v]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rw [abs_of_neg h, mul_neg_one]
    · rw [abs_of_nonneg (not_lt.mp h), mul_one]
  have hle : ∑ j : n, (‖M i j‖₊ : ℝ) ≤ ‖M *ᵥ v‖ :=
    hsum.trans_le ((le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (M *ᵥ v) i))
  exact hle.trans ((hM v).trans ((mul_le_mul_of_nonneg_left hv hC).trans_eq (mul_one C)))

private lemma map_ofReal_pow_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) :
    let _ : NormedAddCommGroup (Matrix ι ι ℂ) := Matrix.linftyOpNormedAddCommGroup
    ‖(A.map Complex.ofReal) ^ k‖ = ‖A ^ k‖ := by
  let _ : NormedAddCommGroup (Matrix ι ι ℂ) := Matrix.linftyOpNormedAddCommGroup
  have hpow : (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
    induction k with
    | zero => ext i j; by_cases h : i = j <;> simp [h]
    | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]
  rw [hpow, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  congr 1; exact Finset.sup_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by simp [Complex.nnNorm_real]

private lemma tendsto_pow_norm_perronRoot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    Tendsto (fun k : ℕ ↦ ‖A ^ k‖ ^ (k : ℝ)⁻¹) atTop (𝓝 (Matrix.perronRoot A)) := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [Matrix.perronRoot_eq_gelfandRadius A]
  exact (tendsto_gelfandRadius (A.map Complex.ofReal)).congr fun k ↦ by rw [map_ofReal_pow_norm]

/-- Spectral radius lower bound `ρ(C_η^-) ≤ ρ(𝒜^{HB})`
(`lem:hb-common-eigenvector-spectral-replacement`). -/
theorem perronRoot_companionMinus_le_jointSpectralRadius {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] (P : S → A → PMF S)
    (γ α η : ℝ) :
    Matrix.perronRoot (companionMinus γ α η) ≤
      Matrix.jointSpectralRadius (hbQVIFamily P γ α η) := by
  let π₀ : S → A := fun _ ↦ Classical.arbitrary A
  let M := hbQVIDetStep P γ α η π₀
  let C := companionMinus γ α η
  let lift : (Fin 2 → ℝ) → ((S × A) ⊕ (S × A)) → ℝ :=
    fun v ↦ Sum.elim (v 0 • onesVec (S × A)) (v 1 • onesVec (S × A))
  have hstep : ∀ v : Fin 2 → ℝ, M *ᵥ lift v = lift (C *ᵥ v) := fun v ↦ by
    have hmul := hbQVIStep_mulVec_commonEig P γ α η (fun s ↦ PMF.pure (π₀ s)) (v 0) (v 1)
    rw [← hbQVIDetStep_def] at hmul
    refine hmul.trans ?_
    congr 1 <;> [change ((1 - α * (1 - γ) + η) * v 0 - η * v 1) • _ = (C *ᵥ v) 0 • _;
      change v 0 • _ = (C *ᵥ v) 1 • _] <;>
    · congr 1; simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  have hpow : ∀ (k : ℕ) (v : Fin 2 → ℝ), (M ^ k) *ᵥ lift v = lift ((C ^ k) *ᵥ v) := by
    intro k; induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v; rw [pow_succ', ← Matrix.mulVec_mulVec, ih v, hstep]
      exact congrArg lift (by rw [Matrix.mulVec_mulVec, ← pow_succ'])
  have hnorm_pow : ∀ k : ℕ, ‖C ^ k‖ ≤ ‖M ^ k‖ := fun k ↦
    linfty_opNorm_le_of_mulVec_norm_le (C ^ k) (norm_nonneg _) fun v ↦
      (norm_sum_elim_onesVec (ι := S × A) _).symm.trans_le (by
        change ‖lift ((C ^ k) *ᵥ v)‖ ≤ _; rw [← hpow k v]
        exact (Matrix.linfty_opNorm_mulVec _ _).trans_eq
          (congrArg (‖M ^ k‖ * ·) (norm_sum_elim_onesVec (ι := S × A) v)))
  exact (le_of_tendsto_of_tendsto (tendsto_pow_norm_perronRoot C) (tendsto_pow_norm_perronRoot M)
    (Eventually.of_forall fun k ↦ Real.rpow_le_rpow (norm_nonneg _) (hnorm_pow k)
      (by positivity))).trans
    (Matrix.perronRoot_le_jointSpectralRadius (isBounded_hbQVIFamily P γ α η) ⟨π₀, rfl⟩)

private lemma perronRoot_eq_max_of_isQuadraticRootPair {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B C : ℝ} {z₁ z₂ : ℂ} (hcp : M.charpoly = Dynamics.monicQuadraticPoly B C)
    (hroots : Dynamics.IsQuadraticRootPair B C z₁ z₂) :
    Matrix.perronRoot M = max ‖z₁‖ ‖z₂‖ := by
  let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
  have hmap : (M.map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂) := by
    change (M.map (algebraMap ℝ ℂ)).charpoly = _
    rw [Matrix.charpoly_map, hcp]; exact Dynamics.isQuadraticRootPair_iff_map_eq.mp hroots
  have hspec : ∀ μ : ℂ, μ ∈ spectrum ℂ (M.map Complex.ofReal) ↔ μ = z₁ ∨ μ = z₂ := fun μ ↦ by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hmap, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hspec_eq :
      spectralRadius ℂ (M.map Complex.ofReal) = ENNReal.ofReal (max ‖z₁‖ ‖z₂‖) := by
    rw [spectralRadius_eq_of_unital, ENNReal.ofReal_max]
    simp_rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) (max_le
      (le_iSup₂ (f := fun (k : ℂ) _ ↦ (‖k‖₊ : ENNReal)) z₁ ((hspec z₁).mpr (Or.inl rfl)))
      (le_iSup₂ (f := fun (k : ℂ) _ ↦ (‖k‖₊ : ENNReal)) z₂ ((hspec z₂).mpr (Or.inr rfl))))
    rcases (hspec μ).mp hμ with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _]
  rw [Matrix.perronRoot_def, hspec_eq, ENNReal.toReal_ofReal (le_max_of_le_left (norm_nonneg z₁))]

/-- Exact characterization of when `C_η^-` accelerates over standard QVI
(`prop:common_eigenvector_acceleration`). -/
theorem perronRoot_companionMinus_lt_iff {γ α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (η : ℝ) :
    Matrix.perronRoot (companionMinus γ α η) < 1 - α * (1 - γ) ↔
      0 < η ∧ η < (1 - α * (1 - γ)) ^ 2 := by
  let ρ₀ : ℝ := 1 - α * (1 - γ)
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hρ₀_nn : 0 ≤ ρ₀ := by dsimp [ρ₀]; nlinarith
  have hρ₀_lt1 : ρ₀ < 1 := by dsimp [ρ₀]; nlinarith
  rcases eq_or_lt_of_le hρ₀_nn with hρ₀_eq | hρ₀_pos
  · change Matrix.perronRoot (companionMinus γ α η) < ρ₀ ↔ 0 < η ∧ η < ρ₀ ^ 2
    rw [← hρ₀_eq]
    refine ⟨fun hlt ↦ absurd hlt (not_lt.mpr (Matrix.perronRoot_nonneg _)), fun ⟨h1, h2⟩ ↦ ?_⟩
    exfalso; norm_num at h2; linarith
  · let B : ℝ := -(1 + η / ρ₀)
    let C : ℝ := η / ρ₀ ^ 2
    obtain ⟨w₁, w₂, hroots⟩ := Dynamics.exists_isQuadraticRootPair B C
    have hroots' : Dynamics.IsQuadraticRootPair (-(ρ₀ + η)) η
        ((ρ₀ : ℂ) * w₁) ((ρ₀ : ℂ) * w₂) := by
      rw [Dynamics.isQuadraticRootPair_def] at hroots ⊢
      refine ⟨?_, ?_⟩
      · rw [← mul_add, hroots.1]; dsimp [B]; push_cast; field_simp [hρ₀_pos.ne']
      · rw [mul_mul_mul_comm, ← sq, hroots.2]; dsimp [C]; push_cast; field_simp [hρ₀_pos.ne']
    have hper : Matrix.perronRoot (companionMinus γ α η) = ρ₀ * max ‖w₁‖ ‖w₂‖ := by
      rw [perronRoot_eq_max_of_isQuadraticRootPair (companionMinus_charpoly γ α η) hroots']
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ₀_pos,
        ← mul_max_of_nonneg _ _ hρ₀_pos.le]
    have hF1 : Dynamics.monicQuadraticEval B C 1 = η * (1 - ρ₀) / ρ₀ ^ 2 := by
      rw [Dynamics.monicQuadraticEval_one]; dsimp [B, C]; field_simp [hρ₀_pos.ne']; ring
    have hFm1 : Dynamics.monicQuadraticEval B C (-1) = 2 + η / ρ₀ + η / ρ₀ ^ 2 := by
      rw [Dynamics.monicQuadraticEval_neg_one]; dsimp [B, C]; ring
    rw [hper, mul_lt_iff_lt_one_right hρ₀_pos, max_lt_iff,
      Dynamics.jury_norm_lt_one_unconditional_iff hroots, hF1, hFm1]
    have h1m : 0 < 1 - ρ₀ := sub_pos.mpr hρ₀_lt1
    have hsq_pos : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀_pos
    constructor
    · rintro ⟨hF1_pos, _, hC_lt⟩
      rw [lt_div_iff₀ hsq_pos, zero_mul] at hF1_pos
      have hη_pos : 0 < η :=
        (mul_pos_iff.mp hF1_pos).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_lt.mpr h1m.le))
      exact ⟨hη_pos, (div_lt_one hsq_pos).mp hC_lt⟩
    · rintro ⟨hη_pos, hη_lt⟩
      refine ⟨div_pos (mul_pos hη_pos h1m) hsq_pos, ?_, (div_lt_one hsq_pos).mpr hη_lt⟩
      linarith [div_pos hη_pos hρ₀_pos, div_pos hη_pos hsq_pos]

/-- Necessary momentum window `0 < η < (1 - α(1 - γ)) ^ 2` for strict JSR improvement over
standard QVI (`prop:common_eigenvector_acceleration`). -/
theorem eta_mem_Ioo_of_jointSpectralRadius_hbQVIFamily_lt {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] (P : S → A → PMF S)
    {γ α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (η : ℝ)
    (h : Matrix.jointSpectralRadius (hbQVIFamily P γ α η) <
      Matrix.jointSpectralRadius (stdQVIFamily P γ α)) :
    0 < η ∧ η < (1 - α * (1 - γ)) ^ 2 := by
  rw [jointSpectralRadius_stdQVIFamily P hα₀ hα₁ hγ₀ hγ₁] at h
  exact (perronRoot_companionMinus_lt_iff hα₀ hα₁ hγ₀ hγ₁ η).mp
    ((perronRoot_companionMinus_le_jointSpectralRadius P γ α η).trans_lt h)

private lemma norm_sum_elim {α β : Type*} [Fintype α] [Fintype β] (u : α → ℝ) (v : β → ℝ) :
    ‖Sum.elim u v‖ = max ‖u‖ ‖v‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg u))).mpr ?_)
    (max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a ↦ ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun b ↦ ?_))
  · rintro (a | b) <;>
      [exact (norm_le_pi_norm u a).trans (le_max_left _ _);
       exact (norm_le_pi_norm v b).trans (le_max_right _ _)]
  · simpa using norm_le_pi_norm (Sum.elim u v) (Sum.inl a)
  · simpa using norm_le_pi_norm (Sum.elim u v) (Sum.inr b)

private lemma companionPlus_nonneg {γ α η : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hη : 0 ≤ η) (i j : Fin 2) : 0 ≤ companionPlus γ α η i j := by
  have hc : 0 ≤ 1 - α * (1 - γ) := by nlinarith
  fin_cases i <;> fin_cases j <;> simp [hη]; linarith

private lemma companionPlus_mulVec_mono {γ α η : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hη : 0 ≤ η) {x y : Fin 2 → ℝ} (hxy : ∀ i, x i ≤ y i) (i : Fin 2) :
    (companionPlus γ α η *ᵥ x) i ≤ (companionPlus γ α η *ᵥ y) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hxy j) (companionPlus_nonneg hα₀ hα₁ hγ₀ hη i j)

private lemma fin_two_norm_le_of_nonneg_le {x y : Fin 2 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hxy : ∀ i, x i ≤ y i) : ‖x‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hx i)]
  exact (hxy i).trans ((le_abs_self (y i)).trans
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i))

/-- Ambient JSR upper bound `ρ(𝒜^{HB}) ≤ ρ(C_η^+)` for `η ≥ 0` (`prop:hb-jsr-upper-bound`). -/
theorem jointSpectralRadius_hbQVIFamily_le_perronRoot_companionPlus {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (P : S → A → PMF S) {γ α η : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ)
    (hη : 0 ≤ η) :
    Matrix.jointSpectralRadius (hbQVIFamily P γ α η) ≤
      Matrix.perronRoot (companionPlus γ α η) := by
  let C := companionPlus γ α η
  let nv : (((S × A) ⊕ (S × A)) → ℝ) → (Fin 2 → ℝ) :=
    fun w ↦ ![‖fun i ↦ w (Sum.inl i)‖, ‖fun i ↦ w (Sum.inr i)‖]
  have hnv_nn : ∀ w i, 0 ≤ nv w i := fun w i ↦ by fin_cases i <;> exact norm_nonneg _
  have hnv_norm : ∀ w, ‖nv w‖ = ‖w‖ := fun w ↦ by
    have hw : w = Sum.elim (fun i ↦ w (Sum.inl i)) (fun i ↦ w (Sum.inr i)) := by
      ext (i | i) <;> rfl
    conv_rhs => rw [hw, norm_sum_elim]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr
      fun i ↦ ?_) (max_le (by simpa [nv] using norm_le_pi_norm (nv w) 0)
        (by simpa [nv] using norm_le_pi_norm (nv w) 1))
    fin_cases i <;> [simp [nv]; simp [nv]]
  have hstep : ∀ (π : S → A) (w : ((S × A) ⊕ (S × A)) → ℝ) (i : Fin 2),
      nv (hbQVIDetStep P γ α η π *ᵥ w) i ≤ (C *ᵥ nv w) i := by
    intro π w i
    let u : S × A → ℝ := fun sa ↦ w (Sum.inl sa)
    let v : S × A → ℝ := fun sa ↦ w (Sum.inr sa)
    have hmul : hbQVIDetStep P γ α η π *ᵥ w =
        Sum.elim ((stdQVIDetStep P γ α π + η • 1) *ᵥ u + (-η • 1) *ᵥ v) u := by
      have hw : w = Sum.elim u v := by ext (sa | sa) <;> rfl
      rw [hw, hbQVIDetStep_eq, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
    fin_cases i
    · change ‖fun sa ↦ (hbQVIDetStep P γ α η π *ᵥ w) (Sum.inl sa)‖ ≤ _
      rw [hmul]
      simp only [Sum.elim_inl, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, C]
      have hstd : ‖stdQVIDetStep P γ α π *ᵥ u‖ ≤ (1 - α * (1 - γ)) * ‖u‖ :=
        (Matrix.linfty_opNorm_mulVec _ _).trans_eq
          (by rw [stdQVIDetStep_def, stdQVIStep_norm P hα₀ hα₁ hγ₀])
      calc ‖stdQVIDetStep P γ α π *ᵥ u + η • u + (-η) • v‖
          ≤ (‖stdQVIDetStep P γ α π *ᵥ u‖ + ‖η • u‖) + ‖(-η) • v‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ((1 - α * (1 - γ)) * ‖u‖ + η * ‖u‖) + η * ‖v‖ := by
            simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hη]; linarith
        _ = companionPlus γ α η 0 0 * nv w 0 + companionPlus γ α η 0 1 * nv w 1 := by
            simp [nv, u, v]; ring
    · change ‖fun sa ↦ (hbQVIDetStep P γ α η π *ᵥ w) (Sum.inr sa)‖ ≤ _
      rw [hmul]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, C, nv, u]
  have hprod_le : ∀ {k : ℕ} (f : Fin k → Matrix ((S × A) ⊕ (S × A)) ((S × A) ⊕ (S × A)) ℝ),
      (∀ r, f r ∈ hbQVIFamily P γ α η) → ‖(List.ofFn f).prod‖ ≤ ‖C ^ k‖ := fun {k} f hf ↦ by
    have hvec : ∀ w i, nv ((List.ofFn f).prod *ᵥ w) i ≤ ((C ^ k) *ᵥ nv w) i := by
      induction k with
      | zero => intro w i; simp
      | succ k ih =>
        intro w i; obtain ⟨π, hπ⟩ := hf 0
        rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec, ← hπ]
        refine (hstep π _ i).trans ?_
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        exact companionPlus_mulVec_mono hα₀ hα₁ hγ₀ hη
          (ih (fun r ↦ f r.succ) (fun r ↦ hf r.succ) w) i
    refine linfty_opNorm_le_of_mulVec_norm_le _ (norm_nonneg _) fun w ↦
      (hnv_norm _).symm.trans_le ((fin_two_norm_le_of_nonneg_le (hnv_nn _) (hvec w)).trans
        ((Matrix.linfty_opNorm_mulVec _ _).trans_eq (by rw [hnv_norm])))
  refine le_of_tendsto_of_tendsto
    (Matrix.tendsto_jointSpectralRadius_opNorm (hbQVIFamily P γ α η))
    (tendsto_pow_norm_perronRoot C) (Eventually.of_forall fun k ↦
      Real.rpow_le_rpow (Matrix.jointProductOpNormSup_nonneg _ k) ?_ (by positivity))
  by_cases hk : 0 < k
  · obtain ⟨π₀⟩ := show Nonempty (S → A) from ⟨fun _ ↦ Classical.arbitrary A⟩
    rw [Matrix.jointProductOpNormSup_def]
    refine csSup_le ⟨‖(List.ofFn fun _ : Fin k ↦ hbQVIDetStep P γ α η π₀).prod‖,
      inferInstance, hbQVIFamily_nonempty P γ α η, isBounded_hbQVIFamily P γ α η,
      fun _ ↦ hbQVIDetStep P γ α η π₀, fun _ ↦ ⟨π₀, rfl⟩, rfl⟩ ?_
    rintro _ ⟨_, _, _, f, hf, rfl⟩; exact hprod_le f hf
  · obtain rfl : k = 0 := Nat.eq_zero_of_not_pos hk
    rw [Matrix.jointProductOpNormSup_zero (hbQVIFamily_nonempty P γ α η)
      (isBounded_hbQVIFamily P γ α η), pow_zero, norm_one]

/-- Exact closed-form Perron root of `companionPlus γ α η` (`prop:hb-jsr-upper-bound`). -/
theorem perronRoot_companionPlus_eq {γ α η : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hη : 0 ≤ η) :
    Matrix.perronRoot (companionPlus γ α η) =
      ((1 - α * (1 - γ) + η) + Real.sqrt ((1 - α * (1 - γ) + η) ^ 2 + 4 * η)) / 2 := by
  let b : ℝ := 1 - α * (1 - γ) + η
  have hb : 0 ≤ b := by dsimp [b]; nlinarith
  have hcp : (companionPlus γ α η).charpoly = Dynamics.monicQuadraticPoly (-b) (-η) := by
    rw [Matrix.charpoly_fin_two, Dynamics.monicQuadraticPoly_def, Matrix.trace_fin_two,
      Matrix.det_fin_two]
    simp [b, sub_eq_add_neg]; ring
  let d : ℝ := Real.sqrt (b ^ 2 + 4 * η)
  have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
  have hd_sq : d ^ 2 = b ^ 2 + 4 * η := Real.sq_sqrt (by positivity)
  let r₁ : ℝ := (b + d) / 2
  let r₂ : ℝ := (b - d) / 2
  have hroots : Dynamics.IsQuadraticRootPair (-b) (-η) (r₁ : ℂ) (r₂ : ℂ) := by
    rw [Dynamics.isQuadraticRootPair_def]
    exact ⟨by exact_mod_cast (by dsimp [r₁, r₂]; ring : r₁ + r₂ = -(-b)),
      by exact_mod_cast (by dsimp [r₁, r₂]; nlinarith [hd_sq] : r₁ * r₂ = -η)⟩
  rw [perronRoot_eq_max_of_isQuadraticRootPair hcp hroots]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  have hr₁_nn : 0 ≤ r₁ := div_nonneg (add_nonneg hb hd_nn) (by norm_num)
  have hr₂_le : |r₂| ≤ r₁ := abs_le.mpr ⟨by dsimp [r₁, r₂]; linarith, by dsimp [r₁, r₂]; linarith⟩
  rw [abs_of_nonneg hr₁_nn, max_eq_left hr₂_le]

/-- Sufficient momentum condition `0 ≤ η < α(1 - γ) / 2` guaranteeing `ρ(C_η^+) < 1`
(`eq:hb-simple-stability-sufficient`, `prop:hb-jsr-upper-bound`). -/
theorem perronRoot_companionPlus_lt_one_of_lt {γ α η : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hη₀ : 0 ≤ η) (hη₁ : η < α * (1 - γ) / 2) :
    Matrix.perronRoot (companionPlus γ α η) < 1 := by
  rw [perronRoot_companionPlus_eq hα₀.le hα₁ hγ₀ hη₀]
  let b : ℝ := 1 - α * (1 - γ) + η
  have h2mb_pos : 0 < 2 - b := by dsimp [b]; linarith
  have hsq_lt : b ^ 2 + 4 * η < (2 - b) ^ 2 := by
    have : (2 - b) ^ 2 - (b ^ 2 + 4 * η) = 4 * (α * (1 - γ) - 2 * η) := by dsimp [b]; ring
    linarith
  have hsqrt : Real.sqrt (b ^ 2 + 4 * η) < 2 - b := Real.sqrt_lt' h2mb_pos |>.mpr hsq_lt
  change (b + Real.sqrt (b ^ 2 + 4 * η)) / 2 < 1
  linarith

/-- Sufficient momentum condition `0 ≤ η < α(1 - γ) / 2` guaranteeing `ρ(𝒜^{HB}) < 1`
(`prop:hb-jsr-upper-bound`). -/
theorem jointSpectralRadius_hbQVIFamily_lt_one_of_lt {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] (P : S → A → PMF S)
    {γ α η : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ)
    (hη₀ : 0 ≤ η) (hη₁ : η < α * (1 - γ) / 2) :
    Matrix.jointSpectralRadius (hbQVIFamily P γ α η) < 1 :=
  (jointSpectralRadius_hbQVIFamily_le_perronRoot_companionPlus P hα₀.le hα₁ hγ₀ hη₀).trans_lt
    (perronRoot_companionPlus_lt_one_of_lt hα₀ hα₁ hγ₀ hη₀ hη₁)

end CommonEigenvectorCompanion

/-! ### 3. Projected Heavy-Ball System, Decomposition, Continuity, and Global JSR Improvement -/

section ProjectedHeavyBallQVI

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- Projected heavy-ball QVI mode matrix
`Ā_μ^{HB} = [[Ā_μ^{QVI} + η I, -η I], [I, 0]]` (`eq:projected-hb-family`). -/
def projHbQVIStep (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α η : ℝ) (μ : S → PMF A) :
    Matrix (Fin (Fintype.card (S × A) - 1) ⊕ Fin (Fintype.card (S × A) - 1))
      (Fin (Fintype.card (S × A) - 1) ⊕ Fin (Fintype.card (S × A) - 1)) ℝ :=
  Matrix.fromBlocks (projStdQVIStep U P γ α μ + η • 1) (-η • 1) 1 0
/-- Definitional unfolding of `projHbQVIStep`. -/
lemma projHbQVIStep_def (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α η : ℝ) (μ : S → PMF A) :
    projHbQVIStep U P γ α η μ =
      Matrix.fromBlocks (projStdQVIStep U P γ α μ + η • 1) (-η • 1) 1 0 := (rfl)
/-- Upper-left block of `projHbQVIStep`. -/
@[simp] lemma projHbQVIStep_toBlocks₁₁ (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α η : ℝ) (μ : S → PMF A) :
    (projHbQVIStep U P γ α η μ).toBlocks₁₁ = projStdQVIStep U P γ α μ + η • 1 := by
  simp [projHbQVIStep_def]
/-- Upper-right block of `projHbQVIStep`. -/
@[simp] lemma projHbQVIStep_toBlocks₁₂ (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α η : ℝ) (μ : S → PMF A) :
    (projHbQVIStep U P γ α η μ).toBlocks₁₂ = -η • 1 := by simp [projHbQVIStep_def]
/-- Lower-left block of `projHbQVIStep`. -/
@[simp] lemma projHbQVIStep_toBlocks₂₁ (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α η : ℝ) (μ : S → PMF A) :
    (projHbQVIStep U P γ α η μ).toBlocks₂₁ = 1 := by simp [projHbQVIStep_def]
/-- Lower-right block of `projHbQVIStep`. -/
@[simp] lemma projHbQVIStep_toBlocks₂₂ (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α η : ℝ) (μ : S → PMF A) :
    (projHbQVIStep U P γ α η μ).toBlocks₂₂ = 0 := by simp [projHbQVIStep_def]

/-- Deterministic-policy projected heavy-ball QVI mode `Ā_π^{HB}`. -/
def projHbQVIDetStep (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α η : ℝ) (π : S → A) :
    Matrix (Fin (Fintype.card (S × A) - 1) ⊕ Fin (Fintype.card (S × A) - 1))
      (Fin (Fintype.card (S × A) - 1) ⊕ Fin (Fintype.card (S × A) - 1)) ℝ :=
  projHbQVIStep U P γ α η (fun s ↦ PMF.pure (π s))
/-- Definitional unfolding of `projHbQVIDetStep`. -/
lemma projHbQVIDetStep_def (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α η : ℝ) (π : S → A) :
    projHbQVIDetStep U P γ α η π = projHbQVIStep U P γ α η (fun s ↦ PMF.pure (π s)) := (rfl)
/-- Block form of `projHbQVIDetStep` in terms of `projStdQVIDetStep`. -/
theorem projHbQVIDetStep_eq (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α η : ℝ) (π : S → A) :
    projHbQVIDetStep U P γ α η π =
      Matrix.fromBlocks (projStdQVIDetStep U P γ α π + η • 1) (-η • 1) 1 0 := by
  rw [projHbQVIDetStep_def, projHbQVIStep_def, projStdQVIDetStep_def]

/-- Projected deterministic heavy-ball QVI switching family
`Ā^{HB} = {Ā_π^{HB} : π ∈ Θ}` (`eq:projected-hb-family`). -/
def projHbQVIFamily (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α η : ℝ) :
    Set (Matrix (Fin (Fintype.card (S × A) - 1) ⊕ Fin (Fintype.card (S × A) - 1))
      (Fin (Fintype.card (S × A) - 1) ⊕ Fin (Fintype.card (S × A) - 1)) ℝ) :=
  Set.range (projHbQVIDetStep U P γ α η)
/-- Definitional unfolding of `projHbQVIFamily`. -/
lemma projHbQVIFamily_def (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α η : ℝ) :
    projHbQVIFamily U P γ α η = Set.range (projHbQVIDetStep U P γ α η) := (rfl)
/-- Membership characterization for `projHbQVIFamily`. -/
@[simp] lemma mem_projHbQVIFamily_iff (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α η : ℝ)
    (M : Matrix (Fin (Fintype.card (S × A) - 1) ⊕ Fin (Fintype.card (S × A) - 1))
      (Fin (Fintype.card (S × A) - 1) ⊕ Fin (Fintype.card (S × A) - 1)) ℝ) :
    M ∈ projHbQVIFamily U P γ α η ↔ ∃ π : S → A, projHbQVIDetStep U P γ α η π = M := Iff.rfl
/-- `projHbQVIFamily` is finite. -/
theorem projHbQVIFamily_finite (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α η : ℝ) :
    (projHbQVIFamily U P γ α η).Finite := Set.finite_range _
/-- `projHbQVIFamily` is bounded in operator norm. -/
theorem isBounded_projHbQVIFamily (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α η : ℝ) : Bornology.IsBounded (projHbQVIFamily U P γ α η) :=
  (projHbQVIFamily_finite U P γ α η).isBounded
/-- `projHbQVIFamily` is compact. -/
theorem isCompact_projHbQVIFamily (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α η : ℝ) : IsCompact (projHbQVIFamily U P γ α η) :=
  (projHbQVIFamily_finite U P γ α η).isCompact
/-- `projHbQVIFamily` is nonempty when `A` is nonempty. -/
theorem projHbQVIFamily_nonempty [Nonempty A]
    (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α η : ℝ) : (projHbQVIFamily U P γ α η).Nonempty :=
  ⟨projHbQVIDetStep U P γ α η (fun _ ↦ Classical.arbitrary A), _, rfl⟩

/-- Every stochastic projected heavy-ball mode lies in `co(Ā^{HB})`
(`lem:projected-hb-error-system`). -/
theorem projHbQVIStep_mem_convexHull (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α η : ℝ) (μ : S → PMF A) :
    projHbQVIStep U P γ α η μ ∈ convexHull ℝ (projHbQVIFamily U P γ α η) :=
  convexHull_min
    (by rintro M hM; obtain ⟨π, rfl⟩ := (mem_projStdQVIFamily_iff U P γ α M).mp hM
        exact subset_convexHull ℝ _ ⟨π, projHbQVIDetStep_eq U P γ α η π⟩)
    ((convex_convexHull ℝ (projHbQVIFamily U P γ α η)).affine_preimage
      (lagBlockAffine (Fin (Fintype.card (S × A) - 1)) η))
    (projStdQVIStep_mem_convexHull U P γ α μ)

/-- Exact SLS error representation for the projected heavy-ball QVI system
(`lem:projected-hb-error-system`). -/
theorem projHbQVI_error_eq [Nonempty A]
    {U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ}
    (hUt1 : Uᵀ *ᵥ onesVec (S × A) = 0)
    (hUUt : U * Uᵀ =
      1 - ((Fintype.card (S × A) : ℝ)⁻¹) • Matrix.vecMulVec (onesVec (S × A)) (onesVec (S × A)))
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (α η : ℝ) (Q Qprev : S × A → ℝ) :
    let Qstar := optQValue P r hγ₀ hγ₁
    let μ := bellmanDiffSelector Q Qstar
    Sum.elim (Uᵀ *ᵥ (hbQVIUpdate P r γ α η Q Qprev - Qstar)) (Uᵀ *ᵥ (Q - Qstar)) =
      projHbQVIStep U P γ α η μ *ᵥ Sum.elim (Uᵀ *ᵥ (Q - Qstar)) (Uᵀ *ᵥ (Qprev - Qstar)) := by
  intro Qstar μ
  rw [projHbQVIStep_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.one_mulVec, Matrix.zero_mulVec, add_zero,
    ← projStdQVI_error_eq hUt1 hUUt P r hγ₀ hγ₁ α Q]
  have hsub : hbQVIUpdate P r γ α η Q Qprev - Qstar =
      (stdQVIUpdate P r γ α Q - Qstar) + η • (Q - Qstar) + (-η) • (Qprev - Qstar) := by
    ext sa; simp [hbQVIUpdate_eq_stdQVIUpdate_add]; ring
  rw [hsub, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- Trajectory backward-product error representation for projected heavy-ball QVI iterates. -/
theorem projHbQVI_error_trajectory_eq [Nonempty A]
    {U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ}
    (hUt1 : Uᵀ *ᵥ onesVec (S × A) = 0)
    (hUUt : U * Uᵀ =
      1 - ((Fintype.card (S × A) : ℝ)⁻¹) • Matrix.vecMulVec (onesVec (S × A)) (onesVec (S × A)))
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (α η : ℝ) {Q : ℕ → S × A → ℝ}
    (hQ : ∀ k, Q (k + 2) = hbQVIUpdate P r γ α η (Q (k + 1)) (Q k)) (k : ℕ) :
    let Qstar := optQValue P r hγ₀ hγ₁
    let Abar : ℕ → Matrix (Fin (Fintype.card (S × A) - 1) ⊕ Fin (Fintype.card (S × A) - 1))
        (Fin (Fintype.card (S × A) - 1) ⊕ Fin (Fintype.card (S × A) - 1)) ℝ :=
      fun t ↦ projHbQVIStep U P γ α η (bellmanDiffSelector (Q (t + 1)) Qstar)
    Sum.elim (Uᵀ *ᵥ (Q (k + 1) - Qstar)) (Uᵀ *ᵥ (Q k - Qstar)) =
      PaperLib.Matrix.backwardProd Abar k 0 *ᵥ
        Sum.elim (Uᵀ *ᵥ (Q 1 - Qstar)) (Uᵀ *ᵥ (Q 0 - Qstar)) :=
  PaperLib.Matrix.eq_backwardProd_mulVec_of_succ (t₀ := 0)
    (x := fun t ↦ Sum.elim (Uᵀ *ᵥ (Q (t + 1) - optQValue P r hγ₀ hγ₁))
      (Uᵀ *ᵥ (Q t - optQValue P r hγ₀ hγ₁)))
    (fun t _ ↦ by rw [show t + 1 + 1 = t + 2 by ring, hQ t]
                  exact projHbQVI_error_eq hUt1 hUUt P r hγ₀ hγ₁ α η (Q (t + 1)) (Q t))
    (Nat.zero_le k)

private def hbBlockPermEquiv (n₁ : ℕ) :
    Fin 2 ⊕ (Fin n₁ ⊕ Fin n₁) ≃ (Fin 1 ⊕ Fin n₁) ⊕ (Fin 1 ⊕ Fin n₁) where
  toFun := Sum.elim (fun i ↦ if i = 0 then Sum.inl (Sum.inl 0) else Sum.inr (Sum.inl 0))
    (Sum.elim (fun k ↦ Sum.inl (Sum.inr k)) (fun k ↦ Sum.inr (Sum.inr k)))
  invFun := Sum.elim (Sum.elim (fun _ ↦ Sum.inl 0) (fun k ↦ Sum.inr (Sum.inl k)))
    (Sum.elim (fun _ ↦ Sum.inl 1) (fun k ↦ Sum.inr (Sum.inr k)))
  left_inv x := by rcases x with i | (k | k) <;> [fin_cases i <;> rfl; rfl; rfl]
  right_inv y := by rcases y with (j | k) | (j | k) <;>
    [rw [Subsingleton.elim j 0]; skip; rw [Subsingleton.elim j 0]; skip] <;> rfl

/-- Exact JSR decomposition `ρ(𝒜^{HB}) = max { ρ(C_η^-), ρ(Ā^{HB}) }`
(`lem:hb-common-eigenvector-projected-jsr-decomposition`). -/
theorem jointSpectralRadius_hbQVIFamily_eq_max [Nonempty S] [Nonempty A]
    {U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ}
    (hUtU : Uᵀ * U = 1) (hUt1 : Uᵀ *ᵥ onesVec (S × A) = 0)
    (hUUt : U * Uᵀ =
      1 - ((Fintype.card (S × A) : ℝ)⁻¹) • Matrix.vecMulVec (onesVec (S × A)) (onesVec (S × A)))
    (P : S → A → PMF S) (γ α η : ℝ) :
    Matrix.jointSpectralRadius (hbQVIFamily P γ α η) =
      max (Matrix.perronRoot (companionMinus γ α η))
        (Matrix.jointSpectralRadius (projHbQVIFamily U P γ α η)) := by
  let n₁ := Fintype.card (S × A) - 1
  let S₁ := basisMatrix U
  have hStS : S₁ᵀ * S₁ = 1 := basisMatrix_transpose_mul_self hUtU hUt1
  have hSSt : S₁ * S₁ᵀ = 1 := basisMatrix_mul_transpose hUUt
  let DS : Matrix ((S × A) ⊕ (S × A)) ((Fin 1 ⊕ Fin n₁) ⊕ (Fin 1 ⊕ Fin n₁)) ℝ :=
    Matrix.fromBlocks S₁ 0 0 S₁
  have hDS_mul : DS * DSᵀ = 1 := by
    simp only [DS, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hSSt, Matrix.fromBlocks_one]
  have hDS_tmul : DSᵀ * DS = 1 := by
    simp only [DS, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hStS, Matrix.fromBlocks_one]
  let N : (S → A) → Matrix (Fin 2 ⊕ (Fin n₁ ⊕ Fin n₁)) (Fin 2 ⊕ (Fin n₁ ⊕ Fin n₁)) ℝ :=
    fun π ↦ (DSᵀ * hbQVIDetStep P γ α η π * DS).submatrix
      (hbBlockPermEquiv n₁) (hbBlockPermEquiv n₁)
  have hconj_step (π : S → A) :
      DSᵀ * hbQVIDetStep P γ α η π * DS =
        Matrix.fromBlocks (S₁ᵀ * stdQVIDetStep P γ α π * S₁ + η • 1) (-η • 1) 1 0 := by
    rw [hbQVIDetStep_eq]
    simp only [DS, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_zero, Matrix.mul_one, hStS]
  have hN (π : S → A) :
      N π = Matrix.fromBlocks (companionMinus γ α η) (N π).toBlocks₁₂ 0
        (projHbQVIDetStep U P γ α η π) := by
    conv_lhs => dsimp only [N]; rw [hconj_step π, stdQVIDetStep_block_form hUt1 P γ α π]
    ext x y
    rcases x with i | (k | k)
    · rcases y with j | kl
      · fin_cases i <;> fin_cases j <;> simp [hbBlockPermEquiv, sub_eq_add_neg]
      · simp only [Matrix.fromBlocks_apply₁₂]
        rw [← stdQVIDetStep_block_form hUt1 P γ α π, ← hconj_step π]; rfl
    · rcases y with j | (l | l) <;> [fin_cases j <;> simp [hbBlockPermEquiv];
        simp [hbBlockPermEquiv, projHbQVIDetStep_eq, Matrix.one_apply];
        simp [hbBlockPermEquiv, projHbQVIDetStep_eq, Matrix.one_apply]]
    · rcases y with j | (l | l) <;> [fin_cases j <;> simp [hbBlockPermEquiv];
        simp [hbBlockPermEquiv, projHbQVIDetStep_eq, Matrix.one_apply];
        simp [hbBlockPermEquiv, projHbQVIDetStep_eq]]
  have himg : (fun M : Matrix ((Fin 1 ⊕ Fin n₁) ⊕ (Fin 1 ⊕ Fin n₁))
        ((Fin 1 ⊕ Fin n₁) ⊕ (Fin 1 ⊕ Fin n₁)) ℝ ↦
        M.submatrix (hbBlockPermEquiv n₁) (hbBlockPermEquiv n₁)) ''
      ((fun M ↦ DSᵀ * M * DS) '' hbQVIFamily P γ α η) =
      Set.range fun π ↦ Matrix.fromBlocks (companionMinus γ α η) (N π).toBlocks₁₂ 0
        (projHbQVIDetStep U P γ α η π) := by
    ext M; simp only [Set.mem_image, mem_hbQVIFamily_iff, Set.mem_range]
    exact ⟨by rintro ⟨_, ⟨_, ⟨π, rfl⟩, rfl⟩, rfl⟩; exact ⟨π, (hN π).symm⟩,
      by rintro ⟨π, rfl⟩; exact ⟨_, ⟨_, ⟨π, rfl⟩, rfl⟩, hN π⟩⟩
  have : Nonempty (S → A) := ⟨fun _ ↦ Classical.arbitrary A⟩
  rw [← Matrix.jointSpectralRadius_conj_isometry (hbQVIFamily P γ α η) hDS_mul hDS_tmul,
    ← Matrix.jointSpectralRadius_submatrix_equiv (hbBlockPermEquiv n₁), himg,
    Matrix.jointSpectralRadius_range_fromBlocks_upper _ _ _ (Set.finite_range _).isBounded,
    Set.range_const, Matrix.jointSpectralRadius_singleton, ← projHbQVIFamily_def]

/-- Convex-hull projected JSR decomposition
(`lem:hb-common-eigenvector-projected-jsr-decomposition`). -/
theorem jointSpectralRadius_convexHull_hbQVIFamily_eq_max [Nonempty S] [Nonempty A]
    {U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ}
    (hUtU : Uᵀ * U = 1) (hUt1 : Uᵀ *ᵥ onesVec (S × A) = 0)
    (hUUt : U * Uᵀ =
      1 - ((Fintype.card (S × A) : ℝ)⁻¹) • Matrix.vecMulVec (onesVec (S × A)) (onesVec (S × A)))
    (P : S → A → PMF S) (γ α η : ℝ) :
    Matrix.jointSpectralRadius (convexHull ℝ (hbQVIFamily P γ α η)) =
      max (Matrix.perronRoot (companionMinus γ α η))
        (Matrix.jointSpectralRadius (projHbQVIFamily U P γ α η)) := by
  rw [Matrix.jointSpectralRadius_convexHull,
    jointSpectralRadius_hbQVIFamily_eq_max hUtU hUt1 hUUt]

/-- Weak projected JSR bound `ρ(Ā^{HB}) ≤ ρ(𝒜^{HB})` (`lem:projected-hb-weak-bound`). -/
theorem jointSpectralRadius_projHbQVIFamily_le [Nonempty S] [Nonempty A]
    {U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ}
    (hUtU : Uᵀ * U = 1) (hUt1 : Uᵀ *ᵥ onesVec (S × A) = 0)
    (hUUt : U * Uᵀ =
      1 - ((Fintype.card (S × A) : ℝ)⁻¹) • Matrix.vecMulVec (onesVec (S × A)) (onesVec (S × A)))
    (P : S → A → PMF S) (γ α η : ℝ) :
    Matrix.jointSpectralRadius (projHbQVIFamily U P γ α η) ≤
      Matrix.jointSpectralRadius (hbQVIFamily P γ α η) := by
  rw [jointSpectralRadius_hbQVIFamily_eq_max hUtU hUt1 hUUt]; exact le_max_right _ _

/-- Zero-momentum JSR equivalence for the full heavy-ball family (`lem:full-hb-zero-momentum`). -/
theorem jointSpectralRadius_hbQVIFamily_zero (P : S → A → PMF S) (γ α : ℝ) :
    Matrix.jointSpectralRadius (hbQVIFamily P γ α 0) =
      Matrix.jointSpectralRadius (stdQVIFamily P γ α) := by
  have himg : hbQVIFamily P γ α 0 =
      (fun M : Matrix (S × A) (S × A) ℝ ↦ Matrix.fromBlocks M 0 1 0) '' stdQVIFamily P γ α := by
    ext M; simp only [hbQVIFamily_def, Set.mem_image, mem_stdQVIFamily_iff, Set.mem_range]
    exact ⟨by rintro ⟨π, rfl⟩; exact ⟨stdQVIDetStep P γ α π, ⟨π, rfl⟩, by simp [hbQVIDetStep_eq]⟩,
      by rintro ⟨_, ⟨π, rfl⟩, rfl⟩; exact ⟨π, by simp [hbQVIDetStep_eq]⟩⟩
  rw [himg, Matrix.jointSpectralRadius_lagZero]

/-- Zero-momentum JSR equivalence for the projected heavy-ball family
(`lem:projected-hb-zero-momentum`). -/
theorem jointSpectralRadius_projHbQVIFamily_zero
    (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α : ℝ) :
    Matrix.jointSpectralRadius (projHbQVIFamily U P γ α 0) =
      Matrix.jointSpectralRadius (projStdQVIFamily U P γ α) := by
  have himg : projHbQVIFamily U P γ α 0 =
      (fun M ↦ Matrix.fromBlocks M 0 1 0) '' projStdQVIFamily U P γ α := by
    ext M; simp only [projHbQVIFamily_def, Set.mem_image, mem_projStdQVIFamily_iff, Set.mem_range]
    exact ⟨by rintro ⟨π, rfl⟩
              exact ⟨projStdQVIDetStep U P γ α π, ⟨π, rfl⟩, by simp [projHbQVIDetStep_eq]⟩,
      by rintro ⟨_, ⟨π, rfl⟩, rfl⟩; exact ⟨π, by simp [projHbQVIDetStep_eq]⟩⟩
  rw [himg, Matrix.jointSpectralRadius_lagZero]

/-- Continuity of `η ↦ ρ(Ā^{HB}(η))` (`lem:projected-hb-jsr-continuity`). -/
theorem continuous_jointSpectralRadius_projHbQVIFamily
    (U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ)
    (P : S → A → PMF S) (γ α : ℝ) :
    Continuous (fun η : ℝ ↦ Matrix.jointSpectralRadius (projHbQVIFamily U P γ α η)) := by
  simp_rw [projHbQVIFamily_def]
  refine Matrix.continuous_jointSpectralRadius_family (projHbQVIDetStep U P γ α) fun π ↦
    continuous_matrix fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j <;> simp_rw [projHbQVIDetStep_eq]
  · simp_rw [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  · simp_rw [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul]; fun_prop
  · simp_rw [Matrix.fromBlocks_apply₂₁]; exact continuous_const
  · simp_rw [Matrix.fromBlocks_apply₂₂]; exact continuous_const

/-- Exponential trajectory decay of heavy-ball QVI iterates whenever `ρ(𝒜^{HB}) < β`. -/
theorem hbQVI_exponential_decay_of_jsr_lt [Nonempty S] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {α η β : ℝ} (hβ_pos : 0 < β) (hβ : Matrix.jointSpectralRadius (hbQVIFamily P γ α η) < β)
    {Q : ℕ → S × A → ℝ} (hQ : ∀ k, Q (k + 2) = hbQVIUpdate P r γ α η (Q (k + 1)) (Q k)) :
    ∃ C > 0, ∀ k : ℕ,
      ‖Sum.elim (Q (k + 1) - optQValue P r hγ₀ hγ₁) (Q k - optQValue P r hγ₀ hγ₁)‖ ≤
        C * β ^ k *
          ‖Sum.elim (Q 1 - optQValue P r hγ₀ hγ₁) (Q 0 - optQValue P r hγ₀ hγ₁)‖ ∧
      ‖Q k - optQValue P r hγ₀ hγ₁‖ ≤
        C * β ^ k *
          ‖Sum.elim (Q 1 - optQValue P r hγ₀ hγ₁) (Q 0 - optQValue P r hγ₀ hγ₁)‖ := by
  let Qstar := optQValue P r hγ₀ hγ₁
  let x : ℕ → ((S × A) ⊕ (S × A)) → ℝ := fun k ↦ Sum.elim (Q (k + 1) - Qstar) (Q k - Qstar)
  have hx : ∀ k, x (k + 1) =
      hbQVIStep P γ α η (bellmanDiffSelector (Q (k + 1)) Qstar) *ᵥ x k := fun k ↦ by
    dsimp [x]; rw [show k + 1 + 1 = k + 2 by ring, hQ k]
    exact hbQVI_error_eq P r hγ₀ hγ₁ α η (Q (k + 1)) (Q k)
  obtain ⟨_, _, _, C₀, hC₀_pos, hdecay⟩ := PaperLib.Matrix.jsrLyapunov_trajectory_decay
    (hbQVIFamily_nonempty P γ α η) (isBounded_hbQVIFamily P γ α η) hβ_pos hβ
    (fun k ↦ hbQVIStep_mem_convexHull P γ α η _) hx
  let N : ℕ := Fintype.card ((S × A) ⊕ (S × A))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have h0_le : ‖(WithLp.equiv 2 (((S × A) ⊕ (S × A)) → ℝ)).symm (x 0)‖ ≤
      Real.sqrt N * ‖x 0‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hN_pos.le]
    exact (Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (norm_le_pi_norm (x 0) i)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  refine ⟨Real.sqrt C₀ * Real.sqrt N,
    mul_pos (Real.sqrt_pos.mpr hC₀_pos) (Real.sqrt_pos.mpr hN_pos), fun k ↦ ?_⟩
  have hbound : ‖x k‖ ≤ (Real.sqrt C₀ * Real.sqrt N) * β ^ k * ‖x 0‖ :=
    (((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
      PiLp.norm_apply_le ((WithLp.equiv 2 _).symm (x k)) i).trans (hdecay k).2).trans
      ((mul_le_mul_of_nonneg_left h0_le (by positivity)).trans_eq (by ring))
  exact ⟨hbound, (le_max_right _ _).trans ((norm_sum_elim _ _).symm.trans_le hbound)⟩

/-- Convergence of heavy-ball QVI iterates to `optQValue` whenever `ρ(𝒜^{HB}) < 1`. -/
theorem hbQVI_tendsto_optQValue_of_jsr_lt_one [Nonempty A]
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {α η : ℝ} (hjsr : Matrix.jointSpectralRadius (hbQVIFamily P γ α η) < 1)
    {Q : ℕ → S × A → ℝ} (hQ : ∀ k, Q (k + 2) = hbQVIUpdate P r γ α η (Q (k + 1)) (Q k)) :
    Tendsto Q atTop (𝓝 (optQValue P r hγ₀ hγ₁)) := by
  let Qstar := optQValue P r hγ₀ hγ₁
  let x : ℕ → ((S × A) ⊕ (S × A)) → ℝ := fun k ↦ Sum.elim (Q (k + 1) - Qstar) (Q k - Qstar)
  have hzero : Tendsto x atTop (𝓝 0) :=
    PaperLib.Matrix.tendsto_trajectory_zero_of_jointSpectralRadius_lt_one
      (isBounded_hbQVIFamily P γ α η) hjsr (fun k ↦ hbQVIStep_mem_convexHull P γ α η _)
      fun k ↦ by
        dsimp [x]; rw [show k + 1 + 1 = k + 2 by ring, hQ k]
        exact hbQVI_error_eq P r hγ₀ hγ₁ α η (Q (k + 1)) (Q k)
  rw [tendsto_pi_nhds]; intro sa
  simpa [x] using ((tendsto_pi_nhds.mp hzero) (Sum.inr sa)).add_const (Qstar sa)

/-- Global JSR improvement certificate: if `ρ(Ā^{QVI}) < ρ(𝒜^{QVI})`, then all sufficiently
small positive momentum parameters `0 < η < min {(1 - α(1 - γ)) ^ 2, η₀}` strictly decrease
`ρ(𝒜^{HB})` below `ρ(𝒜^{QVI}) = 1 - α(1 - γ) < 1` and yield exponential convergence of all
heavy-ball QVI trajectories to `Q★` (`thm:hb-global-jsr-improvement`). -/
theorem exists_hb_global_jsr_improvement [Nonempty S] [Nonempty A]
    {U : Matrix (S × A) (Fin (Fintype.card (S × A) - 1)) ℝ}
    (hUtU : Uᵀ * U = 1) (hUt1 : Uᵀ *ᵥ onesVec (S × A) = 0)
    (hUUt : U * Uᵀ =
      1 - ((Fintype.card (S × A) : ℝ)⁻¹) • Matrix.vecMulVec (onesVec (S × A)) (onesVec (S × A)))
    (P : S → A → PMF S) {γ α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hgap : Matrix.jointSpectralRadius (projStdQVIFamily U P γ α) <
      Matrix.jointSpectralRadius (stdQVIFamily P γ α)) :
    ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η < min ((1 - α * (1 - γ)) ^ 2) η₀ →
      Matrix.jointSpectralRadius (projHbQVIFamily U P γ α η) < 1 - α * (1 - γ) ∧
      Matrix.jointSpectralRadius (hbQVIFamily P γ α η) <
        Matrix.jointSpectralRadius (stdQVIFamily P γ α) ∧
      Matrix.jointSpectralRadius (hbQVIFamily P γ α η) < 1 ∧
      ∀ (r : S → A → S → ℝ) (Q : ℕ → S × A → ℝ),
        (∀ k, Q (k + 2) = hbQVIUpdate P r γ α η (Q (k + 1)) (Q k)) →
        (∃ C > 0, ∃ ρ' < 1 - α * (1 - γ), 0 < ρ' ∧
          (∀ k : ℕ,
            ‖Sum.elim (Q (k + 1) - optQValue P r hγ₀ hγ₁) (Q k - optQValue P r hγ₀ hγ₁)‖ ≤
              C * ρ' ^ k *
                ‖Sum.elim (Q 1 - optQValue P r hγ₀ hγ₁) (Q 0 - optQValue P r hγ₀ hγ₁)‖) ∧
          (∀ k : ℕ,
            ‖Q k - optQValue P r hγ₀ hγ₁‖ ≤
              C * ρ' ^ k *
                ‖Sum.elim (Q 1 - optQValue P r hγ₀ hγ₁) (Q 0 - optQValue P r hγ₀ hγ₁)‖)) ∧
        Tendsto Q atTop (𝓝 (optQValue P r hγ₀ hγ₁)) := by
  let ρ₀ : ℝ := 1 - α * (1 - γ)
  have hstd_eq := jointSpectralRadius_stdQVIFamily P hα₀ hα₁ hγ₀ hγ₁
  have h0_mem : Matrix.jointSpectralRadius (projHbQVIFamily U P γ α 0) < ρ₀ := by
    rw [jointSpectralRadius_projHbQVIFamily_zero]; exact hgap.trans_eq hstd_eq
  obtain ⟨η₀, hη₀_pos, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (continuous_jointSpectralRadius_projHbQVIFamily U P γ α) continuous_const) 0 h0_mem
  refine ⟨η₀, hη₀_pos, fun η hη_pos hη_lt ↦ ?_⟩
  have hproj : Matrix.jointSpectralRadius (projHbQVIFamily U P γ α η) < ρ₀ :=
    hball (by simpa [Real.dist_eq, abs_of_pos hη_pos] using hη_lt.trans_le (min_le_right _ _))
  have hcomp : Matrix.perronRoot (companionMinus γ α η) < ρ₀ :=
    (perronRoot_companionMinus_lt_iff hα₀ hα₁ hγ₀ hγ₁ η).mpr
      ⟨hη_pos, hη_lt.trans_le (min_le_left _ _)⟩
  have hfull : Matrix.jointSpectralRadius (hbQVIFamily P γ α η) < ρ₀ := by
    rw [jointSpectralRadius_hbQVIFamily_eq_max hUtU hUt1 hUUt]; exact max_lt hcomp hproj
  have hlt1 : Matrix.jointSpectralRadius (hbQVIFamily P γ α η) < 1 :=
    hfull.trans (by dsimp [ρ₀]; nlinarith [sub_pos.mpr hγ₁])
  refine ⟨hproj, hfull.trans_eq hstd_eq.symm, hlt1, fun r Q hQ ↦ ?_⟩
  let ρ' : ℝ := (Matrix.jointSpectralRadius (hbQVIFamily P γ α η) + ρ₀) / 2
  have hρ'_gt : Matrix.jointSpectralRadius (hbQVIFamily P γ α η) < ρ' := by dsimp [ρ']; linarith
  have hρ'_lt : ρ' < ρ₀ := by dsimp [ρ']; linarith
  have hρ'_pos : 0 < ρ' := (Matrix.jointSpectralRadius_nonneg _).trans_lt hρ'_gt
  obtain ⟨C, hC_pos, hdec⟩ := hbQVI_exponential_decay_of_jsr_lt P r hγ₀ hγ₁ hρ'_pos hρ'_gt hQ
  exact ⟨⟨C, hC_pos, ρ', hρ'_lt, hρ'_pos, fun k ↦ (hdec k).1, fun k ↦ (hdec k).2⟩,
    hbQVI_tendsto_optQValue_of_jsr_lt_one P r hγ₀ hγ₁ hlt1 hQ⟩

end ProjectedHeavyBallQVI

end Papers.arxiv_2607_22627
