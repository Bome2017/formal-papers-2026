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

public import Papers.arxiv_2607_22627.HeavyBallQVI

import PaperLib.LinearAlgebra.Matrix.JointSpectralLyapunov
import PaperLib.LinearAlgebra.Matrix.JointSpectralContinuity
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Heavy-Ball Projected Q-Value Iteration with Linear Function Approximation

Formalizes Appendix B (`ass:feature_sampling` through `thm:linear-fa-jsr-improvement`) and the
concrete Section 6 MDP and LFA global JSR improvement witnesses of `arXiv:2607.22627` under
standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_22627

open Filter
open scoped BigOperators Matrix NNReal Topology Matrix.Norms.Operator

/-! ### 1. LFA Setup and Positive-Definite Weighted Gram Matrix -/

section LFASetup

variable {S A F : Type*}

section ValueVec
variable [Fintype A] [Nonempty A] [Fintype F] (Φ : Matrix (S × A) F ℝ) (θ : F → ℝ)

/-- Greedy value vector `V_θ(s) = max_{a ∈ A} φ(s, a)ᵀ θ` (`app:lfa-setup`). -/
def lfaValueVec : S → ℝ := valueVec (Φ *ᵥ θ)
/-- Definitional unfolding of `lfaValueVec`. -/
lemma lfaValueVec_def : lfaValueVec Φ θ = valueVec (Φ *ᵥ θ) := (rfl)
/-- Pointwise evaluation formula for `lfaValueVec`. -/
@[simp] lemma lfaValueVec_apply (s : S) :
    lfaValueVec Φ θ s = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ (Φ *ᵥ θ) (s, a)) := by
  rw [lfaValueVec_def, valueVec_apply]
/-- Inner-product expression `V_θ(s) = max_{a ∈ A} φ(s, a)ᵀ θ` for `lfaValueVec`. -/
theorem lfaValueVec_eq (s : S) :
    lfaValueVec Φ θ s = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Φ (s, a) ⬝ᵥ θ) := by
  rw [lfaValueVec_apply]; rfl
end ValueVec

section Gram
variable [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
variable (Φ : Matrix (S × A) F ℝ) (d : S × A → ℝ)

/-- Weighted Gram matrix `Φᵀ D Φ` with `D = diag(d)` (`app:lfa-setup`). -/
def weightedGram : Matrix F F ℝ := Φᵀ * Matrix.diagonal d * Φ
/-- Definitional unfolding of `weightedGram`. -/
lemma weightedGram_def : weightedGram Φ d = Φᵀ * Matrix.diagonal d * Φ := (rfl)
/-- Entry formula for `weightedGram`. -/
lemma weightedGram_apply (i j : F) :
    weightedGram Φ d i j = ∑ sa : S × A, d sa * Φ sa i * Φ sa j := by
  simp [weightedGram_def, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc, mul_left_comm]

variable [Fintype F] [DecidableEq F]

/-- Weighted projection matrix `Π_D = Φ (Φᵀ D Φ)⁻¹ Φᵀ D` (`app:pqvi-lfa`). -/
def weightedProj : Matrix (S × A) (S × A) ℝ :=
  Φ * (weightedGram Φ d)⁻¹ * Φᵀ * Matrix.diagonal d
/-- Definitional unfolding of `weightedProj`. -/
lemma weightedProj_def :
    weightedProj Φ d = Φ * (weightedGram Φ d)⁻¹ * Φᵀ * Matrix.diagonal d := (rfl)
end Gram

section FeatureSampling
variable [Fintype S] [Fintype A] [Fintype F] [DecidableEq S] [DecidableEq A]
variable {Φ : Matrix (S × A) F ℝ} (hΦ : Function.Injective Φ.mulVec)
variable {d : S × A → ℝ} (hd : ∀ sa, 0 < d sa)
include hΦ hd

/-- Positive definiteness `Φᵀ D Φ ≻ 0` (`ass:feature_sampling`). -/
theorem weightedGram_posDef : (weightedGram Φ d).PosDef := by
  simpa [weightedGram_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.diagonal hd).conjTranspose_mul_mul_same hΦ
/-- Positive definiteness `xᵀ (Φᵀ D Φ) x > 0` for nonzero `x` (`ass:feature_sampling`). -/
theorem dotProduct_weightedGram_pos {x : F → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (weightedGram Φ d *ᵥ x) := by
  simpa using (weightedGram_posDef hΦ hd).dotProduct_mulVec_pos hx

variable [DecidableEq F]

/-- Invertibility of the weighted Gram matrix `Φᵀ D Φ` (`ass:feature_sampling`). -/
theorem isUnit_weightedGram : IsUnit (weightedGram Φ d) :=
  (weightedGram_posDef hΦ hd).isUnit
/-- Left inverse identity `(Φᵀ D Φ)⁻¹ (Φᵀ D Φ) = I` (`ass:feature_sampling`). -/
theorem weightedGram_inv_mul : (weightedGram Φ d)⁻¹ * weightedGram Φ d = 1 :=
  Matrix.nonsing_inv_mul _ ((isUnit_weightedGram hΦ hd).map Matrix.detMonoidHom)
/-- Right inverse identity `(Φᵀ D Φ) (Φᵀ D Φ)⁻¹ = I` (`ass:feature_sampling`). -/
theorem weightedGram_mul_inv : weightedGram Φ d * (weightedGram Φ d)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((isUnit_weightedGram hΦ hd).map Matrix.detMonoidHom)
/-- Projection invariance `Π_D Φ = Φ` (`ass:feature_sampling`). -/
theorem weightedProj_mul_self : weightedProj Φ d * Φ = Φ := by
  simp only [weightedProj_def, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Φᵀ, ← weightedGram_def, weightedGram_inv_mul hΦ hd, Matrix.mul_one]
/-- Projection invariance on range `Π_D (Φ θ) = Φ θ`. -/
theorem weightedProj_mulVec_mul (θ : F → ℝ) : weightedProj Φ d *ᵥ (Φ *ᵥ θ) = Φ *ᵥ θ := by
  rw [Matrix.mulVec_mulVec, weightedProj_mul_self hΦ hd]
end FeatureSampling

/-- Stochastic policy linearization of greedy values (`lem:stochastic_policy_linearization`). -/
theorem lfaValueVec_sub_eq_bellmanDiffSelector [Fintype S] [Fintype A] [Fintype F]
    [Nonempty A] [DecidableEq S] (Φ : Matrix (S × A) F ℝ) (θ θ' : F → ℝ) :
    lfaValueVec Φ θ - lfaValueVec Φ θ' =
      policySelectorMat (bellmanDiffSelector (Φ *ᵥ θ) (Φ *ᵥ θ')) *ᵥ (Φ *ᵥ (θ - θ')) := by
  rw [lfaValueVec_def, lfaValueVec_def, valueVec_sub_eq_bellmanDiffSelector, ← Matrix.mulVec_sub]
/-- Existential stochastic policy linearization (`lem:stochastic_policy_linearization`). -/
theorem exists_lfaValueVec_sub_eq [Fintype S] [Fintype A] [Fintype F] [Nonempty A]
    [DecidableEq S] (Φ : Matrix (S × A) F ℝ) (θ θ' : F → ℝ) : ∃ μ : S → PMF A,
    lfaValueVec Φ θ - lfaValueVec Φ θ' = policySelectorMat μ *ᵥ (Φ *ᵥ (θ - θ')) :=
  ⟨bellmanDiffSelector (Φ *ᵥ θ) (Φ *ᵥ θ'), lfaValueVec_sub_eq_bellmanDiffSelector Φ θ θ'⟩
end LFASetup

/-! ### 2. Standard and Heavy-Ball PQVI Switching Systems -/

section PQVILFA

variable {S A F : Type*} [Fintype S] [Fintype A] [Fintype F]
variable [DecidableEq S] [DecidableEq A] [DecidableEq F]

section StdPQVIUpdateDefs
variable [Nonempty A] (Φ : Matrix (S × A) F ℝ) (d : S × A → ℝ) (P : S → A → PMF S)
variable (r : S → A → S → ℝ) (γ α : ℝ) (θ : F → ℝ)

/-- Standard projected Q-value iteration (PQVI) update (`app:pqvi-lfa`). -/
def stdPQVIUpdate : F → ℝ := θ + α • ((weightedGram Φ d)⁻¹ *ᵥ
  (Φᵀ *ᵥ (Matrix.diagonal d *ᵥ (bellmanOptOp P r γ (Φ *ᵥ θ) - Φ *ᵥ θ))))
/-- Definitional unfolding of `stdPQVIUpdate`. -/
lemma stdPQVIUpdate_def : stdPQVIUpdate Φ d P r γ α θ = θ + α • ((weightedGram Φ d)⁻¹ *ᵥ
  (Φᵀ *ᵥ (Matrix.diagonal d *ᵥ (bellmanOptOp P r γ (Φ *ᵥ θ) - Φ *ᵥ θ)))) := (rfl)
/-- Pointwise evaluation formula for `stdPQVIUpdate`. -/
@[simp] lemma stdPQVIUpdate_apply (f : F) :
    stdPQVIUpdate Φ d P r γ α θ f = θ f + α * ((weightedGram Φ d)⁻¹ *ᵥ
      (Φᵀ *ᵥ (Matrix.diagonal d *ᵥ (bellmanOptOp P r γ (Φ *ᵥ θ) - Φ *ᵥ θ)))) f := (rfl)
end StdPQVIUpdateDefs

section StdPQVISLSDefs
variable (Φ : Matrix (S × A) F ℝ) (d : S × A → ℝ) (P : S → A → PMF S) (γ α : ℝ)

/-- Standard PQVI error mode matrix `A_μ^{LQVI}` (`lem:linear-fa-switching-systems`). -/
def stdPQVIStep (μ : S → PMF A) : Matrix F F ℝ :=
  (1 - α) • (1 : Matrix F F ℝ) + (α * γ) • ((weightedGram Φ d)⁻¹ * Φᵀ * Matrix.diagonal d *
    stateTransitionMat P * policySelectorMat μ * Φ)
/-- Definitional unfolding of `stdPQVIStep`. -/
lemma stdPQVIStep_def (μ : S → PMF A) : stdPQVIStep Φ d P γ α μ = (1 - α) • (1 : Matrix F F ℝ)
    + (α * γ) • ((weightedGram Φ d)⁻¹ * Φᵀ * Matrix.diagonal d *
      stateTransitionMat P * policySelectorMat μ * Φ) := (rfl)
/-- Deterministic-policy standard PQVI mode `A_π^{LQVI}`. -/
def stdPQVIDetStep (π : S → A) : Matrix F F ℝ :=
  stdPQVIStep Φ d P γ α (fun s ↦ PMF.pure (π s))
/-- Definitional unfolding of `stdPQVIDetStep`. -/
lemma stdPQVIDetStep_def (π : S → A) :
    stdPQVIDetStep Φ d P γ α π = stdPQVIStep Φ d P γ α (fun s ↦ PMF.pure (π s)) := (rfl)
/-- Matrix formula for `stdPQVIDetStep` using `detPolicySelectorMat`. -/
theorem stdPQVIDetStep_eq (π : S → A) : stdPQVIDetStep Φ d P γ α π = (1 - α) •
    (1 : Matrix F F ℝ) + (α * γ) • ((weightedGram Φ d)⁻¹ * Φᵀ * Matrix.diagonal d *
      stateTransitionMat P * detPolicySelectorMat π * Φ) := by
  rw [stdPQVIDetStep_def, stdPQVIStep_def, detPolicySelectorMat_def]
/-- Deterministic standard PQVI family `𝒜^{LQVI}` (`lem:linear-fa-switching-systems`). -/
def stdPQVIFamily : Set (Matrix F F ℝ) := Set.range (stdPQVIDetStep Φ d P γ α)
/-- Definitional unfolding of `stdPQVIFamily`. -/
lemma stdPQVIFamily_def : stdPQVIFamily Φ d P γ α = Set.range (stdPQVIDetStep Φ d P γ α) := (rfl)
/-- Membership characterization for `stdPQVIFamily`. -/
@[simp] lemma mem_stdPQVIFamily_iff (M : Matrix F F ℝ) :
    M ∈ stdPQVIFamily Φ d P γ α ↔ ∃ π : S → A, stdPQVIDetStep Φ d P γ α π = M := Iff.rfl
/-- `stdPQVIFamily` is bounded in operator norm. -/
theorem isBounded_stdPQVIFamily : Bornology.IsBounded (stdPQVIFamily Φ d P γ α) :=
  (Set.finite_range _).isBounded
/-- Stochastic PQVI mode convex-hull inclusion (`lem:linear-fa-switching-systems`). -/
theorem stdPQVIStep_mem_convexHull (μ : S → PMF A) :
    stdPQVIStep Φ d P γ α μ ∈ convexHull ℝ (stdPQVIFamily Φ d P γ α) := by
  let L : Matrix (S × A) (S × A) ℝ →ᵃ[ℝ] Matrix F F ℝ :=
    { toFun := fun M ↦
        (1 - α) • 1 + (α * γ) • ((weightedGram Φ d)⁻¹ * Φᵀ * Matrix.diagonal d * M * Φ)
      linear :=
        { toFun := fun M ↦ (α * γ) • ((weightedGram Φ d)⁻¹ * Φᵀ * Matrix.diagonal d * M * Φ)
          map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul, smul_add]
          map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm] }
      map_vadd' := fun _ _ ↦ by
        simp [vadd_eq_add, Matrix.mul_add, Matrix.add_mul, smul_add, add_assoc, add_comm] }
  simpa [stdPQVIStep_def, L, Matrix.mul_assoc] using convexHull_min
    (by rintro _ ⟨π, rfl⟩
        exact subset_convexHull ℝ _ ⟨π, by rw [stdPQVIDetStep_eq]; simp [L, Matrix.mul_assoc]⟩)
    ((convex_convexHull ℝ (stdPQVIFamily Φ d P γ α)).affine_preimage L)
    (stateTransitionMat_mul_policySelectorMat_mem_convexHull P μ)
end StdPQVISLSDefs

/-- `stdPQVIFamily` is nonempty when `A` is nonempty. -/
theorem stdPQVIFamily_nonempty [Nonempty A] (Φ : Matrix (S × A) F ℝ) (d : S × A → ℝ)
    (P : S → A → PMF S) (γ α : ℝ) : (stdPQVIFamily Φ d P γ α).Nonempty :=
  ⟨stdPQVIDetStep Φ d P γ α (fun _ ↦ Classical.arbitrary A), _, rfl⟩

private lemma gram_inv_mulVec_phi {Φ : Matrix (S × A) F ℝ}
    (hΦ : Function.Injective Φ.mulVec) {d : S × A → ℝ} (hd : ∀ sa, 0 < d sa) (v : F → ℝ) :
    (weightedGram Φ d)⁻¹ *ᵥ (Φᵀ *ᵥ (Matrix.diagonal d *ᵥ (Φ *ᵥ v))) = v := by
  simp only [Matrix.mulVec_mulVec]
  rw [← Matrix.mul_assoc Φᵀ, ← weightedGram_def, weightedGram_inv_mul hΦ hd, Matrix.one_mulVec]

/-- Exact SLS error representation for standard PQVI (`lem:linear-fa-switching-systems`). -/
theorem stdPQVI_error_eq [Nonempty A] {Φ : Matrix (S × A) F ℝ}
    (hΦ : Function.Injective Φ.mulVec) {d : S × A → ℝ} (hd : ∀ sa, 0 < d sa)
    (P : S → A → PMF S) (r : S → A → S → ℝ) (γ α : ℝ) {θstar : F → ℝ}
    (hfix : Φ *ᵥ θstar = weightedProj Φ d *ᵥ bellmanOptOp P r γ (Φ *ᵥ θstar)) (θ : F → ℝ) :
    let μ := bellmanDiffSelector (Φ *ᵥ θ) (Φ *ᵥ θstar)
    stdPQVIUpdate Φ d P r γ α θ - θstar = stdPQVIStep Φ d P γ α μ *ᵥ (θ - θstar) := by
  intro μ
  have hres : (weightedGram Φ d)⁻¹ *ᵥ (Φᵀ *ᵥ (Matrix.diagonal d *ᵥ
      (bellmanOptOp P r γ (Φ *ᵥ θstar) - Φ *ᵥ θstar))) = 0 := by
    have htheta : θstar = (weightedGram Φ d)⁻¹ *ᵥ
        (Φᵀ *ᵥ (Matrix.diagonal d *ᵥ bellmanOptOp P r γ (Φ *ᵥ θstar))) :=
      hΦ (hfix.trans <| by simp [weightedProj_def, Matrix.mulVec_mulVec, Matrix.mul_assoc])
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sub,
      ← htheta, gram_inv_mulVec_phi hΦ hd θstar, sub_self]
  rw [stdPQVIUpdate_def, show bellmanOptOp P r γ (Φ *ᵥ θ) - Φ *ᵥ θ =
      (bellmanOptOp P r γ (Φ *ᵥ θ) - bellmanOptOp P r γ (Φ *ᵥ θstar)) - Φ *ᵥ (θ - θstar) +
        (bellmanOptOp P r γ (Φ *ᵥ θstar) - Φ *ᵥ θstar) from by rw [Matrix.mulVec_sub]; abel,
    Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_sub, Matrix.mulVec_sub, hres, add_zero, gram_inv_mulVec_phi hΦ hd (θ - θstar),
    bellmanOptOp_sub_eq_bellmanDiffSelector P r γ (Φ *ᵥ θ) (Φ *ᵥ θstar), ← Matrix.mulVec_sub,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, stdPQVIStep_def,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, smul_sub, smul_smul]; ext f; simp; ring

section HbPQVIUpdateDefs
variable [Nonempty A] (Φ : Matrix (S × A) F ℝ) (d : S × A → ℝ) (P : S → A → PMF S)
variable (r : S → A → S → ℝ) (γ α η : ℝ) (θ θprev : F → ℝ)

/-- Heavy-ball PQVI update `θ_{k+1} = stdPQVIUpdate ... θ_k + η (θ_k - θ_{k-1})`
(`eq:linear-fa-hb-update`). -/
def hbPQVIUpdate : F → ℝ := stdPQVIUpdate Φ d P r γ α θ + η • (θ - θprev)
/-- Definitional unfolding of `hbPQVIUpdate`. -/
lemma hbPQVIUpdate_def :
    hbPQVIUpdate Φ d P r γ α η θ θprev = stdPQVIUpdate Φ d P r γ α θ + η • (θ - θprev) := (rfl)
/-- Pointwise evaluation formula for `hbPQVIUpdate`. -/
@[simp] lemma hbPQVIUpdate_apply (f : F) :
    hbPQVIUpdate Φ d P r γ α η θ θprev f =
      stdPQVIUpdate Φ d P r γ α θ f + η * (θ f - θprev f) := (rfl)
end HbPQVIUpdateDefs

private def lfaLagBlockAffine (ι : Type*) [DecidableEq ι] (η : ℝ) :
    Matrix ι ι ℝ →ᵃ[ℝ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ where
  toFun M := Matrix.fromBlocks (M + η • 1) (-η • 1) 1 0
  linear := { toFun := fun M ↦ Matrix.fromBlocks M 0 0 0
              map_add' := fun _ _ ↦ by simp [Matrix.fromBlocks_add]
              map_smul' := fun _ _ ↦ by simp [Matrix.fromBlocks_smul] }
  map_vadd' _ _ := by
    simp [vadd_eq_add, Matrix.fromBlocks_add, add_assoc, add_comm, add_left_comm]

section HbPQVISLSDefs
variable (Φ : Matrix (S × A) F ℝ) (d : S × A → ℝ) (P : S → A → PMF S) (γ α η : ℝ)

/-- Heavy-ball PQVI mode `A_μ^{LHB}` (`lem:linear-fa-heavy-ball-switching-system`). -/
def hbPQVIStep (μ : S → PMF A) : Matrix (F ⊕ F) (F ⊕ F) ℝ :=
  Matrix.fromBlocks (stdPQVIStep Φ d P γ α μ + η • 1) (-η • 1) 1 0
/-- Definitional unfolding of `hbPQVIStep`. -/
lemma hbPQVIStep_def (μ : S → PMF A) :
    hbPQVIStep Φ d P γ α η μ =
      Matrix.fromBlocks (stdPQVIStep Φ d P γ α μ + η • 1) (-η • 1) 1 0 := (rfl)
/-- Deterministic-policy heavy-ball PQVI mode `A_π^{LHB}`. -/
def hbPQVIDetStep (π : S → A) : Matrix (F ⊕ F) (F ⊕ F) ℝ :=
  hbPQVIStep Φ d P γ α η (fun s ↦ PMF.pure (π s))
/-- Definitional unfolding of `hbPQVIDetStep`. -/
lemma hbPQVIDetStep_def (π : S → A) :
    hbPQVIDetStep Φ d P γ α η π = hbPQVIStep Φ d P γ α η (fun s ↦ PMF.pure (π s)) := (rfl)
/-- Block form of `hbPQVIDetStep` in terms of `stdPQVIDetStep`. -/
theorem hbPQVIDetStep_eq (π : S → A) : hbPQVIDetStep Φ d P γ α η π = Matrix.fromBlocks
    (stdPQVIDetStep Φ d P γ α π + η • 1) (-η • 1) 1 0 := by
  rw [hbPQVIDetStep_def, hbPQVIStep_def, stdPQVIDetStep_def]
/-- Heavy-ball PQVI switching family `𝒜^{LHB}` (`lem:linear-fa-heavy-ball-switching-system`). -/
def hbPQVIFamily : Set (Matrix (F ⊕ F) (F ⊕ F) ℝ) := Set.range (hbPQVIDetStep Φ d P γ α η)
/-- Definitional unfolding of `hbPQVIFamily`. -/
lemma hbPQVIFamily_def : hbPQVIFamily Φ d P γ α η = Set.range (hbPQVIDetStep Φ d P γ α η) := (rfl)
/-- Membership characterization for `hbPQVIFamily`. -/
@[simp] lemma mem_hbPQVIFamily_iff (M : Matrix (F ⊕ F) (F ⊕ F) ℝ) :
    M ∈ hbPQVIFamily Φ d P γ α η ↔ ∃ π : S → A, hbPQVIDetStep Φ d P γ α η π = M := Iff.rfl
/-- `hbPQVIFamily` is bounded in operator norm. -/
theorem isBounded_hbPQVIFamily : Bornology.IsBounded (hbPQVIFamily Φ d P γ α η) :=
  (Set.finite_range _).isBounded
/-- Stochastic heavy-ball PQVI mode inclusion (`lem:linear-fa-heavy-ball-switching-system`). -/
theorem hbPQVIStep_mem_convexHull (μ : S → PMF A) :
    hbPQVIStep Φ d P γ α η μ ∈ convexHull ℝ (hbPQVIFamily Φ d P γ α η) :=
  convexHull_min
    (by rintro _ ⟨π, rfl⟩; exact subset_convexHull ℝ _ ⟨π, hbPQVIDetStep_eq Φ d P γ α η π⟩)
    ((convex_convexHull ℝ (hbPQVIFamily Φ d P γ α η)).affine_preimage (lfaLagBlockAffine F η))
    (stdPQVIStep_mem_convexHull Φ d P γ α μ)
end HbPQVISLSDefs

/-- `hbPQVIFamily` is nonempty when `A` is nonempty. -/
theorem hbPQVIFamily_nonempty [Nonempty A] (Φ : Matrix (S × A) F ℝ) (d : S × A → ℝ)
    (P : S → A → PMF S) (γ α η : ℝ) : (hbPQVIFamily Φ d P γ α η).Nonempty :=
  ⟨hbPQVIDetStep Φ d P γ α η (fun _ ↦ Classical.arbitrary A), _, rfl⟩

/-- Exact SLS error identity for heavy-ball PQVI (`lem:linear-fa-heavy-ball-switching-system`). -/
theorem hbPQVI_error_eq [Nonempty A] {Φ : Matrix (S × A) F ℝ}
    (hΦ : Function.Injective Φ.mulVec) {d : S × A → ℝ} (hd : ∀ sa, 0 < d sa)
    (P : S → A → PMF S) (r : S → A → S → ℝ) (γ α η : ℝ) {θstar : F → ℝ}
    (hfix : Φ *ᵥ θstar = weightedProj Φ d *ᵥ bellmanOptOp P r γ (Φ *ᵥ θstar))
    (θ θprev : F → ℝ) :
    let μ := bellmanDiffSelector (Φ *ᵥ θ) (Φ *ᵥ θstar)
    Sum.elim (hbPQVIUpdate Φ d P r γ α η θ θprev - θstar) (θ - θstar) =
      hbPQVIStep Φ d P γ α η μ *ᵥ Sum.elim (θ - θstar) (θprev - θstar) := by
  intro μ
  rw [hbPQVIStep_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, ← stdPQVI_error_eq hΦ hd P r γ α hfix θ]
  ext (f | f) <;> [(simp [hbPQVIUpdate_apply, sub_eq_add_neg]; ring); simp]

end PQVILFA

/-! ### 3. Constant-Feature Assumption, Projection, and Global JSR Improvement -/

/-- Any `c` realizing `Φ c = 1` on nonempty `(S, A)` is nonzero (`ass:constant-feature`). -/
theorem c_ne_zero {S A F : Type*} [Fintype F] [Nonempty S] [Nonempty A]
    {Φ : Matrix (S × A) F ℝ} {c : F → ℝ} (hc : Φ *ᵥ c = onesVec (S × A)) : c ≠ 0 := by
  rintro rfl
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun hc (Classical.arbitrary (S × A)))

section ConstantFeatureLFA

variable {S A F : Type*} [Fintype S] [Fintype A] [Fintype F]
variable [DecidableEq S] [DecidableEq A] [DecidableEq F]

/-- Common-eigenvector invariance `A_μ^{LQVI} c = (1 - α(1 - γ)) c` under `Φ c = 1`
(`eq:feature-constant-invariant`). -/
theorem stdPQVIStep_mulVec_const {Φ : Matrix (S × A) F ℝ} (hΦ : Function.Injective Φ.mulVec)
    {d : S × A → ℝ} (hd : ∀ sa, 0 < d sa) (P : S → A → PMF S) (γ α : ℝ) (μ : S → PMF A)
    {c : F → ℝ} (hc : Φ *ᵥ c = onesVec (S × A)) :
    stdPQVIStep Φ d P γ α μ *ᵥ c = (1 - α * (1 - γ)) • c := by
  have h1 : (stateTransitionMat P * policySelectorMat μ * Φ) *ᵥ c = Φ *ᵥ c := by
    rw [← Matrix.mulVec_mulVec, hc, onesVec_eq_one,
      stateTransitionMat_mul_policySelectorMat_mulVec_one, ← onesVec_eq_one, ← hc]
  rw [stdPQVIStep_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, show ((weightedGram Φ d)⁻¹ * Φᵀ * Matrix.diagonal d *
      stateTransitionMat P * policySelectorMat μ * Φ) *ᵥ c = c from by
      rw [show (weightedGram Φ d)⁻¹ * Φᵀ * Matrix.diagonal d * stateTransitionMat P *
        policySelectorMat μ * Φ = ((weightedGram Φ d)⁻¹ * Φᵀ * Matrix.diagonal d) *
          (stateTransitionMat P * policySelectorMat μ * Φ) by simp only [Matrix.mul_assoc],
        ← Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        gram_inv_mulVec_phi hΦ hd c], ← add_smul]; congr 1; ring

/-- Deterministic common-eigenvector invariance `A_π^{LQVI} c = (1 - α(1 - γ)) c`. -/
theorem stdPQVIDetStep_mulVec_const {Φ : Matrix (S × A) F ℝ} (hΦ : Function.Injective Φ.mulVec)
    {d : S × A → ℝ} (hd : ∀ sa, 0 < d sa) (P : S → A → PMF S) (γ α : ℝ) (π : S → A)
    {c : F → ℝ} (hc : Φ *ᵥ c = onesVec (S × A)) :
    stdPQVIDetStep Φ d P γ α π *ᵥ c = (1 - α * (1 - γ)) • c :=
  stdPQVIStep_mulVec_const hΦ hd P γ α (fun s ↦ PMF.pure (π s)) hc

section ProjDefs
variable (Uc : Matrix F (Fin (Fintype.card F - 1)) ℝ)
variable (Φ : Matrix (S × A) F ℝ) (d : S × A → ℝ) (P : S → A → PMF S) (γ α : ℝ)

/-- Projected standard PQVI mode matrix `Ā_μ^{LQVI} = U_cᵀ A_μ^{LQVI} U_c` (`app:pqvi-lfa`). -/
def projStdPQVIStep (μ : S → PMF A) :
    Matrix (Fin (Fintype.card F - 1)) (Fin (Fintype.card F - 1)) ℝ :=
  Ucᵀ * stdPQVIStep Φ d P γ α μ * Uc
/-- Definitional unfolding of `projStdPQVIStep`. -/
lemma projStdPQVIStep_def (μ : S → PMF A) :
    projStdPQVIStep Uc Φ d P γ α μ = Ucᵀ * stdPQVIStep Φ d P γ α μ * Uc := (rfl)
/-- Deterministic projected standard PQVI mode `Ā_π^{LQVI}`. -/
def projStdPQVIDetStep (π : S → A) :
    Matrix (Fin (Fintype.card F - 1)) (Fin (Fintype.card F - 1)) ℝ :=
  projStdPQVIStep Uc Φ d P γ α (fun s ↦ PMF.pure (π s))
/-- Definitional unfolding of `projStdPQVIDetStep`. -/
lemma projStdPQVIDetStep_def (π : S → A) : projStdPQVIDetStep Uc Φ d P γ α π =
  projStdPQVIStep Uc Φ d P γ α (fun s ↦ PMF.pure (π s)) := (rfl)
/-- Matrix form `projStdPQVIDetStep Uc ... π = Ucᵀ * stdPQVIDetStep ... π * Uc`. -/
theorem projStdPQVIDetStep_eq (π : S → A) :
    projStdPQVIDetStep Uc Φ d P γ α π = Ucᵀ * stdPQVIDetStep Φ d P γ α π * Uc := (rfl)
/-- Projected deterministic standard PQVI family `Ā^{LQVI}` (`app:pqvi-lfa`). -/
def projStdPQVIFamily :
    Set (Matrix (Fin (Fintype.card F - 1)) (Fin (Fintype.card F - 1)) ℝ) :=
  Set.range (projStdPQVIDetStep Uc Φ d P γ α)
/-- Definitional unfolding of `projStdPQVIFamily`. -/
lemma projStdPQVIFamily_def :
    projStdPQVIFamily Uc Φ d P γ α = Set.range (projStdPQVIDetStep Uc Φ d P γ α) := (rfl)
/-- Membership characterization for `projStdPQVIFamily`. -/
@[simp] lemma mem_projStdPQVIFamily_iff (M : Matrix (Fin (Fintype.card F - 1))
    (Fin (Fintype.card F - 1)) ℝ) : M ∈ projStdPQVIFamily Uc Φ d P γ α ↔
  ∃ π : S → A, projStdPQVIDetStep Uc Φ d P γ α π = M := Iff.rfl

section ProjHb
variable (η : ℝ)

/-- Projected heavy-ball PQVI mode `Ā_μ^{LHB}` (`app:pqvi-lfa`). -/
def projHbPQVIStep (μ : S → PMF A) :
    Matrix (Fin (Fintype.card F - 1) ⊕ Fin (Fintype.card F - 1))
      (Fin (Fintype.card F - 1) ⊕ Fin (Fintype.card F - 1)) ℝ :=
  Matrix.fromBlocks (projStdPQVIStep Uc Φ d P γ α μ + η • 1) (-η • 1) 1 0
/-- Definitional unfolding of `projHbPQVIStep`. -/
lemma projHbPQVIStep_def (μ : S → PMF A) : projHbPQVIStep Uc Φ d P γ α η μ =
  Matrix.fromBlocks (projStdPQVIStep Uc Φ d P γ α μ + η • 1) (-η • 1) 1 0 := (rfl)
/-- Deterministic projected heavy-ball PQVI mode `Ā_π^{LHB}`. -/
def projHbPQVIDetStep (π : S → A) :
    Matrix (Fin (Fintype.card F - 1) ⊕ Fin (Fintype.card F - 1))
      (Fin (Fintype.card F - 1) ⊕ Fin (Fintype.card F - 1)) ℝ :=
  projHbPQVIStep Uc Φ d P γ α η (fun s ↦ PMF.pure (π s))
/-- Definitional unfolding of `projHbPQVIDetStep`. -/
lemma projHbPQVIDetStep_def (π : S → A) : projHbPQVIDetStep Uc Φ d P γ α η π =
  projHbPQVIStep Uc Φ d P γ α η (fun s ↦ PMF.pure (π s)) := (rfl)
/-- Block form of `projHbPQVIDetStep` in terms of `projStdPQVIDetStep`. -/
theorem projHbPQVIDetStep_eq (π : S → A) : projHbPQVIDetStep Uc Φ d P γ α η π =
    Matrix.fromBlocks (projStdPQVIDetStep Uc Φ d P γ α π + η • 1) (-η • 1) 1 0 := by
  rw [projHbPQVIDetStep_def, projHbPQVIStep_def, projStdPQVIDetStep_def]
/-- Projected deterministic heavy-ball PQVI family `Ā^{LHB}` (`app:pqvi-lfa`). -/
def projHbPQVIFamily :
    Set (Matrix (Fin (Fintype.card F - 1) ⊕ Fin (Fintype.card F - 1))
      (Fin (Fintype.card F - 1) ⊕ Fin (Fintype.card F - 1)) ℝ) :=
  Set.range (projHbPQVIDetStep Uc Φ d P γ α η)
/-- Definitional unfolding of `projHbPQVIFamily`. -/
lemma projHbPQVIFamily_def :
    projHbPQVIFamily Uc Φ d P γ α η = Set.range (projHbPQVIDetStep Uc Φ d P γ α η) := (rfl)
/-- Membership characterization for `projHbPQVIFamily`. -/
@[simp] lemma mem_projHbPQVIFamily_iff (M : Matrix (Fin (Fintype.card F - 1) ⊕
      Fin (Fintype.card F - 1)) (Fin (Fintype.card F - 1) ⊕ Fin (Fintype.card F - 1)) ℝ) :
  M ∈ projHbPQVIFamily Uc Φ d P γ α η ↔
    ∃ π : S → A, projHbPQVIDetStep Uc Φ d P γ α η π = M := Iff.rfl
end ProjHb
end ProjDefs

private lemma mul_vecMulVec_const {m n k : Type*} [Fintype n] (M : Matrix m n ℝ)
    (v : n → ℝ) (w : k → ℝ) : M * Matrix.vecMulVec v w = Matrix.vecMulVec (M *ᵥ v) w := by
  ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, mul_assoc]

private lemma transpose_mul_eq_of_mulVec_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ι → ℝ} {Uc : Matrix ι (Fin (Fintype.card ι - 1)) ℝ} (hUtc : Ucᵀ *ᵥ c = 0)
    (hUUt : Uc * Ucᵀ = 1 - (∑ j, c j ^ 2)⁻¹ • Matrix.vecMulVec c c)
    {M : Matrix ι ι ℝ} {s : ℝ} (hM : M *ᵥ c = s • c) : Ucᵀ * M = (Ucᵀ * M * Uc) * Ucᵀ := by
  have hzero : Ucᵀ * M * ((1 : Matrix ι ι ℝ) - Uc * Ucᵀ) = 0 := by
    rw [hUUt, sub_sub_cancel, Matrix.mul_smul, Matrix.mul_assoc, mul_vecMulVec_const, hM,
      mul_vecMulVec_const, Matrix.mulVec_smul, hUtc]; ext i j; simp
  simpa only [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, Matrix.mul_assoc] using hzero

section
variable [hA : Nonempty A] {Φ : Matrix (S × A) F ℝ} (hΦ : Function.Injective Φ.mulVec)
variable {d : S × A → ℝ} (hd : ∀ sa, 0 < d sa) {c : F → ℝ} (hc : Φ *ᵥ c = onesVec (S × A))
variable {Uc : Matrix F (Fin (Fintype.card F - 1)) ℝ} (hUtc : Ucᵀ *ᵥ c = 0)
variable (hUUt : Uc * Ucᵀ = 1 - (∑ j, c j ^ 2)⁻¹ • Matrix.vecMulVec c c)
variable (P : S → A → PMF S) (r : S → A → S → ℝ) (γ α : ℝ)
include hA hΦ hd hc hUtc hUUt

/-- Projected standard PQVI error system (`lem:linear-fa-standard-projected-error-system`). -/
theorem projStdPQVI_error_eq {θstar : F → ℝ}
    (hfix : Φ *ᵥ θstar = weightedProj Φ d *ᵥ bellmanOptOp P r γ (Φ *ᵥ θstar)) (θ : F → ℝ) :
    let μ := bellmanDiffSelector (Φ *ᵥ θ) (Φ *ᵥ θstar)
    Ucᵀ *ᵥ (stdPQVIUpdate Φ d P r γ α θ - θstar) =
      projStdPQVIStep Uc Φ d P γ α μ *ᵥ (Ucᵀ *ᵥ (θ - θstar)) := by
  intro μ
  rw [stdPQVI_error_eq hΦ hd P r γ α hfix θ, Matrix.mulVec_mulVec,
    transpose_mul_eq_of_mulVec_const hUtc hUUt (stdPQVIStep_mulVec_const hΦ hd P γ α μ hc),
    ← projStdPQVIStep_def, ← Matrix.mulVec_mulVec]

/-- Projected heavy-ball PQVI error system (`lem:linear-fa-heavy-ball-projected-error-system`). -/
theorem projHbPQVI_error_eq (η : ℝ) {θstar : F → ℝ}
    (hfix : Φ *ᵥ θstar = weightedProj Φ d *ᵥ bellmanOptOp P r γ (Φ *ᵥ θstar))
    (θ θprev : F → ℝ) :
    let μ := bellmanDiffSelector (Φ *ᵥ θ) (Φ *ᵥ θstar)
    Sum.elim (Ucᵀ *ᵥ (hbPQVIUpdate Φ d P r γ α η θ θprev - θstar)) (Ucᵀ *ᵥ (θ - θstar)) =
      projHbPQVIStep Uc Φ d P γ α η μ *ᵥ
        Sum.elim (Ucᵀ *ᵥ (θ - θstar)) (Ucᵀ *ᵥ (θprev - θstar)) := by
  intro μ
  rw [projHbPQVIStep_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.one_mulVec, Matrix.zero_mulVec, add_zero,
    ← projStdPQVI_error_eq hΦ hd hc hUtc hUUt P r γ α hfix θ,
    show hbPQVIUpdate Φ d P r γ α η θ θprev - θstar = (stdPQVIUpdate Φ d P r γ α θ -
      θstar) + η • (θ - θstar) + (-η) • (θprev - θstar) from by ext f; simp; ring,
    Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
end
end ConstantFeatureLFA

section LFAOrthonormalBasis

variable {F : Type*} [Fintype F]
section
variable (c : F → ℝ) (Uc : Matrix F (Fin (Fintype.card F - 1)) ℝ)
/-- Unit vector `c / ‖c‖₂` in feature space (`lem:linear-fa-standard-jsr-decomposition`). -/
def lfaUnitVec : F → ℝ := (Real.sqrt (∑ j, c j ^ 2))⁻¹ • c
/-- Definitional unfolding of `lfaUnitVec`. -/
lemma lfaUnitVec_def : lfaUnitVec c = (Real.sqrt (∑ j, c j ^ 2))⁻¹ • c := (rfl)
/-- Pointwise evaluation formula for `lfaUnitVec`. -/
@[simp] lemma lfaUnitVec_apply (f : F) :
    lfaUnitVec c f = (Real.sqrt (∑ j, c j ^ 2))⁻¹ * c f := (rfl)
/-- Orthogonal basis matrix `[c / ‖c‖₂ | U_c]` in feature space. -/
def lfaBasisMatrix : Matrix F (Fin 1 ⊕ Fin (Fintype.card F - 1)) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (fun _ ↦ lfaUnitVec c i) (fun k ↦ Uc i k) j
/-- Definitional unfolding of `lfaBasisMatrix`. -/
lemma lfaBasisMatrix_def : lfaBasisMatrix c Uc =
    Matrix.of fun i j ↦ Sum.elim (fun _ ↦ lfaUnitVec c i) (fun k ↦ Uc i k) j := (rfl)
/-- Left-block column evaluation of `lfaBasisMatrix`. -/
@[simp] lemma lfaBasisMatrix_apply_inl (i : F) (j : Fin 1) :
    lfaBasisMatrix c Uc i (Sum.inl j) = lfaUnitVec c i := (rfl)
/-- Right-block column evaluation of `lfaBasisMatrix`. -/
@[simp] lemma lfaBasisMatrix_apply_inr (i : F) (k : Fin (Fintype.card F - 1)) :
    lfaBasisMatrix c Uc i (Sum.inr k) = Uc i k := (rfl)
end

private lemma sum_sq_pos_of_ne_zero {ι : Type*} [Fintype ι] {c : ι → ℝ} (hc : c ≠ 0) :
    0 < ∑ j : ι, c j ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  (Ne.symm fun h0 ↦ hc <| funext fun j ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 j (by simp)))

private lemma lfaUnitVec_dot_self {c : F → ℝ} (hc : c ≠ 0) :
    ∑ i : F, lfaUnitVec c i * lfaUnitVec c i = 1 := by
  have hpos := sum_sq_pos_of_ne_zero hc
  have hsq : ∑ i : F, lfaUnitVec c i * lfaUnitVec c i =
      (Real.sqrt (∑ j, c j ^ 2))⁻¹ ^ 2 * ∑ i, c i ^ 2 := by
    simp_rw [Finset.mul_sum, lfaUnitVec_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsq, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Orthonormality `Sᵀ * S = 1` for `S = lfaBasisMatrix c Uc`. -/
theorem lfaBasisMatrix_transpose_mul_self {c : F → ℝ} (hc : c ≠ 0)
    {Uc : Matrix F (Fin (Fintype.card F - 1)) ℝ} (hUtU : Ucᵀ * Uc = 1) (hUtc : Ucᵀ *ᵥ c = 0) :
    (lfaBasisMatrix c Uc)ᵀ * lfaBasisMatrix c Uc = 1 := by
  have hcol (k) : ∑ i : F, Uc i k * c i = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hUtc k
  ext (a | a) (b | b)
  · rw [Subsingleton.elim a b]; simpa [Matrix.mul_apply] using lfaUnitVec_dot_self hc
  · simp [Matrix.mul_apply, mul_assoc, ← Finset.mul_sum,
      show ∑ i : F, c i * Uc i b = 0 from by simpa [mul_comm] using hcol b]
  · simp [Matrix.mul_apply, mul_left_comm (Uc _ a), ← Finset.mul_sum, hcol a]
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hUtU a) b

private lemma lfa_sum_mul_swap {ι : Type*} [Fintype ι] (f g : ι → ℝ) (M : Matrix ι ι ℝ) :
    ∑ x : ι, (∑ x₁ : ι, f x₁ * M x₁ x) * g x = ∑ x₁ : ι, f x₁ * ∑ x : ι, M x₁ x * g x := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm

private lemma conj_lfaBasisMatrix_of_mulVec_const {c : F → ℝ} (hc : c ≠ 0)
    {Uc : Matrix F (Fin (Fintype.card F - 1)) ℝ} (hUtc : Ucᵀ *ᵥ c = 0)
    {M : Matrix F F ℝ} {s : ℝ} (hM : M *ᵥ c = s • c) :
    (lfaBasisMatrix c Uc)ᵀ * M * lfaBasisMatrix c Uc =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ s)
        (Matrix.of fun (_ : Fin 1) j ↦ (lfaUnitVec c ᵥ* (M * Uc)) j) 0 (Ucᵀ * M * Uc) := by
  have hMq : M *ᵥ lfaUnitVec c = s • lfaUnitVec c := by
    rw [lfaUnitVec_def, Matrix.mulVec_smul, hM, smul_smul, mul_comm, ← smul_smul]
  have hUq : Ucᵀ *ᵥ lfaUnitVec c = 0 := by
    rw [lfaUnitVec_def, Matrix.mulVec_smul, hUtc, smul_zero]
  have hrow (x₁) : ∑ x : F, M x₁ x * lfaUnitVec c x = s * lfaUnitVec c x₁ := congrFun hMq x₁
  ext (i | i) (j | j)
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, lfaBasisMatrix_apply_inl,
      Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
    rw [lfa_sum_mul_swap (ι := F), show (∑ x₁, lfaUnitVec c x₁ * ∑ x, M x₁ x * lfaUnitVec c x) =
        s * ∑ x₁, lfaUnitVec c x₁ * lfaUnitVec c x₁ from by
      simp_rw [hrow, mul_left_comm _ s, ← Finset.mul_sum], lfaUnitVec_dot_self hc, mul_one]
  · simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using
      lfa_sum_mul_swap (ι := F) (lfaUnitVec c) (fun x ↦ Uc x j) M
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, lfaBasisMatrix_apply_inr,
      lfaBasisMatrix_apply_inl, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    rw [lfa_sum_mul_swap (ι := F) (fun x₁ ↦ Uc x₁ i) (lfaUnitVec c) M]
    simp_rw [hrow, mul_left_comm _ s, ← Finset.mul_sum]
    simpa [Matrix.mulVec, dotProduct] using congrArg (s * ·) (congrFun hUq i)
  · simp [Matrix.mul_apply]

/-- Completeness `S * Sᵀ = 1` for `S = lfaBasisMatrix c Uc`. -/
theorem lfaBasisMatrix_mul_transpose [DecidableEq F] {c : F → ℝ} (hc : c ≠ 0)
    {Uc : Matrix F (Fin (Fintype.card F - 1)) ℝ}
    (hUUt : Uc * Ucᵀ = 1 - (∑ j, c j ^ 2)⁻¹ • Matrix.vecMulVec c c) :
    lfaBasisMatrix c Uc * (lfaBasisMatrix c Uc)ᵀ = 1 := by
  ext i j; have hij := congrFun (congrFun hUUt i) j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Matrix.mul_apply, Matrix.transpose_apply] at hij
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Matrix.transpose_apply, lfaBasisMatrix_apply_inl, lfaBasisMatrix_apply_inr,
    lfaUnitVec_apply]
  rw [mul_mul_mul_comm, ← sq, inv_pow, Real.sq_sqrt (sum_sq_pos_of_ne_zero hc).le, hij]; ring
end LFAOrthonormalBasis

section ConstantFeatureJSR

variable {S A F : Type*} [Fintype S] [Fintype A] [Fintype F]
variable [DecidableEq S] [DecidableEq A] [DecidableEq F]

/-- Block upper-triangular form of `Sᵀ A_π^{LQVI} S`
(`lem:linear-fa-standard-jsr-decomposition`). -/
theorem stdPQVIDetStep_block_form [Nonempty S] [Nonempty A] {Φ : Matrix (S × A) F ℝ}
    (hΦ : Function.Injective Φ.mulVec) {d : S × A → ℝ} (hd : ∀ sa, 0 < d sa)
    {c : F → ℝ} (hc : Φ *ᵥ c = onesVec (S × A))
    {Uc : Matrix F (Fin (Fintype.card F - 1)) ℝ} (hUtc : Ucᵀ *ᵥ c = 0)
    (P : S → A → PMF S) (γ α : ℝ) (π : S → A) :
    (lfaBasisMatrix c Uc)ᵀ * stdPQVIDetStep Φ d P γ α π * lfaBasisMatrix c Uc =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ 1 - α * (1 - γ)) (Matrix.of fun (_ : Fin 1) j ↦
        (lfaUnitVec c ᵥ* (stdPQVIDetStep Φ d P γ α π * Uc)) j) 0
        (projStdPQVIDetStep Uc Φ d P γ α π) :=
  conj_lfaBasisMatrix_of_mulVec_const (c_ne_zero hc) hUtc
    (stdPQVIDetStep_mulVec_const hΦ hd P γ α π hc)

private lemma lfa_jointSpectralRadius_const_fin_one {s : ℝ} (hs : 0 ≤ s) :
    Matrix.jointSpectralRadius ({Matrix.of fun (_ _ : Fin 1) ↦ s} :
      Set (Matrix (Fin 1) (Fin 1) ℝ)) = s := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ s
  have hpow : ∀ k : ℕ, M ^ k = Matrix.of fun _ _ ↦ s ^ k := fun k ↦ by
    induction k with
    | zero => ext i j; fin_cases i; fin_cases j; simp
    | succ k ih => rw [pow_succ, ih]; ext i j; simp [M, Matrix.mul_apply, pow_succ]
  refine tendsto_nhds_unique (Matrix.tendsto_jointSpectralRadius_opNorm {M})
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [Matrix.jointProductOpNormSup_singleton, show ‖M ^ k‖ = s ^ k from by
      rw [hpow k, Matrix.linfty_opNorm_def, Finset.univ_unique]
      simp [Real.nnNorm_of_nonneg (pow_nonneg hs k)],
    ← Real.rpow_natCast, ← Real.rpow_mul hs, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'),
    Real.rpow_one]

private def lfaHbBlockPermEquiv (n₁ : ℕ) :
    Fin 2 ⊕ (Fin n₁ ⊕ Fin n₁) ≃ (Fin 1 ⊕ Fin n₁) ⊕ (Fin 1 ⊕ Fin n₁) where
  toFun := Sum.elim (fun i ↦ if i = 0 then Sum.inl (Sum.inl 0) else Sum.inr (Sum.inl 0))
    (Sum.elim (fun k ↦ Sum.inl (Sum.inr k)) (fun k ↦ Sum.inr (Sum.inr k)))
  invFun := Sum.elim (Sum.elim (fun _ ↦ Sum.inl 0) (fun k ↦ Sum.inr (Sum.inl k)))
    (Sum.elim (fun _ ↦ Sum.inl 1) (fun k ↦ Sum.inr (Sum.inr k)))
  left_inv x := by rcases x with i | (k | k) <;> [fin_cases i <;> rfl; rfl; rfl]
  right_inv y := by rcases y with (j | k) | (j | k) <;>
    [rw [Subsingleton.elim j 0]; skip; rw [Subsingleton.elim j 0]; skip] <;> rfl

/-- Zero-momentum JSR equivalence for the projected heavy-ball PQVI family. -/
theorem jointSpectralRadius_projHbPQVIFamily_zero (Uc : Matrix F (Fin (Fintype.card F - 1)) ℝ)
    (Φ : Matrix (S × A) F ℝ) (d : S × A → ℝ) (P : S → A → PMF S) (γ α : ℝ) :
    Matrix.jointSpectralRadius (projHbPQVIFamily Uc Φ d P γ α 0) =
      Matrix.jointSpectralRadius (projStdPQVIFamily Uc Φ d P γ α) := by
  rw [projHbPQVIFamily_def, projStdPQVIFamily_def, show projHbPQVIDetStep Uc Φ d P γ α 0 =
      (fun M ↦ Matrix.fromBlocks M 0 1 0) ∘ projStdPQVIDetStep Uc Φ d P γ α from
    funext fun π ↦ by simp [projHbPQVIDetStep_eq],
    Set.range_comp, Matrix.jointSpectralRadius_lagZero]

/-- Continuity of `η ↦ ρ(Ā^{LHB}(η))`. -/
theorem continuous_jointSpectralRadius_projHbPQVIFamily
    (Uc : Matrix F (Fin (Fintype.card F - 1)) ℝ) (Φ : Matrix (S × A) F ℝ) (d : S × A → ℝ)
    (P : S → A → PMF S) (γ α : ℝ) :
    Continuous (fun η : ℝ ↦ Matrix.jointSpectralRadius (projHbPQVIFamily Uc Φ d P γ α η)) := by
  simp_rw [projHbPQVIFamily_def]
  refine Matrix.continuous_jointSpectralRadius_family (projHbPQVIDetStep Uc Φ d P γ α)
    fun π ↦ continuous_matrix fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j <;> simp_rw [projHbPQVIDetStep_eq] <;>
    [simp_rw [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul];
     simp_rw [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul];
     simp_rw [Matrix.fromBlocks_apply₂₁]; simp_rw [Matrix.fromBlocks_apply₂₂]] <;> fun_prop

/-- Exponential trajectory decay of heavy-ball PQVI iterates whenever `ρ(𝒜^{LHB}) < β`
(`thm:linear-fa-jsr-improvement`). -/
theorem hbPQVI_exponential_decay_of_jsr_lt [Nonempty A] [Nonempty F] {Φ : Matrix (S × A) F ℝ}
    (hΦ : Function.Injective Φ.mulVec) {d : S × A → ℝ} (hd : ∀ sa, 0 < d sa)
    (P : S → A → PMF S) (r : S → A → S → ℝ) (γ α η : ℝ) {β : ℝ} (hβ_pos : 0 < β)
    (hβ : Matrix.jointSpectralRadius (hbPQVIFamily Φ d P γ α η) < β)
    {θstar : F → ℝ} (hfix : Φ *ᵥ θstar = weightedProj Φ d *ᵥ bellmanOptOp P r γ (Φ *ᵥ θstar))
    {θ : ℕ → F → ℝ} (hθ : ∀ k, θ (k + 2) = hbPQVIUpdate Φ d P r γ α η (θ (k + 1)) (θ k)) :
    ∃ C > 0, ∀ k : ℕ,
      ‖Sum.elim (θ (k + 1) - θstar) (θ k - θstar)‖ ≤
        C * β ^ k * ‖Sum.elim (θ 1 - θstar) (θ 0 - θstar)‖ ∧
      ‖θ k - θstar‖ ≤ C * β ^ k * ‖Sum.elim (θ 1 - θstar) (θ 0 - θstar)‖ := by
  let x : ℕ → (F ⊕ F) → ℝ := fun k ↦ Sum.elim (θ (k + 1) - θstar) (θ k - θstar)
  have hx : ∀ k, x (k + 1) =
      hbPQVIStep Φ d P γ α η (bellmanDiffSelector (Φ *ᵥ θ (k + 1)) (Φ *ᵥ θstar)) *ᵥ x k :=
    fun k ↦ by
      dsimp [x]; rw [show k + 1 + 1 = k + 2 by ring, hθ k]
      exact hbPQVI_error_eq hΦ hd P r γ α η hfix (θ (k + 1)) (θ k)
  obtain ⟨_, _, _, C₀, hC₀_pos, hdecay⟩ := PaperLib.Matrix.jsrLyapunov_trajectory_decay
    (hbPQVIFamily_nonempty Φ d P γ α η) (isBounded_hbPQVIFamily Φ d P γ α η) hβ_pos hβ
    (fun k ↦ hbPQVIStep_mem_convexHull Φ d P γ α η _) hx
  have hN_pos : (0 : ℝ) < Fintype.card (F ⊕ F) := Nat.cast_pos.mpr Fintype.card_pos
  have h0_le : ‖(WithLp.equiv 2 ((F ⊕ F) → ℝ)).symm (x 0)‖ ≤ Real.sqrt (Fintype.card
      (F ⊕ F)) * ‖x 0‖ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hN_pos.le]
    exact (Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (norm_le_pi_norm (x 0) i)).trans_eq (by simp)
  refine ⟨Real.sqrt C₀ * Real.sqrt (Fintype.card (F ⊕ F)),
    mul_pos (Real.sqrt_pos.mpr hC₀_pos) (Real.sqrt_pos.mpr hN_pos), fun k ↦ ?_⟩
  have hbound : ‖x k‖ ≤ Real.sqrt C₀ * Real.sqrt (Fintype.card (F ⊕ F)) * β ^ k * ‖x 0‖ :=
    (((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
      PiLp.norm_apply_le ((WithLp.equiv 2 _).symm (x k)) i).trans (hdecay k).2).trans
      ((mul_le_mul_of_nonneg_left h0_le (by positivity)).trans_eq (by ring))
  exact ⟨hbound, ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun f ↦
    by simpa [x] using norm_le_pi_norm (x k) (Sum.inr f)).trans hbound⟩

/-- Convergence of heavy-ball PQVI iterates to `θstar` whenever `ρ(𝒜^{LHB}) < 1`. -/
theorem hbPQVI_tendsto_fixedPt_of_jsr_lt_one [Nonempty A] {Φ : Matrix (S × A) F ℝ}
    (hΦ : Function.Injective Φ.mulVec) {d : S × A → ℝ} (hd : ∀ sa, 0 < d sa)
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ α η : ℝ}
    (hjsr : Matrix.jointSpectralRadius (hbPQVIFamily Φ d P γ α η) < 1)
    {θstar : F → ℝ} (hfix : Φ *ᵥ θstar = weightedProj Φ d *ᵥ bellmanOptOp P r γ (Φ *ᵥ θstar))
    {θ : ℕ → F → ℝ} (hθ : ∀ k, θ (k + 2) = hbPQVIUpdate Φ d P r γ α η (θ (k + 1)) (θ k)) :
    Tendsto θ atTop (𝓝 θstar) :=
  tendsto_pi_nhds.mpr fun f ↦ by
    have hzero : Tendsto (fun k ↦ Sum.elim (θ (k + 1) - θstar) (θ k - θstar)) atTop (𝓝 0) :=
      PaperLib.Matrix.tendsto_trajectory_zero_of_jointSpectralRadius_lt_one
        (isBounded_hbPQVIFamily Φ d P γ α η) hjsr
        (fun k ↦ hbPQVIStep_mem_convexHull Φ d P γ α η _) fun k ↦ by
          rw [show k + 1 + 1 = k + 2 by ring, hθ k]
          exact hbPQVI_error_eq hΦ hd P r γ α η hfix (θ (k + 1)) (θ k)
    simpa using ((tendsto_pi_nhds.mp hzero) (Sum.inr f)).add_const (θstar f)

section JSRMain
variable [hS : Nonempty S] [hA : Nonempty A]
variable {Φ : Matrix (S × A) F ℝ} (hΦ : Function.Injective Φ.mulVec)
variable {d : S × A → ℝ} (hd : ∀ sa, 0 < d sa)
variable {c : F → ℝ} (hc : Φ *ᵥ c = onesVec (S × A))
variable {Uc : Matrix F (Fin (Fintype.card F - 1)) ℝ} (hUtU : Ucᵀ * Uc = 1)
variable (hUtc : Ucᵀ *ᵥ c = 0)
variable (hUUt : Uc * Ucᵀ = 1 - (∑ j, c j ^ 2)⁻¹ • Matrix.vecMulVec c c)
variable (P : S → A → PMF S)
include hS hA hΦ hd hc hUtU hUtc hUUt

/-- Exact JSR decomposition `ρ(𝒜^{LHB}) = max { ρ(C_η^-), ρ(Ā^{LHB}) }`
(`thm:linear-fa-jsr-improvement`). -/
theorem jointSpectralRadius_hbPQVIFamily_eq_max (γ α η : ℝ) :
    Matrix.jointSpectralRadius (hbPQVIFamily Φ d P γ α η) =
      max (Matrix.perronRoot (companionMinus γ α η))
        (Matrix.jointSpectralRadius (projHbPQVIFamily Uc Φ d P γ α η)) := by
  let n₁ := Fintype.card F - 1; have hc0 : c ≠ 0 := c_ne_zero hc
  let S₁ := lfaBasisMatrix c Uc
  have hStS : S₁ᵀ * S₁ = 1 := lfaBasisMatrix_transpose_mul_self hc0 hUtU hUtc
  have hSSt : S₁ * S₁ᵀ = 1 := lfaBasisMatrix_mul_transpose hc0 hUUt
  let DS : Matrix (F ⊕ F) ((Fin 1 ⊕ Fin n₁) ⊕ (Fin 1 ⊕ Fin n₁)) ℝ := Matrix.fromBlocks S₁ 0 0 S₁
  have hDS_mul : DS * DSᵀ = 1 := by simp only [DS, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, hSSt, Matrix.fromBlocks_one]
  have hDS_tmul : DSᵀ * DS = 1 := by simp only [DS, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, hStS, Matrix.fromBlocks_one]
  let N : (S → A) → Matrix (Fin 2 ⊕ (Fin n₁ ⊕ Fin n₁)) (Fin 2 ⊕ (Fin n₁ ⊕ Fin n₁)) ℝ :=
    fun π ↦ (DSᵀ * hbPQVIDetStep Φ d P γ α η π * DS).submatrix
      (lfaHbBlockPermEquiv n₁) (lfaHbBlockPermEquiv n₁)
  have hconj_step (π : S → A) : DSᵀ * hbPQVIDetStep Φ d P γ α η π * DS =
      Matrix.fromBlocks (S₁ᵀ * stdPQVIDetStep Φ d P γ α π * S₁ + η • 1) (-η • 1) 1 0 := by
    rw [hbPQVIDetStep_eq]; simp only [DS, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_zero, Matrix.mul_one,
      hStS]
  have hN (π : S → A) : N π = Matrix.fromBlocks (companionMinus γ α η) (N π).toBlocks₁₂ 0
      (projHbPQVIDetStep Uc Φ d P γ α η π) := by
    conv_lhs => dsimp only [N]; rw [hconj_step π, stdPQVIDetStep_block_form hΦ hd hc hUtc P γ α π]
    ext x y; rcases x with i | (k | k)
    · rcases y with j | kl
      · fin_cases i <;> fin_cases j <;> simp [lfaHbBlockPermEquiv, sub_eq_add_neg]
      · simp only [Matrix.fromBlocks_apply₁₂]
        rw [← stdPQVIDetStep_block_form hΦ hd hc hUtc P γ α π, ← hconj_step π]; rfl
    all_goals rcases y with j | (l | l) <;> first | (fin_cases j <;> simp [lfaHbBlockPermEquiv]) |
      simp [lfaHbBlockPermEquiv, projHbPQVIDetStep_eq, Matrix.one_apply]
  rw [← Matrix.jointSpectralRadius_conj_isometry (hbPQVIFamily Φ d P γ α η) hDS_mul hDS_tmul,
    ← Matrix.jointSpectralRadius_submatrix_equiv (lfaHbBlockPermEquiv n₁), hbPQVIFamily_def,
    ← Set.range_comp, ← Set.range_comp, show ((fun M ↦ M.submatrix (lfaHbBlockPermEquiv n₁)
      (lfaHbBlockPermEquiv n₁)) ∘ (fun M ↦ DSᵀ * M * DS) ∘ hbPQVIDetStep Φ d P γ α η) =
      fun π ↦ Matrix.fromBlocks (companionMinus γ α η) (N π).toBlocks₁₂ 0
        (projHbPQVIDetStep Uc Φ d P γ α η π) from funext hN,
    Matrix.jointSpectralRadius_range_fromBlocks_upper _ _ _ (Set.finite_range _).isBounded,
    Set.range_const, Matrix.jointSpectralRadius_singleton, ← projHbPQVIFamily_def]

section JSRWithBounds
variable {γ α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
include hα₀ hα₁ hγ₀ hγ₁

/-- Exact JSR decomposition `ρ(𝒜^{LQVI}) = max {1 - α(1 - γ), ρ(Ā^{LQVI})}`
(`lem:linear-fa-standard-jsr-decomposition`). -/
theorem jointSpectralRadius_stdPQVIFamily_eq_max :
    Matrix.jointSpectralRadius (stdPQVIFamily Φ d P γ α) =
      max (1 - α * (1 - γ)) (Matrix.jointSpectralRadius (projStdPQVIFamily Uc Φ d P γ α)) := by
  let s : ℝ := 1 - α * (1 - γ)
  have hs : 0 ≤ s := by dsimp [s]; have : 0 < 1 - γ := sub_pos.mpr hγ₁; nlinarith
  let B : (S → A) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ s
  rw [← Matrix.jointSpectralRadius_conj_isometry (stdPQVIFamily Φ d P γ α)
      (lfaBasisMatrix_mul_transpose (c_ne_zero hc) hUUt)
      (lfaBasisMatrix_transpose_mul_self (c_ne_zero hc) hUtU hUtc),
    stdPQVIFamily_def, ← Set.range_comp, show ((fun M ↦ (lfaBasisMatrix c Uc)ᵀ * M *
      lfaBasisMatrix c Uc) ∘ stdPQVIDetStep Φ d P γ α) = fun π ↦ Matrix.fromBlocks (B π)
      (Matrix.of fun (_ : Fin 1) j ↦ (lfaUnitVec c ᵥ* (stdPQVIDetStep Φ d P γ α π * Uc)) j) 0
      (projStdPQVIDetStep Uc Φ d P γ α π) from funext
      (stdPQVIDetStep_block_form hΦ hd hc hUtc P γ α),
    Matrix.jointSpectralRadius_range_fromBlocks_upper B _ _ (Set.finite_range _).isBounded,
    show Set.range B = {Matrix.of fun (_ _ : Fin 1) ↦ s} from by ext; simp [B],
    ← projStdPQVIFamily_def, lfa_jointSpectralRadius_const_fin_one hs]

/-- Criterion `ρ(𝒜^{LQVI}) = 1 - α(1 - γ) ↔ ρ(Ā^{LQVI}) ≤ 1 - α(1 - γ)`
(`lem:linear-fa-standard-jsr-equality`). -/
theorem jointSpectralRadius_stdPQVIFamily_eq_iff :
    Matrix.jointSpectralRadius (stdPQVIFamily Φ d P γ α) = 1 - α * (1 - γ) ↔
      Matrix.jointSpectralRadius (projStdPQVIFamily Uc Φ d P γ α) ≤ 1 - α * (1 - γ) :=
  (jointSpectralRadius_stdPQVIFamily_eq_max
    hΦ hd hc hUtU hUtc hUUt P hα₀ hα₁ hγ₀ hγ₁).symm ▸ max_eq_left_iff

/-- Strict gap `ρ(Ā^{LQVI}) < ρ(𝒜^{LQVI})` implies `ρ(𝒜^{LQVI}) = 1 - α(1 - γ)`
(`lem:linear-fa-strict-gap-implies-standard-jsr`). -/
theorem jointSpectralRadius_stdPQVIFamily_eq_of_lt
    (hgap : Matrix.jointSpectralRadius (projStdPQVIFamily Uc Φ d P γ α) <
      Matrix.jointSpectralRadius (stdPQVIFamily Φ d P γ α)) :
    Matrix.jointSpectralRadius (stdPQVIFamily Φ d P γ α) = 1 - α * (1 - γ) := by
  rw [jointSpectralRadius_stdPQVIFamily_eq_max
    hΦ hd hc hUtU hUtc hUUt P hα₀ hα₁ hγ₀ hγ₁] at hgap ⊢
  exact max_eq_left
    (lt_of_not_ge fun h ↦ by rw [max_eq_right h] at hgap; exact lt_irrefl _ hgap).le

/-- Global JSR improvement certificate for heavy-ball PQVI with LFA
(`thm:linear-fa-jsr-improvement`). -/
theorem exists_linearFA_jsr_improvement
    (hgap : Matrix.jointSpectralRadius (projStdPQVIFamily Uc Φ d P γ α) <
      Matrix.jointSpectralRadius (stdPQVIFamily Φ d P γ α)) :
    ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η < min ((1 - α * (1 - γ)) ^ 2) η₀ →
      Matrix.jointSpectralRadius (projHbPQVIFamily Uc Φ d P γ α η) < 1 - α * (1 - γ) ∧
      Matrix.jointSpectralRadius (hbPQVIFamily Φ d P γ α η) <
        Matrix.jointSpectralRadius (stdPQVIFamily Φ d P γ α) ∧
      Matrix.jointSpectralRadius (hbPQVIFamily Φ d P γ α η) < 1 ∧
      ∀ (r : S → A → S → ℝ) (θstar : F → ℝ),
        Φ *ᵥ θstar = weightedProj Φ d *ᵥ bellmanOptOp P r γ (Φ *ᵥ θstar) →
        ∀ (θ : ℕ → F → ℝ),
          (∀ k, θ (k + 2) = hbPQVIUpdate Φ d P r γ α η (θ (k + 1)) (θ k)) →
          (∃ C > 0, ∃ ρ' < 1 - α * (1 - γ), 0 < ρ' ∧
            (∀ k : ℕ, ‖Sum.elim (θ (k + 1) - θstar) (θ k - θstar)‖ ≤
              C * ρ' ^ k * ‖Sum.elim (θ 1 - θstar) (θ 0 - θstar)‖) ∧
            (∀ k : ℕ, ‖θ k - θstar‖ ≤
              C * ρ' ^ k * ‖Sum.elim (θ 1 - θstar) (θ 0 - θstar)‖)) ∧
          Tendsto θ atTop (𝓝 θstar) := by
  let ρ₀ : ℝ := 1 - α * (1 - γ)
  have hstd_eq := jointSpectralRadius_stdPQVIFamily_eq_of_lt
    hΦ hd hc hUtU hUtc hUUt P hα₀ hα₁ hγ₀ hγ₁ hgap
  have h0_mem : Matrix.jointSpectralRadius (projHbPQVIFamily Uc Φ d P γ α 0) < ρ₀ := by
    rw [jointSpectralRadius_projHbPQVIFamily_zero]; exact hgap.trans_eq hstd_eq
  obtain ⟨η₀, hη₀_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt
    (continuous_jointSpectralRadius_projHbPQVIFamily Uc Φ d P γ α) continuous_const) 0 h0_mem
  have : Nonempty F := not_isEmpty_iff.mp fun _ ↦ c_ne_zero hc (Subsingleton.elim c 0)
  refine ⟨η₀, hη₀_pos, fun η hη_pos hη_lt ↦ ?_⟩
  have hproj : Matrix.jointSpectralRadius (projHbPQVIFamily Uc Φ d P γ α η) < ρ₀ :=
    hball (by simpa [Real.dist_eq, abs_of_pos hη_pos] using hη_lt.trans_le (min_le_right _ _))
  have hfull : Matrix.jointSpectralRadius (hbPQVIFamily Φ d P γ α η) < ρ₀ := by
    rw [jointSpectralRadius_hbPQVIFamily_eq_max hΦ hd hc hUtU hUtc hUUt]
    exact max_lt ((perronRoot_companionMinus_lt_iff hα₀ hα₁ hγ₀ hγ₁ η).mpr
      ⟨hη_pos, hη_lt.trans_le (min_le_left _ _)⟩) hproj
  have hlt1 : Matrix.jointSpectralRadius (hbPQVIFamily Φ d P γ α η) < 1 :=
    hfull.trans (by dsimp [ρ₀]; nlinarith [sub_pos.mpr hγ₁])
  refine ⟨hproj, hfull.trans_eq hstd_eq.symm, hlt1, fun r θstar hfix θ hθ ↦ ?_⟩
  let ρ' : ℝ := (Matrix.jointSpectralRadius (hbPQVIFamily Φ d P γ α η) + ρ₀) / 2
  have hρ'_gt : Matrix.jointSpectralRadius (hbPQVIFamily Φ d P γ α η) < ρ' := by
    dsimp [ρ']; linarith
  have hρ'_pos : 0 < ρ' := (Matrix.jointSpectralRadius_nonneg _).trans_lt hρ'_gt
  obtain ⟨C, hC_pos, hdec⟩ := hbPQVI_exponential_decay_of_jsr_lt hΦ hd P r γ α η hρ'_pos hρ'_gt
    hfix hθ
  exact ⟨⟨C, hC_pos, ρ', by dsimp [ρ']; linarith, hρ'_pos,
    fun k ↦ (hdec k).1, fun k ↦ (hdec k).2⟩,
    hbPQVI_tendsto_fixedPt_of_jsr_lt_one hΦ hd P r hlt1 hfix hθ⟩

end JSRWithBounds
end JSRMain
end ConstantFeatureJSR

/-! ### 4. Concrete Joint Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Binary `PMF` on `Fin 2` with weight `p` at `0` and `1 - p` at `1`. -/
def fin2Prob (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun s : Fin 2 ↦ if s = 0 then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    (by rw [Fin.sum_univ_two]; simp [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)])
/-- Definitional unfolding of `fin2Prob`. -/
lemma fin2Prob_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : fin2Prob p hp0 hp1 =
    PMF.ofFintype (fun s : Fin 2 ↦ if s = 0 then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
      (by rw [Fin.sum_univ_two]; simp [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]) := (rfl)
/-- Pointwise evaluation formula for `fin2Prob`. -/
@[simp] lemma fin2Prob_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Fin 2) :
    fin2Prob p hp0 hp1 s = if s = 0 then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by
  rw [fin2Prob_def, PMF.ofFintype_apply]

/-- Transition kernel of the 2-state 2-action MDP in Section 6 (`sec:example`). -/
def sec6MdpP (s a : Fin 2) : PMF (Fin 2) :=
  fin2Prob (if s = 0 then (if a = 0 then 5027 / 10000 else 7461 / 10000)
    else (if a = 0 then 5617 / 10000 else 4418 / 10000))
    (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
/-- Definitional unfolding of `sec6MdpP`. -/
lemma sec6MdpP_def (s a : Fin 2) : sec6MdpP s a =
    fin2Prob (if s = 0 then (if a = 0 then 5027 / 10000 else 7461 / 10000)
      else (if a = 0 then 5617 / 10000 else 4418 / 10000))
      (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) := (rfl)

/-- One-step reward function of the 2-state 2-action MDP in Section 6 (`sec:example`). -/
def sec6MdpR (s a s' : Fin 2) : ℝ :=
  if s = 0 then (if a = 0 then (if s' = 0 then 1 / 10 else 35 / 100)
    else (if s' = 0 then 60 / 100 else 80 / 100))
  else (if a = 0 then (if s' = 0 then 40 / 100 else 1)
    else (if s' = 0 then 95 / 100 else 15 / 100))
/-- Definitional unfolding of `sec6MdpR`. -/
lemma sec6MdpR_def (s a s' : Fin 2) : sec6MdpR s a s' = if s = 0 then (if a = 0 then
    (if s' = 0 then 1 / 10 else 35 / 100) else if s' = 0 then 60 / 100 else 80 / 100) else
    if a = 0 then (if s' = 0 then 40 / 100 else 1) else if s' = 0 then 95 / 100 else 15 / 100 :=
  (rfl)

private lemma sec6_proj_step_l2OpNorm_le
    {U : Matrix (Fin 2 × Fin 2) (Fin (Fintype.card (Fin 2 × Fin 2) - 1)) ℝ}
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = orthoProj (Fin 2 × Fin 2)) (π : Fin 2 → Fin 2) :
    Matrix.l2OpNorm (projStdQVIDetStep U sec6MdpP (19 / 20) 1 π) ≤ 4 / 5 := by
  let M := orthoProj (Fin 2 × Fin 2) * stdQVIDetStep sec6MdpP (19 / 20) 1 π
  have hU_le : Matrix.l2OpNorm U ≤ 1 := Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self
    (by ext i j; simpa [Matrix.mul_apply] using congrFun (congrFun hUtU i) j)
  have hl2_le : Matrix.l2OpNorm (projStdQVIDetStep U sec6MdpP (19 / 20) 1 π) ≤ 2 * ‖M‖ := by
    rw [projStdQVIDetStep_eq, show Uᵀ * stdQVIDetStep sec6MdpP (19 / 20) 1 π = Uᵀ * M by
      simp only [M, ← hUUt, ← Matrix.mul_assoc, hUtU, Matrix.one_mul]]
    refine ((Matrix.l2OpNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((Matrix.l2OpNorm_mul_le _ _).trans (mul_le_of_le_one_left (Matrix.l2OpNorm_nonneg M)
        (by simpa [Matrix.l2OpNorm_transpose] using hU_le)))
      (Matrix.l2OpNorm_nonneg U))).trans ((mul_le_of_le_one_right (Matrix.l2OpNorm_nonneg M)
      hU_le).trans ((Matrix.l2OpNorm_le_sqrt_card_mul_linftyOpNorm M).trans_eq ?_))
    rw [Fintype.card_prod, Fintype.card_fin, show ((2 * 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  have hM_entry (s a s' a' : Fin 2) : M (s, a) (s', a') = if a' = π s' then
      (19 / 20 : ℝ) * ((sec6MdpP s a s').toReal -
        (1 / 4 : ℝ) * ∑ k : Fin 2 × Fin 2, (sec6MdpP k.1 k.2 s').toReal) else 0 := by
    simp only [M, Matrix.mul_apply, stdQVIDetStep_apply, sub_self, ite_self, zero_add, one_mul,
      orthoProj_apply, show (Fintype.card (Fin 2 × Fin 2) : ℝ)⁻¹ = 1 / 4 by norm_num]
    split_ifs with ha' <;> [skip; simp]
    rw [show ∑ k : Fin 2 × Fin 2, (if (s, a) = k then (1 : ℝ) - 1 / 4 else -(1 / 4)) *
        ((19 / 20 : ℝ) * (sec6MdpP k.1 k.2 s').toReal) = (19 / 20 : ℝ) * ∑ k : Fin 2 × Fin 2,
          ((if (s, a) = k then (1 : ℝ) else 0) - 1 / 4) * (sec6MdpP k.1 k.2 s').toReal by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring]
    simp [sub_mul, Finset.sum_sub_distrib, ite_mul, ← Finset.mul_sum]
  have hM_norm : ‖M‖ ≤ 2 / 5 := by
    rw [Matrix.linfty_opNorm_def]
    refine NNReal.coe_le_coe.mpr (Finset.sup_le (a := (⟨2 / 5, by norm_num⟩ : ℝ≥0))
      fun ⟨s, a⟩ _ ↦ NNReal.coe_le_coe.mp (by
        rw [NNReal.coe_sum, Fintype.sum_prod_type]
        simp only [coe_nnNorm, Real.norm_eq_abs, hM_entry, apply_ite abs, abs_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; change _ ≤ (2 / 5 : ℝ)
        fin_cases s <;> fin_cases a <;>
          simp [Fintype.sum_prod_type, Fin.sum_univ_two, sec6MdpP_def] <;> norm_num))
  exact hl2_le.trans (by linarith)

/-- Joint non-vacuity witness on Section 6's actual 2-state 2-action MDP (`sec:example`):
standing bounds, existence of `U`, strict JSR gap `ρ(Ā^{QVI}) ≤ 4/5 < 19/20`, and global
heavy-ball JSR improvement and convergence. -/
theorem sec6_hb_global_jsr_improvement_witness :
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 19 / 20 ∧ (19 / 20 : ℝ) < 1 ∧
    (∃ U : Matrix (Fin 2 × Fin 2) (Fin (Fintype.card (Fin 2 × Fin 2) - 1)) ℝ,
      Uᵀ * U = 1 ∧ Uᵀ *ᵥ onesVec (Fin 2 × Fin 2) = 0 ∧ U * Uᵀ = orthoProj (Fin 2 × Fin 2)) ∧
    ∀ U : Matrix (Fin 2 × Fin 2) (Fin (Fintype.card (Fin 2 × Fin 2) - 1)) ℝ,
      Uᵀ * U = 1 → Uᵀ *ᵥ onesVec (Fin 2 × Fin 2) = 0 → U * Uᵀ = orthoProj (Fin 2 × Fin 2) →
      Matrix.jointSpectralRadius (projStdQVIFamily U sec6MdpP (19 / 20) 1) ≤ 4 / 5 ∧
      Matrix.jointSpectralRadius (projStdQVIFamily U sec6MdpP (19 / 20) 1) <
        Matrix.jointSpectralRadius (stdQVIFamily sec6MdpP (19 / 20) 1) ∧
      ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η < min ((1 - 1 * (1 - 19 / 20 : ℝ)) ^ 2) η₀ →
        Matrix.jointSpectralRadius (projHbQVIFamily U sec6MdpP (19 / 20) 1 η) <
          1 - 1 * (1 - 19 / 20 : ℝ) ∧
        Matrix.jointSpectralRadius (hbQVIFamily sec6MdpP (19 / 20) 1 η) <
          Matrix.jointSpectralRadius (stdQVIFamily sec6MdpP (19 / 20) 1) ∧
        Matrix.jointSpectralRadius (hbQVIFamily sec6MdpP (19 / 20) 1 η) < 1 ∧
        ∀ (Q : ℕ → Fin 2 × Fin 2 → ℝ),
          (∀ k, Q (k + 2) = hbQVIUpdate sec6MdpP sec6MdpR (19 / 20) 1 η (Q (k + 1)) (Q k)) →
          Tendsto Q atTop
            (𝓝 (optQValue sec6MdpP sec6MdpR (γ := 19 / 20) (by norm_num) (by norm_num))) := by
  refine ⟨by norm_num, le_rfl, by norm_num, by norm_num, ?_, fun U hUtU hUt1 hUUt ↦ ?_⟩
  · obtain ⟨U, h1, h2, h3⟩ := exists_orthonormalComplement_ones (ι := Fin 2 × Fin 2)
    exact ⟨U, h1, h2, by rw [orthoProj_def]; exact h3⟩
  · have hle : Matrix.jointSpectralRadius (projStdQVIFamily U sec6MdpP (19 / 20) 1) ≤ 4 / 5 :=
      Matrix.jointSpectralRadius_le_of_l2OpNorm_le (by norm_num) fun A hA ↦
        let ⟨π, hπ⟩ := (mem_projStdQVIFamily_iff U sec6MdpP (19 / 20) 1 A).mp hA
        hπ ▸ sec6_proj_step_l2OpNorm_le hUtU hUUt π
    have hgap : Matrix.jointSpectralRadius (projStdQVIFamily U sec6MdpP (19 / 20) 1) <
        Matrix.jointSpectralRadius (stdQVIFamily sec6MdpP (19 / 20) 1) := hle.trans_lt (by
      rw [jointSpectralRadius_stdQVIFamily sec6MdpP (by norm_num) le_rfl
        (by norm_num) (by norm_num)]; norm_num)
    obtain ⟨η₀, hη₀_pos, himp⟩ := exists_hb_global_jsr_improvement hUtU hUt1
      (by rwa [← orthoProj_def]) sec6MdpP (by norm_num) le_rfl (by norm_num) (by norm_num) hgap
    exact ⟨hle, hgap, η₀, hη₀_pos, fun η hη₀ hη₁ ↦ let ⟨h1, h2, h3, htraj⟩ := himp η hη₀ hη₁
      ⟨h1, h2, h3, fun Q hQ ↦ (htraj sec6MdpR Q hQ).2⟩⟩

/-- Joint non-vacuity witness for heavy-ball PQVI with LFA (`thm:linear-fa-jsr-improvement`)
on a 2-state, 2-action, 2-feature MDP with `θstar = ![3 / 2, 1 / 2]` and
`ρ(Ā^{LQVI}) ≤ 1 / 10 < 1 / 2 = ρ(𝒜^{LQVI})`. -/
theorem lfa_global_jsr_improvement_witness :
    let Φ : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
      Matrix.of fun sa j ↦ if j = 0 then 1 else if sa.2 = 0 then 1 else -1
    let d : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 4
    let c : Fin 2 → ℝ := ![1, 0]
    let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun s a ↦
      fin2Prob (if s = 0 then (if a = 0 then 3 / 4 else 1 / 4)
        else (if a = 0 then 1 / 2 else 3 / 5))
        (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    let r : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ a _ ↦ if a = 0 then 1 else 0
    let θstar : Fin 2 → ℝ := ![3 / 2, 1 / 2]
    Function.Injective Φ.mulVec ∧ (∀ sa, 0 < d sa) ∧ Φ *ᵥ c = onesVec (Fin 2 × Fin 2) ∧
    Φ *ᵥ θstar = weightedProj Φ d *ᵥ bellmanOptOp P r (1 / 2) (Φ *ᵥ θstar) ∧
    ∃ Uc : Matrix (Fin 2) (Fin (Fintype.card (Fin 2) - 1)) ℝ,
      Ucᵀ * Uc = 1 ∧ Ucᵀ *ᵥ c = 0 ∧
      Uc * Ucᵀ = 1 - (∑ j, c j ^ 2)⁻¹ • Matrix.vecMulVec c c ∧
      Matrix.jointSpectralRadius (projStdPQVIFamily Uc Φ d P (1 / 2) 1) ≤ 1 / 10 ∧
      Matrix.jointSpectralRadius (stdPQVIFamily Φ d P (1 / 2) 1) = 1 / 2 ∧
      Matrix.jointSpectralRadius (projStdPQVIFamily Uc Φ d P (1 / 2) 1) <
        Matrix.jointSpectralRadius (stdPQVIFamily Φ d P (1 / 2) 1) ∧
      ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η < min ((1 - 1 * (1 - 1 / 2 : ℝ)) ^ 2) η₀ →
        Matrix.jointSpectralRadius (projHbPQVIFamily Uc Φ d P (1 / 2) 1 η) <
          1 - 1 * (1 - 1 / 2 : ℝ) ∧
        Matrix.jointSpectralRadius (hbPQVIFamily Φ d P (1 / 2) 1 η) <
          Matrix.jointSpectralRadius (stdPQVIFamily Φ d P (1 / 2) 1) ∧
        Matrix.jointSpectralRadius (hbPQVIFamily Φ d P (1 / 2) 1 η) < 1 ∧
        ∀ (θ : ℕ → Fin 2 → ℝ),
          (∀ k, θ (k + 2) = hbPQVIUpdate Φ d P r (1 / 2) 1 η (θ (k + 1)) (θ k)) →
          Tendsto θ atTop (𝓝 θstar) := by
  intro Φ d c P r θstar
  have hΦ : Function.Injective Φ.mulVec := fun θ₁ θ₂ h ↦ by
    have h0 := congrFun h (0, 0); have h1 := congrFun h (0, 1)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Φ, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero] at h0 h1; ext j; fin_cases j <;> dsimp <;> linarith
  have hd : ∀ sa, 0 < d sa := fun _ ↦ by norm_num
  have hc : Φ *ᵥ c = onesVec (Fin 2 × Fin 2) := by ext ⟨s, a⟩; fin_cases s <;>
    fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Φ, c]
  have hgram_inv : (weightedGram Φ d)⁻¹ = 1 := by
    rw [show weightedGram Φ d = 1 from by ext i j; rw [weightedGram_apply]; fin_cases i <;>
      fin_cases j <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, Φ, d]; norm_num, inv_one]
  have hbell : bellmanOptOp P r (1 / 2) (Φ *ᵥ θstar) = Φ *ᵥ θstar := by
    have hq (s a : Fin 2) : (Φ *ᵥ θstar) (s, a) = if a = 0 then 2 else 1 := by
      fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Φ, θstar] <;> norm_num
    have hval (s₀ : Fin 2) : valueVec (Φ *ᵥ θstar) s₀ = 2 := le_antisymm
      ((valueVec_le_iff _ (fun _ ↦ 2)).mpr (fun _ a ↦ by rw [hq]; split_ifs <;> norm_num) s₀)
      (by simp [hq])
    have hPsum (s₀ a₀ : Fin 2) : ∑ s' : Fin 2, (P s₀ a₀ s').toReal = 1 := by
      simpa using stateTransitionMat_row_sum P (s₀, a₀)
    ext ⟨s, a⟩; rw [bellmanOptOp_apply, expectedReward_apply]
    simp_rw [hval, ← Finset.sum_mul, hPsum s a, one_mul, hq]
    fin_cases a <;> simp [r, hPsum]; norm_num
  have hfix : Φ *ᵥ θstar = weightedProj Φ d *ᵥ bellmanOptOp P r (1 / 2) (Φ *ᵥ θstar) := by
    rw [hbell, weightedProj_mulVec_mul hΦ hd θstar]
  obtain ⟨Uc, hUtU, hUtc, hUUt⟩ := exists_orthonormalComplement_vec (c_ne_zero hc)
  let k0 : Fin (Fintype.card (Fin 2) - 1) := ⟨0, by decide⟩
  have huniq (i : Fin (Fintype.card (Fin 2) - 1)) : i = k0 :=
    Fin.ext (by have := i.isLt; simp at this; omega)
  have hUc0 : Uc 0 k0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c] using congrFun hUtc k0
  have hUc1sq : Uc 1 k0 * Uc 1 k0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hUc0] using congrFun (congrFun hUtU k0) k0
  have hproj_norm (π : Fin 2 → Fin 2) :
      Matrix.l2OpNorm (projStdPQVIDetStep Uc Φ d P (1 / 2) 1 π) ≤ 1 / 10 := by
    have hstep_entry : stdPQVIDetStep Φ d P (1 / 2) 1 π 1 1 = (1 / 8 : ℝ) *
        ∑ sa : Fin 2 × Fin 2, Φ sa 1 *
          ∑ s' : Fin 2, (P sa.1 sa.2 s').toReal * Φ (s', π s') 1 := by
      rw [stdPQVIDetStep_eq, hgram_inv]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sub_self, zero_mul,
        zero_add, Matrix.one_mul, one_mul]
      rw [show Φᵀ * Matrix.diagonal d * stateTransitionMat P * detPolicySelectorMat π * Φ =
          (Φᵀ * Matrix.diagonal d) * (stateTransitionMat P * (detPolicySelectorMat π * Φ)) by
        simp only [Matrix.mul_assoc], Matrix.mul_apply]
      have hL (sa : Fin 2 × Fin 2) : (Φᵀ * Matrix.diagonal d) 1 sa = (1 / 4 : ℝ) * Φ sa 1 := by
        simp [Matrix.mul_apply, Matrix.diagonal_apply, d, mul_comm]
      have hR (sa : Fin 2 × Fin 2) :
          (stateTransitionMat P * (detPolicySelectorMat π * Φ)) sa 1 =
            ∑ s' : Fin 2, (P sa.1 sa.2 s').toReal * Φ (s', π s') 1 := by
        simp only [Matrix.mul_apply, stateTransitionMat_apply]
        exact Finset.sum_congr rfl fun s' _ ↦ congrArg _ (by simp)
      simp_rw [hL, hR, mul_assoc, ← Finset.mul_sum]; ring
    have habs : |projStdPQVIDetStep Uc Φ d P (1 / 2) 1 π k0 k0| ≤ 1 / 10 := by
      rw [show projStdPQVIDetStep Uc Φ d P (1 / 2) 1 π k0 k0 =
          stdPQVIDetStep Φ d P (1 / 2) 1 π 1 1 by
        simp only [projStdPQVIDetStep_eq, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, hUc0, zero_mul, mul_zero, zero_add]
        rw [mul_assoc, mul_comm _ (Uc 1 k0), ← mul_assoc _ (Uc 1 k0), hUc1sq, one_mul],
        hstep_entry]
      generalize h0 : π 0 = a₀; generalize h1 : π 1 = a₁
      fin_cases a₀ <;> fin_cases a₁ <;>
        simp [Fintype.sum_prod_type, Fin.sum_univ_two, Φ, P, h0, h1] <;> norm_num
    have hlinf : ‖projStdPQVIDetStep Uc Φ d P (1 / 2) 1 π‖ ≤ 1 / 10 := by
      rw [Matrix.linfty_opNorm_def]
      refine NNReal.coe_le_coe.mpr (Finset.sup_le (a := (⟨1 / 10, by norm_num⟩ : ℝ≥0))
        fun i _ ↦ NNReal.coe_le_coe.mp (by
          rw [NNReal.coe_sum, huniq i, Finset.sum_eq_single k0
            (fun j _ hj ↦ (hj (huniq j)).elim) (by simp), coe_nnNorm, Real.norm_eq_abs]
          change _ ≤ (1 / 10 : ℝ); exact habs))
    exact (Matrix.l2OpNorm_le_sqrt_card_mul_linftyOpNorm _).trans (by simpa using hlinf)
  have hproj_jsr : Matrix.jointSpectralRadius (projStdPQVIFamily Uc Φ d P (1 / 2) 1) ≤ 1 / 10 :=
    Matrix.jointSpectralRadius_le_of_l2OpNorm_le (by norm_num) fun A hA ↦
      let ⟨π, hπ⟩ := (mem_projStdPQVIFamily_iff Uc Φ d P (1 / 2) 1 A).mp hA
      hπ ▸ hproj_norm π
  have hstd_jsr : Matrix.jointSpectralRadius (stdPQVIFamily Φ d P (1 / 2) 1) = 1 / 2 := by
    rw [jointSpectralRadius_stdPQVIFamily_eq_max hΦ hd hc hUtU hUtc hUUt P
      (by norm_num) le_rfl (by norm_num) (by norm_num), max_eq_left
      (hproj_jsr.trans (by norm_num))]; norm_num
  have hgap : Matrix.jointSpectralRadius (projStdPQVIFamily Uc Φ d P (1 / 2) 1) <
      Matrix.jointSpectralRadius (stdPQVIFamily Φ d P (1 / 2) 1) := by linarith
  obtain ⟨η₀, hη₀_pos, himp⟩ := exists_linearFA_jsr_improvement hΦ hd hc hUtU hUtc hUUt P
    (by norm_num) le_rfl (by norm_num) (by norm_num) hgap
  exact ⟨hΦ, hd, hc, hfix, Uc, hUtU, hUtc, hUUt, hproj_jsr, hstd_jsr, hgap, η₀, hη₀_pos,
    fun η hη₀ hη₁ ↦ let ⟨h1, h2, h3, htraj⟩ := himp η hη₀ hη₁
      ⟨h1, h2, h3, fun θ hθ ↦ (htraj r θstar hfix θ hθ).2⟩⟩

end ConcreteWitnesses

end Papers.arxiv_2607_22627
