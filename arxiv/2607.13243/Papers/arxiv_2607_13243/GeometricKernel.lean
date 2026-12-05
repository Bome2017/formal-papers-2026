module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, Michael Y. Li,
   "MCMC Methods for Parameter Inference in Structurally Nonidentifiable Models",
   arXiv:2607.13243 (v1), https://arxiv.org/abs/2607.13243. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13243.GeometricProposal
public import PaperLib.NumericalAnalysis.TimeIntegration.TwoStageSplitting.Constrained
public import PaperLib.Probability.MonteCarlo.MetropolisHastings

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# RATTLE Teleportation, Composite Kernel, and Detailed Balance

Formalizes RATTLE teleportation (Algorithm 1), volume preservation and constrained symplecticity
of the `M`-step teleportation map `T_M`, the composite geometric proposal kernel `Q` (Equation
(11)),
Metropolis--Hastings acceptance probability and detailed balance (Lemma 3.1, Equations (12)–(13)),
and Algorithm 2.

## Main declarations
- `Papers.arxiv_2607_13243.IsRattleTeleportStep`,
  `Papers.arxiv_2607_13243.IsRattleTeleportNSteps`
- `Papers.arxiv_2607_13243.geoAcceptProb`,
  `Papers.arxiv_2607_13243.geoProposalKernel`,
  `Papers.arxiv_2607_13243.geoMCMCKernel`,
  `Papers.arxiv_2607_13243.lem_mhgeo_isReversible`,
  `Papers.arxiv_2607_13243.lem_mhgeo_invariant`
- `Papers.arxiv_2607_13243.iaGeometricProposalKernel`,
  `Papers.arxiv_2607_13243.iaGeometricMCMCKernel`
- `Papers.arxiv_2607_13243.map_withDensity_of_bijOn_abs_det_eq_one`,
  `Papers.arxiv_2607_13243.geoProposalKernel_eq_proposalDensityKernel`

## Source correspondence
- `Journal_of_Computational_and_Graphical_Statistics_template.tex`:
  Section 3.1 (Algorithm 1, Equation (11), Lemma 3.1, Equations (12)–(13)) and Algorithm 2.
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Function ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_2607_13243

/-! ### 3. RATTLE Teleportation -/

section RattleTeleportation

section RattleCore

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Single RATTLE teleportation step on `f x = c`. -/
def IsRattleTeleportStep (f : E → F) (c : F) (ε : ℝ) (z₀ z₁ : E × E) (μ₁ μ₂ : F) : Prop :=
  NumericalAnalysis.IsStandardRattleStep (ContinuousLinearMap.id ℝ E) (fun _ ↦ 0)
    (fun x ↦ f x - c) ε z₀ z₁ μ₁ μ₂

/-- Definitional unfolding of `IsRattleTeleportStep`. -/
theorem isRattleTeleportStep_def (f : E → F) (c : F) (ε : ℝ) (z₀ z₁ : E × E) (μ₁ μ₂ : F) :
    IsRattleTeleportStep f c ε z₀ z₁ μ₁ μ₂ =
      NumericalAnalysis.IsStandardRattleStep (ContinuousLinearMap.id ℝ E) (fun _ ↦ 0)
        (fun x ↦ f x - c) ε z₀ z₁ μ₁ μ₂ := by rfl

/-- Characterization of `IsRattleTeleportStep`. -/
@[simp, grind =]
theorem isRattleTeleportStep_iff {f : E → F} {c : F} {ε : ℝ} {z₀ z₁ : E × E} {μ₁ μ₂ : F} :
    IsRattleTeleportStep f c ε z₀ z₁ μ₁ μ₂ ↔
      NumericalAnalysis.IsStandardRattleStep (ContinuousLinearMap.id ℝ E) (fun _ ↦ 0)
        (fun x ↦ f x - c) ε z₀ z₁ μ₁ μ₂ := by exact Iff.rfl

/-- The output position of a RATTLE teleportation step lies on `f z₁.1 = c`. -/
theorem IsRattleTeleportStep.position_eq {f : E → F} {c : F} {ε : ℝ} {z₀ z₁ : E × E}
    {μ₁ μ₂ : F} (h : IsRattleTeleportStep f c ε z₀ z₁ μ₁ μ₂) :
    f z₁.1 = c := by
  rw [isRattleTeleportStep_iff, NumericalAnalysis.isStandardRattleStep_iff,
    NumericalAnalysis.isGeneralizedRattleStep_iff] at h
  exact sub_eq_zero.mp h.2.2.1

/-- The output velocity of a RATTLE teleportation step lies in `tangentSpace f z₁.1`. -/
theorem IsRattleTeleportStep.velocity_mem_tangentSpace {f : E → F} {c : F} {ε : ℝ}
    {z₀ z₁ : E × E} {μ₁ μ₂ : F} (h : IsRattleTeleportStep f c ε z₀ z₁ μ₁ μ₂) :
    z₁.2 ∈ tangentSpace f z₁.1 := by
  rw [isRattleTeleportStep_iff, NumericalAnalysis.isStandardRattleStep_iff,
    NumericalAnalysis.isGeneralizedRattleStep_iff] at h
  rw [mem_tangentSpace_iff, ← fderiv_sub_const c]; exact h.2.2.2

/-- Explicit normal-projection formula for Step 4 of `\label{alg:rattle}`. -/
theorem IsRattleTeleportStep.velocity_proj_eq [FiniteDimensional ℝ F] {f : E → F} {c : F}
    {ε : ℝ} {z₀ z₁ : E × E} {μ₁ μ₂ : F} (h : IsRattleTeleportStep f c ε z₀ z₁ μ₁ μ₂)
    (hsurj : Function.Surjective (fderiv ℝ f z₁.1)) :
    let p_mid := z₀.2 + (fderiv ℝ f z₀.1).adjoint μ₁
    z₁.2 = (ContinuousLinearMap.id ℝ E - normalProj f z₁.1) p_mid := by
  have htan : fderiv ℝ f z₁.1 z₁.2 = 0 :=
    mem_tangentSpace_iff.mp h.velocity_mem_tangentSpace
  rw [isRattleTeleportStep_iff, NumericalAnalysis.isStandardRattleStep_iff,
    NumericalAnalysis.isGeneralizedRattleStep_iff] at h
  dsimp only at h ⊢
  simp only [fderiv_sub_const, smul_zero, sub_zero, ContinuousLinearMap.id_apply] at h
  rcases h with ⟨_, hp₁, _, _⟩
  let J₁ := fderiv ℝ f z₁.1; let G₁ := J₁.comp J₁.adjoint
  have hmul : (Ring.inverse G₁).comp G₁ = ContinuousLinearMap.id ℝ F :=
    Ring.inverse_mul_cancel G₁ (isUnit_fderiv_comp_adjoint hsurj)
  have hJ₁_eq : J₁ (z₀.2 + (fderiv ℝ f z₀.1).adjoint μ₁) + G₁ μ₂ = 0 := by
    calc J₁ (z₀.2 + (fderiv ℝ f z₀.1).adjoint μ₁) + G₁ μ₂
        = J₁ (z₀.2 + (fderiv ℝ f z₀.1).adjoint μ₁ + J₁.adjoint μ₂) := (map_add J₁ _ _).symm
      _ = J₁ z₁.2 := by rw [hp₁]
      _ = 0 := htan
  have hGμ : (Ring.inverse G₁) (G₁ μ₂) = μ₂ := by
    rw [← ContinuousLinearMap.comp_apply, hmul, ContinuousLinearMap.id_apply]
  have hμ₂ : μ₂ = -(Ring.inverse G₁) (J₁ (z₀.2 + (fderiv ℝ f z₀.1).adjoint μ₁)) := by
    have h1 := congrArg (fun y ↦ Ring.inverse G₁ y) hJ₁_eq
    rw [map_add, hGμ, map_zero] at h1
    exact eq_neg_of_add_eq_zero_right h1
  rw [hp₁, hμ₂, _root_.sub_apply, ContinuousLinearMap.id_apply, normalProj_apply, map_neg,
    ← sub_eq_add_neg]

/-- Velocity-flip time-reversibility of a single RATTLE teleportation step. -/
theorem IsRattleTeleportStep.reverse_velFlip {f : E → F} {c : F} {ε : ℝ} {z₀ z₁ : E × E}
    {μ₁ μ₂ : F} (h : IsRattleTeleportStep f c ε z₀ z₁ μ₁ μ₂) (hc : f z₀.1 = c)
    (htan : z₀.2 ∈ tangentSpace f z₀.1) :
    IsRattleTeleportStep f c ε (z₁.1, -z₁.2) (z₀.1, -z₀.2) μ₂ μ₁ := by
  have hz₀ : NumericalAnalysis.IsConstrainedState (fun x ↦ f x - c)
      (ContinuousLinearMap.id ℝ E) z₀ := by
    rw [NumericalAnalysis.isConstrainedState_iff, sub_eq_zero, fderiv_sub_const,
      ContinuousLinearMap.id_apply]
    exact ⟨hc, mem_tangentSpace_iff.mp htan⟩
  rw [isRattleTeleportStep_iff] at h ⊢
  exact NumericalAnalysis.IsGeneralizedRattleStep.reverse_velFlip h hz₀

/-- Constrained symplecticity of a local differentiable RATTLE teleportation branch when `f` is
`C^2`. -/
theorem isRattleTeleportStep_symplectic {f : E → F} {c : F} {ε : ℝ} {Φ : E × E → E × E}
    {DΦ : (E × E) →L[ℝ] (E × E)} {M₁ M₂ : E × E → F} {DM₁ DM₂ : (E × E) →L[ℝ] F} {z₀ : E × E}
    (hf₀ : ContDiffAt ℝ 2 f z₀.1) (hf₁ : ContDiffAt ℝ 2 f (Φ z₀).1)
    (hΦ : HasFDerivAt Φ DΦ z₀) (hM₁ : HasFDerivAt M₁ DM₁ z₀) (hM₂ : HasFDerivAt M₂ DM₂ z₀)
    (hstep : ∀ᶠ z in 𝓝 z₀, IsRattleTeleportStep f c ε z (Φ z) (M₁ z) (M₂ z)) :
    NumericalAnalysis.IsConstrainedSymplecticAt (fun x ↦ f x - c) Φ z₀ :=
  NumericalAnalysis.isGeneralizedRattleStep_symplectic
    (Minv := ContinuousLinearMap.id ℝ E) (gradV := fun _ ↦ 0) (g := fun x ↦ f x - c)
    (fun _ _ ↦ rfl) ⟨0, hasFDerivAt_const 0 z₀.1, fun _ _ ↦ by simp⟩
    ⟨0, hasFDerivAt_const 0 (Φ z₀).1, fun _ _ ↦ by simp⟩
    (hf₀.sub contDiffAt_const) (hf₁.sub contDiffAt_const) hΦ hM₁ hM₂ hstep

/-- `M`-step RATTLE teleportation chain `(z₀ → z₁)` along `f x = c`. -/
def IsRattleTeleportNSteps (f : E → F) (c : F) (ε : ℝ) (M : ℕ) (z₀ z₁ : E × E) : Prop :=
  ∃ z : Fin (M + 1) → E × E, z 0 = z₀ ∧ z (Fin.last M) = z₁ ∧
    ∀ k : Fin M, ∃ μ₁ μ₂ : F, IsRattleTeleportStep f c ε (z k.castSucc) (z k.succ) μ₁ μ₂

/-- Definitional unfolding of `IsRattleTeleportNSteps`. -/
theorem isRattleTeleportNSteps_def (f : E → F) (c : F) (ε : ℝ) (M : ℕ) (z₀ z₁ : E × E) :
    IsRattleTeleportNSteps f c ε M z₀ z₁ = (∃ z : Fin (M + 1) → E × E, z 0 = z₀ ∧
      z (Fin.last M) = z₁ ∧ ∀ k : Fin M, ∃ μ₁ μ₂ : F,
        IsRattleTeleportStep f c ε (z k.castSucc) (z k.succ) μ₁ μ₂) := by rfl

/-- Characterization of `IsRattleTeleportNSteps`. -/
@[simp, grind =]
theorem isRattleTeleportNSteps_iff {f : E → F} {c : F} {ε : ℝ} {M : ℕ} {z₀ z₁ : E × E} :
    IsRattleTeleportNSteps f c ε M z₀ z₁ ↔ ∃ z : Fin (M + 1) → E × E, z 0 = z₀ ∧
      z (Fin.last M) = z₁ ∧ ∀ k : Fin M, ∃ μ₁ μ₂ : F,
        IsRattleTeleportStep f c ε (z k.castSucc) (z k.succ) μ₁ μ₂ := by exact Iff.rfl

/-- Zero-step teleportation is the identity relation. -/
theorem isRattleTeleportNSteps_zero_iff {f : E → F} {c : F} {ε : ℝ} {z₀ z₁ : E × E} :
    IsRattleTeleportNSteps f c ε 0 z₀ z₁ ↔ z₀ = z₁ :=
  ⟨fun ⟨_, h0, h1, _⟩ ↦ h0.symm.trans h1, fun h ↦ ⟨fun _ ↦ z₀, rfl, h, fun k ↦ Fin.elim0 k⟩⟩

/-- Velocity-flip time-reversibility of the `M`-step RATTLE teleportation chain. -/
theorem IsRattleTeleportNSteps.reverse_velFlip {f : E → F} {c : F} {ε : ℝ} {M : ℕ}
    {z₀ z₁ : E × E} (h : IsRattleTeleportNSteps f c ε M z₀ z₁) (hc : f z₀.1 = c)
    (htan : z₀.2 ∈ tangentSpace f z₀.1) :
    IsRattleTeleportNSteps f c ε M (z₁.1, -z₁.2) (z₀.1, -z₀.2) := by
  rcases h with ⟨z, hz0, hzM, hstep⟩
  have hcon : ∀ i : Fin (M + 1), f (z i).1 = c ∧ (z i).2 ∈ tangentSpace f (z i).1 := by
    intro i
    induction i using Fin.induction with
    | zero => simpa [hz0] using ⟨hc, mem_tangentSpace_iff.mp htan⟩
    | succ k _ =>
      obtain ⟨μ₁, μ₂, hk⟩ := hstep k
      exact ⟨hk.position_eq, hk.velocity_mem_tangentSpace⟩
  refine ⟨fun i ↦ ((z (Fin.rev i)).1, -(z (Fin.rev i)).2), by simp [hzM], by simp [hz0],
    fun k ↦ ?_⟩
  let j : Fin M := ⟨M - 1 - k.1, by omega⟩
  obtain ⟨μ₁, μ₂, hj⟩ := hstep j
  have hrev : Fin.rev k.castSucc = j.succ := by ext; simp [j]; omega
  have hrev' : Fin.rev k.succ = j.castSucc := by ext; simp [j]; omega
  dsimp only; rw [hrev, hrev']
  exact ⟨μ₂, μ₁, hj.reverse_velFlip (hcon j.castSucc).1 (hcon j.castSucc).2⟩

end RattleCore

/-- Symplecticity of `M`-fold iteration of a constrained-symplectic RATTLE map on `S`. -/
theorem isRattleTeleportNSteps_iterate_symplectic {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {c : F} {T : E × E → E × E} {S : Set (E × E)}
    (hS : ∀ z ∈ S,
      T z ∈ S ∧ NumericalAnalysis.IsConstrainedSymplecticAt (fun x ↦ f x - c) T z)
    (M : ℕ) {z₀ : E × E} (hz₀ : z₀ ∈ S) :
    T^[M] z₀ ∈ S ∧ NumericalAnalysis.IsConstrainedSymplecticAt (fun x ↦ f x - c) (T^[M]) z₀ :=
  NumericalAnalysis.IsConstrainedSymplecticAt.iterate_on hS M hz₀

/-- Volume preservation of `M`-fold iteration (`|\det DT_M| = \prod |\det DT(T^k)| = 1`). -/
theorem abs_det_fderiv_iterate_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → E} {M : ℕ} {x : E}
    (hdiff : ∀ k < M, DifferentiableAt ℝ T (T^[k] x))
    (hdet : ∀ k < M, |LinearMap.det (fderiv ℝ T (T^[k] x)).toLinearMap| = 1) :
    |LinearMap.det (fderiv ℝ (T^[M]) x).toLinearMap| = 1 := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hdiff_m : ∀ k ≤ m, DifferentiableAt ℝ (T^[k]) x := by
      intro k hk
      induction k with
      | zero => exact differentiableAt_id
      | succ j ihj =>
        have hcompj : T^[j + 1] = T ∘ T^[j] := funext (Function.iterate_succ_apply' T j)
        rw [hcompj]
        exact (hdiff j (by omega)).comp x (ihj (by omega))
    have hcomp : T^[m + 1] = T ∘ T^[m] := funext (Function.iterate_succ_apply' T m)
    rw [hcomp, fderiv_comp x (hdiff m (Nat.lt_succ_self m)) (hdiff_m m le_rfl)]
    change |LinearMap.det ((fderiv ℝ T (T^[m] x)).toLinearMap.comp
      (fderiv ℝ (T^[m]) x).toLinearMap)| = 1
    rw [LinearMap.det_comp, abs_mul, hdet m (Nat.lt_succ_self m), one_mul]
    exact ih (fun k hk ↦ hdiff k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hdet k (Nat.lt_succ_of_lt hk))

end RattleTeleportation

/-! ### 4. Composite Kernel `Q`, Detailed Balance, `alg:IAGMCMC` -/

section CompositeKernelDetailedBalance

/-- Repaired geometric Metropolis--Hastings acceptance probability:
`1 \wedge (\pi(\theta') q_P(T_M^{-1}(\theta) \mid \theta')) /
(\pi(\theta) q_P(T_M^{-1}(\theta') \mid \theta))`. -/
def geoAcceptProb {E : Type*} (π : E → ℝ) (q_P : E → E → ℝ) (T_inv : E → E) (θ θ' : E) :
    ℝ≥0∞ :=
  mhAcceptProb (fun x ↦ ENNReal.ofReal (π x)) (fun a b ↦ ENNReal.ofReal (q_P a (T_inv b))) θ θ'

/-- Definitional unfolding of `geoAcceptProb`. -/
theorem geoAcceptProb_def {E : Type*} (π : E → ℝ) (q_P : E → E → ℝ) (T_inv : E → E)
    (θ θ' : E) :
    geoAcceptProb π q_P T_inv θ θ' = mhAcceptProb (fun x ↦ ENNReal.ofReal (π x))
      (fun a b ↦ ENNReal.ofReal (q_P a (T_inv b))) θ θ' := by rfl

/-- Pointwise evaluation of `geoAcceptProb`. -/
@[simp, grind =]
theorem geoAcceptProb_apply {E : Type*} (π : E → ℝ) (q_P : E → E → ℝ) (T_inv : E → E)
    (θ θ' : E) :
    geoAcceptProb π q_P T_inv θ θ' = mhAcceptProb (fun x ↦ ENNReal.ofReal (π x))
      (fun a b ↦ ENNReal.ofReal (q_P a (T_inv b))) θ θ' := by rfl

/-- Real-valued formula for `geoAcceptProb` matching the proof of `\label{lem:mhgeo}`. -/
theorem geoAcceptProb_toReal_eq {E : Type*} {π : E → ℝ} {q_P : E → E → ℝ} {T_inv : E → E}
    {θ θ' : E} (hπθ : 0 < π θ) (hπθ' : 0 ≤ π θ') (hq_fwd : 0 < q_P θ (T_inv θ'))
    (hq_rev : 0 ≤ q_P θ' (T_inv θ)) :
    (geoAcceptProb π q_P T_inv θ θ').toReal =
      min 1 ((π θ' * q_P θ' (T_inv θ)) / (π θ * q_P θ (T_inv θ'))) := by
  rw [geoAcceptProb_apply, mhAcceptProb_ofReal_toReal hπθ.le hπθ' hq_fwd.le hq_rev]
  simp [ne_of_gt (mul_pos hπθ hq_fwd)]

section KernelAndBalance

variable {E : Type*} [MeasurableSpace E]

/-- Composite geometric proposal kernel `Q(\theta, d\theta') = P(\theta, T_M^{-1}(d\theta'))`
(`\eqref{eq:Q}`). -/
def geoProposalKernel (P : Kernel E E) (T_M : E → E) : Kernel E E := P.map T_M

/-- Definitional unfolding of `geoProposalKernel`. -/
theorem geoProposalKernel_def (P : Kernel E E) (T_M : E → E) :
    geoProposalKernel P T_M = P.map T_M := by rfl

/-- Pointwise evaluation of `geoProposalKernel` as a pushforward measure. -/
@[simp, grind =]
theorem geoProposalKernel_apply (P : Kernel E E) {T_M : E → E} (hT : Measurable T_M) (θ : E) :
    geoProposalKernel P T_M θ = Measure.map T_M (P θ) := Kernel.map_apply P hT θ

/-- Geometric Metropolis--Hastings Markov kernel `K` (`\eqref{eq:K}`). -/
def geoMCMCKernel (ν : Measure E) [SFinite ν] (π : E → ℝ) (q_P : E → E → ℝ)
    (T_inv : E → E) : Kernel E E :=
  mhKernel ν (fun x ↦ ENNReal.ofReal (π x)) (fun a b ↦ ENNReal.ofReal (q_P a (T_inv b)))

/-- Definitional unfolding of `geoMCMCKernel`. -/
theorem geoMCMCKernel_def (ν : Measure E) [SFinite ν] (π : E → ℝ) (q_P : E → E → ℝ)
    (T_inv : E → E) :
    geoMCMCKernel ν π q_P T_inv = mhKernel ν (fun x ↦ ENNReal.ofReal (π x))
      (fun a b ↦ ENNReal.ofReal (q_P a (T_inv b))) := by rfl

/-- Pointwise decomposition of `geoMCMCKernel` matching `\eqref{eq:K}`. -/
@[simp, grind =]
theorem geoMCMCKernel_apply (ν : Measure E) [SFinite ν] {π : E → ℝ} {q_P : E → E → ℝ}
    {T_inv : E → E} (hπ : Measurable π) (hq : Measurable (Function.uncurry q_P))
    (hT_inv : Measurable T_inv) (θ : E) :
    geoMCMCKernel ν π q_P T_inv θ =
      (ν.withDensity (fun θ' ↦ ENNReal.ofReal (q_P θ (T_inv θ')))).withDensity
          (geoAcceptProb π q_P T_inv θ) +
        acceptRejectRejectionProb
            (proposalDensityKernel ν (fun a b ↦ ENNReal.ofReal (q_P a (T_inv b))))
            (geoAcceptProb π q_P T_inv) θ • Measure.dirac θ := by
  have hq' : Measurable (Function.uncurry fun a b ↦ ENNReal.ofReal (q_P a (T_inv b))) :=
    ENNReal.measurable_ofReal.comp (hq.comp (measurable_fst.prodMk (hT_inv.comp measurable_snd)))
  exact mhKernel_apply ν (ENNReal.measurable_ofReal.comp hπ) hq'
    (fun _ _ ↦ ENNReal.ofReal_ne_top) θ

/-- **Lemma 3.1 (`\label{lem:mhgeo}`, detailed balance)**: `geoMCMCKernel` satisfies detailed
balance (`Kernel.IsReversible`) with respect to `\pi`. -/
theorem lem_mhgeo_isReversible (ν : Measure E) [SigmaFinite ν] {π : E → ℝ} {q_P : E → E → ℝ}
    {T_inv : E → E} (hπ : Measurable π) (hq : Measurable (Function.uncurry q_P))
    (hT_inv : Measurable T_inv) :
    (geoMCMCKernel ν π q_P T_inv).IsReversible (ν.withDensity fun x ↦ ENNReal.ofReal (π x)) := by
  have hq' : Measurable (Function.uncurry fun a b ↦ ENNReal.ofReal (q_P a (T_inv b))) :=
    ENNReal.measurable_ofReal.comp (hq.comp (measurable_fst.prodMk (hT_inv.comp measurable_snd)))
  exact isReversible_mhKernel ν (ENNReal.measurable_ofReal.comp hπ) hq'
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- **Lemma 3.1 (`\label{lem:mhgeo}`, stationarity)**: `geoMCMCKernel` preserves `\pi` when the
teleported proposal integrates to `1`. -/
theorem lem_mhgeo_invariant (ν : Measure E) [SigmaFinite ν] {π : E → ℝ} {q_P : E → E → ℝ}
    {T_inv : E → E} (hπ : Measurable π) (hq : Measurable (Function.uncurry q_P))
    (hT_inv : Measurable T_inv)
    (hprob : ∀ θ, ∫⁻ θ', ENNReal.ofReal (q_P θ (T_inv θ')) ∂ν = 1) :
    (geoMCMCKernel ν π q_P T_inv).Invariant (ν.withDensity fun x ↦ ENNReal.ofReal (π x)) := by
  have hq' : Measurable (Function.uncurry fun a b ↦ ENNReal.ofReal (q_P a (T_inv b))) :=
    ENNReal.measurable_ofReal.comp (hq.comp (measurable_fst.prodMk (hT_inv.comp measurable_snd)))
  exact invariant_mhKernel ν (ENNReal.measurable_ofReal.comp hπ) hq'
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top) hprob

/-- Proposal kernel for `\label{alg:IAGMCMC}` (`P \circ T_M`). -/
def iaGeometricProposalKernel (ν : Measure E) [SFinite ν] (q_P : E → E → ℝ) (T_M : E → E) :
    Kernel E E :=
  proposalDensityKernel ν (fun θ θ' ↦ ENNReal.ofReal (q_P (T_M θ) θ'))

/-- Definitional unfolding of `iaGeometricProposalKernel`. -/
theorem iaGeometricProposalKernel_def (ν : Measure E) [SFinite ν] (q_P : E → E → ℝ)
    (T_M : E → E) :
    iaGeometricProposalKernel ν q_P T_M =
      proposalDensityKernel ν (fun θ θ' ↦ ENNReal.ofReal (q_P (T_M θ) θ')) := by rfl

/-- Pointwise evaluation of `iaGeometricProposalKernel` equals `P(T_M(\theta), \cdot)`. -/
@[simp, grind =]
theorem iaGeometricProposalKernel_apply (ν : Measure E) [SFinite ν] {q_P : E → E → ℝ}
    {T_M : E → E} (hq : Measurable (Function.uncurry q_P)) (hT : Measurable T_M) (θ : E) :
    iaGeometricProposalKernel ν q_P T_M θ =
      proposalDensityKernel ν (fun a b ↦ ENNReal.ofReal (q_P a b)) (T_M θ) := by
  have hm1 : Measurable (Function.uncurry fun a b ↦ ENNReal.ofReal (q_P (T_M a) b)) :=
    ENNReal.measurable_ofReal.comp (hq.comp ((hT.comp measurable_fst).prodMk measurable_snd))
  have hm2 : Measurable (Function.uncurry fun a b ↦ ENNReal.ofReal (q_P a b)) :=
    ENNReal.measurable_ofReal.comp hq
  rw [iaGeometricProposalKernel_def, proposalDensityKernel_apply ν hm1 θ,
    proposalDensityKernel_apply ν hm2 (T_M θ)]

/-- Metropolis--Hastings kernel for `\label{alg:IAGMCMC}` (`P \circ T_M`). -/
def iaGeometricMCMCKernel (ν : Measure E) [SFinite ν] (π : E → ℝ) (q_P : E → E → ℝ)
    (T_M : E → E) : Kernel E E :=
  mhKernel ν (fun x ↦ ENNReal.ofReal (π x)) (fun a b ↦ ENNReal.ofReal (q_P (T_M a) b))

/-- Definitional unfolding of `iaGeometricMCMCKernel`. -/
theorem iaGeometricMCMCKernel_def (ν : Measure E) [SFinite ν] (π : E → ℝ) (q_P : E → E → ℝ)
    (T_M : E → E) :
    iaGeometricMCMCKernel ν π q_P T_M =
      mhKernel ν (fun x ↦ ENNReal.ofReal (π x)) (fun a b ↦ ENNReal.ofReal (q_P (T_M a) b)) := by
  rfl

/-- Reversibility and stationarity of `iaGeometricMCMCKernel`. -/
theorem iaGeometricMCMCKernel_isReversible_and_invariant (ν : Measure E) [SigmaFinite ν]
    {π : E → ℝ} {q_P : E → E → ℝ} {T_M : E → E} (hπ : Measurable π)
    (hq : Measurable (Function.uncurry q_P)) (hT : Measurable T_M)
    (hprob : ∀ θ, ∫⁻ θ', ENNReal.ofReal (q_P (T_M θ) θ') ∂ν = 1) :
    (iaGeometricMCMCKernel ν π q_P T_M).IsReversible
        (ν.withDensity fun x ↦ ENNReal.ofReal (π x)) ∧
      (iaGeometricMCMCKernel ν π q_P T_M).Invariant
        (ν.withDensity fun x ↦ ENNReal.ofReal (π x)) := by
  have hq_comp : Measurable (Function.uncurry fun a b ↦ ENNReal.ofReal (q_P (T_M a) b)) :=
    ENNReal.measurable_ofReal.comp (hq.comp ((hT.comp measurable_fst).prodMk measurable_snd))
  exact ⟨isReversible_mhKernel ν (ENNReal.measurable_ofReal.comp hπ) hq_comp
      (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top),
    invariant_mhKernel ν (ENNReal.measurable_ofReal.comp hπ) hq_comp
      (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top) hprob⟩

end KernelAndBalance

section ChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Change-of-variables density formula for a volume-preserving bijection `T_M` on `s`. -/
theorem map_withDensity_of_bijOn_abs_det_eq_one {s : Set E} (hs : MeasurableSet s)
    (q : E → ℝ≥0∞) {T_M T_inv : E → E} {DT : E → E →L[ℝ] E} (hT_meas : Measurable T_M)
    (hbij : Set.BijOn T_M s s) (hinvL : ∀ x ∈ s, T_inv (T_M x) = x)
    (hinvR : ∀ x ∈ s, T_M (T_inv x) = x) (hdiff : ∀ x ∈ s, HasFDerivWithinAt T_M (DT x) s x)
    (hdet : ∀ x ∈ s, |LinearMap.det (DT x).toLinearMap| = 1) :
    Measure.map T_M ((volume.restrict s).withDensity q) =
      (volume.restrict s).withDensity (fun θ' ↦ q (T_inv θ')) := by
  ext A hA
  have hB_meas : MeasurableSet (s ∩ T_M ⁻¹' A) := hs.inter (hT_meas hA)
  have himg : T_M '' (s ∩ T_M ⁻¹' A) = s ∩ A := by
    ext y; constructor
    · rintro ⟨x, ⟨hxs, hxA⟩, rfl⟩; exact ⟨hbij.mapsTo hxs, hxA⟩
    · rintro ⟨hys, hyA⟩
      obtain ⟨x, hxs, hxy⟩ := hbij.surjOn hys
      exact ⟨T_inv y, ⟨by simpa [← hxy, hinvL x hxs] using hxs,
        by simpa [hinvR y hys] using hyA⟩, hinvR y hys⟩
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB_meas
    (fun x hx ↦ (hdiff x hx.1).mono Set.inter_subset_left)
    (hbij.injOn.mono Set.inter_subset_left) (fun y ↦ q (T_inv y))
  rw [himg] at hcov
  have hrhs : (∫⁻ x in s ∩ T_M ⁻¹' A, ENNReal.ofReal |(DT x).det| * q (T_inv (T_M x)) ∂volume) =
      ∫⁻ x in s ∩ T_M ⁻¹' A, q x ∂volume := by
    refine setLIntegral_congr_fun hB_meas fun x hx ↦ ?_
    have hdetx : |(DT x).det| = 1 := by simpa [ContinuousLinearMap.det] using hdet x hx.1
    rw [hdetx, ENNReal.ofReal_one, one_mul, hinvL x hx.1]
  rw [Measure.map_apply hT_meas hA, withDensity_apply _ (hT_meas hA), withDensity_apply _ hA,
    Measure.restrict_restrict (hT_meas hA), Measure.restrict_restrict hA,
    Set.inter_comm (T_M ⁻¹' A) s, Set.inter_comm A s]
  exact (hcov.trans hrhs).symm

/-- Global pushforward density identity for `geoProposalKernel` (`\eqref{eq:Q}`). -/
theorem geoProposalKernel_eq_proposalDensityKernel {q_P : E → E → ℝ}
    (hq_meas : Measurable (Function.uncurry q_P)) {T_M T_inv : E → E} {DT : E → E →L[ℝ] E}
    (hT_meas : Measurable T_M) (hbij : Function.Bijective T_M)
    (hinvL : ∀ x, T_inv (T_M x) = x) (hinvR : ∀ x, T_M (T_inv x) = x)
    (hdiff : ∀ x, HasFDerivAt T_M (DT x) x)
    (hdet : ∀ x, |LinearMap.det (DT x).toLinearMap| = 1) :
    geoProposalKernel
        (proposalDensityKernel volume (fun a b ↦ ENNReal.ofReal (q_P a b))) T_M =
      proposalDensityKernel volume (fun θ θ' ↦ ENNReal.ofReal (q_P θ (T_inv θ'))) := by
  have hT_inv_meas : Measurable T_inv := fun s hs ↦ by
    have hpre : T_inv ⁻¹' s = T_M '' s := by
      ext y; exact ⟨fun hy ↦ ⟨T_inv y, hy, hinvR y⟩,
        fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy, hinvL x] using hx⟩
    rw [hpre]
    exact measurable_image_of_fderivWithin hs (fun x _ ↦ (hdiff x).hasFDerivWithinAt)
      hbij.injective.injOn
  have hm1 : Measurable (Function.uncurry fun a b ↦ ENNReal.ofReal (q_P a b)) :=
    ENNReal.measurable_ofReal.comp hq_meas
  have hm2 : Measurable (Function.uncurry fun θ θ' ↦ ENNReal.ofReal (q_P θ (T_inv θ'))) :=
    ENNReal.measurable_ofReal.comp
      (hq_meas.comp (measurable_fst.prodMk (hT_inv_meas.comp measurable_snd)))
  ext θ s hs
  rw [geoProposalKernel_apply _ hT_meas θ, proposalDensityKernel_apply _ hm1,
    proposalDensityKernel_apply _ hm2]
  have heq := map_withDensity_of_bijOn_abs_det_eq_one MeasurableSet.univ
    (fun t ↦ ENNReal.ofReal (q_P θ t)) hT_meas
    ⟨fun _ _ ↦ trivial, hbij.injective.injOn, fun y _ ↦ ⟨T_inv y, trivial, hinvR y⟩⟩
    (fun x _ ↦ hinvL x) (fun x _ ↦ hinvR x) (fun x _ ↦ (hdiff x).hasFDerivWithinAt)
    (fun x _ ↦ hdet x)
  rw [Measure.restrict_univ] at heq; rw [heq]

end ChangeOfVariables

end CompositeKernelDetailedBalance

end Papers.arxiv_2607_13243
