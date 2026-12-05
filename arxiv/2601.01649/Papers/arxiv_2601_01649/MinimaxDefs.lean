module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vangapally, Wenhan Wu, Chen Chen,
   Zhishuai Guo, "Communication-Efficient Federated AUC Maximization with Cyclic Client
   Participation", arXiv:2601.01649, https://arxiv.org/abs/2601.01649. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2601_01649.ConvexTools
public import Papers.arxiv_2601_01649.ProbabilityTools
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Federated Minimax AUC Problem, OSFM, and CyCp-Minimax Definitions

This module formalizes the federated minimax optimization problem (Section 4, `main.tex:733-840`),
Assumption 1 (`ass:minimax`, `main.tex:784-796`), Algorithm 1 (`alg:minimax_one_stage`: One Stage
Federated Minimax, OSFM), Algorithm 2 (`alg:minimax_outer`: CyCp-Minimax), and the virtual anchor
sequences (`main.tex:865-872, 1583-1590`) used to decouple cyclic inter-group randomness.

## Main definitions

* `Papers.arxiv_2601_01649.FederatedMinimaxObj`: federated minimax objective across `K` groups
  of `G₀` clients, sampling `M` clients per active group without replacement.
* `Papers.arxiv_2601_01649.MinimaxAssumptions`: Assumption 1 (`ass:minimax`).
* `Papers.arxiv_2601_01649.IntraGroupHeterogeneity`: within-group client gradient deviation
  bound `D_in` (governing the finite-population sampling term when `M < G₀`).
* `Papers.arxiv_2601_01649.osfmLocalIter`, `osfmGroupRound`, `osfmEpochStep`,
  `osfmEpochIter`, `osfmAvgOutput`, `osfmOutputPMF`: Algorithm 1 (OSFM).
* `Papers.arxiv_2601_01649.cycpMinimaxPMF`: Algorithm 2 (CyCp-Minimax).
* `Papers.arxiv_2601_01649.FederatedMinimaxObj.minimaxGap`: stage duality gap
  (`main.tex:1268-1269`).
-/

public section

namespace Papers.arxiv_2601_01649

open scoped BigOperators RealInnerProductSpace
open Cslib.Probability.PMF

section ProblemDefs

/-- Data of a federated minimax optimization problem (`main.tex:753-763`) with `K` client groups,
`G₀` clients per group (total `N = K * G₀`), `M` participating clients per round, finite sample
space `Z`, local data distributions `localDist k m`, and sample-level minimax objectives
`sampleObj k m v α z`. -/
structure FederatedMinimaxObj (V Z : Type*) [Fintype Z] where
  /-- Number of cyclic client groups `K`. -/
  K : ℕ
  /-- Number of clients per group `G₀ = N / K`. -/
  G₀ : ℕ
  /-- Number of clients sampled without replacement per group per round `M`. -/
  M : ℕ
  /-- Local data distribution `ℙ_{k,m}` on client `m` of group `k`. -/
  localDist : Fin K → Fin G₀ → PMF Z
  /-- Sample-level minimax objective `F_{k,m}(v, α; z)`. -/
  sampleObj : Fin K → Fin G₀ → V → ℝ → Z → ℝ

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [Fintype Z]

namespace FederatedMinimaxObj

/-- Local client objective `f_{k,m}(v, α) = 𝔼_{z ~ ℙ_{k,m}}[F_{k,m}(v, α; z)]`
(`main.tex:756`). -/
noncomputable def clientObj (P : FederatedMinimaxObj V Z) (k : Fin P.K) (m : Fin P.G₀)
    (v : V) (α : ℝ) : ℝ :=
  pmfExp (P.localDist k m) (fun z => P.sampleObj k m v α z)

/-- Group objective `f_k(v, α) = G₀⁻¹ ∑_{m} f_{k,m}(v, α)`. -/
noncomputable def groupObj (P : FederatedMinimaxObj V Z) (k : Fin P.K) (v : V) (α : ℝ) : ℝ :=
  ((P.G₀ : ℝ)⁻¹) * ∑ m : Fin P.G₀, P.clientObj k m v α

/-- Global federated minimax objective `f(v, α) = K⁻¹ ∑_k G₀⁻¹ ∑_m f_{k,m}(v, α)`
(`main.tex:753`). -/
noncomputable def globalObj (P : FederatedMinimaxObj V Z) (v : V) (α : ℝ) : ℝ :=
  ((P.K : ℝ)⁻¹) * ∑ k : Fin P.K, P.groupObj k v α

/-- Stage-regularized sample objective `F^s_{k,m}(v, α; z) = F_{k,m}(v, α; z) + (γ/2) ‖v - c‖²`
(`main.tex:779`). -/
noncomputable def stageSampleObj (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (k : Fin P.K) (m : Fin P.G₀) (v : V) (α : ℝ) (z : Z) : ℝ :=
  P.sampleObj k m v α z + (γ / 2) * ‖v - center‖ ^ 2

/-- Stage-regularized client objective `f^s_{k,m}(v, α)`. -/
noncomputable def stageClientObj (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (k : Fin P.K) (m : Fin P.G₀) (v : V) (α : ℝ) : ℝ :=
  P.clientObj k m v α + (γ / 2) * ‖v - center‖ ^ 2

/-- Stage-regularized group objective `f^s_k(v, α)`. -/
noncomputable def stageGroupObj (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (k : Fin P.K) (v : V) (α : ℝ) : ℝ :=
  P.groupObj k v α + (γ / 2) * ‖v - center‖ ^ 2

/-- Stage-regularized global objective `f^s(v, α) = f(v, α) + (γ/2) ‖v - c‖²`
(`main.tex:778`). -/
noncomputable def stageGlobalObj (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (v : V) (α : ℝ) : ℝ :=
  P.globalObj v α + (γ / 2) * ‖v - center‖ ^ 2

/-- Primal envelope `φ(v) = sup_α f(v, α)` (`main.tex:776`). -/
noncomputable def phi (P : FederatedMinimaxObj V Z) (v : V) : ℝ :=
  ⨆ α : ℝ, P.globalObj v α

/-- Stage-regularized primal envelope `φ_s(v) = φ(v) + (γ/2) ‖v - c‖²` (`main.tex:777`). -/
noncomputable def stagePhi (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ) (v : V) : ℝ :=
  P.phi v + (γ / 2) * ‖v - center‖ ^ 2

/-- Sample primal gradient `∇_v F_{k,m}(v, α; z)`. -/
noncomputable def sampleGradV (P : FederatedMinimaxObj V Z) (k : Fin P.K) (m : Fin P.G₀)
    (v : V) (α : ℝ) (z : Z) : V :=
  gradient (fun u => P.sampleObj k m u α z) v

/-- Sample dual derivative `∇_α F_{k,m}(v, α; z)`. -/
noncomputable def sampleGradAlpha (P : FederatedMinimaxObj V Z) (k : Fin P.K) (m : Fin P.G₀)
    (v : V) (α : ℝ) (z : Z) : ℝ :=
  gradient (fun a => P.sampleObj k m v a z) α

/-- Stage sample primal gradient `∇_v F^s_{k,m}(v, α; z)`. -/
noncomputable def stageSampleGradV (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (k : Fin P.K) (m : Fin P.G₀) (v : V) (α : ℝ) (z : Z) : V :=
  gradient (fun u => P.stageSampleObj center γ k m u α z) v

/-- Stage sample dual derivative `∇_α F^s_{k,m}(v, α; z)`. -/
noncomputable def stageSampleGradAlpha (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (k : Fin P.K) (m : Fin P.G₀) (v : V) (α : ℝ) (z : Z) : ℝ :=
  gradient (fun a => P.stageSampleObj center γ k m v a z) α

/-- Client primal gradient `∇_v f_{k,m}(v, α)`. -/
noncomputable def clientGradV (P : FederatedMinimaxObj V Z) (k : Fin P.K) (m : Fin P.G₀)
    (v : V) (α : ℝ) : V :=
  gradient (fun u => P.clientObj k m u α) v

/-- Client dual derivative `∇_α f_{k,m}(v, α)`. -/
noncomputable def clientGradAlpha (P : FederatedMinimaxObj V Z) (k : Fin P.K) (m : Fin P.G₀)
    (v : V) (α : ℝ) : ℝ :=
  gradient (fun a => P.clientObj k m v a) α

/-- Stage client primal gradient `∇_v f^s_{k,m}(v, α)`. -/
noncomputable def stageClientGradV (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (k : Fin P.K) (m : Fin P.G₀) (v : V) (α : ℝ) : V :=
  gradient (fun u => P.stageClientObj center γ k m u α) v

/-- Stage client dual derivative `∇_α f^s_{k,m}(v, α)`. -/
noncomputable def stageClientGradAlpha (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (k : Fin P.K) (m : Fin P.G₀) (v : V) (α : ℝ) : ℝ :=
  gradient (fun a => P.stageClientObj center γ k m v a) α

/-- Stage group primal gradient `∇_v f^s_k(v, α)`. -/
noncomputable def stageGroupGradV (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (k : Fin P.K) (v : V) (α : ℝ) : V :=
  gradient (fun u => P.stageGroupObj center γ k u α) v

/-- Stage group dual derivative `∇_α f^s_k(v, α)`. -/
noncomputable def stageGroupGradAlpha (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (k : Fin P.K) (v : V) (α : ℝ) : ℝ :=
  gradient (fun a => P.stageGroupObj center γ k v a) α

/-- Stage global primal gradient `∇_v f^s(v, α)`. -/
noncomputable def stageGlobalGradV (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (v : V) (α : ℝ) : V :=
  gradient (fun u => P.stageGlobalObj center γ u α) v

/-- Stage global dual derivative `∇_α f^s(v, α)`. -/
noncomputable def stageGlobalGradAlpha (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (v : V) (α : ℝ) : ℝ :=
  gradient (fun a => P.stageGlobalObj center γ v a) α

/-- Stage duality gap `Gap_f(v, α) = sup_{α'} f(v, α') - inf_{v'} f(v', α)`
(`main.tex:1268-1269`). -/
noncomputable def minimaxGap (f : V → ℝ → ℝ) (v : V) (α : ℝ) : ℝ :=
  (⨆ α' : ℝ, f v α') - (⨅ v' : V, f v' α)

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- When a dual maximizer `αHat` and primal minimizer `vHat` exist, `minimaxGap` equals the exact
difference `f v αHat - f vHat α`. -/
theorem minimaxGap_eq_of_extr {f : V → ℝ → ℝ} {v vHat : V} {α αHat : ℝ}
    (hα : IsMaxOn (f v) Set.univ αHat) (hv : IsMinOn (fun v' => f v' α) Set.univ vHat) :
    minimaxGap f v α = f v αHat - f vHat α := by
  have hsup : ⨆ α' : ℝ, f v α' = f v αHat := by
    refine le_antisymm (ciSup_le fun α' => hα (Set.mem_univ α')) ?_
    exact le_ciSup ⟨f v αHat, fun _ ⟨α', h'⟩ => h' ▸ hα (Set.mem_univ α')⟩ αHat
  have hinf : ⨅ v' : V, f v' α = f vHat α := by
    refine le_antisymm ?_ (le_ciInf fun v' => hv (Set.mem_univ v'))
    exact ciInf_le ⟨f vHat α, fun _ ⟨v', h'⟩ => h' ▸ hv (Set.mem_univ v')⟩ vHat
  rw [minimaxGap, hsup, hinf]

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- `stagePhi` agrees with the supremum of `stageGlobalObj` over `α`. -/
theorem stagePhi_eq_iSup (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ) (v : V)
    {αHat : ℝ} (hα : IsMaxOn (P.globalObj v) Set.univ αHat) :
    P.stagePhi center γ v = ⨆ α' : ℝ, P.stageGlobalObj center γ v α' := by
  have hsup1 : ⨆ α' : ℝ, P.globalObj v α' = P.globalObj v αHat := by
    refine le_antisymm (ciSup_le fun α' => hα (Set.mem_univ α')) ?_
    exact le_ciSup ⟨P.globalObj v αHat, fun _ ⟨α', h'⟩ => h' ▸ hα (Set.mem_univ α')⟩ αHat
  have hα' : IsMaxOn (P.stageGlobalObj center γ v) Set.univ αHat := fun a _ =>
    add_le_add_left (hα (Set.mem_univ a)) ((γ / 2) * ‖v - center‖ ^ 2)
  have hsup2 : ⨆ α' : ℝ, P.stageGlobalObj center γ v α' = P.stageGlobalObj center γ v αHat := by
    refine le_antisymm (ciSup_le fun α' => hα' (Set.mem_univ α')) ?_
    exact le_ciSup
      ⟨P.stageGlobalObj center γ v αHat, fun _ ⟨α', h'⟩ => h' ▸ hα' (Set.mem_univ α')⟩ αHat
  rw [stagePhi, phi, hsup1, hsup2, stageGlobalObj]

theorem stageSampleGradV_eq (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (k : Fin P.K) (m : Fin P.G₀) (v : V) (α : ℝ) (z : Z)
    (hd : Differentiable ℝ (fun u => P.sampleObj k m u α z)) :
    P.stageSampleGradV center γ k m v α z = P.sampleGradV k m v α z + γ • (v - center) :=
  gradient_add_prox hd γ center v

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem stageSampleGradAlpha_eq (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (k : Fin P.K) (m : Fin P.G₀) (v : V) (α : ℝ) (z : Z)
    (hd : Differentiable ℝ (fun a => P.sampleObj k m v a z)) :
    P.stageSampleGradAlpha center γ k m v α z = P.sampleGradAlpha k m v α z := by
  have hconst : HasGradientAt (fun _ : ℝ => (γ / 2) * ‖v - center‖ ^ 2) 0 α := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hasFDerivAt_const _ _
  have h := hasGradientAt_add (hd α).hasGradientAt hconst
  simpa only [stageSampleGradAlpha, stageSampleObj, sampleGradAlpha, add_zero] using h.gradient

theorem hasGradientAt_clientObj_v (P : FederatedMinimaxObj V Z) (k : Fin P.K) (m : Fin P.G₀)
    (v : V) (α : ℝ) (hd : ∀ z, Differentiable ℝ (fun u => P.sampleObj k m u α z)) :
    HasGradientAt (fun u => P.clientObj k m u α)
      (pmfExpVec (P.localDist k m) (fun z => P.sampleGradV k m v α z)) v := by
  have h1 : (fun u => P.clientObj k m u α) =
      fun u => ∑ z, (P.localDist k m z).toReal * P.sampleObj k m u α z := by
    ext u; exact pmfExp_eq_sum _ _
  rw [h1, pmfExpVec_eq_sum]
  refine hasGradientAt_sum Finset.univ fun z _ => ?_
  exact hasGradientAt_const_mul ((P.localDist k m z).toReal) ((hd z v).hasGradientAt)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem hasGradientAt_clientObj_alpha (P : FederatedMinimaxObj V Z) (k : Fin P.K) (m : Fin P.G₀)
    (v : V) (α : ℝ) (hd : ∀ z, Differentiable ℝ (fun a => P.sampleObj k m v a z)) :
    HasGradientAt (fun a => P.clientObj k m v a)
      (pmfExp (P.localDist k m) (fun z => P.sampleGradAlpha k m v α z)) α := by
  have h1 : (fun a => P.clientObj k m v a) =
      fun a => ∑ z, (P.localDist k m z).toReal * P.sampleObj k m v a z := by
    ext a; exact pmfExp_eq_sum _ _
  rw [h1, pmfExp_eq_sum]
  refine hasGradientAt_sum Finset.univ fun z _ => ?_
  simpa only [smul_eq_mul, sampleGradAlpha] using
    hasGradientAt_const_mul ((P.localDist k m z).toReal) ((hd z α).hasGradientAt)

theorem clientGradV_eq_pmfExpVec (P : FederatedMinimaxObj V Z) (k : Fin P.K) (m : Fin P.G₀)
    (v : V) (α : ℝ) (hd : ∀ z, Differentiable ℝ (fun u => P.sampleObj k m u α z)) :
    P.clientGradV k m v α = pmfExpVec (P.localDist k m) (fun z => P.sampleGradV k m v α z) :=
  (P.hasGradientAt_clientObj_v k m v α hd).gradient

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem clientGradAlpha_eq_pmfExp (P : FederatedMinimaxObj V Z) (k : Fin P.K) (m : Fin P.G₀)
    (v : V) (α : ℝ) (hd : ∀ z, Differentiable ℝ (fun a => P.sampleObj k m v a z)) :
    P.clientGradAlpha k m v α = pmfExp (P.localDist k m) (fun z => P.sampleGradAlpha k m v α z) :=
  (P.hasGradientAt_clientObj_alpha k m v α hd).gradient

theorem stageClientGradV_eq_pmfExpVec (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (k : Fin P.K) (m : Fin P.G₀) (v : V) (α : ℝ)
    (hd : ∀ z, Differentiable ℝ (fun u => P.sampleObj k m u α z)) :
    P.stageClientGradV center γ k m v α =
      pmfExpVec (P.localDist k m) (fun z => P.stageSampleGradV center γ k m v α z) := by
  have hd_client : Differentiable ℝ (fun u => P.clientObj k m u α) := fun u =>
    (P.hasGradientAt_clientObj_v k m u α hd).differentiableAt
  have h1 : P.stageClientGradV center γ k m v α =
      P.clientGradV k m v α + γ • (v - center) :=
    gradient_add_prox hd_client γ center v
  rw [h1, P.clientGradV_eq_pmfExpVec k m v α hd]
  have hpoint : ∀ z, P.stageSampleGradV center γ k m v α z =
      P.sampleGradV k m v α z + γ • (v - center) :=
    fun z => P.stageSampleGradV_eq center γ k m v α z (hd z)
  simp_rw [hpoint, pmfExpVec_add, pmfExpVec_const]

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem stageClientGradAlpha_eq_pmfExp (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (k : Fin P.K) (m : Fin P.G₀) (v : V) (α : ℝ)
    (hd : ∀ z, Differentiable ℝ (fun a => P.sampleObj k m v a z)) :
    P.stageClientGradAlpha center γ k m v α =
      pmfExp (P.localDist k m) (fun z => P.stageSampleGradAlpha center γ k m v α z) := by
  have hconst : HasGradientAt (fun _ : ℝ => (γ / 2) * ‖v - center‖ ^ 2) 0 α := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hasFDerivAt_const _ _
  have h1 := hasGradientAt_add (P.hasGradientAt_clientObj_alpha k m v α hd) hconst
  have h2 : P.stageClientGradAlpha center γ k m v α =
      pmfExp (P.localDist k m) (fun z => P.sampleGradAlpha k m v α z) := by
    simpa only [stageClientGradAlpha, stageClientObj, add_zero] using h1.gradient
  rw [h2, pmfExp_eq_sum, pmfExp_eq_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [P.stageSampleGradAlpha_eq center γ k m v α z (hd z)]

theorem stageGroupGradV_eq_avg (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (hG : 1 ≤ P.G₀) (k : Fin P.K) (v : V) (α : ℝ)
    (hd : ∀ m z, Differentiable ℝ (fun u => P.sampleObj k m u α z)) :
    P.stageGroupGradV center γ k v α =
      ((P.G₀ : ℝ)⁻¹) • ∑ m : Fin P.G₀, P.stageClientGradV center γ k m v α := by
  have hGpos : (0 : ℝ) < P.G₀ := Nat.cast_pos.mpr hG
  have hdg : HasGradientAt (fun u => P.groupObj k u α)
      (((P.G₀ : ℝ)⁻¹) • ∑ m : Fin P.G₀, P.clientGradV k m v α) v :=
    hasGradientAt_const_mul ((P.G₀ : ℝ)⁻¹)
      (hasGradientAt_sum Finset.univ fun m _ => by
        rw [P.clientGradV_eq_pmfExpVec k m v α (hd m)]
        exact P.hasGradientAt_clientObj_v k m v α (hd m))
  have hstage : HasGradientAt (fun u => P.stageGroupObj center γ k u α)
      (((P.G₀ : ℝ)⁻¹) • ∑ m : Fin P.G₀, P.clientGradV k m v α + γ • (v - center)) v :=
    hasGradientAt_add hdg (hasGradientAt_half_mul_norm_sub_sq γ center v)
  rw [stageGroupGradV, hstage.gradient]
  have hcl : ∀ m : Fin P.G₀, P.stageClientGradV center γ k m v α =
      P.clientGradV k m v α + γ • (v - center) := fun m => by
    have hdc : Differentiable ℝ (fun u => P.clientObj k m u α) := fun u =>
      (P.hasGradientAt_clientObj_v k m u α (hd m)).differentiableAt
    exact gradient_add_prox hdc γ center v
  simp_rw [hcl]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel₀ hGpos.ne', one_smul]

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem stageGroupGradAlpha_eq_avg (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (k : Fin P.K) (v : V) (α : ℝ)
    (hd : ∀ m z, Differentiable ℝ (fun a => P.sampleObj k m v a z)) :
    P.stageGroupGradAlpha center γ k v α =
      ((P.G₀ : ℝ)⁻¹) * ∑ m : Fin P.G₀, P.stageClientGradAlpha center γ k m v α := by
  have hdg : HasGradientAt (fun a => P.groupObj k v a)
      (((P.G₀ : ℝ)⁻¹) * ∑ m : Fin P.G₀, P.clientGradAlpha k m v α) α := by
    have h0 : HasGradientAt (fun a => ((P.G₀ : ℝ)⁻¹) * ∑ m : Fin P.G₀, P.clientObj k m v a)
        (((P.G₀ : ℝ)⁻¹) • ∑ m : Fin P.G₀, P.clientGradAlpha k m v α) α :=
      hasGradientAt_const_mul ((P.G₀ : ℝ)⁻¹)
        (hasGradientAt_sum Finset.univ fun m _ => by
          rw [P.clientGradAlpha_eq_pmfExp k m v α (hd m)]
          exact P.hasGradientAt_clientObj_alpha k m v α (hd m))
    simpa only [groupObj, smul_eq_mul] using h0
  have hconst : HasGradientAt (fun _ : ℝ => (γ / 2) * ‖v - center‖ ^ 2) 0 α := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hasFDerivAt_const _ _
  have hstage := hasGradientAt_add hdg hconst
  have hcl : ∀ m : Fin P.G₀, P.stageClientGradAlpha center γ k m v α = P.clientGradAlpha k m v α :=
    fun m => by
      have hc0 : HasGradientAt (fun _ : ℝ => (γ / 2) * ‖v - center‖ ^ 2) 0 α := by
        rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const _ _
      have h := hasGradientAt_add (P.hasGradientAt_clientObj_alpha k m v α (hd m)) hc0
      have hg : P.stageClientGradAlpha center γ k m v α =
          pmfExp (P.localDist k m) (fun z => P.sampleGradAlpha k m v α z) := by
        simpa only [stageClientGradAlpha, stageClientObj, add_zero] using h.gradient
      rw [hg, P.clientGradAlpha_eq_pmfExp k m v α (hd m)]
  simp_rw [hcl]
  simpa only [stageGroupGradAlpha, stageGroupObj, add_zero] using hstage.gradient

theorem stageGlobalGradV_eq_avg (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (hK : 1 ≤ P.K) (hG : 1 ≤ P.G₀) (v : V) (α : ℝ)
    (hd : ∀ k m z, Differentiable ℝ (fun u => P.sampleObj k m u α z)) :
    P.stageGlobalGradV center γ v α =
      ((P.K : ℝ)⁻¹) • ∑ k : Fin P.K, P.stageGroupGradV center γ k v α := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hK
  have hGpos : (0 : ℝ) < P.G₀ := Nat.cast_pos.mpr hG
  have hdgroup : ∀ k : Fin P.K, HasGradientAt (fun u => P.groupObj k u α)
      (((P.G₀ : ℝ)⁻¹) • ∑ m : Fin P.G₀, P.clientGradV k m v α) v := fun k =>
    hasGradientAt_const_mul ((P.G₀ : ℝ)⁻¹)
      (hasGradientAt_sum Finset.univ fun m _ => by
        rw [P.clientGradV_eq_pmfExpVec k m v α (hd k m)]
        exact P.hasGradientAt_clientObj_v k m v α (hd k m))
  have hdglob : HasGradientAt (fun u => P.globalObj u α)
      (((P.K : ℝ)⁻¹) • ∑ k : Fin P.K,
        (((P.G₀ : ℝ)⁻¹) • ∑ m : Fin P.G₀, P.clientGradV k m v α)) v :=
    hasGradientAt_const_mul ((P.K : ℝ)⁻¹)
      (hasGradientAt_sum Finset.univ fun k _ => hdgroup k)
  have hstage := hasGradientAt_add hdglob (hasGradientAt_half_mul_norm_sub_sq γ center v)
  have hstgrad : P.stageGlobalGradV center γ v α =
      ((P.K : ℝ)⁻¹) • ∑ k : Fin P.K,
        (((P.G₀ : ℝ)⁻¹) • ∑ m : Fin P.G₀, P.clientGradV k m v α) + γ • (v - center) :=
    hstage.gradient
  rw [hstgrad]
  have hgrp : ∀ k : Fin P.K, P.stageGroupGradV center γ k v α =
      ((P.G₀ : ℝ)⁻¹) • ∑ m : Fin P.G₀, P.clientGradV k m v α + γ • (v - center) := fun k => by
    rw [P.stageGroupGradV_eq_avg center γ hG k v α (hd k)]
    have hcl : ∀ m : Fin P.G₀, P.stageClientGradV center γ k m v α =
        P.clientGradV k m v α + γ • (v - center) := fun m => by
      have hdc : Differentiable ℝ (fun u => P.clientObj k m u α) := fun u =>
        (P.hasGradientAt_clientObj_v k m u α (hd k m)).differentiableAt
      exact gradient_add_prox hdc γ center v
    simp_rw [hcl]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel₀ hGpos.ne', one_smul]
  simp_rw [hgrp]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel₀ hKpos.ne', one_smul]

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem stageGlobalGradAlpha_eq_avg (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (v : V) (α : ℝ) (hd : ∀ k m z, Differentiable ℝ (fun a => P.sampleObj k m v a z)) :
    P.stageGlobalGradAlpha center γ v α =
      ((P.K : ℝ)⁻¹) * ∑ k : Fin P.K, P.stageGroupGradAlpha center γ k v α := by
  have hdgroup : ∀ k : Fin P.K, HasGradientAt (fun a => P.groupObj k v a)
      (P.stageGroupGradAlpha center γ k v α) α := fun k => by
    rw [P.stageGroupGradAlpha_eq_avg center γ k v α (hd k)]
    have h0 : HasGradientAt (fun a => ((P.G₀ : ℝ)⁻¹) * ∑ m : Fin P.G₀, P.clientObj k m v a)
        (((P.G₀ : ℝ)⁻¹) • ∑ m : Fin P.G₀, P.stageClientGradAlpha center γ k m v α) α :=
      hasGradientAt_const_mul ((P.G₀ : ℝ)⁻¹)
        (hasGradientAt_sum Finset.univ fun m _ => by
          have hcl : P.stageClientGradAlpha center γ k m v α =
              pmfExp (P.localDist k m) (fun z => P.sampleGradAlpha k m v α z) := by
            rw [P.stageClientGradAlpha_eq_pmfExp center γ k m v α (hd k m),
              pmfExp_eq_sum, pmfExp_eq_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [P.stageSampleGradAlpha_eq center γ k m v α z (hd k m z)]
          rw [hcl]
          exact P.hasGradientAt_clientObj_alpha k m v α (hd k m))
    simpa only [groupObj, smul_eq_mul] using h0
  have hdglob : HasGradientAt (fun a => P.globalObj v a)
      (((P.K : ℝ)⁻¹) * ∑ k : Fin P.K, P.stageGroupGradAlpha center γ k v α) α := by
    have h0 : HasGradientAt (fun a => ((P.K : ℝ)⁻¹) * ∑ k : Fin P.K, P.groupObj k v a)
        (((P.K : ℝ)⁻¹) • ∑ k : Fin P.K, P.stageGroupGradAlpha center γ k v α) α :=
      hasGradientAt_const_mul ((P.K : ℝ)⁻¹)
        (hasGradientAt_sum Finset.univ fun k _ => hdgroup k)
    simpa only [globalObj, smul_eq_mul] using h0
  have hconst : HasGradientAt (fun _ : ℝ => (γ / 2) * ‖v - center‖ ^ 2) 0 α := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const _ _
  have hstage := hasGradientAt_add hdglob hconst
  simpa only [stageGlobalGradAlpha, stageGlobalObj, add_zero] using hstage.gradient

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Evaluation identity for `clientObj`. -/
theorem clientObj_eq (P : FederatedMinimaxObj V Z) (k : Fin P.K) (m : Fin P.G₀)
    (v : V) (α : ℝ) :
    P.clientObj k m v α = pmfExp (P.localDist k m) (fun z => P.sampleObj k m v α z) := by rfl

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Evaluation identity for `groupObj`. -/
theorem groupObj_eq (P : FederatedMinimaxObj V Z) (k : Fin P.K) (v : V) (α : ℝ) :
    P.groupObj k v α = ((P.G₀ : ℝ)⁻¹) * ∑ m : Fin P.G₀, P.clientObj k m v α := by rfl

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Evaluation identity for `globalObj`. -/
theorem globalObj_eq (P : FederatedMinimaxObj V Z) (v : V) (α : ℝ) :
    P.globalObj v α = ((P.K : ℝ)⁻¹) * ∑ k : Fin P.K, P.groupObj k v α := by rfl

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Evaluation identity for `stageGlobalObj`. -/
theorem stageGlobalObj_eq (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ) (v : V) (α : ℝ) :
    P.stageGlobalObj center γ v α = P.globalObj v α + (γ / 2) * ‖v - center‖ ^ 2 := by rfl

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Evaluation identity for `phi`. -/
theorem phi_eq (P : FederatedMinimaxObj V Z) (v : V) :
    P.phi v = ⨆ α : ℝ, P.globalObj v α := by rfl

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Evaluation identity for `stagePhi`. -/
theorem stagePhi_eq (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ) (v : V) :
    P.stagePhi center γ v = P.phi v + (γ / 2) * ‖v - center‖ ^ 2 := by rfl

/-- Gradient identity for `sampleGradV`. -/
theorem sampleGradV_eq (P : FederatedMinimaxObj V Z) (k : Fin P.K) (m : Fin P.G₀)
    (v : V) (α : ℝ) (z : Z) :
    P.sampleGradV k m v α z = gradient (fun u => P.sampleObj k m u α z) v := by rfl

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Gradient identity for `sampleGradAlpha`. -/
theorem sampleGradAlpha_eq (P : FederatedMinimaxObj V Z) (k : Fin P.K) (m : Fin P.G₀)
    (v : V) (α : ℝ) (z : Z) :
    P.sampleGradAlpha k m v α z = gradient (fun a => P.sampleObj k m v a z) α := by rfl

/-- Gradient identity for `stageGlobalGradV`. -/
theorem stageGlobalGradV_eq (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ) (v : V) (α : ℝ) :
    P.stageGlobalGradV center γ v α = gradient (fun u => P.stageGlobalObj center γ u α) v := by rfl

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Gradient identity for `stageGlobalGradAlpha`. -/
theorem stageGlobalGradAlpha_eq (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (v : V) (α : ℝ) :
    P.stageGlobalGradAlpha center γ v α =
      gradient (fun a => P.stageGlobalObj center γ v a) α := by rfl

/-- Gradient identity for `stageClientGradV`. -/
theorem stageClientGradV_eq_add_prox (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (k : Fin P.K) (m : Fin P.G₀) (v : V) (α : ℝ)
    (hd : ∀ z, Differentiable ℝ (fun u => P.sampleObj k m u α z)) :
    P.stageClientGradV center γ k m v α = P.clientGradV k m v α + γ • (v - center) := by
  have hdc : Differentiable ℝ (fun u => P.clientObj k m u α) := fun u =>
    (P.hasGradientAt_clientObj_v k m u α hd).differentiableAt
  exact gradient_add_prox hdc γ center v

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Gradient identity for `stageClientGradAlpha`. -/
theorem stageClientGradAlpha_eq_client (P : FederatedMinimaxObj V Z) (center : V) (γ : ℝ)
    (k : Fin P.K) (m : Fin P.G₀) (v : V) (α : ℝ)
    (hd : ∀ z, Differentiable ℝ (fun a => P.sampleObj k m v a z)) :
    P.stageClientGradAlpha center γ k m v α = P.clientGradAlpha k m v α := by
  rw [P.stageClientGradAlpha_eq_pmfExp center γ k m v α hd,
    P.clientGradAlpha_eq_pmfExp k m v α hd, pmfExp_eq_sum, pmfExp_eq_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [P.stageSampleGradAlpha_eq center γ k m v α z (hd z)]

end FederatedMinimaxObj

end ProblemDefs

section Assumptions

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [Fintype Z]

/-- Assumption 1 (`ass:minimax`, `main.tex:784-796`) for federated minimax optimization.
Note: As established in `not_bdd_gradient_of_strongConvexOn`, Assumption 1(iv) (bounded stage
gradients) cannot hold globally on all of `V` for `ℓ > 0`, so it is separated as a trajectory
bound `OsfmStageGradBound` passed to the convergence lemmas (non-vacuously inhabited on genuine
coupled problems via forward-invariant balls). -/
structure MinimaxAssumptions (P : FederatedMinimaxObj V Z)
    (ℓ L : NNReal) (μ₂ μ σ : ℝ) : Prop where
  /-- At least one client group (`K ≥ 1`). -/
  hK : 1 ≤ P.K
  /-- At least one client sampled per group (`M ≥ 1`). -/
  hM1 : 1 ≤ P.M
  /-- Participating clients per round do not exceed group size (`M ≤ G₀`). -/
  hMG : P.M ≤ P.G₀
  /-- Positive sample smoothness modulus `ℓ > 0`. -/
  hℓ_pos : 0 < (ℓ : ℝ)
  /-- Positive primal envelope smoothness modulus `L > 0`. -/
  hL_pos : 0 < (L : ℝ)
  /-- Positive dual strong-concavity modulus `μ₂ > 0` (`μ₂ = 2p(1-p)` in AUC minimax). -/
  hμ2_pos : 0 < μ₂
  /-- Standard concavity-smoothness ordering `μ₂ ≤ ℓ`. -/
  hμ2_le : μ₂ ≤ (ℓ : ℝ)
  /-- Positive PL modulus `μ > 0`. -/
  hμ_pos : 0 < μ
  /-- Nonnegative stochastic gradient standard deviation `σ ≥ 0`. -/
  hσ_nonneg : 0 ≤ σ
  /-- Sample objective is differentiable in `v`. -/
  sample_diff_v : ∀ k m α z, Differentiable ℝ (fun v => P.sampleObj k m v α z)
  /-- Sample objective is differentiable in `α`. -/
  sample_diff_alpha : ∀ k m v z, Differentiable ℝ (fun α => P.sampleObj k m v α z)
  /-- Joint `ℓ`-Lipschitz continuity of `∇_v F_{k,m}(v, α; z)` in `(v, α)`. -/
  sample_gradV_lip : ∀ k m z v₁ v₂ α₁ α₂,
    ‖P.sampleGradV k m v₁ α₁ z - P.sampleGradV k m v₂ α₂ z‖ ^ 2 ≤
      (ℓ : ℝ) ^ 2 * (‖v₁ - v₂‖ ^ 2 + (α₁ - α₂) ^ 2)
  /-- Joint `ℓ`-Lipschitz continuity of `∇_α F_{k,m}(v, α; z)` in `(v, α)`. -/
  sample_gradAlpha_lip : ∀ k m z v₁ v₂ α₁ α₂,
    (P.sampleGradAlpha k m v₁ α₁ z - P.sampleGradAlpha k m v₂ α₂ z) ^ 2 ≤
      (ℓ : ℝ) ^ 2 * (‖v₁ - v₂‖ ^ 2 + (α₁ - α₂) ^ 2)
  /-- Global objective is `μ₂`-strongly concave in `α`. -/
  strongConcave_alpha : ∀ v, StrongConvexOn Set.univ μ₂ (fun α => -P.globalObj v α)
  /-- Primal envelope `φ` is `L`-smooth (`main.tex:787`). -/
  phi_smooth : IsSmooth L P.phi
  /-- Existence of global minimizer `v*_φ` of `φ` (`main.tex:779, 785`). -/
  phi_min_exists : ∃ vStar : V, IsMinOn P.phi Set.univ vStar
  /-- Primal envelope `φ` satisfies the `μ`-PL condition (`main.tex:786`). -/
  phi_pl : ∀ vStar : V, IsMinOn P.phi Set.univ vStar → SatisfiesPL μ P.phi (P.phi vStar)
  /-- Existence of dual maximizer `α̂(v)` for every `v`. -/
  best_alpha_exists : ∀ v : V, ∃ αHat : ℝ, IsMaxOn (P.globalObj v) Set.univ αHat
  /-- Existence of primal minimizer `v̂_s(α)` for every stage center and `α`. -/
  best_v_stage_exists : ∀ center : V, ∀ α : ℝ,
    ∃ vHat : V, IsMinOn (fun v => P.stageGlobalObj center (2 * (ℓ : ℝ)) v α) Set.univ vHat
  /-- Existence of stage saddle point `(v*_s, α*_s)` for every stage center. -/
  stage_saddle_exists : ∀ center : V,
    ∃ vS : V, ∃ αS : ℝ,
      (∀ α, P.stageGlobalObj center (2 * (ℓ : ℝ)) vS α ≤
        P.stageGlobalObj center (2 * (ℓ : ℝ)) vS αS) ∧
      (∀ v, P.stageGlobalObj center (2 * (ℓ : ℝ)) vS αS ≤
        P.stageGlobalObj center (2 * (ℓ : ℝ)) v αS)
  /-- Bounded primal stochastic gradient variance (`main.tex:791`). -/
  var_v : ∀ k m v α,
    pmfExp (P.localDist k m) (fun z => ‖P.sampleGradV k m v α z - P.clientGradV k m v α‖ ^ 2) ≤
      σ ^ 2
  /-- Bounded dual stochastic gradient variance (`main.tex:791-792`). -/
  var_alpha : ∀ k m v α,
    pmfExp (P.localDist k m)
      (fun z => (P.sampleGradAlpha k m v α z - P.clientGradAlpha k m v α) ^ 2) ≤ σ ^ 2

/-- Within-group client heterogeneity bound `D_in`: controls the finite-population client-sampling
variance when `M < G₀`. Vacuously unneeded when `M = G₀` (`finPopFactor G₀ G₀ = 0`). -/
structure IntraGroupHeterogeneity (P : FederatedMinimaxObj V Z) (D_in : ℝ) : Prop where
  hD_nonneg : 0 ≤ D_in
  hetero_v : ∀ k m v α,
    ‖P.clientGradV k m v α - ((P.G₀ : ℝ)⁻¹) • ∑ m' : Fin P.G₀, P.clientGradV k m' v α‖ ^ 2 ≤
      D_in ^ 2
  hetero_alpha : ∀ k m v α,
    (P.clientGradAlpha k m v α -
      ((P.G₀ : ℝ)⁻¹) * ∑ m' : Fin P.G₀, P.clientGradAlpha k m' v α) ^ 2 ≤ D_in ^ 2

end Assumptions

section OSFMAlgorithm

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [Fintype Z]

/-- Random draws in one cycle-epoch of Algorithm 1 (OSFM):
for each group `k`, a without-replacement `M`-subset `S k` of `Fin G₀`, and independent local
mini-batch samples `z k m t` for every client `m` and local step `t`. -/
abbrev OsfmEpochSample (K G₀ M I : ℕ) (Z : Type*) : Type _ :=
  (Fin K → SubsetCard G₀ M) × (Fin K → Fin G₀ → Fin I → Z)

/-- Probability mass function of one OSFM cycle-epoch (`main.tex:808-825`). -/
noncomputable def FederatedMinimaxObj.osfmEpochDist (P : FederatedMinimaxObj V Z)
    (I : ℕ) (hM : P.M ≤ P.G₀) : PMF (OsfmEpochSample P.K P.G₀ P.M I Z) :=
  (Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hM).bind fun S =>
    (Cslib.Probability.PMF.pi fun k : Fin P.K =>
      Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
        Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m).map fun z => (S, z)

/-- Probability mass function of `E` independent cycle-epochs in one OSFM stage. -/
noncomputable def FederatedMinimaxObj.osfmStageNoisePMF (P : FederatedMinimaxObj V Z)
    (E I : ℕ) (hM : P.M ≤ P.G₀) : PMF (Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) :=
  Cslib.Probability.PMF.pi fun _ : Fin E => P.osfmEpochDist I hM

/-- Local client updates `LocalUpdate(v₀, α₀)` inside OSFM (`main.tex:820-826`):
returns `(v^{e,k}_{m,t}, α^{e,k}_{m,t})` after `t` local SGD/SGA steps (`t ≤ I`). -/
noncomputable def FederatedMinimaxObj.osfmLocalIter (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {I : ℕ} (k : Fin P.K) (m : Fin P.G₀)
    (z : Fin I → Z) (v₀ : V) (α₀ : ℝ) : (t : ℕ) → V × ℝ
  | 0 => (v₀, α₀)
  | t + 1 =>
    let st := P.osfmLocalIter center γ η k m z v₀ α₀ t
    if ht : t < I then
      (st.1 - η • P.stageSampleGradV center γ k m st.1 st.2 (z ⟨t, ht⟩),
       st.2 + η * P.stageSampleGradAlpha center γ k m st.1 st.2 (z ⟨t, ht⟩))
    else st

/-- One group communication round `k` of OSFM (`main.tex:809-814`):
participating clients `m ∈ (S k).1` run `I` local steps from `(v, α)` and the server averages. -/
noncomputable def FederatedMinimaxObj.osfmGroupRound (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {I : ℕ} (k : Fin P.K)
    (S : SubsetCard P.G₀ P.M) (z : Fin P.G₀ → Fin I → Z) (v : V) (α : ℝ) : V × ℝ :=
  (((P.M : ℝ)⁻¹) • ∑ m ∈ S.1, (P.osfmLocalIter center γ η k m (z m) v α I).1,
   ((P.M : ℝ)⁻¹) * ∑ m ∈ S.1, (P.osfmLocalIter center γ η k m (z m) v α I).2)

/-- Group-level prefix state `(v^{e, k}, α^{e, k})` after visiting groups `0, ..., k - 1` of
one cycle-epoch. -/
noncomputable def FederatedMinimaxObj.osfmGroupPrefix (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {I : ℕ} (ω : OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) : ℕ → V × ℝ
  | 0 => (v₀, α₀)
  | k + 1 =>
    let st := P.osfmGroupPrefix center γ η ω v₀ α₀ k
    if hk : k < P.K then
      P.osfmGroupRound center γ η ⟨k, hk⟩ (ω.1 ⟨k, hk⟩) (ω.2 ⟨k, hk⟩) st.1 st.2
    else st

/-- One full cycle-epoch `e` of OSFM (`main.tex:807-817`): visits groups `0, ..., K - 1`
cyclically and returns `(v^{e+1, 0}, α^{e+1, 0}) = (v^{e, K}, α^{e, K})`. -/
noncomputable def FederatedMinimaxObj.osfmEpochStep (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {I : ℕ} (ω : OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) : V × ℝ :=
  P.osfmGroupPrefix center γ η ω v₀ α₀ P.K

/-- Epoch-boundary trajectory `(v^{e, 0}, α^{e, 0})` for `e = 0, ..., E` under noise sequence
`ω`. -/
noncomputable def FederatedMinimaxObj.osfmEpochIter (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {E I : ℕ} (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) : ℕ → V × ℝ
  | 0 => (v₀, α₀)
  | e + 1 =>
    let st := P.osfmEpochIter center γ η ω v₀ α₀ e
    if he : e < E then P.osfmEpochStep center γ η (ω ⟨e, he⟩) st.1 st.2 else st

/-- Local iterate `(v^{e,k}_{m,t}, α^{e,k}_{m,t})` reached inside epoch `e`, group `k`, client `m`,
step `t`. -/
noncomputable def FederatedMinimaxObj.osfmClientIterate (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {E I : ℕ} (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) (e : Fin E) (k : Fin P.K) (m : Fin P.G₀) (t : Fin I) : V × ℝ :=
  let epStart := P.osfmEpochIter center γ η ω v₀ α₀ e.1
  let grpStart := P.osfmGroupPrefix center γ η (ω e) epStart.1 epStart.2 k.1
  P.osfmLocalIter center γ η k m ((ω e).2 k m) grpStart.1 grpStart.2 t.1

/-- Stage output `(v̄, ᾱ)` of OSFM (`main.tex:847, 1314, 1335`): the epoch-boundary average
`E⁻¹ ∑_{e=0}^{E-1} (v^{e+1, 0}, α^{e+1, 0})`. -/
noncomputable def FederatedMinimaxObj.osfmAvgOutput (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {E I : ℕ} (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) : V × ℝ :=
  (((E : ℝ)⁻¹) • ∑ e : Fin E, (P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)).1,
   ((E : ℝ)⁻¹) * ∑ e : Fin E, (P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)).2)

/-- Output `PMF` of one OSFM stage (`Algorithm 1`, `main.tex:802-829`). -/
noncomputable def FederatedMinimaxObj.osfmOutputPMF (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) (E I : ℕ) (hM : P.M ≤ P.G₀) (v₀ : V) (α₀ : ℝ) : PMF (V × ℝ) :=
  (P.osfmStageNoisePMF E I hM).map (fun ω => P.osfmAvgOutput center γ η ω v₀ α₀)

/-- Multi-stage CyCp-Minimax distribution (`Algorithm 2`, `main.tex:831-839`) after `s` stages
with stage schedules `(ηs, Es, Is)`. -/
noncomputable def FederatedMinimaxObj.cycpMinimaxPMF (P : FederatedMinimaxObj V Z)
    (γ : ℝ) (ηs : ℕ → ℝ) (Es Is : ℕ → ℕ) (hM : P.M ≤ P.G₀) (v₀ : V) (α₀ : ℝ) :
    ℕ → PMF (V × ℝ)
  | 0 => PMF.pure (v₀, α₀)
  | s + 1 =>
    (P.cycpMinimaxPMF γ ηs Es Is hM v₀ α₀ s).bind fun st =>
      P.osfmOutputPMF st.1 γ (ηs s) (Es s) (Is s) hM st.1 st.2

/-- Trajectory gradient bound (`Assumption 1(iv)`, `main.tex:787, 1630-1633`) along one OSFM stage:
for every realization `ω` in the stage noise support, every epoch `e`, group `k`, participating
client `m ∈ (S^{e,k})`, and local step `t`, the primal and dual stage stochastic gradients satisfy
`‖∇_v F^s‖² ≤ G²` and `(∇_α F^s)² ≤ G²`. -/
structure OsfmStageGradBound (P : FederatedMinimaxObj V Z) (center : V) (γ η : ℝ)
    (E I : ℕ) (G : ℝ) (v₀ : V) (α₀ : ℝ) : Prop where
  /-- Nonnegativity of the trajectory gradient bound `G ≥ 0`. -/
  hG_nonneg : 0 ≤ G
  /-- Primal stage stochastic gradient bound along the stage trajectory. -/
  bound_v : ∀ (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) (e : Fin E) (k : Fin P.K)
    (m : Fin P.G₀) (_hm : m ∈ ((ω e).1 k).1) (t : Fin I),
    let st := P.osfmClientIterate center γ η ω v₀ α₀ e k m t
    ‖P.stageSampleGradV center γ k m st.1 st.2 ((ω e).2 k m t)‖ ^ 2 ≤ G ^ 2
  /-- Dual stage stochastic gradient bound along the stage trajectory. -/
  bound_alpha : ∀ (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) (e : Fin E) (k : Fin P.K)
    (m : Fin P.G₀) (_hm : m ∈ ((ω e).1 k).1) (t : Fin I),
    let st := P.osfmClientIterate center γ η ω v₀ α₀ e k m t
    (P.stageSampleGradAlpha center γ k m st.1 st.2 ((ω e).2 k m t)) ^ 2 ≤ G ^ 2

/-- Average primal stochastic gradient used during one OSFM epoch `e`. -/
noncomputable def FederatedMinimaxObj.osfmEpochAvgGradV (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {I : ℕ} (ω : OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) : V :=
  (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
    ∑ k : Fin P.K, ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
      let grp := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
      let st := P.osfmLocalIter center γ η k m (ω.2 k m) grp.1 grp.2 t.1
      P.stageSampleGradV center γ k m st.1 st.2 (ω.2 k m t)

/-- Average dual stochastic gradient used during one OSFM epoch `e`. -/
noncomputable def FederatedMinimaxObj.osfmEpochAvgGradAlpha (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {I : ℕ} (ω : OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) : ℝ :=
  (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) *
    ∑ k : Fin P.K, ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
      let grp := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
      let st := P.osfmLocalIter center γ η k m (ω.2 k m) grp.1 grp.2 t.1
      P.stageSampleGradAlpha center γ k m st.1 st.2 (ω.2 k m t)

/-- Average primal stochastic gradient evaluated at the epoch start `(v₀, α₀)` (`Ḡ₀` in
Lemma 2). -/
noncomputable def FederatedMinimaxObj.osfmEpochAnchorGradV (P : FederatedMinimaxObj V Z)
    (center : V) (γ : ℝ) {I : ℕ} (ω : OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) : V :=
  (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
    ∑ k : Fin P.K, ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
      P.stageSampleGradV center γ k m v₀ α₀ (ω.2 k m t)

/-- Average dual stochastic gradient evaluated at the epoch start `(v₀, α₀)` (`Ḡ_{0,α}` in
Lemma 4). -/
noncomputable def FederatedMinimaxObj.osfmEpochAnchorGradAlpha (P : FederatedMinimaxObj V Z)
    (center : V) (γ : ℝ) {I : ℕ} (ω : OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) : ℝ :=
  (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) *
    ∑ k : Fin P.K, ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
      P.stageSampleGradAlpha center γ k m v₀ α₀ (ω.2 k m t)

/-- Virtual sequence `v̂^{e+1, 0}` (`main.tex:866`): deterministic full-gradient step from
`(v^{e,0}, α^{e,0})`. -/
noncomputable def FederatedMinimaxObj.osfmVirtualVHat (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) (I : ℕ) (v₀ : V) (α₀ : ℝ) : V :=
  v₀ - (η * (P.K : ℝ) * (I : ℝ)) • P.stageGlobalGradV center γ v₀ α₀

/-- Virtual sequence `α̂^{e+1, 0}` (`main.tex:1584`): deterministic full-gradient ascent step
from `(v^{e,0}, α^{e,0})`. -/
noncomputable def FederatedMinimaxObj.osfmVirtualAlphaHat (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) (I : ℕ) (v₀ : V) (α₀ : ℝ) : ℝ :=
  α₀ + (η * (P.K : ℝ) * (I : ℝ)) * P.stageGlobalGradAlpha center γ v₀ α₀

/-- Virtual ghost sequence `ṽ^{e, 0}` (`main.tex:870`): tracks cumulative anchor-gradient noise
`∇_v f^s(v^{e,0}, α^{e,0}) - Ḡ₀`. -/
noncomputable def FederatedMinimaxObj.osfmVirtualVTilde (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {E I : ℕ} (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) : ℕ → V
  | 0 => v₀
  | e + 1 =>
    let vt := P.osfmVirtualVTilde center γ η ω v₀ α₀ e
    if he : e < E then
      let st := P.osfmEpochIter center γ η ω v₀ α₀ e
      vt - (η * (P.K : ℝ) * (I : ℝ)) •
        (P.stageGlobalGradV center γ st.1 st.2 -
          P.osfmEpochAnchorGradV center γ (ω ⟨e, he⟩) st.1 st.2)
    else vt

/-- Virtual ghost sequence `α̃^{e, 0}` (`main.tex:1588`): tracks cumulative anchor-gradient dual
noise `∇_α f^s(v^{e,0}, α^{e,0}) - Ḡ_{0,α}`. -/
noncomputable def FederatedMinimaxObj.osfmVirtualAlphaTilde (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {E I : ℕ} (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) : ℕ → ℝ
  | 0 => α₀
  | e + 1 =>
    let atilde := P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ e
    if he : e < E then
      let st := P.osfmEpochIter center γ η ω v₀ α₀ e
      atilde + (η * (P.K : ℝ) * (I : ℝ)) *
        (P.stageGlobalGradAlpha center γ st.1 st.2 -
          P.osfmEpochAnchorGradAlpha center γ (ω ⟨e, he⟩) st.1 st.2)
    else atilde

/-- Exact primal displacement after `t ≤ I` local steps of OSFM. -/
theorem FederatedMinimaxObj.osfmLocalIter_fst_sub (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {I : ℕ} (k : Fin P.K) (m : Fin P.G₀) (z : Fin I → Z)
    (v₀ : V) (α₀ : ℝ) (t : ℕ) (ht : t ≤ I) :
    (P.osfmLocalIter center γ η k m z v₀ α₀ t).1 - v₀ =
      -(η • ∑ j : Fin I, if j.1 < t then
        let st := P.osfmLocalIter center γ η k m z v₀ α₀ j.1
        P.stageSampleGradV center γ k m st.1 st.2 (z j) else 0) := by
  induction t with
  | zero =>
    simp only [osfmLocalIter, sub_self, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero,
      smul_zero, neg_zero]
  | succ r ih =>
    have hr : r < I := Nat.lt_of_succ_le ht
    have ihr := ih hr.le
    have hstep : (P.osfmLocalIter center γ η k m z v₀ α₀ (r + 1)).1 =
        (P.osfmLocalIter center γ η k m z v₀ α₀ r).1 -
          η • P.stageSampleGradV center γ k m
            (P.osfmLocalIter center γ η k m z v₀ α₀ r).1
            (P.osfmLocalIter center γ η k m z v₀ α₀ r).2 (z ⟨r, hr⟩) := by
      simp only [osfmLocalIter, hr, ↓reduceDIte]
    have hsum : (∑ j : Fin I, if j.1 < r + 1 then
        let st := P.osfmLocalIter center γ η k m z v₀ α₀ j.1
        P.stageSampleGradV center γ k m st.1 st.2 (z j) else 0) =
      (∑ j : Fin I, if j.1 < r then
        let st := P.osfmLocalIter center γ η k m z v₀ α₀ j.1
        P.stageSampleGradV center γ k m st.1 st.2 (z j) else 0) +
      P.stageSampleGradV center γ k m
        (P.osfmLocalIter center γ η k m z v₀ α₀ r).1
        (P.osfmLocalIter center γ η k m z v₀ α₀ r).2 (z ⟨r, hr⟩) := by
      have hterm : ∀ j : Fin I,
          (if j.1 < r + 1 then
            let st := P.osfmLocalIter center γ η k m z v₀ α₀ j.1
            P.stageSampleGradV center γ k m st.1 st.2 (z j) else 0) =
          (if j.1 < r then
            let st := P.osfmLocalIter center γ η k m z v₀ α₀ j.1
            P.stageSampleGradV center γ k m st.1 st.2 (z j) else 0) +
          (if j = ⟨r, hr⟩ then
            P.stageSampleGradV center γ k m
              (P.osfmLocalIter center γ η k m z v₀ α₀ r).1
              (P.osfmLocalIter center γ η k m z v₀ α₀ r).2 (z ⟨r, hr⟩) else 0) := fun j => by
        by_cases hj : j.1 < r
        · have hj1 : j.1 < r + 1 := Nat.lt_succ_of_lt hj
          have hjne : j ≠ ⟨r, hr⟩ := fun h => by subst h; exact Nat.lt_irrefl r hj
          simp only [hj, hj1, hjne, ↓reduceIte, add_zero]
        · by_cases hjeq : j = ⟨r, hr⟩
          · subst hjeq
            simp only [Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, zero_add]
          · have hjne_val : j.1 ≠ r := fun h => hjeq (Fin.ext h)
            have hj1 : ¬ j.1 < r + 1 := by omega
            simp only [hj, hj1, hjeq, ↓reduceIte, add_zero]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hstep, hsum, smul_add, neg_add]
    have hdiff : (P.osfmLocalIter center γ η k m z v₀ α₀ r).1 -
        η • P.stageSampleGradV center γ k m
          (P.osfmLocalIter center γ η k m z v₀ α₀ r).1
          (P.osfmLocalIter center γ η k m z v₀ α₀ r).2 (z ⟨r, hr⟩) - v₀ =
        ((P.osfmLocalIter center γ η k m z v₀ α₀ r).1 - v₀) -
          η • P.stageSampleGradV center γ k m
            (P.osfmLocalIter center γ η k m z v₀ α₀ r).1
            (P.osfmLocalIter center γ η k m z v₀ α₀ r).2 (z ⟨r, hr⟩) := by abel
    rw [hdiff, ihr, sub_eq_add_neg]

/-- Exact dual displacement after `t ≤ I` local steps of OSFM. -/
theorem FederatedMinimaxObj.osfmLocalIter_snd_sub (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {I : ℕ} (k : Fin P.K) (m : Fin P.G₀) (z : Fin I → Z)
    (v₀ : V) (α₀ : ℝ) (t : ℕ) (ht : t ≤ I) :
    (P.osfmLocalIter center γ η k m z v₀ α₀ t).2 - α₀ =
      η * ∑ j : Fin I, if j.1 < t then
        let st := P.osfmLocalIter center γ η k m z v₀ α₀ j.1
        P.stageSampleGradAlpha center γ k m st.1 st.2 (z j) else 0 := by
  induction t with
  | zero =>
    simp only [osfmLocalIter, sub_self, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero,
      mul_zero]
  | succ r ih =>
    have hr : r < I := Nat.lt_of_succ_le ht
    have ihr := ih hr.le
    have hstep : (P.osfmLocalIter center γ η k m z v₀ α₀ (r + 1)).2 =
        (P.osfmLocalIter center γ η k m z v₀ α₀ r).2 +
          η * P.stageSampleGradAlpha center γ k m
            (P.osfmLocalIter center γ η k m z v₀ α₀ r).1
            (P.osfmLocalIter center γ η k m z v₀ α₀ r).2 (z ⟨r, hr⟩) := by
      simp only [osfmLocalIter, hr, ↓reduceDIte]
    have hsum : (∑ j : Fin I, if j.1 < r + 1 then
        let st := P.osfmLocalIter center γ η k m z v₀ α₀ j.1
        P.stageSampleGradAlpha center γ k m st.1 st.2 (z j) else 0) =
      (∑ j : Fin I, if j.1 < r then
        let st := P.osfmLocalIter center γ η k m z v₀ α₀ j.1
        P.stageSampleGradAlpha center γ k m st.1 st.2 (z j) else 0) +
      P.stageSampleGradAlpha center γ k m
        (P.osfmLocalIter center γ η k m z v₀ α₀ r).1
        (P.osfmLocalIter center γ η k m z v₀ α₀ r).2 (z ⟨r, hr⟩) := by
      have hterm : ∀ j : Fin I,
          (if j.1 < r + 1 then
            let st := P.osfmLocalIter center γ η k m z v₀ α₀ j.1
            P.stageSampleGradAlpha center γ k m st.1 st.2 (z j) else 0) =
          (if j.1 < r then
            let st := P.osfmLocalIter center γ η k m z v₀ α₀ j.1
            P.stageSampleGradAlpha center γ k m st.1 st.2 (z j) else 0) +
          (if j = ⟨r, hr⟩ then
            P.stageSampleGradAlpha center γ k m
              (P.osfmLocalIter center γ η k m z v₀ α₀ r).1
              (P.osfmLocalIter center γ η k m z v₀ α₀ r).2 (z ⟨r, hr⟩) else 0) := fun j => by
        by_cases hj : j.1 < r
        · have hj1 : j.1 < r + 1 := Nat.lt_succ_of_lt hj
          have hjne : j ≠ ⟨r, hr⟩ := fun h => by subst h; exact Nat.lt_irrefl r hj
          simp only [hj, hj1, hjne, ↓reduceIte, add_zero]
        · by_cases hjeq : j = ⟨r, hr⟩
          · subst hjeq
            simp only [Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, zero_add]
          · have hjne_val : j.1 ≠ r := fun h => hjeq (Fin.ext h)
            have hj1 : ¬ j.1 < r + 1 := by omega
            simp only [hj, hj1, hjeq, ↓reduceIte, add_zero]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hstep, hsum, mul_add]
    linarith

/-- Exact primal epoch displacement: `v^{e+1, 0} - v^{e, 0} = -(η K I) • Ḡ`. -/
theorem FederatedMinimaxObj.osfmEpochStep_fst_sub (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {I : ℕ} (hK : 1 ≤ P.K) (hM1 : 1 ≤ P.M) (hI : 1 ≤ I)
    (ω : OsfmEpochSample P.K P.G₀ P.M I Z) (v₀ : V) (α₀ : ℝ) :
    (P.osfmEpochStep center γ η ω v₀ α₀).1 - v₀ =
      -(η * (P.K : ℝ) * (I : ℝ)) • P.osfmEpochAvgGradV center γ η ω v₀ α₀ := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hM1
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hpref : ∀ r : ℕ, r ≤ P.K →
      (P.osfmGroupPrefix center γ η ω v₀ α₀ r).1 - v₀ =
      -(η * (P.M : ℝ)⁻¹) • ∑ k : Fin P.K, if k.1 < r then
        ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
          let grp := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
          let st := P.osfmLocalIter center γ η k m (ω.2 k m) grp.1 grp.2 t.1
          P.stageSampleGradV center γ k m st.1 st.2 (ω.2 k m t) else 0 := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [osfmGroupPrefix, sub_self, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero,
        smul_zero]
    | succ q ih =>
      intro hq
      have hqK : q < P.K := Nat.lt_of_succ_le hq
      have ihq := ih hqK.le
      let kq : Fin P.K := ⟨q, hqK⟩
      let grp := P.osfmGroupPrefix center γ η ω v₀ α₀ q
      have hround : (P.osfmGroupPrefix center γ η ω v₀ α₀ (q + 1)).1 - grp.1 =
          -(η * (P.M : ℝ)⁻¹) • ∑ m ∈ (ω.1 kq).1, ∑ t : Fin I,
            let st := P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 t.1
            P.stageSampleGradV center γ kq m st.1 st.2 (ω.2 kq m t) := by
        have hdef : (P.osfmGroupPrefix center γ η ω v₀ α₀ (q + 1)).1 =
            ((P.M : ℝ)⁻¹) • ∑ m ∈ (ω.1 kq).1,
              (P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 I).1 := by
          simp only [osfmGroupPrefix, hqK, ↓reduceDIte, osfmGroupRound, kq, grp]
        rw [hdef]
        have hsub_avg : ((P.M : ℝ)⁻¹) • ∑ m ∈ (ω.1 kq).1,
              (P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 I).1 - grp.1 =
            ((P.M : ℝ)⁻¹) • ∑ m ∈ (ω.1 kq).1,
              ((P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 I).1 - grp.1) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, (ω.1 kq).2,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hMpos.ne', one_smul]
        rw [hsub_avg]
        have hloc : ∀ m ∈ (ω.1 kq).1,
            (P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 I).1 - grp.1 =
            -(η • ∑ t : Fin I,
              let st := P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 t.1
              P.stageSampleGradV center γ kq m st.1 st.2 (ω.2 kq m t)) := fun m _ => by
          have h := P.osfmLocalIter_fst_sub center γ η kq m (ω.2 kq m) grp.1 grp.2 I le_rfl
          simpa only [Fin.is_lt, ↓reduceIte] using h
        rw [Finset.sum_congr rfl hloc, Finset.sum_neg_distrib, ← Finset.smul_sum, smul_neg,
          smul_smul, neg_smul, mul_comm]
      have hsum : (∑ k : Fin P.K, if k.1 < q + 1 then
            ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
              let g := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
              let st := P.osfmLocalIter center γ η k m (ω.2 k m) g.1 g.2 t.1
              P.stageSampleGradV center γ k m st.1 st.2 (ω.2 k m t) else 0) =
          (∑ k : Fin P.K, if k.1 < q then
            ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
              let g := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
              let st := P.osfmLocalIter center γ η k m (ω.2 k m) g.1 g.2 t.1
              P.stageSampleGradV center γ k m st.1 st.2 (ω.2 k m t) else 0) +
          ∑ m ∈ (ω.1 kq).1, ∑ t : Fin I,
            let st := P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 t.1
            P.stageSampleGradV center γ kq m st.1 st.2 (ω.2 kq m t) := by
        have hterm : ∀ k : Fin P.K,
            (if k.1 < q + 1 then
              ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
                let g := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
                let st := P.osfmLocalIter center γ η k m (ω.2 k m) g.1 g.2 t.1
                P.stageSampleGradV center γ k m st.1 st.2 (ω.2 k m t) else 0) =
            (if k.1 < q then
              ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
                let g := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
                let st := P.osfmLocalIter center γ η k m (ω.2 k m) g.1 g.2 t.1
                P.stageSampleGradV center γ k m st.1 st.2 (ω.2 k m t) else 0) +
            (if k = kq then
              ∑ m ∈ (ω.1 kq).1, ∑ t : Fin I,
                let st := P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 t.1
                P.stageSampleGradV center γ kq m st.1 st.2 (ω.2 kq m t) else 0) := fun k => by
          by_cases hk : k.1 < q
          · have hk1 : k.1 < q + 1 := Nat.lt_succ_of_lt hk
            have hkne : k ≠ kq := fun h => by subst h; exact Nat.lt_irrefl q hk
            simp only [hk, hk1, hkne, ↓reduceIte, add_zero]
          · by_cases hkeq : k = kq
            · subst hkeq
              simp only [kq, grp, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, zero_add]
            · have hkne_val : k.1 ≠ q := fun h => hkeq (Fin.ext h)
              have hk1 : ¬ k.1 < q + 1 := by omega
              simp only [hk, hk1, hkeq, ↓reduceIte, add_zero]
        simp_rw [hterm]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have htel : (P.osfmGroupPrefix center γ η ω v₀ α₀ (q + 1)).1 - v₀ =
          ((P.osfmGroupPrefix center γ η ω v₀ α₀ (q + 1)).1 - grp.1) + (grp.1 - v₀) := by abel
      rw [htel, hround, ihq, hsum, smul_add, add_comm]
  have hfull := hpref P.K le_rfl
  simp only [Fin.is_lt, ↓reduceIte] at hfull
  rw [osfmEpochStep, hfull, osfmEpochAvgGradV, smul_smul]
  congr 1
  field_simp [hKpos.ne', hMpos.ne', hIpos.ne']

/-- Exact dual epoch displacement: `α^{e+1, 0} - α^{e, 0} = (η K I) * Ḡ_α`. -/
theorem FederatedMinimaxObj.osfmEpochStep_snd_sub (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {I : ℕ} (hK : 1 ≤ P.K) (hM1 : 1 ≤ P.M) (hI : 1 ≤ I)
    (ω : OsfmEpochSample P.K P.G₀ P.M I Z) (v₀ : V) (α₀ : ℝ) :
    (P.osfmEpochStep center γ η ω v₀ α₀).2 - α₀ =
      (η * (P.K : ℝ) * (I : ℝ)) * P.osfmEpochAvgGradAlpha center γ η ω v₀ α₀ := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hM1
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hpref : ∀ r : ℕ, r ≤ P.K →
      (P.osfmGroupPrefix center γ η ω v₀ α₀ r).2 - α₀ =
      (η * (P.M : ℝ)⁻¹) * ∑ k : Fin P.K, if k.1 < r then
        ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
          let grp := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
          let st := P.osfmLocalIter center γ η k m (ω.2 k m) grp.1 grp.2 t.1
          P.stageSampleGradAlpha center γ k m st.1 st.2 (ω.2 k m t) else 0 := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [osfmGroupPrefix, sub_self, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero,
        mul_zero]
    | succ q ih =>
      intro hq
      have hqK : q < P.K := Nat.lt_of_succ_le hq
      have ihq := ih hqK.le
      let kq : Fin P.K := ⟨q, hqK⟩
      let grp := P.osfmGroupPrefix center γ η ω v₀ α₀ q
      have hround : (P.osfmGroupPrefix center γ η ω v₀ α₀ (q + 1)).2 - grp.2 =
          (η * (P.M : ℝ)⁻¹) * ∑ m ∈ (ω.1 kq).1, ∑ t : Fin I,
            let st := P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 t.1
            P.stageSampleGradAlpha center γ kq m st.1 st.2 (ω.2 kq m t) := by
        have hdef : (P.osfmGroupPrefix center γ η ω v₀ α₀ (q + 1)).2 =
            ((P.M : ℝ)⁻¹) * ∑ m ∈ (ω.1 kq).1,
              (P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 I).2 := by
          simp only [osfmGroupPrefix, hqK, ↓reduceDIte, osfmGroupRound, kq, grp]
        rw [hdef]
        have hsub_avg : ((P.M : ℝ)⁻¹) * ∑ m ∈ (ω.1 kq).1,
              (P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 I).2 - grp.2 =
            ((P.M : ℝ)⁻¹) * ∑ m ∈ (ω.1 kq).1,
              ((P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 I).2 - grp.2) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, (ω.1 kq).2, nsmul_eq_mul, mul_sub]
          have h1 : (P.M : ℝ)⁻¹ * ((P.M : ℝ) * grp.2) = grp.2 := by field_simp [hMpos.ne']
          rw [h1]
        rw [hsub_avg]
        have hloc : ∀ m ∈ (ω.1 kq).1,
            (P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 I).2 - grp.2 =
            η * ∑ t : Fin I,
              let st := P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 t.1
              P.stageSampleGradAlpha center γ kq m st.1 st.2 (ω.2 kq m t) := fun m _ => by
          have h := P.osfmLocalIter_snd_sub center γ η kq m (ω.2 kq m) grp.1 grp.2 I le_rfl
          simpa only [Fin.is_lt, ↓reduceIte] using h
        rw [Finset.sum_congr rfl hloc, ← Finset.mul_sum]
        ring
      have hsum : (∑ k : Fin P.K, if k.1 < q + 1 then
            ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
              let g := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
              let st := P.osfmLocalIter center γ η k m (ω.2 k m) g.1 g.2 t.1
              P.stageSampleGradAlpha center γ k m st.1 st.2 (ω.2 k m t) else 0) =
          (∑ k : Fin P.K, if k.1 < q then
            ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
              let g := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
              let st := P.osfmLocalIter center γ η k m (ω.2 k m) g.1 g.2 t.1
              P.stageSampleGradAlpha center γ k m st.1 st.2 (ω.2 k m t) else 0) +
          ∑ m ∈ (ω.1 kq).1, ∑ t : Fin I,
            let st := P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 t.1
            P.stageSampleGradAlpha center γ kq m st.1 st.2 (ω.2 kq m t) := by
        have hterm : ∀ k : Fin P.K,
            (if k.1 < q + 1 then
              ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
                let g := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
                let st := P.osfmLocalIter center γ η k m (ω.2 k m) g.1 g.2 t.1
                P.stageSampleGradAlpha center γ k m st.1 st.2 (ω.2 k m t) else 0) =
            (if k.1 < q then
              ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
                let g := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
                let st := P.osfmLocalIter center γ η k m (ω.2 k m) g.1 g.2 t.1
                P.stageSampleGradAlpha center γ k m st.1 st.2 (ω.2 k m t) else 0) +
            (if k = kq then
              ∑ m ∈ (ω.1 kq).1, ∑ t : Fin I,
                let st := P.osfmLocalIter center γ η kq m (ω.2 kq m) grp.1 grp.2 t.1
                P.stageSampleGradAlpha center γ kq m st.1 st.2 (ω.2 kq m t) else 0) := fun k => by
          by_cases hk : k.1 < q
          · have hk1 : k.1 < q + 1 := Nat.lt_succ_of_lt hk
            have hkne : k ≠ kq := fun h => by subst h; exact Nat.lt_irrefl q hk
            simp only [hk, hk1, hkne, ↓reduceIte, add_zero]
          · by_cases hkeq : k = kq
            · subst hkeq
              simp only [kq, grp, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, zero_add]
            · have hkne_val : k.1 ≠ q := fun h => hkeq (Fin.ext h)
              have hk1 : ¬ k.1 < q + 1 := by omega
              simp only [hk, hk1, hkeq, ↓reduceIte, add_zero]
        simp_rw [hterm]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum, mul_add]
      linarith
  have hfull := hpref P.K le_rfl
  simp only [Fin.is_lt, ↓reduceIte] at hfull
  rw [osfmEpochStep, hfull, osfmEpochAvgGradAlpha]
  field_simp [hKpos.ne', hMpos.ne', hIpos.ne']

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Expectation over `osfmEpochDist` factors into subset sampling followed by independent sample
draws. -/
theorem FederatedMinimaxObj.pmfExp_osfmEpochDist (P : FederatedMinimaxObj V Z)
    {I : ℕ} (hM : P.M ≤ P.G₀) (f : OsfmEpochSample P.K P.G₀ P.M I Z → ℝ) :
    pmfExp (P.osfmEpochDist I hM) f =
      pmfExp (Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hM)
        (fun S => pmfExp (Cslib.Probability.PMF.pi fun k : Fin P.K =>
          Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
            Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m) (fun z => f (S, z))) := by
  rw [osfmEpochDist]
  exact pmfExp_bind_map_prod _ _ f

omit [CompleteSpace V] in
/-- Vector expectation over `osfmEpochDist` factors into subset sampling followed by independent
sample draws. -/
theorem FederatedMinimaxObj.pmfExpVec_osfmEpochDist (P : FederatedMinimaxObj V Z)
    {I : ℕ} (hM : P.M ≤ P.G₀) (f : OsfmEpochSample P.K P.G₀ P.M I Z → V) :
    pmfExpVec (P.osfmEpochDist I hM) f =
      pmfExpVec (Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hM)
        (fun S => pmfExpVec (Cslib.Probability.PMF.pi fun k : Fin P.K =>
          Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
            Cslib.Probability.PMF.pi fun _ : Fin I => P.localDist k m) (fun z => f (S, z))) := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_pmfExpVec_left, inner_pmfExpVec_left]
  simp_rw [inner_pmfExpVec_left]
  exact P.pmfExp_osfmEpochDist hM (fun ω => ⟪f ω, w⟫)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Product-distribution identity for `osfmStageNoisePMF`. -/
theorem FederatedMinimaxObj.osfmStageNoisePMF_eq (P : FederatedMinimaxObj V Z)
    (E I : ℕ) (hM : P.M ≤ P.G₀) :
    P.osfmStageNoisePMF E I hM =
      Cslib.Probability.PMF.pi fun _ : Fin E => P.osfmEpochDist I hM := by rfl

/-- `osfmOutputPMF` has finite support. -/
theorem FederatedMinimaxObj.support_finite_osfmOutputPMF (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) (E I : ℕ) (hM : P.M ≤ P.G₀) (v₀ : V) (α₀ : ℝ) :
    (P.osfmOutputPMF center γ η E I hM v₀ α₀).support.Finite :=
  pmf_support_finite_map _ _

/-- `cycpMinimaxPMF` has finite support at every stage `s`. -/
theorem FederatedMinimaxObj.support_finite_cycpMinimaxPMF (P : FederatedMinimaxObj V Z)
    (γ : ℝ) (ηs : ℕ → ℝ) (Es Is : ℕ → ℕ) (hM : P.M ≤ P.G₀) (v₀ : V) (α₀ : ℝ) (s : ℕ) :
    (P.cycpMinimaxPMF γ ηs Es Is hM v₀ α₀ s).support.Finite := by
  induction s with
  | zero =>
    rw [cycpMinimaxPMF, PMF.support_pure]
    exact Set.finite_singleton _
  | succ k ih =>
    rw [cycpMinimaxPMF]
    exact pmf_support_finite_bind _ ih _ fun st => P.support_finite_osfmOutputPMF _ _ _ _ _ _ _ _

/-- Expectation over `osfmOutputPMF` via `osfmStageNoisePMF`. -/
theorem FederatedMinimaxObj.pmfExpInf_osfmOutputPMF (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) (E I : ℕ) (hM : P.M ≤ P.G₀) (v₀ : V) (α₀ : ℝ)
    (f : V × ℝ → ℝ) :
    pmfExpInf (P.osfmOutputPMF center γ η E I hM v₀ α₀) f =
      pmfExp (P.osfmStageNoisePMF E I hM)
        (fun ω => f (P.osfmAvgOutput center γ η ω v₀ α₀)) :=
  pmfExpInf_map_of_fintype _ _ _

/-- Base step of `osfmGroupPrefix`. -/
theorem FederatedMinimaxObj.osfmGroupPrefix_zero (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {I : ℕ} (ω : OsfmEpochSample P.K P.G₀ P.M I Z) (v₀ : V) (α₀ : ℝ) :
    P.osfmGroupPrefix center γ η ω v₀ α₀ 0 = (v₀, α₀) := by rfl

/-- Recursive step of `osfmGroupPrefix` for `k < K`. -/
theorem FederatedMinimaxObj.osfmGroupPrefix_succ_of_lt (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {I : ℕ} (ω : OsfmEpochSample P.K P.G₀ P.M I Z) (v₀ : V) (α₀ : ℝ)
    {k : ℕ} (hk : k < P.K) :
    P.osfmGroupPrefix center γ η ω v₀ α₀ (k + 1) =
      let st := P.osfmGroupPrefix center γ η ω v₀ α₀ k
      (((P.M : ℝ)⁻¹) • ∑ m ∈ (ω.1 ⟨k, hk⟩).1,
        (P.osfmLocalIter center γ η ⟨k, hk⟩ m (ω.2 ⟨k, hk⟩ m) st.1 st.2 I).1,
       ((P.M : ℝ)⁻¹) * ∑ m ∈ (ω.1 ⟨k, hk⟩).1,
        (P.osfmLocalIter center γ η ⟨k, hk⟩ m (ω.2 ⟨k, hk⟩ m) st.1 st.2 I).2) := by
  simp only [osfmGroupPrefix, hk, ↓reduceDIte, osfmGroupRound]

/-- Evaluation identity for `osfmEpochStep`. -/
theorem FederatedMinimaxObj.osfmEpochStep_eq (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {I : ℕ} (ω : OsfmEpochSample P.K P.G₀ P.M I Z) (v₀ : V) (α₀ : ℝ) :
    P.osfmEpochStep center γ η ω v₀ α₀ = P.osfmGroupPrefix center γ η ω v₀ α₀ P.K := by rfl

/-- Base step of `osfmEpochIter`. -/
theorem FederatedMinimaxObj.osfmEpochIter_zero (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {E I : ℕ} (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) :
    P.osfmEpochIter center γ η ω v₀ α₀ 0 = (v₀, α₀) := by rfl

/-- Recursive step of `osfmEpochIter` for `e < E`. -/
theorem FederatedMinimaxObj.osfmEpochIter_succ_of_lt (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {E I : ℕ} (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) {e : ℕ} (he : e < E) :
    P.osfmEpochIter center γ η ω v₀ α₀ (e + 1) =
      let st := P.osfmEpochIter center γ η ω v₀ α₀ e
      P.osfmEpochStep center γ η (ω ⟨e, he⟩) st.1 st.2 := by
  simp only [osfmEpochIter, he, ↓reduceDIte]

/-- Base step of `osfmVirtualVTilde`. -/
theorem FederatedMinimaxObj.osfmVirtualVTilde_zero (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {E I : ℕ} (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) :
    P.osfmVirtualVTilde center γ η ω v₀ α₀ 0 = v₀ := by rfl

/-- Recursive step of `osfmVirtualVTilde` for `e < E`. -/
theorem FederatedMinimaxObj.osfmVirtualVTilde_succ_of_lt (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {E I : ℕ} (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) {e : ℕ} (he : e < E) :
    P.osfmVirtualVTilde center γ η ω v₀ α₀ (e + 1) =
      let vt := P.osfmVirtualVTilde center γ η ω v₀ α₀ e
      let st := P.osfmEpochIter center γ η ω v₀ α₀ e
      vt - (η * (P.K : ℝ) * (I : ℝ)) •
        (P.stageGlobalGradV center γ st.1 st.2 -
          P.osfmEpochAnchorGradV center γ (ω ⟨e, he⟩) st.1 st.2) := by
  simp only [osfmVirtualVTilde, he, ↓reduceDIte]

/-- Base step of `osfmVirtualAlphaTilde`. -/
theorem FederatedMinimaxObj.osfmVirtualAlphaTilde_zero (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {E I : ℕ} (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) :
    P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ 0 = α₀ := by rfl

/-- Recursive step of `osfmVirtualAlphaTilde` for `e < E`. -/
theorem FederatedMinimaxObj.osfmVirtualAlphaTilde_succ_of_lt (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {E I : ℕ} (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) {e : ℕ} (he : e < E) :
    P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ (e + 1) =
      let atilde := P.osfmVirtualAlphaTilde center γ η ω v₀ α₀ e
      let st := P.osfmEpochIter center γ η ω v₀ α₀ e
      atilde + (η * (P.K : ℝ) * (I : ℝ)) *
        (P.stageGlobalGradAlpha center γ st.1 st.2 -
          P.osfmEpochAnchorGradAlpha center γ (ω ⟨e, he⟩) st.1 st.2) := by
  simp only [osfmVirtualAlphaTilde, he, ↓reduceDIte]

/-- Primal component of `osfmAvgOutput`. -/
theorem FederatedMinimaxObj.osfmAvgOutput_fst (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {E I : ℕ} (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) :
    (P.osfmAvgOutput center γ η ω v₀ α₀).1 =
      ((E : ℝ)⁻¹) • ∑ e : Fin E, (P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)).1 := by rfl

/-- Dual component of `osfmAvgOutput`. -/
theorem FederatedMinimaxObj.osfmAvgOutput_snd (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {E I : ℕ} (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) :
    (P.osfmAvgOutput center γ η ω v₀ α₀).2 =
      ((E : ℝ)⁻¹) * ∑ e : Fin E, (P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)).2 := by rfl

/-- Formula for `osfmClientIterate`. -/
theorem FederatedMinimaxObj.osfmClientIterate_eq (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {E I : ℕ} (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z)
    (v₀ : V) (α₀ : ℝ) (e : Fin E) (k : Fin P.K) (m : Fin P.G₀) (t : Fin I) :
    P.osfmClientIterate center γ η ω v₀ α₀ e k m t =
      let epStart := P.osfmEpochIter center γ η ω v₀ α₀ e.1
      let grpStart := P.osfmGroupPrefix center γ η (ω e) epStart.1 epStart.2 k.1
      P.osfmLocalIter center γ η k m ((ω e).2 k m) grpStart.1 grpStart.2 t.1 := by rfl

/-- Formula for `osfmEpochAvgGradV`. -/
theorem FederatedMinimaxObj.osfmEpochAvgGradV_eq (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {I : ℕ} (ω : OsfmEpochSample P.K P.G₀ P.M I Z) (v₀ : V) (α₀ : ℝ) :
    P.osfmEpochAvgGradV center γ η ω v₀ α₀ =
      (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
        ∑ k : Fin P.K, ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
          let grp := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
          let st := P.osfmLocalIter center γ η k m (ω.2 k m) grp.1 grp.2 t.1
          P.stageSampleGradV center γ k m st.1 st.2 (ω.2 k m t) := by rfl

/-- Formula for `osfmEpochAvgGradAlpha`. -/
theorem FederatedMinimaxObj.osfmEpochAvgGradAlpha_eq (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) {I : ℕ} (ω : OsfmEpochSample P.K P.G₀ P.M I Z) (v₀ : V) (α₀ : ℝ) :
    P.osfmEpochAvgGradAlpha center γ η ω v₀ α₀ =
      (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) *
        ∑ k : Fin P.K, ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
          let grp := P.osfmGroupPrefix center γ η ω v₀ α₀ k.1
          let st := P.osfmLocalIter center γ η k m (ω.2 k m) grp.1 grp.2 t.1
          P.stageSampleGradAlpha center γ k m st.1 st.2 (ω.2 k m t) := by rfl

/-- Formula for `osfmEpochAnchorGradV`. -/
theorem FederatedMinimaxObj.osfmEpochAnchorGradV_eq (P : FederatedMinimaxObj V Z)
    (center : V) (γ : ℝ) {I : ℕ} (ω : OsfmEpochSample P.K P.G₀ P.M I Z) (v₀ : V) (α₀ : ℝ) :
    P.osfmEpochAnchorGradV center γ ω v₀ α₀ =
      (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
        ∑ k : Fin P.K, ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
          P.stageSampleGradV center γ k m v₀ α₀ (ω.2 k m t) := by rfl

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Formula for `osfmEpochAnchorGradAlpha`. -/
theorem FederatedMinimaxObj.osfmEpochAnchorGradAlpha_eq (P : FederatedMinimaxObj V Z)
    (center : V) (γ : ℝ) {I : ℕ} (ω : OsfmEpochSample P.K P.G₀ P.M I Z) (v₀ : V) (α₀ : ℝ) :
    P.osfmEpochAnchorGradAlpha center γ ω v₀ α₀ =
      (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) *
        ∑ k : Fin P.K, ∑ m ∈ (ω.1 k).1, ∑ t : Fin I,
          P.stageSampleGradAlpha center γ k m v₀ α₀ (ω.2 k m t) := by rfl

/-- Base stage of `cycpMinimaxPMF`. -/
theorem FederatedMinimaxObj.cycpMinimaxPMF_zero (P : FederatedMinimaxObj V Z)
    (γ : ℝ) (ηs : ℕ → ℝ) (Es Is : ℕ → ℕ) (hM : P.M ≤ P.G₀) (v₀ : V) (α₀ : ℝ) :
    P.cycpMinimaxPMF γ ηs Es Is hM v₀ α₀ 0 = PMF.pure (v₀, α₀) := by rfl

/-- Characterization of `osfmOutputPMF` as the pushforward of `osfmStageNoisePMF`. -/
theorem FederatedMinimaxObj.osfmOutputPMF_eq (P : FederatedMinimaxObj V Z)
    (center : V) (γ η : ℝ) (E I : ℕ) (hM : P.M ≤ P.G₀) (v₀ : V) (α₀ : ℝ) :
    P.osfmOutputPMF center γ η E I hM v₀ α₀ =
      (P.osfmStageNoisePMF E I hM).map (fun ω => P.osfmAvgOutput center γ η ω v₀ α₀) := by rfl

/-- Recursive stage of `cycpMinimaxPMF`. -/
theorem FederatedMinimaxObj.cycpMinimaxPMF_succ (P : FederatedMinimaxObj V Z)
    (γ : ℝ) (ηs : ℕ → ℝ) (Es Is : ℕ → ℕ) (hM : P.M ≤ P.G₀) (v₀ : V) (α₀ : ℝ) (s : ℕ) :
    P.cycpMinimaxPMF γ ηs Es Is hM v₀ α₀ (s + 1) =
      (P.cycpMinimaxPMF γ ηs Es Is hM v₀ α₀ s).bind fun st =>
        P.osfmOutputPMF st.1 γ (ηs s) (Es s) (Is s) hM st.1 st.2 := by rfl

end OSFMAlgorithm

end Papers.arxiv_2601_01649
