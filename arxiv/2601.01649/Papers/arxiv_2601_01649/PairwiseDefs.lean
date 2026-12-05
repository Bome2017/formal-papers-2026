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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2601_01649.ConvexTools
public import Papers.arxiv_2601_01649.ProbabilityTools
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Federated Pairwise AUC Problem, OSFP, CyCP-Pairwise, and Loss Verification

This module formalizes Section 5 (`main.tex:921-1065`) and Appendix G (`app:different_loss`,
`main.tex:2668-2703`):

* `FederatedPairwiseObj`: federated pairwise optimization problem (`problem:fed_pairwise`,
  `main.tex:927`) across `K` groups of `G₀` clients (`N = K G₀`) with positive/negative local data
  distributions, pairwise loss `ψ : ℝ → ℝ → ℝ`, and scoring function `h : W → Z → ℝ`.
* Exact global gradient decomposition `∇ F(w) = N⁻¹ ∑_{k,m} (Δ_{k,m,1}(w) + Δ_{k,m,2}(w))`
  (`main.tex:935-940`).
* `PairwiseAssumptions`: Assumption 2 (`ass:linear_composition`, `main.tex:1023-1029`), together
  with the derived Lipschitzness of `G₁, G₂` (`L̃ = 2 L_ψ C_h² + C_ψ L_h`) and smoothness of `F`
  (`L = 2 L̃`).
* Algorithm 3 (`alg:FeDXL1`: One-Stage Federated Pairwise, OSFP, `main.tex:964-1007`) with
  without-replacement client sampling (`uniformSubsetPMF`) and uniform random-permutation passive
  buffer matching (`uniformOfFintype (Equiv.Perm (Fin K × Fin M × Fin I))`).
* Algorithm 4 (`alg:pairwise_outer`: CyCP-Pairwise, `main.tex:1009-1019`) with uniformly random
  epoch output per stage for nonconvex PL telescoping.
* Concrete Assumption 2(i) verification (`pairwiseLogistic_smooth_lip`,
  `pairwiseSigmoid_smooth_lip`) for Table `tab:different_loss` (`main.tex:2685-2686`).
-/

public section

namespace Papers.arxiv_2601_01649

open scoped BigOperators RealInnerProductSpace
open Cslib.Probability.PMF

section PairwiseProblem

/-- Data of a federated pairwise AUC optimization problem (`problem:fed_pairwise`,
`main.tex:926-929`) with `K` groups of `G₀` clients (`N = K * G₀`), `M` participating clients per
group per round, finite sample space `Z`, local positive and negative data distributions, pairwise
surrogate loss `ψ : ℝ → ℝ → ℝ`, and scoring model `h : W → Z → ℝ`. -/
structure FederatedPairwiseObj (W Z : Type*) [Fintype Z] where
  /-- Number of cyclic client groups `K`. -/
  K : ℕ
  /-- Number of clients per group `G₀ = N / K`. -/
  G₀ : ℕ
  /-- Number of clients sampled without replacement per group per round `M`. -/
  M : ℕ
  /-- Local positive-sample distribution `𝒟_1^{k,m}` on client `(k, m)`. -/
  posDist : Fin K → Fin G₀ → PMF Z
  /-- Local negative-sample distribution `𝒟_2^{k,m}` on client `(k, m)`. -/
  negDist : Fin K → Fin G₀ → PMF Z
  /-- Pairwise loss function `ψ(a, b)`. -/
  ψ : ℝ → ℝ → ℝ
  /-- Scoring model `h(w; z)`. -/
  h : W → Z → ℝ

variable {W Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [Fintype Z]

namespace FederatedPairwiseObj

/-- Partial derivative `∇₁ ψ(a, b)` of `ψ` with respect to its first argument. -/
noncomputable def ψGrad1 (P : FederatedPairwiseObj W Z) (a b : ℝ) : ℝ :=
  deriv (fun u => P.ψ u b) a

/-- Partial derivative `∇₂ ψ(a, b)` of `ψ` with respect to its second argument. -/
noncomputable def ψGrad2 (P : FederatedPairwiseObj W Z) (a b : ℝ) : ℝ :=
  deriv (fun v => P.ψ a v) b

/-- Score model gradient `∇ h(w; z)` with respect to `w`. -/
noncomputable def hGrad (P : FederatedPairwiseObj W Z) (w : W) (z : Z) : W :=
  gradient (fun u => P.h u z) w

/-- Global pairwise objective (`problem:fed_pairwise`, `main.tex:927`):
`F(w) = N⁻¹ ∑_{k₁,m₁} 𝔼_{z₁} [N⁻¹ ∑_{k₂,m₂} 𝔼_{z₂} [ψ(h(w; z₁), h(w; z₂))]]`. -/
noncomputable def globalObj (P : FederatedPairwiseObj W Z) (w : W) : ℝ :=
  (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀,
    pmfExp (P.posDist k₁ m₁) fun z₁ =>
      (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
        pmfExp (P.negDist k₂ m₂) fun z₂ => P.ψ (P.h w z₁) (P.h w z₂)

/-- Active-passive first gradient component using passive negative score `s₂` (`eqn:G1`,
`main.tex:952`): `∇₁ ψ(h(w; z₁), s₂) • ∇ h(w; z₁)`. -/
noncomputable def G1Score (P : FederatedPairwiseObj W Z) (w : W) (z₁ : Z) (s₂ : ℝ) : W :=
  P.ψGrad1 (P.h w z₁) s₂ • P.hGrad w z₁

/-- Active-passive second gradient component using passive positive score `s₁` (`eqn:G2`,
`main.tex:956, 1885`): `∇₂ ψ(s₁, h(w; z₂)) • ∇ h(w; z₂)`. -/
noncomputable def G2Score (P : FederatedPairwiseObj W Z) (s₁ : ℝ) (w : W) (z₂ : Z) : W :=
  P.ψGrad2 s₁ (P.h w z₂) • P.hGrad w z₂

/-- Two-model active-passive first gradient `G₁(w₁, z₁, w₂, z₂)` (`main.tex:1884`). -/
noncomputable def G1 (P : FederatedPairwiseObj W Z) (w₁ : W) (z₁ : Z) (w₂ : W) (z₂ : Z) : W :=
  P.G1Score w₁ z₁ (P.h w₂ z₂)

/-- Two-model active-passive second gradient `G₂(w₁, z₁, w₂, z₂)` (`main.tex:1885`). -/
noncomputable def G2 (P : FederatedPairwiseObj W Z) (w₁ : W) (z₁ : Z) (w₂ : W) (z₂ : Z) : W :=
  P.G2Score (P.h w₁ z₁) w₂ z₂

/-- Client positive-side gradient component `Δ_{(k,m), 1}(w)` (`main.tex:935`). -/
noncomputable def delta1 (P : FederatedPairwiseObj W Z) (k : Fin P.K) (m : Fin P.G₀) (w : W) : W :=
  pmfExpVec (P.posDist k m) fun z₁ =>
    (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
      pmfExpVec (P.negDist k₂ m₂) fun z₂ => P.G1 w z₁ w z₂

/-- Client negative-side gradient component `Δ_{(k,m), 2}(w)` (`main.tex:936`). -/
noncomputable def delta2 (P : FederatedPairwiseObj W Z) (k : Fin P.K) (m : Fin P.G₀) (w : W) : W :=
  pmfExpVec (P.negDist k m) fun z₂ =>
    (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀,
      pmfExpVec (P.posDist k₁ m₁) fun z₁ => P.G2 w z₁ w z₂

/-- Client local gradient component `∇ F_{k,m}(w) = Δ_{(k,m), 1}(w) + Δ_{(k,m), 2}(w)`
(`main.tex:939`). -/
noncomputable def clientGrad (P : FederatedPairwiseObj W Z) (k : Fin P.K) (m : Fin P.G₀)
    (w : W) : W :=
  P.delta1 k m w + P.delta2 k m w

/-- Group-averaged gradient `∇ F_k(w) = G₀⁻¹ ∑_m ∇ F_{k,m}(w)`. -/
noncomputable def groupGrad (P : FederatedPairwiseObj W Z) (k : Fin P.K) (w : W) : W :=
  ((P.G₀ : ℝ)⁻¹) • ∑ m : Fin P.G₀, P.clientGrad k m w

/-- Global average of `delta1` across all `N = K G₀` clients. -/
noncomputable def globalDelta1 (P : FederatedPairwiseObj W Z) (w : W) : W :=
  (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k : Fin P.K, ∑ m : Fin P.G₀, P.delta1 k m w

/-- Global average of `delta2` across all `N = K G₀` clients. -/
noncomputable def globalDelta2 (P : FederatedPairwiseObj W Z) (w : W) : W :=
  (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k : Fin P.K, ∑ m : Fin P.G₀, P.delta2 k m w

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] in
/-- Formula for `ψGrad1`. -/
theorem ψGrad1_eq (P : FederatedPairwiseObj W Z) (a b : ℝ) :
    P.ψGrad1 a b = deriv (fun u => P.ψ u b) a := by rfl

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] in
/-- Formula for `ψGrad2`. -/
theorem ψGrad2_eq (P : FederatedPairwiseObj W Z) (a b : ℝ) :
    P.ψGrad2 a b = deriv (fun v => P.ψ a v) b := by rfl

/-- Formula for `hGrad`. -/
theorem hGrad_eq (P : FederatedPairwiseObj W Z) (w : W) (z : Z) :
    P.hGrad w z = gradient (fun u => P.h u z) w := by rfl

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] in
/-- Formula for `globalObj`. -/
theorem globalObj_eq (P : FederatedPairwiseObj W Z) (w : W) :
    P.globalObj w = (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀,
      pmfExp (P.posDist k₁ m₁) fun z₁ =>
        (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
          pmfExp (P.negDist k₂ m₂) fun z₂ => P.ψ (P.h w z₁) (P.h w z₂) := by rfl

/-- Formula for `G1Score`. -/
theorem G1Score_eq (P : FederatedPairwiseObj W Z) (w : W) (z₁ : Z) (s₂ : ℝ) :
    P.G1Score w z₁ s₂ = P.ψGrad1 (P.h w z₁) s₂ • P.hGrad w z₁ := by rfl

/-- Formula for `G2Score`. -/
theorem G2Score_eq (P : FederatedPairwiseObj W Z) (s₁ : ℝ) (w : W) (z₂ : Z) :
    P.G2Score s₁ w z₂ = P.ψGrad2 s₁ (P.h w z₂) • P.hGrad w z₂ := by rfl

/-- Formula relating `G1` to `G1Score`. -/
theorem G1_eq (P : FederatedPairwiseObj W Z) (w₁ : W) (z₁ : Z) (w₂ : W) (z₂ : Z) :
    P.G1 w₁ z₁ w₂ z₂ = P.G1Score w₁ z₁ (P.h w₂ z₂) := by rfl

/-- Formula relating `G2` to `G2Score`. -/
theorem G2_eq (P : FederatedPairwiseObj W Z) (w₁ : W) (z₁ : Z) (w₂ : W) (z₂ : Z) :
    P.G2 w₁ z₁ w₂ z₂ = P.G2Score (P.h w₁ z₁) w₂ z₂ := by rfl

/-- Formula for `clientGrad`. -/
theorem clientGrad_eq (P : FederatedPairwiseObj W Z) (k : Fin P.K) (m : Fin P.G₀) (w : W) :
    P.clientGrad k m w = P.delta1 k m w + P.delta2 k m w := by rfl

/-- Formula for `groupGrad`. -/
theorem groupGrad_eq (P : FederatedPairwiseObj W Z) (k : Fin P.K) (w : W) :
    P.groupGrad k w = ((P.G₀ : ℝ)⁻¹) • ∑ m : Fin P.G₀, P.clientGrad k m w := by rfl

/-- Formula for `delta1`. -/
theorem delta1_eq (P : FederatedPairwiseObj W Z) (k : Fin P.K) (m : Fin P.G₀) (w : W) :
    P.delta1 k m w = pmfExpVec (P.posDist k m) fun z₁ =>
      (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
        pmfExpVec (P.negDist k₂ m₂) fun z₂ => P.G1 w z₁ w z₂ := by rfl

/-- Formula for `delta2`. -/
theorem delta2_eq (P : FederatedPairwiseObj W Z) (k : Fin P.K) (m : Fin P.G₀) (w : W) :
    P.delta2 k m w = pmfExpVec (P.negDist k m) fun z₂ =>
      (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀,
        pmfExpVec (P.posDist k₁ m₁) fun z₁ => P.G2 w z₁ w z₂ := by rfl

/-- Formula for `globalDelta1`. -/
theorem globalDelta1_eq (P : FederatedPairwiseObj W Z) (w : W) :
    P.globalDelta1 w = (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) •
      ∑ k : Fin P.K, ∑ m : Fin P.G₀, P.delta1 k m w := by rfl

/-- Formula for `globalDelta2`. -/
theorem globalDelta2_eq (P : FederatedPairwiseObj W Z) (w : W) :
    P.globalDelta2 w = (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) •
      ∑ k : Fin P.K, ∑ m : Fin P.G₀, P.delta2 k m w := by rfl

/-- Chain-rule gradient of `w ↦ ψ(h(w; z₁), h(w; z₂))` (`main.tex:935-937`). -/
theorem hasGradientAt_pair (P : FederatedPairwiseObj W Z)
    (hψ : Differentiable ℝ (Function.uncurry P.ψ))
    (hh : ∀ z, Differentiable ℝ (fun u => P.h u z)) (w : W) (z₁ z₂ : Z) :
    HasGradientAt (fun u => P.ψ (P.h u z₁) (P.h u z₂)) (P.G1 w z₁ w z₂ + P.G2 w z₁ w z₂) w := by
  have hf1 : HasFDerivAt (fun u => P.h u z₁) (InnerProductSpace.toDual ℝ W (P.hGrad w z₁)) w :=
    ((hh z₁ w).hasGradientAt).hasFDerivAt
  have hf2 : HasFDerivAt (fun u => P.h u z₂) (InnerProductSpace.toDual ℝ W (P.hGrad w z₂)) w :=
    ((hh z₂ w).hasGradientAt).hasFDerivAt
  have hpair : HasFDerivAt (fun u => (P.h u z₁, P.h u z₂))
      ((InnerProductSpace.toDual ℝ W (P.hGrad w z₁)).prod
        (InnerProductSpace.toDual ℝ W (P.hGrad w z₂))) w :=
    hf1.prodMk hf2
  set Lψ := fderiv ℝ (Function.uncurry P.ψ) (P.h w z₁, P.h w z₂)
  have hψ_at : HasFDerivAt (Function.uncurry P.ψ) Lψ (P.h w z₁, P.h w z₂) :=
    (hψ (P.h w z₁, P.h w z₂)).hasFDerivAt
  have hcomp := hψ_at.comp w hpair
  have hL1 : Lψ (1, 0) = P.ψGrad1 (P.h w z₁) (P.h w z₂) := by
    have hinj : HasFDerivAt (fun u : ℝ => (u, P.h w z₂))
        (ContinuousLinearMap.inl ℝ ℝ ℝ) (P.h w z₁) :=
      (hasFDerivAt_id (P.h w z₁)).prodMk (hasFDerivAt_const (P.h w z₂) (P.h w z₁))
    have hc := hψ_at.comp (P.h w z₁) hinj
    have hd := hc.hasDerivAt
    simpa only [ψGrad1, Function.comp_def, Function.uncurry, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply] using hd.deriv.symm
  have hL2 : Lψ (0, 1) = P.ψGrad2 (P.h w z₁) (P.h w z₂) := by
    have hinj : HasFDerivAt (fun v : ℝ => (P.h w z₁, v))
        (ContinuousLinearMap.inr ℝ ℝ ℝ) (P.h w z₂) :=
      (hasFDerivAt_const (P.h w z₁) (P.h w z₂)).prodMk (hasFDerivAt_id (P.h w z₂))
    have hc := hψ_at.comp (P.h w z₂) hinj
    have hd := hc.hasDerivAt
    simpa only [ψGrad2, Function.comp_def, Function.uncurry, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply] using hd.deriv.symm
  have hcomp' : HasFDerivAt (fun u => P.ψ (P.h u z₁) (P.h u z₂))
      (Lψ.comp ((InnerProductSpace.toDual ℝ W (P.hGrad w z₁)).prod
        (InnerProductSpace.toDual ℝ W (P.hGrad w z₂)))) w := hcomp
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hcomp' using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    InnerProductSpace.toDual_apply_apply, inner_add_left, G1, G2, G1Score, G2Score,
    real_inner_smul_left]
  have hdecomp : (⟪P.hGrad w z₁, v⟫, ⟪P.hGrad w z₂, v⟫) =
      ⟪P.hGrad w z₁, v⟫ • ((1 : ℝ), (0 : ℝ)) + ⟪P.hGrad w z₂, v⟫ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add]
  rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hL1, hL2]
  ring

/-- Exact global gradient decomposition (`main.tex:935-940`):
`∇ F(w) = N⁻¹ ∑_{k, m} ∇ F_{k,m}(w) = globalDelta1 w + globalDelta2 w`. -/
theorem hasGradientAt_globalObj (P : FederatedPairwiseObj W Z) (hK : 1 ≤ P.K) (hG : 1 ≤ P.G₀)
    (hψ : Differentiable ℝ (Function.uncurry P.ψ))
    (hh : ∀ z, Differentiable ℝ (fun u => P.h u z)) (w : W) :
    HasGradientAt P.globalObj (P.globalDelta1 w + P.globalDelta2 w) w := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hK
  have hGpos : (0 : ℝ) < P.G₀ := Nat.cast_pos.mpr hG
  have hNpos : (0 : ℝ) < (P.K : ℝ) * (P.G₀ : ℝ) := mul_pos hKpos hGpos
  have hrew : P.globalObj = fun u =>
      (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀,
        ∑ z₁ : Z, (P.posDist k₁ m₁ z₁).toReal *
          ((((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
            ∑ z₂ : Z, (P.negDist k₂ m₂ z₂).toReal * P.ψ (P.h u z₁) (P.h u z₂)) := by
    ext u
    simp only [globalObj]
    simp_rw [pmfExp_eq_sum]
  rw [hrew]
  have hgrad := hasGradientAt_const_mul (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹)
    (hasGradientAt_sum Finset.univ fun k₁ _ =>
      hasGradientAt_sum Finset.univ fun m₁ _ =>
        hasGradientAt_sum Finset.univ fun z₁ _ =>
          hasGradientAt_const_mul (P.posDist k₁ m₁ z₁).toReal
            (hasGradientAt_const_mul (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹)
              (hasGradientAt_sum Finset.univ fun k₂ _ =>
                hasGradientAt_sum Finset.univ fun m₂ _ =>
                  hasGradientAt_sum Finset.univ fun z₂ _ =>
                    hasGradientAt_const_mul (P.negDist k₂ m₂ z₂).toReal
                      (P.hasGradientAt_pair hψ hh w z₁ z₂))))
  convert hgrad using 1
  simp only [globalDelta1, globalDelta2, delta1, delta2, pmfExpVec_eq_sum]
  simp only [smul_add, Finset.sum_add_distrib]
  congr 1
  -- Swap the `(k₁, m₁, z₁)` and `(k₂, m₂, z₂)` sums for the `G2` half:
  refine congrArg ((((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ·) ?_
  have hswap : ∑ k₂ : Fin P.K, ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀, ∑ z₁ : Z,
        (P.posDist k₁ m₁ z₁).toReal • (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ •
          ∑ m₂ : Fin P.G₀, ∑ z₂ : Z, (P.negDist k₂ m₂ z₂).toReal • P.G2 w z₁ w z₂) =
      ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀, ∑ z₂ : Z, (P.negDist k₂ m₂ z₂).toReal •
        (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ • ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀,
          ∑ z₁ : Z, (P.posDist k₁ m₁ z₁).toReal • P.G2 w z₁ w z₂) := by
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    simp_rw [Finset.smul_sum]
    -- Pull `k₁, m₁, z₁` inside `m₂, z₂`:
    calc ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀, ∑ z₁ : Z, ∑ m₂ : Fin P.G₀, ∑ z₂ : Z,
            (P.posDist k₁ m₁ z₁).toReal • ((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ •
              (P.negDist k₂ m₂ z₂).toReal • P.G2 w z₁ w z₂
        = ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀, ∑ m₂ : Fin P.G₀, ∑ z₂ : Z, ∑ z₁ : Z,
            (P.posDist k₁ m₁ z₁).toReal • ((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ •
              (P.negDist k₂ m₂ z₂).toReal • P.G2 w z₁ w z₂ := by
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_comm
      _ = ∑ k₁ : Fin P.K, ∑ m₂ : Fin P.G₀, ∑ z₂ : Z, ∑ m₁ : Fin P.G₀, ∑ z₁ : Z,
            (P.posDist k₁ m₁ z₁).toReal • ((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ •
              (P.negDist k₂ m₂ z₂).toReal • P.G2 w z₁ w z₂ := by
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_comm
      _ = ∑ m₂ : Fin P.G₀, ∑ z₂ : Z, ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀, ∑ z₁ : Z,
            (P.posDist k₁ m₁ z₁).toReal • ((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ •
              (P.negDist k₂ m₂ z₂).toReal • P.G2 w z₁ w z₂ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_comm
      _ = ∑ m₂ : Fin P.G₀, ∑ z₂ : Z, ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀, ∑ z₁ : Z,
            (P.negDist k₂ m₂ z₂).toReal • ((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ •
              (P.posDist k₁ m₁ z₁).toReal • P.G2 w z₁ w z₂ := by
          refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun z₂ _ =>
            Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun m₁ _ =>
            Finset.sum_congr rfl fun z₁ _ => ?_
          simp only [smul_smul]; congr 1; ring
  have hpull : ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀, ∑ z₁ : Z,
        (P.posDist k₁ m₁ z₁).toReal • (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ •
          ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀, ∑ z₂ : Z,
            (P.negDist k₂ m₂ z₂).toReal • P.G2 w z₁ w z₂) =
      ∑ k₂ : Fin P.K, ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀, ∑ z₁ : Z,
        (P.posDist k₁ m₁ z₁).toReal • (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ •
          ∑ m₂ : Fin P.G₀, ∑ z₂ : Z, (P.negDist k₂ m₂ z₂).toReal • P.G2 w z₁ w z₂) := by
    calc ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀, ∑ z₁ : Z,
            (P.posDist k₁ m₁ z₁).toReal • (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ •
              ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀, ∑ z₂ : Z,
                (P.negDist k₂ m₂ z₂).toReal • P.G2 w z₁ w z₂)
        = ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀, ∑ z₁ : Z, ∑ k₂ : Fin P.K,
            (P.posDist k₁ m₁ z₁).toReal • (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ •
              ∑ m₂ : Fin P.G₀, ∑ z₂ : Z, (P.negDist k₂ m₂ z₂).toReal • P.G2 w z₁ w z₂) := by
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun m₁ _ =>
            Finset.sum_congr rfl fun z₁ _ => by simp only [Finset.smul_sum]
      _ = ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀, ∑ k₂ : Fin P.K, ∑ z₁ : Z, _ :=
          Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
      _ = ∑ k₁ : Fin P.K, ∑ k₂ : Fin P.K, ∑ m₁ : Fin P.G₀, ∑ z₁ : Z, _ :=
          Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm
      _ = ∑ k₂ : Fin P.K, ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀, ∑ z₁ : Z, _ := Finset.sum_comm
  rw [← hswap, ← hpull]

/-- Global gradient equals the average of all `N = K G₀` client gradients
`∇ F(w) = K⁻¹ ∑_k G₀⁻¹ ∑_m ∇ F_{k,m}(w)` (`main.tex:940`). -/
theorem gradient_globalObj_eq_avg (P : FederatedPairwiseObj W Z) (hK : 1 ≤ P.K) (hG : 1 ≤ P.G₀)
    (hψ : Differentiable ℝ (Function.uncurry P.ψ))
    (hh : ∀ z, Differentiable ℝ (fun u => P.h u z)) (w : W) :
    gradient P.globalObj w = ((P.K : ℝ)⁻¹) • ∑ k : Fin P.K, P.groupGrad k w := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hK
  have hGpos : (0 : ℝ) < P.G₀ := Nat.cast_pos.mpr hG
  rw [(P.hasGradientAt_globalObj hK hG hψ hh w).gradient, globalDelta1, globalDelta2]
  simp only [groupGrad, clientGrad, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_smul,
    mul_inv]

end FederatedPairwiseObj

end PairwiseProblem

section PairwiseAssumptionsSec

variable {W Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [Fintype Z]

/-- Assumption 2 (`ass:linear_composition`, `main.tex:1023-1029`) for federated pairwise
optimization. -/
structure PairwiseAssumptions (P : FederatedPairwiseObj W Z)
    (Lψ Lh : NNReal) (Cψ Ch σ D : ℝ) : Prop where
  /-- At least one client group (`K ≥ 1`). -/
  hK : 1 ≤ P.K
  /-- At least one client sampled per group (`M ≥ 1`). -/
  hM1 : 1 ≤ P.M
  /-- Participating clients per round do not exceed group size (`M ≤ G₀`). -/
  hMG : P.M ≤ P.G₀
  /-- Nonnegative Lipschitz constants `C_ψ, C_h ≥ 0`. -/
  hCψ_nonneg : 0 ≤ Cψ
  hCh_nonneg : 0 ≤ Ch
  /-- Nonnegative noise and heterogeneity bounds `σ, D ≥ 0`. -/
  hσ_nonneg : 0 ≤ σ
  hD_nonneg : 0 ≤ D
  /-- `ψ` is jointly differentiable on `ℝ × ℝ` (Assumption 2(i)). -/
  ψ_diff : Differentiable ℝ (Function.uncurry P.ψ)
  /-- `∇₁ ψ` is `L_ψ`-Lipschitz in `(a, b)` (Assumption 2(i)). -/
  ψGrad1_lip : ∀ a₁ b₁ a₂ b₂,
    |P.ψGrad1 a₁ b₁ - P.ψGrad1 a₂ b₂| ≤ (Lψ : ℝ) * (|a₁ - a₂| + |b₁ - b₂|)
  /-- `∇₂ ψ` is `L_ψ`-Lipschitz in `(a, b)` (Assumption 2(i)). -/
  ψGrad2_lip : ∀ a₁ b₁ a₂ b₂,
    |P.ψGrad2 a₁ b₁ - P.ψGrad2 a₂ b₂| ≤ (Lψ : ℝ) * (|a₁ - a₂| + |b₁ - b₂|)
  /-- `ψ` is `C_ψ`-Lipschitz in each argument (`|∇₁ ψ|, |∇₂ ψ| ≤ C_ψ`, Assumption 2(i)). -/
  ψGrad1_bdd : ∀ a b, |P.ψGrad1 a b| ≤ Cψ
  ψGrad2_bdd : ∀ a b, |P.ψGrad2 a b| ≤ Cψ
  /-- Scoring model `h(·; z)` is differentiable (Assumption 2(ii)). -/
  h_diff : ∀ z, Differentiable ℝ (fun w => P.h w z)
  /-- `h(·; z)` is `L_h`-smooth (Assumption 2(ii)). -/
  hGrad_lip : ∀ z w₁ w₂, ‖P.hGrad w₁ z - P.hGrad w₂ z‖ ≤ (Lh : ℝ) * ‖w₁ - w₂‖
  /-- `h(·; z)` is `C_h`-Lipschitz (`‖∇ h(w; z)‖ ≤ C_h`, Assumption 2(ii)). -/
  hGrad_bdd : ∀ z w, ‖P.hGrad w z‖ ≤ Ch
  /-- Bounded stochastic variance of active-passive gradient `G₁` (Assumption 2(iii),
  `main.tex:1026`). -/
  var_G1 : ∀ k m w,
    pmfExp (P.posDist k m) (fun z₁ =>
      (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
        pmfExp (P.negDist k₂ m₂) (fun z₂ => ‖P.G1 w z₁ w z₂ - P.delta1 k m w‖ ^ 2)) ≤ σ ^ 2
  /-- Bounded stochastic variance of active-passive gradient `G₂` (Assumption 2(iii),
  `main.tex:1026`). -/
  var_G2 : ∀ k m w,
    pmfExp (P.negDist k m) (fun z₂ =>
      (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) * ∑ k₁ : Fin P.K, ∑ m₁ : Fin P.G₀,
        pmfExp (P.posDist k₁ m₁) (fun z₁ => ‖P.G2 w z₁ w z₂ - P.delta2 k m w‖ ^ 2)) ≤ σ ^ 2
  /-- Bounded client gradient heterogeneity `‖∇ F_{k,m}(w) - ∇ F(w)‖² ≤ D²` (Assumption 2(iv),
  `main.tex:1027`). -/
  hetero : ∀ k m w, ‖P.clientGrad k m w - gradient P.globalObj w‖ ^ 2 ≤ D ^ 2

/-- Group size is positive (`G₀ ≥ 1`) under `PairwiseAssumptions`. -/
theorem PairwiseAssumptions.hG0 {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) : 1 ≤ P.G₀ :=
  le_trans hA.hM1 hA.hMG

/-- Derived composite Lipschitz constant `L̃ = L_ψ C_h² + C_ψ L_h` for `G₁` and `G₂` in each model
argument (`main.tex:1948`). -/
def pairwiseCompLip (Lψ Lh : NNReal) (Cψ Ch : ℝ) : ℝ :=
  (Lψ : ℝ) * Ch ^ 2 + Cψ * (Lh : ℝ)

/-- Formula for `pairwiseCompLip`. -/
theorem pairwiseCompLip_eq (Lψ Lh : NNReal) (Cψ Ch : ℝ) :
    pairwiseCompLip Lψ Lh Cψ Ch = (Lψ : ℝ) * Ch ^ 2 + Cψ * (Lh : ℝ) := by rfl

/-- Nonnegativity of `pairwiseCompLip`. -/
theorem pairwiseCompLip_nonneg {Lψ Lh : NNReal} {Cψ Ch : ℝ} (hCψ : 0 ≤ Cψ) :
    0 ≤ pairwiseCompLip Lψ Lh Cψ Ch := by
  rw [pairwiseCompLip]
  have h1 : 0 ≤ (Lψ : ℝ) * Ch ^ 2 := mul_nonneg Lψ.coe_nonneg (sq_nonneg Ch)
  have h2 : 0 ≤ Cψ * (Lh : ℝ) := mul_nonneg hCψ Lh.coe_nonneg
  linarith

/-- Mean-value Lipschitz bound `|h(w₁; z) - h(w₂; z)| ≤ C_h ‖w₁ - w₂‖` derived from
Assumption 2(ii). -/
theorem PairwiseAssumptions.h_lip {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) (z : Z) (w₁ w₂ : W) :
    |P.h w₁ z - P.h w₂ z| ≤ Ch * ‖w₁ - w₂‖ := by
  have hf : ∀ w, HasFDerivAt (fun u => P.h u z) (InnerProductSpace.toDual ℝ W (P.hGrad w z)) w :=
    fun w => ((hA.h_diff z w).hasGradientAt).hasFDerivAt
  have hnorm : ∀ w, ‖fderiv ℝ (fun u => P.h u z) w‖ ≤ Ch := fun w => by
    rw [(hf w).fderiv, LinearIsometryEquiv.norm_map]
    exact hA.hGrad_bdd z w
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun w _ => (hA.h_diff z w))
    (fun w _ => hnorm w) convex_univ (Set.mem_univ w₂) (Set.mem_univ w₁)
  simpa only [Real.norm_eq_abs] using h

/-- Joint Lipschitz bound for `G₁(w₁, z₁, w₂, z₂)` derived directly from Assumption 2(i)–(ii):
`‖G₁(w₁, z₁, w₂, z₂) - G₁(u₁, z₁, u₂, z₂)‖ ≤ L̃ ‖w₁ - u₁‖ + (L_ψ C_h²) ‖w₂ - u₂‖`. -/
theorem PairwiseAssumptions.G1_lip {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D)
    (z₁ z₂ : Z) (w₁ u₁ w₂ u₂ : W) :
    ‖P.G1 w₁ z₁ w₂ z₂ - P.G1 u₁ z₁ u₂ z₂‖ ≤
      pairwiseCompLip Lψ Lh Cψ Ch * ‖w₁ - u₁‖ + ((Lψ : ℝ) * Ch ^ 2) * ‖w₂ - u₂‖ := by
  rw [P.G1_eq, P.G1_eq, P.G1Score_eq, P.G1Score_eq]
  have hsplit : P.ψGrad1 (P.h w₁ z₁) (P.h w₂ z₂) • P.hGrad w₁ z₁ -
      P.ψGrad1 (P.h u₁ z₁) (P.h u₂ z₂) • P.hGrad u₁ z₁ =
      (P.ψGrad1 (P.h w₁ z₁) (P.h w₂ z₂) - P.ψGrad1 (P.h u₁ z₁) (P.h u₂ z₂)) • P.hGrad w₁ z₁ +
      P.ψGrad1 (P.h u₁ z₁) (P.h u₂ z₂) • (P.hGrad w₁ z₁ - P.hGrad u₁ z₁) := by
    rw [sub_smul, smul_sub]; abel
  rw [hsplit]
  have h1 : ‖(P.ψGrad1 (P.h w₁ z₁) (P.h w₂ z₂) - P.ψGrad1 (P.h u₁ z₁) (P.h u₂ z₂)) •
      P.hGrad w₁ z₁‖ ≤
      ((Lψ : ℝ) * Ch ^ 2) * ‖w₁ - u₁‖ + ((Lψ : ℝ) * Ch ^ 2) * ‖w₂ - u₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have ha := hA.ψGrad1_lip (P.h w₁ z₁) (P.h w₂ z₂) (P.h u₁ z₁) (P.h u₂ z₂)
    have hb := hA.hGrad_bdd z₁ w₁
    have hc1 := hA.h_lip z₁ w₁ u₁
    have hc2 := hA.h_lip z₂ w₂ u₂
    have hsum : (Lψ : ℝ) * (|P.h w₁ z₁ - P.h u₁ z₁| + |P.h w₂ z₂ - P.h u₂ z₂|) ≤
        (Lψ : ℝ) * (Ch * ‖w₁ - u₁‖ + Ch * ‖w₂ - u₂‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hc1 hc2) Lψ.coe_nonneg
    have hCh := hA.hCh_nonneg
    have hmul : |P.ψGrad1 (P.h w₁ z₁) (P.h w₂ z₂) - P.ψGrad1 (P.h u₁ z₁) (P.h u₂ z₂)| *
        ‖P.hGrad w₁ z₁‖ ≤ ((Lψ : ℝ) * (Ch * ‖w₁ - u₁‖ + Ch * ‖w₂ - u₂‖)) * Ch :=
      mul_le_mul (le_trans ha hsum) hb (norm_nonneg _) (by positivity)
    linarith
  have h2 : ‖P.ψGrad1 (P.h u₁ z₁) (P.h u₂ z₂) • (P.hGrad w₁ z₁ - P.hGrad u₁ z₁)‖ ≤
      (Cψ * (Lh : ℝ)) * ‖w₁ - u₁‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul (hA.ψGrad1_bdd (P.h u₁ z₁) (P.h u₂ z₂))
      (hA.hGrad_lip z₁ w₁ u₁) (norm_nonneg _) hA.hCψ_nonneg
    linarith
  have htri := norm_add_le
    ((P.ψGrad1 (P.h w₁ z₁) (P.h w₂ z₂) - P.ψGrad1 (P.h u₁ z₁) (P.h u₂ z₂)) • P.hGrad w₁ z₁)
    (P.ψGrad1 (P.h u₁ z₁) (P.h u₂ z₂) • (P.hGrad w₁ z₁ - P.hGrad u₁ z₁))
  rw [pairwiseCompLip]
  linarith

/-- Joint Lipschitz bound for `G₂(w₁, z₁, w₂, z₂)` derived directly from Assumption 2(i)–(ii):
`‖G₂(w₁, z₁, w₂, z₂) - G₂(u₁, z₁, u₂, z₂)‖ ≤ (L_ψ C_h²) ‖w₁ - u₁‖ + L̃ ‖w₂ - u₂‖`. -/
theorem PairwiseAssumptions.G2_lip {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D)
    (z₁ z₂ : Z) (w₁ u₁ w₂ u₂ : W) :
    ‖P.G2 w₁ z₁ w₂ z₂ - P.G2 u₁ z₁ u₂ z₂‖ ≤
      ((Lψ : ℝ) * Ch ^ 2) * ‖w₁ - u₁‖ + pairwiseCompLip Lψ Lh Cψ Ch * ‖w₂ - u₂‖ := by
  rw [P.G2_eq, P.G2_eq, P.G2Score_eq, P.G2Score_eq]
  have hsplit : P.ψGrad2 (P.h w₁ z₁) (P.h w₂ z₂) • P.hGrad w₂ z₂ -
      P.ψGrad2 (P.h u₁ z₁) (P.h u₂ z₂) • P.hGrad u₂ z₂ =
      (P.ψGrad2 (P.h w₁ z₁) (P.h w₂ z₂) - P.ψGrad2 (P.h u₁ z₁) (P.h u₂ z₂)) • P.hGrad w₂ z₂ +
      P.ψGrad2 (P.h u₁ z₁) (P.h u₂ z₂) • (P.hGrad w₂ z₂ - P.hGrad u₂ z₂) := by
    rw [sub_smul, smul_sub]; abel
  rw [hsplit]
  have h1 : ‖(P.ψGrad2 (P.h w₁ z₁) (P.h w₂ z₂) - P.ψGrad2 (P.h u₁ z₁) (P.h u₂ z₂)) •
      P.hGrad w₂ z₂‖ ≤
      ((Lψ : ℝ) * Ch ^ 2) * ‖w₁ - u₁‖ + ((Lψ : ℝ) * Ch ^ 2) * ‖w₂ - u₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have ha := hA.ψGrad2_lip (P.h w₁ z₁) (P.h w₂ z₂) (P.h u₁ z₁) (P.h u₂ z₂)
    have hb := hA.hGrad_bdd z₂ w₂
    have hc1 := hA.h_lip z₁ w₁ u₁
    have hc2 := hA.h_lip z₂ w₂ u₂
    have hsum : (Lψ : ℝ) * (|P.h w₁ z₁ - P.h u₁ z₁| + |P.h w₂ z₂ - P.h u₂ z₂|) ≤
        (Lψ : ℝ) * (Ch * ‖w₁ - u₁‖ + Ch * ‖w₂ - u₂‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hc1 hc2) Lψ.coe_nonneg
    have hCh := hA.hCh_nonneg
    have hmul : |P.ψGrad2 (P.h w₁ z₁) (P.h w₂ z₂) - P.ψGrad2 (P.h u₁ z₁) (P.h u₂ z₂)| *
        ‖P.hGrad w₂ z₂‖ ≤ ((Lψ : ℝ) * (Ch * ‖w₁ - u₁‖ + Ch * ‖w₂ - u₂‖)) * Ch :=
      mul_le_mul (le_trans ha hsum) hb (norm_nonneg _) (by positivity)
    linarith
  have h2 : ‖P.ψGrad2 (P.h u₁ z₁) (P.h u₂ z₂) • (P.hGrad w₂ z₂ - P.hGrad u₂ z₂)‖ ≤
      (Cψ * (Lh : ℝ)) * ‖w₂ - u₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul (hA.ψGrad2_bdd (P.h u₁ z₁) (P.h u₂ z₂))
      (hA.hGrad_lip z₂ w₂ u₂) (norm_nonneg _) hA.hCψ_nonneg
    linarith
  have htri := norm_add_le
    ((P.ψGrad2 (P.h w₁ z₁) (P.h w₂ z₂) - P.ψGrad2 (P.h u₁ z₁) (P.h u₂ z₂)) • P.hGrad w₂ z₂)
    (P.ψGrad2 (P.h u₁ z₁) (P.h u₂ z₂) • (P.hGrad w₂ z₂ - P.hGrad u₂ z₂))
  rw [pairwiseCompLip]
  linarith

/-- Under Assumption 2(i)–(ii), the global pairwise objective `F` is smooth with modulus
`L_F = 4 L_ψ C_h² + 2 C_ψ L_h` (so `F(w') ≤ F(w) + ⟪∇ F(w), w' - w⟫ + (L_F / 2) ‖w' - w‖²`). -/
theorem PairwiseAssumptions.globalObj_isSmooth {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) :
    IsSmooth ⟨4 * (Lψ : ℝ) * Ch ^ 2 + 2 * Cψ * (Lh : ℝ), by
        have h1 : 0 ≤ 4 * (Lψ : ℝ) * Ch ^ 2 := by positivity
        have h2 : 0 ≤ 2 * Cψ * (Lh : ℝ) :=
          mul_nonneg (mul_nonneg (by norm_num) hA.hCψ_nonneg) Lh.coe_nonneg
        linarith⟩ P.globalObj := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hGpos : (0 : ℝ) < P.G₀ := Nat.cast_pos.mpr hA.hG0
  have hNpos : (0 : ℝ) < (P.K : ℝ) * (P.G₀ : ℝ) := mul_pos hKpos hGpos
  refine isSmooth_mk
    (fun w => (P.hasGradientAt_globalObj hA.hK hA.hG0 hA.ψ_diff hA.h_diff w).differentiableAt)
    (LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_)
  rw [dist_eq_norm, dist_eq_norm,
    (P.hasGradientAt_globalObj hA.hK hA.hG0 hA.ψ_diff hA.h_diff w₁).gradient,
    (P.hasGradientAt_globalObj hA.hK hA.hG0 hA.ψ_diff hA.h_diff w₂).gradient]
  set L1 : ℝ := pairwiseCompLip Lψ Lh Cψ Ch + (Lψ : ℝ) * Ch ^ 2
  have hd1 : ‖P.globalDelta1 w₁ - P.globalDelta1 w₂‖ ≤ L1 * ‖w₁ - w₂‖ := by
    rw [P.globalDelta1_eq, P.globalDelta1_eq, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le), ← Finset.sum_sub_distrib]
    calc ((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ *
            ‖∑ k₁ : Fin P.K, (∑ m₁ : Fin P.G₀, P.delta1 k₁ m₁ w₁ -
              ∑ m₁ : Fin P.G₀, P.delta1 k₁ m₁ w₂)‖
        ≤ ((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ * ∑ _k₁ : Fin P.K, ∑ _m₁ : Fin P.G₀, (L1 * ‖w₁ - w₂‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k₁ _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m₁ _ => ?_)
          rw [P.delta1_eq, P.delta1_eq, ← pmfExpVec_sub, pmfExpVec_eq_sum]
          calc ‖∑ z₁ : Z, (P.posDist k₁ m₁ z₁).toReal •
                  ((((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
                      pmfExpVec (P.negDist k₂ m₂) (fun z₂ => P.G1 w₁ z₁ w₁ z₂) -
                    (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
                      pmfExpVec (P.negDist k₂ m₂) (fun z₂ => P.G1 w₂ z₁ w₂ z₂))‖
              ≤ ∑ z₁ : Z, (P.posDist k₁ m₁ z₁).toReal * (L1 * ‖w₁ - w₂‖) := by
                refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun z₁ _ => ?_)
                rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le),
                  ← Finset.sum_sub_distrib]
                calc ((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ * _
                    ≤ ((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ *
                        ∑ _k₂ : Fin P.K, ∑ _m₂ : Fin P.G₀, (L1 * ‖w₁ - w₂‖) := by
                      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
                      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k₂ _ => ?_)
                      rw [← Finset.sum_sub_distrib]
                      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m₂ _ => ?_)
                      rw [← pmfExpVec_sub, pmfExpVec_eq_sum]
                      calc ‖∑ z₂ : Z, (P.negDist k₂ m₂ z₂).toReal •
                              (P.G1 w₁ z₁ w₁ z₂ - P.G1 w₂ z₁ w₂ z₂)‖
                          ≤ ∑ z₂ : Z, (P.negDist k₂ m₂ z₂).toReal * (L1 * ‖w₁ - w₂‖) := by
                            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun z₂ _ => ?_)
                            rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
                            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                            have hg := hA.G1_lip z₁ z₂ w₁ w₂ w₁ w₂
                            linarith
                        _ = L1 * ‖w₁ - w₂‖ := by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
                  _ = L1 * ‖w₁ - w₂‖ := by
                      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                      field_simp [hKpos.ne', hGpos.ne']
            _ = L1 * ‖w₁ - w₂‖ := by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
      _ = L1 * ‖w₁ - w₂‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hKpos.ne', hGpos.ne']
  have hd2 : ‖P.globalDelta2 w₁ - P.globalDelta2 w₂‖ ≤ L1 * ‖w₁ - w₂‖ := by
    rw [P.globalDelta2_eq, P.globalDelta2_eq, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le), ← Finset.sum_sub_distrib]
    calc ((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ *
            ‖∑ k₁ : Fin P.K, (∑ m₁ : Fin P.G₀, P.delta2 k₁ m₁ w₁ -
              ∑ m₁ : Fin P.G₀, P.delta2 k₁ m₁ w₂)‖
        ≤ ((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ * ∑ _k₁ : Fin P.K, ∑ _m₁ : Fin P.G₀, (L1 * ‖w₁ - w₂‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k₁ _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m₁ _ => ?_)
          rw [P.delta2_eq, P.delta2_eq, ← pmfExpVec_sub, pmfExpVec_eq_sum]
          calc ‖∑ z₂ : Z, (P.negDist k₁ m₁ z₂).toReal •
                  ((((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
                      pmfExpVec (P.posDist k₂ m₂) (fun z₁ => P.G2 w₁ z₁ w₁ z₂) -
                    (((P.K : ℝ) * (P.G₀ : ℝ))⁻¹) • ∑ k₂ : Fin P.K, ∑ m₂ : Fin P.G₀,
                      pmfExpVec (P.posDist k₂ m₂) (fun z₁ => P.G2 w₂ z₁ w₂ z₂))‖
              ≤ ∑ z₂ : Z, (P.negDist k₁ m₁ z₂).toReal * (L1 * ‖w₁ - w₂‖) := by
                refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun z₂ _ => ?_)
                rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le),
                  ← Finset.sum_sub_distrib]
                calc ((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ * _
                    ≤ ((P.K : ℝ) * (P.G₀ : ℝ))⁻¹ *
                        ∑ _k₂ : Fin P.K, ∑ _m₂ : Fin P.G₀, (L1 * ‖w₁ - w₂‖) := by
                      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
                      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k₂ _ => ?_)
                      rw [← Finset.sum_sub_distrib]
                      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m₂ _ => ?_)
                      rw [← pmfExpVec_sub, pmfExpVec_eq_sum]
                      calc ‖∑ z₁ : Z, (P.posDist k₂ m₂ z₁).toReal •
                              (P.G2 w₁ z₁ w₁ z₂ - P.G2 w₂ z₁ w₂ z₂)‖
                          ≤ ∑ z₁ : Z, (P.posDist k₂ m₂ z₁).toReal * (L1 * ‖w₁ - w₂‖) := by
                            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun z₁ _ => ?_)
                            rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
                            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                            have hg := hA.G2_lip z₁ z₂ w₁ w₂ w₁ w₂
                            linarith
                        _ = L1 * ‖w₁ - w₂‖ := by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
                  _ = L1 * ‖w₁ - w₂‖ := by
                      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                      field_simp [hKpos.ne', hGpos.ne']
            _ = L1 * ‖w₁ - w₂‖ := by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
      _ = L1 * ‖w₁ - w₂‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hKpos.ne', hGpos.ne']
  have hsub : (P.globalDelta1 w₁ + P.globalDelta2 w₁) - (P.globalDelta1 w₂ + P.globalDelta2 w₂) =
      (P.globalDelta1 w₁ - P.globalDelta1 w₂) + (P.globalDelta2 w₁ - P.globalDelta2 w₂) := by abel
  rw [hsub]
  have htri := norm_add_le (P.globalDelta1 w₁ - P.globalDelta1 w₂)
    (P.globalDelta2 w₁ - P.globalDelta2 w₂)
  have hL : 2 * L1 = 4 * (Lψ : ℝ) * Ch ^ 2 + 2 * Cψ * (Lh : ℝ) := by
    simp only [L1, pairwiseCompLip]; ring
  have hmul : (4 * (Lψ : ℝ) * Ch ^ 2 + 2 * Cψ * (Lh : ℝ)) * ‖w₁ - w₂‖ =
      L1 * ‖w₁ - w₂‖ + L1 * ‖w₁ - w₂‖ := by rw [← hL]; ring
  change ‖(P.globalDelta1 w₁ - P.globalDelta1 w₂) + (P.globalDelta2 w₁ - P.globalDelta2 w₂)‖ ≤
    (4 * (Lψ : ℝ) * Ch ^ 2 + 2 * Cψ * (Lh : ℝ)) * ‖w₁ - w₂‖
  linarith

end PairwiseAssumptionsSec

section OSFPAlgorithm

/-- Canonical order-preserving enumeration of the `M`-element active client subset `S`. -/
def subsetEnum {G₀ M : ℕ} (S : SubsetCard G₀ M) (j : Fin M) : Fin G₀ :=
  (S.1.orderEmbOfFin S.2) j

/-- Slot index `(k, j, t)` indexing the `K * M * I` prediction entries collected in one OSFP
epoch (`main.tex:958, 978`). -/
abbrev OsfpSlot (K M I : ℕ) : Type := Fin K × Fin M × Fin I

/-- Random draws in one OSFP epoch (`Algorithm 3`, `main.tex:964-1007`):
without-replacement active subsets `S k`, local positive samples `z₁`, local negative samples `z₂`,
and two uniform random permutations `π₁, π₂` shuffling the previous epoch's passive buffers
`ℋ_2^{e-1}` and `ℋ_1^{e-1}` without replacement across all `K M I` slots. -/
@[ext]
structure OsfpEpochSample (K G₀ M I : ℕ) (Z : Type*) where
  /-- Without-replacement `M`-element active client subsets `S^{e,k}` for each group `k`. -/
  S : Fin K → SubsetCard G₀ M
  /-- Local positive samples `z₁^{k,m,t}` for each group, client, and local step. -/
  z₁ : Fin K → Fin G₀ → Fin I → Z
  /-- Local negative samples `z₂^{k,m,t}` for each group, client, and local step. -/
  z₂ : Fin K → Fin G₀ → Fin I → Z
  /-- Uniform random permutation shuffling the passive negative buffer `ℋ_2^{e-1}`. -/
  π₁ : Equiv.Perm (OsfpSlot K M I)
  /-- Uniform random permutation shuffling the passive positive buffer `ℋ_1^{e-1}`. -/
  π₂ : Equiv.Perm (OsfpSlot K M I)

/-- `Fintype` instance for `OsfpEpochSample`. -/
noncomputable instance instFintypeOsfpEpochSample (K G₀ M I : ℕ) (Z : Type*) [Fintype Z] :
    Fintype (OsfpEpochSample K G₀ M I Z) :=
  @Fintype.ofEquiv _ _
    (@instFintypeProd _ _
      (@instFintypeProd _ _ inferInstance inferInstance)
      (@instFintypeProd _ _ inferInstance
        (@instFintypeProd _ _ Equiv.instFintype Equiv.instFintype)))
    { toFun := fun ⟨⟨S, z₁⟩, ⟨z₂, ⟨π₁, π₂⟩⟩⟩ => ⟨S, z₁, z₂, π₁, π₂⟩
      invFun := fun ω => ⟨⟨ω.S, ω.z₁⟩, ⟨ω.z₂, ⟨ω.π₁, ω.π₂⟩⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }

variable {W Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [Fintype Z]

/-- One-epoch probability mass function for OSFP (`Algorithm 3`, `main.tex:971-997`). -/
noncomputable def FederatedPairwiseObj.osfpEpochDist (P : FederatedPairwiseObj W Z)
    (I : ℕ) (hM : P.M ≤ P.G₀) : PMF (OsfpEpochSample P.K P.G₀ P.M I Z) :=
  (Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hM).bind fun S =>
  (Cslib.Probability.PMF.pi fun k : Fin P.K =>
    Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
      Cslib.Probability.PMF.pi fun _ : Fin I => P.posDist k m).bind fun z₁ =>
  (Cslib.Probability.PMF.pi fun k : Fin P.K =>
    Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
      Cslib.Probability.PMF.pi fun _ : Fin I => P.negDist k m).bind fun z₂ =>
  (uniformOfFintype (Equiv.Perm (OsfpSlot P.K P.M I))).bind fun π₁ =>
  (uniformOfFintype (Equiv.Perm (OsfpSlot P.K P.M I))).map fun π₂ =>
    ⟨S, z₁, z₂, π₁, π₂⟩

/-- Multi-epoch noise PMF for `E + 1` independent OSFP epochs: epoch `0` builds the initial
passive buffers `ℋ_1^0, ℋ_2^0` at fixed `w₀` (`main.tex:968`), and epochs `1, ..., E` perform the
`E` active-passive optimization cycles (`main.tex:969-981`). -/
noncomputable def FederatedPairwiseObj.osfpStageNoisePMF (P : FederatedPairwiseObj W Z)
    (E I : ℕ) (hM : P.M ≤ P.G₀) : PMF (Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) :=
  Cslib.Probability.PMF.pi fun _ : Fin (E + 1) => P.osfpEpochDist I hM

/-- Local client updates inside OSFP (`main.tex:986-1004`), given passive negative scores `buf₂`
and passive positive scores `buf₁` from the previous epoch, returning `w^{e,k}_{m,t}` for `t ≤
  I`. -/
noncomputable def FederatedPairwiseObj.osfpLocalIter (P : FederatedPairwiseObj W Z)
    (η : ℝ) {I : ℕ} (k : Fin P.K) (j : Fin P.M) (m : Fin P.G₀)
    (z₁ z₂ : Fin I → Z)
    (buf₁ buf₂ : OsfpSlot P.K P.M I → ℝ)
    (π₁ π₂ : Equiv.Perm (OsfpSlot P.K P.M I)) (w₀ : W) : ℕ → W
  | 0 => w₀
  | t + 1 =>
    let wt := P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ t
    if ht : t < I then
      let slot : OsfpSlot P.K P.M I := (k, j, ⟨t, ht⟩)
      wt - η • (P.G1Score wt (z₁ ⟨t, ht⟩) (buf₂ (π₁ slot)) +
        P.G2Score (buf₁ (π₂ slot)) wt (z₂ ⟨t, ht⟩))
    else wt

/-- Group-level prefix model `w^{e, k}` after visiting groups `0, ..., k - 1` of an OSFP epoch. -/
noncomputable def FederatedPairwiseObj.osfpGroupPrefix (P : FederatedPairwiseObj W Z)
    (η : ℝ) {I : ℕ} (ω : OsfpEpochSample P.K P.G₀ P.M I Z)
    (buf₁ buf₂ : OsfpSlot P.K P.M I → ℝ) (w₀ : W) : ℕ → W
  | 0 => w₀
  | k + 1 =>
    let wk := P.osfpGroupPrefix η ω buf₁ buf₂ w₀ k
    if hk : k < P.K then
      let kk : Fin P.K := ⟨k, hk⟩
      let S := ω.S kk
      ((P.M : ℝ)⁻¹) • ∑ j : Fin P.M,
        let m := subsetEnum S j
        P.osfpLocalIter η kk j m (ω.z₁ kk m) (ω.z₂ kk m) buf₁ buf₂ ω.π₁ ω.π₂ wk I
    else wk

/-- Prediction buffers `(ℋ_1^{e+1}, ℋ_2^{e+1})` produced during an OSFP epoch (`main.tex:999`). -/
noncomputable def FederatedPairwiseObj.osfpEpochBuffers (P : FederatedPairwiseObj W Z)
    (η : ℝ) {I : ℕ} (ω : OsfpEpochSample P.K P.G₀ P.M I Z)
    (buf₁ buf₂ : OsfpSlot P.K P.M I → ℝ) (w₀ : W) :
    (OsfpSlot P.K P.M I → ℝ) × (OsfpSlot P.K P.M I → ℝ) :=
  (fun slot =>
    let k := slot.1; let j := slot.2.1; let t := slot.2.2
    let m := subsetEnum (ω.S k) j
    let wk := P.osfpGroupPrefix η ω buf₁ buf₂ w₀ k.1
    let wt := P.osfpLocalIter η k j m (ω.z₁ k m) (ω.z₂ k m) buf₁ buf₂ ω.π₁ ω.π₂ wk t.1
    P.h wt (ω.z₁ k m t),
   fun slot =>
    let k := slot.1; let j := slot.2.1; let t := slot.2.2
    let m := subsetEnum (ω.S k) j
    let wk := P.osfpGroupPrefix η ω buf₁ buf₂ w₀ k.1
    let wt := P.osfpLocalIter η k j m (ω.z₁ k m) (ω.z₂ k m) buf₁ buf₂ ω.π₁ ω.π₂ wk t.1
    P.h wt (ω.z₂ k m t))

/-- Initial passive prediction buffers `(ℋ_1^0, ℋ_2^0)` computed at fixed `w₀` in the initial
epoch (`main.tex:968, 993-994`). -/
noncomputable def FederatedPairwiseObj.osfpInitBuffers (P : FederatedPairwiseObj W Z)
    {I : ℕ} (ω₀ : OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W) :
    (OsfpSlot P.K P.M I → ℝ) × (OsfpSlot P.K P.M I → ℝ) :=
  (fun slot => P.h w₀ (ω₀.z₁ slot.1 (subsetEnum (ω₀.S slot.1) slot.2.1) slot.2.2),
   fun slot => P.h w₀ (ω₀.z₂ slot.1 (subsetEnum (ω₀.S slot.1) slot.2.1) slot.2.2))

/-- Joint epoch state `(w^{e, 0}, ℋ_1^e, ℋ_2^e)` of OSFP for `e = 0, ..., E` (`Algorithm 3`). -/
noncomputable def FederatedPairwiseObj.osfpEpochState (P : FederatedPairwiseObj W Z)
    (η : ℝ) {E I : ℕ} (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W) :
    ℕ → W × (OsfpSlot P.K P.M I → ℝ) × (OsfpSlot P.K P.M I → ℝ)
  | 0 =>
    let bufs := P.osfpInitBuffers (ω 0) w₀
    (w₀, bufs.1, bufs.2)
  | e + 1 =>
    let st := P.osfpEpochState η ω w₀ e
    if he : e < E then
      let ωe := ω ⟨e + 1, Nat.succ_lt_succ he⟩
      let wNext := P.osfpGroupPrefix η ωe st.2.1 st.2.2 st.1 P.K
      let bufsNext := P.osfpEpochBuffers η ωe st.2.1 st.2.2 st.1
      (wNext, bufsNext.1, bufsNext.2)
    else st

/-- Epoch-boundary model iterate `w^{e, 0}` of OSFP. -/
noncomputable def FederatedPairwiseObj.osfpEpochIter (P : FederatedPairwiseObj W Z)
    (η : ℝ) {E I : ℕ} (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W) (e : ℕ) : W :=
  (P.osfpEpochState η ω w₀ e).1

/-- Local client iterate `w^{e, k}_{j, t}` inside optimization epoch `e ∈ Fin E`. -/
noncomputable def FederatedPairwiseObj.osfpClientIter (P : FederatedPairwiseObj W Z)
    (η : ℝ) {E I : ℕ} (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W)
    (e : Fin E) (slot : OsfpSlot P.K P.M I) : W :=
  let st := P.osfpEpochState η ω w₀ e.1
  let ωe := ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩
  let wk := P.osfpGroupPrefix η ωe st.2.1 st.2.2 st.1 slot.1.1
  let m := subsetEnum (ωe.S slot.1) slot.2.1
  P.osfpLocalIter η slot.1 slot.2.1 m (ωe.z₁ slot.1 m) (ωe.z₂ slot.1 m)
    st.2.1 st.2.2 ωe.π₁ ωe.π₂ wk slot.2.2.1

/-- Randomized OSFP stage output distribution (`w^{ê, 0}` with `ê` uniform in `Fin E`, used in
Algorithm 4 `CyCP-Pairwise` under nonconvex PL). -/
noncomputable def FederatedPairwiseObj.osfpRandOutputPMF (P : FederatedPairwiseObj W Z)
    (η : ℝ) (E I : ℕ) (hE : 1 ≤ E) (hM : P.M ≤ P.G₀) (w₀ : W) : PMF W :=
  have : Nonempty (Fin E) := ⟨⟨0, hE⟩⟩
  (P.osfpStageNoisePMF E I hM).bind fun ω =>
    (uniformOfFintype (Fin E)).map fun e => P.osfpEpochIter η ω w₀ e.1

/-- Multi-stage CyCP-Pairwise distribution (`Algorithm 4`, `main.tex:1009-1019`) after `s`
stages. -/
noncomputable def FederatedPairwiseObj.cycpPairwisePMF (P : FederatedPairwiseObj W Z)
    (ηs : ℕ → ℝ) (Es Is : ℕ → ℕ) (hE : ∀ s, 1 ≤ Es s) (hM : P.M ≤ P.G₀) (w₀ : W) : ℕ → PMF W
  | 0 => PMF.pure w₀
  | s + 1 =>
    (P.cycpPairwisePMF ηs Es Is hE hM w₀ s).bind fun w =>
      P.osfpRandOutputPMF (ηs s) (Es s) (Is s) (hE s) hM w

/-- Exact displacement after `t ≤ I` local steps of OSFP. -/
theorem FederatedPairwiseObj.osfpLocalIter_sub (P : FederatedPairwiseObj W Z)
    (η : ℝ) {I : ℕ} (k : Fin P.K) (j : Fin P.M) (m : Fin P.G₀)
    (z₁ z₂ : Fin I → Z) (buf₁ buf₂ : OsfpSlot P.K P.M I → ℝ)
    (π₁ π₂ : Equiv.Perm (OsfpSlot P.K P.M I)) (w₀ : W) (t : ℕ) (ht : t ≤ I) :
    P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ t - w₀ =
      -(η • ∑ s : Fin I, if s.1 < t then
        let ws := P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ s.1
        P.G1Score ws (z₁ s) (buf₂ (π₁ (k, j, s))) +
        P.G2Score (buf₁ (π₂ (k, j, s))) ws (z₂ s) else 0) := by
  induction t with
  | zero =>
    simp only [osfpLocalIter, sub_self, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero,
      smul_zero, neg_zero]
  | succ r ih =>
    have hr : r < I := Nat.lt_of_succ_le ht
    have ihr := ih hr.le
    have hstep : P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ (r + 1) =
        P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ r -
          η • (P.G1Score (P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ r)
              (z₁ ⟨r, hr⟩) (buf₂ (π₁ (k, j, ⟨r, hr⟩))) +
            P.G2Score (buf₁ (π₂ (k, j, ⟨r, hr⟩)))
              (P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ r) (z₂ ⟨r, hr⟩)) := by
      simp only [osfpLocalIter, hr, ↓reduceDIte]
    have hsum : (∑ s : Fin I, if s.1 < r + 1 then
          let ws := P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ s.1
          P.G1Score ws (z₁ s) (buf₂ (π₁ (k, j, s))) +
          P.G2Score (buf₁ (π₂ (k, j, s))) ws (z₂ s) else 0) =
        (∑ s : Fin I, if s.1 < r then
          let ws := P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ s.1
          P.G1Score ws (z₁ s) (buf₂ (π₁ (k, j, s))) +
          P.G2Score (buf₁ (π₂ (k, j, s))) ws (z₂ s) else 0) +
        (P.G1Score (P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ r)
            (z₁ ⟨r, hr⟩) (buf₂ (π₁ (k, j, ⟨r, hr⟩))) +
          P.G2Score (buf₁ (π₂ (k, j, ⟨r, hr⟩)))
            (P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ r) (z₂ ⟨r, hr⟩)) := by
      have hterm : ∀ s : Fin I,
          (if s.1 < r + 1 then
            let ws := P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ s.1
            P.G1Score ws (z₁ s) (buf₂ (π₁ (k, j, s))) +
            P.G2Score (buf₁ (π₂ (k, j, s))) ws (z₂ s) else 0) =
          (if s.1 < r then
            let ws := P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ s.1
            P.G1Score ws (z₁ s) (buf₂ (π₁ (k, j, s))) +
            P.G2Score (buf₁ (π₂ (k, j, s))) ws (z₂ s) else 0) +
          (if s = ⟨r, hr⟩ then
            P.G1Score (P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ r)
              (z₁ ⟨r, hr⟩) (buf₂ (π₁ (k, j, ⟨r, hr⟩))) +
            P.G2Score (buf₁ (π₂ (k, j, ⟨r, hr⟩)))
              (P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ r) (z₂ ⟨r, hr⟩) else 0) :=
        fun s => by
          by_cases hs : s.1 < r
          · have hs1 : s.1 < r + 1 := Nat.lt_succ_of_lt hs
            have hsne : s ≠ ⟨r, hr⟩ := fun h => by subst h; exact Nat.lt_irrefl r hs
            simp only [hs, hs1, hsne, ↓reduceIte, add_zero]
          · by_cases hseq : s = ⟨r, hr⟩
            · subst hseq; simp only [Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, zero_add]
            · have hsne : s.1 ≠ r := fun h => hseq (Fin.ext h)
              have hs1 : ¬ s.1 < r + 1 := by omega
              simp only [hs, hs1, hseq, ↓reduceIte, add_zero]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsm : η • ((∑ s : Fin I, if s.1 < r then
          let ws := P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ s.1
          P.G1Score ws (z₁ s) (buf₂ (π₁ (k, j, s))) +
          P.G2Score (buf₁ (π₂ (k, j, s))) ws (z₂ s) else 0) +
        (P.G1Score (P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ r)
            (z₁ ⟨r, hr⟩) (buf₂ (π₁ (k, j, ⟨r, hr⟩))) +
          P.G2Score (buf₁ (π₂ (k, j, ⟨r, hr⟩)))
            (P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ r) (z₂ ⟨r, hr⟩))) =
        η • (∑ s : Fin I, if s.1 < r then
          let ws := P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ s.1
          P.G1Score ws (z₁ s) (buf₂ (π₁ (k, j, s))) +
          P.G2Score (buf₁ (π₂ (k, j, s))) ws (z₂ s) else 0) +
        η • (P.G1Score (P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ r)
            (z₁ ⟨r, hr⟩) (buf₂ (π₁ (k, j, ⟨r, hr⟩))) +
          P.G2Score (buf₁ (π₂ (k, j, ⟨r, hr⟩)))
            (P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ r) (z₂ ⟨r, hr⟩)) := smul_add _ _ _
    rw [hstep, hsum, hsm, neg_add]
    have hdiff : P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ r -
        η • (P.G1Score (P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ r)
            (z₁ ⟨r, hr⟩) (buf₂ (π₁ (k, j, ⟨r, hr⟩))) +
          P.G2Score (buf₁ (π₂ (k, j, ⟨r, hr⟩)))
            (P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ r) (z₂ ⟨r, hr⟩)) - w₀ =
        (P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ r - w₀) -
          η • (P.G1Score (P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ r)
            (z₁ ⟨r, hr⟩) (buf₂ (π₁ (k, j, ⟨r, hr⟩))) +
          P.G2Score (buf₁ (π₂ (k, j, ⟨r, hr⟩)))
            (P.osfpLocalIter η k j m z₁ z₂ buf₁ buf₂ π₁ π₂ w₀ r) (z₂ ⟨r, hr⟩)) := by abel
    rw [hdiff, ihr, sub_eq_add_neg]

/-- Exact group-prefix displacement after `r ≤ K` groups in an OSFP epoch. -/
theorem FederatedPairwiseObj.osfpGroupPrefix_sub (P : FederatedPairwiseObj W Z)
    (η : ℝ) {I : ℕ} (hM1 : 1 ≤ P.M) (ω : OsfpEpochSample P.K P.G₀ P.M I Z)
    (buf₁ buf₂ : OsfpSlot P.K P.M I → ℝ) (w₀ : W) (r : ℕ) (hr : r ≤ P.K) :
    P.osfpGroupPrefix η ω buf₁ buf₂ w₀ r - w₀ =
      -(η * (P.M : ℝ)⁻¹) • ∑ k : Fin P.K, if k.1 < r then
        ∑ j : Fin P.M, ∑ t : Fin I,
          let m := subsetEnum (ω.S k) j
          let wk := P.osfpGroupPrefix η ω buf₁ buf₂ w₀ k.1
          let wt := P.osfpLocalIter η k j m (ω.z₁ k m) (ω.z₂ k m)
            buf₁ buf₂ ω.π₁ ω.π₂ wk t.1
          P.G1Score wt (ω.z₁ k m t) (buf₂ (ω.π₁ (k, j, t))) +
          P.G2Score (buf₁ (ω.π₂ (k, j, t))) wt (ω.z₂ k m t) else 0 := by
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hM1
  induction r with
  | zero =>
    simp only [osfpGroupPrefix, sub_self, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero,
      smul_zero]
  | succ q ih =>
    have hqK : q < P.K := Nat.lt_of_succ_le hr
    have ihq := ih hqK.le
    let kq : Fin P.K := ⟨q, hqK⟩
    let wq := P.osfpGroupPrefix η ω buf₁ buf₂ w₀ q
    have hround : P.osfpGroupPrefix η ω buf₁ buf₂ w₀ (q + 1) - wq =
        -(η * (P.M : ℝ)⁻¹) • ∑ j : Fin P.M, ∑ t : Fin I,
          let m := subsetEnum (ω.S kq) j
          let wt := P.osfpLocalIter η kq j m (ω.z₁ kq m) (ω.z₂ kq m)
            buf₁ buf₂ ω.π₁ ω.π₂ wq t.1
          P.G1Score wt (ω.z₁ kq m t) (buf₂ (ω.π₁ (kq, j, t))) +
          P.G2Score (buf₁ (ω.π₂ (kq, j, t))) wt (ω.z₂ kq m t) := by
      have hdef : P.osfpGroupPrefix η ω buf₁ buf₂ w₀ (q + 1) =
          ((P.M : ℝ)⁻¹) • ∑ j : Fin P.M,
            P.osfpLocalIter η kq j (subsetEnum (ω.S kq) j)
              (ω.z₁ kq (subsetEnum (ω.S kq) j)) (ω.z₂ kq (subsetEnum (ω.S kq) j))
              buf₁ buf₂ ω.π₁ ω.π₂ wq I := by
        simp only [osfpGroupPrefix, hqK, ↓reduceDIte, kq, wq]
      rw [hdef]
      have hsub_avg : ((P.M : ℝ)⁻¹) • ∑ j : Fin P.M,
            P.osfpLocalIter η kq j (subsetEnum (ω.S kq) j)
              (ω.z₁ kq (subsetEnum (ω.S kq) j)) (ω.z₂ kq (subsetEnum (ω.S kq) j))
              buf₁ buf₂ ω.π₁ ω.π₂ wq I - wq =
          ((P.M : ℝ)⁻¹) • ∑ j : Fin P.M,
            (P.osfpLocalIter η kq j (subsetEnum (ω.S kq) j)
              (ω.z₁ kq (subsetEnum (ω.S kq) j)) (ω.z₂ kq (subsetEnum (ω.S kq) j))
              buf₁ buf₂ ω.π₁ ω.π₂ wq I - wq) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hMpos.ne', one_smul]
      rw [hsub_avg]
      have hloc : ∀ j : Fin P.M,
          P.osfpLocalIter η kq j (subsetEnum (ω.S kq) j)
            (ω.z₁ kq (subsetEnum (ω.S kq) j)) (ω.z₂ kq (subsetEnum (ω.S kq) j))
            buf₁ buf₂ ω.π₁ ω.π₂ wq I - wq =
          -(η • ∑ t : Fin I,
            let m := subsetEnum (ω.S kq) j
            let wt := P.osfpLocalIter η kq j m (ω.z₁ kq m) (ω.z₂ kq m)
              buf₁ buf₂ ω.π₁ ω.π₂ wq t.1
            P.G1Score wt (ω.z₁ kq m t) (buf₂ (ω.π₁ (kq, j, t))) +
            P.G2Score (buf₁ (ω.π₂ (kq, j, t))) wt (ω.z₂ kq m t)) := fun j => by
        simpa only [Fin.is_lt, ↓reduceIte] using
          P.osfpLocalIter_sub η kq j (subsetEnum (ω.S kq) j)
            (ω.z₁ kq (subsetEnum (ω.S kq) j)) (ω.z₂ kq (subsetEnum (ω.S kq) j))
            buf₁ buf₂ ω.π₁ ω.π₂ wq I le_rfl
      rw [Finset.sum_congr rfl fun j _ => hloc j, Finset.sum_neg_distrib, ← Finset.smul_sum,
        smul_neg, smul_smul, neg_smul, mul_comm]
    have hsum : (∑ k : Fin P.K, if k.1 < q + 1 then
          ∑ j : Fin P.M, ∑ t : Fin I,
            let m := subsetEnum (ω.S k) j
            let wk := P.osfpGroupPrefix η ω buf₁ buf₂ w₀ k.1
            let wt := P.osfpLocalIter η k j m (ω.z₁ k m) (ω.z₂ k m)
              buf₁ buf₂ ω.π₁ ω.π₂ wk t.1
            P.G1Score wt (ω.z₁ k m t) (buf₂ (ω.π₁ (k, j, t))) +
            P.G2Score (buf₁ (ω.π₂ (k, j, t))) wt (ω.z₂ k m t) else 0) =
        (∑ k : Fin P.K, if k.1 < q then
          ∑ j : Fin P.M, ∑ t : Fin I,
            let m := subsetEnum (ω.S k) j
            let wk := P.osfpGroupPrefix η ω buf₁ buf₂ w₀ k.1
            let wt := P.osfpLocalIter η k j m (ω.z₁ k m) (ω.z₂ k m)
              buf₁ buf₂ ω.π₁ ω.π₂ wk t.1
            P.G1Score wt (ω.z₁ k m t) (buf₂ (ω.π₁ (k, j, t))) +
            P.G2Score (buf₁ (ω.π₂ (k, j, t))) wt (ω.z₂ k m t) else 0) +
        ∑ j : Fin P.M, ∑ t : Fin I,
          let m := subsetEnum (ω.S kq) j
          let wt := P.osfpLocalIter η kq j m (ω.z₁ kq m) (ω.z₂ kq m)
            buf₁ buf₂ ω.π₁ ω.π₂ wq t.1
          P.G1Score wt (ω.z₁ kq m t) (buf₂ (ω.π₁ (kq, j, t))) +
          P.G2Score (buf₁ (ω.π₂ (kq, j, t))) wt (ω.z₂ kq m t) := by
      have hterm : ∀ k : Fin P.K,
          (if k.1 < q + 1 then
            ∑ j : Fin P.M, ∑ t : Fin I,
              let m := subsetEnum (ω.S k) j
              let wk := P.osfpGroupPrefix η ω buf₁ buf₂ w₀ k.1
              let wt := P.osfpLocalIter η k j m (ω.z₁ k m) (ω.z₂ k m)
                buf₁ buf₂ ω.π₁ ω.π₂ wk t.1
              P.G1Score wt (ω.z₁ k m t) (buf₂ (ω.π₁ (k, j, t))) +
              P.G2Score (buf₁ (ω.π₂ (k, j, t))) wt (ω.z₂ k m t) else 0) =
          (if k.1 < q then
            ∑ j : Fin P.M, ∑ t : Fin I,
              let m := subsetEnum (ω.S k) j
              let wk := P.osfpGroupPrefix η ω buf₁ buf₂ w₀ k.1
              let wt := P.osfpLocalIter η k j m (ω.z₁ k m) (ω.z₂ k m)
                buf₁ buf₂ ω.π₁ ω.π₂ wk t.1
              P.G1Score wt (ω.z₁ k m t) (buf₂ (ω.π₁ (k, j, t))) +
              P.G2Score (buf₁ (ω.π₂ (k, j, t))) wt (ω.z₂ k m t) else 0) +
          (if k = kq then
            ∑ j : Fin P.M, ∑ t : Fin I,
              let m := subsetEnum (ω.S kq) j
              let wt := P.osfpLocalIter η kq j m (ω.z₁ kq m) (ω.z₂ kq m)
                buf₁ buf₂ ω.π₁ ω.π₂ wq t.1
              P.G1Score wt (ω.z₁ kq m t) (buf₂ (ω.π₁ (kq, j, t))) +
              P.G2Score (buf₁ (ω.π₂ (kq, j, t))) wt (ω.z₂ kq m t) else 0) := fun k => by
        by_cases hk : k.1 < q
        · have hk1 : k.1 < q + 1 := Nat.lt_succ_of_lt hk
          have hkne : k ≠ kq := fun h => by subst h; exact Nat.lt_irrefl q hk
          simp only [hk, hk1, hkne, ↓reduceIte, add_zero]
        · by_cases hkeq : k = kq
          · subst hkeq; simp only [kq, wq, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, zero_add]
          · have hkne : k.1 ≠ q := fun h => hkeq (Fin.ext h)
            have hk1 : ¬ k.1 < q + 1 := by omega
            simp only [hk, hk1, hkeq, ↓reduceIte, add_zero]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have htel : P.osfpGroupPrefix η ω buf₁ buf₂ w₀ (q + 1) - w₀ =
        (P.osfpGroupPrefix η ω buf₁ buf₂ w₀ (q + 1) - wq) + (wq - w₀) := by abel
    rw [htel, hround, ihq, hsum, smul_add, add_comm]

/-- Finite support of `osfpRandOutputPMF`. -/
theorem FederatedPairwiseObj.support_finite_osfpRandOutputPMF (P : FederatedPairwiseObj W Z)
    (η : ℝ) (E I : ℕ) (hE : 1 ≤ E) (hM : P.M ≤ P.G₀) (w₀ : W) :
    (P.osfpRandOutputPMF η E I hE hM w₀).support.Finite := by
  have : Nonempty (Fin E) := ⟨⟨0, hE⟩⟩
  rw [osfpRandOutputPMF]
  exact pmf_support_finite_bind _ (Set.toFinite _) _ fun _ => pmf_support_finite_map _ _

/-- Finite support of `cycpPairwisePMF` at every stage `s`. -/
theorem FederatedPairwiseObj.support_finite_cycpPairwisePMF (P : FederatedPairwiseObj W Z)
    (ηs : ℕ → ℝ) (Es Is : ℕ → ℕ) (hE : ∀ s, 1 ≤ Es s) (hM : P.M ≤ P.G₀) (w₀ : W) (s : ℕ) :
    (P.cycpPairwisePMF ηs Es Is hE hM w₀ s).support.Finite := by
  induction s with
  | zero =>
    rw [cycpPairwisePMF, PMF.support_pure]
    exact Set.finite_singleton _
  | succ k ih =>
    rw [cycpPairwisePMF]
    exact pmf_support_finite_bind _ ih _ fun w =>
      P.support_finite_osfpRandOutputPMF _ _ _ _ _ _

/-- Expectation over `osfpRandOutputPMF` equals the uniform epoch average over `Fin E`. -/
theorem FederatedPairwiseObj.pmfExpInf_osfpRandOutputPMF (P : FederatedPairwiseObj W Z)
    (η : ℝ) (E I : ℕ) (hE : 1 ≤ E) (hM : P.M ≤ P.G₀) (w₀ : W) (f : W → ℝ) :
    pmfExpInf (P.osfpRandOutputPMF η E I hE hM w₀) f =
      ((E : ℝ)⁻¹) * ∑ e : Fin E,
        pmfExp (P.osfpStageNoisePMF E I hM) (fun ω => f (P.osfpEpochIter η ω w₀ e.1)) := by
  have : Nonempty (Fin E) := ⟨⟨0, hE⟩⟩
  rw [osfpRandOutputPMF,
    pmfExpInf_bind_of_finite _ (Set.toFinite _) _ (fun _ => pmf_support_finite_map _ _),
    pmfExpInf_eq_pmfExp]
  have hinner : ∀ ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z,
      pmfExpInf ((uniformOfFintype (Fin E)).map fun e => P.osfpEpochIter η ω w₀ e.1) f =
        ((E : ℝ)⁻¹) * ∑ e : Fin E, f (P.osfpEpochIter η ω w₀ e.1) := fun ω => by
    rw [pmfExpInf_map_of_fintype, pmfExp_eq_sum]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.mul_sum]
  simp_rw [hinner]
  rw [pmfExp_const_mul, pmfExp_sum]

/-- Base stage of `cycpPairwisePMF`. -/
theorem FederatedPairwiseObj.cycpPairwisePMF_zero (P : FederatedPairwiseObj W Z)
    (ηs : ℕ → ℝ) (Es Is : ℕ → ℕ) (hE : ∀ s, 1 ≤ Es s) (hM : P.M ≤ P.G₀) (w₀ : W) :
    P.cycpPairwisePMF ηs Es Is hE hM w₀ 0 = PMF.pure w₀ := by rfl

/-- Characterization of `osfpRandOutputPMF` via `PMF.bind` and uniform epoch selection. -/
theorem FederatedPairwiseObj.osfpRandOutputPMF_eq (P : FederatedPairwiseObj W Z)
    (η : ℝ) (E I : ℕ) (hE : 1 ≤ E) (hM : P.M ≤ P.G₀) (w₀ : W) :
    P.osfpRandOutputPMF η E I hE hM w₀ =
      have : Nonempty (Fin E) := ⟨⟨0, hE⟩⟩
      (P.osfpStageNoisePMF E I hM).bind fun ω =>
        (uniformOfFintype (Fin E)).map fun e => P.osfpEpochIter η ω w₀ e.1 := by rfl

/-- Recursive stage of `cycpPairwisePMF`. -/
theorem FederatedPairwiseObj.cycpPairwisePMF_succ (P : FederatedPairwiseObj W Z)
    (ηs : ℕ → ℝ) (Es Is : ℕ → ℕ) (hE : ∀ s, 1 ≤ Es s) (hM : P.M ≤ P.G₀) (w₀ : W) (s : ℕ) :
    P.cycpPairwisePMF ηs Es Is hE hM w₀ (s + 1) =
      (P.cycpPairwisePMF ηs Es Is hE hM w₀ s).bind fun w =>
        P.osfpRandOutputPMF (ηs s) (Es s) (Is s) (hE s) hM w := by rfl

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] in
/-- Product-distribution identity for `osfpStageNoisePMF`. -/
theorem FederatedPairwiseObj.osfpStageNoisePMF_eq (P : FederatedPairwiseObj W Z)
    (E I : ℕ) (hM : P.M ≤ P.G₀) :
    P.osfpStageNoisePMF E I hM =
      Cslib.Probability.PMF.pi fun _ : Fin (E + 1) => P.osfpEpochDist I hM := by rfl

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] in
/-- Nested-expectation factorization for `osfpEpochDist`. -/
theorem FederatedPairwiseObj.pmfExp_osfpEpochDist (P : FederatedPairwiseObj W Z)
    {I : ℕ} (hM : P.M ≤ P.G₀) (f : OsfpEpochSample P.K P.G₀ P.M I Z → ℝ) :
    pmfExp (P.osfpEpochDist I hM) f =
      pmfExp (Cslib.Probability.PMF.pi fun _ : Fin P.K => uniformSubsetPMF P.G₀ P.M hM) fun S =>
      pmfExp (Cslib.Probability.PMF.pi fun k : Fin P.K =>
        Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
          Cslib.Probability.PMF.pi fun _ : Fin I => P.posDist k m) fun z₁ =>
      pmfExp (Cslib.Probability.PMF.pi fun k : Fin P.K =>
        Cslib.Probability.PMF.pi fun m : Fin P.G₀ =>
          Cslib.Probability.PMF.pi fun _ : Fin I => P.negDist k m) fun z₂ =>
      pmfExp (uniformOfFintype (Equiv.Perm (OsfpSlot P.K P.M I))) fun π₁ =>
      pmfExp (uniformOfFintype (Equiv.Perm (OsfpSlot P.K P.M I))) fun π₂ =>
        f ⟨S, z₁, z₂, π₁, π₂⟩ := by
  rw [osfpEpochDist, pmfExp_bind]
  refine congrArg (pmfExp _) (funext fun S => ?_)
  rw [pmfExp_bind]
  refine congrArg (pmfExp _) (funext fun z₁ => ?_)
  rw [pmfExp_bind]
  refine congrArg (pmfExp _) (funext fun z₂ => ?_)
  rw [pmfExp_bind]
  refine congrArg (pmfExp _) (funext fun π₁ => ?_)
  exact pmfExp_map _ _ _

/-- Base state of `osfpEpochState`. -/
theorem FederatedPairwiseObj.osfpEpochState_zero (P : FederatedPairwiseObj W Z)
    (η : ℝ) {E I : ℕ} (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W) :
    P.osfpEpochState η ω w₀ 0 =
      (w₀, (P.osfpInitBuffers (ω 0) w₀).1, (P.osfpInitBuffers (ω 0) w₀).2) := by rfl

/-- Recursive step of `osfpEpochState` for `e < E`. -/
theorem FederatedPairwiseObj.osfpEpochState_succ_of_lt (P : FederatedPairwiseObj W Z)
    (η : ℝ) {E I : ℕ} (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W)
    {e : ℕ} (he : e < E) :
    P.osfpEpochState η ω w₀ (e + 1) =
      let st := P.osfpEpochState η ω w₀ e
      let ωe := ω ⟨e + 1, Nat.succ_lt_succ he⟩
      let wNext := P.osfpGroupPrefix η ωe st.2.1 st.2.2 st.1 P.K
      let bufsNext := P.osfpEpochBuffers η ωe st.2.1 st.2.2 st.1
      (wNext, bufsNext.1, bufsNext.2) := by
  simp only [osfpEpochState, he, ↓reduceDIte]

/-- Projection identity for `osfpEpochIter`. -/
theorem FederatedPairwiseObj.osfpEpochIter_eq (P : FederatedPairwiseObj W Z)
    (η : ℝ) {E I : ℕ} (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W) (e : ℕ) :
    P.osfpEpochIter η ω w₀ e = (P.osfpEpochState η ω w₀ e).1 := by rfl

/-- Projection identity for `osfpClientIter`. -/
theorem FederatedPairwiseObj.osfpClientIter_eq (P : FederatedPairwiseObj W Z)
    (η : ℝ) {E I : ℕ} (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W)
    (e : Fin E) (slot : OsfpSlot P.K P.M I) :
    P.osfpClientIter η ω w₀ e slot =
      let st := P.osfpEpochState η ω w₀ e.1
      let ωe := ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩
      let wk := P.osfpGroupPrefix η ωe st.2.1 st.2.2 st.1 slot.1.1
      let m := subsetEnum (ωe.S slot.1) slot.2.1
      P.osfpLocalIter η slot.1 slot.2.1 m (ωe.z₁ slot.1 m) (ωe.z₂ slot.1 m)
        st.2.1 st.2.2 ωe.π₁ ωe.π₂ wk slot.2.2.1 := by rfl

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] in
/-- Buffer evaluation identity for `osfpInitBuffers`. -/
theorem FederatedPairwiseObj.osfpInitBuffers_eq (P : FederatedPairwiseObj W Z)
    {I : ℕ} (ω₀ : OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W) (slot : OsfpSlot P.K P.M I) :
    (P.osfpInitBuffers ω₀ w₀).1 slot =
      P.h w₀ (ω₀.z₁ slot.1 (subsetEnum (ω₀.S slot.1) slot.2.1) slot.2.2) ∧
    (P.osfpInitBuffers ω₀ w₀).2 slot =
      P.h w₀ (ω₀.z₂ slot.1 (subsetEnum (ω₀.S slot.1) slot.2.1) slot.2.2) := ⟨rfl, rfl⟩

/-- Buffer evaluation identity for `osfpEpochBuffers`. -/
theorem FederatedPairwiseObj.osfpEpochBuffers_eq (P : FederatedPairwiseObj W Z)
    (η : ℝ) {I : ℕ} (ω : OsfpEpochSample P.K P.G₀ P.M I Z)
    (buf₁ buf₂ : OsfpSlot P.K P.M I → ℝ) (w₀ : W) (slot : OsfpSlot P.K P.M I) :
    let m := subsetEnum (ω.S slot.1) slot.2.1
    let wk := P.osfpGroupPrefix η ω buf₁ buf₂ w₀ slot.1.1
    let wt := P.osfpLocalIter η slot.1 slot.2.1 m (ω.z₁ slot.1 m) (ω.z₂ slot.1 m)
      buf₁ buf₂ ω.π₁ ω.π₂ wk slot.2.2.1
    (P.osfpEpochBuffers η ω buf₁ buf₂ w₀).1 slot = P.h wt (ω.z₁ slot.1 m slot.2.2) ∧
    (P.osfpEpochBuffers η ω buf₁ buf₂ w₀).2 slot = P.h wt (ω.z₂ slot.1 m slot.2.2) := ⟨rfl, rfl⟩

/-- Reindexing a sum over `Fin M` via `subsetEnum S` equals the sum over `m ∈ S.1`. -/
theorem sum_subsetEnum_eq {E : Type*} [AddCommMonoid E] {G₀ M : ℕ}
    (S : SubsetCard G₀ M) (f : Fin G₀ → E) :
    ∑ j : Fin M, f (subsetEnum S j) = ∑ m ∈ S.1, f m := by
  refine Finset.sum_bij (fun j _ => subsetEnum S j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _
    exact S.1.orderEmbOfFin_mem S.2 j
  · intro j₁ _ j₂ _ h
    exact (S.1.orderEmbOfFin S.2).injective h
  · intro m hm
    have hmem : m ∈ Set.range (S.1.orderEmbOfFin S.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hm
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, Finset.mem_univ j, hj⟩

/-- When `M = G₀`, `subsetEnum S` is the identity map `Fin G₀ → Fin G₀`. -/
theorem subsetEnum_fullGroup {G₀ M : ℕ} (hfull : M = G₀) (S : SubsetCard G₀ M) (j : Fin M) :
    subsetEnum S j = ⟨j.1, hfull ▸ j.2⟩ := by
  subst hfull
  have hmono : StrictMono (subsetEnum S) := (S.1.orderEmbOfFin S.2).strictMono
  have hle : ∀ k : ℕ, ∀ hk : k < M, k ≤ (subsetEnum S ⟨k, hk⟩).1 := fun k => by
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ r ih =>
      intro hr
      have hr0 : r < M := Nat.lt_of_succ_lt hr
      have ih0 := ih hr0
      have hlt : (subsetEnum S ⟨r, hr0⟩).1 < (subsetEnum S ⟨r + 1, hr⟩).1 :=
        hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
      omega
  have hge : ∀ d : ℕ, ∀ i : Fin M, M - 1 - i.1 = d → (subsetEnum S i).1 ≤ i.1 := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hlt := (subsetEnum S i).2
      omega
    | succ d ih =>
      intro i hi
      have hi1 : i.1 + 1 < M := by omega
      have hstep : (subsetEnum S ⟨i.1 + 1, hi1⟩).1 ≤ i.1 + 1 :=
        ih ⟨i.1 + 1, hi1⟩ (by dsimp only; omega)
      have hlt : (subsetEnum S i).1 < (subsetEnum S ⟨i.1 + 1, hi1⟩).1 :=
        hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
      omega
  exact Fin.ext (le_antisymm (hge (M - 1 - j.1) j rfl) (hle j.1 j.2))

end OSFPAlgorithm

section AppendixGLosses

/-- Pairwise logistic loss `ψ(a, b) = log(1 + exp(-s (a - b)))` (`tab:different_loss`,
`main.tex:2685`). -/
noncomputable def pairwiseLogisticLoss (s : ℝ) (a b : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-s * (a - b)))

/-- Pairwise sigmoid loss `ψ(a, b) = (1 + exp(s (a - b)))⁻¹` (`tab:different_loss`,
`main.tex:2686`). -/
noncomputable def pairwiseSigmoidLoss (s : ℝ) (a b : ℝ) : ℝ :=
  (1 + Real.exp (s * (a - b)))⁻¹

/-- Appendix G (`tab:different_loss`, `main.tex:2685`): the pairwise logistic loss with scaling
`s > 0` is differentiable, `s`-Lipschitz in each argument, and `(s² / 4)`-smooth in `(a, b)`,
verifying Assumption 2(i). -/
theorem pairwiseLogisticLoss_ass2i {s : ℝ} (hs : 0 < s) :
    Differentiable ℝ (Function.uncurry (pairwiseLogisticLoss s)) ∧
    (∀ a b, |deriv (fun u => pairwiseLogisticLoss s u b) a| ≤ s) ∧
    (∀ a b, |deriv (fun v => pairwiseLogisticLoss s a v) b| ≤ s) ∧
    (∀ a₁ b₁ a₂ b₂,
      |deriv (fun u => pairwiseLogisticLoss s u b₁) a₁ -
        deriv (fun u => pairwiseLogisticLoss s u b₂) a₂| ≤
        (s ^ 2 / 4) * (|a₁ - a₂| + |b₁ - b₂|)) ∧
    (∀ a₁ b₁ a₂ b₂,
      |deriv (fun v => pairwiseLogisticLoss s a₁ v) b₁ -
        deriv (fun v => pairwiseLogisticLoss s a₂ v) b₂| ≤
        (s ^ 2 / 4) * (|a₁ - a₂| + |b₁ - b₂|)) := by
  have hpos : ∀ t : ℝ, 0 < 1 + Real.exp t := fun t => by positivity
  have hdiff : Differentiable ℝ (Function.uncurry (pairwiseLogisticLoss s)) := by
    change Differentiable ℝ fun p : ℝ × ℝ => Real.log (1 + Real.exp (-s * (p.1 - p.2)))
    refine Differentiable.log ?_ (fun p => (hpos _).ne')
    exact (differentiable_const 1).add
      (((differentiable_fst.sub differentiable_snd).const_mul (-s)).exp)
  have hd1 : ∀ a b, deriv (fun u => pairwiseLogisticLoss s u b) a =
      -s * Real.exp (-s * (a - b)) / (1 + Real.exp (-s * (a - b))) := fun a b => by
    have h1 : HasDerivAt (fun u => -s * (u - b)) (-s) a := by
      simpa only [mul_one] using ((hasDerivAt_id' a).sub_const b).const_mul (-s)
    have h2 : HasDerivAt (fun u => 1 + Real.exp (-s * (u - b)))
        (Real.exp (-s * (a - b)) * (-s)) a := h1.exp.const_add (1 : ℝ)
    have h3 := h2.log (hpos _).ne'
    change deriv (fun u => Real.log (1 + Real.exp (-s * (u - b)))) a = _
    rw [h3.deriv]
    ring
  have hd2 : ∀ a b, deriv (fun v => pairwiseLogisticLoss s a v) b =
      s * Real.exp (-s * (a - b)) / (1 + Real.exp (-s * (a - b))) := fun a b => by
    have h1 : HasDerivAt (fun v => -s * (a - v)) s b := by
      have hsub : HasDerivAt (fun v => a - v) (-1) b := (hasDerivAt_id' b).const_sub a
      simpa only [mul_neg, mul_one, neg_neg] using hsub.const_mul (-s)
    have h2 : HasDerivAt (fun v => 1 + Real.exp (-s * (a - v)))
        (Real.exp (-s * (a - b)) * s) b := h1.exp.const_add (1 : ℝ)
    have h3 := h2.log (hpos _).ne'
    change deriv (fun v => Real.log (1 + Real.exp (-s * (a - v)))) b = _
    rw [h3.deriv]
    ring
  have hsig_lip : ∀ x y : ℝ,
      |Real.exp x / (1 + Real.exp x) - Real.exp y / (1 + Real.exp y)| ≤ (1 / 4 : ℝ) * |x - y| := by
    intro x y
    let σ : ℝ → ℝ := fun t => Real.exp t / (1 + Real.exp t)
    have hσd : ∀ t, HasDerivAt σ (Real.exp t / (1 + Real.exp t) ^ 2) t := fun t => by
      have hnum : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
      have hden : HasDerivAt (fun u => 1 + Real.exp u) (Real.exp t) t := hnum.const_add (1 : ℝ)
      have hq := hnum.div hden (hpos t).ne'
      convert hq using 1
      ring
    have hbdd : ∀ t, ‖deriv σ t‖ ≤ 1 / 4 := fun t => by
      rw [(hσd t).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_le_iff₀ (sq_pos_of_pos (hpos t))]
      nlinarith [sq_nonneg (1 - Real.exp t)]
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (hσd t).differentiableAt)
      (fun t _ => hbdd t) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa only [σ, Real.norm_eq_abs] using hm
  refine ⟨hdiff, ?_, ?_, ?_, ?_⟩
  · intro a b
    rw [hd1, abs_div, abs_mul, abs_neg, abs_of_pos hs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (hpos _), div_le_iff₀ (hpos _)]
    nlinarith [Real.exp_pos (-s * (a - b))]
  · intro a b
    rw [hd2, abs_div, abs_mul, abs_of_pos hs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (hpos _), div_le_iff₀ (hpos _)]
    nlinarith [Real.exp_pos (-s * (a - b))]
  · intro a₁ b₁ a₂ b₂
    rw [hd1, hd1]
    have hfac : -s * Real.exp (-s * (a₁ - b₁)) / (1 + Real.exp (-s * (a₁ - b₁))) -
        -s * Real.exp (-s * (a₂ - b₂)) / (1 + Real.exp (-s * (a₂ - b₂))) =
        (-s) * (Real.exp (-s * (a₁ - b₁)) / (1 + Real.exp (-s * (a₁ - b₁))) -
          Real.exp (-s * (a₂ - b₂)) / (1 + Real.exp (-s * (a₂ - b₂)))) := by ring
    rw [hfac, abs_mul, abs_neg, abs_of_pos hs]
    have hl := hsig_lip (-s * (a₁ - b₁)) (-s * (a₂ - b₂))
    have harg : |-s * (a₁ - b₁) - -s * (a₂ - b₂)| ≤ s * (|a₁ - a₂| + |b₁ - b₂|) := by
      have heq : -s * (a₁ - b₁) - -s * (a₂ - b₂) = (-s) * ((a₁ - a₂) + -(b₁ - b₂)) := by ring
      rw [heq, abs_mul, abs_neg, abs_of_pos hs]
      refine mul_le_mul_of_nonneg_left ?_ hs.le
      simpa only [abs_neg] using abs_add_le (a₁ - a₂) (-(b₁ - b₂))
    nlinarith
  · intro a₁ b₁ a₂ b₂
    rw [hd2, hd2]
    have hfac : s * Real.exp (-s * (a₁ - b₁)) / (1 + Real.exp (-s * (a₁ - b₁))) -
        s * Real.exp (-s * (a₂ - b₂)) / (1 + Real.exp (-s * (a₂ - b₂))) =
        s * (Real.exp (-s * (a₁ - b₁)) / (1 + Real.exp (-s * (a₁ - b₁))) -
          Real.exp (-s * (a₂ - b₂)) / (1 + Real.exp (-s * (a₂ - b₂)))) := by ring
    rw [hfac, abs_mul, abs_of_pos hs]
    have hl := hsig_lip (-s * (a₁ - b₁)) (-s * (a₂ - b₂))
    have harg : |-s * (a₁ - b₁) - -s * (a₂ - b₂)| ≤ s * (|a₁ - a₂| + |b₁ - b₂|) := by
      have heq : -s * (a₁ - b₁) - -s * (a₂ - b₂) = (-s) * ((a₁ - a₂) + -(b₁ - b₂)) := by ring
      rw [heq, abs_mul, abs_neg, abs_of_pos hs]
      refine mul_le_mul_of_nonneg_left ?_ hs.le
      simpa only [abs_neg] using abs_add_le (a₁ - a₂) (-(b₁ - b₂))
    nlinarith

/-- Appendix G (`tab:different_loss`, `main.tex:2686`): the pairwise sigmoid loss with scaling
`s > 0` is differentiable, `(s / 4)`-Lipschitz in each argument, and `(s² / 4)`-smooth in `(a, b)`,
verifying Assumption 2(i). -/
theorem pairwiseSigmoidLoss_ass2i {s : ℝ} (hs : 0 < s) :
    Differentiable ℝ (Function.uncurry (pairwiseSigmoidLoss s)) ∧
    (∀ a b, |deriv (fun u => pairwiseSigmoidLoss s u b) a| ≤ s / 4) ∧
    (∀ a b, |deriv (fun v => pairwiseSigmoidLoss s a v) b| ≤ s / 4) ∧
    (∀ a₁ b₁ a₂ b₂,
      |deriv (fun u => pairwiseSigmoidLoss s u b₁) a₁ -
        deriv (fun u => pairwiseSigmoidLoss s u b₂) a₂| ≤
        (s ^ 2 / 4) * (|a₁ - a₂| + |b₁ - b₂|)) ∧
    (∀ a₁ b₁ a₂ b₂,
      |deriv (fun v => pairwiseSigmoidLoss s a₁ v) b₁ -
        deriv (fun v => pairwiseSigmoidLoss s a₂ v) b₂| ≤
        (s ^ 2 / 4) * (|a₁ - a₂| + |b₁ - b₂|)) := by
  have hpos : ∀ t : ℝ, 0 < 1 + Real.exp t := fun t => by positivity
  have hdiff : Differentiable ℝ (Function.uncurry (pairwiseSigmoidLoss s)) := by
    change Differentiable ℝ fun p : ℝ × ℝ => (1 + Real.exp (s * (p.1 - p.2)))⁻¹
    exact (((differentiable_const 1).add
      (((differentiable_fst.sub differentiable_snd).const_mul s).exp)).inv
      (fun p => (hpos _).ne'))
  have hd1 : ∀ a b, deriv (fun u => pairwiseSigmoidLoss s u b) a =
      -s * Real.exp (s * (a - b)) / (1 + Real.exp (s * (a - b))) ^ 2 := fun a b => by
    have h1 : HasDerivAt (fun u => s * (u - b)) s a := by
      simpa only [mul_one] using ((hasDerivAt_id' a).sub_const b).const_mul s
    have h2 : HasDerivAt (fun u => 1 + Real.exp (s * (u - b)))
        (Real.exp (s * (a - b)) * s) a := h1.exp.const_add (1 : ℝ)
    have h3 := h2.fun_inv (hpos _).ne'
    change deriv (fun u => (1 + Real.exp (s * (u - b)))⁻¹) a = _
    rw [h3.deriv]
    ring
  have hd2 : ∀ a b, deriv (fun v => pairwiseSigmoidLoss s a v) b =
      s * Real.exp (s * (a - b)) / (1 + Real.exp (s * (a - b))) ^ 2 := fun a b => by
    have h1 : HasDerivAt (fun v => s * (a - v)) (-s) b := by
      have hsub : HasDerivAt (fun v => a - v) (-1) b := (hasDerivAt_id' b).const_sub a
      simpa only [mul_neg, mul_one] using hsub.const_mul s
    have h2 : HasDerivAt (fun v => 1 + Real.exp (s * (a - v)))
        (Real.exp (s * (a - b)) * (-s)) b := h1.exp.const_add (1 : ℝ)
    have h3 := h2.fun_inv (hpos _).ne'
    change deriv (fun v => (1 + Real.exp (s * (a - v)))⁻¹) b = _
    rw [h3.deriv]
    ring
  have hdp_lip : ∀ x y : ℝ,
      |Real.exp x / (1 + Real.exp x) ^ 2 - Real.exp y / (1 + Real.exp y) ^ 2| ≤
        (1 / 4 : ℝ) * |x - y| := by
    intro x y
    let g : ℝ → ℝ := fun t => Real.exp t / (1 + Real.exp t) ^ 2
    have hgd : ∀ t, HasDerivAt g (Real.exp t * (1 - Real.exp t) / (1 + Real.exp t) ^ 3) t :=
      fun t => by
        have he : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
        have h1e : HasDerivAt (fun u => 1 + Real.exp u) (Real.exp t) t := he.const_add (1 : ℝ)
        have hsq : HasDerivAt (fun u => (1 + Real.exp u) ^ 2)
            (2 * (1 + Real.exp t) * Real.exp t) t := by
          simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc] using h1e.fun_pow 2
        have hq := he.div hsq (pow_ne_zero 2 (hpos t).ne')
        convert hq using 1
        field_simp [(hpos t).ne']
        ring
    have hbdd : ∀ t, ‖deriv g t‖ ≤ 1 / 4 := fun t => by
      rw [(hgd t).deriv, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos t),
        abs_of_pos (pow_pos (hpos t) 3), div_le_iff₀ (pow_pos (hpos t) 3)]
      have he := Real.exp_pos t
      have h1 : Real.exp t * |1 - Real.exp t| ≤ Real.exp t * (1 + Real.exp t) := by
        refine mul_le_mul_of_nonneg_left ?_ he.le
        rw [abs_le]; constructor <;> linarith
      have h2 : Real.exp t * (1 + Real.exp t) ≤ (1 / 4 : ℝ) * (1 + Real.exp t) ^ 3 := by
        nlinarith [sq_nonneg (1 - Real.exp t)]
      linarith
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (hgd t).differentiableAt)
      (fun t _ => hbdd t) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa only [g, Real.norm_eq_abs] using hm
  refine ⟨hdiff, ?_, ?_, ?_, ?_⟩
  · intro a b
    rw [hd1, abs_div, abs_mul, abs_neg, abs_of_pos hs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (sq_pos_of_pos (hpos _)), div_le_iff₀ (sq_pos_of_pos (hpos _))]
    nlinarith [sq_nonneg (1 - Real.exp (s * (a - b)))]
  · intro a b
    rw [hd2, abs_div, abs_mul, abs_of_pos hs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (sq_pos_of_pos (hpos _)), div_le_iff₀ (sq_pos_of_pos (hpos _))]
    nlinarith [sq_nonneg (1 - Real.exp (s * (a - b)))]
  · intro a₁ b₁ a₂ b₂
    rw [hd1, hd1]
    have hfac : -s * Real.exp (s * (a₁ - b₁)) / (1 + Real.exp (s * (a₁ - b₁))) ^ 2 -
        -s * Real.exp (s * (a₂ - b₂)) / (1 + Real.exp (s * (a₂ - b₂))) ^ 2 =
        (-s) * (Real.exp (s * (a₁ - b₁)) / (1 + Real.exp (s * (a₁ - b₁))) ^ 2 -
          Real.exp (s * (a₂ - b₂)) / (1 + Real.exp (s * (a₂ - b₂))) ^ 2) := by ring
    rw [hfac, abs_mul, abs_neg, abs_of_pos hs]
    have hl := hdp_lip (s * (a₁ - b₁)) (s * (a₂ - b₂))
    have harg : |s * (a₁ - b₁) - s * (a₂ - b₂)| ≤ s * (|a₁ - a₂| + |b₁ - b₂|) := by
      have heq : s * (a₁ - b₁) - s * (a₂ - b₂) = s * ((a₁ - a₂) + -(b₁ - b₂)) := by ring
      rw [heq, abs_mul, abs_of_pos hs]
      refine mul_le_mul_of_nonneg_left ?_ hs.le
      simpa only [abs_neg] using abs_add_le (a₁ - a₂) (-(b₁ - b₂))
    nlinarith
  · intro a₁ b₁ a₂ b₂
    rw [hd2, hd2]
    have hfac : s * Real.exp (s * (a₁ - b₁)) / (1 + Real.exp (s * (a₁ - b₁))) ^ 2 -
        s * Real.exp (s * (a₂ - b₂)) / (1 + Real.exp (s * (a₂ - b₂))) ^ 2 =
        s * (Real.exp (s * (a₁ - b₁)) / (1 + Real.exp (s * (a₁ - b₁))) ^ 2 -
          Real.exp (s * (a₂ - b₂)) / (1 + Real.exp (s * (a₂ - b₂))) ^ 2) := by ring
    rw [hfac, abs_mul, abs_of_pos hs]
    have hl := hdp_lip (s * (a₁ - b₁)) (s * (a₂ - b₂))
    have harg : |s * (a₁ - b₁) - s * (a₂ - b₂)| ≤ s * (|a₁ - a₂| + |b₁ - b₂|) := by
      have heq : s * (a₁ - b₁) - s * (a₂ - b₂) = s * ((a₁ - a₂) + -(b₁ - b₂)) := by ring
      rw [heq, abs_mul, abs_of_pos hs]
      refine mul_le_mul_of_nonneg_left ?_ hs.le
      simpa only [abs_neg] using abs_add_le (a₁ - a₂) (-(b₁ - b₂))
    nlinarith

end AppendixGLosses

end Papers.arxiv_2601_01649
