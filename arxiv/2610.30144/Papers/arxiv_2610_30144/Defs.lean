module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junjie Guo, "Forward Tangent-Centered
   Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport to KL", arXiv:2610.30144,
   https://arxiv.org/abs/2610.30144v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Data.Matrix.EntropicTransport
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Definitions for Forward Tangent-Centered Sinkhorn DRO

Core finite-dimensional probability simplex objects, entropic optimal transport objectives,
semi-dual log-partition and conditional-softmax maps, forward tangent-centered discrepancy
$D_\gamma^{\mathrm{TC}}(q \Vert p)$, distributionally robust primal and scalar dual objectives,
local Riemannian metric $H_{\gamma, p}$, and multinomial calibration quantities from
Junjie Guo, "Forward Tangent-Centered Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport
to KL" (`arXiv:2610.30144`).

## Main definitions

* `Papers.arxiv_2610_30144.simplex`, `interiorSimplex`, `interiorSimplexEps`, `tangentSpace`:
  probability simplex $\Delta_m$, relative interior $\Delta_m^\circ$, interior subset
  $\Delta_m(\epsilon)$, and zero-sum tangent space $\mathcal{T}$.
* `Papers.arxiv_2610_30144.eotObjective`, `eotValue`: counting-reference entropic optimal
  transport objective and value $T_\gamma(q, p)$.
* `Papers.arxiv_2610_30144.gibbsKernel`, `rawCenterPlan`, `rawCenter`: Gibbs kernel
  $K_{ji} = e^{-C_{ji}/\gamma}$ and raw fixed-reference minimizer $q_\gamma^\circ(p)$.
* `Papers.arxiv_2610_30144.logPartitionA`, `condSoftmax`, `gradLogPartitionA`,
  `hessianLogPartitionA`: semi-dual log-partition function $A_{\gamma, p}(u)$, conditional
  softmax $s_{ji}(u)$, gradient, and Hessian.
* `Papers.arxiv_2610_30144.bregmanRemainder`, `tcDivergence`, `tcAmbiguitySet`: anchored Bregman
  remainder, forward tangent-centered discrepancy $D_\gamma^{\mathrm{TC}}(q \Vert p)$, and
  ambiguity set $\mathcal{U}_{\rho, \gamma}^{\mathrm{TC}}(p)$.
* `Papers.arxiv_2610_30144.discreteOTCost`, `droPrimalRisk`, `droDualObjective`, `droWorstPlan`:
  unregularized discrete OT cost $W_C(q, p)$, primal DRO risk $\Phi_{\rho, \gamma}^{\mathrm{TC}}$,
  scalar log-sum-exp dual objective $\Psi(\theta, \lambda)$, and worst-case coupling $P^*$.
* `Papers.arxiv_2610_30144.localCovarianceM`, `localMetricH`, `addASmoothEstimator`,
  `finiteSampleRadiusR`, `finiteSampleThresholdRho`, `multinomialCov`: local conditional-softmax
  covariance $M_{\gamma, p}$, intrinsic Hessian $H_{\gamma, p} = \gamma M_{\gamma, p}^\dagger$,
  add-$a$ estimator, and calibration radii.

## Source correspondence

* `main.tex`.
* `appendix.tex`.

## Formalization Notes

None.
-/

public section

open Finset Real
open scoped RealInnerProductSpace

namespace Papers.arxiv_2610_30144

section SimplexAndNorms

variable {m : ℕ}

/-- Closed probability simplex
$\Delta_m = \{q \in \mathbb{R}_+^m : \mathbf{1}^{\mathsf T} q = 1\}$. -/
def simplex (m : ℕ) : Set (Fin m → ℝ) :=
  {q | (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1}

@[simp] lemma mem_simplex_iff {q : Fin m → ℝ} :
    q ∈ simplex m ↔ (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 :=
  Iff.rfl

/-- The relative interior $\Delta_m^\circ = \{q \in \Delta_m : q_j > 0\}$ of the simplex. -/
def interiorSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  {q | (∀ j, 0 < q j) ∧ ∑ j, q j = 1}

@[simp] lemma mem_interiorSimplex_iff {q : Fin m → ℝ} :
    q ∈ interiorSimplex m ↔ (∀ j, 0 < q j) ∧ ∑ j, q j = 1 :=
  Iff.rfl

/-- Every interior simplex point lies in the closed simplex. -/
lemma interiorSimplex_subset_simplex (m : ℕ) : interiorSimplex m ⊆ simplex m :=
  fun _ hq ↦ ⟨fun j ↦ (hq.1 j).le, hq.2⟩

/-- The $\epsilon$-interior simplex $\Delta_m(\epsilon) = \{q \in \Delta_m : q_j \ge \epsilon\}$. -/
def interiorSimplexEps (m : ℕ) (ε : ℝ) : Set (Fin m → ℝ) :=
  {q | (∀ j, ε ≤ q j) ∧ ∑ j, q j = 1}

@[simp] lemma mem_interiorSimplexEps_iff {q : Fin m → ℝ} {ε : ℝ} :
    q ∈ interiorSimplexEps m ε ↔ (∀ j, ε ≤ q j) ∧ ∑ j, q j = 1 :=
  Iff.rfl

/-- For $\epsilon > 0$, $\Delta_m(\epsilon) \subseteq \Delta_m^\circ$. -/
lemma interiorSimplexEps_subset_interiorSimplex {ε : ℝ} (hε : 0 < ε) :
    interiorSimplexEps m ε ⊆ interiorSimplex m :=
  fun _ hq ↦ ⟨fun j ↦ hε.trans_le (hq.1 j), hq.2⟩

/-- The zero-sum tangent space
$\mathcal{T} = \{v \in \mathbb{R}^m : \mathbf{1}^{\mathsf T} v = 0\}$. -/
def tangentSpace (m : ℕ) : Submodule ℝ (Fin m → ℝ) where
  carrier := {v | ∑ j, v j = 0}
  add_mem' {u v} hu hv := by
    change ∑ j, (u j + v j) = 0
    rw [Finset.sum_add_distrib]
    change (∑ j, u j) + (∑ j, v j) = 0
    linarith [show ∑ j, u j = 0 from hu, show ∑ j, v j = 0 from hv]
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    change ∑ j, c * v j = 0
    rw [← Finset.mul_sum]
    exact mul_eq_zero_of_right c hv

@[simp] lemma mem_tangentSpace_iff {v : Fin m → ℝ} :
    v ∈ tangentSpace m ↔ ∑ j, v j = 0 :=
  Iff.rfl

/-- Differences of probability vectors in $\Delta_m$ lie in $\mathcal{T}$. -/
lemma sub_mem_tangentSpace {q p : Fin m → ℝ} (hq : q ∈ simplex m) (hp : p ∈ simplex m) :
    q - p ∈ tangentSpace m := by
  simp [Finset.sum_sub_distrib, hq.2, hp.2]

/-- Entrywise $\ell_1$ norm $\|v\|_1 = \sum_j |v_j|$ on $\mathbb{R}^m$. -/
def l1Norm (v : Fin m → ℝ) : ℝ :=
  ∑ j, |v j|

lemma l1Norm_def (v : Fin m → ℝ) : l1Norm v = ∑ j, |v j| := (rfl)

lemma l1Norm_nonneg (v : Fin m → ℝ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma l1Norm_sub_le_two {q p : Fin m → ℝ} (hq : q ∈ simplex m) (hp : p ∈ simplex m) :
    l1Norm (q - p) ≤ 2 := by
  calc l1Norm (q - p) = ∑ j, |q j - p j| := (rfl)
    _ ≤ ∑ j, (q j + p j) := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_le]
        constructor <;> linarith [hq.1 j, hp.1 j]
    _ = ∑ j, q j + ∑ j, p j := Finset.sum_add_distrib
    _ = 2 := by linarith [hq.2, hp.2]

/-- Squared Euclidean $\ell_2$ norm $\|v\|_2^2 = \sum_j v_j^2$ on $\mathbb{R}^m$. -/
def l2NormSq (v : Fin m → ℝ) : ℝ :=
  ∑ j, v j ^ 2

lemma l2NormSq_def (v : Fin m → ℝ) : l2NormSq v = ∑ j, v j ^ 2 := (rfl)

lemma l2NormSq_nonneg (v : Fin m → ℝ) : 0 ≤ l2NormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma l2NormSq_eq_zero_iff (v : Fin m → ℝ) : l2NormSq v = 0 ↔ v = 0 := by
  rw [l2NormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

/-- Dot product $\langle u, v \rangle = \sum_j u_j v_j$ on $\mathbb{R}^m$. -/
def vecDot (u v : Fin m → ℝ) : ℝ :=
  ∑ j, u j * v j

lemma vecDot_def (u v : Fin m → ℝ) : vecDot u v = ∑ j, u j * v j := (rfl)

lemma vecDot_sub_right (u v w : Fin m → ℝ) :
    vecDot u (v - w) = vecDot u v - vecDot u w := by
  simp only [vecDot_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Constant-one vector $\mathbf{1} \in \mathbb{R}^m$. -/
def onesVec (m : ℕ) : Fin m → ℝ := fun _ ↦ 1

@[simp] lemma onesVec_apply (m : ℕ) (j : Fin m) : onesVec m j = 1 := (rfl)

/-- Uniform distribution $m^{-1} \mathbf{1}$ on `Fin m`. -/
noncomputable def uniformVec (m : ℕ) : Fin m → ℝ := fun _ ↦ (m : ℝ)⁻¹

@[simp] lemma uniformVec_apply (m : ℕ) (j : Fin m) : uniformVec m j = (m : ℝ)⁻¹ := (rfl)

lemma uniformVec_mem_interiorSimplex (m : ℕ) [NeZero m] :
    uniformVec m ∈ interiorSimplex m := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  exact ⟨fun _ ↦ inv_pos.mpr hm, by simp [mul_inv_cancel₀ hm.ne']⟩

end SimplexAndNorms

section EntropicTransport

variable {m : ℕ}

/-- Counting-reference entropic optimal transport objective
$\langle C, P \rangle + \gamma \sum_{j, i} P_{ji} (\log P_{ji} - 1)$
with $0 \log 0 = 0$. -/
noncomputable def eotObjective (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ j, ∑ i, (C j i * P j i + γ * (P j i * Real.log (P j i) - P j i))

lemma eotObjective_def (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) :
    eotObjective C γ P =
      ∑ j, ∑ i, (C j i * P j i + γ * (P j i * Real.log (P j i) - P j i)) :=
  (rfl)

/-- Entropic optimal transport value
$T_\gamma(q, p) = \inf_{P \in \Gamma(q, p)} \mathrm{eotObjective}(C, \gamma, P)$. -/
noncomputable def eotValue (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (q p : Fin m → ℝ) : ℝ :=
  sInf (eotObjective C γ '' Matrix.transportPolytope q p)

lemma eotValue_def (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (q p : Fin m → ℝ) :
    eotValue C γ q p = sInf (eotObjective C γ '' Matrix.transportPolytope q p) :=
  (rfl)

/-- Unregularized discrete optimal transport cost
$W_C(q, p) = \inf_{P \in \Gamma(q, p)} \langle C, P \rangle$. -/
noncomputable def discreteOTCost (C : Matrix (Fin m) (Fin m) ℝ) (q p : Fin m → ℝ) : ℝ :=
  sInf ((fun P : Matrix (Fin m) (Fin m) ℝ ↦ ∑ j, ∑ i, C j i * P j i) ''
    Matrix.transportPolytope q p)

lemma discreteOTCost_def (C : Matrix (Fin m) (Fin m) ℝ) (q p : Fin m → ℝ) :
    discreteOTCost C q p =
      sInf ((fun P : Matrix (Fin m) (Fin m) ℝ ↦ ∑ j, ∑ i, C j i * P j i) ''
        Matrix.transportPolytope q p) :=
  (rfl)

/-- On $\Gamma(q, p)$ for $q, p \in \Delta_m$, `eotObjective` differs from `TauCeti`'s
`Matrix.entropicTransportObjective` by $\gamma (\sum_j q_j \log q_j + \sum_i p_i \log p_i - 1)$. -/
theorem eotObjective_eq_entropicTransportObjective_add {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P ∈ Matrix.transportPolytope q p) :
    eotObjective C γ P =
      C.entropicTransportObjective γ q p P +
        γ * (∑ j, q j * Real.log (q j) + ∑ i, p i * Real.log (p i) - 1) := by
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 hP
  have hcell (j i : Fin m) :
      P j i * Real.log (Matrix.vecMulVec q p j i) =
        P j i * (Real.log (q j) + Real.log (p i)) := by
    rcases (hP0 j i).eq_or_lt with h0 | hpos
    · simp [← h0]
    have hqj : 0 < q j := hpos.trans_le (hPm.apply_le hP0 j i).1
    have hpi : 0 < p i := hpos.trans_le (hPm.apply_le hP0 j i).2
    rw [Matrix.vecMulVec_apply, Real.log_mul hqj.ne' hpi.ne']
  have hmarg := hPm.sum_sum_mul_add (fun j ↦ Real.log (q j)) (fun i ↦ Real.log (p i))
  have hmass : ∑ j, ∑ i, P j i = 1 := by
    rw [hPm.sum_sum_eq, hq.2]
  simp only [eotObjective_def, Matrix.entropicTransportObjective_def, Matrix.relEntropy_def,
    hcell, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hmarg, hmass]
  ring

/-- Bridge between `eotValue` $T_\gamma(q, p)$ and `TauCeti`'s `Matrix.entropicTransportValue`. -/
theorem eotValue_eq_entropicTransportValue_add {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m) (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    eotValue C γ q p =
      C.entropicTransportValue γ q p +
        γ * (∑ j, q j * Real.log (q j) + ∑ i, p i * Real.log (p i) - 1) := by
  set c : ℝ := γ * (∑ j, q j * Real.log (q j) + ∑ i, p i * Real.log (p i) - 1)
  have himg : eotObjective C γ '' Matrix.transportPolytope q p =
      (fun x ↦ x + c) '' (C.entropicTransportObjective γ q p '' Matrix.transportPolytope q p) := by
    ext y
    simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨P, hP, rfl⟩
      exact ⟨P, hP, (eotObjective_eq_entropicTransportObjective_add hq C γ hP).symm⟩
    · rintro ⟨P, hP, rfl⟩
      exact ⟨P, hP, eotObjective_eq_entropicTransportObjective_add hq C γ hP⟩
  have hne : (Matrix.transportPolytope q p).Nonempty := by
    refine ⟨fun j i ↦ q j * (p i * (∑ k, q k)⁻¹), Matrix.mem_transportPolytope.2 ⟨fun j i ↦ ?_,
      Matrix.hasMarginals_mul_mul_inv (by rw [hq.2, hp.2]) (by rw [hq.2]; exact one_ne_zero)⟩⟩
    have hqj := hq.1 j
    have hpi := hp.1 i
    rw [hq.2]
    positivity
  have hbdd : BddBelow (C.entropicTransportObjective γ q p '' Matrix.transportPolytope q p) := by
    obtain ⟨P, _, hmin⟩ := Matrix.exists_isMinOn_entropicTransportObjective C γ hne
    exact ⟨C.entropicTransportObjective γ q p P, by
      rintro _ ⟨Q, hQ, rfl⟩
      exact isMinOn_iff.1 hmin Q hQ⟩
  have hbdd' : BddBelow ((fun x ↦ x + c) ''
      (C.entropicTransportObjective γ q p '' Matrix.transportPolytope q p)) := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨B + c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    linarith [hB hx]
  obtain ⟨P₀, hP₀, hmin₀⟩ := Matrix.exists_isMinOn_entropicTransportObjective C γ hne
  rw [eotValue_def, Matrix.entropicTransportValue_def, himg]
  set s₁ : ℝ := sInf (C.entropicTransportObjective γ q p '' Matrix.transportPolytope q p)
  set s₂ : ℝ := sInf ((fun x ↦ x + c) ''
    (C.entropicTransportObjective γ q p '' Matrix.transportPolytope q p))
  have h1 : s₁ + c ≤ s₂ := by
    refine le_csInf ((hne.image _).image _) ?_
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    have hle : s₁ ≤ C.entropicTransportObjective γ q p P :=
      csInf_le hbdd ⟨P, hP, rfl⟩
    linarith
  have h2 : s₂ ≤ s₁ + c := by
    have hle1 : s₂ ≤ C.entropicTransportObjective γ q p P₀ + c :=
      csInf_le hbdd' ⟨_, ⟨P₀, hP₀, rfl⟩, rfl⟩
    have hle2 : C.entropicTransportObjective γ q p P₀ ≤ s₁ := by
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨Q, hQ, rfl⟩
      exact isMinOn_iff.1 hmin₀ Q hQ
    linarith
  linarith

/-- Gibbs kernel $K_{ji} = \exp(-C_{ji}/\gamma)$. -/
noncomputable def gibbsKernel (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j i ↦ Real.exp (-C j i / γ)

@[simp] lemma gibbsKernel_apply (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (j i : Fin m) :
    gibbsKernel C γ j i = Real.exp (-C j i / γ) :=
  (rfl)

lemma gibbsKernel_pos (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (j i : Fin m) :
    0 < gibbsKernel C γ j i :=
  Real.exp_pos _

/-- Column normalizing partition sum $Z_i = \sum_k K_{ki}$. -/
noncomputable def gibbsColSum (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (i : Fin m) : ℝ :=
  ∑ k, gibbsKernel C γ k i

lemma gibbsColSum_def (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (i : Fin m) :
    gibbsColSum C γ i = ∑ k, gibbsKernel C γ k i :=
  (rfl)

lemma gibbsColSum_pos [NeZero m] (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (i : Fin m) :
    0 < gibbsColSum C γ i :=
  Finset.sum_pos (fun k _ ↦ gibbsKernel_pos C γ k i) Finset.univ_nonempty

/-- Raw fixed-reference minimizing coupling $P^\circ_{ji} = p_i K_{ji} / Z_i$. -/
noncomputable def rawCenterPlan (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j i ↦ p i * (gibbsKernel C γ j i / gibbsColSum C γ i)

@[simp] lemma rawCenterPlan_apply (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (j i : Fin m) :
    rawCenterPlan C γ p j i = p i * (gibbsKernel C γ j i / gibbsColSum C γ i) :=
  (rfl)

/-- Raw fixed-reference center $q^\circ_{\gamma, j}(p) = \sum_i p_i K_{ji} / Z_i$. -/
noncomputable def rawCenter (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ i, rawCenterPlan C γ p j i

lemma rawCenter_def (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (p : Fin m → ℝ) (j : Fin m) :
    rawCenter C γ p j = ∑ i, p i * (gibbsKernel C γ j i / gibbsColSum C γ i) :=
  (rfl)

lemma rawCenter_mem_simplex [NeZero m] (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    {p : Fin m → ℝ} (hp : p ∈ simplex m) :
    rawCenter C γ p ∈ simplex m := by
  refine ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦ ?_, ?_⟩
  · exact mul_nonneg (hp.1 i) (div_nonneg (gibbsKernel_pos C γ j i).le (gibbsColSum_pos C γ i).le)
  · simp only [rawCenter_def]
    rw [Finset.sum_comm]
    have hcol (i : Fin m) : ∑ j, p i * (gibbsKernel C γ j i / gibbsColSum C γ i) = p i := by
      rw [← Finset.mul_sum, ← Finset.sum_div, ← gibbsColSum_def,
        div_self (gibbsColSum_pos C γ i).ne', mul_one]
    simp_rw [hcol]
    exact hp.2

lemma rawCenterPlan_mem_transportPolytope [NeZero m] (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    {p : Fin m → ℝ} (hp : p ∈ simplex m) :
    rawCenterPlan C γ p ∈ Matrix.transportPolytope (rawCenter C γ p) p := by
  refine Matrix.mem_transportPolytope.2 ⟨fun j i ↦ mul_nonneg (hp.1 i)
    (div_nonneg (gibbsKernel_pos C γ j i).le (gibbsColSum_pos C γ i).le),
    (Matrix.hasMarginals_def _ _ _).2 ⟨fun _ ↦ rfl, fun i ↦ ?_⟩⟩
  simp only [rawCenterPlan_apply]
  rw [← Finset.mul_sum, ← Finset.sum_div, ← gibbsColSum_def,
    div_self (gibbsColSum_pos C γ i).ne', mul_one]

/-- Semi-dual log-partition function
$A_{\gamma, p}(u) = \gamma \sum_i p_i \log \sum_j \exp((u_j - C_{ji})/\gamma)$. -/
noncomputable def logPartitionA (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p u : Fin m → ℝ) : ℝ :=
  γ * ∑ i, p i * Real.log (∑ j, Real.exp ((u j - C j i) / γ))

lemma logPartitionA_def (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (p u : Fin m → ℝ) :
    logPartitionA C γ p u = γ * ∑ i, p i * Real.log (∑ j, Real.exp ((u j - C j i) / γ)) :=
  (rfl)

/-- Conditional softmax distribution
$s_{ji}(u) = \exp((u_j - C_{ji})/\gamma) / \sum_k \exp((u_k - C_{ki})/\gamma)$. -/
noncomputable def condSoftmax (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (u : Fin m → ℝ) (j i : Fin m) : ℝ :=
  Real.exp ((u j - C j i) / γ) / ∑ k, Real.exp ((u k - C k i) / γ)

lemma condSoftmax_def (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (u : Fin m → ℝ) (j i : Fin m) :
    condSoftmax C γ u j i =
      Real.exp ((u j - C j i) / γ) / ∑ k, Real.exp ((u k - C k i) / γ) :=
  (rfl)

lemma condSoftmax_pos (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (u : Fin m → ℝ) (j i : Fin m) :
    0 < condSoftmax C γ u j i :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩)

lemma sum_condSoftmax [NeZero m] (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (u : Fin m → ℝ) (i : Fin m) :
    ∑ j, condSoftmax C γ u j i = 1 := by
  simp only [condSoftmax_def, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

/-- Gradient $\nabla A_{\gamma, p}(u) = \sum_i p_i s_i(u)$ of the semi-dual log-partition. -/
noncomputable def gradLogPartitionA (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p u : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ i, p i * condSoftmax C γ u j i

lemma gradLogPartitionA_def (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p u : Fin m → ℝ) (j : Fin m) :
    gradLogPartitionA C γ p u j = ∑ i, p i * condSoftmax C γ u j i :=
  (rfl)

/-- Hessian
$\nabla^2 A_{\gamma, p}(u) =
\gamma^{-1} \sum_i p_i [\mathrm{Diag}(s_i(u)) - s_i(u) s_i(u)^{\mathsf T}]$. -/
noncomputable def hessianLogPartitionA (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p u : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k ↦
    γ⁻¹ * ∑ i, p i * ((if j = k then condSoftmax C γ u j i else 0) -
      condSoftmax C γ u j i * condSoftmax C γ u k i)

lemma hessianLogPartitionA_apply (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p u : Fin m → ℝ) (j k : Fin m) :
    hessianLogPartitionA C γ p u j k =
      γ⁻¹ * ∑ i, p i * ((if j = k then condSoftmax C γ u j i else 0) -
        condSoftmax C γ u j i * condSoftmax C γ u k i) :=
  (rfl)

/-- Bregman remainder $B_F(q, r; u_r) = F(q) - F(r) - u_r^{\mathsf T}(q - r)$. -/
def bregmanRemainder (F : (Fin m → ℝ) → ℝ) (u_r q r : Fin m → ℝ) : ℝ :=
  F q - F r - vecDot u_r (q - r)

lemma bregmanRemainder_def (F : (Fin m → ℝ) → ℝ) (u_r q r : Fin m → ℝ) :
    bregmanRemainder F u_r q r = F q - F r - vecDot u_r (q - r) :=
  (rfl)

/-- Forward tangent-centered discrepancy
$D_\gamma^{\mathrm{TC}}(q \Vert p; \nu) =
T_\gamma(q, p) - T_\gamma(p, p) - \nu^{\mathsf T}(q - p)$. -/
noncomputable def tcDivergence (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (ν q p : Fin m → ℝ) : ℝ :=
  bregmanRemainder (fun x ↦ eotValue C γ x p) ν q p

lemma tcDivergence_def (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (ν q p : Fin m → ℝ) :
    tcDivergence C γ ν q p = eotValue C γ q p - eotValue C γ p p - vecDot ν (q - p) :=
  (rfl)

@[simp] lemma tcDivergence_self (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (ν p : Fin m → ℝ) :
    tcDivergence C γ ν p p = 0 := by
  simp [tcDivergence_def, vecDot_def]

/-- Adding a gauge constant $c \mathbf{1}$ to $\nu$ leaves $D_\gamma^{\mathrm{TC}}(q \Vert p; \nu)$
unchanged on $\Delta_m$. -/
theorem tcDivergence_add_const (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (ν : Fin m → ℝ) (c : ℝ) {q p : Fin m → ℝ} (hq : q ∈ simplex m) (hp : p ∈ simplex m) :
    tcDivergence C γ (fun j ↦ ν j + c) q p = tcDivergence C γ ν q p := by
  have hsum : ∑ j, c * (q j - p j) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hq.2, hp.2, sub_self, mul_zero]
  simp only [tcDivergence_def, vecDot_def, Pi.sub_apply, add_mul, Finset.sum_add_distrib,
    hsum, add_zero]

/-- Forward tangent-centered ambiguity set
$\mathcal{U}_{\rho, \gamma}^{\mathrm{TC}}(p) =
\{q \in \Delta_m : D_\gamma^{\mathrm{TC}}(q \Vert p; \nu) \le \rho\}$. -/
def tcAmbiguitySet (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (ν p : Fin m → ℝ) (ρ : ℝ) : Set (Fin m → ℝ) :=
  {q ∈ simplex m | tcDivergence C γ ν q p ≤ ρ}

@[simp] lemma mem_tcAmbiguitySet_iff {C : Matrix (Fin m) (Fin m) ℝ} {γ : ℝ}
    {ν p q : Fin m → ℝ} {ρ : ℝ} :
    q ∈ tcAmbiguitySet C γ ν p ρ ↔ q ∈ simplex m ∧ tcDivergence C γ ν q p ≤ ρ :=
  Iff.rfl

/-- Fixed-reference entropic transport objective
$\langle C, P \rangle + \gamma \sum_{j, i} P_{ji} (\log(P_{ji} / R_{ji}) - 1)$. -/
noncomputable def fixedRefEotObjective (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ j, ∑ i, (C j i * P j i + γ * (P j i * Real.log (P j i / R j i) - P j i))

lemma fixedRefEotObjective_def (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) :
    fixedRefEotObjective C R γ P =
      ∑ j, ∑ i, (C j i * P j i + γ * (P j i * Real.log (P j i / R j i) - P j i)) :=
  (rfl)

/-- Fixed-reference entropic transport value $T_{\gamma, R}(q, p)$. -/
noncomputable def fixedRefEotValue (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (q p : Fin m → ℝ) : ℝ :=
  sInf (fixedRefEotObjective C R γ '' Matrix.transportPolytope q p)

lemma fixedRefEotValue_def (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (q p : Fin m → ℝ) :
    fixedRefEotValue C R γ q p =
      sInf (fixedRefEotObjective C R γ '' Matrix.transportPolytope q p) :=
  (rfl)

/-- Fixed-reference tangent-centered discrepancy $D_{\gamma, R}^{\mathrm{TC}}(q \Vert p; \nu)$. -/
noncomputable def fixedRefTcDivergence (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (ν q p : Fin m → ℝ) : ℝ :=
  bregmanRemainder (fun x ↦ fixedRefEotValue C R γ x p) ν q p

lemma fixedRefTcDivergence_def (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (ν q p : Fin m → ℝ) :
    fixedRefTcDivergence C R γ ν q p =
      bregmanRemainder (fun x ↦ fixedRefEotValue C R γ x p) ν q p :=
  (rfl)

/-- Product-reference entropic OT value
$h_{\gamma, p}(q) = C.\mathrm{entropicTransportValue}\;\gamma\;q\;p$. -/
noncomputable def productRefEotValue (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (q p : Fin m → ℝ) : ℝ :=
  C.entropicTransportValue γ q p

lemma productRefEotValue_def (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (q p : Fin m → ℝ) :
    productRefEotValue C γ q p = C.entropicTransportValue γ q p :=
  (rfl)

/-- Symmetric Sinkhorn divergence
$S_\gamma(q, p) = T_\gamma(q, p) - \frac{1}{2}T_\gamma(q, q) - \frac{1}{2}T_\gamma(p, p)$. -/
noncomputable def symmetricSinkhornDiv (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (q p : Fin m → ℝ) : ℝ :=
  eotValue C γ q p - 2⁻¹ * eotValue C γ q q - 2⁻¹ * eotValue C γ p p

lemma symmetricSinkhornDiv_def (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (q p : Fin m → ℝ) :
    symmetricSinkhornDiv C γ q p =
      eotValue C γ q p - 2⁻¹ * eotValue C γ q q - 2⁻¹ * eotValue C γ p p :=
  (rfl)

/-- Primal forward tangent-centered Sinkhorn DRO objective
$\Phi_{\rho, \gamma}^{\mathrm{TC}}(\ell) =
\sup_{q \in \mathcal{U}_{\rho, \gamma}^{\mathrm{TC}}(p)} q^{\mathsf T} \ell$. -/
noncomputable def droPrimalRisk (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (ν p : Fin m → ℝ) (ρ : ℝ) (L : Fin m → ℝ) : ℝ :=
  sSup ((fun q ↦ vecDot q L) '' tcAmbiguitySet C γ ν p ρ)

lemma droPrimalRisk_def (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (ν p : Fin m → ℝ) (ρ : ℝ) (L : Fin m → ℝ) :
    droPrimalRisk C γ ν p ρ L = sSup ((fun q ↦ vecDot q L) '' tcAmbiguitySet C γ ν p ρ) :=
  (rfl)

/-- Scalar log-sum-exp DRO dual objective
$\Psi(\ell, \lambda) = \lambda [\rho + \gamma +
\gamma \sum_i p_i \log (p_i^{-1} \sum_j \exp((L_j/\lambda - \bar C_{ji})/\gamma))]$. -/
noncomputable def droDualObjective (Cbar : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (ρ : ℝ) (L : Fin m → ℝ) (lam : ℝ) : ℝ :=
  lam * (ρ + γ + γ * ∑ i, p i *
    Real.log ((p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ)))

lemma droDualObjective_def (Cbar : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (ρ : ℝ) (L : Fin m → ℝ) (lam : ℝ) :
    droDualObjective Cbar γ p ρ L lam =
      lam * (ρ + γ + γ * ∑ i, p i *
        Real.log ((p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ))) :=
  (rfl)

/-- Conditional worst-case coupling $P^*_{ji}(\lambda)$ for a positive multiplier $\lambda > 0$. -/
noncomputable def droWorstPlan (Cbar : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (L : Fin m → ℝ) (lam : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j i ↦ p i *
    (Real.exp ((L j - lam * Cbar j i) / (lam * γ)) /
      ∑ k, Real.exp ((L k - lam * Cbar k i) / (lam * γ)))

lemma droWorstPlan_apply (Cbar : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (L : Fin m → ℝ) (lam : ℝ) (j i : Fin m) :
    droWorstPlan Cbar γ p L lam j i = p i *
      (Real.exp ((L j - lam * Cbar j i) / (lam * γ)) /
        ∑ k, Real.exp ((L k - lam * Cbar k i) / (lam * γ))) :=
  (rfl)

/-- Local conditional-softmax covariance matrix
$M_{\gamma, p}(\nu) = \sum_i p_i [\mathrm{Diag}(s_i(\nu)) - s_i(\nu) s_i(\nu)^{\mathsf T}]$. -/
noncomputable def localCovarianceM (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p ν : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  γ • hessianLogPartitionA C γ p ν

lemma localCovarianceM_apply (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p ν : Fin m → ℝ) (j k : Fin m) :
    localCovarianceM C γ p ν j k =
      γ * hessianLogPartitionA C γ p ν j k :=
  (rfl)

/-- Moore–Penrose pseudoinverse of a real $m \times m$ matrix via its Euclidean linear operator. -/
noncomputable def matrixMoorePenrose (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k ↦
    inner ℝ (WithLp.toLp 2 (Pi.single j (1 : ℝ)))
      (LinearMap.moorePenroseInverse M.toEuclideanLin (WithLp.toLp 2 (Pi.single k (1 : ℝ))))

lemma matrixMoorePenrose_apply (M : Matrix (Fin m) (Fin m) ℝ) (j k : Fin m) :
    matrixMoorePenrose M j k =
      inner ℝ (WithLp.toLp 2 (Pi.single j (1 : ℝ)))
        (LinearMap.moorePenroseInverse M.toEuclideanLin (WithLp.toLp 2 (Pi.single k (1 : ℝ)))) :=
  (rfl)

/-- Intrinsic local Hessian metric $H_{\gamma, p}(\nu) = \gamma M_{\gamma, p}(\nu)^\dagger$. -/
noncomputable def localMetricH (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p ν : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  γ • matrixMoorePenrose (localCovarianceM C γ p ν)

lemma localMetricH_def (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (p ν : Fin m → ℝ) :
    localMetricH C γ p ν = γ • matrixMoorePenrose (localCovarianceM C γ p ν) :=
  (rfl)

/-- Multinomial Fisher covariance $\Sigma(p) = \mathrm{Diag}(p) - p p^{\mathsf T}$. -/
def multinomialCov (p : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k ↦ (if j = k then p j else 0) - p j * p k

lemma multinomialCov_apply (p : Fin m → ℝ) (j k : Fin m) :
    multinomialCov p j k = (if j = k then p j else 0) - p j * p k :=
  (rfl)

/-- Add-$a$ smoothed empirical probability estimator $\widetilde p_{n, j} = (N_j + a)/(n + m a)$. -/
noncomputable def addASmoothEstimator (m n : ℕ) (a : ℝ) (N : Fin m → ℝ) (j : Fin m) : ℝ :=
  (N j + a) / (n + m * a)

lemma addASmoothEstimator_def (m n : ℕ) (a : ℝ) (N : Fin m → ℝ) (j : Fin m) :
    addASmoothEstimator m n a N j = (N j + a) / (n + m * a) :=
  (rfl)

/-- Finite-sample $\ell_2$ deviation radius
$r_{n, \delta, a} = \frac{n}{n + m a}\sqrt{\frac{m}{2n}\log\frac{2m}{\delta}} +
\frac{a\sqrt{m(m-1)}}{n + m a}$. -/
noncomputable def finiteSampleRadiusR (m n : ℕ) (δ a : ℝ) : ℝ :=
  (n : ℝ) / (n + m * a) * Real.sqrt ((m : ℝ) / (2 * n) * Real.log (2 * m / δ)) +
    a * Real.sqrt ((m : ℝ) * (m - 1)) / (n + m * a)

lemma finiteSampleRadiusR_def (m n : ℕ) (δ a : ℝ) :
    finiteSampleRadiusR m n δ a =
      (n : ℝ) / (n + m * a) * Real.sqrt ((m : ℝ) / (2 * n) * Real.log (2 * m / δ)) +
        a * Real.sqrt ((m : ℝ) * (m - 1)) / (n + m * a) :=
  (rfl)

/-- Finite-sample containment threshold
$\rho_{n, \delta, \gamma}^{\mathrm{FS}} =
\frac{\gamma e^{2 M_C / \gamma}}{\underline{p}} r_{n, \delta, a}^2$. -/
noncomputable def finiteSampleThresholdRho (m n : ℕ) (γ M_C p_min δ a : ℝ) : ℝ :=
  γ * Real.exp (2 * M_C / γ) / p_min * finiteSampleRadiusR m n δ a ^ 2

lemma finiteSampleThresholdRho_def (m n : ℕ) (γ M_C p_min δ a : ℝ) :
    finiteSampleThresholdRho m n γ M_C p_min δ a =
      γ * Real.exp (2 * M_C / γ) / p_min * finiteSampleRadiusR m n δ a ^ 2 :=
  (rfl)

end EntropicTransport

end Papers.arxiv_2610_30144

end
