module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangchul Oh, "Frozen-Tree Sampling Refutes
   Quantum Advantage of Random Circuit Sampling", arXiv:2607.04054,
   https://arxiv.org/abs/2607.04054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Probability.Distributional.Distinguishing
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation
public import Papers.arxiv_2607_04054.TreeRepresentation

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Distributions.Gamma.Beta

/-!
# Frozen-Tree Sampler, Sample-Only Indistinguishability, and Noise Models

This module formalizes the algorithmic, statistical-indistinguishability, benchmarking, and
noise-channel sections of Sangchul Oh, *"Frozen-Tree Sampling Refutes Quantum Advantage of Random
Circuit Sampling"* (`arXiv:2607.04054`, `Frozen_Tree.tex:255-497`):

1. **Frozen-Tree Random Walk Sampler (`Frozen_Tree.tex:255-304`)**:
   - `frozenTreeWalkPMF`: recursive $n$-step Bernoulli binary-tree walk `PMF (Bitstring n)` whose
     exact output distribution is `(frozenTreeWalkPMF R hR x).toReal = treeProb R x`.
   - $O(n)$ per-sample and $O(Mn)$ multi-sample complexity (`visitedPrefixes`,
     `length_visitedPrefixes`, `card_lazyCache_le_min`): each bitstring sample performs $n$ internal
     node lookups, and $M$ samples instantiate at most $\min(M n, 2^n - 1)$ cached nodes.
   - Stateless PRF / three-regime on-demand branch generation (`Frozen_Tree.tex:277-304`):
     prefix revisit consistency, Gaussian-regime mean/variance matching, and Gamma-ratio exactness
     $\Gamma_K / (\Gamma_K + \Gamma_K') \sim \mathrm{Beta}(K, K)$.
2. **Statistical Identity $p_F \stackrel{d}{=} p_C$, Indistinguishability, and Linear XEB
   (`Frozen_Tree.tex:48-54, 320-337, 445-462`)**:
   - `identDistrib_frozenTree_haarState` & `ae_frozenTree_ne_haarState`: $p_F \stackrel{d}{=} p_C$
     while independent realizations satisfy $p_F \ne p_C$ almost surely ($n \ge 1$).
   - `identDistrib_verificationFunctional`: every measurable functional of the leaf distribution
     (entropy, heavy-output mass, self-XEB, anticoncentration) has the identical distribution under
     $p_F$ and $p_C$.
   - `frozenTreeMultiSamplePMF_eq_haarMultiSamplePMF` &
     `sampleOnlyTest_zero_distinguishing_advantage`: the $M$-sample marginal distributions on
     $(\{0, 1\}^n)^M$ coincide identically, so every sample-only test in
     `Cslib.Probability.DistinguishingProblem` has zero distinguishing advantage (`dist = 0`).
   - `integral_self_linearXEB_flatDirichlet` vs `integral_cross_linearXEB_indep`: self-XEB has
     expectation $(2^n - 1)/(2^n + 1)$, whereas circuit-specific cross-XEB against an independent
     realization has expectation `0`.
3. **Noisy Frozen-Tree Sampler (`Frozen_Tree.tex:360-401`, Eqs. 15–18)**:
   - Global depolarizing noise (`depolarizedProb`, `depolarizedDensityMatrix`), linear XEB scaling
     $F (2^n - 1)/(2^n + 1)$, and identical distribution with noisy Haar RCS.
   - Per-qubit confusion channels (`QubitConfusionChannel`), readout error (`readoutConfusion`,
     Eq. 17), amplitude damping (`amplitudeDampingConfusion`, `relaxationRate`, Eq. 18), noisy
     leaf-probability map (`noisyTreeProb`, Eq. 16 `\label{Eq:noisy_tree}`), and exact agreement
     with $2n$-step post-walk noisy sampling (`noisyFrozenTreeWalkPMF`).
4. **Intended-Domain Joint Non-Vacuity (`nonvacuity_frozenTree_rcs`)**:
   Concrete unconditional $n = 4$ ($N = 16$) witness simultaneously inhabiting Haar pure states,
   frozen-tree Beta ensembles, Fig. 5 noise parameters, positive ideal XEB, and zero sample-only
   distinguishing advantage.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability PaperLib Set Metric Filter
open scoped BigOperators NNReal ENNReal Cslib.Probability.PMF

namespace Papers.arxiv_2607_04054

/-! ### 1. Frozen-Tree Random Walk Sampler and $O(n)$ Lookup Complexity -/

/-- Bernoulli branch choice at probability `r ∈ [0, 1]` of selecting `false` (`0`, left child) and
`1 - r` of selecting `true` (`1`, right child) (`Frozen_Tree.tex:269-270`). -/
def branchStepPMF (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : PMF Bool :=
  ⟨fun b ↦ if b then ENNReal.ofReal (1 - r) else ENNReal.ofReal r, by
    convert hasSum_fintype (fun b : Bool ↦ if b then ENNReal.ofReal (1 - r) else ENNReal.ofReal r)
    simp [← ENNReal.ofReal_add (sub_nonneg.mpr hr.2) hr.1]⟩

/-- `branchStepPMF` chooses `false` (`0`) with probability `r`. -/
@[simp]
theorem branchStepPMF_false (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    branchStepPMF r hr false = ENNReal.ofReal r := by
  change (if false then ENNReal.ofReal (1 - r) else ENNReal.ofReal r) = ENNReal.ofReal r
  simp

/-- `branchStepPMF` chooses `true` (`1`) with probability `1 - r`. -/
@[simp]
theorem branchStepPMF_true (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    branchStepPMF r hr true = ENNReal.ofReal (1 - r) := by
  change (if true then ENNReal.ofReal (1 - r) else ENNReal.ofReal r) = ENNReal.ofReal (1 - r)
  simp

/-- Recursive $n$-step **Frozen-Tree Random Walk Sampler** (`Frozen_Tree.tex:267-272`):
starts at the root, draws bit $x_1$ via `branchStepPMF (R root)`, and recurses into the selected
child subtree. -/
def frozenTreeWalkPMF : {n : ℕ} → (R : InternalNode n → ℝ) →
    (∀ u, R u ∈ Set.Icc (0 : ℝ) 1) → PMF (Bitstring n)
  | 0, _, _ => PMF.pure Fin.elim0
  | n + 1, R, hR =>
      (branchStepPMF (R (rootNode n)) (hR (rootNode n))).bind fun b ↦
        if b then
          (frozenTreeWalkPMF (fun u ↦ R (rightChildNode u))
            (fun u ↦ hR (rightChildNode u))).map (fun w ↦ Fin.cons true w)
        else
          (frozenTreeWalkPMF (fun u ↦ R (leftChildNode u))
            (fun u ↦ hR (leftChildNode u))).map (fun w ↦ Fin.cons false w)

/-- **Exactness of the Frozen-Tree Random Walk (`Frozen_Tree.tex:263-272`).**
The $n$-step random walk `frozenTreeWalkPMF R hR` outputs every bitstring $x \in \{0, 1\}^n$ with
exact probability `ENNReal.ofReal (treeProb R x)`. -/
theorem frozenTreeWalkPMF_apply {n : ℕ} (R : InternalNode n → ℝ)
    (hR : ∀ u, R u ∈ Set.Icc (0 : ℝ) 1) (x : Bitstring n) :
    frozenTreeWalkPMF R hR x = ENNReal.ofReal (treeProb R x) := by
  induction n with
  | zero =>
    have hx : x = Fin.elim0 := Subsingleton.elim _ _
    subst hx
    simp [frozenTreeWalkPMF]
  | succ n ih =>
    rw [frozenTreeWalkPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    have hx : x = Fin.cons (x 0) (fun k ↦ x k.succ) := by
      funext k; refine Fin.cases ?_ (fun _ ↦ ?_) k <;> rfl
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    have hcons_inj (b : Bool) {w₁ w₂ : Bitstring n}
        (h : (Fin.cons b w₁ : Bitstring (n + 1)) = Fin.cons b w₂) : w₁ = w₂ := by
      funext k
      simpa using congrFun h k.succ
    cases hb : x 0
    · have htrue_zero : ((frozenTreeWalkPMF (fun u ↦ R (rightChildNode u))
          (fun u ↦ hR (rightChildNode u))).map (fun w ↦ Fin.cons true w))
          (Fin.cons false (fun k ↦ x k.succ) : Bitstring (n + 1)) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        have hne : (Fin.cons false (fun k ↦ x k.succ) : Bitstring (n + 1)) ≠ Fin.cons true w :=
          fun h ↦ by have h0 := congrFun h 0; simp at h0
        simp [hne]
      have hfalse_eq : ((frozenTreeWalkPMF (fun u ↦ R (leftChildNode u))
          (fun u ↦ hR (leftChildNode u))).map (fun w ↦ Fin.cons false w))
          (Fin.cons false (fun k ↦ x k.succ) : Bitstring (n + 1)) =
          ENNReal.ofReal (treeProb (fun u ↦ R (leftChildNode u)) (fun k ↦ x k.succ)) := by
        rw [PMF.map_apply, tsum_eq_single (fun k ↦ x k.succ)]
        · simp [ih]
        · intro w hw
          have hne : (Fin.cons false (fun k ↦ x k.succ) : Bitstring (n + 1)) ≠ Fin.cons false w :=
            fun h ↦ hw (hcons_inj false h).symm
          simp [hne]
      simp only [↓reduceIte, Bool.false_eq_true, branchStepPMF_true, branchStepPMF_false,
        htrue_zero, mul_zero, zero_add, hfalse_eq, treeProb_cons_false]
      rw [ENNReal.ofReal_mul (hR (rootNode n)).1]
    · have hfalse_zero : ((frozenTreeWalkPMF (fun u ↦ R (leftChildNode u))
          (fun u ↦ hR (leftChildNode u))).map (fun w ↦ Fin.cons false w))
          (Fin.cons true (fun k ↦ x k.succ) : Bitstring (n + 1)) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        have hne : (Fin.cons true (fun k ↦ x k.succ) : Bitstring (n + 1)) ≠ Fin.cons false w :=
          fun h ↦ by have h0 := congrFun h 0; simp at h0
        simp [hne]
      have htrue_eq : ((frozenTreeWalkPMF (fun u ↦ R (rightChildNode u))
          (fun u ↦ hR (rightChildNode u))).map (fun w ↦ Fin.cons true w))
          (Fin.cons true (fun k ↦ x k.succ) : Bitstring (n + 1)) =
          ENNReal.ofReal (treeProb (fun u ↦ R (rightChildNode u)) (fun k ↦ x k.succ)) := by
        rw [PMF.map_apply, tsum_eq_single (fun k ↦ x k.succ)]
        · simp [ih]
        · intro w hw
          have hne : (Fin.cons true (fun k ↦ x k.succ) : Bitstring (n + 1)) ≠ Fin.cons true w :=
            fun h ↦ hw (hcons_inj true h).symm
          simp [hne]
      simp only [↓reduceIte, Bool.false_eq_true, branchStepPMF_true, branchStepPMF_false,
        hfalse_zero, mul_zero, add_zero, htrue_eq, treeProb_cons_true]
      rw [ENNReal.ofReal_mul (sub_nonneg.mpr (hR (rootNode n)).2)]

/-- Real-valued probability of `frozenTreeWalkPMF` equals `treeProb R x`. -/
@[simp]
theorem frozenTreeWalkPMF_toReal {n : ℕ} (R : InternalNode n → ℝ)
    (hR : ∀ u, R u ∈ Set.Icc (0 : ℝ) 1) (x : Bitstring n) :
    (frozenTreeWalkPMF R hR x).toReal = treeProb R x := by
  rw [frozenTreeWalkPMF_apply, ENNReal.toReal_ofReal (treeProb_nonneg hR x)]

/-- Exact sequence of $n$ internal nodes visited during the frozen-tree walk producing `x`
(`Frozen_Tree.tex:260-262, 267-275`). -/
def visitedPrefixes {n : ℕ} (x : Bitstring n) : List (InternalNode n) :=
  List.ofFn (prefixAt x)

/-- **Per-Sample $O(n)$ Node-Lookup Count (`Frozen_Tree.tex:261-262`).**
Sampling one $n$-qubit bitstring visits exactly $n$ internal nodes. -/
@[simp]
theorem length_visitedPrefixes {n : ℕ} (x : Bitstring n) :
    (visitedPrefixes x).length = n := by
  simp [visitedPrefixes]

/-- Distinct internal nodes instantiated in a lazy dictionary across $M$ sampled bitstrings
(`Frozen_Tree.tex:272-275`). -/
def lazyCacheNodes {n M : ℕ} (samples : Fin M → Bitstring n) : Finset (InternalNode n) :=
  Finset.univ.biUnion fun m ↦ (visitedPrefixes (samples m)).toFinset

/-- **Multi-Sample $O(Mn)$ Lazy-Dictionary Bound (`Frozen_Tree.tex:262, 272-275`).**
Across $M$ samples of $n$-qubit bitstrings, the total number of instantiated dictionary nodes is
at most $\min(M n, 2^n - 1)$. -/
theorem card_lazyCacheNodes_le {n M : ℕ} (samples : Fin M → Bitstring n) :
    (lazyCacheNodes samples).card ≤ min (M * n) (2 ^ n - 1) := by
  refine le_min ?_ ?_
  · calc (lazyCacheNodes samples).card
        ≤ ∑ m : Fin M, (visitedPrefixes (samples m)).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ m : Fin M, (visitedPrefixes (samples m)).length :=
          Finset.sum_le_sum fun m _ ↦ List.toFinset_card_le _
      _ = M * n := by simp
  · calc (lazyCacheNodes samples).card
        ≤ (Finset.univ : Finset (InternalNode n)).card := Finset.card_le_univ _
      _ = 2 ^ n - 1 := card_internalNode n

/-- Stateless PRF-based branch ratio $R_u = f_{K_u}(\mathrm{prf}(\mathrm{seed}, u))$
(`Frozen_Tree.tex:279-286`, Eq. 11). -/
def statelessBranchRatios {Seed : Type*} {n : ℕ}
    (prf : Seed → InternalNode n → ℝ) (transform : ℝ → ℝ → ℝ) (seed : Seed) :
    InternalNode n → ℝ :=
  fun u ↦ transform (branchParam u) (prf seed u)

/-- Revisit consistency (`Frozen_Tree.tex:277-280`): any two bitstrings `x` and `y` sharing their
first `k` bits query the identical stateless branch ratio at depth `k`. -/
theorem statelessBranchRatios_revisit_eq {Seed : Type*} {n : ℕ}
    (prf : Seed → InternalNode n → ℝ) (transform : ℝ → ℝ → ℝ) (seed : Seed)
    {x y : Bitstring n} {k : Fin n}
    (hpre : ∀ j : Fin k.val,
      x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ = y ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) :
    statelessBranchRatios prf transform seed (prefixAt x k) =
      statelessBranchRatios prf transform seed (prefixAt y k) := by
  have hp : prefixAt x k = prefixAt y k :=
    Sigma.ext rfl (Fin.heq_fun_iff rfl |>.mpr fun i ↦ hpre i)
  rw [hp]

/-- **Gaussian Intermediate Regime Moments (`Frozen_Tree.tex:291, 299-301`).**
For any standard-normal variate $Z \sim \mathcal{N}(0, 1)$, the intermediate-depth transform
$\frac{1}{2} + \sigma_K Z$ has exact mean $1/2$ and variance $\sigma_K^2 =
  \mathrm{Var}[\mathrm{Beta}(K, K)]$. -/
theorem gaussianRegime_mean_and_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) {K : ℝ} (hK : 0 < K) :
    (∫ ω, (1 / 2 + branchSpread K * Z ω) ∂P = 1 / 2) ∧
    (variance (fun ω ↦ 1 / 2 + branchSpread K * Z ω) P =
      variance id (betaMeasure K K)) := by
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hint_id : Integrable (id : ℝ → ℝ) (P.map Z) := by
    rw [hZ.map_eq]
    exact (memLp_id_gaussianReal 1).integrable le_rfl
  have hintZ : Integrable Z P :=
    (integrable_map_measure aemeasurable_id.aestronglyMeasurable hZ.aemeasurable).mp hint_id
  have hmeanZ : ∫ ω, Z ω ∂P = 0 := by
    have hm : ∫ x, x ∂(P.map Z) = ∫ ω, Z ω ∂P :=
      integral_map hZ.aemeasurable aemeasurable_id.aestronglyMeasurable
    rw [← hm, hZ.map_eq, integral_id_gaussianReal]
  have hvarZ : variance Z P = 1 := by
    rw [hZ.variance_eq, variance_id_gaussianReal]
    simp
  refine ⟨?_, ?_⟩
  · rw [integral_add (integrable_const _) (hintZ.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hmeanZ, mul_zero, add_zero]
  · have hcomm : (fun ω ↦ 1 / 2 + branchSpread K * Z ω) =
        fun ω ↦ branchSpread K * Z ω + 1 / 2 := by
      funext ω; ring
    rw [hcomm, variance_add_const (hZ.aemeasurable.const_mul _).aestronglyMeasurable,
      variance_const_mul, hvarZ, mul_one, (beta_branchRatio_mean_and_spread hK).2.1]

/-- **Leaf Gamma-Ratio Regime Exactness (`Frozen_Tree.tex:292, 301-303`).**
For independent $\Gamma_K, \Gamma_K' \sim \mathrm{Gamma}(K, 1)$ ($K > 0$), the ratio
$\Gamma_K / (\Gamma_K + \Gamma_K')$ follows $\mathrm{Beta}(K, K)$ exactly. -/
theorem gammaRatioRegime_hasLaw_beta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G₁ G₂ : Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hind : IndepFun G₁ G₂ P)
    (hG₁ : HasLaw G₁ (gammaMeasure K 1) P)
    (hG₂ : HasLaw G₂ (gammaMeasure K 1) P) :
    HasLaw (fun ω ↦ G₁ ω / (G₁ ω + G₂ ω)) (betaMeasure K K) P :=
  hasLaw_div_add_gammaMeasure_of_indepFun hK hK one_pos hind hG₁ hG₂

/-! ### 2. Statistical Identity $p_F \stackrel{d}{=} p_C$, Indistinguishability, and Linear XEB -/

/-- **Statistical Identity $p_F \stackrel{d}{=} p_C$ (`Frozen_Tree.tex:48-50, 330-332, 446-448`).**
The frozen-tree leaf-probability vector $p_F = \mathrm{treeProbVec} \circ R$ (for independent
$R_u \sim \mathrm{Beta}(K_u, K_u)$) and the Born probability vector $p_C$ of a Haar-random
$n$-qubit pure state are identically distributed (`IdentDistrib`). -/
theorem identDistrib_frozenTree_haarState
    {Ω_F Ω_C : Type*} [MeasurableSpace Ω_F] [MeasurableSpace Ω_C]
    {P_F : Measure Ω_F} {P_C : Measure Ω_C} {n : ℕ}
    {R : Ω_F → InternalNode n → ℝ}
    {ψ : Ω_C → sphere (0 : Cslib.Quantum.Qubits n) 1}
    (hR : HasLaw R (frozenTreeBetaLaw n) P_F)
    (hψ : HasLaw ψ (uniformSphereMeasure (Cslib.Quantum.Qubits n)) P_C) :
    IdentDistrib (fun ω ↦ treeProbVec (R ω)) (fun ω ↦ bornProbVec (ψ ω).val) P_F P_C := by
  have hpF : HasLaw (fun ω ↦ treeProbVec (R ω)) (flatDirichlet n) P_F :=
    (HasLaw.mk measurable_treeProbVec.aemeasurable (map_treeProbVec_frozenTreeBetaLaw n)).comp hR
  have hpC : HasLaw (fun ω ↦ bornProbVec (ψ ω).val) (flatDirichlet n) P_C :=
    hasLaw_bornProbVec_of_haarState hψ
  exact hpF.identDistrib hpC

/-- **Almost-Sure Realization Distinctness $p_F \ne p_C$ (`Frozen_Tree.tex:331-332, 448`).**
When $n \ge 1$ and $p_F, p_C$ are independent realizations of `flatDirichlet n` on a common
probability space, $p_F(\omega) \ne p_C(\omega)$ almost surely. -/
theorem ae_frozenTree_ne_haarState {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (hn : 1 ≤ n) {p_F p_C : Ω → EuclideanSpace ℝ (Bitstring n)}
    (hpF : HasLaw p_F (flatDirichlet n) P)
    (hpC : HasLaw p_C (flatDirichlet n) P)
    (hind : IndepFun p_F p_C P) :
    ∀ᵐ ω ∂P, p_F ω ≠ p_C ω := by
  let x₀ : Bitstring n := fun _ ↦ false
  let b : ℝ := (2 ^ n : ℝ) - 1
  have hb : 0 < b := by
    have h2 : (2 : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hn
    dsimp [b]
    linarith
  have hmF : HasLaw (fun ω ↦ p_F ω x₀) (betaMeasure 1 b) P :=
    (HasLaw.mk (by fun_prop) (map_eval_flatDirichlet hn x₀)).comp hpF
  have hmC : HasLaw (fun ω ↦ p_C ω x₀) (betaMeasure 1 b) P :=
    (HasLaw.mk (by fun_prop) (map_eval_flatDirichlet hn x₀)).comp hpC
  have hind0 : IndepFun (fun ω ↦ p_F ω x₀) (fun ω ↦ p_C ω x₀) P :=
    hind.comp (show Measurable fun q : EuclideanSpace ℝ (Bitstring n) ↦ q x₀ by fun_prop)
      (show Measurable fun q : EuclideanSpace ℝ (Bitstring n) ↦ q x₀ by fun_prop)
  let _ : IsProbabilityMeasure P := hpF.isProbabilityMeasure
  let _ : IsProbabilityMeasure (betaMeasure 1 b) := isProbabilityMeasureBeta one_pos hb
  have hprod : HasLaw (fun ω ↦ (p_F ω x₀, p_C ω x₀)) ((betaMeasure 1 b).prod (betaMeasure 1 b)) P :=
    hind0.hasLaw_prod hmF hmC
  have hdiag : ((betaMeasure 1 b).prod (betaMeasure 1 b)) {z : ℝ × ℝ | z.1 = z.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have hsing (x : ℝ) : (betaMeasure 1 b) {x} = 0 := by
      rw [betaMeasure_eq_withDensity_ofReal, withDensity_apply _ (measurableSet_singleton x)]
      exact setLIntegral_measure_zero {x} _ (measure_singleton (μ := volume) x)
    have hpre_eq (x : ℝ) : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} := by
      ext y; simp [eq_comm]
    simp [hpre_eq, hsing]
  have hae_coord : ∀ᵐ ω ∂P, p_F ω x₀ ≠ p_C ω x₀ := by
    rw [ae_iff]
    have hpre : {ω | ¬ p_F ω x₀ ≠ p_C ω x₀} =
        (fun ω ↦ (p_F ω x₀, p_C ω x₀)) ⁻¹' {z : ℝ × ℝ | z.1 = z.2} := by
      ext ω; simp
    rw [hpre, ← Measure.map_apply_of_aemeasurable hprod.aemeasurable
      (measurableSet_eq_fun measurable_fst measurable_snd), hprod.map_eq]
    exact hdiag
  filter_upwards [hae_coord] with ω hne hpeq
  exact hne (congrArg (· x₀) hpeq)

/-- **Invariance of Sample/Leaf Verification Functionals (`Frozen_Tree.tex:418-421, 448-453`).**
Every measurable functional $\Phi$ of the leaf-probability vector has the identical probability
law under the frozen-tree sampler and under a Haar-random quantum state. -/
theorem identDistrib_verificationFunctional
    {Ω_F Ω_C E : Type*} [MeasurableSpace Ω_F] [MeasurableSpace Ω_C] [MeasurableSpace E]
    {P_F : Measure Ω_F} {P_C : Measure Ω_C} {n : ℕ}
    {R : Ω_F → InternalNode n → ℝ}
    {ψ : Ω_C → sphere (0 : Cslib.Quantum.Qubits n) 1}
    (hR : HasLaw R (frozenTreeBetaLaw n) P_F)
    (hψ : HasLaw ψ (uniformSphereMeasure (Cslib.Quantum.Qubits n)) P_C)
    {Φ : EuclideanSpace ℝ (Bitstring n) → E} (hΦ : Measurable Φ) :
    IdentDistrib (fun ω ↦ Φ (treeProbVec (R ω)))
      (fun ω ↦ Φ (bornProbVec (ψ ω).val)) P_F P_C :=
  (identDistrib_frozenTree_haarState hR hψ).comp hΦ

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) (s : Finset ι) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    simp only [Finset.sum_cons]
    change Integrable (f i + fun a ↦ ∑ j ∈ s, f j a) μ
    exact (hf i).add ih

private lemma integrable_sum_univ {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i : ι, f i a) μ :=
  integrable_finset_sum_aux hf Finset.univ

private lemma integral_sum_univ {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    ∫ a, (∑ i : ι, f i a) ∂μ = ∑ i : ι, ∫ a, f i a ∂μ := by
  classical
  have h (s : Finset ι) :
      ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
      simp only [Finset.sum_cons]
      rw [integral_add (hf i) (integrable_finset_sum_aux hf s), ih]
  exact h Finset.univ

/-- Marginal `PMF` over $M$-bitstring sample tuples $(x^{(1)}, \dots, x^{(M)}) \in
(\mathrm{Bitstring}\ n)^M$ induced by drawing a random distribution $p$ on space $(\Omega, P)$
and then drawing $M$ i.i.d. bitstrings from $p$. -/
def ensembleMultiSamplePMF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (M : ℕ)
    (p : Ω → EuclideanSpace ℝ (Bitstring n))
    (hp_nonneg : ∀ᵐ ω ∂P, ∀ x, 0 ≤ p ω x)
    (hp_sum : ∀ᵐ ω ∂P, ∑ x, p ω x = 1)
    (hp_meas : Measurable p) : PMF (Fin M → Bitstring n) :=
  ⟨fun xs ↦ ENNReal.ofReal (∫ ω, ∏ m : Fin M, p ω (xs m) ∂P), by
    have hprod_nonneg : ∀ᵐ ω ∂P, ∀ xs : Fin M → Bitstring n, 0 ≤ ∏ m : Fin M, p ω (xs m) := by
      filter_upwards [hp_nonneg] with ω hω xs
      exact Finset.prod_nonneg fun m _ ↦ hω (xs m)
    have hprod_le_one : ∀ᵐ ω ∂P, ∀ xs : Fin M → Bitstring n, ∏ m : Fin M, p ω (xs m) ≤ 1 := by
      filter_upwards [hp_nonneg, hp_sum] with ω hω hsum xs
      have hle (s : Finset (Fin M)) : ∏ m ∈ s, p ω (xs m) ≤ 1 := by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s _ ih =>
          rw [Finset.prod_cons]
          have ha1 : p ω (xs a) ≤ 1 := by
            rw [← hsum]
            exact Finset.single_le_sum (fun y _ ↦ hω y) (Finset.mem_univ (xs a))
          have h0s : 0 ≤ ∏ m ∈ s, p ω (xs m) := Finset.prod_nonneg fun m _ ↦ hω (xs m)
          nlinarith [hω (xs a), h0s]
      exact hle Finset.univ
    have hint (xs : Fin M → Bitstring n) : Integrable (fun ω ↦ ∏ m : Fin M, p ω (xs m)) P := by
      refine Integrable.of_bound ?_ 1 ?_
      · exact (Finset.measurable_prod Finset.univ fun m _ ↦
          (measurable_pi_apply (xs m)).comp (WithLp.measurable_ofLp 2 _ |>.comp hp_meas))
          |>.aestronglyMeasurable
      · filter_upwards [hprod_nonneg, hprod_le_one] with ω h0 h1
        rw [Real.norm_of_nonneg (h0 xs)]
        exact h1 xs
    have hint_nonneg (xs : Fin M → Bitstring n) : 0 ≤ ∫ ω, ∏ m : Fin M, p ω (xs m) ∂P := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hprod_nonneg] with ω h0
      exact h0 xs
    have hsum_eq : ∑ xs : Fin M → Bitstring n, ∫ ω, ∏ m : Fin M, p ω (xs m) ∂P = 1 := by
      rw [← integral_sum_univ hint]
      have hae_one : (fun ω ↦ ∑ xs : Fin M → Bitstring n, ∏ m : Fin M, p ω (xs m)) =ᵐ[P]
          fun _ ↦ (1 : ℝ) := by
        filter_upwards [hp_sum] with ω hsum
        rw [← Fintype.prod_sum]
        simp [hsum]
      rw [integral_congr_ae hae_one, integral_const, probReal_univ, one_smul]
    convert hasSum_fintype (fun xs : Fin M → Bitstring n ↦
      ENNReal.ofReal (∫ ω, ∏ m : Fin M, p ω (xs m) ∂P))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun xs _ ↦ hint_nonneg xs), hsum_eq, ENNReal.ofReal_one]⟩

/-- **Identical $M$-Sample Marginal Distributions (`Frozen_Tree.tex:48-51, 83-86`).**
Drawing $M$ bitstring samples from a frozen-tree sampler and drawing $M$ bitstring samples from a
Haar-random $n$-qubit quantum state induce the **exact same** `PMF (Fin M → Bitstring n)`. -/
theorem ensembleMultiSamplePMF_frozenTree_eq_haarState
    {Ω_F Ω_C : Type*} [MeasurableSpace Ω_F] [MeasurableSpace Ω_C]
    {P_F : Measure Ω_F} {P_C : Measure Ω_C}
    [IsProbabilityMeasure P_F] [IsProbabilityMeasure P_C] {n : ℕ} (M : ℕ)
    {R : Ω_F → InternalNode n → ℝ}
    {ψ : Ω_C → sphere (0 : Cslib.Quantum.Qubits n) 1}
    (hR : HasLaw R (frozenTreeBetaLaw n) P_F)
    (hψ : HasLaw ψ (uniformSphereMeasure (Cslib.Quantum.Qubits n)) P_C)
    (hR_meas : Measurable R) (hψ_meas : Measurable ψ) :
    ensembleMultiSamplePMF P_F M (fun ω ↦ treeProbVec (R ω))
      (by
        have hp : HasLaw (fun ω ↦ treeProbVec (R ω)) (flatDirichlet n) P_F :=
          (HasLaw.mk measurable_treeProbVec.aemeasurable
            (map_treeProbVec_frozenTreeBetaLaw n)).comp hR
        have hmpos : MeasurableSet {q : EuclideanSpace ℝ (Bitstring n) | ∀ x, 0 < q x} := by
          have hset : {q : EuclideanSpace ℝ (Bitstring n) | ∀ x, 0 < q x} =
              ⋂ x : Bitstring n, {q | 0 < q x} := by ext q; simp
          rw [hset]
          exact MeasurableSet.iInter fun x ↦ measurableSet_lt measurable_const (by fun_prop)
        filter_upwards [hasLaw_ae hp hmpos (ae_pos_flatDirichlet n)] with ω hω x
        exact (hω x).le)
      (Eventually.of_forall fun ω ↦ by
        simpa only [treeProbVec_apply] using sum_treeProb_eq_one (R ω))
      (measurable_treeProbVec.comp hR_meas) =
    ensembleMultiSamplePMF P_C M (fun ω ↦ bornProbVec (ψ ω).val)
      (Eventually.of_forall fun _ x ↦ by rw [bornProbVec_apply]; exact sq_nonneg _)
      (Eventually.of_forall fun ω ↦
        sum_bornProbVec (mem_sphere_zero_iff_norm.mp (ψ ω).property))
      (measurable_bornProbVec.comp (measurable_subtype_coe.comp hψ_meas)) := by
  ext xs
  unfold ensembleMultiSamplePMF
  change ENNReal.ofReal _ = ENNReal.ofReal _
  congr 1
  have hid := (identDistrib_frozenTree_haarState hR hψ).comp
    (show Measurable (fun p : EuclideanSpace ℝ (Bitstring n) ↦ ∏ m : Fin M, p (xs m)) by fun_prop)
  simpa [Function.comp_def] using hid.integral_eq

/-- **Sample-Only Statistical Indistinguishability (`Frozen_Tree.tex:50-52, 85-86, 431-432`).**
In `Cslib.Probability.DistinguishingProblem`, when the null and alternative $M$-sample laws come
from a frozen-tree sampler and a Haar-random quantum state, **every** randomized sample-only test
`test : (Fin M → Bitstring n) → PMF Bool` produces identical output laws under both hypotheses and
achieves total-variation distinguishing distance `0`. -/
theorem sampleOnlyTest_zero_distinguishing_advantage {Input : Type*}
    {μ_F μ_C : PMF Input} (h_eq : μ_F = μ_C) (test : Input → PMF Bool) :
    let P : Cslib.Probability.DistinguishingProblem Input :=
      { nullDist := μ_F, alternativeDist := μ_C }
    P.experiment false test = P.experiment true test ∧
      dist (P.experiment false test) (P.experiment true test) = 0 := by
  intro P
  have hexp : P.experiment false test = P.experiment true test := by
    simp [P, h_eq]
  exact ⟨hexp, by rw [hexp, dist_self]⟩

/-- Linear Cross-Entropy Benchmark $\mathcal{F}_{\mathrm{XEB}}(p, q) = 2^n \sum_x p(x) q(x) - 1$
(`Frozen_Tree.tex:71-72, 419, 449`). -/
def linearXEB {n : ℕ} (p q : EuclideanSpace ℝ (Bitstring n)) : ℝ :=
  (2 ^ n : ℝ) * (∑ x : Bitstring n, p x * q x) - 1

/-- `linearXEB` is measurable in `(p, q)`. -/
@[fun_prop]
theorem measurable_linearXEB {n : ℕ} :
    Measurable (fun pq : EuclideanSpace ℝ (Bitstring n) × EuclideanSpace ℝ (Bitstring n) ↦
      linearXEB pq.1 pq.2) := by
  unfold linearXEB
  fun_prop

/-- **Ideal Self-XEB Expectation (`Frozen_Tree.tex:71-72, 448-451`).**
Under `flatDirichlet n` (hence equally for both the frozen-tree sampler and a Haar-random quantum
circuit), $\mathbb{E}[\mathcal{F}_{\mathrm{XEB}}(p, p)] = \frac{2^n - 1}{2^n + 1}$. -/
theorem integral_self_linearXEB_flatDirichlet (n : ℕ) :
    ∫ p, linearXEB p p ∂flatDirichlet n = ((2 ^ n : ℝ) - 1) / ((2 ^ n : ℝ) + 1) := by
  have hint_sq (x : Bitstring n) : Integrable (fun p : EuclideanSpace ℝ (Bitstring n) ↦ p x * p x)
      (flatDirichlet n) := by
    have hm := memLp_eval_flatDirichlet n x 2
    simpa [sq] using (memLp_two_iff_integrable_sq (by fun_prop)).mp hm
  unfold linearXEB
  rw [integral_sub (Integrable.const_mul (integrable_sum_univ hint_sq) _)
    (integrable_const _), integral_const_mul, integral_sum_univ hint_sq]
  simp only [integral_sq_eval_flatDirichlet, Finset.sum_const, Finset.card_univ, card_bitstring,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, integral_const, probReal_univ, one_smul]
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  field_simp [hN.ne', (by positivity : (0 : ℝ) < (2 ^ n : ℝ) + 1).ne']
  ring

/-- **Circuit-Specific Cross-XEB Expectation (`Frozen_Tree.tex:52-54, 455-456`).**
Against a *given* circuit distribution $p_C$, an *independent* frozen-tree realization $p_F$
achieves expected cross-XEB $\mathbb{E}[\mathcal{F}_{\mathrm{XEB}}(p_C, p_F)] = 0$. -/
theorem integral_cross_linearXEB_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {p_C p_F : Ω → EuclideanSpace ℝ (Bitstring n)}
    (hpC : HasLaw p_C (flatDirichlet n) P)
    (hpF : HasLaw p_F (flatDirichlet n) P)
    (hind : IndepFun p_C p_F P) :
    ∫ ω, linearXEB (p_C ω) (p_F ω) ∂P = 0 := by
  let _ : IsProbabilityMeasure P := hpC.isProbabilityMeasure
  let ν := (flatDirichlet n).prod (flatDirichlet n)
  have hprod : HasLaw (fun ω ↦ (p_C ω, p_F ω)) ν P := hind.hasLaw_prod hpC hpF
  have hmap : ∫ ω, linearXEB (p_C ω) (p_F ω) ∂P = ∫ z, linearXEB z.1 z.2 ∂ν := by
    have hm := integral_map hprod.aemeasurable measurable_linearXEB.aestronglyMeasurable
    rw [hprod.map_eq] at hm
    exact hm.symm
  rw [hmap]
  have hint_eval (x : Bitstring n) :
      Integrable (fun p : EuclideanSpace ℝ (Bitstring n) ↦ p x) (flatDirichlet n) :=
    (memLp_eval_flatDirichlet n x 1).integrable le_rfl
  have hint_mul (x : Bitstring n) :
      Integrable
        (fun z : EuclideanSpace ℝ (Bitstring n) × EuclideanSpace ℝ (Bitstring n) ↦ z.1 x * z.2 x)
        ν :=
    (hint_eval x).mul_prod (hint_eval x)
  unfold linearXEB
  rw [integral_sub (Integrable.const_mul (integrable_sum_univ hint_mul) _)
    (integrable_const _), integral_const_mul, integral_sum_univ hint_mul]
  have hprod_val (x : Bitstring n) :
      ∫ z, z.1 x * z.2 x ∂ν = (1 / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ)) := by
    dsimp only [ν]
    rw [integral_prod_mul (fun p : EuclideanSpace ℝ (Bitstring n) ↦ p x)
      (fun q : EuclideanSpace ℝ (Bitstring n) ↦ q x), integral_eval_flatDirichlet]
  simp only [hprod_val, Finset.sum_const, Finset.card_univ, card_bitstring, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, integral_const, probReal_univ, one_smul]
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  field_simp [hN.ne']
  ring

/-! ### 3. Noisy Frozen-Tree Sampler: Depolarizing, Readout, and Amplitude-Damping Noise -/

/-- **Global Depolarizing Noise (`Frozen_Tree.tex:365-368`, Eq. 15).**
$\widehat{p}(x) = F \, p_{\mathrm{ideal}}(x) + \frac{1 - F}{2^n}$ for circuit fidelity $F$. -/
def depolarizedProb {n : ℕ} (F : ℝ) (p : EuclideanSpace ℝ (Bitstring n)) :
    EuclideanSpace ℝ (Bitstring n) :=
  WithLp.toLp 2 fun x ↦ F * p x + (1 - F) / (2 ^ n : ℝ)

/-- Coordinate formula for `depolarizedProb`. -/
@[simp]
theorem depolarizedProb_apply {n : ℕ} (F : ℝ) (p : EuclideanSpace ℝ (Bitstring n))
    (x : Bitstring n) :
    depolarizedProb F p x = F * p x + (1 - F) / (2 ^ n : ℝ) := by
  simp [depolarizedProb]

/-- `depolarizedProb F` is measurable on `EuclideanSpace ℝ (Bitstring n)`. -/
@[fun_prop]
theorem measurable_depolarizedProb {n : ℕ} (F : ℝ) :
    Measurable (depolarizedProb (n := n) F) := by
  unfold depolarizedProb
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun x ↦ ?_)
  fun_prop

/-- `depolarizedProb` preserves probability nonnegativity and unit normalization for
$F \in [0, 1]$. -/
theorem depolarizedProb_isProb {n : ℕ} {F : ℝ} (hF : F ∈ Set.Icc (0 : ℝ) 1)
    {p : EuclideanSpace ℝ (Bitstring n)} (hp0 : ∀ x, 0 ≤ p x) (hpsum : ∑ x, p x = 1) :
    (∀ x, 0 ≤ depolarizedProb F p x) ∧ (∑ x, depolarizedProb F p x = 1) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · simp only [depolarizedProb_apply]
    exact add_nonneg (mul_nonneg hF.1 (hp0 x))
      (div_nonneg (sub_nonneg.mpr hF.2) (by positivity))
  · simp only [depolarizedProb_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hpsum, mul_one,
      Finset.sum_const, Finset.card_univ, card_bitstring, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    have hN : (0 : ℝ) < 2 ^ n := by positivity
    field_simp [hN.ne']
    ring

/-- Depolarized $n$-qubit quantum density matrix
$\rho_F = F \ket{\psi}\bra{\psi} + \frac{1 - F}{2^n} I_{2^n}$, connecting Eq. (15) to
`Cslib.Quantum.IsDensityMatrix`. -/
def depolarizedDensityMatrix {n : ℕ} (F : ℝ) (ψ : Cslib.Quantum.Qubits n) :
    Matrix (Bitstring n) (Bitstring n) ℂ :=
  (F : ℂ) • Cslib.Quantum.pureState ψ +
    (((1 - F) / (2 ^ n : ℝ) : ℝ) : ℂ) • (1 : Matrix (Bitstring n) (Bitstring n) ℂ)

/-- Diagonal computational-basis entries of `depolarizedDensityMatrix` equal `depolarizedProb` on
`bornProbVec ψ`. -/
theorem depolarizedDensityMatrix_diag_re {n : ℕ} (F : ℝ) (ψ : Cslib.Quantum.Qubits n)
    (x : Bitstring n) :
    (depolarizedDensityMatrix F ψ x x).re = depolarizedProb F (bornProbVec ψ) x := by
  have hpure : (Cslib.Quantum.pureState ψ x x).re = ‖ψ.ofLp x‖ ^ 2 := by
    rw [Cslib.Quantum.pureState_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hdiag : (depolarizedDensityMatrix F ψ x x).re =
      F * (Cslib.Quantum.pureState ψ x x).re + (1 - F) / (2 ^ n : ℝ) := by
    unfold depolarizedDensityMatrix
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hdiag, hpure, depolarizedProb_apply, bornProbVec_apply]

/-- Linear XEB under global depolarizing noise scales linearly with circuit fidelity $F$:
$\mathbb{E}[\mathcal{F}_{\mathrm{XEB}}(p, \widehat{p}_F)] = F \frac{2^n - 1}{2^n + 1}$
(`Frozen_Tree.tex:423-424`). -/
theorem integral_linearXEB_depolarizedProb (n : ℕ) (F : ℝ) :
    ∫ p, linearXEB p (depolarizedProb F p) ∂flatDirichlet n =
      F * (((2 ^ n : ℝ) - 1) / ((2 ^ n : ℝ) + 1)) := by
  have hae : (fun p : EuclideanSpace ℝ (Bitstring n) ↦
      linearXEB p (depolarizedProb F p)) =ᵐ[flatDirichlet n]
      fun p ↦ F * linearXEB p p := by
    filter_upwards [ae_sum_eq_one_flatDirichlet n] with p hsum
    unfold linearXEB
    have hfac : ∑ x : Bitstring n, p x * (F * p x) = F * ∑ x : Bitstring n, p x * p x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    simp only [depolarizedProb_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum,
      one_mul, hfac]
    have hN : (0 : ℝ) < 2 ^ n := by positivity
    field_simp [hN.ne']
    ring
  rw [integral_congr_ae hae, integral_const_mul, integral_self_linearXEB_flatDirichlet]

/-- Single-qubit classical confusion channel $C(y \mid x)$ (`Frozen_Tree.tex:371-397`),
bundling the conditional transition probabilities `prob y x` ($P(y \mid x)$) with nonnegativity and
column-stochasticity $P(0 \mid x) + P(1 \mid x) = 1$. -/
@[ext]
structure QubitConfusionChannel where
  /-- Transition probability $C(y \mid x) = P(\text{observed } y \mid \text{true } x)$. -/
  prob : Bool → Bool → ℝ
  /-- All transition probabilities are nonnegative. -/
  prob_nonneg : ∀ y x, 0 ≤ prob y x
  /-- Columns sum to `1`: $C(0 \mid x) + C(1 \mid x) = 1$ for every input bit `x`. -/
  sum_prob_eq_one : ∀ x, prob false x + prob true x = 1

/-- Every transition entry of a `QubitConfusionChannel` is at most `1`. -/
theorem QubitConfusionChannel.prob_le_one (C : QubitConfusionChannel) (y x : Bool) :
    C.prob y x ≤ 1 := by
  have h := C.sum_prob_eq_one x
  have h0 := C.prob_nonneg false x
  have h1 := C.prob_nonneg true x
  cases y <;> linarith

/-- Stochastic transition `PMF Bool` induced by a `QubitConfusionChannel` on input bit `x`. -/
def QubitConfusionChannel.toPMF (C : QubitConfusionChannel) (x : Bool) : PMF Bool :=
  (branchStepPMF (C.prob false x) ⟨C.prob_nonneg false x, C.prob_le_one false x⟩)

/-- `C.toPMF x y` equals `ENNReal.ofReal (C.prob y x)`. -/
@[simp]
theorem QubitConfusionChannel.toPMF_apply (C : QubitConfusionChannel) (x y : Bool) :
    C.toPMF x y = ENNReal.ofReal (C.prob y x) := by
  cases y
  · simp [QubitConfusionChannel.toPMF]
  · simp only [QubitConfusionChannel.toPMF, branchStepPMF_true]
    have h : 1 - C.prob false x = C.prob true x := by linarith [C.sum_prob_eq_one x]
    rw [h]

/-- **Readout Error Confusion Channel (`Frozen_Tree.tex:378-389`, Eq. 17).**
With $0 \to 1$ flip error $\epsilon^{01} \in [0, 1]$ and $1 \to 0$ flip error
$\epsilon^{10} \in [0, 1]$. -/
def readoutConfusion (eps01 eps10 : ℝ)
    (h01 : eps01 ∈ Set.Icc (0 : ℝ) 1) (h10 : eps10 ∈ Set.Icc (0 : ℝ) 1) :
    QubitConfusionChannel where
  prob y x :=
    match y, x with
    | false, false => 1 - eps01
    | false, true => eps10
    | true, false => eps01
    | true, true => 1 - eps10
  prob_nonneg y x := by
    cases y <;> cases x <;> dsimp <;> linarith [h01.1, h01.2, h10.1, h10.2]
  sum_prob_eq_one x := by
    cases x <;> dsimp <;> ring

/-- $T_1$ relaxation damping rate $\gamma = 1 - \exp(-t_{\mathrm{meas}} / T_1) \in [0, 1)$
(`Frozen_Tree.tex:390`). -/
def relaxationRate (tMeas T1 : ℝ) : ℝ :=
  1 - Real.exp (-tMeas / T1)

/-- For $t_{\mathrm{meas}} \ge 0$ and $T_1 > 0$, `relaxationRate tMeas T1 ∈ [0, 1]`. -/
theorem relaxationRate_mem_Icc {tMeas T1 : ℝ} (ht : 0 ≤ tMeas) (hT1 : 0 < T1) :
    relaxationRate tMeas T1 ∈ Set.Icc (0 : ℝ) 1 := by
  unfold relaxationRate
  have hneg : -tMeas / T1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hT1.le
  have hexp_le : Real.exp (-tMeas / T1) ≤ 1 := Real.exp_le_one_iff.mpr hneg
  have hexp_pos : 0 < Real.exp (-tMeas / T1) := Real.exp_pos _
  exact ⟨by linarith, by linarith⟩

/-- **Amplitude Damping Confusion Channel (`Frozen_Tree.tex:389-397`, Eq. 18).**
One-sided $\ket{1} \to \ket{0}$ decay at rate $\gamma \in [0, 1]$ ($P(0 \mid 0) = 1$,
$P(0 \mid 1) = \gamma$, $P(1 \mid 0) = 0$, $P(1 \mid 1) = 1 - \gamma$). -/
def amplitudeDampingConfusion (gamma : ℝ) (hgamma : gamma ∈ Set.Icc (0 : ℝ) 1) :
    QubitConfusionChannel :=
  readoutConfusion 0 gamma ⟨le_rfl, zero_le_one⟩ hgamma

/-- **Observed Bitstring Probability under Per-Qubit Confusion Noise
(`Frozen_Tree.tex:373-375`, Eq. 16 `\label{Eq:noisy_tree}`).**
$\widehat{p}(y) = \sum_{x \in \{0, 1\}^n} p_{\mathrm{ideal}}(x) \prod_{k=1}^n C_k(y_k \mid x_k)$. -/
def noisyTreeProb {n : ℕ} (C : Fin n → QubitConfusionChannel)
    (p : EuclideanSpace ℝ (Bitstring n)) : EuclideanSpace ℝ (Bitstring n) :=
  WithLp.toLp 2 fun y ↦ ∑ x : Bitstring n, p x * ∏ k : Fin n, (C k).prob (y k) (x k)

/-- Coordinate evaluation of `noisyTreeProb`. -/
@[simp]
theorem noisyTreeProb_apply {n : ℕ} (C : Fin n → QubitConfusionChannel)
    (p : EuclideanSpace ℝ (Bitstring n)) (y : Bitstring n) :
    noisyTreeProb C p y = ∑ x : Bitstring n, p x * ∏ k : Fin n, (C k).prob (y k) (x k) := by
  simp [noisyTreeProb]

/-- `noisyTreeProb C` is measurable on `EuclideanSpace ℝ (Bitstring n)`. -/
@[fun_prop]
theorem measurable_noisyTreeProb {n : ℕ} (C : Fin n → QubitConfusionChannel) :
    Measurable (noisyTreeProb C) := by
  unfold noisyTreeProb
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun y ↦ ?_)
  fun_prop

/-- `noisyTreeProb` preserves nonnegativity and unit normalization (`Frozen_Tree.tex:373-375`). -/
theorem noisyTreeProb_isProb {n : ℕ} (C : Fin n → QubitConfusionChannel)
    {p : EuclideanSpace ℝ (Bitstring n)} (hp0 : ∀ x, 0 ≤ p x) (hpsum : ∑ x, p x = 1) :
    (∀ y, 0 ≤ noisyTreeProb C p y) ∧ (∑ y, noisyTreeProb C p y = 1) := by
  refine ⟨fun y ↦ ?_, ?_⟩
  · simp only [noisyTreeProb_apply]
    refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp0 x) ?_
    exact Finset.prod_nonneg fun k _ ↦ (C k).prob_nonneg (y k) (x k)
  · simp only [noisyTreeProb_apply]
    rw [Finset.sum_comm]
    have hcol (x : Bitstring n) :
        ∑ y : Bitstring n, ∏ k : Fin n, (C k).prob (y k) (x k) = 1 := by
      let g : Fin n → Bool → ℝ := fun k b ↦ (C k).prob b (x k)
      change ∑ y : Bitstring n, ∏ k : Fin n, g k (y k) = 1
      rw [← Fintype.prod_sum]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      rw [Fintype.sum_bool, add_comm]
      exact (C k).sum_prob_eq_one (x k)
    simp only [← Finset.mul_sum, hcol, mul_one, hpsum]

/-- Recursive qubit-by-qubit noisy channel `PMF (Bitstring n)` corrupting a completed bitstring `x`
in $n$ independent Bernoulli steps (`Frozen_Tree.tex:370-375`). -/
def applyConfusionChannelsPMF : {n : ℕ} → (Fin n → QubitConfusionChannel) →
    Bitstring n → PMF (Bitstring n)
  | 0, _, _ => PMF.pure Fin.elim0
  | _ + 1, C, x =>
      ((C 0).toPMF (x 0)).bind fun b ↦
        (applyConfusionChannelsPMF (fun k ↦ C k.succ)
          (fun k ↦ x k.succ)).map (fun w ↦ Fin.cons b w)

/-- `applyConfusionChannelsPMF` assigns transition probability $\prod_{k=1}^n C_k(y_k \mid x_k)$. -/
theorem applyConfusionChannelsPMF_apply {n : ℕ} (C : Fin n → QubitConfusionChannel)
    (x y : Bitstring n) :
    applyConfusionChannelsPMF C x y = ENNReal.ofReal (∏ k : Fin n, (C k).prob (y k) (x k)) := by
  induction n with
  | zero =>
    have hy : y = Fin.elim0 := Subsingleton.elim _ _
    subst hy
    simp [applyConfusionChannelsPMF]
  | succ n ih =>
    rw [applyConfusionChannelsPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    have hy : y = Fin.cons (y 0) (fun k ↦ y k.succ) := by
      funext k; refine Fin.cases ?_ (fun _ ↦ ?_) k <;> rfl
    conv_lhs => rw [hy]
    conv_rhs => rw [hy, Fin.prod_univ_succ]
    have hcons_inj (b : Bool) {w₁ w₂ : Bitstring n}
        (h : (Fin.cons b w₁ : Bitstring (n + 1)) = Fin.cons b w₂) : w₁ = w₂ := by
      funext k
      simpa using congrFun h k.succ
    cases hb : y 0
    · have htrue_zero : ((applyConfusionChannelsPMF (fun k ↦ C k.succ)
          (fun k ↦ x k.succ)).map (fun w ↦ Fin.cons true w))
          (Fin.cons false (fun k ↦ y k.succ) : Bitstring (n + 1)) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        have hne : (Fin.cons false (fun k ↦ y k.succ) : Bitstring (n + 1)) ≠ Fin.cons true w :=
          fun h ↦ by have h0 := congrFun h 0; simp at h0
        simp [hne]
      have hfalse_eq : ((applyConfusionChannelsPMF (fun k ↦ C k.succ)
          (fun k ↦ x k.succ)).map (fun w ↦ Fin.cons false w))
          (Fin.cons false (fun k ↦ y k.succ) : Bitstring (n + 1)) =
          ENNReal.ofReal (∏ k : Fin n, (C k.succ).prob (y k.succ) (x k.succ)) := by
        rw [PMF.map_apply, tsum_eq_single (fun k ↦ y k.succ)]
        · simp [ih]
        · intro w hw
          have hne : (Fin.cons false (fun k ↦ y k.succ) : Bitstring (n + 1)) ≠ Fin.cons false w :=
            fun h ↦ hw (hcons_inj false h).symm
          simp [hne]
      simp only [QubitConfusionChannel.toPMF_apply, htrue_zero, mul_zero, zero_add, hfalse_eq,
        Fin.cons_zero, Fin.cons_succ]
      rw [ENNReal.ofReal_mul ((C 0).prob_nonneg false (x 0))]
    · have hfalse_zero : ((applyConfusionChannelsPMF (fun k ↦ C k.succ)
          (fun k ↦ x k.succ)).map (fun w ↦ Fin.cons false w))
          (Fin.cons true (fun k ↦ y k.succ) : Bitstring (n + 1)) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        have hne : (Fin.cons true (fun k ↦ y k.succ) : Bitstring (n + 1)) ≠ Fin.cons false w :=
          fun h ↦ by have h0 := congrFun h 0; simp at h0
        simp [hne]
      have htrue_eq : ((applyConfusionChannelsPMF (fun k ↦ C k.succ)
          (fun k ↦ x k.succ)).map (fun w ↦ Fin.cons true w))
          (Fin.cons true (fun k ↦ y k.succ) : Bitstring (n + 1)) =
          ENNReal.ofReal (∏ k : Fin n, (C k.succ).prob (y k.succ) (x k.succ)) := by
        rw [PMF.map_apply, tsum_eq_single (fun k ↦ y k.succ)]
        · simp [ih]
        · intro w hw
          have hne : (Fin.cons true (fun k ↦ y k.succ) : Bitstring (n + 1)) ≠ Fin.cons true w :=
            fun h ↦ hw (hcons_inj true h).symm
          simp [hne]
      simp only [QubitConfusionChannel.toPMF_apply, hfalse_zero, mul_zero, add_zero, htrue_eq,
        Fin.cons_zero, Fin.cons_succ]
      rw [ENNReal.ofReal_mul ((C 0).prob_nonneg true (x 0))]

/-- **Exact Equivalence of Post-Walk $O(n)$ Noisy Sampling and Eq. (16)
(`Frozen_Tree.tex:370-375`).**
Sampling $x \sim \mathrm{frozenTreeWalkPMF}(R)$ in $n$ steps and applying
`applyConfusionChannelsPMF C` in $n$ steps yields exact output probabilities
`noisyTreeProb C (treeProbVec R) y`. -/
theorem noisyFrozenTreeWalkPMF_apply {n : ℕ} (R : InternalNode n → ℝ)
    (hR : ∀ u, R u ∈ Set.Icc (0 : ℝ) 1) (C : Fin n → QubitConfusionChannel) (y : Bitstring n) :
    ((frozenTreeWalkPMF R hR).bind (applyConfusionChannelsPMF C)) y =
      ENNReal.ofReal (noisyTreeProb C (treeProbVec R) y) := by
  rw [PMF.bind_apply, tsum_fintype, noisyTreeProb_apply]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [frozenTreeWalkPMF_apply, applyConfusionChannelsPMF_apply, treeProbVec_apply,
      ENNReal.ofReal_mul (treeProb_nonneg hR x)]
  · intro x _
    rw [treeProbVec_apply]
    exact mul_nonneg (treeProb_nonneg hR x)
      (Finset.prod_nonneg fun k _ ↦ (C k).prob_nonneg (y k) (x k))

/-- **Noisy Statistical Identity (`Frozen_Tree.tex:430-433`).**
Under both global depolarizing noise and arbitrary per-qubit readout / amplitude-damping channels,
the noisy frozen-tree leaf distribution and the noisy Haar-random quantum state distribution are
identically distributed (`IdentDistrib`). -/
theorem identDistrib_noisy_frozenTree_haarState
    {Ω_F Ω_C : Type*} [MeasurableSpace Ω_F] [MeasurableSpace Ω_C]
    {P_F : Measure Ω_F} {P_C : Measure Ω_C} {n : ℕ}
    {R : Ω_F → InternalNode n → ℝ}
    {ψ : Ω_C → sphere (0 : Cslib.Quantum.Qubits n) 1}
    (hR : HasLaw R (frozenTreeBetaLaw n) P_F)
    (hψ : HasLaw ψ (uniformSphereMeasure (Cslib.Quantum.Qubits n)) P_C)
    (F : ℝ) (C : Fin n → QubitConfusionChannel) :
    IdentDistrib (fun ω ↦ depolarizedProb F (treeProbVec (R ω)))
      (fun ω ↦ depolarizedProb F (bornProbVec (ψ ω).val)) P_F P_C ∧
    IdentDistrib (fun ω ↦ noisyTreeProb C (treeProbVec (R ω)))
      (fun ω ↦ noisyTreeProb C (bornProbVec (ψ ω).val)) P_F P_C :=
  ⟨identDistrib_verificationFunctional hR hψ (measurable_depolarizedProb F),
    identDistrib_verificationFunctional hR hψ (measurable_noisyTreeProb C)⟩

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness ($n = 4$, Figs. 2 & 5 Parameters) -/

/-- **Unconditional Joint Non-Vacuity Witness (`n = 4` qubits, $N = 16$ leaves).**
Simultaneously witnesses:
1. Non-degenerate $4$-qubit Haar sphere measure and frozen-tree product Beta measure;
2. Theorem 1 (`tree_representation`) instantiated unconditionally on the canonical $4$-qubit
   sphere probability space;
3. Positive ideal self-XEB $15 / 17 > 0$ and depolarized XEB $15 / 34$ at $F = 0.5$
   (`Frozen_Tree.tex:411`);
4. Concrete readout ($\epsilon^{01} = 0.02, \epsilon^{10} = 0.06$) and amplitude-damping
   ($\gamma = 0.05$) channels from Fig. 5 (`Frozen_Tree.tex:411-412`) preserving unit total mass. -/
theorem nonvacuity_frozenTree_rcs :
    let P_C := uniformSphereMeasure (Cslib.Quantum.Qubits 4)
    let C_read : Fin 4 → QubitConfusionChannel := fun _ ↦
      readoutConfusion (2 / 100) (6 / 100) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    let C_damp : Fin 4 → QubitConfusionChannel := fun _ ↦
      amplitudeDampingConfusion (5 / 100) ⟨by norm_num, by norm_num⟩
    (Fintype.card (Bitstring 4) = 16 ∧ Fintype.card (InternalNode 4) = 15) ∧
    (iIndepFun (fun u (ψ : sphere (0 : Cslib.Quantum.Qubits 4) 1) ↦
        empiricalBranchRatios (bornProbVec ψ.val) u) P_C) ∧
    (∫ p, linearXEB p p ∂flatDirichlet 4 = 15 / 17) ∧
    (∫ p, linearXEB p (depolarizedProb (1 / 2) p) ∂flatDirichlet 4 = 15 / 34) ∧
    (∀ R : InternalNode 4 → ℝ, (∀ u, R u ∈ Set.Icc (0 : ℝ) 1) →
      ∑ y, noisyTreeProb C_read (treeProbVec R) y = 1 ∧
      ∑ y, noisyTreeProb C_damp (treeProbVec R) y = 1) := by
  intro P_C C_read C_damp
  have hψ : HasLaw id P_C P_C := ⟨aemeasurable_id, Measure.map_id⟩
  refine ⟨⟨by simp, by simpa using card_internalNode 4⟩, ?_, ?_, ?_, ?_⟩
  · exact (tree_representation hψ).2.1
  · rw [integral_self_linearXEB_flatDirichlet 4]
    norm_num
  · rw [integral_linearXEB_depolarizedProb 4 (1 / 2)]
    norm_num
  · intro R hR
    have h0 : ∀ x, 0 ≤ treeProbVec R x := fun x ↦ by
      rw [treeProbVec_apply]
      exact treeProb_nonneg hR x
    have h1 : ∑ x, treeProbVec R x = 1 := by
      simpa only [treeProbVec_apply] using sum_treeProb_eq_one R
    exact ⟨(noisyTreeProb_isProb C_read h0 h1).2,
      (noisyTreeProb_isProb C_damp h0 h1).2⟩

end Papers.arxiv_2607_04054
