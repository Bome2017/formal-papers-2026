module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander J. Gates, "Finite-Resolution
   Information from Collision Statistics", arXiv:2606.01218 (v1),
   https://arxiv.org/abs/2606.01218v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PeriodicExtension.Extrapolation
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Statistics.Asymptotic.UStatisticMoment
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Preliminaries and Low-Order Collision Approximation Definitions

Formalization under standard Lean axioms of Section 2 and the
interpolating polynomial definitions and Lagrange binomial expansions of Section 3
(`\label{sec:low-order-approximations}`, §§3.1 and 3.3) of Alexander J. Gates,
*Finite-Resolution Information from Collision Statistics*, `arXiv:2606.01218v1`.

## Main declarations

- **Collision probabilities and unbiased $U$-statistic estimation (§2.1)**:
  - `collisionProb`, `collisionProb_def`, `collisionProb_one`, `collisionProb_natCast`,
    `collisionProb_pos`, `collisionProb_le_one`, `one_le_collisionProb`,
    `collisionProb_map_equiv`: order-$\alpha$ collision probability
    $C_\alpha(P) = \sum_{x \in X} P(x)^\alpha$ and its basic order and invariance properties.
  - `coincidenceEvent`, `coincidenceEvent_def`, `mem_coincidenceEvent_iff`,
    `measureReal_coincidenceEvent_eq_collisionProb`: direct $k$-draw coincidence probability
    interpretation $C_k(P) = \Pr\{X_1 = \cdots = X_k\}$ under $P^{\otimes k}$.
  - `sampleCount`, `sampleCount_def`, `sum_sampleCount`, `empiricalCollisionProb`,
    `empiricalCollisionProb_def`, `empiricalCollisionProb_of_lt`, `coincidenceKernel`,
    `coincidenceKernel_def`, `coincidenceKernel_apply`, `isSymmetricKernel_coincidenceKernel`,
    `empiricalCollisionProb_eq_empiricalUStat`, `empiricalCollisionProb_eq_orderedUStatistic`,
    `uStatMean_coincidenceKernel`, `integral_empiricalCollisionProb_eq_collisionProb`:
    without-replacement empirical collision statistic
    $\widehat{C}_k(P) = \binom{N}{k}^{-1} \sum_x \binom{n_x}{k}$, equivalence with the
    increasing-tuple and ordered $U$-statistics of `coincidenceKernel`, and exact finite-sample
    unbiasedness $\mathbb{E}[\widehat{C}_k(P)] = C_k(P)$.
- **Rényi entropy, Shannon limit, and min-entropy limit (§2.2)**:
  - `shannonEntropy`, `shannonEntropy_def`, `shannonEntropy_eq_neg_sum`,
    `shannonEntropy_nonneg`, `shannonEntropy_map_equiv`.
  - `renyiEntropy`, `renyiEntropy_def`, `renyiEntropy_one`, `renyiEntropy_of_ne_one`,
    `renyiEntropy_two`, `renyiEntropy_map_equiv`, `renyiEntropy_nonneg`.
  - `hasDerivAt_collisionProb`, `hasDerivAt_log_collisionProb`,
    `hasDerivAt_log_collisionProb_one`, `tendsto_renyiEntropy_one`,
    `continuousAt_renyiEntropy_one`: derivative of $\alpha \mapsto \log C_\alpha(P)$ at
    $\alpha = 1$ and the Shannon limit $\lim_{\alpha \to 1} H_\alpha(P) = H(P)$.
  - `maxProb`, `maxProb_def`, `minEntropy`, `minEntropy_def`, `maxProb_pos`, `maxProb_le_one`,
    `le_maxProb`, `exists_eq_maxProb`, `tendsto_renyiEntropy_atTop`: maximum state probability
    $\|P\|_\infty = \max_x P(x)$, min-entropy $H_\infty(P) = -\log \|P\|_\infty$, and the limit
    $\lim_{\alpha \to \infty} H_\alpha(P) = H_\infty(P)$.
- **Joint distributions, mutual information, and Rényi entropy contrast (§2.3)**:
  - `mutualInfo`, `mutualInfo_def`, `mutualInfo_eq_sum_log_div`, `mutualInfo_swap`,
    `mutualInfo_map_prodCongr`.
  - `renyiContrast`, `renyiContrast_def`, `renyiContrast_one`, `renyiContrast_of_ne_one`,
    `renyiContrast_swap`, `renyiContrast_map_prodCongr`, `tendsto_renyiContrast_one`,
    `continuousAt_renyiContrast_one`.
- **Low-order collision approximations to entropy and mutual information (§3.1 & §3.3)**:
  - `pathInterpPoly`, `pathInterpPoly_def`, `degree_pathInterpPoly_lt`,
    `eval_pathInterpPoly_node`, `eq_pathInterpPoly_of_eval_eq`, `eval_pathInterpPoly_one`,
    `pathInterpPoly_add`, `pathInterpPoly_sub`.
  - `entropyInterpPoly`, `entropyInterpPoly_def`, `eq_entropyInterpPoly_of_eval_eq`,
    `collisionEntropyApprox`, `collisionEntropyApprox_def`,
    `collisionEntropyApprox_eq_sum_renyiEntropy`,
    `collisionEntropyApprox_eq_neg_sum_log_collisionProb`.
  - `collisionMutualInfoApprox`, `collisionMutualInfoApprox_def`,
    `collisionMutualInfoApprox_eq_eval_pathInterpPoly`,
    `collisionMutualInfoApprox_eq_sum_renyiContrast`,
    `collisionMutualInfoApprox_eq_neg_sum_log_collisionProb`.

## Source correspondence

- `Gates_collisionapprox_05_08_26.tex`:
  - Section 2:
    - §2.1 (lines 544–591): `collisionProb`, `coincidenceEvent`,
      `measureReal_coincidenceEvent_eq_collisionProb`, `sampleCount`, `empiricalCollisionProb`,
      `coincidenceKernel`, `empiricalCollisionProb_eq_empiricalUStat`,
      `integral_empiricalCollisionProb_eq_collisionProb`.
    - §2.2 (lines 593–645): `shannonEntropy`, `renyiEntropy`, `renyiEntropy_two`,
      `hasDerivAt_log_collisionProb_one`, `tendsto_renyiEntropy_one`, `maxProb`, `minEntropy`,
      `tendsto_renyiEntropy_atTop`.
    - §2.3 (lines 648–709): `mutualInfo`, `mutualInfo_eq_sum_log_div`, `renyiContrast`,
      `renyiContrast_of_ne_one`, `renyiContrast_swap`, `renyiContrast_map_prodCongr`,
      `tendsto_renyiContrast_one`.
  - Section 3:
    - §3.1 (lines 721–763): `pathInterpPoly`, `entropyInterpPoly`, `collisionEntropyApprox`,
      `collisionEntropyApprox_eq_sum_renyiEntropy`,
      `collisionEntropyApprox_eq_neg_sum_log_collisionProb`.
    - §3.3 (lines 864–920, 957–983): `collisionMutualInfoApprox`,
      `collisionMutualInfoApprox_eq_eval_pathInterpPoly`,
      `collisionMutualInfoApprox_eq_sum_renyiContrast`,
      `collisionMutualInfoApprox_eq_neg_sum_log_collisionProb`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2606_01218

variable {X X' Y Y' : Type*}

/-! ### 1. Collision Probabilities and Empirical $U$-Statistics (§2.1) -/

section CollisionProbabilities

private lemma pmf_map_equiv_apply (P : PMF X) (e : X ≃ X') (x' : X') :
    P.map e x' = P (e.symm x') := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm x')]
  · simp
  · intro x hx
    have hne : x' ≠ e x := fun h ↦ hx (by simpa using congrArg e.symm h.symm)
    simp [hne]

private lemma pmf_toReal_nonneg (P : PMF X) (x : X) : 0 ≤ (P x).toReal :=
  ENNReal.toReal_nonneg

private lemma pmf_toReal_le_one (P : PMF X) (x : X) : (P x).toReal ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one x)

/-- The order-$\alpha$ collision probability (or power sum)
$C_\alpha(P) = \sum_{x \in X} P(x)^\alpha$ of a discrete probability distribution $P$ on a finite
alphabet $X$. -/
noncomputable def collisionProb [Fintype X] (α : ℝ) (P : PMF X) : ℝ :=
  ∑ x : X, (P x).toReal ^ α

/-- Definitional unfolding of `collisionProb`. -/
lemma collisionProb_def [Fintype X] (α : ℝ) (P : PMF X) :
    collisionProb α P = ∑ x : X, (P x).toReal ^ α := rfl

/-- The order-$\alpha$ collision probability is always nonnegative. -/
theorem collisionProb_nonneg [Fintype X] (α : ℝ) (P : PMF X) : 0 ≤ collisionProb α P :=
  Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (pmf_toReal_nonneg P x) α

/-- At order $\alpha = 1$, the collision probability equals $1$. -/
@[simp, grind =]
theorem collisionProb_one [Fintype X] (P : PMF X) : collisionProb 1 P = 1 := by
  simp [collisionProb_def, PMF.sum_toReal_eq_one]

/-- For a natural number $k$, $C_k(P) = \sum_{x \in X} P(x)^k$. -/
theorem collisionProb_natCast [Fintype X] (k : ℕ) (P : PMF X) :
    collisionProb (k : ℝ) P = ∑ x : X, (P x).toReal ^ k := by
  simp [collisionProb_def]

/-- For $\alpha > 0$, the order-$\alpha$ collision probability $C_\alpha(P)$ is strictly
positive. -/
theorem collisionProb_pos [Fintype X] {α : ℝ} (hα : 0 < α) (P : PMF X) :
    0 < collisionProb α P := by
  obtain ⟨a, ha⟩ := P.support_nonempty
  have ha_pos : 0 < (P a).toReal :=
    ENNReal.toReal_pos ((P.mem_support_iff a).mp ha) (P.apply_ne_top a)
  have hpow_pos : 0 < (P a).toReal ^ α := by
    rw [← Real.zero_rpow hα.ne']; exact Real.rpow_lt_rpow le_rfl ha_pos hα
  exact hpow_pos.trans_le <|
    Finset.single_le_sum (fun x _ ↦ Real.rpow_nonneg (pmf_toReal_nonneg P x) α)
      (Finset.mem_univ a)

/-- For $\alpha \ge 1$, the order-$\alpha$ collision probability satisfies $C_\alpha(P) \le 1$. -/
theorem collisionProb_le_one [Fintype X] {α : ℝ} (hα : 1 ≤ α) (P : PMF X) :
    collisionProb α P ≤ 1 := by
  rw [collisionProb_def, ← PMF.sum_toReal_eq_one P]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  simpa using Real.rpow_le_rpow_of_exponent_ge' (pmf_toReal_nonneg P x) (pmf_toReal_le_one P x)
    zero_le_one hα

/-- For $0 < \alpha \le 1$, the order-$\alpha$ collision probability satisfies
$1 \le C_\alpha(P)$. -/
theorem one_le_collisionProb [Fintype X] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (P : PMF X) :
    1 ≤ collisionProb α P := by
  rw [collisionProb_def, ← PMF.sum_toReal_eq_one P]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hle := Real.rpow_le_rpow_of_exponent_ge' (pmf_toReal_nonneg P x) (pmf_toReal_le_one P x)
    hα0.le hα1
  rwa [Real.rpow_one] at hle

/-- The order-$\alpha$ collision probability is invariant under relabeling of the alphabet $X$. -/
theorem collisionProb_map_equiv [Fintype X] [Fintype X'] (α : ℝ) (P : PMF X) (e : X ≃ X') :
    collisionProb α (P.map e) = collisionProb α P := by
  rw [collisionProb_def, collisionProb_def]; simp_rw [pmf_map_equiv_apply]
  exact e.symm.sum_comp fun x ↦ (P x).toReal ^ α

/-- The $k$-fold coincidence event $\{X_1 = X_2 = \cdots = X_k\} \subseteq X^k$. -/
def coincidenceEvent (k : ℕ) (X : Type*) : Set (Fin k → X) := {ω | ∀ i j : Fin k, ω i = ω j}

/-- Definitional unfolding of `coincidenceEvent`. -/
lemma coincidenceEvent_def (k : ℕ) (X : Type*) :
    coincidenceEvent k X = {ω | ∀ i j : Fin k, ω i = ω j} := rfl

/-- Membership in `coincidenceEvent k X` holds iff all coordinates of $\omega$ coincide. -/
@[simp, grind =]
lemma mem_coincidenceEvent_iff {k : ℕ} {ω : Fin k → X} :
    ω ∈ coincidenceEvent k X ↔ ∀ i j : Fin k, ω i = ω j := Iff.rfl

/-- Direct sampling interpretation of $C_k(P)$ for $k \ge 1$: under $k$ independent draws from $P$,
the probability that all $k$ samples coincide equals $C_k(P)$. -/
theorem measureReal_coincidenceEvent_eq_collisionProb [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {k : ℕ} (hk : 1 ≤ k) (P : PMF X) :
    (Measure.pi fun _ : Fin k ↦ P.toMeasure).real (coincidenceEvent k X) =
      collisionProb (k : ℝ) P := by
  classical
  let i₀ : Fin k := ⟨0, hk⟩
  let S : X → Set (Fin k → X) := fun x ↦ Set.univ.pi fun _ : Fin k ↦ ({x} : Set X)
  have hEq : coincidenceEvent k X = ⋃ x ∈ (Finset.univ : Finset X), S x := by
    ext ω
    simp only [mem_coincidenceEvent_iff, Set.mem_iUnion, Finset.mem_univ, exists_true_left, S,
      Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff, forall_true_left]
    exact ⟨fun h ↦ ⟨ω i₀, fun i ↦ h i i₀⟩, fun ⟨x, hx⟩ i j ↦ (hx i).trans (hx j).symm⟩
  have hDisj : ((Finset.univ : Finset X) : Set X).PairwiseDisjoint S := by
    intro x _ y _ hxy
    rw [Function.onFun, Set.disjoint_left]
    intro ω hωx hωy
    have hx : ω i₀ = x := hωx i₀ (Set.mem_univ i₀)
    have hy : ω i₀ = y := hωy i₀ (Set.mem_univ i₀)
    exact hxy (hx.symm.trans hy)
  have hMeas : ∀ x ∈ (Finset.univ : Finset X), MeasurableSet (S x) := fun x _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton x
  rw [hEq, measureReal_biUnion_finset hDisj hMeas, collisionProb_natCast]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, Measure.pi_pi]
  simp [P.toMeasure_apply_singleton x (measurableSet_singleton x), ENNReal.toReal_pow]

/-- Empirical state count $n_x(\omega) = |\{r \in \mathrm{Fin}\,N : \omega_r = x\}|$ of observations
equal to $x$ in a sample $\omega : \mathrm{Fin}\,N \to X$. -/
def sampleCount [DecidableEq X] {N : ℕ} (ω : Fin N → X) (x : X) : ℕ :=
  (Finset.univ.filter fun r : Fin N ↦ ω r = x).card

/-- Definitional unfolding of `sampleCount`. -/
lemma sampleCount_def [DecidableEq X] {N : ℕ} (ω : Fin N → X) (x : X) :
    sampleCount ω x = (Finset.univ.filter fun r : Fin N ↦ ω r = x).card := rfl

/-- The empirical state counts sum to the total sample size $N$:
$\sum_{x \in X} n_x(\omega) = N$. -/
theorem sum_sampleCount [Fintype X] [DecidableEq X] {N : ℕ} (ω : Fin N → X) :
    ∑ x : X, sampleCount ω x = N := by
  simp only [sampleCount_def]
  rw [← Finset.card_biUnion (fun x _ y _ hxy ↦
    Finset.disjoint_filter.mpr fun r _ (hrx : ω r = x) (hry : ω r = y) ↦
      hxy (hrx.symm.trans hry))]
  rw [show (Finset.univ.biUnion fun x : X ↦ Finset.univ.filter fun r : Fin N ↦ ω r = x) =
      Finset.univ by ext r; simp, Finset.card_univ, Fintype.card_fin]

/-- Without-replacement empirical order-$k$ collision statistic
$\widehat{C}_k(\omega) = \binom{N}{k}^{-1} \sum_{x \in X} \binom{n_x(\omega)}{k}$. -/
noncomputable def empiricalCollisionProb [Fintype X] [DecidableEq X] (k : ℕ) {N : ℕ}
    (ω : Fin N → X) : ℝ :=
  (∑ x : X, ((sampleCount ω x).choose k : ℝ)) / (N.choose k : ℝ)

/-- Definitional unfolding of `empiricalCollisionProb`. -/
lemma empiricalCollisionProb_def [Fintype X] [DecidableEq X] (k : ℕ) {N : ℕ} (ω : Fin N → X) :
    empiricalCollisionProb k ω =
      (∑ x : X, ((sampleCount ω x).choose k : ℝ)) / (N.choose k : ℝ) := rfl

/-- When the sample size $N$ is strictly less than the order $k$, `empiricalCollisionProb k ω`
vanishes. -/
@[simp, grind =]
theorem empiricalCollisionProb_of_lt [Fintype X] [DecidableEq X] {k N : ℕ} (hNk : N < k)
    (ω : Fin N → X) :
    empiricalCollisionProb k ω = 0 := by
  rw [empiricalCollisionProb_def, Nat.choose_eq_zero_of_lt hNk, Nat.cast_zero, div_zero]

/-- The order-$k$ coincidence indicator kernel
$\mathbf{1}\{y_1 = \cdots = y_k\} : (\mathrm{Fin}\,k \to X) \to \mathbb{R}$. -/
def coincidenceKernel [DecidableEq X] (k : ℕ) (y : Fin k → X) : ℝ :=
  if ∀ i j : Fin k, y i = y j then 1 else 0

/-- Definitional unfolding of `coincidenceKernel`. -/
lemma coincidenceKernel_def [DecidableEq X] (k : ℕ) (y : Fin k → X) :
    coincidenceKernel k y = if ∀ i j : Fin k, y i = y j then 1 else 0 := rfl

/-- Pointwise evaluation of `coincidenceKernel`. -/
@[simp, grind =]
lemma coincidenceKernel_apply [DecidableEq X] (k : ℕ) (y : Fin k → X) :
    coincidenceKernel k y = if ∀ i j : Fin k, y i = y j then 1 else 0 := rfl

/-- The coincidence indicator kernel `coincidenceKernel k` is symmetric under all coordinate
permutations. -/
theorem isSymmetricKernel_coincidenceKernel [DecidableEq X] (k : ℕ) :
    ProbabilityTheory.IsSymmetricKernel (coincidenceKernel (X := X) k) := by
  intro π y
  simp only [coincidenceKernel_def, Function.comp_apply]
  refine if_ctx_congr ⟨fun h i j ↦ ?_, fun h i j ↦ h (π i) (π j)⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
  simpa using h (π.symm i) (π.symm j)

private lemma card_filter_orderEmb_const_eq_choose [DecidableEq X] {k N : ℕ}
    (ω : Fin N → X) (x : X) :
    (Finset.univ.filter fun e : Fin k ↪o Fin N ↦ ∀ i : Fin k, ω (e i) = x).card =
      (sampleCount ω x).choose k := by
  let F : Finset (Fin N) := Finset.univ.filter fun r : Fin N ↦ ω r = x
  rw [sampleCount_def, ← Finset.card_powersetCard]
  refine Finset.card_nbij (fun e ↦ Finset.univ.image e) (fun e he ↦ ?_)
    (fun e₁ _ e₂ _ hEq ↦ ?_) (fun s hs ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨fun r hr ↦ ?_, by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2 i⟩
  · dsimp only at hEq
    have hcard : (Finset.univ.image e₁).card = k := by
      rw [Finset.card_image_of_injective _ e₁.injective, Finset.card_univ, Fintype.card_fin]
    have h1 := Finset.orderEmbOfFin_unique' hcard
      (fun i ↦ Finset.mem_image_of_mem e₁ (Finset.mem_univ i))
    have h2 := Finset.orderEmbOfFin_unique' hcard
      (fun i ↦ by rw [hEq]; exact Finset.mem_image_of_mem e₂ (Finset.mem_univ i))
    exact h1.trans h2.symm
  · rw [Finset.mem_coe, Finset.mem_powersetCard] at hs
    refine ⟨s.orderEmbOfFin hs.2, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun i ↦ (Finset.mem_filter.mp (hs.1 (s.orderEmbOfFin_mem hs.2 i))).2⟩),
      ?_⟩
    dsimp only
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Finset.range_orderEmbOfFin]

/-- Exact equivalence between the binomial state-count form
$\binom{N}{k}^{-1} \sum_x \binom{n_x(\omega)}{k}$ and the increasing-tuple $U$-statistic form
$\binom{N}{k}^{-1} \sum_{1 \le r_1 < \cdots < r_k \le N} \mathbf{1}\{\omega_{r_1} = \cdots =
\omega_{r_k}\}$ for $k \ge 1$. -/
theorem empiricalCollisionProb_eq_empiricalUStat [Fintype X] [DecidableEq X] {k N : ℕ}
    (hk : 1 ≤ k) (ω : Fin N → X) :
    empiricalCollisionProb k ω =
      ProbabilityTheory.empiricalUStat k (coincidenceKernel k) ω := by
  classical
  let i₀ : Fin k := ⟨0, hk⟩
  have hsum : ∑ x : X, (sampleCount ω x).choose k =
      (Finset.univ.filter fun e : Fin k ↪o Fin N ↦ ∀ i j : Fin k, ω (e i) = ω (e j)).card := by
    simp_rw [← card_filter_orderEmb_const_eq_choose ω]
    rw [← Finset.card_biUnion (fun x _ y _ hxy ↦ Finset.disjoint_filter.mpr fun e _ hx hy ↦
      hxy ((hx i₀).symm.trans (hy i₀)))]
    congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun ⟨x, hx⟩ i j ↦ (hx i).trans (hx j).symm, fun h ↦ ⟨ω (e i₀), fun i ↦ h i i₀⟩⟩
  rw [empiricalCollisionProb_def, ProbabilityTheory.empiricalUStat_def, div_eq_inv_mul]
  congr 1
  simp only [coincidenceKernel_def, Function.comp_apply, Finset.sum_boole]
  exact_mod_cast hsum

/-- Equivalence between `empiricalCollisionProb` and Hoeffding's `orderedUStatistic` of
`coincidenceKernel` for $k \ge 1$. -/
theorem empiricalCollisionProb_eq_orderedUStatistic [Fintype X] [DecidableEq X] {k N : ℕ}
    (hk : 1 ≤ k) (ω : Fin N → X) :
    empiricalCollisionProb k ω =
      ProbabilityTheory.orderedUStatistic (coincidenceKernel k) ω := by
  rw [empiricalCollisionProb_eq_empiricalUStat hk,
    ProbabilityTheory.empiricalUStat_eq_orderedUStatistic (isSymmetricKernel_coincidenceKernel k)]

/-- The population expectation of `coincidenceKernel k` under $P^{\otimes k}$ ($k \ge 1$) equals
the collision probability $C_k(P)$. -/
theorem integral_coincidenceKernel_eq_collisionProb [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {k : ℕ} (hk : 1 ≤ k) (P : PMF X) :
    ∫ y, coincidenceKernel k y ∂(Measure.pi fun _ : Fin k ↦ P.toMeasure) =
      collisionProb (k : ℝ) P := by
  have heq : coincidenceKernel (X := X) k =
      (coincidenceEvent k X).indicator (1 : (Fin k → X) → ℝ) := by
    classical
    ext y
    rw [coincidenceKernel_def, Set.indicator_apply, mem_coincidenceEvent_iff]
    split_ifs <;> rfl
  rw [heq, integral_indicator_one ((Set.toFinite _).measurableSet),
    measureReal_coincidenceEvent_eq_collisionProb hk P]

/-- For every $r \in \mathbb{N}$, the $U$-statistic mean `uStatMean` of
`coincidenceKernel (r + 1)` under `P.toMeasure` equals $C_{r+1}(P)$. -/
theorem uStatMean_coincidenceKernel [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (r : ℕ) (P : PMF X) :
    ProbabilityTheory.uStatMean P.toMeasure (coincidenceKernel (r + 1)) =
      collisionProb ((r + 1 : ℕ) : ℝ) P :=
  integral_coincidenceKernel_eq_collisionProb (Nat.succ_pos r) P

/-- Unbiasedness of the empirical without-replacement collision statistic: for $1 \le k \le N$,
$\mathbb{E}_{P^{\otimes N}}[\widehat{C}_k] = C_k(P)$. -/
theorem integral_empiricalCollisionProb_eq_collisionProb [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (P : PMF X) :
    ∫ ω, empiricalCollisionProb k ω ∂(Measure.pi fun _ : Fin N ↦ P.toMeasure) =
      collisionProb (k : ℝ) P := by
  simp_rw [empiricalCollisionProb_eq_empiricalUStat hk]
  refine ProbabilityTheory.integral_empiricalUStat_eq (X := fun i (ω : Fin N → X) ↦ ω i) hkN
    (fun _ ↦ Integrable.of_finite) (fun e ↦ ?_)
  have hmp := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin N ↦ P.toMeasure) e.toEmbedding
  have hg : AEStronglyMeasurable (coincidenceKernel (X := X) k)
      (Measure.pi fun _ : Fin k ↦ P.toMeasure) :=
    (Integrable.of_finite).aestronglyMeasurable
  exact ((integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)).symm.trans
    (hmp.map_eq ▸ rfl)).trans (integral_coincidenceKernel_eq_collisionProb hk P)

end CollisionProbabilities

/-! ### 2. Rényi Entropy, the Shannon Limit, and Min-Entropy (§2.2) -/

section RenyiAndShannonLimit

/-- Discrete Shannon entropy $H(P) = -\sum_{x \in X} P(x) \log P(x)$ in nats of a probability mass
function $P$ on a finite alphabet $X$. -/
noncomputable def shannonEntropy [Fintype X] (P : PMF X) : ℝ :=
  InformationTheory.pmfShannonEntropyReal P

/-- Definitional unfolding of `shannonEntropy`. -/
lemma shannonEntropy_def [Fintype X] (P : PMF X) :
    shannonEntropy P = InformationTheory.pmfShannonEntropyReal P := rfl

/-- Explicit negative sum formula $H(P) = -\sum_{x \in X} P(x) \log P(x)$ for Shannon entropy. -/
theorem shannonEntropy_eq_neg_sum [Fintype X] (P : PMF X) :
    shannonEntropy P = -∑ x : X, (P x).toReal * Real.log (P x).toReal := by
  simp only [shannonEntropy_def, InformationTheory.pmfShannonEntropyReal_def, Real.negMulLog,
    neg_mul, Finset.sum_neg_distrib]

/-- Discrete Shannon entropy is nonnegative. -/
theorem shannonEntropy_nonneg [Fintype X] (P : PMF X) :
    0 ≤ shannonEntropy P :=
  InformationTheory.pmfShannonEntropyReal_nonneg P

/-- Discrete Shannon entropy is invariant under relabeling of the alphabet $X$. -/
theorem shannonEntropy_map_equiv [Fintype X] [Fintype X'] (P : PMF X) (e : X ≃ X') :
    shannonEntropy (P.map e) = shannonEntropy P := by
  rw [shannonEntropy_eq_neg_sum, shannonEntropy_eq_neg_sum]
  congr 1
  simp_rw [pmf_map_equiv_apply]
  exact e.symm.sum_comp fun x ↦ (P x).toReal * Real.log (P x).toReal

/-- Discrete Rényi entropy $H_\alpha(P)$ of order $\alpha \in \mathbb{R}$, equal to $(1 -
\alpha)^{-1} \log C_\alpha(P)$ for $\alpha \neq 1$ and extended by continuity to the Shannon
entropy $H(P)$ at $\alpha = 1$. -/
noncomputable def renyiEntropy [Fintype X] (α : ℝ) (P : PMF X) : ℝ :=
  if α = 1 then shannonEntropy P else (1 - α)⁻¹ * Real.log (collisionProb α P)

/-- Definitional unfolding of `renyiEntropy`. -/
lemma renyiEntropy_def [Fintype X] (α : ℝ) (P : PMF X) :
    renyiEntropy α P =
      if α = 1 then shannonEntropy P else (1 - α)⁻¹ * Real.log (collisionProb α P) := rfl

/-- At order $\alpha = 1$, `renyiEntropy 1 P` equals the Shannon entropy `shannonEntropy P`. -/
@[simp, grind =]
theorem renyiEntropy_one [Fintype X] (P : PMF X) :
    renyiEntropy 1 P = shannonEntropy P := by
  simp [renyiEntropy_def]

/-- For $\alpha \neq 1$, $H_\alpha(P) = (1 - \alpha)^{-1} \log C_\alpha(P)$. -/
theorem renyiEntropy_of_ne_one [Fintype X] {α : ℝ} (hα : α ≠ 1) (P : PMF X) :
    renyiEntropy α P = (1 - α)⁻¹ * Real.log (collisionProb α P) := by
  simp [renyiEntropy_def, hα]

/-- Collision entropy specialization at order $\alpha = 2$:
$H_2(P) = -\log C_2(P) = -\log \sum_{x \in X} P(x)^2$. -/
theorem renyiEntropy_two [Fintype X] (P : PMF X) :
    renyiEntropy 2 P = -Real.log (collisionProb 2 P) := by
  rw [renyiEntropy_of_ne_one (by norm_num : (2 : ℝ) ≠ 1)]
  ring

/-- For $\alpha > 0$, the Rényi entropy $H_\alpha(P)$ is nonnegative. -/
theorem renyiEntropy_nonneg [Fintype X] {α : ℝ} (hα : 0 < α) (P : PMF X) :
    0 ≤ renyiEntropy α P := by
  by_cases h1 : α = 1
  · subst h1
    simpa using shannonEntropy_nonneg P
  · rw [renyiEntropy_of_ne_one h1]
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))
        (Real.log_nonneg (one_le_collisionProb hα hlt.le P))
    · exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hgt.le))
        (Real.log_nonpos (collisionProb_pos hα P).le (collisionProb_le_one hgt.le P))

/-- Rényi entropy of any order $\alpha$ is invariant under relabeling of the alphabet $X$. -/
theorem renyiEntropy_map_equiv [Fintype X] [Fintype X'] (α : ℝ) (P : PMF X) (e : X ≃ X') :
    renyiEntropy α (P.map e) = renyiEntropy α P := by
  by_cases hα : α = 1
  · subst hα
    simp [shannonEntropy_map_equiv]
  · simp [renyiEntropy_of_ne_one hα, collisionProb_map_equiv]

/-- For $\alpha > 0$, the collision probability path $\beta \mapsto C_\beta(P)$ is differentiable
at $\alpha$ with derivative $\sum_{x \in X} P(x)^\alpha \log P(x)$. -/
theorem hasDerivAt_collisionProb [Fintype X] {α : ℝ} (hα : 0 < α) (P : PMF X) :
    HasDerivAt (fun β ↦ collisionProb β P)
      (∑ x : X, (P x).toReal ^ α * Real.log (P x).toReal) α := by
  simpa only [collisionProb_def] using HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦ by
    by_cases hpx : (P x).toReal = 0
    · simp only [hpx, Real.log_zero, mul_zero]
      refine (hasDerivAt_const α (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hα] with β hβ
      exact Real.zero_rpow hβ.ne'
    · have hpos : 0 < (P x).toReal := lt_of_le_of_ne (pmf_toReal_nonneg P x) (Ne.symm hpx)
      rw [mul_comm]
      simpa using (hasDerivAt_id α).const_rpow hpos

/-- For $\alpha > 0$, the logarithmic collision probability path $\beta \mapsto \log C_\beta(P)$ is
differentiable at $\alpha$ with derivative
$(\sum_{x \in X} P(x)^\alpha \log P(x)) / C_\alpha(P)$. -/
theorem hasDerivAt_log_collisionProb [Fintype X] {α : ℝ} (hα : 0 < α) (P : PMF X) :
    HasDerivAt (fun β ↦ Real.log (collisionProb β P))
      ((∑ x : X, (P x).toReal ^ α * Real.log (P x).toReal) / collisionProb α P) α :=
  (hasDerivAt_collisionProb hα P).log (collisionProb_pos hα P).ne'

/-- At the Shannon point $\alpha = 1$,
$\left.\frac{\mathrm{d}}{\mathrm{d}\alpha} \log C_\alpha(P)\right|_{\alpha = 1} = -H(P)$. -/
theorem hasDerivAt_log_collisionProb_one [Fintype X] (P : PMF X) :
    HasDerivAt (fun α ↦ Real.log (collisionProb α P)) (-shannonEntropy P) 1 := by
  have h := hasDerivAt_log_collisionProb zero_lt_one P
  simp only [Real.rpow_one, collisionProb_one, div_one, shannonEntropy_eq_neg_sum, neg_neg] at h ⊢
  exact h

/-- Recovery of Shannon entropy from Rényi entropy in the limit $\alpha \to 1$:
$\lim_{\alpha \to 1} H_\alpha(P) = H(P)$. -/
theorem tendsto_renyiEntropy_one [Fintype X] (P : PMF X) :
    Filter.Tendsto (fun α : ℝ ↦ renyiEntropy α P) (nhds 1) (nhds (shannonEntropy P)) := by
  rw [← renyiEntropy_one P, ← ContinuousAt, continuousAt_iff_punctured_nhds, renyiEntropy_one]
  have hneg := (hasDerivAt_log_collisionProb_one P).tendsto_slope.neg
  rw [neg_neg] at hneg
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  rw [Set.mem_compl_singleton_iff] at hα
  simp only [slope_def_field, collisionProb_one, Real.log_one, sub_zero,
    renyiEntropy_of_ne_one hα]
  rw [show 1 - α = -(α - 1) by ring, inv_neg, div_eq_inv_mul, neg_mul]

/-- The Rényi entropy path $\alpha \mapsto H_\alpha(P)$ is continuous at $\alpha = 1$. -/
theorem continuousAt_renyiEntropy_one [Fintype X] (P : PMF X) :
    ContinuousAt (fun α : ℝ ↦ renyiEntropy α P) 1 := by
  rw [ContinuousAt, renyiEntropy_one]
  exact tendsto_renyiEntropy_one P

/-- Maximum state probability $\|P\|_\infty = \max_{x \in X} P(x)$ of a discrete distribution $P$
on a finite alphabet $X$. -/
noncomputable def maxProb [Fintype X] (P : PMF X) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr P.support_nonempty.nonempty)
    (fun x : X ↦ (P x).toReal)

/-- Definitional unfolding of `maxProb`. -/
lemma maxProb_def [Fintype X] (P : PMF X) :
    maxProb P =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr P.support_nonempty.nonempty)
        (fun x : X ↦ (P x).toReal) := rfl

/-- Min-entropy $H_\infty(P) = -\log \|P\|_\infty = -\log \max_{x \in X} P(x)$ in nats. -/
noncomputable def minEntropy [Fintype X] (P : PMF X) : ℝ :=
  -Real.log (maxProb P)

/-- Definitional unfolding of `minEntropy`. -/
lemma minEntropy_def [Fintype X] (P : PMF X) :
    minEntropy P = -Real.log (maxProb P) := rfl

/-- Every state probability $P(x)$ is bounded above by `maxProb P`. -/
theorem le_maxProb [Fintype X] (P : PMF X) (x : X) :
    (P x).toReal ≤ maxProb P :=
  Finset.le_sup' (fun y : X ↦ (P y).toReal) (Finset.mem_univ x)

/-- There exists a state $x \in X$ attaining the maximum probability `maxProb P`. -/
theorem exists_eq_maxProb [Fintype X] (P : PMF X) :
    ∃ x : X, (P x).toReal = maxProb P := by
  obtain ⟨x, _, hx⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr P.support_nonempty.nonempty)
      (fun y : X ↦ (P y).toReal)
  exact ⟨x, hx.symm⟩

/-- The maximum state probability `maxProb P` is strictly positive. -/
theorem maxProb_pos [Fintype X] (P : PMF X) :
    0 < maxProb P := by
  obtain ⟨x, hx⟩ := P.support_nonempty
  exact (ENNReal.toReal_pos ((P.mem_support_iff x).mp hx) (P.apply_ne_top x)).trans_le
    (le_maxProb P x)

/-- The maximum state probability `maxProb P` is at most $1$. -/
theorem maxProb_le_one [Fintype X] (P : PMF X) :
    maxProb P ≤ 1 :=
  Finset.sup'_le _ _ fun x _ ↦ pmf_toReal_le_one P x

/-- The min-entropy $H_\infty(P)$ is nonnegative. -/
theorem minEntropy_nonneg [Fintype X] (P : PMF X) :
    0 ≤ minEntropy P := by
  rw [minEntropy_def, neg_nonneg]
  exact Real.log_nonpos (maxProb_pos P).le (maxProb_le_one P)

/-- As $\alpha \to \infty$, the Rényi entropy $H_\alpha(P)$ converges to the min-entropy
$H_\infty(P) = -\log \max_{x \in X} P(x)$. -/
theorem tendsto_renyiEntropy_atTop [Fintype X] (P : PMF X) :
    Filter.Tendsto (fun α : ℝ ↦ renyiEntropy α P) Filter.atTop (nhds (minEntropy P)) := by
  obtain ⟨x₀, hx₀⟩ := exists_eq_maxProb P
  have hm_pos : 0 < maxProb P := maxProb_pos P
  have hcard_pos : (0 : ℝ) < Fintype.card X :=
    Nat.cast_pos.mpr (@Fintype.card_pos X _ P.support_nonempty.nonempty)
  have hratio : Filter.Tendsto (fun α : ℝ ↦ (1 - α)⁻¹ * α) Filter.atTop (nhds (-1)) := by
    have h1 : Filter.Tendsto (fun α : ℝ ↦ -1 - (α - 1)⁻¹) Filter.atTop (nhds (-1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
    have hne' : 1 - α ≠ 0 := sub_ne_zero.mpr hα.ne
    field_simp [hne, hne']; ring
  have hupper : Filter.Tendsto (fun α : ℝ ↦ ((1 - α)⁻¹ * α) * Real.log (maxProb P))
      Filter.atTop (nhds (minEntropy P)) := by
    rw [minEntropy_def, show -Real.log (maxProb P) = (-1 : ℝ) * Real.log (maxProb P) by ring]
    exact hratio.mul tendsto_const_nhds
  have hshift : Filter.Tendsto (fun α : ℝ ↦ (1 - α)⁻¹ * Real.log (Fintype.card X : ℝ))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun α : ℝ ↦ -(α - 1)⁻¹) Filter.atTop (nhds (-0)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)).neg
    rw [neg_zero] at hinv
    have hmul := hinv.mul (tendsto_const_nhds (x := Real.log (Fintype.card X : ℝ)))
    rw [zero_mul] at hmul
    exact hmul.congr fun α ↦ by rw [show 1 - α = -(α - 1) by ring, inv_neg]
  have hlower : Filter.Tendsto
      (fun α : ℝ ↦ (1 - α)⁻¹ * Real.log (Fintype.card X : ℝ) +
        ((1 - α)⁻¹ * α) * Real.log (maxProb P))
      Filter.atTop (nhds (minEntropy P)) := by simpa using hshift.add hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    rw [renyiEntropy_of_ne_one hα.ne']
    have hα0 : 0 < α := zero_lt_one.trans hα
    have hle : collisionProb α P ≤ (Fintype.card X : ℝ) * maxProb P ^ α :=
      (Finset.sum_le_sum fun x _ ↦
        Real.rpow_le_rpow (pmf_toReal_nonneg P x) (le_maxProb P x) hα0.le).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hlog : Real.log (collisionProb α P) ≤
        Real.log (Fintype.card X : ℝ) + α * Real.log (maxProb P) :=
      (Real.log_le_log (collisionProb_pos hα0 P) hle).trans_eq <| by
        rw [Real.log_mul hcard_pos.ne' (Real.rpow_pos_of_pos hm_pos α).ne', Real.log_rpow hm_pos]
    have hneg : (1 - α)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr hα.le)
    calc (1 - α)⁻¹ * Real.log (Fintype.card X : ℝ) + ((1 - α)⁻¹ * α) * Real.log (maxProb P)
        = (1 - α)⁻¹ * (Real.log (Fintype.card X : ℝ) + α * Real.log (maxProb P)) := by ring
      _ ≤ (1 - α)⁻¹ * Real.log (collisionProb α P) := mul_le_mul_of_nonpos_left hlog hneg
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    rw [renyiEntropy_of_ne_one hα.ne']
    have hge : maxProb P ^ α ≤ collisionProb α P := by
      rw [← hx₀, collisionProb_def]
      exact Finset.single_le_sum (fun x _ ↦ Real.rpow_nonneg (pmf_toReal_nonneg P x) α)
        (Finset.mem_univ x₀)
    have hlog : α * Real.log (maxProb P) ≤ Real.log (collisionProb α P) := by
      rw [← Real.log_rpow hm_pos]
      exact Real.log_le_log (Real.rpow_pos_of_pos hm_pos α) hge
    have hneg : (1 - α)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr hα.le)
    calc (1 - α)⁻¹ * Real.log (collisionProb α P)
        ≤ (1 - α)⁻¹ * (α * Real.log (maxProb P)) := mul_le_mul_of_nonpos_left hlog hneg
      _ = ((1 - α)⁻¹ * α) * Real.log (maxProb P) := by ring

end RenyiAndShannonLimit

/-! ### 3. Joint Distributions, Mutual Information, and Rényi Entropy Contrast (§2.3) -/

section JointAndContrast

private lemma pmf_map_fst_toReal [Fintype Y] (P : PMF (X × Y)) (x : X) :
    (P.map Prod.fst x).toReal = ∑ y : Y, (P (x, y)).toReal := by
  rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun y _ ↦ P.apply_ne_top (x, y)]

private lemma pmf_map_snd_toReal [Fintype X] (P : PMF (X × Y)) (y : Y) :
    (P.map Prod.snd y).toReal = ∑ x : X, (P (x, y)).toReal := by
  rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun x _ ↦ P.apply_ne_top (x, y)]

/-- Shannon mutual information $I(X; Y) = H(X) + H(Y) - H(X, Y)$ in nats of a joint distribution
$P : \mathrm{PMF}(X \times Y)$ on finite alphabets $X$ and $Y$. -/
noncomputable def mutualInfo [Fintype X] [Fintype Y] (P : PMF (X × Y)) : ℝ :=
  shannonEntropy (P.map Prod.fst) + shannonEntropy (P.map Prod.snd) - shannonEntropy P

/-- Definitional unfolding of `mutualInfo`. -/
lemma mutualInfo_def [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    mutualInfo P =
      shannonEntropy (P.map Prod.fst) + shannonEntropy (P.map Prod.snd) - shannonEntropy P := rfl

/-- Explicit log-ratio formula for Shannon mutual information:
$I(X; Y) = \sum_{x \in X} \sum_{y \in Y} P(x, y) \log \frac{P(x, y)}{P_X(x) P_Y(y)}$. -/
theorem mutualInfo_eq_sum_log_div [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    mutualInfo P =
      ∑ x : X, ∑ y : Y, (P (x, y)).toReal *
        Real.log ((P (x, y)).toReal /
          ((P.map Prod.fst x).toReal * (P.map Prod.snd y).toReal)) := by
  have hterm : ∀ (x : X) (y : Y),
      (P (x, y)).toReal *
        Real.log ((P (x, y)).toReal /
          ((P.map Prod.fst x).toReal * (P.map Prod.snd y).toReal)) =
      (P (x, y)).toReal * Real.log (P (x, y)).toReal -
        (P (x, y)).toReal * Real.log (P.map Prod.fst x).toReal -
        (P (x, y)).toReal * Real.log (P.map Prod.snd y).toReal := fun x y ↦ by
    by_cases hxy : (P (x, y)).toReal = 0
    · simp [hxy]
    · have hpos : 0 < (P (x, y)).toReal :=
        lt_of_le_of_ne (pmf_toReal_nonneg P (x, y)) (Ne.symm hxy)
      have hx_le : (P (x, y)).toReal ≤ (P.map Prod.fst x).toReal := by
        rw [pmf_map_fst_toReal]
        exact Finset.single_le_sum (fun y' _ ↦ pmf_toReal_nonneg P (x, y')) (Finset.mem_univ y)
      have hy_le : (P (x, y)).toReal ≤ (P.map Prod.snd y).toReal := by
        rw [pmf_map_snd_toReal]
        exact Finset.single_le_sum (fun x' _ ↦ pmf_toReal_nonneg P (x', y)) (Finset.mem_univ x)
      have hx : (P.map Prod.fst x).toReal ≠ 0 := (hpos.trans_le hx_le).ne'
      have hy : (P.map Prod.snd y).toReal ≠ 0 := (hpos.trans_le hy_le).ne'
      rw [Real.log_div hxy (mul_ne_zero hx hy), Real.log_mul hx hy]; ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hjoint : ∑ x : X, ∑ y : Y, (P (x, y)).toReal * Real.log (P (x, y)).toReal =
      -shannonEntropy P := by
    rw [shannonEntropy_eq_neg_sum, neg_neg, ← Fintype.sum_prod_type']
  have hfst : ∑ x : X, ∑ y : Y, (P (x, y)).toReal * Real.log (P.map Prod.fst x).toReal =
      -shannonEntropy (P.map Prod.fst) := by
    simp_rw [← Finset.sum_mul, ← pmf_map_fst_toReal, shannonEntropy_eq_neg_sum, neg_neg]
  have hsnd : ∑ x : X, ∑ y : Y, (P (x, y)).toReal * Real.log (P.map Prod.snd y).toReal =
      -shannonEntropy (P.map Prod.snd) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← pmf_map_snd_toReal, shannonEntropy_eq_neg_sum, neg_neg]
  rw [hjoint, hfst, hsnd, mutualInfo_def]; ring

/-- Symmetry of Shannon mutual information under swapping $X$ and $Y$. -/
theorem mutualInfo_swap [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    mutualInfo (P.map Prod.swap) = mutualInfo P := by
  have hfst : (P.map Prod.swap).map Prod.fst = P.map Prod.snd := by rw [PMF.map_comp]; rfl
  have hsnd : (P.map Prod.swap).map Prod.snd = P.map Prod.fst := by rw [PMF.map_comp]; rfl
  have hjoint : shannonEntropy (P.map Prod.swap) = shannonEntropy P :=
    shannonEntropy_map_equiv P (Equiv.prodComm X Y)
  rw [mutualInfo_def, mutualInfo_def, hfst, hsnd, hjoint]; ring

/-- Invariance of Shannon mutual information under separate state relabelings of $X$ and $Y$. -/
theorem mutualInfo_map_prodCongr [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y']
    (P : PMF (X × Y)) (eX : X ≃ X') (eY : Y ≃ Y') :
    mutualInfo (P.map (Equiv.prodCongr eX eY)) = mutualInfo P := by
  have hfst : (P.map (Equiv.prodCongr eX eY)).map Prod.fst = (P.map Prod.fst).map eX := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  have hsnd : (P.map (Equiv.prodCongr eX eY)).map Prod.snd = (P.map Prod.snd).map eY := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [mutualInfo_def, mutualInfo_def, hfst, hsnd, shannonEntropy_map_equiv _ eX,
    shannonEntropy_map_equiv _ eY, shannonEntropy_map_equiv P (Equiv.prodCongr eX eY)]

/-- The Rényi entropy contrast
$K_\alpha(X; Y) = H_\alpha(X) + H_\alpha(Y) - H_\alpha(X, Y)$ of order $\alpha \in \mathbb{R}$
for a joint distribution $P : \mathrm{PMF}(X \times Y)$. -/
noncomputable def renyiContrast [Fintype X] [Fintype Y] (α : ℝ) (P : PMF (X × Y)) : ℝ :=
  renyiEntropy α (P.map Prod.fst) + renyiEntropy α (P.map Prod.snd) - renyiEntropy α P

/-- Definitional unfolding of `renyiContrast`. -/
lemma renyiContrast_def [Fintype X] [Fintype Y] (α : ℝ) (P : PMF (X × Y)) :
    renyiContrast α P =
      renyiEntropy α (P.map Prod.fst) + renyiEntropy α (P.map Prod.snd) - renyiEntropy α P := rfl

/-- At order $\alpha = 1$, the Rényi entropy contrast equals the Shannon mutual information
$I(X; Y)$. -/
@[simp, grind =]
theorem renyiContrast_one [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    renyiContrast 1 P = mutualInfo P := by
  simp [renyiContrast_def, mutualInfo_def]

/-- For $\alpha \neq 1$, the Rényi entropy contrast is given in terms of marginal and joint
collision probabilities by
$K_\alpha(X; Y) = \frac{1}{1 - \alpha}[\log C_\alpha(X) + \log C_\alpha(Y) -
\log C_\alpha(X, Y)]$. -/
theorem renyiContrast_of_ne_one [Fintype X] [Fintype Y] {α : ℝ} (hα : α ≠ 1)
    (P : PMF (X × Y)) :
    renyiContrast α P =
      (1 - α)⁻¹ *
        (Real.log (collisionProb α (P.map Prod.fst)) +
          Real.log (collisionProb α (P.map Prod.snd)) -
          Real.log (collisionProb α P)) := by
  simp only [renyiContrast_def, renyiEntropy_of_ne_one hα]; ring

/-- The Rényi entropy contrast $K_\alpha(X; Y)$ is symmetric in $X$ and $Y$. -/
theorem renyiContrast_swap [Fintype X] [Fintype Y] (α : ℝ) (P : PMF (X × Y)) :
    renyiContrast α (P.map Prod.swap) = renyiContrast α P := by
  have hfst : (P.map Prod.swap).map Prod.fst = P.map Prod.snd := by rw [PMF.map_comp]; rfl
  have hsnd : (P.map Prod.swap).map Prod.snd = P.map Prod.fst := by rw [PMF.map_comp]; rfl
  have hjoint : renyiEntropy α (P.map Prod.swap) = renyiEntropy α P :=
    renyiEntropy_map_equiv α P (Equiv.prodComm X Y)
  rw [renyiContrast_def, renyiContrast_def, hfst, hsnd, hjoint]; ring

/-- The Rényi entropy contrast $K_\alpha(X; Y)$ is invariant under relabeling of the states of
$X$ and $Y$. -/
theorem renyiContrast_map_prodCongr [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y']
    (α : ℝ) (P : PMF (X × Y)) (eX : X ≃ X') (eY : Y ≃ Y') :
    renyiContrast α (P.map (Equiv.prodCongr eX eY)) = renyiContrast α P := by
  have hfst : (P.map (Equiv.prodCongr eX eY)).map Prod.fst = (P.map Prod.fst).map eX := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  have hsnd : (P.map (Equiv.prodCongr eX eY)).map Prod.snd = (P.map Prod.snd).map eY := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [renyiContrast_def, renyiContrast_def, hfst, hsnd, renyiEntropy_map_equiv α _ eX,
    renyiEntropy_map_equiv α _ eY, renyiEntropy_map_equiv α P (Equiv.prodCongr eX eY)]

/-- The Rényi entropy contrast converges to the Shannon mutual information as $\alpha \to 1$:
$\lim_{\alpha \to 1} K_\alpha(X; Y) = I(X; Y)$. -/
theorem tendsto_renyiContrast_one [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    Filter.Tendsto (fun α : ℝ ↦ renyiContrast α P) (nhds 1) (nhds (mutualInfo P)) := by
  simp only [renyiContrast_def, mutualInfo_def]
  exact ((tendsto_renyiEntropy_one (P.map Prod.fst)).add
    (tendsto_renyiEntropy_one (P.map Prod.snd))).sub (tendsto_renyiEntropy_one P)

/-- Continuity of the Rényi entropy contrast path $\alpha \mapsto K_\alpha(X; Y)$ at
$\alpha = 1$. -/
theorem continuousAt_renyiContrast_one [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    ContinuousAt (fun α : ℝ ↦ renyiContrast α P) 1 := by
  rw [ContinuousAt, renyiContrast_one]; exact tendsto_renyiContrast_one P

end JointAndContrast

/-! ### 4. Low-Order Collision Approximations and Lagrange Formulas (§3.1 & §3.3) -/

section LowOrderApproximations

open PaperLib

/-- The Lagrange interpolating polynomial of degree at most $r - 1$ fitting a path
$h : \mathbb{R} \to \mathbb{R}$ at the $r$ integer nodes $\alpha = 2, 3, \ldots, r + 1$
(indexed by $j \in \mathrm{Fin}\,r$ via $j \mapsto j + 2$). -/
noncomputable def pathInterpPoly (r : ℕ) (h : ℝ → ℝ) : Polynomial ℝ :=
  Lagrange.interpolate Finset.univ (fun j : Fin r ↦ ((j : ℕ) + 2 : ℝ))
    (fun j : Fin r ↦ h ((j : ℕ) + 2 : ℝ))

/-- Definitional unfolding of `pathInterpPoly`. -/
lemma pathInterpPoly_def (r : ℕ) (h : ℝ → ℝ) :
    pathInterpPoly r h =
      Lagrange.interpolate Finset.univ (fun j : Fin r ↦ ((j : ℕ) + 2 : ℝ))
        (fun j : Fin r ↦ h ((j : ℕ) + 2 : ℝ)) := rfl

private lemma injOn_pathInterpNode (r : ℕ) :
    Set.InjOn (fun j : Fin r ↦ ((j : ℕ) + 2 : ℝ)) (Finset.univ : Finset (Fin r)) := by
  intro i _ j _ hij; exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))

private lemma pathInterpPoly_eq_equidistantLagrange (r : ℕ) (h : ℝ → ℝ) :
    pathInterpPoly r h =
      PeriodicExtension.equidistantLagrange (1 : ℝ) 1 2 r
        (fun j : Fin r ↦ h ((j : ℕ) + 2 : ℝ)) := by
  rw [pathInterpPoly_def, PeriodicExtension.equidistantLagrange_def]
  have hnodes : (fun j : Fin r ↦ ((j : ℕ) + 2 : ℝ)) =
      (fun i : Fin r ↦ PeriodicExtension.equidistantNode (1 : ℝ) 1 (2 + i)) := by
    ext j; rw [PeriodicExtension.equidistantNode_apply]; push_cast; ring
  rw [hnodes]

/-- At order $r = 0$, the interpolating polynomial `pathInterpPoly 0 h` is zero. -/
@[simp, grind =]
theorem pathInterpPoly_zero (h : ℝ → ℝ) : pathInterpPoly 0 h = 0 := by
  rw [pathInterpPoly_eq_equidistantLagrange, PeriodicExtension.equidistantLagrange_zero]

/-- The interpolating polynomial `pathInterpPoly r h` has degree strictly less than $r$. -/
theorem degree_pathInterpPoly_lt (r : ℕ) (h : ℝ → ℝ) : (pathInterpPoly r h).degree < r := by
  rw [pathInterpPoly_eq_equidistantLagrange]
  exact PeriodicExtension.degree_equidistantLagrange_lt 1 1 2 r _

/-- For every node index $j \in \mathrm{Fin}\,r$, `pathInterpPoly r h` evaluates to $h(j + 2)$ at
$\alpha = j + 2$. -/
@[simp, grind =]
theorem eval_pathInterpPoly_node {r : ℕ} (h : ℝ → ℝ) (j : Fin r) :
    (pathInterpPoly r h).eval ((j : ℕ) + 2 : ℝ) = h ((j : ℕ) + 2 : ℝ) :=
  Lagrange.eval_interpolate_at_node (fun i : Fin r ↦ h ((i : ℕ) + 2 : ℝ))
    (injOn_pathInterpNode r) (Finset.mem_univ j)

/-- Uniqueness of the degree-$(r - 1)$ interpolating polynomial: any polynomial $p$ of degree
strictly less than $r$ agreeing with $h$ at the nodes $\alpha = 2, \ldots, r + 1$ equals
`pathInterpPoly r h`. -/
theorem eq_pathInterpPoly_of_eval_eq {r : ℕ} {h : ℝ → ℝ} {p : Polynomial ℝ} (hp : p.degree < r)
    (heval : ∀ j : Fin r, p.eval ((j : ℕ) + 2 : ℝ) = h ((j : ℕ) + 2 : ℝ)) :
    p = pathInterpPoly r h := by
  rw [pathInterpPoly_eq_equidistantLagrange]
  refine PeriodicExtension.eq_equidistantLagrange_of_eval_eq one_ne_zero hp fun i ↦ ?_
  have hnode : PeriodicExtension.equidistantNode (1 : ℝ) 1 (2 + i) = ((i : ℕ) + 2 : ℝ) := by
    rw [PeriodicExtension.equidistantNode_apply]; push_cast; ring
  rw [hnode, heval i]

/-- Additivity of `pathInterpPoly r` in the interpolated path $h$. -/
theorem pathInterpPoly_add (r : ℕ) (h₁ h₂ : ℝ → ℝ) :
    pathInterpPoly r (fun α ↦ h₁ α + h₂ α) = pathInterpPoly r h₁ + pathInterpPoly r h₂ :=
  map_add (Lagrange.interpolate Finset.univ (fun j : Fin r ↦ ((j : ℕ) + 2 : ℝ)))
    (fun j : Fin r ↦ h₁ ((j : ℕ) + 2 : ℝ)) (fun j : Fin r ↦ h₂ ((j : ℕ) + 2 : ℝ))

/-- Subtraction linearity of `pathInterpPoly r` in the interpolated path $h$. -/
theorem pathInterpPoly_sub (r : ℕ) (h₁ h₂ : ℝ → ℝ) :
    pathInterpPoly r (fun α ↦ h₁ α - h₂ α) = pathInterpPoly r h₁ - pathInterpPoly r h₂ :=
  map_sub (Lagrange.interpolate Finset.univ (fun j : Fin r ↦ ((j : ℕ) + 2 : ℝ)))
    (fun j : Fin r ↦ h₁ ((j : ℕ) + 2 : ℝ)) (fun j : Fin r ↦ h₂ ((j : ℕ) + 2 : ℝ))

/-- Alternating binomial Lagrange extrapolation formula for evaluating `pathInterpPoly r h` at
$\alpha = 1$:
$L_{r-1}(1) = \sum_{j = 1}^r (-1)^{j - 1} \binom{r}{j} h(j + 1)$. -/
theorem eval_pathInterpPoly_one (r : ℕ) (h : ℝ → ℝ) :
    (pathInterpPoly r h).eval 1 =
      ∑ j ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ) * h ((j : ℝ) + 1) := by
  rw [PeriodicExtension.eval_left_eq_sum_extrapWeight (degree_pathInterpPoly_lt r h) 1 1]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
  let i : Fin r := ⟨j - 1, by omega⟩
  have hnode : (1 : ℝ) + (j : ℝ) * 1 = ((i : ℕ) + 2 : ℝ) := by
    dsimp [i]; rw [Nat.cast_sub hj1]; ring
  have hval : ((i : ℕ) + 2 : ℝ) = (j : ℝ) + 1 := by
    dsimp [i]; rw [Nat.cast_sub hj1]; ring
  rw [PeriodicExtension.extrapWeight_def, hnode, eval_pathInterpPoly_node, hval]

/-- The degree-$(r - 1)$ polynomial $L_{r-1}(\alpha)$ interpolating the Rényi entropy path
$\alpha \mapsto H_\alpha(P)$ at the integer orders $\alpha = 2, \ldots, r + 1$. -/
noncomputable def entropyInterpPoly [Fintype X] (r : ℕ) (P : PMF X) : Polynomial ℝ :=
  pathInterpPoly r (fun α ↦ renyiEntropy α P)

/-- Definitional unfolding of `entropyInterpPoly`. -/
lemma entropyInterpPoly_def [Fintype X] (r : ℕ) (P : PMF X) :
    entropyInterpPoly r P = pathInterpPoly r (fun α ↦ renyiEntropy α P) := rfl

/-- Uniqueness of the degree-$(r - 1)$ polynomial interpolating the Rényi entropy path at
$\alpha = 2, \ldots, r + 1$. -/
theorem eq_entropyInterpPoly_of_eval_eq [Fintype X] {r : ℕ} {P : PMF X} {p : Polynomial ℝ}
    (hp : p.degree < r)
    (heval : ∀ j : Fin r, p.eval ((j : ℕ) + 2 : ℝ) = renyiEntropy ((j : ℕ) + 2 : ℝ) P) :
    p = entropyInterpPoly r P :=
  eq_pathInterpPoly_of_eval_eq hp heval

/-- The order-$r$ collision approximation $\widetilde{H}_r(P) = L_{r-1}(1)$ to the Shannon entropy
$H(P)$, defined by evaluating `entropyInterpPoly r P` at $\alpha = 1$. -/
noncomputable def collisionEntropyApprox [Fintype X] (r : ℕ) (P : PMF X) : ℝ :=
  (entropyInterpPoly r P).eval 1

/-- Definitional unfolding of `collisionEntropyApprox`. -/
lemma collisionEntropyApprox_def [Fintype X] (r : ℕ) (P : PMF X) :
    collisionEntropyApprox r P = (entropyInterpPoly r P).eval 1 := rfl

/-- Explicit Lagrange form of the order-$r$ collision entropy approximation in terms of integer
Rényi entropies:
$\widetilde{H}_r(P) = \sum_{j = 1}^r (-1)^{j - 1} \binom{r}{j} H_{j + 1}(P)$. -/
theorem collisionEntropyApprox_eq_sum_renyiEntropy [Fintype X] (r : ℕ) (P : PMF X) :
    collisionEntropyApprox r P =
      ∑ j ∈ Finset.Icc 1 r,
        (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ) * renyiEntropy ((j : ℝ) + 1) P :=
  eval_pathInterpPoly_one r (fun α ↦ renyiEntropy α P)

/-- Explicit Lagrange form of the order-$r$ collision entropy approximation in terms of integer
collision probabilities:
$\widetilde{H}_r(P) = -\sum_{j = 1}^r (-1)^{j - 1} \binom{r}{j} \frac{1}{j} \log C_{j + 1}(P)$. -/
theorem collisionEntropyApprox_eq_neg_sum_log_collisionProb [Fintype X] (r : ℕ) (P : PMF X) :
    collisionEntropyApprox r P =
      -∑ j ∈ Finset.Icc 1 r,
        (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ) * (1 / (j : ℝ)) *
          Real.log (collisionProb ((j : ℝ) + 1) P) := by
  rw [collisionEntropyApprox_eq_sum_renyiEntropy, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  have hne : (j : ℝ) + 1 ≠ 1 := by linarith
  rw [renyiEntropy_of_ne_one hne, show (1 : ℝ) - ((j : ℝ) + 1) = -(j : ℝ) by ring, inv_neg,
    one_div]; ring

/-- Invariance of `collisionEntropyApprox r P` under relabeling of the alphabet $X$. -/
theorem collisionEntropyApprox_map_equiv [Fintype X] [Fintype X'] (r : ℕ) (P : PMF X)
    (e : X ≃ X') :
    collisionEntropyApprox r (P.map e) = collisionEntropyApprox r P := by
  simp only [collisionEntropyApprox_eq_sum_renyiEntropy, renyiEntropy_map_equiv]

/-- The order-$r$ collision approximation
$\widetilde{I}_r(X; Y) = \widetilde{H}_r(X) + \widetilde{H}_r(Y) - \widetilde{H}_r(X, Y)$ to the
Shannon mutual information $I(X; Y)$ of a joint distribution $P : \mathrm{PMF}(X \times Y)$. -/
noncomputable def collisionMutualInfoApprox [Fintype X] [Fintype Y] (r : ℕ)
    (P : PMF (X × Y)) : ℝ :=
  collisionEntropyApprox r (P.map Prod.fst) + collisionEntropyApprox r (P.map Prod.snd) -
    collisionEntropyApprox r P

/-- Definitional unfolding of `collisionMutualInfoApprox`. -/
lemma collisionMutualInfoApprox_def [Fintype X] [Fintype Y] (r : ℕ) (P : PMF (X × Y)) :
    collisionMutualInfoApprox r P =
      collisionEntropyApprox r (P.map Prod.fst) + collisionEntropyApprox r (P.map Prod.snd) -
        collisionEntropyApprox r P := rfl

/-- The order-$r$ collision mutual information approximation $\widetilde{I}_r(X; Y)$ coincides with
evaluating at $\alpha = 1$ the degree-$(r - 1)$ polynomial interpolating the Rényi entropy contrast
path $\alpha \mapsto K_\alpha(X; Y)$ at $\alpha = 2, \ldots, r + 1$. -/
theorem collisionMutualInfoApprox_eq_eval_pathInterpPoly [Fintype X] [Fintype Y] (r : ℕ)
    (P : PMF (X × Y)) :
    collisionMutualInfoApprox r P =
      (pathInterpPoly r (fun α ↦ renyiContrast α P)).eval 1 := by
  simp only [collisionMutualInfoApprox_def, collisionEntropyApprox_def, entropyInterpPoly_def,
    renyiContrast_def, pathInterpPoly_sub, pathInterpPoly_add, Polynomial.eval_sub,
    Polynomial.eval_add]

/-- Explicit Lagrange form of the order-$r$ collision mutual information approximation in terms of
integer Rényi entropy contrasts:
$\widetilde{I}_r(X; Y) = \sum_{j = 1}^r (-1)^{j - 1} \binom{r}{j} K_{j + 1}(X; Y)$. -/
theorem collisionMutualInfoApprox_eq_sum_renyiContrast [Fintype X] [Fintype Y] (r : ℕ)
    (P : PMF (X × Y)) :
    collisionMutualInfoApprox r P =
      ∑ j ∈ Finset.Icc 1 r,
        (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ) * renyiContrast ((j : ℝ) + 1) P := by
  rw [collisionMutualInfoApprox_eq_eval_pathInterpPoly, eval_pathInterpPoly_one]

/-- Explicit Lagrange form of the order-$r$ collision mutual information approximation in terms of
marginal and joint integer collision probabilities:
$\widetilde{I}_r(X; Y) = -\sum_{j = 1}^r (-1)^{j - 1} \binom{r}{j} \frac{1}{j}
[\log C_{j + 1}(X) + \log C_{j + 1}(Y) - \log C_{j + 1}(X, Y)]$. -/
theorem collisionMutualInfoApprox_eq_neg_sum_log_collisionProb [Fintype X] [Fintype Y] (r : ℕ)
    (P : PMF (X × Y)) :
    collisionMutualInfoApprox r P =
      -∑ j ∈ Finset.Icc 1 r,
        (-1 : ℝ) ^ (j - 1) * (r.choose j : ℝ) * (1 / (j : ℝ)) *
          (Real.log (collisionProb ((j : ℝ) + 1) (P.map Prod.fst)) +
            Real.log (collisionProb ((j : ℝ) + 1) (P.map Prod.snd)) -
            Real.log (collisionProb ((j : ℝ) + 1) P)) := by
  rw [collisionMutualInfoApprox_eq_sum_renyiContrast, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  have hne : (j : ℝ) + 1 ≠ 1 := by linarith
  rw [renyiContrast_of_ne_one hne, show (1 : ℝ) - ((j : ℝ) + 1) = -(j : ℝ) by ring, inv_neg,
    one_div]; ring

/-- Symmetry of `collisionMutualInfoApprox` under swapping $X$ and $Y$. -/
theorem collisionMutualInfoApprox_swap [Fintype X] [Fintype Y] (r : ℕ) (P : PMF (X × Y)) :
    collisionMutualInfoApprox r (P.map Prod.swap) = collisionMutualInfoApprox r P := by
  simp only [collisionMutualInfoApprox_eq_sum_renyiContrast, renyiContrast_swap]

/-- Invariance of `collisionMutualInfoApprox` under separate state relabelings of $X$ and $Y$. -/
theorem collisionMutualInfoApprox_map_prodCongr [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y']
    (r : ℕ) (P : PMF (X × Y)) (eX : X ≃ X') (eY : Y ≃ Y') :
    collisionMutualInfoApprox r (P.map (Equiv.prodCongr eX eY)) =
      collisionMutualInfoApprox r P := by
  simp only [collisionMutualInfoApprox_eq_sum_renyiContrast,
    renyiContrast_map_prodCongr _ P eX eY]

end LowOrderApproximations

end Papers.arxiv_2606_01218
