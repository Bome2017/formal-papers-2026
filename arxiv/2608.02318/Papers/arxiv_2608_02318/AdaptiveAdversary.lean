module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poojan Shah, "Noisy k-means++ is Not too
   Noisy", arXiv:2608.02318, https://arxiv.org/abs/2608.02318. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2608_02318.Defs

import CslibFrontier.Probability.PMF.Expect
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Adaptive Adversaries and Execution Processes for Noisy $k$-Means++

Measure-theoretic execution model for Algorithm 1 (`alg:noisy`, `main.tex:154-172`) and its
filtration (Definition `def:filtration`, `main.tex:766-784`), together with concrete discrete
adaptive adversaries via `PMF` chains and exact $D^2$-sampling.

## Main definitions

- `centersOfSeq`: center set $C_j = \{Y_1, \dots, Y_j\}$ formed by the first $j$ sampled points.
- `NoisyKMeansProcess`: general measure-theoretic execution of Algorithm 1 against an adaptive
  adversary on an arbitrary probability space $(\Omega, \mathcal{F}, \mathbf{P})$.
- `AdaptiveAdversary`: explicit discrete $\varepsilon$-noisy adaptive adversary on $X$ giving
  round-by-round `PMF` sampling kernels.
- `AdaptiveAdversary.runPMF`: joint `PMF` over $k$-tuples of sampled centers in $X^k$.
- `AdaptiveAdversary.toProcess`: canonical lift of an `AdaptiveAdversary` to a
  `NoisyKMeansProcess` with natural filtration $\mathcal{F}_j = \sigma(Y_1, \dots, Y_j)$.
- `exactD2Adversary`: exact noiseless $k$-means++ ($\varepsilon = 0$, valid for all
  $0 \le \varepsilon < 1$).

## Main results

- `NoisyKMeansProcess.measurable_of_prefix`: every function depending only on the first $j$
  sampled centers is $\mathcal{F}_j$-measurable.
- `AdaptiveAdversary.integral_runPMF_eq_sum`: expectation under `runPMF.toMeasure` equals the
  finite weighted sum over `Fin k → X`.
- `AdaptiveAdversary.expectedCost_eq_integral`: bridges the discrete `PMF` expectation of
  $\varphi(X, C_k)$ with the Bochner integral on `toProcess`.
-/

public section

namespace Papers.arxiv_2608_02318

open MeasureTheory
open scoped BigOperators ENNReal

section Centers

variable {d : ℕ}

/-- The set of centers $C_j = \{Y_1, \dots, Y_j\}$ sampled during the first $j$ rounds
(`main.tex:770`). Here `Y : Fin k → EuclideanSpace ℝ (Fin d)` is 0-indexed (`Y 0 = Y_1`). -/
noncomputable def centersOfSeq {k : ℕ} (Y : Fin k → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  (Finset.univ.filter fun i : Fin k ↦ i.1 < j).image Y

@[simp]
theorem centersOfSeq_zero {k : ℕ} (Y : Fin k → EuclideanSpace ℝ (Fin d)) :
    centersOfSeq Y 0 = ∅ := by
  simp [centersOfSeq]

theorem centersOfSeq_one {k : ℕ} (hk : 1 ≤ k) (Y : Fin k → EuclideanSpace ℝ (Fin d)) :
    centersOfSeq Y 1 = {Y ⟨0, hk⟩} := by
  classical
  ext x
  simp only [centersOfSeq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi0 : i.1 = 0 := by omega
    have hfin : i = ⟨0, hk⟩ := Fin.ext hi0
    rw [hfin]
  · rintro rfl
    exact ⟨⟨0, hk⟩, Nat.zero_lt_one, rfl⟩

theorem centersOfSeq_succ {k : ℕ} (Y : Fin k → EuclideanSpace ℝ (Fin d)) {j : ℕ} (hj : j < k) :
    centersOfSeq Y (j + 1) = insert (Y ⟨j, hj⟩) (centersOfSeq Y j) := by
  classical
  ext x
  simp only [centersOfSeq, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hij : i.1 = j
    · left; congr 1; exact Fin.ext hij
    · right; exact ⟨i, by omega, rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨⟨j, hj⟩, Nat.lt_succ_self j, rfl⟩
    · exact ⟨i, by omega, rfl⟩

theorem centersOfSeq_mono {k : ℕ} (Y : Fin k → EuclideanSpace ℝ (Fin d)) {j₁ j₂ : ℕ}
    (h : j₁ ≤ j₂) :
    centersOfSeq Y j₁ ⊆ centersOfSeq Y j₂ := by
  classical
  intro x hx
  simp only [centersOfSeq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨i, hi, rfl⟩ := hx
  exact ⟨i, lt_of_lt_of_le hi h, rfl⟩

theorem centersOfSeq_nonempty {k : ℕ} (Y : Fin k → EuclideanSpace ℝ (Fin d)) {j : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (centersOfSeq Y j).Nonempty := by
  classical
  exact ⟨Y ⟨0, hk⟩, Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
    rfl⟩⟩

theorem centersOfSeq_card_le {k : ℕ} (Y : Fin k → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    (centersOfSeq Y j).card ≤ j := by
  classical
  calc
    (centersOfSeq Y j).card ≤ (Finset.univ.filter fun i : Fin k ↦ i.1 < j).card :=
      Finset.card_image_le
    _ ≤ j := by
      have hinj : Function.Injective
          (fun i : {i : Fin k // i.1 < j} ↦ (⟨i.1.1, i.2⟩ : Fin j)) := by
        intro a b h
        apply Subtype.ext
        exact Fin.ext (by simpa using congrArg Fin.val h)
      have hcard := Fintype.card_le_of_injective _ hinj
      simpa [Fintype.card_subtype] using hcard

theorem centersOfSeq_subset {k : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    {Y : Fin k → EuclideanSpace ℝ (Fin d)} (hY : ∀ i, Y i ∈ X) (j : ℕ) :
    centersOfSeq Y j ⊆ X := by
  classical
  intro x hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  exact hY i

theorem centersOfSeq_eq_univ_image {k : ℕ} (Y : Fin k → EuclideanSpace ℝ (Fin d)) :
    centersOfSeq Y k = Finset.univ.image Y := by
  classical
  ext x
  simp [centersOfSeq]

end Centers

section Process

/-- **Algorithm 1 (`alg:noisy`, `main.tex:154-172`) & Definition 4.4 (`def:filtration`,
`main.tex:766-784`)**: General measure-theoretic execution of $\varepsilon$-noisy $k$-means++
against an arbitrary adaptive adversary over a probability space `(Ω, m0, μ)`. Here `Y ⟨j, hj⟩`
is the center $Y_{j+1}$ sampled in round $j + 1 \in \{1, \dots, k\}$ from the
$\mathcal{F}_j$-measurable distribution `q ⟨j, hj⟩`. -/
structure NoisyKMeansProcess {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) (ε : ℝ) where
  /-- Dataset $X$ is nonempty. -/
  hX : X.Nonempty
  /-- Number of clusters satisfies $k \ge 1$. -/
  hk1 : 1 ≤ k
  /-- Number of clusters satisfies $k \le |X|$. -/
  hkk : k ≤ X.card
  /-- Noise parameter satisfies $\varepsilon \ge 0$. -/
  hε0 : 0 ≤ ε
  /-- Noise parameter satisfies $\varepsilon < 1$. -/
  hε1 : ε < 1
  /-- Filtration $(\mathcal{F}_j)_{j \ge 0}$ recording the execution history through round $j$. -/
  ℱ : Filtration ℕ m0
  /-- Sampled centers `Y ⟨j, _⟩ = Y_{j+1}` for $j = 0, \dots, k - 1$. -/
  Y : Fin k → Ω → EuclideanSpace ℝ (Fin d)
  /-- Adversary's sampling distributions `q ⟨j, _⟩ = q_{j+1}` for $j = 0, \dots, k - 1$. -/
  q : Fin k → Ω → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Every sampled center lies in $X$. -/
  hY_mem : ∀ j ω, Y j ω ∈ X
  /-- Each sampled center $Y_{j+1}$ is $\mathcal{F}_{j+1}$-measurable. -/
  hY_meas : ∀ j x, MeasurableSet[ℱ (j.1 + 1)] {ω | Y j ω = x}
  /-- Each sampling distribution $q_{j+1}(x)$ is $\mathcal{F}_j$-measurable. -/
  hq_meas : ∀ j x, Measurable[ℱ j.1] (fun ω ↦ q j ω x)
  /-- Round 1 uses an $\varepsilon$-noisy uniform distribution on $X$. -/
  hq_first : ∀ ω, IsNoisyDist X (uniformDist X) (q ⟨0, hk1⟩ ω) ε
  /-- Round $j + 1$ ($j \ge 1$) uses an $\varepsilon$-noisy $D^2$-distribution on $X$. -/
  hq_step : ∀ (j : Fin k) (_hj : 0 < j.1) (ω : Ω),
    IsNoisyDist X (d2Prob X (centersOfSeq (fun i ↦ Y i ω) j.1)) (q j ω) ε
  /-- Conditional law of $Y_{j+1}$ given $\mathcal{F}_j$ is $q_{j+1}$. -/
  hcond_sample : ∀ (j : Fin k) (x : EuclideanSpace ℝ (Fin d)),
    μ[fun ω ↦ if Y j ω = x then (1 : ℝ) else 0 | ℱ j.1] =ᵐ[μ] fun ω ↦ q j ω x

namespace NoisyKMeansProcess

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))} {k : ℕ} {ε : ℝ}

/-- Center set $C_j(\omega) = \{Y_1(\omega), \dots, Y_j(\omega)\}$ after round $j$. -/
noncomputable def centers (P : NoisyKMeansProcess μ X k ε) (j : ℕ) (ω : Ω) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  centersOfSeq (fun i ↦ P.Y i ω) j

/-- Final output center set $C = C_k(\omega)$ returned by Algorithm 1. -/
noncomputable def finalCenters (P : NoisyKMeansProcess μ X k ε) (ω : Ω) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  P.centers k ω

/-- Every function of the first $j$ sampled centers is $\mathcal{F}_j$-measurable. -/
theorem measurable_of_prefix (P : NoisyKMeansProcess μ X k ε) {j : ℕ} (hj : j ≤ k)
    (g : (Fin j → X) → ℝ) :
    Measurable[P.ℱ j] (fun ω ↦ g fun i : Fin j ↦
      ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 hj⟩ ω, P.hY_mem _ ω⟩) := by
  classical
  let proj : Ω → (Fin j → X) := fun ω i ↦ ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 hj⟩ ω, P.hY_mem _ ω⟩
  have hfiber : ∀ seq : Fin j → X, MeasurableSet[P.ℱ j] {ω | proj ω = seq} := fun seq ↦ by
    have heq : {ω | proj ω = seq} =
        ⋂ i : Fin j, {ω | P.Y ⟨i.1, lt_of_lt_of_le i.2 hj⟩ ω = (seq i).1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, funext_iff, Subtype.ext_iff, proj]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    exact P.ℱ.mono (Nat.succ_le_of_lt i.2) _ (P.hY_meas ⟨i.1, lt_of_lt_of_le i.2 hj⟩ (seq i).1)
  have hsum : (fun ω ↦ g (proj ω)) =
      fun ω ↦ ∑ seq : Fin j → X, Set.indicator {ω' | proj ω' = seq} (fun _ ↦ g seq) ω := by
    ext ω
    rw [Finset.sum_eq_single (proj ω)]
    · simp [Set.indicator_of_mem]
    · intro seq _ hne
      simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  exact Finset.measurable_sum _ fun seq _ ↦ measurable_const.indicator (hfiber seq)

/-- Any event determined by the first $j$ sampled centers is $\mathcal{F}_j$-measurable. -/
theorem measurableSet_of_prefix (P : NoisyKMeansProcess μ X k ε) {j : ℕ} (hj : j ≤ k)
    (Q : (Fin j → X) → Prop) :
    MeasurableSet[P.ℱ j] {ω | Q fun i : Fin j ↦
      ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 hj⟩ ω, P.hY_mem _ ω⟩} := by
  classical
  have hmeas := P.measurable_of_prefix hj (fun seq ↦ if Q seq then (1 : ℝ) else 0)
  have heq : {ω | Q fun i : Fin j ↦ ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 hj⟩ ω, P.hY_mem _ ω⟩} =
      (fun ω ↦ if Q (fun i : Fin j ↦ ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 hj⟩ ω, P.hY_mem _ ω⟩)
        then (1 : ℝ) else 0) ⁻¹' {(1 : ℝ)} := by
    ext ω; simp
  rw [heq]
  exact hmeas (measurableSet_singleton (1 : ℝ))

/-- Boundedness of any real-valued function depending only on the first $j$ sampled centers. -/
theorem bounded_of_prefix (P : NoisyKMeansProcess μ X k ε) {j : ℕ} (hj : j ≤ k)
    (g : (Fin j → X) → ℝ) :
    ∃ M : ℝ, ∀ ω, |g fun i : Fin j ↦ ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 hj⟩ ω, P.hY_mem _ ω⟩| ≤ M := by
  classical
  have _ : Nonempty X := ⟨⟨P.hX.choose, P.hX.choose_spec⟩⟩
  have hne : (Finset.univ : Finset (Fin j → X)).Nonempty := Finset.univ_nonempty
  obtain ⟨seq₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun seq ↦ |g seq|) hne
  exact ⟨|g seq₀|, fun ω ↦ hmax _ (Finset.mem_univ _)⟩

/-- Integrability of any function depending only on the first $j$ sampled centers. -/
theorem integrable_of_prefix [IsFiniteMeasure μ] (P : NoisyKMeansProcess μ X k ε)
    {j : ℕ} (hj : j ≤ k) (g : (Fin j → X) → ℝ) :
    Integrable (fun ω ↦ g fun i : Fin j ↦
      ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 hj⟩ ω, P.hY_mem _ ω⟩) μ := by
  obtain ⟨M, hM⟩ := P.bounded_of_prefix hj g
  exact Integrable.of_bound ((P.measurable_of_prefix hj g).mono (P.ℱ.le j)
    le_rfl).aestronglyMeasurable M (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hM ω)

/-- `P.centers j ω` depends only on the first $j$ sampled centers. -/
theorem centers_eq_prefix_image (P : NoisyKMeansProcess μ X k ε) {j : ℕ} (hj : j ≤ k) (ω : Ω) :
    P.centers j ω = Finset.univ.image fun i : Fin j ↦ P.Y ⟨i.1, lt_of_lt_of_le i.2 hj⟩ ω := by
  classical
  ext x
  simp only [centers, centersOfSeq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i.1, hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i.1, lt_of_lt_of_le i.2 hj⟩, i.2, rfl⟩

theorem centers_eq (P : NoisyKMeansProcess μ X k ε) (j : ℕ) (ω : Ω) :
    P.centers j ω = centersOfSeq (fun i ↦ P.Y i ω) j := by rfl

theorem finalCenters_eq (P : NoisyKMeansProcess μ X k ε) (ω : Ω) :
    P.finalCenters ω = P.centers k ω := by rfl

theorem centers_zero (P : NoisyKMeansProcess μ X k ε) (ω : Ω) :
    P.centers 0 ω = ∅ := centersOfSeq_zero _

theorem centers_one (P : NoisyKMeansProcess μ X k ε) (ω : Ω) :
    P.centers 1 ω = {P.Y ⟨0, P.hk1⟩ ω} := centersOfSeq_one P.hk1 _

theorem centers_succ (P : NoisyKMeansProcess μ X k ε) {j : ℕ} (hj : j < k) (ω : Ω) :
    P.centers (j + 1) ω = insert (P.Y ⟨j, hj⟩ ω) (P.centers j ω) := centersOfSeq_succ _ hj

theorem centers_mono (P : NoisyKMeansProcess μ X k ε) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) (ω : Ω) :
    P.centers j₁ ω ⊆ P.centers j₂ ω := centersOfSeq_mono _ h

theorem centers_nonempty (P : NoisyKMeansProcess μ X k ε) {j : ℕ} (hj : 1 ≤ j) (ω : Ω) :
    (P.centers j ω).Nonempty := centersOfSeq_nonempty _ hj P.hk1

theorem centers_card_le (P : NoisyKMeansProcess μ X k ε) (j : ℕ) (ω : Ω) :
    (P.centers j ω).card ≤ j := centersOfSeq_card_le _ j

theorem centers_subset (P : NoisyKMeansProcess μ X k ε) (j : ℕ) (ω : Ω) :
    P.centers j ω ⊆ X := centersOfSeq_subset (fun i ↦ P.hY_mem i ω) j

theorem mem_centers_of_lt (P : NoisyKMeansProcess μ X k ε) {i : Fin k} {j : ℕ} (hi : i.1 < j)
    (ω : Ω) :
    P.Y i ω ∈ P.centers j ω := by
  classical
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

theorem hq_step_centers (P : NoisyKMeansProcess μ X k ε) (j : Fin k) (hj : 0 < j.1) (ω : Ω) :
    IsNoisyDist X (d2Prob X (P.centers j.1 ω)) (P.q j ω) ε := P.hq_step j hj ω

/-- At every intermediate round $1 \le j < k$, the current clustering cost $\varphi(X, C_j)$ is
strictly positive. -/
theorem kmeansCost_centers_pos (P : NoisyKMeansProcess μ X k ε) {j : ℕ} (hj1 : 1 ≤ j)
    (hjk : j < k) (ω : Ω) :
    0 < kmeansCost X (P.centers j ω) := by
  have hne : (P.centers j ω).Nonempty := centersOfSeq_nonempty _ hj1 P.hk1
  have hlt : (P.centers j ω).card < X.card :=
    lt_of_le_of_lt (centersOfSeq_card_le _ j) (lt_of_lt_of_le hjk P.hkk)
  exact kmeansCost_pos_of_card_lt hne hlt

theorem q_nonneg (P : NoisyKMeansProcess μ X k ε) (j : Fin k) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ P.q j ω x := by
  by_cases hj0 : j.1 = 0
  · have hjeq : j = ⟨0, P.hk1⟩ := Fin.ext hj0
    rw [hjeq]
    exact isNoisyDist_nonneg (fun y _ ↦ uniformDist_nonneg X y) (le_of_lt P.hε1) (P.hq_first ω) x
  · exact isNoisyDist_nonneg (fun y _ ↦ d2Prob_nonneg X _ y) (le_of_lt P.hε1)
      (P.hq_step j (Nat.pos_of_ne_zero hj0) ω) x

theorem q_sum_eq_one (P : NoisyKMeansProcess μ X k ε) (j : Fin k) (ω : Ω) :
    ∑ x ∈ X, P.q j ω x = 1 := by
  by_cases hj0 : j.1 = 0
  · have hjeq : j = ⟨0, P.hk1⟩ := Fin.ext hj0
    rw [hjeq]
    exact (P.hq_first ω).sum_eq_one
  · exact (P.hq_step j (Nat.pos_of_ne_zero hj0) ω).sum_eq_one

theorem q_le_one (P : NoisyKMeansProcess μ X k ε) (j : Fin k) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    P.q j ω x ≤ 1 := by
  by_cases hx : x ∈ X
  · calc
      P.q j ω x ≤ ∑ y ∈ X, P.q j ω y :=
        Finset.single_le_sum (fun y _ ↦ P.q_nonneg j ω y) hx
      _ = 1 := P.q_sum_eq_one j ω
  · have h0 : P.q j ω x = 0 := by
      by_cases hj0 : j.1 = 0
      · have hjeq : j = ⟨0, P.hk1⟩ := Fin.ext hj0
        rw [hjeq]; exact (P.hq_first ω).zero_of_not_mem x hx
      · exact (P.hq_step j (Nat.pos_of_ne_zero hj0) ω).zero_of_not_mem x hx
    linarith

end NoisyKMeansProcess

end Process

section DiscreteAdversary

variable {d : ℕ}

/-- An explicit discrete $\varepsilon$-noisy adaptive adversary for Algorithm 1 on a finite
Euclidean dataset `X` with $1 \le k \le |X|$ and $0 \le \varepsilon < 1$. -/
structure AdaptiveAdversary (X : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) (ε : ℝ) where
  /-- Dataset $X$ is nonempty. -/
  hX : X.Nonempty
  /-- $k \ge 1$. -/
  hk1 : 1 ≤ k
  /-- $k \le |X|$. -/
  hkk : k ≤ X.card
  /-- $\varepsilon \ge 0$. -/
  hε0 : 0 ≤ ε
  /-- $\varepsilon < 1$. -/
  hε1 : ε < 1
  /-- Round-1 sampling distribution $q_1$ on $X$. -/
  qFirst : PMF X
  /-- Round-$(j+1)$ sampling distribution $q_{j+1}$ given the history $(Y_1, \dots, Y_j)$. -/
  qStep : (j : ℕ) → 1 ≤ j → j < k → (Fin j → X) → PMF X
  /-- Round-1 $\varepsilon$-noisy uniform bounds. -/
  hqFirst : ∀ x : X,
    (1 - ε) * (X.card : ℝ)⁻¹ ≤ (qFirst x).toReal ∧
    (qFirst x).toReal ≤ (1 + ε) * (X.card : ℝ)⁻¹
  /-- Round-$(j+1)$ $\varepsilon$-noisy $D^2$-sampling bounds. -/
  hqStep : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjk : j < k) (hist : Fin j → X) (x : X),
    (1 - ε) * d2Prob X (Finset.univ.image fun i ↦ (hist i).1) x.1 ≤
      (qStep j hj1 hjk hist x).toReal ∧
    (qStep j hj1 hjk hist x).toReal ≤
      (1 + ε) * d2Prob X (Finset.univ.image fun i ↦ (hist i).1) x.1

namespace AdaptiveAdversary

variable {X : Finset (EuclideanSpace ℝ (Fin d))} {k : ℕ} {ε : ℝ}

/-- Unified round-$(j+1)$ sampling distribution (`j = 0` uses `qFirst`, `j ≥ 1` uses `qStep`). -/
noncomputable def stepDist (adv : AdaptiveAdversary X k ε) (j : ℕ) (hj : j < k)
    (hist : Fin j → X) : PMF X :=
  if hj0 : j = 0 then adv.qFirst else adv.qStep j (Nat.pos_of_ne_zero hj0) hj hist

theorem stepDist_zero (adv : AdaptiveAdversary X k ε) (h0 : 0 < k) (hist : Fin 0 → X) :
    adv.stepDist 0 h0 hist = adv.qFirst := by
  simp [stepDist]

theorem stepDist_of_ne_zero (adv : AdaptiveAdversary X k ε) {j : ℕ} (hj0 : j ≠ 0) (hj : j < k)
    (hist : Fin j → X) :
    adv.stepDist j hj hist = adv.qStep j (Nat.pos_of_ne_zero hj0) hj hist := by
  simp [stepDist, hj0]

/-- Joint distribution over the first `m` sampled centers (`m ≤ k`). -/
noncomputable def runPrefixPMF (adv : AdaptiveAdversary X k ε) :
    (m : ℕ) → m ≤ k → PMF (Fin m → X)
  | 0, _ => PMF.pure Fin.elim0
  | m + 1, hm =>
      (adv.runPrefixPMF m (Nat.le_of_succ_le hm)).bind fun hist ↦
        (adv.stepDist m hm hist).map fun x ↦ Fin.snoc hist x

theorem runPrefixPMF_zero (adv : AdaptiveAdversary X k ε) (h0 : 0 ≤ k) :
    adv.runPrefixPMF 0 h0 = PMF.pure Fin.elim0 := by rfl

/-- Joint distribution of all $k$ sampled centers output by Algorithm 1 under `adv`. -/
noncomputable def runPMF (adv : AdaptiveAdversary X k ε) : PMF (Fin k → X) :=
  adv.runPrefixPMF k le_rfl

theorem runPMF_eq (adv : AdaptiveAdversary X k ε) :
    adv.runPMF = adv.runPrefixPMF k le_rfl := by rfl

/-- Prefix projection from `Fin n → X` to `Fin m → X` when `m ≤ n`. -/
def prefixProj {m n : ℕ} (hmn : m ≤ n) (ω : Fin n → X) : Fin m → X :=
  fun i ↦ ω ⟨i.1, lt_of_lt_of_le i.2 hmn⟩

private theorem prefixProj_snoc {m : ℕ} (hist : Fin m → X) (x : X) :
    prefixProj (Nat.le_succ m) (Fin.snoc hist x) = hist := by
  ext i
  have hcast : (⟨i.1, lt_of_lt_of_le i.2 (Nat.le_succ m)⟩ : Fin (m + 1)) = i.castSucc := rfl
  simp only [prefixProj, hcast, Fin.snoc_castSucc]

theorem runPrefixPMF_succ (adv : AdaptiveAdversary X k ε) (m : ℕ) (hm : m + 1 ≤ k) :
    adv.runPrefixPMF (m + 1) hm =
      (adv.runPrefixPMF m (Nat.le_of_succ_le hm)).bind fun hist ↦
        (adv.stepDist m hm hist).map fun x ↦ Fin.snoc hist x := by rfl

/-- Marginalizing `runPrefixPMF n` onto the first `m` coordinates recovers `runPrefixPMF m`. -/
theorem map_prefixProj_runPrefixPMF (adv : AdaptiveAdversary X k ε) :
    ∀ {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ k),
      (adv.runPrefixPMF n hn).map (prefixProj hmn) = adv.runPrefixPMF m (le_trans hmn hn) := by
  intro m n hmn hn
  induction hmn with
  | refl =>
    have hid : prefixProj (X := X) (le_refl m) = id := by ext ω i; rfl
    rw [hid, PMF.map_id]
  | @step n' hmn' ih =>
    have hcomp : prefixProj (X := X) (Nat.le_succ_of_le hmn') =
        prefixProj (X := X) hmn' ∘ prefixProj (X := X) (Nat.le_succ n') := by
      ext ω i; rfl
    rw [hcomp, ← PMF.map_comp]
    have hstep : (adv.runPrefixPMF (n' + 1) hn).map (prefixProj (Nat.le_succ n')) =
        adv.runPrefixPMF n' (Nat.le_of_succ_le hn) := by
      rw [runPrefixPMF_succ, PMF.map_bind]
      have hinner : ∀ hist : Fin n' → X,
          ((adv.stepDist n' hn hist).map fun x ↦ Fin.snoc hist x).map
            (prefixProj (Nat.le_succ n')) = PMF.pure hist := fun hist ↦ by
        rw [PMF.map_comp]
        have hconst : prefixProj (Nat.le_succ n') ∘ (fun x ↦ Fin.snoc hist x) =
            Function.const X hist := by
          funext x
          exact prefixProj_snoc hist x
        rw [hconst, PMF.map_const]
      simp_rw [hinner]
      exact PMF.bind_pure _
    rw [hstep, ih (Nat.le_of_succ_le hn)]

/-- Expected final $k$-means cost $\mathbf{E}[\varphi(X, C_k)]$ under `adv`. -/
noncomputable def expectedCost (adv : AdaptiveAdversary X k ε) : ℝ :=
  ∑ ω : Fin k → X, (adv.runPMF ω).toReal *
    kmeansCost X (Finset.univ.image fun i : Fin k ↦ (ω i).1)

theorem expectedCost_eq_sum (adv : AdaptiveAdversary X k ε) :
    adv.expectedCost = ∑ ω : Fin k → X, (adv.runPMF ω).toReal *
      kmeansCost X (Finset.univ.image fun i : Fin k ↦ (ω i).1) := by rfl

/-- Bochner integral over a finite discrete `PMF.toMeasure` space equals the weighted sum. -/
theorem integral_pmf_toMeasure_eq_sum {β : Type*} [Fintype β] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (p : PMF β) (f : β → ℝ) :
    ∫ b, f b ∂p.toMeasure = ∑ b : β, (p b).toReal * f b := by
  have hint : Integrable f p.toMeasure := Integrable.of_finite
  rw [MeasureTheory.integral_fintype hint]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton p b (MeasurableSet.of_discrete), smul_eq_mul]

/-- Set integral over a finite discrete `PMF.toMeasure` space equals the restricted sum. -/
theorem setIntegral_pmf_toMeasure_eq_sum {β : Type*} [Fintype β] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (p : PMF β) (s : Set β) [DecidablePred (· ∈ s)] (f : β → ℝ) :
    ∫ b in s, f b ∂p.toMeasure = ∑ b : β, if b ∈ s then (p b).toReal * f b else 0 := by
  rw [← integral_indicator (MeasurableSet.of_discrete), integral_pmf_toMeasure_eq_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b ∈ s
  · simp [hb]
  · simp [hb]

/-- The natural filtration $\mathcal{F}_j = \sigma(Y_1, \dots, Y_j)$ on `Fin k → X`
(Definition `def:filtration`, `main.tex:766-784`). -/
def naturalFiltration (X : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    Filtration ℕ (⊤ : MeasurableSpace (Fin k → X)) where
  seq j := MeasurableSpace.comap (prefixProj (Nat.min_le_right j k)) (⊤ : MeasurableSpace _)
  mono' j₁ j₂ h := by
    intro s hs
    obtain ⟨t, -, rfl⟩ := hs
    refine ⟨prefixProj (min_le_min_right k h) ⁻¹' t, trivial, ?_⟩
    rfl
  le' j := le_top

/-- Lift an explicit discrete `AdaptiveAdversary` to a genuine `NoisyKMeansProcess` on
`Ω := Fin k → X` with `μ := adv.runPMF.toMeasure` and the natural filtration
$\mathcal{F}_j = \sigma(Y_1, \dots, Y_j)$. -/
noncomputable def toProcess (adv : AdaptiveAdversary X k ε) :
    @NoisyKMeansProcess (Fin k → X) ⊤ (@PMF.toMeasure _ ⊤ adv.runPMF) d X k ε := by
  classical
  let _ : MeasurableSpace (Fin k → X) := ⊤
  have _ : DiscreteMeasurableSpace (Fin k → X) := ⟨fun _ ↦ trivial⟩
  have hprob : IsProbabilityMeasure adv.runPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  let qFun : Fin k → (Fin k → X) → EuclideanSpace ℝ (Fin d) → ℝ := fun j ω x ↦
    if hx : x ∈ X then
      (adv.stepDist j.1 j.2 (prefixProj (Nat.le_of_lt j.2) ω) ⟨x, hx⟩).toReal
    else 0
  have hqFun_meas : ∀ j x, Measurable[(naturalFiltration X k) j.1] (fun ω ↦ qFun j ω x) := by
    intro j x s _
    refine ⟨{seq : Fin (min j.1 k) → X |
      (if hx : x ∈ X then
        (adv.stepDist j.1 j.2 (fun i : Fin j.1 ↦ seq ⟨i.1, lt_min i.2 (lt_trans i.2 j.2)⟩)
          ⟨x, hx⟩).toReal
      else 0) ∈ s}, trivial, ?_⟩
    ext ω
    rfl
  refine
    { hX := adv.hX
      hk1 := adv.hk1
      hkk := adv.hkk
      hε0 := adv.hε0
      hε1 := adv.hε1
      ℱ := naturalFiltration X k
      Y := fun j ω ↦ (ω j).1
      q := qFun
      hY_mem := fun j ω ↦ (ω j).2
      hY_meas := fun j x ↦ ?_
      hq_meas := hqFun_meas
      hq_first := fun ω ↦ ?_
      hq_step := fun j hj ω ↦ ?_
      hcond_sample := fun j x ↦ ?_ }
  · -- `hY_meas`
    refine ⟨{seq : Fin (min (j.1 + 1) k) → X |
      (seq ⟨j.1, lt_min (Nat.lt_succ_self j.1) j.2⟩).1 = x}, trivial, ?_⟩
    ext ω
    simp [prefixProj]
  · -- `hq_first`
    refine ⟨fun x hx ↦ by simp [qFun, hx], ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hsum : ∑ x ∈ X, qFun ⟨0, adv.hk1⟩ ω x = ∑ x : X, (adv.qFirst x).toReal := by
        rw [← Finset.sum_coe_sort X]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [qFun, stepDist, x.2]
      rw [hsum, ← ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top _ _)]
      have htsum := adv.qFirst.tsum_coe
      rw [tsum_fintype] at htsum
      rw [htsum, ENNReal.toReal_one]
    · simp only [qFun, hx, ↓reduceDIte, stepDist, uniformDist_of_mem hx]
      exact (adv.hqFirst ⟨x, hx⟩).1
    · simp only [qFun, hx, ↓reduceDIte, stepDist, uniformDist_of_mem hx]
      exact (adv.hqFirst ⟨x, hx⟩).2
  · -- `hq_step`
    have hcenters : centersOfSeq (fun i ↦ (ω i).1) j.1 =
        Finset.univ.image fun i : Fin j.1 ↦ (prefixProj (Nat.le_of_lt j.2) ω i).1 := by
      ext y
      simp only [centersOfSeq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        prefixProj]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, lt_trans i.2 j.2⟩, i.2, rfl⟩
    have hjne : j.1 ≠ 0 := Nat.ne_of_gt hj
    refine ⟨fun x hx ↦ by simp [qFun, hx], ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hsum : ∑ x ∈ X, qFun j ω x =
          ∑ x : X, (adv.stepDist j.1 j.2 (prefixProj (Nat.le_of_lt j.2) ω) x).toReal := by
        rw [← Finset.sum_coe_sort X]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [qFun, x.2]
      rw [hsum, ← ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top _ _)]
      have htsum := (adv.stepDist j.1 j.2 (prefixProj (Nat.le_of_lt j.2) ω)).tsum_coe
      rw [tsum_fintype] at htsum
      rw [htsum, ENNReal.toReal_one]
    · simp only [qFun, hx, ↓reduceDIte, stepDist, hjne, hcenters]
      exact (adv.hqStep j.1 (Nat.succ_le_of_lt hj) j.2 (prefixProj (Nat.le_of_lt j.2) ω) ⟨x, hx⟩).1
    · simp only [qFun, hx, ↓reduceDIte, stepDist, hjne, hcenters]
      exact (adv.hqStep j.1 (Nat.succ_le_of_lt hj) j.2 (prefixProj (Nat.le_of_lt j.2) ω) ⟨x, hx⟩).2
  · -- `hcond_sample`
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq le_top Integrable.of_finite
      (fun _ _ _ ↦ Integrable.of_finite) (fun s hs _ ↦ ?_)
      (hqFun_meas j x).stronglyMeasurable.aestronglyMeasurable
    obtain ⟨t, -, rfl⟩ := hs
    rw [setIntegral_pmf_toMeasure_eq_sum, setIntegral_pmf_toMeasure_eq_sum]
    let t' : Set (Fin j.1 → X) :=
      {hist | (fun i : Fin (min j.1 k) ↦ hist ⟨i.1, lt_of_lt_of_le i.2 (min_le_left _ _)⟩) ∈ t}
    have hmem_iff : ∀ ω : Fin k → X,
        ω ∈ prefixProj (Nat.min_le_right j.1 k) ⁻¹' t ↔
          prefixProj (Nat.le_of_lt j.2) ω ∈ t' := fun ω ↦ Iff.rfl
    have hL : ∑ ω : Fin k → X,
          (if ω ∈ prefixProj (Nat.min_le_right j.1 k) ⁻¹' t
            then (adv.runPMF ω).toReal * qFun j ω x else 0) =
        ∑ hist : Fin j.1 → X,
          (adv.runPrefixPMF j.1 (Nat.le_of_lt j.2) hist).toReal *
            (if hist ∈ t' then
              (if hx : x ∈ X then (adv.stepDist j.1 j.2 hist ⟨x, hx⟩).toReal else 0)
            else 0) := by
      have hmap := adv.map_prefixProj_runPrefixPMF (Nat.le_of_lt j.2) le_rfl
      have hsum_map := Cslib.Probability.PMF.sum_map_mul adv.runPMF
        (prefixProj (Nat.le_of_lt j.2))
        (fun hist ↦ if hist ∈ t' then
          (if hx : x ∈ X then (adv.stepDist j.1 j.2 hist ⟨x, hx⟩).toReal else 0) else 0)
      rw [show adv.runPMF.map (prefixProj (Nat.le_of_lt j.2)) =
        adv.runPrefixPMF j.1 (Nat.le_of_lt j.2) from hmap] at hsum_map
      rw [hsum_map]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [hmem_iff ω]
      by_cases h : prefixProj (Nat.le_of_lt j.2) ω ∈ t'
      · simp [h, qFun]
      · simp [h]
    have hR : ∑ ω : Fin k → X,
          (if ω ∈ prefixProj (Nat.min_le_right j.1 k) ⁻¹' t
            then (adv.runPMF ω).toReal * (if (ω j).1 = x then (1 : ℝ) else 0) else 0) =
        ∑ hist : Fin j.1 → X,
          (adv.runPrefixPMF j.1 (Nat.le_of_lt j.2) hist).toReal *
            (if hist ∈ t' then
              (if hx : x ∈ X then (adv.stepDist j.1 j.2 hist ⟨x, hx⟩).toReal else 0)
            else 0) := by
      have hmap := adv.map_prefixProj_runPrefixPMF (Nat.succ_le_of_lt j.2) le_rfl
      let score : (Fin (j.1 + 1) → X) → ℝ := fun seq ↦
        if prefixProj (Nat.le_succ j.1) seq ∈ t' then
          (if (seq ⟨j.1, Nat.lt_succ_self j.1⟩).1 = x then (1 : ℝ) else 0)
        else 0
      have hsum_map := Cslib.Probability.PMF.sum_map_mul adv.runPMF
        (prefixProj (Nat.succ_le_of_lt j.2)) score
      rw [show adv.runPMF.map (prefixProj (Nat.succ_le_of_lt j.2)) =
        adv.runPrefixPMF (j.1 + 1) (Nat.succ_le_of_lt j.2) from hmap] at hsum_map
      have hleft_eq : ∑ ω : Fin k → X,
            (if ω ∈ prefixProj (Nat.min_le_right j.1 k) ⁻¹' t
              then (adv.runPMF ω).toReal * (if (ω j).1 = x then (1 : ℝ) else 0) else 0) =
          ∑ ω : Fin k → X, (adv.runPMF ω).toReal *
            score (prefixProj (Nat.succ_le_of_lt j.2) ω) := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        have hpp : prefixProj (Nat.le_succ j.1) (prefixProj (Nat.succ_le_of_lt j.2) ω) =
            prefixProj (Nat.le_of_lt j.2) ω := by ext i; rfl
        have hjeq : (prefixProj (Nat.succ_le_of_lt j.2) ω ⟨j.1, Nat.lt_succ_self j.1⟩) = ω j := by
          simp [prefixProj]
        rw [hmem_iff ω]
        simp only [score, hpp, hjeq]
        split_ifs <;> ring
      rw [hleft_eq, ← hsum_map, runPrefixPMF_succ, Cslib.Probability.PMF.sum_bind_mul]
      refine Finset.sum_congr rfl fun hist _ ↦ ?_
      congr 1
      rw [Cslib.Probability.PMF.sum_map_mul]
      have hlast : ∀ a : X, (Fin.snoc hist a : Fin (j.1 + 1) → X) ⟨j.1, Nat.lt_succ_self j.1⟩ = a :=
        fun a ↦ by simpa [Fin.last] using Fin.snoc_last (α := fun _ ↦ X) a hist
      by_cases hht : hist ∈ t'
      · by_cases hx : x ∈ X
        · have h1 : ∑ a : X, (adv.stepDist j.1 j.2 hist a).toReal *
              score (Fin.snoc hist a) =
              (adv.stepDist j.1 j.2 hist ⟨x, hx⟩).toReal := by
            rw [Finset.sum_eq_single ⟨x, hx⟩]
            · simp [score, prefixProj_snoc, hht, hlast]
            · intro a _ hne
              have hval : a.1 ≠ x := fun h ↦ hne (Subtype.ext h)
              simp [score, prefixProj_snoc, hht, hlast, hval]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1]; simp only [hht, hx, ↓reduceIte, ↓reduceDIte]
        · have h0 : ∑ a : X, (adv.stepDist j.1 j.2 hist a).toReal *
              score (Fin.snoc hist a) = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by
              have hval : a.1 ≠ x := fun h ↦ hx (h ▸ a.2)
              simp [score, prefixProj_snoc, hht, hlast, hval]
          rw [h0]; simp only [hht, hx, ↓reduceIte, ↓reduceDIte]
      · have h0 : ∑ a : X, (adv.stepDist j.1 j.2 hist a).toReal *
            score (Fin.snoc hist a) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by simp [score, prefixProj_snoc, hht]
        rw [h0]; simp only [hht, ↓reduceIte]
    rw [hL, hR]

/-- The discrete expectation `adv.expectedCost` equals the Bochner integral of the final
$k$-means cost on `adv.toProcess`. -/
theorem expectedCost_eq_integral (adv : AdaptiveAdversary X k ε) :
    adv.expectedCost =
      ∫ ω, kmeansCost X (adv.toProcess.finalCenters ω) ∂(@PMF.toMeasure _ ⊤ adv.runPMF) := by
  let _ : MeasurableSpace (Fin k → X) := ⊤
  have _ : DiscreteMeasurableSpace (Fin k → X) := ⟨fun _ ↦ trivial⟩
  rw [integral_pmf_toMeasure_eq_sum]
  unfold expectedCost
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  congr 2
  exact (centersOfSeq_eq_univ_image (fun i ↦ (ω i).1)).symm

end AdaptiveAdversary

/-- Exact noiseless $k$-means++ adversary ($\varepsilon = 0$, also valid for any
$0 \le \varepsilon < 1$), serving as a canonical concrete `AdaptiveAdversary`. -/
noncomputable def exactD2Adversary {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (ε : ℝ) (hX : X.Nonempty) (hk1 : 1 ≤ k) (hkk : k ≤ X.card)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) : AdaptiveAdversary X k ε := by
  classical
  have _ : Nonempty X := ⟨⟨hX.choose, hX.choose_spec⟩⟩
  refine
    { hX := hX
      hk1 := hk1
      hkk := hkk
      hε0 := hε0
      hε1 := hε1
      qFirst := Cslib.Probability.PMF.uniformOfFintype X
      qStep := fun j hj1 hjk hist ↦
        PMF.ofFintype (fun x : X ↦ ENNReal.ofReal
          (d2Prob X (Finset.univ.image fun i ↦ (hist i).1) x.1)) ?_
      hqFirst := fun x ↦ ?_
      hqStep := fun j hj1 hjk hist x ↦ ?_ }
  · -- `∑ x : X, ENNReal.ofReal (d2Prob ...) = 1`
    have hne : (Finset.univ.image fun i : Fin j ↦ (hist i).1).Nonempty :=
      ⟨(hist ⟨0, hj1⟩).1, Finset.mem_image.mpr ⟨⟨0, hj1⟩, Finset.mem_univ _, rfl⟩⟩
    have hlt : (Finset.univ.image fun i : Fin j ↦ (hist i).1).card < X.card := by
      calc
        (Finset.univ.image fun i : Fin j ↦ (hist i).1).card ≤ (Finset.univ : Finset (Fin j)).card :=
          Finset.card_image_le
        _ = j := Fintype.card_fin j
        _ < X.card := lt_of_lt_of_le hjk hkk
    have hpos := kmeansCost_pos_of_card_lt hne hlt
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ d2Prob_nonneg X _ x.1)]
    have hsum : ∑ x : X, d2Prob X (Finset.univ.image fun i : Fin j ↦ (hist i).1) x.1 = 1 := by
      rw [Finset.sum_coe_sort X (fun x ↦ d2Prob X _ x)]
      exact sum_d2Prob hpos
    rw [hsum, ENNReal.ofReal_one]
  · -- `hqFirst`
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_coe]
    have hnn : 0 ≤ (X.card : ℝ)⁻¹ := by positivity
    constructor <;> nlinarith
  · -- `hqStep`
    simp only [PMF.ofFintype_apply, ENNReal.toReal_ofReal (d2Prob_nonneg X _ x.1)]
    have hnn : 0 ≤ d2Prob X (Finset.univ.image fun i ↦ (hist i).1) x.1 := d2Prob_nonneg X _ x.1
    constructor <;> nlinarith

theorem exactD2Adversary_qFirst {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (ε : ℝ) (hX : X.Nonempty) (hk1 : 1 ≤ k) (hkk : k ≤ X.card)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (x : X) :
    (exactD2Adversary X k ε hX hk1 hkk hε0 hε1).qFirst x = (X.card : ℝ≥0∞)⁻¹ := by
  classical
  have _ : Nonempty X := ⟨⟨hX.choose, hX.choose_spec⟩⟩
  simp [exactD2Adversary, Cslib.Probability.PMF.uniformOfFintype_apply]

theorem exactD2Adversary_qStep_apply {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (ε : ℝ) (hX : X.Nonempty) (hk1 : 1 ≤ k) (hkk : k ≤ X.card)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (j : ℕ) (hj1 : 1 ≤ j) (hjk : j < k)
    (hist : Fin j → X) (x : X) :
    (exactD2Adversary X k ε hX hk1 hkk hε0 hε1).qStep j hj1 hjk hist x =
      ENNReal.ofReal (d2Prob X (Finset.univ.image fun i ↦ (hist i).1) x.1) := by
  classical
  simp [exactD2Adversary, PMF.ofFintype_apply]

end DiscreteAdversary

end Papers.arxiv_2608_02318

end
