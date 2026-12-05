module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Andreis, Luca Avena, Rajat Subhra
   Hazra, Elena Matteini, "Inhomogeneous random graphs: how heavy tails reshape connectivity",
   arXiv:2610.29564, https://arxiv.org/abs/2610.29564v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29564.WeakHubsAndComponents

import PaperLib.Combinatorics.LabeledTree.Cayley
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Detached Components and Giant Component Neighborhood Approximation

This module formalizes the expected isolated-vertex and closed weak-hub counts, the vanishing of
detached connected subgraphs of size $k > (1 - \alpha)^{-1}$, the high-probability inclusion
$\widebar{\mathcal{W}}_\delta \subseteq \mathcal{C}_{\max}$, and the giant-component neighborhood
approximation (Corollary 3.6) for $\mathbb{G}_n(\alpha, \varepsilon)$ in the infinite-mean regime
$\alpha \in (0, 1)$ under $\varepsilon_n^\alpha = \lambda / n$ (and more generally
$n \varepsilon_n^\alpha \to \lambda$), in Lean with standard Lean axioms.

## Main declarations

- **Expected isolated and closed weak-hub counts**:
  `Papers.arxiv_2610_29564.tendsto_expected_isolatedCount_div_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_expected_isolatedCount_div`,
  `Papers.arxiv_2610_29564.tendsto_expected_card_closedWeakHubs_div_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_expected_card_closedWeakHubs_div`.
- **Detached connected subgraphs $X_k$**:
  `Papers.arxiv_2610_29564.detachedConnectedSetCount`,
  `Papers.arxiv_2610_29564.detachedConnectedSetCount_def`,
  `Papers.arxiv_2610_29564.detachedConnectedSetCount_eq_zero_iff`,
  `Papers.arxiv_2610_29564.measurable_detachedConnectedSetCount`,
  `Papers.arxiv_2610_29564.tendsto_expected_detachedConnectedSetCount_zero_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_expected_detachedConnectedSetCount_zero`,
  `Papers.arxiv_2610_29564.tendsto_detachedConnectedSetCount_eq_zero_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_detachedConnectedSetCount_eq_zero`.
- **Connected-subgraph extraction and giant component neighborhood approximation**:
  `Papers.arxiv_2610_29564.exists_finset_card_eq_connected_of_le`,
  `Papers.arxiv_2610_29564.closedWeakHubs_connected_of_nonempty_isClique`,
  `Papers.arxiv_2610_29564.tendsto_closedWeakHubs_subset_largestComponentFinset_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_closedWeakHubs_subset_largestComponentFinset`,
  `Papers.arxiv_2610_29564.tendsto_prob_abs_largestComponent_sub_closedWeakHubs_ge_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_prob_abs_largestComponent_sub_closedWeakHubs_ge`,
  `Papers.arxiv_2610_29564.tendsto_expected_largestComponentCard_div_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_expected_largestComponentCard_div`.

## Source correspondence

`Arxiv_version_FINAL.tex`:
- Section 3.1 (`\label{sec:coredelta_prop}`, lines 1232–1260) and line 1679:
  - Expected counts (lines 1232–1235): `tendsto_expected_isolatedCount_div_of_tendsto`,
    `tendsto_expected_isolatedCount_div`, `tendsto_expected_card_closedWeakHubs_div_of_tendsto`,
    `tendsto_expected_card_closedWeakHubs_div`.
  - Corollary 3.6 (`\label{isolatedornot2}`, lines 1236–1260 & line 1679):
    `tendsto_closedWeakHubs_subset_largestComponentFinset_of_tendsto`,
    `tendsto_closedWeakHubs_subset_largestComponentFinset`,
    `tendsto_prob_abs_largestComponent_sub_closedWeakHubs_ge_of_tendsto`,
    `tendsto_prob_abs_largestComponent_sub_closedWeakHubs_ge`,
    `tendsto_expected_largestComponentCard_div_of_tendsto`,
    `tendsto_expected_largestComponentCard_div`.
- Section 5.1 (`\label{sec:2nd_component}`, eq. `\eqref{X_K}`, lines 1765–1804):
  `detachedConnectedSetCount`, `detachedConnectedSetCount_def`,
  `detachedConnectedSetCount_eq_zero_iff`, `measurable_detachedConnectedSetCount`,
  `tendsto_expected_detachedConnectedSetCount_zero_of_tendsto`,
  `tendsto_expected_detachedConnectedSetCount_zero`,
  `tendsto_detachedConnectedSetCount_eq_zero_of_tendsto`,
  `tendsto_detachedConnectedSetCount_eq_zero`.

## Formalization Notes

None in this module. (For the high-probability inclusion
$\widebar{\mathcal{W}}_\delta \subseteq \mathcal{C}_{\max}$ used in Corollary 3.6, we give a
self-contained proof combining $X_{k_0} = 0$ w.h.p. for $k_0 = \lfloor (1 - \alpha)^{-1} \rfloor
+ 2$ with $|\mathcal{W}_\delta| \ge k_0$ and the clique property of $\mathcal{W}_\delta$ w.h.p.)
-/

@[expose] public section

open Filter MeasureTheory Measure ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Finset ProbabilityTheory Topology

namespace Papers.arxiv_2610_29564

/-! ### 1. Exchangeability and expected isolated / closed weak-hub counts -/

private lemma tendsto_natCast_mul_canonicalEps {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (canonicalEps α lam n) ^ α) atTop (𝓝 lam) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [canonicalEps_rpow_alpha hα hlam hn, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

private lemma eventually_canonicalEps_pos (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ n : ℕ in atTop, 0 < canonicalEps α lam n :=
  Eventually.of_forall fun n ↦ canonicalEps_pos α hlam n

private lemma tendsto_probReal_inter_one {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {A B : ∀ n, Set (Ω n)}
    (hBm : ∀ᶠ n in atTop, MeasurableSet (B n))
    (hA : Tendsto (fun n ↦ (μ n).real (A n)) atTop (𝓝 1))
    (hB : Tendsto (fun n ↦ (μ n).real (B n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (μ n).real (A n ∩ B n)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n ↦ (μ n).real (A n) + (μ n).real (B n) - 1) atTop (𝓝 1) := by
    simpa using (hA.add hB).sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 (tendsto_const_nhds (x := (1 : ℝ))) ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hBm] with n hmb
  have hu := measureReal_union_add_inter (μ := μ n) hmb (s := A n)
  have hle : (μ n).real (A n ∪ B n) ≤ 1 := measureReal_le_one
  linarith

private lemma tendsto_probReal_compl_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {A : ∀ n, Set (Ω n)}
    (hAm : ∀ᶠ n in atTop, MeasurableSet (A n))
    (hA : Tendsto (fun n ↦ (μ n).real (A n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (μ n).real (A n)ᶜ) atTop (𝓝 0) := by
  have h : Tendsto (fun n ↦ 1 - (μ n).real (A n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hA
  refine h.congr' ?_
  filter_upwards [hAm] with n hm
  have hc := measureReal_compl (μ := μ n) hm; rw [probReal_univ] at hc; linarith

private lemma mem_weakHubs_permSample {n : ℕ} {α δ : ℝ} (τ : Equiv.Perm (Fin n))
    (ω : SampleSpace n) (i : Fin n) :
    i ∈ weakHubs n α δ (permSample τ ω) ↔ τ i ∈ weakHubs n α δ ω := by
  simp [mem_weakHubs_iff, permSample_apply]

private lemma mem_closedWeakHubs_permSample {n : ℕ} {α δ : ℝ} (τ : Equiv.Perm (Fin n))
    (ω : SampleSpace n) (i : Fin n) :
    i ∈ closedWeakHubs n α δ (permSample τ ω) ↔ τ i ∈ closedWeakHubs n α δ ω := by
  simp only [mem_closedWeakHubs_iff, permSample_apply, SimpleGraph.comap_adj]
  refine or_congr (mem_weakHubs_permSample τ ω i)
    ⟨fun ⟨j, hj, hadj⟩ ↦ ⟨τ j, (mem_weakHubs_permSample τ ω j).mp hj, hadj⟩,
     fun ⟨j, hj, hadj⟩ ↦ ⟨τ.symm j,
       (mem_weakHubs_permSample τ ω (τ.symm j)).mpr (by simpa using hj), by simpa using hadj⟩⟩

private lemma prob_mem_closedWeakHubs_eq {n : ℕ} (α δ ε : ℝ) (i j : Fin n) :
    (modelLaw n α ε).real {ω | i ∈ closedWeakHubs n α δ ω} =
      (modelLaw n α ε).real {ω | j ∈ closedWeakHubs n α δ ω} := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap i j
  conv_lhs => rw [← map_permSample_modelLaw α ε τ]
  rw [map_measureReal_apply (measurable_permSample τ) (measurableSet_closedWeakHubs_mem n α δ i)]
  congr 1; ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_closedWeakHubs_permSample, τ,
    Equiv.swap_apply_left]

private lemma prob_degreeRV_eq_zero_eq {n : ℕ} (α ε : ℝ) (i j : Fin n) :
    (modelLaw n α ε).real {ω | degreeRV n i ω = 0} =
      (modelLaw n α ε).real {ω | degreeRV n j ω = 0} := by
  have hmap := map_degreeRV_eq (n := n) α ε i j
  rw [show {ω : SampleSpace n | degreeRV n i ω = 0} = degreeRV n i ⁻¹' ({0} : Set ℕ) from rfl,
    show {ω : SampleSpace n | degreeRV n j ω = 0} = degreeRV n j ⁻¹' ({0} : Set ℕ) from rfl,
    ← map_measureReal_apply (measurable_degreeRV n i) (measurableSet_singleton 0),
    ← map_measureReal_apply (measurable_degreeRV n j) (measurableSet_singleton 0), hmap]

private lemma card_filter_eq_sum_indicator {α ι : Type*}
    (s : Finset ι) (P : ι → α → Prop) [∀ i a, Decidable (P i a)] (c : ℝ) (a : α) :
    ((s.filter fun i ↦ P i a).card : ℝ) * c =
      ∑ i ∈ s, {a' : α | P i a'}.indicator (fun _ ↦ c) a := by
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : P i a
  · have hm : a ∈ {a' : α | P i a'} := h; simp [ite_eq_left h, Set.indicator_of_mem hm]
  · have hm : a ∉ {a' : α | P i a'} := h; simp [ite_eq_right h, Set.indicator_of_notMem hm]

private lemma integral_isolatedCount_eq {n : ℕ} (hn : 1 ≤ n) (α ε : ℝ) :
    ∫ ω, (isolatedCount n ω : ℝ) ∂modelLaw n α ε =
      (n : ℝ) * (modelLaw n α ε).real {ω | vertexZero n ω = 0} := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hsum : (fun ω : SampleSpace n ↦ (isolatedCount n ω : ℝ)) = fun ω ↦
      ∑ i : Fin n, (degreeRV n i ⁻¹' ({0} : Set ℕ)).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; rw [isolatedCount_def]
    convert card_filter_eq_sum_indicator Finset.univ (fun i ω' ↦ degreeRV n i ω' = 0) 1 ω using 1
    · rw [mul_one]
    · rfl
  rw [hsum, integral_finsetSum _ fun i _ ↦
    (integrable_const (1 : ℝ)).indicator
      ((measurableSet_singleton 0).preimage (measurable_degreeRV n i))]
  have hterm : ∀ i : Fin n,
      ∫ ω, (degreeRV n i ⁻¹' ({0} : Set ℕ)).indicator (fun _ ↦ (1 : ℝ)) ω ∂modelLaw n α ε =
        (modelLaw n α ε).real {ω | vertexZero n ω = 0} := fun i ↦ by
    rw [integral_indicator_const _ ((measurableSet_singleton 0).preimage (measurable_degreeRV n i)),
      smul_eq_mul, mul_one]
    exact (prob_degreeRV_eq_zero_eq α ε i i₀).trans
      (congrArg (modelLaw n α ε).real (Set.ext fun ω ↦ by simp [i₀, vertexZero_eq_of_pos hn]))
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma integral_card_closedWeakHubs_eq {n : ℕ} (hn : 1 ≤ n) (α δ ε : ℝ) :
    ∫ ω, ((closedWeakHubs n α δ ω).card : ℝ) ∂modelLaw n α ε =
      (n : ℝ) * (modelLaw n α ε).real
        {ω | ∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω} := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  have hsum : (fun ω : SampleSpace n ↦ ((closedWeakHubs n α δ ω).card : ℝ)) =
      fun ω ↦ ∑ i : Fin n, ({ω' : SampleSpace n | i ∈ closedWeakHubs n α δ ω'}).indicator
        (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    have h := card_filter_eq_sum_indicator Finset.univ
      (fun i ω' ↦ i ∈ closedWeakHubs n α δ ω') (1 : ℝ) ω
    rw [mul_one, show Finset.univ.filter (fun i : Fin n ↦ i ∈ closedWeakHubs n α δ ω) =
        closedWeakHubs n α δ ω by ext i; simp] at h
    exact h
  rw [hsum, integral_finsetSum _ fun i _ ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_closedWeakHubs_mem n α δ i)]
  have hterm : ∀ i : Fin n,
      ∫ ω, ({ω' : SampleSpace n | i ∈ closedWeakHubs n α δ ω'}).indicator
          (fun _ ↦ (1 : ℝ)) ω ∂modelLaw n α ε =
        (modelLaw n α ε).real
          {ω | ∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω} := fun i ↦ by
    rw [integral_indicator_const _ (measurableSet_closedWeakHubs_mem n α δ i), smul_eq_mul, mul_one,
      prob_mem_closedWeakHubs_eq α δ ε i i₀]
    exact congrArg (modelLaw n α ε).real (Set.ext fun ω ↦ by simp [i₀, hn])
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- For $\alpha \in (0, 1)$, $\lambda > 0$, and $n \varepsilon_n^\alpha \to \lambda$ with
$\varepsilon_n > 0$ eventually, $\mathbb{E}[\mathcal{I}] / n \to \xi_\lambda$. -/
theorem tendsto_expected_isolatedCount_div_of_tendsto {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ ↦
        (∫ ω, (isolatedCount n ω : ℝ) ∂modelLaw n α (ε n)) / (n : ℝ))
      atTop (𝓝 (xiConst α lam)) := by
  refine (tendsto_vertexZero_eq_zero_of_tendsto hα₀ hα₁ hlam hε_pos hε_lim).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [integral_isolatedCount_eq hn α (ε n),
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- Under canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$ with $\alpha \in (0, 1)$
and $\lambda > 0$, $\mathbb{E}[\mathcal{I}] / n \to \xi_\lambda$. -/
theorem tendsto_expected_isolatedCount_div {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦
        (∫ ω, (isolatedCount n ω : ℝ) ∂modelLaw n α (canonicalEps α lam n)) / (n : ℝ))
      atTop (𝓝 (xiConst α lam)) :=
  tendsto_expected_isolatedCount_div_of_tendsto hα₀ hα₁ hlam (eventually_canonicalEps_pos α hlam)
    (tendsto_natCast_mul_canonicalEps hα₀ hlam)

/-- For $\alpha \in (0, 1)$, $\delta \in (0, 1/2)$, $\lambda > 0$, and
$n \varepsilon_n^\alpha \to \lambda$ with $\varepsilon_n > 0$ eventually,
$\mathbb{E}[|\widebar{\mathcal{W}}_\delta|] / n \to 1 - \xi_\lambda$. -/
theorem tendsto_expected_card_closedWeakHubs_div_of_tendsto {α δ lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ ↦
        (∫ ω, ((closedWeakHubs n α δ ω).card : ℝ) ∂modelLaw n α (ε n)) / (n : ℝ))
      atTop (𝓝 (1 - xiConst α lam)) := by
  refine (tendsto_zero_mem_closedWeakHubs_of_tendsto hα₀ hα₁ hδ₀ hδ₁ hlam hε_pos hε_lim).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [integral_card_closedWeakHubs_eq hn α δ (ε n),
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- Under canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$ with $\alpha \in (0, 1)$,
$\delta \in (0, 1/2)$, and $\lambda > 0$,
$\mathbb{E}[|\widebar{\mathcal{W}}_\delta|] / n \to 1 - \xi_\lambda$. -/
theorem tendsto_expected_card_closedWeakHubs_div {α δ lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦
        (∫ ω, ((closedWeakHubs n α δ ω).card : ℝ)
          ∂modelLaw n α (canonicalEps α lam n)) / (n : ℝ))
      atTop (𝓝 (1 - xiConst α lam)) :=
  tendsto_expected_card_closedWeakHubs_div_of_tendsto hα₀ hα₁ hδ₀ hδ₁ hlam
    (eventually_canonicalEps_pos α hlam) (tendsto_natCast_mul_canonicalEps hα₀ hlam)

/-! ### 2. Detached connected subgraphs $X_k$ -/

/-- Number $X_k$ of vertex sets $S \subseteq \mathrm{Fin}\,n$ of cardinality $k$ whose induced
subgraph $G[S]$ is connected and which are disjoint from $\widebar{\mathcal{W}}_\delta$. -/
noncomputable def detachedConnectedSetCount (n : ℕ) (α δ : ℝ) (k : ℕ) (ω : SampleSpace n) : ℕ :=
  let _ := Classical.decPred (fun S : Finset (Fin n) ↦
    (ω.2.induce (S : Set (Fin n))).Connected ∧ Disjoint S (closedWeakHubs n α δ ω))
  (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S : Finset (Fin n) ↦
    (ω.2.induce (S : Set (Fin n))).Connected ∧ Disjoint S (closedWeakHubs n α δ ω))).card

/-- Definitional unfolding of `detachedConnectedSetCount`. -/
theorem detachedConnectedSetCount_def (n : ℕ) (α δ : ℝ) (k : ℕ) (ω : SampleSpace n) :
    detachedConnectedSetCount n α δ k ω =
      let _ := Classical.decPred (fun S : Finset (Fin n) ↦
        (ω.2.induce (S : Set (Fin n))).Connected ∧ Disjoint S (closedWeakHubs n α δ ω))
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S : Finset (Fin n) ↦
        (ω.2.induce (S : Set (Fin n))).Connected ∧ Disjoint S (closedWeakHubs n α δ ω))).card :=
  rfl

/-- Characterization of `detachedConnectedSetCount n α δ k ω = 0`: no $k$-element subset $S$
disjoint from $\widebar{\mathcal{W}}_\delta$ induces a connected subgraph. -/
theorem detachedConnectedSetCount_eq_zero_iff {n : ℕ} {α δ : ℝ} {k : ℕ} {ω : SampleSpace n} :
    detachedConnectedSetCount n α δ k ω = 0 ↔
      ∀ S : Finset (Fin n), S.card = k → (ω.2.induce (S : Set (Fin n))).Connected →
        ¬ Disjoint S (closedWeakHubs n α δ ω) := by
  rw [detachedConnectedSetCount_def, Finset.card_eq_zero, Finset.ext_iff]
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Finset.notMem_empty, iff_false, not_and]

private lemma measurableSet_detached_set (n : ℕ) (α δ : ℝ) (S : Finset (Fin n)) :
    MeasurableSet {ω : SampleSpace n |
      (ω.2.induce (S : Set (Fin n))).Connected ∧ Disjoint S (closedWeakHubs n α δ ω)} := by
  have hm_conn : MeasurableSet {ω : SampleSpace n | (ω.2.induce (S : Set (Fin n))).Connected} :=
    (Set.toFinite {G : SimpleGraph (Fin n) | (G.induce (S : Set (Fin n))).Connected}).measurableSet
      |>.preimage measurable_snd
  have hm_disj : MeasurableSet {ω : SampleSpace n | Disjoint S (closedWeakHubs n α δ ω)} := by
    rw [show {ω : SampleSpace n | Disjoint S (closedWeakHubs n α δ ω)} =
        ⋂ i ∈ (S : Set (Fin n)), ({ω | i ∈ closedWeakHubs n α δ ω})ᶜ by
      ext ω; simp [Finset.disjoint_left]]
    exact MeasurableSet.biInter S.countable_toSet fun i _ ↦
      (measurableSet_closedWeakHubs_mem n α δ i).compl
  exact hm_conn.inter hm_disj

/-- Measurability of `detachedConnectedSetCount n α δ k` on `SampleSpace n`. -/
@[fun_prop]
theorem measurable_detachedConnectedSetCount (n : ℕ) (α δ : ℝ) (k : ℕ) :
    Measurable (detachedConnectedSetCount n α δ k) := by
  classical
  have hEq : detachedConnectedSetCount n α δ k = fun ω ↦
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ({ω' : SampleSpace n |
          (ω'.2.induce (S : Set (Fin n))).Connected ∧
            Disjoint S (closedWeakHubs n α δ ω')}).indicator
          (fun _ ↦ (1 : ℕ)) ω := by
    ext ω; rw [detachedConnectedSetCount_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases h : (ω.2.induce (S : Set (Fin n))).Connected ∧ Disjoint S (closedWeakHubs n α δ ω)
    · have hm : ω ∈ {ω' : SampleSpace n |
        (ω'.2.induce (S : Set (Fin n))).Connected ∧ Disjoint S (closedWeakHubs n α δ ω')} := h
      rw [ite_eq_left h, Set.indicator_of_mem hm]
    · have hm : ω ∉ {ω' : SampleSpace n |
        (ω'.2.induce (S : Set (Fin n))).Connected ∧ Disjoint S (closedWeakHubs n α δ ω')} := h
      rw [ite_eq_right h, Set.indicator_of_notMem hm]
  rw [hEq]
  exact Finset.measurable_sum _ fun S _ ↦
    (measurable_const (a := (1 : ℕ))).indicator (measurableSet_detached_set n α δ S)

private lemma perm_map_finset_eq {n : ℕ} (S T : Finset (Fin n)) (hcard : S.card = T.card) :
    ∃ τ : Equiv.Perm (Fin n), S.map τ.toEmbedding = T := by
  classical
  have e1 : {x : Fin n // x ∈ S} ≃ {x : Fin n // x ∈ T} :=
    Fintype.equivOfCardEq (by simp [hcard])
  have e2 : {x : Fin n // x ∉ S} ≃ {x : Fin n // x ∉ T} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hcard])
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨τ, ?_⟩
  ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦
    ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, by simp [τ, (e1.symm ⟨y, hy⟩).2]⟩⟩
  subst hxy; simp [τ, hx]

private lemma prob_detached_set_eq_of_card_eq {n : ℕ} (α δ ε : ℝ) {S T : Finset (Fin n)}
    (hcard : S.card = T.card) :
    (modelLaw n α ε).real {ω |
        (ω.2.induce (S : Set (Fin n))).Connected ∧ Disjoint S (closedWeakHubs n α δ ω)} =
      (modelLaw n α ε).real {ω |
        (ω.2.induce (T : Set (Fin n))).Connected ∧ Disjoint T (closedWeakHubs n α δ ω)} := by
  obtain ⟨τ, hτ⟩ := perm_map_finset_eq S T hcard
  conv_lhs => rw [← map_permSample_modelLaw α ε τ]
  rw [map_measureReal_apply (measurable_permSample τ) (measurableSet_detached_set n α δ S)]
  congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have himg : ∀ x : Fin n, x ∈ S ↔ τ x ∈ T := fun x ↦ by rw [← hτ, Finset.mem_map]; simp
  refine and_congr ?_ ?_
  · let iso : (SimpleGraph.comap τ ω.2).induce (S : Set (Fin n)) ≃g
        ω.2.induce (T : Set (Fin n)) :=
      { toFun := fun x ↦ ⟨τ x.1, (himg x.1).mp x.2⟩
        invFun := fun y ↦ ⟨τ.symm y.1, (himg (τ.symm y.1)).mpr (by simp)⟩
        left_inv := fun x ↦ Subtype.ext (τ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (τ.apply_symm_apply y.1)
        map_rel_iff' := Iff.rfl }
    exact ⟨fun h ↦ iso.connected_iff.mp h, fun h ↦ iso.connected_iff.mpr h⟩
  · simp only [Finset.disjoint_left, mem_closedWeakHubs_permSample]
    exact ⟨fun h y hy ↦ by simpa using h ((himg (τ.symm y)).mpr (by simpa using hy)),
      fun h x hx ↦ h ((himg x).mp hx)⟩

private lemma card_finset_lt_eq {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
  simpa using Finset.card_bij (s := Finset.univ.filter fun i : Fin n ↦ i.1 < k)
    (t := (Finset.univ : Finset (Fin k)))
    (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)

private lemma integral_detachedConnectedSetCount_eq {n k : ℕ} (hk : k ≤ n) (α δ ε : ℝ) :
    ∫ ω, (detachedConnectedSetCount n α δ k ω : ℝ) ∂modelLaw n α ε =
      (n.choose k : ℝ) * (modelLaw n α ε).real {ω |
        (ω.2.induce
          ((Finset.univ.filter fun i : Fin n ↦ i.1 < k : Finset (Fin n)) :
            Set (Fin n))).Connected ∧
          Disjoint (Finset.univ.filter fun i : Fin n ↦ i.1 < k) (closedWeakHubs n α δ ω)} := by
  classical
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k
  have hsum : (fun ω : SampleSpace n ↦ (detachedConnectedSetCount n α δ k ω : ℝ)) =
      fun ω ↦ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ({ω' : SampleSpace n |
          (ω'.2.induce (S : Set (Fin n))).Connected ∧
            Disjoint S (closedWeakHubs n α δ ω')}).indicator
          (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; simpa [detachedConnectedSetCount_def] using
      card_filter_eq_sum_indicator ((Finset.univ : Finset (Fin n)).powersetCard k)
        (fun S ω' ↦ (ω'.2.induce (S : Set (Fin n))).Connected ∧
          Disjoint S (closedWeakHubs n α δ ω')) 1 ω
  rw [hsum, integral_finsetSum _ fun S _ ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_detached_set n α δ S)]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∫ ω, ({ω' : SampleSpace n |
          (ω'.2.induce (S : Set (Fin n))).Connected ∧
            Disjoint S (closedWeakHubs n α δ ω')}).indicator
          (fun _ ↦ (1 : ℝ)) ω ∂modelLaw n α ε =
        (modelLaw n α ε).real {ω |
          (ω.2.induce (S₀ : Set (Fin n))).Connected ∧ Disjoint S₀ (closedWeakHubs n α δ ω)} := by
    intro S hS
    rw [show (fun _ : SampleSpace n ↦ (1 : ℝ)) = (1 : SampleSpace n → ℝ) from rfl,
      integral_indicator_one (measurableSet_detached_set n α δ S)]
    exact prob_detached_set_eq_of_card_eq α δ ε
      ((Finset.mem_powersetCard.mp hS).2.trans (card_finset_lt_eq hk).symm)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private lemma cond_tree_and_no_ext_weakHub_prob {n : ℕ} {α δ ε : ℝ} (hε : 0 ≤ ε)
    (S : Finset (Fin n)) (hSne : S.Nonempty) (w : Fin n → ℝ) (hw : ∀ i : Fin n, 0 ≤ w i)
    (T : SimpleGraph S) (hT : T.IsTree) :
    (graphKernel n ε w).real {G : SimpleGraph (Fin n) |
        T ≤ G.induce (S : Set (Fin n)) ∧ ∀ i ∈ S, i ∉ closedWeakHubs n α δ (w, G)} ≤
      ε ^ (S.card - 1) * (S.sup' hSne w) ^ (2 * (S.card - 1)) *
        if S.sup' hSne w ≤ (n : ℝ) ^ ((1 - δ) / α) then
          ∏ j ∈ Sᶜ, if (n : ℝ) ^ ((1 - δ) / α) < w j then
            1 - (edgeProbUnit ε (S.sup' hSne w) (w j) : ℝ) else 1
        else 0 := by
  classical
  set thr : ℝ := (n : ℝ) ^ ((1 - δ) / α); set wmax : ℝ := S.sup' hSne w
  have hwmax_nn : 0 ≤ wmax := (hw hSne.choose).trans (Finset.le_sup' w hSne.choose_spec)
  obtain ⟨iStar, hiStar_mem, hiStar_eq⟩ := Finset.exists_mem_eq_sup' hSne w
  have hiStar_val : w iStar = wmax := hiStar_eq.symm
  by_cases hle_thr : wmax ≤ thr
  · rw [ite_eq_left hle_thr]
    let emb : Sym2 S → Sym2 (Fin n) := Sym2.map Subtype.val
    let A : Finset (Sym2 (Fin n)) := T.edgeFinset.image emb
    let J : Finset (Fin n) := Sᶜ.filter fun j ↦ thr < w j
    let B : Finset (Sym2 (Fin n)) := J.image fun j ↦ s(iStar, j)
    have hA_nd : ∀ e ∈ A, ¬ e.IsDiag := fun e he ↦ by
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      induction e' using Sym2.ind with | _ a b =>
      exact Sym2.mk_isDiag_iff.not.mpr fun h ↦
        (SimpleGraph.mem_edgeFinset.mp he').ne (Subtype.ext h)
    have hB_nd : ∀ e ∈ B, ¬ e.IsDiag := fun e he ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      exact Sym2.mk_isDiag_iff.not.mpr fun h ↦
        (Finset.mem_compl.mp (Finset.mem_filter.mp hj).1) (h ▸ hiStar_mem)
    have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun e heA heB ↦ by
      obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp heA; obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp heB
      have hj_notS : j ∉ S := Finset.mem_compl.mp (Finset.mem_filter.mp hj).1
      induction e' using Sym2.ind with | _ a b =>
      rcases Sym2.eq_iff.mp (heq : s(iStar, j) = s(a.1, b.1)) with ⟨_, hb⟩ | ⟨_, hb⟩
      · exact hj_notS (hb ▸ b.2)
      · exact hj_notS (hb ▸ a.2)
    have hsub : {G : SimpleGraph (Fin n) |
          T ≤ G.induce (S : Set (Fin n)) ∧ ∀ i ∈ S, i ∉ closedWeakHubs n α δ (w, G)} ⊆
        {G : SimpleGraph (Fin n) | (∀ e ∈ A, e ∈ G.edgeSet) ∧ ∀ e ∈ B, e ∉ G.edgeSet} := by
      intro G ⟨hTG, hno⟩; refine ⟨fun e he ↦ ?_, fun e he hmem ↦ ?_⟩
      · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        induction e' using Sym2.ind with | _ a b => exact hTG (SimpleGraph.mem_edgeFinset.mp he')
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
        exact hno iStar hiStar_mem (mem_closedWeakHubs_iff.mpr
          (Or.inr ⟨j, mem_weakHubs_iff.mpr (Finset.mem_filter.mp hj).2, hmem⟩))
    have hle_cyl : (graphKernel n ε w).real {G : SimpleGraph (Fin n) |
          T ≤ G.induce (S : Set (Fin n)) ∧ ∀ i ∈ S, i ∉ closedWeakHubs n α δ (w, G)} ≤
        (∏ e ∈ A, (sym2EdgeProb (edgeProbUnit ε) (edgeProbUnit_symm ε) w e : ℝ)) *
          ∏ e ∈ B, (1 - (sym2EdgeProb (edgeProbUnit ε) (edgeProbUnit_symm ε) w e : ℝ)) := by
      refine (measureReal_mono (μ := graphKernel n ε w) hsub).trans_eq ?_
      rw [graphKernel_apply, measureReal_def,
        SimpleGraph.inhomogeneousRandomMeasure_cylinder _ hA_nd hB_nd hdisjAB,
        ENNReal.toReal_ofReal (mul_nonneg
          (Finset.prod_nonneg fun e _ ↦ (sym2EdgeProb _ _ w e).2.1)
          (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (sym2EdgeProb _ _ w e).2.2))]
    have hprodA_le : (∏ e ∈ A, (sym2EdgeProb (edgeProbUnit ε) (edgeProbUnit_symm ε) w e : ℝ)) ≤
        ε ^ (S.card - 1) * wmax ^ (2 * (S.card - 1)) := by
      rw [Finset.prod_image fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h]
      have hterm_le : ∀ e' ∈ T.edgeFinset,
          (sym2EdgeProb (edgeProbUnit ε) (edgeProbUnit_symm ε) w (emb e') : ℝ) ≤
            ε * wmax ^ 2 := fun e' _ ↦ by
        induction e' using Sym2.ind with | _ a b =>
        change (edgeProbUnit ε (w a.1) (w b.1) : ℝ) ≤ ε * wmax ^ 2
        rw [coe_edgeProbUnit_of_nonneg hε (hw a.1) (hw b.1)]
        have hmul := mul_le_mul (Finset.le_sup' w a.2) (Finset.le_sup' w b.2) (hw b.1) hwmax_nn
        exact (min_le_left _ _).trans (by nlinarith)
      have hcard_edge : T.edgeFinset.card = S.card - 1 := by
        have h := hT.card_edgeFinset; rw [Fintype.card_coe] at h; omega
      have hprod : (∏ e' ∈ T.edgeFinset,
          (sym2EdgeProb (edgeProbUnit ε) (edgeProbUnit_symm ε) w (emb e') : ℝ)) ≤
          ∏ _e' ∈ T.edgeFinset, (ε * wmax ^ 2) :=
        Finset.prod_le_prod₀ (fun x _ ↦ (sym2EdgeProb _ _ w (emb x)).2.1) hterm_le
      rw [Finset.prod_const, hcard_edge] at hprod
      exact hprod.trans_eq (by rw [mul_pow, ← pow_mul])
    have hinjB : ∀ j₁ ∈ J, ∀ j₂ ∈ J, (s(iStar, j₁) : Sym2 (Fin n)) = s(iStar, j₂) → j₁ = j₂ := by
      intro j₁ hj₁ j₂ _ h
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, hji⟩
      · rfl
      · exact ((Finset.mem_compl.mp (Finset.mem_filter.mp hj₁).1) (hji ▸ hiStar_mem)).elim
    have hprodB_eq :
        (∏ e ∈ B, (1 - (sym2EdgeProb (edgeProbUnit ε) (edgeProbUnit_symm ε) w e : ℝ))) =
        ∏ j ∈ Sᶜ, if thr < w j then 1 - (edgeProbUnit ε wmax (w j) : ℝ) else 1 := by
      rw [Finset.prod_image hinjB]; simp only [sym2EdgeProb_mk, hiStar_val, J, Finset.prod_filter]
    have hprodB_nn : 0 ≤ ∏ j ∈ Sᶜ,
        if thr < w j then 1 - (edgeProbUnit ε wmax (w j) : ℝ) else 1 :=
      Finset.prod_nonneg fun j _ ↦ by
        split_ifs
        · exact sub_nonneg.mpr (edgeProbUnit ε wmax (w j)).2.2
        · exact zero_le_one
    rw [hprodB_eq] at hle_cyl
    exact hle_cyl.trans (mul_le_mul_of_nonneg_right hprodA_le hprodB_nn)
  · rw [ite_eq_right hle_thr, mul_zero]
    have hgt : thr < w iStar := hiStar_val.symm ▸ not_le.mp hle_thr
    have hempty : {G : SimpleGraph (Fin n) |
        T ≤ G.induce (S : Set (Fin n)) ∧ ∀ i ∈ S, i ∉ closedWeakHubs n α δ (w, G)} = ∅ := by
      ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_forall,
        not_not]
      exact fun _ ↦
        ⟨iStar, hiStar_mem, mem_closedWeakHubs_iff.mpr (Or.inl (mem_weakHubs_iff.mpr hgt))⟩
    rw [hempty, measureReal_empty]

private lemma cond_connected_detached_le {n : ℕ} {α δ ε : ℝ} (hε : 0 ≤ ε)
    (S : Finset (Fin n)) (hSne : S.Nonempty) (w : Fin n → ℝ) (hw : ∀ i : Fin n, 0 ≤ w i) :
    (graphKernel n ε w).real (Prod.mk w ⁻¹' {ω : SampleSpace n |
        (ω.2.induce (S : Set (Fin n))).Connected ∧ Disjoint S (closedWeakHubs n α δ ω)}) ≤
      (S.card ^ (S.card - 2) : ℝ) * ε ^ (S.card - 1) * (S.sup' hSne w) ^ (2 * (S.card - 1)) *
        if S.sup' hSne w ≤ (n : ℝ) ^ ((1 - δ) / α) then
          ∏ j ∈ Sᶜ, if (n : ℝ) ^ ((1 - δ) / α) < w j then
            1 - (edgeProbUnit ε (S.sup' hSne w) (w j) : ℝ) else 1
        else 0 := by
  classical
  let Trees : Finset (SimpleGraph S) := Finset.univ.filter SimpleGraph.IsTree
  have hsub : Prod.mk w ⁻¹' {ω : SampleSpace n |
        (ω.2.induce (S : Set (Fin n))).Connected ∧ Disjoint S (closedWeakHubs n α δ ω)} ⊆
      ⋃ T ∈ Trees, {G : SimpleGraph (Fin n) |
        T ≤ G.induce (S : Set (Fin n)) ∧ ∀ i ∈ S, i ∉ closedWeakHubs n α δ (w, G)} := by
    intro G ⟨hconn, hdisj⟩; obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)
      ⟨hTG, fun i hi ↦ Finset.disjoint_left.mp hdisj hi⟩
  have hcard_trees : Trees.card = S.card ^ (S.card - 2) := by
    have _ : Nonempty S := hSne.coe_sort
    have hnc := SimpleGraph.ncard_setOf_isTree S
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hnc
    rw [← Set.ncard_coe_finset, show (Trees : Set (SimpleGraph S)) = {T | T.IsTree} by
      ext T; simp [Trees], hnc]
  have hle := (measureReal_mono (μ := graphKernel n ε w) hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le Trees _).trans (Finset.sum_le_sum fun T hT ↦
      cond_tree_and_no_ext_weakHub_prob hε S hSne w hw T (Finset.mem_filter.mp hT).2))
  refine hle.trans_eq ?_; rw [Finset.sum_const, hcard_trees, nsmul_eq_mul]; push_cast; ring

private lemma integrable_edgeProbUnit_paretoLaw (α ε w : ℝ) :
    Integrable (fun y : ℝ ↦ (edgeProbUnit ε w y : ℝ)) (paretoLaw α) :=
  Integrable.mono' (integrable_const (1 : ℝ))
    ((measurable_subtype_coe.comp ((measurable_uncurry_edgeProbUnit ε).comp
      ((measurable_const (a := w)).prodMk measurable_id))).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (edgeProbUnit ε w y).2.1]; exact (edgeProbUnit ε w y).2.2)

private lemma tail_edgeProbUnit_lower_bound {α δ lam : ℝ}
    (hα₀ : 0 < α) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℝ, 1 ≤ w → w ≤ (n : ℝ) ^ ((1 - δ) / α) →
      min ((lam / 2) * w ^ α / (n : ℝ)) ((n : ℝ) ^ (δ - 1)) ≤
        ∫ y in Ioi ((n : ℝ) ^ ((1 - δ) / α)), (edgeProbUnit (ε n) w y : ℝ) ∂paretoLaw α := by
  filter_upwards [eventually_ge_atTop 2, hε_pos,
    hε_lim.eventually (Ioi_mem_nhds (half_lt_self hlam))] with n hn hpos hgt_half w hw1 _
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_one
  have hw_pos : 0 < w := zero_lt_one.trans_le hw1
  set a : ℝ := (n : ℝ) ^ ((1 - δ) / α); set b : ℝ := max a (1 / (ε n * w))
  have hb_ge1 : 1 ≤ b :=
    (Real.one_le_rpow hn_one (div_nonneg (by linarith) hα₀.le)).trans (le_max_left _ _)
  have hmono : (∫ y in Ioi b, (edgeProbUnit (ε n) w y : ℝ) ∂paretoLaw α) ≤
      ∫ y in Ioi a, (edgeProbUnit (ε n) w y : ℝ) ∂paretoLaw α :=
    setIntegral_mono_set (integrable_edgeProbUnit_paretoLaw α (ε n) w).integrableOn
      (ae_of_all _ fun y ↦ (edgeProbUnit (ε n) w y).2.1)
      (Eventually.of_forall (Ioi_subset_Ioi (le_max_left _ _)))
  have hval : ∫ y in Ioi b, (edgeProbUnit (ε n) w y : ℝ) ∂paretoLaw α = b ^ (-α) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
      have hew_pos : 0 < ε n * w := mul_pos hpos hw_pos
      have h1_le : 1 ≤ ε n * w * y := (mul_one_div_cancel hew_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hy.le) hew_pos.le)
      exact (coe_edgeProbUnit_of_nonneg hpos.le hw_pos.le
        ((zero_lt_one.trans_le hb_ge1).trans hy).le).trans (min_eq_right h1_le),
      setIntegral_const, smul_eq_mul, mul_one, paretoLaw_real_Ioi hα₀ hb_ge1]
  refine (?_ : min ((lam / 2) * w ^ α / (n : ℝ)) ((n : ℝ) ^ (δ - 1)) ≤ b ^ (-α)).trans
    (hval ▸ hmono)
  by_cases hcase : a ≤ 1 / (ε n * w)
  · refine (min_le_left _ _).trans ?_
    rw [show b = 1 / (ε n * w) from max_eq_right hcase, one_div,
      Real.inv_rpow (mul_pos hpos hw_pos).le, ← Real.rpow_neg (mul_pos hpos hw_pos).le,
      neg_neg, Real.mul_rpow hpos.le hw_pos.le]
    have hmul := mul_lt_mul_of_pos_right hgt_half (Real.rpow_pos_of_pos hw_pos α)
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
  · refine (min_le_right _ _).trans_eq ?_
    rw [show b = a from max_eq_left (not_le.mp hcase).le]
    dsimp only [a]; rw [← Real.rpow_mul hn_pos.le]; congr 1; field_simp [hα₀.ne']; ring

private lemma rpow_mul_exp_neg_rpow_le {p α c : ℝ} (hp : 0 ≤ p) (hα : 0 < α) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → x ^ p * Real.exp (-c * x ^ α) ≤ C := by
  let r : ℕ := ⌈p / α⌉₊
  have hr : p ≤ (r : ℝ) * α := (div_le_iff₀ hα).mp (Nat.le_ceil _)
  refine ⟨1 + (c⁻¹) ^ r * (r.factorial : ℝ), by positivity, fun x hx ↦ ?_⟩
  by_cases hx1 : x ≤ 1
  · have h1 := mul_le_mul (Real.rpow_le_one hx hx1 hp)
      (Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg hx α] : -c * x ^ α ≤ 0))
      (Real.exp_pos _).le zero_le_one
    linarith [(by positivity : 0 ≤ (c⁻¹) ^ r * (r.factorial : ℝ))]
  · have hpow_le : x ^ p ≤ (x ^ α) ^ r := by
      calc x ^ p ≤ x ^ (α * (r : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (not_le.mp hx1).le (by linarith [mul_comm (r : ℝ) α])
        _ = (x ^ α) ^ r := by rw [Real.rpow_mul hx α (r : ℝ), Real.rpow_natCast]
    have htaylor := Real.pow_div_factorial_le_exp (c * x ^ α)
      (mul_nonneg hc.le (Real.rpow_nonneg hx α)) r
    have hexp_mul : (c * x ^ α) ^ r * Real.exp (-c * x ^ α) ≤ (r.factorial : ℝ) := by
      rw [show -c * x ^ α = -(c * x ^ α) by ring, Real.exp_neg]
      have h1 := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r))).mp htaylor)
        (inv_nonneg.mpr (Real.exp_pos (c * x ^ α)).le)
      rwa [mul_comm (Real.exp _), mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one] at h1
    have hxpow_eq : (x ^ α) ^ r = (c⁻¹) ^ r * (c * x ^ α) ^ r := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
    calc x ^ p * Real.exp (-c * x ^ α)
        ≤ (c⁻¹) ^ r * ((c * x ^ α) ^ r * Real.exp (-c * x ^ α)) := by
          rw [← mul_assoc, ← hxpow_eq]; exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ ≤ 1 + (c⁻¹) ^ r * (r.factorial : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left hexp_mul (pow_nonneg (inv_nonneg.mpr hc.le) r)]

private lemma tendsto_rpow_mul_exp_neg_half_rpow_zero {p δ : ℝ} (hp : 0 ≤ p) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ δ)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := rpow_mul_exp_neg_rpow_le (p := p + 1) (α := δ) (c := 1 / 2)
    (by linarith) hδ (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C)
    (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) p)
      (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (n : ℝ) ^ p = (n : ℝ) ^ (p + 1) * (n : ℝ)⁻¹ := by
    rw [Real.rpow_add hn_pos, Real.rpow_one, mul_assoc, mul_inv_cancel₀ hn_pos.ne', mul_one]
  rw [h1, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hC (n : ℝ) hn_pos.le) (inv_nonneg.mpr hn_pos.le)

private lemma prob_first_k_detached_le {α δ lam : ℝ}
    (hα₀ : 0 < α) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam))
    {k : ℕ} (hk1 : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (modelLaw n α (ε n)).real {ω : SampleSpace n |
        (ω.2.induce
          ((Finset.univ.filter fun i : Fin n ↦ i.1 < k : Finset (Fin n)) : Set (Fin n))).Connected ∧
          Disjoint (Finset.univ.filter fun i : Fin n ↦ i.1 < k) (closedWeakHubs n α δ ω)} ≤
        C * (k ^ (k - 2) : ℝ) * (ε n) ^ (k - 1) := by
  obtain ⟨C₁, _, hC₁⟩ := rpow_mul_exp_neg_rpow_le (p := (2 * (k - 1) : ℕ)) (α := α)
    (c := lam / 4) (Nat.cast_nonneg _) hα₀ (by positivity)
  have hlim2 := tendsto_rpow_mul_exp_neg_half_rpow_zero
    (p := ((1 - δ) / α) * ((2 * (k - 1) : ℕ) : ℝ))
    (mul_nonneg (div_nonneg (by linarith) hα₀.le) (Nat.cast_nonneg _)) hδ₀
  refine ⟨C₁ + 1, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * k), hε_pos,
    tail_edgeProbUnit_lower_bound hα₀ hδ₁ hlam hε_pos hε_lim,
    hlim2.eventually (Iio_mem_nhds zero_lt_one)] with n hn hpos htail hterm2_lt
  have hk_le_n : k ≤ n := by omega
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_one
  set a : ℝ := (n : ℝ) ^ ((1 - δ) / α)
  have ha1 : 1 ≤ a := Real.one_le_rpow hn_one (div_nonneg (by linarith) hα₀.le)
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k
  have hS₀_card : S₀.card = k := card_finset_lt_eq hk_le_n
  have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
  let pPred : Fin n → Prop := fun j ↦ j ∈ S₀
  have hSub_card : Fintype.card (Subtype pPred) = k := by rw [Fintype.card_coe]; exact hS₀_card
  have hSub_ne : (Finset.univ : Finset (Subtype pPred)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  have hCompl_card : Fintype.card {j : Fin n // ¬ pPred j} = n - k := by
    have h := Fintype.card_subtype_compl pPred; rw [Fintype.card_fin, hSub_card] at h; exact h
  let wmaxOf : (Subtype pPred → ℝ) → ℝ :=
    fun u ↦ (Finset.univ : Finset (Subtype pPred)).sup' hSub_ne u
  let G : (Subtype pPred → ℝ) × ({j : Fin n // ¬ pPred j} → ℝ) → ℝ := fun uv ↦
    (k ^ (k - 2) : ℝ) * (ε n) ^ (k - 1) * (wmaxOf uv.1) ^ (2 * (k - 1)) *
      if 1 ≤ wmaxOf uv.1 ∧ wmaxOf uv.1 ≤ a then
        ∏ j : {j : Fin n // ¬ pPred j},
          if a < uv.2 j then 1 - (edgeProbUnit (ε n) (wmaxOf uv.1) (uv.2 j) : ℝ) else 1
      else 0
  let eSub := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) pPred).symm
  have hmp := (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ paretoLaw α) pPred).symm
  have hm_wmax : Measurable wmaxOf := by
    have heq : wmaxOf = (Finset.univ : Finset (Subtype pPred)).sup' hSub_ne (fun j u ↦ u j) := by
      ext u; simp [wmaxOf, Finset.sup'_apply]
    rw [heq]
    exact Finset.measurable_sup' hSub_ne fun j _ ↦ measurable_pi_apply j
  have hm_G : Measurable G := by
    have h1 : Measurable (fun uv : (Subtype pPred → ℝ) × ({j : Fin n // ¬ pPred j} → ℝ) ↦
        wmaxOf uv.1) :=
      hm_wmax.comp measurable_fst
    exact (measurable_const.mul (h1.pow_const _)).mul
      (Measurable.ite ((measurableSet_le measurable_const h1).inter
        (measurableSet_le h1 measurable_const))
        (Finset.measurable_prod _ fun j _ ↦ Measurable.ite
          (measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_snd))
          (measurable_const.sub (measurable_subtype_coe.comp
            ((measurable_uncurry_edgeProbUnit (ε n)).comp
              (h1.prodMk ((measurable_pi_apply j).comp measurable_snd)))))
          measurable_const) measurable_const)
  have hint_G : Integrable G
      ((Measure.pi fun _ : Subtype pPred ↦ paretoLaw α).prod
        (Measure.pi fun _ : {j : Fin n // ¬ pPred j} ↦ paretoLaw α)) := by
    have ha_nn : 0 ≤ a := zero_le_one.trans ha1
    refine Integrable.mono'
      (integrable_const ((k ^ (k - 2) : ℝ) * (ε n) ^ (k - 1) * a ^ (2 * (k - 1))))
      hm_G.aestronglyMeasurable (ae_of_all _ fun uv ↦ ?_)
    dsimp only [G]; split_ifs with hcond
    · have hw_nn : 0 ≤ wmaxOf uv.1 := zero_le_one.trans hcond.1
      have hprod_nn : 0 ≤ ∏ j : {j : Fin n // ¬ pPred j},
          (if a < uv.2 j then 1 - (edgeProbUnit (ε n) (wmaxOf uv.1) (uv.2 j) : ℝ) else 1) :=
        Finset.prod_nonneg fun j _ ↦ by
          split_ifs
          · exact sub_nonneg.mpr (edgeProbUnit (ε n) (wmaxOf uv.1) (uv.2 j)).2.2
          · exact zero_le_one
      have hprod_le : (∏ j : {j : Fin n // ¬ pPred j},
          (if a < uv.2 j then 1 - (edgeProbUnit (ε n) (wmaxOf uv.1) (uv.2 j) : ℝ) else 1)) ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ ↦ by
          split_ifs
          · exact sub_nonneg.mpr (edgeProbUnit (ε n) (wmaxOf uv.1) (uv.2 j)).2.2
          · exact zero_le_one) (fun j _ ↦ by
          split_ifs
          · exact sub_le_self 1 (edgeProbUnit (ε n) (wmaxOf uv.1) (uv.2 j)).2.1
          · exact le_rfl)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hprod_nn)]
      refine (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans ?_
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hw_nn hcond.2 (2 * (k - 1))) (by positivity)
    · rw [mul_zero, norm_zero]; positivity
  have hint_Ge : Integrable (G ∘ eSub.symm) (weightLaw n α) := by
    rw [weightLaw_def]; refine (hmp.integrable_comp_emb eSub.measurableEmbedding).mp ?_
    convert hint_G.congr (ae_of_all _ fun uv ↦ ?_)
    change G uv = (G ∘ eSub.symm) (eSub uv); rw [Function.comp_apply, eSub.symm_apply_apply]
  rw [measureReal_modelLaw_eq_integral n α (ε n) (measurableSet_detached_set n α δ S₀)]
  have hle_int :
      (∫ w, (graphKernel n (ε n) w).real (Prod.mk w ⁻¹' {ω : SampleSpace n |
          (ω.2.induce (S₀ : Set (Fin n))).Connected ∧ Disjoint S₀ (closedWeakHubs n α δ ω)})
        ∂weightLaw n α) ≤
      ∫ w, (G ∘ eSub.symm) w ∂weightLaw n α := by
    refine integral_mono_ae (Integrable.mono' (integrable_const (1 : ℝ))
      (ENNReal.measurable_toReal.comp (Kernel.measurable_kernel_prodMk_left
        (measurableSet_detached_set n α δ S₀))).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)) hint_Ge ?_
    filter_upwards [ae_forall_one_le_weightLaw n α] with w hw1
    refine (cond_connected_detached_le hpos.le S₀ hS₀_ne w
      (fun i ↦ zero_le_one.trans (hw1 i))).trans_eq ?_
    have hw_sub : ∀ j : Subtype pPred, (eSub.symm w).1 j = w j.1 := fun j ↦ by
      simp [eSub, MeasurableEquiv.piEquivPiSubtypeProd]
    have hsup_eq : S₀.sup' hS₀_ne w = wmaxOf (eSub.symm w).1 := le_antisymm
      (Finset.sup'_le _ _ fun i hi ↦
        (hw_sub ⟨i, hi⟩).symm.le.trans (Finset.le_sup' (eSub.symm w).1 (Finset.mem_univ ⟨i, hi⟩)))
      (Finset.sup'_le _ _ fun j _ ↦ (hw_sub j).le.trans (Finset.le_sup' w j.2))
    have h1_wmax : 1 ≤ wmaxOf (eSub.symm w).1 :=
      hsup_eq ▸ (hw1 hS₀_ne.choose).trans (Finset.le_sup' w hS₀_ne.choose_spec)
    dsimp only [Function.comp_apply, G]; rw [hS₀_card, hsup_eq]; congr 1
    by_cases hle : wmaxOf (eSub.symm w).1 ≤ a
    · rw [ite_eq_left hle, ite_eq_left ⟨h1_wmax, hle⟩]
      exact Finset.prod_bij (fun j hj ↦ ⟨j, Finset.mem_compl.mp hj⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        (fun j _ ↦ ⟨j.1, Finset.mem_compl.mpr j.2, rfl⟩) fun _ _ ↦ rfl
    · rw [ite_eq_right hle, ite_eq_right (fun hc ↦ hle hc.2)]
  have heq_fub : ∫ w, (G ∘ eSub.symm) w ∂weightLaw n α =
      ∫ u, (∫ v, G (u, v) ∂Measure.pi fun _ : {j : Fin n // ¬ pPred j} ↦ paretoLaw α)
        ∂Measure.pi fun _ : Subtype pPred ↦ paretoLaw α := by
    rw [weightLaw_def, ← hmp.integral_comp']
    have hcomp : (fun uv : (Subtype pPred → ℝ) × ({j : Fin n // ¬ pPred j} → ℝ) ↦
        (G ∘ eSub.symm) (eSub uv)) = G := funext fun uv ↦ by
      rw [Function.comp_apply, eSub.symm_apply_apply]
    change ∫ uv, (G ∘ eSub.symm) (eSub uv) ∂_ = _; rw [hcomp]; convert integral_prod G hint_G
  have hinner_ae : ∀ᵐ u ∂Measure.pi (fun _ : Subtype pPred ↦ paretoLaw α),
      (∫ v, G (u, v) ∂Measure.pi fun _ : {j : Fin n // ¬ pPred j} ↦ paretoLaw α) ≤
        (k ^ (k - 2) : ℝ) * (ε n) ^ (k - 1) * (C₁ + 1) := by
    have hae_u : ∀ᵐ u ∂Measure.pi (fun _ : Subtype pPred ↦ paretoLaw α),
        ∀ j : Subtype pPred, 1 ≤ u j :=
      eventually_all.mpr fun j ↦
        (quasiMeasurePreserving_eval (fun _ ↦ paretoLaw α) j).ae (ae_one_le_paretoLaw α)
    filter_upwards [hae_u] with u hu1
    have hwmax1 : 1 ≤ wmaxOf u := (hu1 hSub_ne.choose).trans (Finset.le_sup' u hSub_ne.choose_spec)
    have hwmax_pos : 0 < wmaxOf u := zero_lt_one.trans_le hwmax1
    by_cases hle : wmaxOf u ≤ a
    · have hprod_eq :
          (∫ v, G (u, v) ∂Measure.pi fun _ : {j : Fin n // ¬ pPred j} ↦ paretoLaw α) =
          (k ^ (k - 2) : ℝ) * (ε n) ^ (k - 1) * (wmaxOf u) ^ (2 * (k - 1)) *
            (1 - ∫ y in Ioi a, (edgeProbUnit (ε n) (wmaxOf u) y : ℝ) ∂paretoLaw α) ^ (n - k) := by
        have hGeval : (fun v ↦ G (u, v)) = fun v ↦
            ((k ^ (k - 2) : ℝ) * (ε n) ^ (k - 1) * (wmaxOf u) ^ (2 * (k - 1))) *
              ∏ j : {j : Fin n // ¬ pPred j},
                (if a < v j then 1 - (edgeProbUnit (ε n) (wmaxOf u) (v j) : ℝ) else 1) := by
          ext v; dsimp only [G]; rw [ite_eq_left ⟨hwmax1, hle⟩]
        rw [hGeval, integral_const_mul,
          integral_fintype_prod_eq_prod (μ := fun _ : {j : Fin n // ¬ pPred j} ↦ paretoLaw α)
            (f := fun (_ : {j : Fin n // ¬ pPred j}) y ↦
              if a < y then 1 - (edgeProbUnit (ε n) (wmaxOf u) y : ℝ) else 1)]
        congr 1
        have hfac : ∀ _j : {j : Fin n // ¬ pPred j},
            (∫ y, (if a < y then 1 - (edgeProbUnit (ε n) (wmaxOf u) y : ℝ) else 1) ∂paretoLaw α) =
            1 - ∫ y in Ioi a, (edgeProbUnit (ε n) (wmaxOf u) y : ℝ) ∂paretoLaw α := fun _ ↦ by
          rw [show (fun y : ℝ ↦ if a < y then 1 - (edgeProbUnit (ε n) (wmaxOf u) y : ℝ) else 1) =
              fun y ↦ 1 - (Ioi a).indicator (fun z ↦ (edgeProbUnit (ε n) (wmaxOf u) z : ℝ)) y by
            ext y; by_cases hy : a < y <;> simp [hy],
            integral_sub (integrable_const 1)
              ((integrable_edgeProbUnit_paretoLaw α (ε n) (wmaxOf u)).indicator measurableSet_Ioi),
            integral_const, probReal_univ, one_smul, integral_indicator measurableSet_Ioi]
        rw [Finset.prod_congr rfl (fun j _ ↦ hfac j), Finset.prod_const, Finset.card_univ,
          hCompl_card]
      rw [hprod_eq]
      set q := ∫ y in Ioi a, (edgeProbUnit (ε n) (wmaxOf u) y : ℝ) ∂paretoLaw α
      set m := min ((lam / 2) * (wmaxOf u) ^ α / (n : ℝ)) ((n : ℝ) ^ (δ - 1))
      have hq_le1 : q ≤ 1 :=
        (setIntegral_mono_on (integrable_edgeProbUnit_paretoLaw α (ε n) (wmaxOf u)).integrableOn
          (integrable_const (1 : ℝ)).integrableOn measurableSet_Ioi
          fun y _ ↦ (edgeProbUnit (ε n) (wmaxOf u) y).2.2).trans
          ((by rw [setIntegral_const, smul_eq_mul, mul_one] :
            ∫ _ in Ioi a, (1 : ℝ) ∂paretoLaw α = (paretoLaw α).real (Ioi a)).trans_le
            measureReal_le_one)
      have hpow_exp : (1 - q) ^ (n - k) ≤ Real.exp (-((n - k : ℕ) : ℝ) * m) :=
        (pow_le_pow_left₀ (sub_nonneg.mpr hq_le1)
          ((sub_le_sub_left (htail (wmaxOf u) hwmax1 hle) 1).trans (Real.one_sub_le_exp_neg m))
          _).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
      have hnk_ge : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk_le_n]; have h2k : (2 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hterm1 : (wmaxOf u) ^ (2 * (k - 1)) *
          Real.exp (-((n - k : ℕ) : ℝ) * ((lam / 2) * (wmaxOf u) ^ α / (n : ℝ))) ≤ C₁ := by
        have hexp_le : Real.exp (-((n - k : ℕ) : ℝ) * ((lam / 2) * (wmaxOf u) ^ α / (n : ℝ))) ≤
            Real.exp (-(lam / 4) * (wmaxOf u) ^ α) := Real.exp_le_exp.mpr (by
          have h1 : ((n : ℝ) / 2) * ((lam / 2) * (wmaxOf u) ^ α / (n : ℝ)) =
              (lam / 4) * (wmaxOf u) ^ α := by field_simp [hn_pos.ne']; ring
          linarith [mul_le_mul_of_nonneg_right hnk_ge (by positivity :
            0 ≤ (lam / 2) * (wmaxOf u) ^ α / (n : ℝ))])
        have hC₁u := hC₁ (wmaxOf u) hwmax_pos.le; rw [Real.rpow_natCast] at hC₁u
        exact (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hwmax_pos.le _)).trans hC₁u
      have hterm2 : (wmaxOf u) ^ (2 * (k - 1)) *
          Real.exp (-((n - k : ℕ) : ℝ) * (n : ℝ) ^ (δ - 1)) ≤ 1 := by
        have hpow_a : (wmaxOf u) ^ (2 * (k - 1)) ≤
            (n : ℝ) ^ (((1 - δ) / α) * ((2 * (k - 1) : ℕ) : ℝ)) :=
          (pow_le_pow_left₀ hwmax_pos.le hle _).trans_eq
            (by rw [← Real.rpow_natCast]; dsimp only [a]; rw [← Real.rpow_mul hn_pos.le])
        have hexp_n : Real.exp (-((n - k : ℕ) : ℝ) * (n : ℝ) ^ (δ - 1)) ≤
            Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ δ) := Real.exp_le_exp.mpr (by
          have hnd : (n : ℝ) * (n : ℝ) ^ (δ - 1) = (n : ℝ) ^ δ := by
            calc (n : ℝ) * (n : ℝ) ^ (δ - 1) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (δ - 1) := by
                  rw [Real.rpow_one]
              _ = (n : ℝ) ^ (1 + (δ - 1)) := (Real.rpow_add hn_pos _ _).symm
              _ = (n : ℝ) ^ δ := by congr 1; ring
          have hmul_n := mul_le_mul_of_nonneg_right hnk_ge (Real.rpow_nonneg hn_pos.le (δ - 1))
          linarith [show ((n : ℝ) / 2) * (n : ℝ) ^ (δ - 1) = (1 / 2 : ℝ) * (n : ℝ) ^ δ by
            rw [← hnd]; ring])
        exact (mul_le_mul hpow_a hexp_n (Real.exp_pos _).le (Real.rpow_nonneg hn_pos.le _)).trans
          (mem_Iio.mp hterm2_lt).le
      have hcomb : (wmaxOf u) ^ (2 * (k - 1)) * (1 - q) ^ (n - k) ≤ C₁ + 1 := by
        have hmin : Real.exp (-((n - k : ℕ) : ℝ) * m) ≤
            Real.exp (-((n - k : ℕ) : ℝ) * ((lam / 2) * (wmaxOf u) ^ α / (n : ℝ))) +
              Real.exp (-((n - k : ℕ) : ℝ) * (n : ℝ) ^ (δ - 1)) := by
          rcases le_total ((lam / 2) * (wmaxOf u) ^ α / (n : ℝ)) ((n : ℝ) ^ (δ - 1)) with h | h
          · rw [show m = _ from min_eq_left h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
          · rw [show m = _ from min_eq_right h]; exact le_add_of_nonneg_left (Real.exp_pos _).le
        have h1 := mul_le_mul_of_nonneg_left (hpow_exp.trans hmin)
          (pow_nonneg hwmax_pos.le (2 * (k - 1)))
        linarith
      rw [mul_assoc ((k ^ (k - 2) : ℝ) * (ε n) ^ (k - 1))]
      exact mul_le_mul_of_nonneg_left hcomb (by positivity)
    · rw [show (fun v ↦ G (u, v)) = fun _ ↦ 0 by
        ext v; dsimp only [G]; rw [ite_eq_right (fun hc ↦ hle hc.2), mul_zero], integral_zero]
      positivity
  have houter := integral_mono_ae hint_G.integral_prod_left (integrable_const _) hinner_ae
  rw [integral_const, probReal_univ, one_smul] at houter
  exact hle_int.trans (heq_fub.trans_le (houter.trans_eq (by ring)))

/-- For $\alpha \in (0, 1)$, $\delta \in (0, 1/2)$, $\lambda > 0$,
$n \varepsilon_n^\alpha \to \lambda$ with $\varepsilon_n > 0$ eventually, and any fixed
$k > (1 - \alpha)^{-1}$, $\mathbb{E}[X_k] \to 0$. -/
theorem tendsto_expected_detachedConnectedSetCount_zero_of_tendsto {α δ lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam))
    {k : ℕ} (hk : (1 - α)⁻¹ < (k : ℝ)) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, (detachedConnectedSetCount n α δ k ω : ℝ) ∂modelLaw n α (ε n))
      atTop (𝓝 0) := by
  have hk2 : 2 ≤ k := by
    have hmul : 1 < (k : ℝ) * (1 - α) := (inv_lt_iff_one_lt_mul₀ (sub_pos.mpr hα₁)).mp hk
    have h1 : (1 : ℕ) < k := by exact_mod_cast (by nlinarith : (1 : ℝ) < (k : ℝ))
    omega
  obtain ⟨C, _, hprob⟩ := prob_first_k_detached_le hα₀ hδ₀ hδ₁ hlam hε_pos hε_lim
    (Nat.one_le_of_lt hk2)
  let p : ℝ := ((k - 1 : ℕ) : ℝ) / α - (k : ℝ)
  have hp_pos : 0 < p := by
    dsimp only [p]; rw [sub_pos, lt_div_iff₀ hα₀, Nat.cast_sub (Nat.one_le_of_lt hk2), Nat.cast_one]
    have hmul : 1 < (k : ℝ) * (1 - α) := (inv_lt_iff_one_lt_mul₀ (sub_pos.mpr hα₁)).mp hk
    linarith
  let Kconst : ℝ := C * (k ^ (k - 2) : ℝ) * (2 * lam) ^ (((k - 1 : ℕ) : ℝ) / α)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((tendsto_rpow_neg_atTop hp_pos).comp
      tendsto_natCast_atTop_atTop).const_mul Kconst)
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _) ?_
  filter_upwards [eventually_ge_atTop k, hε_pos,
    hε_lim.eventually (Iio_mem_nhds (by linarith : lam < 2 * lam)), hprob] with n hn hpos hlt2 hpr
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [integral_detachedConnectedSetCount_eq hn α δ (ε n)]
  have hchoose : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
  have heps_pow : (ε n) ^ (k - 1) ≤ (2 * lam) ^ (((k - 1 : ℕ) : ℝ) / α) *
      (n : ℝ) ^ (-(((k - 1 : ℕ) : ℝ) / α)) := by
    calc (ε n) ^ (k - 1) = ((ε n) ^ α) ^ (((k - 1 : ℕ) : ℝ) / α) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, mul_div_cancel₀ _ hα₀.ne']
      _ ≤ ((2 * lam) / (n : ℝ)) ^ (((k - 1 : ℕ) : ℝ) / α) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) ((le_div_iff₀' hn_pos).mpr hlt2.le)
            (div_nonneg (Nat.cast_nonneg _) hα₀.le)
      _ = (2 * lam) ^ (((k - 1 : ℕ) : ℝ) / α) * (n : ℝ) ^ (-(((k - 1 : ℕ) : ℝ) / α)) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hn_pos.le),
            Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
  calc (n.choose k : ℝ) * (modelLaw n α (ε n)).real _
      ≤ (n : ℝ) ^ k * (C * (k ^ (k - 2) : ℝ) *
          ((2 * lam) ^ (((k - 1 : ℕ) : ℝ) / α) * (n : ℝ) ^ (-(((k - 1 : ℕ) : ℝ) / α)))) :=
        mul_le_mul hchoose (hpr.trans (mul_le_mul_of_nonneg_left heps_pow (by positivity)))
          measureReal_nonneg (pow_nonneg hn_pos.le k)
    _ = Kconst * (n : ℝ) ^ (-p) := by
        dsimp only [Kconst, p]
        have hnp : (n : ℝ) ^ k * (n : ℝ) ^ (-(((k - 1 : ℕ) : ℝ) / α)) =
            (n : ℝ) ^ (-(((k - 1 : ℕ) : ℝ) / α - (k : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]; congr 1; ring
        rw [← hnp]; ring

/-- Under canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$ with $\alpha \in (0, 1)$,
$\delta \in (0, 1/2)$, $\lambda > 0$, and $k > (1 - \alpha)^{-1}$, $\mathbb{E}[X_k] \to 0$. -/
theorem tendsto_expected_detachedConnectedSetCount_zero {α δ lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam)
    {k : ℕ} (hk : (1 - α)⁻¹ < (k : ℝ)) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, (detachedConnectedSetCount n α δ k ω : ℝ)
          ∂modelLaw n α (canonicalEps α lam n))
      atTop (𝓝 0) :=
  tendsto_expected_detachedConnectedSetCount_zero_of_tendsto hα₀ hα₁ hδ₀ hδ₁ hlam
    (eventually_canonicalEps_pos α hlam) (tendsto_natCast_mul_canonicalEps hα₀ hlam) hk

/-- For $\alpha \in (0, 1)$, $\delta \in (0, 1/2)$, $\lambda > 0$,
$n \varepsilon_n^\alpha \to \lambda$ with $\varepsilon_n > 0$ eventually, and any fixed
$k > (1 - \alpha)^{-1}$, $\mathbb{P}(X_k = 0) \to 1$. -/
theorem tendsto_detachedConnectedSetCount_eq_zero_of_tendsto {α δ lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam))
    {k : ℕ} (hk : (1 - α)⁻¹ < (k : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real {ω | detachedConnectedSetCount n α δ k ω = 0})
      atTop (𝓝 1) := by
  have hexp := tendsto_expected_detachedConnectedSetCount_zero_of_tendsto hα₀ hα₁ hδ₀ hδ₁ hlam
    hε_pos hε_lim hk
  have hne0 : Tendsto (fun n : ℕ ↦
      (modelLaw n α (ε n)).real {ω | detachedConnectedSetCount n α δ k ω ≠ 0})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    have hint : Integrable (fun ω : SampleSpace n ↦ (detachedConnectedSetCount n α δ k ω : ℝ))
        (modelLaw n α (ε n)) :=
      Integrable.mono' (integrable_const ((n.choose k : ℝ)))
        (Measurable.of_discrete.comp
          (measurable_detachedConnectedSetCount n α δ k)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _), detachedConnectedSetCount_def]
          exact_mod_cast (@Finset.card_filter_le _ _ _ (Classical.decPred _)).trans_eq
            (by simp [Finset.card_powersetCard, Fintype.card_fin]))
    have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ Nat.cast_nonneg _) hint 1
    rw [one_mul] at hmark
    exact (measureReal_mono fun _ hω ↦ by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hω).trans hmark
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hne0).congr' ?_ |> fun h ↦ by simpa using h
  filter_upwards with n
  have hcomp := measureReal_compl (μ := modelLaw n α (ε n))
    (show MeasurableSet {ω : SampleSpace n | detachedConnectedSetCount n α δ k ω = 0} from
      (measurableSet_singleton 0).preimage (measurable_detachedConnectedSetCount n α δ k))
  rw [probReal_univ, show ({ω : SampleSpace n | detachedConnectedSetCount n α δ k ω = 0})ᶜ =
      {ω : SampleSpace n | detachedConnectedSetCount n α δ k ω ≠ 0} from rfl] at hcomp
  linarith

/-- Under canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$ with $\alpha \in (0, 1)$,
$\delta \in (0, 1/2)$, $\lambda > 0$, and $k > (1 - \alpha)^{-1}$, $\mathbb{P}(X_k = 0) \to 1$. -/
theorem tendsto_detachedConnectedSetCount_eq_zero {α δ lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam)
    {k : ℕ} (hk : (1 - α)⁻¹ < (k : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (canonicalEps α lam n)).real
          {ω | detachedConnectedSetCount n α δ k ω = 0})
      atTop (𝓝 1) :=
  tendsto_detachedConnectedSetCount_eq_zero_of_tendsto hα₀ hα₁ hδ₀ hδ₁ hlam
    (eventually_canonicalEps_pos α hlam) (tendsto_natCast_mul_canonicalEps hα₀ hlam) hk

/-! ### 3. Giant component neighborhood approximation (Corollary 3.6) -/

private lemma walk_dist_lt_length_of_mem_support {V : Type*} {G : SimpleGraph V}
    {a b z : V} (p : G.Walk a b) (hz : z ∈ p.support) (hzb : z ≠ b) :
    G.dist a z < p.length := by
  classical
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact absurd hz hzb
  | @cons u v _ huv q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · simp [SimpleGraph.dist_self]
    · have h3 := ih hz hzb
      obtain ⟨q', hq'⟩ := (q.takeUntil z hz).reachable.exists_walk_length_eq_dist
      have hle : G.dist u z ≤ (SimpleGraph.Walk.cons huv q').length := G.dist_le _
      simp only [SimpleGraph.Walk.length_cons] at hle ⊢
      omega

/-- Any connected induced subgraph on `C` of size at least `k ≥ 1` contains a connected induced
subgraph on a subset `S ⊆ C` of size `k`. -/
theorem exists_finset_card_eq_connected_of_le {n : ℕ} (G : SimpleGraph (Fin n))
    {C : Finset (Fin n)} (hconn : (G.induce (C : Set (Fin n))).Connected)
    {k : ℕ} (hk1 : 1 ≤ k) (hkC : k ≤ C.card) :
    ∃ S : Finset (Fin n), S ⊆ C ∧ S.card = k ∧ (G.induce (S : Set (Fin n))).Connected := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkC
  induction d generalizing C with
  | zero => exact ⟨C, Subset.rfl, by omega, hconn⟩
  | succ d ih =>
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    let H := G.induce (C : Set (Fin n))
    have _ : Nonempty C := ⟨⟨r, hr⟩⟩
    obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image (Finset.univ : Finset C)
      (fun x : C ↦ H.dist ⟨r, hr⟩ x) Finset.univ_nonempty
    obtain ⟨w, hw, hwr⟩ := Finset.exists_mem_ne (by omega : 1 < C.card) r
    have hw_pos : 0 < H.dist ⟨r, hr⟩ ⟨w, hw⟩ := by
      obtain ⟨q, hq⟩ := (hconn ⟨r, hr⟩ ⟨w, hw⟩).exists_walk_length_eq_dist
      cases q with
      | nil => exact absurd rfl hwr
      | cons _ _ => rw [← hq, SimpleGraph.Walk.length_cons]; exact Nat.succ_pos _
    have hvr : v.1 ≠ r := fun hEq ↦ by
      have hle : H.dist ⟨r, hr⟩ ⟨w, hw⟩ ≤ H.dist ⟨r, hr⟩ ⟨r, hr⟩ :=
        (hvmax ⟨w, hw⟩ (Finset.mem_univ _)).trans_eq (congrArg _ (Subtype.ext hEq))
      rw [SimpleGraph.dist_self] at hle; omega
    let C' := C.erase v.1
    have hC'sub : C' ⊆ C := Finset.erase_subset v.1 C
    have hconn' : (G.induce (C' : Set (Fin n))).Connected := by
      have hr' : r ∈ C' := Finset.mem_erase.mpr ⟨hvr.symm, hr⟩
      have _ : Nonempty C' := ⟨⟨r, hr'⟩⟩
      refine ⟨fun x y ↦ ?_⟩
      suffices hreach : ∀ z : C', (G.induce (C' : Set (Fin n))).Reachable ⟨r, hr'⟩ z from
        (hreach x).symm.trans (hreach y)
      intro z
      obtain ⟨p, hp⟩ := (hconn ⟨r, hr⟩ ⟨z.1, hC'sub z.2⟩).exists_walk_length_eq_dist
      have hv_not : v ∉ p.support := fun hmem ↦ by
        have hlt := walk_dist_lt_length_of_mem_support p hmem (fun h ↦
          (Finset.ne_of_mem_erase z.2) (congrArg Subtype.val h).symm)
        have hle : H.dist ⟨r, hr⟩ ⟨z.1, hC'sub z.2⟩ ≤ H.dist ⟨r, hr⟩ v :=
          hvmax ⟨z.1, hC'sub z.2⟩ (Finset.mem_univ _)
        change H.dist ⟨r, hr⟩ v < p.length at hlt
        change p.length = H.dist ⟨r, hr⟩ ⟨z.1, hC'sub z.2⟩ at hp
        omega
      have hlift : ∀ {a b : C} (q : H.Walk a b), (∀ u ∈ q.support, u.1 ∈ C') →
          ∀ (ha : a.1 ∈ C') (hb : b.1 ∈ C'),
            (G.induce (C' : Set (Fin n))).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
        intro a b q; induction q with
        | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
        | @cons u w _ huw q ih =>
          intro hsupp ha ht; have hw' : w.1 ∈ C' := hsupp w (by simp)
          exact (show (G.induce (C' : Set (Fin n))).Adj ⟨u.1, ha⟩ ⟨w.1, hw'⟩ from
            huw).reachable.trans (ih (fun x hx ↦ hsupp x (List.mem_cons_of_mem _ hx)) hw' ht)
      exact hlift p (fun u hu ↦ Finset.mem_erase.mpr
        ⟨fun huv : u.1 = v.1 ↦ hv_not ((Subtype.ext huv : u = v) ▸ hu), u.2⟩) hr' z.2
    have hC'card : C'.card = k + d := by rw [Finset.card_erase_of_mem v.2]; omega
    obtain ⟨S, hSC', hScard, hSconn⟩ := ih hconn' (by omega) hC'card
    exact ⟨S, hSC'.trans hC'sub, hScard, hSconn⟩

/-- When $\mathcal{W}_\delta$ is a nonempty clique in $\omega.2$, its closed neighborhood
`closedWeakHubs n α δ ω` is nonempty and induces a connected subgraph. -/
theorem closedWeakHubs_connected_of_nonempty_isClique {n : ℕ} {α δ : ℝ}
    {ω : SampleSpace n}
    (hwh : (weakHubs n α δ ω).Nonempty ∧ ω.2.IsClique (weakHubs n α δ ω : Set (Fin n))) :
    (closedWeakHubs n α δ ω).Nonempty ∧
      (ω.2.induce (closedWeakHubs n α δ ω : Set (Fin n))).Connected := by
  obtain ⟨w₀, hw₀⟩ := hwh.1
  have hw₀_bar : w₀ ∈ closedWeakHubs n α δ ω := weakHubs_subset_closedWeakHubs ω hw₀
  refine ⟨⟨w₀, hw₀_bar⟩, ?_⟩
  have _ : Nonempty (closedWeakHubs n α δ ω) := ⟨⟨w₀, hw₀_bar⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  suffices hreach : ∀ z : closedWeakHubs n α δ ω,
      (ω.2.induce (closedWeakHubs n α δ ω : Set (Fin n))).Reachable ⟨w₀, hw₀_bar⟩ z from
    (hreach x).symm.trans (hreach y)
  intro z
  have hadj_wh : ∀ {u : Fin n} (hu : u ∈ weakHubs n α δ ω),
      (ω.2.induce (closedWeakHubs n α δ ω : Set (Fin n))).Reachable
        ⟨w₀, hw₀_bar⟩ ⟨u, weakHubs_subset_closedWeakHubs ω hu⟩ := fun {u} hu ↦ by
    by_cases hwu : w₀ = u
    · subst hwu; exact SimpleGraph.Reachable.refl _
    · exact (show (ω.2.induce _).Adj ⟨w₀, hw₀_bar⟩ ⟨u, _⟩ from hwh.2 hw₀ hu hwu).reachable
  rcases mem_closedWeakHubs_iff.mp z.2 with hz_wh | ⟨j, hj_wh, hadj_zj⟩
  · exact hadj_wh hz_wh
  · exact (hadj_wh hj_wh).trans (show (ω.2.induce _).Adj ⟨j, _⟩ z from hadj_zj.symm).reachable

private lemma tendsto_prob_card_weakHubs_ge_one {α δ : ℝ} (hα : 0 < α) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) (ε : ℕ → ℝ) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω | m ≤ (weakHubs n α δ ω).card})
      atTop (𝓝 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact tendsto_const_nhds.congr fun n ↦ by
      rw [show {ω : SampleSpace n | 0 ≤ (weakHubs n α δ ω).card} = Set.univ by ext; simp,
        probReal_univ]
  · have hlim : Tendsto (fun n : ℕ ↦
        1 - (modelLaw n α (ε n)).real {ω | (weakHubs n α δ ω).card ≤ m - 1}) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_card_weakHubs_le_zero hα hδ₀ hδ₁ ε (m - 1))
    refine hlim.congr fun n ↦ ?_
    have hcomp := measureReal_compl (μ := modelLaw n α (ε n))
      (show MeasurableSet {ω : SampleSpace n | (weakHubs n α δ ω).card ≤ m - 1} from
        (measurableSet_Iic (a := m - 1)).preimage (measurable_card_weakHubs n α δ))
    rw [probReal_univ, show ({ω : SampleSpace n | (weakHubs n α δ ω).card ≤ m - 1})ᶜ =
        {ω : SampleSpace n | m ≤ (weakHubs n α δ ω).card} by ext ω; simp; omega] at hcomp
    linarith

private lemma measurableSet_closedWeakHubs_subset_largest (n : ℕ) (α δ : ℝ) :
    MeasurableSet {ω : SampleSpace n | closedWeakHubs n α δ ω ⊆ largestComponentFinset ω.2} := by
  rw [show {ω : SampleSpace n | closedWeakHubs n α δ ω ⊆ largestComponentFinset ω.2} =
      ⋂ i : Fin n, ({ω | i ∈ closedWeakHubs n α δ ω}ᶜ ∪
        Prod.snd ⁻¹' {G : SimpleGraph (Fin n) | i ∈ largestComponentFinset G}) by
    ext ω; simp [Finset.subset_iff, imp_iff_not_or]]
  exact MeasurableSet.iInter fun i ↦ (measurableSet_closedWeakHubs_mem n α δ i).compl.union
    ((Set.toFinite _).measurableSet.preimage measurable_snd)

private lemma integrable_card_closedWeakHubs_real (n : ℕ) (α δ ε : ℝ) :
    Integrable (fun ω : SampleSpace n ↦ ((closedWeakHubs n α δ ω).card : ℝ))
      (modelLaw n α ε) :=
  Integrable.mono' (integrable_const (n : ℝ))
    ((Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ))).comp
      (measurable_card_closedWeakHubs n α δ)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact (Nat.cast_le.mpr (closedWeakHubs n α δ ω).card_le_univ).trans_eq (by simp))

private lemma integrable_largestComponentCard_real (n : ℕ) (α ε : ℝ) :
    Integrable (fun ω : SampleSpace n ↦ (largestComponentCard ω.2 : ℝ)) (modelLaw n α ε) :=
  Integrable.mono' (integrable_const (n : ℝ))
    ((Measurable.of_discrete (f := fun G : SimpleGraph (Fin n) ↦
      (largestComponentCard G : ℝ))).comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (largestComponentCard_le ω.2))

private lemma closedWeakHubs_subset_largestComponentFinset_of_conditions {n : ℕ} {α δ : ℝ}
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {ω : SampleSpace n}
    (hwh : (weakHubs n α δ ω).Nonempty ∧ ω.2.IsClique (weakHubs n α δ ω : Set (Fin n)))
    (hk_le : k₀ ≤ (weakHubs n α δ ω).card)
    (hX0 : detachedConnectedSetCount n α δ k₀ ω = 0) :
    closedWeakHubs n α δ ω ⊆ largestComponentFinset ω.2 := by
  obtain ⟨⟨w₀, hw₀_bar⟩, hconn_bar⟩ := closedWeakHubs_connected_of_nonempty_isClique hwh
  have hn : 1 ≤ n := Fin.pos w₀
  let c₀ := ω.2.connectedComponentMk w₀
  have hbar_sub_c₀ : (closedWeakHubs n α δ ω : Set (Fin n)) ⊆ c₀.supp := fun x hx ↦ by
    obtain ⟨p⟩ := hconn_bar ⟨w₀, hw₀_bar⟩ ⟨x, hx⟩
    exact SimpleGraph.ConnectedComponent.sound
      (p.map (SimpleGraph.Embedding.induce _).toHom).reachable.symm
  have hk₀_le_cmax : k₀ ≤ (largestComponentFinset ω.2).card := by
    rw [card_largestComponentFinset]
    have h2 : (closedWeakHubs n α δ ω).card ≤ c₀.supp.ncard := by
      rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hbar_sub_c₀ (Set.toFinite _)
    exact (hk_le.trans (Finset.card_le_card (weakHubs_subset_closedWeakHubs ω))).trans
      (h2.trans (ncard_supp_le_largestComponentCard ω.2 c₀))
  have hwalk_cmax : ∀ {a b : Fin n} (q : ω.2.Walk a b),
      a ∈ largestComponentFinset ω.2 → b ∈ largestComponentFinset ω.2 := by
    intro a b q; induction q with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (mem_largestComponentFinset_of_adj ha hadj)
  by_contra hnot_sub
  obtain ⟨x, hx_bar, hx_not_cmax⟩ := Finset.not_subset.mp hnot_sub
  have hdisj : Disjoint (largestComponentFinset ω.2) (closedWeakHubs n α δ ω) :=
    Finset.disjoint_left.mpr fun y hy_cmax hy_bar ↦ hx_not_cmax (by
      obtain ⟨p⟩ := hconn_bar ⟨y, hy_bar⟩ ⟨x, hx_bar⟩
      exact hwalk_cmax (p.map (SimpleGraph.Embedding.induce _).toHom) hy_cmax)
  have hconn_cmax : (ω.2.induce (largestComponentFinset ω.2 : Set (Fin n))).Connected :=
    connected_largestComponentSubgraph hn ω.2
  generalize hCmax_def : largestComponentFinset ω.2 = Cmax at hk₀_le_cmax hconn_cmax hdisj
  obtain ⟨S, hS_sub, hS_card, hS_conn⟩ := exists_finset_card_eq_connected_of_le ω.2
    hconn_cmax hk₀ hk₀_le_cmax
  exact detachedConnectedSetCount_eq_zero_iff.mp hX0 S hS_card hS_conn
    (Finset.disjoint_of_subset_left hS_sub hdisj)

/-- For $\alpha \in (0, 1)$, $\delta \in (0, 1/2)$, $\lambda > 0$, and
$n \varepsilon_n^\alpha \to \lambda$ with $\varepsilon_n > 0$ eventually,
$\mathbb{P}(\widebar{\mathcal{W}}_\delta \subseteq \mathcal{C}_{\max}) \to 1$. -/
theorem tendsto_closedWeakHubs_subset_largestComponentFinset_of_tendsto {α δ lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real
          {ω | closedWeakHubs n α δ ω ⊆ largestComponentFinset ω.2})
      atTop (𝓝 1) := by
  let k₀ : ℕ := ⌊(1 - α)⁻¹⌋₊ + 2
  have hk₀_gt : (1 - α)⁻¹ < (k₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 - α)⁻¹); push_cast [k₀] at *; linarith
  have hinter := tendsto_probReal_inter_one
    (Eventually.of_forall fun n ↦ (measurableSet_singleton 0).preimage
      (measurable_detachedConnectedSetCount n α δ k₀))
    (tendsto_probReal_inter_one
      (Eventually.of_forall fun n ↦ (measurableSet_Ici (a := k₀)).preimage
        (measurable_card_weakHubs n α δ))
      (tendsto_weakHubs_nonempty_isClique_of_tendsto hα₀ hδ₀ hδ₁ hlam hε_pos hε_lim)
      (tendsto_prob_card_weakHubs_ge_one hα₀ hδ₀ (by linarith : δ < 1) ε k₀))
    (tendsto_detachedConnectedSetCount_eq_zero_of_tendsto hα₀ hα₁ hδ₀ hδ₁ hlam
      hε_pos hε_lim hk₀_gt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinter (tendsto_const_nhds (x := (1 : ℝ)))
    (Eventually.of_forall fun n ↦ measureReal_mono (fun ω ⟨⟨h1, h2⟩, h3⟩ ↦
      closedWeakHubs_subset_largestComponentFinset_of_conditions (by dsimp [k₀]; omega) h1 h2 h3)
      (measure_ne_top _ _))
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- Under canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$ with $\alpha \in (0, 1)$,
$\delta \in (0, 1/2)$, and $\lambda > 0$,
$\mathbb{P}(\widebar{\mathcal{W}}_\delta \subseteq \mathcal{C}_{\max}) \to 1$. -/
theorem tendsto_closedWeakHubs_subset_largestComponentFinset {α δ lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (canonicalEps α lam n)).real
          {ω | closedWeakHubs n α δ ω ⊆ largestComponentFinset ω.2})
      atTop (𝓝 1) :=
  tendsto_closedWeakHubs_subset_largestComponentFinset_of_tendsto hα₀ hα₁ hδ₀ hδ₁ hlam
    (eventually_canonicalEps_pos α hlam) (tendsto_natCast_mul_canonicalEps hα₀ hlam)

private lemma abs_largestComponent_sub_closedWeakHubs_le_of_conditions {n : ℕ} {α δ : ℝ}
    {ω : SampleSpace n}
    (h1 : closedWeakHubs n α δ ω ⊆ largestComponentFinset ω.2)
    (h2 : 2 ≤ (weakHubs n α δ ω).card) :
    |((largestComponentCard ω.2 : ℝ) - ((closedWeakHubs n α δ ω).card : ℝ)) / (n : ℝ)| ≤
      ((Finset.univ.filter fun i : Fin n ↦
        ¬ (degreeRV n i ω = 0 ∨ i ∈ closedWeakHubs n α δ ω)).card : ℝ) / (n : ℝ) := by
  classical
  have hn : 1 ≤ n := by
    obtain ⟨i, _⟩ := Finset.card_pos.mp (by omega : 0 < (weakHubs n α δ ω).card); exact Fin.pos i
  have hconn_cmax : (ω.2.induce (largestComponentFinset ω.2 : Set (Fin n))).Connected :=
    connected_largestComponentSubgraph hn ω.2
  rw [← card_largestComponentFinset]
  generalize hCmax_def : largestComponentFinset ω.2 = Cmax at h1 hconn_cmax
  have hcard_le : (closedWeakHubs n α δ ω).card ≤ Cmax.card := Finset.card_le_card h1
  have habs_eq : |((Cmax.card : ℝ) - ((closedWeakHubs n α δ ω).card : ℝ)) / (n : ℝ)| =
      ((Cmax \ closedWeakHubs n α δ ω).card : ℝ) / (n : ℝ) := by
    rw [← Nat.cast_sub hcard_le, ← Finset.card_sdiff_of_subset h1, abs_of_nonneg (by positivity)]
  have hsub_fin : Cmax \ closedWeakHubs n α δ ω ⊆
      Finset.univ.filter fun i : Fin n ↦
        ¬ (degreeRV n i ω = 0 ∨ i ∈ closedWeakHubs n α δ ω) := by
    intro i hi; rw [Finset.mem_sdiff] at hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hor ↦ ?_⟩
    rcases hor with hdeg0 | hmem_bar
    · have hc2 : 2 ≤ Cmax.card :=
        h2.trans ((Finset.card_le_card (weakHubs_subset_closedWeakHubs ω)).trans hcard_le)
      obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (by omega : 1 < Cmax.card) i
      obtain ⟨p⟩ := hconn_cmax ⟨i, hi.1⟩ ⟨j, hj⟩
      cases p with
      | nil => exact hji rfl
      | @cons _ w _ hiw _ =>
        have hmem : w.1 ∈ ω.2.neighborSet i := hiw
        rw [degreeRV_def, Set.ncard_eq_zero (Set.toFinite _)] at hdeg0
        rw [hdeg0] at hmem; exact hmem.elim
    · exact hi.2 hmem_bar
  exact habs_eq ▸ div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card hsub_fin)) (Nat.cast_nonneg _)

/-- For $\alpha \in (0, 1)$, $\delta \in (0, 1/2)$, $\lambda > 0$,
$n \varepsilon_n^\alpha \to \lambda$ with $\varepsilon_n > 0$ eventually, and any $\eta > 0$,
$\mathbb{P}(|(|\mathcal{C}_{\max}| - |\widebar{\mathcal{W}}_\delta|) / n| \ge \eta) \to 0$
(Corollary 3.6). -/
theorem tendsto_prob_abs_largestComponent_sub_closedWeakHubs_ge_of_tendsto {α δ lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real
          {ω | η ≤ |((largestComponentCard ω.2 : ℝ) -
            ((closedWeakHubs n α δ ω).card : ℝ)) / (n : ℝ)|})
      atTop (𝓝 0) := by
  classical
  let Y : ∀ n : ℕ, SampleSpace n → ℝ := fun n ω ↦
    ((Finset.univ.filter fun i : Fin n ↦
      ¬ (degreeRV n i ω = 0 ∨ i ∈ closedWeakHubs n α δ ω)).card : ℝ) / (n : ℝ)
  have hY_sum : ∀ n : ℕ, Y n = fun ω ↦ ∑ i : Fin n,
      ({ω' : SampleSpace n | degreeRV n i ω' = 0 ∨ i ∈ closedWeakHubs n α δ ω'})ᶜ.indicator
        (fun _ ↦ (1 : ℝ) / (n : ℝ)) ω := fun n ↦ by
    ext ω
    have h := card_filter_eq_sum_indicator Finset.univ
      (fun i ω' ↦ ¬ (degreeRV n i ω' = 0 ∨ i ∈ closedWeakHubs n α δ ω')) ((1 : ℝ) / (n : ℝ)) ω
    rw [show ((Finset.univ.filter fun i : Fin n ↦
        ¬ (degreeRV n i ω = 0 ∨ i ∈ closedWeakHubs n α δ ω)).card : ℝ) * ((1 : ℝ) / (n : ℝ)) =
      Y n ω by dsimp only [Y]; ring] at h
    exact h
  have hm_c : ∀ (n : ℕ) (i : Fin n),
      MeasurableSet {ω : SampleSpace n | degreeRV n i ω = 0 ∨ i ∈ closedWeakHubs n α δ ω} :=
    fun n i ↦ ((measurableSet_singleton 0).preimage (measurable_degreeRV n i)).union
      (measurableSet_closedWeakHubs_mem n α δ i)
  have hY_int : ∀ n : ℕ, Integrable (Y n) (modelLaw n α (ε n)) := fun n ↦ by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by
      rw [hY_sum n]; exact (Finset.measurable_sum _ fun i _ ↦
        measurable_const.indicator (hm_c n i).compl).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp))
      (Nat.cast_nonneg n)
  have hY_exp : Tendsto (fun n : ℕ ↦ ∫ ω, Y n ω ∂modelLaw n α (ε n)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 1 - (modelLaw n α (ε n)).real
        {ω | vertexZero n ω = 0 ∨ ∃ hn : 1 ≤ n, (⟨0, hn⟩ : Fin n) ∈ closedWeakHubs n α δ ω})
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_vertexZero_eq_zero_or_mem_closedWeakHubs_of_tendsto hα₀ hα₁ hδ₀ hδ₁ hlam
          hε_pos hε_lim)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    let i₀ : Fin n := ⟨0, hn⟩
    rw [hY_sum n, integral_finsetSum _ fun i _ ↦ (integrable_const _).indicator (hm_c n i).compl]
    have hterm : ∀ i : Fin n,
        (∫ ω, ({ω' : SampleSpace n |
            degreeRV n i ω' = 0 ∨ i ∈ closedWeakHubs n α δ ω'})ᶜ.indicator
          (fun _ ↦ (1 : ℝ) / (n : ℝ)) ω ∂modelLaw n α (ε n)) =
          (1 / (n : ℝ)) * (1 - (modelLaw n α (ε n)).real
            {ω | vertexZero n ω = 0 ∨
              ∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω}) := fun i ↦ by
      rw [integral_indicator_const _ (hm_c n i).compl, smul_eq_mul, mul_comm]; congr 1
      have hcomp := measureReal_compl (μ := modelLaw n α (ε n)) (hm_c n i)
      rw [probReal_univ] at hcomp
      have hperm : (modelLaw n α (ε n)).real
          {ω | degreeRV n i ω = 0 ∨ i ∈ closedWeakHubs n α δ ω} =
          (modelLaw n α (ε n)).real
            {ω | vertexZero n ω = 0 ∨
              ∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω} := by
        let τ := Equiv.swap i i₀
        conv_lhs => rw [← map_permSample_modelLaw α (ε n) τ]
        rw [map_measureReal_apply (measurable_permSample τ) (hm_c n i)]
        congr 1; ext ω
        rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
          degreeRV_permSample, mem_closedWeakHubs_permSample]
        simp [τ, i₀, hn]
      linarith
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  have hY_ge : Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω | η ≤ Y n ω}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hY_exp.div_const η) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ (le_div_iff₀' hη).mpr (mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun _ ↦ by positivity) (hY_int n) η))
  have hbad_sum := (hY_ge.add (tendsto_probReal_compl_zero
    (Eventually.of_forall fun n ↦ measurableSet_closedWeakHubs_subset_largest n α δ)
    (tendsto_closedWeakHubs_subset_largestComponentFinset_of_tendsto
      hα₀ hα₁ hδ₀ hδ₁ hlam hε_pos hε_lim))).add (tendsto_probReal_compl_zero
    (Eventually.of_forall fun n ↦ (measurableSet_Ici (a := 2)).preimage
      (measurable_card_weakHubs n α δ))
    (tendsto_prob_card_weakHubs_ge_one hα₀ hδ₀ (by linarith : δ < 1) ε 2))
  rw [add_zero, add_zero] at hbad_sum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad_sum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
  have hcov : {ω : SampleSpace n | η ≤ |((largestComponentCard ω.2 : ℝ) -
        ((closedWeakHubs n α δ ω).card : ℝ)) / (n : ℝ)|} ⊆
      ({ω | η ≤ Y n ω} ∪ {ω | closedWeakHubs n α δ ω ⊆ largestComponentFinset ω.2}ᶜ) ∪
        {ω | 2 ≤ (weakHubs n α δ ω).card}ᶜ := fun ω hω ↦ by
    by_cases h1 : closedWeakHubs n α δ ω ⊆ largestComponentFinset ω.2
    · by_cases h2 : 2 ≤ (weakHubs n α δ ω).card
      · exact Or.inl (Or.inl (hω.trans
          (abs_largestComponent_sub_closedWeakHubs_le_of_conditions h1 h2)))
      · exact Or.inr h2
    · exact Or.inl (Or.inr h1)
  exact (measureReal_mono hcov (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))

/-- Under canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$ with $\alpha \in (0, 1)$,
$\delta \in (0, 1/2)$, and $\lambda > 0$,
$\mathbb{P}(|(|\mathcal{C}_{\max}| - |\widebar{\mathcal{W}}_\delta|) / n| \ge \eta) \to 0$. -/
theorem tendsto_prob_abs_largestComponent_sub_closedWeakHubs_ge {α δ lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (canonicalEps α lam n)).real
          {ω | η ≤ |((largestComponentCard ω.2 : ℝ) -
            ((closedWeakHubs n α δ ω).card : ℝ)) / (n : ℝ)|})
      atTop (𝓝 0) :=
  tendsto_prob_abs_largestComponent_sub_closedWeakHubs_ge_of_tendsto hα₀ hα₁ hδ₀ hδ₁ hlam
    (eventually_canonicalEps_pos α hlam) (tendsto_natCast_mul_canonicalEps hα₀ hlam) hη

private lemma tendsto_expectation_zero_of_abs_le_one_of_tendsto_prob {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {D : ∀ n, Ω n → ℝ} (hDm : ∀ n, Measurable (D n))
    (hD1 : ∀ᶠ n in atTop, ∀ ω, |D n ω| ≤ 1)
    (hDp : ∀ {η : ℝ}, 0 < η → Tendsto (fun n ↦ (μ n).real {ω | η ≤ |D n ω|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, D n ω ∂μ n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro r hr
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hDp (half_pos hr)) (r / 2) (half_pos hr)
  rw [eventually_atTop] at hD1; obtain ⟨N₁, hN₁⟩ := hD1
  refine ⟨max N N₁, fun n hn ↦ ?_⟩
  have hD_int : Integrable (D n) (μ n) :=
    Integrable.mono' (integrable_const (1 : ℝ)) (hDm n).aestronglyMeasurable
      (ae_of_all _ (hN₁ n (le_of_max_le_right hn)))
  let B : Set (Ω n) := {ω | r / 2 ≤ |D n ω|}
  have hBm : MeasurableSet B := measurableSet_le measurable_const (hDm n).norm
  have hB_le : (∫ ω in B, |D n ω| ∂μ n) ≤ (μ n).real B :=
    (setIntegral_mono_on hD_int.norm.integrableOn (integrable_const (1 : ℝ)).integrableOn hBm
      fun ω _ ↦ hN₁ n (le_of_max_le_right hn) ω).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_one])
  have hBc_le : (∫ ω in Bᶜ, |D n ω| ∂μ n) ≤ r / 2 :=
    (setIntegral_mono_on hD_int.norm.integrableOn (integrable_const (r / 2)).integrableOn
      hBm.compl fun _ hω ↦ le_of_not_ge hω).trans
      (by rw [setIntegral_const, smul_eq_mul]; exact
        (mul_le_mul_of_nonneg_right measureReal_le_one (half_pos hr).le).trans_eq (one_mul _))
  have hB_lt : (μ n).real B < r / 2 := by
    have h := hN n (le_of_max_le_left hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
  rw [Real.dist_eq, sub_zero]
  calc |∫ ω, D n ω ∂μ n| ≤ ∫ ω, |D n ω| ∂μ n := abs_integral_le_integral_abs
    _ = (∫ ω in B, |D n ω| ∂μ n) + (∫ ω in Bᶜ, |D n ω| ∂μ n) :=
        (integral_add_compl hBm hD_int.norm).symm
    _ < r := by linarith

/-- For $\alpha \in (0, 1)$, $\lambda > 0$, and $n \varepsilon_n^\alpha \to \lambda$ with
$\varepsilon_n > 0$ eventually, $\mathbb{E}[|\mathcal{C}_{\max}|] / n \to 1 - \xi_\lambda$
(Corollary 3.6). -/
theorem tendsto_expected_largestComponentCard_div_of_tendsto {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ ↦
        (∫ ω, (largestComponentCard ω.2 : ℝ) ∂modelLaw n α (ε n)) / (n : ℝ))
      atTop (𝓝 (1 - xiConst α lam)) := by
  have hw := tendsto_expected_card_closedWeakHubs_div_of_tendsto
    hα₀ hα₁ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2) hlam hε_pos hε_lim
  let D : ∀ n : ℕ, SampleSpace n → ℝ := fun n ω ↦
    ((largestComponentCard ω.2 : ℝ) - ((closedWeakHubs n α (1 / 4) ω).card : ℝ)) / (n : ℝ)
  have hdiff0 : Tendsto (fun n : ℕ ↦ ∫ ω, D n ω ∂modelLaw n α (ε n)) atTop (𝓝 0) :=
    tendsto_expectation_zero_of_abs_le_one_of_tendsto_prob
      (fun n ↦ (((Measurable.of_discrete (f := fun G : SimpleGraph (Fin n) ↦
          (largestComponentCard G : ℝ))).comp measurable_snd).sub
        ((Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ))).comp
          (measurable_card_closedWeakHubs n α (1 / 4)))).div_const _)
      (eventually_ge_atTop 1 |>.mono fun n hn ω ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        dsimp only [D]; rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos, abs_le]
        have h1 : (largestComponentCard ω.2 : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr (largestComponentCard_le ω.2)
        have h2 : ((closedWeakHubs n α (1 / 4) ω).card : ℝ) ≤ (n : ℝ) :=
          (Nat.cast_le.mpr (closedWeakHubs n α (1 / 4) ω).card_le_univ).trans_eq (by simp)
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (largestComponentCard ω.2),
          Nat.cast_nonneg (α := ℝ) (closedWeakHubs n α (1 / 4) ω).card])
      (fun hη ↦ tendsto_prob_abs_largestComponent_sub_closedWeakHubs_ge_of_tendsto (δ := 1 / 4)
        hα₀ hα₁ (by norm_num) (by norm_num) hlam hε_pos hε_lim hη)
  have hsum := hw.add hdiff0
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [show ∫ ω, D n ω ∂modelLaw n α (ε n) =
      (∫ ω, ((largestComponentCard ω.2 : ℝ) - ((closedWeakHubs n α (1 / 4) ω).card : ℝ))
        ∂modelLaw n α (ε n)) / (n : ℝ) by dsimp only [D]; rw [integral_div], ← add_div,
    integral_sub (integrable_largestComponentCard_real n α (ε n))
      (integrable_card_closedWeakHubs_real n α (1 / 4) (ε n)), add_sub_cancel]

/-- Under canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$ with $\alpha \in (0, 1)$
and $\lambda > 0$, $\mathbb{E}[|\mathcal{C}_{\max}|] / n \to 1 - \xi_\lambda$. -/
theorem tendsto_expected_largestComponentCard_div {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦
        (∫ ω, (largestComponentCard ω.2 : ℝ)
          ∂modelLaw n α (canonicalEps α lam n)) / (n : ℝ))
      atTop (𝓝 (1 - xiConst α lam)) :=
  tendsto_expected_largestComponentCard_div_of_tendsto hα₀ hα₁ hlam
    (eventually_canonicalEps_pos α hlam) (tendsto_natCast_mul_canonicalEps hα₀ hlam)

end Papers.arxiv_2610_29564
