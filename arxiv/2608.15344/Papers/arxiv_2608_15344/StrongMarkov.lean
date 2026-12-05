module

public import Papers.arxiv_2608_15344.MarkFiltration

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Process.Progressive

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanlin Qu, Peter Glynn, "A Harris recurrent
   continuous-time Markov process without wide-sense regenerative structure", arXiv:2608.15344,
   https://arxiv.org/abs/2608.15344. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Strong Markov Property of the Counterexample Process

Formalization of the second part of Section 6.4 (`\subsection{Strong Markov property of the
counterexample}`) of Yanlin Qu and Peter Glynn, *A Harris recurrent
continuous-time Markov process without wide-sense regenerative structure* (`arXiv:2608.15344`),
under standard Lean axioms: tail independence at $(\mathcal{H}_n)$-stopping times, the pathwise
shift identity, strong progressivity and stopped measurability of $\Psi(x, V)$, and the strong
Markov property (`\eqref{eqn_tau}`) under both $(\mathcal{G}_t)$ and $(\mathcal{F}_t)$.

## Main declarations

- **Unused tail sequence & independence**: `tailVertices`, `tailVertices_apply`,
  `map_tailVertices_const`, `indep_markFiltration_tailVertices_const`, `measurable_tailVertices`,
  `map_tailVertices`, `indep_stoppedMarkSigma_tailVertices`, `indep_stoppedSigma_tailVertices`.
- **Pathwise shift & stopped measurability**: `constructPath_shift`,
  `isStronglyProgressive_constructPath`, `measurable_constructPath_stopped`,
  `stronglyMeasurable_integral_pathLaw`.
- **Strong Markov property (`\eqref{eqn_tau}`)**: `strongMarkov_rightContFiltration_setIntegral`,
  `strongMarkov_rightContFiltration`, `rawNatFiltration`, `rawNatFiltration_apply`,
  `rawNatFiltration_le_rightContFiltration`, `augmentedNatFiltration`,
  `augmentedNatFiltration_apply`, `augmentedNatFiltration_le_rightContFiltration`,
  `measurable_constructPath_augmentedNatFiltration`,
  `strongMarkov_augmentedNatFiltration_setIntegral`, `strongMarkov_augmentedNatFiltration`.

## Source correspondence

- `aap-template.tex`, `\label{sec_details}` (Section 6.4):
  `tailVertices`, `map_tailVertices`, `indep_stoppedMarkSigma_tailVertices`,
  `indep_stoppedSigma_tailVertices`, `constructPath_shift`,
  `isStronglyProgressive_constructPath`, `measurable_constructPath_stopped`,
  `strongMarkov_rightContFiltration_setIntegral`, `strongMarkov_rightContFiltration`
  (`\eqref{eqn_tau}`), `rawNatFiltration`, `augmentedNatFiltration`,
  `augmentedNatFiltration_le_rightContFiltration`,
  `strongMarkov_augmentedNatFiltration_setIntegral`, `strongMarkov_augmentedNatFiltration`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15344

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal Topology

attribute [local instance] instMetricSpaceStateSpace

/-! ### Unused Tail Independence, Pathwise Shift, and Strong Markov Property -/

/-- Shifted mark sequence $(V_{N+1}, V_{N+2}, \dots)$ starting at random index $N$. -/
@[expose] def tailVertices (N : MarkSpace → ℕ) (V : MarkSpace) (k : ℕ) : VertexSpace :=
  V (N V + k)

@[simp]
theorem tailVertices_apply (N : MarkSpace → ℕ) (V : MarkSpace) (k : ℕ) :
    tailVertices N V k = V (N V + k) := rfl

theorem map_tailVertices_const (n : ℕ) :
    markProdMeasure.map (tailVertices (fun _ ↦ n)) = markProdMeasure := by
  rw [markProdMeasure_def]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ ↦ vertexMeasure) (add_right_injective n)

private lemma indep_markNullSigma_left (m₂ : MeasurableSpace MarkSpace) :
    Indep markNullSigma m₂ markProdMeasure := by
  classical
  rw [Indep_iff]; intro A B hA _
  let m01 : MeasurableSpace MarkSpace :=
    { MeasurableSet' := fun S ↦ markProdMeasure S = 0 ∨ markProdMeasure Sᶜ = 0
      measurableSet_empty := Or.inl measure_empty
      measurableSet_compl := fun _ hS ↦ hS.elim (fun h0 ↦ Or.inr (by simpa using h0)) Or.inl
      measurableSet_iUnion := fun f hf ↦ by
        by_cases hex : ∃ k, markProdMeasure (f k)ᶜ = 0
        · obtain ⟨k, hk⟩ := hex
          exact Or.inr (measure_mono_null (Set.compl_subset_compl.mpr (Set.subset_iUnion f k)) hk)
        · push Not at hex
          exact Or.inl (measure_iUnion_null fun k ↦ (hf k).resolve_right (hex k)) }
  have hle : markNullSigma ≤ m01 :=
    MeasurableSpace.generateFrom_le fun _ ⟨_, _, hC0, hNC⟩ ↦ Or.inl (measure_mono_null hNC hC0)
  rcases hle A hA with h0 | h1
  · rw [measure_mono_null inter_subset_left h0, h0, zero_mul]
  · have hA1 : markProdMeasure A = 1 := by simpa using measure_of_measure_compl_eq_zero h1
    have hAB : markProdMeasure (A ∩ B) = markProdMeasure B := by
      refine le_antisymm (measure_mono inter_subset_right) ?_
      have hsub : B ⊆ (A ∩ B) ∪ Aᶜ := fun V hVB ↦
        if hVA : V ∈ A then Or.inl ⟨hVA, hVB⟩ else Or.inr hVA
      calc markProdMeasure B ≤ markProdMeasure ((A ∩ B) ∪ Aᶜ) := measure_mono hsub
        _ ≤ markProdMeasure (A ∩ B) + markProdMeasure Aᶜ := measure_union_le _ _
        _ = markProdMeasure (A ∩ B) := by simp [h1]
    rw [hAB, hA1, one_mul]

private lemma indep_sup_markNullSigma_left {m₁ m₂ : MeasurableSpace MarkSpace}
    (h12 : Indep m₁ m₂ markProdMeasure) : Indep (m₁ ⊔ markNullSigma) m₂ markProdMeasure := by
  let approxM1 : MeasurableSpace MarkSpace :=
    { MeasurableSet' := fun A ↦ ∃ A₀, MeasurableSet[m₁] A₀ ∧ A =ᵐ[markProdMeasure] A₀
      measurableSet_empty := ⟨∅, @MeasurableSet.empty _ m₁, EventuallyEqSet.rfl⟩
      measurableSet_compl := fun _ ⟨A₀, hA₀, hae⟩ ↦
        ⟨A₀ᶜ, MeasurableSet.compl (m := m₁) hA₀, hae.compl⟩
      measurableSet_iUnion := fun _ hf ↦ by
        choose A₀ hA₀ hae using hf
        exact ⟨⋃ k, A₀ k, MeasurableSet.iUnion (m := m₁) hA₀,
          EventuallyEqSet.countable_iUnion hae⟩ }
  have hsup : m₁ ⊔ markNullSigma ≤ approxM1 := sup_le (fun A hA ↦ ⟨A, hA, EventuallyEqSet.rfl⟩)
    (MeasurableSpace.generateFrom_le fun _ ⟨_, _, hC0, hNC⟩ ↦
      ⟨∅, @MeasurableSet.empty _ m₁, ae_eq_empty.mpr (measure_mono_null hNC hC0)⟩)
  rw [Indep_iff] at h12 ⊢; intro A B hA hB; obtain ⟨A₀, hA₀, hae⟩ := hsup A hA
  rw [measure_congr (hae.inter EventuallyEqSet.rfl), measure_congr hae, h12 A₀ B hA₀ hB]

theorem indep_markFiltration_tailVertices_const (n : ℕ) :
    Indep (markFiltration n)
      (MeasurableSpace.comap (tailVertices (fun _ ↦ n)) inferInstance) markProdMeasure := by
  cases n with
  | zero => exact indep_markNullSigma_left _
  | succ n =>
    refine indep_sup_markNullSigma_left ?_; rw [← IndepFun_iff_Indep]
    have hcoord : iIndepFun (fun (i : ℕ) (V : MarkSpace) ↦ V i) markProdMeasure := by
      rw [markProdMeasure_def]
      exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ vertexMeasure) fun _ ↦ measurable_id
    exact (hcoord.indepFun_set (Set.Iio (n + 1)) (Set.Ici (n + 1))
      (Set.Iio_disjoint_Ici le_rfl) fun i ↦ measurable_pi_apply i).comp
      (φ := fun (f : Set.Iio (n + 1) → VertexSpace) (i : Fin (n + 1)) ↦ f ⟨i.1, i.2⟩)
      (ψ := fun (g : Set.Ici (n + 1) → VertexSpace) (k : ℕ) ↦
        g ⟨n + 1 + k, Nat.le_add_right _ _⟩)
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

theorem measurable_tailVertices {N : MarkSpace → ℕ} (hN : IsMarkStoppingTime N) :
    @Measurable MarkSpace MarkSpace completedMarkSigma inferInstance (tailVertices N) := by
  rw [@measurable_pi_iff _ _ _ completedMarkSigma]; intro k B hB
  have heq : (fun V ↦ tailVertices N V k) ⁻¹' B =
      ⋃ n : ℕ, {V | N V = n} ∩ {V | V (n + k) ∈ B} := by
    ext V; simp only [mem_preimage, tailVertices, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨N V, rfl, h⟩, fun ⟨n, hNV, h⟩ ↦ hNV ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ (markFiltration_le n _ (hN.measurableSet_eq n)).inter
    (le_completedMarkSigma _ ((measurable_pi_apply (n + k)) hB))

private lemma measure_inter_tailVertices_preimage
    {N : MarkSpace → ℕ} (hN : IsMarkStoppingTime N) {A : Set MarkSpace}
    (hA : MeasurableSet[stoppedMarkSigma N] A) {B : Set MarkSpace} (hB : MeasurableSet B) :
    markProdMeasure (A ∩ tailVertices N ⁻¹' B) = markProdMeasure A * markProdMeasure B := by
  rw [measurableSet_stoppedMarkSigma_iff hN] at hA
  have hpart : A ∩ tailVertices N ⁻¹' B =
      ⋃ n : ℕ, (A ∩ {V | N V = n}) ∩ (tailVertices (fun _ ↦ n) ⁻¹' B) := by
    ext V; simp only [mem_inter_iff, mem_preimage, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨hVA, hVB⟩ ↦ ⟨N V, ⟨hVA, rfl⟩, hVB⟩, fun ⟨n, ⟨hVA, hNV⟩, hVB⟩ ↦ ⟨hVA, ?_⟩⟩
    rwa [show tailVertices N V = tailVertices (fun _ ↦ n) V by
      ext k; simp [tailVertices, hNV]]
  rw [hpart, measure_iUnion₀]
  · have hterm : ∀ n : ℕ,
        markProdMeasure ((A ∩ {V | N V = n}) ∩ (tailVertices (fun _ ↦ n) ⁻¹' B)) =
          markProdMeasure (A ∩ {V | N V = n}) * markProdMeasure B := fun n ↦ by
      have hind := (Indep_iff _ _ _).mp (indep_markFiltration_tailVertices_const n)
        (A ∩ {V | N V = n}) (tailVertices (fun _ ↦ n) ⁻¹' B) (hA n) ⟨B, hB, rfl⟩
      have hmeas_n : Measurable (tailVertices (fun _ ↦ n)) :=
        measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (n + k)
      rw [hind, ← Measure.map_apply hmeas_n hB, map_tailVertices_const n]
    simp_rw [hterm]; rw [ENNReal.tsum_mul_right, ← measure_iUnion₀]
    · rw [show (⋃ n : ℕ, (A ∩ {V | N V = n})) = A by ext; simp]
    · exact fun _ _ hij ↦ Disjoint.aedisjoint
        (Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hij (h1.symm.trans h2))
    · exact fun n ↦ markFiltration_le n _ (hA n)
  · exact fun _ _ hij ↦ Disjoint.aedisjoint
      (Set.disjoint_left.mpr fun _ ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩ ↦ hij (h1.symm.trans h2))
  · exact fun n ↦ (markFiltration_le n _ (hA n)).inter
      (le_completedMarkSigma _ ((measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (n + k)) hB))

/-- The unused tail $(V_{N+1}, V_{N+2}, \dots)$ at any $(\mathcal{H}_n)$-stopping time $N$
has law $\mu^{\otimes \mathbb{N}}$. -/
theorem map_tailVertices {N : MarkSpace → ℕ} (hN : IsMarkStoppingTime N) :
    markProdMeasure.map (tailVertices N) = markProdMeasure := by
  ext B hB
  have h_null : NullMeasurable (tailVertices N) markProdMeasure := measurable_tailVertices hN
  rw [Measure.map_apply_of_aemeasurable h_null.aemeasurable hB,
    ← Set.univ_inter (tailVertices N ⁻¹' B),
    measure_inter_tailVertices_preimage hN MeasurableSet.univ hB, measure_univ, one_mul]

/-- The unused tail $(V_{N+1}, V_{N+2}, \dots)$ is independent of $\mathcal{H}_N$ for every
$(\mathcal{H}_n)$-stopping time $N$. -/
theorem indep_stoppedMarkSigma_tailVertices {N : MarkSpace → ℕ} (hN : IsMarkStoppingTime N) :
    Indep (stoppedMarkSigma N)
      (MeasurableSpace.comap (tailVertices N) inferInstance) markProdMeasure := by
  have h_null : NullMeasurable (tailVertices N) markProdMeasure := measurable_tailVertices hN
  rw [Indep_iff]; rintro A _ hA ⟨B, hB, rfl⟩
  rw [measure_inter_tailVertices_preimage hN hA hB,
    ← Measure.map_apply_of_aemeasurable h_null.aemeasurable hB, map_tailVertices hN]

/-- By `\eqref{eqn_GH}`, the unused tail $(V_{N_\tau+1}, V_{N_\tau+2}, \dots)$ is independent of
$\mathcal{G}_\tau$. -/
theorem indep_stoppedSigma_tailVertices (x : StateSpace) {τ : MarkSpace → ℝ≥0}
    (hτ : IsStoppingTime (rightContFiltration x) (fun V ↦ (τ V : WithTop ℝ≥0))) :
    Indep hτ.measurableSpace
      (MeasurableSpace.comap (tailVertices (stoppedJumpCount x τ)) inferInstance)
      markProdMeasure := by
  rw [Indep_iff] at *; intro A B hA hB
  exact (Indep_iff _ _ _).mp
    (indep_stoppedMarkSigma_tailVertices (stoppedJumpCount_isMarkStoppingTime x hτ))
    A B (stoppedSigma_le_stoppedMarkSigma x hτ A hA) hB

private lemma pathEval_shift_of_zero {x : StateSpace} {V : MarkSpace} {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t < remTime x) (s : ℝ) (hs0 : 0 ≤ s) :
    pathEval x V (t + s) = pathEval (pathEval x V t) (tailVertices (fun _ ↦ 0) V) s := by
  let y := pathEval x V t; let W := tailVertices (fun _ ↦ 0) V
  have hy_eq : y = (x.1, ((circleRep x.2 + t / edgeLen x.1 : ℝ) : CircleSpace)) :=
    pathEval_of_lt_remTime ht
  have hl_pos : 0 < edgeLen x.1 := zero_lt_one.trans_le (one_le_edgeLen x.1)
  have hy_rep : circleRep y.2 = circleRep x.2 + t / edgeLen x.1 := by
    rw [hy_eq]; refine circleRep_coe_of_mem_Ico
      ⟨add_nonneg (zero_le_circleRep x.2) (div_nonneg ht0 hl_pos.le), ?_⟩
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ hl_pos]; simpa [remTime_def] using ht
  have hy_rem : remTime y = remTime x - t := by
    rw [remTime_def, remTime_def, show y.1 = x.1 by simp [hy_eq], hy_rep]
    have hne := hl_pos.ne'; field_simp [hne]; ring
  have hv : vertexAt y W = vertexAt x V := by
    ext k; cases k <;> simp [y, hy_eq, show W = V by ext; simp [W],
      vertexAt_zero, vertexAt_succ]
  have hJ : ∀ k : ℕ, jumpTime y W (k + 1) = jumpTime x V (k + 1) - t := fun k ↦ by
    induction k with
    | zero => simp [hy_rem]
    | succ k ih => rw [jumpTime_succ_succ, jumpTime_succ_succ, ih, hv]; ring
  rcases lt_or_ge s (remTime y) with hs_lt | hs_ge
  · rw [pathEval_of_lt_remTime (by linarith), pathEval_of_lt_remTime hs_lt,
      show y.1 = x.1 by simp [hy_eq], hy_rep, add_div, add_assoc]
  · have hk_pos : 1 ≤ stepIndex y W s := by
      by_contra! hk0; have := (stepIndex_eq_zero_iff hs0).mp (Nat.lt_one_iff.mp hk0); linarith
    obtain ⟨m, hm⟩ : ∃ m, stepIndex y W s = m + 1 :=
      ⟨stepIndex y W s - 1, (Nat.sub_add_cancel hk_pos).symm⟩
    have hlo_y : jumpTime y W (m + 1) ≤ s := hm ▸ jumpTime_stepIndex_le hs0
    have hhi_y : s < jumpTime y W (m + 2) := by
      change s < jumpTime y W (m + 1 + 1); rw [← hm]
      exact lt_jumpTime_stepIndex_succ y W s
    rw [pathEval_of_jumpTime (by linarith [hJ m]) (by linarith [hJ (m + 1)]),
      pathEval_of_jumpTime hlo_y hhi_y]
    simp only [hv, hJ m]; congr 3; ring

private lemma pathEval_shift_of_succ {x : StateSpace} {V : MarkSpace} {m : ℕ} {t : ℝ}
    (hlo : jumpTime x V (m + 1) ≤ t) (hhi : t < jumpTime x V (m + 2)) (s : ℝ) (hs0 : 0 ≤ s) :
    pathEval x V (t + s) = pathEval (pathEval x V t) (tailVertices (fun _ ↦ m + 1) V) s := by
  let y := pathEval x V t; let W := tailVertices (fun _ ↦ m + 1) V
  have hy_eq : y = ((vertexAt x V m, vertexAt x V (m + 1)),
      (((t - jumpTime x V (m + 1)) /
        edgeLen (vertexAt x V m, vertexAt x V (m + 1)) : ℝ) : CircleSpace)) :=
    pathEval_of_jumpTime hlo hhi
  have hy1 : y.1 = (vertexAt x V m, vertexAt x V (m + 1)) := by simp [hy_eq]
  have hl_pos : 0 < edgeLen y.1 := zero_lt_one.trans_le (one_le_edgeLen y.1)
  have hJ_step : jumpTime x V (m + 2) = jumpTime x V (m + 1) + edgeLen y.1 := by
    rw [hy1]; exact jumpTime_succ_succ x V m
  have hy_rep : circleRep y.2 = (t - jumpTime x V (m + 1)) / edgeLen y.1 := by
    rw [show y.2 = (((t - jumpTime x V (m + 1)) / edgeLen y.1 : ℝ) : CircleSpace) by simp [hy_eq]]
    exact circleRep_coe_of_mem_Ico
      ⟨div_nonneg (sub_nonneg.mpr hlo) hl_pos.le, by rw [div_lt_one hl_pos]; linarith⟩
  have hy_rem : remTime y = jumpTime x V (m + 2) - t := by
    rw [remTime_def, hy_rep]; have hne := hl_pos.ne'
    have h1 : (1 - (t - jumpTime x V (m + 1)) / edgeLen y.1) * edgeLen y.1 =
        edgeLen y.1 - (t - jumpTime x V (m + 1)) := by field_simp [hne]
    linarith
  have hv : ∀ k : ℕ, vertexAt y W k = vertexAt x V (m + 1 + k) := fun k ↦ by
    cases k with
    | zero => simp [vertexAt_zero, hy1]
    | succ k => calc vertexAt y W (k + 1) = W k := vertexAt_succ y W k
        _ = vertexAt x V (m + 1 + (k + 1)) := by
          rw [show m + 1 + (k + 1) = (m + 1 + k) + 1 by omega, vertexAt_succ]
          rfl
  have hJ : ∀ k : ℕ, jumpTime y W (k + 1) = jumpTime x V (m + 1 + (k + 1)) - t := fun k ↦ by
    induction k with
    | zero => simp [hy_rem, Nat.add_assoc]
    | succ k ih =>
      rw [jumpTime_succ_succ y W k, ih, hv k, hv (k + 1),
        show m + 1 + (k + 1 + 1) = m + 1 + k + 2 by omega,
        jumpTime_succ_succ x V (m + 1 + k),
        show m + 1 + (k + 1) = m + 1 + k + 1 by omega]
      ring
  rcases lt_or_ge s (remTime y) with hs_lt | hs_ge
  · rw [pathEval_of_jumpTime (n := m) (by linarith) (by linarith), pathEval_of_lt_remTime hs_lt]
    simp only [hy1, hy_rep, ← add_div]; congr 3; ring
  · have hk_pos : 1 ≤ stepIndex y W s := by
      by_contra! hk0; have := (stepIndex_eq_zero_iff hs0).mp (Nat.lt_one_iff.mp hk0); linarith
    obtain ⟨j, hj⟩ : ∃ j, stepIndex y W s = j + 1 :=
      ⟨stepIndex y W s - 1, (Nat.sub_add_cancel hk_pos).symm⟩
    have hlo_y : jumpTime y W (j + 1) ≤ s := hj ▸ jumpTime_stepIndex_le hs0
    have hhi_y : s < jumpTime y W (j + 2) := by
      change s < jumpTime y W (j + 1 + 1); rw [← hj]; exact lt_jumpTime_stepIndex_succ y W s
    have hidx0 : m + 1 + j = m + j + 1 := by omega
    have hidx1 : m + 1 + (j + 1) = m + j + 2 := by omega
    have hidx2 : m + 1 + (j + 2) = m + j + 3 := by omega
    have hJj := hJ j; rw [hidx1] at hJj
    have hJj1 := hJ (j + 1); rw [hidx2] at hJj1
    rw [pathEval_of_jumpTime (n := m + j + 1) (by linarith) (by linarith),
      pathEval_of_jumpTime hlo_y hhi_y]
    simp only [hv j, hv (j + 1), hJj, hidx0, hidx1, Nat.add_assoc]
    congr 3; ring

/-- Pathwise shift identity $\Theta_t X = \Psi(X(t), (V_{N_t+1}, V_{N_t+2}, \dots))$. -/
theorem constructPath_shift (x : StateSpace) (V : MarkSpace) (t : ℝ≥0) :
    (fun s : ℝ≥0 ↦ constructPath x V (t + s)) =
      (constructPath (constructPath x V t) (tailVertices (jumpCount x t) V) :
        ℝ≥0 → StateSpace) := by
  ext1 s; simp only [constructPath_apply, NNReal.coe_add]
  rw [show tailVertices (jumpCount x t) V = tailVertices (fun _ ↦ jumpCount x t V) V from rfl]
  rcases hN : jumpCount x t V with _ | m
  · exact pathEval_shift_of_zero (NNReal.coe_nonneg t)
      ((stepIndex_eq_zero_iff (NNReal.coe_nonneg t)).mp hN) (s : ℝ) (NNReal.coe_nonneg s)
  · obtain ⟨hlo, hhi⟩ := (jumpCount_eq_iff x t V (m + 1)).mp hN
    exact pathEval_shift_of_succ hlo hhi (s : ℝ) (NNReal.coe_nonneg s)

/-- Any right-continuous adapted process into `StateSpace` is strongly progressive. -/
theorem isStronglyProgressive_constructPath (x : StateSpace)
    {ℱ : Filtration ℝ≥0 completedMarkSigma}
    (hadapt : ∀ t : ℝ≥0, Measurable[ℱ t] (fun V : MarkSpace ↦ constructPath x V t)) :
    IsStronglyProgressive ℱ (fun (t : ℝ≥0) (V : MarkSpace) ↦ constructPath x V t) :=
  MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
    (fun t ↦ (hadapt t).stronglyMeasurable)
    (fun V ↦ by simpa [constructPath_apply] using (isCadlag_pathEval x V).isRightContinuous)

/-- Stopped state $X(\tau)$ is $\mathcal{G}_\tau$-measurable for any finite
$(\mathcal{G}_t)$-stopping time $\tau$. -/
theorem measurable_constructPath_stopped (x : StateSpace)
    {ℱ : Filtration ℝ≥0 completedMarkSigma}
    (hadapt : ∀ t : ℝ≥0, Measurable[ℱ t] (fun V : MarkSpace ↦ constructPath x V t))
    {τ : MarkSpace → ℝ≥0} (hτ : IsStoppingTime ℱ (fun V ↦ (τ V : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (fun V : MarkSpace ↦ constructPath x V (τ V)) := by
  convert measurable_stoppedValue (isStronglyProgressive_constructPath x hadapt) hτ using 1
  funext V; simp [stoppedValue, WithTop.untopA, WithTop.untopD, WithTop.recTopCoe]

/-- The expected path functional $y \mapsto \int F(\omega)\,P_y(d\omega)$ is strongly measurable
for every measurable $F : D([0, \infty), \mathcal{S}) \to \mathbb{R}$. -/
theorem stronglyMeasurable_integral_pathLaw {F : SkorokhodState → ℝ}
    (hF_meas : Measurable F) :
    StronglyMeasurable (fun y : StateSpace ↦ ∫ ω, F ω ∂pathLaw y) := by
  have h1 : StronglyMeasurable
      (fun y : StateSpace ↦ ∫ V, F (constructPath y V) ∂markProdMeasure) :=
    StronglyMeasurable.integral_kernel_prod_right'
      (κ := ProbabilityTheory.Kernel.const StateSpace markProdMeasure)
      (hF_meas.comp measurable_constructPath).stronglyMeasurable
  convert h1 using 1; funext y
  have hm_y : Measurable (constructPath y) :=
    measurable_constructPath.comp measurable_prodMk_left
  rw [pathLaw_eq_map y,
    integral_map hm_y.aemeasurable hF_meas.stronglyMeasurable.aestronglyMeasurable]

private lemma setIntegral_eq_integral_indicator_one_mul {A : Set MarkSpace}
    (hA : NullMeasurableSet A markProdMeasure) (f : MarkSpace → ℝ) :
    ∫ V in A, f V ∂markProdMeasure =
      ∫ V, A.indicator (fun _ ↦ (1 : ℝ)) V * f V ∂markProdMeasure := by
  have hae := hA.toMeasurable_ae_eq
  have hae_ind : (toMeasurable markProdMeasure A).indicator f =ᵐ[markProdMeasure]
      fun V ↦ A.indicator (fun _ ↦ (1 : ℝ)) V * f V := by
    filter_upwards [hae] with V hV
    by_cases hVA : V ∈ A
    · have hVB : V ∈ toMeasurable markProdMeasure A := hV.mpr hVA; simp [hVA, hVB]
    · have hVB : V ∉ toMeasurable markProdMeasure A := fun h ↦ hVA (hV.mp h); simp [hVA, hVB]
  rw [Measure.restrict_congr_set hae.symm, ← integral_indicator (measurableSet_toMeasurable _ _),
    integral_congr_ae hae_ind]

/-- Strong Markov property under $(\mathcal{G}_t)_{t \ge 0}$ in set-integral form
(`\eqref{eqn_tau}`). -/
theorem strongMarkov_rightContFiltration_setIntegral
    (x : StateSpace) {τ : MarkSpace → ℝ≥0}
    (hτ : IsStoppingTime (rightContFiltration x) (fun V ↦ (τ V : WithTop ℝ≥0)))
    {A : Set MarkSpace} (hA : MeasurableSet[hτ.measurableSpace] A)
    {F : SkorokhodState → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ ω, |F ω| ≤ C) :
    ∫ V in A,
        F (constructPath (constructPath x V (τ V)) (tailVertices (stoppedJumpCount x τ) V))
      ∂markProdMeasure =
      ∫ V in A, (∫ ω, F ω ∂pathLaw (constructPath x V (τ V))) ∂markProdMeasure := by
  let N := stoppedJumpCount x τ
  let Xτ : MarkSpace → StateSpace := fun V ↦ constructPath x V (τ V)
  let Wτ : MarkSpace → MarkSpace := tailVertices N
  let Y : MarkSpace → ℝ × StateSpace := fun V ↦ (A.indicator (fun _ ↦ (1 : ℝ)) V, Xτ V)
  have hXτ_meas : Measurable[hτ.measurableSpace] Xτ :=
    measurable_constructPath_stopped x (measurable_constructPath_rightContFiltration x) hτ
  have h1_meas : @Measurable MarkSpace ℝ hτ.measurableSpace inferInstance (fun _ ↦ (1 : ℝ)) :=
    measurable_const
  have hY_meas : Measurable[hτ.measurableSpace] Y := (h1_meas.indicator hA).prodMk hXτ_meas
  have hY_null : NullMeasurable Y markProdMeasure := hY_meas.mono hτ.measurableSpace_le le_rfl
  have hW_null : NullMeasurable Wτ markProdMeasure :=
    measurable_tailVertices (stoppedJumpCount_isMarkStoppingTime x hτ)
  have hind : Y ⟂ᵢ[markProdMeasure] Wτ := by
    rw [IndepFun_iff_Indep, Indep_iff]; intro s t hs ht
    exact (Indep_iff _ _ _).mp (indep_stoppedSigma_tailVertices x hτ) s t
      (measurable_iff_comap_le.mp hY_meas s hs) ht
  have hprod_map : markProdMeasure.map (fun V ↦ (Y V, Wτ V)) =
      (markProdMeasure.map Y).prod markProdMeasure := by
    rw [hind.map_prod_eq_prod_map_map hY_null.aemeasurable hW_null.aemeasurable,
      map_tailVertices (stoppedJumpCount_isMarkStoppingTime x hτ)]
  obtain ⟨C, hC⟩ := hF_bdd
  let Φ : (ℝ × StateSpace) × MarkSpace → ℝ := fun p ↦ p.1.1 * F (constructPath p.1.2 p.2)
  have hΦ_meas : StronglyMeasurable Φ :=
    ((measurable_fst.comp measurable_fst).mul
      (hF_meas.comp (measurable_constructPath.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable
  have hY1_int : Integrable (fun u : ℝ × StateSpace ↦ u.1) (markProdMeasure.map Y) := by
    refine (integrable_map_measure
      measurable_fst.aestronglyMeasurable hY_null.aemeasurable).mpr
      (Integrable.of_bound
        (measurable_fst.comp_aemeasurable hY_null.aemeasurable).aestronglyMeasurable 1
        (Eventually.of_forall fun V ↦ ?_))
    rw [Real.norm_eq_abs]; by_cases hVA : V ∈ A <;> simp [Y, hVA]
  have hΦ_int : Integrable Φ ((markProdMeasure.map Y).prod markProdMeasure) := by
    have hF_comp : AEStronglyMeasurable
        (fun z : (ℝ × StateSpace) × MarkSpace ↦ F (constructPath z.1.2 z.2))
        ((markProdMeasure.map Y).prod markProdMeasure) :=
      (hF_meas.comp (measurable_constructPath.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).aestronglyMeasurable
    simpa [Φ, mul_comm] using (hY1_int.comp_fst markProdMeasure).bdd_mul hF_comp
      (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hC _)
  have hΨ_str : StronglyMeasurable (fun u : ℝ × StateSpace ↦ u.1 * ∫ ω, F ω ∂pathLaw u.2) :=
    measurable_fst.stronglyMeasurable.mul
      ((stronglyMeasurable_integral_pathLaw hF_meas).comp_measurable measurable_snd)
  calc ∫ V in A, F (constructPath (Xτ V) (Wτ V)) ∂markProdMeasure
    _ = ∫ V, Φ (Y V, Wτ V) ∂markProdMeasure :=
        setIntegral_eq_integral_indicator_one_mul (hτ.measurableSpace_le A hA) _
    _ = ∫ z, Φ z ∂(markProdMeasure.map (fun V ↦ (Y V, Wτ V))) :=
        (integral_map (hY_null.aemeasurable.prodMk hW_null.aemeasurable)
          hΦ_meas.aestronglyMeasurable).symm
    _ = ∫ z, Φ z ∂((markProdMeasure.map Y).prod markProdMeasure) := by rw [hprod_map]
    _ = ∫ u, (∫ w, u.1 * F (constructPath u.2 w) ∂markProdMeasure) ∂(markProdMeasure.map Y) :=
        integral_prod Φ hΦ_int
    _ = ∫ u, u.1 * (∫ w, F (constructPath u.2 w) ∂markProdMeasure) ∂(markProdMeasure.map Y) :=
        integral_congr_ae (Eventually.of_forall fun u ↦ integral_const_mul u.1 _)
    _ = ∫ u, u.1 * (∫ ω, F ω ∂pathLaw u.2) ∂(markProdMeasure.map Y) := by
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only
        have hm_u : Measurable (constructPath u.2) :=
          measurable_constructPath.comp measurable_prodMk_left
        rw [pathLaw_eq_map u.2,
          integral_map hm_u.aemeasurable hF_meas.stronglyMeasurable.aestronglyMeasurable]
    _ = ∫ V, A.indicator (fun _ ↦ (1 : ℝ)) V * (∫ ω, F ω ∂pathLaw (Xτ V)) ∂markProdMeasure :=
        integral_map hY_null.aemeasurable hΨ_str.aestronglyMeasurable
    _ = ∫ V in A, (∫ ω, F ω ∂pathLaw (Xτ V)) ∂markProdMeasure :=
        (setIntegral_eq_integral_indicator_one_mul (hτ.measurableSpace_le A hA) _).symm

private lemma setIntegral_completion_eq {f : MarkSpace → ℝ}
    (hf : StronglyMeasurable[completedMarkSigma] f) {A : Set MarkSpace}
    (hA : NullMeasurableSet A markProdMeasure) :
    ∫ V in A, f V ∂markProdMeasure.completion = ∫ V in A, f V ∂markProdMeasure := by
  have hnull : NullMeasurable f markProdMeasure := fun s hs ↦ hf.measurable hs
  have hae_meas : AEStronglyMeasurable f markProdMeasure :=
    hnull.aemeasurable.aestronglyMeasurable
  let f' : MarkSpace → ℝ := hae_meas.mk f
  have hff' : f =ᵐ[markProdMeasure] f' := hae_meas.ae_eq_mk
  let B : Set MarkSpace := toMeasurable markProdMeasure A
  let A' : Set (NullMeasurableSpace MarkSpace markProdMeasure) := A
  let B' : Set (NullMeasurableSpace MarkSpace markProdMeasure) := B
  have hae_A : A =ᵐ[markProdMeasure] B := hA.toMeasurable_ae_eq.symm
  have hmu : (markProdMeasure.completion.restrict B').trim le_completedMarkSigma =
      markProdMeasure.restrict B :=
    Measure.ext (α := MarkSpace) fun s hs ↦
      (trim_measurableSet_eq le_completedMarkSigma hs).trans <| by
        let s' : Set (NullMeasurableSpace MarkSpace markProdMeasure) := s
        change (markProdMeasure.completion.restrict B') s' = (markProdMeasure.restrict B) s
        exact (Measure.restrict_apply
          (m0 := completedMarkSigma) (le_completedMarkSigma s hs)).trans
          ((Measure.completion_apply markProdMeasure (s' ∩ B')).trans
            (Measure.restrict_apply (m0 := inferInstance) hs).symm)
  have hae_A' : A' =ᵐ[markProdMeasure.completion] B' := hae_A
  have hff'_comp : (f : NullMeasurableSpace MarkSpace markProdMeasure → ℝ) =ᵐ[
      markProdMeasure.completion] f' := hff'
  calc ∫ V in A', f V ∂markProdMeasure.completion
    _ = ∫ V in B', f V ∂markProdMeasure.completion := by rw [Measure.restrict_congr_set hae_A']
    _ = ∫ V in B', f' V ∂markProdMeasure.completion :=
        integral_congr_ae (ae_restrict_of_ae hff'_comp)
    _ = ∫ V, f' V ∂((markProdMeasure.completion.restrict B').trim le_completedMarkSigma) :=
        integral_trim le_completedMarkSigma hae_meas.stronglyMeasurable_mk
    _ = ∫ V in B, f' V ∂markProdMeasure := by rw [hmu]; rfl
    _ = ∫ V in A, f' V ∂markProdMeasure := by rw [Measure.restrict_congr_set hae_A.symm]
    _ = ∫ V in A, f V ∂markProdMeasure := integral_congr_ae (ae_restrict_of_ae hff'.symm)

private lemma strongMarkov_condExp_of_setIntegral (x : StateSpace)
    {ℱ : Filtration ℝ≥0 completedMarkSigma}
    (hadapt : ∀ t : ℝ≥0, Measurable[ℱ t] (fun V : MarkSpace ↦ constructPath x V t))
    {τ : MarkSpace → ℝ≥0} (hτ : IsStoppingTime ℱ (fun V ↦ (τ V : WithTop ℝ≥0)))
    (hN_st : IsMarkStoppingTime (stoppedJumpCount x τ))
    {F : SkorokhodState → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ ω, |F ω| ≤ C)
    (hset : ∀ {A : Set MarkSpace}, MeasurableSet[hτ.measurableSpace] A →
      ∫ V in A,
          F (constructPath (constructPath x V (τ V)) (tailVertices (stoppedJumpCount x τ) V))
        ∂markProdMeasure =
        ∫ V in A, (∫ ω, F ω ∂pathLaw (constructPath x V (τ V))) ∂markProdMeasure) :
    (markProdMeasure.completion)[fun V : NullMeasurableSpace MarkSpace markProdMeasure ↦
      F (constructPath (constructPath x V (τ V)) (tailVertices (stoppedJumpCount x τ) V)) |
      hτ.measurableSpace] =ᵐ[markProdMeasure]
      fun V ↦ ∫ ω, F ω ∂pathLaw (constructPath x V (τ V)) := by
  obtain ⟨C, hC⟩ := hF_bdd
  let mτ : MeasurableSpace (NullMeasurableSpace MarkSpace markProdMeasure) := hτ.measurableSpace
  have hfin_comp : IsFiniteMeasure markProdMeasure.completion :=
    ⟨by change markProdMeasure Set.univ < ⊤; exact measure_lt_top markProdMeasure Set.univ⟩
  have hsf_trim :
      SigmaFinite (markProdMeasure.completion.trim (hm := hτ.measurableSpace_le)) :=
    ⟨⟨fun _ ↦ Set.univ, fun _ ↦ trivial, fun _ ↦ by
      rw [trim_measurableSet_eq (m := mτ) (m0 := completedMarkSigma)
        hτ.measurableSpace_le (@MeasurableSet.univ _ mτ)]
      exact measure_lt_top markProdMeasure Set.univ, iUnion_const _⟩⟩
  let lhs : MarkSpace → ℝ := fun V ↦
    F (constructPath (constructPath x V (τ V)) (tailVertices (stoppedJumpCount x τ) V))
  let rhs : MarkSpace → ℝ := fun V ↦ ∫ ω, F ω ∂pathLaw (constructPath x V (τ V))
  have hXτ_meas : Measurable[hτ.measurableSpace] (fun V ↦ constructPath x V (τ V)) :=
    measurable_constructPath_stopped x hadapt hτ
  have hlhs_str : StronglyMeasurable[completedMarkSigma] lhs :=
    (hF_meas.comp (measurable_constructPath.comp
      ((hXτ_meas.mono hτ.measurableSpace_le le_rfl).prodMk
        (measurable_tailVertices hN_st)))).stronglyMeasurable
  have hrhs_str_τ : StronglyMeasurable[hτ.measurableSpace] rhs :=
    (stronglyMeasurable_integral_pathLaw hF_meas).comp_measurable hXτ_meas
  have hrhs_str : StronglyMeasurable[completedMarkSigma] rhs :=
    hrhs_str_τ.mono hτ.measurableSpace_le
  have hlhs_int : Integrable lhs markProdMeasure.completion :=
    @Integrable.of_bound (NullMeasurableSpace MarkSpace markProdMeasure) ℝ completedMarkSigma _
      markProdMeasure.completion hfin_comp lhs hlhs_str.aestronglyMeasurable C
      (Eventually.of_forall fun V ↦ by simpa [lhs, Real.norm_eq_abs] using hC _)
  have hrhs_int : Integrable rhs markProdMeasure.completion :=
    @Integrable.of_bound (NullMeasurableSpace MarkSpace markProdMeasure) ℝ completedMarkSigma _
      markProdMeasure.completion hfin_comp rhs hrhs_str.aestronglyMeasurable C
      (Eventually.of_forall fun V ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_integral_le_integral_abs).trans
          ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const C) (Eventually.of_forall hC)).trans_eq (by simp)))
  refine ((@ae_eq_condExp_of_forall_setIntegral_eq
      (NullMeasurableSpace MarkSpace markProdMeasure) ℝ _ _ _ _ _ _
      hτ.measurableSpace_le hsf_trim lhs rhs hlhs_int
      (fun s _ _ ↦ hrhs_int.integrableOn) (fun s hs _ ↦ ?_) hrhs_str_τ.aestronglyMeasurable) :
    (rhs : NullMeasurableSpace MarkSpace markProdMeasure → ℝ) =ᵐ[markProdMeasure.completion]
      (markProdMeasure.completion)[lhs | hτ.measurableSpace]).symm
  rw [setIntegral_completion_eq hrhs_str (hτ.measurableSpace_le s hs),
    setIntegral_completion_eq hlhs_str (hτ.measurableSpace_le s hs)]
  exact (hset hs).symm

/-- Strong Markov property under $(\mathcal{G}_t)_{t \ge 0}$ in conditional expectation form
(`\eqref{eqn_tau}`). -/
theorem strongMarkov_rightContFiltration
    (x : StateSpace) {τ : MarkSpace → ℝ≥0}
    (hτ : IsStoppingTime (rightContFiltration x) (fun V ↦ (τ V : WithTop ℝ≥0)))
    {F : SkorokhodState → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ ω, |F ω| ≤ C) :
    (markProdMeasure.completion)[fun V : NullMeasurableSpace MarkSpace markProdMeasure ↦
      F (constructPath (constructPath x V (τ V)) (tailVertices (stoppedJumpCount x τ) V)) |
      hτ.measurableSpace] =ᵐ[markProdMeasure]
      fun V ↦ ∫ ω, F ω ∂pathLaw (constructPath x V (τ V)) :=
  strongMarkov_condExp_of_setIntegral x (measurable_constructPath_rightContFiltration x) hτ
    (stoppedJumpCount_isMarkStoppingTime x hτ) hF_meas hF_bdd
    (strongMarkov_rightContFiltration_setIntegral x hτ · hF_meas hF_bdd)

/-- Raw natural filtration $\mathcal{F}_t^0 = \sigma(X(s) : 0 \le s \le t)$ of the process $X$. -/
@[expose] noncomputable def rawNatFiltration (x : StateSpace) :
    Filtration ℝ≥0 completedMarkSigma where
  seq t := ⨆ s ≤ t,
    MeasurableSpace.comap (fun V : MarkSpace ↦ constructPath x V s) inferInstance
  mono' _ _ hst := biSup_mono fun _ h ↦ h.trans hst
  le' t := iSup₂_le fun s hst ↦
    (measurable_iff_comap_le.mp (measurable_constructPath_rightContFiltration x s)).trans
      ((rightContFiltration_mono x hst).trans (rightContFiltration_le x t))

theorem rawNatFiltration_apply (x : StateSpace) (t : ℝ≥0) :
    rawNatFiltration x t =
      ⨆ s ≤ t, MeasurableSpace.comap
        (fun V : MarkSpace ↦ constructPath x V s) inferInstance := rfl

theorem rawNatFiltration_le_rightContFiltration (x : StateSpace) (t : ℝ≥0) :
    rawNatFiltration x t ≤ rightContFiltration x t :=
  iSup₂_le fun s hst ↦
    (measurable_iff_comap_le.mp (measurable_constructPath_rightContFiltration x s)).trans
      (rightContFiltration_mono x hst)

/-- Usual augmented natural filtration $\mathcal{F}_t = \bigcap_{u > t} (\mathcal{F}_u^0 \vee
\sigma(\mathcal{N}))$. -/
@[expose] noncomputable def augmentedNatFiltration (x : StateSpace) :
    Filtration ℝ≥0 completedMarkSigma where
  seq t := ⨅ u > t, (rawNatFiltration x u ⊔ markNullSigma)
  mono' _ _ hst := le_iInf₂ fun u hu ↦ iInf₂_le u (hst.trans_lt hu)
  le' t := let ⟨u, hu⟩ := exists_gt t; iInf₂_le_of_le u hu
    (sup_le ((rawNatFiltration x).le u) markNullSigma_le_completedMarkSigma)

theorem augmentedNatFiltration_apply (x : StateSpace) (t : ℝ≥0) :
    augmentedNatFiltration x t = ⨅ u > t, (rawNatFiltration x u ⊔ markNullSigma) := rfl

theorem augmentedNatFiltration_le_rightContFiltration (x : StateSpace) (t : ℝ≥0) :
    augmentedNatFiltration x t ≤ rightContFiltration x t := by
  rw [← rightContFiltration_rightContinuous x t]
  refine le_iInf fun m ↦ ?_
  let u : ℝ≥0 := t + ⟨1 / ((m : ℝ) + 1), by positivity⟩
  have htu : t < u := by
    rw [← NNReal.coe_lt_coe]; change (t : ℝ) < (t : ℝ) + 1 / ((m : ℝ) + 1)
    linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
  refine iInf₂_le_of_le u htu (sup_le (rawNatFiltration_le_rightContFiltration x u)
    (MeasurableSpace.generateFrom_le fun N ⟨B, hB, hB0, hNB⟩ ↦ ?_))
  rw [rightContFiltration_apply,
    measurableSet_stoppedMarkSigma_iff (jumpCount_isMarkStoppingTime x u)]
  exact fun n ↦ measurableSet_markFiltration_of_mem_markNullSets n
    ⟨B, hB, hB0, inter_subset_left.trans hNB⟩

theorem measurable_constructPath_augmentedNatFiltration (x : StateSpace) (t : ℝ≥0) :
    Measurable[augmentedNatFiltration x t] (fun V : MarkSpace ↦ constructPath x V t) :=
  measurable_iff_comap_le.mpr (le_iInf₂ fun u hu ↦ le_trans
    (le_iSup₂ (f := fun s (_ : s ≤ u) ↦
      MeasurableSpace.comap (fun V : MarkSpace ↦ constructPath x V s) inferInstance) t hu.le)
    le_sup_left)

/-- Strong Markov property under the usual augmented natural filtration
$(\mathcal{F}_t)_{t \ge 0}$ in set-integral form. -/
theorem strongMarkov_augmentedNatFiltration_setIntegral
    (x : StateSpace) {τ : MarkSpace → ℝ≥0}
    (hτ : IsStoppingTime (augmentedNatFiltration x) (fun V ↦ (τ V : WithTop ℝ≥0)))
    {A : Set MarkSpace} (hA : MeasurableSet[hτ.measurableSpace] A)
    {F : SkorokhodState → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ ω, |F ω| ≤ C) :
    ∫ V in A,
        F (constructPath (constructPath x V (τ V)) (tailVertices (stoppedJumpCount x τ) V))
      ∂markProdMeasure =
      ∫ V in A, (∫ ω, F ω ∂pathLaw (constructPath x V (τ V))) ∂markProdMeasure :=
  strongMarkov_rightContFiltration_setIntegral x
    (fun t ↦ augmentedNatFiltration_le_rightContFiltration x t _ (hτ t))
    ⟨(iSup_mono fun t ↦ augmentedNatFiltration_le_rightContFiltration x t) _ hA.1,
      fun t ↦ augmentedNatFiltration_le_rightContFiltration x t _ (hA.2 t)⟩ hF_meas hF_bdd

/-- Strong Markov property under the usual augmented natural filtration
$(\mathcal{F}_t)_{t \ge 0}$ in conditional expectation form. -/
theorem strongMarkov_augmentedNatFiltration
    (x : StateSpace) {τ : MarkSpace → ℝ≥0}
    (hτ : IsStoppingTime (augmentedNatFiltration x) (fun V ↦ (τ V : WithTop ℝ≥0)))
    {F : SkorokhodState → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ ω, |F ω| ≤ C) :
    (markProdMeasure.completion)[fun V : NullMeasurableSpace MarkSpace markProdMeasure ↦
      F (constructPath (constructPath x V (τ V)) (tailVertices (stoppedJumpCount x τ) V)) |
      hτ.measurableSpace] =ᵐ[markProdMeasure]
      fun V ↦ ∫ ω, F ω ∂pathLaw (constructPath x V (τ V)) :=
  strongMarkov_condExp_of_setIntegral x (measurable_constructPath_augmentedNatFiltration x) hτ
    (stoppedJumpCount_isMarkStoppingTime x fun t ↦
      augmentedNatFiltration_le_rightContFiltration x t _ (hτ t))
    hF_meas hF_bdd (strongMarkov_augmentedNatFiltration_setIntegral x hτ · hF_meas hF_bdd)

end Papers.arxiv_2608_15344
