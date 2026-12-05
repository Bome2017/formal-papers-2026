module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Labouriau, "Markov Properties of
   $k$-Record Processes via Order Statistics", arXiv:2607.11283v2,
   https://arxiv.org/abs/2607.11283. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11283.Defs
import all Papers.arxiv_2607_11283.Defs
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.MarkovChain.StrongMarkov.Process
public import TauCeti.Probability.Independence.CondExp
public import TauCeti.Probability.Independence.DisjointBlocks

/-!
# The Vector Process of Upper Order Statistics and its Markov Property

This module formalizes Section 3.1 (`\label{subsec:vector-process}`), specifically
Proposition 3.2 (`\label{prop:vector-process-markov}`) and Proposition 3.3
(`\label{prop:vector-process-markovy}`) of Rodrigo Labouriau,
*Markov Properties of $k$-Record Processes via Order Statistics* (`arXiv:2607.11283v2`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open PaperLib.ProbabilityTheory (seqOrderStatistic seqOrderStatistic_def)
open scoped ENNReal Topology

namespace Papers.arxiv_2607_11283

/-! ### 1. Transition Kernels of the Vector Order-Statistic Processes -/

/-- The one-step transition kernel $P(y, B) = \int_{\mathbb{R}} \mathbf{1}_B(\Phi_k(y, x))\,dF(x)$
on $\mathbb{R}^k$ (`Fin k → ℝ`) for the vector process of upper order statistics
(Proposition 3.3, `\label{prop:vector-process-markovy}`). -/
noncomputable def vectorOrderStatKernel (μ : Measure ℝ) [SFinite μ] (k : ℕ) :
    Kernel (Fin k → ℝ) (Fin k → ℝ) where
  toFun y := μ.map (fun x ↦ updateUpperVec k (y, x))
  measurable' := by
    have heq : (fun y : Fin k → ℝ ↦ μ.map (fun x ↦ updateUpperVec k (y, x))) =
        (fun ν : Measure ((Fin k → ℝ) × ℝ) ↦ ν.map (updateUpperVec k)) ∘
          (fun y : Fin k → ℝ ↦ μ.map (Prod.mk y)) := by
      ext y s hs
      rw [Function.comp_apply,
        Measure.map_map (measurable_updateUpperVec k) measurable_prodMk_left]
      rfl
    rw [heq]
    exact (Measure.measurable_map _ (measurable_updateUpperVec k)).comp
      Measurable.map_prodMk_left

theorem vectorOrderStatKernel_def (μ : Measure ℝ) [SFinite μ] (k : ℕ) :
    (vectorOrderStatKernel μ k : (Fin k → ℝ) → Measure (Fin k → ℝ)) =
      fun y ↦ μ.map (fun x ↦ updateUpperVec k (y, x)) := by rfl

@[simp]
theorem vectorOrderStatKernel_apply (μ : Measure ℝ) [SFinite μ] (k : ℕ) (y : Fin k → ℝ) :
    vectorOrderStatKernel μ k y = μ.map (fun x ↦ updateUpperVec k (y, x)) := by rfl

theorem vectorOrderStatKernel_apply' (μ : Measure ℝ) [SFinite μ] (k : ℕ) (y : Fin k → ℝ)
    {B : Set (Fin k → ℝ)} (hB : MeasurableSet B) :
    vectorOrderStatKernel μ k y B = μ {x | updateUpperVec k (y, x) ∈ B} := by
  have hm : Measurable (fun x ↦ updateUpperVec k (y, x)) :=
    (measurable_updateUpperVec k).comp measurable_prodMk_left
  rw [vectorOrderStatKernel_apply, Measure.map_apply hm hB]
  rfl

theorem vectorOrderStatKernel_real_apply (μ : Measure ℝ) [SFinite μ] (k : ℕ) (y : Fin k → ℝ)
    {B : Set (Fin k → ℝ)} (hB : MeasurableSet B) :
    (vectorOrderStatKernel μ k y).real B =
      ∫ x, B.indicator (fun _ ↦ (1 : ℝ)) (updateUpperVec k (y, x)) ∂μ := by
  have hm : Measurable (fun x ↦ updateUpperVec k (y, x)) :=
    (measurable_updateUpperVec k).comp measurable_prodMk_left
  have hind : ∫ z, B.indicator (fun _ ↦ (1 : ℝ)) z ∂(vectorOrderStatKernel μ k y) =
      (vectorOrderStatKernel μ k y).real B := by
    simpa using integral_indicator_const (1 : ℝ) hB (μ := vectorOrderStatKernel μ k y)
  rw [← hind, vectorOrderStatKernel_apply,
    integral_map hm.aemeasurable (measurable_const.indicator hB).aestronglyMeasurable]

instance instIsMarkovKernelVectorOrderStatKernel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : ℕ) : IsMarkovKernel (vectorOrderStatKernel μ k) :=
  ⟨fun y ↦ by rw [vectorOrderStatKernel_apply]; infer_instance⟩

/-- The one-step transition kernel
$P(y, A) = \int_{\mathbb{R}} \mathbf{1}_A(\psi_k(y, x))\,dF(x)$ on the ordered chamber
$\mathcal{E}_k = \text{OrderedTuple } k$ (Proposition 3.2, `\label{prop:vector-process-markov}`). -/
noncomputable def orderedVectorOrderStatKernel (μ : Measure ℝ) [SFinite μ] (k : ℕ) :
    Kernel (OrderedTuple k) (OrderedTuple k) where
  toFun y := μ.map (fun x ↦ psiUpdate k (y, x))
  measurable' := by
    have heq : (fun y : OrderedTuple k ↦ μ.map (fun x ↦ psiUpdate k (y, x))) =
        (fun ν : Measure (OrderedTuple k × ℝ) ↦ ν.map (psiUpdate k)) ∘
          (fun y : OrderedTuple k ↦ μ.map (Prod.mk y)) := by
      ext y s hs
      rw [Function.comp_apply,
        Measure.map_map (measurable_psiUpdate k) measurable_prodMk_left]
      rfl
    rw [heq]
    exact (Measure.measurable_map _ (measurable_psiUpdate k)).comp
      Measurable.map_prodMk_left

theorem orderedVectorOrderStatKernel_def (μ : Measure ℝ) [SFinite μ] (k : ℕ) :
    (orderedVectorOrderStatKernel μ k : OrderedTuple k → Measure (OrderedTuple k)) =
      fun y ↦ μ.map (fun x ↦ psiUpdate k (y, x)) := by rfl

@[simp]
theorem orderedVectorOrderStatKernel_apply (μ : Measure ℝ) [SFinite μ] (k : ℕ)
    (y : OrderedTuple k) :
    orderedVectorOrderStatKernel μ k y = μ.map (fun x ↦ psiUpdate k (y, x)) := by rfl

theorem orderedVectorOrderStatKernel_apply' (μ : Measure ℝ) [SFinite μ] (k : ℕ)
    (y : OrderedTuple k) {A : Set (OrderedTuple k)} (hA : MeasurableSet A) :
    orderedVectorOrderStatKernel μ k y A = μ {x | psiUpdate k (y, x) ∈ A} := by
  have hm : Measurable (fun x ↦ psiUpdate k (y, x)) :=
    (measurable_psiUpdate k).comp measurable_prodMk_left
  rw [orderedVectorOrderStatKernel_apply, Measure.map_apply hm hA]
  rfl

theorem orderedVectorOrderStatKernel_real_apply (μ : Measure ℝ) [SFinite μ] (k : ℕ)
    (y : OrderedTuple k) {A : Set (OrderedTuple k)} (hA : MeasurableSet A) :
    (orderedVectorOrderStatKernel μ k y).real A =
      ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) (psiUpdate k (y, x)) ∂μ := by
  have hm : Measurable (fun x ↦ psiUpdate k (y, x)) :=
    (measurable_psiUpdate k).comp measurable_prodMk_left
  have hind : ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) z ∂(orderedVectorOrderStatKernel μ k y) =
      (orderedVectorOrderStatKernel μ k y).real A := by
    simpa using integral_indicator_const (1 : ℝ) hA (μ := orderedVectorOrderStatKernel μ k y)
  rw [← hind, orderedVectorOrderStatKernel_apply,
    integral_map hm.aemeasurable (measurable_const.indicator hA).aestronglyMeasurable]

instance instIsMarkovKernelOrderedVectorOrderStatKernel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : ℕ) : IsMarkovKernel (orderedVectorOrderStatKernel μ k) :=
  ⟨fun y ↦ by rw [orderedVectorOrderStatKernel_apply]; infer_instance⟩

/-! ### 2. Adaptation to $\mathcal{F}_n$ and Independence of $X_{n+1}$ -/

private theorem measurable_obsSigma_seqOrderStatistic {Ω : Type*} (X : ℕ → Ω → ℝ) (n r : ℕ) :
    Measurable[obsSigma X n] (fun ω ↦ seqOrderStatistic (fun j ↦ X j ω) n r) := by
  have hprefix : Measurable[obsSigma X n] (fun ω (i : Fin n) ↦ X i ω) :=
    comap_measurable _
  have hfn : Measurable (fun v : Fin n → ℝ ↦
      if h : 0 < r ∧ r ≤ n then TauCeti.orderStatistic ⟨r - 1, by omega⟩ v else 0) := by
    by_cases h : 0 < r ∧ r ≤ n
    · simp only [h]
      exact TauCeti.measurable_orderStatistic _
    · simp only [h]
      exact measurable_const
  have heq : (fun ω ↦ seqOrderStatistic (fun j ↦ X j ω) n r) =
      (fun v : Fin n → ℝ ↦
        if h : 0 < r ∧ r ≤ n then TauCeti.orderStatistic ⟨r - 1, by omega⟩ v else 0) ∘
      (fun ω (i : Fin n) ↦ X i ω) := by
    ext ω
    simp [seqOrderStatistic_def]
  rw [heq]
  exact hfn.comp hprefix

/-- For every $k$ and $n$, the running $k$-th largest observation $U_n$ is measurable with respect
to $\mathcal{F}_n = \sigma(X_1, \dots, X_n)$. -/
theorem measurable_obsSigma_runningKthOrderStat {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) :
    Measurable[obsSigma X n] (runningKthOrderStat X k n) := by
  rw [runningKthOrderStat_def]
  exact measurable_obsSigma_seqOrderStatistic X n (n - k + 1)

/-- For every $k$ and $n$, the vector $Y_n = (X_{n-k+1:n}, \dots, X_{n:n}) \in \mathbb{R}^k$
is measurable with respect to $\mathcal{F}_n = \sigma(X_1, \dots, X_n)$
(Section 3.1, line 192). -/
theorem measurable_obsSigma_upperOrderStatVec {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) :
    Measurable[obsSigma X n] (upperOrderStatVec X k n) := by
  refine @measurable_pi_iff Ω (Fin k) (fun _ ↦ ℝ) (obsSigma X n) _ _ |>.mpr fun i ↦ ?_
  simpa only [upperOrderStatVec_apply] using
    measurable_obsSigma_seqOrderStatistic X n (n - k + 1 + i.1)

/-- For every $n \ge k$, the ordered vector $Y_n \in \mathcal{E}_k$ is measurable with respect to
$\mathcal{F}_n = \sigma(X_1, \dots, X_n)$ (Section 3.1, line 192). -/
theorem measurable_obsSigma_upperOrderStatElem {Ω : Type*} (X : ℕ → Ω → ℝ)
    (k n : ℕ) (hkn : k ≤ n) :
    Measurable[obsSigma X n] (upperOrderStatElem X k n hkn) := by
  have heq : upperOrderStatElem X k n hkn =
      fun ω ↦ ⟨upperOrderStatVec X k n ω, monotone_upperOrderStatVec X hkn ω⟩ := by
    ext ω : 2
    exact coe_upperOrderStatElem X k n hkn ω
  rw [heq]
  exact (measurable_obsSigma_upperOrderStatVec X k n).subtype_mk

/-- For an independent sequence $(X_j)_{j \ge 0}$, the next observation $X_n$ ($X_{n+1}$ in 1-based
indexing) is independent of $\mathcal{F}_n = \sigma(X_0, \dots, X_{n-1})$
(Section 3.1, lines 247 and 282). -/
theorem indep_obs_obsSigma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hmeas : ∀ j, Measurable (X j)) (n : ℕ) :
    Indep (MeasurableSpace.comap (X n) inferInstance) (obsSigma X n) P :=
  ((IndepFun_iff_Indep _ _ P).mp (hindep.indepFun_prefix hmeas n)).symm

/-! ### 3. Proposition 3.2 (`\label{prop:vector-process-markov}`) -/

/-- **Proposition 3.2 (`\label{prop:vector-process-markov}`), bounded Borel test-function form**:
For every bounded Borel function $g : \mathcal{E}_k \to \mathbb{R}$ and every $n \ge k$,
$$\mathbb{E}[g(Y_{n+1}) \mid \mathcal{F}_n]
  = \int_{\mathbb{R}} g(\psi_k(Y_n, x))\,dF(x) \quad \text{a.s.}$$ -/
theorem condExp_upperOrderStatElem_add_one {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) {k n : ℕ} (hkn : k ≤ n)
    {g : OrderedTuple k → ℝ} (hg : Measurable g) (hb : ∃ C : ℝ, ∀ y, ‖g y‖ ≤ C) :
    P[fun ω ↦ g (upperOrderStatElem X k (n + 1) (by omega) ω) | obsSigma X n] =ᵐ[P]
      fun ω ↦ ∫ x, g (psiUpdate k (upperOrderStatElem X k n hkn ω, x)) ∂(P.map (X 0)) := by
  obtain ⟨C, hC⟩ := hb
  let f : OrderedTuple k × ℝ → ℝ := fun p ↦ g (psiUpdate k p)
  have hf : Measurable f := hg.comp (measurable_psiUpdate k)
  have hY : Measurable[obsSigma X n] (upperOrderStatElem X k n hkn) :=
    measurable_obsSigma_upperOrderStatElem X k n hkn
  have hY_amb : Measurable (upperOrderStatElem X k n hkn) :=
    hY.mono (obsSigma_le hmeas n) le_rfl
  have hint : Integrable (fun ω ↦ f (upperOrderStatElem X k n hkn ω, X n ω)) P :=
    ⟨(hf.comp (hY_amb.prodMk (hmeas n))).aestronglyMeasurable,
      .of_bounded (Filter.Eventually.of_forall fun ω ↦ hC _)⟩
  have hstep : (fun ω ↦ g (upperOrderStatElem X k (n + 1) (by omega) ω)) =
      fun ω ↦ f (upperOrderStatElem X k n hkn ω, X n ω) := by
    ext ω
    simp [f, upperOrderStatElem_add_one X hkn ω]
  rw [hstep]
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (obsSigma_le hmeas n) hY (hmeas n) (indep_obs_obsSigma hindep hmeas n)
    hf.stronglyMeasurable hint
  simpa only [f, (hident n).map_eq] using hce

/-- **Proposition 3.2 (`\label{prop:vector-process-markov}`), conditional probability form**:
For every Borel set $A \in \mathcal{B}(\mathcal{E}_k)$ and every $n \ge k$,
$$\mathbb{P}(Y_{n+1} \in A \mid \mathcal{F}_n)
  = \int_{\mathbb{R}} \mathbf{1}_A(\psi_k(Y_n, x))\,dF(x) \quad \text{a.s.}$$ -/
theorem condExp_indicator_upperOrderStatElem_add_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) {k n : ℕ} (hkn : k ≤ n)
    {A : Set (OrderedTuple k)} (hA : MeasurableSet A) :
    P[(upperOrderStatElem X k (n + 1) (by omega) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) |
        obsSigma X n] =ᵐ[P]
      fun ω ↦ ∫ x, A.indicator (fun _ ↦ (1 : ℝ))
        (psiUpdate k (upperOrderStatElem X k n hkn ω, x)) ∂(P.map (X 0)) := by
  have hb : ∃ C : ℝ, ∀ y : OrderedTuple k, ‖A.indicator (fun _ ↦ (1 : ℝ)) y‖ ≤ C :=
    ⟨1, fun y ↦ by by_cases hy : y ∈ A <;> simp [hy]⟩
  simpa only [← Set.indicator_comp_right, Function.comp_def] using
    condExp_upperOrderStatElem_add_one hindep hident hmeas hkn
      (measurable_const.indicator hA) hb

/-- **Proposition 3.2 (`\label{prop:vector-process-markov}`)**:
The ordered vector process $(Y_{k+m})_{m \ge 0}$ taking values in $\mathcal{E}_k$ is a
time-homogeneous Markov chain with respect to the shifted observation filtration
$m \mapsto \mathcal{F}_{k+m}$ and transition kernel
`orderedVectorOrderStatKernel (P.map (X 0)) k`. -/
theorem isMarkovChain_upperOrderStatElem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (k : ℕ) :
    TauCeti.Probability.IsMarkovChain (obsFiltrationShift X hmeas k)
      (fun m ↦ upperOrderStatElem X k (k + m) (Nat.le_add_right k m))
      (orderedVectorOrderStatKernel (P.map (X 0)) k) P where
  adapted m := by
    rw [obsFiltrationShift_apply]
    exact measurable_obsSigma_upperOrderStatElem X k (k + m) (Nat.le_add_right k m)
  condExp_eq m g hg hb := by
    have hce := condExp_upperOrderStatElem_add_one hindep hident hmeas
      (Nat.le_add_right k m) hg hb
    have hrew (y : OrderedTuple k) :
        ∫ z, g z ∂orderedVectorOrderStatKernel (P.map (X 0)) k y =
          ∫ x, g (psiUpdate k (y, x)) ∂(P.map (X 0)) := by
      have hm : Measurable (fun x ↦ psiUpdate k (y, x)) :=
        (measurable_psiUpdate k).comp measurable_prodMk_left
      rw [orderedVectorOrderStatKernel_apply,
        integral_map hm.aemeasurable hg.aestronglyMeasurable]
    have hstep : (fun ω ↦ g (upperOrderStatElem X k (k + (m + 1))
        (Nat.le_add_right k (m + 1)) ω)) =
        fun ω ↦ g (upperOrderStatElem X k (k + m + 1) (by omega) ω) := by
      ext ω
      congr 2
    rw [hstep]
    simpa only [obsFiltrationShift_apply, hrew] using hce

/-! ### 4. Proposition 3.3 (`\label{prop:vector-process-markovy}`) and Markov-Chain Path Laws -/

/-- **Proposition 3.3 (`\label{prop:vector-process-markovy}`), bounded Borel test-function form**:
For every bounded Borel function $g : \mathbb{R}^k \to \mathbb{R}$ and every $n \ge k$,
$$\mathbb{E}[g(Y_{n+1}) \mid \mathcal{F}_n]
  = \int_{\mathbb{R}} g(\Phi_k(Y_n, x))\,dF(x) \quad \text{a.s.}$$ -/
theorem condExp_upperOrderStatVec_add_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) {k n : ℕ} (hkn : k ≤ n)
    {g : (Fin k → ℝ) → ℝ} (hg : Measurable g) (hb : ∃ C : ℝ, ∀ y, ‖g y‖ ≤ C) :
    P[fun ω ↦ g (upperOrderStatVec X k (n + 1) ω) | obsSigma X n] =ᵐ[P]
      fun ω ↦ ∫ x, g (updateUpperVec k (upperOrderStatVec X k n ω, x)) ∂(P.map (X 0)) := by
  obtain ⟨C, hC⟩ := hb
  let f : (Fin k → ℝ) × ℝ → ℝ := fun p ↦ g (updateUpperVec k p)
  have hf : Measurable f := hg.comp (measurable_updateUpperVec k)
  have hY : Measurable[obsSigma X n] (upperOrderStatVec X k n) :=
    measurable_obsSigma_upperOrderStatVec X k n
  have hY_amb : Measurable (upperOrderStatVec X k n) :=
    hY.mono (obsSigma_le hmeas n) le_rfl
  have hint : Integrable (fun ω ↦ f (upperOrderStatVec X k n ω, X n ω)) P :=
    ⟨(hf.comp (hY_amb.prodMk (hmeas n))).aestronglyMeasurable,
      .of_bounded (Filter.Eventually.of_forall fun ω ↦ hC _)⟩
  have hstep : (fun ω ↦ g (upperOrderStatVec X k (n + 1) ω)) =
      fun ω ↦ f (upperOrderStatVec X k n ω, X n ω) := by
    ext ω
    simp [f, upperOrderStatVec_add_one X hkn ω]
  rw [hstep]
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (obsSigma_le hmeas n) hY (hmeas n) (indep_obs_obsSigma hindep hmeas n)
    hf.stronglyMeasurable hint
  simpa only [f, (hident n).map_eq] using hce

/-- **Proposition 3.3 (`\label{prop:vector-process-markovy}`), transition-kernel conditional
probability form**:
For every Borel set $B \in \mathcal{B}(\mathbb{R}^k)$ and every $n \ge k$,
$$\mathbb{P}(Y_{n+1} \in B \mid \mathcal{F}_n) = P(Y_n, B) \quad \text{a.s.},$$
where $P$ is `vectorOrderStatKernel (P.map (X 0)) k`. -/
theorem condExp_indicator_upperOrderStatVec_add_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) {k n : ℕ} (hkn : k ≤ n)
    {B : Set (Fin k → ℝ)} (hB : MeasurableSet B) :
    P[(upperOrderStatVec X k (n + 1) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | obsSigma X n] =ᵐ[P]
      fun ω ↦ (vectorOrderStatKernel (P.map (X 0)) k (upperOrderStatVec X k n ω)).real B := by
  have hb : ∃ C : ℝ, ∀ y : Fin k → ℝ, ‖B.indicator (fun _ ↦ (1 : ℝ)) y‖ ≤ C :=
    ⟨1, fun y ↦ by by_cases hy : y ∈ B <;> simp [hy]⟩
  have hlhs : (upperOrderStatVec X k (n + 1) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (upperOrderStatVec X k (n + 1) ω) := rfl
  rw [hlhs]
  refine (condExp_upperOrderStatVec_add_one hindep hident hmeas hkn
    (measurable_const.indicator hB) hb).trans ?_
  exact Filter.Eventually.of_forall fun ω ↦
    (vectorOrderStatKernel_real_apply (P.map (X 0)) k (upperOrderStatVec X k n ω) hB).symm

/-- **Proposition 3.3 (`\label{prop:vector-process-markovy}`)**:
The $\mathbb{R}^k$-valued process $(Y_{k+m})_{m \ge 0}$ is a time-homogeneous Markov chain with
respect to the shifted observation filtration $m \mapsto \mathcal{F}_{k+m}$ and transition kernel
`vectorOrderStatKernel (P.map (X 0)) k`. (Although Proposition 3.3 in the paper assumes that $F$
is continuous, the deterministic update mapping $\Phi_k = \text{updateUpperVec } k$ satisfies
$Y_{n+1} = \Phi_k(Y_n, X_{n+1})$ for all $F$, so the Markov property holds unconditionally.) -/
theorem isMarkovChain_upperOrderStatVec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (k : ℕ) :
    TauCeti.Probability.IsMarkovChain (obsFiltrationShift X hmeas k)
      (fun m ↦ upperOrderStatVec X k (k + m))
      (vectorOrderStatKernel (P.map (X 0)) k) P where
  adapted m := by
    rw [obsFiltrationShift_apply]
    exact measurable_obsSigma_upperOrderStatVec X k (k + m)
  condExp_eq m g hg hb := by
    have hce := condExp_upperOrderStatVec_add_one hindep hident hmeas
      (Nat.le_add_right k m) hg hb
    have hrew (y : Fin k → ℝ) :
        ∫ z, g z ∂vectorOrderStatKernel (P.map (X 0)) k y =
          ∫ x, g (updateUpperVec k (y, x)) ∂(P.map (X 0)) := by
      have hm : Measurable (fun x ↦ updateUpperVec k (y, x)) :=
        (measurable_updateUpperVec k).comp measurable_prodMk_left
      rw [vectorOrderStatKernel_apply,
        integral_map hm.aemeasurable hg.aestronglyMeasurable]
    have hstep : (fun ω ↦ g (upperOrderStatVec X k (k + (m + 1)) ω)) =
        fun ω ↦ g (upperOrderStatVec X k (k + m + 1) ω) := by
      ext ω
      rw [← Nat.add_assoc]
    rw [hstep]
    simpa only [obsFiltrationShift_apply, hrew] using hce

/-- General path-law lemma for a process driven by the i.i.d. sequence $X$ via a measurable
one-step update $Y_{m+1} = \varphi(Y_m, X_{k+m})$. -/
private theorem hasLaw_markovChainLaw_of_obsSigma_recursion
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (k : ℕ)
    {Y : ℕ → Ω → α} {φ : α × ℝ → α} (hφ : Measurable φ)
    {κ : Kernel α α} [IsMarkovKernel κ]
    (hκ : ∀ y, κ y = (P.map (X 0)).map (fun x ↦ φ (y, x)))
    (hY_meas : ∀ m, Measurable[obsSigma X (k + m)] (Y m))
    (hY_step : ∀ m ω, Y (m + 1) ω = φ (Y m ω, X (k + m) ω)) :
    HasLaw (fun ω m ↦ Y m ω) (TauCeti.Probability.markovChainLaw (P.map (Y 0)) κ) P := by
  have hY_amb (m : ℕ) : Measurable (Y m) :=
    (hY_meas m).mono (obsSigma_le hmeas (k + m)) le_rfl
  rw [TauCeti.Probability.hasLaw_markovChainLaw_iff (P.map (Y 0)) κ
    (fun m ↦ (hY_amb m).aemeasurable)]
  refine ⟨rfl, fun m ↦ ?_⟩
  let W : Ω → (Fin (m + 1) → α) := fun ω i ↦ Y i.1 ω
  have hW_obs : Measurable[obsSigma X (k + m)] W :=
    @measurable_pi_iff Ω (Fin (m + 1)) (fun _ ↦ α) (obsSigma X (k + m)) _ _ |>.mpr fun i ↦
      (hY_meas i.1).mono (obsSigma_mono X (Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) k))
        le_rfl
  have hW_amb : Measurable W := hW_obs.mono (obsSigma_le hmeas (k + m)) le_rfl
  have : IsFiniteMeasure (P.map (fun ω ↦ (W ω, Y (m + 1) ω))) := inferInstance
  refine Measure.ext_prod fun {A C} hA hC ↦ ?_
  rw [TauCeti.Probability.prefixLaw_compProd_apply_prod κ hY_amb m hA hC,
    Measure.map_apply (hW_amb.prodMk (hY_amb (m + 1))) (hA.prod hC)]
  have hpre : (fun ω ↦ (W ω, Y (m + 1) ω)) ⁻¹' (A ×ˢ C) =
      (Y (m + 1) ⁻¹' C) ∩ (W ⁻¹' A) := by
    ext ω
    simp [Set.mem_prod, and_comm]
  rw [hpre, ← Measure.restrict_apply (hY_amb (m + 1) hC)]
  have hstep_pre : Y (m + 1) ⁻¹' C =
      (fun ω ↦ (Y m ω, X (k + m) ω)) ⁻¹' (φ ⁻¹' C) := by
    ext ω
    simp [hY_step m ω]
  rw [hstep_pre,
    ← Measure.map_apply ((hY_amb m).prodMk (hmeas (k + m))) (hφ hC),
    TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep (obsSigma_le hmeas (k + m))
      (hY_meas m) (hmeas (k + m)) (indep_obs_obsSigma hindep hmeas (k + m)) (hW_obs hA),
    (hident (k + m)).map_eq, Measure.prod_apply (hφ hC)]
  have hfiber (y : α) : (P.map (X 0)) (Prod.mk y ⁻¹' (φ ⁻¹' C)) = κ y C := by
    have hm : Measurable (fun x ↦ φ (y, x)) := hφ.comp measurable_prodMk_left
    rw [hκ y, Measure.map_apply hm hC]
    rfl
  simp_rw [hfiber]
  rw [lintegral_map (κ.measurable_coe hC) (hY_amb m)]

/-- Path-law characterization of the $\mathbb{R}^k$-valued process $(Y_{k+m})_{m \ge 0}$:
its trajectory has law
`markovChainLaw (P.map (upperOrderStatVec X k k)) (vectorOrderStatKernel (P.map (X 0)) k)`. -/
theorem hasLaw_upperOrderStatVec_markovChainLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (k : ℕ) :
    HasLaw (fun ω m ↦ upperOrderStatVec X k (k + m) ω)
      (TauCeti.Probability.markovChainLaw (P.map (upperOrderStatVec X k k))
        (vectorOrderStatKernel (P.map (X 0)) k)) P := by
  have hY0 : upperOrderStatVec X k (k + 0) = upperOrderStatVec X k k := by rfl
  rw [← hY0]
  exact hasLaw_markovChainLaw_of_obsSigma_recursion hindep hident hmeas k
    (Y := fun m ↦ upperOrderStatVec X k (k + m))
    (measurable_updateUpperVec k)
    (fun y ↦ rfl)
    (fun m ↦ measurable_obsSigma_upperOrderStatVec X k (k + m))
    (fun m ω ↦ by
      simpa only [Nat.add_assoc] using
        upperOrderStatVec_add_one X (Nat.le_add_right k m) ω)

/-- Path-law characterization of the $\mathcal{E}_k$-valued process $(Y_{k+m})_{m \ge 0}$:
its trajectory has law `markovChainLaw (P.map (upperOrderStatElem X k k le_rfl))`
with transition kernel `orderedVectorOrderStatKernel (P.map (X 0)) k`. -/
theorem hasLaw_upperOrderStatElem_markovChainLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (k : ℕ) :
    HasLaw (fun ω m ↦ upperOrderStatElem X k (k + m) (Nat.le_add_right k m) ω)
      (TauCeti.Probability.markovChainLaw (P.map (upperOrderStatElem X k k le_rfl))
        (orderedVectorOrderStatKernel (P.map (X 0)) k)) P := by
  have hY0 : upperOrderStatElem X k (k + 0) (Nat.le_add_right k 0) =
      upperOrderStatElem X k k le_rfl := by rfl
  rw [← hY0]
  exact hasLaw_markovChainLaw_of_obsSigma_recursion hindep hident hmeas k
    (Y := fun m ↦ upperOrderStatElem X k (k + m) (Nat.le_add_right k m))
    (measurable_psiUpdate k)
    (fun y ↦ rfl)
    (fun m ↦ measurable_obsSigma_upperOrderStatElem X k (k + m) (Nat.le_add_right k m))
    (fun m ω ↦ by
      have h := upperOrderStatElem_add_one X (Nat.le_add_right k m) ω
      simpa only [Nat.add_assoc] using h)

end Papers.arxiv_2607_11283
