module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Youjia Wang, "Spectral
   partitioning for $k$-block averaging kernels of finite Markov chains", arXiv:2608.21466 (v1),
   https://arxiv.org/abs/2608.21466. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21466.Basic
public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.FDivergence.MutualInformation
public import TauCeti.Probability.Process.MarkovChain

/-!
# Pearson $\chi^2$-Divergence and Mutual Information Representations

Formalization of the probabilistic and information-theoretic representations of the one-step and
lagged weighted Frobenius objectives from Section 2.3 and Section 6.1
(`\label{sec:multi-horizon}`) of `arXiv:2608.21466v1`:

1. **Lagged Frobenius objective and conditional block pushforwards**: `frobeniusObjAt` ($F(P^t,
   \mathcal O)$), `condBlockDist` ($\pi_A = \pi(\cdot \mid A)$), and `distPushforward` ($\mu B$),
   with the algebraic expansion `frobeniusObjAt_eq_sum_chiSqExpr`.
2. **Block labels and canonical Markov-chain laws**: `blockLabel`, `blockOfLabel`, finite-state
   Pearson $\chi^2$-divergence `chiSqDiv_probVecMeasure`, and joint, marginal, and conditional
   laws of the stationary Markov chain `TauCeti.Probability.markovChainLaw`.
3. **$\chi^2$-information identities (`\label{eq:F-chi-square-information}`,
   `\label{eq:F-lag-chi-square-information}`)**:
   `frobeniusObjAt_eq_sum_chiSqDiv`, `frobeniusObjAt_eq_fMutualInfo`,
   `frobeniusObj_eq_zero_iff_indepFun`, `fMutualInfo_blockLabel_initial`, and
   `ncut_sq_eq_sub_fMutualInfo`.
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace ENNReal Topology ProbabilityTheory
open Filter Finset Matrix MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2608_21466

/-! ### 1. Lagged Frobenius Objective and Conditional Block Pushforwards -/

section CondBlock

variable {X : Type*}

/-- Conditional distribution $\pi_A := \pi(\cdot \mid A)$ on a finite block `A`. -/
noncomputable def condBlockDist [DecidableEq X] (π : X → ℝ) (A : Finset X) (x : X) : ℝ :=
  if x ∈ A then π x / ∑ z ∈ A, π z else 0

lemma condBlockDist_def [DecidableEq X] (π : X → ℝ) (A : Finset X) :
    condBlockDist π A = fun x ↦ if x ∈ A then π x / ∑ z ∈ A, π z else 0 := by rfl

@[simp, grind =]
lemma condBlockDist_apply [DecidableEq X] (π : X → ℝ) (A : Finset X) (x : X) :
    condBlockDist π A x = if x ∈ A then π x / ∑ z ∈ A, π z else 0 := by rfl

lemma sum_condBlockDist_pos {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x) {A : Finset X}
    (hA : A.Nonempty) : 0 < ∑ z ∈ A, π z := by
  obtain ⟨x₀, hx₀⟩ := hA
  exact lt_of_lt_of_le (hπ_pos x₀) (single_le_sum (fun z _ ↦ (hπ_pos z).le) hx₀)

end CondBlock

section LaggedFrobenius

variable {X : Type*} [Fintype X]

/-- Lag-$t$ weighted Frobenius objective
$F(P^t, \mathcal O) = \|G_{\mathcal O} P^t - \Pi\|_{F,\pi}^2$. -/
noncomputable def frobeniusObjAt [DecidableEq X] (P : Matrix X X ℝ) (π : X → ℝ) (t : ℕ)
    (O : Finpartition (Finset.univ : Finset X)) : ℝ :=
  weightedFrobeniusNormSq π (gibbsKernelOfPart π O * P ^ t - stationaryProj π)

lemma frobeniusObjAt_def [DecidableEq X] (P : Matrix X X ℝ) (π : X → ℝ) (t : ℕ)
    (O : Finpartition (Finset.univ : Finset X)) : frobeniusObjAt P π t O =
      weightedFrobeniusNormSq π (gibbsKernelOfPart π O * P ^ t - stationaryProj π) := by rfl

lemma frobeniusObjAt_zero [DecidableEq X] (P : Matrix X X ℝ) (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) :
    frobeniusObjAt P π 0 O = weightedFrobeniusNormSq π (centeredGibbs π O) := by
  rw [frobeniusObjAt_def, pow_zero, Matrix.mul_one, centeredGibbs_def]

lemma frobeniusObjAt_one [DecidableEq X] (P : Matrix X X ℝ) (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) :
    frobeniusObjAt P π 1 O = frobeniusObj P π O := by
  rw [frobeniusObjAt_def, pow_one, frobeniusObj_def]

lemma frobeniusObjAt_nonneg [DecidableEq X] (P : Matrix X X ℝ) {π : X → ℝ}
    (hπ_pos : ∀ x, 0 < π x) (t : ℕ) (O : Finpartition (Finset.univ : Finset X)) :
    0 ≤ frobeniusObjAt P π t O := weightedFrobeniusNormSq_nonneg hπ_pos _

lemma frobeniusObjAt_zero_eq [DecidableEq X] (P : Matrix X X ℝ) {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) :
    frobeniusObjAt P π 0 O = (O.parts.card : ℝ) - 1 := by
  have hQ_adj : weightedAdjoint π (centeredGibbs π O) = centeredGibbs π O :=
    (isReversibleMeasure_iff_weightedAdjoint_eq hπ_pos _).mp
      (isReversibleMeasure_centeredGibbs π O)
  rw [frobeniusObjAt_zero, weightedFrobeniusNormSq_def,
    weightedFrobeniusInner_eq_trace_weightedAdjoint_mul, hQ_adj,
    centeredGibbs_mul_self hπ_pos O hπ, trace_centeredGibbs hπ_pos O hπ]

lemma isProbDist_condBlockDist [DecidableEq X] {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {A : Finset X} (hA : A.Nonempty) : IsProbDist (condBlockDist π A) := by
  have hmass_pos : 0 < ∑ z ∈ A, π z := sum_condBlockDist_pos hπ_pos hA
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ A
    · simp only [condBlockDist_apply, hx, ↓reduceIte]
      exact div_nonneg (hπ_pos x).le hmass_pos.le
    · simp [condBlockDist_apply, hx]
  · simp only [condBlockDist_apply, Finset.sum_ite_mem, Finset.univ_inter, ← sum_div,
      div_self hmass_pos.ne']

/-- Row pushforward $(\mu B)(y) = \sum_x \mu(x) B(x, y)$ of a weight vector `μ` through `B`. -/
def distPushforward (μ : X → ℝ) (B : Matrix X X ℝ) (y : X) : ℝ :=
  ∑ x : X, μ x * B x y

lemma distPushforward_def (μ : X → ℝ) (B : Matrix X X ℝ) :
    distPushforward μ B = fun y ↦ ∑ x : X, μ x * B x y := by rfl

@[simp, grind =]
lemma distPushforward_apply (μ : X → ℝ) (B : Matrix X X ℝ) (y : X) :
    distPushforward μ B y = ∑ x : X, μ x * B x y := by rfl

lemma distPushforward_eq_vecMul (μ : X → ℝ) (B : Matrix X X ℝ) :
    distPushforward μ B = μ ᵥ* B := by
  ext y; simp [distPushforward_apply, Matrix.vecMul, dotProduct]

lemma distPushforward_one [DecidableEq X] (μ : X → ℝ) :
    distPushforward μ (1 : Matrix X X ℝ) = μ := by
  rw [distPushforward_eq_vecMul, Matrix.vecMul_one]

lemma isProbDist_distPushforward {μ : X → ℝ} (hμ : IsProbDist μ) {B : Matrix X X ℝ}
    (hB : IsStochasticMatrix B) : IsProbDist (distPushforward μ B) := by
  rw [distPushforward_eq_vecMul]; exact hB.vecMul_isProbDist hμ

lemma isProbDist_distPushforward_condBlock [DecidableEq X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x) (t : ℕ)
    {A : Finset X} (hA : A.Nonempty) :
    IsProbDist (distPushforward (condBlockDist π A) (P ^ t)) :=
  isProbDist_distPushforward (isProbDist_condBlockDist hπ_pos hA) (hP.pow t)

lemma ncut_nonneg_of_nonneg [DecidableEq X] {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {B : Matrix X X ℝ} (hB : ∀ x y, 0 ≤ B x y) (O : Finpartition (Finset.univ : Finset X)) :
    0 ≤ ncut π B O := by
  rw [ncut_def]
  refine sum_nonneg fun A _ ↦ div_nonneg ?_ (sum_nonneg fun x _ ↦ (hπ_pos x).le)
  rw [kernelFlow_def]
  exact sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ mul_nonneg (hπ_pos x).le (hB x y)

lemma gibbsKernelOfPart_mul_apply_eq_distPushforward [DecidableEq X] (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) (B : Matrix X X ℝ) (x y : X) :
    (gibbsKernelOfPart π O * B) x y = distPushforward (condBlockDist π (O.part x)) B y := by
  rw [Matrix.mul_apply, distPushforward_apply]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [gibbsKernelOfPart_apply, condBlockDist_apply]
  have hiff : O.part z = O.part x ↔ z ∈ O.part x :=
    O.part_eq_iff_mem (O.part_mem.mpr (mem_univ x))
  by_cases hz : z ∈ O.part x
  · simp [hiff.mpr hz, hz]
  · simp [mt hiff.mp hz, hz]

lemma gibbsKernelOfPart_mul_apply_of_mem [DecidableEq X] (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) (B : Matrix X X ℝ) {A : Finset X}
    (hA : A ∈ O.parts) {x : X} (hx : x ∈ A) (y : X) :
    (gibbsKernelOfPart π O * B) x y = distPushforward (condBlockDist π A) B y := by
  rw [gibbsKernelOfPart_mul_apply_eq_distPushforward, O.part_eq_of_mem hA hx]

lemma weightedFrobeniusNormSq_gibbsKernelOfPart_mul_sub [DecidableEq X] {π : X → ℝ}
    (B : Matrix X X ℝ) (O : Finpartition (Finset.univ : Finset X)) :
    weightedFrobeniusNormSq π (gibbsKernelOfPart π O * B - stationaryProj π) =
      ∑ A ∈ O.parts, (∑ x ∈ A, π x) *
        ∑ y : X, (distPushforward (condBlockDist π A) B y - π y) ^ 2 / π y := by
  rw [weightedFrobeniusNormSq_eq_sum]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset X)) (t := O.parts)
    (g := O.part) (f := fun x ↦ ∑ y : X, (π x / π y) *
      ((gibbsKernelOfPart π O * B - stationaryProj π) x y) ^ 2)
    (fun x _ ↦ O.part_mem.mpr (mem_univ x))
  rw [← hfib]
  refine sum_congr rfl fun A hA ↦ ?_
  have hfilt : ∑ x ∈ univ.filter (fun x ↦ O.part x = A), ∑ y : X, (π x / π y) *
        ((gibbsKernelOfPart π O * B - stationaryProj π) x y) ^ 2 =
      ∑ x ∈ A, ∑ y : X, π x *
        ((distPushforward (condBlockDist π A) B y - π y) ^ 2 / π y) := by
    refine sum_congr (by ext x; simp [O.part_eq_iff_mem hA]) fun x hx ↦
      sum_congr rfl fun y _ ↦ ?_
    simp only [Matrix.sub_apply, stationaryProj_apply,
      gibbsKernelOfPart_mul_apply_of_mem π O B hA hx y]
    ring
  rw [hfilt]; simp_rw [← mul_sum]; rw [← sum_mul]

/-- Algebraic chi-square expansion of the lag-$t$ Frobenius objective:
$F(P^t, \mathcal O) = \sum_{B \in \mathcal O} \pi(B) \sum_y ((\pi_B P^t)(y) - \pi(y))^2 / \pi(y)$.
-/
theorem frobeniusObjAt_eq_sum_chiSqExpr [DecidableEq X] (P : Matrix X X ℝ) (π : X → ℝ)
    (t : ℕ) (O : Finpartition (Finset.univ : Finset X)) :
    frobeniusObjAt P π t O =
      ∑ B ∈ O.parts, (∑ x ∈ B, π x) *
        ∑ y : X, (distPushforward (condBlockDist π B) (P ^ t) y - π y) ^ 2 / π y := by
  rw [frobeniusObjAt_def, weightedFrobeniusNormSq_gibbsKernelOfPart_mul_sub]

/-- Algebraic chi-square expansion of the one-step Frobenius objective $F(\mathcal O)$. -/
theorem frobeniusObj_eq_sum_chiSqExpr [DecidableEq X] (P : Matrix X X ℝ) (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) :
    frobeniusObj P π O =
      ∑ B ∈ O.parts, (∑ x ∈ B, π x) *
        ∑ y : X, (distPushforward (condBlockDist π B) P y - π y) ^ 2 / π y := by
  rw [← frobeniusObjAt_one, frobeniusObjAt_eq_sum_chiSqExpr, pow_one]

end LaggedFrobenius

/-! ### 2. Block Labels, Finite-State $\chi^2$-Divergence, and Markov-Chain Laws -/

section BlockLabels

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Canonical finite block label $Z(x) \in \mathrm{Fin}\,k$ sending a state `x : X` to the index
of its partition block `O.part x`. -/
noncomputable def blockLabel (O : Finpartition (Finset.univ : Finset X)) (x : X) :
    Fin O.parts.card :=
  O.parts.equivFin ⟨O.part x, O.part_mem.mpr (mem_univ x)⟩

lemma blockLabel_def (O : Finpartition (Finset.univ : Finset X)) :
    blockLabel O = fun x ↦ O.parts.equivFin ⟨O.part x, O.part_mem.mpr (mem_univ x)⟩ := by rfl

lemma blockLabel_apply (O : Finpartition (Finset.univ : Finset X)) (x : X) :
    blockLabel O x = O.parts.equivFin ⟨O.part x, O.part_mem.mpr (mem_univ x)⟩ := by rfl

/-- Partition block $O_i \in \mathcal O$ corresponding to label `i : Fin O.parts.card`. -/
noncomputable def blockOfLabel (O : Finpartition (Finset.univ : Finset X))
    (i : Fin O.parts.card) : Finset X :=
  (O.parts.equivFin.symm i).1

lemma blockOfLabel_def (O : Finpartition (Finset.univ : Finset X)) :
    blockOfLabel O = fun i ↦ (O.parts.equivFin.symm i).1 := by rfl

lemma blockOfLabel_apply (O : Finpartition (Finset.univ : Finset X)) (i : Fin O.parts.card) :
    blockOfLabel O i = (O.parts.equivFin.symm i).1 := by rfl

lemma blockOfLabel_mem_parts (O : Finpartition (Finset.univ : Finset X))
    (i : Fin O.parts.card) : blockOfLabel O i ∈ O.parts :=
  (O.parts.equivFin.symm i).2

lemma blockOfLabel_nonempty (O : Finpartition (Finset.univ : Finset X))
    (i : Fin O.parts.card) : (blockOfLabel O i).Nonempty :=
  O.nonempty_of_mem_parts (blockOfLabel_mem_parts O i)

@[simp]
lemma blockLabel_eq_iff (O : Finpartition (Finset.univ : Finset X)) (x : X)
    (i : Fin O.parts.card) : blockLabel O x = i ↔ x ∈ blockOfLabel O i := by
  rw [blockLabel_apply, blockOfLabel_apply, ← O.parts.equivFin.eq_symm_apply]
  refine ⟨fun h ↦ ?_, fun hx ↦ Subtype.ext (O.part_eq_of_mem (O.parts.equivFin.symm i).2 hx)⟩
  rw [← congrArg Subtype.val h]; exact O.mem_part_self.mpr (mem_univ x)

@[simp]
lemma blockOfLabel_blockLabel (O : Finpartition (Finset.univ : Finset X)) (x : X) :
    blockOfLabel O (blockLabel O x) = O.part x := by
  rw [blockOfLabel_apply, blockLabel_apply, Equiv.symm_apply_apply]

lemma blockLabel_surjective (O : Finpartition (Finset.univ : Finset X)) :
    Function.Surjective (blockLabel O) := fun i ↦ by
  obtain ⟨x, hx⟩ := blockOfLabel_nonempty O i
  exact ⟨x, (blockLabel_eq_iff O x i).mpr hx⟩

lemma sum_blockOfLabel {M : Type*} [AddCommMonoid M]
    (O : Finpartition (Finset.univ : Finset X)) (f : Finset X → M) :
    ∑ i : Fin O.parts.card, f (blockOfLabel O i) = ∑ B ∈ O.parts, f B := by
  rw [← Finset.sum_coe_sort O.parts (fun B : Finset X ↦ f B)]
  exact Finset.sum_equiv O.parts.equivFin.symm (fun _ ↦ by simp) (fun _ _ ↦ rfl)

end BlockLabels

section FiniteChiSqDiv

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

lemma probVecMeasure_ac_of_pos {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hq_pos : ∀ y, 0 < q y) :
    probVecMeasure p hp.nonneg hp.sum_eq_one ≪ probVecMeasure q hq.nonneg hq.sum_eq_one := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hqs ↦ ?_
  have hemp : s = ∅ := by
    by_contra hne
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hy0 : probVecMeasure q hq.nonneg hq.sum_eq_one {y} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hy) hqs
    rw [probVecMeasure_apply_singleton, ENNReal.ofReal_eq_zero] at hy0
    exact (hq_pos y).not_ge hy0
  simp [hemp]

lemma rnDeriv_probVecMeasure_toReal {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hq_pos : ∀ y, 0 < q y) (y : X) :
    ((probVecMeasure p hp.nonneg hp.sum_eq_one).rnDeriv
      (probVecMeasure q hq.nonneg hq.sum_eq_one) y).toReal = p y / q y := by
  have hset := Measure.setLIntegral_rnDeriv (probVecMeasure_ac_of_pos hp hq hq_pos) {y}
  rw [MeasureTheory.lintegral_singleton] at hset
  have hreal := congrArg ENNReal.toReal hset
  rw [ENNReal.toReal_mul, probVecMeasure_apply_singleton, probVecMeasure_apply_singleton,
    ENNReal.toReal_ofReal (hq_pos y).le, ENNReal.toReal_ofReal (hp.nonneg y)] at hreal
  exact eq_div_of_mul_eq (hq_pos y).ne' hreal

/-- Exact finite-sum formula for Pearson $\chi^2$-divergence between discrete probability vectors
with strictly positive reference distribution. -/
theorem chiSqDiv_probVecMeasure {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hq_pos : ∀ y, 0 < q y) :
    chiSqDiv (probVecMeasure p hp.nonneg hp.sum_eq_one)
        (probVecMeasure q hq.nonneg hq.sum_eq_one) =
      ENNReal.ofReal (∑ y : X, (p y - q y) ^ 2 / q y) := by
  rw [chiSqDiv_of_ac (probVecMeasure_ac_of_pos hp hq hq_pos), MeasureTheory.lintegral_fintype,
    ENNReal.ofReal_sum_of_nonneg fun y _ ↦ div_nonneg (sq_nonneg _) (hq_pos y).le]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [rnDeriv_probVecMeasure_toReal hp hq hq_pos y, probVecMeasure_apply_singleton,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1; field_simp [(hq_pos y).ne']

end FiniteChiSqDiv

section MarkovLaws

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

lemma stochasticMatrixKernel_one :
    stochasticMatrixKernel (1 : Matrix X X ℝ)
      (fun x y ↦ by by_cases h : x = y <;> simp [Matrix.one_apply, h])
      (fun x ↦ by simp [Matrix.one_apply]) = Kernel.id := by
  ext x : 1
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [stochasticMatrixKernel_apply_singleton, Kernel.id_apply,
    Measure.dirac_apply' _ (measurableSet_singleton y), Matrix.one_apply]
  by_cases hxy : x = y <;> simp [hxy, Set.indicator_of_notMem]

lemma stochasticMatrixKernel_comp {A B : Matrix X X ℝ}
    (hA : IsStochasticMatrix A) (hB : IsStochasticMatrix B) :
    (stochasticMatrixKernel B hB.nonneg hB.row_sum) ∘ₖ
        (stochasticMatrixKernel A hA.nonneg hA.row_sum) =
      stochasticMatrixKernel (A * B) (hA.mul hB).nonneg (hA.mul hB).row_sum := by
  ext x : 1
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Kernel.comp_apply,
    Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _),
    MeasureTheory.lintegral_fintype, stochasticMatrixKernel_apply_singleton, Matrix.mul_apply,
    ENNReal.ofReal_sum_of_nonneg fun z _ ↦ mul_nonneg (hA.nonneg x z) (hB.nonneg z y)]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [stochasticMatrixKernel_apply_singleton, stochasticMatrixKernel_apply_singleton,
    ← ENNReal.ofReal_mul (hB.nonneg z y), mul_comm (A x z) (B z y)]

lemma stochasticMatrixKernel_pow {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (t : ℕ) :
    (stochasticMatrixKernel P hP.nonneg hP.row_sum) ^ t =
      stochasticMatrixKernel (P ^ t) (hP.pow t).nonneg (hP.pow t).row_sum := by
  induction t with
  | zero =>
    simp_rw [pow_zero]; exact stochasticMatrixKernel_one.symm
  | succ t ih =>
    change ((stochasticMatrixKernel P hP.nonneg hP.row_sum) ^ t) ∘ₖ
      (stochasticMatrixKernel P hP.nonneg hP.row_sum) = _
    rw [ih, stochasticMatrixKernel_comp hP (hP.pow t)]; simp_rw [pow_succ']

lemma stochasticMatrixKernel_comp_probVecMeasure {μ : X → ℝ} (hμ : IsProbDist μ)
    {B : Matrix X X ℝ} (hB : IsStochasticMatrix B) :
    (stochasticMatrixKernel B hB.nonneg hB.row_sum) ∘ₘ
        (probVecMeasure μ hμ.nonneg hμ.sum_eq_one) =
      probVecMeasure (distPushforward μ B)
        (isProbDist_distPushforward hμ hB).nonneg
        (isProbDist_distPushforward hμ hB).sum_eq_one := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _),
    MeasureTheory.lintegral_fintype, probVecMeasure_apply_singleton, distPushforward_apply,
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (hμ.nonneg x) (hB.nonneg x y)]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [stochasticMatrixKernel_apply_singleton, probVecMeasure_apply_singleton,
    ← ENNReal.ofReal_mul (hB.nonneg x y), mul_comm (μ x) (B x y)]

/-- Stationary marginal law $\mathcal L(X_t) = \pi$ at every time `t : ℕ`. -/
theorem markovChainLaw_map_eval_eq_probVecMeasure {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {π : X → ℝ} (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π) (t : ℕ) :
    (markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
      (stochasticMatrixKernel P hP.nonneg hP.row_sum)).map (fun ω ↦ ω t) =
      probVecMeasure π hπ.nonneg hπ.sum_eq_one := by
  rw [Measure.markovChainLaw_map_eval, stochasticMatrixKernel_pow hP t,
    stochasticMatrixKernel_comp_probVecMeasure hπ (hP.pow t)]
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [probVecMeasure_apply_singleton, probVecMeasure_apply_singleton, distPushforward_eq_vecMul,
    (isStationaryMeasure_iff (P ^ t) π).mp (hstat.pow t)]

/-- Marginal law of the initial block label: $\mathbb P(Z = i) = \pi(O_i)$. -/
theorem markovChainLaw_map_blockLabel_apply_singleton {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) {π : X → ℝ} (hπ : IsProbDist π)
    (O : Finpartition (Finset.univ : Finset X)) (i : Fin O.parts.card) :
    ((markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
      (stochasticMatrixKernel P hP.nonneg hP.row_sum)).map (fun ω ↦ blockLabel O (ω 0))) {i} =
      ENNReal.ofReal (∑ x ∈ blockOfLabel O i, π x) := by
  have hm0 : Measurable (fun ω : ℕ → X ↦ ω 0) := measurable_pi_apply 0
  have hml : Measurable (blockLabel O) := Measurable.of_discrete
  rw [show (fun ω : ℕ → X ↦ blockLabel O (ω 0)) = blockLabel O ∘ (fun ω : ℕ → X ↦ ω 0) from rfl,
    ← Measure.map_map hml hm0, markovChainLaw_map_eval_zero,
    Measure.map_apply hml (measurableSet_singleton i),
    show blockLabel O ⁻¹' {i} = (blockOfLabel O i : Set X) from by
      ext x; simp [blockLabel_eq_iff],
    show (blockOfLabel O i : Set X) = ⋃ x ∈ blockOfLabel O i, ({x} : Set X) from by ext x; simp,
    measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)]
  simp_rw [probVecMeasure_apply_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hπ.nonneg x]

lemma markovChainLaw_map_blockLabel_real_singleton {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) {π : X → ℝ} (hπ : IsProbDist π)
    (O : Finpartition (Finset.univ : Finset X)) (i : Fin O.parts.card) :
    ((markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
      (stochasticMatrixKernel P hP.nonneg hP.row_sum)).map
        (fun ω ↦ blockLabel O (ω 0))).real {i} =
      ∑ x ∈ blockOfLabel O i, π x := by
  rw [Measure.real, markovChainLaw_map_blockLabel_apply_singleton hP hπ O i,
    ENNReal.toReal_ofReal (sum_nonneg fun x _ ↦ hπ.nonneg x)]

/-- Joint law of the initial block label and the time-$t$ state:
$\mathbb P(Z = i, X_t = y) = \pi(O_i) (\pi_i P^t)(y)$. -/
theorem markovChainLaw_map_blockLabel_eval_apply_singleton {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (t : ℕ) (O : Finpartition (Finset.univ : Finset X)) (i : Fin O.parts.card) (y : X) :
    ((markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
      (stochasticMatrixKernel P hP.nonneg hP.row_sum)).map
        (fun ω ↦ (blockLabel O (ω 0), ω t))) {(i, y)} =
      ENNReal.ofReal ((∑ x ∈ blockOfLabel O i, π x) *
        distPushforward (condBlockDist π (blockOfLabel O i)) (P ^ t) y) := by
  let π_meas := probVecMeasure π hπ.nonneg hπ.sum_eq_one
  let κ := stochasticMatrixKernel P hP.nonneg hP.row_sum
  change ((markovChainLaw π_meas κ).map fun ω ↦ (blockLabel O (ω 0), ω t)) {(i, y)} = _
  have hmeas : Measurable (fun ω : ℕ → X ↦ (blockLabel O (ω 0), ω t)) :=
    ((Measurable.of_discrete (f := blockLabel O)).comp (measurable_pi_apply 0)).prodMk
      (measurable_pi_apply t)
  rw [Measure.map_apply hmeas (measurableSet_singleton (i, y)), Measure.markovChainLaw_eq_comp,
    Measure.bind_apply (hmeas (measurableSet_singleton (i, y))) (Kernel.aemeasurable _),
    MeasureTheory.lintegral_fintype]
  have hker (x : X) :
      κ.markovChainKernel x ((fun ω : ℕ → X ↦ (blockLabel O (ω 0), ω t)) ⁻¹' {(i, y)}) =
        if x ∈ blockOfLabel O i then ENNReal.ofReal ((P ^ t) x y) else 0 := by
    rw [Kernel.markovChainKernel_apply]
    have hset_ae :
        ((fun ω : ℕ → X ↦ (blockLabel O (ω 0), ω t)) ⁻¹' {(i, y)} : Set (ℕ → X)) =ᵐ[
          markovChainLaw (Measure.dirac x) κ]
        if x ∈ blockOfLabel O i then {ω : ℕ → X | ω t = y} else ∅ := by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, hω, blockLabel_eq_iff]
      by_cases hx : x ∈ blockOfLabel O i <;> simp [hx]
    rw [measure_congr hset_ae]
    by_cases hx : x ∈ blockOfLabel O i
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx)),
        Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (Kernel.measurable _),
        stochasticMatrixKernel_pow hP t, stochasticMatrixKernel_apply_singleton]
    · simp [hx]
  simp_rw [hker, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, π_meas,
    probVecMeasure_apply_singleton, ← ENNReal.ofReal_mul ((hP.pow t).nonneg _ _),
    mul_comm ((P ^ t) _ y)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
    mul_nonneg (hπ_pos x).le ((hP.pow t).nonneg x y)]
  congr 1
  simp only [distPushforward_apply, condBlockDist_apply, ite_mul, zero_mul, mul_sum,
    Finset.sum_ite_mem, Finset.univ_inter]
  refine sum_congr rfl fun x _ ↦ ?_
  field_simp [(sum_condBlockDist_pos hπ_pos (blockOfLabel_nonempty O i)).ne']

lemma markovChainLaw_map_blockLabel_eval_real_singleton {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (t : ℕ) (O : Finpartition (Finset.univ : Finset X)) (i : Fin O.parts.card) (y : X) :
    ((markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
      (stochasticMatrixKernel P hP.nonneg hP.row_sum)).map
        (fun ω ↦ (blockLabel O (ω 0), ω t))).real {(i, y)} =
      (∑ x ∈ blockOfLabel O i, π x) *
        distPushforward (condBlockDist π (blockOfLabel O i)) (P ^ t) y := by
  rw [Measure.real, markovChainLaw_map_blockLabel_eval_apply_singleton hP hπ hπ_pos t O i y,
    ENNReal.toReal_ofReal]
  exact mul_nonneg (sum_nonneg fun x _ ↦ hπ.nonneg x)
    ((isProbDist_distPushforward_condBlock hP hπ_pos t (blockOfLabel_nonempty O i)).nonneg y)

/-- Conditional law identity $\mathcal L(X_t \mid Z = i) = \pi_i P^t$. -/
theorem cond_markovChainLaw_map_eval_eq_probVecMeasure {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (t : ℕ) (O : Finpartition (Finset.univ : Finset X)) (i : Fin O.parts.card) :
    (ProbabilityTheory.cond
        (markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
          (stochasticMatrixKernel P hP.nonneg hP.row_sum))
        {ω | blockLabel O (ω 0) = i}).map (fun ω ↦ ω t) =
      probVecMeasure (distPushforward (condBlockDist π (blockOfLabel O i)) (P ^ t))
        (isProbDist_distPushforward_condBlock hP hπ_pos t
          (blockOfLabel_nonempty O i)).nonneg
        (isProbDist_distPushforward_condBlock hP hπ_pos t
          (blockOfLabel_nonempty O i)).sum_eq_one := by
  let μ_chain := markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
    (stochasticMatrixKernel P hP.nonneg hP.row_sum)
  let Z : (ℕ → X) → Fin O.parts.card := fun ω ↦ blockLabel O (ω 0)
  have hZ : Measurable Z :=
    (Measurable.of_discrete (f := blockLabel O)).comp (measurable_pi_apply 0)
  change (ProbabilityTheory.cond μ_chain (Z ⁻¹' {i})).map (fun ω ↦ ω t) = _
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton y),
    ProbabilityTheory.cond_apply (hZ (measurableSet_singleton i)), probVecMeasure_apply_singleton,
    show μ_chain (Z ⁻¹' {i} ∩ (fun ω ↦ ω t) ⁻¹' {y}) =
        (μ_chain.map (fun ω ↦ (Z ω, ω t))) {(i, y)} from by
      rw [Measure.map_apply (hZ.prodMk (measurable_pi_apply t)) (measurableSet_singleton (i, y))]
      congr 1; ext ω; simp,
    show μ_chain (Z ⁻¹' {i}) = (μ_chain.map Z) {i} from by
      rw [Measure.map_apply hZ (measurableSet_singleton i)],
    markovChainLaw_map_blockLabel_apply_singleton hP hπ O i,
    markovChainLaw_map_blockLabel_eval_apply_singleton hP hπ hπ_pos t O i y]
  have hmass_pos : 0 < ∑ x ∈ blockOfLabel O i, π x :=
    sum_condBlockDist_pos hπ_pos (blockOfLabel_nonempty O i)
  have hmass_ne_zero : ENNReal.ofReal (∑ x ∈ blockOfLabel O i, π x) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; exact hmass_pos.not_ge
  rw [ENNReal.ofReal_mul hmass_pos.le, ← mul_assoc,
    ENNReal.inv_mul_cancel hmass_ne_zero ENNReal.ofReal_ne_top, one_mul]

end MarkovLaws

/-! ### 3. Chi-Square Information Identities (Sections 2.3 and 6.1) -/

section ChiSquareInformation

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma convexOn_chiSqGen : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun s : ℝ ↦ (s - 1) ^ 2) := by
  refine ⟨convex_Ici 0, fun x _ y _ u v hu hv huv ↦ ?_⟩
  have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
    (Set.mem_univ (x - 1)) (Set.mem_univ (y - 1)) hu hv huv
  simp only [smul_eq_mul] at h ⊢
  rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h

/-- Bridge between `InformationTheory.fMutualInfoRV` with generator `s ↦ (s - 1) ^ 2` and the
Pearson $\chi^2$-divergence of the joint law against the product of its marginals. -/
theorem fMutualInfoRV_sub_one_sq_eq_chiSqDiv {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {U : Ω → α} {V : Ω → β} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hU : AEMeasurable U μ) (hV : AEMeasurable V μ) :
    fMutualInfoRV (fun s : ℝ ↦ (s - 1) ^ 2) U V μ =
      chiSqDiv (μ.map fun ω ↦ (U ω, V ω)) ((μ.map U).prod (μ.map V)) := by
  have : IsProbabilityMeasure (μ.map fun ω ↦ (U ω, V ω)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hU.prodMk hV) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  rw [fMutualInfoRV_def, fMutualInfo_sub_one_sq,
    Measure.fst_map_prodMk₀ hU hV, Measure.snd_map_prodMk₀ hU hV]

/-- Section 6.1 decomposition of the lag-$t$ Frobenius objective as a $\pi$-weighted mixture of
Pearson $\chi^2$-divergences:
$F(P^t, \mathcal O) = \sum_{i=1}^k \pi(O_i)\,\chi^2(\pi_i P^t \| \pi)$. -/
theorem frobeniusObjAt_eq_sum_chiSqDiv {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (t : ℕ) (O : Finpartition (Finset.univ : Finset X)) :
    ENNReal.ofReal (frobeniusObjAt P π t O) =
      ∑ i : Fin O.parts.card, ENNReal.ofReal (∑ x ∈ blockOfLabel O i, π x) *
        chiSqDiv
          (probVecMeasure (distPushforward (condBlockDist π (blockOfLabel O i)) (P ^ t))
            (isProbDist_distPushforward_condBlock hP hπ_pos t (blockOfLabel_nonempty O i)).nonneg
            (isProbDist_distPushforward_condBlock hP hπ_pos t
              (blockOfLabel_nonempty O i)).sum_eq_one)
          (probVecMeasure π hπ.nonneg hπ.sum_eq_one) := by
  rw [frobeniusObjAt_eq_sum_chiSqExpr, ← sum_blockOfLabel O, ENNReal.ofReal_sum_of_nonneg]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_mul (sum_nonneg fun x _ ↦ (hπ_pos x).le), chiSqDiv_probVecMeasure
      (isProbDist_distPushforward_condBlock hP hπ_pos t (blockOfLabel_nonempty O i)) hπ hπ_pos]
  · exact fun i _ ↦ mul_nonneg (sum_nonneg fun x _ ↦ (hπ_pos x).le)
      (sum_nonneg fun y _ ↦ div_nonneg (sq_nonneg _) (hπ_pos y).le)

/-- Section 2.3 decomposition of the one-step Frobenius objective as a $\pi$-weighted mixture of
Pearson $\chi^2$-divergences (`\label{eq:F-chi-square-information}`):
$F(\mathcal O) = \sum_{i=1}^k \pi(O_i)\,\chi^2(\pi_i P \| \pi)$. -/
theorem frobeniusObj_eq_sum_chiSqDiv {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) :
    ENNReal.ofReal (frobeniusObj P π O) =
      ∑ i : Fin O.parts.card, ENNReal.ofReal (∑ x ∈ blockOfLabel O i, π x) *
        chiSqDiv
          (probVecMeasure (distPushforward (condBlockDist π (blockOfLabel O i)) P)
            (isProbDist_distPushforward (isProbDist_condBlockDist hπ_pos
              (blockOfLabel_nonempty O i)) hP).nonneg
            (isProbDist_distPushforward (isProbDist_condBlockDist hπ_pos
              (blockOfLabel_nonempty O i)) hP).sum_eq_one)
          (probVecMeasure π hπ.nonneg hπ.sum_eq_one) := by
  simpa only [frobeniusObjAt_one, pow_one] using
    frobeniusObjAt_eq_sum_chiSqDiv hP hπ hπ_pos 1 O

private lemma fMutualInfoRV_blockLabel_eq {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (t : ℕ) (O : Finpartition (Finset.univ : Finset X))
    (hsnd_eq : (markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
      (stochasticMatrixKernel P hP.nonneg hP.row_sum)).map (fun ω ↦ ω t) =
      probVecMeasure π hπ.nonneg hπ.sum_eq_one) :
    fMutualInfoRV (fun s : ℝ ↦ (s - 1) ^ 2)
        (fun ω ↦ blockLabel O (ω 0)) (fun ω ↦ ω t)
        (markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
          (stochasticMatrixKernel P hP.nonneg hP.row_sum)) =
      ENNReal.ofReal (frobeniusObjAt P π t O) := by
  set μ_chain := markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
    (stochasticMatrixKernel P hP.nonneg hP.row_sum)
  set Z : (ℕ → X) → Fin O.parts.card := fun ω ↦ blockLabel O (ω 0)
  set Xt : (ℕ → X) → X := fun ω ↦ ω t
  set ρ : Measure (Fin O.parts.card × X) := μ_chain.map fun ω ↦ (Z ω, Xt ω)
  have hZ : Measurable Z :=
    (Measurable.of_discrete (f := blockLabel O)).comp (measurable_pi_apply 0)
  have hXt : Measurable Xt := measurable_pi_apply t
  have : IsProbabilityMeasure ρ := ⟨by
    rw [Measure.map_apply (hZ.prodMk hXt) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hcont : Continuous fun s : ℝ ↦ (s - 1) ^ 2 := by fun_prop
  rw [fMutualInfoRV_def, show μ_chain.map (fun ω ↦ (Z ω, Xt ω)) = ρ from rfl,
    fMutualInfo_eq_sum_of_fintype convexOn_chiSqGen (by simp)
      ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) ρ,
    frobeniusObjAt_eq_sum_chiSqExpr, ← sum_blockOfLabel O]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  have hfst_i : ρ.fst.real {i} = ∑ x ∈ blockOfLabel O i, π x := by
    rw [Measure.fst_map_prodMk hZ hXt, markovChainLaw_map_blockLabel_real_singleton hP hπ O i]
  have hsnd_y (y : X) : ρ.snd.real {y} = π y := by
    rw [Measure.snd_map_prodMk hZ hXt, hsnd_eq, probVecMeasure_real_singleton]
  have hm_ne : ∑ x ∈ blockOfLabel O i, π x ≠ 0 :=
    (sum_condBlockDist_pos hπ_pos (blockOfLabel_nonempty O i)).ne'
  rw [mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [hfst_i, hsnd_y y, markovChainLaw_map_blockLabel_eval_real_singleton hP hπ hπ_pos t O i y]
  field_simp [hm_ne, (hπ_pos y).ne']

/-- Section 6.1 chi-square mutual-information representation
(`\label{eq:F-lag-chi-square-information}`):
$F(P^t, \mathcal O) = I_{\chi^2}(Z; X_t)$ for the stationary Markov chain started at $\pi$. -/
theorem frobeniusObjAt_eq_fMutualInfo {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {π : X → ℝ} (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (t : ℕ) (O : Finpartition (Finset.univ : Finset X)) :
    ENNReal.ofReal (frobeniusObjAt P π t O) =
      fMutualInfoRV (fun s : ℝ ↦ (s - 1) ^ 2)
        (fun ω ↦ blockLabel O (ω 0)) (fun ω ↦ ω t)
        (markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
          (stochasticMatrixKernel P hP.nonneg hP.row_sum)) :=
  (fMutualInfoRV_blockLabel_eq hP hπ hπ_pos t O
    (markovChainLaw_map_eval_eq_probVecMeasure hP hstat hπ t)).symm

lemma frobeniusObjAt_eq_toReal_fMutualInfo {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {π : X → ℝ} (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (t : ℕ) (O : Finpartition (Finset.univ : Finset X)) :
    frobeniusObjAt P π t O =
      (fMutualInfoRV (fun s : ℝ ↦ (s - 1) ^ 2)
        (fun ω ↦ blockLabel O (ω 0)) (fun ω ↦ ω t)
        (markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
          (stochasticMatrixKernel P hP.nonneg hP.row_sum))).toReal := by
  rw [← frobeniusObjAt_eq_fMutualInfo hP hstat hπ hπ_pos t O,
    ENNReal.toReal_ofReal (frobeniusObjAt_nonneg P hπ_pos t O)]

/-- Section 2.3 chi-square mutual-information representation
(`\label{eq:F-chi-square-information}`): $F(\mathcal O) = I_{\chi^2}(Z; X_1)$. -/
theorem frobeniusObj_eq_fMutualInfo {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {π : X → ℝ} (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (O : Finpartition (Finset.univ : Finset X)) :
    ENNReal.ofReal (frobeniusObj P π O) =
      fMutualInfoRV (fun s : ℝ ↦ (s - 1) ^ 2)
        (fun ω ↦ blockLabel O (ω 0)) (fun ω ↦ ω 1)
        (markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
          (stochasticMatrixKernel P hP.nonneg hP.row_sum)) := by
  simpa only [frobeniusObjAt_one] using frobeniusObjAt_eq_fMutualInfo hP hstat hπ hπ_pos 1 O

lemma frobeniusObj_eq_toReal_fMutualInfo {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {π : X → ℝ} (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (O : Finpartition (Finset.univ : Finset X)) :
    frobeniusObj P π O =
      (fMutualInfoRV (fun s : ℝ ↦ (s - 1) ^ 2)
        (fun ω ↦ blockLabel O (ω 0)) (fun ω ↦ ω 1)
        (markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
          (stochasticMatrixKernel P hP.nonneg hP.row_sum))).toReal := by
  rw [← frobeniusObj_eq_fMutualInfo hP hstat hπ hπ_pos O,
    ENNReal.toReal_ofReal (frobeniusObj_nonneg P hπ_pos O)]

/-- Vanishing equivalence for lag-$t$ Frobenius objective:
$F(P^t, \mathcal O) = 0$ if and only if $Z$ and $X_t$ are independent. -/
theorem frobeniusObjAt_eq_zero_iff_indepFun {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {π : X → ℝ} (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (t : ℕ) (O : Finpartition (Finset.univ : Finset X)) :
    frobeniusObjAt P π t O = 0 ↔
      IndepFun (fun ω ↦ blockLabel O (ω 0)) (fun ω ↦ ω t)
        (markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
          (stochasticMatrixKernel P hP.nonneg hP.row_sum)) := by
  have hZ : Measurable (fun ω : ℕ → X ↦ blockLabel O (ω 0)) :=
    (Measurable.of_discrete (f := blockLabel O)).comp (measurable_pi_apply 0)
  have hXt : Measurable (fun ω : ℕ → X ↦ ω t) := measurable_pi_apply t
  rw [show (frobeniusObjAt P π t O = 0) ↔ ENNReal.ofReal (frobeniusObjAt P π t O) = 0 from
      ⟨fun h ↦ by simp [h],
       fun h ↦ le_antisymm (ENNReal.ofReal_eq_zero.mp h) (frobeniusObjAt_nonneg P hπ_pos t O)⟩,
    frobeniusObjAt_eq_fMutualInfo hP hstat hπ hπ_pos t O,
    fMutualInfoRV_sub_one_sq_eq_chiSqDiv hZ.aemeasurable hXt.aemeasurable,
    chiSqDiv_eq_zero_iff,
    indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hXt.aemeasurable]

/-- Vanishing equivalence from Section 2.3: $F(\mathcal O) = 0$ if and only if the initial block
label $Z$ and the one-step state $X_1$ are independent. -/
theorem frobeniusObj_eq_zero_iff_indepFun {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {π : X → ℝ} (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (O : Finpartition (Finset.univ : Finset X)) :
    frobeniusObj P π O = 0 ↔
      IndepFun (fun ω ↦ blockLabel O (ω 0)) (fun ω ↦ ω 1)
        (markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
          (stochasticMatrixKernel P hP.nonneg hP.row_sum)) := by
  simpa only [frobeniusObjAt_one] using
    frobeniusObjAt_eq_zero_iff_indepFun hP hstat hπ hπ_pos 1 O

/-- Initial chi-square mutual information from Section 2.3:
$I_{\chi^2}(Z; X_0) = k - 1$ whenever $\pi > 0$ and $\mathcal O$ has $k$ blocks. -/
theorem fMutualInfo_blockLabel_initial {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) :
    fMutualInfoRV (fun s : ℝ ↦ (s - 1) ^ 2)
        (fun ω ↦ blockLabel O (ω 0)) (fun ω ↦ ω 0)
        (markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
          (stochasticMatrixKernel P hP.nonneg hP.row_sum)) =
      ENNReal.ofReal ((O.parts.card : ℝ) - 1) := by
  rw [fMutualInfoRV_blockLabel_eq hP hπ hπ_pos 0 O (markovChainLaw_map_eval_zero _ _),
    frobeniusObjAt_zero_eq P hπ hπ_pos O]

lemma toReal_fMutualInfo_blockLabel_initial {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) :
    (fMutualInfoRV (fun s : ℝ ↦ (s - 1) ^ 2)
        (fun ω ↦ blockLabel O (ω 0)) (fun ω ↦ ω 0)
        (markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
          (stochasticMatrixKernel P hP.nonneg hP.row_sum))).toReal =
      (O.parts.card : ℝ) - 1 := by
  have hne : Nonempty X := by
    by_contra hemp
    have h0 : ∑ x : X, π x = 0 := Finset.sum_eq_zero fun x _ ↦ False.elim (hemp ⟨x⟩)
    linarith [hπ.sum_eq_one]
  have hk : (1 : ℝ) ≤ (O.parts.card : ℝ) := by
    exact_mod_cast (O.parts_nonempty Finset.univ_nonempty.ne_empty).card_pos
  rw [fMutualInfo_blockLabel_initial hP hπ hπ_pos O, ENNReal.toReal_ofReal (by linarith)]

/-- Information-theoretic cut identity from Section 2.3: for reversible $P$,
$\mathrm{Ncut}_{P^2}(\mathcal O) = I_{\chi^2}(Z; X_0) - I_{\chi^2}(Z; X_1)$. -/
theorem ncut_sq_eq_sub_fMutualInfo {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {π : X → ℝ} (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (O : Finpartition (Finset.univ : Finset X)) :
    ncut π (P ^ 2) O =
      (fMutualInfoRV (fun s : ℝ ↦ (s - 1) ^ 2)
          (fun ω ↦ blockLabel O (ω 0)) (fun ω ↦ ω 0)
          (markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
            (stochasticMatrixKernel P hP.nonneg hP.row_sum))).toReal -
        (fMutualInfoRV (fun s : ℝ ↦ (s - 1) ^ 2)
          (fun ω ↦ blockLabel O (ω 0)) (fun ω ↦ ω 1)
          (markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
            (stochasticMatrixKernel P hP.nonneg hP.row_sum))).toReal := by
  have hcut := frobeniusObj_eq_ncut hP hrev hπ hπ_pos O
  rw [← frobeniusObj_eq_toReal_fMutualInfo hP (hrev.isStationaryMeasure hP) hπ hπ_pos O,
    toReal_fMutualInfo_blockLabel_initial hP hπ hπ_pos O]
  linarith

/-- Additive `ℝ≥0∞` form of `ncut_sq_eq_sub_fMutualInfo`:
$\mathrm{Ncut}_{P^2}(\mathcal O) + I_{\chi^2}(Z; X_1) = I_{\chi^2}(Z; X_0)$. -/
theorem ennreal_ncut_sq_add_fMutualInfo_eq {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {π : X → ℝ} (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (O : Finpartition (Finset.univ : Finset X)) :
    ENNReal.ofReal (ncut π (P ^ 2) O) +
        fMutualInfoRV (fun s : ℝ ↦ (s - 1) ^ 2)
          (fun ω ↦ blockLabel O (ω 0)) (fun ω ↦ ω 1)
          (markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
            (stochasticMatrixKernel P hP.nonneg hP.row_sum)) =
      fMutualInfoRV (fun s : ℝ ↦ (s - 1) ^ 2)
        (fun ω ↦ blockLabel O (ω 0)) (fun ω ↦ ω 0)
        (markovChainLaw (probVecMeasure π hπ.nonneg hπ.sum_eq_one)
          (stochasticMatrixKernel P hP.nonneg hP.row_sum)) := by
  have hcut := frobeniusObj_eq_ncut hP hrev hπ hπ_pos O
  rw [← frobeniusObj_eq_fMutualInfo hP (hrev.isStationaryMeasure hP) hπ hπ_pos O,
    fMutualInfo_blockLabel_initial hP hπ hπ_pos O,
    ← ENNReal.ofReal_add (ncut_nonneg_of_nonneg hπ_pos (hP.pow 2).nonneg O)
      (frobeniusObj_nonneg P hπ_pos O)]
  congr 1; linarith

end ChiSquareInformation

end Papers.arxiv_2608_21466
