module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumyadip Ghosh, Lior Horesh, Vasileios
   Kalantzis, Yingdong Lu, Tomasz Nowicki, Shashanka Ubaru, "Counting Triangles of Graphs via
   Randomized Trace Estimation with Incomplete Matrix-Vector Products", arXiv:2606.22629 (v1),
   https://arxiv.org/abs/2606.22629. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_22629/README.md.
-/

public import Papers.arxiv_2606_22629.Estimator

import Mathlib.Probability.Independence.Integration

/-!
# Canonical Joint Product Probability Space and Unbiasedness Graph Witnesses

Constructs the canonical `n`-sample joint product probability space for the partial randomized
trace estimator and verifies unbiasedness on concrete finite graphs from Soumyadip Ghosh,
Lior Horesh, Vasileios Kalantzis, Yingdong Lu, Tomasz Nowicki, and Shashanka Ubaru,
*Counting Triangles of Graphs via Randomized Trace Estimation with Incomplete Matrix-Vector
Products* (`arXiv:2606.22629v1`, Section 2 and Section 2.1, lines 415–446):

1. **Canonical joint product space**:
   defines `partialTraceSampleSpace`, `partialTraceProdMeasure`, `partialTraceProdProbe`, and
   `partialTraceProdSubset`, and proves probability-measure, mutual-independence across samples,
   per-sample coordinate Rademacher law and independence, subset mutual independence, probe-subset
   independence, `IsPairwiseSymmSubset` inheritance, and almost-sure subset cardinality.
2. **Concrete finite-graph unbiasedness witnesses**:
   instantiates `partialTraceEst` and `partialTraceEstByProb` on `⊤ : SimpleGraph (Fin 3)` (under
   `uniformBoolSubsetMeasure` and `bernoulliSubsetMeasure`) and on `diamondGraphFinFour` (under
   `uniformBoolSubsetMeasure`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_22629.partialTraceSampleSpace`,
  `Papers.arxiv_2606_22629.partialTraceProdMeasure`,
  `Papers.arxiv_2606_22629.partialTraceProdMeasure_def`,
  `Papers.arxiv_2606_22629.isProbabilityMeasure_partialTraceProdMeasure`,
  `Papers.arxiv_2606_22629.partialTraceProdProbe`,
  `Papers.arxiv_2606_22629.partialTraceProdProbe_def`,
  `Papers.arxiv_2606_22629.partialTraceProdProbe_apply`,
  `Papers.arxiv_2606_22629.partialTraceProdSubset`,
  `Papers.arxiv_2606_22629.partialTraceProdSubset_def`,
  `Papers.arxiv_2606_22629.partialTraceProdSubset_apply`,
  `Papers.arxiv_2606_22629.iIndepFun_partialTraceProdSample`,
  `Papers.arxiv_2606_22629.iIndepFun_partialTraceProdSample_pair`,
  `Papers.arxiv_2606_22629.hasLaw_partialTraceProdProbe`,
  `Papers.arxiv_2606_22629.iIndepFun_partialTraceProdProbe`,
  `Papers.arxiv_2606_22629.iIndepFun_partialTraceProdSubset`,
  `Papers.arxiv_2606_22629.indepFun_partialTraceProdProbe_subset`,
  `Papers.arxiv_2606_22629.isPairwiseSymmSubset_partialTraceProdSubset`,
  `Papers.arxiv_2606_22629.ae_card_partialTraceProdSubset_eq`.
- `Papers.arxiv_2606_22629.completeGraph_fin_three_partialTraceEst_uniform_witness`,
  `Papers.arxiv_2606_22629.completeGraph_fin_three_partialTraceEstByProb_bernoulli_witness`,
  `Papers.arxiv_2606_22629.diamondGraphFinFour_partialTraceEst_uniform_witness`.

## Source correspondence

Corresponds to `Triangle_Counting_submission.tex`
(`arXiv:2606.22629v1`), Section 2 and Section 2.1 (`lines 415–446`): joint product law for $n$
independent pairs $(\mathbf{x}_k, (\mathcal{T}_{k,1}, \mathcal{T}_{k,2}, \mathcal{T}_{k,3}))$
realizing Assumption `\ref{asm:randomness_on_T}` and Lemma 1 on concrete graphs.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22629

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Matrix

/-! ### 1. Canonical Joint Product Probability Space -/

section CanonicalJointSpace

/-- Canonical `n`-sample product probability space carrying `n` independent pairs of Rademacher
probing vectors `V → ℝ` and triples of Boolean coordinate masks `Fin 3 → (V → Bool)`. -/
abbrev partialTraceSampleSpace (V : Type*) (n : ℕ) : Type _ :=
  Fin n → (V → ℝ) × (Fin 3 → (V → Bool))

/-- Canonical `n`-sample joint product measure on `partialTraceSampleSpace V n` combining
i.i.d. Rademacher probes with three i.i.d. copies of the subset mask law `ν` per sample. -/
noncomputable def partialTraceProdMeasure (V : Type*) [Fintype V] (n : ℕ)
    (ν : Measure (V → Bool)) : Measure (Fin n → (V → ℝ) × (Fin 3 → (V → Bool))) :=
  Measure.pi fun _ : Fin n ↦
    (Measure.pi fun _ : V ↦ TauCeti.Probability.rademacherMeasure).prod
      (Measure.pi fun _ : Fin 3 ↦ ν)

/-- Definitional expansion of `partialTraceProdMeasure`. -/
theorem partialTraceProdMeasure_def (V : Type*) [Fintype V] (n : ℕ)
    (ν : Measure (V → Bool)) :
    partialTraceProdMeasure V n ν =
      Measure.pi fun _ : Fin n ↦
        (Measure.pi fun _ : V ↦ TauCeti.Probability.rademacherMeasure).prod
          (Measure.pi fun _ : Fin 3 ↦ ν) := by rfl

/-- `partialTraceProdMeasure` is a probability measure whenever `ν` is. -/
instance isProbabilityMeasure_partialTraceProdMeasure (V : Type*) [Fintype V] (n : ℕ)
    (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (partialTraceProdMeasure V n ν) := by
  rw [partialTraceProdMeasure_def]
  infer_instance

/-- Canonical `k`-th probing vector coordinate `i` on `partialTraceSampleSpace V n`. -/
def partialTraceProdProbe {V : Type*} {n : ℕ} (k : Fin n) (i : V)
    (ω : partialTraceSampleSpace V n) : ℝ :=
  (ω k).1 i

/-- Definitional expansion of `partialTraceProdProbe`. -/
theorem partialTraceProdProbe_def {V : Type*} {n : ℕ} (k : Fin n) (i : V) :
    partialTraceProdProbe k i = fun ω : partialTraceSampleSpace V n ↦ (ω k).1 i := by rfl

/-- Pointwise evaluation of `partialTraceProdProbe`. -/
@[simp, grind =]
theorem partialTraceProdProbe_apply {V : Type*} {n : ℕ} (k : Fin n) (i : V)
    (ω : partialTraceSampleSpace V n) :
    partialTraceProdProbe k i ω = (ω k).1 i := by rfl

/-- Canonical `k`-th sample, `a`-th row-selection subset `boolSubset ((ω k).2 a)` on
`partialTraceSampleSpace V n`. -/
def partialTraceProdSubset {V : Type*} [Fintype V] {n : ℕ} (k : Fin n) (a : Fin 3)
    (ω : partialTraceSampleSpace V n) : Finset V :=
  boolSubset ((ω k).2 a)

/-- Definitional expansion of `partialTraceProdSubset`. -/
theorem partialTraceProdSubset_def {V : Type*} [Fintype V] {n : ℕ} (k : Fin n) (a : Fin 3) :
    partialTraceProdSubset k a =
      fun ω : partialTraceSampleSpace V n ↦ boolSubset ((ω k).2 a) := by rfl

/-- Pointwise evaluation of `partialTraceProdSubset`. -/
@[simp, grind =]
theorem partialTraceProdSubset_apply {V : Type*} [Fintype V] {n : ℕ} (k : Fin n) (a : Fin 3)
    (ω : partialTraceSampleSpace V n) :
    partialTraceProdSubset k a ω = boolSubset ((ω k).2 a) := by rfl

private lemma measurable_boolSubset {V : Type*} [Fintype V] :
    Measurable (boolSubset : (V → Bool) → Finset V) := by
  refine measurable_finset_iff.mpr fun i ↦ ?_
  have heq : {x : V → Bool | i ∈ boolSubset x} = (Function.eval i) ⁻¹' ({true} : Set Bool) := by
    ext x; simp
  rw [← measurableSet_setOfPred, heq]
  exact (measurable_pi_apply i) (measurableSet_singleton (true : Bool))

private lemma map_eval_partialTraceProdMeasure {V : Type*} [Fintype V] {n : ℕ}
    (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] (k : Fin n) :
    (partialTraceProdMeasure V n ν).map (fun ω ↦ ω k) =
      (Measure.pi fun _ : V ↦ TauCeti.Probability.rademacherMeasure).prod
        (Measure.pi fun _ : Fin 3 ↦ ν) := by
  rw [partialTraceProdMeasure_def]
  exact (measurePreserving_eval _ k).map_eq

private lemma map_probe_vec_partialTraceProdMeasure {V : Type*} [Fintype V] {n : ℕ}
    (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] (k : Fin n) :
    (partialTraceProdMeasure V n ν).map (fun ω ↦ (ω k).1) =
      Measure.pi fun _ : V ↦ TauCeti.Probability.rademacherMeasure := by
  have hcomp : (fun ω : partialTraceSampleSpace V n ↦ (ω k).1) =
      Prod.fst ∘ (fun ω ↦ ω k) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply k),
    map_eval_partialTraceProdMeasure ν k, Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_mask_vec_partialTraceProdMeasure {V : Type*} [Fintype V] {n : ℕ}
    (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] (k : Fin n) :
    (partialTraceProdMeasure V n ν).map (fun ω ↦ (ω k).2) = Measure.pi fun _ : Fin 3 ↦ ν := by
  have hcomp : (fun ω : partialTraceSampleSpace V n ↦ (ω k).2) =
      Prod.snd ∘ (fun ω ↦ ω k) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (measurable_pi_apply k),
    map_eval_partialTraceProdMeasure ν k, Measure.map_snd_prod, measure_univ, one_smul]

private lemma map_mask_coord_partialTraceProdMeasure {V : Type*} [Fintype V] {n : ℕ}
    (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] (k : Fin n) (a : Fin 3) :
    (partialTraceProdMeasure V n ν).map (fun ω ↦ (ω k).2 a) = ν := by
  have hm_mask : Measurable (fun ω : partialTraceSampleSpace V n ↦ (ω k).2) :=
    measurable_snd.comp (measurable_pi_apply k)
  have hcomp : (fun ω : partialTraceSampleSpace V n ↦ (ω k).2 a) =
      Function.eval a ∘ (fun ω : partialTraceSampleSpace V n ↦ (ω k).2) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply a) hm_mask,
    map_mask_vec_partialTraceProdMeasure ν k, (measurePreserving_eval _ a).map_eq]

/-- Across `k : Fin n`, the joint sample coordinates `ω ↦ ω k` are mutually independent under
`partialTraceProdMeasure`. -/
theorem iIndepFun_partialTraceProdSample (V : Type*) [Fintype V] (n : ℕ)
    (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] :
    iIndepFun (fun (k : Fin n) (ω : partialTraceSampleSpace V n) ↦ ω k)
      (partialTraceProdMeasure V n ν) := by
  rw [partialTraceProdMeasure_def]
  exact iIndepFun_pi (X := fun (_ : Fin n) z ↦ z) fun _ ↦ aemeasurable_id

/-- Across `k : Fin n`, the paired probe-and-subset tuples
`ω ↦ (fun i ↦ partialTraceProdProbe k i ω, fun a ↦ partialTraceProdSubset k a ω)` are mutually
independent under `partialTraceProdMeasure`. -/
theorem iIndepFun_partialTraceProdSample_pair {V : Type*} [Fintype V] (n : ℕ)
    (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] :
    iIndepFun (fun (k : Fin n) (ω : partialTraceSampleSpace V n) ↦
      (fun i ↦ partialTraceProdProbe k i ω, fun a ↦ partialTraceProdSubset k a ω))
      (partialTraceProdMeasure V n ν) := by
  have hm : Measurable (fun z : (V → ℝ) × (Fin 3 → (V → Bool)) ↦
      (z.1, fun a : Fin 3 ↦ boolSubset (z.2 a))) :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun a ↦
      measurable_boolSubset.comp ((measurable_pi_apply a).comp measurable_snd))
  exact ((iIndepFun_partialTraceProdSample V n ν).comp (fun _ ↦ _) (fun _ ↦ hm)).congr
    fun k ↦ Eventually.of_forall fun ω ↦ by
      simp [partialTraceProdProbe_apply, partialTraceProdSubset_apply]

/-- For each `k : Fin n`, every coordinate `partialTraceProdProbe k i` has the Rademacher law
under `partialTraceProdMeasure`. -/
theorem hasLaw_partialTraceProdProbe {V : Type*} [Fintype V] {n : ℕ}
    (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] (k : Fin n) (i : V) :
    HasLaw (partialTraceProdProbe k i) TauCeti.Probability.rademacherMeasure
      (partialTraceProdMeasure V n ν) := by
  have hm_probe : Measurable (fun ω : partialTraceSampleSpace V n ↦ (ω k).1) :=
    measurable_fst.comp (measurable_pi_apply k)
  have hm : Measurable (partialTraceProdProbe k i) :=
    (measurable_pi_apply i).comp hm_probe
  refine ⟨hm.aemeasurable, ?_⟩
  have hcomp : (partialTraceProdProbe k i) =
      Function.eval i ∘ (fun ω : partialTraceSampleSpace V n ↦ (ω k).1) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i) hm_probe,
    map_probe_vec_partialTraceProdMeasure ν k, (measurePreserving_eval _ i).map_eq]

/-- For each `k : Fin n`, the probing coordinates `i ↦ partialTraceProdProbe k i` are mutually
independent under `partialTraceProdMeasure`. -/
theorem iIndepFun_partialTraceProdProbe {V : Type*} [Fintype V] {n : ℕ}
    (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] (k : Fin n) :
    iIndepFun (partialTraceProdProbe k) (partialTraceProdMeasure V n ν) := by
  have hm (i : V) : AEMeasurable (partialTraceProdProbe k i) (partialTraceProdMeasure V n ν) :=
    (hasLaw_partialTraceProdProbe ν k i).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hm]
  simp_rw [(hasLaw_partialTraceProdProbe ν k _).map_eq]
  exact map_probe_vec_partialTraceProdMeasure ν k

/-- For each `k : Fin n`, the three random row-selection subsets `a ↦ partialTraceProdSubset k a`
are mutually independent under `partialTraceProdMeasure`. -/
theorem iIndepFun_partialTraceProdSubset {V : Type*} [Fintype V] {n : ℕ}
    (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] (k : Fin n) :
    iIndepFun (partialTraceProdSubset k) (partialTraceProdMeasure V n ν) := by
  have hmask_meas (a : Fin 3) :
      AEMeasurable (fun ω : partialTraceSampleSpace V n ↦ (ω k).2 a)
        (partialTraceProdMeasure V n ν) :=
    ((measurable_pi_apply a).comp (measurable_snd.comp (measurable_pi_apply k))).aemeasurable
  have hmask_ind : iIndepFun (fun (a : Fin 3) (ω : partialTraceSampleSpace V n) ↦ (ω k).2 a)
      (partialTraceProdMeasure V n ν) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map hmask_meas]
    simp_rw [map_mask_coord_partialTraceProdMeasure ν k]
    exact map_mask_vec_partialTraceProdMeasure ν k
  change iIndepFun (fun (a : Fin 3) (ω : partialTraceSampleSpace V n) ↦
      (boolSubset : (V → Bool) → Finset V) ((ω k).2 a)) (partialTraceProdMeasure V n ν)
  exact hmask_ind.comp (fun _ ↦ (boolSubset : (V → Bool) → Finset V)) fun _ ↦ measurable_boolSubset

/-- For each `k : Fin n`, the probing vector `ω ↦ fun i ↦ partialTraceProdProbe k i ω` and the
three-subset tuple `ω ↦ fun a ↦ partialTraceProdSubset k a ω` are independent under
`partialTraceProdMeasure`. -/
theorem indepFun_partialTraceProdProbe_subset {V : Type*} [Fintype V] {n : ℕ}
    (ν : Measure (V → Bool)) [IsProbabilityMeasure ν] (k : Fin n) :
    IndepFun (fun ω i ↦ partialTraceProdProbe k i ω)
      (fun ω a ↦ partialTraceProdSubset k a ω) (partialTraceProdMeasure V n ν) := by
  have hm1 : Measurable (fun ω : partialTraceSampleSpace V n ↦ (ω k).1) :=
    measurable_fst.comp (measurable_pi_apply k)
  have hm2 : Measurable (fun ω : partialTraceSampleSpace V n ↦ (ω k).2) :=
    measurable_snd.comp (measurable_pi_apply k)
  have hind_raw : IndepFun (fun ω : partialTraceSampleSpace V n ↦ (ω k).1)
      (fun ω : partialTraceSampleSpace V n ↦ (ω k).2) (partialTraceProdMeasure V n ν) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable,
      map_probe_vec_partialTraceProdMeasure ν k, map_mask_vec_partialTraceProdMeasure ν k]
    exact map_eval_partialTraceProdMeasure ν k
  have hsub_meas :
      Measurable (fun (t : Fin 3 → (V → Bool)) (a : Fin 3) ↦ boolSubset (t a)) :=
    measurable_pi_iff.mpr fun a ↦ measurable_boolSubset.comp (measurable_pi_apply a)
  exact hind_raw.comp measurable_id hsub_meas

/-- If `boolSubset` is pairwise symmetric on `(V → Bool, ν)` with probabilities `p₁, p₂`, then
each `partialTraceProdSubset k a` is pairwise symmetric on `partialTraceSampleSpace V n` with the
same probabilities `p₁, p₂`. -/
theorem isPairwiseSymmSubset_partialTraceProdSubset {V : Type*} [Fintype V] {n : ℕ}
    {ν : Measure (V → Bool)} [IsProbabilityMeasure ν] {p₁ p₂ : ℝ}
    (hν : IsPairwiseSymmSubset ν boolSubset p₁ p₂) (k : Fin n) (a : Fin 3) :
    IsPairwiseSymmSubset (partialTraceProdMeasure V n ν) (partialTraceProdSubset k a) p₁ p₂ :=
  hν.comp ((measurable_pi_apply a).comp (measurable_snd.comp (measurable_pi_apply k)))
    (map_mask_coord_partialTraceProdMeasure ν k a)

/-- If `boolSubset` almost surely has cardinality `t_card` under `ν`, then each
`partialTraceProdSubset k a` almost surely has cardinality `t_card` under
`partialTraceProdMeasure`. -/
theorem ae_card_partialTraceProdSubset_eq {V : Type*} [Fintype V] {n t_card : ℕ}
    {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
    (hcard : ∀ᵐ b ∂ν, (boolSubset b).card = t_card) (k : Fin n) (a : Fin 3) :
    ∀ᵐ ω ∂partialTraceProdMeasure V n ν, (partialTraceProdSubset k a ω).card = t_card := by
  have hm : Measurable (fun ω : partialTraceSampleSpace V n ↦ (ω k).2 a) :=
    (measurable_pi_apply a).comp (measurable_snd.comp (measurable_pi_apply k))
  have hmp : MeasurePreserving (fun ω : partialTraceSampleSpace V n ↦ (ω k).2 a)
      (partialTraceProdMeasure V n ν) ν :=
    ⟨hm, map_mask_coord_partialTraceProdMeasure ν k a⟩
  exact hmp.quasiMeasurePreserving.ae hcard

end CanonicalJointSpace

/-! ### 2. Concrete Intended-Domain Graph Witnesses -/

section PartialTraceWitnesses

private lemma partialTraceEst_prod_eq {V : Type*} [Fintype V] [DecidableEq V]
    {t_card n : ℕ} {p₁ p₂ : ℝ} (ht_pos : 1 ≤ t_card) (ht_le : t_card ≤ Fintype.card V)
    (hn : 0 < n) (A : Matrix V V ℝ) {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
    (hν_law : IsPairwiseSymmSubset ν boolSubset p₁ p₂)
    (hν_card : ∀ᵐ b ∂ν, (boolSubset b).card = t_card) :
    ∫ ω, partialTraceEst (Fintype.card V) t_card n A
        partialTraceProdSubset partialTraceProdProbe ω
        ∂(partialTraceProdMeasure V n ν) = (A ^ 3).trace :=
  integral_partialTraceEst_eq_trace ht_pos ht_le hn A
    (fun k a ↦ isPairwiseSymmSubset_partialTraceProdSubset hν_law k a)
    (fun k a ↦ ae_card_partialTraceProdSubset_eq hν_card k a)
    (fun k ↦ iIndepFun_partialTraceProdSubset ν k)
    (fun k ↦ indepFun_partialTraceProdProbe_subset ν k)
    (fun k ↦ iIndepFun_partialTraceProdProbe ν k)
    (fun k i ↦ hasLaw_partialTraceProdProbe ν k i)

private lemma partialTraceEst_prod_clique {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {t_card n : ℕ} {p₁ p₂ : ℝ} (ht_pos : 1 ≤ t_card) (ht_le : t_card ≤ Fintype.card V)
    (hn : 0 < n) {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
    (hν_law : IsPairwiseSymmSubset ν boolSubset p₁ p₂)
    (hν_card : ∀ᵐ b ∂ν, (boolSubset b).card = t_card) :
    (1 / 6 : ℝ) * ∫ ω, partialTraceEst (Fintype.card V) t_card n (G.adjMatrix ℝ)
        partialTraceProdSubset partialTraceProdProbe ω
        ∂(partialTraceProdMeasure V n ν) = ((G.cliqueFinset 3).card : ℝ) :=
  integral_one_sixth_partialTraceEst_eq_card_cliqueFinset G ht_pos ht_le hn
    (fun k a ↦ isPairwiseSymmSubset_partialTraceProdSubset hν_law k a)
    (fun k a ↦ ae_card_partialTraceProdSubset_eq hν_card k a)
    (fun k ↦ iIndepFun_partialTraceProdSubset ν k)
    (fun k ↦ indepFun_partialTraceProdProbe_subset ν k)
    (fun k ↦ iIndepFun_partialTraceProdProbe ν k)
    (fun k i ↦ hasLaw_partialTraceProdProbe ν k i)

/-- Concrete witness on `⊤ : SimpleGraph (Fin 3)` with uniform `2`-subset row selection
(`t = 2`, `N = 3`), checking exact expectations `6` for `partialTraceEst` and `1` for
`(1 / 6) * partialTraceEst` for every `n > 0`. -/
theorem completeGraph_fin_three_partialTraceEst_uniform_witness :
    let G := (⊤ : SimpleGraph (Fin 3))
    let ν := uniformBoolSubsetMeasure (Fin 3) 2 (by decide)
    (G.cliqueFinset 3).card = 1 ∧
      ((G.adjMatrix ℝ) ^ 3).trace = 6 ∧
      ∀ n : ℕ, 0 < n →
        (∫ ω, partialTraceEst 3 2 n (G.adjMatrix ℝ)
            partialTraceProdSubset partialTraceProdProbe ω
            ∂(partialTraceProdMeasure (Fin 3) n ν) = 6) ∧
        ((1 / 6 : ℝ) * ∫ ω, partialTraceEst 3 2 n (G.adjMatrix ℝ)
            partialTraceProdSubset partialTraceProdProbe ω
            ∂(partialTraceProdMeasure (Fin 3) n ν) = 1) := by
  intro G ν
  have htri : (G.cliqueFinset 3).card = 1 :=
    completeGraph_fin_three_triangle_trace_witness.1
  have htr : ((G.adjMatrix ℝ) ^ 3).trace = 6 :=
    completeGraph_fin_three_triangle_trace_witness.2.2.1
  have hν_law := isPairwiseSymmSubset_uniformBoolSubsetMeasure (Fin 3) 2 (by decide)
  have hν_card := ae_card_boolSubset_uniformBoolSubsetMeasure (Fin 3) 2 (by decide)
  refine ⟨htri, htr, fun n hn ↦ ?_⟩
  have h1 := (partialTraceEst_prod_eq (by decide) (by decide) hn
    (G.adjMatrix ℝ) hν_law hν_card).trans htr
  have h2 := partialTraceEst_prod_clique G (by decide) (by decide) hn
    hν_law hν_card
  rw [htri, Nat.cast_one] at h2
  simp only [Fintype.card_fin] at h1 h2
  exact ⟨h1, h2⟩

/-- Concrete witness on `⊤ : SimpleGraph (Fin 3)` with independent Bernoulli `1 / 2` row
selection (`p₁ = 1 / 2`), checking exact expectations `6` for `partialTraceEstByProb` and `1`
for `(1 / 6) * partialTraceEstByProb` for every `n > 0`. -/
theorem completeGraph_fin_three_partialTraceEstByProb_bernoulli_witness :
    let G := (⊤ : SimpleGraph (Fin 3))
    let ν := bernoulliSubsetMeasure (Fin 3) ⟨(1 / 2 : ℝ), by norm_num⟩
    ∀ n : ℕ, 0 < n →
      (∫ ω, partialTraceEstByProb (1 / 2 : ℝ) n (G.adjMatrix ℝ)
          partialTraceProdSubset partialTraceProdProbe ω
          ∂(partialTraceProdMeasure (Fin 3) n ν) = 6) ∧
      ((1 / 6 : ℝ) * ∫ ω, partialTraceEstByProb (1 / 2 : ℝ) n (G.adjMatrix ℝ)
          partialTraceProdSubset partialTraceProdProbe ω
          ∂(partialTraceProdMeasure (Fin 3) n ν) = 1) := by
  intro G ν n hn
  have htri : (G.cliqueFinset 3).card = 1 :=
    completeGraph_fin_three_triangle_trace_witness.1
  have htr : ((G.adjMatrix ℝ) ^ 3).trace = 6 :=
    completeGraph_fin_three_triangle_trace_witness.2.2.1
  have hν_law := isPairwiseSymmSubset_bernoulliSubsetMeasure (Fin 3) ⟨(1 / 2 : ℝ), by norm_num⟩
  have h1 := (integral_partialTraceEstByProb_eq_trace hn (by norm_num) (G.adjMatrix ℝ)
    (fun k a ↦ isPairwiseSymmSubset_partialTraceProdSubset hν_law k a)
    (fun k ↦ iIndepFun_partialTraceProdSubset ν k)
    (fun k ↦ indepFun_partialTraceProdProbe_subset ν k)
    (fun k ↦ iIndepFun_partialTraceProdProbe ν k)
    (fun k i ↦ hasLaw_partialTraceProdProbe ν k i)).trans htr
  have h2 := integral_one_sixth_partialTraceEstByProb_eq_card_cliqueFinset G hn (by norm_num)
    (fun k a ↦ isPairwiseSymmSubset_partialTraceProdSubset hν_law k a)
    (fun k ↦ iIndepFun_partialTraceProdSubset ν k)
    (fun k ↦ indepFun_partialTraceProdProbe_subset ν k)
    (fun k ↦ iIndepFun_partialTraceProdProbe ν k)
    (fun k i ↦ hasLaw_partialTraceProdProbe ν k i)
  rw [htri, Nat.cast_one] at h2
  exact ⟨h1, h2⟩

/-- Concrete witness on `diamondGraphFinFour` (`N = 4`, `2` triangles) with uniform `2`-subset row
selection (`t = 2`), checking exact expectations `12` for `partialTraceEst` and `2` for
`(1 / 6) * partialTraceEst` for every `n > 0`. -/
theorem diamondGraphFinFour_partialTraceEst_uniform_witness :
    let ν := uniformBoolSubsetMeasure (Fin 4) 2 (by decide)
    (diamondGraphFinFour.cliqueFinset 3).card = 2 ∧
      ((diamondGraphFinFour.adjMatrix ℝ) ^ 3).trace = 12 ∧
      ∀ n : ℕ, 0 < n →
        (∫ ω, partialTraceEst 4 2 n (diamondGraphFinFour.adjMatrix ℝ)
            partialTraceProdSubset partialTraceProdProbe ω
            ∂(partialTraceProdMeasure (Fin 4) n ν) = 12) ∧
        ((1 / 6 : ℝ) * ∫ ω, partialTraceEst 4 2 n (diamondGraphFinFour.adjMatrix ℝ)
            partialTraceProdSubset partialTraceProdProbe ω
            ∂(partialTraceProdMeasure (Fin 4) n ν) = 2) := by
  intro ν
  have htri : (diamondGraphFinFour.cliqueFinset 3).card = 2 :=
    diamondGraphFinFour_triangle_trace_witness.1
  have htr : ((diamondGraphFinFour.adjMatrix ℝ) ^ 3).trace = 12 :=
    diamondGraphFinFour_triangle_trace_witness.2.2
  have hν_law := isPairwiseSymmSubset_uniformBoolSubsetMeasure (Fin 4) 2 (by decide)
  have hν_card := ae_card_boolSubset_uniformBoolSubsetMeasure (Fin 4) 2 (by decide)
  refine ⟨htri, htr, fun n hn ↦ ?_⟩
  have h1 := (partialTraceEst_prod_eq (by decide) (by decide) hn
    (diamondGraphFinFour.adjMatrix ℝ) hν_law hν_card).trans htr
  have h2 := partialTraceEst_prod_clique diamondGraphFinFour (by decide) (by decide) hn
    hν_law hν_card
  rw [htri, Nat.cast_ofNat] at h2
  simp only [Fintype.card_fin] at h1 h2
  exact ⟨h1, h2⟩

end PartialTraceWitnesses

end Papers.arxiv_2606_22629
