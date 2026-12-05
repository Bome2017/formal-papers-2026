module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Random sets
   are close to low-discrepancy sets", arXiv:2607.12263v1, https://arxiv.org/abs/2607.12263v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12263.SparseApproximationSetup

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Sparse Subsample Approximation over Anchored Boxes

Formalizes Proposition 3 of Smirnov–Vershynin (`arXiv:2607.12263v1`):
for `Z_1, ..., Z_N` (`N = n * 2^k`) drawn i.i.d. from an arbitrary Borel probability measure `μ`
supported on `[0, 1]^d` and an independent uniformly random `n`-element subset `S ⊆ [N]`, there
exists a Markov kernel producing an `n`-element subset `Q ⊆ [N]` with expected overlap
`E |Q ∩ S| ≥ n * (1 - δ) - 2 * √n` and expected uniform discrepancy over all anchored boxes
`[0, t_1] × ⋯ × [0, t_d]` bounded by
`sparseApproxConst ^ d * (log(2 * n) ^ (3 * d / 2) / n) * (k / δ + log(2 * n))`.

## Main declarations

* `Papers.arxiv_2607_12263.proposition_sparse_approximation`: proof of Proposition 3
  combining randomized integral transform uniformization
  (`uniformization_general_ae_anchoredBox_iff`), dyadic-box sparsity
  (`card_dyadicBoxes_mem_le_of_not_dyadic`), sparse-family selection
  (`sparse_families_discrepancy`), lattice-box decomposition
  (`exists_dyadicBoxes_latticeBox_indicator_eq`), slice approximation
  (`anchoredBox_approx_latticeBox_slices`), and slice maximum bounds
  (`expected_max_slice_count_le`).

## Source correspondence

* `main.tex`: Proposition 3,
  equations `\eqref{eq:prop-overlap}`, `\eqref{eq:prop-discrepancy}`, `\eqref{eq: L}`,
  `\eqref{eq:dyadic-disc}`,
  `\eqref{eq: discrepancy def}`, `\eqref{eq: discrepancy lattice box}`, and
  `\eqref{eq: discrepancy decomposed}`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_12263

section SparseApproximation


private noncomputable def zhatTransform {d N : ℕ} (μ : Measure (Fin d → ℝ))
    (Z U : Fin N → Fin d → ℝ) (i : Fin N) : Fin d → ℝ :=
  randomizedIntegralTransform μ (Z i) (U i)

private lemma measurable_zhatTransform {d N : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] :
    Measurable fun p : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) ↦ zhatTransform μ p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hpair : Measurable fun p : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) ↦ (p.1 i, p.2 i) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact (measurable_randomizedIntegralTransform μ).comp hpair

private noncomputable def incFamily {d N L D : ℕ} (equivB : Fin D ≃ dyadicBoxes d L)
    (μ : Measure (Fin d → ℝ)) (Z U : Fin N → Fin d → ℝ) (j : Fin D) : Finset (Fin N) :=
  by
    classical
    exact Finset.univ.filter fun i : Fin N ↦ zhatTransform μ Z U i ∈ (equivB j).1

private lemma measurable_incFamily {d N L D : ℕ} (equivB : Fin D ≃ dyadicBoxes d L)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    Measurable fun p : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) ↦
      incFamily equivB μ p.1 p.2 := by
  refine measurable_to_countable' fun M ↦ ?_
  have hpre :
      (fun p : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) ↦ incFamily equivB μ p.1 p.2) ⁻¹' {M} =
      ⋂ (j : Fin D), ⋂ (i : Fin N),
        if i ∈ M j then {p | zhatTransform μ p.1 p.2 i ∈ (equivB j).1}
        else {p | zhatTransform μ p.1 p.2 i ∉ (equivB j).1} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, funext_iff,
      Finset.ext_iff, incFamily, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h j i ↦ ?_, fun h j i ↦ ?_⟩
    · split_ifs with hiM
      · exact (h j i).mpr hiM
      · intro hmem; exact hiM ((h j i).mp hmem)
    · have hji := h j i; split_ifs at hji with hiM
      · exact ⟨fun _ ↦ hiM, fun _ ↦ hji⟩
      · exact ⟨fun hmem ↦ absurd hmem hji, fun hmem ↦ absurd hmem hiM⟩
  rw [hpre]; refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun i ↦ ?_
  have hB_meas : MeasurableSet (equivB j).1 := by
    rcases mem_dyadicBoxes_iff.mp (equivB j).2 with ⟨l, idx, _, _, hB_eq⟩
    rw [← hB_eq]; exact measurableSet_dyadicBox l idx
  have hZhat_i :
      Measurable fun p : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) ↦ zhatTransform μ p.1 p.2 i :=
    (measurable_pi_apply i).comp (measurable_zhatTransform μ)
  split_ifs
  · exact hZhat_i hB_meas
  · exact (hZhat_i hB_meas).compl

private noncomputable def sparseFamKernel
    {N n k L D : ℕ} (hN_eq : N = n * 2 ^ k) (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (M : Fin D → Finset (Fin N)) :
    ProbabilityTheory.Kernel (Finset (Fin N)) (Finset (Fin N)) := by
  subst hN_eq; classical
  exact if hsp : IsSparseFamily M L then
    Classical.choose (sparse_families_discrepancy hn hδ₀ hδ₁ hsp)
  else ProbabilityTheory.Kernel.id

private instance instIsMarkovKernel_sparseFamKernel
    {N n k L D : ℕ} (hN_eq : N = n * 2 ^ k) (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (M : Fin D → Finset (Fin N)) :
    ProbabilityTheory.IsMarkovKernel (sparseFamKernel (L := L) hN_eq hn hδ₀ hδ₁ M) := by
  subst hN_eq
  classical
  simp only [sparseFamKernel]
  split_ifs with hsp
  · exact (Classical.choose_spec (sparse_families_discrepancy hn hδ₀ hδ₁ hsp)).1
  · infer_instance

private lemma sparseFamKernel_of_not_isSparseFamily
    {N n k L D : ℕ} (hN_eq : N = n * 2 ^ k) (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {M : Fin D → Finset (Fin N)} (hsp : ¬ IsSparseFamily M L) :
    sparseFamKernel (L := L) hN_eq hn hδ₀ hδ₁ M = ProbabilityTheory.Kernel.id := by
  subst hN_eq
  classical
  simp only [sparseFamKernel]
  exact dite_eq_right hsp

private lemma sparseFamKernel_spec_of_isSparseFamily
    {N n k L D : ℕ} (hN_eq : N = n * 2 ^ k) (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {M : Fin D → Finset (Fin N)} (hsp : IsSparseFamily M L) :
    (∀ S : Finset (Fin N),
      ∀ᵐ Q ∂(sparseFamKernel (L := L) hN_eq hn hδ₀ hδ₁ M S),
        Q.card = n ∧ ∀ j : Fin D,
          |((M j ∩ Q).card : ℝ) / (n : ℝ) - ((M j).card : ℝ) / (N : ℝ)| ≤
            sparseFamilyConst * (Real.sqrt (L : ℝ) / (n : ℝ)) *
              ((k : ℝ) / δ + Real.log (2 * (n : ℝ)))) ∧
    ((n : ℝ) * (1 - δ) - 2 * Real.sqrt (n : ℝ) ≤
      ∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂
        (fixedCardSubsetMeasure N n ⊗ₘ
          sparseFamKernel (L := L) hN_eq hn hδ₀ hδ₁ M)) := by
  subst hN_eq
  classical
  simp only [sparseFamKernel]
  rw [dite_eq_left hsp]
  exact (Classical.choose_spec (sparse_families_discrepancy hn hδ₀ hδ₁ hsp)).2

private noncomputable def augSparseKernel
    (d N n k L D : ℕ) (hN_eq : N = n * 2 ^ k) (equivB : Fin D ≃ dyadicBoxes d L)
    (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    ProbabilityTheory.Kernel
      (((Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ)) × Finset (Fin N)) (Finset (Fin N)) where
  toFun p := sparseFamKernel (L := L ^ d) hN_eq hn hδ₀ hδ₁
    (incFamily equivB μ p.1.1 p.1.2) p.2
  measurable' := by
    have h1 :
        Measurable fun p : ((Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ)) × Finset (Fin N) ↦
          (incFamily equivB μ p.1.1 p.1.2, p.2) :=
      ((measurable_incFamily equivB μ).comp measurable_fst).prodMk measurable_snd
    exact (measurable_of_countable (f := fun q :
        (Fin D → Finset (Fin N)) × Finset (Fin N) ↦
      sparseFamKernel (L := L ^ d) hN_eq hn hδ₀ hδ₁ q.1 q.2)).comp h1

private instance instIsMarkovKernel_augSparseKernel
    (d N n k L D : ℕ) (hN_eq : N = n * 2 ^ k) (equivB : Fin D ≃ dyadicBoxes d L)
    (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    ProbabilityTheory.IsMarkovKernel
      (augSparseKernel d N n k L D hN_eq equivB hn hδ₀ hδ₁ μ) :=
  ⟨fun p ↦ (instIsMarkovKernel_sparseFamKernel (L := L ^ d) hN_eq hn hδ₀ hδ₁
    (incFamily equivB μ p.1.1 p.1.2)).isProbabilityMeasure p.2⟩

private lemma measurable_card_inter_real {α : Type*} [MeasurableSpace α] (N : ℕ) :
    Measurable fun p : (α × Finset (Fin N)) × Finset (Fin N) ↦ ((p.2 ∩ p.1.2).card : ℝ) := by
  have heq : (fun p : (α × Finset (Fin N)) × Finset (Fin N) ↦ ((p.2 ∩ p.1.2).card : ℝ)) =
      fun p ↦ ∑ i : Fin N, if i ∈ p.2 ∧ i ∈ p.1.2 then (1 : ℝ) else 0 := by
    ext p
    have hf : p.2 ∩ p.1.2 = Finset.univ.filter fun i : Fin N ↦ i ∈ p.2 ∧ i ∈ p.1.2 := by
      ext i; simp
    rw [hf, Finset.sum_boole]
  rw [heq]; refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hs1 : MeasurableSet {p : (α × Finset (Fin N)) × Finset (Fin N) | i ∈ p.2} :=
    (MeasurableSet.of_discrete (s := {Q : Finset (Fin N) | i ∈ Q})).preimage measurable_snd
  have hs2 : MeasurableSet {p : (α × Finset (Fin N)) × Finset (Fin N) | i ∈ p.1.2} :=
    (MeasurableSet.of_discrete (s := {S : Finset (Fin N) | i ∈ S})).preimage
      (measurable_snd.comp measurable_fst)
  exact Measurable.ite (hs1.inter hs2) measurable_const measurable_const

private lemma measurable_maxSliceCount_real (d L N : ℕ) :
    Measurable fun W : Fin N → Fin d → ℝ ↦ (maxSliceCount L W : ℝ) := by
  classical
  have hterm : ∀ p : Fin d × Fin (2 ^ (L - 1)),
      Measurable fun W : Fin N → Fin d → ℝ ↦
        (Finset.univ.filter fun i : Fin N ↦ W i ∈ sliceBox L p.1 p.2.1).card := by
    intro p
    have heq : (fun W : Fin N → Fin d → ℝ ↦
        (Finset.univ.filter fun i : Fin N ↦ W i ∈ sliceBox L p.1 p.2.1).card) =
        fun W ↦ ∑ i : Fin N, if W i ∈ sliceBox L p.1 p.2.1 then 1 else 0 := by
      ext W; rw [Finset.sum_boole]; simp
    rw [heq]; refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact Measurable.ite ((measurableSet_sliceBox L p.1 p.2.1).preimage (measurable_pi_apply i))
      measurable_const measurable_const
  have hsup : ∀ s : Finset (Fin d × Fin (2 ^ (L - 1))),
      Measurable fun W : Fin N → Fin d → ℝ ↦
        s.sup fun p ↦ (Finset.univ.filter fun i : Fin N ↦ W i ∈ sliceBox L p.1 p.2.1).card := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [measurable_const]
    | insert a s ha ih => simp_rw [Finset.sup_insert]; exact (hterm a).max ih
  have hfun : (fun W : Fin N → Fin d → ℝ ↦ (maxSliceCount L W : ℝ)) =
      fun W ↦ ((Finset.univ.sup fun p : Fin d × Fin (2 ^ (L - 1)) ↦
        (Finset.univ.filter fun i : Fin N ↦ W i ∈ sliceBox L p.1 p.2.1).card : ℕ) : ℝ) := by
    ext W; rw [maxSliceCount_def]
  rw [hfun]
  exact measurable_from_top.comp (hsup Finset.univ)

/-- **Proposition 3 (`\label{prop_sparse_2}` — Sampling from a large sample)**:
fix `0 < δ < 1` and integers `d ≥ 1`, `n ≥ 1`, `k ≥ 0`, with `N = n * 2 ^ k`. Let
`Z_1, ..., Z_N` be i.i.d. random vectors in `Fin d → ℝ` with common Borel probability law `μ`
supported on `unitCube d`, and let `S ⊆ Fin N` be an independent uniformly random `n`-element
subset (`fixedCardSubsetMeasure N n`). Then there exists a Markov kernel `κ` producing an
`n`-element subset `Q ⊆ Fin N` almost surely such that:
1. `E |Q ∩ S| ≥ n * (1 - δ) - 2 * √n`, and
2. `E sup_B |(1/n) ∑_{i ∈ Q} 1_{Z_i ∈ B} - (1/N) ∑_{i=1}^N 1_{Z_i ∈ B}| ≤`
   `sparseApproxConst ^ d * (log(2 * n) ^ (3 * d / 2) / n) * (k / δ + log(2 * n))`,
where the supremum is over all anchored boxes `B = [0, t_1] × ⋯ × [0, t_d]`. -/
theorem proposition_sparse_approximation
    {d n k : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ] (hsupp : μ (unitCube d)ᶜ = 0) :
    ∃ (κ : ProbabilityTheory.Kernel ((Fin (n * 2 ^ k) → Fin d → ℝ) × Finset (Fin (n * 2 ^ k)))
        (Finset (Fin (n * 2 ^ k)))),
      ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ (Z : Fin (n * 2 ^ k) → Fin d → ℝ) (S : Finset (Fin (n * 2 ^ k))),
        S.card = n → ∀ᵐ Q ∂(κ (Z, S)), Q.card = n) ∧
      ((n : ℝ) * (1 - δ) - 2 * Real.sqrt (n : ℝ) ≤
        ∫ p, ((p.2 ∩ p.1.2).card : ℝ) ∂
          (((Measure.pi fun _ : Fin (n * 2 ^ k) ↦ μ).prod
              (fixedCardSubsetMeasure (n * 2 ^ k) n)) ⊗ₘ κ)) ∧
      (∫ p, supAnchoredBoxSubsampleDiscrepancy n p.1.1 p.2 ∂
          (((Measure.pi fun _ : Fin (n * 2 ^ k) ↦ μ).prod
              (fixedCardSubsetMeasure (n * 2 ^ k) n)) ⊗ₘ κ) ≤
        sparseApproxConst ^ d *
          (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
          ((k : ℝ) / δ + Real.log (2 * (n : ℝ)))) := by
  classical
  obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = n * 2 ^ k := ⟨n * 2 ^ k, rfl⟩
  have hN : 1 ≤ N := hN_eq ▸ Nat.mul_pos hn (Nat.two_pow_pos k)
  let L : ℕ := max 1 ⌈Real.logb 2 (2 * (n : ℝ))⌉₊; have hL : 1 ≤ L := le_max_left 1 _
  let D : ℕ := (dyadicBoxes d L).card
  let equivB : Fin D ≃ dyadicBoxes d L := (dyadicBoxes d L).equivFin.symm
  let U₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hU₁ : IsProbabilityMeasure U₁ := ⟨by simp [U₁]⟩; let Ud := Measure.pi fun _ : Fin d ↦ U₁
  obtain ⟨P_Z, hP_Z_prob, hP_Z_eq⟩ :
      ∃ (P_Z : Measure (Fin N → Fin d → ℝ)), IsProbabilityMeasure P_Z ∧
        P_Z = Measure.pi fun _ : Fin N ↦ μ := ⟨_, inferInstance, rfl⟩
  obtain ⟨P_U, hP_U_prob, hP_U_eq⟩ :
      ∃ (P_U : Measure (Fin N → Fin d → ℝ)), IsProbabilityMeasure P_U ∧
        P_U = Measure.pi fun _ : Fin N ↦ Ud :=
    ⟨_, Measure.pi.instIsProbabilityMeasure _, rfl⟩
  let μS : Measure (Finset (Fin N)) := fixedCardSubsetMeasure N n
  have hn_le_N : n ≤ N := hN_eq ▸ Nat.le_mul_of_pos_right n (Nat.two_pow_pos k)
  have hμS_prob : IsProbabilityMeasure μS := isProbabilityMeasure_fixedCardSubsetMeasure hn_le_N
  obtain ⟨κ_det, hκ_det_markov, hκ_det_eq⟩ :
      ∃ (κ_det : ProbabilityTheory.Kernel
          (((Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ)) × Finset (Fin N)) (Finset (Fin N))),
        ProbabilityTheory.IsMarkovKernel κ_det ∧
        ∀ p, κ_det p = sparseFamKernel (L := L ^ d) hN_eq hn hδ₀ hδ₁
          (incFamily equivB μ p.1.1 p.1.2) p.2 :=
    ⟨augSparseKernel d N n k L D hN_eq equivB hn hδ₀ hδ₁ μ, inferInstance, fun _ ↦ rfl⟩
  obtain ⟨κ_ZU, hκ_ZU_markov, hκ_ZU_eq⟩ :
      ∃ (κ_ZU : ProbabilityTheory.Kernel ((Fin N → Fin d → ℝ) × Finset (Fin N))
          ((Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ))),
        ProbabilityTheory.IsMarkovKernel κ_ZU ∧
        ∀ zs : (Fin N → Fin d → ℝ) × Finset (Fin N),
          κ_ZU zs = (Measure.dirac zs.1).prod P_U := by
    refine ⟨(ProbabilityTheory.Kernel.id.prod (ProbabilityTheory.Kernel.const _ P_U)).comap
      Prod.fst measurable_fst, inferInstance, fun zs ↦ ?_⟩
    ext s hs
    simp [ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.prod_apply,
      ProbabilityTheory.Kernel.id_apply, ProbabilityTheory.Kernel.const_apply]
  obtain ⟨κ_S, hκ_S_markov, hκ_S_eq⟩ :
      ∃ (κ_S : ProbabilityTheory.Kernel ((Fin N → Fin d → ℝ) × Finset (Fin N)) (Finset (Fin N))),
        ProbabilityTheory.IsMarkovKernel κ_S ∧
        ∀ zs : (Fin N → Fin d → ℝ) × Finset (Fin N), κ_S zs = Measure.dirac zs.2 := by
    refine ⟨ProbabilityTheory.Kernel.id.comap Prod.snd measurable_snd, inferInstance, fun zs ↦ ?_⟩
    simp [ProbabilityTheory.Kernel.deterministic_apply]
  obtain ⟨κ, hκ_markov, hκ_eq⟩ :
      ∃ (κ : ProbabilityTheory.Kernel ((Fin N → Fin d → ℝ) × Finset (Fin N)) (Finset (Fin N))),
        ProbabilityTheory.IsMarkovKernel κ ∧ κ = κ_det ∘ₖ (κ_ZU.prod κ_S) :=
    ⟨κ_det ∘ₖ (κ_ZU.prod κ_S), inferInstance, rfl⟩
  have hMS_alpha : MeasurableSingletonClass (Fin N → Fin d → ℝ) := Pi.instMeasurableSingletonClass
  have hcard_ae : ∀ (Z : Fin N → Fin d → ℝ) (S : Finset (Fin N)),
      S.card = n → ∀ᵐ Q ∂(κ (Z, S)), Q.card = n := by
    intro Z S hS
    rw [hκ_eq]
    change ∀ᵐ Q ∂(κ_det ∘ₘ ((κ_ZU.prod κ_S) (Z, S))), Q.card = n
    rw [Measure.ae_comp_iff (MeasurableSet.of_discrete (s := {Q : Finset (Fin N) | Q.card = n}))]
    have hp_snd : ∀ᵐ p ∂((κ_ZU.prod κ_S) (Z, S)), p.2 = S := by
      rw [ProbabilityTheory.Kernel.prod_apply, hκ_S_eq]
      have hmem : ∀ᵐ p ∂((κ_ZU (Z, S)).prod (Measure.dirac (Z, S).2)),
          p.2 ∈ ({S} : Set (Finset (Fin N))) := by
        rw [Measure.ae_prod_iff_ae_ae
          ((MeasurableSet.of_discrete (s := ({S} : Set (Finset (Fin N))))).preimage
            measurable_snd)]
        exact ae_of_all _ fun _ ↦ by rw [ae_dirac_iff (MeasurableSet.of_discrete)]; rfl
      exact hmem.mono fun _ hp ↦ Set.mem_singleton_iff.mp hp
    filter_upwards [hp_snd] with p hpS
    rw [hκ_det_eq]
    by_cases hsp : IsSparseFamily (incFamily equivB μ p.1.1 p.1.2) (L ^ d)
    · exact ((sparseFamKernel_spec_of_isSparseFamily hN_eq hn hδ₀ hδ₁ hsp).1 p.2).mono
        fun Q hQ ↦ hQ.1
    · rw [sparseFamKernel_of_not_isSparseFamily hN_eq hn hδ₀ hδ₁ hsp,
        ProbabilityTheory.Kernel.id_apply, ae_dirac_iff (MeasurableSet.of_discrete), hpS]
      exact hS
  have hint_fin : ∀ (m : Measure (Finset (Fin N))) (hm : IsFiniteMeasure m)
      (f : Finset (Fin N) → ℝ) {C : ℝ}, (∀ Q, |f Q| ≤ C) → Integrable f m := by
    intro m _ f C hf
    have hm_f : Measurable f := Measurable.of_discrete
    exact Integrable.of_bound hm_f.aestronglyMeasurable C
      (ae_of_all _ fun Q ↦ by rw [Real.norm_eq_abs]; exact hf Q)
  refine ⟨hN_eq ▸ κ, ?_, ?_, ?_, ?_⟩
  · subst hN_eq; exact hκ_markov
  · subst hN_eq; exact hcard_ae
  -- 2. Expected overlap bound
  · have hgoal1 :
        (n : ℝ) * (1 - δ) - 2 * Real.sqrt (n : ℝ) ≤
          ∫ p, ((p.2 ∩ p.1.2).card : ℝ) ∂((P_Z.prod μS) ⊗ₘ κ) := by
      let f_ov : ((Fin N → Fin d → ℝ) × Finset (Fin N)) × Finset (Fin N) → ℝ :=
        fun p ↦ ((p.2 ∩ p.1.2).card : ℝ)
      have hf_ov_meas : Measurable f_ov := measurable_card_inter_real N
      have hf_ov_bdd : ∀ p, |f_ov p| ≤ (N : ℝ) := fun p ↦ by
        dsimp [f_ov]; rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
      change (n : ℝ) * (1 - δ) - 2 * Real.sqrt (n : ℝ) ≤ ∫ p, f_ov p ∂((P_Z.prod μS) ⊗ₘ κ)
      have hfk1 := kernel_fubini_aux (α := Fin N → Fin d → ℝ)
        (β := Fin N → Fin d → ℝ) (γ := Finset (Fin N)) (δ := Finset (Fin N))
        P_Z hP_Z_prob P_U hP_U_prob μS hμS_prob κ_det hκ_det_markov
        κ_ZU hκ_ZU_markov hκ_ZU_eq κ_S hκ_S_markov hκ_S_eq κ hκ_markov hκ_eq
        f_ov hf_ov_meas hf_ov_bdd
      rw [hfk1]
      have hm_ov : Measurable fun q :
          (((Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ)) × Finset (Fin N)) × Finset (Fin N) ↦
            ((q.2 ∩ q.1.2).card : ℝ) := measurable_card_inter_real N
      let spKern := fun zu : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) ↦
        sparseFamKernel (L := L ^ d) hN_eq hn hδ₀ hδ₁ (incFamily equivB μ zu.1 zu.2)
      have hmeas_pair :
          Measurable fun pair : Finset (Fin N) × Finset (Fin N) ↦ ((pair.2 ∩ pair.1).card : ℝ) :=
        Measurable.of_discrete
      have hint_pair : ∀ (m : Measure (Finset (Fin N) × Finset (Fin N))) (hm : IsFiniteMeasure m),
          Integrable (fun pair : Finset (Fin N) × Finset (Fin N) ↦
            ((pair.2 ∩ pair.1).card : ℝ)) m :=
        fun m _ ↦ Integrable.of_bound hmeas_pair.aestronglyMeasurable (N : ℝ)
          (ae_of_all _ fun q ↦ by
            rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
            exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N)))
      have hbdd_Q_ov : ∀ (m : Measure (Finset (Fin N))) (hm : IsProbabilityMeasure m)
          (S : Finset (Fin N)), (∫ Q, ((Q ∩ S).card : ℝ) ∂m) ≤ (N : ℝ) := fun m _ S ↦ by
        have hint_Q := hint_fin m inferInstance
          (fun Q ↦ ((Q ∩ S).card : ℝ)) (C := (N : ℝ)) fun Q ↦ by
            rw [abs_of_nonneg (Nat.cast_nonneg _)]
            exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
        exact (integral_mono hint_Q (integrable_const _) fun Q ↦
          Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))).trans_eq
          (by simp)
      have hcomp_ov :
          (∫ q, ((q.2 ∩ q.1.2).card : ℝ) ∂(((P_Z.prod P_U).prod μS) ⊗ₘ κ_det)) =
            ∫ zu, (∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂(μS ⊗ₘ spKern zu)) ∂(P_Z.prod P_U) := by
        have hint_aug :
            Integrable (fun q :
                (((Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ)) × Finset (Fin N)) × Finset (Fin N) ↦
              ((q.2 ∩ q.1.2).card : ℝ)) (((P_Z.prod P_U).prod μS) ⊗ₘ κ_det) :=
          Integrable.of_bound hm_ov.aestronglyMeasurable (N : ℝ) (ae_of_all _ fun q ↦ by
            rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
            exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N)))
        rw [Measure.integral_compProd hint_aug,
          integral_prod (fun p ↦ ∫ Q, ((Q ∩ p.2).card : ℝ) ∂(κ_det p))
            (Integrable.of_bound
              (StronglyMeasurable.integral_kernel_prod_right (κ := κ_det)
                (f := fun p Q ↦ ((Q ∩ p.2).card : ℝ))
                hm_ov.stronglyMeasurable).aestronglyMeasurable
              (N : ℝ) (ae_of_all _ fun p ↦ by
                rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]
                exact hbdd_Q_ov (κ_det p) inferInstance p.2))]
        refine integral_congr_ae (ae_of_all _ fun zu ↦ ?_)
        dsimp only; rw [Measure.integral_compProd (hint_pair _ inferInstance)]
        simp [spKern, hκ_det_eq]
      rw [hcomp_ov]
      have hinner_ov : ∀ zu : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ),
          (n : ℝ) * (1 - δ) - 2 * Real.sqrt (n : ℝ) ≤
            ∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂(μS ⊗ₘ spKern zu) := by
        intro zu
        by_cases hsp : IsSparseFamily (incFamily equivB μ zu.1 zu.2) (L ^ d)
        · exact (sparseFamKernel_spec_of_isSparseFamily hN_eq hn hδ₀ hδ₁ hsp).2
        · dsimp [spKern]
          rw [sparseFamKernel_of_not_isSparseFamily hN_eq hn hδ₀ hδ₁ hsp,
            Measure.integral_compProd (hint_pair _ inferInstance)]
          simp_rw [ProbabilityTheory.Kernel.id_apply, integral_dirac, Finset.inter_self]
          have hae_card : ∀ᵐ S ∂μS, (S.card : ℝ) = (n : ℝ) :=
            (fixedCardSubsetMeasure_ae_card N n).mono fun S hS ↦ by exact_mod_cast hS
          rw [integral_congr_ae hae_card, integral_const, probReal_univ, one_smul]
          have h1 : (n : ℝ) * (1 - δ) ≤ (n : ℝ) := by nlinarith
          have h2 : 0 ≤ 2 * Real.sqrt (n : ℝ) := by positivity
          linarith
      have hsm_ov_zu : StronglyMeasurable fun zu : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) ↦
          ∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂(μS ⊗ₘ spKern zu) := by
        have heq :
            (fun zu : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) ↦
              ∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂(μS ⊗ₘ spKern zu)) =
            fun zu ↦ ∫ S, ∫ Q, ((Q ∩ S).card : ℝ) ∂(κ_det (zu, S)) ∂μS := by
          ext zu; rw [Measure.integral_compProd (hint_pair _ inferInstance)]
          simp [spKern, hκ_det_eq]
        rw [heq]
        exact (StronglyMeasurable.integral_kernel_prod_right (κ := κ_det)
          (f := fun p Q ↦ ((Q ∩ p.2).card : ℝ)) hm_ov.stronglyMeasurable).integral_prod_right'
      calc (n : ℝ) * (1 - δ) - 2 * Real.sqrt (n : ℝ)
          = ∫ _, ((n : ℝ) * (1 - δ) - 2 * Real.sqrt (n : ℝ)) ∂(P_Z.prod P_U) := by simp
        _ ≤ ∫ zu, (∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂(μS ⊗ₘ spKern zu)) ∂(P_Z.prod P_U) :=
            integral_mono (integrable_const _) (Integrable.of_bound hsm_ov_zu.aestronglyMeasurable
              (N : ℝ) (ae_of_all _ fun zu ↦ by
                rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
                  Measure.integral_compProd (hint_pair _ inferInstance)]
                have hint_outer := hint_fin μS inferInstance
                  (fun S ↦ ∫ Q, ((Q ∩ S).card : ℝ) ∂(spKern zu S)) (C := (N : ℝ)) fun S ↦ by
                    rw [abs_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]
                    exact hbdd_Q_ov (spKern zu S) inferInstance S
                calc ∫ S, ∫ Q, ((Q ∩ S).card : ℝ) ∂(spKern zu S) ∂μS
                    ≤ ∫ _, (N : ℝ) ∂μS :=
                      integral_mono hint_outer (integrable_const _) fun S ↦
                        hbdd_Q_ov (spKern zu S) inferInstance S
                  _ = (N : ℝ) := by simp)) hinner_ov
    subst hN_eq; rw [← hP_Z_eq]; exact hgoal1
  -- 3. Expected anchored-box discrepancy bound
  · have hgoal2 :
        (∫ p, supAnchoredBoxSubsampleDiscrepancy n p.1.1 p.2 ∂((P_Z.prod μS) ⊗ₘ κ)) ≤
          sparseApproxConst ^ d *
            (Real.log (2 * (n : ℝ)) ^ (3 * (d : ℝ) / 2) / (n : ℝ)) *
            ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) := by
      let spKern := fun zu : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) ↦
        sparseFamKernel (L := L ^ d) hN_eq hn hδ₀ hδ₁ (incFamily equivB μ zu.1 zu.2)
      let pZhat := fun zu : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) ↦ zhatTransform μ zu.1 zu.2
      let g_disc : ((Fin N → Fin d → ℝ) × Finset (Fin N)) × Finset (Fin N) → ℝ :=
        fun p ↦ if p.2.card ≤ n then supAnchoredBoxSubsampleDiscrepancy n p.1.1 p.2 else 0
      have hg_meas : Measurable g_disc := (measurable_supAnchoredBoxSubsampleDiscrepancy hn hN).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      have hdisc_eq_ite :
          (∫ p, supAnchoredBoxSubsampleDiscrepancy n p.1.1 p.2 ∂((P_Z.prod μS) ⊗ₘ κ)) =
            ∫ p, g_disc p ∂((P_Z.prod μS) ⊗ₘ κ) := by
        refine integral_congr_ae ?_
        have hset_card_n : MeasurableSet
            {q : ((Fin N → Fin d → ℝ) × Finset (Fin N)) × Finset (Fin N) | q.2.card ≤ n} :=
          (MeasurableSet.of_discrete (s := {Q : Finset (Fin N) | Q.card ≤ n})).preimage
            measurable_snd
        have hae_le : ∀ᵐ q ∂((P_Z.prod μS) ⊗ₘ κ), q.2.card ≤ n := by
          rw [Measure.ae_compProd_iff hset_card_n]
          have hae_S : ∀ᵐ zs ∂(P_Z.prod μS), zs.2.card = n :=
            (Measure.ae_prod_iff_ae_ae
              ((MeasurableSet.of_discrete (s := {S : Finset (Fin N) | S.card = n})).preimage
                measurable_snd)).mpr
              (ae_of_all P_Z fun _ ↦ fixedCardSubsetMeasure_ae_card N n)
          filter_upwards [hae_S] with zs hzs
          filter_upwards [hcard_ae zs.1 zs.2 hzs] with Q hQ
          exact hQ.le
        exact hae_le.mono fun q hq ↦ by dsimp [g_disc]; split_ifs; rfl
      rw [hdisc_eq_ite]
      have hg_bdd : ∀ p, |g_disc p| ≤ 2 := fun p ↦ by
        dsimp [g_disc]; split_ifs with hp
        · rw [abs_of_nonneg (supAnchoredBoxSubsampleDiscrepancy_nonneg hn hN hp _)]
          exact supAnchoredBoxSubsampleDiscrepancy_le_two hn hN hp _
        · simp
      refine le_trans (le_of_eq (kernel_fubini_aux (α := Fin N → Fin d → ℝ)
        (β := Fin N → Fin d → ℝ) (γ := Finset (Fin N)) (δ := Finset (Fin N))
        P_Z hP_Z_prob P_U hP_U_prob μS hμS_prob κ_det hκ_det_markov
        κ_ZU hκ_ZU_markov hκ_ZU_eq κ_S hκ_S_markov hκ_S_eq κ hκ_markov hκ_eq
        g_disc hg_meas hg_bdd)) ?_
      let ν : Measure (Fin d → ℝ) :=
        (μ.prod Ud).map fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ randomizedIntegralTransform μ p.1 p.2
      have hν_prob : IsProbabilityMeasure ν :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_randomizedIntegralTransform μ).aemeasurable).mpr
            (Measure.prod.instIsProbabilityMeasure μ Ud)
      have hν_marg : ∀ r : Fin d, ν.map (fun z : Fin d → ℝ ↦ z r) = U₁ := fun r ↦ by
        rw [Measure.map_map (measurable_pi_apply r) (measurable_randomizedIntegralTransform μ)]
        exact (uniformization_general_ae_anchoredBox_iff hsupp).1 r
      have hZhat_meas : Measurable pZhat := measurable_zhatTransform μ
      have hZhat_law : (P_Z.prod P_U).map pZhat = Measure.pi fun _ : Fin N ↦ ν := by
        rw [hP_Z_eq, hP_U_eq]
        have hswap_mp :=
          (measurePreserving_arrowProdEquivProdArrow (Fin d → ℝ) (Fin d → ℝ) (Fin N)
            (fun _ ↦ μ) (fun _ ↦ Ud)).symm
        let g_i : Fin N → (Fin d → ℝ) × (Fin d → ℝ) → Fin d → ℝ :=
          fun _ p ↦ randomizedIntegralTransform μ p.1 p.2
        have hg_meas :
            Measurable
              (fun f : Fin N → (Fin d → ℝ) × (Fin d → ℝ) ↦ fun i ↦ g_i i (f i)) :=
          measurable_pi_iff.mpr fun i ↦
            (measurable_randomizedIntegralTransform μ).comp (measurable_pi_apply i)
        have hcomp_eq : pZhat = (fun f : Fin N → (Fin d → ℝ) × (Fin d → ℝ) ↦ fun i ↦ g_i i (f i)) ∘
            (MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) (Fin d → ℝ) (Fin N)).symm := rfl
        have hpi_map : (Measure.pi fun _ : Fin N ↦ μ.prod Ud).map (fun f i ↦ g_i i (f i)) =
            Measure.pi fun i : Fin N ↦ (μ.prod Ud).map (g_i i) :=
          Measure.pi_map_pi fun _ ↦ (measurable_randomizedIntegralTransform μ).aemeasurable
        rw [hcomp_eq, ← Measure.map_map hg_meas hswap_mp.measurable, hswap_mp.map_eq, hpi_map]
      have hae_Z_cube : ∀ᵐ zu ∂(P_Z.prod P_U), ∀ i : Fin N, zu.1 i ∈ unitCube d := by
        rw [hP_Z_eq, ae_all_iff]; intro i; rw [ae_iff]
        have hpre : {zu : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) | ¬ zu.1 i ∈ unitCube d} =
            ((fun Z : Fin N → Fin d → ℝ ↦ Z i) ⁻¹' (unitCube d)ᶜ) ×ˢ Set.univ := by ext zu; simp
        rw [hpre, Measure.prod_prod,
          ← Measure.map_apply (measurable_pi_apply i) (measurableSet_unitCube (d := d)).compl,
          (measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq, hsupp, zero_mul]
      have hae_U_cube : ∀ᵐ zu ∂(P_Z.prod P_U), ∀ i : Fin N, zu.2 i ∈ unitCube d := by
        rw [hP_U_eq, ae_all_iff]; intro i
        have hUd_cube : Ud (unitCube d)ᶜ = 0 := by
          have hcompl : (unitCube d)ᶜ = ⋃ r : Fin d, {u : Fin d → ℝ | u r ∉ Set.Icc (0 : ℝ) 1} := by
            ext u; simp [mem_unitCube_iff]
          rw [hcompl, measure_iUnion_null_iff]; intro r
          have hpre : {u : Fin d → ℝ | u r ∉ Set.Icc (0 : ℝ) 1} =
              (fun u : Fin d → ℝ ↦ u r) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := rfl
          rw [hpre, ← Measure.map_apply (measurable_pi_apply r) measurableSet_Icc.compl,
            (measurePreserving_eval (fun _ : Fin d ↦ U₁) r).map_eq]; simp [U₁]
        rw [ae_iff]
        have hpre : {zu : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) | ¬ zu.2 i ∈ unitCube d} =
            Set.univ ×ˢ ((fun U : Fin N → Fin d → ℝ ↦ U i) ⁻¹' (unitCube d)ᶜ) := by ext zu; simp
        rw [hpre, Measure.prod_prod,
          ← Measure.map_apply (measurable_pi_apply i) (measurableSet_unitCube (d := d)).compl,
          (measurePreserving_eval (fun _ : Fin N ↦ Ud) i).map_eq, hUd_cube, mul_zero]
      have hae_Zhat_grid : ∀ᵐ zu ∂(P_Z.prod P_U),
          ∀ (i : Fin N) (r : Fin d) (l a : ℕ), pZhat zu i r ≠ (a : ℝ) * (1 / 2 : ℝ) ^ l := by
        have hae_pi := ae_not_mem_dyadicGrid (N := N) hν_marg
        have hset_eq :
            {W : Fin N → Fin d → ℝ | ∀ (i : Fin N) (r : Fin d) (l a : ℕ),
              W i r ≠ (a : ℝ) * (1 / 2 : ℝ) ^ l} =
            ⋂ (i : Fin N), ⋂ (r : Fin d), ⋂ (l : ℕ), ⋂ (a : ℕ),
              {W : Fin N → Fin d → ℝ | W i r = (a : ℝ) * (1 / 2 : ℝ) ^ l}ᶜ := by ext W; simp
        have hmeas_set : MeasurableSet
            {W : Fin N → Fin d → ℝ | ∀ (i : Fin N) (r : Fin d) (l a : ℕ),
              W i r ≠ (a : ℝ) * (1 / 2 : ℝ) ^ l} := by
          rw [hset_eq]
          exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun r ↦
            MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun a ↦
              (measurableSet_eq_fun ((measurable_pi_apply r).comp (measurable_pi_apply i))
                measurable_const).compl
        rw [← hZhat_law] at hae_pi; exact (ae_map_iff hZhat_meas.aemeasurable hmeas_set).mp hae_pi
      have hae_unif_rat : ∀ᵐ zu ∂(P_Z.prod P_U),
          ∀ (i : Fin N) (q : Fin d → ℚ),
            zu.1 i ∈ anchoredBox (fun r ↦ (q r : ℝ)) ↔
              pZhat zu i ∈ anchoredBox (fun r ↦ marginalCdf μ r (q r : ℝ)) := by
        rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro q
        let sA : Set ((Fin d → ℝ) × (Fin d → ℝ)) := {p | p.1 ∈ anchoredBox (fun r ↦ (q r : ℝ))}
        let sB : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
          {p | randomizedIntegralTransform μ p.1 p.2 ∈
            anchoredBox (fun r ↦ marginalCdf μ r (q r : ℝ))}
        have hA : MeasurableSet sA := (measurableSet_anchoredBox _).preimage measurable_fst
        have hB : MeasurableSet sB :=
          (measurableSet_anchoredBox _).preimage (measurable_randomizedIntegralTransform μ)
        have hmeas_q : MeasurableSet {p | p ∈ sA ↔ p ∈ sB} := by
          have heq : {p | p ∈ sA ↔ p ∈ sB} = (sA ∩ sB) ∪ (sAᶜ ∩ sBᶜ) := by
            ext p
            simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
              Set.mem_compl_iff]
            tauto
          rw [heq]; exact (hA.inter hB).union (hA.compl.inter hB.compl)
        have hae_qi : ∀ᵐ p ∂(μ.prod Ud), p ∈ sA ↔ p ∈ sB :=
          (uniformization_general_ae_anchoredBox_iff hsupp).2.mono fun p hp ↦
            hp (fun r ↦ (q r : ℝ))
        let eval_i : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) :=
          fun zu ↦ (zu.1 i, zu.2 i)
        have heval_meas : Measurable eval_i :=
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd)
        have heval_map : (P_Z.prod P_U).map eval_i = μ.prod Ud := by
          rw [hP_Z_eq, hP_U_eq]
          have hmp := (Measure.map_prod_map (Measure.pi fun _ : Fin N ↦ μ)
            (Measure.pi fun _ : Fin N ↦ Ud) (measurable_pi_apply i) (measurable_pi_apply i)).symm
          rwa [(measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq,
            (measurePreserving_eval (fun _ : Fin N ↦ Ud) i).map_eq] at hmp
        rw [← heval_map] at hae_qi
        exact (ae_map_iff heval_meas.aemeasurable hmeas_q).mp hae_qi
      let ε : ℝ := sparseFamilyConst * (Real.sqrt ((L ^ d : ℕ) : ℝ) / (n : ℝ)) *
        ((k : ℝ) / δ + Real.log (2 * (n : ℝ)))
      have hε0 : 0 ≤ ε := by
        have hsf_pos : 0 ≤ sparseFamilyConst := sparseFamilyConst_pos.le
        have hfac_pos : 0 ≤ (k : ℝ) / δ + Real.log (2 * (n : ℝ)) := by
          have hk_nn : 0 ≤ (k : ℝ) / δ := div_nonneg (Nat.cast_nonneg k) hδ₀.le
          have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
          linarith
        positivity
      let bound_zu : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) → ℝ := fun zu ↦
        ((L ^ d : ℝ) + (d : ℝ)) * ε + 2 * (d : ℝ) * ((maxSliceCount L (pZhat zu) : ℝ) / (N : ℝ))
      have hm_g_aug :
          Measurable fun q :
              (((Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ)) × Finset (Fin N)) × Finset (Fin N) ↦
            g_disc ((q.1.1.1, q.1.2), q.2) :=
        hg_meas.comp (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      have hcomp_disc :
          (∫ q, g_disc ((q.1.1.1, q.1.2), q.2) ∂(((P_Z.prod P_U).prod μS) ⊗ₘ κ_det)) =
            ∫ zu, (∫ S, (∫ Q, g_disc ((zu.1, S), Q) ∂(spKern zu S)) ∂μS) ∂(P_Z.prod P_U) := by
        have hf_int2 :
            Integrable (fun q :
                (((Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ)) × Finset (Fin N)) × Finset (Fin N) ↦
              g_disc ((q.1.1.1, q.1.2), q.2)) (((P_Z.prod P_U).prod μS) ⊗ₘ κ_det) :=
          Integrable.of_bound hm_g_aug.aestronglyMeasurable 2 (ae_of_all _ fun q ↦ by
            rw [Real.norm_eq_abs]; exact hg_bdd _)
        rw [Measure.integral_compProd hf_int2,
          integral_prod (fun p ↦ ∫ Q, g_disc ((p.1.1, p.2), Q) ∂(κ_det p))
            (Integrable.of_bound
              (StronglyMeasurable.integral_kernel_prod_right (κ := κ_det)
                (f := fun p Q ↦ g_disc ((p.1.1, p.2), Q))
                hm_g_aug.stronglyMeasurable).aestronglyMeasurable
              2 (ae_of_all _ fun p ↦ by
                rw [Real.norm_eq_abs]
                calc |∫ Q, g_disc ((p.1.1, p.2), Q) ∂(κ_det p)|
                    ≤ ∫ Q, |g_disc ((p.1.1, p.2), Q)| ∂(κ_det p) := abs_integral_le_integral_abs
                  _ ≤ ∫ _, (2 : ℝ) ∂(κ_det p) :=
                      integral_mono
                        ((hint_fin (κ_det p) inferInstance
                          (fun Q ↦ g_disc ((p.1.1, p.2), Q)) (C := 2) fun Q ↦ hg_bdd _).norm)
                        (integrable_const _) (fun _ ↦ hg_bdd _)
                  _ = 2 := by simp))]
        simp [spKern, hκ_det_eq]
      rw [hcomp_disc]
      have hae_zu_bound : ∀ᵐ zu ∂(P_Z.prod P_U),
          (∫ S, (∫ Q, g_disc ((zu.1, S), Q) ∂(spKern zu S)) ∂μS) ≤ bound_zu zu := by
        filter_upwards [hae_Z_cube, hae_U_cube, hae_Zhat_grid, hae_unif_rat] with
          zu hZc hUc hZg hZu
        have hZhat_cube : ∀ i : Fin N, pZhat zu i ∈ unitCube d := fun i ↦
          randomizedIntegralTransform_mem_unitCube (hUc i)
        have hsp : IsSparseFamily (incFamily equivB μ zu.1 zu.2) (L ^ d) := by
          intro i
          have hle := card_dyadicBoxes_mem_le_of_not_dyadic L (fun r l hl a ↦ hZg i r l a)
          have hcard_eq :
              (Finset.univ.filter fun j ↦ i ∈ incFamily equivB μ zu.1 zu.2 j).card =
                ((dyadicBoxes d L).filter fun B ↦ pZhat zu i ∈ B).card := by
            refine Finset.card_bij (fun j _ ↦ (equivB j).1) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
              (fun B hB ↦ ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, incFamily] at hj ⊢
              exact ⟨(equivB j).2, hj⟩
            · exact equivB.injective (Subtype.ext h)
            · simp only [Finset.mem_filter] at hB
              refine ⟨equivB.symm ⟨B, hB.1⟩, ?_, by simp⟩
              simp only [incFamily, Finset.mem_filter, Finset.mem_univ, true_and,
                Equiv.apply_symm_apply]
              exact hB.2
          rwa [hcard_eq]
        have hspec := (sparseFamKernel_spec_of_isSparseFamily hN_eq hn hδ₀ hδ₁ hsp).1
        have hS_bound : ∀ S : Finset (Fin N),
            (∫ Q, g_disc ((zu.1, S), Q) ∂(spKern zu S)) ≤ bound_zu zu := by
          intro S
          have hQ_ae : ∀ᵐ Q ∂(spKern zu S), g_disc ((zu.1, S), Q) ≤ bound_zu zu := by
            filter_upwards [hspec S] with Q ⟨hQn, hQdisc⟩
            simp only [g_disc, hQn.le, ↓reduceIte]
            have hdyad_B : ∀ B ∈ dyadicBoxes d L,
                |(1 / (n : ℝ)) * ∑ i ∈ Q, B.indicator (1 : (Fin d → ℝ) → ℝ) (pZhat zu i) -
                  (1 / (N : ℝ)) * ∑ i : Fin N,
                    B.indicator (1 : (Fin d → ℝ) → ℝ) (pZhat zu i)| ≤ ε := by
              intro B hB
              let j := equivB.symm ⟨B, hB⟩
              have hjB : (equivB j).1 = B := by simp [j]
              have hdisc_j := hQdisc j
              have hsum_Q :
                  ((incFamily equivB μ zu.1 zu.2 j ∩ Q).card : ℝ) =
                    ∑ i ∈ Q, B.indicator (1 : (Fin d → ℝ) → ℝ) (pZhat zu i) := by
                have hfilter : incFamily equivB μ zu.1 zu.2 j ∩ Q =
                    Q.filter fun i ↦ pZhat zu i ∈ B := by
                  ext i
                  simp only [incFamily, hjB, Finset.mem_inter, Finset.mem_filter,
                    Finset.mem_univ, true_and, and_comm]
                  rfl
                rw [hfilter, ← Finset.sum_boole]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp [Set.indicator_apply]
              have hsum_N :
                  ((incFamily equivB μ zu.1 zu.2 j).card : ℝ) =
                    ∑ i : Fin N, B.indicator (1 : (Fin d → ℝ) → ℝ) (pZhat zu i) := by
                have hfilter : incFamily equivB μ zu.1 zu.2 j =
                    Finset.univ.filter fun i ↦ pZhat zu i ∈ B := by
                  ext i; simp only [incFamily, hjB, Finset.mem_filter, Finset.mem_univ, true_and]
                  rfl
                rw [hfilter, ← Finset.sum_boole]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp [Set.indicator_apply]
              rw [hsum_Q, hsum_N] at hdisc_j
              simpa only [one_div_mul_eq_div] using hdisc_j
            have hsup_Zhat := supAnchoredBoxSubsampleDiscrepancy_le_of_dyadic hL hn hN hQn
              hZhat_cube hZg hε0 hdyad_B
            have hsup_le : supAnchoredBoxSubsampleDiscrepancy n zu.1 Q ≤
                supAnchoredBoxSubsampleDiscrepancy n (pZhat zu) Q := by
              rw [supAnchoredBoxSubsampleDiscrepancy_eq_rat hn hN hQn.le]
              refine ciSup_le fun q ↦ ?_
              let t' : Fin d → ℝ := fun r ↦ marginalCdf μ r (q r : ℝ)
              have hdisc_eq : anchoredBoxSubsampleDiscrepancy n zu.1 Q (fun r ↦ (q r : ℝ)) =
                  anchoredBoxSubsampleDiscrepancy n (pZhat zu) Q t' := by
                have hind_eq : ∀ i : Fin N,
                    (anchoredBox (fun r ↦ (q r : ℝ))).indicator (1 : (Fin d → ℝ) → ℝ) (zu.1 i) =
                      (anchoredBox t').indicator (1 : (Fin d → ℝ) → ℝ) (pZhat zu i) := by
                  intro i; simp only [Set.indicator_apply, Pi.one_apply]
                  exact if_congr (hZu i q) rfl rfl
                simp only [anchoredBoxSubsampleDiscrepancy_def, hind_eq]
              rw [hdisc_eq]
              exact le_ciSup
                (bddAbove_range_anchoredBoxSubsampleDiscrepancy hn hN hQn.le (pZhat zu)) t'
            exact hsup_le.trans hsup_Zhat
          have hint_Q := hint_fin (spKern zu S) inferInstance
            (fun Q ↦ g_disc ((zu.1, S), Q)) (C := 2) fun Q ↦ hg_bdd _
          exact (integral_mono_ae hint_Q (integrable_const _) hQ_ae).trans_eq
            (by rw [integral_const, probReal_univ, one_smul])
        have hint_S_disc := hint_fin μS inferInstance
          (fun S ↦ ∫ Q, g_disc ((zu.1, S), Q) ∂(spKern zu S)) (C := 2) fun S ↦ by
            rw [abs_of_nonneg (integral_nonneg fun _ ↦
              by dsimp [g_disc]; split_ifs with hp
                 · exact supAnchoredBoxSubsampleDiscrepancy_nonneg hn hN hp _
                 · exact le_rfl)]
            have hint_Q := hint_fin (spKern zu S) inferInstance
              (fun Q ↦ g_disc ((zu.1, S), Q)) (C := 2) fun Q ↦ hg_bdd _
            exact (integral_mono hint_Q (integrable_const _) fun Q ↦
              (le_abs_self _).trans (hg_bdd _)).trans_eq (by simp)
        exact (integral_mono hint_S_disc (integrable_const _) hS_bound).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])
      have hmax_int : Integrable (fun zu : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) ↦
          (maxSliceCount L (pZhat zu) : ℝ)) (P_Z.prod P_U) :=
        Integrable.of_bound
          ((measurable_maxSliceCount_real d L N).comp hZhat_meas).aestronglyMeasurable
          (N : ℝ) (ae_of_all _ fun zu ↦ by
            rw [Real.norm_of_nonneg (Nat.cast_nonneg _), maxSliceCount_def]
            exact Nat.cast_le.mpr (Finset.sup_le fun _ _ ↦
              (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)))
      have hbound_int : Integrable bound_zu (P_Z.prod P_U) :=
        (integrable_const _).add ((hmax_int.div_const _).const_mul _)
      have hslice_exp :
          (∫ zu, (maxSliceCount L (pZhat zu) : ℝ) ∂(P_Z.prod P_U)) ≤
            4 * ((N : ℝ) * (1 / 2 : ℝ) ^ L + Real.log ((d : ℝ) * (2 : ℝ) ^ L)) := by
        rw [← integral_map hZhat_meas.aemeasurable
          (measurable_maxSliceCount_real d L N).aestronglyMeasurable, hZhat_law]
        exact expected_max_slice_count_le hd hL hN hν_marg
      have hbound_exp :
          (∫ zu, bound_zu zu ∂(P_Z.prod P_U)) ≤
            ((L ^ d : ℝ) + (d : ℝ)) * ε +
              (2 * (d : ℝ) / (N : ℝ)) *
                (4 * ((N : ℝ) * (1 / 2 : ℝ) ^ L + Real.log ((d : ℝ) * (2 : ℝ) ^ L))) := by
        dsimp [bound_zu]
        rw [integral_add (integrable_const _) ((hmax_int.div_const _).const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul, integral_div]
        have hrearr :
            2 * (d : ℝ) *
                ((∫ zu, (maxSliceCount L (pZhat zu) : ℝ) ∂(P_Z.prod P_U)) / (N : ℝ)) =
              (2 * (d : ℝ) / (N : ℝ)) *
                (∫ zu, (maxSliceCount L (pZhat zu) : ℝ) ∂(P_Z.prod P_U)) := by ring
        rw [hrearr]
        have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
        gcongr
      have hsm_left :
          StronglyMeasurable fun zu : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) ↦
            ∫ S, (∫ Q, g_disc ((zu.1, S), Q) ∂(spKern zu S)) ∂μS := by
        have h0 := (StronglyMeasurable.integral_kernel_prod_right (κ := κ_det)
          (f := fun p Q ↦ g_disc ((p.1.1, p.2), Q))
          hm_g_aug.stronglyMeasurable).integral_prod_right' (ν := μS)
        simpa only [spKern, hκ_det_eq] using h0
      have hleft_int : Integrable (fun zu : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) ↦
          ∫ S, (∫ Q, g_disc ((zu.1, S), Q) ∂(spKern zu S)) ∂μS) (P_Z.prod P_U) :=
        Integrable.of_bound hsm_left.aestronglyMeasurable
          2 (ae_of_all _ fun zu ↦ by
            rw [Real.norm_eq_abs]
            have hbdd_S_abs : ∀ S : Finset (Fin N),
                |∫ Q, g_disc ((zu.1, S), Q) ∂(spKern zu S)| ≤ 2 := fun S ↦ by
              have hint_Q := hint_fin (spKern zu S) inferInstance
                (fun Q ↦ g_disc ((zu.1, S), Q)) (C := 2) fun Q ↦ hg_bdd _
              exact (abs_integral_le_integral_abs.trans
                (integral_mono hint_Q.norm (integrable_const _) fun Q ↦ hg_bdd _)).trans_eq
                (by simp)
            have hint_outer := hint_fin μS inferInstance
              (fun S ↦ |∫ Q, g_disc ((zu.1, S), Q) ∂(spKern zu S)|) (C := 2) fun S ↦ by
                rw [abs_abs]; exact hbdd_S_abs S
            calc |∫ S, ∫ Q, g_disc ((zu.1, S), Q) ∂(spKern zu S) ∂μS|
                ≤ ∫ S, |∫ Q, g_disc ((zu.1, S), Q) ∂(spKern zu S)| ∂μS :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _, (2 : ℝ) ∂μS :=
                  integral_mono hint_outer (integrable_const _) fun S ↦ hbdd_S_abs S
              _ = 2 := by simp)
      have halg := sparse_approx_algebraic_bound (k := k) hd hn hδ₀
      rw [← hN_eq] at halg
      exact (integral_mono_ae hleft_int hbound_int hae_zu_bound).trans
        (hbound_exp.trans halg)
    subst hN_eq; rw [← hP_Z_eq]; exact hgoal2

end SparseApproximation

/- Unconditional non-degenerate non-vacuity witness for `proposition_sparse_approximation` on
`[0, 1]^2` with `d = 2, n = 25, k = 1, δ = 1 / 2` (`Fin 2` is non-subsingleton, `n = 25 ≥ 2`, and
`25 * (1 - 1 / 2) - 2 * √25 = 5 / 2 > 0`). -/
example :
    let μ : Measure (Fin 2 → ℝ) :=
      Measure.pi fun _ : Fin 2 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
    ∃ (κ : ProbabilityTheory.Kernel ((Fin (25 * 2 ^ 1) → Fin 2 → ℝ) × Finset (Fin (25 * 2 ^ 1)))
        (Finset (Fin (25 * 2 ^ 1)))),
      ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ (Z : Fin (25 * 2 ^ 1) → Fin 2 → ℝ) (S : Finset (Fin (25 * 2 ^ 1))),
        S.card = 25 → ∀ᵐ Q ∂(κ (Z, S)), Q.card = 25) ∧
      ((25 : ℝ) * (1 - (1 / 2 : ℝ)) - 2 * Real.sqrt (25 : ℝ) ≤
        ∫ p, ((p.2 ∩ p.1.2).card : ℝ) ∂
          (((Measure.pi fun _ : Fin (25 * 2 ^ 1) ↦ μ).prod
              (fixedCardSubsetMeasure (25 * 2 ^ 1) 25)) ⊗ₘ κ)) ∧
      (∫ p, supAnchoredBoxSubsampleDiscrepancy 25 p.1.1 p.2 ∂
          (((Measure.pi fun _ : Fin (25 * 2 ^ 1) ↦ μ).prod
              (fixedCardSubsetMeasure (25 * 2 ^ 1) 25)) ⊗ₘ κ) ≤
        sparseApproxConst ^ 2 *
          (Real.log (2 * (25 : ℝ)) ^ (3 * (2 : ℝ) / 2) / (25 : ℝ)) *
          ((1 : ℝ) / (1 / 2 : ℝ) + Real.log (2 * (25 : ℝ)))) := by
  intro μ
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hsupp : μ (unitCube 2)ᶜ = 0 := by
    have hcompl : (unitCube 2)ᶜ =
        ⋃ r : Fin 2, {u : Fin 2 → ℝ | u r ∉ Set.Icc (0 : ℝ) 1} := by
      ext u
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc,
        mem_unitCube_iff, not_forall]
    rw [hcompl, measure_iUnion_null_iff]; intro r
    have hpre : {u : Fin 2 → ℝ | u r ∉ Set.Icc (0 : ℝ) 1} =
        (fun u : Fin 2 → ℝ ↦ u r) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply r) measurableSet_Icc.compl,
      (measurePreserving_eval (fun _ : Fin 2 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) r).map_eq]
    simp
  have hprop := proposition_sparse_approximation (d := 2) (n := 25) (k := 1) (δ := (1 / 2 : ℝ))
    (by decide) (by decide) (by norm_num) (by norm_num) (μ := μ) hsupp
  simpa only [Nat.cast_ofNat, Nat.cast_one] using hprop

end Papers.arxiv_2607_12263
