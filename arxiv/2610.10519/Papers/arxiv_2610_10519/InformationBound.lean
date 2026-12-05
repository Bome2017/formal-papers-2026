module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Luka Radić, Vikrant Singhal, Amartya Sanyal,
"Why Forget-Only Unlearning Needs Memorization", arXiv:2610.10519 (v1),
https://arxiv.org/abs/2610.10519. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2610.10519/README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Papers.arxiv_2610_10519.Preliminaries

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Information Lower Bound over Deletion Permutations (Proposition 4.1)

Formalizes Section 4.1 (`\label{sec:memorisation}`, `\label{pp:information-lb}`) and Appendix C
* (`\label{app:memorization-proofs}`, lines 1–48) of Radić, Singhal, and Sanyal, *Why Forget-Only
* Unlearning Needs Memorization* (`arXiv:2610.10519`): data processing, deletion-sequence prefixes,
* posterior-entropy decomposition (`toReal_mutualInfoRV_eq_shannonEntropy_sub_integral`),
* finite-vector entropy (`vecEntropy`, `vecCondEntropy`), and Proposition 4.1 on general
* measurable and finite `W_mem` (`mutualInfoRV_le_sum_condMutualInfoRVReal_of_measurable`,
* `mutualInfoRV_le_sum_condMutualInfoRVReal`).

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2610_10519

section Proposition41

/-- **Markov-kernel data processing for mutual information on general spaces**: if $(M, Y)$ is
obtained by passing $S$ through a Markov kernel $\kappa$ with $M$ fixed,
  then $I(M;Y) \le I(M;S)$. -/
theorem mutualInfoRV_le_of_condIndepKernel {Ω D W Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace D] [MeasurableSpace W] [MeasurableSpace Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → W} {S : Ω → D} {Y_rv : Ω → Y} (hM : AEMeasurable M P)
    (hS : AEMeasurable S P) (hY : AEMeasurable Y_rv P) (κ : Kernel D Y) [IsMarkovKernel κ]
    (hjoint : P.map (fun ω ↦ (M ω, Y_rv ω)) =
      (Kernel.parallelComp Kernel.id κ) ∘ₘ (P.map (fun ω ↦ (M ω, S ω))))
    (hmarg : P.map Y_rv = κ ∘ₘ (P.map S)) : mutualInfoRV M Y_rv P ≤ mutualInfoRV M S P := by
  have hprod : (P.map (fun ω ↦ (M ω, Y_rv ω))).fst.prod (P.map (fun ω ↦ (M ω, Y_rv ω))).snd =
      (Kernel.parallelComp Kernel.id κ) ∘ₘ
        ((P.map (fun ω ↦ (M ω, S ω))).fst.prod (P.map (fun ω ↦ (M ω, S ω))).snd) := by
    rw [Measure.fst_map_prodMk₀ hM hY, Measure.snd_map_prodMk₀ hM hY, Measure.fst_map_prodMk₀ hM hS,
      Measure.snd_map_prodMk₀ hM hS, hmarg]; ext E hE
    rw [Measure.prod_apply hE, Measure.bind_apply hE (Kernel.aemeasurable _),
      lintegral_prod _ (Kernel.measurable_coe _ hE).aemeasurable]
    refine lintegral_congr fun _ ↦ ?_
    rw [Measure.bind_apply (measurable_prodMk_left hE) κ.aemeasurable]
    exact lintegral_congr fun _ ↦ by rw [Kernel.parallelComp_apply, Kernel.id_apply,
      Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hE]
  rw [mutualInfoRV_def, mutualInfoRV_def, mutualInfo_def, mutualInfo_def,
    ← renyiDiv_one, ← renyiDiv_one, hprod, hjoint]
  exact renyiDiv_comp_right_le 1 (Kernel.parallelComp Kernel.id κ)

/-- **Conditional data-processing inequality (`appendix_memorization_proofs.tex` lines 36–47)**:
if $A \perp B \mid (C, Z)$, then $I(A; B \mid Z) \le I(C; B \mid Z)$. -/
theorem condMutualInfoRVReal_le_of_condMutualInfoRVReal_eq_zero {Ω A B C Z : Type*}
    [MeasurableSpace Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype Z] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace C] [MeasurableSingletonClass C] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {P : Measure Ω} [IsProbabilityMeasure P] {A_rv : Ω → A}
    {B_rv : Ω → B} {C_rv : Ω → C} {Z_rv : Ω → Z} (hA : AEMeasurable A_rv P)
    (hB : AEMeasurable B_rv P) (hC : AEMeasurable C_rv P) (hZ : AEMeasurable Z_rv P)
    (hindep : condMutualInfoRVReal A_rv B_rv (fun ω ↦ (C_rv ω, Z_rv ω)) P = 0) :
    condMutualInfoRVReal A_rv B_rv Z_rv P ≤ condMutualInfoRVReal C_rv B_rv Z_rv P := by
  have h1 : condMutualInfoRVReal B_rv A_rv (fun ω ↦ (C_rv ω, Z_rv ω)) P = 0 := by
    rw [condMutualInfoRVReal_comm hB hA (hC.prodMk hZ), hindep]
  rw [condMutualInfoRVReal_eq_cond_sub hB hA (hC.prodMk hZ)] at h1
  have h2 := condEntropyRVReal_prod_right_le hB hC (hA.prodMk hZ)
  have hassoc : condEntropyRVReal B_rv (fun ω ↦ (C_rv ω, (A_rv ω, Z_rv ω))) P =
      condEntropyRVReal B_rv (fun ω ↦ (A_rv ω, (C_rv ω, Z_rv ω))) P := by
    let e : A × (C × Z) ≃ᵐ C × (A × Z) := (MeasurableEquiv.prodAssoc).symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Z)).trans
        MeasurableEquiv.prodAssoc)
    change condEntropyRVReal B_rv (e ∘ fun ω ↦ (A_rv ω, (C_rv ω, Z_rv ω))) P = _
    exact condEntropyRVReal_comp_equiv_right e hB (hA.prodMk (hC.prodMk hZ))
  rw [condMutualInfoRVReal_comm hA hB hZ, condMutualInfoRVReal_comm hC hB hZ,
    condMutualInfoRVReal_eq_cond_sub hB hA hZ, condMutualInfoRVReal_eq_cond_sub hB hC hZ]; linarith

/-- Prefix tuple $A_{\pi(< i)} = (A_{\pi(0)}, \dots, A_{\pi(i-1)})$ indexed by `Fin i.val`. -/
@[expose] def strictPrefixTuple {K : ℕ} {α : Type*} (π : Equiv.Perm (Fin K)) (A : Fin K → α)
    (i : Fin K) : Fin i.val → α := fun j ↦ A (π ⟨j.val, j.isLt.trans i.isLt⟩)

@[simp, grind =] theorem strictPrefixTuple_apply {K : ℕ} {α : Type*} (π : Equiv.Perm (Fin K))
    (A : Fin K → α) (i : Fin K) (j : Fin i.val) :
    strictPrefixTuple π A i j = A (π ⟨j.val, j.isLt.trans i.isLt⟩) := rfl

/-- Inclusive prefix tuple $A_{\pi(\le i)} = (A_{\pi(0)}, \dots, A_{\pi(i)})$. -/
@[expose] def inclusivePrefixTuple {K : ℕ} {α : Type*} (π : Equiv.Perm (Fin K)) (A : Fin K → α)
    (i : Fin K) : Fin (i.val + 1) → α :=
  fun j ↦ A (π ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt i.isLt)⟩)

@[simp, grind =] theorem inclusivePrefixTuple_apply {K : ℕ} {α : Type*} (π : Equiv.Perm (Fin K))
    (A : Fin K → α) (i : Fin K) (j : Fin (i.val + 1)) : inclusivePrefixTuple π A i j =
    A (π ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt i.isLt)⟩) := rfl

private def permPairEquiv {K : ℕ} (W U : Type*) [MeasurableSpace W] [MeasurableSpace U] [Fintype W]
    [Fintype U] [MeasurableSingletonClass W] [MeasurableSingletonClass U]
    (π : Equiv.Perm (Fin K)) : ((Fin K → W) × (Fin K → U)) ≃ᵐ (Fin K → W × U) :=
  ⟨⟨fun p i ↦ (p.1 (π i), p.2 (π i)), fun q ↦ (fun k ↦ (q (π.symm k)).1, fun k ↦ (q (π.symm k)).2),
    fun ⟨_, _⟩ ↦ by ext k <;> simp, fun _ ↦ by ext i <;> simp⟩,
   Measurable.of_discrete, Measurable.of_discrete⟩

private def prefixProdEquiv (W U : Type*) [MeasurableSpace W] [MeasurableSpace U] [Fintype W]
    [Fintype U] [MeasurableSingletonClass W] [MeasurableSingletonClass U] (k : ℕ) :
    (Fin k → W × U) ≃ᵐ (Fin k → W) × (Fin k → U) :=
  ⟨⟨fun q ↦ (fun j ↦ (q j).1, fun j ↦ (q j).2), fun p j ↦ (p.1 j, p.2 j),
    fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, Measurable.of_discrete, Measurable.of_discrete⟩

private def stepLeEquiv (W U : Type*) [MeasurableSpace W] [MeasurableSpace U] [Fintype W]
    [Fintype U] [MeasurableSingletonClass W] [MeasurableSingletonClass U] (k : ℕ) :
    U × ((Fin k → W) × (Fin k → U)) ≃ᵐ (Fin k → W) × (Fin (k + 1) → U) :=
  ⟨⟨fun p ↦ (p.2.1, Fin.snoc p.2.2 p.1), fun q ↦ (q.2 (Fin.last k), (q.1, Fin.init q.2)),
    fun ⟨u, ⟨_, ult⟩⟩ ↦ Prod.ext (Fin.snoc_last (α := fun _ ↦ U) u ult)
      (Prod.ext rfl (funext fun j ↦ congrFun (Fin.init_snoc (α := fun _ ↦ U) u ult) j)),
    fun ⟨_, ule⟩ ↦ Prod.ext rfl (Fin.snoc_init_self ule)⟩,
   Measurable.of_discrete, Measurable.of_discrete⟩

private lemma stepLeEquiv_apply {Ω W U : Type*} [MeasurableSpace W] [MeasurableSpace U] [Fintype W]
    [Fintype U] [MeasurableSingletonClass W] [MeasurableSingletonClass U] {K : ℕ}
    (π : Equiv.Perm (Fin K)) (W_tgt : Fin K → Ω → W) (U_req : Fin K → Ω → U) (i : Fin K) (ω : Ω) :
    stepLeEquiv W U i.val (U_req (π i) ω, (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
      strictPrefixTuple π (fun k ↦ U_req k ω) i)) =
      (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
        inclusivePrefixTuple π (fun k ↦ U_req k ω) i) :=
  Prod.ext rfl (funext (Fin.lastCases (by simp [stepLeEquiv, inclusivePrefixTuple])
    fun j ↦ by simp [stepLeEquiv, inclusivePrefixTuple, strictPrefixTuple]))

end Proposition41

section MeasurablePosterior

private lemma isProbabilityMeasure_map {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → β} (hf : AEMeasurable f P) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (E : Set α) : (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma rnDeriv_finset_sum {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (μ : Measure α) [∀ i, IsFiniteMeasure (ν i)] [IsFiniteMeasure μ] :
    (∑ i ∈ s, ν i).rnDeriv μ =ᵐ[μ] ∑ i ∈ s, (ν i).rnDeriv μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    filter_upwards [Measure.rnDeriv_add (ν i) (∑ j ∈ s, ν j) μ, ih] with x hx1 hx2
    simpa [Pi.add_apply, hx2] using hx1

private lemma restrict_map_congr_ae {Ω W_mem Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace W_mem] [MeasurableSpace Y] {P : Measure Ω} {M : Ω → W_mem} {Y_rv : Ω → Y}
    (hM : AEMeasurable M P) (hY : AEMeasurable Y_rv P) (y : Y) :
    (P.restrict (Y_rv ⁻¹' {y})).map M = (P.restrict ((hY.mk Y_rv) ⁻¹' {y})).map (hM.mk M) := by
  rw [Measure.restrict_congr_set (show (Y_rv ⁻¹' {y} : Set Ω) =ᵐ[P] hY.mk Y_rv ⁻¹' {y} from
    hY.ae_eq_mk.mono fun ω hω ↦ by simp [Set.mem_preimage, hω])]
  exact Measure.map_congr (ae_restrict_of_ae hM.ae_eq_mk)

private lemma restrict_map_le_map {Ω W_mem : Type*} [MeasurableSpace Ω] [MeasurableSpace W_mem]
    {P : Measure Ω} {M : Ω → W_mem} (hM : AEMeasurable M P) (s : Set Ω) :
    (P.restrict s).map M ≤ P.map M := by
  rw [Measure.map_congr (ae_restrict_of_ae hM.ae_eq_mk), Measure.map_congr hM.ae_eq_mk]
  exact Measure.map_mono Measure.restrict_le_self hM.measurable_mk

private lemma measure_biUnion_preimage_filter_eq {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Measure Ω} {Y' : Ω → Y}
    (hY' : Measurable Y') (S : Finset Y) {A : Set Ω} (hA : MeasurableSet A) :
    ∑ y ∈ S, P (A ∩ Y' ⁻¹' {y}) = P (A ∩ ⋃ y ∈ S, Y' ⁻¹' {y}) := by
  rw [← measure_biUnion_finset (fun y _ z _ hyz ↦ Set.disjoint_iff_forall_ne.2 fun ω h1 _ h2 h_eq ↦
    by subst h_eq; exact hyz (Eq.symm (by simpa using h1.2) |>.trans h2.2))
    (fun y _ ↦ hA.inter ((measurableSet_singleton y).preimage hY'))]; congr 1; ext ω; simp

private lemma restrict_comp_map_eq_sum {Ω W_mem Y B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace W_mem] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [DecidableEq B] {P : Measure Ω} {M : Ω → W_mem} {Y_rv : Ω → Y} (hM : AEMeasurable M P)
    (hY : AEMeasurable Y_rv P) (f : Y → B) (b : B) : (P.restrict ((f ∘ Y_rv) ⁻¹' {b})).map M =
    ∑ y ∈ Finset.univ.filter (fun y ↦ f y = b), (P.restrict (Y_rv ⁻¹' {y})).map M := by
  rw [Measure.restrict_congr_set (show ((f ∘ Y_rv) ⁻¹' {b} : Set Ω) =ᵐ[P]
    (f ∘ hY.mk Y_rv) ⁻¹' {b} from
    hY.ae_eq_mk.mono fun ω hω ↦ by simp [Set.mem_preimage, hω]),
    Measure.map_congr (ae_restrict_of_ae hM.ae_eq_mk)]
  ext E hE; rw [measure_finset_sum_apply, Measure.map_apply hM.measurable_mk hE,
    Measure.restrict_apply (hE.preimage hM.measurable_mk)]
  simp_rw [fun y : Y ↦ show ((P.restrict (Y_rv ⁻¹' {y})).map M) E =
      P (hM.mk M ⁻¹' E ∩ hY.mk Y_rv ⁻¹' {y}) by
    rw [restrict_map_congr_ae hM hY y, Measure.map_apply hM.measurable_mk hE,
      Measure.restrict_apply (hE.preimage hM.measurable_mk)],
    measure_biUnion_preimage_filter_eq (P := P) hY.measurable_mk _ (hE.preimage hM.measurable_mk)]
  congr 1; ext ω; simp [Set.mem_preimage]

/-- Posterior Radon–Nikodym weights form a probability vector `(P.map M)`-a.e. -/
theorem ae_nonneg_and_sum_eq_one_rnDeriv_restrict_map {Ω W_mem Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace W_mem] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → W_mem} {Y_rv : Ω → Y}
    (hM : AEMeasurable M P) (hY : AEMeasurable Y_rv P) : ∀ᵐ m ∂(P.map M),
    (∀ y : Y, 0 ≤ (((P.restrict (Y_rv ⁻¹' {y})).map M).rnDeriv (P.map M) m).toReal) ∧
    ∑ y : Y, (((P.restrict (Y_rv ⁻¹' {y})).map M).rnDeriv (P.map M) m).toReal = 1 := by
  let μ_M := P.map M; let ν : Y → Measure W_mem := fun y ↦ (P.restrict (Y_rv ⁻¹' {y})).map M
  have hsum_eq : ∑ y : Y, ν y = μ_M := by
    have h1 := restrict_comp_map_eq_sum hM hY (fun _ : Y ↦ ()) ()
    simp only [Finset.filter_true] at h1
    rw [show ((fun _ : Y ↦ ()) ∘ Y_rv) ⁻¹' {()} = Set.univ by ext ω; simp,
      Measure.restrict_univ] at h1; exact h1.symm
  filter_upwards [ae_all_iff.2 fun y : Y ↦ Measure.rnDeriv_le_one_of_le (restrict_map_le_map hM _),
    rnDeriv_finset_sum Finset.univ ν μ_M, Measure.rnDeriv_self μ_M] with m hm_le hm_sum hm_self
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  have hm' : (∑ y : Y, ν y).rnDeriv μ_M m = ∑ y : Y, (ν y).rnDeriv μ_M m := by simpa using hm_sum
  rw [← ENNReal.toReal_sum fun y _ ↦ ((hm_le y).trans_lt (by simp)).ne, ← hm', hsum_eq, hm_self,
    ENNReal.toReal_one]

/-- Expectation under `P.map M` of the posterior weight for `{Y_rv = y}` is
`(P.map Y_rv).real {y}`. -/
theorem integral_rnDeriv_restrict_map {Ω W_mem Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace W_mem] [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → W_mem} {Y_rv : Ω → Y} (hM : AEMeasurable M P)
    (hY : AEMeasurable Y_rv P) (y : Y) :
    ∫ m, (((P.restrict (Y_rv ⁻¹' {y})).map M).rnDeriv (P.map M) m).toReal ∂(P.map M) =
      (P.map Y_rv).real {y} := by
  have hint := MeasureTheory.integral_rnDeriv_smul
    (restrict_map_le_map hM (Y_rv ⁻¹' {y})).absolutelyContinuous (f := fun _ : W_mem ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const] at hint; rw [hint, Measure.real, Measure.real]
  congr 1; rw [restrict_map_congr_ae hM hY y, Measure.map_apply hM.measurable_mk MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Measure.map_congr hY.ae_eq_mk, Measure.map_apply hY.measurable_mk (measurableSet_singleton y)]

/-- Fiber-sum decomposition of posterior Radon–Nikodym weights under `f : Y → B`. -/
theorem ae_rnDeriv_restrict_map_comp_eq_sum {Ω W_mem Y B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace W_mem] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Finite B] [DecidableEq B] {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → W_mem}
    {Y_rv : Ω → Y} (hM : AEMeasurable M P) (hY : AEMeasurable Y_rv P) (f : Y → B) :
    ∀ᵐ m ∂(P.map M), ∀ b : B,
      (((P.restrict ((f ∘ Y_rv) ⁻¹' {b})).map M).rnDeriv (P.map M) m).toReal =
      ∑ y ∈ Finset.univ.filter (fun y ↦ f y = b),
        (((P.restrict (Y_rv ⁻¹' {y})).map M).rnDeriv (P.map M) m).toReal := by
  let μ_M := P.map M; let ν : Y → Measure W_mem := fun y ↦ (P.restrict (Y_rv ⁻¹' {y})).map M
  refine ae_all_iff.2 fun b ↦ ?_
  filter_upwards [rnDeriv_finset_sum (Finset.univ.filter (fun y ↦ f y = b)) ν μ_M,
    ae_all_iff.2 fun y : Y ↦ Measure.rnDeriv_le_one_of_le (restrict_map_le_map hM _)]
    with m hm_sum hm_le
  rw [restrict_comp_map_eq_sum hM hY f b]
  have hm' : (∑ y ∈ Finset.univ.filter (fun y ↦ f y = b), ν y).rnDeriv μ_M m =
      ∑ y ∈ Finset.univ.filter (fun y ↦ f y = b), (ν y).rnDeriv μ_M m := by simpa using hm_sum
  rw [hm', ENNReal.toReal_sum fun y _ ↦ ((hm_le y).trans_lt (by simp)).ne]

private lemma integrable_negMulLog_of_ae_nonneg_le_one {W_mem : Type*} [MeasurableSpace W_mem]
    {μ : Measure W_mem} [IsProbabilityMeasure μ] {f : W_mem → ℝ}
    (hf_m : AEStronglyMeasurable f μ) (hf : ∀ᵐ m ∂μ, 0 ≤ f m ∧ f m ≤ 1) :
    Integrable (fun m ↦ Real.negMulLog (f m)) μ :=
  Integrable.mono' (integrable_const (1 : ℝ))
    (Real.continuous_negMulLog.aestronglyMeasurable.comp_aemeasurable hf_m.aemeasurable)
    (hf.mono fun _ h ↦ by rw [Real.norm_of_nonneg (Real.negMulLog_nonneg h.1 h.2)]
                          exact (Real.negMulLog_le_one_sub_self h.1).trans (sub_le_self 1 h.1))

private lemma integrable_rnDeriv_restrict_map {Ω W_mem Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace W_mem] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → W_mem} (Y_rv : Ω → Y) (hM : AEMeasurable M P) (y : Y) :
    Integrable (fun m ↦ (((P.restrict (Y_rv ⁻¹' {y})).map M).rnDeriv (P.map M) m).toReal)
      (P.map M) :=
  Integrable.mono' (integrable_const (1 : ℝ))
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal).aestronglyMeasurable
    ((Measure.rnDeriv_le_one_of_le (restrict_map_le_map hM _)).mono fun _ hm ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hm))

private lemma integrable_negMulLog_rnDeriv_restrict_map {Ω W_mem Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace W_mem] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → W_mem} (Y_rv : Ω → Y) (hM : AEMeasurable M P) (y : Y) :
    Integrable (fun m ↦ Real.negMulLog
      ((((P.restrict (Y_rv ⁻¹' {y})).map M).rnDeriv (P.map M) m).toReal)) (P.map M) :=
  integrable_negMulLog_of_ae_nonneg_le_one
    (integrable_rnDeriv_restrict_map Y_rv hM y).aestronglyMeasurable
    ((Measure.rnDeriv_le_one_of_le (restrict_map_le_map hM _)).mono fun _ hm ↦
      ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hm)⟩)

/-- Finiteness and posterior entropy identity for `(mutualInfoRV M Y_rv P).toReal`. -/
theorem toReal_mutualInfoRV_eq_shannonEntropy_sub_integral_and_ne_top {Ω W_mem Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace W_mem] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → W_mem}
    {Y_rv : Ω → Y} (hM : AEMeasurable M P) (hY : AEMeasurable Y_rv P) :
    mutualInfoRV M Y_rv P ≠ ⊤ ∧ (mutualInfoRV M Y_rv P).toReal = shannonEntropyReal (P.map Y_rv) -
      ∫ m, (∑ y : Y, Real.negMulLog
        ((((P.restrict (Y_rv ⁻¹' {y})).map M).rnDeriv (P.map M) m).toReal)) ∂(P.map M) := by
  classical
  let μ_M := P.map M; let μ_Y := P.map Y_rv
  have hμM_prob := isProbabilityMeasure_map hM; have hμY_prob := isProbabilityMeasure_map hY
  let ν : Y → Measure W_mem := fun y ↦ (P.restrict (Y_rv ⁻¹' {y})).map M
  let g : Y → W_mem → ℝ := fun y m ↦ ((ν y).rnDeriv μ_M m).toReal
  let κ : Kernel Y W_mem :=
    { toFun := fun y ↦ if μ_Y {y} = 0 then μ_M else (μ_Y {y})⁻¹ • ν y
      measurable' := Measure.measurable_of_measurable_coe _ fun _ _ ↦ Measurable.of_discrete }
  have hν_univ : ∀ y, ν y Set.univ = μ_Y {y} := fun y ↦ by
    dsimp [ν, μ_Y]; rw [restrict_map_congr_ae hM hY y, Measure.map_apply hM.measurable_mk
      MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Measure.map_congr hY.ae_eq_mk,
      Measure.map_apply hY.measurable_mk (measurableSet_singleton y)]
  have hκ_markov : IsMarkovKernel κ := ⟨fun y ↦ ⟨by
    dsimp [κ]; split_ifs with h0
    · exact measure_univ
    · rw [smul_apply, smul_eq_mul, hν_univ y, ENNReal.inv_mul_cancel h0 (measure_ne_top μ_Y {y})]⟩⟩
  have hjoint : P.map (fun ω ↦ (Y_rv ω, M ω)) = μ_Y ⊗ₘ κ := by
    rw [Measure.map_congr (hY.ae_eq_mk.prodMk hM.ae_eq_mk)]; ext E hE
    rw [Measure.map_apply (hY.measurable_mk.prodMk hM.measurable_mk) hE, Measure.compProd_apply hE,
      MeasureTheory.lintegral_fintype]
    have hpart := measure_biUnion_preimage_filter_eq (P := P) hY.measurable_mk Finset.univ
      (hE.preimage (hY.measurable_mk.prodMk hM.measurable_mk))
    rw [show (⋃ y ∈ (Finset.univ : Finset Y), hY.mk Y_rv ⁻¹' {y}) = Set.univ by ext ω; simp,
      Set.inter_univ] at hpart
    rw [← hpart]; refine Finset.sum_congr rfl fun y _ ↦ ?_; dsimp [κ]; split_ifs with h0
    · rw [h0, mul_zero]; exact le_antisymm ((measure_mono Set.inter_subset_right).trans_eq (by
        rw [show μ_Y = P.map (hY.mk Y_rv) from Measure.map_congr hY.ae_eq_mk,
          Measure.map_apply hY.measurable_mk (measurableSet_singleton y)]) |>.trans h0.le) zero_le
    · dsimp [ν]; rw [smul_apply, smul_eq_mul, mul_comm _ (μ_Y {y}), ← mul_assoc,
        ENNReal.mul_inv_cancel h0 (measure_ne_top μ_Y {y}), one_mul, restrict_map_congr_ae hM hY y,
        Measure.map_apply hM.measurable_mk (measurable_prodMk_left hE),
        Measure.restrict_apply ((measurable_prodMk_left hE).preimage hM.measurable_mk)]
      congr 1; ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by simpa [h2] using h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by simpa [h2] using h1,
        h2⟩⟩
  have hMI_eq : mutualInfoRV M Y_rv P = ∑ y : Y, μ_Y {y} * klDiv (κ y) μ_M := by
    rw [mutualInfoRV_comm hM hY, mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ hY hM,
      Measure.snd_map_prodMk₀ hY hM, hjoint, ← Measure.compProd_const (μ := μ_Y) (ν := μ_M),
      TauCeti.klDiv_compProd_eq_add_lintegral, klDiv_self, zero_add,
      MeasureTheory.lintegral_fintype]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [Kernel.const_apply, mul_comm]
  have hkl_y : ∀ y : Y, μ_Y {y} ≠ 0 → klDiv (κ y) μ_M ≠ ⊤ ∧ (μ_Y {y} * klDiv (κ y) μ_M).toReal =
      Real.negMulLog (μ_Y.real {y}) - ∫ m, Real.negMulLog (g y m) ∂μ_M := fun y hy0 ↦ by
    have hy_top : μ_Y {y} ≠ ⊤ := measure_ne_top μ_Y {y}
    let q : ℝ := μ_Y.real {y}; have hq_pos : 0 < q := ENNReal.toReal_pos hy0 hy_top
    have hκ_eq : κ y = ((μ_Y {y}).toNNReal⁻¹ : ℝ≥0) • ν y := by
      dsimp [κ]; rw [ite_eq_right hy0]; congr 1
      rw [ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.2 ⟨hy0, hy_top⟩), ENNReal.coe_toNNReal hy_top]
    have hkl_ae : (fun m ↦ klFun ((κ y).rnDeriv μ_M m).toReal) =ᵐ[μ_M]
        fun m ↦ klFun (g y m / q) :=
      (Measure.rnDeriv_smul_left (ν y) μ_M ((μ_Y {y}).toNNReal⁻¹)).mono fun m hm ↦ by
        have hhm : (κ y).rnDeriv μ_M m = ((μ_Y {y}).toNNReal⁻¹ : ℝ≥0) • (ν y).rnDeriv μ_M m := by
          simpa [hκ_eq] using hm
        dsimp only; rw [hhm, ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv]
        change klFun (q⁻¹ * g y m) = klFun (g y m / q); rw [inv_mul_eq_div]
    have hpoint : ∀ m, q * klFun (g y m / q) =
        -Real.negMulLog (g y m) - Real.log q * g y m + q - g y m := fun m ↦ by
      by_cases hg0 : g y m = 0
      · simp [hg0, klFun_zero]
      · rw [klFun_apply, Real.negMulLog_def, Real.log_div hg0 hq_pos.ne']; field_simp [hq_pos.ne']
    have hi1 : Integrable (fun m ↦ -Real.negMulLog (g y m)) μ_M :=
      (integrable_negMulLog_rnDeriv_restrict_map Y_rv hM y).neg
    have hi2 : Integrable (fun m ↦ Real.log q * g y m) μ_M :=
      (integrable_rnDeriv_restrict_map Y_rv hM y).const_mul (Real.log q)
    have hi3 : Integrable (fun m ↦ g y m) μ_M := integrable_rnDeriv_restrict_map Y_rv hM y
    have hkl_int : Integrable (fun m ↦ klFun (g y m / q)) μ_M := by
      rw [show (fun m ↦ klFun (g y m / q)) = fun m ↦
          (-Real.negMulLog (g y m) - Real.log q * g y m + q - g y m) / q from
        funext fun m ↦ by rw [← hpoint m, mul_div_cancel_left₀ _ hq_pos.ne']]
      exact (((hi1.sub hi2).add (integrable_const q)).sub hi3).div_const q
    have hlint_eq : klDiv (κ y) μ_M = ENNReal.ofReal (∫ m, klFun (g y m / q) ∂μ_M) := by
      rw [klDiv_eq_lintegral_klFun_of_ac (by rw [hκ_eq]; exact
          (restrict_map_le_map hM _).absolutelyContinuous.smul_left _),
        lintegral_congr_ae (hkl_ae.mono fun m hm ↦ congrArg ENNReal.ofReal hm),
        (ofReal_integral_eq_lintegral_ofReal hkl_int (Filter.Eventually.of_forall fun m ↦
          klFun_nonneg (div_nonneg ENNReal.toReal_nonneg hq_pos.le))).symm]
    refine ⟨by rw [hlint_eq]; exact ENNReal.ofReal_ne_top, ?_⟩
    rw [hlint_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (integral_nonneg fun m ↦ klFun_nonneg (div_nonneg ENNReal.toReal_nonneg hq_pos.le))]
    have hi12 : Integrable (fun m ↦ -Real.negMulLog (g y m) - Real.log q * g y m) μ_M := hi1.sub hi2
    have hi123 : Integrable (fun m ↦ -Real.negMulLog (g y m) - Real.log q * g y m + q) μ_M :=
      hi12.add (integrable_const q)
    have hint_eq : ∫ m, (-Real.negMulLog (g y m) - Real.log q * g y m + q - g y m) ∂μ_M =
        -∫ m, Real.negMulLog (g y m) ∂μ_M - Real.log q * q + q - q := by
      have h12 : ∫ m, (-Real.negMulLog (g y m) - Real.log q * g y m) ∂μ_M =
          -(∫ m, Real.negMulLog (g y m) ∂μ_M) - Real.log q * q := by
        rw [integral_sub hi1 hi2, integral_neg, integral_const_mul,
          integral_rnDeriv_restrict_map hM hY y]
      have h123 : ∫ m, (-Real.negMulLog (g y m) - Real.log q * g y m + q) ∂μ_M =
          (-(∫ m, Real.negMulLog (g y m) ∂μ_M) - Real.log q * q) + q := by
        rw [integral_add hi12 (integrable_const q), h12, integral_const, smul_eq_mul,
          probReal_univ, one_mul]
      rw [integral_sub hi123 hi3, h123, integral_rnDeriv_restrict_map hM hY y]
    change q * ∫ m, klFun (g y m / q) ∂μ_M = _
    rw [← integral_const_mul, show (fun m ↦ q * klFun (g y m / q)) =
        fun m ↦ -Real.negMulLog (g y m) - Real.log q * g y m + q - g y m from funext hpoint,
      hint_eq, Real.negMulLog_def]
    ring
  have hfin_sum : ∀ y ∈ (Finset.univ : Finset Y), μ_Y {y} * klDiv (κ y) μ_M ≠ ∞ := fun y _ ↦
    if hy0 : μ_Y {y} = 0 then by simp [hy0]
    else ENNReal.mul_ne_top (measure_ne_top μ_Y {y}) (hkl_y y hy0).1
  refine ⟨by rw [hMI_eq, ENNReal.sum_ne_top]; exact hfin_sum, ?_⟩
  rw [hMI_eq, ENNReal.toReal_sum hfin_sum]
  have hterm_all : ∀ y : Y, (μ_Y {y} * klDiv (κ y) μ_M).toReal =
      Real.negMulLog (μ_Y.real {y}) - ∫ m, Real.negMulLog (g y m) ∂μ_M := fun y ↦ by
    by_cases hy0 : μ_Y {y} = 0
    · have hq0 : μ_Y.real {y} = 0 := by simp [Measure.real, hy0]
      have hg_ae0 : g y =ᵐ[μ_M] 0 := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        (integrable_rnDeriv_restrict_map Y_rv hM y)).1
        ((integral_rnDeriv_restrict_map hM hY y).trans hq0)
      rw [hy0, zero_mul, ENNReal.toReal_zero, hq0, Real.negMulLog_zero, integral_congr_ae
        (hg_ae0.mono fun m hm ↦ by rw [show g y m = 0 from hm, Real.negMulLog_zero]),
        integral_zero, sub_zero]
    · exact (hkl_y y hy0).2
  simp_rw [hterm_all, Finset.sum_sub_distrib, ← shannonEntropyReal_def]
  exact congrArg (_ - ·) (MeasureTheory.integral_finsetSum Finset.univ
    fun y _ ↦ integrable_negMulLog_rnDeriv_restrict_map Y_rv hM y).symm

/-- For `[Fintype Y]`, `(mutualInfoRV M Y_rv P).toReal` equals `shannonEntropyReal (P.map Y_rv)`
minus the expected posterior entropy `∫ m, ∑ y, Real.negMulLog (g y m) ∂(P.map M)`. -/
theorem toReal_mutualInfoRV_eq_shannonEntropy_sub_integral {Ω W_mem Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace W_mem] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → W_mem}
    {Y_rv : Ω → Y} (hM : AEMeasurable M P) (hY : AEMeasurable Y_rv P) :
    (mutualInfoRV M Y_rv P).toReal = shannonEntropyReal (P.map Y_rv) -
      ∫ m, (∑ y : Y, Real.negMulLog
        ((((P.restrict (Y_rv ⁻¹' {y})).map M).rnDeriv (P.map M) m).toReal)) ∂(P.map M) :=
  (toReal_mutualInfoRV_eq_shannonEntropy_sub_integral_and_ne_top hM hY).2

end MeasurablePosterior

section VectorEntropy

/-- Finite-vector Shannon entropy `∑ z, Real.negMulLog (p z)`. -/
@[expose] noncomputable def vecEntropy {Z : Type*} [Fintype Z] (p : Z → ℝ) : ℝ :=
  ∑ z : Z, Real.negMulLog (p z)

theorem vecEntropy_def {Z : Type*} [Fintype Z] (p : Z → ℝ) :
    vecEntropy p = ∑ z : Z, Real.negMulLog (p z) := rfl

/-- Finite-vector conditional entropy `vecEntropy p - vecEntropy (fun b ↦ ∑ a, p (a, b))`. -/
@[expose] noncomputable def vecCondEntropy {A B : Type*} [Fintype A] [Fintype B] (p : A × B → ℝ) :
    ℝ := vecEntropy p - vecEntropy (fun b ↦ ∑ a : A, p (a, b))

theorem vecCondEntropy_def {A B : Type*} [Fintype A] [Fintype B] (p : A × B → ℝ) :
    vecCondEntropy p = vecEntropy p - vecEntropy (fun b ↦ ∑ a : A, p (a, b)) := rfl

theorem vecEntropy_comp_equiv {Z Z' : Type*} [Fintype Z] [Fintype Z'] (e : Z ≃ Z') (p : Z' → ℝ) :
    vecEntropy (p ∘ e) = vecEntropy p := Fintype.sum_equiv e _ _ fun _ ↦ rfl

theorem vecCondEntropy_comp_equiv {A A' B B' : Type*} [Fintype A] [Fintype A'] [Fintype B]
    [Fintype B'] (eA : A ≃ A') (eB : B ≃ B') (p : A' × B' → ℝ) :
    vecCondEntropy (fun ab : A × B ↦ p (eA ab.1, eB ab.2)) = vecCondEntropy p := by
  rw [vecCondEntropy_def, vecCondEntropy_def, ← vecEntropy_comp_equiv (Equiv.prodCongr eA eB) p]
  congr 1; rw [← vecEntropy_comp_equiv eB (fun b' ↦ ∑ a' : A', p (a', b'))]
  exact congrArg vecEntropy (funext fun b ↦ Fintype.sum_equiv eA _ _ fun _ ↦ rfl)

theorem vecCondEntropy_prod_left {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : (A × B) × C → ℝ) :
    vecCondEntropy p = vecCondEntropy (fun bc : B × C ↦ ∑ a : A, p ((a, bc.1), bc.2)) +
      vecCondEntropy (fun a_bc : A × (B × C) ↦ p ((a_bc.1, a_bc.2.1), a_bc.2.2)) := by
  rw [vecCondEntropy_def, vecCondEntropy_def, vecCondEntropy_def,
    show (fun a_bc : A × (B × C) ↦ p ((a_bc.1, a_bc.2.1), a_bc.2.2)) =
      p ∘ (Equiv.prodAssoc A B C).symm from rfl,
    vecEntropy_comp_equiv (Equiv.prodAssoc A B C).symm p,
    show (fun c : C ↦ ∑ ab : A × B, p (ab, c)) = fun c ↦ ∑ b : B, ∑ a : A, p ((a, b), c) from
      funext fun c ↦ Fintype.sum_prod_type_right _]; ring

theorem vecCondEntropy_mul_cond {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (p : A × B → ℝ)
    (q : C → B → ℝ) (hq : ∀ b : B, ∑ c : C, q c b = 1) :
    vecCondEntropy (fun a_cb : A × (C × B) ↦ p (a_cb.1, a_cb.2.2) * q a_cb.2.1 a_cb.2.2) =
      vecCondEntropy p := by
  let s : B → ℝ := fun b ↦ ∑ a : A, p (a, b)
  rw [vecCondEntropy_def, vecCondEntropy_def, vecEntropy_def, vecEntropy_def, vecEntropy_def,
    vecEntropy_def]
  have hneg : ∀ x y : ℝ, Real.negMulLog (x * y) = y * Real.negMulLog x + x * Real.negMulLog y :=
    fun x y ↦ by rw [Real.negMulLog_mul, add_comm]
  have hnum : (∑ x : A × (C × B), Real.negMulLog (p (x.1, x.2.2) * q x.2.1 x.2.2)) =
      (∑ x : A × B, Real.negMulLog (p x)) + ∑ c : C, ∑ b : B, s b * Real.negMulLog (q c b) := by
    simp_rw [Fintype.sum_prod_type, hneg, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ by
        rw [← Finset.sum_mul, hq b, one_mul]) ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ by dsimp only [s]; rw [← Finset.sum_mul]
  have hden : (∑ cb : C × B, Real.negMulLog (∑ a : A, p (a, cb.2) * q cb.1 cb.2)) =
      (∑ b : B, Real.negMulLog (s b)) + ∑ c : C, ∑ b : B, s b * Real.negMulLog (q c b) := by
    simp_rw [Fintype.sum_prod_type, ← Finset.sum_mul]
    simp_rw [show ∀ c b, (∑ a : A, p (a, b)) * q c b = s b * q c b from fun _ _ ↦ rfl,
      hneg, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.sum_mul, hq b, one_mul]
  rw [hnum, hden]; change _ - (_ + _) = _ - ∑ b : B, Real.negMulLog (s b); ring

/-- Step joint vector for `vecEntropy` chain rule at index `i : Fin K`. -/
@[expose] noncomputable def vecStepJoint {K : ℕ} {α : Type*} [Fintype α] (q : (Fin K → α) → ℝ)
    (i : Fin K) : α × (Fin i.val → α) → ℝ := by
  classical
  exact fun au ↦ ∑ x : (Fin K → α),
    if x i = au.1 ∧ (fun j : Fin i.val ↦ x ⟨j.val, j.isLt.trans i.isLt⟩) = au.2 then q x else 0

/-- Chain rule for `vecEntropy` over `Fin K`. -/
theorem vecEntropy_chain_fin {K : ℕ} {α : Type*} [Fintype α] (q : (Fin K → α) → ℝ) :
    vecEntropy q = Real.negMulLog (∑ x, q x) + ∑ i : Fin K, vecCondEntropy (vecStepJoint q i) := by
  classical
  induction K with
  | zero => rw [vecEntropy_def]; simp
  | succ m ih =>
    let e : (Fin (m + 1) → α) ≃ α × (Fin m → α) :=
      { toFun := fun x ↦ (x (Fin.last m), Fin.init x), invFun := fun au ↦ Fin.snoc au.2 au.1
        left_inv := fun x ↦ Fin.snoc_init_self x
        right_inv := fun ⟨a, u⟩ ↦ Prod.ext (Fin.snoc_last (α := fun _ ↦ α) a u)
          (funext fun j ↦ congrFun (Fin.init_snoc (α := fun _ ↦ α) a u) j) }
    let q' : (Fin m → α) → ℝ := fun u ↦ ∑ a : α, q (Fin.snoc u a)
    have hsplit : vecEntropy q = vecEntropy q' +
        vecCondEntropy (fun au : α × (Fin m → α) ↦ q (Fin.snoc au.2 au.1)) := by
      rw [vecCondEntropy_def, ← vecEntropy_comp_equiv e.symm q,
        show (q ∘ ⇑e.symm) = fun au : α × (Fin m → α) ↦ q (Fin.snoc au.2 au.1) from rfl,
        show (fun b : Fin m → α ↦ ∑ a : α, q (Fin.snoc b a)) = q' from rfl]
      ring
    have hsum_q' : ∑ u : Fin m → α, q' u = ∑ x : Fin (m + 1) → α, q x := by
      rw [← Fintype.sum_equiv e.symm _ q (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]; rfl
    have hstep_cast : ∀ i : Fin m, vecStepJoint q' i = vecStepJoint q i.castSucc := fun i ↦ by
      ext ⟨a, u⟩; dsimp [vecStepJoint, q']
      rw [← Fintype.sum_equiv e.symm _ (fun x : Fin (m + 1) → α ↦ if x i.castSucc = a ∧
          (fun j : Fin i.val ↦ x ⟨j.val, j.isLt.trans i.castSucc.isLt⟩) = u then q x else 0)
        (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp_rw [show ∀ a', e.symm (a', v) = Fin.snoc v a' from fun _ ↦ rfl,
        Fin.snoc_castSucc (α := fun _ ↦ α) _ v i,
        show ∀ a', (fun j : Fin i.val ↦ Fin.snoc (α := fun _ ↦ α) v a'
          ⟨j.val, j.isLt.trans i.castSucc.isLt⟩) =
          fun j : Fin i.val ↦ v ⟨j.val, j.isLt.trans i.isLt⟩ from fun a' ↦
          funext fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ α) a' v ⟨j.val, j.isLt.trans i.isLt⟩]
      split_ifs <;> simp
    have hstep_last : (fun au : α × (Fin m → α) ↦ q (Fin.snoc au.2 au.1)) =
        vecStepJoint q (Fin.last m) := by
      ext ⟨a, u⟩; dsimp [vecStepJoint]
      rw [← Fintype.sum_equiv e.symm _ (fun x : Fin (m + 1) → α ↦ if x (Fin.last m) = a ∧
          (fun j : Fin m ↦ x ⟨j.val, j.isLt.trans (Fin.last m).isLt⟩) = u then q x else 0)
        (fun _ ↦ rfl)]
      have hcond : ∀ bv : α × (Fin m → α), (Fin.snoc (α := fun _ ↦ α) bv.2 bv.1 (Fin.last m) = a ∧
          (fun j : Fin m ↦ Fin.snoc (α := fun _ ↦ α) bv.2 bv.1
            ⟨j.val, j.isLt.trans (Fin.last m).isLt⟩) = u) ↔ bv = (a, u) := fun ⟨b, v⟩ ↦ by
        rw [Fin.snoc_last (α := fun _ ↦ α)]; simp only [Prod.mk.injEq]
        exact and_congr_right fun _ ↦ ⟨fun h ↦ funext fun j ↦
          (Fin.snoc_castSucc (α := fun _ ↦ α) b v j).symm.trans (congrFun h j),
          fun h ↦ by subst h; exact funext fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ α) b v j⟩
      simp_rw [show ∀ bv : α × (Fin m → α), e.symm bv = Fin.snoc bv.2 bv.1 from fun _ ↦ rfl,
        hcond, Finset.sum_ite_eq']; simp
    rw [hsplit, ih q', hsum_q', Fin.sum_univ_castSucc, hstep_last]; simp_rw [hstep_cast]; ring

/-- Jensen's inequality for `vecEntropy` using `ConcaveOn.le_map_integral`. -/
theorem integral_vecEntropy_le {W_mem Z : Type*} [MeasurableSpace W_mem] [Fintype Z]
    {μ : Measure W_mem} [IsProbabilityMeasure μ] {p : W_mem → Z → ℝ}
    (hp_nn : ∀ᵐ m ∂μ, ∀ z : Z, 0 ≤ p m z) (hp_int : ∀ z : Z, Integrable (fun m ↦ p m z) μ)
    (hneg_int : ∀ z : Z, Integrable (fun m ↦ Real.negMulLog (p m z)) μ) :
    ∫ m, vecEntropy (p m) ∂μ ≤ vecEntropy (fun z ↦ ∫ m, p m z ∂μ) := by
  simp only [vecEntropy_def]; rw [MeasureTheory.integral_finsetSum Finset.univ fun z _ ↦ hneg_int z]
  exact Finset.sum_le_sum fun z _ ↦ ConcaveOn.le_map_integral Real.concaveOn_negMulLog
    Real.continuous_negMulLog.continuousOn isClosed_Ici
    (hp_nn.mono fun m hm ↦ hm z) (hp_int z) (hneg_int z)

private lemma integrable_finset_sum_fn {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [show (fun x ↦ ∑ j ∈ insert i s, f j x) = f i + fun x ↦ ∑ j ∈ s, f j x from
      funext fun x ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma vecCondEntropy_eq_sum_div {A B : Type*} [Fintype A] [Fintype B] {p : A × B → ℝ}
    (hp : ∀ a b, 0 ≤ p (a, b)) : vecCondEntropy p = ∑ b : B, (∑ a' : A, p (a', b)) *
    ∑ a : A, Real.negMulLog (p (a, b) / ∑ a' : A, p (a', b)) := by
  rw [vecCondEntropy_def, vecEntropy_def, vecEntropy_def, Fintype.sum_prod_type_right,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; set s : ℝ := ∑ a' : A, p (a', b)
  by_cases hs0 : s = 0
  · simp [hs0, fun a ↦ le_antisymm ((Finset.single_le_sum (fun a' _ ↦ hp a' b)
      (Finset.mem_univ a)).trans hs0.le) (hp a b)]
  · have hterm : ∀ a : A, Real.negMulLog (p (a, b)) =
        (p (a, b) / s) * Real.negMulLog s + s * Real.negMulLog (p (a, b) / s) := fun a ↦ by
      conv_lhs => rw [show p (a, b) = s * (p (a, b) / s) by field_simp [hs0], Real.negMulLog_mul]
    have hsum1 : ∑ a : A, p (a, b) / s = 1 := by
      rw [← Finset.sum_div]; exact div_self hs0
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul, ← Finset.mul_sum]
    ring

/-- Jensen's inequality for `vecCondEntropy` using
`Real.concaveOn_negMulLog.le_map_integral_real`. -/
theorem integral_vecCondEntropy_le {W_mem A B : Type*} [MeasurableSpace W_mem] [Fintype A]
    [Fintype B] {μ : Measure W_mem} {p : W_mem → A × B → ℝ}
    (hp_nn : ∀ᵐ m ∂μ, ∀ a b, 0 ≤ p m (a, b)) (hp_int : ∀ a b, Integrable (fun m ↦ p m (a, b)) μ) :
    ∫ m, vecCondEntropy (p m) ∂μ ≤ vecCondEntropy (fun ab ↦ ∫ m, p m ab ∂μ) := by
  let r : B → W_mem → ℝ := fun b m ↦ ∑ a : A, p m (a, b)
  have hr_int : ∀ b : B, Integrable (r b) μ := fun b ↦
    integrable_finset_sum_fn Finset.univ fun a _ ↦ hp_int a b
  let term : B → A → W_mem → ℝ := fun b a m ↦ r b m * Real.negMulLog (p m (a, b) / r b m)
  have hterm_int : ∀ b : B, ∀ a : A, Integrable (term b a) μ := fun b a ↦ by
    refine Integrable.mono' (hr_int b) ((hr_int b).aestronglyMeasurable.mul
      (Real.continuous_negMulLog.aestronglyMeasurable.comp_aemeasurable
        ((hp_int a b).aemeasurable.div (hr_int b).aemeasurable))) ?_
    filter_upwards [hp_nn] with m hm
    have hra : 0 ≤ r b m := Finset.sum_nonneg fun a' _ ↦ hm a' b
    have hdiv_nn : 0 ≤ p m (a, b) / r b m := div_nonneg (hm a b) hra
    have hdiv_le : p m (a, b) / r b m ≤ 1 := if hr0 : r b m = 0 then by simp [hr0]
      else (div_le_one (lt_of_le_of_ne hra (Ne.symm hr0))).2
        (Finset.single_le_sum (fun a' _ ↦ hm a' b) (Finset.mem_univ a))
    rw [Real.norm_of_nonneg (mul_nonneg hra (Real.negMulLog_nonneg hdiv_nn hdiv_le))]
    exact mul_le_of_le_one_right hra
      ((Real.negMulLog_le_one_sub_self hdiv_nn).trans (sub_le_self 1 hdiv_nn))
  have hLHS_eq : ∫ m, vecCondEntropy (p m) ∂μ = ∑ b : B, ∑ a : A, ∫ m, term b a m ∂μ := by
    rw [integral_congr_ae (hp_nn.mono fun m hm ↦ show vecCondEntropy (p m) =
        ∑ b : B, ∑ a : A, term b a m by
        rw [vecCondEntropy_eq_sum_div hm]; simp_rw [term, Finset.mul_sum]; rfl),
      MeasureTheory.integral_finsetSum Finset.univ fun b _ ↦
        integrable_finset_sum_fn Finset.univ fun a _ ↦ hterm_int b a]
    exact Finset.sum_congr rfl fun b _ ↦
      MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦ hterm_int b a
  have hpbar_nn : ∀ a b, 0 ≤ ∫ m, p m (a, b) ∂μ := fun a b ↦
    integral_nonneg_of_ae (hp_nn.mono fun m hm ↦ hm a b)
  rw [hLHS_eq, vecCondEntropy_eq_sum_div hpbar_nn]; simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
  let rbar : ℝ := ∑ a' : A, ∫ m, p m (a', b) ∂μ
  have hrbar_eq : rbar = ∫ m, r b m ∂μ :=
    (MeasureTheory.integral_finsetSum Finset.univ fun a' _ ↦ hp_int a' b).symm
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun a' _ ↦ hpbar_nn a' b) with hr0 | hr_pos
  · have hr_ae0 : ∀ᵐ m ∂μ, r b m = 0 := (integral_eq_zero_iff_of_nonneg_ae
      (hp_nn.mono fun m hm ↦ Finset.sum_nonneg fun a' _ ↦ hm a' b) (hr_int b)).1
      (hrbar_eq.symm.trans hr0.symm)
    change ∫ m, term b a m ∂μ ≤ rbar * _; rw [show rbar = 0 from hr0.symm, zero_mul,
      integral_congr_ae (hr_ae0.mono fun m hm ↦ show term b a m = 0 by simp [term, hm]),
      integral_zero]
  · let w : W_mem → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (r b m / rbar); let ρb := μ.withDensity w
    have hw_int : Integrable (fun m ↦ r b m / rbar) μ := (hr_int b).div_const rbar
    have hρb_prob : IsProbabilityMeasure ρb := ⟨by
      dsimp [ρb, w]; rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hw_int
          (hp_nn.mono fun m hm ↦ div_nonneg (Finset.sum_nonneg fun a' _ ↦ hm a' b) hr_pos.le),
        integral_div, ← hrbar_eq, div_self hr_pos.ne', ENNReal.ofReal_one]⟩
    have h_ac : ρb ≪ μ := withDensity_absolutelyContinuous μ w
    let δ : W_mem → ℝ := fun m ↦ p m (a, b) / r b m
    have hδ_le1 : ∀ᵐ m ∂ρb, 0 ≤ δ m ∧ δ m ≤ 1 := h_ac.ae_le (hp_nn.mono fun m hm ↦ by
      have hra : 0 ≤ r b m := Finset.sum_nonneg fun a' _ ↦ hm a' b
      refine ⟨div_nonneg (hm a b) hra, if h0 : r b m = 0 then by simp [δ, h0]
        else (div_le_one (lt_of_le_of_ne hra (Ne.symm h0))).2
          (Finset.single_le_sum (fun a' _ ↦ hm a' b) (Finset.mem_univ a))⟩)
    have hδ_aesm : AEStronglyMeasurable δ ρb :=
      ((hp_int a b).aemeasurable.div (hr_int b).aemeasurable).aestronglyMeasurable.mono_ac h_ac
    have hjensen := ConcaveOn.le_map_integral Real.concaveOn_negMulLog
      Real.continuous_negMulLog.continuousOn isClosed_Ici
      (hδ_le1.mono fun _ ⟨h0, _⟩ ↦ h0)
      (Integrable.mono' (integrable_const (1 : ℝ)) hδ_aesm
        (hδ_le1.mono fun m ⟨h0, h1⟩ ↦ by rw [Real.norm_of_nonneg h0]; exact h1))
      (integrable_negMulLog_of_ae_nonneg_le_one hδ_aesm hδ_le1)
    have hw_lt : ∀ᵐ m ∂μ, w m < ∞ := Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    have hint_δ : ∫ m, δ m ∂ρb = (∫ m, p m (a, b) ∂μ) / rbar := by
      dsimp [ρb]; rw [integral_withDensity_eq_integral_toReal_smul₀
        hw_int.aemeasurable.ennreal_ofReal hw_lt, ← integral_div]
      refine integral_congr_ae (hp_nn.mono fun m hm ↦ ?_)
      have hra : 0 ≤ r b m := Finset.sum_nonneg fun a' _ ↦ hm a' b
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg hra hr_pos.le)]
      rcases eq_or_lt_of_le hra with hr0 | hrp
      · have hp0 : p m (a, b) = 0 := le_antisymm ((Finset.single_le_sum (fun a' _ ↦ hm a' b)
          (Finset.mem_univ a)).trans hr0.symm.le) (hm a b)
        simp [← hr0, hp0]
      · dsimp [δ, rbar]; field_simp [hrp.ne', hr_pos.ne']
    have hint_neg : ∫ m, Real.negMulLog (δ m) ∂ρb = (∫ m, term b a m ∂μ) / rbar := by
      dsimp [ρb]; rw [integral_withDensity_eq_integral_toReal_smul₀
        hw_int.aemeasurable.ennreal_ofReal hw_lt, ← integral_div]
      refine integral_congr_ae (hp_nn.mono fun m hm ↦ ?_)
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal
        (div_nonneg (Finset.sum_nonneg fun a' _ ↦ hm a' b) hr_pos.le)]; dsimp [term, δ]; ring
    rw [hint_δ, hint_neg, div_le_iff₀ hr_pos, mul_comm] at hjensen; exact hjensen

private lemma condEntropyRVReal_eq_vecCondEntropy {Ω A B : Type*} [MeasurableSpace Ω] [Fintype A]
    [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
    [MeasurableSingletonClass B] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → A} {V : Ω → B}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) : condEntropyRVReal U V P =
    vecCondEntropy (fun ab : A × B ↦ P.real {ω | U ω = ab.1 ∧ V ω = ab.2}) := by
  let ρ := P.map fun ω ↦ (U ω, V ω); have hρ_prob := isProbabilityMeasure_map (hU.prodMk hV)
  have htab : ∀ a b, ρ.real {(a, b)} = P.real {ω | U ω = a ∧ V ω = b} := fun a b ↦ by
    rw [Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable (hU.prodMk hV) (measurableSet_singleton (a, b))]
    congr 2; ext ω; simp [Prod.ext_iff]
  have h1 : shannonEntropyReal ρ =
      vecEntropy (fun ab : A × B ↦ P.real {ω | U ω = ab.1 ∧ V ω = ab.2}) := by
    rw [shannonEntropyReal_def, vecEntropy_def]
    exact Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ by rw [htab]
  have h2 : shannonEntropyReal ρ.snd =
      vecEntropy (fun b : B ↦ ∑ a : A, P.real {ω | U ω = a ∧ V ω = b}) := by
    rw [shannonEntropyReal_def, vecEntropy_def]
    refine Finset.sum_congr rfl fun b _ ↦ congrArg Real.negMulLog ?_
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton b),
      show Prod.snd ⁻¹' {b} =
        ⋃ a ∈ (Finset.univ : Finset A), {(a, b)} by ext ⟨a, b'⟩; simp [eq_comm],
      measure_biUnion_finset (fun a _ a' _ ha ↦ by simp [ha]) fun a _ ↦ measurableSet_singleton (a,
        b),
      ENNReal.toReal_sum fun a _ ↦ measure_ne_top ρ _]; simp only [← htab]; rfl
  rw [condEntropyRVReal_def, vecCondEntropy_def, ← h1, ← h2,
    shannonEntropyReal_eq_snd_add_condEntropyReal ρ]; ring

end VectorEntropy

section GeneralMeasurableProposition41

private lemma measureReal_map_comp_singleton {Ω Y B : Type*} [MeasurableSpace Ω] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [DecidableEq B] [MeasurableSpace B]
    [MeasurableSingletonClass B] {P : Measure Ω} [IsProbabilityMeasure P] {Y_rv : Ω → Y}
    (hY : AEMeasurable Y_rv P) (f : Y → B) (b : B) : (P.map (f ∘ Y_rv)).real {b} =
    ∑ y ∈ Finset.univ.filter (fun y ↦ f y = b), (P.map Y_rv).real {y} := by
  rw [Measure.real, Measure.map_congr (hY.ae_eq_mk.fun_comp f),
    Measure.map_apply (Measurable.of_discrete.comp hY.measurable_mk) (measurableSet_singleton b),
    show (f ∘ hY.mk Y_rv) ⁻¹' {b} =
      ⋃ y ∈ Finset.univ.filter (fun y ↦ f y = b), hY.mk Y_rv ⁻¹' {y} by ext ω; simp,
    measure_biUnion_finset (fun y _ z _ hyz ↦ Set.disjoint_left.2 fun ω h1 h2 ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2; exact hyz (h1.symm.trans h2))
      (fun y _ ↦ (measurableSet_singleton y).preimage hY.measurable_mk),
    ENNReal.toReal_sum fun y _ ↦ measure_ne_top P _]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Measure.real, Measure.map_congr hY.ae_eq_mk,
    Measure.map_apply hY.measurable_mk (measurableSet_singleton y)]

private lemma integrable_vecCondEntropy_of_ae_nonneg_le_one {W_mem A B : Type*}
    [MeasurableSpace W_mem] [Fintype A] [Fintype B] {μ : Measure W_mem} [IsProbabilityMeasure μ]
    {p : W_mem → A × B → ℝ} (hp_int : ∀ a b, Integrable (fun m ↦ p m (a, b)) μ)
    (hp_bound : ∀ᵐ m ∂μ, ∀ a b, 0 ≤ p m (a, b) ∧ p m (a, b) ≤ 1)
    (hmarg_le : ∀ᵐ m ∂μ, ∀ b, ∑ a : A, p m (a, b) ≤ 1) :
    Integrable (fun m ↦ vecCondEntropy (p m)) μ := by
  simp_rw [vecCondEntropy_def, vecEntropy_def]
  exact (integrable_finset_sum_fn Finset.univ fun ab _ ↦ integrable_negMulLog_of_ae_nonneg_le_one
    (hp_int ab.1 ab.2).aestronglyMeasurable (hp_bound.mono fun _ h ↦ h ab.1 ab.2)).sub
    (integrable_finset_sum_fn Finset.univ fun b _ ↦ integrable_negMulLog_of_ae_nonneg_le_one
      (integrable_finset_sum_fn Finset.univ fun a _ ↦ hp_int a b).aestronglyMeasurable
      ((hp_bound.and hmarg_le).mono fun m ⟨h1, h2⟩ ↦
        ⟨Finset.sum_nonneg fun a _ ↦ (h1 a b).1, h2 b⟩))

/-- **Proposition 4.1 on general measurable spaces (`\label{pp:information-lb}`)**:
the model space `W_mem` is an arbitrary `[MeasurableSpace W_mem]` without finiteness or discrete
singletons. -/
theorem mutualInfoRV_le_sum_condMutualInfoRVReal_of_measurable {Ω D W W_mem U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace D] [Fintype W] [MeasurableSpace W]
    [MeasurableSingletonClass W] [MeasurableSpace W_mem] [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} {S : Ω → D}
    {M : Ω → W_mem} {W_tgt : Fin K → Ω → W} {U_req : Fin K → Ω → U} {W_bar : Fin K → Ω → W}
    (hS : AEMeasurable S P) (hM : AEMeasurable M P) (hW : ∀ k, AEMeasurable (W_tgt k) P)
    (hU : ∀ k, AEMeasurable (U_req k) P) (hWbar : ∀ k, AEMeasurable (W_bar k) P)
    (κ_WU : Kernel D ((Fin K → W) × (Fin K → U))) [IsMarkovKernel κ_WU]
    (hjoint_MS : P.map (fun ω ↦ (M ω, (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω))) =
      (Kernel.parallelComp Kernel.id κ_WU) ∘ₘ (P.map (fun ω ↦ (M ω, S ω))))
    (hmarg_WU : P.map (fun ω ↦ (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω)) = κ_WU ∘ₘ (P.map S))
    (π : Equiv.Perm (Fin K))
    (hindep_step : ∀ i : Fin K, ∃ q_bar :
        W → ((Fin i.val → W) × (Fin (i.val + 1) → U)) → W_mem → ℝ,
      (∀ w h m, 0 ≤ q_bar w h m) ∧ (∀ h m, ∑ w : W, q_bar w h m = 1) ∧
      (∀ w h, Measurable (q_bar w h)) ∧
      (∀ wt wb h, P.real {ω | W_tgt (π i) ω = wt ∧ W_bar (π i) ω = wb ∧
        (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple π (fun k ↦ U_req k ω) i) = h} =
        ∫ m, (((P.restrict {ω | W_tgt (π i) ω = wt ∧
          (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
            inclusivePrefixTuple π (fun k ↦ U_req k ω) i) = h}).map M).rnDeriv
          (P.map M) m).toReal * q_bar wb h m ∂(P.map M))) :
    ENNReal.ofReal (∑ i : Fin K, condMutualInfoRVReal (W_tgt (π i)) (W_bar (π i))
      (fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
        inclusivePrefixTuple π (fun k ↦ U_req k ω) i)) P) ≤ mutualInfoRV M S P := by
  classical
  let Y : Ω → (Fin K → W) × (Fin K → U) := fun ω ↦ (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω)
  have hY : AEMeasurable Y P := (AEMeasurable.of_eval hW).prodMk (AEMeasurable.of_eval hU)
  let μ_M := P.map M; have hμM_prob := isProbabilityMeasure_map hM
  obtain ⟨hMI_ne_top, hMI_eq⟩ := toReal_mutualInfoRV_eq_shannonEntropy_sub_integral_and_ne_top hM hY
  have hstep_a : ENNReal.ofReal (mutualInfoRV M Y P).toReal ≤ mutualInfoRV M S P :=
    (ENNReal.ofReal_toReal hMI_ne_top).le.trans
      (mutualInfoRV_le_of_condIndepKernel hM hS hY κ_WU hjoint_MS hmarg_WU)
  let Y_π : Fin K → Ω → W × U := fun i ω ↦ (W_tgt (π i) ω, U_req (π i) ω)
  have hY_π : ∀ i, AEMeasurable (Y_π i) P := fun i ↦ (hW (π i)).prodMk (hU (π i))
  have hH_perm : shannonEntropyRVReal Y P = ∑ i : Fin K, condEntropyRVReal (Y_π i)
      (fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
        strictPrefixTuple π (fun k ↦ U_req k ω) i)) P := by
    rw [← shannonEntropyRVReal_comp_equiv (permPairEquiv W U π) hY]
    change shannonEntropyRVReal (fun ω k ↦ Y_π k ω) P = _; rw [shannonEntropyRVReal_pi_fin hY_π]
    exact Finset.sum_congr rfl fun i _ ↦ (condEntropyRVReal_comp_equiv_right
      (prefixProdEquiv W U i.val) (hY_π i) (AEMeasurable.of_eval fun j : Fin i.val ↦ hY_π _)).symm
  let g : W_mem → ((Fin K → W) × (Fin K → U)) → ℝ :=
    fun m y ↦ (((P.restrict (Y ⁻¹' {y})).map M).rnDeriv μ_M m).toReal
  have hg_prob := ae_nonneg_and_sum_eq_one_rnDeriv_restrict_map hM hY
  let f_step : ∀ i : Fin K, ((Fin K → W) × (Fin K → U)) →
      (W × U) × ((Fin i.val → W) × (Fin i.val → U)) := fun i y ↦
    ((y.1 (π i), y.2 (π i)), (strictPrefixTuple π y.1 i, strictPrefixTuple π y.2 i))
  let r_step : ∀ i : Fin K, W_mem → ((W × U) × ((Fin i.val → W) × (Fin i.val → U))) → ℝ :=
    fun i m z ↦ ∑ y ∈ Finset.univ.filter (fun y ↦ f_step i y = z), g m y
  have hr_int : ∀ i z, Integrable (fun m ↦ r_step i m z) μ_M := fun i z ↦
    integrable_finset_sum_fn _ fun y _ ↦ integrable_rnDeriv_restrict_map Y hM y
  have hr_bound : ∀ i, ∀ᵐ m ∂μ_M, (∀ wu h, 0 ≤ r_step i m (wu, h) ∧ r_step i m (wu, h) ≤ 1) ∧
      (∀ h, ∑ wu : W × U, r_step i m (wu, h) ≤ 1) := fun i ↦ hg_prob.mono fun m ⟨hnn, hsum1⟩ ↦ by
    have hsub : ∀ S : Finset _, ∑ y ∈ S, g m y ≤ 1 := fun S ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun y _ _ ↦ hnn y).trans
        hsum1.le
    refine ⟨fun _ _ ↦ ⟨Finset.sum_nonneg fun y _ ↦ hnn y, hsub _⟩, fun h ↦ ?_⟩
    rw [← Finset.sum_biUnion fun u _ v _ huv ↦ Finset.disjoint_filter.2 fun y _ h1 h2 ↦
      huv (congrArg Prod.fst (h1.symm.trans h2))]; exact hsub _
  have hint_chain : ∫ m, vecEntropy (g m) ∂μ_M =
      ∑ i : Fin K, ∫ m, vecCondEntropy (r_step i m) ∂μ_M := by
    have hvec : ∀ᵐ m ∂μ_M, vecEntropy (g m) = ∑ i : Fin K, vecCondEntropy (r_step i m) :=
      hg_prob.mono fun m ⟨_, hsum1⟩ ↦ by
        let qm : (Fin K → W × U) → ℝ := fun x ↦ g m ((permPairEquiv W U π).symm x)
        have hq_sum : ∑ x, qm x = 1 :=
          (Fintype.sum_equiv (permPairEquiv W U π).toEquiv.symm qm (g m) fun _ ↦ rfl).trans hsum1
        rw [← vecEntropy_comp_equiv (permPairEquiv W U π).toEquiv.symm (g m)]
        change vecEntropy qm = _; rw [vecEntropy_chain_fin qm, hq_sum, Real.negMulLog_one, zero_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← vecCondEntropy_comp_equiv (Equiv.refl (W × U))
          (prefixProdEquiv W U i.val).toEquiv.symm (vecStepJoint qm i)]
        refine congrArg vecCondEntropy (funext fun ⟨wu, h_lt⟩ ↦ ?_)
        dsimp [vecStepJoint, r_step]; rw [Finset.sum_filter]
        refine Fintype.sum_equiv (permPairEquiv W U π).toEquiv.symm _
          (fun y ↦ if f_step i y = (wu, h_lt) then g m y else 0) fun x ↦ ?_
        have h2 : f_step i ((permPairEquiv W U π).symm x) = (wu, h_lt) ↔ x i = wu ∧
            (fun j : Fin i.val ↦ x ⟨j.val, j.isLt.trans i.isLt⟩) =
              (prefixProdEquiv W U i.val).symm h_lt := by
          have hf : f_step i ((permPairEquiv W U π).symm x) = (x i, (prefixProdEquiv W U i.val)
              (fun j : Fin i.val ↦ x ⟨j.val, j.isLt.trans i.isLt⟩)) := by
            ext <;> simp [f_step, permPairEquiv, prefixProdEquiv, strictPrefixTuple]
          rw [hf, Prod.ext_iff]
          exact and_congr Iff.rfl (prefixProdEquiv W U i.val).toEquiv.eq_symm_apply.symm
        by_cases hx : x i = wu ∧ (fun j : Fin i.val ↦ x ⟨j.val, j.isLt.trans i.isLt⟩) =
            (prefixProdEquiv W U i.val).symm h_lt
        · simp [hx, h2.2 hx, qm]
        · simp [hx, mt h2.1 hx]
    rw [integral_congr_ae hvec]
    exact MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      integrable_vecCondEntropy_of_ae_nonneg_le_one (fun a b ↦ hr_int i (a, b))
        ((hr_bound i).mono fun _ ⟨h1, _⟩ ↦ h1) ((hr_bound i).mono fun _ ⟨_, h2⟩ ↦ h2)
  have hterm_ge : ∀ i : Fin K, condMutualInfoRVReal (W_tgt (π i)) (W_bar (π i))
        (fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple π (fun k ↦ U_req k ω) i)) P ≤
      condEntropyRVReal (Y_π i) (fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
        strictPrefixTuple π (fun k ↦ U_req k ω) i)) P -
        ∫ m, vecCondEntropy (r_step i m) ∂μ_M := fun i ↦ by
    let H_lt : Ω → (Fin i.val → W) × (Fin i.val → U) := fun ω ↦
      (strictPrefixTuple π (fun k ↦ W_tgt k ω) i, strictPrefixTuple π (fun k ↦ U_req k ω) i)
    let H_le : Ω → (Fin i.val → W) × (Fin (i.val + 1) → U) := fun ω ↦
      (strictPrefixTuple π (fun k ↦ W_tgt k ω) i, inclusivePrefixTuple π (fun k ↦ U_req k ω) i)
    have hW_lt : AEMeasurable (fun ω ↦ strictPrefixTuple π (fun k ↦ W_tgt k ω) i) P :=
      AEMeasurable.of_eval fun j : Fin i.val ↦ hW _
    have hH_lt : AEMeasurable H_lt P := hW_lt.prodMk (AEMeasurable.of_eval fun j : Fin i.val ↦ hU _)
    have hH_le : AEMeasurable H_le P :=
      hW_lt.prodMk (AEMeasurable.of_eval fun j : Fin (i.val + 1) ↦ hU _)
    let e_le := stepLeEquiv W U i.val
    let rU : W_mem → U × ((Fin i.val → W) × (Fin i.val → U)) → ℝ :=
      fun m uh ↦ ∑ w : W, r_step i m ((w, uh.1), uh.2)
    let rW_le : W_mem → W × ((Fin i.val → W) × (Fin (i.val + 1) → U)) → ℝ :=
      fun m wh ↦ r_step i m ((wh.1, (e_le.symm wh.2).1), (e_le.symm wh.2).2)
    have hrU_int_bnd : Integrable (fun m ↦ vecCondEntropy (rU m)) μ_M :=
      integrable_vecCondEntropy_of_ae_nonneg_le_one (p := rU)
        (fun u h ↦ integrable_finset_sum_fn _ fun w _ ↦ hr_int i ((w, u), h))
        ((hr_bound i).mono fun m ⟨h1, h2⟩ u h ↦ ⟨Finset.sum_nonneg fun w _ ↦ (h1 (w, u) h).1,
          (Finset.single_le_sum (fun u' _ ↦ Finset.sum_nonneg fun w _ ↦ (h1 (w, u') h).1)
            (Finset.mem_univ u)).trans
            (by rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using h2 h)⟩)
        ((hr_bound i).mono fun m ⟨_, h2⟩ h ↦ by
          dsimp [rU]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using h2 h)
    have hrW_int_bnd : Integrable (fun m ↦ vecCondEntropy (rW_le m)) μ_M :=
      integrable_vecCondEntropy_of_ae_nonneg_le_one (p := rW_le)
        (fun w h ↦ hr_int i ((w, (e_le.symm h).1), (e_le.symm h).2))
        ((hr_bound i).mono fun m ⟨h1, _⟩ _ _ ↦ h1 _ _)
        ((hr_bound i).mono fun m ⟨h1, h2⟩ h ↦ (Finset.single_le_sum (fun u _ ↦
          Finset.sum_nonneg fun w _ ↦ (h1 (w, u) (e_le.symm h).2).1)
          (Finset.mem_univ (e_le.symm h).1)).trans
          (by rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using h2 (e_le.symm h).2))
    have hU_jensen : ∫ m, vecCondEntropy (rU m) ∂μ_M ≤ condEntropyRVReal (U_req (π i)) H_lt P := by
      refine (integral_vecCondEntropy_le ((hr_bound i).mono fun m ⟨h1, _⟩ u h ↦
        Finset.sum_nonneg fun w _ ↦ (h1 (w, u) h).1)
        (fun u h ↦ integrable_finset_sum_fn _ fun w _ ↦ hr_int i ((w, u), h))).trans_eq ?_
      rw [condEntropyRVReal_eq_vecCondEntropy (hU (π i)) hH_lt]
      refine congrArg vecCondEntropy (funext fun ⟨u, h_lt⟩ ↦ ?_); simp_rw [rU, r_step]
      rw [MeasureTheory.integral_finsetSum Finset.univ fun w _ ↦
        integrable_finset_sum_fn _ fun y _ ↦ integrable_rnDeriv_restrict_map Y hM y]
      have hterm : ∀ w, ∫ m, ∑ y ∈ Finset.univ.filter (fun y ↦ f_step i y = ((w, u), h_lt)),
          g m y ∂μ_M = ∑ y ∈ Finset.univ.filter (fun y ↦ f_step i y = ((w, u), h_lt)),
          (P.map Y).real {y} := fun w ↦ by
        rw [MeasureTheory.integral_finsetSum _ fun y _ ↦ integrable_rnDeriv_restrict_map Y hM y]
        exact Finset.sum_congr rfl fun y _ ↦ integral_rnDeriv_restrict_map hM hY y
      rw [Finset.sum_congr rfl fun w _ ↦ hterm w]
      let fU : ((Fin K → W) × (Fin K → U)) → U × ((Fin i.val → W) × (Fin i.val → U)) :=
        fun y ↦ (y.2 (π i), (strictPrefixTuple π y.1 i, strictPrefixTuple π y.2 i))
      have hfilt : (Finset.univ : Finset W).biUnion (fun w ↦ Finset.univ.filter (fun y ↦
          f_step i y = ((w, u), h_lt))) = Finset.univ.filter (fun y ↦ fU y = (u, h_lt)) := by
        ext y; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
          f_step, fU, Prod.ext_iff]
        exact ⟨fun ⟨w, ⟨_, h2⟩, h3⟩ ↦ ⟨h2, h3⟩, fun ⟨h2, h3⟩ ↦ ⟨y.1 (π i), ⟨rfl, h2⟩, h3⟩⟩
      rw [← Finset.sum_biUnion fun w1 _ w2 _ hw ↦ Finset.disjoint_filter.2 fun y _ h1 h2 ↦
        hw (congrArg Prod.fst (congrArg Prod.fst (h1.symm.trans h2))), hfilt,
        ← measureReal_map_comp_singleton hY fU (u, h_lt), Measure.real,
        show fU ∘ Y = fun ω ↦ (U_req (π i) ω, H_lt ω) from rfl,
        Measure.map_apply_of_aemeasurable ((hU (π i)).prodMk hH_lt) (measurableSet_singleton _)]
      congr 2; ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, H_lt,
        Prod.ext_iff]
    obtain ⟨q_bar, hq_nn, hq_sum, hq_meas, hq_eq⟩ := hindep_step i
    let fW : ((Fin K → W) × (Fin K → U)) → W × ((Fin i.val → W) × (Fin (i.val + 1) → U)) :=
      fun y ↦ (y.1 (π i), (strictPrefixTuple π y.1 i, inclusivePrefixTuple π y.2 i))
    have hrW_eq_ae : ∀ᵐ m ∂μ_M, ∀ wh, rW_le m wh =
        (((P.restrict {ω | W_tgt (π i) ω = wh.1 ∧ H_le ω = wh.2}).map M).rnDeriv μ_M m).toReal := by
      refine (ae_rnDeriv_restrict_map_comp_eq_sum hM hY fW).mono fun m hm wh ↦ ?_
      rw [show {ω | W_tgt (π i) ω = wh.1 ∧ H_le ω = wh.2} = (fW ∘ Y) ⁻¹' {wh} by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
          Function.comp_apply, fW, Y, H_le, Prod.ext_iff], hm wh]
      dsimp [rW_le, r_step]; congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f_step, fW, Prod.ext_iff]
      rw [and_assoc]; refine and_congr_right fun _ ↦ ?_
      have heq : (y.2 (π i) = (e_le.symm wh.2).1 ∧ strictPrefixTuple π y.1 i =
          (e_le.symm wh.2).2.1 ∧ strictPrefixTuple π y.2 i = (e_le.symm wh.2).2.2) ↔
          e_le (y.2 (π i), (strictPrefixTuple π y.1 i, strictPrefixTuple π y.2 i)) = wh.2 := by
        rw [← e_le.eq_symm_apply, Prod.ext_iff, Prod.ext_iff]
      rw [heq]; simp only [e_le, stepLeEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Prod.ext_iff]
      have h_snoc : Fin.snoc (strictPrefixTuple π y.2 i) (y.2 (π i)) =
          inclusivePrefixTuple π y.2 i := funext (Fin.lastCases (by simp [inclusivePrefixTuple])
        fun k ↦ by simp [inclusivePrefixTuple, strictPrefixTuple])
      rw [h_snoc]
    let joint : W_mem → W × (W × ((Fin i.val → W) × (Fin (i.val + 1) → U))) → ℝ :=
      fun m x ↦ rW_le m (x.1, x.2.2) * q_bar x.2.1 x.2.2 m
    have hjoint_int : ∀ wt wbh, Integrable (fun m ↦ joint m (wt, wbh)) μ_M := fun wt ⟨wb, h⟩ ↦ by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        ((hr_int i _).aestronglyMeasurable.mul (hq_meas wb h).aestronglyMeasurable) ?_
      filter_upwards [hr_bound i] with m ⟨h1, _⟩
      have hr01 := h1 (wt, (e_le.symm h).1) (e_le.symm h).2
      have hq_le : q_bar wb h m ≤ 1 :=
        (Finset.single_le_sum (fun w _ ↦ hq_nn w h m) (Finset.mem_univ wb)).trans (hq_sum h m).le
      rw [Real.norm_of_nonneg (mul_nonneg hr01.1 (hq_nn wb h m))]
      exact (mul_le_mul_of_nonneg_right hr01.2 (hq_nn wb h m)).trans (by simpa using hq_le)
    have hW_jensen : ∫ m, vecCondEntropy (rW_le m) ∂μ_M ≤
        condEntropyRVReal (W_tgt (π i)) (fun ω ↦ (W_bar (π i) ω, H_le ω)) P := by
      simp_rw [← fun m ↦ vecCondEntropy_mul_cond (rW_le m) (fun wb h ↦ q_bar wb h m)
        (fun h ↦ hq_sum h m)]
      refine (integral_vecCondEntropy_le ((hr_bound i).mono fun m ⟨h1, _⟩ _ ⟨wb, h⟩ ↦
        mul_nonneg (h1 _ _).1 (hq_nn wb h m)) hjoint_int).trans_eq ?_
      rw [condEntropyRVReal_eq_vecCondEntropy (hW (π i)) ((hWbar (π i)).prodMk hH_le)]
      refine congrArg vecCondEntropy (funext fun ⟨wt, ⟨wb, h⟩⟩ ↦ ?_); dsimp only [joint]
      rw [integral_congr_ae (hrW_eq_ae.mono fun m hm ↦ by rw [hm (wt, h)]), ← hq_eq wt wb h]
      congr 2; ext ω; simp [H_le, Prod.ext_iff]
    have hsplit_int : ∫ m, vecCondEntropy (r_step i m) ∂μ_M =
        (∫ m, vecCondEntropy (rU m) ∂μ_M) + ∫ m, vecCondEntropy (rW_le m) ∂μ_M := by
      simp_rw [fun m ↦ show vecCondEntropy (r_step i m) = vecCondEntropy (rU m) +
        vecCondEntropy (rW_le m) by
        rw [vecCondEntropy_prod_left (r_step i m)]
        exact congrArg (_ + ·) (vecCondEntropy_comp_equiv (Equiv.refl W) e_le.toEquiv.symm
          (fun w_uh : W × (U × _) ↦ r_step i m ((w_uh.1, w_uh.2.1), w_uh.2.2))).symm]
      exact integral_add hrU_int_bnd hrW_int_bnd
    have hcond_split : condEntropyRVReal (Y_π i) H_lt P =
        condEntropyRVReal (U_req (π i)) H_lt P + condEntropyRVReal (W_tgt (π i)) H_le P := by
      rw [show Y_π i = fun ω ↦ (W_tgt (π i) ω, U_req (π i) ω) from rfl,
        condEntropyRVReal_prod_left (hW (π i)) (hU (π i)) hH_lt,
        show H_le = e_le ∘ fun ω ↦ (U_req (π i) ω, H_lt ω) from
          funext fun ω ↦ (stepLeEquiv_apply π W_tgt U_req i ω).symm]
      exact congrArg (condEntropyRVReal (U_req (π i)) H_lt P + ·)
        (condEntropyRVReal_comp_equiv_right e_le (hW (π i)) ((hU (π i)).prodMk hH_lt)).symm
    rw [condMutualInfoRVReal_eq_cond_sub (hW (π i)) (hWbar (π i)) hH_le, hsplit_int, hcond_split]
    exact (sub_le_sub (le_add_of_nonneg_left (sub_nonneg.2 hU_jensen)) hW_jensen).trans_eq (by ring)
  have hsum_real : ∑ i : Fin K, condMutualInfoRVReal (W_tgt (π i)) (W_bar (π i))
      (fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
        inclusivePrefixTuple π (fun k ↦ U_req k ω) i)) P ≤ (mutualInfoRV M Y P).toReal :=
    (Finset.sum_le_sum fun i _ ↦ hterm_ge i).trans_eq
      (by rw [Finset.sum_sub_distrib, ← hH_perm, ← hint_chain, hMI_eq]; rfl)
  exact (ENNReal.ofReal_le_ofReal hsum_real).trans hstep_a

private lemma measureReal_eq_sum_inter_ae {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → α} (hX : AEMeasurable X P) (E E' : Set Ω) (hE' : MeasurableSet E')
    (hEE' : E =ᵐ[P] E') : P.real E = ∑ a : α, P.real (E ∩ X ⁻¹' {a}) := by
  rw [measureReal_congr hEE']
  have h := measure_biUnion_preimage_filter_eq (P := P) hX.measurable_mk Finset.univ hE'
  rw [show (⋃ a ∈ (Finset.univ : Finset α), hX.mk X ⁻¹' {a}) = Set.univ by ext ω; simp,
    Set.inter_univ] at h
  rw [Measure.real, ← h, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
  exact Finset.sum_congr rfl fun a _ ↦ measureReal_congr
    ((hEE'.and hX.ae_eq_mk).mono fun ω ⟨h1, h2⟩ ↦ by
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, h1, h2])

/-- **Proposition 4.1 (`\label{pp:information-lb}`)**:
finite-alphabet specialization of `mutualInfoRV_le_sum_condMutualInfoRVReal_of_measurable`. -/
theorem mutualInfoRV_le_sum_condMutualInfoRVReal {Ω D W W_mem U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace D] [Fintype W] [MeasurableSpace W]
    [MeasurableSingletonClass W] [Fintype W_mem] [MeasurableSpace W_mem]
    [MeasurableSingletonClass W_mem] [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} {S : Ω → D} {M : Ω → W_mem}
    {W_tgt : Fin K → Ω → W} {U_req : Fin K → Ω → U} {W_bar : Fin K → Ω → W}
    (hS : AEMeasurable S P) (hM : AEMeasurable M P) (hW : ∀ k, AEMeasurable (W_tgt k) P)
    (hU : ∀ k, AEMeasurable (U_req k) P) (hWbar : ∀ k, AEMeasurable (W_bar k) P)
    (κ_WU : Kernel D ((Fin K → W) × (Fin K → U))) [IsMarkovKernel κ_WU]
    (hjoint_MS : P.map (fun ω ↦ (M ω, (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω))) =
      (Kernel.parallelComp Kernel.id κ_WU) ∘ₘ (P.map (fun ω ↦ (M ω, S ω))))
    (hmarg_WU : P.map (fun ω ↦ (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω)) = κ_WU ∘ₘ (P.map S))
    (π : Equiv.Perm (Fin K))
    (hindep_step : ∀ i : Fin K, condMutualInfoRVReal (W_bar (π i)) (W_tgt (π i))
      (fun ω ↦ (M ω, (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
        inclusivePrefixTuple π (fun k ↦ U_req k ω) i))) P = 0) :
    ENNReal.ofReal (∑ i : Fin K, condMutualInfoRVReal (W_tgt (π i)) (W_bar (π i))
      (fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
        inclusivePrefixTuple π (fun k ↦ U_req k ω) i)) P) ≤ mutualInfoRV M S P := by
  classical
  by_cases hK0 : K = 0
  · subst hK0; simp
  · have hK : 0 < K := Nat.pos_of_ne_zero hK0
    obtain ⟨ω₀, _⟩ : (Set.univ : Set Ω).Nonempty := Set.nonempty_iff_ne_empty.2 fun h ↦ by
      have hp := measure_univ (μ := P); rw [h, measure_empty] at hp; exact zero_ne_one hp
    let w₀ : W := W_bar (π ⟨0, hK⟩) ω₀
    refine mutualInfoRV_le_sum_condMutualInfoRVReal_of_measurable hS hM hW hU hWbar κ_WU
      hjoint_MS hmarg_WU π fun i ↦ ?_
    let H_le : Ω → (Fin i.val → W) × (Fin (i.val + 1) → U) := fun ω ↦
      (strictPrefixTuple π (fun k ↦ W_tgt k ω) i, inclusivePrefixTuple π (fun k ↦ U_req k ω) i)
    have hH_le : AEMeasurable H_le P := (AEMeasurable.of_eval fun j : Fin i.val ↦ hW _).prodMk
      (AEMeasurable.of_eval fun j : Fin (i.val + 1) ↦ hU _)
    have hci := (condMutualInfoRVReal_eq_zero_iff (hWbar (π i)) (hW (π i)) (hM.prodMk hH_le)).1
      (hindep_step i)
    let q_bar : W → ((Fin i.val → W) × (Fin (i.val + 1) → U)) → W_mem → ℝ := fun wb h m ↦
      if P.real {ω | M ω = m ∧ H_le ω = h} = 0 then (if wb = w₀ then 1 else 0)
      else P.real {ω | W_bar (π i) ω = wb ∧ M ω = m ∧ H_le ω = h} /
        P.real {ω | M ω = m ∧ H_le ω = h}
    refine ⟨q_bar, fun wb h m ↦ ?_, fun h m ↦ ?_, fun _ _ ↦ Measurable.of_discrete,
      fun wt wb h ↦ ?_⟩
    · dsimp [q_bar]; split_ifs <;> simp [div_nonneg, measureReal_nonneg]
    · dsimp [q_bar]; split_ifs with h0
      · simp
      · rw [← Finset.sum_div, div_eq_one_iff_eq h0]
        have hpart := measureReal_eq_sum_inter_ae P (hWbar (π i)) {ω | M ω = m ∧ H_le ω = h}
          ((hM.mk M) ⁻¹' {m} ∩ (hH_le.mk H_le) ⁻¹' {h})
          (((measurableSet_singleton m).preimage hM.measurable_mk).inter
            ((measurableSet_singleton h).preimage hH_le.measurable_mk))
          ((hM.ae_eq_mk.and hH_le.ae_eq_mk).mono fun ω ⟨h1, h2⟩ ↦ by
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
              Set.mem_ofPred_eq, h1, h2])
        rw [hpart]; refine Finset.sum_congr rfl fun wb _ ↦ congrArg P.real (Set.ext fun ω ↦ ?_)
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        tauto
    · let μ_M := P.map M; let s := {ω | (hW (π i)).mk _ ω = wt ∧ hH_le.mk H_le ω = h}
      let ν := (P.restrict {ω | W_tgt (π i) ω = wt ∧ H_le ω = h}).map M
      have hs_ae : ({ω | W_tgt (π i) ω = wt ∧ H_le ω = h} : Set Ω) =ᵐ[P] s :=
        ((hW (π i)).ae_eq_mk.and hH_le.ae_eq_mk).mono fun ω ⟨h1, h2⟩ ↦ by
          simp only [Set.mem_ofPred_eq, h1, h2]; rfl
      have hν_eq : ν = (P.restrict s).map (hM.mk M) := by
        dsimp only [ν]; rw [Measure.restrict_congr_set hs_ae]
        exact Measure.map_congr (ae_restrict_of_ae hM.ae_eq_mk)
      rw [MeasureTheory.integral_fintype Integrable.of_finite]
      have hm_term : ∀ m : W_mem, (μ_M.real {m} • ((ν.rnDeriv μ_M m).toReal * q_bar wb h m)) =
            P.real {ω | W_bar (π i) ω = wb ∧ W_tgt (π i) ω = wt ∧ M ω = m ∧ H_le ω = h} :=
          fun m ↦ by
        have h_rn : μ_M.real {m} * (ν.rnDeriv μ_M m).toReal =
            P.real {ω | W_tgt (π i) ω = wt ∧ M ω = m ∧ H_le ω = h} := by
          have hset : ∫ x in ({m} : Set W_mem), (ν.rnDeriv μ_M x).toReal • (1 : ℝ) ∂μ_M =
              μ_M.real {m} * (ν.rnDeriv μ_M m).toReal := by
            rw [setIntegral_congr_fun (g := fun _ ↦ (ν.rnDeriv μ_M m).toReal • (1 : ℝ))
                (measurableSet_singleton m) (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]),
              setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one]
          rw [← hset, MeasureTheory.setIntegral_rnDeriv_smul
            (restrict_map_le_map hM _).absolutelyContinuous (measurableSet_singleton m),
            setIntegral_const, smul_eq_mul, mul_one]
          change ν.real {m} = _; rw [hν_eq, Measure.real,
            Measure.map_apply hM.measurable_mk (measurableSet_singleton m),
            Measure.restrict_apply ((measurableSet_singleton m).preimage hM.measurable_mk)]
          exact measureReal_congr ((hM.ae_eq_mk.and hs_ae).mono fun ω ⟨hm, hs⟩ ↦ by
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
              Set.mem_ofPred_eq, hm, ← hs]; tauto)
        rw [smul_eq_mul, ← mul_assoc, h_rn]; dsimp [q_bar]
        by_cases h0 : P.real {ω | M ω = m ∧ H_le ω = h} = 0
        · have hsub1 : P.real {ω | W_tgt (π i) ω = wt ∧ M ω = m ∧ H_le ω = h} = 0 :=
            le_antisymm ((measureReal_mono (s₁ := {ω | W_tgt (π i) ω = wt ∧ M ω = m ∧ H_le ω = h})
              (fun _ hω ↦ hω.2) (measure_ne_top P _)).trans h0.le) measureReal_nonneg
          have hsub2 : P.real {ω | W_bar (π i) ω = wb ∧ W_tgt (π i) ω = wt ∧ M ω = m ∧
              H_le ω = h} = 0 :=
            le_antisymm ((measureReal_mono (s₁ := {ω | W_bar (π i) ω = wb ∧ W_tgt (π i) ω = wt ∧
              M ω = m ∧ H_le ω = h}) (fun _ hω ↦ hω.2.2) (measure_ne_top P _)).trans h0.le)
              measureReal_nonneg
          rw [ite_eq_left_iff.mpr (fun h_abs ↦ absurd h0 h_abs), hsub1, zero_mul, hsub2]
        · rw [ite_eq_right_iff.mpr (fun h_abs ↦ absurd h_abs h0)]
          have heq := hci wb wt (m, h)
          have hset_eq : ∀ {A B : Set Ω}, (∀ ω, ω ∈ A ↔ ω ∈ B) → P.real A = P.real B :=
            fun hAB ↦ congrArg P.real (Set.ext hAB)
          have heq1 : P.real (W_bar (π i) ⁻¹' {wb} ∩ (W_tgt (π i) ⁻¹' {wt} ∩
              (fun x ↦ (M x, H_le x)) ⁻¹' {(m, h)})) =
              P.real {ω | W_bar (π i) ω = wb ∧ W_tgt (π i) ω = wt ∧ M ω = m ∧ H_le ω = h} :=
            hset_eq fun ω ↦ by
              simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
                Set.mem_ofPred_eq, Prod.mk.injEq]
          have heq2 : P.real ((fun x ↦ (M x, H_le x)) ⁻¹' {(m, h)}) =
              P.real {ω | M ω = m ∧ H_le ω = h} :=
            hset_eq fun ω ↦ by
              simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
                Prod.mk.injEq]
          have heq3 : P.real (W_bar (π i) ⁻¹' {wb} ∩ (fun x ↦ (M x, H_le x)) ⁻¹' {(m, h)}) =
              P.real {ω | W_bar (π i) ω = wb ∧ M ω = m ∧ H_le ω = h} :=
            hset_eq fun ω ↦ by
              simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
                Set.mem_ofPred_eq, Prod.mk.injEq]
          have heq4 : P.real (W_tgt (π i) ⁻¹' {wt} ∩ (fun x ↦ (M x, H_le x)) ⁻¹' {(m, h)}) =
              P.real {ω | W_tgt (π i) ω = wt ∧ M ω = m ∧ H_le ω = h} :=
            hset_eq fun ω ↦ by
              simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
                Set.mem_ofPred_eq, Prod.mk.injEq]
          rw [heq1, heq2, heq3, heq4] at heq
          rw [mul_div_assoc', mul_comm (P.real {ω | W_tgt (π i) ω = wt ∧ M ω = m ∧ H_le ω = h}),
            ← heq, mul_div_cancel_right₀ _ h0]
      rw [Finset.sum_congr rfl fun m _ ↦ hm_term m]
      have hpart := measureReal_eq_sum_inter_ae P hM
        {ω | W_tgt (π i) ω = wt ∧ W_bar (π i) ω = wb ∧ H_le ω = h}
        (((hWbar (π i)).mk _ ⁻¹' {wb}) ∩ (((hW (π i)).mk _ ⁻¹' {wt}) ∩
          (hH_le.mk H_le ⁻¹' {h})))
        (((measurableSet_singleton wb).preimage (hWbar (π i)).measurable_mk).inter
          (((measurableSet_singleton wt).preimage (hW (π i)).measurable_mk).inter
            ((measurableSet_singleton h).preimage hH_le.measurable_mk)))
        (((hW (π i)).ae_eq_mk.and ((hWbar (π i)).ae_eq_mk.and hH_le.ae_eq_mk)).mono
          fun ω ⟨h1, h2, h3⟩ ↦ by
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
              Set.mem_ofPred_eq, h1, h2, h3]
            tauto)
      rw [hpart]; refine Finset.sum_congr rfl fun m _ ↦ congrArg P.real (Set.ext fun ω ↦ ?_)
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      tauto

end GeneralMeasurableProposition41

end Papers.arxiv_2610_10519
