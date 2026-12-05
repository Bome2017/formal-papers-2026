module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.AttemptLaws
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Discrete Completion Time Decomposition, PGF Formula, and Expected Value

This module formalizes the canonical attempt decomposition `T = ∑_{i=1}^N A_i + B` under
memoryless catastrophe, proves the closed-form completion-time probability-generating function on
an open disk strictly containing `[-1, 1]`, establishes unconditional positive exponential moments
and PGF analyticity at `1`, and derives the expected completion time `(1 - p) / (q * p)` under
standard Lean axioms (`arXiv:2609.16566`, §§1.2, 2.1).

## Main declarations

* `Papers.arxiv_2609_16566.CatastropheDecompSpace`, `catastropheDecompMeasure`,
  `decompCompletionTime`, `memorylessCompletionLaw` — canonical attempt decomposition and law.
* `Papers.arxiv_2609_16566.IsMemorylessDecompForLaw`, `IsMemorylessCatastropheDecomp` —
  random-variable attempt decomposition predicates, canonically inhabited.
* `Papers.arxiv_2609_16566.pgf_memorylessCompletionLaw`,
  `exists_radius_pgf_memorylessCompletionLaw`,
  `exists_pos_integrable_exp_memorylessCompletionLaw` — Theorem 2.2 PGF formula and analyticity.
* `Papers.arxiv_2609_16566.integral_memorylessCompletionLaw` — Corollary 2.3 expected value.

## Source correspondence

* `arXiv:2609.16566`, §1.2, §2.1
  `\label{def:geom}`, Theorem 2.2,
  Corollary 2.3.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

private lemma coe_projIcc_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = x := by
  rw [Set.coe_projIcc, min_eq_right hx.2.le, max_eq_right hx.1.le]

private lemma projIcc_ne_zero_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Set.projIcc (0 : ℝ) 1 zero_le_one x ≠ 0 := by
  intro h0
  have hval : (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = 0 := by rw [h0]; rfl
  rw [coe_projIcc_of_mem_Ioo hx] at hval
  linarith [hx.1]

/-! ### Canonical Attempt Decomposition -/

/-- Sample space `ℕ × (ℕ → ℕ) × ℕ` for the attempt decomposition `(N, (A_i)_{i ≥ 0}, B)`. -/
abbrev CatastropheDecompSpace : Type :=
  ℕ × (ℕ → ℕ) × ℕ

/-- Canonical product probability measure on `CatastropheDecompSpace` making `N ~ Geom_0(p)`,
`(A_i)` i.i.d. with `failedAttemptLaw π q`, and `B` with `succAttemptLaw π q` mutually
independent. -/
def catastropheDecompMeasure (π : Measure ℕ) (q : ℝ) : Measure CatastropheDecompSpace :=
  (geometricMeasure (Set.projIcc (0 : ℝ) 1 zero_le_one (memSuccessProb π q))).prod
    ((Measure.infinitePi fun _ : ℕ ↦ failedAttemptLaw π q).prod (succAttemptLaw π q))

/-- Unapplied defining equation for `catastropheDecompMeasure`. -/
theorem catastropheDecompMeasure_def :
    catastropheDecompMeasure = fun (π : Measure ℕ) (q : ℝ) ↦
      (geometricMeasure (Set.projIcc (0 : ℝ) 1 zero_le_one (memSuccessProb π q))).prod
        ((Measure.infinitePi fun _ : ℕ ↦ failedAttemptLaw π q).prod (succAttemptLaw π q)) := by
  rfl

/-- Total completion time `∑ i < N, A_i + B` on `CatastropheDecompSpace`. -/
def decompCompletionTime (ω : CatastropheDecompSpace) : ℕ :=
  (∑ i ∈ Finset.range ω.1, ω.2.1 i) + ω.2.2

/-- Unapplied defining equation for `decompCompletionTime`. -/
theorem decompCompletionTime_def :
    decompCompletionTime =
      fun ω : CatastropheDecompSpace ↦ (∑ i ∈ Finset.range ω.1, ω.2.1 i) + ω.2.2 := by
  rfl

@[simp]
theorem decompCompletionTime_apply (ω : CatastropheDecompSpace) :
    decompCompletionTime ω = (∑ i ∈ Finset.range ω.1, ω.2.1 i) + ω.2.2 := by
  rfl

/-- `decompCompletionTime` is measurable on `CatastropheDecompSpace`. -/
theorem measurable_decompCompletionTime : Measurable decompCompletionTime := by
  refine measurable_from_prod_countable_right fun n ↦ ?_
  change Measurable fun x : (ℕ → ℕ) × ℕ ↦ (∑ i ∈ Finset.range n, x.1 i) + x.2
  exact (Finset.measurable_sum (Finset.range n) fun i _ ↦
    (measurable_pi_apply i).comp measurable_fst).add measurable_snd

/-- Canonical completion-time law `memorylessCompletionLaw π q` on `ℕ` under memoryless
catastrophe with rate `q`. -/
def memorylessCompletionLaw (π : Measure ℕ) (q : ℝ) : Measure ℕ :=
  (catastropheDecompMeasure π q).map decompCompletionTime

/-- Unapplied defining equation for `memorylessCompletionLaw`. -/
theorem memorylessCompletionLaw_def :
    memorylessCompletionLaw = fun (π : Measure ℕ) (q : ℝ) ↦
      (catastropheDecompMeasure π q).map decompCompletionTime := by
  rfl

/-- `catastropheDecompMeasure π q` is a probability measure for admissible `(π, q)`. -/
theorem isProbabilityMeasure_catastropheDecompMeasure {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (catastropheDecompMeasure π q) := by
  let _ : IsProbabilityMeasure (failedAttemptLaw π q) :=
    isProbabilityMeasure_failedAttemptLaw hπ0 hq
  let _ : IsProbabilityMeasure (succAttemptLaw π q) := isProbabilityMeasure_succAttemptLaw hπ0 hq
  rw [catastropheDecompMeasure]
  infer_instance

/-- `memorylessCompletionLaw π q` is a probability measure for admissible `(π, q)`. -/
theorem isProbabilityMeasure_memorylessCompletionLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (memorylessCompletionLaw π q) := by
  let _ : IsProbabilityMeasure (catastropheDecompMeasure π q) :=
    isProbabilityMeasure_catastropheDecompMeasure hπ0 hq
  exact ⟨by rw [memorylessCompletionLaw,
    Measure.map_apply measurable_decompCompletionTime MeasurableSet.univ]; simp⟩

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun Prod.fst Prod.snd (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hinter : Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t := rfl
  have hs_pre : (Prod.fst ⁻¹' s : Set (α × β)) = s ×ˢ Set.univ := by ext x; simp
  have ht_pre : (Prod.snd ⁻¹' t : Set (α × β)) = Set.univ ×ˢ t := by ext x; simp
  rw [hinter, hs_pre, ht_pre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  simp

/-- Random-variable attempt decomposition predicate for a given base law `π` on `ℕ`. -/
structure IsMemorylessDecompForLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (π : Measure ℕ) (q : ℝ)
    (N : Ω → ℕ) (A : ℕ → Ω → ℕ) (B T : Ω → ℕ) : Prop where
  /-- Base completion law assigns zero probability to `0`. -/
  base_zero : π {0} = 0
  /-- Catastrophe rate lies in `(0, 1)`. -/
  rate_mem : q ∈ Set.Ioo (0 : ℝ) 1
  /-- Failed-attempt count `N` has law `\mathrm{Geom}_0(p)`. -/
  hasLaw_count :
    HasLaw N (geometricMeasure (Set.projIcc (0 : ℝ) 1 zero_le_one (memSuccessProb π q))) P
  /-- Failed-attempt lengths `(A_i)` are mutually independent. -/
  iIndepFun_failed : iIndepFun A P
  /-- Each failed-attempt length `A_i` has law `failedAttemptLaw π q`. -/
  hasLaw_failed : ∀ i : ℕ, HasLaw (A i) (failedAttemptLaw π q) P
  /-- Successful-attempt length `B` has law `succAttemptLaw π q`. -/
  hasLaw_succ : HasLaw B (succAttemptLaw π q) P
  /-- The failed-attempt sequence `(A_i)` is independent of `B`. -/
  indep_failed_succ : IndepFun (fun ω i ↦ A i ω) B P
  /-- `N` is independent of the pair `((A_i), B)`. -/
  indep_count_rest : IndepFun N (fun ω ↦ (fun i ↦ A i ω, B ω)) P
  /-- Total completion time equals `∑ i < N, A_i + B` almost everywhere. -/
  ae_eq_sum : T =ᵐ[P] fun ω ↦ (∑ i ∈ Finset.range (N ω), A i ω) + B ω

/-- Random-variable attempt decomposition predicate relating a positive base completion time `T₀`
and total completion time `T = ∑ i < N, A_i + B` on `(Ω, P)`. -/
structure IsMemorylessCatastropheDecomp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T₀ : Ω → ℕ) (q : ℝ)
    (N : Ω → ℕ) (A : ℕ → Ω → ℕ) (B T : Ω → ℕ) : Prop where
  /-- Base completion time `T₀` is a.e.-measurable. -/
  aemeasurable_base : AEMeasurable T₀ P
  /-- Base completion time `T₀` is almost surely at least `1`. -/
  ae_one_le_base : ∀ᵐ ω ∂P, 1 ≤ T₀ ω
  /-- `(N, A, B, T)` forms a memoryless catastrophe attempt decomposition for `P.map T₀`. -/
  decomp : IsMemorylessDecompForLaw P (P.map T₀) q N A B T

/-- Canonical coordinates on `CatastropheDecompSpace` inhabit `IsMemorylessDecompForLaw`. -/
theorem isMemorylessDecompForLaw_canonical {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMemorylessDecompForLaw (catastropheDecompMeasure π q) π q
      Prod.fst (fun i ω ↦ ω.2.1 i) (fun ω ↦ ω.2.2) decompCompletionTime := by
  let μN := geometricMeasure (Set.projIcc (0 : ℝ) 1 zero_le_one (memSuccessProb π q))
  let μA := Measure.infinitePi fun _ : ℕ ↦ failedAttemptLaw π q
  let μB := succAttemptLaw π q
  let _ : IsProbabilityMeasure (failedAttemptLaw π q) :=
    isProbabilityMeasure_failedAttemptLaw hπ0 hq
  let _ : IsProbabilityMeasure μB := isProbabilityMeasure_succAttemptLaw hπ0 hq
  let _ : IsProbabilityMeasure μA := inferInstance
  let _ : IsProbabilityMeasure (catastropheDecompMeasure π q) :=
    isProbabilityMeasure_catastropheDecompMeasure hπ0 hq
  have hfst_map : (catastropheDecompMeasure π q).map Prod.fst = μN := by
    change (catastropheDecompMeasure π q).fst = μN
    rw [catastropheDecompMeasure]
    exact Measure.fst_prod
  have hsnd_map : (catastropheDecompMeasure π q).map Prod.snd = μA.prod μB := by
    change (catastropheDecompMeasure π q).snd = μA.prod μB
    rw [catastropheDecompMeasure]
    exact Measure.snd_prod
  have hA_meas : Measurable (fun ω : CatastropheDecompSpace ↦ ω.2.1) :=
    measurable_fst.comp measurable_snd
  have hB_meas : Measurable (fun ω : CatastropheDecompSpace ↦ ω.2.2) :=
    measurable_snd.comp measurable_snd
  have hA_map : (catastropheDecompMeasure π q).map (fun ω ↦ ω.2.1) = μA := by
    rw [show (fun ω : CatastropheDecompSpace ↦ ω.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd, hsnd_map]
    exact Measure.fst_prod
  have hB_map : (catastropheDecompMeasure π q).map (fun ω ↦ ω.2.2) = μB := by
    rw [show (fun ω : CatastropheDecompSpace ↦ ω.2.2) = Prod.snd ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_snd measurable_snd, hsnd_map]
    exact Measure.snd_prod
  refine
    { base_zero := hπ0
      rate_mem := hq
      hasLaw_count := ⟨measurable_fst.aemeasurable, hfst_map⟩
      iIndepFun_failed := ?_
      hasLaw_failed := fun i ↦ ?_
      hasLaw_succ := ⟨hB_meas.aemeasurable, hB_map⟩
      indep_failed_succ := ?_
      indep_count_rest := indepFun_fst_snd_prod μN (μA.prod μB)
      ae_eq_sum := Filter.EventuallyEq.rfl }
  · have hi := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ failedAttemptLaw π q)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
    intro S sets hsets
    have hinter : (⋂ i ∈ S, (fun ω : CatastropheDecompSpace ↦ ω.2.1 i) ⁻¹' sets i) =
        (fun ω : CatastropheDecompSpace ↦ ω.2.1) ⁻¹'
          (⋂ i ∈ S, (fun a : ℕ → ℕ ↦ a i) ⁻¹' sets i) := by ext ω; simp
    have hmeas_inter : MeasurableSet (⋂ i ∈ S, (fun a : ℕ → ℕ ↦ a i) ⁻¹' sets i) :=
      MeasurableSet.biInter S.countable_toSet fun i hiS ↦
        (hsets i hiS).preimage (measurable_pi_apply i)
    rw [hinter, ← Measure.map_apply hA_meas hmeas_inter, hA_map, hi S hsets]
    refine Finset.prod_congr rfl fun i hiS ↦ ?_
    have heq := Measure.map_apply (μ := catastropheDecompMeasure π q) hA_meas
      ((hsets i hiS).preimage (measurable_pi_apply i))
    rw [hA_map] at heq
    exact heq
  · refine ⟨((measurable_pi_apply i).comp hA_meas).aemeasurable, ?_⟩
    rw [show (fun ω : CatastropheDecompSpace ↦ ω.2.1 i) =
        (fun a : ℕ → ℕ ↦ a i) ∘ (fun ω ↦ ω.2.1) from rfl,
      ← Measure.map_map (measurable_pi_apply i) hA_meas, hA_map, Measure.infinitePi_map_eval]
  · refine (indepFun_iff_hasLaw_prodMk_prod ⟨hA_meas.aemeasurable, hA_map⟩
      ⟨hB_meas.aemeasurable, hB_map⟩).mpr ⟨measurable_snd.aemeasurable, hsnd_map⟩

/-- Product space `(catastropheDecompMeasure π q).prod π` inhabits
`IsMemorylessCatastropheDecomp` for every positive-integer probability law `π` and `q ∈ (0, 1)`. -/
theorem isMemorylessCatastropheDecomp_canonical {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsMemorylessCatastropheDecomp ((catastropheDecompMeasure π q).prod π)
      Prod.snd q (fun ω ↦ ω.1.1) (fun i ω ↦ ω.1.2.1 i) (fun ω ↦ ω.1.2.2)
      (fun ω ↦ decompCompletionTime ω.1) := by
  let P := (catastropheDecompMeasure π q).prod π
  let _ : IsProbabilityMeasure (catastropheDecompMeasure π q) :=
    isProbabilityMeasure_catastropheDecompMeasure hπ0 hq
  have hsnd_map : P.map Prod.snd = π := Measure.snd_prod
  have hfst_law : HasLaw Prod.fst (catastropheDecompMeasure π q) P :=
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hcan := isMemorylessDecompForLaw_canonical hπ0 hq
  refine
    { aemeasurable_base := measurable_snd.aemeasurable
      ae_one_le_base := ?_
      decomp := ?_ }
  · rw [ae_iff]
    have hsub : {ω : CatastropheDecompSpace × ℕ | ¬ 1 ≤ ω.2} = Prod.snd ⁻¹' {0} := by
      ext ω; simp
    rw [hsub, ← Measure.map_apply measurable_snd (measurableSet_singleton 0), hsnd_map, hπ0]
  · rw [hsnd_map]
    let _ : IsProbabilityMeasure (failedAttemptLaw π q) :=
      isProbabilityMeasure_failedAttemptLaw hπ0 hq
    let _ : IsProbabilityMeasure (succAttemptLaw π q) := isProbabilityMeasure_succAttemptLaw hπ0 hq
    have hA_law : HasLaw (fun x : CatastropheDecompSpace ↦ x.2.1)
        (Measure.infinitePi fun _ : ℕ ↦ failedAttemptLaw π q) (catastropheDecompMeasure π q) :=
      hcan.iIndepFun_failed.hasLaw_infinitePi hcan.hasLaw_failed
        (aemeasurable_pi_iff.mpr fun i ↦ (hcan.hasLaw_failed i).aemeasurable)
    have hAB := (indepFun_iff_hasLaw_prodMk_prod hA_law hcan.hasLaw_succ).mp
      hcan.indep_failed_succ
    have hNAB := (indepFun_iff_hasLaw_prodMk_prod hcan.hasLaw_count hAB).mp
      hcan.indep_count_rest
    refine
      { base_zero := hπ0
        rate_mem := hq
        hasLaw_count := hcan.hasLaw_count.comp hfst_law
        iIndepFun_failed := (iIndepFun_iff_hasLaw_Pi_infinitePi
          (fun i ↦ (hcan.hasLaw_failed i).comp hfst_law)
          (aemeasurable_pi_iff.mpr fun i ↦ ((hcan.hasLaw_failed i).comp hfst_law).aemeasurable)).mpr
          (by simpa [Function.comp_def] using hA_law.comp hfst_law)
        hasLaw_failed := fun i ↦ (hcan.hasLaw_failed i).comp hfst_law
        hasLaw_succ := hcan.hasLaw_succ.comp hfst_law
        indep_failed_succ := (indepFun_iff_hasLaw_prodMk_prod
          (by simpa [Function.comp_def] using hA_law.comp hfst_law)
          (hcan.hasLaw_succ.comp hfst_law)).mpr
          (by simpa [Function.comp_def] using hAB.comp hfst_law)
        indep_count_rest := (indepFun_iff_hasLaw_prodMk_prod
          (hcan.hasLaw_count.comp hfst_law)
          (by simpa [Function.comp_def] using hAB.comp hfst_law)).mpr
          (by simpa [Function.comp_def] using hNAB.comp hfst_law)
        ae_eq_sum := Filter.EventuallyEq.rfl }

/-- Any `IsMemorylessDecompForLaw` tuple has joint law `catastropheDecompMeasure π q`. -/
theorem IsMemorylessDecompForLaw.hasLaw_tuple {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π : Measure ℕ} [IsProbabilityMeasure π]
    {q : ℝ} {N : Ω → ℕ} {A : ℕ → Ω → ℕ} {B T : Ω → ℕ}
    (h : IsMemorylessDecompForLaw P π q N A B T) :
    HasLaw (fun ω ↦ (N ω, fun i ↦ A i ω, B ω)) (catastropheDecompMeasure π q) P := by
  let _ : IsProbabilityMeasure (failedAttemptLaw π q) :=
    isProbabilityMeasure_failedAttemptLaw h.base_zero h.rate_mem
  let _ : IsProbabilityMeasure (succAttemptLaw π q) :=
    isProbabilityMeasure_succAttemptLaw h.base_zero h.rate_mem
  have hA_meas : AEMeasurable (fun ω i ↦ A i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (h.hasLaw_failed i).aemeasurable
  have hA_law : HasLaw (fun ω i ↦ A i ω)
      (Measure.infinitePi fun _ : ℕ ↦ failedAttemptLaw π q) P :=
    h.iIndepFun_failed.hasLaw_infinitePi h.hasLaw_failed hA_meas
  have hAB_law : HasLaw (fun ω ↦ (fun i ↦ A i ω, B ω))
      ((Measure.infinitePi fun _ : ℕ ↦ failedAttemptLaw π q).prod (succAttemptLaw π q)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hA_law h.hasLaw_succ).mp h.indep_failed_succ
  exact (indepFun_iff_hasLaw_prodMk_prod h.hasLaw_count hAB_law).mp h.indep_count_rest

/-- Any `IsMemorylessDecompForLaw` gives `HasLaw T (memorylessCompletionLaw π q) P`. -/
theorem IsMemorylessDecompForLaw.hasLaw_completionTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π : Measure ℕ} [IsProbabilityMeasure π]
    {q : ℝ} {N : Ω → ℕ} {A : ℕ → Ω → ℕ} {B T : Ω → ℕ}
    (h : IsMemorylessDecompForLaw P π q N A B T) :
    HasLaw T (memorylessCompletionLaw π q) P := by
  have hcomp : HasLaw (fun ω ↦ decompCompletionTime (N ω, fun i ↦ A i ω, B ω))
      (memorylessCompletionLaw π q) P := by
    rw [memorylessCompletionLaw]
    exact ⟨measurable_decompCompletionTime.comp_aemeasurable h.hasLaw_tuple.aemeasurable,
      (AEMeasurable.map_map_of_aemeasurable measurable_decompCompletionTime.aemeasurable
        h.hasLaw_tuple.aemeasurable).symm.trans
        (congrArg (Measure.map decompCompletionTime) h.hasLaw_tuple.map_eq)⟩
  exact hcomp.congr h.ae_eq_sum

/-- `IsMemorylessCatastropheDecomp` implies `HasLaw T (memorylessCompletionLaw (P.map T₀) q) P`. -/
theorem IsMemorylessCatastropheDecomp.hasLaw_completionTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T₀ : Ω → ℕ}
    {q : ℝ} {N : Ω → ℕ} {A : ℕ → Ω → ℕ} {B T : Ω → ℕ}
    (h : IsMemorylessCatastropheDecomp P T₀ q N A B T) :
    HasLaw T (memorylessCompletionLaw (P.map T₀) q) P := by
  let _ : IsProbabilityMeasure (P.map T₀) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable h.aemeasurable_base MeasurableSet.univ]; simp⟩
  exact h.decomp.hasLaw_completionTime

/-- Independence of failure count `N` and failed-attempt sequence `(A_i)` in any
`IsMemorylessDecompForLaw`. -/
theorem IsMemorylessDecompForLaw.indepFun_count_attempts {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {π : Measure ℕ} {q : ℝ} {N : Ω → ℕ} {A : ℕ → Ω → ℕ} {B T : Ω → ℕ}
    (h : IsMemorylessDecompForLaw P π q N A B T) :
    IndepFun N (fun ω i ↦ A i ω) P :=
  h.indep_count_rest.comp measurable_id measurable_fst

/-- Independence of the geometric failed-attempt sum `∑ i < N, A_i` and successful attempt `B`. -/
theorem IsMemorylessDecompForLaw.indepFun_failedSum_succ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π : Measure ℕ} [IsProbabilityMeasure π]
    {q : ℝ} {N : Ω → ℕ} {A : ℕ → Ω → ℕ} {B T : Ω → ℕ}
    (h : IsMemorylessDecompForLaw P π q N A B T) :
    IndepFun (fun ω ↦ ∑ i ∈ Finset.range (N ω), A i ω) B P := by
  let _ : IsProbabilityMeasure (failedAttemptLaw π q) :=
    isProbabilityMeasure_failedAttemptLaw h.base_zero h.rate_mem
  let _ : IsProbabilityMeasure (succAttemptLaw π q) :=
    isProbabilityMeasure_succAttemptLaw h.base_zero h.rate_mem
  let μN := geometricMeasure (Set.projIcc (0 : ℝ) 1 zero_le_one (memSuccessProb π q))
  let μA := Measure.infinitePi fun _ : ℕ ↦ failedAttemptLaw π q
  let μB := succAttemptLaw π q
  let f : CatastropheDecompSpace → ℕ := fun x ↦ ∑ i ∈ Finset.range x.1, x.2.1 i
  have hf : Measurable f :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun i _ ↦
        (measurable_pi_apply i).comp measurable_fst
  have hg : Measurable (fun x : CatastropheDecompSpace ↦ x.2.2) :=
    measurable_snd.comp measurable_snd
  have hind_can : IndepFun f (fun x : CatastropheDecompSpace ↦ x.2.2)
      (catastropheDecompMeasure π q) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    let f0 : ℕ × (ℕ → ℕ) → ℕ := fun y ↦ ∑ i ∈ Finset.range y.1, y.2 i
    have hcalc : ∀ (u : Set ℕ) (v : Set ℕ), MeasurableSet u → MeasurableSet v →
        (catastropheDecompMeasure π q) (f ⁻¹' u ∩ (fun x ↦ x.2.2) ⁻¹' v) =
          (∫⁻ n : ℕ, μA {a : ℕ → ℕ | f0 (n, a) ∈ u} ∂μN) * μB v := by
      intro u v hu hv
      have hm_inter : MeasurableSet (f ⁻¹' u ∩ (fun x ↦ x.2.2) ⁻¹' v) :=
        (hu.preimage hf).inter (hv.preimage hg)
      rw [catastropheDecompMeasure]
      change (μN.prod (μA.prod μB)) (f ⁻¹' u ∩ (fun x ↦ x.2.2) ⁻¹' v) = _
      rw [Measure.prod_apply hm_inter]
      have hsec : ∀ n : ℕ,
          (μA.prod μB) (Prod.mk n ⁻¹' (f ⁻¹' u ∩ (fun x ↦ x.2.2) ⁻¹' v)) =
            μA {a : ℕ → ℕ | f0 (n, a) ∈ u} * μB v := by
        intro n
        have hrect : Prod.mk n ⁻¹' (f ⁻¹' u ∩ (fun x : CatastropheDecompSpace ↦ x.2.2) ⁻¹' v) =
            {a : ℕ → ℕ | f0 (n, a) ∈ u} ×ˢ v := rfl
        rw [hrect, Measure.prod_prod]
      simp_rw [hsec]
      exact lintegral_mul_const _ .of_discrete
    have hfst_eval : (catastropheDecompMeasure π q) (f ⁻¹' s) =
        ∫⁻ n : ℕ, μA {a : ℕ → ℕ | f0 (n, a) ∈ s} ∂μN := by
      have h0 := hcalc s Set.univ hs MeasurableSet.univ
      have huniv : μB Set.univ = 1 := measure_univ
      rw [Set.preimage_univ, Set.inter_univ, huniv, mul_one] at h0
      exact h0
    have hsnd_eval : (catastropheDecompMeasure π q) ((fun x ↦ x.2.2) ⁻¹' t) = μB t := by
      have hB_map :
          (catastropheDecompMeasure π q).map (fun x : CatastropheDecompSpace ↦ x.2.2) = μB := by
        have h1 : (catastropheDecompMeasure π q).map Prod.snd = μA.prod μB := by
          change (catastropheDecompMeasure π q).snd = μA.prod μB
          rw [catastropheDecompMeasure]
          exact Measure.snd_prod
        rw [show (fun x : CatastropheDecompSpace ↦ x.2.2) = Prod.snd ∘ Prod.snd from rfl,
          ← Measure.map_map measurable_snd measurable_snd, h1]
        exact Measure.snd_prod
      rw [← Measure.map_apply hg ht, hB_map]
    rw [hcalc s t hs ht, hfst_eval, hsnd_eval]
  have hlaw := h.hasLaw_tuple
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind_can ⊢
  intro s t hs ht
  have hl1 : (fun ω ↦ ∑ i ∈ Finset.range (N ω), A i ω) ⁻¹' s =
      (fun ω ↦ (N ω, fun i ↦ A i ω, B ω)) ⁻¹' (f ⁻¹' s) := rfl
  have hl2 : B ⁻¹' t =
      (fun ω ↦ (N ω, fun i ↦ A i ω, B ω)) ⁻¹'
        ((fun x : CatastropheDecompSpace ↦ x.2.2) ⁻¹' t) := rfl
  rw [hl1, hl2, ← Set.preimage_inter,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
      ((hs.preimage hf).inter (ht.preimage hg)),
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (hs.preimage hf),
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (ht.preimage hg),
    hlaw.map_eq, hind_can s t hs ht]

/-! ### Completion-Time PGF, Positive Exponential Moments, and Expected Completion Time -/

private lemma integral_pow_sum_infinitePi {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {t : ℝ} (ht : Integrable (fun m : ℕ ↦ t ^ m) μ) (n : ℕ) :
    Integrable (fun a : ℕ → ℕ ↦ t ^ (∑ i ∈ Finset.range n, a i))
      (Measure.infinitePi fun _ : ℕ ↦ μ) ∧
    (∫ a : ℕ → ℕ, t ^ (∑ i ∈ Finset.range n, a i)
      ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) = (pgf id μ t) ^ n := by
  let S := Finset.range n
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ μ).map (S.restrict : (ℕ → ℕ) → S → ℕ) =
      Measure.pi fun _ : S ↦ μ :=
    Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ μ)
  have hprod : ∀ a : ℕ → ℕ,
      t ^ (∑ i ∈ S, a i) = (fun x : S → ℕ ↦ ∏ i : S, t ^ x i) (S.restrict a) := by
    intro a
    dsimp only [Finset.restrict_def]
    rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_coe_sort S (fun i ↦ t ^ a i)]
  have hpi_int : Integrable (fun x : S → ℕ ↦ ∏ i : S, t ^ x i) (Measure.pi fun _ : S ↦ μ) :=
    Integrable.fintype_prod (f := fun _ : S ↦ fun m : ℕ ↦ t ^ m) fun _ ↦ ht
  have hmeas_res : Measurable (S.restrict : (ℕ → ℕ) → S → ℕ) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hint_seq : Integrable (fun a : ℕ → ℕ ↦ t ^ (∑ i ∈ S, a i))
      (Measure.infinitePi fun _ : ℕ ↦ μ) := by
    rw [← hmap] at hpi_int
    exact ((integrable_map_measure hpi_int.aestronglyMeasurable hmeas_res.aemeasurable).mp
      hpi_int).congr (Filter.Eventually.of_forall fun a ↦ (hprod a).symm)
  refine ⟨hint_seq, ?_⟩
  have hpi_asm : AEStronglyMeasurable (fun x : S → ℕ ↦ ∏ i : S, t ^ x i)
      ((Measure.infinitePi fun _ : ℕ ↦ μ).map (S.restrict : (ℕ → ℕ) → S → ℕ)) := by
    rw [hmap]
    exact (Integrable.fintype_prod (f := fun _ : S ↦ fun m : ℕ ↦ t ^ m)
      fun _ ↦ ht).aestronglyMeasurable
  calc
    (∫ a : ℕ → ℕ, t ^ (∑ i ∈ S, a i) ∂(Measure.infinitePi fun _ : ℕ ↦ μ))
        = ∫ a : ℕ → ℕ, (fun x : S → ℕ ↦ ∏ i : S, t ^ x i) (S.restrict a)
            ∂(Measure.infinitePi fun _ : ℕ ↦ μ) :=
          integral_congr_ae (Filter.Eventually.of_forall hprod)
    _ = ∫ x : S → ℕ, ∏ i : S, t ^ x i ∂(Measure.pi fun _ : S ↦ μ) := by
          rw [← integral_map hmeas_res.aemeasurable hpi_asm, hmap]
    _ = ∏ _i : S, ∫ m : ℕ, t ^ m ∂μ :=
          integral_fintype_prod_eq_prod (fun _ : S ↦ fun m : ℕ ↦ t ^ m)
    _ = (pgf id μ t) ^ n := by
          simp [pgf_def, S]

/-- Integrability and geometric-sum PGF identity for `∑ i < N, A_i` on `CatastropheDecompSpace`
whenever `|w * (1 - q)| < 1` and `(1 - p) * pgf id (failedAttemptLaw π q) |w| < 1`. -/
theorem integrable_and_pgf_failedSum {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {w : ℝ} (hw : |w * (1 - q)| < 1)
    (hgeom : (1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) |w| < 1) :
    Integrable (fun ω : CatastropheDecompSpace ↦ w ^ (∑ i ∈ Finset.range ω.1, ω.2.1 i))
      (catastropheDecompMeasure π q) ∧
    pgf (fun ω : CatastropheDecompSpace ↦ ∑ i ∈ Finset.range ω.1, ω.2.1 i)
      (catastropheDecompMeasure π q) w =
      memSuccessProb π q /
        (1 - (1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) w) := by
  let p := memSuccessProb π q
  have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 := memSuccessProb_mem_Ioo hπ0 hq
  let μN := geometricMeasure (Set.projIcc (0 : ℝ) 1 zero_le_one p)
  let μA := Measure.infinitePi fun _ : ℕ ↦ failedAttemptLaw π q
  let μB := succAttemptLaw π q
  let _ : IsProbabilityMeasure (failedAttemptLaw π q) :=
    isProbabilityMeasure_failedAttemptLaw hπ0 hq
  let _ : IsProbabilityMeasure μB := isProbabilityMeasure_succAttemptLaw hπ0 hq
  let _ : IsProbabilityMeasure μA := inferInstance
  let _ : IsProbabilityMeasure (catastropheDecompMeasure π q) :=
    isProbabilityMeasure_catastropheDecompMeasure hπ0 hq
  have hw_abs : |(|w| * (1 - q))| < 1 := by
    rwa [abs_mul, abs_abs, ← abs_mul]
  have hint_abs_A : Integrable (fun m : ℕ ↦ |w| ^ m) (failedAttemptLaw π q) :=
    integrable_pow_failedAttemptLaw hπ0 hq hw_abs
  have hint_A : Integrable (fun m : ℕ ↦ w ^ m) (failedAttemptLaw π q) :=
    integrable_pow_failedAttemptLaw hπ0 hq hw
  have hGA_abs_nonneg : 0 ≤ pgf id (failedAttemptLaw π q) |w| := by
    rw [pgf_def]
    exact integral_nonneg fun m ↦ pow_nonneg (abs_nonneg w) m
  have hGA_le : |pgf id (failedAttemptLaw π q) w| ≤ pgf id (failedAttemptLaw π q) |w| := by
    rw [pgf_def, pgf_def]
    calc
      |∫ m : ℕ, w ^ m ∂failedAttemptLaw π q|
          = ‖∫ m : ℕ, w ^ m ∂failedAttemptLaw π q‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ m : ℕ, ‖w ^ m‖ ∂failedAttemptLaw π q := norm_integral_le_integral_norm _
      _ = ∫ m : ℕ, |w| ^ m ∂failedAttemptLaw π q := by simp
  have hN_int_abs : Integrable (fun n : ℕ ↦ (pgf id (failedAttemptLaw π q) |w|) ^ n) μN := by
    rw [integrable_pow_geometricMeasure_iff (projIcc_ne_zero_of_mem_Ioo hp_mem),
      coe_projIcc_of_mem_Ioo hp_mem,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hp_mem.2.le) hGA_abs_nonneg)]
    exact hgeom
  have hf_meas : Measurable (fun ω : CatastropheDecompSpace ↦
      w ^ (∑ i ∈ Finset.range ω.1, ω.2.1 i)) :=
    (measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun i _ ↦
        (measurable_pi_apply i).comp measurable_fst).const_pow w
  have hint_total : Integrable (fun ω : CatastropheDecompSpace ↦
      w ^ (∑ i ∈ Finset.range ω.1, ω.2.1 i)) (catastropheDecompMeasure π q) := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, catastropheDecompMeasure]
    change (∫⁻ ω : ℕ × ((ℕ → ℕ) × ℕ), ‖w ^ (∑ i ∈ Finset.range ω.1, ω.2.1 i)‖ₑ
      ∂(μN.prod (μA.prod μB))) < ⊤
    have hen_meas : Measurable (fun ω : ℕ × ((ℕ → ℕ) × ℕ) ↦
        ‖w ^ (∑ i ∈ Finset.range ω.1, ω.2.1 i)‖ₑ) := continuous_eNorm.measurable.comp hf_meas
    rw [lintegral_prod _ hen_meas.aemeasurable]
    have hinner : ∀ n : ℕ,
        (∫⁻ z : (ℕ → ℕ) × ℕ, ‖w ^ (∑ i ∈ Finset.range n, z.1 i)‖ₑ ∂(μA.prod μB)) =
          ENNReal.ofReal ((pgf id (failedAttemptLaw π q) |w|) ^ n) := by
      intro n
      have hsec_eq : ∀ z : (ℕ → ℕ) × ℕ,
          ‖w ^ (∑ i ∈ Finset.range n, z.1 i)‖ₑ =
            ENNReal.ofReal (|w| ^ (∑ i ∈ Finset.range n, z.1 i)) := fun z ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_pow]
      simp_rw [hsec_eq]
      have hm_n : Measurable (fun z : (ℕ → ℕ) × ℕ ↦
          ENNReal.ofReal (|w| ^ (∑ i ∈ Finset.range n, z.1 i))) :=
        ENNReal.measurable_ofReal.comp
          (((Finset.measurable_sum (Finset.range n) fun i _ ↦ measurable_pi_apply i).const_pow
            |w|).comp measurable_fst)
      rw [lintegral_prod _ hm_n.aemeasurable]
      have hconst : ∀ a : ℕ → ℕ,
          (∫⁻ _b : ℕ, ENNReal.ofReal (|w| ^ (∑ i ∈ Finset.range n, a i)) ∂μB) =
            ENNReal.ofReal (|w| ^ (∑ i ∈ Finset.range n, a i)) := fun a ↦ by
        rw [lintegral_const, measure_univ, mul_one]
      simp_rw [hconst]
      rw [← ofReal_integral_eq_lintegral_ofReal (integral_pow_sum_infinitePi hint_abs_A n).1
        (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (abs_nonneg w) _),
        (integral_pow_sum_infinitePi hint_abs_A n).2]
    rw [lintegral_congr hinner,
      ← ofReal_integral_eq_lintegral_ofReal hN_int_abs
        (Filter.Eventually.of_forall fun n ↦ pow_nonneg hGA_abs_nonneg n)]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_total, ?_⟩
  rw [pgf_def, catastropheDecompMeasure]
  change (∫ ω : ℕ × ((ℕ → ℕ) × ℕ), w ^ (∑ i ∈ Finset.range ω.1, ω.2.1 i)
    ∂(μN.prod (μA.prod μB))) = _
  rw [integral_prod _ hint_total]
  have hinner_val : ∀ n : ℕ,
      (∫ z : (ℕ → ℕ) × ℕ, w ^ (∑ i ∈ Finset.range n, z.1 i) ∂(μA.prod μB)) =
        (pgf id (failedAttemptLaw π q) w) ^ n := by
    intro n
    have hmap_fst : (μA.prod μB).map Prod.fst = μA := Measure.fst_prod
    have hasm : AEStronglyMeasurable (fun a : ℕ → ℕ ↦ w ^ (∑ i ∈ Finset.range n, a i))
        ((μA.prod μB).map Prod.fst) := by
      rw [hmap_fst]
      exact (integral_pow_sum_infinitePi hint_A n).1.aestronglyMeasurable
    calc
      (∫ z : (ℕ → ℕ) × ℕ, w ^ (∑ i ∈ Finset.range n, z.1 i) ∂(μA.prod μB))
          = ∫ a : ℕ → ℕ, w ^ (∑ i ∈ Finset.range n, a i) ∂μA := by
            rw [← integral_map measurable_fst.aemeasurable hasm, hmap_fst]
      _ = (pgf id (failedAttemptLaw π q) w) ^ n := (integral_pow_sum_infinitePi hint_A n).2
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner_val)]
  have hgeom_pgf := pgf_geometricMeasure (projIcc_ne_zero_of_mem_Ioo hp_mem)
    (t := pgf id (failedAttemptLaw π q) w) (by
      rw [coe_projIcc_of_mem_Ioo hp_mem, abs_mul, abs_of_pos (sub_pos.mpr hp_mem.2)]
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left hGA_le (sub_nonneg.mpr hp_mem.2.le)) hgeom)
  rw [pgf_def, coe_projIcc_of_mem_Ioo hp_mem] at hgeom_pgf
  exact hgeom_pgf

/-- General integrability and closed-form PGF identity for
`memorylessCompletionLaw π q` on the natural convergence domain. -/
theorem integrable_and_pgf_memorylessCompletionLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {w : ℝ} (hw : |w * (1 - q)| < 1)
    (hgeom : (1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) |w| < 1) :
    Integrable (fun n : ℕ ↦ w ^ n) (memorylessCompletionLaw π q) ∧
    1 - w + q * w * pgf id π (w * (1 - q)) ≠ 0 ∧
    pgf id (memorylessCompletionLaw π q) w =
      pgf id π (w * (1 - q)) * (1 - w * (1 - q)) /
        (1 - w + q * w * pgf id π (w * (1 - q))) := by
  let _ : IsProbabilityMeasure (catastropheDecompMeasure π q) :=
    isProbabilityMeasure_catastropheDecompMeasure hπ0 hq
  let _ : IsProbabilityMeasure (succAttemptLaw π q) := isProbabilityMeasure_succAttemptLaw hπ0 hq
  have hp_mem : memSuccessProb π q ∈ Set.Ioo (0 : ℝ) 1 := memSuccessProb_mem_Ioo hπ0 hq
  have hcan := isMemorylessDecompForLaw_canonical hπ0 hq
  have hsum := integrable_and_pgf_failedSum hπ0 hq hw hgeom
  have hB_int_law : Integrable (fun k : ℕ ↦ w ^ k) (succAttemptLaw π q) :=
    integrable_pow_succAttemptLaw hπ0 hq hw.le
  have hB_int : Integrable (fun ω : CatastropheDecompSpace ↦ w ^ ω.2.2)
      (catastropheDecompMeasure π q) := by
    have hmap := hcan.hasLaw_succ.map_eq
    rw [← hmap] at hB_int_law
    exact (integrable_map_measure hB_int_law.aestronglyMeasurable
      hcan.hasLaw_succ.aemeasurable).mp hB_int_law
  have hind := hcan.indepFun_failedSum_succ
  have htot_int : Integrable (fun ω : CatastropheDecompSpace ↦ w ^ decompCompletionTime ω)
      (catastropheDecompMeasure π q) := by
    have hind_pow : IndepFun
        (fun ω : CatastropheDecompSpace ↦ w ^ (∑ i ∈ Finset.range ω.1, ω.2.1 i))
        (fun ω : CatastropheDecompSpace ↦ w ^ ω.2.2) (catastropheDecompMeasure π q) :=
      hind.comp (measurable_id.const_pow w) (measurable_id.const_pow w)
    refine (IndepFun.integrable_mul hind_pow hsum.1 hB_int).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [decompCompletionTime_apply, pow_add]
  have hlaw_int : Integrable (fun n : ℕ ↦ w ^ n) (memorylessCompletionLaw π q) := by
    rw [memorylessCompletionLaw]
    exact (integrable_map_measure (.of_discrete)
      measurable_decompCompletionTime.aemeasurable).mpr htot_int
  have hGA_le : |pgf id (failedAttemptLaw π q) w| ≤ pgf id (failedAttemptLaw π q) |w| := by
    rw [pgf_def, pgf_def]
    exact (Real.norm_eq_abs _).symm.trans_le
      ((norm_integral_le_integral_norm _).trans_eq (by simp))
  have hden_geom : 1 - (1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) w ≠ 0 := by
    intro h0
    have h1 : 1 = (1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) w := sub_eq_zero.mp h0
    have habs : (1 : ℝ) ≤ (1 - memSuccessProb π q) * |pgf id (failedAttemptLaw π q) w| := by
      have h2 := congrArg abs h1
      rw [abs_one, abs_mul, abs_of_pos (sub_pos.mpr hp_mem.2)] at h2
      exact h2.le
    linarith [mul_le_mul_of_nonneg_left hGA_le (sub_nonneg.mpr hp_mem.2.le)]
  have h1u : 1 - w * (1 - q) ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [abs_lt.mp hw]
  have hp1 : 1 - memSuccessProb π q ≠ 0 := (sub_pos.mpr hp_mem.2).ne'
  have hp0 : memSuccessProb π q ≠ 0 := hp_mem.1.ne'
  have hden_id : (1 - (1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) w) *
      (1 - w * (1 - q)) = 1 - w + q * w * pgf id π (w * (1 - q)) := by
    rw [pgf_failedAttemptLaw hπ0 hq hw]
    field_simp [hp1, h1u]
    ring
  have hden_ne : 1 - w + q * w * pgf id π (w * (1 - q)) ≠ 0 := by
    rw [← hden_id]; exact mul_ne_zero hden_geom h1u
  refine ⟨hlaw_int, hden_ne, ?_⟩
  rw [memorylessCompletionLaw, pgf_map measurable_decompCompletionTime.aemeasurable]
  have hpgf_add := TauCeti.Probability.IndepFun.pgf_add hind w hsum.1 hB_int
  have hB_pgf : pgf (fun ω : CatastropheDecompSpace ↦ ω.2.2) (catastropheDecompMeasure π q) w =
      pgf id (succAttemptLaw π q) w := TauCeti.Probability.HasLaw.pgf_eq hcan.hasLaw_succ w
  change pgf ((fun ω : CatastropheDecompSpace ↦ ∑ i ∈ Finset.range ω.1, ω.2.1 i) +
      fun ω ↦ ω.2.2) (catastropheDecompMeasure π q) w = _
  rw [hpgf_add, hsum.2, hB_pgf, pgf_succAttemptLaw hπ0 hq hw.le]
  have hmul : memSuccessProb π q /
      (1 - (1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) w) *
      (pgf id π (w * (1 - q)) / memSuccessProb π q) =
      pgf id π (w * (1 - q)) * (1 - w * (1 - q)) /
        ((1 - (1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) w) *
          (1 - w * (1 - q))) := by
    field_simp [hp0, hden_geom, h1u]
  rw [hmul, hden_id]

/-- Closed-form completion-time PGF on `[-1, 1]`. -/
theorem pgf_memorylessCompletionLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {w : ℝ} (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    pgf id (memorylessCompletionLaw π q) w =
      pgf id π (w * (1 - q)) * (1 - w * (1 - q)) /
        (1 - w + q * w * pgf id π (w * (1 - q))) := by
  let _ : IsProbabilityMeasure (failedAttemptLaw π q) :=
    isProbabilityMeasure_failedAttemptLaw hπ0 hq
  have hp_mem : memSuccessProb π q ∈ Set.Ioo (0 : ℝ) 1 := memSuccessProb_mem_Ioo hπ0 hq
  have hs : 0 < 1 - q := sub_pos.mpr hq.2
  have hw1 : |w| ≤ 1 := abs_le.mpr hw
  have hw_lt : |w * (1 - q)| < 1 := by rw [abs_mul, abs_of_pos hs]; nlinarith [hq.1]
  have hGA_le_one : pgf id (failedAttemptLaw π q) |w| ≤ 1 := by
    rw [pgf_def]
    calc
      (∫ m : ℕ, |w| ^ m ∂failedAttemptLaw π q) ≤ ∫ _ : ℕ, (1 : ℝ) ∂failedAttemptLaw π q :=
        integral_mono (integrable_pow_of_abs_le_one aemeasurable_id (by simpa))
          (integrable_const 1) fun m ↦ pow_le_one₀ (abs_nonneg w) hw1
      _ = 1 := by simp
  have hgeom : (1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) |w| < 1 := by
    nlinarith [hp_mem.1, hp_mem.2]
  exact (integrable_and_pgf_memorylessCompletionLaw hπ0 hq hw_lt hgeom).2.2

/-- Random-variable PGF formula under `IsMemorylessCatastropheDecomp` on `[-1, 1]`. -/
theorem IsMemorylessCatastropheDecomp.pgf_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T₀ : Ω → ℕ}
    {q : ℝ} {N : Ω → ℕ} {A : ℕ → Ω → ℕ} {B T : Ω → ℕ}
    (h : IsMemorylessCatastropheDecomp P T₀ q N A B T)
    {w : ℝ} (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    pgf T P w = pgf T₀ P (w * (1 - q)) * (1 - w * (1 - q)) /
      (1 - w + q * w * pgf T₀ P (w * (1 - q))) := by
  let _ : IsProbabilityMeasure (P.map T₀) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable h.aemeasurable_base MeasurableSet.univ]; simp⟩
  rw [TauCeti.Probability.HasLaw.pgf_eq h.hasLaw_completionTime w,
    pgf_memorylessCompletionLaw h.decomp.base_zero h.decomp.rate_mem hw,
    pgf_map h.aemeasurable_base]

/-- Existence of a convergence radius `r₀ ∈ (1, 1 / (1 - q))` on which `memorylessCompletionLaw`
has integrable power moments, nonvanishing denominator, and closed-form PGF. -/
theorem exists_radius_pgf_memorylessCompletionLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r₀ > 1, r₀ < 1 / (1 - q) ∧ ∀ w : ℝ, |w| < r₀ →
      Integrable (fun n : ℕ ↦ w ^ n) (memorylessCompletionLaw π q) ∧
      1 - w + q * w * pgf id π (w * (1 - q)) ≠ 0 ∧
      pgf id (memorylessCompletionLaw π q) w =
        pgf id π (w * (1 - q)) * (1 - w * (1 - q)) /
          (1 - w + q * w * pgf id π (w * (1 - q))) := by
  let _ : IsProbabilityMeasure (failedAttemptLaw π q) :=
    isProbabilityMeasure_failedAttemptLaw hπ0 hq
  have hs : 0 < 1 - q := sub_pos.mpr hq.2
  have hp_mem : memSuccessProb π q ∈ Set.Ioo (0 : ℝ) 1 := memSuccessProb_mem_Ioo hπ0 hq
  let F : ℝ → ℝ := fun x ↦
    q * x * (1 - pgf id π (x * (1 - q))) / (1 - x * (1 - q))
  have hF1 : F 1 = 1 - memSuccessProb π q := by
    dsimp [F]
    have hq_ne : q ≠ 0 := hq.1.ne'
    simp only [one_mul, sub_sub_cancel, ← memSuccessProb_apply]
    field_simp [hq_ne]
  have hg_cont : ContinuousAt (fun x : ℝ ↦ pgf id π (x * (1 - q))) 1 := by
    have ha := (analyticOnNhd_pgf π (1 - q) ⟨by linarith [hq.2], by linarith [hq.1]⟩).continuousAt
    exact ContinuousAt.comp (g := pgf id π) (f := fun x : ℝ ↦ x * (1 - q))
      (by simpa [one_mul] using ha) (continuous_id.mul continuous_const).continuousAt
  have hF_cont : ContinuousAt F 1 := by
    refine ((continuousAt_const.mul continuousAt_id).mul (continuousAt_const.sub hg_cont)).div
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) ?_
    linarith [hq.1]
  have hF_lt : F 1 < 1 := by rw [hF1]; linarith [hp_mem.1]
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    (hF_cont.eventually (gt_mem_nhds hF_lt))
  let r₀ := min (1 + δ / 2) ((1 + 1 / (1 - q)) / 2)
  have h1_lt_inv : 1 < 1 / (1 - q) := by rw [lt_div_iff₀ hs]; linarith [hq.1]
  have hr₀_gt : 1 < r₀ := lt_min (by linarith) (by linarith)
  have hr₀_lt : r₀ < 1 / (1 - q) :=
    (min_le_right _ _).trans_lt (by linarith)
  refine ⟨r₀, hr₀_gt, hr₀_lt, fun w hw ↦ ?_⟩
  have hw_s : |w * (1 - q)| < 1 := by
    rw [abs_mul, abs_of_pos hs]
    exact ((lt_div_iff₀ hs).mp (hw.trans hr₀_lt))
  refine integrable_and_pgf_memorylessCompletionLaw hπ0 hq hw_s ?_
  by_cases hw1 : |w| ≤ 1
  · have hGA_le_one : pgf id (failedAttemptLaw π q) |w| ≤ 1 := by
      rw [pgf_def]
      exact (integral_mono (integrable_pow_of_abs_le_one aemeasurable_id (by simpa))
        (integrable_const 1) fun m ↦ pow_le_one₀ (abs_nonneg w) hw1).trans_eq (by simp)
    nlinarith [hp_mem.1, hp_mem.2]
  · have hw_gt : 1 < |w| := lt_of_not_ge hw1
    have hw_abs_s : |(|w| * (1 - q))| < 1 := by rwa [abs_mul, abs_abs, ← abs_mul]
    have hdist : dist |w| 1 < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have hle : r₀ ≤ 1 + δ / 2 := min_le_left _ _
      linarith
    have hF_abs : (1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) |w| = F |w| := by
      rw [pgf_failedAttemptLaw hπ0 hq hw_abs_s]
      dsimp [F]
      have hp1 : 1 - memSuccessProb π q ≠ 0 := (sub_pos.mpr hp_mem.2).ne'
      have h1u : 1 - |w| * (1 - q) ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [abs_lt.mp hw_abs_s]
      field_simp [hp1, h1u]
    rw [hF_abs]
    exact hδ_ball hdist

/-- Unconditional positive exponential moment of `memorylessCompletionLaw π q` for every
positive-integer base law `π` and `q ∈ (0, 1)`. -/
theorem exists_pos_integrable_exp_memorylessCompletionLaw {π : Measure ℕ}
    [IsProbabilityMeasure π] (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ > 0, Integrable (fun n : ℕ ↦ Real.exp (δ * (n : ℝ))) (memorylessCompletionLaw π q) := by
  obtain ⟨r₀, hr₀_gt, _, hr₀⟩ := exists_radius_pgf_memorylessCompletionLaw hπ0 hq
  let c := (1 + r₀) / 2
  have hc_gt : 1 < c := by dsimp [c]; linarith
  have hc_lt : c < r₀ := by dsimp [c]; linarith
  have hc_pos : 0 < c := by linarith
  refine ⟨Real.log c, Real.log_pos hc_gt, ?_⟩
  have hint := (hr₀ c (by rw [abs_of_pos hc_pos]; exact hc_lt)).1
  refine hint.congr (Filter.Eventually.of_forall fun n ↦ ?_)
  change c ^ n = Real.exp (Real.log c * (n : ℝ))
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hc_pos]

/-- All factorial moments of `memorylessCompletionLaw π q` are integrable unconditionally. -/
theorem integrable_descFactorial_memorylessCompletionLaw {π : Measure ℕ}
    [IsProbabilityMeasure π] (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    Integrable (fun n : ℕ ↦ (n.descFactorial k : ℝ)) (memorylessCompletionLaw π q) := by
  obtain ⟨δ, hδ, hexp⟩ := exists_pos_integrable_exp_memorylessCompletionLaw hπ0 hq
  exact integrable_descFactorial_of_integrable_exp_mul_natCast hδ hexp k

/-- `pgf id (memorylessCompletionLaw π q)` is analytic at `1`. -/
theorem analyticAt_pgf_memorylessCompletionLaw_one {π : Measure ℕ}
    [IsProbabilityMeasure π] (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    AnalyticAt ℝ (pgf id (memorylessCompletionLaw π q)) 1 := by
  obtain ⟨δ, hδ, hexp⟩ := exists_pos_integrable_exp_memorylessCompletionLaw hπ0 hq
  exact (hasFPowerSeriesOnBall_pgf_of_integrable_exp_mul_natCast hexp).analyticAt_of_mem (by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos δ)).mpr (Real.one_lt_exp_iff.mpr hδ))

/-- Expected completion time: `E[T] = (1 - p) / (q * p)`. -/
theorem integral_memorylessCompletionLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ n : ℕ, (n : ℝ) ∂(memorylessCompletionLaw π q) =
      (1 - memSuccessProb π q) / (q * memSuccessProb π q) := by
  obtain ⟨r₀, hr₀_gt, _, hr₀⟩ := exists_radius_pgf_memorylessCompletionLaw hπ0 hq
  obtain ⟨δ, hδ, hexp⟩ := exists_pos_integrable_exp_memorylessCompletionLaw hπ0 hq
  have h1 := iteratedDeriv_pgf_one hδ hexp 1
  simp only [Nat.descFactorial_one] at h1
  rw [← h1, iteratedDeriv_one]
  have heq : pgf id (memorylessCompletionLaw π q) =ᶠ[𝓝 (1 : ℝ)]
      fun w ↦ pgf id π (w * (1 - q)) * (1 - w * (1 - q)) /
        (1 - w + q * w * pgf id π (w * (1 - q))) := by
    filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds
      (show |(1 : ℝ)| < r₀ by simpa using hr₀_gt)] with w hw
    exact (hr₀ w hw).2.2
  rw [heq.deriv_eq]
  have hp : memSuccessProb π q ≠ 0 := (memSuccessProb_pos hπ0 hq).ne'
  have hq0 : q ≠ 0 := hq.1.ne'
  have hg_diff : DifferentiableAt ℝ (pgf id π) (1 - q) :=
    (analyticOnNhd_pgf π (1 - q) ⟨by linarith [hq.2], by linarith [hq.1]⟩).differentiableAt
  have hlin : HasDerivAt (fun w : ℝ ↦ w * (1 - q)) (1 - q) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (1 - q)
  have hg_w : HasDerivAt (fun w : ℝ ↦ pgf id π (w * (1 - q)))
      (deriv (pgf id π) (1 - q) * (1 - q)) 1 := by
    have hd : HasDerivAt (pgf id π) (deriv (pgf id π) (1 - q)) (1 * (1 - q)) := by
      simpa [one_mul] using hg_diff.hasDerivAt
    exact hd.comp 1 hlin
  have hnum : HasDerivAt (fun w : ℝ ↦ pgf id π (w * (1 - q)) * (1 - w * (1 - q)))
      ((deriv (pgf id π) (1 - q) * (1 - q)) * (1 - 1 * (1 - q)) +
        pgf id π (1 * (1 - q)) * (0 - (1 - q))) 1 :=
    hg_w.mul ((hasDerivAt_const 1 1).sub hlin)
  have hden : HasDerivAt (fun w : ℝ ↦ 1 - w + q * w * pgf id π (w * (1 - q)))
      ((0 - 1) + (q * 1 * pgf id π (1 * (1 - q)) +
        q * 1 * (deriv (pgf id π) (1 - q) * (1 - q)))) 1 := by
    have hqw : HasDerivAt (fun w : ℝ ↦ q * w) (q * 1) 1 := (hasDerivAt_id 1).const_mul q
    exact ((hasDerivAt_const 1 1).sub (hasDerivAt_id 1)).add (hqw.mul hg_w)
  have hden0 : 1 - (1 : ℝ) + q * 1 * pgf id π (1 * (1 - q)) ≠ 0 := by
    rw [one_mul, ← memSuccessProb_apply]; ring_nf; exact mul_ne_zero hq0 hp
  have hquot : HasDerivAt (fun w : ℝ ↦ pgf id π (w * (1 - q)) * (1 - w * (1 - q)) /
      (1 - w + q * w * pgf id π (w * (1 - q))))
      (((deriv (pgf id π) (1 - q) * (1 - q) * (1 - 1 * (1 - q)) +
          pgf id π (1 * (1 - q)) * (0 - (1 - q))) *
        (1 - 1 + q * 1 * pgf id π (1 * (1 - q))) -
        pgf id π (1 * (1 - q)) * (1 - 1 * (1 - q)) *
          (0 - 1 + (q * 1 * pgf id π (1 * (1 - q)) +
            q * 1 * (deriv (pgf id π) (1 - q) * (1 - q))))) /
        (1 - 1 + q * 1 * pgf id π (1 * (1 - q))) ^ 2) 1 := hnum.div hden hden0
  rw [hquot.deriv]
  simp only [one_mul, zero_sub, sub_self, zero_add, sub_sub_cancel, ← memSuccessProb_apply]
  field_simp [hq0, hp]
  ring

/-- Random-variable expected completion time under `IsMemorylessCatastropheDecomp`. -/
theorem IsMemorylessCatastropheDecomp.integral_completionTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T₀ : Ω → ℕ}
    {q : ℝ} {N : Ω → ℕ} {A : ℕ → Ω → ℕ} {B T : Ω → ℕ}
    (h : IsMemorylessCatastropheDecomp P T₀ q N A B T) :
    ∫ ω, (T ω : ℝ) ∂P =
      (1 - memSuccessProb (P.map T₀) q) / (q * memSuccessProb (P.map T₀) q) := by
  let _ : IsProbabilityMeasure (P.map T₀) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable h.aemeasurable_base MeasurableSet.univ]; simp⟩
  have hlaw := h.hasLaw_completionTime
  rw [← integral_memorylessCompletionLaw h.decomp.base_zero h.decomp.rate_mem, ← hlaw.map_eq,
    integral_map hlaw.aemeasurable (.of_discrete)]


end Papers.arxiv_2609_16566
