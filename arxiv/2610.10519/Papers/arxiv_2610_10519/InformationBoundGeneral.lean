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

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import Papers.arxiv_2610_10519.InformationBound
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# General Standard-Borel Formulation of Proposition 4.1

This module formalizes Proposition 4.1 (`\label{pp:information-lb}`,
`section_unlearning-memorization.tex`, `appendix_memorization_proofs.tex` lines 1–48) of Radić,
Singhal, and Sanyal, *Why Forget-Only Unlearning Needs Memorization* (`arXiv:2610.10519`), in full
`ℝ≥0∞`-valued generality on `[StandardBorelSpace]` spaces without any `[Fintype]` hypothesis on
`D`, `W`, `W_mem`, or `U`.

## Main declarations

* `Papers.«arxiv-2610.10519».mutualInfoRV_le_sum_condMutualInfoRV_standardBorel`: Proposition 4.1
  for arbitrary `[StandardBorelSpace]` + `[Nonempty]` spaces `W`, `W_mem`, `U` and arbitrary
  measurable space `D` (`∑ i : Fin K, condMutualInfoRV (W_tgt (π i)) (W_bar (π i)) H_i P ≤
  mutualInfoRV M S P`).
* `Papers.«arxiv-2610.10519».exists_prop41_standardBorel_nonvacuous_witness`: unconditional
  non-vacuity witness instantiating `mutualInfoRV_le_sum_condMutualInfoRV_standardBorel` on a
  non-trivial distribution over `ℝ`.

## Source correspondence

* `section_unlearning-memorization.tex`:
  - `\label{pp:information-lb}` (Proposition 4.1).
* `appendix_memorization_proofs.tex`:
  - Proof of Proposition 4.1 (lines 1–48).

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2610_10519

section StandardBorelProposition41

private lemma mutualInfoRV_comp_equiv_right_sb {Ω α β β' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace β']
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (e : β ≃ᵐ β') :
    mutualInfoRV X (e ∘ Y) P = mutualInfoRV X Y P := by
  refine le_antisymm ?_ ?_
  · exact (mutualInfoRV_comp_le hX hY measurable_id e.measurable :
      mutualInfoRV (id ∘ X) (e ∘ Y) P ≤ mutualInfoRV X Y P)
  · have hle := mutualInfoRV_comp_le hX (e.measurable.comp_aemeasurable hY)
      measurable_id e.symm.measurable
    have hfun : (e.symm ∘ (e ∘ Y)) = Y := by
      funext ω; simp
    simpa [Function.comp_def, hfun] using hle

private lemma condMutualInfoRV_comp_equiv_left_sb {Ω α α' β γ : Type*}
    [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (e : α ≃ᵐ α') :
    condMutualInfoRV (e ∘ X) Y Z P = condMutualInfoRV X Y Z P := by
  have heX : AEMeasurable (e ∘ X) P := e.measurable.comp_aemeasurable hX
  refine le_antisymm ?_ ?_
  · have hle := condMutualInfoRV_comp_left_le hX hY hZ (f := fun p : α × γ ↦ e p.1)
      (e.measurable.comp measurable_fst)
    exact hle
  · have hle := condMutualInfoRV_comp_left_le heX hY hZ (f := fun p : α' × γ ↦ e.symm p.1)
      (e.symm.measurable.comp measurable_fst)
    have hfun : (fun ω ↦ e.symm ((e ∘ X) ω)) = X := by
      funext ω; simp
    simpa [Function.comp_apply, hfun] using hle

private lemma condMutualInfoRV_comp_equiv_right_sb {Ω α β β' γ : Type*}
    [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β']
    [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (e : β ≃ᵐ β') :
    condMutualInfoRV X (e ∘ Y) Z P = condMutualInfoRV X Y Z P := by
  have heY : AEMeasurable (e ∘ Y) P := e.measurable.comp_aemeasurable hY
  rw [condMutualInfoRV_comm hX heY hZ, condMutualInfoRV_comm hX hY hZ]
  exact condMutualInfoRV_comp_equiv_left_sb hY hX hZ e

private lemma condMutualInfoRV_comp_equiv_cond_sb {Ω α β γ γ' : Type*}
    [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSpace γ']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (e : γ ≃ᵐ γ') :
    condMutualInfoRV X Y (e ∘ Z) P = condMutualInfoRV X Y Z P := by
  let ρ₁ := P.map fun ω ↦ (Z ω, (X ω, Y ω))
  let ρ₂ := P.map fun ω ↦ (e (Z ω), (X ω, Y ω))
  have hm₁ : AEMeasurable (fun ω ↦ (Z ω, (X ω, Y ω))) P := hZ.prodMk (hX.prodMk hY)
  have hm₂ : AEMeasurable (fun ω ↦ (e (Z ω), (X ω, Y ω))) P :=
    (e.measurable.comp_aemeasurable hZ).prodMk (hX.prodMk hY)
  have hρ₁_prob : IsProbabilityMeasure ρ₁ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm₁ MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hρ₂_prob : IsProbabilityMeasure ρ₂ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm₂ MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hρ₂_eq : ρ₂ = ρ₁.map (Prod.map e id) := by
    rw [AEMeasurable.map_map_of_aemeasurable (e.measurable.prodMap measurable_id).aemeasurable hm₁]
    rfl
  have hfst : ρ₂.fst = ρ₁.fst.map e := by
    rw [hρ₂_eq, Measure.fst, Measure.fst,
      Measure.map_map measurable_fst (e.measurable.prodMap measurable_id),
      Measure.map_map e.measurable measurable_fst]
    rfl
  let κ' : Kernel γ' (α × β) := Kernel.comap ρ₁.condKernel e.symm e.symm.measurable
  have hcomp : ρ₂ = ρ₂.fst ⊗ₘ κ' := by
    rw [hfst, hρ₂_eq]
    conv_lhs => rw [← ρ₁.disintegrate ρ₁.condKernel]
    ext s hs
    rw [Measure.map_apply (e.measurable.prodMap measurable_id) hs,
      Measure.compProd_apply hs,
      Measure.compProd_apply ((e.measurable.prodMap measurable_id) hs),
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) e.measurable]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.comap_apply]
    simp only [e.symm_apply_apply]
    rfl
  have hae := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ' hcomp
  rw [condMutualInfoRV_def, condMutualInfoRV_def]
  change ∫⁻ z', mutualInfo (ρ₂.condKernel z') ∂ρ₂.fst =
    ∫⁻ z, mutualInfo (ρ₁.condKernel z) ∂ρ₁.fst
  have hmeas_mi : Measurable fun z' : γ' ↦ mutualInfo (κ' z') := by
    have heq : (fun z' : γ' ↦ mutualInfo (κ' z')) =
        fun z' ↦ klDiv (κ' z') (Kernel.prod (Kernel.fst κ') (Kernel.snd κ') z') := by
      ext z'
      rw [mutualInfo_def, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]
      rfl
    rw [heq]
    exact Kernel.measurable_klDiv κ' (Kernel.prod (Kernel.fst κ') (Kernel.snd κ'))
  rw [← lintegral_congr_ae (hae.mono fun z' hz' ↦ congrArg mutualInfo hz'),
    hfst, lintegral_map hmeas_mi e.measurable]
  refine lintegral_congr fun z ↦ ?_
  dsimp [κ']
  simp only [e.symm_apply_apply]

private def stepPrefixPairEquiv (W U : Type*) [MeasurableSpace W] [MeasurableSpace U] (k : ℕ) :
    ((Fin (k + 1) → W) × (Fin (k + 1) → U)) ≃ᵐ (W × U) × ((Fin k → W) × (Fin k → U)) :=
  { toEquiv :=
      { toFun := fun p ↦ ((p.1 (Fin.last k), p.2 (Fin.last k)), (Fin.init p.1, Fin.init p.2))
        invFun := fun q ↦ (Fin.snoc q.2.1 q.1.1, Fin.snoc q.2.2 q.1.2)
        left_inv := fun ⟨w, u⟩ ↦ Prod.ext (Fin.snoc_init_self w) (Fin.snoc_init_self u)
        right_inv := fun ⟨⟨w₀, u₀⟩, ⟨w, u⟩⟩ ↦ by
          refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
            simp [Fin.snoc_last, Fin.init_snoc] }
    measurable_toFun :=
      (((measurable_pi_apply (Fin.last k)).comp measurable_fst).prodMk
        ((measurable_pi_apply (Fin.last k)).comp measurable_snd)).prodMk
        (((measurable_pi_iff.2 fun j ↦
          (measurable_pi_apply j.castSucc).comp measurable_fst)).prodMk
          (measurable_pi_iff.2 fun j ↦
            (measurable_pi_apply j.castSucc).comp measurable_snd))
    measurable_invFun := by
      refine (measurable_pi_iff.2 fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i).prodMk
        (measurable_pi_iff.2 fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i)
      · simpa using measurable_fst.fst
      · simpa [Function.comp_def, Fin.snoc_castSucc] using
          (measurable_pi_apply j).comp measurable_snd.fst
      · simpa using measurable_fst.snd
      · simpa [Function.comp_def, Fin.snoc_castSucc] using
          (measurable_pi_apply j).comp measurable_snd.snd }

private def stepHistoryEquiv (W U : Type*) [MeasurableSpace W] [MeasurableSpace U] (k : ℕ) :
    (U × ((Fin k → W) × (Fin k → U))) ≃ᵐ ((Fin k → W) × (Fin (k + 1) → U)) :=
  { toEquiv :=
      { toFun := fun p ↦ (p.2.1, Fin.snoc p.2.2 p.1)
        invFun := fun q ↦ (q.2 (Fin.last k), (q.1, Fin.init q.2))
        left_inv := fun ⟨u, ⟨w, u_pre⟩⟩ ↦ by
          refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp [Fin.snoc_last, Fin.init_snoc]
        right_inv := fun ⟨w, u_le⟩ ↦ Prod.ext rfl (Fin.snoc_init_self u_le) }
    measurable_toFun := measurable_snd.fst.prodMk
      (measurable_pi_iff.2 fun i ↦ Fin.lastCases (by simpa using measurable_fst)
        (fun j ↦ by
          simpa [Function.comp_def, Fin.snoc_castSucc] using
            (measurable_pi_apply j).comp measurable_snd.snd) i)
    measurable_invFun := ((measurable_pi_apply (Fin.last k)).comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_pi_iff.2 fun j ↦
        (measurable_pi_apply j.castSucc).comp measurable_snd)) }

private def permPairEquivSB {K : ℕ} (W U : Type*) [MeasurableSpace W] [MeasurableSpace U]
    (π : Equiv.Perm (Fin K)) : ((Fin K → W) × (Fin K → U)) ≃ᵐ ((Fin K → W) × (Fin K → U)) :=
  { toEquiv :=
      { toFun := fun p ↦ (fun i ↦ p.1 (π i), fun i ↦ p.2 (π i))
        invFun := fun q ↦ (fun k ↦ q.1 (π.symm k), fun k ↦ q.2 (π.symm k))
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun k ↦ by simp) (funext fun k ↦ by simp)
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by simp) (funext fun i ↦ by simp) }
    measurable_toFun := (measurable_pi_iff.2 fun i ↦
      (measurable_pi_apply (π i)).comp measurable_fst).prodMk
      (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply (π i)).comp measurable_snd)
    measurable_invFun := (measurable_pi_iff.2 fun k ↦
      (measurable_pi_apply (π.symm k)).comp measurable_fst).prodMk
      (measurable_pi_iff.2 fun k ↦ (measurable_pi_apply (π.symm k)).comp measurable_snd) }

/-- **Proposition 4.1 (`\label{pp:information-lb}`)** on general `[StandardBorelSpace]` spaces:
under the Markov-graph conditions `(M, (W, U))` factorizing through `S` via a Markov kernel `κ_WU`
and single-step conditional independence
$I(\overline{W}_{\pi(i)}; W_{\pi(i)} \mid M, W_{\pi(<i)}, U_{\pi(\le i)}) = 0$,
$$\sum_{i=0}^{K-1} I\bigl(W_{\pi(i)}; \overline{W}_{\pi(i)} \mid
W_{\pi(<i)}, U_{\pi(\le i)}\bigr) \le I(M; S)$$
in `ℝ≥0∞`, with zero `[Fintype]` hypothesis on `D`, `W`, `W_mem`, or `U`. -/
theorem mutualInfoRV_le_sum_condMutualInfoRV_standardBorel {Ω D W W_mem U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [MeasurableSpace W_mem] [StandardBorelSpace W_mem] [Nonempty W_mem]
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} {S : Ω → D} {M : Ω → W_mem}
    {W_tgt : Fin K → Ω → W} {U_req : Fin K → Ω → U} {W_bar : Fin K → Ω → W}
    (hS : AEMeasurable S P) (hM : AEMeasurable M P)
    (hW : ∀ k, AEMeasurable (W_tgt k) P) (hU : ∀ k, AEMeasurable (U_req k) P)
    (hWbar : ∀ k, AEMeasurable (W_bar k) P)
    (κ_WU : Kernel D ((Fin K → W) × (Fin K → U))) [IsMarkovKernel κ_WU]
    (hjoint_MS : P.map (fun ω ↦ (M ω, (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω))) =
      (Kernel.parallelComp Kernel.id κ_WU) ∘ₘ (P.map (fun ω ↦ (M ω, S ω))))
    (hmarg_WU : P.map (fun ω ↦ (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω)) =
      κ_WU ∘ₘ (P.map S))
    (π : Equiv.Perm (Fin K))
    (hindep_step : ∀ i : Fin K,
      condMutualInfoRV (W_bar (π i)) (W_tgt (π i))
        (fun ω ↦ (M ω, (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple π (fun k ↦ U_req k ω) i))) P = 0) :
    (∑ i : Fin K,
      condMutualInfoRV (W_tgt (π i)) (W_bar (π i))
        (fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple π (fun k ↦ U_req k ω) i)) P) ≤
      mutualInfoRV M S P := by
  let Y : Ω → (Fin K → W) × (Fin K → U) := fun ω ↦ (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω)
  have hY : AEMeasurable Y P := (AEMeasurable.of_eval hW).prodMk (AEMeasurable.of_eval hU)
  have hdp : mutualInfoRV M Y P ≤ mutualInfoRV M S P :=
    mutualInfoRV_le_of_condIndepKernel hM hS hY κ_WU hjoint_MS hmarg_WU
  let prefixPair : ∀ (k : ℕ), k ≤ K → Ω → (Fin k → W) × (Fin k → U) := fun k hk ω ↦
    (fun j : Fin k ↦ W_tgt (π ⟨j.val, j.isLt.trans_le hk⟩) ω,
     fun j : Fin k ↦ U_req (π ⟨j.val, j.isLt.trans_le hk⟩) ω)
  have hprefix_meas : ∀ (k : ℕ) (hk : k ≤ K), AEMeasurable (prefixPair k hk) P := fun k hk ↦
    (AEMeasurable.of_eval fun j ↦ hW _).prodMk (AEMeasurable.of_eval fun j ↦ hU _)
  have hchain : ∀ (k : ℕ) (hk : k ≤ K),
      (∑ i : Fin k,
        condMutualInfoRV M (W_tgt (π ⟨i.val, i.isLt.trans_le hk⟩))
          (fun ω ↦ (strictPrefixTuple π (fun r ↦ W_tgt r ω) ⟨i.val, i.isLt.trans_le hk⟩,
            inclusivePrefixTuple π (fun r ↦ U_req r ω) ⟨i.val, i.isLt.trans_le hk⟩)) P) ≤
        mutualInfoRV M (prefixPair k hk) P := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm_le : m ≤ K := Nat.le_of_succ_le hk
      let i_last : Fin K := ⟨m, hk⟩
      have hpre_eq : (fun ω ↦ stepPrefixPairEquiv W U m (prefixPair (m + 1) hk ω)) =
          fun ω ↦ ((W_tgt (π i_last) ω, U_req (π i_last) ω), prefixPair m hm_le ω) := by
        funext ω
        dsimp [stepPrefixPairEquiv, prefixPair, i_last]
        refine Prod.ext (Prod.ext rfl rfl) (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)) <;>
        · change (fun i : Fin (m + 1) ↦ _) j.castSucc = _; rfl
      have hmi_split : mutualInfoRV M (prefixPair (m + 1) hk) P =
          mutualInfoRV M (prefixPair m hm_le) P +
            condMutualInfoRV M (fun ω ↦ (W_tgt (π i_last) ω, U_req (π i_last) ω))
              (prefixPair m hm_le) P := by
        rw [← mutualInfoRV_comp_equiv_right_sb hM (hprefix_meas (m + 1) hk)
            (stepPrefixPairEquiv W U m),
          show (⇑(stepPrefixPairEquiv W U m) ∘ prefixPair (m + 1) hk) =
            fun ω ↦ ((W_tgt (π i_last) ω, U_req (π i_last) ω), prefixPair m hm_le ω) from hpre_eq]
        exact mutualInfoRV_prod_right_eq_add hM
          ((hW (π i_last)).prodMk (hU (π i_last))) (hprefix_meas m hm_le)
      have hcmi_split :
          condMutualInfoRV M (fun ω ↦ (W_tgt (π i_last) ω, U_req (π i_last) ω))
              (prefixPair m hm_le) P =
            condMutualInfoRV M (U_req (π i_last)) (prefixPair m hm_le) P +
              condMutualInfoRV M (W_tgt (π i_last))
                (fun ω ↦ (U_req (π i_last) ω, prefixPair m hm_le ω)) P := by
        rw [← condMutualInfoRV_comp_equiv_right_sb hM
            ((hW (π i_last)).prodMk (hU (π i_last))) (hprefix_meas m hm_le)
            (MeasurableEquiv.prodComm : W × U ≃ᵐ U × W)]
        exact condMutualInfoRV_prod_right_eq_add hM (hU (π i_last)) (hW (π i_last))
          (hprefix_meas m hm_le)
      have hhist_eq : (fun ω ↦ stepHistoryEquiv W U m (U_req (π i_last) ω, prefixPair m hm_le ω)) =
          fun ω ↦ (strictPrefixTuple π (fun r ↦ W_tgt r ω) i_last,
            inclusivePrefixTuple π (fun r ↦ U_req r ω) i_last) := by
        funext ω
        refine Prod.ext ?_ ?_
        · funext j
          exact (strictPrefixTuple_apply π (fun r ↦ W_tgt r ω) i_last j).symm
        · funext j
          refine Fin.lastCases ?_ (fun r ↦ ?_) j
          · simp [stepHistoryEquiv, inclusivePrefixTuple_apply, Fin.snoc_last]; rfl
          · simp [stepHistoryEquiv, prefixPair, inclusivePrefixTuple_apply, Fin.snoc_castSucc]
      have hcmi_rew :
          condMutualInfoRV M (W_tgt (π i_last))
              (fun ω ↦ (U_req (π i_last) ω, prefixPair m hm_le ω)) P =
            condMutualInfoRV M (W_tgt (π i_last))
              (fun ω ↦ (strictPrefixTuple π (fun r ↦ W_tgt r ω) i_last,
                inclusivePrefixTuple π (fun r ↦ U_req r ω) i_last)) P := by
        rw [← condMutualInfoRV_comp_equiv_cond_sb hM (hW (π i_last))
            ((hU (π i_last)).prodMk (hprefix_meas m hm_le)) (stepHistoryEquiv W U m),
          show (⇑(stepHistoryEquiv W U m) ∘
            fun ω ↦ (U_req (π i_last) ω, prefixPair m hm_le ω)) = _ from hhist_eq]
      rw [Fin.sum_univ_castSucc, hmi_split, hcmi_split, hcmi_rew]
      have hstep_le : condMutualInfoRV M (W_tgt (π i_last))
            (fun ω ↦ (strictPrefixTuple π (fun r ↦ W_tgt r ω) i_last,
              inclusivePrefixTuple π (fun r ↦ U_req r ω) i_last)) P ≤
          condMutualInfoRV M (U_req (π i_last)) (prefixPair m hm_le) P +
            condMutualInfoRV M (W_tgt (π i_last))
              (fun ω ↦ (strictPrefixTuple π (fun r ↦ W_tgt r ω) i_last,
                inclusivePrefixTuple π (fun r ↦ U_req r ω) i_last)) P :=
        le_add_self
      exact add_le_add (ih hm_le) hstep_le
  have hK_eq : (fun ω ↦ (permPairEquivSB W U π).symm (prefixPair K le_rfl ω)) = Y := by
    funext ω
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
    · change W_tgt (π ⟨(π.symm k).val, (π.symm k).isLt.trans_le le_rfl⟩) ω = W_tgt k ω
      rw [show (⟨(π.symm k).val, (π.symm k).isLt.trans_le le_rfl⟩ : Fin K) = π.symm k from rfl,
        Equiv.apply_symm_apply]
    · change U_req (π ⟨(π.symm k).val, (π.symm k).isLt.trans_le le_rfl⟩) ω = U_req k ω
      rw [show (⟨(π.symm k).val, (π.symm k).isLt.trans_le le_rfl⟩ : Fin K) = π.symm k from rfl,
        Equiv.apply_symm_apply]
  have hY_eq : mutualInfoRV M (prefixPair K le_rfl) P = mutualInfoRV M Y P := by
    rw [← mutualInfoRV_comp_equiv_right_sb hM (hprefix_meas K le_rfl) (permPairEquivSB W U π).symm,
      show (⇑(permPairEquivSB W U π).symm ∘ prefixPair K le_rfl) = Y from hK_eq]
  have hstep_dp : ∀ i : Fin K,
      condMutualInfoRV (W_tgt (π i)) (W_bar (π i))
        (fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple π (fun k ↦ U_req k ω) i)) P ≤
      condMutualInfoRV M (W_tgt (π i))
        (fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple π (fun k ↦ U_req k ω) i)) P := by
    intro i
    let H_i := fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
      inclusivePrefixTuple π (fun k ↦ U_req k ω) i)
    have hH_i : AEMeasurable H_i P :=
      (AEMeasurable.of_eval fun j : Fin i.val ↦ hW _).prodMk
        (AEMeasurable.of_eval fun j : Fin (i.val + 1) ↦ hU _)
    have hmarkov : condMutualInfoRV (W_tgt (π i)) (W_bar (π i))
        (fun ω ↦ (M ω, H_i ω)) P = 0 := by
      rw [condMutualInfoRV_comm (hW (π i)) (hWbar (π i)) (hM.prodMk hH_i)]
      exact hindep_step i
    have hdp_i := condMutualInfoRV_le_of_condMutualInfoRV_eq_zero
      (hW (π i)) hM (hWbar (π i)) hH_i hmarkov
    rwa [condMutualInfoRV_comm hM (hW (π i)) hH_i]
  exact (Finset.sum_le_sum fun i _ ↦ hstep_dp i).trans
    ((hchain K le_rfl).trans (hY_eq.symm ▸ hdp))

/-- Unconditional non-vacuity witness for
`Papers.«arxiv-2610.10519».mutualInfoRV_le_sum_condMutualInfoRV_standardBorel` on the uncountable
standard Borel space `ℝ`. -/
theorem exists_prop41_standardBorel_nonvacuous_witness :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P)
      (S M : ℝ × ℝ → ℝ) (W_tgt U_req W_bar : Fin 1 → ℝ × ℝ → ℝ)
      (κ_WU : Kernel ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))) (_ : IsMarkovKernel κ_WU),
      AEMeasurable S P ∧ AEMeasurable M P ∧
      (∀ k, AEMeasurable (W_tgt k) P) ∧ (∀ k, AEMeasurable (U_req k) P) ∧
      (∀ k, AEMeasurable (W_bar k) P) ∧
      (P.map (fun ω ↦ (M ω, (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω))) =
        (Kernel.parallelComp Kernel.id κ_WU) ∘ₘ (P.map (fun ω ↦ (M ω, S ω)))) ∧
      (P.map (fun ω ↦ (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω)) = κ_WU ∘ₘ (P.map S)) ∧
      (∀ i : Fin 1, condMutualInfoRV (W_bar (Equiv.refl (Fin 1) i))
        (W_tgt (Equiv.refl (Fin 1) i))
        (fun ω ↦ (M ω, (strictPrefixTuple (Equiv.refl (Fin 1)) (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple (Equiv.refl (Fin 1)) (fun k ↦ U_req k ω) i))) P = 0) ∧
      ((∑ i : Fin 1, condMutualInfoRV (W_tgt (Equiv.refl (Fin 1) i))
        (W_bar (Equiv.refl (Fin 1) i))
        (fun ω ↦ (strictPrefixTuple (Equiv.refl (Fin 1)) (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple (Equiv.refl (Fin 1)) (fun k ↦ U_req k ω) i)) P) ≤
        mutualInfoRV M S P) ∧
      0 < mutualInfoRV M S P := by
  let μ0 : Measure ℝ := ((1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1)
  have hμ0_prob : IsProbabilityMeasure μ0 := ⟨by
    simp only [μ0, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  let P : Measure (ℝ × ℝ) := μ0.map (fun s ↦ (s, s))
  have hP_meas : Measurable fun s : ℝ ↦ (s, s) := measurable_id.prodMk measurable_id
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by
      dsimp [P]
      rw [Measure.map_apply hP_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let S : ℝ × ℝ → ℝ := Prod.fst
  let M : ℝ × ℝ → ℝ := Prod.snd
  let W_tgt : Fin 1 → ℝ × ℝ → ℝ := fun _ ω ↦ ω.1
  let U_req : Fin 1 → ℝ × ℝ → ℝ := fun _ _ ↦ 0
  let W_bar : Fin 1 → ℝ × ℝ → ℝ := fun _ ω ↦ ω.2
  let g_WU : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ) := fun s ↦ (fun _ ↦ s, fun _ ↦ 0)
  have hg_WU_meas : Measurable g_WU :=
    (measurable_pi_iff.2 fun _ ↦ measurable_id).prodMk
      (measurable_pi_iff.2 fun _ ↦ measurable_const)
  let κ_WU : Kernel ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := Kernel.deterministic g_WU hg_WU_meas
  have hκ_WU : IsMarkovKernel κ_WU := inferInstance
  have hS : AEMeasurable S P := measurable_fst.aemeasurable
  have hM : AEMeasurable M P := measurable_snd.aemeasurable
  have hW : ∀ k, AEMeasurable (W_tgt k) P := fun _ ↦ measurable_fst.aemeasurable
  have hU : ∀ k, AEMeasurable (U_req k) P := fun _ ↦ measurable_const.aemeasurable
  have hWbar : ∀ k, AEMeasurable (W_bar k) P := fun _ ↦ measurable_snd.aemeasurable
  have hjoint_MS : P.map (fun ω ↦ (M ω, (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω))) =
      (Kernel.parallelComp Kernel.id κ_WU) ∘ₘ (P.map (fun ω ↦ (M ω, S ω))) := by
    ext E hE
    have hcomp_eq : (fun ω : ℝ × ℝ ↦ (M ω, (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω))) =
        fun ω ↦ (ω.2, g_WU ω.1) := rfl
    have hms_eq : (fun ω : ℝ × ℝ ↦ (M ω, S ω)) = fun ω ↦ (ω.2, ω.1) := rfl
    have hmeas1 : Measurable fun ω : ℝ × ℝ ↦ (ω.2, g_WU ω.1) :=
      measurable_snd.prodMk (hg_WU_meas.comp measurable_fst)
    have hmeas2 : Measurable fun ω : ℝ × ℝ ↦ (ω.2, ω.1) :=
      measurable_snd.prodMk measurable_fst
    rw [hcomp_eq, hms_eq, Measure.map_apply hmeas1 hE,
      Measure.bind_apply hE (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hE) hmeas2,
      ← lintegral_indicator_one (hmeas1 hE)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Kernel.parallelComp_apply, Kernel.id_apply, Kernel.deterministic_apply, Measure.dirac_prod,
      Measure.map_apply measurable_prodMk_left hE,
      Measure.dirac_apply' _ (measurable_prodMk_left hE)]
    rfl
  have hmarg_WU : P.map (fun ω ↦ (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω)) = κ_WU ∘ₘ (P.map S) := by
    have hcomp_eq : (fun ω : ℝ × ℝ ↦ (fun k : Fin 1 ↦ W_tgt k ω, fun k : Fin 1 ↦ U_req k ω)) =
        g_WU ∘ S := rfl
    rw [hcomp_eq, ← Measure.map_map hg_WU_meas measurable_fst,
      Measure.deterministic_comp_eq_map hg_WU_meas]
  have hindep : ∀ i : Fin 1, condMutualInfoRV (W_bar (Equiv.refl (Fin 1) i))
      (W_tgt (Equiv.refl (Fin 1) i))
      (fun ω ↦ (M ω, (strictPrefixTuple (Equiv.refl (Fin 1)) (fun k ↦ W_tgt k ω) i,
        inclusivePrefixTuple (Equiv.refl (Fin 1)) (fun k ↦ U_req k ω) i))) P = 0 := by
    intro i
    have hcomp : W_bar (Equiv.refl (Fin 1) i) =
        Prod.fst ∘ fun ω ↦ (M ω, (strictPrefixTuple (Equiv.refl (Fin 1)) (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple (Equiv.refl (Fin 1)) (fun k ↦ U_req k ω) i)) := rfl
    rw [hcomp]
    let Z : ℝ × ℝ → ℝ × ((Fin i.val → ℝ) × (Fin (i.val + 1) → ℝ)) := fun ω ↦
      (M ω, (strictPrefixTuple (Equiv.refl (Fin 1)) (fun k ↦ W_tgt k ω) i,
        inclusivePrefixTuple (Equiv.refl (Fin 1)) (fun k ↦ U_req k ω) i))
    have hZ_meas : Measurable Z := measurable_snd.prodMk
      ((measurable_pi_iff.2 fun j : Fin i.val ↦ measurable_fst).prodMk
        (measurable_pi_iff.2 fun j : Fin (i.val + 1) ↦ measurable_const))
    have hZ : AEMeasurable Z P := hZ_meas.aemeasurable
    have hle := condMutualInfoRV_comp_left_le
      (X := Z) (Y := W_tgt (Equiv.refl (Fin 1) i)) (Z := Z) hZ (hW (Equiv.refl (Fin 1) i)) hZ
      (f := fun p ↦ p.1.1) (measurable_fst.comp measurable_fst)
    have hself : condMutualInfoRV Z (W_tgt (Equiv.refl (Fin 1) i)) Z P = 0 := by
      let ρ := P.map fun ω ↦ (Z ω, (Z ω, W_tgt (Equiv.refl (Fin 1) i) ω))
      have hρ_meas : Measurable fun ω : ℝ × ℝ ↦ (Z ω, (Z ω, W_tgt (Equiv.refl (Fin 1) i) ω)) :=
        hZ_meas.prodMk (hZ_meas.prodMk measurable_fst)
      have hfst : ρ.fst = P.map Z := by
        rw [Measure.fst, Measure.map_map measurable_fst hρ_meas]; rfl
      let κ0 : Kernel (ℝ × ((Fin i.val → ℝ) × (Fin (i.val + 1) → ℝ)))
          ((ℝ × ((Fin i.val → ℝ) × (Fin (i.val + 1) → ℝ))) × ℝ) :=
        { toFun := fun z ↦ (Measure.dirac z).prod (Measure.dirac z.1)
          measurable' := by
            refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
            simp_rw [Measure.prod_apply hE, lintegral_dirac]
            have : (fun z : ℝ × ((Fin i.val → ℝ) × (Fin (i.val + 1) → ℝ)) ↦
                Measure.dirac z.1 (Prod.mk z ⁻¹' E)) =
                fun z ↦ E.indicator (fun _ ↦ 1) (z, z.1) := by
              ext z
              rw [Measure.dirac_apply' _ (measurable_prodMk_left hE)]
              by_cases hz : (z, z.1) ∈ E <;> simp [hz]
            rw [this]
            exact Measurable.indicator measurable_const
              (hE.preimage (measurable_id.prodMk measurable_fst)) }
      have hκ0_markov : IsMarkovKernel κ0 := ⟨fun z ↦ by dsimp [κ0]; infer_instance⟩
      have hcomp_ρ : ρ = ρ.fst ⊗ₘ κ0 := by
        rw [hfst]
        ext E hE
        have hker_meas : Measurable (fun a : ℝ × ((Fin i.val → ℝ) × (Fin (i.val + 1) → ℝ)) ↦
            κ0 a (Prod.mk a ⁻¹' E)) := Kernel.measurable_kernel_prodMk_left hE
        rw [Measure.map_apply hρ_meas hE, Measure.compProd_apply hE,
          lintegral_map hker_meas hZ_meas]
        dsimp [P]
        rw [lintegral_map (f := fun a : ℝ × ℝ ↦ (κ0 (Z a)) (Prod.mk (Z a) ⁻¹' E))
            (hker_meas.comp hZ_meas) hP_meas,
          Measure.map_apply hP_meas (hE.preimage hρ_meas),
          ← lintegral_indicator_one (hP_meas (hE.preimage hρ_meas))]
        refine lintegral_congr fun s ↦ ?_
        dsimp [κ0, Z, M, W_tgt]
        rw [Measure.prod_apply (measurable_prodMk_left hE), lintegral_dirac,
          Measure.dirac_apply' _ (measurable_prodMk_left (measurable_prodMk_left hE))]
        rfl
      have hae := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ0 hcomp_ρ
      rw [condMutualInfoRV_def]
      change ∫⁻ z, mutualInfo (ρ.condKernel z) ∂ρ.fst = 0
      rw [← lintegral_congr_ae (hae.mono fun z hz ↦ congrArg mutualInfo hz)]
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp [κ0]
      rw [mutualInfo_def, Measure.fst_prod, Measure.snd_prod, klDiv_self]
    exact le_antisymm (hle.trans hself.le) bot_le
  have hmi_pos : 0 < mutualInfoRV M S P := by
    have hP_eq : P.map (fun ω ↦ (M ω, S ω)) = P := by
      dsimp [P, M, S]
      rw [Measure.map_map (measurable_snd.prodMk measurable_fst) hP_meas]
      rfl
    have hfst : P.fst = μ0 := by
      dsimp [P]
      rw [Measure.fst, Measure.map_map measurable_fst hP_meas]
      exact Measure.map_id
    have hsnd : P.snd = μ0 := by
      dsimp [P]
      rw [Measure.snd, Measure.map_map measurable_snd hP_meas]
      exact Measure.map_id
    rw [mutualInfoRV_def, hP_eq, mutualInfo_def, hfst, hsnd]
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero, klDiv_eq_zero_iff] at h0
    have hmeas0 : P {(0, 1)} = (μ0.prod μ0) {(0, 1)} := congrArg (fun m ↦ m {(0, 1)}) h0
    have hP01 : P {(0, 1)} = 0 := by
      dsimp [P]
      rw [Measure.map_apply hP_meas (measurableSet_singleton _)]
      have hemp : (fun s : ℝ ↦ (s, s)) ⁻¹' {(0, 1)} = ∅ := by
        ext s; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl, h⟩; exact zero_ne_one h
      rw [hemp, measure_empty]
    have hprod01 : (μ0.prod μ0) {(0, 1)} = (1 / 4 : ℝ≥0∞) := by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod]
      have h0_eq : μ0 {0} = 1 / 2 := by
        simp [μ0, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))]
      have h1_eq : μ0 {1} = 1 / 2 := by
        simp [μ0, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ))]
      have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      rw [h0_eq, h1_eq, h12, h14, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [hP01, hprod01] at hmeas0
    have h14_pos : (0 : ℝ≥0∞) < 1 / 4 := by
      rw [show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
      exact ENNReal.ofReal_pos.2 (by norm_num)
    exact h14_pos.ne' hmeas0.symm
  exact ⟨P, hP_prob, S, M, W_tgt, U_req, W_bar, κ_WU, hκ_WU, hS, hM, hW, hU, hWbar,
    hjoint_MS, hmarg_WU, hindep,
    mutualInfoRV_le_sum_condMutualInfoRV_standardBorel hS hM hW hU hWbar κ_WU hjoint_MS hmarg_WU
      (Equiv.refl (Fin 1)) hindep, hmi_pos⟩

end StandardBorelProposition41

end Papers.arxiv_2610_10519
