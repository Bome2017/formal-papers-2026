module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Vincent Lubenia, Taposh Banerjee,
   "Robust Quickest Change Detection with Cost-Efficient Experiment Design and Unknown
   Post-Change Model", arXiv:2610.16055 (v1), https://arxiv.org/abs/2610.16055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16055.RenewalCycles

import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Renewal Cycle Strong Law and POR Feasibility for `m`E-RCUSUM

This module formalizes Theorem 3 (`\label{thm:POR}`) from Section 4 of Lubenia and Banerjee,
*Robust Quickest Change Detection with Cost-Efficient Experiment Design and Unknown Post-Change
Model* (`arXiv:2610.16055v1`), under standard Lean axioms, building on the `WithTop ℕ` renewal
cycle API in `Papers.«arxiv-2610.16055».RenewalCycles`.

## Main declarations

* `Papers.«arxiv-2610.16055».exists_mercParams_por_le_of_pos`,
  `Papers.«arxiv-2610.16055».thm_por` — Theorem 3 (`\label{thm:POR}`): existence of threshold-`A`-
  independent parameters `(a_1, ..., a_m, N_0, ..., N_{m-1}, μ)` satisfying `POR_i(Ψ_{mRC}) ≤ β_i`
  for all `A > 0` and all `i = 1, ..., m`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace Papers.arxiv_2610_16055

/-! ### Renewal Shift Independence, Strong Law, and Theorem 3 (`\label{thm:POR}`) -/

section RenewalAndPOR

private theorem withTop_untopD_natCast (u : ℕ) :
    WithTop.untopD 0 (u : WithTop ℕ) = u :=
  WithTop.untopD_coe 0 u

private lemma infoFiltrationSeq_mercAct_le_blockSigma {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) (t : ℕ) :
    infoFiltrationSeq (mercAct hm p llrFn) t ≤
      TauCeti.Probability.blockSigma (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio t) :=
  (infoFiltrationSeq_le_prefix (measurable_mercAct hm p hllr) t).trans <| iSup₂_le fun _ hk ↦
    (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun j (ω : ExpSample m 𝓧) ↦ ω j) (Set.mem_Iio.mpr hk)).comap_le

private lemma lvl_eq_top_iff_mercAct_eq_top {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (y : ExpSample m 𝓧) (t : ℕ) :
    (mercStateSeq hm p llrFn y t).lvl = m ↔
      mercAct hm p llrFn t y = some ⟨m - 1, by omega⟩ := by
  have hle : (mercStateSeq hm p llrFn y t).lvl ≤ m :=
    (validSubState_mercStateSeq hm p llrFn y t).lvl_le
  rw [mercAct_apply, stateAction_apply]
  split_ifs with h0
  · simp; omega
  · simp only [Option.some.injEq, Fin.ext_iff]
    omega

private lemma measurableSet_isTopZeroReturn_blockSigma {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) (t : ℕ) :
    MeasurableSet[TauCeti.Probability.blockSigma
        (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio t)]
      {y | isTopZeroReturn hm p llrFn y t} := by
  have hle := infoFiltrationSeq_mercAct_le_blockSigma hm p hllr t
  have hact_m := (measurable_mercAct hm p hllr t).mono hle le_rfl
  have hstat_m := (measurable_mercStat hm p hllr t).mono hle le_rfl
  by_cases ht1 : 1 ≤ t
  · have heq :
        {y | isTopZeroReturn hm p llrFn y t} =
          (mercAct hm p llrFn t ⁻¹' {some ⟨m - 1, by omega⟩}) ∩
            (mercStat hm p llrFn t ⁻¹' {0}) := by
      ext y
      simp only [isTopZeroReturn_iff, ht1, true_and, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff, lvl_eq_top_iff_mercAct_eq_top hm p llrFn y t]
    rw [heq]
    have hsome_top : MeasurableSet ({some ⟨m - 1, by omega⟩} : Set (ExpAction m)) := by
      simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
        (measurableSet_singleton _)
    exact (hact_m hsome_top).inter (hstat_m (measurableSet_singleton 0))
  · have hemp : {y | isTopZeroReturn hm p llrFn y t} = ∅ := by
      ext y; simp [isTopZeroReturn_iff, ht1]
    rw [hemp]; exact @MeasurableSet.empty _ (TauCeti.Probability.blockSigma _ _)

private lemma measurableSet_mercCycleLenWT_eq {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) (t : ℕ) :
    MeasurableSet[TauCeti.Probability.blockSigma
        (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio t)]
      {y | mercCycleLenWT hm p llrFn y = (t : WithTop ℕ)} := by
  by_cases ht1 : 1 ≤ t
  · have heq :
        {y | mercCycleLenWT hm p llrFn y = (t : WithTop ℕ)} =
          {y | isTopZeroReturn hm p llrFn y t} ∩
            ⋂ s ∈ Finset.Ico 1 t, {y | ¬ isTopZeroReturn hm p llrFn y s} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ico,
        mercCycleLenWT_eq_coe_iff]
      refine ⟨fun ⟨ht, hprev⟩ ↦ ⟨ht, fun s hs ↦ hprev s hs.2⟩, fun ⟨ht, hprev⟩ ↦ ⟨ht, ?_⟩⟩
      intro s hst hret
      have hret' := (isTopZeroReturn_iff hm p llrFn y s).mp hret
      exact hprev s ⟨hret'.1, hst⟩ hret
    rw [heq]
    refine MeasurableSet.inter (measurableSet_isTopZeroReturn_blockSigma hm p hllr t) ?_
    refine Finset.measurableSet_biInter _ fun s hs ↦ ?_
    exact TauCeti.Probability.blockSigma_mono
      (Set.Iio_subset_Iio (Finset.mem_Ico.mp hs).2.le) _
      (measurableSet_isTopZeroReturn_blockSigma hm p hllr s).compl
  · have ht0 : t = 0 := by omega
    subst ht0
    have hemp : {y | mercCycleLenWT hm p llrFn y = ((0 : ℕ) : WithTop ℕ)} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro heq
      have h1 := one_le_mercCycleLenWT hm p llrFn y
      rw [heq] at h1
      have hle : (1 : ℕ) ≤ 0 := WithTop.coe_le_coe.mp h1
      omega
    rw [hemp]; exact @MeasurableSet.empty _ (TauCeti.Probability.blockSigma _ _)

private lemma measurable_mercCycleLenWT {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) :
    Measurable (mercCycleLenWT hm p llrFn) := by
  intro S _
  have hsingle : ∀ a : WithTop ℕ, MeasurableSet (mercCycleLenWT hm p llrFn ⁻¹' {a}) := by
    intro a
    cases a with
    | top =>
      have heq :
          mercCycleLenWT hm p llrFn ⁻¹' {⊤} =
            (⋃ t : ℕ, {y | mercCycleLenWT hm p llrFn y = (t : WithTop ℕ)})ᶜ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
          Set.mem_ofPred_eq]
        cases mercCycleLenWT hm p llrFn y with
        | top => simp
        | coe u => simp
      rw [heq]
      refine (MeasurableSet.iUnion fun t ↦ ?_).compl
      exact TauCeti.Probability.blockSigma_le (Set.Iio t) (fun k _ ↦ measurable_pi_apply k) _
        (measurableSet_mercCycleLenWT_eq hm p hllr t)
    | coe t =>
      change MeasurableSet {y | mercCycleLenWT hm p llrFn y = (t : WithTop ℕ)}
      exact TauCeti.Probability.blockSigma_le (Set.Iio t) (fun k _ ↦ measurable_pi_apply k) _
        (measurableSet_mercCycleLenWT_eq hm p hllr t)
  have hpre : mercCycleLenWT hm p llrFn ⁻¹' S = ⋃ a ∈ S, mercCycleLenWT hm p llrFn ⁻¹' {a} := by
    ext y; simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable S) fun a _ ↦ hsingle a

private lemma shift_preimage_measurableSet_blockSigma {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] {s u : ℕ} {B : Set (ExpSample m 𝓧)}
    (hB : MeasurableSet[TauCeti.Probability.blockSigma
      (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio u)] B) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio (s + u))]
      ((fun (ω : ExpSample m 𝓧) (j : ℕ) ↦ ω (s + j)) ⁻¹' B) := by
  rw [TauCeti.Probability.blockSigma_eq_comap_restrict] at hB ⊢
  rcases hB with ⟨C, hC, rfl⟩
  let φ :
      (∀ j : Set.Iio (s + u), ∀ i : Fin m, 𝓧 i) →
        (∀ j : Set.Iio u, ∀ i : Fin m, 𝓧 i) :=
    fun z j ↦ z ⟨s + j.1, by have hj := j.2; simp only [Set.mem_Iio] at *; omega⟩
  have hφ : Measurable φ := Measurable.of_eval fun j ↦ measurable_pi_apply _
  exact ⟨φ ⁻¹' C, hφ hC, rfl⟩

private noncomputable def renewalTimeWT {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) :
    ℕ → ExpSample m 𝓧 → WithTop ℕ
  | 0, _ => (0 : ℕ)
  | r + 1, ω =>
    match renewalTimeWT hm p llrFn r ω with
    | ⊤ => ⊤
    | some t => (t : WithTop ℕ) + mercCycleLenWT hm p llrFn (fun j ↦ ω (t + j))

private noncomputable def renewalShiftWT {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (r : ℕ)
    (ω : ExpSample m 𝓧) : ExpSample m 𝓧 :=
  fun j ↦ ω ((renewalTimeWT hm p llrFn r ω).untopD 0 + j)

private lemma renewalShiftWT_eq {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (r : ℕ) (ω : ExpSample m 𝓧) :
    renewalShiftWT hm p llrFn r ω =
      fun j ↦ ω ((renewalTimeWT hm p llrFn r ω).untopD 0 + j) :=
  rfl

private lemma renewalTimeWT_zero {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (ω : ExpSample m 𝓧) :
    renewalTimeWT hm p llrFn 0 ω = ((0 : ℕ) : WithTop ℕ) := rfl

private lemma renewalTimeWT_succ_of_top {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {r : ℕ} {ω : ExpSample m 𝓧}
    (h : renewalTimeWT hm p llrFn r ω = ⊤) :
    renewalTimeWT hm p llrFn (r + 1) ω = ⊤ := by
  rw [renewalTimeWT, h]

private lemma renewalTimeWT_succ_of_coe {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {r t : ℕ} {ω : ExpSample m 𝓧}
    (h : renewalTimeWT hm p llrFn r ω = (t : WithTop ℕ)) :
    renewalTimeWT hm p llrFn (r + 1) ω =
      (t : WithTop ℕ) + mercCycleLenWT hm p llrFn (fun j ↦ ω (t + j)) := by
  rw [renewalTimeWT, h]
  rfl

private theorem renewalTimeWT_add_le {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (r : ℕ) :
    ∀ (d : ℕ) (ω : ExpSample m 𝓧),
      renewalTimeWT hm p llrFn r ω + (d : WithTop ℕ) ≤ renewalTimeWT hm p llrFn (r + d) ω
  | 0, ω => by simp
  | d + 1, ω => by
    have ih := renewalTimeWT_add_le hm p llrFn r d ω
    have hadd : r + (d + 1) = (r + d) + 1 := by omega
    rw [hadd]
    cases hr : renewalTimeWT hm p llrFn (r + d) ω with
    | top =>
      rw [renewalTimeWT_succ_of_top hm p llrFn hr]
      exact le_top
    | coe t =>
      rw [renewalTimeWT_succ_of_coe hm p llrFn hr]
      have h1 := one_le_mercCycleLenWT hm p llrFn (fun j ↦ ω (t + j))
      have hcast : ((d + 1 : ℕ) : WithTop ℕ) = (d : WithTop ℕ) + (1 : WithTop ℕ) := by
        norm_cast
      rw [hcast, ← add_assoc]
      rw [hr] at ih
      exact add_le_add ih h1

private theorem le_renewalTimeWT {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (r : ℕ) (ω : ExpSample m 𝓧) :
    (r : WithTop ℕ) ≤ renewalTimeWT hm p llrFn r ω := by
  simpa [renewalTimeWT_zero] using renewalTimeWT_add_le hm p llrFn 0 r ω

private lemma measurableSet_renewalTimeWT_eq {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) :
    ∀ (r t : ℕ),
      MeasurableSet[TauCeti.Probability.blockSigma
          (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio t)]
        {ω | renewalTimeWT hm p llrFn r ω = (t : WithTop ℕ)}
  | 0, t => by
    by_cases ht : t = 0
    · subst ht
      have huniv :
          {ω : ExpSample m 𝓧 | renewalTimeWT hm p llrFn 0 ω = ((0 : ℕ) : WithTop ℕ)} =
            Set.univ := by
        ext ω; simp [renewalTimeWT_zero]
      rw [huniv]; exact MeasurableSet.univ
    · have hemp :
          {ω : ExpSample m 𝓧 | renewalTimeWT hm p llrFn 0 ω = (t : WithTop ℕ)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, renewalTimeWT_zero]
        exact_mod_cast Ne.symm ht
      rw [hemp]; exact @MeasurableSet.empty _ (TauCeti.Probability.blockSigma _ _)
  | r + 1, t => by
    let X : ℕ → ExpSample m 𝓧 → (∀ i : Fin m, 𝓧 i) := fun k ω ↦ ω k
    have heq :
        {ω | renewalTimeWT hm p llrFn (r + 1) ω = (t : WithTop ℕ)} =
          ⋃ s ∈ Finset.range (t + 1),
            {ω | renewalTimeWT hm p llrFn r ω = (s : WithTop ℕ)} ∩
              ((fun (ω : ExpSample m 𝓧) (j : ℕ) ↦ ω (s + j)) ⁻¹'
                {y | mercCycleLenWT hm p llrFn y = ((t - s : ℕ) : WithTop ℕ)}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range,
        Set.mem_preimage]
      refine ⟨fun h ↦ ?_, fun ⟨s, hst, hs, hlen⟩ ↦ ?_⟩
      · cases hr : renewalTimeWT hm p llrFn r ω with
        | top =>
          rw [renewalTimeWT_succ_of_top hm p llrFn hr] at h
          exact absurd h (WithTop.top_ne_coe)
        | coe s =>
          rw [renewalTimeWT_succ_of_coe hm p llrFn hr] at h
          cases hu : mercCycleLenWT hm p llrFn (fun j ↦ ω (s + j)) with
          | top =>
            rw [hu, WithTop.add_top] at h
            exact absurd h (WithTop.top_ne_coe)
          | coe u =>
            rw [hu] at h
            have hsu_coe : ((s + u : ℕ) : WithTop ℕ) = (t : WithTop ℕ) := by
              simpa [Nat.cast_add] using h
            have hsu : s + u = t := WithTop.coe_eq_coe.mp hsu_coe
            refine ⟨s, by omega, rfl, ?_⟩
            have hu_eq : u = t - s := by omega
            subst hu_eq; exact hu
      · rw [renewalTimeWT_succ_of_coe hm p llrFn hs, hlen]
        have hst' : s ≤ t := Nat.lt_succ_iff.mp hst
        have hsum : ((s + (t - s) : ℕ) : WithTop ℕ) = (t : WithTop ℕ) := by
          rw [Nat.add_sub_of_le hst']
        simpa [Nat.cast_add] using hsum
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun s hs ↦ ?_
    have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hleft :
        MeasurableSet[TauCeti.Probability.blockSigma X (Set.Iio t)]
          {ω | renewalTimeWT hm p llrFn r ω = (s : WithTop ℕ)} :=
      TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio hst) _
        (measurableSet_renewalTimeWT_eq hm p hllr r s)
    have hright_raw :=
      shift_preimage_measurableSet_blockSigma (s := s)
        (measurableSet_mercCycleLenWT_eq hm p hllr (t - s))
    have hst_eq : s + (t - s) = t := Nat.add_sub_of_le hst
    rw [hst_eq] at hright_raw
    exact hleft.inter hright_raw

private lemma measurableSet_renewalTimeWT_eq_top {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) (r : ℕ) :
    MeasurableSet {ω : ExpSample m 𝓧 | renewalTimeWT hm p llrFn r ω = ⊤} := by
  have heq :
      {ω : ExpSample m 𝓧 | renewalTimeWT hm p llrFn r ω = ⊤} =
        (⋃ t : ℕ, {ω | renewalTimeWT hm p llrFn r ω = (t : WithTop ℕ)})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
    cases renewalTimeWT hm p llrFn r ω with
    | top => simp
    | coe t => simp
  rw [heq]
  refine (MeasurableSet.iUnion fun t ↦ ?_).compl
  exact TauCeti.Probability.blockSigma_le (Set.Iio t) (fun k _ ↦ measurable_pi_apply k) _
    (measurableSet_renewalTimeWT_eq hm p hllr r t)

@[instance_reducible]
private def preRenewalSigma {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) (r : ℕ) :
    MeasurableSpace (ExpSample m 𝓧) where
  MeasurableSet' E :=
    MeasurableSet E ∧
      ∀ t : ℕ,
        MeasurableSet[TauCeti.Probability.blockSigma
            (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio t)]
          (E ∩ {ω | renewalTimeWT hm p llrFn r ω = (t : WithTop ℕ)})
  measurableSet_empty := ⟨MeasurableSet.empty, fun t ↦ by simp⟩
  measurableSet_compl E hE := by
    refine ⟨hE.1.compl, fun t ↦ ?_⟩
    have heq :
        Eᶜ ∩ {ω | renewalTimeWT hm p llrFn r ω = (t : WithTop ℕ)} =
          {ω | renewalTimeWT hm p llrFn r ω = (t : WithTop ℕ)} \
            (E ∩ {ω | renewalTimeWT hm p llrFn r ω = (t : WithTop ℕ)}) := by
      ext ω; simp; tauto
    rw [heq]
    exact (measurableSet_renewalTimeWT_eq hm p hllr r t).diff (hE.2 t)
  measurableSet_iUnion f hf := by
    refine ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, fun t ↦ ?_⟩
    rw [Set.iUnion_inter]
    exact MeasurableSet.iUnion fun n ↦ (hf n).2 t

private lemma measurable_renewalShiftWT {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) (r : ℕ) :
    Measurable (renewalShiftWT hm p llrFn r) := by
  refine Measurable.of_eval fun j S hS ↦ ?_
  have heq :
      (fun ω : ExpSample m 𝓧 ↦ renewalShiftWT hm p llrFn r ω j) ⁻¹' S =
        ({ω | renewalTimeWT hm p llrFn r ω = ⊤} ∩ ((fun ω ↦ ω j) ⁻¹' S)) ∪
          ⋃ t : ℕ,
            {ω | renewalTimeWT hm p llrFn r ω = (t : WithTop ℕ)} ∩
              ((fun ω ↦ ω (t + j)) ⁻¹' S) := by
    ext ω
    simp only [renewalShiftWT_eq, Set.mem_preimage, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, ?_⟩
    · cases hr : renewalTimeWT hm p llrFn r ω with
      | top => exact Or.inl ⟨rfl, by simpa [hr, WithTop.untopD_top] using h⟩
      | coe t => exact Or.inr ⟨t, rfl, by simpa [hr, withTop_untopD_natCast] using h⟩
    · rintro (⟨htop, h⟩ | ⟨t, hcoe, h⟩)
      · simpa [htop, WithTop.untopD_top] using h
      · simpa [hcoe, withTop_untopD_natCast] using h
  rw [heq]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun t ↦ ?_)
  · exact (measurableSet_renewalTimeWT_eq_top hm p hllr r).inter ((measurable_pi_apply j) hS)
  · exact (TauCeti.Probability.blockSigma_le (Set.Iio t) (fun k _ ↦ measurable_pi_apply k) _
      (measurableSet_renewalTimeWT_eq hm p hllr r t)).inter ((measurable_pi_apply (t + j)) hS)

private lemma preLaw_renewalTimeWT_eq_top {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (F : ∀ i : Fin m, Measure (𝓧 i))
    [∀ i, IsProbabilityMeasure (F i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i))
    (hfin : ∀ᵐ y ∂(preLaw F), mercCycleLenWT hm p llrFn y ≠ ⊤) :
    ∀ r : ℕ, (preLaw F) {ω | renewalTimeWT hm p llrFn r ω = ⊤} = 0
  | 0 => by
    have hemp : {ω : ExpSample m 𝓧 | renewalTimeWT hm p llrFn 0 ω = ⊤} = ∅ := by
      ext ω; simp [renewalTimeWT_zero]
    rw [hemp, measure_empty]
  | r + 1 => by
    have ih := preLaw_renewalTimeWT_eq_top F hm p hllr hfin r
    have hsub :
        {ω : ExpSample m 𝓧 | renewalTimeWT hm p llrFn (r + 1) ω = ⊤} ⊆
          {ω | renewalTimeWT hm p llrFn r ω = ⊤} ∪
            ⋃ t : ℕ,
              (fun (ω : ExpSample m 𝓧) (j : ℕ) ↦ ω (t + j)) ⁻¹'
                {y | mercCycleLenWT hm p llrFn y = ⊤} := by
      intro ω hω
      change renewalTimeWT hm p llrFn (r + 1) ω = ⊤ at hω
      cases hr : renewalTimeWT hm p llrFn r ω with
      | top => exact Or.inl hr
      | coe t =>
        rw [renewalTimeWT_succ_of_coe hm p llrFn hr] at hω
        right
        refine Set.mem_iUnion.mpr ⟨t, ?_⟩
        change mercCycleLenWT hm p llrFn (fun j ↦ ω (t + j)) = ⊤
        cases hlen : mercCycleLenWT hm p llrFn (fun j ↦ ω (t + j)) with
        | top => rfl
        | coe u => rw [hlen] at hω; simp at hω
    refine measure_mono_null hsub (measure_union_null ih (measure_iUnion_null fun t ↦ ?_))
    have hmeas_top : MeasurableSet {y : ExpSample m 𝓧 | mercCycleLenWT hm p llrFn y = ⊤} :=
      (measurable_mercCycleLenWT hm p hllr) (measurableSet_singleton ⊤)
    have hshift_meas : Measurable (fun (ω : ExpSample m 𝓧) (j : ℕ) ↦ ω (t + j)) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply (t + j)
    have hmap_shift :
        (preLaw F).map (fun (ω : ExpSample m 𝓧) (j : ℕ) ↦ ω (t + j)) = preLaw F := by
      rw [preLaw_def, Measure.map_infinitePi_infinitePi_of_inj (add_right_injective t)]
    have hnull : (preLaw F) {y | mercCycleLenWT hm p llrFn y = ⊤} = 0 := by
      simpa [ae_iff] using hfin
    rw [← Measure.map_apply hshift_meas hmeas_top, hmap_shift, hnull]

private lemma indep_preRenewalSigma_renewalShiftWT {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (F : ∀ i : Fin m, Measure (𝓧 i))
    [∀ i, IsProbabilityMeasure (F i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) (r : ℕ)
    (hfin : ∀ᵐ y ∂(preLaw F), mercCycleLenWT hm p llrFn y ≠ ⊤) :
    Indep (preRenewalSigma hm p hllr r)
        (MeasurableSpace.comap (renewalShiftWT hm p llrFn r) inferInstance) (preLaw F) ∧
      (preLaw F).map (renewalShiftWT hm p llrFn r) = preLaw F := by
  let X : ℕ → ExpSample m 𝓧 → (∀ i : Fin m, 𝓧 i) := fun k ω ↦ ω k
  have hnull_r : (preLaw F) {ω | renewalTimeWT hm p llrFn r ω = ⊤} = 0 :=
    preLaw_renewalTimeWT_eq_top F hm p hllr hfin r
  have hprod :
      ∀ (E B : Set (ExpSample m 𝓧)),
        MeasurableSet[preRenewalSigma hm p hllr r] E → MeasurableSet B →
          (preLaw F) (E ∩ renewalShiftWT hm p llrFn r ⁻¹' B) = (preLaw F) E * (preLaw F) B := by
    intro E B hE hB
    let Etop : Set (ExpSample m 𝓧) :=
      (E ∩ {ω | renewalTimeWT hm p llrFn r ω = ⊤}) ∩ renewalShiftWT hm p llrFn r ⁻¹' B
    let EB : ℕ → Set (ExpSample m 𝓧) := fun t ↦
      (E ∩ {ω | renewalTimeWT hm p llrFn r ω = (t : WithTop ℕ)}) ∩
        ((fun (ω : ExpSample m 𝓧) (j : ℕ) ↦ ω (t + j)) ⁻¹' B)
    let Et : ℕ → Set (ExpSample m 𝓧) := fun t ↦
      E ∩ {ω | renewalTimeWT hm p llrFn r ω = (t : WithTop ℕ)}
    have hsplit_EB :
        E ∩ renewalShiftWT hm p llrFn r ⁻¹' B = Etop ∪ ⋃ t : ℕ, EB t := by
      ext ω
      simp only [Etop, EB, renewalShiftWT_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hEω, hBω⟩ ↦ ?_, ?_⟩
      · cases hr : renewalTimeWT hm p llrFn r ω with
        | top => exact Or.inl ⟨⟨hEω, rfl⟩, by rw [hr] at hBω; exact hBω⟩
        | coe t => exact Or.inr ⟨t, ⟨hEω, rfl⟩, by simpa [hr, withTop_untopD_natCast] using hBω⟩
      · rintro (⟨⟨hEω, _⟩, hBω⟩ | ⟨t, ⟨hEω, hr⟩, hBω⟩)
        · exact ⟨hEω, hBω⟩
        · exact ⟨hEω, by simpa [hr, withTop_untopD_natCast] using hBω⟩
    have hsplit_E :
        E = (E ∩ {ω | renewalTimeWT hm p llrFn r ω = ⊤}) ∪ ⋃ t : ℕ, Et t := by
      ext ω
      simp only [Et, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun hEω ↦ ?_, ?_⟩
      · cases hr : renewalTimeWT hm p llrFn r ω with
        | top => exact Or.inl ⟨hEω, rfl⟩
        | coe t => exact Or.inr ⟨t, hEω, rfl⟩
      · rintro (⟨hEω, _⟩ | ⟨t, hEω, _⟩) <;> exact hEω
    have hdisj_EB : Pairwise fun t₁ t₂ ↦ Disjoint (EB t₁) (EB t₂) := by
      intro t₁ t₂ hne; rw [Set.disjoint_left]
      rintro ω ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩
      exact hne (WithTop.coe_eq_coe.mp (h1.symm.trans h2))
    have hdisj_Et : Pairwise fun t₁ t₂ ↦ Disjoint (Et t₁) (Et t₂) := by
      intro t₁ t₂ hne; rw [Set.disjoint_left]
      rintro ω ⟨_, h1⟩ ⟨_, h2⟩
      exact hne (WithTop.coe_eq_coe.mp (h1.symm.trans h2))
    have hmeas_Et : ∀ t : ℕ, MeasurableSet (Et t) := fun t ↦
      TauCeti.Probability.blockSigma_le (Set.Iio t) (fun k _ ↦ measurable_pi_apply k) _
        (hE.2 t)
    have hmeas_EB : ∀ t : ℕ, MeasurableSet (EB t) := fun t ↦
      (hmeas_Et t).inter ((Measurable.of_eval fun j ↦ measurable_pi_apply (t + j)) hB)
    have hdisj_Etop : Disjoint Etop (⋃ t : ℕ, EB t) := by
      rw [Set.disjoint_left]; rintro ω ⟨⟨_, htop⟩, _⟩ hU
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hU
      have hcoe : renewalTimeWT hm p llrFn r ω = (t : WithTop ℕ) := ht.1.2
      exact WithTop.top_ne_coe (htop.symm.trans hcoe)
    have hdisj_Et_top :
        Disjoint (E ∩ {ω | renewalTimeWT hm p llrFn r ω = ⊤}) (⋃ t : ℕ, Et t) := by
      rw [Set.disjoint_left]; rintro ω ⟨_, htop⟩ hU
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hU
      exact WithTop.top_ne_coe (htop.symm.trans ht.2)
    have hmeas_Etop : MeasurableSet Etop :=
      (hE.1.inter (measurableSet_renewalTimeWT_eq_top hm p hllr r)).inter
        (measurable_renewalShiftWT hm p hllr r hB)
    have hmeas_Etop0 : MeasurableSet (E ∩ {ω | renewalTimeWT hm p llrFn r ω = ⊤}) :=
      hE.1.inter (measurableSet_renewalTimeWT_eq_top hm p hllr r)
    have hnull_Etop : (preLaw F) Etop = 0 :=
      measure_mono_null (fun _ hx ↦ hx.1.2) hnull_r
    have hnull_Etop0 : (preLaw F) (E ∩ {ω | renewalTimeWT hm p llrFn r ω = ⊤}) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hnull_r
    have hind_t :
        ∀ t : ℕ, (preLaw F) (EB t) = (preLaw F) (Et t) * (preLaw F) B := by
      intro t; have hi : iIndepFun X (preLaw F) := by
        rw [preLaw_def]
        exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ preStepMeasure F)
      have hdisj_I : Disjoint (Set.Iio t) (Set.Ici t) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (Set.mem_Ici.mp h2) (Set.mem_Iio.mp h1)
      have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
        hi (fun k ↦ measurable_pi_apply k) hdisj_I
      have hB_Ici :
          MeasurableSet[TauCeti.Probability.blockSigma X (Set.Ici t)]
            ((fun (ω : ExpSample m 𝓧) (j : ℕ) ↦ ω (t + j)) ⁻¹' B) := by
        have hle :
            MeasurableSpace.comap (fun (ω : ExpSample m 𝓧) (j : ℕ) ↦ ω (t + j)) inferInstance ≤
              TauCeti.Probability.blockSigma X (Set.Ici t) := by
          rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
          refine iSup_le fun j ↦ ?_
          rw [MeasurableSpace.comap_comp]
          exact (TauCeti.Probability.measurable_blockSigma_of_mem
            (Z := X) (Set.mem_Ici.mpr (Nat.le_add_right t j))).comap_le
        exact hle _ ⟨B, hB, rfl⟩
      have hind_eq := ((ProbabilityTheory.Indep_iff _ _ _).mp hind) _ _ (hE.2 t) hB_Ici
      have hmap_shift :
          (preLaw F) ((fun (ω : ExpSample m 𝓧) (j : ℕ) ↦ ω (t + j)) ⁻¹' B) = (preLaw F) B := by
        rw [← Measure.map_apply (Measurable.of_eval fun j ↦ measurable_pi_apply (t + j)) hB,
          preLaw_def, Measure.map_infinitePi_infinitePi_of_inj (add_right_injective t)]
      rw [← hmap_shift]; exact hind_eq
    rw [hsplit_EB, measure_union hdisj_Etop (MeasurableSet.iUnion hmeas_EB), hnull_Etop, zero_add,
      measure_iUnion hdisj_EB hmeas_EB]
    simp_rw [hind_t]
    rw [ENNReal.tsum_mul_right, ← measure_iUnion hdisj_Et hmeas_Et]
    have hE_eq : (preLaw F) E = (preLaw F) (⋃ t : ℕ, Et t) := by
      conv_lhs => rw [hsplit_E]
      rw [measure_union hdisj_Et_top (MeasurableSet.iUnion hmeas_Et), hnull_Etop0, zero_add]
    rw [← hE_eq]
  have huniv : MeasurableSet[preRenewalSigma hm p hllr r] Set.univ :=
    @MeasurableSet.univ _ (preRenewalSigma hm p hllr r)
  have hmap_B :
      ∀ B : Set (ExpSample m 𝓧), MeasurableSet B →
        (preLaw F) (renewalShiftWT hm p llrFn r ⁻¹' B) = (preLaw F) B := by
    intro B hB
    simpa only [Set.univ_inter, measure_univ, one_mul] using hprod Set.univ B huniv hB
  refine ⟨?_, ?_⟩
  · rw [ProbabilityTheory.Indep_iff]
    rintro E _ hE ⟨B, hB, rfl⟩
    rw [hmap_B B hB]
    exact hprod E B hE hB
  · ext B hB
    rw [Measure.map_apply (measurable_renewalShiftWT hm p hllr r) hB, hmap_B B hB]

private def IsCycleStoppedFunctional {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (g : ExpSample m 𝓧 → ℝ) : Prop :=
  Measurable g ∧
    ∀ (u : ℕ) (B : Set ℝ), MeasurableSet B →
      MeasurableSet[TauCeti.Probability.blockSigma
          (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio u)]
        ({y | mercCycleLenWT hm p llrFn y = (u : WithTop ℕ)} ∩ (g ⁻¹' B))

private lemma measurable_of_isCycleStoppedFunctional {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] {hm : 2 ≤ m} {p : MERCUSUMParams m}
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} {g : ExpSample m 𝓧 → ℝ}
    (hg : IsCycleStoppedFunctional hm p llrFn g) : Measurable g :=
  hg.1

private lemma measurable_preRenewalSigma_of_lt {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] {hm : 2 ≤ m} {p : MERCUSUMParams m}
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i))
    {g : ExpSample m 𝓧 → ℝ} (hg : IsCycleStoppedFunctional hm p llrFn g)
    {k r : ℕ} (hkr : k < r) :
    Measurable[preRenewalSigma hm p hllr r]
      (fun ω : ExpSample m 𝓧 ↦ g (renewalShiftWT hm p llrFn k ω)) := by
  let X : ℕ → ExpSample m 𝓧 → (∀ i : Fin m, 𝓧 i) := fun j ω ↦ ω j
  intro B hB
  refine ⟨(hg.1.comp (measurable_renewalShiftWT hm p hllr k)) hB, fun t ↦ ?_⟩
  have heq :
      ((fun ω : ExpSample m 𝓧 ↦ g (renewalShiftWT hm p llrFn k ω)) ⁻¹' B) ∩
        {ω | renewalTimeWT hm p llrFn r ω = (t : WithTop ℕ)} =
      (⋃ s ∈ Finset.range (t + 1), ⋃ u ∈ Finset.range (t + 1 - s),
        {ω | renewalTimeWT hm p llrFn k ω = (s : WithTop ℕ)} ∩
          ((fun (ω : ExpSample m 𝓧) (j : ℕ) ↦ ω (s + j)) ⁻¹'
            ({y | mercCycleLenWT hm p llrFn y = (u : WithTop ℕ)} ∩ (g ⁻¹' B)))) ∩
        {ω | renewalTimeWT hm p llrFn r ω = (t : WithTop ℕ)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      Set.mem_iUnion, Finset.mem_range]
    refine ⟨fun ⟨hBω, hr⟩ ↦ ?_, ?_⟩
    · have hk1_le : renewalTimeWT hm p llrFn (k + 1) ω ≤ (t : WithTop ℕ) := by
        obtain ⟨d, rfl⟩ : ∃ d : ℕ, r = (k + 1) + d := ⟨r - (k + 1), by omega⟩
        have h1 := renewalTimeWT_add_le hm p llrFn (k + 1) d ω
        have h0 :
            renewalTimeWT hm p llrFn (k + 1) ω ≤
              renewalTimeWT hm p llrFn (k + 1) ω + (d : WithTop ℕ) := le_self_add
        exact h0.trans (h1.trans hr.le)
      cases hk_eq : renewalTimeWT hm p llrFn k ω with
      | top =>
        rw [renewalTimeWT_succ_of_top hm p llrFn hk_eq] at hk1_le
        exact absurd (top_le_iff.mp hk1_le) WithTop.coe_ne_top
      | coe s =>
        rw [renewalTimeWT_succ_of_coe hm p llrFn hk_eq] at hk1_le
        cases hu_eq : mercCycleLenWT hm p llrFn (fun j ↦ ω (s + j)) with
        | top =>
          rw [hu_eq, WithTop.add_top] at hk1_le
          exact absurd (top_le_iff.mp hk1_le) WithTop.coe_ne_top
        | coe u =>
          rw [hu_eq] at hk1_le
          have hsu_coe : ((s + u : ℕ) : WithTop ℕ) ≤ (t : WithTop ℕ) := by
            simpa [Nat.cast_add] using hk1_le
          have hsu : s + u ≤ t := WithTop.coe_le_coe.mp hsu_coe
          have hshift_eq : renewalShiftWT hm p llrFn k ω = fun j ↦ ω (s + j) := by
            rw [renewalShiftWT_eq, hk_eq, WithTop.untopD_coe]
          refine ⟨⟨s, by omega, u, by omega, rfl, hu_eq, ?_⟩, hr⟩
          rwa [← hshift_eq]
    · rintro ⟨⟨s, _, u, _, hs, _, hBω⟩, hr⟩
      have hshift_eq : renewalShiftWT hm p llrFn k ω = fun j ↦ ω (s + j) := by
        rw [renewalShiftWT_eq, hs, withTop_untopD_natCast]
      exact ⟨by rwa [hshift_eq], hr⟩
  rw [heq]
  refine MeasurableSet.inter ?_ (measurableSet_renewalTimeWT_eq hm p hllr r t)
  refine Finset.measurableSet_biUnion _ fun s hs ↦ Finset.measurableSet_biUnion _ fun u hu ↦ ?_
  have hst : s < t + 1 := Finset.mem_range.mp hs
  have hut : u < t + 1 - s := Finset.mem_range.mp hu
  have hsu : s + u ≤ t := by omega
  have hleft :
      MeasurableSet[TauCeti.Probability.blockSigma X (Set.Iio t)]
        {ω | renewalTimeWT hm p llrFn k ω = (s : WithTop ℕ)} :=
    TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio (by omega : s ≤ t)) _
      (measurableSet_renewalTimeWT_eq hm p hllr k s)
  have hright_raw := shift_preimage_measurableSet_blockSigma (s := s) (hg.2 u B hB)
  have hright :
      MeasurableSet[TauCeti.Probability.blockSigma X (Set.Iio t)]
        ((fun (ω : ExpSample m 𝓧) (j : ℕ) ↦ ω (s + j)) ⁻¹'
          ({y | mercCycleLenWT hm p llrFn y = (u : WithTop ℕ)} ∩ (g ⁻¹' B))) :=
    TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio hsu) _ hright_raw
  exact hleft.inter hright

private lemma iid_of_isCycleStoppedFunctional {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (F : ∀ i : Fin m, Measure (𝓧 i))
    [∀ i, IsProbabilityMeasure (F i)] {hm : 2 ≤ m} {p : MERCUSUMParams m}
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i))
    (hfin : ∀ᵐ y ∂(preLaw F), mercCycleLenWT hm p llrFn y ≠ ⊤)
    {g : ExpSample m 𝓧 → ℝ} (hg : IsCycleStoppedFunctional hm p llrFn g) :
    Pairwise (fun r₁ r₂ ↦
        (fun ω ↦ g (renewalShiftWT hm p llrFn r₁ ω)) ⟂ᵢ[preLaw F]
          (fun ω ↦ g (renewalShiftWT hm p llrFn r₂ ω))) ∧
      (∀ r : ℕ,
        IdentDistrib (fun ω ↦ g (renewalShiftWT hm p llrFn r ω)) g (preLaw F) (preLaw F)) := by
  have hg_meas : Measurable g := measurable_of_isCycleStoppedFunctional hg
  refine ⟨?_, fun r ↦ ?_⟩
  · intro r₁ r₂ hne
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    rcases indep_preRenewalSigma_renewalShiftWT F hm p hllr r₂ hfin with ⟨hind, _⟩
    have hm1 := measurable_preRenewalSigma_of_lt hllr hg hlt
    have hm2 :
        Measurable[MeasurableSpace.comap (renewalShiftWT hm p llrFn r₂) inferInstance]
          (fun ω ↦ g (renewalShiftWT hm p llrFn r₂ ω)) :=
      hg_meas.comp (Measurable.of_comap_le le_rfl)
    refine ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht ↦ ?_
    exact ((ProbabilityTheory.Indep_iff _ _ _).mp hind) _ _ (hm1 hs) (hm2 ht)
  · rcases indep_preRenewalSigma_renewalShiftWT F hm p hllr r hfin with ⟨_, hmap⟩
    exact {
      aemeasurable_fst := (hg_meas.comp (measurable_renewalShiftWT hm p hllr r)).aemeasurable
      aemeasurable_snd := hg_meas.aemeasurable
      map_eq := by
        change (preLaw F).map (g ∘ renewalShiftWT hm p llrFn r) = (preLaw F).map g
        rw [← Measure.map_map hg_meas (measurable_renewalShiftWT hm p hllr r), hmap]
    }

private lemma isCycleStoppedFunctional_cycleLen {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) :
    IsCycleStoppedFunctional hm p llrFn
      (fun y ↦ (((mercCycleLenWT hm p llrFn y).untopD 0 : ℕ) : ℝ)) := by
  refine ⟨?_, ?_⟩
  · exact (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopD 0 : ℕ) : ℝ))).comp
      (measurable_mercCycleLenWT hm p hllr)
  · intro u B _
    by_cases huB : (u : ℝ) ∈ B
    · have heq :
          {y | mercCycleLenWT hm p llrFn y = (u : WithTop ℕ)} ∩
            ((fun y ↦ (((mercCycleLenWT hm p llrFn y).untopD 0 : ℕ) : ℝ)) ⁻¹' B) =
            {y | mercCycleLenWT hm p llrFn y = (u : WithTop ℕ)} := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        simpa [h, withTop_untopD_natCast] using huB
      rw [heq]; exact measurableSet_mercCycleLenWT_eq hm p hllr u
    · have hemp :
          {y | mercCycleLenWT hm p llrFn y = (u : WithTop ℕ)} ∩
            ((fun y ↦ (((mercCycleLenWT hm p llrFn y).untopD 0 : ℕ) : ℝ)) ⁻¹' B) = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨hu, hB⟩
        rw [hu, withTop_untopD_natCast] at hB
        exact huB hB
      rw [hemp]; exact @MeasurableSet.empty _ (TauCeti.Probability.blockSigma _ _)

private lemma isCycleStoppedFunctional_actCount {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) (i : Fin m) :
    IsCycleStoppedFunctional hm p llrFn
      (fun y ↦
        ∑ j ∈ Finset.range ((mercCycleLenWT hm p llrFn y).untopD 0),
          (if mercAct hm p llrFn j y = some i then (1 : ℝ) else 0)) := by
  let g : ExpSample m 𝓧 → ℝ := fun y ↦
    ∑ j ∈ Finset.range ((mercCycleLenWT hm p llrFn y).untopD 0),
      (if mercAct hm p llrFn j y = some i then (1 : ℝ) else 0)
  have hblock :
      ∀ (u : ℕ) (B : Set ℝ), MeasurableSet B →
        MeasurableSet[TauCeti.Probability.blockSigma
            (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio u)]
          ({y | mercCycleLenWT hm p llrFn y = (u : WithTop ℕ)} ∩ (g ⁻¹' B)) := by
    intro u B hB
    let ℳ :=
      TauCeti.Probability.blockSigma (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio u)
    let sumU : ExpSample m 𝓧 → ℝ :=
      fun y ↦ ∑ j ∈ Finset.range u, (if mercAct hm p llrFn j y = some i then (1 : ℝ) else 0)
    have heq :
        {y | mercCycleLenWT hm p llrFn y = (u : WithTop ℕ)} ∩ (g ⁻¹' B) =
          {y | mercCycleLenWT hm p llrFn y = (u : WithTop ℕ)} ∩ (sumU ⁻¹' B) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, g, sumU]
      exact ⟨fun ⟨hu, h⟩ ↦ ⟨hu, by simpa [hu, withTop_untopD_natCast] using h⟩,
        fun ⟨hu, h⟩ ↦ ⟨hu, by simpa [hu, withTop_untopD_natCast] using h⟩⟩
    rw [heq]
    refine (measurableSet_mercCycleLenWT_eq hm p hllr u).inter ?_
    have hsumU : Measurable[ℳ] sumU := by
      refine Finset.measurable_sum _ fun j hj ↦ ?_
      have hju : j ≤ u := (Finset.mem_range.mp hj).le
      have hj_m : Measurable[ℳ] (mercAct hm p llrFn j) :=
        (measurable_mercAct hm p hllr j).mono
          ((infoFiltrationSeq_mercAct_le_blockSigma hm p hllr j).trans
            (TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio hju))) le_rfl
      have hsome_i : MeasurableSet ({some i} : Set (ExpAction m)) := by
        simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
          (measurableSet_singleton i)
      exact Measurable.ite (hj_m hsome_i) measurable_const measurable_const
    exact hsumU hB
  refine ⟨?_, hblock⟩
  intro B hB
  classical
  have htop_meas : MeasurableSet {y : ExpSample m 𝓧 | mercCycleLenWT hm p llrFn y = ⊤} :=
    (measurable_mercCycleLenWT hm p hllr) (measurableSet_singleton ⊤)
  have hpre :
      g ⁻¹' B =
        ({y | mercCycleLenWT hm p llrFn y = ⊤} ∩ (if (0 : ℝ) ∈ B then Set.univ else ∅)) ∪
          ⋃ u : ℕ, {y | mercCycleLenWT hm p llrFn y = (u : WithTop ℕ)} ∩ (g ⁻¹' B) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion]
    refine ⟨fun hBω ↦ ?_, ?_⟩
    · cases hL : mercCycleLenWT hm p llrFn y with
      | top =>
        left
        refine ⟨rfl, ?_⟩
        have hg0 : g y = 0 := by simp [g, hL]
        rw [hg0] at hBω
        simp only [hBω, ↓reduceIte, Set.mem_univ]
      | coe u => exact Or.inr ⟨u, rfl, hBω⟩
    · rintro (⟨htop, h0⟩ | ⟨_, _, hBω⟩)
      · have hg0 : g y = 0 := by simp [g, htop]
        rw [hg0]
        by_cases h0B : (0 : ℝ) ∈ B
        · exact h0B
        · simp only [h0B, ↓reduceIte, Set.mem_empty_iff_false] at h0
      · exact hBω
  rw [hpre]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun u ↦ ?_)
  · refine htop_meas.inter ?_
    split_ifs <;> simp
  · exact TauCeti.Probability.blockSigma_le (Set.Iio u) (fun k _ ↦ measurable_pi_apply k) _
      (hblock u B hB)

private lemma por_le_cycle_ratio {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (F i)]
    (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i))
    (hfin_top :
      ∫⁻ y,
        ENat.toENNReal
          (ProbabilityTheory.firstNegPassage
            (fun j z ↦ llrFn ⟨m - 1, by omega⟩ (z j ⟨m - 1, by omega⟩)) y)
        ∂(preLaw F) < ⊤)
    (i : Fin m) :
    por F (mercPolicy hm p llrFn hllr) i ≤
      (∫ y,
        (∑ j ∈ Finset.range ((mercCycleLenWT hm p llrFn y).untopD 0),
          (if mercAct hm p llrFn j y = some i then (1 : ℝ) else 0)) ∂(preLaw F)) /
      (∫ y, (((mercCycleLenWT hm p llrFn y).untopD 0 : ℕ) : ℝ) ∂(preLaw F)) := by
  let P₀ : Measure (ExpSample m 𝓧) := preLaw F
  let ZTop : ℕ → ExpSample m 𝓧 → ℝ :=
    fun j z ↦ llrFn ⟨m - 1, by omega⟩ (z j ⟨m - 1, by omega⟩)
  let gL : ExpSample m 𝓧 → ℝ := fun y ↦ (((mercCycleLenWT hm p llrFn y).untopD 0 : ℕ) : ℝ)
  let gU : ExpSample m 𝓧 → ℝ := fun y ↦
    ∑ j ∈ Finset.range ((mercCycleLenWT hm p llrFn y).untopD 0),
      (if mercAct hm p llrFn j y = some i then (1 : ℝ) else 0)
  let YL : ℕ → ExpSample m 𝓧 → ℝ := fun r ω ↦ gL (renewalShiftWT hm p llrFn r ω)
  let YU : ℕ → ExpSample m 𝓧 → ℝ := fun r ω ↦ gU (renewalShiftWT hm p llrFn r ω)
  have hZTop_meas : ∀ j : ℕ, Measurable (ZTop j) := fun j ↦
    (hllr ⟨m - 1, by omega⟩).comp
      ((measurable_pi_apply (⟨m - 1, by omega⟩ : Fin m)).comp (measurable_pi_apply j))
  have hτ_meas : Measurable (ProbabilityTheory.firstNegPassage ZTop) :=
    (ProbabilityTheory.isStoppingTime_firstNegPassage
      (ℱ := ProbabilityTheory.prefixFiltration ZTop hZTop_meas)
      fun j ↦ (ProbabilityTheory.measurable_prefixFiltration_succ
        ZTop hZTop_meas j).stronglyMeasurable).measurable'
  have hae_fin : ∀ᵐ y ∂P₀, ProbabilityTheory.firstNegPassage ZTop y ≠ ⊤ := by
    filter_upwards [ae_lt_top
      ((measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ_meas)
      hfin_top.ne] with y hy htop
    exact hy.ne ((congrArg ENat.toENNReal htop).trans ENat.toENNReal_top)
  have hfin : ∀ᵐ y ∂P₀, mercCycleLenWT hm p llrFn y ≠ ⊤ := by
    filter_upwards [hae_fin] with y hy
    exact (mercCycleLenWT_spec_of_firstNegPassage_ne_top hm p llrFn y hy).1
  have huntop_int :
      Integrable (fun y ↦ (((ProbabilityTheory.firstNegPassage ZTop y).untopD 0 : ℕ) : ℝ))
        P₀ := by
    have hm_u :
        Measurable (fun y ↦ (((ProbabilityTheory.firstNegPassage ZTop y).untopD 0 : ℕ) : ℝ)) :=
      (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopD 0 : ℕ) : ℝ))).comp hτ_meas
    refine ⟨hm_u.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).mpr ?_⟩
    have hae_eq :
        (fun y ↦
            ENNReal.ofReal (((ProbabilityTheory.firstNegPassage ZTop y).untopD 0 : ℕ) : ℝ)) =ᵐ[P₀]
          fun y ↦ ENat.toENNReal (ProbabilityTheory.firstNegPassage ZTop y) := by
      filter_upwards [hae_fin] with y hy
      cases hτ : ProbabilityTheory.firstNegPassage ZTop y with
      | top => exact absurd hτ hy
      | coe k =>
        rw [WithTop.untopD_coe]
        exact (ENNReal.ofReal_natCast k).trans (ENat.toENNReal_coe k).symm
    rw [lintegral_congr_ae hae_eq]
    exact hfin_top
  have hgL_meas : Measurable gL :=
    measurable_of_isCycleStoppedFunctional (isCycleStoppedFunctional_cycleLen hm p hllr)
  have hgU_meas : Measurable gU :=
    measurable_of_isCycleStoppedFunctional (isCycleStoppedFunctional_actCount hm p hllr i)
  have hgL_int : Integrable gL P₀ := by
    refine (huntop_int.add (integrable_const (sojournBound p.N (m - 1) : ℝ))).mono'
      hgL_meas.aestronglyMeasurable ?_
    filter_upwards [hae_fin] with y hy
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hle := (mercCycleLenWT_spec_of_firstNegPassage_ne_top hm p llrFn y hy).2.2.2.1
    change (((mercCycleLenWT hm p llrFn y).untopD 0 : ℕ) : ℝ) ≤
      (((ProbabilityTheory.firstNegPassage ZTop y).untopD 0 : ℕ) : ℝ) +
        (sojournBound p.N (m - 1) : ℝ)
    exact_mod_cast hle
  have hgU_int : Integrable gU P₀ := by
    refine hgL_int.mono' hgU_meas.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)]
    calc
      gU y ≤ ∑ _ ∈ Finset.range ((mercCycleLenWT hm p llrFn y).untopD 0), (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = gL y := by simp [gL]
  rcases iid_of_isCycleStoppedFunctional F hllr hfin
      (isCycleStoppedFunctional_cycleLen hm p hllr) with ⟨hYL_ind, hYL_id⟩
  rcases iid_of_isCycleStoppedFunctional F hllr hfin
      (isCycleStoppedFunctional_actCount hm p hllr i) with ⟨hYU_ind, hYU_id⟩
  have hshift0 : ∀ ω : ExpSample m 𝓧, (fun j : ℕ ↦ ω (0 + j)) = ω := fun ω ↦ by
    funext j; simp
  have hYL0_eq : YL 0 = gL := by
    funext ω; change gL (renewalShiftWT hm p llrFn 0 ω) = gL ω
    rw [renewalShiftWT_eq, renewalTimeWT_zero, withTop_untopD_natCast, hshift0]
  have hYU0_eq : YU 0 = gU := by
    funext ω; change gU (renewalShiftWT hm p llrFn 0 ω) = gU ω
    rw [renewalShiftWT_eq, renewalTimeWT_zero, withTop_untopD_natCast, hshift0]
  have hslln_L := ProbabilityTheory.strong_law_ae YL
    (show Integrable (YL 0) P₀ from hYL0_eq ▸ hgL_int) hYL_ind fun r ↦ by
      rw [hYL0_eq]; exact hYL_id r
  have hslln_U := ProbabilityTheory.strong_law_ae YU
    (show Integrable (YU 0) P₀ from hYU0_eq ▸ hgU_int) hYU_ind fun r ↦ by
      rw [hYU0_eq]; exact hYU_id r
  have hae_shift_fin :
      ∀ᵐ ω ∂P₀, ∀ r : ℕ,
        ProbabilityTheory.firstNegPassage ZTop (renewalShiftWT hm p llrFn r ω) ≠ ⊤ := by
    rw [ae_all_iff]; intro r
    rcases indep_preRenewalSigma_renewalShiftWT F hm p hllr r hfin with ⟨_, hmap⟩
    have hnull : P₀ {y | ProbabilityTheory.firstNegPassage ZTop y = ⊤} = 0 := by
      simpa [ae_iff] using hae_fin
    have hmeas_top : MeasurableSet {y | ProbabilityTheory.firstNegPassage ZTop y = ⊤} :=
      hτ_meas (measurableSet_singleton ⊤)
    rw [ae_iff]
    have hpre_eq :
        {ω | ¬ ProbabilityTheory.firstNegPassage ZTop (renewalShiftWT hm p llrFn r ω) ≠ ⊤} =
          renewalShiftWT hm p llrFn r ⁻¹' {y | ProbabilityTheory.firstNegPassage ZTop y = ⊤} := by
      ext ω; simp
    rw [hpre_eq, ← Measure.map_apply (measurable_renewalShiftWT hm p hllr r) hmeas_top, hmap, hnull]
  have hae_renew_fin : ∀ᵐ ω ∂P₀, ∀ r : ℕ, renewalTimeWT hm p llrFn r ω ≠ ⊤ := by
    rw [ae_all_iff]; intro r; rw [ae_iff]
    have heq : {ω : ExpSample m 𝓧 | ¬ renewalTimeWT hm p llrFn r ω ≠ ⊤} =
        {ω | renewalTimeWT hm p llrFn r ω = ⊤} := by ext ω; simp
    exact heq ▸ preLaw_renewalTimeWT_eq_top F hm p hllr hfin r
  let μL : ℝ := ∫ y, gL y ∂P₀
  let μU : ℝ := ∫ y, gU y ∂P₀
  have hμL_ge : 1 ≤ μL := by
    have h1 : ∫ _ : ExpSample m 𝓧, (1 : ℝ) ∂P₀ ≤ ∫ y, gL y ∂P₀ := by
      refine integral_mono_ae (integrable_const 1) hgL_int ?_
      filter_upwards [hae_fin] with y hy
      exact Nat.one_le_cast.mpr (mercCycleLenWT_spec_of_firstNegPassage_ne_top hm p llrFn y hy).2.1
    simpa [μL] using h1
  have hμL_pos : 0 < μL := zero_lt_one.trans_le hμL_ge
  have hμU_nonneg : 0 ≤ μU :=
    integral_nonneg fun y ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  let f : ℕ → ExpSample m 𝓧 → ℝ := fun n ω ↦
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt (mercPolicy hm p llrFn hllr) k i ω
  have hae_lim :
      ∀ᵐ ω ∂P₀, Tendsto (fun n : ℕ ↦ max (f n ω) (μU / μL)) atTop (𝓝 (μU / μL)) := by
    filter_upwards [hslln_L, hslln_U, hae_shift_fin, hae_renew_fin] with
        ω hL_lim hU_lim hfin_all hrenew_fin
    let T : ℕ → ℕ := fun r ↦ (renewalTimeWT hm p llrFn r ω).untopD 0
    have hT_coe : ∀ r : ℕ, renewalTimeWT hm p llrFn r ω = (T r : WithTop ℕ) := by
      intro r
      cases hr : renewalTimeWT hm p llrFn r ω with
      | top => exact absurd hr (hrenew_fin r)
      | coe t => simp [T, hr, withTop_untopD_natCast]
    have hT_succ :
        ∀ r : ℕ,
          T (r + 1) =
            T r + (mercCycleLenWT hm p llrFn (renewalShiftWT hm p llrFn r ω)).untopD 0 := by
      intro r
      have hspec := mercCycleLenWT_spec_of_firstNegPassage_ne_top hm p llrFn
        (renewalShiftWT hm p llrFn r ω) (hfin_all r)
      have hL_ne : mercCycleLenWT hm p llrFn (renewalShiftWT hm p llrFn r ω) ≠ ⊤ := hspec.1
      have hshift_eq : renewalShiftWT hm p llrFn r ω = fun j ↦ ω (T r + j) := rfl
      cases hL : mercCycleLenWT hm p llrFn (renewalShiftWT hm p llrFn r ω) with
      | top => exact absurd hL hL_ne
      | coe L =>
        have hstep := renewalTimeWT_succ_of_coe hm p llrFn (hT_coe r)
        rw [← hshift_eq, hL] at hstep
        have hstep' : renewalTimeWT hm p llrFn (r + 1) ω = ((T r + L : ℕ) : WithTop ℕ) := by
          simpa [Nat.cast_add] using hstep
        rw [hT_coe (r + 1)] at hstep'
        have heq := WithTop.coe_eq_coe.mp hstep'
        simpa [hL, withTop_untopD_natCast] using heq
    have hT_add_le : ∀ r d : ℕ, T r + d ≤ T (r + d) := by
      intro r d; have hle := renewalTimeWT_add_le hm p llrFn r d ω
      rw [hT_coe r, hT_coe (r + d)] at hle
      have hle' : ((T r + d : ℕ) : WithTop ℕ) ≤ (T (r + d) : WithTop ℕ) := by
        simpa [Nat.cast_add] using hle
      exact WithTop.coe_le_coe.mp hle'
    have hle_T : ∀ r : ℕ, r ≤ T r := by
      intro r; have hle := le_renewalTimeWT hm p llrFn r ω
      rw [hT_coe r] at hle
      exact WithTop.coe_le_coe.mp hle
    have hrenew_top :
        ∀ r : ℕ,
          (mercStateSeq hm p llrFn ω (T r)).lvl = m ∧ mercStat hm p llrFn (T r) ω = 0 := by
      intro r
      induction r with
      | zero => simp [T, renewalTimeWT_zero]
      | succ r ih =>
        have hspec := (mercCycleLenWT_spec_of_firstNegPassage_ne_top hm p llrFn
          (renewalShiftWT hm p llrFn r ω) (hfin_all r)).2.2.1
        let L : ℕ := (mercCycleLenWT hm p llrFn (renewalShiftWT hm p llrFn r ω)).untopD 0
        have hspec' := (isTopZeroReturn_iff hm p llrFn (renewalShiftWT hm p llrFn r ω) L).mp hspec
        have hshift := mercStateSeq_shift_topZeroEq hm p llrFn ω ih.1 ih.2 L
        have hshift_eq : (fun j ↦ ω (T r + j)) = renewalShiftWT hm p llrFn r ω := rfl
        rw [hT_succ r]
        refine ⟨?_, ?_⟩
        · rw [topZeroEq_lvl_eq hshift, hshift_eq]; exact hspec'.2.1
        · rw [mercStat_apply, topZeroEq_stat_eq hshift, ← mercStat_apply, hshift_eq]
          exact hspec'.2.2
    have hsum_L : ∀ R : ℕ, ∑ r ∈ Finset.range R, YL r ω = (T R : ℝ) := by
      intro R
      induction R with
      | zero => simp [T, renewalTimeWT_zero]
      | succ R ih => rw [Finset.sum_range_succ, ih, hT_succ R, Nat.cast_add]
    have hsum_U :
        ∀ R : ℕ,
          ∑ r ∈ Finset.range R, YU r ω =
            ∑ k ∈ Finset.range (T R),
              (if mercAct hm p llrFn k ω = some i then (1 : ℝ) else 0) := by
      intro R
      induction R with
      | zero => simp [T, renewalTimeWT_zero]
      | succ R ih =>
        rw [Finset.sum_range_succ, ih, hT_succ R, ← Finset.sum_range_add_sum_Ico _
          (Nat.le_add_right _ _)]
        congr 1; dsimp only [YU, gU]
        refine Finset.sum_bij (fun j _ ↦ T R + j)
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
          (fun j₁ _ j₂ _ heq ↦ by omega)
          (fun k hk ↦ ⟨k - T R, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega), by
            rw [Finset.mem_Ico] at hk; omega⟩)
          (fun j _ ↦ by
            rw [mercAct_shift_of_top_zero hm p llrFn ω (hrenew_top R).1 (hrenew_top R).2 j]; rfl)
    let Ridx : ℕ → ℕ := fun n ↦
      Finset.sup (Finset.filter (fun r ↦ T r ≤ n - 1) (Finset.range (n + 1))) id
    have hR_le : ∀ n : ℕ, T (Ridx n) ≤ n - 1 := by
      intro n
      have h0_mem : 0 ∈ Finset.filter (fun r ↦ T r ≤ n - 1) (Finset.range (n + 1)) := by
        simp [T, renewalTimeWT_zero]
      obtain ⟨r, hr_mem, hr_eq⟩ := Finset.exists_mem_eq_sup _ ⟨0, h0_mem⟩ id
      have hR_eq : Ridx n = r := hr_eq
      exact hR_eq ▸ (Finset.mem_filter.mp hr_mem).2
    have hlt_Rsucc : ∀ n : ℕ, 1 ≤ n → n - 1 < T (Ridx n + 1) := by
      intro n _; by_contra hnot; push Not at hnot
      have hR1_le_n : Ridx n + 1 ≤ n := (hle_T (Ridx n + 1)).trans (hnot.trans (Nat.sub_le n 1))
      have hle_sup : id (Ridx n + 1) ≤ Ridx n := Finset.le_sup
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩)
      simp at hle_sup
    have hR_tendsto : Tendsto Ridx atTop atTop := by
      rw [Filter.tendsto_atTop]; intro M; rw [Filter.eventually_atTop]
      refine ⟨T (M + 1) + 2, fun n hn ↦ ?_⟩
      by_contra hltM; push Not at hltM
      obtain ⟨d, hd⟩ : ∃ d : ℕ, M + 1 = (Ridx n + 1) + d := ⟨(M + 1) - (Ridx n + 1), by omega⟩
      have hmono_T : T (Ridx n + 1) ≤ T (M + 1) :=
        hd ▸ (Nat.le_add_right _ d).trans (hT_add_le (Ridx n + 1) d)
      have hlt1 := hlt_Rsucc n (by omega); omega
    have hL_ratio : Tendsto (fun R : ℕ ↦ (R : ℝ)⁻¹ * (T R : ℝ)) atTop (𝓝 μL) := by
      simp only [smul_eq_mul, hYL0_eq] at hL_lim; simpa only [hsum_L] using hL_lim
    have hU_ratio :
        Tendsto (fun R : ℕ ↦ ((R + 1 : ℕ) : ℝ)⁻¹ * ∑ r ∈ Finset.range (R + 1), YU r ω)
          atTop (𝓝 μU) := by
      simp only [smul_eq_mul, hYU0_eq] at hU_lim
      simpa only [Function.comp_def] using hU_lim.comp (tendsto_add_atTop_nat 1)
    have hscale : Tendsto (fun R : ℕ ↦ ((R + 1 : ℕ) : ℝ) / (R : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun R : ℕ ↦ 1 + (R : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with R hR
      have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
      push_cast; field_simp [hR_pos.ne']
    let Bnd : ℕ → ℝ := fun n ↦ (((Ridx n + 1 : ℕ) : ℝ) / (Ridx n : ℝ)) *
      ((((Ridx n + 1 : ℕ) : ℝ)⁻¹ * ∑ r ∈ Finset.range (Ridx n + 1), YU r ω) /
        ((Ridx n : ℝ)⁻¹ * (T (Ridx n) : ℝ)))
    have hbound_lim : Tendsto Bnd atTop (𝓝 (μU / μL)) := by
      have hlim := (hscale.comp hR_tendsto).mul
        ((hU_ratio.comp hR_tendsto).div (hL_ratio.comp hR_tendsto) hμL_pos.ne')
      rw [one_mul] at hlim
      exact hlim
    have hf_le_bound : ∀ᶠ n : ℕ in atTop, f n ω ≤ Bnd n := by
      filter_upwards [eventually_ge_atTop 1,
          hR_tendsto.eventually (eventually_ge_atTop 1)] with n hn1 hR1
      have hR_pos : (0 : ℝ) < (Ridx n : ℝ) := Nat.cast_pos.mpr hR1
      have hR1_pos : (0 : ℝ) < ((Ridx n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hT_ge : (1 : ℝ) ≤ (T (Ridx n) : ℝ) := by exact_mod_cast hR1.trans (hle_T (Ridx n))
      have hT_le_n : (T (Ridx n) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (hR_le n).trans (Nat.sub_le n 1)
      have hnum_le : ∑ k ∈ Finset.range (n - 1), indicatorAt (mercPolicy hm p llrFn hllr) k i ω ≤
          ∑ r ∈ Finset.range (Ridx n + 1), YU r ω := by
        rw [hsum_U]; simp only [indicatorAt_apply, mercPolicy_act]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (hlt_Rsucc n hn1).le) fun _ _ _ ↦ by split_ifs <;> norm_num
      have hident : Bnd n = (T (Ridx n) : ℝ)⁻¹ * ∑ r ∈ Finset.range (Ridx n + 1), YU r ω := by
        dsimp only [Bnd]; have hT_ne : (T (Ridx n) : ℝ) ≠ 0 := by linarith
        field_simp [hR_pos.ne', hR1_pos.ne', hT_ne]
      rw [hident]; dsimp only [f]
      exact (mul_le_mul_of_nonneg_right ((inv_le_inv₀ (by linarith) (by linarith)).mpr hT_le_n)
        (Finset.sum_nonneg fun k _ ↦ indicatorAt_nonneg _ k i ω)).trans
        (mul_le_mul_of_nonneg_left hnum_le (by positivity))
    rw [tendsto_order] at hbound_lim ⊢
    refine ⟨fun a ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le (le_max_right _ _), fun b hb ↦ ?_⟩
    filter_upwards [hbound_lim.2 b hb, hf_le_bound] with n hbn hfn
    exact max_lt (hfn.trans_lt hbn) hb
  have hf_le_one : ∀ (n : ℕ) (ω : ExpSample m 𝓧), f n ω ≤ 1 := by
    intro n ω
    have hsum_le :
        ∑ k ∈ Finset.range (n - 1), indicatorAt (mercPolicy hm p llrFn hllr) k i ω ≤ (n : ℝ) :=
      calc
        ∑ k ∈ Finset.range (n - 1), indicatorAt (mercPolicy hm p llrFn hllr) k i ω
            ≤ ∑ _ ∈ Finset.range (n - 1), (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ indicatorAt_le_one _ k i ω
        _ = ((n - 1 : ℕ) : ℝ) := by simp
        _ ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
    by_cases hn : n = 0
    · simp [f, hn]
    · dsimp only [f]
      calc
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt (mercPolicy hm p llrFn hllr) k i ω
            ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn)
  have hdct :
      Tendsto (fun n : ℕ ↦ ∫ ω, max (f n ω) (μU / μL) ∂P₀) atTop
        (𝓝 (∫ _, (μU / μL) ∂P₀)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max 1 (μU / μL))
      (fun n ↦ ?_) (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ ?_) hae_lim
    · have hf_m : Measurable (f n) :=
        measurable_const.mul
          (Finset.measurable_sum _ fun k _ ↦ measurable_indicatorAt_ambient _ k i)
      exact (hf_m.max measurable_const).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (le_trans (div_nonneg hμU_nonneg hμL_pos.le) (le_max_right _ _))]
      exact max_le_max (hf_le_one n ω) le_rfl
  rw [integral_const, probReal_univ, one_smul] at hdct
  have hcob :
      Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ ∫ ω, f n ω ∂P₀) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (Filter.Eventually.of_forall fun n ↦
      integral_nonneg fun ω ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun k _ ↦ indicatorAt_nonneg _ k i ω))
  have hint_le : ∀ n : ℕ, ∫ ω, f n ω ∂P₀ ≤ ∫ ω, max (f n ω) (μU / μL) ∂P₀ := by
    intro n
    have hf_int : Integrable (f n) P₀ := by
      refine Integrable.of_bound
        (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
          measurable_indicatorAt_ambient _ k i)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun k _ ↦ indicatorAt_nonneg _ k i ω))]
      exact hf_le_one n ω
    exact integral_mono hf_int (hf_int.sup (integrable_const _)) fun ω ↦ le_max_left _ _
  rw [por_apply]
  exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall hint_le) hcob
    hdct.isBoundedUnder_le).trans_eq hdct.limsup_eq

/-- **Theorem 3 (`\label{thm:POR}`, general positive-budget form)**: for any target POR bounds
`β_i > 0` (`i = 1, ..., m`), there exist threshold-`A`-independent scaling factors `a_i > 0`,
truncation budgets `N_j ≥ 1`, and drift `μ > 0` such that `POR_i(Ψ_{mRC}) ≤ β_i` for every
`A > 0` and every `i : Fin m`. -/
theorem exists_mercParams_por_le_of_pos {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧)
    {β : Fin m → ℝ} (hβ_pos : ∀ i : Fin m, 0 < β i) :
    ∃ (a : Fin m → ℝ) (ha : ∀ i : Fin m, 0 < a i)
      (N : Fin m → ℕ) (hN : ∀ j : Fin m, 1 ≤ N j)
      (μ : ℝ) (hμ : 0 < μ),
      ∀ (A : ℝ) (hA : 0 < A) (i : Fin m),
        por M.F (mercPolicyOfModel M
          { A := A, hA := hA, a := a, ha := ha, N := N, hN := hN, μ := μ, hμ := hμ }) i ≤
          β i := by
  have hm : 2 ≤ m := M.hm
  let iTop : Fin m := ⟨m - 1, by omega⟩
  let iZero : Fin m := ⟨0, by omega⟩
  let llrFn : ∀ i : Fin m, 𝓧 i → ℝ := fun i x ↦ MeasureTheory.llr (M.Gbar i) (M.F i) x
  have hllr : ∀ i : Fin m, Measurable (llrFn i) := fun i ↦
    MeasureTheory.measurable_llr (M.Gbar i) (M.F i)
  let ZTop : ℕ → ExpSample m 𝓧 → ℝ := fun j z ↦ llrFn iTop (z j iTop)
  have hZTop_meas : ∀ j : ℕ, Measurable (ZTop j) := fun j ↦
    (hllr iTop).comp ((measurable_pi_apply iTop).comp (measurable_pi_apply j))
  have hZTop_indep : iIndepFun ZTop (preLaw M.F) := iIndepFun_preLaw_llr M iTop
  have hZTop_id : ∀ j : ℕ, IdentDistrib (ZTop j) (ZTop 0) (preLaw M.F) (preLaw M.F) := fun j ↦ {
    aemeasurable_fst := (hZTop_meas j).aemeasurable
    aemeasurable_snd := (hZTop_meas 0).aemeasurable
    map_eq := by
      have hmap_eq :
          ∀ k : ℕ, Measure.map (ZTop k) (preLaw M.F) = Measure.map (llrFn iTop) (M.F iTop) := by
        intro k
        have hZ :
            ZTop k =
              llrFn iTop ∘
                ((fun x : ∀ i : Fin m, 𝓧 i ↦ x iTop) ∘ fun ω : ExpSample m 𝓧 ↦ ω k) := rfl
        have hcoord :
            (preLaw M.F).map
                ((fun x : ∀ i : Fin m, 𝓧 i ↦ x iTop) ∘ fun ω : ExpSample m 𝓧 ↦ ω k) =
              M.F iTop :=
          preLaw_map_coord M.F k iTop
        rw [hZ, ← Measure.map_map (hllr iTop)
          ((measurable_pi_apply iTop).comp (measurable_pi_apply k)), hcoord]
      rw [hmap_eq j, hmap_eq 0]
  }
  obtain ⟨_, M_tr, hM_tr_pos, hM_tr_int_F, hM_tr_neg_F⟩ :=
    ProbabilityTheory.exists_trunc_neg_of_klDiv_pos (M.ac_pre iTop) (M.ac_lfl iTop)
      (M.kl_pos iTop)
  have hcoord0_meas : Measurable (fun ω : ExpSample m 𝓧 ↦ ω 0 iTop) :=
    (measurable_pi_apply iTop).comp (measurable_pi_apply 0)
  have hM_tr_int :
      Integrable (fun ω : ExpSample m 𝓧 ↦ max (ZTop 0 ω) (-M_tr)) (preLaw M.F) :=
    (integrable_map_measure ((hllr iTop).max measurable_const).aestronglyMeasurable
      hcoord0_meas.aemeasurable).mp (by rwa [preLaw_map_coord])
  have hM_tr_neg : ∫ ω : ExpSample m 𝓧, max (ZTop 0 ω) (-M_tr) ∂(preLaw M.F) < 0 := by
    have heq :
        ∫ ω : ExpSample m 𝓧, max (ZTop 0 ω) (-M_tr) ∂(preLaw M.F) =
          ∫ x : 𝓧 iTop, max (llrFn iTop x) (-M_tr)
            ∂((preLaw M.F).map (fun ω ↦ ω 0 iTop)) :=
      (integral_map hcoord0_meas.aemeasurable
        ((hllr iTop).max measurable_const).aestronglyMeasurable).symm
    rw [heq, preLaw_map_coord]; exact hM_tr_neg_F
  have hfin_top :
      ∫⁻ y, ENat.toENNReal (ProbabilityTheory.firstNegPassage ZTop y) ∂(preLaw M.F) < ⊤ :=
    ProbabilityTheory.lintegral_firstNegPassage_lt_top hZTop_meas hZTop_indep hZTop_id
      hM_tr_pos hM_tr_int hM_tr_neg
  have hτ_top_meas : Measurable (ProbabilityTheory.firstNegPassage ZTop) :=
    (ProbabilityTheory.isStoppingTime_firstNegPassage
      (ℱ := ProbabilityTheory.prefixFiltration ZTop hZTop_meas)
      fun j ↦ (ProbabilityTheory.measurable_prefixFiltration_succ
        ZTop hZTop_meas j).stronglyMeasurable).measurable'
  have hae_fin_top : ∀ᵐ y ∂(preLaw M.F), ProbabilityTheory.firstNegPassage ZTop y ≠ ⊤ := by
    filter_upwards [ae_lt_top
      ((measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ_top_meas)
      hfin_top.ne] with y hy htop
    exact hy.ne ((congrArg ENat.toENNReal htop).trans ENat.toENNReal_top)
  have huntop_top_int :
      Integrable (fun y ↦ (((ProbabilityTheory.firstNegPassage ZTop y).untopD 0 : ℕ) : ℝ))
        (preLaw M.F) := by
    have hm_u :
        Measurable (fun y ↦ (((ProbabilityTheory.firstNegPassage ZTop y).untopD 0 : ℕ) : ℝ)) :=
      (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopD 0 : ℕ) : ℝ))).comp hτ_top_meas
    refine ⟨hm_u.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).mpr ?_⟩
    have hae_eq :
        (fun y ↦
            ENNReal.ofReal (((ProbabilityTheory.firstNegPassage ZTop y).untopD 0 : ℕ) : ℝ))
          =ᵐ[preLaw M.F]
          fun y ↦ ENat.toENNReal (ProbabilityTheory.firstNegPassage ZTop y) := by
      filter_upwards [hae_fin_top] with y hy
      cases hτ : ProbabilityTheory.firstNegPassage ZTop y with
      | top => exact absurd hτ hy
      | coe k =>
        rw [WithTop.untopD_coe]
        exact (ENNReal.ofReal_natCast k).trans (ENat.toENNReal_coe k).symm
    rw [lintegral_congr_ae hae_eq]
    exact hfin_top
  have hex_k :
      ∀ i : Fin m, ∃ k : ℕ, 0 < (M.F i) {x | llrFn i x ≤ -(1 / ((k : ℝ) + 1))} := by
    intro i
    obtain ⟨hneg_pos, _⟩ :=
      ProbabilityTheory.exists_trunc_neg_of_klDiv_pos (M.ac_pre i) (M.ac_lfl i) (M.kl_pos i)
    let S : ℕ → Set (𝓧 i) := fun k ↦ {x | llrFn i x ≤ -(1 / ((k : ℝ) + 1))}
    have hS_mono : Monotone S := by
      intro k₁ k₂ hk x hx
      have hle : 1 / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      have hx' : llrFn i x ≤ -(1 / ((k₁ : ℝ) + 1)) := hx
      change llrFn i x ≤ -(1 / ((k₂ : ℝ) + 1))
      linarith
    have hunion : {x | llrFn i x < 0} = ⋃ k : ℕ, S k := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ lt_of_le_of_lt hk (neg_lt_zero.mpr (by positivity))⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.mpr hx)
      exact ⟨k, by linarith⟩
    have hlim := MeasureTheory.tendsto_measure_iUnion_atTop (μ := M.F i) hS_mono
    rw [← hunion] at hlim
    exact ((tendsto_order.mp hlim).1 0 hneg_pos).exists
  choose k_of hk_of using hex_k
  let Kmax : ℕ := Finset.univ.sup k_of
  let δ : ℝ := 1 / ((Kmax : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_meas_pos : ∀ i : Fin m, 0 < (M.F i).real {x | llrFn i x ≤ -δ} := by
    intro i
    have hsub : {x | llrFn i x ≤ -(1 / ((k_of i : ℝ) + 1))} ⊆ {x | llrFn i x ≤ -δ} := by
      intro x hx
      have hk_le : k_of i ≤ Kmax := Finset.le_sup (Finset.mem_univ i)
      have hdiv : δ ≤ 1 / ((k_of i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk_le 1)
      have hx' : llrFn i x ≤ -(1 / ((k_of i : ℝ) + 1)) := hx
      change llrFn i x ≤ -δ
      linarith
    have hm_pos : 0 < (M.F i) {x | llrFn i x ≤ -δ} := (hk_of i).trans_le (measure_mono hsub)
    exact ENNReal.toReal_pos hm_pos.ne' (measure_ne_top _ _)
  let p₀ : ℝ := ∏ i : Fin m, (M.F i).real {x | llrFn i x ≤ -δ}
  have hp₀_pos : 0 < p₀ := Finset.prod_pos fun i _ ↦ hδ_meas_pos i
  let Ctop : ℝ :=
    ∫ y, (((ProbabilityTheory.firstNegPassage ZTop y).untopD 0 : ℕ) : ℝ) ∂(preLaw M.F)
  let Bnum : ℝ := max Ctop 1
  have hBnum_pos : 0 < Bnum := zero_lt_one.trans_le (le_max_right _ _)
  let βmin : ℝ := Finset.univ.inf' ⟨iZero, Finset.mem_univ iZero⟩ β
  have hβmin_pos : 0 < βmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hβ_pos i
  obtain ⟨N₀, hN₀_ge⟩ := exists_nat_ge (max 1 (Bnum / (p₀ * βmin)))
  have hN₀_one : 1 ≤ N₀ := by
    have : (1 : ℝ) ≤ (N₀ : ℝ) := (le_max_left _ _).trans hN₀_ge
    exact_mod_cast this
  have hN₀_bound : Bnum / (p₀ * βmin) ≤ (N₀ : ℝ) := (le_max_right _ _).trans hN₀_ge
  let a : Fin m → ℝ := fun _ ↦ 1
  have ha : ∀ i : Fin m, 0 < a i := fun _ ↦ zero_lt_one
  let N : Fin m → ℕ := unitUpperN hm N₀
  have hN : ∀ j : Fin m, 1 ≤ N j := by
    intro j
    by_cases hj : j.val = 0
    · have hj_eq : j = iZero := Fin.ext hj
      rw [hj_eq]; dsimp [N]; rw [unitUpperN_zero]; exact hN₀_one
    · dsimp [N]; rw [unitUpperN_of_pos hm N₀ (by omega)]
  let μ : ℝ := δ / (2 * (N₀ : ℝ))
  have hμ : 0 < μ := by
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  refine ⟨a, ha, N, hN, μ, hμ, fun A hA i ↦ ?_⟩
  let pRef : MERCUSUMParams m :=
    { A := 1, hA := zero_lt_one, a := a, ha := ha, N := N, hN := hN, μ := μ, hμ := hμ }
  let pA : MERCUSUMParams m :=
    { A := A, hA := hA, a := a, ha := ha, N := N, hN := hN, μ := μ, hμ := hμ }
  rw [por_mercPolicyOfModel_congr_params M (p₁ := pA) (p₂ := pRef) rfl rfl rfl i,
    mercPolicyOfModel_apply]
  let Egood : Set (ExpSample m 𝓧) :=
    {y | ∀ j : Fin m, llrFn j (y (m - 1 - j.val) j) ≤ -δ}
  have hEgood_meas : MeasurableSet Egood := by
    have heq :
        Egood =
          ⋂ j : Fin m,
            (fun y : ExpSample m 𝓧 ↦ llrFn j (y (m - 1 - j.val) j)) ⁻¹' Set.Iic (-δ) := by
      ext y; simp [Egood]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      ((hllr j).comp ((measurable_pi_apply j).comp (measurable_pi_apply (m - 1 - j.val))))
        measurableSet_Iic
  have hEgood_prob : (preLaw M.F).real Egood = p₀ := by
    let S_slice : ℕ → Set (∀ j : Fin m, 𝓧 j) := fun k ↦
      if hk : k < m then {x | llrFn ⟨m - 1 - k, by omega⟩ (x ⟨m - 1 - k, by omega⟩) ≤ -δ}
      else Set.univ
    have hE_pi : Egood = ((Finset.range m : Set ℕ).pi S_slice) := by
      ext y; simp only [Egood, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
        S_slice]
      refine ⟨fun hy k hk ↦ ?_, fun hy j ↦ ?_⟩
      · simp only [hk, ↓reduceDIte, Set.mem_ofPred_eq]
        simpa [show m - 1 - (m - 1 - k) = k by omega] using hy ⟨m - 1 - k, by omega⟩
      · have h1 := hy (m - 1 - j.val) (by omega)
        simp only [show m - 1 - j.val < m by omega, ↓reduceDIte, Set.mem_ofPred_eq] at h1
        rwa [show (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin m) = j by ext; simp; omega] at h1
    have hmeas_slice : ∀ k ∈ Finset.range m, MeasurableSet (S_slice k) := fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp only [S_slice, hk, ↓reduceDIte]
      exact ((hllr ⟨m - 1 - k, by omega⟩).comp (measurable_pi_apply _)) measurableSet_Iic
    have hpi_meas :
        (preLaw M.F) Egood = ∏ k ∈ Finset.range m, (preStepMeasure M.F) (S_slice k) := by
      rw [hE_pi, preLaw_def, Measure.infinitePi_pi _ hmeas_slice]
    have hslice_eval : ∀ k ∈ Finset.range m, ((preStepMeasure M.F) (S_slice k)).toReal =
        (M.F ⟨m - 1 - k, by omega⟩).real {x | llrFn ⟨m - 1 - k, by omega⟩ x ≤ -δ} := fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp only [S_slice, hk, ↓reduceDIte, Measure.real]
      have hmap_k : (preStepMeasure M.F).map (Function.eval (⟨m - 1 - k, by omega⟩ : Fin m)) =
          M.F ⟨m - 1 - k, by omega⟩ := by rw [preStepMeasure_def, Measure.pi_map_eval]; simp
      have hs_meas : MeasurableSet {x | llrFn ⟨m - 1 - k, by omega⟩ x ≤ -δ} :=
        (hllr ⟨m - 1 - k, by omega⟩) measurableSet_Iic
      rw [← hmap_k, Measure.map_apply (measurable_pi_apply _) hs_meas]; rfl
    rw [Measure.real, hpi_meas, ENNReal.toReal_prod, Finset.prod_congr rfl hslice_eval]
    refine Finset.prod_bij (fun (k : ℕ) (hk : k ∈ Finset.range m) ↦
      (⟨m - 1 - k, by rw [Finset.mem_range] at hk; omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        rw [Finset.mem_range] at hk₁ hk₂; have := congrArg Fin.val heq; dsimp at this; omega)
      (fun j _ ↦ ⟨m - 1 - j.val, Finset.mem_range.mpr (by omega), by ext; simp; omega⟩)
      (fun _ _ ↦ rfl)
  let gL : ExpSample m 𝓧 → ℝ := fun y ↦ (((mercCycleLenWT hm pRef llrFn y).untopD 0 : ℕ) : ℝ)
  let gU : ExpSample m 𝓧 → ℝ := fun y ↦
    ∑ j ∈ Finset.range ((mercCycleLenWT hm pRef llrFn y).untopD 0),
      (if mercAct hm pRef llrFn j y = some i then (1 : ℝ) else 0)
  have hgL_meas : Measurable gL :=
    measurable_of_isCycleStoppedFunctional (isCycleStoppedFunctional_cycleLen hm pRef hllr)
  have hgU_meas : Measurable gU :=
    measurable_of_isCycleStoppedFunctional (isCycleStoppedFunctional_actCount hm pRef hllr i)
  have hgL_int : Integrable gL (preLaw M.F) := by
    refine (huntop_top_int.add (integrable_const (sojournBound pRef.N (m - 1) : ℝ))).mono'
      hgL_meas.aestronglyMeasurable ?_
    filter_upwards [hae_fin_top] with y hy
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hle := (mercCycleLenWT_spec_of_firstNegPassage_ne_top hm pRef llrFn y hy).2.2.2.1
    change (((mercCycleLenWT hm pRef llrFn y).untopD 0 : ℕ) : ℝ) ≤
      (((ProbabilityTheory.firstNegPassage ZTop y).untopD 0 : ℕ) : ℝ) +
        (sojournBound pRef.N (m - 1) : ℝ)
    exact_mod_cast hle
  have hgU_int : Integrable gU (preLaw M.F) := by
    refine hgL_int.mono' hgU_meas.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)]
    calc
      gU y ≤ ∑ _ ∈ Finset.range ((mercCycleLenWT hm pRef llrFn y).untopD 0), (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = gL y := by simp [gL]
  have hden_ge : (N₀ : ℝ) * p₀ ≤ ∫ y, gL y ∂(preLaw M.F) := by
    have h1 :
        ∫ y, Egood.indicator (fun _ ↦ (N₀ : ℝ)) y ∂(preLaw M.F) ≤
          ∫ y, gL y ∂(preLaw M.F) := by
      refine integral_mono ((integrable_const (N₀ : ℝ)).indicator hEgood_meas) hgL_int fun y ↦ ?_
      by_cases hy : y ∈ Egood
      · rw [Set.indicator_of_mem hy]
        exact (mercCycleLenWT_ge_of_goodEvent hm hN₀_one hδ_pos rfl rfl rfl llrFn y hy).2
      · rw [Set.indicator_of_notMem hy]; exact Nat.cast_nonneg _
    rw [integral_indicator hEgood_meas, setIntegral_const, smul_eq_mul, mul_comm] at h1
    rwa [hEgood_prob] at h1
  have hnum_le : ∫ y, gU y ∂(preLaw M.F) ≤ Bnum := by
    by_cases hi_top : i = iTop
    · subst hi_top
      have hle : ∫ y, gU y ∂(preLaw M.F) ≤ Ctop := by
        refine integral_mono_ae hgU_int huntop_top_int ?_
        filter_upwards [hae_fin_top] with y hy
        exact (mercCycleActCount_bounds hm rfl llrFn y hy).1
      exact hle.trans (le_max_left _ _)
    · have hle : ∫ y, gU y ∂(preLaw M.F) ≤ 1 := by
        have h1 : ∫ y, gU y ∂(preLaw M.F) ≤ ∫ _ : ExpSample m 𝓧, (1 : ℝ) ∂(preLaw M.F) := by
          refine integral_mono_ae hgU_int (integrable_const 1) ?_
          filter_upwards [hae_fin_top] with y hy
          exact (mercCycleActCount_bounds hm rfl llrFn y hy).2 i hi_top
        simpa using h1
      exact hle.trans (le_max_right _ _)
  have hden_pos : 0 < ∫ y, gL y ∂(preLaw M.F) :=
    (mul_pos (Nat.cast_pos.mpr (by omega)) hp₀_pos).trans_le hden_ge
  have hpor_le := por_le_cycle_ratio M.F hm pRef hllr hfin_top i
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_le : βmin ≤ β i := Finset.inf'_le β (Finset.mem_univ i)
  calc
    por M.F (mercPolicy hm pRef llrFn hllr) i
        ≤ (∫ y, gU y ∂(preLaw M.F)) / (∫ y, gL y ∂(preLaw M.F)) := hpor_le
    _ ≤ Bnum / ((N₀ : ℝ) * p₀) :=
          div_le_div₀ hBnum_pos.le hnum_le (mul_pos hN₀_pos hp₀_pos) hden_ge
    _ ≤ βmin := by
          rw [div_le_iff₀ (mul_pos hN₀_pos hp₀_pos)]
          rw [div_le_iff₀ (mul_pos hp₀_pos hβmin_pos)] at hN₀_bound
          nlinarith
    _ ≤ β i := hβ_le

/-- **Theorem 3 (`\label{thm:POR}`)**: for any target pre-change observation ratio constraints
`β_i > 0` (`i = 1, ..., m`) with `∑_{i=1}^m β_i < 1`, there exist threshold-`A`-independent
scaling factors `a_i > 0` (`i = 1, ..., m`), truncation budgets `N_j ≥ 1` (`j = 0, ..., m - 1`),
and drift `μ > 0` such that `POR_i(Ψ_{mRC}) ≤ β_i` for every `A > 0` and every `i = 1, ..., m`. -/
theorem thm_por {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (M : RobustQCDModel m 𝓧) {β : Fin m → ℝ}
    (hβ_pos : ∀ i : Fin m, 0 < β i) (hβ_sum : ∑ i : Fin m, β i < 1) :
    ∃ (a : Fin m → ℝ) (ha : ∀ i : Fin m, 0 < a i)
      (N : Fin m → ℕ) (hN : ∀ j : Fin m, 1 ≤ N j)
      (μ : ℝ) (hμ : 0 < μ),
      ∀ (A : ℝ) (hA : 0 < A) (i : Fin m),
        por M.F (mercPolicyOfModel M
          { A := A, hA := hA, a := a, ha := ha, N := N, hN := hN, μ := μ, hμ := hμ }) i ≤
          β i := by
  obtain ⟨a, ha, N, hN, μ, hμ, hpor⟩ :=
    exists_mercParams_por_le_of_pos M (fun i ↦ lt_min (hβ_pos i) (sub_pos.mpr hβ_sum))
  exact ⟨a, ha, N, hN, μ, hμ, fun A hA i ↦ (hpor A hA i).trans (min_le_left _ _)⟩

end RenewalAndPOR

end Papers.arxiv_2610_16055
