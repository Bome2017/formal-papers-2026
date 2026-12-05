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

public import Papers.arxiv_2610_16055.UpperBoundPathwise
public import TauCeti.Probability.Independence.DisjointBlocks

import TauCeti.Probability.Independence.InfinitePi

/-!
# Measurability, Block Structure, and Shift Independence for `m`E-RCUSUM

This module provides the σ-algebra, state-encoding, truncated renewal-cycle measurability, and
shift-independence results for `preLaw` and `changeLaw` used in Theorem 4
(`\label{thm:upper-bound}`) of Lubenia and Banerjee, *Robust Quickest Change Detection with
Cost-Efficient Experiment Design and Unknown Post-Change Model* (`arXiv:2610.16055v1`), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.16055».topState`,
  `Papers.«arxiv-2610.16055».measurable_toENNReal_mercStopTimeFrom_topState` — canonical
  top-level state constructor and joint measurability of `mercStopTimeFrom`.
* `Papers.«arxiv-2610.16055».measurable_mercStateFrom_stat_blockSigma`,
  `Papers.«arxiv-2610.16055».measurable_mercStateFrom_lvl_blockSigma`,
  `Papers.«arxiv-2610.16055».measurable_withTop_nat_of_le` — block measurability of state
  coordinates and `WithTop ℕ` measurability helper.
* `Papers.«arxiv-2610.16055».goodDropSet`, `Papers.«arxiv-2610.16055».dropSet`,
  `Papers.«arxiv-2610.16055».dropResetSet`,
  `Papers.«arxiv-2610.16055».remStopTrunc_succ_eq_piecewise`,
  `Papers.«arxiv-2610.16055».measurable_remStopTrunc` — drop/reset partition, piecewise
  decomposition of `remStopTrunc`, and measurability.
* `Papers.«arxiv-2610.16055».setLIntegral_shift_preLaw`,
  `Papers.«arxiv-2610.16055».setLIntegral_shift_changeLaw`,
  `Papers.«arxiv-2610.16055».map_pair_restrict_changeLaw` — shift-independence and product-law
  identities for `preLaw` and `changeLaw`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace Papers.arxiv_2610_16055

/-! ### State Tuple Encoding, Local Measurability, and Joint Stop-Time Measurability -/

section StateMeasurability

private abbrev StateTuple : Type := ℝ × ℕ × (ℕ → ℝ) × (ℕ → ℕ)

private def encodeState {m : ℕ} (s : MERCUSUMState m) : StateTuple :=
  (s.stat, s.lvl, s.zeroLvl, s.rem)

private def decodeState (m : ℕ) (t : StateTuple) : MERCUSUMState m where
  stat := t.1
  lvl := t.2.1
  zeroLvl := t.2.2.1
  rem := t.2.2.2

private def LocalMeasState {m : ℕ} {Ω : Type*} (ℳ : MeasurableSpace Ω)
    (s : Ω → MERCUSUMState m) : Prop :=
  Measurable[ℳ] (fun ω ↦ (s ω).stat) ∧ Measurable[ℳ] (fun ω ↦ (s ω).lvl) ∧
    (∀ j : ℕ, Measurable[ℳ] (fun ω ↦ (s ω).zeroLvl j)) ∧
    (∀ j : ℕ, Measurable[ℳ] (fun ω ↦ (s ω).rem j))

private lemma measurable_option_of_some {α : Type*} [MeasurableSpace α]
    {g : Option α → ℝ} (hsome : Measurable (fun x : α ↦ g (some x))) : Measurable g := by
  intro S hS
  by_cases hnone : g none ∈ S
  · have hpre : g ⁻¹' S = {none} ∪ Option.some '' ((fun x : α ↦ g (some x)) ⁻¹' S) := by
      ext o; cases o <;> simp [hnone]
    rw [hpre]
    exact Option.measurableSet_none.union
      (Option.measurableEmbedding_some.measurableSet_image.mpr (hsome hS))
  · have hpre : g ⁻¹' S = Option.some '' ((fun x : α ↦ g (some x)) ⁻¹' S) := by
      ext o; cases o <;> simp [hnone]
    rw [hpre]
    exact Option.measurableEmbedding_some.measurableSet_image.mpr (hsome hS)

private lemma measurable_sigma_of_apply {m : ℕ} {α : Fin m → Type*} [∀ i, MeasurableSpace (α i)]
    {f : (i : Fin m) × α i → ℝ} (hf : ∀ i : Fin m, Measurable (fun x : α i ↦ f ⟨i, x⟩)) :
    Measurable f := by
  intro S hS
  have hpre : f ⁻¹' S = ⋃ i : Fin m, (Sigma.mk i) '' ((fun x : α i ↦ f ⟨i, x⟩) ⁻¹' S) := by
    ext ⟨i, x⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    refine ⟨fun hx ↦ ⟨i, x, hx, rfl⟩, ?_⟩
    rintro ⟨j, y, hy, heq⟩; cases heq; exact hy
  rw [hpre]
  refine MeasurableSet.iUnion fun i ↦ ?_
  rw [Sigma.instMeasurableSpace]
  refine (MeasurableSpace.measurableSet_iInf).mpr fun j ↦ ?_
  change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' ((fun x : α i ↦ f ⟨i, x⟩) ⁻¹' S)))
  by_cases hij : j = i
  · subst hij
    rw [Set.preimage_image_eq _ sigma_mk_injective]
    exact hf j hS
  · have hemp :
        Sigma.mk j ⁻¹' (Sigma.mk i '' ((fun x : α i ↦ f ⟨i, x⟩) ⁻¹' S)) = ∅ := by
      ext y; simp [Ne.symm hij]
    rw [hemp]
    exact MeasurableSet.empty

private lemma measurable_obsInc {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i))
    (iTarget : Fin m) :
    Measurable (obsInc llrFn iTarget) := by
  refine measurable_option_of_some (measurable_sigma_of_apply fun i ↦ ?_)
  by_cases hi : i = iTarget
  · subst hi; rw [obsInc_def]; simpa using hllr i
  · have hzero : (fun x : 𝓧 i ↦ obsInc llrFn iTarget (some ⟨i, x⟩)) = fun _ ↦ 0 := by
      funext x; rw [obsInc_def]; simp [hi]
    rw [hzero]
    exact measurable_const

private lemma localMeasState_ite {m : ℕ} {Ω : Type*} {ℳ : MeasurableSpace Ω}
    {P : Ω → Prop} [DecidablePred P] (hP : MeasurableSet[ℳ] {ω | P ω})
    {s₁ s₂ : Ω → MERCUSUMState m} (h₁ : LocalMeasState ℳ s₁) (h₂ : LocalMeasState ℳ s₂) :
    LocalMeasState ℳ (fun ω ↦ if P ω then s₁ ω else s₂ ω) := by
  refine ⟨?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · simpa only [apply_ite MERCUSUMState.stat] using Measurable.ite hP h₁.1 h₂.1
  · simpa only [apply_ite MERCUSUMState.lvl] using Measurable.ite hP h₁.2.1 h₂.2.1
  · have hfun : (fun ω ↦ (if P ω then s₁ ω else s₂ ω).zeroLvl j) =
        fun ω ↦ if P ω then (s₁ ω).zeroLvl j else (s₂ ω).zeroLvl j := by
      funext ω; split_ifs <;> rfl
    rw [hfun]
    exact Measurable.ite hP (h₁.2.2.1 j) (h₂.2.2.1 j)
  · have hfun : (fun ω ↦ (if P ω then s₁ ω else s₂ ω).rem j) =
        fun ω ↦ if P ω then (s₁ ω).rem j else (s₂ ω).rem j := by
      funext ω; split_ifs <;> rfl
    rw [hfun]
    exact Measurable.ite hP (h₁.2.2.2 j) (h₂.2.2.2 j)

private lemma localMeasState_unwind {m : ℕ} {Ω : Type*} {ℳ : MeasurableSpace Ω}
    {zeroLvl : Ω → ℕ → ℝ} {rem : Ω → ℕ → ℕ}
    (hzero : ∀ j : ℕ, Measurable[ℳ] (fun ω ↦ zeroLvl ω j))
    (hrem : ∀ j : ℕ, Measurable[ℳ] (fun ω ↦ rem ω j)) :
    ∀ k : ℕ, LocalMeasState ℳ (fun ω ↦ unwind (m := m) (zeroLvl ω) (rem ω) k)
  | 0 => by
    simp only [LocalMeasState, unwind_zero, MERCUSUMState.mk_stat, MERCUSUMState.mk_lvl]
    exact ⟨measurable_const, measurable_const, hzero, hrem⟩
  | k + 1 => by
    have hpred : MeasurableSet[ℳ] {ω | 0 < rem ω (m - (k + 1))} :=
      (hrem (m - (k + 1))) (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℕ)))
    have htrue : LocalMeasState ℳ (fun ω ↦
        ({ stat := zeroLvl ω (m - (k + 1)), lvl := m - (k + 1),
           zeroLvl := zeroLvl ω, rem := rem ω } : MERCUSUMState m)) :=
      ⟨hzero (m - (k + 1)), measurable_const, hzero, hrem⟩
    simpa only [unwind_succ] using
      localMeasState_ite hpred htrue (localMeasState_unwind hzero hrem k)

private lemma localMeasState_stepAtLevel {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] {Ω : Type*} {ℳ : MeasurableSpace Ω} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) {llrFn : ∀ i : Fin m, 𝓧 i → ℝ}
    (hllr : ∀ i : Fin m, Measurable (llrFn i)) (l : ℕ) {s : Ω → MERCUSUMState m}
    (hs : LocalMeasState ℳ s) {obs : Ω → Option ((i : Fin m) × 𝓧 i)}
    (hobs : Measurable[ℳ] obs) :
    LocalMeasState ℳ (fun ω ↦ stepAtLevel hm p llrFn l (s ω) (obs ω)) := by
  rcases hs with ⟨hs_stat, _, hs_zero, hs_rem⟩
  have hd_i : ∀ i : Fin m, Measurable[ℳ] (fun ω ↦ (s ω).stat + obsInc llrFn i (obs ω)) :=
    fun i ↦ hs_stat.add ((measurable_obsInc hllr i).comp hobs)
  have hsub_nat : ∀ j : ℕ, Measurable[ℳ] (fun ω ↦ (s ω).rem j - 1) :=
    fun j ↦ (measurable_of_countable (fun n : ℕ ↦ n - 1)).comp (hs_rem j)
  simp only [stepAtLevel_def]
  split_ifs with hlm hl1
  · set iTop : Fin m := ⟨m - 1, by omega⟩
    have hp : MeasurableSet[ℳ] {ω | 0 ≤ (s ω).stat + obsInc llrFn iTop (obs ω)} :=
      measurableSet_le measurable_const (hd_i iTop)
    have hzC :
        Measurable[ℳ] (fun ω ↦ p.a iTop * ((s ω).stat + obsInc llrFn iTop (obs ω))) :=
      measurable_const.mul (hd_i iTop)
    refine localMeasState_ite hp ⟨hd_i iTop, measurable_const, hs_zero, hs_rem⟩
      ⟨hzC, measurable_const, fun j ↦ ?_, fun j ↦ ?_⟩
    · by_cases hj : j = m - 1 <;> [simpa [hj] using hzC; simpa [hj] using hs_zero j]
    · by_cases hj : j = m - 1 <;> [simp [hj]; simpa [hj] using hs_rem j]
  · set iCur : Fin m := ⟨min (l - 1) (m - 1), by omega⟩
    have hrem' :
        ∀ j : ℕ, Measurable[ℳ] (fun ω ↦ Function.update (s ω).rem l ((s ω).rem l - 1) j) :=
      fun j ↦ if hj : j = l then by simpa [hj] using hsub_nat l else by simpa [hj] using hs_rem j
    have hp1 : MeasurableSet[ℳ]
        {ω | (s ω).zeroLvl (l + 1) ≤ (s ω).stat + obsInc llrFn iCur (obs ω) ∨
          (s ω).rem l - 1 = 0 ∧ (s ω).zeroLvl l ≤ (s ω).stat + obsInc llrFn iCur (obs ω)} :=
      MeasurableSet.union (measurableSet_le (hs_zero (l + 1)) (hd_i iCur))
        (MeasurableSet.inter ((hsub_nat l) (measurableSet_singleton 0))
          (measurableSet_le (hs_zero l) (hd_i iCur)))
    have hp2 :
        MeasurableSet[ℳ] {ω | (s ω).zeroLvl l ≤ (s ω).stat + obsInc llrFn iCur (obs ω)} :=
      measurableSet_le (hs_zero l) (hd_i iCur)
    have hzC : Measurable[ℳ] (fun ω ↦ (s ω).zeroLvl l +
        p.a iCur * ((s ω).stat + obsInc llrFn iCur (obs ω) - (s ω).zeroLvl l)) :=
      (hs_zero l).add (measurable_const.mul ((hd_i iCur).sub (hs_zero l)))
    refine localMeasState_ite hp1 (localMeasState_unwind hs_zero hrem' (m - (l + 1)))
      (localMeasState_ite hp2 ⟨hd_i iCur, measurable_const, hs_zero, hrem'⟩
        ⟨hzC, measurable_const, fun j ↦ ?_, fun j ↦ ?_⟩)
    · by_cases hj : j = l - 1 <;> [simpa [hj] using hzC; simpa [hj] using hs_zero j]
    · by_cases hj : j = l - 1 <;> [simp [hj]; simpa [hj] using hrem' j]
  · have hrem' :
        ∀ j : ℕ, Measurable[ℳ] (fun ω ↦ Function.update (s ω).rem 0 ((s ω).rem 0 - 1) j) :=
      fun j ↦ if hj : j = 0 then by simpa [hj] using hsub_nat 0 else by simpa [hj] using hs_rem j
    have hp0 :
        MeasurableSet[ℳ] {ω | (s ω).zeroLvl 1 ≤ (s ω).stat + p.μ ∨ (s ω).rem 0 - 1 = 0} :=
      MeasurableSet.union (measurableSet_le (hs_zero 1) (hs_stat.add measurable_const))
        ((hsub_nat 0) (measurableSet_singleton 0))
    exact localMeasState_ite hp0 (localMeasState_unwind hs_zero hrem' (m - 1))
      ⟨hs_stat.add measurable_const, measurable_const, hs_zero, hrem'⟩

private lemma measurable_select_nat {Ω α : Type*} {ℳ : MeasurableSpace Ω} [MeasurableSpace α]
    {idx : Ω → ℕ} (hidx : Measurable[ℳ] idx) {F : ℕ → Ω → α}
    (hF : ∀ l : ℕ, Measurable[ℳ] (F l)) : Measurable[ℳ] (fun ω ↦ F (idx ω) ω) := by
  intro S hS
  have hpre : (fun ω ↦ F (idx ω) ω) ⁻¹' S = ⋃ l : ℕ, idx ⁻¹' {l} ∩ F l ⁻¹' S := by
    ext ω; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun l ↦ (hidx (measurableSet_singleton l)).inter (hF l hS)

private lemma localMeasState_stepState {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] {Ω : Type*} {ℳ : MeasurableSpace Ω} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) {llrFn : ∀ i : Fin m, 𝓧 i → ℝ}
    (hllr : ∀ i : Fin m, Measurable (llrFn i)) {s : Ω → MERCUSUMState m}
    (hs : LocalMeasState ℳ s) {obs : Ω → Option ((i : Fin m) × 𝓧 i)}
    (hobs : Measurable[ℳ] obs) :
    LocalMeasState ℳ (fun ω ↦ stepState hm p llrFn (s ω) (obs ω)) := by
  have hl := fun l ↦ localMeasState_stepAtLevel hm p hllr l hs hobs
  simp only [LocalMeasState, stepState_apply]
  exact ⟨measurable_select_nat hs.2.1 (fun l ↦ (hl l).1),
    measurable_select_nat hs.2.1 (fun l ↦ (hl l).2.1),
    fun j ↦ measurable_select_nat hs.2.1 (fun l ↦ (hl l).2.2.1 j),
    fun j ↦ measurable_select_nat hs.2.1 (fun l ↦ (hl l).2.2.2 j)⟩

private noncomputable def stepTuple {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (t : StateTuple)
    (x : ∀ i : Fin m, 𝓧 i) : StateTuple :=
  encodeState (stepState hm p llrFn (decodeState m t)
    (stepObs (stateAction hm (decodeState m t)) x))

private lemma measurable_sigmaMk_fin {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (i : Fin m) : Measurable (Sigma.mk i : 𝓧 i → (j : Fin m) × 𝓧 j) :=
  Measurable.of_le_map
    (iInf_le (fun j : Fin m ↦ MeasurableSpace.map (Sigma.mk j) inferInstance) i)

private lemma measurable_stepTuple {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (hm : 2 ≤ m) (p : MERCUSUMParams m) {llrFn : ∀ i : Fin m, 𝓧 i → ℝ}
    (hllr : ∀ i : Fin m, Measurable (llrFn i)) :
    Measurable (fun q : StateTuple × (∀ i : Fin m, 𝓧 i) ↦ stepTuple hm p llrFn q.1 q.2) := by
  let Ω := StateTuple × (∀ i : Fin m, 𝓧 i)
  have hstat : Measurable (fun q : Ω ↦ q.1.1) := measurable_fst.comp measurable_fst
  have hlvl : Measurable (fun q : Ω ↦ q.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hzero : Measurable (fun q : Ω ↦ q.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hrem : Measurable (fun q : Ω ↦ q.1.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hact : Measurable (fun q : Ω ↦ stateAction hm (decodeState m q.1)) := by
    have hfun : (fun q : Ω ↦ stateAction hm (decodeState m q.1)) =
        (fun l : ℕ ↦
          if l = 0 then (none : ExpAction m) else some ⟨min (l - 1) (m - 1), by omega⟩) ∘
          (fun q : Ω ↦ q.1.2.1) := by
      funext q; rw [stateAction_apply]; rfl
    rw [hfun]
    exact (measurable_of_countable _).comp hlvl
  have hobs : Measurable (fun q : Ω ↦ stepObs (stateAction hm (decodeState m q.1)) q.2) := by
    classical
    intro S hS
    have hpre :
        (fun q : Ω ↦ stepObs (stateAction hm (decodeState m q.1)) q.2) ⁻¹' S =
          (if (none : Option ((i : Fin m) × 𝓧 i)) ∈ S then
            {q : Ω | stateAction hm (decodeState m q.1) = none} else ∅) ∪
          ⋃ i : Fin m,
            {q : Ω | stateAction hm (decodeState m q.1) = some i} ∩
              ((fun q : Ω ↦ (some ⟨i, q.2 i⟩ : Option ((j : Fin m) × 𝓧 j))) ⁻¹' S) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      have hiff_none :
          q ∈ (if (none : Option ((i : Fin m) × 𝓧 i)) ∈ S then
              {q : Ω | stateAction hm (decodeState m q.1) = none} else ∅) ↔
            ((none : Option ((i : Fin m) × 𝓧 i)) ∈ S ∧
              stateAction hm (decodeState m q.1) = none) := by
        split_ifs with h <;> simp [h]
      rw [hiff_none]
      cases hact_q : stateAction hm (decodeState m q.1) with
      | none => simp [stepObs_none]
      | some i => simp [stepObs_some]
    rw [hpre]
    refine MeasurableSet.union ?_ ?_
    · split_ifs
      · exact hact Option.measurableSet_none
      · exact MeasurableSet.empty
    · refine MeasurableSet.iUnion fun i ↦ ?_
      have hsome_i : MeasurableSet ({some i} : Set (ExpAction m)) := by
        simpa using
          Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton i)
      have hsome : Measurable (fun q : Ω ↦ (some ⟨i, q.2 i⟩ : Option ((j : Fin m) × 𝓧 j))) :=
        (Option.measurable_some.comp (measurable_sigmaMk_fin i)).comp
          ((measurable_pi_apply i).comp measurable_snd)
      exact MeasurableSet.inter (hact hsome_i) (hsome hS)
  have hs_meas : LocalMeasState inferInstance (fun q : Ω ↦ decodeState m q.1) :=
    ⟨hstat, hlvl, fun j ↦ (measurable_pi_apply j).comp hzero,
      fun j ↦ (measurable_pi_apply j).comp hrem⟩
  have hstep := localMeasState_stepState hm p hllr hs_meas hobs
  exact hstep.1.prodMk (hstep.2.1.prodMk ((measurable_pi_iff.mpr hstep.2.2.1).prodMk
    (measurable_pi_iff.mpr hstep.2.2.2)))

private lemma measurable_mercStateFrom_tuple {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) :
    ∀ u : ℕ,
      let ℳS : MeasurableSpace StateTuple := inferInstance
      let X : ℕ → ExpSample m 𝓧 → ∀ i : Fin m, 𝓧 i := fun k ω ↦ ω k
      Measurable[ℳS.prod (TauCeti.Probability.blockSigma X (Set.Iio u))]
        (fun q : StateTuple × ExpSample m 𝓧 ↦
          encodeState (mercStateFrom hm p llrFn (decodeState m q.1) q.2 u))
  | 0 => by
    dsimp only
    have hfun :
        (fun q : StateTuple × ExpSample m 𝓧 ↦
          encodeState (mercStateFrom hm p llrFn (decodeState m q.1) q.2 0)) =
        Prod.fst := by
      funext q; rw [mercStateFrom_zero]; rfl
    rw [hfun]
    exact measurable_fst
  | u + 1 => by
    dsimp only
    let ℳS : MeasurableSpace StateTuple := inferInstance
    let X : ℕ → ExpSample m 𝓧 → ∀ i : Fin m, 𝓧 i := fun k ω ↦ ω k
    let ℳu := ℳS.prod (TauCeti.Probability.blockSigma X (Set.Iio (u + 1)))
    have hle : ℳS.prod (TauCeti.Probability.blockSigma X (Set.Iio u)) ≤ ℳu :=
      MeasurableSpace.prod_mono le_rfl
        (TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio (Nat.le_succ u)))
    have hprev :
        Measurable[ℳu]
          (fun q : StateTuple × ExpSample m 𝓧 ↦
            encodeState (mercStateFrom hm p llrFn (decodeState m q.1) q.2 u)) :=
      (measurable_mercStateFrom_tuple hm p hllr u).mono hle le_rfl
    have hobs : Measurable[ℳu] (fun q : StateTuple × ExpSample m 𝓧 ↦ q.2 u) :=
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X)
        (Set.mem_Iio.mpr (Nat.lt_succ_self u))).comp measurable_snd
    have hfun :
        (fun q : StateTuple × ExpSample m 𝓧 ↦
          encodeState (mercStateFrom hm p llrFn (decodeState m q.1) q.2 (u + 1))) =
        (fun z : StateTuple × (∀ i : Fin m, 𝓧 i) ↦ stepTuple hm p llrFn z.1 z.2) ∘
          (fun q : StateTuple × ExpSample m 𝓧 ↦
            (encodeState (mercStateFrom hm p llrFn (decodeState m q.1) q.2 u), q.2 u)) := by
      funext q
      rw [mercStateFrom_succ]
      rfl
    rw [hfun]
    exact (measurable_stepTuple hm p hllr).comp (hprev.prodMk hobs)

private lemma measurable_mercStateFrom_blockSigma {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i))
    (s₀ : MERCUSUMState m) (u : ℕ) :
    Measurable[TauCeti.Probability.blockSigma (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio u)]
      (fun ω : ExpSample m 𝓧 ↦ encodeState (mercStateFrom hm p llrFn s₀ ω u)) := by
  have hcomp :
      (fun ω : ExpSample m 𝓧 ↦ encodeState (mercStateFrom hm p llrFn s₀ ω u)) =
      (fun q : StateTuple × ExpSample m 𝓧 ↦
        encodeState (mercStateFrom hm p llrFn (decodeState m q.1) q.2 u)) ∘
        (fun ω : ExpSample m 𝓧 ↦ (encodeState s₀, ω)) := by
    funext ω; rfl
  rw [hcomp]
  exact (measurable_mercStateFrom_tuple hm p hllr u).comp
    (measurable_const.prodMk measurable_id)

/-- Block measurability of `(mercStateFrom hm p llrFn s₀ ω u).stat` with respect to
coordinates `< u`. -/
theorem measurable_mercStateFrom_stat_blockSigma {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i))
    (s₀ : MERCUSUMState m) (u : ℕ) :
    Measurable[TauCeti.Probability.blockSigma (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio u)]
      (fun ω : ExpSample m 𝓧 ↦ (mercStateFrom hm p llrFn s₀ ω u).stat) :=
  measurable_fst.comp (measurable_mercStateFrom_blockSigma hm p hllr s₀ u)

/-- Block measurability of `(mercStateFrom hm p llrFn s₀ ω u).lvl` with respect to
coordinates `< u`. -/
theorem measurable_mercStateFrom_lvl_blockSigma {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i))
    (s₀ : MERCUSUMState m) (u : ℕ) :
    Measurable[TauCeti.Probability.blockSigma (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio u)]
      (fun ω : ExpSample m 𝓧 ↦ (mercStateFrom hm p llrFn s₀ ω u).lvl) :=
  measurable_fst.comp (measurable_snd.comp (measurable_mercStateFrom_blockSigma hm p hllr s₀ u))

/-- Measurability criterion for `WithTop ℕ`-valued functions via `{ω | f ω ≤ n}`. -/
theorem measurable_withTop_nat_of_le {Ω : Type*} [MeasurableSpace Ω] {f : Ω → WithTop ℕ}
    (hle : ∀ n : ℕ, MeasurableSet {ω | f ω ≤ (n : WithTop ℕ)}) : Measurable f := by
  intro S _
  have hpre : f ⁻¹' S = ⋃ a ∈ S, f ⁻¹' {a} := by ext ω; simp
  rw [hpre]
  refine MeasurableSet.biUnion S.to_countable fun a _ ↦ ?_
  induction a using WithTop.recTopCoe with
  | top =>
    have heq : f ⁻¹' {⊤} = (⋃ n : ℕ, {ω | f ω ≤ (n : WithTop ℕ)})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_exists]
      induction hf : f ω using WithTop.recTopCoe with
      | top => simp
      | coe k =>
        exact ⟨fun h ↦ False.elim (WithTop.coe_ne_top h), fun h ↦ False.elim (h k le_rfl)⟩
    rw [heq]
    exact (MeasurableSet.iUnion hle).compl
  | coe n =>
    cases n with
    | zero =>
      have heq : f ⁻¹' {WithTop.some 0} = {ω | f ω ≤ ((0 : ℕ) : WithTop ℕ)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          ← ENat.some_eq_natCast]
        induction hf : f ω using WithTop.recTopCoe with
        | top => simp
        | coe k => simp
      rw [heq]
      exact hle 0
    | succ n =>
      have heq : f ⁻¹' {WithTop.some (n + 1)} =
          {ω | f ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} \ {ω | f ω ≤ (n : WithTop ℕ)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
          ← ENat.some_eq_natCast]
        induction hf : f ω using WithTop.recTopCoe with
        | top =>
          exact ⟨fun h ↦ False.elim (WithTop.top_ne_coe h),
            fun ⟨h, _⟩ ↦ False.elim (WithTop.coe_ne_top (top_le_iff.mp h))⟩
        | coe k => simp only [WithTop.coe_eq_coe, WithTop.coe_le_coe]; omega
      rw [heq]
      exact (hle (n + 1)).diff (hle n)

/-- Canonical top-level `m`E-RCUSUM state with statistic `x` at level `m`. -/
def topState (m : ℕ) (x : ℝ) : MERCUSUMState m :=
  { stat := x, lvl := m, zeroLvl := fun _ ↦ 0, rem := fun _ ↦ 0 }

theorem topState_def (m : ℕ) (x : ℝ) :
    topState m x = { stat := x, lvl := m, zeroLvl := fun _ ↦ 0, rem := fun _ ↦ 0 } := by
  rw [topState]

@[simp] theorem topState_stat (m : ℕ) (x : ℝ) : (topState m x).stat = x := by
  rw [topState_def]

@[simp] theorem topState_lvl (m : ℕ) (x : ℝ) : (topState m x).lvl = m := by
  rw [topState_def]

@[simp] theorem topState_zeroLvl (m : ℕ) (x : ℝ) (j : ℕ) : (topState m x).zeroLvl j = 0 := by
  rw [topState_def]

@[simp] theorem topState_rem (m : ℕ) (x : ℝ) (j : ℕ) : (topState m x).rem j = 0 := by
  rw [topState_def]

/-- Joint measurability of `ENat.toENNReal (mercStopTimeFrom hm p llrFn (topState m (max 0 x)) ω)`
on `ℝ × ExpSample m 𝓧`. -/
theorem measurable_toENNReal_mercStopTimeFrom_topState {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) :
    Measurable (fun q : ℝ × ExpSample m 𝓧 ↦
      ENat.toENNReal (mercStopTimeFrom hm p llrFn (topState m (max 0 q.1)) q.2)) := by
  let X : ℕ → ExpSample m 𝓧 → ∀ i : Fin m, 𝓧 i := fun k ω ↦ ω k
  have hstat_meas : ∀ k : ℕ, Measurable (fun q : ℝ × ExpSample m 𝓧 ↦
      (mercStateFrom hm p llrFn (topState m (max 0 q.1)) q.2 k).stat) := by
    intro k
    have htop_enc : Measurable (fun q : ℝ × ExpSample m 𝓧 ↦
        encodeState (topState m (max 0 q.1))) :=
      (measurable_const.max measurable_fst).prodMk
        (measurable_const.prodMk (measurable_const.prodMk measurable_const))
    have hblock_le : TauCeti.Probability.blockSigma X (Set.Iio k) ≤
        (inferInstance : MeasurableSpace (ExpSample m 𝓧)) :=
      TauCeti.Probability.blockSigma_le (Set.Iio k) fun _ _ ↦ measurable_pi_apply _
    have hmono :
        (inferInstance : MeasurableSpace StateTuple).prod
            (TauCeti.Probability.blockSigma X (Set.Iio k)) ≤
          (inferInstance : MeasurableSpace (StateTuple × ExpSample m 𝓧)) :=
      MeasurableSpace.prod_mono le_rfl hblock_le
    have htup : Measurable (fun q : ℝ × ExpSample m 𝓧 ↦
        encodeState (mercStateFrom hm p llrFn (topState m (max 0 q.1)) q.2 k)) :=
      ((measurable_mercStateFrom_tuple hm p hllr k).mono hmono le_rfl).comp
        (htop_enc.prodMk measurable_snd)
    exact measurable_fst.comp htup
  have hstop_meas : Measurable (fun q : ℝ × ExpSample m 𝓧 ↦
      mercStopTimeFrom hm p llrFn (topState m (max 0 q.1)) q.2) := by
    refine measurable_withTop_nat_of_le fun n ↦ ?_
    have heq :
        {q : ℝ × ExpSample m 𝓧 |
          mercStopTimeFrom hm p llrFn (topState m (max 0 q.1)) q.2 ≤ (n : WithTop ℕ)} =
        ⋃ k ∈ Finset.Icc 1 n,
          {q : ℝ × ExpSample m 𝓧 |
            p.A ≤ (mercStateFrom hm p llrFn (topState m (max 0 q.1)) q.2 k).stat} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
      rw [mercStopTimeFrom_le_iff]
      exact ⟨fun ⟨k, hkn, hk1, hkA⟩ ↦ ⟨k, ⟨hk1, hkn⟩, hkA⟩,
        fun ⟨k, ⟨hk1, hkn⟩, hkA⟩ ↦ ⟨k, hkn, hk1, hkA⟩⟩
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_le measurable_const (hstat_meas k)
  exact (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hstop_meas

end StateMeasurability

/-! ### Cycle Drop/Reset Events, Truncated Majorant Measurability, and Block Decomposition -/

section BlockMeasurability

/-- Top-experiment log-likelihood increment process at step `k`. -/
def ZTop {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (k : ℕ) (ω : ExpSample m 𝓧) : ℝ :=
  llrFn ⟨m - 1, by omega⟩ (ω k ⟨m - 1, by omega⟩)

theorem ZTop_def {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) :
    ZTop hm llrFn = fun k ω ↦ llrFn ⟨m - 1, by omega⟩ (ω k ⟨m - 1, by omega⟩) := by
  rfl

@[simp] theorem ZTop_apply {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (k : ℕ) (ω : ExpSample m 𝓧) :
    ZTop hm llrFn k ω = llrFn ⟨m - 1, by omega⟩ (ω k ⟨m - 1, by omega⟩) := by
  rw [ZTop]

private lemma shift_measurable_blockSigma {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (r u : ℕ) :
    let X : ℕ → ExpSample m 𝓧 → ∀ i : Fin m, 𝓧 i := fun k ω ↦ ω k
    @Measurable _ _ (TauCeti.Probability.blockSigma X (Set.Iio (r + u)))
      (TauCeti.Probability.blockSigma X (Set.Iio u))
      (fun (ω : ExpSample m 𝓧) (k : ℕ) ↦ ω (r + k)) := by
  dsimp only
  rw [TauCeti.Probability.blockSigma_eq_comap_restrict (S := Set.Iio u)]
  refine Measurable.of_comap_le ?_
  rw [MeasurableSpace.comap_comp]
  have hres :
      @Measurable _ _ (TauCeti.Probability.blockSigma
          (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio (r + u))) inferInstance
        (fun (ω : ExpSample m 𝓧) (i : Set.Iio u) ↦ ω (r + i.1)) :=
    @Measurable.of_eval _ _ _
      (TauCeti.Probability.blockSigma (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio (r + u)))
      (fun _ ↦ inferInstance) _ fun (i : Set.Iio u) ↦
      TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.mem_Iio.mpr (Nat.add_lt_add_left i.2 r))
  exact hres.comap_le

private lemma measurable_ZTop_blockSigma {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) {llrFn : ∀ i : Fin m, 𝓧 i → ℝ}
    (hllr : ∀ i : Fin m, Measurable (llrFn i)) {k u : ℕ} (hku : k < u) :
    Measurable[TauCeti.Probability.blockSigma (fun j (ω : ExpSample m 𝓧) ↦ ω j) (Set.Iio u)]
      (ZTop hm llrFn k) := by
  have hiTop : Measurable (llrFn ⟨m - 1, by omega⟩) := hllr ⟨m - 1, by omega⟩
  have hcoord := TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun j (ω : ExpSample m 𝓧) ↦ ω j) (Set.mem_Iio.mpr hku)
  have htop :
      Measurable[TauCeti.Probability.blockSigma (fun j (ω : ExpSample m 𝓧) ↦ ω j) (Set.Iio u)]
        (fun ω : ExpSample m 𝓧 ↦ ω k ⟨m - 1, by omega⟩) :=
    (measurable_pi_apply (⟨m - 1, by omega⟩ : Fin m)).comp hcoord
  have hfun : ZTop hm llrFn k = fun ω ↦ llrFn ⟨m - 1, by omega⟩ (ω k ⟨m - 1, by omega⟩) := by
    funext ω; rw [ZTop_apply]
  rw [hfun]
  exact hiTop.comp htop

private lemma measurable_cusumFrom_blockSigma {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) {llrFn : ∀ i : Fin m, 𝓧 i → ℝ}
    (hllr : ∀ i : Fin m, Measurable (llrFn i)) (x : ℝ) :
    ∀ u : ℕ,
      Measurable[TauCeti.Probability.blockSigma (fun j (ω : ExpSample m 𝓧) ↦ ω j) (Set.Iio u)]
        (fun ω ↦ cusumFrom x (ZTop hm llrFn) u ω)
  | 0 => by simp [cusumFrom_zero, measurable_const]
  | u + 1 => by
    have hprev := (measurable_cusumFrom_blockSigma hm hllr x u).mono
      (TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio (Nat.le_succ u))) le_rfl
    have hZ := measurable_ZTop_blockSigma hm hllr (Nat.lt_succ_self u)
    have hfun : (fun ω ↦ cusumFrom x (ZTop hm llrFn) (u + 1) ω) =
        fun ω ↦ max (cusumFrom x (ZTop hm llrFn) u ω + ZTop hm llrFn u ω) 0 := by
      funext ω; rw [cusumFrom_succ]
    rw [hfun]
    exact (hprev.add hZ).max measurable_const

/-- Measurability of `ENat.toENNReal (cusumFromStopTime x (ZTop hm llrFn) A ω)`. -/
theorem measurable_cusumFromStopTime {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) {llrFn : ∀ i : Fin m, 𝓧 i → ℝ}
    (hllr : ∀ i : Fin m, Measurable (llrFn i)) (x A : ℝ) :
    Measurable (fun ω : ExpSample m 𝓧 ↦
      ENat.toENNReal (cusumFromStopTime x (ZTop hm llrFn) A ω)) := by
  refine (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp ?_
  refine measurable_withTop_nat_of_le fun n ↦ ?_
  have heq :
      {ω : ExpSample m 𝓧 | cusumFromStopTime x (ZTop hm llrFn) A ω ≤ (n : WithTop ℕ)} =
        ⋃ k ∈ Finset.Icc 1 n, {ω | A ≤ cusumFrom x (ZTop hm llrFn) k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    rw [cusumFromStopTime_le_iff]
    exact ⟨fun ⟨k, hkn, hk1, hkA⟩ ↦ ⟨k, ⟨hk1, hkn⟩, hkA⟩,
      fun ⟨k, ⟨hk1, hkn⟩, hkA⟩ ↦ ⟨k, hkn, hk1, hkA⟩⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun k _ ↦ ?_
  have hmeas : Measurable (fun ω ↦ cusumFrom x (ZTop hm llrFn) k ω) :=
    (measurable_cusumFrom_blockSigma hm hllr x k).mono
      (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ measurable_pi_apply _) le_rfl
  exact measurableSet_le measurable_const hmeas

private lemma measurableSet_firstDropTime_eq_blockSigma {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i))
    (s₀ : MERCUSUMState m) {r : ℕ} (hr : 1 ≤ r) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio r)]
      {ω : ExpSample m 𝓧 | firstDropTime hm p llrFn s₀ ω = (r : WithTop ℕ)} := by
  let X : ℕ → ExpSample m 𝓧 → ∀ i : Fin m, 𝓧 i := fun k ω ↦ ω k
  have hlvl_u : ∀ u ≤ r,
      Measurable[TauCeti.Probability.blockSigma X (Set.Iio r)]
        (fun ω : ExpSample m 𝓧 ↦ (mercStateFrom hm p llrFn s₀ ω u).lvl) := fun u hu ↦
    (measurable_mercStateFrom_lvl_blockSigma hm p hllr s₀ u).mono
      (TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio hu)) le_rfl
  have heq :
      {ω : ExpSample m 𝓧 | firstDropTime hm p llrFn s₀ ω = (r : WithTop ℕ)} =
        {ω | (mercStateFrom hm p llrFn s₀ ω r).lvl < m} ∩
          ⋂ j ∈ Finset.Ico 1 r, {ω | m ≤ (mercStateFrom hm p llrFn s₀ ω j).lvl} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ico]
    rw [firstDropTime_eq_coe_iff]
    exact ⟨fun ⟨⟨_, hlt⟩, hge⟩ ↦ ⟨hlt, fun j ⟨hj1, hjr⟩ ↦ hge j hjr hj1⟩,
      fun ⟨hlt, hge⟩ ↦ ⟨⟨hr, hlt⟩, fun j hjr hj1 ↦ hge j ⟨hj1, hjr⟩⟩⟩
  rw [heq]
  refine MeasurableSet.inter (hlvl_u r le_rfl measurableSet_Iio) ?_
  exact Finset.measurableSet_biInter _ fun j hj ↦
    hlvl_u j (Finset.mem_Ico.mp hj).2.le measurableSet_Ici

private lemma measurableSet_cusumFromStopTime_lt_blockSigma {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) {llrFn : ∀ i : Fin m, 𝓧 i → ℝ}
    (hllr : ∀ i : Fin m, Measurable (llrFn i)) (x A : ℝ) {r : ℕ} (_ : 1 ≤ r) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio r)]
      {ω : ExpSample m 𝓧 | cusumFromStopTime x (ZTop hm llrFn) A ω < (r : WithTop ℕ)} := by
  have heq :
      {ω : ExpSample m 𝓧 | cusumFromStopTime x (ZTop hm llrFn) A ω < (r : WithTop ℕ)} =
        ⋃ k ∈ Finset.Icc 1 (r - 1), {ω | A ≤ cusumFrom x (ZTop hm llrFn) k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    have hlt_le :
        cusumFromStopTime x (ZTop hm llrFn) A ω < (r : WithTop ℕ) ↔
          cusumFromStopTime x (ZTop hm llrFn) A ω ≤ ((r - 1 : ℕ) : WithTop ℕ) := by
      induction hc : cusumFromStopTime x (ZTop hm llrFn) A ω using WithTop.recTopCoe with
      | top => simp
      | coe c =>
        simp only [← ENat.some_eq_natCast, WithTop.coe_lt_coe, WithTop.coe_le_coe]
        omega
    rw [hlt_le, cusumFromStopTime_le_iff]
    exact ⟨fun ⟨k, hkr, hk1, hkA⟩ ↦ ⟨k, ⟨hk1, hkr⟩, hkA⟩,
      fun ⟨k, ⟨hk1, hkr⟩, hkA⟩ ↦ ⟨k, hkr, hk1, hkA⟩⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
  have hk_le : k ≤ r := (Finset.mem_Icc.mp hk).2.trans (Nat.sub_le r 1)
  have hk_meas := (measurable_cusumFrom_blockSigma hm hllr x k).mono
    (TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio hk_le)) le_rfl
  exact @measurableSet_le ℝ (ExpSample m 𝓧) _ _ _ (TauCeti.Probability.blockSigma _ _) _ _ _ _ _
    (measurable_const (a := A)) hk_meas

/-- Block measurability of `{ω | firstResetTime ... = d}` with respect to coordinates
`< r₁ + d`. -/
theorem measurableSet_firstResetTime_eq_blockSigma {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i))
    (s₀ : MERCUSUMState m) (r₁ : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    MeasurableSet[
      TauCeti.Probability.blockSigma (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio (r₁ + d))]
      {ω : ExpSample m 𝓧 |
        firstResetTime hm p llrFn (mercStateFrom hm p llrFn s₀ ω r₁)
          (fun k ↦ ω (r₁ + k)) = d} := by
  let X : ℕ → ExpSample m 𝓧 → ∀ i : Fin m, 𝓧 i := fun k ω ↦ ω k
  have hlvl_u : ∀ u ≤ d,
      Measurable[TauCeti.Probability.blockSigma X (Set.Iio (r₁ + d))]
        (fun ω : ExpSample m 𝓧 ↦
          (mercStateFrom hm p llrFn (mercStateFrom hm p llrFn s₀ ω r₁)
            (fun k ↦ ω (r₁ + k)) u).lvl) := by
    intro u hu
    have hs₁ : Measurable[TauCeti.Probability.blockSigma X (Set.Iio (r₁ + d))]
        (fun ω : ExpSample m 𝓧 ↦ encodeState (mercStateFrom hm p llrFn s₀ ω r₁)) :=
      (measurable_mercStateFrom_blockSigma hm p hllr s₀ r₁).mono
        (TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio (by omega))) le_rfl
    have hsh :
        @Measurable _ _ (TauCeti.Probability.blockSigma X (Set.Iio (r₁ + d)))
          (TauCeti.Probability.blockSigma X (Set.Iio u))
          (fun (ω : ExpSample m 𝓧) (k : ℕ) ↦ ω (r₁ + k)) :=
      (shift_measurable_blockSigma r₁ u).mono
        (TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio (by omega))) le_rfl
    have htup := (measurable_mercStateFrom_tuple hm p hllr u).comp (hs₁.prodMk hsh)
    exact measurable_fst.comp (measurable_snd.comp htup)
  have heq :
      {ω : ExpSample m 𝓧 |
        firstResetTime hm p llrFn (mercStateFrom hm p llrFn s₀ ω r₁)
          (fun k ↦ ω (r₁ + k)) = d} =
        {ω | (mercStateFrom hm p llrFn (mercStateFrom hm p llrFn s₀ ω r₁)
          (fun k ↦ ω (r₁ + k)) d).lvl = m} ∩
        ⋂ u ∈ Finset.Ico 1 d,
          {ω | (mercStateFrom hm p llrFn (mercStateFrom hm p llrFn s₀ ω r₁)
            (fun k ↦ ω (r₁ + k)) u).lvl ≠ m} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ico]
    exact firstResetTime_eq_iff hm p llrFn _ _ hd
  rw [heq]
  refine MeasurableSet.inter ((hlvl_u d le_rfl) (measurableSet_singleton m)) ?_
  refine Finset.measurableSet_biInter _ fun u hu ↦ ?_
  exact ((hlvl_u u (Finset.mem_Ico.mp hu).2.le) (measurableSet_singleton m)).compl

/-- Sample paths stopping at the top level before any drop below level `m`. -/
def goodDropSet {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m) : Set (ExpSample m 𝓧) :=
  {ω | firstDropTime hm p llrFn s₀ ω = ⊤} ∪
    ⋃ r₁ : ℕ, if 1 ≤ r₁ then
      {ω | firstDropTime hm p llrFn s₀ ω = (r₁ : WithTop ℕ) ∧
        cusumFromStopTime s₀.stat (ZTop hm llrFn) p.A ω < (r₁ : WithTop ℕ)}
    else ∅

theorem goodDropSet_def {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m) :
    goodDropSet hm p llrFn s₀ =
      {ω | firstDropTime hm p llrFn s₀ ω = ⊤} ∪
        ⋃ r₁ : ℕ, if 1 ≤ r₁ then
          {ω | firstDropTime hm p llrFn s₀ ω = (r₁ : WithTop ℕ) ∧
            cusumFromStopTime s₀.stat (ZTop hm llrFn) p.A ω < (r₁ : WithTop ℕ)}
        else ∅ := by
  rw [goodDropSet]

theorem mem_goodDropSet_iff {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m) (ω : ExpSample m 𝓧) :
    ω ∈ goodDropSet hm p llrFn s₀ ↔
      firstDropTime hm p llrFn s₀ ω = ⊤ ∨
        ∃ r₁ : ℕ, 1 ≤ r₁ ∧ firstDropTime hm p llrFn s₀ ω = (r₁ : WithTop ℕ) ∧
          cusumFromStopTime s₀.stat (ZTop hm llrFn) p.A ω < (r₁ : WithTop ℕ) := by
  rw [goodDropSet_def]
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro (htop | ⟨r₁, hr₁⟩)
    · exact Or.inl htop
    · by_cases h1 : 1 ≤ r₁
      · simp only [h1, ↓reduceIte, Set.mem_ofPred_eq] at hr₁
        exact Or.inr ⟨r₁, h1, hr₁⟩
      · simp only [h1, ↓reduceIte, Set.mem_empty_iff_false] at hr₁
  · rintro (htop | ⟨r₁, h1, hdrop, hlt⟩)
    · exact Or.inl htop
    · exact Or.inr ⟨r₁, by simp only [h1, ↓reduceIte]; exact ⟨hdrop, hlt⟩⟩

/-- Sample paths whose first drop below level `m` occurs at step `r₁` before the top-level
CUSUM stops. -/
def dropSet {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m) (r₁ : ℕ) :
    Set (ExpSample m 𝓧) :=
  {ω | firstDropTime hm p llrFn s₀ ω = (r₁ : WithTop ℕ) ∧
    ¬ cusumFromStopTime s₀.stat (ZTop hm llrFn) p.A ω < (r₁ : WithTop ℕ)}

theorem dropSet_def {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m) (r₁ : ℕ) :
    dropSet hm p llrFn s₀ r₁ =
      {ω | firstDropTime hm p llrFn s₀ ω = (r₁ : WithTop ℕ) ∧
        ¬ cusumFromStopTime s₀.stat (ZTop hm llrFn) p.A ω < (r₁ : WithTop ℕ)} := by
  rw [dropSet]

theorem mem_dropSet_iff {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m) (r₁ : ℕ) (ω : ExpSample m 𝓧) :
    ω ∈ dropSet hm p llrFn s₀ r₁ ↔
      firstDropTime hm p llrFn s₀ ω = (r₁ : WithTop ℕ) ∧
        ¬ cusumFromStopTime s₀.stat (ZTop hm llrFn) p.A ω < (r₁ : WithTop ℕ) := by
  rw [dropSet_def]; rfl

/-- Sample paths in `dropSet hm p llrFn s₀ r₁` whose post-drop reset duration is `d`. -/
def dropResetSet {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m) (r₁ d : ℕ) :
    Set (ExpSample m 𝓧) :=
  dropSet hm p llrFn s₀ r₁ ∩
    {ω | firstResetTime hm p llrFn (mercStateFrom hm p llrFn s₀ ω r₁)
      (fun k ↦ ω (r₁ + k)) = d}

theorem dropResetSet_def {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m) (r₁ d : ℕ) :
    dropResetSet hm p llrFn s₀ r₁ d =
      dropSet hm p llrFn s₀ r₁ ∩
        {ω | firstResetTime hm p llrFn (mercStateFrom hm p llrFn s₀ ω r₁)
          (fun k ↦ ω (r₁ + k)) = d} := by
  rw [dropResetSet]

theorem mem_dropResetSet_iff {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m) (p : MERCUSUMParams m)
    (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m) (r₁ d : ℕ)
    (ω : ExpSample m 𝓧) :
    ω ∈ dropResetSet hm p llrFn s₀ r₁ d ↔
      ω ∈ dropSet hm p llrFn s₀ r₁ ∧
        firstResetTime hm p llrFn (mercStateFrom hm p llrFn s₀ ω r₁)
          (fun k ↦ ω (r₁ + k)) = d := by
  rw [dropResetSet_def]; rfl

/-- Block measurability of `dropSet hm p llrFn s₀ r₁` with respect to coordinates `< r₁`. -/
theorem measurableSet_dropSet_blockSigma {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i))
    (s₀ : MERCUSUMState m) {r₁ : ℕ} (hr₁ : 1 ≤ r₁) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio r₁)]
      (dropSet hm p llrFn s₀ r₁) := by
  rw [dropSet_def]
  exact (measurableSet_firstDropTime_eq_blockSigma hm p hllr s₀ hr₁).inter
    (measurableSet_cusumFromStopTime_lt_blockSigma hm hllr s₀.stat p.A hr₁).compl

/-- Block measurability of `dropResetSet hm p llrFn s₀ r₁ d` with respect to coordinates
`< r₁ + d`. -/
theorem measurableSet_dropResetSet_blockSigma {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i))
    (s₀ : MERCUSUMState m) {r₁ d : ℕ} (hr₁ : 1 ≤ r₁) (hd : 1 ≤ d) :
    MeasurableSet[
      TauCeti.Probability.blockSigma (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio (r₁ + d))]
      (dropResetSet hm p llrFn s₀ r₁ d) := by
  rw [dropResetSet_def]
  exact (TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio (Nat.le_add_right r₁ d)) _
    (measurableSet_dropSet_blockSigma hm p hllr s₀ hr₁)).inter
    (measurableSet_firstResetTime_eq_blockSigma hm p hllr s₀ r₁ hd)

/-- Ambient measurability of `goodDropSet hm p llrFn s₀`. -/
theorem measurableSet_goodDropSet {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i))
    (s₀ : MERCUSUMState m) :
    MeasurableSet (goodDropSet hm p llrFn s₀) := by
  rw [goodDropSet_def]
  have hle : ∀ r₁ : ℕ,
      TauCeti.Probability.blockSigma (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio r₁) ≤
        (inferInstance : MeasurableSpace (ExpSample m 𝓧)) := fun r₁ ↦
    TauCeti.Probability.blockSigma_le (Set.Iio r₁) fun _ _ ↦ measurable_pi_apply _
  have htop_eq :
      {ω : ExpSample m 𝓧 | firstDropTime hm p llrFn s₀ ω = ⊤} =
        (⋃ r₁ : ℕ, if 1 ≤ r₁ then
          {ω : ExpSample m 𝓧 | firstDropTime hm p llrFn s₀ ω = (r₁ : WithTop ℕ)} else ∅)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists,
      ← ENat.some_eq_natCast]
    cases h : firstDropTime hm p llrFn s₀ ω with
    | top => simp [h]
    | coe r₁ =>
      have hr₁ : 1 ≤ r₁ := ((firstDropTime_eq_coe_iff hm p llrFn s₀ r₁ ω).mp
        (by simpa only [← ENat.some_eq_natCast] using h)).1.1
      simp only [WithTop.coe_ne_top, false_iff, not_forall, not_not]
      exact ⟨r₁, by simp [hr₁, h]⟩
  have htop_meas : MeasurableSet {ω : ExpSample m 𝓧 | firstDropTime hm p llrFn s₀ ω = ⊤} := by
    rw [htop_eq]
    refine MeasurableSet.compl (MeasurableSet.iUnion fun r₁ ↦ ?_)
    by_cases hr₁ : 1 ≤ r₁
    · simp only [hr₁, ↓reduceIte]
      exact hle r₁ _ (measurableSet_firstDropTime_eq_blockSigma hm p hllr s₀ hr₁)
    · simp only [hr₁, ↓reduceIte]
      exact MeasurableSet.empty
  refine htop_meas.union (MeasurableSet.iUnion fun r₁ ↦ ?_)
  by_cases hr₁ : 1 ≤ r₁
  · simp only [hr₁, ↓reduceIte]
    exact hle r₁ _ ((measurableSet_firstDropTime_eq_blockSigma hm p hllr s₀ hr₁).inter
      (measurableSet_cusumFromStopTime_lt_blockSigma hm hllr s₀.stat p.A hr₁))
  · simp only [hr₁, ↓reduceIte]
    exact MeasurableSet.empty

theorem disjoint_goodDropSet_dropSet {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m) (r₁ : ℕ) :
    Disjoint (goodDropSet hm p llrFn s₀) (dropSet hm p llrFn s₀ r₁) := by
  rw [Set.disjoint_left]
  intro ω hgood hdrop
  rw [mem_goodDropSet_iff] at hgood
  rw [mem_dropSet_iff] at hdrop
  rcases hgood with htop | ⟨r', _, hdrop', hlt'⟩
  · rw [htop] at hdrop
    exact WithTop.top_ne_coe hdrop.1
  · have heq : r' = r₁ := WithTop.coe_eq_coe.mp (hdrop'.symm.trans hdrop.1)
    subst heq
    exact hdrop.2 hlt'

theorem pairwiseDisjoint_dropSet {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m) :
    Pairwise (Function.onFun Disjoint (dropSet hm p llrFn s₀)) := by
  intro r₁ r₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  rw [mem_dropSet_iff] at h₁ h₂
  exact hne (WithTop.coe_eq_coe.mp (h₁.1.symm.trans h₂.1))

theorem pairwiseDisjoint_dropResetSet {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) (s₀ : MERCUSUMState m) (r₁ : ℕ) :
    Pairwise (Function.onFun Disjoint (dropResetSet hm p llrFn s₀ r₁)) := by
  intro d₁ d₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  rw [mem_dropResetSet_iff] at h₁ h₂
  exact hne (h₁.2.symm.trans h₂.2)

theorem biUnion_dropResetSet_eq_dropSet {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s₀ : MERCUSUMState m}
    (hs₀ : ValidSubState p s₀) (r₁ : ℕ) :
    ⋃ d ∈ Finset.Icc 1 (sojournBound p.N (m - 1)), dropResetSet hm p llrFn s₀ r₁ d =
      dropSet hm p llrFn s₀ r₁ := by
  ext ω
  simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop, mem_dropResetSet_iff]
  refine ⟨fun ⟨_, _, hω, _⟩ ↦ hω, fun hω ↦ ?_⟩
  have hdrop := (mem_dropSet_iff hm p llrFn s₀ r₁ ω).mp hω
  obtain ⟨⟨_, hr₁_lt⟩, _⟩ := (firstDropTime_eq_coe_iff hm p llrFn s₀ r₁ ω).mp hdrop.1
  have hs₁_valid := validSubState_mercStateFrom hm p llrFn hs₀ ω r₁
  obtain ⟨hd1, hdK, _, _⟩ := firstResetTime_props hm p llrFn hs₁_valid hr₁_lt (fun k ↦ ω (r₁ + k))
  exact ⟨_, ⟨hd1, hdK⟩, hω, rfl⟩

/-- Piecewise indicator decomposition of `remStopTrunc hm p llrFn (n + 1) s₀` over the
first-drop/reset partition. -/
theorem remStopTrunc_succ_eq_piecewise {m : ℕ} {𝓧 : Fin m → Type*} (hm : 2 ≤ m)
    (p : MERCUSUMParams m) (llrFn : ∀ i : Fin m, 𝓧 i → ℝ) {s₀ : MERCUSUMState m}
    (hs₀ : ValidSubState p s₀) (n : ℕ) (ω : ExpSample m 𝓧) :
    remStopTrunc hm p llrFn (n + 1) s₀ ω =
      (goodDropSet hm p llrFn s₀).indicator
        (fun ω ↦ ENat.toENNReal (cusumFromStopTime s₀.stat (ZTop hm llrFn) p.A ω)) ω +
      ∑' r₁ : ℕ, ∑ d ∈ Finset.Icc 1 (sojournBound p.N (m - 1)),
        (dropResetSet hm p llrFn s₀ r₁ d).indicator
          (fun ω ↦ if 1 ≤ r₁ then (r₁ : ℝ≥0∞) + (sojournBound p.N (m - 1) : ℝ≥0∞) +
            remStopTrunc hm p llrFn n (mercInitState m) (fun k ↦ ω (r₁ + d + k)) else 0) ω := by
  rw [remStopTrunc_succ]
  cases hdrop : firstDropTime hm p llrFn s₀ ω with
  | top =>
    have hgood : ω ∈ goodDropSet hm p llrFn s₀ := (mem_goodDropSet_iff ..).mpr (Or.inl hdrop)
    have hnot : ∀ r₁ d, ω ∉ dropResetSet hm p llrFn s₀ r₁ d := fun r₁ d hd ↦
      (Set.disjoint_left.mp (disjoint_goodDropSet_dropSet hm p llrFn s₀ r₁) hgood)
        ((mem_dropResetSet_iff ..).mp hd).1
    simp [Set.indicator_of_mem hgood, Set.indicator_of_notMem, hnot]
    rfl
  | coe r₁ =>
    dsimp only
    have hr₁_pos : 1 ≤ r₁ := ((firstDropTime_eq_coe_iff hm p llrFn s₀ r₁ ω).mp hdrop).1.1
    have hr₁_lt : (mercStateFrom hm p llrFn s₀ ω r₁).lvl < m :=
      ((firstDropTime_eq_coe_iff hm p llrFn s₀ r₁ ω).mp hdrop).1.2
    by_cases hlt : cusumFromStopTime s₀.stat (ZTop hm llrFn) p.A ω < (r₁ : WithTop ℕ)
    · have hgood : ω ∈ goodDropSet hm p llrFn s₀ :=
        (mem_goodDropSet_iff ..).mpr (Or.inr ⟨r₁, hr₁_pos, hdrop, hlt⟩)
      have hnot : ∀ r' d', ω ∉ dropResetSet hm p llrFn s₀ r' d' := fun r' d' hd' ↦
        (Set.disjoint_left.mp (disjoint_goodDropSet_dropSet hm p llrFn s₀ r') hgood)
          ((mem_dropResetSet_iff ..).mp hd').1
      have hlt' : cusumFromStopTime s₀.stat
          (fun k (x : ExpSample m 𝓧) ↦ llrFn ⟨m - 1, by omega⟩ (x k ⟨m - 1, by omega⟩))
          p.A ω < (r₁ : WithTop ℕ) := by
        rwa [← ZTop_def hm llrFn]
      simp [hlt', Set.indicator_of_mem hgood, Set.indicator_of_notMem, hnot]
      rfl
    · have hnot_lt' : ¬ cusumFromStopTime s₀.stat
          (fun k (x : ExpSample m 𝓧) ↦ llrFn ⟨m - 1, by omega⟩ (x k ⟨m - 1, by omega⟩))
          p.A ω < (r₁ : WithTop ℕ) := by
        rwa [← ZTop_def hm llrFn]
      simp only [hnot_lt', ↓reduceIte]
      have hdrop_mem : ω ∈ dropSet hm p llrFn s₀ r₁ := (mem_dropSet_iff ..).mpr ⟨hdrop, hlt⟩
      have hnot_good : ω ∉ goodDropSet hm p llrFn s₀ := fun hgood ↦
        Set.disjoint_left.mp (disjoint_goodDropSet_dropSet hm p llrFn s₀ r₁) hgood hdrop_mem
      set d₀ := firstResetTime hm p llrFn (mercStateFrom hm p llrFn s₀ ω r₁) (fun k ↦ ω (r₁ + k))
      have hs₁_valid := validSubState_mercStateFrom hm p llrFn hs₀ ω r₁
      obtain ⟨hd1, hdK, _, _⟩ :=
        firstResetTime_props hm p llrFn hs₁_valid hr₁_lt (fun k ↦ ω (r₁ + k))
      have hd₀_mem : d₀ ∈ Finset.Icc 1 (sojournBound p.N (m - 1)) := Finset.mem_Icc.mpr ⟨hd1, hdK⟩
      have hmem_pair : ω ∈ dropResetSet hm p llrFn s₀ r₁ d₀ :=
        (mem_dropResetSet_iff ..).mpr ⟨hdrop_mem, rfl⟩
      rw [Set.indicator_of_notMem hnot_good, zero_add]
      rw [tsum_eq_single r₁ (fun r' hr' ↦ Finset.sum_eq_zero fun d' _ ↦ by
        have hnot : ω ∉ dropResetSet hm p llrFn s₀ r' d' := fun h ↦
          Set.disjoint_left.mp (pairwiseDisjoint_dropSet hm p llrFn s₀ hr'.symm) hdrop_mem
            ((mem_dropResetSet_iff ..).mp h).1
        simp [Set.indicator_of_notMem hnot])]
      rw [Finset.sum_eq_single d₀ (fun d' _ hd' ↦ by
        have hnot : ω ∉ dropResetSet hm p llrFn s₀ r₁ d' := fun h ↦
          Set.disjoint_left.mp (pairwiseDisjoint_dropResetSet hm p llrFn s₀ r₁ hd'.symm)
            hmem_pair h
        simp [Set.indicator_of_notMem hnot]) (fun h ↦ absurd hd₀_mem h)]
      rw [Set.indicator_of_mem hmem_pair]
      simp only [hr₁_pos, ↓reduceIte]

/-- Ambient measurability of `remStopTrunc hm p llrFn n s₀` for any valid sub-state `s₀`. -/
theorem measurable_remStopTrunc {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (hm : 2 ≤ m) (p : MERCUSUMParams m)
    {llrFn : ∀ i : Fin m, 𝓧 i → ℝ} (hllr : ∀ i : Fin m, Measurable (llrFn i)) :
    ∀ (n : ℕ) {s₀ : MERCUSUMState m}, ValidSubState p s₀ →
      Measurable (remStopTrunc hm p llrFn n s₀)
  | 0, s₀, _ => by
    have hfun : remStopTrunc hm p llrFn 0 s₀ = fun _ ↦ 0 :=
      funext fun ω ↦ remStopTrunc_zero hm p llrFn s₀ ω
    rw [hfun]
    exact measurable_const
  | n + 1, s₀, hs₀ => by
    have hfun : remStopTrunc hm p llrFn (n + 1) s₀ = fun ω ↦
        (goodDropSet hm p llrFn s₀).indicator
          (fun ω ↦ ENat.toENNReal (cusumFromStopTime s₀.stat (ZTop hm llrFn) p.A ω)) ω +
        ∑' r₁ : ℕ, ∑ d ∈ Finset.Icc 1 (sojournBound p.N (m - 1)),
          (dropResetSet hm p llrFn s₀ r₁ d).indicator
            (fun ω ↦ if 1 ≤ r₁ then (r₁ : ℝ≥0∞) + (sojournBound p.N (m - 1) : ℝ≥0∞) +
              remStopTrunc hm p llrFn n (mercInitState m) (fun k ↦ ω (r₁ + d + k))
              else 0) ω :=
      funext fun ω ↦ remStopTrunc_succ_eq_piecewise hm p llrFn hs₀ n ω
    rw [hfun]
    refine Measurable.add ?_ ?_
    · exact (measurable_cusumFromStopTime hm hllr s₀.stat p.A).indicator
        (measurableSet_goodDropSet hm p hllr s₀)
    · refine Measurable.tsum fun r₁ ↦ Finset.measurable_sum _ fun d hd ↦ ?_
      by_cases hr₁ : 1 ≤ r₁
      · have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hset : MeasurableSet (dropResetSet hm p llrFn s₀ r₁ d) :=
          (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ measurable_pi_apply _) _
            (measurableSet_dropResetSet_blockSigma hm p hllr s₀ hr₁ hd1)
        have hih := measurable_remStopTrunc hm p hllr n (validSubState_mercInitState p)
        have hsh : Measurable (fun (ω : ExpSample m 𝓧) (k : ℕ) ↦ ω (r₁ + d + k)) :=
          Measurable.of_eval fun k ↦ measurable_pi_apply (r₁ + d + k)
        have hinner : Measurable (fun ω : ExpSample m 𝓧 ↦
            if 1 ≤ r₁ then (r₁ : ℝ≥0∞) + (sojournBound p.N (m - 1) : ℝ≥0∞) +
              remStopTrunc hm p llrFn n (mercInitState m) (fun k ↦ ω (r₁ + d + k))
            else 0) := by
          simp only [hr₁, ↓reduceIte]
          exact measurable_const.add (hih.comp hsh)
        exact hinner.indicator hset
      · have hzero : (dropResetSet hm p llrFn s₀ r₁ d).indicator
            (fun ω : ExpSample m 𝓧 ↦ if 1 ≤ r₁ then
              (r₁ : ℝ≥0∞) + (sojournBound p.N (m - 1) : ℝ≥0∞) +
              remStopTrunc hm p llrFn n (mercInitState m) (fun k ↦ ω (r₁ + d + k))
              else 0) =
            fun _ ↦ 0 := by
          funext ω
          by_cases hmem : ω ∈ dropResetSet hm p llrFn s₀ r₁ d <;> simp [hmem, hr₁]
        rw [hzero]
        exact measurable_const

end BlockMeasurability

/-! ### Shift Independence for `preLaw` and `changeLaw` -/

section ShiftIndependence

private lemma indep_blockSigma_shift_preLaw {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (G : ∀ i : Fin m, Measure (𝓧 i))
    [∀ i, IsProbabilityMeasure (G i)] {t : ℕ} {E : Set (ExpSample m 𝓧)}
    (hE : MeasurableSet[TauCeti.Probability.blockSigma
      (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio t)] E) :
    ((preLaw G).restrict E).map (fun (ω : ExpSample m 𝓧) (k : ℕ) ↦ ω (t + k)) =
      preLaw G E • preLaw G := by
  let X : ℕ → ExpSample m 𝓧 → ∀ i : Fin m, 𝓧 i := fun k ω ↦ ω k
  let sh : ExpSample m 𝓧 → ExpSample m 𝓧 := fun ω k ↦ ω (t + k)
  have hsh_amb : Measurable sh := Measurable.of_eval fun k ↦ measurable_pi_apply (t + k)
  have hind_block :
      ProbabilityTheory.Indep (TauCeti.Probability.blockSigma X (Set.Iio t))
        (TauCeti.Probability.blockSigma X (Set.Ici t)) (preLaw G) := by
    have hi : iIndepFun X (preLaw G) := by
      rw [preLaw_def]
      exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ preStepMeasure G)
    have hdisj : Disjoint (Set.Iio t) (Set.Ici t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (Set.mem_Ici.mp h2) (Set.mem_Iio.mp h1)
    exact TauCeti.Probability.indep_blockSigma_of_disjoint hi (fun k ↦ measurable_pi_apply k) hdisj
  have hsh_ici :
      @Measurable _ _ (TauCeti.Probability.blockSigma X (Set.Ici t)) inferInstance sh :=
    @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma X (Set.Ici t))
      (fun _ ↦ inferInstance) _ fun k ↦
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := X)
        (Set.mem_Ici.mpr (Nat.le_add_right t k))
  have hmap_pre : (preLaw G).map sh = preLaw G := by
    rw [preLaw_def, Measure.map_infinitePi_infinitePi_of_inj (add_right_injective t)]
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hsh_amb hS, Measure.restrict_apply (hsh_amb hS),
    Set.inter_comm (sh ⁻¹' S) E]
  have hind_set := hind_block.indepSet_of_measurableSet hE (hsh_ici hS)
  rw [hind_set.measure_inter_eq_mul, ← Measure.map_apply hsh_amb hS, hmap_pre]
  simp [smul_eq_mul]

/-- Shift factorization of set Lebesgue integrals on `blockSigma (Set.Iio t)` under `preLaw G`. -/
theorem setLIntegral_shift_preLaw {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (G : ∀ i : Fin m, Measure (𝓧 i))
    [∀ i, IsProbabilityMeasure (G i)] {t : ℕ} {E : Set (ExpSample m 𝓧)}
    (hE : MeasurableSet[TauCeti.Probability.blockSigma
      (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio t)] E)
    {f : ExpSample m 𝓧 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in E, f (fun k ↦ ω (t + k)) ∂(preLaw G) =
      preLaw G E * ∫⁻ y, f y ∂(preLaw G) := by
  have hsh_amb : Measurable (fun (ω : ExpSample m 𝓧) (k : ℕ) ↦ ω (t + k)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (t + k)
  rw [← lintegral_map hf hsh_amb, indep_blockSigma_shift_preLaw G hE, lintegral_smul_measure,
    smul_eq_mul]

private lemma indep_blockSigma_shift_changeLaw {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (F G : ∀ i : Fin m, Measure (𝓧 i))
    [∀ i, IsProbabilityMeasure (F i)] [∀ i, IsProbabilityMeasure (G i)]
    {ν t : ℕ} (hν : 1 ≤ ν) (ht : ν - 1 ≤ t) {E : Set (ExpSample m 𝓧)}
    (hE : MeasurableSet[TauCeti.Probability.blockSigma
      (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio t)] E) :
    ((changeLaw F G ν).restrict E).map (fun (ω : ExpSample m 𝓧) (k : ℕ) ↦ ω (t + k)) =
      changeLaw F G ν E • preLaw G := by
  let X : ℕ → ExpSample m 𝓧 → ∀ i : Fin m, 𝓧 i := fun k ω ↦ ω k
  let sh : ExpSample m 𝓧 → ExpSample m 𝓧 := fun ω k ↦ ω (t + k)
  let Pstep : ℕ → Measure (∀ i : Fin m, 𝓧 i) :=
    fun k ↦ preStepMeasure (if k + 1 < ν then F else G)
  let _ : ∀ k, IsProbabilityMeasure (Pstep k) := fun k ↦ by
    dsimp [Pstep]; split_ifs <;> infer_instance
  have hsh_amb : Measurable sh := Measurable.of_eval fun k ↦ measurable_pi_apply (t + k)
  have hind_block :
      ProbabilityTheory.Indep (TauCeti.Probability.blockSigma X (Set.Iio t))
        (TauCeti.Probability.blockSigma X (Set.Ici t)) (changeLaw F G ν) := by
    have hi : iIndepFun X (changeLaw F G ν) := by
      rw [changeLaw_def]
      exact TauCeti.Probability.iIndepFun_eval_infinitePi Pstep
    have hdisj : Disjoint (Set.Iio t) (Set.Ici t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (Set.mem_Ici.mp h2) (Set.mem_Iio.mp h1)
    exact TauCeti.Probability.indep_blockSigma_of_disjoint hi (fun k ↦ measurable_pi_apply k) hdisj
  have hsh_ici :
      @Measurable _ _ (TauCeti.Probability.blockSigma X (Set.Ici t)) inferInstance sh :=
    @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma X (Set.Ici t))
      (fun _ ↦ inferInstance) _ fun k ↦
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := X)
        (Set.mem_Ici.mpr (Nat.le_add_right t k))
  have hmap_change : (changeLaw F G ν).map sh = preLaw G := by
    rw [changeLaw_def, preLaw_def,
      Measure.map_infinitePi_infinitePi_of_inj (add_right_injective t)]
    congr 1; funext k
    have hk : ¬ (t + k + 1 < ν) := by omega
    simp [hk]
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hsh_amb hS, Measure.restrict_apply (hsh_amb hS),
    Set.inter_comm (sh ⁻¹' S) E]
  have hind_set := hind_block.indepSet_of_measurableSet hE (hsh_ici hS)
  rw [hind_set.measure_inter_eq_mul, ← Measure.map_apply hsh_amb hS, hmap_change]
  simp [smul_eq_mul]

/-- Post-change shift factorization of set Lebesgue integrals on `blockSigma (Set.Iio t)`
when `ν - 1 ≤ t`. -/
theorem setLIntegral_shift_changeLaw {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (F G : ∀ i : Fin m, Measure (𝓧 i))
    [∀ i, IsProbabilityMeasure (F i)] [∀ i, IsProbabilityMeasure (G i)]
    {ν t : ℕ} (hν : 1 ≤ ν) (ht : ν - 1 ≤ t) {E : Set (ExpSample m 𝓧)}
    (hE : MeasurableSet[TauCeti.Probability.blockSigma
      (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio t)] E)
    {f : ExpSample m 𝓧 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in E, f (fun k ↦ ω (t + k)) ∂(changeLaw F G ν) =
      changeLaw F G ν E * ∫⁻ y, f y ∂(preLaw G) := by
  have hsh_amb : Measurable (fun (ω : ExpSample m 𝓧) (k : ℕ) ↦ ω (t + k)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (t + k)
  rw [← lintegral_map hf hsh_amb, indep_blockSigma_shift_changeLaw F G hν ht hE,
    lintegral_smul_measure, smul_eq_mul]

/-- Product-measure factorization of `(φ₁, shift (ν - 1))` on `E₀ ∈ blockSigma (Set.Iio (ν - 1))`
under `changeLaw F G ν`. -/
theorem map_pair_restrict_changeLaw {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (F G : ∀ i : Fin m, Measure (𝓧 i))
    [∀ i, IsProbabilityMeasure (F i)] [∀ i, IsProbabilityMeasure (G i)]
    {ν : ℕ} (hν : 1 ≤ ν) {E₀ : Set (ExpSample m 𝓧)}
    (hE₀ : MeasurableSet[TauCeti.Probability.blockSigma
      (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio (ν - 1))] E₀)
    {φ₁ : ExpSample m 𝓧 → ℝ}
    (hφ₁ : Measurable[TauCeti.Probability.blockSigma
      (fun k (ω : ExpSample m 𝓧) ↦ ω k) (Set.Iio (ν - 1))] φ₁) :
    ((changeLaw F G ν).restrict E₀).map (fun ω ↦ (φ₁ ω, fun k ↦ ω (ν - 1 + k))) =
      (((changeLaw F G ν).restrict E₀).map φ₁).prod (preLaw G) := by
  let ν₀ := ν - 1
  let X : ℕ → ExpSample m 𝓧 → ∀ i : Fin m, 𝓧 i := fun k ω ↦ ω k
  let sh : ExpSample m 𝓧 → ExpSample m 𝓧 := fun ω k ↦ ω (ν₀ + k)
  let Pstep : ℕ → Measure (∀ i : Fin m, 𝓧 i) :=
    fun k ↦ preStepMeasure (if k + 1 < ν then F else G)
  let _ : ∀ k, IsProbabilityMeasure (Pstep k) := fun k ↦ by
    dsimp [Pstep]; split_ifs <;> infer_instance
  have hle : TauCeti.Probability.blockSigma X (Set.Iio ν₀) ≤
      (inferInstance : MeasurableSpace (ExpSample m 𝓧)) :=
    TauCeti.Probability.blockSigma_le (Set.Iio ν₀) fun _ _ ↦ measurable_pi_apply _
  have hφ₁_amb : Measurable φ₁ := hφ₁.mono hle le_rfl
  have hsh_amb : Measurable sh := Measurable.of_eval fun k ↦ measurable_pi_apply (ν₀ + k)
  have hpair_amb : Measurable (fun ω ↦ (φ₁ ω, sh ω)) := hφ₁_amb.prodMk hsh_amb
  have hind_block :
      ProbabilityTheory.Indep (TauCeti.Probability.blockSigma X (Set.Iio ν₀))
        (TauCeti.Probability.blockSigma X (Set.Ici ν₀)) (changeLaw F G ν) := by
    have hi : iIndepFun X (changeLaw F G ν) := by
      rw [changeLaw_def]
      exact TauCeti.Probability.iIndepFun_eval_infinitePi Pstep
    have hdisj : Disjoint (Set.Iio ν₀) (Set.Ici ν₀) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (Set.mem_Ici.mp h2) (Set.mem_Iio.mp h1)
    exact TauCeti.Probability.indep_blockSigma_of_disjoint hi (fun k ↦ measurable_pi_apply k) hdisj
  have hsh_ici :
      @Measurable _ _ (TauCeti.Probability.blockSigma X (Set.Ici ν₀)) inferInstance sh :=
    @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma X (Set.Ici ν₀))
      (fun _ ↦ inferInstance) _ fun k ↦
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := X)
        (Set.mem_Ici.mpr (Nat.le_add_right ν₀ k))
  have hmap_change : (changeLaw F G ν).map sh = preLaw G := by
    rw [changeLaw_def, preLaw_def,
      Measure.map_infinitePi_infinitePi_of_inj (add_right_injective ν₀)]
    congr 1; funext k
    have hk : ¬ (ν₀ + k + 1 < ν) := by dsimp [ν₀]; omega
    simp [hk]
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.map_apply hpair_amb (hs.prod ht), Measure.map_apply hφ₁_amb hs]
  have hpre : (fun ω ↦ (φ₁ ω, sh ω)) ⁻¹' (s ×ˢ t) = φ₁ ⁻¹' s ∩ sh ⁻¹' t := rfl
  rw [hpre, Measure.restrict_apply ((hφ₁_amb hs).inter (hsh_amb ht)),
    Measure.restrict_apply (hφ₁_amb hs)]
  have hleft_inter : MeasurableSet[TauCeti.Probability.blockSigma X (Set.Iio ν₀)]
      (φ₁ ⁻¹' s ∩ E₀) := (hφ₁ hs).inter hE₀
  have hind_set := hind_block.indepSet_of_measurableSet hleft_inter (hsh_ici ht)
  rw [Set.inter_assoc (φ₁ ⁻¹' s) (sh ⁻¹' t) E₀, Set.inter_comm (sh ⁻¹' t) E₀,
    ← Set.inter_assoc (φ₁ ⁻¹' s) E₀ (sh ⁻¹' t), hind_set.measure_inter_eq_mul,
    ← Measure.map_apply hsh_amb ht, hmap_change]

end ShiftIndependence

end Papers.arxiv_2610_16055
