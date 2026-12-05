module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Positive Lower Density for
   Hofstadter's $ab-1$ Problem", arXiv:2608.07910v1, https://arxiv.org/abs/2608.07910v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07910.ConcatInjectivity
public import TauCeti.Probability.MarkovChain.ReturnGaps

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Excursion Measure Bridge, Return Law, and Finite Mean Exponent

This module connects the discrete family `ReturnPath` of first-return block paths to the
probabilistic excursion law `TauCeti.Probability.excursionLaw blockKernel baseState` supplied by
`Recurrence.lean`, proves the return-probability normalization $\sum_{m \ge 1} b_m q^{-m} = 1$
(`\label{eq:return-law}`), and proves the finite-mean series
$\sum_{m \ge 1} m b_m q^{-m} < \infty$ (`\label{eq:finite-mean}`).

## Main declarations

* `Papers.«arxiv-2608.07910».ReturnPath.blockExcursion`,
  `Papers.«arxiv-2608.07910».ReturnPath.baseState_not_mem_blockExcursion`: correspondence between
  `ReturnPath` and block Markov chain excursions avoiding `baseState`.
* `Papers.«arxiv-2608.07910».tsum_returnPath_prob_eq_one`,
  `Papers.«arxiv-2608.07910».tsum_returnPathCount_div_qSlope_pow_eq_one`: unit return mass
  $\sum_{m \ge 1} b_m q^{-m} = 1$ (`\label{eq:return-law}`).
* `Papers.«arxiv-2608.07910».tsum_blocks_mul_prob_eq_meanReturnTime`,
  `Papers.«arxiv-2608.07910».summable_mul_returnPathCount_div_qSlope_pow`,
  `Papers.«arxiv-2608.07910».meanReturnExp`: finite expected return exponent
  $\mu = \sum_{m \ge 1} m b_m q^{-m} > 0$ (`\label{eq:finite-mean}`).

## Source correspondence

* Section 4 (Return Paths and Renewal): `\label{eq:return-law}` ($\sum_{m \ge 1} b_m q^{-m} = 1$)
  and `\label{eq:finite-mean}` ($\sum_{m \ge 1} m b_m q^{-m} \le (2 N / 69) \mathbb{E}_s[\tau] <
  \infty$).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_07910

/-! ### 1. Correspondence between `ReturnPath` and `blockKernel` excursions -/

namespace ReturnPath

/-- Excursion word `List BlockState` strictly between the initial visit to `baseState` and the
first return `γ.return_last`, consisting of the `γ.blocks - 1` intermediate block boundary states.
-/
noncomputable def blockExcursion (γ : ReturnPath) : List BlockState :=
  List.ofFn fun k : Fin (γ.blocks - 1) ↦ blockTrace γ.choices ⟨k.val + 1, by
    have := γ.one_le_blocks
    omega⟩

/-- Definitional equality for `ReturnPath.blockExcursion`. -/
theorem blockExcursion_def (γ : ReturnPath) :
    γ.blockExcursion =
      List.ofFn fun k : Fin (γ.blocks - 1) ↦ blockTrace γ.choices ⟨k.val + 1, by
        have := γ.one_le_blocks
        omega⟩ :=
  rfl

/-- Length of `γ.blockExcursion` is `γ.blocks - 1`. -/
@[simp, grind =]
theorem length_blockExcursion (γ : ReturnPath) : γ.blockExcursion.length = γ.blocks - 1 := by
  simp [blockExcursion_def]

/-- `γ.blockExcursion.length + 1` equals `γ.blocks`. -/
theorem length_blockExcursion_add_one (γ : ReturnPath) :
    γ.blockExcursion.length + 1 = γ.blocks := by
  rw [length_blockExcursion]
  have := γ.one_le_blocks
  omega

/-- Element lookup of `γ.blockExcursion` at `j < γ.blocks - 1`. -/
theorem getElem_blockExcursion (γ : ReturnPath) {j : ℕ} (hj : j < γ.blocks - 1) :
    γ.blockExcursion[j]'(by rw [length_blockExcursion]; exact hj) =
      blockTrace γ.choices ⟨j + 1, by omega⟩ := by
  simp [blockExcursion_def]

/-- No intermediate state in `γ.blockExcursion` equals `baseState`. -/
theorem baseState_not_mem_blockExcursion (γ : ReturnPath) : baseState ∉ γ.blockExcursion := by
  rw [blockExcursion_def, List.mem_ofFn]
  rintro ⟨k, hk⟩
  have hk_lt : k.val + 1 < γ.blocks := by
    have := k.isLt
    omega
  have havoid := γ.avoid_mid ⟨k.val + 1, hk_lt⟩ (Nat.succ_pos _)
  exact havoid hk

end ReturnPath

private lemma isAllowedStep_of_blockPathWeight_pos {x : BlockState}
    {u : Fin blockSteps → Fin 19} (hw : 0 < blockPathWeight x u) (t : Fin blockSteps) :
    IsAllowedStep (chooseAssignment x.2)
      ((blockPathStates x.1 u) t.castSucc) ((blockPathStates x.1 u) t.succ) := by
  rw [← transMatrix_pos_iff]
  by_contra hle
  push Not at hle
  have hzero : transMatrix (chooseAssignment x.2)
      ((blockPathStates x.1 u) t.castSucc) ((blockPathStates x.1 u) t.succ) = 0 :=
    le_antisymm hle (transMatrix_nonneg _ _ _)
  have hp0 : blockPathWeight x u = 0 := by
    rw [blockPathWeight_def]
    exact Finset.prod_eq_zero (Finset.mem_univ t) hzero
  linarith

private noncomputable def blockExcursionBoundary {e : List BlockState} (k : Fin (e.length + 2)) :
    BlockState :=
  if h0 : k.val = 0 then baseState
  else if hlast : k.val = e.length + 1 then baseState
  else e[k.val - 1]'(by omega)

private lemma blockExcursionBoundary_zero (e : List BlockState) :
    blockExcursionBoundary (e := e) 0 = baseState := by
  simp [blockExcursionBoundary]

private lemma blockExcursionBoundary_last (e : List BlockState) :
    blockExcursionBoundary (e := e) (Fin.last (e.length + 1)) = baseState := by
  simp [blockExcursionBoundary]

private lemma blockExcursionBoundary_mid {e : List BlockState} (k : Fin e.length) :
    blockExcursionBoundary (e := e) ⟨k.val + 1, by omega⟩ = e[k.val] := by
  have hk_lt : k.val < e.length := k.isLt
  simp [blockExcursionBoundary, hk_lt.ne]

private lemma loopPathAt_singleton_eq {e : List BlockState} (k : Fin (e.length + 2)) :
    loopPathAt baseState [e] k.val = blockExcursionBoundary (e := e) k := by
  rcases eq_or_ne k.val 0 with hk0 | hk0
  · have h0 : k = 0 := Fin.ext hk0
    rw [h0, blockExcursionBoundary_zero, Fin.val_zero]
    exact loopPathAt_zero baseState [e]
  · rcases eq_or_ne k.val (e.length + 1) with hkl | hkl
    · have hlast : k = Fin.last (e.length + 1) := Fin.ext hkl
      have hsteps : loopSteps [e] = e.length + 1 := by simp
      rw [hlast, blockExcursionBoundary_last, Fin.val_last, ← hsteps]
      exact loopPathAt_loopSteps baseState [e]
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hj_lt : j < e.length := by omega
      have hmid : k = ⟨j + 1, by omega⟩ := Fin.ext hj
      rw [hmid, blockExcursionBoundary_mid ⟨j, hj_lt⟩]
      exact loopPathAt_cons_of_lt baseState e [] hj_lt

private lemma excursionWeight_eq_prod_blockKernel (e : List BlockState) :
    excursionWeight blockKernel baseState e =
      ∏ k : Fin (e.length + 1),
        blockKernel (blockExcursionBoundary (e := e) k.castSucc)
          {blockExcursionBoundary (e := e) k.succ} := by
  have hsteps : loopSteps [e] = e.length + 1 := by simp
  have hweight : excursionWeight blockKernel baseState e =
      markovChainLaw (Measure.dirac baseState) blockKernel
        {x | ∀ i ≤ loopSteps [e], x i = loopPathAt baseState [e] i} := by
    rw [markovChainLaw_apply_setOf_loopPathAt]
    simp
  let w : Fin (e.length + 2) → BlockState := fun i ↦ loopPathAt baseState [e] i.val
  have hset : {x : ℕ → BlockState | ∀ i ≤ loopSteps [e], x i = loopPathAt baseState [e] i} =
      (fun (x : ℕ → BlockState) (i : Fin (e.length + 2)) ↦ x i.1) ⁻¹' {w} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, w, hsteps]
    exact ⟨fun h i ↦ h i.val (Nat.lt_succ_iff.mp i.isLt),
      fun h i hi ↦ h ⟨i, Nat.lt_succ_of_le hi⟩⟩
  have hmeas : Measurable (fun (x : ℕ → BlockState) (i : Fin (e.length + 2)) ↦ x i.1) := by
    fun_prop
  rw [hweight, hset, ← Measure.map_apply hmeas (measurableSet_singleton w),
    markovChainLaw_map_prefix_apply_singleton]
  have h0 : w 0 = baseState := by
    simp [w, loopPathAt_zero]
  rw [h0, Measure.dirac_apply_of_mem rfl, one_mul]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [show w k.castSucc = blockExcursionBoundary (e := e) k.castSucc from
      loopPathAt_singleton_eq k.castSucc,
    show w k.succ = blockExcursionBoundary (e := e) k.succ from
      loopPathAt_singleton_eq k.succ]

private lemma prod_blockKernel_eq_sum_blockChoices (e : List BlockState) :
    (∏ k : Fin (e.length + 1),
        blockKernel (blockExcursionBoundary (e := e) k.castSucc)
          {blockExcursionBoundary (e := e) k.succ}) =
      ∑' u : Fin (e.length + 1) → Fin blockSteps → Fin 19,
        if ∀ k : Fin (e.length + 1),
            blockEndState (blockExcursionBoundary (e := e) k.castSucc) (u k) =
              blockExcursionBoundary (e := e) k.succ
        then ENNReal.ofReal
          (∏ k : Fin (e.length + 1),
            blockPathWeight (blockExcursionBoundary (e := e) k.castSucc) (u k))
        else 0 := by
  have hfac (k : Fin (e.length + 1)) :
      blockKernel (blockExcursionBoundary (e := e) k.castSucc)
          {blockExcursionBoundary (e := e) k.succ} =
        ∑ u_k : Fin blockSteps → Fin 19,
          if blockEndState (blockExcursionBoundary (e := e) k.castSucc) u_k =
              blockExcursionBoundary (e := e) k.succ
          then ENNReal.ofReal
            (blockPathWeight (blockExcursionBoundary (e := e) k.castSucc) u_k)
          else 0 := by
    rw [blockKernel_apply_singleton, ENNReal.ofReal_sum_of_nonneg fun u_k _ ↦ by
      split_ifs
      · exact blockPathWeight_nonneg _ _
      · exact le_rfl]
    refine Finset.sum_congr rfl fun u_k _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hfac, Finset.prod_univ_sum, Fintype.piFinset_univ, tsum_fintype]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  classical
  by_cases hcond : ∀ k : Fin (e.length + 1),
      blockEndState (blockExcursionBoundary (e := e) k.castSucc) (u k) =
        blockExcursionBoundary (e := e) k.succ
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim,
      Finset.prod_congr rfl fun k _ ↦ ite_eq_left_iff.mpr fun hc ↦ (hc (hcond k)).elim,
      ← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ blockPathWeight_nonneg _ _]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim]
    obtain ⟨k₀, hk₀⟩ := not_forall.mp hcond
    exact Finset.prod_eq_zero (Finset.mem_univ k₀)
      (ite_eq_right_iff.mpr fun hc ↦ (hk₀ hc).elim)

private lemma blockTrace_eq_boundary_of_step {e : List BlockState}
    {u : Fin (e.length + 1) → Fin blockSteps → Fin 19}
    (hu : ∀ k : Fin (e.length + 1),
      blockEndState (blockExcursionBoundary (e := e) k.castSucc) (u k) =
        blockExcursionBoundary (e := e) k.succ) :
    ∀ (k : Fin (e.length + 2)), blockTrace u k = blockExcursionBoundary (e := e) k := by
  intro k
  induction k using Fin.induction with
  | zero => rw [blockTrace_zero, blockExcursionBoundary_zero]
  | succ k ih =>
    rw [blockTrace_succ, ih, hu k]

private lemma prod_blockPathWeight_eq_zero_of_not_allowed {e : List BlockState}
    {u : Fin (e.length + 1) → Fin blockSteps → Fin 19}
    (hu1 : ∀ k : Fin (e.length + 1),
      blockEndState (blockExcursionBoundary (e := e) k.castSucc) (u k) =
        blockExcursionBoundary (e := e) k.succ)
    (hu2 : ¬ ∀ (k : Fin (e.length + 1)) (t : Fin blockSteps),
      IsAllowedStep (chooseAssignment (blockTrace u k.castSucc).2)
        ((blockPathStates (blockTrace u k.castSucc).1 (u k)) t.castSucc)
        ((blockPathStates (blockTrace u k.castSucc).1 (u k)) t.succ)) :
    ∏ k : Fin (e.length + 1),
      blockPathWeight (blockExcursionBoundary (e := e) k.castSucc) (u k) = 0 := by
  push Not at hu2
  obtain ⟨k₀, t₀, hnot⟩ := hu2
  have htr := blockTrace_eq_boundary_of_step hu1
  have hw0 : blockPathWeight (blockExcursionBoundary (e := e) k₀.castSucc) (u k₀) = 0 := by
    by_contra hne
    have hpos :
        0 < blockPathWeight (blockExcursionBoundary (e := e) k₀.castSucc) (u k₀) :=
      lt_of_le_of_ne (blockPathWeight_nonneg _ _) (Ne.symm hne)
    have hall := isAllowedStep_of_blockPathWeight_pos hpos t₀
    rw [← htr k₀.castSucc] at hall
    exact hnot hall
  exact Finset.prod_eq_zero (Finset.mem_univ k₀) hw0

private noncomputable def excursionEquivReturnPath {e : List BlockState} (he : baseState ∉ e) :
    {u : Fin (e.length + 1) → Fin blockSteps → Fin 19 //
      (∀ k : Fin (e.length + 1),
        blockEndState (blockExcursionBoundary (e := e) k.castSucc) (u k) =
          blockExcursionBoundary (e := e) k.succ) ∧
      ∀ (k : Fin (e.length + 1)) (t : Fin blockSteps),
        IsAllowedStep (chooseAssignment (blockTrace u k.castSucc).2)
          ((blockPathStates (blockTrace u k.castSucc).1 (u k)) t.castSucc)
          ((blockPathStates (blockTrace u k.castSucc).1 (u k)) t.succ)} ≃
      {γ : ReturnPath // γ.blockExcursion = e} where
  toFun := fun ⟨u, hu1, hu2⟩ ↦
    have htr := blockTrace_eq_boundary_of_step hu1
    have hγ : IsReturnPath ⟨e.length + 1, u⟩ := by
      refine ⟨Nat.le_add_left 1 e.length, hu2, ?_, ?_⟩
      · rw [htr, blockExcursionBoundary_last]
      · intro k hk
        rw [htr]
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        have hj_lt : j < e.length := by
          have hk_lt : k.val < e.length + 1 := k.isLt
          omega
        have hidx : k.castSucc = ⟨j + 1, by omega⟩ := Fin.ext hj
        rw [hidx, blockExcursionBoundary_mid ⟨j, hj_lt⟩]
        intro hmem
        exact he (hmem ▸ List.getElem_mem hj_lt)
    let γ : ReturnPath := ⟨⟨e.length + 1, u⟩, hγ⟩
    have hbl : γ.blocks - 1 = e.length := by
      change (⟨e.length + 1, u⟩ : BlockChoiceSeq).blocks - 1 = e.length
      simp
    have hlen_ex : γ.blockExcursion.length = e.length := by
      rw [γ.length_blockExcursion, hbl]
    ⟨γ, List.ext_getElem hlen_ex fun j hj₁ hj₂ ↦ by
      have hge := γ.getElem_blockExcursion (hbl.symm ▸ hj₂)
      have htr_j : blockTrace γ.choices ⟨j + 1, by omega⟩ =
          blockExcursionBoundary (e := e) ⟨j + 1, by omega⟩ := by
        change blockTrace u ⟨j + 1, by omega⟩ = _
        exact htr ⟨j + 1, by omega⟩
      exact hge.trans (htr_j.trans (blockExcursionBoundary_mid ⟨j, hj₂⟩))⟩
  invFun := fun ⟨γ, hγ⟩ ↦
    have hlen : γ.blocks = e.length + 1 := by
      rw [← γ.length_blockExcursion_add_one, hγ]
    let u : Fin (e.length + 1) → Fin blockSteps → Fin 19 :=
      fun k ↦ γ.choices ⟨k.val, hlen.symm ▸ k.isLt⟩
    have htr : ∀ (k : Fin (e.length + 2)),
        blockTrace u k = blockTrace γ.choices ⟨k.val, by omega⟩ := fun k ↦
      blockTrace_eq_of_eq_lt u γ.choices (Nat.lt_succ_iff.mp k.isLt) (by omega)
        fun j hj₁ hj₂ _ ↦ rfl
    have hbd : ∀ (k : Fin (e.length + 2)),
        blockTrace γ.choices ⟨k.val, by omega⟩ = blockExcursionBoundary (e := e) k := by
      intro k
      rcases eq_or_ne k.val 0 with hk0 | hk0
      · have h0 : (⟨k.val, by omega⟩ : Fin (γ.blocks + 1)) = 0 := Fin.ext hk0
        have h0' : k = 0 := Fin.ext hk0
        rw [h0, h0', blockTrace_zero, blockExcursionBoundary_zero]
      · rcases eq_or_ne k.val (e.length + 1) with hkl | hkl
        · have hlast : (⟨k.val, by omega⟩ : Fin (γ.blocks + 1)) = Fin.last γ.blocks :=
            Fin.ext (hkl.trans hlen.symm)
          have hlast' : k = Fin.last (e.length + 1) := Fin.ext hkl
          rw [hlast, hlast', γ.return_last, blockExcursionBoundary_last]
        · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          have hj_lt : j < e.length := by omega
          have hj_fn : j < γ.blocks - 1 := by omega
          have hge := γ.getElem_blockExcursion hj_fn
          have hget : γ.blockExcursion[j]'(by rw [γ.length_blockExcursion]; exact hj_fn) =
              e[j]'hj_lt := by
            subst hγ; rfl
          have hge' : blockTrace γ.choices ⟨j + 1, by omega⟩ = e[j]'hj_lt :=
            hge.symm.trans hget
          have hidx1 : (⟨k.val, by omega⟩ : Fin (γ.blocks + 1)) =
              ⟨j + 1, by omega⟩ := Fin.ext hj
          have hidx2 : k = ⟨j + 1, by omega⟩ := Fin.ext hj
          rw [hidx1, hidx2, hge', blockExcursionBoundary_mid ⟨j, hj_lt⟩]
    have hu1 : ∀ k : Fin (e.length + 1),
        blockEndState (blockExcursionBoundary (e := e) k.castSucc) (u k) =
          blockExcursionBoundary (e := e) k.succ := by
      intro k
      rw [← hbd k.castSucc, ← hbd k.succ, ← htr k.castSucc, ← htr k.succ, blockTrace_succ]
    have hu2 : ∀ (k : Fin (e.length + 1)) (t : Fin blockSteps),
        IsAllowedStep (chooseAssignment (blockTrace u k.castSucc).2)
          ((blockPathStates (blockTrace u k.castSucc).1 (u k)) t.castSucc)
          ((blockPathStates (blockTrace u k.castSucc).1 (u k)) t.succ) := by
      intro k t
      rw [htr k.castSucc]
      exact γ.step_allowed ⟨k.val, hlen.symm ▸ k.isLt⟩ t
    ⟨u, hu1, hu2⟩
  left_inv := fun ⟨u, hu1, hu2⟩ ↦ by
    apply Subtype.ext
    ext k t
    rfl
  right_inv := fun ⟨γ, hγ⟩ ↦ by
    apply Subtype.ext
    have hb : (e.length + 1) = γ.blocks := by
      rw [← γ.length_blockExcursion_add_one, hγ]
    exact ReturnPath.ext hb fun k hk₁ hk₂ ↦ rfl

private lemma prob_excursionEquivReturnPath {e : List BlockState} (he : baseState ∉ e)
    (u : {u : Fin (e.length + 1) → Fin blockSteps → Fin 19 //
      (∀ k : Fin (e.length + 1),
        blockEndState (blockExcursionBoundary (e := e) k.castSucc) (u k) =
          blockExcursionBoundary (e := e) k.succ) ∧
      ∀ (k : Fin (e.length + 1)) (t : Fin blockSteps),
        IsAllowedStep (chooseAssignment (blockTrace u k.castSucc).2)
          ((blockPathStates (blockTrace u k.castSucc).1 (u k)) t.castSucc)
          ((blockPathStates (blockTrace u k.castSucc).1 (u k)) t.succ)}) :
    ((excursionEquivReturnPath he u).1).prob =
      ∏ k : Fin (e.length + 1),
        blockPathWeight (blockExcursionBoundary (e := e) k.castSucc) (u.1 k) := by
  let γ := (excursionEquivReturnPath he u).1
  change γ.prob = _
  rw [ReturnPath.prob_def]
  have hlen : γ.blocks = e.length + 1 := rfl
  have htr := blockTrace_eq_boundary_of_step u.2.1
  rw [Fintype.prod_equiv (finCongr hlen)
    (fun k : Fin γ.blocks ↦ blockPathWeight (blockTrace γ.choices k.castSucc) (γ.choices k))
    (fun k : Fin (e.length + 1) ↦
      blockPathWeight (blockExcursionBoundary (e := e) k.castSucc) (u.1 k)) ?_]
  intro k
  have h1 : blockTrace γ.choices k.castSucc =
      blockExcursionBoundary (e := e) (finCongr hlen k).castSucc := by
    change blockTrace u.1 (⟨k.val, _⟩ : Fin (e.length + 2)) = _
    rw [htr]
    rfl
  have h2 : γ.choices k = u.1 (finCongr hlen k) := rfl
  rw [h1, h2]

private lemma excursionWeight_blockKernel_eq {e : List BlockState} (he : baseState ∉ e) :
    excursionWeight blockKernel baseState e =
      ∑' γ : {γ : ReturnPath // γ.blockExcursion = e}, ENNReal.ofReal γ.1.prob := by
  classical
  rw [excursionWeight_eq_prod_blockKernel, prod_blockKernel_eq_sum_blockChoices]
  let S : Set (Fin (e.length + 1) → Fin blockSteps → Fin 19) :=
    {u | (∀ k : Fin (e.length + 1),
        blockEndState (blockExcursionBoundary (e := e) k.castSucc) (u k) =
          blockExcursionBoundary (e := e) k.succ) ∧
      ∀ (k : Fin (e.length + 1)) (t : Fin blockSteps),
        IsAllowedStep (chooseAssignment (blockTrace u k.castSucc).2)
          ((blockPathStates (blockTrace u k.castSucc).1 (u k)) t.castSucc)
          ((blockPathStates (blockTrace u k.castSucc).1 (u k)) t.succ)}
  let g : (Fin (e.length + 1) → Fin blockSteps → Fin 19) → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal
      (∏ k : Fin (e.length + 1),
        blockPathWeight (blockExcursionBoundary (e := e) k.castSucc) (u k))
  have htsum_eq :
      (∑' u : Fin (e.length + 1) → Fin blockSteps → Fin 19,
        if ∀ k : Fin (e.length + 1),
            blockEndState (blockExcursionBoundary (e := e) k.castSucc) (u k) =
              blockExcursionBoundary (e := e) k.succ
        then ENNReal.ofReal
          (∏ k : Fin (e.length + 1),
            blockPathWeight (blockExcursionBoundary (e := e) k.castSucc) (u k))
        else 0) =
      ∑' u : S, g u.1 := by
    rw [tsum_subtype S g]
    refine tsum_congr fun u ↦ ?_
    by_cases huS : u ∈ S
    · rw [Set.indicator_of_mem huS, ite_eq_left_iff.mpr fun hc ↦ (hc huS.1).elim]
    · rw [Set.indicator_of_notMem huS]
      by_cases hu1 : ∀ k : Fin (e.length + 1),
          blockEndState (blockExcursionBoundary (e := e) k.castSucc) (u k) =
            blockExcursionBoundary (e := e) k.succ
      · have hu2 : ¬ ∀ (k : Fin (e.length + 1)) (t : Fin blockSteps),
            IsAllowedStep (chooseAssignment (blockTrace u k.castSucc).2)
              ((blockPathStates (blockTrace u k.castSucc).1 (u k)) t.castSucc)
              ((blockPathStates (blockTrace u k.castSucc).1 (u k)) t.succ) :=
          fun h2 ↦ huS ⟨hu1, h2⟩
        rw [ite_eq_left_iff.mpr fun hc ↦ (hc hu1).elim,
          prod_blockPathWeight_eq_zero_of_not_allowed hu1 hu2, ENNReal.ofReal_zero]
      · exact ite_eq_right_iff.mpr fun hc ↦ (hu1 hc).elim
  rw [htsum_eq, ← (excursionEquivReturnPath he).tsum_eq (fun γ ↦ ENNReal.ofReal γ.1.prob)]
  refine tsum_congr fun u ↦ ?_
  dsimp only [Function.comp_apply, g]
  rw [prob_excursionEquivReturnPath he u]

/-! ### 2. Unit return mass (`\label{eq:return-law}`) and finite mean (`\label{eq:finite-mean}`) -/

private lemma summable_of_tsum_ofReal_ne_top {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (htop : (∑' n : ℕ, ENNReal.ofReal (f n)) ≠ ⊤) : Summable f :=
  (ENNReal.summable_toReal htop).congr fun n ↦ ENNReal.toReal_ofReal (hf n)

private lemma tsum_subtype_compl_eq_of_eq_zero {α : Type*} (s : Set α) (f : α → ℝ≥0∞)
    (hf : ∀ a ∉ s, f a = 0) : (∑' a : α, f a) = ∑' a : s, f a.1 := by
  rw [tsum_subtype s f]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ s
  · rw [Set.indicator_of_mem ha]
  · rw [Set.indicator_of_notMem ha, hf a ha]

/-- The `ENNReal` probabilities `ENNReal.ofReal γ.prob` of all `ReturnPath`s sum to $1$. -/
theorem tsum_returnPath_prob_eq_one : ∑' γ : ReturnPath, ENNReal.ofReal γ.prob = 1 := by
  have hprob : (∑' e : List BlockState, excursionLaw blockKernel baseState {e}) = 1 := by
    have ht := lintegral_one (μ := excursionLaw blockKernel baseState)
    rw [measure_univ] at ht
    rw [lintegral_countable'] at ht
    simpa only [one_mul] using ht
  have hsplit :
      (∑' e : List BlockState, excursionLaw blockKernel baseState {e}) =
        ∑' e : {e : List BlockState // baseState ∉ e},
          excursionLaw blockKernel baseState {e.1} :=
    tsum_subtype_compl_eq_of_eq_zero {e : List BlockState | baseState ∉ e}
      (fun e ↦ excursionLaw blockKernel baseState {e})
      fun e he ↦ excursionLaw_apply_singleton_of_mem (not_not.mp he)
  have hvisit :
      ∀ᵐ x ∂markovChainLaw (Measure.dirac baseState) blockKernel,
        ∃ n, x n = baseState ∧ visitCount x baseState n = 1 :=
    (blockKernel.ae_infinite_setOf_eq_markovChainLaw_dirac
      (Kernel.isRecurrent_iff.mp isPositiveRecurrent_baseState.isRecurrent)).mono
      fun _ hx ↦ exists_visitCount_of_infinite hx 1
  have hex :
      (∑' e : {e : List BlockState // baseState ∉ e}, excursionLaw blockKernel baseState {e.1}) =
        ∑' e : {e : List BlockState // baseState ∉ e},
          ∑' γ : {γ : ReturnPath // γ.blockExcursion = e.1}, ENNReal.ofReal γ.1.prob := by
    refine tsum_congr fun e ↦ ?_
    rw [excursionLaw_apply_singleton hvisit e.2, excursionWeight_blockKernel_eq e.2]
  have hfib :
      (∑' e : {e : List BlockState // baseState ∉ e},
          ∑' γ : {γ : ReturnPath // γ.blockExcursion = e.1}, ENNReal.ofReal γ.1.prob) =
        ∑' γ : ReturnPath, ENNReal.ofReal γ.prob := by
    let g : ReturnPath → {e : List BlockState // baseState ∉ e} :=
      fun γ ↦ ⟨γ.blockExcursion, γ.baseState_not_mem_blockExcursion⟩
    have hf := tsum_fiberwise (fun γ : ReturnPath ↦ ENNReal.ofReal γ.prob) g
    rw [← hf]
    refine tsum_congr fun e ↦ ?_
    let eq : {γ : ReturnPath // γ.blockExcursion = e.1} ≃ (g ⁻¹' {e}) :=
      { toFun := fun ⟨γ, hγ⟩ ↦ ⟨γ, Subtype.ext hγ⟩
        invFun := fun ⟨γ, hγ⟩ ↦ ⟨γ, congrArg Subtype.val hγ⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact eq.tsum_eq (fun b : g ⁻¹' {e} ↦ ENNReal.ofReal b.1.prob)
  rw [← hfib, ← hex, ← hsplit, hprob]

private lemma tsum_returnPath_prob_fiber_m (m : ℕ) :
    (∑' γ : returnPathSet m, ENNReal.ofReal γ.1.prob) =
      ENNReal.ofReal ((returnPathCount m : ℝ) / (qSlope ^ m : ℝ)) := by
  have hm_fin := returnPathSet_finite m
  have : Fintype (returnPathSet m) := hm_fin.fintype
  rw [tsum_fintype]
  have hconst : ∀ γ : returnPathSet m,
      ENNReal.ofReal γ.1.prob = ENNReal.ofReal (((qSlope ^ m : ℕ) : ℝ)⁻¹) := fun ⟨γ, hγ⟩ ↦ by
    rw [ReturnPath.prob_eq_inv_qSlope_pow, mem_returnPathSet_iff.mp hγ]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (returnPathSet m) = returnPathCount m := by
    rw [returnPathCount_def, Set.ncard_eq_toFinset_card _ hm_fin]
    exact (Set.Finite.card_toFinset hm_fin).symm
  rw [hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    div_eq_mul_inv, Nat.cast_pow]

/-- **Return-law normalization (`\label{eq:return-law}`).** Summability and exact unit sum
$\sum_{m = 0}^\infty b_m q^{-m} = 1$ (with $b_0 = 0$). -/
theorem summable_and_tsum_returnPathCount_div_qSlope_pow :
    Summable (fun m : ℕ ↦ (returnPathCount m : ℝ) / (qSlope ^ m : ℝ)) ∧
      ∑' m : ℕ, (returnPathCount m : ℝ) / (qSlope ^ m : ℝ) = 1 := by
  have hfib :
      (∑' m : ℕ, ∑' γ : returnPathSet m, ENNReal.ofReal γ.1.prob) =
        ∑' γ : ReturnPath, ENNReal.ofReal γ.prob := by
    let eq : (m : ℕ) → returnPathSet m ≃ (ReturnPath.exp ⁻¹' {m}) := fun m ↦
      { toFun := fun ⟨γ, hγ⟩ ↦ ⟨γ, hγ⟩
        invFun := fun ⟨γ, hγ⟩ ↦ ⟨γ, hγ⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have h1 := tsum_fiberwise (fun γ : ReturnPath ↦ ENNReal.ofReal γ.prob) ReturnPath.exp
    rw [← h1]
    refine tsum_congr fun m ↦ ?_
    exact (eq m).tsum_eq (fun b : ReturnPath.exp ⁻¹' {m} ↦ ENNReal.ofReal b.1.prob)
  have hsum_enn :
      ∑' m : ℕ, ENNReal.ofReal ((returnPathCount m : ℝ) / (qSlope ^ m : ℝ)) = 1 := by
    simp_rw [← tsum_returnPath_prob_fiber_m, hfib, tsum_returnPath_prob_eq_one]
  have hne_top : (∑' m : ℕ, ENNReal.ofReal ((returnPathCount m : ℝ) / (qSlope ^ m : ℝ))) ≠ ⊤ := by
    rw [hsum_enn]
    exact ENNReal.one_ne_top
  have hnn : ∀ m : ℕ, 0 ≤ (returnPathCount m : ℝ) / (qSlope ^ m : ℝ) := fun m ↦ by positivity
  have hsum := summable_of_tsum_ofReal_ne_top hnn hne_top
  refine ⟨hsum, ?_⟩
  have hof : ENNReal.ofReal (∑' m : ℕ, (returnPathCount m : ℝ) / (qSlope ^ m : ℝ)) = 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum, hsum_enn]
  exact ENNReal.ofReal_eq_one.mp hof

/-- Summability of $m \mapsto b_m q^{-m}$. -/
theorem summable_returnPathCount_div_qSlope_pow :
    Summable fun m : ℕ ↦ (returnPathCount m : ℝ) / (qSlope ^ m : ℝ) :=
  summable_and_tsum_returnPathCount_div_qSlope_pow.1

/-- **Return law (`\label{eq:return-law}`):** $\sum_{m = 0}^\infty b_m q^{-m} = 1$. -/
theorem tsum_returnPathCount_div_qSlope_pow_eq_one :
    ∑' m : ℕ, (returnPathCount m : ℝ) / (qSlope ^ m : ℝ) = 1 :=
  summable_and_tsum_returnPathCount_div_qSlope_pow.2

/-- Total expected block length across `ReturnPath` equals `blockKernel.meanReturnTime baseState`,
which is strictly less than `∞`. -/
theorem tsum_blocks_mul_prob_eq_meanReturnTime :
    (∑' γ : ReturnPath, (γ.blocks : ℝ≥0∞) * ENNReal.ofReal γ.prob) =
      blockKernel.meanReturnTime baseState ∧ blockKernel.meanReturnTime baseState < ∞ := by
  have hrec : blockKernel.IsRecurrent baseState := isPositiveRecurrent_baseState.isRecurrent
  have hgap :
      ∫⁻ ω, (returnGap (fun n (ω : ℕ → BlockState) ↦ ω n) baseState 0 ω : ℝ≥0∞)
        ∂markovChainLaw (Measure.dirac baseState) blockKernel =
      blockKernel.meanReturnTime baseState := hrec.lintegral_returnGap 0
  have hret : ∀ᵐ ω ∂markovChainLaw (Measure.dirac baseState) blockKernel,
      {n | ω n = baseState}.Infinite :=
    blockKernel.ae_infinite_setOf_eq_markovChainLaw_dirac (Kernel.isRecurrent_iff.mp hrec)
  have hlaw : HasLaw (excursionProcess (fun n (ω : ℕ → BlockState) ↦ ω n) baseState 0)
      (excursionLaw blockKernel baseState) (markovChainLaw (Measure.dirac baseState) blockKernel) :=
    ⟨TauCeti.Probability.aemeasurable_excursionProcess
        (fun n ↦ (measurable_pi_apply n).aemeasurable) baseState
        (measurableSet_singleton baseState) 0,
      map_excursionProcess_eq_excursionLaw 0
        (hret.mono fun _ hx ↦ exists_visitCount_of_infinite hx 1)⟩
  have hgap_ae :
      (fun ω : ℕ → BlockState ↦
        (returnGap (fun n (ω : ℕ → BlockState) ↦ ω n) baseState 0 ω : ℝ≥0∞)) =ᵐ[
          markovChainLaw (Measure.dirac baseState) blockKernel]
      fun ω ↦ ((excursion ω baseState 0).length : ℝ≥0∞) + 1 := by
    filter_upwards [hret] with ω hω
    rw [returnGap_eq_length_excursion_add_one (exists_visitCount_of_infinite hω 1)]
    norm_cast
  have hmean_ex :
      blockKernel.meanReturnTime baseState =
        ∫⁻ e : List BlockState, ((e.length : ℝ≥0∞) + 1) ∂excursionLaw blockKernel baseState := by
    have hcomp := hlaw.lintegral_comp
      (Measurable.of_discrete :
        Measurable fun e : List BlockState ↦ ((e.length : ℝ≥0∞) + 1)).aemeasurable
    rw [← hgap, lintegral_congr_ae hgap_ae]
    simpa only [Function.comp_apply, excursionProcess_apply] using hcomp
  rw [lintegral_countable'] at hmean_ex
  have hvisit :
      ∀ᵐ x ∂markovChainLaw (Measure.dirac baseState) blockKernel,
        ∃ n, x n = baseState ∧ visitCount x baseState n = 1 :=
    hret.mono fun _ hx ↦ exists_visitCount_of_infinite hx 1
  have hsum_e :
      (∑' e : List BlockState,
          ((e.length : ℝ≥0∞) + 1) * excursionLaw blockKernel baseState {e}) =
        ∑' e : {e : List BlockState // baseState ∉ e},
          ∑' γ : {γ : ReturnPath // γ.blockExcursion = e.1},
            (γ.1.blocks : ℝ≥0∞) * ENNReal.ofReal γ.1.prob := by
    rw [tsum_subtype_compl_eq_of_eq_zero {e : List BlockState | baseState ∉ e}
      (fun e ↦ ((e.length : ℝ≥0∞) + 1) * excursionLaw blockKernel baseState {e})
      fun e he ↦ by rw [excursionLaw_apply_singleton_of_mem (not_not.mp he), mul_zero]]
    refine tsum_congr fun ⟨e, he⟩ ↦ ?_
    rw [excursionLaw_apply_singleton hvisit he, excursionWeight_blockKernel_eq he,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun ⟨γ, hγ⟩ ↦ ?_
    have hlen : ((e.length : ℝ≥0∞) + 1) = (γ.blocks : ℝ≥0∞) := by
      have hn : e.length + 1 = γ.blocks := by
        rw [← hγ, γ.length_blockExcursion_add_one]
      exact_mod_cast hn
    rw [hlen]
  have hmean_eq :
      blockKernel.meanReturnTime baseState =
        ∑' γ : ReturnPath, (γ.blocks : ℝ≥0∞) * ENNReal.ofReal γ.prob := by
    rw [hmean_ex, hsum_e]
    let g : ReturnPath → {e : List BlockState // baseState ∉ e} :=
      fun γ ↦ ⟨γ.blockExcursion, γ.baseState_not_mem_blockExcursion⟩
    have hf := tsum_fiberwise
      (fun γ : ReturnPath ↦ (γ.blocks : ℝ≥0∞) * ENNReal.ofReal γ.prob) g
    rw [← hf]
    refine tsum_congr fun e ↦ ?_
    let eq : {γ : ReturnPath // γ.blockExcursion = e.1} ≃ (g ⁻¹' {e}) :=
      { toFun := fun ⟨γ, hγ⟩ ↦ ⟨γ, Subtype.ext hγ⟩
        invFun := fun ⟨γ, hγ⟩ ↦ ⟨γ, congrArg Subtype.val hγ⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact eq.tsum_eq
      (fun b : g ⁻¹' {e} ↦ (b.1.blocks : ℝ≥0∞) * ENNReal.ofReal b.1.prob)
  exact ⟨hmean_eq.symm, lt_top_iff_ne_top.mpr isPositiveRecurrent_baseState.meanReturnTime_ne_top⟩

/-- **Finite mean exponent (`\label{eq:finite-mean}`).** The sequence $m \mapsto m b_m q^{-m}$ is
summable with strictly positive finite sum $\mu = \sum_{m \ge 1} m b_m q^{-m}$. -/
theorem summable_mul_returnPathCount_div_qSlope_pow :
    Summable (fun m : ℕ ↦ (m : ℝ) * ((returnPathCount m : ℝ) / (qSlope ^ m : ℝ))) ∧
      0 < ∑' m : ℕ, (m : ℝ) * ((returnPathCount m : ℝ) / (qSlope ^ m : ℝ)) := by
  have hfib :
      (∑' m : ℕ, (m : ℝ≥0∞) * ENNReal.ofReal ((returnPathCount m : ℝ) / (qSlope ^ m : ℝ))) =
        ∑' γ : ReturnPath, (γ.exp : ℝ≥0∞) * ENNReal.ofReal γ.prob := by
    have hsplit := tsum_fiberwise
      (fun γ : ReturnPath ↦ (γ.exp : ℝ≥0∞) * ENNReal.ofReal γ.prob) ReturnPath.exp
    rw [← hsplit]
    refine tsum_congr fun m ↦ ?_
    let eq : returnPathSet m ≃ (ReturnPath.exp ⁻¹' {m}) :=
      { toFun := fun ⟨γ, hγ⟩ ↦ ⟨γ, hγ⟩
        invFun := fun ⟨γ, hγ⟩ ↦ ⟨γ, hγ⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← eq.tsum_eq (fun b : ReturnPath.exp ⁻¹' {m} ↦ (b.1.exp : ℝ≥0∞) * ENNReal.ofReal b.1.prob)]
    have hm_fin := returnPathSet_finite m
    have : Fintype (returnPathSet m) := hm_fin.fintype
    rw [tsum_fintype]
    have hsum_const :
        (∑ γ : returnPathSet m,
          (fun b : ReturnPath.exp ⁻¹' {m} ↦
            (b.1.exp : ℝ≥0∞) * ENNReal.ofReal b.1.prob) (eq γ)) =
          ∑ _γ : returnPathSet m, (m : ℝ≥0∞) * ENNReal.ofReal (((qSlope ^ m : ℕ) : ℝ)⁻¹) := by
      refine Finset.sum_congr rfl fun ⟨γ, hγ⟩ _ ↦ ?_
      have hm : γ.exp = m := mem_returnPathSet_iff.mp hγ
      change (γ.exp : ℝ≥0∞) * ENNReal.ofReal γ.prob = _
      rw [hm, ReturnPath.prob_eq_inv_qSlope_pow, hm]
    rw [hsum_const, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card (returnPathSet m) = returnPathCount m := by
      rw [returnPathCount_def, Set.ncard_eq_toFinset_card _ hm_fin]
      exact (Set.Finite.card_toFinset hm_fin).symm
    rw [hcard, nsmul_eq_mul, div_eq_mul_inv, Nat.cast_pow, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    ring
  have hdom :
      69 * (∑' γ : ReturnPath, (γ.exp : ℝ≥0∞) * ENNReal.ofReal γ.prob) ≤
        (2 * (blockSteps : ℝ≥0∞)) *
          ∑' γ : ReturnPath, (γ.blocks : ℝ≥0∞) * ENNReal.ofReal γ.prob := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun γ ↦ ?_
    have h69 : 69 * γ.exp ≤ 2 * (blockSteps * γ.blocks) := by
      have h := γ.steps_le_sixty_nine_mul_exp.2
      rw [ReturnPath.steps_def, mul_comm γ.blocks blockSteps] at h
      exact h
    calc (69 : ℝ≥0∞) * ((γ.exp : ℝ≥0∞) * ENNReal.ofReal γ.prob)
        = ((69 * γ.exp : ℕ) : ℝ≥0∞) * ENNReal.ofReal γ.prob := by push_cast; ring
      _ ≤ ((2 * (blockSteps * γ.blocks) : ℕ) : ℝ≥0∞) * ENNReal.ofReal γ.prob := by
          gcongr
      _ = (2 * (blockSteps : ℝ≥0∞)) * ((γ.blocks : ℝ≥0∞) * ENNReal.ofReal γ.prob) := by
          push_cast; ring
  have ⟨hblocks_eq, hblocks_lt⟩ := tsum_blocks_mul_prob_eq_meanReturnTime
  rw [hblocks_eq] at hdom
  have hrhs_lt : (2 * (blockSteps : ℝ≥0∞)) * blockKernel.meanReturnTime baseState < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) (ENNReal.natCast_ne_top _).lt_top)
      hblocks_lt
  have h69_lt :
      69 * (∑' γ : ReturnPath, (γ.exp : ℝ≥0∞) * ENNReal.ofReal γ.prob) < ⊤ :=
    lt_of_le_of_lt hdom hrhs_lt
  have hsum_enn_lt : (∑' m : ℕ,
      ENNReal.ofReal ((m : ℝ) * ((returnPathCount m : ℝ) / (qSlope ^ m : ℝ)))) ≠ ⊤ := by
    have hrew :
        (∑' m : ℕ, ENNReal.ofReal ((m : ℝ) * ((returnPathCount m : ℝ) / (qSlope ^ m : ℝ)))) =
          ∑' γ : ReturnPath, (γ.exp : ℝ≥0∞) * ENNReal.ofReal γ.prob := by
      rw [← hfib]
      refine tsum_congr fun m ↦ ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [hrew]
    intro htop
    rw [htop] at h69_lt
    have h69_eq_top : (69 : ℝ≥0∞) * ⊤ = ⊤ := ENNReal.mul_top (by norm_num)
    rw [h69_eq_top] at h69_lt
    exact (lt_self_iff_false ⊤).mp h69_lt
  have hnn : ∀ m : ℕ, 0 ≤ (m : ℝ) * ((returnPathCount m : ℝ) / (qSlope ^ m : ℝ)) := fun m ↦ by
    positivity
  have hsum := summable_of_tsum_ofReal_ne_top hnn hsum_enn_lt
  refine ⟨hsum, ?_⟩
  have hle :
      (∑' m : ℕ, (returnPathCount m : ℝ) / (qSlope ^ m : ℝ)) ≤
        ∑' m : ℕ, (m : ℝ) * ((returnPathCount m : ℝ) / (qSlope ^ m : ℝ)) := by
    refine summable_returnPathCount_div_qSlope_pow.tsum_le_tsum (fun m ↦ ?_) hsum
    rcases m with _ | m
    · simp [returnPathCount_zero]
    · have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by norm_cast; omega
      exact le_mul_of_one_le_left (by positivity) hm1
  linarith [tsum_returnPathCount_div_qSlope_pow_eq_one]

/-- Finite mean exponent $\mu = \sum_{m \ge 1} m b_m q^{-m} > 0$. -/
noncomputable def meanReturnExp : ℝ :=
  ∑' m : ℕ, (m : ℝ) * ((returnPathCount m : ℝ) / (qSlope ^ m : ℝ))

/-- Definitional equality for `meanReturnExp`. -/
theorem meanReturnExp_def :
    meanReturnExp = ∑' m : ℕ, (m : ℝ) * ((returnPathCount m : ℝ) / (qSlope ^ m : ℝ)) :=
  rfl

/-- `meanReturnExp` is strictly positive. -/
theorem meanReturnExp_pos : 0 < meanReturnExp :=
  summable_mul_returnPathCount_div_qSlope_pow.2

end Papers.arxiv_2608_07910
