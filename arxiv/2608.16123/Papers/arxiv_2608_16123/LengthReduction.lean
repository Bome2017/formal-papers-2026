module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Vaughn, "A Simple Las Vegas
   Algorithm for Sparse Nonnegative Convolution", arXiv:2608.16123,
   https://arxiv.org/abs/2608.16123. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16123.RecoveryTrial
public import Papers.arxiv_2608_16123.HashMoments

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Length Reduction, `ConvolutionTrial`, and Lemma `lem:convolution_trial`

Algorithm 3 (`alg:convolution_trial`), Lemma `lem:convolution_trial`, and the word-RAM
magnitude bounds from Preliminaries and Section 6 (`sec:length_reduction`) of Trevor Vaughn,
"A Simple Las Vegas Algorithm for Sparse Nonnegative Convolution" (`arXiv:2608.16123`).

## Main definitions

- `runPairTwicePMF`, `runPairsTwicePMF`: doubled inner `LiftedTrial` calls with modular folding.
- `convolutionTrialPMF`: Algorithm 3 (`alg:convolution_trial`, `main.tex:737-789`).

## Main results

- `convolutionTrialPMF_sound`: zero-error Las Vegas soundness of `convolutionTrialPMF`.
- `convolutionTrial_spec`: Lemma `lem:convolution_trial` (`main.tex:791-797`):
  $O(T \log(T+2))$ operations, zero error, and success probability $> 9/10$ when $T \ge t$.
- `word_ram_magnitude_bounds`: polynomial $O((n(\Delta+1))^6)$ upper bounds on every index,
  modulus, coefficient, moment, and variance-test product (`main.tex:163-168`).

## References

- Trevor Vaughn, *A Simple Las Vegas Algorithm for Sparse Nonnegative Convolution*,
  `arXiv:2608.16123` (2026), Preliminaries and Section 6.
-/

public section

namespace Papers.arxiv_2608_16123

open Cslib.Algorithms.Lean
open scoped ENNReal

/-! ### Doubled inner `LiftedTrial` calls (`main.tex:756-771`) -/

/-- Run `liftedTrialPMF m T' P_sp Q_sp` up to twice independently and fold the successful ordinary
convolution modulo `m` (`main.tex:757-770`). -/
noncomputable def runPairTwicePMF (m T' : ℕ) (P_sp Q_sp : SparseVec) :
    PMF (TimeM ℕ (Option SparseVec)) :=
  (liftedTrialPMF m T' P_sp Q_sp).bind fun res1 ↦
    match res1.ret with
    | some F_sp =>
      let folded := foldModM m F_sp
      PMF.pure ⟨some folded.ret, res1.time + folded.time⟩
    | none =>
      (liftedTrialPMF m T' P_sp Q_sp).map fun res2 ↦
        match res2.ret with
        | some F_sp =>
          let folded := foldModM m F_sp
          ⟨some folded.ret, res1.time + res2.time + folded.time⟩
        | none => ⟨none, res1.time + res2.time⟩

/-- Execute `runPairTwicePMF` across a list of `(P_sp, Q_sp)` pairs, aborting on the first failure.
-/
noncomputable def runPairsTwicePMF (m T' : ℕ) :
    List (SparseVec × SparseVec) → PMF (TimeM ℕ (Option (List SparseVec)))
  | [] => PMF.pure ⟨some [], 0⟩
  | (P_sp, Q_sp) :: rest =>
    (runPairTwicePMF m T' P_sp Q_sp).bind fun res1 ↦
      match res1.ret with
      | none => PMF.pure ⟨none, res1.time⟩
      | some F_sp =>
        (runPairsTwicePMF m T' rest).map fun res2 ↦
          match res2.ret with
          | none => ⟨none, res1.time + res2.time⟩
          | some Fs => ⟨some (F_sp :: Fs), res1.time + res2.time⟩

/-- Soundness, sortedness, and length bound of `runPairTwicePMF`. -/
theorem runPairTwicePMF_sound {m T' : ℕ} [NeZero m] {P_sp Q_sp : SparseVec} {P Q : Fin m → ℕ}
    (hP : Represents P_sp P) (hQ : Represents Q_sp Q)
    (res : TimeM ℕ (Option SparseVec)) (hres : res ∈ (runPairTwicePMF m T' P_sp Q_sp).support)
    (Fbar : SparseVec) (hret : res.ret = some Fbar) :
    Represents Fbar (cyclicConvNat P Q) ∧ (Fbar.map Prod.fst).Pairwise (· < ·) ∧
      Fbar.length ≤ 2 ^ liftDim m T' * T' := by
  unfold runPairTwicePMF at hres
  rw [PMF.mem_support_bind_iff] at hres
  obtain ⟨res1, hres1, hcont⟩ := hres
  cases h1 : res1.ret with
  | some F_sp =>
    rw [h1] at hcont
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hcont
    subst hcont
    simp only [Option.some.injEq] at hret
    subst hret
    have hF := liftedTrialPMF_sound hP hQ res1 hres1 F_sp h1
    have hlen := liftedTrialPMF_ret_length_le res1 hres1 F_sp h1
    exact ⟨foldModM_represents hF, foldModM_pairwise_lt m F_sp,
      (foldModM_length_le m F_sp).trans hlen⟩
  | none =>
    rw [h1] at hcont
    simp only [PMF.mem_support_map_iff] at hcont
    obtain ⟨res2, hres2, rfl⟩ := hcont
    cases h2 : res2.ret with
    | none => rw [h2] at hret; simp at hret
    | some F_sp =>
      rw [h2] at hret
      simp only [Option.some.injEq] at hret
      subst hret
      have hF := liftedTrialPMF_sound hP hQ res2 hres2 F_sp h2
      have hlen := liftedTrialPMF_ret_length_le res2 hres2 F_sp h2
      exact ⟨foldModM_represents hF, foldModM_pairwise_lt m F_sp,
        (foldModM_length_le m F_sp).trans hlen⟩

/-- Failure probability of `runPairTwicePMF` is at most `1 / 100` whenever `T' ≥ |supp (P ⋆ Q)|`
and `2 ≤ T'`. -/
theorem runPairTwicePMF_fail_prob_le {m T' : ℕ} {P_sp Q_sp : SparseVec} {P Q : Fin m → ℕ}
    (hT2 : 2 ≤ T') (hP : Represents P_sp P) (hQ : Represents Q_sp Q)
    (hTt : (supp (conv P Q)).card ≤ T') :
    (runPairTwicePMF m T' P_sp Q_sp).toOuterMeasure {res | res.ret.isNone} ≤ (1 : ℝ≥0∞) / 100 := by
  set μ := liftedTrialPMF m T' P_sp Q_sp
  have hgt : (9 : ℝ≥0∞) / 10 < μ.toOuterMeasure {res | res.ret.isSome} :=
    liftedTrialPMF_success_prob_gt hT2 hP hQ hTt
  have hfail1 : μ.toOuterMeasure {res | res.ret.isNone} ≤ (1 : ℝ≥0∞) / 10 := by
    have hcompl : {res : TimeM ℕ (Option SparseVec) | res.ret.isSome}ᶜ =
      {res | res.ret.isNone} := by
      ext r; simp [Option.isSome_iff_ne_none, Option.isNone_iff_eq_none]
    have hsum1 := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal μ {res | res.ret.isSome}
    rw [hcompl] at hsum1
    have h910 : (9 : ℝ≥0∞) / 10 + (1 : ℝ≥0∞) / 10 = 1 := by
      rw [← ENNReal.add_div, show (9 : ℝ≥0∞) + 1 = 10 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num)]
    by_contra hgt1
    push Not at hgt1
    have hlt1 : 1 < μ.toOuterMeasure {res | res.ret.isSome} +
        μ.toOuterMeasure {res | res.ret.isNone} := by
      calc (1 : ℝ≥0∞) = (9 : ℝ≥0∞) / 10 + (1 : ℝ≥0∞) / 10 := h910.symm
        _ < μ.toOuterMeasure {res | res.ret.isSome} + μ.toOuterMeasure {res | res.ret.isNone} :=
            ENNReal.add_lt_add hgt hgt1
    exact (ne_of_gt hlt1) hsum1
  -- Compute toOuterMeasure of bind directly via tsum
  unfold runPairTwicePMF
  rw [PMF.toOuterMeasure_bind_apply]
  have hterm : ∀ res1 : TimeM ℕ (Option SparseVec),
      μ res1 * (match res1.ret with
        | some F_sp =>
          let folded := foldModM m F_sp
          PMF.pure (⟨some folded.ret, res1.time + folded.time⟩ : TimeM ℕ (Option SparseVec))
        | none =>
          PMF.map (fun res2 : TimeM ℕ (Option SparseVec) ↦ match res2.ret with
            | some F_sp =>
              let folded := foldModM m F_sp
              (⟨some folded.ret, res1.time + res2.time + folded.time⟩ :
                TimeM ℕ (Option SparseVec))
            | none => ⟨none, res1.time + res2.time⟩) μ).toOuterMeasure {res | res.ret.isNone} ≤
      μ res1 * (Set.indicator {r : TimeM ℕ (Option SparseVec) | r.ret.isNone} 1 res1 *
        μ.toOuterMeasure {res | res.ret.isNone}) := by
    intro res1
    cases h1 : res1.ret with
    | some F_sp =>
      simp only [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, Option.isNone_some,
        Bool.false_eq_true, ↓reduceIte, mul_zero]
      exact zero_le
    | none =>
      have hmap : (μ.map fun res2 ↦ match res2.ret with
            | some F_sp =>
              let folded := foldModM m F_sp
              (⟨some folded.ret, res1.time + res2.time + folded.time⟩ :
                TimeM ℕ (Option SparseVec))
            | none => ⟨none, res1.time + res2.time⟩).toOuterMeasure {res | res.ret.isNone} =
          μ.toOuterMeasure {res | res.ret.isNone} := by
        rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
          Cslib.Probability.PMF.tsum_map_mul,
          Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
        refine tsum_congr fun res2 ↦ ?_
        cases h2 : res2.ret <;> simp [h2]
      rw [hmap]
      simp [Set.indicator_of_mem, h1]
  refine (tsum_le_tsum hterm).trans ?_
  calc (∑' res1, μ res1 *
          (Set.indicator {r : TimeM ℕ (Option SparseVec) | r.ret.isNone} 1 res1 *
            μ.toOuterMeasure {res | res.ret.isNone}))
      = (∑' res1, μ res1 *
          Set.indicator {r : TimeM ℕ (Option SparseVec) | r.ret.isNone} 1 res1) *
          μ.toOuterMeasure {res | res.ret.isNone} := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun _ ↦ by ring
    _ = μ.toOuterMeasure {res | res.ret.isNone} * μ.toOuterMeasure {res | res.ret.isNone} := by
        rw [← Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    _ ≤ ((1 : ℝ≥0∞) / 10) * ((1 : ℝ≥0∞) / 10) := mul_le_mul' hfail1 hfail1
    _ = (1 : ℝ≥0∞) / 100 := by
        simp only [div_eq_mul_inv, one_mul]
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num

/-- Time bound for `runPairTwicePMF` when `m ≤ T' ^ 5` and input lengths are `≤ T'`. -/
theorem runPairTwicePMF_time_le {m T' : ℕ} {P_sp Q_sp : SparseVec}
    (hT2 : 2 ≤ T') (hm : m ≤ T' ^ 5) (hPlen : P_sp.length ≤ T') (hQlen : Q_sp.length ≤ T')
    (res : TimeM ℕ (Option SparseVec)) (hres : res ∈ (runPairTwicePMF m T' P_sp Q_sp).support) :
    res.time ≤ 30000000 * 40 ^ 3 * 2 ^ 40 * T' * Nat.log 2 (T' + 2) := by
  have hd_le : liftDim m T' ≤ 40 := by
    simpa using liftDim_le_of_le_pow (c := 5) hm
  have hlog_pos : 1 ≤ Nat.log 2 (T' + 2) := by
    have : 2 ≤ T' + 2 := by omega
    exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hlt_trial : ∀ r ∈ (liftedTrialPMF m T' P_sp Q_sp).support,
      r.time ≤ 10000000 * 40 ^ 3 * 2 ^ 40 * T' * Nat.log 2 (T' + 2) := by
    intro r hr
    have ht := liftedTrialPMF_time_le_nat (n := m) hT2 hPlen hQlen r hr
    have h1 : (liftDim m T') ^ 3 ≤ 40 ^ 3 := Nat.pow_le_pow_left hd_le 3
    have h2 : 2 ^ liftDim m T' ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) hd_le
    have h3 : 10000000 * (liftDim m T') ^ 3 * 2 ^ liftDim m T' ≤ 10000000 * 40 ^ 3 * 2 ^ 40 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    exact ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3))
  have hfold_bound : ∀ F_sp : SparseVec, F_sp.length ≤ 2 ^ liftDim m T' * T' →
      (foldModM m F_sp).time ≤ 10000000 * 40 ^ 3 * 2 ^ 40 * T' * Nat.log 2 (T' + 2) := by
    intro F_sp hFlen
    have h2d : 2 ^ liftDim m T' ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) hd_le
    have hL : F_sp.length ≤ 2 ^ 40 * T' := hFlen.trans (Nat.mul_le_mul_right T' h2d)
    have hclog : Nat.clog 2 F_sp.length ≤ 42 * Nat.log 2 (T' + 2) := by
      apply Nat.clog_le_of_le_pow
      have hTlt : T' + 2 < 2 ^ (Nat.log 2 (T' + 2) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (T' + 2)
      have h40 : 40 + (Nat.log 2 (T' + 2) + 1) ≤ 42 * Nat.log 2 (T' + 2) := by omega
      calc F_sp.length ≤ 2 ^ 40 * T' := hL
        _ ≤ 2 ^ 40 * (T' + 2) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 2 ^ 40 * 2 ^ (Nat.log 2 (T' + 2) + 1) := Nat.mul_le_mul_left _ (le_of_lt hTlt)
        _ = 2 ^ (40 + (Nat.log 2 (T' + 2) + 1)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (42 * Nat.log 2 (T' + 2)) := Nat.pow_le_pow_right (by norm_num) h40
    have hfm := foldModM_time_le m F_sp
    have hmul : F_sp.length * Nat.clog 2 F_sp.length ≤
        (2 ^ 40 * T') * (42 * Nat.log 2 (T' + 2)) := Nat.mul_le_mul hL hclog
    have h1 : 1 ≤ 2 ^ 40 * T' * Nat.log 2 (T' + 2) := by
      nlinarith [Nat.one_le_pow 40 2 (by norm_num)]
    have hL2 : F_sp.length ≤ 2 ^ 40 * T' * Nat.log 2 (T' + 2) :=
      hL.trans (Nat.le_mul_of_pos_right _ hlog_pos)
    nlinarith
  unfold runPairTwicePMF at hres
  rw [PMF.mem_support_bind_iff] at hres
  obtain ⟨res1, hres1, hcont⟩ := hres
  have ht1 := hlt_trial res1 hres1
  cases h1 : res1.ret with
  | some F_sp =>
    rw [h1] at hcont
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hcont
    subst hcont
    have hf := hfold_bound F_sp (liftedTrialPMF_ret_length_le res1 hres1 F_sp h1)
    dsimp only; linarith
  | none =>
    rw [h1] at hcont
    simp only [PMF.mem_support_map_iff] at hcont
    obtain ⟨res2, hres2, rfl⟩ := hcont
    have ht2 := hlt_trial res2 hres2
    cases h2 : res2.ret with
    | none => dsimp only; linarith
    | some F_sp =>
      have hf := hfold_bound F_sp (liftedTrialPMF_ret_length_le res2 hres2 F_sp h2)
      dsimp only; linarith

/-- Helper predicate for a list of pairs of sparse/dense length-`m` vectors. -/
private def PairSpec {m : ℕ} (pairs : List (SparseVec × SparseVec))
    (densePairs : List ((Fin m → ℕ) × (Fin m → ℕ))) : Prop :=
  List.Forall₂ (fun sp dp ↦ Represents sp.1 dp.1 ∧ Represents sp.2 dp.2) pairs densePairs

private theorem runPairsTwicePMF_sound {m T' : ℕ} [NeZero m]
    (pairs : List (SparseVec × SparseVec))
    (densePairs : List ((Fin m → ℕ) × (Fin m → ℕ)))
    (hspec : PairSpec pairs densePairs)
    (res : TimeM ℕ (Option (List SparseVec)))
    (hres : res ∈ (runPairsTwicePMF m T' pairs).support)
    (Fs : List SparseVec) (hret : res.ret = some Fs) :
    List.Forall₂ (fun Fbar dp ↦
      Represents Fbar (cyclicConvNat dp.1 dp.2) ∧
        (Fbar.map Prod.fst).Pairwise (· < ·) ∧
        Fbar.length ≤ 2 ^ liftDim m T' * T') Fs densePairs := by
  induction hspec generalizing res Fs with
  | nil =>
    unfold runPairsTwicePMF at hres
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hres
    subst hres
    simp only [Option.some.injEq] at hret
    subst hret
    exact List.Forall₂.nil
  | @cons sp dp rest drest hhd htl ih =>
    rcases sp with ⟨P_sp, Q_sp⟩
    unfold runPairsTwicePMF at hres
    rw [PMF.mem_support_bind_iff] at hres
    obtain ⟨res1, hres1, hcont⟩ := hres
    cases h1 : res1.ret with
    | none =>
      rw [h1] at hcont
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hcont
      subst hcont; simp at hret
    | some F_sp =>
      rw [h1] at hcont
      simp only [PMF.mem_support_map_iff] at hcont
      obtain ⟨res2, hres2, rfl⟩ := hcont
      cases h2 : res2.ret with
      | none => rw [h2] at hret; simp at hret
      | some Fs_tail =>
        rw [h2] at hret
        simp only [Option.some.injEq] at hret
        subst hret
        exact List.Forall₂.cons
          (runPairTwicePMF_sound hhd.1 hhd.2 res1 hres1 F_sp h1)
          (ih res2 hres2 Fs_tail h2)

private theorem runPairsTwicePMF_time_le {m T' : ℕ}
    (hT2 : 2 ≤ T') (hm : m ≤ T' ^ 5)
    (pairs : List (SparseVec × SparseVec))
    (hlen : ∀ pq ∈ pairs, pq.1.length ≤ T' ∧ pq.2.length ≤ T')
    (res : TimeM ℕ (Option (List SparseVec)))
    (hres : res ∈ (runPairsTwicePMF m T' pairs).support) :
    res.time ≤ pairs.length * (30000000 * 40 ^ 3 * 2 ^ 40 * T' * Nat.log 2 (T' + 2)) := by
  induction pairs generalizing res with
  | nil =>
    unfold runPairsTwicePMF at hres
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hres
    subst hres; simp
  | cons pq rest ih =>
    rcases pq with ⟨P_sp, Q_sp⟩
    have hhd := hlen (P_sp, Q_sp) List.mem_cons_self
    have htl : ∀ p ∈ rest, p.1.length ≤ T' ∧ p.2.length ≤ T' :=
      fun p hp ↦ hlen p (List.mem_cons_of_mem _ hp)
    unfold runPairsTwicePMF at hres
    rw [PMF.mem_support_bind_iff] at hres
    obtain ⟨res1, hres1, hcont⟩ := hres
    have ht1 := runPairTwicePMF_time_le hT2 hm hhd.1 hhd.2 res1 hres1
    cases h1 : res1.ret with
    | none =>
      rw [h1] at hcont
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hcont
      subst hcont
      rw [List.length_cons, Nat.succ_mul]
      dsimp only
      omega
    | some F_sp =>
      rw [h1] at hcont
      simp only [PMF.mem_support_map_iff] at hcont
      obtain ⟨res2, hres2, rfl⟩ := hcont
      have ht2 := ih htl res2 hres2
      rw [List.length_cons, Nat.succ_mul]
      cases res2.ret <;> dsimp only <;> omega

private theorem runPairsTwicePMF_fail_prob_le {m T' : ℕ}
    (hT2 : 2 ≤ T')
    (pairs : List (SparseVec × SparseVec))
    (densePairs : List ((Fin m → ℕ) × (Fin m → ℕ)))
    (hspec : PairSpec pairs densePairs)
    (hcard : ∀ dp ∈ densePairs, (supp (conv dp.1 dp.2)).card ≤ T') :
    (runPairsTwicePMF m T' pairs).toOuterMeasure {res | res.ret.isNone} ≤
      (pairs.length : ℝ≥0∞) / 100 := by
  induction hspec with
  | nil =>
    unfold runPairsTwicePMF
    simp [PMF.toOuterMeasure_pure_apply]
  | @cons sp dp rest drest hhd htl ih =>
    rcases sp with ⟨P_sp, Q_sp⟩
    have hhd_card : (supp (conv dp.1 dp.2)).card ≤ T' := hcard dp List.mem_cons_self
    have htl_card : ∀ d ∈ drest, (supp (conv d.1 d.2)).card ≤ T' :=
      fun d hd ↦ hcard d (List.mem_cons_of_mem _ hd)
    unfold runPairsTwicePMF
    have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_le
      (runPairTwicePMF m T' P_sp Q_sp)
      (fun res1 : TimeM ℕ (Option SparseVec) ↦ match res1.ret with
        | none => PMF.pure (⟨none, res1.time⟩ : TimeM ℕ (Option (List SparseVec)))
        | some F_sp => (runPairsTwicePMF m T' rest).map fun res2 ↦
            match res2.ret with
            | none => (⟨none, res1.time + res2.time⟩ : TimeM ℕ (Option (List SparseVec)))
            | some Fs => ⟨some (F_sp :: Fs), res1.time + res2.time⟩)
      {res1 | res1.ret.isSome}
      {res : TimeM ℕ (Option (List SparseVec)) | res.ret.isNone}
      ((rest.length : ℝ≥0∞) / 100)
      (fun res1 _ hsome ↦ by
        obtain ⟨F_sp, hF⟩ := Option.isSome_iff_exists.mp hsome
        rw [hF]
        have hmap : ((runPairsTwicePMF m T' rest).map fun res2 ↦ match res2.ret with
            | none => (⟨none, res1.time + res2.time⟩ : TimeM ℕ (Option (List SparseVec)))
            | some Fs => ⟨some (F_sp :: Fs), res1.time + res2.time⟩).toOuterMeasure
              {res | res.ret.isNone} =
            (runPairsTwicePMF m T' rest).toOuterMeasure {res | res.ret.isNone} := by
          rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
            Cslib.Probability.PMF.tsum_map_mul,
            Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
          refine tsum_congr fun res2 ↦ ?_
          cases h2 : res2.ret <;> simp [h2]
        rw [hmap]
        exact ih htl_card)
    have hcompl : {res1 : TimeM ℕ (Option SparseVec) | res1.ret.isSome}ᶜ =
        {res1 | res1.ret.isNone} := by
      ext r; simp [Option.isSome_iff_ne_none, Option.isNone_iff_eq_none]
    rw [hcompl] at hbind
    have h1 := runPairTwicePMF_fail_prob_le hT2 hhd.1 hhd.2 hhd_card
    calc _ ≤ (1 : ℝ≥0∞) / 100 + (rest.length : ℝ≥0∞) / 100 :=
          hbind.trans (by gcongr)
      _ = (((P_sp, Q_sp) :: rest).length : ℝ≥0∞) / 100 := by
          rw [← ENNReal.add_div, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

/-! ### Algorithm 3: `ConvolutionTrial` (`main.tex:737-789`) -/

/-- **Algorithm 3 (`alg:convolution_trial`, Vaughn `main.tex:737-789`)**:
Given sparse representations `A_sp, B_sp` of `A, B : Fin n → ℕ` and sparsity guess `T`, returns
either `some C_sp` (certified exact `A ⋆ B`) or `none` (`fail`). -/
noncomputable def convolutionTrialPMF (n T : ℕ) (A_sp B_sp : SparseVec) :
    PMF (TimeM ℕ (Option SparseVec)) :=
  if A_sp.isEmpty || B_sp.isEmpty then
    PMF.pure ⟨some [], 1⟩
  else if T < 2 then
    PMF.pure ⟨none, 1⟩
  else
    let a := A_sp.length
    let b := B_sp.length
    let m := 1600 * (a * b) ^ 2
    if 2 * n ≤ m then
      liftedTrialPMF n T A_sp B_sp
    else
      if hm : m = 0 then
        PMF.pure ⟨none, 1⟩
      else
        have : NeZero m := ⟨hm⟩
        (Cslib.Probability.PMF.uniformOfFintype (Fin (bfnMod (2 * n) m))).bind fun s ↦
          let hA_m := hashSparseM (2 * n) m s 0 A_sp
          let hdA_m := hashSparseM (2 * n) m s 1 A_sp
          let hd2A_m := hashSparseM (2 * n) m s 2 A_sp
          let hB_m := hashSparseM (2 * n) m s 0 B_sp
          let hdB_m := hashSparseM (2 * n) m s 1 B_sp
          let hd2B_m := hashSparseM (2 * n) m s 2 B_sp
          let hashTime := 1 + hA_m.time + hdA_m.time + hd2A_m.time +
            hB_m.time + hdB_m.time + hd2B_m.time
          let pairs : List (SparseVec × SparseVec) :=
            [(hA_m.ret, hB_m.ret), (hdA_m.ret, hB_m.ret), (hA_m.ret, hdB_m.ret),
             (hd2A_m.ret, hB_m.ret), (hdA_m.ret, hdB_m.ret), (hA_m.ret, hd2B_m.ret)]
          (runPairsTwicePMF m (4 * T) pairs).map fun pairsRes ↦
            match pairsRes.ret with
            | some [F00, F10, F01, F20, F11, F02] =>
              let Y_m := combine2M F10 F01
              let Z_m := combine3M F20 F11 F02
              let C_m := varianceScanM n F00 Y_m.ret Z_m.ret
              let massC := (C_m.ret.map Prod.snd).sum
              let massA := (A_sp.map Prod.snd).sum
              let massB := (B_sp.map Prod.snd).sum
              let certTime := A_sp.length + B_sp.length + C_m.ret.length + 2
              let totTime := hashTime + pairsRes.time + Y_m.time + Z_m.time + C_m.time + certTime
              if massC = massA * massB then ⟨some C_m.ret, totTime⟩
              else ⟨none, totTime⟩
            | _ => ⟨none, hashTime + pairsRes.time⟩

private theorem forall₂_six {α β : Type*} {R : α → β → Prop} {l : List α}
    {b0 b1 b2 b3 b4 b5 : β} (h : List.Forall₂ R l [b0, b1, b2, b3, b4, b5]) :
    ∃ a0 a1 a2 a3 a4 a5, l = [a0, a1, a2, a3, a4, a5] ∧
      R a0 b0 ∧ R a1 b1 ∧ R a2 b2 ∧ R a3 b3 ∧ R a4 b4 ∧ R a5 b5 := by
  rcases h with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, h6⟩⟩⟩⟩⟩⟩
  cases h6
  exact ⟨_, _, _, _, _, _, rfl, h0, h1, h2, h3, h4, h5⟩

/-- Zero-error soundness of `convolutionTrialPMF`: whenever it returns `some C_sp`, `C_sp`
faithfully represents `conv A B` (`main.tex:800-808`). -/
theorem convolutionTrialPMF_sound {n T : ℕ} {A_sp B_sp : SparseVec} {A B : Fin n → ℕ}
    (hA : Represents A_sp A) (hB : Represents B_sp B)
    (res : TimeM ℕ (Option SparseVec)) (hres : res ∈ (convolutionTrialPMF n T A_sp B_sp).support)
    (C_sp : SparseVec) (hret : res.ret = some C_sp) :
    Represents C_sp (conv A B) := by
  unfold convolutionTrialPMF at hres
  by_cases hzero : A_sp.isEmpty || B_sp.isEmpty
  · simp only [hzero, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hres
    subst hres; simp only [Option.some.injEq] at hret; subst hret
    have hAB0 : conv A B = 0 := by
      rcases Bool.or_eq_true_iff.mp hzero with hAz | hBz
      · rw [hA.isEmpty_iff.mp hAz, conv_zero_left]
      · rw [hB.isEmpty_iff.mp hBz, conv_zero_right]
    rw [hAB0]; exact represents_nil_zero (2 * n - 1)
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte] at hres
    by_cases hT2 : T < 2
    · simp only [hT2, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hres
      subst hres; simp at hret
    · simp only [hT2, ↓reduceIte] at hres
      by_cases h2nm : 2 * n ≤ 1600 * (A_sp.length * B_sp.length) ^ 2
      · simp only [h2nm, ↓reduceIte] at hres
        exact liftedTrialPMF_sound hA hB res hres C_sp hret
      · simp only [h2nm, ↓reduceIte] at hres
        by_cases hm : 1600 * (A_sp.length * B_sp.length) ^ 2 = 0
        · simp only [hm, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hres
          subst hres; simp at hret
        · simp only [hm, ↓reduceDIte] at hres
          let m := 1600 * (A_sp.length * B_sp.length) ^ 2
          have : NeZero m := ⟨hm⟩
          rw [PMF.mem_support_bind_iff] at hres
          obtain ⟨s, -, hmap⟩ := hres
          simp only [PMF.mem_support_map_iff] at hmap
          obtain ⟨pairsRes, hpairs_supp, rfl⟩ := hmap
          set h := bfnHash (2 * n) m s
          have hA0 : Represents (hashSparseM (2 * n) m s 0 A_sp).ret (hashVec h A) := by
            have hfun : (fun x : Fin n ↦ x.val ^ 0 * A x) = A := by funext x; simp
            rw [← hfun]
            exact hashSparseM_represents (N := 2 * n) (m := m) (s := s) (pow := 0) hA
          have hA1 : Represents (hashSparseM (2 * n) m s 1 A_sp).ret
              (hashVec h (derivVec A)) := by
            have hfun : (fun x : Fin n ↦ x.val ^ 1 * A x) = derivVec A := by
              funext x; rw [derivVec_apply, pow_one]
            rw [← hfun]
            exact hashSparseM_represents (N := 2 * n) (m := m) (s := s) (pow := 1) hA
          have hA2 : Represents (hashSparseM (2 * n) m s 2 A_sp).ret
              (hashVec h (deriv2Vec A)) := by
            have hfun : (fun x : Fin n ↦ x.val ^ 2 * A x) = deriv2Vec A := by
              funext x; rw [deriv2Vec_apply]
            rw [← hfun]
            exact hashSparseM_represents (N := 2 * n) (m := m) (s := s) (pow := 2) hA
          have hB0 : Represents (hashSparseM (2 * n) m s 0 B_sp).ret (hashVec h B) := by
            have hfun : (fun y : Fin n ↦ y.val ^ 0 * B y) = B := by funext y; simp
            rw [← hfun]
            exact hashSparseM_represents (N := 2 * n) (m := m) (s := s) (pow := 0) hB
          have hB1 : Represents (hashSparseM (2 * n) m s 1 B_sp).ret
              (hashVec h (derivVec B)) := by
            have hfun : (fun y : Fin n ↦ y.val ^ 1 * B y) = derivVec B := by
              funext y; rw [derivVec_apply, pow_one]
            rw [← hfun]
            exact hashSparseM_represents (N := 2 * n) (m := m) (s := s) (pow := 1) hB
          have hB2 : Represents (hashSparseM (2 * n) m s 2 B_sp).ret
              (hashVec h (deriv2Vec B)) := by
            have hfun : (fun y : Fin n ↦ y.val ^ 2 * B y) = deriv2Vec B := by
              funext y; rw [deriv2Vec_apply]
            rw [← hfun]
            exact hashSparseM_represents (N := 2 * n) (m := m) (s := s) (pow := 2) hB
          set densePairs : List ((Fin m → ℕ) × (Fin m → ℕ)) :=
            [(hashVec h A, hashVec h B), (hashVec h (derivVec A), hashVec h B),
             (hashVec h A, hashVec h (derivVec B)), (hashVec h (deriv2Vec A), hashVec h B),
             (hashVec h (derivVec A), hashVec h (derivVec B)),
             (hashVec h A, hashVec h (deriv2Vec B))]
          set sparsePairs : List (SparseVec × SparseVec) :=
            [((hashSparseM (2 * n) m s 0 A_sp).ret, (hashSparseM (2 * n) m s 0 B_sp).ret),
             ((hashSparseM (2 * n) m s 1 A_sp).ret, (hashSparseM (2 * n) m s 0 B_sp).ret),
             ((hashSparseM (2 * n) m s 0 A_sp).ret, (hashSparseM (2 * n) m s 1 B_sp).ret),
             ((hashSparseM (2 * n) m s 2 A_sp).ret, (hashSparseM (2 * n) m s 0 B_sp).ret),
             ((hashSparseM (2 * n) m s 1 A_sp).ret, (hashSparseM (2 * n) m s 1 B_sp).ret),
             ((hashSparseM (2 * n) m s 0 A_sp).ret, (hashSparseM (2 * n) m s 2 B_sp).ret)]
          have hspec : PairSpec sparsePairs densePairs :=
            List.Forall₂.cons ⟨hA0, hB0⟩ <| List.Forall₂.cons ⟨hA1, hB0⟩ <|
            List.Forall₂.cons ⟨hA0, hB1⟩ <| List.Forall₂.cons ⟨hA2, hB0⟩ <|
            List.Forall₂.cons ⟨hA1, hB1⟩ <| List.Forall₂.cons ⟨hA0, hB2⟩ List.Forall₂.nil
          cases hpr : pairsRes.ret with
          | none => rw [hpr] at hret; simp at hret
          | some Fs =>
            have hFs := runPairsTwicePMF_sound sparsePairs densePairs hspec pairsRes hpairs_supp
              Fs hpr
            dsimp only [densePairs] at hFs
            obtain ⟨F00, F10, F01, F20, F11, F02, rfl, h00, h10, h01, h20, h11, h02⟩ :=
              forall₂_six hFs
            rw [hpr] at hret
            dsimp only at hret
            by_cases hmass :
                ((varianceScanM n F00 (combine2M F10 F01).ret
                  (combine3M F20 F11 F02).ret).ret.map Prod.snd).sum =
                  (A_sp.map Prod.snd).sum * (B_sp.map Prod.snd).sum
            · simp only [hmass, ↓reduceIte, Option.some.injEq] at hret
              subst hret
              have hX_rep : Represents F00 (hashX h A B) := by
                have heq : cyclicConvNat (hashVec h A) (hashVec h B) = hashX h A B :=
                  funext fun r ↦ (hashX_apply h A B r).symm
                exact heq ▸ h00.1
              have ⟨hY_rep0, hY_pw⟩ := combine2M_spec h10.1 h01.1
              have hY_rep : Represents (combine2M F10 F01).ret (hashY h A B) := by
                have heq : (fun r ↦ cyclicConvNat (hashVec h (derivVec A)) (hashVec h B) r +
                    cyclicConvNat (hashVec h A) (hashVec h (derivVec B)) r) = hashY h A B :=
                  funext fun r ↦ (hashY_apply h A B r).symm
                exact heq ▸ hY_rep0
              have ⟨hZ_rep0, hZ_pw⟩ := combine3M_spec h20.1 h11.1 h02.1
              have hZ_rep : Represents (combine3M F20 F11 F02).ret (hashZ h A B) := by
                have heq : (fun r ↦ cyclicConvNat (hashVec h (deriv2Vec A)) (hashVec h B) r +
                    2 * cyclicConvNat (hashVec h (derivVec A)) (hashVec h (derivVec B)) r +
                    cyclicConvNat (hashVec h A) (hashVec h (deriv2Vec B)) r) = hashZ h A B :=
                  funext fun r ↦ (hashZ_apply h A B r).symm
                exact heq ▸ hZ_rep0
              have hvalid := varianceScanM_valid n F00 (combine2M F10 F01).ret
                (combine3M F20 F11 F02).ret
              have hle : ∀ z : Fin (2 * n - 1),
                  sparseEval (varianceScanM n F00 (combine2M F10 F01).ret
                    (combine3M F20 F11 F02).ret).ret z.val ≤ conv A B z :=
                varianceScanM_eval_le hX_rep hY_rep hZ_rep h00.2.1 hY_pw hZ_pw
              have hsum_eq :
                  ∑ z : Fin (2 * n - 1),
                    sparseEval (varianceScanM n F00 (combine2M F10 F01).ret
                      (combine3M F20 F11 F02).ret).ret z.val =
                    ∑ z : Fin (2 * n - 1), conv A B z := by
                have hC_l1 := (hvalid.represents_denseOfSparse).sum_snd_eq_l1Norm
                rw [l1Norm_eq_sum] at hC_l1
                simp_rw [denseOfSparse_apply] at hC_l1
                rw [← hC_l1, hmass, hA.sum_snd_eq_l1Norm, hB.sum_snd_eq_l1Norm, ← l1Norm_conv,
                  l1Norm_eq_sum]
              have heq_all : ∀ z : Fin (2 * n - 1),
                  sparseEval (varianceScanM n F00 (combine2M F10 F01).ret
                    (combine3M F20 F11 F02).ret).ret z.val = conv A B z := by
                intro z
                exact (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)).mp hsum_eq z
                  (Finset.mem_univ z)
              exact (represents_iff _ _).mpr ⟨hvalid, heq_all⟩
            · simp only [hmass, ↓reduceIte] at hret
              simp at hret

/-- Explicit universal time bound for `convolutionTrialPMF` (`main.tex:838-861`). -/
theorem convolutionTrialPMF_time_le {n T : ℕ} {A_sp B_sp : SparseVec}
    (hTmax : max A_sp.length (max B_sp.length 2) ≤ T)
    (res : TimeM ℕ (Option SparseVec)) (hres : res ∈ (convolutionTrialPMF n T A_sp B_sp).support) :
    res.time ≤ 10000000 * 112 ^ 3 * 2 ^ 112 * T * Nat.log 2 (T + 2) := by
  have hT2 : 2 ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hTmax)
  have hAlen : A_sp.length ≤ T := le_trans (le_max_left _ _) hTmax
  have hBlen : B_sp.length ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hTmax)
  have hlog_pos : 1 ≤ Nat.log 2 (T + 2) :=
    Nat.le_log_of_pow_le (by norm_num) (by omega)
  unfold convolutionTrialPMF at hres
  by_cases hzero : A_sp.isEmpty || B_sp.isEmpty
  · simp only [hzero, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hres
    subst hres; dsimp only
    have : 1 ≤ 2 ^ 112 := Nat.one_le_pow 112 2 (by norm_num)
    nlinarith
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte] at hres
    have hnotT2 : ¬ T < 2 := by omega
    simp only [hnotT2, ↓reduceIte] at hres
    set m := 1600 * (A_sp.length * B_sp.length) ^ 2
    by_cases h2nm : 2 * n ≤ 1600 * (A_sp.length * B_sp.length) ^ 2
    · simp only [h2nm, ↓reduceIte] at hres
      have hn_le : n ≤ T ^ 14 := by
        have hm_le : m ≤ 1600 * T ^ 4 := by
          dsimp [m]
          have : A_sp.length * B_sp.length ≤ T * T := Nat.mul_le_mul hAlen hBlen
          have hsq : (A_sp.length * B_sp.length) ^ 2 ≤ (T * T) ^ 2 := Nat.pow_le_pow_left this 2
          calc 1600 * (A_sp.length * B_sp.length) ^ 2 ≤ 1600 * (T * T) ^ 2 :=
                Nat.mul_le_mul_left _ hsq
            _ = 1600 * T ^ 4 := by ring
        have h210 : 800 ≤ T ^ 10 := by
          calc 800 ≤ 2 ^ 10 := by norm_num
            _ ≤ T ^ 10 := Nat.pow_le_pow_left hT2 10
        calc n ≤ 800 * T ^ 4 := by omega
          _ ≤ T ^ 10 * T ^ 4 := Nat.mul_le_mul_right _ h210
          _ = T ^ 14 := by ring
      have hd_le : liftDim n T ≤ 112 := by
        simpa using liftDim_le_of_le_pow (c := 14) hn_le
      have ht := liftedTrialPMF_time_le_nat (n := n) hT2 hAlen hBlen res hres
      have h1 : (liftDim n T) ^ 3 ≤ 112 ^ 3 := Nat.pow_le_pow_left hd_le 3
      have h2 : 2 ^ liftDim n T ≤ 2 ^ 112 := Nat.pow_le_pow_right (by norm_num) hd_le
      have h3 : 10000000 * (liftDim n T) ^ 3 * 2 ^ liftDim n T ≤
          10000000 * 112 ^ 3 * 2 ^ 112 := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      exact ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3))
    · simp only [h2nm, ↓reduceIte] at hres
      by_cases hm0 : 1600 * (A_sp.length * B_sp.length) ^ 2 = 0
      · simp only [hm0, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hres
        subst hres; dsimp only
        have : 1 ≤ 2 ^ 112 := Nat.one_le_pow 112 2 (by norm_num)
        nlinarith
      · simp only [hm0, ↓reduceDIte] at hres
        have : NeZero m := ⟨hm0⟩
        rw [PMF.mem_support_bind_iff] at hres
        obtain ⟨s, -, hmap⟩ := hres
        simp only [PMF.mem_support_map_iff] at hmap
        obtain ⟨pairsRes, hpairs_supp, rfl⟩ := hmap
        -- Bound m ≤ (4 * T) ^ 5
        have hm_pow5 : m ≤ (4 * T) ^ 5 := by
          have h1 : (A_sp.length * B_sp.length) ^ 2 ≤ T ^ 4 := by
            have : A_sp.length * B_sp.length ≤ T ^ 2 := by rw [sq]; exact Nat.mul_le_mul hAlen hBlen
            calc (A_sp.length * B_sp.length) ^ 2 ≤ (T ^ 2) ^ 2 := Nat.pow_le_pow_left this 2
              _ = T ^ 4 := by ring
          calc m = 1600 * (A_sp.length * B_sp.length) ^ 2 := rfl
            _ ≤ 1600 * T ^ 4 := Nat.mul_le_mul_left _ h1
            _ ≤ 2048 * T ^ 4 := by nlinarith
            _ = 1024 * 2 * T ^ 4 := by ring
            _ ≤ 1024 * T * T ^ 4 := by nlinarith
            _ = (4 * T) ^ 5 := by ring
        have hlog4T : Nat.log 2 (4 * T + 2) ≤ 3 * Nat.log 2 (T + 2) := by
          have hlt : 4 * T + 2 < 2 ^ (3 * Nat.log 2 (T + 2) + 1) := by
            have hTlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (T + 2)
            have hexp : Nat.log 2 (T + 2) + 1 + 2 ≤ 3 * Nat.log 2 (T + 2) + 1 := by omega
            calc 4 * T + 2 ≤ 4 * (T + 2) := by omega
              _ < 2 ^ 2 * 2 ^ (Nat.log 2 (T + 2) + 1) :=
                Nat.mul_lt_mul_of_pos_left hTlt (by norm_num)
              _ = 2 ^ (Nat.log 2 (T + 2) + 1 + 2) := by rw [← pow_add, add_comm]
              _ ≤ 2 ^ (3 * Nat.log 2 (T + 2) + 1) := Nat.pow_le_pow_right (by norm_num) hexp
          exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt)
        -- Hash time bound
        have hclog_T : ∀ k, k ≤ T → k * Nat.clog 2 k ≤ 2 * T * Nat.log 2 (T + 2) := by
          intro k hk
          have hc : Nat.clog 2 k ≤ 2 * Nat.log 2 (T + 2) := by
            apply Nat.clog_le_of_le_pow
            have hTlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (T + 2)
            have hexp : Nat.log 2 (T + 2) + 1 ≤ 2 * Nat.log 2 (T + 2) := by omega
            calc k ≤ T + 2 := by omega
              _ ≤ 2 ^ (Nat.log 2 (T + 2) + 1) := le_of_lt hTlt
              _ ≤ 2 ^ (2 * Nat.log 2 (T + 2)) := Nat.pow_le_pow_right (by norm_num) hexp
          calc k * Nat.clog 2 k ≤ T * (2 * Nat.log 2 (T + 2)) := Nat.mul_le_mul hk hc
            _ = 2 * T * Nat.log 2 (T + 2) := by ring
        have hhash_each : ∀ pow (V_sp : SparseVec), V_sp.length ≤ T →
            (hashSparseM (2 * n) m s pow V_sp).time ≤ 11 * T * Nat.log 2 (T + 2) := by
          intro pow V_sp hVlen
          have h1 := hashSparseM_time_le (2 * n) m s pow V_sp
          have h2 := hclog_T V_sp.length hVlen
          have h3 : 8 * V_sp.length + 1 ≤ 9 * T * Nat.log 2 (T + 2) := by nlinarith
          have hsum : 2 * T * Nat.log 2 (T + 2) + 9 * T * Nat.log 2 (T + 2) =
              11 * T * Nat.log 2 (T + 2) := by ring
          omega
        have hhash_tot :
            1 + (hashSparseM (2 * n) m s 0 A_sp).time +
              (hashSparseM (2 * n) m s 1 A_sp).time +
              (hashSparseM (2 * n) m s 2 A_sp).time +
              (hashSparseM (2 * n) m s 0 B_sp).time +
              (hashSparseM (2 * n) m s 1 B_sp).time +
              (hashSparseM (2 * n) m s 2 B_sp).time ≤ 67 * T * Nat.log 2 (T + 2) := by
          have := hhash_each 0 A_sp hAlen
          have := hhash_each 1 A_sp hAlen
          have := hhash_each 2 A_sp hAlen
          have := hhash_each 0 B_sp hBlen
          have := hhash_each 1 B_sp hBlen
          have := hhash_each 2 B_sp hBlen
          nlinarith
        -- Pairs time bound
        have hpairs_len : ∀ pq ∈ [( (hashSparseM (2 * n) m s 0 A_sp).ret,
            (hashSparseM (2 * n) m s 0 B_sp).ret ),
            ( (hashSparseM (2 * n) m s 1 A_sp).ret,
              (hashSparseM (2 * n) m s 0 B_sp).ret ),
            ( (hashSparseM (2 * n) m s 0 A_sp).ret,
              (hashSparseM (2 * n) m s 1 B_sp).ret ),
            ( (hashSparseM (2 * n) m s 2 A_sp).ret,
              (hashSparseM (2 * n) m s 0 B_sp).ret ),
            ( (hashSparseM (2 * n) m s 1 A_sp).ret,
              (hashSparseM (2 * n) m s 1 B_sp).ret ),
            ( (hashSparseM (2 * n) m s 0 A_sp).ret,
              (hashSparseM (2 * n) m s 2 B_sp).ret )],
            pq.1.length ≤ 4 * T ∧ pq.2.length ≤ 4 * T := by
          intro pq hpq
          have ha0 := (hashSparseM_length_le (2 * n) m s 0 A_sp).trans hAlen
          have ha1 := (hashSparseM_length_le (2 * n) m s 1 A_sp).trans hAlen
          have ha2 := (hashSparseM_length_le (2 * n) m s 2 A_sp).trans hAlen
          have hb0 := (hashSparseM_length_le (2 * n) m s 0 B_sp).trans hBlen
          have hb1 := (hashSparseM_length_le (2 * n) m s 1 B_sp).trans hBlen
          have hb2 := (hashSparseM_length_le (2 * n) m s 2 B_sp).trans hBlen
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
          rcases hpq with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨by dsimp only; omega, by dsimp only; omega⟩
        have hpairs_t := runPairsTwicePMF_time_le (m := m) (T' := 4 * T) (by omega) hm_pow5
          _ hpairs_len pairsRes hpairs_supp
        simp only [List.length_cons, List.length_nil] at hpairs_t
        have hpairs_t' : pairsRes.time ≤
            72 * (30000000 * 40 ^ 3 * 2 ^ 40) * T * Nat.log 2 (T + 2) := by
          calc pairsRes.time
              ≤ 6 * (30000000 * 40 ^ 3 * 2 ^ 40 * (4 * T) * Nat.log 2 (4 * T + 2)) := hpairs_t
            _ ≤ 6 * (30000000 * 40 ^ 3 * 2 ^ 40 * (4 * T) * (3 * Nat.log 2 (T + 2))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlog4T)
            _ = 72 * (30000000 * 40 ^ 3 * 2 ^ 40) * T * Nat.log 2 (T + 2) := by ring
        -- Compare 2^40 vs 2^112
        have h40_112 : 100 * (30000000 * 40 ^ 3 * 2 ^ 40) ≤ 10000000 * 112 ^ 3 * 2 ^ 112 := by
          norm_num
        -- Helper to bound lengths of any returned F_i from runPairsTwicePMF
        have hd_le40 : liftDim m (4 * T) ≤ 40 := by
          simpa using liftDim_le_of_le_pow (c := 5) hm_pow5
        have hFlen_all : ∀ Fs, pairsRes.ret = some Fs → ∀ F ∈ Fs,
            F.length ≤ 2 ^ 40 * (4 * T) ∧ (F.map Prod.fst).Pairwise (· < ·) := by
          intro Fs hFs
          have hpair_prop : ∀ (L : List (SparseVec × SparseVec))
              (r : TimeM ℕ (Option (List SparseVec))),
              r ∈ (runPairsTwicePMF m (4 * T) L).support →
              ∀ Gs, r.ret = some Gs →
              ∀ G ∈ Gs, G.length ≤ 2 ^ liftDim m (4 * T) * (4 * T) ∧
                (G.map Prod.fst).Pairwise (· < ·) := by
            intro L
            induction L with
            | nil =>
              intro r hr Gs hGs
              unfold runPairsTwicePMF at hr
              simp only [PMF.support_pure, Set.mem_singleton_iff] at hr
              subst hr; simp only [Option.some.injEq] at hGs; subst hGs; simp
            | cons pq rest ih =>
              rcases pq with ⟨P_sp, Q_sp⟩
              intro r hr Gs hGs
              unfold runPairsTwicePMF at hr
              rw [PMF.mem_support_bind_iff] at hr
              obtain ⟨r1, hr1, hc⟩ := hr
              cases h1 : r1.ret with
              | none =>
                rw [h1] at hc; simp only [PMF.support_pure, Set.mem_singleton_iff] at hc
                subst hc; simp at hGs
              | some F1 =>
                rw [h1] at hc; simp only [PMF.mem_support_map_iff] at hc
                obtain ⟨r2, hr2, rfl⟩ := hc
                cases h2 : r2.ret with
                | none => rw [h2] at hGs; simp at hGs
                | some Gs2 =>
                  rw [h2] at hGs; simp only [Option.some.injEq] at hGs; subst hGs
                  have hF1 : F1.length ≤ 2 ^ liftDim m (4 * T) * (4 * T) ∧
                      (F1.map Prod.fst).Pairwise (· < ·) := by
                    unfold runPairTwicePMF at hr1
                    rw [PMF.mem_support_bind_iff] at hr1
                    obtain ⟨u1, hu1, hc1⟩ := hr1
                    cases hu1r : u1.ret with
                    | some raw1 =>
                      rw [hu1r] at hc1; simp only [PMF.support_pure, Set.mem_singleton_iff] at hc1
                      subst hc1; simp only [Option.some.injEq] at h1; subst h1
                      exact ⟨(foldModM_length_le m raw1).trans
                        (liftedTrialPMF_ret_length_le u1 hu1 raw1 hu1r),
                          foldModM_pairwise_lt m raw1⟩
                    | none =>
                      rw [hu1r] at hc1; simp only [PMF.mem_support_map_iff] at hc1
                      obtain ⟨u2, hu2, rfl⟩ := hc1
                      cases hu2r : u2.ret with
                      | none => rw [hu2r] at h1; simp at h1
                      | some raw2 =>
                        rw [hu2r] at h1; simp only [Option.some.injEq] at h1; subst h1
                        exact ⟨(foldModM_length_le m raw2).trans
                          (liftedTrialPMF_ret_length_le u2 hu2 raw2 hu2r),
                          foldModM_pairwise_lt m raw2⟩
                  intro G hG
                  rcases List.mem_cons.mp hG with rfl | hG2
                  · exact hF1
                  · exact ih r2 hr2 Gs2 h2 G hG2
          intro F hF
          have h := hpair_prop _ pairsRes hpairs_supp Fs hFs F hF
          exact ⟨h.1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hd_le40)),
            h.2⟩
        -- Finish by casing on pairsRes.ret
        have hfin : 100 * (30000000 * 40 ^ 3 * 2 ^ 40) * T * Nat.log 2 (T + 2) ≤
            10000000 * 112 ^ 3 * 2 ^ 112 * T * Nat.log 2 (T + 2) :=
          Nat.mul_le_mul_right (Nat.log 2 (T + 2)) (Nat.mul_le_mul_right T h40_112)
        have hhash_tot' :
            1 + (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 0 A_sp).time +
              (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 1 A_sp).time +
              (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 2 A_sp).time +
              (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 0 B_sp).time +
              (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 1 B_sp).time +
              (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 2 B_sp).time ≤
            67 * T * Nat.log 2 (T + 2) := hhash_tot
        have hbase_le :
            1 + (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 0 A_sp).time +
              (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 1 A_sp).time +
              (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 2 A_sp).time +
              (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 0 B_sp).time +
              (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 1 B_sp).time +
              (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 2 B_sp).time +
              pairsRes.time ≤
            10000000 * 112 ^ 3 * 2 ^ 112 * T * Nat.log 2 (T + 2) := by
          have h67 : 67 ≤ 28 * (30000000 * 40 ^ 3 * 2 ^ 40) := by norm_num
          have h67_le : 67 * T * Nat.log 2 (T + 2) ≤
              28 * (30000000 * 40 ^ 3 * 2 ^ 40) * T * Nat.log 2 (T + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h67)
          have hsum_le :
              28 * (30000000 * 40 ^ 3 * 2 ^ 40) * T * Nat.log 2 (T + 2) +
              72 * (30000000 * 40 ^ 3 * 2 ^ 40) * T * Nat.log 2 (T + 2) =
              100 * (30000000 * 40 ^ 3 * 2 ^ 40) * T * Nat.log 2 (T + 2) := by ring
          exact ((Nat.add_le_add hhash_tot' hpairs_t').trans
            (Nat.add_le_add_right h67_le _)).trans (hsum_le ▸ hfin)
        cases hpr : pairsRes.ret with
        | none =>
          dsimp only
          exact hbase_le
        | some Fs =>
          rcases Fs with _ | ⟨F00, _ | ⟨F10, _ | ⟨F01, _ | ⟨F20, _ | ⟨F11, _ | ⟨F02, _ | _⟩⟩⟩⟩⟩⟩
          · dsimp only; exact hbase_le
          · dsimp only; exact hbase_le
          · dsimp only; exact hbase_le
          · dsimp only; exact hbase_le
          · dsimp only; exact hbase_le
          · dsimp only; exact hbase_le
          · -- The actual 6-element case
            have ⟨h00L, h00pw⟩ := hFlen_all _ hpr F00 (by simp)
            have ⟨h10L, _⟩ := hFlen_all _ hpr F10 (by simp)
            have ⟨h01L, _⟩ := hFlen_all _ hpr F01 (by simp)
            have ⟨h20L, _⟩ := hFlen_all _ hpr F20 (by simp)
            have ⟨h11L, _⟩ := hFlen_all _ hpr F11 (by simp)
            have ⟨h02L, _⟩ := hFlen_all _ hpr F02 (by simp)
            set B := 2 ^ 40 * (4 * T)
            have hclog_3B : ∀ k, k ≤ 3 * B → Nat.clog 2 k ≤ 46 * Nat.log 2 (T + 2) := by
              intro k hk
              apply Nat.clog_le_of_le_pow
              have hTlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (T + 2)
              have hexp : 44 + (Nat.log 2 (T + 2) + 1) ≤ 46 * Nat.log 2 (T + 2) := by omega
              calc k ≤ 3 * (2 ^ 40 * (4 * T)) := hk
                _ ≤ 2 ^ 44 * (T + 2) := by
                    have h12 : 12 * 2 ^ 40 ≤ 2 ^ 44 := by norm_num
                    calc 3 * (2 ^ 40 * (4 * T)) = (12 * 2 ^ 40) * T := by ring
                      _ ≤ 2 ^ 44 * (T + 2) := Nat.mul_le_mul h12 (by omega)
                _ ≤ 2 ^ 44 * 2 ^ (Nat.log 2 (T + 2) + 1) :=
                    Nat.mul_le_mul_left _ (le_of_lt hTlt)
                _ = 2 ^ (44 + (Nat.log 2 (T + 2) + 1)) := (pow_add 2 _ _).symm
                _ ≤ 2 ^ (46 * Nat.log 2 (T + 2)) := Nat.pow_le_pow_right (by norm_num) hexp
            have hY_len : (combine2M F10 F01).ret.length ≤ 2 * B :=
              (combine2M_length_le F10 F01).trans (by omega)
            have hY_pw : ((combine2M F10 F01).ret.map Prod.fst).Pairwise (· < ·) :=
              combine2M_pairwise_lt F10 F01
            have hZ_len : (combine3M F20 F11 F02).ret.length ≤ 3 * B :=
              (combine3M_length_le F20 F11 F02).trans (by omega)
            have hZ_pw : ((combine3M F20 F11 F02).ret.map Prod.fst).Pairwise (· < ·) :=
              combine3M_pairwise_lt F20 F11 F02
            have hB_pos : 1 ≤ B := by
              have h0 : 0 < B := by dsimp [B]; positivity
              omega
            have hB_le_Blog : B ≤ B * Nat.log 2 (T + 2) := Nat.le_mul_of_pos_right B hlog_pos
            have h1_le_Blog : 1 ≤ B * Nat.log 2 (T + 2) := hB_pos.trans hB_le_Blog
            have hY_time : (combine2M F10 F01).time ≤ 100 * (B * Nat.log 2 (T + 2)) := by
              have hc := combine2M_time_le F10 F01
              have hlen12 : F10.length + F01.length ≤ 2 * B := by omega
              have hcl := hclog_3B (F10.length + F01.length) (by omega)
              have hmul : (F10.length + F01.length) * Nat.clog 2 (F10.length + F01.length) ≤
                  92 * (B * Nat.log 2 (T + 2)) := by
                calc (F10.length + F01.length) * Nat.clog 2 (F10.length + F01.length)
                    ≤ (2 * B) * (46 * Nat.log 2 (T + 2)) := Nat.mul_le_mul hlen12 hcl
                  _ = 92 * (B * Nat.log 2 (T + 2)) := by ring
              omega
            have hZ_time : (combine3M F20 F11 F02).time ≤ 150 * (B * Nat.log 2 (T + 2)) := by
              have hc := combine3M_time_le F20 F11 F02
              have hlen123 : F20.length + F11.length + F02.length ≤ 3 * B := by omega
              have hcl := hclog_3B _ hlen123
              have hmul : (F20.length + F11.length + F02.length) *
                  Nat.clog 2 (F20.length + F11.length + F02.length) ≤
                  138 * (B * Nat.log 2 (T + 2)) := by
                calc (F20.length + F11.length + F02.length) *
                      Nat.clog 2 (F20.length + F11.length + F02.length)
                    ≤ (3 * B) * (46 * Nat.log 2 (T + 2)) := Nat.mul_le_mul hlen123 hcl
                  _ = 138 * (B * Nat.log 2 (T + 2)) := by ring
              omega
            have hC_time : (varianceScanM n F00 (combine2M F10 F01).ret
                (combine3M F20 F11 F02).ret).time ≤ 60 * (B * Nat.log 2 (T + 2)) := by
              have hv := varianceScanM_time_le n F00 (combine2M F10 F01).ret
                (combine3M F20 F11 F02).ret h00pw hY_pw hZ_pw
              have hcl := hclog_3B F00.length (by omega)
              have hmul : F00.length * Nat.clog 2 F00.length ≤ 46 * (B * Nat.log 2 (T + 2)) := by
                calc F00.length * Nat.clog 2 F00.length
                    ≤ B * (46 * Nat.log 2 (T + 2)) := Nat.mul_le_mul h00L hcl
                  _ = 46 * (B * Nat.log 2 (T + 2)) := by ring
              omega
            have hC_len : (varianceScanM n F00 (combine2M F10 F01).ret
                (combine3M F20 F11 F02).ret).ret.length ≤ B :=
              (varianceScanM_length_le n F00 _ _ h00pw hY_pw hZ_pw).trans h00L
            have hrest_bound :
                67 * T * Nat.log 2 (T + 2) +
                (100 * (B * Nat.log 2 (T + 2)) + 150 * (B * Nat.log 2 (T + 2)) +
                  60 * (B * Nat.log 2 (T + 2))) +
                (A_sp.length + B_sp.length + B + 2) ≤
                28 * (30000000 * 40 ^ 3 * 2 ^ 40) * T * Nat.log 2 (T + 2) := by
              have hAB : A_sp.length + B_sp.length + 2 ≤ 3 * (T * Nat.log 2 (T + 2)) := by
                have hT_le : T ≤ T * Nat.log 2 (T + 2) := Nat.le_mul_of_pos_right T hlog_pos
                omega
              have hB_eq : B * Nat.log 2 (T + 2) = (4 * 2 ^ 40) * (T * Nat.log 2 (T + 2)) := by
                dsimp [B]; ring
              have hcoeff : 67 + 311 * (4 * 2 ^ 40) + 3 ≤ 28 * (30000000 * 40 ^ 3 * 2 ^ 40) := by
                norm_num
              have h1 : 67 * T * Nat.log 2 (T + 2) +
                  (100 * (B * Nat.log 2 (T + 2)) + 150 * (B * Nat.log 2 (T + 2)) +
                    60 * (B * Nat.log 2 (T + 2))) +
                  (A_sp.length + B_sp.length + B + 2) ≤
                  (67 + 311 * (4 * 2 ^ 40) + 3) * (T * Nat.log 2 (T + 2)) := by
                have h67_eq : 67 * T * Nat.log 2 (T + 2) = 67 * (T * Nat.log 2 (T + 2)) := by ring
                have hring : (67 + 311 * (4 * 2 ^ 40) + 3) * (T * Nat.log 2 (T + 2)) =
                    67 * (T * Nat.log 2 (T + 2)) + 311 * ((4 * 2 ^ 40) * (T * Nat.log 2 (T + 2))) +
                    3 * (T * Nat.log 2 (T + 2)) := by ring
                omega
              calc _ ≤ (67 + 311 * (4 * 2 ^ 40) + 3) * (T * Nat.log 2 (T + 2)) := h1
                _ ≤ (28 * (30000000 * 40 ^ 3 * 2 ^ 40)) * (T * Nat.log 2 (T + 2)) :=
                    Nat.mul_le_mul_right _ hcoeff
                _ = 28 * (30000000 * 40 ^ 3 * 2 ^ 40) * T * Nat.log 2 (T + 2) := by ring
            have htot_6 :
                1 + (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 0 A_sp).time +
                  (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 1 A_sp).time +
                  (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 2 A_sp).time +
                  (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 0 B_sp).time +
                  (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 1 B_sp).time +
                  (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 2 B_sp).time +
                  pairsRes.time + (combine2M F10 F01).time + (combine3M F20 F11 F02).time +
                  (varianceScanM n F00 (combine2M F10 F01).ret (combine3M F20 F11 F02).ret).time +
                  (A_sp.length + B_sp.length +
                    (varianceScanM n F00 (combine2M F10 F01).ret
                      (combine3M F20 F11 F02).ret).ret.length + 2) ≤
                10000000 * 112 ^ 3 * 2 ^ 112 * T * Nat.log 2 (T + 2) := by
              have hsum_eq :
                  28 * (30000000 * 40 ^ 3 * 2 ^ 40) * T * Nat.log 2 (T + 2) +
                  72 * (30000000 * 40 ^ 3 * 2 ^ 40) * T * Nat.log 2 (T + 2) =
                  100 * (30000000 * 40 ^ 3 * 2 ^ 40) * T * Nat.log 2 (T + 2) := by ring
              have hstep1 :
                  1 + (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 0 A_sp).time +
                    (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 1 A_sp).time +
                    (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 2 A_sp).time +
                    (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 0 B_sp).time +
                    (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 1 B_sp).time +
                    (hashSparseM (2 * n) (1600 * (A_sp.length * B_sp.length) ^ 2) s 2 B_sp).time +
                    pairsRes.time + (combine2M F10 F01).time + (combine3M F20 F11 F02).time +
                    (varianceScanM n F00 (combine2M F10 F01).ret (combine3M F20 F11 F02).ret).time +
                    (A_sp.length + B_sp.length +
                      (varianceScanM n F00 (combine2M F10 F01).ret
                        (combine3M F20 F11 F02).ret).ret.length + 2) ≤
                  (67 * T * Nat.log 2 (T + 2) +
                    (100 * (B * Nat.log 2 (T + 2)) + 150 * (B * Nat.log 2 (T + 2)) +
                      60 * (B * Nat.log 2 (T + 2))) +
                    (A_sp.length + B_sp.length + B + 2)) +
                  72 * (30000000 * 40 ^ 3 * 2 ^ 40) * T * Nat.log 2 (T + 2) := by
                omega
              exact hstep1.trans ((Nat.add_le_add_right hrest_bound _).trans (hsum_eq ▸ hfin))
            dsimp only
            split_ifs <;> exact htot_6
          · dsimp only; exact hbase_le

/-- Success probability of `convolutionTrialPMF` is strictly greater than `9 / 10` whenever
`T ≥ t` and `max a (max b 2) ≤ T` (`main.tex:810-836`). -/
theorem convolutionTrialPMF_success_prob_gt {n T : ℕ} {A_sp B_sp : SparseVec} {A B : Fin n → ℕ}
    (hA : Represents A_sp A) (hB : Represents B_sp B)
    (hTmax : max (supp A).card (max (supp B).card 2) ≤ T)
    (hTt : (supp (conv A B)).card ≤ T) :
    (9 : ℝ≥0∞) / 10 <
      (convolutionTrialPMF n T A_sp B_sp).toOuterMeasure {res | res.ret.isSome} := by
  have hT2 : 2 ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hTmax)
  unfold convolutionTrialPMF
  by_cases hzero : A_sp.isEmpty || B_sp.isEmpty
  · simp only [hzero, ↓reduceIte, PMF.toOuterMeasure_pure_apply,
      Set.mem_ofPred_eq, Option.isSome_some]
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
    have hnotT2 : ¬ T < 2 := by omega
    simp only [hnotT2, ↓reduceIte]
    have hAne : A ≠ 0 := fun h0 ↦ by
      have : A_sp.isEmpty = true := hA.isEmpty_iff.mpr h0
      simp [this] at hzero
    have hBne : B ≠ 0 := fun h0 ↦ by
      have : B_sp.isEmpty = true := hB.isEmpty_iff.mpr h0
      simp [this] at hzero
    set m := 1600 * (A_sp.length * B_sp.length) ^ 2
    by_cases h2nm : 2 * n ≤ 1600 * (A_sp.length * B_sp.length) ^ 2
    · simp only [h2nm, ↓reduceIte]
      exact liftedTrialPMF_success_prob_gt hT2 hA hB hTt
    · simp only [h2nm, ↓reduceIte]
      have hm_eq : m = 1600 * ((supp A).card * (supp B).card) ^ 2 := by
        dsimp [m]; rw [hA.length_eq_card_supp, hB.length_eq_card_supp]
      have hm_ne0 : 1600 * (A_sp.length * B_sp.length) ^ 2 ≠ 0 := by
        change m ≠ 0
        rw [hm_eq]
        have ha : 0 < (supp A).card := Finset.Nonempty.card_pos (supp_nonempty_iff.mpr hAne)
        have hb : 0 < (supp B).card := Finset.Nonempty.card_pos (supp_nonempty_iff.mpr hBne)
        positivity
      simp only [hm_ne0, ↓reduceDIte]
      have : NeZero m := ⟨hm_ne0⟩
      set μ := Cslib.Probability.PMF.uniformOfFintype (Fin (bfnMod (2 * n) m))
      -- Bound failure probability ≤ 1/100 + 6/100 = 7/100 < 1/10
      have hbad_hash : μ.toOuterMeasure
          {s | ¬ IsGoodBfnHash A B (bfnHash (2 * n) m s) (bfnPhi m)} ≤ (1 : ℝ≥0∞) / 100 :=
        bfnHash_bad_prob_le hAne hBne hm_eq
      let stepS (s : Fin (bfnMod (2 * n) m)) : PMF (TimeM ℕ (Option SparseVec)) :=
        let hA_m := hashSparseM (2 * n) m s 0 A_sp
        let hdA_m := hashSparseM (2 * n) m s 1 A_sp
        let hd2A_m := hashSparseM (2 * n) m s 2 A_sp
        let hB_m := hashSparseM (2 * n) m s 0 B_sp
        let hdB_m := hashSparseM (2 * n) m s 1 B_sp
        let hd2B_m := hashSparseM (2 * n) m s 2 B_sp
        let hashTime := 1 + hA_m.time + hdA_m.time + hd2A_m.time +
          hB_m.time + hdB_m.time + hd2B_m.time
        let pairs : List (SparseVec × SparseVec) :=
          [(hA_m.ret, hB_m.ret), (hdA_m.ret, hB_m.ret), (hA_m.ret, hdB_m.ret),
           (hd2A_m.ret, hB_m.ret), (hdA_m.ret, hdB_m.ret), (hA_m.ret, hd2B_m.ret)]
        (runPairsTwicePMF m (4 * T) pairs).map fun pairsRes ↦
          match pairsRes.ret with
          | some [F00, F10, F01, F20, F11, F02] =>
            let Y_m := combine2M F10 F01
            let Z_m := combine3M F20 F11 F02
            let C_m := varianceScanM n F00 Y_m.ret Z_m.ret
            let massC := (C_m.ret.map Prod.snd).sum
            let massA := (A_sp.map Prod.snd).sum
            let massB := (B_sp.map Prod.snd).sum
            let certTime := A_sp.length + B_sp.length + C_m.ret.length + 2
            let totTime := hashTime + pairsRes.time + Y_m.time + Z_m.time + C_m.time + certTime
            if massC = massA * massB then (⟨some C_m.ret, totTime⟩ : TimeM ℕ (Option SparseVec))
            else ⟨none, totTime⟩
          | _ => ⟨none, hashTime + pairsRes.time⟩
      have hfail_bind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_le
        μ
        stepS
        {s | IsGoodBfnHash A B (bfnHash (2 * n) m s) (bfnPhi m)}
        {res | res.ret.isNone}
        ((6 : ℝ≥0∞) / 100)
        (fun s _ hgood ↦ by
          set h := bfnHash (2 * n) m s
          have hA0 : Represents (hashSparseM (2 * n) m s 0 A_sp).ret (hashVec h A) := by
            have hfun : (fun x : Fin n ↦ x.val ^ 0 * A x) = A := by funext x; simp
            rw [← hfun]
            exact hashSparseM_represents (N := 2 * n) (m := m) (s := s) (pow := 0) hA
          have hA1 : Represents (hashSparseM (2 * n) m s 1 A_sp).ret
              (hashVec h (derivVec A)) := by
            have hfun : (fun x : Fin n ↦ x.val ^ 1 * A x) = derivVec A := by
              funext x; rw [derivVec_apply, pow_one]
            rw [← hfun]
            exact hashSparseM_represents (N := 2 * n) (m := m) (s := s) (pow := 1) hA
          have hA2 : Represents (hashSparseM (2 * n) m s 2 A_sp).ret
              (hashVec h (deriv2Vec A)) := by
            have hfun : (fun x : Fin n ↦ x.val ^ 2 * A x) = deriv2Vec A := by
              funext x; rw [deriv2Vec_apply]
            rw [← hfun]
            exact hashSparseM_represents (N := 2 * n) (m := m) (s := s) (pow := 2) hA
          have hB0 : Represents (hashSparseM (2 * n) m s 0 B_sp).ret (hashVec h B) := by
            have hfun : (fun y : Fin n ↦ y.val ^ 0 * B y) = B := by funext y; simp
            rw [← hfun]
            exact hashSparseM_represents (N := 2 * n) (m := m) (s := s) (pow := 0) hB
          have hB1 : Represents (hashSparseM (2 * n) m s 1 B_sp).ret
              (hashVec h (derivVec B)) := by
            have hfun : (fun y : Fin n ↦ y.val ^ 1 * B y) = derivVec B := by
              funext y; rw [derivVec_apply, pow_one]
            rw [← hfun]
            exact hashSparseM_represents (N := 2 * n) (m := m) (s := s) (pow := 1) hB
          have hB2 : Represents (hashSparseM (2 * n) m s 2 B_sp).ret
              (hashVec h (deriv2Vec B)) := by
            have hfun : (fun y : Fin n ↦ y.val ^ 2 * B y) = deriv2Vec B := by
              funext y; rw [deriv2Vec_apply]
            rw [← hfun]
            exact hashSparseM_represents (N := 2 * n) (m := m) (s := s) (pow := 2) hB
          set sparsePairs : List (SparseVec × SparseVec) :=
            [((hashSparseM (2 * n) m s 0 A_sp).ret, (hashSparseM (2 * n) m s 0 B_sp).ret),
             ((hashSparseM (2 * n) m s 1 A_sp).ret, (hashSparseM (2 * n) m s 0 B_sp).ret),
             ((hashSparseM (2 * n) m s 0 A_sp).ret, (hashSparseM (2 * n) m s 1 B_sp).ret),
             ((hashSparseM (2 * n) m s 2 A_sp).ret, (hashSparseM (2 * n) m s 0 B_sp).ret),
             ((hashSparseM (2 * n) m s 1 A_sp).ret, (hashSparseM (2 * n) m s 1 B_sp).ret),
             ((hashSparseM (2 * n) m s 0 A_sp).ret, (hashSparseM (2 * n) m s 2 B_sp).ret)]
          set densePairs : List ((Fin m → ℕ) × (Fin m → ℕ)) :=
            [(hashVec h A, hashVec h B), (hashVec h (derivVec A), hashVec h B),
             (hashVec h A, hashVec h (derivVec B)), (hashVec h (deriv2Vec A), hashVec h B),
             (hashVec h (derivVec A), hashVec h (derivVec B)),
             (hashVec h A, hashVec h (deriv2Vec B))]
          have hspec : PairSpec sparsePairs densePairs :=
            List.Forall₂.cons ⟨hA0, hB0⟩ <| List.Forall₂.cons ⟨hA1, hB0⟩ <|
            List.Forall₂.cons ⟨hA0, hB1⟩ <| List.Forall₂.cons ⟨hA2, hB0⟩ <|
            List.Forall₂.cons ⟨hA1, hB1⟩ <| List.Forall₂.cons ⟨hA0, hB2⟩ List.Forall₂.nil
          have hadd : ∀ x y : ℕ, x < n → y < n →
              ∃ φ ∈ bfnPhi m, h x + h y = h (x + y) + φ :=
            fun x y _ _ ↦ bfnHash_almost_additive (2 * n) m s x y
          have hΦ_le : (bfnPhi m).card ≤ 2 := card_bfnPhi_le m
          have hcard : ∀ dp ∈ densePairs, (supp (conv dp.1 dp.2)).card ≤ 4 * T := by
            intro dp hdp
            have hbound_one : ∀ P Q : Fin n → ℕ,
                (P = A ∨ P = derivVec A ∨ P = deriv2Vec A) →
                (Q = B ∨ Q = derivVec B ∨ Q = deriv2Vec B) →
                (supp (conv (hashVec h P) (hashVec h Q))).card ≤ 4 * T := by
              intro P Q hP hQ
              have hred := (reduced_sparsity hadd hP hQ).2
              calc (supp (conv (hashVec h P) (hashVec h Q))).card
                  ≤ 2 * (bfnPhi m).card * (supp (conv A B)).card := hred
                _ ≤ 2 * 2 * T := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hΦ_le) hTt
                _ = 4 * T := by ring
            simp only [densePairs, List.mem_cons, List.not_mem_nil, or_false] at hdp
            rcases hdp with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hbound_one A B (Or.inl rfl) (Or.inl rfl)
            · exact hbound_one (derivVec A) B (Or.inr (Or.inl rfl)) (Or.inl rfl)
            · exact hbound_one A (derivVec B) (Or.inl rfl) (Or.inr (Or.inl rfl))
            · exact hbound_one (deriv2Vec A) B (Or.inr (Or.inr rfl)) (Or.inl rfl)
            · exact hbound_one (derivVec A) (derivVec B)
                (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
            · exact hbound_one A (deriv2Vec B) (Or.inl rfl) (Or.inr (Or.inr rfl))
          have hmap_le :
              (stepS s).toOuterMeasure {res | res.ret.isNone} ≤
                (runPairsTwicePMF m (4 * T) sparsePairs).toOuterMeasure {res | res.ret.isNone} := by
            dsimp only [stepS]
            rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
              Cslib.Probability.PMF.tsum_map_mul,
              Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
            refine tsum_le_tsum fun pairsRes ↦ ?_
            by_cases hsupp : pairsRes ∈ (runPairsTwicePMF m (4 * T) sparsePairs).support
            · cases hpr : pairsRes.ret with
              | none => simp [hpr, sparsePairs]
              | some Fs =>
                have hFs := runPairsTwicePMF_sound sparsePairs densePairs hspec pairsRes hsupp
                  Fs hpr
                dsimp only [densePairs] at hFs
                obtain ⟨F00, F10, F01, F20, F11, F02, rfl, h00, h10, h01, h20, h11, h02⟩ :=
                  forall₂_six hFs
                have hX_rep : Represents F00 (hashX h A B) := by
                  have heq : cyclicConvNat (hashVec h A) (hashVec h B) = hashX h A B :=
                    funext fun r ↦ (hashX_apply h A B r).symm
                  exact heq ▸ h00.1
                have ⟨hY_rep0, hY_pw⟩ := combine2M_spec h10.1 h01.1
                have hY_rep : Represents (combine2M F10 F01).ret (hashY h A B) := by
                  have heq : (fun r ↦ cyclicConvNat (hashVec h (derivVec A)) (hashVec h B) r +
                      cyclicConvNat (hashVec h A) (hashVec h (derivVec B)) r) = hashY h A B :=
                    funext fun r ↦ (hashY_apply h A B r).symm
                  exact heq ▸ hY_rep0
                have ⟨hZ_rep0, hZ_pw⟩ := combine3M_spec h20.1 h11.1 h02.1
                have hZ_rep : Represents (combine3M F20 F11 F02).ret (hashZ h A B) := by
                  have heq : (fun r ↦ cyclicConvNat (hashVec h (deriv2Vec A)) (hashVec h B) r +
                      2 * cyclicConvNat (hashVec h (derivVec A)) (hashVec h (derivVec B)) r +
                      cyclicConvNat (hashVec h A) (hashVec h (deriv2Vec B)) r) = hashZ h A B :=
                    funext fun r ↦ (hashZ_apply h A B r).symm
                  exact heq ▸ hZ_rep0
                have hC_rep := varianceScanM_represents_of_good hadd hgood hX_rep hY_rep hZ_rep
                  h00.2.1 hY_pw hZ_pw
                have hmass :
                    ((varianceScanM n F00 (combine2M F10 F01).ret
                      (combine3M F20 F11 F02).ret).ret.map Prod.snd).sum =
                      (A_sp.map Prod.snd).sum * (B_sp.map Prod.snd).sum := by
                  rw [hC_rep.sum_snd_eq_l1Norm, hA.sum_snd_eq_l1Norm, hB.sum_snd_eq_l1Norm,
                    l1Norm_conv]
                simp [hpr, hmass]
            · rw [PMF.mem_support_iff, not_not] at hsupp
              simp [hsupp, sparsePairs]
          have hp6 := runPairsTwicePMF_fail_prob_le (by omega) sparsePairs densePairs hspec hcard
          simp only [sparsePairs, List.length_cons, List.length_nil] at hp6
          exact hmap_le.trans (by simpa using hp6))
      have hfail_tot : (μ.bind stepS).toOuterMeasure {res | res.ret.isNone} ≤
          (7 : ℝ≥0∞) / 100 := by
        calc _ ≤ μ.toOuterMeasure
                {s | IsGoodBfnHash A B (bfnHash (2 * n) m s) (bfnPhi m)}ᶜ + (6 : ℝ≥0∞) / 100 :=
              hfail_bind
          _ ≤ (1 : ℝ≥0∞) / 100 + (6 : ℝ≥0∞) / 100 := by gcongr; exact hbad_hash
          _ = (7 : ℝ≥0∞) / 100 := by rw [← ENNReal.add_div]; norm_num
      have h7_lt : (7 : ℝ≥0∞) / 100 < (1 : ℝ≥0∞) / 10 := by
        have h1 : (7 : ℝ) / 100 < 1 / 10 := by norm_num
        have hl : (7 : ℝ≥0∞) / 100 = ENNReal.ofReal ((7 : ℝ) / 100) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        have hr : (1 : ℝ≥0∞) / 10 = ENNReal.ofReal ((1 : ℝ) / 10) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        rw [hl, hr]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr h1
      have hcompl : {res : TimeM ℕ (Option SparseVec) | res.ret.isSome}ᶜ =
          {res | res.ret.isNone} := by
        ext r; simp [Option.isSome_iff_ne_none, Option.isNone_iff_eq_none]
      have hsum1 := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal (μ.bind stepS)
        {res | res.ret.isSome}
      rw [hcompl] at hsum1
      have h910 : (9 : ℝ≥0∞) / 10 + (1 : ℝ≥0∞) / 10 = 1 := by
        rw [← ENNReal.add_div, show (9 : ℝ≥0∞) + 1 = 10 by norm_num,
          ENNReal.div_self (by norm_num) (by norm_num)]
      change (9 : ℝ≥0∞) / 10 < (μ.bind stepS).toOuterMeasure {res | res.ret.isSome}
      by_contra hle
      push Not at hle
      have hlt1 : (μ.bind stepS).toOuterMeasure {res | res.ret.isSome} +
          (μ.bind stepS).toOuterMeasure {res | res.ret.isNone} < 1 := by
        have hne_top : (μ.bind stepS).toOuterMeasure {res | res.ret.isSome} ≠ ⊤ :=
          ne_top_of_le_ne_top (by finiteness) hle
        calc _ < (9 : ℝ≥0∞) / 10 + (1 : ℝ≥0∞) / 10 :=
              ENNReal.add_lt_add_of_le_of_lt hne_top hle (lt_of_le_of_lt hfail_tot h7_lt)
          _ = 1 := h910
      exact (ne_of_lt hlt1) hsum1

/-- **Lemma `lem:convolution_trial` (Convolution trial, Vaughn `main.tex:791-797`)**:
There is a universal constant `C > 0` such that `convolutionTrialPMF n T A_sp B_sp` takes at most
`C * T * Nat.log 2 (T + 2)` operations, never returns an incorrect answer, and whenever `T ≥ t`,
returns `A ⋆ B` with probability at least `9 / 10` (in fact strictly greater than `9 / 10`). -/
theorem convolutionTrial_spec :
    ∃ C : ℕ, 0 < C ∧
      ∀ {n T : ℕ} {A_sp B_sp : SparseVec} {A B : Fin n → ℕ},
        Represents A_sp A → Represents B_sp B →
        max (supp A).card (max (supp B).card 2) ≤ T →
        (∀ res ∈ (convolutionTrialPMF n T A_sp B_sp).support,
          res.time ≤ C * T * Nat.log 2 (T + 2) ∧
          ∀ C_sp, res.ret = some C_sp → Represents C_sp (conv A B)) ∧
        ((supp (conv A B)).card ≤ T →
          (9 : ℝ≥0∞) / 10 ≤
            (convolutionTrialPMF n T A_sp B_sp).toOuterMeasure {res | res.ret.isSome}) := by
  refine ⟨10000000 * 112 ^ 3 * 2 ^ 112, by positivity, ?_⟩
  intro n T A_sp B_sp A B hA hB hTmax
  have hTmax_len : max A_sp.length (max B_sp.length 2) ≤ T := by
    rw [hA.length_eq_card_supp, hB.length_eq_card_supp]; exact hTmax
  refine ⟨fun res hres ↦ ⟨convolutionTrialPMF_time_le hTmax_len res hres,
      convolutionTrialPMF_sound hA hB res hres⟩,
    fun hTt ↦ le_of_lt (convolutionTrialPMF_success_prob_gt hA hB hTmax hTt)⟩

/-! ### Word-RAM polynomial magnitude bounds (`main.tex:163-168`) -/

/-- **Word-RAM magnitude bounds (`main.tex:163-168`)**:
For any `n ≥ 1`, nonnegative `A, B : Fin n → ℕ` with `Δ = max ‖A‖_∞ ‖B‖_∞`, and `M = n * (Δ + 1)`:
every convolution entry, $\ell_1$-norm, length-reduction modulus `m`, BFN modulus `bfnMod (2n) m`,
hashed bucket moment `(X_r, Y_r, Z_r)`, and variance-test product `(Y_r^2, X_r Z_r)` is bounded by
an explicit universal constant times `M ^ 6`, so all intermediate values occupy $O(1)$ machine words
when $w = \Omega(\log(t+2) + \log(n(\Delta+1)))$. -/
theorem word_ram_magnitude_bounds {n : ℕ} (hn : 1 ≤ n) (A B : Fin n → ℕ) :
    let Δ := max (linfNorm A) (linfNorm B)
    let M := n * (Δ + 1)
    let m := 1600 * ((supp A).card * (supp B).card) ^ 2
    (∀ z : Fin (2 * n - 1), conv A B z ≤ M ^ 2) ∧
    (l1Norm A ≤ M ∧ l1Norm B ≤ M ∧ l1Norm (conv A B) ≤ M ^ 2) ∧
    (m ≤ 1600 * M ^ 4) ∧
    (bfnMod (2 * n) m ≤ 6400 * M ^ 5 + 1) ∧
    (∀ (m' : ℕ) [NeZero m'] (h : ℕ → ZMod m') (r : Fin m'),
      hashX h A B r ≤ M ^ 2 ∧
      hashY h A B r ≤ 2 * M ^ 3 ∧
      hashZ h A B r ≤ 4 * M ^ 4 ∧
      (hashY h A B r) ^ 2 ≤ 4 * M ^ 6 ∧
      hashX h A B r * hashZ h A B r ≤ 4 * M ^ 6) := by
  intro Δ M m
  have hM_ge_n : n ≤ M := Nat.le_mul_of_pos_right n (Nat.succ_pos Δ)
  have hM_pos : 1 ≤ M := hn.trans hM_ge_n
  have hA_le : ∀ x : Fin n, A x ≤ Δ := fun x ↦
    (le_linfNorm A x).trans (le_max_left _ _)
  have hB_le : ∀ y : Fin n, B y ≤ Δ := fun y ↦
    (le_linfNorm B y).trans (le_max_right _ _)
  have hl1A : l1Norm A ≤ M := by
    calc l1Norm A = ∑ x : Fin n, A x := l1Norm_eq_sum A
      _ ≤ ∑ _x : Fin n, (Δ + 1) := Finset.sum_le_sum fun x _ ↦ by linarith [hA_le x]
      _ = M := by simp [M]
  have hl1B : l1Norm B ≤ M := by
    calc l1Norm B = ∑ y : Fin n, B y := l1Norm_eq_sum B
      _ ≤ ∑ _y : Fin n, (Δ + 1) := Finset.sum_le_sum fun y _ ↦ by linarith [hB_le y]
      _ = M := by simp [M]
  have hl1C : l1Norm (conv A B) ≤ M ^ 2 := by
    rw [l1Norm_conv, sq]; exact Nat.mul_le_mul hl1A hl1B
  have hconv_le : ∀ z : Fin (2 * n - 1), conv A B z ≤ M ^ 2 := fun z ↦
    (Finset.single_le_sum (f := conv A B) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ z)).trans
      (by rw [← l1Norm_eq_sum]; exact hl1C)
  have ha_le : (supp A).card ≤ n := by
    calc (supp A).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hb_le : (supp B).card ≤ n := by
    calc (supp B).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hm_le : m ≤ 1600 * M ^ 4 := by
    have h1 : (supp A).card * (supp B).card ≤ M ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (ha_le.trans hM_ge_n) (hb_le.trans hM_ge_n)
    calc m = 1600 * ((supp A).card * (supp B).card) ^ 2 := rfl
      _ ≤ 1600 * (M ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
      _ = 1600 * M ^ 4 := by ring
  have hbfn_le : bfnMod (2 * n) m ≤ 6400 * M ^ 5 + 1 := by
    by_cases hm0 : m = 0
    · rw [hm0, bfnMod_zero_right]; omega
    · have hpos : 1 ≤ m * (2 * n) := Nat.mul_pos (Nat.pos_of_ne_zero hm0) (by omega)
      have h2 : bfnMod (2 * n) m ≤ 2 * (m * (2 * n)) := bfnMod_le_two_mul hpos
      have hring : 2 * (m * (2 * n)) = 4 * m * n := by ring
      calc bfnMod (2 * n) m ≤ 4 * m * n := by omega
        _ ≤ 4 * (1600 * M ^ 4) * M :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm_le) hM_ge_n
        _ ≤ 6400 * M ^ 5 + 1 := by ring_nf; omega
  refine ⟨hconv_le, ⟨hl1A, hl1B, hl1C⟩, hm_le, hbfn_le, fun m' _ h r ↦ ?_⟩
  have hW_le : ∀ z : Fin (2 * n - 1), hashBucketWeight h A B r z ≤ conv A B z := fun z ↦ by
    rw [← sum_hashBucketWeight_eq_conv h A B z]
    exact Finset.single_le_sum (f := fun r ↦ hashBucketWeight h A B r z)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
  have hX_le : hashX h A B r ≤ M ^ 2 := by
    rw [hashX_eq_sum_bucketWeight]
    exact (Finset.sum_le_sum fun z _ ↦ hW_le z).trans (by rw [← l1Norm_eq_sum]; exact hl1C)
  have hY_le : hashY h A B r ≤ 2 * M ^ 3 := by
    rw [hashY_eq_sum_bucketWeight]
    calc ∑ z : Fin (2 * n - 1), z.val * hashBucketWeight h A B r z
        ≤ ∑ z : Fin (2 * n - 1), (2 * M) * conv A B z := by
          refine Finset.sum_le_sum fun z _ ↦
            Nat.mul_le_mul (by have := z.isLt; omega) (hW_le z)
      _ = 2 * M * l1Norm (conv A B) := by rw [← Finset.mul_sum, l1Norm_eq_sum]
      _ ≤ 2 * M * M ^ 2 := Nat.mul_le_mul_left _ hl1C
      _ = 2 * M ^ 3 := by ring
  have hZ_le : hashZ h A B r ≤ 4 * M ^ 4 := by
    rw [hashZ_eq_sum_bucketWeight]
    calc ∑ z : Fin (2 * n - 1), z.val ^ 2 * hashBucketWeight h A B r z
        ≤ ∑ z : Fin (2 * n - 1), (2 * M) ^ 2 * conv A B z := by
          refine Finset.sum_le_sum fun z _ ↦
            Nat.mul_le_mul (Nat.pow_le_pow_left (by have := z.isLt; omega) 2) (hW_le z)
      _ = 4 * M ^ 2 * l1Norm (conv A B) := by rw [← Finset.mul_sum, l1Norm_eq_sum]; ring
      _ ≤ 4 * M ^ 2 * M ^ 2 := Nat.mul_le_mul_left _ hl1C
      _ = 4 * M ^ 4 := by ring
  have hY2_le : (hashY h A B r) ^ 2 ≤ 4 * M ^ 6 := by
    calc (hashY h A B r) ^ 2 ≤ (2 * M ^ 3) ^ 2 := Nat.pow_le_pow_left hY_le 2
      _ = 4 * M ^ 6 := by ring
  have hXZ_le : hashX h A B r * hashZ h A B r ≤ 4 * M ^ 6 := by
    calc hashX h A B r * hashZ h A B r ≤ M ^ 2 * (4 * M ^ 4) := Nat.mul_le_mul hX_le hZ_le
      _ = 4 * M ^ 6 := by ring
  exact ⟨hX_le, hY_le, hZ_le, hY2_le, hXZ_le⟩

end Papers.arxiv_2608_16123
