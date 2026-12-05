module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Yuling Li, Zhaojun Lan, Gennian Ge,
   "Bounds and Constructions of Codes for Ordered Composite DNA Sequences", arXiv:2602.16406
   (v1), https://arxiv.org/abs/2602.16406. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2602_16406.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Substitution Error-Ball Estimates, Hoeffding Bounds, and Sphere-Packing Bounds

Formalization of the first half of Section 4.1 of *Bounds and Constructions of Codes for Ordered
Composite DNA Sequences* (`arXiv:2602.16406v1`): substitution error-ball size estimates
(`Lemma 4.1`), Hoeffding's lower-tail inequality and discrete counting specialization (`Lemma 4.2`),
and the non-asymptotic and first asymptotic upper bounds on substitution-correcting codes
(`Theorem 4.1`).

## Main declarations

* `letterPredVal`, `letterSuccVal`, `singleCoordPerturbs`, `card_singleCoordPerturbs`:
  valid single-coordinate perturbations of an ordered composite letter $\sigma \in \Phi_{q,k}$.
* `card_totalSubBall_one_erase`, `card_subBall_allOnes_erase`, `card_totalSubBall_ge`,
  `card_subBall_ge_of_antitone`: exact and lower-bound ball-size formulas (Lemma 4.1).
* `hoeffding_sub_le`, `card_sum_lt_le_of_bounded`, `card_count_lt_le_hoeffding`: Hoeffding's
  inequality and its uniform discrete counting specialization (Lemma 4.2).
* `asymptotic_packing_of_tendsto`, `choose_ge_sub_pow_div_pow`, `tendsto_sqrt_mul_log_div`:
  shared asymptotic sphere-packing helpers.
* `maxSubCodeCard_le_spherePacking`, `maxTotalSubCodeCard_le_spherePacking`,
  `card_spreadLetters_eq`, `maxTotalSubCodeCard_asymptotic_le`: Theorem 4.1 bounds.

## Source correspondence

* `main.tex`, Section 4.1 (`\label{lem_subballsize}`,
  `\label{lem_hoeffding}`, `\label{thm_boundCECC1}`, lines 378–483).

## Formalization notes

None for lines 378–483.
-/

@[expose] public section

namespace Papers.arxiv_2602_16406

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Single-coordinate perturbations and error-ball sizes (Lemma 4.1) -/

section BallSizes

/-- Left neighbor bound `a_{i-1}` in `ℕ` for coordinate `i` of `σ` (with `a_{-1} = 0`). -/
def letterPredVal {q k : ℕ} (σ : OrderedLetter q k) (i : Fin k) : ℕ :=
  if h : i.val = 0 then 0 else (σ.vec ⟨i.val - 1, by omega⟩).val

theorem letterPredVal_def {q k : ℕ} (σ : OrderedLetter q k) (i : Fin k) :
    letterPredVal σ i = if h : i.val = 0 then 0 else (σ.vec ⟨i.val - 1, by omega⟩).val :=
  rfl

/-- Right neighbor bound `a_{i+1}` in `ℕ` for coordinate `i` of `σ` (with `a_k = q - 1`). -/
def letterSuccVal (q k : ℕ) (σ : OrderedLetter q k) (i : Fin k) : ℕ :=
  if h : i.val + 1 < k then (σ.vec ⟨i.val + 1, h⟩).val else q - 1

theorem letterSuccVal_def (q k : ℕ) (σ : OrderedLetter q k) (i : Fin k) :
    letterSuccVal q k σ i =
      if h : i.val + 1 < k then (σ.vec ⟨i.val + 1, h⟩).val else q - 1 :=
  rfl

theorem letterPredVal_le_val {q k : ℕ} (σ : OrderedLetter q k) (i : Fin k) :
    letterPredVal σ i ≤ (σ.vec i).val := by
  rw [letterPredVal_def]
  split_ifs with hi
  · exact Nat.zero_le _
  · exact σ.mono (Fin.le_def.mpr (by dsimp; omega))

theorem val_le_letterSuccVal {q k : ℕ} (σ : OrderedLetter q k) (i : Fin k) :
    (σ.vec i).val ≤ letterSuccVal q k σ i := by
  rw [letterSuccVal_def]
  split_ifs with hi
  · exact σ.mono (Fin.le_def.mpr (by dsimp; omega))
  · have hlt := (σ.vec i).isLt
    omega

theorem letterSuccVal_lt {q k : ℕ} (hq : 1 ≤ q) (σ : OrderedLetter q k) (i : Fin k) :
    letterSuccVal q k σ i < q := by
  rw [letterSuccVal_def]
  split_ifs with hi
  · exact (σ.vec ⟨i.val + 1, hi⟩).isLt
  · omega

/-- Valid letters `σ' ∈ Φ_{q,k}` obtained by changing coordinate `i` of `σ` to another value. -/
noncomputable def singleCoordPerturbs (q k : ℕ) (σ : OrderedLetter q k) (i : Fin k) :
    Finset (OrderedLetter q k) := by
  classical
  exact Finset.univ.filter fun σ' ↦ σ'.vec i ≠ σ.vec i ∧ ∀ j : Fin k, j ≠ i → σ'.vec j = σ.vec j

@[simp, grind =]
theorem mem_singleCoordPerturbs_iff {q k : ℕ} {σ σ' : OrderedLetter q k} {i : Fin k} :
    σ' ∈ singleCoordPerturbs q k σ i ↔
      σ'.vec i ≠ σ.vec i ∧ ∀ j : Fin k, j ≠ i → σ'.vec j = σ.vec j := by
  classical
  simp [singleCoordPerturbs]

private lemma update_orderedLetter_mono {q k : ℕ} (hq : 1 ≤ q) (σ : OrderedLetter q k) (i : Fin k)
    {v : ℕ} (hpred : letterPredVal σ i ≤ v) (hsucc : v ≤ letterSuccVal q k σ i) :
    ∃ hv : v < q, Monotone (Function.update σ.vec i ⟨v, hv⟩) := by
  have hv : v < q := lt_of_le_of_lt hsucc (letterSuccVal_lt hq σ i)
  refine ⟨hv, fun a b hab ↦ ?_⟩
  by_cases ha : a = i <;> by_cases hb : b = i
  · rw [ha, hb]
  · have hlt : i < b := lt_of_le_of_ne (ha ▸ hab) (Ne.symm hb)
    have hi_succ : i.val + 1 < k := lt_of_le_of_lt hlt b.isLt
    have hle1 : (⟨v, hv⟩ : Fin q).val ≤ (σ.vec ⟨i.val + 1, hi_succ⟩).val := by
      simpa [letterSuccVal_def, hi_succ] using hsucc
    have hle2 : (σ.vec ⟨i.val + 1, hi_succ⟩).val ≤ (σ.vec b).val :=
      σ.mono (Fin.le_def.mpr (by dsimp; exact hlt))
    simpa [Function.update, ha, hb] using Fin.le_def.mpr (hle1.trans hle2)
  · have hlt : a < i := lt_of_le_of_ne (hb ▸ hab) ha
    have hi0 : i.val ≠ 0 := by omega
    have hle1 : (σ.vec a).val ≤ (σ.vec ⟨i.val - 1, by omega⟩).val :=
      σ.mono (Fin.le_def.mpr (by dsimp; exact Nat.le_sub_one_of_lt hlt))
    have hle2 : (σ.vec ⟨i.val - 1, by omega⟩).val ≤ (⟨v, hv⟩ : Fin q).val := by
      simpa [letterPredVal_def, hi0] using hpred
    simpa [Function.update, ha, hb] using Fin.le_def.mpr (hle1.trans hle2)
  · simpa [Function.update, ha, hb] using σ.mono hab

/-- Cardinality of `singleCoordPerturbs q k σ i` equals `a_{i+1} - a_{i-1}`. -/
theorem card_singleCoordPerturbs {q k : ℕ} (hq : 1 ≤ q) (σ : OrderedLetter q k) (i : Fin k) :
    (singleCoordPerturbs q k σ i).card = letterSuccVal q k σ i - letterPredVal σ i := by
  classical
  let T : Finset ℕ :=
    (Finset.Icc (letterPredVal σ i) (letterSuccVal q k σ i)).erase (σ.vec i).val
  have hmem_self : (σ.vec i).val ∈ Finset.Icc (letterPredVal σ i) (letterSuccVal q k σ i) :=
    Finset.mem_Icc.mpr ⟨letterPredVal_le_val σ i, val_le_letterSuccVal σ i⟩
  have hcardT : T.card = letterSuccVal q k σ i - letterPredVal σ i := by
    rw [Finset.card_erase_of_mem hmem_self, Nat.card_Icc]
    have hle := (letterPredVal_le_val σ i).trans (val_le_letterSuccVal σ i)
    omega
  rw [← hcardT]
  refine Finset.card_bij (fun σ' _ ↦ (σ'.vec i).val) ?_ ?_ ?_
  · intro σ' hσ'
    rw [mem_singleCoordPerturbs_iff] at hσ'
    refine Finset.mem_erase.mpr ⟨fun hv ↦ hσ'.1 (Fin.ext hv), Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · rw [letterPredVal_def]
      split_ifs with hi
      · exact Nat.zero_le _
      · have hne : (⟨i.val - 1, by omega⟩ : Fin k) ≠ i := Fin.ne_of_val_ne (by dsimp; omega)
        have heq := hσ'.2 _ hne
        have hmono : (σ'.vec ⟨i.val - 1, by omega⟩).val ≤ (σ'.vec i).val :=
          σ'.mono (Fin.le_def.mpr (by dsimp; omega))
        rw [← heq]
        exact hmono
    · rw [letterSuccVal_def]
      split_ifs with hi
      · have hne : (⟨i.val + 1, hi⟩ : Fin k) ≠ i := Fin.ne_of_val_ne (by dsimp; omega)
        have heq := hσ'.2 _ hne
        have hmono : (σ'.vec i).val ≤ (σ'.vec ⟨i.val + 1, hi⟩).val :=
          σ'.mono (Fin.le_def.mpr (by dsimp; omega))
        rw [← heq]
        exact hmono
      · have hlt := (σ'.vec i).isLt
        omega
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    rw [mem_singleCoordPerturbs_iff] at hσ₁ hσ₂
    ext j
    by_cases hj : j = i
    · subst hj; exact heq
    · exact ((congrArg Fin.val (hσ₁.2 j hj)).trans (congrArg Fin.val (hσ₂.2 j hj).symm))
  · intro v hv
    rcases Finset.mem_erase.mp hv with ⟨hne, hv_icc⟩
    rcases Finset.mem_Icc.mp hv_icc with ⟨hp, hs⟩
    obtain ⟨hv_lt, hmono⟩ := update_orderedLetter_mono hq σ i hp hs
    refine ⟨⟨Function.update σ.vec i ⟨v, hv_lt⟩, hmono⟩, ?_, by simp⟩
    rw [mem_singleCoordPerturbs_iff]
    refine ⟨fun h ↦ hne (by simpa using congrArg Fin.val h), fun j hj ↦ ?_⟩
    simp [Function.update, hj]

theorem card_singleCoordPerturbs_le {q k : ℕ} (hq : 1 ≤ q) (σ : OrderedLetter q k) (i : Fin k) :
    (singleCoordPerturbs q k σ i).card ≤ q - 1 := by
  rw [card_singleCoordPerturbs hq]
  have hlt := letterSuccVal_lt hq σ i
  omega

private lemma sum_letterSuccVal_sub_letterPredVal {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    (σ : OrderedLetter q k) :
    ∑ i : Fin k, (letterSuccVal q k σ i - letterPredVal σ i) =
      q - 1 + (σ.vec ⟨k - 1, by omega⟩).val - (σ.vec ⟨0, by omega⟩).val := by
  have hle : ∀ i : Fin k, letterPredVal σ i ≤ letterSuccVal q k σ i :=
    fun i ↦ (letterPredVal_le_val σ i).trans (val_le_letterSuccVal σ i)
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Int.ofNat_sub hq
  have hz : ∀ n : ℕ, (hn : 1 ≤ n) → (hnk : n ≤ k) →
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < n),
        ((letterSuccVal q k σ i : ℤ) - (letterPredVal σ i : ℤ))) =
        (if h : n < k then ((σ.vec ⟨n, h⟩).val : ℤ) else (q : ℤ) - 1) +
          ((σ.vec ⟨n - 1, by omega⟩).val : ℤ) - ((σ.vec ⟨0, by omega⟩).val : ℤ) := by
    intro n hn hnk
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        have hfilt : (Finset.univ.filter fun i : Fin k ↦ i.val < 1) = {⟨0, hk⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_singleton]
        have hp0 : letterPredVal σ ⟨0, hk⟩ = 0 := by simp [letterPredVal_def]
        rw [hp0]
        by_cases h1k : 1 < k
        · have hs0 : letterSuccVal q k σ ⟨0, hk⟩ = (σ.vec ⟨1, h1k⟩).val := by
            simp [letterSuccVal_def, h1k]
          simp [hs0, h1k]
        · have hk1 : k = 1 := by omega
          have hs0 : letterSuccVal q k σ ⟨0, hk⟩ = q - 1 := by
            simp [letterSuccVal_def, hk1]
          simp [hs0, h1k, hq1]
      · have hm_pos : 1 ≤ m := by omega
        have hmk : m ≤ k := by omega
        have hih := ih hm_pos hmk
        let idx : Fin k := ⟨m, hnk⟩
        have hnot : idx ∉ Finset.univ.filter (fun i : Fin k ↦ i.val < m) := by
          simp [idx]
        have hfilt : (Finset.univ.filter fun i : Fin k ↦ i.val < m + 1) =
            insert idx (Finset.univ.filter fun i : Fin k ↦ i.val < m) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, idx]
          omega
        rw [hfilt, Finset.sum_insert hnot, hih]
        have hmk_lt : m < k := hnk
        have hp_idx : letterPredVal σ idx = (σ.vec ⟨m - 1, by omega⟩).val := by
          simp [letterPredVal_def, idx, hm0]
        rw [hp_idx]
        have hdite_m : (if h : m < k then ((σ.vec ⟨m, h⟩).val : ℤ) else (q : ℤ) - 1) =
            ((σ.vec idx).val : ℤ) := by
          simp [hmk_lt, idx]
        rw [hdite_m]
        by_cases hm1k : m + 1 < k
        · have hs_idx : letterSuccVal q k σ idx = (σ.vec ⟨m + 1, hm1k⟩).val := by
            simp [letterSuccVal_def, idx, hm1k]
          simp only [hs_idx, hm1k, ↓reduceDIte]
          change ((σ.vec ⟨m + 1, hm1k⟩).val : ℤ) - ((σ.vec ⟨m - 1, by omega⟩).val : ℤ) +
              (((σ.vec idx).val : ℤ) + ((σ.vec ⟨m - 1, by omega⟩).val : ℤ) -
                ((σ.vec ⟨0, by omega⟩).val : ℤ)) =
            ((σ.vec ⟨m + 1, hm1k⟩).val : ℤ) + ((σ.vec idx).val : ℤ) -
              ((σ.vec ⟨0, by omega⟩).val : ℤ)
          ring
        · have hs_idx : letterSuccVal q k σ idx = q - 1 := by
            simp [letterSuccVal_def, idx, hm1k]
          simp only [hs_idx, hq1, hm1k, ↓reduceDIte]
          change (q : ℤ) - 1 - ((σ.vec ⟨m - 1, by omega⟩).val : ℤ) +
              (((σ.vec idx).val : ℤ) + ((σ.vec ⟨m - 1, by omega⟩).val : ℤ) -
                ((σ.vec ⟨0, by omega⟩).val : ℤ)) =
            (q : ℤ) - 1 + ((σ.vec idx).val : ℤ) - ((σ.vec ⟨0, by omega⟩).val : ℤ)
          ring
  have hcast :
      ((∑ i : Fin k, (letterSuccVal q k σ i - letterPredVal σ i) : ℕ) : ℤ) =
        ((q - 1 + (σ.vec ⟨k - 1, by omega⟩).val - (σ.vec ⟨0, by omega⟩).val : ℕ) : ℤ) := by
    have huniv : Finset.univ.filter (fun i : Fin k ↦ i.val < k) = Finset.univ := by
      ext i; simp
    have hz_k := hz k hk le_rfl
    have hnot_lt : ¬(k < k) := lt_irrefl k
    simp only [huniv, hnot_lt, ↓reduceDIte] at hz_k
    have hsum_int :
        ((∑ i : Fin k, (letterSuccVal q k σ i - letterPredVal σ i) : ℕ) : ℤ) =
          ∑ i : Fin k, ((letterSuccVal q k σ i : ℤ) - (letterPredVal σ i : ℤ)) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Int.ofNat_sub (hle i)]
    rw [hsum_int, hz_k]
    have ha_le : (σ.vec ⟨0, by omega⟩).val ≤ (σ.vec ⟨k - 1, by omega⟩).val :=
      σ.mono (Fin.le_def.mpr (by dsimp; omega))
    omega
  exact Int.ofNat.inj hcast

private lemma sum_range_choose_sub (q k : ℕ) (hq : 1 ≤ q) (hk : 1 ≤ k) :
    ∑ l ∈ Finset.range q, (l + k - 1).choose l = alphabetSize q k := by
  rw [alphabetSize_def]
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  induction q' with
  | zero => simp
  | succ q' ih =>
    rw [Finset.sum_range_succ, ih (Nat.succ_pos _)]
    have h1 : k + (q' + 1) - 1 = k + q' := by omega
    have h2 : q' + 1 + k - 1 = k + q' := by omega
    have h3 : k + (q' + 1 + 1) - 1 = k + q' + 1 := by omega
    have h4 : q' + 1 - 1 = q' := by omega
    have h5 : q' + 1 + 1 - 1 = q' + 1 := by omega
    rw [h1, h2, h3, h4, h5]
    exact (Nat.choose_succ_succ (k + q') q').symm

private lemma hammingDist_fin_one {α : Type*} [DecidableEq α] (x y : Fin 1 → α) :
    hammingDist x y = if x 0 ≠ y 0 then 1 else 0 := by
  rw [hammingDist, Finset.card_filter, Fin.sum_univ_one]

/-- Lemma 4.1(i), first part: $|\mathcal{B}_1^{(q,k)}(\sigma) \setminus \{\sigma\}| =
$q - 1 + a_k - a_1$. -/
theorem card_totalSubBall_one_erase {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k)
    (σ : OrderedLetter q k) :
    ((totalSubBall 1 (fun _ : Fin 1 ↦ σ)).erase (fun _ : Fin 1 ↦ σ)).card =
      q - 1 + (σ.vec ⟨k - 1, by omega⟩).val - (σ.vec ⟨0, by omega⟩).val := by
  classical
  let s : OrderedSeq q k 1 := fun _ ↦ σ
  have hcard :
      ((totalSubBall 1 s).erase s).card = ∑ i : Fin k, (singleCoordPerturbs q k σ i).card := by
    rw [← Finset.card_sigma]
    symm
    refine Finset.card_bij (fun p _ ↦ fun _ : Fin 1 ↦ p.2) ?_ ?_ ?_
    · rintro ⟨i, σ'⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨_, hσ'⟩
      dsimp only at hσ'
      rw [mem_singleCoordPerturbs_iff] at hσ'
      refine Finset.mem_erase.mpr ⟨fun heq ↦ hσ'.1 (congrArg (fun x : OrderedSeq q k 1 ↦
        (x 0).vec i) heq), mem_totalSubBall_iff.mpr ?_⟩
      have hdist : ∀ j : Fin k,
          hammingDist (seqRow s j) (seqRow (fun _ : Fin 1 ↦ σ') j) =
            if j = i then 1 else 0 := by
        intro j
        rw [hammingDist_fin_one]
        simp only [seqRow_apply, s]
        by_cases hj : j = i
        · subst hj; simp [hσ'.1.symm]
        · simp [hj, hσ'.2 j hj]
      simp [hdist]
    · rintro ⟨i₁, σ₁⟩ h₁ ⟨i₂, σ₂⟩ h₂ heq
      rcases Finset.mem_sigma.mp h₁ with ⟨_, hσ₁⟩
      rcases Finset.mem_sigma.mp h₂ with ⟨_, hσ₂⟩
      rw [mem_singleCoordPerturbs_iff] at hσ₁ hσ₂
      have hσ_eq : σ₁ = σ₂ := congrFun heq 0
      subst hσ_eq
      have hi : i₁ = i₂ := by
        by_contra hne
        exact hσ₁.1 (hσ₂.2 i₁ hne)
      subst hi
      rfl
    · intro y hy
      rcases Finset.mem_erase.mp hy with ⟨hne, hyb⟩
      rw [mem_totalSubBall_iff] at hyb
      have hy0_ne : y 0 ≠ σ := fun h ↦ hne (funext fun j ↦ by fin_cases j; exact h)
      have hex : ∃ i : Fin k, (y 0).vec i ≠ σ.vec i := by
        by_contra hall
        push Not at hall
        exact hy0_ne (OrderedLetter.ext (funext hall))
      obtain ⟨i, hi⟩ := hex
      have hsum_ge : ∑ j : Fin k, hammingDist (seqRow s j) (seqRow y j) ≥
          ∑ j : Fin k, if (y 0).vec j ≠ σ.vec j then 1 else 0 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [hammingDist_fin_one]
        simp only [seqRow_apply, s]
        by_cases h : (y 0).vec j = σ.vec j
        · simp [h]
        · simp [h, Ne.symm h]
      have hcard_diff : (Finset.univ.filter fun j : Fin k ↦ (y 0).vec j ≠ σ.vec j).card = 1 := by
        have hle1 : (Finset.univ.filter fun j : Fin k ↦ (y 0).vec j ≠ σ.vec j).card ≤ 1 := by
          rw [Finset.card_filter]
          exact hsum_ge.trans hyb
        have hpos : 0 < (Finset.univ.filter fun j : Fin k ↦ (y 0).vec j ≠ σ.vec j).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        omega
      have huniq : ∀ j : Fin k, j ≠ i → (y 0).vec j = σ.vec j := by
        intro j hj
        by_contra hne_j
        have hsub : {i, j} ⊆ Finset.univ.filter (fun t : Fin k ↦ (y 0).vec t ≠ σ.vec t) := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
        have hcard2 := Finset.card_le_card hsub
        rw [Finset.card_pair hj.symm, hcard_diff] at hcard2
        omega
      refine ⟨⟨i, y 0⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        mem_singleCoordPerturbs_iff.mpr ⟨hi, huniq⟩⟩, ?_⟩
      ext j
      fin_cases j
      rfl
  rw [hcard]
  simp_rw [card_singleCoordPerturbs (by omega : 1 ≤ q)]
  exact sum_letterSuccVal_sub_letterPredVal (by omega) (by omega) σ

/-- Lemma 4.1(i), second part: $|\mathcal{B}_{(1,\dots,1)}^{(q,k)}(\sigma) \setminus \{\sigma\}| =
\sum_{l=1}^{q-1} \binom{l+k-1}{l}$. -/
theorem card_subBall_allOnes_erase {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k)
    (σ : OrderedLetter q k) :
    ((subBall (fun _ : Fin k ↦ 1) (fun _ : Fin 1 ↦ σ)).erase (fun _ : Fin 1 ↦ σ)).card =
      ∑ l ∈ Finset.Icc 1 (q - 1), (l + k - 1).choose l := by
  classical
  let s : OrderedSeq q k 1 := fun _ ↦ σ
  have hall : subBall (fun _ : Fin k ↦ 1) s = Finset.univ := by
    ext y
    simp only [mem_subBall_iff, Finset.mem_univ, iff_true]
    intro i
    have hle : hammingDist (seqRow s i) (seqRow y i) ≤ Fintype.card (Fin 1) :=
      hammingDist_le_card_fintype
    simpa using hle
  rw [hall, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ,
    Fintype.card_pi, Fin.prod_univ_one, card_orderedLetter q k (by omega)]
  have hsum := sum_range_choose_sub q k (by omega) (by omega)
  have hrange : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
    ext l
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp), Nat.choose_zero_right] at hsum
  omega

/-- Lemma 4.1(ii): lower bound on $|\mathcal{B}_e^{(q,k)}(\mathbf{s})|$ when at least $m$ columns
have span $\mathbf{s}_k[j] - \mathbf{s}_1[j] \ge l$. -/
theorem card_totalSubBall_ge {q k n e l m : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (he : 1 ≤ e)
    {s : OrderedSeq q k n}
    (hm : m ≤ (Finset.univ.filter fun j : Fin n ↦
      l ≤ ((s j).vec ⟨k - 1, by omega⟩).val - ((s j).vec ⟨0, by omega⟩).val).card) :
    m.choose e * (q - 1 + l) ^ e + 1 ≤ (totalSubBall e s).card := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
    l ≤ ((s j).vec ⟨k - 1, by omega⟩).val - ((s j).vec ⟨0, by omega⟩).val
  change m ≤ S.card at hm
  by_cases hcard : e ≤ S.card
  · have hs_mem : s ∈ totalSubBall e s := by
      simp [mem_totalSubBall_iff]
    rw [← Finset.card_erase_add_one hs_mem]
    refine Nat.add_le_add_right ?_ 1
    let P (j : Fin n) : Finset (OrderedLetter q k) :=
      Finset.univ.filter fun σ' ↦
        (fun _ : Fin 1 ↦ σ') ∈ (totalSubBall 1 (fun _ : Fin 1 ↦ s j)).erase (fun _ : Fin 1 ↦ s j)
    have hP_card : ∀ j ∈ S, q - 1 + l ≤ (P j).card := by
      intro j hj
      have hj_span : l ≤ ((s j).vec ⟨k - 1, by omega⟩).val - ((s j).vec ⟨0, by omega⟩).val :=
        (Finset.mem_filter.mp hj).2
      have hball := card_totalSubBall_one_erase hq hk (s j)
      have hmono : ((s j).vec ⟨0, by omega⟩).val ≤ ((s j).vec ⟨k - 1, by omega⟩).val :=
        (s j).mono (Fin.le_def.mpr (by dsimp; omega))
      have hP_eq : (P j).card =
          ((totalSubBall 1 (fun _ : Fin 1 ↦ s j)).erase (fun _ : Fin 1 ↦ s j)).card := by
        refine Finset.card_bij (fun σ' _ ↦ fun _ : Fin 1 ↦ σ') ?_ ?_ ?_
        · intro σ' hσ'
          exact (Finset.mem_filter.mp hσ').2
        · intro a₁ _ a₂ _ ha
          exact congrFun ha 0
        · intro y hy
          refine ⟨y 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hyeq : (fun _ : Fin 1 ↦ y 0) = y := funext fun t ↦ by fin_cases t; rfl
            rwa [hyeq]
          · ext t; fin_cases t; rfl
      rw [hP_eq, hball]
      omega
    let fam : Finset ((E : Finset (Fin n)) × (∀ j ∈ E, OrderedLetter q k)) :=
      (S.powersetCard e).sigma fun E ↦ E.pi P
    have hfam_card : m.choose e * (q - 1 + l) ^ e ≤ fam.card := by
      rw [Finset.card_sigma]
      have hchoose : m.choose e ≤ (S.powersetCard e).card := by
        rw [Finset.card_powersetCard]
        exact Nat.choose_le_choose e hm
      calc m.choose e * (q - 1 + l) ^ e
          ≤ (S.powersetCard e).card * (q - 1 + l) ^ e :=
            Nat.mul_le_mul_right _ hchoose
        _ = ∑ _E ∈ S.powersetCard e, (q - 1 + l) ^ e := by simp
        _ ≤ ∑ E ∈ S.powersetCard e, (E.pi P).card := by
            refine Finset.sum_le_sum fun E hE ↦ ?_
            rw [Finset.card_pi]
            rcases Finset.mem_powersetCard.mp hE with ⟨hES, hEcard⟩
            calc (q - 1 + l) ^ e
                = ∏ _j ∈ E, (q - 1 + l) := by simp [Finset.prod_const, hEcard]
              _ ≤ ∏ j ∈ E, (P j).card :=
                  Finset.prod_le_prod fun j hj ↦ hP_card j (hES hj)
    refine hfam_card.trans (Finset.card_le_card_of_injOn
      (fun x j ↦ if h : j ∈ x.1 then x.2 j h else s j) ?_ ?_)
    · rintro ⟨E, f⟩ hx
      rcases Finset.mem_sigma.mp hx with ⟨hE, hf⟩
      rcases Finset.mem_powersetCard.mp hE with ⟨_, hEcard⟩
      dsimp only at hEcard hf
      have hg' : ∀ j : Fin n, ∀ hj : j ∈ E, f j hj ∈ P j := fun j hj ↦
        Finset.mem_pi.mp hf j hj
      have hne_s : (fun j ↦ if h : j ∈ E then f j h else s j) ≠ s := by
        have hE_ne : E.Nonempty := Finset.card_pos.mp (by omega)
        rcases hE_ne with ⟨j₀, hj₀⟩
        intro heq
        have hmem := (Finset.mem_filter.mp (hg' j₀ hj₀)).2
        have h0 : f j₀ hj₀ = s j₀ := by simpa [hj₀] using congrFun heq j₀
        rw [h0] at hmem
        exact (Finset.mem_erase.mp hmem).1 rfl
      refine Finset.mem_erase.mpr ⟨hne_s, mem_totalSubBall_iff.mpr ?_⟩
      have hsum_swap :
          ∑ i : Fin k, hammingDist (seqRow s i)
            (seqRow (fun j ↦ if h : j ∈ E then f j h else s j) i) =
          ∑ j : Fin n, ∑ i : Fin k,
            if (if h : j ∈ E then f j h else s j).vec i ≠ (s j).vec i then 1 else 0 := by
        simp_rw [hammingDist, Finset.card_filter, seqRow_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : (if h : j ∈ E then f j h else s j).vec i = (s j).vec i
        · simp [h]
        · simp [h, Ne.symm h]
      rw [hsum_swap]
      have hcol : ∀ j : Fin n,
          (∑ i : Fin k,
            if (if h : j ∈ E then f j h else s j).vec i ≠ (s j).vec i then 1 else 0) =
            if j ∈ E then 1 else 0 := by
        intro j
        by_cases hj : j ∈ E
        · simp only [hj, ↓reduceDIte, ↓reduceIte]
          have hmem := (Finset.mem_filter.mp (hg' j hj)).2
          have hball1 := mem_totalSubBall_iff.mp (Finset.mem_erase.mp hmem).2
          have hne1 : f j hj ≠ s j := fun h ↦
            (Finset.mem_erase.mp hmem).1 (funext fun t ↦ by fin_cases t; exact h)
          have hge1 : 1 ≤ ∑ i : Fin k, if (f j hj).vec i ≠ (s j).vec i then 1 else 0 := by
            by_contra hlt
            have h0 : ∑ i : Fin k, (if (f j hj).vec i ≠ (s j).vec i then 1 else 0) = 0 := by
              omega
            rw [Finset.sum_eq_zero_iff] at h0
            exact hne1 (OrderedLetter.ext (funext fun i ↦ by
              by_contra hne
              have := h0 i (Finset.mem_univ _)
              simp [hne] at this))
          have hle1 : ∑ i : Fin k, (if (f j hj).vec i ≠ (s j).vec i then 1 else 0) ≤ 1 := by
            have h1 : (∑ i : Fin k, if (f j hj).vec i ≠ (s j).vec i then 1 else 0) =
                ∑ i : Fin k, hammingDist (seqRow (fun _ : Fin 1 ↦ s j) i)
                  (seqRow (fun _ : Fin 1 ↦ f j hj) i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hammingDist_fin_one]
              simp only [seqRow_apply]
              by_cases h : (f j hj).vec i = (s j).vec i
              · simp [h]
              · simp [h, Ne.symm h]
            exact h1.le.trans hball1
          omega
        · simp [hj]
      simp_rw [hcol, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hEcard]
      exact le_rfl
    · rintro ⟨E₁, f₁⟩ hx₁ ⟨E₂, f₂⟩ hx₂ heq
      rcases Finset.mem_sigma.mp hx₁ with ⟨_, hf₁⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨_, hf₂⟩
      dsimp only at hf₁ hf₂
      have hne1 : ∀ j (hj : j ∈ E₁), f₁ j hj ≠ s j := fun j hj h ↦ by
        have hm := (Finset.mem_filter.mp (Finset.mem_pi.mp hf₁ j hj)).2
        rw [h] at hm
        exact (Finset.mem_erase.mp hm).1 rfl
      have hne2 : ∀ j (hj : j ∈ E₂), f₂ j hj ≠ s j := fun j hj h ↦ by
        have hm := (Finset.mem_filter.mp (Finset.mem_pi.mp hf₂ j hj)).2
        rw [h] at hm
        exact (Finset.mem_erase.mp hm).1 rfl
      have hE_eq : E₁ = E₂ := by
        ext j
        have heq_j := congrFun heq j
        constructor
        · intro hj1
          by_contra hj2
          simp only [hj1, ↓reduceDIte, hj2] at heq_j
          exact hne1 j hj1 heq_j
        · intro hj2
          by_contra hj1
          simp only [hj1, ↓reduceDIte, hj2] at heq_j
          exact hne2 j hj2 heq_j.symm
      subst hE_eq
      congr 1
      funext j hj
      simpa [hj] using congrFun heq j
  · have hm_lt : m < e := lt_of_le_of_lt hm (not_le.mp hcard)
    rw [Nat.choose_eq_zero_of_lt hm_lt, zero_mul, zero_add]
    exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨s, by simp [mem_totalSubBall_iff]⟩)

/-- Lemma 4.1(iii): lower bound on $|\mathcal{B}_{(e_1,\dots,e_k)}^{(q,k)}(\mathbf{s})|$ when
$e_1 \ge \cdots \ge e_k \ge 1$. -/
theorem card_subBall_ge_of_antitone {q k n : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) {e : Fin k → ℕ}
    (he_anti : Antitone e) (he_pos : 1 ≤ e ⟨k - 1, by omega⟩) (s : OrderedSeq q k n) :
    n.choose (e ⟨k - 1, by omega⟩) *
        (∑ l ∈ Finset.Icc 1 (q - 1), (l + k - 1).choose l) ^ (e ⟨k - 1, by omega⟩) + 1 ≤
      (subBall e s).card := by
  classical
  let eLast : ℕ := e ⟨k - 1, by omega⟩
  let Q1 : ℕ := ∑ l ∈ Finset.Icc 1 (q - 1), (l + k - 1).choose l
  change n.choose eLast * Q1 ^ eLast + 1 ≤ (subBall e s).card
  by_cases hcard : eLast ≤ n
  · have hs_mem : s ∈ subBall e s := by simp [mem_subBall_iff]
    rw [← Finset.card_erase_add_one hs_mem]
    refine Nat.add_le_add_right ?_ 1
    let P (j : Fin n) : Finset (OrderedLetter q k) := Finset.univ.erase (s j)
    have hP_card : ∀ j : Fin n, Q1 ≤ (P j).card := by
      intro j
      have hball := card_subBall_allOnes_erase hq hk (s j)
      have hall : subBall (fun _ : Fin k ↦ 1) (fun _ : Fin 1 ↦ s j) = Finset.univ := by
        ext y
        simp only [mem_subBall_iff, Finset.mem_univ, iff_true]
        intro i
        exact (hammingDist_le_card_fintype).trans (by simp)
      rw [hall] at hball
      have hP_eq : (P j).card =
          ((Finset.univ : Finset (OrderedSeq q k 1)).erase (fun _ : Fin 1 ↦ s j)).card := by
        refine Finset.card_bij (fun σ' _ ↦ fun _ : Fin 1 ↦ σ') ?_ ?_ ?_
        · intro σ' hσ'
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hσ').1 (congrFun h 0), Finset.mem_univ _⟩
        · intro a₁ _ a₂ _ ha
          exact congrFun ha 0
        · intro y hy
          refine ⟨y 0, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hy).1
            (funext fun t ↦ by fin_cases t; exact h), Finset.mem_univ _⟩, ?_⟩
          ext t; fin_cases t; rfl
      rw [hP_eq, hball]
    let fam : Finset ((E : Finset (Fin n)) × (∀ j ∈ E, OrderedLetter q k)) :=
      ((Finset.univ : Finset (Fin n)).powersetCard eLast).sigma fun E ↦ E.pi P
    have hfam_card : n.choose eLast * Q1 ^ eLast ≤ fam.card := by
      rw [Finset.card_sigma]
      calc n.choose eLast * Q1 ^ eLast
          = ((Finset.univ : Finset (Fin n)).powersetCard eLast).card * Q1 ^ eLast := by
            simp [Finset.card_powersetCard]
        _ = ∑ _E ∈ (Finset.univ : Finset (Fin n)).powersetCard eLast, Q1 ^ eLast := by simp
        _ ≤ ∑ E ∈ (Finset.univ : Finset (Fin n)).powersetCard eLast, (E.pi P).card := by
            refine Finset.sum_le_sum fun E hE ↦ ?_
            rw [Finset.card_pi]
            have hEcard : E.card = eLast := (Finset.mem_powersetCard.mp hE).2
            calc Q1 ^ eLast
                = ∏ _j ∈ E, Q1 := by simp [Finset.prod_const, hEcard]
              _ ≤ ∏ j ∈ E, (P j).card :=
                  Finset.prod_le_prod fun j _ ↦ hP_card j
    refine hfam_card.trans (Finset.card_le_card_of_injOn
      (fun x j ↦ if h : j ∈ x.1 then x.2 j h else s j) ?_ ?_)
    · rintro ⟨E, f⟩ hx
      rcases Finset.mem_sigma.mp hx with ⟨hE, hf⟩
      have hEcard : E.card = eLast := (Finset.mem_powersetCard.mp hE).2
      dsimp only at hEcard hf
      have hg' : ∀ j (hj : j ∈ E), f j hj ∈ P j := fun j hj ↦ Finset.mem_pi.mp hf j hj
      have hne_s : (fun j ↦ if h : j ∈ E then f j h else s j) ≠ s := by
        have hE_ne : E.Nonempty := Finset.card_pos.mp (by omega)
        rcases hE_ne with ⟨j₀, hj₀⟩
        intro heq
        have hmem := hg' j₀ hj₀
        have h0 : f j₀ hj₀ = s j₀ := by simpa [hj₀] using congrFun heq j₀
        exact (Finset.mem_erase.mp hmem).1 h0
      refine Finset.mem_erase.mpr ⟨hne_s, mem_subBall_iff.mpr fun i ↦ ?_⟩
      have hsub :
          (Finset.univ.filter fun j : Fin n ↦
            seqRow s i j ≠ seqRow (fun j ↦ if h : j ∈ E then f j h else s j) i j) ⊆ E := by
        intro j hj
        by_contra hjE
        have hj_ne := (Finset.mem_filter.mp hj).2
        exact hj_ne (by simp [seqRow_apply, hjE])
      have hdist_le :
          hammingDist (seqRow s i)
            (seqRow (fun j ↦ if h : j ∈ E then f j h else s j) i) ≤ eLast :=
        (Finset.card_le_card hsub).trans hEcard.le
      exact hdist_le.trans (he_anti (Fin.le_def.mpr (by dsimp; omega)))
    · rintro ⟨E₁, f₁⟩ hx₁ ⟨E₂, f₂⟩ hx₂ heq
      rcases Finset.mem_sigma.mp hx₁ with ⟨_, hf₁⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨_, hf₂⟩
      dsimp only at hf₁ hf₂
      have hne1 : ∀ j (hj : j ∈ E₁), f₁ j hj ≠ s j := fun j hj ↦
        (Finset.mem_erase.mp (Finset.mem_pi.mp hf₁ j hj)).1
      have hne2 : ∀ j (hj : j ∈ E₂), f₂ j hj ≠ s j := fun j hj ↦
        (Finset.mem_erase.mp (Finset.mem_pi.mp hf₂ j hj)).1
      have hE_eq : E₁ = E₂ := by
        ext j
        have heq_j := congrFun heq j
        constructor
        · intro hj1
          by_contra hj2
          simp only [hj1, ↓reduceDIte, hj2] at heq_j
          exact hne1 j hj1 heq_j
        · intro hj2
          by_contra hj1
          simp only [hj1, ↓reduceDIte, hj2] at heq_j
          exact hne2 j hj2 heq_j.symm
      subst hE_eq
      congr 1
      funext j hj
      simpa [hj] using congrFun heq j
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hcard), zero_mul, zero_add]
    exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨s, by simp [mem_subBall_iff]⟩)

end BallSizes

/-! ### 2. Hoeffding's inequality and asymptotic packing helpers (Lemma 4.2) -/

section HoeffdingAndAsymptotics

/-- Lemma 4.2 (Hoeffding's lower-tail inequality): for mutually independent random variables `X_i`
satisfying `a_i ≤ X_i ≤ b_i` almost surely and any `t ≥ 0`,
`P[∑ X_i - ∑ E[X_i] ≤ -t] ≤ exp(-2 t^2 / ∑ (b_i - a_i)^2)`. -/
theorem hoeffding_sub_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Finset ι} {X : ι → Ω → ℝ} {a b : ι → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∑ i ∈ s, X i ω - ∑ i ∈ s, μ[X i] ≤ -t} ≤
      Real.exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  let c : ι → NNReal := fun i ↦ (‖b i - a i‖₊ / 2) ^ 2
  let Y : ι → Ω → ℝ := fun i ω ↦ -(X i ω - μ[X i])
  have h_subG : ∀ i ∈ s, HasSubgaussianMGF (Y i) (c i) μ := fun i hi ↦
    (hasSubgaussianMGF_of_mem_Icc (h_meas i hi) (h_mem i hi)).neg
  have h_indepY : iIndepFun Y μ := by
    refine h_indep.comp (fun i x ↦ -(x - μ[X i])) (fun _ ↦ by fun_prop)
  have hbound := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indepY h_subG ht
  have hset : {ω | ∑ i ∈ s, X i ω - ∑ i ∈ s, μ[X i] ≤ -t} =
      {ω | t ≤ ∑ i ∈ s, Y i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Y, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    constructor <;> intro h <;> linarith
  have hle_ab : ∀ i ∈ s, a i ≤ b i := by
    intro i hi
    have hne : ({ω | X i ω ∈ Set.Icc (a i) (b i)} : Set Ω).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      have h0 : μ ({ω | X i ω ∈ Set.Icc (a i) (b i)}ᶜ) = 0 := ae_iff.mp (h_mem i hi)
      rw [hem, Set.compl_empty, measure_univ] at h0
      exact one_ne_zero h0
    rcases hne with ⟨ω, hω⟩
    exact hω.1.trans hω.2
  have hdenom : (2 : ℝ) * ∑ i ∈ s, (c i : ℝ) = (∑ i ∈ s, (b i - a i) ^ 2) / 2 := by
    have hci : ∀ i ∈ s, (c i : ℝ) = (b i - a i) ^ 2 / 4 := by
      intro i hi
      have hnn : 0 ≤ b i - a i := sub_nonneg.mpr (hle_ab i hi)
      simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
        Real.norm_of_nonneg hnn]
      ring
    rw [Finset.sum_congr rfl hci, ← Finset.sum_div]
    ring
  rw [hset]
  refine hbound.trans_eq ?_
  congr 1
  simp only [NNReal.coe_sum] at hdenom ⊢
  rw [hdenom]
  ring

private lemma card_sum_lt_le_of_bounded_aux {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {n : ℕ} (hn : 1 ≤ n) (e : ℕ) {B : ℕ} (w : α → ℕ) (hw : ∀ x : α, w x ≤ B) :
    ((Finset.univ.filter fun s : Fin n → α ↦
      ((∑ j : Fin n, w (s j)) : ℝ) <
        (n : ℝ) * (∑ x : α, (w x : ℝ)) / (Fintype.card α : ℝ) -
          Real.sqrt ((e : ℝ) * (B : ℝ) ^ 2 * (n : ℝ) * Real.log n)).card : ℝ) ≤
      (Fintype.card α : ℝ) ^ n / (n : ℝ) ^ (2 * e) := by
  classical
  by_cases hB0 : B = 0
  · subst hB0
    have hw0 : ∀ x : α, w x = 0 := fun x ↦ Nat.le_zero.mp (hw x)
    suffices (0 : ℝ) ≤ (Fintype.card α : ℝ) ^ n / (n : ℝ) ^ (2 * e) by
      simpa [hw0] using this
    positivity
  let μ₀ : Measure α := Measure.uniformOfFinset Finset.univ
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    rw [Measure.uniformOfFinset_apply]
    have hcard_pos : (Fintype.card α : ℝ≥0∞) ≠ 0 := by positivity
    simpa using ENNReal.div_self hcard_pos (ENNReal.natCast_ne_top _)
  let P : Measure (Fin n → α) := Measure.pi (fun _ : Fin n ↦ μ₀)
  let X : Fin n → (Fin n → α) → ℝ := fun j s ↦ (w (s j) : ℝ)
  have hmX : Measurable (fun x : α ↦ (w x : ℝ)) := measurable_of_countable _
  have h_indep : iIndepFun X P :=
    iIndepFun_pi (fun _ ↦ hmX.aemeasurable)
  have h_meas : ∀ j ∈ Finset.univ, AEMeasurable (X j) P := fun j _ ↦
    (hmX.comp (measurable_pi_apply j)).aemeasurable
  have h_mem : ∀ j ∈ Finset.univ, ∀ᵐ s ∂P, X j s ∈ Set.Icc (0 : ℝ) (B : ℝ) := fun j _ ↦
    ae_of_all P fun s ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hw (s j))⟩
  have h_exp : ∀ j : Fin n, P[X j] = (∑ x : α, (w x : ℝ)) / (Fintype.card α : ℝ) := by
    intro j
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ₀) j
    have h1 : P[X j] = ∫ x : α, (w x : ℝ) ∂μ₀ := by
      change ∫ s, (fun x : α ↦ (w x : ℝ)) (s j) ∂P = _
      rw [← hmp.map_eq, integral_map_of_stronglyMeasurable (measurable_pi_apply j)
        hmX.stronglyMeasurable]
    rw [h1, integral_fintype (Integrable.of_finite)]
    have hsmul : ∀ x : α, μ₀.real {x} • (w x : ℝ) =
        (w x : ℝ) / (Fintype.card α : ℝ) := by
      intro x
      have hsingle : μ₀ {x} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
        simp [μ₀, Measure.uniformOfFinset_apply_singleton]
      rw [measureReal_def, hsingle, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
        mul_comm, div_eq_mul_inv]
    simp_rw [hsmul, ← Finset.sum_div]
  have h_sum_exp :
      ∑ j : Fin n, P[X j] = (n : ℝ) * (∑ x : α, (w x : ℝ)) / (Fintype.card α : ℝ) := by
    simp_rw [h_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_assoc']
  let t : ℝ := Real.sqrt ((e : ℝ) * (B : ℝ) ^ 2 * (n : ℝ) * Real.log n)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have h_hoeff := hoeffding_sub_le (s := Finset.univ) h_indep h_meas h_mem ht
  have h_prob_set : ∀ S : Finset (Fin n → α),
      P.real (S : Set (Fin n → α)) = (S.card : ℝ) / (Fintype.card α : ℝ) ^ n := by
    intro S
    have hsingle : ∀ s : Fin n → α, P {s} = ((Fintype.card α : ℝ≥0∞) ^ n)⁻¹ := by
      intro s
      have hpi_set : ({s} : Set (Fin n → α)) = Set.univ.pi (fun j ↦ {s j}) := by
        ext y; simp [funext_iff]
      rw [hpi_set, Measure.pi_pi]
      have hfac : ∀ j : Fin n, μ₀ {s j} = (Fintype.card α : ℝ≥0∞)⁻¹ := fun j ↦ by
        simp [μ₀, Measure.uniformOfFinset_apply_singleton]
      simp [hfac, ENNReal.inv_pow]
    have hP_S : P (S : Set (Fin n → α)) =
        (S.card : ℝ≥0∞) * ((Fintype.card α : ℝ≥0∞) ^ n)⁻¹ := by
      rw [← sum_measure_singleton]
      have hsum_single : ∑ s ∈ S, P {s} = ∑ _s ∈ S, ((Fintype.card α : ℝ≥0∞) ^ n)⁻¹ :=
        Finset.sum_congr rfl fun s _ ↦ hsingle s
      rw [hsum_single, Finset.sum_const, nsmul_eq_mul]
    rw [measureReal_def, hP_S, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]
  let S : Finset (Fin n → α) := Finset.univ.filter fun s : Fin n → α ↦
    ((∑ j : Fin n, w (s j)) : ℝ) <
      (n : ℝ) * (∑ x : α, (w x : ℝ)) / (Fintype.card α : ℝ) - t
  have hS_sub : (S : Set (Fin n → α)) ⊆
      {s : Fin n → α | ∑ j : Fin n, X j s - ∑ j : Fin n, P[X j] ≤ -t} := by
    intro s hs
    have hlt := (Finset.mem_filter.mp hs).2
    rw [Set.mem_ofPred_eq, h_sum_exp]
    have hcast : ∑ j : Fin n, X j s = ((∑ j : Fin n, w (s j)) : ℝ) := by
      simp [X]
    linarith
  have hP_mono : P.real (S : Set (Fin n → α)) ≤
      P.real {s : Fin n → α | ∑ j : Fin n, X j s - ∑ j : Fin n, P[X j] ≤ -t} :=
    measureReal_mono hS_sub
  rw [h_prob_set S] at hP_mono
  have hexp_le : Real.exp (-2 * t ^ 2 / ∑ _j : Fin n, ((B : ℝ) - 0) ^ 2) ≤
      1 / (n : ℝ) ^ (2 * e) := by
    by_cases hn1 : n = 1
    · subst hn1
      simp [t]
    · have hn2 : 2 ≤ n := by omega
      have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have harg_nn : 0 ≤ (e : ℝ) * (B : ℝ) ^ 2 * (n : ℝ) * Real.log n := by positivity
      have ht2 : t ^ 2 = (e : ℝ) * (B : ℝ) ^ 2 * (n : ℝ) * Real.log n :=
        Real.sq_sqrt harg_nn
      have hsumB : ∑ _j : Fin n, ((B : ℝ) - 0) ^ 2 = (n : ℝ) * (B : ℝ) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [ht2, hsumB]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)
      have hsimp : -2 * ((e : ℝ) * (B : ℝ) ^ 2 * (n : ℝ) * Real.log n) /
          ((n : ℝ) * (B : ℝ) ^ 2) = Real.log n * (-(2 * e : ℕ) : ℝ) := by
        field_simp
        push_cast
        ring
      rw [hsimp, ← Real.rpow_def_of_pos hn_pos, Real.rpow_neg hn_pos.le, Real.rpow_natCast,
        one_div]
  have hQ_pos : (0 : ℝ) < (Fintype.card α : ℝ) ^ n :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) n
  have hcomb : (S.card : ℝ) / (Fintype.card α : ℝ) ^ n ≤ 1 / (n : ℝ) ^ (2 * e) :=
    hP_mono.trans (h_hoeff.trans hexp_le)
  calc (S.card : ℝ) = ((S.card : ℝ) / (Fintype.card α : ℝ) ^ n) * (Fintype.card α : ℝ) ^ n := by
        field_simp
    _ ≤ (1 / (n : ℝ) ^ (2 * e)) * (Fintype.card α : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hcomb hQ_pos.le
    _ = (Fintype.card α : ℝ) ^ n / (n : ℝ) ^ (2 * e) := by ring

/-- Discrete uniform counting Hoeffding bound for bounded weights `w : α → ℕ` (`w x ≤ B`). -/
theorem card_sum_lt_le_of_bounded {α : Type*} [Fintype α] [Nonempty α]
    {n : ℕ} (hn : 1 ≤ n) (e : ℕ) {B : ℕ} (w : α → ℕ) (hw : ∀ x : α, w x ≤ B) :
    ((Finset.univ.filter fun s : Fin n → α ↦
      ((∑ j : Fin n, w (s j)) : ℝ) <
        (n : ℝ) * (∑ x : α, (w x : ℝ)) / (Fintype.card α : ℝ) -
          Real.sqrt ((e : ℝ) * (B : ℝ) ^ 2 * (n : ℝ) * Real.log n)).card : ℝ) ≤
      (Fintype.card α : ℝ) ^ n / (n : ℝ) ^ (2 * e) := by
  let instMS : MeasurableSpace α := ⊤
  let instMSC : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  exact card_sum_lt_le_of_bounded_aux hn e w hw

/-- Discrete uniform counting Hoeffding bound for membership counts in `A : Finset α`. -/
theorem card_count_lt_le_hoeffding {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {n : ℕ} (hn : 1 ≤ n) (e : ℕ) (A : Finset α) :
    ((Finset.univ.filter fun s : Fin n → α ↦
      ((Finset.univ.filter fun j : Fin n ↦ s j ∈ A).card : ℝ) <
        (n : ℝ) * (A.card : ℝ) / (Fintype.card α : ℝ) -
          Real.sqrt ((e : ℝ) * (n : ℝ) * Real.log n)).card : ℝ) ≤
      (Fintype.card α : ℝ) ^ n / (n : ℝ) ^ (2 * e) := by
  classical
  let w : α → ℕ := fun x ↦ if x ∈ A then 1 else 0
  have hw : ∀ x : α, w x ≤ 1 := fun x ↦ by
    dsimp [w]; split_ifs <;> omega
  have hsum_w : (∑ x : α, (w x : ℝ)) = (A.card : ℝ) := by
    simp [w]
  have hcount : ∀ s : Fin n → α,
      ((Finset.univ.filter fun j : Fin n ↦ s j ∈ A).card : ℝ) =
        ((∑ j : Fin n, w (s j)) : ℝ) := by
    intro s
    simp [w]
  have hmain := card_sum_lt_le_of_bounded hn e w hw
  simpa only [hcount, hsum_w, Nat.cast_one, one_pow, mul_one] using hmain

/-- Binomial lower bound `(M - p : ℝ)^p / p^p ≤ (M.choose p : ℝ)` for `p ≤ M`. -/
theorem choose_ge_sub_pow_div_pow {M p : ℕ} (hp : p ≤ M) :
    ((M : ℝ) - (p : ℝ)) ^ p / (p : ℝ) ^ p ≤ (M.choose p : ℝ) := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ p := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)) p
  rw [div_le_iff₀ hp_pos]
  have hdesc : (M - p) ^ p ≤ Nat.factorial p * M.choose p := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    calc (M - p) ^ p
        = ∏ _i ∈ Finset.range p, (M - p) := by simp [Finset.prod_const]
      _ ≤ ∏ i ∈ Finset.range p, (M - i) := by
          refine Finset.prod_le_prod fun i hi ↦ ?_
          have hi_lt := Finset.mem_range.mp hi
          omega
  have hfact : (Nat.factorial p : ℝ) ≤ (p : ℝ) ^ p := by exact_mod_cast Nat.factorial_le_pow p
  have hcast : ((M : ℝ) - (p : ℝ)) ^ p = (((M - p) ^ p : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_sub hp]
  rw [hcast]
  calc (((M - p) ^ p : ℕ) : ℝ)
      ≤ ((Nat.factorial p * M.choose p : ℕ) : ℝ) := by exact_mod_cast hdesc
    _ = (Nat.factorial p : ℝ) * (M.choose p : ℝ) := by push_cast; rfl
    _ ≤ (p : ℝ) ^ p * (M.choose p : ℝ) :=
        mul_le_mul_of_nonneg_right hfact (Nat.cast_nonneg _)
    _ = (M.choose p : ℝ) * (p : ℝ) ^ p := mul_comm _ _

/-- `sqrt (c * n * log n) / n → 0` as `n → ∞` for `0 ≤ c`. -/
theorem tendsto_sqrt_mul_log_div {c : ℝ} (hc : 0 ≤ c) :
    Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (c * (n : ℝ) * Real.log n) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hmul : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (c * (Real.log (n : ℝ) / (n : ℝ))))
      Filter.atTop (nhds 0) := by
    have h0 : Real.sqrt (c * 0) = 0 := by simp
    rw [← h0]
    exact (Real.continuous_sqrt.continuousAt.tendsto).comp (hlog.const_mul c)
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  calc Real.sqrt (c * (Real.log (n : ℝ) / (n : ℝ)))
      = Real.sqrt (c * (n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
        congr 1; field_simp
    _ = Real.sqrt (c * (n : ℝ) * Real.log (n : ℝ)) / Real.sqrt ((n : ℝ) ^ 2) :=
        Real.sqrt_div (by positivity) _
    _ = Real.sqrt (c * (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) := by
        rw [Real.sqrt_sq hn_pos.le]

/-- General asymptotic sphere-packing reduction producing `(1 + δ n)` with `δ n → 0`. -/
theorem asymptotic_packing_of_tendsto {Q K_num K_den r_bad : ℝ}
    (hQ : 0 < Q) (hnum : 0 < K_num) (hden : 0 < K_den)
    {e : ℕ} (he : 1 ≤ e) {f : ℕ → ℕ} {g : ℕ → ℝ}
    (hg_pos : ∀ᶠ n in Filter.atTop, 0 < g n)
    (hg_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ e / g n) Filter.atTop
      (nhds (Q ^ e * K_num / K_den)))
    (hf_le : ∀ᶠ n in Filter.atTop,
      (f n : ℝ) ≤ Q ^ n / g n + r_bad * Q ^ n / (n : ℝ) ^ (2 * e)) :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        (f n : ℝ) ≤ (Q ^ (n + e) * K_num) / (K_den * (n : ℝ) ^ e) * (1 + δ n) := by
  let C : ℝ := Q ^ e * K_num / K_den
  have hC_pos : 0 < C := by positivity
  let δ : ℕ → ℝ := fun n ↦
    ((n : ℝ) ^ e / g n) / C - 1 + (r_bad / C) / (n : ℝ) ^ e
  refine ⟨δ, ?_, ?_⟩
  · have hlim_zero : Q ^ e * K_num / K_den / C - 1 = 0 := by
      dsimp [C]
      field_simp
      ring
    have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ e / g n) / C - 1)
        Filter.atTop (nhds 0) := by
      rw [← hlim_zero]
      exact (hg_lim.div_const C).sub_const 1
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ e) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by omega : e ≠ 0)).comp tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (r_bad / C) / (n : ℝ) ^ e)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hpow
    simpa [δ] using h1.add h2
  · filter_upwards [Filter.eventually_ge_atTop 1, hg_pos, hf_le] with n hn hgn hfn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have he_ne : (n : ℝ) ^ e ≠ 0 := pow_ne_zero e hn_pos.ne'
    have h_eq : (Q ^ (n + e) * K_num) / (K_den * (n : ℝ) ^ e) * (1 + δ n) =
        Q ^ n / g n + r_bad * Q ^ n / (n : ℝ) ^ (2 * e) := by
      have h2e : (n : ℝ) ^ (2 * e) = ((n : ℝ) ^ e) ^ 2 := by rw [← pow_mul, mul_comm]
      have hQe : Q ^ (n + e) = Q ^ n * Q ^ e := pow_add Q n e
      dsimp only [δ, C]
      rw [hQe, h2e]
      field_simp [hgn.ne', he_ne, hden.ne', hnum.ne', hQ.ne']
      ring
    rw [h_eq]
    exact hfn

end HoeffdingAndAsymptotics

/-! ### 3. Non-asymptotic and first asymptotic upper bounds (Theorem 4.1) -/

section Theorem41

private lemma card_orderedSeq_eq {q k n : ℕ} (hq : 1 ≤ q) :
    Fintype.card (OrderedSeq q k n) = alphabetSize q k ^ n := by
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_orderedLetter q k hq]

/-- Theorem 4.1(i), first bound (`eq_subupperbound1`): non-asymptotic sphere-packing bound for
$(e_1, \dots, e_k)$-CECCs with $e_1 \ge \cdots \ge e_k \ge 1$. -/
theorem maxSubCodeCard_le_spherePacking {q k n : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k)
    {e : Fin k → ℕ} (he_anti : Antitone e) (he_pos : 1 ≤ e ⟨k - 1, by omega⟩) :
    (maxSubCodeCard q k n e : ℝ) ≤
      (alphabetSize q k : ℝ) ^ n /
        ((n.choose (e ⟨k - 1, by omega⟩) *
          (∑ l ∈ Finset.Icc 1 (q - 1), (l + k - 1).choose l) ^ (e ⟨k - 1, by omega⟩) + 1 : ℕ) :
            ℝ) := by
  obtain ⟨C, hC, hC_card⟩ := exists_card_eq_maxSubCodeCard q k n e
  let B : ℕ := n.choose (e ⟨k - 1, by omega⟩) *
    (∑ l ∈ Finset.Icc 1 (q - 1), (l + k - 1).choose l) ^ (e ⟨k - 1, by omega⟩) + 1
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hpack : C.card * B ≤ Fintype.card (OrderedSeq q k n) := by
    have hsum : ∑ c ∈ C, (subBall e c).card = (C.biUnion (subBall e)).card :=
      (Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ hne ↦
        pairwiseDisjoint_subBall hC hc₁ hc₂ hne)).symm
    calc C.card * B
        = ∑ _c ∈ C, B := by simp
      _ ≤ ∑ c ∈ C, (subBall e c).card :=
          Finset.sum_le_sum fun c _ ↦ card_subBall_ge_of_antitone hq hk he_anti he_pos c
      _ = (C.biUnion (subBall e)).card := hsum
      _ ≤ Fintype.card (OrderedSeq q k n) := Finset.card_le_univ _
  rw [card_orderedSeq_eq (by omega : 1 ≤ q), hC_card] at hpack
  rw [le_div_iff₀ hB_pos]
  exact_mod_cast hpack

/-- Theorem 4.1(i), second bound (`eq_subupperbound2`): non-asymptotic sphere-packing bound for
$e$-CECCs with $e \ge 1$. -/
theorem maxTotalSubCodeCard_le_spherePacking {q k n e : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k)
    (he : 1 ≤ e) :
    (maxTotalSubCodeCard q k n e : ℝ) ≤
      (alphabetSize q k : ℝ) ^ n / ((n.choose e * (q - 1) ^ e + 1 : ℕ) : ℝ) := by
  obtain ⟨C, hC, hC_card⟩ := exists_card_eq_maxTotalSubCodeCard q k n e
  let B : ℕ := n.choose e * (q - 1) ^ e + 1
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hpack : C.card * B ≤ Fintype.card (OrderedSeq q k n) := by
    have hsum : ∑ c ∈ C, (totalSubBall e c).card = (C.biUnion (totalSubBall e)).card :=
      (Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ hne ↦
        pairwiseDisjoint_totalSubBall hC hc₁ hc₂ hne)).symm
    have hball_ge : ∀ c : OrderedSeq q k n, B ≤ (totalSubBall e c).card := fun c ↦ by
      have hm : n ≤ (Finset.univ.filter fun j : Fin n ↦
          0 ≤ ((c j).vec ⟨k - 1, by omega⟩).val - ((c j).vec ⟨0, by omega⟩).val).card := by
        simp
      simpa [B] using card_totalSubBall_ge hq hk he hm
    calc C.card * B
        = ∑ _c ∈ C, B := by simp
      _ ≤ ∑ c ∈ C, (totalSubBall e c).card := Finset.sum_le_sum fun c _ ↦ hball_ge c
      _ = (C.biUnion (totalSubBall e)).card := hsum
      _ ≤ Fintype.card (OrderedSeq q k n) := Finset.card_le_univ _
  rw [card_orderedSeq_eq (by omega : 1 ≤ q), hC_card] at hpack
  rw [le_div_iff₀ hB_pos]
  exact_mod_cast hpack

private noncomputable def spreadLetters (q k l : ℕ) (hk : 2 ≤ k) :
    Finset (OrderedLetter q k) := by
  classical
  exact Finset.univ.filter fun σ ↦
    l ≤ (σ.vec ⟨k - 1, by omega⟩).val - (σ.vec ⟨0, by omega⟩).val

/-- Exact count $n_0 = Q_{q,k} - (q - l) Q_{l,k-1} - Q_{l,k}$ of letters in $\Phi'_{q,k}$ and
strict positivity $0 < n_0$. -/
theorem card_spreadLetters_eq {q k l : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hl1 : 1 ≤ l)
    (hl2 : l ≤ q - 1) :
    (Finset.univ.filter fun σ : OrderedLetter q k ↦
      l ≤ (σ.vec ⟨k - 1, by omega⟩).val - (σ.vec ⟨0, by omega⟩).val).card =
        alphabetSize q k - (q - l) * alphabetSize l (k - 1) - alphabetSize l k ∧
      0 < alphabetSize q k - (q - l) * alphabetSize l (k - 1) - alphabetSize l k := by
  classical
  let A : Finset (OrderedLetter q k) := Finset.univ.filter fun σ ↦
    l ≤ (σ.vec ⟨k - 1, by omega⟩).val - (σ.vec ⟨0, by omega⟩).val
  let B0 : Finset (OrderedLetter q k) := Finset.univ.filter fun σ ↦
    (σ.vec ⟨k - 1, by omega⟩).val < l
  let Bi (i : ℕ) : Finset (OrderedLetter q k) := Finset.univ.filter fun σ ↦
    (σ.vec ⟨k - 1, by omega⟩).val = i ∧
      (σ.vec ⟨k - 1, by omega⟩).val - (σ.vec ⟨0, by omega⟩).val < l
  have hB0_card : B0.card = alphabetSize l k := by
    rw [← card_orderedLetter l k hl1]
    refine Finset.card_bij
      (fun σ hσ ↦ ⟨fun t ↦ ⟨(σ.vec t).val, by
        have hlt : (σ.vec ⟨k - 1, by omega⟩).val < l := (Finset.mem_filter.mp hσ).2
        have hle : (σ.vec t).val ≤ (σ.vec ⟨k - 1, by omega⟩).val :=
          σ.mono (Fin.le_def.mpr (by dsimp; have := t.isLt; omega))
        exact lt_of_le_of_lt hle hlt⟩, fun a b hab ↦ σ.mono hab⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro σ₁ _ σ₂ _ heq
      ext t
      simpa using congrArg Fin.val (congrFun (congrArg OrderedLetter.vec heq) t)
    · intro τ _
      refine ⟨⟨fun t ↦ ⟨(τ.vec t).val, by
        have hlt := (τ.vec t).isLt; omega⟩, fun a b hab ↦ τ.mono hab⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (τ.vec ⟨k - 1, by omega⟩).isLt⟩, ?_⟩
      ext t; rfl
  have hBi_card : ∀ i ∈ Finset.Ico l q, (Bi i).card = alphabetSize l (k - 1) := by
    intro i hi
    rcases Finset.mem_Ico.mp hi with ⟨hil, hiq⟩
    rw [← card_orderedLetter l (k - 1) hl1]
    refine Finset.card_bij
      (fun σ hσ ↦ ⟨fun t : Fin (k - 1) ↦
        ⟨(σ.vec ⟨t.val, by omega⟩).val - (i + 1 - l), by
          have hmem := (Finset.mem_filter.mp hσ).2
          have hle : (σ.vec ⟨t.val, by omega⟩).val ≤ i := by
            have hle_last : (σ.vec ⟨t.val, by omega⟩).val ≤ (σ.vec ⟨k - 1, by omega⟩).val :=
              σ.mono (Fin.le_def.mpr (by dsimp; omega))
            omega
          omega⟩,
        fun a b hab ↦ by
          have hle : (σ.vec ⟨a.val, by omega⟩).val ≤ (σ.vec ⟨b.val, by omega⟩).val :=
            σ.mono (Fin.le_def.mpr (by dsimp; exact hab))
          change (σ.vec ⟨a.val, by omega⟩).val - (i + 1 - l) ≤
            (σ.vec ⟨b.val, by omega⟩).val - (i + 1 - l)
          omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      have h1 := (Finset.mem_filter.mp hσ₁).2
      have h2 := (Finset.mem_filter.mp hσ₂).2
      ext t
      by_cases ht : t.val < k - 1
      · let t' : Fin (k - 1) := ⟨t.val, ht⟩
        have h0 : (σ₁.vec ⟨0, by omega⟩).val ≥ i + 1 - l := by omega
        have h0' : (σ₂.vec ⟨0, by omega⟩).val ≥ i + 1 - l := by omega
        have ht1 : (σ₁.vec ⟨0, by omega⟩).val ≤ (σ₁.vec t).val :=
          σ₁.mono (Fin.le_def.mpr (by dsimp; exact Nat.zero_le _))
        have ht2 : (σ₂.vec ⟨0, by omega⟩).val ≤ (σ₂.vec t).val :=
          σ₂.mono (Fin.le_def.mpr (by dsimp; exact Nat.zero_le _))
        have hsub := congrArg Fin.val (congrFun (congrArg OrderedLetter.vec heq) t')
        change (σ₁.vec ⟨t'.val, by omega⟩).val - (i + 1 - l) =
          (σ₂.vec ⟨t'.val, by omega⟩).val - (i + 1 - l) at hsub
        have hteq : (⟨t'.val, by omega⟩ : Fin k) = t := Fin.ext rfl
        rw [hteq] at hsub
        omega
      · have hteq : t = ⟨k - 1, by omega⟩ := Fin.ext (by have := t.isLt; dsimp; omega)
        rw [hteq]
        exact h1.1.trans h2.1.symm
    · intro τ _
      let v : Fin k → Fin q := fun t ↦
        if h : t.val < k - 1 then ⟨(τ.vec ⟨t.val, h⟩).val + (i + 1 - l), by
          have hlt := (τ.vec ⟨t.val, h⟩).isLt; omega⟩
        else ⟨i, hiq⟩
      have hv_mono : Monotone v := fun a b hab ↦ by
        dsimp only [v]
        split_ifs with ha hb1 hb2
        · exact Fin.le_def.mpr (Nat.add_le_add_right (τ.mono hab) _)
        · have hlt := (τ.vec ⟨a.val, ha⟩).isLt
          exact Fin.le_def.mpr (by dsimp; omega)
        · exfalso; exact ha (lt_of_le_of_lt hab hb2)
        · exact le_rfl
      refine ⟨⟨v, hv_mono⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · simp [v]
      · have hk0 : 0 < k - 1 := by omega
        simp [v, hk0]
        omega
      · ext t
        dsimp [v]
        simp only [t.isLt, ↓reduceDIte]
        exact Nat.add_sub_cancel _ _
  have hcomp_eq : Finset.univ \ A = B0 ∪ (Finset.Ico l q).biUnion Bi := by
    ext σ
    simp only [A, B0, Bi, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
      not_le, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · intro hlt
      by_cases hk_lt : (σ.vec ⟨k - 1, by omega⟩).val < l
      · exact Or.inl hk_lt
      · refine Or.inr ⟨(σ.vec ⟨k - 1, by omega⟩).val, ⟨not_lt.mp hk_lt,
          (σ.vec ⟨k - 1, by omega⟩).isLt⟩, rfl, hlt⟩
    · rintro (hlt | ⟨i, _, heq, hlt⟩)
      · have hle : (σ.vec ⟨0, by omega⟩).val ≤ (σ.vec ⟨k - 1, by omega⟩).val :=
          σ.mono (Fin.le_def.mpr (by dsimp; omega))
        omega
      · exact hlt
  have hdisj : Disjoint B0 ((Finset.Ico l q).biUnion Bi) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    rcases Finset.mem_biUnion.mp h2 with ⟨i, hi, hBi⟩
    have hlt := (Finset.mem_filter.mp h1).2
    have heq := (Finset.mem_filter.mp hBi).2.1
    have hil := (Finset.mem_Ico.mp hi).1
    omega
  have hdisj_Bi : ((Finset.Ico l q) : Set ℕ).PairwiseDisjoint Bi := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    exact hij (((Finset.mem_filter.mp h1).2.1).symm.trans (Finset.mem_filter.mp h2).2.1)
  have hcard_sdiff :
      (Finset.univ \ A).card = (q - l) * alphabetSize l (k - 1) + alphabetSize l k := by
    rw [hcomp_eq, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hdisj_Bi, hB0_card]
    have hsum_Bi : ∑ i ∈ Finset.Ico l q, (Bi i).card = (q - l) * alphabetSize l (k - 1) := by
      rw [Finset.sum_congr rfl hBi_card, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    rw [hsum_Bi, add_comm]
  have hA_sub : A ⊆ Finset.univ := Finset.subset_univ A
  have hA_card :
      A.card = alphabetSize q k - ((q - l) * alphabetSize l (k - 1) + alphabetSize l k) := by
    rw [← card_orderedLetter q k (by omega), ← Finset.card_univ,
      ← Finset.card_sdiff_add_card_eq_card hA_sub, hcard_sdiff]
    omega
  have hA_ne : A.Nonempty := by
    let σ₀ : OrderedLetter q k :=
      ⟨fun t ↦ if t.val = 0 then ⟨0, by omega⟩ else ⟨q - 1, by omega⟩,
        fun a b hab ↦ by
          dsimp
          split_ifs with ha hb1 hb2
          · exact le_rfl
          · exact Fin.le_def.mpr (Nat.zero_le _)
          · exfalso; have := Fin.le_def.mp hab; omega
          · exact le_rfl⟩
    refine ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hk0 : (k - 1) ≠ 0 := by omega
    simp [σ₀, hk0, hl2]
  have hA_pos : 0 < A.card := Finset.card_pos.mpr hA_ne
  have hsub_eq :
      alphabetSize q k - ((q - l) * alphabetSize l (k - 1) + alphabetSize l k) =
        alphabetSize q k - (q - l) * alphabetSize l (k - 1) - alphabetSize l k := by
    omega
  rw [hsub_eq] at hA_card
  exact ⟨hA_card, hA_card ▸ hA_pos⟩

/-- Theorem 4.1(ii) (`eq_subupperbound3`): asymptotic upper bound on $A_{q,k}^S(n; e)$ for
$e \ge 1$ and $1 \le l \le q - 1$, where $n_0 = Q_{q,k} - (q - l) Q_{l,k-1} - Q_{l,k}$. -/
theorem maxTotalSubCodeCard_asymptotic_le {q k e l : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k)
    (he : 1 ≤ e) (hl1 : 1 ≤ l) (hl2 : l ≤ q - 1) :
    let n₀ : ℕ := alphabetSize q k - (q - l) * alphabetSize l (k - 1) - alphabetSize l k
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        (maxTotalSubCodeCard q k n e : ℝ) ≤
          ((alphabetSize q k : ℝ) ^ (n + e) * (e : ℝ) ^ e) /
            (((n₀ : ℝ) * ((q : ℝ) - 1 + (l : ℝ))) ^ e * (n : ℝ) ^ e) * (1 + δ n) := by
  classical
  dsimp only
  set n₀ : ℕ := alphabetSize q k - (q - l) * alphabetSize l (k - 1) - alphabetSize l k
  let instNE : Nonempty (OrderedLetter q k) :=
    ⟨⟨fun _ ↦ ⟨0, by omega⟩, fun _ _ _ ↦ le_rfl⟩⟩
  let A : Finset (OrderedLetter q k) := Finset.univ.filter fun σ ↦
    l ≤ (σ.vec ⟨k - 1, by omega⟩).val - (σ.vec ⟨0, by omega⟩).val
  obtain ⟨hA_card, hn₀_pos⟩ := card_spreadLetters_eq hq hk hl1 hl2
  let Q : ℝ := (alphabetSize q k : ℝ)
  have hQ_pos : 0 < Q := Nat.cast_pos.mpr (alphabetSize_pos (by omega))
  have hn₀_rpos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀_pos
  have hql_pos : (0 : ℝ) < (q : ℝ) - 1 + (l : ℝ) := by
    have : (1 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    linarith
  have hql_nat : ((q - 1 + l : ℕ) : ℝ) = (q : ℝ) - 1 + (l : ℝ) := by
    have hq1 : 1 ≤ q := by omega
    rw [Nat.cast_add, Nat.cast_sub hq1, Nat.cast_one]
  let L : ℕ → ℝ := fun n ↦
    (n : ℝ) * (n₀ : ℝ) / Q - Real.sqrt ((e : ℝ) * (n : ℝ) * Real.log n)
  let g : ℕ → ℝ := fun n ↦
    (L n - (e : ℝ)) ^ e / (e : ℝ) ^ e * ((q : ℝ) - 1 + (l : ℝ)) ^ e
  have hL_div : Filter.Tendsto (fun n : ℕ ↦ (L n - (e : ℝ)) / (n : ℝ))
      Filter.atTop (nhds ((n₀ : ℝ) / Q)) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (n₀ : ℝ) / Q -
        Real.sqrt ((e : ℝ) * (n : ℝ) * Real.log n) / (n : ℝ) - (e : ℝ) / (n : ℝ))
        Filter.atTop (nhds ((n₀ : ℝ) / Q)) := by
      have hsq := tendsto_sqrt_mul_log_div (Nat.cast_nonneg e)
      have hed : Filter.Tendsto (fun n : ℕ ↦ (e : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds.sub hsq).sub hed
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    dsimp [L]
    field_simp
  have hL_ev : ∀ᶠ n in Filter.atTop, (e : ℝ) < L n := by
    have hpos : (0 : ℝ) < (n₀ : ℝ) / Q := div_pos hn₀_rpos hQ_pos
    have hgt := (hL_div.eventually (eventually_gt_nhds hpos)).and (Filter.eventually_ge_atTop 1)
    filter_upwards [hgt] with n ⟨hn_div, hn1⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hmul : 0 < ((L n - (e : ℝ)) / (n : ℝ)) * (n : ℝ) := mul_pos hn_div hn_pos
    rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul
    linarith
  have hg_pos : ∀ᶠ n in Filter.atTop, 0 < g n := by
    filter_upwards [hL_ev] with n hnL
    dsimp [g]
    have hsub : 0 < L n - (e : ℝ) := sub_pos.mpr hnL
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
    positivity
  have hg_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ e / g n) Filter.atTop
      (nhds (Q ^ e * (e : ℝ) ^ e / ((n₀ : ℝ) * ((q : ℝ) - 1 + (l : ℝ))) ^ e)) := by
    have hdiv_lim : Filter.Tendsto
        (fun n : ℕ ↦
          (((L n - (e : ℝ)) / (n : ℝ)) ^ e / (e : ℝ) ^ e * ((q : ℝ) - 1 + (l : ℝ)) ^ e)⁻¹)
        Filter.atTop
        (nhds ((((n₀ : ℝ) / Q) ^ e / (e : ℝ) ^ e * ((q : ℝ) - 1 + (l : ℝ)) ^ e)⁻¹)) := by
      refine Filter.Tendsto.inv₀ ?_ ?_
      · exact (((hL_div.pow e).div_const ((e : ℝ) ^ e)).mul_const (((q : ℝ) - 1 + (l : ℝ)) ^ e))
      · have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
        positivity
    have heq_lim :
        ((((n₀ : ℝ) / Q) ^ e / (e : ℝ) ^ e * ((q : ℝ) - 1 + (l : ℝ)) ^ e)⁻¹) =
          Q ^ e * (e : ℝ) ^ e / ((n₀ : ℝ) * ((q : ℝ) - 1 + (l : ℝ))) ^ e := by
      rw [div_pow, mul_pow]
      field_simp [hQ_pos.ne', hn₀_rpos.ne', hql_pos.ne']
    rw [heq_lim] at hdiv_lim
    refine hdiv_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    dsimp [g]
    rw [div_pow]
    field_simp
  have hf_le : ∀ᶠ n in Filter.atTop,
      (maxTotalSubCodeCard q k n e : ℝ) ≤ Q ^ n / g n + 1 * Q ^ n / (n : ℝ) ^ (2 * e) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hL_ev, hg_pos] with n hn1 hLn hgn
    obtain ⟨C, hC, hC_card⟩ := exists_card_eq_maxTotalSubCodeCard q k n e
    let C₁ : Finset (OrderedSeq q k n) := C.filter fun c ↦
      (L n ≤ ((Finset.univ.filter fun j : Fin n ↦ c j ∈ A).card : ℝ))
    let C₂ : Finset (OrderedSeq q k n) := C \ C₁
    have hsplit : C.card = C₁.card + C₂.card := by
      have hsub : C₁ ⊆ C := Finset.filter_subset _ C
      exact (Finset.card_sdiff_add_card_eq_card hsub).symm.trans (add_comm _ _)
    have hC2_le : (C₂.card : ℝ) ≤ Q ^ n / (n : ℝ) ^ (2 * e) := by
      have hsub2 : C₂ ⊆ Finset.univ.filter fun s : Fin n → OrderedLetter q k ↦
          ((Finset.univ.filter fun j : Fin n ↦ s j ∈ A).card : ℝ) <
            (n : ℝ) * (A.card : ℝ) / (alphabetSize q k : ℝ) -
              Real.sqrt ((e : ℝ) * (n : ℝ) * Real.log n) := by
        intro c hc
        have hnot := (Finset.mem_sdiff.mp hc).2
        simp only [C₁, Finset.mem_filter, (Finset.mem_sdiff.mp hc).1, true_and, not_le] at hnot
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hA_card]
        exact hnot
      have hhoeff := card_count_lt_le_hoeffding (α := OrderedLetter q k) hn1 e A
      rw [card_orderedLetter q k (by omega)] at hhoeff
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub2)).trans hhoeff
    have hC1_le : (C₁.card : ℝ) ≤ Q ^ n / g n := by
      have hC1_code : IsTotalSubCECC e C₁ := fun c₁ hc₁ c₂ hc₂ y hy₁ hy₂ ↦
        hC c₁ (Finset.filter_subset _ C hc₁) c₂ (Finset.filter_subset _ C hc₂) y hy₁ hy₂
      have hball_ge : ∀ c ∈ C₁, g n ≤ ((totalSubBall e c).card : ℝ) := by
        intro c hc
        have hcL : L n ≤ ((Finset.univ.filter fun j : Fin n ↦ c j ∈ A).card : ℝ) :=
          (Finset.mem_filter.mp hc).2
        have hceil_le : Nat.ceil (L n) ≤
            (Finset.univ.filter fun j : Fin n ↦ c j ∈ A).card :=
          Nat.ceil_le.mpr hcL
        have hfilter_eq : (Finset.univ.filter fun j : Fin n ↦ c j ∈ A) =
            Finset.univ.filter fun j : Fin n ↦
              l ≤ ((c j).vec ⟨k - 1, by omega⟩).val - ((c j).vec ⟨0, by omega⟩).val := by
          ext j
          simp [A]
        rw [hfilter_eq] at hceil_le
        have hball := card_totalSubBall_ge hq hk he hceil_le
        have he_le_ceil : e ≤ Nat.ceil (L n) := Nat.le_of_lt (Nat.lt_ceil.mpr hLn)
        have hch := choose_ge_sub_pow_div_pow he_le_ceil
        have hsub_le : L n - (e : ℝ) ≤ (Nat.ceil (L n) : ℝ) - (e : ℝ) :=
          sub_le_sub_right (Nat.le_ceil _) _
        have hpow_le : (L n - (e : ℝ)) ^ e ≤ ((Nat.ceil (L n) : ℝ) - (e : ℝ)) ^ e :=
          pow_le_pow_left₀ (sub_nonneg.mpr hLn.le) hsub_le e
        have he_pos : (0 : ℝ) < (e : ℝ) ^ e := pow_pos (Nat.cast_pos.mpr he) e
        have hdiv_le : (L n - (e : ℝ)) ^ e / (e : ℝ) ^ e ≤
            ((Nat.ceil (L n)).choose e : ℝ) :=
          (div_le_div_of_nonneg_right hpow_le he_pos.le).trans hch
        have hball_r :
            (((Nat.ceil (L n)).choose e * (q - 1 + l) ^ e : ℕ) : ℝ) ≤
              ((totalSubBall e c).card : ℝ) := by
          exact_mod_cast (Nat.le_add_right _ 1).trans hball
        calc g n = (L n - (e : ℝ)) ^ e / (e : ℝ) ^ e * ((q : ℝ) - 1 + (l : ℝ)) ^ e := rfl
          _ ≤ ((Nat.ceil (L n)).choose e : ℝ) * ((q : ℝ) - 1 + (l : ℝ)) ^ e :=
              mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg hql_pos.le e)
          _ = (((Nat.ceil (L n)).choose e * (q - 1 + l) ^ e : ℕ) : ℝ) := by
              rw [Nat.cast_mul, Nat.cast_pow, hql_nat]
          _ ≤ ((totalSubBall e c).card : ℝ) := hball_r
      have hpack : (C₁.card : ℝ) * g n ≤ Q ^ n := by
        have hsum_balls : ∑ c ∈ C₁, (totalSubBall e c).card =
            (C₁.biUnion (totalSubBall e)).card :=
          (Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ hne ↦
            pairwiseDisjoint_totalSubBall hC1_code hc₁ hc₂ hne)).symm
        have hsum_r : ∑ _c ∈ C₁, g n ≤ (C₁.biUnion (totalSubBall e)).card := by
          calc ∑ _c ∈ C₁, g n
              ≤ ∑ c ∈ C₁, ((totalSubBall e c).card : ℝ) :=
                Finset.sum_le_sum fun c hc ↦ hball_ge c hc
            _ = ((∑ c ∈ C₁, (totalSubBall e c).card : ℕ) : ℝ) := by push_cast; rfl
            _ = ((C₁.biUnion (totalSubBall e)).card : ℝ) := by rw [hsum_balls]
        have huniv : ((C₁.biUnion (totalSubBall e)).card : ℝ) ≤ Q ^ n := by
          have hcard_le := Finset.card_le_univ (C₁.biUnion (totalSubBall e))
          rw [card_orderedSeq_eq (by omega : 1 ≤ q)] at hcard_le
          simpa [Q] using (show ((C₁.biUnion (totalSubBall e)).card : ℝ) ≤
            (alphabetSize q k : ℝ) ^ n by exact_mod_cast hcard_le)
        simpa [Finset.sum_const, nsmul_eq_mul] using hsum_r.trans huniv
      exact (le_div_iff₀ hgn).mpr hpack
    rw [← hC_card, hsplit, Nat.cast_add, one_mul]
    exact add_le_add hC1_le hC2_le
  exact asymptotic_packing_of_tendsto hQ_pos (pow_pos (Nat.cast_pos.mpr he) e)
    (pow_pos (mul_pos hn₀_rpos hql_pos) e) he hg_pos hg_lim hf_le

end Theorem41

end Papers.arxiv_2602_16406
