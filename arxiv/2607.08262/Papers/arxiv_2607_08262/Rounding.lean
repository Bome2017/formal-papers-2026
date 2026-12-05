module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Coester, Alex Turoczy,
   "Primal-Dual Online Algorithms for the Parking Permit Problem", arXiv:2607.08262,
   https://arxiv.org/abs/2607.08262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2607_08262.FractionalAlgorithm

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Online Randomized Rounding and Randomized Upper Bound for the Parking Permit Problem

This module formalizes Algorithm 3 (`alg:reduction`), Lemma 4 (`lem:randomization`), Lemma
`lem:randomizedupperbound`, and Theorem 2 (`thm:randomized`) from Coester and Turoczy's
*Primal-Dual Online Algorithms for the Parking Permit Problem* (`arXiv:2607.08262`).

## Main definitions

* `Papers.arxiv_2607_08262.normalizeFracAlg`: online water-filling normalization converting any
  monotone `FracOnlineAlg` into one that only increases current-day variables, purchases zero on
  dry days, covers every rainy day by total mass exactly `1`, and incurs no greater cost.
* `Papers.arxiv_2607_08262.randomizedRoundingAlg`: Algorithm 3 (`alg:reduction`), converting any
  online fractional algorithm into a randomized online integral algorithm `RandOnlineAlg`.
* `Papers.arxiv_2607_08262.randPrimalDualAlg`: the randomized primal-dual algorithm obtained by
  applying Algorithm 3 to Algorithm 2 (`fracPrimalDualAlg`).

## Main results

* `Papers.arxiv_2607_08262.expectedCost_randomizedRoundingAlg_le`: Lemma 4 (`lem:randomization`),
  showing `𝔼[alg(σ)] ≤ alg_frac(σ)` on every input sequence `σ`.
* `Papers.arxiv_2607_08262.randPrimalDualAlg_isCompetitive`: non-asymptotic competitiveness of
  the randomized primal-dual algorithm (`fracCompetitiveBound K` for `K ≥ 2`).
* `Papers.arxiv_2607_08262.isRandCompetitive_upper_bound`: Lemma `lem:randomizedupperbound` and
  Theorem 2 (`thm:randomized`), establishing randomized competitiveness
  `ln K + ln ln K + O(1)` (and specifically `ln K + ln ln K + 2 + o(1)`).
-/

public section

namespace Papers.arxiv_2607_08262

open scoped BigOperators ENNReal
open Filter Topology

/-! ### Part 1: Online Water-Filling Normalization (Assumptions 1 and 2 of Lemma 4) -/

private theorem getElem_append_singleton_last_r {α : Type*} (l : List α) (a : α) (i : ℕ)
    (hi : i = l.length) (h : i < (l ++ [a]).length) : (l ++ [a])[i]'h = a := by
  subst hi
  simp

private theorem sum_fin_snoc {α : Type*} [AddCommMonoid α] {σ : List Bool} {b : Bool}
    (f : Fin (σ ++ [b]).length → α) :
    (∑ s : Fin (σ ++ [b]).length, f s) =
      (∑ s : Fin σ.length, f ⟨s.val, by rw [List.length_append]; have := s.isLt; omega⟩) +
      f ⟨σ.length, by simp⟩ := by
  have hlen' : (σ ++ [b]).length = σ.length + 1 := by simp
  have h1 := Fintype.sum_equiv (finCongr hlen') f
    (fun s : Fin (σ.length + 1) => f ⟨s.val, by rw [hlen']; exact s.isLt⟩) (fun _ => rfl)
  rw [h1, Fin.sum_univ_castSucc]
  rfl

private theorem sum_alg_sol_congr {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    {σ₁ σ₂ : List Bool} (h : σ₁ = σ₂) (k : Fin K) :
    (∑ s : Fin σ₁.length, alg.sol σ₁ s k) = ∑ s : Fin σ₂.length, alg.sol σ₂ s k := by
  subst h; rfl

private theorem alg_sol_congr {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    {σ₁ σ₂ : List Bool} (h : σ₁ = σ₂) (i : ℕ) (h₁ : i < σ₁.length) (h₂ : i < σ₂.length)
    (k : Fin K) : alg.sol σ₁ ⟨i, h₁⟩ k = alg.sol σ₂ ⟨i, h₂⟩ k := by
  subst h; rfl

private def prevCovList {K : ℕ} (spec : PermitSpec K) (xs : List (Fin K → ℝ)) (k : Fin K) : ℝ :=
  ∑ s : Fin xs.length, if xs.length < s.val + spec.duration k then xs[s] k else 0

private structure NormState (K : ℕ) where
  pref : List Bool
  xs : List (Fin K → ℝ)

private noncomputable def normStep {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    (st : NormState K) (b : Bool) : NormState K :=
  let pref' := st.pref ++ [b]
  let bank : Fin K → ℝ := fun k =>
    (∑ s : Fin pref'.length, alg.sol pref' s k) - ∑ s : Fin st.xs.length, st.xs[s] k
  let prevSum : ℝ := ∑ k : Fin K, prevCovList spec st.xs k
  let B : ℝ := ∑ k : Fin K, bank k
  let xNew : Fin K → ℝ := fun k =>
    if b = true ∧ 0 < B then ((1 - prevSum) / B) * bank k else 0
  ⟨pref', st.xs ++ [xNew]⟩

private noncomputable def normRun {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec) :
    List Bool → NormState K :=
  List.foldl (normStep alg) ⟨[], []⟩

private theorem normRun_nil {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec) :
    normRun alg [] = ⟨[], []⟩ := rfl

private theorem normRun_snoc {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    (σ : List Bool) (b : Bool) :
    normRun alg (σ ++ [b]) = normStep alg (normRun alg σ) b := by
  simp [normRun, List.foldl_append]

private theorem normRun_pref_and_len {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    (σ : List Bool) :
    (normRun alg σ).pref = σ ∧ (normRun alg σ).xs.length = σ.length := by
  induction σ using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton σ b ih =>
    rw [normRun_snoc]
    dsimp only [normStep]
    exact ⟨by simp [ih.1], by simp [ih.2]⟩

private theorem normRun_xs_take {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    (σ₁ σ₂ : List Bool) :
    ((normRun alg (σ₁ ++ σ₂)).xs).take σ₁.length = (normRun alg σ₁).xs := by
  induction σ₂ using List.reverseRecOn with
  | nil =>
    simp [(normRun_pref_and_len alg σ₁).2]
  | append_singleton σ₂ b ih =>
    rw [← List.append_assoc, normRun_snoc]
    dsimp only [normStep]
    have hle : σ₁.length ≤ (normRun alg (σ₁ ++ σ₂)).xs.length := by
      rw [(normRun_pref_and_len alg (σ₁ ++ σ₂)).2, List.length_append]
      omega
    rw [List.take_append_of_le_length hle, ih]

private theorem normRun_prefix_xs {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    (σ₁ σ₂ : List Bool) (i : ℕ) (hi : i < σ₁.length) :
    (normRun alg (σ₁ ++ σ₂)).xs[i]'(by
      rw [(normRun_pref_and_len alg (σ₁ ++ σ₂)).2, List.length_append]; omega) =
    (normRun alg σ₁).xs[i]'(by rw [(normRun_pref_and_len alg σ₁).2]; exact hi) := by
  have htake := normRun_xs_take alg σ₁ σ₂
  have hi' : i < ((normRun alg (σ₁ ++ σ₂)).xs.take σ₁.length).length := by
    rw [htake, (normRun_pref_and_len alg σ₁).2]; exact hi
  have h1 : ((normRun alg (σ₁ ++ σ₂)).xs.take σ₁.length)[i]'hi' =
      (normRun alg (σ₁ ++ σ₂)).xs[i]'(by
        rw [(normRun_pref_and_len alg (σ₁ ++ σ₂)).2, List.length_append]; omega) :=
    List.getElem_take
  rw [← h1]
  congr 1

private structure NormInv {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    (σ : List Bool) : Prop where
  xs_nonneg : ∀ (t : Fin σ.length) (k : Fin K),
    0 ≤ ((normRun alg σ).xs[t.val]'(by rw [(normRun_pref_and_len alg σ).2]; exact t.isLt)) k
  dry_zero : ∀ t : Fin σ.length, σ[t] = false → ∀ k : Fin K,
    ((normRun alg σ).xs[t.val]'(by rw [(normRun_pref_and_len alg σ).2]; exact t.isLt)) k = 0
  rainy_exact : ∀ t : Fin σ.length, σ[t] = true →
    dayCoverage spec (fun s => (normRun alg σ).xs[s.val]'(by
      rw [(normRun_pref_and_len alg σ).2]; exact s.isLt)) t = 1
  day_cov_le_one : ∀ t : Fin σ.length,
    dayCoverage spec (fun s => (normRun alg σ).xs[s.val]'(by
      rw [(normRun_pref_and_len alg σ).2]; exact s.isLt)) t ≤ 1
  prefix_dom : ∀ (p : ℕ) (hp : p ≤ σ.length) (k : Fin K),
    (∑ s : Fin p, ((normRun alg σ).xs[s.val]'(by
      rw [(normRun_pref_and_len alg σ).2]; have := s.isLt; omega)) k) ≤
      ∑ s : Fin (σ.take p).length, alg.sol (σ.take p) s k

private theorem norm_prevCov_sum_le_one {K : ℕ} {spec : PermitSpec K} {alg : FracOnlineAlg spec}
    {σ : List Bool} (hinv : NormInv alg σ) :
    ∑ k : Fin K, prevCovList spec (normRun alg σ).xs k ≤ 1 := by
  have hxlen : (normRun alg σ).xs.length = σ.length := (normRun_pref_and_len alg σ).2
  by_cases h0 : σ.length = 0
  · have hzero : ∀ k : Fin K, prevCovList spec (normRun alg σ).xs k = 0 := fun k => by
      unfold prevCovList
      refine Finset.sum_eq_zero fun s _ => ?_
      have := s.isLt; omega
    simp [hzero]
  · let tLast : Fin σ.length := ⟨σ.length - 1, by omega⟩
    calc
      ∑ k : Fin K, prevCovList spec (normRun alg σ).xs k
        ≤ dayCoverage spec (fun s => (normRun alg σ).xs[s.val]'(by
            rw [hxlen]; exact s.isLt)) tLast := by
          rw [dayCoverage_eq]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [permitCoverage_eq]
          unfold prevCovList
          have hreidx :
              (∑ s : Fin (normRun alg σ).xs.length,
                  if (normRun alg σ).xs.length < s.val + spec.duration k then
                    (normRun alg σ).xs[s] k
                  else 0) =
                ∑ s : Fin σ.length,
                  if σ.length < s.val + spec.duration k then
                    ((normRun alg σ).xs[s.val]'(by rw [hxlen]; exact s.isLt)) k
                  else 0 :=
            Fintype.sum_equiv (finCongr hxlen) _ _ fun s => by
              simp only [finCongr_apply, Fin.val_cast, hxlen]
              rfl
          rw [hreidx]
          refine Finset.sum_le_sum fun s _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            rw [covers_iff]
            dsimp only [tLast]
            have := s.isLt; omega
          · exact hinv.xs_nonneg s k
          · exact le_rfl
      _ ≤ 1 := hinv.day_cov_le_one tLast

private theorem normRun_inv {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    (σ : List Bool) : NormInv alg σ := by
  induction σ using List.reverseRecOn with
  | nil =>
    refine
      { xs_nonneg := fun t => Fin.elim0 t
        dry_zero := fun t => Fin.elim0 t
        rainy_exact := fun t => Fin.elim0 t
        day_cov_le_one := fun t => Fin.elim0 t
        prefix_dom := fun p hp k => by
          have hp0 : p = 0 := by simp at hp; omega
          subst hp0
          simp only [Finset.univ_eq_empty, Finset.sum_empty]
          exact Finset.sum_nonneg fun s _ => Fin.elim0 s }
  | append_singleton σ b ih =>
    set st := normRun alg σ
    have hpref : st.pref = σ := (normRun_pref_and_len alg σ).1
    have hxlen : st.xs.length = σ.length := (normRun_pref_and_len alg σ).2
    have hfeas' := (isFracFeasible_iff spec (σ ++ [b]) (alg.sol (σ ++ [b]))).mp
      (alg.feasible (σ ++ [b]))
    set pref' := st.pref ++ [b]
    have hpref'_eq : pref' = σ ++ [b] := by simp [pref', hpref]
    set bank : Fin K → ℝ := fun k =>
      (∑ s : Fin pref'.length, alg.sol pref' s k) - ∑ s : Fin st.xs.length, st.xs[s] k
    set prevSum : ℝ := ∑ k : Fin K, prevCovList spec st.xs k
    set B : ℝ := ∑ k : Fin K, bank k
    set xNew : Fin K → ℝ := fun k =>
      if b = true ∧ 0 < B then ((1 - prevSum) / B) * bank k else 0
    have hrun' : normRun alg (σ ++ [b]) = ⟨pref', st.xs ++ [xNew]⟩ := by
      rw [normRun_snoc]; rfl
    have hxlen' : (st.xs ++ [xNew]).length = (σ ++ [b]).length := by simp [hxlen]
    have hprevSum_le : prevSum ≤ 1 := norm_prevCov_sum_le_one ih
    -- Prefix domination on `σ` transferred to `σ ++ [b]`
    have hmono_pref : ∀ (p : ℕ) (hp : p ≤ σ.length) (k : Fin K),
        (∑ s : Fin (σ.take p).length, alg.sol (σ.take p) s k) ≤
          ∑ s : Fin p, alg.sol (σ ++ [b])
            ⟨s.val, by rw [List.length_append]; have := s.isLt; omega⟩ k := by
      intro p hp k
      have hplen : (σ.take p).length = p := List.length_take_of_le hp
      have heq_app : σ.take p ++ (σ.drop p ++ [b]) = σ ++ [b] := by
        rw [← List.append_assoc, List.take_append_drop]
      have h1 :
          (∑ s : Fin (σ.take p).length, alg.sol (σ.take p) s k) ≤
            ∑ s : Fin (σ.take p).length,
              alg.sol (σ.take p ++ (σ.drop p ++ [b]))
                ⟨s.val, by rw [List.length_append]; omega⟩ k :=
        Finset.sum_le_sum fun s _ => alg.monotone (σ.take p) (σ.drop p ++ [b]) s k
      have h2 :
          (∑ s : Fin (σ.take p).length,
              alg.sol (σ.take p ++ (σ.drop p ++ [b]))
                ⟨s.val, by rw [List.length_append]; omega⟩ k) =
            ∑ s : Fin p,
              alg.sol (σ ++ [b]) ⟨s.val, by rw [List.length_append]; have := s.isLt; omega⟩ k :=
        Fintype.sum_equiv (finCongr hplen) _ _ fun s =>
          alg_sol_congr alg heq_app s.val _ _ k
      exact h1.trans_eq h2
    -- `bank k` rewritten with `σ ++ [b]`
    have hbank_eq : ∀ k : Fin K, bank k =
        (∑ s : Fin (σ ++ [b]).length, alg.sol (σ ++ [b]) s k) -
          ∑ s : Fin σ.length, (st.xs[s.val]'(by rw [hxlen]; exact s.isLt)) k := by
      intro k
      dsimp only [bank]
      congr 1
      · exact sum_alg_sol_congr alg hpref'_eq k
      · exact Fintype.sum_equiv (finCongr hxlen) _ _ fun _ => rfl
    have hbank_nonneg : ∀ k : Fin K, 0 ≤ bank k := by
      intro k
      rw [hbank_eq k]
      have hdom := ih.prefix_dom σ.length le_rfl k
      have hmon := hmono_pref σ.length le_rfl k
      have hsplit := sum_fin_snoc (fun s : Fin (σ ++ [b]).length => alg.sol (σ ++ [b]) s k)
      have hlast_nn : 0 ≤ alg.sol (σ ++ [b]) ⟨σ.length, by simp⟩ k :=
        hfeas'.1 ⟨σ.length, by simp⟩ k
      linarith
    -- Key water-filling inequality: `prevCovList k + bank k ≥ permitCoverage (alg.sol ...) k last`
    have hcov_plus_bank : ∀ k : Fin K,
        permitCoverage spec (alg.sol (σ ++ [b])) k ⟨σ.length, by simp⟩ ≤
          prevCovList spec st.xs k + bank k := by
      intro k
      rw [hbank_eq k, permitCoverage_eq]
      set p : ℕ := σ.length + 1 - spec.duration k
      have hp_le : p ≤ σ.length := by have := spec.duration_pos k; omega
      have hprev_diff :
          (∑ s : Fin σ.length, (st.xs[s.val]'(by rw [hxlen]; exact s.isLt)) k) -
            prevCovList spec st.xs k =
          ∑ s : Fin p, (st.xs[s.val]'(by rw [hxlen]; have := s.isLt; omega)) k := by
        have hreidx : prevCovList spec st.xs k =
            ∑ s : Fin σ.length,
              if σ.length < s.val + spec.duration k then
                (st.xs[s.val]'(by rw [hxlen]; exact s.isLt)) k
              else 0 := by
          unfold prevCovList
          exact Fintype.sum_equiv (finCongr hxlen) _ _ fun s => by
            simp only [finCongr_apply, Fin.val_cast, hxlen]; rfl
        rw [hreidx, ← Finset.sum_sub_distrib]
        have hterm :
            (∑ s : Fin σ.length,
                ((st.xs[s.val]'(by rw [hxlen]; exact s.isLt)) k -
                  if σ.length < s.val + spec.duration k then
                    (st.xs[s.val]'(by rw [hxlen]; exact s.isLt)) k
                  else 0)) =
              ∑ s : Fin σ.length,
                if s.val < p then (st.xs[s.val]'(by rw [hxlen]; exact s.isLt)) k else 0 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hiff : s.val < p ↔ ¬ σ.length < s.val + spec.duration k := by
            have := spec.duration_pos k; omega
          by_cases h : s.val < p
          · have hn : ¬ σ.length < s.val + spec.duration k := hiff.mp h
            simp [h, hn]
          · have hy : σ.length < s.val + spec.duration k := not_not.mp (mt hiff.mpr h)
            simp [h, hy]
        rw [hterm]
        let f : Fin p → Fin σ.length := fun s => ⟨s.val, by have := s.isLt; omega⟩
        have hinj : Function.Injective f := fun a b hab => Fin.ext (by
          have := congr_arg Fin.val hab; dsimp only [f] at this; exact this)
        have himg : Finset.univ.image f =
            Finset.univ.filter (fun s : Fin σ.length => s.val < p) := by
          ext s
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨a, rfl⟩; exact a.isLt
          · intro hs; exact ⟨⟨s.val, hs⟩, rfl⟩
        rw [← Finset.sum_filter, ← himg,
          Finset.sum_image (f := fun s : Fin σ.length =>
            (st.xs[s.val]'(by rw [hxlen]; exact s.isLt)) k)
            (g := f) (fun a _ b _ hab => hinj hab)]
      have horig_diff :
          (∑ s : Fin (σ ++ [b]).length, alg.sol (σ ++ [b]) s k) -
            (∑ s : Fin (σ ++ [b]).length,
              if covers spec k s.val σ.length then alg.sol (σ ++ [b]) s k else 0) =
          ∑ s : Fin p,
            alg.sol (σ ++ [b]) ⟨s.val, by rw [List.length_append]; have := s.isLt; omega⟩ k := by
        rw [← Finset.sum_sub_distrib]
        have hterm :
            (∑ s : Fin (σ ++ [b]).length,
                (alg.sol (σ ++ [b]) s k -
                  if covers spec k s.val σ.length then alg.sol (σ ++ [b]) s k else 0)) =
              ∑ s : Fin (σ ++ [b]).length,
                if s.val < p then alg.sol (σ ++ [b]) s k else 0 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hs_le : s.val ≤ σ.length := by have := s.isLt; simp at this; omega
          have hiff : s.val < p ↔ ¬ covers spec k s.val σ.length := by
            rw [covers_iff]; have := spec.duration_pos k; omega
          by_cases h : s.val < p
          · have hn : ¬ covers spec k s.val σ.length := hiff.mp h
            simp [h, hn]
          · have hy : covers spec k s.val σ.length := not_not.mp (mt hiff.mpr h)
            simp [h, hy]
        rw [hterm]
        let f : Fin p → Fin (σ ++ [b]).length :=
          fun s => ⟨s.val, by rw [List.length_append]; have := s.isLt; omega⟩
        have hinj : Function.Injective f := fun a b hab => Fin.ext (by
          have := congr_arg Fin.val hab; dsimp only [f] at this; exact this)
        have himg : Finset.univ.image f =
            Finset.univ.filter (fun s : Fin (σ ++ [b]).length => s.val < p) := by
          ext s
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨a, rfl⟩; exact a.isLt
          · intro hs; exact ⟨⟨s.val, hs⟩, rfl⟩
        rw [← Finset.sum_filter, ← himg,
          Finset.sum_image (f := fun s : Fin (σ ++ [b]).length => alg.sol (σ ++ [b]) s k)
            (g := f) (fun a _ b _ hab => hinj hab)]
      have hdom_p := (ih.prefix_dom p hp_le k).trans (hmono_pref p hp_le k)
      linarith
    have hneed_le_B : b = true → 1 - prevSum ≤ B := by
      intro hb
      have hcov1 : 1 ≤ dayCoverage spec (alg.sol (σ ++ [b])) ⟨σ.length, by simp⟩ := by
        have h2 := hfeas'.2 ⟨σ.length, by simp⟩
        have hget : (σ ++ [b])[σ.length]'(by simp) = true := by simp [hb]
        simpa [hget, rainVal_true] using h2
      have hsum_le : dayCoverage spec (alg.sol (σ ++ [b])) ⟨σ.length, by simp⟩ ≤ prevSum + B := by
        rw [dayCoverage_eq]
        dsimp only [prevSum, B]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ => hcov_plus_bank k
      linarith
    have hxNew_nonneg : ∀ k : Fin K, 0 ≤ xNew k := by
      intro k
      dsimp only [xNew]
      split_ifs with h
      · exact mul_nonneg (div_nonneg (by linarith) (le_of_lt h.2)) (hbank_nonneg k)
      · exact le_rfl
    have hxNew_le_bank : ∀ k : Fin K, xNew k ≤ bank k := by
      intro k
      dsimp only [xNew]
      split_ifs with h
      · have hle : 1 - prevSum ≤ B := hneed_le_B h.1
        have hdiv_le : (1 - prevSum) / B ≤ 1 := (div_le_one h.2).mpr hle
        nlinarith [hbank_nonneg k]
      · exact hbank_nonneg k
    have hxNew_sum_true : b = true → ∑ k : Fin K, xNew k = 1 - prevSum := by
      intro hb
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun k _ => hbank_nonneg k
      by_cases hB : 0 < B
      · have hcond : b = true ∧ 0 < B := ⟨hb, hB⟩
        calc
          ∑ k : Fin K, xNew k
            = ∑ k : Fin K, ((1 - prevSum) / B) * bank k := by
                refine Finset.sum_congr rfl fun k _ => ?_
                dsimp only [xNew]
                simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
          _ = ((1 - prevSum) / B) * B := by rw [← Finset.mul_sum]
          _ = 1 - prevSum := div_mul_cancel₀ _ (ne_of_gt hB)
      · have hB0 : B = 0 := le_antisymm (not_lt.mp hB) hB_nn
        have hneed0 : 1 - prevSum = 0 := le_antisymm (by linarith [hneed_le_B hb]) (by linarith)
        have hzero : ∀ k : Fin K, xNew k = 0 := fun k => by
          dsimp only [xNew]; simp [hB]
        simp [hzero, hneed0]
    have hdayCov_old : ∀ (t : Fin (σ ++ [b]).length) (ht : t.val < σ.length),
        dayCoverage spec (fun s => (st.xs ++ [xNew])[s.val]'(by rw [hxlen']; exact s.isLt)) t =
          dayCoverage spec (fun s => st.xs[s.val]'(by rw [hxlen]; exact s.isLt)) ⟨t.val, ht⟩ := by
      intro t ht
      rw [dayCoverage_eq, dayCoverage_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [permitCoverage_eq, permitCoverage_eq, sum_fin_snoc]
      have hnot : ¬ covers spec k σ.length t.val := fun hc => by have := covers_le hc; omega
      simp only [hnot, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hlt : s.val < st.xs.length := by rw [hxlen]; exact s.isLt
      simp only [List.getElem_append_left hlt]
    have hdayCov_last : ∀ (t : Fin (σ ++ [b]).length), t.val = σ.length →
        dayCoverage spec (fun s => (st.xs ++ [xNew])[s.val]'(by rw [hxlen']; exact s.isLt)) t =
          prevSum + ∑ k : Fin K, xNew k := by
      intro t hteq
      rw [dayCoverage_eq]
      dsimp only [prevSum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [permitCoverage_eq, sum_fin_snoc]
      congr 1
      · unfold prevCovList
        symm
        refine Fintype.sum_equiv (finCongr hxlen) _ _ fun s => ?_
        have hlt : s.val < st.xs.length := s.isLt
        have hiff : st.xs.length < s.val + spec.duration k ↔ covers spec k s.val t.val := by
          rw [covers_iff]; omega
        simp only [finCongr_apply, Fin.val_cast, hiff]
        have hlt' : ((finCongr hxlen) s).val < st.xs.length := hlt
        rw [List.getElem_append_left hlt']
        rfl
      · have hcov_self : covers spec k σ.length t.val := by
          rw [hteq]; exact covers_self spec k σ.length
        simp only [hcov_self, ↓reduceIte,
          getElem_append_singleton_last_r st.xs xNew σ.length hxlen.symm]
    refine
      { xs_nonneg := ?_
        dry_zero := ?_
        rainy_exact := ?_
        day_cov_le_one := ?_
        prefix_dom := ?_ }
    · intro t k
      have hget : ((normRun alg (σ ++ [b])).xs[t.val]'(by
          rw [(normRun_pref_and_len alg (σ ++ [b])).2]; exact t.isLt)) =
          (st.xs ++ [xNew])[t.val]'(by rw [hxlen']; exact t.isLt) := by
        simp only [hrun']
      rw [hget]
      by_cases ht : t.val < σ.length
      · have hlt : t.val < st.xs.length := by omega
        simp only [List.getElem_append_left hlt]
        exact ih.xs_nonneg ⟨t.val, ht⟩ k
      · have hteq : t.val = σ.length := by have := t.isLt; simp at this; omega
        rw [getElem_append_singleton_last_r st.xs xNew t.val (by omega)]
        exact hxNew_nonneg k
    · intro t hdry k
      have hget : ((normRun alg (σ ++ [b])).xs[t.val]'(by
          rw [(normRun_pref_and_len alg (σ ++ [b])).2]; exact t.isLt)) =
          (st.xs ++ [xNew])[t.val]'(by rw [hxlen']; exact t.isLt) := by
        simp only [hrun']
      rw [hget]
      by_cases ht : t.val < σ.length
      · have hlt : t.val < st.xs.length := by omega
        have hdry' : σ[t.val]'ht = false := by
          simpa [List.getElem_append_left ht] using hdry
        simp only [List.getElem_append_left hlt]
        exact ih.dry_zero ⟨t.val, ht⟩ hdry' k
      · have hteq : t.val = σ.length := by have := t.isLt; simp at this; omega
        have hb : b = false := by
          have hgetb := getElem_append_singleton_last_r σ b t.val hteq t.isLt
          have hdry' : (σ ++ [b])[t.val] = false := hdry
          rw [hgetb] at hdry'
          exact hdry'
        rw [getElem_append_singleton_last_r st.xs xNew t.val (by omega)]
        dsimp only [xNew]; simp [hb]
    · intro t hrain
      simp only [hrun']
      by_cases ht : t.val < σ.length
      · rw [hdayCov_old t ht]
        have hrain' : σ[t.val]'ht = true := by
          simpa [List.getElem_append_left ht] using hrain
        exact ih.rainy_exact ⟨t.val, ht⟩ hrain'
      · have hteq : t.val = σ.length := by have := t.isLt; simp at this; omega
        have hb : b = true := by
          have hget := getElem_append_singleton_last_r σ b t.val hteq t.isLt
          have hrain' : (σ ++ [b])[t.val] = true := hrain
          rw [hget] at hrain'
          exact hrain'
        rw [hdayCov_last t hteq, hxNew_sum_true hb]
        ring
    · intro t
      simp only [hrun']
      by_cases ht : t.val < σ.length
      · rw [hdayCov_old t ht]
        exact ih.day_cov_le_one ⟨t.val, ht⟩
      · have hteq : t.val = σ.length := by have := t.isLt; simp at this; omega
        rw [hdayCov_last t hteq]
        cases hb : b
        · have hzero : ∀ k : Fin K, xNew k = 0 := fun k => by dsimp only [xNew]; simp [hb]
          simp [hzero, hprevSum_le]
        · rw [hxNew_sum_true hb]; linarith
    · intro p hp k
      have hlhs_rw :
          (∑ s : Fin p, ((normRun alg (σ ++ [b])).xs[s.val]'(by
            rw [(normRun_pref_and_len alg (σ ++ [b])).2]; have := s.isLt; omega)) k) =
          ∑ s : Fin p, ((st.xs ++ [xNew])[s.val]'(by
            rw [hxlen']; have := s.isLt; omega)) k := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have hxs_eq : (normRun alg (σ ++ [b])).xs = st.xs ++ [xNew] := congr_arg NormState.xs hrun'
        exact congr_fun (by simp only [hxs_eq]) k
      rw [hlhs_rw]
      by_cases hp' : p ≤ σ.length
      · have hlhs :
            (∑ s : Fin p, ((st.xs ++ [xNew])[s.val]'(by
              rw [hxlen']; have := s.isLt; omega)) k) =
              ∑ s : Fin p, (st.xs[s.val]'(by rw [hxlen]; have := s.isLt; omega)) k := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hlt : s.val < st.xs.length := by have := s.isLt; omega
          simp only [List.getElem_append_left hlt]
        rw [hlhs, sum_alg_sol_congr alg (List.take_append_of_le_length hp') k]
        exact ih.prefix_dom p hp' k
      · have hpeq : p = (σ ++ [b]).length := by
          simp only [List.length_append, List.length_singleton] at hp ⊢; omega
        subst hpeq
        rw [sum_alg_sol_congr alg List.take_length k]
        have hlhs :
            (∑ s : Fin (σ ++ [b]).length, ((st.xs ++ [xNew])[s.val]'(by
              rw [hxlen']; exact s.isLt)) k) =
              (∑ s : Fin σ.length, (st.xs[s.val]'(by rw [hxlen]; exact s.isLt)) k) + xNew k := by
          rw [sum_fin_snoc]
          congr 1
          · refine Finset.sum_congr rfl fun s _ => ?_
            have hlt : s.val < st.xs.length := by rw [hxlen]; exact s.isLt
            simp only [List.getElem_append_left hlt]
          · simp only [getElem_append_singleton_last_r st.xs xNew σ.length hxlen.symm]
        rw [hlhs]
        have hle := hxNew_le_bank k
        rw [hbank_eq k] at hle
        linarith

/-- Online water-filling normalization of any fractional online algorithm `alg : FracOnlineAlg spec`
(Assumptions (1) and (2) in Lemma 4 / `lem:randomization`): produces an online fractional algorithm
that never modifies past days, sets `x_{k,t} = 0` on dry days, achieves total coverage exactly `1`
on every rainy day, and never exceeds the cost of `alg`. -/
noncomputable def normalizeFracAlg {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec) :
    FracOnlineAlg spec where
  sol σ t := (normRun alg σ).xs[t.val]'(by rw [(normRun_pref_and_len alg σ).2]; exact t.isLt)
  feasible σ := by
    have hinv := normRun_inv alg σ
    rw [isFracFeasible_iff]
    refine ⟨hinv.xs_nonneg, fun t => ?_⟩
    cases hσ : σ[t]
    · simp only [rainVal_false]
      exact dayCoverage_nonneg spec hinv.xs_nonneg t
    · simp only [rainVal_true]
      exact le_of_eq (hinv.rainy_exact t hσ).symm
  monotone σ₁ σ₂ t k := by
    have hpref := normRun_prefix_xs alg σ₁ σ₂ t.val t.isLt
    exact le_of_eq (congr_fun hpref k).symm

/-- The normalized fractional algorithm satisfies Assumptions (1) and (2) of Lemma 4 and has cost at
most `alg.cost σ` on every sequence `σ`. -/
theorem normalizeFracAlg_properties {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    (σ : List Bool) :
    (normalizeFracAlg alg).cost σ ≤ alg.cost σ ∧
    (∀ t : Fin σ.length, σ[t] = false → ∀ k : Fin K, (normalizeFracAlg alg).sol σ t k = 0) ∧
    (∀ t : Fin σ.length, σ[t] = true → dayCoverage spec ((normalizeFracAlg alg).sol σ) t = 1) := by
  have hinv := normRun_inv alg σ
  refine ⟨?_, hinv.dry_zero, hinv.rainy_exact⟩
  rw [FracOnlineAlg.cost_eq, FracOnlineAlg.cost_eq, fracCost_eq, fracCost_eq,
    Finset.sum_comm, Finset.sum_comm (f := fun t k => spec.cost k * alg.sol σ t k)]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (spec.cost_pos k))
  have hdom := hinv.prefix_dom σ.length le_rfl k
  rwa [sum_alg_sol_congr alg List.take_length k] at hdom

/-! ### Part 2: `PMF` Expectation Helpers -/

private theorem pmf_bind_congr_support {α β : Type*} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a (by simpa [PMF.mem_support_iff] using ha)]

private theorem ennreal_tsum_sum {α ι : Type*} (s : Finset ι) (f : α → ι → ℝ≥0∞) :
    (∑' a, ∑ i ∈ s, f a i) = ∑ i ∈ s, ∑' a, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [tsum_add, ih]

private theorem pmf_tsum_map {α β : Type*} (p : PMF α) (f : α → β) (g : β → ℝ≥0∞) :
    (∑' b, (PMF.map f p) b * g b) = ∑' a, p a * g (f a) := by
  classical
  calc
    (∑' b, (PMF.map f p) b * g b)
      = ∑' b, (∑' a, if b = f a then p a else 0) * g b :=
          tsum_congr fun b => by rw [PMF.map_apply]
    _ = ∑' b, ∑' a, if b = f a then p a * g b else 0 := by
          refine tsum_congr fun b => ?_
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun a => by split_ifs <;> simp
    _ = ∑' a, ∑' b, if b = f a then p a * g b else 0 := tsum_comm
    _ = ∑' a, p a * g (f a) := by
          refine tsum_congr fun a => ?_
          rw [tsum_eq_single (f a) (fun b hb => by simp [hb])]
          simp

private theorem pmf_tsum_bind {α β : Type*} (p : PMF α) (q : α → PMF β) (g : β → ℝ≥0∞) :
    (∑' b, (p.bind q) b * g b) = ∑' a, p a * ∑' b, q a b * g b := by
  calc
    (∑' b, (p.bind q) b * g b)
      = ∑' b, ∑' a, p a * (q a b * g b) := by
          refine tsum_congr fun b => ?_
          rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun a => by ring
    _ = ∑' a, ∑' b, p a * (q a b * g b) := tsum_comm
    _ = ∑' a, p a * ∑' b, q a b * g b := tsum_congr fun a => ENNReal.tsum_mul_left

private theorem pmf_tsum_pure {α : Type*} (a : α) (g : α → ℝ≥0∞) :
    (∑' x, PMF.pure a x * g x) = g a := by
  rw [tsum_eq_single a (fun x hx => by simp [PMF.pure_apply_of_ne a x hx])]
  simp

private theorem pmf_tsum_ofFintype {α : Type*} [Fintype α] (f : α → ℝ≥0∞) (hf : ∑ a, f a = 1)
    (g : α → ℝ≥0∞) :
    (∑' a, PMF.ofFintype f hf a * g a) = ∑ a, f a * g a := by
  rw [tsum_fintype]
  exact Finset.sum_congr rfl fun a _ => by rw [PMF.ofFintype_apply]

/-! ### Part 3: Algorithm 3 (`alg:reduction`) and Lemma 4 (`lem:randomization`) -/

/-- Whether an integral purchase list `l` already holds a permit covering day `l.length`. -/
private def isCoveredByList {K : ℕ} (spec : PermitSpec K) (l : List (Fin K → ℕ)) : Prop :=
  ∃ (s : Fin l.length) (k : Fin K), 0 < l[s] k ∧ l.length < s.val + spec.duration k

private instance instDecidableIsCoveredByList {K : ℕ} (spec : PermitSpec K)
    (l : List (Fin K → ℕ)) : Decidable (isCoveredByList spec l) := by
  unfold isCoveredByList
  infer_instance

/-- Choice distribution on `Fin K` with probabilities `w k / ∑ k', w k'`. -/
private noncomputable def permitChoicePMF {K : ℕ} (w : Fin K → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hS : 0 < ∑ k : Fin K, w k) : PMF (Fin K) :=
  PMF.ofFintype (fun k => ENNReal.ofReal (w k / ∑ k', w k')) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => div_nonneg (hw k) (le_of_lt hS)),
      ← Finset.sum_div, div_self (ne_of_gt hS), ENNReal.ofReal_one]

/-- Single-day step of Algorithm 3 (`alg:reduction`) given rain bit `b` and current-day normalized
fractional purchases `w`. -/
private noncomputable def roundStep {K : ℕ} (spec : PermitSpec K) (b : Bool) (w : Fin K → ℝ)
    (l : List (Fin K → ℕ)) : PMF (List (Fin K → ℕ)) :=
  if b = true ∧ ¬ isCoveredByList spec l then
    if h : (∀ k, 0 ≤ w k) ∧ 0 < ∑ k : Fin K, w k then
      PMF.map (fun k => l ++ [Pi.single k 1]) (permitChoicePMF w h.1 h.2)
    else
      PMF.pure (l ++ [fun _ => 0])
  else
    PMF.pure (l ++ [fun _ => 0])

/-- Snoc-recursive `PMF` over purchase histories produced by Algorithm 3 on `σ`. -/
private noncomputable def roundDistSnoc {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    (σ : List Bool) : PMF (List (Fin K → ℕ)) :=
  List.reverseRecOn (motive := fun _ => PMF (List (Fin K → ℕ))) σ
    (PMF.pure [])
    (fun σ' b prev =>
      let w : Fin K → ℝ := (normalizeFracAlg alg).sol (σ' ++ [b]) ⟨σ'.length, by simp⟩
      prev.bind (roundStep spec b w))

private theorem roundDistSnoc_nil {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec) :
    roundDistSnoc alg [] = PMF.pure [] := by
  simp [roundDistSnoc]

private theorem roundDistSnoc_snoc {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    (σ : List Bool) (b : Bool) :
    roundDistSnoc alg (σ ++ [b]) =
      (roundDistSnoc alg σ).bind
        (roundStep spec b ((normalizeFracAlg alg).sol (σ ++ [b]) ⟨σ.length, by simp⟩)) := by
  simp [roundDistSnoc]

private def listToSchedule {K : ℕ} (n : ℕ) (l : List (Fin K → ℕ)) : Fin n → Fin K → ℕ :=
  fun t k => if h : t.val < l.length then (l[t.val]'h) k else 0

private theorem restrictSchedule_listToSchedule {K : ℕ} (σ₁ σ₂ : List Bool)
    (l : List (Fin K → ℕ)) :
    restrictSchedule σ₁ σ₂ (listToSchedule (σ₁ ++ σ₂).length l) =
      listToSchedule σ₁.length l := by
  funext t k
  rw [restrictSchedule_apply]
  rfl

private theorem listToSchedule_append_eq {K : ℕ} (n : ℕ) (l : List (Fin K → ℕ))
    (v : Fin K → ℕ) (hn : n ≤ l.length) :
    listToSchedule n (l ++ [v]) = listToSchedule n l := by
  funext t k
  unfold listToSchedule
  have ht : t.val < l.length := lt_of_lt_of_le t.isLt hn
  have ht' : t.val < (l ++ [v]).length := by simp; omega
  simp only [ht, ht', ↓reduceDIte, List.getElem_append_left ht]

/-- Support and marginal expectation invariants for `roundDistSnoc`. -/
private structure RoundInv {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    (σ : List Bool) : Prop where
  len : ∀ l ∈ (roundDistSnoc alg σ).support, l.length = σ.length
  unit_step : ∀ l ∈ (roundDistSnoc alg σ).support, ∀ s : Fin l.length,
    l[s] = (fun _ => 0) ∨ ∃ k : Fin K, l[s] = Pi.single k 1
  disjoint : ∀ l ∈ (roundDistSnoc alg σ).support, ∀ r₁ r₂ : Fin l.length,
    r₁.val < r₂.val → ∀ k₁ k₂ : Fin K, 0 < l[r₁] k₁ → 0 < l[r₂] k₂ →
      r₁.val + spec.duration k₁ ≤ r₂.val
  feas : ∀ l ∈ (roundDistSnoc alg σ).support,
    IsIntegralFeasible spec σ (listToSchedule σ.length l)
  marginal : ∀ (r : Fin σ.length) (k : Fin K),
    (∑' l, roundDistSnoc alg σ l * ((listToSchedule σ.length l r k : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal ((normalizeFracAlg alg).sol σ r k)

/-- On any non-overlapping unit-step purchase list `l`, at most one `(r, k)` is active at day
`l.length`, so the indicator of `isCoveredByList spec l` equals the sum of active purchases. -/
private theorem isCoveredByList_indicator_eq_sum {K : ℕ} {spec : PermitSpec K}
    {l : List (Fin K → ℕ)}
    (hunit : ∀ s : Fin l.length, l[s] = (fun _ => 0) ∨ ∃ k : Fin K, l[s] = Pi.single k 1)
    (hdisj : ∀ r₁ r₂ : Fin l.length, r₁.val < r₂.val → ∀ k₁ k₂ : Fin K,
      0 < l[r₁] k₁ → 0 < l[r₂] k₂ → r₁.val + spec.duration k₁ ≤ r₂.val) :
    (if isCoveredByList spec l then (1 : ℝ≥0∞) else 0) =
      ∑ r : Fin l.length, ∑ k : Fin K,
        if l.length < r.val + spec.duration k then ((l[r] k : ℕ) : ℝ≥0∞) else 0 := by
  by_cases hcov : isCoveredByList spec l
  · rcases hcov with ⟨r₀, k₀, hpos₀, hdur₀⟩
    have hcov' : isCoveredByList spec l := ⟨r₀, k₀, hpos₀, hdur₀⟩
    simp only [hcov', ↓reduceIte]
    have hval₀ : l[r₀] k₀ = 1 := by
      rcases hunit r₀ with h0 | ⟨k', hk'⟩
      · exfalso; rw [h0] at hpos₀; simp at hpos₀
      · rw [hk'] at hpos₀ ⊢
        by_cases heq : k₀ = k'
        · subst heq; simp
        · exfalso; simp [Pi.single_eq_of_ne heq] at hpos₀
    have huniq : ∀ (r : Fin l.length) (k : Fin K),
        l.length < r.val + spec.duration k → 0 < l[r] k → r = r₀ ∧ k = k₀ := by
      intro r k hdur hpos
      have hr : r = r₀ := by
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hdisj r r₀ hlt k k₀ hpos hpos₀
          have := r₀.isLt; omega
        · have := hdisj r₀ r hgt k₀ k hpos₀ hpos
          have := r.isLt; omega
      subst hr
      refine ⟨rfl, ?_⟩
      rcases hunit r with h0 | ⟨k', hk'⟩
      · exfalso; rw [h0] at hpos₀; simp at hpos₀
      · rw [hk'] at hpos hpos₀
        by_contra hkne
        by_cases h1 : k = k'
        · subst h1
          have h2 : k₀ ≠ k := Ne.symm hkne
          simp [Pi.single_eq_of_ne h2] at hpos₀
        · simp [Pi.single_eq_of_ne h1] at hpos
    symm
    rw [Finset.sum_eq_single r₀]
    · rw [Finset.sum_eq_single k₀]
      · simp [hdur₀, hval₀]
      · intro k _ hkne
        split_ifs with hdur
        · by_cases hpos : 0 < l[r₀] k
          · exact False.elim (hkne (huniq r₀ k hdur hpos).2)
          · have : l[r₀] k = 0 := by omega
            simp [this]
        · rfl
      · intro h; exact False.elim (h (Finset.mem_univ k₀))
    · intro r _ hrne
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hdur
      · by_cases hpos : 0 < l[r] k
        · exact False.elim (hrne (huniq r k hdur hpos).1)
        · have : l[r] k = 0 := by omega
          simp [this]
      · rfl
    · intro h; exact False.elim (h (Finset.mem_univ r₀))
  · simp only [hcov, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hdur
    · have h0 : l[r] k = 0 := by
        by_contra hne
        exact hcov ⟨r, k, Nat.pos_of_ne_zero hne, hdur⟩
      simp [h0]
    · rfl

private theorem roundDistSnoc_inv {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    (σ : List Bool) : RoundInv alg σ := by
  induction σ using List.reverseRecOn with
  | nil =>
    refine
      { len := fun l hl => by
          rw [roundDistSnoc_nil, PMF.mem_support_pure_iff] at hl; subst hl; rfl
        unit_step := fun l hl s => by
          rw [roundDistSnoc_nil, PMF.mem_support_pure_iff] at hl; subst hl; exact Fin.elim0 s
        disjoint := fun l hl r₁ => by
          rw [roundDistSnoc_nil, PMF.mem_support_pure_iff] at hl; subst hl; exact Fin.elim0 r₁
        feas := fun l hl => by
          rw [roundDistSnoc_nil, PMF.mem_support_pure_iff] at hl; subst hl
          rw [isIntegralFeasible_iff]
          intro t; exact Fin.elim0 t
        marginal := fun r => Fin.elim0 r }
  | append_singleton σ b ih =>
    set μ := roundDistSnoc alg σ
    set w : Fin K → ℝ := (normalizeFracAlg alg).sol (σ ++ [b]) ⟨σ.length, by simp⟩
    have hinv_norm := normRun_inv alg (σ ++ [b])
    have hinv_norm_prev := normRun_inv alg σ
    have hw_nn : ∀ k : Fin K, 0 ≤ w k := fun k => hinv_norm.xs_nonneg ⟨σ.length, by simp⟩ k
    have hsnoc : roundDistSnoc alg (σ ++ [b]) = μ.bind (roundStep spec b w) :=
      roundDistSnoc_snoc alg σ b
    -- Probability under `μ` that day `σ.length` is already covered equals `ENNReal.ofReal prevSum`
    set prevSum : ℝ := ∑ k : Fin K, prevCovList spec (normRun alg σ).xs k
    have hprevSum_nn : 0 ≤ prevSum := by
      dsimp only [prevSum]
      refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun s _ => ?_
      split_ifs
      · exact hinv_norm_prev.xs_nonneg
          ⟨s.val, by rw [← (normRun_pref_and_len alg σ).2]; exact s.isLt⟩ k
      · exact le_rfl
    have hprevSum_le : prevSum ≤ 1 := norm_prevCov_sum_le_one hinv_norm_prev
    have hprob_cov :
        (∑' l, μ l * (if isCoveredByList spec l then (1 : ℝ≥0∞) else 0)) =
          ENNReal.ofReal prevSum := by
      have hcongr :
          (∑' l, μ l * (if isCoveredByList spec l then (1 : ℝ≥0∞) else 0)) =
            ∑' l, μ l * ∑ r : Fin σ.length, ∑ k : Fin K,
              if σ.length < r.val + spec.duration k then
                ((listToSchedule σ.length l r k : ℕ) : ℝ≥0∞)
              else 0 := by
        refine tsum_congr fun l => ?_
        by_cases hl : μ l = 0
        · simp [hl]
        · have hsupp : l ∈ μ.support := by simpa [PMF.mem_support_iff] using hl
          have hlen := ih.len l hsupp
          rw [isCoveredByList_indicator_eq_sum (ih.unit_step l hsupp) (ih.disjoint l hsupp)]
          congr 1
          refine Fintype.sum_equiv (finCongr hlen) _ _ fun r => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          have hlt' : r.val < σ.length := by have := r.isLt; omega
          simp only [finCongr_apply, Fin.val_cast, hlen, listToSchedule, hlt', ↓reduceDIte]
          rfl
      rw [hcongr]
      have hswap :
          (∑' l, μ l * ∑ r : Fin σ.length, ∑ k : Fin K,
              if σ.length < r.val + spec.duration k then
                ((listToSchedule σ.length l r k : ℕ) : ℝ≥0∞)
              else 0) =
            ∑ r : Fin σ.length, ∑ k : Fin K,
              if σ.length < r.val + spec.duration k then
                ENNReal.ofReal ((normalizeFracAlg alg).sol σ r k)
              else 0 := by
        calc
          (∑' l, μ l * ∑ r : Fin σ.length, ∑ k : Fin K,
              if σ.length < r.val + spec.duration k then
                ((listToSchedule σ.length l r k : ℕ) : ℝ≥0∞)
              else 0)
            = ∑' l, ∑ r : Fin σ.length, ∑ k : Fin K,
                μ l * (if σ.length < r.val + spec.duration k then
                  ((listToSchedule σ.length l r k : ℕ) : ℝ≥0∞) else 0) :=
                tsum_congr fun l => by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
          _ = ∑ r : Fin σ.length, ∑ k : Fin K,
                ∑' l, μ l * (if σ.length < r.val + spec.duration k then
                  ((listToSchedule σ.length l r k : ℕ) : ℝ≥0∞) else 0) := by
                rw [ennreal_tsum_sum]
                exact Finset.sum_congr rfl fun r _ => ennreal_tsum_sum _ _
          _ = ∑ r : Fin σ.length, ∑ k : Fin K,
                if σ.length < r.val + spec.duration k then
                  ENNReal.ofReal ((normalizeFracAlg alg).sol σ r k)
                else 0 := by
                refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
                split_ifs
                · exact ih.marginal r k
                · simp
      rw [hswap, Finset.sum_comm]
      have hxlen : (normRun alg σ).xs.length = σ.length := (normRun_pref_and_len alg σ).2
      dsimp only [prevSum]
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by
        unfold prevCovList
        refine Finset.sum_nonneg fun s _ => ?_
        split_ifs
        · exact hinv_norm_prev.xs_nonneg ⟨s.val, by rw [← hxlen]; exact s.isLt⟩ k
        · exact le_rfl)]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold prevCovList
      rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => by
        split_ifs
        · exact hinv_norm_prev.xs_nonneg ⟨s.val, by rw [← hxlen]; exact s.isLt⟩ k
        · exact le_rfl)]
      symm
      refine Fintype.sum_equiv (finCongr hxlen) _ _ fun s => ?_
      simp only [finCongr_apply, Fin.val_cast, hxlen]
      split_ifs
      · rfl
      · simp
    -- Probability under `μ` that day `σ.length` is NOT covered is `ENNReal.ofReal (1 - prevSum)`
    have hprob_not_cov :
        (∑' l, μ l * (if ¬ isCoveredByList spec l then (1 : ℝ≥0∞) else 0)) =
          ENNReal.ofReal (1 - prevSum) := by
      have hsum_one :
          (∑' l, μ l * (if isCoveredByList spec l then (1 : ℝ≥0∞) else 0)) +
          (∑' l, μ l * (if ¬ isCoveredByList spec l then (1 : ℝ≥0∞) else 0)) = 1 := by
        rw [← tsum_add]
        have h1 : (∑' l, (μ l * (if isCoveredByList spec l then (1 : ℝ≥0∞) else 0) +
            μ l * (if ¬ isCoveredByList spec l then (1 : ℝ≥0∞) else 0))) = ∑' l, μ l := by
          refine tsum_congr fun l => ?_
          by_cases hc : isCoveredByList spec l <;> simp [hc]
        rw [h1, μ.tsum_coe]
      have hreal_one : ENNReal.ofReal prevSum + ENNReal.ofReal (1 - prevSum) = 1 := by
        rw [← ENNReal.ofReal_add hprevSum_nn (by linarith)]
        simp
      rw [hprob_cov] at hsum_one
      exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hsum_one.trans hreal_one.symm)
    -- When `b = true`, `∑ k, w k = 1 - prevSum`
    have hw_sum_true : b = true → ∑ k : Fin K, w k = 1 - prevSum := by
      intro hb
      have hcov1 : dayCoverage spec ((normalizeFracAlg alg).sol (σ ++ [b]))
          ⟨σ.length, by simp⟩ = 1 :=
        hinv_norm.rainy_exact ⟨σ.length, by simp⟩ (by simp [hb])
      have hcov_split :
          dayCoverage spec ((normalizeFracAlg alg).sol (σ ++ [b])) ⟨σ.length, by simp⟩ =
            prevSum + ∑ k : Fin K, w k := by
        rw [dayCoverage_eq]
        dsimp only [prevSum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [permitCoverage_eq, sum_fin_snoc]
        congr 1
        · unfold prevCovList
          have hxlen : (normRun alg σ).xs.length = σ.length := (normRun_pref_and_len alg σ).2
          symm
          refine Fintype.sum_equiv (finCongr hxlen) _ _ fun s => ?_
          have hiff : (normRun alg σ).xs.length < s.val + spec.duration k ↔
              covers spec k s.val σ.length := by
            rw [covers_iff]; have := s.isLt; omega
          simp only [finCongr_apply, Fin.val_cast, hiff]
          split_ifs
          · have hpref := normRun_prefix_xs alg σ [b] s.val (by rw [← hxlen]; exact s.isLt)
            simpa [normalizeFracAlg] using (congr_fun hpref k).symm
          · rfl
        · have hself : covers spec k σ.length σ.length := covers_self spec k σ.length
          simp only [hself, ↓reduceIte]
          rfl
      linarith
    -- Crucial support fact: whenever `b = true`, `l ∈ μ.support`, and `¬ isCoveredByList spec l`,
    -- we MUST have `0 < ∑ k, w k`!
    have hpos_of_uncov : ∀ l ∈ μ.support, b = true → ¬ isCoveredByList spec l →
        0 < ∑ k : Fin K, w k := by
      intro l hl hb hncov
      have hterm_pos : 0 < μ l * (if ¬ isCoveredByList spec l then (1 : ℝ≥0∞) else 0) := by
        simp only [hncov, not_false_eq_true, ↓reduceIte, mul_one]
        exact pos_iff_ne_zero.mpr ((PMF.mem_support_iff μ l).mp hl)
      have hle_sum : μ l * (if ¬ isCoveredByList spec l then (1 : ℝ≥0∞) else 0) ≤
          ∑' l', μ l' * (if ¬ isCoveredByList spec l' then (1 : ℝ≥0∞) else 0) :=
        le_tsum (f := fun l' => μ l' * (if ¬ isCoveredByList spec l' then (1 : ℝ≥0∞) else 0)) l
      have hofReal_pos : 0 < ENNReal.ofReal (1 - prevSum) := by
        rw [← hprob_not_cov]; exact lt_of_lt_of_le hterm_pos hle_sum
      have hsub_pos : 0 < 1 - prevSum := ENNReal.ofReal_pos.mp hofReal_pos
      linarith [hw_sum_true hb]
    -- Helper describing every `l' ∈ (roundStep spec b w l).support` for `l ∈ μ.support`
    have hstep_supp : ∀ l ∈ μ.support, ∀ l' ∈ (roundStep spec b w l).support,
        (b = true ∧ ¬ isCoveredByList spec l ∧ ∃ k : Fin K, l' = l ++ [Pi.single k 1]) ∨
        ((b = false ∨ isCoveredByList spec l) ∧ l' = l ++ [fun _ => 0]) := by
      intro l hl l' hl'
      unfold roundStep at hl'
      by_cases hcond : b = true ∧ ¬ isCoveredByList spec l
      · have hpos : 0 < ∑ k : Fin K, w k := hpos_of_uncov l hl hcond.1 hcond.2
        have hcond2 : (∀ k, 0 ≤ w k) ∧ 0 < ∑ k : Fin K, w k := ⟨hw_nn, hpos⟩
        simp only [hcond.1, hcond.2, not_false_eq_true, and_self, ↓reduceIte,
          dite_eq_left_of_eq_true (eq_true hcond2), PMF.mem_support_map_iff] at hl'
        rcases hl' with ⟨k, _, rfl⟩
        exact Or.inl ⟨hcond.1, hcond.2, k, rfl⟩
      · simp only [hcond, ↓reduceIte, PMF.mem_support_pure_iff] at hl'
        have hor : b = false ∨ isCoveredByList spec l := by
          cases b
          · exact Or.inl rfl
          · exact Or.inr (by tauto)
        exact Or.inr ⟨hor, hl'⟩
    refine
      { len := ?_
        unit_step := ?_
        disjoint := ?_
        feas := ?_
        marginal := ?_ }
    · intro l' hl'
      rw [hsnoc, PMF.mem_support_bind_iff] at hl'
      rcases hl' with ⟨l, hl, hl'⟩
      have hlen := ih.len l hl
      rcases hstep_supp l hl l' hl' with ⟨_, _, k, rfl⟩ | ⟨_, rfl⟩ <;> simp [hlen]
    · intro l' hl' s
      rw [hsnoc, PMF.mem_support_bind_iff] at hl'
      rcases hl' with ⟨l, hl, hl'⟩
      rcases hstep_supp l hl l' hl' with ⟨_, _, k, rfl⟩ | ⟨_, rfl⟩
      · by_cases hs : s.val < l.length
        · simp only [Fin.getElem_fin, List.getElem_append_left hs]
          exact ih.unit_step l hl ⟨s.val, hs⟩
        · have hseq : s.val = l.length := by have := s.isLt; simp at this; omega
          simp only [Fin.getElem_fin,
            getElem_append_singleton_last_r l (Pi.single k 1) s.val hseq s.isLt]
          exact Or.inr ⟨k, rfl⟩
      · by_cases hs : s.val < l.length
        · simp only [Fin.getElem_fin, List.getElem_append_left hs]
          exact ih.unit_step l hl ⟨s.val, hs⟩
        · have hseq : s.val = l.length := by have := s.isLt; simp at this; omega
          simp only [Fin.getElem_fin,
            getElem_append_singleton_last_r l (fun _ => 0) s.val hseq s.isLt]
          exact Or.inl trivial
    · intro l' hl' r₁ r₂ hr₁₂ k₁ k₂ hp₁ hp₂
      rw [hsnoc, PMF.mem_support_bind_iff] at hl'
      rcases hl' with ⟨l, hl, hl'⟩
      rcases hstep_supp l hl l' hl' with ⟨_, hncov, k, rfl⟩ | ⟨_, rfl⟩
      · by_cases hr₂ : r₂.val < l.length
        · have hr₁ : r₁.val < l.length := lt_trans hr₁₂ hr₂
          simp only [Fin.getElem_fin, List.getElem_append_left hr₁] at hp₁
          simp only [Fin.getElem_fin, List.getElem_append_left hr₂] at hp₂
          exact ih.disjoint l hl ⟨r₁.val, hr₁⟩ ⟨r₂.val, hr₂⟩ hr₁₂ k₁ k₂ hp₁ hp₂
        · have hr₂eq : r₂.val = l.length := by have := r₂.isLt; simp at this; omega
          have hr₁ : r₁.val < l.length := by omega
          simp only [Fin.getElem_fin, List.getElem_append_left hr₁] at hp₁
          by_contra hlt
          push Not at hlt
          exact hncov ⟨⟨r₁.val, hr₁⟩, k₁, hp₁, show l.length < r₁.val + spec.duration k₁ by omega⟩
      · by_cases hr₂ : r₂.val < l.length
        · have hr₁ : r₁.val < l.length := lt_trans hr₁₂ hr₂
          simp only [Fin.getElem_fin, List.getElem_append_left hr₁] at hp₁
          simp only [Fin.getElem_fin, List.getElem_append_left hr₂] at hp₂
          exact ih.disjoint l hl ⟨r₁.val, hr₁⟩ ⟨r₂.val, hr₂⟩ hr₁₂ k₁ k₂ hp₁ hp₂
        · have hr₂eq : r₂.val = l.length := by have := r₂.isLt; simp at this; omega
          simp only [Fin.getElem_fin,
            getElem_append_singleton_last_r l (fun _ => 0) r₂.val hr₂eq r₂.isLt] at hp₂
          omega
    · intro l' hl'
      rw [hsnoc, PMF.mem_support_bind_iff] at hl'
      rcases hl' with ⟨l, hl, hl'⟩
      have hlen := ih.len l hl
      have hfeas_prev := (isIntegralFeasible_iff spec σ (listToSchedule σ.length l)).mp
        (ih.feas l hl)
      rw [isIntegralFeasible_iff]
      intro t hrain
      by_cases ht : t.val < σ.length
      · have hrain' : σ[t.val]'ht = true := by
          simpa [List.getElem_append_left ht] using hrain
        rcases hfeas_prev ⟨t.val, ht⟩ hrain' with ⟨k, s, hcov, hpos⟩
        refine ⟨k, ⟨s.val, by rw [List.length_append]; omega⟩, hcov, ?_⟩
        have hs_lt : s.val < l.length := by rw [hlen]; exact s.isLt
        rcases hstep_supp l hl l' hl' with ⟨_, _, k', rfl⟩ | ⟨_, rfl⟩
        · have hs_lt' : s.val < (l ++ [Pi.single k' 1]).length := by simp; omega
          rw [listToSchedule] at hpos ⊢
          simp only [hs_lt, hs_lt', ↓reduceDIte, List.getElem_append_left hs_lt] at hpos ⊢
          exact hpos
        · have hs_lt' : s.val < (l ++ [fun _ => 0]).length := by simp; omega
          rw [listToSchedule] at hpos ⊢
          simp only [hs_lt, hs_lt', ↓reduceDIte, List.getElem_append_left hs_lt] at hpos ⊢
          exact hpos
      · have hteq : t.val = σ.length := by have := t.isLt; simp at this; omega
        have hb : b = true := by
          have hget := getElem_append_singleton_last_r σ b t.val hteq t.isLt
          have hrain' : (σ ++ [b])[t.val] = true := hrain
          rw [hget] at hrain'
          exact hrain'
        rcases hstep_supp l hl l' hl' with ⟨_, _, k, rfl⟩ | ⟨hor, rfl⟩
        · refine ⟨k, t, covers_self spec k t.val, ?_⟩
          have ht_lt : t.val < (l ++ [Pi.single k 1]).length := by simp [hlen, hteq]
          simp only [listToSchedule, ht_lt, ↓reduceDIte,
            getElem_append_singleton_last_r l (Pi.single k 1) t.val (by omega) ht_lt,
            Pi.single_eq_same]
          omega
        · have hcov : isCoveredByList spec l := by
            rcases hor with hf | hc
            · rw [hb] at hf; cases hf
            · exact hc
          rcases hcov with ⟨s, k, hpos, hdur⟩
          have hs_lt : s.val < (σ ++ [b]).length := by simp; have := s.isLt; omega
          refine ⟨k, ⟨s.val, hs_lt⟩, ?_, ?_⟩
          · rw [covers_iff]; dsimp only; have := s.isLt; omega
          · have hs_lt' : s.val < (l ++ [fun _ => 0]).length := by simp
            have hs_lt_l : s.val < l.length := s.isLt
            rw [listToSchedule]
            simp only [hs_lt', ↓reduceDIte, List.getElem_append_left hs_lt_l]
            exact hpos
    · intro r k
      rw [hsnoc, pmf_tsum_bind]
      by_cases hr : r.val < σ.length
      · have hinner :
            (∑' l, μ l * ∑' l', roundStep spec b w l l' *
              ((listToSchedule (σ ++ [b]).length l' r k : ℕ) : ℝ≥0∞)) =
            ∑' l, μ l * ((listToSchedule σ.length l ⟨r.val, hr⟩ k : ℕ) : ℝ≥0∞) := by
          refine tsum_congr fun l => ?_
          by_cases hl : μ l = 0
          · simp [hl]
          · have hsupp : l ∈ μ.support := by simpa [PMF.mem_support_iff] using hl
            have hlen := ih.len l hsupp
            have hconst : ∀ l' ∈ (roundStep spec b w l).support,
                listToSchedule (σ ++ [b]).length l' r k =
                  listToSchedule σ.length l ⟨r.val, hr⟩ k := by
              intro l' hl'
              have hr_lt : r.val < l.length := by omega
              rcases hstep_supp l hsupp l' hl' with ⟨_, _, k', rfl⟩ | ⟨_, rfl⟩
              · have hr_lt' : r.val < (l ++ [Pi.single k' 1]).length := by simp; omega
                simp only [listToSchedule, hr_lt, hr_lt', ↓reduceDIte,
                  List.getElem_append_left hr_lt]
              · have hr_lt' : r.val < (l ++ [fun _ => 0]).length := by simp; omega
                simp only [listToSchedule, hr_lt, hr_lt', ↓reduceDIte,
                  List.getElem_append_left hr_lt]
            have hsum_eq :
                (∑' l', roundStep spec b w l l' *
                  ((listToSchedule (σ ++ [b]).length l' r k : ℕ) : ℝ≥0∞)) =
                ((listToSchedule σ.length l ⟨r.val, hr⟩ k : ℕ) : ℝ≥0∞) := by
              calc
                (∑' l', roundStep spec b w l l' *
                    ((listToSchedule (σ ++ [b]).length l' r k : ℕ) : ℝ≥0∞))
                  = ∑' l', roundStep spec b w l l' *
                      ((listToSchedule σ.length l ⟨r.val, hr⟩ k : ℕ) : ℝ≥0∞) := by
                      refine tsum_congr fun l' => ?_
                      by_cases hl' : roundStep spec b w l l' = 0
                      · simp [hl']
                      · rw [hconst l' (by simpa [PMF.mem_support_iff] using hl')]
                _ = (∑' l', roundStep spec b w l l') *
                      ((listToSchedule σ.length l ⟨r.val, hr⟩ k : ℕ) : ℝ≥0∞) :=
                      ENNReal.tsum_mul_right
                _ = ((listToSchedule σ.length l ⟨r.val, hr⟩ k : ℕ) : ℝ≥0∞) := by
                      rw [(roundStep spec b w l).tsum_coe, one_mul]
            rw [hsum_eq]
        rw [hinner, ih.marginal ⟨r.val, hr⟩ k]
        congr 1
        have hpref := normRun_prefix_xs alg σ [b] r.val hr
        simpa [normalizeFracAlg] using (congr_fun hpref k).symm
      · have hreq : r.val = σ.length := by have := r.isLt; simp at this; omega
        have hr_eq_last : r = ⟨σ.length, by simp⟩ := Fin.ext hreq
        subst hr_eq_last
        cases b
        · have hzero : ∀ l ∈ μ.support,
              (∑' l', roundStep spec false w l l' *
                ((listToSchedule (σ ++ [false]).length l' ⟨σ.length, by simp⟩ k : ℕ) : ℝ≥0∞))
                = 0 := by
            intro l hl
            have hlen := ih.len l hl
            unfold roundStep
            simp only [Bool.false_eq_true, false_and, ↓reduceIte, pmf_tsum_pure]
            have hlt : σ.length < (l ++ [fun _ => 0]).length := by simp [hlen]
            simp only [listToSchedule, hlt, ↓reduceDIte,
              getElem_append_singleton_last_r l (fun _ => 0) σ.length hlen.symm hlt,
              Nat.cast_zero]
          have hlhs :
              (∑' l, μ l * ∑' l', roundStep spec false w l l' *
                ((listToSchedule (σ ++ [false]).length l' ⟨σ.length, by simp⟩ k : ℕ) : ℝ≥0∞))
                = 0 := by
            rw [tsum_congr (g := fun _ => (0 : ℝ≥0∞)) (fun l => by
              by_cases hl : μ l = 0
              · simp [hl]
              · rw [hzero l (by simpa [PMF.mem_support_iff] using hl), mul_zero]), tsum_zero]
          have hw0 : w k = 0 := hinv_norm.dry_zero ⟨σ.length, by simp⟩ (by simp) k
          rw [hlhs]
          change (0 : ℝ≥0∞) = ENNReal.ofReal (w k)
          rw [hw0, ENNReal.ofReal_zero]
        · set S : ℝ := ∑ k' : Fin K, w k'
          have hS_eq : S = 1 - prevSum := hw_sum_true rfl
          by_cases hS : 0 < S
          · have hcond2 : (∀ k', 0 ≤ w k') ∧ 0 < ∑ k' : Fin K, w k' := ⟨hw_nn, hS⟩
            have hstep_exp : ∀ l ∈ μ.support,
                (∑' l', roundStep spec true w l l' *
                  ((listToSchedule (σ ++ [true]).length l' ⟨σ.length, by simp⟩ k : ℕ) : ℝ≥0∞)) =
                  (if ¬ isCoveredByList spec l then (1 : ℝ≥0∞) else 0) *
                    ENNReal.ofReal (w k / S) := by
              intro l hl
              have hlen := ih.len l hl
              unfold roundStep
              by_cases hncov : ¬ isCoveredByList spec l
              · simp only [true_and, hncov, not_false_eq_true, ↓reduceIte,
                  dite_eq_left_of_eq_true (eq_true hcond2), pmf_tsum_map, one_mul]
                rw [permitChoicePMF, pmf_tsum_ofFintype]
                rw [Finset.sum_eq_single k]
                · have hlt : σ.length < (l ++ [Pi.single k 1]).length := by simp [hlen]
                  simp only [listToSchedule, hlt, ↓reduceDIte,
                    getElem_append_singleton_last_r l (Pi.single k 1) σ.length hlen.symm hlt,
                    Pi.single_eq_same, Nat.cast_one, mul_one]
                  rfl
                · intro k' _ hne
                  have hlt : σ.length < (l ++ [Pi.single k' 1]).length := by simp [hlen]
                  simp only [listToSchedule, hlt, ↓reduceDIte,
                    getElem_append_singleton_last_r l (Pi.single k' 1) σ.length hlen.symm hlt,
                    Pi.single_eq_of_ne (Ne.symm hne), Nat.cast_zero, mul_zero]
                · intro h; exact False.elim (h (Finset.mem_univ k))
              · simp only [true_and, hncov, ↓reduceIte, pmf_tsum_pure, zero_mul]
                have hlt : σ.length < (l ++ [fun _ => 0]).length := by simp [hlen]
                simp only [listToSchedule, hlt, ↓reduceDIte,
                  getElem_append_singleton_last_r l (fun _ => 0) σ.length hlen.symm hlt,
                  Nat.cast_zero]
            have hcalc :
                (∑' l, μ l * ∑' l', roundStep spec true w l l' *
                  ((listToSchedule (σ ++ [true]).length l' ⟨σ.length, by simp⟩ k : ℕ) : ℝ≥0∞)) =
                (∑' l, μ l * (if ¬ isCoveredByList spec l then (1 : ℝ≥0∞) else 0)) *
                  ENNReal.ofReal (w k / S) := by
              rw [← ENNReal.tsum_mul_right]
              refine tsum_congr fun l => ?_
              by_cases hl : μ l = 0
              · simp [hl]
              · rw [hstep_exp l (by simpa [PMF.mem_support_iff] using hl), mul_assoc]
            rw [hcalc, hprob_not_cov, ← hS_eq, ← ENNReal.ofReal_mul (le_of_lt hS),
              mul_div_cancel₀ _ (ne_of_gt hS)]
          · have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k' _ => hw_nn k'
            have hS0 : S = 0 := le_antisymm (not_lt.mp hS) hS_nn
            have hwk0 : w k = 0 := by
              have hle := Finset.single_le_sum (fun k' _ => hw_nn k') (Finset.mem_univ k)
              linarith [hw_nn k]
            have hall_cov : ∀ l ∈ μ.support, isCoveredByList spec l := fun l hl => by
              by_contra hncov
              exact hS (hpos_of_uncov l hl rfl hncov)
            have hlhs :
                (∑' l, μ l * ∑' l', roundStep spec true w l l' *
                  ((listToSchedule (σ ++ [true]).length l' ⟨σ.length, by simp⟩ k : ℕ) : ℝ≥0∞)) =
                  0 := by
              rw [tsum_congr (g := fun _ => (0 : ℝ≥0∞)) (fun l => by
                by_cases hl : μ l = 0
                · simp [hl]
                · have hsupp : l ∈ μ.support := by simpa [PMF.mem_support_iff] using hl
                  have hcov := hall_cov l hsupp
                  have hlen := ih.len l hsupp
                  unfold roundStep
                  simp only [true_and, hcov, not_true_eq_false, ↓reduceIte, pmf_tsum_pure]
                  have hlt : σ.length < (l ++ [fun _ => 0]).length := by simp [hlen]
                  simp only [listToSchedule, hlt, ↓reduceDIte,
                    getElem_append_singleton_last_r l (fun _ => 0) σ.length hlen.symm hlt,
                    Nat.cast_zero, mul_zero]), tsum_zero]
            rw [hlhs]
            change (0 : ℝ≥0∞) = ENNReal.ofReal (w k)
            rw [hwk0, ENNReal.ofReal_zero]

/-- Online causality of `roundDistSnoc` after projecting to schedules on prefix `σ₁`. -/
private theorem roundDistSnoc_online {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec)
    (σ₁ σ₂ : List Bool) :
    PMF.map (restrictSchedule σ₁ σ₂)
        (PMF.map (listToSchedule (σ₁ ++ σ₂).length) (roundDistSnoc alg (σ₁ ++ σ₂))) =
      PMF.map (listToSchedule σ₁.length) (roundDistSnoc alg σ₁) := by
  induction σ₂ using List.reverseRecOn with
  | nil =>
    rw [PMF.map_comp]
    have hfun : (restrictSchedule (K := K) σ₁ [] ∘ listToSchedule (σ₁ ++ []).length) =
        listToSchedule σ₁.length :=
      funext fun l => restrictSchedule_listToSchedule σ₁ [] l
    rw [hfun]
    simp
  | append_singleton σ₂ b ih =>
    rw [PMF.map_comp]
    have hfun : (restrictSchedule (K := K) σ₁ (σ₂ ++ [b]) ∘
        listToSchedule (σ₁ ++ (σ₂ ++ [b])).length) = listToSchedule σ₁.length :=
      funext fun l => restrictSchedule_listToSchedule σ₁ (σ₂ ++ [b]) l
    rw [hfun, ← List.append_assoc, roundDistSnoc_snoc, PMF.map_bind]
    have hinv_prev := roundDistSnoc_inv alg (σ₁ ++ σ₂)
    have hstep_map :
        (roundDistSnoc alg (σ₁ ++ σ₂)).bind (fun l =>
          PMF.map (listToSchedule σ₁.length)
            (roundStep spec b
              ((normalizeFracAlg alg).sol ((σ₁ ++ σ₂) ++ [b]) ⟨(σ₁ ++ σ₂).length, by simp⟩) l)) =
        (roundDistSnoc alg (σ₁ ++ σ₂)).bind (fun l => PMF.pure (listToSchedule σ₁.length l)) := by
      refine pmf_bind_congr_support _ fun l hl => ?_
      have hlen : l.length = (σ₁ ++ σ₂).length := hinv_prev.len l hl
      have hle : σ₁.length ≤ l.length := by rw [hlen, List.length_append]; omega
      unfold roundStep
      split_ifs with h1 h2
      · rw [PMF.map_comp]
        have hconst : (listToSchedule σ₁.length ∘ fun k => l ++ [Pi.single k 1]) =
            Function.const (Fin K) (listToSchedule σ₁.length l) :=
          funext fun k => listToSchedule_append_eq σ₁.length l (Pi.single k 1) hle
        rw [hconst, PMF.map_const]
      · rw [PMF.pure_map, listToSchedule_append_eq σ₁.length l (fun _ => 0) hle]
      · rw [PMF.pure_map, listToSchedule_append_eq σ₁.length l (fun _ => 0) hle]
    rw [hstep_map]
    change (roundDistSnoc alg (σ₁ ++ σ₂)).bind (PMF.pure ∘ listToSchedule σ₁.length) = _
    rw [PMF.bind_pure_comp]
    have hih : PMF.map (listToSchedule σ₁.length) (roundDistSnoc alg (σ₁ ++ σ₂)) =
        PMF.map (listToSchedule σ₁.length) (roundDistSnoc alg σ₁) := by
      rw [PMF.map_comp] at ih
      have hfun2 : (restrictSchedule (K := K) σ₁ σ₂ ∘ listToSchedule (σ₁ ++ σ₂).length) =
          listToSchedule σ₁.length :=
        funext fun l => restrictSchedule_listToSchedule σ₁ σ₂ l
      rwa [hfun2] at ih
    exact hih

/-- Algorithm 3 (`alg:reduction`): online randomized rounding algorithm converting any fractional
online algorithm `alg : FracOnlineAlg spec` into a randomized online integral algorithm
`RandOnlineAlg spec`. -/
noncomputable def randomizedRoundingAlg {K : ℕ} {spec : PermitSpec K} (alg : FracOnlineAlg spec) :
    RandOnlineAlg spec where
  dist σ := PMF.map (listToSchedule σ.length) (roundDistSnoc alg σ)
  feasible σ x hx := by
    rw [PMF.mem_support_map_iff] at hx
    rcases hx with ⟨l, hl, rfl⟩
    exact (roundDistSnoc_inv alg σ).feas l hl
  online σ₁ σ₂ := roundDistSnoc_online alg σ₁ σ₂

/-- Lemma 4 (`lem:randomization`): for any fractional online algorithm `alg : FracOnlineAlg spec`,
the online randomized rounding algorithm `randomizedRoundingAlg alg` satisfies
`𝔼[alg_rand(σ)] ≤ alg_frac(σ)` on every input sequence `σ`. -/
theorem expectedCost_randomizedRoundingAlg_le {K : ℕ} {spec : PermitSpec K}
    (alg : FracOnlineAlg spec) (σ : List Bool) :
    (randomizedRoundingAlg alg).expectedCost σ ≤ ENNReal.ofReal (alg.cost σ) := by
  have hinv := roundDistSnoc_inv alg σ
  have hnorm_prop := normalizeFracAlg_properties alg σ
  have hnorm_nn : ∀ (t : Fin σ.length) (k : Fin K), 0 ≤ (normalizeFracAlg alg).sol σ t k :=
    ((isFracFeasible_iff spec σ _).mp ((normalizeFracAlg alg).feasible σ)).1
  have hexp_eq : (randomizedRoundingAlg alg).expectedCost σ =
      ENNReal.ofReal ((normalizeFracAlg alg).cost σ) := by
    rw [RandOnlineAlg.expectedCost_eq]
    dsimp only [randomizedRoundingAlg]
    rw [pmf_tsum_map]
    have hcost_expand : ∀ l : List (Fin K → ℕ),
        ENNReal.ofReal (integralCost spec (listToSchedule σ.length l)) =
          ∑ t : Fin σ.length, ∑ k : Fin K,
            ENNReal.ofReal (spec.cost k) * ((listToSchedule σ.length l t k : ℕ) : ℝ≥0∞) := by
      intro l
      rw [integralCost_eq,
        ENNReal.ofReal_sum_of_nonneg (fun t _ => Finset.sum_nonneg fun k _ =>
          mul_nonneg (le_of_lt (spec.cost_pos k)) (Nat.cast_nonneg _))]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ =>
        mul_nonneg (le_of_lt (spec.cost_pos k)) (Nat.cast_nonneg _))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ENNReal.ofReal_mul (le_of_lt (spec.cost_pos k)), ENNReal.ofReal_natCast]
    calc
      (∑' l, roundDistSnoc alg σ l *
          ENNReal.ofReal (integralCost spec (listToSchedule σ.length l)))
        = ∑' l, ∑ t : Fin σ.length, ∑ k : Fin K,
            ENNReal.ofReal (spec.cost k) *
              (roundDistSnoc alg σ l * ((listToSchedule σ.length l t k : ℕ) : ℝ≥0∞)) := by
            refine tsum_congr fun l => ?_
            rw [hcost_expand l, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ t : Fin σ.length, ∑ k : Fin K,
            ENNReal.ofReal (spec.cost k) *
              (∑' l, roundDistSnoc alg σ l * ((listToSchedule σ.length l t k : ℕ) : ℝ≥0∞)) := by
            rw [ennreal_tsum_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [ennreal_tsum_sum]
            exact Finset.sum_congr rfl fun k _ => ENNReal.tsum_mul_left
      _ = ∑ t : Fin σ.length, ∑ k : Fin K,
            ENNReal.ofReal (spec.cost k * (normalizeFracAlg alg).sol σ t k) := by
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => ?_
            rw [hinv.marginal t k, ← ENNReal.ofReal_mul (le_of_lt (spec.cost_pos k))]
      _ = ENNReal.ofReal ((normalizeFracAlg alg).cost σ) := by
            rw [FracOnlineAlg.cost_eq, fracCost_eq,
              ENNReal.ofReal_sum_of_nonneg (fun t _ => Finset.sum_nonneg fun k _ =>
                mul_nonneg (le_of_lt (spec.cost_pos k)) (hnorm_nn t k))]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [ENNReal.ofReal_sum_of_nonneg (fun k _ =>
              mul_nonneg (le_of_lt (spec.cost_pos k)) (hnorm_nn t k))]
  rw [hexp_eq]
  exact ENNReal.ofReal_le_ofReal hnorm_prop.1

/-- Rounding preserves competitiveness: a `ρ`-competitive fractional online algorithm (`ρ ≥ 0`)
yields a `ρ`-competitive randomized online algorithm. -/
theorem randomizedRoundingAlg_isCompetitive {K : ℕ} (hK : 0 < K) {spec : PermitSpec K}
    (alg : FracOnlineAlg spec) {ρ : ℝ} (hρ : 0 ≤ ρ) (hcomp : alg.IsCompetitive ρ) :
    (randomizedRoundingAlg alg).IsCompetitive ρ := by
  rw [RandOnlineAlg.isCompetitive_iff]
  intro σ
  have h1 := expectedCost_randomizedRoundingAlg_le alg σ
  have h2 : alg.cost σ ≤ ρ * optFrac spec σ := (FracOnlineAlg.isCompetitive_iff alg ρ).mp hcomp σ
  have h3 : ρ * optFrac spec σ ≤ ρ * optInt spec σ :=
    mul_le_mul_of_nonneg_left (optFrac_le_optInt hK spec σ) hρ
  exact le_trans h1 (ENNReal.ofReal_le_ofReal (le_trans h2 h3))

/-! ### Part 4: Randomized Primal-Dual Algorithm, Lemma `lem:randomizedupperbound`, and Theorem 2 -/

/-- The randomized primal-dual online algorithm for `K ≥ 2`, obtained by composing Algorithm 2
(`fracPrimalDualAlg`) with Algorithm 3 (`randomizedRoundingAlg`). -/
noncomputable def randPrimalDualAlg {K : ℕ} (hK : 2 ≤ K) (spec : PermitSpec K) :
    RandOnlineAlg spec :=
  randomizedRoundingAlg (fracPrimalDualAlg hK spec)

/-- Non-asymptotic competitiveness of the randomized primal-dual algorithm: `fracCompetitiveBound K`
for every `K ≥ 2`. -/
theorem randPrimalDualAlg_isCompetitive {K : ℕ} (hK : 2 ≤ K) (spec : PermitSpec K) :
    (randPrimalDualAlg hK spec).IsCompetitive (fracCompetitiveBound K) := by
  have hnn : 0 ≤ fracCompetitiveBound K := by
    rw [fracCompetitiveBound_eq]
    have hKgt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
    have hlog_pos : 0 < Real.log (K : ℝ) := Real.log_pos hKgt1
    have hinner : 1 ≤ 1 + (K : ℝ) * Real.log (K : ℝ) := by nlinarith
    exact mul_nonneg (by positivity) (Real.log_nonneg hinner)
  exact randomizedRoundingAlg_isCompetitive (by omega) (fracPrimalDualAlg hK spec)
    hnn (fracPrimalDualAlg_isCompetitive hK spec)

/-- Exact non-asymptotic randomized upper bound for every `K ≥ 2`. -/
theorem isRandCompetitive_fracCompetitiveBound {K : ℕ} (hK : 2 ≤ K) :
    IsRandCompetitive K (fracCompetitiveBound K) := by
  rw [isRandCompetitive_iff]
  intro spec
  exact ⟨randPrimalDualAlg hK spec, randPrimalDualAlg_isCompetitive hK spec⟩

/-- Explicit constant-offset randomized upper bound (Lemma `lem:randomizedupperbound` and
Theorem 2 / `thm:randomized`): for all `K ≥ 2`, the randomized competitive ratio is at most
`ln K + ln ln K + 5`. -/
theorem isRandCompetitive_log_add_const :
    ∃ C : ℝ, ∀ K : ℕ, 2 ≤ K →
      IsRandCompetitive K (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) + C) := by
  refine ⟨5, fun K hK => ?_⟩
  rw [isRandCompetitive_iff]
  intro spec
  refine ⟨randPrimalDualAlg hK spec, ?_⟩
  rw [RandOnlineAlg.isCompetitive_iff]
  intro σ
  have h1 := (RandOnlineAlg.isCompetitive_iff _ _).mp (randPrimalDualAlg_isCompetitive hK spec) σ
  have h2 := fracCompetitiveBound_le_log_add_five hK
  have hopt_nn := optInt_nonneg (by omega) spec σ
  exact le_trans h1 (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h2 hopt_nn))

/-- Sharp asymptotic randomized upper bound (Lemma `lem:randomizedupperbound` and Theorem 2 /
`thm:randomized`): there exists `ε : ℕ → ℝ` with `ε K → 0` such that the randomized competitive
ratio is at most `ln K + ln ln K + 2 + ε K` (and in fact `ln K + ln ln K + 1 + o(1)`). -/
theorem isRandCompetitive_asymptotic :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ K : ℕ, 2 ≤ K →
        IsRandCompetitive K (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) + 2 + ε K) := by
  rcases fracPrimalDualAlg_asymptotic_competitive with ⟨ε, hε, hcomp⟩
  refine ⟨ε, hε, fun K hK => ?_⟩
  rw [isRandCompetitive_iff]
  intro spec
  refine ⟨randPrimalDualAlg hK spec, ?_⟩
  rw [RandOnlineAlg.isCompetitive_iff]
  intro σ
  have h1 := expectedCost_randomizedRoundingAlg_le (fracPrimalDualAlg hK spec) σ
  have h2 := (FracOnlineAlg.isCompetitive_iff _ _).mp (hcomp K hK spec) σ
  have h3 : (fracPrimalDualAlg hK spec).cost σ ≤
      (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) + 2 + ε K) * optInt spec σ := by
    have hratio_nn : 0 ≤ Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) + 2 + ε K := by
      let spec0 : PermitSpec K :=
        ⟨fun _ => 1, fun _ => 1, fun _ => Nat.one_pos, fun _ => one_pos⟩
      have hcomp0 := (FracOnlineAlg.isCompetitive_iff _ _).mp (hcomp K hK spec0) [true]
      have hopt_pos : 0 < optFrac spec0 [true] := by
        have hle := le_optFrac_of_rainy (by omega) spec0 (σ := [true]) (t₀ := ⟨0, by simp⟩) rfl
          (c := 1) (fun _ => le_rfl)
        linarith
      have hcost_nn : 0 ≤ (fracPrimalDualAlg hK spec0).cost [true] := by
        rw [FracOnlineAlg.cost_eq]
        exact fracCost_nonneg _
          ((isFracFeasible_iff _ _ _).mp ((fracPrimalDualAlg hK spec0).feasible [true])).1
      nlinarith
    exact le_trans h2 (mul_le_mul_of_nonneg_left (optFrac_le_optInt (by omega) spec σ) hratio_nn)
  exact le_trans h1 (ENNReal.ofReal_le_ofReal h3)

/-- Theorem 2 (`thm:randomized`) and Lemma `lem:randomizedupperbound` in `Asymptotics.IsBigO` form:
the randomized competitive ratio for online PPP is at most `ln K + ln ln K + O(1)` as `K → ∞`. -/
theorem isRandCompetitive_isBigO :
    ∃ ρ : ℕ → ℝ, (∀ K : ℕ, 2 ≤ K → IsRandCompetitive K (ρ K)) ∧
      (fun K : ℕ => ρ K - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)))) =O[atTop]
        (fun _ : ℕ => (1 : ℝ)) := by
  refine ⟨fracCompetitiveBound, fun K hK => isRandCompetitive_fracCompetitiveBound hK, ?_⟩
  have hlim : Tendsto (fun K : ℕ =>
      fracCompetitiveBound K - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ))))
      atTop (𝓝 1) := by
    have h := tendsto_fracCompetitiveBound_sub.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at h
    exact h.congr fun K => by ring
  exact hlim.isBigO_one ℝ

end Papers.arxiv_2607_08262
