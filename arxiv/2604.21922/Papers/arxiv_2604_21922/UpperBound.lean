module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amatya Sharma, Santhoshini Velusamy,
   "Characterizing Streaming Decidability of CSPs via Non-Redundancy", arXiv:2604.21922,
   https://arxiv.org/abs/2604.21922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2604_21922.Defs

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Streaming Upper Bounds via Non-Redundant Sub-Instances

This module formalizes Section 3 (`main.tex:453-520`) of `arXiv:2604.21922`:

* The greedy redundancy-elimination procedure `reduceNonRedundant` (and its positive counterpart
  `posReduceNonRedundant`) that maintains an equivalent non-redundant sub-instance `K_t ⊆ F_t`
  with `Sat(K_t) = Sat(F_t)`.
* **Theorem `thm:main` (a)** (`main.tex:93, 480-496`): deterministic single-pass streaming
  satisfiability for general `CSP(Γ)` in `O_{q,k}(NRD_n(Γ) log n)` space, with explicit finite-`n`
  space bound `nrd Γ n * Nat.clog 2 (Fintype.card (LangConstraint Γ n) + 1)` and explicit
  constant `C(q, k)` depending only on `q` and `k`.
* **Theorem `thm:main-bool-nolit` (a)** (`main.tex:470, 480-496`): deterministic single-pass
  streaming satisfiability for positive `CSP(Γ)` in `O_{q,k}(posNrd Γ n * log n)` space.
* **Remark (`main.tex:509-518`)**: deterministic single-pass streaming algorithms for exact
  sparsification and streaming enumeration in `O_{q,k}(NRD_n(Γ) log n)` space, together with the
  reduction showing both tasks are at least as hard as streaming satisfiability.

## Main definitions

* `Papers.arxiv_2604_21922.reduceNonRedundant`,
  `Papers.arxiv_2604_21922.posReduceNonRedundant`: greedy deletion of redundant constraints.
* `Papers.arxiv_2604_21922.greedySatAlg`, `Papers.arxiv_2604_21922.posGreedySatAlg`:
  deterministic single-pass streaming satisfiability algorithms.
* `Papers.arxiv_2604_21922.greedySparsifierAlg`, `Papers.arxiv_2604_21922.greedyEnumAlg`:
  deterministic streaming exact sparsification and enumeration algorithms.

## Main results

* `Papers.arxiv_2604_21922.main_upper_bound`: Theorem `thm:main` (a) (`O_{q,k}(NRD_n(Γ) log n)`).
* `Papers.arxiv_2604_21922.main_pos_upper_bound`: Theorem `thm:main-bool-nolit` (a).
* `Papers.arxiv_2604_21922.exact_sparsification_upper_bound`,
  `Papers.arxiv_2604_21922.streaming_enumeration_upper_bound`: Remark (`main.tex:509-518`).
-/

public section

namespace Papers.arxiv_2604_21922

open Cslib.Streaming Finset

/-! ### Subset cardinality and bit-budget helpers -/

/-- The number of subsets of a finite type `α` of cardinality at most `m` is at most
`(Fintype.card α + 1) ^ m`. -/
theorem card_finset_card_le_le_pow {α : Type*} [Fintype α] (m : ℕ) :
    #{K : Finset α | K.card ≤ m} ≤ (Fintype.card α + 1) ^ m := by
  classical
  let enc : {K : Finset α // K.card ≤ m} → (Fin m → Option α) := fun K i => K.1.toList[i.1]?
  have hinj : Function.Injective enc := by
    intro K₁ K₂ h
    apply Subtype.ext
    ext x
    have hmem (K : {K : Finset α // K.card ≤ m}) :
        x ∈ K.1 ↔ ∃ i : Fin m, enc K i = some x := by
      rw [← Finset.mem_toList, List.mem_iff_getElem?]
      constructor
      · rintro ⟨idx, hidx⟩
        have hlt : idx < K.1.toList.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hidx
          cases hidx
        have hltm : idx < m := lt_of_lt_of_le hlt (by simpa using K.2)
        exact ⟨⟨idx, hltm⟩, hidx⟩
      · rintro ⟨i, hi⟩
        exact ⟨i.1, hi⟩
    rw [hmem K₁, hmem K₂, h]
  calc #{K : Finset α | K.card ≤ m}
      = Fintype.card {K : Finset α // K.card ≤ m} := (Fintype.card_subtype _).symm
    _ ≤ Fintype.card (Fin m → Option α) := Fintype.card_le_of_injective enc hinj
    _ = (Fintype.card α + 1) ^ m := by
        rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]

/-- Upper bound `Nat.clog 2 n ≤ 2 * Real.log n / Real.log 2` for `n ≥ 2`. -/
theorem nat_clog_two_le_two_mul_log_div {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 2 * (Real.log n / Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hclog_pos : 1 ≤ Nat.clog 2 n := by
    have : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    omega
  have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
    by_contra hge
    push Not at hge
    have hle : Nat.clog 2 n ≤ Nat.clog 2 n - 1 := Nat.clog_le_of_le_pow hge
    omega
  have hlt_real : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < (n : ℝ) := by exact_mod_cast hlt
  have hlog_lt : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 < Real.log n := by
    have h := Real.log_lt_log (by positivity) hlt_real
    simpa [Real.log_pow] using h
  have hsub : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub hclog_pos, Nat.cast_one]
  have hlog_ge : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  rw [hsub] at hlog_lt
  rw [mul_div_assoc', le_div_iff₀ hlog2_pos]
  linarith

/-- Explicit logarithmic bound on the bit length of one general constraint for `n ≥ 2`. -/
theorem clog_card_langConstraint_le {q k : ℕ} [NeZero q] (Γ : Language q k) {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 (Fintype.card (LangConstraint Γ n) + 1) : ℝ) ≤
      (((q ^ k + k * Nat.clog 2 q + 1 + 2 * k : ℕ) : ℝ) / Real.log 2) * Real.log n := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΓ_le : Γ.card ≤ 2 ^ (q ^ k) := by
    calc Γ.card ≤ Fintype.card (Relation q k) := card_le_univ Γ
      _ = 2 ^ Fintype.card (Fin k → ZMod q) := Fintype.card_finset
      _ = 2 ^ (q ^ k) := by rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hq_le : q ≤ 2 ^ Nat.clog 2 q := Nat.le_pow_clog (by norm_num) q
  have hqk_le : q ^ k ≤ 2 ^ (k * Nat.clog 2 q) := by
    calc q ^ k ≤ (2 ^ Nat.clog 2 q) ^ k := Nat.pow_le_pow_left hq_le k
      _ = 2 ^ (k * Nat.clog 2 q) := by rw [← pow_mul, mul_comm]
  have hn_le : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have hnk_le : n ^ k ≤ 2 ^ (k * Nat.clog 2 n) := by
    calc n ^ k ≤ (2 ^ Nat.clog 2 n) ^ k := Nat.pow_le_pow_left hn_le k
      _ = 2 ^ (k * Nat.clog 2 n) := by rw [← pow_mul, mul_comm]
  have hcard_le : Fintype.card (LangConstraint Γ n) + 1 ≤
      2 ^ (q ^ k + k * Nat.clog 2 q + k * Nat.clog 2 n + 1) := by
    have hprod : Fintype.card (LangConstraint Γ n) ≤
        2 ^ (q ^ k + k * Nat.clog 2 q + k * Nat.clog 2 n) := by
      rw [card_langConstraint, pow_add, pow_add]
      calc Γ.card * n ^ k * q ^ k = Γ.card * q ^ k * n ^ k := by ring
        _ ≤ 2 ^ (q ^ k) * 2 ^ (k * Nat.clog 2 q) * 2 ^ (k * Nat.clog 2 n) :=
            Nat.mul_le_mul (Nat.mul_le_mul hΓ_le hqk_le) hnk_le
    have h1 : 1 ≤ 2 ^ (q ^ k + k * Nat.clog 2 q + k * Nat.clog 2 n) := Nat.one_le_two_pow
    rw [pow_succ, mul_two]
    omega
  have hclog_le : Nat.clog 2 (Fintype.card (LangConstraint Γ n) + 1) ≤
      q ^ k + k * Nat.clog 2 q + k * Nat.clog 2 n + 1 :=
    Nat.clog_le_of_le_pow hcard_le
  have hclog_real : (Nat.clog 2 (Fintype.card (LangConstraint Γ n) + 1) : ℝ) ≤
      (q ^ k + k * Nat.clog 2 q + 1 : ℕ) + (k : ℝ) * (Nat.clog 2 n : ℝ) := by
    have h : (Nat.clog 2 (Fintype.card (LangConstraint Γ n) + 1) : ℝ) ≤
        ((q ^ k + k * Nat.clog 2 q + k * Nat.clog 2 n + 1 : ℕ) : ℝ) := by exact_mod_cast hclog_le
    push_cast at h ⊢
    linarith
  have hlogn_ge : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hone_le : (1 : ℝ) ≤ Real.log n / Real.log 2 := (one_le_div hlog2_pos).2 hlogn_ge
  have hclogn := nat_clog_two_le_two_mul_log_div hn
  have hc1 : ((q ^ k + k * Nat.clog 2 q + 1 : ℕ) : ℝ) ≤
      ((q ^ k + k * Nat.clog 2 q + 1 : ℕ) : ℝ) * (Real.log n / Real.log 2) := by
    have hnonneg : (0 : ℝ) ≤ ((q ^ k + k * Nat.clog 2 q + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hone_le hnonneg
  have hc2 : (k : ℝ) * (Nat.clog 2 n : ℝ) ≤ (k : ℝ) * (2 * (Real.log n / Real.log 2)) :=
    mul_le_mul_of_nonneg_left hclogn (Nat.cast_nonneg k)
  calc (Nat.clog 2 (Fintype.card (LangConstraint Γ n) + 1) : ℝ)
      ≤ ((q ^ k + k * Nat.clog 2 q + 1 : ℕ) : ℝ) + (k : ℝ) * (Nat.clog 2 n : ℝ) := hclog_real
    _ ≤ ((q ^ k + k * Nat.clog 2 q + 1 : ℕ) : ℝ) * (Real.log n / Real.log 2) +
          (k : ℝ) * (2 * (Real.log n / Real.log 2)) := add_le_add hc1 hc2
    _ = (((q ^ k + k * Nat.clog 2 q + 1 + 2 * k : ℕ) : ℝ) / Real.log 2) * Real.log n := by
        push_cast; ring

/-- Explicit logarithmic bound on the bit length of one positive constraint for `n ≥ 2`. -/
theorem clog_card_posConstraint_le {q k : ℕ} [NeZero q] (Γ : Language q k) {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 (Fintype.card (PosConstraint Γ n) + 1) : ℝ) ≤
      (((q ^ k + k * Nat.clog 2 q + 1 + 2 * k : ℕ) : ℝ) / Real.log 2) * Real.log n := by
  have hle : Fintype.card (PosConstraint Γ n) ≤ Fintype.card (LangConstraint Γ n) :=
    Fintype.card_le_of_injective _ PosConstraint.toLangConstraint.injective
  have hclog : Nat.clog 2 (Fintype.card (PosConstraint Γ n) + 1) ≤
      Nat.clog 2 (Fintype.card (LangConstraint Γ n) + 1) :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right hle 1)
  exact (Nat.cast_le.2 hclog).trans (clog_card_langConstraint_le Γ hn)

/-! ### Greedy redundancy elimination for general CSPs (`main.tex:480-496`) -/

/-- Repeatedly deletes redundant constraints from an instance `I` until a non-redundant
sub-instance remains (`main.tex:483`). -/
noncomputable def reduceNonRedundant {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (I : Finset (LangConstraint Γ n)) : Finset (LangConstraint Γ n) :=
  if h : (I.filter (Redundant I)).Nonempty then
    have _hlt : (I.erase h.choose).card < I.card :=
      card_erase_lt_of_mem (mem_filter.1 h.choose_spec).1
    reduceNonRedundant (I.erase h.choose)
  else I
termination_by I.card

/-- `reduceNonRedundant I` is a sub-instance of `I`, has the same satisfying set as `I`, and is
non-redundant (`main.tex:483-488`). -/
theorem reduceNonRedundant_spec {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (I : Finset (LangConstraint Γ n)) :
    reduceNonRedundant I ⊆ I ∧
      satSet (reduceNonRedundant I) = satSet I ∧
      NonRedundant (reduceNonRedundant I) := by
  induction hcard : I.card using Nat.strong_induction_on generalizing I with
  | ind m ih =>
    rw [reduceNonRedundant]
    split_ifs with h
    · have hmem : h.choose ∈ I := (mem_filter.1 h.choose_spec).1
      have hred : Redundant I h.choose := (mem_filter.1 h.choose_spec).2
      have hlt : (I.erase h.choose).card < m := hcard ▸ card_erase_lt_of_mem hmem
      obtain ⟨hsub, hsat, hnr⟩ := ih _ hlt (I.erase h.choose) rfl
      exact ⟨hsub.trans (erase_subset _ _), hsat.trans hred, hnr⟩
    · refine ⟨Subset.rfl, rfl, ?_⟩
      intro c hc hrc
      exact h ⟨c, mem_filter.2 ⟨hc, hrc⟩⟩

/-- Deterministic single-pass streaming algorithm for exact sparsification of general `CSP(Γ)`
(`main.tex:481-496, 509-518`): maintains an equivalent non-redundant sub-instance. -/
noncomputable def greedySparsifierAlg {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ) :
    Algorithm (Finset (LangConstraint Γ n)) (LangConstraint Γ n)
      (Finset (LangConstraint Γ n)) where
  init := ∅
  update K c := reduceNonRedundant (insert c K)
  output K := K

/-- Deterministic single-pass streaming algorithm for satisfiability of general `CSP(Γ)`
(`main.tex:481-496`). -/
noncomputable def greedySatAlg {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ) :
    Algorithm (Finset (LangConstraint Γ n)) (LangConstraint Γ n) Bool where
  init := ∅
  update K c := reduceNonRedundant (insert c K)
  output K := decide (Satisfiable K)

/-- Deterministic single-pass streaming algorithm for enumeration of general `CSP(Γ)`
(`main.tex:509-518`). -/
noncomputable def greedyEnumAlg {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ) :
    Algorithm (Finset (LangConstraint Γ n)) (LangConstraint Γ n) (Finset (Fin n → ZMod q)) where
  init := ∅
  update K c := reduceNonRedundant (insert c K)
  output K := satSet K

private theorem foldl_reduceNonRedundant_inv {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (s : List (LangConstraint Γ n)) (K F : Finset (LangConstraint Γ n))
    (hsub : K ⊆ F) (hsat : satSet K = satSet F) (hnr : NonRedundant K) :
    let K' := s.foldl (fun acc c => reduceNonRedundant (insert c acc)) K
    K' ⊆ F ∪ s.toFinset ∧ satSet K' = satSet (F ∪ s.toFinset) ∧ NonRedundant K' := by
  induction s generalizing K F with
  | nil => simpa using ⟨hsub, hsat, hnr⟩
  | cons c rest ih =>
    simp only [List.foldl_cons, List.toFinset_cons]
    obtain ⟨hsub1, hsat1, hnr1⟩ := reduceNonRedundant_spec (insert c K)
    have hsub' : reduceNonRedundant (insert c K) ⊆ insert c F :=
      hsub1.trans (insert_subset_insert c hsub)
    have hsat' : satSet (reduceNonRedundant (insert c K)) = satSet (insert c F) := by
      rw [hsat1, satSet_insert, satSet_insert, hsat]
    have hres := ih (reduceNonRedundant (insert c K)) (insert c F) hsub' hsat' hnr1
    have hunion : insert c F ∪ rest.toFinset = F ∪ insert c rest.toFinset := by
      ext x; simp
    rwa [hunion] at hres

/-- Core invariant of the greedy streaming algorithm (`main.tex:481-488`): after reading any
stream `s`, the stored state `K` is a non-redundant sub-instance of `s.toFinset` with
`satSet K = satSet s.toFinset`. -/
theorem state_greedySatAlg_inv {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ)
    (s : List (LangConstraint Γ n)) :
    let K := (greedySatAlg Γ n).state s
    K ⊆ s.toFinset ∧ satSet K = satSet s.toFinset ∧ NonRedundant K := by
  have h := foldl_reduceNonRedundant_inv s ∅ ∅ Subset.rfl rfl nonRedundant_empty
  simpa [Algorithm.state, Algorithm.stateFrom, greedySatAlg] using h

/-- `greedySatAlg Γ n` decides satisfiability of every stream deterministically. -/
theorem run_greedySatAlg {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ)
    (s : List (LangConstraint Γ n)) :
    (greedySatAlg Γ n).run s = decide (Satisfiable s.toFinset) := by
  have ⟨_, hsat, _⟩ := state_greedySatAlg_inv Γ n s
  change decide (Satisfiable ((greedySatAlg Γ n).state s)) = decide (Satisfiable s.toFinset)
  simp only [satisfiable_iff_satSet_nonempty, hsat]

/-- Concrete space bound for `greedySatAlg Γ n` on streams of arbitrary length `L`. -/
theorem spaceLE_greedySatAlg {q k : ℕ} [NeZero q] (Γ : Language q k) (n L : ℕ) :
    (greedySatAlg Γ n).SpaceLE L
      (nrd Γ n * Nat.clog 2 (Fintype.card (LangConstraint Γ n) + 1)) := by
  let T : Finset (Finset (LangConstraint Γ n)) := univ.filter fun K => K.card ≤ nrd Γ n
  refine Algorithm.spaceLE_of_subset_finset (T := T) ?_ ?_
  · rintro K ⟨s, -, rfl⟩
    have ⟨_, _, hnr⟩ := state_greedySatAlg_inv Γ n s
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, card_le_nrd hnr⟩)
  · calc T.card ≤ (Fintype.card (LangConstraint Γ n) + 1) ^ nrd Γ n :=
          card_finset_card_le_le_pow (nrd Γ n)
      _ ≤ (2 ^ Nat.clog 2 (Fintype.card (LangConstraint Γ n) + 1)) ^ nrd Γ n :=
          Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) _
      _ = 2 ^ (nrd Γ n * Nat.clog 2 (Fintype.card (LangConstraint Γ n) + 1)) := by
          rw [← pow_mul, mul_comm]

/-- **Theorem `thm:main` (a)** (`main.tex:93, 480-496`): for every constraint language `Γ` of
`k`-ary relations over `ZMod q`, there exists a constant `C` depending only on `q` and `k` such
that for every `n ≥ 2` there is a deterministic single-pass streaming algorithm deciding
satisfiability of `CSP(Γ)` on all finite streams using `b` bits of space with
`b ≤ C * NRD_n(Γ) * log n`. -/
theorem main_upper_bound {q k : ℕ} [NeZero q] (Γ : Language q k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ b : ℕ, (b : ℝ) ≤ C * (nrd Γ n : ℝ) * Real.log n ∧
        (∀ s : List (LangConstraint Γ n), streamSatRel Γ n s ((greedySatAlg Γ n).run s)) ∧
        (∀ L : ℕ, (greedySatAlg Γ n).SpaceLE L b) := by
  let C : ℝ := ((q ^ k + k * Nat.clog 2 q + 1 + 2 * k : ℕ) : ℝ) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := by
    refine div_pos ?_ hlog2_pos
    exact_mod_cast (show 0 < q ^ k + k * Nat.clog 2 q + 1 + 2 * k by omega)
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  let b := nrd Γ n * Nat.clog 2 (Fintype.card (LangConstraint Γ n) + 1)
  refine ⟨b, ?_, run_greedySatAlg Γ n, spaceLE_greedySatAlg Γ n⟩
  have hclog := clog_card_langConstraint_le Γ hn
  calc (b : ℝ)
      = (nrd Γ n : ℝ) * (Nat.clog 2 (Fintype.card (LangConstraint Γ n) + 1) : ℝ) := by
        simp [b]
    _ ≤ (nrd Γ n : ℝ) * (C * Real.log n) :=
        mul_le_mul_of_nonneg_left hclog (Nat.cast_nonneg _)
    _ = C * (nrd Γ n : ℝ) * Real.log n := by ring

/-- Workspace observation in the proof of Theorem `thm:main` (a) (`main.tex:492`): for any
non-trivial `Γ`, `n ≤ k * nrd Γ n + k`, so brute-force `O_q(n)` redundancy-checking workspace
fits within `O_{q,k}(NRD_n(Γ))`. -/
theorem workspace_le_of_nonTrivial {q k : ℕ} [NeZero q] {Γ : Language q k}
    (hΓ : Γ.NonTrivial) (n : ℕ) : n ≤ k * nrd Γ n + k := by
  have hk : 0 < k := Language.arity_pos_of_nonTrivial hΓ
  have hdiv : n / k ≤ nrd Γ n := div_le_nrd_of_nonTrivial hΓ n
  have hmod : n % k < k := Nat.mod_lt n hk
  have hdecomp : k * (n / k) + n % k = n := Nat.div_add_mod n k
  have hmul : k * (n / k) ≤ k * nrd Γ n := Nat.mul_le_mul_left k hdiv
  omega

/-! ### Exact sparsification and streaming enumeration (`main.tex:509-518`) -/

/-- **Remark (`main.tex:509-518`) — Exact sparsification upper bound**: `greedySparsifierAlg Γ n`
deterministically solves single-pass streaming exact sparsification in
`O_{q,k}(NRD_n(Γ) log n)` space. -/
theorem exact_sparsification_upper_bound {q k : ℕ} [NeZero q] (Γ : Language q k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ b : ℕ, (b : ℝ) ≤ C * (nrd Γ n : ℝ) * Real.log n ∧
        (∀ s : List (LangConstraint Γ n),
          streamExactSparsifierRel Γ n s ((greedySparsifierAlg Γ n).run s)) ∧
        (∀ L : ℕ, (greedySparsifierAlg Γ n).SpaceLE L b) := by
  obtain ⟨C, hC_pos, hmain⟩ := main_upper_bound Γ
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  obtain ⟨b, hb_le, -, hspace⟩ := hmain n hn
  refine ⟨b, hb_le, fun s => ?_, fun L => ?_⟩
  · have hinv := state_greedySatAlg_inv Γ n s
    exact ⟨hinv.1, hinv.2.1⟩
  · exact hspace L

/-- **Remark (`main.tex:509-518`) — Streaming enumeration upper bound**: `greedyEnumAlg Γ n`
deterministically solves single-pass streaming enumeration in `O_{q,k}(NRD_n(Γ) log n)` space. -/
theorem streaming_enumeration_upper_bound {q k : ℕ} [NeZero q] (Γ : Language q k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ b : ℕ, (b : ℝ) ≤ C * (nrd Γ n : ℝ) * Real.log n ∧
        (∀ s : List (LangConstraint Γ n),
          streamEnumRel Γ n s ((greedyEnumAlg Γ n).run s)) ∧
        (∀ L : ℕ, (greedyEnumAlg Γ n).SpaceLE L b) := by
  obtain ⟨C, hC_pos, hmain⟩ := main_upper_bound Γ
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  obtain ⟨b, hb_le, -, hspace⟩ := hmain n hn
  refine ⟨b, hb_le, fun s => ?_, fun L => ?_⟩
  · exact (state_greedySatAlg_inv Γ n s).2.1
  · exact hspace L

/-! ### Greedy redundancy elimination for positive CSPs (`main.tex:470, 480-500`) -/

/-- Repeatedly deletes redundant positive constraints until a non-redundant positive sub-instance
remains. -/
noncomputable def posReduceNonRedundant {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (I : Finset (PosConstraint Γ n)) : Finset (PosConstraint Γ n) :=
  if h : (I.filter (PosRedundant I)).Nonempty then
    have _hlt : (I.erase h.choose).card < I.card :=
      card_erase_lt_of_mem (mem_filter.1 h.choose_spec).1
    posReduceNonRedundant (I.erase h.choose)
  else I
termination_by I.card

/-- `posReduceNonRedundant I` is a non-redundant positive sub-instance of `I` with the same
satisfying set. -/
theorem posReduceNonRedundant_spec {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (I : Finset (PosConstraint Γ n)) :
    posReduceNonRedundant I ⊆ I ∧
      posSatSet (posReduceNonRedundant I) = posSatSet I ∧
      PosNonRedundant (posReduceNonRedundant I) := by
  induction hcard : I.card using Nat.strong_induction_on generalizing I with
  | ind m ih =>
    rw [posReduceNonRedundant]
    split_ifs with h
    · have hmem : h.choose ∈ I := (mem_filter.1 h.choose_spec).1
      have hred : PosRedundant I h.choose := (mem_filter.1 h.choose_spec).2
      have hlt : (I.erase h.choose).card < m := hcard ▸ card_erase_lt_of_mem hmem
      obtain ⟨hsub, hsat, hnr⟩ := ih _ hlt (I.erase h.choose) rfl
      exact ⟨hsub.trans (erase_subset _ _), hsat.trans hred, hnr⟩
    · refine ⟨Subset.rfl, rfl, ?_⟩
      intro c hc hrc
      exact h ⟨c, mem_filter.2 ⟨hc, hrc⟩⟩

/-- Deterministic single-pass streaming algorithm for positive `CSP(Γ)` satisfiability
(`main.tex:470, 480-500`). -/
noncomputable def posGreedySatAlg {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ) :
    Algorithm (Finset (PosConstraint Γ n)) (PosConstraint Γ n) Bool where
  init := ∅
  update K c := posReduceNonRedundant (insert c K)
  output K := decide (PosSatisfiable K)

private theorem foldl_posReduceNonRedundant_inv {q k n : ℕ} [NeZero q] {Γ : Language q k}
    (s : List (PosConstraint Γ n)) (K F : Finset (PosConstraint Γ n))
    (hsub : K ⊆ F) (hsat : posSatSet K = posSatSet F) (hnr : PosNonRedundant K) :
    let K' := s.foldl (fun acc c => posReduceNonRedundant (insert c acc)) K
    K' ⊆ F ∪ s.toFinset ∧ posSatSet K' = posSatSet (F ∪ s.toFinset) ∧ PosNonRedundant K' := by
  induction s generalizing K F with
  | nil => simpa using ⟨hsub, hsat, hnr⟩
  | cons c rest ih =>
    simp only [List.foldl_cons, List.toFinset_cons]
    obtain ⟨hsub1, hsat1, hnr1⟩ := posReduceNonRedundant_spec (insert c K)
    have hsub' : posReduceNonRedundant (insert c K) ⊆ insert c F :=
      hsub1.trans (insert_subset_insert c hsub)
    have hsat' : posSatSet (posReduceNonRedundant (insert c K)) = posSatSet (insert c F) := by
      rw [hsat1, posSatSet_insert, posSatSet_insert, hsat]
    have hres := ih (posReduceNonRedundant (insert c K)) (insert c F) hsub' hsat' hnr1
    have hunion : insert c F ∪ rest.toFinset = F ∪ insert c rest.toFinset := by
      ext x; simp
    rwa [hunion] at hres

theorem state_posGreedySatAlg_inv {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ)
    (s : List (PosConstraint Γ n)) :
    let K := (posGreedySatAlg Γ n).state s
    K ⊆ s.toFinset ∧ posSatSet K = posSatSet s.toFinset ∧ PosNonRedundant K := by
  have h := foldl_posReduceNonRedundant_inv s ∅ ∅ Subset.rfl rfl posNonRedundant_empty
  simpa [Algorithm.state, Algorithm.stateFrom, posGreedySatAlg] using h

theorem run_posGreedySatAlg {q k : ℕ} [NeZero q] (Γ : Language q k) (n : ℕ)
    (s : List (PosConstraint Γ n)) :
    (posGreedySatAlg Γ n).run s = decide (PosSatisfiable s.toFinset) := by
  have ⟨_, hsat, _⟩ := state_posGreedySatAlg_inv Γ n s
  change decide (PosSatisfiable ((posGreedySatAlg Γ n).state s)) =
    decide (PosSatisfiable s.toFinset)
  simp only [posSatisfiable_iff_posSatSet_nonempty, hsat]

theorem spaceLE_posGreedySatAlg {q k : ℕ} [NeZero q] (Γ : Language q k) (n L : ℕ) :
    (posGreedySatAlg Γ n).SpaceLE L
      (posNrd Γ n * Nat.clog 2 (Fintype.card (PosConstraint Γ n) + 1)) := by
  let T : Finset (Finset (PosConstraint Γ n)) := univ.filter fun K => K.card ≤ posNrd Γ n
  refine Algorithm.spaceLE_of_subset_finset (T := T) ?_ ?_
  · rintro K ⟨s, -, rfl⟩
    have ⟨_, _, hnr⟩ := state_posGreedySatAlg_inv Γ n s
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, card_le_posNrd hnr⟩)
  · calc T.card ≤ (Fintype.card (PosConstraint Γ n) + 1) ^ posNrd Γ n :=
          card_finset_card_le_le_pow (posNrd Γ n)
      _ ≤ (2 ^ Nat.clog 2 (Fintype.card (PosConstraint Γ n) + 1)) ^ posNrd Γ n :=
          Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) _
      _ = 2 ^ (posNrd Γ n * Nat.clog 2 (Fintype.card (PosConstraint Γ n) + 1)) := by
          rw [← pow_mul, mul_comm]

/-- **Theorem `thm:main-bool-nolit` (a)** (`main.tex:470, 480-500`), stated for arbitrary finite
domain `q` (and in particular `q = 2` for positive Boolean CSPs): there exists a constant `C`
depending only on `q` and `k` such that for every `n ≥ 2`, `posGreedySatAlg Γ n` decides positive
`CSP(Γ)` satisfiability deterministically in `b ≤ C * posNrd Γ n * log n` space. -/
theorem main_pos_upper_bound {q k : ℕ} [NeZero q] (Γ : Language q k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ b : ℕ, (b : ℝ) ≤ C * (posNrd Γ n : ℝ) * Real.log n ∧
        (∀ s : List (PosConstraint Γ n), posStreamSatRel Γ n s ((posGreedySatAlg Γ n).run s)) ∧
        (∀ L : ℕ, (posGreedySatAlg Γ n).SpaceLE L b) := by
  let C : ℝ := ((q ^ k + k * Nat.clog 2 q + 1 + 2 * k : ℕ) : ℝ) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := by
    refine div_pos ?_ hlog2_pos
    exact_mod_cast (show 0 < q ^ k + k * Nat.clog 2 q + 1 + 2 * k by omega)
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  let b := posNrd Γ n * Nat.clog 2 (Fintype.card (PosConstraint Γ n) + 1)
  refine ⟨b, ?_, run_posGreedySatAlg Γ n, spaceLE_posGreedySatAlg Γ n⟩
  have hclog := clog_card_posConstraint_le Γ hn
  calc (b : ℝ)
      = (posNrd Γ n : ℝ) * (Nat.clog 2 (Fintype.card (PosConstraint Γ n) + 1) : ℝ) := by
        simp [b]
    _ ≤ (posNrd Γ n : ℝ) * (C * Real.log n) :=
        mul_le_mul_of_nonneg_left hclog (Nat.cast_nonneg _)
    _ = C * (posNrd Γ n : ℝ) * Real.log n := by ring

end Papers.arxiv_2604_21922
