module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Boehmer, "Submodular Max-Min
   Allocation under Identical Valuations", arXiv:2604.12417v1, https://arxiv.org/abs/2604.12417v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12417.TightnessLift
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B (Part 2): Sylvester Sequence Tightness Family for Algorithm 1

This module formalizes the Sylvester-sequence tightness construction (`main.tex:880-910`) of
Kimon Boehmer, *Submodular Max-Min Allocation under Identical Valuations* (`arXiv:2604.12417`):

- Sylvester sequence `sylvester` (`s_1 = 2, s_2 = 3, s_3 = 7, s_4 = 43, ...`) with exact
  product/divisibility and Egyptian-fraction identities (`sylvester_sub_one_eq_prod`,
  `sum_inv_sylvester`, `sylvesterPartialSum_lt_two`, `sylvesterPartialSum_four`);
- `theorem_sylvester_tightness` (`main.tex:880-909`): for every `N ≥ 1`, exhibits a finite
  monotone submodular max-min instance with `optMin ≥ 5` on which Algorithm 1 can achieve ratio at
  most `(2 + S_N) / (4 + 3 * S_N)` for **every** threshold `τ > 0`, where
  `S_N = ∑_{i=1}^N 1 / (s_i - 1)`;
- `theorem_sylvester_tightness_four`: concrete `N = 4` upper bound `≤ 155 / 381 < 407 / 1000`.
-/

public section

namespace Papers.arxiv_2604_12417

open Cslib.Algorithms.Lean.Submodular

/-! ### Sylvester Sequence (`main.tex:881, 895-909`) -/

section SylvesterFamily

/-- Sylvester's sequence (`main.tex:881`), 0-indexed: `s_0 = 2, s_1 = 3, s_2 = 7, s_3 = 43, ...`
satisfying `sylvester n = 1 + ∏_{i < n} sylvester i`. -/
def sylvester : ℕ → ℕ
  | 0 => 2
  | n + 1 => (sylvester n - 1) * sylvester n + 1

/-- Every term of Sylvester's sequence satisfies `2 ≤ sylvester n`. -/
theorem sylvester_ge_two (n : ℕ) : 2 ≤ sylvester n := by
  induction n with
  | zero => simp [sylvester]
  | succ n ih =>
    simp only [sylvester]
    have h1 : 1 ≤ sylvester n - 1 := by omega
    have h2 : 1 * 2 ≤ (sylvester n - 1) * sylvester n := Nat.mul_le_mul h1 ih
    omega

/-- For `n ≥ 1`, Sylvester's sequence satisfies `3 ≤ sylvester n`. -/
theorem sylvester_ge_three {n : ℕ} (hn : 1 ≤ n) : 3 ≤ sylvester n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [sylvester]
  have h2 := sylvester_ge_two k
  have h1 : 1 ≤ sylvester k - 1 := by omega
  have hmul : 1 * 2 ≤ (sylvester k - 1) * sylvester k := Nat.mul_le_mul h1 h2
  omega

/-- Sylvester's sequence is strictly increasing. -/
theorem sylvester_strictMono : StrictMono sylvester := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  simp only [sylvester]
  have h2 := sylvester_ge_two n
  have h1 : 1 ≤ sylvester n - 1 := by omega
  have hmul : 1 * sylvester n ≤ (sylvester n - 1) * sylvester n := Nat.mul_le_mul_right _ h1
  omega

/-- Product identity: `sylvester n - 1 = ∏ i ∈ Finset.range n, sylvester i` (`main.tex:881`). -/
theorem sylvester_sub_one_eq_prod (n : ℕ) :
    sylvester n - 1 = ∏ i ∈ Finset.range n, sylvester i := by
  induction n with
  | zero => simp [sylvester]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    simp [sylvester]

/-- Divisibility property: `sylvester i ∣ sylvester n - 1` for every `i < n`. -/
theorem sylvester_dvd_sub_one {i n : ℕ} (hin : i < n) :
    sylvester i ∣ sylvester n - 1 := by
  rw [sylvester_sub_one_eq_prod]
  exact Finset.dvd_prod_of_mem sylvester (Finset.mem_range.mpr hin)

/-- Egyptian-fraction identity (`main.tex:896`):
`∑ i ∈ Finset.range n, 1 / s_i = 1 - 1 / (s_n - 1)`. -/
theorem sum_inv_sylvester (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℝ) / (sylvester i : ℝ) =
      1 - 1 / ((sylvester n - 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp [sylvester]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hge2 : 2 ≤ sylvester n := sylvester_ge_two n
    have hpos1 : (0 : ℝ) < ((sylvester n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < sylvester n - 1)
    have hpos2 : (0 : ℝ) < (sylvester n : ℝ) := by
      exact_mod_cast (by omega : 0 < sylvester n)
    have hnext : ((sylvester (n + 1) - 1 : ℕ) : ℝ) =
        ((sylvester n - 1 : ℕ) : ℝ) * (sylvester n : ℝ) := by
      have hnat : sylvester (n + 1) - 1 = (sylvester n - 1) * sylvester n := by simp [sylvester]
      exact_mod_cast hnat
    have hsub : ((sylvester n - 1 : ℕ) : ℝ) = (sylvester n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ sylvester n), Nat.cast_one]
    rw [hnext]
    field_simp
    linarith

/-- Partial sum `S_N := ∑_{i=0}^{N-1} 1 / (s_i - 1)` (`main.tex:906`). -/
noncomputable def sylvesterPartialSum (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, (1 : ℝ) / ((sylvester i - 1 : ℕ) : ℝ)

/-- For `N ≥ 1`, `1 ≤ sylvesterPartialSum N`. -/
theorem sylvesterPartialSum_ge_one {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ sylvesterPartialSum N := by
  unfold sylvesterPartialSum
  have h0 : (0 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr hN
  have hterm : (1 : ℝ) / ((sylvester 0 - 1 : ℕ) : ℝ) = 1 := by simp [sylvester]
  calc (1 : ℝ) = (1 : ℝ) / ((sylvester 0 - 1 : ℕ) : ℝ) := hterm.symm
    _ ≤ ∑ i ∈ Finset.range N, (1 : ℝ) / ((sylvester i - 1 : ℕ) : ℝ) :=
      Finset.single_le_sum (f := fun i ↦ (1 : ℝ) / ((sylvester i - 1 : ℕ) : ℝ))
        (fun i _ ↦ by positivity) h0

/-- For every `N`, `sylvesterPartialSum N < 2`. -/
theorem sylvesterPartialSum_lt_two (N : ℕ) :
    sylvesterPartialSum N < 2 := by
  cases N with
  | zero => simp [sylvesterPartialSum]
  | succ n =>
    unfold sylvesterPartialSum
    rw [Finset.sum_range_succ']
    have h0 : (1 : ℝ) / ((sylvester 0 - 1 : ℕ) : ℝ) = 1 := by simp [sylvester]
    rw [h0]
    have hbound : ∑ k ∈ Finset.range n, (1 : ℝ) / ((sylvester (k + 1) - 1 : ℕ) : ℝ) ≤
        (3 / 2) * ∑ k ∈ Finset.range n, (1 : ℝ) / (sylvester (k + 1) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hge3 : 3 ≤ sylvester (k + 1) := sylvester_ge_three (Nat.succ_pos k)
      have hp1 : (0 : ℝ) < ((sylvester (k + 1) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < sylvester (k + 1) - 1)
      have hp2 : (0 : ℝ) < (sylvester (k + 1) : ℝ) := by
        exact_mod_cast (by omega : 0 < sylvester (k + 1))
      have hsub : ((sylvester (k + 1) - 1 : ℕ) : ℝ) = (sylvester (k + 1) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ sylvester (k + 1)), Nat.cast_one]
      have hge3r : (3 : ℝ) ≤ (sylvester (k + 1) : ℝ) := by exact_mod_cast hge3
      rw [mul_one_div, div_le_div_iff₀ hp1 (by positivity)]
      linarith
    have hsum_inv : ∑ k ∈ Finset.range n, (1 : ℝ) / (sylvester (k + 1) : ℝ) =
        1 / 2 - 1 / ((sylvester (n + 1) - 1 : ℕ) : ℝ) := by
      have h := sum_inv_sylvester (n + 1)
      rw [Finset.sum_range_succ'] at h
      have hs0 : (1 : ℝ) / (sylvester 0 : ℝ) = 1 / 2 := by simp [sylvester]
      linarith
    have hpos_last : (0 : ℝ) < 1 / ((sylvester (n + 1) - 1 : ℕ) : ℝ) := by
      have h2 := sylvester_ge_two (n + 1)
      have hsub_pos : (0 : ℝ) < ((sylvester (n + 1) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < sylvester (n + 1) - 1)
      positivity
    linarith

/-- Concrete value `S_4 = 71 / 42` (`s_1 = 2, s_2 = 3, s_3 = 7, s_4 = 43`). -/
theorem sylvesterPartialSum_four : sylvesterPartialSum 4 = 71 / 42 := by
  unfold sylvesterPartialSum
  simp [Finset.sum_range_succ, sylvester]
  norm_num

/-- Integer block-count identity (`main.tex:895`):
`∑ i ∈ Finset.range n, (sylvester n - 1) / sylvester i = (sylvester n - 1) - 1`. -/
private theorem sum_div_sylvester (n : ℕ) :
    ∑ i ∈ Finset.range n, (sylvester n - 1) / sylvester i = (sylvester n - 1) - 1 := by
  let h := sylvester n - 1
  have hge1 : 1 ≤ h := by have := sylvester_ge_two n; omega
  have hreal : ((∑ i ∈ Finset.range n, h / sylvester i : ℕ) : ℝ) = ((h - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ i ∈ Finset.range n, ((h / sylvester i : ℕ) : ℝ) =
        (h : ℝ) * ((1 : ℝ) / (sylvester i : ℝ)) := fun i hi ↦ by
      have hdvd : sylvester i ∣ h := sylvester_dvd_sub_one (Finset.mem_range.mp hi)
      obtain ⟨q, hq⟩ := hdvd
      have hs_pos : 0 < sylvester i := by have := sylvester_ge_two i; omega
      have hdiv : h / sylvester i = q := by
        rw [hq, Nat.mul_div_cancel_left q hs_pos]
      have hq_real : (h : ℝ) = (sylvester i : ℝ) * (q : ℝ) := by exact_mod_cast hq
      have hs_ne : (sylvester i : ℝ) ≠ 0 := by exact_mod_cast hs_pos.ne'
      rw [hdiv, hq_real]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_inv_sylvester n]
    have hpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hge1
    rw [Nat.cast_sub hge1, Nat.cast_one]
    change (h : ℝ) * (1 - 1 / (h : ℝ)) = (h : ℝ) - 1
    field_simp
  exact_mod_cast hreal

/-- Helper for indexing into a `flatMap` over `List.finRange m` of constant-length `h` lists. -/
private theorem getElem_flatMap_finRange {α : Type*} (h : ℕ) (hh : 0 < h) :
    ∀ (m : ℕ) (f : Fin m → List α) (_hlen : ∀ i, (f i).length = h)
      (j : ℕ) (hj : j < m * h) (hjL : j < ((List.finRange m).flatMap f).length),
      ((List.finRange m).flatMap f)[j]'hjL =
        (f ⟨j / h, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hj (mul_comm _ _))⟩)[j % h]'(by
          rw [_hlen]; exact Nat.mod_lt j hh) := by
  intro m
  induction m with
  | zero => intro _ _ j hj; simp at hj
  | succ m ihm =>
    intro f hlen j hj hjL
    have hlist : (List.finRange (m + 1)).flatMap f =
        f 0 ++ (List.finRange m).flatMap (fun i ↦ f i.succ) := by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    rw [List.getElem_of_eq hlist hjL]
    by_cases hjh : j < h
    · have hj0 : j / h = 0 := Nat.div_eq_of_lt hjh
      have hjmod : j % h = j := Nat.mod_eq_of_lt hjh
      have hlt0 : j < (f 0).length := by rw [hlen]; exact hjh
      rw [List.getElem_append_left hlt0]
      congr 1
      · exact congrArg f (Fin.ext hj0.symm)
      · exact hjmod.symm
    · have hge : (f 0).length ≤ j := by rw [hlen]; omega
      rw [List.getElem_append_right hge]
      have hj' : j - h < m * h := by
        have : (m + 1) * h = h + m * h := by ring
        omega
      have hsub : j - (f 0).length = j - h := by rw [hlen]
      have hlen_tail : ((List.finRange m).flatMap fun i ↦ f i.succ).length = m * h := by
        simp [List.length_flatMap, hlen, List.map_const']
      have hrec := ihm (fun i ↦ f i.succ) (fun i ↦ hlen i.succ) (j - h) hj' (hlen_tail.symm ▸ hj')
      have hdiv_sub : (j - h) / h + 1 = j / h := by
        have h1 : j = j - h + h := by omega
        conv_rhs => rw [h1]
        rw [Nat.add_div_right _ hh]
      have hmod_sub : (j - h) % h = j % h := by
        have h1 : j = j - h + h := by omega
        conv_rhs => rw [h1]
        rw [Nat.add_mod_right]
      have hstep : ((List.finRange m).flatMap fun i ↦ f i.succ)[j - (f 0).length]'(by
            rw [hsub, hlen_tail]; exact hj') =
          ((List.finRange m).flatMap fun i ↦ f i.succ)[j - h]'(hlen_tail.symm ▸ hj') := by
        congr 1
      have hfin : (⟨(j - h) / h,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hj' (Nat.mul_comm m h))⟩ : Fin m).succ =
          ⟨j / h, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hj (Nat.mul_comm (m + 1) h))⟩ :=
        Fin.ext hdiv_sub
      rw [hstep, hrec]
      simp only [hfin, hmod_sub]

/-- Item type of the Appendix B Sylvester additive instance for parameter `n` (`N = n + 1`). -/
private abbrev SylItem (n : ℕ) : Type :=
  Fin (sylvester n - 1) ⊕
    (Fin 2 × Fin (sylvester n - 1)) ⊕
    (Fin n × Fin (sylvester n - 1)) ⊕
    Option (Fin (sylvester n - 1))

/-- Player type of the Appendix B Sylvester additive instance for parameter `n`. -/
private abbrev SylPlayer (n : ℕ) : Type :=
  Fin (sylvester n - 1) ⊕ Fin (sylvester n - 1)

/-- Parameter `δ = (2 - S_{n+1}) / (4 + 3 * S_{n+1})` for Appendix B (`main.tex:907`). -/
private noncomputable def sylDelta (n : ℕ) : ℝ :=
  (2 - sylvesterPartialSum (n + 1)) / (4 + 3 * sylvesterPartialSum (n + 1))

/-- Item weights of the Appendix B Sylvester additive instance (`main.tex:883-886`). -/
private noncomputable def sylWeight (n : ℕ) : SylItem n → ℝ
  | Sum.inl _ => 2 + sylDelta n
  | Sum.inr (Sum.inl _) => (3 - sylDelta n) / 2
  | Sum.inr (Sum.inr (Sum.inl (i, _))) =>
      (1 + 3 * sylDelta n) / (2 * ((sylvester i.1 - 1 : ℕ) : ℝ))
  | Sum.inr (Sum.inr (Sum.inr _)) =>
      (1 + 3 * sylDelta n) / (2 * ((sylvester n - 1 : ℕ) : ℝ))

private theorem sylDelta_bounds (n : ℕ) : 0 < sylDelta n ∧ sylDelta n ≤ 1 / 7 := by
  unfold sylDelta
  have hS1 : 1 ≤ sylvesterPartialSum (n + 1) := sylvesterPartialSum_ge_one (Nat.succ_pos n)
  have hS2 : sylvesterPartialSum (n + 1) < 2 := sylvesterPartialSum_lt_two (n + 1)
  have hden : 0 < 4 + 3 * sylvesterPartialSum (n + 1) := by linarith
  refine ⟨div_pos (by linarith) hden, ?_⟩
  rw [div_le_iff₀ hden]
  linarith

private theorem sylWeight_pos (n : ℕ) (j : SylItem n) : 0 < sylWeight n j := by
  have ⟨hδ_pos, hδ_le⟩ := sylDelta_bounds n
  have hh_pos : 0 < sylvester n - 1 := by have := sylvester_ge_two n; omega
  rcases j with r | (⟨b, r⟩ | (⟨i, r⟩ | opt))
  · dsimp only [sylWeight]; linarith
  · dsimp only [sylWeight]; linarith
  · dsimp only [sylWeight]
    have h2 := sylvester_ge_two i.1
    have hsub : (0 : ℝ) < ((sylvester i.1 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < sylvester i.1 - 1)
    positivity
  · dsimp only [sylWeight]
    have hsub : (0 : ℝ) < ((sylvester n - 1 : ℕ) : ℝ) := by exact_mod_cast hh_pos
    positivity

private theorem syl_div_lt (n : ℕ) (i : Fin n) (t : Fin (sylvester n - 1)) :
    t.1 / sylvester i.1 < (sylvester n - 1) / sylvester i.1 := by
  have hdvd : sylvester i.1 ∣ sylvester n - 1 := sylvester_dvd_sub_one i.2
  have hs_pos : 0 < sylvester i.1 := by have := sylvester_ge_two i.1; omega
  obtain ⟨q, hq⟩ := hdvd
  have hq_eq : (sylvester n - 1) / sylvester i.1 = q := by
    rw [hq, Nat.mul_div_cancel_left q hs_pos]
  rw [hq_eq]
  have ht : t.1 < sylvester i.1 * q := by rw [← hq]; exact t.2
  exact Nat.div_lt_of_lt_mul ht

/-- Cumulative block offsets `∑_{i < k} (s_n - 1) / s_i`. -/
private def sylOff (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (sylvester n - 1) / sylvester i

/-- Target player index in the second half for Wave-2 block `i`, item `t`. -/
private def sylBlockTarget (n : ℕ) (i : Fin n) (t : Fin (sylvester n - 1)) :
    Fin (sylvester n - 1) :=
  ⟨sylOff n i.1 + t.1 / sylvester i.1, by
    have h1 := syl_div_lt n i t
    have hle : sylOff n (i.1 + 1) ≤ sylOff n n :=
      Finset.sum_le_sum_of_subset (Finset.range_mono i.2)
    have hstep : sylOff n (i.1 + 1) = sylOff n i.1 + (sylvester n - 1) / sylvester i.1 :=
      Finset.sum_range_succ _ i.1
    have hn : sylOff n n = (sylvester n - 1) - 1 := sum_div_sylvester n
    have hh_pos : 0 < sylvester n - 1 := by have := sylvester_ge_two n; omega
    omega⟩

/-- Last player index in the second half (`h - 1`). -/
private def sylLastR (n : ℕ) : Fin (sylvester n - 1) :=
  ⟨(sylvester n - 1) - 1, by have := sylvester_ge_two n; omega⟩

private theorem sylBlockTarget_ne_lastR (n : ℕ) (i : Fin n) (t : Fin (sylvester n - 1)) :
    sylBlockTarget n i t ≠ sylLastR n := by
  intro heq
  have hval := congrArg Fin.val heq
  dsimp only [sylBlockTarget, sylLastR] at hval
  have h1 := syl_div_lt n i t
  have hle : sylOff n (i.1 + 1) ≤ sylOff n n :=
    Finset.sum_le_sum_of_subset (Finset.range_mono i.2)
  have hstep : sylOff n (i.1 + 1) = sylOff n i.1 + (sylvester n - 1) / sylvester i.1 :=
    Finset.sum_range_succ _ i.1
  have hn : sylOff n n = (sylvester n - 1) - 1 := sum_div_sylvester n
  omega

/-- Phase-1 initial assignment of the Sylvester greedy run (`main.tex:890-892`). -/
private def sylInit (n : ℕ) : SylPlayer n ↪ SylItem n :=
  ⟨fun p ↦ match p with
      | Sum.inl r => Sum.inl r
      | Sum.inr r => Sum.inr (Sum.inl (0, r)),
    fun a b heq ↦ by
      rcases a with r₁ | r₁ <;> rcases b with r₂ | r₂
      · injection heq with hr; rw [hr]
      · cases heq
      · cases heq
      · injection heq with h1; injection h1 with h2
        exact congrArg Sum.inr (congrArg Prod.snd h2)⟩

/-- Phase-2 step list of the Sylvester greedy run (`main.tex:890-893`). -/
private def sylSteps (n : ℕ) : List (SylItem n × SylPlayer n) :=
  (List.ofFn fun r : Fin (sylvester n - 1) ↦ (Sum.inr (Sum.inl (1, r)), Sum.inl r)) ++
  ((List.finRange n).flatMap fun i ↦
    List.ofFn fun t : Fin (sylvester n - 1) ↦
      (Sum.inr (Sum.inr (Sum.inl (i, t))), Sum.inr (sylBlockTarget n i t))) ++
  ((List.ofFn fun r : Fin (sylvester n - 1) ↦
      (Sum.inr (Sum.inr (Sum.inr (some r))), Sum.inr (sylLastR n))) ++
    [(Sum.inr (Sum.inr (Sum.inr none)), Sum.inr (sylLastR n))])

private theorem mem_sylSteps_iff (n : ℕ) (x : SylItem n × SylPlayer n) :
    x ∈ sylSteps n ↔
      (∃ r : Fin (sylvester n - 1), x = (Sum.inr (Sum.inl (1, r)), Sum.inl r)) ∨
      (∃ (i : Fin n) (t : Fin (sylvester n - 1)),
        x = (Sum.inr (Sum.inr (Sum.inl (i, t))), Sum.inr (sylBlockTarget n i t))) ∨
      (∃ r : Fin (sylvester n - 1),
        x = (Sum.inr (Sum.inr (Sum.inr (some r))), Sum.inr (sylLastR n))) ∨
      x = (Sum.inr (Sum.inr (Sum.inr none)), Sum.inr (sylLastR n)) := by
  simp only [sylSteps, List.mem_append, List.mem_ofFn, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ((⟨r, rfl⟩ | ⟨i, t, rfl⟩) | (⟨r, rfl⟩ | rfl))
    · exact Or.inl ⟨r, rfl⟩
    · exact Or.inr (Or.inl ⟨i, t, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (⟨r, rfl⟩ | ⟨i, t, rfl⟩ | ⟨r, rfl⟩ | rfl)
    · exact Or.inl (Or.inl ⟨r, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, t, rfl⟩)
    · exact Or.inr (Or.inl ⟨r, rfl⟩)
    · exact Or.inr (Or.inr rfl)

private theorem sylSteps_nodup (n : ℕ) : ((sylSteps n).map Prod.fst).Nodup := by
  let h := sylvester n - 1
  let w1 : List (SylItem n × SylPlayer n) :=
    List.ofFn fun r : Fin h ↦ (Sum.inr (Sum.inl (1, r)), Sum.inl r)
  let w2 : List (SylItem n × SylPlayer n) :=
    (List.finRange n).flatMap fun i ↦
      List.ofFn fun t : Fin h ↦ (Sum.inr (Sum.inr (Sum.inl (i, t))), Sum.inr (sylBlockTarget n i t))
  let w3 : List (SylItem n × SylPlayer n) :=
    (List.ofFn fun r : Fin h ↦ (Sum.inr (Sum.inr (Sum.inr (some r))), Sum.inr (sylLastR n))) ++
      [(Sum.inr (Sum.inr (Sum.inr none)), Sum.inr (sylLastR n))]
  have h1 : (w1.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    simp only [List.getElem_map, w1, List.getElem_ofFn] at hab
    injection hab with h1; injection h1 with h2
    exact Fin.ext (congrArg (fun z : Fin 2 × Fin h ↦ z.2.1) h2)
  have h2 : (w2.map Prod.fst).Nodup := by
    rw [show w2.map Prod.fst = (List.finRange n).flatMap fun i ↦
          List.ofFn fun t : Fin h ↦ (Sum.inr (Sum.inr (Sum.inl (i, t))) : SylItem n) by
      simp [w2, List.map_flatMap, Function.comp_def]]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ ↦ ?_, ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro a b hab
      simp only [List.getElem_ofFn] at hab
      injection hab with h1; injection h1 with h2; injection h2 with h3
      exact Fin.ext (by simpa using congrArg (fun z : Fin n × Fin h ↦ z.2.1) h3)
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange n)
      intro i₁ i₂ _ _ hne x hx₁ hx₂
      simp only [List.mem_ofFn] at hx₁ hx₂
      obtain ⟨t₁, rfl⟩ := hx₁
      obtain ⟨t₂, heq⟩ := hx₂
      injection heq with h1; injection h1 with h2; injection h2 with h3
      exact hne (congrArg Prod.fst h3).symm
  have h3 : (w3.map Prod.fst).Nodup := by
    simp only [w3, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro a b hab
      simp only [List.getElem_map, List.getElem_ofFn] at hab
      injection hab with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4
      exact Fin.ext (by simpa using congrArg Fin.val h4)
    · intro x hx₁ y hy₂
      simp only [List.mem_map, List.mem_ofFn, List.mem_singleton] at hx₁ hy₂
      obtain ⟨_, ⟨r, rfl⟩, rfl⟩ := hx₁
      subst hy₂
      intro h; cases h
  change ((w1 ++ w2 ++ w3).map Prod.fst).Nodup
  simp only [List.map_append]
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨h1, h2, ?_⟩, h3, ?_⟩
  · intro x hx₁ y hy₂ heq
    subst heq
    simp only [w1, w2, List.mem_map, List.mem_ofFn, List.mem_flatMap] at hx₁ hy₂
    obtain ⟨_, ⟨r, rfl⟩, rfl⟩ := hx₁
    obtain ⟨_, ⟨i, _, t, rfl⟩, h⟩ := hy₂
    cases h
  · intro x hx₁₂ y hy₃ heq
    subst heq
    simp only [List.mem_append, w1, w2, w3, List.mem_map, List.mem_ofFn, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false] at hx₁₂ hy₃
    rcases hx₁₂ with ⟨_, ⟨r, rfl⟩, rfl⟩ | ⟨_, ⟨i, _, t, rfl⟩, rfl⟩ <;>
      rcases hy₃ with ⟨_, (⟨r', rfl⟩ | rfl), h⟩ <;> cases h

private theorem sylSteps_disj_init (n : ℕ) (s : SylItem n × SylPlayer n) (hs : s ∈ sylSteps n) :
    s.1 ∉ Finset.univ.image (sylInit n) := by
  intro hmem
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem
  rcases (mem_sylSteps_iff n s).mp hs with ⟨r, rfl⟩ | ⟨i, t, rfl⟩ | ⟨r, rfl⟩ | rfl <;>
    rcases p with r' | r' <;> dsimp only [sylInit] at hp <;> cases hp

private theorem sylSteps_anti (n : ℕ) {a b : ℕ} (ha : a < (sylSteps n).length)
    (hb : b < (sylSteps n).length) (hab : a ≤ b) :
    sylWeight n (sylSteps n)[b].1 ≤ sylWeight n (sylSteps n)[a].1 := by
  let h := sylvester n - 1
  have ⟨hδ_pos, hδ_le⟩ := sylDelta_bounds n
  have hh_pos : 0 < h := by have := sylvester_ge_two n; omega
  have hh_real_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh_pos
  have hc_lt_b : ∀ i : Fin n,
      (1 + 3 * sylDelta n) / (2 * ((sylvester i.1 - 1 : ℕ) : ℝ)) < (3 - sylDelta n) / 2 := by
    intro i
    have h2 := sylvester_ge_two i.1
    have hsub1 : (1 : ℝ) ≤ ((sylvester i.1 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ sylvester i.1 - 1)
    have hle : (1 + 3 * sylDelta n) / (2 * ((sylvester i.1 - 1 : ℕ) : ℝ)) ≤
        (1 + 3 * sylDelta n) / 2 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    linarith
  have hd_lt_b : (1 + 3 * sylDelta n) / (2 * (h : ℝ)) < (3 - sylDelta n) / 2 := by
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_pos
    have hle : (1 + 3 * sylDelta n) / (2 * (h : ℝ)) ≤ (1 + 3 * sylDelta n) / 2 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    linarith
  have hc_anti : ∀ {i₁ i₂ : Fin n}, i₁.1 ≤ i₂.1 →
      (1 + 3 * sylDelta n) / (2 * ((sylvester i₂.1 - 1 : ℕ) : ℝ)) ≤
        (1 + 3 * sylDelta n) / (2 * ((sylvester i₁.1 - 1 : ℕ) : ℝ)) := by
    intro i₁ i₂ hle
    have h2_1 := sylvester_ge_two i₁.1
    have hsub_le : ((sylvester i₁.1 - 1 : ℕ) : ℝ) ≤ ((sylvester i₂.1 - 1 : ℕ) : ℝ) := by
      have := sylvester_strictMono.monotone hle
      exact_mod_cast (by omega : sylvester i₁.1 - 1 ≤ sylvester i₂.1 - 1)
    have hpos1 : (0 : ℝ) < ((sylvester i₁.1 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < sylvester i₁.1 - 1)
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  have hd_le_c : ∀ i : Fin n,
      (1 + 3 * sylDelta n) / (2 * (h : ℝ)) ≤
        (1 + 3 * sylDelta n) / (2 * ((sylvester i.1 - 1 : ℕ) : ℝ)) := by
    intro i
    have h2_i := sylvester_ge_two i.1
    have hlt := sylvester_strictMono i.2
    have hsub_le : ((sylvester i.1 - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by
      exact_mod_cast (by omega : sylvester i.1 - 1 ≤ h)
    have hpos_i : (0 : ℝ) < ((sylvester i.1 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < sylvester i.1 - 1)
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  let w1 : List (SylItem n × SylPlayer n) :=
    List.ofFn fun r : Fin h ↦ (Sum.inr (Sum.inl (1, r)), Sum.inl r)
  let w2 : List (SylItem n × SylPlayer n) :=
    (List.finRange n).flatMap fun i ↦
      List.ofFn fun t : Fin h ↦ (Sum.inr (Sum.inr (Sum.inl (i, t))), Sum.inr (sylBlockTarget n i t))
  let w3 : List (SylItem n × SylPlayer n) :=
    (List.ofFn fun r : Fin h ↦ (Sum.inr (Sum.inr (Sum.inr (some r))), Sum.inr (sylLastR n))) ++
      [(Sum.inr (Sum.inr (Sum.inr none)), Sum.inr (sylLastR n))]
  have hw1_len : w1.length = h := by simp [w1]
  have hw2_len : w2.length = n * h := by simp [w2, List.length_flatMap, List.map_const']
  have hget_w1 : ∀ k (hk : k < w1.length), sylWeight n w1[k].1 = (3 - sylDelta n) / 2 :=
    fun k hk ↦ by simp [w1, sylWeight]
  have hget_w2 : ∀ k (hk : k < w2.length),
      sylWeight n w2[k].1 =
        (1 + 3 * sylDelta n) / (2 * ((sylvester (k / h) - 1 : ℕ) : ℝ)) ∧ k / h < n := by
    intro k hk
    have hkh : k / h < n :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (hw2_len ▸ hk) (mul_comm _ _))
    have hres := getElem_flatMap_finRange h hh_pos n
      (fun i ↦ List.ofFn fun t : Fin h ↦
        ((Sum.inr (Sum.inr (Sum.inl (i, t))) : SylItem n), Sum.inr (sylBlockTarget n i t)))
      (fun _ ↦ by simp) k (hw2_len ▸ hk) hk
    refine ⟨?_, hkh⟩
    have hget_eq : w2[k]'hk =
        (Sum.inr (Sum.inr (Sum.inl (⟨k / h, hkh⟩, ⟨k % h, Nat.mod_lt k hh_pos⟩))),
          Sum.inr (sylBlockTarget n ⟨k / h, hkh⟩ ⟨k % h, Nat.mod_lt k hh_pos⟩)) := by
      simpa [w2] using hres
    rw [hget_eq]; rfl
  have hget_w3 : ∀ k (hk : k < w3.length),
      sylWeight n w3[k].1 = (1 + 3 * sylDelta n) / (2 * (h : ℝ)) := by
    intro k hk
    let w3a : List (SylItem n × SylPlayer n) :=
      List.ofFn fun r : Fin h ↦ (Sum.inr (Sum.inr (Sum.inr (some r))), Sum.inr (sylLastR n))
    have hw3_eq : w3 = w3a ++ [(Sum.inr (Sum.inr (Sum.inr none)), Sum.inr (sylLastR n))] := rfl
    by_cases hkh : k < h
    · have hlt : k < w3a.length := by simpa [w3a] using hkh
      rw [List.getElem_of_eq hw3_eq hk, List.getElem_append_left hlt]
      simp [w3a, sylWeight, h]
    · have hge : w3a.length ≤ k := by simpa [w3a] using Nat.le_of_not_lt hkh
      have hlen3 : w3.length = h + 1 := by simp [w3]
      have hk_eq : k - w3a.length = 0 := by simp [w3a] at hge ⊢; omega
      rw [List.getElem_of_eq hw3_eq hk, List.getElem_append_right hge]
      simp [hk_eq, sylWeight, h]
  have hsteps_eq : sylSteps n = w1 ++ w2 ++ w3 := rfl
  have hval_at : ∀ k (hk : k < (sylSteps n).length),
      (k < h ∧ sylWeight n (sylSteps n)[k].1 = (3 - sylDelta n) / 2) ∨
      (h ≤ k ∧ k < h + n * h ∧
        sylWeight n (sylSteps n)[k].1 =
          (1 + 3 * sylDelta n) / (2 * ((sylvester ((k - h) / h) - 1 : ℕ) : ℝ)) ∧
        (k - h) / h < n) ∨
      (h + n * h ≤ k ∧ sylWeight n (sylSteps n)[k].1 = (1 + 3 * sylDelta n) / (2 * (h : ℝ))) := by
    intro k hk
    rw [List.getElem_of_eq hsteps_eq hk]
    by_cases hk1 : k < h
    · refine Or.inl ⟨hk1, ?_⟩
      have h12 : k < (w1 ++ w2).length := by simp [hw1_len]; omega
      have hw1k : k < w1.length := hw1_len.symm ▸ hk1
      rw [List.getElem_append_left h12, List.getElem_append_left hw1k]
      exact hget_w1 k hw1k
    · by_cases hk2 : k < h + n * h
      · refine Or.inr (Or.inl ⟨Nat.le_of_not_lt hk1, hk2, ?_⟩)
        have h12 : k < (w1 ++ w2).length := by
          rw [List.length_append, hw1_len, hw2_len]; exact hk2
        have hge1 : w1.length ≤ k := hw1_len.symm ▸ Nat.le_of_not_lt hk1
        have hw2k : k - w1.length < w2.length := by rw [hw1_len, hw2_len]; omega
        rw [List.getElem_append_left h12, List.getElem_append_right hge1]
        simpa [hw1_len] using hget_w2 (k - w1.length) hw2k
      · refine Or.inr (Or.inr ⟨Nat.le_of_not_lt hk2, ?_⟩)
        have hge12 : (w1 ++ w2).length ≤ k := by
          rw [List.length_append, hw1_len, hw2_len]; exact Nat.le_of_not_lt hk2
        have hw3k : k - (w1 ++ w2).length < w3.length := by
          have hlen : (sylSteps n).length = (w1 ++ w2).length + w3.length := List.length_append
          omega
        rw [List.getElem_append_right hge12]
        exact hget_w3 (k - (w1 ++ w2).length) hw3k
  rcases hval_at a ha with ⟨ha1, hwa⟩ | ⟨ha1, ha2, hwa, hai⟩ | ⟨ha1, hwa⟩ <;>
    rcases hval_at b hb with ⟨hb1, hwb⟩ | ⟨hb1, hb2, hwb, hbi⟩ | ⟨hb1, hwb⟩
  · rw [hwa, hwb]
  · rw [hwa, hwb]; exact (hc_lt_b ⟨(b - h) / h, hbi⟩).le
  · rw [hwa, hwb]; exact hd_lt_b.le
  · omega
  · rw [hwa, hwb]
    exact hc_anti (i₁ := ⟨(a - h) / h, hai⟩) (i₂ := ⟨(b - h) / h, hbi⟩)
      (Nat.div_le_div_right (by omega))
  · rw [hwa, hwb]; exact hd_le_c ⟨(a - h) / h, hai⟩
  · omega
  · omega
  · rw [hwa, hwb]

/-- Every step of `sylSteps n` adds an item to a player whose pre-step bundle has value
`≤ 2 + sylDelta n`. -/
private theorem sylSteps_pre_value_le (n : ℕ) (t : Fin (sylSteps n).length) :
    modularSum (sylWeight n)
      (bundleAt (sylInit n) (sylSteps n) t.1 (sylSteps n)[t.1].2) ≤ 2 + sylDelta n := by
  let h := sylvester n - 1
  have ⟨hδ_pos, hδ_le⟩ := sylDelta_bounds n
  have hh_pos : 0 < h := by have := sylvester_ge_two n; omega
  have hh_real_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh_pos
  have hbun_sub : ∀ (k : ℕ) (hk : k ≤ (sylSteps n).length) (p : SylPlayer n),
      bundleAt (sylInit n) (sylSteps n) k p =
        insert (sylInit n p)
          ((Finset.univ.filter fun s : Fin (sylSteps n).length ↦
            s.1 < k ∧ (sylSteps n)[s.1].2 = p).image fun s ↦ (sylSteps n)[s.1].1) := by
    intro k
    induction k with
    | zero => intro _ p; simp [bundleAt_zero]
    | succ k ih =>
      intro hk p
      have hlt : k < (sylSteps n).length := Nat.lt_of_succ_le hk
      rw [bundleAt_succ (sylInit n) (sylSteps n) k hlt p, ih (Nat.le_of_lt hlt) p]
      ext x
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hp : (sylSteps n)[k].2 = p
      · rw [ite_eq_left hp]
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro (rfl | rfl | ⟨s, ⟨hsk, hsp⟩, rfl⟩)
          · exact Or.inr ⟨⟨k, hlt⟩, ⟨Nat.lt_succ_self k, hp⟩, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨s, ⟨Nat.lt_succ_of_lt hsk, hsp⟩, rfl⟩
        · rintro (rfl | ⟨s, ⟨hsk, hsp⟩, rfl⟩)
          · exact Or.inr (Or.inl rfl)
          · by_cases hsk' : s.1 = k
            · subst hsk'; exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨s, ⟨by omega, hsp⟩, rfl⟩)
      · rw [ite_eq_right hp]
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro (rfl | ⟨s, ⟨hsk, hsp⟩, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨s, ⟨Nat.lt_succ_of_lt hsk, hsp⟩, rfl⟩
        · rintro (rfl | ⟨s, ⟨hsk, hsp⟩, rfl⟩)
          · exact Or.inl rfl
          · have hne : s.1 ≠ k := fun h ↦ hp (h ▸ hsp)
            exact Or.inr ⟨s, ⟨by omega, hsp⟩, rfl⟩
  rw [hbun_sub t.1 (Nat.le_of_lt t.2)]
  set prev := (Finset.univ.filter fun s : Fin (sylSteps n).length ↦
    s.1 < t.1 ∧ (sylSteps n)[s.1].2 = (sylSteps n)[t.1].2).image fun s ↦ (sylSteps n)[s.1].1
  have hnot_init : sylInit n (sylSteps n)[t.1].2 ∉ prev := by
    intro hm
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hm
    exact sylSteps_disj_init n (sylSteps n)[s.1] (List.getElem_mem s.2)
      (by rw [hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  unfold modularSum
  rw [Finset.sum_insert hnot_init]
  have hnodup := sylSteps_nodup n
  have hstep_inj : ∀ s : Fin (sylSteps n).length,
      (sylSteps n)[s.1].1 = (sylSteps n)[t.1].1 → s.1 < t.1 → False := fun s heq hlt ↦ by
    have h1 : s.1 < ((sylSteps n).map Prod.fst).length := by simp [s.2]
    have h2 : t.1 < ((sylSteps n).map Prod.fst).length := by simp [t.2]
    have hget : ((sylSteps n).map Prod.fst)[s.1]'h1 = ((sylSteps n).map Prod.fst)[t.1]'h2 := by
      simpa using heq
    have := (List.Nodup.getElem_inj_iff hnodup (hi := h1) (hj := h2)).mp hget
    omega
  have hoff_mono : Monotone (sylOff n) := fun a b hab ↦
    Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  have hoff_step : ∀ k, sylOff n (k + 1) = sylOff n k + (sylvester n - 1) / sylvester k := fun k ↦
    Finset.sum_range_succ _ k
  rcases (mem_sylSteps_iff n (sylSteps n)[t.1]).mp (List.getElem_mem t.2) with
    ⟨r, hr⟩ | ⟨i, r, hir⟩ | ⟨r, hr⟩ | hr
  · have hp_eq : (sylSteps n)[t.1].2 = Sum.inl r := congrArg Prod.snd hr
    have hprev_empty : prev = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨s, hs_filt, rfl⟩ := Finset.mem_image.mp hx
      have hs_lt : s.1 < t.1 := (Finset.mem_filter.mp hs_filt).2.1
      have hs_p : (sylSteps n)[s.1].2 = Sum.inl r := (Finset.mem_filter.mp hs_filt).2.2.trans hp_eq
      rcases (mem_sylSteps_iff n (sylSteps n)[s.1]).mp (List.getElem_mem s.2) with
        ⟨r', hr'⟩ | ⟨i', r', hir'⟩ | ⟨r', hr'⟩ | hr'
      · have hr'_eq : r' = r := Sum.inl.inj ((congrArg Prod.snd hr').symm.trans hs_p)
        subst hr'_eq
        exact hstep_inj s (by rw [hr', hr]) hs_lt
      · cases (congrArg Prod.snd hir').symm.trans hs_p
      · cases (congrArg Prod.snd hr').symm.trans hs_p
      · cases (congrArg Prod.snd hr').symm.trans hs_p
    rw [hprev_empty, Finset.sum_empty, add_zero, hp_eq,
      show sylInit n (Sum.inl r) = Sum.inl r from rfl]
    dsimp only [sylWeight]; linarith
  · have hp_eq : (sylSteps n)[t.1].2 = Sum.inr (sylBlockTarget n i r) := congrArg Prod.snd hir
    have hblock_in_i : ∀ x ∈ prev,
        ∃ r' : Fin h, x = Sum.inr (Sum.inr (Sum.inl (i, r'))) ∧
          sylBlockTarget n i r' = sylBlockTarget n i r ∧ r' ≠ r := by
      intro x hx
      obtain ⟨s, hs_filt, rfl⟩ := Finset.mem_image.mp hx
      have hs_lt : s.1 < t.1 := (Finset.mem_filter.mp hs_filt).2.1
      have hs_p : (sylSteps n)[s.1].2 = Sum.inr (sylBlockTarget n i r) :=
        (Finset.mem_filter.mp hs_filt).2.2.trans hp_eq
      rcases (mem_sylSteps_iff n (sylSteps n)[s.1]).mp (List.getElem_mem s.2) with
        ⟨r', hr'⟩ | ⟨i', r', hir'⟩ | ⟨r', hr'⟩ | hr'
      · cases (congrArg Prod.snd hr').symm.trans hs_p
      · have hbt : sylBlockTarget n i' r' = sylBlockTarget n i r :=
          Sum.inr.inj ((congrArg Prod.snd hir').symm.trans hs_p)
        have hi_eq : i' = i := by
          have hval_eq : sylOff n i'.1 + r'.1 / sylvester i'.1 =
              sylOff n i.1 + r.1 / sylvester i.1 := congrArg Fin.val hbt
          have hlt1 := syl_div_lt n i' r'
          have hlt2 := syl_div_lt n i r
          by_contra hne
          rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
          · have h1 : sylOff n i'.1 + r'.1 / sylvester i'.1 < sylOff n (i'.1 + 1) := by
              rw [hoff_step]; exact Nat.add_lt_add_left hlt1 _
            have h2 : sylOff n (i'.1 + 1) ≤ sylOff n i.1 := hoff_mono (Nat.succ_le_of_lt hlt)
            exact absurd hval_eq
              (Nat.ne_of_lt (lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (Nat.le_add_right _ _)))
          · have h1 : sylOff n i.1 + r.1 / sylvester i.1 < sylOff n (i.1 + 1) := by
              rw [hoff_step]; exact Nat.add_lt_add_left hlt2 _
            have h2 : sylOff n (i.1 + 1) ≤ sylOff n i'.1 := hoff_mono (Nat.succ_le_of_lt hgt)
            exact absurd hval_eq.symm
              (Nat.ne_of_lt (lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (Nat.le_add_right _ _)))
        subst hi_eq
        have hne_r : r' ≠ r := fun hrr ↦ by
          subst hrr; exact hstep_inj s (by rw [hir', hir]) hs_lt
        exact ⟨r', congrArg Prod.fst hir', hbt, hne_r⟩
      · exact absurd (Sum.inr.inj ((congrArg Prod.snd hr').symm.trans hs_p)).symm
          (sylBlockTarget_ne_lastR n i r)
      · exact absurd (Sum.inr.inj ((congrArg Prod.snd hr').symm.trans hs_p)).symm
          (sylBlockTarget_ne_lastR n i r)
    have hprev_card : prev.card ≤ sylvester i.1 - 1 := by
      let q := r.1 / sylvester i.1
      let slot : Fin (sylvester i.1) → SylItem n := fun u ↦
        Sum.inr (Sum.inr (Sum.inl (i, ⟨q * sylvester i.1 + u.1, by
          have hltq : q < h / sylvester i.1 := syl_div_lt n i r
          have hmul_le : (q + 1) * sylvester i.1 ≤ h :=
            (Nat.mul_le_mul_right (sylvester i.1) (Nat.succ_le_of_lt hltq)).trans
              (Nat.div_mul_le_self h (sylvester i.1))
          have hu := u.2; nlinarith⟩)))
      let r_slot : Fin (sylvester i.1) := ⟨r.1 % sylvester i.1,
        Nat.mod_lt r.1 (by have := sylvester_ge_two i.1; omega)⟩
      have hsub_slots : prev ⊆ (Finset.univ.erase r_slot).image slot := by
        intro x hx
        obtain ⟨r', rfl, hbt, hne_r⟩ := hblock_in_i x hx
        have hq' : r'.1 / sylvester i.1 = q := by
          have hval := congrArg Fin.val hbt; dsimp only [sylBlockTarget] at hval; omega
        let u : Fin (sylvester i.1) := ⟨r'.1 % sylvester i.1,
          Nat.mod_lt r'.1 (by have := sylvester_ge_two i.1; omega)⟩
        have hu_ne : u ≠ r_slot := fun hueq ↦ hne_r (Fin.ext (by
          have hmod_eq : r'.1 % sylvester i.1 = r.1 % sylvester i.1 := congrArg Fin.val hueq
          have h1 := Nat.div_add_mod r'.1 (sylvester i.1)
          have h2 := Nat.div_add_mod r.1 (sylvester i.1)
          rw [hq'] at h1
          change sylvester i.1 * q + r.1 % sylvester i.1 = r.1 at h2
          omega))
        refine Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ _⟩, ?_⟩
        dsimp only [slot, u]
        congr 4
        apply Fin.ext
        dsimp only
        have h1 := Nat.div_add_mod r'.1 (sylvester i.1)
        rw [hq'] at h1
        rw [mul_comm]; exact h1
      have hle := (Finset.card_le_card hsub_slots).trans Finset.card_image_le
      simpa [Finset.card_erase_of_mem (Finset.mem_univ r_slot)] using hle
    have hprev_sum : ∑ x ∈ prev, sylWeight n x =
        (prev.card : ℝ) * ((1 + 3 * sylDelta n) / (2 * ((sylvester i.1 - 1 : ℕ) : ℝ))) := by
      have hcong : ∑ x ∈ prev, sylWeight n x =
          ∑ _x ∈ prev, (1 + 3 * sylDelta n) / (2 * ((sylvester i.1 - 1 : ℕ) : ℝ)) :=
        Finset.sum_congr rfl fun x hx ↦ by
          obtain ⟨r', rfl, _, _⟩ := hblock_in_i x hx; rfl
      rw [hcong, Finset.sum_const, nsmul_eq_mul]
    rw [hprev_sum, hp_eq,
      show sylInit n (Sum.inr (sylBlockTarget n i r)) =
        Sum.inr (Sum.inl (0, sylBlockTarget n i r)) from rfl]
    dsimp only [sylWeight]
    have h2i := sylvester_ge_two i.1
    have hpos_i : (0 : ℝ) < ((sylvester i.1 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < sylvester i.1 - 1)
    have hcard_r : (prev.card : ℝ) ≤ ((sylvester i.1 - 1 : ℕ) : ℝ) := by
      exact_mod_cast hprev_card
    have hmul : (prev.card : ℝ) *
        ((1 + 3 * sylDelta n) / (2 * ((sylvester i.1 - 1 : ℕ) : ℝ))) ≤
        ((sylvester i.1 - 1 : ℕ) : ℝ) *
        ((1 + 3 * sylDelta n) / (2 * ((sylvester i.1 - 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard_r (by positivity)
    have hcancel : ((sylvester i.1 - 1 : ℕ) : ℝ) *
        ((1 + 3 * sylDelta n) / (2 * ((sylvester i.1 - 1 : ℕ) : ℝ))) =
        (1 + 3 * sylDelta n) / 2 := by
      field_simp
    linarith
  · have hp_eq : (sylSteps n)[t.1].2 = Sum.inr (sylLastR n) := congrArg Prod.snd hr
    have hprev_sub : prev ⊆ (Finset.univ.erase (some r)).image
        (fun o : Option (Fin h) ↦ (Sum.inr (Sum.inr (Sum.inr o)) : SylItem n)) := by
      intro x hx
      obtain ⟨s, hs_filt, rfl⟩ := Finset.mem_image.mp hx
      have hs_lt : s.1 < t.1 := (Finset.mem_filter.mp hs_filt).2.1
      have hs_p : (sylSteps n)[s.1].2 = Sum.inr (sylLastR n) :=
        (Finset.mem_filter.mp hs_filt).2.2.trans hp_eq
      rcases (mem_sylSteps_iff n (sylSteps n)[s.1]).mp (List.getElem_mem s.2) with
        ⟨r', hr'⟩ | ⟨i', r', hir'⟩ | ⟨r', hr'⟩ | hr'
      · cases (congrArg Prod.snd hr').symm.trans hs_p
      · exact absurd (Sum.inr.inj ((congrArg Prod.snd hir').symm.trans hs_p))
          (sylBlockTarget_ne_lastR n i' r')
      · have hne_r : (some r' : Option (Fin h)) ≠ some r := fun hopt ↦ by
          injection hopt with hrr; subst hrr
          exact hstep_inj s (by rw [hr', hr]) hs_lt
        exact Finset.mem_image.mpr ⟨some r', Finset.mem_erase.mpr ⟨hne_r, Finset.mem_univ _⟩,
          (congrArg Prod.fst hr').symm⟩
      · exact Finset.mem_image.mpr ⟨none, Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩,
          (congrArg Prod.fst hr').symm⟩
    have hprev_card : prev.card ≤ h := by
      have hle := (Finset.card_le_card hprev_sub).trans Finset.card_image_le
      simpa [Finset.card_erase_of_mem (Finset.mem_univ (some r))] using hle
    have hprev_sum : ∑ x ∈ prev, sylWeight n x =
        (prev.card : ℝ) * ((1 + 3 * sylDelta n) / (2 * (h : ℝ))) := by
      have hcong : ∑ x ∈ prev, sylWeight n x =
          ∑ _x ∈ prev, (1 + 3 * sylDelta n) / (2 * (h : ℝ)) :=
        Finset.sum_congr rfl fun x hx ↦ by
          obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp (hprev_sub hx); rfl
      rw [hcong, Finset.sum_const, nsmul_eq_mul]
    rw [hprev_sum, hp_eq,
      show sylInit n (Sum.inr (sylLastR n)) = Sum.inr (Sum.inl (0, sylLastR n)) from rfl]
    dsimp only [sylWeight]
    have hcard_r : (prev.card : ℝ) ≤ (h : ℝ) := by exact_mod_cast hprev_card
    have hmul : (prev.card : ℝ) * ((1 + 3 * sylDelta n) / (2 * (h : ℝ))) ≤
        (h : ℝ) * ((1 + 3 * sylDelta n) / (2 * (h : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard_r (by positivity)
    have hcancel : (h : ℝ) * ((1 + 3 * sylDelta n) / (2 * (h : ℝ))) =
        (1 + 3 * sylDelta n) / 2 := by
      field_simp
    linarith
  · have hp_eq : (sylSteps n)[t.1].2 = Sum.inr (sylLastR n) := congrArg Prod.snd hr
    have hprev_sub : prev ⊆ (Finset.univ.erase (none : Option (Fin h))).image
        (fun o : Option (Fin h) ↦ (Sum.inr (Sum.inr (Sum.inr o)) : SylItem n)) := by
      intro x hx
      obtain ⟨s, hs_filt, rfl⟩ := Finset.mem_image.mp hx
      have hs_lt : s.1 < t.1 := (Finset.mem_filter.mp hs_filt).2.1
      have hs_p : (sylSteps n)[s.1].2 = Sum.inr (sylLastR n) :=
        (Finset.mem_filter.mp hs_filt).2.2.trans hp_eq
      rcases (mem_sylSteps_iff n (sylSteps n)[s.1]).mp (List.getElem_mem s.2) with
        ⟨r', hr'⟩ | ⟨i', r', hir'⟩ | ⟨r', hr'⟩ | hr'
      · cases (congrArg Prod.snd hr').symm.trans hs_p
      · exact absurd (Sum.inr.inj ((congrArg Prod.snd hir').symm.trans hs_p))
          (sylBlockTarget_ne_lastR n i' r')
      · exact Finset.mem_image.mpr ⟨some r', Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩,
          (congrArg Prod.fst hr').symm⟩
      · exact absurd (hstep_inj s (by rw [hr', hr]) hs_lt) id
    have hprev_card : prev.card ≤ h := by
      have hle := (Finset.card_le_card hprev_sub).trans Finset.card_image_le
      simpa [Finset.card_erase_of_mem (Finset.mem_univ (none : Option (Fin h)))] using hle
    have hprev_sum : ∑ x ∈ prev, sylWeight n x =
        (prev.card : ℝ) * ((1 + 3 * sylDelta n) / (2 * (h : ℝ))) := by
      have hcong : ∑ x ∈ prev, sylWeight n x =
          ∑ _x ∈ prev, (1 + 3 * sylDelta n) / (2 * (h : ℝ)) :=
        Finset.sum_congr rfl fun x hx ↦ by
          obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp (hprev_sub hx); rfl
      rw [hcong, Finset.sum_const, nsmul_eq_mul]
    rw [hprev_sum, hp_eq,
      show sylInit n (Sum.inr (sylLastR n)) = Sum.inr (Sum.inl (0, sylLastR n)) from rfl]
    dsimp only [sylWeight]
    have hcard_r : (prev.card : ℝ) ≤ (h : ℝ) := by exact_mod_cast hprev_card
    have hmul : (prev.card : ℝ) * ((1 + 3 * sylDelta n) / (2 * (h : ℝ))) ≤
        (h : ℝ) * ((1 + 3 * sylDelta n) / (2 * (h : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard_r (by positivity)
    have hcancel : (h : ℝ) * ((1 + 3 * sylDelta n) / (2 * (h : ℝ))) =
        (1 + 3 * sylDelta n) / 2 := by
      field_simp
    linarith

/-- Optimal-style allocation `Astar` of Appendix B (`main.tex:898-906`) omitting item `j₀`. -/
private theorem sylvester_astar (n : ℕ) :
    ∃ (Astar : PartialAllocation (SylPlayer n) (SylItem n)) (j₀ : SylItem n),
      j₀ ∉ Astar.allocated ∧
      ∀ p, 3 - sylDelta n ≤ modularSum (sylWeight n) (Astar.bundle p) := by
  let j₀ : SylItem n := Sum.inr (Sum.inr (Sum.inr none))
  let Astar : PartialAllocation (SylPlayer n) (SylItem n) :=
    { bundle := fun p ↦ match p with
        | Sum.inl r => {Sum.inr (Sum.inl (0, r)), Sum.inr (Sum.inl (1, r))}
        | Sum.inr r =>
            insert (Sum.inl r)
              (insert (Sum.inr (Sum.inr (Sum.inr (some r))))
                (Finset.univ.image fun i : Fin n ↦ Sum.inr (Sum.inr (Sum.inl (i, r)))))
      pairwiseDisjoint := fun p₁ p₂ hne ↦ by
        dsimp only
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases p₁ with r₁ | r₁ <;> rcases p₂ with r₂ | r₂
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
          rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> cases h <;> exact hne rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_univ, true_and] at hx₁ hx₂
          rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h | ⟨i, h⟩ <;> cases h
        · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_univ, true_and] at hx₁ hx₂
          rcases hx₂ with rfl | rfl <;> rcases hx₁ with h | h | ⟨i, h⟩ <;> cases h
        · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx₁ hx₂
          rcases hx₁ with rfl | rfl | ⟨i₁, rfl⟩ <;>
            rcases hx₂ with h | h | ⟨i₂, h⟩ <;> cases h <;> exact hne rfl }
  refine ⟨Astar, j₀, ?_, ?_⟩
  · rw [PartialAllocation.mem_allocated]
    rintro ⟨p, hp⟩
    rcases p with r | r <;> simp [Astar, j₀] at hp
  · intro p
    rcases p with r | r
    · have hne_pair : (Sum.inr (Sum.inl ((0 : Fin 2), r)) : SylItem n) ≠
          Sum.inr (Sum.inl ((1 : Fin 2), r)) := by
        intro heq; injection heq with h1; injection h1 with h2
        injection h2 with h3; exact absurd h3 (by decide)
      change 3 - sylDelta n ≤
        ∑ x ∈ ({Sum.inr (Sum.inl (0, r)), Sum.inr (Sum.inl (1, r))} : Finset _), sylWeight n x
      rw [Finset.sum_pair hne_pair]
      dsimp only [sylWeight]; linarith
    · have hnot1 : (Sum.inl r : SylItem n) ∉
          insert (Sum.inr (Sum.inr (Sum.inr (some r))))
            (Finset.univ.image fun i : Fin n ↦ Sum.inr (Sum.inr (Sum.inl (i, r)))) := by
        simp
      have hnot2 : (Sum.inr (Sum.inr (Sum.inr (some r))) : SylItem n) ∉
          Finset.univ.image (fun i : Fin n ↦ Sum.inr (Sum.inr (Sum.inl (i, r)))) := by
        simp
      have hval : modularSum (sylWeight n) (Astar.bundle (Sum.inr r)) =
          (2 + sylDelta n) + (1 + 3 * sylDelta n) / 2 * sylvesterPartialSum (n + 1) := by
        unfold modularSum
        dsimp only [Astar]
        rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2,
          Finset.sum_image (fun a _ b _ heq ↦ by
            injection heq with h1; injection h1 with h2; injection h2 with h3
            exact congrArg Prod.fst h3)]
        have hS_eq : sylvesterPartialSum (n + 1) =
            (∑ i : Fin n, (1 : ℝ) / ((sylvester i.1 - 1 : ℕ) : ℝ)) +
              (1 : ℝ) / ((sylvester n - 1 : ℕ) : ℝ) := by
          unfold sylvesterPartialSum
          rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
        rw [hS_eq]
        have hsum_c : ∑ i : Fin n, sylWeight n (Sum.inr (Sum.inr (Sum.inl (i, r)))) =
            (1 + 3 * sylDelta n) / 2 * ∑ i : Fin n, (1 : ℝ) / ((sylvester i.1 - 1 : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [sylWeight]; ring
        rw [hsum_c]
        dsimp only [sylWeight]
        ring
      rw [hval]
      have hS1 : 1 ≤ sylvesterPartialSum (n + 1) := sylvesterPartialSum_ge_one (Nat.succ_pos n)
      have hden_pos : 0 < 4 + 3 * sylvesterPartialSum (n + 1) := by linarith
      have hident : (2 + sylDelta n) + (1 + 3 * sylDelta n) / 2 * sylvesterPartialSum (n + 1) =
          3 - sylDelta n := by
        unfold sylDelta
        field_simp
        ring
      linarith

/-- Complete greedy trace at any threshold `τ > 2 + sylDelta n` on the Sylvester additive instance
(`main.tex:888-897`). -/
private theorem sylvester_greedy_trace (n : ℕ) {τ : ℝ} (hτ : 2 + sylDelta n < τ) :
    ∃ T : GreedyTrace (SylPlayer n) (SylItem n) (modularSum (sylWeight n)) τ
        (Fintype.card (SylItem n)),
      T.toAllocation.IsComplete := by
  have ⟨hδ_pos, hδ_le⟩ := sylDelta_bounds n
  have hh_pos : 0 < sylvester n - 1 := by have := sylvester_ge_two n; omega
  have hinit0_top : ∀ (p : SylPlayer n) (j : SylItem n),
      j ∉ Finset.univ.image (sylInit n) →
        modularSum (sylWeight n) {j} ≤ modularSum (sylWeight n) {sylInit n p} := by
    intro p j hj
    simp only [modularSum, Finset.sum_singleton]
    have hlow : sylWeight n j ≤ (3 - sylDelta n) / 2 := by
      rcases j with r | (⟨b, r⟩ | (⟨i, r⟩ | opt))
      · exact absurd (Finset.mem_image.mpr ⟨Sum.inl r, Finset.mem_univ _, rfl⟩) hj
      · dsimp only [sylWeight]; exact le_rfl
      · dsimp only [sylWeight]
        have h2 := sylvester_ge_two i.1
        have hsub1 : (1 : ℝ) ≤ ((sylvester i.1 - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ sylvester i.1 - 1)
        have hle : (1 + 3 * sylDelta n) / (2 * ((sylvester i.1 - 1 : ℕ) : ℝ)) ≤
            (1 + 3 * sylDelta n) / 2 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
        linarith
      · dsimp only [sylWeight]
        have hh1 : (1 : ℝ) ≤ ((sylvester n - 1 : ℕ) : ℝ) := by exact_mod_cast hh_pos
        have hle : (1 + 3 * sylDelta n) / (2 * ((sylvester n - 1 : ℕ) : ℝ)) ≤
            (1 + 3 * sylDelta n) / 2 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
        linarith
    have hhigh : (3 - sylDelta n) / 2 ≤ sylWeight n (sylInit n p) := by
      rcases p with r | r
      · change (3 - sylDelta n) / 2 ≤ 2 + sylDelta n; linarith
      · change (3 - sylDelta n) / 2 ≤ (3 - sylDelta n) / 2; exact le_rfl
    linarith
  have hall_items : ∀ j : SylItem n,
      j ∈ Finset.univ.image (sylInit n) ∨
        ∃ t : Fin (sylSteps n).length, (sylSteps n)[t.1].1 = j := by
    intro j
    rcases j with r | (⟨b, r⟩ | (⟨i, r⟩ | opt))
    · exact Or.inl (Finset.mem_image.mpr ⟨Sum.inl r, Finset.mem_univ _, rfl⟩)
    · fin_cases b
      · exact Or.inl (Finset.mem_image.mpr ⟨Sum.inr r, Finset.mem_univ _, rfl⟩)
      · refine Or.inr ?_
        have hmem : (Sum.inr (Sum.inl (1, r)), Sum.inl r) ∈ sylSteps n :=
          (mem_sylSteps_iff n _).mpr (Or.inl ⟨r, rfl⟩)
        obtain ⟨t, ht, hst⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨t, ht⟩, congrArg Prod.fst hst⟩
    · refine Or.inr ?_
      have hmem : (Sum.inr (Sum.inr (Sum.inl (i, r))), Sum.inr (sylBlockTarget n i r)) ∈
          sylSteps n := (mem_sylSteps_iff n _).mpr (Or.inr (Or.inl ⟨i, r, rfl⟩))
      obtain ⟨t, ht, hst⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨t, ht⟩, congrArg Prod.fst hst⟩
    · refine Or.inr ?_
      rcases opt with _ | r
      · have hmem : (Sum.inr (Sum.inr (Sum.inr none)), Sum.inr (sylLastR n)) ∈ sylSteps n :=
          (mem_sylSteps_iff n _).mpr (Or.inr (Or.inr (Or.inr rfl)))
        obtain ⟨t, ht, hst⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨t, ht⟩, congrArg Prod.fst hst⟩
      · have hmem : (Sum.inr (Sum.inr (Sum.inr (some r))), Sum.inr (sylLastR n)) ∈ sylSteps n :=
          (mem_sylSteps_iff n _).mpr (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩)))
        obtain ⟨t, ht, hst⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨t, ht⟩, congrArg Prod.fst hst⟩
  have hsteps0_fresh : ∀ t : Fin (sylSteps n).length,
      (sylSteps n)[t.1].1 ∉ allocatedAt (sylInit n) (sylSteps n) t.1 := by
    intro t
    have halloc_mem : ∀ k ≤ (sylSteps n).length, ∀ x,
        x ∈ allocatedAt (sylInit n) (sylSteps n) k ↔
          x ∈ Finset.univ.image (sylInit n) ∨
            ∃ s < k, ∃ hs : s < (sylSteps n).length, (sylSteps n)[s].1 = x := by
      intro k
      induction k with
      | zero => intro _ x; simp [allocatedAt_zero]
      | succ k ih =>
        intro hk x
        have hlt : k < (sylSteps n).length := Nat.lt_of_succ_le hk
        rw [allocatedAt_succ (sylInit n) (sylSteps n) k hlt, Finset.mem_insert,
          ih (Nat.le_of_lt hlt)]
        constructor
        · rintro (rfl | hinit | ⟨s, hsk, hs, rfl⟩)
          · exact Or.inr ⟨k, Nat.lt_succ_self k, hlt, rfl⟩
          · exact Or.inl hinit
          · exact Or.inr ⟨s, Nat.lt_succ_of_lt hsk, hs, rfl⟩
        · rintro (hinit | ⟨s, hsk, hs, rfl⟩)
          · exact Or.inr (Or.inl hinit)
          · by_cases hsk' : s = k
            · subst hsk'; exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨s, by omega, hs, rfl⟩)
    rw [halloc_mem t.1 (Nat.le_of_lt t.2)]
    rintro (hinit | ⟨s, hst, hs, heq⟩)
    · exact sylSteps_disj_init n (sylSteps n)[t.1] (List.getElem_mem t.2) hinit
    · have h1 : s < ((sylSteps n).map Prod.fst).length := by simp [hs]
      have h2 : t.1 < ((sylSteps n).map Prod.fst).length := by simp [t.2]
      have hget : ((sylSteps n).map Prod.fst)[s]'h1 = ((sylSteps n).map Prod.fst)[t.1]'h2 := by
        simpa using heq
      have := (List.Nodup.getElem_inj_iff (sylSteps_nodup n) (hi := h1) (hj := h2)).mp hget
      omega
  have hsteps0_elig : ∀ t : Fin (sylSteps n).length,
      modularSum (sylWeight n)
        (bundleAt (sylInit n) (sylSteps n) t.1 (sylSteps n)[t.1].2) < τ :=
    fun t ↦ (sylSteps_pre_value_le n t).trans_lt hτ
  have hsteps0_max : ∀ (t : Fin (sylSteps n).length) (j : SylItem n) (p : SylPlayer n),
      j ∉ allocatedAt (sylInit n) (sylSteps n) t.1 →
      modularSum (sylWeight n) (bundleAt (sylInit n) (sylSteps n) t.1 p) < τ →
      marginalGain (modularSum (sylWeight n)) (bundleAt (sylInit n) (sylSteps n) t.1 p) j ≤
        marginalGain (modularSum (sylWeight n))
          (bundleAt (sylInit n) (sylSteps n) t.1 (sylSteps n)[t.1].2) (sylSteps n)[t.1].1 := by
    intro t j p hj _
    have hmg_mod : ∀ (S : Finset (SylItem n)) (y : SylItem n),
        marginalGain (modularSum (sylWeight n)) S y =
          if y ∈ S then 0 else sylWeight n y := fun S y ↦ by
      unfold marginalGain modularSum
      by_cases hy : y ∈ S
      · simp [Finset.insert_eq_of_mem hy, hy]
      · simp [Finset.sum_insert hy, hy]
    have hj_not_p : j ∉ bundleAt (sylInit n) (sylSteps n) t.1 p := fun hm ↦
      hj ((mem_allocatedAt_iff (sylInit n) (sylSteps n) t.1 j).mpr ⟨p, hm⟩)
    have hst_not : (sylSteps n)[t.1].1 ∉
        bundleAt (sylInit n) (sylSteps n) t.1 (sylSteps n)[t.1].2 := fun hm ↦
      hsteps0_fresh t ((mem_allocatedAt_iff (sylInit n) (sylSteps n) t.1 _).mpr ⟨_, hm⟩)
    rw [hmg_mod, hmg_mod, ite_eq_right hj_not_p, ite_eq_right hst_not]
    rcases hall_items j with hinit | ⟨s, hs⟩
    · exfalso
      exact hj (allocatedAt_mono (sylInit n) (sylSteps n) (Nat.zero_le t.1)
        (by rwa [allocatedAt_zero]))
    · have hts : t.1 ≤ s.1 := by
        by_contra hlt
        have hst_lt : s.1 < t.1 := Nat.lt_of_not_ge hlt
        apply hj
        have hmem_succ : (sylSteps n)[s.1].1 ∈ allocatedAt (sylInit n) (sylSteps n) (s.1 + 1) := by
          rw [allocatedAt_succ (sylInit n) (sylSteps n) s.1 s.2]
          exact Finset.mem_insert_self _ _
        rw [hs] at hmem_succ
        exact allocatedAt_mono (sylInit n) (sylSteps n) (Nat.succ_le_of_lt hst_lt) hmem_succ
      rw [← hs]
      exact sylSteps_anti n t.2 s.2 hts
  have hcard_alloc : ∀ k ≤ (sylSteps n).length,
      (allocatedAt (sylInit n) (sylSteps n) k).card = Fintype.card (SylPlayer n) + k := by
    intro k
    induction k with
    | zero =>
      intro _; simp [allocatedAt_zero, Finset.card_image_of_injective _ (sylInit n).injective]
    | succ k ih =>
      intro hk
      have hlt : k < (sylSteps n).length := Nat.lt_of_succ_le hk
      rw [allocatedAt_succ (sylInit n) (sylSteps n) k hlt,
        Finset.card_insert_of_notMem (hsteps0_fresh ⟨k, hlt⟩), ih (Nat.le_of_lt hlt)]
      omega
  have hcard_le : Fintype.card (SylPlayer n) + (sylSteps n).length ≤ Fintype.card (SylItem n) := by
    rw [← hcard_alloc (sylSteps n).length le_rfl]
    exact Finset.card_le_univ _
  have hall_alloc : ∀ j : SylItem n,
      j ∈ allocatedAt (sylInit n) (sylSteps n) (sylSteps n).length := by
    intro j
    rcases hall_items j with hinit | ⟨s, hs⟩
    · exact allocatedAt_mono (sylInit n) (sylSteps n) (Nat.zero_le _) (by rwa [allocatedAt_zero])
    · have hmem_succ : (sylSteps n)[s.1].1 ∈ allocatedAt (sylInit n) (sylSteps n) (s.1 + 1) := by
        rw [allocatedAt_succ (sylInit n) (sylSteps n) s.1 s.2]
        exact Finset.mem_insert_self _ _
      rw [hs] at hmem_succ
      exact allocatedAt_mono (sylInit n) (sylSteps n) (Nat.succ_le_of_lt s.2) hmem_succ
  let T : GreedyTrace (SylPlayer n) (SylItem n) (modularSum (sylWeight n)) τ
      (Fintype.card (SylItem n)) :=
    { init := sylInit n
      init_top := hinit0_top
      steps := sylSteps n
      step_fresh := hsteps0_fresh
      step_elig := hsteps0_elig
      step_max := hsteps0_max
      card_le := hcard_le
      terminated := Or.inr (Or.inl hall_alloc) }
  refine ⟨T, ?_⟩
  rw [PartialAllocation.isComplete_iff_allocated_eq_univ]
  ext j
  simp [T.toAllocation_allocated, T, hall_alloc j]

private theorem exist_of_lifted_ratio {P J : Type} {hFP : Fintype P} {hNP : Nonempty P}
    {hDP : DecidableEq P} {hFJ : Fintype J} {hDJ : DecidableEq J} {f : Finset J → ℝ} {δ S : ℝ}
    (hf_sub : @IsSubmodular J ℝ hDJ _ _ f) (hf_mono : Monotone f) (hf_0 : f ∅ = 0)
    (hopt5 : 5 ≤ @optMin P J hFP hNP f) (hδ0 : 0 ≤ δ)
    (hratio_eq : (2 + δ) / 5 = (2 + S) / (4 + 3 * S))
    (hT : ∀ τ : ℝ, 0 < τ → ∃ T : @GreedyTrace P J hFP hDP hDJ f τ (@Fintype.card J hFJ),
      @PartialAllocation.fMin P J hFP hNP f T.toAllocation ≤ 2 + δ) :
    ∃ (P' J' : Type) (_ : Fintype P') (_ : Nonempty P') (_ : DecidableEq P')
      (_ : Fintype J') (_ : DecidableEq J') (f' : Finset J' → ℝ),
      IsSubmodular f' ∧ Monotone f' ∧ f' ∅ = 0 ∧
      5 ≤ optMin P' J' f' ∧
      ∀ τ : ℝ, 0 < τ →
        ∃ T' : GreedyTrace P' J' f' τ (Fintype.card J'),
          T'.toAllocation.fMin f' / optMin P' J' f' ≤ (2 + S) / (4 + 3 * S) := by
  refine ⟨P, J, hFP, hNP, hDP, hFJ, hDJ, f, hf_sub, hf_mono, hf_0, hopt5, fun τ hτ ↦ ?_⟩
  obtain ⟨T, hTle⟩ := hT τ hτ
  refine ⟨T, ?_⟩
  have hopt_pos : 0 < @optMin P J hFP hNP f := by linarith
  rw [← hratio_eq, div_le_div_iff₀ hopt_pos (by norm_num)]
  nlinarith

/-- Appendix B Tightness Theorem (`main.tex:880-909`): for every `N ≥ 1`, letting
`S_N = ∑_{i=1}^N 1 / (s_i - 1)`, there exists a finite monotone submodular max-min instance
`(P, J, f)` (`f ∅ = 0`) with `5 ≤ optMin P J f` such that for every threshold `τ > 0`, Algorithm 1
admits a valid execution trace `T` achieving
`T.toAllocation.fMin f / optMin P J f ≤ (2 + S_N) / (4 + 3 * S_N)`. -/
theorem theorem_sylvester_tightness (N : ℕ) (hN : 1 ≤ N) :
    let S := sylvesterPartialSum N
    ∃ (P J : Type) (_ : Fintype P) (_ : Nonempty P) (_ : DecidableEq P)
      (_ : Fintype J) (_ : DecidableEq J) (f : Finset J → ℝ),
      IsSubmodular f ∧ Monotone f ∧ f ∅ = 0 ∧
      5 ≤ optMin P J f ∧
      ∀ τ : ℝ, 0 < τ →
        ∃ T : GreedyTrace P J f τ (Fintype.card J),
          T.toAllocation.fMin f / optMin P J f ≤ (2 + S) / (4 + 3 * S) := by
  cases N with
  | zero => omega
  | succ n =>
    dsimp only
    let S := sylvesterPartialSum (n + 1)
    obtain ⟨Astar, j₀, hj₀, hAstar⟩ := sylvester_astar n
    have hδ0 : 0 ≤ sylDelta n := (sylDelta_bounds n).1.le
    obtain ⟨K, N', _, _, f', hf'_sub, hf'_mono, hf'_0, hopt5, hT'⟩ :=
      lem_additive_app (sylWeight_pos n) hδ0 Astar hj₀ hAstar
        (fun τ hτ ↦ sylvester_greedy_trace n hτ)
    have hS1 : 1 ≤ S := sylvesterPartialSum_ge_one (Nat.succ_pos n)
    have hden_pos : 0 < 4 + 3 * S := by linarith
    have hratio_eq : (2 + sylDelta n) / 5 = (2 + S) / (4 + 3 * S) := by
      unfold sylDelta
      change (2 + (2 - S) / (4 + 3 * S)) / 5 = (2 + S) / (4 + 3 * S)
      field_simp
      ring
    exact exist_of_lifted_ratio hf'_sub hf'_mono hf'_0 hopt5 hδ0 hratio_eq hT'

/-- Concrete `N = 4` tightness corollary (`main.tex:908-909`): Algorithm 1 cannot guarantee an
approximation ratio better than `155 / 381 < 407 / 1000` (`≈ 0.406824`). -/
theorem theorem_sylvester_tightness_four :
    ∃ (P J : Type) (_ : Fintype P) (_ : Nonempty P) (_ : DecidableEq P)
      (_ : Fintype J) (_ : DecidableEq J) (f : Finset J → ℝ),
      IsSubmodular f ∧ Monotone f ∧ f ∅ = 0 ∧
      5 ≤ optMin P J f ∧
      ∀ τ : ℝ, 0 < τ →
        ∃ T : GreedyTrace P J f τ (Fintype.card J),
          T.toAllocation.fMin f / optMin P J f ≤ 155 / 381 := by
  obtain ⟨P, J, hFP, hNP, hDP, hFJ, hDJ, f, hsub, hmono, h0, hopt5, hT⟩ :=
    theorem_sylvester_tightness 4 (by decide)
  refine ⟨P, J, hFP, hNP, hDP, hFJ, hDJ, f, hsub, hmono, h0, hopt5, fun τ hτ ↦ ?_⟩
  obtain ⟨T, hle⟩ := hT τ hτ
  refine ⟨T, hle.trans (le_of_eq ?_)⟩
  rw [sylvesterPartialSum_four]
  norm_num

end SylvesterFamily

end Papers.arxiv_2604_12417
