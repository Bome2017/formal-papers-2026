module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, Hoa T. Vu, "Nearly Optimal Bounds
   for Computing Decision Tree Splits in Data Streams", arXiv:2604.20394,
   https://arxiv.org/abs/2604.20394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Algebra.Ring.Int.Units
public import Papers.arxiv_2604_20394.Defs
public import Papers.arxiv_2604_20394.IndexLowerBound
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Pass Streaming Space Lower Bounds for Decision Tree Splits

Unconditional Lean 4 formalization of Section 3 of `arXiv:2604.20394` (Theorems
`thm:lb-regression`, `thm:lb-misclassification`, and `thm:lb-gini`, together with all five
intermediate claims) via reductions from one-way randomized `INDEX` (`IndexLowerBound.lean`).

## Main definitions

* `alicePos`, `bobLeftPos`, `bobRightPos`, `jMinus`, `jPlus`: canonical feature and competing
  split coordinates in `[2n + 1]` for the `INDEX_n` reductions.
* `regAliceStream`, `regBobStream`, `regFullStream`: regression reduction stream (`B = n`,
  `T = 100 n²`, `m = 201 n²`).
* `clsAliceStream`, `clsBobStream`, `clsFullStream`: classification reduction stream (`B = n`,
  `T = 4 n²`, `m = 9 n²`).

## Main results

* `reg_far_splits_ge`, `reg_middle_splits_le`, `reg_opt_eq_min_middle`, `reg_gap_and_reveal`:
  Claims 1–2 and gap analysis for Section 3.1.
* `lb_regression`, `lb_regression_nat`: Theorem `thm:lb-regression` (`Ω(M² / ε)` space lower
  bound for real `[0, M]` and discrete `{0, …, M}` regression labels).
* `cls_far_splits_ge`, `cls_middle_splits_le`, `cls_gap_and_reveal`: Claims
  `claim:far-splits-classification`, `claim:middle-splits-classification`, and
  `claim:gap-classification` (Section 3.2).
* `lb_misclassification`: Theorem `thm:lb-misclassification` (`Ω(1 / ε)` space lower bound).
* `lb_gini`: Theorem `thm:lb-gini` (`Ω(1 / ε)` space lower bound via `L_Gini = 2 L_MSE`).
-/

public section

namespace Papers.arxiv_2604_20394

open Cslib Cslib.Streaming Finset

/-! ### Shared Indexing for `INDEX_n` Reductions (`N = 2n + 1`) -/

/-- Alice's `k`-th block feature position (`2(k + 1)` in 1-based indexing, `2k + 1` in 0-based). -/
def alicePos {n : ℕ} (k : Fin n) : Fin (2 * n + 1) :=
  ⟨2 * k.val + 1, by omega⟩

/-- Bob's left anchor position (`2(i + 1) - 1` in 1-based, `2i` in 0-based). -/
def bobLeftPos {n : ℕ} (i : Fin n) : Fin (2 * n + 1) :=
  ⟨2 * i.val, by omega⟩

/-- Bob's right anchor position (`2(i + 1) + 1` in 1-based, `2i + 2` in 0-based). -/
def bobRightPos {n : ℕ} (i : Fin n) : Fin (2 * n + 1) :=
  ⟨2 * i.val + 2, by omega⟩

/-- Left competing split `j⁻ = 2(i + 1) - 1 = 2i + 1` (places `alicePos i` on the right). -/
def jMinus {n : ℕ} (i : Fin n) : Fin (2 * n + 2) :=
  ⟨2 * i.val + 1, by omega⟩

/-- Right competing split `j⁺ = 2(i + 1) = 2i + 2` (places `alicePos i` on the left). -/
def jPlus {n : ℕ} (i : Fin n) : Fin (2 * n + 2) :=
  ⟨2 * i.val + 2, by omega⟩

private theorem floor_ge_half_of_one_le {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (Nat.floor x : ℝ) := by
  have h1 : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by
    exact_mod_cast (Nat.le_floor (by norm_cast : ((1 : ℕ) : ℝ) ≤ x))
  have hlt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
  linarith

/-! ### Section 3.1: Lower Bound for Regression (`thm:lb-regression`) -/

/-- Alice's regression prefix: for each `k ∈ Fin n`, `n` copies of `(2k + 1, z_k)`. -/
def regAliceStream (n : ℕ) (z : BitString n) : List (Fin (2 * n + 1) × ℝ) :=
  (List.finRange n).flatMap fun k ↦ List.replicate n (alicePos k, if z k then (1 : ℝ) else 0)

/-- Bob's regression suffix: `100 n²` copies of `(2i, 0)` and `100 n²` copies of `(2i + 2, 1)`. -/
def regBobStream (n : ℕ) (i : Fin n) : List (Fin (2 * n + 1) × ℝ) :=
  List.replicate (100 * n ^ 2) (bobLeftPos i, (0 : ℝ)) ++
    List.replicate (100 * n ^ 2) (bobRightPos i, (1 : ℝ))

/-- Full regression reduction stream `S = S_A(z) ++ S_B(i)` of length `201 n²`. -/
def regFullStream (n : ℕ) (z : BitString n) (i : Fin n) : List (Fin (2 * n + 1) × ℝ) :=
  regAliceStream n z ++ regBobStream n i

theorem regAliceStream_length (n : ℕ) (z : BitString n) :
    (regAliceStream n z).length = n ^ 2 := by
  simp [regAliceStream, List.length_flatMap, List.map_const', sq]

theorem regBobStream_length (n : ℕ) (i : Fin n) :
    (regBobStream n i).length = 200 * n ^ 2 := by
  simp [regBobStream]
  omega

theorem regFullStream_length (n : ℕ) (z : BitString n) (i : Fin n) :
    (regFullStream n z i).length = 201 * n ^ 2 := by
  rw [regFullStream, List.length_append, regAliceStream_length, regBobStream_length]
  omega

private theorem regAliceStream_mem_zero_one (n : ℕ) (z : BitString n) :
    ∀ p ∈ regAliceStream n z, p.2 = 0 ∨ p.2 = 1 := by
  intro p hp
  simp only [regAliceStream, List.mem_flatMap, List.mem_replicate] at hp
  rcases hp with ⟨k, -, -, rfl⟩
  cases z k <;> simp

private theorem rangeLabels_regAlice_single (n : ℕ) (z : BitString n) (i : Fin n) :
    rangeLabels (regAliceStream n z) (2 * i.val + 1) (2 * i.val + 2) =
      List.replicate n (if z i then (1 : ℝ) else 0) := by
  have haux : ∀ (L : List (Fin n)), L.Nodup →
      rangeLabels (L.flatMap fun k ↦ List.replicate n (alicePos k, if z k then (1 : ℝ) else 0))
        (2 * i.val + 1) (2 * i.val + 2) =
      if i ∈ L then List.replicate n (if z i then (1 : ℝ) else 0) else [] := by
    intro L hnodup
    induction L with
    | nil => simp
    | cons k ks ih =>
      rw [List.nodup_cons] at hnodup
      rw [List.flatMap_cons, rangeLabels_append, rangeLabels_replicate, ih hnodup.2]
      by_cases hki : k = i
      · subst hki
        have hcond : 2 * k.val + 1 ≤ (alicePos k).val ∧ (alicePos k).val < 2 * k.val + 2 := by
          simp [alicePos]
        rw [ite_eq_left hcond, ite_eq_right hnodup.1, ite_eq_left List.mem_cons_self,
          List.append_nil]
      · have hne : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
        have hcond : ¬(2 * i.val + 1 ≤ (alicePos k).val ∧ (alicePos k).val < 2 * i.val + 2) := by
          simp only [alicePos]; omega
        rw [ite_eq_right hcond, List.nil_append]
        have hmem : (i ∈ k :: ks) ↔ i ∈ ks := by simp [Ne.symm hki]
        simp only [hmem]
  have h := haux (List.finRange n) (List.nodup_finRange n)
  rw [ite_eq_left (List.mem_finRange i)] at h
  exact h

private theorem rangeLabels_regFull_middle_block (n : ℕ) (z : BitString n) (i : Fin n) :
    rangeLabels (regFullStream n z i) (2 * i.val + 1) (2 * i.val + 2) =
      List.replicate n (if z i then (1 : ℝ) else 0) := by
  rw [regFullStream, regBobStream, rangeLabels_append, rangeLabels_append,
    rangeLabels_regAlice_single, rangeLabels_replicate, rangeLabels_replicate]
  have hL : ¬(2 * i.val + 1 ≤ (bobLeftPos i).val ∧ (bobLeftPos i).val < 2 * i.val + 2) := by
    simp only [bobLeftPos]; omega
  have hR : ¬(2 * i.val + 1 ≤ (bobRightPos i).val ∧ (bobRightPos i).val < 2 * i.val + 2) := by
    simp only [bobRightPos]; omega
  rw [ite_eq_right hL, ite_eq_right hR, List.append_nil, List.append_nil]

/-- **Section 3.1, Claim 1 (`arXiv:2604.20394`, L804–809)**:
For every split `j ∉ {j⁻, j⁺}`, the regression loss satisfies `L(j) ≥ 50 / 201`. -/
theorem reg_far_splits_ge {n : ℕ} (hn : 1 ≤ n) (z : BitString n) (i : Fin n)
    {j : Fin (2 * n + 2)} (hjm : j ≠ jMinus i) (hjp : j ≠ jPlus i) :
    (50 : ℝ) / 201 ≤ regressionLoss (regFullStream n z i) j := by
  have hm_pos : 0 < (regFullStream n z i).length := by
    rw [regFullStream_length]; positivity
  have hmR : ((regFullStream n z i).length : ℝ) = 201 * (n : ℝ) ^ 2 := by
    rw [regFullStream_length]; push_cast; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hanchor_lb : ∀ (l rest : List ℝ),
      l.Perm (rest ++ (List.replicate (100 * n ^ 2) (0 : ℝ) ++
        List.replicate (100 * n ^ 2) (1 : ℝ))) →
      (50 : ℝ) * (n : ℝ) ^ 2 ≤ listSSE l := by
    intro l rest hperm
    have hge := listSSE_ge_block_of_perm hperm
    set c : ℝ := listMean l
    have hcalc : ((List.replicate (100 * n ^ 2) (0 : ℝ) ++
        List.replicate (100 * n ^ 2) (1 : ℝ)).map fun y ↦ (y - c) ^ 2).sum =
        (100 * (n : ℝ) ^ 2) * ((0 - c) ^ 2 + (1 - c) ^ 2) := by
      rw [List.map_append, List.sum_append, List.map_replicate, List.map_replicate,
        List.sum_replicate, List.sum_replicate, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    have hquad : (1 : ℝ) / 2 ≤ (0 - c) ^ 2 + (1 - c) ^ 2 := by nlinarith [sq_nonneg (c - 1 / 2)]
    have hmul : (50 : ℝ) * (n : ℝ) ^ 2 ≤
        (100 * (n : ℝ) ^ 2) * ((0 - c) ^ 2 + (1 - c) ^ 2) := by nlinarith
    linarith
  have hne1 : j.val ≠ 2 * i.val + 1 := fun h ↦ hjm (Fin.ext h)
  have hne2 : j.val ≠ 2 * i.val + 2 := fun h ↦ hjp (Fin.ext h)
  have hsse_ge : (50 : ℝ) * (n : ℝ) ^ 2 ≤
      rangeSSE (regFullStream n z i) 0 j.val +
        rangeSSE (regFullStream n z i) j.val (2 * n + 1) := by
    by_cases hle : j.val ≤ 2 * i.val
    · -- Both anchors lie on the right side `[j, 2n + 1)`.
      have hL_nn := rangeSSE_nonneg (regFullStream n z i) 0 j.val
      have hR_eq : rangeLabels (regFullStream n z i) j.val (2 * n + 1) =
          rangeLabels (regAliceStream n z) j.val (2 * n + 1) ++
          (List.replicate (100 * n ^ 2) (0 : ℝ) ++ List.replicate (100 * n ^ 2) (1 : ℝ)) := by
        rw [regFullStream, regBobStream, rangeLabels_append, rangeLabels_append,
          rangeLabels_replicate, rangeLabels_replicate]
        have hcL : j.val ≤ (bobLeftPos i).val ∧ (bobLeftPos i).val < 2 * n + 1 := by
          simp only [bobLeftPos]; omega
        have hcR : j.val ≤ (bobRightPos i).val ∧ (bobRightPos i).val < 2 * n + 1 := by
          simp only [bobRightPos]; omega
        rw [ite_eq_left hcL, ite_eq_left hcR]
      have hR_ge : (50 : ℝ) * (n : ℝ) ^ 2 ≤ rangeSSE (regFullStream n z i) j.val (2 * n + 1) := by
        rw [rangeSSE_eq_listSSE, hR_eq]
        exact hanchor_lb _ _ (List.Perm.refl _)
      linarith
    · -- `2 * i.val + 3 ≤ j.val`: both anchors lie on the left side `[0, j)`.
      have hge3 : 2 * i.val + 3 ≤ j.val := by omega
      have hR_nn := rangeSSE_nonneg (regFullStream n z i) j.val (2 * n + 1)
      have hL_eq : rangeLabels (regFullStream n z i) 0 j.val =
          rangeLabels (regAliceStream n z) 0 j.val ++
          (List.replicate (100 * n ^ 2) (0 : ℝ) ++ List.replicate (100 * n ^ 2) (1 : ℝ)) := by
        rw [regFullStream, regBobStream, rangeLabels_append, rangeLabels_append,
          rangeLabels_replicate, rangeLabels_replicate]
        have hcL : 0 ≤ (bobLeftPos i).val ∧ (bobLeftPos i).val < j.val := by
          simp only [bobLeftPos]; omega
        have hcR : 0 ≤ (bobRightPos i).val ∧ (bobRightPos i).val < j.val := by
          simp only [bobRightPos]; omega
        rw [ite_eq_left hcL, ite_eq_left hcR]
      have hL_ge : (50 : ℝ) * (n : ℝ) ^ 2 ≤ rangeSSE (regFullStream n z i) 0 j.val := by
        rw [rangeSSE_eq_listSSE, hL_eq]
        exact hanchor_lb _ _ (List.Perm.refl _)
      linarith
  have hmul := mul_regressionLoss_eq_sse_add_sse hm_pos j
  rw [hmR] at hmul
  have hden_pos : (0 : ℝ) < 201 * (n : ℝ) ^ 2 := by positivity
  have hle_mul : (50 : ℝ) / 201 * (201 * (n : ℝ) ^ 2) ≤
      (201 * (n : ℝ) ^ 2) * regressionLoss (regFullStream n z i) j := by
    have : (50 : ℝ) / 201 * (201 * (n : ℝ) ^ 2) = 50 * (n : ℝ) ^ 2 := by ring
    linarith
  nlinarith

/-- **Section 3.1, Claim 2 (`arXiv:2604.20394`, L836–838)**:
For `j ∈ {j⁻, j⁺}`, the regression loss satisfies `L(j) ≤ 1 / 201`. -/
theorem reg_middle_splits_le {n : ℕ} (hn : 1 ≤ n) (z : BitString n) (i : Fin n)
    {j : Fin (2 * n + 2)} (hj : j = jMinus i ∨ j = jPlus i) :
    regressionLoss (regFullStream n z i) j ≤ (1 : ℝ) / 201 := by
  have hm_pos : 0 < (regFullStream n z i).length := by
    rw [regFullStream_length]; positivity
  have hmR : ((regFullStream n z i).length : ℝ) = 201 * (n : ℝ) ^ 2 := by
    rw [regFullStream_length]; push_cast; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hj_bounds : 2 * i.val + 1 ≤ j.val ∧ j.val ≤ 2 * i.val + 2 := by
    rcases hj with rfl | rfl
    · simp [jMinus]
    · simp [jPlus]
  have hsq01 : ∀ (L : List ℝ), (∀ y ∈ L, y = 0 ∨ y = 1) →
      (L.map fun y ↦ (y - 0) ^ 2).sum ≤ (L.length : ℝ) ∧
      (L.map fun y ↦ (y - 1) ^ 2).sum ≤ (L.length : ℝ) := by
    intro L hL
    induction L with
    | nil => simp
    | cons y ys ih =>
      have hy := hL y List.mem_cons_self
      have hys := ih fun u hu ↦ hL u (List.mem_cons_of_mem y hu)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rcases hy with rfl | rfl
      · exact ⟨by linarith [hys.1, show ((0 : ℝ) - 0) ^ 2 = 0 by norm_num],
               by linarith [hys.2, show ((0 : ℝ) - 1) ^ 2 = 1 by norm_num]⟩
      · exact ⟨by linarith [hys.1, show ((1 : ℝ) - 0) ^ 2 = 1 by norm_num],
               by linarith [hys.2, show ((1 : ℝ) - 1) ^ 2 = 0 by norm_num]⟩
  have hmem_rl : ∀ (a b : ℕ) (y : ℝ), y ∈ rangeLabels (regAliceStream n z) a b → y = 0 ∨ y = 1 := by
    intro a b y hy
    have hsub : ∀ s : List (Fin (2 * n + 1) × ℝ), (∀ p ∈ s, p.2 = 0 ∨ p.2 = 1) →
        ∀ u ∈ rangeLabels s a b, u = 0 ∨ u = 1 := by
      intro s hs u hu
      induction s with
      | nil => simp at hu
      | cons p ps ih =>
        rw [rangeLabels_cons] at hu
        by_cases h : a ≤ p.1.val ∧ p.1.val < b
        · rw [ite_eq_left h] at hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hs p List.mem_cons_self
          · exact ih (fun q hq ↦ hs q (List.mem_cons_of_mem p hq)) hu'
        · rw [ite_eq_right h] at hu
          exact ih (fun q hq ↦ hs q (List.mem_cons_of_mem p hq)) hu
    exact hsub _ (regAliceStream_mem_zero_one n z) y hy
  have hL_eq : rangeLabels (regFullStream n z i) 0 j.val =
      rangeLabels (regAliceStream n z) 0 j.val ++ List.replicate (100 * n ^ 2) (0 : ℝ) := by
    rw [regFullStream, regBobStream, rangeLabels_append, rangeLabels_append,
      rangeLabels_replicate, rangeLabels_replicate]
    have hcL : 0 ≤ (bobLeftPos i).val ∧ (bobLeftPos i).val < j.val := by
      simp only [bobLeftPos]; omega
    have hcR : ¬(0 ≤ (bobRightPos i).val ∧ (bobRightPos i).val < j.val) := by
      simp only [bobRightPos]; omega
    rw [ite_eq_left hcL, ite_eq_right hcR, List.append_nil]
  have hR_eq : rangeLabels (regFullStream n z i) j.val (2 * n + 1) =
      rangeLabels (regAliceStream n z) j.val (2 * n + 1) ++
        List.replicate (100 * n ^ 2) (1 : ℝ) := by
    rw [regFullStream, regBobStream, rangeLabels_append, rangeLabels_append,
      rangeLabels_replicate, rangeLabels_replicate]
    have hcL : ¬(j.val ≤ (bobLeftPos i).val ∧ (bobLeftPos i).val < 2 * n + 1) := by
      simp only [bobLeftPos]; omega
    have hcR : j.val ≤ (bobRightPos i).val ∧ (bobRightPos i).val < 2 * n + 1 := by
      simp only [bobRightPos]; omega
    rw [ite_eq_right hcL, ite_eq_left hcR, List.nil_append]
  have hL_le : rangeSSE (regFullStream n z i) 0 j.val ≤
      ((rangeLabels (regAliceStream n z) 0 j.val).length : ℝ) := by
    rw [rangeSSE_eq_listSSE, hL_eq]
    refine (listSSE_le_sum_sq_sub _ 0).trans ?_
    rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    have h0 := (hsq01 _ (hmem_rl 0 j.val)).1
    linarith
  have hR_le : rangeSSE (regFullStream n z i) j.val (2 * n + 1) ≤
      ((rangeLabels (regAliceStream n z) j.val (2 * n + 1)).length : ℝ) := by
    rw [rangeSSE_eq_listSSE, hR_eq]
    refine (listSSE_le_sum_sq_sub _ 1).trans ?_
    rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    have h1 := (hsq01 _ (hmem_rl j.val (2 * n + 1))).2
    linarith
  have hlen_sum : (rangeLabels (regAliceStream n z) 0 j.val).length +
      (rangeLabels (regAliceStream n z) j.val (2 * n + 1)).length = n ^ 2 := by
    have hjN : j.val ≤ 2 * n + 1 := Nat.le_of_lt_succ j.isLt
    have hperm := rangeLabels_perm_split (regAliceStream n z) (Nat.zero_le j.val) hjN
    have hlen_all : (rangeLabels (regAliceStream n z) 0 (2 * n + 1)).length =
        (regAliceStream n z).length := by
      have hfilt : ∀ s : List (Fin (2 * n + 1) × ℝ),
          (rangeLabels s 0 (2 * n + 1)).length = s.length := by
        intro s
        induction s with
        | nil => simp
        | cons p ps ih =>
          rw [rangeLabels_cons, ite_eq_left ⟨Nat.zero_le _, p.1.isLt⟩, List.length_cons,
            List.length_cons, ih]
      exact hfilt _
    have hp := hperm.length_eq
    rw [List.length_append] at hp
    rw [← hp, hlen_all, regAliceStream_length]
  have hsum_sse : rangeSSE (regFullStream n z i) 0 j.val +
      rangeSSE (regFullStream n z i) j.val (2 * n + 1) ≤ (n : ℝ) ^ 2 := by
    have hlenR : ((rangeLabels (regAliceStream n z) 0 j.val).length : ℝ) +
        ((rangeLabels (regAliceStream n z) j.val (2 * n + 1)).length : ℝ) = (n : ℝ) ^ 2 := by
      exact_mod_cast hlen_sum
    linarith
  have hmul := mul_regressionLoss_eq_sse_add_sse hm_pos j
  rw [hmR] at hmul
  nlinarith

/-- Consequence of Claims 1 & 2 (Section 3.1, L849–852):
`OPT = min {L(j⁻), L(j⁺)}`. -/
theorem reg_opt_eq_min_middle {n : ℕ} (hn : 1 ≤ n) (z : BitString n) (i : Fin n) :
    regressionOpt (regFullStream n z i) =
      min (regressionLoss (regFullStream n z i) (jMinus i))
        (regressionLoss (regFullStream n z i) (jPlus i)) := by
  apply le_antisymm
  · exact le_min (regressionOpt_le _ _) (regressionOpt_le _ _)
  · obtain ⟨jStar, hjStar⟩ := exists_regressionOpt_split (regFullStream n z i)
    rw [← hjStar]
    by_cases hjm : jStar = jMinus i
    · rw [hjm]; exact min_le_left _ _
    · by_cases hjp : jStar = jPlus i
      · rw [hjp]; exact min_le_right _ _
      · have hfar := reg_far_splits_ge hn z i hjm hjp
        have hmid := reg_middle_splits_le hn z i (Or.inl rfl)
        exact (min_le_left _ _).trans (by linarith)

/-- **Section 3.1, Gap & Bit Revelation (`arXiv:2604.20394`, L855–944)**:
- If `z i = true` (`v = 1`), then `L(j⁺) - L(j⁻) > 1 / (804 n)`.
- If `z i = false` (`v = 0`), then `L(j⁻) - L(j⁺) > 1 / (804 n)`. -/
theorem reg_gap_and_reveal {n : ℕ} (hn : 1 ≤ n) (z : BitString n) (i : Fin n) :
    (z i = true →
      (1 : ℝ) / (804 * (n : ℝ)) <
        regressionLoss (regFullStream n z i) (jPlus i) -
          regressionLoss (regFullStream n z i) (jMinus i)) ∧
    (z i = false →
      (1 : ℝ) / (804 * (n : ℝ)) <
        regressionLoss (regFullStream n z i) (jMinus i) -
          regressionLoss (regFullStream n z i) (jPlus i)) := by
  set s := regFullStream n z i
  set v : ℝ := if z i then 1 else 0
  set DL : List ℝ := rangeLabels s 0 (2 * i.val + 1)
  set DR : List ℝ := rangeLabels s (2 * i.val + 2) (2 * n + 1)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hm_pos : 0 < s.length := by rw [regFullStream_length]; positivity
  have hmR : (s.length : ℝ) = 201 * (n : ℝ) ^ 2 := by rw [regFullStream_length]; push_cast; ring
  -- Express `rangeSSE` for `j⁺` and `j⁻` via `DL`, `DR`, and Lemma `lem:add-block`.
  have hmid_blk : rangeLabels s (2 * i.val + 1) (2 * i.val + 2) = List.replicate n v :=
    rangeLabels_regFull_middle_block n z i
  have hpermL : (rangeLabels s 0 (jPlus i).val).Perm (DL ++ List.replicate n v) := by
    have hsplit := rangeLabels_perm_split s (Nat.zero_le (2 * i.val + 1))
      (show 2 * i.val + 1 ≤ (jPlus i).val by simp [jPlus])
    have hjval : (jPlus i).val = 2 * i.val + 2 := rfl
    rw [hjval] at hsplit ⊢
    rw [hmid_blk] at hsplit
    exact hsplit
  have hpermR : (rangeLabels s (jMinus i).val (2 * n + 1)).Perm (DR ++ List.replicate n v) := by
    have hsplit := rangeLabels_perm_split s
      (show (jMinus i).val ≤ 2 * i.val + 2 by simp [jMinus])
      (show 2 * i.val + 2 ≤ 2 * n + 1 by omega)
    have hjval : (jMinus i).val = 2 * i.val + 1 := rfl
    rw [hjval] at hsplit ⊢
    rw [hmid_blk] at hsplit
    exact hsplit.trans (List.perm_append_comm)
  have hsse_jPlus_L : rangeSSE s 0 (jPlus i).val =
      listSSE DL + ((DL.length : ℝ) * (n : ℝ) / ((DL.length : ℝ) + (n : ℝ))) *
        (listMean DL - v) ^ 2 := by
    rw [rangeSSE_eq_listSSE, listSSE_perm hpermL, sse_add_uniform_block]
  have hsse_jMinus_R : rangeSSE s (jMinus i).val (2 * n + 1) =
      listSSE DR + ((DR.length : ℝ) * (n : ℝ) / ((DR.length : ℝ) + (n : ℝ))) *
        (listMean DR - v) ^ 2 := by
    rw [rangeSSE_eq_listSSE, listSSE_perm hpermR, sse_add_uniform_block]
  have hsse_jMinus_L : rangeSSE s 0 (jMinus i).val = listSSE DL := by
    rw [rangeSSE_eq_listSSE]; rfl
  have hsse_jPlus_R : rangeSSE s (jPlus i).val (2 * n + 1) = listSSE DR := by
    rw [rangeSSE_eq_listSSE]; rfl
  have hdiff_eq : regressionLoss s (jPlus i) - regressionLoss s (jMinus i) =
      ((1 : ℝ) / (201 * (n : ℝ))) *
        (((DL.length : ℝ) / ((DL.length : ℝ) + (n : ℝ))) * (listMean DL - v) ^ 2 -
         ((DR.length : ℝ) / ((DR.length : ℝ) + (n : ℝ))) * (listMean DR - v) ^ 2) := by
    have h1 := mul_regressionLoss_eq_sse_add_sse hm_pos (jPlus i)
    have h2 := mul_regressionLoss_eq_sse_add_sse hm_pos (jMinus i)
    rw [hmR, hsse_jPlus_L, hsse_jPlus_R] at h1
    rw [hmR, hsse_jMinus_L, hsse_jMinus_R] at h2
    have hden_ne : (201 * (n : ℝ) ^ 2) ≠ 0 := by positivity
    have heq1 : ((DL.length : ℝ) * (n : ℝ) / ((DL.length : ℝ) + (n : ℝ))) =
        (n : ℝ) * ((DL.length : ℝ) / ((DL.length : ℝ) + (n : ℝ))) := by ring
    have heq2 : ((DR.length : ℝ) * (n : ℝ) / ((DR.length : ℝ) + (n : ℝ))) =
        (n : ℝ) * ((DR.length : ℝ) / ((DR.length : ℝ) + (n : ℝ))) := by ring
    rw [heq1] at h1
    rw [heq2] at h2
    have hsub : (201 * (n : ℝ) ^ 2) * (regressionLoss s (jPlus i) - regressionLoss s (jMinus i)) =
        (n : ℝ) * (((DL.length : ℝ) / ((DL.length : ℝ) + (n : ℝ))) * (listMean DL - v) ^ 2 -
          ((DR.length : ℝ) / ((DR.length : ℝ) + (n : ℝ))) * (listMean DR - v) ^ 2) := by
      linarith [h1, h2]
    apply mul_left_cancel₀ hden_ne
    rw [hsub]
    field_simp [hn_pos.ne']
  -- Helper bounds for Alice's range labels (length `≤ n²`, sum in `[0, length]`).
  have halice_bounds : ∀ a b : ℕ,
      (rangeLabels (regAliceStream n z) a b).length ≤ n ^ 2 ∧
      0 ≤ (rangeLabels (regAliceStream n z) a b).sum ∧
      (rangeLabels (regAliceStream n z) a b).sum ≤
        ((rangeLabels (regAliceStream n z) a b).length : ℝ) := by
    intro a b
    have hlen : (rangeLabels (regAliceStream n z) a b).length ≤ n ^ 2 := by
      rw [rangeLabels_length, ← regAliceStream_length n z]
      have hcnt : ∀ t : List (Fin (2 * n + 1) × ℝ), rangeCount t a b ≤ t.length := by
        intro t
        induction t with
        | nil => simp
        | cons p ps ih =>
          rw [rangeCount_cons, List.length_cons]
          split_ifs <;> omega
      exact hcnt _
    have hsum_aux : ∀ (L : List ℝ), (∀ y ∈ L, y = 0 ∨ y = 1) →
        0 ≤ L.sum ∧ L.sum ≤ (L.length : ℝ) := by
      intro L hL
      induction L with
      | nil => simp
      | cons y ys ih =>
        have hy := hL y List.mem_cons_self
        have hys := ih fun u hu ↦ hL u (List.mem_cons_of_mem y hu)
        simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        rcases hy with rfl | rfl <;> constructor <;> linarith
    have hmem : ∀ y ∈ rangeLabels (regAliceStream n z) a b, y = 0 ∨ y = 1 := by
      have hsub : ∀ t : List (Fin (2 * n + 1) × ℝ), (∀ p ∈ t, p.2 = 0 ∨ p.2 = 1) →
          ∀ u ∈ rangeLabels t a b, u = 0 ∨ u = 1 := by
        intro t ht u hu
        induction t with
        | nil => simp at hu
        | cons p ps ih =>
          rw [rangeLabels_cons] at hu
          by_cases h : a ≤ p.1.val ∧ p.1.val < b
          · rw [ite_eq_left h] at hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact ht p List.mem_cons_self
            · exact ih (fun q hq ↦ ht q (List.mem_cons_of_mem p hq)) hu'
          · rw [ite_eq_right h] at hu
            exact ih (fun q hq ↦ ht q (List.mem_cons_of_mem p hq)) hu
      exact hsub _ (regAliceStream_mem_zero_one n z)
    exact ⟨hlen, hsum_aux _ hmem⟩
  -- Explicit forms of `DL` and `DR`.
  have hDL_eq : DL = rangeLabels (regAliceStream n z) 0 (2 * i.val + 1) ++
      List.replicate (100 * n ^ 2) (0 : ℝ) := by
    simp only [DL, s, regFullStream, regBobStream, rangeLabels_append, rangeLabels_replicate]
    have hcL : 0 ≤ (bobLeftPos i).val ∧ (bobLeftPos i).val < 2 * i.val + 1 := by
      simp only [bobLeftPos]; omega
    have hcR : ¬(0 ≤ (bobRightPos i).val ∧ (bobRightPos i).val < 2 * i.val + 1) := by
      simp only [bobRightPos]; omega
    rw [ite_eq_left hcL, ite_eq_right hcR, List.append_nil]
  have hDR_eq : DR = rangeLabels (regAliceStream n z) (2 * i.val + 2) (2 * n + 1) ++
      List.replicate (100 * n ^ 2) (1 : ℝ) := by
    simp only [DR, s, regFullStream, regBobStream, rangeLabels_append, rangeLabels_replicate]
    have hcL : ¬(2 * i.val + 2 ≤ (bobLeftPos i).val ∧ (bobLeftPos i).val < 2 * n + 1) := by
      simp only [bobLeftPos]; omega
    have hcR : 2 * i.val + 2 ≤ (bobRightPos i).val ∧ (bobRightPos i).val < 2 * n + 1 := by
      simp only [bobRightPos]; omega
    rw [ite_eq_right hcL, ite_eq_left hcR, List.nil_append]
  -- Bounds on `|DL|, |DR|, listMean DL, listMean DR`.
  have ⟨hAL_len, hAL_s0, hAL_sle⟩ := halice_bounds 0 (2 * i.val + 1)
  have ⟨hAR_len, hAR_s0, hAR_sle⟩ := halice_bounds (2 * i.val + 2) (2 * n + 1)
  have hDL_len_ge : 100 * (n : ℝ) ^ 2 ≤ (DL.length : ℝ) := by
    rw [hDL_eq, List.length_append, List.length_replicate]
    have : 100 * n ^ 2 ≤ (rangeLabels (regAliceStream n z) 0 (2 * i.val + 1)).length +
        100 * n ^ 2 := Nat.le_add_left _ _
    exact_mod_cast this
  have hDR_len_ge : 100 * (n : ℝ) ^ 2 ≤ (DR.length : ℝ) := by
    rw [hDR_eq, List.length_append, List.length_replicate]
    have : 100 * n ^ 2 ≤ (rangeLabels (regAliceStream n z) (2 * i.val + 2) (2 * n + 1)).length +
        100 * n ^ 2 := Nat.le_add_left _ _
    exact_mod_cast this
  have hDR_len_le : (DR.length : ℝ) ≤ 101 * (n : ℝ) ^ 2 := by
    rw [hDR_eq, List.length_append, List.length_replicate]
    have : (rangeLabels (regAliceStream n z) (2 * i.val + 2) (2 * n + 1)).length +
        100 * n ^ 2 ≤ 101 * n ^ 2 := by omega
    exact_mod_cast this
  have hDL_pos : (0 : ℝ) < (DL.length : ℝ) := lt_of_lt_of_le (by positivity) hDL_len_ge
  have hDR_pos : (0 : ℝ) < (DR.length : ℝ) := lt_of_lt_of_le (by positivity) hDR_len_ge
  have hμ_bounds : 0 ≤ listMean DL ∧ listMean DL ≤ (1 : ℝ) / 100 := by
    rw [listMean_eq_sum_div]
    have hsum : DL.sum = (rangeLabels (regAliceStream n z) 0 (2 * i.val + 1)).sum := by
      rw [hDL_eq, List.sum_append, List.sum_replicate, nsmul_eq_mul, mul_zero, add_zero]
    have hAL_leR : ((rangeLabels (regAliceStream n z) 0 (2 * i.val + 1)).length : ℝ) ≤
        (n : ℝ) ^ 2 := by exact_mod_cast hAL_len
    refine ⟨div_nonneg (by linarith [hsum, hAL_s0]) hDL_pos.le, ?_⟩
    rw [div_le_iff₀ hDL_pos]
    linarith [hsum, hAL_sle, hAL_leR, hDL_len_ge]
  have hγ_bounds : (99 : ℝ) / 100 ≤ listMean DR ∧ listMean DR ≤ 1 := by
    rw [listMean_eq_sum_div]
    have hsum : DR.sum = (rangeLabels (regAliceStream n z) (2 * i.val + 2) (2 * n + 1)).sum +
        100 * (n : ℝ) ^ 2 := by
      rw [hDR_eq, List.sum_append, List.sum_replicate, nsmul_eq_mul, mul_one]
      push_cast; ring
    have hlen : (DR.length : ℝ) =
        ((rangeLabels (regAliceStream n z) (2 * i.val + 2) (2 * n + 1)).length : ℝ) +
          100 * (n : ℝ) ^ 2 := by
      rw [hDR_eq, List.length_append, List.length_replicate]
      push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hDR_pos]
      linarith [hsum, hAR_s0, hDR_len_le]
    · rw [div_le_iff₀ hDR_pos]
      linarith [hsum, hlen, hAR_sle]
  -- Weight bounds `1/2 ≤ a / (a + n) ≤ 1` and `1/2 ≤ b / (b + n) ≤ 1`.
  have hn1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [h1]
  have hwa : (1 : ℝ) / 2 ≤ (DL.length : ℝ) / ((DL.length : ℝ) + (n : ℝ)) ∧
      (DL.length : ℝ) / ((DL.length : ℝ) + (n : ℝ)) ≤ 1 := by
    have hden : (0 : ℝ) < (DL.length : ℝ) + (n : ℝ) := by linarith [hDL_pos, hn_pos]
    exact ⟨(le_div_iff₀ hden).mpr (by linarith [hDL_len_ge, hn1]),
           (div_le_iff₀ hden).mpr (by linarith [hn_pos])⟩
  have hwb : (1 : ℝ) / 2 ≤ (DR.length : ℝ) / ((DR.length : ℝ) + (n : ℝ)) ∧
      (DR.length : ℝ) / ((DR.length : ℝ) + (n : ℝ)) ≤ 1 := by
    have hden : (0 : ℝ) < (DR.length : ℝ) + (n : ℝ) := by linarith [hDR_pos, hn_pos]
    exact ⟨(le_div_iff₀ hden).mpr (by linarith [hDR_len_ge, hn1]),
           (div_le_iff₀ hden).mpr (by linarith [hn_pos])⟩
  have hcoef_pos : (0 : ℝ) < (1 : ℝ) / (201 * (n : ℝ)) := by positivity
  have h804 : (1 : ℝ) / (804 * (n : ℝ)) = ((1 : ℝ) / (201 * (n : ℝ))) * ((1 : ℝ) / 4) := by
    field_simp [hn_pos.ne']; ring
  constructor
  · intro hzt
    have hv1 : v = 1 := by simp [v, hzt]
    rw [hdiff_eq, hv1, h804]
    have h1 : (99 / 100 : ℝ) ^ 2 ≤ (listMean DL - 1) ^ 2 := by
      nlinarith only [hμ_bounds.1, hμ_bounds.2]
    have h2 : (listMean DR - 1) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      nlinarith only [hγ_bounds.1, hγ_bounds.2]
    have hbr : (1 : ℝ) / 4 <
        ((DL.length : ℝ) / ((DL.length : ℝ) + (n : ℝ))) * (listMean DL - 1) ^ 2 -
        ((DR.length : ℝ) / ((DR.length : ℝ) + (n : ℝ))) * (listMean DR - 1) ^ 2 := by
      have ha_term : (1 / 2 : ℝ) * (99 / 100 : ℝ) ^ 2 ≤
          ((DL.length : ℝ) / ((DL.length : ℝ) + (n : ℝ))) * (listMean DL - 1) ^ 2 :=
        mul_le_mul hwa.1 h1 (by positivity) (by linarith only [hwa.1])
      have hb_term : ((DR.length : ℝ) / ((DR.length : ℝ) + (n : ℝ))) * (listMean DR - 1) ^ 2 ≤
          1 * (1 / 100 : ℝ) ^ 2 :=
        mul_le_mul hwb.2 h2 (sq_nonneg _) zero_le_one
      linarith only [ha_term, hb_term]
    exact mul_lt_mul_of_pos_left hbr hcoef_pos
  · intro hzf
    have hv0 : v = 0 := by simp [v, hzf]
    rw [show regressionLoss s (jMinus i) - regressionLoss s (jPlus i) =
      -(regressionLoss s (jPlus i) - regressionLoss s (jMinus i)) by ring,
      hdiff_eq, hv0, h804]
    have h1 : (listMean DL - 0) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      nlinarith only [hμ_bounds.1, hμ_bounds.2]
    have h2 : (99 / 100 : ℝ) ^ 2 ≤ (listMean DR - 0) ^ 2 := by
      nlinarith only [hγ_bounds.1, hγ_bounds.2]
    have hbr : (1 : ℝ) / 4 <
        ((DR.length : ℝ) / ((DR.length : ℝ) + (n : ℝ))) * (listMean DR - 0) ^ 2 -
        ((DL.length : ℝ) / ((DL.length : ℝ) + (n : ℝ))) * (listMean DL - 0) ^ 2 := by
      have hb_term : (1 / 2 : ℝ) * (99 / 100 : ℝ) ^ 2 ≤
          ((DR.length : ℝ) / ((DR.length : ℝ) + (n : ℝ))) * (listMean DR - 0) ^ 2 :=
        mul_le_mul hwb.1 h2 (by positivity) (by linarith only [hwb.1])
      have ha_term : ((DL.length : ℝ) / ((DL.length : ℝ) + (n : ℝ))) * (listMean DL - 0) ^ 2 ≤
          1 * (1 / 100 : ℝ) ^ 2 :=
        mul_le_mul hwa.2 h1 (sq_nonneg _) zero_le_one
      linarith only [ha_term, hb_term]
    have hneg : -(((1 : ℝ) / (201 * (n : ℝ))) *
        (((DL.length : ℝ) / ((DL.length : ℝ) + (n : ℝ))) * (listMean DL - 0) ^ 2 -
         ((DR.length : ℝ) / ((DR.length : ℝ) + (n : ℝ))) * (listMean DR - 0) ^ 2)) =
        ((1 : ℝ) / (201 * (n : ℝ))) *
        (((DR.length : ℝ) / ((DR.length : ℝ) + (n : ℝ))) * (listMean DR - 0) ^ 2 -
         ((DL.length : ℝ) / ((DL.length : ℝ) + (n : ℝ))) * (listMean DL - 0) ^ 2) := by ring
    rw [hneg]
    exact mul_lt_mul_of_pos_left hbr hcoef_pos

/-- Key decoding lemma for Section 3.1: when `n = ⌊1 / (1000 ε')⌋` (`0 < ε' ≤ 10⁻³`), any split
`jHat` achieving `L(jHat) ≤ OPT + ε'` on `regFullStream n z i` uniquely determines `z i` via
`decide (jHat = jMinus i) = z i`. -/
private theorem reg_decode_of_approx {n : ℕ} {ε' : ℝ} (hε'0 : 0 < ε') (hε' : ε' ≤ 1 / 1000)
    (hn_eq : n = Nat.floor (1 / (1000 * ε')))
    (z : BitString n) (i : Fin n) (jHat : Fin (2 * n + 2))
    (happrox : regressionLoss (regFullStream n z i) jHat ≤
      regressionOpt (regFullStream n z i) + ε') :
    decide (jHat = jMinus i) = z i := by
  have hinv_ge : (1 : ℝ) ≤ 1 / (1000 * ε') := by
    rw [one_le_div (by positivity)]; linarith
  have hn : 1 ≤ n := by
    rw [hn_eq]; exact Nat.le_floor (by norm_cast : ((1 : ℕ) : ℝ) ≤ 1 / (1000 * ε'))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_le : (n : ℝ) ≤ 1 / (1000 * ε') := by
    rw [hn_eq]; exact Nat.floor_le (by positivity)
  have hgap_gt : ε' < (1 : ℝ) / (804 * (n : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    have hmul : 1000 * ε' * (n : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hn_le (by positivity : (0 : ℝ) ≤ 1000 * ε')
      rwa [mul_one_div_cancel (by positivity)] at this
    linarith
  have hopt := reg_opt_eq_min_middle hn z i
  have hmid_le : regressionOpt (regFullStream n z i) ≤ (1 : ℝ) / 201 := by
    rw [hopt]
    exact (min_le_left _ _).trans (reg_middle_splits_le hn z i (Or.inl rfl))
  -- `jHat` must lie in `{jMinus i, jPlus i}`.
  have hjHat_mid : jHat = jMinus i ∨ jHat = jPlus i := by
    by_contra hnot
    push Not at hnot
    have hfar := reg_far_splits_ge hn z i hnot.1 hnot.2
    linarith
  have ⟨hgap_t, hgap_f⟩ := reg_gap_and_reveal hn z i
  have hne_mp : jPlus i ≠ jMinus i := fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [jPlus, jMinus] at hv
    omega
  cases hzi : z i
  · -- `z i = false`: `L(j⁺) + ε' < L(j⁻)`, so `jHat = j⁺ ≠ j⁻`.
    have hg := hgap_f hzi
    have hopt_eq : regressionOpt (regFullStream n z i) =
        regressionLoss (regFullStream n z i) (jPlus i) := by
      rw [hopt, min_eq_right (by linarith)]
    rcases hjHat_mid with rfl | rfl
    · linarith
    · simp [hne_mp]
  · -- `z i = true`: `L(j⁻) + ε' < L(j⁺)`, so `jHat = j⁻`.
    have hg := hgap_t hzi
    have hopt_eq : regressionOpt (regFullStream n z i) =
        regressionLoss (regFullStream n z i) (jMinus i) := by
      rw [hopt, min_eq_left (by linarith)]
    rcases hjHat_mid with rfl | rfl
    · simp
    · linarith

/-- Helper for `lb_regression` parameterized by `n = ⌊M² / (1000 ε)⌋`. -/
private theorem lb_regression_aux {σ : Type*} {n s : ℕ} {M ε : ℝ}
    (hM : 0 < M) (hε0 : 0 < ε) (hε : ε ≤ M ^ 2 / 1000)
    (hn_eq : n = Nat.floor (1 / (1000 * (ε / M ^ 2))))
    (μ : Randomized σ (Fin (2 * n + 1) × Set.Icc (0 : ℝ) M) (Fin (2 * n + 2)))
    (hsp : μ.SpaceLE (201 * n ^ 2) s)
    (hsol : μ.Solves (1 / 3)
      (fun t jHat ↦ regressionLoss (liftIccStream t) jHat ≤ regressionOpt (liftIccStream t) + ε)
      (201 * n ^ 2)) :
    n ≤ 15 * s ∧ M ^ 2 / (30000 * ε) ≤ (s : ℝ) := by
  set ε' : ℝ := ε / M ^ 2
  have hε'0 : 0 < ε' := div_pos hε0 (sq_pos_of_pos hM)
  have hε' : ε' ≤ 1 / 1000 := by
    rw [div_le_iff₀ (sq_pos_of_pos hM)]; linarith
  let mkLbl : Bool → Set.Icc (0 : ℝ) M := fun b ↦
    if b then ⟨M, hM.le, le_rfl⟩ else ⟨0, le_rfl, hM.le⟩
  let u : BitString n → List (Fin (2 * n + 1) × Set.Icc (0 : ℝ) M) := fun z ↦
    (List.finRange n).flatMap fun k ↦ List.replicate n (alicePos k, mkLbl (z k))
  let v : Fin n → List (Fin (2 * n + 1) × Set.Icc (0 : ℝ) M) := fun i ↦
    List.replicate (100 * n ^ 2) (bobLeftPos i, mkLbl false) ++
      List.replicate (100 * n ^ 2) (bobRightPos i, mkLbl true)
  have hscale_stream : ∀ z i,
      liftIccStream (u z ++ v i) =
        (regFullStream n z i).map fun p ↦ (p.1, M * p.2) := by
    intro z i
    have hu : liftIccStream (u z) = (regAliceStream n z).map fun p ↦ (p.1, M * p.2) := by
      simp only [u, regAliceStream]
      have hfm : ∀ L : List (Fin n),
          liftIccStream (L.flatMap fun k ↦ List.replicate n (alicePos k, mkLbl (z k))) =
          (L.flatMap fun k ↦ List.replicate n (alicePos k, if z k then (1 : ℝ) else 0)).map
            fun p ↦ (p.1, M * p.2) := by
        intro L
        induction L with
        | nil => simp
        | cons k ks ih =>
          rw [List.flatMap_cons, List.flatMap_cons, liftIccStream_append, List.map_append, ih]
          congr 1
          have hrep : ∀ c : ℕ,
              liftIccStream (List.replicate c (alicePos k, mkLbl (z k))) =
              (List.replicate c (alicePos k, if z k then (1 : ℝ) else 0)).map
                fun p ↦ (p.1, M * p.2) := by
            intro c
            induction c with
            | zero => simp
            | succ c ihc =>
              rw [List.replicate_succ, List.replicate_succ, liftIccStream_cons, List.map_cons, ihc]
              cases z k <;> simp [mkLbl]
          exact hrep n
      exact hfm (List.finRange n)
    have hv : liftIccStream (v i) = (regBobStream n i).map fun p ↦ (p.1, M * p.2) := by
      simp only [v, regBobStream, liftIccStream_append, List.map_append]
      congr 1
      · have hrep : ∀ c : ℕ,
            liftIccStream (List.replicate c (bobLeftPos i, mkLbl false)) =
            (List.replicate c (bobLeftPos i, (0 : ℝ))).map fun p ↦ (p.1, M * p.2) := by
          intro c
          induction c with
          | zero => simp
          | succ c ihc =>
            rw [List.replicate_succ, List.replicate_succ, liftIccStream_cons, List.map_cons, ihc]
            simp [mkLbl]
        exact hrep _
      · have hrep : ∀ c : ℕ,
            liftIccStream (List.replicate c (bobRightPos i, mkLbl true)) =
            (List.replicate c (bobRightPos i, (1 : ℝ))).map fun p ↦ (p.1, M * p.2) := by
          intro c
          induction c with
          | zero => simp
          | succ c ihc =>
            rw [List.replicate_succ, List.replicate_succ, liftIccStream_cons, List.map_cons, ihc]
            simp [mkLbl]
        exact hrep _
    rw [liftIccStream_append, hu, hv, regFullStream, List.map_append]
  have hlen : ∀ z i, (u z ++ v i).length ≤ 201 * n ^ 2 := by
    intro z i
    have h := congrArg List.length (hscale_stream z i)
    rw [liftIccStream_length, List.length_map, regFullStream_length] at h
    omega
  have hn_le : n ≤ 15 * s := by
    refine streaming_space_lower_bound_of_index_reduction hsp hsol u v
      (fun i jHat ↦ decide (jHat = jMinus i)) hlen fun z i jHat hR ↦ ?_
    rw [hscale_stream z i, regressionLoss_scale, regressionOpt_scale] at hR
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
    have happrox : regressionLoss (regFullStream n z i) jHat ≤
        regressionOpt (regFullStream n z i) + ε' := by
      have hmul : M ^ 2 * regressionLoss (regFullStream n z i) jHat ≤
          M ^ 2 * (regressionOpt (regFullStream n z i) + ε') := by
        have hε_eq : M ^ 2 * ε' = ε := by simp only [ε']; field_simp [hM2.ne']
        linarith
      exact le_of_mul_le_mul_left hmul hM2
    exact reg_decode_of_approx hε'0 hε' hn_eq z i jHat happrox
  refine ⟨hn_le, ?_⟩
  have hinv_ge : (1 : ℝ) ≤ 1 / (1000 * ε') := by
    rw [one_le_div (by positivity)]; linarith
  have hhalf := floor_ge_half_of_one_le hinv_ge
  rw [← hn_eq] at hhalf
  have hn_leR : (n : ℝ) ≤ 15 * (s : ℝ) := by exact_mod_cast hn_le
  have hsimp : (1 / (1000 * ε')) / 2 = M ^ 2 / (2000 * ε) := by
    simp only [ε']; field_simp [hε0.ne', hM.ne']; ring
  rw [hsimp] at hhalf
  have hdiv : (M ^ 2 / (2000 * ε)) / 15 = M ^ 2 / (30000 * ε) := by ring
  linarith

/-- **Theorem `thm:lb-regression` (real `[0, M]` labels, `arXiv:2604.20394`, Section 3.1)**:
For any `M > 0` and `0 < ε ≤ M² / 1000`, with `n = ⌊M² / (1000 ε)⌋`, `N = 2n + 1`, and
`m = 201 n²`, any one-pass randomized streaming algorithm using `s` bits of memory that outputs
a split `ĵ` with `L(ĵ) ≤ OPT + ε` with probability at least `2 / 3` satisfies
`n ≤ 15 * s` and `M² / (30000 * ε) ≤ s` (`Ω(M² / ε)` bits). -/
theorem lb_regression {σ : Type*} {M ε : ℝ} {s : ℕ}
    (hM : 0 < M) (hε0 : 0 < ε) (hε : ε ≤ M ^ 2 / 1000)
    (μ : Randomized σ (Fin (2 * Nat.floor (1 / (1000 * (ε / M ^ 2))) + 1) × Set.Icc (0 : ℝ) M)
      (Fin (2 * Nat.floor (1 / (1000 * (ε / M ^ 2))) + 2)))
    (hsp : μ.SpaceLE (201 * Nat.floor (1 / (1000 * (ε / M ^ 2))) ^ 2) s)
    (hsol : μ.Solves (1 / 3)
      (fun t jHat ↦ regressionLoss (liftIccStream t) jHat ≤ regressionOpt (liftIccStream t) + ε)
      (201 * Nat.floor (1 / (1000 * (ε / M ^ 2))) ^ 2)) :
    Nat.floor (1 / (1000 * (ε / M ^ 2))) ≤ 15 * s ∧ M ^ 2 / (30000 * ε) ≤ (s : ℝ) :=
  lb_regression_aux hM hε0 hε rfl μ hsp hsol

/-- Helper for `lb_regression_nat` parameterized by `n = ⌊M² / (1000 ε)⌋`. -/
private theorem lb_regression_nat_aux {σ : Type*} {n M s : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hε : ε ≤ (M : ℝ) ^ 2 / 1000)
    (hn_eq : n = Nat.floor (1 / (1000 * (ε / (M : ℝ) ^ 2))))
    (μ : Randomized σ (Fin (2 * n + 1) × Fin (M + 1)) (Fin (2 * n + 2)))
    (hsp : μ.SpaceLE (201 * n ^ 2) s)
    (hsol : μ.Solves (1 / 3)
      (fun t jHat ↦ regressionLoss (liftNatStream t) jHat ≤ regressionOpt (liftNatStream t) + ε)
      (201 * n ^ 2)) :
    n ≤ 15 * s ∧ (M : ℝ) ^ 2 / (30000 * ε) ≤ (s : ℝ) := by
  set ε' : ℝ := ε / (M : ℝ) ^ 2
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hε'0 : 0 < ε' := div_pos hε0 (sq_pos_of_pos hMpos)
  have hε' : ε' ≤ 1 / 1000 := by
    rw [div_le_iff₀ (sq_pos_of_pos hMpos)]; linarith
  let mkNat : Bool → Fin (M + 1) := fun b ↦ if b then Fin.last M else 0
  let u : BitString n → List (Fin (2 * n + 1) × Fin (M + 1)) := fun z ↦
    (List.finRange n).flatMap fun k ↦ List.replicate n (alicePos k, mkNat (z k))
  let v : Fin n → List (Fin (2 * n + 1) × Fin (M + 1)) := fun i ↦
    List.replicate (100 * n ^ 2) (bobLeftPos i, mkNat false) ++
      List.replicate (100 * n ^ 2) (bobRightPos i, mkNat true)
  have hscale_stream : ∀ z i,
      liftNatStream (u z ++ v i) =
        (regFullStream n z i).map fun p ↦ (p.1, (M : ℝ) * p.2) := by
    intro z i
    have hu : liftNatStream (u z) = (regAliceStream n z).map fun p ↦ (p.1, (M : ℝ) * p.2) := by
      simp only [u, regAliceStream]
      have hfm : ∀ L : List (Fin n),
          liftNatStream (L.flatMap fun k ↦ List.replicate n (alicePos k, mkNat (z k))) =
          (L.flatMap fun k ↦ List.replicate n (alicePos k, if z k then (1 : ℝ) else 0)).map
            fun p ↦ (p.1, (M : ℝ) * p.2) := by
        intro L
        induction L with
        | nil => simp
        | cons k ks ih =>
          rw [List.flatMap_cons, List.flatMap_cons, liftNatStream_append, List.map_append, ih]
          congr 1
          have hrep : ∀ c : ℕ,
              liftNatStream (List.replicate c (alicePos k, mkNat (z k))) =
              (List.replicate c (alicePos k, if z k then (1 : ℝ) else 0)).map
                fun p ↦ (p.1, (M : ℝ) * p.2) := by
            intro c
            induction c with
            | zero => simp
            | succ c ihc =>
              rw [List.replicate_succ, List.replicate_succ, liftNatStream_cons, List.map_cons, ihc]
              cases z k <;> simp [mkNat]
          exact hrep n
      exact hfm (List.finRange n)
    have hv : liftNatStream (v i) = (regBobStream n i).map fun p ↦ (p.1, (M : ℝ) * p.2) := by
      simp only [v, regBobStream, liftNatStream_append, List.map_append]
      congr 1
      · have hrep : ∀ c : ℕ,
            liftNatStream (List.replicate c (bobLeftPos i, mkNat false)) =
            (List.replicate c (bobLeftPos i, (0 : ℝ))).map fun p ↦ (p.1, (M : ℝ) * p.2) := by
          intro c
          induction c with
          | zero => simp
          | succ c ihc =>
            rw [List.replicate_succ, List.replicate_succ, liftNatStream_cons, List.map_cons, ihc]
            simp [mkNat]
        exact hrep _
      · have hrep : ∀ c : ℕ,
            liftNatStream (List.replicate c (bobRightPos i, mkNat true)) =
            (List.replicate c (bobRightPos i, (1 : ℝ))).map fun p ↦ (p.1, (M : ℝ) * p.2) := by
          intro c
          induction c with
          | zero => simp
          | succ c ihc =>
            rw [List.replicate_succ, List.replicate_succ, liftNatStream_cons, List.map_cons, ihc]
            simp [mkNat]
        exact hrep _
    rw [liftNatStream_append, hu, hv, regFullStream, List.map_append]
  have hlen : ∀ z i, (u z ++ v i).length ≤ 201 * n ^ 2 := by
    intro z i
    have h := congrArg List.length (hscale_stream z i)
    rw [liftNatStream_length, List.length_map, regFullStream_length] at h
    omega
  have hn_le : n ≤ 15 * s := by
    refine streaming_space_lower_bound_of_index_reduction hsp hsol u v
      (fun i jHat ↦ decide (jHat = jMinus i)) hlen fun z i jHat hR ↦ ?_
    rw [hscale_stream z i, regressionLoss_scale, regressionOpt_scale] at hR
    have hM2 : 0 < (M : ℝ) ^ 2 := sq_pos_of_pos hMpos
    have happrox : regressionLoss (regFullStream n z i) jHat ≤
        regressionOpt (regFullStream n z i) + ε' := by
      have hmul : (M : ℝ) ^ 2 * regressionLoss (regFullStream n z i) jHat ≤
          (M : ℝ) ^ 2 * (regressionOpt (regFullStream n z i) + ε') := by
        have hε_eq : (M : ℝ) ^ 2 * ε' = ε := by simp only [ε']; field_simp [hM2.ne']
        linarith
      exact le_of_mul_le_mul_left hmul hM2
    exact reg_decode_of_approx hε'0 hε' hn_eq z i jHat happrox
  refine ⟨hn_le, ?_⟩
  have hinv_ge : (1 : ℝ) ≤ 1 / (1000 * ε') := by
    rw [one_le_div (by positivity)]; linarith
  have hhalf := floor_ge_half_of_one_le hinv_ge
  rw [← hn_eq] at hhalf
  have hn_leR : (n : ℝ) ≤ 15 * (s : ℝ) := by exact_mod_cast hn_le
  have hsimp : (1 / (1000 * ε')) / 2 = (M : ℝ) ^ 2 / (2000 * ε) := by
    simp only [ε']; field_simp [hε0.ne', hMpos.ne']; ring
  rw [hsimp] at hhalf
  have hdiv : ((M : ℝ) ^ 2 / (2000 * ε)) / 15 = (M : ℝ) ^ 2 / (30000 * ε) := by ring
  linarith

/-- **Theorem `thm:lb-regression` (discrete `{0, …, M}` labels, `arXiv:2604.20394`, Section 3.1)**:
For `1 ≤ M` and `0 < ε ≤ M² / 1000`, any one-pass randomized streaming algorithm over
`Fin N × Fin (M + 1)` with `N = 2n + 1`, `n = ⌊M² / (1000 ε)⌋`, `m = 201 n²` using `s` bits of
memory and outputting `ĵ` with `L(ĵ) ≤ OPT + ε` with probability at least `2 / 3` satisfies
`n ≤ 15 * s` and `M² / (30000 * ε) ≤ s`. -/
theorem lb_regression_nat {σ : Type*} {M s : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hε : ε ≤ (M : ℝ) ^ 2 / 1000)
    (μ : Randomized σ (Fin (2 * Nat.floor (1 / (1000 * (ε / (M : ℝ) ^ 2))) + 1) × Fin (M + 1))
      (Fin (2 * Nat.floor (1 / (1000 * (ε / (M : ℝ) ^ 2))) + 2)))
    (hsp : μ.SpaceLE (201 * Nat.floor (1 / (1000 * (ε / (M : ℝ) ^ 2))) ^ 2) s)
    (hsol : μ.Solves (1 / 3)
      (fun t jHat ↦ regressionLoss (liftNatStream t) jHat ≤ regressionOpt (liftNatStream t) + ε)
      (201 * Nat.floor (1 / (1000 * (ε / (M : ℝ) ^ 2))) ^ 2)) :
    Nat.floor (1 / (1000 * (ε / (M : ℝ) ^ 2))) ≤ 15 * s ∧
      (M : ℝ) ^ 2 / (30000 * ε) ≤ (s : ℝ) :=
  lb_regression_nat_aux hM hε0 hε rfl μ hsp hsol

/-! ### Section 3.2: Lower Bound for Classification under Misclassification Loss -/

/-- Alice's classification prefix: `n` copies of `(2k + 1, +1 if z_k else -1)` for each `k`. -/
def clsAliceStream (n : ℕ) (z : BitString n) : List (Fin (2 * n + 1) × ℤˣ) :=
  (List.finRange n).flatMap fun k ↦ List.replicate n (alicePos k, if z k then (1 : ℤˣ) else -1)

/-- Bob's classification suffix: `4 n²` copies of `(2i, -1)` and `4 n²` copies of `(2i + 2, +1)`. -/
def clsBobStream (n : ℕ) (i : Fin n) : List (Fin (2 * n + 1) × ℤˣ) :=
  List.replicate (4 * n ^ 2) (bobLeftPos i, (-1 : ℤˣ)) ++
    List.replicate (4 * n ^ 2) (bobRightPos i, (1 : ℤˣ))

/-- Full classification reduction stream `S = S_A(z) ++ S_B(i)` of length `9 n²`. -/
def clsFullStream (n : ℕ) (z : BitString n) (i : Fin n) : List (Fin (2 * n + 1) × ℤˣ) :=
  clsAliceStream n z ++ clsBobStream n i

theorem clsAliceStream_length (n : ℕ) (z : BitString n) :
    (clsAliceStream n z).length = n ^ 2 := by
  simp [clsAliceStream, List.length_flatMap, List.map_const', sq]

theorem clsBobStream_length (n : ℕ) (i : Fin n) :
    (clsBobStream n i).length = 8 * n ^ 2 := by
  simp [clsBobStream]
  omega

theorem clsFullStream_length (n : ℕ) (z : BitString n) (i : Fin n) :
    (clsFullStream n z i).length = 9 * n ^ 2 := by
  rw [clsFullStream, List.length_append, clsAliceStream_length, clsBobStream_length]
  omega

/-- Exact count of `+1` and `-1` labels in the single block `x = 2i + 1` of `clsFullStream`. -/
private theorem clsFullStream_middle_counts (n : ℕ) (z : BitString n) (i : Fin n) :
    posCount (clsFullStream n z i) (2 * i.val + 1) (2 * i.val + 2) = (if z i then n else 0) ∧
    negCount (clsFullStream n z i) (2 * i.val + 1) (2 * i.val + 2) = (if z i then 0 else n) := by
  have hne1 : (1 : ℤˣ) ≠ -1 := by decide
  have hpos_alice : ∀ (L : List (Fin n)), L.Nodup →
      posCount (L.flatMap fun k ↦ List.replicate n (alicePos k, if z k then (1 : ℤˣ) else -1))
        (2 * i.val + 1) (2 * i.val + 2) = if i ∈ L then (if z i then n else 0) else 0 := by
    intro L hnod
    induction L with
    | nil => simp
    | cons k ks ih =>
      rw [List.nodup_cons] at hnod
      rw [List.flatMap_cons, posCount_append, posCount_replicate, ih hnod.2]
      by_cases hki : k = i
      · subst hki
        rw [ite_eq_right hnod.1, ite_eq_left List.mem_cons_self, Nat.add_zero]
        cases z k <;> simp [alicePos, hne1.symm]
      · have hne : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
        have hcond : ¬(2 * i.val + 1 ≤ (alicePos k).val ∧ (alicePos k).val < 2 * i.val + 2 ∧
            (if z k then (1 : ℤˣ) else -1) = 1) := by
          simp only [alicePos]; omega
        rw [ite_eq_right hcond, Nat.zero_add]
        have hmem : (i ∈ k :: ks) ↔ i ∈ ks := by simp [Ne.symm hki]
        simp only [hmem]
  have hneg_alice : ∀ (L : List (Fin n)), L.Nodup →
      negCount (L.flatMap fun k ↦ List.replicate n (alicePos k, if z k then (1 : ℤˣ) else -1))
        (2 * i.val + 1) (2 * i.val + 2) = if i ∈ L then (if z i then 0 else n) else 0 := by
    intro L hnod
    induction L with
    | nil => simp
    | cons k ks ih =>
      rw [List.nodup_cons] at hnod
      rw [List.flatMap_cons, negCount_append, negCount_replicate, ih hnod.2]
      by_cases hki : k = i
      · subst hki
        rw [ite_eq_right hnod.1, ite_eq_left List.mem_cons_self, Nat.add_zero]
        cases z k <;> simp [alicePos, hne1]
      · have hne : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
        have hcond : ¬(2 * i.val + 1 ≤ (alicePos k).val ∧ (alicePos k).val < 2 * i.val + 2 ∧
            (if z k then (1 : ℤˣ) else -1) = -1) := by
          simp only [alicePos]; omega
        rw [ite_eq_right hcond, Nat.zero_add]
        have hmem : (i ∈ k :: ks) ↔ i ∈ ks := by simp [Ne.symm hki]
        simp only [hmem]
  have hpA := hpos_alice (List.finRange n) (List.nodup_finRange n)
  have hnA := hneg_alice (List.finRange n) (List.nodup_finRange n)
  rw [ite_eq_left (List.mem_finRange i)] at hpA hnA
  have hBobL : ¬(2 * i.val + 1 ≤ (bobLeftPos i).val ∧ (bobLeftPos i).val < 2 * i.val + 2) := by
    simp only [bobLeftPos]; omega
  have hBobR : ¬(2 * i.val + 1 ≤ (bobRightPos i).val ∧ (bobRightPos i).val < 2 * i.val + 2) := by
    simp only [bobRightPos]; omega
  constructor
  · rw [clsFullStream, clsBobStream, posCount_append, posCount_append, posCount_replicate,
      posCount_replicate, clsAliceStream, hpA]
    have hc1 : ¬(2 * i.val + 1 ≤ (bobLeftPos i).val ∧ (bobLeftPos i).val < 2 * i.val + 2 ∧
        (-1 : ℤˣ) = 1) := fun h ↦ hBobL ⟨h.1, h.2.1⟩
    have hc2 : ¬(2 * i.val + 1 ≤ (bobRightPos i).val ∧ (bobRightPos i).val < 2 * i.val + 2 ∧
        (1 : ℤˣ) = 1) := fun h ↦ hBobR ⟨h.1, h.2.1⟩
    rw [ite_eq_right hc1, ite_eq_right hc2]
    omega
  · rw [clsFullStream, clsBobStream, negCount_append, negCount_append, negCount_replicate,
      negCount_replicate, clsAliceStream, hnA]
    have hc1 : ¬(2 * i.val + 1 ≤ (bobLeftPos i).val ∧ (bobLeftPos i).val < 2 * i.val + 2 ∧
        (-1 : ℤˣ) = -1) := fun h ↦ hBobL ⟨h.1, h.2.1⟩
    have hc2 : ¬(2 * i.val + 1 ≤ (bobRightPos i).val ∧ (bobRightPos i).val < 2 * i.val + 2 ∧
        (1 : ℤˣ) = -1) := fun h ↦ hBobR ⟨h.1, h.2.1⟩
    rw [ite_eq_right hc1, ite_eq_right hc2]
    omega

/-- **Claim `claim:far-splits-classification` (`arXiv:2604.20394`, Section 3.2)**:
For every `j ∉ {j⁻, j⁺}`, `L_mis(j) ≥ 4 / 9`. -/
theorem cls_far_splits_ge {n : ℕ} (hn : 1 ≤ n) (z : BitString n) (i : Fin n)
    {j : Fin (2 * n + 2)} (hjm : j ≠ jMinus i) (hjp : j ≠ jPlus i) :
    (4 : ℝ) / 9 ≤ misclassLoss (clsFullStream n z i) j := by
  have hne1 : j.val ≠ 2 * i.val + 1 := fun h ↦ hjm (Fin.ext h)
  have hne2 : j.val ≠ 2 * i.val + 2 := fun h ↦ hjp (Fin.ext h)
  have hge_nat : 4 * n ^ 2 ≤
      min (negCount (clsFullStream n z i) 0 j.val) (posCount (clsFullStream n z i) 0 j.val) +
      min (negCount (clsFullStream n z i) j.val (2 * n + 1))
        (posCount (clsFullStream n z i) j.val (2 * n + 1)) := by
    by_cases hle : j.val ≤ 2 * i.val
    · have hneg : 4 * n ^ 2 ≤ negCount (clsFullStream n z i) j.val (2 * n + 1) := by
        rw [clsFullStream, clsBobStream, negCount_append, negCount_append, negCount_replicate]
        have hc : j.val ≤ (bobLeftPos i).val ∧ (bobLeftPos i).val < 2 * n + 1 ∧
            (-1 : ℤˣ) = -1 := ⟨by simp only [bobLeftPos]; omega,
              by simp only [bobLeftPos]; omega, rfl⟩
        rw [ite_eq_left hc]; omega
      have hpos : 4 * n ^ 2 ≤ posCount (clsFullStream n z i) j.val (2 * n + 1) := by
        rw [clsFullStream, clsBobStream, posCount_append, posCount_append, posCount_replicate,
          posCount_replicate]
        have hc : j.val ≤ (bobRightPos i).val ∧ (bobRightPos i).val < 2 * n + 1 ∧
            (1 : ℤˣ) = 1 := ⟨by simp only [bobRightPos]; omega,
              by simp only [bobRightPos]; omega, rfl⟩
        rw [ite_eq_left hc]; omega
      have hmin : 4 * n ^ 2 ≤ min (negCount (clsFullStream n z i) j.val (2 * n + 1))
          (posCount (clsFullStream n z i) j.val (2 * n + 1)) := le_min hneg hpos
      omega
    · have hge3 : 2 * i.val + 3 ≤ j.val := by omega
      have hneg : 4 * n ^ 2 ≤ negCount (clsFullStream n z i) 0 j.val := by
        rw [clsFullStream, clsBobStream, negCount_append, negCount_append, negCount_replicate]
        have hc : 0 ≤ (bobLeftPos i).val ∧ (bobLeftPos i).val < j.val ∧
            (-1 : ℤˣ) = -1 := ⟨Nat.zero_le _, by simp only [bobLeftPos]; omega, rfl⟩
        rw [ite_eq_left hc]; omega
      have hpos : 4 * n ^ 2 ≤ posCount (clsFullStream n z i) 0 j.val := by
        rw [clsFullStream, clsBobStream, posCount_append, posCount_append, posCount_replicate,
          posCount_replicate]
        have hc : 0 ≤ (bobRightPos i).val ∧ (bobRightPos i).val < j.val ∧
            (1 : ℤˣ) = 1 := ⟨Nat.zero_le _, by simp only [bobRightPos]; omega, rfl⟩
        rw [ite_eq_left hc]; omega
      have hmin : 4 * n ^ 2 ≤ min (negCount (clsFullStream n z i) 0 j.val)
          (posCount (clsFullStream n z i) 0 j.val) := le_min hneg hpos
      omega
  rw [misclassLoss_eq, clsFullStream_length]
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hgeR : (4 * (n : ℝ) ^ 2) ≤
      ((min (negCount (clsFullStream n z i) 0 j.val) (posCount (clsFullStream n z i) 0 j.val) +
        min (negCount (clsFullStream n z i) j.val (2 * n + 1))
          (posCount (clsFullStream n z i) j.val (2 * n + 1)) : ℕ) : ℝ) := by
    exact_mod_cast hge_nat
  rw [le_div_iff₀ (by positivity)]
  have h9 : ((9 * n ^ 2 : ℕ) : ℝ) = 9 * (n : ℝ) ^ 2 := by push_cast; ring
  rw [h9]
  linarith

/-- **Claim `claim:middle-splits-classification` (`arXiv:2604.20394`, Section 3.2)**:
For `j ∈ {j⁻, j⁺}`, the left majority is `-1` (`posCount < negCount`), the right majority is `+1`
(`negCount < posCount`), `L_mis(j) ≤ 1 / 9`, and `OPT_mis = min {L_mis(j⁻), L_mis(j⁺)}`. -/
theorem cls_middle_splits_le {n : ℕ} (hn : 1 ≤ n) (z : BitString n) (i : Fin n)
    {j : Fin (2 * n + 2)} (hj : j = jMinus i ∨ j = jPlus i) :
    posCount (clsFullStream n z i) 0 j.val < negCount (clsFullStream n z i) 0 j.val ∧
    negCount (clsFullStream n z i) j.val (2 * n + 1) <
      posCount (clsFullStream n z i) j.val (2 * n + 1) ∧
    misclassLoss (clsFullStream n z i) j ≤ (1 : ℝ) / 9 := by
  have hj_bounds : 2 * i.val + 1 ≤ j.val ∧ j.val ≤ 2 * i.val + 2 := by
    rcases hj with rfl | rfl
    · simp [jMinus]
    · simp [jPlus]
  have hne1 : (1 : ℤˣ) ≠ -1 := by decide
  have hL_pos_eq : posCount (clsFullStream n z i) 0 j.val =
      posCount (clsAliceStream n z) 0 j.val := by
    rw [clsFullStream, clsBobStream, posCount_append, posCount_append, posCount_replicate,
      posCount_replicate]
    have h1 : ¬(0 ≤ (bobLeftPos i).val ∧ (bobLeftPos i).val < j.val ∧ (-1 : ℤˣ) = 1) :=
      fun h ↦ hne1.symm h.2.2
    have h2 : ¬(0 ≤ (bobRightPos i).val ∧ (bobRightPos i).val < j.val ∧ (1 : ℤˣ) = 1) := by
      simp only [bobRightPos]; omega
    rw [ite_eq_right h1, ite_eq_right h2]; omega
  have hL_neg_eq : negCount (clsFullStream n z i) 0 j.val =
      negCount (clsAliceStream n z) 0 j.val + 4 * n ^ 2 := by
    rw [clsFullStream, clsBobStream, negCount_append, negCount_append, negCount_replicate,
      negCount_replicate]
    have h1 : 0 ≤ (bobLeftPos i).val ∧ (bobLeftPos i).val < j.val ∧ (-1 : ℤˣ) = -1 :=
      ⟨Nat.zero_le _, by simp only [bobLeftPos]; omega, rfl⟩
    have h2 : ¬(0 ≤ (bobRightPos i).val ∧ (bobRightPos i).val < j.val ∧ (1 : ℤˣ) = -1) :=
      fun h ↦ hne1 h.2.2
    rw [ite_eq_left h1, ite_eq_right h2]; omega
  have hR_neg_eq : negCount (clsFullStream n z i) j.val (2 * n + 1) =
      negCount (clsAliceStream n z) j.val (2 * n + 1) := by
    rw [clsFullStream, clsBobStream, negCount_append, negCount_append, negCount_replicate,
      negCount_replicate]
    have h1 : ¬(j.val ≤ (bobLeftPos i).val ∧ (bobLeftPos i).val < 2 * n + 1 ∧ (-1 : ℤˣ) = -1) := by
      simp only [bobLeftPos]; omega
    have h2 : ¬(j.val ≤ (bobRightPos i).val ∧ (bobRightPos i).val < 2 * n + 1 ∧
        (1 : ℤˣ) = -1) := fun h ↦ hne1 h.2.2
    rw [ite_eq_right h1, ite_eq_right h2]; omega
  have hR_pos_eq : posCount (clsFullStream n z i) j.val (2 * n + 1) =
      posCount (clsAliceStream n z) j.val (2 * n + 1) + 4 * n ^ 2 := by
    rw [clsFullStream, clsBobStream, posCount_append, posCount_append, posCount_replicate,
      posCount_replicate]
    have h1 : ¬(j.val ≤ (bobLeftPos i).val ∧ (bobLeftPos i).val < 2 * n + 1 ∧ (-1 : ℤˣ) = 1) :=
      fun h ↦ hne1.symm h.2.2
    have h2 : j.val ≤ (bobRightPos i).val ∧ (bobRightPos i).val < 2 * n + 1 ∧ (1 : ℤˣ) = 1 :=
      ⟨by simp only [bobRightPos]; omega, by simp only [bobRightPos]; omega, rfl⟩
    rw [ite_eq_right h1, ite_eq_left h2]; omega
  have hn2_pos : 0 < n ^ 2 := by positivity
  have hAL_le : posCount (clsAliceStream n z) 0 j.val ≤ n ^ 2 := by
    rw [← clsAliceStream_length n z]; exact posCount_le_length _ _ _
  have hAR_le : negCount (clsAliceStream n z) j.val (2 * n + 1) ≤ n ^ 2 := by
    rw [← clsAliceStream_length n z]; exact negCount_le_length _ _ _
  have hLmaj : posCount (clsFullStream n z i) 0 j.val <
      negCount (clsFullStream n z i) 0 j.val := by omega
  have hRmaj : negCount (clsFullStream n z i) j.val (2 * n + 1) <
      posCount (clsFullStream n z i) j.val (2 * n + 1) := by omega
  refine ⟨hLmaj, hRmaj, ?_⟩
  have hsum_le : posCount (clsAliceStream n z) 0 j.val +
      negCount (clsAliceStream n z) j.val (2 * n + 1) ≤ n ^ 2 := by
    have hjN : j.val ≤ 2 * n + 1 := Nat.le_of_lt_succ j.isLt
    have hp := posCount_split (clsAliceStream n z) (Nat.zero_le j.val) hjN
    have hn' := negCount_split (clsAliceStream n z) (Nat.zero_le j.val) hjN
    have htot := posCount_add_negCount_le_length (clsAliceStream n z) 0 (2 * n + 1)
    rw [clsAliceStream_length] at htot
    omega
  rw [misclassLoss_eq, clsFullStream_length, min_eq_right hLmaj.le, min_eq_left hRmaj.le,
    hL_pos_eq, hR_neg_eq]
  have hsumR : ((posCount (clsAliceStream n z) 0 j.val +
      negCount (clsAliceStream n z) j.val (2 * n + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast hsum_le
  have hnR : (0 : ℝ) < (n : ℝ) ^ 2 := by exact_mod_cast hn2_pos
  rw [div_le_iff₀ (by positivity)]
  have h9 : ((9 * n ^ 2 : ℕ) : ℝ) = 9 * (n : ℝ) ^ 2 := by push_cast; ring
  rw [h9]
  linarith

theorem cls_opt_eq_min_middle {n : ℕ} (hn : 1 ≤ n) (z : BitString n) (i : Fin n) :
    misclassOpt (clsFullStream n z i) =
      min (misclassLoss (clsFullStream n z i) (jMinus i))
        (misclassLoss (clsFullStream n z i) (jPlus i)) := by
  apply le_antisymm
  · exact le_min (misclassOpt_le _ _) (misclassOpt_le _ _)
  · obtain ⟨jStar, hjStar⟩ := exists_misclassOpt_split (clsFullStream n z i)
    rw [← hjStar]
    by_cases hjm : jStar = jMinus i
    · rw [hjm]; exact min_le_left _ _
    · by_cases hjp : jStar = jPlus i
      · rw [hjp]; exact min_le_right _ _
      · have hfar := cls_far_splits_ge hn z i hjm hjp
        have hmid := (cls_middle_splits_le hn z i (Or.inl rfl)).2.2
        exact (min_le_left _ _).trans (by linarith)

/-- **Claim `claim:gap-classification` (`arXiv:2604.20394`, Section 3.2)**:
- If `z i = true`, then `L_mis(j⁺) = L_mis(j⁻) + 1 / (9 n)`.
- If `z i = false`, then `L_mis(j⁻) = L_mis(j⁺) + 1 / (9 n)`. -/
theorem cls_gap_and_reveal {n : ℕ} (hn : 1 ≤ n) (z : BitString n) (i : Fin n) :
    (z i = true →
      misclassLoss (clsFullStream n z i) (jPlus i) =
        misclassLoss (clsFullStream n z i) (jMinus i) + (1 : ℝ) / (9 * (n : ℝ))) ∧
    (z i = false →
      misclassLoss (clsFullStream n z i) (jMinus i) =
        misclassLoss (clsFullStream n z i) (jPlus i) + (1 : ℝ) / (9 * (n : ℝ))) := by
  have ⟨hLm_L, hLm_R, _⟩ := cls_middle_splits_le hn z i (Or.inl rfl)
  have ⟨hLp_L, hLp_R, _⟩ := cls_middle_splits_le hn z i (Or.inr rfl)
  have hloss_m : misclassLoss (clsFullStream n z i) (jMinus i) =
      ((posCount (clsFullStream n z i) 0 (2 * i.val + 1) +
        negCount (clsFullStream n z i) (2 * i.val + 1) (2 * n + 1) : ℕ) : ℝ) /
        (9 * (n : ℝ) ^ 2) := by
    rw [misclassLoss_eq, min_eq_right hLm_L.le, min_eq_left hLm_R.le, clsFullStream_length]
    simp only [jMinus, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hloss_p : misclassLoss (clsFullStream n z i) (jPlus i) =
      ((posCount (clsFullStream n z i) 0 (2 * i.val + 2) +
        negCount (clsFullStream n z i) (2 * i.val + 2) (2 * n + 1) : ℕ) : ℝ) /
        (9 * (n : ℝ) ^ 2) := by
    rw [misclassLoss_eq, min_eq_right hLp_L.le, min_eq_left hLp_R.le, clsFullStream_length]
    simp only [jPlus, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hp_split := posCount_split (clsFullStream n z i) (Nat.zero_le (2 * i.val + 1))
    (by omega : 2 * i.val + 1 ≤ 2 * i.val + 2)
  have hn_split := negCount_split (clsFullStream n z i)
    (by omega : 2 * i.val + 1 ≤ 2 * i.val + 2) (by omega : 2 * i.val + 2 ≤ 2 * n + 1)
  have ⟨hmid_p, hmid_n⟩ := clsFullStream_middle_counts n z i
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro hzt
    simp only [hzt, ↓reduceIte] at hmid_p hmid_n
    rw [hloss_p, hloss_m, hp_split, hn_split, hmid_p, hmid_n]
    push_cast
    field_simp [hn_pos.ne']
    ring
  · intro hzf
    simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hmid_p hmid_n
    rw [hloss_m, hloss_p, hp_split, hn_split, hmid_p, hmid_n]
    push_cast
    field_simp [hn_pos.ne']
    ring

private theorem lb_misclassification_aux {σ : Type*} {n s : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < 1 / 1000) (hn_eq : n = Nat.floor (1 / (100 * ε)))
    (μ : Randomized σ (Fin (2 * n + 1) × ℤˣ) (Fin (2 * n + 2)))
    (hsp : μ.SpaceLE (9 * n ^ 2) s)
    (hsol : μ.Solves (1 / 3)
      (fun t jHat ↦ misclassLoss t jHat ≤ misclassOpt t + ε) (9 * n ^ 2)) :
    n ≤ 15 * s ∧ 1 / (3000 * ε) ≤ (s : ℝ) := by
  have hinv_ge : (1 : ℝ) ≤ 1 / (100 * ε) := by
    rw [one_le_div (by positivity)]; linarith
  have hn : 1 ≤ n := by
    rw [hn_eq]; exact Nat.le_floor (by norm_cast : ((1 : ℕ) : ℝ) ≤ 1 / (100 * ε))
  have hn_le_inv : (n : ℝ) ≤ 1 / (100 * ε) := by
    rw [hn_eq]; exact Nat.floor_le (by positivity)
  have hgap_gt : ε < (1 : ℝ) / (9 * (n : ℝ)) := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [lt_div_iff₀ (by positivity)]
    have hmul : 100 * ε * (n : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hn_le_inv (by positivity : (0 : ℝ) ≤ 100 * ε)
      rwa [mul_one_div_cancel (by positivity)] at this
    linarith
  have hn_le : n ≤ 15 * s := by
    refine streaming_space_lower_bound_of_index_reduction hsp hsol
      (clsAliceStream n) (clsBobStream n) (fun i jHat ↦ decide (jHat = jMinus i))
      (fun z i ↦ by rw [show clsAliceStream n z ++ clsBobStream n i = clsFullStream n z i from rfl,
        clsFullStream_length])
      fun z i jHat hR ↦ ?_
    change misclassLoss (clsFullStream n z i) jHat ≤ misclassOpt (clsFullStream n z i) + ε at hR
    have hopt := cls_opt_eq_min_middle hn z i
    have hmid_le : misclassOpt (clsFullStream n z i) ≤ (1 : ℝ) / 9 := by
      rw [hopt]
      exact (min_le_left _ _).trans (cls_middle_splits_le hn z i (Or.inl rfl)).2.2
    have hjHat_mid : jHat = jMinus i ∨ jHat = jPlus i := by
      by_contra hnot
      push Not at hnot
      have hfar := cls_far_splits_ge hn z i hnot.1 hnot.2
      linarith
    have ⟨hgt, hgf⟩ := cls_gap_and_reveal hn z i
    have hne_mp : jPlus i ≠ jMinus i := fun h ↦ by
      have hv := congrArg Fin.val h
      simp only [jPlus, jMinus] at hv
      omega
    cases hzi : z i
    · have hg := hgf hzi
      have hopt_eq : misclassOpt (clsFullStream n z i) =
          misclassLoss (clsFullStream n z i) (jPlus i) := by
        rw [hopt, min_eq_right (by linarith)]
      rcases hjHat_mid with rfl | rfl
      · linarith
      · simp [hne_mp]
    · have hg := hgt hzi
      have hopt_eq : misclassOpt (clsFullStream n z i) =
          misclassLoss (clsFullStream n z i) (jMinus i) := by
        rw [hopt, min_eq_left (by linarith)]
      rcases hjHat_mid with rfl | rfl
      · simp
      · linarith
  refine ⟨hn_le, ?_⟩
  have hhalf := floor_ge_half_of_one_le hinv_ge
  rw [← hn_eq] at hhalf
  have hn_leR : (n : ℝ) ≤ 15 * (s : ℝ) := by exact_mod_cast hn_le
  have hsimp : (1 / (100 * ε)) / 2 = 1 / (200 * ε) := by field_simp [hε0.ne']; ring
  rw [hsimp] at hhalf
  have hdiv : (1 / (200 * ε)) / 15 = 1 / (3000 * ε) := by ring
  linarith

/-- **Theorem `thm:lb-misclassification` (`arXiv:2604.20394`, Section 3.2)**:
For `0 < ε < 10⁻³`, with `n = ⌊1 / (100 ε)⌋`, `N = 2n + 1`, and `m = 9 n²`, any one-pass
randomized streaming algorithm over `Fin N × ℤˣ` using `s` bits of memory that outputs a split
`ĵ` with `L_mis(ĵ) ≤ OPT_mis + ε` with probability at least `2 / 3` satisfies `n ≤ 15 * s` and
`1 / (3000 * ε) ≤ s` (`Ω(1 / ε)` bits). -/
theorem lb_misclassification {σ : Type*} {ε : ℝ} {s : ℕ}
    (hε0 : 0 < ε) (hε : ε < 1 / 1000)
    (μ : Randomized σ (Fin (2 * Nat.floor (1 / (100 * ε)) + 1) × ℤˣ)
      (Fin (2 * Nat.floor (1 / (100 * ε)) + 2)))
    (hsp : μ.SpaceLE (9 * Nat.floor (1 / (100 * ε)) ^ 2) s)
    (hsol : μ.Solves (1 / 3)
      (fun t jHat ↦ misclassLoss t jHat ≤ misclassOpt t + ε)
      (9 * Nat.floor (1 / (100 * ε)) ^ 2)) :
    Nat.floor (1 / (100 * ε)) ≤ 15 * s ∧ 1 / (3000 * ε) ≤ (s : ℝ) :=
  lb_misclassification_aux hε0 hε rfl μ hsp hsol

/-! ### Section 3.3: Lower Bound for Classification under Gini Impurity (`thm:lb-gini`) -/

private theorem lb_gini_aux {σ : Type*} {n s : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < 1 / 1000) (hn_eq : n = Nat.floor (1 / (500 * ε)))
    (μ : Randomized σ (Fin (2 * n + 1) × ℤˣ) (Fin (2 * n + 2)))
    (hsp : μ.SpaceLE (201 * n ^ 2) s)
    (hsol : μ.Solves (1 / 3)
      (fun t jHat ↦ giniLoss t jHat ≤ giniOpt t + ε) (201 * n ^ 2)) :
    n ≤ 15 * s ∧ 1 / (15000 * ε) ≤ (s : ℝ) := by
  have hEq : 1 / (1000 * ((ε / 2) / ((1 : ℕ) : ℝ) ^ 2)) = 1 / (500 * ε) := by
    norm_num; ring
  have hε2_0 : 0 < ε / 2 := half_pos hε0
  have hε2_le : ε / 2 ≤ ((1 : ℕ) : ℝ) ^ 2 / 1000 := by norm_num; linarith
  let g : Fin (2 * n + 1) × Fin 2 → Fin (2 * n + 1) × ℤˣ := fun p ↦
    (p.1, if p.2.val = 1 then (1 : ℤˣ) else -1)
  have hre_g : ∀ t : List (Fin (2 * n + 1) × Fin 2), reencodeStream (t.map g) = t := by
    intro t
    rw [reencodeStream_eq_map, List.map_map]
    refine List.map_id'' ?_ t
    rintro ⟨x, y⟩
    simp only [Function.comp_def, g]
    have hy : y.val = 0 ∨ y.val = 1 := by omega
    rcases hy with h0 | h1
    · simp only [h0, show ¬((0 : ℕ) = 1) by omega, ↓reduceIte, reencodeLabel_neg_one]
      exact Prod.ext rfl (Fin.ext h0.symm)
    · simp only [h1, ↓reduceIte, reencodeLabel_one]
      exact Prod.ext rfl (Fin.ext h1.symm)
  let μ' : Randomized σ (Fin (2 * n + 1) × Fin 2) (Fin (2 * n + 2)) :=
    μ.map fun A ↦ A.reduce [] g id
  have hsp' : μ'.SpaceLE (201 * n ^ 2) s :=
    Randomized.SpaceLE.map_reduce [] (by simpa using hsp) g id
  have hsol' : μ'.Solves (1 / 3)
      (fun t jHat ↦
        regressionLoss (liftNatStream t) jHat ≤ regressionOpt (liftNatStream t) + ε / 2)
      (201 * n ^ 2) := by
    intro t ht
    have hred := Randomized.errorProb_map_reduce_le μ [] g id
      (R := fun u jHat ↦ giniLoss u jHat ≤ giniOpt u + ε)
      (R' := fun u jHat ↦
        regressionLoss (liftNatStream u) jHat ≤ regressionOpt (liftNatStream u) + ε / 2) t ?_
    · exact hred.trans (hsol ([] ++ t.map g) (by simpa using ht))
    · intro jHat hj
      rw [List.nil_append, giniLoss_eq_two_mul_regressionLoss,
        giniOpt_eq_two_mul_regressionOpt, hre_g t] at hj
      dsimp only [id]
      linarith
  have ⟨h1, h2⟩ := lb_regression_nat_aux (M := 1) (ε := ε / 2) le_rfl hε2_0 hε2_le
    (by rw [hn_eq, hEq]) μ' hsp' hsol'
  refine ⟨h1, ?_⟩
  have hconst : ((1 : ℕ) : ℝ) ^ 2 / (30000 * (ε / 2)) = 1 / (15000 * ε) := by
    field_simp [hε0.ne']; ring
  rwa [hconst] at h2

/-- **Theorem `thm:lb-gini` (`arXiv:2604.20394`, Section 3.3)**:
For `0 < ε < 10⁻³`, with `n = ⌊1 / (500 ε)⌋`, `N = 2n + 1`, and `m = 201 n²`, any one-pass
randomized streaming algorithm over `Fin N × ℤˣ` using `s` bits of memory that outputs a split
`ĵ` with `L_Gini(ĵ) ≤ OPT_Gini + ε` with probability at least `2 / 3` satisfies `n ≤ 15 * s` and
`1 / (15000 * ε) ≤ s` (`Ω(1 / ε)` bits), via the `L_Gini = 2 L_MSE` reduction to
`lb_regression_nat` with `M = 1` and `ε / 2`. -/
theorem lb_gini {σ : Type*} {ε : ℝ} {s : ℕ}
    (hε0 : 0 < ε) (hε : ε < 1 / 1000)
    (μ : Randomized σ (Fin (2 * Nat.floor (1 / (500 * ε)) + 1) × ℤˣ)
      (Fin (2 * Nat.floor (1 / (500 * ε)) + 2)))
    (hsp : μ.SpaceLE (201 * Nat.floor (1 / (500 * ε)) ^ 2) s)
    (hsol : μ.Solves (1 / 3)
      (fun t jHat ↦ giniLoss t jHat ≤ giniOpt t + ε)
      (201 * Nat.floor (1 / (500 * ε)) ^ 2)) :
    Nat.floor (1 / (500 * ε)) ≤ 15 * s ∧ 1 / (15000 * ε) ≤ (s : ℝ) :=
  lb_gini_aux hε0 hε rfl μ hsp hsol

end Papers.arxiv_2604_20394
