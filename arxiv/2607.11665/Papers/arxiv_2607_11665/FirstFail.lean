module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengyuan Yang, Charles Yuan, "The
   Time-Space Complexity of Checking Multiple Assertions in Quantum Programs", arXiv:2607.11665,
   https://arxiv.org/abs/2607.11665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2607_11665.UnitaryDimLB

import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Nat
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Complexity of the `FirstFail` Task (Appendices D, E, and Table 1)

This module formalizes:
1. **Appendix D** (`app:firstfail-alternative`, `main.tex:983-1082`):
   - Modulo-decrement permutations `decPermZero` (`V_{f=0}: (0)(1, m, m-1, ..., 2)`) and
     `decPermOne` (`V_{f=1}: (0, m, m-1, ..., 1)`).
   - Strategy `str:single-round-modulo-decrement` (`moduloDecrementRound`,
     `moduloDecrementStrategy`) with `S = ⌈log₂(n + 1)⌉ + 1`, `C = 2`, `M = ⌈log₂(n + 1)⌉`,
     correctness `moduloDecrementStrategy_solves_firstFail`, and the `n = 4`, `F = (0, 1, 0, 1)`
     step-by-step trace example (`moduloDecrement_example_n4`, `main.tex:1029-1074`).
2. **Appendix E** (`app:first-packing-proof`, `main.tex:1084-1193`):
   - Lemma `lem:first-separation` (`first_pairwise_separation`): distinct inputs induce
     `√2`-separated tuples of round input operators in operator norm.
   - Lemma `lem:volumetric-packing` (`volumetric_packing`): `N ≤ (1 + 2R / δ)^m` in any
     `m`-dimensional real normed vector space, derived from
     `Cslib.Metric.card_le_of_separated_closedBall`.
   - Lemma `lem:first-packing` (`first_packing_lb`): `2^n ≤ (1 + √2)^(2 ∑_t d_t^2)` and
     `n / (2 log₂(1 + √2)) ≤ ∑_t d_t^2`, using `Matrix.l2OpNormedAlgebraReal`.
3. **Table 1 `FirstFail` complexity characterizations** (`tab:complexity`, `main.tex:243-246`):
   - Single-round tightness `S = Θ(log n)` (`single_round_first_tightness`).
   - Disjoint multi-round tightness `S = Θ(log(1 + n / T))` (`partitionedModuloDecrement`,
     `multi_round_disjoint_first_complexity`).
   - General multi-round lower bound and tightness `S = Θ(log(1 + n / T))`
     (`multi_round_general_first_lb`, `multi_round_general_first_complexity`).
-/

public section

namespace Papers.arxiv_2607_11665

open Matrix Finset Cslib.Quantum

/-! ### Appendix D: Modulo-decrement strategy (`str:single-round-modulo-decrement`) -/

/-- Pass-branch permutation `V_{f=0}: (0)(1, m, m-1, ..., 2)` on `ℓ`-bit strings (`m + 1 ≤ 2 ^ ℓ`),
fixing `0` and all values `> m` (`main.tex:1010-1020`). -/
def decPermZero (ℓ m : ℕ) (hm : m + 1 ≤ 2 ^ ℓ) : Equiv.Perm (Fin ℓ → Bool) where
  toFun x :=
    let v := bitsToNat x
    if v = 0 then x
    else if v = 1 ∧ 1 ≤ m then natToBits ℓ m
    else if v ≤ m then natToBits ℓ (v - 1)
    else x
  invFun x :=
    let v := bitsToNat x
    if v = 0 then x
    else if v = m then natToBits ℓ 1
    else if v < m then natToBits ℓ (v + 1)
    else x
  left_inv x := by
    dsimp only
    by_cases h0 : bitsToNat x = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : bitsToNat x = 1 ∧ 1 ≤ m
      · have hm_lt : m < 2 ^ ℓ := by omega
        have hm0 : m ≠ 0 := by omega
        have hite : (if bitsToNat x = 1 ∧ 1 ≤ m then natToBits ℓ m
            else if bitsToNat x ≤ m then natToBits ℓ (bitsToNat x - 1) else x) =
            natToBits ℓ m := by simp [h1]
        rw [hite]
        simp only [bitsToNat_natToBits hm_lt, hm0, ↓reduceIte]
        rw [← h1.1, natToBits_bitsToNat]
      · simp only [h1, ↓reduceIte]
        by_cases hle : bitsToNat x ≤ m
        · have hsub_lt : bitsToNat x - 1 < 2 ^ ℓ := by omega
          have hsub_ne0 : bitsToNat x - 1 ≠ 0 := by omega
          have hsub_nem : bitsToNat x - 1 ≠ m := by omega
          have hsub_ltm : bitsToNat x - 1 < m := by omega
          simp only [hle, ↓reduceIte, bitsToNat_natToBits hsub_lt, hsub_ne0, hsub_nem, hsub_ltm]
          have hadd : bitsToNat x - 1 + 1 = bitsToNat x := by omega
          rw [hadd, natToBits_bitsToNat]
        · have hne_m : bitsToNat x ≠ m := by omega
          have hnot_lt : ¬ bitsToNat x < m := by omega
          simp [h0, hle, hne_m, hnot_lt]
  right_inv x := by
    dsimp only
    by_cases h0 : bitsToNat x = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      by_cases hxm : bitsToNat x = m
      · have h1m : 1 ≤ m := by omega
        have h1lt : 1 < 2 ^ ℓ := by omega
        have h1ne0 : (1 : ℕ) ≠ 0 := by omega
        simp only [hxm, ↓reduceIte, bitsToNat_natToBits h1lt, h1ne0, h1m, and_self]
        rw [← hxm, natToBits_bitsToNat]
      · simp only [hxm, ↓reduceIte]
        by_cases hlt : bitsToNat x < m
        · have hadd_lt : bitsToNat x + 1 < 2 ^ ℓ := by omega
          have hadd_ne0 : bitsToNat x + 1 ≠ 0 := by omega
          have hadd_ne1 : ¬ (bitsToNat x + 1 = 1 ∧ 1 ≤ m) := by omega
          have hadd_le : bitsToNat x + 1 ≤ m := by omega
          simp only [hlt, ↓reduceIte, bitsToNat_natToBits hadd_lt, hadd_ne0, hadd_ne1, hadd_le]
          have hsub : bitsToNat x + 1 - 1 = bitsToNat x := by omega
          rw [hsub, natToBits_bitsToNat]
        · have hne1 : ¬ (bitsToNat x = 1 ∧ 1 ≤ m) := by omega
          have hnot_le : ¬ bitsToNat x ≤ m := by omega
          simp [h0, hlt, hne1, hnot_le]

/-- Fail-branch permutation `V_{f=1}: (0, m, m-1, ..., 1)` on `ℓ`-bit strings (`m + 1 ≤ 2 ^ ℓ`),
fixing all values `> m` (`main.tex:1009-1020`). -/
def decPermOne (ℓ m : ℕ) (hm : m + 1 ≤ 2 ^ ℓ) : Equiv.Perm (Fin ℓ → Bool) where
  toFun x :=
    let v := bitsToNat x
    if v = 0 then natToBits ℓ m
    else if v ≤ m then natToBits ℓ (v - 1)
    else x
  invFun x :=
    let v := bitsToNat x
    if v = m then natToBits ℓ 0
    else if v < m then natToBits ℓ (v + 1)
    else x
  left_inv x := by
    dsimp only
    by_cases h0 : bitsToNat x = 0
    · have hm_lt : m < 2 ^ ℓ := by omega
      simp only [h0, ↓reduceIte, bitsToNat_natToBits hm_lt]
      rw [← h0, natToBits_bitsToNat]
    · by_cases hle : bitsToNat x ≤ m
      · have hsub_lt : bitsToNat x - 1 < 2 ^ ℓ := by omega
        have hsub_nem : bitsToNat x - 1 ≠ m := by omega
        have hsub_ltm : bitsToNat x - 1 < m := by omega
        simp only [h0, hle, ↓reduceIte, bitsToNat_natToBits hsub_lt, hsub_nem, hsub_ltm]
        have hadd : bitsToNat x - 1 + 1 = bitsToNat x := by omega
        rw [hadd, natToBits_bitsToNat]
      · have hne_m : bitsToNat x ≠ m := by omega
        have hnot_lt : ¬ bitsToNat x < m := by omega
        simp [h0, hle, hne_m, hnot_lt]
  right_inv x := by
    dsimp only
    by_cases hxm : bitsToNat x = m
    · have h0lt : 0 < 2 ^ ℓ := by omega
      simp only [hxm, ↓reduceIte, bitsToNat_natToBits h0lt]
      rw [← hxm, natToBits_bitsToNat]
    · by_cases hlt : bitsToNat x < m
      · have hadd_lt : bitsToNat x + 1 < 2 ^ ℓ := by omega
        have hadd_ne0 : bitsToNat x + 1 ≠ 0 := by omega
        have hadd_le : bitsToNat x + 1 ≤ m := by omega
        simp only [hxm, hlt, ↓reduceIte, bitsToNat_natToBits hadd_lt, hadd_ne0, hadd_le]
        have hsub : bitsToNat x + 1 - 1 = bitsToNat x := by omega
        rw [hsub, natToBits_bitsToNat]
      · have hne0 : bitsToNat x ≠ 0 := by omega
        have hnot_le : ¬ bitsToNat x ≤ m := by omega
        simp [hxm, hlt, hne0, hnot_le]

theorem decPermZero_zero {ℓ m : ℕ} (hm : m + 1 ≤ 2 ^ ℓ) :
    decPermZero ℓ m hm (natToBits ℓ 0) = natToBits ℓ 0 := by
  have h0lt : 0 < 2 ^ ℓ := by omega
  simp [decPermZero, bitsToNat_natToBits h0lt]

theorem decPermZero_of_two_le {ℓ m v : ℕ} (hm : m + 1 ≤ 2 ^ ℓ) (h2 : 2 ≤ v) (hvm : v ≤ m) :
    decPermZero ℓ m hm (natToBits ℓ v) = natToBits ℓ (v - 1) := by
  have hvlt : v < 2 ^ ℓ := by omega
  have h0 : v ≠ 0 := by omega
  have h1 : v ≠ 1 := by omega
  simp [decPermZero, bitsToNat_natToBits hvlt, h0, h1, hvm]

theorem decPermOne_zero {ℓ m : ℕ} (hm : m + 1 ≤ 2 ^ ℓ) :
    decPermOne ℓ m hm (natToBits ℓ 0) = natToBits ℓ m := by
  have h0lt : 0 < 2 ^ ℓ := by omega
  simp [decPermOne, bitsToNat_natToBits h0lt]

theorem decPermOne_of_one_le {ℓ m v : ℕ} (hm : m + 1 ≤ 2 ^ ℓ) (h1 : 1 ≤ v) (hvm : v ≤ m) :
    decPermOne ℓ m hm (natToBits ℓ v) = natToBits ℓ (v - 1) := by
  have hvlt : v < 2 ^ ℓ := by omega
  have h0 : v ≠ 0 := by omega
  simp [decPermOne, bitsToNat_natToBits hvlt, h0, hvm]

/-- Modulo-decrement instrumentation on an enabled subset `E ⊆ Fin n` with capacity `m`
(`E.card ≤ m`), using `ℓ + 1` ancillas where `ℓ = Nat.clog 2 (m + 1)`.
For `m = 0`, uses the identity permutation on `V_{f=0}` (note `decPermZero` requires `1 ≤ m` only
at `v = 1`, which we guard explicitly below via `m = 0`). -/
noncomputable def moduloDecrementBlockRound (n m : ℕ) (E : Finset (Fin n)) : Instrumentation n :=
  let ℓ := Nat.clog 2 (m + 1)
  have hm : m + 1 ≤ 2 ^ ℓ := Nat.le_pow_clog (by norm_num : 1 < 2) (m + 1)
  { ancillas := ℓ + 1
    enabled := E
    block := fun _ =>
      if hm0 : m = 0 then ctrlPermBlock 1 1
      else ctrlPermBlock (decPermZero ℓ m hm) (decPermOne ℓ m hm)
    measured := Finset.univ.filter fun a : Fin (ℓ + 1) => a.1 < ℓ }

/-- **Strategy `str:single-round-modulo-decrement` (`main.tex:988-1027`)**:
round instrumentation for single-round `FirstFail` on all `n` assertions. -/
noncomputable def moduloDecrementRound (n : ℕ) : Instrumentation n :=
  moduloDecrementBlockRound n n Finset.univ

/-- **Strategy `str:single-round-modulo-decrement` (`main.tex:988-1027`)**:
1-round strategy for `FirstFail` with `S = ⌈log₂(n + 1)⌉ + 1`, `C = 2`, `M = ⌈log₂(n + 1)⌉`. -/
noncomputable def moduloDecrementStrategy (n : ℕ) : Strategy n 1 where
  rounds _ := moduloDecrementRound n

theorem moduloDecrementBlockRound_ancillas (n m : ℕ) (E : Finset (Fin n)) :
    (moduloDecrementBlockRound n m E).ancillas = Nat.clog 2 (m + 1) + 1 := by
  rfl

theorem moduloDecrementBlockRound_enabled (n m : ℕ) (E : Finset (Fin n)) :
    (moduloDecrementBlockRound n m E).enabled = E := by
  rfl

theorem moduloDecrementStrategy_spaceBudget (n : ℕ) :
    (moduloDecrementStrategy n).spaceBudget = Nat.clog 2 (n + 1) + 1 := by
  rw [Strategy.spaceBudget_eq]
  simp [moduloDecrementStrategy, moduloDecrementRound, moduloDecrementBlockRound_ancillas]

theorem moduloDecrementRound_measured_card (n : ℕ) :
    (moduloDecrementRound n).measured.card = Nat.clog 2 (n + 1) := by
  let ℓ := Nat.clog 2 (n + 1)
  change (Finset.univ.filter fun a : Fin (ℓ + 1) => a.1 < ℓ).card = ℓ
  have hsub : (Finset.univ.filter fun a : Fin (ℓ + 1) => a.1 < ℓ) =
      (Finset.univ : Finset (Fin ℓ)).image Fin.castSucc := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ha; exact ⟨⟨a.1, ha⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact j.2
  rw [hsub, Finset.card_image_of_injective _ (Fin.castSucc_injective ℓ), Finset.card_univ,
    Fintype.card_fin]

theorem moduloDecrementRound_checker_count (n : ℕ) (i : Fin n) :
    ((moduloDecrementRound n).block i).countP
      (fun op => match op with | .checker _ => true | _ => false) = 2 := by
  change (if hm0 : n = 0 then ctrlPermBlock (ℓ := Nat.clog 2 (n + 1)) 1 1
    else ctrlPermBlock _ _).countP _ = 2
  split_ifs <;> rw [ctrlPermBlock_eq] <;> rfl

/-- First failing assertion in `E` with index `< k` (or `none`). -/
def firstFailInBefore {n : ℕ} (E : Finset (Fin n)) (F : Fin n → Bool) (k : ℕ) : Option (Fin n) :=
  taskFirst (fun i : Fin n => decide (i ∈ E ∧ i.1 < k ∧ F i = true))

private theorem firstFailInBefore_eq_none_iff {n : ℕ} (E : Finset (Fin n)) (F : Fin n → Bool)
    (k : ℕ) :
    firstFailInBefore E F k = none ↔ ∀ i ∈ E, i.1 < k → F i = false := by
  rw [firstFailInBefore, taskFirst_eq_none_iff]
  constructor
  · intro h i hiE hik
    have hval := congrFun h i
    simp only [decide_eq_false_iff_not, not_and] at hval
    cases hFi : F i
    · rfl
    · exact absurd hFi (hval hiE hik)
  · intro h
    ext i
    simp only [decide_eq_false_iff_not, not_and]
    intro hiE hik hFi
    have := h i hiE hik
    rw [this] at hFi
    exact Bool.noConfusion hFi

private theorem firstFailInBefore_eq_some_iff {n : ℕ} (E : Finset (Fin n)) (F : Fin n → Bool)
    (k : ℕ) (i : Fin n) :
    firstFailInBefore E F k = some i ↔
      i ∈ E ∧ i.1 < k ∧ F i = true ∧ ∀ j ∈ E, j.1 < i.1 → F j = false := by
  rw [firstFailInBefore, taskFirst_eq_some_iff]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_and]
  constructor
  · rintro ⟨⟨hiE, hik, hFi⟩, hmin⟩
    refine ⟨hiE, hik, hFi, fun j hjE hji => ?_⟩
    cases hFj : F j
    · rfl
    · exact absurd hFj (hmin j hji hjE (lt_trans hji hik))
  · rintro ⟨hiE, hik, hFi, hmin⟩
    refine ⟨⟨hiE, hik, hFi⟩, fun j hji hjE _ hFj => ?_⟩
    have := hmin j hjE hji
    rw [this] at hFj
    exact Bool.noConfusion hFj

/-- Expected register value of `moduloDecrementBlockRound n m E` after `k` steps on pattern `F`. -/
def moduloDecrementStateVal {n : ℕ} (m : ℕ) (E : Finset (Fin n)) (F : Fin n → Bool) (k : ℕ) : ℕ :=
  match firstFailInBefore E F k with
  | none => 0
  | some i =>
      let cnt := (E.filter fun j : Fin n => j.1 < k).card
      let pos := (E.filter fun j : Fin n => j.1 < i.1).card
      m - (cnt - 1 - pos)

private theorem segmentUnitary_moduloDecrementBlockRound_ket {n m : ℕ} (E : Finset (Fin n))
    (hEm : E.card ≤ m) (F : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    let I := moduloDecrementBlockRound n m E
    let ℓ := Nat.clog 2 (m + 1)
    Matrix.toEuclideanCLM (n := Fin I.ancillas → Bool) (𝕜 := ℂ)
      (segmentUnitary (inducedUTS I) 0 k (by omega) (fun j => F ⟨j.1, by omega⟩)).1
      (ket (zeroBits I.ancillas)) =
      ket (Fin.snoc (α := fun _ => Bool)
        (natToBits ℓ (moduloDecrementStateVal m E F k)) false) := by
  intro I ℓ
  have hm_pow : m + 1 ≤ 2 ^ ℓ := Nat.le_pow_clog (by norm_num : 1 < 2) (m + 1)
  induction k with
  | zero =>
    rw [segmentUnitary_zero, OneMemClass.coe_one, map_one, one_apply_eq_self]
    have hval0 : moduloDecrementStateVal m E F 0 = 0 := by
      have hnone : firstFailInBefore E F 0 = none :=
        (firstFailInBefore_eq_none_iff E F 0).mpr fun i _ hik => absurd hik (Nat.not_lt_zero _)
      simp [moduloDecrementStateVal, hnone]
    rw [hval0]
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change zeroBits (ℓ + 1) (Fin.last ℓ) = Fin.snoc (α := fun _ => Bool) _ false (Fin.last ℓ)
      simp [zeroBits_apply]
    · change zeroBits (ℓ + 1) j.castSucc = Fin.snoc (α := fun _ => Bool) _ false j.castSucc
      rw [zeroBits_apply, Fin.snoc_castSucc, natToBits_zero, zeroBits_apply]
  | succ k ih =>
    have hlt : k < n := by omega
    have hseg := segmentUnitary_succ (inducedUTS I) 0 k (by omega)
      (fun j : Fin (k + 1) => F ⟨j.1, by omega⟩)
    have hcoe : (segmentUnitary (inducedUTS I) 0 (k + 1) (by omega)
        (fun j => F ⟨j.1, by omega⟩)).1 =
        (inducedAncillaUnitary I ⟨k, hlt⟩ (F ⟨k, hlt⟩)).1 *
          (segmentUnitary (inducedUTS I) 0 k (by omega)
            (fun j => F ⟨j.1, by omega⟩)).1 := by
      simpa only [inducedUTS_trans, zero_add, Submonoid.coe_mul, Fin.val_castSucc] using
        congrArg Subtype.val hseg
    rw [hcoe, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih (by omega)]
    by_cases hen : (⟨k, hlt⟩ : Fin n) ∈ E
    · have hm_pos : 1 ≤ m := by
        have hcard_pos : 1 ≤ E.card := Finset.one_le_card.mpr ⟨⟨k, hlt⟩, hen⟩
        omega
      have hm0 : m ≠ 0 := by omega
      have hfilt_cnt : (E.filter fun j : Fin n => j.1 < k + 1) =
          insert ⟨k, hlt⟩ (E.filter fun j : Fin n => j.1 < k) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hjE, hjlt⟩
          by_cases hjk : j.1 = k
          · left; exact Fin.ext hjk
          · right; exact ⟨hjE, by omega⟩
        · rintro (rfl | ⟨hjE, hjlt⟩)
          · exact ⟨hen, Nat.lt_succ_self k⟩
          · exact ⟨hjE, by omega⟩
      have hnotmem_cnt : (⟨k, hlt⟩ : Fin n) ∉ E.filter (fun j : Fin n => j.1 < k) := by simp
      have hcnt_succ : (E.filter fun j : Fin n => j.1 < k + 1).card =
          (E.filter fun j : Fin n => j.1 < k).card + 1 := by
        rw [hfilt_cnt, Finset.card_insert_of_notMem hnotmem_cnt]
      have hcnt_lt_m : (E.filter fun j : Fin n => j.1 < k).card < m := by
        have hle : (E.filter fun j : Fin n => j.1 < k + 1).card ≤ E.card :=
          Finset.card_filter_le _ _
        omega
      have hind : inducedAncillaUnitary I ⟨k, hlt⟩ (F ⟨k, hlt⟩) =
          inducedAncillaBlock (ℓ + 1)
            (ctrlPermBlock (decPermZero ℓ m hm_pow) (decPermOne ℓ m hm_pow)) (F ⟨k, hlt⟩) := by
        rw [inducedAncillaUnitary_eq]
        dsimp only [I, moduloDecrementBlockRound, ℓ]
        simp only [hen, hm0, ↓reduceIte, ↓reduceDIte]
        rfl
      rw [hind]
      change Matrix.toEuclideanCLM (n := Fin (ℓ + 1) → Bool) (𝕜 := ℂ)
        (inducedAncillaBlock (ℓ + 1)
          (ctrlPermBlock (decPermZero ℓ m hm_pow) (decPermOne ℓ m hm_pow)) (F ⟨k, hlt⟩)).1
        (ket (Fin.snoc (α := fun _ => Bool)
          (natToBits ℓ (moduloDecrementStateVal m E F k)) false)) = _
      rw [inducedAncillaBlock_ctrlPerm_ket]
      cases hprev : firstFailInBefore E F k with
      | none =>
        have hprev_all := (firstFailInBefore_eq_none_iff E F k).mp hprev
        have hval_k : moduloDecrementStateVal m E F k = 0 := by
          simp [moduloDecrementStateVal, hprev]
        rw [hval_k]
        cases hFk : F ⟨k, hlt⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, decPermZero_zero]
          have hnext : firstFailInBefore E F (k + 1) = none := by
            rw [firstFailInBefore_eq_none_iff]
            intro i hiE hi1
            by_cases hik : i.1 < k
            · exact hprev_all i hiE hik
            · have heq : i = ⟨k, hlt⟩ := Fin.ext (show i.1 = k by omega)
              rw [heq, hFk]
          have hval_next : moduloDecrementStateVal m E F (k + 1) = 0 := by
            simp [moduloDecrementStateVal, hnext]
          rw [hval_next]
        · simp only [↓reduceIte, decPermOne_zero]
          have hnext : firstFailInBefore E F (k + 1) = some ⟨k, hlt⟩ := by
            rw [firstFailInBefore_eq_some_iff]
            exact ⟨hen, Nat.lt_succ_self k, hFk, fun j hjE hjk => hprev_all j hjE hjk⟩
          have hval_next : moduloDecrementStateVal m E F (k + 1) = m := by
            simp only [moduloDecrementStateVal, hnext, hcnt_succ]
            omega
          rw [hval_next]
      | some i =>
        rcases (firstFailInBefore_eq_some_iff E F k i).mp hprev with ⟨hiE, hik, hFi, hmin⟩
        have hnext : firstFailInBefore E F (k + 1) = some i :=
          (firstFailInBefore_eq_some_iff E F (k + 1) i).mpr ⟨hiE, by omega, hFi, hmin⟩
        have hpos_lt : (E.filter fun j : Fin n => j.1 < i.1).card <
            (E.filter fun j : Fin n => j.1 < k).card := by
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun j hj => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter] at hj ⊢
            exact ⟨hj.1, lt_trans hj.2 hik⟩
          · have hmem : i ∈ E.filter (fun j : Fin n => j.1 < k) :=
              Finset.mem_filter.mpr ⟨hiE, hik⟩
            rw [← heq] at hmem
            simp at hmem
        have hval_k : moduloDecrementStateVal m E F k =
            m - ((E.filter fun j : Fin n => j.1 < k).card - 1 -
              (E.filter fun j : Fin n => j.1 < i.1).card) := by
          simp [moduloDecrementStateVal, hprev]
        have hval_next : moduloDecrementStateVal m E F (k + 1) =
            moduloDecrementStateVal m E F k - 1 := by
          rw [hval_k]
          simp only [moduloDecrementStateVal, hnext, hcnt_succ]
          omega
        have hge2 : 2 ≤ moduloDecrementStateVal m E F k := by omega
        have hlem : moduloDecrementStateVal m E F k ≤ m := by omega
        cases hFk : F ⟨k, hlt⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, decPermZero_of_two_le hm_pow hge2 hlem,
            hval_next]
        · simp only [↓reduceIte, decPermOne_of_one_le hm_pow (by omega) hlem, hval_next]
    · have hnot : (⟨k, hlt⟩ : Fin n) ∉ I.enabled := hen
      rw [inducedAncillaUnitary_eq]
      simp only [hnot, ↓reduceIte, OneMemClass.coe_one, map_one]
      change (1 : EuclideanSpace ℂ (Fin (ℓ + 1) → Bool) →L[ℂ]
        EuclideanSpace ℂ (Fin (ℓ + 1) → Bool)) _ = _
      rw [one_apply_eq_self]
      have hfilt_cnt : (E.filter fun j : Fin n => j.1 < k + 1) =
          (E.filter fun j : Fin n => j.1 < k) := by
        ext j
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hjE, hj1⟩
          refine ⟨hjE, ?_⟩
          by_contra hge
          have heq : j = ⟨k, hlt⟩ := Fin.ext (show j.1 = k by omega)
          rw [heq] at hjE
          exact hen hjE
        · rintro ⟨hjE, hjk⟩; exact ⟨hjE, by omega⟩
      have hfirst_eq : firstFailInBefore E F (k + 1) = firstFailInBefore E F k := by
        cases hprev : firstFailInBefore E F k with
        | none =>
          have hprev_all := (firstFailInBefore_eq_none_iff E F k).mp hprev
          rw [firstFailInBefore_eq_none_iff]
          intro i hiE hi1
          by_cases hik : i.1 < k
          · exact hprev_all i hiE hik
          · have heq : i = ⟨k, hlt⟩ := Fin.ext (show i.1 = k by omega)
            rw [heq] at hiE
            exact absurd hiE hen
        | some i =>
          rcases (firstFailInBefore_eq_some_iff E F k i).mp hprev with ⟨hiE, hik, hFi, hmin⟩
          exact (firstFailInBefore_eq_some_iff E F (k + 1) i).mpr ⟨hiE, by omega, hFi, hmin⟩
      have hval_eq : moduloDecrementStateVal m E F (k + 1) = moduloDecrementStateVal m E F k := by
        simp only [moduloDecrementStateVal, hfirst_eq, hfilt_cnt]
      rw [hval_eq]

/-- Decode the natural number value stored in the measured `idx` qubits of
`moduloDecrementBlockRound n m E`. -/
def decodeBlockReadout {n m : ℕ} {E : Finset (Fin n)}
    (r : Readout (moduloDecrementBlockRound n m E)) : ℕ :=
  let ℓ := Nat.clog 2 (m + 1)
  bitsToNat fun j : Fin ℓ =>
    r ⟨j.castSucc, by
      change j.castSucc ∈ Finset.univ.filter fun a : Fin (ℓ + 1) => a.1 < ℓ
      simp [j.2]⟩

private theorem decodeBlockReadout_eq {q n m : ℕ} (E : Finset (Fin n)) (hEm : E.card ≤ m)
    (Q : QuantumProgram q n) {F : Fin n → Bool} (hF : HasDeterministicFailurePattern Q F)
    (r : Readout (moduloDecrementBlockRound n m E))
    (hpos : 0 < readoutProb (moduloDecrementBlockRound n m E)
      (execFinalState (moduloDecrementBlockRound n m E) Q) r) :
    decodeBlockReadout r = moduloDecrementStateVal m E F n := by
  classical
  let I := moduloDecrementBlockRound n m E
  let ℓ := Nat.clog 2 (m + 1)
  have hm_pow : m + 1 ≤ 2 ^ ℓ := Nat.le_pow_clog (by norm_num : 1 < 2) (m + 1)
  let target : Fin I.ancillas → Bool :=
    Fin.snoc (α := fun _ => Bool) (natToBits ℓ (moduloDecrementStateVal m E F n)) false
  have hfinal : finalState (inducedUTS I) F = ket target := by
    rw [finalState_eq, inputOperator_eq, inducedUTS_init]
    exact segmentUnitary_moduloDecrementBlockRound_ket E hEm F n (le_refl n)
  have hr_eq : r = restrictReadout I target := by
    rw [execFinalState_deterministic I Q hF,
      readoutProb_prodState I (norm_bareFinalState Q), hfinal] at hpos
    by_contra hne
    have hzero : measureProb (ket target)
        (Finset.univ.filter fun y => restrictReadout I y = r) = 0 := by
      rw [measureProb]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hyr := (Finset.mem_filter.mp hy).2
      have hyn : y ≠ target := by intro heq; apply hne; rw [← hyr, heq]
      simp [ket_apply, hyn]
    have hpos' : 0 < measureProb (ket target)
        (Finset.univ.filter fun y => restrictReadout I y = r) := by
      convert hpos
    linarith
  have hval_le : moduloDecrementStateVal m E F n ≤ m := by
    unfold moduloDecrementStateVal
    cases firstFailInBefore E F n with
    | none => simp
    | some _ => dsimp only; omega
  have hval_lt : moduloDecrementStateVal m E F n < 2 ^ ℓ := by omega
  rw [hr_eq, decodeBlockReadout]
  have hbits : (fun j : Fin ℓ => restrictReadout I target
      ⟨j.castSucc, by
        change j.castSucc ∈ Finset.univ.filter fun a : Fin (ℓ + 1) => a.1 < ℓ
        simp [j.2]⟩) = natToBits ℓ (moduloDecrementStateVal m E F n) := by
    ext j
    rw [restrictReadout_apply]
    simp [target, Fin.snoc_castSucc]
  rw [hbits, bitsToNat_natToBits hval_lt]

private theorem firstFailInBefore_univ (n : ℕ) (F : Fin n → Bool) :
    firstFailInBefore Finset.univ F n = taskFirst F := by
  cases h : taskFirst F with
  | none =>
    rw [taskFirst_eq_none_iff] at h
    rw [firstFailInBefore_eq_none_iff]
    intro i _ _; exact congrFun h i
  | some i =>
    rcases (taskFirst_eq_some_iff F i).mp h with ⟨hFi, hmin⟩
    rw [firstFailInBefore_eq_some_iff]
    exact ⟨Finset.mem_univ i, i.2, hFi, fun j _ hji => hmin j hji⟩

private theorem moduloDecrementStateVal_univ (n : ℕ) (F : Fin n → Bool) :
    moduloDecrementStateVal n Finset.univ F n =
      match taskFirst F with
      | none => 0
      | some i => i.1 + 1 := by
  rw [moduloDecrementStateVal, firstFailInBefore_univ]
  cases h : taskFirst F with
  | none => rfl
  | some i =>
    dsimp only
    have hcnt : ((Finset.univ : Finset (Fin n)).filter fun j => j.1 < n).card = n := by
      have : ((Finset.univ : Finset (Fin n)).filter fun j => j.1 < n) = Finset.univ := by
        ext j; simp
      rw [this, Finset.card_univ, Fintype.card_fin]
    have hpos : ((Finset.univ : Finset (Fin n)).filter fun j => j.1 < i.1).card = i.1 := by
      have hsub : ((Finset.univ : Finset (Fin n)).filter fun j => j.1 < i.1) =
          (Finset.range i.1).attach.image
            (fun m => ⟨m.1, lt_trans (Finset.mem_range.mp m.2) i.2⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hj; exact ⟨j.1, hj, rfl⟩
        · rintro ⟨m, hm, rfl⟩; exact hm
      rw [hsub, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    have hi_lt : 1 + i.1 ≤ n := by have := i.2; omega
    rw [hcnt, hpos, Nat.sub_sub, Nat.sub_sub_self hi_lt, Nat.add_comm]

/-- **Correctness of Strategy `str:single-round-modulo-decrement` (`main.tex:1024-1027`)**:
`moduloDecrementStrategy n` solves `FirstFail` in a single round for every `n`. -/
theorem moduloDecrementStrategy_solves_firstFail (n : ℕ) :
    (moduloDecrementStrategy n).SolvesTask (@taskFirst n) := by
  rw [Strategy.solvesTask_iff]
  refine ⟨fun R =>
    let v := decodeBlockReadout (R 0)
    if h : 1 ≤ v ∧ v ≤ n then some ⟨v - 1, by omega⟩ else none,
    fun q Q F hF R hpos => ?_⟩
  have h0pos : 0 < readoutProb (moduloDecrementRound n)
      (execFinalState (moduloDecrementRound n) Q) (R 0) := by
    rw [Strategy.transcriptProb_eq, Fin.prod_univ_one] at hpos
    exact hpos
  have hcard : (Finset.univ : Finset (Fin n)).card ≤ n := by simp
  have hv : decodeBlockReadout (R 0) =
      match taskFirst F with | none => 0 | some i => i.1 + 1 := by
    rw [decodeBlockReadout_eq Finset.univ hcard Q hF (R 0) h0pos,
      moduloDecrementStateVal_univ]
  dsimp only
  split_ifs with hcond
  · cases h : taskFirst F with
    | none => rw [h] at hv; dsimp only at hv; rw [hv] at hcond; exact absurd hcond.1 (by decide)
    | some i =>
      rw [h] at hv
      dsimp only at hv
      congr 1
      exact Fin.ext (show decodeBlockReadout (R 0) - 1 = i.1 by
        rw [hv]; exact Nat.add_sub_cancel _ 1)
  · cases h : taskFirst F with
    | none => rfl
    | some i =>
      rw [h] at hv
      dsimp only at hv
      rw [hv] at hcond
      exact absurd ⟨Nat.succ_pos i.1, i.2⟩ hcond

/-- **Example in Appendix D (`main.tex:1029-1074`)**:
For `n = 4` and `F = (0, 1, 0, 1)` (first failure at 0-based index `1`, i.e., `A_2`),
`ℓ = ⌈log₂ 5⌉ = 3`, the register values after assertions `0, 1, 2, 3, 4` are `0, 0, 4, 3, 2`,
and the final index register encodes `2` (`|010⟩` in big-endian, little-endian `[0, 1, 0]`). -/
theorem moduloDecrement_example_n4 :
    let F : Fin 4 → Bool := fun i => decide (i.1 = 1 ∨ i.1 = 3)
    Nat.clog 2 (4 + 1) = 3 ∧
    taskFirst F = some ⟨1, by omega⟩ ∧
    moduloDecrementStateVal 4 Finset.univ F 0 = 0 ∧
    moduloDecrementStateVal 4 Finset.univ F 1 = 0 ∧
    moduloDecrementStateVal 4 Finset.univ F 2 = 4 ∧
    moduloDecrementStateVal 4 Finset.univ F 3 = 3 ∧
    moduloDecrementStateVal 4 Finset.univ F 4 = 2 ∧
    natToBits 3 2 = ![false, true, false] := by
  intro F
  have hclog : Nat.clog 2 5 = 3 := by decide
  have hfirst : taskFirst F = some ⟨1, by omega⟩ := by
    rw [taskFirst_eq_some_iff]
    refine ⟨by decide, fun j hj => ?_⟩
    have hjlt : j.1 < 1 := hj
    have hj0 : j.1 = 0 := by omega
    simp [F, hj0]
  have hf0 : firstFailInBefore Finset.univ F 0 = none :=
    (firstFailInBefore_eq_none_iff _ _ _).mpr fun i _ hi => absurd hi (Nat.not_lt_zero _)
  have hf1 : firstFailInBefore Finset.univ F 1 = none :=
    (firstFailInBefore_eq_none_iff _ _ _).mpr fun i _ hi => by
      have : i.1 = 0 := by omega
      simp [F, this]
  have hf_ge2 : ∀ k : ℕ, 2 ≤ k → firstFailInBefore Finset.univ F k = some ⟨1, by omega⟩ := by
    intro k hk
    rw [firstFailInBefore_eq_some_iff]
    refine ⟨Finset.mem_univ _, by dsimp; omega, by decide, fun j _ hj => ?_⟩
    have : j.1 = 0 := by dsimp at hj; omega
    simp [F, this]
  have h0 : moduloDecrementStateVal 4 Finset.univ F 0 = 0 := by
    simp [moduloDecrementStateVal, hf0]
  have h1 : moduloDecrementStateVal 4 Finset.univ F 1 = 0 := by
    simp [moduloDecrementStateVal, hf1]
  have h2 : moduloDecrementStateVal 4 Finset.univ F 2 = 4 := by
    simp only [moduloDecrementStateVal, hf_ge2 2 (by omega)]; decide
  have h3 : moduloDecrementStateVal 4 Finset.univ F 3 = 3 := by
    simp only [moduloDecrementStateVal, hf_ge2 3 (by omega)]; decide
  have h4 : moduloDecrementStateVal 4 Finset.univ F 4 = 2 := by
    simp only [moduloDecrementStateVal, hf_ge2 4 (by omega)]; decide
  have hbits : natToBits 3 2 = ![false, true, false] := by
    ext i
    rw [natToBits_apply]
    fin_cases i <;> decide
  exact ⟨hclog, hfirst, h0, h1, h2, h3, h4, hbits⟩

/-! ### Appendix E: Pairwise separation, volumetric packing, and `FirstFail` packing lower bound -/

private theorem segmentUnitary_cast_len_ff {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) {i ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ = ℓ₂)
    (h1 : i + ℓ₁ ≤ n) (h2 : i + ℓ₂ ≤ n)
    (w₁ : Fin ℓ₁ → Bool) (w₂ : Fin ℓ₂ → Bool)
    (hw : ∀ j : Fin ℓ₁, w₁ j = w₂ ⟨j.1, by omega⟩) :
    segmentUnitary U i ℓ₁ h1 w₁ = segmentUnitary U i ℓ₂ h2 w₂ := by
  subst hℓ
  exact segmentUnitary_congr U rfl (funext fun j => hw j)

private theorem first_pairwise_separation_aux {n T : ℕ} {ι : Fin T → Type*}
    [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    (U : MultiRoundUTS n T ι) (hU : U.SolvesTask (@taskFirst n))
    {x y : Fin n → Bool} {i : Fin n}
    (hpre : ∀ j : Fin n, j.1 < i.1 → x j = y j)
    (hxi : x i = false) (hyi : y i = true) :
    open scoped Matrix.Norms.L2Operator in
    ∃ t : Fin T, Real.sqrt 2 ≤
      ‖(inputOperator (U.rounds t) x).1 - (inputOperator (U.rounds t) y).1‖ := by
  open scoped Matrix.Norms.L2Operator in
  let xtilde : Fin n → Bool := fun j => if j.1 < i.1 then false else x j
  let ytilde : Fin n → Bool := fun j => if j.1 < i.1 then false else y j
  have hfirst_y : taskFirst ytilde = some i := by
    rw [taskFirst_eq_some_iff]
    refine ⟨by simp [ytilde, hyi], fun j hj => ?_⟩
    have hlt : j.1 < i.1 := hj
    simp only [ytilde, hlt, ↓reduceIte]
  have hne_task : taskFirst xtilde ≠ taskFirst ytilde := by
    rw [hfirst_y]
    intro heq
    have hxi' := ((taskFirst_eq_some_iff xtilde i).mp heq).1
    simp [xtilde, hxi] at hxi'
  rcases answer_separation U taskFirst hU hne_task with ⟨t, _, ht⟩
  refine ⟨t, ?_⟩
  let Ut := U.rounds t
  let w : Fin i.1 → Bool := fun j => x ⟨j.1, by omega⟩
  let rx : Fin (n - i.1) → Bool := fun j => x ⟨i.1 + j.1, by omega⟩
  let ry : Fin (n - i.1) → Bool := fun j => y ⟨i.1 + j.1, by omega⟩
  let Tw := segmentUnitary Ut 0 i.1 (by omega) w
  let v : EuclideanSpace ℂ (ι t) :=
    Matrix.toEuclideanCLM (n := ι t) (𝕜 := ℂ) Tw.1ᴴ (prefixZeroState Ut i.1 (by omega))
  have hTw_star : Tw.1ᴴ ∈ Matrix.unitaryGroup (ι t) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem Tw.2
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_toEuclideanCLM_unitary hTw_star, norm_prefixZeroState]
  have hTw_v : Matrix.toEuclideanCLM (n := ι t) (𝕜 := ℂ) Tw.1 v =
      prefixZeroState Ut i.1 (by omega) := by
    dsimp only [v]
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul]
    have hmul : Tw.1 * Tw.1ᴴ = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp Tw.2
      rwa [Matrix.star_eq_conjTranspose] at h
    rw [hmul, map_one, one_apply_eq_self]
  have hlen : i.1 + (n - i.1) = n := by omega
  have hsplit : ∀ (z : Fin n → Bool) (p : Fin i.1 → Bool) (s : Fin (n - i.1) → Bool),
      (∀ j : Fin i.1, z ⟨j.1, by omega⟩ = p j) →
      (∀ j : Fin (n - i.1), z ⟨i.1 + j.1, by omega⟩ = s j) →
      inputOperator Ut z =
        segmentUnitary Ut i.1 (n - i.1) (by omega) s *
          segmentUnitary Ut 0 i.1 (by omega) p := by
    intro z p s hp hs
    have hcat : ∀ j : Fin (i.1 + (n - i.1)), concatBits p s j = z ⟨j.1, by omega⟩ := by
      intro j
      by_cases hj : j.1 < i.1
      · rw [concatBits_left (ℓ₁ := i.1) (ℓ₂ := n - i.1) _ _ j hj, ← hp ⟨j.1, hj⟩]
      · rw [concatBits_right (ℓ₁ := i.1) (ℓ₂ := n - i.1) _ _ j (not_lt.mp hj),
          ← hs ⟨j.1 - i.1, by omega⟩]
        congr 1; ext; dsimp; omega
    have happ := segmentUnitary_append Ut 0 i.1 (n - i.1) (by omega) p s
    have h0n : segmentUnitary Ut 0 (i.1 + (n - i.1)) (by omega) (concatBits p s) =
        inputOperator Ut z := by
      rw [inputOperator_eq]
      exact segmentUnitary_cast_len_ff Ut hlen _ _ _ _ hcat
    have h0i : segmentUnitary Ut (0 + i.1) (n - i.1) (by omega) s =
        segmentUnitary Ut i.1 (n - i.1) (by omega) s :=
      segmentUnitary_congr Ut (zero_add i.1) rfl
    rw [← h0n, happ, h0i]
  have hTx_v : Matrix.toEuclideanCLM (n := ι t) (𝕜 := ℂ) (inputOperator Ut x).1 v =
      finalState Ut xtilde := by
    have h1 := hsplit x w rx (fun _ => rfl) (fun _ => rfl)
    have h2 := hsplit xtilde (zeroBits i.1) rx
      (fun j => by
        have hj : (⟨j.1, by omega⟩ : Fin n).1 < i.1 := j.2
        simp only [xtilde, hj, ↓reduceIte, zeroBits_apply])
      (fun j => by
        have hj : ¬ (⟨i.1 + j.1, by omega⟩ : Fin n).1 < i.1 := by dsimp; omega
        simp only [xtilde, hj, ↓reduceIte, rx])
    rw [h1, finalState_eq, h2]
    have hcoe1 : (segmentUnitary Ut i.1 (n - i.1) (by omega) rx * Tw).1 =
        (segmentUnitary Ut i.1 (n - i.1) (by omega) rx).1 * Tw.1 := rfl
    have hcoe2 : (segmentUnitary Ut i.1 (n - i.1) (by omega) rx *
        segmentUnitary Ut 0 i.1 (by omega) (zeroBits i.1)).1 =
        (segmentUnitary Ut i.1 (n - i.1) (by omega) rx).1 *
          (segmentUnitary Ut 0 i.1 (by omega) (zeroBits i.1)).1 := rfl
    rw [hcoe1, hcoe2, map_mul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hTw_v, prefixZeroState_eq]
  have hTy_v : Matrix.toEuclideanCLM (n := ι t) (𝕜 := ℂ) (inputOperator Ut y).1 v =
      finalState Ut ytilde := by
    have h1 := hsplit y w ry
      (fun j => (hpre ⟨j.1, by omega⟩ j.2).symm) (fun _ => rfl)
    have h2 := hsplit ytilde (zeroBits i.1) ry
      (fun j => by
        have hj : (⟨j.1, by omega⟩ : Fin n).1 < i.1 := j.2
        simp only [ytilde, hj, ↓reduceIte, zeroBits_apply])
      (fun j => by
        have hj : ¬ (⟨i.1 + j.1, by omega⟩ : Fin n).1 < i.1 := by dsimp; omega
        simp only [ytilde, hj, ↓reduceIte, ry])
    rw [h1, finalState_eq, h2]
    have hcoe1 : (segmentUnitary Ut i.1 (n - i.1) (by omega) ry * Tw).1 =
        (segmentUnitary Ut i.1 (n - i.1) (by omega) ry).1 * Tw.1 := rfl
    have hcoe2 : (segmentUnitary Ut i.1 (n - i.1) (by omega) ry *
        segmentUnitary Ut 0 i.1 (by omega) (zeroBits i.1)).1 =
        (segmentUnitary Ut i.1 (n - i.1) (by omega) ry).1 *
          (segmentUnitary Ut 0 i.1 (by omega) (zeroBits i.1)).1 := rfl
    rw [hcoe1, hcoe2, map_mul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hTw_v, prefixZeroState_eq]
  have hdiff_v : Matrix.toEuclideanCLM (n := ι t) (𝕜 := ℂ)
      ((inputOperator Ut x).1 - (inputOperator Ut y).1) v =
      finalState Ut xtilde - finalState Ut ytilde := by
    rw [map_sub, sub_apply, hTx_v, hTy_v]
  have hnorm_diff : ‖finalState Ut xtilde - finalState Ut ytilde‖ = Real.sqrt 2 := by
    have hsq : ‖finalState Ut xtilde - finalState Ut ytilde‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ, norm_finalState, norm_finalState, ht]
      simp
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hop := ContinuousLinearMap.le_opNorm
    (Matrix.toEuclideanCLM (n := ι t) (𝕜 := ℂ) ((inputOperator Ut x).1 - (inputOperator Ut y).1)) v
  rw [hdiff_v, hnorm_diff, hv_norm, mul_one, Matrix.l2_opNorm_toEuclideanCLM] at hop
  exact hop

open scoped Matrix.Norms.L2Operator in
/-- **Lemma `lem:first-separation` (Pairwise Separation, `main.tex:1091-1152`)**:
If a `T`-round unitary transition system `U` solves `FirstFail`, then for every pair of distinct
inputs `x ≠ y`, there exists a round `t` with `‖T_x^t - T_y^t‖_op ≥ √2`. -/
theorem first_pairwise_separation {n T : ℕ} {ι : Fin T → Type*}
    [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    (U : MultiRoundUTS n T ι) (hU : U.SolvesTask (@taskFirst n))
    {x y : Fin n → Bool} (hxy : x ≠ y) :
    ∃ t : Fin T, Real.sqrt 2 ≤
      ‖(inputOperator (U.rounds t) x).1 - (inputOperator (U.rounds t) y).1‖ := by
  let S : Finset (Fin n) := Finset.univ.filter fun j => x j ≠ y j
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hxy
    ext j
    by_contra hne
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty j hmem
  let i : Fin n := S.min' hSne
  have hi_mem : i ∈ S := Finset.min'_mem S hSne
  have hne_i : x i ≠ y i := (Finset.mem_filter.mp hi_mem).2
  have hpre : ∀ j : Fin n, j.1 < i.1 → x j = y j := by
    intro j hj
    by_contra hne
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    have hle : i ≤ j := Finset.min'_le S j hmem
    exact absurd hj (not_lt.mpr hle)
  cases hxi : x i
  · have hyi : y i = true := by
      cases hy : y i
      · exact absurd (hxi.trans hy.symm) hne_i
      · rfl
    exact first_pairwise_separation_aux U hU hpre hxi hyi
  · have hyi : y i = false := by
      cases hy : y i
      · rfl
      · exact absurd (hxi.trans hy.symm) hne_i
    rcases first_pairwise_separation_aux U hU (fun j hj => (hpre j hj).symm) hyi hxi with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rwa [norm_sub_rev] at ht

/-- **Lemma `lem:volumetric-packing` (Volumetric Packing, `main.tex:1154-1165`)**:
In any finite-dimensional real normed space `V`, if `z : Fin N → V` satisfies `‖z i‖ ≤ R` for all
`i` (`0 ≤ R`) and `δ ≤ ‖z i - z j‖` for all `i ≠ j` (`0 < δ`), then
`N ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ V`.
Proved directly from `Cslib.Metric.card_le_of_separated_closedBall` by passing to the limit
`ε → δ⁻`. -/
theorem volumetric_packing {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {N : ℕ} {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    (z : Fin N → V) (hbound : ∀ i : Fin N, ‖z i‖ ≤ R)
    (hsep : ∀ i j : Fin N, i ≠ j → δ ≤ ‖z i - z j‖) :
    (N : ℝ) ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ V := by
  classical
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have h := hsep i j hne
    rw [hij, sub_self, norm_zero] at h
    linarith
  let P : Finset V := Finset.univ.image z
  have hPcard : P.card = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hPball : ∀ x ∈ P, x ∈ Metric.closedBall (0 : V) R := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hbound i
  have hle_eps : ∀ ε : ℝ, 0 < ε → ε < δ →
      (N : ℝ) ≤ (1 + 2 * R / ε) ^ Module.finrank ℝ V := by
    intro ε hε hεδ
    have hstrict : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ε < dist x y := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hxy (congrArg z h)
      rw [dist_eq_norm]
      exact lt_of_lt_of_le hεδ (hsep i j hij)
    have hcslib := Cslib.Metric.card_le_of_separated_closedBall hR hε hPball hstrict
    rwa [hPcard] at hcslib
  let seq : ℕ → ℝ := fun k => δ * ((k : ℝ) + 1) / ((k : ℝ) + 2)
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds δ) := by
    have hrat : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1) / ((k : ℝ) + 2))
        Filter.atTop (nhds 1) := by
      have h1 : ∀ k : ℕ, ((k : ℝ) + 1) / ((k : ℝ) + 2) = 1 - 1 / ((k : ℝ) + 2) := by
        intro k
        have hne : ((k : ℝ) + 2) ≠ 0 := by positivity
        field_simp
        ring
      simp_rw [h1]
      have hinv : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
        convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_add_atTop_nat 1) using 1
        ext k
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      simpa using tendsto_const_nhds.sub hinv
    have hmul := (tendsto_const_nhds (x := δ)).mul hrat
    simpa [seq, mul_div_assoc, mul_one] using hmul
  have hf_cont : ContinuousAt (fun ε : ℝ => (1 + 2 * R / ε) ^ Module.finrank ℝ V) δ := by
    refine ContinuousAt.pow ?_ _
    exact continuousAt_const.add (continuousAt_const.div continuousAt_id hδ.ne')
  have hcomp : Filter.Tendsto
      (fun k : ℕ => (1 + 2 * R / seq k) ^ Module.finrank ℝ V)
      Filter.atTop (nhds ((1 + 2 * R / δ) ^ Module.finrank ℝ V)) :=
    hf_cont.tendsto.comp hseq_tendsto
  refine ge_of_tendsto hcomp (Filter.Eventually.of_forall fun k => ?_)
  have hpos : 0 < seq k := by dsimp only [seq]; positivity
  have hlt : seq k < δ := by
    dsimp only [seq]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  exact hle_eps (seq k) hpos hlt

/-- **Lemma `lem:first-packing` (`main.tex:1167-1193`)**:
For any `T`-round unitary transition system `U` solving `FirstFail`,
`2 ^ n ≤ (1 + √2) ^ (2 * ∑ t, (card (ι t)) ^ 2)` and
`n / (2 * log₂(1 + √2)) ≤ ∑ t, (card (ι t)) ^ 2`. -/
theorem first_packing_lb {n T : ℕ} {ι : Fin T → Type*}
    [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    (U : MultiRoundUTS n T ι) (hU : U.SolvesTask (@taskFirst n)) :
    (2 : ℝ) ^ n ≤ (1 + Real.sqrt 2) ^ (2 * ∑ t : Fin T, (Fintype.card (ι t)) ^ 2) ∧
    (n : ℝ) / (2 * Real.logb 2 (1 + Real.sqrt 2)) ≤
      ∑ t : Fin T, ((Fintype.card (ι t) : ℝ) ^ 2) := by
  open scoped Matrix.Norms.L2Operator in
  let _ : ∀ t : Fin T, NormedAlgebra ℝ (Matrix (ι t) (ι t) ℂ) :=
    fun _ => Matrix.l2OpNormedAlgebraReal
  let e' : (Fin n → Bool) ≃ Fin (2 ^ n) :=
    Fintype.equivFinOfCardEq (by simp)
  let V := ∀ t : Fin T, Matrix (ι t) (ι t) ℂ
  let z : Fin (2 ^ n) → V := fun k t => (inputOperator (U.rounds t) (e'.symm k)).1
  have hbound : ∀ k : Fin (2 ^ n), ‖z k‖ ≤ 1 := by
    intro k
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro t
    exact l2_opNorm_le_one_of_mem_unitaryGroup (inputOperator (U.rounds t) (e'.symm k)).2
  have hsep : ∀ k₁ k₂ : Fin (2 ^ n), k₁ ≠ k₂ → Real.sqrt 2 ≤ ‖z k₁ - z k₂‖ := by
    intro k₁ k₂ hne
    have hxy : e'.symm k₁ ≠ e'.symm k₂ := fun h => hne (e'.symm.injective h)
    rcases first_pairwise_separation U hU hxy with ⟨t, ht⟩
    exact ht.trans (norm_le_pi_norm (z k₁ - z k₂) t)
  have hfinrank : Module.finrank ℝ V = 2 * ∑ t : Fin T, (Fintype.card (ι t)) ^ 2 := by
    dsimp only [V]
    rw [Module.finrank_pi_fintype]
    have heach : ∀ t : Fin T,
        Module.finrank ℝ (Matrix (ι t) (ι t) ℂ) = 2 * (Fintype.card (ι t)) ^ 2 := by
      intro t
      rw [Module.finrank_matrix, Complex.finrank_real_complex]
      ring
    simp_rw [heach, ← Finset.mul_sum]
  have hpack := volumetric_packing (V := V) (R := 1) (δ := Real.sqrt 2)
    (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) z hbound hsep
  have hrad : (1 : ℝ) + 2 * 1 / Real.sqrt 2 = 1 + Real.sqrt 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
    linarith
  rw [hfinrank, hrad] at hpack
  have hpow : (2 : ℝ) ^ n ≤ (1 + Real.sqrt 2) ^ (2 * ∑ t : Fin T, (Fintype.card (ι t)) ^ 2) := by
    simpa [Nat.cast_pow] using hpack
  refine ⟨hpow, ?_⟩
  have hbase_gt1 : (1 : ℝ) < 1 + Real.sqrt 2 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hlog_pos : 0 < Real.logb 2 (1 + Real.sqrt 2) :=
    Real.logb_pos (by norm_num) hbase_gt1
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at hlog
  rw [div_le_iff₀ (by positivity)]
  have hcast : ((2 * ∑ t : Fin T, (Fintype.card (ι t)) ^ 2 : ℕ) : ℝ) =
      2 * ∑ t : Fin T, ((Fintype.card (ι t) : ℝ) ^ 2) := by
    push_cast
    rfl
  rw [hcast] at hlog
  linarith

/-! ### Table 1: `FirstFail` single-, disjoint-, and general multi-round complexity -/

/-- Any strategy solving `FirstFail` also solves `ExistFail` (by testing `Option.isSome`). -/
theorem Strategy.solvesTask_exist_of_first {n T : ℕ} {S : Strategy n T}
    (hS : S.SolvesTask (@taskFirst n)) : S.SolvesTask (@taskExist n) := by
  rw [Strategy.solvesTask_iff] at hS ⊢
  rcases hS with ⟨Dec, hDec⟩
  refine ⟨fun R => (Dec R).isSome, fun q Q F hF R hpos => ?_⟩
  dsimp only
  rw [hDec q Q F hF R hpos]
  cases h : taskFirst F with
  | none =>
    rw [taskFirst_eq_none_iff] at h
    rw [(taskExist_eq_false_iff F).mpr h]
    rfl
  | some i =>
    rcases (taskFirst_eq_some_iff F i).mp h with ⟨hFi, _⟩
    rw [(taskExist_eq_true_iff F).mpr ⟨i, hFi⟩]
    rfl

/-- **Table 1 (`thm:single-round-first-tightness`, `main.tex:244`)**:
Single-round space complexity of `FirstFail` is tightly `Θ(log n)`:
every 1-round solver uses at least `⌈log₂(n + 1)⌉` ancillas, and `moduloDecrementStrategy n`
solves `FirstFail` in 1 round with `⌈log₂(n + 1)⌉ + 1` ancillas. -/
theorem single_round_first_tightness (n : ℕ) :
    (∀ S : Strategy n 1, S.SolvesTask (@taskFirst n) → Nat.clog 2 (n + 1) ≤ S.spaceBudget) ∧
    (∃ S : Strategy n 1, S.SolvesTask (@taskFirst n) ∧ S.spaceBudget = Nat.clog 2 (n + 1) + 1) :=
  ⟨fun S hS => (single_round_exist_lb S (Strategy.solvesTask_exist_of_first hS)).2,
    ⟨moduloDecrementStrategy n, moduloDecrementStrategy_solves_firstFail n,
      moduloDecrementStrategy_spaceBudget n⟩⟩

/-- Disjoint `T`-round `FirstFail` strategy running `moduloDecrementBlockRound` on each
contiguous block `partitionBlock n T t` with capacity `ceilDiv n T`. -/
noncomputable def partitionedModuloDecrement (n T : ℕ) : Strategy n T where
  rounds t := moduloDecrementBlockRound n (ceilDiv n T) (partitionBlock n T t)

theorem partitionedModuloDecrement_isDisjoint (n T : ℕ) :
    (partitionedModuloDecrement n T).isDisjoint := by
  rw [Strategy.isDisjoint_iff]
  intro t₁ t₂ hne
  exact partitionBlock_disjoint n T hne

theorem partitionedModuloDecrement_ancillas (n T : ℕ) (t : Fin T) :
    ((partitionedModuloDecrement n T).rounds t).ancillas = Nat.clog 2 (1 + ceilDiv n T) + 1 := by
  change Nat.clog 2 (ceilDiv n T + 1) + 1 = Nat.clog 2 (1 + ceilDiv n T) + 1
  rw [Nat.add_comm (ceilDiv n T) 1]

theorem partitionedModuloDecrement_spaceBudget {n T : ℕ} (hT : 1 ≤ T) :
    (partitionedModuloDecrement n T).spaceBudget = Nat.clog 2 (1 + ceilDiv n T) + 1 := by
  rw [Strategy.spaceBudget_eq]
  have heq : ∀ t : Fin T,
      ((partitionedModuloDecrement n T).rounds t).ancillas = Nat.clog 2 (1 + ceilDiv n T) + 1 := by
    intro t
    change Nat.clog 2 (ceilDiv n T + 1) + 1 = Nat.clog 2 (1 + ceilDiv n T) + 1
    rw [Nat.add_comm (ceilDiv n T) 1]
  apply le_antisymm
  · exact Finset.sup_le fun t _ => (heq t).le
  · rw [← heq (Fin.mk 0 hT)]
    exact Finset.le_sup (f := fun t : Fin T => ((partitionedModuloDecrement n T).rounds t).ancillas)
      (Finset.mem_univ (Fin.mk 0 hT))

private theorem firstFail_in_partitionBlock_val {n T : ℕ} (t : Fin T) (F : Fin n → Bool) :
    let E := partitionBlock n T t
    let m := ceilDiv n T
    match firstFailInBefore E F n with
    | none => moduloDecrementStateVal m E F n = 0
    | some i =>
        moduloDecrementStateVal m E F n = m - E.card + (i.1 - t.1 * m) + 1 ∧
        1 ≤ moduloDecrementStateVal m E F n ∧
        moduloDecrementStateVal m E F n ≤ m := by
  intro E m
  have hcard_le : E.card ≤ m := partitionBlock_card_le n T t
  have hcnt : (E.filter fun j : Fin n => j.1 < n).card = E.card := by
    have : (E.filter fun j : Fin n => j.1 < n) = E := by ext j; simp
    rw [this]
  cases h : firstFailInBefore E F n with
  | none =>
    simp [moduloDecrementStateVal, h]
  | some i =>
    rcases (firstFailInBefore_eq_some_iff E F n i).mp h with ⟨hiE, _, _, _⟩
    have hi_bounds := mem_partitionBlock.mp hiE
    have hpos : (E.filter fun j : Fin n => j.1 < i.1).card = i.1 - t.1 * m := by
      have hsub : (E.filter fun j : Fin n => j.1 < i.1) =
          (Finset.range (i.1 - t.1 * m)).attach.image
            (fun d => ⟨t.1 * m + d.1, by
              have hd := Finset.mem_range.mp d.2
              have hi2 := i.2
              omega⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, Subtype.exists,
          Finset.mem_range, true_and]
        constructor
        · rintro ⟨hjE, hji⟩
          have hj_bounds := mem_partitionBlock.mp hjE
          dsimp only [m] at *
          refine ⟨j.1 - t.1 * ceilDiv n T, by omega, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨d, hd, rfl⟩
          dsimp only [m] at hd hi_bounds ⊢
          refine ⟨mem_partitionBlock.mpr ⟨by dsimp; omega, by dsimp; omega⟩, by omega⟩
      rw [hsub, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have hval : t.1 * m + a.1 = t.1 * m + b.1 := congrArg Fin.val hab
        exact Subtype.ext (by omega)
    have hpos_lt : i.1 - t.1 * m < E.card := by
      rw [← hpos]
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hmem : i ∈ E.filter (fun j : Fin n => j.1 < i.1) := by rw [heq]; exact hiE
      simp at hmem
    simp only [moduloDecrementStateVal, h, hcnt, hpos]
    omega

theorem partitionedModuloDecrement_solves_firstFail {n T : ℕ} (hT : 1 ≤ T) :
    (partitionedModuloDecrement n T).SolvesTask (@taskFirst n) := by
  rw [Strategy.solvesTask_iff]
  let m := ceilDiv n T
  let decRound : ∀ (t : Fin T),
      Readout ((partitionedModuloDecrement n T).rounds t) → Option (Fin n) := fun t r =>
    let v := decodeBlockReadout r
    let E := partitionBlock n T t
    if h : 0 < v ∧ t.1 * m + (v - 1 - (m - E.card)) < n then
      some ⟨t.1 * m + (v - 1 - (m - E.card)), h.2⟩
    else none
  let Dec : (partitionedModuloDecrement n T).Transcript → Option (Fin n) := fun R =>
    match taskFirst (fun t : Fin T => (decRound t (R t)).isSome) with
    | none => none
    | some t => decRound t (R t)
  refine ⟨Dec, fun q Q F hF R hpos => ?_⟩
  have hdec_round : ∀ t : Fin T,
      decRound t (R t) = firstFailInBefore (partitionBlock n T t) F n := by
    intro t
    have htpos : 0 < readoutProb ((partitionedModuloDecrement n T).rounds t)
        (execFinalState ((partitionedModuloDecrement n T).rounds t) Q) (R t) := by
      by_contra hle
      have h0 : readoutProb ((partitionedModuloDecrement n T).rounds t)
          (execFinalState ((partitionedModuloDecrement n T).rounds t) Q) (R t) = 0 :=
        le_antisymm (not_lt.mp hle) (readoutProb_nonneg _ _ _)
      have hp0 : (partitionedModuloDecrement n T).transcriptProb Q R = 0 := by
        rw [Strategy.transcriptProb_eq]
        exact Finset.prod_eq_zero (Finset.mem_univ t) h0
      linarith
    have hcard_le := partitionBlock_card_le n T t
    have hv := decodeBlockReadout_eq (partitionBlock n T t) hcard_le Q hF (R t) htpos
    have hspec := firstFail_in_partitionBlock_val (n := n) (T := T) t F
    dsimp only at hspec
    dsimp only [decRound]
    split_ifs with hcond
    · cases h : firstFailInBefore (partitionBlock n T t) F n with
      | none =>
        rw [h] at hspec
        rw [hv, hspec] at hcond
        omega
      | some i =>
        rw [h] at hspec
        rcases hspec with ⟨hval, _, _⟩
        rcases (firstFailInBefore_eq_some_iff (partitionBlock n T t) F n i).mp h with
          ⟨hiE, _, _, _⟩
        have hi_bounds := mem_partitionBlock.mp hiE
        dsimp only [m] at hval hi_bounds ⊢
        congr 1
        exact Fin.ext (show t.1 * ceilDiv n T +
          (decodeBlockReadout (R t) - 1 - (ceilDiv n T - (partitionBlock n T t).card)) = i.1 by
            rw [hv]; omega)
    · cases h : firstFailInBefore (partitionBlock n T t) F n with
      | none => rfl
      | some i =>
        rw [h] at hspec
        rcases hspec with ⟨hval, h1, _⟩
        rcases (firstFailInBefore_eq_some_iff (partitionBlock n T t) F n i).mp h with
          ⟨hiE, _, _, _⟩
        have hi_bounds := mem_partitionBlock.mp hiE
        have hi_lt := i.2
        dsimp only [m] at hval h1 hi_bounds hcond
        rw [hv] at hcond
        exfalso
        apply hcond
        exact ⟨h1, by omega⟩
  dsimp only [Dec]
  cases htf : taskFirst F with
  | none =>
    rw [taskFirst_eq_none_iff] at htf
    have hfind : taskFirst (fun t : Fin T => (decRound t (R t)).isSome) = none := by
      rw [taskFirst_eq_none_iff]
      ext t
      rw [hdec_round t]
      have h0 : firstFailInBefore (partitionBlock n T t) F n = none :=
        (firstFailInBefore_eq_none_iff _ _ _).mpr fun i _ _ => congrFun htf i
      rw [h0]; rfl
    rw [hfind]
  | some i =>
    rcases (taskFirst_eq_some_iff F i).mp htf with ⟨hFi, hmin⟩
    rcases exists_mem_partitionBlock hT i with ⟨t₀, hi_mem⟩
    have hfirst_t₀ : firstFailInBefore (partitionBlock n T t₀) F n = some i := by
      rw [firstFailInBefore_eq_some_iff]
      exact ⟨hi_mem, i.2, hFi, fun j _ hji => hmin j hji⟩
    have hfirst_lt : ∀ t : Fin T, t < t₀ → firstFailInBefore (partitionBlock n T t) F n = none := by
      intro t htt₀
      rw [firstFailInBefore_eq_none_iff]
      intro j hjE _
      have hj_b := mem_partitionBlock.mp hjE
      have hi_b := mem_partitionBlock.mp hi_mem
      have hstep : (t.1 + 1) * ceilDiv n T ≤ t₀.1 * ceilDiv n T :=
        Nat.mul_le_mul_right _ htt₀
      exact hmin j (by omega)
    have hfind : taskFirst (fun t : Fin T => (decRound t (R t)).isSome) = some t₀ := by
      rw [taskFirst_eq_some_iff]
      refine ⟨by rw [hdec_round t₀, hfirst_t₀]; rfl, fun t ht => ?_⟩
      rw [hdec_round t, hfirst_lt t ht]; rfl
    rw [hfind]
    dsimp only
    rw [hdec_round t₀, hfirst_t₀]

/-- **Table 1 (`thm:multi-round-disjoint-first-complexity`, `main.tex:245`)**:
For all `1 ≤ T`, the disjoint multi-round space complexity of `FirstFail` is tightly
`Θ(log(1 + n / T))`: every disjoint `T`-round solver uses at least `⌈log₂(1 + ⌈n / T⌉)⌉`
ancillas, and `partitionedModuloDecrement n T` solves `FirstFail` disjointly with
`⌈log₂(1 + ⌈n / T⌉)⌉ + 1` ancillas. -/
theorem multi_round_disjoint_first_complexity {n T : ℕ} (hT : 1 ≤ T) :
    (∀ S : Strategy n T, S.isDisjoint → S.SolvesTask (@taskFirst n) →
      Nat.clog 2 (1 + ceilDiv n T) ≤ S.spaceBudget) ∧
    (∃ S : Strategy n T, S.isDisjoint ∧ S.SolvesTask (@taskFirst n) ∧
      S.spaceBudget = Nat.clog 2 (1 + ceilDiv n T) + 1) :=
  ⟨fun S hdisj hS =>
      (multi_round_disjoint_exist_lb hT S hdisj (Strategy.solvesTask_exist_of_first hS)).2,
    ⟨partitionedModuloDecrement n T, partitionedModuloDecrement_isDisjoint n T,
      partitionedModuloDecrement_solves_firstFail hT,
      partitionedModuloDecrement_spaceBudget hT⟩⟩

/-- **General multi-round `FirstFail` lower bound (Table 1, `main.tex:246`)**:
From Lemma `lem:reduction` and Lemma `lem:first-packing`, every general `T`-round strategy `S`
(`1 ≤ T`) solving `FirstFail` satisfies
`n / (2 * log₂(1 + √2) * T) ≤ 4 ^ S.spaceBudget`. -/
theorem multi_round_general_first_lb {n T : ℕ} (hT : 1 ≤ T) (S : Strategy n T)
    (hS : S.SolvesTask (@taskFirst n)) :
    (n : ℝ) / (2 * Real.logb 2 (1 + Real.sqrt 2) * (T : ℝ)) ≤ (4 : ℝ) ^ S.spaceBudget := by
  have huts := strategy_to_uts_reduction_first S hS
  have hpack := (first_packing_lb (inducedMultiUTS S) huts).2
  have hsum_le : ∑ t : Fin T,
      ((Fintype.card (Fin (S.rounds t).ancillas → Bool) : ℝ) ^ 2) ≤
      (T : ℝ) * (4 : ℝ) ^ S.spaceBudget := by
    have heach : ∀ t : Fin T,
        ((Fintype.card (Fin (S.rounds t).ancillas → Bool) : ℝ) ^ 2) ≤ (4 : ℝ) ^ S.spaceBudget := by
      intro t
      have hcard : (Fintype.card (Fin (S.rounds t).ancillas → Bool) : ℝ) =
          (2 : ℝ) ^ (S.rounds t).ancillas := by
        simp [Fintype.card_pi]
      rw [hcard]
      calc ((2 : ℝ) ^ (S.rounds t).ancillas) ^ 2
          = ((2 : ℝ) ^ 2) ^ (S.rounds t).ancillas := by rw [← pow_mul, mul_comm, pow_mul]
        _ = (4 : ℝ) ^ (S.rounds t).ancillas := by norm_num
        _ ≤ (4 : ℝ) ^ S.spaceBudget :=
              pow_le_pow_right₀ (by norm_num) (S.ancillas_le_spaceBudget t)
    calc ∑ t : Fin T, ((Fintype.card (Fin (S.rounds t).ancillas → Bool) : ℝ) ^ 2)
        ≤ ∑ _t : Fin T, (4 : ℝ) ^ S.spaceBudget := Finset.sum_le_sum fun t _ => heach t
      _ = (T : ℝ) * (4 : ℝ) ^ S.spaceBudget := by simp
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlog_pos : 0 < Real.logb 2 (1 + Real.sqrt 2) := by
    refine Real.logb_pos (by norm_num) ?_
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hcomb : (n : ℝ) / (2 * Real.logb 2 (1 + Real.sqrt 2)) ≤
      (T : ℝ) * (4 : ℝ) ^ S.spaceBudget := hpack.trans hsum_le
  rw [div_le_iff₀ (by positivity)]
  have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.logb 2 (1 + Real.sqrt 2))).mp hcomb
  linarith

/-- **Table 1 (`thm:multi-round-general-first-complexity`, `main.tex:246`)**:
For all `1 ≤ T`, the general multi-round space complexity of `FirstFail` is tightly
`Θ(log(1 + n / T))`:
- Lower bound: every general `T`-round solver satisfies
  `n / (2 * log₂(1 + √2) * T) ≤ 4 ^ S` (and `1 ≤ S` whenever `1 ≤ n`), so
  `S = Ω(log(1 + n / T))`.
- Upper bound: `partitionedModuloDecrement n T` solves `FirstFail` with
  `S = ⌈log₂(1 + ⌈n / T⌉)⌉ + 1 = O(log(1 + n / T))`. -/
theorem multi_round_general_first_complexity {n T : ℕ} (hT : 1 ≤ T) :
    (∀ S : Strategy n T, S.SolvesTask (@taskFirst n) →
      (n : ℝ) / (2 * Real.logb 2 (1 + Real.sqrt 2) * (T : ℝ)) ≤ (4 : ℝ) ^ S.spaceBudget) ∧
    (∃ S : Strategy n T, S.SolvesTask (@taskFirst n) ∧
      S.spaceBudget = Nat.clog 2 (1 + ceilDiv n T) + 1) :=
  ⟨fun S hS => multi_round_general_first_lb hT S hS,
    ⟨partitionedModuloDecrement n T, partitionedModuloDecrement_solves_firstFail hT,
      partitionedModuloDecrement_spaceBudget hT⟩⟩

end Papers.arxiv_2607_11665
