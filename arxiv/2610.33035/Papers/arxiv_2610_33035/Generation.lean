module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moon Duchin, Kristopher Tapp, "An
   autocomplete model for elections", arXiv:2610.33035 (v1), https://arxiv.org/abs/2610.33035.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33035.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import PaperLib.Probability.RandomWalk.LoopErasedWalk

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Ballot Generation Rules and Raw-Walk Reconstitution Probabilities

This module formalizes the random-walk raw ballot generation process, the deterministic
reconstitution rules (`reject`, `terminate`, `keepFirst`, `lerw`), and the sequential self-avoiding
random walk (`sarw`) from Section 3 of Duchin and Tapp (`arXiv:2610.33035v1`).

## Main declarations

- `RawWalk`, `RawWalk.toList`, `rawWalkOfBallot`, `rawWalkWeight`: finite excursions from `none`
  (`⋆`) on `Option C`, their Markov transition weights, fixed-length tail bounds, and summability.
- `isValidBallotList`, `terminatePrefix`, `keepFirstList`: deterministic ballot processing rules on
  candidate lists, together with `terminateWalk`, `keepFirstWalk`, `lerwWalk` (using
  `List.loopErase`), and `section3_samplePath_example`.
- `rejectBallotProb`, `terminateBallotProb`, `keepFirstBallotProb`, `lerwBallotProb`,
  `sarwBallotProb`: ballot generation probabilities under a succession matrix `M`, together with
  nonnegativity and sum-to-one theorems.

## Source correspondence

- Section 3 (`sec:succession`, items 1–5 and the 3-candidate sample-path example).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33035

open scoped ENNReal

section RawWalks

variable {C : Type*}

/-- A nonempty raw ballot generated between consecutive visits to `none` (`⋆`), represented as a
length index `k` and a sequence of `k + 1` candidates. -/
abbrev RawWalk (C : Type*) := Σ k : ℕ, Fin (k + 1) → C

/-- The list of candidates visited by a raw walk. -/
def RawWalk.toList (w : RawWalk C) : List C :=
  List.ofFn w.2

/-- Definitional unfolding of `RawWalk.toList`. -/
lemma RawWalk.toList_def (w : RawWalk C) : w.toList = List.ofFn w.2 := by
  unfold RawWalk.toList; rfl

@[simp]
lemma RawWalk.length_toList (w : RawWalk C) : w.toList.length = w.1 + 1 := by
  simp [RawWalk.toList_def]

@[simp]
lemma RawWalk.toList_ne_nil (w : RawWalk C) : w.toList ≠ [] := by
  intro h; simpa using congrArg List.length h

/-- Embed a nonempty duplicate-free ballot as a raw walk. -/
def rawWalkOfBallot (σ : NonemptyBallot C) : RawWalk C :=
  ⟨σ.1.length - 1, fun i ↦ σ.1[i.1]'(by
    have hpos : 0 < σ.1.length := List.length_pos_iff.mpr σ.2.2
    omega)⟩

@[simp]
lemma rawWalkOfBallot_fst (σ : NonemptyBallot C) : (rawWalkOfBallot σ).1 = σ.1.length - 1 := by
  unfold rawWalkOfBallot; rfl

@[simp]
lemma rawWalkOfBallot_snd (σ : NonemptyBallot C) (i : Fin ((rawWalkOfBallot σ).1 + 1)) :
    (rawWalkOfBallot σ).2 i = σ.1[i.1]'(by
      have hpos : 0 < σ.1.length := List.length_pos_iff.mpr σ.2.2
      have h1 : (rawWalkOfBallot σ).1 = σ.1.length - 1 := rawWalkOfBallot_fst σ
      omega) := by
  unfold rawWalkOfBallot; rfl

@[simp]
lemma toList_rawWalkOfBallot (σ : NonemptyBallot C) : (rawWalkOfBallot σ).toList = σ.1 := by
  have hpos : 0 < σ.1.length := List.length_pos_iff.mpr σ.2.2
  refine List.ext_getElem (by simp; omega) fun n h1 h2 ↦ ?_
  simp only [RawWalk.toList_def, rawWalkOfBallot, List.getElem_ofFn]

/-- Every duplicate-free raw walk is the image of its ballot under `rawWalkOfBallot`. -/
lemma rawWalkOfBallot_toList_of_nodup (w : RawWalk C) (hw : w.toList.Nodup) :
    rawWalkOfBallot ⟨w.toList, hw, w.toList_ne_nil⟩ = w := by
  rcases w with ⟨k, f⟩
  have hlen : (RawWalk.toList (⟨k, f⟩ : RawWalk C)).length - 1 = k := by simp
  refine Sigma.ext hlen ?_
  refine Function.hfunext (congrArg (fun n ↦ Fin (n + 1)) hlen) fun i j hij ↦ ?_
  have hval : ∀ (m : ℕ), m = k → ∀ (a : Fin (m + 1)) (b : Fin (k + 1)), HEq a b → a.1 = b.1 := by
    rintro m rfl a b hab; exact congrArg Fin.val (eq_of_heq hab)
  simp only [rawWalkOfBallot, RawWalk.toList_def, List.getElem_ofFn]
  congr 1
  exact Fin.ext (hval _ hlen i j hij)

/-- The Markov transition weight of a raw walk `w` under transition matrix `M`. -/
def rawWalkWeight (M : Matrix (Option C) (Option C) ℝ) (w : RawWalk C) : ℝ :=
  M none (some (w.2 0)) *
    (∏ t : Fin w.1, M (some (w.2 t.castSucc)) (some (w.2 t.succ))) *
    M (some (w.2 ⟨w.1, Nat.lt_succ_self w.1⟩)) none

/-- Definitional unfolding of `rawWalkWeight`. -/
lemma rawWalkWeight_def (M : Matrix (Option C) (Option C) ℝ) (w : RawWalk C) :
    rawWalkWeight M w =
      M none (some (w.2 0)) *
        (∏ t : Fin w.1, M (some (w.2 t.castSucc)) (some (w.2 t.succ))) *
        M (some (w.2 ⟨w.1, Nat.lt_succ_self w.1⟩)) none := by
  unfold rawWalkWeight; rfl

/-- Raw walk weights are nonnegative whenever `M` has nonnegative entries. -/
lemma rawWalkWeight_nonneg {M : Matrix (Option C) (Option C) ℝ}
    (hM : ∀ x y, 0 ≤ M x y) (w : RawWalk C) : 0 ≤ rawWalkWeight M w := by
  unfold rawWalkWeight
  exact mul_nonneg (mul_nonneg (hM _ _) (Finset.prod_nonneg fun _ _ ↦ hM _ _)) (hM _ _)

/-- Open walk weight of a `(k + 1)`-candidate prefix starting from `none` before stopping. -/
private def openWalkWeight (M : Matrix (Option C) (Option C) ℝ) (k : ℕ)
    (f : Fin (k + 1) → C) : ℝ :=
  M none (some (f 0)) * (∏ t : Fin k, M (some (f t.castSucc)) (some (f t.succ)))

private lemma openWalkWeight_nonneg {M : Matrix (Option C) (Option C) ℝ}
    (hM : ∀ x y, 0 ≤ M x y) (k : ℕ) (f : Fin (k + 1) → C) : 0 ≤ openWalkWeight M k f :=
  mul_nonneg (hM _ _) (Finset.prod_nonneg fun _ _ ↦ hM _ _)

private lemma openWalkWeight_snoc (M : Matrix (Option C) (Option C) ℝ) (k : ℕ)
    (f : Fin (k + 1) → C) (c : C) :
    openWalkWeight M (k + 1) (Fin.snoc f c) =
      openWalkWeight M k f * M (some (f ⟨k, Nat.lt_succ_self k⟩)) (some c) := by
  unfold openWalkWeight
  have h0 : Fin.snoc (α := fun _ ↦ C) f c 0 = f 0 := by simp
  have hcs : ∀ i : Fin (k + 1), Fin.snoc (α := fun _ ↦ C) f c i.castSucc = f i :=
    fun i ↦ by simp
  have hlast : Fin.snoc (α := fun _ ↦ C) f c (Fin.last (k + 1)) = c := by simp
  rw [h0, Fin.prod_univ_castSucc, mul_assoc]
  congr 1
  have hprod : (∏ t : Fin k, M (some (Fin.snoc (α := fun _ ↦ C) f c t.castSucc.castSucc))
      (some (Fin.snoc (α := fun _ ↦ C) f c t.castSucc.succ))) =
      ∏ t : Fin k, M (some (f t.castSucc)) (some (f t.succ)) :=
    Finset.prod_congr rfl fun t _ ↦ by
      rw [hcs t.castSucc, show t.castSucc.succ = t.succ.castSucc from rfl, hcs t.succ]
  rw [hprod]
  congr 1
  rw [hcs (Fin.last k), show (Fin.last k).succ = Fin.last (k + 1) from rfl, hlast]; rfl

private lemma sum_openWalkWeight_succ_eq [Fintype C] (M : Matrix (Option C) (Option C) ℝ) (k : ℕ) :
    (∑ f : Fin (k + 2) → C, openWalkWeight M (k + 1) f) =
      ∑ f : Fin (k + 1) → C, openWalkWeight M k f *
        ∑ c : C, M (some (f ⟨k, Nat.lt_succ_self k⟩)) (some c) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k + 2) ↦ C)) (openWalkWeight M (k + 1)),
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simpa [Fin.snocEquiv_apply] using openWalkWeight_snoc M k f c

private lemma sum_openWalkWeight_succ [Fintype C] {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (k : ℕ) :
    (∑ f : Fin (k + 2) → C, openWalkWeight M (k + 1) f) =
      (∑ f : Fin (k + 1) → C, openWalkWeight M k f) -
        ∑ f : Fin (k + 1) → C, rawWalkWeight M ⟨k, f⟩ := by
  rw [sum_openWalkWeight_succ_eq]
  have hinner : ∀ f : Fin (k + 1) → C,
      openWalkWeight M k f * (∑ c : C, M (some (f ⟨k, Nat.lt_succ_self k⟩)) (some c)) =
        openWalkWeight M k f - rawWalkWeight M ⟨k, f⟩ := fun f ↦ by
    have hrow := hstoch.2 (some (f ⟨k, Nat.lt_succ_self k⟩))
    rw [Fintype.sum_option] at hrow
    rw [show (∑ c : C, M (some (f ⟨k, Nat.lt_succ_self k⟩)) (some c)) =
        1 - M (some (f ⟨k, Nat.lt_succ_self k⟩)) none by linarith, mul_sub, mul_one]
    rfl
  simp_rw [hinner, Finset.sum_sub_distrib]

private lemma sum_openWalkWeight_zero [Fintype C] (M : Matrix (Option C) (Option C) ℝ) :
    (∑ f : Fin 1 → C, openWalkWeight M 0 f) = ∑ c : C, M none (some c) := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) C).symm (openWalkWeight M 0)]
  refine Finset.sum_congr rfl fun c _ ↦ by simp [openWalkWeight]

private lemma stopping_le_one [Fintype C] [Nonempty C] {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) {ε : ℝ}
    (hε : ∀ i : C, ε ≤ M (some i) none) : ε ≤ 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty C›
  have hrow := hstoch.2 (some i₀)
  rw [Fintype.sum_option] at hrow
  have hnn : 0 ≤ ∑ c : C, M (some i₀) (some c) := Finset.sum_nonneg fun _ _ ↦ hstoch.1 _ _
  linarith [hε i₀]

private lemma sum_openWalkWeight_le [Fintype C] [Nonempty C] {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) {ε : ℝ}
    (hε_le : ∀ i : C, ε ≤ M (some i) none) (k : ℕ) :
    (∑ f : Fin (k + 1) → C, openWalkWeight M k f) ≤ (1 - ε) ^ k := by
  have hε1 : ε ≤ 1 := stopping_le_one hstoch hε_le
  induction k with
  | zero =>
    rw [sum_openWalkWeight_zero, pow_zero]
    have hrow := hstoch.2 none; rw [Fintype.sum_option] at hrow; linarith [hstoch.1 none none]
  | succ k ih =>
    rw [sum_openWalkWeight_succ_eq]
    have hinner : ∀ f : Fin (k + 1) → C,
        openWalkWeight M k f * (∑ c : C, M (some (f ⟨k, Nat.lt_succ_self k⟩)) (some c)) ≤
          openWalkWeight M k f * (1 - ε) := fun f ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (openWalkWeight_nonneg hstoch.1 k f)
      have hrow := hstoch.2 (some (f ⟨k, Nat.lt_succ_self k⟩))
      rw [Fintype.sum_option] at hrow; linarith [hε_le (f ⟨k, Nat.lt_succ_self k⟩)]
    calc
      ∑ f : Fin (k + 1) → C, openWalkWeight M k f * _ ≤
          ∑ f : Fin (k + 1) → C, openWalkWeight M k f * (1 - ε) :=
        Finset.sum_le_sum fun f _ ↦ hinner f
      _ = (∑ f : Fin (k + 1) → C, openWalkWeight M k f) * (1 - ε) := (Finset.sum_mul ..).symm
      _ ≤ (1 - ε) ^ k * (1 - ε) := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hε1)
      _ = (1 - ε) ^ (k + 1) := (pow_succ ..).symm

/-- Geometric tail bound on fixed-length raw walk weights when every candidate has stopping
probability at least `ε`. -/
theorem sum_rawWalkWeight_fixedLen_le [Fintype C] [Nonempty C] {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) {ε : ℝ}
    (hε_le : ∀ i : C, ε ≤ M (some i) none) (k : ℕ) :
    (∑ f : Fin (k + 1) → C, rawWalkWeight M ⟨k, f⟩) ≤ (1 - ε) ^ k := by
  have hsub := sum_openWalkWeight_succ hstoch k
  have hnn : 0 ≤ ∑ f : Fin (k + 2) → C, openWalkWeight M (k + 1) f :=
    Finset.sum_nonneg fun f _ ↦ openWalkWeight_nonneg hstoch.1 (k + 1) f
  linarith [sum_openWalkWeight_le hstoch hε_le k]

private lemma exists_min_stopping_pos [Fintype C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ i : C, ε ≤ M (some i) none := by
  have hstop := ((isTwoSided_iff M).mp htwo).2
  let ε := Finset.univ.inf' Finset.univ_nonempty (fun i : C ↦ M (some i) none)
  have hε : ∀ i : C, ε ≤ M (some i) none := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  exact ⟨ε, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hstop i,
    stopping_le_one hstoch hε, hε⟩

/-- For any row-stochastic matrix `M`, `rawWalkWeight M` is summable over all raw walks (with
total weight at most `1`), without requiring two-sidedness or `M none none = 0`. -/
theorem summable_rawWalkWeight_of_stochastic [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M) :
    Summable (rawWalkWeight M) := by
  let S : ℕ → ℝ := fun k ↦ ∑ f : Fin (k + 1) → C, openWalkWeight M k f
  let W : ℕ → ℝ := fun k ↦ ∑ f : Fin (k + 1) → C, rawWalkWeight M ⟨k, f⟩
  have hW_nn : ∀ k : ℕ, 0 ≤ W k := fun k ↦
    Finset.sum_nonneg fun f _ ↦ rawWalkWeight_nonneg hstoch.1 ⟨k, f⟩
  have hS0_le : S 0 ≤ 1 := by
    have hrow := hstoch.2 none; rw [Fintype.sum_option] at hrow
    rw [show S 0 = ∑ c : C, M none (some c) from sum_openWalkWeight_zero M]
    linarith [hstoch.1 none none]
  have hlen : Summable W := by
    refine summable_of_sum_range_le (c := 1) hW_nn fun N ↦ ?_
    have hW_eq : ∀ k, W k = S k - S (k + 1) := fun k ↦ by
      linarith [sum_openWalkWeight_succ hstoch k]
    simp_rw [hW_eq]
    rw [Finset.sum_range_sub' S N]
    have hSN_nn : 0 ≤ S N := Finset.sum_nonneg fun f _ ↦ openWalkWeight_nonneg hstoch.1 N f
    linarith
  refine (summable_sigma_of_nonneg (rawWalkWeight_nonneg hstoch.1)).mpr
    ⟨fun k ↦ (hasSum_fintype _).summable, ?_⟩
  simpa only [tsum_fintype] using hlen

/-- Under a row-stochastic two-sided matrix, `rawWalkWeight M` is summable over all raw walks. -/
theorem summable_rawWalkWeight [Fintype C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (_htwo : IsTwoSided M) : Summable (rawWalkWeight M) :=
  summable_rawWalkWeight_of_stochastic hstoch

/-- Under a row-stochastic two-sided matrix with `M none none = 0`, the total weight of all
nonempty raw walks equals `1`. -/
theorem tsum_rawWalkWeight_eq_one [Fintype C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hstar : M none none = 0) :
    ∑' w : RawWalk C, rawWalkWeight M w = 1 := by
  obtain ⟨ε, hε0, hε1, hε_le⟩ := exists_min_stopping_pos hstoch htwo
  let S : ℕ → ℝ := fun k ↦ ∑ f : Fin (k + 1) → C, openWalkWeight M k f
  let W : ℕ → ℝ := fun k ↦ ∑ f : Fin (k + 1) → C, rawWalkWeight M ⟨k, f⟩
  have hS0 : S 0 = 1 := by
    have hrow := hstoch.2 none; rw [Fintype.sum_option, hstar, zero_add] at hrow
    rw [show S 0 = ∑ c : C, M none (some c) from sum_openWalkWeight_zero M, hrow]
  have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range N, W k = 1 - S N := fun N ↦ by
    have hW_eq : ∀ k, W k = S k - S (k + 1) := fun k ↦ by
      linarith [sum_openWalkWeight_succ hstoch k]
    simp_rw [hW_eq]; rw [Finset.sum_range_sub' S N, hS0]
  have hS_tendsto : Filter.Tendsto S Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hε1) (by linarith))
      (fun k ↦ Finset.sum_nonneg fun f _ ↦ openWalkWeight_nonneg hstoch.1 k f)
      (sum_openWalkWeight_le hstoch hε_le)
  have hW_hasSum : HasSum W 1 := by
    refine (hasSum_iff_tendsto_nat_of_nonneg
      (fun k ↦ Finset.sum_nonneg fun f _ ↦ rawWalkWeight_nonneg hstoch.1 _) 1).mpr ?_
    rw [show (fun n : ℕ ↦ ∑ k ∈ Finset.range n, W k) = fun n ↦ 1 - S n from funext hpartial]
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hS_tendsto
  rw [(summable_rawWalkWeight hstoch htwo).tsum_sigma' (fun k ↦ (hasSum_fintype _).summable)]
  simp only [tsum_fintype]; exact hW_hasSum.tsum_eq

end RawWalks

section DeterministicRules

variable {C : Type*}

/-- Validity predicate for `reject`: a ballot list is valid iff it is nonempty and
duplicate-free. -/
def isValidBallotList (l : List C) : Prop :=
  l.Nodup ∧ l ≠ []

@[simp]
lemma isValidBallotList_iff (l : List C) : isValidBallotList l ↔ l.Nodup ∧ l ≠ [] := by
  unfold isValidBallotList; rfl

instance instDecidableIsValidBallotList [DecidableEq C] (l : List C) :
    Decidable (isValidBallotList l) :=
  inferInstanceAs (Decidable (l.Nodup ∧ l ≠ []))

/-- Auxiliary accumulator for `terminatePrefix`, stopping at the first candidate in `seen`. -/
def terminatePrefixAux [DecidableEq C] (seen : List C) : List C → List C
  | [] => []
  | x :: xs => if x ∈ seen then [] else x :: terminatePrefixAux (x :: seen) xs

/-- The `terminate` rule: take the longest duplicate-free prefix of a raw candidate list, stopping
immediately before the first repeated candidate. -/
def terminatePrefix [DecidableEq C] (l : List C) : List C :=
  terminatePrefixAux [] l

/-- Definitional unfolding of `terminatePrefix`. -/
lemma terminatePrefix_def [DecidableEq C] (l : List C) :
    terminatePrefix l = terminatePrefixAux [] l := by
  unfold terminatePrefix; rfl

@[simp]
lemma terminatePrefixAux_nil [DecidableEq C] (seen : List C) :
    terminatePrefixAux seen [] = [] := by
  unfold terminatePrefixAux; rfl

@[simp]
lemma terminatePrefixAux_cons [DecidableEq C] (seen : List C) (x : C) (xs : List C) :
    terminatePrefixAux seen (x :: xs) =
      if x ∈ seen then [] else x :: terminatePrefixAux (x :: seen) xs := by
  rw [terminatePrefixAux]

private lemma mem_terminatePrefixAux_not_mem [DecidableEq C] (seen l : List C) {y : C}
    (hy : y ∈ terminatePrefixAux seen l) : y ∉ seen := by
  induction l generalizing seen with
  | nil => simp at hy
  | cons x xs ih =>
    simp only [terminatePrefixAux_cons] at hy
    split_ifs at hy with hx
    · simp at hy
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact (not_or.mp (List.mem_cons.not.mp (ih (x :: seen) hy'))).2

private lemma terminatePrefixAux_nodup [DecidableEq C] (seen l : List C) :
    (terminatePrefixAux seen l).Nodup := by
  induction l generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [terminatePrefixAux_cons]
    split_ifs with hx
    · exact List.nodup_nil
    · exact List.nodup_cons.mpr ⟨fun h ↦
        mem_terminatePrefixAux_not_mem (x :: seen) xs h (List.mem_cons_self ..), ih (x :: seen)⟩

/-- The output of `terminatePrefix` is always duplicate-free. -/
lemma terminatePrefix_nodup [DecidableEq C] (l : List C) : (terminatePrefix l).Nodup :=
  terminatePrefixAux_nodup [] l

/-- The output of `terminatePrefix` is nonempty whenever the input list is nonempty. -/
lemma terminatePrefix_ne_nil [DecidableEq C] {l : List C} (hl : l ≠ []) :
    terminatePrefix l ≠ [] := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs => simp [terminatePrefix_def]

/-- `terminatePrefix` preserves the first candidate of a list. -/
lemma terminatePrefix_head? [DecidableEq C] (l : List C) :
    (terminatePrefix l).head? = l.head? := by
  cases l <;> simp [terminatePrefix_def]

private lemma terminatePrefixAux_of_nodup [DecidableEq C] {seen l : List C}
    (hl : l.Nodup) (hdisj : ∀ y ∈ l, y ∉ seen) : terminatePrefixAux seen l = l := by
  induction l generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [terminatePrefixAux_cons, hdisj x (List.mem_cons_self ..), ↓reduceIte,
      List.cons.injEq, true_and]
    refine ih (List.nodup_cons.mp hl).2 fun y hy ↦ List.mem_cons.not.mpr (not_or.mpr
      ⟨fun heq ↦ (List.nodup_cons.mp hl).1 (heq ▸ hy), hdisj y (List.mem_cons_of_mem x hy)⟩)

/-- `terminatePrefix` acts as the identity on duplicate-free lists. -/
lemma terminatePrefix_of_nodup [DecidableEq C] {l : List C} (hl : l.Nodup) :
    terminatePrefix l = l :=
  terminatePrefixAux_of_nodup hl (by simp)

/-- Apply the `terminate` rule to a raw walk to obtain a nonempty ballot. -/
def terminateWalk [DecidableEq C] (w : RawWalk C) : NonemptyBallot C :=
  ⟨terminatePrefix w.toList, terminatePrefix_nodup w.toList, terminatePrefix_ne_nil w.toList_ne_nil⟩

@[simp]
lemma coe_terminateWalk [DecidableEq C] (w : RawWalk C) :
    (terminateWalk w).1 = terminatePrefix w.toList := by
  unfold terminateWalk; rfl

/-- Auxiliary accumulator for `keepFirstList`, skipping candidates already in `seen`. -/
def keepFirstAux [DecidableEq C] (seen : List C) : List C → List C
  | [] => []
  | x :: xs => if x ∈ seen then keepFirstAux seen xs else x :: keepFirstAux (x :: seen) xs

/-- The `keepFirst` rule: retain only the first occurrence of each candidate in left-to-right
order. -/
def keepFirstList [DecidableEq C] (l : List C) : List C :=
  keepFirstAux [] l

/-- Definitional unfolding of `keepFirstList`. -/
lemma keepFirstList_def [DecidableEq C] (l : List C) :
    keepFirstList l = keepFirstAux [] l := by
  unfold keepFirstList; rfl

@[simp]
lemma keepFirstAux_nil [DecidableEq C] (seen : List C) : keepFirstAux seen [] = [] := by
  unfold keepFirstAux; rfl

@[simp]
lemma keepFirstAux_cons [DecidableEq C] (seen : List C) (x : C) (xs : List C) :
    keepFirstAux seen (x :: xs) =
      if x ∈ seen then keepFirstAux seen xs else x :: keepFirstAux (x :: seen) xs := by
  rw [keepFirstAux]

private lemma mem_keepFirstAux_iff [DecidableEq C] (seen l : List C) (y : C) :
    y ∈ keepFirstAux seen l ↔ y ∈ l ∧ y ∉ seen := by
  induction l generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [keepFirstAux_cons]
    split_ifs with hx
    · rw [ih, List.mem_cons]
      exact ⟨fun ⟨hy, hn⟩ ↦ ⟨Or.inr hy, hn⟩,
        fun ⟨hxy, hn⟩ ↦ ⟨hxy.resolve_left (fun h ↦ hn (h ▸ hx)), hn⟩⟩
    · simp only [List.mem_cons, ih, not_or]
      constructor
      · rintro (rfl | ⟨hy, _, hn⟩)
        · exact ⟨Or.inl rfl, hx⟩
        · exact ⟨Or.inr hy, hn⟩
      · rintro ⟨rfl | hy, hn⟩
        · exact Or.inl rfl
        · by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr ⟨hy, hyx, hn⟩

/-- `keepFirstList` contains exactly the same candidates as the input list. -/
lemma mem_keepFirstList_iff [DecidableEq C] (l : List C) (y : C) :
    y ∈ keepFirstList l ↔ y ∈ l := by
  simp [keepFirstList_def, mem_keepFirstAux_iff]

private lemma keepFirstAux_nodup [DecidableEq C] (seen l : List C) :
    (keepFirstAux seen l).Nodup := by
  induction l generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [keepFirstAux_cons]
    split_ifs with hx
    · exact ih seen
    · exact List.nodup_cons.mpr ⟨by rw [mem_keepFirstAux_iff]; simp, ih (x :: seen)⟩

/-- The output of `keepFirstList` is always duplicate-free. -/
lemma keepFirstList_nodup [DecidableEq C] (l : List C) : (keepFirstList l).Nodup :=
  keepFirstAux_nodup [] l

/-- The output of `keepFirstList` is nonempty whenever the input list is nonempty. -/
lemma keepFirstList_ne_nil [DecidableEq C] {l : List C} (hl : l ≠ []) :
    keepFirstList l ≠ [] := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs => simp [keepFirstList_def]

/-- `keepFirstList` preserves the first candidate of a list. -/
lemma keepFirstList_head? [DecidableEq C] (l : List C) :
    (keepFirstList l).head? = l.head? := by
  cases l <;> simp [keepFirstList_def]

private lemma keepFirstAux_of_nodup [DecidableEq C] {seen l : List C}
    (hl : l.Nodup) (hdisj : ∀ y ∈ l, y ∉ seen) : keepFirstAux seen l = l := by
  induction l generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [keepFirstAux_cons, hdisj x (List.mem_cons_self ..), ↓reduceIte,
      List.cons.injEq, true_and]
    refine ih (List.nodup_cons.mp hl).2 fun y hy ↦ List.mem_cons.not.mpr (not_or.mpr
      ⟨fun heq ↦ (List.nodup_cons.mp hl).1 (heq ▸ hy), hdisj y (List.mem_cons_of_mem x hy)⟩)

/-- `keepFirstList` acts as the identity on duplicate-free lists. -/
lemma keepFirstList_of_nodup [DecidableEq C] {l : List C} (hl : l.Nodup) :
    keepFirstList l = l :=
  keepFirstAux_of_nodup hl (by simp)

/-- Apply the `keepFirst` rule to a raw walk to obtain a nonempty ballot. -/
def keepFirstWalk [DecidableEq C] (w : RawWalk C) : NonemptyBallot C :=
  ⟨keepFirstList w.toList, keepFirstList_nodup w.toList, keepFirstList_ne_nil w.toList_ne_nil⟩

@[simp]
lemma coe_keepFirstWalk [DecidableEq C] (w : RawWalk C) :
    (keepFirstWalk w).1 = keepFirstList w.toList := by
  unfold keepFirstWalk; rfl

/-- Apply the `lerw` rule (`List.loopErase` from
`PaperLib.Probability.RandomWalk.LoopErasedWalk`) to a raw walk to obtain a nonempty ballot. -/
def lerwWalk [DecidableEq C] (w : RawWalk C) : NonemptyBallot C :=
  ⟨w.toList.loopErase, List.nodup_loopErase w.toList,
    List.loopErase_ne_nil_of_ne_nil w.toList_ne_nil⟩

@[simp]
lemma coe_lerwWalk [DecidableEq C] (w : RawWalk C) : (lerwWalk w).1 = w.toList.loopErase := by
  unfold lerwWalk; rfl

/-- Verification of the Section 3 sample-path example on `Fin 3` (`0 = A`, `1 = B`, `2 = C`) for
the three raw walks `[0, 1, 0, 2]`, `[0, 2, 1]`, and `[2, 1, 0, 2, 1, 0, 1]`. -/
theorem section3_samplePath_example :
    ¬ isValidBallotList ([0, 1, 0, 2] : List (Fin 3)) ∧
    isValidBallotList ([0, 2, 1] : List (Fin 3)) ∧
    ¬ isValidBallotList ([2, 1, 0, 2, 1, 0, 1] : List (Fin 3)) ∧
    terminatePrefix ([0, 1, 0, 2] : List (Fin 3)) = [0, 1] ∧
    terminatePrefix ([0, 2, 1] : List (Fin 3)) = [0, 2, 1] ∧
    terminatePrefix ([2, 1, 0, 2, 1, 0, 1] : List (Fin 3)) = [2, 1, 0] ∧
    keepFirstList ([0, 1, 0, 2] : List (Fin 3)) = [0, 1, 2] ∧
    keepFirstList ([0, 2, 1] : List (Fin 3)) = [0, 2, 1] ∧
    keepFirstList ([2, 1, 0, 2, 1, 0, 1] : List (Fin 3)) = [2, 1, 0] ∧
    ([0, 1, 0, 2] : List (Fin 3)).loopErase = [0, 2] ∧
    ([0, 2, 1] : List (Fin 3)).loopErase = [0, 2, 1] ∧
    ([2, 1, 0, 2, 1, 0, 1] : List (Fin 3)).loopErase = [2, 1] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_⟩ <;>
    simp [List.loopErase_def]

end DeterministicRules

section BallotProbabilities

variable {C : Type*}

/-- Ballot probability under `reject`: normalized weight of `rawWalkOfBallot σ` among valid
duplicate-free ballots. -/
noncomputable def rejectBallotProb [Fintype C] (M : Matrix (Option C) (Option C) ℝ)
    (σ : NonemptyBallot C) : ℝ :=
  rawWalkWeight M (rawWalkOfBallot σ) /
    ∑ τ : NonemptyBallot C, rawWalkWeight M (rawWalkOfBallot τ)

/-- Definitional unfolding of `rejectBallotProb`. -/
lemma rejectBallotProb_def [Fintype C] (M : Matrix (Option C) (Option C) ℝ)
    (σ : NonemptyBallot C) :
    rejectBallotProb M σ = rawWalkWeight M (rawWalkOfBallot σ) /
      ∑ τ : NonemptyBallot C, rawWalkWeight M (rawWalkOfBallot τ) := by
  unfold rejectBallotProb; rfl

/-- Ballot probability under `terminate`: total raw walk weight of the `terminateWalk` fiber of
`σ`. -/
noncomputable def terminateBallotProb [DecidableEq C] (M : Matrix (Option C) (Option C) ℝ)
    (σ : NonemptyBallot C) : ℝ :=
  ∑' w : RawWalk C, if terminateWalk w = σ then rawWalkWeight M w else 0

/-- Definitional unfolding of `terminateBallotProb`. -/
lemma terminateBallotProb_def [DecidableEq C] (M : Matrix (Option C) (Option C) ℝ)
    (σ : NonemptyBallot C) :
    terminateBallotProb M σ =
      ∑' w : RawWalk C, if terminateWalk w = σ then rawWalkWeight M w else 0 := by
  unfold terminateBallotProb; rfl

/-- Ballot probability under `keepFirst`: total raw walk weight of the `keepFirstWalk` fiber of
`σ`. -/
noncomputable def keepFirstBallotProb [DecidableEq C] (M : Matrix (Option C) (Option C) ℝ)
    (σ : NonemptyBallot C) : ℝ :=
  ∑' w : RawWalk C, if keepFirstWalk w = σ then rawWalkWeight M w else 0

/-- Definitional unfolding of `keepFirstBallotProb`. -/
lemma keepFirstBallotProb_def [DecidableEq C] (M : Matrix (Option C) (Option C) ℝ)
    (σ : NonemptyBallot C) :
    keepFirstBallotProb M σ =
      ∑' w : RawWalk C, if keepFirstWalk w = σ then rawWalkWeight M w else 0 := by
  unfold keepFirstBallotProb; rfl

/-- Ballot probability under `lerw`: total raw walk weight of the `lerwWalk` fiber of `σ`. -/
noncomputable def lerwBallotProb [DecidableEq C] (M : Matrix (Option C) (Option C) ℝ)
    (σ : NonemptyBallot C) : ℝ :=
  ∑' w : RawWalk C, if lerwWalk w = σ then rawWalkWeight M w else 0

/-- Definitional unfolding of `lerwBallotProb`. -/
lemma lerwBallotProb_def [DecidableEq C] (M : Matrix (Option C) (Option C) ℝ)
    (σ : NonemptyBallot C) :
    lerwBallotProb M σ =
      ∑' w : RawWalk C, if lerwWalk w = σ then rawWalkWeight M w else 0 := by
  unfold lerwBallotProb; rfl

/-- Total transition weight from `x` to `{none} ∪ (C \ V)` under `sarw`. -/
def sarwAvailMass [Fintype C] [DecidableEq C] (M : Matrix (Option C) (Option C) ℝ)
    (x : Option C) (V : Finset C) : ℝ :=
  M x none + ∑ c ∈ Finset.univ \ V, M x (some c)

/-- Definitional unfolding of `sarwAvailMass`. -/
lemma sarwAvailMass_def [Fintype C] [DecidableEq C] (M : Matrix (Option C) (Option C) ℝ)
    (x : Option C) (V : Finset C) :
    sarwAvailMass M x V = M x none + ∑ c ∈ Finset.univ \ V, M x (some c) := by
  unfold sarwAvailMass; rfl

/-- Sequential self-avoiding transition product from state `x` with visited set `V` along suffix
`l`. -/
noncomputable def sarwAux [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (x : Option C) (V : Finset C) : List C → ℝ
  | [] => if sarwAvailMass M x V = 0 then 1 else M x none / sarwAvailMass M x V
  | y :: ys =>
    if y ∈ V then 0
    else (M x (some y) / sarwAvailMass M x V) * sarwAux M (some y) (insert y V) ys

@[simp]
lemma sarwAux_nil [Fintype C] [DecidableEq C] (M : Matrix (Option C) (Option C) ℝ)
    (x : Option C) (V : Finset C) :
    sarwAux M x V [] =
      if sarwAvailMass M x V = 0 then 1 else M x none / sarwAvailMass M x V := by
  unfold sarwAux; rfl

@[simp]
lemma sarwAux_cons [Fintype C] [DecidableEq C] (M : Matrix (Option C) (Option C) ℝ)
    (x : Option C) (V : Finset C) (y : C) (ys : List C) :
    sarwAux M x V (y :: ys) =
      if y ∈ V then 0
      else (M x (some y) / sarwAvailMass M x V) * sarwAux M (some y) (insert y V) ys := by
  rw [sarwAux]

/-- Ballot probability under `sarw`: sequential self-avoiding transition product along `σ.1`. -/
noncomputable def sarwBallotProb [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (σ : NonemptyBallot C) : ℝ :=
  sarwAux M none ∅ σ.1

/-- Definitional unfolding of `sarwBallotProb`. -/
lemma sarwBallotProb_def [Fintype C] [DecidableEq C]
    (M : Matrix (Option C) (Option C) ℝ) (σ : NonemptyBallot C) :
    sarwBallotProb M σ = sarwAux M none ∅ σ.1 := by
  unfold sarwBallotProb; rfl

/-- The length-1 bullet vote `[i]` as a `NonemptyBallot C`. -/
def bulletBallot (i : C) : NonemptyBallot C :=
  ⟨[i], List.nodup_singleton i, List.cons_ne_nil i []⟩

@[simp]
lemma bulletBallot_val (i : C) : (bulletBallot i).1 = [i] := by
  unfold bulletBallot; rfl

private instance instNonemptyBallot [Nonempty C] : Nonempty (NonemptyBallot C) :=
  ⟨bulletBallot (Classical.arbitrary C)⟩

/-- Raw walk transition weight of a bullet vote `[i]`. -/
lemma rawWalkWeight_bulletBallot (M : Matrix (Option C) (Option C) ℝ) (i : C) :
    rawWalkWeight M (rawWalkOfBallot (bulletBallot i)) = M none (some i) * M (some i) none := by
  unfold rawWalkWeight rawWalkOfBallot bulletBallot; simp

/-- Under a nonnegative two-sided matrix `M`, the total raw weight of valid ballots is positive. -/
lemma validBallotSum_pos [Fintype C] [Nonempty C] {M : Matrix (Option C) (Option C) ℝ}
    (hM : ∀ x y, 0 ≤ M x y) (htwo : IsTwoSided M) :
    0 < ∑ τ : NonemptyBallot C, rawWalkWeight M (rawWalkOfBallot τ) := by
  obtain ⟨c₀⟩ := ‹Nonempty C›
  have htwo' := (isTwoSided_iff M).mp htwo
  refine lt_of_lt_of_le
    (by rw [rawWalkWeight_bulletBallot]; exact mul_pos (htwo'.1 c₀) (htwo'.2 c₀))
    (Finset.single_le_sum (fun τ _ ↦ rawWalkWeight_nonneg hM (rawWalkOfBallot τ))
      (Finset.mem_univ (bulletBallot c₀)))

lemma rejectBallotProb_nonneg [Fintype C] {M : Matrix (Option C) (Option C) ℝ}
    (hM : ∀ x y, 0 ≤ M x y) (σ : NonemptyBallot C) : 0 ≤ rejectBallotProb M σ := by
  unfold rejectBallotProb
  exact div_nonneg (rawWalkWeight_nonneg hM _)
    (Finset.sum_nonneg fun _ _ ↦ rawWalkWeight_nonneg hM _)

theorem sum_rejectBallotProb_eq_one [Fintype C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ∀ x y, 0 ≤ M x y) (htwo : IsTwoSided M) :
    ∑ σ : NonemptyBallot C, rejectBallotProb M σ = 1 := by
  simp only [rejectBallotProb_def, ← Finset.sum_div]
  exact div_self (validBallotSum_pos hM htwo).ne'

/-- Summability of raw walk weights restricted to any fiber of a rule `φ` under any row-stochastic
matrix `M`. -/
lemma summable_rawWalkWeight_fiber_of_stochastic [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (φ : RawWalk C → NonemptyBallot C) (σ : NonemptyBallot C) :
    Summable (fun w : RawWalk C ↦ if φ w = σ then rawWalkWeight M w else 0) :=
  Summable.of_nonneg_of_le
    (fun w ↦ by split_ifs <;> [exact rawWalkWeight_nonneg hstoch.1 w; exact le_rfl])
    (fun w ↦ by split_ifs <;> [exact le_rfl; exact rawWalkWeight_nonneg hstoch.1 w])
    (summable_rawWalkWeight_of_stochastic hstoch)

/-- Summability of raw walk weights restricted to any fiber of a rule `φ`. -/
lemma summable_rawWalkWeight_fiber [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (_htwo : IsTwoSided M) (φ : RawWalk C → NonemptyBallot C) (σ : NonemptyBallot C) :
    Summable (fun w : RawWalk C ↦ if φ w = σ then rawWalkWeight M w else 0) :=
  summable_rawWalkWeight_fiber_of_stochastic hstoch φ σ

private lemma tsum_fiber_nonneg [DecidableEq C] {M : Matrix (Option C) (Option C) ℝ}
    (hM : ∀ x y, 0 ≤ M x y) (φ : RawWalk C → NonemptyBallot C) (σ : NonemptyBallot C) :
    0 ≤ ∑' w : RawWalk C, if φ w = σ then rawWalkWeight M w else 0 :=
  tsum_nonneg fun w ↦ by split_ifs <;> [exact rawWalkWeight_nonneg hM w; exact le_rfl]

/-- Total fiber sum equals `1` whenever `M` is row-stochastic and total raw-walk weight is `1`. -/
lemma tsum_fiber_eq_one_of_tsum_eq_one [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1) (φ : RawWalk C → NonemptyBallot C) :
    ∑ σ : NonemptyBallot C, (∑' w : RawWalk C, if φ w = σ then rawWalkWeight M w else 0) = 1 := by
  rw [← Summable.tsum_finsetSum fun σ _ ↦ summable_rawWalkWeight_fiber_of_stochastic hstoch φ σ]
  simp_rw [show ∀ w : RawWalk C,
      (∑ σ : NonemptyBallot C, if φ w = σ then rawWalkWeight M w else 0) = rawWalkWeight M w
    from fun w ↦ by simp]
  exact htot

private lemma tsum_fiber_eq_one [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ}
    (hstoch : ProbabilityTheory.IsStochasticMatrix M) (htwo : IsTwoSided M)
    (hstar : M none none = 0) (φ : RawWalk C → NonemptyBallot C) :
    ∑ σ : NonemptyBallot C, (∑' w : RawWalk C, if φ w = σ then rawWalkWeight M w else 0) = 1 :=
  tsum_fiber_eq_one_of_tsum_eq_one hstoch (tsum_rawWalkWeight_eq_one hstoch htwo hstar) φ

lemma terminateBallotProb_nonneg [DecidableEq C] {M : Matrix (Option C) (Option C) ℝ}
    (hM : ∀ x y, 0 ≤ M x y) (σ : NonemptyBallot C) : 0 ≤ terminateBallotProb M σ :=
  tsum_fiber_nonneg hM terminateWalk σ

theorem sum_terminateBallotProb_eq_one [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hstar : M none none = 0) :
    ∑ σ : NonemptyBallot C, terminateBallotProb M σ = 1 :=
  tsum_fiber_eq_one hstoch htwo hstar terminateWalk

lemma sum_terminateBallotProb_eq_one_of_tsum_eq_one [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1) :
    ∑ σ : NonemptyBallot C, terminateBallotProb M σ = 1 :=
  tsum_fiber_eq_one_of_tsum_eq_one hstoch htot terminateWalk

lemma keepFirstBallotProb_nonneg [DecidableEq C] {M : Matrix (Option C) (Option C) ℝ}
    (hM : ∀ x y, 0 ≤ M x y) (σ : NonemptyBallot C) : 0 ≤ keepFirstBallotProb M σ :=
  tsum_fiber_nonneg hM keepFirstWalk σ

theorem sum_keepFirstBallotProb_eq_one [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hstar : M none none = 0) :
    ∑ σ : NonemptyBallot C, keepFirstBallotProb M σ = 1 :=
  tsum_fiber_eq_one hstoch htwo hstar keepFirstWalk

lemma sum_keepFirstBallotProb_eq_one_of_tsum_eq_one [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1) :
    ∑ σ : NonemptyBallot C, keepFirstBallotProb M σ = 1 :=
  tsum_fiber_eq_one_of_tsum_eq_one hstoch htot keepFirstWalk

lemma lerwBallotProb_nonneg [DecidableEq C] {M : Matrix (Option C) (Option C) ℝ}
    (hM : ∀ x y, 0 ≤ M x y) (σ : NonemptyBallot C) : 0 ≤ lerwBallotProb M σ :=
  tsum_fiber_nonneg hM lerwWalk σ

theorem sum_lerwBallotProb_eq_one [Fintype C] [DecidableEq C] [Nonempty C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htwo : IsTwoSided M) (hstar : M none none = 0) :
    ∑ σ : NonemptyBallot C, lerwBallotProb M σ = 1 :=
  tsum_fiber_eq_one hstoch htwo hstar lerwWalk

lemma sum_lerwBallotProb_eq_one_of_tsum_eq_one [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (htot : ∑' w : RawWalk C, rawWalkWeight M w = 1) :
    ∑ σ : NonemptyBallot C, lerwBallotProb M σ = 1 :=
  tsum_fiber_eq_one_of_tsum_eq_one hstoch htot lerwWalk

private lemma sarwAvailMass_nonneg [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hM : ∀ x y, 0 ≤ M x y) (x : Option C) (V : Finset C) :
    0 ≤ sarwAvailMass M x V := add_nonneg (hM _ _) (Finset.sum_nonneg fun _ _ ↦ hM _ _)

private lemma sarwAux_nonneg [Fintype C] [DecidableEq C] {M : Matrix (Option C) (Option C) ℝ}
    (hM : ∀ x y, 0 ≤ M x y) (x : Option C) (V : Finset C) (l : List C) :
    0 ≤ sarwAux M x V l := by
  induction l generalizing x V with
  | nil =>
    simp only [sarwAux_nil]
    split_ifs <;> [exact zero_le_one; exact div_nonneg (hM _ _) (sarwAvailMass_nonneg hM x V)]
  | cons y ys ih =>
    simp only [sarwAux_cons]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (div_nonneg (hM _ _) (sarwAvailMass_nonneg hM x V)) (ih _ _)

lemma sarwBallotProb_nonneg [Fintype C] [DecidableEq C] {M : Matrix (Option C) (Option C) ℝ}
    (hM : ∀ x y, 0 ≤ M x y) (σ : NonemptyBallot C) : 0 ≤ sarwBallotProb M σ :=
  sarwAux_nonneg hM none ∅ σ.1

/-- Total `sarw` continuation weight from state `x` over all valid suffixes avoiding `V` is `1`. -/
lemma sum_sarwAux_eq_one [Fintype C] [DecidableEq C] {M : Matrix (Option C) (Option C) ℝ}
    (hM : ∀ x y, 0 ≤ M x y) (n : ℕ) :
    ∀ (x : Option C) (V : Finset C), (Finset.univ \ V).card = n →
      ∑ b : Ballot C, (if ∀ c ∈ b.1, c ∉ V then sarwAux M x V b.1 else 0) = 1 := by
  induction n with
  | zero =>
    intro x V hcard
    have hemp : Finset.univ \ V = ∅ := Finset.card_eq_zero.mp hcard
    have hV : ∀ c : C, c ∈ V := fun c ↦ by
      by_contra hc
      exact Finset.notMem_empty c (hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩)
    let b0 : Ballot C := ⟨[], List.nodup_nil⟩
    rw [Finset.sum_eq_single b0]
    · simp only [b0, List.not_mem_nil, IsEmpty.forall_iff, implies_true, ↓reduceIte, sarwAux_nil]
      split_ifs with h0
      · rfl
      · have hm_eq : sarwAvailMass M x V = M x none := by simp [sarwAvailMass, hemp]
        rw [hm_eq] at h0 ⊢; exact div_self h0
    · intro b _ hbne
      obtain ⟨y, _, hy_eq⟩ := List.exists_cons_of_ne_nil (fun h ↦ hbne (Subtype.ext h))
      simp [show ¬ ∀ c ∈ b.1, c ∉ V from fun h ↦ h y (by rw [hy_eq]; simp) (hV y)]
    · intro hmem; exact absurd (Finset.mem_univ b0) hmem
  | succ n ih =>
    intro x V hcard
    let b0 : Ballot C := ⟨[], List.nodup_nil⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b0),
      show (if ∀ c ∈ b0.1, c ∉ V then sarwAux M x V b0.1 else 0) =
        if sarwAvailMass M x V = 0 then 1 else M x none / sarwAvailMass M x V by
        simp [b0, sarwAux_nil]]
    let s := (Finset.univ.erase b0).filter (fun b : Ballot C ↦ ∀ c ∈ b.1, c ∉ V)
    let t := ((Finset.univ \ V) ×ˢ (Finset.univ : Finset (Ballot C))).filter
      (fun p : C × Ballot C ↦ ∀ c ∈ p.2.1, c ∉ insert p.1 V)
    have hbij : ∑ p ∈ t, (M x (some p.1) / sarwAvailMass M x V) *
        sarwAux M (some p.1) (insert p.1 V) p.2.1 = ∑ b ∈ s, sarwAux M x V b.1 := by
      refine Finset.sum_bij (fun p hp ↦ (⟨p.1 :: p.2.1, List.nodup_cons.mpr
        ⟨fun hm ↦ (Finset.mem_filter.mp hp).2 p.1 hm (Finset.mem_insert_self ..),
          p.2.2⟩⟩ : Ballot C)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp_mem, hp_cond⟩ := Finset.mem_filter.mp hp
        have hyV : p.1 ∉ V := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp_mem).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h ↦ List.cons_ne_nil p.1 p.2.1 (congrArg Subtype.val h), Finset.mem_univ _⟩, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hyV
        · exact fun hcV ↦ hp_cond c hc' (Finset.mem_insert_of_mem hcV)
      · intro p₁ _ p₂ _ heq
        have hl : p₁.1 :: p₁.2.1 = p₂.1 :: p₂.2.1 := congrArg Subtype.val heq
        simp only [List.cons.injEq] at hl; exact Prod.ext hl.1 (Subtype.ext hl.2)
      · intro b hb
        obtain ⟨hb_erase, hb_cond⟩ := Finset.mem_filter.mp hb
        obtain ⟨y, ys, hy_eq⟩ := List.exists_cons_of_ne_nil
          (fun h ↦ (Finset.mem_erase.mp hb_erase).1 (Subtype.ext h))
        have hnd : (y :: ys).Nodup := hy_eq ▸ b.2
        refine ⟨(y, ⟨ys, (List.nodup_cons.mp hnd).2⟩), ?_, Subtype.ext hy_eq.symm⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ y, hb_cond y (by rw [hy_eq]; simp)⟩, Finset.mem_univ _⟩, ?_⟩
        intro c hc
        exact Finset.mem_insert.not.mpr (not_or.mpr
          ⟨fun heq ↦ (List.nodup_cons.mp hnd).1 (by dsimp at heq; exact heq ▸ hc),
            hb_cond c (by rw [hy_eq]; exact List.mem_cons_of_mem y hc)⟩)
      · intro p hp
        simp [(Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2]
    have hsum_t : (∑ p ∈ t, (M x (some p.1) / sarwAvailMass M x V) *
        sarwAux M (some p.1) (insert p.1 V) p.2.1) =
        ∑ y ∈ Finset.univ \ V, (M x (some y) / sarwAvailMass M x V) *
          ∑ b' : Ballot C,
            if ∀ c ∈ b'.1, c ∉ insert y V then sarwAux M (some y) (insert y V) b'.1 else 0 := by
      simp only [t, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
      split_ifs <;> ring
    have hinner : ∀ y ∈ Finset.univ \ V,
        (M x (some y) / sarwAvailMass M x V) *
          (∑ b' : Ballot C, if ∀ c ∈ b'.1, c ∉ insert y V then
            sarwAux M (some y) (insert y V) b'.1 else 0) =
          M x (some y) / sarwAvailMass M x V := fun y hy ↦ by
      have hsub : Finset.univ \ insert y V = (Finset.univ \ V).erase y := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or,
          Finset.mem_erase]
      rw [ih (some y) (insert y V) (by rw [hsub, Finset.card_erase_of_mem hy, hcard,
        Nat.add_sub_cancel]), mul_one]
    rw [← Finset.sum_filter, show (Finset.univ.erase b0).filter _ = s from rfl, ← hbij, hsum_t,
      Finset.sum_congr rfl hinner, ← Finset.sum_div]
    split_ifs with h0
    · have hsz : ∑ y ∈ Finset.univ \ V, M x (some y) = 0 := by
        unfold sarwAvailMass at h0
        linarith [hM x none, Finset.sum_nonneg (s := Finset.univ \ V) fun y _ ↦ hM x (some y)]
      simp [hsz]
    · rw [← add_div]; exact div_self h0

/-- Under a row-stochastic matrix with `M none none = 0`, the `sarw` ballot probabilities sum to
`1`. -/
theorem sum_sarwBallotProb_eq_one [Fintype C] [DecidableEq C]
    {M : Matrix (Option C) (Option C) ℝ} (hstoch : ProbabilityTheory.IsStochasticMatrix M)
    (hstar : M none none = 0) :
    ∑ σ : NonemptyBallot C, sarwBallotProb M σ = 1 := by
  have hall := sum_sarwAux_eq_one hstoch.1 (Finset.univ \ (∅ : Finset C)).card none ∅ rfl
  let b0 : Ballot C := ⟨[], List.nodup_nil⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b0)] at hall
  have hrow := hstoch.2 none; rw [Fintype.sum_option, hstar, zero_add] at hrow
  have hm0 : sarwAvailMass M none ∅ = 1 := by simp [sarwAvailMass, hstar, hrow]
  rw [show (if ∀ c ∈ b0.1, c ∉ (∅ : Finset C) then sarwAux M none ∅ b0.1 else 0) = 0 by
    simp [b0, hm0, hstar], zero_add] at hall
  have hsum_eq : ∑ σ : NonemptyBallot C, sarwBallotProb M σ =
      ∑ b ∈ Finset.univ.erase b0,
        if ∀ c ∈ b.1, c ∉ (∅ : Finset C) then sarwAux M none ∅ b.1 else 0 := by
    refine Finset.sum_bij (fun σ _ ↦ (⟨σ.1, σ.2.1⟩ : Ballot C))
      (fun σ _ ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ σ.2.2 (congrArg (Subtype.val : Ballot C → List C) h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Ballot C → List C) h))
      (fun b hb ↦ ⟨⟨b.1, b.2, fun h ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext h)⟩,
        Finset.mem_univ _, rfl⟩)
      (fun σ _ ↦ by simp [sarwBallotProb_def])
  rw [hsum_eq, hall]

end BallotProbabilities

end Papers.arxiv_2610_33035

end
