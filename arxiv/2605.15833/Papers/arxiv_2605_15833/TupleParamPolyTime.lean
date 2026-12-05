module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Lahtin, Viktor Zamaraev, "Exploration
   of $k$-edge-deficient temporal graphs in linear time", arXiv:2605.15833 (v1),
   https://arxiv.org/abs/2605.15833v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15833.AlwaysConnectedBounds
public import Papers.arxiv_2605_15833.BinaryArithPolyTime
public import Papers.arxiv_2605_15833.RoundaboutSimPolyTime

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Epoch-Ratio Search and Polynomial-Time Spanning-Tree Verification

This module formalizes polynomial-time epoch-count parameter search (`goodEpochRatio`), epoch-bound
monotonicity estimates, and polynomial-time tree and spanning-tree verification (`isTreeBool`,
`isSpanningTreeBool`) for Ivan Lahtin and Viktor Zamaraev, *"Exploration of $k$-edge-deficient
temporal graphs in linear time"* (`arXiv:2605.15833v1`), proved under standard Lean axioms.

## Main declarations

* `goodEpochRatio`, `computableInPolyTime_goodEpochRatio_of`, `goodEpochRatio_pos`,
  `goodEpochRatio_le_numEpochs`, `isGoodRatioBool_goodEpochRatio`: polynomial-time exact search for
  the epoch parameter `ρ ≤ numEpochs k` satisfying the `1/12` covering-tuple ratio.
* `numEpochs_mono`, `numEpochs_mul_div_le_tauBound`, `delta_le_lifetime_of_tauBound`,
  `minDelta_pos_of_two_le`, `kDeficientSnapshotCount_sub_one_eq_lifetime`,
  `MultiEpochPartition.take`: monotonicity, truncation, and prefix-partition utilities.
* `bitMatrixEdgeCount`, `isTreeBool`, `isTreeBool_eq_true_iff`, `isSpanningTreeBool`,
  `isSpanningTreeBool_eq_true_iff`: polynomial-time verification of trees and spanning trees.

## Source correspondence

* `main.tex`, Section 3.1 (`\label{lem:known-span-exploration}`,
  lines 552–594) and Section 3.2 (`\label{th:k-def-exploration-alg}`, lines 633–641).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15833

open SimpleGraph Computability Turing

private abbrev PBool := (id : List Bool → List Bool)
private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma finite_of_poly {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : ComputableInPolyTime ea eb f) : Finite αΓ := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩; let _ := M.tm.Γk₀Fin
  exact Finite.of_equiv _ M.inputAlphabet
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (c : β) : ComputableInPolyTime ea eb (fun _ ↦ c) :=
  computableInPolyTime_const ea eb c
private lemma padd {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x + fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_add_unary
private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x * fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_mul_unary
private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x / fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_div_unary
private lemma pmod {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x % fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_mod_unary
private lemma psucc {α αΓ : Type} {ea : α → List αΓ} {fa : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x + 1) :=
  ha.comp computableInPolyTime_succ_unary
private lemma peq {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (fa x = fb x)) :=
  (ha.prodMk hb).comp computableInPolyTime_eq_unary
private lemma plt {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (fa x < fb x)) :=
  (ha.prodMk hb).comp computableInPolyTime_lt_unary
private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {fl : α → List Bool} {fi : α → ℕ}
    (hl : ComputableInPolyTime ea PBool fl) (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (fl x).getD (fi x) false) :=
  (hl.prodMk hi).comp computableInPolyTime_list_getD
private lemma papp {α αΓ : Type} {ea : α → List αΓ} {fl₁ fl₂ : α → List Bool}
    (h₁ : ComputableInPolyTime ea PBool fl₁) (h₂ : ComputableInPolyTime ea PBool fl₂) :
    ComputableInPolyTime ea PBool (fun x ↦ fl₁ x ++ fl₂ x) :=
  (h₁.prodMk h₂).comp computableInPolyTime_list_append
private lemma pfirst {α αΓ : Type} {ea : α → List αΓ} {fM : α → ℕ} (fQ : α → ℕ → Bool)
    (hM : ComputableInPolyTime ea unaryUnit fM)
    (hQ : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool (fun p ↦ fQ p.1 p.2)) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ firstTrueLt (fM x) (fQ x)) :=
  computableInPolyTime_firstTrueLt_of hM hQ

private def sliceBool (off len : ℕ) (st : List Bool) : List Bool :=
  (List.range len).map (fun k ↦ st.getD (off + k) false)

@[simp] private lemma length_sliceBool (off len : ℕ) (st : List Bool) :
    (sliceBool off len st).length = len := by simp [sliceBool]

private lemma sliceBool_mid (A B C : List Bool) :
    sliceBool A.length B.length (A ++ B ++ C) = B := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  simp only [sliceBool, List.length_map, List.length_range] at hk₁
  simp only [sliceBool, List.getElem_map, List.getElem_range]
  rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_append_right (Nat.le_add_right _ _)]
  simp [List.getElem_append_left hk₂]

private lemma poly_sliceBool {α αΓ : Type} {ea : α → List αΓ} {foff flen : α → ℕ}
    {fst : α → List Bool} (hoff : ComputableInPolyTime ea unaryUnit foff)
    (hlen : ComputableInPolyTime ea unaryUnit flen) (hst : ComputableInPolyTime ea PBool fst) :
    ComputableInPolyTime ea PBool (fun x ↦ sliceBool (foff x) (flen x) (fst x)) := by
  have : Finite αΓ := finite_of_poly hoff
  exact hlen.build_bool_list (pgetD (pfst.comp hst) (padd (pfst.comp hoff) psnd))

private lemma flatMap_finRange_eq_range {β : Type*} (M : ℕ) (f : ℕ → List β) :
    ((List.finRange M).flatMap fun k ↦ f k.1) = (List.range M).flatMap f := by
  have hm : (List.finRange M).map Fin.val = List.range M :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hm, List.flatMap_map]

private lemma length_flatMap_range_of_eq {β : Type*} (M W : ℕ) (f : ℕ → List β)
    (hf : ∀ i < M, (f i).length = W) : ((List.range M).flatMap f).length = M * W := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih fun i hi ↦ hf i (by omega),
      hf M (Nat.lt_succ_self M), Nat.add_one_mul]

private lemma natArrayRead_flatMap_range_natCellEncode (M W : ℕ) (f : ℕ → ℕ)
    {i : ℕ} (hi : i < M) :
    natArrayRead ((List.range M).flatMap fun k ↦ natCellEncode W (f k)) W i = min (f i) W := by
  rw [← flatMap_finRange_eq_range]
  exact natArrayRead_flatMap_natCellEncode (fun k : Fin M ↦ f k.1) ⟨i, hi⟩

private lemma natArrayRead_natCellEncode_zero (W v : ℕ) :
    natArrayRead (natCellEncode W v) W 0 = min v W := by
  simpa using natArrayRead_flatMap_range_natCellEncode 1 W (fun _ ↦ v) Nat.one_pos

private lemma getD_flatMap_range_of_eq (M W : ℕ) (f : ℕ → List Bool)
    (hf : ∀ i < M, (f i).length = W) {i : ℕ} (hi : i < M) {k : ℕ} (hk : k < W) :
    ((List.range M).flatMap f).getD (i * W + k) false = (f i).getD k false := by
  have hgen : ∀ (L : List ℕ), (∀ x ∈ L, (f x).length = W) → ∀ {i : ℕ} (hi : i < L.length),
      (L.flatMap f).getD (i * W + k) false = (f L[i]).getD k false := by
    intro L; induction L with
    | nil => intro _ i hi; simp at hi
    | cons x xs ih =>
      intro hL i hi
      have hfx := hL x List.mem_cons_self
      cases i with
      | zero => simp [List.getD, List.getElem?_append_left (by omega : k < (f x).length)]
      | succ j =>
        have hge : (f x).length ≤ (j + 1) * W + k := by rw [hfx, Nat.add_one_mul]; omega
        have hsub : (j + 1) * W + k - (f x).length = j * W + k := by
          rw [hfx, Nat.add_one_mul]; omega
        simp only [List.flatMap_cons, List.getD, List.getElem?_append_right hge, hsub,
          List.getElem_cons_succ]
        exact ih (fun y hy ↦ hL y (List.mem_cons_of_mem x hy)) (by simpa using hi)
  exact (hgen (List.range M) (fun x hx ↦ hf x (List.mem_range.mp hx)) (by simpa using hi)).trans
    (by simp)

/-! ### 1. Epoch Ratio Parameter and Monotonicity Bounds -/

/-- Polynomial-time computable epoch count `ρ = goodEpochRatio k`, defined as the smallest
`r < 18 * k * halvingSteps (6 * k) + 1` satisfying `isGoodRatioBool k r = true`. -/
def goodEpochRatio (k : ℕ) : ℕ :=
  firstTrueLt (18 * k * halvingSteps (6 * k) + 1) (isGoodRatioBool k)

theorem goodEpochRatio_def (k : ℕ) :
    goodEpochRatio k = firstTrueLt (18 * k * halvingSteps (6 * k) + 1) (isGoodRatioBool k) := by
  rfl

/-- Parameterized polynomial-time combinator for `goodEpochRatio`. -/
theorem computableInPolyTime_goodEpochRatio_of {α αΓ : Type} {ea : α → List αΓ}
    {fk : α → ℕ} (hk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ goodEpochRatio (fk x)) := by
  have : Finite αΓ := finite_of_poly hk
  have hhs := (pmul (pconst ea unaryUnit 6) hk).comp computableInPolyTime_halvingSteps
  have hM := psucc (pmul (pmul (pconst ea unaryUnit 18) hk) hhs)
  exact (pfirst (fun x r ↦ isGoodRatioBool (fk x) r) hM
    (computableInPolyTime_isGoodRatioBool_of (pfst.comp hk) psnd)).of_eq fun _ ↦ rfl

private lemma goodEpochRatio_spec_aux {k : ℕ} (hk : 0 < k) :
    goodEpochRatio k < 18 * k * halvingSteps (6 * k) + 1 ∧
      isGoodRatioBool k (goodEpochRatio k) = true ∧
      ∀ i < goodEpochRatio k, isGoodRatioBool k i = false := by
  have hex : ∃ r < 18 * k * halvingSteps (6 * k) + 1, isGoodRatioBool k r = true :=
    ⟨numEpochs k, Nat.lt_succ_of_le (numEpochs_le_mul_halvingSteps hk),
      isGoodRatioBool_of_ge_numEpochs hk le_rfl⟩
  simpa [goodEpochRatio_def] using firstTrueLt_spec hex

/-- For `0 < k`, `isGoodRatioBool k (goodEpochRatio k) = true`. -/
theorem isGoodRatioBool_goodEpochRatio {k : ℕ} (hk : 0 < k) :
    isGoodRatioBool k (goodEpochRatio k) = true :=
  (goodEpochRatio_spec_aux hk).2.1

/-- For `0 < k`, `0 < goodEpochRatio k`. -/
theorem goodEpochRatio_pos {k : ℕ} (hk : 0 < k) : 0 < goodEpochRatio k := by
  have ht := isGoodRatioBool_goodEpochRatio hk
  by_contra h0
  rw [show goodEpochRatio k = 0 by omega, isGoodRatioBool_def] at ht
  simp at ht

/-- For `0 < k`, `goodEpochRatio k ≤ numEpochs k`. -/
theorem goodEpochRatio_le_numEpochs {k : ℕ} (hk : 0 < k) : goodEpochRatio k ≤ numEpochs k := by
  by_contra! hgt
  exact Bool.false_ne_true
    (((goodEpochRatio_spec_aux hk).2.2 (numEpochs k) hgt).symm.trans
      (isGoodRatioBool_of_ge_numEpochs hk le_rfl))

/-- Monotonicity of `numEpochs`: `numEpochs k₁ ≤ numEpochs k₂` for `0 < k₁ ≤ k₂`. -/
theorem numEpochs_mono {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) :
    numEpochs k₁ ≤ numEpochs k₂ := by
  rw [numEpochs_def, numEpochs_def]
  have h1 : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁
  have hle : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk
  have hlog_nonneg : 0 ≤ Real.log (6 * (k₁ : ℝ)) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (6 * (k₁ : ℝ)) ≤ Real.log (6 * (k₂ : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  exact Nat.ceil_mono ((mul_le_mul_of_nonneg_right (by linarith) hlog_nonneg).trans
    (mul_le_mul_of_nonneg_left hlog_le (by linarith)))

/-- Replacing `k` by any `0 < k' ≤ k` in `numEpochs k' * (Δ + (n - 1) / k')` stays bounded by
`tauBound n k Δ`. -/
theorem numEpochs_mul_div_le_tauBound {n k k' Δ : ℕ} (hk' : 0 < k') (hk : k' ≤ k) :
    (numEpochs k' : ℝ) * ((Δ : ℝ) + (((n - 1) / k' : ℕ) : ℝ)) ≤ tauBound n k Δ := by
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk'
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le hk' hk)
  have hdiv_le : (((n - 1) / k' : ℕ) : ℝ) ≤ (n : ℝ) / (k' : ℝ) := by
    rw [le_div_iff₀ hk'_pos]
    exact_mod_cast (Nat.div_mul_le_self (n - 1) k').trans (Nat.sub_le n 1)
  have hmono : (numEpochs k' : ℝ) ≤ (numEpochs k : ℝ) := by exact_mod_cast numEpochs_mono hk' hk
  rw [tauBound_def]
  by_cases heq : k' = k
  · subst heq; exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · have hlt : k' < k := lt_of_le_of_ne hk heq
    have hΔ_le : (numEpochs k' : ℝ) * (Δ : ℝ) ≤ (numEpochs k : ℝ) * (Δ : ℝ) :=
      mul_le_mul_of_nonneg_right hmono (Nat.cast_nonneg _)
    have hk'_ge1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'
    have hlog6k'_nonneg : 0 ≤ Real.log (6 * (k' : ℝ)) := Real.log_nonneg (by linarith)
    have hceil_lt : (numEpochs k' : ℝ) < 18 * (k' : ℝ) * Real.log (6 * (k' : ℝ)) + 1 := by
      rw [numEpochs_def]; exact Nat.ceil_lt_add_one (mul_nonneg (by positivity) hlog6k'_nonneg)
    have hle_ceil : 18 * (k : ℝ) * Real.log (6 * (k : ℝ)) ≤ (numEpochs k : ℝ) := by
      rw [numEpochs_def]; exact Nat.le_ceil _
    have hlog_ratio : ((k - k' : ℕ) : ℝ) / (k : ℝ) ≤
        Real.log (6 * (k : ℝ)) - Real.log (6 * (k' : ℝ)) := by
      have hsub := Real.log_le_sub_one_of_pos (div_pos hk'_pos hk_pos)
      have hlog_diff : Real.log ((k' : ℝ) / (k : ℝ)) =
          Real.log (6 * (k' : ℝ)) - Real.log (6 * (k : ℝ)) := by
        rw [Real.log_div (ne_of_gt hk'_pos) (ne_of_gt hk_pos),
          Real.log_mul (by norm_num) (ne_of_gt hk'_pos),
          Real.log_mul (by norm_num) (ne_of_gt hk_pos)]; ring
      have hsub_cast : ((k - k' : ℕ) : ℝ) / (k : ℝ) = 1 - (k' : ℝ) / (k : ℝ) := by
        rw [Nat.cast_sub hk]; field_simp
      rw [hlog_diff] at hsub; linarith
    have hnat_key : k ≤ 18 * k' * (k - k') := by
      have h1 : k' ≤ k' * (k - k') := Nat.le_mul_of_pos_right k' (by omega)
      have h2 : k - k' ≤ k' * (k - k') := Nat.le_mul_of_pos_left (k - k') hk'
      have h3 : 2 * (k' * (k - k')) ≤ 18 * k' * (k - k') := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hreal_key : 1 / (k' : ℝ) ≤ 18 * (((k - k' : ℕ) : ℝ) / (k : ℝ)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hk'_pos hk_pos]
      have hcast : (k : ℝ) ≤ 18 * (k' : ℝ) * ((k - k' : ℕ) : ℝ) := by exact_mod_cast hnat_key
      linarith
    have hdiff_log : 1 / (k' : ℝ) ≤ 18 * (Real.log (6 * (k : ℝ)) - Real.log (6 * (k' : ℝ))) :=
      hreal_key.trans (mul_le_mul_of_nonneg_left hlog_ratio (by norm_num))
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hterm2_1 : (numEpochs k' : ℝ) * (((n - 1) / k' : ℕ) : ℝ) ≤
        (18 * (k' : ℝ) * Real.log (6 * (k' : ℝ)) + 1) * ((n : ℝ) / (k' : ℝ)) :=
      mul_le_mul (le_of_lt hceil_lt) hdiv_le (Nat.cast_nonneg _) (by positivity)
    have hterm2_eq : (18 * (k' : ℝ) * Real.log (6 * (k' : ℝ)) + 1) * ((n : ℝ) / (k' : ℝ)) =
        18 * (n : ℝ) * Real.log (6 * (k' : ℝ)) + (n : ℝ) * (1 / (k' : ℝ)) := by field_simp
    have hterm2_2 : 18 * (n : ℝ) * Real.log (6 * (k' : ℝ)) + (n : ℝ) * (1 / (k' : ℝ)) ≤
        18 * (n : ℝ) * Real.log (6 * (k : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hdiff_log hn_nonneg; linarith
    have hterm2_3 : 18 * (n : ℝ) * Real.log (6 * (k : ℝ)) ≤
        (numEpochs k : ℝ) * ((n : ℝ) / (k : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hle_ceil (div_nonneg hn_nonneg (le_of_lt hk_pos))
      have heq_r : 18 * (k : ℝ) * Real.log (6 * (k : ℝ)) * ((n : ℝ) / (k : ℝ)) =
          18 * (n : ℝ) * Real.log (6 * (k : ℝ)) := by field_simp
      linarith
    linarith [hterm2_1.trans (hterm2_eq ▸ hterm2_2.trans hterm2_3)]

/-- Any `L` satisfying `tauBound n k Δ ≤ L` (`0 < k`) satisfies `Δ ≤ L`. -/
theorem delta_le_lifetime_of_tauBound {n k Δ L : ℕ} (hk : 0 < k)
    (h : tauBound n k Δ ≤ (L : ℝ)) : Δ ≤ L := by
  have h1 : (1 : ℝ) ≤ (numEpochs k : ℝ) := by exact_mod_cast numEpochs_pos hk
  have hdiv : (0 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by positivity
  have hle : (Δ : ℝ) ≤ (L : ℝ) := by
    rw [tauBound_def] at h
    calc (Δ : ℝ) ≤ 1 * ((Δ : ℝ) + (n : ℝ) / (k : ℝ)) := by linarith
      _ ≤ (numEpochs k : ℝ) * ((Δ : ℝ) + (n : ℝ) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ (L : ℝ) := h
  exact_mod_cast hle

/-- On any temporal graph with at least `2` vertices, `0 < minDelta I`. -/
theorem minDelta_pos_of_two_le (I : FinTemporalGraph) (hn : 2 ≤ I.1) : 0 < minDelta I := by
  have h0_false : allWindowsConnectedBool I 0 = false := by
    rw [Bool.eq_false_iff]; intro ht
    have hconn := (allWindowsConnectedBool_eq_true_iff I (Nat.zero_le _)).mp ht
    obtain ⟨p⟩ := ((TemporalGraph.isTemporallyConnected_iff _).mp
      (hconn.window 0 (Nat.zero_le _))) ⟨0, by omega⟩ ⟨1, by omega⟩
    have hp0 : p.length = 0 := by
      have hlen := p.length_le_lifetime; rw [TemporalGraph.window_lifetime] at hlen; omega
    have h01 : (⟨0, by omega⟩ : Fin I.1) = ⟨1, by omega⟩ := by
      have hl : (0 : Fin (p.length + 1)) = Fin.last p.length := by ext; simp [hp0]
      rw [← p.start_eq, hl, p.end_eq]
    have hval := congrArg Fin.val h01; dsimp at hval; omega
  rw [minDelta_def]
  by_cases hex : ∃ d < I.2.lifetime + 1, allWindowsConnectedBool I d = true
  · have htrue := (firstTrueLt_spec hex).2.1
    by_contra h0
    rw [show firstTrueLt (I.2.lifetime + 1) (fun d ↦ allWindowsConnectedBool I d) = 0 by omega,
      h0_false] at htrue
    exact Bool.false_ne_true htrue
  · rw [firstTrueLt_eq_of_forall_false fun d hd ↦
      Bool.eq_false_iff.mpr fun ht ↦ hex ⟨d, hd, ht⟩]
    exact Nat.succ_pos _

/-- With respect to any spanning tree `T`, every snapshot is `(Fintype.card V - 1)`-deficient. -/
theorem kDeficientSnapshotCount_sub_one_eq_lifetime {V : Type*} [Fintype V]
    {G : TemporalGraph V} (T : SimpleGraph V) (hT : T.IsTree) :
    G.kDeficientSnapshotCount (Fintype.card V - 1) T = G.lifetime := by
  classical
  let _ : Fintype T.edgeSet := Fintype.ofFinite _
  have hcard : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  rw [TemporalGraph.kDeficientSnapshotCount_def]
  have huniv : G.kDeficientSnapshotSet (Fintype.card V - 1) T = Finset.univ := by
    ext t
    simp only [TemporalGraph.mem_kDeficientSnapshotSet_iff, Finset.mem_univ, iff_true,
      isKEdgeDeficientSnapshot_iff]
    have hsub : T.edgeSet \ (G.snapshot t).edgeSet ⊆ (T.edgeFinset : Set (Sym2 V)) := by
      rw [coe_edgeFinset]; exact Set.sdiff_subset
    have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at hle; omega
  rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- Truncate an `m`-epoch partition to its first `ρ ≤ m` epochs. -/
def MultiEpochPartition.take {V : Type*} {G : TemporalGraph V} {Δ t m : ℕ}
    (E : MultiEpochPartition G Δ t m) {ρ : ℕ} (hρ : ρ ≤ m) :
    MultiEpochPartition G Δ t ρ where
  epochStart j := E.epochStart ⟨j.1, lt_of_lt_of_le j.2 hρ⟩
  epochEnd j := E.epochEnd ⟨j.1, lt_of_lt_of_le j.2 hρ⟩
  reposition_le j := E.reposition_le ⟨j.1, lt_of_lt_of_le j.2 hρ⟩
  epochEnd_le_next {j₁ j₂} hj := E.epochEnd_le_next (show (⟨j₁.1, _⟩ : Fin m) < ⟨j₂.1, _⟩ from hj)
  epochEnd_le_lifetime j := E.epochEnd_le_lifetime ⟨j.1, lt_of_lt_of_le j.2 hρ⟩
  roundaboutSnaps j s := E.roundaboutSnaps ⟨j.1, lt_of_lt_of_le j.2 hρ⟩ s
  roundaboutSnaps_strictMono j := E.roundaboutSnaps_strictMono ⟨j.1, lt_of_lt_of_le j.2 hρ⟩
  roundaboutSnaps_ge j s := E.roundaboutSnaps_ge ⟨j.1, lt_of_lt_of_le j.2 hρ⟩ s
  roundaboutSnaps_lt j s := E.roundaboutSnaps_lt ⟨j.1, lt_of_lt_of_le j.2 hρ⟩ s

@[simp] theorem MultiEpochPartition.take_epochStart {V : Type*} {G : TemporalGraph V}
    {Δ t m : ℕ} (E : MultiEpochPartition G Δ t m) {ρ : ℕ} (hρ : ρ ≤ m) (j : Fin ρ) :
    (E.take hρ).epochStart j = E.epochStart ⟨j.1, lt_of_lt_of_le j.2 hρ⟩ := by rfl

@[simp] theorem MultiEpochPartition.take_epochEnd {V : Type*} {G : TemporalGraph V}
    {Δ t m : ℕ} (E : MultiEpochPartition G Δ t m) {ρ : ℕ} (hρ : ρ ≤ m) (j : Fin ρ) :
    (E.take hρ).epochEnd j = E.epochEnd ⟨j.1, lt_of_lt_of_le j.2 hρ⟩ := by rfl

@[simp] theorem MultiEpochPartition.take_roundaboutSnaps {V : Type*} {G : TemporalGraph V}
    {Δ t m : ℕ} (E : MultiEpochPartition G Δ t m) {ρ : ℕ} (hρ : ρ ≤ m)
    (j : Fin ρ) (s : Fin t) :
    (E.take hρ).roundaboutSnaps j s = E.roundaboutSnaps ⟨j.1, lt_of_lt_of_le j.2 hρ⟩ s := by rfl

/-! ### 2. Polynomial-Time Tree and Spanning-Tree Verification -/

private lemma bitMatrixAdjBool_eq_raw_of_lt {n : ℕ} (bits : List Bool) {u v : ℕ}
    (hu : u < n) (hv : v < n) :
    bitMatrixAdjBool n bits u v =
      (decide (u ≠ v) && (bits.getD (u * n + v) false || bits.getD (v * n + u) false)) := by
  apply Bool.eq_iff_iff.mpr
  rw [bitMatrixAdjBool_fin_eq_true_iff bits ⟨u, hu⟩ ⟨v, hv⟩, decodeBitMatrixGraph_adj]
  simp [Fin.ext_iff]

private lemma reachBool_eq_getD_of_lt {n : ℕ} (bits : List Bool) {u v : ℕ}
    (hu : u < n) (hv : v < n) :
    reachBool n bits u v = (reachMatrixBits n bits).getD (u * n + v) false := by
  apply Bool.eq_iff_iff.mpr
  rw [reachBool_fin_eq_true_iff bits ⟨u, hu⟩ ⟨v, hv⟩,
    getD_reachMatrixBits_eq_true_iff bits ⟨u, hu⟩ ⟨v, hv⟩]

/-- Count of undirected edges in `decodeBitMatrixGraph n bits`. -/
def bitMatrixEdgeCount (n : ℕ) (bits : List Bool) : ℕ :=
  ((List.range (n * n)).filter fun idx ↦
    decide (idx / n < idx % n) && bitMatrixAdjBool n bits (idx / n) (idx % n)).length

theorem bitMatrixEdgeCount_def (n : ℕ) (bits : List Bool) :
    bitMatrixEdgeCount n bits =
      ((List.range (n * n)).filter fun idx ↦
        decide (idx / n < idx % n) && bitMatrixAdjBool n bits (idx / n) (idx % n)).length := by
  rfl

/-- `bitMatrixEdgeCount n bits` equals `(decodeBitMatrixGraph n bits).edgeFinset.card`. -/
theorem bitMatrixEdgeCount_eq_card_edgeFinset (n : ℕ) (bits : List Bool)
    [Fintype (decodeBitMatrixGraph n bits).edgeSet] :
    bitMatrixEdgeCount n bits = (decodeBitMatrixGraph n bits).edgeFinset.card := by
  classical
  let T := decodeBitMatrixGraph n bits
  let S : Finset ℕ := (Finset.range (n * n)).filter fun idx ↦
    decide (idx / n < idx % n) && bitMatrixAdjBool n bits (idx / n) (idx % n)
  have hlen : bitMatrixEdgeCount n bits = S.card := by
    rw [bitMatrixEdgeCount_def, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1; ext idx; simp [S]
  rw [hlen]
  let f (idx : ℕ) (hidx : idx ∈ S) : Sym2 (Fin n) :=
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hidx).1
    have hn : 0 < n := by by_contra! h0; simp [Nat.le_zero.mp h0] at hlt
    s(⟨idx / n, (Nat.div_lt_iff_lt_mul hn).mpr hlt⟩, ⟨idx % n, Nat.mod_lt idx hn⟩)
  refine Finset.card_bij f (fun idx hidx ↦ ?_) (fun a ha b hb heq ↦ ?_) (fun e he ↦ ?_)
  · simp only [S, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hidx
    have hn : 0 < n := by by_contra! h0; simp [Nat.le_zero.mp h0] at hidx
    rw [mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact (bitMatrixAdjBool_fin_eq_true_iff bits ⟨idx / n, (Nat.div_lt_iff_lt_mul hn).mpr hidx.1⟩
      ⟨idx % n, Nat.mod_lt idx hn⟩).mp hidx.2.2
  · simp only [S, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    dsimp only [f] at heq; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hu' := congrArg Fin.val hu; have hv' := congrArg Fin.val hv
      dsimp at hu' hv'
      rw [← Nat.div_add_mod a n, ← Nat.div_add_mod b n, hu', hv']
    · have hu' := congrArg Fin.val hu; have hv' := congrArg Fin.val hv
      dsimp at hu' hv'; omega
  · rw [mem_edgeFinset] at he
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet] at he
      have hxy : x ≠ y := he.ne
      have hstep : ∀ (u v : Fin n), u.1 < v.1 → T.Adj u v → s(u, v) = s(x, y) →
          ∃ a, ∃ ha : a ∈ S, f a ha = s(x, y) := fun u v huv hT hs ↦ by
        obtain ⟨hlt, hdiv, hmod⟩ := fin_pair_idx_props u v
        have haS : u.1 * n + v.1 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range, hdiv, hmod, Bool.and_eq_true,
            decide_eq_true_eq]
          exact ⟨hlt, huv, (bitMatrixAdjBool_fin_eq_true_iff bits u v).mpr hT⟩
        exact ⟨u.1 * n + v.1, haS, by rw [← hs]; dsimp only [f]; congr 1 <;> ext <;> assumption⟩
      rcases lt_or_gt_of_ne (fun h : x.1 = y.1 ↦ hxy (Fin.ext h)) with hlt | hgt
      · exact hstep x y hlt he rfl
      · exact hstep y x hgt he.symm Sym2.eq_swap

/-- Boolean test checking whether `1 ≤ n` and `decodeBitMatrixGraph n bits` is a tree. -/
def isTreeBool (n : ℕ) (bits : List Bool) : Bool :=
  decide (1 ≤ n) && ((List.range n).all fun v ↦ reachBool n bits 0 v) &&
    decide (bitMatrixEdgeCount n bits = n - 1)

theorem isTreeBool_def (n : ℕ) (bits : List Bool) :
    isTreeBool n bits =
      (decide (1 ≤ n) && ((List.range n).all fun v ↦ reachBool n bits 0 v) &&
        decide (bitMatrixEdgeCount n bits = n - 1)) := by rfl

/-- Exact equivalence between `isTreeBool` and `1 ≤ n ∧ (decodeBitMatrixGraph n bits).IsTree`. -/
theorem isTreeBool_eq_true_iff {n : ℕ} (bits : List Bool) :
    isTreeBool n bits = true ↔ 1 ≤ n ∧ (decodeBitMatrixGraph n bits).IsTree := by
  classical
  let T := decodeBitMatrixGraph n bits
  let _ : Fintype T.edgeSet := Fintype.ofFinite _
  rw [isTreeBool_def, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    List.all_eq_true, bitMatrixEdgeCount_eq_card_edgeFinset]
  constructor
  · rintro ⟨⟨hn1, hall⟩, hcard⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
    refine ⟨hn1, ?_⟩
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
    · let v₀ : Fin n := ⟨0, by omega⟩
      have hu := (reachBool_fin_eq_true_iff bits v₀ u).mp (hall u.1 (List.mem_range.mpr u.2))
      have hv := (reachBool_fin_eq_true_iff bits v₀ v).mp (hall v.1 (List.mem_range.mpr v.2))
      exact hu.symm.trans hv
    · have hnc : Nat.card ↑(decodeBitMatrixGraph n bits).edgeSet =
          (decodeBitMatrixGraph n bits).edgeFinset.card := by
        rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      rw [hnc, hcard, Nat.card_fin]; omega
  · rintro ⟨hn1, hT⟩
    have hcard := hT.card_edgeFinset; rw [Fintype.card_fin] at hcard
    refine ⟨⟨hn1, fun v hv ↦ ?_⟩, by omega⟩
    exact (reachBool_fin_eq_true_iff bits ⟨0, by omega⟩ ⟨v, List.mem_range.mp hv⟩).mpr
      (hT.connected ⟨0, by omega⟩ ⟨v, List.mem_range.mp hv⟩)

private lemma list_all_congr_mem {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q :=
  Bool.eq_iff_iff.mpr <| by
    simp only [List.all_eq_true]
    exact ⟨fun hp a ha ↦ (h a ha) ▸ hp a ha, fun hq a ha ↦ (h a ha) ▸ hq a ha⟩

/-- Parameterized polynomial-time combinator for `isTreeBool`. -/
theorem computableInPolyTime_isTreeBool_of {α αΓ : Type} {ea : α → List αΓ}
    {fn : α → ℕ} {fbits : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hbits : ComputableInPolyTime ea (id : List Bool → List Bool) fbits) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isTreeBool (fn x) (fbits x)) := by
  have : Finite αΓ := finite_of_poly hn
  have h1 := pconst ea unaryUnit 1; have h0 := pconst ea unaryUnit 0
  have hn1 := (h1.prodMk hn).comp computableInPolyTime_le_unary
  have hall := hn.forall_lt
    (pgetD (computableInPolyTime_reachMatrixBits_of (pfst.comp hn) (pfst.comp hbits))
      (padd (pmul (pfst.comp h0) (pfst.comp hn)) psnd))
  have hdiv := pdiv psnd (pfst.comp hn); have hmod := pmod psnd (pfst.comp hn)
  have hedge := (pmul hn hn).count_lt <| (plt hdiv hmod).and <|
    (peq hdiv hmod).not.and
      ((pgetD (pfst.comp hbits) (padd (pmul hdiv (pfst.comp hn)) hmod)).or
        (pgetD (pfst.comp hbits) (padd (pmul hmod (pfst.comp hn)) hdiv)))
  have hsub := (hn.prodMk h1).comp computableInPolyTime_sub_unary
  refine ((hn1.and hall).and (peq hedge hsub)).of_eq fun x ↦ ?_
  rw [isTreeBool_def]
  dsimp only [Function.comp_apply]
  have hcongr_e : ((List.range (fn x * fn x)).filter fun i ↦
      decide (i / fn x < i % fn x) && (!decide (i / fn x = i % fn x) &&
        ((fbits x).getD (i / fn x * fn x + i % fn x) false ||
         (fbits x).getD (i % fn x * fn x + i / fn x) false))).length =
      bitMatrixEdgeCount (fn x) (fbits x) := by
    rw [bitMatrixEdgeCount_def]; congr 1; refine List.filter_congr fun idx hidx ↦ ?_
    rw [List.mem_range] at hidx
    have hn_pos : 0 < fn x := by by_contra! h0; simp [Nat.le_zero.mp h0] at hidx
    rw [bitMatrixAdjBool_eq_raw_of_lt _ ((Nat.div_lt_iff_lt_mul hn_pos).mpr hidx)
      (Nat.mod_lt idx hn_pos)]
    simp [ne_eq]
  congr 1
  · congr 1
    by_cases h1le : 1 ≤ fn x
    · refine list_all_congr_mem fun v hv ↦ ?_
      rw [List.mem_range] at hv
      exact (reachBool_eq_getD_of_lt (fbits x) h1le hv).symm
    · have h0' : fn x = 0 := by omega
      simp [h0']
  · simp only [hcongr_e]

/-- Boolean test checking whether `decodeBitMatrixGraph I.1 treeBits` is a spanning tree of
`I.2.underlyingGraph` (with `1 ≤ I.1`). -/
noncomputable def isSpanningTreeBool (I : FinTemporalGraph) (treeBits : List Bool) : Bool :=
  isTreeBool I.1 treeBits &&
    ((List.range I.1).all fun u ↦
      (List.range I.1).all fun v ↦
        !(bitMatrixAdjBool I.1 treeBits u v) ||
          ((List.range I.2.lifetime).any fun t ↦ temporalAdjBool I t u v))

theorem isSpanningTreeBool_def (I : FinTemporalGraph) (treeBits : List Bool) :
    isSpanningTreeBool I treeBits =
      (isTreeBool I.1 treeBits &&
        ((List.range I.1).all fun u ↦
          (List.range I.1).all fun v ↦
            !(bitMatrixAdjBool I.1 treeBits u v) ||
              ((List.range I.2.lifetime).any fun t ↦ temporalAdjBool I t u v))) := by rfl

/-- Exact equivalence between `isSpanningTreeBool` and being a spanning tree of
`I.2.underlyingGraph` on `I.1 ≥ 1` vertices. -/
theorem isSpanningTreeBool_eq_true_iff (I : FinTemporalGraph) (treeBits : List Bool) :
    isSpanningTreeBool I treeBits = true ↔
      1 ≤ I.1 ∧ decodeBitMatrixGraph I.1 treeBits ≤ I.2.underlyingGraph ∧
        (decodeBitMatrixGraph I.1 treeBits).IsTree := by
  rw [isSpanningTreeBool_def, Bool.and_eq_true, isTreeBool_eq_true_iff]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true]
  constructor
  · rintro ⟨⟨hn1, hT⟩, hle⟩
    refine ⟨hn1, fun u v hadjT ↦ ?_, hT⟩
    rcases hle u.1 u.2 v.1 v.2 with hnot | ⟨t, _, hadjG⟩
    · exact absurd ((bitMatrixAdjBool_fin_eq_true_iff treeBits u v).mpr hadjT)
        (by rw [hnot]; decide)
    · rcases (temporalAdjBool_eq_true_iff I t u.1 v.1).mp hadjG with ⟨ht, _, _, hsnap⟩
      exact (I.2.underlyingGraph_adj u v).mpr ⟨⟨t, ht⟩, hsnap⟩
  · rintro ⟨hn1, hle, hT⟩
    refine ⟨⟨hn1, hT⟩, fun u hu v hv ↦ ?_⟩
    by_cases hadj : bitMatrixAdjBool I.1 treeBits u v = true
    · obtain ⟨t, hsnap⟩ := (I.2.underlyingGraph_adj ⟨u, hu⟩ ⟨v, hv⟩).mp
        (hle ((bitMatrixAdjBool_fin_eq_true_iff treeBits ⟨u, hu⟩ ⟨v, hv⟩).mp hadj))
      exact Or.inr ⟨t.1, t.2, (temporalAdjBool_eq_true_iff I t.1 u v).mpr ⟨t.2, hu, hv, hsnap⟩⟩
    · exact Or.inl (Bool.eq_false_iff.mpr hadj)

/-- Parameterized polynomial-time combinator for `isSpanningTreeBool`. -/
theorem computableInPolyTime_isSpanningTreeBool_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree : α → List Bool}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea (id : List Bool → List Bool) ftree) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isSpanningTreeBool (fI x) (ftree x)) := by
  have : Finite αΓ := finite_of_poly hI
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun x ↦ numVerts_def (fI x)
  have hL := (hI.comp computableInPolyTime_lifetime).of_eq fun x ↦ lifetime_def (fI x)
  have htreeB := computableInPolyTime_isTreeBool_of hn htree
  let encU := encodeProdList ea unaryUnit
  let encV := encodeProdList encU unaryUnit
  let pfstU : ComputableInPolyTime encU ea Prod.fst := pfst
  let psndU : ComputableInPolyTime encU unaryUnit Prod.snd := psnd
  let pfstV : ComputableInPolyTime encV encU Prod.fst := pfst
  let psndV : ComputableInPolyTime encV unaryUnit Prod.snd := psnd
  have hI_v := pfstV.comp (pfstU.comp hI); have hL_v := pfstV.comp (pfstU.comp hL)
  have hn_v := pfstV.comp (pfstU.comp hn); have htree_v := pfstV.comp (pfstU.comp htree)
  have hu_v := pfstV.comp psndU; have hv_v := psndV
  have hbm := ((peq hu_v hv_v).not.and
    ((pgetD htree_v (padd (pmul hu_v hn_v) hv_v)).or
      (pgetD htree_v (padd (pmul hv_v hn_v) hu_v)))).not
  have hexT := hL_v.exists_lt (computableInPolyTime_temporalAdjBool_of
    (pfst.comp hI_v) psnd (pfst.comp hu_v) (pfst.comp hv_v))
  have hall := hn.forall_lt ((pfstU.comp hn).forall_lt (hbm.or hexT))
  refine (htreeB.and hall).of_eq fun x ↦ ?_
  rw [isSpanningTreeBool_def]
  dsimp only [Function.comp_apply]
  congr 1
  refine list_all_congr_mem fun u hu ↦ ?_
  refine list_all_congr_mem fun v hv ↦ ?_
  rw [bitMatrixAdjBool_eq_raw_of_lt _ (List.mem_range.mp hu) (List.mem_range.mp hv)]; simp

end Papers.arxiv_2605_15833
