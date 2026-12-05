module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klim Efremenko, Gillat Kol, Raghuvansh R.
   Saxena, and Zhijun Zhang, "White-Box Adversarial Streaming Lower Bounds Beyond Two-Party
   Communication", lipics-icalp-2026-87, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.87.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2026_87.SetUnionBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Matching
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# White-Box Streaming Lower Bounds for Frequency Moments and Maximum Matching Size

This module formalizes Section 4.1, Section 4.3, Theorem 1 (`F_p` moment estimation), and
Theorem 2 (Maximum Matching Size `MMS`) from `lipics-icalp-2026-87`.

## Main definitions

* `Papers.lipics_icalp_2026_87.freqMomentReal`: the `p`-th frequency moment `F_p(u)`.
* `Papers.lipics_icalp_2026_87.approxFreqMomentRel`: `α`-approximation relation for `F_p`.
* `Papers.lipics_icalp_2026_87.mms`: maximum matching size of an undirected edge stream.
* `Papers.lipics_icalp_2026_87.approxMMSRel`: `α`-approximation relation for `MMS`.

## Main results

* `Papers.lipics_icalp_2026_87.lemma_9`, `Papers.lipics_icalp_2026_87.lemma_9_quarter`:
  reducing `SU_{k,n,t,w}` to `α`-approximating `F_p` for `p ∈ [0, 1)`.
* `Papers.lipics_icalp_2026_87.lemma_10`: reducing `SU_{k,n,t,w}` to `α`-approximating
  `F_p` for `p > 1`.
* `Papers.lipics_icalp_2026_87.theorem_1_lt_one`,
  `Papers.lipics_icalp_2026_87.theorem_1_gt_one_repaired`: Theorem 1 (`F_p` lower bounds).
* `Papers.lipics_icalp_2026_87.mms_bipartiteStream_eq_freqMoment_zero`: `MMS(G) = F_0(A)`.
* `Papers.lipics_icalp_2026_87.theorem_2_mms`: Theorem 2 (`MMS` lower bound).
-/

public section

namespace Papers.lipics_icalp_2026_87

open Finset

/-- The `p`-th frequency moment `F_p(u) = ∑_{i : f_i > 0} f_i^p` of a stream `u` over `Fin n`. -/
@[expose] noncomputable def freqMomentReal (p : ℝ) (n : ℕ) (u : List (Fin n)) : ℝ :=
  ∑ i : Fin n, if 0 < u.count i then ((u.count i : ℝ) ^ p) else 0

theorem freqMomentReal_zero_eq_card (n : ℕ) (u : List (Fin n)) :
    freqMomentReal 0 n u = (u.toFinset.card : ℝ) := by
  classical
  simp only [freqMomentReal, Real.rpow_zero]
  have hfilter : u.toFinset = Finset.univ.filter fun i : Fin n => 0 < u.count i := by
    ext i
    simp [List.mem_toFinset, List.count_pos_iff]
  rw [hfilter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- `α`-approximation relation for `F_p`: `F_p(u) ≤ F ≤ α * F_p(u)`. -/
@[expose] def approxFreqMomentRel (p α : ℝ) (n : ℕ) (u : List (Fin n)) (F : ℝ) : Prop :=
  freqMomentReal p n u ≤ F ∧ F ≤ α * freqMomentReal p n u

/-- Block encoding of a `t`-subset `S ∈ kSubsets n t` as a sorted list of length `t`. -/
@[expose] noncomputable def kSubsetEncode {n t : ℕ} (k : ℕ) :
    Fin k → ↥(kSubsets n t) → List (Fin n) :=
  fun _ s => s.1.sort (· ≤ ·)

theorem kSubsetEncode_length {n t k : ℕ} (j : Fin k) (s : ↥(kSubsets n t)) :
    (kSubsetEncode k j s).length = t := by
  rw [kSubsetEncode, Finset.length_sort]
  exact (mem_powersetCard.mp s.2).2

private lemma sum_count_eq_length {n : ℕ} (u : List (Fin n)) :
    ∑ a : Fin n, u.count a = u.length := by
  induction u with
  | nil => simp
  | cons b u ih =>
    simp only [List.count_cons, List.length_cons]
    rw [Finset.sum_add_distrib, ih]
    have h1 : (∑ a : Fin n, if b == a then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single b (fun a _ ha => by simp [beq_false_of_ne (Ne.symm ha)]) (by simp)]
      simp
    linarith

private lemma count_kSubsetEncode_eq {n t k : ℕ} (j : Fin k) (s : ↥(kSubsets n t)) (a : Fin n) :
    (kSubsetEncode k j s).count a = if a ∈ s.1 then 1 else 0 := by
  classical
  have hnd : (kSubsetEncode k j s).Nodup := s.1.sort_nodup (· ≤ ·)
  by_cases ha : a ∈ s.1
  · have hmem : a ∈ kSubsetEncode k j s := (Finset.mem_sort (· ≤ ·)).mpr ha
    rw [List.Nodup.count hnd]
    simp [ha, hmem]
  · have hmem : a ∉ kSubsetEncode k j s := by
      simpa [kSubsetEncode, Finset.mem_sort] using ha
    rw [List.count_eq_zero.mpr hmem]
    simp [ha]

private lemma count_flattenEncoded_aux {n t : ℕ} :
    ∀ (m : ℕ) (x : Fin (m + 1) → ↥(kSubsets n t)) (a : Fin n),
      (flattenEncoded (kSubsetEncode (m + 1)) x).count a =
        (Finset.univ.filter fun i : Fin (m + 1) => a ∈ (x i).1).card
  | 0, x, a => by
    have hfl : flattenEncoded (kSubsetEncode 1) x = kSubsetEncode 1 0 (x 0) := rfl
    rw [hfl, count_kSubsetEncode_eq]
    by_cases ha : a ∈ (x 0).1
    · have hf : (Finset.univ.filter fun i : Fin 1 => a ∈ (x i).1) = Finset.univ :=
        Finset.filter_true_of_mem fun i _ => by rw [Fin.eq_zero i]; exact ha
      rw [hf, Finset.card_univ, Fintype.card_fin]
      simp [ha]
    · have hf : (Finset.univ.filter fun i : Fin 1 => a ∈ (x i).1) = ∅ :=
        Finset.filter_false_of_mem fun i _ => by rw [Fin.eq_zero i]; exact ha
      rw [hf, Finset.card_empty]
      simp [ha]
  | m + 1, x, a => by
    have hfl : flattenEncoded (kSubsetEncode (m + 1 + 1)) x =
        kSubsetEncode (m + 1 + 1) 0 (x 0) ++
          flattenEncoded (fun i => kSubsetEncode (m + 1 + 1) i.succ) (fun i => x i.succ) := rfl
    have henc_eq : (fun i : Fin (m + 1) => kSubsetEncode (n := n) (t := t) (m + 1 + 1) i.succ) =
        kSubsetEncode (n := n) (t := t) (m + 1) := by
      funext i s; rfl
    have hc := count_flattenEncoded_aux m (fun i => x i.succ) a
    have hcard : (Finset.univ.filter fun i : Fin (m + 1 + 1) => a ∈ (x i).1).card =
        (if a ∈ (x 0).1 then 1 else 0) +
          (Finset.univ.filter fun i : Fin (m + 1) => a ∈ (x i.succ).1).card := by
      simp only [Finset.card_filter, Fin.sum_univ_succ]
    rw [hfl, List.count_append, henc_eq, hc, count_kSubsetEncode_eq]
    exact hcard.symm

theorem count_flattenEncoded_kSubsetEncode {k' n t : ℕ}
    (x : Fin (k' + 1) → ↥(kSubsets n t)) (a : Fin n) :
    (flattenEncoded (kSubsetEncode (k' + 1)) x).count a =
      (Finset.univ.filter fun i : Fin (k' + 1) => a ∈ (x i).1).card :=
  count_flattenEncoded_aux k' x a

theorem count_pos_iff_mem_biUnion {k' n t : ℕ}
    (x : Fin (k' + 1) → ↥(kSubsets n t)) (a : Fin n) :
    0 < (flattenEncoded (kSubsetEncode (k' + 1)) x).count a ↔
      a ∈ Finset.univ.biUnion fun i : Fin (k' + 1) => (x i).1 := by
  rw [count_flattenEncoded_kSubsetEncode, Finset.card_pos]
  simp [Finset.Nonempty, Finset.mem_filter, Finset.mem_biUnion]

theorem sum_count_flattenEncoded_kSubsetEncode {k' n t : ℕ}
    (x : Fin (k' + 1) → ↥(kSubsets n t)) :
    ∑ a : Fin n, (flattenEncoded (kSubsetEncode (k' + 1)) x).count a = (k' + 1) * t := by
  rw [sum_count_eq_length]
  suffices h : ∀ (m : ℕ) (enc : Fin (m + 1) → ↥(kSubsets n t) → List (Fin n)),
      (∀ j s, (enc j s).length = t) → ∀ y, (flattenEncoded enc y).length = (m + 1) * t from
    h k' (kSubsetEncode (k' + 1)) (fun j s => kSubsetEncode_length j s) x
  intro m
  induction m with
  | zero =>
    intro enc henc y
    simp [flattenEncoded_zero, henc 0 (y 0)]
  | succ m ih =>
    intro enc henc y
    simp only [flattenEncoded_succ, List.length_append, henc 0 (y 0)]
    rw [ih (fun j => enc j.succ) (fun j => henc j.succ)]
    ring

theorem freqMomentReal_setUnionYes {k' n t : ℕ} (p : ℝ)
    {x : Fin (k' + 1) → ↥(kSubsets n t)} (hx : SetUnionYes x) :
    freqMomentReal p n (flattenEncoded (kSubsetEncode (k' + 1)) x) =
      (t : ℝ) * ((k' + 1 : ℕ) : ℝ) ^ p := by
  classical
  simp only [freqMomentReal]
  have hterm (a : Fin n) :
      (if 0 < (flattenEncoded (kSubsetEncode (k' + 1)) x).count a
        then ((flattenEncoded (kSubsetEncode (k' + 1)) x).count a : ℝ) ^ p else 0) =
        if a ∈ (x 0).1 then ((k' + 1 : ℕ) : ℝ) ^ p else 0 := by
    rw [count_flattenEncoded_kSubsetEncode]
    by_cases ha : a ∈ (x 0).1
    · have hfilt : (Finset.univ.filter fun i : Fin (k' + 1) => a ∈ (x i).1) = Finset.univ := by
        ext i; simp [hx i 0, ha]
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
      simp [ha]
    · have hfilt : (Finset.univ.filter fun i : Fin (k' + 1) => a ∈ (x i).1) = ∅ := by
        ext i; simp [hx i 0, ha]
      rw [hfilt, Finset.card_empty]
      simp [ha]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    (mem_powersetCard.mp (x 0).2).2]

private lemma freqMomentReal_setUnionNo_lt_one {k' n t : ℕ} {p w : ℝ}
    (hp0 : 0 ≤ p) (ht1 : 1 ≤ t) (hw1 : w < 1)
    {x : Fin (k' + 1) → ↥(kSubsets n t)} (hx : SetUnionNo (k' + 1) n t w x) :
    ((k' + 1 : ℕ) : ℝ) * (t : ℝ) * w <
      freqMomentReal p n (flattenEncoded (kSubsetEncode (k' + 1)) x) := by
  let u := flattenEncoded (kSubsetEncode (k' + 1)) x
  let U := Finset.univ.biUnion fun i : Fin (k' + 1) => (x i).1
  have hterm : ∀ a ∈ U, (1 : ℝ) ≤
      if 0 < u.count a then ((u.count a : ℝ) ^ p) else 0 := fun a ha => by
    have hpos : 0 < u.count a := (count_pos_iff_mem_biUnion x a).mpr ha
    simp only [hpos, ↓reduceIte]
    exact Real.one_le_rpow (by exact_mod_cast hpos) hp0
  have hsum_le : (U.card : ℝ) ≤ freqMomentReal p n u := by
    calc (U.card : ℝ) = ∑ _a ∈ U, (1 : ℝ) := by simp
      _ ≤ ∑ a ∈ U, (if 0 < u.count a then ((u.count a : ℝ) ^ p) else 0) :=
            Finset.sum_le_sum hterm
      _ ≤ ∑ a : Fin n, (if 0 < u.count a then ((u.count a : ℝ) ^ p) else 0) :=
            Finset.sum_le_univ_sum_of_nonneg fun a => by split_ifs <;> positivity
  have hU_card : (t : ℝ) + ((k' + 1 : ℕ) - 1 : ℝ) * (t : ℝ) * w ≤ (U.card : ℝ) := by
    simpa [SetUnionNo_iff] using hx
  have hstrict :
      ((k' + 1 : ℕ) : ℝ) * (t : ℝ) * w < (t : ℝ) + ((k' + 1 : ℕ) - 1 : ℝ) * (t : ℝ) * w := by
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
    have : 0 < (1 - w) * (t : ℝ) := mul_pos (sub_pos.mpr hw1) ht_pos
    linarith
  exact hstrict.trans_le (hU_card.trans hsum_le)

section
universe uσ uβ uR

private lemma lemma_9_general {k' n t b : ℕ} {p α w δ : ℝ}
    (hp0 : 0 ≤ p) (ht1 : 1 ≤ t) (hw1 : w < 1)
    (hkw : α * ((k' + 1 : ℕ) : ℝ) ^ p ≤ ((k' + 1 : ℕ) : ℝ) * w)
    {σ : Type uσ} {β : Type uβ} {R : Type uR}
    (S : WhiteBoxStreaming σ (Fin n) β R) (enc : β → ℝ)
    (hSpace : S.SpaceLE b)
    (hSol : S.Solves ((k' + 1) * t) δ fun u y => approxFreqMomentRel p α n u (enc y)) :
    ∃ π : WhiteBoxProtocol.{0, 0, uσ, uR} k' (fun _ => ↥(kSubsets n t)) Bool,
      π.CommLE b ∧ π.Solves δ (setUnionRel (k' + 1) n t w) := by
  classical
  let len : Fin (k' + 1) → ℕ := fun _ => t
  let thresh : ℝ := α * (t : ℝ) * ((k' + 1 : ℕ) : ℝ) ^ p
  let dec : β → Bool := fun y => decide (enc y ≤ thresh)
  have hsum_len : ∑ _i : Fin (k' + 1), t = (k' + 1) * t := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hSol' : S.Solves (∑ i : Fin (k' + 1), len i) δ
      fun u y => approxFreqMomentRel p α n u (enc y) := by
    simpa [len, hsum_len] using hSol
  refine observation_7_streaming_to_communication S hSpace k' len (kSubsetEncode (k' + 1))
    (fun j s => kSubsetEncode_length j s) dec ?_ hSol'
  intro x y hy
  refine ⟨fun hYes => ?_, fun hNo => ?_⟩
  · have hFm : freqMomentReal p n (flattenEncoded (kSubsetEncode (k' + 1)) x) =
        (t : ℝ) * ((k' + 1 : ℕ) : ℝ) ^ p :=
      freqMomentReal_setUnionYes p hYes
    have hle : enc y ≤ thresh := by
      have h2 := hy.2
      rw [hFm] at h2
      dsimp only [thresh]
      linarith
    simp [dec, hle]
  · have hFm := freqMomentReal_setUnionNo_lt_one hp0 ht1 hw1 hNo
    have hthr : thresh ≤ ((k' + 1 : ℕ) : ℝ) * (t : ℝ) * w := by
      dsimp only [thresh]
      have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      nlinarith
    have hgt : thresh < enc y := hthr.trans_lt (hFm.trans_le hy.1)
    simp [dec, not_le.mpr hgt]

/-- **Lemma 9**: reducing `SU_{k,n,t,1/2}` to `α`-approximating `F_p` for `p ∈ [0, 1)`, where
`k = ⌈(2 * α) ^ (1 / (1 - p))⌉`. Holds for all `t ≥ 1`. -/
theorem lemma_9 {n t b : ℕ} {p α δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hα : 1 ≤ α)
    (ht1 : 1 ≤ t) {σ : Type uσ} {β : Type uβ} {R : Type uR}
    (S : WhiteBoxStreaming σ (Fin n) β R) (enc : β → ℝ)
    (hSpace : S.SpaceLE b) :
    let k := Nat.ceil ((2 * α) ^ (1 / (1 - p)))
    2 ≤ k →
    S.Solves (k * t) δ (fun u y => approxFreqMomentRel p α n u (enc y)) →
    ∃ π : WhiteBoxProtocol.{0, 0, uσ, uR} (k - 1) (fun _ => ↥(kSubsets n t)) Bool,
      π.CommLE b ∧ π.Solves δ (setUnionRel (k - 1 + 1) n t (1 / 2)) := by
  intro k hk2 hSol
  have hk_eq : k - 1 + 1 = k := by omega
  have hsub : 0 < 1 - p := sub_pos.mpr hp1
  have hk_ge : (2 * α) ^ (1 / (1 - p)) ≤ (k : ℝ) := Nat.le_ceil _
  have hpow : 2 * α ≤ (k : ℝ) ^ (1 - p) := by
    calc 2 * α = ((2 * α) ^ (1 / (1 - p))) ^ (1 - p) := by
          rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hsub.ne', Real.rpow_one]
      _ ≤ (k : ℝ) ^ (1 - p) := Real.rpow_le_rpow (by positivity) hk_ge hsub.le
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkw : α * ((k : ℝ)) ^ p ≤ (k : ℝ) * (1 / 2 : ℝ) := by
    have hsplit : (k : ℝ) = (k : ℝ) ^ p * (k : ℝ) ^ (1 - p) := by
      rw [← Real.rpow_add hk_pos, add_sub_cancel, Real.rpow_one]
    have hkp_nn : 0 ≤ (k : ℝ) ^ p := (Real.rpow_pos_of_pos hk_pos p).le
    calc α * (k : ℝ) ^ p = (2 * α) * (k : ℝ) ^ p * (1 / 2) := by ring
      _ ≤ (k : ℝ) ^ (1 - p) * (k : ℝ) ^ p * (1 / 2) := by gcongr
      _ = (k : ℝ) * (1 / 2 : ℝ) := by rw [mul_comm ((k : ℝ) ^ (1 - p)), ← hsplit]
  have hSol' : S.Solves ((k - 1 + 1) * t) δ fun u y => approxFreqMomentRel p α n u (enc y) := by
    simpa [hk_eq] using hSol
  exact lemma_9_general hp0 ht1 (by norm_num : (1 / 2 : ℝ) < 1)
    (by simpa [hk_eq] using hkw) S enc hSpace hSol'

/-- Quarter-threshold variant of Lemma 9 (`w = 1 / 4`, `k = ⌈(4 * α) ^ (1 / (1 - p))⌉`), matching
the strict `w < 1 / 2` hypothesis of `lemma_11_lt_half`. -/
theorem lemma_9_quarter {n t b : ℕ} {p α δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hα : 1 ≤ α)
    (ht1 : 1 ≤ t) {σ : Type uσ} {β : Type uβ} {R : Type uR}
    (S : WhiteBoxStreaming σ (Fin n) β R) (enc : β → ℝ)
    (hSpace : S.SpaceLE b) :
    let k := Nat.ceil ((4 * α) ^ (1 / (1 - p)))
    S.Solves (k * t) δ (fun u y => approxFreqMomentRel p α n u (enc y)) →
    ∃ π : WhiteBoxProtocol.{0, 0, uσ, uR} (k - 1) (fun _ => ↥(kSubsets n t)) Bool,
      π.CommLE b ∧ π.Solves δ (setUnionRel (k - 1 + 1) n t (1 / 4)) := by
  intro k hSol
  have hsub : 0 < 1 - p := sub_pos.mpr hp1
  have h1le : (1 : ℝ) ≤ 1 / (1 - p) := one_le_one_div hsub (by linarith)
  have h4le : (4 : ℝ) ≤ (4 * α) ^ (1 / (1 - p)) := by
    calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ (4 : ℝ) ^ (1 / (1 - p)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1le
      _ ≤ (4 * α) ^ (1 / (1 - p)) := Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
  have hk4 : 4 ≤ k := by
    have : (3 : ℝ) < (k : ℝ) := by linarith [Nat.le_ceil ((4 * α) ^ (1 / (1 - p)))]
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this : 3 < k)
  have hk_eq : k - 1 + 1 = k := by omega
  have hk_ge : (4 * α) ^ (1 / (1 - p)) ≤ (k : ℝ) := Nat.le_ceil _
  have hpow : 4 * α ≤ (k : ℝ) ^ (1 - p) := by
    calc 4 * α = ((4 * α) ^ (1 / (1 - p))) ^ (1 - p) := by
          rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hsub.ne', Real.rpow_one]
      _ ≤ (k : ℝ) ^ (1 - p) := Real.rpow_le_rpow (by positivity) hk_ge hsub.le
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkw : α * ((k : ℝ)) ^ p ≤ (k : ℝ) * (1 / 4 : ℝ) := by
    have hsplit : (k : ℝ) = (k : ℝ) ^ p * (k : ℝ) ^ (1 - p) := by
      rw [← Real.rpow_add hk_pos, add_sub_cancel, Real.rpow_one]
    have hkp_nn : 0 ≤ (k : ℝ) ^ p := (Real.rpow_pos_of_pos hk_pos p).le
    calc α * (k : ℝ) ^ p = (4 * α) * (k : ℝ) ^ p * (1 / 4) := by ring
      _ ≤ (k : ℝ) ^ (1 - p) * (k : ℝ) ^ p * (1 / 4) := by gcongr
      _ = (k : ℝ) * (1 / 4 : ℝ) := by rw [mul_comm ((k : ℝ) ^ (1 - p)), ← hsplit]
  have hSol' : S.Solves ((k - 1 + 1) * t) δ fun u y => approxFreqMomentRel p α n u (enc y) := by
    simpa [hk_eq] using hSol
  exact lemma_9_general hp0 ht1 (by norm_num : (1 / 4 : ℝ) < 1)
    (by simpa [hk_eq] using hkw) S enc hSpace hSol'

end

private lemma convex_rpow_secant_bound {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 2 ≤ k)
    {y : ℝ} (hy1 : 1 ≤ y) (hyk : y ≤ k) :
    y ^ p ≤ 1 + ((y - 1) / ((k : ℝ) - 1)) * (k : ℝ) ^ p := by
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  let s : ℝ := (y - 1) / ((k : ℝ) - 1)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hy1) hk1_pos.le
  have hs1 : 0 ≤ 1 - s := by
    rw [sub_nonneg]
    exact (div_le_one hk1_pos).mpr (by linarith)
  have hcomb : (1 - s) * 1 + s * (k : ℝ) = y := by
    dsimp only [s]
    field_simp
    ring
  have hconv := (convexOn_rpow hp.le).2 (Set.mem_Ici.mpr zero_le_one)
    (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ k)) hs1 hs0 (sub_add_cancel 1 s)
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at hconv
  have hcomb' : 1 - s + s * (k : ℝ) = y := by linarith
  rw [hcomb'] at hconv
  exact hconv.trans (by linarith)

private lemma freqMomentReal_setUnionNo_gt_one {k' n t : ℕ} {p w : ℝ}
    (hp : 1 < p) (hk : 1 ≤ k') (ht1 : 1 ≤ t) (hw1 : w < 1)
    (hw_eq : w = 1 - ((k' + 1 : ℕ) : ℝ) ^ (-(p - 1)) / 2)
    {x : Fin (k' + 1) → ↥(kSubsets n t)} (hx : SetUnionNo (k' + 1) n t w x) :
    freqMomentReal p n (flattenEncoded (kSubsetEncode (k' + 1)) x) <
      2 * ((k' + 1 : ℕ) : ℝ) * (t : ℝ) := by
  classical
  let k := k' + 1
  let u := flattenEncoded (kSubsetEncode k) x
  let supp := Finset.univ.filter fun a : Fin n => 0 < u.count a
  have hk2 : 2 ≤ k := by omega
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk1_ge : ((k : ℝ) / 2) ≤ (k : ℝ) - 1 := by linarith
  have hle_k : ∀ a : Fin n, u.count a ≤ k := fun a => by
    rw [count_flattenEncoded_kSubsetEncode]
    exact (Finset.card_filter_le Finset.univ _).trans_eq (by simp [k])
  have hpt : ∀ a ∈ supp,
      ((u.count a : ℝ) ^ p) ≤
        1 + (((u.count a : ℝ) - 1) / ((k : ℝ) - 1)) * (k : ℝ) ^ p := fun a ha =>
    convex_rpow_secant_bound hp hk2 (by exact_mod_cast (Finset.mem_filter.mp ha).2)
      (by exact_mod_cast hle_k a)
  have hsupp_eq_biUnion : supp = Finset.univ.biUnion fun i : Fin k => (x i).1 := by
    ext a
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact count_pos_iff_mem_biUnion x a
  have hsum_supp : (∑ a ∈ supp, (u.count a : ℝ)) = (k : ℝ) * (t : ℝ) := by
    have htot : (∑ a : Fin n, (u.count a : ℝ)) = (k : ℝ) * (t : ℝ) := by
      exact_mod_cast sum_count_flattenEncoded_kSubsetEncode x
    rw [← htot, ← Finset.sum_subset (Finset.subset_univ supp)]
    intro a _ ha
    have h0 : u.count a = 0 :=
      Nat.eq_zero_of_not_pos (fun h => ha (Finset.mem_filter.mpr ⟨mem_univ _, h⟩))
    simp [h0]
  have hsupp_card_lo : (k : ℝ) * (t : ℝ) * w < (supp.card : ℝ) := by
    have hNo : (t : ℝ) + ((k : ℝ) - 1) * (t : ℝ) * w ≤ (supp.card : ℝ) := by
      simpa [SetUnionNo_iff, hsupp_eq_biUnion, k] using hx
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
    have : 0 < (1 - w) * (t : ℝ) := mul_pos (sub_pos.mpr hw1) ht_pos
    linarith
  have hsupp_card_hi : (supp.card : ℝ) ≤ (k : ℝ) * (t : ℝ) := by
    have h1 : (supp.card : ℝ) = ∑ _a ∈ supp, (1 : ℝ) := by simp
    have h2 : ∑ _a ∈ supp, (1 : ℝ) ≤ ∑ a ∈ supp, (u.count a : ℝ) :=
      Finset.sum_le_sum fun a ha => by exact_mod_cast (Finset.mem_filter.mp ha).2
    linarith [h1, h2, hsum_supp]
  have hFm_eq : freqMomentReal p n u = ∑ a ∈ supp, ((u.count a : ℝ) ^ p) := by
    simp only [freqMomentReal, supp, Finset.sum_filter]
  have hbound1 : freqMomentReal p n u ≤
      (supp.card : ℝ) + (((k : ℝ) * (t : ℝ) - (supp.card : ℝ)) / ((k : ℝ) - 1)) * (k : ℝ) ^ p := by
    rw [hFm_eq]
    refine (Finset.sum_le_sum hpt).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul,
      ← Finset.sum_div, Finset.sum_sub_distrib, hsum_supp, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hnum_lt : (k : ℝ) * (t : ℝ) - (supp.card : ℝ) < (k : ℝ) * (t : ℝ) * (1 - w) := by
    linarith
  have hkp_pos : 0 < (k : ℝ) ^ p := by positivity
  have hdiv_lt :
      (((k : ℝ) * (t : ℝ) - (supp.card : ℝ)) / ((k : ℝ) - 1)) * (k : ℝ) ^ p <
        ((k : ℝ) * (t : ℝ) * (1 - w) / ((k : ℝ) / 2)) * (k : ℝ) ^ p := by
    refine mul_lt_mul_of_pos_right ?_ hkp_pos
    have hden : ((k : ℝ) * (t : ℝ) - (supp.card : ℝ)) / ((k : ℝ) - 1) ≤
        ((k : ℝ) * (t : ℝ) - (supp.card : ℝ)) / ((k : ℝ) / 2) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hsupp_card_hi) (by linarith) hk1_ge
    exact hden.trans_lt (div_lt_div_of_pos_right hnum_lt (by linarith))
  have hcancel :
      ((k : ℝ) * (t : ℝ) * (1 - w) / ((k : ℝ) / 2)) * (k : ℝ) ^ p = (k : ℝ) * (t : ℝ) := by
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    have hsub : 1 - w = (k : ℝ) ^ (-(p - 1)) / 2 := by rw [hw_eq]; ring
    rw [hsub]
    have hkp : (k : ℝ) ^ (-(p - 1)) * (k : ℝ) ^ p = (k : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      have : -(p - 1) + p = 1 := by ring
      rw [this, Real.rpow_one]
    calc ((k : ℝ) * (t : ℝ) * ((k : ℝ) ^ (-(p - 1)) / 2) / ((k : ℝ) / 2)) * (k : ℝ) ^ p
        = (t : ℝ) * ((k : ℝ) ^ (-(p - 1)) * (k : ℝ) ^ p) := by field_simp
      _ = (k : ℝ) * (t : ℝ) := by rw [hkp]; ring
  linarith

section
universe uσ uβ uR

/-- **Lemma 10**: reducing `SU_{k,n,t,w}` to `α`-approximating `F_p` for `p > 1`, where
`k = ⌈(2 * α) ^ (1 / (p - 1))⌉` and `w = 1 - k ^ (-(p - 1)) / 2`. Holds for all `t ≥ 1`. -/
theorem lemma_10 {n t b : ℕ} {p α δ : ℝ} (hp : 1 < p) (hα : 1 ≤ α) (ht1 : 1 ≤ t)
    {σ : Type uσ} {β : Type uβ} {R : Type uR}
    (S : WhiteBoxStreaming σ (Fin n) β R) (enc : β → ℝ) (hSpace : S.SpaceLE b) :
    let k := Nat.ceil ((2 * α) ^ (1 / (p - 1)))
    let w := 1 - (k : ℝ) ^ (-(p - 1)) / 2
    S.Solves (k * t) δ (fun u y => approxFreqMomentRel p α n u (enc y)) →
    ∃ π : WhiteBoxProtocol.{0, 0, uσ, uR} (k - 1) (fun _ => ↥(kSubsets n t)) Bool,
      π.CommLE b ∧ π.Solves δ (setUnionRel (k - 1 + 1) n t w) := by
  intro k w hSol
  classical
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h2a_gt : 1 < 2 * α := by linarith
  have hk_gt1 : (1 : ℝ) < (2 * α) ^ (1 / (p - 1)) :=
    Real.one_lt_rpow h2a_gt (one_div_pos.mpr hp1)
  have hk2 : 2 ≤ k := by
    have : 1 < k := Nat.lt_ceil.mpr (by simpa using hk_gt1)
    omega
  have hk_eq : k - 1 + 1 = k := by omega
  have hk_r : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hw1 : w < 1 := by
    dsimp only [w]
    have : 0 < (k : ℝ) ^ (-(p - 1)) := Real.rpow_pos_of_pos (by linarith) _
    linarith
  have hk_ge : (2 * α) ^ (1 / (p - 1)) ≤ (k : ℝ) := Nat.le_ceil _
  have hpow : 2 * α ≤ (k : ℝ) ^ (p - 1) := by
    calc 2 * α = ((2 * α) ^ (1 / (p - 1))) ^ (p - 1) := by
          rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hp1.ne', Real.rpow_one]
      _ ≤ (k : ℝ) ^ (p - 1) := Real.rpow_le_rpow (by positivity) hk_ge hp1.le
  have hthresh : α * (2 * (k : ℝ) * (t : ℝ)) ≤ (t : ℝ) * (k : ℝ) ^ p := by
    have hsplit : (k : ℝ) ^ p = (k : ℝ) * (k : ℝ) ^ (p - 1) := by
      rw [← Real.rpow_one_add' (by linarith : (0 : ℝ) ≤ k) (by linarith : 1 + (p - 1) ≠ 0)]
      ring_nf
    rw [hsplit]
    calc α * (2 * (k : ℝ) * (t : ℝ)) = (t : ℝ) * (k : ℝ) * (2 * α) := by ring
      _ ≤ (t : ℝ) * (k : ℝ) * (k : ℝ) ^ (p - 1) := by gcongr
      _ = (t : ℝ) * ((k : ℝ) * (k : ℝ) ^ (p - 1)) := by ring
  let len : Fin (k - 1 + 1) → ℕ := fun _ => t
  let thresh : ℝ := α * (2 * (k : ℝ) * (t : ℝ))
  let dec : β → Bool := fun y => decide (thresh ≤ enc y)
  have hsum_len : ∑ _i : Fin (k - 1 + 1), t = k * t := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hk_eq]
  have hSol' : S.Solves (∑ i : Fin (k - 1 + 1), len i) δ
      fun u y => approxFreqMomentRel p α n u (enc y) := by
    simpa [len, hsum_len] using hSol
  refine observation_7_streaming_to_communication S hSpace (k - 1) len
    (kSubsetEncode (k - 1 + 1)) (fun j s => kSubsetEncode_length j s) dec ?_ hSol'
  intro x y hy
  have hkr : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by rw [hk_eq]
  refine ⟨fun hYes => ?_, fun hNo => ?_⟩
  · have hFm : freqMomentReal p n (flattenEncoded (kSubsetEncode (k - 1 + 1)) x) =
        (t : ℝ) * ((k - 1 + 1 : ℕ) : ℝ) ^ p :=
      freqMomentReal_setUnionYes p hYes
    rw [hkr] at hFm
    have hge : thresh ≤ enc y := hthresh.trans (hFm ▸ hy.1)
    exact decide_eq_true hge
  · have hFm := freqMomentReal_setUnionNo_gt_one hp (by omega : 1 ≤ k - 1) ht1 hw1
      (by rw [hkr]) hNo
    rw [hkr] at hFm
    have hlt : enc y < thresh := by
      have := hy.2
      have h1 : α * freqMomentReal p n (flattenEncoded (kSubsetEncode (k - 1 + 1)) x) <
          α * (2 * (k : ℝ) * (t : ℝ)) :=
        mul_lt_mul_of_pos_left hFm (by linarith)
      linarith
    exact decide_eq_false (not_le.mpr hlt)

end

private lemma space_lower_of_exp_bound {k C : ℕ} {δ c : ℝ} (hk1 : 1 ≤ k) (hδ : 1 / 2 < δ)
    (hbound : 2 * δ - 1 ≤ (k : ℝ) * (2 : ℝ) ^ C * Real.exp (-c)) :
    c / Real.log 2 - Real.logb 2 k - Real.logb 2 (1 / (2 * δ - 1)) ≤ (C : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap : 0 < 2 * δ - 1 := by linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hlog_le : Real.log (2 * δ - 1) ≤ Real.log ((k : ℝ) * (2 : ℝ) ^ C * Real.exp (-c)) :=
    Real.log_le_log hgap hbound
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul hk_pos.ne' (by positivity), Real.log_pow, Real.log_exp] at hlog_le
  have hdiv : Real.log (2 * δ - 1) / Real.log 2 ≤
      Real.log k / Real.log 2 + (C : ℝ) - c / Real.log 2 := by
    have h1 := div_le_div_of_nonneg_right hlog_le hlog2.le
    calc Real.log (2 * δ - 1) / Real.log 2
        ≤ (Real.log k + (C : ℝ) * Real.log 2 + -c) / Real.log 2 := h1
      _ = Real.log k / Real.log 2 + (C : ℝ) - c / Real.log 2 := by
          field_simp
          ring
  have hlogb_inv : Real.logb 2 (1 / (2 * δ - 1)) = - (Real.log (2 * δ - 1) / Real.log 2) := by
    rw [Real.logb, one_div, Real.log_inv, neg_div]
  have hlogb_k : Real.logb 2 k = Real.log k / Real.log 2 := rfl
  rw [hlogb_inv, hlogb_k]
  linarith

/-- **Theorem 1** (`p ∈ [0, 1)`): any white-box streaming algorithm that `α`-approximates `F_p` on
streams of length at most `n` over `[n]` with success probability `δ > 1/2` requires
`Ω_p(α ^ (-1 / (1 - p)) * n - O_p(log n))` bits of memory. -/
theorem theorem_1_lt_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {δ : ℝ} (hδ : 1 / 2 < δ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {n : ℕ} {α : ℝ}, 1 ≤ α →
      ∀ {σ β R : Type*} (S : WhiteBoxStreaming σ (Fin n) β R) (enc : β → ℝ) {b : ℕ},
        S.SpaceLE b →
        (∀ m ≤ n, S.Solves m δ fun u y => approxFreqMomentRel p α n u (enc y)) →
        c₁ * α ^ (-(1 / (1 - p))) * (n : ℝ) - c₂ * Real.logb 2 (n + 2) ≤ (b : ℝ) := by
  have hsub : 0 < 1 - p := sub_pos.mpr hp1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := 4 ^ (1 / (1 - p))
  have hA_pos : 0 < A := by positivity
  let c₁ : ℝ := 1 / (512 * A * Real.log 2)
  have hc₁ : 0 < c₁ := by positivity
  have hgap : 0 < 2 * δ - 1 := by linarith
  let c₀ : ℝ := max 0 (Real.logb 2 (1 / (2 * δ - 1)))
  let c₂ : ℝ := max (1 + c₀) (4 * A * c₁)
  have hc₂ : 0 < c₂ := lt_of_lt_of_le (by positivity : 0 < 1 + c₀) (le_max_left _ _)
  refine ⟨c₁, hc₁, c₂, hc₂, fun {n α} hα {σ β R} S enc {b} hSpace hSol => ?_⟩
  let k := Nat.ceil ((4 * α) ^ (1 / (1 - p)))
  have h1le : (1 : ℝ) ≤ 1 / (1 - p) := one_le_one_div hsub (by linarith)
  have h4α_ge : (4 : ℝ) ≤ (4 * α) ^ (1 / (1 - p)) := by
    calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ (4 : ℝ) ^ (1 / (1 - p)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1le
      _ ≤ (4 * α) ^ (1 / (1 - p)) := Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
  have hk4 : 4 ≤ k := by
    have : (3 : ℝ) < (k : ℝ) := by linarith [Nat.le_ceil ((4 * α) ^ (1 / (1 - p)))]
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this : 3 < k)
  have hk_le_real : (k : ℝ) ≤ 2 * A * α ^ (1 / (1 - p)) := by
    have hmul : (4 * α) ^ (1 / (1 - p)) = A * α ^ (1 / (1 - p)) :=
      Real.mul_rpow (by norm_num) (by linarith)
    have ha_ge1 : 1 ≤ A * α ^ (1 / (1 - p)) := by linarith
    calc (k : ℝ) ≤ (4 * α) ^ (1 / (1 - p)) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ = A * α ^ (1 / (1 - p)) + 1 := by rw [hmul]
      _ ≤ 2 * A * α ^ (1 / (1 - p)) := by linarith
  have hlog_n2 : 1 ≤ Real.logb 2 ((n : ℝ) + 2) := by
    rw [Real.logb, one_le_div hlog2]
    exact Real.log_le_log (by norm_num) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  by_cases hn_big : 2 * k ≤ n
  · let t := n / (2 * k)
    have ht1 : 1 ≤ t := Nat.div_pos hn_big (by omega)
    have hk_eq : k - 1 + 1 = k := by omega
    have h2kt : 2 * (k - 1 + 1) * t ≤ n := by
      rw [hk_eq, mul_comm (2 * k) t]
      exact Nat.div_mul_le_self n (2 * k)
    have hkt_le_n : k * t ≤ n := by
      have h2kt' : 2 * k * t ≤ n := by simpa [hk_eq] using h2kt
      nlinarith
    obtain ⟨π, hC, hS⟩ := lemma_9_quarter hp0 hp1 hα ht1 S enc hSpace
      (hSol (k * t) hkt_le_n)
    have h11 := lemma_11_lt_half (by omega : 1 ≤ k - 1) h2kt (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num) π hC hS
    have hexp_bound :
        2 * δ - 1 ≤ ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ b *
          Real.exp (- ((t : ℝ) / 32)) := by
      refine h11.trans_eq ?_
      ring_nf
    have hsp := space_lower_of_exp_bound (by omega : 1 ≤ k - 1) hδ hexp_bound
    have ht_lo : (n : ℝ) / (4 * (k : ℝ)) ≤ (t : ℝ) := by
      have hdiv_n : n < (t + 1) * (2 * k) := by
        have := Nat.lt_div_mul_add (a := n) (by omega : 0 < 2 * k)
        simpa [t, Nat.add_mul, Nat.one_mul] using this
      have hdiv_r : (n : ℝ) < ((t + 1 : ℕ) : ℝ) * ((2 * k : ℕ) : ℝ) := by exact_mod_cast hdiv_n
      have ht_ge1_r : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hdiv_r' : (n : ℝ) < ((t : ℝ) + 1) * (2 * (k : ℝ)) := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hdiv_r
      have hn_le : (n : ℝ) ≤ 4 * (t : ℝ) * (k : ℝ) := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hterm1 : c₁ * α ^ (-(1 / (1 - p))) * (n : ℝ) ≤ (t : ℝ) / (32 * Real.log 2) := by
      have ha_inv : α ^ (-(1 / (1 - p))) = (α ^ (1 / (1 - p)))⁻¹ :=
        Real.rpow_neg (by linarith) _
      have h_le : (n : ℝ) / (4 * (2 * A * α ^ (1 / (1 - p)))) ≤ (t : ℝ) := by
        refine le_trans ?_ ht_lo
        have hpos_den : 0 < 4 * (k : ℝ) := by positivity
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) hpos_den (by nlinarith)
      rw [ha_inv]
      calc c₁ * (α ^ (1 / (1 - p)))⁻¹ * (n : ℝ)
          = ((n : ℝ) / (4 * (2 * A * α ^ (1 / (1 - p))))) / (64 * Real.log 2) := by
            dsimp only [c₁]; field_simp; ring
        _ ≤ (t : ℝ) / (64 * Real.log 2) := by gcongr
        _ ≤ (t : ℝ) / (32 * Real.log 2) := by
            have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
            exact div_le_div_of_nonneg_left ht_nn (by positivity) (by linarith)
    have hlog_k : Real.logb 2 ((k - 1 : ℕ) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
      rw [Real.logb, Real.logb]
      gcongr
      · exact_mod_cast (by omega : 0 < k - 1)
      · exact_mod_cast (by omega : k - 1 ≤ n + 2)
    have hc2_ge : 1 + c₀ ≤ c₂ := le_max_left _ _
    have hlog_c0 : Real.logb 2 (1 / (2 * δ - 1)) ≤ c₀ := le_max_right _ _
    have hc2_bound : Real.logb 2 ((k - 1 : ℕ) : ℝ) + Real.logb 2 (1 / (2 * δ - 1)) ≤
        c₂ * Real.logb 2 ((n : ℝ) + 2) := by
      calc Real.logb 2 ((k - 1 : ℕ) : ℝ) + Real.logb 2 (1 / (2 * δ - 1))
          ≤ Real.logb 2 ((n : ℝ) + 2) + c₀ := by linarith
        _ ≤ Real.logb 2 ((n : ℝ) + 2) + c₀ * Real.logb 2 ((n : ℝ) + 2) := by
            have : c₀ ≤ c₀ * Real.logb 2 ((n : ℝ) + 2) :=
              le_mul_of_one_le_right (le_max_left _ _) hlog_n2
            linarith
        _ = (1 + c₀) * Real.logb 2 ((n : ℝ) + 2) := by ring
        _ ≤ c₂ * Real.logb 2 ((n : ℝ) + 2) := by gcongr
    have hdiv32 : ((t : ℝ) / 32) / Real.log 2 = (t : ℝ) / (32 * Real.log 2) := by ring
    rw [hdiv32] at hsp
    linarith
  · have hn_lt : (n : ℝ) < 2 * (k : ℝ) := by exact_mod_cast Nat.lt_of_not_le hn_big
    have ha_inv : α ^ (-(1 / (1 - p))) = (α ^ (1 / (1 - p)))⁻¹ := Real.rpow_neg (by linarith) _
    have hn_bound : c₁ * α ^ (-(1 / (1 - p))) * (n : ℝ) ≤ 4 * A * c₁ := by
      have hn_lt' : (n : ℝ) ≤ 4 * A * α ^ (1 / (1 - p)) := by linarith
      rw [ha_inv]
      calc c₁ * (α ^ (1 / (1 - p)))⁻¹ * (n : ℝ)
          ≤ c₁ * (α ^ (1 / (1 - p)))⁻¹ * (4 * A * α ^ (1 / (1 - p))) := by gcongr
        _ = 4 * A * c₁ := by
            have ha_pos : 0 < α ^ (1 / (1 - p)) := Real.rpow_pos_of_pos (by linarith) _
            field_simp
    have hc2_ge : 4 * A * c₁ ≤ c₂ := le_max_right _ _
    have hb_nn : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hc2_log : c₁ * α ^ (-(1 / (1 - p))) * (n : ℝ) ≤ c₂ * Real.logb 2 ((n : ℝ) + 2) := by
      calc c₁ * α ^ (-(1 / (1 - p))) * (n : ℝ) ≤ 4 * A * c₁ := hn_bound
        _ ≤ c₂ := hc2_ge
        _ ≤ c₂ * Real.logb 2 ((n : ℝ) + 2) := le_mul_of_one_le_right hc₂.le hlog_n2
    linarith

/-- **Theorem 1** (`p > 1`, repaired exponent `-(2*p - 1)/(p - 1)`): any white-box streaming
algorithm that `α`-approximates `F_p` on streams of length at most `n` over `[n]` with success
probability `δ > 1/2` requires `Ω_p(α ^ (-(2 * p - 1) / (p - 1)) * n - O_p(log n))` bits of
memory. See Section 4.2 counterexamples for why the hybrid slack regime `2*k*t ≤ (1-w)*n` yields
exponent `-(2 * p - 1) / (p - 1)` rather than `-p / (p - 1)`. -/
theorem theorem_1_gt_one_repaired {p : ℝ} (hp : 1 < p) {δ : ℝ} (hδ : 1 / 2 < δ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {n : ℕ} {α : ℝ}, 1 ≤ α →
      ∀ {σ β R : Type*} (S : WhiteBoxStreaming σ (Fin n) β R) (enc : β → ℝ) {b : ℕ},
        S.SpaceLE b →
        (∀ m ≤ n, S.Solves m δ fun u y => approxFreqMomentRel p α n u (enc y)) →
        c₁ * α ^ (-((2 * p - 1) / (p - 1))) * (n : ℝ) - c₂ * Real.logb 2 (n + 2) ≤ (b : ℝ) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := 2 ^ (1 / (p - 1))
  let D : ℝ := 2 * B
  have hB_pos : 0 < B := by positivity
  have hD_pos : 0 < D := by positivity
  let K0 : ℝ := Real.log (3 / 2) - 1 / 3
  have hK0_pos : 0 < K0 := by
    have hexp_lt : Real.exp (1 / 3) < 3 / 2 := by
      have h1 : Real.exp (1 / 3) ^ 3 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have h2 : Real.exp 1 < (3 / 2 : ℝ) ^ 3 := by
        have := Real.exp_one_lt_d9
        norm_num at this ⊢
        linarith
      exact lt_of_pow_lt_pow_left₀ 3 (by positivity) (by rw [h1]; exact h2)
    have : (1 / 3 : ℝ) < Real.log (3 / 2) := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt
    dsimp only [K0]
    linarith
  let c₁ : ℝ := K0 / (16 * Real.log 2 * D ^ (2 * p - 1))
  have hc₁ : 0 < c₁ := by positivity
  have hgap : 0 < 2 * δ - 1 := by linarith
  let c₀ : ℝ := max 0 (Real.logb 2 (1 / (2 * δ - 1)))
  let c₂ : ℝ := max (1 + c₀) (4 * D ^ p * c₁)
  have hc₂ : 0 < c₂ := lt_of_lt_of_le (by positivity : 0 < 1 + c₀) (le_max_left _ _)
  refine ⟨c₁, hc₁, c₂, hc₂, fun {n α} hα {σ β R} S enc {b} hSpace hSol => ?_⟩
  let k := Nat.ceil ((2 * α) ^ (1 / (p - 1)))
  let w : ℝ := 1 - (k : ℝ) ^ (-(p - 1)) / 2
  have h2a_gt : 1 < 2 * α := by linarith
  have hk_gt1 : (1 : ℝ) < (2 * α) ^ (1 / (p - 1)) :=
    Real.one_lt_rpow h2a_gt (one_div_pos.mpr hp1)
  have hk2 : 2 ≤ k := by
    have : 1 < k := Nat.lt_ceil.mpr (by simpa using hk_gt1)
    omega
  have hk_r : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk_pos : (0 : ℝ) < k := by linarith
  have hk_le_real : (k : ℝ) ≤ D * α ^ (1 / (p - 1)) := by
    have hmul : (2 * α) ^ (1 / (p - 1)) = B * α ^ (1 / (p - 1)) :=
      Real.mul_rpow (by norm_num) (by linarith)
    have hba_ge1 : 1 ≤ B * α ^ (1 / (p - 1)) := by
      rw [← hmul]
      exact hk_gt1.le
    calc (k : ℝ) ≤ (2 * α) ^ (1 / (p - 1)) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ = B * α ^ (1 / (p - 1)) + 1 := by rw [hmul]
      _ ≤ 2 * B * α ^ (1 / (p - 1)) := by linarith
      _ = D * α ^ (1 / (p - 1)) := rfl
  have hw0 : 0 < w := by
    dsimp only [w]
    have : (k : ℝ) ^ (-(p - 1)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk_r.le (by linarith)
    linarith
  have hw1 : w < 1 := by
    dsimp only [w]
    have : 0 < (k : ℝ) ^ (-(p - 1)) := Real.rpow_pos_of_pos hk_pos _
    linarith
  have h1w : 1 - w = (k : ℝ) ^ (-(p - 1)) / 2 := by dsimp only [w]; ring
  let t : ℕ := Nat.floor ((1 - w) * (n : ℝ) / (2 * (k : ℝ)))
  have hlog_n2 : 1 ≤ Real.logb 2 ((n : ℝ) + 2) := by
    rw [Real.logb, one_le_div hlog2]
    exact Real.log_le_log (by norm_num) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hpow_D :
      ((k : ℝ) ^ (2 * p - 1)) ≤ D ^ (2 * p - 1) * α ^ ((2 * p - 1) / (p - 1)) := by
    have hle1 : (k : ℝ) ^ (2 * p - 1) ≤ (D * α ^ (1 / (p - 1))) ^ (2 * p - 1) :=
      Real.rpow_le_rpow hk_pos.le hk_le_real (by linarith)
    have hmul : (D * α ^ (1 / (p - 1))) ^ (2 * p - 1) =
        D ^ (2 * p - 1) * (α ^ (1 / (p - 1))) ^ (2 * p - 1) :=
      Real.mul_rpow hD_pos.le (by positivity)
    have h2 : (α ^ (1 / (p - 1))) ^ (2 * p - 1) = α ^ ((2 * p - 1) / (p - 1)) := by
      rw [← Real.rpow_mul (by linarith)]
      congr 1
      ring
    rw [hmul, h2] at hle1
    exact hle1
  by_cases ht1 : 1 ≤ t
  · have ht_r : (t : ℝ) ≤ (1 - w) * (n : ℝ) / (2 * (k : ℝ)) := Nat.floor_le (by positivity)
    have hk_eq : k - 1 + 1 = k := by omega
    have hn_slack : 2 * ((k - 1 + 1 : ℕ) : ℝ) * (t : ℝ) ≤ (1 - w) * (n : ℝ) := by
      rw [hk_eq]
      rw [le_div_iff₀ (by positivity)] at ht_r
      linarith
    have hkt_le_n : k * t ≤ n := by
      have h1 : ((k * t : ℕ) : ℝ) ≤ (n : ℝ) := by
        have h1a : (k : ℝ) * (t : ℝ) ≤ 2 * (k : ℝ) * (t : ℝ) := by
          nlinarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]
        have h1b : (1 - w) * (n : ℝ) ≤ (n : ℝ) := by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
        have hn_slack' : 2 * (k : ℝ) * (t : ℝ) ≤ (1 - w) * (n : ℝ) := by
          simpa [hk_eq] using hn_slack
        push_cast
        linarith
      exact_mod_cast h1
    obtain ⟨π, hC, hS⟩ := lemma_10 hp hα ht1 S enc hSpace (hSol (k * t) hkt_le_n)
    have h11 := lemma_11_slack (by omega : 1 ≤ k - 1) hn_slack hw0 hw1 π hC hS
    have hexp_bound : 2 * δ - 1 ≤ ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ b *
        Real.exp (-(K0 * (t : ℝ) * (1 - w))) := by
      refine h11.trans_eq ?_
      dsimp only [K0]
      ring_nf
    have hsp := space_lower_of_exp_bound (by omega : 1 ≤ k - 1) hδ hexp_bound
    have ht_lo : (1 - w) * (n : ℝ) / (4 * (k : ℝ)) ≤ (t : ℝ) := by
      have hlt : (1 - w) * (n : ℝ) / (2 * (k : ℝ)) < (t : ℝ) + 1 := Nat.lt_floor_add_one _
      have ht_ge1_r : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      rw [div_lt_iff₀ (by positivity)] at hlt
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h1w2_lo : (1 - w) ^ 2 * (n : ℝ) / (4 * (k : ℝ)) ≤ (t : ℝ) * (1 - w) := by
      have h1w_pos : 0 < 1 - w := sub_pos.mpr hw1
      calc (1 - w) ^ 2 * (n : ℝ) / (4 * (k : ℝ))
          = ((1 - w) * (n : ℝ) / (4 * (k : ℝ))) * (1 - w) := by ring
        _ ≤ (t : ℝ) * (1 - w) := mul_le_mul_of_nonneg_right ht_lo h1w_pos.le
    have h1w_sq : (1 - w) ^ 2 / (4 * (k : ℝ)) = 1 / (16 * (k : ℝ) ^ (2 * p - 1)) := by
      rw [h1w]
      have hpow2 : ((k : ℝ) ^ (-(p - 1))) ^ 2 * (k : ℝ) ^ (2 * p - 1) = (k : ℝ) := by
        rw [← Real.rpow_natCast ((k : ℝ) ^ (-(p - 1))), ← Real.rpow_mul hk_pos.le,
          ← Real.rpow_add hk_pos]
        have : -(p - 1) * ((2 : ℕ) : ℝ) + (2 * p - 1) = 1 := by norm_num; ring
        rw [this, Real.rpow_one]
      have hne1 : (k : ℝ) ^ (-(p - 1)) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
      have hne2 : (k : ℝ) ^ (2 * p - 1) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
      calc (((k : ℝ) ^ (-(p - 1)) / 2) ^ 2) / (4 * (k : ℝ))
          = ((k : ℝ) ^ (-(p - 1))) ^ 2 / (16 * (k : ℝ)) := by ring
        _ = ((k : ℝ) ^ (-(p - 1))) ^ 2 /
              (16 * (((k : ℝ) ^ (-(p - 1))) ^ 2 * (k : ℝ) ^ (2 * p - 1))) := by rw [hpow2]
        _ = 1 / (16 * (k : ℝ) ^ (2 * p - 1)) := by field_simp
    have hc1_bound : c₁ * α ^ (-((2 * p - 1) / (p - 1))) * (n : ℝ) ≤
        K0 * (t : ℝ) * (1 - w) / Real.log 2 := by
      have ha_inv : α ^ (-((2 * p - 1) / (p - 1))) = (α ^ ((2 * p - 1) / (p - 1)))⁻¹ :=
        Real.rpow_neg (by linarith) _
      have h_le : (n : ℝ) / (16 * (D ^ (2 * p - 1) * α ^ ((2 * p - 1) / (p - 1)))) ≤
          (t : ℝ) * (1 - w) := by
        refine le_trans ?_ h1w2_lo
        rw [show (1 - w) ^ 2 * (n : ℝ) / (4 * (k : ℝ)) =
            (n : ℝ) * ((1 - w) ^ 2 / (4 * (k : ℝ))) by ring, h1w_sq]
        rw [show (n : ℝ) * (1 / (16 * (k : ℝ) ^ (2 * p - 1))) =
            (n : ℝ) / (16 * (k : ℝ) ^ (2 * p - 1)) by ring]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by gcongr)
      rw [ha_inv]
      have hDne : D ^ (2 * p - 1) ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
      have hane : α ^ ((2 * p - 1) / (p - 1)) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
      calc c₁ * (α ^ ((2 * p - 1) / (p - 1)))⁻¹ * (n : ℝ)
          = (K0 / Real.log 2) *
              ((n : ℝ) / (16 * (D ^ (2 * p - 1) * α ^ ((2 * p - 1) / (p - 1))))) := by
            dsimp only [c₁]; field_simp
        _ ≤ (K0 / Real.log 2) * ((t : ℝ) * (1 - w)) :=
            mul_le_mul_of_nonneg_left h_le (by positivity)
        _ = K0 * (t : ℝ) * (1 - w) / Real.log 2 := by ring
    have hk_le_n : k - 1 ≤ n := by
      have hk_r_le : (k : ℝ) ≤ (n : ℝ) := by
        have h1 : (k : ℝ) * (t : ℝ) ≤ (k * t : ℕ) := by push_cast; rfl
        have h2 : ((k * t : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkt_le_n
        have h3 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
        nlinarith
      have : k ≤ n := by exact_mod_cast hk_r_le
      omega
    have hlog_k : Real.logb 2 ((k - 1 : ℕ) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
      rw [Real.logb, Real.logb]
      gcongr
      · exact_mod_cast (by omega : 0 < k - 1)
      · exact_mod_cast (by omega : k - 1 ≤ n + 2)
    have hc2_ge : 1 + c₀ ≤ c₂ := le_max_left _ _
    have hlog_c0 : Real.logb 2 (1 / (2 * δ - 1)) ≤ c₀ := le_max_right _ _
    have hc2_bound : Real.logb 2 ((k - 1 : ℕ) : ℝ) + Real.logb 2 (1 / (2 * δ - 1)) ≤
        c₂ * Real.logb 2 ((n : ℝ) + 2) := by
      calc Real.logb 2 ((k - 1 : ℕ) : ℝ) + Real.logb 2 (1 / (2 * δ - 1))
          ≤ Real.logb 2 ((n : ℝ) + 2) + c₀ := by linarith
        _ ≤ Real.logb 2 ((n : ℝ) + 2) + c₀ * Real.logb 2 ((n : ℝ) + 2) := by
            have : c₀ ≤ c₀ * Real.logb 2 ((n : ℝ) + 2) :=
              le_mul_of_one_le_right (le_max_left _ _) hlog_n2
            linarith
        _ = (1 + c₀) * Real.logb 2 ((n : ℝ) + 2) := by ring
        _ ≤ c₂ * Real.logb 2 ((n : ℝ) + 2) := by gcongr
    linarith
  · have ht0 : t = 0 := by omega
    have hlt1 : (1 - w) * (n : ℝ) / (2 * (k : ℝ)) < 1 := by
      by_contra hge
      push Not at hge
      have h1 : 1 ≤ t := Nat.le_floor (by exact_mod_cast hge)
      omega
    have h1w_pos : 0 < 1 - w := sub_pos.mpr hw1
    have hn_lt : (n : ℝ) < 2 * (k : ℝ) / (1 - w) := by
      rw [div_lt_one (by positivity)] at hlt1
      rw [lt_div_iff₀ h1w_pos]
      linarith
    have h2kw : 2 * (k : ℝ) / (1 - w) = 4 * (k : ℝ) ^ p := by
      rw [h1w]
      have hkp : (k : ℝ) ^ p * (k : ℝ) ^ (-(p - 1)) = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos]
        have : p + -(p - 1) = 1 := by ring
        rw [this, Real.rpow_one]
      have hne : (k : ℝ) ^ (-(p - 1)) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
      calc 2 * (k : ℝ) / ((k : ℝ) ^ (-(p - 1)) / 2)
          = 4 * ((k : ℝ) ^ p * (k : ℝ) ^ (-(p - 1))) / (k : ℝ) ^ (-(p - 1)) := by rw [hkp]; ring
        _ = 4 * (k : ℝ) ^ p := by field_simp
    have hkp_le : (k : ℝ) ^ p ≤ D ^ p * α ^ (p / (p - 1)) := by
      have hle1 : (k : ℝ) ^ p ≤ (D * α ^ (1 / (p - 1))) ^ p :=
        Real.rpow_le_rpow hk_pos.le hk_le_real (by linarith)
      have hmul : (D * α ^ (1 / (p - 1))) ^ p = D ^ p * (α ^ (1 / (p - 1))) ^ p :=
        Real.mul_rpow hD_pos.le (by positivity)
      have h2 : (α ^ (1 / (p - 1))) ^ p = α ^ (p / (p - 1)) := by
        rw [← Real.rpow_mul (by linarith)]
        congr 1
        ring
      rw [hmul, h2] at hle1
      exact hle1
    have hα_exp : α ^ (p / (p - 1)) ≤ α ^ ((2 * p - 1) / (p - 1)) := by
      refine Real.rpow_le_rpow_of_exponent_le hα ?_
      exact div_le_div_of_nonneg_right (by linarith) hp1.le
    have hn_le : (n : ℝ) ≤ 4 * D ^ p * α ^ ((2 * p - 1) / (p - 1)) := by
      calc (n : ℝ) ≤ 2 * (k : ℝ) / (1 - w) := hn_lt.le
        _ = 4 * (k : ℝ) ^ p := h2kw
        _ ≤ 4 * (D ^ p * α ^ (p / (p - 1))) := by gcongr
        _ ≤ 4 * (D ^ p * α ^ ((2 * p - 1) / (p - 1))) := by gcongr
        _ = 4 * D ^ p * α ^ ((2 * p - 1) / (p - 1)) := by ring
    have ha_inv : α ^ (-((2 * p - 1) / (p - 1))) = (α ^ ((2 * p - 1) / (p - 1)))⁻¹ :=
      Real.rpow_neg (by linarith) _
    have hn_bound : c₁ * α ^ (-((2 * p - 1) / (p - 1))) * (n : ℝ) ≤ 4 * D ^ p * c₁ := by
      rw [ha_inv]
      calc c₁ * (α ^ ((2 * p - 1) / (p - 1)))⁻¹ * (n : ℝ)
          ≤ c₁ * (α ^ ((2 * p - 1) / (p - 1)))⁻¹ * (4 * D ^ p * α ^ ((2 * p - 1) / (p - 1))) := by
            gcongr
        _ = 4 * D ^ p * c₁ := by
            have ha_pos : 0 < α ^ ((2 * p - 1) / (p - 1)) := Real.rpow_pos_of_pos (by linarith) _
            field_simp
    have hc2_ge : 4 * D ^ p * c₁ ≤ c₂ := le_max_right _ _
    have hb_nn : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hc2_log :
        c₁ * α ^ (-((2 * p - 1) / (p - 1))) * (n : ℝ) ≤ c₂ * Real.logb 2 ((n : ℝ) + 2) := by
      calc c₁ * α ^ (-((2 * p - 1) / (p - 1))) * (n : ℝ) ≤ 4 * D ^ p * c₁ := hn_bound
        _ ≤ c₂ := hc2_ge
        _ ≤ c₂ * Real.logb 2 ((n : ℝ) + 2) := le_mul_of_one_le_right hc₂.le hlog_n2
    linarith

/-- Undirected simple graph formed by an edge stream `E : List (Sym2 (Fin n))` (loops ignored). -/
@[expose] def graphOfEdges (n : ℕ) (E : List (Sym2 (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ s(u, v) ∈ E
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Maximum matching size (`MMS`) of an undirected edge stream over `n` vertices. -/
@[expose] noncomputable def mms (n : ℕ) (E : List (Sym2 (Fin n))) : ℕ :=
  sSup { k : ℕ | ∃ M : (graphOfEdges n E).Subgraph, M.IsMatching ∧ Nat.card M.edgeSet = k }

private lemma mms_bddAbove (n : ℕ) (E : List (Sym2 (Fin n))) :
    BddAbove
      { k : ℕ | ∃ M : (graphOfEdges n E).Subgraph, M.IsMatching ∧ Nat.card M.edgeSet = k } := by
  refine ⟨Nat.card (Sym2 (Fin n)), ?_⟩
  rintro k ⟨M, _, rfl⟩
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- `α`-approximation relation for Maximum Matching Size (`MMS`):
`(1 / α) * MMS(E) ≤ M ≤ MMS(E)`. -/
@[expose] def approxMMSRel (α : ℝ) (n : ℕ) (E : List (Sym2 (Fin n))) (M : ℝ) : Prop :=
  (mms n E : ℝ) ≤ α * M ∧ M ≤ (mms n E : ℝ)

private def bpLeft {n₀ n : ℕ} (h2n : 2 * n₀ ≤ n) (a : Fin n₀) : Fin n :=
  ⟨a.val, by omega⟩

private def bpRight {n₀ n : ℕ} (h2n : 2 * n₀ ≤ n) (i : Fin n₀) : Fin n :=
  ⟨n₀ + i.val, by omega⟩

private lemma bpLeft_injective {n₀ n : ℕ} (h2n : 2 * n₀ ≤ n) :
    Function.Injective (bpLeft h2n) := by
  intro a₁ a₂ h
  ext
  simpa [bpLeft] using congrArg Fin.val h

private lemma bpRight_injective {n₀ n : ℕ} (h2n : 2 * n₀ ≤ n) :
    Function.Injective (bpRight h2n) := by
  intro i₁ i₂ h
  have : n₀ + i₁.val = n₀ + i₂.val := by simpa [bpRight] using congrArg Fin.val h
  ext; omega

private lemma bpLeft_ne_bpRight {n₀ n : ℕ} (h2n : 2 * n₀ ≤ n) (a i : Fin n₀) :
    bpLeft h2n a ≠ bpRight h2n i := by
  intro h
  have : a.val = n₀ + i.val := by simpa [bpLeft, bpRight] using congrArg Fin.val h
  omega

/-- Bipartite graph edge stream encoding a length-`m` stream `A` over `Fin n₀` (`m ≤ n₀`,
`2 * n₀ ≤ n`): step `i` maps element `a` to undirected edge `(a, n₀ + i)`. -/
@[expose] def bipartiteEdgeStream {n₀ n : ℕ} (h2n : 2 * n₀ ≤ n)
    (idx : ℕ) : List (Fin n₀) → List (Sym2 (Fin n))
  | [] => []
  | a :: u =>
      if h : idx < n₀ then
        s(⟨a.val, by omega⟩, ⟨n₀ + idx, by omega⟩) :: bipartiteEdgeStream h2n (idx + 1) u
      else
        bipartiteEdgeStream h2n (idx + 1) u

private lemma mem_bipartiteEdgeStream_iff {n₀ n : ℕ} (h2n : 2 * n₀ ≤ n) :
    ∀ (idx : ℕ) (A : List (Fin n₀)) (hlen : idx + A.length ≤ n₀),
      ∀ e : Sym2 (Fin n), e ∈ bipartiteEdgeStream h2n idx A ↔
        ∃ j : Fin A.length,
          e = s(bpLeft h2n (A[j]), bpRight h2n ⟨idx + j.val, by have := j.isLt; omega⟩)
  | idx, [], _ => by simp [bipartiteEdgeStream]
  | idx, a :: u, hlen => by
    have hidx : idx < n₀ := by simp only [List.length_cons] at hlen; omega
    have hlen' : (idx + 1) + u.length ≤ n₀ := by simp only [List.length_cons] at hlen; omega
    intro e
    simp only [bipartiteEdgeStream, hidx, ↓reduceDIte, List.mem_cons]
    rw [mem_bipartiteEdgeStream_iff h2n (idx + 1) u hlen']
    constructor
    · rintro (rfl | ⟨j, hj⟩)
      · exact ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
      · exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, by
          have hfin : (⟨idx + 1 + j.val, by have := j.isLt; omega⟩ : Fin n₀) =
              ⟨idx + (j.val + 1), by have := j.isLt; omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj, hfin]
          rfl⟩
    · rintro ⟨j, hj⟩
      cases j using Fin.cases with
      | zero => exact Or.inl (by simpa [bpLeft, bpRight] using hj)
      | succ j' =>
        refine Or.inr ⟨j', ?_⟩
        have hfin : (⟨idx + (j'.succ).val, by have := j'.isLt; omega⟩ : Fin n₀) =
            ⟨idx + 1 + j'.val, by have := j'.isLt; omega⟩ := Fin.ext (by simp; omega)
        rw [hj, hfin]
        rfl

/-- In Section 4.3, `MMS(G) = F_0(A)` for the bipartite graph stream `G` encoding `A`. -/
theorem mms_bipartiteStream_eq_freqMoment_zero {n₀ n : ℕ} (h2n : 2 * n₀ ≤ n)
    (A : List (Fin n₀)) (hA : A.length ≤ n₀) :
    (mms n (bipartiteEdgeStream h2n 0 A) : ℝ) = freqMomentReal 0 n₀ A := by
  classical
  rw [freqMomentReal_zero_eq_card]
  congr 1
  have hle : mms n (bipartiteEdgeStream h2n 0 A) ≤ A.toFinset.card := by
    refine csSup_le ⟨0, ⊥, ?_, by simp⟩ ?_
    · intro v hv; exact (Set.notMem_empty v hv).elim
    rintro _ ⟨M, hM, rfl⟩
    have hedge_info (e : M.edgeSet) :
        ∃ a ∈ A.toFinset, ∃ i : Fin n₀, e.1 = s(bpLeft h2n a, bpRight h2n i) := by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : M.Adj u v := he
        have hg : (graphOfEdges n (bipartiteEdgeStream h2n 0 A)).Adj u v := M.adj_sub hadj
        have hmem := (mem_bipartiteEdgeStream_iff h2n 0 A (by simpa using hA) s(u, v)).mp hg.2
        rcases hmem with ⟨j, hj⟩
        refine ⟨A[j], List.mem_toFinset.mpr (List.getElem_mem j.isLt), ⟨j.val, by omega⟩, ?_⟩
        simpa using hj
    let pickA : M.edgeSet → A.toFinset := fun e =>
      ⟨Classical.choose (hedge_info e), (Classical.choose_spec (hedge_info e)).1⟩
    have hpinj : Function.Injective pickA := by
      intro e₁ e₂ hpeq
      have ha_eq : Classical.choose (hedge_info e₁) = Classical.choose (hedge_info e₂) :=
        congrArg Subtype.val hpeq
      obtain ⟨_, i₁, he₁⟩ := Classical.choose_spec (hedge_info e₁)
      obtain ⟨_, i₂, he₂⟩ := Classical.choose_spec (hedge_info e₂)
      rw [← ha_eq] at he₂
      have hadj₁ : M.Adj (bpLeft h2n (Classical.choose (hedge_info e₁))) (bpRight h2n i₁) := by
        change s(bpLeft h2n (Classical.choose (hedge_info e₁)), bpRight h2n i₁) ∈ M.edgeSet
        rw [← he₁]; exact e₁.2
      have hadj₂ : M.Adj (bpLeft h2n (Classical.choose (hedge_info e₁))) (bpRight h2n i₂) := by
        change s(bpLeft h2n (Classical.choose (hedge_info e₁)), bpRight h2n i₂) ∈ M.edgeSet
        rw [← he₂]; exact e₂.2
      have hi_eq := hM.eq_of_adj_left hadj₁ hadj₂
      ext
      rw [he₁, he₂, hi_eq]
    have hcard_inj : Fintype.card M.edgeSet ≤ Fintype.card A.toFinset :=
      Fintype.card_le_of_injective pickA hpinj
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hcard_inj
  have hge : A.toFinset.card ≤ mms n (bipartiteEdgeStream h2n 0 A) := by
    have hex_idx (a : A.toFinset) : ∃ j : Fin A.length, A[j] = a.1 := by
      have ha : a.1 ∈ A := List.mem_toFinset.mp a.2
      obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp ha
      exact ⟨⟨k, hk⟩, hka⟩
    let idxOf (a : A.toFinset) : Fin A.length := Classical.choose (hex_idx a)
    have hidxOf_eq (a : A.toFinset) : A[idxOf a] = a.1 := Classical.choose_spec (hex_idx a)
    have hidxOf_inj : Function.Injective idxOf := by
      intro a₁ a₂ h
      ext1
      calc a₁.1 = A[idxOf a₁] := (hidxOf_eq a₁).symm
        _ = A[idxOf a₂] := congrArg (fun j => A[j]) h
        _ = a₂.1 := hidxOf_eq a₂
    let rightOf (a : A.toFinset) : Fin n₀ := ⟨(idxOf a).val, by omega⟩
    have hright_inj : Function.Injective rightOf := by
      intro a₁ a₂ h
      apply hidxOf_inj
      ext
      simpa [rightOf] using congrArg Fin.val h
    let M : (graphOfEdges n (bipartiteEdgeStream h2n 0 A)).Subgraph :=
      { verts := { v | ∃ a : A.toFinset, v = bpLeft h2n a.1 ∨ v = bpRight h2n (rightOf a) }
        Adj := fun u v => ∃ a : A.toFinset,
          (u = bpLeft h2n a.1 ∧ v = bpRight h2n (rightOf a)) ∨
          (u = bpRight h2n (rightOf a) ∧ v = bpLeft h2n a.1)
        adj_sub := by
          rintro u v ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · refine ⟨bpLeft_ne_bpRight h2n _ _, ?_⟩
            rw [mem_bipartiteEdgeStream_iff h2n 0 A (by simpa using hA)]
            exact ⟨idxOf a, by simp [rightOf, hidxOf_eq a]⟩
          · refine ⟨(bpLeft_ne_bpRight h2n _ _).symm, ?_⟩
            rw [mem_bipartiteEdgeStream_iff h2n 0 A (by simpa using hA)]
            exact ⟨idxOf a, by simp [rightOf, hidxOf_eq a, Sym2.eq_swap]⟩
        edge_vert := by
          rintro u v ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨a, Or.inl rfl⟩
          · exact ⟨a, Or.inr rfl⟩
        symm := ⟨by
          rintro u v ⟨a, h | h⟩
          · exact ⟨a, Or.inr ⟨h.2, h.1⟩⟩
          · exact ⟨a, Or.inl ⟨h.2, h.1⟩⟩⟩ }
    have hM_match : M.IsMatching := by
      rintro v ⟨a, rfl | rfl⟩
      · refine ⟨bpRight h2n (rightOf a), ⟨a, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
        rintro w ⟨b, ⟨hb1, rfl⟩ | ⟨hb1, _⟩⟩
        · have hab : a = b := Subtype.ext (bpLeft_injective h2n hb1)
          rw [hab]
        · exact (bpLeft_ne_bpRight h2n _ _ hb1).elim
      · refine ⟨bpLeft h2n a.1, ⟨a, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
        rintro w ⟨b, ⟨hb1, _⟩ | ⟨hb1, rfl⟩⟩
        · exact ((bpLeft_ne_bpRight h2n _ _).symm hb1).elim
        · have hab : a = b := hright_inj (bpRight_injective h2n hb1)
          rw [hab]
    let toEdge : A.toFinset → M.edgeSet := fun a =>
      ⟨s(bpLeft h2n a.1, bpRight h2n (rightOf a)), ⟨a, Or.inl ⟨rfl, rfl⟩⟩⟩
    have htoEdge_inj : Function.Injective toEdge := by
      intro a₁ a₂ h
      have hsym : s(bpLeft h2n a₁.1, bpRight h2n (rightOf a₁)) =
          s(bpLeft h2n a₂.1, bpRight h2n (rightOf a₂)) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Subtype.ext (bpLeft_injective h2n h1)
      · exact (bpLeft_ne_bpRight h2n _ _ h1).elim
    have hcard_le : A.toFinset.card ≤ Nat.card M.edgeSet := by
      have h1 := Fintype.card_le_of_injective toEdge htoEdge_inj
      simpa only [Fintype.card_coe, Nat.card_eq_fintype_card] using h1
    exact hcard_le.trans (le_csSup (mms_bddAbove n _) ⟨M, hM_match, rfl⟩)
  exact le_antisymm hle hge

private def liftEdgeStreaming {σ β R : Type*} {n₀ n : ℕ} (h2n : 2 * n₀ ≤ n)
    (S : WhiteBoxStreaming σ (Sym2 (Fin n)) β R) :
    WhiteBoxStreaming (σ × Fin (n₀ + 1)) (Fin n₀) β R where
  init := (S.init, 0)
  rand := S.rand
  update qi a r :=
    if h : qi.2.val < n₀ then
      (S.update qi.1 (s(bpLeft h2n a, bpRight h2n ⟨qi.2.val, h⟩)) r, ⟨qi.2.val + 1, by omega⟩)
    else qi
  output qi := S.output qi.1

private lemma liftEdgeStreaming_space {σ β R : Type*} {n₀ n b : ℕ} (h2n : 2 * n₀ ≤ n)
    (S : WhiteBoxStreaming σ (Sym2 (Fin n)) β R) (hb : S.SpaceLE b) :
    (liftEdgeStreaming h2n S).SpaceLE (b + Nat.clog 2 (n₀ + 1)) := by
  classical
  obtain ⟨encS, hencS⟩ := hb
  have hcard :
      Fintype.card (Fin (n₀ + 1)) ≤ Fintype.card (Cslib.BitString (Nat.clog 2 (n₀ + 1))) := by
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    exact Nat.le_pow_clog (by decide) _
  obtain ⟨encI⟩ := Function.Embedding.nonempty_of_card_le hcard
  let enc : (σ × Fin (n₀ + 1)) → Cslib.BitString (b + Nat.clog 2 (n₀ + 1)) := fun (q, i) j =>
    if hj : j.val < b then encS q ⟨j.val, hj⟩ else encI i ⟨j.val - b, by omega⟩
  refine ⟨enc, fun ⟨q₁, i₁⟩ ⟨q₂, i₂⟩ heq => ?_⟩
  have hq : encS q₁ = encS q₂ := by
    funext j
    have := congrFun heq ⟨j.val, by omega⟩
    simpa [enc, j.isLt] using this
  have hi : encI i₁ = encI i₂ := by
    funext j
    have := congrFun heq ⟨b + j.val, by omega⟩
    have hnot : ¬ (b + j.val < b) := by omega
    simpa [enc, hnot] using this
  exact Prod.ext (hencS hq) (encI.injective hi)

private def invBpLeft {n₀ n : ℕ} (hn₀ : 0 < n₀) : Sym2 (Fin n) → Fin n₀ :=
  Sym2.lift ⟨fun u v => ⟨min u.val v.val % n₀, Nat.mod_lt _ hn₀⟩,
    fun u v => by simp [Nat.min_comm]⟩

private lemma invBpLeft_spec {n₀ n : ℕ} (hn₀ : 0 < n₀) (h2n : 2 * n₀ ≤ n) (a i : Fin n₀) :
    invBpLeft hn₀ s(bpLeft h2n a, bpRight h2n i) = a := by
  ext
  simp only [invBpLeft, Sym2.lift_mk, bpLeft, bpRight]
  have hmin : min a.val (n₀ + i.val) = a.val := Nat.min_eq_left (by omega)
  rw [hmin, Nat.mod_eq_of_lt a.isLt]

private noncomputable def liftStreamingAdv {R : Type*} {n₀ n : ℕ} (hn₀ : 0 < n₀)
    (h2n : 2 * n₀ ≤ n) :
    (idx : ℕ) → {m : ℕ} → (idx + m ≤ n₀) → StreamingAdversary (Fin n₀) R m →
      StreamingAdversary (Sym2 (Fin n)) R m
  | _, 0, _, .nil => .nil
  | idx, m + 1, hlen, .cons pick next =>
      StreamingAdversary.cons
        (pick.map fun a => s(bpLeft h2n a, bpRight h2n ⟨idx, by omega⟩))
        fun e r => liftStreamingAdv hn₀ h2n (idx + 1) (by omega) (next (invBpLeft hn₀ e) r)

private lemma runFrom_liftEdgeStreaming {σ β R : Type*} {n₀ n : ℕ} (hn₀ : 0 < n₀)
    (h2n : 2 * n₀ ≤ n) (S : WhiteBoxStreaming σ (Sym2 (Fin n)) β R) :
    ∀ {m : ℕ} (q : σ) (idx : ℕ) (hlen : idx + m ≤ n₀) (adv : StreamingAdversary (Fin n₀) R m),
      S.runFrom q (liftStreamingAdv hn₀ h2n idx hlen adv) =
        ((liftEdgeStreaming h2n S).runFrom (q, ⟨idx, by omega⟩) adv).map
          fun (u, y) => (bipartiteEdgeStream h2n idx u, y)
  | 0, q, idx, _, .nil => by
    simp [WhiteBoxStreaming.runFrom_nil, liftStreamingAdv, liftEdgeStreaming, bipartiteEdgeStream]
  | m + 1, q, idx, hlen, .cons pick next => by
    have hidx : idx < n₀ := by omega
    rw [liftStreamingAdv, WhiteBoxStreaming.runFrom_cons]
    conv_rhs => rw [WhiteBoxStreaming.runFrom_cons]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine congrArg (pick.bind ·) (funext fun a => ?_)
    refine congrArg (S.rand.bind ·) (funext fun r => ?_)
    have hupd : (liftEdgeStreaming h2n S).update (q, ⟨idx, by omega⟩) a r =
        (S.update q s(bpLeft h2n a, bpRight h2n ⟨idx, hidx⟩) r, ⟨idx + 1, by omega⟩) := by
      simp [liftEdgeStreaming, hidx]
    rw [hupd, invBpLeft_spec]
    have ih := runFrom_liftEdgeStreaming hn₀ h2n S
      (S.update q s(bpLeft h2n a, bpRight h2n ⟨idx, hidx⟩) r) (idx + 1) (by omega) (next a r)
    simp only [PMF.map] at ih
    rw [ih]
    simp only [PMF.bind_bind, Function.comp_apply, PMF.pure_bind, bipartiteEdgeStream, hidx,
      ↓reduceDIte, bpLeft, bpRight]

private lemma length_mem_support_runFrom {σ α β R : Type*}
    (S : WhiteBoxStreaming σ α β R) :
    ∀ {m : ℕ} (q : σ) (adv : StreamingAdversary α R m) (u : List α) (y : β),
      (u, y) ∈ (S.runFrom q adv).support → u.length = m
  | 0, _, .nil, u, y, hu => by
      simp only [WhiteBoxStreaming.runFrom_nil, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hu
      rw [hu.1, List.length_nil]
  | m + 1, q, .cons _ next, u, y, hu => by
      simp only [WhiteBoxStreaming.runFrom_cons, PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff, Prod.mk.injEq] at hu
      rcases hu with ⟨a, _, r, _, ⟨u', _⟩, hy', rfl, rfl⟩
      rw [List.length_cons, length_mem_support_runFrom S (S.update q a r) (next a r) u' y hy']

/-- **Theorem 2**: any white-box streaming algorithm that `α`-approximates `MMS` on undirected
graphs over `n` vertices (streams of length at most `n`) with success probability `δ > 1/2`
requires `Ω(n / α - O(log n))` bits of memory. -/
theorem theorem_2_mms {δ : ℝ} (hδ : 1 / 2 < δ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {n : ℕ} {α : ℝ}, 1 ≤ α →
      ∀ {σ β R : Type*} (S : WhiteBoxStreaming σ (Sym2 (Fin n)) β R) (enc : β → ℝ) {b : ℕ},
        S.SpaceLE b →
        (∀ m ≤ n, S.Solves m δ fun E y => approxMMSRel α n E (enc y)) →
        c₁ * (n : ℝ) / α - c₂ * Real.logb 2 (n + 2) ≤ (b : ℝ) := by
  classical
  obtain ⟨c₁₀, hc₁₀, c₂₀, hc₂₀, hbound⟩ :=
    theorem_1_lt_one (p := 0) le_rfl zero_lt_one hδ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c₁ : ℝ := c₁₀ / 4
  have hc₁ : 0 < c₁ := by positivity
  let c₂ : ℝ := max (c₂₀ + 1) c₁
  have hc₂ : 0 < c₂ := lt_of_lt_of_le (by positivity : 0 < c₂₀ + 1) (le_max_left _ _)
  refine ⟨c₁, hc₁, c₂, hc₂, fun {n α} hα {σ β R} S enc {b} hSpace hSol => ?_⟩
  have hlog_n2 : 1 ≤ Real.logb 2 ((n : ℝ) + 2) := by
    rw [Real.logb, one_le_div hlog2]
    exact Real.log_le_log (by norm_num) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  by_cases hn2 : 2 ≤ n
  · let n₀ : ℕ := n / 2
    have hn₀ : 0 < n₀ := Nat.div_pos hn2 (by norm_num)
    have h2n : 2 * n₀ ≤ n := Nat.mul_div_le n 2
    let S' := liftEdgeStreaming h2n S
    have hSpace' : S'.SpaceLE (b + Nat.clog 2 (n₀ + 1)) := liftEdgeStreaming_space h2n S hSpace
    have hSol' : ∀ m ≤ n₀, S'.Solves m δ fun u y =>
        approxFreqMomentRel 0 α n₀ u (α * enc y) := by
      intro m hm adv
      have hmn : m ≤ n := hm.trans (by omega)
      have hS_adv := hSol m hmn (liftStreamingAdv hn₀ h2n 0 (by omega) adv)
      have hrun := runFrom_liftEdgeStreaming hn₀ h2n S S.init 0 (by omega) adv
      have hle_out :
          (S.runFrom S.init (liftStreamingAdv hn₀ h2n 0 (by omega) adv)).toOuterMeasure
            {p | approxMMSRel α n p.1 (enc p.2)} ≤
          (S'.runFrom S'.init adv).toOuterMeasure
            {p | approxFreqMomentRel 0 α n₀ p.1 (α * enc p.2)} := by
        have heq_map :
            (S.runFrom S.init (liftStreamingAdv hn₀ h2n 0 (by omega) adv)).toOuterMeasure
              {p | approxMMSRel α n p.1 (enc p.2)} =
            (S'.runFrom S'.init adv).toOuterMeasure
              ((fun x : List (Fin n₀) × β => (bipartiteEdgeStream h2n 0 x.1, x.2)) ⁻¹'
                {p | approxMMSRel α n p.1 (enc p.2)}) := by
          rw [hrun]
          exact PMF.toOuterMeasure_map_apply _ _ _
        rw [heq_map, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_le_tsum (fun ⟨u, y⟩ => ?_)
        by_cases hsupp : (u, y) ∈ (S'.runFrom S'.init adv).support
        · have hul : u.length ≤ n₀ := by
            rw [length_mem_support_runFrom S' S'.init adv u y hsupp]
            exact hm
          by_cases h1 : approxMMSRel α n (bipartiteEdgeStream h2n 0 u) (enc y)
          · have h2 : approxFreqMomentRel 0 α n₀ u (α * enc y) := by
              rcases h1 with ⟨hlo, hhi⟩
              rw [mms_bipartiteStream_eq_freqMoment_zero h2n u hul] at hlo hhi
              exact ⟨hlo, mul_le_mul_of_nonneg_left hhi (by linarith)⟩
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
          · rw [Set.indicator_of_notMem h1]
            exact bot_le
        · have hzero : S'.runFrom S'.init adv (u, y) = 0 :=
            (PMF.apply_eq_zero_iff _ _).mpr hsupp
          rw [Set.indicator_apply, Set.indicator_apply, hzero]
          simp
      exact hS_adv.trans
        (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle_out)
    have hsp := hbound hα S' (fun y => α * enc y) hSpace' hSol'
    have hpow_neg : α ^ (-(1 / (1 - (0 : ℝ)))) = α⁻¹ := by
      rw [sub_zero, div_one, Real.rpow_neg (by linarith), Real.rpow_one]
    have hn_le_4n0 : (n : ℝ) ≤ 4 * (n₀ : ℝ) := by
      have hn_lt : n < 2 * (n₀ + 1) := by omega
      have hn₀1 : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
      have hn_lt_r : (n : ℝ) ≤ 2 * (n₀ : ℝ) + 2 := by exact_mod_cast hn_lt.le
      linarith
    have hc1_le : c₁ * (n : ℝ) / α ≤ c₁₀ * α ^ (-(1 / (1 - (0 : ℝ)))) * (n₀ : ℝ) := by
      rw [hpow_neg]
      have : c₁ * (n : ℝ) / α ≤ c₁ * (4 * (n₀ : ℝ)) / α := by gcongr
      refine this.trans_eq ?_
      dsimp only [c₁]
      ring
    have hlog_n0_le : Real.logb 2 ((n₀ : ℝ) + 2) ≤ Real.logb 2 ((n : ℝ) + 2) := by
      rw [Real.logb, Real.logb]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n₀ + 2 ≤ n + 2)))
        hlog2.le
    have hclog_le : (Nat.clog 2 (n₀ + 1) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
      let k := Nat.clog 2 (n₀ + 1)
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk_eq0 : k = 0 := by omega
        have hle1 : n₀ + 1 ≤ 2 ^ 0 := Nat.clog_le_iff_le_pow (by norm_num) |>.mp hk_eq0.le
        omega
      have hnot : ¬ (n₀ + 1 ≤ 2 ^ (k - 1)) := by
        intro hle
        have hle_k : k ≤ k - 1 := Nat.clog_le_iff_le_pow (by norm_num) |>.mpr hle
        omega
      have hpow_le_n : 2 ^ k ≤ n + 2 := by
        have h1 : 2 ^ (k - 1) < n₀ + 1 := Nat.lt_of_not_le hnot
        have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        omega
      have hpow_le_r : (2 : ℝ) ^ (k : ℝ) ≤ (n : ℝ) + 2 := by
        have h2r : (2 : ℝ) ^ (k : ℝ) = ((2 ^ k : ℕ) : ℝ) := by norm_cast
        rw [h2r]
        exact_mod_cast hpow_le_n
      exact (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr hpow_le_r
    have hc2_ge : c₂₀ + 1 ≤ c₂ := le_max_left _ _
    have hrhs : c₂₀ * Real.logb 2 ((n₀ : ℝ) + 2) + (Nat.clog 2 (n₀ + 1) : ℝ) ≤
        c₂ * Real.logb 2 ((n : ℝ) + 2) := by
      have hc₂₀_nn : 0 ≤ c₂₀ := hc₂₀.le
      calc c₂₀ * Real.logb 2 ((n₀ : ℝ) + 2) + (Nat.clog 2 (n₀ + 1) : ℝ)
          ≤ c₂₀ * Real.logb 2 ((n : ℝ) + 2) + Real.logb 2 ((n : ℝ) + 2) := by gcongr
        _ = (c₂₀ + 1) * Real.logb 2 ((n : ℝ) + 2) := by ring
        _ ≤ c₂ * Real.logb 2 ((n : ℝ) + 2) := by gcongr
    push_cast at hsp
    linarith
  · have hn_le1 : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
    have hc1_le : c₁ * (n : ℝ) / α ≤ c₂ := by
      calc c₁ * (n : ℝ) / α ≤ c₁ * 1 / 1 := by gcongr
        _ = c₁ := by ring
        _ ≤ c₂ := le_max_right _ _
    have hlog_le : c₁ * (n : ℝ) / α ≤ c₂ * Real.logb 2 ((n : ℝ) + 2) :=
      hc1_le.trans (le_mul_of_one_le_right hc₂.le hlog_n2)
    have hb_nn : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    linarith

end Papers.lipics_icalp_2026_87


