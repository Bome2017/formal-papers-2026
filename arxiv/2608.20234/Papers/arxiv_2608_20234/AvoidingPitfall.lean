module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Gravel, "Algorithms, Complexity, and
   Entropy of the Bernard-Letac Fair-Sampling Construction", arXiv:2608.20234 (v2),
   https://arxiv.org/abs/2608.20234. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2608_20234.Defs
public import Papers.arxiv_2608_20234.FairnessStopping
public import Papers.arxiv_2608_20234.KummerAndFairness
public import Papers.arxiv_2608_20234.Algorithms

import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.IntervalCases

/-!
# Naive Block Partition Pitfall and Worked Examples

Formalization of Remark `rem:avoiding-pitfall` (failure of naive `c(x) / m` lexicographical
blocking) and Section 2.1 (`sec:examples`, Examples 1–2) of `arXiv:2608.20234v2`
(*Algorithms, Complexity, and Entropy of the Bernard--Letac Fair-Sampling Construction* by Claude
Gravel).

## Main declarations

- `naiveAllPathsRank`, `naiveLexBlock`, `naiveOutcome`, `fin2Vec`, `multinomialCoeff_fin2Vec`,
  `naiveLexBlock_eq_head_of_avoiding`, `pitfallPMF`, `rem_avoiding_pitfall_examples`,
  `sourceMeasure_naiveOutcome_zero`, `rem_avoiding_pitfall`.
- `ex1State`, `sec_examples_ex1`, `fin3Vec`, `multinomialCoeff_fin3Vec`, `sec_examples_ex2`.

## Source correspondence

Read against `manuscript_arxiv_v2.tex` (`arXiv:2608.20234v2`):
- Section 2 (`\label{rem:avoiding-pitfall}`, L342–345): `naiveAllPathsRank`, `naiveLexBlock`,
  `rem_avoiding_pitfall_examples`, `rem_avoiding_pitfall`.
- Section 2.1 (`\label{sec:examples}`, L459–584): `sec_examples_ex1`, `sec_examples_ex2`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2608_20234

section Helpers
variable {I : Type*}

private lemma unitVec_le_iff_mem_support {x : I →₀ ℕ} {i : I} :
    unitVec i ≤ x ↔ i ∈ x.support := by
  classical
  refine ⟨fun h ↦ Finsupp.mem_support_iff.mpr (by have := h i; simp at this; omega), fun hi j ↦ ?_⟩
  rw [unitVec_apply]; split_ifs with hij
  · subst hij; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  · exact Nat.zero_le _

private lemma add_unitVec_le {S v : I →₀ ℕ} {i : I} (hle : v ≤ S) (hi : i ∈ (S - v).support) :
    v + unitVec i ≤ S := fun j ↦ by
  have := (unitVec_le_iff_mem_support.mpr hi) j; have := hle j
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.tsub_apply] at *; omega

end Helpers

/-! ### Pitfall of naive all-paths lexicographic blocking (`rem:avoiding-pitfall`) -/

section AvoidingPitfall
variable {I : Type*}

/-- Lexicographical rank of `w` among all `c(wordCounts w)` paths (`E = ∅`). -/
noncomputable def naiveAllPathsRank [LinearOrder I] (w : List I) : ℕ :=
  avoidingRank (∅ : Set (I →₀ ℕ)) w
/-- Definitional unfolding of `naiveAllPathsRank`. -/
lemma naiveAllPathsRank_def [LinearOrder I] (w : List I) :
    naiveAllPathsRank w = avoidingRank (∅ : Set (I →₀ ℕ)) w := by rfl
/-- `naiveAllPathsRank w < multinomialCoeff (wordCounts w)`. -/
lemma naiveAllPathsRank_lt [LinearOrder I] (w : List I) :
    naiveAllPathsRank w < multinomialCoeff (wordCounts w) := by
  have hlt := avoidingRank_lt_avoidingCount ((isAvoidingPath_def (∅ : Set (I →₀ ℕ)) _ w).mpr
    ⟨rfl, fun _ _ h ↦ h.1⟩)
  rwa [← dpAvoidingCount_zero_eq_avoidingCount, dpAvoidingCount_eq_multinomialCoeff_of_avoiding
    (zero_le (a := wordCounts w)) (fun _ _ _ h ↦ h), tsub_zero] at hlt

/-- Naive `m`-way lexicographical block rule (`rem:avoiding-pitfall`). -/
noncomputable def naiveLexBlock [LinearOrder I] (m : ℕ) (hm : 1 ≤ m) (w : List I) : Fin m :=
  ⟨(naiveAllPathsRank w * m) / multinomialCoeff (wordCounts w),
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (naiveAllPathsRank_lt w) hm)⟩
/-- Definitional unfolding of `naiveLexBlock`. -/
lemma naiveLexBlock_def [LinearOrder I] (m : ℕ) (hm : 1 ≤ m) (w : List I) :
    (naiveLexBlock m hm w).1 = (naiveAllPathsRank w * m) / multinomialCoeff (wordCounts w) := by
  rfl

/-- Random outcome `J_naive` at stopping time `hittingTime (Hm I m)`. -/
noncomputable def naiveOutcome [LinearOrder I] (m : ℕ) (hm : 1 ≤ m) (ω : ℕ → I) : Fin m := by
  classical
  exact if htop : hittingTime (Hm I m) ω = ⊤ then ⟨0, hm⟩
    else naiveLexBlock m hm (prefixWord ((hittingTime (Hm I m) ω).untop htop) ω)
/-- Definitional unfolding of `naiveOutcome`. -/
lemma naiveOutcome_def [LinearOrder I] (m : ℕ) (hm : 1 ≤ m) (ω : ℕ → I) :
    (naiveOutcome m hm ω).1 =
      if htop : hittingTime (Hm I m) ω = ⊤ then 0
      else (naiveLexBlock m hm (prefixWord ((hittingTime (Hm I m) ω).untop htop) ω)).1 := by
  classical rw [naiveOutcome]; split_ifs <;> rfl

/-- Two-coordinate vector `(a, b)` in `Fin 2 →₀ ℕ`. -/
noncomputable def fin2Vec (a b : ℕ) : Fin 2 →₀ ℕ := a • unitVec 0 + b • unitVec 1
/-- Definitional unfolding of `fin2Vec`. -/
lemma fin2Vec_def (a b : ℕ) : fin2Vec a b = a • unitVec 0 + b • unitVec 1 := by rfl
/-- Coordinate `0` of `fin2Vec a b` is `a`. -/
@[simp, grind =] lemma fin2Vec_apply_zero (a b : ℕ) : fin2Vec a b 0 = a := by simp [fin2Vec_def]
/-- Coordinate `1` of `fin2Vec a b` is `b`. -/
@[simp, grind =] lemma fin2Vec_apply_one (a b : ℕ) : fin2Vec a b 1 = b := by simp [fin2Vec_def]
/-- Weight of `fin2Vec a b` is `a + b`. -/
@[simp, grind =] lemma monWeight_fin2Vec (a b : ℕ) : monWeight (fin2Vec a b) = a + b := by
  simp [fin2Vec_def]
/-- Expansion of any `x : Fin 2 →₀ ℕ` as `fin2Vec (x 0) (x 1)`. -/
lemma eq_fin2Vec (x : Fin 2 →₀ ℕ) : x = fin2Vec (x 0) (x 1) := by ext i; fin_cases i <;> simp

/-- `multinomialCoeff (fin2Vec a b) = Nat.choose (a + b) a`. -/
lemma multinomialCoeff_fin2Vec (a b : ℕ) :
    multinomialCoeff (fin2Vec a b) = Nat.choose (a + b) a := by
  have hspec := multinomialCoeff_spec (fin2Vec a b)
  rw [show ∏ i ∈ (fin2Vec a b).support, Nat.factorial (fin2Vec a b i) =
    Nat.factorial a * Nat.factorial b by
      rw [Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi], Fin.prod_univ_two]; simp,
    monWeight_fin2Vec] at hspec
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at hch
  exact Nat.mul_left_cancel (by positivity) (hspec.trans (by rw [← hch]; ring))

private lemma choose_add_comm (a b : ℕ) : Nat.choose (a + b) a = Nat.choose (a + b) b := by
  rw [← Nat.choose_symm (Nat.le_add_right a b), Nat.add_sub_cancel_left]

private lemma avoidingRankFrom_empty_shift [LinearOrder I] (v : I →₀ ℕ) :
    ∀ u : List I, avoidingRankFrom (∅ : Set (I →₀ ℕ)) (v + wordCounts u) v u = naiveAllPathsRank u
  | [] => by simp [naiveAllPathsRank_def, avoidingRank_def]
  | a :: u => by
    classical
    rw [naiveAllPathsRank_def, avoidingRank_def, avoidingRankFrom_cons, avoidingRankFrom_cons,
      add_tsub_cancel_left, tsub_zero, zero_add]
    have hsum : ∑ b ∈ (wordCounts (a :: u)).support with b < a,
          dpAvoidingCount ∅ (v + wordCounts (a :: u)) (v + unitVec b) =
        ∑ b ∈ (wordCounts (a :: u)).support with b < a,
          dpAvoidingCount ∅ (wordCounts (a :: u)) (unitVec b) :=
      Finset.sum_congr rfl fun b hb ↦ by
        have hle := unitVec_le_iff_mem_support.mpr (Finset.mem_filter.mp hb).1
        rw [dpAvoidingCount_eq_multinomialCoeff_of_avoiding (E := ∅) (add_le_add_right hle v)
          (fun _ _ _ h ↦ h), dpAvoidingCount_eq_multinomialCoeff_of_avoiding (E := ∅) hle
          (fun _ _ _ h ↦ h), add_tsub_add_eq_tsub_left]
    rw [hsum, show v + wordCounts (a :: u) = (v + unitVec a) + wordCounts u by
      rw [wordCounts_cons, add_assoc], avoidingRankFrom_empty_shift (v + unitVec a) u,
      wordCounts_cons, avoidingRankFrom_empty_shift (unitVec a) u]; simp_rw [zero_add]

private lemma naiveAllPathsRank_cons_zero (u : List (Fin 2)) :
    naiveAllPathsRank ((0 : Fin 2) :: u) = naiveAllPathsRank u := by
  rw [naiveAllPathsRank_def, avoidingRank_def, avoidingRankFrom_cons, tsub_zero, zero_add,
    Finset.sum_filter, Finset.sum_eq_zero fun b _ ↦ by
      have : ¬ b < (0 : Fin 2) := Fin.not_lt_zero b; simp [this], zero_add, wordCounts_cons]
  exact avoidingRankFrom_empty_shift (unitVec 0) u

private lemma naiveAllPathsRank_replicate_zero :
    ∀ (k : ℕ) (u : List (Fin 2)),
      naiveAllPathsRank (List.replicate k (0 : Fin 2) ++ u) = naiveAllPathsRank u
  | 0, u => rfl
  | k + 1, u => by
    rw [List.replicate_succ, List.cons_append, naiveAllPathsRank_cons_zero,
      naiveAllPathsRank_replicate_zero k u]

private lemma naiveAllPathsRank_cons_one (u : List (Fin 2)) :
    naiveAllPathsRank ((1 : Fin 2) :: u) = (if (wordCounts u) 0 = 0 then 0 else
      Nat.choose ((wordCounts u) 0 + (wordCounts u) 1) ((wordCounts u) 0 - 1)) +
        naiveAllPathsRank u := by
  classical
  set a := (wordCounts u) 0; set b := (wordCounts u) 1
  have hu : wordCounts (1 :: u) = fin2Vec a (b + 1) := by
    rw [wordCounts_cons, eq_fin2Vec (wordCounts u)]; ext i; fin_cases i <;> simp [fin2Vec_def]
      <;> omega
  rw [naiveAllPathsRank_def, avoidingRank_def, avoidingRankFrom_cons, tsub_zero, zero_add,
    show avoidingRankFrom ∅ (wordCounts (1 :: u)) (unitVec 1) u = naiveAllPathsRank u by
      rw [wordCounts_cons]; exact avoidingRankFrom_empty_shift (unitVec 1) u]
  congr 1
  have hf : (wordCounts (1 :: u)).support.filter (· < (1 : Fin 2)) =
      if a = 0 then ∅ else {0} := by
    ext i; fin_cases i
    · by_cases ha : a = 0 <;> simp [hu, ha, Finsupp.mem_support_iff]
    · split_ifs <;> simp
  rw [hf]; split_ifs with ha
  · simp
  · rw [Finset.sum_singleton, zero_add, dpAvoidingCount_eq_multinomialCoeff_of_avoiding (E := ∅)
      (unitVec_le_iff_mem_support.mpr (by simp [hu, ha, Finsupp.mem_support_iff]))
      (fun _ _ _ h ↦ h), hu, show fin2Vec a (b + 1) - unitVec 0 = fin2Vec (a - 1) (b + 1) by
        ext i; fin_cases i <;> simp [fin2Vec_def],
      multinomialCoeff_fin2Vec, show a - 1 + (b + 1) = a + b by omega]

private lemma wordCounts_map_flip :
    ∀ w : List (Fin 2), wordCounts (w.map (1 - ·)) = fin2Vec ((wordCounts w) 1) ((wordCounts w) 0)
  | [] => by simp [fin2Vec_def]
  | a :: u => by
    rw [List.map_cons, wordCounts_cons, wordCounts_cons, wordCounts_map_flip u]
    fin_cases a <;> ext i <;> fin_cases i <;> simp [fin2Vec_def]

private lemma multinomialCoeff_map_flip (u : List (Fin 2)) :
    multinomialCoeff (wordCounts (u.map (1 - ·))) = multinomialCoeff (wordCounts u) := by
  rw [wordCounts_map_flip, multinomialCoeff_fin2Vec, add_comm ((wordCounts u) 1),
    ← choose_add_comm, ← multinomialCoeff_fin2Vec, ← eq_fin2Vec]

private lemma naiveAllPathsRank_cons_zero_add (u : List (Fin 2))
    (ih : naiveAllPathsRank u + naiveAllPathsRank (u.map (1 - ·)) + 1 =
      multinomialCoeff (wordCounts u)) :
    naiveAllPathsRank ((0 : Fin 2) :: u) +
        naiveAllPathsRank (((0 : Fin 2) :: u).map (1 - ·)) + 1 =
      multinomialCoeff (wordCounts ((0 : Fin 2) :: u)) := by
  set a := (wordCounts u) 0; set b := (wordCounts u) 1
  have hc_u : multinomialCoeff (wordCounts u) = Nat.choose (a + b) a := by
    rw [eq_fin2Vec (wordCounts u), multinomialCoeff_fin2Vec]
  have hc0 : multinomialCoeff (wordCounts ((0 : Fin 2) :: u)) =
      Nat.choose (a + 1 + b) (a + 1) := by
    rw [wordCounts_cons, eq_fin2Vec (wordCounts u)]
    convert multinomialCoeff_fin2Vec (a + 1) b using 2; ext i; fin_cases i <;> simp [fin2Vec_def]
      <;> ring
  rw [List.map_cons, show (1 : Fin 2) - 0 = 1 from rfl, naiveAllPathsRank_cons_zero,
    naiveAllPathsRank_cons_one, wordCounts_map_flip, fin2Vec_apply_zero, fin2Vec_apply_one, hc0]
  change naiveAllPathsRank u + ((if b = 0 then 0 else Nat.choose (b + a) (b - 1)) +
    naiveAllPathsRank (u.map (1 - ·))) + 1 = Nat.choose (a + 1 + b) (a + 1)
  by_cases hb : b = 0
  · simp only [hb, ↓reduceIte, add_zero] at ih ⊢; rw [hc_u, hb] at ih
    simp only [add_zero, Nat.choose_self] at ih ⊢; omega
  · simp only [hb, ↓reduceIte]
    have hch : Nat.choose (b + a) (b - 1) = Nat.choose (a + b) (a + 1) := by
      rw [← Nat.choose_symm (by omega), show b + a - (b - 1) = a + 1 by omega, add_comm]
    have hpas : Nat.choose (a + 1 + b) (a + 1) =
        Nat.choose (a + b) a + Nat.choose (a + b) (a + 1) := by
      rw [show a + 1 + b = (a + b) + 1 by omega, Nat.choose_succ_succ', add_comm]
    rw [hch, hpas, ← hc_u]; omega

private lemma naiveAllPathsRank_add_map_flip :
    ∀ w : List (Fin 2),
      naiveAllPathsRank w + naiveAllPathsRank (w.map (1 - ·)) + 1 = multinomialCoeff (wordCounts w)
  | [] => by simp [naiveAllPathsRank_def, avoidingRank_def]
  | x :: u => by
    rcases (by fin_cases x <;> simp : x = 0 ∨ x = 1) with rfl | rfl
    · exact naiveAllPathsRank_cons_zero_add u (naiveAllPathsRank_add_map_flip u)
    · have hinv : ∀ v : List (Fin 2), (v.map (1 - ·)).map (1 - ·) = v := fun v ↦ by
        rw [List.map_map]; convert List.map_id v using 2; ext z; fin_cases z <;> rfl
      have hstep := naiveAllPathsRank_cons_zero_add (u.map (1 - ·)) (by
        rw [hinv u, multinomialCoeff_map_flip, add_comm (naiveAllPathsRank _)]
        exact naiveAllPathsRank_add_map_flip u)
      have hmap : ((1 : Fin 2) :: u).map (1 - ·) = (0 : Fin 2) :: u.map (1 - ·) := rfl
      rw [← hmap, hinv ((1 : Fin 2) :: u),
        add_comm (naiveAllPathsRank (((1 : Fin 2) :: u).map (1 - ·)))] at hstep
      rwa [← multinomialCoeff_map_flip ((1 : Fin 2) :: u)]

private lemma choose_two_mul_le_of_le {m' b n : ℕ} (hb : 1 ≤ b) (hmn : 2 * m' ≤ n) :
    2 * Nat.choose m' b ≤ Nat.choose n b := by
  have hsum := Finset.sum_le_sum_of_subset
    (f := fun ij : ℕ × ℕ ↦ Nat.choose m' ij.1 * Nat.choose m' ij.2)
    (fun p hp ↦ by rcases Finset.mem_insert.mp hp with rfl | hp <;> simp_all :
      ({(0, b), (b, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal b)
  rw [Finset.sum_pair (fun h ↦ by have := congrArg Prod.fst h; omega), Nat.choose_zero_right,
    one_mul, mul_one, ← Nat.add_choose_eq] at hsum
  exact (by omega : 2 * Nat.choose m' b ≤ Nat.choose m' b + Nat.choose m' b).trans
    (hsum.trans (Nat.choose_le_choose b (by omega)))

private lemma wordCounts_fin2_eq :
    ∀ w : List (Fin 2), wordCounts w = fin2Vec (w.count 0) (w.count 1)
  | [] => by simp [fin2Vec_def]
  | a :: u => by
    rw [wordCounts_cons, wordCounts_fin2_eq u]
    fin_cases a <;> ext i <;> fin_cases i <;> simp [fin2Vec_def] <;> omega

private lemma multinomialCoeff_wordCounts_fin2 (u : List (Fin 2)) :
    multinomialCoeff (wordCounts u) = Nat.choose u.length (u.count 1) := by
  have hlen := congrArg monWeight (wordCounts_fin2_eq u)
  rw [monWeight_wordCounts, monWeight_fin2Vec] at hlen
  rw [wordCounts_fin2_eq, multinomialCoeff_fin2Vec, choose_add_comm, ← hlen]

private lemma naiveLexBlock_head_zero {w : List (Fin 2)} (hne : w ≠ []) (hw0 : w.head hne = 0)
    (hx : wordCounts w ∈ Hm (Fin 2) 2) (hav : IsAvoidingPath (Hm (Fin 2) 2) (wordCounts w) w) :
    naiveLexBlock 2 (by omega) w = 0 := by
  have hn2 : 2 ≤ w.length := by
    by_contra! hlt
    have hw1 : w = [0] := match w, hne, hw0, hlt with
      | [a], _, h0, _ => by simp only [Fin.isValue, List.head_cons] at h0; subst h0; rfl
    subst hw1; rw [mem_Hm] at hx; simp [wordCounts_cons] at hx
  let k := 2 ^ Nat.log 2 (w.length - 1)
  have hk1 : 1 ≤ k := Nat.one_le_pow _ _ (by omega)
  have hkn : k < w.length := by have := Nat.pow_log_le_self 2 (by omega : w.length - 1 ≠ 0); omega
  have hn2k : w.length ≤ 2 * k := by
    have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (w.length - 1)
    rw [pow_succ'] at this; omega
  have htake_not : wordCounts (w.take k) ∉ Hm (Fin 2) 2 := fun hmem ↦
    ((isAvoidingPath_def (Hm (Fin 2) 2) (wordCounts w) w).mp hav).2 k hkn ⟨hmem, fun heq ↦ by
      have hwt := congrArg monWeight heq
      rw [monWeight_wordCounts, List.length_take_of_le hkn.le, monWeight_wordCounts] at hwt; omega⟩
  set i₀ := (w.take k).count 0; set j := (w.take k).count 1
  have hsum_k : i₀ + j = k := by
    have h := congrArg monWeight (wordCounts_fin2_eq (w.take k))
    rw [monWeight_wordCounts, List.length_take_of_le hkn.le, monWeight_fin2Vec] at h; exact h.symm
  have hi₀_pos : 1 ≤ i₀ := List.count_pos_iff.mpr <| by
    have htk0 : (w.take k)[0]'(by rw [List.length_take_of_le hkn.le]; omega) = 0 := by
      simpa [List.getElem_take, List.head_eq_getElem] using hw0
    exact htk0 ▸ List.getElem_mem _
  have hj_zero : j = 0 := by
    by_contra hj0
    have hfac := Nat.factorization_choose_prime_pow Nat.prime_two
      (n := Nat.log 2 (w.length - 1)) (k := j) (by omega) hj0
    have hlog_lt : j.factorization 2 < Nat.log 2 (w.length - 1) := by
      by_contra! hge
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0)
        ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hj0).mpr hge)
      dsimp only [i₀, j] at hsum_k hi₀_pos; omega
    have hndvd : ¬ 2 ∣ Nat.choose k j := by
      rw [← hsum_k, ← choose_add_comm i₀ j, ← multinomialCoeff_fin2Vec, ← wordCounts_fin2_eq]
      simpa [mem_Hm] using htake_not
    exact hndvd ((Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two
      (Nat.choose_pos (by omega)).ne').mpr (by rw [hfac]; omega))
  have hrep : w.take k = List.replicate k 0 := List.eq_replicate_iff.mpr ⟨by simp [hkn.le],
    fun z hz ↦ by
      fin_cases z <;> [rfl; exact absurd (List.count_pos_iff.mpr hz) (by change ¬ 0 < j; omega)]⟩
  have hrank_lt : naiveAllPathsRank w < Nat.choose (w.length - k) (w.count 1) := by
    have hw_split : w = List.replicate k 0 ++ w.drop k := by rw [← hrep, List.take_append_drop]
    have hcnt : (w.drop k).count 1 = w.count 1 := by
      simpa [List.count_append, List.count_replicate] using
        (congrArg (List.count (1 : Fin 2)) hw_split).symm
    conv_lhs => rw [hw_split, naiveAllPathsRank_replicate_zero]
    rw [← hcnt, ← List.length_drop, ← multinomialCoeff_wordCounts_fin2]
    exact naiveAllPathsRank_lt (w.drop k)
  have hc_w := multinomialCoeff_wordCounts_fin2 w
  have hb1 : 1 ≤ w.count 1 := by
    by_contra! hb0; have hb_eq : w.count 1 = 0 := by omega
    rw [mem_Hm, hc_w, hb_eq, Nat.choose_zero_right] at hx
    exact absurd (Nat.le_of_dvd Nat.one_pos hx) (by omega)
  have h2le : 2 * Nat.choose (w.length - k) (w.count 1) ≤ multinomialCoeff (wordCounts w) := by
    rw [hc_w]; rcases lt_or_ge (w.length - k) (w.count 1) with hlt | _
    · simp [Nat.choose_eq_zero_of_lt hlt]
    · exact choose_two_mul_le_of_le hb1 (by omega)
  ext; rw [naiveLexBlock_def]; exact Nat.div_eq_of_lt (by omega)

/-- General binary pitfall theorem (`rem:avoiding-pitfall`): for every non-empty `H_2`-avoiding
binary path `w` to `x ∈ H_2`, `naiveLexBlock 2 _ w = w.head _`. -/
theorem naiveLexBlock_eq_head_of_avoiding {w : List (Fin 2)} (hne : w ≠ [])
    (hx : wordCounts w ∈ Hm (Fin 2) 2) (hav : IsAvoidingPath (Hm (Fin 2) 2) (wordCounts w) w) :
    naiveLexBlock 2 (by omega) w = w.head hne := by
  rcases (by generalize w.head hne = c; fin_cases c <;> simp :
    w.head hne = 0 ∨ w.head hne = 1) with h0 | h1
  · rw [h0]; exact naiveLexBlock_head_zero hne h0 hx hav
  · rw [h1]; set w' := w.map (1 - ·)
    have hx' : wordCounts w' ∈ Hm (Fin 2) 2 := by
      rw [mem_Hm, multinomialCoeff_map_flip]; exact (mem_Hm _ _ _).mp hx
    have hav' : IsAvoidingPath (Hm (Fin 2) 2) (wordCounts w') w' := by
      rw [isAvoidingPath_def] at hav ⊢
      refine ⟨rfl, fun k hk ⟨hkE, hneq⟩ ↦ ?_⟩
      rw [show w'.take k = (w.take k).map (1 - ·) by simp [w', List.map_take],
        mem_Hm, multinomialCoeff_map_flip, ← mem_Hm] at hkE
      refine hav.2 k (by simpa [w'] using hk) ⟨hkE, fun heq ↦ hneq ?_⟩
      have hwt := congrArg monWeight heq; have hkl : k < w.length := by simpa [w'] using hk
      rw [monWeight_wordCounts, List.length_take_of_le hkl.le, ← hav.1, monWeight_wordCounts]
        at hwt; omega
    have h0' := naiveLexBlock_head_zero (by simp [w', hne]) (by simp [w', List.head_map, h1])
      hx' hav'
    have hsum := naiveAllPathsRank_add_map_flip w; obtain ⟨M, hM⟩ := (mem_Hm _ _ _).mp hx
    have hlt' : naiveAllPathsRank w' < M := by
      have hdiv0 := congrArg Fin.val h0'
      rw [naiveLexBlock_def, multinomialCoeff_map_flip, hM] at hdiv0
      have := multinomialCoeff_pos (wordCounts w); by_contra! hge
      have := Nat.div_pos (by omega : 2 * M ≤ naiveAllPathsRank w' * 2) (by omega : 0 < 2 * M)
      omega
    dsimp only [w'] at hlt'; ext; rw [naiveLexBlock_def, hM]; rw [hM] at hsum
    have := naiveAllPathsRank_lt w
    simpa using Nat.le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
      (Nat.div_pos (by omega) (by omega))

/-- State `(3, 1)` in `Fin 2 →₀ ℕ` (`rem:avoiding-pitfall`). -/
noncomputable def pitfallState31 : Fin 2 →₀ ℕ := fin2Vec 3 1
/-- State `(1, 3)` in `Fin 2 →₀ ℕ` (`rem:avoiding-pitfall`). -/
noncomputable def pitfallState13 : Fin 2 →₀ ℕ := fin2Vec 1 3
/-- Skewed binary source `π = (7/10, 3/10)` (`rem:avoiding-pitfall`). -/
noncomputable def pitfallPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun i : Fin 2 ↦ if i = 0 then (7 / 10 : ℝ≥0∞) else 3 / 10) (by
    rw [Fin.sum_univ_two]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    rw [← ENNReal.add_div]; norm_num; exact ENNReal.div_self (by norm_num) (by norm_num))
/-- `pitfallPMF` is non-degenerate. -/
lemma isNonDegenerate_pitfallPMF : IsNonDegenerate pitfallPMF := by
  rw [isNonDegenerate_def]; intro i; change (if i = 0 then (7 / 10 : ℝ≥0∞) else 3 / 10) < 1
  fin_cases i <;> split_ifs <;>
  · rw [ENNReal.div_lt_iff (by norm_num) (by norm_num), one_mul]; norm_num

private lemma isAvoidingPath_fin2_of_decide {m a b : ℕ} {w : List (Fin 2)}
    (ha : w.count 0 = a) (hb : w.count 1 = b)
    (hk : ∀ k ∈ Finset.range w.length, ¬ m ∣ Nat.choose k ((w.take k).count 0)) :
    IsAvoidingPath (Hm (Fin 2) m) (fin2Vec a b) w := by
  rw [isAvoidingPath_def]; refine ⟨by rw [wordCounts_fin2_eq, ha, hb], fun k hlt ⟨hmem, _⟩ ↦ ?_⟩
  rw [mem_Hm, wordCounts_fin2_eq, multinomialCoeff_fin2Vec] at hmem
  have hsum := congrArg monWeight (wordCounts_fin2_eq (w.take k))
  rw [monWeight_wordCounts, List.length_take_of_le hlt.le, monWeight_fin2Vec] at hsum
  rw [← hsum] at hmem; exact hk k (Finset.mem_range.mpr hlt) hmem

private def av2Fuel (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, a, b => if a = 0 ∧ b = 0 then 1 else
    (if 0 < a ∧ ¬ m ∣ Nat.choose (a - 1 + b) (a - 1) then av2Fuel m fuel (a - 1) b else 0) +
    (if 0 < b ∧ ¬ m ∣ Nat.choose (a + (b - 1)) a then av2Fuel m fuel a (b - 1) else 0)

private lemma avoidingCount_fin2Vec_eq (m a b : ℕ) :
    avoidingCount (Hm (Fin 2) m) (fin2Vec a b) = av2Fuel m (a + b) a b := by
  classical
  suffices h : ∀ n a b, a + b = n →
      avoidingCount (Hm (Fin 2) m) (fin2Vec a b) = av2Fuel m n a b from h _ a b rfl
  intro n; induction n with
  | zero =>
    intro a b hn; obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    rw [show fin2Vec 0 0 = 0 by simp [fin2Vec_def], ← dpAvoidingCount_zero_eq_avoidingCount,
      dpAvoidingCount_self]; rfl
  | succ n ih =>
    intro a b hn
    have hne : fin2Vec a b ≠ 0 := fun h ↦ by
      have := congrArg monWeight h; rw [monWeight_fin2Vec, monWeight_zero] at this; omega
    rw [avoidingCount_eq_sum_sub (Hm (Fin 2) m) hne,
      show (fin2Vec a b).support.filter (fun i ↦ fin2Vec a b - unitVec i ∉ Hm (Fin 2) m) =
        Finset.univ.filter (fun i ↦ i ∈ (fin2Vec a b).support ∧
          fin2Vec a b - unitVec i ∉ Hm (Fin 2) m) by ext i; simp,
      Finset.sum_filter, Fin.sum_univ_two]
    have hsub0 : fin2Vec a b - unitVec 0 = fin2Vec (a - 1) b := by
      ext i; fin_cases i <;> simp [fin2Vec_def]
    have hsub1 : fin2Vec a b - unitVec 1 = fin2Vec a (b - 1) := by
      ext i; fin_cases i <;> simp [fin2Vec_def]
    have hm0 : (0 : Fin 2) ∈ (fin2Vec a b).support ↔ 0 < a := by
      rw [Finsupp.mem_support_iff, fin2Vec_apply_zero]; omega
    have hm1 : (1 : Fin 2) ∈ (fin2Vec a b).support ↔ 0 < b := by
      rw [Finsupp.mem_support_iff, fin2Vec_apply_one]; omega
    simp only [hm0, hm1, hsub0, hsub1, mem_Hm, multinomialCoeff_fin2Vec, av2Fuel,
      show ¬ (a = 0 ∧ b = 0) by omega, ↓reduceIte]
    congr 1 <;> split_ifs <;> first | exact ih _ _ (by omega) | rfl

/-- Concrete `(3, 1)` and `(1, 3)` counterexample values in `rem:avoiding-pitfall`. -/
theorem rem_avoiding_pitfall_examples :
    pitfallState31 ∈ Hm (Fin 2) 2 ∧ multinomialCoeff pitfallState31 = 4 ∧
      avoidingCount (Hm (Fin 2) 2) pitfallState31 = 2 ∧
      IsAvoidingPath (Hm (Fin 2) 2) pitfallState31 [0, 0, 0, 1] ∧
      IsAvoidingPath (Hm (Fin 2) 2) pitfallState31 [0, 0, 1, 0] ∧
      naiveLexBlock 2 (by omega) ([0, 0, 0, 1] : List (Fin 2)) = 0 ∧
      naiveLexBlock 2 (by omega) ([0, 0, 1, 0] : List (Fin 2)) = 0 ∧
    pitfallState13 ∈ Hm (Fin 2) 2 ∧ multinomialCoeff pitfallState13 = 4 ∧
      avoidingCount (Hm (Fin 2) 2) pitfallState13 = 2 ∧
      IsAvoidingPath (Hm (Fin 2) 2) pitfallState13 [1, 1, 1, 0] ∧
      IsAvoidingPath (Hm (Fin 2) 2) pitfallState13 [1, 1, 0, 1] ∧
      naiveLexBlock 2 (by omega) ([1, 1, 1, 0] : List (Fin 2)) = 1 ∧
      naiveLexBlock 2 (by omega) ([1, 1, 0, 1] : List (Fin 2)) = 1 := by
  have hc31 : multinomialCoeff pitfallState31 = 4 := by
    rw [pitfallState31, multinomialCoeff_fin2Vec]; decide
  have hc13 : multinomialCoeff pitfallState13 = 4 := by
    rw [pitfallState13, multinomialCoeff_fin2Vec]; decide
  have hm31 : pitfallState31 ∈ Hm (Fin 2) 2 := by rw [mem_Hm, hc31]; decide
  have hm13 : pitfallState13 ∈ Hm (Fin 2) 2 := by rw [mem_Hm, hc13]; decide
  have hw0001 := isAvoidingPath_fin2_of_decide (m := 2) (a := 3) (b := 1) (w := [0, 0, 0, 1])
    (by decide) (by decide) (by decide)
  have hw0010 := isAvoidingPath_fin2_of_decide (m := 2) (a := 3) (b := 1) (w := [0, 0, 1, 0])
    (by decide) (by decide) (by decide)
  have hw1110 := isAvoidingPath_fin2_of_decide (m := 2) (a := 1) (b := 3) (w := [1, 1, 1, 0])
    (by decide) (by decide) (by decide)
  have hw1101 := isAvoidingPath_fin2_of_decide (m := 2) (a := 1) (b := 3) (w := [1, 1, 0, 1])
    (by decide) (by decide) (by decide)
  have blk : ∀ (s : Fin 2 →₀ ℕ) (w : List (Fin 2)) (c : Fin 2) (hne : w ≠ []),
      w.head hne = c → s ∈ Hm (Fin 2) 2 → IsAvoidingPath (Hm (Fin 2) 2) s w →
        naiveLexBlock 2 (by omega) w = c := fun s w c hne hc hs hw ↦ by
    have hwc := ((isAvoidingPath_def _ _ _).mp hw).1
    exact (naiveLexBlock_eq_head_of_avoiding hne (hwc ▸ hs) (hwc ▸ hw)).trans hc
  exact ⟨hm31, hc31, by rw [pitfallState31, avoidingCount_fin2Vec_eq]; rfl, hw0001, hw0010,
    blk _ _ 0 (by decide) rfl hm31 hw0001, blk _ _ 0 (by decide) rfl hm31 hw0010,
    hm13, hc13, by rw [pitfallState13, avoidingCount_fin2Vec_eq]; rfl, hw1110, hw1101,
    blk _ _ 1 (by decide) rfl hm13 hw1110, blk _ _ 1 (by decide) rfl hm13 hw1101⟩

/-- For every non-degenerate binary source `π`, `P_π(naiveOutcome = 0) = π 0`
(`rem:avoiding-pitfall`). -/
theorem sourceMeasure_naiveOutcome_zero {π : PMF (Fin 2)} (hπ : IsNonDegenerate π) :
    sourceMeasure π {ω | naiveOutcome 2 (by omega) ω = 0} = π 0 := by
  have hae : {ω | naiveOutcome 2 (by omega) ω = 0} =ᵐ[sourceMeasure π]
      wordCylinder [(0 : Fin 2)] := by
    filter_upwards [hittingTime_Hm_ae_ne_top (I := Fin 2) (by omega : 1 ≤ 2) hπ] with ω htop
    let t := (hittingTime (Hm (Fin 2) 2) ω).untop htop
    have ht1 : 1 ≤ t := WithTop.coe_le_coe.mp
      ((WithTop.coe_untop _ htop) ▸ one_le_hittingTime (Hm (Fin 2) 2) ω)
    obtain ⟨_, hw_av⟩ := avoidingPath_of_hittingTime_coe (I := Fin 2) (by omega)
      (WithTop.coe_untop _ htop).symm ht1
    have hne : prefixWord t ω ≠ [] := fun h ↦ by
      have hlen := congrArg List.length h; simp [length_prefixWord] at hlen; omega
    have hblk := naiveLexBlock_eq_head_of_avoiding hne
      (by rwa [wordCounts_prefixWord]) (by rwa [wordCounts_prefixWord])
    have h_out : naiveOutcome 2 (by omega) ω = ω 0 := by
      ext; rw [naiveOutcome_def]; simp only [htop, ↓reduceDIte]
      exact congrArg Fin.val (hblk.trans (by simp [List.head_eq_getElem, prefixWord_def]))
    rw [h_out, mem_wordCylinder]; simp
  rw [measure_congr hae, sourceMeasure_wordCylinder, wordCounts_cons, wordCounts_nil, add_zero,
    pmfMonomial_unitVec]

/-- Skewed witness (`rem:avoiding-pitfall`): for `π = (7/10, 3/10)`,
`P_π(naiveOutcome = 0) = 7/10 ≠ 2⁻¹`. -/
theorem rem_avoiding_pitfall :
    IsNonDegenerate pitfallPMF ∧
      sourceMeasure pitfallPMF {ω | naiveOutcome 2 (by omega) ω = 0} = 7 / 10 ∧
      sourceMeasure pitfallPMF {ω | naiveOutcome 2 (by omega) ω = 0} ≠ (2 : ℝ≥0∞)⁻¹ := by
  have hnd := isNonDegenerate_pitfallPMF; have hm := sourceMeasure_naiveOutcome_zero hnd
  have hp0 : pitfallPMF 0 = 7 / 10 := by simp [pitfallPMF]
  refine ⟨hnd, hm.trans hp0, fun h ↦ ?_⟩
  rw [hm, hp0] at h; have hr := congrArg ENNReal.toReal h; norm_num at hr

end AvoidingPitfall

/-! ### Worked Examples (`sec:examples`) -/

section WorkedExamples

/-- Representative state `(2, 3)` in Example 1 (`sec:examples`, `I = Fin 2`, `m = 5`). -/
noncomputable def ex1State : Fin 2 →₀ ℕ := fin2Vec 2 3
/-- Definitional unfolding of `ex1State`. -/
lemma ex1State_def : ex1State = fin2Vec 2 3 := by rfl

private lemma avoidingRankFrom_eq_naive {I : Type*} [LinearOrder I] {E : Set (I →₀ ℕ)}
    {S : I →₀ ℕ} (hE : ∀ u, u < S → u ∉ E) :
    ∀ v u, v ≤ S → v + wordCounts u = S → avoidingRankFrom E S v u = avoidingRankFrom ∅ S v u
  | _, [], _, _ => by simp
  | v, a :: u, hle, hsum => by
    classical
    have ha : a ∈ (S - v).support := unitVec_le_iff_mem_support.mp
      (by rw [← hsum, add_tsub_cancel_left, wordCounts_cons]; exact le_self_add)
    rw [avoidingRankFrom_cons, avoidingRankFrom_cons]; congr 1
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hle_b := add_unitVec_le hle (Finset.mem_filter.mp hb).1
      rw [dpAvoidingCount_eq_multinomialCoeff_of_avoiding hle_b fun y _ hy ↦ hE y hy,
        dpAvoidingCount_eq_multinomialCoeff_of_avoiding hle_b fun _ _ _ h ↦ h]
    · exact avoidingRankFrom_eq_naive hE (v + unitVec a) u (add_unitVec_le hle ha)
        (by rw [add_assoc, ← wordCounts_cons, hsum])

/-- Worked Example 1 (`sec:examples`): on `Fin 2` with `m = 5`, no state of weight `< 5` is in
`H_5`, `c(2, 3) = m_{H_5}(2, 3) = 10`, path `[1, 0, 1, 0, 1]` has rank `5` (group `2`,
i.e. `A_3`), and each 2-path group has mass `2 π_0^2 π_1^3`. -/
theorem sec_examples_ex1 :
    (∀ x : Fin 2 →₀ ℕ, monWeight x < 5 → x ∉ Hm (Fin 2) 5) ∧
    ex1State ∈ Hm (Fin 2) 5 ∧ multinomialCoeff ex1State = 10 ∧
    avoidingCount (Hm (Fin 2) 5) ex1State = 10 ∧
    IsAvoidingPath (Hm (Fin 2) 5) ex1State [1, 0, 1, 0, 1] ∧
    avoidingRank (Hm (Fin 2) 5) ([1, 0, 1, 0, 1] : List (Fin 2)) = 5 ∧
    (avoidingRank (Hm (Fin 2) 5) ([1, 0, 1, 0, 1] : List (Fin 2)) * 5) /
      avoidingCount (Hm (Fin 2) 5) ex1State = 2 ∧
    ∀ π : PMF (Fin 2), (2 : ℝ≥0∞) * pmfMonomial π ex1State = 2 * π 0 ^ 2 * π 1 ^ 3 := by
  have hlt5 : ∀ x : Fin 2 →₀ ℕ, monWeight x < 5 → x ∉ Hm (Fin 2) 5 := fun x hx ↦ by
    rw [eq_fin2Vec x, monWeight_fin2Vec] at hx; rw [eq_fin2Vec x, mem_Hm, multinomialCoeff_fin2Vec]
    exact (by decide : ∀ a b : Fin 5, a.1 + b.1 < 5 → ¬ 5 ∣ Nat.choose (a.1 + b.1) a.1)
      ⟨x 0, by omega⟩ ⟨x 1, by omega⟩ hx
  have hc10 : multinomialCoeff ex1State = 10 := by
    rw [ex1State_def, multinomialCoeff_fin2Vec]; decide
  have hm10 : ex1State ∈ Hm (Fin 2) 5 := by rw [mem_Hm, hc10]; decide
  have hav10 : avoidingCount (Hm (Fin 2) 5) ex1State = 10 := by
    rw [← dpAvoidingCount_zero_eq_avoidingCount, dpAvoidingCount_eq_multinomialCoeff_of_avoiding
      (zero_le (a := ex1State)) fun u _ hu ↦ hlt5 u ((monWeight_lt_of_lt hu).trans_le (by
        rw [ex1State_def, monWeight_fin2Vec])), tsub_zero, hc10]
  have hw_av : IsAvoidingPath (Hm (Fin 2) 5) ex1State [1, 0, 1, 0, 1] :=
    (isAvoidingPath_def _ _ _).mpr ⟨by rw [wordCounts_fin2_eq, ex1State_def]; rfl,
      fun k hk ⟨hkE, _⟩ ↦ hlt5 _ (by simpa [List.length_take_of_le hk.le] using hk) hkE⟩
  have hrank : avoidingRank (Hm (Fin 2) 5) ([1, 0, 1, 0, 1] : List (Fin 2)) = 5 := by
    have hwt5 : monWeight (wordCounts ([1, 0, 1, 0, 1] : List (Fin 2))) ≤ 5 := by simp
    rw [avoidingRank_def, avoidingRankFrom_eq_naive
      (fun u hu ↦ hlt5 u ((monWeight_lt_of_lt hu).trans_le hwt5)) 0 _ (zero_le (a := _))
      (zero_add _), ← avoidingRank_def, ← naiveAllPathsRank_def, naiveAllPathsRank_cons_one,
      naiveAllPathsRank_cons_zero, naiveAllPathsRank_cons_one, naiveAllPathsRank_cons_zero,
      naiveAllPathsRank_cons_one, naiveAllPathsRank_def, avoidingRank_def, avoidingRankFrom_nil]
    simp
  refine ⟨hlt5, hm10, hc10, hav10, hw_av, hrank, by rw [hrank, hav10], fun π ↦ ?_⟩
  rw [pmfMonomial_def, Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ by
    simp [Finsupp.notMem_support_iff.mp hj], Fin.prod_univ_two, ex1State_def]
  simp [mul_assoc]

/-- Three-coordinate vector `(a, b, c)` in `Fin 3 →₀ ℕ`. -/
noncomputable def fin3Vec (a b c : ℕ) : Fin 3 →₀ ℕ :=
  a • unitVec 0 + b • unitVec 1 + c • unitVec 2
/-- Definitional unfolding of `fin3Vec`. -/
lemma fin3Vec_def (a b c : ℕ) : fin3Vec a b c = a • unitVec 0 + b • unitVec 1 + c • unitVec 2 :=
  by rfl
/-- Coordinate `0` of `fin3Vec a b c` is `a`. -/
@[simp, grind =] lemma fin3Vec_apply_zero (a b c : ℕ) : fin3Vec a b c 0 = a := by
  simp [fin3Vec_def]
/-- Coordinate `1` of `fin3Vec a b c` is `b`. -/
@[simp, grind =] lemma fin3Vec_apply_one (a b c : ℕ) : fin3Vec a b c 1 = b := by
  simp [fin3Vec_def]
/-- Coordinate `2` of `fin3Vec a b c` is `c`. -/
@[simp, grind =] lemma fin3Vec_apply_two (a b c : ℕ) : fin3Vec a b c 2 = c := by
  simp [fin3Vec_def]
/-- Weight of `fin3Vec a b c` is `a + b + c`. -/
@[simp, grind =] lemma monWeight_fin3Vec (a b c : ℕ) : monWeight (fin3Vec a b c) = a + b + c := by
  simp [fin3Vec_def]
/-- Expansion of any `x : Fin 3 →₀ ℕ` as `fin3Vec (x 0) (x 1) (x 2)`. -/
lemma eq_fin3Vec (x : Fin 3 →₀ ℕ) : x = fin3Vec (x 0) (x 1) (x 2) := by ext i; fin_cases i <;> simp

private def mc3 (a b c : ℕ) : ℕ := Nat.choose (a + b + c) a * Nat.choose (b + c) b

/-- `multinomialCoeff (fin3Vec a b c) = Nat.choose (a + b + c) a * Nat.choose (b + c) b`. -/
lemma multinomialCoeff_fin3Vec (a b c : ℕ) :
    multinomialCoeff (fin3Vec a b c) = Nat.choose (a + b + c) a * Nat.choose (b + c) b := by
  have hspec := multinomialCoeff_spec (fin3Vec a b c)
  have hprod : ∏ i ∈ (fin3Vec a b c).support, Nat.factorial (fin3Vec a b c i) =
      Nat.factorial a * Nat.factorial b * Nat.factorial c := by
    rw [Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi], Fin.prod_univ_three]; simp [mul_assoc]
  rw [hprod, monWeight_fin3Vec] at hspec
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a (b + c))
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right b c)
  rw [Nat.add_sub_cancel_left] at h1 h2
  exact Nat.mul_left_cancel (by positivity) (hspec.trans (by
    rw [show a + b + c = a + (b + c) by omega, ← h1, ← h2]; ring))

private lemma multinomialCoeff_fin3Vec_eq_mc3 (a b c : ℕ) :
    multinomialCoeff (fin3Vec a b c) = mc3 a b c := multinomialCoeff_fin3Vec a b c

private def av3Fuel (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, a, b, c => if a = 0 ∧ b = 0 ∧ c = 0 then 1 else
    (if 0 < a ∧ ¬ m ∣ mc3 (a - 1) b c then av3Fuel m fuel (a - 1) b c else 0) +
    (if 0 < b ∧ ¬ m ∣ mc3 a (b - 1) c then av3Fuel m fuel a (b - 1) c else 0) +
    (if 0 < c ∧ ¬ m ∣ mc3 a b (c - 1) then av3Fuel m fuel a b (c - 1) else 0)

private lemma avoidingCount_fin3Vec_eq (m a b c : ℕ) :
    avoidingCount (Hm (Fin 3) m) (fin3Vec a b c) = av3Fuel m (a + b + c) a b c := by
  classical
  suffices h : ∀ n a b c, a + b + c = n →
      avoidingCount (Hm (Fin 3) m) (fin3Vec a b c) = av3Fuel m n a b c from h _ _ _ _ rfl
  intro n; induction n with
  | zero =>
    intro a b c hn; obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
    rw [show fin3Vec 0 0 0 = 0 by simp [fin3Vec_def], ← dpAvoidingCount_zero_eq_avoidingCount,
      dpAvoidingCount_self]; rfl
  | succ n ih =>
    intro a b c hn
    have hne : fin3Vec a b c ≠ 0 := fun h ↦ by
      have := congrArg monWeight h; rw [monWeight_fin3Vec, monWeight_zero] at this; omega
    rw [avoidingCount_eq_sum_sub (Hm (Fin 3) m) hne,
      show (fin3Vec a b c).support.filter (fun i ↦ fin3Vec a b c - unitVec i ∉ Hm (Fin 3) m) =
        Finset.univ.filter (fun i ↦ i ∈ (fin3Vec a b c).support ∧
          fin3Vec a b c - unitVec i ∉ Hm (Fin 3) m) by ext i; simp,
      Finset.sum_filter, Fin.sum_univ_three]
    have hs0 : fin3Vec a b c - unitVec 0 = fin3Vec (a - 1) b c := by
      ext i; fin_cases i <;> simp [fin3Vec_def]
    have hs1 : fin3Vec a b c - unitVec 1 = fin3Vec a (b - 1) c := by
      ext i; fin_cases i <;> simp [fin3Vec_def]
    have hs2 : fin3Vec a b c - unitVec 2 = fin3Vec a b (c - 1) := by
      ext i; fin_cases i <;> simp [fin3Vec_def]
    have hm0 : (0 : Fin 3) ∈ (fin3Vec a b c).support ↔ 0 < a := by
      rw [Finsupp.mem_support_iff, fin3Vec_apply_zero]; omega
    have hm1 : (1 : Fin 3) ∈ (fin3Vec a b c).support ↔ 0 < b := by
      rw [Finsupp.mem_support_iff, fin3Vec_apply_one]; omega
    have hm2 : (2 : Fin 3) ∈ (fin3Vec a b c).support ↔ 0 < c := by
      rw [Finsupp.mem_support_iff, fin3Vec_apply_two]; omega
    simp only [hm0, hm1, hm2, hs0, hs1, hs2, mem_Hm, multinomialCoeff_fin3Vec_eq_mc3, av3Fuel,
      show ¬ (a = 0 ∧ b = 0 ∧ c = 0) by omega, ↓reduceIte]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
      (split_ifs <;> first | exact ih _ _ _ (by omega) | rfl)

/-- Worked Example 2 (`sec:examples`): complete verification of the `Fin 3`, `m = 6` table
(L570–584), including `avoidingRank (Hm (Fin 3) 6) [0, 0, 1, 2] = 0` and unreachability of all
weight-`5` states in `H_6`. -/
theorem sec_examples_ex2 :
    (fin3Vec 3 0 0 ∉ Hm (Fin 3) 6 ∧ multinomialCoeff (fin3Vec 3 0 0) = 1) ∧
    (fin3Vec 2 1 0 ∉ Hm (Fin 3) 6 ∧ multinomialCoeff (fin3Vec 2 1 0) = 3) ∧
    (fin3Vec 1 1 1 ∈ Hm (Fin 3) 6 ∧ multinomialCoeff (fin3Vec 1 1 1) = 6 ∧
      avoidingCount (Hm (Fin 3) 6) (fin3Vec 1 1 1) = 6) ∧
    (fin3Vec 2 1 1 ∈ Hm (Fin 3) 6 ∧ multinomialCoeff (fin3Vec 2 1 1) = 12 ∧
      avoidingCount (Hm (Fin 3) 6) (fin3Vec 2 1 1) = 6 ∧
      IsAvoidingPath (Hm (Fin 3) 6) (fin3Vec 2 1 1) [0, 0, 1, 2] ∧
      avoidingRank (Hm (Fin 3) 6) ([0, 0, 1, 2] : List (Fin 3)) = 0) ∧
    (fin3Vec 2 2 0 ∈ Hm (Fin 3) 6 ∧ multinomialCoeff (fin3Vec 2 2 0) = 6 ∧
      avoidingCount (Hm (Fin 3) 6) (fin3Vec 2 2 0) = 6) ∧
    (fin3Vec 2 2 1 ∈ Hm (Fin 3) 6 ∧ multinomialCoeff (fin3Vec 2 2 1) = 30 ∧
      avoidingCount (Hm (Fin 3) 6) (fin3Vec 2 2 1) = 0) ∧
    (∀ x : Fin 3 →₀ ℕ, monWeight x = 5 → x ∈ Hm (Fin 3) 6 →
      avoidingCount (Hm (Fin 3) 6) x = 0) ∧
    (fin3Vec 3 2 1 ∈ Hm (Fin 3) 6 ∧ multinomialCoeff (fin3Vec 3 2 1) = 60 ∧
      avoidingCount (Hm (Fin 3) 6) (fin3Vec 3 2 1) = 12) ∧
    (fin3Vec 4 1 1 ∈ Hm (Fin 3) 6 ∧ multinomialCoeff (fin3Vec 4 1 1) = 30 ∧
      avoidingCount (Hm (Fin 3) 6) (fin3Vec 4 1 1) = 18) ∧
    (fin3Vec 2 2 2 ∈ Hm (Fin 3) 6 ∧ multinomialCoeff (fin3Vec 2 2 2) = 90 ∧
      avoidingCount (Hm (Fin 3) 6) (fin3Vec 2 2 2) = 0) := by
  have hc : ∀ a b c, multinomialCoeff (fin3Vec a b c) = mc3 a b c := multinomialCoeff_fin3Vec
  have hw0012 : IsAvoidingPath (Hm (Fin 3) 6) (fin3Vec 2 1 1) [0, 0, 1, 2] := by
    rw [isAvoidingPath_def]
    refine ⟨by ext i; fin_cases i <;> simp [wordCounts_cons, fin3Vec_def], fun k hk ⟨hkE, _⟩ ↦ ?_⟩
    rw [mem_Hm] at hkE; simp only [List.length_cons, List.length_nil] at hk; interval_cases k
    · simp at hkE
    · simp [wordCounts_cons] at hkE
    · simp only [List.take_succ_cons, List.take_zero, wordCounts_cons, wordCounts_nil,
        add_zero] at hkE
      rw [show unitVec (0 : Fin 3) + unitVec 0 = fin3Vec 2 0 0 by
        ext i; fin_cases i <;> simp [fin3Vec_def], hc] at hkE; revert hkE; decide
    · simp only [List.take_succ_cons, List.take_zero, wordCounts_cons, wordCounts_nil,
        add_zero] at hkE
      rw [show unitVec (0 : Fin 3) + (unitVec 0 + unitVec 1) = fin3Vec 2 1 0 by
        ext i; fin_cases i <;> simp [fin3Vec_def], hc] at hkE; revert hkE; decide
  have hrank : avoidingRank (Hm (Fin 3) 6) ([0, 0, 1, 2] : List (Fin 3)) = 0 := by
    have hsum0 : ∀ (v : Fin 3 →₀ ℕ) (a : Fin 3) [DecidablePred (· < a)],
        (∀ b : Fin 3, b < a → (fin3Vec 2 1 1 - v) b = 0) →
        (∑ b ∈ (fin3Vec 2 1 1 - v).support with b < a,
          dpAvoidingCount (Hm (Fin 3) 6) (fin3Vec 2 1 1) (v + unitVec b)) = 0 := fun v a _ hv ↦ by
      rw [Finset.filter_eq_empty_iff.mpr fun b hb hba ↦
        Finsupp.mem_support_iff.mp hb (hv b hba), Finset.sum_empty]
    rw [avoidingRank_def, ((isAvoidingPath_def _ _ _).mp hw0012).1]
    simp only [avoidingRankFrom_cons, avoidingRankFrom_nil]
    rw [hsum0 0 0 (fun b hb ↦ absurd hb (Fin.not_lt_zero b)),
      hsum0 _ 0 (fun b hb ↦ absurd hb (Fin.not_lt_zero b)),
      hsum0 _ 1 (fun b hb ↦ by fin_cases b <;> simp_all [fin3Vec_def]),
      hsum0 _ 2 (fun b hb ↦ by fin_cases b <;> simp_all [fin3Vec_def])]
  have hl5 : ∀ x : Fin 3 →₀ ℕ, monWeight x = 5 → x ∈ Hm (Fin 3) 6 →
      avoidingCount (Hm (Fin 3) 6) x = 0 := fun x hwt hx ↦ by
    rw [eq_fin3Vec x, monWeight_fin3Vec] at hwt; rw [eq_fin3Vec x, mem_Hm, hc] at hx
    rw [eq_fin3Vec x, avoidingCount_fin3Vec_eq, hwt]
    exact (by decide : ∀ a b c : Fin 6, a.1 + b.1 + c.1 = 5 → 6 ∣ mc3 a.1 b.1 c.1 →
      av3Fuel 6 5 a.1 b.1 c.1 = 0) ⟨x 0, by omega⟩ ⟨x 1, by omega⟩ ⟨x 2, by omega⟩ hwt hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hl5, ?_, ?_, ?_⟩ <;>
    simp only [mem_Hm, hc, avoidingCount_fin3Vec_eq] <;>
    first | exact ⟨by decide, by decide⟩ | exact ⟨by decide, by decide, by decide, hw0012, hrank⟩

end WorkedExamples


end Papers.arxiv_2608_20234
