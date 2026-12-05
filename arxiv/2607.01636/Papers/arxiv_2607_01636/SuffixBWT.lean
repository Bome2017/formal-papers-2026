module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuta Tsuruzono, Hiroki Arimura, Shunsuke
   Inenaga, "Output-Sensitive Construction of CDAWGs from BWT-Runs", arXiv:2607.01636,
   https://arxiv.org/abs/2607.01636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import CslibFrontier.Algorithms.Lean.SuffixArray.Search
public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import Papers.arxiv_2607_01636.Defs
public import Papers.arxiv_2607_01636.Marked
import Batteries.Data.List.Perm
import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Suffix-Array Intervals, BWT Bridge, and LF-Mapping

This module formalizes Section 4.1 of `arXiv:2607.01636`, bridging `CslibFrontier`'s
`SuffixArray`, `BurrowsWheeler`, and `List.lcpLen` on marked strings `T = $S#`:

* Suffix-array intervals `IsSARange`, inverse suffix array `isa`, and `lce`.
* Equivalence of suffix order and cyclic-rotation order on `T = $S#`, establishing
  `bwtMatrix T = (suffixArray T).map (T.rotate ·)`, `getElem_bwtLast_eq`, and
  `getElem_suffixArray_lfMap`.
* Computable BWT range-distinct query `bwtRangeDistinct`, exact specification
  `isBWTRangeDistinctSpec_bwtRangeDistinct`, and the LF-mapping range formula
  `isSARange_cons_of_lfMap` (`range(aw) = [LF(p_a), LF(q_a)]`).
-/

public section

namespace Papers.arxiv_2607_01636

open Cslib.Algorithms.Lean.BurrowsWheeler Cslib.Algorithms.Lean.SuffixArray

section SuffixArrayBasics

variable {α : Type*} [LinearOrder α]

/-- Inverse suffix array `ISA[i]` (0-based rank of suffix `T.drop i` in `suffixArray T`). -/
def isa (T : List α) (i : ℕ) : ℕ :=
  (suffixArray T).idxOf i

/-- Longest common extension `LCE(i, j)` of suffixes `T.drop i` and `T.drop j`. -/
def lce (T : List α) (i j : ℕ) : ℕ :=
  List.lcpLen (T.drop i) (T.drop j)

/-- Closed 0-based suffix-array interval `[L, R]` of `w` in `T`: the suffixes of rank `r`
starting with `w` are precisely those with `L ≤ r ≤ R`. -/
def IsSARange (T w : List α) (L R : ℕ) : Prop :=
  L ≤ R ∧ R < T.length ∧
    ∀ (r : ℕ) (hr : r < (suffixArray T).length),
      w <+: T.drop ((suffixArray T)[r]'hr) ↔ L ≤ r ∧ r ≤ R

/-- `lce T i j` equals `List.lcpLen (T.drop i) (T.drop j)`. -/
theorem lce_eq (T : List α) (i j : ℕ) : lce T i j = List.lcpLen (T.drop i) (T.drop j) := by rfl

/-- Symmetry of `lce`. -/
theorem lce_comm (T : List α) (i j : ℕ) : lce T i j = lce T j i :=
  List.lcpLen_comm (T.drop i) (T.drop j)

/-- Length of `suffixArray T` equals `T.length`. -/
theorem length_suffixArray (T : List α) : (suffixArray T).length = T.length :=
  (isSuffixArray_suffixArray T).length_eq

/-- For every valid position `i < T.length`, `isa T i < T.length`. -/
theorem isa_lt {T : List α} {i : ℕ} (hi : i < T.length) : isa T i < T.length := by
  have hsa := isSuffixArray_suffixArray T
  rw [← hsa.length_eq]
  exact List.idxOf_lt_length_of_mem (hsa.mem_iff.mpr hi)

/-- `SA[ISA[i]] = i` for every `i < T.length`. -/
theorem getElem_suffixArray_isa {T : List α} {i : ℕ} (hi : i < T.length) :
    (suffixArray T)[isa T i]'(by rw [length_suffixArray]; exact isa_lt hi) = i :=
  List.getElem_idxOf (by rw [length_suffixArray]; exact isa_lt hi)

/-- `ISA[SA[r]] = r` for every `r < T.length`. -/
theorem isa_getElem_suffixArray {T : List α} {r : ℕ} (hr : r < (suffixArray T).length) :
    isa T ((suffixArray T)[r]'hr) = r := by
  have hsa := isSuffixArray_suffixArray T
  have hi : (suffixArray T)[r]'hr < T.length := hsa.getElem_lt hr
  have h1 := getElem_suffixArray_isa hi
  exact (hsa.getElem_eq_getElem_iff (by rw [length_suffixArray]; exact isa_lt hi) hr).mp h1

/-- Rank order via `isa` agrees with lexicographic order of suffixes. -/
theorem isa_lt_isa_iff_drop_lt {T : List α} {i j : ℕ} (hi : i < T.length) (hj : j < T.length) :
    isa T i < isa T j ↔ T.drop i < T.drop j := by
  have hsa := isSuffixArray_suffixArray T
  have h1 : isa T i < (suffixArray T).length := by rw [length_suffixArray]; exact isa_lt hi
  have h2 : isa T j < (suffixArray T).length := by rw [length_suffixArray]; exact isa_lt hj
  rw [hsa.lt_iff_drop_lt h1 h2, getElem_suffixArray_isa hi, getElem_suffixArray_isa hj]

/-- Unfolding characterization of `IsSARange`. -/
theorem isSARange_iff {T w : List α} {L R : ℕ} :
    IsSARange T w L R ↔
      L ≤ R ∧ R < T.length ∧
        ∀ (r : ℕ) (hr : r < (suffixArray T).length),
          w <+: T.drop ((suffixArray T)[r]'hr) ↔ L ≤ r ∧ r ≤ R := by rfl

/-- Suffix-array intervals are unique. -/
theorem isSARange_unique {T w : List α} {L₁ R₁ L₂ R₂ : ℕ}
    (h₁ : IsSARange T w L₁ R₁) (h₂ : IsSARange T w L₂ R₂) : L₁ = L₂ ∧ R₁ = R₂ := by
  obtain ⟨hLR₁, hR₁, hspec₁⟩ := isSARange_iff.mp h₁
  obtain ⟨hLR₂, hR₂, hspec₂⟩ := isSARange_iff.mp h₂
  have hlen := length_suffixArray T
  have h1L : L₂ ≤ L₁ ∧ L₁ ≤ R₂ :=
    (hspec₂ L₁ (by omega)).mp ((hspec₁ L₁ (by omega)).mpr ⟨le_rfl, hLR₁⟩)
  have h2L : L₁ ≤ L₂ ∧ L₂ ≤ R₁ :=
    (hspec₁ L₂ (by omega)).mp ((hspec₂ L₂ (by omega)).mpr ⟨le_rfl, hLR₂⟩)
  have h1R : L₂ ≤ R₁ ∧ R₁ ≤ R₂ :=
    (hspec₂ R₁ (by omega)).mp ((hspec₁ R₁ (by omega)).mpr ⟨hLR₁, le_rfl⟩)
  have h2R : L₁ ≤ R₂ ∧ R₂ ≤ R₁ :=
    (hspec₁ R₂ (by omega)).mp ((hspec₂ R₂ (by omega)).mpr ⟨hLR₂, le_rfl⟩)
  exact ⟨by omega, by omega⟩

/-- The empty string has suffix-array interval `[0, T.length - 1]` for every non-empty `T`. -/
theorem isSARange_nil {T : List α} (hT : T ≠ []) : IsSARange T [] 0 (T.length - 1) := by
  have hpos : 0 < T.length := List.length_pos_iff.mpr hT
  have hlen := length_suffixArray T
  rw [isSARange_iff]
  refine ⟨Nat.zero_le _, by omega, fun r hr ↦ ?_⟩
  simp only [List.nil_prefix, Nat.zero_le, true_and, true_iff]
  omega

/-- Every substring `w` of a non-empty string `T` has a suffix-array interval `[L, R]`, obtained
directly from `CslibFrontier.Algorithms.Lean.SuffixArray.search`. -/
theorem exists_isSARange_of_isSubstr {T w : List α} (hT : T ≠ []) (hw : IsSubstr T w) :
    ∃ L R, IsSARange T w L R := by
  rcases eq_or_ne w [] with rfl | hne
  · exact ⟨0, T.length - 1, isSARange_nil hT⟩
  · have hsa := isSuffixArray_suffixArray T
    obtain ⟨hlohi, hhi, hspec⟩ := search_spec hsa w
    set lo := (search T (suffixArray T) w).1
    set hi := (search T (suffixArray T) w).2
    obtain ⟨i, hi_mem⟩ := isSubstr_iff_startPositions_nonempty.mp hw
    have hi_lt : i < T.length := startPositions_lt_length_of_ne_nil hi_mem hne
    obtain ⟨r₀, hr₀, hsr₀⟩ := hsa.exists_getElem_eq hi_lt
    have hr₀_range := (hspec r₀ hr₀).mp (hsr₀ ▸ (mem_startPositions_iff.mp hi_mem).2)
    have hlt : lo < hi := by omega
    have hlen := hsa.length_eq
    refine ⟨lo, hi - 1, isSARange_iff.mpr ⟨by omega, by omega, fun r hr ↦ ?_⟩⟩
    rw [hspec r hr]
    omega

/-- A substring `w` with SA interval `[L, R]` is recovered as `(T.drop sa[L]).take |w|`. -/
theorem eq_take_drop_of_isSARange {T w : List α} {L R : ℕ} (h : IsSARange T w L R) :
    w = (T.drop ((suffixArray T)[L]'(by
      rw [length_suffixArray]
      have h1 := (isSARange_iff.mp h).1
      have h2 := (isSARange_iff.mp h).2.1
      omega))).take w.length := by
  obtain ⟨hLR, hR, hspec⟩ := isSARange_iff.mp h
  have hL : L < (suffixArray T).length := by rw [length_suffixArray]; omega
  exact List.prefix_iff_eq_take.mp ((hspec L hL).mpr ⟨le_rfl, hLR⟩)

/-- For a non-empty string `w` with suffix-array interval `[L, R]`, `occ T w = R - L + 1`. -/
theorem occ_eq_range_width {T w : List α} {L R : ℕ} (hw : w ≠ []) (h : IsSARange T w L R) :
    occ T w = R - L + 1 := by
  obtain ⟨hLR, hR, hspec⟩ := isSARange_iff.mp h
  have hsa := isSuffixArray_suffixArray T
  have hlen := hsa.length_eq
  rw [occ_eq_card_startPositions]
  have hbij : (startPositions T w).card = (Finset.Icc L R).card := by
    refine Finset.card_bij (fun i _ ↦ isa T i) ?_ ?_ ?_
    · intro i hi
      have hilt : i < T.length := startPositions_lt_length_of_ne_nil hi hw
      have hri : isa T i < (suffixArray T).length := by rw [hlen]; exact isa_lt hilt
      have hpre : w <+: T.drop ((suffixArray T)[isa T i]'hri) := by
        rw [getElem_suffixArray_isa hilt]
        exact (mem_startPositions_iff.mp hi).2
      exact Finset.mem_Icc.mpr ((hspec _ hri).mp hpre)
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := startPositions_lt_length_of_ne_nil hi₁ hw
      have h2 := startPositions_lt_length_of_ne_nil hi₂ hw
      calc i₁ = (suffixArray T)[isa T i₁]'(by rw [hlen]; exact isa_lt h1) :=
            (getElem_suffixArray_isa h1).symm
        _ = (suffixArray T)[isa T i₂]'(by rw [hlen]; exact isa_lt h2) := by simp [heq]
        _ = i₂ := getElem_suffixArray_isa h2
    · intro r hr
      obtain ⟨hLr, hrR⟩ := Finset.mem_Icc.mp hr
      have hrlen : r < (suffixArray T).length := by omega
      have hpre := (hspec r hrlen).mpr ⟨hLr, hrR⟩
      have hilt := hsa.getElem_lt hrlen
      refine ⟨(suffixArray T)[r]'hrlen,
        mem_startPositions_iff.mpr ⟨by omega, hpre⟩, isa_getElem_suffixArray hrlen⟩
  rw [hbij, Nat.card_Icc]
  omega

end SuffixArrayBasics

/-! ## Bridge between `suffixArray` and `bwtMatrix` / `bwtLast` / `lfMap` on `T = $S#` -/

section SuffixBWTBridge

variable {α : Type*} [LinearOrder α] {S T : List α} {dollar hash : α}

private theorem lt_iff_getElem_lcpLen {u v : List α}
    (hk : List.lcpLen u v < u.length ∧ List.lcpLen u v < v.length) :
    u < v ↔ u[List.lcpLen u v]'hk.1 < v[List.lcpLen u v]'hk.2 := by
  induction u generalizing v with
  | nil => simp at hk
  | cons a u ih =>
    cases v with
    | nil => simp at hk
    | cons b v =>
      rcases eq_or_ne a b with rfl | hab
      · simp only [List.lcpLen_cons_cons_self, List.length_cons, Nat.add_lt_add_iff_right] at hk ⊢
        rw [List.getElem_cons_succ, List.getElem_cons_succ]
        have hcons : a :: u < a :: v ↔ u < v := List.lex_cons_iff
        rw [hcons]
        exact ih hk
      · simp only [List.lcpLen_cons_cons, hab, ↓reduceIte, List.getElem_cons_zero]
        constructor
        · intro hlt
          cases hlt with
          | rel h => exact h
          | cons _ => exact (hab rfl).elim
        · exact fun h ↦ List.Lex.rel h

/-- In a marked string `T = $S#`, distinct suffixes have longest common prefix strictly shorter
than both suffixes. -/
theorem IsMarkedString.lcpLen_drop_lt (h : IsMarkedString S dollar hash T)
    {i j : ℕ} (hi : i < T.length) (hj : j < T.length) (hne : i ≠ j) :
    List.lcpLen (T.drop i) (T.drop j) < (T.drop i).length ∧
      List.lcpLen (T.drop i) (T.drop j) < (T.drop j).length := by
  have aux : ∀ a b, a < b → b < T.length →
      List.lcpLen (T.drop a) (T.drop b) < T.length - b := by
    intro a b hab hb
    by_contra hge
    have hle : T.length - b ≤ List.lcpLen (T.drop a) (T.drop b) := by omega
    obtain ⟨_, _, htake⟩ := List.le_lcpLen_iff.mp hle
    have hidx : T.length - 1 - b < T.length - b := by omega
    have hget := congrArg (fun l ↦ l[T.length - 1 - b]?) htake
    rw [List.getElem?_take_of_lt hidx, List.getElem?_take_of_lt hidx,
      List.getElem?_drop, List.getElem?_drop] at hget
    have hb_eq : b + (T.length - 1 - b) = T.length - 1 := by omega
    have ha_lt : a + (T.length - 1 - b) < T.length - 1 := by omega
    rw [hb_eq, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)] at hget
    have heq := Option.some.inj hget
    rw [h.getElem_last] at heq
    exact h.getElem_ne_hash_of_lt_last ha_lt heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := aux i j hlt hj
    simp only [List.length_drop]
    exact ⟨by omega, this⟩
  · have := aux j i hgt hi
    rw [List.lcpLen_comm] at this
    simp only [List.length_drop]
    exact ⟨this, by omega⟩

/-- On `T = $S#`, suffix order coincides with cyclic-rotation order for any linear order on `α`. -/
theorem IsMarkedString.drop_lt_drop_iff_rotate_lt_rotate (h : IsMarkedString S dollar hash T)
    {i j : ℕ} (hi : i < T.length) (hj : j < T.length) :
    T.drop i < T.drop j ↔ T.rotate i < T.rotate j := by
  rcases eq_or_ne i j with rfl | hne
  · simp
  · have hk := h.lcpLen_drop_lt hi hj hne
    set k := List.lcpLen (T.drop i) (T.drop j)
    have hki : k < T.length - i := by simpa only [List.length_drop] using hk.1
    have hkj : k < T.length - j := by simpa only [List.length_drop] using hk.2
    have hget_rot : ∀ p (hp : p < T.length) (t : ℕ) (ht : t < T.length - p),
        (T.rotate p)[t]'(by rw [List.length_rotate]; omega) = T[p + t]'(by omega) := by
      intro p hp t ht
      rw [List.getElem_rotate]
      have hmod : (t + p) % T.length = p + t := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [hmod]
    have htake_rot : ∀ p (hp : p < T.length) (m : ℕ) (hm : m ≤ T.length - p),
        (T.rotate p).take m = (T.drop p).take m := by
      intro p hp m hm
      refine List.ext_getElem (by simp; omega) fun t h1 h2 ↦ ?_
      simp only [List.getElem_take, List.getElem_drop]
      exact hget_rot p hp t (by simp at h1; omega)
    have hlcp_rot : List.lcpLen (T.rotate i) (T.rotate j) = k := by
      have hge : k ≤ List.lcpLen (T.rotate i) (T.rotate j) := by
        rw [List.le_lcpLen_iff]
        refine ⟨by rw [List.length_rotate]; omega, by rw [List.length_rotate]; omega, ?_⟩
        rw [htake_rot i hi k (by omega), htake_rot j hj k (by omega)]
        exact (List.le_lcpLen_iff.mp (le_refl k)).2.2
      have hne_k : (T.drop i)[k]'hk.1 ≠ (T.drop j)[k]'hk.2 := by
        intro heq
        have hsucc : k + 1 ≤ List.lcpLen (T.drop i) (T.drop j) := by
          rw [List.le_lcpLen_iff]
          refine ⟨by omega, by omega, ?_⟩
          rw [List.take_add_one, List.take_add_one,
            (List.le_lcpLen_iff.mp (le_refl k)).2.2,
            List.getElem?_eq_getElem hk.1, List.getElem?_eq_getElem hk.2, heq]
        omega
      have hnot : ¬ k + 1 ≤ List.lcpLen (T.rotate i) (T.rotate j) := by
        intro hsucc
        obtain ⟨_, _, htake⟩ := List.le_lcpLen_iff.mp hsucc
        rw [htake_rot i hi (k + 1) (by omega), htake_rot j hj (k + 1) (by omega)] at htake
        have hget := congrArg (fun l ↦ l[k]?) htake
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
          List.getElem?_eq_getElem hk.1, List.getElem?_eq_getElem hk.2] at hget
        exact hne_k (Option.some.inj hget)
      omega
    have hk_rot : List.lcpLen (T.rotate i) (T.rotate j) < (T.rotate i).length ∧
        List.lcpLen (T.rotate i) (T.rotate j) < (T.rotate j).length := by
      rw [hlcp_rot, List.length_rotate, List.length_rotate]
      exact ⟨by omega, by omega⟩
    rw [lt_iff_getElem_lcpLen hk, lt_iff_getElem_lcpLen hk_rot]
    simp only [hlcp_rot, List.getElem_drop]
    rw [hget_rot i hi k hki, hget_rot j hj k hkj]

/-- Distinct positions `< |T|` give distinct cyclic rotations of `T = $S#`. -/
theorem IsMarkedString.rotate_injective_on_lt (h : IsMarkedString S dollar hash T)
    {i j : ℕ} (hi : i < T.length) (hj : j < T.length) (heq : T.rotate i = T.rotate j) :
    i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := h.drop_lt_drop_iff_rotate_lt_rotate hi hj
    rcases lt_trichotomy (T.drop i) (T.drop j) with hd | hd | hd
    · exact (h1.mp hd).ne heq
    · have := congrArg List.length hd
      simp only [List.length_drop] at this
      omega
    · exact ((h.drop_lt_drop_iff_rotate_lt_rotate hj hi).mp hd).ne heq.symm
  · have h1 := h.drop_lt_drop_iff_rotate_lt_rotate hj hi
    rcases lt_trichotomy (T.drop j) (T.drop i) with hd | hd | hd
    · exact (h1.mp hd).ne heq.symm
    · have := congrArg List.length hd
      simp only [List.length_drop] at this
      omega
    · exact ((h.drop_lt_drop_iff_rotate_lt_rotate hi hj).mp hd).ne heq

/-- On `T = $S#`, `bwtMatrix T` equals `(suffixArray T).map (T.rotate ·)`. -/
theorem IsMarkedString.bwtMatrix_eq_map_rotate_suffixArray
    (h : IsMarkedString S dollar hash T) :
    bwtMatrix T = (suffixArray T).map (T.rotate ·) := by
  have hsa := isSuffixArray_suffixArray T
  have hcyc : T.cyclicPermutations = (List.range T.length).map (T.rotate ·) := by
    refine List.ext_getElem (by simp [List.length_cyclicPermutations_of_ne_nil T h.ne_nil])
      fun i h1 h2 ↦ ?_
    simp [List.getElem_cyclicPermutations]
  have hperm : (bwtMatrix T).Perm ((suffixArray T).map (T.rotate ·)) :=
    (bwtMatrix_perm T).trans (hcyc ▸ hsa.perm.symm.map _)
  have hpw : ((suffixArray T).map (T.rotate ·)).Pairwise (· ≤ ·) := by
    refine List.Pairwise.map _ ?_ (List.Pairwise.and_mem.mp hsa.sorted)
    rintro i j ⟨hi, hj, hij⟩
    exact ((h.drop_lt_drop_iff_rotate_lt_rotate (hsa.mem_iff.mp hi) (hsa.mem_iff.mp hj)).mp hij).le
  exact List.Perm.eq_of_pairwise' (pairwise_bwtMatrix T) hpw hperm

/-- Entry `r` of `bwtLast T` for `T = $S#` is `T[(sa[r] + n - 1) % n]`. -/
theorem IsMarkedString.getElem_bwtLast_eq (h : IsMarkedString S dollar hash T)
    {r : ℕ} (hr : r < T.length) :
    (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) =
      T[((suffixArray T)[r]'(by rw [length_suffixArray]; exact hr) + T.length - 1) % T.length]'(
        Nat.mod_lt _ (by have := h.two_le_length; omega)) := by
  have hr_sa : r < (suffixArray T).length := by rw [length_suffixArray]; exact hr
  have h1 := getElem?_bwtLast T r
  rw [List.getElem?_eq_getElem (by rw [length_bwtLast]; exact hr),
    h.bwtMatrix_eq_map_rotate_suffixArray, List.getElem?_map,
    List.getElem?_eq_getElem hr_sa, Option.map_some, Option.bind_some,
    List.getLast?_eq_getElem?, List.length_rotate,
    List.getElem?_rotate (by have := h.two_le_length; omega)] at h1
  have hidx : (T.length - 1 + (suffixArray T)[r]'hr_sa) % T.length =
      ((suffixArray T)[r]'hr_sa + T.length - 1) % T.length := by
    congr 1; have := h.two_le_length; omega
  rw [hidx, List.getElem?_eq_getElem (Nat.mod_lt _ (by have := h.two_le_length; omega))] at h1
  exact Option.some.inj h1

/-- When `sa[r] = 0`, `(bwtLast T)[r] = hash`. -/
theorem IsMarkedString.getElem_bwtLast_of_sa_zero (h : IsMarkedString S dollar hash T)
    {r : ℕ} (hr : r < T.length)
    (h0 : (suffixArray T)[r]'(by rw [length_suffixArray]; exact hr) = 0) :
    (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) = hash := by
  rw [h.getElem_bwtLast_eq hr]
  have h2 := h.two_le_length
  have hmod : (0 + T.length - 1) % T.length = T.length - 1 := by
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  simp only [h0, hmod, h.getElem_last]

/-- When `0 < sa[r]`, `(bwtLast T)[r] = T[sa[r] - 1]`. -/
theorem IsMarkedString.getElem_bwtLast_of_sa_pos (h : IsMarkedString S dollar hash T)
    {r : ℕ} (hr : r < T.length)
    (hpos : 0 < (suffixArray T)[r]'(by rw [length_suffixArray]; exact hr)) :
    (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) =
      T[(suffixArray T)[r]'(by rw [length_suffixArray]; exact hr) - 1]'(by
        have hlt := (isSuffixArray_suffixArray T).getElem_lt
          (r := r) (by rw [length_suffixArray]; exact hr)
        omega) := by
  rw [h.getElem_bwtLast_eq hr]
  have hr_sa : r < (suffixArray T).length := by rw [length_suffixArray]; exact hr
  have hsa_lt := (isSuffixArray_suffixArray T).getElem_lt hr_sa
  have hmod : ((suffixArray T)[r]'hr_sa + T.length - 1) % T.length =
      (suffixArray T)[r]'hr_sa - 1 := by
    have hadd : (suffixArray T)[r]'hr_sa + T.length - 1 =
        ((suffixArray T)[r]'hr_sa - 1) + T.length := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp only [hmod]

/-- `lfMap (bwtLast T) r < T.length` for `r < T.length`. -/
theorem IsMarkedString.lfMap_lt (h : IsMarkedString S dollar hash T)
    {r : ℕ} (hr : r < T.length) : lfMap (bwtLast T) r < T.length := by
  have hlen : (bwtMatrix T).length = T.length := length_bwtMatrix h.ne_nil
  have := lfMap_bwtLast_lt T (r := r) (by omega)
  omega

/-- On `T = $S#`, `SA[LF(r)] = (SA[r] + n - 1) % n`. -/
theorem IsMarkedString.getElem_suffixArray_lfMap (h : IsMarkedString S dollar hash T)
    {r : ℕ} (hr : r < T.length) :
    (suffixArray T)[lfMap (bwtLast T) r]'(by rw [length_suffixArray]; exact h.lfMap_lt hr) =
      ((suffixArray T)[r]'(by rw [length_suffixArray]; exact hr) + T.length - 1) % T.length := by
  have hsa := isSuffixArray_suffixArray T
  have hbm_len : (bwtMatrix T).length = T.length := length_bwtMatrix h.ne_nil
  have hlf_lt : lfMap (bwtLast T) r < T.length := h.lfMap_lt hr
  have hrot := rotate_one_getElem_bwtMatrix_lfMap T (r := r) (by omega)
  have hr_sa : r < (suffixArray T).length := by rw [length_suffixArray]; exact hr
  have hlf_sa : lfMap (bwtLast T) r < (suffixArray T).length := by
    rw [length_suffixArray]; exact hlf_lt
  have hrow1 : (bwtMatrix T)[lfMap (bwtLast T) r]'(by omega) =
      T.rotate ((suffixArray T)[lfMap (bwtLast T) r]'hlf_sa) := by
    simp [h.bwtMatrix_eq_map_rotate_suffixArray]
  have hrow2 : (bwtMatrix T)[r]'(by omega) = T.rotate ((suffixArray T)[r]'hr_sa) := by
    simp [h.bwtMatrix_eq_map_rotate_suffixArray]
  rw [hrow1, hrow2, List.rotate_rotate] at hrot
  have hrot_mod : T.rotate (((suffixArray T)[lfMap (bwtLast T) r]'hlf_sa + 1) % T.length) =
      T.rotate ((suffixArray T)[r]'hr_sa) := by
    rwa [List.rotate_mod]
  have heq := h.rotate_injective_on_lt
    (Nat.mod_lt _ (by have := h.two_le_length; omega)) (hsa.getElem_lt hr_sa) hrot_mod
  have hlt1 := hsa.getElem_lt hlf_sa
  have hlt2 := hsa.getElem_lt hr_sa
  have h2 := h.two_le_length
  rcases eq_or_ne ((suffixArray T)[r]'hr_sa) 0 with h0 | hpos
  · rw [h0] at heq ⊢
    have hmod_r : (0 + T.length - 1) % T.length = T.length - 1 := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_r]
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hlt1) with hlt' | heq'
    · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
    · exact heq'
  · have hmod_r : ((suffixArray T)[r]'hr_sa + T.length - 1) % T.length =
        (suffixArray T)[r]'hr_sa - 1 := by
      have : (suffixArray T)[r]'hr_sa + T.length - 1 =
          ((suffixArray T)[r]'hr_sa - 1) + T.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_r]
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hlt1) with hlt' | heq'
    · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
    · have : ((suffixArray T)[lfMap (bwtLast T) r]'hlf_sa + 1) % T.length = 0 := by
        rw [heq', Nat.sub_add_cancel (by omega), Nat.mod_self]
      omega

/-- On `T = $S#`, `LF(r) = ISA[(SA[r] + n - 1) % n]`. -/
theorem IsMarkedString.lfMap_eq_isa (h : IsMarkedString S dollar hash T)
    {r : ℕ} (hr : r < T.length) :
    lfMap (bwtLast T) r =
      isa T (((suffixArray T)[r]'(by rw [length_suffixArray]; exact hr) + T.length - 1) %
        T.length) := by
  have h1 := h.getElem_suffixArray_lfMap hr
  have hlf_sa : lfMap (bwtLast T) r < (suffixArray T).length := by
    rw [length_suffixArray]; exact h.lfMap_lt hr
  rw [← h1, isa_getElem_suffixArray hlf_sa]

/-- Monotonicity of `lfMap` on equal characters of `L`. -/
theorem lfMap_mono_of_getElem_eq {L : List α} {r₁ r₂ : ℕ} {a : α}
    (h12 : r₁ ≤ r₂) (h1 : L[r₁]? = some a) (h2 : L[r₂]? = some a) :
    lfMap L r₁ ≤ lfMap L r₂ := by
  simp only [lfMap, h1, h2]
  exact Nat.add_le_add_left ((List.take_prefix_take_left (l := L) h12).sublist.count_le a) _

/-! ## BWT range-distinct query and LF-mapping of intervals (Section 4.1) -/

/-- Update an accumulator list of `(a, p_a, q_a)` triples with a new occurrence of `c` at `r`. -/
def insertRangeTriple (c : α) (r : ℕ) : List (α × ℕ × ℕ) → List (α × ℕ × ℕ)
  | [] => [(c, r, r)]
  | (a, p, q) :: rest =>
    if c = a then (a, min p r, max q r) :: rest
    else (a, p, q) :: insertRangeTriple c r rest

/-- Auxiliary left-to-right scan computing BWT range-distinct triples on `[lo, hi]`. -/
def bwtRangeDistinctAux (L : List α) (r hi : ℕ) (acc : List (α × ℕ × ℕ)) :
    List (α × ℕ × ℕ) :=
  if _ : r ≤ hi then
    let acc' := match L[r]? with
      | some c => insertRangeTriple c r acc
      | none => acc
    bwtRangeDistinctAux L (r + 1) hi acc'
  else acc
termination_by hi + 1 - r
decreasing_by omega

/-- Computable BWT range-distinct query on `[lo, hi]`, returning `(a, p_a, q_a)` where `p_a` and
`q_a` are the first and last indices in `[lo, hi]` with `L[r]? = some a`. -/
def bwtRangeDistinct (L : List α) (lo hi : ℕ) : List (α × ℕ × ℕ) :=
  bwtRangeDistinctAux L lo hi []

/-- Specification of a BWT range-distinct result on `[lo, hi]`. -/
def IsBWTRangeDistinctSpec (L : List α) (lo hi : ℕ) (res : List (α × ℕ × ℕ)) : Prop :=
  (res.map Prod.fst).Nodup ∧
    ∀ a p q, (a, p, q) ∈ res ↔
      lo ≤ p ∧ p ≤ q ∧ q ≤ hi ∧ L[p]? = some a ∧ L[q]? = some a ∧
        ∀ r, lo ≤ r → r ≤ hi → L[r]? = some a → p ≤ r ∧ r ≤ q

omit [LinearOrder α] in
/-- Unfolding characterization of `IsBWTRangeDistinctSpec`. -/
theorem isBWTRangeDistinctSpec_iff {L : List α} {lo hi : ℕ} {res : List (α × ℕ × ℕ)} :
    IsBWTRangeDistinctSpec L lo hi res ↔
      (res.map Prod.fst).Nodup ∧
        ∀ a p q, (a, p, q) ∈ res ↔
          lo ≤ p ∧ p ≤ q ∧ q ≤ hi ∧ L[p]? = some a ∧ L[q]? = some a ∧
            ∀ r, lo ≤ r → r ≤ hi → L[r]? = some a → p ≤ r ∧ r ≤ q := by rfl

private theorem mem_insertRangeTriple_fst (c : α) (r : ℕ) (acc : List (α × ℕ × ℕ)) (a : α) :
    a ∈ (insertRangeTriple c r acc).map Prod.fst ↔ a = c ∨ a ∈ acc.map Prod.fst := by
  induction acc with
  | nil => simp [insertRangeTriple]
  | cons hd tl ih =>
    rcases hd with ⟨b, p, q⟩
    simp only [insertRangeTriple]
    split_ifs with hcb
    · subst hcb
      simp only [List.map_cons, List.mem_cons]
      tauto
    · simp only [List.map_cons, List.mem_cons, ih]
      tauto

private theorem nodup_insertRangeTriple_fst {c : α} {r : ℕ} {acc : List (α × ℕ × ℕ)}
    (hnd : (acc.map Prod.fst).Nodup) : ((insertRangeTriple c r acc).map Prod.fst).Nodup := by
  induction acc with
  | nil => simp [insertRangeTriple]
  | cons hd tl ih =>
    rcases hd with ⟨b, p, q⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [insertRangeTriple]
    split_ifs with hcb
    · simpa [List.map_cons, List.nodup_cons] using hnd
    · simp only [List.map_cons, List.nodup_cons, mem_insertRangeTriple_fst]
      exact ⟨fun h ↦ h.elim (fun heq ↦ hcb heq.symm) hnd.1, ih hnd.2⟩

private theorem mem_insertRangeTriple_iff {c : α} {r : ℕ} {acc : List (α × ℕ × ℕ)}
    (hnd : (acc.map Prod.fst).Nodup) {a : α} {p q : ℕ} :
    (a, p, q) ∈ insertRangeTriple c r acc ↔
      (a ≠ c ∧ (a, p, q) ∈ acc) ∨
      (a = c ∧ ((c ∉ acc.map Prod.fst ∧ p = r ∧ q = r) ∨
        ∃ p₀ q₀, (c, p₀, q₀) ∈ acc ∧ p = min p₀ r ∧ q = max q₀ r)) := by
  induction acc with
  | nil =>
    simp only [insertRangeTriple, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil,
      List.map_nil, not_false_eq_true, true_and, false_and, or_false, and_false, false_or,
      exists_false]
  | cons hd tl ih =>
    rcases hd with ⟨b, p₀, q₀⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [insertRangeTriple]
    split_ifs with hcb
    · subst hcb
      constructor
      · intro hmem
        rcases List.mem_cons.mp hmem with heq | htl
        · cases heq
          exact Or.inr ⟨rfl, Or.inr ⟨p₀, q₀, List.mem_cons_self, rfl, rfl⟩⟩
        · have hac : a ≠ c := fun h ↦ hnd.1 (h ▸ List.mem_map.mpr ⟨(a, p, q), htl, rfl⟩)
          exact Or.inl ⟨hac, List.mem_cons_of_mem _ htl⟩
      · rintro (⟨hac, hmem⟩ | ⟨rfl, ⟨hnot, _, _⟩ | ⟨p₁, q₁, hmem, rfl, rfl⟩⟩)
        · rcases List.mem_cons.mp hmem with heq | htl
          · cases heq; exact (hac rfl).elim
          · exact List.mem_cons_of_mem _ htl
        · exact (hnot (by simp)).elim
        · rcases List.mem_cons.mp hmem with heq | htl
          · cases heq; exact List.mem_cons_self
          · exact (hnd.1 (List.mem_map.mpr ⟨(a, p₁, q₁), htl, rfl⟩)).elim
    · constructor
      · intro hmem
        rcases List.mem_cons.mp hmem with heq | htl
        · cases heq
          exact Or.inl ⟨Ne.symm hcb, List.mem_cons_self⟩
        · rcases (ih hnd.2).mp htl with
            ⟨hac, hmem'⟩ | ⟨rfl, ⟨hnot, rfl, rfl⟩ | ⟨p₁, q₁, hmem', rfl, rfl⟩⟩
          · exact Or.inl ⟨hac, List.mem_cons_of_mem _ hmem'⟩
          · refine Or.inr ⟨rfl, Or.inl ⟨?_, rfl, rfl⟩⟩
            simp only [List.map_cons, List.mem_cons, not_or]
            exact ⟨hcb, hnot⟩
          · exact Or.inr ⟨rfl, Or.inr ⟨p₁, q₁, List.mem_cons_of_mem _ hmem', rfl, rfl⟩⟩
      · rintro (⟨hac, hmem⟩ | ⟨rfl, ⟨hnot, rfl, rfl⟩ | ⟨p₁, q₁, hmem, rfl, rfl⟩⟩)
        · rcases List.mem_cons.mp hmem with heq | htl
          · cases heq; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ ((ih hnd.2).mpr (Or.inl ⟨hac, htl⟩))
        · simp only [List.map_cons, List.mem_cons, not_or] at hnot
          exact List.mem_cons_of_mem _ ((ih hnd.2).mpr (Or.inr ⟨rfl, Or.inl ⟨hnot.2, rfl, rfl⟩⟩))
        · rcases List.mem_cons.mp hmem with heq | htl
          · cases heq; exact (hcb rfl).elim
          · exact List.mem_cons_of_mem _
              ((ih hnd.2).mpr (Or.inr ⟨rfl, Or.inr ⟨p₁, q₁, htl, rfl, rfl⟩⟩))

/-- Half-open variant of the range-distinct invariant on `[lo, r)`. -/
private def IsBWTRangeDistinctHalfOpen (L : List α) (lo r : ℕ) (res : List (α × ℕ × ℕ)) : Prop :=
  (res.map Prod.fst).Nodup ∧
    ∀ a p q, (a, p, q) ∈ res ↔
      lo ≤ p ∧ p ≤ q ∧ q < r ∧ L[p]? = some a ∧ L[q]? = some a ∧
        ∀ j, lo ≤ j → j < r → L[j]? = some a → p ≤ j ∧ j ≤ q

private theorem bwtRangeDistinctAux_spec (L : List α) (lo hi : ℕ) :
    ∀ (k r : ℕ) (acc : List (α × ℕ × ℕ)), hi + 1 - r ≤ k → lo ≤ r →
      IsBWTRangeDistinctHalfOpen L lo r acc →
      IsBWTRangeDistinctHalfOpen L lo (max r (hi + 1)) (bwtRangeDistinctAux L r hi acc) := by
  intro k
  induction k with
  | zero =>
    intro r acc hk hlor hacc
    have hgt : ¬ r ≤ hi := by omega
    rw [bwtRangeDistinctAux, dite_eq_right hgt]
    have hmax : max r (hi + 1) = r := by omega
    rw [hmax]
    exact hacc
  | succ k ih =>
    intro r acc hk hlor hacc
    rw [bwtRangeDistinctAux]
    by_cases hle : r ≤ hi
    · rw [dite_eq_left hle]
      have hstep : IsBWTRangeDistinctHalfOpen L lo (r + 1)
          (match L[r]? with | some c => insertRangeTriple c r acc | none => acc) := by
        cases hLr : L[r]? with
        | none =>
          dsimp only
          refine ⟨hacc.1, fun a p q ↦ ?_⟩
          rw [hacc.2 a p q]
          constructor
          · rintro ⟨hp, hpq, hq, hLp, hLq, hall⟩
            refine ⟨hp, hpq, by omega, hLp, hLq, fun j hj1 hj2 hLj ↦ ?_⟩
            have hjne : j ≠ r := fun heq ↦ by rw [heq, hLr] at hLj; simp at hLj
            exact hall j hj1 (by omega) hLj
          · rintro ⟨hp, hpq, hq, hLp, hLq, hall⟩
            have hqne : q ≠ r := fun heq ↦ by rw [heq, hLr] at hLq; simp at hLq
            exact ⟨hp, hpq, by omega, hLp, hLq, fun j hj1 hj2 hLj ↦ hall j hj1 (by omega) hLj⟩
        | some c =>
          dsimp only
          refine ⟨nodup_insertRangeTriple_fst hacc.1, fun a p q ↦ ?_⟩
          rw [mem_insertRangeTriple_iff hacc.1]
          have hnot_in_acc : c ∉ acc.map Prod.fst ↔ ∀ j, lo ≤ j → j < r → L[j]? ≠ some c := by
            constructor
            · intro hnot j hj1 hj2 hLj
              let S_c := (Finset.Ico lo r).filter fun m ↦ L[m]? = some c
              have hne : S_c.Nonempty :=
                ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hj2⟩, hLj⟩⟩
              let p₀ := S_c.min' hne
              let q₀ := S_c.max' hne
              have hp₀ := Finset.mem_filter.mp (Finset.min'_mem S_c hne)
              have hq₀ := Finset.mem_filter.mp (Finset.max'_mem S_c hne)
              have hmem : (c, p₀, q₀) ∈ acc := (hacc.2 c p₀ q₀).mpr
                ⟨(Finset.mem_Ico.mp hp₀.1).1, Finset.min'_le _ _ (Finset.max'_mem S_c hne),
                 (Finset.mem_Ico.mp hq₀.1).2, hp₀.2, hq₀.2, fun m hm1 hm2 hLm ↦
                  ⟨Finset.min'_le _ _
                      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm1, hm2⟩, hLm⟩),
                   Finset.le_max' _ _
                      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm1, hm2⟩, hLm⟩)⟩⟩
              exact hnot (List.mem_map.mpr ⟨(c, p₀, q₀), hmem, rfl⟩)
            · intro hall hmem
              obtain ⟨⟨a', p₀, q₀⟩, hmem', rfl⟩ := List.mem_map.mp hmem
              have hs := (hacc.2 a' p₀ q₀).mp hmem'
              exact hall p₀ hs.1 (by omega) hs.2.2.2.1
          constructor
          · rintro (⟨hac, hmem⟩ | ⟨rfl, ⟨hnot, rfl, rfl⟩ | ⟨p₀, q₀, hmem, rfl, rfl⟩⟩)
            · have hs := (hacc.2 a p q).mp hmem
              refine ⟨hs.1, hs.2.1, by omega, hs.2.2.2.1, hs.2.2.2.2.1, fun j hj1 hj2 hLj ↦ ?_⟩
              have hjne : j ≠ r := fun heq ↦ by
                rw [heq, hLr] at hLj; exact hac (Option.some.inj hLj).symm
              exact hs.2.2.2.2.2 j hj1 (by omega) hLj
            · refine ⟨hlor, le_rfl, Nat.lt_succ_self q, hLr, hLr, fun j hj1 hj2 hLj ↦ ?_⟩
              have hlt : ¬ j < q := fun h ↦ hnot_in_acc.mp hnot j hj1 h hLj
              omega
            · have hs := (hacc.2 a p₀ q₀).mp hmem
              rw [Nat.min_eq_left (by omega : p₀ ≤ r), Nat.max_eq_right (by omega : q₀ ≤ r)]
              refine ⟨hs.1, by omega, Nat.lt_succ_self r, hs.2.2.2.1, hLr, fun j hj1 hj2 hLj ↦ ?_⟩
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj2) with hjlt | rfl
              · have := hs.2.2.2.2.2 j hj1 hjlt hLj
                exact ⟨this.1, by omega⟩
              · exact ⟨by omega, le_rfl⟩
          · rintro ⟨hp, hpq, hq, hLp, hLq, hall⟩
            by_cases hac : a = c
            · subst hac
              refine Or.inr ⟨rfl, ?_⟩
              by_cases hex : ∃ j, lo ≤ j ∧ j < r ∧ L[j]? = some a
              · right
                let S_a := (Finset.Ico lo r).filter fun m ↦ L[m]? = some a
                have hne : S_a.Nonempty := by
                  obtain ⟨j, h1, h2, h3⟩ := hex
                  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, h3⟩⟩
                let p₀ := S_a.min' hne
                let q₀ := S_a.max' hne
                have hp₀ := Finset.mem_filter.mp (Finset.min'_mem S_a hne)
                have hq₀ := Finset.mem_filter.mp (Finset.max'_mem S_a hne)
                have hp₀_lt : p₀ < r := (Finset.mem_Ico.mp hp₀.1).2
                have hq₀_lt : q₀ < r := (Finset.mem_Ico.mp hq₀.1).2
                have hmem : (a, p₀, q₀) ∈ acc := (hacc.2 a p₀ q₀).mpr
                  ⟨(Finset.mem_Ico.mp hp₀.1).1, Finset.min'_le _ _ (Finset.max'_mem S_a hne),
                   hq₀_lt, hp₀.2, hq₀.2, fun m hm1 hm2 hLm ↦
                    ⟨Finset.min'_le _ _
                        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm1, hm2⟩, hLm⟩),
                     Finset.le_max' _ _
                        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm1, hm2⟩, hLm⟩)⟩⟩
                have hp_le_p₀ : p ≤ p₀ :=
                  (hall p₀ (Finset.mem_Ico.mp hp₀.1).1 (by omega) hp₀.2).1
                have hp₀_le_p : p₀ ≤ p :=
                  Finset.min'_le _ _
                    (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp, by omega⟩, hLp⟩)
                have hq_eq : q = r :=
                  le_antisymm (Nat.le_of_lt_succ hq) (hall r hlor (Nat.lt_succ_self r) hLr).2
                refine ⟨p₀, q₀, hmem, ?_, ?_⟩
                · rw [Nat.min_eq_left (by omega)]; omega
                · rw [Nat.max_eq_right (by omega)]; exact hq_eq
              · left
                push Not at hex
                have hnot : a ∉ acc.map Prod.fst := hnot_in_acc.mpr hex
                have hp_eq : p = r := by
                  by_contra hne
                  exact hex p hp (by omega) hLp
                have hq_eq : q = r := by omega
                exact ⟨hnot, hp_eq, hq_eq⟩
            · refine Or.inl ⟨hac, (hacc.2 a p q).mpr ?_⟩
              have hqne : q ≠ r := fun heq ↦ by
                rw [heq, hLr] at hLq; exact hac (Option.some.inj hLq).symm
              exact ⟨hp, hpq, by omega, hLp, hLq, fun j hj1 hj2 hLj ↦ hall j hj1 (by omega) hLj⟩
      have hmax : max r (hi + 1) = max (r + 1) (hi + 1) := by omega
      rw [hmax]
      exact ih (r + 1) _ (by omega) (by omega) hstep
    · rw [dite_eq_right hle]
      have hmax : max r (hi + 1) = r := by omega
      rw [hmax]
      exact hacc

/-- Correctness of `bwtRangeDistinct` on any closed range `[lo, hi]`. -/
theorem isBWTRangeDistinctSpec_bwtRangeDistinct (L : List α) (lo hi : ℕ) :
    IsBWTRangeDistinctSpec L lo hi (bwtRangeDistinct L lo hi) := by
  have hinit : IsBWTRangeDistinctHalfOpen L lo lo [] :=
    ⟨by simp, fun _ p q ↦ ⟨by simp, fun ⟨h1, h2, h3, _⟩ ↦ by omega⟩⟩
  have hho := bwtRangeDistinctAux_spec L lo hi (hi + 1 - lo) lo [] le_rfl le_rfl hinit
  refine ⟨hho.1, fun a p q ↦ ?_⟩
  rw [bwtRangeDistinct, hho.2 a p q]
  rcases le_or_gt lo hi with hle | hgt
  · have hmax : max lo (hi + 1) = hi + 1 := by omega
    rw [hmax]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, hall⟩
      exact ⟨h1, h2, by omega, h4, h5, fun j hj1 hj2 hLj ↦ hall j hj1 (by omega) hLj⟩
    · rintro ⟨h1, h2, h3, h4, h5, hall⟩
      exact ⟨h1, h2, by omega, h4, h5, fun j hj1 hj2 hLj ↦ hall j hj1 (by omega) hLj⟩
  · have hmax : max lo (hi + 1) = lo := by omega
    rw [hmax]
    constructor
    · rintro ⟨h1, h2, h3, _⟩; omega
    · rintro ⟨h1, h2, h3, _⟩; omega

/-- On a marked string `T = $S#`, for any maximal repeat `w` with SA interval `[L_w, R_w]`, the
distinct characters returned by `bwtRangeDistinct (bwtLast T) L_w R_w` are precisely `lChar T w`. -/
theorem IsMarkedString.mem_bwtRangeDistinct_fst_iff_lChar
    (h : IsMarkedString S dollar hash T) {w : List α} (hw : IsMaximalRepeat T w)
    {L_w R_w : ℕ} (hrng : IsSARange T w L_w R_w) {a : α} :
    a ∈ (bwtRangeDistinct (bwtLast T) L_w R_w).map Prod.fst ↔ a ∈ lChar T w := by
  have hspec := isBWTRangeDistinctSpec_bwtRangeDistinct (bwtLast T) L_w R_w
  obtain ⟨hLR, hR, hrange⟩ := isSARange_iff.mp hrng
  have hsa := isSuffixArray_suffixArray T
  have hsalen := hsa.length_eq
  have hbwtlen := length_bwtLast T
  have hocc2 : 2 ≤ occ T w := h.two_le_occ_of_isMaximalRepeat hw
  constructor
  · intro ha
    obtain ⟨⟨a', p, q⟩, hmem, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hp1, hpq, hq2, hLp, _, _⟩ := (hspec.2 a' p q).mp hmem
    have hp_lt : p < T.length := by omega
    rw [List.getElem?_eq_getElem (by omega)] at hLp
    have hba := Option.some.inj hLp
    rcases eq_or_ne w [] with rfl | hne
    · rw [h.mem_lChar_nil]
      have hmem_bwt : a' ∈ bwtLast T := hba ▸ List.getElem_mem (by omega)
      exact (bwtLast_perm T).mem_iff.mp hmem_bwt
    · have hp_sa : p < (suffixArray T).length := by omega
      have hpre_w : w <+: T.drop ((suffixArray T)[p]'hp_sa) := (hrange p hp_sa).mpr ⟨hp1, by omega⟩
      have hstart : (suffixArray T)[p]'hp_sa ∈ startPositions T w :=
        mem_startPositions_iff.mpr ⟨(hsa.getElem_lt hp_sa).le, hpre_w⟩
      have hpos : 0 < (suffixArray T)[p]'hp_sa :=
        h.pos_of_mem_startPositions_of_two_le_occ hne hocc2 hstart
      rw [h.getElem_bwtLast_of_sa_pos hp_lt hpos] at hba
      rw [mem_lChar_iff]
      have hlt_pred : (suffixArray T)[p]'hp_sa - 1 < T.length := by
        have := hsa.getElem_lt hp_sa; omega
      refine isSubstr_iff_startPositions_nonempty.mpr
        ⟨(suffixArray T)[p]'hp_sa - 1, mem_startPositions_iff.mpr ⟨hlt_pred.le, ?_⟩⟩
      rw [List.drop_eq_getElem_cons hlt_pred, Nat.sub_add_cancel hpos, hba]
      exact List.cons_prefix_cons.mpr ⟨rfl, hpre_w⟩
  · intro ha
    have hex_r : ∃ r, L_w ≤ r ∧ r ≤ R_w ∧ (bwtLast T)[r]? = some a := by
      rcases eq_or_ne w [] with rfl | hne
      · have hnil := isSARange_nil h.ne_nil
        obtain ⟨rfl, rfl⟩ := isSARange_unique hrng hnil
        have haT : a ∈ T := h.mem_lChar_nil.mp ha
        have ha_bwt : a ∈ bwtLast T := (bwtLast_perm T).mem_iff.mpr haT
        obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp ha_bwt
        refine ⟨r, Nat.zero_le _, by omega, ?_⟩
        rw [List.getElem?_eq_getElem hr, hget]
      · rw [mem_lChar_iff] at ha
        obtain ⟨j, hj⟩ := isSubstr_iff_startPositions_nonempty.mp ha
        have hjlt : j < T.length := startPositions_lt_length_of_ne_nil hj (List.cons_ne_nil a w)
        have hjpre := (mem_startPositions_iff.mp hj).2
        rw [List.drop_eq_getElem_cons hjlt, List.cons_prefix_cons] at hjpre
        have hj1_lt : j + 1 < T.length := by
          have h1 : w <+: T.drop (j + 1) := hjpre.2
          have hlen := h1.length_le
          have hpos := List.length_pos_iff.mpr hne
          simp only [List.length_drop] at hlen
          omega
        obtain ⟨r, hr, hsar⟩ := hsa.exists_getElem_eq hj1_lt
        have hr_in : L_w ≤ r ∧ r ≤ R_w := (hrange r hr).mp (hsar ▸ hjpre.2)
        have hpos_sa : 0 < (suffixArray T)[r]'hr := by omega
        refine ⟨r, hr_in.1, hr_in.2, ?_⟩
        rw [List.getElem?_eq_getElem (by omega), h.getElem_bwtLast_of_sa_pos (by omega) hpos_sa]
        congr 1
        have hsub : (suffixArray T)[r]'hr - 1 = j := by omega
        simp only [hsub, hjpre.1]
    obtain ⟨r₀, hr1, hr2, hLr₀⟩ := hex_r
    let S_a := (Finset.Icc L_w R_w).filter fun j ↦ (bwtLast T)[j]? = some a
    have hne_Sa : S_a.Nonempty :=
      ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hr2⟩, hLr₀⟩⟩
    let p := S_a.min' hne_Sa
    let q := S_a.max' hne_Sa
    have hp := Finset.mem_filter.mp (Finset.min'_mem S_a hne_Sa)
    have hq := Finset.mem_filter.mp (Finset.max'_mem S_a hne_Sa)
    have hmem : (a, p, q) ∈ bwtRangeDistinct (bwtLast T) L_w R_w := (hspec.2 a p q).mpr
      ⟨(Finset.mem_Icc.mp hp.1).1, Finset.min'_le _ _ (Finset.max'_mem S_a hne_Sa),
       (Finset.mem_Icc.mp hq.1).2, hp.2, hq.2, fun j hj1 hj2 hLj ↦
        ⟨Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj2⟩, hLj⟩),
         Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj2⟩, hLj⟩)⟩⟩
    exact List.mem_map.mpr ⟨(a, p, q), hmem, rfl⟩

/-- The number of triples returned by `bwtRangeDistinct (bwtLast T) L_w R_w` for `w ∈ MRep(T)` is
exactly `|LChar_T(w)|`. -/
theorem IsMarkedString.length_bwtRangeDistinct_eq_card_lChar
    (h : IsMarkedString S dollar hash T) {w : List α} (hw : IsMaximalRepeat T w)
    {L_w R_w : ℕ} (hrng : IsSARange T w L_w R_w) :
    (bwtRangeDistinct (bwtLast T) L_w R_w).length = (lChar T w).card := by
  have hspec := isBWTRangeDistinctSpec_bwtRangeDistinct (bwtLast T) L_w R_w
  set res := bwtRangeDistinct (bwtLast T) L_w R_w
  have htoFinset : (res.map Prod.fst).toFinset = lChar T w := by
    ext a
    rw [List.mem_toFinset]
    exact h.mem_bwtRangeDistinct_fst_iff_lChar hw hrng
  rw [← htoFinset, List.toFinset_card_of_nodup hspec.1, List.length_map]

/-- LF-mapping of a BWT range-distinct triple `(a, p_a, q_a)` produces the exact suffix-array
interval `range(a :: w) = [LF(p_a), LF(q_a)]` (Section 4.1). -/
theorem IsMarkedString.isSARange_cons_of_lfMap
    (h : IsMarkedString S dollar hash T) {w : List α} (hw : IsMaximalRepeat T w)
    {L_w R_w : ℕ} (hrng : IsSARange T w L_w R_w) {a : α} {p_a q_a : ℕ}
    (htriple : (a, p_a, q_a) ∈ bwtRangeDistinct (bwtLast T) L_w R_w) :
    IsSARange T (a :: w) (lfMap (bwtLast T) p_a) (lfMap (bwtLast T) q_a) := by
  have hspec := isBWTRangeDistinctSpec_bwtRangeDistinct (bwtLast T) L_w R_w
  obtain ⟨hp1, hpq, hq2, hLp, hLq, hall⟩ := (hspec.2 a p_a q_a).mp htriple
  obtain ⟨hLR, hR, hrange⟩ := isSARange_iff.mp hrng
  have hsa := isSuffixArray_suffixArray T
  have hsalen := hsa.length_eq
  have hbwtlen := length_bwtLast T
  have hocc2 : 2 ≤ occ T w := h.two_le_occ_of_isMaximalRepeat hw
  have hp_lt : p_a < T.length := by omega
  have hq_lt : q_a < T.length := by omega
  have hlf_le : lfMap (bwtLast T) p_a ≤ lfMap (bwtLast T) q_a :=
    lfMap_mono_of_getElem_eq hpq hLp hLq
  have hlf_q_lt : lfMap (bwtLast T) q_a < T.length := h.lfMap_lt hq_lt
  by_cases hwh : w = [] ∧ a = hash
  · rcases hwh with ⟨rfl, rfl⟩
    have hnil := isSARange_nil h.ne_nil
    obtain ⟨rfl, rfl⟩ := isSARange_unique hrng hnil
    have hp_sa0 : (suffixArray T)[p_a]'(by omega) = 0 := by
      by_contra hne0
      have hpos : 0 < (suffixArray T)[p_a]'(by omega) := by omega
      have hget := h.getElem_bwtLast_of_sa_pos hp_lt hpos
      rw [List.getElem?_eq_getElem (by omega)] at hLp
      have hheq := (Option.some.inj hLp).symm.trans hget
      have hlt_pred : (suffixArray T)[p_a]'(by omega) - 1 < T.length - 1 := by
        have := hsa.getElem_lt (r := p_a) (by omega); omega
      exact h.getElem_ne_hash_of_lt_last hlt_pred hheq.symm
    have hq_sa0 : (suffixArray T)[q_a]'(by omega) = 0 := by
      by_contra hne0
      have hpos : 0 < (suffixArray T)[q_a]'(by omega) := by omega
      have hget := h.getElem_bwtLast_of_sa_pos hq_lt hpos
      rw [List.getElem?_eq_getElem (by omega)] at hLq
      have hheq := (Option.some.inj hLq).symm.trans hget
      have hlt_pred : (suffixArray T)[q_a]'(by omega) - 1 < T.length - 1 := by
        have := hsa.getElem_lt (r := q_a) (by omega); omega
      exact h.getElem_ne_hash_of_lt_last hlt_pred hheq.symm
    have hpq_eq : p_a = q_a :=
      (hsa.getElem_eq_getElem_iff (by omega) (by omega)).mp (hp_sa0.trans hq_sa0.symm)
    subst hpq_eq
    have hlf_sa : (suffixArray T)[lfMap (bwtLast T) p_a]'(by omega) = T.length - 1 := by
      rw [h.getElem_suffixArray_lfMap hp_lt, hp_sa0, Nat.zero_add,
        Nat.mod_eq_of_lt (by have := h.two_le_length; omega)]
    rw [isSARange_iff]
    refine ⟨le_rfl, hlf_q_lt, fun r hr ↦ ?_⟩
    constructor
    · intro hpre
      have hr_lt : (suffixArray T)[r]'hr < T.length := hsa.getElem_lt hr
      rw [List.drop_eq_getElem_cons hr_lt, List.cons_prefix_cons] at hpre
      have hsa_last : (suffixArray T)[r]'hr = T.length - 1 := by
        by_contra hne_last
        exact h.getElem_ne_hash_of_lt_last (by omega) hpre.1.symm
      have hr_eq : r = lfMap (bwtLast T) p_a :=
        (hsa.getElem_eq_getElem_iff hr (by omega)).mp (hsa_last.trans hlf_sa.symm)
      omega
    · rintro ⟨h1, h2⟩
      have hr_eq : r = lfMap (bwtLast T) p_a := by omega
      subst hr_eq
      rw [hlf_sa, List.drop_eq_getElem_cons (by have := h.two_le_length; omega), h.getElem_last]
      exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩
  · have hsa_pos_of_mem : ∀ r (_hr1 : L_w ≤ r) (_hr2 : r ≤ R_w), (bwtLast T)[r]? = some a →
        0 < (suffixArray T)[r]'(by omega) := by
      intro r hr1 hr2 hLr
      rcases eq_or_ne w [] with rfl | hne
      · by_contra h0
        have h0' : (suffixArray T)[r]'(by omega) = 0 := by omega
        have hget := h.getElem_bwtLast_of_sa_zero (by omega) h0'
        rw [List.getElem?_eq_getElem (by omega)] at hLr
        exact hwh ⟨rfl, (Option.some.inj hLr).symm.trans hget⟩
      · have hr_sa : r < (suffixArray T).length := by omega
        have hpre_w : w <+: T.drop ((suffixArray T)[r]'hr_sa) := (hrange r hr_sa).mpr ⟨hr1, hr2⟩
        exact h.pos_of_mem_startPositions_of_two_le_occ hne hocc2
          (mem_startPositions_iff.mpr ⟨(hsa.getElem_lt hr_sa).le, hpre_w⟩)
    have hpre_of_lf : ∀ r (_hr1 : L_w ≤ r) (_hr2 : r ≤ R_w), (bwtLast T)[r]? = some a →
        a :: w <+: T.drop ((suffixArray T)[lfMap (bwtLast T) r]'(by
          rw [hsalen]; exact h.lfMap_lt (by omega))) := by
      intro r hr1 hr2 hLr
      have hpos := hsa_pos_of_mem r hr1 hr2 hLr
      have hget := h.getElem_bwtLast_of_sa_pos (by omega) hpos
      rw [List.getElem?_eq_getElem (by omega)] at hLr
      have ha_eq : T[(suffixArray T)[r]'(by omega) - 1]'(by
          have := hsa.getElem_lt (r := r) (by omega); omega) = a :=
        hget.symm.trans (Option.some.inj hLr)
      have hlf_sa : (suffixArray T)[lfMap (bwtLast T) r]'(by
          rw [hsalen]; exact h.lfMap_lt (by omega)) = (suffixArray T)[r]'(by omega) - 1 := by
        rw [h.getElem_suffixArray_lfMap (by omega)]
        have hlt := hsa.getElem_lt (r := r) (by omega)
        have hadd : (suffixArray T)[r]'(by omega) + T.length - 1 =
            ((suffixArray T)[r]'(by omega) - 1) + T.length := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hlf_sa, List.drop_eq_getElem_cons (by have := hsa.getElem_lt (r := r) (by omega); omega),
        Nat.sub_add_cancel hpos, ha_eq]
      exact List.cons_prefix_cons.mpr ⟨rfl, (hrange r (by omega)).mpr ⟨hr1, hr2⟩⟩
    have hpre_lo := hpre_of_lf p_a hp1 (by omega) hLp
    have hpre_hi := hpre_of_lf q_a (by omega) hq2 hLq
    rw [isSARange_iff]
    refine ⟨hlf_le, hlf_q_lt, fun r' hr' ↦ ?_⟩
    constructor
    · intro hpre
      have hr'_lt : (suffixArray T)[r']'hr' < T.length := hsa.getElem_lt hr'
      rw [List.drop_eq_getElem_cons hr'_lt, List.cons_prefix_cons] at hpre
      have hsucc_lt : (suffixArray T)[r']'hr' + 1 < T.length := by
        rcases eq_or_ne w [] with rfl | hne
        · have ha_ne_hash : a ≠ hash := fun heq ↦ hwh ⟨rfl, heq⟩
          by_contra hge
          have hlast : (suffixArray T)[r']'hr' = T.length - 1 := by omega
          have hget : T[(suffixArray T)[r']'hr']'hr'_lt = hash := by
            simp only [hlast, h.getElem_last]
          exact ha_ne_hash (hpre.1.trans hget)
        · have hlen := hpre.2.length_le
          have hpos := List.length_pos_iff.mpr hne
          simp only [List.length_drop] at hlen
          omega
      obtain ⟨r, hr, hsar⟩ := hsa.exists_getElem_eq hsucc_lt
      have hr_in : L_w ≤ r ∧ r ≤ R_w := (hrange r hr).mp (hsar ▸ hpre.2)
      have hpos_r : 0 < (suffixArray T)[r]'hr := by omega
      have hLr : (bwtLast T)[r]? = some a := by
        rw [List.getElem?_eq_getElem (by omega), h.getElem_bwtLast_of_sa_pos (by omega) hpos_r]
        congr 1
        have hsub : (suffixArray T)[r]'hr - 1 = (suffixArray T)[r']'hr' := by omega
        simp only [hsub, hpre.1.symm]
      have hpq_r := hall r hr_in.1 hr_in.2 hLr
      have hlf_r : lfMap (bwtLast T) r = r' := by
        have hsa_lf := h.getElem_suffixArray_lfMap (r := r) (by omega)
        have hlt := hsa.getElem_lt hr
        have hadd : (suffixArray T)[r]'hr + T.length - 1 =
            ((suffixArray T)[r]'hr - 1) + T.length := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hsa_lf
        have heq_sa : (suffixArray T)[lfMap (bwtLast T) r]'(by
            rw [hsalen]; exact h.lfMap_lt (by omega)) = (suffixArray T)[r']'hr' := by
          omega
        exact (hsa.getElem_eq_getElem_iff (by rw [hsalen]; exact h.lfMap_lt (by omega)) hr').mp
          heq_sa
      rw [← hlf_r]
      exact ⟨lfMap_mono_of_getElem_eq hpq_r.1 hLp hLr,
        lfMap_mono_of_getElem_eq hpq_r.2 hLr hLq⟩
    · rintro ⟨h1, h2⟩
      have hle1 : T.drop ((suffixArray T)[lfMap (bwtLast T) p_a]'(by
          rw [hsalen]; exact h.lfMap_lt hp_lt)) ≤ T.drop ((suffixArray T)[r']'hr') := by
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact le_rfl
        · exact (hsa.drop_lt_drop hlt hr').le
      have hle2 : T.drop ((suffixArray T)[r']'hr') ≤
          T.drop ((suffixArray T)[lfMap (bwtLast T) q_a]'(by
            rw [hsalen]; exact h.lfMap_lt hq_lt)) := by
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact le_rfl
        · exact (hsa.drop_lt_drop hlt (by omega)).le
      exact List.IsPrefix.of_prefix_of_le_of_le hpre_lo hpre_hi hle1 hle2

end SuffixBWTBridge

end Papers.arxiv_2607_01636
