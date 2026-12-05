module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Olivares, Gonzalo Navarro,
   "Practical Linear-Time Computation of Smallest Suffixient Sets", arXiv:2606.31034,
   https://arxiv.org/abs/2606.31034. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31034.LastCandidate
import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate

/-!
# Smallest Suffixient Set Characterization via Suffix Arrays and BWT

This module proves unconditionally (under standard Lean axioms) the foundational suffixient-set
characterization of Cenzato et al. (`[CenzatoOP24]`, `[TOCSpaper]`, `[Depuydt24]`) used in
Section 3 of Francisco Olivares and Gonzalo Navarro, *Practical Linear-Time Computation of
Smallest Suffixient Sets* (`arXiv:2606.31034`).

## Main results

- `Papers.arxiv_2606_31034.getElem_bwtR_eq_getElem_textPos`: for any sentinel-terminated text
  `T`, `\mathrm{BWT}_r[r] = T[\mathrm{text}(r) - 1]`.
- `Papers.arxiv_2606_31034.le_lcpLen_iff_forall_lcpArray`: range-minimum characterization of
  longest common prefixes in a suffix array.
- `Papers.arxiv_2606_31034.rightmostBoxMaxSet_isSmallestSuffixientSet`: for any
  sentinel-terminated text `T` of length `≥ 2`, the Equation (1) set `rightmostBoxMaxSet T` is a
  smallest suffixient set for `T`.
- `Papers.arxiv_2606_31034.lastCandidateSet_isSmallestSuffixientSet`: combining with
  Proposition 1, `lastCandidateSet T` is a smallest suffixient set for `T`.
-/

public section

namespace Papers.arxiv_2606_31034

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.Lean.BurrowsWheeler

/-! ## Bridge between suffix array and BWT for sentinel-terminated strings -/

private theorem list_lt_of_first_diff {α : Type*} [LinearOrder α] {u v : List α} {k : ℕ}
    (hu : k < u.length) (hv : k < v.length) (htake : u.take k = v.take k)
    (hlt : u[k]'hu < v[k]'hv) : u < v := by
  induction k generalizing u v with
  | zero =>
    cases u with
    | nil => simp at hu
    | cons a u' =>
      cases v with
      | nil => simp at hv
      | cons b v' =>
        simp only [List.getElem_cons_zero] at hlt
        exact List.Lex.rel hlt
  | succ k ih =>
    cases u with
    | nil => simp at hu
    | cons a u' =>
      cases v with
      | nil => simp at hv
      | cons b v' =>
        simp only [List.take_succ_cons, List.cons.injEq] at htake
        obtain ⟨rfl, htake'⟩ := htake
        simp only [List.length_cons, List.getElem_cons_succ] at hu hv hlt
        exact List.Lex.cons (ih (by omega) (by omega) htake' hlt)

private theorem getElem_rotate_lt_sub {α : Type*} (w : List α) {p k : ℕ}
    (hp : p < w.length) (hk : k < w.length - p) :
    (w.rotate p)[k]'(by rw [List.length_rotate]; omega) = w[p + k]'(by omega) := by
  have h1 : (w.rotate p)[k]'(by rw [List.length_rotate]; omega) =
      w[(k + p) % w.length]'(Nat.mod_lt _ (by omega)) :=
    List.getElem_rotate (l := w) (n := p) (k := k) (h := by rw [List.length_rotate]; omega)
  rw [h1]
  congr 1
  rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]

private theorem take_rotate_eq_take_drop {α : Type*} (w : List α) {p k : ℕ}
    (hp : p < w.length) (hk : k ≤ w.length - p) :
    (w.rotate p).take k = (w.drop p).take k := by
  apply List.ext_getElem
  · simp [List.length_rotate, List.length_drop, Nat.min_eq_left (show k ≤ w.length by omega),
      Nat.min_eq_left hk]
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    have hik : i < w.length - p := by
      simp only [List.length_take, List.length_rotate] at h1
      omega
    exact getElem_rotate_lt_sub w hp hik

/-- For a sentinel-terminated word `w`, lexicographic order on cyclic rotations coincides with
lexicographic order on suffixes. -/
theorem rotate_lt_rotate_iff_drop_lt_drop {α : Type*} [LinearOrder α] {w : List α}
    (hw : SentinelTerminated w) {p q : ℕ} (hp : p < w.length) (hq : q < w.length) :
    w.rotate p < w.rotate q ↔ w.drop p < w.drop q := by
  rcases eq_or_ne p q with rfl | hpq
  · simp
  let m := min (w.length - p) (w.length - q)
  have hm_pos : 0 < m := by omega
  let L := List.lcpLen (w.drop p) (w.drop q)
  have hL_lt : L < m := by
    by_contra hge
    push Not at hge
    have htake : (w.drop p).take m = (w.drop q).take m :=
      (List.le_lcpLen_iff.mp hge).2.2
    have hidx := congrArg (fun l => l[m - 1]?) htake
    rw [List.getElem?_eq_getElem (by simp; omega),
      List.getElem?_eq_getElem (by simp; omega)] at hidx
    have hval := Option.some.inj hidx
    simp only [List.getElem_take, List.getElem_drop] at hval
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · have hqm : q + (m - 1) = w.length - 1 := by omega
      have hpm : p + (m - 1) < w.length - 1 := by omega
      have hlt_sent := hw.sentinel_lt (p + (m - 1)) hpm
      have hval' : w[p + (m - 1)]'(by omega) = w[w.length - 1]'(by omega) := by
        simpa [hqm] using hval
      exact absurd hval' (ne_of_gt hlt_sent)
    · have hpm : p + (m - 1) = w.length - 1 := by omega
      have hqm : q + (m - 1) < w.length - 1 := by omega
      have hlt_sent := hw.sentinel_lt (q + (m - 1)) hqm
      have hval' : w[w.length - 1]'(by omega) = w[q + (m - 1)]'(by omega) := by
        simpa [hpm] using hval
      exact absurd hval' (ne_of_lt hlt_sent)
  have hL_drop : (w.drop p).take L = (w.drop q).take L :=
    (List.le_lcpLen_iff.mp (le_refl L)).2.2
  have hL_rot : (w.rotate p).take L = (w.rotate q).take L := by
    rw [take_rotate_eq_take_drop w hp (by omega), hL_drop,
      ← take_rotate_eq_take_drop w hq (by omega)]
  have hne_char : (w.drop p)[L]'(by simp; omega) ≠ (w.drop q)[L]'(by simp; omega) := by
    intro heq
    have htake_succ : (w.drop p).take (L + 1) = (w.drop q).take (L + 1) := by
      rw [List.take_add_one, List.take_add_one, hL_drop,
        List.getElem?_eq_getElem (by simp; omega),
        List.getElem?_eq_getElem (by simp; omega), heq]
    have hle_succ : L + 1 ≤ L := List.le_lcpLen_iff.mpr ⟨by simp; omega, by simp; omega, htake_succ⟩
    omega
  have hrot_p : (w.rotate p)[L]'(by rw [List.length_rotate]; omega) =
      (w.drop p)[L]'(by simp; omega) := by
    rw [getElem_rotate_lt_sub w hp (by omega), List.getElem_drop]
  have hrot_q : (w.rotate q)[L]'(by rw [List.length_rotate]; omega) =
      (w.drop q)[L]'(by simp; omega) := by
    rw [getElem_rotate_lt_sub w hq (by omega), List.getElem_drop]
  rcases lt_or_gt_of_ne hne_char with hlt | hgt
  · have hd : w.drop p < w.drop q := list_lt_of_first_diff (by simp; omega) (by simp; omega)
      hL_drop hlt
    have hr : w.rotate p < w.rotate q := list_lt_of_first_diff
      (by rw [List.length_rotate]; omega) (by rw [List.length_rotate]; omega)
      hL_rot (by rwa [hrot_p, hrot_q])
    exact iff_of_true hr hd
  · have hd : w.drop q < w.drop p := list_lt_of_first_diff (by simp; omega) (by simp; omega)
      hL_drop.symm hgt
    have hr : w.rotate q < w.rotate p := list_lt_of_first_diff
      (by rw [List.length_rotate]; omega) (by rw [List.length_rotate]; omega)
      hL_rot.symm (by rwa [hrot_p, hrot_q])
    exact iff_of_false (not_lt.mpr hr.le) (not_lt.mpr hd.le)

private theorem cyclicPermutations_eq_map_rotate {α : Type*} {w : List α} (hw : w ≠ []) :
    w.cyclicPermutations = (List.range w.length).map (w.rotate ·) := by
  apply List.ext_getElem
  · rw [List.length_cyclicPermutations_of_ne_nil w hw, List.length_map, List.length_range]
  · intro i h1 h2
    rw [List.getElem_cyclicPermutations, List.getElem_map, List.getElem_range]

/-- For a sentinel-terminated word `w`, the Burrows–Wheeler matrix is obtained by rotating `w`
according to `suffixArray w`. -/
theorem bwtMatrix_eq_map_rotate_suffixArray {α : Type*} [LinearOrder α] {w : List α}
    (hw : SentinelTerminated w) :
    bwtMatrix w = (suffixArray w).map (w.rotate ·) := by
  have hsa := isSuffixArray_suffixArray w
  have hperm : (bwtMatrix w).Perm ((suffixArray w).map (w.rotate ·)) := by
    refine (bwtMatrix_perm w).trans ?_
    rw [cyclicPermutations_eq_map_rotate hw.nonempty]
    exact hsa.perm.symm.map (w.rotate ·)
  have hsorted : ((suffixArray w).map (w.rotate ·)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    have hlt := (rotate_lt_rotate_iff_drop_lt_drop hw (hsa.getElem_lt hi) (hsa.getElem_lt hj)).mpr
      (hsa.drop_lt_drop hij hj)
    exact hlt.le
  exact List.Perm.eq_of_pairwise' (pairwise_bwtMatrix w) hsorted hperm

/-- For a sentinel-terminated word `w`, the `r`-th entry of `bwtLast w` is the symbol immediately
preceding suffix `suffixArray w [r]` (wrapping to `w[w.length - 1]` when `suffixArray w [r] = 0`).
-/
theorem getElem_bwtLast_eq_prev {α : Type*} [LinearOrder α] {w : List α}
    (hw : SentinelTerminated w) {r : ℕ} (hr : r < w.length) :
    (bwtLast w)[r]'(by rwa [length_bwtLast]) =
      let p := (suffixArray w)[r]'(by rw [(isSuffixArray_suffixArray w).length_eq]; exact hr)
      w[(p + w.length - 1) % w.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hw.nonempty)) := by
  have hsa := isSuffixArray_suffixArray w
  have hr_sa : r < (suffixArray w).length := by rwa [hsa.length_eq]
  have hp : (suffixArray w)[r]'hr_sa < w.length := hsa.getElem_lt hr_sa
  have h1 := getElem?_bwtLast w r
  rw [bwtMatrix_eq_map_rotate_suffixArray hw,
    List.getElem?_eq_getElem (by rwa [length_bwtLast]),
    List.getElem?_eq_getElem (by rw [List.length_map]; exact hr_sa),
    List.getElem_map, Option.bind_some, List.getLast?_eq_getElem?, List.length_rotate,
    List.getElem?_rotate (Nat.sub_lt (List.length_pos_iff.mpr hw.nonempty) Nat.zero_lt_one),
    List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.mpr hw.nonempty))] at h1
  have hval := Option.some.inj h1
  rw [hval]
  congr 1
  have : w.length - 1 + (suffixArray w)[r]'hr_sa = (suffixArray w)[r]'hr_sa + w.length - 1 := by
    omega
  rw [this]

/-- Fundamental identity (`main.tex`, Section 2): for every sentinel-terminated text `T` and rank
`r < T.length`, `\mathrm{BWT}_r[r] = T[\mathrm{text}(r) - 1]`. -/
theorem getElem_bwtR_eq_getElem_textPos {α : Type*} [LinearOrder α] {T : List α}
    (hT : SentinelTerminated T) {r : ℕ} (hr : r < T.length) :
    (bwtR T)[r]'(by rwa [length_bwtR]) =
      T[textPos T r - 1]'(by have := textPos_bounds T hr; omega) := by
  have hrev := hT.revText
  have hsa := isSuffixArray_suffixArray (revText T)
  have hr_rev : r < (revText T).length := by rwa [length_revText]
  have hr_sa : r < (saR T).length := by rwa [length_saR]
  have hp_lt : (saR T)[r]'hr_sa < T.length := by
    simpa only [length_revText] using hsa.getElem_lt hr_sa
  have hget_sa : (saR T)[r]! = (saR T)[r]'hr_sa := getElem!_pos (saR T) r hr_sa
  have hbwt := getElem_bwtLast_eq_prev hrev hr_rev
  change (bwtR T)[r]'(by rwa [length_bwtR]) = _ at hbwt
  rw [hbwt]
  dsimp only
  simp only [length_revText]
  rcases Nat.eq_zero_or_pos ((saR T)[r]'hr_sa) with hp0 | hp_pos
  · have hmod : (0 + T.length - 1) % T.length = T.length - 1 := by
      rw [Nat.zero_add]
      exact Nat.mod_eq_of_lt (show T.length - 1 < T.length by omega)
    have htp : textPos T r - 1 = T.length - 1 := by
      rw [textPos_eq_sub, hget_sa, hp0]
      omega
    simp only [hp0, hmod]
    rw [getElem_revText_last hT.nonempty]
    congr 1
    exact htp.symm
  · have hmod : ((saR T)[r]'hr_sa + T.length - 1) % T.length = (saR T)[r]'hr_sa - 1 := by
      have hrewrite : (saR T)[r]'hr_sa + T.length - 1 = ((saR T)[r]'hr_sa - 1) + T.length := by
        omega
      rw [hrewrite, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hlt_prev : (saR T)[r]'hr_sa - 1 < T.length - 1 := by omega
    have hidx_eq : T.length - 2 - ((saR T)[r]'hr_sa - 1) = textPos T r - 1 := by
      rw [textPos_eq_sub, hget_sa]
      omega
    simp only [hmod]
    rw [getElem_revText_of_lt T hlt_prev]
    congr 1

/-! ## Prefix-of-text / suffix-of-reversed-text correspondence -/

private theorem drop_revText_eq {α : Type*} {T : List α} (hT : T ≠ []) {x : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ T.length) :
    (revText T).drop (T.length - x) =
      (T.take (x - 1)).reverse ++ [T[T.length - 1]'(by
        exact Nat.sub_lt (List.length_pos_iff.mpr hT) Nat.zero_lt_one)] := by
  induction T using List.reverseRecOn with
  | nil => exact (hT rfl).elim
  | append_singleton u s _ =>
    simp only [List.length_append, List.length_singleton] at hx2 ⊢
    rw [revText_append_singleton, List.drop_append_of_le_length (by simp; omega)]
    have hlast : (u ++ [s])[u.length + 1 - 1]'(by simp) = s := by simp
    rw [hlast]
    congr 1
    have htake : (u ++ [s]).take (x - 1) = u.take (x - 1) :=
      List.take_append_of_le_length (by omega)
    rw [htake]
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_drop, List.getElem_reverse, List.getElem_take]
      congr 1
      simp only [List.length_reverse, List.length_take] at h2 ⊢
      omega

private theorem suffix_take_iff_prefix_drop_revText {α : Type*} [LinearOrder α] {T : List α}
    (hT : SentinelTerminated T) {u : List α}
    (hno_sent : T[T.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hT.nonempty) Nat.zero_lt_one)
      ∉ u)
    (c : α) {r : ℕ} (hr : r < T.length) :
    (u ++ [c]) <:+ T.take (textPos T r) ↔
      (bwtR T)[r]'(by rwa [length_bwtR]) = c ∧
        u.reverse <+: (revText T).drop ((saR T)[r]'(by rwa [length_saR])) := by
  have htp := textPos_bounds T hr
  have hr_sa : r < (saR T).length := by rwa [length_saR]
  have hget_sa : (saR T)[r]! = (saR T)[r]'hr_sa := getElem!_pos (saR T) r hr_sa
  have hsub : T.length - textPos T r = (saR T)[r]'hr_sa := by
    have hlt : (saR T)[r]'hr_sa < T.length := by
      simpa only [length_revText] using (isSuffixArray_suffixArray (revText T)).getElem_lt hr_sa
    rw [textPos_eq_sub, hget_sa]
    omega
  have htake_split : T.take (textPos T r) =
      T.take (textPos T r - 1) ++ [T[textPos T r - 1]'(by omega)] := by
    have h1 : textPos T r = (textPos T r - 1) + 1 := by omega
    conv_lhs => rw [h1]
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
  have hdrop : (revText T).drop ((saR T)[r]'hr_sa) =
      (T.take (textPos T r - 1)).reverse ++
        [T[T.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hT.nonempty) Nat.zero_lt_one)] := by
    rw [← hsub]
    exact drop_revText_eq hT.nonempty htp.1 htp.2
  rw [htake_split, hdrop, getElem_bwtR_eq_getElem_textPos hT hr]
  have hsuf_iff : (u ++ [c]) <:+ (T.take (textPos T r - 1) ++ [T[textPos T r - 1]'(by omega)]) ↔
      T[textPos T r - 1]'(by omega) = c ∧ u <:+ T.take (textPos T r - 1) := by
    constructor
    · rintro ⟨p, hp⟩
      rw [← List.append_assoc] at hp
      obtain ⟨hpref, hlast⟩ := List.append_inj' hp rfl
      exact ⟨(List.singleton_inj.mp hlast).symm, ⟨p, hpref⟩⟩
    · rintro ⟨hc, p, hp⟩
      exact ⟨p, by rw [← List.append_assoc, hp, hc]⟩
  rw [hsuf_iff]
  apply and_congr_right
  intro _
  rw [← List.reverse_prefix]
  constructor
  · intro hpref
    exact hpref.trans (List.prefix_append _ _)
  · intro hpref
    rw [List.prefix_iff_eq_take] at hpref ⊢
    have hlen_le : u.reverse.length ≤ (T.take (textPos T r - 1)).reverse.length := by
      by_contra hgt
      push Not at hgt
      have hlen_all := List.IsPrefix.length_le (List.prefix_iff_eq_take.mpr hpref)
      simp only [List.length_append, List.length_singleton] at hlen_all
      have heq_len : u.reverse.length = (T.take (textPos T r - 1)).reverse.length + 1 := by omega
      have hfull : u.reverse =
          (T.take (textPos T r - 1)).reverse ++
            [T[T.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hT.nonempty)
              Nat.zero_lt_one)] := by
        rw [hpref, List.take_of_length_le (by
          simp only [List.length_append, List.length_singleton]
          omega)]
      have hmem : T[T.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hT.nonempty)
          Nat.zero_lt_one) ∈ u.reverse := by
        rw [hfull]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      exact hno_sent (List.mem_reverse.mp hmem)
    simpa only [List.take_append_of_le_length hlen_le] using hpref

/-! ## Suffix-array LCP range-minimum property -/

/-- **LCP range-minimum lemma**: in a suffix array `sa` of `w`, two suffixes at ranks `i < j`
share a prefix of length `k` if and only if every intermediate entry `(lcpArray w sa)[t]` for
`i < t ≤ j` is at least `k`. -/
theorem le_lcpLen_iff_forall_lcpArray {α : Type*} [LinearOrder α] {w : List α} {sa : List ℕ}
    (hsa : IsSuffixArray w sa) {i j k : ℕ} (hij : i < j) (hj : j < sa.length) :
    k ≤ List.lcpLen (w.drop (sa[i]'(Nat.lt_trans hij hj))) (w.drop (sa[j]'hj)) ↔
      ∀ t (ht : t < sa.length), i < t → t ≤ j →
        k ≤ (lcpArray w sa)[t]'(by rwa [length_lcpArray]) := by
  constructor
  · intro hk t ht hit htj
    rw [getElem_lcpArray_of_pos w sa (by rwa [length_lcpArray]) (by omega)]
    have hle1 : w.drop (sa[i]'(Nat.lt_trans hij hj)) ≤ w.drop (sa[t - 1]'(by omega)) := by
      rcases eq_or_lt_of_le (show i ≤ t - 1 by omega) with heq | hlt
      · simp [heq]
      · exact (hsa.drop_lt_drop hlt (by omega)).le
    have hle2 : w.drop (sa[t - 1]'(by omega)) ≤ w.drop (sa[t]'ht) :=
      (hsa.drop_lt_drop (by omega) ht).le
    have hle3 : w.drop (sa[t]'ht) ≤ w.drop (sa[j]'hj) := by
      rcases eq_or_lt_of_le htj with rfl | hlt
      · exact le_rfl
      · exact (hsa.drop_lt_drop hlt hj).le
    have hm1 := List.lcpLen_le_lcpLen_of_le_of_le_right hle1 (le_trans hle2 hle3)
    have hm2 := List.lcpLen_le_lcpLen_of_le_of_le_left hle2 hle3
    exact le_trans hk (le_trans hm1 hm2)
  · intro hall
    obtain ⟨d, hd⟩ : ∃ d, j = i + 1 + d := ⟨j - (i + 1), by omega⟩
    induction d generalizing j with
    | zero =>
      subst hd
      have h := hall (i + 1) hj (by omega) le_rfl
      rw [getElem_lcpArray_of_pos w sa (by rwa [length_lcpArray]) (by omega)] at h
      simpa only [Nat.add_sub_cancel] using h
    | succ d ih =>
      have hj' : i + 1 + d < sa.length := by omega
      have hprev := ih (j := i + 1 + d) (by omega) hj'
        (fun t ht hit htj => hall t ht hit (by omega)) rfl
      have hstep := hall j hj (by omega) le_rfl
      rw [getElem_lcpArray_of_pos w sa (by rwa [length_lcpArray]) (by omega)] at hstep
      have hjm1 : j - 1 = i + 1 + d := by omega
      simp only [hjm1] at hstep
      obtain ⟨h1, h2, htake1⟩ := List.le_lcpLen_iff.mp hprev
      obtain ⟨_, h3, htake2⟩ := List.le_lcpLen_iff.mp hstep
      exact List.le_lcpLen_iff.mpr ⟨h1, h3, htake1.trans htake2⟩

/-! ## Suffix intervals and LCP box correspondence -/

/-- The suffix-array interval `I(u)` of all `0`-based ranks `i < |T|` whose reversed suffix in
`\overline{T}` has `u.reverse` as a prefix. -/
def suffixInterval {α : Type*} [LinearOrder α] (T u : List α) : Finset ℕ :=
  (Finset.range T.length).filter (fun i =>
    decide (u.reverse <+: (revText T).drop (saR T)[i]!))

private theorem mem_suffixInterval_iff {α : Type*} [LinearOrder α] (T u : List α) (i : ℕ) :
    i ∈ suffixInterval T u ↔
      ∃ hi : i < T.length, u.reverse <+: (revText T).drop ((saR T)[i]'(by rwa [length_saR])) := by
  simp only [suffixInterval, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hpref⟩
    refine ⟨hi, ?_⟩
    rwa [getElem!_pos (saR T) i (by rwa [length_saR])] at hpref
  · rintro ⟨hi, hpref⟩
    refine ⟨hi, ?_⟩
    rwa [getElem!_pos (saR T) i (by rwa [length_saR])]

private theorem suffixInterval_convex {α : Type*} [LinearOrder α] (T u : List α) {i₁ i₂ i₃ : ℕ}
    (h1 : i₁ ∈ suffixInterval T u) (h3 : i₃ ∈ suffixInterval T u)
    (hle1 : i₁ ≤ i₂) (hle2 : i₂ ≤ i₃) : i₂ ∈ suffixInterval T u := by
  obtain ⟨hi1, hp1⟩ := (mem_suffixInterval_iff T u i₁).mp h1
  obtain ⟨hi3, hp3⟩ := (mem_suffixInterval_iff T u i₃).mp h3
  have hi2 : i₂ < T.length := lt_of_le_of_lt hle2 hi3
  rw [mem_suffixInterval_iff]
  refine ⟨hi2, ?_⟩
  have hsa := isSuffixArray_suffixArray (revText T)
  have hlen12 : (revText T).drop ((saR T)[i₁]'(by rwa [length_saR])) ≤
      (revText T).drop ((saR T)[i₂]'(by rwa [length_saR])) := by
    rcases eq_or_lt_of_le hle1 with rfl | hlt
    · exact le_rfl
    · exact (hsa.drop_lt_drop hlt (by rwa [length_saR])).le
  have hlen23 : (revText T).drop ((saR T)[i₂]'(by rwa [length_saR])) ≤
      (revText T).drop ((saR T)[i₃]'(by rwa [length_saR])) := by
    rcases eq_or_lt_of_le hle2 with rfl | hlt
    · exact le_rfl
    · exact (hsa.drop_lt_drop hlt (by rwa [length_saR])).le
  exact List.IsPrefix.of_prefix_of_le_of_le hp1 hp3 hlen12 hlen23

private theorem suffixInterval_laminar {α : Type*} [LinearOrder α] (T u v : List α) {i : ℕ}
    (hu : i ∈ suffixInterval T u) (hv : i ∈ suffixInterval T v) :
    suffixInterval T u ⊆ suffixInterval T v ∨ suffixInterval T v ⊆ suffixInterval T u := by
  obtain ⟨hi, hpu⟩ := (mem_suffixInterval_iff T u i).mp hu
  obtain ⟨_, hpv⟩ := (mem_suffixInterval_iff T v i).mp hv
  rcases List.prefix_or_prefix_of_prefix hpu hpv with huv | hvu
  · right
    intro j hj
    obtain ⟨hj_lt, hjp⟩ := (mem_suffixInterval_iff T v j).mp hj
    exact (mem_suffixInterval_iff T u j).mpr ⟨hj_lt, huv.trans hjp⟩
  · left
    intro j hj
    obtain ⟨hj_lt, hjp⟩ := (mem_suffixInterval_iff T u j).mp hj
    exact (mem_suffixInterval_iff T v j).mpr ⟨hj_lt, hvu.trans hjp⟩

/-- The reversed-LCP string `u_j` associated with rank `j` (`1 ≤ j < |T|`): the reverse of the
length-`\mathrm{LCP}_r[j]` prefix of the `j`-th suffix of `\overline{T}`. -/
private def breakWord {α : Type*} [LinearOrder α] (T : List α) (j : ℕ) : List α :=
  (((revText T).drop (saR T)[j]!).take (lcpR T)[j]!).reverse

private theorem length_breakWord {α : Type*} [LinearOrder α] (T : List α) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j < T.length) :
    (breakWord T j).length = (lcpR T)[j]'(by rwa [length_lcpR]) := by
  have hj_lcp : j < (lcpR T).length := by rwa [length_lcpR]
  have hj_sa : j < (saR T).length := by rwa [length_saR]
  have hget_lcp : (lcpR T)[j]! = (lcpR T)[j]'hj_lcp := getElem!_pos (lcpR T) j hj_lcp
  have hget_sa : (saR T)[j]! = (saR T)[j]'hj_sa := getElem!_pos (saR T) j hj_sa
  have hlcp_le : (lcpR T)[j]'hj_lcp ≤ ((revText T).drop ((saR T)[j]'hj_sa)).length := by
    rw [getElem_lcpArray_of_pos (revText T) (saR T) hj_lcp (by omega)]
    exact List.lcpLen_le_length_right _ _
  simp only [breakWord, hget_lcp, hget_sa, List.length_reverse, List.length_take]
  exact Nat.min_eq_left hlcp_le

private theorem sentinel_not_mem_breakWord {α : Type*} [LinearOrder α] {T : List α}
    (hT : SentinelTerminated T) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < T.length) :
    T[T.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hT.nonempty) Nat.zero_lt_one) ∉
      breakWord T j := by
  have hrev := hT.revText
  have hsa := isSuffixArray_suffixArray (revText T)
  have hj_lcp : j < (lcpR T).length := by rwa [length_lcpR]
  have hj_sa : j < (saR T).length := by rwa [length_saR]
  have hj1_sa : j - 1 < (saR T).length := by omega
  have hget_lcp : (lcpR T)[j]! = (lcpR T)[j]'hj_lcp := getElem!_pos (lcpR T) j hj_lcp
  have hget_sa : (saR T)[j]! = (saR T)[j]'hj_sa := getElem!_pos (saR T) j hj_sa
  -- Two distinct suffixes of `revText T` cannot match at the unique sentinel `$`.
  have hlt_len : (lcpR T)[j]'hj_lcp < ((revText T).drop ((saR T)[j]'hj_sa)).length := by
    have hle := List.lcpLen_le_length_right
      ((revText T).drop ((saR T)[j - 1]'hj1_sa))
      ((revText T).drop ((saR T)[j]'hj_sa))
    have hle_left := List.lcpLen_le_length_left
      ((revText T).drop ((saR T)[j - 1]'hj1_sa))
      ((revText T).drop ((saR T)[j]'hj_sa))
    rw [getElem_lcpArray_of_pos (revText T) (saR T) hj_lcp (by omega)]
    by_contra hge
    push Not at hge
    have heq_len : List.lcpLen ((revText T).drop ((saR T)[j - 1]'hj1_sa))
        ((revText T).drop ((saR T)[j]'hj_sa)) = ((revText T).drop ((saR T)[j]'hj_sa)).length :=
      le_antisymm hle hge
    have hp : (saR T)[j]'hj_sa < T.length := by
      simpa only [length_revText] using hsa.getElem_lt hj_sa
    have hq : (saR T)[j - 1]'hj1_sa < T.length := by
      simpa only [length_revText] using hsa.getElem_lt hj1_sa
    have hne : (saR T)[j - 1]'hj1_sa ≠ (saR T)[j]'hj_sa := by
      intro heq
      have := (hsa.getElem_eq_getElem_iff hj1_sa hj_sa).mp heq
      omega
    simp only [List.length_drop, length_revText] at heq_len hle_left
    have htake := (List.le_lcpLen_iff.mp (le_of_eq heq_len.symm)).2.2
    let k := T.length - (saR T)[j]'hj_sa - 1
    have hidx := congrArg (fun l => l[k]?) htake
    rw [List.getElem?_eq_getElem (by simp; omega),
      List.getElem?_eq_getElem (by simp; omega)] at hidx
    have hval := Option.some.inj hidx
    simp only [List.getElem_take, List.getElem_drop] at hval
    have hsent := hrev.sentinel_lt ((saR T)[j - 1]'hj1_sa + k) (by rw [length_revText]; omega)
    have hpos_eq : (saR T)[j]'hj_sa + k = (revText T).length - 1 := by rw [length_revText]; omega
    have hval' : (revText T)[(saR T)[j - 1]'hj1_sa + k]'(by rw [length_revText]; omega) =
        (revText T)[(revText T).length - 1]'(by rw [length_revText]; omega) := by
      simpa [hpos_eq] using hval
    exact absurd hval' (ne_of_gt hsent)
  intro hmem
  rw [breakWord, List.mem_reverse, hget_lcp, hget_sa] at hmem
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  simp only [List.length_take, List.length_drop, length_revText] at hk hlt_len
  simp only [List.getElem_take, List.getElem_drop] at hget
  have hk_lt : (saR T)[j]'hj_sa + k < T.length - 1 := by omega
  have hsent := hrev.sentinel_lt ((saR T)[j]'hj_sa + k) (by rw [length_revText]; omega)
  simp only [length_revText, getElem_revText_last hT.nonempty] at hsent
  exact absurd hget (ne_of_gt hsent)

private theorem mem_suffixInterval_breakWord_iff {α : Type*} [LinearOrder α] (T : List α)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < T.length) (i : ℕ) :
    i ∈ suffixInterval T (breakWord T j) ↔
      i < T.length ∧
        (if 0 < (lcpR T)[j]! then boxLeft (lcpR T) j - 1 ≤ i else True) ∧
        i < nsv (lcpR T) j := by
  have hsa := isSuffixArray_suffixArray (revText T)
  have hj_lcp : j < (lcpR T).length := by rwa [length_lcpR]
  have hj_sa : j < (saR T).length := by rwa [length_saR]
  have hget_lcp : (lcpR T)[j]! = (lcpR T)[j]'hj_lcp := getElem!_pos (lcpR T) j hj_lcp
  have hget_sa : (saR T)[j]! = (saR T)[j]'hj_sa := getElem!_pos (saR T) j hj_sa
  have hlcp_le : (lcpR T)[j]! ≤ ((revText T).drop ((saR T)[j]'hj_sa)).length := by
    rw [hget_lcp, getElem_lcpArray_of_pos (revText T) (saR T) hj_lcp (by omega)]
    exact List.lcpLen_le_length_right _ _
  have hrev_bw : (breakWord T j).reverse =
      ((revText T).drop ((saR T)[j]'hj_sa)).take (lcpR T)[j]! := by
    simp only [breakWord, List.reverse_reverse, hget_sa]
  rw [mem_suffixInterval_iff]
  constructor
  · rintro ⟨hi, hpref⟩
    refine ⟨hi, ?_, ?_⟩
    · split_ifs with hpos
      · -- Show `boxLeft (lcpR T) j - 1 ≤ i`.
        have hbl_pos : 0 < boxLeft (lcpR T) j := by
          by_contra h0
          have hzero : boxLeft (lcpR T) j = 0 := by omega
          have hle0 := (boxLeft_eq_zero_iff (lcpR T) j).mp hzero 0 (by omega)
          have hlcp0 : (lcpR T)[0]! = 0 := by
            rw [getElem!_pos (lcpR T) 0 (by rw [length_lcpR]; omega)]
            exact getElem_lcpArray_zero (revText T) (saR T) (by rw [length_lcpR]; omega)
          omega
        by_contra hlt
        push Not at hlt
        have hi_lt_j : i < j := by have := boxLeft_le (lcpR T) j; omega
        have hlcp_ge : (lcpR T)[j]! ≤
            List.lcpLen ((revText T).drop ((saR T)[i]'(by rwa [length_saR])))
              ((revText T).drop ((saR T)[j]'hj_sa)) := by
          rw [hrev_bw] at hpref
          have hlen_u : (((revText T).drop ((saR T)[j]'hj_sa)).take (lcpR T)[j]!).length =
              (lcpR T)[j]! := List.length_take_of_le hlcp_le
          exact List.le_lcpLen_iff.mpr
            ⟨hlen_u ▸ hpref.length_le, hlcp_le,
              (hlen_u ▸ List.prefix_iff_eq_take.mp hpref).symm⟩
        have hall := (le_lcpLen_iff_forall_lcpArray hsa hi_lt_j hj_sa).mp hlcp_ge
        have hbl_lt : boxLeft (lcpR T) j - 1 < (saR T).length := by
          have := boxLeft_le (lcpR T) j
          rw [length_saR]; omega
        have hbl_lcp_lt : boxLeft (lcpR T) j - 1 < (lcpR T).length := by
          rw [length_lcpR, ← length_saR]; exact hbl_lt
        have hge_bl : (lcpR T)[j]! ≤ (lcpR T)[boxLeft (lcpR T) j - 1]'hbl_lcp_lt :=
          hall (boxLeft (lcpR T) j - 1) hbl_lt (by omega)
            (by have := boxLeft_le (lcpR T) j; omega)
        have hlt_bl := getElem!_boxLeft_sub_one_lt (lcpR T) hbl_pos
        rw [getElem!_pos (lcpR T) (boxLeft (lcpR T) j - 1) hbl_lcp_lt] at hlt_bl
        omega
    · -- Show `i < nsv (lcpR T) j`.
      by_contra hge
      push Not at hge
      have hnsv_lt : nsv (lcpR T) j < T.length := lt_of_le_of_lt hge hi
      have hj_lt_i : j < i := lt_of_lt_of_le (lt_nsv (lcpR T) hj_lcp) hge
      have hlcp_ge : (lcpR T)[j]! ≤ List.lcpLen ((revText T).drop ((saR T)[j]'hj_sa))
          ((revText T).drop ((saR T)[i]'(by rwa [length_saR]))) := by
        rw [hrev_bw] at hpref
        have hlen_u : (((revText T).drop ((saR T)[j]'hj_sa)).take (lcpR T)[j]!).length =
            (lcpR T)[j]! := List.length_take_of_le hlcp_le
        have htake_eq := List.prefix_iff_eq_take.mp hpref
        rw [hlen_u] at htake_eq
        exact List.le_lcpLen_iff.mpr ⟨hlcp_le, hlen_u ▸ hpref.length_le, htake_eq⟩
      have hall := (le_lcpLen_iff_forall_lcpArray hsa hj_lt_i (by rwa [length_saR])).mp hlcp_ge
      have hnsv_lcp_lt : nsv (lcpR T) j < (lcpR T).length := by rwa [length_lcpR]
      have hge_nsv : (lcpR T)[j]! ≤ (lcpR T)[nsv (lcpR T) j]'hnsv_lcp_lt :=
        hall (nsv (lcpR T) j) (by rw [length_saR]; exact hnsv_lt)
          (lt_nsv (lcpR T) hj_lcp) hge
      have hlt_nsv := getElem!_nsv_lt (lcpR T) hnsv_lcp_lt
      rw [getElem!_pos (lcpR T) (nsv (lcpR T) j) hnsv_lcp_lt] at hlt_nsv
      omega
  · rintro ⟨hi, hleft, hright⟩
    refine ⟨hi, ?_⟩
    rw [hrev_bw]
    rcases Nat.eq_zero_or_pos (lcpR T)[j]! with hl0 | hpos
    · simp [hl0]
    · simp only [hpos, ↓reduceIte] at hleft
      have hbl_pos : 0 < boxLeft (lcpR T) j := by
        by_contra h0
        have hzero : boxLeft (lcpR T) j = 0 := by omega
        have hle0 := (boxLeft_eq_zero_iff (lcpR T) j).mp hzero 0 (by omega)
        have hlcp0 : (lcpR T)[0]! = 0 := by
          rw [getElem!_pos (lcpR T) 0 (by rw [length_lcpR]; omega)]
          exact getElem_lcpArray_zero (revText T) (saR T) (by rw [length_lcpR]; omega)
        omega
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hall : ∀ t (ht : t < (saR T).length), i < t → t ≤ j →
            (lcpR T)[j]! ≤ (lcpR T)[t]'(by rwa [length_lcpR, ← length_saR]) := by
          intro t ht hit htj
          have hge := getElem!_le_of_boxLeft_le (lcpR T) (i := j) (j := t) (by omega) htj
          rwa [getElem!_pos (lcpR T) t (by rwa [length_lcpR, ← length_saR])] at hge
        have hlcp := (le_lcpLen_iff_forall_lcpArray hsa hij hj_sa).mpr hall
        obtain ⟨hi_len, _, htake⟩ := List.le_lcpLen_iff.mp hlcp
        rw [List.prefix_iff_eq_take, List.length_take_of_le hlcp_le]
        exact htake.symm
      · exact List.take_prefix _ _
      · have hall : ∀ t (ht : t < (saR T).length), j < t → t ≤ i →
            (lcpR T)[j]! ≤ (lcpR T)[t]'(by rwa [length_lcpR, ← length_saR]) := by
          intro t ht hjt hti
          have hge := getElem!_le_of_lt_nsv (lcpR T) (i := j) (j := t) (le_of_lt hjt) (by omega)
          rwa [getElem!_pos (lcpR T) t (by rwa [length_lcpR, ← length_saR])] at hge
        have hlcp := (le_lcpLen_iff_forall_lcpArray hsa hji (by rwa [length_saR])).mpr hall
        obtain ⟨_, hi_len, htake⟩ := List.le_lcpLen_iff.mp hlcp
        rw [List.prefix_iff_eq_take, List.length_take_of_le hlcp_le]
        exact htake

private theorem mem_box_iff_pair_mem_suffixInterval_breakWord {α : Type*} [LinearOrder α]
    (T : List α) {j t : ℕ} (hj1 : 1 ≤ j) (hj2 : j < T.length)
    (ht1 : 1 ≤ t) (ht2 : t < T.length) :
    t ∈ box (lcpR T) j ↔
      t - 1 ∈ suffixInterval T (breakWord T j) ∧ t ∈ suffixInterval T (breakWord T j) := by
  have hj_lcp : j < (lcpR T).length := by rwa [length_lcpR]
  rw [mem_box_iff (lcpR T) hj_lcp t,
    mem_suffixInterval_breakWord_iff T hj1 hj2 (t - 1),
    mem_suffixInterval_breakWord_iff T hj1 hj2 t]
  rcases Nat.eq_zero_or_pos (lcpR T)[j]! with hl0 | hpos
  · have hbl0 : boxLeft (lcpR T) j = 0 :=
      (boxLeft_eq_zero_iff (lcpR T) j).mpr fun k _ => by omega
    have hnsv_len : nsv (lcpR T) j = T.length := by
      have := (nsv_eq_length_iff (lcpR T) j).mpr fun k _ _ => by omega
      rwa [length_lcpR] at this
    simp [hl0, hbl0, hnsv_len, ht2, show t - 1 < T.length by omega]
  · have hbl_pos : 0 < boxLeft (lcpR T) j := by
      by_contra h0
      have hzero : boxLeft (lcpR T) j = 0 := by omega
      have hle0 := (boxLeft_eq_zero_iff (lcpR T) j).mp hzero 0 (by omega)
      have hlcp0 : (lcpR T)[0]! = 0 := by
        rw [getElem!_pos (lcpR T) 0 (by rw [length_lcpR]; omega)]
        exact getElem_lcpArray_zero (revText T) (saR T) (by rw [length_lcpR]; omega)
      omega
    simp only [hpos, ↓reduceIte]
    omega

private theorem mem_boxCRunBreaks_iff_pair_mem {α : Type*} [LinearOrder α] (T : List α)
    (c : α) {j t : ℕ} (hj1 : 1 ≤ j) (hj2 : j < T.length) :
    t ∈ boxCRunBreaks (lcpR T) (cRunBreaks (bwtR T) c) j ↔
      IsCRunBreak (bwtR T) c t ∧
        t - 1 ∈ suffixInterval T (breakWord T j) ∧
        t ∈ suffixInterval T (breakWord T j) := by
  rw [mem_boxCRunBreaks_iff, mem_cRunBreaks_iff]
  constructor
  · rintro ⟨ht, ht_box⟩
    have ht1 : 1 ≤ t := ht.1
    have ht2 : t < T.length := by simpa only [length_bwtR] using ht.2.1
    exact ⟨ht, (mem_box_iff_pair_mem_suffixInterval_breakWord T hj1 hj2 ht1 ht2).mp ht_box⟩
  · rintro ⟨ht, h1, h2⟩
    have ht1 : 1 ≤ t := ht.1
    have ht2 : t < T.length := by simpa only [length_bwtR] using ht.2.1
    exact ⟨ht, (mem_box_iff_pair_mem_suffixInterval_breakWord T hj1 hj2 ht1 ht2).mpr ⟨h1, h2⟩⟩

/-! ## Helper: discrete intermediate value for `c`-run breaks -/

private theorem exists_cRunBreak_of_mem_interval {α : Type*} {B : List α}
    {I : Finset ℕ} (hI_lt : ∀ i ∈ I, i < B.length)
    (hI_conv : ∀ a b d, a ∈ I → d ∈ I → a ≤ b → b ≤ d → b ∈ I)
    {c : α} {p q : ℕ} (hp : p ∈ I) (hq : q ∈ I)
    (hpc : B[p]'(hI_lt p hp) = c) (hqne : B[q]'(hI_lt q hq) ≠ c) :
    ∃ t, t - 1 ∈ I ∧ t ∈ I ∧ IsCRunBreak B c t := by
  -- Helper: along any increasing segment `[a, b] ⊆ I` whose endpoints differ (`B[a] = c`,
  -- `B[b] ≠ c` or vice versa), there is an adjacent `c`-run break.
  have aux_right : ∀ d a (ha : a ∈ I) (had : a + d ∈ I),
      B[a]'(hI_lt a ha) = c → B[a + d]'(hI_lt (a + d) had) ≠ c →
      ∃ t, t - 1 ∈ I ∧ t ∈ I ∧ IsCRunBreak B c t := by
    intro d
    induction d with
    | zero => intro a ha _ hc hne; exact absurd hc hne
    | succ d ih =>
      intro a ha had hc hne
      have ha1 : a + 1 ∈ I := hI_conv a (a + 1) (a + (d + 1)) ha had (by omega) (by omega)
      by_cases h1 : B[a + 1]'(hI_lt (a + 1) ha1) = c
      · exact ih (a + 1) ha1 (by rwa [show a + 1 + d = a + (d + 1) by omega]) h1
          (by simpa [show a + 1 + d = a + (d + 1) by omega] using hne)
      · refine ⟨a + 1, by simpa using ha, ha1, by omega, hI_lt (a + 1) ha1, ?_,
          Or.inl (by simpa using hc)⟩
        simpa [hc] using Ne.symm h1
  have aux_left : ∀ d a (ha : a ∈ I) (had : a + d ∈ I),
      B[a]'(hI_lt a ha) ≠ c → B[a + d]'(hI_lt (a + d) had) = c →
      ∃ t, t - 1 ∈ I ∧ t ∈ I ∧ IsCRunBreak B c t := by
    intro d
    induction d with
    | zero => intro a ha _ hne hc; exact absurd hc hne
    | succ d ih =>
      intro a ha had hne hc
      have ha1 : a + 1 ∈ I := hI_conv a (a + 1) (a + (d + 1)) ha had (by omega) (by omega)
      by_cases h1 : B[a + 1]'(hI_lt (a + 1) ha1) = c
      · refine ⟨a + 1, by simpa using ha, ha1, by omega, hI_lt (a + 1) ha1, ?_, Or.inr h1⟩
        simpa [h1] using hne
      · exact ih (a + 1) ha1 (by rwa [show a + 1 + d = a + (d + 1) by omega]) h1
          (by simpa [show a + 1 + d = a + (d + 1) by omega] using hc)
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · exact aux_right (q - p) p hp (by rwa [Nat.add_sub_of_le hpq.le]) hpc
      (by simpa [Nat.add_sub_of_le hpq.le] using hqne)
  · exact absurd hpc hqne
  · exact aux_left (p - q) q hq (by rwa [Nat.add_sub_of_le hqp.le]) hqne
      (by simpa [Nat.add_sub_of_le hqp.le] using hpc)

/-! ## Main Theorem: Equation (1) computes a smallest suffixient set -/

private theorem infix_iff_exists_suffix_take {α : Type*} {T w : List α} (hw : w ≠ []) :
    w <:+: T ↔ ∃ x, 1 ≤ x ∧ x ≤ T.length ∧ w <:+ T.take x := by
  constructor
  · rintro ⟨p, s, rfl⟩
    refine ⟨(p ++ w).length, ?_, ?_, ?_⟩
    · have : 0 < w.length := List.length_pos_iff.mpr hw
      simp only [List.length_append]; omega
    · simp only [List.length_append]; omega
    · rw [List.take_left]
      exact List.suffix_append p w
  · rintro ⟨x, _, _, hsuf⟩
    exact hsuf.isInfix.trans (List.take_prefix x T).isInfix

private theorem sentinel_not_mem_of_right_ext {α : Type*} [LinearOrder α] {T : List α}
    (hT : SentinelTerminated T) {u : List α} {c : α} (huc : (u ++ [c]) <:+: T) :
    T[T.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hT.nonempty) Nat.zero_lt_one) ∉ u := by
  obtain ⟨p, s, hT_eq⟩ := huc
  intro hmem
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  have hlen := congrArg List.length hT_eq
  simp only [List.length_append, List.length_singleton] at hlen
  have hlt : p.length + k < T.length - 1 := by omega
  have hsent := hT.sentinel_lt (p.length + k) hlt
  have hT_get : T[p.length + k]'(by omega) = u[k]'hk := by
    have h1 : (p ++ (u ++ [c]) ++ s)[p.length + k]'(by rw [hT_eq]; omega) = u[k]'hk := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      exact List.getElem_append_left hk
    have hopt := congrArg (fun l => l[p.length + k]?) hT_eq
    rw [List.getElem?_eq_getElem (by rw [hT_eq]; omega),
      List.getElem?_eq_getElem (by omega)] at hopt
    exact (Option.some.inj hopt).symm.trans h1
  rw [hT_get, hget] at hsent
  exact lt_irrefl _ hsent

/-- **Cenzato et al.'s characterization** (`main.tex`, Section 3, Eq. (1)): for every
sentinel-terminated string `T` of length `|T| ≥ 2`, `rightmostBoxMaxSet T` is a smallest
suffixient set for `T`. Proved unconditionally under standard Lean axioms. -/
theorem rightmostBoxMaxSet_isSmallestSuffixientSet {α : Type*} [LinearOrder α] {T : List α}
    (hT : SentinelTerminated T) (hlen : 2 ≤ T.length) :
    IsSmallestSuffixientSet T (rightmostBoxMaxSet T) := by
  classical
  have hsa := isSuffixArray_suffixArray (revText T)
  -- Part 1: `rightmostBoxMaxSet T` is a suffixient set for `T`.
  have hSuf : IsSuffixientSet T (rightmostBoxMaxSet T) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨c, _, i, hi_mem, _, rfl⟩ := (mem_rightmostBoxMaxSet_iff T x).mp hx
      have hi_cb := (mem_cRunBreaks_iff (bwtR T) c i).mp hi_mem
      obtain ⟨_, hi'_lt, _⟩ := cRunBreakWitness_spec hi_cb
      rw [length_bwtR] at hi'_lt
      exact textPos_bounds T hi'_lt
    · intro u c hrm huc
      have hno_sent := sentinel_not_mem_of_right_ext hT huc
      -- Show `u` has both a right-extension `c` and some right-extension `b ≠ c`.
      have hex_c : ∃ (p : ℕ) (hp : p ∈ suffixInterval T u),
          (bwtR T)[p]'(by have := ((mem_suffixInterval_iff T u p).mp hp).1; rwa [length_bwtR]) =
            c := by
        obtain ⟨x, hx1, hx2, hsuf⟩ := (infix_iff_exists_suffix_take
          (List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil c []))).mp huc
        let p := bwtPos T x
        have hp_lt : p < T.length := bwtPos_lt T hx1 hx2
        have htp : textPos T p = x := textPos_bwtPos T hx1 hx2
        rw [← htp] at hsuf
        obtain ⟨hbwt, hpref⟩ := (suffix_take_iff_prefix_drop_revText hT hno_sent c hp_lt).mp hsuf
        exact ⟨p, (mem_suffixInterval_iff T u p).mpr ⟨hp_lt, hpref⟩, hbwt⟩
      have hex_ne : ∃ (q : ℕ) (hq : q ∈ suffixInterval T u),
          (bwtR T)[q]'(by have := ((mem_suffixInterval_iff T u q).mp hq).1; rwa [length_bwtR]) ≠
            c := by
        have htwo : ∃ a b : α, a ≠ b ∧ (u ++ [a]) <:+: T ∧ (u ++ [b]) <:+: T := by
          rcases hrm.2 with hsufT | hpair
          · -- Since `$ ∉ u` and `u <:+ T`, `u` must be `[]`.
            have hu_nil : u = [] := by
              by_contra hne
              obtain ⟨p, hp⟩ := hsufT
              have hlast := congrArg List.getLast? hp
              rw [List.getLast?_append_of_ne_nil _ hne] at hlast
              have hmem : T[T.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hT.nonempty)
                  Nat.zero_lt_one) ∈ u := by
                have hTlast : T.getLast? = some (T[T.length - 1]'(Nat.sub_lt
                    (List.length_pos_iff.mpr hT.nonempty) Nat.zero_lt_one)) := by
                  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
                rw [hTlast] at hlast
                exact List.mem_of_getLast? hlast
              exact hno_sent hmem
            subst hu_nil
            have hlt_sent := hT.sentinel_lt 0 (by omega)
            refine ⟨T[0]'(by omega),
              T[T.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hT.nonempty) Nat.zero_lt_one),
              ne_of_gt hlt_sent, ?_, ?_⟩
            · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.getElem_mem (by omega : 0 < T.length))
              exact ⟨l₁, l₂, by simpa [List.append_assoc] using hl.symm⟩
            · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.getElem_mem
                (Nat.sub_lt (List.length_pos_iff.mpr hT.nonempty) Nat.zero_lt_one))
              exact ⟨l₁, l₂, by simpa [List.append_assoc] using hl.symm⟩
          · exact hpair
        obtain ⟨a, b, hab, hua, hub⟩ := htwo
        obtain ⟨d, hdc, hud⟩ : ∃ d, d ≠ c ∧ (u ++ [d]) <:+: T := by
          by_cases hac : a = c
          · exact ⟨b, fun h => hab (hac.trans h.symm), hub⟩
          · exact ⟨a, hac, hua⟩
        obtain ⟨x, hx1, hx2, hsuf⟩ := (infix_iff_exists_suffix_take
          (List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil d []))).mp hud
        let q := bwtPos T x
        have hq_lt : q < T.length := bwtPos_lt T hx1 hx2
        have htp : textPos T q = x := textPos_bwtPos T hx1 hx2
        rw [← htp] at hsuf
        obtain ⟨hbwt, hpref⟩ := (suffix_take_iff_prefix_drop_revText hT hno_sent d hq_lt).mp hsuf
        exact ⟨q, (mem_suffixInterval_iff T u q).mpr ⟨hq_lt, hpref⟩, hbwt.symm ▸ hdc⟩
      obtain ⟨p, hpI, hpc⟩ := hex_c
      obtain ⟨q, hqI, hqne⟩ := hex_ne
      -- By discrete intermediate value, there is at least one `c`-run break inside `I(u)`.
      have hI_lt : ∀ i ∈ suffixInterval T u, i < (bwtR T).length := fun i hi => by
        rw [length_bwtR]
        exact ((mem_suffixInterval_iff T u i).mp hi).1
      obtain ⟨t0, ht0_prev, ht0_mem, ht0_cb⟩ :=
        exists_cRunBreak_of_mem_interval hI_lt
          (fun a b d ha hd h1 h2 => suffixInterval_convex T u ha hd h1 h2)
          hpI hqI hpc hqne
      -- Let `C_breaks` be all `c`-run breaks strictly internal to `I(u)`.
      let C_breaks := (Finset.range T.length).filter (fun t =>
        t - 1 ∈ suffixInterval T u ∧ t ∈ suffixInterval T u ∧ IsCRunBreak (bwtR T) c t)
      have hCne : C_breaks.Nonempty :=
        ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (by simpa only [length_bwtR] using ht0_cb.2.1), ht0_prev, ht0_mem, ht0_cb⟩⟩
      -- Choose `tStar` maximizing `(lcpR T)[t]` and rightmost among maximizers.
      let M := (C_breaks.image (fun t => (lcpR T)[t]!)).max' (hCne.image _)
      let MaxC := C_breaks.filter (fun t => (lcpR T)[t]! = M)
      have hMaxCne : MaxC.Nonempty := by
        obtain ⟨t, htC, htM⟩ := Finset.mem_image.mp
          (Finset.max'_mem (C_breaks.image (fun t => (lcpR T)[t]!)) (hCne.image _))
        exact ⟨t, Finset.mem_filter.mpr ⟨htC, htM⟩⟩
      let tStar := MaxC.max' hMaxCne
      have htStar_Max : tStar ∈ MaxC := Finset.max'_mem MaxC hMaxCne
      obtain ⟨htStar_C, htStar_M⟩ := Finset.mem_filter.mp htStar_Max
      obtain ⟨htStar_range, htStar_prev, htStar_mem, htStar_cb⟩ := Finset.mem_filter.mp htStar_C
      have htStar_1 : 1 ≤ tStar := htStar_cb.1
      have htStar_lt : tStar < T.length := Finset.mem_range.mp htStar_range
      -- Show `u.length ≤ (lcpR T)[tStar]!`, so `I(u_{tStar}) ⊆ I(u)`.
      have hu_le_lcp : u.length ≤ (lcpR T)[tStar]! := by
        obtain ⟨_, hp_prev⟩ := (mem_suffixInterval_iff T u (tStar - 1)).mp htStar_prev
        obtain ⟨_, hp_curr⟩ := (mem_suffixInterval_iff T u tStar).mp htStar_mem
        have hj_lcp : tStar < (lcpR T).length := by rwa [length_lcpR]
        rw [getElem!_pos (lcpR T) tStar hj_lcp,
          getElem_lcpArray_of_pos (revText T) (saR T) hj_lcp (by omega)]
        have hlen_rev : u.reverse.length = u.length := List.length_reverse
        exact List.le_lcpLen_iff.mpr
          ⟨hlen_rev ▸ hp_prev.length_le, hlen_rev ▸ hp_curr.length_le,
            (hlen_rev ▸ List.prefix_iff_eq_take.mp hp_prev).symm.trans
              (hlen_rev ▸ List.prefix_iff_eq_take.mp hp_curr)⟩
      have hsub_I : suffixInterval T (breakWord T tStar) ⊆ suffixInterval T u := by
        intro i hi
        obtain ⟨hi_lt, hpref_bw⟩ := (mem_suffixInterval_iff T (breakWord T tStar) i).mp hi
        obtain ⟨_, hp_curr⟩ := (mem_suffixInterval_iff T u tStar).mp htStar_mem
        have hu_pref_bw : u.reverse <+: (breakWord T tStar).reverse := by
          simp only [breakWord, List.reverse_reverse,
            getElem!_pos (saR T) tStar (by rwa [length_saR])]
          rw [List.prefix_iff_eq_take, List.take_take,
            Nat.min_eq_left (by rw [List.length_reverse]; exact hu_le_lcp)]
          exact List.prefix_iff_eq_take.mp hp_curr
        exact (mem_suffixInterval_iff T u i).mpr ⟨hi_lt, hu_pref_bw.trans hpref_bw⟩
      -- Show `tStar` satisfies Eq. (1) (`IsRightmostBoxMax`).
      have htStar_rm : IsRightmostBoxMax (lcpR T) (cRunBreaks (bwtR T) c) tStar := by
        refine ⟨(mem_cRunBreaks_iff (bwtR T) c tStar).mpr htStar_cb, ?_, ?_⟩
        · intro j hj
          obtain ⟨hj_cb, hj1, hj2⟩ := (mem_boxCRunBreaks_iff_pair_mem T c htStar_1 htStar_lt).mp hj
          have hjC : j ∈ C_breaks := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by simpa only [length_bwtR] using hj_cb.2.1),
              hsub_I hj1, hsub_I hj2, hj_cb⟩
          rw [htStar_M]
          exact Finset.le_max' (C_breaks.image (fun t => (lcpR T)[t]!)) _
            (Finset.mem_image_of_mem _ hjC)
        · intro j hj hjEq
          obtain ⟨hj_cb, hj1, hj2⟩ := (mem_boxCRunBreaks_iff_pair_mem T c htStar_1 htStar_lt).mp hj
          have hjC : j ∈ C_breaks := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by simpa only [length_bwtR] using hj_cb.2.1),
              hsub_I hj1, hsub_I hj2, hj_cb⟩
          exact Finset.le_max' MaxC j (Finset.mem_filter.mpr ⟨hjC, hjEq.trans htStar_M⟩)
      -- Witness `x = textPos T (cRunBreakWitness (bwtR T) c tStar)`.
      let i' := cRunBreakWitness (bwtR T) c tStar
      obtain ⟨hi'_or, hi'_lt_bwt, hi'_eq_c⟩ := cRunBreakWitness_spec htStar_cb
      have hi'_lt : i' < T.length := by rwa [length_bwtR] at hi'_lt_bwt
      have hc_mem_bwt : c ∈ bwtR T := hi'_eq_c ▸ List.getElem_mem hi'_lt_bwt
      have hx_mem : textPos T i' ∈ rightmostBoxMaxSet T :=
        (mem_rightmostBoxMaxSet_iff T (textPos T i')).mpr
          ⟨c, hc_mem_bwt, tStar, (mem_cRunBreaks_iff (bwtR T) c tStar).mpr htStar_cb, htStar_rm,
            rfl⟩
      have hi'_in_I : i' ∈ suffixInterval T u := by
        rcases hi'_or with h1 | h2
        · simpa [i', h1] using htStar_prev
        · simpa [i', h2] using htStar_mem
      obtain ⟨_, hpref_i'⟩ := (mem_suffixInterval_iff T u i').mp hi'_in_I
      exact ⟨textPos T i', hx_mem,
        (suffix_take_iff_prefix_drop_revText hT hno_sent c hi'_lt).mpr ⟨hi'_eq_c, hpref_i'⟩⟩
  -- Part 2: Smallest cardinality (`|rightmostBoxMaxSet T| ≤ |S'|` for every suffixient set `S'`).
  refine ⟨hSuf, fun S' hS' => ?_⟩
  let P : Finset (α × ℕ) :=
    (bwtR T).toFinset.biUnion fun c =>
      ((cRunBreaks (bwtR T) c).filter (fun i =>
        decide (IsRightmostBoxMax (lcpR T) (cRunBreaks (bwtR T) c) i))).toFinset.image
        (fun i => (c, i))
  have hcard_le_P : (rightmostBoxMaxSet T).card ≤ P.card := by
    have hsub : rightmostBoxMaxSet T ⊆
        P.image (fun p => textPos T (cRunBreakWitness (bwtR T) p.1 p.2)) := by
      intro x hx
      obtain ⟨c, hc, i, hi_mem, hrm, rfl⟩ := (mem_rightmostBoxMaxSet_iff T x).mp hx
      refine Finset.mem_image.mpr ⟨(c, i), ?_, rfl⟩
      simp only [P, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨c, hc, i, ⟨hi_mem, hrm⟩, rfl⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  -- Every `(c, j) ∈ P` gives a right-maximal extension `breakWord T j ++ [c]` that `S'` must hit.
  have hhit : ∀ p ∈ P, ∃ (x : ℕ) (hx : x ∈ S'),
      let r := bwtPos T x
      r ∈ suffixInterval T (breakWord T p.2) ∧
        (bwtR T)[r]'(by rw [length_bwtR]; exact bwtPos_lt T (hS'.1 x hx).1 (hS'.1 x hx).2) =
          p.1 := by
    rintro ⟨c, j⟩ hp
    simp only [P, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq, Prod.mk.injEq] at hp
    obtain ⟨c', _, j', ⟨hj'_mem, _⟩, hceq, hjeq⟩ := hp
    subst hceq
    subst hjeq
    have hj_cb := (mem_cRunBreaks_iff (bwtR T) c' j').mp hj'_mem
    have hj1 : 1 ≤ j' := hj_cb.1
    have hj2 : j' < T.length := by simpa only [length_bwtR] using hj_cb.2.1
    have hno_sent := sentinel_not_mem_breakWord hT hj1 hj2
    have hpair := (mem_box_iff_pair_mem_suffixInterval_breakWord T hj1 hj2 hj1 hj2).mp
      (self_mem_box (lcpR T) (by rwa [length_lcpR]))
    have hprev_lt : j' - 1 < T.length := by omega
    have hprev_bwt_lt : j' - 1 < (bwtR T).length := by rwa [length_bwtR]
    have hj_bwt_lt : j' < (bwtR T).length := hj_cb.2.1
    -- Both `breakWord T j' ++ [bwtR[j'-1]]` and `breakWord T j' ++ [bwtR[j']]` occur in `T`.
    have hext_prev : (breakWord T j' ++ [(bwtR T)[j' - 1]'hprev_bwt_lt]) <:+: T := by
      have hsuf := (suffix_take_iff_prefix_drop_revText hT hno_sent _ hprev_lt).mpr
        ⟨rfl, ((mem_suffixInterval_iff T (breakWord T j') (j' - 1)).mp hpair.1).2⟩
      exact hsuf.isInfix.trans (List.take_prefix _ T).isInfix
    have hext_curr : (breakWord T j' ++ [(bwtR T)[j']'hj_bwt_lt]) <:+: T := by
      have hsuf := (suffix_take_iff_prefix_drop_revText hT hno_sent _ hj2).mpr
        ⟨rfl, ((mem_suffixInterval_iff T (breakWord T j') j').mp hpair.2).2⟩
      exact hsuf.isInfix.trans (List.take_prefix _ T).isInfix
    have hrm_bw : IsRightMaximal T (breakWord T j') :=
      ⟨(List.prefix_append (breakWord T j') _).isInfix.trans hext_curr,
        Or.inr ⟨_, _, hj_cb.2.2.1, hext_prev, hext_curr⟩⟩
    have huc_bw : (breakWord T j' ++ [c']) <:+: T := by
      rcases hj_cb.2.2.2 with h1 | h2
      · rwa [← h1]
      · rwa [← h2]
    obtain ⟨x, hxS, hsuf_x⟩ := hS'.2 (breakWord T j') c' hrm_bw huc_bw
    obtain ⟨hx1, hx2⟩ := hS'.1 x hxS
    have hr_lt : bwtPos T x < T.length := bwtPos_lt T hx1 hx2
    rw [← textPos_bwtPos T hx1 hx2] at hsuf_x
    obtain ⟨hbwt_x, hpref_x⟩ :=
      (suffix_take_iff_prefix_drop_revText hT hno_sent c' hr_lt).mp hsuf_x
    exact ⟨x, hxS, (mem_suffixInterval_iff T (breakWord T j') (bwtPos T x)).mpr ⟨hr_lt, hpref_x⟩,
      hbwt_x⟩
  -- For distinct `(c₁, j₁) ≠ (c₂, j₂)` in `P`, their hit sets are disjoint.
  have hdisj : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ →
      ∀ r (hr : r < T.length),
        ¬(r ∈ suffixInterval T (breakWord T p₁.2) ∧
          (bwtR T)[r]'(by rwa [length_bwtR]) = p₁.1 ∧
          r ∈ suffixInterval T (breakWord T p₂.2) ∧
          (bwtR T)[r]'(by rwa [length_bwtR]) = p₂.1) := by
    rintro ⟨c₁, j₁⟩ hp₁ ⟨c₂, j₂⟩ hp₂ hne r hr ⟨hr1, hbc1, hr2, hbc2⟩
    have hc_eq : c₁ = c₂ := hbc1.symm.trans hbc2
    subst hc_eq
    have hj_ne : j₁ ≠ j₂ := fun h => hne (congrArg (Prod.mk c₁) h)
    have unpack : ∀ j, (c₁, j) ∈ P →
        IsCRunBreak (bwtR T) c₁ j ∧ IsRightmostBoxMax (lcpR T) (cRunBreaks (bwtR T) c₁) j := by
      intro j hjP
      simp only [P, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq, Prod.mk.injEq] at hjP
      obtain ⟨c', _, j', ⟨hj'_mem, hj'_rm⟩, hceq, hjeq⟩ := hjP
      subst hceq
      subst hjeq
      exact ⟨(mem_cRunBreaks_iff (bwtR T) c' j').mp hj'_mem, hj'_rm⟩
    obtain ⟨hj1_cb, hj1_rm⟩ := unpack j₁ hp₁
    obtain ⟨hj2_cb, hj2_rm⟩ := unpack j₂ hp₂
    have hj1_1 : 1 ≤ j₁ := hj1_cb.1
    have hj1_lt : j₁ < T.length := by simpa only [length_bwtR] using hj1_cb.2.1
    have hj2_1 : 1 ≤ j₂ := hj2_cb.1
    have hj2_lt : j₂ < T.length := by simpa only [length_bwtR] using hj2_cb.2.1
    have check_sub : ∀ a b, 1 ≤ a → a < T.length → 1 ≤ b → b < T.length →
        IsCRunBreak (bwtR T) c₁ a → IsCRunBreak (bwtR T) c₁ b →
        IsRightmostBoxMax (lcpR T) (cRunBreaks (bwtR T) c₁) a →
        IsRightmostBoxMax (lcpR T) (cRunBreaks (bwtR T) c₁) b →
        suffixInterval T (breakWord T a) ⊆ suffixInterval T (breakWord T b) → a = b := by
      intro a b ha1 ha2 hb1 hb2 ha_cb hb_cb ha_rm hb_rm hsub
      have ha_pair := (mem_box_iff_pair_mem_suffixInterval_breakWord T ha1 ha2 ha1 ha2).mp
        (self_mem_box (lcpR T) (by rwa [length_lcpR]))
      have ha_in_Bb : a ∈ boxCRunBreaks (lcpR T) (cRunBreaks (bwtR T) c₁) b :=
        (mem_boxCRunBreaks_iff_pair_mem T c₁ hb1 hb2).mpr ⟨ha_cb, hsub ha_pair.1, hsub ha_pair.2⟩
      have hLa_le_Lb : (lcpR T)[a]! ≤ (lcpR T)[b]! := hb_rm.2.1 a ha_in_Bb
      -- Since `a ∈ I(b)`, both `(breakWord T a).reverse` and `(breakWord T b).reverse` are
      -- prefixes of the same suffix; `I(a) ⊆ I(b)` and `len(a) ≤ len(b)` yield `I(a) = I(b)`.
      have hLb_le_La : (lcpR T)[b]! ≤ (lcpR T)[a]! := by
        have ha_in_Ib := hsub ha_pair.2
        obtain ⟨_, hpa⟩ := (mem_suffixInterval_iff T (breakWord T a) a).mp ha_pair.2
        obtain ⟨_, hpb⟩ := (mem_suffixInterval_iff T (breakWord T b) a).mp ha_in_Ib
        have hlen_a : (breakWord T a).reverse.length = (lcpR T)[a]! := by
          rw [List.length_reverse, length_breakWord T ha1 ha2,
            getElem!_pos (lcpR T) a (by rwa [length_lcpR])]
        have hlen_b : (breakWord T b).reverse.length = (lcpR T)[b]! := by
          rw [List.length_reverse, length_breakWord T hb1 hb2,
            getElem!_pos (lcpR T) b (by rwa [length_lcpR])]
        by_contra hlt
        push Not at hlt
        have hpref_ab : (breakWord T a).reverse <+: (breakWord T b).reverse := by
          rcases List.prefix_or_prefix_of_prefix hpa hpb with h1 | h2
          · exact h1
          · have := h2.length_le; omega
        have hsub_rev : suffixInterval T (breakWord T b) ⊆ suffixInterval T (breakWord T a) := by
          intro k hk
          obtain ⟨hk_lt, hpk⟩ := (mem_suffixInterval_iff T (breakWord T b) k).mp hk
          exact (mem_suffixInterval_iff T (breakWord T a) k).mpr ⟨hk_lt, hpref_ab.trans hpk⟩
        have hb_pair := (mem_box_iff_pair_mem_suffixInterval_breakWord T hb1 hb2 hb1 hb2).mp
          (self_mem_box (lcpR T) (by rwa [length_lcpR]))
        have hb_in_Ba : b ∈ boxCRunBreaks (lcpR T) (cRunBreaks (bwtR T) c₁) a :=
          (mem_boxCRunBreaks_iff_pair_mem T c₁ ha1 ha2).mpr
            ⟨hb_cb, hsub_rev hb_pair.1, hsub_rev hb_pair.2⟩
        have := ha_rm.2.1 b hb_in_Ba
        omega
      have hEq_L : (lcpR T)[a]! = (lcpR T)[b]! := le_antisymm hLa_le_Lb hLb_le_La
      have hsub_rev : suffixInterval T (breakWord T b) ⊆ suffixInterval T (breakWord T a) := by
        have ha_in_Ib := hsub ha_pair.2
        obtain ⟨_, hpa⟩ := (mem_suffixInterval_iff T (breakWord T a) a).mp ha_pair.2
        obtain ⟨_, hpb⟩ := (mem_suffixInterval_iff T (breakWord T b) a).mp ha_in_Ib
        have hlen_eq : (breakWord T a).reverse.length = (breakWord T b).reverse.length := by
          rw [List.length_reverse, List.length_reverse, length_breakWord T ha1 ha2,
            length_breakWord T hb1 hb2, ← getElem!_pos (lcpR T) a (by rwa [length_lcpR]),
            ← getElem!_pos (lcpR T) b (by rwa [length_lcpR]), hEq_L]
        have hbw_eq : (breakWord T a).reverse = (breakWord T b).reverse := by
          rcases List.prefix_or_prefix_of_prefix hpa hpb with h1 | h2
          · exact List.IsPrefix.eq_of_length h1 hlen_eq
          · exact (List.IsPrefix.eq_of_length h2 hlen_eq.symm).symm
        intro k hk
        obtain ⟨hk_lt, hpk⟩ := (mem_suffixInterval_iff T (breakWord T b) k).mp hk
        exact (mem_suffixInterval_iff T (breakWord T a) k).mpr ⟨hk_lt, hbw_eq ▸ hpk⟩
      have hb_pair := (mem_box_iff_pair_mem_suffixInterval_breakWord T hb1 hb2 hb1 hb2).mp
        (self_mem_box (lcpR T) (by rwa [length_lcpR]))
      have hb_in_Ba : b ∈ boxCRunBreaks (lcpR T) (cRunBreaks (bwtR T) c₁) a :=
        (mem_boxCRunBreaks_iff_pair_mem T c₁ ha1 ha2).mpr
          ⟨hb_cb, hsub_rev hb_pair.1, hsub_rev hb_pair.2⟩
      exact le_antisymm (hb_rm.2.2 a ha_in_Bb hEq_L) (ha_rm.2.2 b hb_in_Ba hEq_L.symm)
    rcases suffixInterval_laminar T (breakWord T j₁) (breakWord T j₂) hr1 hr2 with h12 | h21
    · exact hj_ne (check_sub j₁ j₂ hj1_1 hj1_lt hj2_1 hj2_lt hj1_cb hj2_cb hj1_rm hj2_rm h12)
    · exact hj_ne (check_sub j₂ j₁ hj2_1 hj2_lt hj1_1 hj1_lt hj2_cb hj1_cb hj2_rm hj1_rm h21).symm
  -- Build an injection `P → S'` via `Classical.choose`.
  let f : α × ℕ → ℕ := fun p => if hp : p ∈ P then Classical.choose (hhit p hp) else 0
  have hf_mem : ∀ p ∈ P, f p ∈ S' := fun p hp => by
    simp only [f, hp, ↓reduceDIte]
    exact (Classical.choose_spec (hhit p hp)).1
  have hf_inj : Set.InjOn f (P : Set (α × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ hfeq
    have hp₁' : p₁ ∈ P := Finset.mem_coe.mp hp₁
    have hp₂' : p₂ ∈ P := Finset.mem_coe.mp hp₂
    by_contra hne
    have hs1 := Classical.choose_spec (hhit p₁ hp₁')
    have hs2 := Classical.choose_spec (hhit p₂ hp₂')
    have hx_eq : Classical.choose (hhit p₁ hp₁') = Classical.choose (hhit p₂ hp₂') := by
      simpa only [f, hp₁', hp₂', ↓reduceDIte] using hfeq
    have hbounds := hS'.1 (Classical.choose (hhit p₁ hp₁')) hs1.1
    have hr_lt := bwtPos_lt T hbounds.1 hbounds.2
    exact hdisj p₁ hp₁' p₂ hp₂' hne (bwtPos T (Classical.choose (hhit p₁ hp₁'))) hr_lt
      ⟨hs1.2.1, hs1.2.2, hx_eq ▸ hs2.2.1,
        by convert hs2.2.2 using 2; exact congrArg (bwtPos T) hx_eq⟩
  exact le_trans hcard_le_P (Finset.card_le_card_of_injOn f hf_mem hf_inj)

/-- Combining Cenzato et al.'s characterization with Proposition 1 (`prop:last-candidate`),
`lastCandidateSet T` is a smallest suffixient set for every sentinel-terminated text `T` of
length `|T| ≥ 2`. -/
theorem lastCandidateSet_isSmallestSuffixientSet {α : Type*} [LinearOrder α] {T : List α}
    (hT : SentinelTerminated T) (hlen : 2 ≤ T.length) :
    IsSmallestSuffixientSet T (lastCandidateSet T) := by
  rw [lastCandidateSet_eq_rightmostBoxMaxSet]
  exact rightmostBoxMaxSet_isSmallestSuffixientSet hT hlen

end Papers.arxiv_2606_31034
