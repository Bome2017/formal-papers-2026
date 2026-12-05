module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estéban Gabory, "Algorithms and Indexing
   Lower Bounds for Variable String Matching", arXiv:2607.08566,
   https://arxiv.org/abs/2607.08566. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.KMP.Search
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2607_08566.AnchorMatching
public import Papers.arxiv_2607_08566.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subquadratic Pattern Matching in Generalized Degenerate Strings (`Theorem 3`)

Formalization of Theorem 3 (`main`, `main.tex:273-295`) of Estéban Gabory, *Algorithms and
Indexing Lower Bounds for Variable String Matching* (`arXiv:2607.08566`), under standard Lean
axioms.

## Main definitions

* `vEasy`, `vSuf`, `vPref`, `vAnchor`: the four alignment predicates (`main.tex:280-285`).
* `fullyCoveredCount`, `matchedAnchorCount`: segment-counting arrays `G[p]` and `A[p]`
  (`main.tex:288`).
* `GDSMOp`, `gdsmAlgo`: executable `Cslib.FreeM` algorithm for Theorem 3 (`main`), combining
  `Cslib.Algorithms.Lean.KMP` (`computePrefix` / `kmpSearchWithPrefix`), suffix/prefix queries,
  and `anchorAlgo` (Lemma 2) over all distinct widths `k ∈ T.widths`.

## Main results

* `occursAt_iff_four_cases`, `vAnchor_iff_matchedAnchorCount_eq`: exact four-case and
  segment-counting characterizations of GD pattern matching (`main.tex:280-288`).
* `harmonic_sum_le_one_add_log`, `sum_sqrt_cardOfWidth_le`: Cauchy–Schwarz + harmonic bound
  `∑_k √B_k ≤ √(N (1 + ln L))` (`main.tex:288`).
* `theorem_gdsm_correct`, `theorem_gdsm_cost`, `theorem_gdsm_cost_tildeO`: Theorem 3 (`main`,
  `main.tex:273-295`), solving GDSM in `O(N + √(N L m log L log m)) = Õ(N √m)` operations.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.FreeM
open Cslib.Algorithms.Lean.KMP (computePrefix kmpSearchWithPrefix)

/-! ## Four-Case Alignment Decomposition (`main.tex:280-288`) -/

section FourCases

variable {α : Type*}

/-- Easy case (`V_easy[p] = 1`): `P` occurs entirely inside segment `s(p)` at offset
`p - L_{s(p)}` (`main.tex:280`). -/
def vEasy (T : GDString α) (P : List α) (p : ℕ) : Prop :=
  ∃ (hi : T.segOfPos p < T.length),
    ∃ s ∈ T.segments[T.segOfPos p].strings,
      P <+: s.drop (p - T.leftPos (T.segOfPos p))

/-- Suffix case (`V_suf[p] = 1`): `s(p) < t(p)` and some string in segment `s(p)` has
`P[0 .. R_{s(p)} - p)` as a suffix (`main.tex:280-281`). -/
def vSuf (T : GDString α) (P : List α) (p : ℕ) : Prop :=
  T.segOfPos p < T.endSegOfPos P.length p ∧
    ∃ (hi : T.segOfPos p < T.length),
      ∃ s ∈ T.segments[T.segOfPos p].strings,
        P.take (T.rightPos (T.segOfPos p) - p) <:+ s

/-- Prefix case (`V_pref[p] = 1`): `s(p) < t(p)` and some string in segment `t(p)` has
`P[L_{t(p)} - p .. m)` as a prefix (`main.tex:282-283`). -/
def vPref (T : GDString α) (P : List α) (p : ℕ) : Prop :=
  T.segOfPos p < T.endSegOfPos P.length p ∧
    ∃ (hj : T.endSegOfPos P.length p < T.length),
      ∃ s ∈ T.segments[T.endSegOfPos P.length p].strings,
        P.drop (T.leftPos (T.endSegOfPos P.length p) - p) <+: s

/-- Anchor case (`V_anchor[p] = 1`): every segment fully covered by `[p, p + |P|)` contains the
corresponding slice of `P` (`main.tex:284-285`). -/
def vAnchor (T : GDString α) (P : List α) (p : ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i < T.length),
    p ≤ T.leftPos i → T.rightPos i ≤ p + P.length →
      (P.drop (T.leftPos i - p)).take T.segments[i].width ∈ T.segments[i].strings

/-- Helper: extract the `i`-th segment string from any `S ∈ ℒ(T)`. -/
private lemma slice_mem_of_mem_language {T : GDString α} {S : List α}
    (hS : S ∈ T.toEDString.language) {i : ℕ} (hi : i < T.length) :
    (S.drop (T.leftPos i)).take T.segments[i].width ∈ T.segments[i].strings := by
  have hdrop := (T.split_mem_language_at hS i).2
  have hcons : T.segments.drop i = T.segments[i] :: T.segments.drop (i + 1) :=
    List.drop_eq_getElem_cons hi
  simp only [GDString.toEDString_mk, hcons, List.map_cons, EDString.language_mk_cons,
    mem_stringProd_iff, GDSegment.toEDSegment_strings] at hdrop
  obtain ⟨s, hs, w, _, heq⟩ := hdrop
  have hlen : s.length = T.segments[i].width := T.segments[i].length_eq s hs
  rw [heq, ← hlen, List.take_left]
  exact hs

/-- Helper: build a string `S ∈ ℒ(T)` from a choice function `f : Fin T.length → List α` and
verify its slice at every segment `i`. -/
private lemma slice_of_choice {T : GDString α} (f : Fin T.length → List α)
    (hf : ∀ i : Fin T.length, f i ∈ T.segments[i.val].strings) :
    (List.ofFn f).flatten ∈ T.toEDString.language ∧
      ∀ (i : Fin T.length),
        ((List.ofFn f).flatten.drop (T.leftPos i.val)).take T.segments[i.val].width = f i := by
  have hmem : (List.ofFn f).flatten ∈ T.toEDString.language := by
    rw [EDString.mem_language_iff]
    refine ⟨fun i ↦ f ⟨i.val, by simpa using i.isLt⟩, fun i ↦ ?_, ?_⟩
    · change f ⟨i.val, _⟩ ∈ (T.segments.map GDSegment.toEDSegment)[i.val].strings
      rw [List.getElem_map]
      exact hf ⟨i.val, by simpa using i.isLt⟩
    · congr 1
      apply List.ext_getElem
      · simp
      · intro n h₁ h₂
        simp
  refine ⟨hmem, fun i ↦ ?_⟩
  have hsplit : List.ofFn f =
      (List.ofFn f).take i.val ++ [f i] ++ (List.ofFn f).drop (i.val + 1) := by
    have hdrop : (List.ofFn f).drop i.val = f i :: (List.ofFn f).drop (i.val + 1) := by
      have hi' : i.val < (List.ofFn f).length := by simp [i.isLt]
      rw [List.drop_eq_getElem_cons hi']
      simp
    rw [List.append_assoc, List.singleton_append, ← hdrop, List.take_append_drop]
  have hlen_pre : ((List.ofFn f).take i.val).flatten.length = T.leftPos i.val := by
    rw [List.length_flatten, GDString.leftPos_eq_sum_take]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take]
      rw [List.length_ofFn]
      rfl
    · intro j hj₁ hj₂
      simp only [List.length_map, List.length_take, List.length_ofFn] at hj₁
      have hj : j < T.length := by omega
      simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn]
      exact T.segments[j].length_eq (f ⟨j, hj⟩) (hf ⟨j, hj⟩)
  rw [hsplit, List.flatten_append, List.flatten_append, List.flatten_singleton,
    List.append_assoc, ← hlen_pre, List.drop_left]
  have hlen_fi : (f i).length = T.segments[i.val].width := T.segments[i.val].length_eq (f i) (hf i)
  rw [← hlen_fi, List.take_left]

/-- Helper: reconstruct equality of two lists from agreement on every slice of a partition. -/
private lemma eq_of_eq_on_segments {T : GDString α} {P S : List α} {p : ℕ}
    (hS_len : S.length = T.span) (hlen : p + P.length ≤ T.span)
    (hseg : ∀ (i : ℕ) (hi : i < T.length) (r : ℕ) (_hr : r < T.segments[i].width)
      (_hlo : p ≤ T.leftPos i + r) (_hhi : T.leftPos i + r < p + P.length),
      P[T.leftPos i + r - p]'(by omega) = S[T.leftPos i + r]'(by
        have := T.rightPos_le_span hi
        have := T.rightPos_eq_leftPos_add_width hi
        omega)) :
    P <+: S.drop p := by
  have htake : (S.drop p).take P.length = P := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_drop, hS_len]
      omega
    · intro idx h₁ h₂
      have hidx : idx < P.length := h₂
      have hpos : p + idx < T.span := by omega
      set i := T.segOfPos (p + idx)
      have hi : i < T.length := T.segOfPos_lt hpos
      have hLi : T.leftPos i ≤ p + idx := T.leftPos_segOfPos_le hpos
      have hRi : p + idx < T.rightPos i := T.lt_rightPos_segOfPos hpos
      have hr : p + idx - T.leftPos i < T.segments[i].width := by
        have := T.rightPos_eq_leftPos_add_width hi
        omega
      have heq := hseg i hi (p + idx - T.leftPos i) hr (by omega) (by omega)
      simp only [List.getElem_take, List.getElem_drop]
      have hsub1 : T.leftPos i + (p + idx - T.leftPos i) = p + idx := by omega
      have hsub2 : p + idx - p = idx := by omega
      simpa only [hsub1, hsub2] using heq.symm
  rw [← htake]
  exact List.take_prefix P.length (S.drop p)

/-- Exact four-case characterization of GD occurrences (`main.tex:280-286`):
for any nonempty pattern `P` and starting position `p` with `p + |P| ≤ L`,
`P` occurs in `T` at `p` iff `V_easy[p]` or `V_suf[p] ∧ V_pref[p] ∧ V_anchor[p]`. -/
theorem occursAt_iff_four_cases {T : GDString α} {P : List α} {p : ℕ}
    (hP : 0 < P.length) (hlen : p + P.length ≤ T.span) :
    T.OccursAt P p ↔ vEasy T P p ∨ (vSuf T P p ∧ vPref T P p ∧ vAnchor T P p) := by
  classical
  set i := T.segOfPos p
  set j := T.endSegOfPos P.length p
  have hp_lt : p < T.span := by omega
  have hpend_lt : p + P.length - 1 < T.span := by omega
  have hi : i < T.length := T.segOfPos_lt hp_lt
  have hj : j < T.length := T.segOfPos_lt hpend_lt
  have hLi : T.leftPos i ≤ p := T.leftPos_segOfPos_le hp_lt
  have hRi : p < T.rightPos i := T.lt_rightPos_segOfPos hp_lt
  have hLj : T.leftPos j ≤ p + P.length - 1 := T.leftPos_segOfPos_le hpend_lt
  have hRj : p + P.length - 1 < T.rightPos j := T.lt_rightPos_segOfPos hpend_lt
  have hij : i ≤ j := T.segOfPos_mono (by omega) hpend_lt
  have hRi_eq : T.rightPos i = T.leftPos i + T.segments[i].width :=
    T.rightPos_eq_leftPos_add_width hi
  have hRj_eq : T.rightPos j = T.leftPos j + T.segments[j].width :=
    T.rightPos_eq_leftPos_add_width hj
  constructor
  · rintro ⟨-, S, hS, hpref⟩
    have hS_len : S.length = T.span := T.length_eq_span_of_mem_language hS
    have htakeP : (S.drop p).take P.length = P := by
      obtain ⟨v, hv⟩ := hpref
      rw [← hv, List.take_left]
    by_cases heq_ij : i = j
    · left
      refine ⟨hi, (S.drop (T.leftPos i)).take T.segments[i].width,
        slice_mem_of_mem_language hS hi, ?_⟩
      have hpend_Ri : p + P.length ≤ T.rightPos i := by rw [heq_ij]; omega
      rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel' hLi]
      have hle : P.length ≤ T.segments[i].width - (p - T.leftPos i) := by omega
      obtain ⟨v, hv⟩ := hpref
      rw [← hv, List.take_append, List.take_of_length_le hle]
      exact List.prefix_append _ _
    · right
      have hlt_ij : i < j := by omega
      have hRi_le_Lj : T.rightPos i ≤ T.leftPos j := by
        rw [T.rightPos_eq_leftPos_succ hi]
        exact T.leftPos_mono hlt_ij
      refine ⟨⟨hlt_ij, hi, (S.drop (T.leftPos i)).take T.segments[i].width,
        slice_mem_of_mem_language hS hi, ?_⟩,
        ⟨hlt_ij, hj, (S.drop (T.leftPos j)).take T.segments[j].width,
        slice_mem_of_mem_language hS hj, ?_⟩,
        fun r hr hLr hRr ↦ ?_⟩
      · have hdrop_eq : ((S.drop (T.leftPos i)).take T.segments[i].width).drop
            (p - T.leftPos i) = P.take (T.rightPos i - p) := by
          rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel' hLi, ← htakeP, List.take_take]
          congr 1
          omega
        rw [← hdrop_eq]
        exact List.drop_suffix _ _
      · have htake_eq : ((S.drop (T.leftPos j)).take T.segments[j].width).take
            (p + P.length - T.leftPos j) = P.drop (T.leftPos j - p) := by
          have hrhs : P.drop (T.leftPos j - p) =
              (S.drop (T.leftPos j)).take (P.length - (T.leftPos j - p)) := by
            conv_lhs => rw [← htakeP]
            rw [List.drop_take, List.drop_drop,
              Nat.add_sub_cancel' (by omega : p ≤ T.leftPos j)]
          rw [hrhs, List.take_take, Nat.min_eq_left (by omega)]
          congr 1
          omega
        rw [← htake_eq]
        exact List.take_prefix _ _
      · have hRr_eq := T.rightPos_eq_leftPos_add_width hr
        have hslice_eq : (P.drop (T.leftPos r - p)).take T.segments[r].width =
            (S.drop (T.leftPos r)).take T.segments[r].width := by
          rw [← htakeP, List.drop_take, List.drop_drop, List.take_take,
            Nat.add_sub_cancel' hLr, Nat.min_eq_left (by omega)]
        rw [hslice_eq]
        exact slice_mem_of_mem_language hS hr
  · rintro (⟨_, s, hs, hpref⟩ | ⟨⟨hlt_ij, _, s_i, hs_i, hsuf⟩, ⟨_, _, s_j, hs_j, hpref_j⟩, hanc⟩)
    · have hpref' : P <+: s.drop (p - T.leftPos i) := hpref
      have hs_len : s.length = T.segments[i].width := T.segments[i].length_eq s hs
      have hplen_le : P.length ≤ T.rightPos i - p := by
        have := List.IsPrefix.length_le hpref'
        rw [List.length_drop, hs_len] at this
        omega
      let f : Fin T.length → List α := fun r ↦
        if hr : r.val = i then s else T.segments[r.val].nonempty.choose
      have hf : ∀ r : Fin T.length, f r ∈ T.segments[r.val].strings := by
        intro r
        dsimp only [f]
        split_ifs with hr
        · have hseg : T.segments[r.val] = T.segments[i] := by congr 1
          rw [hseg]; exact hs
        · exact T.segments[r.val].nonempty.choose_spec
      obtain ⟨hmem, hslice⟩ := slice_of_choice f hf
      refine ⟨hlen, (List.ofFn f).flatten, hmem, ?_⟩
      have hsi : ((List.ofFn f).flatten.drop (T.leftPos i)).take T.segments[i].width = s := by
        have h := hslice ⟨i, hi⟩
        simp only [f, ↓reduceDIte] at h
        exact h
      obtain ⟨v, hv⟩ := hpref'
      have hS_len : (List.ofFn f).flatten.length = T.span :=
        T.length_eq_span_of_mem_language hmem
      refine eq_of_eq_on_segments hS_len hlen fun r hr u hu hlo hhi ↦ ?_
      have hri : r = i := by
        have hpos : T.leftPos r + u < T.span := by omega
        have hr_eq : T.segOfPos (T.leftPos r + u) = r := by
          rw [T.segOfPos_eq_iff hpos hr]
          have := T.rightPos_eq_leftPos_add_width hr
          omega
        have hi_eq : T.segOfPos (T.leftPos r + u) = i := by
          rw [T.segOfPos_eq_iff hpos hi]
          omega
        omega
      subst hri
      have hget_drop : (s.drop (p - T.leftPos i))[u - (p - T.leftPos i)]'(by
          rw [List.length_drop]; omega) = s[u]'(by omega) := by
        rw [List.getElem_drop]
        congr 1
        omega
      have hget_P : P[T.leftPos i + u - p]'(by omega) = s[u]'(by omega) := by
        have hltP : T.leftPos i + u - p < P.length := by omega
        have h1 : (P ++ v)[T.leftPos i + u - p]'(by rw [List.length_append]; omega) =
            P[T.leftPos i + u - p]'hltP := List.getElem_append_left hltP
        rw [← h1]
        have heq_idx : T.leftPos i + u - p = u - (p - T.leftPos i) := by omega
        simp_rw [hv, heq_idx]
        exact hget_drop
      rw [hget_P]
      have h1 := congrArg (fun l : List α ↦ l[u]?) hsi
      rw [List.getElem?_take_of_lt hu, List.getElem?_drop,
        List.getElem?_eq_getElem (by
          have := T.rightPos_le_span hi; omega : T.leftPos i + u < (List.ofFn f).flatten.length),
        List.getElem?_eq_getElem (by omega : u < s.length)] at h1
      exact (Option.some.inj h1).symm
    · have hRi_le_Lj : T.rightPos i ≤ T.leftPos j := by
        rw [T.rightPos_eq_leftPos_succ hi]
        exact T.leftPos_mono hlt_ij
      let f : Fin T.length → List α := fun r ↦
        if hr : r.val = i then s_i
        else if hr' : r.val = j then s_j
        else if hcov : p ≤ T.leftPos r.val ∧ T.rightPos r.val ≤ p + P.length then
          (P.drop (T.leftPos r.val - p)).take T.segments[r.val].width
        else T.segments[r.val].nonempty.choose
      have hf : ∀ r : Fin T.length, f r ∈ T.segments[r.val].strings := by
        intro r
        dsimp only [f]
        split_ifs with h1 h2 h3
        · have hseg : T.segments[r.val] = T.segments[i] := by congr 1
          rw [hseg]; exact hs_i
        · have hseg : T.segments[r.val] = T.segments[j] := by congr 1
          rw [hseg]; exact hs_j
        · exact hanc r.val r.isLt h3.1 h3.2
        · exact T.segments[r.val].nonempty.choose_spec
      obtain ⟨hmem, hslice⟩ := slice_of_choice f hf
      have hS_len : (List.ofFn f).flatten.length = T.span :=
        T.length_eq_span_of_mem_language hmem
      refine ⟨hlen, (List.ofFn f).flatten, hmem, ?_⟩
      refine eq_of_eq_on_segments hS_len hlen fun r hr u hu hlo hhi ↦ ?_
      have hr_ge_i : i ≤ r := by
        have hpos : T.leftPos r + u < T.span := by omega
        have hr_eq : T.segOfPos (T.leftPos r + u) = r := by
          rw [T.segOfPos_eq_iff hpos hr]
          have := T.rightPos_eq_leftPos_add_width hr
          omega
        rw [← hr_eq]
        exact T.segOfPos_mono hlo hpos
      have hr_le_j : r ≤ j := by
        have hpos : T.leftPos r + u < T.span := by omega
        have hr_eq : T.segOfPos (T.leftPos r + u) = r := by
          rw [T.segOfPos_eq_iff hpos hr]
          have := T.rightPos_eq_leftPos_add_width hr
          omega
        rw [← hr_eq]
        exact T.segOfPos_mono (by omega) hpend_lt
      have hgetS : (List.ofFn f).flatten[T.leftPos r + u]'(by
          have := T.rightPos_le_span hr
          have := T.rightPos_eq_leftPos_add_width hr
          omega) = (f ⟨r, hr⟩)[u]'(by
          have := T.segments[r].length_eq (f ⟨r, hr⟩) (hf ⟨r, hr⟩)
          omega) := by
        have h : ((List.ofFn f).flatten.drop (T.leftPos r)).take T.segments[r].width =
            f ⟨r, hr⟩ := hslice ⟨r, hr⟩
        have hget := congrArg (fun l : List α ↦ l[u]?) h
        rw [List.getElem?_take_of_lt hu, List.getElem?_drop,
          List.getElem?_eq_getElem (by
            have := T.rightPos_le_span hr
            have := T.rightPos_eq_leftPos_add_width hr
            omega : T.leftPos r + u < (List.ofFn f).flatten.length),
          List.getElem?_eq_getElem (by
            have := T.segments[r].length_eq (f ⟨r, hr⟩) (hf ⟨r, hr⟩)
            omega : u < (f ⟨r, hr⟩).length)] at hget
        exact Option.some.inj hget
      rw [hgetS]
      by_cases hri : r = i
      · subst hri
        have hsi_len : s_i.length = T.segments[i].width := T.segments[i].length_eq s_i hs_i
        have hfi : (f ⟨i, hr⟩)[u]'(by
            have := T.segments[i].length_eq (f ⟨i, hr⟩) (hf ⟨i, hr⟩); omega) =
            s_i[u]'(by omega) := by
          have hfeq : f ⟨i, hr⟩ = s_i := by simp [f]
          exact Option.some.inj (by
            rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hfeq])
        rw [hfi]
        obtain ⟨pre, hpre⟩ := hsuf
        change pre ++ P.take (T.rightPos i - p) = s_i at hpre
        have htake_len : (P.take (T.rightPos i - p)).length = T.rightPos i - p := by
          rw [List.length_take]
          omega
        have hpre_len : pre.length = p - T.leftPos i := by
          have := congrArg List.length hpre
          rw [List.length_append, hsi_len, htake_len] at this
          omega
        have hget_si : s_i[u]'(by omega) =
            (P.take (T.rightPos i - p))[u - pre.length]'(by omega) := by
          have h1 := List.getElem_append_right (as := pre) (bs := P.take (T.rightPos i - p))
            (i := u) (h₁ := by omega) (h₂ := by rw [List.length_append]; omega)
          have h2 := congrArg (fun l : List α ↦ l[u]?) hpre
          rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
            List.getElem?_eq_getElem (by omega)] at h2
          exact (Option.some.inj h2).symm.trans h1
        rw [hget_si, List.getElem_take]
        congr 1
        omega
      · by_cases hrj : r = j
        · subst hrj
          have hsj_len : s_j.length = T.segments[j].width := T.segments[j].length_eq s_j hs_j
          have hfj : (f ⟨j, hr⟩)[u]'(by
              have := T.segments[j].length_eq (f ⟨j, hr⟩) (hf ⟨j, hr⟩); omega) =
              s_j[u]'(by omega) := by
            have hfeq : f ⟨j, hr⟩ = s_j := by simp [f, hri]
            exact Option.some.inj (by
              rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hfeq])
          rw [hfj]
          obtain ⟨suf, hsuf_j⟩ := hpref_j
          change P.drop (T.leftPos j - p) ++ suf = s_j at hsuf_j
          have hget_sj : s_j[u]'(by omega) =
              (P.drop (T.leftPos j - p))[u]'(by rw [List.length_drop]; omega) := by
            have h1 := List.getElem_append_left (as := P.drop (T.leftPos j - p)) (bs := suf)
              (i := u) (h := by rw [List.length_drop]; omega)
              (h' := by rw [List.length_append, List.length_drop]; omega)
            have h2 := congrArg (fun l : List α ↦ l[u]?) hsuf_j
            rw [List.getElem?_eq_getElem (by rw [List.length_append, List.length_drop]; omega),
              List.getElem?_eq_getElem (by omega)] at h2
            exact (Option.some.inj h2).symm.trans h1
          rw [hget_sj, List.getElem_drop]
          congr 1
          omega
        · have hlt1 : i < r := by omega
          have hlt2 : r < j := by omega
          have hcov1 : p ≤ T.leftPos r := by
            have := T.leftPos_mono hlt1
            rw [← T.rightPos_eq_leftPos_succ hi] at this
            omega
          have hcov2 : T.rightPos r ≤ p + P.length := by
            have := T.leftPos_mono hlt2
            rw [← T.rightPos_eq_leftPos_succ hr] at this
            omega
          have hRr_eq := T.rightPos_eq_leftPos_add_width hr
          have hfr : (f ⟨r, hr⟩)[u]'(by
              have := T.segments[r].length_eq (f ⟨r, hr⟩) (hf ⟨r, hr⟩); omega) =
              ((P.drop (T.leftPos r - p)).take T.segments[r].width)[u]'(by
                rw [List.length_take, List.length_drop]
                exact lt_min hu (by omega)) := by
            have hfeq : f ⟨r, hr⟩ = (P.drop (T.leftPos r - p)).take T.segments[r].width := by
              dsimp only [f]
              simp only [hri, hrj, hcov1, hcov2, and_self, ↓reduceDIte]
              rfl
            exact Option.some.inj (by
              rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hfeq])
          rw [hfr, List.getElem_take, List.getElem_drop]
          congr 1
          omega

/-- Number `G[p]` of segments of `T` fully covered by `[p, p + m)` (`main.tex:288`). -/
def fullyCoveredCount (T : GDString α) (m p : ℕ) : ℕ :=
  ((List.finRange T.length).filter fun i ↦
    decide (p ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p + m)).length

/-- Total number `A[p]` of fully covered segments matched across all widths (`main.tex:288`). -/
def matchedAnchorCount [DecidableEq α] (T : GDString α) (P : List α) (p : ℕ) : ℕ :=
  ∑ k ∈ T.widths, matchedWidthCount T P k p

/-- Helper: summing filtered counts over a partition of `List.finRange`. -/
private lemma sum_matchedWidthCount_eq [DecidableEq α] (T : GDString α) (P : List α) (p : ℕ) :
    matchedAnchorCount T P p =
      ((List.finRange T.length).filter fun i ↦
        decide (p ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p + P.length ∧
          (P.drop (T.leftPos i.val - p)).take T.segments[i.val].width ∈
            T.segments[i.val].strings)).length := by
  unfold matchedAnchorCount
  simp only [matchedWidthCount_eq_filter_length]
  have hgen : ∀ (l : List (Fin T.length)),
      ∑ k ∈ T.widths,
        (l.filter fun i ↦
          decide (T.segments[i.val].width = k ∧ p ≤ T.leftPos i.val ∧
            T.rightPos i.val ≤ p + P.length ∧
            (P.drop (T.leftPos i.val - p)).take k ∈ T.segments[i.val].strings)).length =
      (l.filter fun i ↦
        decide (p ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p + P.length ∧
          (P.drop (T.leftPos i.val - p)).take T.segments[i.val].width ∈
            T.segments[i.val].strings)).length := by
    intro l
    induction l with
    | nil => simp
    | cons i rest ih =>
      have hiW : T.segments[i.val].width ∈ T.widths := by
        rw [GDString.mem_widths_iff]
        exact ⟨T.segments[i.val], List.getElem_mem i.isLt, rfl⟩
      have hstep : ∀ k ∈ T.widths,
          (((i :: rest).filter fun j ↦
            decide (T.segments[j.val].width = k ∧ p ≤ T.leftPos j.val ∧
              T.rightPos j.val ≤ p + P.length ∧
              (P.drop (T.leftPos j.val - p)).take k ∈ T.segments[j.val].strings)).length) =
          (if T.segments[i.val].width = k then
            (if p ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p + P.length ∧
              (P.drop (T.leftPos i.val - p)).take T.segments[i.val].width ∈
                T.segments[i.val].strings then 1 else 0)
           else 0) +
          (rest.filter fun j ↦
            decide (T.segments[j.val].width = k ∧ p ≤ T.leftPos j.val ∧
              T.rightPos j.val ≤ p + P.length ∧
              (P.drop (T.leftPos j.val - p)).take k ∈ T.segments[j.val].strings)).length := by
        intro k _
        rw [List.filter_cons]
        by_cases hk : T.segments[i.val].width = k
        · subst hk
          by_cases hc : p ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p + P.length ∧
              (P.drop (T.leftPos i.val - p)).take T.segments[i.val].width ∈
                T.segments[i.val].strings
          · have hd : decide (T.segments[i.val].width = T.segments[i.val].width ∧
                p ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p + P.length ∧
                (P.drop (T.leftPos i.val - p)).take T.segments[i.val].width ∈
                  T.segments[i.val].strings) = true := decide_eq_true ⟨rfl, hc⟩
            rw [hd]
            simp only [hc, and_self, ↓reduceIte, List.length_cons]
            omega
          · have hd : decide (T.segments[i.val].width = T.segments[i.val].width ∧
                p ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p + P.length ∧
                (P.drop (T.leftPos i.val - p)).take T.segments[i.val].width ∈
                  T.segments[i.val].strings) = false := decide_eq_false fun h ↦ hc h.2
            rw [hd]
            simp only [hc, Bool.false_eq_true, ↓reduceIte, zero_add]
        · have hd : decide (T.segments[i.val].width = k ∧
              p ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p + P.length ∧
              (P.drop (T.leftPos i.val - p)).take k ∈ T.segments[i.val].strings) = false :=
            decide_eq_false fun h ↦ hk h.1
          rw [hd]
          simp only [hk, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq, ih,
        List.filter_cons]
      by_cases hc : p ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p + P.length ∧
          (P.drop (T.leftPos i.val - p)).take T.segments[i.val].width ∈
            T.segments[i.val].strings
      · have hd : decide (p ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p + P.length ∧
            (P.drop (T.leftPos i.val - p)).take T.segments[i.val].width ∈
              T.segments[i.val].strings) = true := decide_eq_true hc
        rw [hd]
        simp only [hiW, hc, and_self, ↓reduceIte, List.length_cons]
        omega
      · have hd : decide (p ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p + P.length ∧
            (P.drop (T.leftPos i.val - p)).take T.segments[i.val].width ∈
              T.segments[i.val].strings) = false := decide_eq_false hc
        rw [hd]
        simp only [hiW, hc, Bool.false_eq_true, ↓reduceIte, zero_add]
  exact hgen (List.finRange T.length)

/-- `V_anchor[p] = 1` iff `A[p] = G[p]` (`main.tex:288`). -/
theorem vAnchor_iff_matchedAnchorCount_eq [DecidableEq α] (T : GDString α) (P : List α) (p : ℕ) :
    vAnchor T P p ↔ matchedAnchorCount T P p = fullyCoveredCount T P.length p := by
  rw [sum_matchedWidthCount_eq]
  unfold vAnchor fullyCoveredCount
  set base := (List.finRange T.length).filter fun i ↦
    decide (p ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p + P.length)
  have hfilter :
      ((List.finRange T.length).filter fun i ↦
        decide (p ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p + P.length ∧
          (P.drop (T.leftPos i.val - p)).take T.segments[i.val].width ∈
            T.segments[i.val].strings)) =
      base.filter fun i ↦
        decide ((P.drop (T.leftPos i.val - p)).take T.segments[i.val].width ∈
          T.segments[i.val].strings) := by
    rw [List.filter_filter]
    congr 1
    funext i
    by_cases h1 : p ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p + P.length <;>
      by_cases h2 : (P.drop (T.leftPos i.val - p)).take T.segments[i.val].width ∈
        T.segments[i.val].strings <;>
      simp [h1, h2]
  rw [hfilter, List.length_filter_eq_length_iff]
  constructor
  · intro h i hi
    have hmem : p ≤ T.leftPos i.val ∧ T.rightPos i.val ≤ p + P.length := by
      simpa [base] using (List.mem_filter.mp hi).2
    exact decide_eq_true (h i.val i.isLt hmem.1 hmem.2)
  · intro h i hi hlo hhi
    have hmem : ⟨i, hi⟩ ∈ base := by
      simp [base, List.mem_finRange, hlo, hhi]
    exact of_decide_eq_true (h ⟨i, hi⟩ hmem)

end FourCases

/-! ## Harmonic Sum, Cauchy–Schwarz, and Theorem 3 (`main`, `main.tex:273-295`) -/

section TheoremMain

variable {α : Type*}

/-- Elementary harmonic bound: `∑_{k=1}^L 1 / k ≤ 1 + ln L` for `L ≥ 1`. -/
theorem harmonic_sum_le_one_add_log {L : ℕ} (hL : 1 ≤ L) :
    ∑ k ∈ Finset.Icc 1 L, (1 : ℝ) / k ≤ 1 + Real.log L := by
  induction L with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hsucc : Finset.Icc 1 (m + 1 + 1) = insert (m + 1 + 1) (Finset.Icc 1 (m + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 + 1 ∉ Finset.Icc 1 (m + 1) := by simp
      rw [hsucc, Finset.sum_insert hnotmem]
      have hih := ih (by omega)
      have hstep : (1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) ≤
          Real.log ((m + 1 + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        have hm2 : (0 : ℝ) < (m + 1 + 1 : ℕ) := by positivity
        have h1 := Real.log_le_sub_one_of_pos (x := ((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ))
          (by positivity)
        rw [Real.log_div hm1.ne' hm2.ne'] at h1
        have hdiff : 1 - ((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) =
            1 / ((m + 1 + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp
          ring
        linarith
      linarith

/-- Cauchy–Schwarz width aggregation (`main.tex:288`):
`∑_{k ∈ widths(T)} √B_k ≤ √(N · (1 + ln L))` whenever `L ≥ 1`. -/
theorem sum_sqrt_cardOfWidth_le {T : GDString α} (hL : 1 ≤ T.span) :
    ∑ k ∈ T.widths, Real.sqrt (T.cardOfWidth k) ≤
      Real.sqrt ((T.size : ℝ) * (1 + Real.log T.span)) := by
  have hsub : T.widths ⊆ Finset.Icc 1 T.span := by
    intro k hk
    rw [Finset.mem_Icc]
    exact ⟨T.pos_of_mem_widths hk, T.le_span_of_mem_widths hk⟩
  have hrew : ∑ k ∈ T.widths, Real.sqrt (T.cardOfWidth k) =
      ∑ k ∈ T.widths, (1 / Real.sqrt k) * Real.sqrt (T.sizeOfWidth k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast T.pos_of_mem_widths hk
    have hNk : (T.sizeOfWidth k : ℝ) = (k : ℝ) * T.cardOfWidth k := by
      exact_mod_cast T.sizeOfWidth_eq_mul_cardOfWidth k
    rw [hNk, Real.sqrt_mul hk_pos.le, one_div_mul_eq_div,
      mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hk_pos).ne']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T.widths
    (fun k ↦ 1 / Real.sqrt k) (fun k ↦ Real.sqrt (T.sizeOfWidth k))
  have hsq1 : ∑ k ∈ T.widths, (1 / Real.sqrt k) ^ 2 ≤ 1 + Real.log T.span := by
    have heq : ∑ k ∈ T.widths, (1 / Real.sqrt k) ^ 2 = ∑ k ∈ T.widths, (1 : ℝ) / k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    rw [heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (harmonic_sum_le_one_add_log hL)
  have hsq2 : ∑ k ∈ T.widths, (Real.sqrt (T.sizeOfWidth k)) ^ 2 = (T.size : ℝ) := by
    have heq : ∑ k ∈ T.widths, (Real.sqrt (T.sizeOfWidth k)) ^ 2 =
        ∑ k ∈ T.widths, (T.sizeOfWidth k : ℝ) :=
      Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
    rw [heq]
    exact_mod_cast T.sum_sizeOfWidth_eq_size
  have hsum_sq : (∑ k ∈ T.widths, Real.sqrt (T.cardOfWidth k)) ^ 2 ≤
      (T.size : ℝ) * (1 + Real.log T.span) := by
    rw [hrew]
    calc (∑ k ∈ T.widths, (1 / Real.sqrt k) * Real.sqrt (T.sizeOfWidth k)) ^ 2
        ≤ (∑ k ∈ T.widths, (1 / Real.sqrt k) ^ 2) *
            (∑ k ∈ T.widths, (Real.sqrt (T.sizeOfWidth k)) ^ 2) := hcs
      _ ≤ (1 + Real.log T.span) * (T.size : ℝ) := by
          rw [hsq2]
          exact mul_le_mul_of_nonneg_right hsq1 (Nat.cast_nonneg _)
      _ = (T.size : ℝ) * (1 + Real.log T.span) := mul_comm _ _
  exact Real.le_sqrt_of_sq_le hsum_sq

/-- Query operations for the full GDSM algorithm (Theorem 3, `main.tex:273-295`): embeds
`AnchorOp` (suffix tree + `Cslib.Query.fftMul` + array steps) together with linear-time KMP
easy-case matching and suffix-tree boundary-match checks (`V_suf` / `V_pref`). -/
inductive GDSMOp (α : Type*) : Type → Type _ where
  /-- Any operation of the width-`k` anchor subroutine (`AnchorOp`). -/
  | anchor {ι : Type} (q : AnchorOp α ι) : GDSMOp α ι
  /-- Linear-time suffix-tree construction for `P` (cost `|P| + 1`). -/
  | buildSuffixTree : GDSMOp α PUnit
  /-- KMP match of `P` against a segment string `s` using precomputed prefix table `π`
  (reusing `Cslib.Algorithms.Lean.KMP.kmpSearchWithPrefix`, cost `|s| + 1`). -/
  | kmpScan (pi : Array ℕ) (s : List α) : GDSMOp α (List ℕ)
  /-- Suffix-tree check of which prefixes of `P` are suffixes of `s ∈ T_i` (cost `|s| + 1`). -/
  | sufMatch (s : List α) (len : ℕ) : GDSMOp α Bool
  /-- Suffix-tree check of which suffixes of `P` are prefixes of `s ∈ T_i` (cost `|s| + 1`). -/
  | prefMatch (s : List α) (off : ℕ) : GDSMOp α Bool

/-- Honest oracle for `GDSMOp`, answering `kmpScan` via `Cslib.Algorithms.Lean.KMP` and
boundary/anchor queries from `P`. -/
def gdsmOracle [DecidableEq α] (P : List α) : {ι : Type} → GDSMOp α ι → ι
  | _, .anchor q => anchorOracle P q
  | _, .buildSuffixTree => PUnit.unit
  | _, .kmpScan pi s => kmpSearchWithPrefix P.toArray pi s.toArray
  | _, .sufMatch s len => decide (P.take len <:+ s)
  | _, .prefMatch s off => decide (P.drop off <+: s)

/-- Cost model for `GDSMOp` (`main.tex:278-292`). -/
def gdsmWeight [DecidableEq α] (P : List α) : {ι : Type} → GDSMOp α ι → ℕ
  | _, .anchor q => anchorWeight P q
  | _, .buildSuffixTree => P.length + 1
  | _, .kmpScan _ s => s.length + 1
  | _, .sufMatch s _ => s.length + 1
  | _, .prefMatch s _ => s.length + 1

/-- Lift an `AnchorOp` computation into `GDSMOp`. -/
def liftAnchor {α : Type*} {β : Type} (p : Cslib.FreeM (AnchorOp α) β) :
    Cslib.FreeM (GDSMOp α) β :=
  p.liftM fun q ↦ Cslib.FreeM.lift (GDSMOp.anchor q)

private lemma eval_liftAnchor [DecidableEq α] {β : Type} (P : List α)
    (p : Cslib.FreeM (AnchorOp α) β) :
    (liftAnchor p).eval (gdsmOracle P) = p.eval (anchorOracle P) := by
  induction p with
  | pure a => rfl
  | lift_bind q k ih =>
    change (liftAnchor (k (anchorOracle P q))).eval (gdsmOracle P) =
      (k (anchorOracle P q)).eval (anchorOracle P)
    exact ih (anchorOracle P q)

private lemma cost_liftAnchor [DecidableEq α] {β : Type} (P : List α)
    (p : Cslib.FreeM (AnchorOp α) β) :
    (liftAnchor p).cost (gdsmOracle P) (gdsmWeight P) =
      p.cost (anchorOracle P) (anchorWeight P) := by
  induction p with
  | pure a => rfl
  | lift_bind q k ih =>
    change anchorWeight P q +
        (liftAnchor (k (anchorOracle P q))).cost (gdsmOracle P) (gdsmWeight P) =
      anchorWeight P q + (k (anchorOracle P q)).cost (anchorOracle P) (anchorWeight P)
    rw [ih (anchorOracle P q)]

/-- Run `anchorAlgo` over a list of distinct widths using `tauOpt`. -/
noncomputable def runAllWidths [DecidableEq α] (T : GDString α) (P : List α) :
    List ℕ → (Fin (T.span - P.length + 1) → ℕ) →
    Cslib.FreeM (GDSMOp α) (Fin (T.span - P.length + 1) → ℕ)
  | [], acc => pure acc
  | k :: rest, acc => do
    let acc' ← liftAnchor (anchorAlgo T P k (tauOpt T.span P.length (T.cardOfWidth k)) acc)
    runAllWidths T P rest acc'

private lemma eval_runAllWidths [DecidableEq α] {T : GDString α} {P : List α}
    (hm : 1 ≤ P.length) (ks : List ℕ) (acc : Fin (T.span - P.length + 1) → ℕ)
    (p : Fin (T.span - P.length + 1)) :
    (runAllWidths T P ks acc).eval (gdsmOracle P) p =
      acc p + (ks.map fun k ↦ matchedWidthCount T P k p.val).sum := by
  induction ks generalizing acc with
  | nil => simp [runAllWidths]
  | cons k rest ih =>
    simp only [runAllWidths, eval_bind, ih, eval_liftAnchor, lemma_anchor_correct hm,
      List.map_cons, List.sum_cons]
    omega

private lemma cost_runAllWidths_le [DecidableEq α] {T : GDString α} {P : List α}
    (hm : 1 ≤ P.length) (hmL : P.length ≤ T.span) (ks : List ℕ)
    (hks : ∀ k ∈ ks, k ∈ T.widths) (acc : Fin (T.span - P.length + 1) → ℕ) :
    (((runAllWidths T P ks acc).cost (gdsmOracle P) (gdsmWeight P) : ℕ) : ℝ) ≤
      (ks.map fun k ↦ 698 * ((T.sizeOfWidth k : ℝ) +
        Real.sqrt ((T.span : ℝ) * P.length * T.cardOfWidth k *
          (Nat.log 2 P.length + 6)))).sum := by
  induction ks generalizing acc with
  | nil => simp [runAllWidths]
  | cons k rest ih =>
    simp only [runAllWidths, cost_bind, cost_liftAnchor, eval_liftAnchor, List.map_cons,
      List.sum_cons, Nat.cast_add]
    have h1 := lemma_anchor_cost_natLog (hks k (List.mem_cons_self ..)) hm hmL acc
    have h2 := ih (fun k' hk' ↦ hks k' (List.mem_cons_of_mem _ hk'))
      ((anchorAlgo T P k (tauOpt T.span P.length (T.cardOfWidth k)) acc).eval (anchorOracle P))
    linarith

/-- Scan all strings in a segment using `Cslib.Algorithms.Lean.KMP.kmpSearchWithPrefix` to check
easy-case occurrences (`main.tex:286`). -/
def scanEasySegment [DecidableEq α] (pi : Array ℕ) :
    List (List α) → Cslib.FreeM (GDSMOp α) Bool
  | [] => pure false
  | s :: rest => do
    let occs ← Cslib.FreeM.lift (GDSMOp.kmpScan pi s)
    let r ← scanEasySegment pi rest
    return (!occs.isEmpty) || r

private lemma eval_scanEasySegment [DecidableEq α] (P : List α) (ss : List (List α)) :
    (scanEasySegment (computePrefix P.toArray) ss).eval (gdsmOracle P) = true ↔
      ∃ s ∈ ss, ∃ off, off + P.length ≤ s.length ∧ P <+: s.drop off := by
  induction ss with
  | nil => simp [scanEasySegment]
  | cons s rest ih =>
    simp only [scanEasySegment, eval_bind, eval_lift, eval_pure, gdsmOracle, Bool.or_eq_true, ih,
      List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (h | h)
      · left
        have hne : kmpSearchWithPrefix P.toArray (computePrefix P.toArray) s.toArray ≠ [] := by
          simpa using h
        obtain ⟨off, hoff⟩ := List.exists_mem_of_ne_nil _ hne
        have hspec := Cslib.Algorithms.Lean.KMP.kmpSearchWithPrefix_spec s.toArray
          (Cslib.Algorithms.Lean.KMP.computePrefix_size P.toArray)
          (Cslib.Algorithms.Lean.KMP.isPrefixTableFor_computePrefix P.toArray).2
        have hmatch := (hspec.1 off).mp hoff
        rw [Cslib.Algorithms.Lean.KMP.isMatchAt_iff_toList] at hmatch
        exact ⟨off, by simpa using hmatch.1, by simpa using hmatch.2⟩
      · exact Or.inr h
    · rintro (⟨off, hlen, hpref⟩ | h)
      · left
        have hspec := Cslib.Algorithms.Lean.KMP.kmpSearchWithPrefix_spec s.toArray
          (Cslib.Algorithms.Lean.KMP.computePrefix_size P.toArray)
          (Cslib.Algorithms.Lean.KMP.isPrefixTableFor_computePrefix P.toArray).2
        have hmatch : Cslib.Algorithms.Lean.KMP.IsMatchAt P.toArray s.toArray off := by
          rw [Cslib.Algorithms.Lean.KMP.isMatchAt_iff_toList]
          exact ⟨by simpa using hlen, by simpa using hpref⟩
        have hoff := (hspec.1 off).mpr hmatch
        have hne : kmpSearchWithPrefix P.toArray (computePrefix P.toArray) s.toArray ≠ [] :=
          List.ne_nil_of_mem hoff
        simpa using hne
      · exact Or.inr h

private lemma cost_scanEasySegment [DecidableEq α] (P : List α) (pi : Array ℕ)
    (ss : List (List α)) :
    (scanEasySegment pi ss).cost (gdsmOracle P) (gdsmWeight P) =
      (ss.map fun s ↦ s.length + 1).sum := by
  induction ss with
  | nil => simp [scanEasySegment]
  | cons s rest ih =>
    simp only [scanEasySegment, cost_bind, cost_lift, cost_pure, gdsmWeight, ih,
      List.map_cons, List.sum_cons]
    omega

/-- Scan all segments of `T` for easy-case matches (`V_easy`, `main.tex:280, 286`). -/
noncomputable def runEasyAll [DecidableEq α] (pi : Array ℕ) :
    List (GDSegment α) → Cslib.FreeM (GDSMOp α) Bool
  | [] => pure false
  | seg :: rest => do
    let b ← scanEasySegment pi seg.strings.toList
    let r ← runEasyAll pi rest
    return b || r

private lemma eval_runEasyAll [DecidableEq α] (P : List α) (segs : List (GDSegment α)) :
    (runEasyAll (computePrefix P.toArray) segs).eval (gdsmOracle P) = true ↔
      ∃ seg ∈ segs, ∃ s ∈ seg.strings, ∃ off, off + P.length ≤ s.length ∧ P <+: s.drop off := by
  induction segs with
  | nil => simp [runEasyAll]
  | cons seg rest ih =>
    simp only [runEasyAll, eval_bind, eval_pure, Bool.or_eq_true, eval_scanEasySegment, ih,
      List.mem_cons, Finset.mem_toList, exists_eq_or_imp]

private lemma cost_runEasyAll_le [DecidableEq α] (P : List α) (pi : Array ℕ)
    (segs : List (GDSegment α)) :
    (runEasyAll pi segs).cost (gdsmOracle P) (gdsmWeight P) ≤
      2 * (segs.map GDSegment.size).sum := by
  induction segs with
  | nil => simp [runEasyAll]
  | cons seg rest ih =>
    simp only [runEasyAll, cost_bind, cost_pure, cost_scanEasySegment, List.map_cons, List.sum_cons]
    have hseg : (seg.strings.toList.map fun s ↦ s.length + 1).sum ≤ 2 * seg.size := by
      have hlen : ∀ s ∈ seg.strings.toList, s.length + 1 = seg.width + 1 := by
        intro s hs
        rw [Finset.mem_toList] at hs
        rw [seg.length_eq s hs]
      rw [List.map_congr_left hlen, List.map_const', List.sum_replicate, smul_eq_mul,
        Finset.length_toList, seg.size_eq_width_mul_card, GDSegment.card_eq_strings_card]
      have hpos := seg.width_pos
      nlinarith
    omega

/-- Scan all segments to mark suffix-case (`V_suf`) and prefix-case (`V_pref`) compatibility
for every alignment `p ∈ [0, L - m]` (`main.tex:280-286`). -/
noncomputable def runSufPrefSeg [DecidableEq α] (T : GDString α) (P : List α)
    (i : Fin T.length) : List (List α) →
    (Fin (T.span - P.length + 1) → Bool × Bool) →
    Cslib.FreeM (GDSMOp α) (Fin (T.span - P.length + 1) → Bool × Bool)
  | [], acc => pure acc
  | s :: rest, acc => do
    let _ ← Cslib.FreeM.lift (GDSMOp.sufMatch s 0)
    let _ ← Cslib.FreeM.lift (GDSMOp.prefMatch s 0)
    let acc' : Fin (T.span - P.length + 1) → Bool × Bool := fun p ↦
      let sp := T.segOfPos p.val
      let tp := T.endSegOfPos P.length p.val
      let bSuf := (acc p).1 || decide (sp = i.val ∧ sp < tp ∧
        P.take (T.rightPos sp - p.val) <:+ s)
      let bPref := (acc p).2 || decide (tp = i.val ∧ sp < tp ∧
        P.drop (T.leftPos tp - p.val) <+: s)
      (bSuf, bPref)
    runSufPrefSeg T P i rest acc'

private lemma eval_runSufPrefSeg [DecidableEq α] (T : GDString α) (P : List α)
    (i : Fin T.length) (ss : List (List α))
    (acc : Fin (T.span - P.length + 1) → Bool × Bool) (p : Fin (T.span - P.length + 1)) :
    ((runSufPrefSeg T P i ss acc).eval (gdsmOracle P) p).1 =
        ((acc p).1 || decide (T.segOfPos p.val = i.val ∧
          T.segOfPos p.val < T.endSegOfPos P.length p.val ∧
          ∃ s ∈ ss, P.take (T.rightPos (T.segOfPos p.val) - p.val) <:+ s)) ∧
      ((runSufPrefSeg T P i ss acc).eval (gdsmOracle P) p).2 =
        ((acc p).2 || decide (T.endSegOfPos P.length p.val = i.val ∧
          T.segOfPos p.val < T.endSegOfPos P.length p.val ∧
          ∃ s ∈ ss, P.drop (T.leftPos (T.endSegOfPos P.length p.val) - p.val) <+: s)) := by
  induction ss generalizing acc with
  | nil => simp [runSufPrefSeg]
  | cons s rest ih =>
    simp only [runSufPrefSeg, eval_bind]
    have ⟨h1, h2⟩ := ih (fun q ↦
      ( (acc q).1 || decide (T.segOfPos q.val = i.val ∧
          T.segOfPos q.val < T.endSegOfPos P.length q.val ∧
          P.take (T.rightPos (T.segOfPos q.val) - q.val) <:+ s),
        (acc q).2 || decide (T.endSegOfPos P.length q.val = i.val ∧
          T.segOfPos q.val < T.endSegOfPos P.length q.val ∧
          P.drop (T.leftPos (T.endSegOfPos P.length q.val) - q.val) <+: s) ))
    rw [h1, h2]
    constructor
    · apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ((ha | ⟨h1', h2', h3'⟩) | ⟨h1', h2', s', hs', h3'⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨h1', h2', s, Or.inl rfl, h3'⟩
        · exact Or.inr ⟨h1', h2', s', Or.inr hs', h3'⟩
      · rintro (ha | ⟨h1', h2', s', rfl | hs', h3'⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr ⟨h1', h2', h3'⟩)
        · exact Or.inr ⟨h1', h2', s', hs', h3'⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ((ha | ⟨h1', h2', h3'⟩) | ⟨h1', h2', s', hs', h3'⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨h1', h2', s, Or.inl rfl, h3'⟩
        · exact Or.inr ⟨h1', h2', s', Or.inr hs', h3'⟩
      · rintro (ha | ⟨h1', h2', s', rfl | hs', h3'⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr ⟨h1', h2', h3'⟩)
        · exact Or.inr ⟨h1', h2', s', hs', h3'⟩

private lemma cost_runSufPrefSeg [DecidableEq α] (T : GDString α) (P : List α)
    (i : Fin T.length) (ss : List (List α))
    (acc : Fin (T.span - P.length + 1) → Bool × Bool) :
    (runSufPrefSeg T P i ss acc).cost (gdsmOracle P) (gdsmWeight P) =
      2 * (ss.map fun s ↦ s.length + 1).sum := by
  induction ss generalizing acc with
  | nil => simp [runSufPrefSeg]
  | cons s rest ih =>
    simp only [runSufPrefSeg, cost_bind, cost_lift, gdsmWeight, ih,
      List.map_cons, List.sum_cons]
    omega

/-- Scan all segments to compute `(V_suf, V_pref)` in `O(N)` operations (`main.tex:286`). -/
noncomputable def runSufPrefAll [DecidableEq α] (T : GDString α) (P : List α) :
    List (Fin T.length) → (Fin (T.span - P.length + 1) → Bool × Bool) →
    Cslib.FreeM (GDSMOp α) (Fin (T.span - P.length + 1) → Bool × Bool)
  | [], acc => pure acc
  | i :: rest, acc => do
    let acc' ← runSufPrefSeg T P i T.segments[i.val].strings.toList acc
    runSufPrefAll T P rest acc'

private lemma eval_runSufPrefAll [DecidableEq α] (T : GDString α) (P : List α)
    (is : List (Fin T.length)) (acc : Fin (T.span - P.length + 1) → Bool × Bool)
    (p : Fin (T.span - P.length + 1)) :
    (((runSufPrefAll T P is acc).eval (gdsmOracle P) p).1 = true ↔
        (acc p).1 = true ∨ ∃ i ∈ is, T.segOfPos p.val = i.val ∧
          T.segOfPos p.val < T.endSegOfPos P.length p.val ∧
          ∃ s ∈ T.segments[i.val].strings,
            P.take (T.rightPos (T.segOfPos p.val) - p.val) <:+ s) ∧
      (((runSufPrefAll T P is acc).eval (gdsmOracle P) p).2 = true ↔
        (acc p).2 = true ∨ ∃ i ∈ is, T.endSegOfPos P.length p.val = i.val ∧
          T.segOfPos p.val < T.endSegOfPos P.length p.val ∧
          ∃ s ∈ T.segments[i.val].strings,
            P.drop (T.leftPos (T.endSegOfPos P.length p.val) - p.val) <+: s) := by
  induction is generalizing acc with
  | nil => simp [runSufPrefAll]
  | cons i rest ih =>
    simp only [runSufPrefAll, eval_bind]
    have ⟨h1, h2⟩ := ih ((runSufPrefSeg T P i T.segments[i.val].strings.toList acc).eval
      (gdsmOracle P))
    have ⟨hs1, hs2⟩ := eval_runSufPrefSeg T P i T.segments[i.val].strings.toList acc p
    rw [h1, h2, hs1, hs2]
    constructor
    · simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, Finset.mem_toList]
      constructor
      · rintro ((ha | hcur) | ⟨j, hj, hrest⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨i, Or.inl rfl, hcur⟩
        · exact Or.inr ⟨j, Or.inr hj, hrest⟩
      · rintro (ha | ⟨j, rfl | hj, hcur⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr hcur)
        · exact Or.inr ⟨j, hj, hcur⟩
    · simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, Finset.mem_toList]
      constructor
      · rintro ((ha | hcur) | ⟨j, hj, hrest⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨i, Or.inl rfl, hcur⟩
        · exact Or.inr ⟨j, Or.inr hj, hrest⟩
      · rintro (ha | ⟨j, rfl | hj, hcur⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr hcur)
        · exact Or.inr ⟨j, hj, hcur⟩

private lemma cost_runSufPrefAll_le [DecidableEq α] (T : GDString α) (P : List α)
    (is : List (Fin T.length)) (acc : Fin (T.span - P.length + 1) → Bool × Bool) :
    (runSufPrefAll T P is acc).cost (gdsmOracle P) (gdsmWeight P) ≤
      4 * (is.map fun i ↦ T.segments[i.val].size).sum := by
  induction is generalizing acc with
  | nil => simp [runSufPrefAll]
  | cons i rest ih =>
    simp only [runSufPrefAll, cost_bind, cost_runSufPrefSeg, List.map_cons, List.sum_cons]
    have hseg : (T.segments[i.val].strings.toList.map fun s ↦ s.length + 1).sum ≤
        2 * T.segments[i.val].size := by
      have hlen : ∀ s ∈ T.segments[i.val].strings.toList,
          s.length + 1 = T.segments[i.val].width + 1 := by
        intro s hs
        rw [Finset.mem_toList] at hs
        rw [T.segments[i.val].length_eq s hs]
      rw [List.map_congr_left hlen, List.map_const', List.sum_replicate, smul_eq_mul,
        Finset.length_toList, T.segments[i.val].size_eq_width_mul_card,
        GDSegment.card_eq_strings_card]
      have hpos := T.segments[i.val].width_pos
      nlinarith
    have hih := ih ((runSufPrefSeg T P i T.segments[i.val].strings.toList acc).eval (gdsmOracle P))
    omega

/-- Complete executable `FreeM (GDSMOp α)` algorithm for Theorem 3 (`main`, `main.tex:273-295`). -/
noncomputable def gdsmAlgo [DecidableEq α] (T : GDString α) (P : List α) :
    Cslib.FreeM (GDSMOp α) Bool :=
  if P.length = 0 then
    pure true
  else if T.span < P.length then
    pure false
  else do
    let _ ← Cslib.FreeM.lift GDSMOp.buildSuffixTree
    let _ ← liftAnchor (arraySteps (2 * T.span + P.length))
    let pi := computePrefix P.toArray
    let easyFound ← runEasyAll pi T.segments
    let sp ← runSufPrefAll T P (List.finRange T.length) (fun _ ↦ (false, false))
    let A ← runAllWidths T P T.widths.toList (fun _ ↦ 0)
    let spanFound := (List.finRange (T.span - P.length + 1)).any fun p ↦
      (sp p).1 && (sp p).2 && (A p == fullyCoveredCount T P.length p.val)
    return easyFound || spanFound

/-- **Theorem 3 (`main`, correctness, `main.tex:273-295`)**: `gdsmAlgo T P` returns `true` iff
`P` occurs in the GD string `T`. -/
theorem theorem_gdsm_correct [DecidableEq α] (T : GDString α) (P : List α) :
    (gdsmAlgo T P).eval (gdsmOracle P) = true ↔ T.toEDString.Occurs P := by
  unfold gdsmAlgo
  by_cases hm0 : P.length = 0
  · simp only [hm0, ↓reduceIte]
    have hP : P = [] := List.eq_nil_of_length_eq_zero hm0
    subst hP
    simp [EDString.occurs_nil]
  · simp only [hm0, ↓reduceIte]
    have hm : 1 ≤ P.length := by omega
    by_cases hgt : T.span < P.length
    · simp only [hgt, ↓reduceIte, eval_pure, Bool.false_eq_true, false_iff]
      intro hocc
      obtain ⟨p, hlen, -⟩ := T.occurs_iff_exists_occursAt.mp hocc
      omega
    · simp only [hgt, ↓reduceIte]
      have hmL : P.length ≤ T.span := by omega
      simp only [eval_bind, eval_pure, Bool.or_eq_true,
        eval_runEasyAll, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      rw [T.occurs_iff_exists_occursAt]
      have hA_eq : ∀ p : Fin (T.span - P.length + 1),
          ((runAllWidths T P T.widths.toList (fun _ ↦ 0)).eval (gdsmOracle P) p) =
            matchedAnchorCount T P p.val := by
        intro p
        rw [eval_runAllWidths hm, Nat.zero_add]
        unfold matchedAnchorCount
        rw [← List.sum_toFinset _ (Finset.nodup_toList T.widths)]
        simp
      have hsp_eq : ∀ p : Fin (T.span - P.length + 1),
          (((runSufPrefAll T P (List.finRange T.length) (fun _ ↦ (false, false))).eval
              (gdsmOracle P) p).1 = true ↔ vSuf T P p.val) ∧
          (((runSufPrefAll T P (List.finRange T.length) (fun _ ↦ (false, false))).eval
              (gdsmOracle P) p).2 = true ↔ vPref T P p.val) := by
        intro p
        have ⟨h1, h2⟩ := eval_runSufPrefAll T P (List.finRange T.length)
          (fun _ ↦ (false, false)) p
        rw [h1, h2]
        simp only [Bool.false_eq_true, false_or, List.mem_finRange, true_and]
        constructor
        · unfold vSuf
          constructor
          · rintro ⟨i, hi_eq, hlt, s, hs, hsuf⟩
            have hi' : T.segOfPos p.val < T.length := hi_eq.symm ▸ i.isLt
            have hseg : T.segments[i.val] = T.segments[T.segOfPos p.val] := by
              congr 1
              exact hi_eq.symm
            exact ⟨hlt, hi', s, hseg ▸ hs, hsuf⟩
          · rintro ⟨hlt, hi, s, hs, hsuf⟩
            exact ⟨⟨T.segOfPos p.val, hi⟩, rfl, hlt, s, hs, hsuf⟩
        · unfold vPref
          constructor
          · rintro ⟨j, hj_eq, hlt, s, hs, hpref⟩
            have hj' : T.endSegOfPos P.length p.val < T.length := hj_eq.symm ▸ j.isLt
            have hseg : T.segments[j.val] = T.segments[T.endSegOfPos P.length p.val] := by
              congr 1
              exact hj_eq.symm
            exact ⟨hlt, hj', s, hseg ▸ hs, hpref⟩
          · rintro ⟨hlt, hj, s, hs, hpref⟩
            exact ⟨⟨T.endSegOfPos P.length p.val, hj⟩, rfl, hlt, s, hs, hpref⟩
      constructor
      · rintro (⟨seg, hseg, s, hs, off, hoff_le, hpref⟩ | ⟨p, _, ⟨hs1, hs2⟩, hA⟩)
        · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hseg
          set p := T.leftPos idx + off
          have hRi := T.rightPos_eq_leftPos_add_width hidx
          have hRi_le := T.rightPos_le_span hidx
          have hs_len := T.segments[idx].length_eq s hs
          have hp_len : p + P.length ≤ T.span := by omega
          have hsp : T.segOfPos p = idx := by
            rw [T.segOfPos_eq_iff (by omega) hidx]
            omega
          refine ⟨p, (occursAt_iff_four_cases hm hp_len).mpr (Or.inl ?_)⟩
          unfold vEasy
          have hidx' : idx < T.length := hidx
          rw [hsp]
          exact ⟨hidx', s, hs, by simpa [p] using hpref⟩
        · have hp_len : p.val + P.length ≤ T.span := by omega
          refine ⟨p.val, (occursAt_iff_four_cases hm hp_len).mpr (Or.inr ?_)⟩
          rw [hA_eq p] at hA
          exact ⟨(hsp_eq p).1.mp hs1, (hsp_eq p).2.mp hs2,
            (vAnchor_iff_matchedAnchorCount_eq T P p.val).mpr hA⟩
      · rintro ⟨p, hocc⟩
        have hp_len : p + P.length ≤ T.span := hocc.1
        rcases (occursAt_iff_four_cases hm hp_len).mp hocc with
          ⟨hi, s, hs, hpref⟩ | ⟨hsuf, hpref, hanc⟩
        · left
          refine ⟨T.segments[T.segOfPos p], List.getElem_mem hi, s, hs,
            p - T.leftPos (T.segOfPos p), ?_, hpref⟩
          have h1 := List.IsPrefix.length_le hpref
          rw [List.length_drop] at h1
          have h2 := T.leftPos_segOfPos_le (by omega : p < T.span)
          omega
        · right
          refine ⟨⟨p, by omega⟩, List.mem_finRange _,
            ⟨(hsp_eq ⟨p, by omega⟩).1.mpr hsuf, (hsp_eq ⟨p, by omega⟩).2.mpr hpref⟩, ?_⟩
          rw [hA_eq ⟨p, by omega⟩]
          exact (vAnchor_iff_matchedAnchorCount_eq T P p).mp hanc

/-- Helper: `1 + Real.log L ≤ 3 * Real.log L` for `L ≥ 2`. -/
private lemma one_add_log_le_three_log {L : ℕ} (hL : 2 ≤ L) :
    1 + Real.log L ≤ 3 * Real.log L := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (x := (1 / 2 : ℝ)) (by norm_num)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlogL : (1 : ℝ) / 2 ≤ Real.log L :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hL))
  linarith

/-- Helper: sum of `size` over `List.finRange` equals `T.size`. -/
private lemma finRange_sum_size_eq (T : GDString α) :
    ((List.finRange T.length).map fun i ↦ T.segments[i.val].size).sum = T.size := by
  rw [GDString.size_eq_sum_map]
  have hgen : ∀ l : List (GDSegment α),
      ((List.finRange l.length).map fun i ↦ l[i.val].size).sum =
        (l.map GDSegment.size).sum := by
    intro l
    induction l with
    | nil => simp
    | cons seg rest ih =>
      have hfin : List.finRange (seg :: rest).length =
          0 :: (List.finRange rest.length).map Fin.succ := List.finRange_succ
      rw [hfin]
      simp only [List.map_cons, Fin.val_zero, List.getElem_cons_zero, List.map_map,
        Function.comp_def, Fin.val_succ, List.getElem_cons_succ, List.sum_cons]
      exact congrArg (seg.size + ·) ih
  exact hgen T.segments

/-- **Theorem 3 (`main`, time bound, `main.tex:273-295`)**: for any GD string `T` with span
`L ≥ 2` and any solid pattern `P` with length `m ≥ 2`, `gdsmAlgo T P` runs in
`O(N + √(N L m log L log m))` operations. -/
theorem theorem_gdsm_cost [DecidableEq α] {T : GDString α} {P : List α}
    (hL : 2 ≤ T.span) (hm : 2 ≤ P.length) :
    (((gdsmAlgo T P).cost (gdsmOracle P) (gdsmWeight P) : ℕ) : ℝ) ≤
      4900 * ((T.size : ℝ) +
        Real.sqrt ((T.size : ℝ) * T.span * P.length * Real.log T.span * Real.log P.length)) := by
  unfold gdsmAlgo
  have hm0 : P.length ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  by_cases hgt : T.span < P.length
  · simp only [hgt, ↓reduceIte, cost_pure, Nat.cast_zero]
    positivity
  · simp only [hgt, ↓reduceIte]
    have hmL : P.length ≤ T.span := by omega
    simp only [cost_bind, cost_lift, cost_pure, cost_liftAnchor, cost_arraySteps, gdsmWeight,
      Nat.cast_add]
    have heasy := cost_runEasyAll_le P (computePrefix P.toArray) T.segments
    rw [← GDString.size_eq_sum_map] at heasy
    have hsp := cost_runSufPrefAll_le T P (List.finRange T.length) (fun _ ↦ (false, false))
    rw [finRange_sum_size_eq] at hsp
    have hwidths := cost_runAllWidths_le (T := T) (P := P) (by omega) hmL T.widths.toList
      (fun k hk ↦ Finset.mem_toList.mp hk) (fun _ ↦ 0)
    have hwidths_finset :
        (T.widths.toList.map fun k ↦
          698 * ((T.sizeOfWidth k : ℝ) +
            Real.sqrt ((T.span : ℝ) * P.length * T.cardOfWidth k *
              (Nat.log 2 P.length + 6)))).sum =
        ∑ k ∈ T.widths, 698 * ((T.sizeOfWidth k : ℝ) +
          Real.sqrt ((T.span : ℝ) * P.length * T.cardOfWidth k *
            (Nat.log 2 P.length + 6))) := by
      rw [← List.sum_toFinset _ (Finset.nodup_toList T.widths)]
      simp
    rw [hwidths_finset, ← Finset.mul_sum, Finset.sum_add_distrib] at hwidths
    have hsum_Nk : ∑ k ∈ T.widths, (T.sizeOfWidth k : ℝ) = T.size := by
      exact_mod_cast T.sum_sizeOfWidth_eq_size
    have hsum_sqrt :
        ∑ k ∈ T.widths, Real.sqrt ((T.span : ℝ) * P.length * T.cardOfWidth k *
            (Nat.log 2 P.length + 6)) =
        Real.sqrt ((T.span : ℝ) * P.length * (Nat.log 2 P.length + 6)) *
          ∑ k ∈ T.widths, Real.sqrt (T.cardOfWidth k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    rw [hsum_Nk, hsum_sqrt] at hwidths
    have hcs := sum_sqrt_cardOfWidth_le (T := T) (by omega)
    have hlogL := one_add_log_le_three_log hL
    have hlogm := natLog_add_six_le_realLog hm
    have hlogL_nn : 0 ≤ Real.log T.span :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T.span))
    have hlogm_nn : 0 ≤ Real.log P.length :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P.length))
    have hsqrt_prod :
        Real.sqrt ((T.span : ℝ) * P.length * (Nat.log 2 P.length + 6)) *
            ∑ k ∈ T.widths, Real.sqrt (T.cardOfWidth k) ≤
        7 * Real.sqrt ((T.size : ℝ) * T.span * P.length * Real.log T.span * Real.log P.length) := by
      calc Real.sqrt ((T.span : ℝ) * P.length * (Nat.log 2 P.length + 6)) *
              ∑ k ∈ T.widths, Real.sqrt (T.cardOfWidth k)
          ≤ Real.sqrt ((T.span : ℝ) * P.length * (Nat.log 2 P.length + 6)) *
              Real.sqrt ((T.size : ℝ) * (1 + Real.log T.span)) :=
            mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
        _ = Real.sqrt (((T.span : ℝ) * P.length * (Nat.log 2 P.length + 6)) *
              ((T.size : ℝ) * (1 + Real.log T.span))) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ ≤ Real.sqrt (49 * ((T.size : ℝ) * T.span * P.length *
              Real.log T.span * Real.log P.length)) := by
            refine Real.sqrt_le_sqrt ?_
            have hlogm' : (Nat.log 2 P.length : ℝ) + 6 ≤ 14 * Real.log P.length := by
              simpa using hlogm
            have h49 : ((Nat.log 2 P.length : ℝ) + 6) * (1 + Real.log T.span) ≤
                49 * (Real.log T.span * Real.log P.length) := by
              calc ((Nat.log 2 P.length : ℝ) + 6) * (1 + Real.log T.span)
                  ≤ (14 * Real.log P.length) * (3 * Real.log T.span) :=
                    mul_le_mul hlogm' hlogL (by positivity) (by positivity)
                _ = 42 * (Real.log T.span * Real.log P.length) := by ring
                _ ≤ 49 * (Real.log T.span * Real.log P.length) := by nlinarith
            calc ((T.span : ℝ) * P.length * (Nat.log 2 P.length + 6)) *
                    ((T.size : ℝ) * (1 + Real.log T.span))
                = ((T.size : ℝ) * T.span * P.length) *
                    (((Nat.log 2 P.length : ℝ) + 6) * (1 + Real.log T.span)) := by ring
              _ ≤ ((T.size : ℝ) * T.span * P.length) *
                    (49 * (Real.log T.span * Real.log P.length)) := by gcongr
              _ = 49 * ((T.size : ℝ) * T.span * P.length *
                    Real.log T.span * Real.log P.length) := by ring
        _ = 7 * Real.sqrt ((T.size : ℝ) * T.span * P.length *
              Real.log T.span * Real.log P.length) := by
            rw [Real.sqrt_mul (by norm_num), show (49 : ℝ) = 7 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    have hLN : (T.span : ℝ) ≤ T.size := by exact_mod_cast T.span_le_size
    have hmN : (P.length : ℝ) ≤ T.size := by exact_mod_cast hmL.trans T.span_le_size
    have h1N : (1 : ℝ) ≤ T.size := by exact_mod_cast (by omega : 1 ≤ T.span).trans T.span_le_size
    have heasyR : (((runEasyAll (computePrefix P.toArray) T.segments).cost
        (gdsmOracle P) (gdsmWeight P) : ℕ) : ℝ) ≤ 2 * T.size := by exact_mod_cast heasy
    have hspR : (((runSufPrefAll T P (List.finRange T.length) (fun _ ↦ (false, false))).cost
        (gdsmOracle P) (gdsmWeight P) : ℕ) : ℝ) ≤ 4 * T.size := by exact_mod_cast hsp
    push_cast
    linarith

/-- **Theorem 3 (`main`, `Õ(N √m)` bound, `main.tex:294`)**: using `L ≤ N`, the running time is
bounded by `O(N √(m log N log m)) = Õ(N √m)` for `2 ≤ L` and `2 ≤ m`. -/
theorem theorem_gdsm_cost_tildeO [DecidableEq α] {T : GDString α} {P : List α}
    (hL : 2 ≤ T.span) (hm : 2 ≤ P.length) :
    (((gdsmAlgo T P).cost (gdsmOracle P) (gdsmWeight P) : ℕ) : ℝ) ≤
      14700 * ((T.size : ℝ) *
        Real.sqrt ((P.length : ℝ) * Real.log T.size * Real.log P.length)) := by
  have h1 := theorem_gdsm_cost hL hm
  have hLN : (T.span : ℝ) ≤ T.size := by exact_mod_cast T.span_le_size
  have hLpos : (0 : ℝ) < T.span := by positivity
  have hlog_mono : Real.log T.span ≤ Real.log T.size := Real.log_le_log hLpos hLN
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (x := (1 / 2 : ℝ)) (by norm_num)
    rw [one_div, Real.log_inv] at h
    linarith
  have h2N : (2 : ℝ) ≤ T.size := by
    exact_mod_cast (by omega : 2 ≤ T.span).trans T.span_le_size
  have hlogN_ge : (1 : ℝ) / 2 ≤ Real.log T.size :=
    hlog2.trans (Real.log_le_log (by norm_num) h2N)
  have hlogm_ge : (1 : ℝ) / 2 ≤ Real.log P.length :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hm))
  have hm_ge : (2 : ℝ) ≤ P.length := by exact_mod_cast hm
  have hsqrt_ge : (1 : ℝ) / 2 ≤
      Real.sqrt ((P.length : ℝ) * Real.log T.size * Real.log P.length) := by
    have h12 : (1 : ℝ) ≤ (P.length : ℝ) * Real.log T.size := by nlinarith
    have hprod : (1 / 2 : ℝ) ^ 2 ≤ (P.length : ℝ) * Real.log T.size * Real.log P.length := by
      nlinarith
    exact (Real.sqrt_sq (by norm_num)).symm.trans_le (Real.sqrt_le_sqrt hprod)
  have hsqrt_le :
      Real.sqrt ((T.size : ℝ) * T.span * P.length * Real.log T.span * Real.log P.length) ≤
        (T.size : ℝ) * Real.sqrt ((P.length : ℝ) * Real.log T.size * Real.log P.length) := by
    have hmul : (T.size : ℝ) * T.span * P.length * Real.log T.span * Real.log P.length ≤
        (T.size : ℝ) ^ 2 * ((P.length : ℝ) * Real.log T.size * Real.log P.length) := by
      have hlogL_nn : 0 ≤ Real.log T.span :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T.span))
      calc (T.size : ℝ) * T.span * P.length * Real.log T.span * Real.log P.length
          ≤ (T.size : ℝ) * T.size * P.length * Real.log T.size * Real.log P.length := by gcongr
        _ = (T.size : ℝ) ^ 2 * ((P.length : ℝ) * Real.log T.size * Real.log P.length) := by ring
    calc Real.sqrt ((T.size : ℝ) * T.span * P.length * Real.log T.span * Real.log P.length)
        ≤ Real.sqrt ((T.size : ℝ) ^ 2 *
            ((P.length : ℝ) * Real.log T.size * Real.log P.length)) := Real.sqrt_le_sqrt hmul
      _ = Real.sqrt ((T.size : ℝ) ^ 2) *
            Real.sqrt ((P.length : ℝ) * Real.log T.size * Real.log P.length) :=
          Real.sqrt_mul (by positivity) _
      _ = (T.size : ℝ) * Real.sqrt ((P.length : ℝ) * Real.log T.size * Real.log P.length) := by
          rw [Real.sqrt_sq (Nat.cast_nonneg _)]
  have hN_nn : (0 : ℝ) ≤ T.size := by positivity
  nlinarith

end TheoremMain

end Papers.arxiv_2607_08566
