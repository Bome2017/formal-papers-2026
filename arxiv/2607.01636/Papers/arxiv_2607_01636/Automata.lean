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

public import Cslib.Computability.Languages.MyhillNerode
public import Papers.arxiv_2607_01636.Defs
public import Papers.arxiv_2607_01636.Marked
import Mathlib.Data.Finset.Max

/-!
# DAWGs via Myhill–Nerode, Suffix-Tree Weiner Links, and Subtree Isomorphism

This module formalizes the automata-theoretic and suffix-tree foundations of Section 5 of
`arXiv:2607.01636`:

* `HasUniqueEndSentinel`: strings ending in a unique terminal symbol (covering both `T^R = #S^R$`
  and `S^R$`).
* Connection to `Cslib.Computability.Languages.MyhillNerode`: for any string `U` with a unique
  end sentinel, the Myhill–Nerode congruence of `substrLanguage U` coincides on substrings with
  end-position equivalence (`nerodeCongruence_iff_endPositions_eq`), so the live states of
  `Language.NerodeCongruenceDA (substrLanguage U)` form the canonical DAWG (`BlumerEtAl1985`).
* Primary and secondary DAWG edges (`IsPrimaryDAWGEdge`, `IsSecondaryDAWGEdge`).
* Explicit suffix-tree nodes (`IsExplicitSTNode`), hard and soft Weiner links (`IsHardWeinerLink`,
  `IsSoftWeinerLink`), and **Lemma 4** (`lem:weiner-dawg`, `weinerLink_corresponds_dawg`).
* Rooted edge-labeled suffix-tree subtrees (`SuffixSubtreeNode`, `SuffixSubtreeEdge`) and their
  label-preserving isomorphisms (`SuffixSubtreeIso`), proving that subtree isomorphism on explicit
  internal nodes coincides with end-position / left-closure equivalence (`NarisawaEtAl2017`).
-/

public section

namespace Papers.arxiv_2607_01636

open Cslib Cslib.Automata

section OrderFreeDAWG

variable {α : Type}

/-- The language of all substrings of `U`. -/
def substrLanguage (U : List α) : Language α :=
  { x | IsSubstr U x }

/-- `U` ends with a terminal character `sentinel` that occurs nowhere else in `U`. -/
def HasUniqueEndSentinel (U : List α) (sentinel : α) : Prop :=
  ∃ P : List α, sentinel ∉ P ∧ U = P ++ [sentinel]

/-- Unfolding characterization of `HasUniqueEndSentinel`. -/
theorem hasUniqueEndSentinel_iff {U : List α} {sentinel : α} :
    HasUniqueEndSentinel U sentinel ↔ ∃ P : List α, sentinel ∉ P ∧ U = P ++ [sentinel] := by rfl

/-- Every marked string `T = $S#` has unique end sentinel `hash`. -/
theorem IsMarkedString.hasUniqueEndSentinel {S T : List α} {dollar hash : α}
    (h : IsMarkedString S dollar hash T) : HasUniqueEndSentinel T hash := by
  refine ⟨dollar :: S, ?_, h.eq_marked⟩
  simp only [List.mem_cons, not_or]
  exact ⟨h.dollar_ne_hash.symm, h.hash_not_mem⟩

/-- The reversal `T^R = #S^R$` of a marked string has unique end sentinel `dollar`. -/
theorem IsMarkedString.hasUniqueEndSentinel_reverse {S T : List α} {dollar hash : α}
    (h : IsMarkedString S dollar hash T) : HasUniqueEndSentinel T.reverse dollar :=
  h.isMarkedString_reverse.hasUniqueEndSentinel

/-- `revDollar S dollar = S^R$` has unique end sentinel `dollar` when `dollar ∉ S`. -/
theorem hasUniqueEndSentinel_revDollar {S : List α} {dollar : α} (hd : dollar ∉ S) :
    HasUniqueEndSentinel (revDollar S dollar) dollar :=
  ⟨S.reverse, by simpa using hd, revDollar_eq S dollar⟩

/-- `U` is non-empty when it has a unique end sentinel. -/
theorem HasUniqueEndSentinel.ne_nil {U : List α} {sentinel : α}
    (h : HasUniqueEndSentinel U sentinel) : U ≠ [] := by
  rcases h with ⟨P, _, rfl⟩; simp

/-- The last character of `U` is `sentinel`. -/
theorem HasUniqueEndSentinel.getElem_last {U : List α} {sentinel : α}
    (h : HasUniqueEndSentinel U sentinel) :
    U[U.length - 1]'(by have := List.length_pos_iff.mpr h.ne_nil; omega) = sentinel := by
  rcases h with ⟨P, _, rfl⟩
  have hle : P.length ≤ (P ++ [sentinel]).length - 1 := by simp
  rw [List.getElem_append_right hle]
  simp

/-- No index strictly before `U.length - 1` holds `sentinel`. -/
theorem HasUniqueEndSentinel.getElem_ne_of_lt_last {U : List α} {sentinel : α}
    (h : HasUniqueEndSentinel U sentinel) {i : ℕ} (hi : i < U.length - 1) :
    U[i]'(by omega) ≠ sentinel := by
  rcases h with ⟨P, hnot, rfl⟩
  have hiP : i < P.length := by simp at hi; omega
  rw [List.getElem_append_left hiP]
  intro heq
  exact hnot (heq ▸ List.getElem_mem hiP)

private theorem getElem_of_prefix {u v : List α} (h : u <+: v) {k : ℕ} (hk : k < u.length) :
    u[k]'hk = v[k]'(lt_of_lt_of_le hk h.length_le) := by
  obtain ⟨r, rfl⟩ := h
  exact (List.getElem_append_left hk).symm

private theorem getElem_last_of_suffix {u v : List α} (hu : u ≠ []) (h : u <:+ v) :
    u[u.length - 1]'(by have := List.length_pos_iff.mpr hu; omega) =
      v[v.length - 1]'(by have := List.length_pos_iff.mpr hu; have := h.length_le; omega) := by
  obtain ⟨p, rfl⟩ := h
  have hpos : 0 < u.length := List.length_pos_iff.mpr hu
  rw [List.getElem_append_right (by simp; omega)]
  congr 1; simp; omega

/-- Every live state of the DAWG of `U` (non-dead state of `Language.NerodeCongruenceDA`),
bundled as a clean extensional structure over `(substrLanguage U).NerodeQuotient`. -/
@[ext]
structure DAWGState (U : List α) where
  /-- The Myhill–Nerode equivalence class in `(substrLanguage U).NerodeQuotient`. -/
  quot : (substrLanguage U).NerodeQuotient
  /-- Witness that this equivalence class contains a substring of `U`. -/
  isLive : ∃ x, IsSubstr U x ∧ (⟦x⟧ : (substrLanguage U).NerodeQuotient) = quot

/-- Canonical DAWG state containing a substring `x` of `U`. -/
def dawgStateOf (U x : List α) (hx : IsSubstr U x) : DAWGState U :=
  ⟨⟦x⟧, x, hx, rfl⟩

/-- A DAWG edge `u →[a] v` in `DAWG(U)` (matching `Language.NerodeCongruenceDA`). -/
def DAWGEdge (U : List α) (u v : DAWGState U) (a : α) : Prop :=
  ((substrLanguage U).NerodeCongruenceDA).tr u.quot a = v.quot

/-- On substrings `x` and `x ++ [a]` of `U`, there is a DAWG edge labeled `a` from `[x]` to
`[x ++ [a]]`. -/
theorem dawgEdge_of_append {U x : List α} {a : α}
    (hx : IsSubstr U x) (hxa : IsSubstr U (x ++ [a])) :
    DAWGEdge U (dawgStateOf U x hx) (dawgStateOf U (x ++ [a]) hxa) a := by
  rfl

end OrderFreeDAWG

section EndSentinelAndDAWG

variable {α : Type} [DecidableEq α] {U : List α} {sentinel : α}

/-- Every occurrence of a non-empty suffix `U.drop j` (`j < U.length`) in `U` ends at `U.length`. -/
theorem HasUniqueEndSentinel.append_drop_isSubstr_iff (h : HasUniqueEndSentinel U sentinel)
    {x : List α} {j : ℕ} (hj : j < U.length) :
    IsSubstr U (x ++ U.drop j) ↔ j ∈ endPositions U x := by
  constructor
  · intro hsub
    obtain ⟨i, hi⟩ := isSubstr_iff_startPositions_nonempty.mp hsub
    have hlen := startPositions_le_length hi
    simp only [List.length_append, List.length_drop] at hlen
    have hpre := (mem_startPositions_iff.mp hi).2
    have hld : (U.drop j).length = U.length - j := List.length_drop
    have hpos_drop : 0 < (U.drop j).length := by omega
    set k := x.length + ((U.drop j).length - 1)
    have hk_lt : k < (x ++ U.drop j).length := by simp only [k, List.length_append]; omega
    have hget_pre := getElem_of_prefix hpre hk_lt
    have hget_lhs : (x ++ U.drop j)[k]'hk_lt = sentinel := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      have hidx : k - x.length = (U.drop j).length - 1 := by omega
      have h1 : (U.drop j)[k - x.length]'(by omega) =
          (U.drop j)[(U.drop j).length - 1]'(by omega) := by simp only [hidx]
      rw [h1, List.getElem_drop]
      have hidx_j : j + ((U.drop j).length - 1) = U.length - 1 := by omega
      simp only [hidx_j, h.getElem_last]
    rw [hget_lhs, List.getElem_drop] at hget_pre
    have hidx_i : i + k = U.length - 1 := by
      by_contra hne
      have hlt_last : i + k < U.length - 1 := by omega
      exact h.getElem_ne_of_lt_last hlt_last hget_pre.symm
    have hix_eq : i + x.length = j := by omega
    have hxi : i ∈ startPositions U x := startPositions_prefix_subset (List.prefix_append x _) hi
    rw [← hix_eq]
    exact mem_startPositions_iff_add_mem_endPositions.mp hxi
  · intro hj_mem
    have hge := endPositions_ge_length hj_mem
    have hi : j - x.length ∈ startPositions U x := by
      rw [mem_startPositions_iff_add_mem_endPositions, Nat.sub_add_cancel hge]
      exact hj_mem
    have hpre := (mem_startPositions_iff.mp hi).2
    have htake : (U.drop (j - x.length)).take x.length = x :=
      (List.prefix_iff_eq_take.mp hpre).symm
    have hdrop : (U.drop (j - x.length)).drop x.length = U.drop j := by
      rw [List.drop_drop, Nat.sub_add_cancel hge]
    have heq : x ++ U.drop j = U.drop (j - x.length) := by
      calc x ++ U.drop j
          = (U.drop (j - x.length)).take x.length ++ (U.drop (j - x.length)).drop x.length := by
            rw [htake, hdrop]
        _ = U.drop (j - x.length) := List.take_append_drop _ _
    rw [heq]
    exact (List.drop_suffix (j - x.length) U).isInfix

/-- Substring right-extension characterization via `endPositions`. -/
theorem append_isSubstr_iff_exists_endPos (U x z : List α) :
    IsSubstr U (x ++ z) ↔ ∃ j ∈ endPositions U x, z <+: U.drop j := by
  constructor
  · intro hxz
    obtain ⟨i, hi⟩ := isSubstr_iff_startPositions_nonempty.mp hxz
    have hxi : i ∈ startPositions U x := startPositions_prefix_subset (List.prefix_append x z) hi
    refine ⟨i + x.length, mem_startPositions_iff_add_mem_endPositions.mp hxi, ?_⟩
    obtain ⟨r, hr⟩ := (mem_startPositions_iff.mp hi).2
    refine ⟨r, ?_⟩
    have hdrop := congrArg (List.drop x.length) hr
    rw [List.append_assoc, List.drop_left, List.drop_drop] at hdrop
    exact hdrop
  · rintro ⟨j, hj, ⟨r, hr⟩⟩
    have hge := endPositions_ge_length hj
    have hjle := (mem_endPositions_iff.mp hj).1
    have hi : j - x.length ∈ startPositions U x := by
      rw [mem_startPositions_iff_add_mem_endPositions, Nat.sub_add_cancel hge]
      exact hj
    have hpre := (mem_startPositions_iff.mp hi).2
    have htake : (U.drop (j - x.length)).take x.length = x :=
      (List.prefix_iff_eq_take.mp hpre).symm
    have hdrop : (U.drop (j - x.length)).drop x.length = U.drop j := by
      rw [List.drop_drop, Nat.sub_add_cancel hge]
    refine isSubstr_iff_startPositions_nonempty.mpr
      ⟨j - x.length, mem_startPositions_iff.mpr ⟨by omega, r, ?_⟩⟩
    calc x ++ z ++ r = x ++ (z ++ r) := List.append_assoc x z r
      _ = (U.drop (j - x.length)).take x.length ++ (U.drop (j - x.length)).drop x.length := by
          rw [htake, hdrop, hr]
      _ = U.drop (j - x.length) := List.take_append_drop _ _

/-- **Myhill–Nerode = EndPos equivalence on `U`**: For any string `U` with a unique end sentinel,
two substrings of `U` are equivalent under `Cslib`'s `Language.NerodeCongruence (substrLanguage U)`
if and only if they have the same ending-position set `endPositions U`. -/
theorem HasUniqueEndSentinel.nerodeCongruence_iff_endPositions_eq
    (h : HasUniqueEndSentinel U sentinel) {x y : List α}
    (hx : IsSubstr U x) (hy : IsSubstr U y) :
    ((substrLanguage U).NerodeCongruence).r x y ↔ endPositions U x = endPositions U y := by
  constructor
  · intro hner
    ext j
    rcases lt_or_ge j U.length with hj | hj
    · rw [← h.append_drop_isSubstr_iff hj, ← h.append_drop_isSubstr_iff hj]
      exact hner (U.drop j)
    · rcases eq_or_lt_of_le hj with rfl | hgt
      · have hnil_iff : x = [] ↔ y = [] := by
          have h1 : ∀ w : List α, IsSubstr U (w ++ U) ↔ w = [] := by
            intro w
            constructor
            · intro hsub
              have hlen := hsub.length_le
              simp only [List.length_append] at hlen
              exact List.eq_nil_of_length_eq_zero (by omega)
            · rintro rfl; simp
          have := hner U
          change IsSubstr U (x ++ U) ↔ IsSubstr U (y ++ U) at this
          rwa [h1 x, h1 y] at this
        rcases eq_or_ne x [] with rfl | hxne
        · have hy0 : y = [] := hnil_iff.mp rfl
          subst hy0; rfl
        · have hyne : y ≠ [] := fun hy0 ↦ hxne (hnil_iff.mpr hy0)
          have hlast_iff : ∀ w : List α, IsSubstr U w → w ≠ [] →
              (U.length ∈ endPositions U w ↔ ∀ k < U.length, k ∉ endPositions U w) := by
            intro w hw hwne
            constructor
            · intro hU k hk hk_mem
              have hge_U := endPositions_ge_length hU
              have hge_k := endPositions_ge_length hk_mem
              have hpos_w : 0 < w.length := List.length_pos_iff.mpr hwne
              have hsuf_U : w <:+ U := by
                have := (mem_endPositions_iff.mp hU).2
                rwa [List.take_length] at this
              have hlast_w : w[w.length - 1]'(by omega) = sentinel :=
                (getElem_last_of_suffix hwne hsuf_U).trans h.getElem_last
              have hi_k : k - w.length ∈ startPositions U w := by
                rw [mem_startPositions_iff_add_mem_endPositions, Nat.sub_add_cancel hge_k]
                exact hk_mem
              have hget_k := getElem_of_prefix (mem_startPositions_iff.mp hi_k).2
                (by omega : w.length - 1 < w.length)
              rw [List.getElem_drop] at hget_k
              have hidx_k : k - w.length + (w.length - 1) = k - 1 := by omega
              have hsent_k : U[k - 1]'(by omega) = sentinel := by
                have := hget_k.symm.trans hlast_w
                simpa only [hidx_k] using this
              exact h.getElem_ne_of_lt_last (by omega) hsent_k
            · intro hnone
              obtain ⟨i, hi⟩ := isSubstr_iff_startPositions_nonempty.mp hw
              have hj_mem := mem_startPositions_iff_add_mem_endPositions.mp hi
              have hj_le := (mem_endPositions_iff.mp hj_mem).1
              rcases lt_or_eq_of_le hj_le with hlt | heq
              · exact (hnone _ hlt hj_mem).elim
              · exact heq ▸ hj_mem
          rw [hlast_iff x hx hxne, hlast_iff y hy hyne]
          refine forall_congr' fun k ↦ forall_congr' fun hk ↦ ?_
          rw [← h.append_drop_isSubstr_iff hk, ← h.append_drop_isSubstr_iff hk]
          exact not_congr (hner (U.drop k))
      · constructor
        · intro hm; have := (mem_endPositions_iff.mp hm).1; omega
        · intro hm; have := (mem_endPositions_iff.mp hm).1; omega
  · intro heq z
    change IsSubstr U (x ++ z) ↔ IsSubstr U (y ++ z)
    rw [append_isSubstr_iff_exists_endPos, append_isSubstr_iff_exists_endPos, heq]

/-- Two substrings with equal `endPositions` have the exact same `leftClosure`. -/
theorem leftClosure_eq_of_endPositions_eq {x y : List α} (hx : IsSubstr U x) (hy : IsSubstr U y)
    (heq : endPositions U x = endPositions U y) : leftClosure U x = leftClosure U y := by
  have hocc : occ U x = occ U y := by
    rw [← card_endPositions_eq_occ, ← card_endPositions_eq_occ, heq]
  obtain ⟨i, hi⟩ := isSubstr_iff_startPositions_nonempty.mp hx
  have hjx : i + x.length ∈ endPositions U x := mem_startPositions_iff_add_mem_endPositions.mp hi
  have hjy : i + x.length ∈ endPositions U y := heq ▸ hjx
  have hxsuf : x <:+ U.take (i + x.length) := (mem_endPositions_iff.mp hjx).2
  have hysuf : y <:+ U.take (i + x.length) := (mem_endPositions_iff.mp hjy).2
  have hcomp : x <:+ y ∨ y <:+ x := by
    set W := (U.take (i + x.length)).reverse
    have hrx : x.reverse <+: W := List.reverse_prefix.mpr (by simpa [W] using hxsuf)
    have hry : y.reverse <+: W := List.reverse_prefix.mpr (by simpa [W] using hysuf)
    rw [List.prefix_iff_eq_take] at hrx hry
    rcases le_total x.length y.length with hle | hle
    · left
      have hp : x.reverse <+: y.reverse := by
        rw [List.prefix_iff_eq_take, hry, List.take_take,
          Nat.min_eq_left (by simp [hle]), ← hrx]
      exact List.reverse_prefix.mp (by simpa using hp)
    · right
      have hp : y.reverse <+: x.reverse := by
        rw [List.prefix_iff_eq_take, hrx, List.take_take,
          Nat.min_eq_left (by simp [hle]), ← hry]
      exact List.reverse_prefix.mp (by simpa using hp)
  have hstep : ∀ u v : List α, IsSubstr U u → IsSubstr U v → u <:+ v → occ U u = occ U v →
      leftClosure U u = leftClosure U v := by
    intro u v hu hv huv ho
    have hv_suf : v <:+ leftClosure U u := suffix_leftClosure_of_mem hu hv huv ho.symm
    have hlu_suf : leftClosure U u <:+ leftClosure U v :=
      suffix_leftClosure_of_mem hv (isSubstr_leftClosure hu) hv_suf
        ((occ_leftClosure hu).trans ho)
    have hlv_suf : leftClosure U v <:+ leftClosure U u :=
      suffix_leftClosure_of_mem hu (isSubstr_leftClosure hv) (huv.trans (suffix_leftClosure hv))
        ((occ_leftClosure hv).trans ho.symm)
    exact List.IsSuffix.eq_of_length hlu_suf (le_antisymm hlu_suf.length_le hlv_suf.length_le)
  rcases hcomp with hxy | hyx
  · exact hstep x y hx hy hxy hocc
  · exact (hstep y x hy hx hyx hocc.symm).symm

/-- Equality of DAWG states for substrings of `U` with a unique end sentinel is equivalent to
equality of their `endPositions`. -/
theorem HasUniqueEndSentinel.dawgStateOf_eq_iff (h : HasUniqueEndSentinel U sentinel)
    {x y : List α} (hx : IsSubstr U x) (hy : IsSubstr U y) :
    dawgStateOf U x hx = dawgStateOf U y hy ↔ endPositions U x = endPositions U y := by
  constructor
  · intro heq
    have hq : (⟦x⟧ : (substrLanguage U).NerodeQuotient) = ⟦y⟧ := congrArg DAWGState.quot heq
    exact (h.nerodeCongruence_iff_endPositions_eq hx hy).mp (Quotient.exact hq)
  · intro heq
    apply DAWGState.ext
    exact Quotient.sound ((h.nerodeCongruence_iff_endPositions_eq hx hy).mpr heq)

/-- The longest string `str(v)` represented by a DAWG state `v` of `U` (defined as `leftClosure U`
on any representative of `v`). -/
noncomputable def dawgStr (U : List α) (v : DAWGState U) : List α :=
  leftClosure U (Classical.choose v.isLive)

/-- For any substring `x` of `U` (with unique end sentinel), `dawgStr U (dawgStateOf U x hx)` is
equal to `leftClosure U x`. -/
theorem HasUniqueEndSentinel.dawgStr_dawgStateOf (h : HasUniqueEndSentinel U sentinel)
    {x : List α} (hx : IsSubstr U x) :
    dawgStr U (dawgStateOf U x hx) = leftClosure U x := by
  unfold dawgStr
  set y := Classical.choose (dawgStateOf U x hx).isLive
  have hy := Classical.choose_spec (dawgStateOf U x hx).isLive
  have heq : endPositions U y = endPositions U x :=
    (h.dawgStateOf_eq_iff hy.1 hx).mp (DAWGState.ext hy.2)
  exact leftClosure_eq_of_endPositions_eq hy.1 hx heq

/-- Primary DAWG edge (`BlumerEtAl1985`, `BlumerEtAl1987`): `|str(v)| = |str(u)| + 1`. -/
def IsPrimaryDAWGEdge (U : List α) (u v : DAWGState U) (a : α) : Prop :=
  DAWGEdge U u v a ∧ (dawgStr U v).length = (dawgStr U u).length + 1

/-- Secondary DAWG edge (`BlumerEtAl1985`, `BlumerEtAl1987`): `|str(v)| > |str(u)| + 1`. -/
def IsSecondaryDAWGEdge (U : List α) (u v : DAWGState U) (a : α) : Prop :=
  DAWGEdge U u v a ∧ (dawgStr U u).length + 1 < (dawgStr U v).length

/-! ## Explicit Suffix-Tree Nodes, Weiner Links, and Lemma 4 (`lem:weiner-dawg`) -/

section SuffixTreeAndWeinerLinks

variable {S T : List α} {dollar hash : α}

/-- An explicit node (root, internal branching node, or leaf) of the suffix tree of `T`:
either a right-maximal substring or a non-empty suffix of `T`. -/
def IsExplicitSTNode (T w : List α) : Prop :=
  IsSubstr T w ∧ (IsRightMaximal T w ∨ (w ≠ [] ∧ w <:+ T))

/-- Unfolding characterization of `IsExplicitSTNode`. -/
theorem isExplicitSTNode_iff {T w : List α} :
    IsExplicitSTNode T w ↔ IsSubstr T w ∧ (IsRightMaximal T w ∨ (w ≠ [] ∧ w <:+ T)) := by rfl

/-- Every maximal repeat of `T` is an explicit suffix-tree node. -/
theorem IsMaximalRepeat.isExplicitSTNode {T w : List α} (hw : IsMaximalRepeat T w) :
    IsExplicitSTNode T w :=
  ⟨hw.isSubstr, Or.inl hw.rightMaximal⟩

/-- On `T = $S#`, `rightClosure T x = x` iff `x` is an explicit suffix-tree node of `T`. -/
theorem IsMarkedString.rightClosure_eq_self_iff_isExplicitSTNode
    (h : IsMarkedString S dollar hash T) {x : List α} (hx : IsSubstr T x) :
    rightClosure T x = x ↔ IsExplicitSTNode T x := by
  constructor
  · intro hrc
    refine ⟨hx, ?_⟩
    have hocc_pos : 0 < occ T x := isSubstr_iff_occ_pos.mp hx
    rcases lt_or_ge (occ T x) 2 with h1 | h2
    · right
      have hocc1 : occ T x = 1 := by omega
      have hxne : x ≠ [] := by
        intro hnil; subst hnil; rw [occ_nil] at hocc1; have := h.two_le_length; omega
      refine ⟨hxne, ?_⟩
      obtain ⟨i, hi⟩ := isSubstr_iff_startPositions_nonempty.mp hx
      have hpre_drop : x <+: T.drop i := (mem_startPositions_iff.mp hi).2
      have hsub_drop : IsSubstr T (T.drop i) := (List.drop_suffix i T).isInfix
      have hocc_drop : occ T (T.drop i) = occ T x := by
        have hle1 : occ T (T.drop i) ≤ occ T x := occ_le_of_prefix hpre_drop
        have hpos1 : 0 < occ T (T.drop i) := isSubstr_iff_occ_pos.mp hsub_drop
        omega
      have hle_len := length_le_length_rightClosure hx hsub_drop hpre_drop hocc_drop
      rw [hrc] at hle_len
      have heq_drop : x = T.drop i :=
        List.IsPrefix.eq_of_length hpre_drop (le_antisymm hpre_drop.length_le hle_len)
      rw [heq_drop]
      exact List.drop_suffix i T
    · left
      have hrm := h.isRightMaximal_rightClosure h2
      rwa [hrc] at hrm
  · rintro ⟨_, hrm | ⟨hxne, hsuf⟩⟩
    · exact rightClosure_eq_self_of_isRightMaximal hrm
    · have hpre := prefix_rightClosure hx
      obtain ⟨v, hv⟩ := hpre
      cases v with
      | nil => simpa using hv.symm
      | cons c v' =>
        exfalso
        have hrc_sub := isSubstr_rightClosure hx
        obtain ⟨i, hi⟩ := isSubstr_iff_startPositions_nonempty.mp hrc_sub
        have hlen_rc := startPositions_le_length hi
        rw [← hv, List.length_append, List.length_cons] at hlen_rc
        have hix : i ∈ startPositions T x :=
          startPositions_prefix_subset (hv ▸ List.prefix_append x _) hi
        have hpos_x : 0 < x.length := List.length_pos_iff.mpr hxne
        have hlast_x : x[x.length - 1]'(by omega) = hash :=
          (getElem_last_of_suffix hxne hsuf).trans h.getElem_last
        have hget_T := getElem_of_prefix (mem_startPositions_iff.mp hix).2
          (by omega : x.length - 1 < x.length)
        rw [List.getElem_drop] at hget_T
        exact h.getElem_ne_hash_of_lt_last (by omega) (hget_T.symm.trans hlast_x)

/-- Explicit suffix-tree nodes of `T = $S#` correspond bijectively under reversal to longest
strings of DAWG states of `T^R`. -/
theorem IsMarkedString.isExplicitSTNode_iff_dawgStr_eq
    (h : IsMarkedString S dollar hash T) {w : List α} (hw : IsSubstr T w) :
    IsExplicitSTNode T w ↔
      dawgStr T.reverse (dawgStateOf T.reverse w.reverse (isSubstr_reverse_iff.mpr hw)) =
        w.reverse := by
  rw [h.hasUniqueEndSentinel_reverse.dawgStr_dawgStateOf (isSubstr_reverse_iff.mpr hw),
    leftClosure_reverse hw, ← h.rightClosure_eq_self_iff_isExplicitSTNode hw]
  exact ⟨fun heq ↦ congrArg List.reverse heq, fun heq ↦ List.reverse_injective heq⟩

/-- A Weiner link from an explicit suffix-tree node `w` by character `a` exists when `a :: w`
occurs in `T`. -/
def HasWeinerLink (T w : List α) (a : α) : Prop :=
  IsExplicitSTNode T w ∧ IsSubstr T (a :: w)

/-- A hard Weiner link lands at an explicit suffix-tree node `a :: w`. -/
def IsHardWeinerLink (T w : List α) (a : α) : Prop :=
  HasWeinerLink T w a ∧ IsExplicitSTNode T (a :: w)

/-- A soft Weiner link lands at an implicit suffix-tree locus `a :: w` (not an explicit node). -/
def IsSoftWeinerLink (T w : List α) (a : α) : Prop :=
  HasWeinerLink T w a ∧ ¬ IsExplicitSTNode T (a :: w)

/-- Semantic characterization of hard Weiner links: both `w` and `a :: w` are explicit suffix-tree
nodes of `T`. -/
theorem isHardWeinerLink_iff (T w : List α) (a : α) :
    IsHardWeinerLink T w a ↔ IsExplicitSTNode T w ∧ IsExplicitSTNode T (a :: w) :=
  ⟨fun ⟨⟨hw, _⟩, haw⟩ ↦ ⟨hw, haw⟩, fun ⟨hw, haw⟩ ↦ ⟨⟨hw, haw.1⟩, haw⟩⟩

/-- Semantic characterization of soft Weiner links: `w` is an explicit suffix-tree node, `a :: w`
occurs in `T`, and `a :: w` is an implicit locus (not explicit). -/
theorem isSoftWeinerLink_iff (T w : List α) (a : α) :
    IsSoftWeinerLink T w a ↔
      IsExplicitSTNode T w ∧ IsSubstr T (a :: w) ∧ ¬ IsExplicitSTNode T (a :: w) :=
  ⟨fun ⟨⟨hw, hsub⟩, hnot⟩ ↦ ⟨hw, hsub, hnot⟩, fun ⟨hw, hsub, hnot⟩ ↦ ⟨⟨hw, hsub⟩, hnot⟩⟩

/-- **Lemma 4**: Let `T = $S#` and let `w` be a suffix-tree locus of
`T` such that `a :: w` occurs in `T`:
1. In `T^R`, the Weiner link by `a` corresponds to the DAWG edge labeled `a` from the DAWG state
   containing `w^R` to the DAWG state containing `w^R ++ [a]`.
2. When `w` is an explicit suffix-tree node (in particular, any `w ∈ MRep(T)`), the Weiner link
   is hard iff the corresponding DAWG edge of `T^R` is primary, and soft iff it is secondary. -/
theorem IsMarkedString.weinerLink_corresponds_dawg (h : IsMarkedString S dollar hash T)
    {w : List α} (hw : IsSubstr T w) {a : α} (haw : IsSubstr T (a :: w)) :
    let hwR : IsSubstr T.reverse w.reverse := isSubstr_reverse_iff.mpr hw
    let hawR : IsSubstr T.reverse (w.reverse ++ [a]) := by
      simpa only [List.reverse_cons] using isSubstr_reverse_iff.mpr haw
    let u := dawgStateOf T.reverse w.reverse hwR
    let v := dawgStateOf T.reverse (w.reverse ++ [a]) hawR
    DAWGEdge T.reverse u v a ∧
      (IsExplicitSTNode T w →
        (IsHardWeinerLink T w a ↔ IsPrimaryDAWGEdge T.reverse u v a) ∧
        (IsSoftWeinerLink T w a ↔ IsSecondaryDAWGEdge T.reverse u v a)) := by
  have hwR : IsSubstr T.reverse w.reverse := isSubstr_reverse_iff.mpr hw
  have hawR : IsSubstr T.reverse (w.reverse ++ [a]) := by
    simpa only [List.reverse_cons] using isSubstr_reverse_iff.mpr haw
  set u := dawgStateOf T.reverse w.reverse hwR
  set v := dawgStateOf T.reverse (w.reverse ++ [a]) hawR
  have hedge : DAWGEdge T.reverse u v a := dawgEdge_of_append hwR hawR
  refine ⟨hedge, fun hw_exp ↦ ?_⟩
  have hu_str : dawgStr T.reverse u = w.reverse :=
    (h.isExplicitSTNode_iff_dawgStr_eq hw).mp hw_exp
  have hv_str : dawgStr T.reverse v = (rightClosure T (a :: w)).reverse := by
    rw [h.hasUniqueEndSentinel_reverse.dawgStr_dawgStateOf hawR]
    have h1 := leftClosure_reverse haw
    simpa only [List.reverse_cons] using h1
  have hpre_rc : a :: w <+: rightClosure T (a :: w) := prefix_rightClosure haw
  have hlen_le : w.length + 1 ≤ (rightClosure T (a :: w)).length := by
    simpa only [List.length_cons] using hpre_rc.length_le
  have hlen_u : (dawgStr T.reverse u).length = w.length := by rw [hu_str, List.length_reverse]
  have hlen_v : (dawgStr T.reverse v).length = (rightClosure T (a :: w)).length := by
    rw [hv_str, List.length_reverse]
  have hhard_iff : IsHardWeinerLink T w a ↔ IsPrimaryDAWGEdge T.reverse u v a := by
    unfold IsHardWeinerLink HasWeinerLink IsPrimaryDAWGEdge
    rw [← h.rightClosure_eq_self_iff_isExplicitSTNode haw, hlen_u, hlen_v]
    constructor
    · rintro ⟨_, hrc⟩
      exact ⟨hedge, by rw [hrc, List.length_cons]⟩
    · rintro ⟨_, hlen_eq⟩
      refine ⟨⟨hw_exp, haw⟩, ?_⟩
      exact (List.IsPrefix.eq_of_length hpre_rc (by simp [hlen_eq])).symm
  have hsoft_iff : IsSoftWeinerLink T w a ↔ IsSecondaryDAWGEdge T.reverse u v a := by
    unfold IsSoftWeinerLink HasWeinerLink IsSecondaryDAWGEdge
    rw [← h.rightClosure_eq_self_iff_isExplicitSTNode haw, hlen_u, hlen_v]
    constructor
    · rintro ⟨_, hne⟩
      refine ⟨hedge, ?_⟩
      by_contra hle
      have heq_len : (a :: w).length = (rightClosure T (a :: w)).length := by
        simp only [List.length_cons]; omega
      exact hne (List.IsPrefix.eq_of_length hpre_rc heq_len).symm
    · rintro ⟨_, hlt⟩
      refine ⟨⟨hw_exp, haw⟩, fun heq ↦ ?_⟩
      rw [heq, List.length_cons] at hlt
      omega
  exact ⟨hhard_iff, hsoft_iff⟩

end SuffixTreeAndWeinerLinks

/-! ## Rooted Suffix-Tree Subtrees and Subtree Isomorphism (`NarisawaEtAl2017`) -/

section SuffixTreeSubtreeIso

variable {S T : List α} {dollar hash : α}

/-- A node of the rooted suffix-tree subtree below locus `x` in `T`: a relative path label `path`
such that `x ++ path` is either `x` itself (`path = []`) or an explicit suffix-tree node of `T`. -/
@[ext]
structure SuffixSubtreeNode (T x : List α) where
  /-- Path label from the locus `x` down to this node. -/
  path : List α
  /-- The full string `x ++ path` occurs in `T`. -/
  isSubstr : IsSubstr T (x ++ path)
  /-- The node is either the subtree root (`path = []`) or an explicit suffix-tree node. -/
  isNode : path = [] ∨ IsExplicitSTNode T (x ++ path)

/-- The root node `[]` of the suffix-tree subtree below `x`. -/
def suffixSubtreeRoot {T x : List α} (hx : IsSubstr T x) : SuffixSubtreeNode T x :=
  ⟨[], by simpa using hx, Or.inl rfl⟩

/-- Directed edge `u →[lbl] v` in the compacted suffix-tree subtree below `x`: `lbl ≠ []`,
`v.path = u.path ++ lbl`, and no strictly intermediate non-empty prefix of `lbl` hits an explicit
node. -/
def SuffixSubtreeEdge (T x : List α) (u : SuffixSubtreeNode T x) (lbl : List α)
    (v : SuffixSubtreeNode T x) : Prop :=
  lbl ≠ [] ∧ v.path = u.path ++ lbl ∧
    ∀ p : List α, p ≠ [] → p <+: lbl → p ≠ lbl → ¬ IsExplicitSTNode T (x ++ u.path ++ p)

/-- Label-preserving rooted tree isomorphism between the suffix-tree subtrees below `x` and `y`
in `T` (`BlumerEtAl1987`, `NarisawaEtAl2017`). -/
def SuffixSubtreeIso (T x y : List α) (hx : IsSubstr T x) (hy : IsSubstr T y) : Prop :=
  ∃ e : SuffixSubtreeNode T x ≃ SuffixSubtreeNode T y,
    e (suffixSubtreeRoot hx) = suffixSubtreeRoot hy ∧
    ∀ u lbl v, SuffixSubtreeEdge T x u lbl v ↔ SuffixSubtreeEdge T y (e u) lbl (e v)

/-- On `T = $S#`, a non-empty suffix `x <:+ T` is a leaf: its rooted suffix-tree subtree contains
only the root node `[]`. -/
theorem IsMarkedString.suffixSubtreeNode_eq_root_of_leaf (h : IsMarkedString S dollar hash T)
    {x : List α} (hxne : x ≠ []) (hsuf : x <:+ T) (u : SuffixSubtreeNode T x) :
    u.path = [] := by
  by_contra hune
  obtain ⟨i, hi⟩ := isSubstr_iff_startPositions_nonempty.mp u.isSubstr
  have hlen := startPositions_le_length hi
  rw [List.length_append] at hlen
  have hpos_u : 0 < u.path.length := List.length_pos_iff.mpr hune
  have hpos_x : 0 < x.length := List.length_pos_iff.mpr hxne
  have hix : i ∈ startPositions T x :=
    startPositions_prefix_subset (List.prefix_append x u.path) hi
  have hlast_x : x[x.length - 1]'(by omega) = hash :=
    (getElem_last_of_suffix hxne hsuf).trans h.getElem_last
  have hget_T := getElem_of_prefix (mem_startPositions_iff.mp hix).2
    (by omega : x.length - 1 < x.length)
  rw [List.getElem_drop] at hget_T
  exact h.getElem_ne_hash_of_lt_last (by omega) (hget_T.symm.trans hlast_x)

/-- If two substrings `x, y` of `T = $S#` have identical `endPositions`, then the identity map on
path labels `u ↦ u` is a label-preserving rooted suffix-tree subtree isomorphism. -/
theorem IsMarkedString.suffixSubtreeIso_of_endPositions_eq (h : IsMarkedString S dollar hash T)
    {x y : List α} (hx : IsSubstr T x) (hy : IsSubstr T y)
    (heq : endPositions T x = endPositions T y) :
    SuffixSubtreeIso T x y hx hy := by
  have hsub_iff : ∀ u : List α, IsSubstr T (x ++ u) ↔ IsSubstr T (y ++ u) := fun u ↦ by
    rw [append_isSubstr_iff_exists_endPos, append_isSubstr_iff_exists_endPos, heq]
  have hend_eq : ∀ u : List α, endPositions T (x ++ u) = endPositions T (y ++ u) := by
    intro u
    by_cases hxu : IsSubstr T (x ++ u)
    · have hyu : IsSubstr T (y ++ u) := (hsub_iff u).mp hxu
      refine (h.hasUniqueEndSentinel.nerodeCongruence_iff_endPositions_eq hxu hyu).mp fun z ↦ ?_
      change IsSubstr T ((x ++ u) ++ z) ↔ IsSubstr T ((y ++ u) ++ z)
      rw [List.append_assoc, List.append_assoc]
      exact hsub_iff (u ++ z)
    · have hyu : ¬ IsSubstr T (y ++ u) := fun hyu ↦ hxu ((hsub_iff u).mpr hyu)
      have he1 : endPositions T (x ++ u) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hge := endPositions_ge_length hj
        have hi : j - (x ++ u).length ∈ startPositions T (x ++ u) := by
          rw [mem_startPositions_iff_add_mem_endPositions, Nat.sub_add_cancel hge]; exact hj
        exact hxu (isSubstr_iff_startPositions_nonempty.mpr ⟨_, hi⟩)
      have he2 : endPositions T (y ++ u) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hge := endPositions_ge_length hj
        have hi : j - (y ++ u).length ∈ startPositions T (y ++ u) := by
          rw [mem_startPositions_iff_add_mem_endPositions, Nat.sub_add_cancel hge]; exact hj
        exact hyu (isSubstr_iff_startPositions_nonempty.mpr ⟨_, hi⟩)
      rw [he1, he2]
  have hexp_iff : ∀ u : List α, u ≠ [] →
      (IsExplicitSTNode T (x ++ u) ↔ IsExplicitSTNode T (y ++ u)) := by
    intro u hune
    have hrm_iff : IsRightMaximal T (x ++ u) ↔ IsRightMaximal T (y ++ u) := by
      rw [isRightMaximal_iff, isRightMaximal_iff, hsub_iff u,
        rChar_eq_of_endPositions_eq (hend_eq u)]
    have hsuf_iff : (x ++ u <:+ T) ↔ (y ++ u <:+ T) := by
      have aux : ∀ w : List α, w <:+ T ↔ T.length ∈ endPositions T w := fun w ↦ by
        rw [mem_endPositions_iff, List.take_length]
        exact ⟨fun hs ↦ ⟨le_rfl, hs⟩, fun ⟨_, hs⟩ ↦ hs⟩
      rw [aux, aux, hend_eq u]
    rw [isExplicitSTNode_iff, isExplicitSTNode_iff, hsub_iff u, hrm_iff, hsuf_iff]
    have hxune : x ++ u ≠ [] := List.append_ne_nil_of_right_ne_nil x hune
    have hyune : y ++ u ≠ [] := List.append_ne_nil_of_right_ne_nil y hune
    simp only [hxune, hyune, ne_eq, not_false_eq_true, true_and]
  have hmem_iff : ∀ u : List α,
      (IsSubstr T (x ++ u) ∧ (u = [] ∨ IsExplicitSTNode T (x ++ u))) ↔
      (IsSubstr T (y ++ u) ∧ (u = [] ∨ IsExplicitSTNode T (y ++ u))) := by
    intro u
    rcases eq_or_ne u [] with rfl | hune
    · simp [hx, hy]
    · rw [hsub_iff u, hexp_iff u hune]
  let e : SuffixSubtreeNode T x ≃ SuffixSubtreeNode T y :=
    { toFun := fun u ↦
        ⟨u.path, ((hmem_iff u.path).mp ⟨u.isSubstr, u.isNode⟩).1,
          ((hmem_iff u.path).mp ⟨u.isSubstr, u.isNode⟩).2⟩
      invFun := fun v ↦
        ⟨v.path, ((hmem_iff v.path).mpr ⟨v.isSubstr, v.isNode⟩).1,
          ((hmem_iff v.path).mpr ⟨v.isSubstr, v.isNode⟩).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨e, rfl, fun u lbl v ↦ ?_⟩
  unfold SuffixSubtreeEdge
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun p ↦ forall_congr' fun hpne ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  have hup_ne : u.path ++ p ≠ [] := List.append_ne_nil_of_right_ne_nil u.path hpne
  rw [List.append_assoc, List.append_assoc]
  exact not_congr (hexp_iff (u.path ++ p) hup_ne)

/-- Conversely, for any two right-maximal substrings `x, y` of `T = $S#`, label-isomorphic rooted
suffix-tree subtrees imply `endPositions T x = endPositions T y`. -/
theorem IsMarkedString.endPositions_eq_of_suffixSubtreeIso (h : IsMarkedString S dollar hash T)
    {x y : List α} (hx : IsRightMaximal T x) (hy : IsRightMaximal T y)
    (hiso : SuffixSubtreeIso T x y hx.isSubstr hy.isSubstr) :
    endPositions T x = endPositions T y := by
  classical
  obtain ⟨e, hroot, hedge⟩ := hiso
  have he_val : ∀ u : SuffixSubtreeNode T x, (e u).path = u.path := by
    intro u
    suffices h_ind : ∀ n, ∀ u : SuffixSubtreeNode T x, u.path.length ≤ n → (e u).path = u.path by
      exact h_ind u.path.length u le_rfl
    intro n
    induction n with
    | zero =>
      intro u hlen
      have hu0 : u = suffixSubtreeRoot hx.isSubstr :=
        SuffixSubtreeNode.ext (List.eq_nil_of_length_eq_zero (by omega))
      rw [hu0, hroot]; rfl
    | succ n ih =>
      intro u hlen
      rcases eq_or_ne u.path [] with hu0 | hune
      · have hu_eq : u = suffixSubtreeRoot hx.isSubstr := SuffixSubtreeNode.ext hu0
        rw [hu_eq, hroot]; rfl
      · let P := (Finset.range u.path.length).filter fun k ↦
          k = 0 ∨ IsExplicitSTNode T (x ++ u.path.take k)
        have hPne : P.Nonempty := ⟨0, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (List.length_pos_iff.mpr hune), Or.inl rfl⟩⟩
        let k := P.max' hPne
        have hk_mem := Finset.mem_filter.mp (Finset.max'_mem P hPne)
        have hk_lt : k < u.path.length := Finset.mem_range.mp hk_mem.1
        have hpre_k : u.path.take k <+: u.path := List.take_prefix k u.path
        have hsub_k : IsSubstr T (x ++ u.path.take k) :=
          (List.IsPrefix.isInfix
            ⟨u.path.drop k, by rw [List.append_assoc, List.take_append_drop]⟩).trans u.isSubstr
        have hnode_k : u.path.take k = [] ∨ IsExplicitSTNode T (x ++ u.path.take k) := by
          rcases hk_mem.2 with hk0 | hexp
          · left
            change k = 0 at hk0
            rw [hk0]; rfl
          · right; exact hexp
        let uk : SuffixSubtreeNode T x := ⟨u.path.take k, hsub_k, hnode_k⟩
        let lbl := u.path.drop k
        have hlbl_ne : lbl ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp only [lbl, List.length_drop, List.length_nil] at this
          omega
        have hedge_ku : SuffixSubtreeEdge T x uk lbl u := by
          refine ⟨hlbl_ne, (List.take_append_drop k u.path).symm,
            fun p hpne hplbl hpnelbl hexp ↦ ?_⟩
          have hp_lt : p.length < lbl.length := by
            have hle := hplbl.length_le
            rcases eq_or_lt_of_le hle with heq | hlt
            · exact (hpnelbl (List.IsPrefix.eq_of_length hplbl heq)).elim
            · exact hlt
          have hkp_lt : k + p.length < u.path.length := by
            simp only [lbl, List.length_drop] at hp_lt; omega
          have htake_kp : u.path.take (k + p.length) = u.path.take k ++ p := by
            have hp_eq : p = lbl.take p.length := List.prefix_iff_eq_take.mp hplbl
            rw [List.take_add]
            exact congrArg (u.path.take k ++ ·) hp_eq.symm
          have hmem_kp : k + p.length ∈ P := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hkp_lt, Or.inr (by
              rw [htake_kp, ← List.append_assoc]; exact hexp)⟩
          have hle_max : k + p.length ≤ k := Finset.le_max' P _ hmem_kp
          have hp_pos : 0 < p.length := List.length_pos_iff.mpr hpne
          omega
        have hedge_y := (hedge uk lbl u).mp hedge_ku
        have huk_len : uk.path.length ≤ n := by
          simp only [uk, List.length_take]; omega
        rw [hedge_y.2.1, ih uk huk_len]
        exact List.take_append_drop k u.path
  have hesymm_val : ∀ v : SuffixSubtreeNode T y, (e.symm v).path = v.path := fun v ↦ by
    have h1 := he_val (e.symm v)
    simpa only [Equiv.apply_symm_apply] using h1.symm
  have hsub_drop : ∀ j < T.length, j ∈ endPositions T x ↔ j ∈ endPositions T y := by
    intro j hj
    rw [← h.hasUniqueEndSentinel.append_drop_isSubstr_iff hj,
      ← h.hasUniqueEndSentinel.append_drop_isSubstr_iff hj]
    have hdrop_ne : T.drop j ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp only [List.length_drop, List.length_nil] at this
      omega
    have aux : ∀ (w w' : List α) (_hw : IsSubstr T w) (_hw' : IsSubstr T w')
        (f : SuffixSubtreeNode T w → SuffixSubtreeNode T w')
        (_hf : ∀ u, (f u).path = u.path),
        IsSubstr T (w ++ T.drop j) → IsSubstr T (w' ++ T.drop j) := by
      intro w w' _ _ f hf hsub
      have hje : j ∈ endPositions T w :=
        (h.hasUniqueEndSentinel.append_drop_isSubstr_iff hj).mp hsub
      have hsuf_w : w ++ T.drop j <:+ T := by
        have hge := endPositions_ge_length hje
        have hi : j - w.length ∈ startPositions T w := by
          rw [mem_startPositions_iff_add_mem_endPositions, Nat.sub_add_cancel hge]; exact hje
        have htake : (T.drop (j - w.length)).take w.length = w :=
          (List.prefix_iff_eq_take.mp (mem_startPositions_iff.mp hi).2).symm
        have hdrop : (T.drop (j - w.length)).drop w.length = T.drop j := by
          rw [List.drop_drop, Nat.sub_add_cancel hge]
        have heq : w ++ T.drop j = T.drop (j - w.length) := by
          calc w ++ T.drop j
              = (T.drop (j - w.length)).take w.length ++
                  (T.drop (j - w.length)).drop w.length := by rw [htake, hdrop]
            _ = T.drop (j - w.length) := List.take_append_drop _ _
        rw [heq]
        exact List.drop_suffix _ T
      let node : SuffixSubtreeNode T w :=
        ⟨T.drop j, hsub,
          Or.inr ⟨hsub, Or.inr ⟨List.append_ne_nil_of_right_ne_nil w hdrop_ne, hsuf_w⟩⟩⟩
      have hnode' := (f node).isSubstr
      rwa [hf node] at hnode'
    exact ⟨aux x y hx.isSubstr hy.isSubstr e he_val,
      aux y x hy.isSubstr hx.isSubstr e.symm hesymm_val⟩
  have h0_lt : 0 < T.length := by have := h.two_le_length; omega
  have hnil_iff : x = [] ↔ y = [] := by
    have aux : ∀ w : List α, w = [] ↔ 0 ∈ endPositions T w := fun w ↦ by
      rw [mem_endPositions_iff, List.take_zero, List.suffix_nil]
      exact ⟨fun h0 ↦ ⟨Nat.zero_le _, h0⟩, fun ⟨_, h0⟩ ↦ h0⟩
    rw [aux x, aux y]
    exact hsub_drop 0 h0_lt
  ext j
  rcases lt_or_ge j T.length with hj | hj
  · exact hsub_drop j hj
  · rcases eq_or_lt_of_le hj with rfl | hgt
    · rcases eq_or_ne x [] with rfl | hxne
      · have hy0 : y = [] := hnil_iff.mp rfl
        subst hy0; rfl
      · have hyne : y ≠ [] := fun hy0 ↦ hxne (hnil_iff.mpr hy0)
        have hnot : ∀ w : List α, IsRightMaximal T w → w ≠ [] → T.length ∉ endPositions T w := by
          intro w hw hwne hmem
          have hocc2 : 2 ≤ occ T w := by
            obtain ⟨a, ha, b, hb, hab⟩ :=
              Finset.one_lt_card.mp (by have := hw.two_le_card; omega : 1 < (rChar T w).card)
            obtain ⟨ia, hia⟩ := isSubstr_iff_startPositions_nonempty.mp (mem_rChar_iff.mp ha)
            obtain ⟨ib, hib⟩ := isSubstr_iff_startPositions_nonempty.mp (mem_rChar_iff.mp hb)
            have hne_pos : ia ≠ ib := by
              intro heq; subst heq
              obtain ⟨r₁, hr₁⟩ := (mem_startPositions_iff.mp hia).2
              obtain ⟨r₂, hr₂⟩ := (mem_startPositions_iff.mp hib).2
              have := hr₁.trans hr₂.symm
              rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at this
              exact hab (List.cons.inj this).1
            have hsub_p : ({ia, ib} : Finset ℕ) ⊆ startPositions T w := by
              intro p hp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl
              · exact startPositions_prefix_subset (List.prefix_append w [a]) hia
              · exact startPositions_prefix_subset (List.prefix_append w [b]) hib
            rw [occ_eq_card_startPositions]
            calc 2 = ({ia, ib} : Finset ℕ).card := (Finset.card_pair hne_pos).symm
              _ ≤ (startPositions T w).card := Finset.card_le_card hsub_p
          have hge := endPositions_ge_length hmem
          have hi : T.length - w.length ∈ startPositions T w := by
            rw [mem_startPositions_iff_add_mem_endPositions, Nat.sub_add_cancel hge]; exact hmem
          have hlt := h.end_lt_length_of_two_le_occ hwne hocc2 hi
          omega
        simp only [hnot x hx hxne, hnot y hy hyne]
    · constructor
      · intro hm; have := (mem_endPositions_iff.mp hm).1; omega
      · intro hm; have := (mem_endPositions_iff.mp hm).1; omega

/-- **Suffix-Tree Subtree Isomorphism Characterization** (`NarisawaEtAl2017`): for any two
right-maximal substrings `x, y` of `T = $S#`, their rooted suffix-tree subtrees are
label-isomorphic iff `leftClosure T x = leftClosure T y`. -/
theorem IsMarkedString.suffixSubtreeIso_iff_leftClosure_eq (h : IsMarkedString S dollar hash T)
    {x y : List α} (hx : IsRightMaximal T x) (hy : IsRightMaximal T y) :
    SuffixSubtreeIso T x y hx.isSubstr hy.isSubstr ↔ leftClosure T x = leftClosure T y := by
  constructor
  · intro hiso
    exact leftClosure_eq_of_endPositions_eq hx.isSubstr hy.isSubstr
      (h.endPositions_eq_of_suffixSubtreeIso hx hy hiso)
  · intro heq
    have hend : endPositions T x = endPositions T y := by
      rw [← endPositions_leftClosure hx.isSubstr, heq, endPositions_leftClosure hy.isSubstr]
    exact h.suffixSubtreeIso_of_endPositions_eq hx.isSubstr hy.isSubstr hend

end SuffixTreeSubtreeIso

end EndSentinelAndDAWG

end Papers.arxiv_2607_01636
