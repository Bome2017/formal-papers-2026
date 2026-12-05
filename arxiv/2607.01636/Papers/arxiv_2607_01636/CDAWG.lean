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

public import Papers.arxiv_2607_01636.CanonicalKey

/-!
# CDAWG via DAWG Compaction, Orientation Reversal, and Marker Deletion (Lemma 8)

This module formalizes the CDAWG model and Section 5.1–5.2 of `arXiv:2607.01636`:

* `CDAWGNode`, `IsCDAWGInternalNode`, and `IsCDAWGEdge`: genuine CDAWG of any string `U` with a
  unique end sentinel, defined by compacting maximal unary (out-degree 1) paths of `DAWG(U)`.
* `HasUniqueEndSentinel.isCDAWGEdge_iff_rightClosure` and `HasUniqueEndSentinel.cdawgEdge_unique`.
* `IsLeftOrientedCDAWGEdge` and `IsMarkedString.cdawgEdge_reverse_iff_leftOriented`: exact
  orientation-reversal equivalence between `CDAWG(T^R)` and the left-oriented CDAWG topology of
  `T = $S#`, plus explicit compact edge label formulas (`cdawgEdge_reverse_label_spec`).
* **Lemma 8** (`lem:marker`, `IsMarkedString.marker_deletion_yields_cdawg`): reversing the
  left-oriented CDAWG topology of `T = $S#` and deleting the unique `#`-edge from `[]` yields
  `CDAWG(S^R$)`.
-/

public section

namespace Papers.arxiv_2607_01636

section CDAWGNodeDef

variable {α : Type}

/-- A node of `CDAWG(U)`: either an internal (source or branching) DAWG state identified by its
longest string `str`, or the unique sink node. -/
inductive CDAWGNode (α : Type) where
  /-- Internal CDAWG node represented by the longest string `str(v)` of its DAWG state. -/
  | internal (str : List α)
  /-- The unique sink node representing the full text `U`. -/
  | sink
  deriving DecidableEq, Repr

/-- Reverse the string of an internal CDAWG node, preserving the sink. -/
def CDAWGNode.reverse : CDAWGNode α → CDAWGNode α
  | .internal w => .internal w.reverse
  | .sink => .sink

/-- `CDAWGNode.reverse` is an involution. -/
@[simp]
theorem CDAWGNode.reverse_reverse (u : CDAWGNode α) : u.reverse.reverse = u := by
  cases u with
  | internal w => simp [CDAWGNode.reverse]
  | sink => rfl

/-- `CDAWGNode.reverse` on an internal node. -/
@[simp]
theorem CDAWGNode.reverse_internal (w : List α) :
    (CDAWGNode.internal w).reverse = .internal w.reverse := by rfl

/-- `CDAWGNode.reverse` on the sink node. -/
@[simp]
theorem CDAWGNode.reverse_sink : (CDAWGNode.sink : CDAWGNode α).reverse = .sink := by rfl

private theorem getElem_last_of_suffix_cdawg {u v : List α} (hu : u ≠ []) (h : u <:+ v) :
    u[u.length - 1]'(by have := List.length_pos_iff.mpr hu; omega) =
      v[v.length - 1]'(by have := List.length_pos_iff.mpr hu; have := h.length_le; omega) := by
  obtain ⟨p, rfl⟩ := h
  have hpos : 0 < u.length := List.length_pos_iff.mpr hu
  rw [List.getElem_append_right (by simp; omega)]
  congr 1; simp; omega

private theorem getElem_of_prefix_cdawg {u v : List α} (h : u <+: v) {k : ℕ} (hk : k < u.length) :
    u[k]'hk = v[k]'(lt_of_lt_of_le hk h.length_le) := by
  obtain ⟨r, rfl⟩ := h
  exact (List.getElem_append_left hk).symm

private theorem hash_not_mem_revDollar {S T : List α} {dollar hsh : α}
    (h : IsMarkedString S dollar hsh T) : hsh ∉ revDollar S dollar := by
  rw [revDollar_eq, List.mem_append, List.mem_reverse, List.mem_singleton]
  rintro (hm | heq)
  · exact h.hash_not_mem hm
  · exact h.dollar_ne_hash heq.symm

private theorem isSubstr_cons_of_not_mem {c : α} {V x : List α} (hxc : c ∉ x) :
    IsSubstr (c :: V) x ↔ IsSubstr V x := by
  constructor
  · rintro ⟨s, t, hst⟩
    cases s with
    | nil =>
      cases x with
      | nil => exact List.nil_infix
      | cons a x' =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
        exact (hxc (hst.1 ▸ List.mem_cons_self)).elim
    | cons b s' =>
      simp only [List.cons_append, List.cons.injEq] at hst
      exact ⟨s', t, hst.2⟩
  · intro hsub
    exact hsub.trans (List.suffix_cons c V).isInfix

end CDAWGNodeDef

section CDAWGCompaction

variable {α : Type} [DecidableEq α]

/-- An internal node of `CDAWG(U)` obtained by compacting `DAWG(U)` (`BlumerEtAl1987`): the
longest string `w` of either the initial DAWG state (`w = []`) or a branching DAWG state
(`IsRightMaximal U w`). -/
def IsCDAWGInternalNode (U w : List α) : Prop :=
  IsSubstr U w ∧ leftClosure U w = w ∧ (w = [] ∨ IsRightMaximal U w)

/-- Unfolding characterization of `IsCDAWGInternalNode`. -/
theorem isCDAWGInternalNode_iff {U w : List α} :
    IsCDAWGInternalNode U w ↔
      IsSubstr U w ∧ leftClosure U w = w ∧ (w = [] ∨ IsRightMaximal U w) := by rfl

/-- A compacted edge `u →[lbl] v` of `CDAWG(U)` obtained by contracting maximal unary
(out-degree 1) paths of `DAWG(U)` between internal nodes and the sink. -/
def IsCDAWGEdge (U : List α) (u v : CDAWGNode α) (lbl : List α) : Prop :=
  ∃ w : List α, u = .internal w ∧ IsCDAWGInternalNode U w ∧
    lbl ≠ [] ∧ IsSubstr U (w ++ lbl) ∧
    (∀ p : List α, p ≠ [] → p <+: lbl → p ≠ lbl → (rChar U (w ++ p)).card = 1) ∧
    ((∃ t : List α, v = .internal t ∧ IsRightMaximal U (w ++ lbl) ∧
        t = leftClosure U (w ++ lbl)) ∨
     (v = .sink ∧ rChar U (w ++ lbl) = ∅))

/-- Unfolding characterization of `IsCDAWGEdge`. -/
theorem isCDAWGEdge_iff {U : List α} {u v : CDAWGNode α} {lbl : List α} :
    IsCDAWGEdge U u v lbl ↔
      ∃ w : List α, u = .internal w ∧ IsCDAWGInternalNode U w ∧
        lbl ≠ [] ∧ IsSubstr U (w ++ lbl) ∧
        (∀ p : List α, p ≠ [] → p <+: lbl → p ≠ lbl → (rChar U (w ++ p)).card = 1) ∧
        ((∃ t : List α, v = .internal t ∧ IsRightMaximal U (w ++ lbl) ∧
            t = leftClosure U (w ++ lbl)) ∨
         (v = .sink ∧ rChar U (w ++ lbl) = ∅)) := by rfl

private theorem leftClosure_nil_eq (U : List α) : leftClosure U [] = [] := by
  have hsub : IsSubstr U [] := List.nil_infix
  have hocc := occ_leftClosure (S := U) hsub
  rw [occ_nil] at hocc
  by_contra hne
  have hle : occ U (leftClosure U []) ≤ U.length := by
    rw [occ_eq_card_startPositions]
    have hsub' : startPositions U (leftClosure U []) ⊆ Finset.range U.length := fun i hi ↦
      Finset.mem_range.mpr (startPositions_lt_length_of_ne_nil hi hne)
    exact (Finset.card_le_card hsub').trans (by simp)
  omega

private theorem two_le_occ_of_isRightMaximal {U x : List α} (hrm : IsRightMaximal U x) :
    2 ≤ occ U x := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ :=
    Finset.one_lt_card.mp (by have := hrm.two_le_card; omega : 1 < (rChar U x).card)
  obtain ⟨i₁, hi₁⟩ := isSubstr_iff_startPositions_nonempty.mp (mem_rChar_iff.mp hc₁)
  obtain ⟨i₂, hi₂⟩ := isSubstr_iff_startPositions_nonempty.mp (mem_rChar_iff.mp hc₂)
  have hne_i : i₁ ≠ i₂ := by
    intro heq; subst heq
    obtain ⟨r₁, hr₁⟩ := (mem_startPositions_iff.mp hi₁).2
    obtain ⟨r₂, hr₂⟩ := (mem_startPositions_iff.mp hi₂).2
    have := hr₁.trans hr₂.symm
    rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at this
    exact hne (List.cons.inj this).1
  rw [occ_eq_card_startPositions]
  have hpair : ({i₁, i₂} : Finset ℕ) ⊆ startPositions U x := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact startPositions_prefix_subset (List.prefix_append _ [c₁]) hi₁
    · exact startPositions_prefix_subset (List.prefix_append _ [c₂]) hi₂
  calc 2 = ({i₁, i₂} : Finset ℕ).card := (Finset.card_pair hne_i).symm
    _ ≤ (startPositions U x).card := Finset.card_le_card hpair

/-- On any string `U` with a unique end sentinel, a non-empty substring `y` has `rChar U y = ∅`
iff `y <:+ U` (and in that case `occ U y = 1`). -/
theorem HasUniqueEndSentinel.rChar_eq_empty_iff {U : List α} {sentinel : α}
    (h : HasUniqueEndSentinel U sentinel) {y : List α} (hy : IsSubstr U y) (hyne : y ≠ []) :
    rChar U y = ∅ ↔ y <:+ U := by
  constructor
  · intro hempty
    obtain ⟨i, hi⟩ := isSubstr_iff_startPositions_nonempty.mp hy
    have hlen := startPositions_le_length hi
    rcases lt_or_eq_of_le hlen with hlt | heq
    · exfalso
      set c := U[i + y.length]'hlt
      have hc : c ∈ rChar U y := by
        rw [mem_rChar_iff]
        obtain ⟨r, hr⟩ := (mem_startPositions_iff.mp hi).2
        have hr_ne : r ≠ [] := by
          intro hnil; subst hnil
          have := congrArg List.length hr
          simp only [List.append_nil, List.length_drop] at this
          omega
        obtain ⟨c', r', rfl⟩ := List.exists_cons_of_ne_nil hr_ne
        have hcc' : c' = c := by
          have := congrArg (fun l ↦ l[y.length]?) hr
          simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
            List.getElem?_drop, List.getElem?_eq_getElem hlt] at this
          exact Option.some.inj this
        subst hcc'
        refine isSubstr_iff_startPositions_nonempty.mpr
          ⟨i, mem_startPositions_iff.mpr ⟨(mem_startPositions_iff.mp hi).1, r', ?_⟩⟩
        simpa [List.append_assoc] using hr
      rw [hempty] at hc
      exact Finset.notMem_empty c hc
    · have htake : y = U.drop i := by
        have hpre := (mem_startPositions_iff.mp hi).2
        exact List.IsPrefix.eq_of_length hpre (by simp [List.length_drop]; omega)
      rw [htake]
      exact List.drop_suffix i U
  · intro hsuf
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rw [mem_rChar_iff] at hc
    obtain ⟨i, hi⟩ := isSubstr_iff_startPositions_nonempty.mp hc
    have hlen := startPositions_le_length hi
    rw [List.length_append, List.length_singleton] at hlen
    have hiy : i ∈ startPositions U y := startPositions_prefix_subset (List.prefix_append y [c]) hi
    have hpos_y : 0 < y.length := List.length_pos_iff.mpr hyne
    have hlast_y : y[y.length - 1]'(by omega) = sentinel :=
      (getElem_last_of_suffix_cdawg hyne hsuf).trans h.getElem_last
    have hget := getElem_of_prefix_cdawg (mem_startPositions_iff.mp hiy).2
      (by omega : y.length - 1 < y.length)
    rw [List.getElem_drop] at hget
    exact h.getElem_ne_of_lt_last (by omega) (hget.symm.trans hlast_y)

/-- On any string `U` with a unique end sentinel, `y <:+ U` (`y ≠ []`) forces `occ U y = 1` and
`rightClosure U y = y`. -/
theorem HasUniqueEndSentinel.occ_eq_one_of_suffix {U : List α} {sentinel : α}
    (h : HasUniqueEndSentinel U sentinel) {y : List α} (hyne : y ≠ []) (hsuf : y <:+ U) :
    occ U y = 1 ∧ rightClosure U y = y := by
  have hy : IsSubstr U y := hsuf.isInfix
  have hpos_y : 0 < y.length := List.length_pos_iff.mpr hyne
  have hlast_y : y[y.length - 1]'(by omega) = sentinel :=
    (getElem_last_of_suffix_cdawg hyne hsuf).trans h.getElem_last
  have huniq : ∀ i ∈ startPositions U y, i = U.length - y.length := by
    intro i hi
    have hlen := startPositions_le_length hi
    by_contra hne
    have hlt : i + (y.length - 1) < U.length - 1 := by omega
    have hget := getElem_of_prefix_cdawg (mem_startPositions_iff.mp hi).2
      (by omega : y.length - 1 < y.length)
    rw [List.getElem_drop] at hget
    exact h.getElem_ne_of_lt_last hlt (hget.symm.trans hlast_y)
  have hocc1 : occ U y = 1 := by
    have hpos_occ : 0 < occ U y := isSubstr_iff_occ_pos.mp hy
    have hle1 : occ U y ≤ 1 := by
      rw [occ_eq_card_startPositions]
      exact Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ (huniq i₁ hi₁).trans (huniq i₂ hi₂).symm
    omega
  refine ⟨hocc1, ?_⟩
  obtain ⟨r, hr⟩ := prefix_rightClosure hy
  cases r with
  | nil => simpa using hr.symm
  | cons c r' =>
    exfalso
    have hrc_sub := isSubstr_rightClosure hy
    have hc : c ∈ rChar U y := by
      rw [mem_rChar_iff]
      have hpre : y ++ [c] <+: y ++ (c :: r') := ⟨r', by simp [List.append_assoc]⟩
      rw [hr] at hpre
      exact hpre.isInfix.trans hrc_sub
    rw [(h.rChar_eq_empty_iff hy hyne).mpr hsuf] at hc
    exact Finset.notMem_empty c hc

/-- On `U` with a unique end sentinel, every non-empty substring `x` with `(rChar U x).card = 1`
satisfies `occ U (x ++ [c]) = occ U x` for its unique right-extension `c`. -/
theorem HasUniqueEndSentinel.occ_append_eq_of_card_rChar_one {U : List α} {sentinel : α}
    (h : HasUniqueEndSentinel U sentinel) {x : List α} (hx : IsSubstr U x) (hxne : x ≠ [])
    {c : α} (hc : c ∈ rChar U x) (hcard : (rChar U x).card = 1) :
    occ U (x ++ [c]) = occ U x := by
  have hle := occ_le_of_prefix (S := U) (List.prefix_append x [c])
  have hnot_suf : ¬ x <:+ U := by
    intro hsuf
    rw [(h.rChar_eq_empty_iff hx hxne).mpr hsuf] at hc
    exact Finset.notMem_empty c hc
  have hge : occ U x ≤ occ U (x ++ [c]) := by
    rw [occ_eq_card_startPositions, occ_eq_card_startPositions]
    refine Finset.card_le_card fun i hi ↦ ?_
    have hlen := startPositions_le_length hi
    have hlt : i + x.length < U.length := by
      rcases lt_or_eq_of_le hlen with hlt | heq
      · exact hlt
      · exfalso
        have heq_x : x = U.drop i :=
          List.IsPrefix.eq_of_length (mem_startPositions_iff.mp hi).2
            (by simp [List.length_drop]; omega)
        exact hnot_suf (heq_x ▸ List.drop_suffix i U)
    obtain ⟨r, hr⟩ := (mem_startPositions_iff.mp hi).2
    have hr_ne : r ≠ [] := by
      intro hnil; subst hnil
      have := congrArg List.length hr
      simp only [List.append_nil, List.length_drop] at this
      omega
    obtain ⟨c', r', rfl⟩ := List.exists_cons_of_ne_nil hr_ne
    have hc'_mem : c' ∈ rChar U x := by
      rw [mem_rChar_iff]
      refine isSubstr_iff_startPositions_nonempty.mpr
        ⟨i, mem_startPositions_iff.mpr ⟨(mem_startPositions_iff.mp hi).1, r', ?_⟩⟩
      simpa [List.append_assoc] using hr
    have hcc' : c' = c := Finset.card_le_one.mp hcard.le _ hc'_mem _ hc
    subst hcc'
    exact mem_startPositions_iff.mpr ⟨(mem_startPositions_iff.mp hi).1, r',
      by simpa [List.append_assoc] using hr⟩
  omega

/-- On `U` with a unique end sentinel, `IsCDAWGEdge U (.internal w) v lbl` is equivalent to
compacting the unique unary path starting from `w ++ [a]` (for `a = lbl.head!`), i.e.,
`w ++ lbl = rightClosure U (w ++ [a])` and `v = .internal (bothClosure U (w ++ [a]))` (when
`2 ≤ occ U (w ++ [a])`) or `v = .sink` (when `occ U (w ++ [a]) = 1`). -/
theorem HasUniqueEndSentinel.isCDAWGEdge_iff_rightClosure {U : List α} {sentinel : α}
    (h : HasUniqueEndSentinel U sentinel) {u v : CDAWGNode α} {lbl : List α} :
    IsCDAWGEdge U u v lbl ↔
      ∃ (w : List α) (a : α) (rest : List α),
        u = .internal w ∧ IsCDAWGInternalNode U w ∧ lbl = a :: rest ∧
        a ∈ rChar U w ∧ w ++ lbl = rightClosure U (w ++ [a]) ∧
        ((2 ≤ occ U (w ++ [a]) ∧ v = .internal (bothClosure U (w ++ [a]))) ∨
         (occ U (w ++ [a]) = 1 ∧ v = .sink)) := by
  constructor
  · rintro ⟨w, rfl, hw, hlbl_ne, hsub, hunary, hend⟩
    obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hlbl_ne
    have hwa_pre : w ++ [a] <+: w ++ (a :: rest) := ⟨rest, by simp [List.append_assoc]⟩
    have hwa_sub : IsSubstr U (w ++ [a]) := hwa_pre.isInfix.trans hsub
    have hocc_eq : occ U (w ++ (a :: rest)) = occ U (w ++ [a]) := by
      suffices hall : ∀ k ≤ rest.length, occ U (w ++ (a :: rest.take k)) = occ U (w ++ [a]) by
        simpa using hall rest.length le_rfl
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hklt : k < rest.length := by omega
        have hstep := List.take_add_one (i := k) (l := rest)
        rw [List.getElem?_eq_getElem hklt, Option.toList_some] at hstep
        set p := a :: rest.take k
        have hp_ne : p ≠ [] := List.cons_ne_nil _ _
        have hp_pre : p <+: a :: rest := List.cons_prefix_cons.mpr ⟨rfl, List.take_prefix k rest⟩
        have hp_ne_lbl : p ≠ a :: rest := by
          intro heq
          have := congrArg List.length heq
          simp only [p, List.length_cons, List.length_take] at this
          omega
        have hcard1 : (rChar U (w ++ p)).card = 1 := hunary p hp_ne hp_pre hp_ne_lbl
        have hnext_pre : w ++ p ++ [rest[k]'hklt] <+: w ++ (a :: rest) := by
          have : p ++ [rest[k]'hklt] <+: a :: rest := by
            simp only [p, List.cons_append, ← hstep]
            exact List.cons_prefix_cons.mpr ⟨rfl, List.take_prefix (k + 1) rest⟩
          obtain ⟨r, hr⟩ := this
          exact ⟨r, by simp only [List.append_assoc] at hr ⊢; rw [hr]⟩
        have hnext_sub : IsSubstr U (w ++ p ++ [rest[k]'hklt]) := hnext_pre.isInfix.trans hsub
        have hp_sub : IsSubstr U (w ++ p) :=
          (List.prefix_append (w ++ p) [rest[k]'hklt]).isInfix.trans hnext_sub
        have hocc_step := h.occ_append_eq_of_card_rChar_one hp_sub
          (List.append_ne_nil_of_right_ne_nil w hp_ne) (mem_rChar_iff.mpr hnext_sub) hcard1
        have hrewrite : w ++ (a :: rest.take (k + 1)) = w ++ p ++ [rest[k]'hklt] := by
          rw [hstep, List.append_assoc]; rfl
        rw [hrewrite, hocc_step, ih (by omega)]
    have hrc_eq : w ++ (a :: rest) = rightClosure U (w ++ [a]) := by
      rcases hend with ⟨t, rfl, hrm, rfl⟩ | ⟨rfl, hempty⟩
      · exact eq_rightClosure_of_isRightMaximal hwa_sub hrm hwa_pre hocc_eq
      · have hsuf := (h.rChar_eq_empty_iff hsub (List.append_ne_nil_of_right_ne_nil w
          (List.cons_ne_nil a rest))).mp hempty
        have hrc_self := (h.occ_eq_one_of_suffix
          (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a rest)) hsuf).2
        have hpre1 : w ++ (a :: rest) <+: rightClosure U (w ++ [a]) :=
          prefix_rightClosure_of_mem hwa_sub hsub hwa_pre hocc_eq
        have hpre2 : rightClosure U (w ++ [a]) <+: rightClosure U (w ++ (a :: rest)) :=
          prefix_rightClosure_of_mem hsub (isSubstr_rightClosure hwa_sub) hpre1
            ((occ_rightClosure hwa_sub).trans hocc_eq.symm)
        rw [hrc_self] at hpre2
        exact List.IsPrefix.eq_of_length hpre1 (le_antisymm hpre1.length_le hpre2.length_le)
    refine ⟨w, a, rest, rfl, hw, rfl, mem_rChar_iff.mpr hwa_sub, hrc_eq, ?_⟩
    rcases hend with ⟨t, rfl, hrm, rfl⟩ | ⟨rfl, hempty⟩
    · left
      have hocc2 : 2 ≤ occ U (w ++ (a :: rest)) := two_le_occ_of_isRightMaximal hrm
      rw [hocc_eq] at hocc2
      exact ⟨hocc2, by rw [bothClosure_eq, ← hrc_eq]⟩
    · right
      have hsuf := (h.rChar_eq_empty_iff hsub (List.append_ne_nil_of_right_ne_nil w
        (List.cons_ne_nil a rest))).mp hempty
      have h1 := (h.occ_eq_one_of_suffix
        (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a rest)) hsuf).1
      exact ⟨by omega, rfl⟩
  · rintro ⟨w, a, rest, rfl, hw, rfl, ha, hrc_eq, hcase⟩
    have hwa_sub : IsSubstr U (w ++ [a]) := mem_rChar_iff.mp ha
    have hsub : IsSubstr U (w ++ (a :: rest)) := hrc_eq ▸ isSubstr_rightClosure hwa_sub
    have hocc_rc : occ U (w ++ (a :: rest)) = occ U (w ++ [a]) :=
      hrc_eq ▸ occ_rightClosure hwa_sub
    have hwa_pre : w ++ [a] <+: w ++ (a :: rest) := ⟨rest, by simp [List.append_assoc]⟩
    refine ⟨w, rfl, hw, List.cons_ne_nil a rest, hsub, fun p hpne hplbl hpnelbl ↦ ?_, ?_⟩
    · obtain ⟨c, r, hr⟩ : ∃ c r, p ++ [c] ++ r = a :: rest := by
        obtain ⟨t, ht⟩ := hplbl
        cases t with
        | nil => exact (hpnelbl (by simpa using ht)).elim
        | cons c r => exact ⟨c, r, by simpa [List.append_assoc] using ht⟩
      have hc_mem : c ∈ rChar U (w ++ p) := by
        rw [mem_rChar_iff]
        have hpre : w ++ p ++ [c] <+: w ++ (a :: rest) :=
          ⟨r, by rw [List.append_assoc, List.append_assoc, ← List.append_assoc p [c] r, hr]⟩
        exact hpre.isInfix.trans hsub
      have hcard_ge1 : 1 ≤ (rChar U (w ++ p)).card := Finset.card_pos.mpr ⟨c, hc_mem⟩
      by_contra hne1
      have hcard_ge2 : 2 ≤ (rChar U (w ++ p)).card := by omega
      have hp_pre_wa : w ++ [a] <+: w ++ p := by
        obtain ⟨a', p', rfl⟩ := List.exists_cons_of_ne_nil hpne
        have ha' : a' = a := by
          obtain ⟨t, ht⟩ := hplbl
          exact (List.cons.inj ht).1
        subst ha'
        exact ⟨p', by simp [List.append_assoc]⟩
      have hwp_pre_rc : w ++ p <+: w ++ (a :: rest) := by
        obtain ⟨t, ht⟩ := hplbl; exact ⟨t, by rw [List.append_assoc, ht]⟩
      have hwp_sub : IsSubstr U (w ++ p) := hwp_pre_rc.isInfix.trans hsub
      have hocc_wp : occ U (w ++ p) = occ U (w ++ [a]) := by
        have h1 : occ U (w ++ (a :: rest)) ≤ occ U (w ++ p) := occ_le_of_prefix hwp_pre_rc
        have h2 : occ U (w ++ p) ≤ occ U (w ++ [a]) := occ_le_of_prefix hp_pre_wa
        omega
      have hrm_wp : IsRightMaximal U (w ++ p) := (isRightMaximal_iff U _).mpr ⟨hwp_sub, hcard_ge2⟩
      have heq_rc := eq_rightClosure_of_isRightMaximal hwa_sub hrm_wp hp_pre_wa hocc_wp
      have hlen_eq := congrArg List.length (heq_rc.trans hrc_eq.symm)
      simp only [List.length_append] at hlen_eq
      exact hpnelbl (List.IsPrefix.eq_of_length hplbl (by omega))
    · rcases hcase with ⟨hocc2, rfl⟩ | ⟨hocc1, rfl⟩
      · left
        refine ⟨bothClosure U (w ++ [a]), rfl, ?_, by rw [bothClosure_eq, ← hrc_eq]⟩
        rw [isRightMaximal_iff]
        refine ⟨hsub, ?_⟩
        by_contra hlt2
        have hcard_le1 : (rChar U (w ++ (a :: rest))).card ≤ 1 := by omega
        have hnot_suf : ¬ w ++ (a :: rest) <:+ U := by
          intro hsuf
          have := (h.occ_eq_one_of_suffix
            (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a rest)) hsuf).1
          omega
        have hne_empty : (rChar U (w ++ (a :: rest))).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          exact hnot_suf ((h.rChar_eq_empty_iff hsub
            (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a rest))).mp hempty)
        obtain ⟨c, hc⟩ := hne_empty
        have hcard1 : (rChar U (w ++ (a :: rest))).card = 1 := by
          have := Finset.card_pos.mpr ⟨c, hc⟩; omega
        have hocc_ext := h.occ_append_eq_of_card_rChar_one hsub
          (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a rest)) hc hcard1
        have hpre_ext : w ++ [a] <+: w ++ (a :: rest) ++ [c] :=
          hwa_pre.trans (List.prefix_append _ [c])
        have hle_len := length_le_length_rightClosure hwa_sub (mem_rChar_iff.mp hc) hpre_ext
          (hocc_ext.trans hocc_rc)
        rw [← hrc_eq, List.length_append, List.length_singleton] at hle_len
        omega
      · right
        refine ⟨rfl, (h.rChar_eq_empty_iff hsub
          (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a rest))).mpr ?_⟩
        obtain ⟨i, hi⟩ := isSubstr_iff_startPositions_nonempty.mp hsub
        have hpre := (mem_startPositions_iff.mp hi).2
        have hsub_drop : IsSubstr U (U.drop i) := (List.drop_suffix i U).isInfix
        have hocc_drop : occ U (U.drop i) = occ U (w ++ [a]) := by
          have h1 : occ U (U.drop i) ≤ occ U (w ++ (a :: rest)) := occ_le_of_prefix hpre
          have hpos : 0 < occ U (U.drop i) := isSubstr_iff_occ_pos.mp hsub_drop
          omega
        have hpre_wa : w ++ [a] <+: U.drop i := hwa_pre.trans hpre
        have hle := length_le_length_rightClosure hwa_sub hsub_drop hpre_wa hocc_drop
        rw [← hrc_eq] at hle
        have heq_drop : w ++ (a :: rest) = U.drop i :=
          List.IsPrefix.eq_of_length hpre (le_antisymm hpre.length_le hle)
        rw [heq_drop]
        exact List.drop_suffix i U

/-- Internal nodes of `CDAWG(T^R)` coincide exactly with `MRep(T^R)` (equivalently reversals of
`MRep(T)`). -/
theorem IsMarkedString.isCDAWGInternalNode_reverse_iff {S T : List α} {dollar hsh : α}
    (h : IsMarkedString S dollar hsh T) {w : List α} :
    IsCDAWGInternalNode T.reverse w ↔ IsMaximalRepeat T w.reverse := by
  have hrev := h.isMarkedString_reverse
  rw [← isMaximalRepeat_reverse_iff (S := T) (w := w.reverse), List.reverse_reverse]
  constructor
  · rintro ⟨_, hlc, rfl | hrm⟩
    · exact hrev.isMaximalRepeat_nil
    · exact (isMaximalRepeat_iff T.reverse w).mpr
        ⟨hlc ▸ hrev.isLeftMaximal_leftClosure (two_le_occ_of_isRightMaximal hrm), hrm⟩
  · intro hm
    exact ⟨hm.isSubstr, leftClosure_eq_self_of_isLeftMaximal hm.leftMaximal, Or.inr hm.rightMaximal⟩

/-- A left-oriented CDAWG edge of `T = $S#` arising from a left extension `(w, a)` of a maximal
repeat `w ∈ MRep(T)` with `a ∈ lChar T w` (Section 5 of `arXiv:2607.01636`). -/
def IsLeftOrientedCDAWGEdge (T : List α) (u v : CDAWGNode α) (a : α) : Prop :=
  ∃ w : List α, u = .internal w ∧ IsMaximalRepeat T w ∧ a ∈ lChar T w ∧
    ((2 ≤ occ T (a :: w) ∧ v = .internal (bothClosure T (a :: w))) ∨
     (occ T (a :: w) = 1 ∧ v = .sink))

/-- Unfolding characterization of `IsLeftOrientedCDAWGEdge`. -/
theorem isLeftOrientedCDAWGEdge_iff {T : List α} {u v : CDAWGNode α} {a : α} :
    IsLeftOrientedCDAWGEdge T u v a ↔
      ∃ w : List α, u = .internal w ∧ IsMaximalRepeat T w ∧ a ∈ lChar T w ∧
        ((2 ≤ occ T (a :: w) ∧ v = .internal (bothClosure T (a :: w))) ∨
         (occ T (a :: w) = 1 ∧ v = .sink)) := by rfl

/-- For a repeated left extension `a :: w` of `T = $S#`, writing
`q = rightClosure T (a :: w) = a :: w ++ y` and `hNode = bothClosure T (a :: w) = z ++ q`, we have
`leftClosure T (a :: w) = z ++ (a :: w)`. -/
theorem IsMarkedString.leftClosure_cons_eq_of_bothClosure {S T : List α} {dollar hsh : α}
    (_h : IsMarkedString S dollar hsh T) {w z y : List α} {a : α}
    (haw : IsSubstr T (a :: w))
    (hq : rightClosure T (a :: w) = a :: w ++ y)
    (hh : bothClosure T (a :: w) = z ++ rightClosure T (a :: w)) :
    leftClosure T (a :: w) = z ++ (a :: w) := by
  set q := rightClosure T (a :: w)
  have hocc_q : occ T q = occ T (a :: w) := occ_rightClosure haw
  have hocc_h : occ T (bothClosure T (a :: w)) = occ T (a :: w) := by
    rw [bothClosure_eq, occ_leftClosure (isSubstr_rightClosure haw), hocc_q]
  have hzaw_pre : z ++ (a :: w) <+: bothClosure T (a :: w) :=
    ⟨y, by rw [hh, hq, List.append_assoc]⟩
  have hzaw_sub : IsSubstr T (z ++ (a :: w)) :=
    hzaw_pre.isInfix.trans
      (bothClosure_eq T (a :: w) ▸ isSubstr_leftClosure (isSubstr_rightClosure haw))
  have hocc_zaw : occ T (z ++ (a :: w)) = occ T (a :: w) := by
    have h1 : occ T (bothClosure T (a :: w)) ≤ occ T (z ++ (a :: w)) := occ_le_of_prefix hzaw_pre
    have h2 : occ T (z ++ (a :: w)) ≤ occ T (a :: w) := occ_le_of_suffix (List.suffix_append z _)
    omega
  have hsuf1 : z ++ (a :: w) <:+ leftClosure T (a :: w) :=
    suffix_leftClosure_of_mem haw hzaw_sub (List.suffix_append z _) hocc_zaw
  obtain ⟨z', hz'⟩ := suffix_leftClosure haw
  have hstart_q : startPositions T q = startPositions T (a :: w) := startPositions_rightClosure haw
  have hend_L : endPositions T (leftClosure T (a :: w)) = endPositions T (a :: w) :=
    endPositions_leftClosure haw
  have hsub_z'q : startPositions T q ⊆ (startPositions T (z' ++ q)).image (· + z'.length) := by
    intro i hi
    have hi_aw : i ∈ startPositions T (a :: w) := hstart_q ▸ hi
    have hj_aw : i + (a :: w).length ∈ endPositions T (a :: w) :=
      mem_startPositions_iff_add_mem_endPositions.mp hi_aw
    have hj_L : i + (a :: w).length ∈ endPositions T (leftClosure T (a :: w)) := hend_L.symm ▸ hj_aw
    have hge_L := endPositions_ge_length hj_L
    have hlen_L : (leftClosure T (a :: w)).length = z'.length + (a :: w).length := by
      have := congrArg List.length hz'; simpa [List.length_append] using this.symm
    have hge_z' : z'.length ≤ i := by omega
    have hi_L : i - z'.length ∈ startPositions T (leftClosure T (a :: w)) := by
      rw [mem_startPositions_iff_add_mem_endPositions]
      have : i - z'.length + (leftClosure T (a :: w)).length = i + (a :: w).length := by omega
      rwa [this]
    have hpre_L : z' ++ (a :: w) <+: T.drop (i - z'.length) :=
      hz' ▸ (mem_startPositions_iff.mp hi_L).2
    have htake_z' : (T.drop (i - z'.length)).take z'.length = z' :=
      (List.prefix_iff_eq_take.mp ((List.prefix_append z' _).trans hpre_L)).symm
    have hdrop_z' : (T.drop (i - z'.length)).drop z'.length = T.drop i := by
      rw [List.drop_drop, Nat.sub_add_cancel hge_z']
    have hpre_z'q : z' ++ q <+: T.drop (i - z'.length) := by
      obtain ⟨r, hr⟩ := (mem_startPositions_iff.mp hi).2
      refine ⟨r, ?_⟩
      calc z' ++ q ++ r = z' ++ (q ++ r) := List.append_assoc _ _ _
        _ = (T.drop (i - z'.length)).take z'.length ++ (T.drop (i - z'.length)).drop z'.length := by
          rw [htake_z', hdrop_z', hr]
        _ = T.drop (i - z'.length) := List.take_append_drop _ _
    exact Finset.mem_image.mpr
      ⟨i - z'.length, mem_startPositions_iff.mpr
        ⟨by have := (mem_startPositions_iff.mp hi).1; omega, hpre_z'q⟩, Nat.sub_add_cancel hge_z'⟩
  have hocc_z'q : occ T (z' ++ q) = occ T q := by
    have h1 : occ T q ≤ occ T (z' ++ q) := by
      rw [occ_eq_card_startPositions, occ_eq_card_startPositions]
      exact (Finset.card_le_card hsub_z'q).trans Finset.card_image_le
    exact le_antisymm (occ_le_of_suffix (List.suffix_append z' q)) h1
  have hz'q_sub : IsSubstr T (z' ++ q) := isSubstr_iff_occ_pos.mpr (by
    rw [hocc_z'q, hocc_q]; exact isSubstr_iff_occ_pos.mp haw)
  have hle_z' := length_le_length_leftClosure (isSubstr_rightClosure haw) hz'q_sub
    (List.suffix_append z' q) hocc_z'q
  rw [← bothClosure_eq, hh] at hle_z'
  simp only [List.length_append] at hle_z'
  have hlen_eq : (z ++ (a :: w)).length = (leftClosure T (a :: w)).length := by
    have h1 := hsuf1.length_le
    have h2 : (leftClosure T (a :: w)).length = z'.length + (a :: w).length := by
      have := congrArg List.length hz'; simpa [List.length_append] using this.symm
    simp only [List.length_append] at h1 ⊢
    omega
  exact (List.IsSuffix.eq_of_length hsuf1 hlen_eq).symm

/-- For a unique occurrence `a :: w` (`occ T (a :: w) = 1`) starting at `pos`, its left-closure is
`T.take pos ++ (a :: w)`, and its reversal is `w.reverse ++ (T.take (pos + 1)).reverse`. -/
theorem leftClosure_of_occ_one {T w : List α} {a : α} (hocc1 : occ T (a :: w) = 1)
    {pos : ℕ} (hpos : pos ∈ startPositions T (a :: w)) :
    leftClosure T (a :: w) = T.take pos ++ (a :: w) ∧
      (leftClosure T (a :: w)).reverse = w.reverse ++ (T.take (pos + 1)).reverse := by
  have haw : IsSubstr T (a :: w) :=
    isSubstr_iff_startPositions_nonempty.mpr ⟨pos, hpos⟩
  have hpre_pos := (mem_startPositions_iff.mp hpos).2
  have htake_eq : T.take pos ++ (a :: w) = T.take (pos + (a :: w).length) := by
    rw [List.take_add, (List.prefix_iff_eq_take.mp hpre_pos).symm]
  have hsub_tp : IsSubstr T (T.take pos ++ (a :: w)) := by
    rw [htake_eq]; exact (List.take_prefix _ T).isInfix
  have hocc_tp : occ T (T.take pos ++ (a :: w)) = 1 := by
    have h1 : occ T (T.take pos ++ (a :: w)) ≤ occ T (a :: w) :=
      occ_le_of_suffix (List.suffix_append (T.take pos) (a :: w))
    have hpos_occ : 0 < occ T (T.take pos ++ (a :: w)) := isSubstr_iff_occ_pos.mp hsub_tp
    omega
  have hsuf1 : T.take pos ++ (a :: w) <:+ leftClosure T (a :: w) :=
    suffix_leftClosure_of_mem haw hsub_tp (List.suffix_append _ _) (hocc_tp.trans hocc1.symm)
  obtain ⟨z, hz⟩ := suffix_leftClosure haw
  obtain ⟨i, hi⟩ := isSubstr_iff_startPositions_nonempty.mp (isSubstr_leftClosure haw)
  have hi_aw : i + z.length ∈ startPositions T (a :: w) := by
    have hpre_L := (mem_startPositions_iff.mp hi).2
    rw [← hz] at hpre_L
    obtain ⟨r, hr⟩ := hpre_L
    have hdrop := congrArg (List.drop z.length) hr
    rw [List.append_assoc, List.drop_left, List.drop_drop] at hdrop
    have hle_i : i + z.length ≤ T.length := by
      have hlen := startPositions_le_length hi
      rw [← hz, List.length_append] at hlen
      omega
    exact mem_startPositions_iff.mpr ⟨hle_i, r, hdrop⟩
  have heq_pos : i + z.length = pos := by
    have hcard1 : (startPositions T (a :: w)).card ≤ 1 := by
      rw [← occ_eq_card_startPositions]; omega
    exact Finset.card_le_one.mp hcard1 _ hi_aw _ hpos
  have hpos_lt : pos < T.length := startPositions_lt_length_of_ne_nil hpos (List.cons_ne_nil a w)
  have hlen_eq : (T.take pos ++ (a :: w)).length = (leftClosure T (a :: w)).length := by
    have h1 := hsuf1.length_le
    have h2 : (leftClosure T (a :: w)).length = z.length + (a :: w).length := by
      have := congrArg List.length hz; simpa [List.length_append] using this.symm
    have h3 : (T.take pos).length = pos := List.length_take_of_le hpos_lt.le
    simp only [List.length_append, h3] at h1 ⊢
    omega
  have hlc : leftClosure T (a :: w) = T.take pos ++ (a :: w) :=
    (List.IsSuffix.eq_of_length hsuf1 hlen_eq).symm
  refine ⟨hlc, ?_⟩
  have hget_pos : T[pos]'hpos_lt = a := by
    rw [List.drop_eq_getElem_cons hpos_lt, List.cons_prefix_cons] at hpre_pos
    exact hpre_pos.1.symm
  have htake1 : T.take (pos + 1) = T.take pos ++ [a] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hpos_lt, hget_pos, Option.toList_some]
  rw [hlc, htake1]
  simp [List.append_assoc]

/-- Exact orientation-reversal equivalence between `CDAWG(T^R)` edges and left-oriented CDAWG
edges of `T = $S#`. -/
theorem IsMarkedString.cdawgEdge_reverse_iff_leftOriented {S T : List α} {dollar hsh : α}
    (h : IsMarkedString S dollar hsh T) {u v : CDAWGNode α} {a : α} :
    (∃ lbl : List α, lbl.head? = some a ∧ IsCDAWGEdge T.reverse u v lbl) ↔
      IsLeftOrientedCDAWGEdge T u.reverse v.reverse a := by
  have hrev_sent := h.hasUniqueEndSentinel_reverse
  constructor
  · rintro ⟨lbl, hhead, hedge⟩
    obtain ⟨w, a', rest, rfl, hw, rfl, ha', _, hcase⟩ :=
      hrev_sent.isCDAWGEdge_iff_rightClosure.mp hedge
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hwm : IsMaximalRepeat T w.reverse := (h.isCDAWGInternalNode_reverse_iff).mp hw
    have ha_lchar : a' ∈ lChar T w.reverse := by
      rw [← rChar_reverse]; simpa using ha'
    refine ⟨w.reverse, rfl, hwm, ha_lchar, ?_⟩
    rcases hcase with ⟨hocc2, rfl⟩ | ⟨hocc1, rfl⟩
    · left
      have hocc2_T : 2 ≤ occ T (a' :: w.reverse) := by
        rw [← occ_reverse T (a' :: w.reverse)]; simpa [List.reverse_cons] using hocc2
      have hbc : (bothClosure T.reverse (w ++ [a'])).reverse = bothClosure T (a' :: w.reverse) := by
        have h1 := h.bothClosure_reverse hocc2_T
        simpa [List.reverse_cons] using congrArg List.reverse h1
      exact ⟨hocc2_T, by simp [hbc]⟩
    · right
      have hocc1_T : occ T (a' :: w.reverse) = 1 := by
        rw [← occ_reverse T (a' :: w.reverse)]; simpa [List.reverse_cons] using hocc1
      exact ⟨hocc1_T, rfl⟩
  · rintro ⟨w, hu, hwm, ha, hcase⟩
    have hu_eq : u = .internal w.reverse := by
      have := congrArg CDAWGNode.reverse hu
      rwa [CDAWGNode.reverse_reverse, CDAWGNode.reverse_internal] at this
    subst hu_eq
    have hw_int : IsCDAWGInternalNode T.reverse w.reverse :=
      (h.isCDAWGInternalNode_reverse_iff).mpr (by simpa using hwm)
    have ha_rchar : a ∈ rChar T.reverse w.reverse := by
      rwa [rChar_reverse]
    have hwa_sub : IsSubstr T.reverse (w.reverse ++ [a]) := mem_rChar_iff.mp ha_rchar
    obtain ⟨rest, hrest⟩ := prefix_rightClosure hwa_sub
    refine ⟨a :: rest, rfl, hrev_sent.isCDAWGEdge_iff_rightClosure.mpr ?_⟩
    refine ⟨w.reverse, a, rest, rfl, hw_int, rfl, ha_rchar,
      by simpa [List.append_assoc] using hrest, ?_⟩
    rcases hcase with ⟨hocc2, hv⟩ | ⟨hocc1, hv⟩
    · left
      have hocc2_R : 2 ≤ occ T.reverse (w.reverse ++ [a]) := by
        rw [← List.reverse_cons, occ_reverse]; exact hocc2
      have hbc : bothClosure T.reverse (w.reverse ++ [a]) = (bothClosure T (a :: w)).reverse := by
        have h1 := h.bothClosure_reverse hocc2
        simpa [List.reverse_cons] using h1
      have hv_eq : v = .internal (bothClosure T (a :: w)).reverse := by
        have := congrArg CDAWGNode.reverse hv
        rwa [CDAWGNode.reverse_reverse, CDAWGNode.reverse_internal] at this
      exact ⟨hocc2_R, by rw [hv_eq, hbc]⟩
    · right
      have hocc1_R : occ T.reverse (w.reverse ++ [a]) = 1 := by
        rw [← List.reverse_cons, occ_reverse]; exact hocc1
      have hv_eq : v = .sink := by
        have := congrArg CDAWGNode.reverse hv
        rwa [CDAWGNode.reverse_reverse, CDAWGNode.reverse_sink] at this
      exact ⟨hocc1_R, hv_eq⟩

/-- Explicit label formula for every edge of `CDAWG(T^R)` in terms of `T = $S#`:
1. If `2 ≤ occ T (a :: w)`, writing `rightClosure T (a :: w) = a :: w ++ y` and
   `bothClosure T (a :: w) = z ++ rightClosure T (a :: w)`, the unique edge from `w^R` beginning
   with `a` targets `(bothClosure T (a :: w))^R` with label `a :: z^R`.
2. If `occ T (a :: w) = 1` with unique start position `pos`, the unique edge from `w^R` beginning
   with `a` targets `sink` with label `(T.take (pos + 1)).reverse`. -/
theorem IsMarkedString.cdawgEdge_reverse_label_spec {S T : List α} {dollar hsh : α}
    (h : IsMarkedString S dollar hsh T) {w : List α} (hw : IsMaximalRepeat T w)
    {a : α} (ha : a ∈ lChar T w) :
    (∀ {z y : List α}, 2 ≤ occ T (a :: w) →
      rightClosure T (a :: w) = a :: w ++ y →
      bothClosure T (a :: w) = z ++ rightClosure T (a :: w) →
      IsCDAWGEdge T.reverse (.internal w.reverse) (.internal (bothClosure T (a :: w)).reverse)
        (a :: z.reverse)) ∧
    (∀ {pos : ℕ}, occ T (a :: w) = 1 → pos ∈ startPositions T (a :: w) →
      IsCDAWGEdge T.reverse (.internal w.reverse) .sink (T.take (pos + 1)).reverse) := by
  have hrev_sent := h.hasUniqueEndSentinel_reverse
  have hw_int : IsCDAWGInternalNode T.reverse w.reverse :=
    (h.isCDAWGInternalNode_reverse_iff).mpr (by simpa using hw)
  have ha_rchar : a ∈ rChar T.reverse w.reverse := by rwa [rChar_reverse]
  have haw : IsSubstr T (a :: w) := mem_lChar_iff.mp ha
  constructor
  · intro z y hocc2 hq hh
    have hlc := h.leftClosure_cons_eq_of_bothClosure haw hq hh
    have hrc_R : rightClosure T.reverse (w.reverse ++ [a]) = w.reverse ++ (a :: z.reverse) := by
      have h1 := rightClosure_reverse (S := T) haw
      rw [List.reverse_cons, hlc] at h1
      simpa [List.append_assoc] using h1
    have hocc2_R : 2 ≤ occ T.reverse (w.reverse ++ [a]) := by
      rw [← List.reverse_cons, occ_reverse]; exact hocc2
    have hbc : bothClosure T.reverse (w.reverse ++ [a]) = (bothClosure T (a :: w)).reverse := by
      have h1 := h.bothClosure_reverse hocc2
      simpa [List.reverse_cons] using h1
    rw [hrev_sent.isCDAWGEdge_iff_rightClosure]
    exact ⟨w.reverse, a, z.reverse, rfl, hw_int, rfl, ha_rchar, hrc_R.symm,
      Or.inl ⟨hocc2_R, by rw [hbc]⟩⟩
  · intro pos hocc1 hpos
    have hlc := (leftClosure_of_occ_one hocc1 hpos).2
    have hrc_R : rightClosure T.reverse (w.reverse ++ [a]) =
        w.reverse ++ (T.take (pos + 1)).reverse := by
      have h1 := rightClosure_reverse (S := T) haw
      rw [List.reverse_cons, hlc] at h1
      exact h1
    have hpos_lt : pos < T.length := startPositions_lt_length_of_ne_nil hpos (List.cons_ne_nil a w)
    have hget_pos : T[pos]'hpos_lt = a := by
      have hpre := (mem_startPositions_iff.mp hpos).2
      rw [List.drop_eq_getElem_cons hpos_lt, List.cons_prefix_cons] at hpre
      exact hpre.1.symm
    have htake1 : (T.take (pos + 1)).reverse = a :: (T.take pos).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem hpos_lt, hget_pos, Option.toList_some,
        List.reverse_append]
      rfl
    have hocc1_R : occ T.reverse (w.reverse ++ [a]) = 1 := by
      rw [← List.reverse_cons, occ_reverse]; exact hocc1
    rw [hrev_sent.isCDAWGEdge_iff_rightClosure]
    exact ⟨w.reverse, a, (T.take pos).reverse, rfl, hw_int, htake1, ha_rchar, hrc_R.symm,
      Or.inr ⟨hocc1_R, rfl⟩⟩

/-- Uniqueness of outgoing CDAWG edge for a given source node and first label character. -/
theorem HasUniqueEndSentinel.cdawgEdge_unique {U : List α} {sentinel : α}
    (h : HasUniqueEndSentinel U sentinel) {u v₁ v₂ : CDAWGNode α} {lbl₁ lbl₂ : List α}
    (h1 : IsCDAWGEdge U u v₁ lbl₁) (h2 : IsCDAWGEdge U u v₂ lbl₂)
    (hhead : lbl₁.head? = lbl₂.head?) : v₁ = v₂ ∧ lbl₁ = lbl₂ := by
  obtain ⟨w₁, a₁, rest₁, rfl, _, rfl, _, hrc₁, hc₁⟩ :=
    h.isCDAWGEdge_iff_rightClosure.mp h1
  obtain ⟨w₂, a₂, rest₂, hw₂, _, rfl, _, hrc₂, hc₂⟩ :=
    h.isCDAWGEdge_iff_rightClosure.mp h2
  injection hw₂ with hw_eq; subst hw_eq
  simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
  have hlbl : a₁ :: rest₁ = a₁ :: rest₂ :=
    List.append_cancel_left (hrc₁.trans hrc₂.symm)
  refine ⟨?_, hlbl⟩
  rcases hc₁ with ⟨hocc2, rfl⟩ | ⟨hocc1, rfl⟩ <;> rcases hc₂ with ⟨hocc2', rfl⟩ | ⟨hocc1', rfl⟩
  · rfl
  · omega
  · omega
  · rfl

/-! ### Marker Deletion Helpers and Lemma 8 (`lem:marker`) -/

section MarkerDeletion

variable {S T : List α} {dollar hsh : α}

private theorem startPositions_cons_of_not_mem {c : α} {V x : List α}
    (hxne : x ≠ []) (hxc : c ∉ x) :
    startPositions (c :: V) x = (startPositions V x).image (· + 1) := by
  ext i
  rw [mem_startPositions_iff, Finset.mem_image]
  constructor
  · rintro ⟨hi, hpre⟩
    cases i with
    | zero =>
      obtain ⟨a, x', rfl⟩ := List.exists_cons_of_ne_nil hxne
      simp only [List.drop_zero, List.cons_prefix_cons] at hpre
      exact (hxc (hpre.1 ▸ List.mem_cons_self)).elim
    | succ k =>
      refine ⟨k, mem_startPositions_iff.mpr ⟨by simp at hi; omega, by simpa using hpre⟩, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hkle, hpre⟩ := mem_startPositions_iff.mp hk
    exact ⟨by simp; omega, by simpa using hpre⟩

private theorem occ_cons_of_not_mem {c : α} {V x : List α}
    (hxne : x ≠ []) (hxc : c ∉ x) :
    occ (c :: V) x = occ V x := by
  rw [occ_eq_card_startPositions, occ_eq_card_startPositions,
    startPositions_cons_of_not_mem hxne hxc,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]

private theorem rChar_cons_of_not_mem {c : α} {V x : List α} (hc : c ∉ V)
    (hxne : x ≠ []) (hxc : c ∉ x) :
    rChar (c :: V) x = rChar V x := by
  ext a
  rw [mem_rChar_iff, mem_rChar_iff]
  rcases eq_or_ne a c with rfl | hne
  · constructor
    · intro hsub
      obtain ⟨s, t, hst⟩ := hsub
      cases s with
      | nil =>
        obtain ⟨b, x', rfl⟩ := List.exists_cons_of_ne_nil hxne
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
        exact (hxc (hst.1 ▸ List.mem_cons_self)).elim
      | cons d s' =>
        simp only [List.cons_append, List.cons.injEq] at hst
        have hmem : a ∈ V := by rw [← hst.2]; simp
        exact (hc hmem).elim
    · intro hsub
      exact (hc (hsub.subset (by simp))).elim
  · exact isSubstr_cons_of_not_mem (by simp [hxc, Ne.symm hne])

private theorem rightClosure_cons_of_not_mem {c : α} {V x : List α} (hc : c ∉ V)
    (hx : IsSubstr V x) (hxne : x ≠ []) :
    rightClosure (c :: V) x = rightClosure V x := by
  have hxc : c ∉ x := fun hm ↦ hc (hx.subset hm)
  have hsub_c : IsSubstr (c :: V) x := (isSubstr_cons_of_not_mem hxc).mpr hx
  have hrcV_sub : IsSubstr V (rightClosure V x) := isSubstr_rightClosure hx
  have hrcV_nc : c ∉ rightClosure V x := fun hm ↦ hc (hrcV_sub.subset hm)
  have hrcV_ne : rightClosure V x ≠ [] := by
    intro hnil; have := prefix_rightClosure hx; rw [hnil] at this
    exact hxne (List.prefix_nil.mp this)
  have hrcC_sub := isSubstr_rightClosure hsub_c
  have hrcC_nc : c ∉ rightClosure (c :: V) x := by
    intro hmem
    obtain ⟨s, t, hst⟩ := hrcC_sub
    cases s with
    | nil =>
      obtain ⟨b, x', hx'⟩ := List.exists_cons_of_ne_nil hxne
      have hpre := prefix_rightClosure hsub_c
      obtain ⟨r, hr⟩ := hpre
      rw [← hr, hx'] at hst
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
      exact hxc (hx' ▸ hst.1 ▸ List.mem_cons_self)
    | cons d s' =>
      simp only [List.cons_append, List.cons.injEq] at hst
      exact hc (hst.2 ▸ List.mem_append_left t (List.mem_append_right s' hmem))
  have hrcC_ne : rightClosure (c :: V) x ≠ [] := by
    intro hnil; have := prefix_rightClosure hsub_c; rw [hnil] at this
    exact hxne (List.prefix_nil.mp this)
  have h1 : rightClosure V x <+: rightClosure (c :: V) x :=
    prefix_rightClosure_of_mem hsub_c ((isSubstr_cons_of_not_mem hrcV_nc).mpr hrcV_sub)
      (prefix_rightClosure hx)
      (by rw [occ_cons_of_not_mem hxne hxc, occ_cons_of_not_mem hrcV_ne hrcV_nc,
        occ_rightClosure hx])
  have h2 : rightClosure (c :: V) x <+: rightClosure V x :=
    prefix_rightClosure_of_mem hx ((isSubstr_cons_of_not_mem hrcC_nc).mp hrcC_sub)
      (prefix_rightClosure hsub_c)
      (by rw [← occ_cons_of_not_mem hxne hxc, ← occ_cons_of_not_mem hrcC_ne hrcC_nc,
        occ_rightClosure hsub_c])
  exact List.IsPrefix.eq_of_length h2 (le_antisymm h2.length_le h1.length_le)

private theorem leftClosure_cons_of_two_le_occ {c : α} {V x : List α} (hc : c ∉ V)
    (hx : IsSubstr V x) (hxne : x ≠ []) (hocc2 : 2 ≤ occ V x) :
    leftClosure (c :: V) x = leftClosure V x := by
  have hxc : c ∉ x := fun hm ↦ hc (hx.subset hm)
  have hsub_c : IsSubstr (c :: V) x := (isSubstr_cons_of_not_mem hxc).mpr hx
  have hlcV_sub := isSubstr_leftClosure hx
  have hlcV_nc : c ∉ leftClosure V x := fun hm ↦ hc (hlcV_sub.subset hm)
  have hlcV_ne : leftClosure V x ≠ [] := by
    intro hnil; have := suffix_leftClosure hx; rw [hnil] at this
    exact hxne (List.suffix_nil.mp this)
  have hlcC_sub := isSubstr_leftClosure hsub_c
  have hlcC_ne : leftClosure (c :: V) x ≠ [] := by
    intro hnil; have := suffix_leftClosure hsub_c; rw [hnil] at this
    exact hxne (List.suffix_nil.mp this)
  have hlcC_nc : c ∉ leftClosure (c :: V) x := by
    intro hmem
    have hocc_lc : occ (c :: V) (leftClosure (c :: V) x) = occ V x := by
      rw [occ_leftClosure hsub_c, occ_cons_of_not_mem hxne hxc]
    have hle1 : occ (c :: V) (leftClosure (c :: V) x) ≤ 1 := by
      rw [occ_eq_card_startPositions]
      refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
      have eq0 : ∀ i, i ∈ startPositions (c :: V) (leftClosure (c :: V) x) → i = 0 := by
        intro i hi
        cases i with
        | zero => rfl
        | succ k =>
          have hpre := (mem_startPositions_iff.mp hi).2
          simp only [List.drop_succ_cons] at hpre
          exact (hc ((hpre.isInfix.trans (List.drop_suffix k V).isInfix).subset hmem)).elim
      exact (eq0 i₁ hi₁).trans (eq0 i₂ hi₂).symm
    omega
  have h1 : leftClosure V x <:+ leftClosure (c :: V) x :=
    suffix_leftClosure_of_mem hsub_c ((isSubstr_cons_of_not_mem hlcV_nc).mpr hlcV_sub)
      (suffix_leftClosure hx)
      (by rw [occ_cons_of_not_mem hxne hxc, occ_cons_of_not_mem hlcV_ne hlcV_nc,
        occ_leftClosure hx])
  have h2 : leftClosure (c :: V) x <:+ leftClosure V x :=
    suffix_leftClosure_of_mem hx ((isSubstr_cons_of_not_mem hlcC_nc).mp hlcC_sub)
      (suffix_leftClosure hsub_c)
      (by rw [← occ_cons_of_not_mem hxne hxc, ← occ_cons_of_not_mem hlcC_ne hlcC_nc,
        occ_leftClosure hsub_c])
  exact List.IsSuffix.eq_of_length h2 (le_antisymm h2.length_le h1.length_le)

/-- **Lemma 8**: Let `T = $S#`. Reversing the left-oriented CDAWG topology
of `T` (which gives `CDAWG(T^R)`) and deleting the unique edge from the root `[]` whose label
begins with `#` yields `CDAWG(S^R$)`:
1. The internal node sets of `CDAWG(S^R$)` and `CDAWG(T^R)` are identical.
2. The edge set of `CDAWG(S^R$)` is exactly the edge set of `CDAWG(T^R)` minus the edge from
   `.internal []` whose label starts with `hsh`.
3. Every edge of `CDAWG(T^R)` whose label contains `hsh` is uniquely the sink edge
   `.internal [] →[T^R] .sink` (and this edge exists in `CDAWG(T^R)`). -/
theorem IsMarkedString.marker_deletion_yields_cdawg (h : IsMarkedString S dollar hsh T) :
    (∀ w : List α, IsCDAWGInternalNode (revDollar S dollar) w ↔ IsCDAWGInternalNode T.reverse w) ∧
    (∀ u v : CDAWGNode α, ∀ lbl : List α,
      IsCDAWGEdge (revDollar S dollar) u v lbl ↔
        IsCDAWGEdge T.reverse u v lbl ∧ ¬ (u = .internal [] ∧ lbl.head? = some hsh)) ∧
    IsCDAWGEdge T.reverse (.internal []) .sink T.reverse ∧
    (∀ u v : CDAWGNode α, ∀ lbl : List α,
      IsCDAWGEdge T.reverse u v lbl →
        (hsh ∈ lbl ↔ u = .internal [] ∧ v = .sink ∧ lbl = T.reverse)) := by
  have hV_nh : hsh ∉ revDollar S dollar := hash_not_mem_revDollar h
  have hTR : T.reverse = hsh :: revDollar S dollar := h.reverse_eq
  have hsent_V : HasUniqueEndSentinel (revDollar S dollar) dollar :=
    hasUniqueEndSentinel_revDollar h.dollar_not_mem
  have hsent_TR : HasUniqueEndSentinel T.reverse dollar := h.hasUniqueEndSentinel_reverse
  have hnode : ∀ w : List α,
      IsCDAWGInternalNode (revDollar S dollar) w ↔ IsCDAWGInternalNode T.reverse w := by
    intro w
    rcases eq_or_ne w [] with rfl | hwne
    · simp only [isCDAWGInternalNode_iff, List.nil_infix, leftClosure_nil_eq, true_and, true_or]
    · constructor
      · rintro ⟨hsub, hlc, hnil | hrm⟩
        · exact (hwne hnil).elim
        · have hwnh : hsh ∉ w := fun hm ↦ hV_nh (hsub.subset hm)
          have hocc2 : 2 ≤ occ (revDollar S dollar) w := two_le_occ_of_isRightMaximal hrm
          rw [isCDAWGInternalNode_iff, hTR]
          refine ⟨(isSubstr_cons_of_not_mem hwnh).mpr hsub,
            (leftClosure_cons_of_two_le_occ hV_nh hsub hwne hocc2).trans hlc, Or.inr ?_⟩
          rw [isRightMaximal_iff, rChar_cons_of_not_mem hV_nh hwne hwnh]
          exact ⟨(isSubstr_cons_of_not_mem hwnh).mpr hsub, hrm.two_le_card⟩
      · rintro ⟨hsub, hlc, hnil | hrm⟩
        · exact (hwne hnil).elim
        · have hocc2_TR : 2 ≤ occ T.reverse w := two_le_occ_of_isRightMaximal hrm
          have hwnh : hsh ∉ w := by
            intro hm
            have hle1 : occ T.reverse w ≤ 1 := by
              rw [hTR, occ_eq_card_startPositions]
              refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
              have eq0 : ∀ i, i ∈ startPositions (hsh :: revDollar S dollar) w → i = 0 := by
                intro i hi
                cases i with
                | zero => rfl
                | succ k =>
                  have hpre := (mem_startPositions_iff.mp hi).2
                  simp only [List.drop_succ_cons] at hpre
                  exact (hV_nh
                    ((hpre.isInfix.trans (List.drop_suffix k _).isInfix).subset hm)).elim
              exact (eq0 i₁ hi₁).trans (eq0 i₂ hi₂).symm
            omega
          have hsubV : IsSubstr (revDollar S dollar) w :=
            (isSubstr_cons_of_not_mem hwnh).mp (hTR ▸ hsub)
          have hocc2_V : 2 ≤ occ (revDollar S dollar) w := by
            rwa [← occ_cons_of_not_mem hwne hwnh, ← hTR]
          rw [isCDAWGInternalNode_iff]
          refine ⟨hsubV, ?_, Or.inr ?_⟩
          · rw [← leftClosure_cons_of_two_le_occ hV_nh hsubV hwne hocc2_V, ← hTR]; exact hlc
          · rw [isRightMaximal_iff, ← rChar_cons_of_not_mem hV_nh hwne hwnh, ← hTR]
            exact ⟨hsubV, hrm.two_le_card⟩
  have hhash_edge : IsCDAWGEdge T.reverse (.internal []) .sink T.reverse := by
    have hpos_last : T.length - 1 ∈ startPositions T [hsh] := by
      rw [mem_startPositions_iff]
      refine ⟨by have := h.two_le_length; omega, ?_⟩
      rw [List.drop_eq_getElem_cons (by have := h.two_le_length; omega), h.getElem_last]
      exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩
    have hocc1 : occ T [hsh] = 1 := by
      have hpos_occ : 0 < occ T [hsh] :=
        isSubstr_iff_occ_pos.mp (isSubstr_iff_startPositions_nonempty.mpr ⟨_, hpos_last⟩)
      have hle1 : occ T [hsh] ≤ 1 := by
        rw [occ_eq_card_startPositions]
        refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
        have eq_last : ∀ i, i ∈ startPositions T [hsh] → i = T.length - 1 := by
          intro i hi
          have hilt := startPositions_lt_length_of_ne_nil hi (List.cons_ne_nil hsh [])
          have hpre := (mem_startPositions_iff.mp hi).2
          rw [List.drop_eq_getElem_cons hilt, List.cons_prefix_cons] at hpre
          by_contra hne
          exact h.getElem_ne_hash_of_lt_last (by omega) hpre.1.symm
        exact (eq_last i₁ hi₁).trans (eq_last i₂ hi₂).symm
      omega
    have hedge := (h.cdawgEdge_reverse_label_spec h.isMaximalRepeat_nil
      (h.mem_lChar_nil.mpr (by rw [h.eq_marked]; simp))).2 hocc1 hpos_last
    have htake_all : T.take (T.length - 1 + 1) = T := by
      have hlen : T.length - 1 + 1 = T.length := by have := h.two_le_length; omega
      rw [hlen, List.take_length]
    simpa [htake_all] using hedge
  have hhash_uniq : ∀ u v : CDAWGNode α, ∀ lbl : List α,
      IsCDAWGEdge T.reverse u v lbl →
        (hsh ∈ lbl ↔ u = .internal [] ∧ v = .sink ∧ lbl = T.reverse) := by
    intro u v lbl hedge
    constructor
    · intro hmem
      obtain ⟨w, a, rest, rfl, hw, rfl, ha, hrc, _⟩ :=
        hsent_TR.isCDAWGEdge_iff_rightClosure.mp hedge
      have hwV := (hnode w).mpr hw
      have hsub_TR : IsSubstr T.reverse (w ++ (a :: rest)) := by
        rw [hrc]; exact isSubstr_rightClosure (mem_rChar_iff.mp ha)
      rw [hTR] at hsub_TR
      obtain ⟨s, t, hst⟩ := hsub_TR
      cases s with
      | nil =>
        cases w with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
          have ha_eq : a = hsh := hst.1
          subst a
          have hhead : (hsh :: rest).head? = T.reverse.head? := by rw [hTR]; rfl
          have huniq := hsent_TR.cdawgEdge_unique hedge hhash_edge hhead
          exact ⟨rfl, huniq.1, huniq.2⟩
        | cons b w' =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
          exact (hV_nh (hwV.1.subset (hst.1 ▸ List.mem_cons_self))).elim
      | cons d s' =>
        simp only [List.cons_append, List.cons.injEq] at hst
        exact (hV_nh (hst.2 ▸ List.mem_append_left t
          (List.mem_append_right s' (List.mem_append_right w hmem)))).elim
    · rintro ⟨rfl, rfl, rfl⟩
      rw [hTR]; exact List.mem_cons_self
  have hedge_iff : ∀ u v : CDAWGNode α, ∀ lbl : List α,
      IsCDAWGEdge (revDollar S dollar) u v lbl ↔
        IsCDAWGEdge T.reverse u v lbl ∧ ¬ (u = .internal [] ∧ lbl.head? = some hsh) := by
    intro u v lbl
    rw [hsent_V.isCDAWGEdge_iff_rightClosure, hsent_TR.isCDAWGEdge_iff_rightClosure]
    constructor
    · rintro ⟨w, a, rest, rfl, hw, rfl, ha, hrc, hcase⟩
      have hwa_sub : IsSubstr (revDollar S dollar) (w ++ [a]) := mem_rChar_iff.mp ha
      have hwa_nh : hsh ∉ w ++ [a] := fun hm ↦ hV_nh (hwa_sub.subset hm)
      have ha_ne : a ≠ hsh := fun heq ↦ hwa_nh (by simp [heq])
      have hwa_ne : w ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a [])
      refine ⟨⟨w, a, rest, rfl, (hnode w).mp hw, rfl, ?_, ?_, ?_⟩, ?_⟩
      · rw [mem_rChar_iff, hTR]
        exact (isSubstr_cons_of_not_mem hwa_nh).mpr hwa_sub
      · rw [hTR, rightClosure_cons_of_not_mem hV_nh hwa_sub hwa_ne]; exact hrc
      · rcases hcase with ⟨hocc2, rfl⟩ | ⟨hocc1, rfl⟩
        · left
          have hocc2' : 2 ≤ occ T.reverse (w ++ [a]) := by
            rw [hTR, occ_cons_of_not_mem hwa_ne hwa_nh]; exact hocc2
          have hrc_sub :
              IsSubstr (revDollar S dollar) (rightClosure (revDollar S dollar) (w ++ [a])) :=
            isSubstr_rightClosure hwa_sub
          have hrc_ne : rightClosure (revDollar S dollar) (w ++ [a]) ≠ [] := by
            intro hnil; have := prefix_rightClosure hwa_sub; rw [hnil] at this
            exact hwa_ne (List.prefix_nil.mp this)
          have hocc2_rc :
              2 ≤ occ (revDollar S dollar) (rightClosure (revDollar S dollar) (w ++ [a])) := by
            rwa [occ_rightClosure hwa_sub]
          refine ⟨hocc2', ?_⟩
          rw [bothClosure_eq, bothClosure_eq, hTR,
            rightClosure_cons_of_not_mem hV_nh hwa_sub hwa_ne,
            leftClosure_cons_of_two_le_occ hV_nh hrc_sub hrc_ne hocc2_rc]
        · right
          rw [hTR, occ_cons_of_not_mem hwa_ne hwa_nh]
          exact ⟨hocc1, rfl⟩
      · rintro ⟨_, hhead⟩
        simp only [List.head?_cons, Option.some.injEq] at hhead
        exact ha_ne hhead
    · rintro ⟨⟨w, a, rest, rfl, hw, rfl, ha, hrc, hcase⟩, hnot⟩
      have hwV : IsCDAWGInternalNode (revDollar S dollar) w := (hnode w).mpr hw
      have hwnh : hsh ∉ w := fun hm ↦ hV_nh (hwV.1.subset hm)
      have ha_ne : a ≠ hsh := by
        intro heq; subst a
        have hwa_sub := mem_rChar_iff.mp ha
        rw [hTR] at hwa_sub
        obtain ⟨s, t, hst⟩ := hwa_sub
        cases s with
        | nil =>
          cases w with
          | nil => exact hnot ⟨rfl, rfl⟩
          | cons b w' =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
            exact hwnh (hst.1 ▸ List.mem_cons_self)
        | cons d s' =>
          simp only [List.cons_append, List.cons.injEq] at hst
          exact hV_nh (hst.2 ▸ List.mem_append_left t (List.mem_append_right s' (by simp)))
      have hwa_nh : hsh ∉ w ++ [a] := by simp [hwnh, Ne.symm ha_ne]
      have hwa_ne : w ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a [])
      have hwa_subV : IsSubstr (revDollar S dollar) (w ++ [a]) :=
        (isSubstr_cons_of_not_mem hwa_nh).mp (hTR ▸ mem_rChar_iff.mp ha)
      refine ⟨w, a, rest, rfl, hwV, rfl, mem_rChar_iff.mpr hwa_subV, ?_, ?_⟩
      · rw [hrc, hTR, rightClosure_cons_of_not_mem hV_nh hwa_subV hwa_ne]
      · rcases hcase with ⟨hocc2, rfl⟩ | ⟨hocc1, rfl⟩
        · left
          have hocc2V : 2 ≤ occ (revDollar S dollar) (w ++ [a]) := by
            rwa [← occ_cons_of_not_mem hwa_ne hwa_nh, ← hTR]
          have hrc_sub :
              IsSubstr (revDollar S dollar) (rightClosure (revDollar S dollar) (w ++ [a])) :=
            isSubstr_rightClosure hwa_subV
          have hrc_ne : rightClosure (revDollar S dollar) (w ++ [a]) ≠ [] := by
            intro hnil; have := prefix_rightClosure hwa_subV; rw [hnil] at this
            exact hwa_ne (List.prefix_nil.mp this)
          have hocc2_rc :
              2 ≤ occ (revDollar S dollar) (rightClosure (revDollar S dollar) (w ++ [a])) := by
            rwa [occ_rightClosure hwa_subV]
          refine ⟨hocc2V, ?_⟩
          rw [bothClosure_eq, bothClosure_eq, hTR,
            rightClosure_cons_of_not_mem hV_nh hwa_subV hwa_ne,
            leftClosure_cons_of_two_le_occ hV_nh hrc_sub hrc_ne hocc2_rc]
        · right
          rw [← occ_cons_of_not_mem hwa_ne hwa_nh, ← hTR]
          exact ⟨hocc1, rfl⟩
  exact ⟨hnode, hedge_iff, hhash_edge, hhash_uniq⟩

end MarkerDeletion

end CDAWGCompaction

end Papers.arxiv_2607_01636
