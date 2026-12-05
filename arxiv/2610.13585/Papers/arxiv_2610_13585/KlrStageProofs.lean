module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomislav Petrović, "How far is
   Kolmogorov-Loveland randomness from Martin-Löf randomness?", arXiv:2610.13585 (v1),
   https://arxiv.org/abs/2610.13585. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13585.KlrStage

/-!
# Local Stage Claims and Betting-Tree Invariants (`arXiv:2610.13585v1`, Section 4)

Formalizes the local tree invariants, measure bounds, and all Section 4 claims and lemmas for the
single-stage construction in `KlrStage.lean` (`KLR=_EMLR.tex`,
`L509-781`):

- Inductive finite binary betting-tree expansion `LeafExpansion`, composition
  (`LeafExpansion.bind_list`), path-assignment correspondence (`pathAssign`), and
  martingale/scan-rule invariants.
- Exact `LeafExpansion`, `AssignRefines`, and `condMeasZ` measure formulas for Phases F, R, and C.
- `claim_cl_F`, `claim_cl_R_minus`, `claim_cl_R`, `lemma_Z_cond_f_plus`, `lemma_FR_exit_seqs`,
  and `prop_stage`.
-/

public section

namespace Papers.arxiv_2610_13585

open Computability InformationTheory
open scoped ENNReal

section AssignAndEncHelpers

lemma assignPos_append (a b : FiniteAssignment) :
    assignPos (a ++ b) = assignPos a ++ assignPos b := by
  simp [assignPos_def]

lemma assignPos_cons (pb : ℕ × Bool) (a : FiniteAssignment) :
    assignPos (pb :: a) = pb.1 :: assignPos a := by
  simp [assignPos_def]

lemma assignPos_nil : assignPos [] = [] := by
  rw [assignPos_def, List.map_nil]

lemma AssignEquiv.mem_assignPos_iff {a b : FiniteAssignment} (h : AssignEquiv a b) {p : ℕ} :
    p ∈ assignPos a ↔ p ∈ assignPos b := by
  constructor <;> intro hp
  · obtain ⟨v, hv⟩ := Papers.arxiv_2610_13585.mem_assignPos_iff.mp hp
    exact Papers.arxiv_2610_13585.mem_assignPos_iff.mpr ⟨v, (assignEquiv_iff.mp h _).mp hv⟩
  · obtain ⟨v, hv⟩ := Papers.arxiv_2610_13585.mem_assignPos_iff.mp hp
    exact Papers.arxiv_2610_13585.mem_assignPos_iff.mpr ⟨v, (assignEquiv_iff.mp h _).mpr hv⟩

lemma AssignRefines.subset_assignPos {f a : FiniteAssignment} (h : AssignRefines f a) {p : ℕ}
    (hp : p ∈ assignPos a) : p ∈ assignPos f := by
  obtain ⟨v, hv⟩ := mem_assignPos_iff.mp hp
  exact mem_assignPos_iff.mpr ⟨v, assignRefines_iff.mp h (p, v) hv⟩

lemma AssignRefines.consistent_of_consistent {f g a : FiniteAssignment}
    (hfg : AssignRefines g f) (hgc : AssignConsistent g a) : AssignConsistent f a :=
  assignConsistent_iff.mpr fun x hx y hy heq ↦
    assignConsistent_iff.mp hgc x (assignRefines_iff.mp hfg x hx) y hy heq

lemma assignConsistent_of_assignRefines {f a : FiniteAssignment}
    (hf : IsSelfConsistent f) (hfa : AssignRefines f a) : AssignConsistent f a :=
  assignConsistent_iff.mpr fun x hx y hy heq ↦
    isSelfConsistent_iff.mp hf x hx y (assignRefines_iff.mp hfa y hy) heq

lemma assignRefines_of_assignConsistent_of_cover {f a : FiniteAssignment}
    (hcons : AssignConsistent f a) (hcov : ∀ pb ∈ a, pb.1 ∈ assignPos f) :
    AssignRefines f a := by
  rw [assignRefines_iff]
  rintro ⟨p, w⟩ hpb
  obtain ⟨v, hv⟩ := mem_assignPos_iff.mp (hcov (p, w) hpb)
  have hveq : v = w := assignConsistent_iff.mp hcons (p, v) hv (p, w) hpb rfl
  exact hveq ▸ hv

lemma assignEquiv_of_assignConsistent_of_cover {g : ℕ} {f₁ f₂ : FiniteAssignment}
    (hcons : AssignConsistent f₁ f₂)
    (hb₁ : ∀ pb ∈ f₁, pb.1 < g) (hc₁ : ∀ p < g, p ∈ assignPos f₁)
    (hb₂ : ∀ pb ∈ f₂, pb.1 < g) (hc₂ : ∀ p < g, p ∈ assignPos f₂) :
    AssignEquiv f₁ f₂ := by
  rw [assignEquiv_def]
  exact ⟨assignRefines_of_assignConsistent_of_cover hcons (fun pb hpb ↦ hc₁ pb.1 (hb₂ pb hpb)),
    assignRefines_of_assignConsistent_of_cover hcons.symm (fun pb hpb ↦ hc₂ pb.1 (hb₁ pb hpb))⟩

lemma not_assignConsistent_of_mem_neg {f a : FiniteAssignment} {p : ℕ} {v : Bool}
    (hf : (p, !v) ∈ f) (ha : (p, v) ∈ a) : ¬ AssignConsistent f a := by
  intro hcons
  have hneq := assignConsistent_iff.mp hcons (p, !v) hf (p, v) ha rfl
  cases v <;> simp at hneq

lemma encAssign_getElem {t : List Bool} {k : ℕ} (hk : k < t.length) :
    (encAssign t)[k]'(by rw [length_encAssign]; exact hk) = (encPos (t.take k), t[k]) := by
  have htake : t.take (k + 1) = t.take k ++ [t[k]] := List.take_succ_eq_append_getElem hk
  have hp : encAssign (t.take (k + 1)) <+: encAssign t :=
    isPrefix_encAssign_of_isPrefix (List.take_prefix _ _)
  have hi : k < (encAssign (t.take (k + 1))).length := by
    rw [length_encAssign, List.length_take, Nat.min_eq_left hk]; exact Nat.lt_succ_self _
  have h1 := List.IsPrefix.getElem hp hi
  have hlen_take : (encAssign (t.take k)).length = k := by
    rw [length_encAssign, List.length_take, Nat.min_eq_left hk.le]
  have h2 : (encAssign (t.take (k + 1)))[k]'hi = (encPos (t.take k), t[k]) := by
    have htake_eq : encAssign (t.take (k + 1)) =
        encAssign (t.take k) ++ [(encPos (t.take k), t[k])] := by
      rw [htake, encAssign_append_singleton]
    simp only [htake_eq, List.getElem_append_right hlen_take.le, hlen_take, Nat.sub_self,
      List.getElem_singleton]
  exact h1.symm.trans h2

lemma take_encAssign_of_isPrefix {s t : List Bool} (h : s <+: t) :
    (encAssign t).take s.length = encAssign s := by
  obtain ⟨r, hr⟩ := isPrefix_encAssign_of_isPrefix h
  rw [← hr]
  exact List.take_left' (length_encAssign s)

lemma encAssign_drop_succ_cons {s t : List Bool} (h : s <+: t) (hlt : s.length < t.length) :
    (encAssign t).drop s.length = (encPos s, t[s.length]) :: (encAssign t).drop (s.length + 1) := by
  have hlen : s.length < (encAssign t).length := by rw [length_encAssign]; exact hlt
  rw [List.drop_eq_getElem_cons hlen, encAssign_getElem hlt]
  obtain ⟨r, hr⟩ := h
  have htake : t.take s.length = s := by rw [← hr]; exact List.take_left' rfl
  rw [htake]

lemma mem_encAssign_drop_iff {t : List Bool} {k : ℕ} {pb : ℕ × Bool} :
    pb ∈ (encAssign t).drop k ↔
      ∃ i : ℕ, ∃ _ : i < t.length, k ≤ i ∧ (encPos (t.take i), t[i]) = pb := by
  constructor
  · intro hpb
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hpb
    rw [List.length_drop, length_encAssign] at hj
    rw [List.getElem_drop] at heq
    refine ⟨k + j, by omega, Nat.le_add_right k j, ?_⟩
    rw [← heq, encAssign_getElem (by omega)]
  · rintro ⟨i, hi, hki, rfl⟩
    have hj : i - k < ((encAssign t).drop k).length := by
      rw [List.length_drop, length_encAssign]; omega
    have hget : ((encAssign t).drop k)[i - k]'hj = (encPos (t.take i), t[i]) := by
      rw [List.getElem_drop]
      have hidx : k + (i - k) = i := Nat.add_sub_cancel' hki
      simp only [hidx]
      exact encAssign_getElem hi
    exact hget ▸ List.getElem_mem hj

lemma le_of_mem_encAssign_drop {t : List Bool} {k : ℕ} {pb : ℕ × Bool}
    (hpb : pb ∈ (encAssign t).drop k) : encPos (t.take k) ≤ pb.1 := by
  obtain ⟨i, hi, hki, heq⟩ := mem_encAssign_drop_iff.mp hpb
  rw [← congr_arg Prod.fst heq]
  rcases eq_or_lt_of_le hki with rfl | hlt
  · exact le_rfl
  · have hlen : (t.take k).length < (t.take i).length := by
      rw [List.length_take, List.length_take, Nat.min_eq_left (hki.trans hi.le),
        Nat.min_eq_left hi.le]
      exact hlt
    exact (encPos_lt_of_length_lt hlen).le

lemma lt_of_mem_encAssign_drop_succ {s t : List Bool} {pb : ℕ × Bool}
    (hpb : pb ∈ (encAssign t).drop (s.length + 1)) : encPos s < pb.1 := by
  obtain ⟨i, hi, hki, _⟩ := mem_encAssign_drop_iff.mp hpb
  have hlt : s.length < (t.take (s.length + 1)).length := by
    rw [List.length_take, Nat.min_eq_left (hki.trans hi.le)]; exact Nat.lt_succ_self _
  exact (encPos_lt_of_length_lt hlt).trans_le (le_of_mem_encAssign_drop hpb)

lemma nodup_assignPos_drop {a : FiniteAssignment} {k : ℕ} (hn : (assignPos a).Nodup) :
    (assignPos (a.drop k)).Nodup := by
  rw [assignPos_def] at hn ⊢
  rw [List.map_drop]
  exact (List.drop_sublist k (a.map Prod.fst)).nodup hn

lemma nodup_assignPos_filter {a : FiniteAssignment} {p : ℕ × Bool → Bool}
    (hn : (assignPos a).Nodup) : (assignPos (a.filter p)).Nodup := by
  rw [assignPos_def] at hn ⊢
  exact (List.filter_sublist.map Prod.fst).nodup hn

lemma encAssign_drop_append {x y : List Bool} {k : ℕ} (hk : k ≤ x.length) (hxy : x <+: y) :
    (encAssign x).drop k ++ (encAssign y).drop x.length = (encAssign y).drop k := by
  rw [← take_encAssign_of_isPrefix hxy, List.drop_take]
  have h1 := List.take_append_drop (x.length - k) ((encAssign y).drop k)
  rwa [List.drop_drop, Nat.add_sub_cancel' hk] at h1

lemma encAssign_take_append_neg_drop {t : List Bool} {k m : ℕ} (hkm : k ≤ m) (hmt : m < t.length)
    (v : Bool) :
    (encAssign (t.take m ++ [v])).drop k =
      ((encAssign t).drop k).take (m - k) ++ [(encPos (t.take m), v)] := by
  have hm_len : (t.take m).length = m := by rw [List.length_take, Nat.min_eq_left hmt.le]
  rw [encAssign_append_singleton,
    List.drop_append_of_le_length (by rw [length_encAssign, hm_len]; exact hkm),
    ← take_encAssign_of_isPrefix (List.take_prefix m t), hm_len, List.drop_take]

end AssignAndEncHelpers

section PathAndLeafExpansion

/-- Finite assignment generated along path `w` starting at root word `u₀` under scan rule `π`. -/
def pathAssign (π : List Bool → ℕ) (u₀ w : List Bool) : FiniteAssignment :=
  List.ofFn fun i : Fin w.length ↦ (π (u₀ ++ w.take i), w[i])

lemma pathAssign_def (π : List Bool → ℕ) (u₀ w : List Bool) :
    pathAssign π u₀ w = List.ofFn fun i : Fin w.length ↦ (π (u₀ ++ w.take i), w[i]) := by rfl

@[simp] lemma length_pathAssign (π : List Bool → ℕ) (u₀ w : List Bool) :
    (pathAssign π u₀ w).length = w.length := by
  simp [pathAssign]

@[simp] lemma pathAssign_nil (π : List Bool → ℕ) (u₀ : List Bool) :
    pathAssign π u₀ [] = [] := by rfl

lemma pathAssign_append (π : List Bool → ℕ) (u₀ w₁ w₂ : List Bool) :
    pathAssign π u₀ (w₁ ++ w₂) = pathAssign π u₀ w₁ ++ pathAssign π (u₀ ++ w₁) w₂ := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    rw [length_pathAssign, List.length_append] at hi₁
    rcases Nat.lt_or_ge i w₁.length with hlt | hge
    · rw [List.getElem_append_left (by rw [length_pathAssign]; exact hlt)]
      simp only [pathAssign, List.getElem_ofFn]
      simp [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
    · rw [List.getElem_append_right (by rw [length_pathAssign]; exact hge)]
      simp only [pathAssign, List.getElem_ofFn]
      have htake : (w₁ ++ w₂).take i = w₁ ++ w₂.take (i - w₁.length) := by
        rw [List.take_append, List.take_of_length_le hge]
      simp [htake, List.append_assoc, List.getElem_append_right hge]

lemma pathAssign_singleton (π : List Bool → ℕ) (u₀ : List Bool) (b : Bool) :
    pathAssign π u₀ [b] = [(π u₀, b)] := by
  apply List.ext_getElem <;> simp [pathAssign]

lemma pathAssign_cons (π : List Bool → ℕ) (u₀ : List Bool) (b : Bool) (w : List Bool) :
    pathAssign π u₀ (b :: w) = (π u₀, b) :: pathAssign π (u₀ ++ [b]) w := by
  change pathAssign π u₀ ([b] ++ w) = _
  rw [pathAssign_append, pathAssign_singleton, List.singleton_append]

lemma totalScanAssign_append (π : List Bool → ℕ) (a w : List Bool) :
    totalScanAssign π (a ++ w) = totalScanAssign π a ++ pathAssign π a w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [← List.append_assoc, totalScanAssign_append_singleton, ih, pathAssign_append,
      pathAssign_singleton, List.append_assoc]

/-- Inductive witness that root `StageLeaf` expands into binary leaf list `leaves` while emitting
internal bets `emits` (preserving `0 ≤ dotNu` and martingale conservation `d0 + d1 = 2 * d`). -/
inductive LeafExpansion : StageLeaf → List StageLeaf → List BetEmit → Prop
  | leaf (l : StageLeaf) : LeafExpansion l [l] []
  | branch {u : List Bool} {fa : FiniteAssignment} {d d0 d1 : ℚ}
      {p : ℕ} {leaves0 leaves1 leaves : List StageLeaf}
      {emits0 emits1 emits : List BetEmit} :
      p ∉ assignPos fa →
      0 ≤ d0 → 0 ≤ d1 → d0 + d1 = 2 * d →
      LeafExpansion (u ++ [false], fa ++ [(p, false)], d0) leaves0 emits0 →
      LeafExpansion (u ++ [true], fa ++ [(p, true)], d1) leaves1 emits1 →
      leaves.Perm (leaves0 ++ leaves1) →
      emits.Perm ((u, p, d0, d1) :: (emits0 ++ emits1)) →
      LeafExpansion (u, fa, d) leaves emits

lemma LeafExpansion.perm {root : StageLeaf} {leaves leaves' : List StageLeaf}
    {emits emits' : List BetEmit} (h : LeafExpansion root leaves emits)
    (hl : leaves'.Perm leaves) (he : emits'.Perm emits) :
    LeafExpansion root leaves' emits' := by
  cases h with
  | leaf _ =>
    rw [List.perm_singleton.mp hl, List.perm_nil.mp he]
    exact LeafExpansion.leaf _
  | branch hp hd0 hd1 hsum h0 h1 hlp hep =>
    exact LeafExpansion.branch hp hd0 hd1 hsum h0 h1 (hl.trans hlp) (he.trans hep)

private lemma perm_append_four {α : Type*} (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  rw [List.append_assoc, List.append_assoc]
  refine List.Perm.append_left a ?_
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.Perm.append_right d (List.perm_append_comm)

lemma LeafExpansion.bind_list {root : StageLeaf} {leaves : List StageLeaf} {emits : List BetEmit}
    {L : StageLeaf → List StageLeaf} {E : StageLeaf → List BetEmit}
    (h : LeafExpansion root leaves emits) (hsub : ∀ l ∈ leaves, LeafExpansion l (L l) (E l)) :
    LeafExpansion root (leaves.flatMap L) (emits ++ leaves.flatMap E) := by
  induction h with
  | leaf l =>
    simpa using hsub l (List.mem_singleton_self l)
  | @branch u fa d d0 d1 p leaves0 leaves1 leaves emits0 emits1 emits hp hd0 hd1 hsum h0 h1 hlp hep
      ih0 ih1 =>
    have h0' := ih0 (fun l hl ↦ hsub l (hlp.mem_iff.mpr (List.mem_append_left leaves1 hl)))
    have h1' := ih1 (fun l hl ↦ hsub l (hlp.mem_iff.mpr (List.mem_append_right leaves0 hl)))
    have hpermL : (leaves.flatMap L).Perm (leaves0.flatMap L ++ leaves1.flatMap L) :=
      (hlp.flatMap (fun _ _ ↦ List.Perm.refl _)).trans (by simp [List.flatMap_append])
    have hpermE : (emits ++ leaves.flatMap E).Perm
        ((u, p, d0, d1) :: ((emits0 ++ leaves0.flatMap E) ++ (emits1 ++ leaves1.flatMap E))) := by
      have hp1 : (emits ++ leaves.flatMap E).Perm
          (((u, p, d0, d1) :: (emits0 ++ emits1)) ++ (leaves0.flatMap E ++ leaves1.flatMap E)) :=
        hep.append ((hlp.flatMap (fun _ _ ↦ List.Perm.refl _)).trans
          (by simp [List.flatMap_append]))
      refine hp1.trans ?_
      rw [List.cons_append]
      exact List.Perm.cons _ (perm_append_four emits0 emits1 _ _)
    exact LeafExpansion.branch hp hd0 hd1 hsum h0' h1' hpermL hpermE

lemma LeafExpansion.mem_leaves_prefix {root : StageLeaf} {leaves : List StageLeaf}
    {emits : List BetEmit} (h : LeafExpansion root leaves emits) {l : StageLeaf}
    (hl : l ∈ leaves) : root.1 <+: l.1 := by
  induction h generalizing l with
  | leaf r =>
    rw [List.mem_singleton.mp hl]
  | branch _ _ _ _ _ _ hlp _ ih0 ih1 =>
    rcases List.mem_append.mp (hlp.mem_iff.mp hl) with h0 | h1
    · exact (List.prefix_append _ _).trans (ih0 h0)
    · exact (List.prefix_append _ _).trans (ih1 h1)

lemma LeafExpansion.mem_emits_prefix {root : StageLeaf} {leaves : List StageLeaf}
    {emits : List BetEmit} (h : LeafExpansion root leaves emits) {e : BetEmit}
    (he : e ∈ emits) : root.1 <+: e.1 := by
  induction h generalizing e with
  | leaf _ => simp at he
  | branch _ _ _ _ _ _ _ hep ih0 ih1 =>
    rcases List.mem_cons.mp (hep.mem_iff.mp he) with rfl | hrest
    · exact List.prefix_rfl
    · rcases List.mem_append.mp hrest with h0 | h1
      · exact (List.prefix_append _ _).trans (ih0 h0)
      · exact (List.prefix_append _ _).trans (ih1 h1)

lemma LeafExpansion.mem_emits_props {root : StageLeaf} {leaves : List StageLeaf}
    {emits : List BetEmit} (h : LeafExpansion root leaves emits) {e : BetEmit}
    (he : e ∈ emits) :
    root.1 <+: e.1 ∧ 0 ≤ e.2.2.1 ∧ 0 ≤ e.2.2.2 ∧ e.2.1 ∉ assignPos root.2.1 := by
  induction h generalizing e with
  | leaf _ => simp at he
  | @branch u fa d d0 d1 p _ _ _ _ _ _ hp hd0 hd1 _ _ _ _ hep ih0 ih1 =>
    rcases List.mem_cons.mp (hep.mem_iff.mp he) with rfl | hrest
    · exact ⟨List.prefix_rfl, hd0, hd1, hp⟩
    · rcases List.mem_append.mp hrest with h0 | h1
      · obtain ⟨hpfx, hn0, hn1, hnot⟩ := ih0 h0
        refine ⟨(List.prefix_append _ _).trans hpfx, hn0, hn1, fun hmem ↦ hnot ?_⟩
        dsimp only
        rw [assignPos_append]
        exact List.mem_append_left _ hmem
      · obtain ⟨hpfx, hn0, hn1, hnot⟩ := ih1 h1
        refine ⟨(List.prefix_append _ _).trans hpfx, hn0, hn1, fun hmem ↦ hnot ?_⟩
        dsimp only
        rw [assignPos_append]
        exact List.mem_append_left _ hmem

private lemma nodup_assignPos_append_singleton_aux {fa : FiniteAssignment} {p : ℕ} (b : Bool)
    (hn : (assignPos fa).Nodup) (hp : p ∉ assignPos fa) :
    (assignPos (fa ++ [(p, b)])).Nodup := by
  rw [assignPos_append, assignPos_cons, assignPos_nil]
  exact List.nodup_append.mpr ⟨hn, List.nodup_singleton _,
    fun x hx y hy heq ↦ hp (by subst heq; rwa [List.mem_singleton.mp hy] at hx)⟩

lemma LeafExpansion.mem_leaves_props {root : StageLeaf} {leaves : List StageLeaf}
    {emits : List BetEmit} (h : LeafExpansion root leaves emits)
    (hnodup : (assignPos root.2.1).Nodup) (hnonneg : 0 ≤ root.2.2)
    {l : StageLeaf} (hl : l ∈ leaves) :
    root.1 <+: l.1 ∧ 0 ≤ l.2.2 ∧ AssignRefines l.2.1 root.2.1 ∧ (assignPos l.2.1).Nodup := by
  induction h generalizing l with
  | leaf r =>
    rw [List.mem_singleton.mp hl]
    exact ⟨List.prefix_rfl, hnonneg, assignRefines_iff.mpr (fun _ hmem ↦ hmem), hnodup⟩
  | @branch u fa d d0 d1 p leaves0 leaves1 leaves emits0 emits1 emits hp hd0 hd1 _ _ _ hlp _
      ih0 ih1 =>
    have hnd0 := nodup_assignPos_append_singleton_aux false hnodup hp
    have hnd1 := nodup_assignPos_append_singleton_aux true hnodup hp
    rcases List.mem_append.mp (hlp.mem_iff.mp hl) with h0 | h1
    · obtain ⟨hpfx, hn, href, hnd⟩ := ih0 hnd0 hd0 h0
      exact ⟨(List.prefix_append _ _).trans hpfx, hn,
        href.trans (assignRefines_iff.mpr fun pb hpb ↦ List.mem_append_left _ hpb), hnd⟩
    · obtain ⟨hpfx, hn, href, hnd⟩ := ih1 hnd1 hd1 h1
      exact ⟨(List.prefix_append _ _).trans hpfx, hn,
        href.trans (assignRefines_iff.mpr fun pb hpb ↦ List.mem_append_left _ hpb), hnd⟩

private lemma not_prefix_bool_opposite {u w₁ w₂ : List Bool} {b₁ b₂ : Bool} (hne : b₁ ≠ b₂)
    (h₁ : u ++ [b₁] <+: w₁) (h₂ : u ++ [b₂] <+: w₂) : ¬ (w₁ <+: w₂) := by
  intro hp
  have h12 := h₁.trans hp
  have hi1 : u.length < (u ++ [b₁]).length := by simp
  have hi2 : u.length < (u ++ [b₂]).length := by simp
  have hget1 := List.IsPrefix.getElem h12 hi1
  have hget2 := List.IsPrefix.getElem h₂ hi2
  simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
    at hget1 hget2
  exact hne (hget1.trans hget2.symm)

private lemma prefix_bool_ne {u w₁ w₂ : List Bool} {b₁ b₂ : Bool} (hne : b₁ ≠ b₂)
    (h₁ : u ++ [b₁] <+: w₁) (h₂ : u ++ [b₂] <+: w₂) : w₁ ≠ w₂ :=
  fun heq ↦ not_prefix_bool_opposite hne h₁ h₂ (heq ▸ List.prefix_rfl)

lemma LeafExpansion.nodup_fst_emits {root : StageLeaf} {leaves : List StageLeaf}
    {emits : List BetEmit} (h : LeafExpansion root leaves emits) :
    (emits.map Prod.fst).Nodup := by
  induction h with
  | leaf _ => simp
  | @branch u fa d d0 d1 p leaves0 leaves1 leaves emits0 emits1 emits _ _ _ _ h0 h1 _ hep
      ih0 ih1 =>
    refine (hep.map Prod.fst).nodup_iff.mpr ?_
    rw [List.map_cons, List.map_append, List.nodup_cons, List.nodup_append]
    refine ⟨?_, ⟨ih0, ih1, ?_⟩⟩
    · intro hmem
      rcases List.mem_append.mp hmem with hm0 | hm1
      · obtain ⟨e, he, heq⟩ := List.mem_map.mp hm0
        have hlen := List.IsPrefix.length_le (h0.mem_emits_prefix he)
        dsimp only at hlen; rw [heq] at hlen; simp only [List.length_append,
          List.length_singleton] at hlen; omega
      · obtain ⟨e, he, heq⟩ := List.mem_map.mp hm1
        have hlen := List.IsPrefix.length_le (h1.mem_emits_prefix he)
        dsimp only at hlen; rw [heq] at hlen; simp only [List.length_append,
          List.length_singleton] at hlen; omega
    · intro w0 hw0 w1 hw1 heq
      subst heq
      obtain ⟨e0, he0, heq0⟩ := List.mem_map.mp hw0
      obtain ⟨e1, he1, heq1⟩ := List.mem_map.mp hw1
      exact prefix_bool_ne Bool.false_ne_true (heq0 ▸ h0.mem_emits_prefix he0)
        (heq1 ▸ h1.mem_emits_prefix he1) rfl

lemma LeafExpansion.prefix_leaves_eq {root : StageLeaf} {leaves : List StageLeaf}
    {emits : List BetEmit} (h : LeafExpansion root leaves emits) :
    (leaves.map Prod.fst).Nodup ∧ ∀ l₁ ∈ leaves, ∀ l₂ ∈ leaves, l₁.1 <+: l₂.1 → l₁ = l₂ := by
  induction h with
  | leaf r =>
    simp
  | @branch u fa d d0 d1 p leaves0 leaves1 leaves emits0 emits1 emits _ _ _ _ h0 h1 hlp _
      ih0 ih1 =>
    have hnd : (leaves.map Prod.fst).Nodup := by
      refine (hlp.map Prod.fst).nodup_iff.mpr ?_
      rw [List.map_append, List.nodup_append]
      refine ⟨ih0.1, ih1.1, ?_⟩
      intro w0 hw0 w1 hw1 heq
      subst heq
      obtain ⟨l0, hl0, heq0⟩ := List.mem_map.mp hw0
      obtain ⟨l1, hl1, heq1⟩ := List.mem_map.mp hw1
      exact prefix_bool_ne Bool.false_ne_true (heq0 ▸ h0.mem_leaves_prefix hl0)
        (heq1 ▸ h1.mem_leaves_prefix hl1) rfl
    refine ⟨hnd, fun l₁ hl₁ l₂ hl₂ hp ↦ ?_⟩
    rcases List.mem_append.mp (hlp.mem_iff.mp hl₁) with h0₁ | h1₁ <;>
      rcases List.mem_append.mp (hlp.mem_iff.mp hl₂) with h0₂ | h1₂
    · exact ih0.2 l₁ h0₁ l₂ h0₂ hp
    · exact False.elim (not_prefix_bool_opposite Bool.false_ne_true
        (h0.mem_leaves_prefix h0₁) (h1.mem_leaves_prefix h1₂) hp)
    · exact False.elim (not_prefix_bool_opposite Bool.false_ne_true.symm
        (h1.mem_leaves_prefix h1₁) (h0.mem_leaves_prefix h0₂) hp)
    · exact ih1.2 l₁ h1₁ l₂ h1₂ hp

lemma LeafExpansion.not_leaf_prefix_emit {root : StageLeaf} {leaves : List StageLeaf}
    {emits : List BetEmit} (h : LeafExpansion root leaves emits) {l : StageLeaf}
    (hl : l ∈ leaves) {e : BetEmit} (he : e ∈ emits) : ¬ l.1 <+: e.1 := by
  induction h generalizing l e with
  | leaf _ => simp at he
  | @branch u fa d d0 d1 p _ _ _ _ _ _ _ _ _ _ h0 h1 hlp hep ih0 ih1 =>
    intro hp
    rcases List.mem_cons.mp (hep.mem_iff.mp he) with rfl | hrest
    · rcases List.mem_append.mp (hlp.mem_iff.mp hl) with hl0 | hl1
      · have hlen := List.IsPrefix.length_le (h0.mem_leaves_prefix hl0)
        have hlen' := List.IsPrefix.length_le hp
        dsimp only at hlen hlen'
        rw [List.length_append, List.length_singleton] at hlen; omega
      · have hlen := List.IsPrefix.length_le (h1.mem_leaves_prefix hl1)
        have hlen' := List.IsPrefix.length_le hp
        dsimp only at hlen hlen'
        rw [List.length_append, List.length_singleton] at hlen; omega
    · rcases List.mem_append.mp (hlp.mem_iff.mp hl) with hl0 | hl1 <;>
        rcases List.mem_append.mp hrest with he0 | he1
      · exact ih0 hl0 he0 hp
      · exact not_prefix_bool_opposite Bool.false_ne_true
          (h0.mem_leaves_prefix hl0) (h1.mem_emits_prefix he1) hp
      · exact not_prefix_bool_opposite Bool.false_ne_true.symm
          (h1.mem_leaves_prefix hl1) (h0.mem_emits_prefix he0) hp
      · exact ih1 hl1 he1 hp

lemma LeafExpansion.scan_unique {root : StageLeaf} {leaves : List StageLeaf}
    {emits : List BetEmit} (h : LeafExpansion root leaves emits)
    {e₁ e₂ : BetEmit} (he₁ : e₁ ∈ emits) (he₂ : e₂ ∈ emits)
    (hp : e₁.1 <+: e₂.1) (hne : e₁.1 ≠ e₂.1) : e₁.2.1 ≠ e₂.2.1 := by
  induction h generalizing e₁ e₂ with
  | leaf _ => simp at he₁
  | @branch u fa d d0 d1 p _ _ _ _ _ _ _ _ _ _ h0 h1 _ hep ih0 ih1 =>
    rcases List.mem_cons.mp (hep.mem_iff.mp he₁) with rfl | hr₁ <;>
      rcases List.mem_cons.mp (hep.mem_iff.mp he₂) with rfl | hr₂
    · exact absurd rfl hne
    · rcases List.mem_append.mp hr₂ with h20 | h21
      · exact fun heq ↦ (h0.mem_emits_props h20).2.2.2 (by
          dsimp only; rw [assignPos_append, assignPos_cons, assignPos_nil]
          exact List.mem_append_right _ (List.mem_singleton.mpr heq.symm))
      · exact fun heq ↦ (h1.mem_emits_props h21).2.2.2 (by
          dsimp only; rw [assignPos_append, assignPos_cons, assignPos_nil]
          exact List.mem_append_right _ (List.mem_singleton.mpr heq.symm))
    · rcases List.mem_append.mp hr₁ with h10 | h11
      · have hlen := List.IsPrefix.length_le (h0.mem_emits_prefix h10)
        have hlen' := List.IsPrefix.length_le hp
        dsimp only at hlen hlen'
        rw [List.length_append, List.length_singleton] at hlen; omega
      · have hlen := List.IsPrefix.length_le (h1.mem_emits_prefix h11)
        have hlen' := List.IsPrefix.length_le hp
        dsimp only at hlen hlen'
        rw [List.length_append, List.length_singleton] at hlen; omega
    · rcases List.mem_append.mp hr₁ with h10 | h11 <;>
        rcases List.mem_append.mp hr₂ with h20 | h21
      · exact ih0 h10 h20 hp hne
      · exact False.elim (not_prefix_bool_opposite Bool.false_ne_true
          (h0.mem_emits_prefix h10) (h1.mem_emits_prefix h21) hp)
      · exact False.elim (not_prefix_bool_opposite Bool.false_ne_true.symm
          (h1.mem_emits_prefix h11) (h0.mem_emits_prefix h20) hp)
      · exact ih1 h11 h21 hp hne

private lemma nodup_assignPos_append_singleton {fa : FiniteAssignment} {p : ℕ} (b : Bool)
    (hn : (assignPos fa).Nodup) (hp : p ∉ assignPos fa) :
    (assignPos (fa ++ [(p, b)])).Nodup := by
  rw [assignPos_append, assignPos_cons, assignPos_nil]
  exact List.nodup_append.mpr ⟨hn, List.nodup_singleton _,
    fun x hx y hy heq ↦ hp (by subst heq; rwa [List.mem_singleton.mp hy] at hx)⟩

lemma LeafExpansion.emit_prefix_leaf_mem_assignPos {root : StageLeaf} {leaves : List StageLeaf}
    {emits : List BetEmit} (h : LeafExpansion root leaves emits) (hn : (assignPos root.2.1).Nodup)
    (hnn : 0 ≤ root.2.2) {l : StageLeaf} (hl : l ∈ leaves) {e : BetEmit} (he : e ∈ emits)
    (hp : e.1 <+: l.1) : e.2.1 ∈ assignPos l.2.1 := by
  induction h generalizing l e with
  | leaf _ => simp at he
  | @branch u fa d d0 d1 p leaves0 leaves1 leaves emits0 emits1 emits hpf hd0 hd1 _ h0 h1 hlp hep
      ih0 ih1 =>
    have hnd0 := nodup_assignPos_append_singleton false hn hpf
    have hnd1 := nodup_assignPos_append_singleton true hn hpf
    rcases List.mem_cons.mp (hep.mem_iff.mp he) with rfl | hrest
    · rcases List.mem_append.mp (hlp.mem_iff.mp hl) with hl0 | hl1
      · have href := (h0.mem_leaves_props hnd0 hd0 hl0).2.2.1
        exact href.subset_assignPos (mem_assignPos_iff.mpr ⟨false,
          List.mem_append_right _ (by simp)⟩)
      · have href := (h1.mem_leaves_props hnd1 hd1 hl1).2.2.1
        exact href.subset_assignPos (mem_assignPos_iff.mpr ⟨true,
          List.mem_append_right _ (by simp)⟩)
    · rcases List.mem_append.mp (hlp.mem_iff.mp hl) with hl0 | hl1 <;>
        rcases List.mem_append.mp hrest with he0 | he1
      · exact ih0 hnd0 hd0 hl0 he0 hp
      · exact False.elim (not_prefix_bool_opposite Bool.false_ne_true.symm
          (h1.mem_emits_prefix he1) (h0.mem_leaves_prefix hl0) hp)
      · exact False.elim (not_prefix_bool_opposite Bool.false_ne_true
          (h0.mem_emits_prefix he0) (h1.mem_leaves_prefix hl1) hp)
      · exact ih1 hnd1 hd1 hl1 he1 hp

lemma LeafExpansion.biUnion_assignCyl_leaves {root : StageLeaf} {leaves : List StageLeaf}
    {emits : List BetEmit} (h : LeafExpansion root leaves emits) :
    (⋃ l ∈ leaves, assignCyl l.2.1) = assignCyl root.2.1 := by
  induction h with
  | leaf l => simp
  | @branch u fa d d0 d1 p leaves0 leaves1 leaves emits0 emits1 emits _ _ _ _ _ _ hlp _ ih0 ih1 =>
    have hsplit : assignCyl (fa ++ [(p, false)]) ∪ assignCyl (fa ++ [(p, true)]) =
        assignCyl fa := by
      ext α; simp only [Set.mem_union, assignCyl_append, Set.mem_inter_iff, mem_assignCyl_iff,
        List.mem_singleton, forall_eq]
      cases hα : α p <;> simp
    have hu : (⋃ l ∈ leaves, assignCyl l.2.1) =
        (⋃ l ∈ leaves0, assignCyl l.2.1) ∪ (⋃ l ∈ leaves1, assignCyl l.2.1) := by
      ext α; simp only [Set.mem_iUnion, Set.mem_union, exists_prop, hlp.mem_iff, List.mem_append]
      exact ⟨fun ⟨l, hl, hα⟩ ↦ hl.elim (fun h ↦ Or.inl ⟨l, h, hα⟩) (fun h ↦ Or.inr ⟨l, h, hα⟩),
        fun h ↦ h.elim (fun ⟨l, h0, hα⟩ ↦ ⟨l, Or.inl h0, hα⟩)
          (fun ⟨l, h1, hα⟩ ↦ ⟨l, Or.inr h1, hα⟩)⟩
    rw [hu, ih0, ih1, hsplit]

lemma LeafExpansion.disjoint_assignCyl_leaves {root : StageLeaf} {leaves : List StageLeaf}
    {emits : List BetEmit} (h : LeafExpansion root leaves emits)
    (hn : (assignPos root.2.1).Nodup) (hnn : 0 ≤ root.2.2) :
    ∀ l₁ ∈ leaves, ∀ l₂ ∈ leaves, l₁ ≠ l₂ → Disjoint (assignCyl l₁.2.1) (assignCyl l₂.2.1) := by
  induction h with
  | leaf r =>
    intro l₁ hl₁ l₂ hl₂ hne
    rw [List.mem_singleton.mp hl₁, List.mem_singleton.mp hl₂] at hne
    exact absurd rfl hne
  | @branch u fa d d0 d1 p leaves0 leaves1 leaves emits0 emits1 emits hp hd0 hd1 _ h0 h1 hlp _
      ih0 ih1 =>
    have hnd0 := nodup_assignPos_append_singleton false hn hp
    have hnd1 := nodup_assignPos_append_singleton true hn hp
    intro l₁ hl₁ l₂ hl₂ hne
    rcases List.mem_append.mp (hlp.mem_iff.mp hl₁) with h0₁ | h1₁ <;>
      rcases List.mem_append.mp (hlp.mem_iff.mp hl₂) with h0₂ | h1₂
    · exact ih0 hnd0 hd0 l₁ h0₁ l₂ h0₂ hne
    · have hr1 := (h0.mem_leaves_props hnd0 hd0 h0₁).2.2.1
      have hr2 := (h1.mem_leaves_props hnd1 hd1 h1₂).2.2.1
      rw [Set.disjoint_left]; intro α hα1 hα2
      have hf := mem_assignCyl_iff.mp hα1 _
        (assignRefines_iff.mp hr1 (p, false) (List.mem_append_right _ (by simp)))
      have ht := mem_assignCyl_iff.mp hα2 _
        (assignRefines_iff.mp hr2 (p, true) (List.mem_append_right _ (by simp)))
      exact Bool.false_ne_true (hf.symm.trans ht)
    · have hr1 := (h1.mem_leaves_props hnd1 hd1 h1₁).2.2.1
      have hr2 := (h0.mem_leaves_props hnd0 hd0 h0₂).2.2.1
      rw [Set.disjoint_left]; intro α hα1 hα2
      have ht := mem_assignCyl_iff.mp hα1 _
        (assignRefines_iff.mp hr1 (p, true) (List.mem_append_right _ (by simp)))
      have hf := mem_assignCyl_iff.mp hα2 _
        (assignRefines_iff.mp hr2 (p, false) (List.mem_append_right _ (by simp)))
      exact Bool.false_ne_true (hf.symm.trans ht)
    · exact ih1 hnd1 hd1 l₁ h1₁ l₂ h1₂ hne

lemma LeafExpansion.classify_word {root : StageLeaf} {leaves : List StageLeaf}
    {emits : List BetEmit} (h : LeafExpansion root leaves emits) {w : List Bool}
    (hw : root.1 <+: w) : (∃ l ∈ leaves, l.1 <+: w) ∨ (∃ e ∈ emits, e.1 = w) := by
  induction h with
  | leaf r => exact Or.inl ⟨r, List.mem_singleton_self r, hw⟩
  | @branch u fa d d0 d1 p leaves0 leaves1 leaves emits0 emits1 emits _ _ _ _ _ _ hlp hep
      ih0 ih1 =>
    by_cases heq : u = w
    · exact Or.inr ⟨(u, p, d0, d1), hep.mem_iff.mpr List.mem_cons_self, heq⟩
    · obtain ⟨t, ht⟩ := hw
      rcases t with _ | ⟨b, t'⟩
      · exact absurd (by simpa using ht) heq
      · have hcons : u ++ [b] <+: w := ⟨t', by rw [← ht]; simp⟩
        cases b
        · rcases ih0 hcons with ⟨l, hl, hlw⟩ | ⟨e, he, hew⟩
          · exact Or.inl ⟨l, hlp.mem_iff.mpr (List.mem_append_left _ hl), hlw⟩
          · exact Or.inr ⟨e, hep.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ he)),
              hew⟩
        · rcases ih1 hcons with ⟨l, hl, hlw⟩ | ⟨e, he, hew⟩
          · exact Or.inl ⟨l, hlp.mem_iff.mpr (List.mem_append_right _ hl), hlw⟩
          · exact Or.inr ⟨e, hep.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ he)),
              hew⟩

lemma LeafExpansion.root_spec {root : StageLeaf} {leaves : List StageLeaf}
    {emits : List BetEmit} (h : LeafExpansion root leaves emits) :
    (emits = [] ∧ leaves = [root]) ∨
      (∃ e ∈ emits, e.1 = root.1 ∧ e.2.2.1 + e.2.2.2 = 2 * root.2.2) := by
  cases h with
  | leaf r => exact Or.inl ⟨rfl, rfl⟩
  | @branch u fa d d0 d1 p _ _ _ _ _ _ _ _ _ hsum _ _ _ hep =>
    exact Or.inr ⟨(u, p, d0, d1), hep.mem_iff.mpr List.mem_cons_self, rfl, hsum⟩

lemma LeafExpansion.emit_child {root : StageLeaf} {leaves : List StageLeaf}
    {emits : List BetEmit} (h : LeafExpansion root leaves emits) {e : BetEmit}
    (he : e ∈ emits) (b : Bool) :
    (∃ l ∈ leaves, l.1 = e.1 ++ [b] ∧ l.2.2 = (if b then e.2.2.2 else e.2.2.1)) ∨
      (∃ e' ∈ emits, e'.1 = e.1 ++ [b] ∧
        e'.2.2.1 + e'.2.2.2 = 2 * (if b then e.2.2.2 else e.2.2.1)) := by
  induction h generalizing e with
  | leaf _ => simp at he
  | @branch u fa d d0 d1 p leaves0 leaves1 leaves emits0 emits1 emits _ _ _ _ h0 h1 hlp hep
      ih0 ih1 =>
    rcases List.mem_cons.mp (hep.mem_iff.mp he) with rfl | hrest
    · cases b
      · rcases h0.root_spec with ⟨_, hl0⟩ | ⟨e', he', he'1, he'2⟩
        · exact Or.inl ⟨(u ++ [false], fa ++ [(p, false)], d0),
            hlp.mem_iff.mpr (List.mem_append_left _ (hl0 ▸ List.mem_singleton_self _)), rfl, rfl⟩
        · exact Or.inr ⟨e', hep.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ he')),
            he'1, he'2⟩
      · rcases h1.root_spec with ⟨_, hl1⟩ | ⟨e', he', he'1, he'2⟩
        · exact Or.inl ⟨(u ++ [true], fa ++ [(p, true)], d1),
            hlp.mem_iff.mpr (List.mem_append_right _ (hl1 ▸ List.mem_singleton_self _)), rfl, rfl⟩
        · exact Or.inr ⟨e', hep.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ he')),
            he'1, he'2⟩
    · rcases List.mem_append.mp hrest with h0e | h1e
      · rcases ih0 h0e with ⟨l, hl, hl1, hl2⟩ | ⟨e', he', he'1, he'2⟩
        · exact Or.inl ⟨l, hlp.mem_iff.mpr (List.mem_append_left _ hl), hl1, hl2⟩
        · exact Or.inr ⟨e', hep.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ he')),
            he'1, he'2⟩
      · rcases ih1 h1e with ⟨l, hl, hl1, hl2⟩ | ⟨e', he', he'1, he'2⟩
        · exact Or.inl ⟨l, hlp.mem_iff.mpr (List.mem_append_right _ hl), hl1, hl2⟩
        · exact Or.inr ⟨e', hep.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ he')),
            he'1, he'2⟩

lemma LeafExpansion.pathAssign_leaf {root : StageLeaf} {leaves : List StageLeaf}
    {emits : List BetEmit} (h : LeafExpansion root leaves emits) (π : List Bool → ℕ)
    (hπ : ∀ e ∈ emits, π e.1 = e.2.1) {l : StageLeaf} (hl : l ∈ leaves) :
    AssignEquiv l.2.1 (root.2.1 ++ pathAssign π root.1 (l.1.drop root.1.length)) := by
  induction h generalizing l with
  | leaf r =>
    rw [List.mem_singleton.mp hl, List.drop_of_length_le le_rfl, pathAssign_nil, List.append_nil]
    exact assignEquiv_iff.mpr fun _ ↦ Iff.rfl
  | @branch u fa d d0 d1 p leaves0 leaves1 leaves emits0 emits1 emits _ _ _ _ h0 h1 hlp hep
      ih0 ih1 =>
    have hpiu : π u = p := hπ (u, p, d0, d1) (hep.mem_iff.mpr List.mem_cons_self)
    have hπ0 : ∀ e ∈ emits0, π e.1 = e.2.1 := fun e he ↦
      hπ e (hep.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ he)))
    have hπ1 : ∀ e ∈ emits1, π e.1 = e.2.1 := fun e he ↦
      hπ e (hep.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ he)))
    rcases List.mem_append.mp (hlp.mem_iff.mp hl) with h0l | h1l
    · have ih := ih0 hπ0 h0l
      obtain ⟨t, ht⟩ := h0.mem_leaves_prefix h0l
      dsimp only at ih ⊢
      have hdrop : l.1.drop u.length = false :: t := by
        rw [← ht, List.append_assoc, List.singleton_append, List.drop_left' rfl]
      have hdrop' : l.1.drop (u ++ [false]).length = t := by
        rw [← ht, List.drop_left' rfl]
      rw [hdrop'] at ih
      rw [hdrop, pathAssign_cons, hpiu]
      rw [assignEquiv_iff] at ih ⊢
      intro pb
      rw [ih pb]
      simp only [List.mem_append, List.mem_cons]
      tauto
    · have ih := ih1 hπ1 h1l
      obtain ⟨t, ht⟩ := h1.mem_leaves_prefix h1l
      dsimp only at ih ⊢
      have hdrop : l.1.drop u.length = true :: t := by
        rw [← ht, List.append_assoc, List.singleton_append, List.drop_left' rfl]
      have hdrop' : l.1.drop (u ++ [true]).length = t := by
        rw [← ht, List.drop_left' rfl]
      rw [hdrop'] at ih
      rw [hdrop, pathAssign_cons, hpiu]
      rw [assignEquiv_iff] at ih ⊢
      intro pb
      rw [ih pb]
      simp only [List.mem_append, List.mem_cons]
      tauto

end PathAndLeafExpansion

section BranchExpansion

lemma phaseFBranch_leafExpansion (u : List Bool) (fa : FiniteAssignment) {dν : ℚ} (hd : 0 ≤ dν)
    (pairs : List (ℕ × Bool)) (hnd : (assignPos pairs).Nodup)
    (hdisj : ∀ pb ∈ pairs, pb.1 ∉ assignPos fa) :
    let r := phaseFBranch u fa dν pairs
    LeafExpansion (u, fa, dν) (r.1 ++ r.2.1) r.2.2 := by
  induction pairs generalizing u fa with
  | nil =>
    simp only [phaseFBranch_nil, List.nil_append]
    exact LeafExpansion.leaf (u, fa, dν)
  | cons pv rest ih =>
    rcases pv with ⟨p, v⟩
    rw [assignPos_cons, List.nodup_cons] at hnd
    have hp_not_fa : p ∉ assignPos fa := hdisj (p, v) List.mem_cons_self
    have hdisj' : ∀ pb ∈ rest, pb.1 ∉ assignPos (fa ++ [(p, v)]) := by
      intro pb hpb hmem
      rw [assignPos_append, assignPos_cons, assignPos_nil, List.mem_append,
        List.mem_singleton] at hmem
      rcases hmem with hfa | rfl
      · exact hdisj pb (List.mem_cons_of_mem _ hpb) hfa
      · exact hnd.1 (mem_assignPos_iff.mpr ⟨pb.2, hpb⟩)
    have ih' := ih (u ++ [v]) (fa ++ [(p, v)]) hnd.2 hdisj'
    simp only [phaseFBranch_cons]
    cases v
    · refine LeafExpansion.branch hp_not_fa hd hd (by ring) ih' (LeafExpansion.leaf _) ?_ ?_
      · rw [← List.singleton_append, List.append_assoc]
        exact List.perm_append_comm
      · simp
    · refine LeafExpansion.branch hp_not_fa hd hd (by ring) (LeafExpansion.leaf _) ih' ?_ ?_
      · exact List.Perm.refl _
      · simp

lemma phaseFBranch_leaves_spec (u : List Bool) (fa : FiniteAssignment) (dν : ℚ)
    (pairs : List (ℕ × Bool)) :
    (∀ f' ∈ (phaseFBranch u fa dν pairs).1,
      ∃ i : ℕ, ∃ hi : i < pairs.length,
        f'.2.1 = fa ++ pairs.take i ++ [(pairs[i].1, !pairs[i].2)] ∧ f'.2.2 = dν) ∧
      ∃ u', (phaseFBranch u fa dν pairs).2.1 = [(u', fa ++ pairs, dν)] := by
  induction pairs generalizing u fa with
  | nil => simp
  | cons pv rest ih =>
    rcases pv with ⟨p, v⟩
    obtain ⟨ih1, u', ih2⟩ := ih (u ++ [v]) (fa ++ [(p, v)])
    simp only [phaseFBranch_cons]
    refine ⟨fun f' hf' ↦ ?_, u', by simpa [List.append_assoc] using ih2⟩
    rcases List.mem_cons.mp hf' with rfl | hrest
    · exact ⟨0, by simp, by simp, rfl⟩
    · obtain ⟨i, hi, hfa, hd⟩ := ih1 f' hrest
      exact ⟨i + 1, by simp [hi], by simpa [List.append_assoc] using hfa, hd⟩

lemma phaseRHighBranch_eq (u : List Bool) (fa : FiniteAssignment) (dν : ℚ)
    (pairs : List (ℕ × Bool)) :
    ∃ u', (phaseRHighBranch u fa dν pairs).1 = (phaseFBranch u fa dν pairs).1 ∧
      (phaseRHighBranch u fa dν pairs).2.1 = (u', fa ++ pairs, dν) ∧
      (phaseRHighBranch u fa dν pairs).2.2 = (phaseFBranch u fa dν pairs).2.2 ∧
      (phaseFBranch u fa dν pairs).2.1 = [(phaseRHighBranch u fa dν pairs).2.1] := by
  induction pairs generalizing u fa with
  | nil => exact ⟨u, by simp, by simp, by simp, by simp⟩
  | cons pv rest ih =>
    rcases pv with ⟨p, v⟩
    obtain ⟨u', h1, h2, h3, h4⟩ := ih (u ++ [v]) (fa ++ [(p, v)])
    simp only [phaseRHighBranch_cons, phaseFBranch_cons]
    exact ⟨u', by simp [h1], by simpa [List.append_assoc] using h2, by simp [h3], by simp [h4]⟩

lemma phaseRHighBranch_leafExpansion (u : List Bool) (fa : FiniteAssignment) {dν : ℚ} (hd : 0 ≤ dν)
    (pairs : List (ℕ × Bool)) (hnd : (assignPos pairs).Nodup)
    (hdisj : ∀ pb ∈ pairs, pb.1 ∉ assignPos fa) :
    let r := phaseRHighBranch u fa dν pairs
    LeafExpansion (u, fa, dν) (r.1 ++ [r.2.1]) r.2.2 := by
  obtain ⟨_, h1, _, h3, h4⟩ := phaseRHighBranch_eq u fa dν pairs
  have hfe := phaseFBranch_leafExpansion u fa hd pairs hnd hdisj
  dsimp only at hfe ⊢
  rwa [h1, h3, ← h4]

lemma phaseFOnLeaf_leafExpansion {e_n : FiniteAssignment} (hne : (assignPos e_n).Nodup)
    (sLen : ℕ) {fMinus : StageLeaf} (hd : 0 ≤ fMinus.2.2) :
    let r := phaseFOnLeaf e_n sLen fMinus
    LeafExpansion fMinus (r.1 ++ r.2.1) r.2.2 := by
  by_cases hc : AssignConsistent fMinus.2.1 e_n
  · rw [phaseFOnLeaf_of_consistent hc]
    refine phaseFBranch_leafExpansion fMinus.1 fMinus.2.1 hd _
      (nodup_assignPos_filter (nodup_assignPos_drop hne)) (fun pb hpb ↦ ?_)
    rw [List.mem_filter] at hpb
    exact hasPos_eq_false_iff.mp (by simpa using hpb.2)
  · rw [phaseFOnLeaf_of_not_consistent hc]
    exact LeafExpansion.leaf fMinus

private lemma phaseRLowStep_leafExpansion (root rMid : StageLeaf) (r1 : List StageLeaf)
    (em : List BetEmit) (pAnc : ℕ) (vAnc : Bool)
    (hhigh : LeafExpansion root (r1 ++ [rMid]) em)
    (hp : pAnc ∉ assignPos rMid.2.1) (hd : 0 ≤ rMid.2.2) :
    let bet : BetEmit := if vAnc then (rMid.1, pAnc, 0, 2 * rMid.2.2)
      else (rMid.1, pAnc, 2 * rMid.2.2, 0)
    LeafExpansion root
      ((r1 ++ [(rMid.1 ++ [!vAnc], rMid.2.1 ++ [(pAnc, !vAnc)], 0)]) ++
        [(rMid.1 ++ [vAnc], rMid.2.1 ++ [(pAnc, vAnc)], 2 * rMid.2.2)])
      (em ++ [bet]) := by
  let zLeaf : StageLeaf := (rMid.1 ++ [!vAnc], rMid.2.1 ++ [(pAnc, !vAnc)], 0)
  let pLeaf : StageLeaf := (rMid.1 ++ [vAnc], rMid.2.1 ++ [(pAnc, vAnc)], 2 * rMid.2.2)
  let bet : BetEmit := if vAnc then (rMid.1, pAnc, 0, 2 * rMid.2.2)
    else (rMid.1, pAnc, 2 * rMid.2.2, 0)
  let L : StageLeaf → List StageLeaf := fun l ↦ if l.1 = rMid.1 then [zLeaf, pLeaf] else [l]
  let E : StageLeaf → List BetEmit := fun l ↦ if l.1 = rMid.1 then [bet] else []
  have hsub : ∀ l ∈ r1 ++ [rMid], LeafExpansion l (L l) (E l) := by
    intro l hl
    by_cases hlr : l.1 = rMid.1
    · have hl_eq : l = rMid := by
        have hnodup := hhigh.prefix_leaves_eq.1
        have h2 : rMid ∈ r1 ++ [rMid] := List.mem_append_right _ (List.mem_singleton_self _)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp h2
        have hij : i = j := (hnodup.getElem_inj_iff (i := i) (hi := by simpa using hi)
          (j := j) (hj := by simpa using hj)).mp
          (by rw [List.getElem_map, List.getElem_map, hj_eq]; exact hlr)
        subst hij; exact hj_eq
      subst hl_eq
      dsimp only [L, E]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      cases vAnc
      · dsimp only [zLeaf, pLeaf, bet, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        refine LeafExpansion.branch hp (by linarith) le_rfl (by ring)
          (LeafExpansion.leaf _) (LeafExpansion.leaf _)
          (List.Perm.swap _ _ []) (List.Perm.refl _)
      · dsimp only [zLeaf, pLeaf, bet, Bool.not_true, ↓reduceIte]
        refine LeafExpansion.branch hp le_rfl (by linarith) (by ring)
          (LeafExpansion.leaf _) (LeafExpansion.leaf _)
          (List.Perm.refl _) (List.Perm.refl _)
    · simp only [L, E, hlr, ↓reduceIte]; exact LeafExpansion.leaf l
  have hbind := hhigh.bind_list hsub
  have hr1_ne : ∀ l ∈ r1, l.1 ≠ rMid.1 := by
    intro l hl heq
    have hndfst := hhigh.prefix_leaves_eq.1
    rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append] at hndfst
    exact hndfst.2.2 l.1 (List.mem_map.mpr ⟨l, hl, rfl⟩) rMid.1 (List.mem_singleton_self _) heq
  have hflatL : (r1 ++ [rMid]).flatMap L = (r1 ++ [zLeaf]) ++ [pLeaf] := by
    have hflat1 : r1.flatMap L = r1 := by
      clear hhigh hbind hsub
      induction r1 with
      | nil => rfl
      | cons x xs ih =>
        have hx : x.1 ≠ rMid.1 := hr1_ne x List.mem_cons_self
        simp only [List.flatMap_cons, L, hx, ↓reduceIte, List.singleton_append]
        congr 1; exact ih (fun y hy ↦ hr1_ne y (List.mem_cons_of_mem _ hy))
    rw [List.flatMap_append, hflat1]
    simp [L, List.append_assoc]
  have hflatE : (r1 ++ [rMid]).flatMap E = [bet] := by
    have hflat1 : r1.flatMap E = [] := by
      clear hhigh hbind hsub hflatL
      induction r1 with
      | nil => rfl
      | cons x xs ih =>
        have hx : x.1 ≠ rMid.1 := hr1_ne x List.mem_cons_self
        simp only [List.flatMap_cons, E, hx, ↓reduceIte, List.nil_append]
        exact ih (fun y hy ↦ hr1_ne y (List.mem_cons_of_mem _ hy))
    rw [List.flatMap_append, hflat1]
    simp [E]
  rwa [hflatL, hflatE] at hbind

lemma phaseROnLeaf_leafExpansion {e_n : FiniteAssignment} (hne : (assignPos e_n).Nodup)
    (sLen pAnc : ℕ) (vAnc : Bool) {rMinus : StageLeaf} (hd : 0 ≤ rMinus.2.2) :
    let r := phaseROnLeaf e_n sLen pAnc vAnc rMinus
    LeafExpansion rMinus (r.1 ++ r.2.1) r.2.2 := by
  by_cases hc : AssignConsistent rMinus.2.1 e_n
  · rw [phaseROnLeaf_of_consistent hc]
    dsimp only
    set missing := (e_n.drop (sLen + 1)).filter (fun pb ↦ !hasPos rMinus.2.1 pb.1)
    set r := phaseRHighBranch rMinus.1 rMinus.2.1 rMinus.2.2 missing
    have hnd : (assignPos missing).Nodup := nodup_assignPos_filter (nodup_assignPos_drop hne)
    have hdisj : ∀ pb ∈ missing, pb.1 ∉ assignPos rMinus.2.1 := fun pb hpb ↦
      hasPos_eq_false_iff.mp (by simpa using (List.mem_filter.mp hpb).2)
    have hhigh := phaseRHighBranch_leafExpansion rMinus.1 rMinus.2.1 hd missing hnd hdisj
    obtain ⟨u', _, hr2, _, _⟩ := phaseRHighBranch_eq rMinus.1 rMinus.2.1 rMinus.2.2 missing
    have hrd : r.2.1.2.2 = rMinus.2.2 := by dsimp only [r]; rw [hr2]
    dsimp only at hhigh ⊢
    by_cases hp : pAnc ∈ assignPos r.2.1.2.1
    · simpa only [hp, ↓reduceIte] using hhigh
    · simpa only [hp, ↓reduceIte] using
        phaseRLowStep_leafExpansion rMinus r.2.1 r.1 r.2.2 pAnc vAnc hhigh hp (hrd ▸ hd)
  · rw [phaseROnLeaf_of_not_consistent hc]
    exact LeafExpansion.leaf rMinus

lemma length_allBitAssignments (rem : List ℕ) :
    (allBitAssignments rem).length = 2 ^ rem.length := by
  induction rem with
  | nil => simp
  | cons p rest ih =>
    rw [allBitAssignments_cons, List.length_append, List.length_map, List.length_map, ih,
      List.length_cons, pow_succ, mul_two]

lemma mem_allBitAssignments_iff {rem : List ℕ} {suf : FiniteAssignment} :
    suf ∈ allBitAssignments rem ↔ assignPos suf = rem := by
  induction rem generalizing suf with
  | nil =>
    rw [allBitAssignments_nil, List.mem_singleton, assignPos_def, List.map_eq_nil_iff]
  | cons p rest ih =>
    rw [allBitAssignments_cons, List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) <;>
        rw [assignPos_cons, ih.mp hs]
    · intro hpos
      rcases suf with _ | ⟨⟨p', b⟩, tl⟩
      · rw [assignPos_nil] at hpos; cases hpos
      · rw [assignPos_cons] at hpos
        obtain ⟨hp, htl⟩ := List.cons.inj hpos
        subst hp
        cases b
        · exact Or.inl ⟨tl, ih.mpr htl, rfl⟩
        · exact Or.inr ⟨tl, ih.mpr htl, rfl⟩

lemma nodup_allBitAssignments (rem : List ℕ) : (allBitAssignments rem).Nodup := by
  induction rem with
  | nil => simp
  | cons p rest ih =>
    rw [allBitAssignments_cons, List.nodup_append]
    refine ⟨ih.map (fun _ _ h ↦ (List.cons.inj h).2),
      ih.map (fun _ _ h ↦ (List.cons.inj h).2), ?_⟩
    rintro x hx y hy heq
    obtain ⟨s0, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨s1, _, heqy⟩ := List.mem_map.mp hy
    rw [← heq] at heqy
    have hfst := (List.cons.inj heqy).1
    exact Bool.false_ne_true (congr_arg Prod.snd hfst).symm

lemma assignPos_map_bool (rem : List ℕ) (f : ℕ → Bool) :
    assignPos (rem.map fun p ↦ (p, f p)) = rem := by
  simp [assignPos_def, Function.comp_def]

lemma eq_map_of_mem_assignCyl_of_assignPos {rem : List ℕ} {suf : FiniteAssignment} {α : ℕ → Bool}
    (hpos : assignPos suf = rem) (hα : α ∈ assignCyl suf) :
    suf = rem.map fun p ↦ (p, α p) := by
  induction suf generalizing rem with
  | nil =>
    rw [assignPos_nil] at hpos; subst hpos; rfl
  | cons pb tl ih =>
    rw [assignPos_cons] at hpos; subst hpos
    simp only [List.map_cons]
    have hpb := mem_assignCyl_iff.mp hα pb List.mem_cons_self
    have htl := ih rfl (mem_assignCyl_iff.mpr fun q hq ↦
      mem_assignCyl_iff.mp hα q (List.mem_cons_of_mem _ hq))
    exact congrArg₂ List.cons (Prod.ext rfl hpb.symm) htl

lemma mem_assignCyl_map_self (rem : List ℕ) (α : ℕ → Bool) :
    α ∈ assignCyl (rem.map fun p ↦ (p, α p)) := by
  rw [mem_assignCyl_iff]
  intro pb hpb
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hpb
  rfl

lemma countZCompletions_eq_length_filter (Z : List FiniteAssignment) (fa : FiniteAssignment)
    (rem : List ℕ) :
    countZCompletions Z fa rem =
      ((allBitAssignments rem).filter
        (fun suf ↦ Z.any (fun z ↦ assignRefinesBool (fa ++ suf) z))).length := by
  induction rem generalizing fa with
  | nil =>
    simp only [countZCompletions_nil, allBitAssignments_nil, List.filter_cons, List.append_nil,
      List.filter_nil]
    cases Z.any (fun z ↦ assignRefinesBool fa z) <;> simp
  | cons p rest ih =>
    rw [countZCompletions_cons, ih, ih, allBitAssignments_cons, List.filter_append,
      List.length_append, List.filter_map, List.length_map, List.filter_map, List.length_map]
    congr 1 <;> congr 1 <;> refine List.filter_congr fun suf _ ↦ ?_ <;> simp [List.append_assoc]

lemma phaseCBranchEven_spec (u : List Bool) (fa : FiniteAssignment) {dν : ℚ} (hd : 0 ≤ dν)
    (rem : List ℕ) (hnd : rem.Nodup) (hdisj : ∀ p ∈ rem, p ∉ assignPos fa) :
    LeafExpansion (u, fa, dν) (phaseCBranchEven u fa dν rem).1
      (phaseCBranchEven u fa dν rem).2 ∧
      ∀ l ∈ (phaseCBranchEven u fa dν rem).1,
        (∃ suf ∈ allBitAssignments rem, l.2.1 = fa ++ suf) ∧ l.2.2 = dν := by
  induction rem generalizing u fa with
  | nil =>
    rw [phaseCBranchEven_nil]
    refine ⟨LeafExpansion.leaf _, fun l hl ↦ ?_⟩
    rw [List.mem_singleton.mp hl]
    exact ⟨⟨[], by simp, by simp⟩, rfl⟩
  | cons p rest ih =>
    rw [List.nodup_cons] at hnd
    have hp_not_fa : p ∉ assignPos fa := hdisj p List.mem_cons_self
    have hdisj0 : ∀ q ∈ rest, q ∉ assignPos (fa ++ [(p, false)]) := by
      intro q hq hmem
      rw [assignPos_append, assignPos_cons, assignPos_nil, List.mem_append,
        List.mem_singleton] at hmem
      rcases hmem with hfa | rfl
      · exact hdisj q (List.mem_cons_of_mem _ hq) hfa
      · exact hnd.1 hq
    have hdisj1 : ∀ q ∈ rest, q ∉ assignPos (fa ++ [(p, true)]) := by
      intro q hq hmem
      rw [assignPos_append, assignPos_cons, assignPos_nil, List.mem_append,
        List.mem_singleton] at hmem
      rcases hmem with hfa | rfl
      · exact hdisj q (List.mem_cons_of_mem _ hq) hfa
      · exact hnd.1 hq
    obtain ⟨h0, hspec0⟩ := ih (u ++ [false]) (fa ++ [(p, false)]) hnd.2 hdisj0
    obtain ⟨h1, hspec1⟩ := ih (u ++ [true]) (fa ++ [(p, true)]) hnd.2 hdisj1
    refine ⟨?_, ?_⟩
    · exact LeafExpansion.branch hp_not_fa hd hd (by ring) h0 h1
        (by rw [phaseCBranchEven_cons_fst]) (phaseCBranchEven_cons_perm u fa dν p rest)
    · intro l hl
      rw [phaseCBranchEven_cons_fst, List.mem_append] at hl
      rcases hl with hl0 | hl1
      · obtain ⟨⟨suf, hsuf, hfa⟩, hd_eq⟩ := hspec0 l hl0
        refine ⟨⟨(p, false) :: suf, mem_allBitAssignments_iff.mpr ?_, ?_⟩, hd_eq⟩
        · rw [assignPos_cons, mem_allBitAssignments_iff.mp hsuf]
        · simpa [List.append_assoc] using hfa
      · obtain ⟨⟨suf, hsuf, hfa⟩, hd_eq⟩ := hspec1 l hl1
        refine ⟨⟨(p, true) :: suf, mem_allBitAssignments_iff.mpr ?_, ?_⟩, hd_eq⟩
        · rw [assignPos_cons, mem_allBitAssignments_iff.mp hsuf]
        · simpa [List.append_assoc] using hfa

lemma phaseCBranchF_spec (Z : List FiniteAssignment) (u : List Bool) (fa : FiniteAssignment)
    {dν : ℚ} (hd : 0 ≤ dν) (rem : List ℕ) (hnd : rem.Nodup)
    (hdisj : ∀ p ∈ rem, p ∉ assignPos fa) :
    LeafExpansion (u, fa, dν) (phaseCBranchF Z u fa dν rem).1
      (phaseCBranchF Z u fa dν rem).2 ∧
      (∀ fCirc ∈ (phaseCBranchF Z u fa dν rem).1,
        ∃ suf ∈ allBitAssignments rem, fCirc.2.1 = fa ++ suf) ∧
      (countZCompletions Z fa rem = 0 →
        ∀ fCirc ∈ (phaseCBranchF Z u fa dν rem).1, fCirc.2.2 = dν) ∧
      (0 < countZCompletions Z fa rem →
        ∀ fCirc ∈ (phaseCBranchF Z u fa dν rem).1,
          fCirc.2.2 =
            if Z.any (fun z ↦ assignRefinesBool fCirc.2.1 z) then
              dν * (2 : ℚ) ^ rem.length / (countZCompletions Z fa rem : ℚ)
            else 0) := by
  induction rem generalizing u fa dν with
  | nil =>
    rw [phaseCBranchF_nil, countZCompletions_nil, List.length_nil, pow_zero, mul_one]
    refine ⟨LeafExpansion.leaf _, fun fCirc hf ↦ ?_, fun _ fCirc hf ↦ ?_, fun hpos fCirc hf ↦ ?_⟩
    · rw [List.mem_singleton.mp hf]; exact ⟨[], by simp, by simp⟩
    · rw [List.mem_singleton.mp hf]
    · rw [List.mem_singleton.mp hf]
      split_ifs at hpos ⊢ with hZ
      · simp
      · simp at hpos
  | cons p rest ih =>
    rw [List.nodup_cons] at hnd
    have hp_not_fa : p ∉ assignPos fa := hdisj p List.mem_cons_self
    have hdisj0 : ∀ q ∈ rest, q ∉ assignPos (fa ++ [(p, false)]) := by
      intro q hq hmem
      rw [assignPos_append, assignPos_cons, assignPos_nil, List.mem_append,
        List.mem_singleton] at hmem
      rcases hmem with hfa | rfl
      · exact hdisj q (List.mem_cons_of_mem _ hq) hfa
      · exact hnd.1 hq
    have hdisj1 : ∀ q ∈ rest, q ∉ assignPos (fa ++ [(p, true)]) := by
      intro q hq hmem
      rw [assignPos_append, assignPos_cons, assignPos_nil, List.mem_append,
        List.mem_singleton] at hmem
      rcases hmem with hfa | rfl
      · exact hdisj q (List.mem_cons_of_mem _ hq) hfa
      · exact hnd.1 hq
    set fa0 := fa ++ [(p, false)]
    set fa1 := fa ++ [(p, true)]
    set c0 := countZCompletions Z fa0 rest
    set c1 := countZCompletions Z fa1 rest
    set cnt := c0 + c1
    set d0 := if cnt = 0 then dν else dν * (2 * (c0 : ℚ)) / (cnt : ℚ)
    set d1 := if cnt = 0 then dν else dν * (2 * (c1 : ℚ)) / (cnt : ℚ)
    have hd0 : 0 ≤ d0 := by
      dsimp only [d0]; split_ifs with hc
      · exact hd
      · positivity
    have hd1 : 0 ≤ d1 := by
      dsimp only [d1]; split_ifs with hc
      · exact hd
      · positivity
    have hsum : d0 + d1 = 2 * dν := by
      dsimp only [d0, d1]; split_ifs with hc
      · ring
      · have hcnt_ne : (cnt : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc
        have hadd : (c0 : ℚ) + (c1 : ℚ) = (cnt : ℚ) := by norm_cast
        field_simp [hcnt_ne]
        rw [hadd]
    obtain ⟨h0, hs0, hz0, hp0⟩ := ih (u ++ [false]) fa0 hd0 hnd.2 hdisj0
    obtain ⟨h1, hs1, hz1, hp1⟩ := ih (u ++ [true]) fa1 hd1 hnd.2 hdisj1
    have hcnt_eq : countZCompletions Z fa (p :: rest) = cnt := countZCompletions_cons Z fa p rest
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine LeafExpansion.branch hp_not_fa hd0 hd1 hsum h0 h1 ?_ ?_
      · rw [phaseCBranchF_cons_fst]
      · exact phaseCBranchF_cons_perm Z u fa dν p rest
    · intro fCirc hfCirc
      rw [phaseCBranchF_cons_fst, List.mem_append] at hfCirc
      rcases hfCirc with hf0 | hf1
      · obtain ⟨suf, hsuf, hfa⟩ := hs0 fCirc hf0
        refine ⟨(p, false) :: suf, mem_allBitAssignments_iff.mpr ?_, ?_⟩
        · rw [assignPos_cons, mem_allBitAssignments_iff.mp hsuf]
        · simpa [fa0, List.append_assoc] using hfa
      · obtain ⟨suf, hsuf, hfa⟩ := hs1 fCirc hf1
        refine ⟨(p, true) :: suf, mem_allBitAssignments_iff.mpr ?_, ?_⟩
        · rw [assignPos_cons, mem_allBitAssignments_iff.mp hsuf]
        · simpa [fa1, List.append_assoc] using hfa
    · intro hzero fCirc hfCirc
      rw [hcnt_eq] at hzero
      have hc0z : c0 = 0 := by omega
      have hc1z : c1 = 0 := by omega
      have hd0_eq : d0 = dν := by simp [d0, hzero]
      have hd1_eq : d1 = dν := by simp [d1, hzero]
      rw [phaseCBranchF_cons_fst, List.mem_append] at hfCirc
      rcases hfCirc with hf0 | hf1
      · exact (hz0 hc0z fCirc hf0).trans hd0_eq
      · exact (hz1 hc1z fCirc hf1).trans hd1_eq
    · intro hpos fCirc hfCirc
      rw [hcnt_eq] at hpos ⊢
      have hcnt_ne_nat : cnt ≠ 0 := Nat.ne_of_gt hpos
      have hcnt_ne : (cnt : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcnt_ne_nat
      rw [phaseCBranchF_cons_fst, List.mem_append] at hfCirc
      rcases hfCirc with hf0 | hf1
      · obtain ⟨suf, hsuf, hfa⟩ := hs0 fCirc hf0
        by_cases hc0z : c0 = 0
        · have hd0_eq : d0 = 0 := by simp [d0, hcnt_ne_nat, hc0z]
          have hany_false : Z.any (fun z ↦ assignRefinesBool fCirc.2.1 z) = false := by
            rw [Bool.eq_false_iff]; intro htrue
            have hmem_filt : suf ∈ (allBitAssignments rest).filter
                (fun s ↦ Z.any (fun z ↦ assignRefinesBool (fa0 ++ s) z)) :=
              List.mem_filter.mpr ⟨hsuf, hfa ▸ htrue⟩
            have hpos_c0 : 0 < c0 := by
              dsimp only [c0]; rw [countZCompletions_eq_length_filter]
              exact List.length_pos_of_mem hmem_filt
            omega
          simp only [hany_false, Bool.false_eq_true, ↓reduceIte]
          exact (hz0 hc0z fCirc hf0).trans hd0_eq
        · have hc0_pos : 0 < c0 := Nat.pos_of_ne_zero hc0z
          have hc0_ne : (c0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc0z
          have hbranch := hp0 hc0_pos fCirc hf0
          dsimp only [c0, cnt, d0] at hbranch hc0_ne hcnt_ne ⊢
          rw [hbranch]
          split_ifs
          · rw [List.length_cons, pow_succ']
            field_simp [hc0_ne, hcnt_ne]
          · rfl
      · obtain ⟨suf, hsuf, hfa⟩ := hs1 fCirc hf1
        by_cases hc1z : c1 = 0
        · have hd1_eq : d1 = 0 := by simp [d1, hcnt_ne_nat, hc1z]
          have hany_false : Z.any (fun z ↦ assignRefinesBool fCirc.2.1 z) = false := by
            rw [Bool.eq_false_iff]; intro htrue
            have hmem_filt : suf ∈ (allBitAssignments rest).filter
                (fun s ↦ Z.any (fun z ↦ assignRefinesBool (fa1 ++ s) z)) :=
              List.mem_filter.mpr ⟨hsuf, hfa ▸ htrue⟩
            have hpos_c1 : 0 < c1 := by
              dsimp only [c1]; rw [countZCompletions_eq_length_filter]
              exact List.length_pos_of_mem hmem_filt
            omega
          simp only [hany_false, Bool.false_eq_true, ↓reduceIte]
          exact (hz1 hc1z fCirc hf1).trans hd1_eq
        · have hc1_pos : 0 < c1 := Nat.pos_of_ne_zero hc1z
          have hc1_ne : (c1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc1z
          have hbranch := hp1 hc1_pos fCirc hf1
          dsimp only [c1, cnt, d1] at hbranch hc1_ne hcnt_ne ⊢
          rw [hbranch]
          split_ifs
          · rw [List.length_cons, pow_succ']
            field_simp [hc1_ne, hcnt_ne]
          · rfl

lemma condMeasZ_eq_fairCoinMeasure (Z : List FiniteAssignment) (fa : FiniteAssignment) (g : ℕ)
    (hn : (assignPos fa).Nodup)
    (hZ : ∀ z ∈ Z, ∀ pb ∈ z, pb.1 < g) :
    fairCoinMeasure ((⋃ z ∈ Z, assignCyl z) ∩ assignCyl fa) =
      ENNReal.ofReal ((condMeasZ Z fa g : ℚ) : ℝ) * fairCoinMeasure (assignCyl fa) ∧
    (0 < countZCompletions Z fa ((List.range g).filter (fun p ↦ !hasPos fa p)) ↔
      ((⋃ z ∈ Z, assignCyl z) ∩ assignCyl fa).Nonempty) := by
  let rem := (List.range g).filter (fun p ↦ !hasPos fa p)
  let good := (allBitAssignments rem).filter
    (fun suf ↦ Z.any (fun z ↦ assignRefinesBool (fa ++ suf) z))
  have hrem_nd : rem.Nodup := List.Nodup.filter _ List.nodup_range
  have hrem_sub : ∀ p ∈ rem, p < g ∧ p ∉ assignPos fa := fun p hp ↦ by
    have hp' := List.mem_filter.mp hp
    exact ⟨List.mem_range.mp hp'.1, hasPos_eq_false_iff.mp (by simpa using hp'.2)⟩
  have hcov : ∀ p < g, p ∈ assignPos fa ∨ p ∈ rem := fun p hp ↦ by
    by_cases hpa : p ∈ assignPos fa
    · exact Or.inl hpa
    · exact Or.inr (List.mem_filter.mpr ⟨List.mem_range.mpr hp,
      by simp [hasPos_eq_false_iff.mpr hpa]⟩)
  have hunion : (⋃ suf ∈ good, assignCyl (fa ++ suf)) = (⋃ z ∈ Z, assignCyl z) ∩ assignCyl fa := by
    ext α; simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop, assignCyl_append]
    constructor
    · rintro ⟨suf, hsuf, hαfa, hαsuf⟩
      have hg := List.mem_filter.mp hsuf
      obtain ⟨z, hz, href⟩ := List.any_eq_true.mp hg.2
      rw [assignRefinesBool_eq_true_iff] at href
      refine ⟨⟨z, hz, href.assignCyl_subset (by simp [hαfa, hαsuf])⟩, hαfa⟩
    · rintro ⟨⟨z, hz, hαz⟩, hαfa⟩
      let suf := rem.map (fun p ↦ (p, α p))
      have hsuf_all : suf ∈ allBitAssignments rem :=
        mem_allBitAssignments_iff.mpr (assignPos_map_bool rem α)
      have hαsuf : α ∈ assignCyl suf := mem_assignCyl_map_self rem α
      have hcons : AssignConsistent (fa ++ suf) z := assignConsistent_iff.mpr fun x hx y hy heq ↦ by
        have hxα : α x.1 = x.2 := (mem_assignCyl_iff.mp (by simp [hαfa, hαsuf])) x hx
        have hyα : α y.1 = y.2 := mem_assignCyl_iff.mp hαz y hy
        rw [← hxα, ← hyα, heq]
      have hcov_z : ∀ pb ∈ z, pb.1 ∈ assignPos (fa ++ suf) := fun pb hpb ↦ by
        rw [assignPos_append, assignPos_map_bool, List.mem_append]
        exact hcov pb.1 (hZ z hz pb hpb)
      have href : AssignRefines (fa ++ suf) z :=
        assignRefines_of_assignConsistent_of_cover hcons hcov_z
      refine ⟨suf, List.mem_filter.mpr ⟨hsuf_all, List.any_eq_true.mpr
        ⟨z, hz, assignRefinesBool_eq_true_iff.mpr href⟩⟩, hαfa, hαsuf⟩
  have hgood_nd : good.Nodup := List.Nodup.filter _ (nodup_allBitAssignments rem)
  have hmeas_union : fairCoinMeasure (⋃ suf ∈ good, assignCyl (fa ++ suf)) =
      (good.length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ rem.length * fairCoinMeasure (assignCyl fa) := by
    have heq_fin : (⋃ suf ∈ good, assignCyl (fa ++ suf)) =
        ⋃ suf ∈ good.toFinset, assignCyl (fa ++ suf) := by
      ext α; simp
    rw [heq_fin, MeasureTheory.measure_biUnion_finset]
    · have hterm : ∀ suf ∈ good.toFinset,
          fairCoinMeasure (assignCyl (fa ++ suf)) =
            (2 : ℝ≥0∞)⁻¹ ^ rem.length * fairCoinMeasure (assignCyl fa) := fun suf hsuf ↦ by
        have hsuf_all : suf ∈ allBitAssignments rem :=
          (List.mem_filter.mp (List.mem_toFinset.mp hsuf)).1
        have hpos_suf : assignPos suf = rem := mem_allBitAssignments_iff.mp hsuf_all
        have hnd_fasuf : (assignPos (fa ++ suf)).Nodup := by
          rw [assignPos_append, hpos_suf, List.nodup_append]
          exact ⟨hn, hrem_nd, fun x hx y hy heq ↦ (hrem_sub y hy).2 (heq ▸ hx)⟩
        rw [fairCoinMeasure_assignCyl hnd_fasuf, fairCoinMeasure_assignCyl hn, List.length_append]
        have hlen_suf : suf.length = rem.length := by
          have := congr_arg List.length hpos_suf
          simpa [assignPos_def] using this
        rw [hlen_suf, pow_add, mul_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, List.toFinset_card_of_nodup hgood_nd,
        nsmul_eq_mul, mul_assoc]
    · intro suf₁ h1 suf₂ h2 hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]; intro α hα1 hα2
      have hp1 : assignPos suf₁ = rem :=
        mem_allBitAssignments_iff.mp (List.mem_filter.mp (List.mem_toFinset.mp
          (Finset.mem_coe.mp h1))).1
      have hp2 : assignPos suf₂ = rem :=
        mem_allBitAssignments_iff.mp (List.mem_filter.mp (List.mem_toFinset.mp
          (Finset.mem_coe.mp h2))).1
      rw [assignCyl_append, Set.mem_inter_iff] at hα1 hα2
      exact hne ((eq_map_of_mem_assignCyl_of_assignPos hp1 hα1.2).trans
        (eq_map_of_mem_assignCyl_of_assignPos hp2 hα2.2).symm)
    · intro _ _; exact measurableSet_assignCyl _
  have hcnt_len : countZCompletions Z fa ((List.range g).filter (fun p ↦ !hasPos fa p)) =
      good.length := countZCompletions_eq_length_filter Z fa rem
  have hcond_cast : ENNReal.ofReal ((condMeasZ Z fa g : ℚ) : ℝ) =
      (good.length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ rem.length := by
    rw [condMeasZ_def]
    dsimp only
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    have hcnt_len' : countZCompletions Z fa ((List.range g).filter (fun p ↦ !hasPos fa p)) =
        good.length := hcnt_len
    rw [hcnt_len']
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ rem.length := by positivity
    rw [ENNReal.ofReal_div_of_pos hpow_pos, div_eq_mul_inv, ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, ENNReal.inv_pow]
  refine ⟨?_, ?_⟩
  · rw [← hunion, hmeas_union, hcond_cast]
  · rw [← hunion, hcnt_len]
    constructor
    · intro hpos
      obtain ⟨suf, hsuf⟩ := List.exists_mem_of_ne_nil good (List.length_pos_iff.mp hpos)
      have hpos_suf : assignPos suf = rem :=
        mem_allBitAssignments_iff.mp (List.mem_filter.mp hsuf).1
      have hnd_fasuf : (assignPos (fa ++ suf)).Nodup := by
        rw [assignPos_append, hpos_suf, List.nodup_append]
        exact ⟨hn, hrem_nd, fun x hx y hy heq ↦ (hrem_sub y hy).2 (heq ▸ hx)⟩
      obtain ⟨α, hα⟩ :=
        nonempty_assignCyl_iff_isSelfConsistent.mpr (isSelfConsistent_of_nodup_assignPos hnd_fasuf)
      exact ⟨α, Set.mem_iUnion₂.mpr ⟨suf, hsuf, hα⟩⟩
    · rintro ⟨α, hα⟩
      obtain ⟨suf, hsuf, _⟩ := Set.mem_iUnion₂.mp hα
      exact List.length_pos_of_mem hsuf

end BranchExpansion

section StageClaims

lemma LeafExpansion.shift {w0 : List Bool} {eta : ℚ} (heta : 0 ≤ eta)
    {root : StageLeaf} {leaves : List StageLeaf} {emits : List BetEmit}
    (h : LeafExpansion root leaves emits) :
    LeafExpansion (w0 ++ root.1, root.2.1, eta + root.2.2)
      (leaves.map fun l ↦ (w0 ++ l.1, l.2.1, eta + l.2.2))
      (emits.map fun e ↦ (w0 ++ e.1, e.2.1, eta + e.2.2.1, eta + e.2.2.2)) := by
  induction h with
  | leaf r => exact LeafExpansion.leaf _
  | branch hp hd0 hd1 hsum _ _ hlp hep ih0 ih1 =>
    exact LeafExpansion.branch hp (add_nonneg heta hd0) (add_nonneg heta hd1) (by linarith)
      (by simpa [List.append_assoc] using ih0) (by simpa [List.append_assoc] using ih1)
      (by simpa [List.map_append] using hlp.map _)
      (by simpa [List.map_cons, List.map_append] using hep.map _)

lemma stageWord_ext {c : List Bool} {capF capR : ℚ} (hF : 0 < capF) (hFR : capF ≤ capR)
    (n : ℕ) :
    stageAnchor c <+: stageWord c capF capR n ∧
      (stageAnchor c).length < (stageWord c capF capR n).length := by
  rw [stageWord_def]
  exact stageMStr_strict_ext (two_pow_length_stageAnchor_lt_stageHeight c hF hFR) n

lemma stageWord_ne {c : List Bool} {capF capR : ℚ} (hF : 0 < capF) (hFR : capF ≤ capR)
    {i j : ℕ} (hne : i ≠ j) : stageWord c capF capR i ≠ stageWord c capF capR j := by
  rw [stageWord_def, stageWord_def]
  exact fun heq ↦ hne (stageMStr_injective (two_pow_length_stageAnchor_lt_stageHeight c hF hFR) heq)

lemma stageWord_not_prefix {c : List Bool} {capF capR : ℚ} (hF : 0 < capF) (hFR : capF ≤ capR)
    {i j : ℕ} (hne : i ≠ j) : ¬ stageWord c capF capR i <+: stageWord c capF capR j := by
  rw [stageWord_def, stageWord_def]
  exact fun hp ↦ hne (stageMStr_injective (two_pow_length_stageAnchor_lt_stageHeight c hF hFR)
    (stageMStr_isPrefixFree (two_pow_length_stageAnchor_lt_stageHeight c hF hFR)
      _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hp))

lemma exists_diff_idx_of_incomp {a b : List Bool} (hab : ¬ a <+: b) (hba : ¬ b <+: a) :
    ∃ k : ℕ, k < min a.length b.length ∧ a[k]? ≠ b[k]? ∧ ∀ j < k, a[j]? = b[j]? := by
  have hex : ∃ k : ℕ, k < min a.length b.length ∧ a[k]? ≠ b[k]? := by
    by_contra hall
    push Not at hall
    have hget : ∀ i : ℕ, (hi : i < min a.length b.length) →
        a[i]'(lt_of_lt_of_le hi (min_le_left _ _)) =
          b[i]'(lt_of_lt_of_le hi (min_le_right _ _)) := fun i hi ↦ by
      have hopt := hall i hi
      rw [List.getElem?_eq_getElem (lt_of_lt_of_le hi (min_le_left _ _)),
        List.getElem?_eq_getElem (lt_of_lt_of_le hi (min_le_right _ _))] at hopt
      exact Option.some.inj hopt
    rcases le_total a.length b.length with hle | hle
    · exact hab (List.prefix_iff_getElem.mpr ⟨hle, fun i hi ↦ hget i (by omega)⟩)
    · exact hba (List.prefix_iff_getElem.mpr ⟨hle, fun i hi ↦ (hget i (by omega)).symm⟩)
  let k := Nat.find hex
  have hspec := Nat.find_spec hex
  refine ⟨k, hspec.1, hspec.2, fun j hj ↦ ?_⟩
  by_contra hne
  exact Nat.find_min hex hj ⟨hj.trans hspec.1, hne⟩

lemma consistent_branch_isPrefix {c s s_i s_n : List Bool} {fa : FiniteAssignment}
    (hs_i : s <+: s_i) (hs_n : s <+: s_n) (hi_n : ¬ s_i <+: s_n) (hn_i : ¬ s_n <+: s_i)
    {m : ℕ} (hsm : s.length ≤ m) (hmi : m < s_i.length)
    (heq : AssignEquiv fa (stringAssign c ++ (encAssign (s_i.take m ++ [!s_i[m]])).drop s.length))
    (hcons : AssignConsistent fa (encAssign s_n)) :
    s_i.take m ++ [!s_i[m]] <+: s_n := by
  let y := s_i.take m ++ [!s_i[m]]
  have hcons' : AssignConsistent ((encAssign y).drop s.length) (encAssign s_n) :=
    assignConsistent_iff.mpr fun p₁ hp₁ p₂ hp₂ hfst ↦
      assignConsistent_iff.mp hcons p₁
        ((assignEquiv_iff.mp heq p₁).mpr (List.mem_append_right _ hp₁)) p₂ hp₂ hfst
  obtain ⟨k, hk_lt, hkne_opt, hk_min_opt⟩ := exists_diff_idx_of_incomp hi_n hn_i
  have hki : k < s_i.length := lt_of_lt_of_le hk_lt (min_le_left _ _)
  have hkn : k < s_n.length := lt_of_lt_of_le hk_lt (min_le_right _ _)
  have hkne : s_i[k] ≠ s_n[k] := by
    intro heq_k; apply hkne_opt
    rw [List.getElem?_eq_getElem hki, List.getElem?_eq_getElem hkn, heq_k]
  have hk_min : ∀ (j : ℕ) (hj : j < k), s_i[j]'(hj.trans hki) = s_n[j]'(hj.trans hkn) :=
    fun j hj ↦ by
      have hopt := hk_min_opt j hj
      rw [List.getElem?_eq_getElem (hj.trans hki), List.getElem?_eq_getElem (hj.trans hkn)] at hopt
      exact Option.some.inj hopt
  have hsk : s.length ≤ k := by
    by_contra hlt
    have hk_lt_s : k < s.length := not_le.mp hlt
    exact hkne ((hs_i.getElem hk_lt_s).symm.trans (hs_n.getElem hk_lt_s))
  have htake_eq : ∀ r ≤ k, s_i.take r = s_n.take r := fun r hr ↦ by
    refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
    simp only [List.getElem_take]
    exact hk_min j (by simp only [List.length_take] at hj₁; omega)
  have hmk : m = k := by
    rcases lt_trichotomy m k with hlt | rfl | hgt
    · have hy_len : y.length = m + 1 := by simp [y, hmi.le]
      have hy_m : y.take m = s_n.take m := by
        rw [← htake_eq m hlt.le]
        exact List.take_left' (by simp [hmi.le])
      have hp₁ : (encPos (s_n.take m), !s_i[m]) ∈ (encAssign y).drop s.length :=
        mem_encAssign_drop_iff.mpr ⟨m, by omega, hsm, by
          simp [y, hy_m, List.getElem_append_right (show (s_i.take m).length ≤ m by simp [hmi.le]),
            hmi.le]⟩
      have hp₂ : (encPos (s_n.take m), s_n[m]) ∈ encAssign s_n :=
        mem_encAssign_iff.mpr ⟨m, by omega, rfl, rfl⟩
      have hsame := assignConsistent_iff.mp hcons' _ hp₁ _ hp₂ rfl
      have hm_eq := hk_min m hlt
      cases h : s_i[m] <;> simp [h, ← hm_eq] at hsame
    · rfl
    · have hy_len : y.length = m + 1 := by simp [y, hmi.le]
      have hy_k : y.take k = s_n.take k := by
        rw [← htake_eq k le_rfl]
        dsimp only [y]
        rw [List.take_append_of_le_length (by simp [hmi.le]; omega), List.take_take,
          Nat.min_eq_left hgt.le]
      have hy_getk : y[k]'(by omega) = s_i[k] := by
        dsimp only [y]
        rw [List.getElem_append_left (by simp [hmi.le, hgt]), List.getElem_take]
      have hp₁ : (encPos (s_n.take k), s_i[k]) ∈ (encAssign y).drop s.length :=
        mem_encAssign_drop_iff.mpr ⟨k, by omega, hsk, by rw [hy_k, hy_getk]⟩
      have hp₂ : (encPos (s_n.take k), s_n[k]) ∈ encAssign s_n :=
        mem_encAssign_iff.mpr ⟨k, by omega, rfl, rfl⟩
      exact False.elim (hkne (assignConsistent_iff.mp hcons' _ hp₁ _ hp₂ rfl))
  subst hmk
  have hbit : (!s_i[m]) = s_n[m] := by revert hkne; cases s_i[m] <;> cases s_n[m] <;> decide
  rw [htake_eq m le_rfl, hbit,
    ← List.take_succ_eq_append_getElem (by omega : m < s_n.length)]
  exact List.take_prefix (m + 1) s_n

lemma filter_encAssign_drop_eq {c y s_n : List Bool} {fa : FiniteAssignment}
    (hsy : stageAnchor c <+: y) (hysn : y <+: s_n)
    (heq : AssignEquiv fa (stringAssign c ++ (encAssign y).drop (stageAnchor c).length)) :
    ((encAssign s_n).drop (stageAnchor c).length).filter (fun pb ↦ !hasPos fa pb.1) =
      (encAssign s_n).drop y.length := by
  let s := stageAnchor c
  rw [← encAssign_drop_append hsy.length_le hysn, List.filter_append]
  have hnil : ((encAssign y).drop s.length).filter (fun pb ↦ !hasPos fa pb.1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro pb hpb
    have hpos : hasPos fa pb.1 = true := hasPos_eq_true_iff.mpr (mem_assignPos_iff.mpr
      ⟨pb.2, (assignEquiv_iff.mp heq pb).mpr (List.mem_append_right _ hpb)⟩)
    simp [hpos]
  have hid : ((encAssign s_n).drop y.length).filter (fun pb ↦ !hasPos fa pb.1) =
      (encAssign s_n).drop y.length := by
    rw [List.filter_eq_self]
    intro pb hpb
    simp only [Bool.not_eq_true', hasPos_eq_false_iff]
    intro hmem
    rw [heq.mem_assignPos_iff, assignPos_append, List.mem_append] at hmem
    obtain ⟨k, hk, hky, hkpb⟩ := mem_encAssign_drop_iff.mp hpb
    rcases hmem with hc | hy
    · obtain ⟨v, hv⟩ := mem_assignPos_iff.mp hc
      have hlt_c := (mem_stringAssign_iff.mp hv).1
      have hle_s : c.length ≤ encPos s := length_le_encPos_stageAnchor c
      have hle_y : encPos s ≤ encPos y := by
        rcases eq_or_lt_of_le hsy.length_le with heql | hltl
        · rw [show s = y from hsy.eq_of_length_le heql.symm.le]
        · exact (encPos_lt_of_length_lt hltl).le
      have htake_sn : s_n.take y.length = y := by
        obtain ⟨r, hr⟩ := hysn; rw [← hr, List.take_left' rfl]
      have hle_k : encPos y ≤ pb.1 := by
        have h1 := le_of_mem_encAssign_drop hpb
        rw [htake_sn] at h1
        exact h1
      omega
    · obtain ⟨v, hv⟩ := mem_assignPos_iff.mp hy
      obtain ⟨j, hj, _, hjpb⟩ := mem_encAssign_drop_iff.mp hv
      have hpos : encPos (y.take j) = encPos (s_n.take k) :=
        (Prod.mk.inj hjpb).1.trans (Prod.mk.inj hkpb).1.symm
      have heq_w := encPos_injective hpos
      have hlen := congr_arg List.length heq_w
      rw [List.length_take, Nat.min_eq_left hj.le, List.length_take, Nat.min_eq_left hk.le] at hlen
      omega
  rw [hnil, List.nil_append, hid]

end StageClaims

end Papers.arxiv_2610_13585

