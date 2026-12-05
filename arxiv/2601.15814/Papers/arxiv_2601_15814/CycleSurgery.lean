module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Yamano, Tetsuo Shibuya, "Improved
   Approximation Ratios for the Shortest Common Superstring Problem with Reverse Complements",
   arXiv:2601.15814, https://arxiv.org/abs/2601.15814, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2026.15. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15814.MergeInvariants

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Rotate

/-!
# Cycle Cover Exchange Surgery for `MGREEDY-RC` (`arXiv:2601.15814`)

Exchange-argument cycle-cover surgery lemmas (using `monge_ov` and `rc_monge_ov`) and single-cycle
expansion lemmas supporting Lemma 1 (Jiang et al. 1992) in Ryosuke Yamano and Tetsuo Shibuya,
*"Improved Approximation Ratios for the Shortest Common Superstring Problem with Reverse
Complements"* (`arXiv:2601.15814`, `main.tex` lines 280–293).

## Main definitions

* `HasMinClosingOverlap`: closing-edge overlap minimality predicate on a cycle `c`.

## Main results

* `exists_cycleCover_close_step`: contracting a cycle cover along a maximum-overlap self-loop
  `(x, x)`.
* `exists_cycleCover_merge_step`: contracting a cycle cover along a maximum-overlap pair `(x, y)`
  (`x ≠ y`, `x̄^R ≠ y`), handling cross-cycle, same-cycle same-orientation, and same-cycle
  opposite-orientation cases via `monge_ov` and `rc_monge_ov`.
* `expand_single_cycle_mergePair`: expanding `mergePair x y` back into `x, y` inside a cycle
  preserves `cycleMerge`, `cycleOverlap - ov x y`, closing-edge overlap, and
  `HasMinClosingOverlap`.
-/

namespace Papers.arxiv_2601_15814

public section

variable {α : Type*} [DecidableEq α]

/-- Closing-edge minimality condition on a cycle `c`: the closing edge `(last c, head c)` has
minimum overlap among all internal edges of `c`. -/
def HasMinClosingOverlap (c : List (List α)) : Prop :=
  ∀ (hc : c ≠ []) (k : ℕ) (hk : k + 1 < c.length),
    ov (c.getLast hc) (c.head hc) ≤ ov c[k] c[k + 1]

theorem hasMinClosingOverlap_iff {c : List (List α)} :
    HasMinClosingOverlap c ↔
      ∀ (hc : c ≠ []) (k : ℕ) (hk : k + 1 < c.length),
        ov (c.getLast hc) (c.head hc) ≤ ov c[k] c[k + 1] :=
  Iff.rfl

private theorem coverWeight_eq_sum (L : List (List (List α))) :
    coverWeight L = (L.map cycleWeight).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [ih]

/-- Every pair `(u, v)` of vertices inside the same cycle of a cycle cover belongs to
`mgreedyPairs comp S`. -/
private theorem mem_mgreedyPairs_of_mem_cycle {comp : α → α}
    (hcomp : Function.Involutive comp) {S : Finset (List α)} {C : List (List (List α))}
    (hC : IsCycleCover comp S C) {c : List (List α)} (hc : c ∈ C)
    {u v : List α} (hu : u ∈ c) (hv : v ∈ c) :
    (u, v) ∈ mgreedyPairs comp S := by
  rw [mem_mgreedyPairs_iff]
  refine ⟨hC.mem_rcSet_of_mem_cycle hc hu, hC.mem_rcSet_of_mem_cycle hc hv, ?_⟩
  by_cases huv : u = v
  · exact Or.inl huv
  · refine Or.inr ⟨huv, fun hrc ↦ ?_⟩
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc
    have hnd := hC.oriented.nodup_rcClass
    simp only [List.flatten_append, List.flatten_cons, List.map_append, List.nodup_append] at hnd
    have hnd_c : (c.map (rcClass comp)).Nodup := hnd.2.1.1
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    have hij : i ≠ j := fun h ↦ huv (by subst h; rfl)
    dsimp only at hrc
    have heq_cls : rcClass comp c[i] = rcClass comp c[j] :=
      (rcClass_eq_iff hcomp).mpr (Or.inr (by rw [← hrc, rc_rc hcomp]))
    have hinj := List.nodup_iff_injective_getElem.mp hnd_c
    have hfin : (⟨i, by simp [hi]⟩ : Fin (c.map (rcClass comp)).length) =
        ⟨j, by simp [hj]⟩ := hinj (by simp [heq_cls])
    exact hij (congrArg Fin.val hfin)

/-- Every cycle cover `C` of `S` can be oriented and rotated so that a given `x ∈ rcSet comp S`
appears at the head of the first cycle, preserving `IsCycleCover` and `coverOverlap`. -/
private theorem exists_cover_head_eq {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {C : List (List (List α))} (hC : IsCycleCover comp S C)
    {x : List α} (hx : x ∈ rcSet comp S) :
    ∃ (rest : List (List α)) (Cs : List (List (List α))),
      IsCycleCover comp S ((x :: rest) :: Cs) ∧
      coverOverlap ((x :: rest) :: Cs) = coverOverlap C := by
  have hmem_or : x ∈ C.flatten ∨ rc comp x ∈ C.flatten := by
    rw [mem_rcSet_iff] at hx
    rcases hx with hxS | ⟨s, hsS, rfl⟩
    · exact hC.oriented.mem_or_rc_mem hcomp hS hxS
    · rcases hC.oriented.mem_or_rc_mem hcomp hS hsS with h | h
      · exact Or.inr (by simpa [rc_rc hcomp] using h)
      · exact Or.inl h
  have hex_x : ∃ C₁ : List (List (List α)), IsCycleCover comp S C₁ ∧
      coverOverlap C₁ = coverOverlap C ∧ x ∈ C₁.flatten := by
    rcases hmem_or with hxC | hrcxC
    · exact ⟨C, hC, rfl, hxC⟩
    · rw [List.mem_flatten] at hrcxC
      obtain ⟨c, hcC, hrc_c⟩ := hrcxC
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcC
      obtain ⟨hcov', hwt'⟩ := isCycleCover_replace_rcCycle hcomp hC hi
      have hov' : coverOverlap (C.set i (rcCycle comp C[i])) = coverOverlap C := by
        have h1 := coverWeight_add_coverOverlap hcomp hS hC
        have h2 := coverWeight_add_coverOverlap hcomp hS hcov'
        omega
      refine ⟨C.set i (rcCycle comp C[i]), hcov', hov', ?_⟩
      rw [List.mem_flatten]
      refine ⟨rcCycle comp C[i], ?_, ?_⟩
      · have hm := List.getElem_mem (show i < (C.set i (rcCycle comp C[i])).length by simp [hi])
        rwa [List.getElem_set_self] at hm
      · rw [rcCycle_eq, List.mem_map]
        exact ⟨rc comp x, List.mem_reverse.mpr hrc_c, rc_rc hcomp x⟩
  obtain ⟨C₁, hC₁, hov₁, hxC₁⟩ := hex_x
  rw [List.mem_flatten] at hxC₁
  obtain ⟨c, hcC₁, hxc⟩ := hxC₁
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcC₁
  obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hxc
  have hrot_ne : C₁[i].rotate k ≠ [] := by
    simpa using hC₁.nonempty_cycles _ (List.getElem_mem hi)
  cases hrot : C₁[i].rotate k with
  | nil => exact absurd hrot hrot_ne
  | cons hd rest =>
    have hhd : hd = x := by
      have h0 : (C₁[i].rotate k)[0]'(by rw [List.length_rotate]; omega) = hd := by simp [hrot]
      rw [List.getElem_rotate, Nat.zero_add] at h0
      have h0' : C₁[i][k]'hk = hd := by simpa only [Nat.mod_eq_of_lt hk] using h0
      exact h0'.symm.trans hxk
    rw [hhd] at hrot
    let Cs := C₁.take i ++ C₁.drop (i + 1)
    have hsplit := list_split_at C₁ hi
    have hset := list_set_eq_split C₁ hi (x :: rest)
    have hperm_outer : ((x :: rest) :: Cs).Perm (C₁.set i (x :: rest)) := by
      rw [hset]; exact List.perm_middle.symm
    have hcov_set : IsCycleCover comp S (C₁.set i (x :: rest)) := by
      have hp : (x :: rest).Perm C₁[i] := by rw [← hrot]; exact List.rotate_perm _ k
      exact isCycleCover_replace_perm hC₁ hi hp
    have hflat_perm : ((x :: rest) :: Cs).flatten.Perm (C₁.set i (x :: rest)).flatten :=
      List.Perm.flatten hperm_outer
    have hcov_new : IsCycleCover comp S ((x :: rest) :: Cs) :=
      ⟨fun d hd ↦ hcov_set.nonempty_cycles d (hperm_outer.subset hd),
        ⟨by rw [hflat_perm.length_eq, hcov_set.oriented.length_eq],
         by rw [(hflat_perm.map (rcClass comp)).nodup_iff]; exact hcov_set.oriented.nodup_rcClass,
         fun u hu ↦ hcov_set.oriented.mem_rcSet u (hflat_perm.subset hu)⟩⟩
    refine ⟨rest, Cs, hcov_new, ?_⟩
    have hw_outer : coverWeight ((x :: rest) :: Cs) = coverWeight (C₁.set i (x :: rest)) := by
      rw [coverWeight_eq_sum, coverWeight_eq_sum]
      exact (hperm_outer.map cycleWeight).sum_eq
    have hw_set : coverWeight (C₁.set i (x :: rest)) = coverWeight C₁ := by
      have hcw : cycleWeight (x :: rest) = cycleWeight C₁[i] := by
        rw [← hrot, cycleWeight_rotate]
      rw [hset]
      conv_rhs => rw [hsplit]
      simp only [coverWeight_append, coverWeight_cons, hcw]
    have hb1 := coverWeight_add_coverOverlap hcomp hS hcov_new
    have hb2 := coverWeight_add_coverOverlap hcomp hS hC₁
    omega

/-- Case 1 exchange (closing a self-loop `(x, x)`): any cycle cover `C` of `S` contracts to a
cycle cover `C'` of `S \ {x, x̄^R}` with `coverOverlap C ≤ ov x x + coverOverlap C'`. -/
theorem exists_cycleCover_close_step {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {x : List α} (hx : (x, x) ∈ mgreedyPairs comp S)
    (hmax : ∀ p ∈ mgreedyPairs comp S, ov p.1 p.2 ≤ ov x x)
    {C : List (List (List α))} (hC : IsCycleCover comp S C) :
    ∃ C' : List (List (List α)),
      IsCycleCover comp (S \ rcClass comp x) C' ∧
      coverOverlap C ≤ ov x x + coverOverlap C' := by
  have hx_mem : x ∈ rcSet comp S := (mem_mgreedyPairs_iff.mp hx).1
  have hS' := isValidInstance_sdiff_rcClass hcomp hS hx_mem
  obtain ⟨rest, Cs, hC₁, hov₁⟩ := exists_cover_head_eq hcomp hS hC hx_mem
  have hrest_sub : ∀ w ∈ (rest :: Cs).flatten, w ∈ rcSet comp (S \ rcClass comp x) := by
    intro w hw
    rw [rcSet_sdiff_rcClass hcomp S x, Finset.mem_sdiff]
    have hflat : ((x :: rest) :: Cs).flatten = x :: (rest :: Cs).flatten := by simp
    have hw_all : w ∈ ((x :: rest) :: Cs).flatten := by rw [hflat]; exact List.mem_cons_of_mem x hw
    refine ⟨hC₁.oriented.mem_rcSet w hw_all, fun hw_cls ↦ ?_⟩
    have hnd := hC₁.oriented.nodup_rcClass
    rw [hflat, List.map_cons, List.nodup_cons] at hnd
    have hcls_eq : rcClass comp w = rcClass comp x :=
      (rcClass_eq_iff hcomp).mpr (mem_rcClass_iff.mp hw_cls)
    exact hnd.1 (hcls_eq ▸ List.mem_map_of_mem hw)
  cases rest with
  | nil =>
    refine ⟨Cs, ⟨fun c hc ↦ hC₁.nonempty_cycles c (List.mem_cons_of_mem _ hc),
      ⟨?_, ?_, fun w hw ↦ hrest_sub w (by simpa using hw)⟩⟩, ?_⟩
    · have hlen := hC₁.oriented.length_eq
      simp only [List.flatten_cons, List.singleton_append, List.length_cons] at hlen
      omega
    · have hnd := hC₁.oriented.nodup_rcClass
      simp only [List.flatten_cons, List.singleton_append, List.map_cons, List.nodup_cons] at hnd
      exact hnd.2
    · rw [← hov₁, coverOverlap_cons, cycleOverlap_cons, pathOverlap_singleton,
        List.getLast_singleton, Nat.zero_add]
  | cons q qs =>
    let C' := (q :: qs) :: Cs
    have hC'_cov : IsCycleCover comp (S \ rcClass comp x) C' := by
      refine ⟨fun c hc ↦ ?_, ⟨?_, ?_, fun w hw ↦ hrest_sub w hw⟩⟩
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact List.cons_ne_nil _ _
        · exact hC₁.nonempty_cycles c (List.mem_cons_of_mem _ hc')
      · have hlen := hC₁.oriented.length_eq
        have hlen' : C'.flatten.length = (q :: qs).length + Cs.flatten.length := by
          simp [C']; omega
        have hlen1 : ((x :: q :: qs) :: Cs).flatten.length =
            1 + ((q :: qs).length + Cs.flatten.length) := by simp; omega
        omega
      · have hnd := hC₁.oriented.nodup_rcClass
        have hflat : ((x :: q :: qs) :: Cs).flatten = x :: C'.flatten := by simp [C']
        rw [hflat, List.map_cons, List.nodup_cons] at hnd
        exact hnd.2
    refine ⟨C', hC'_cov, ?_⟩
    rw [← hov₁]
    simp only [C', coverOverlap_cons, cycleOverlap_cons, pathOverlap_cons_cons,
      List.getLast_cons (List.cons_ne_nil q qs)]
    set p := (q :: qs).getLast (List.cons_ne_nil q qs)
    have hxq : ov x q ≤ ov x x :=
      hmax (x, q) (mem_mgreedyPairs_of_mem_cycle hcomp hC₁ List.mem_cons_self
        List.mem_cons_self (List.mem_cons_of_mem x List.mem_cons_self))
    have hpx : ov p x ≤ ov x x :=
      hmax (p, x) (mem_mgreedyPairs_of_mem_cycle hcomp hC₁ List.mem_cons_self
        (List.mem_cons_of_mem x (List.getLast_mem (List.cons_ne_nil q qs))) List.mem_cons_self)
    have hmonge := monge_ov hxq hpx
    omega

/-- Overlap of a cycle with `x :: y :: rest` contracted to `mergePair x y :: rest`. -/
private theorem cycleOverlap_contract_head {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {x y : List α} (hx : x ∈ rcSet comp S) (hy : y ∈ rcSet comp S)
    (hne : x ≠ y)
    (hmax : ∀ p ∈ mgreedyPairs comp S, ov p.1 p.2 ≤ ov x y)
    (rest : List (List α))
    (hrest : ∀ w ∈ rest, w ∈ rcSet comp S ∧ w ∉ rcClass comp x ∧ w ∉ rcClass comp y) :
    cycleOverlap (x :: y :: rest) = ov x y + cycleOverlap (mergePair x y :: rest) := by
  have hx_ne : x ≠ [] := hS.ne_nil_of_mem_rcSet hx
  have hy_ne : y ≠ [] := hS.ne_nil_of_mem_rcSet hy
  cases rest with
  | nil =>
    simp only [cycleOverlap_cons, pathOverlap_cons_cons, pathOverlap_singleton,
      List.getLast_cons (List.cons_ne_nil y []), List.getLast_singleton, Nat.add_zero, Nat.zero_add]
    have hxx : ov x x ≤ ov x y := hmax (x, x) (mem_mgreedyPairs_iff.mpr ⟨hx, hx, Or.inl rfl⟩)
    have hyy : ov y y ≤ ov x y := hmax (y, y) (mem_mgreedyPairs_iff.mpr ⟨hy, hy, Or.inl rfl⟩)
    have hxny : ¬ x <:+: y := fun h ↦ hne (hS.eq_of_infix hx hy h)
    have hynx : ¬ y <:+: x := fun h ↦ hne (hS.eq_of_infix hy hx h).symm
    rw [ov_mergePair_self hcomp hx_ne hy_ne hxny hynx hxx hyy]
  | cons q qs =>
    simp only [cycleOverlap_cons, pathOverlap_cons_cons,
      List.getLast_cons (List.cons_ne_nil q qs),
      List.getLast_cons (List.cons_ne_nil y (q :: qs))]
    have hq := hrest q List.mem_cons_self
    have hp := hrest ((q :: qs).getLast (List.cons_ne_nil q qs))
      (List.getLast_mem (List.cons_ne_nil q qs))
    have hynq : ¬ y <:+: q := fun h ↦
      hq.2.2 (mem_rcClass_iff.mpr (Or.inl (hS.eq_of_infix hy hq.1 h).symm))
    have hxnp : ¬ x <:+: (q :: qs).getLast (List.cons_ne_nil q qs) := fun h ↦
      hp.2.1 (mem_rcClass_iff.mpr (Or.inl (hS.eq_of_infix hx hp.1 h).symm))
    rw [ov_mergePair_left hynq, ov_mergePair_right hcomp hxnp]
    omega

/-- Contracting an adjacent pair `(x, y)` at the head of the first cycle of a cycle cover yields a
valid cycle cover of `S' = insert (mergePair x y) ((S \ rcClass x) \ rcClass y)`. -/
private theorem contract_cover_head_xy {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {x y : List α} (hx : x ∈ rcSet comp S) (hy : y ∈ rcSet comp S)
    (hne : x ≠ y) (hrc_ne : rc comp x ≠ y)
    (hmax : ∀ p ∈ mgreedyPairs comp S, ov p.1 p.2 ≤ ov x y)
    {rest : List (List α)} {Cs : List (List (List α))}
    (hC : IsCycleCover comp S ((x :: y :: rest) :: Cs)) :
    let S' := insert (mergePair x y) ((S \ rcClass comp x) \ rcClass comp y)
    IsCycleCover comp S' ((mergePair x y :: rest) :: Cs) ∧
    coverOverlap ((x :: y :: rest) :: Cs) =
      ov x y + coverOverlap ((mergePair x y :: rest) :: Cs) := by
  have hmax_m : ∀ w ∈ rcSet comp S, w ∉ rcClass comp x → w ∉ rcClass comp y →
      ov x w ≤ ov x y ∧ ov (rc comp y) w ≤ ov x y := by
    intro w hw hwx hwy
    have hx_w : (x, w) ∈ mgreedyPairs comp S := by
      rw [mem_mgreedyPairs_iff]
      exact ⟨hx, hw, Or.inr ⟨fun h ↦ hwx (mem_rcClass_iff.mpr (Or.inl h.symm)),
        fun h ↦ hwx (mem_rcClass_iff.mpr (Or.inr h.symm))⟩⟩
    have hry_w : (rc comp y, w) ∈ mgreedyPairs comp S := by
      rw [mem_mgreedyPairs_iff]
      refine ⟨(rc_mem_rcSet_iff hcomp).mpr hy, hw, Or.inr ⟨fun h ↦
        hwy (mem_rcClass_iff.mpr (Or.inr h.symm)), fun h ↦ by
          dsimp only at h
          exact hwy (mem_rcClass_iff.mpr (Or.inl (by rw [← h, rc_rc hcomp])))⟩⟩
    exact ⟨hmax _ hx_w, hmax _ hry_w⟩
  have hM := isValidInstance_merge hcomp hS hx hy hne hrc_ne hmax_m
  set z := mergePair x y
  set S' := insert z ((S \ rcClass comp x) \ rcClass comp y)
  have htail_prop : ∀ w ∈ (rest :: Cs).flatten,
      w ∈ rcSet comp S ∧ w ∉ rcClass comp x ∧ w ∉ rcClass comp y := by
    intro w hw
    have hflat : ((x :: y :: rest) :: Cs).flatten = x :: y :: (rest :: Cs).flatten := by simp
    have hw_all : w ∈ ((x :: y :: rest) :: Cs).flatten := by
      rw [hflat]; exact List.mem_cons_of_mem x (List.mem_cons_of_mem y hw)
    have hnd := hC.oriented.nodup_rcClass
    rw [hflat, List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at hnd
    refine ⟨hC.oriented.mem_rcSet w hw_all, fun hwx ↦ ?_, fun hwy ↦ ?_⟩
    · have hcls : rcClass comp w = rcClass comp x :=
        (rcClass_eq_iff hcomp).mpr (mem_rcClass_iff.mp hwx)
      exact hnd.1 (List.mem_cons_of_mem _ (hcls ▸ List.mem_map_of_mem hw))
    · have hcls : rcClass comp w = rcClass comp y :=
        (rcClass_eq_iff hcomp).mpr (mem_rcClass_iff.mp hwy)
      exact hnd.2.1 (hcls ▸ List.mem_map_of_mem hw)
  have hcov : IsCycleCover comp S' ((z :: rest) :: Cs) := by
    refine ⟨fun c hc ↦ ?_, ⟨?_, ?_, ?_⟩⟩
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact List.cons_ne_nil _ _
      · exact hC.nonempty_cycles c (List.mem_cons_of_mem _ hc')
    · have hlen := hC.oriented.length_eq
      have h1 : ((x :: y :: rest) :: Cs).flatten.length =
          ((z :: rest) :: Cs).flatten.length + 1 := by simp
      have hcard : S'.card + 1 = S.card := hM.2.1
      omega
    · have hnd := hC.oriented.nodup_rcClass
      have hflat1 : ((x :: y :: rest) :: Cs).flatten = x :: y :: (rest :: Cs).flatten := by simp
      have hflat2 : ((z :: rest) :: Cs).flatten = z :: (rest :: Cs).flatten := by simp
      rw [hflat1, List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at hnd
      rw [hflat2, List.map_cons, List.nodup_cons]
      refine ⟨fun hz_mem ↦ ?_, hnd.2.2⟩
      rw [List.mem_map] at hz_mem
      obtain ⟨w, hw, hcls⟩ := hz_mem
      have hwp := htail_prop w hw
      have hw_rc : w ∈ rcClass comp z := mem_rcClass_iff.mpr ((rcClass_eq_iff hcomp).mp hcls)
      rcases mem_rcClass_iff.mp hw_rc with rfl | rfl
      · exact hwp.2.1 (mem_rcClass_iff.mpr
          (Or.inl (hS.eq_of_infix hx hwp.1 (left_isPrefix_mergePair x y).isInfix).symm))
      · have hrcy : rc comp y ∈ rcSet comp S := (rc_mem_rcSet_iff hcomp).mpr hy
        have hinf : rc comp y <:+: rc comp z := by
          rw [rc_mergePair hcomp]; exact (left_isPrefix_mergePair _ _).isInfix
        exact hwp.2.2 (mem_rcClass_iff.mpr (Or.inr (hS.eq_of_infix hrcy hwp.1 hinf).symm))
    · intro w hw
      have hflat2 : ((z :: rest) :: Cs).flatten = z :: (rest :: Cs).flatten := by simp
      rw [hflat2, List.mem_cons] at hw
      rw [hM.2.2.2, Finset.mem_union]
      rcases hw with rfl | hw'
      · exact Or.inr (mem_rcClass_iff.mpr (Or.inl rfl))
      · have hwp := htail_prop w hw'
        exact Or.inl (Finset.mem_sdiff.mpr ⟨hwp.1, fun hu ↦ by
          rcases Finset.mem_union.mp hu with hx' | hy'
          · exact hwp.2.1 hx'
          · exact hwp.2.2 hy'⟩)
  refine ⟨hcov, ?_⟩
  simp only [coverOverlap_cons]
  have hov_c := cycleOverlap_contract_head hcomp hS hx hy hne hmax rest
    (fun w hw ↦ htail_prop w (List.mem_flatten.mpr ⟨rest, List.mem_cons_self, hw⟩))
  dsimp only [z]
  omega

/-- Case 2 exchange (merging distinct orientation classes `(x, y)`): any cycle cover `C` of `S`
contracts to a cycle cover `C'` of `S' = insert (mergePair x y) ((S \ rcClass x) \ rcClass y)`
with `coverOverlap C ≤ ov x y + coverOverlap C'`. -/
theorem exists_cycleCover_merge_step {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {x y : List α} (hxy : (x, y) ∈ mgreedyPairs comp S)
    (hne : x ≠ y) (hmax : ∀ p ∈ mgreedyPairs comp S, ov p.1 p.2 ≤ ov x y)
    {C : List (List (List α))} (hC : IsCycleCover comp S C) :
    let S' := insert (mergePair x y) ((S \ rcClass comp x) \ rcClass comp y)
    ∃ C' : List (List (List α)),
      IsCycleCover comp S' C' ∧
      coverOverlap C ≤ ov x y + coverOverlap C' := by
  have hx_mem : x ∈ rcSet comp S := (mem_mgreedyPairs_iff.mp hxy).1
  have hy_mem : y ∈ rcSet comp S := (mem_mgreedyPairs_iff.mp hxy).2.1
  have hrc_ne : rc comp x ≠ y := by
    rcases (mem_mgreedyPairs_iff.mp hxy).2.2 with h | ⟨_, h⟩
    · exact absurd h hne
    · exact h
  obtain ⟨rest, Cs, hC₁, hov₁⟩ := exists_cover_head_eq hcomp hS hC hx_mem
  have hy_in_flat : y ∈ ((x :: rest) :: Cs).flatten ∨ rc comp y ∈ ((x :: rest) :: Cs).flatten := by
    rw [mem_rcSet_iff] at hy_mem
    rcases hy_mem with hyS | ⟨s, hsS, rfl⟩
    · exact hC₁.oriented.mem_or_rc_mem hcomp hS hyS
    · rcases hC₁.oriented.mem_or_rc_mem hcomp hS hsS with h | h
      · exact Or.inr (by simpa [rc_rc hcomp] using h)
      · exact Or.inl h
  have hy_ne_x : y ≠ x := hne.symm
  have hrcy_ne_x : rc comp y ≠ x := fun h ↦ hrc_ne (by rw [← h, rc_rc hcomp])
  have finish : ∀ (rest' : List (List α)) (Cs' : List (List (List α))),
      IsCycleCover comp S ((x :: y :: rest') :: Cs') →
      coverOverlap ((x :: rest) :: Cs) ≤ coverOverlap ((x :: y :: rest') :: Cs') →
      ∃ C' : List (List (List α)),
        IsCycleCover comp (insert (mergePair x y) ((S \ rcClass comp x) \ rcClass comp y)) C' ∧
        coverOverlap C ≤ ov x y + coverOverlap C' := by
    intro rest' Cs' hC' hge
    obtain ⟨hcov', hov'⟩ :=
      contract_cover_head_xy hcomp hS hx_mem hy_mem hne hrc_ne hmax hC'
    exact ⟨(mergePair x y :: rest') :: Cs', hcov', by omega⟩
  by_cases hy_rest : y ∈ rest
  · -- Subcase 2b: `y ∈ rest`, split `rest = mid₁ ++ y :: mid₂`.
    obtain ⟨mid₁, mid₂, rfl⟩ := List.append_of_mem hy_rest
    cases mid₁ with
    | nil => exact finish mid₂ Cs (by simpa using hC₁) (by simp)
    | cons q mid₁' =>
      let C₂ := (x :: y :: mid₂) :: (q :: mid₁') :: Cs
      have hflat_perm : C₂.flatten.Perm ((x :: (q :: mid₁' ++ y :: mid₂)) :: Cs).flatten := by
        simp only [C₂, List.flatten_cons, List.cons_append, List.append_assoc]
        refine List.Perm.cons x ?_
        have hp : ((y :: mid₂) ++ (q :: mid₁')).Perm ((q :: mid₁') ++ (y :: mid₂)) :=
          List.perm_append_comm
        simpa only [List.cons_append, List.append_assoc] using hp.append_right Cs.flatten
      have hC₂ : IsCycleCover comp S C₂ :=
        ⟨fun c hc ↦ by
          rcases List.mem_cons.mp hc with rfl | hc1
          · exact List.cons_ne_nil _ _
          · rcases List.mem_cons.mp hc1 with rfl | hc2
            · exact List.cons_ne_nil _ _
            · exact hC₁.nonempty_cycles c (List.mem_cons_of_mem _ hc2),
         ⟨by rw [hflat_perm.length_eq, hC₁.oriented.length_eq],
          by rw [(hflat_perm.map (rcClass comp)).nodup_iff]; exact hC₁.oriented.nodup_rcClass,
          fun w hw ↦ hC₁.oriented.mem_rcSet w (hflat_perm.subset hw)⟩⟩
      refine finish mid₂ ((q :: mid₁') :: Cs) hC₂ ?_
      simp only [coverOverlap_cons]
      have hcyc : cycleOverlap (x :: (q :: mid₁' ++ y :: mid₂)) ≤
          cycleOverlap (x :: y :: mid₂) + cycleOverlap (q :: mid₁') := by
        set p := (q :: mid₁').getLast (List.cons_ne_nil q mid₁')
        have hxq : ov x q ≤ ov x y :=
          hmax (x, q) (mem_mgreedyPairs_of_mem_cycle hcomp hC₁ List.mem_cons_self
            List.mem_cons_self (List.mem_cons_of_mem x (by simp)))
        have hpy : ov p y ≤ ov x y :=
          hmax (p, y) (mem_mgreedyPairs_of_mem_cycle hcomp hC₁ List.mem_cons_self
            (List.mem_cons_of_mem x (List.mem_append_left _ (List.getLast_mem _)))
            (List.mem_cons_of_mem x (by simp)))
        have hmonge := monge_ov hxq hpy
        have h1 : cycleOverlap (x :: (q :: mid₁' ++ y :: mid₂)) =
            ov x q + pathOverlap (q :: mid₁') + ov p y + pathOverlap (y :: mid₂) +
              ov ((y :: mid₂).getLast (List.cons_ne_nil y mid₂)) x := by
          rw [cycleOverlap_cons, List.cons_append, pathOverlap_cons_cons,
            show q :: (mid₁' ++ y :: mid₂) = (q :: mid₁') ++ (y :: mid₂) from rfl,
            pathOverlap_append (List.cons_ne_nil q mid₁') (List.cons_ne_nil y mid₂),
            List.head_cons,
            List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil y mid₂)),
            List.getLast_append_of_ne_nil _ (List.cons_ne_nil y mid₂)]
          dsimp only [p]
          omega
        have h2 : cycleOverlap (x :: y :: mid₂) =
            ov x y + pathOverlap (y :: mid₂) +
              ov ((y :: mid₂).getLast (List.cons_ne_nil y mid₂)) x := by
          rw [cycleOverlap_cons, pathOverlap_cons_cons,
            List.getLast_cons (List.cons_ne_nil y mid₂)]
        have h3 : cycleOverlap (q :: mid₁') = pathOverlap (q :: mid₁') + ov p q := by
          rw [cycleOverlap_cons]
        omega
      omega
  · by_cases hrcy_rest : rc comp y ∈ rest
    · -- Subcase 2c: `rc comp y ∈ rest`, reverse-complement `seg = mid₁ ++ [rc y]`.
      obtain ⟨mid₁, mid₂, rfl⟩ := List.append_of_mem hrcy_rest
      let seg := mid₁ ++ [rc comp y]
      have hseg_ne : seg ≠ [] := List.append_ne_nil_of_right_ne_nil mid₁ (List.cons_ne_nil _ _)
      have hseg_rc : seg.reverse.map (rc comp) = y :: mid₁.reverse.map (rc comp) := by
        simp [seg, rc_rc hcomp]
      let rest' := mid₁.reverse.map (rc comp) ++ mid₂
      let C₂ := (x :: y :: rest') :: Cs
      have hperm_cls : (C₂.flatten.map (rcClass comp)).Perm
          (((x :: (mid₁ ++ rc comp y :: mid₂)) :: Cs).flatten.map (rcClass comp)) := by
        have hseg_eq : mid₁ ++ rc comp y :: mid₂ = seg ++ mid₂ := by simp [seg]
        have hseg_eq2 : y :: (mid₁.reverse.map (rc comp) ++ mid₂) =
            (seg.reverse.map (rc comp)) ++ mid₂ := by rw [hseg_rc]; rfl
        dsimp only [C₂, rest']
        rw [hseg_eq, hseg_eq2]
        simp only [List.flatten_cons, List.map_cons, List.map_append]
        refine List.Perm.cons _ (List.Perm.append_right _ (List.Perm.append_right _ ?_))
        rw [List.map_map]
        have hfun : rcClass comp ∘ rc comp = rcClass comp := funext (rcClass_rc hcomp)
        rw [hfun, List.map_reverse]
        exact List.reverse_perm _
      have hC₂ : IsCycleCover comp S C₂ := by
        refine ⟨fun c hc ↦ ?_, ⟨?_, ?_, ?_⟩⟩
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact List.cons_ne_nil _ _
          · exact hC₁.nonempty_cycles c (List.mem_cons_of_mem _ hc')
        · have hlen := hperm_cls.length_eq
          simp only [List.length_map] at hlen
          rw [hlen, hC₁.oriented.length_eq]
        · rw [hperm_cls.nodup_iff]; exact hC₁.oriented.nodup_rcClass
        · intro w hw
          simp only [C₂, rest', List.flatten_cons, List.mem_append, List.mem_cons,
            List.mem_map] at hw
          rcases hw with (rfl | rfl | ⟨u, hu, rfl⟩ | hw2) | hw3
          · exact hx_mem
          · exact hy_mem
          · exact (rc_mem_rcSet_iff hcomp).mpr (hC₁.mem_rcSet_of_mem_cycle List.mem_cons_self
              (List.mem_cons_of_mem x (List.mem_append_left _ (List.mem_reverse.mp hu))))
          · exact hC₁.mem_rcSet_of_mem_cycle List.mem_cons_self
              (List.mem_cons_of_mem x (List.mem_append_right _ (List.mem_cons_of_mem _ hw2)))
          · exact hC₁.oriented.mem_rcSet w (List.mem_append_right _ hw3)
      refine finish rest' Cs hC₂ ?_
      simp only [coverOverlap_cons]
      have hcyc : cycleOverlap (x :: (mid₁ ++ rc comp y :: mid₂)) ≤
          cycleOverlap (x :: y :: rest') := by
        set q := seg.head hseg_ne
        have hseg_last : seg.getLast hseg_ne = rc comp y := by simp [seg]
        have hseg_rc_last : (y :: mid₁.reverse.map (rc comp)).getLast (List.cons_ne_nil _ _) =
            rc comp q := by
          have h1 := congrArg List.getLast? hseg_rc
          rw [List.getLast?_map, List.getLast?_reverse,
            List.head?_eq_some_head hseg_ne,
            List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)] at h1
          simpa using h1.symm
        have hseg_po : pathOverlap (y :: mid₁.reverse.map (rc comp)) = pathOverlap seg := by
          rw [← hseg_rc]; exact pathOverlap_reverse_rc hcomp seg
        have hxq : ov x q ≤ ov x y :=
          hmax (x, q) (mem_mgreedyPairs_of_mem_cycle hcomp hC₁ List.mem_cons_self
            List.mem_cons_self (List.mem_cons_of_mem x (by
              have hqm : q ∈ seg := List.head_mem hseg_ne
              simp only [seg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hqm ⊢
              tauto)))
        cases mid₂ with
        | nil =>
          have hrcyx : ov (rc comp y) x ≤ ov x y :=
            hmax (rc comp y, x) (mem_mgreedyPairs_of_mem_cycle hcomp hC₁
              List.mem_cons_self (List.mem_cons_of_mem x (by simp)) List.mem_cons_self)
          have hrcm := rc_monge_ov hcomp hxq hrcyx
          have h1 : cycleOverlap (x :: (mid₁ ++ [rc comp y])) =
              ov x q + pathOverlap seg + ov (rc comp y) x := by
            have heq : x :: (mid₁ ++ [rc comp y]) = x :: seg := rfl
            rw [heq, cycleOverlap_cons]
            have hpo := pathOverlap_append (List.cons_ne_nil x []) hseg_ne
            simp only [List.singleton_append, pathOverlap_singleton, List.getLast_singleton,
              Nat.zero_add] at hpo
            rw [hpo, List.getLast_cons hseg_ne, hseg_last]
          have h2 : cycleOverlap (x :: y :: (mid₁.reverse.map (rc comp) ++ [])) =
              ov x y + pathOverlap seg + ov (rc comp q) x := by
            rw [List.append_nil, cycleOverlap_cons, pathOverlap_cons_cons,
              List.getLast_cons (List.cons_ne_nil _ _), hseg_rc_last, hseg_po]
          dsimp only [rest']
          omega
        | cons r rs =>
          have hrcyr : ov (rc comp y) r ≤ ov x y :=
            hmax (rc comp y, r) (mem_mgreedyPairs_of_mem_cycle hcomp hC₁
              List.mem_cons_self (List.mem_cons_of_mem x (by simp))
              (List.mem_cons_of_mem x (by simp)))
          have hrcm := rc_monge_ov hcomp hxq hrcyr
          have h1 : cycleOverlap (x :: (mid₁ ++ rc comp y :: r :: rs)) =
              ov x q + pathOverlap seg + ov (rc comp y) r + pathOverlap (r :: rs) +
                ov ((r :: rs).getLast (List.cons_ne_nil r rs)) x := by
            have heq : mid₁ ++ rc comp y :: r :: rs = seg ++ (r :: rs) := by simp [seg]
            rw [heq, cycleOverlap_cons]
            have hpo1 := pathOverlap_append (List.cons_ne_nil x [])
              (List.append_ne_nil_of_left_ne_nil hseg_ne (r :: rs))
            simp only [List.singleton_append, pathOverlap_singleton, List.getLast_singleton,
              Nat.zero_add, List.head_append_of_ne_nil hseg_ne] at hpo1
            rw [hpo1, pathOverlap_append hseg_ne (List.cons_ne_nil r rs), hseg_last, List.head_cons,
              List.getLast_cons (List.append_ne_nil_of_left_ne_nil hseg_ne (r :: rs)),
              List.getLast_append_of_ne_nil _ (List.cons_ne_nil r rs)]
            dsimp only [q]
            omega
          have h2 : cycleOverlap (x :: y :: (mid₁.reverse.map (rc comp) ++ r :: rs)) =
              ov x y + pathOverlap seg + ov (rc comp q) r + pathOverlap (r :: rs) +
                ov ((r :: rs).getLast (List.cons_ne_nil r rs)) x := by
            have heq : y :: (mid₁.reverse.map (rc comp) ++ r :: rs) =
                (y :: mid₁.reverse.map (rc comp)) ++ (r :: rs) := rfl
            rw [cycleOverlap_cons, pathOverlap_cons_cons, heq,
              pathOverlap_append (List.cons_ne_nil y _) (List.cons_ne_nil r rs),
              hseg_rc_last, hseg_po, List.head_cons,
              List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil r rs)),
              List.getLast_append_of_ne_nil _ (List.cons_ne_nil r rs)]
            omega
          dsimp only [rest']
          omega
      omega
    · -- Subcase 2a: `y` or `rc comp y` lies in some other cycle `Cs[j]`.
      have hy_Cs : y ∈ Cs.flatten ∨ rc comp y ∈ Cs.flatten := by
        simp only [List.flatten_cons, List.mem_append, List.mem_cons] at hy_in_flat
        rcases hy_in_flat with ((rfl | h) | h) | ((h0 | h) | h)
        · exact absurd rfl hy_ne_x
        · exact absurd h hy_rest
        · exact Or.inl h
        · exact absurd h0 hrcy_ne_x
        · exact absurd h hrcy_rest
        · exact Or.inr h
      have hex_Cs : ∃ (rest₂ : List (List α)) (Cs_rem : List (List (List α))),
          IsCycleCover comp S ((x :: rest) :: (y :: rest₂) :: Cs_rem) ∧
          coverOverlap ((x :: rest) :: (y :: rest₂) :: Cs_rem) =
            coverOverlap ((x :: rest) :: Cs) := by
        have hex_y_Cs : ∃ Cs₁ : List (List (List α)),
            IsCycleCover comp S ((x :: rest) :: Cs₁) ∧
            coverOverlap ((x :: rest) :: Cs₁) = coverOverlap ((x :: rest) :: Cs) ∧
            y ∈ Cs₁.flatten := by
          rcases hy_Cs with hyC | hrcyC
          · exact ⟨Cs, hC₁, rfl, hyC⟩
          · rw [List.mem_flatten] at hrcyC
            obtain ⟨c, hcCs, hrc_c⟩ := hrcyC
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcCs
            have hj1 : j + 1 < ((x :: rest) :: Cs).length := by simp [hj]
            obtain ⟨hcov', hwt'⟩ := isCycleCover_replace_rcCycle hcomp hC₁ hj1
            have hset_eq : ((x :: rest) :: Cs).set (j + 1)
                (rcCycle comp ((x :: rest) :: Cs)[j + 1]) =
                (x :: rest) :: Cs.set j (rcCycle comp Cs[j]) := rfl
            rw [hset_eq] at hcov' hwt'
            have hov' : coverOverlap ((x :: rest) :: Cs.set j (rcCycle comp Cs[j])) =
                coverOverlap ((x :: rest) :: Cs) := by
              have h1 := coverWeight_add_coverOverlap hcomp hS hC₁
              have h2 := coverWeight_add_coverOverlap hcomp hS hcov'
              omega
            refine ⟨Cs.set j (rcCycle comp Cs[j]), hcov', hov', ?_⟩
            rw [List.mem_flatten]
            refine ⟨rcCycle comp Cs[j], ?_, ?_⟩
            · have hm := List.getElem_mem (show j < (Cs.set j (rcCycle comp Cs[j])).length by
                simp [hj])
              rwa [List.getElem_set_self] at hm
            · rw [rcCycle_eq, List.mem_map]
              exact ⟨rc comp y, List.mem_reverse.mpr hrc_c, rc_rc hcomp y⟩
        obtain ⟨Cs₁, hCs₁, hov_Cs₁, hy_Cs₁⟩ := hex_y_Cs
        rw [List.mem_flatten] at hy_Cs₁
        obtain ⟨c, hcCs₁, hyc⟩ := hy_Cs₁
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcCs₁
        obtain ⟨k, hk, hyk⟩ := List.mem_iff_getElem.mp hyc
        have hrot_ne : Cs₁[j].rotate k ≠ [] := by
          simpa using hCs₁.nonempty_cycles _ (List.mem_cons_of_mem _ (List.getElem_mem hj))
        cases hrot : Cs₁[j].rotate k with
        | nil => exact absurd hrot hrot_ne
        | cons hd rest₂ =>
          have hhd : hd = y := by
            have h0 : (Cs₁[j].rotate k)[0]'(by rw [List.length_rotate]; omega) = hd := by
              simp [hrot]
            rw [List.getElem_rotate, Nat.zero_add] at h0
            have h0' : Cs₁[j][k]'hk = hd := by simpa only [Nat.mod_eq_of_lt hk] using h0
            exact h0'.symm.trans hyk
          rw [hhd] at hrot
          let Cs_rem := Cs₁.take j ++ Cs₁.drop (j + 1)
          have hsplit_Cs := list_split_at Cs₁ hj
          have hset_Cs := list_set_eq_split Cs₁ hj (y :: rest₂)
          have hperm_Cs : ((y :: rest₂) :: Cs_rem).Perm (Cs₁.set j (y :: rest₂)) := by
            rw [hset_Cs]; exact List.perm_middle.symm
          have hcov_set : IsCycleCover comp S ((x :: rest) :: Cs₁.set j (y :: rest₂)) := by
            have hj1 : j + 1 < ((x :: rest) :: Cs₁).length := by simp [hj]
            have hp : (y :: rest₂).Perm ((x :: rest) :: Cs₁)[j + 1] := by
              rw [← hrot]; exact List.rotate_perm _ k
            exact isCycleCover_replace_perm hCs₁ hj1 hp
          have hperm_all : ((x :: rest) :: (y :: rest₂) :: Cs_rem).Perm
              ((x :: rest) :: Cs₁.set j (y :: rest₂)) := hperm_Cs.cons _
          have hflat_p : ((x :: rest) :: (y :: rest₂) :: Cs_rem).flatten.Perm
              ((x :: rest) :: Cs₁.set j (y :: rest₂)).flatten := List.Perm.flatten hperm_all
          have hcov_fin : IsCycleCover comp S ((x :: rest) :: (y :: rest₂) :: Cs_rem) :=
            ⟨fun d hd ↦ hcov_set.nonempty_cycles d (hperm_all.subset hd),
             ⟨by rw [hflat_p.length_eq, hcov_set.oriented.length_eq],
              by rw [(hflat_p.map (rcClass comp)).nodup_iff]; exact hcov_set.oriented.nodup_rcClass,
              fun u hu ↦ hcov_set.oriented.mem_rcSet u (hflat_p.subset hu)⟩⟩
          refine ⟨rest₂, Cs_rem, hcov_fin, ?_⟩
          have hw1 : coverWeight ((x :: rest) :: (y :: rest₂) :: Cs_rem) =
              coverWeight ((x :: rest) :: Cs₁) := by
            have hw_p : coverWeight ((x :: rest) :: (y :: rest₂) :: Cs_rem) =
                coverWeight ((x :: rest) :: Cs₁.set j (y :: rest₂)) := by
              rw [coverWeight_eq_sum, coverWeight_eq_sum]
              exact (hperm_all.map cycleWeight).sum_eq
            have hcw : cycleWeight (y :: rest₂) = cycleWeight Cs₁[j] := by
              rw [← hrot, cycleWeight_rotate]
            rw [hw_p, coverWeight_cons, coverWeight_cons, hset_Cs]
            conv_rhs => rw [hsplit_Cs]
            simp only [coverWeight_append, coverWeight_cons, hcw]
          have hba1 := coverWeight_add_coverOverlap hcomp hS hcov_fin
          have hba2 := coverWeight_add_coverOverlap hcomp hS hCs₁
          omega
      obtain ⟨rest₂, Cs_rem, hC₂, hov₂⟩ := hex_Cs
      let C₃ := (x :: y :: (rest₂ ++ rest)) :: Cs_rem
      have hflat_perm : C₃.flatten.Perm ((x :: rest) :: (y :: rest₂) :: Cs_rem).flatten := by
        simp only [C₃, List.flatten_cons, List.cons_append, List.append_assoc]
        refine List.Perm.cons x ?_
        have hp : ((y :: rest₂) ++ rest).Perm (rest ++ (y :: rest₂)) := List.perm_append_comm
        simpa only [List.cons_append, List.append_assoc] using hp.append_right Cs_rem.flatten
      have hC₃ : IsCycleCover comp S C₃ :=
        ⟨fun c hc ↦ by
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact List.cons_ne_nil _ _
          · exact hC₂.nonempty_cycles c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc')),
         ⟨by rw [hflat_perm.length_eq, hC₂.oriented.length_eq],
          by rw [(hflat_perm.map (rcClass comp)).nodup_iff]; exact hC₂.oriented.nodup_rcClass,
          fun w hw ↦ hC₂.oriented.mem_rcSet w (hflat_perm.subset hw)⟩⟩
      refine finish (rest₂ ++ rest) Cs_rem hC₃ ?_
      rw [← hov₂]
      simp only [coverOverlap_cons]
      have hmerge_ov : cycleOverlap (x :: rest) + cycleOverlap (y :: rest₂) ≤
          cycleOverlap (x :: y :: (rest₂ ++ rest)) := by
        set p := (y :: rest₂).getLast (List.cons_ne_nil y rest₂)
        have hpy : ov p y ≤ ov x y :=
          hmax (p, y) (mem_mgreedyPairs_of_mem_cycle hcomp hC₂
            (List.mem_cons_of_mem _ List.mem_cons_self)
            (List.getLast_mem (List.cons_ne_nil y rest₂)) List.mem_cons_self)
        cases rest with
        | nil =>
          have hxx : ov x x ≤ ov x y :=
            hmax (x, x) (mem_mgreedyPairs_of_mem_cycle hcomp hC₂ List.mem_cons_self
              List.mem_cons_self List.mem_cons_self)
          have hmonge := monge_ov hxx hpy
          dsimp only [p] at hmonge
          simp only [List.append_nil, cycleOverlap_cons, pathOverlap_singleton,
            List.getLast_singleton, pathOverlap_cons_cons,
            List.getLast_cons (List.cons_ne_nil y rest₂)]
          omega
        | cons q qs =>
          have hxq : ov x q ≤ ov x y :=
            hmax (x, q) (mem_mgreedyPairs_of_mem_cycle hcomp hC₂ List.mem_cons_self
              List.mem_cons_self (List.mem_cons_of_mem x List.mem_cons_self))
          have hmonge := monge_ov hxq hpy
          have h1 : cycleOverlap (x :: q :: qs) =
              ov x q + pathOverlap (q :: qs) +
                ov ((q :: qs).getLast (List.cons_ne_nil q qs)) x := by
            rw [cycleOverlap_cons, pathOverlap_cons_cons,
              List.getLast_cons (List.cons_ne_nil q qs)]
          have h2 : cycleOverlap (y :: rest₂) = pathOverlap (y :: rest₂) + ov p y := by
            rw [cycleOverlap_cons]
          have h3 : cycleOverlap (x :: y :: (rest₂ ++ q :: qs)) =
              ov x y + pathOverlap (y :: rest₂) + ov p q + pathOverlap (q :: qs) +
                ov ((q :: qs).getLast (List.cons_ne_nil q qs)) x := by
            have heq : y :: (rest₂ ++ q :: qs) = (y :: rest₂) ++ (q :: qs) := rfl
            rw [cycleOverlap_cons, pathOverlap_cons_cons, heq,
              pathOverlap_append (List.cons_ne_nil y rest₂) (List.cons_ne_nil q qs),
              List.head_cons,
              List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil q qs)),
              List.getLast_append_of_ne_nil _ (List.cons_ne_nil q qs)]
            dsimp only [p]
            omega
          omega
      omega

/-- Expanding one occurrence of `z = mergePair x y` inside a cycle `c_old = pre ++ z :: post`
to `c_new = pre ++ x :: y :: post` preserves `cycleMerge`, shifts `cycleOverlap` by `ov x y`,
preserves the closing-edge overlap, and preserves `HasMinClosingOverlap`. -/
theorem expand_single_cycle_mergePair {comp : α → α} (hcomp : Function.Involutive comp)
    {S : Finset (List α)} (hS : IsValidInstance comp S)
    {x y : List α} (hx : x ∈ rcSet comp S) (hy : y ∈ rcSet comp S)
    (hne : x ≠ y)
    (hmax : ∀ p ∈ mgreedyPairs comp S, ov p.1 p.2 ≤ ov x y)
    (pre post : List (List α))
    (hrest : ∀ w ∈ pre ++ post, w ∈ rcSet comp S ∧ w ∉ rcClass comp x ∧ w ∉ rcClass comp y)
    (hmin : HasMinClosingOverlap (pre ++ mergePair x y :: post))
    (hclose_le : ov ((pre ++ mergePair x y :: post).getLast (by simp))
      ((pre ++ mergePair x y :: post).head (by simp)) ≤ ov x y) :
    let c_old := pre ++ mergePair x y :: post
    let c_new := pre ++ x :: y :: post
    cycleMerge c_new = cycleMerge c_old ∧
    cycleOverlap c_new = ov x y + cycleOverlap c_old ∧
    ov (c_new.getLast (by simp [c_new])) (c_new.head (by simp [c_new])) =
      ov (c_old.getLast (by simp [c_old])) (c_old.head (by simp [c_old])) ∧
    HasMinClosingOverlap c_new := by
  set z := mergePair x y
  set c_old := pre ++ z :: post
  set c_new := pre ++ x :: y :: post
  have hco_ne : c_old ≠ [] := by simp [c_old]
  have hcn_ne : c_new ≠ [] := by simp [c_new]
  have hpre_nx : ∀ w ∈ pre, ¬ x <:+: w := fun w hw hinf ↦
    let hp := hrest w (List.mem_append_left post hw)
    hp.2.1 (mem_rcClass_iff.mpr (Or.inl (hS.eq_of_infix hx hp.1 hinf).symm))
  have hpost_ny : ∀ w ∈ post, ¬ y <:+: w := fun w hw hinf ↦
    let hp := hrest w (List.mem_append_right pre hw)
    hp.2.2 (mem_rcClass_iff.mpr (Or.inl (hS.eq_of_infix hy hp.1 hinf).symm))
  have hmerge : cycleMerge c_new = cycleMerge c_old := by
    rw [cycleMerge_eq, cycleMerge_eq]
    exact mergeList_expand_mergePair hcomp pre post hpre_nx hpost_ny
  have hclose_eq : ov (c_new.getLast hcn_ne) (c_new.head hcn_ne) =
      ov (c_old.getLast hco_ne) (c_old.head hco_ne) := by
    cases pre with
    | nil =>
      cases post with
      | nil =>
        simp only [c_new, c_old, List.nil_append, List.getLast_cons (List.cons_ne_nil y []),
          List.getLast_singleton, List.head_cons]
        have hxx : ov x x ≤ ov x y := hmax (x, x) (mem_mgreedyPairs_iff.mpr ⟨hx, hx, Or.inl rfl⟩)
        have hyy : ov y y ≤ ov x y := hmax (y, y) (mem_mgreedyPairs_iff.mpr ⟨hy, hy, Or.inl rfl⟩)
        have hxny : ¬ x <:+: y := fun h ↦ hne (hS.eq_of_infix hx hy h)
        have hynx : ¬ y <:+: x := fun h ↦ hne (hS.eq_of_infix hy hx h).symm
        exact (ov_mergePair_self hcomp (hS.ne_nil_of_mem_rcSet hx)
          (hS.ne_nil_of_mem_rcSet hy) hxny hynx hxx hyy).symm
      | cons b bs =>
        simp only [c_new, c_old, List.nil_append,
          List.getLast_cons (List.cons_ne_nil b bs),
          List.getLast_cons (List.cons_ne_nil y (b :: bs)), List.head_cons]
        have hlast_mem : (b :: bs).getLast (List.cons_ne_nil b bs) ∈ b :: bs :=
          List.getLast_mem _
        have hlp := hrest _ (List.mem_append_right [] hlast_mem)
        have hxnl : ¬ x <:+: (b :: bs).getLast (List.cons_ne_nil b bs) := fun h ↦
          hlp.2.1 (mem_rcClass_iff.mpr (Or.inl (hS.eq_of_infix hx hlp.1 h).symm))
        exact (ov_mergePair_right hcomp hxnl).symm
    | cons a as =>
      cases post with
      | nil =>
        have hgl1 : (a :: as ++ [x, y]).getLast (by simp) = y := by simp
        have hgl2 : (a :: as ++ [z]).getLast (by simp) = z := by simp
        have hhd1 : (a :: as ++ [x, y]).head (by simp) = a := by simp
        have hhd2 : (a :: as ++ [z]).head (by simp) = a := by simp
        dsimp only [c_new, c_old]
        rw [hgl1, hgl2, hhd1, hhd2]
        have ha_p := hrest a (List.mem_append_left [] List.mem_cons_self)
        have hyna : ¬ y <:+: a := fun h ↦
          ha_p.2.2 (mem_rcClass_iff.mpr (Or.inl (hS.eq_of_infix hy ha_p.1 h).symm))
        exact (ov_mergePair_left hyna).symm
      | cons b bs =>
        have hgl1 : (a :: as ++ x :: y :: b :: bs).getLast (by simp) =
            (b :: bs).getLast (List.cons_ne_nil b bs) := by simp
        have hgl2 : (a :: as ++ z :: b :: bs).getLast (by simp) =
            (b :: bs).getLast (List.cons_ne_nil b bs) := by simp
        have hhd1 : (a :: as ++ x :: y :: b :: bs).head (by simp) = a := by simp
        have hhd2 : (a :: as ++ z :: b :: bs).head (by simp) = a := by simp
        dsimp only [c_new, c_old]
        rw [hgl1, hgl2, hhd1, hhd2]
  have hov_eq : cycleOverlap c_new = ov x y + cycleOverlap c_old := by
    have h1 := mergeList_length_add_pathOverlap c_new
    have h2 := mergeList_length_add_pathOverlap c_old
    have hml : (mergeList c_new).length = (mergeList c_old).length := by
      rw [← cycleMerge_eq, ← cycleMerge_eq, hmerge]
    have hsum : (c_new.map List.length).sum = (c_old.map List.length).sum + ov x y := by
      simp only [c_new, c_old, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have hzlen : z.length + ov x y = x.length + y.length := mergePair_length_add_ov x y
      omega
    have hc_gen : ∀ (l : List (List α)) (hl : l ≠ []),
        cycleOverlap l = pathOverlap l + ov (l.getLast hl) (l.head hl) := by
      intro l hl
      cases l with
      | nil => exact absurd rfl hl
      | cons u us => rw [cycleOverlap_cons, List.head_cons]
    have hc1 := hc_gen c_new hcn_ne
    have hc2 := hc_gen c_old hco_ne
    omega
  have hmin_new : HasMinClosingOverlap c_new := by
    rw [hasMinClosingOverlap_iff]
    intro _ k hk
    rw [hclose_eq]
    simp only [c_new, List.length_append, List.length_cons] at hk
    by_cases hk_lt : k + 1 < pre.length
    · have hg1 : c_new[k]'(by simp [c_new]; omega) = c_old[k]'(by simp [c_old]; omega) := by
        simp only [c_new, c_old]
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      have hg2 : c_new[k + 1]'(by simp [c_new]; omega) =
          c_old[k + 1]'(by simp [c_old]; omega) := by
        simp only [c_new, c_old]
        rw [List.getElem_append_left hk_lt, List.getElem_append_left hk_lt]
      rw [hg1, hg2]
      exact hmin hco_ne k (by simp [c_old]; omega)
    · by_cases hk_pre : k + 1 = pre.length
      · have hg1 : c_new[k]'(by simp [c_new]; omega) = pre[k]'(by omega) := by
          simp only [c_new]; rw [List.getElem_append_left (by omega)]
        have hg2 : c_new[k + 1]'(by simp [c_new]; omega) = x := by
          simp only [c_new]; rw [List.getElem_append_right (by omega)]; simp [hk_pre]
        have hco_k1 : k + 1 < c_old.length := by simp [c_old]; omega
        have hco_k : k < c_old.length := by omega
        have hg1' : c_old[k]'hco_k = pre[k]'(by omega) := by
          simp only [c_old]; rw [List.getElem_append_left (by omega)]
        have hg2' : c_old[k + 1]'hco_k1 = z := by
          simp only [c_old]; rw [List.getElem_append_right (by omega)]; simp [hk_pre]
        have hov_eq' : ov (pre[k]'(by omega)) x = ov (c_old[k]'hco_k) (c_old[k + 1]'hco_k1) := by
          rw [hg1', hg2']
          exact (ov_mergePair_right hcomp (hpre_nx _ (List.getElem_mem (by omega)))).symm
        rw [hg1, hg2, hov_eq']
        exact hmin hco_ne k hco_k1
      · by_cases hk_mid : k = pre.length
        · have hg1 : c_new[k]'(by simp [c_new]; omega) = x := by
            simp only [c_new]; rw [List.getElem_append_right (by omega)]; simp [hk_mid]
          have hg2 : c_new[k + 1]'(by simp [c_new]; omega) = y := by
            simp only [c_new]; rw [List.getElem_append_right (by omega)]; simp [hk_mid]
          rw [hg1, hg2]
          exact hclose_le
        · by_cases hk_after : k = pre.length + 1
          · have hpost_pos : 0 < post.length := by omega
            have hg1 : c_new[k]'(by simp [c_new]; omega) = y := by
              simp only [c_new]; rw [List.getElem_append_right (by omega)]; simp [hk_after]
            have hg2 : c_new[k + 1]'(by simp [c_new]; omega) = post[0]'hpost_pos := by
              simp only [c_new]
              rw [List.getElem_append_right (by omega)]
              have hsub : k + 1 - pre.length = 2 := by omega
              simp [hsub]
            have hco_p1 : pre.length + 1 < c_old.length := by simp [c_old]; omega
            have hco_p : pre.length < c_old.length := by omega
            have hg1' : c_old[pre.length]'hco_p = z := by
              simp only [c_old]; rw [List.getElem_append_right le_rfl]; simp
            have hg2' : c_old[pre.length + 1]'hco_p1 = post[0]'hpost_pos := by
              simp only [c_old]; rw [List.getElem_append_right (by omega)]; simp
            have hov_eq' : ov y (post[0]'hpost_pos) =
                ov (c_old[pre.length]'hco_p) (c_old[pre.length + 1]'hco_p1) := by
              rw [hg1', hg2']
              exact (ov_mergePair_left (hpost_ny _ (List.getElem_mem hpost_pos))).symm
            rw [hg1, hg2, hov_eq']
            exact hmin hco_ne pre.length hco_p1
          · have hg1 : c_new[k]'(by simp [c_new]; omega) =
                c_old[k - 1]'(by simp [c_old]; omega) := by
              simp only [c_new, c_old]
              rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              set m := k - pre.length - 2
              have h1 : k - pre.length = m + 2 := by omega
              have h2 : k - 1 - pre.length = m + 1 := by omega
              simp only [h1, h2, List.getElem_cons_succ]
            have hg2 : c_new[k + 1]'(by simp [c_new]; omega) =
                c_old[k]'(by simp [c_old]; omega) := by
              simp only [c_new, c_old]
              rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              set m := k - pre.length - 1
              have h1 : k + 1 - pre.length = m + 2 := by omega
              have h2 : k - pre.length = m + 1 := by omega
              simp only [h1, h2, List.getElem_cons_succ]
            rw [hg1, hg2]
            have hm := hmin hco_ne (k - 1) (by simp [c_old]; omega)
            have hsub : k - 1 + 1 = k := by omega
            simpa only [hsub] using hm
  exact ⟨hmerge, hov_eq, hclose_eq, hmin_new⟩

end

end Papers.arxiv_2601_15814
