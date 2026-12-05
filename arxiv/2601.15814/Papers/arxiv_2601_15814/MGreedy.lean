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

public import Papers.arxiv_2601_15814.CycleSurgery

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Rotate

/-!
# `MGREEDY-RC` and Optimal Cycle Cover Construction (`arXiv:2601.15814`)

Formalization of Algorithm 1 (`MGREEDY-RC`) and Lemma 1 (Jiang et al. 1992) from Section 2.1 of
Ryosuke Yamano and Tetsuo Shibuya, *"Improved Approximation Ratios for the Shortest Common
Superstring Problem with Reverse Complements"* (`arXiv:2601.15814`, `main.tex` lines 226–293).

## Main definitions

* `IsMGreedyRun`: relational execution semantics of `MGREEDY-RC` covering all valid max-overlap
  tie-breaking runs.
* `mgreedyRCSet`, `mgreedyRC`: concrete deterministic `MGREEDY-RC` producing the closed-cycle set
  `T` and its concatenated superstring.

## Main results

* `mgreedy_creates_optimal_cycle_cover`: Lemma 1 (Jiang et al. 1992, `main.tex` lines 291–293),
  establishing that every run of `MGREEDY-RC` creates an optimal cycle cover `C = CYC(G_S)` with
  `T = {⟨c⟩ | c ∈ C}` and minimum-overlap closing edges.
* `isValidInstance_and_totalLen_of_optimalCycleCover`: `T` is a valid SCS-RC instance with
  `totalLen T = ∑_{c ∈ C} |⟨c⟩|`.
* `isSuperstringRC_of_superstring_T`, `concat_toList_spec`: any superstring of `T` (in particular
  concatenating `T`) is a valid SCS-RC superstring of `S`.
* `isMGreedyRun_mgreedyRCSet`: the concrete algorithm `mgreedyRCSet` satisfies `IsMGreedyRun`.
-/

namespace Papers.arxiv_2601_15814

public section

variable {α : Type*} [DecidableEq α]

/-! ### Algorithm 1 (`MGREEDY-RC`) and Lemma 1 (Jiang et al. 1992) -/

/-- Relational semantics of Algorithm 1 (`MGREEDY-RC`, `main.tex` lines 226–251), capturing
every valid tie-breaking execution from input set `S` to closed-cycle string set `T`. -/
inductive IsMGreedyRun (comp : α → α) : Finset (List α) → Finset (List α) → Prop where
  | empty : IsMGreedyRun comp ∅ ∅
  | close {S T : Finset (List α)} {x : List α}
      (hx : (x, x) ∈ mgreedyPairs comp S)
      (hmax : ∀ p ∈ mgreedyPairs comp S, ov p.1 p.2 ≤ ov x x)
      (hrest : IsMGreedyRun comp (S \ rcClass comp x) T) :
      IsMGreedyRun comp S (insert x T)
  | merge {S T : Finset (List α)} {x y : List α}
      (hxy : (x, y) ∈ mgreedyPairs comp S)
      (hne : x ≠ y)
      (hmax : ∀ p ∈ mgreedyPairs comp S, ov p.1 p.2 ≤ ov x y)
      (hrest : IsMGreedyRun comp
        (insert (mergePair x y) ((S \ rcClass comp x) \ rcClass comp y)) T) :
      IsMGreedyRun comp S T

/-- **Lemma 1 (Jiang et al. 1992, `main.tex` lines 291–293)** with closing-edge minimality:
every run of `MGREEDY-RC` on a valid SCS-RC instance `S` creates an optimal cycle cover
`C = CYC(G_S)` whose merged cycle strings equal `T`, and in which every cycle's closing edge has
minimum overlap among all edges of that cycle (and at most the maximum overlap in `mgreedyPairs`).
-/
theorem mgreedy_creates_optimal_cycle_cover {comp : α → α} (hcomp : Function.Involutive comp)
    {S T : Finset (List α)} (hS : IsValidInstance comp S) (hrun : IsMGreedyRun comp S T) :
    ∃ C : List (List (List α)),
      IsOptimalCycleCover comp S C ∧
      T = (C.map cycleMerge).toFinset ∧
      (∀ c ∈ C, HasMinClosingOverlap c) ∧
      (∀ c ∈ C, ∀ hc : c ≠ [],
        ∃ p ∈ mgreedyPairs comp S, ov (c.getLast hc) (c.head hc) ≤ ov p.1 p.2) := by
  induction hrun with
  | empty =>
    refine ⟨[], ⟨⟨fun _ h ↦ absurd h List.not_mem_nil,
      ⟨by simp, by simp, fun _ h ↦ absurd h List.not_mem_nil⟩⟩, fun _ _ ↦ by simp⟩,
      by simp, fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  | @close S T' x hx hmax hrest ih =>
    have hx_mem : x ∈ rcSet comp S := (mem_mgreedyPairs_iff.mp hx).1
    have hS' := isValidInstance_sdiff_rcClass hcomp hS hx_mem
    obtain ⟨C', hC'_opt, hT', hmin', hub'⟩ := ih hS'.1
    have hC_cov : IsCycleCover comp S ([x] :: C') := by
      refine ⟨fun c hc ↦ ?_, ⟨?_, ?_, ?_⟩⟩
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact List.cons_ne_nil _ _
        · exact hC'_opt.isCover.nonempty_cycles c hc'
      · simp only [List.flatten_cons, List.singleton_append, List.length_cons,
          hC'_opt.isCover.oriented.length_eq]
        exact hS'.2.1
      · simp only [List.flatten_cons, List.singleton_append, List.map_cons, List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, hC'_opt.isCover.oriented.nodup_rcClass⟩
        rw [List.mem_map] at hmem
        obtain ⟨w, hw, hcls⟩ := hmem
        have hw' := hC'_opt.isCover.oriented.mem_rcSet w hw
        rw [rcSet_sdiff_rcClass hcomp S x, Finset.mem_sdiff] at hw'
        exact hw'.2 (mem_rcClass_iff.mpr ((rcClass_eq_iff hcomp).mp hcls))
      · intro w hw
        simp only [List.flatten_cons, List.singleton_append, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact hx_mem
        · have hm := hC'_opt.isCover.oriented.mem_rcSet w hw'
          rw [rcSet_sdiff_rcClass hcomp S x, Finset.mem_sdiff] at hm
          exact hm.1
    have hC_opt : IsOptimalCycleCover comp S ([x] :: C') := by
      refine ⟨hC_cov, fun C_alt hC_alt ↦ ?_⟩
      obtain ⟨C_alt', hC_alt'_cov, hov_le⟩ :=
        exists_cycleCover_close_step hcomp hS hx hmax hC_alt
      have hw_alt' := hC'_opt.min_weight C_alt' hC_alt'_cov
      have hb1 := coverWeight_add_coverOverlap hcomp hS hC_cov
      have hb2 := coverWeight_add_coverOverlap hcomp hS hC_alt
      have hb3 := coverWeight_add_coverOverlap hcomp hS'.1 hC'_opt.isCover
      have hb4 := coverWeight_add_coverOverlap hcomp hS'.1 hC_alt'_cov
      have hov_C : coverOverlap ([x] :: C') = ov x x + coverOverlap C' := by
        simp [cycleOverlap_cons]
      omega
    refine ⟨[x] :: C', hC_opt, ?_, fun c hc ↦ ?_, fun c hc hne ↦ ?_⟩
    · rw [hT', List.map_cons, List.toFinset_cons, cycleMerge_eq, mergeList_singleton]
    · rcases List.mem_cons.mp hc with rfl | hc'
      · rw [hasMinClosingOverlap_iff]; intro _ k hk; simp at hk
      · exact hmin' c hc'
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨(x, x), hx, by simp⟩
      · obtain ⟨p, hp, hple⟩ := hub' c hc' hne
        refine ⟨p, ?_, hple⟩
        rw [mem_mgreedyPairs_iff] at hp ⊢
        rw [rcSet_sdiff_rcClass hcomp S x, Finset.mem_sdiff, Finset.mem_sdiff] at hp
        exact ⟨hp.1.1, hp.2.1.1, hp.2.2⟩
  | @merge S T x y hxy hne hmax hrest ih =>
    have hx_mem : x ∈ rcSet comp S := (mem_mgreedyPairs_iff.mp hxy).1
    have hy_mem : y ∈ rcSet comp S := (mem_mgreedyPairs_iff.mp hxy).2.1
    have hrc_ne : rc comp x ≠ y := by
      rcases (mem_mgreedyPairs_iff.mp hxy).2.2 with h | ⟨_, h⟩
      · exact absurd h hne
      · exact h
    have hmax_m : ∀ w ∈ rcSet comp S, w ∉ rcClass comp x → w ∉ rcClass comp y →
        ov x w ≤ ov x y ∧ ov (rc comp y) w ≤ ov x y := by
      intro w hw hwx hwy
      have hx_w : (x, w) ∈ mgreedyPairs comp S := by
        rw [mem_mgreedyPairs_iff]
        exact ⟨hx_mem, hw, Or.inr ⟨fun h ↦ hwx (mem_rcClass_iff.mpr (Or.inl h.symm)),
          fun h ↦ hwx (mem_rcClass_iff.mpr (Or.inr h.symm))⟩⟩
      have hry_w : (rc comp y, w) ∈ mgreedyPairs comp S := by
        rw [mem_mgreedyPairs_iff]
        refine ⟨(rc_mem_rcSet_iff hcomp).mpr hy_mem, hw, Or.inr ⟨fun h ↦
          hwy (mem_rcClass_iff.mpr (Or.inr h.symm)), fun h ↦ by
            dsimp only at h
            exact hwy (mem_rcClass_iff.mpr (Or.inl (by rw [← h, rc_rc hcomp])))⟩⟩
      exact ⟨hmax _ hx_w, hmax _ hry_w⟩
    have hM := isValidInstance_merge hcomp hS hx_mem hy_mem hne hrc_ne hmax_m
    set z := mergePair x y
    set S' := insert z ((S \ rcClass comp x) \ rcClass comp y)
    obtain ⟨C', hC'_opt, hT', hmin', hub'⟩ := ih hM.1
    have hpair_le : ∀ p ∈ mgreedyPairs comp S', ov p.1 p.2 ≤ ov x y := by
      intro p hp
      rw [mem_mgreedyPairs_iff] at hp
      have hp1 := hp.1
      have hp2 := hp.2.1
      rw [hM.2.2.2, Finset.mem_union] at hp1 hp2
      have hxx : ov x x ≤ ov x y :=
        hmax (x, x) (mem_mgreedyPairs_iff.mpr ⟨hx_mem, hx_mem, Or.inl rfl⟩)
      have hyy : ov y y ≤ ov x y :=
        hmax (y, y) (mem_mgreedyPairs_iff.mpr ⟨hy_mem, hy_mem, Or.inl rfl⟩)
      have hxny : ¬ x <:+: y := fun h ↦ hne (hS.eq_of_infix hx_mem hy_mem h)
      have hynx : ¬ y <:+: x := fun h ↦ hne (hS.eq_of_infix hy_mem hx_mem h).symm
      have hzz : ov z z = ov y x :=
        ov_mergePair_self hcomp (hS.ne_nil_of_mem_rcSet hx_mem)
          (hS.ne_nil_of_mem_rcSet hy_mem) hxny hynx hxx hyy
      have hyx_le : ov y x ≤ ov x y :=
        hmax (y, x) (mem_mgreedyPairs_iff.mpr ⟨hy_mem, hx_mem, Or.inr ⟨hne.symm, fun h ↦ by
          dsimp only at h
          exact hrc_ne (by rw [← h, rc_rc hcomp])⟩⟩)
      have hmem_sdiff : ∀ {w : List α},
          w ∈ rcSet comp S \ (rcClass comp x ∪ rcClass comp y) →
          w ∈ rcSet comp S ∧ w ∉ rcClass comp x ∧ w ∉ rcClass comp y := by
        intro w hw
        rw [Finset.mem_sdiff, Finset.mem_union] at hw
        exact ⟨hw.1, fun h ↦ hw.2 (Or.inl h), fun h ↦ hw.2 (Or.inr h)⟩
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · exact hmax p (mem_mgreedyPairs_iff.mpr ⟨(hmem_sdiff h1).1, (hmem_sdiff h2).1, hp.2.2⟩)
      · have h1' := hmem_sdiff h1
        rcases mem_rcClass_iff.mp h2 with h2z | h2z
        · rw [h2z]
          have hxnp : ¬ x <:+: p.1 := fun h ↦
            h1'.2.1 (mem_rcClass_iff.mpr (Or.inl (hS.eq_of_infix hx_mem h1'.1 h).symm))
          rw [ov_mergePair_right hcomp hxnp]
          exact hmax (p.1, x) (mem_mgreedyPairs_iff.mpr ⟨h1'.1, hx_mem, Or.inr
            ⟨fun h ↦ h1'.2.1 (mem_rcClass_iff.mpr (Or.inl h)),
             fun h ↦ by
               dsimp only at h
               exact h1'.2.1 (mem_rcClass_iff.mpr (Or.inr (by rw [← h, rc_rc hcomp])))⟩⟩)
        · rw [h2z, rc_mergePair hcomp]
          have hrynp : ¬ rc comp y <:+: p.1 := fun h ↦
            h1'.2.2 (mem_rcClass_iff.mpr (Or.inr
              (hS.eq_of_infix ((rc_mem_rcSet_iff hcomp).mpr hy_mem) h1'.1 h).symm))
          rw [ov_mergePair_right hcomp hrynp]
          exact hmax (p.1, rc comp y) (mem_mgreedyPairs_iff.mpr
            ⟨h1'.1, (rc_mem_rcSet_iff hcomp).mpr hy_mem, Or.inr
              ⟨fun h ↦ h1'.2.2 (mem_rcClass_iff.mpr (Or.inr h)),
               fun h ↦ by
                 dsimp only at h
                 exact h1'.2.2 (mem_rcClass_iff.mpr (Or.inl (rc_injective hcomp h)))⟩⟩)
      · have h2' := hmem_sdiff h2
        rcases mem_rcClass_iff.mp h1 with h1z | h1z
        · rw [h1z]
          have hynp : ¬ y <:+: p.2 := fun h ↦
            h2'.2.2 (mem_rcClass_iff.mpr (Or.inl (hS.eq_of_infix hy_mem h2'.1 h).symm))
          rw [ov_mergePair_left hynp]
          exact hmax (y, p.2) (mem_mgreedyPairs_iff.mpr ⟨hy_mem, h2'.1, Or.inr
            ⟨fun h ↦ h2'.2.2 (mem_rcClass_iff.mpr (Or.inl h.symm)),
             fun h ↦ h2'.2.2 (mem_rcClass_iff.mpr (Or.inr h.symm))⟩⟩)
        · rw [h1z, rc_mergePair hcomp]
          have hrxnp : ¬ rc comp x <:+: p.2 := fun h ↦
            h2'.2.1 (mem_rcClass_iff.mpr (Or.inr
              (hS.eq_of_infix ((rc_mem_rcSet_iff hcomp).mpr hx_mem) h2'.1 h).symm))
          rw [ov_mergePair_left hrxnp]
          exact hmax (rc comp x, p.2) (mem_mgreedyPairs_iff.mpr
            ⟨(rc_mem_rcSet_iff hcomp).mpr hx_mem, h2'.1, Or.inr
              ⟨fun h ↦ h2'.2.1 (mem_rcClass_iff.mpr (Or.inr h.symm)),
               fun h ↦ by
                 dsimp only at h
                 exact h2'.2.1 (mem_rcClass_iff.mpr (Or.inl (by rw [← h, rc_rc hcomp])))⟩⟩)
      · rcases hp.2.2 with heq | ⟨hpne, hprc⟩
        · rw [heq]
          rcases mem_rcClass_iff.mp h2 with h2z | h2z
          · rw [h2z, hzz]; exact hyx_le
          · rw [h2z, ov_rc hcomp, hzz]; exact hyx_le
        · rcases mem_rcClass_iff.mp h1 with h1z | h1z <;>
            rcases mem_rcClass_iff.mp h2 with h2z | h2z
          · exact absurd (h1z.trans h2z.symm) hpne
          · exact absurd (by rw [h1z, h2z]) hprc
          · exact absurd (by rw [h1z, h2z, rc_rc hcomp]) hprc
          · exact absurd (h1z.trans h2z.symm) hpne
    have hz_in_flat : z ∈ C'.flatten ∨ rc comp z ∈ C'.flatten :=
      hC'_opt.isCover.oriented.mem_or_rc_mem hcomp hM.1 (Finset.mem_insert_self z _)
    have expand_dir : ∀ (u v : List α),
        u ∈ rcSet comp S → v ∈ rcSet comp S → u ≠ v → rc comp u ≠ v →
        (∀ p ∈ mgreedyPairs comp S, ov p.1 p.2 ≤ ov u v) →
        ov u v = ov x y →
        rcClass comp u ∪ rcClass comp v = rcClass comp x ∪ rcClass comp y →
        mergePair u v ∈ C'.flatten →
        ∃ C : List (List (List α)),
          IsOptimalCycleCover comp S C ∧
          T = (C.map cycleMerge).toFinset ∧
          (∀ c ∈ C, HasMinClosingOverlap c) ∧
          (∀ c ∈ C, ∀ hc : c ≠ [],
            ∃ p ∈ mgreedyPairs comp S, ov (c.getLast hc) (c.head hc) ≤ ov p.1 p.2) := by
      intro u v hu hv huv hrc_uv hmax_uv hov_uv hcls_uv hmuv_mem
      rw [List.mem_flatten] at hmuv_mem
      obtain ⟨c_z, hc_z_mem, hmuv_c⟩ := hmuv_mem
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc_z_mem
      obtain ⟨pre, post, hcz_eq⟩ := List.append_of_mem hmuv_c
      have hsplit_C' := list_split_at C' hidx
      let c_new := pre ++ u :: v :: post
      let C := C'.take idx ++ c_new :: C'.drop (idx + 1)
      have hmuv_eq : mergePair u v = z ∨ mergePair u v = rc comp z := by
        have hm' := hC'_opt.isCover.oriented.mem_rcSet (mergePair u v)
          (List.mem_flatten.mpr ⟨C'[idx], List.getElem_mem hidx, hmuv_c⟩)
        rw [hM.2.2.2, Finset.mem_union] at hm'
        rcases hm' with hsdiff | hrcz
        · exfalso
          rw [Finset.mem_sdiff, ← hcls_uv, Finset.mem_union] at hsdiff
          exact hsdiff.2 (Or.inl (mem_rcClass_iff.mpr
            (Or.inl (hS.eq_of_infix hu hsdiff.1 (left_isPrefix_mergePair u v).isInfix).symm)))
        · exact mem_rcClass_iff.mp hrcz
      have hmuv_cls : rcClass comp (mergePair u v) = rcClass comp z :=
        (rcClass_eq_iff hcomp).mpr hmuv_eq
      let rest_all := (C'.take idx).flatten ++ pre ++ post ++ (C'.drop (idx + 1)).flatten
      have hflat_C'_perm : C'.flatten.Perm (mergePair u v :: rest_all) := by
        have hflat_C' : C'.flatten =
            ((C'.take idx).flatten ++ pre) ++ (mergePair u v :: post) ++
              (C'.drop (idx + 1)).flatten := by
          conv_lhs => rw [hsplit_C']
          simp only [List.flatten_append, List.flatten_cons, hcz_eq, List.append_assoc]
        rw [hflat_C']
        have hp : (((C'.take idx).flatten ++ pre) ++ (mergePair u v :: post)).Perm
            (mergePair u v :: ((C'.take idx).flatten ++ pre ++ post)) := by
          simpa only [List.append_assoc] using
            (List.perm_middle (a := mergePair u v) (l₁ := (C'.take idx).flatten ++ pre)
              (l₂ := post))
        simpa only [rest_all, List.cons_append, List.append_assoc] using
          hp.append_right (C'.drop (idx + 1)).flatten
      have hnd_perm : (rcClass comp (mergePair u v) :: rest_all.map (rcClass comp)).Nodup := by
        have h := ((hflat_C'_perm.map (rcClass comp)).nodup_iff).mp
          hC'_opt.isCover.oriented.nodup_rcClass
        simpa only [List.map_cons] using h
      have hother_prop :
          ∀ w ∈ rest_all,
            w ∈ rcSet comp S ∧ w ∉ rcClass comp u ∧ w ∉ rcClass comp v := by
        intro w hw
        have hw_ne_cls : rcClass comp w ≠ rcClass comp (mergePair u v) := by
          intro heq
          exact (List.nodup_cons.mp hnd_perm).1 (heq ▸ List.mem_map_of_mem hw)
        have hw_in_S' : w ∈ rcSet comp S' :=
          hC'_opt.isCover.oriented.mem_rcSet w
            (hflat_C'_perm.symm.subset (List.mem_cons_of_mem _ hw))
        rw [hM.2.2.2, Finset.mem_union] at hw_in_S'
        rcases hw_in_S' with hsdiff | hrcz
        · rw [Finset.mem_sdiff, ← hcls_uv, Finset.mem_union] at hsdiff
          exact ⟨hsdiff.1, fun h ↦ hsdiff.2 (Or.inl h), fun h ↦ hsdiff.2 (Or.inr h)⟩
        · exfalso
          exact hw_ne_cls
            (((rcClass_eq_iff hcomp).mpr (mem_rcClass_iff.mp hrcz)).trans hmuv_cls.symm)
      have hprepost : ∀ w ∈ pre ++ post,
          w ∈ rcSet comp S ∧ w ∉ rcClass comp u ∧ w ∉ rcClass comp v :=
        fun w hw ↦ hother_prop w (by simp only [rest_all, List.mem_append] at hw ⊢; tauto)
      have hclose_le : ov ((pre ++ mergePair u v :: post).getLast (by simp))
          ((pre ++ mergePair u v :: post).head (by simp)) ≤ ov u v := by
        obtain ⟨p, hp, hple⟩ := hub' C'[idx] (List.getElem_mem hidx)
          (hC'_opt.isCover.nonempty_cycles _ (List.getElem_mem hidx))
        have hple' : ov ((pre ++ mergePair u v :: post).getLast (by simp))
            ((pre ++ mergePair u v :: post).head (by simp)) ≤ ov p.1 p.2 := by
          simpa only [hcz_eq] using hple
        have := hpair_le p hp
        omega
      have hexp := expand_single_cycle_mergePair hcomp hS hu hv huv hmax_uv pre post hprepost
        (by simpa only [hcz_eq] using hmin' C'[idx] (List.getElem_mem hidx)) hclose_le
      have hC_cov : IsCycleCover comp S C := by
        have hflat_C : C.flatten =
            ((C'.take idx).flatten ++ pre) ++ (u :: v :: post) ++ (C'.drop (idx + 1)).flatten := by
          simp only [C, c_new, List.flatten_append, List.flatten_cons, List.append_assoc]
        have hperm_C : C.flatten.Perm (u :: v :: rest_all) := by
          rw [hflat_C]
          have h1 : (((C'.take idx).flatten ++ pre) ++ (u :: v :: post)).Perm
              (u :: v :: ((C'.take idx).flatten ++ pre ++ post)) := by
            have hp1 : (((C'.take idx).flatten ++ pre) ++ (u :: (v :: post))).Perm
                (u :: (((C'.take idx).flatten ++ pre) ++ (v :: post))) := List.perm_middle
            have hp2 : (((C'.take idx).flatten ++ pre) ++ (v :: post)).Perm
                (v :: (((C'.take idx).flatten ++ pre) ++ post)) := List.perm_middle
            exact hp1.trans (hp2.cons u)
          simpa only [rest_all, List.cons_append, List.append_assoc] using
            h1.append_right (C'.drop (idx + 1)).flatten
        refine ⟨fun c hc ↦ ?_, ⟨?_, ?_, ?_⟩⟩
        · simp only [C, List.mem_append, List.mem_cons] at hc
          rcases hc with h1 | rfl | h2
          · exact hC'_opt.isCover.nonempty_cycles c (List.mem_of_mem_take h1)
          · simp [c_new]
          · exact hC'_opt.isCover.nonempty_cycles c (List.mem_of_mem_drop h2)
        · have h1 : C.flatten.length = C'.flatten.length + 1 := by
            rw [hperm_C.length_eq, hflat_C'_perm.length_eq]; simp
          have hcard : S'.card + 1 = S.card := hM.2.1
          rw [h1, hC'_opt.isCover.oriented.length_eq, hcard]
        · rw [(hperm_C.map (rcClass comp)).nodup_iff, List.map_cons, List.map_cons,
            List.nodup_cons, List.nodup_cons]
          have hu_ne_v : rcClass comp u ≠ rcClass comp v := fun h ↦ by
            rcases (rcClass_eq_iff hcomp).mp h with h1 | h1
            · exact huv h1
            · exact hrc_uv (by rw [h1, rc_rc hcomp])
          refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, (List.nodup_cons.mp hnd_perm).2⟩
          · rcases List.mem_cons.mp hm with h1 | h2
            · exact hu_ne_v h1
            · rw [List.mem_map] at h2
              obtain ⟨w, hw, hcls⟩ := h2
              exact (hother_prop w hw).2.1 (mem_rcClass_iff.mpr ((rcClass_eq_iff hcomp).mp hcls))
          · rw [List.mem_map] at hm
            obtain ⟨w, hw, hcls⟩ := hm
            exact (hother_prop w hw).2.2 (mem_rcClass_iff.mpr ((rcClass_eq_iff hcomp).mp hcls))
        · intro w hw
          have hw' := hperm_C.subset hw
          rcases List.mem_cons.mp hw' with rfl | hw1
          · exact hu
          · rcases List.mem_cons.mp hw1 with rfl | hw2
            · exact hv
            · exact (hother_prop w hw2).1
      have hov_C : coverOverlap C = ov x y + coverOverlap C' := by
        dsimp only [C]
        conv_rhs => rw [hsplit_C']
        simp only [coverOverlap_append, coverOverlap_cons, hcz_eq]
        have h1 : cycleOverlap c_new = ov u v + cycleOverlap (pre ++ mergePair u v :: post) :=
          hexp.2.1
        omega
      have hC_opt : IsOptimalCycleCover comp S C := by
        refine ⟨hC_cov, fun C_alt hC_alt ↦ ?_⟩
        obtain ⟨C_alt', hC_alt'_cov, hov_le⟩ :=
          exists_cycleCover_merge_step hcomp hS hxy hne hmax hC_alt
        have hw_alt' := hC'_opt.min_weight C_alt' hC_alt'_cov
        have hb1 := coverWeight_add_coverOverlap hcomp hS hC_cov
        have hb2 := coverWeight_add_coverOverlap hcomp hS hC_alt
        have hb3 := coverWeight_add_coverOverlap hcomp hM.1 hC'_opt.isCover
        have hb4 := coverWeight_add_coverOverlap hcomp hM.1 hC_alt'_cov
        have htl : totalLen S' + ov x y = totalLen S := hM.2.2.1
        omega
      refine ⟨C, hC_opt, ?_, fun c hc ↦ ?_, fun c hc hne_c ↦ ?_⟩
      · rw [hT']
        dsimp only [C]
        conv_lhs => rw [hsplit_C']
        have hm_eq : cycleMerge c_new = cycleMerge (pre ++ mergePair u v :: post) := hexp.1
        simp only [List.map_append, List.map_cons, hcz_eq, hm_eq]
      · simp only [C, List.mem_append, List.mem_cons] at hc
        rcases hc with h1 | rfl | h2
        · exact hmin' c (List.mem_of_mem_take h1)
        · exact hexp.2.2.2
        · exact hmin' c (List.mem_of_mem_drop h2)
      · refine ⟨(x, y), hxy, ?_⟩
        simp only [C, List.mem_append, List.mem_cons] at hc
        rcases hc with h1 | rfl | h2
        · obtain ⟨p, hp, hple⟩ := hub' c (List.mem_of_mem_take h1) hne_c
          exact le_trans hple (hpair_le p hp)
        · rw [hexp.2.2.1]
          dsimp only
          omega
        · obtain ⟨p, hp, hple⟩ := hub' c (List.mem_of_mem_drop h2) hne_c
          exact le_trans hple (hpair_le p hp)
    rcases hz_in_flat with hz_mem | hrcz_mem
    · exact expand_dir x y hx_mem hy_mem hne hrc_ne hmax rfl rfl hz_mem
    · refine expand_dir (rc comp y) (rc comp x)
        ((rc_mem_rcSet_iff hcomp).mpr hy_mem) ((rc_mem_rcSet_iff hcomp).mpr hx_mem)
        (fun h ↦ hne (rc_injective hcomp h).symm)
        (fun h ↦ hrc_ne (by rw [rc_rc hcomp] at h; exact h.symm))
        (fun p hp ↦ by rw [ov_rc hcomp]; exact hmax p hp) (ov_rc hcomp x y)
        (by rw [rcClass_rc hcomp, rcClass_rc hcomp, Finset.union_comm])
        (by rw [← rc_mergePair hcomp]; exact hrcz_mem)

/-- For any optimal cycle cover `C` of a valid instance `S`, the set `T = {⟨c⟩ | c ∈ C}` of merged
cycle strings is itself a valid SCS-RC instance with `T.card = C.length` and
`totalLen T = (C.map (fun c ↦ (cycleMerge c).length)).sum`. -/
theorem isValidInstance_and_totalLen_of_optimalCycleCover {comp : α → α}
    (hcomp : Function.Involutive comp) {S : Finset (List α)} (hS : IsValidInstance comp S)
    {C : List (List (List α))} (hC : IsOptimalCycleCover comp S C) :
    let T := (C.map cycleMerge).toFinset
    IsValidInstance comp T ∧
    T.card = C.length ∧
    totalLen T = (C.map (fun c ↦ (cycleMerge c).length)).sum := by
  let xOf : Fin C.length → List α := fun i ↦ cycleMerge C[i.val]
  let jOf : Fin C.length → ℕ := fun i ↦ C[i.val].length - 1
  have hrot_id : ∀ i : Fin C.length, C[i.val].rotate (jOf i + 1) = C[i.val] := by
    intro i
    have hpos : 0 < C[i.val].length :=
      List.length_pos_iff.mpr (hC.isCover.nonempty_cycles _ (List.getElem_mem i.isLt))
    have hadd : jOf i + 1 = C[i.val].length := Nat.sub_add_cancel hpos
    rw [hadd, List.rotate_length]
  have hx_ne : ∀ i : Fin C.length, xOf i ≠ [] := by
    intro i
    dsimp [xOf]
    cases hci : C[i.val] with
    | nil => exact absurd hci (hC.isCover.nonempty_cycles _ (List.getElem_mem i.isLt))
    | cons a as =>
      have hp : a <+: cycleMerge (a :: as) := by
        rw [cycleMerge_eq]; exact head_isPrefix_mergeList a as
      intro h0; rw [h0] at hp
      exact hS.ne_nil_of_mem_rcSet
        (hC.isCover.mem_rcSet_of_mem_cycle (List.getElem_mem i.isLt)
          (by rw [hci]; exact List.mem_cons_self))
        (List.prefix_nil.mp hp)
  have hx_sub : ∀ i : Fin C.length, xOf i <:+: cycleClosedMerge (C[i.val].rotate (jOf i)) := by
    intro i
    have hne : C[i.val].rotate (jOf i) ≠ [] := by
      simpa using hC.isCover.nonempty_cycles _ (List.getElem_mem i.isLt)
    cases hrot : C[i.val].rotate (jOf i) with
    | nil => exact absurd hrot hne
    | cons a as =>
      have hdecomp := cycleClosedMerge_eq_pref_append_cycleMerge_rotate_one a as
      have hrot1 : (a :: as).rotate 1 = C[i.val] := by
        rw [← hrot, List.rotate_rotate, hrot_id i]
      have hsuf : cycleMerge ((a :: as).rotate 1) <:+ cycleClosedMerge (a :: as) :=
        ⟨pref a (((a :: as).rotate 1).head (by simp)), hdecomp.symm⟩
      rw [hrot1] at hsuf
      exact hsuf.isInfix
  have hval := isValidInstance_criticalSet hcomp hS hC xOf jOf hx_ne
    (fun i ↦ by rw [hrot_id i])
    hx_sub
    (fun i ↦ by rw [hrot_id i]; exact stringsEquiv_refl _)
  have himg : (C.map cycleMerge).toFinset = Finset.univ.image xOf := by
    ext t
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨C[i.val], List.getElem_mem i.isLt, rfl⟩
  have hinj : Function.Injective xOf := by
    intro i j hij
    by_contra hne
    exact (hval.1 i j hne).1 (hij ▸ stringsEquiv_refl (xOf i))
  refine ⟨himg ▸ hval.2, ?_, ?_⟩
  · rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rw [totalLen_eq, himg, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    have hsum_fin : ∀ (L : List (List (List α))) (f : List (List α) → ℕ),
        (∑ i : Fin L.length, f L[i.val]) = (L.map f).sum := by
      intro L f
      induction L with
      | nil => simp
      | cons hd tl ih =>
        have h := Fin.sum_univ_succ (fun i : Fin (tl.length + 1) ↦ f (hd :: tl)[i.val])
        simpa [ih] using h
    exact hsum_fin C (fun c ↦ (cycleMerge c).length)

/-- Every string in `S` has itself or its reverse complement as a substring of some string in `T`
produced by `MGREEDY-RC`, so any SCS-RC superstring of `T` is a valid SCS-RC superstring of `S`. -/
theorem isSuperstringRC_of_superstring_T {comp : α → α} (hcomp : Function.Involutive comp)
    {S T : Finset (List α)} (hS : IsValidInstance comp S)
    {C : List (List (List α))} (hC : IsCycleCover comp S C)
    (hT : T = (C.map cycleMerge).toFinset)
    {w : List α} (hw : IsSuperstringRC comp T w) :
    IsSuperstringRC comp S w := by
  rw [isSuperstringRC_iff] at hw ⊢
  intro s hs
  rcases hC.oriented.mem_or_rc_mem hcomp hS hs with hmem | hmem
  · rw [List.mem_flatten] at hmem
    obtain ⟨c, hcC, hsc⟩ := hmem
    have hcm_T : cycleMerge c ∈ T := by rw [hT, List.mem_toFinset]; exact List.mem_map_of_mem hcC
    have hs_cm : s <:+: cycleMerge c := by rw [cycleMerge_eq]; exact mem_isInfix_mergeList hsc
    rcases hw (cycleMerge c) hcm_T with h1 | h2
    · exact Or.inl (hs_cm.trans h1)
    · exact Or.inr (((rc_isInfix_iff hcomp).mpr hs_cm).trans h2)
  · rw [List.mem_flatten] at hmem
    obtain ⟨c, hcC, hsc⟩ := hmem
    have hcm_T : cycleMerge c ∈ T := by rw [hT, List.mem_toFinset]; exact List.mem_map_of_mem hcC
    have hs_cm : rc comp s <:+: cycleMerge c := by
      rw [cycleMerge_eq]; exact mem_isInfix_mergeList hsc
    rcases hw (cycleMerge c) hcm_T with h1 | h2
    · exact Or.inr (hs_cm.trans h1)
    · have h3 := ((rc_isInfix_iff hcomp).mpr hs_cm).trans h2
      rw [rc_rc hcomp] at h3
      exact Or.inl h3

omit [DecidableEq α] in
/-- Concatenating all elements of `T` (without duplication) produces a valid SCS-RC superstring of
`T` of length `totalLen T`. -/
theorem concat_toList_spec (comp : α → α) (T : Finset (List α)) :
    IsSuperstringRC comp T T.toList.flatten ∧ T.toList.flatten.length = totalLen T := by
  classical
  rw [isSuperstringRC_iff]
  refine ⟨fun s hs ↦ Or.inl ?_, ?_⟩
  · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (Finset.mem_toList.mpr hs)
    refine ⟨l₁.flatten, l₂.flatten, ?_⟩
    rw [hl, List.flatten_append, List.flatten_cons, List.append_assoc]
  · have hsum : ∀ (l : List (List α)), l.Nodup →
        (l.map List.length).sum = ∑ s ∈ l.toFinset, s.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.nodup_cons] at hl
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (by simpa using hl.1), ih hl.2]
    have htf : T.toList.toFinset = T := by ext x; simp
    rw [List.length_flatten, totalLen_eq, hsum T.toList (Finset.nodup_toList T), htf]

/-- Concrete `MGREEDY-RC` set construction (Algorithm 1 loop, `main.tex` lines 233–249), choosing a
maximum-overlap pair at each step by well-founded recursion on `S.card`. -/
noncomputable def mgreedyRCSet (comp : α → α) (S : Finset (List α)) : Finset (List α) :=
  if hne : (mgreedyPairs comp S).Nonempty then
    let p := Classical.choose (Finset.exists_max_image (mgreedyPairs comp S)
      (fun q ↦ ov q.1 q.2) hne)
    if p.1 = p.2 then
      if _ : (S \ rcClass comp p.1).card < S.card then
        insert p.1 (mgreedyRCSet comp (S \ rcClass comp p.1))
      else ∅
    else
      let S' := insert (mergePair p.1 p.2) ((S \ rcClass comp p.1) \ rcClass comp p.2)
      if _ : S'.card < S.card then
        mgreedyRCSet comp S'
      else ∅
  else ∅
termination_by S.card
decreasing_by all_goals assumption

/-- Concrete `MGREEDY-RC` algorithm (Algorithm 1, `main.tex` lines 226–251), returning the
concatenation of `T = mgreedyRCSet comp S`. -/
noncomputable def mgreedyRC (comp : α → α) (S : Finset (List α)) : List α :=
  (mgreedyRCSet comp S).toList.flatten

theorem mgreedyRC_eq (comp : α → α) (S : Finset (List α)) :
    mgreedyRC comp S = (mgreedyRCSet comp S).toList.flatten := by
  unfold mgreedyRC; rfl

/-- Concrete `mgreedyRCSet` satisfies the relational `IsMGreedyRun` specification on every valid
instance `S`. -/
theorem isMGreedyRun_mgreedyRCSet {comp : α → α} (hcomp : Function.Involutive comp) :
    ∀ (S : Finset (List α)), IsValidInstance comp S →
      IsMGreedyRun comp S (mgreedyRCSet comp S) := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro hS
    rw [mgreedyRCSet.eq_def]
    by_cases hne : (mgreedyPairs comp S).Nonempty
    · simp only [hne, ↓reduceDIte]
      set hspec := Finset.exists_max_image (mgreedyPairs comp S) (fun q ↦ ov q.1 q.2) hne
      set p := Classical.choose hspec
      have hp_mem : p ∈ mgreedyPairs comp S := (Classical.choose_spec hspec).1
      have hp_max : ∀ q ∈ mgreedyPairs comp S, ov q.1 q.2 ≤ ov p.1 p.2 :=
        (Classical.choose_spec hspec).2
      by_cases heq : p.1 = p.2
      · simp only [heq, ↓reduceIte]
        have hx_mem : p.2 ∈ rcSet comp S := (mem_mgreedyPairs_iff.mp hp_mem).2.1
        have hsub := isValidInstance_sdiff_rcClass hcomp hS hx_mem
        have hlt : (S \ rcClass comp p.2).card < S.card := by omega
        simp only [hlt, ↓reduceDIte]
        have hp_mem' : (p.2, p.2) ∈ mgreedyPairs comp S := by
          have : p = (p.2, p.2) := Prod.ext heq rfl
          rwa [← this]
        have hp_max' : ∀ q ∈ mgreedyPairs comp S, ov q.1 q.2 ≤ ov p.2 p.2 := by
          intro q hq; have := hp_max q hq; rwa [heq] at this
        exact IsMGreedyRun.close hp_mem' hp_max'
          (ih (S \ rcClass comp p.2).card (by omega) _ rfl hsub.1)
      · simp only [heq, ↓reduceIte]
        have hx_mem : p.1 ∈ rcSet comp S := (mem_mgreedyPairs_iff.mp hp_mem).1
        have hy_mem : p.2 ∈ rcSet comp S := (mem_mgreedyPairs_iff.mp hp_mem).2.1
        have hrc_ne : rc comp p.1 ≠ p.2 := by
          rcases (mem_mgreedyPairs_iff.mp hp_mem).2.2 with h | ⟨_, h⟩
          · exact absurd h heq
          · exact h
        have hmax_m : ∀ w ∈ rcSet comp S, w ∉ rcClass comp p.1 → w ∉ rcClass comp p.2 →
            ov p.1 w ≤ ov p.1 p.2 ∧ ov (rc comp p.2) w ≤ ov p.1 p.2 := by
          intro w hw hwx hwy
          have hx_w : (p.1, w) ∈ mgreedyPairs comp S := by
            rw [mem_mgreedyPairs_iff]
            exact ⟨hx_mem, hw, Or.inr ⟨fun h ↦ hwx (mem_rcClass_iff.mpr (Or.inl h.symm)),
              fun h ↦ hwx (mem_rcClass_iff.mpr (Or.inr h.symm))⟩⟩
          have hry_w : (rc comp p.2, w) ∈ mgreedyPairs comp S := by
            rw [mem_mgreedyPairs_iff]
            refine ⟨(rc_mem_rcSet_iff hcomp).mpr hy_mem, hw, Or.inr ⟨fun h ↦
              hwy (mem_rcClass_iff.mpr (Or.inr h.symm)), fun h ↦ by
                dsimp only at h
                exact hwy (mem_rcClass_iff.mpr (Or.inl (by rw [← h, rc_rc hcomp])))⟩⟩
          exact ⟨hp_max _ hx_w, hp_max _ hry_w⟩
        have hM := isValidInstance_merge hcomp hS hx_mem hy_mem heq hrc_ne hmax_m
        set S' := insert (mergePair p.1 p.2) ((S \ rcClass comp p.1) \ rcClass comp p.2)
        have hlt : S'.card < S.card := by omega
        simp only [hlt, ↓reduceDIte]
        exact IsMGreedyRun.merge hp_mem heq hp_max (ih S'.card (by omega) S' rfl hM.1)
    · simp only [hne, ↓reduceDIte]
      have hS_empty : S = ∅ := by
        by_contra hne_S
        obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hne_S
        exact hne ⟨(s, s), mem_mgreedyPairs_iff.mpr
          ⟨mem_rcSet_of_mem hs, mem_rcSet_of_mem hs, Or.inl rfl⟩⟩
      subst hS_empty
      exact IsMGreedyRun.empty

end

end Papers.arxiv_2601_15814
