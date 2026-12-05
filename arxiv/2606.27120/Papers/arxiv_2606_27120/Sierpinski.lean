module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Jakovac, Sandi Klavžar, Mirjana
   Mikalački, Andrej Taranenko, "Maker-Breaker Sabotage Game", arXiv:2606.27120,
   https://arxiv.org/abs/2606.27120. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27120.SierpinskiLoop

/-!
# Exact Sabotage Number of Classical Sierpiński Graphs $S_p^k$

Formalization of Theorem `\label{thm:sierpinski}` from Subsection 5.2
of Jakovac, Klavžar, Mikalački, and Taranenko, *Maker-Breaker Sabotage Game* (`arXiv:2606.27120`),
under standard Lean axioms:

* **Dimension `k = 2`, `p ≥ 4`**: `sabotageNumber_sierpinskiGraph_two_ge_four` proving
  $\mathrm{sab}(S_p^2) = p$ via active-link draining (upper bound) and the clique-exit loop
  (lower bound), together with `sabotageNumber_sierpinskiGraph_four_two_ne_five` showing
  $\mathrm{sab}(S_4^2) \ne 5$.
* **Higher dimension (`k ≥ 3`, `p ≥ 4`)**: `sabotageNumber_sierpinskiGraph_ge_three_ge_four`
  proving $\mathrm{sab}(S_p^k) = p + 1$ (also witnessing upper-bound sharpness in Proposition
  `\label{prp:generalized-sierpinski-bounds}`).
* **Combined sharp formula**:
  `sabotageNumber_sierpinskiGraph_completeGraph`.

## Source correspondence

* `\label{thm:sierpinski}`: `sabotageNumber_sierpinskiGraph_completeGraph`,
  `sabotageNumber_sierpinskiGraph_three`, `sabotageNumber_sierpinskiGraph_two_ge_four`,
  `sabotageNumber_sierpinskiGraph_ge_three_ge_four`,
  `sabotageNumber_sierpinskiGraph_three_three_ne_four`,
  `sabotageNumber_sierpinskiGraph_four_two_ne_five`.

## Formalization Notes

* In Theorem `\label{thm:sierpinski}` (`arXiv:2606.27120`, Subsection 5.2), the display asserts
  $\mathrm{sab}(S_p^k) = p + 1$ for $(k = 2, p \ge 4)$ and $(k \ge 3, p \ge 3)$. In fact,
  $\mathrm{sab}(S_3^k) = 3$ for all $k \ge 2$ (`sabotageNumber_sierpinskiGraph_three`,
  counterexample `sabotageNumber_sierpinskiGraph_three_three_ne_four`) and
  $\mathrm{sab}(S_p^2) = p$ for all $p \ge 4$ (`sabotageNumber_sierpinskiGraph_two_ge_four`,
  counterexample `sabotageNumber_sierpinskiGraph_four_two_ne_five`). Consequently, the
  upper-bound sharpness in Proposition `\label{prp:generalized-sierpinski-bounds}` holds for
  $S_p^k$ with $k \ge 3$ and $p \ge 4$ (`sabotageNumber_sierpinskiGraph_ge_three_ge_four`).
-/

public section

namespace Papers.arxiv_2606_27120

open SimpleGraph

section SierpinskiCompleteGraph

/-! #### Case $k = 2, p \ge 4$: $\mathrm{sab}(S_p^2) = p$ -/

private lemma sabotageBlockerVal_closed_protect_vertex {W : Type*} [Fintype W] [DecidableEq W]
    {C : Finset W} {z : W} (hzC : z ∈ C) :
    ∀ n : ℕ, ∀ (v : W) (vis : Finset W) (rem : Finset (Sym2 W)),
      rem.card ≤ n →
      v ∈ C →
      z ∉ vis →
      (∀ x ∈ C, ∀ y ∉ C, s(x, y) ∉ rem) →
      sabotageBlockerVal v vis rem ≤ (vis \ C).card + (C.card - 1)
  | 0, v, vis, rem, hcard, _, hz_vis, _ => by
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard), sabotageBlockerVal_empty,
        ← Finset.card_sdiff_add_card_inter vis C]
      have hsub : vis ∩ C ⊆ C.erase z := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxz ↦ hz_vis (hxz ▸ (Finset.mem_inter.mp hx).1),
          (Finset.mem_inter.mp hx).2⟩
      exact Nat.add_le_add_left ((Finset.card_le_card hsub).trans_eq
        (Finset.card_erase_of_mem hzC)) _
  | n + 1, v, vis, rem, hcard, hvC, hz_vis, hclosed => by
      have hbase : vis.card ≤ (vis \ C).card + (C.card - 1) := by
        rw [← Finset.card_sdiff_add_card_inter vis C]
        have hsub : vis ∩ C ⊆ C.erase z := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun hxz ↦ hz_vis (hxz ▸ (Finset.mem_inter.mp hx).1),
            (Finset.mem_inter.mp hx).2⟩
        exact Nat.add_le_add_left ((Finset.card_le_card hsub).trans_eq
          (Finset.card_erase_of_mem hzC)) _
      rcases rem.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
      · simpa using hbase
      · rw [sabotageBlockerVal_le_iff ⟨e₀, he₀⟩]
        let e := if s(v, z) ∈ rem then s(v, z) else e₀
        have he : e ∈ rem := by dsimp [e]; split_ifs with h <;> assumption
        refine ⟨e, he, sabotageRunnerVal_le_iff.mpr ⟨hbase, fun w _ hw_mem ↦ ?_⟩⟩
        have hwC : w ∈ C := by
          by_contra hwC
          exact hclosed v hvC w hwC (Finset.mem_of_mem_erase hw_mem)
        have hwz : w ≠ z := by
          rintro rfl; dsimp [e] at hw_mem; split_ifs at hw_mem with hvz
          · exact (Finset.mem_erase.mp hw_mem).1 rfl
          · exact hvz (Finset.mem_of_mem_erase hw_mem)
        have hlt : ((rem.erase e).erase s(v, w)).card ≤ n := by
          have := Finset.card_erase_lt_of_mem he
          have := Finset.card_erase_le (s := rem.erase e) (a := s(v, w)); omega
        have hih := sabotageBlockerVal_closed_protect_vertex hzC n w (insert w vis) _ hlt hwC
          (by simp [hwz.symm, hz_vis])
          fun x hx y hy hm ↦ hclosed x hx y hy
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
        rwa [Finset.insert_sdiff_of_mem vis hwC] at hih

/-- Active-link draining bound for a copy `C` in $S_p^2$: Blocker deletes one linking edge per
turn (prioritizing `v`'s own linking edge) while preserving `(vis ∩ C).card + L.card ≤ p - 1`,
where `L` is the set of vertices of `C` still incident to a linking edge. Once `L = ∅`,
`(vis ∩ C).card ≤ p - 1` leaves an unvisited vertex `z ∈ C \ vis` that Blocker protects forever. -/
private lemma sierpinski_k2_drain_links {p : ℕ} (hp : 1 ≤ p) {C : Finset (Fin 2 → Fin p)}
    (hC_eq : ∃ s, C = sierpinskiCopyFinset (Fin p) 1 s) (hC_card : C.card = p) :
    ∀ n : ℕ, ∀ (v : Fin 2 → Fin p) (vis : Finset (Fin 2 → Fin p))
      (rem : Finset (Sym2 (Fin 2 → Fin p))),
      rem.card ≤ n →
      rem ⊆ ((completeGraph (Fin p)).sierpinskiGraph 2).edgeFinset →
      v ∈ C →
      (vis \ C).card ≤ 1 →
      (vis ∩ C).card + (C.filter fun x ↦ ∃ y ∉ C, s(x, y) ∈ rem).card ≤ p - 1 →
      sabotageBlockerVal v vis rem ≤ p
  | 0, v, vis, rem, hcard, _, _, hsdiff, hpot => by
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard), sabotageBlockerVal_empty,
        ← Finset.card_sdiff_add_card_inter vis C]
      omega
  | n + 1, v, vis, rem, hcard, hrem, hvC, hsdiff, hpot => by
      classical
      let L := C.filter fun x ↦ ∃ y ∉ C, s(x, y) ∈ rem
      have hpot' : (vis ∩ C).card + L.card ≤ p - 1 := hpot
      rcases L.eq_empty_or_nonempty with hL_empty | hL_ne
      · have hclosed : ∀ x ∈ C, ∀ y ∉ C, s(x, y) ∉ rem := fun x hx y hy hm ↦
          Finset.notMem_empty x (hL_empty ▸ Finset.mem_filter.mpr ⟨hx, y, hy, hm⟩)
        have hlt_card : (vis ∩ C).card < C.card := by omega
        obtain ⟨z, hzC, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
        have hz_vis : z ∉ vis := fun hzv ↦ hz_not (Finset.mem_inter.mpr ⟨hzv, hzC⟩)
        exact (sabotageBlockerVal_closed_protect_vertex hzC rem.card v vis rem le_rfl hvC hz_vis
          hclosed).trans (by omega)
      · obtain ⟨s, rfl⟩ := hC_eq
        have hsame_of_mem : ∀ x ∈ sierpinskiCopyFinset (Fin p) 1 s, ∀ z,
            z ∈ sierpinskiCopyFinset (Fin p) 1 s ↔ sameSierpinskiCopy 1 x z := fun x hx z ↦ by
          rw [sierpinskiCopyFinset_eq_of_mem hx, mem_sierpinskiCopyFinset_init_iff]
        have hex_t : ∃ t ∈ L, (v ∈ L → t = v) := by
          by_cases hvL : v ∈ L
          · exact ⟨v, hvL, fun _ ↦ rfl⟩
          · obtain ⟨t, ht⟩ := hL_ne
            exact ⟨t, ht, fun h ↦ absurd h hvL⟩
        obtain ⟨t, htL, ht_pref⟩ := hex_t
        obtain ⟨htC, y, hyC, hty_mem⟩ := Finset.mem_filter.mp htL
        have hv_no_link_after : ∀ z ∉ sierpinskiCopyFinset (Fin p) 1 s,
            s(v, z) ∉ rem.erase s(t, y) := by
          intro z hzC hmem
          have hvL : v ∈ L := Finset.mem_filter.mpr ⟨hvC, z, hzC, Finset.mem_of_mem_erase hmem⟩
          have htv : t = v := ht_pref hvL
          subst htv
          have hadj_vy : ((completeGraph (Fin p)).sierpinskiGraph 2).Adj t y :=
            ((completeGraph (Fin p)).sierpinskiGraph 2).mem_edgeSet.mp
              (mem_edgeFinset.mp (hrem hty_mem))
          have hadj_vz : ((completeGraph (Fin p)).sierpinskiGraph 2).Adj t z :=
            ((completeGraph (Fin p)).sierpinskiGraph 2).mem_edgeSet.mp
              (mem_edgeFinset.mp (hrem (Finset.mem_of_mem_erase hmem)))
          have hzy := sierpinski_linking_unique hadj_vz
            ((hsame_of_mem t htC z).not.mp hzC) hadj_vy ((hsame_of_mem t htC y).not.mp hyC)
          exact (Finset.mem_erase.mp hmem).1 (congrArg (fun u ↦ s(t, u)) hzy)
        have ht_not_L_after : ∀ z ∉ sierpinskiCopyFinset (Fin p) 1 s,
            s(t, z) ∉ rem.erase s(t, y) := by
          intro z hzC hmem
          have hadj_ty : ((completeGraph (Fin p)).sierpinskiGraph 2).Adj t y :=
            ((completeGraph (Fin p)).sierpinskiGraph 2).mem_edgeSet.mp
              (mem_edgeFinset.mp (hrem hty_mem))
          have hadj_tz : ((completeGraph (Fin p)).sierpinskiGraph 2).Adj t z :=
            ((completeGraph (Fin p)).sierpinskiGraph 2).mem_edgeSet.mp
              (mem_edgeFinset.mp (hrem (Finset.mem_of_mem_erase hmem)))
          have hzy := sierpinski_linking_unique hadj_tz
            ((hsame_of_mem t htC z).not.mp hzC) hadj_ty ((hsame_of_mem t htC y).not.mp hyC)
          exact (Finset.mem_erase.mp hmem).1 (congrArg (fun u ↦ s(t, u)) hzy)
        have hvis_le : vis.card ≤ p := by
          rw [← Finset.card_sdiff_add_card_inter vis (sierpinskiCopyFinset (Fin p) 1 s)]; omega
        rw [sabotageBlockerVal_le_iff ⟨_, hty_mem⟩]
        refine ⟨s(t, y), hty_mem, sabotageRunnerVal_le_iff.mpr ⟨hvis_le, fun w _ hw_mem ↦ ?_⟩⟩
        have hwC : w ∈ sierpinskiCopyFinset (Fin p) 1 s := by
          by_contra hwC
          exact hv_no_link_after w hwC hw_mem
        have hlt : ((rem.erase s(t, y)).erase s(v, w)).card ≤ n := by
          have := Finset.card_erase_lt_of_mem hty_mem
          have := Finset.card_erase_le (s := rem.erase s(t, y)) (a := s(v, w)); omega
        have hsub' : (rem.erase s(t, y)).erase s(v, w) ⊆
            ((completeGraph (Fin p)).sierpinskiGraph 2).edgeFinset :=
          (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hrem)
        have hsdiff' : (insert w vis \ sierpinskiCopyFinset (Fin p) 1 s).card ≤ 1 := by
          rwa [Finset.insert_sdiff_of_mem vis hwC]
        have hL'_sub : ((sierpinskiCopyFinset (Fin p) 1 s).filter fun x ↦
            ∃ y_1 ∉ sierpinskiCopyFinset (Fin p) 1 s,
              s(x, y_1) ∈ (rem.erase s(t, y)).erase s(v, w)) ⊆ L.erase t := by
          intro x hx
          obtain ⟨hxC, z, hzC, hxz⟩ := Finset.mem_filter.mp hx
          have hxz₁ := Finset.mem_of_mem_erase hxz
          exact Finset.mem_erase.mpr ⟨fun hxt ↦ ht_not_L_after z hzC (hxt ▸ hxz₁),
            Finset.mem_filter.mpr ⟨hxC, z, hzC, Finset.mem_of_mem_erase hxz₁⟩⟩
        have hL'_card : ((sierpinskiCopyFinset (Fin p) 1 s).filter fun x ↦
            ∃ y_1 ∉ sierpinskiCopyFinset (Fin p) 1 s,
              s(x, y_1) ∈ (rem.erase s(t, y)).erase s(v, w)).card ≤ L.card - 1 :=
          (Finset.card_le_card hL'_sub).trans_eq (Finset.card_erase_of_mem htL)
        have hinter_card : (insert w vis ∩ sierpinskiCopyFinset (Fin p) 1 s).card ≤
            (vis ∩ sierpinskiCopyFinset (Fin p) 1 s).card + 1 := by
          rw [Finset.insert_inter_of_mem hwC]
          exact Finset.card_insert_le _ _
        have hL_pos : 1 ≤ L.card := Finset.card_pos.mpr hL_ne
        have hpot_next : (insert w vis ∩ sierpinskiCopyFinset (Fin p) 1 s).card +
            ((sierpinskiCopyFinset (Fin p) 1 s).filter fun x ↦
              ∃ y_1 ∉ sierpinskiCopyFinset (Fin p) 1 s,
                s(x, y_1) ∈ (rem.erase s(t, y)).erase s(v, w)).card ≤ p - 1 := by omega
        exact sierpinski_k2_drain_links hp ⟨s, rfl⟩ hC_card n w (insert w vis) _ hlt hsub' hwC
          hsdiff' hpot_next

private lemma sabotageNumber_sierpinskiGraph_two_ge_four_le {p : ℕ} (hp : 4 ≤ p) :
    sabotageNumber ((completeGraph (Fin p)).sierpinskiGraph 2) ≤ p := by
  classical
  have hfin2_lt : ∀ q : Fin 2, q < Fin.last 1 → q = 0 := fun q hq ↦
    Fin.ext (by
      have h1 : q.1 < 1 := Fin.lt_def.mp hq
      change q.1 = 0; omega)
  have hne : ((completeGraph (Fin p)).sierpinskiGraph 2).edgeSet.Nonempty := by
    let u : Fin 2 → Fin p := ![⟨0, by omega⟩, ⟨0, by omega⟩]
    let v : Fin 2 → Fin p := ![⟨0, by omega⟩, ⟨1, by omega⟩]
    have hadj : ((completeGraph (Fin p)).sierpinskiGraph 2).Adj u v :=
      (sierpinskiGraph_succ_adj_of_sameCopy ((sameSierpinskiCopy_def _ _ _).mpr fun q hq ↦ by
        have hq0 := hfin2_lt q hq; subst hq0; rfl)).mpr (by simp [u, v, Fin.ext_iff])
    exact ⟨s(u, v), ((completeGraph (Fin p)).sierpinskiGraph 2).mem_edgeSet.mpr hadj⟩
  rw [sabotageNumber_le_iff_of_edgeSet_nonempty hne]
  intro u v huv
  by_cases hsame : sameSierpinskiCopy 1 u v
  · let C := sierpinskiCopyFinset (Fin p) 1 (Fin.init v)
    have hsdiff : ({u, v} \ C).card = 0 := Finset.card_eq_zero.mpr
      (Finset.sdiff_eq_empty_iff_subset.mpr fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with hxu | hxv
        · exact hxu ▸ mem_sierpinskiCopyFinset_init_iff.mpr hsame.symm
        · rw [Finset.mem_singleton.mp hxv]; exact mem_sierpinskiCopyFinset_self v)
    exact (sabotageBlockerVal_sierpinski_copy_trap (Finset.erase_subset _ _)).trans
      (by rw [hsdiff]; simp)
  · let C := sierpinskiCopyFinset (Fin p) 1 (Fin.init v)
    have hC_card : C.card = p := by rw [card_sierpinskiCopyFinset, Fintype.card_fin]
    have hvC : v ∈ C := mem_sierpinskiCopyFinset_self v
    have hu_notC : u ∉ C := fun huC ↦ hsame ((mem_sierpinskiCopyFinset_init_iff.mp huC).symm)
    let j := v 0
    let vj : Fin 2 → Fin p := ![j, j]
    have hvjC : vj ∈ C := mem_sierpinskiCopyFinset.mpr fun q ↦ by
      fin_cases q; simp [vj, j, Fin.init]
    have hvj_ne_v : vj ≠ v := fun h ↦ by
      have hij : u 0 ≠ v 0 := fun h0 ↦ hsame ((sameSierpinskiCopy_def _ _ _).mpr fun q hq ↦ by
        have hq0 := hfin2_lt q hq; subst hq0; exact h0)
      have hv1 : v 1 = u 0 := congrFun ((sierpinskiGraph_succ_adj_of_head_ne hij).mp huv).2.2 0
      have hvj1 : vj 1 = v 1 := congrFun h 1
      simp only [vj, Matrix.cons_val_one, Matrix.cons_val_zero, j] at hvj1
      exact hij (hv1.symm.trans hvj1.symm)
    have hvj_no_link : ∀ y, ((completeGraph (Fin p)).sierpinskiGraph 2).Adj vj y → y ∈ C := by
      intro y hadj_vjy
      by_contra hyC
      have hsame_vj : ∀ z, z ∈ C ↔ sameSierpinskiCopy 1 vj z := fun z ↦ by
        rw [show C = sierpinskiCopyFinset (Fin p) 1 (Fin.init vj) from
            sierpinskiCopyFinset_eq_of_mem hvjC, mem_sierpinskiCopyFinset_init_iff]
      obtain ⟨q, hq, hq_ne, _, _, _⟩ :=
        sierpinski_linking_spec hadj_vjy ((hsame_vj y).not.mp hyC)
      rw [hfin2_lt q hq] at hq_ne
      simp [vj] at hq_ne
    have hv_no_link : ∀ y ∉ C,
        s(v, y) ∉ ((completeGraph (Fin p)).sierpinskiGraph 2).edgeFinset.erase s(u, v) := by
      intro y hyC hmem
      have hadj_vy : ((completeGraph (Fin p)).sierpinskiGraph 2).Adj v y :=
        ((completeGraph (Fin p)).sierpinskiGraph 2).mem_edgeSet.mp
          (mem_edgeFinset.mp (Finset.mem_of_mem_erase hmem))
      have hyu := sierpinski_linking_unique hadj_vy
        (mem_sierpinskiCopyFinset_init_iff.not.mp hyC) huv.symm fun h ↦ hsame h.symm
      exact (Finset.mem_erase.mp hmem).1 (by rw [hyu, Sym2.eq_swap])
    have hinter_card : ({u, v} ∩ C).card = 1 := by
      have heq : ({u, v} : Finset (Fin 2 → Fin p)) ∩ C = {v} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hxC⟩ ↦ hx.elim (fun h ↦ absurd (h ▸ hxC) hu_notC) id,
          fun h ↦ ⟨Or.inr h, h ▸ hvC⟩⟩
      rw [heq, Finset.card_singleton]
    have hsdiff_card : ({u, v} \ C).card ≤ 1 := by
      have hsub : ({u, v} : Finset (Fin 2 → Fin p)) \ C ⊆ {u} := by
        intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hx).1 with hxu | hxv
        · exact Finset.mem_singleton.mpr hxu
        · exact absurd (Finset.mem_singleton.mp hxv ▸ hvC) (Finset.mem_sdiff.mp hx).2
      exact (Finset.card_le_card hsub).trans (by simp)
    have hL_sub : (C.filter fun x ↦ ∃ y ∉ C,
        s(x, y) ∈ ((completeGraph (Fin p)).sierpinskiGraph 2).edgeFinset.erase s(u, v)) ⊆
        (C.erase v).erase vj := by
      intro x hx
      obtain ⟨hxC, y, hyC, hxy⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_erase.mpr ⟨fun hxvj ↦ hyC (hvj_no_link y (hxvj ▸
        ((completeGraph (Fin p)).sierpinskiGraph 2).mem_edgeSet.mp
          (mem_edgeFinset.mp (Finset.mem_of_mem_erase hxy)))),
        Finset.mem_erase.mpr ⟨fun hxv ↦ hv_no_link y hyC (hxv ▸ hxy), hxC⟩⟩
    have hL_card : (C.filter fun x ↦ ∃ y ∉ C,
        s(x, y) ∈ ((completeGraph (Fin p)).sierpinskiGraph 2).edgeFinset.erase s(u, v)).card ≤
        p - 2 := by
      refine (Finset.card_le_card hL_sub).trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvj_ne_v, hvjC⟩),
        Finset.card_erase_of_mem hvC, hC_card]
      omega
    have hpot : ({u, v} ∩ C).card + (C.filter fun x ↦ ∃ y ∉ C,
        s(x, y) ∈ ((completeGraph (Fin p)).sierpinskiGraph 2).edgeFinset.erase s(u, v)).card ≤
        p - 1 := by omega
    exact sierpinski_k2_drain_links (by omega) ⟨Fin.init v, rfl⟩ hC_card _ v {u, v} _ le_rfl
      (Finset.erase_subset _ _) hvC hsdiff_card hpot

/-- Lower bound `p ≤ sabotageNumber ((completeGraph (Fin p)).sierpinskiGraph 2)` for `p ≥ 4`:
Runner enters `0K_p` via `10 → 01` and applies `sierpinski_clique_exit_runner_loop` on the
`(p - 1)`-clique `K₀ = 0K_p \ {00}` (handling the single `p = 4`, `e₁ = s(02, 03)` case directly
using the corner `00`). -/
private lemma sabotageNumber_sierpinskiGraph_two_ge_four_ge {p : ℕ} (hp : 4 ≤ p) :
    p ≤ sabotageNumber ((completeGraph (Fin p)).sierpinskiGraph 2) := by
  classical
  let v₀ : Fin 2 → Fin p := ![⟨1, by omega⟩, ⟨0, by omega⟩]
  let v₁ : Fin 2 → Fin p := ![⟨0, by omega⟩, ⟨1, by omega⟩]
  let v00 : Fin 2 → Fin p := ![⟨0, by omega⟩, ⟨0, by omega⟩]
  have hadj01 : ((completeGraph (Fin p)).sierpinskiGraph 2).Adj v₀ v₁ :=
    (sierpinskiGraph_succ_adj_of_head_ne
      (fun h ↦ by have := congrArg Fin.val h; dsimp [v₀, v₁] at this; omega)).mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [v₀, v₁] at this; omega,
        funext fun q ↦ by fin_cases q; rfl, funext fun q ↦ by fin_cases q; rfl⟩
  let C₀ := sierpinskiCopyFinset (Fin p) 1 (Fin.init v₁)
  have hC₀_card : C₀.card = p := by rw [card_sierpinskiCopyFinset, Fintype.card_fin]
  have hv₁C₀ : v₁ ∈ C₀ := mem_sierpinskiCopyFinset_self v₁
  have hv00C₀ : v00 ∈ C₀ := mem_sierpinskiCopyFinset.mpr fun q ↦ by fin_cases q; rfl
  have hv00_ne_v₁ : v00 ≠ v₁ := fun h ↦ by
    have := congrArg Fin.val (congrFun h 1); dsimp [v00, v₁] at this; omega
  have hv₀_notC₀ : v₀ ∉ C₀ := fun hm ↦ by
    have := congrArg Fin.val (mem_sierpinskiCopyFinset.mp hm 0); dsimp [v₀, v₁, Fin.init] at this
    omega
  let K := C₀.erase v00
  have hK_card : K.card = p - 1 := by rw [Finset.card_erase_of_mem hv00C₀, hC₀_card]
  have hv₁K : v₁ ∈ K := Finset.mem_erase.mpr ⟨hv00_ne_v₁.symm, hv₁C₀⟩
  have hv₀_notK : v₀ ∉ K := fun hm ↦ hv₀_notC₀ (Finset.mem_of_mem_erase hm)
  let y : (Fin 2 → Fin p) → (Fin 2 → Fin p) := fun x ↦ ![x 1, x 0]
  let C : (Fin 2 → Fin p) → Finset (Fin 2 → Fin p) :=
    fun x ↦ sierpinskiCopyFinset (Fin p) 1 (Fin.init (y x))
  have hx0_eq : ∀ x ∈ K, x 0 = ⟨0, by omega⟩ ∧ x 1 ≠ ⟨0, by omega⟩ := by
    intro x hxK
    obtain ⟨hx_ne00, hxC₀⟩ := Finset.mem_erase.mp hxK
    have hx0 : x 0 = ⟨0, by omega⟩ := by
      simpa [v₁, Fin.init] using mem_sierpinskiCopyFinset.mp hxC₀ 0
    refine ⟨hx0, fun hx1 ↦ hx_ne00 (funext fun q ↦ by fin_cases q <;> simp [v00, hx0, hx1])⟩
  have hlink_adj : ∀ x ∈ K, ((completeGraph (Fin p)).sierpinskiGraph 2).Adj x (y x) := by
    intro x hxK
    obtain ⟨hx0, hx1⟩ := hx0_eq x hxK
    refine (sierpinskiGraph_succ_adj_of_head_ne (by simp [y, hx0, hx1.symm])).mpr
      ⟨by simp [y, hx0, hx1.symm], funext fun q ↦ by fin_cases q; rfl,
        funext fun q ↦ by fin_cases q; rfl⟩
  have hC_card : ∀ x ∈ K, (C x).card = p := fun _ _ ↦ by
    rw [card_sierpinskiCopyFinset, Fintype.card_fin]
  have hyC : ∀ x ∈ K, y x ∈ C x := fun x _ ↦ mem_sierpinskiCopyFinset_self (y x)
  have hCK_disj : ∀ x ∈ K, Disjoint (C x) K := fun x hxK ↦
    Finset.disjoint_left.mpr fun z hzC hzK ↦ by
      have hz0 : z 0 = x 1 := by simpa [y, Fin.init] using mem_sierpinskiCopyFinset.mp hzC 0
      exact (hx0_eq x hxK).2 (hz0.symm.trans (hx0_eq z hzK).1)
  have hCC_disj : ∀ x₁ ∈ K, ∀ x₂ ∈ K, x₁ ≠ x₂ → Disjoint (C x₁) (C x₂) :=
    fun x₁ hx₁ x₂ hx₂ hne ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne (funext fun q ↦ by
      fin_cases q
      · exact (hx0_eq x₁ hx₁).1.trans (hx0_eq x₂ hx₂).1.symm
      · have h1 : z 0 = x₁ 1 := by simpa [y, Fin.init] using mem_sierpinskiCopyFinset.mp hz₁ 0
        have h2 : z 0 = x₂ 1 := by simpa [y, Fin.init] using mem_sierpinskiCopyFinset.mp hz₂ 0
        exact h1.symm.trans h2)
  have hv₀_in_Cv₁ : v₀ ∈ C v₁ := by
    have : y v₁ = v₀ := funext fun q ↦ by fin_cases q <;> rfl
    rw [← this]; exact hyC v₁ hv₁K
  refine le_trans ?_ (le_sabotageNumber_of_adj hadj01)
  have hv₁_adj_ne : ∃ w ∈ K.erase v₁, s(v₁, w) ∈
      ((completeGraph (Fin p)).sierpinskiGraph 2).edgeFinset.erase s(v₀, v₁) := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hv₁K, hK_card]; omega : 0 < (K.erase v₁).card)
    obtain ⟨hwv₁, hwK⟩ := Finset.mem_erase.mp hw
    refine ⟨w, hw, Finset.mem_erase.mpr ⟨fun h ↦ ?_, mem_edgeFinset.mpr
      (((completeGraph (Fin p)).sierpinskiGraph 2).mem_edgeSet.mpr
        (completeGraph_sierpinskiCopy_adj hv₁C₀ (Finset.mem_of_mem_erase hwK) hwv₁.symm))⟩⟩
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hv₀_notK (h1 ▸ hv₁K)
    · exact hv₀_notK (h2 ▸ hwK)
  obtain ⟨w₀, _, hw₀_mem⟩ := hv₁_adj_ne
  rw [le_sabotageBlockerVal_iff ⟨_, hw₀_mem⟩]
  intro e₁ _
  have hU_eq : K \ ({v₀, v₁} : Finset (Fin 2 → Fin p)) = K.erase v₁ := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    refine ⟨fun ⟨hxK, hnx⟩ ↦ ⟨fun h ↦ hnx (Or.inr h), hxK⟩,
      fun ⟨hxv₁, hxK⟩ ↦ ⟨hxK, fun h ↦ h.elim (fun h0 ↦ hv₀_notK (h0 ▸ hxK)) hxv₁⟩⟩
  have hU_card : (K \ ({v₀, v₁} : Finset (Fin 2 → Fin p))).card = p - 2 := by
    rw [hU_eq, Finset.card_erase_of_mem hv₁K, hK_card]; omega
  have hout_card : (({v₀, v₁} : Finset (Fin 2 → Fin p)) \ K).card = 1 := by
    have heq : ({v₀, v₁} : Finset (Fin 2 → Fin p)) \ K = {v₀} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hxK⟩ ↦ hx.elim id fun h ↦ absurd (h ▸ hv₁K) hxK,
        fun h ↦ ⟨Or.inl h, h ▸ hv₀_notK⟩⟩
    rw [heq, Finset.card_singleton]
  by_cases hspec : p = 4 ∧ ∃ a ∈ K.erase v₁, ∃ b ∈ K.erase v₁, a ≠ b ∧ e₁ = s(a, b)
  · obtain ⟨hp4, a, ha_er, b, hb_er, hab, rfl⟩ := hspec
    obtain ⟨hav₁, haK⟩ := Finset.mem_erase.mp ha_er
    obtain ⟨hbv₁, hbK⟩ := Finset.mem_erase.mp hb_er
    have haC₀ := Finset.mem_of_mem_erase haK
    have ha_ne00 : a ≠ v00 := (Finset.mem_erase.mp haK).1
    have hv₁a_mem : s(v₁, a) ∈
        (((completeGraph (Fin p)).sierpinskiGraph 2).edgeFinset.erase s(v₀, v₁)).erase s(a, b) := by
      refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_erase.mpr ⟨fun h ↦ ?_,
        mem_edgeFinset.mpr (((completeGraph (Fin p)).sierpinskiGraph 2).mem_edgeSet.mpr
          (completeGraph_sierpinskiCopy_adj hv₁C₀ haC₀ hav₁.symm))⟩⟩
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hav₁ h1.symm
        · exact hbv₁ h1.symm
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hv₀_notK (h1 ▸ hv₁K)
        · exact hv₀_notK (h2 ▸ haK)
    have ha00_mem : s(a, v00) ∈
        ((((completeGraph (Fin p)).sierpinskiGraph 2).edgeFinset.erase s(v₀, v₁)).erase
          s(a, b)).erase s(v₁, a) := by
      refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_erase.mpr ⟨fun h ↦ ?_,
        Finset.mem_erase.mpr ⟨fun h ↦ ?_, mem_edgeFinset.mpr
          (((completeGraph (Fin p)).sierpinskiGraph 2).mem_edgeSet.mpr
            (completeGraph_sierpinskiCopy_adj haC₀ hv00C₀ ha_ne00))⟩⟩⟩
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hav₁ h1
        · exact hv00_ne_v₁ h2
      · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact (Finset.mem_erase.mp hbK).1 h2.symm
        · exact ha_ne00 h2.symm
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hv₀_notC₀ (h1 ▸ haC₀)
        · exact hv₀_notC₀ (h2 ▸ hv00C₀)
    have hay_ne : a ≠ y a := fun h ↦ Finset.disjoint_left.mp (hCK_disj a haK) (hyC a haK) (h ▸ haK)
    have hay_mem : s(a, y a) ∈
        ((((completeGraph (Fin p)).sierpinskiGraph 2).edgeFinset.erase s(v₀, v₁)).erase
          s(a, b)).erase s(v₁, a) := by
      refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_erase.mpr ⟨fun h ↦ ?_,
        Finset.mem_erase.mpr ⟨fun h ↦ ?_, mem_edgeFinset.mpr
          (((completeGraph (Fin p)).sierpinskiGraph 2).mem_edgeSet.mpr (hlink_adj a haK))⟩⟩⟩
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hav₁ h1
        · exact Finset.disjoint_left.mp (hCK_disj a haK) (hyC a haK) (h2 ▸ hv₁K)
      · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Finset.disjoint_left.mp (hCK_disj a haK) (hyC a haK) (h2 ▸ hbK)
        · exact Finset.disjoint_left.mp (hCK_disj a haK) (hyC a haK) (h2.symm ▸ haK)
      · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hv₀_notK (h1 ▸ haK)
        · exact hav₁ h1
    refine le_trans ?_ (le_sabotageRunnerVal_of_mem hav₁ hv₁a_mem)
    rw [le_sabotageBlockerVal_iff ⟨_, ha00_mem⟩]
    intro e₂ _
    have hya_not_C₀ : y a ∉ C₀ := fun hm ↦ by
      have h0 := mem_sierpinskiCopyFinset.mp hm 0
      simp only [y, v₁, Fin.init] at h0
      exact (hx0_eq a haK).2 h0
    have hya_not_vis : y a ∉ insert a ({v₀, v₁} : Finset (Fin 2 → Fin p)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hay_ne.symm, fun h ↦ Finset.disjoint_left.mp (hCC_disj v₁ hv₁K a haK hav₁.symm)
        hv₀_in_Cv₁ (h ▸ hyC a haK), fun h ↦ hya_not_C₀ (h ▸ hv₁C₀)⟩
    have hv00_not_vis : v00 ∉ insert a ({v₀, v₁} : Finset (Fin 2 → Fin p)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ha_ne00.symm, fun h ↦ hv₀_notC₀ (h ▸ hv00C₀), hv00_ne_v₁⟩
    have ha_not_uv : a ∉ ({v₀, v₁} : Finset (Fin 2 → Fin p)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hv₀_notK (h ▸ haK), hav₁⟩
    have hne_edges : s(a, v00) ≠ s(a, y a) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hya_not_C₀ (h2 ▸ hv00C₀)
      · exact ha_ne00 h2.symm
    by_cases he₂ : e₂ = s(a, v00)
    · have hcard : (insert (y a) (insert a ({v₀, v₁} : Finset (Fin 2 → Fin p)))).card = p := by
        rw [Finset.card_insert_of_notMem hya_not_vis, Finset.card_insert_of_notMem ha_not_uv,
          Finset.card_pair hadj01.ne]; omega
      exact (hcard ▸ card_le_sabotageBlockerVal (y a) _ _).trans
        (le_sabotageRunnerVal_of_mem hay_ne.symm
          (Finset.mem_erase.mpr ⟨fun h ↦ hne_edges (he₂ ▸ h.symm), hay_mem⟩))
    · have hcard : (insert v00 (insert a ({v₀, v₁} : Finset (Fin 2 → Fin p)))).card = p := by
        rw [Finset.card_insert_of_notMem hv00_not_vis, Finset.card_insert_of_notMem ha_not_uv,
          Finset.card_pair hadj01.ne]; omega
      exact (hcard ▸ card_le_sabotageBlockerVal v00 _ _).trans
        (le_sabotageRunnerVal_of_mem ha_ne00.symm
          (Finset.mem_erase.mpr ⟨Ne.symm he₂, ha00_mem⟩))
  · push Not at hspec
    have hloop := sierpinski_clique_exit_runner_loop (m := p - 1) hp (by omega) hK_card
      hC_card hyC hCK_disj hCC_disj (p - 2) (by omega) v₁ {v₀, v₁}
      ((((completeGraph (Fin p)).sierpinskiGraph 2).edgeFinset.erase s(v₀, v₁)).erase e₁)
      {e₁} hv₁K (by simp) hU_card hout_card ?_ ?_ ?_ ?_ (by simp) ?_
    · exact (by omega : p ≤ (p - 1) + 1).trans hloop
    · intro u hu
      rw [hU_eq] at hu
      obtain ⟨huv₁, huK⟩ := Finset.mem_erase.mp hu
      refine Finset.disjoint_insert_left.mpr ⟨fun hv₀Cu ↦
        Finset.disjoint_left.mp (hCC_disj v₁ hv₁K u huK huv₁.symm) hv₀_in_Cv₁ hv₀Cu,
        Finset.disjoint_singleton_left.mpr fun hv₁Cu ↦
          Finset.disjoint_left.mp (hCK_disj u huK) hv₁Cu hv₁K⟩
    · intro x hx z hz hxz hnB _
      refine Finset.mem_erase.mpr ⟨fun h ↦ hnB (Finset.mem_singleton.mpr h),
        Finset.mem_erase.mpr ⟨fun h ↦ ?_, mem_edgeFinset.mpr
          (((completeGraph (Fin p)).sierpinskiGraph 2).mem_edgeSet.mpr
            (completeGraph_sierpinskiCopy_adj (Finset.mem_of_mem_erase hx)
              (Finset.mem_of_mem_erase hz) hxz))⟩⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hv₀_notK (h1 ▸ hx)
      · exact hv₀_notK (h2 ▸ hz)
    · intro u hu hnB
      rw [hU_eq] at hu
      obtain ⟨huv₁, huK⟩ := Finset.mem_erase.mp hu
      refine Finset.mem_erase.mpr ⟨fun h ↦ hnB (Finset.mem_singleton.mpr h),
        Finset.mem_erase.mpr ⟨fun h ↦ ?_, mem_edgeFinset.mpr
          (((completeGraph (Fin p)).sierpinskiGraph 2).mem_edgeSet.mpr (hlink_adj u huK))⟩⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hv₀_notK (h1 ▸ huK)
      · exact huv₁ h1
    · intro u hu a ha b hb hab hnB
      rw [hU_eq] at hu
      obtain ⟨_, huK⟩ := Finset.mem_erase.mp hu
      refine Finset.mem_erase.mpr ⟨fun h ↦ hnB (Finset.mem_singleton.mpr h),
        Finset.mem_erase.mpr ⟨fun h ↦ ?_, mem_edgeFinset.mpr
          (((completeGraph (Fin p)).sierpinskiGraph 2).mem_edgeSet.mpr
            (completeGraph_sierpinskiCopy_adj ha hb hab))⟩⟩
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Finset.disjoint_left.mp (hCK_disj u huK) hb (h2 ▸ hv₁K)
      · exact Finset.disjoint_left.mp (hCK_disj u huK) ha (h1 ▸ hv₁K)
    · intro hp2 a ha b hb hab hmem
      rw [hU_eq] at ha hb
      exact hspec (by omega) a ha b hb hab (Finset.mem_singleton.mp hmem).symm

/-- Exact sabotage number of `S_p^2` for all `p ≥ 4`:
`sabotageNumber ((completeGraph (Fin p)).sierpinskiGraph 2) = p`. -/
theorem sabotageNumber_sierpinskiGraph_two_ge_four {p : ℕ} (hp : 4 ≤ p) :
    sabotageNumber ((completeGraph (Fin p)).sierpinskiGraph 2) = p :=
  le_antisymm (sabotageNumber_sierpinskiGraph_two_ge_four_le hp)
    (sabotageNumber_sierpinskiGraph_two_ge_four_ge hp)

/-- Counterexample witness for the erratum to Theorem `\label{thm:sierpinski}`: on $S_4^2$,
`sabotageNumber ((completeGraph (Fin 4)).sierpinskiGraph 2) = 4 ≠ 4 + 1`. -/
theorem sabotageNumber_sierpinskiGraph_four_two_ne_five :
    sabotageNumber ((completeGraph (Fin 4)).sierpinskiGraph 2) ≠ 4 + 1 := by
  rw [sabotageNumber_sierpinskiGraph_two_ge_four (by omega)]
  omega

/-! #### Case $k \ge 3, p \ge 4$: $\mathrm{sab}(S_p^k) = p + 1$ -/

/-- Prefix `0^{r+1} 1` of the distinguished central copy $K = 0^{k-2} 1 K_p$ in $S_p^{r+3}$. -/
private def sierpinskiGe3S₀ (r p : ℕ) (hp : 4 ≤ p) : Fin (r + 2) → Fin p :=
  Fin.snoc (fun _ ↦ ⟨0, by omega⟩) ⟨1, by omega⟩

/-- Entry vertex `0^{r+2} 1` outside $K$ adjacent to `0^{r+1} 1 0 ∈ K`. -/
private def sierpinskiGe3V₀ (r p : ℕ) (hp : 4 ≤ p) : Fin (r + 3) → Fin p :=
  Fin.snoc (Fin.snoc (fun _ ↦ ⟨0, by omega⟩) ⟨0, by omega⟩) ⟨1, by omega⟩

/-- Entry vertex `0^{r+1} 1 0 ∈ K`. -/
private def sierpinskiGe3V₁ (r p : ℕ) (hp : 4 ≤ p) : Fin (r + 3) → Fin p :=
  Fin.snoc (sierpinskiGe3S₀ r p hp) ⟨0, by omega⟩

/-- Explicit linking neighbor `y(x)` for every vertex `x` of `K = 0^{r+1} 1 K_p` in $S_p^{r+3}$:
if `x(last) = a ≠ 1`, `y(x) = 0^{r+1} a 1`; if `x(last) = 1`, `y(x) = 0^r 1 0 0`. -/
private def sierpinskiGe3LinkNbr (r p : ℕ) (hp : 4 ≤ p) (x : Fin (r + 3) → Fin p) :
    Fin (r + 3) → Fin p :=
  let a := x (Fin.last (r + 2))
  if a = ⟨1, by omega⟩ then
    Fin.snoc (Fin.snoc (Fin.snoc (fun _ ↦ ⟨0, by omega⟩) ⟨1, by omega⟩) ⟨0, by omega⟩)
      ⟨0, by omega⟩
  else
    Fin.snoc (Fin.snoc (fun _ ↦ ⟨0, by omega⟩) a) ⟨1, by omega⟩

private lemma sierpinskiGe3_link_props {r p : ℕ} (hp : 4 ≤ p) :
    let K := sierpinskiCopyFinset (Fin p) (r + 2) (sierpinskiGe3S₀ r p hp)
    let y := sierpinskiGe3LinkNbr r p hp
    let C := fun x ↦ sierpinskiCopyFinset (Fin p) (r + 2) (Fin.init (y x))
    y (sierpinskiGe3V₁ r p hp) = sierpinskiGe3V₀ r p hp ∧
    ((completeGraph (Fin p)).sierpinskiGraph (r + 3)).Adj
      (sierpinskiGe3V₀ r p hp) (sierpinskiGe3V₁ r p hp) ∧
    (∀ x ∈ K, ((completeGraph (Fin p)).sierpinskiGraph (r + 3)).Adj x (y x)) ∧
    (∀ x ∈ K, Disjoint (C x) K) ∧
    (∀ x₁ ∈ K, ∀ x₂ ∈ K, x₁ ≠ x₂ → Disjoint (C x₁) (C x₂)) := by
  intro K y C
  have hy_v1 : y (sierpinskiGe3V₁ r p hp) = sierpinskiGe3V₀ r p hp := by
    dsimp [y, sierpinskiGe3LinkNbr, sierpinskiGe3V₁, sierpinskiGe3V₀]
    rw [Fin.snoc_last]
    have h01 : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, by omega⟩ := by simp
    simp [h01]
  have hlink_adj : ∀ x ∈ K, ((completeGraph (Fin p)).sierpinskiGraph (r + 3)).Adj x (y x) := by
    intro x hxK
    have hx_coord : ∀ i : Fin (r + 2), x i.castSucc = sierpinskiGe3S₀ r p hp i :=
      mem_sierpinskiCopyFinset.mp hxK
    by_cases ha1 : x (Fin.last (r + 2)) = ⟨1, by omega⟩
    · refine sierpinskiGraph_adj_iff.mpr ⟨(Fin.last r).castSucc.castSucc, fun i hi ↦ ?_, ?_,
        fun i hi ↦ ?_⟩
      · have hi_lt1 : i < Fin.last (r + 2) :=
          lt_trans hi (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last _))
            (Fin.castSucc_lt_last _))
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hi_lt1)
        have hj_lt : j < Fin.last (r + 1) :=
          lt_trans (Fin.castSucc_lt_castSucc_iff.mp hi) (Fin.castSucc_lt_last _)
        obtain ⟨q, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hj_lt)
        have hq_lt : q < Fin.last r := Fin.castSucc_lt_castSucc_iff.mp
          (Fin.castSucc_lt_castSucc_iff.mp hi)
        obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hq_lt)
        rw [hx_coord]
        simp [y, sierpinskiGe3LinkNbr, ha1, sierpinskiGe3S₀]
      · rw [hx_coord]
        simp [y, sierpinskiGe3LinkNbr, ha1, sierpinskiGe3S₀]
      · have hx_p : x (Fin.last r).castSucc.castSucc = ⟨0, by omega⟩ := by
          rw [hx_coord]; simp [sierpinskiGe3S₀]
        have hi_cases : i = (Fin.last (r + 1)).castSucc ∨ i = Fin.last (r + 2) := by
          have hval : r < i.1 := by simpa [Fin.lt_def] using hi
          have hlt := i.isLt
          by_cases h1 : i.1 = r + 1
          · left; ext; simpa using h1
          · right; ext; simp; omega
        rcases hi_cases with rfl | rfl
        · rw [hx_coord, hx_p]
          simp [y, sierpinskiGe3LinkNbr, ha1, sierpinskiGe3S₀]
        · rw [hx_p]
          simp [y, sierpinskiGe3LinkNbr, ha1]
    · refine sierpinskiGraph_adj_iff.mpr ⟨(Fin.last (r + 1)).castSucc, fun i hi ↦ ?_, ?_,
        fun i hi ↦ ?_⟩
      · have hi_lt : i < Fin.last (r + 2) := lt_trans hi (Fin.castSucc_lt_last _)
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hi_lt)
        have hj_lt : j < Fin.last (r + 1) := Fin.castSucc_lt_castSucc_iff.mp hi
        obtain ⟨q, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hj_lt)
        rw [hx_coord]
        simp [y, sierpinskiGe3LinkNbr, ha1, sierpinskiGe3S₀]
      · rw [hx_coord]
        simp [y, sierpinskiGe3LinkNbr, ha1, sierpinskiGe3S₀, Ne.symm ha1]
      · have hx_p : x (Fin.last (r + 1)).castSucc = ⟨1, by omega⟩ := by
          rw [hx_coord]; simp [sierpinskiGe3S₀]
        have hi_last : i = Fin.last (r + 2) := by
          have hval : r + 1 < i.1 := by simpa [Fin.lt_def] using hi
          ext; have := i.isLt; simp; omega
        subst hi_last
        rw [hx_p]
        simp [y, sierpinskiGe3LinkNbr, ha1]
  have hinit_ne_s0 : ∀ x ∈ K, Fin.init (y x) ≠ sierpinskiGe3S₀ r p hp := by
    intro x hxK heq
    by_cases ha1 : x (Fin.last (r + 2)) = ⟨1, by omega⟩
    · have h1 := congrFun heq (Fin.last (r + 1))
      simp [y, sierpinskiGe3LinkNbr, ha1, sierpinskiGe3S₀, Fin.init] at h1
    · have h1 := congrFun heq (Fin.last (r + 1))
      simp [y, sierpinskiGe3LinkNbr, ha1, sierpinskiGe3S₀, Fin.init] at h1
  have hinit_inj : ∀ x₁ ∈ K, ∀ x₂ ∈ K, Fin.init (y x₁) = Fin.init (y x₂) → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hlast_eq : x₁ (Fin.last (r + 2)) = x₂ (Fin.last (r + 2)) := by
      by_cases h1 : x₁ (Fin.last (r + 2)) = ⟨1, by omega⟩ <;>
        by_cases h2 : x₂ (Fin.last (r + 2)) = ⟨1, by omega⟩
      · exact h1.trans h2.symm
      · have hc := congrFun heq (Fin.last r).castSucc
        simp [y, sierpinskiGe3LinkNbr, h1, h2, Fin.init] at hc
      · have hc := congrFun heq (Fin.last r).castSucc
        simp [y, sierpinskiGe3LinkNbr, h1, h2, Fin.init] at hc
      · have hc := congrFun heq (Fin.last (r + 1))
        simpa [y, sierpinskiGe3LinkNbr, h1, h2, Fin.init] using hc
    exact funext fun i ↦ by
      rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hi
      · exact hlast_eq
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hi)
        exact (mem_sierpinskiCopyFinset.mp hx₁ j).trans (mem_sierpinskiCopyFinset.mp hx₂ j).symm
  have hdisj_of_ne : ∀ s₁ s₂ : Fin (r + 2) → Fin p, s₁ ≠ s₂ →
      Disjoint (sierpinskiCopyFinset (Fin p) (r + 2) s₁)
        (sierpinskiCopyFinset (Fin p) (r + 2) s₂) := fun s₁ s₂ hne ↦
    Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne (funext fun i ↦
      (mem_sierpinskiCopyFinset.mp hz₁ i).symm.trans (mem_sierpinskiCopyFinset.mp hz₂ i))
  refine ⟨hy_v1, ?_, hlink_adj, fun x hx ↦ hdisj_of_ne _ _ (hinit_ne_s0 x hx),
    fun x₁ hx₁ x₂ hx₂ hne ↦ hdisj_of_ne _ _ fun heq ↦ hne (hinit_inj x₁ hx₁ x₂ hx₂ heq)⟩
  have hv1K : sierpinskiGe3V₁ r p hp ∈ K := mem_sierpinskiCopyFinset.mpr fun i ↦ by
    simp [sierpinskiGe3V₁]
  exact hy_v1 ▸ (hlink_adj _ hv1K).symm

/-- Exact sabotage number of `S_p^k` for `k ≥ 3` and `p ≥ 4`:
`sabotageNumber ((completeGraph (Fin p)).sierpinskiGraph k) = p + 1`. -/
theorem sabotageNumber_sierpinskiGraph_ge_three_ge_four {k p : ℕ} (hk : 3 ≤ k) (hp : 4 ≤ p) :
    sabotageNumber ((completeGraph (Fin p)).sierpinskiGraph k) = p + 1 := by
  classical
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
  apply le_antisymm
  · exact (sabotageNumber_sierpinskiGraph_bounds (connected_top (V := Fin p))
      (by omega : 1 ≤ r + 3)).2.trans_eq (by simp)
  · obtain ⟨hy_v1, hadj01, hlink_adj, hCK_disj, hCC_disj⟩ := sierpinskiGe3_link_props (r := r) hp
    let K := sierpinskiCopyFinset (Fin p) (r + 2) (sierpinskiGe3S₀ r p hp)
    let v₀ := sierpinskiGe3V₀ r p hp
    let v₁ := sierpinskiGe3V₁ r p hp
    let y := sierpinskiGe3LinkNbr r p hp
    let C := fun x ↦ sierpinskiCopyFinset (Fin p) (r + 2) (Fin.init (y x))
    have hK_card : K.card = p := by rw [card_sierpinskiCopyFinset, Fintype.card_fin]
    have hv₁K : v₁ ∈ K := mem_sierpinskiCopyFinset.mpr fun i ↦ by simp [v₁, sierpinskiGe3V₁]
    have hv₀_in_Cv₁ : v₀ ∈ C v₁ := by
      change v₀ ∈ sierpinskiCopyFinset (Fin p) (r + 2) (Fin.init (y v₁))
      rw [show y v₁ = v₀ from hy_v1]
      exact mem_sierpinskiCopyFinset_self v₀
    have hv₀_notK : v₀ ∉ K := Finset.disjoint_left.mp (hCK_disj v₁ hv₁K) hv₀_in_Cv₁
    have hC_card : ∀ x ∈ K, (C x).card = p := fun _ _ ↦ by
      rw [card_sierpinskiCopyFinset, Fintype.card_fin]
    have hyC : ∀ x ∈ K, y x ∈ C x := fun x _ ↦ mem_sierpinskiCopyFinset_self (y x)
    refine le_trans ?_ (le_sabotageNumber_of_adj hadj01)
    have hv₁_adj_ne : ∃ w ∈ K.erase v₁, s(v₁, w) ∈
        ((completeGraph (Fin p)).sierpinskiGraph (r + 3)).edgeFinset.erase s(v₀, v₁) := by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hv₁K, hK_card]; omega : 0 < (K.erase v₁).card)
      obtain ⟨hwv₁, hwK⟩ := Finset.mem_erase.mp hw
      refine ⟨w, hw, Finset.mem_erase.mpr ⟨fun h ↦ ?_, mem_edgeFinset.mpr
        (((completeGraph (Fin p)).sierpinskiGraph (r + 3)).mem_edgeSet.mpr
          (completeGraph_sierpinskiCopy_adj hv₁K hwK hwv₁.symm))⟩⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hv₀_notK (h1 ▸ hv₁K)
      · exact hv₀_notK (h2 ▸ hwK)
    obtain ⟨w₀, _, hw₀_mem⟩ := hv₁_adj_ne
    rw [le_sabotageBlockerVal_iff ⟨_, hw₀_mem⟩]
    intro e₁ _
    have hU_eq : K \ ({v₀, v₁} : Finset (Fin (r + 3) → Fin p)) = K.erase v₁ := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      refine ⟨fun ⟨hxK, hnx⟩ ↦ ⟨fun h ↦ hnx (Or.inr h), hxK⟩,
        fun ⟨hxv₁, hxK⟩ ↦ ⟨hxK, fun h ↦ h.elim (fun h0 ↦ hv₀_notK (h0 ▸ hxK)) hxv₁⟩⟩
    have hU_card : (K \ ({v₀, v₁} : Finset (Fin (r + 3) → Fin p))).card = p - 1 := by
      rw [hU_eq, Finset.card_erase_of_mem hv₁K, hK_card]
    have hout_card : (({v₀, v₁} : Finset (Fin (r + 3) → Fin p)) \ K).card = 1 := by
      have heq : ({v₀, v₁} : Finset (Fin (r + 3) → Fin p)) \ K = {v₀} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hxK⟩ ↦ hx.elim id fun h ↦ absurd (h ▸ hv₁K) hxK,
          fun h ↦ ⟨Or.inl h, h ▸ hv₀_notK⟩⟩
      rw [heq, Finset.card_singleton]
    refine sierpinski_clique_exit_runner_loop hp le_rfl hK_card hC_card hyC hCK_disj hCC_disj
      (p - 1) (by omega) v₁ {v₀, v₁}
      ((((completeGraph (Fin p)).sierpinskiGraph (r + 3)).edgeFinset.erase s(v₀, v₁)).erase e₁)
      {e₁} hv₁K (by simp) hU_card hout_card ?_ ?_ ?_ ?_ (by simp) (by omega)
    · intro u hu
      rw [hU_eq] at hu
      obtain ⟨huv₁, huK⟩ := Finset.mem_erase.mp hu
      refine Finset.disjoint_insert_left.mpr ⟨fun hv₀Cu ↦
        Finset.disjoint_left.mp (hCC_disj v₁ hv₁K u huK huv₁.symm) hv₀_in_Cv₁ hv₀Cu,
        Finset.disjoint_singleton_left.mpr fun hv₁Cu ↦
          Finset.disjoint_left.mp (hCK_disj u huK) hv₁Cu hv₁K⟩
    · intro x hx z hz hxz hnB _
      refine Finset.mem_erase.mpr ⟨fun h ↦ hnB (Finset.mem_singleton.mpr h),
        Finset.mem_erase.mpr ⟨fun h ↦ ?_, mem_edgeFinset.mpr
          (((completeGraph (Fin p)).sierpinskiGraph (r + 3)).mem_edgeSet.mpr
            (completeGraph_sierpinskiCopy_adj hx hz hxz))⟩⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hv₀_notK (h1 ▸ hx)
      · exact hv₀_notK (h2 ▸ hz)
    · intro u hu hnB
      rw [hU_eq] at hu
      obtain ⟨huv₁, huK⟩ := Finset.mem_erase.mp hu
      refine Finset.mem_erase.mpr ⟨fun h ↦ hnB (Finset.mem_singleton.mpr h),
        Finset.mem_erase.mpr ⟨fun h ↦ ?_, mem_edgeFinset.mpr
          (((completeGraph (Fin p)).sierpinskiGraph (r + 3)).mem_edgeSet.mpr
            (hlink_adj u huK))⟩⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hv₀_notK (h1 ▸ huK)
      · exact huv₁ h1
    · intro u hu a ha b hb hab hnB
      rw [hU_eq] at hu
      obtain ⟨_, huK⟩ := Finset.mem_erase.mp hu
      refine Finset.mem_erase.mpr ⟨fun h ↦ hnB (Finset.mem_singleton.mpr h),
        Finset.mem_erase.mpr ⟨fun h ↦ ?_, mem_edgeFinset.mpr
          (((completeGraph (Fin p)).sierpinskiGraph (r + 3)).mem_edgeSet.mpr
            (completeGraph_sierpinskiCopy_adj ha hb hab))⟩⟩
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Finset.disjoint_left.mp (hCK_disj u huK) hb (h2 ▸ hv₁K)
      · exact Finset.disjoint_left.mp (hCK_disj u huK) ha (h1 ▸ hv₁K)

/-- **Theorem `\label{thm:sierpinski}`** (repaired sharp formula): for all `k ≥ 1` and `p ≥ 1`,
the sabotage number of the Sierpiński graph $S_p^k = S_{K_p}^k$ is `p - 1` when `k = 1` and
`p ≥ 3`, `p` when `p ≤ 2` or `k = 2` or (`2 ≤ k` and `p = 3`), and `p + 1` when `3 ≤ k` and
`4 ≤ p`. -/
theorem sabotageNumber_sierpinskiGraph_completeGraph {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    sabotageNumber ((completeGraph (Fin p)).sierpinskiGraph k) =
      if k = 1 ∧ 3 ≤ p then p - 1
      else if p ≤ 2 ∨ k = 2 ∨ (2 ≤ k ∧ p = 3) then p
      else p + 1 := by
  split_ifs with h1 h2
  · obtain ⟨rfl, hp3⟩ := h1
    rw [iso_sabotageNumber_eq (sierpinskiGraphOneIso _), sabotageNumber_completeGraph hp3]
  · rcases h2 with hp2 | rfl | ⟨hk2, rfl⟩
    · exact sabotageNumber_sierpinskiGraph_completeGraph_le_two hk hp hp2
    · by_cases hp2 : p ≤ 2
      · exact sabotageNumber_sierpinskiGraph_completeGraph_le_two hk hp hp2
      · by_cases hp3 : p = 3
        · subst hp3; exact sabotageNumber_sierpinskiGraph_three (by omega)
        · exact sabotageNumber_sierpinskiGraph_two_ge_four (by omega)
    · exact sabotageNumber_sierpinskiGraph_three hk2
  · push Not at h1 h2
    obtain ⟨hp2_gt, hk_ne2, hp3_ne⟩ := h2
    have hk3 : 3 ≤ k := by
      have : k ≠ 1 := fun hk1 ↦ by have := h1 hk1; omega
      omega
    have : p ≠ 3 := hp3_ne (by omega)
    have hp4 : 4 ≤ p := by omega
    exact sabotageNumber_sierpinskiGraph_ge_three_ge_four hk3 hp4

end SierpinskiCompleteGraph

end Papers.arxiv_2606_27120
