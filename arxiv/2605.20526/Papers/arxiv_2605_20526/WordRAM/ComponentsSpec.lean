module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kleitos Papadopoulos, "An $O(n^5)$-Time
   Algorithm for Optimal Broadcast Domination", arXiv:2605.20526,
   https://arxiv.org/abs/2605.20526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2605_20526.WordRAM.Components
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.Linarith

/-!
# Graph-theoretic specification of Phase 2 (`componentsProg`)

Proves `componentsProg_spec`, establishing that after running `componentsProg` on a connected
graph `H` whose adjacency and distance matrices sit in `PathCtx`, `kappa`, `compLbl`, and
`compSz` store the exact residual component counts, canonical labels, and sizes for all
`v : Fin s` and `1 ≤ p < s`.

## Main results

* `componentsProg_spec`: exact connected-component specification of Phase 2.
-/

public section

namespace Papers.arxiv_2605_20526

open SimpleGraph Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

section ComponentsSpec

private theorem induce_reachable_congr {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hST : S = T) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    (G.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩ ↔
      (G.induce T).Reachable ⟨x, hST ▸ hx⟩ ⟨y, hST ▸ hy⟩ := by
  subst hST; exact Iff.rfl

private theorem componentsProg_add_vertex {c : PathCtx} (H : SimpleGraph (Fin c.s))
    [DecidableRel H.Adj] (hdisj : c.adjBase + c.s * c.s ≤ c.wsBase)
    (u : Fin c.s) (A : Finset (Fin c.s)) (nc : ℕ) (t : Memory.State)
    (huA : u ∉ A) (hadj_t : HoldsAdj H c.adjBase t.mem)
    (hci : CompInv H A (fun x => t.mem (c.curCompBase + x.1)) nc) :
    let t1 : Memory.State := ⟨Function.update t.mem (c.curCompBase + u.1) (u.1 + 1), t.frontier⟩
    let res := (Memory.spec 0).clientResult t1 (iterate mergeNbrStep (c, u.1) c.s (0, nc + 1))
    let t2 := (Memory.spec 0).clientState t1 (iterate mergeNbrStep (c, u.1) c.s (0, nc + 1))
    CompInv H (insert u A) (fun x => t2.mem (c.curCompBase + x.1)) res.2 := by
    set t1 : Memory.State := ⟨Function.update t.mem (c.curCompBase + u.1) (u.1 + 1), t.frontier⟩
    -- Prove `partialInduce H A u k` invariant for `k = 0..c.s`.
    have hfresh : u.1 + 1 ∉ A.image (fun x => t.mem (c.curCompBase + x.1)) := by
      intro hmem
      obtain ⟨x, hxA, hxeq⟩ := Finset.mem_image.mp hmem
      have hne0 : t.mem (c.curCompBase + x.1) ≠ 0 := by omega
      obtain ⟨r, hrA, hreq⟩ := hci.mem_range x hne0
      have hru : r = u := Fin.ext (by omega)
      exact huA (hru ▸ hrA)
    have h0_zero : ∀ x : Fin c.s, t1.mem (c.curCompBase + x.1) = 0 ↔ x ∉ insert u A := by
      intro x
      dsimp only [t1]
      by_cases hxu : x = u
      · subst hxu; simp
      · rw [Function.update_of_ne (by intro h; exact hxu (Fin.ext (by omega)))]
        simp [hci.zero_iff x, hxu]
    have h0_range : ∀ x : Fin c.s, t1.mem (c.curCompBase + x.1) ≠ 0 →
        ∃ r ∈ insert u A, t1.mem (c.curCompBase + x.1) = r.1 + 1 := by
      intro x hne
      dsimp only [t1] at hne ⊢
      by_cases hxu : x = u
      · subst hxu; exact ⟨x, Finset.mem_insert_self x A, by simp⟩
      · rw [Function.update_of_ne (by intro h; exact hxu (Fin.ext (by omega)))] at hne ⊢
        obtain ⟨r, hrA, hreq⟩ := hci.mem_range x hne
        exact ⟨r, Finset.mem_insert_of_mem hrA, hreq⟩
    have h0_card : nc + 1 = ((insert u A).image (fun x => t1.mem (c.curCompBase + x.1))).card := by
      have himg : (insert u A).image (fun x => t1.mem (c.curCompBase + x.1)) =
          insert (u.1 + 1) (A.image (fun x => t.mem (c.curCompBase + x.1))) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_insert]
        constructor
        · rintro ⟨x, rfl | hxA, rfl⟩
          · exact Or.inl (by simp [t1])
          · right
            have hne : x ≠ u := fun h => huA (h ▸ hxA)
            refine ⟨x, hxA, ?_⟩
            dsimp only [t1]
            rw [Function.update_of_ne (by intro h; exact hne (Fin.ext (by omega)))]
        · rintro (rfl | ⟨x, hxA, rfl⟩)
          · exact ⟨u, Or.inl rfl, by simp [t1]⟩
          · have hne : x ≠ u := fun h => huA (h ▸ hxA)
            refine ⟨x, Or.inr hxA, ?_⟩
            dsimp only [t1]
            rw [Function.update_of_ne (by intro h; exact hne (Fin.ext (by omega)))]
      rw [himg, Finset.card_insert_of_notMem hfresh, hci.card_eq]
    have toIns : ∀ {x : Fin c.s}, x ∈ insert u A → x ∈ (insert u (A : Set (Fin c.s))) :=
      fun hx => by simpa [Finset.coe_insert] using Finset.mem_coe.mpr hx
    have h0_reach : ∀ x (hx : x ∈ insert u A) y (hy : y ∈ insert u A),
        t1.mem (c.curCompBase + x.1) = t1.mem (c.curCompBase + y.1) ↔
          (partialInduce H A u 0).Reachable ⟨x, toIns hx⟩ ⟨y, toIns hy⟩ := by
      intro x hx y hy
      rw [reachable_partialInduce_zero_iff huA]
      dsimp only [t1]
      by_cases hxu : x = u <;> by_cases hyu : y = u
      · subst hxu; subst hyu; simp
      · subst hxu
        have hyA : y ∈ A := (Finset.mem_insert.mp hy).resolve_left hyu
        rw [Function.update_self,
          Function.update_of_ne (by intro h; exact hyu (Fin.ext (by omega)))]
        constructor
        · intro heq; exact absurd (Finset.mem_image.mpr ⟨y, hyA, heq.symm⟩) hfresh
        · rintro (heq | ⟨hu', _, _⟩)
          · exact absurd (congrArg Subtype.val heq).symm hyu
          · exact absurd hu' huA
      · subst hyu
        have hxA : x ∈ A := (Finset.mem_insert.mp hx).resolve_left hxu
        rw [Function.update_self,
          Function.update_of_ne (by intro h; exact hxu (Fin.ext (by omega)))]
        constructor
        · intro heq; exact absurd (Finset.mem_image.mpr ⟨x, hxA, heq⟩) hfresh
        · rintro (heq | ⟨_, hu', _⟩)
          · exact absurd (congrArg Subtype.val heq) hxu
          · exact absurd hu' huA
      · have hxA : x ∈ A := (Finset.mem_insert.mp hx).resolve_left hxu
        have hyA : y ∈ A := (Finset.mem_insert.mp hy).resolve_left hyu
        rw [Function.update_of_ne (by intro h; exact hxu (Fin.ext (by omega))),
          Function.update_of_ne (by intro h; exact hyu (Fin.ext (by omega))),
          hci.eq_iff_reachable x hxA y hyA]
        constructor
        · intro hr; exact Or.inr ⟨hxA, hyA, hr⟩
        · rintro (heq | ⟨_, _, hr⟩)
          · have hxy : x = y := congrArg Subtype.val heq
            subst hxy; exact Reachable.refl _
          · exact hr
    have hadj_t1 : HoldsAdj H c.adjBase t1.mem := fun a b => by
      dsimp only [t1]
      have hlt : a.1 * c.s + b.1 < c.s * c.s := List.mul_add_lt_sq a.2 b.2
      rw [Function.update_of_ne (by have := c.layout_spec; omega)]
      exact hadj_t a b
    have hloop := iterate_invariant_of mergeNbrStep (c, u.1)
      (fun rem (q : ℕ × ℕ) m => q.1 + rem = c.s ∧ HoldsAdj H c.adjBase m.mem ∧
        (∀ x : Fin c.s, m.mem (c.curCompBase + x.1) = 0 ↔ x ∉ insert u A) ∧
        (∀ x : Fin c.s, m.mem (c.curCompBase + x.1) ≠ 0 →
          ∃ r ∈ insert u A, m.mem (c.curCompBase + x.1) = r.1 + 1) ∧
        (∀ x (hx : x ∈ insert u A) y (hy : y ∈ insert u A),
          m.mem (c.curCompBase + x.1) = m.mem (c.curCompBase + y.1) ↔
            (partialInduce H A u q.1).Reachable ⟨x, toIns hx⟩ ⟨y, toIns hy⟩) ∧
        q.2 = ((insert u A).image (fun x => m.mem (c.curCompBase + x.1))).card)
      (fun rem q m ⟨hsum, hadj_m, hz, hrng, hreach, hcard⟩ => by
        have hk : q.1 < c.s := by omega
        let y : Fin c.s := ⟨q.1, hk⟩
        have hev := mergeNbrStep_eval c u.1 q.1 q.2 m
        dsimp only at hev
        have hadj_uy : m.mem (c.adjBase + u.1 * c.s + q.1) = if H.Adj u y then 1 else 0 :=
          hadj_m u y
        have hcu_ne : m.mem (c.curCompBase + u.1) ≠ 0 := by
          rw [ne_eq, hz u]; exact not_not.mpr (Finset.mem_insert_self u A)
        have hnc_pos : 1 ≤ q.2 := by
          rw [hcard]
          exact Finset.card_pos.mpr ⟨m.mem (c.curCompBase + u.1),
            Finset.mem_image.mpr ⟨u, Finset.mem_insert_self u A, rfl⟩⟩
        split_ifs at hev with hm
        · -- Actual merge: `H.Adj u y`, `y ∈ A`, `cy ≠ cu`.
          have huy : H.Adj u y := by
            rw [hadj_uy] at hm
            by_contra hna; simp [hna] at hm
          have hy_ne_u : y ≠ u := fun h => H.loopless.irrefl u (h ▸ huy)
          have hy_mem : y ∈ insert u A := by
            have := hm.2.2.1; rw [ne_eq, hz y] at this; exact not_not.mp this
          have hyA : y ∈ A := (Finset.mem_insert.mp hy_mem).resolve_left hy_ne_u
          have hsp := relabelProg_spec c (m.mem (c.curCompBase + q.1))
            (m.mem (c.curCompBase + u.1)) m
          rw [hev.1, hev.2]
          set m' := (Memory.spec 0).clientState m
            (relabelProg (c, m.mem (c.curCompBase + q.1), m.mem (c.curCompBase + u.1)))
          have hlbl : ∀ x : Fin c.s, m'.mem (c.curCompBase + x.1) =
              if m.mem (c.curCompBase + x.1) = m.mem (c.curCompBase + q.1)
              then m.mem (c.curCompBase + u.1) else m.mem (c.curCompBase + x.1) :=
            fun x => hsp.2.1 x.1 x.2
          have hadj_m' : HoldsAdj H c.adjBase m'.mem := fun a b => by
            have hlt : a.1 * c.s + b.1 < c.s * c.s := List.mul_add_lt_sq a.2 b.2
            rw [hsp.2.2 _ (Or.inl (by have := c.layout_spec; omega))]
            exact hadj_m a b
          have hz' : ∀ x : Fin c.s,
              m'.mem (c.curCompBase + x.1) = 0 ↔ x ∉ insert u A := fun x => by
            rw [hlbl x]; split_ifs with hq'
            · exact ⟨fun h => absurd h hcu_ne,
                fun hx => absurd (hq' ▸ (hz x).mpr hx) hm.2.2.1⟩
            · exact hz x
          have hrng' : ∀ x : Fin c.s, m'.mem (c.curCompBase + x.1) ≠ 0 →
              ∃ r ∈ insert u A, m'.mem (c.curCompBase + x.1) = r.1 + 1 := fun x hne => by
            rw [hlbl x] at hne ⊢; split_ifs at hne ⊢ with hq'
            · exact hrng u hcu_ne
            · exact hrng x hne
          have hcard' : q.2 - 1 =
              ((insert u A).image (fun x => m'.mem (c.curCompBase + x.1))).card := by
            have himg' : (insert u A).image (fun x => m'.mem (c.curCompBase + x.1)) =
                ((insert u A).image (fun x => m.mem (c.curCompBase + x.1))).erase
                  (m.mem (c.curCompBase + q.1)) := by
              ext val
              simp only [Finset.mem_image, Finset.mem_erase]
              constructor
              · rintro ⟨x, hx, rfl⟩
                rw [hlbl x]
                split_ifs with hq'
                · exact ⟨hm.2.2.2.1.symm, ⟨u, Finset.mem_insert_self u A, rfl⟩⟩
                · exact ⟨hq', ⟨x, hx, rfl⟩⟩
              · rintro ⟨hne, ⟨x, hx, rfl⟩⟩
                refine ⟨x, hx, ?_⟩
                rw [hlbl x]
                simp only [hne, ↓reduceIte]
            have hcy_mem : m.mem (c.curCompBase + q.1) ∈
                (insert u A).image (fun x => m.mem (c.curCompBase + x.1)) :=
              Finset.mem_image.mpr ⟨y, hy_mem, rfl⟩
            rw [himg', Finset.card_erase_of_mem hcy_mem, ← hcard]
          have hreach' : ∀ x (hx : x ∈ insert u A) z (hz_m : z ∈ insert u A),
              m'.mem (c.curCompBase + x.1) = m'.mem (c.curCompBase + z.1) ↔
                (partialInduce H A u (q.1 + 1)).Reachable ⟨x, toIns hx⟩ ⟨z, toIns hz_m⟩ := by
            intro x hx z hz_m
            rw [reachable_partialInduce_succ_iff hk, hlbl x, hlbl z]
            have hru := hreach x hx u (Finset.mem_insert_self u A)
            have hry := hreach x hx y hy_mem
            have hzu := hreach u (Finset.mem_insert_self u A) z hz_m
            have hzy := hreach y hy_mem z hz_m
            have hxz := hreach x hx z hz_m
            constructor
            · intro heq
              split_ifs at heq with h1 h2 h3
              · exact Or.inl (hxz.mp (h1.trans h2.symm))
              · exact Or.inr ⟨hyA, huy, Or.inr ⟨hry.mp h1, hzu.mp heq⟩⟩
              · exact Or.inr ⟨hyA, huy, Or.inl ⟨hru.mp heq, hzy.mp h3.symm⟩⟩
              · exact Or.inl (hxz.mp heq)
            · rintro (hr | ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
              · have heq := hxz.mpr hr
                rw [heq]
              · have h1' := hru.mpr h1
                have h2' := hzy.mpr h2
                dsimp only [y] at h2'
                rw [h1', ← h2']
                simp only [hm.2.2.2.1.symm, ↓reduceIte]
              · have h1' := hry.mpr h1
                have h2' := hzu.mpr h2
                dsimp only [y] at h1'
                rw [h1', ← h2']
                simp only [hm.2.2.2.1.symm, ↓reduceIte]
          exact ⟨by omega, hadj_m', hz', hrng', hreach', hcard'⟩
        · -- No merge: either `¬H.Adj u y`, or `y ∉ A`, or `y` already in `u`'s component.
          rw [hev.1, hev.2]
          refine ⟨by omega, hadj_m, hz, hrng, fun x hx z hz_m => ?_, hcard⟩
          rw [reachable_partialInduce_succ_iff hk, hreach x hx z hz_m]
          constructor
          · exact Or.inl
          · rintro (hr | ⟨hyA, huy, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
            · exact hr
            · have ha1 : m.mem (c.adjBase + u.1 * c.s + q.1) = 1 := by
                simpa [y, huy] using hadj_uy
              have hcy_ne : m.mem (c.curCompBase + q.1) ≠ 0 := by
                rw [ne_eq, hz y]; exact not_not.mpr (Finset.mem_insert_of_mem hyA)
              have hcy_eq_cu : m.mem (c.curCompBase + q.1) = m.mem (c.curCompBase + u.1) := by
                by_contra hne; exact hm ⟨ha1, hcu_ne, hcy_ne, hne, hnc_pos⟩
              have huy_r := (hreach u (Finset.mem_insert_self u A) y
                (Finset.mem_insert_of_mem hyA)).mp hcy_eq_cu.symm
              exact h1.trans (huy_r.trans h2)
            · have ha1 : m.mem (c.adjBase + u.1 * c.s + q.1) = 1 := by
                simpa [y, huy] using hadj_uy
              have hcy_ne : m.mem (c.curCompBase + q.1) ≠ 0 := by
                rw [ne_eq, hz y]; exact not_not.mpr (Finset.mem_insert_of_mem hyA)
              have hcy_eq_cu : m.mem (c.curCompBase + q.1) = m.mem (c.curCompBase + u.1) := by
                by_contra hne; exact hm ⟨ha1, hcu_ne, hcy_ne, hne, hnc_pos⟩
              have huy_r := (hreach y (Finset.mem_insert_of_mem hyA) u
                (Finset.mem_insert_self u A)).mp hcy_eq_cu
              exact h1.trans (huy_r.trans h2))
      (n := c.s) (a := (0, nc + 1)) (s := t1)
      ⟨Nat.zero_add _, hadj_t1, h0_zero, h0_range, h0_reach, h0_card⟩
    have hq_eq :
        ((Memory.spec 0).clientResult t1 (iterate mergeNbrStep (c, u.1) c.s (0, nc + 1))).1 =
        c.s := by have := hloop.1; omega
    refine ⟨hloop.2.2.1, hloop.2.2.2.1, fun a ha b hb => ?_, hloop.2.2.2.2.2⟩
    have hr := hloop.2.2.2.2.1 a ha b hb
    rw [hq_eq, partialInduce_eq_induce] at hr
    exact hr.trans (induce_reachable_congr (Finset.coe_insert u A) ha hb).symm

private theorem componentsProg_activate_layer {c : PathCtx} (H : SimpleGraph (Fin c.s))
    [DecidableRel H.Adj] (hdisj : c.adjBase + c.s * c.s ≤ c.wsBase)
    (v : Fin c.s) (p nc : ℕ) (t : Memory.State)
    (hadj_t : HoldsAdj H c.adjBase t.mem)
    (hdist_t : ∀ a b : Fin c.s, t.mem (c.distBase + a.1 * c.s + b.1) = H.dist a b)
    (hci0 : CompInv H (Finset.univ.filter fun x => p + 1 < H.dist v x)
      (fun x => t.mem (c.curCompBase + x.1)) nc) :
    let res := (Memory.spec 0).clientResult t (iterate activateUStep (c, v.1, p) c.s (0, nc))
    let t' := (Memory.spec 0).clientState t (iterate activateUStep (c, v.1, p) c.s (0, nc))
    CompInv H (Finset.univ.filter fun x => p < H.dist v x)
      (fun x => t'.mem (c.curCompBase + x.1)) res.2 := by
    let Aof : ℕ → Finset (Fin c.s) := fun k =>
      Finset.univ.filter fun x => p + 1 < H.dist v x ∨ (H.dist v x = p + 1 ∧ x.1 < k)
    have hA0 : Aof 0 = Finset.univ.filter fun x => p + 1 < H.dist v x := by
      ext x; simp [Aof]
    have hAs : Aof c.s = Finset.univ.filter fun x => p < H.dist v x := by
      ext x; simp only [Aof, Finset.mem_filter, Finset.mem_univ, true_and, x.2, and_true]; omega
    have hinvL := iterate_invariant_of activateUStep (c, v.1, p)
      (fun rem (q : ℕ × ℕ) m => q.1 + rem = c.s ∧ HoldsAdj H c.adjBase m.mem ∧
        (∀ a b : Fin c.s, m.mem (c.distBase + a.1 * c.s + b.1) = H.dist a b) ∧
        CompInv H (Aof q.1) (fun x => m.mem (c.curCompBase + x.1)) q.2)
      (fun rem q m ⟨hsum, hadj_m, hdist_m, hci⟩ => by
        rcases q with ⟨q1, q2⟩
        dsimp only at hsum hci ⊢
        have hu : q1 < c.s := by omega
        let uf : Fin c.s := ⟨q1, hu⟩
        have hnc_le : q2 + inactiveCount c m.mem ≤ c.s := compInv_add_inactiveCount_le hci
        have hpr := activateUStep_preserves (v := v.1) (p := p) hu hnc_le
        have hadj_m' : HoldsAdj H c.adjBase
            ((Memory.spec 0).clientState m (activateUStep ((c, v.1, p), (q1, q2)))).mem :=
          fun a b => by
          have hlt : a.1 * c.s + b.1 < c.s * c.s := List.mul_add_lt_sq a.2 b.2
          rw [hpr.2.2.2.1 _ (Or.inl (by have := c.layout_spec; omega))]
          exact hadj_m a b
        have hdist_m' : ∀ a b : Fin c.s,
            ((Memory.spec 0).clientState m (activateUStep ((c, v.1, p), (q1, q2)))).mem
              (c.distBase + a.1 * c.s + b.1) = H.dist a b := fun a b => by
          have hlt : a.1 * c.s + b.1 < c.s * c.s := List.mul_add_lt_sq a.2 b.2
          rw [hpr.2.2.2.1 _ (Or.inl (by have := c.layout_spec; omega))]
          exact hdist_m a b
        refine ⟨by rw [hpr.1]; omega, hadj_m', hdist_m', ?_⟩
        rw [hpr.1]
        by_cases hdv : H.dist v uf = p + 1
        · have hu_not : uf ∉ Aof q1 := by simp [Aof, uf, hdv]
          have hcu0 : m.mem (c.curCompBase + q1) = 0 := (hci.zero_iff uf).mpr hu_not
          have hA_succ : Aof (q1 + 1) = insert uf (Aof q1) := by
            ext x
            simp only [Aof, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro (hgt | ⟨heq, hlt⟩)
              · exact Or.inr (Or.inl hgt)
              · by_cases hx : x.1 = q1
                · exact Or.inl (Fin.ext hx)
                · exact Or.inr (Or.inr ⟨heq, by omega⟩)
            · rintro (rfl | hgt | ⟨heq, hlt⟩)
              · exact Or.inr ⟨hdv, by simp [uf]⟩
              · exact Or.inl hgt
              · exact Or.inr ⟨heq, by omega⟩
          rw [hA_succ]
          have hev := activateUStep_eval c v.1 p q1 q2 m
          dsimp only at hev
          rw [hdist_m v uf, hcu0] at hev
          simp only [hdv, and_self, ↓reduceIte] at hev
          rw [hev.1, hev.2]
          exact componentsProg_add_vertex H hdisj uf (Aof q1) q2 m hu_not hadj_m hci
        · have hA_succ : Aof (q1 + 1) = Aof q1 := by
            ext x
            simp only [Aof, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (hgt | ⟨heq, hlt⟩)
              · exact Or.inl hgt
              · have hne : x.1 ≠ q1 := fun h =>
                  hdv (by have : x = uf := Fin.ext h; rwa [← this])
                exact Or.inr ⟨heq, by omega⟩
            · rintro (hgt | ⟨heq, hlt⟩)
              · exact Or.inl hgt
              · exact Or.inr ⟨heq, by omega⟩
          rw [hA_succ]
          have hev := activateUStep_eval c v.1 p q1 q2 m
          dsimp only at hev
          rw [hdist_m v uf] at hev
          simp only [hdv, false_and, ↓reduceIte] at hev
          rw [hev.1, hev.2]
          exact hci)
      (n := c.s) (a := (0, nc)) (s := t) ⟨Nat.zero_add _, hadj_t, hdist_t, hA0 ▸ hci0⟩
    have hq_eq :
        ((Memory.spec 0).clientResult t (iterate activateUStep (c, v.1, p) c.s (0, nc))).1 =
        c.s := by have := hinvL.1; omega
    have hci_fin := hinvL.2.2.2
    rw [hq_eq, hAs] at hci_fin
    exact hci_fin

private theorem componentsProg_snapshot_spec {c : PathCtx} (H : SimpleGraph (Fin c.s))
    (v : Fin c.s) (p kap : ℕ) (A : Finset (Fin c.s)) (t : Memory.State)
    (hkap : kap ≤ 2)
    (hci : CompInv H A (fun u => t.mem (c.curCompBase + u.1)) kap) :
    let res := (Memory.spec 0).clientResult t (iterate snapshotUStep (c, v.1, p) c.s (0, 0, 0, 0))
    let t' := (Memory.spec 0).clientState t (iterate snapshotUStep (c, v.1, p) c.s (0, 0, 0, 0))
    (∀ u : Fin c.s, t'.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) ≤ 2) ∧
    (∀ u : Fin c.s, t'.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = 0 ↔ u ∉ A) ∧
    res.2.2.1 = (Finset.univ.filter fun u : Fin c.s =>
      t'.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = 1).card ∧
    res.2.2.2 = (Finset.univ.filter fun u : Fin c.s =>
      t'.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = 2).card ∧
    (∀ u (hu : u ∈ A) y (hy : y ∈ A),
      t'.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) =
        t'.mem (c.compLblBase + (v.1 * c.s + p) * c.s + y.1) ↔
        (H.induce (A : Set (Fin c.s))).Reachable ⟨u, hu⟩ ⟨y, hy⟩) ∧
    (kap = 0 → res.2.2.1 = 0 ∧ res.2.2.2 = 0) ∧
    (kap = 1 → 0 < res.2.2.1 ∧ res.2.2.2 = 0) ∧
    (kap = 2 → 0 < res.2.2.1 ∧ 0 < res.2.2.2) := by
    have hinvS := iterate_invariant_of snapshotUStep (c, v.1, p)
      (fun rem (q : ℕ × ℕ × ℕ × ℕ) m => q.1 + rem = c.s ∧
        (∀ x : Fin c.s, m.mem (c.curCompBase + x.1) = t.mem (c.curCompBase + x.1)) ∧
        (q.2.1 = 0 → ∀ x : Fin c.s, x.1 < q.1 → x ∉ A) ∧
        (q.2.1 ≠ 0 → ∃ x : Fin c.s, x.1 < q.1 ∧ x ∈ A ∧ t.mem (c.curCompBase + x.1) = q.2.1) ∧
        (∀ x : Fin c.s, x.1 < q.1 →
          m.mem (c.compLblBase + (v.1 * c.s + p) * c.s + x.1) =
            if t.mem (c.curCompBase + x.1) = 0 then 0
            else if t.mem (c.curCompBase + x.1) = q.2.1 then 1 else 2) ∧
        q.2.2.1 = (Finset.univ.filter fun x : Fin c.s =>
          x.1 < q.1 ∧ m.mem (c.compLblBase + (v.1 * c.s + p) * c.s + x.1) = 1).card ∧
        q.2.2.2 = (Finset.univ.filter fun x : Fin c.s =>
          x.1 < q.1 ∧ m.mem (c.compLblBase + (v.1 * c.s + p) * c.s + x.1) = 2).card)
      (fun rem q m ⟨hsum, hcc, hlbl0, hlbl_ex, hdone, hs0, hs1⟩ => by
        have hu : q.1 < c.s := by omega
        let uf : Fin c.s := ⟨q.1, hu⟩
        have hev := snapshotUStep_eval c v.1 p q.1 q.2.1 q.2.2.1 q.2.2.2 m
        dsimp only at hev
        have hcc_u : m.mem (c.curCompBase + q.1) = t.mem (c.curCompBase + q.1) := hcc uf
        have haddr_ne_cc : ∀ x : Fin c.s,
            c.curCompBase + x.1 ≠ c.compLblBase + (v.1 * c.s + p) * c.s + q.1 := fun x => by
          have := c.layout_spec; omega
        rw [hcc_u] at hev
        split_ifs at hev with hcu0 hlb0 hculb
        · rw [hev.1, hev.2]; dsimp only
          refine ⟨by omega, fun x => by rw [Function.update_of_ne (haddr_ne_cc x)]; exact hcc x,
            fun h0 x hx => by
              rcases eq_or_ne x.1 q.1 with heq | hne
              · have : x = uf := Fin.ext heq; rw [this]; exact (hci.zero_iff uf).mp hcu0
              · exact hlbl0 h0 x (by omega),
            fun hne => by
              obtain ⟨x, hx1, hx2, hx3⟩ := hlbl_ex hne; exact ⟨x, by omega, hx2, hx3⟩,
            fun x hx => by
              rcases eq_or_ne x.1 q.1 with heq | hne
              · rw [heq, Function.update_self]; simp only [hcu0, ↓reduceIte]
              · rw [Function.update_of_ne (by omega)]; exact hdone x (by omega),
            ?_, ?_⟩
          · rw [hs0]; congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hxq : x.1 = q.1
            · simp [hxq, Function.update_self]
            · rw [Function.update_of_ne (by omega)]; exact and_congr_left fun _ => by omega
          · rw [hs1]; congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hxq : x.1 = q.1
            · simp [hxq, Function.update_self]
            · rw [Function.update_of_ne (by omega)]; exact and_congr_left fun _ => by omega
        · rw [hev.1, hev.2]; dsimp only
          have huA : uf ∈ A := by
            have := (hci.zero_iff uf).not.mp hcu0; exact not_not.mp this
          refine ⟨by omega, fun x => by rw [Function.update_of_ne (haddr_ne_cc x)]; exact hcc x,
            fun h0 => absurd h0 hcu0,
            fun _ => ⟨uf, by simp [uf], huA, rfl⟩,
            fun x hx => by
              rcases eq_or_ne x.1 q.1 with heq | hne
              · rw [heq, Function.update_self]; simp only [hcu0, ↓reduceIte]
              · rw [Function.update_of_ne (by omega), hdone x (by omega)]
                have hx0 : t.mem (c.curCompBase + x.1) = 0 :=
                  (hci.zero_iff x).mpr (hlbl0 hlb0 x (by omega))
                simp [hx0],
            ?_, ?_⟩
          · have hS : (Finset.univ.filter fun x : Fin c.s =>
                x.1 < q.1 + 1 ∧
                Function.update m.mem (c.compLblBase + (v.1 * c.s + p) * c.s + q.1) 1
                  (c.compLblBase + (v.1 * c.s + p) * c.s + x.1) = 1) =
                insert uf (Finset.univ.filter fun x : Fin c.s =>
                  x.1 < q.1 ∧ m.mem (c.compLblBase + (v.1 * c.s + p) * c.s + x.1) = 1) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hxq : x.1 = q.1
              · have : x = uf := Fin.ext hxq; subst this; simp [uf]
              · rw [Function.update_of_ne (by omega)]
                have hne : x ≠ uf := fun h => hxq (congrArg Fin.val h)
                simp only [hne, false_or]; exact and_congr_left fun _ => by omega
            rw [hS, Finset.card_insert_of_notMem (by simp [uf]), hs0]
          · rw [hs1]; congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hxq : x.1 = q.1
            · simp [hxq, Function.update_self]
            · rw [Function.update_of_ne (by omega)]; exact and_congr_left fun _ => by omega
        · rw [hev.1, hev.2]; dsimp only
          refine ⟨by omega, fun x => by rw [Function.update_of_ne (haddr_ne_cc x)]; exact hcc x,
            fun h0 => absurd h0 hlb0,
            fun hne => by
              obtain ⟨x, hx1, hx2, hx3⟩ := hlbl_ex hne; exact ⟨x, by omega, hx2, hx3⟩,
            fun x hx => by
              rcases eq_or_ne x.1 q.1 with heq | hne
              · rw [heq, Function.update_self]; split_ifs; simp_all
              · rw [Function.update_of_ne (by omega)]; exact hdone x (by omega),
            ?_, ?_⟩
          · have hS : (Finset.univ.filter fun x : Fin c.s =>
                x.1 < q.1 + 1 ∧
                Function.update m.mem (c.compLblBase + (v.1 * c.s + p) * c.s + q.1) 1
                  (c.compLblBase + (v.1 * c.s + p) * c.s + x.1) = 1) =
                insert uf (Finset.univ.filter fun x : Fin c.s =>
                  x.1 < q.1 ∧ m.mem (c.compLblBase + (v.1 * c.s + p) * c.s + x.1) = 1) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hxq : x.1 = q.1
              · have : x = uf := Fin.ext hxq; subst this; simp [uf]
              · rw [Function.update_of_ne (by omega)]
                have hne : x ≠ uf := fun h => hxq (congrArg Fin.val h)
                simp only [hne, false_or]; exact and_congr_left fun _ => by omega
            rw [hS, Finset.card_insert_of_notMem (by simp [uf]), hs0]
          · rw [hs1]; congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hxq : x.1 = q.1
            · simp [hxq, Function.update_self]
            · rw [Function.update_of_ne (by omega)]; exact and_congr_left fun _ => by omega
        · rw [hev.1, hev.2]; dsimp only
          refine ⟨by omega, fun x => by rw [Function.update_of_ne (haddr_ne_cc x)]; exact hcc x,
            fun h0 => absurd h0 hlb0,
            fun hne => by
              obtain ⟨x, hx1, hx2, hx3⟩ := hlbl_ex hne; exact ⟨x, by omega, hx2, hx3⟩,
            fun x hx => by
              rcases eq_or_ne x.1 q.1 with heq | hne
              · rw [heq, Function.update_self]; split_ifs; simp_all
              · rw [Function.update_of_ne (by omega)]; exact hdone x (by omega),
            ?_, ?_⟩
          · rw [hs0]; congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hxq : x.1 = q.1
            · simp [hxq, Function.update_self]
            · rw [Function.update_of_ne (by omega)]; exact and_congr_left fun _ => by omega
          · have hS : (Finset.univ.filter fun x : Fin c.s =>
                x.1 < q.1 + 1 ∧
                Function.update m.mem (c.compLblBase + (v.1 * c.s + p) * c.s + q.1) 2
                  (c.compLblBase + (v.1 * c.s + p) * c.s + x.1) = 2) =
                insert uf (Finset.univ.filter fun x : Fin c.s =>
                  x.1 < q.1 ∧ m.mem (c.compLblBase + (v.1 * c.s + p) * c.s + x.1) = 2) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hxq : x.1 = q.1
              · have : x = uf := Fin.ext hxq; subst this; simp [uf]
              · rw [Function.update_of_ne (by omega)]
                have hne : x ≠ uf := fun h => hxq (congrArg Fin.val h)
                simp only [hne, false_or]; exact and_congr_left fun _ => by omega
            rw [hS, Finset.card_insert_of_notMem (by simp [uf]), hs1])
      (n := c.s) (a := (0, 0, 0, 0)) (s := t)
      ⟨Nat.zero_add _, fun _ => rfl, fun _ _ h => absurd h (Nat.not_lt_zero _),
        fun h => absurd rfl h, fun _ h => absurd h (Nat.not_lt_zero _), by simp, by simp⟩
    obtain ⟨hsum, _, hlbl0, hlbl_ex, hdone, hs0, hs1⟩ := hinvS
    set res := (Memory.spec 0).clientResult t (iterate snapshotUStep (c, v.1, p) c.s (0, 0, 0, 0))
    set t' := (Memory.spec 0).clientState t (iterate snapshotUStep (c, v.1, p) c.s (0, 0, 0, 0))
    have hq_eq : res.1 = c.s := by omega
    have hform : ∀ x : Fin c.s, t'.mem (c.compLblBase + (v.1 * c.s + p) * c.s + x.1) =
        if t.mem (c.curCompBase + x.1) = 0 then 0
        else if t.mem (c.curCompBase + x.1) = res.2.1 then 1 else 2 :=
      fun x => hdone x (by omega)
    have hs0' : res.2.2.1 = (Finset.univ.filter fun u : Fin c.s =>
        t'.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = 1).card := by
      rw [hs0]; congr 1; ext x; simp [hq_eq]
    have hs1' : res.2.2.2 = (Finset.univ.filter fun u : Fin c.s =>
        t'.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = 2).card := by
      rw [hs1]; congr 1; ext x; simp [hq_eq]
    -- Since `(A.image curComp).card = kap ≤ 2`, at most 2 distinct nonzero values exist on `A`.
    have hatmost2 : ∀ u ∈ A, ∀ y ∈ A,
        t.mem (c.curCompBase + u.1) ≠ res.2.1 →
        t.mem (c.curCompBase + y.1) ≠ res.2.1 →
        t.mem (c.curCompBase + u.1) = t.mem (c.curCompBase + y.1) := by
      intro u hu y hy hnu hny
      have hlb_ne : res.2.1 ≠ 0 := by
        intro h0; exact hlbl0 h0 u (by omega) hu
      obtain ⟨x0, _, hx0A, hx0eq⟩ := hlbl_ex hlb_ne
      by_contra hne
      let img := A.image (fun z => t.mem (c.curCompBase + z.1))
      have h1 : res.2.1 ∈ img := Finset.mem_image.mpr ⟨x0, hx0A, hx0eq⟩
      have h2 : t.mem (c.curCompBase + u.1) ∈ img := Finset.mem_image.mpr ⟨u, hu, rfl⟩
      have h3 : t.mem (c.curCompBase + y.1) ∈ img := Finset.mem_image.mpr ⟨y, hy, rfl⟩
      have hsub : ({res.2.1, t.mem (c.curCompBase + u.1), t.mem (c.curCompBase + y.1)} : Finset ℕ) ⊆
          img := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hc3 :
          ({res.2.1, t.mem (c.curCompBase + u.1), t.mem (c.curCompBase + y.1)} : Finset ℕ).card =
          3 := by
        rw [Finset.card_insert_of_notMem (by simp [hnu.symm, hny.symm]),
          Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
      have := Finset.card_le_card hsub
      rw [hc3, ← hci.card_eq] at this
      omega
    refine ⟨fun u => by rw [hform u]; split_ifs <;> omega,
      fun u => by rw [hform u, ← hci.zero_iff u]; split_ifs <;> simp_all,
      hs0', hs1', fun u hu y hy => ?_, fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
    · rw [← hci.eq_iff_reachable u hu y hy, hform u, hform y]
      have hu0 : t.mem (c.curCompBase + u.1) ≠ 0 := (hci.zero_iff u).not.mpr (not_not.mpr hu)
      have hy0 : t.mem (c.curCompBase + y.1) ≠ 0 := (hci.zero_iff y).not.mpr (not_not.mpr hy)
      simp only [hu0, hy0, ↓reduceIte]
      split_ifs with h1 h2 h3
      · simp [h1, h2]
      · exact ⟨by omega, fun h => False.elim (h2 (h ▸ h1))⟩
      · exact ⟨by omega, fun h => False.elim (h1 (h.symm ▸ h3))⟩
      · exact ⟨fun _ => hatmost2 u hu y hy h1 h3, fun _ => rfl⟩
    · have hA0 : A = ∅ := by
        have := hci.card_eq; rw [h0] at this
        exact Finset.image_eq_empty.mp (Finset.card_eq_zero.mp this.symm)
      rw [hs0', hs1']
      constructor <;> (
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _
        have hu0 : t.mem (c.curCompBase + u.1) = 0 := (hci.zero_iff u).mpr (by simp [hA0])
        rw [hform u]
        simp [hu0])
    · have hcard1 : (A.image (fun z => t.mem (c.curCompBase + z.1))).card = 1 := by
        rw [← hci.card_eq, h1]
      obtain ⟨c1, hc1⟩ := Finset.card_eq_one.mp hcard1
      have hAne : A.Nonempty :=
        Finset.image_nonempty.mp (by rw [hc1]; exact Finset.singleton_nonempty c1)
      obtain ⟨u0, hu0⟩ := hAne
      have hlb_ne : res.2.1 ≠ 0 := fun h0 => hlbl0 h0 u0 (by omega) hu0
      obtain ⟨x0, _, hx0A, hx0eq⟩ := hlbl_ex hlb_ne
      have hlb_eq : res.2.1 = c1 := by
        have : res.2.1 ∈ A.image (fun z => t.mem (c.curCompBase + z.1)) :=
          Finset.mem_image.mpr ⟨x0, hx0A, hx0eq⟩
        rw [hc1, Finset.mem_singleton] at this; exact this
      rw [hs0', hs1']
      refine ⟨Finset.card_pos.mpr ⟨x0, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hx0_ne : t.mem (c.curCompBase + x0.1) ≠ 0 :=
          (hci.zero_iff x0).not.mpr (not_not.mpr hx0A)
        rw [hform x0]; split_ifs <;> simp_all⟩,
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun u _ => by
          rw [hform u]
          by_cases huA : u ∈ A
          · have hu_c1 : t.mem (c.curCompBase + u.1) = c1 := by
              have : t.mem (c.curCompBase + u.1) ∈ A.image (fun z => t.mem (c.curCompBase + z.1)) :=
                Finset.mem_image.mpr ⟨u, huA, rfl⟩
              rw [hc1, Finset.mem_singleton] at this; exact this
            have hu_ne : t.mem (c.curCompBase + u.1) ≠ 0 :=
              (hci.zero_iff u).not.mpr (not_not.mpr huA)
            have hu_eq : t.mem (c.curCompBase + u.1) = res.2.1 := hu_c1.trans hlb_eq.symm
            split_ifs <;> simp_all
          · have hu0 : t.mem (c.curCompBase + u.1) = 0 := (hci.zero_iff u).mpr huA
            simp [hu0])⟩
    · have hcard2 : (A.image (fun z => t.mem (c.curCompBase + z.1))).card = 2 := by
        rw [← hci.card_eq, h2]
      obtain ⟨c1, c2, hne, hpair⟩ := Finset.card_eq_two.mp hcard2
      have hc1_mem : c1 ∈ A.image (fun z => t.mem (c.curCompBase + z.1)) := by rw [hpair]; simp
      have hc2_mem : c2 ∈ A.image (fun z => t.mem (c.curCompBase + z.1)) := by rw [hpair]; simp
      obtain ⟨u1, hu1, hcu1⟩ := Finset.mem_image.mp hc1_mem
      obtain ⟨u2, hu2, hcu2⟩ := Finset.mem_image.mp hc2_mem
      have hlb_ne : res.2.1 ≠ 0 := fun h0 => hlbl0 h0 u1 (by omega) hu1
      obtain ⟨x0, _, hx0A, hx0eq⟩ := hlbl_ex hlb_ne
      rw [hs0', hs1']
      refine ⟨Finset.card_pos.mpr ⟨x0, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hx0_ne : t.mem (c.curCompBase + x0.1) ≠ 0 :=
          (hci.zero_iff x0).not.mpr (not_not.mpr hx0A)
        rw [hform x0]; split_ifs <;> simp_all⟩, ?_⟩
      by_cases h1eq : res.2.1 = c1
      · exact Finset.card_pos.mpr ⟨u2, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hu2_ne : t.mem (c.curCompBase + u2.1) ≠ 0 :=
            (hci.zero_iff u2).not.mpr (not_not.mpr hu2)
          have hu2_ne_lb : t.mem (c.curCompBase + u2.1) ≠ res.2.1 := by
            rw [hcu2, h1eq]; exact hne.symm
          rw [hform u2]; split_ifs <;> simp_all⟩
      · exact Finset.card_pos.mpr ⟨u1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hu1_ne : t.mem (c.curCompBase + u1.1) ≠ 0 :=
            (hci.zero_iff u1).not.mpr (not_not.mpr hu1)
          have hu1_ne_lb : t.mem (c.curCompBase + u1.1) ≠ res.2.1 := by
            rw [hcu1]; exact Ne.symm h1eq
          rw [hform u1]; split_ifs <;> simp_all⟩

private def PostVP {c : PathCtx} (H : SimpleGraph (Fin c.s)) (m : Memory.State)
    (v : Fin c.s) (p : ℕ) : Prop :=
  let A : Finset (Fin c.s) := Finset.univ.filter fun u => p < H.dist v u
  let kap := m.mem (c.kappaBase + v.1 * c.s + p)
  (∃ f : Fin c.s → ℕ, CompInv H A f kap) ∧
  (kap ≤ 2 →
    (∀ u : Fin c.s, m.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) ≤ 2) ∧
    (∀ u : Fin c.s,
      m.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = 0 ↔ u ∉ A) ∧
    (∀ b < 2, m.mem (c.compSzBase + (v.1 * c.s + p) * 2 + b) =
      (Finset.univ.filter fun u : Fin c.s =>
        m.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = b + 1).card) ∧
    (∀ u (hu : u ∈ A) y (hy : y ∈ A),
      m.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) =
        m.mem (c.compLblBase + (v.1 * c.s + p) * c.s + y.1) ↔
        (H.induce (A : Set (Fin c.s))).Reachable ⟨u, hu⟩ ⟨y, hy⟩) ∧
    (kap = 0 → m.mem (c.compSzBase + (v.1 * c.s + p) * 2) = 0 ∧
      m.mem (c.compSzBase + (v.1 * c.s + p) * 2 + 1) = 0) ∧
    (kap = 1 → 0 < m.mem (c.compSzBase + (v.1 * c.s + p) * 2) ∧
      m.mem (c.compSzBase + (v.1 * c.s + p) * 2 + 1) = 0) ∧
    (kap = 2 → 0 < m.mem (c.compSzBase + (v.1 * c.s + p) * 2) ∧
      0 < m.mem (c.compSzBase + (v.1 * c.s + p) * 2 + 1)))

private theorem postVP_congr {c : PathCtx} {H : SimpleGraph (Fin c.s)}
    {m₁ m₂ : Memory.State} {v : Fin c.s} {p : ℕ}
    (hkap : m₁.mem (c.kappaBase + v.1 * c.s + p) = m₂.mem (c.kappaBase + v.1 * c.s + p))
    (hlbl : ∀ u : Fin c.s, m₁.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) =
      m₂.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1))
    (hsz : ∀ b < 2, m₁.mem (c.compSzBase + (v.1 * c.s + p) * 2 + b) =
      m₂.mem (c.compSzBase + (v.1 * c.s + p) * 2 + b))
    (hP : PostVP H m₁ v p) : PostVP H m₂ v p := by
  dsimp only [PostVP] at hP ⊢
  rw [← hkap]
  refine ⟨hP.1, fun hle => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hP.2 hle
  refine ⟨fun u => by rw [← hlbl u]; exact h1 u,
    fun u => by rw [← hlbl u]; exact h2 u,
    fun b hb => by
      rw [← hsz b hb, h3 b hb]; congr 1; ext u; simp [hlbl u],
    fun u hu y hy => by rw [← hlbl u, ← hlbl y]; exact h4 u hu y hy,
    fun h0 => by
      have hsz0 := hsz 0 (by omega); rw [Nat.add_zero] at hsz0
      have := h5 h0
      rw [← hsz0, ← hsz 1 (by omega)]; exact this,
    fun h1' => by
      have hsz0 := hsz 0 (by omega); rw [Nat.add_zero] at hsz0
      have := h6 h1'
      rw [← hsz0, ← hsz 1 (by omega)]; exact this,
    fun h2' => by
      have hsz0 := hsz 0 (by omega); rw [Nat.add_zero] at hsz0
      have := h7 h2'
      rw [← hsz0, ← hsz 1 (by omega)]; exact this⟩

private theorem componentsProg_center_spec {c : PathCtx} (H : SimpleGraph (Fin c.s))
    [DecidableRel H.Adj] (hH : H.Connected) (hdisj : c.adjBase + c.s * c.s ≤ c.wsBase)
    (v : Fin c.s) (t : Memory.State)
    (hadj_t : HoldsAdj H c.adjBase t.mem)
    (hdist_t : ∀ a b : Fin c.s, t.mem (c.distBase + a.1 * c.s + b.1) = H.dist a b) :
    let t' := (Memory.spec 0).clientState t (sweepCenterStep (c, v.1))
    t'.frontier = t.frontier ∧
      (∀ a, (a < c.curCompBase ∨ c.reqBase ≤ a) → t'.mem a = t.mem a) ∧
      (∀ (v' : Fin c.s) (p' : ℕ), v' ≠ v → p' < c.s →
        t'.mem (c.kappaBase + v'.1 * c.s + p') = t.mem (c.kappaBase + v'.1 * c.s + p') ∧
        (∀ u : Fin c.s, t'.mem (c.compLblBase + (v'.1 * c.s + p') * c.s + u.1) =
          t.mem (c.compLblBase + (v'.1 * c.s + p') * c.s + u.1)) ∧
        (∀ b < 2, t'.mem (c.compSzBase + (v'.1 * c.s + p') * 2 + b) =
          t.mem (c.compSzBase + (v'.1 * c.s + p') * 2 + b))) ∧
      (∀ p, 1 ≤ p → p < c.s → PostVP H t' v p) := by
    have hfill := fillRangeProg_spec c.curCompBase 0 c.s t
    set t0 := (Memory.spec 0).clientState t (fillRangeProg ((c.curCompBase, 0), c.s))
    have hA_top : (Finset.univ.filter fun x : Fin c.s => (c.s - 1) + 1 < H.dist v x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      have hlt : H.dist v x < c.s := by
        obtain ⟨p, hp, hlen⟩ := (hH v x).exists_path_of_dist
        have hnd := hp.support_nodup.length_le_card
        rw [Walk.length_support, Fintype.card_fin] at hnd
        omega
      omega
    have hci0 : CompInv H (Finset.univ.filter fun x => (c.s - 1) + 1 < H.dist v x)
        (fun x => t0.mem (c.curCompBase + x.1)) 0 := by
      rw [hA_top]
      have hfun : (fun x : Fin c.s => t0.mem (c.curCompBase + x.1)) = fun _ => 0 :=
        funext fun x => hfill.2.1 x.1 x.2
      rw [hfun]
      exact compInv_empty H
    have hframe0 : ∀ a, (a < c.curCompBase ∨ c.curCompBase + c.s ≤ a) → t0.mem a = t.mem a :=
      hfill.2.2
    have hloopP := iterate_invariant_of sweepPStep (c, v.1)
      (fun rem (q : ℕ × ℕ) m => q.1 = rem ∧ rem < c.s ∧ m.frontier = t0.frontier ∧
        CompInv H (Finset.univ.filter fun x => q.1 + 1 < H.dist v x)
          (fun x => m.mem (c.curCompBase + x.1)) q.2 ∧
        (∀ a, (a < c.curCompBase ∨ c.reqBase ≤ a) → m.mem a = t.mem a) ∧
        (∀ (v' : Fin c.s) (p' : ℕ), p' < c.s → (v' ≠ v ∨ q.1 < p') →
          (v' ≠ v →
            m.mem (c.kappaBase + v'.1 * c.s + p') = t.mem (c.kappaBase + v'.1 * c.s + p') ∧
            (∀ u : Fin c.s, m.mem (c.compLblBase + (v'.1 * c.s + p') * c.s + u.1) =
              t.mem (c.compLblBase + (v'.1 * c.s + p') * c.s + u.1)) ∧
            (∀ b < 2, m.mem (c.compSzBase + (v'.1 * c.s + p') * 2 + b) =
              t.mem (c.compSzBase + (v'.1 * c.s + p') * 2 + b)))) ∧
        (∀ p', q.1 < p' → p' < c.s → PostVP H m v p'))
      (fun rem q m ⟨hq1, hrem, hfr, hci, hframe, hother, hdoneP⟩ => by
        rcases q with ⟨p0, nc0⟩
        dsimp only at hq1 hci hother hdoneP ⊢
        have hp1 : 1 ≤ p0 := by omega
        have hp2 : p0 < c.s := by omega
        have hadj_m : HoldsAdj H c.adjBase m.mem := fun a b => by
          have hlt : a.1 * c.s + b.1 < c.s * c.s := List.mul_add_lt_sq a.2 b.2
          rw [hframe _ (Or.inl (by have := c.layout_spec; omega))]
          exact hadj_t a b
        have hdist_m : ∀ a b : Fin c.s, m.mem (c.distBase + a.1 * c.s + b.1) = H.dist a b :=
          fun a b => by
            have hlt : a.1 * c.s + b.1 < c.s * c.s := List.mul_add_lt_sq a.2 b.2
            rw [hframe _ (Or.inl (by have := c.layout_spec; omega))]
            exact hdist_t a b
        have hci_next := componentsProg_activate_layer H hdisj v p0 nc0 m hadj_m hdist_m hci
        have hnc_le : nc0 + inactiveCount c m.mem ≤ c.s := compInv_add_inactiveCount_le hci
        have hpr := sweepPStep_preserves (p := p0) v.2 hp1 hp2 hnc_le
        have hact_frame : ∀ a, (a < c.curCompBase ∨ c.curCompBase + c.s ≤ a) →
            ((Memory.spec 0).clientState m
              (iterate activateUStep (c, v.1, p0) c.s (0, nc0))).mem a = m.mem a := by
          have hinvA := iterate_invariant_of activateUStep (c, v.1, p0)
            (fun remA (qA : ℕ × ℕ) uA => qA.1 + remA = c.s ∧
              qA.2 + inactiveCount c uA.mem ≤ c.s ∧
              ∀ a, (a < c.curCompBase ∨ c.curCompBase + c.s ≤ a) → uA.mem a = m.mem a)
            (fun remA qA uA ⟨hsA, hqA, hfA⟩ => by
              rcases qA with ⟨a1, a2⟩
              dsimp only at hsA hqA ⊢
              have hpA := activateUStep_preserves (v := v.1) (p := p0) (by omega : a1 < c.s) hqA
              exact ⟨by rw [hpA.1]; omega, hpA.2.2.1,
                fun a ha => (hpA.2.2.2.1 a ha).trans (hfA a ha)⟩)
            (n := c.s) (a := (0, nc0)) (s := m) ⟨Nat.zero_add _, hnc_le, fun _ _ => rfl⟩
          exact hinvA.2.2
        have hsnap_other : ∀ (tK : Memory.State) (a : ℕ),
            (a < c.compLblBase + (v.1 * c.s + p0) * c.s ∨
             c.compLblBase + (v.1 * c.s + p0) * c.s + c.s ≤ a) →
            ((Memory.spec 0).clientState tK
              (iterate snapshotUStep (c, v.1, p0) c.s (0, 0, 0, 0))).mem a = tK.mem a := by
          intro tK
          have hinvS := iterate_invariant_of snapshotUStep (c, v.1, p0)
            (fun remS (qS : ℕ × ℕ × ℕ × ℕ) uS => qS.1 + remS = c.s ∧
              ∀ a, (a < c.compLblBase + (v.1 * c.s + p0) * c.s ∨
                c.compLblBase + (v.1 * c.s + p0) * c.s + c.s ≤ a) → uS.mem a = tK.mem a)
            (fun remS qS uS ⟨hsS, hfS⟩ => by
              have hev := snapshotUStep_eval c v.1 p0 qS.1 qS.2.1 qS.2.2.1 qS.2.2.2 uS
              dsimp only at hev
              split_ifs at hev <;>
                (rw [hev.1, hev.2]; dsimp only
                 exact ⟨by omega, fun a ha => by
                   rw [Function.update_of_ne (by omega)]; exact hfS a ha⟩))
            (n := c.s) (a := (0, 0, 0, 0)) (s := tK) ⟨Nat.zero_add _, fun _ _ => rfl⟩
          exact hinvS.2
        set rA := (Memory.spec 0).clientResult m (iterate activateUStep (c, v.1, p0) c.s (0, nc0))
        set mA := (Memory.spec 0).clientState m (iterate activateUStep (c, v.1, p0) c.s (0, nc0))
        set mK : Memory.State :=
          ⟨Function.update mA.mem (c.kappaBase + v.1 * c.s + p0) rA.2, mA.frontier⟩
        set m' := (Memory.spec 0).clientState m (sweepPStep ((c, v.1), (p0, nc0)))
        have hsweep := sweepPStep_eval c v.1 p0 nc0 m
        dsimp only at hsweep
        have hres_eq :
            (Memory.spec 0).clientResult m (sweepPStep ((c, v.1), (p0, nc0))) = (p0 - 1, rA.2) :=
          hsweep.1
        have hm'_cur :
            ∀ x : Fin c.s, m'.mem (c.curCompBase + x.1) = mA.mem (c.curCompBase + x.1) := by
          intro x
          have hkap_ne : c.curCompBase + x.1 ≠ c.kappaBase + v.1 * c.s + p0 := by
            have := c.layout_spec; omega
          change ((Memory.spec 0).clientState m (sweepPStep ((c, v.1), (p0, nc0)))).mem _ = _
          rw [hsweep.2]
          split_ifs
          · dsimp only
            rw [Function.update_of_ne (by have := c.layout_spec; omega),
              Function.update_of_ne (by have := c.layout_spec; omega),
              hsnap_other mK _ (Or.inl (by have := c.layout_spec; omega))]
            exact Function.update_of_ne hkap_ne _ _
          · exact Function.update_of_ne hkap_ne _ _
        have hcell_other : ∀ (v' : Fin c.s) (p' : ℕ), p' < c.s → (v' ≠ v ∨ p' ≠ p0) →
            m'.mem (c.kappaBase + v'.1 * c.s + p') = m.mem (c.kappaBase + v'.1 * c.s + p') ∧
            (∀ u : Fin c.s, m'.mem (c.compLblBase + (v'.1 * c.s + p') * c.s + u.1) =
              m.mem (c.compLblBase + (v'.1 * c.s + p') * c.s + u.1)) ∧
            (∀ b < 2, m'.mem (c.compSzBase + (v'.1 * c.s + p') * 2 + b) =
              m.mem (c.compSzBase + (v'.1 * c.s + p') * 2 + b)) := by
          intro v' p' hp' hne_vp
          have hpair_ne : v'.1 * c.s + p' ≠ v.1 * c.s + p0 := by
            intro h
            have h1 : v'.1 = v.1 := by
              have hdiv := congrArg (· / c.s) h
              rw [mul_comm v'.1 c.s, mul_comm v.1 c.s, Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt hp', Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp2] at hdiv
              omega
            have h2 : p' = p0 := by rw [h1] at h; omega
            rcases hne_vp with hvne | hpne
            · exact hvne (Fin.ext h1)
            · exact hpne h2
          have hlbl_out : ∀ u : Fin c.s,
              c.compLblBase + (v'.1 * c.s + p') * c.s + u.1 <
                c.compLblBase + (v.1 * c.s + p0) * c.s ∨
              c.compLblBase + (v.1 * c.s + p0) * c.s + c.s ≤
                c.compLblBase + (v'.1 * c.s + p') * c.s + u.1 := fun u => by
            rcases Nat.lt_or_gt_of_ne hpair_ne with hlt | hgt
            · left
              have : (v'.1 * c.s + p' + 1) * c.s ≤ (v.1 * c.s + p0) * c.s :=
                Nat.mul_le_mul_right c.s hlt
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            · right
              have : (v.1 * c.s + p0 + 1) * c.s ≤ (v'.1 * c.s + p') * c.s :=
                Nat.mul_le_mul_right c.s hgt
              rw [Nat.add_mul, Nat.one_mul] at this; omega
          have hkap_lt_lbl : c.kappaBase + v'.1 * c.s + p' < c.compLblBase := by
            have := List.mul_add_lt_sq v'.2 hp'
            have := c.layout_spec; omega
          have hlbl_lt_sz : ∀ u : Fin c.s,
              c.compLblBase + (v'.1 * c.s + p') * c.s + u.1 < c.compSzBase := fun u => by
            have h1 := List.mul_add_lt_sq v'.2 hp'
            have h2 := Nat.mul_le_mul_right c.s h1
            rw [Nat.succ_mul] at h2
            have := c.layout_spec; omega
          have hsz_ge_lbl : ∀ b < 2,
              c.compLblBase + (v.1 * c.s + p0) * c.s + c.s ≤
                c.compSzBase + (v'.1 * c.s + p') * 2 + b := fun b _ => by
            have h1 := List.mul_add_lt_sq v.2 hp2
            have h2 := Nat.mul_le_mul_right c.s h1
            rw [Nat.succ_mul] at h2
            have := c.layout_spec; omega
          have hm'_rw : m' = if rA.2 ≤ 2 then
              ⟨Function.update
                (Function.update ((Memory.spec 0).clientState mK
                  (iterate snapshotUStep (c, v.1, p0) c.s (0, 0, 0, 0))).mem
                  (c.compSzBase + (v.1 * c.s + p0) * 2)
                  ((Memory.spec 0).clientResult mK
                    (iterate snapshotUStep (c, v.1, p0) c.s (0, 0, 0, 0))).2.2.1)
                (c.compSzBase + (v.1 * c.s + p0) * 2 + 1)
                ((Memory.spec 0).clientResult mK
                  (iterate snapshotUStep (c, v.1, p0) c.s (0, 0, 0, 0))).2.2.2,
                ((Memory.spec 0).clientState mK
                  (iterate snapshotUStep (c, v.1, p0) c.s (0, 0, 0, 0))).frontier⟩
            else mK := hsweep.2
          rw [hm'_rw]
          split_ifs
          · dsimp only
            refine ⟨?_, fun u => ?_, fun b hb => ?_⟩
            · rw [Function.update_of_ne (by have := c.layout_spec; omega),
                Function.update_of_ne (by have := c.layout_spec; omega),
                hsnap_other mK _ (Or.inl (by omega))]
              change Function.update mA.mem (c.kappaBase + v.1 * c.s + p0) rA.2 _ = _
              rw [Function.update_of_ne (by omega)]
              exact hact_frame _ (Or.inr (by have := c.layout_spec; omega))
            · have hlu := hlbl_lt_sz u
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                hsnap_other mK _ (hlbl_out u)]
              change Function.update mA.mem (c.kappaBase + v.1 * c.s + p0) rA.2 _ = _
              rw [Function.update_of_ne (by
                have := List.mul_add_lt_sq v.2 hp2; have := c.layout_spec; omega)]
              exact hact_frame _ (Or.inr (by have := c.layout_spec; omega))
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                hsnap_other mK _ (Or.inr (hsz_ge_lbl b hb))]
              change Function.update mA.mem (c.kappaBase + v.1 * c.s + p0) rA.2 _ = _
              rw [Function.update_of_ne (by
                have := List.mul_add_lt_sq v.2 hp2; have := c.layout_spec; omega)]
              exact hact_frame _ (Or.inr (by have := c.layout_spec; omega))
          · dsimp only [mK]
            refine ⟨?_, fun u => ?_, fun b hb => ?_⟩
            · rw [Function.update_of_ne (by omega)]
              exact hact_frame _ (Or.inr (by have := c.layout_spec; omega))
            · rw [Function.update_of_ne (by
                have := List.mul_add_lt_sq v.2 hp2; have := c.layout_spec; omega)]
              exact hact_frame _ (Or.inr (by have := c.layout_spec; omega))
            · rw [Function.update_of_ne (by
                have := List.mul_add_lt_sq v.2 hp2; have := c.layout_spec; omega)]
              exact hact_frame _ (Or.inr (by have := c.layout_spec; omega))
        have hPost_cur : PostVP H m' v p0 := by
          have hkap_m' : m'.mem (c.kappaBase + v.1 * c.s + p0) = rA.2 := by
            have hkap_lt : c.kappaBase + v.1 * c.s + p0 < c.compLblBase := by
              have := List.mul_add_lt_sq v.2 hp2; have := c.layout_spec; omega
            change ((Memory.spec 0).clientState m (sweepPStep ((c, v.1), (p0, nc0)))).mem _ = _
            rw [hsweep.2]
            split_ifs
            · dsimp only
              rw [Function.update_of_ne (by have := c.layout_spec; omega),
                Function.update_of_ne (by have := c.layout_spec; omega),
                hsnap_other mK _ (Or.inl (by omega))]
              exact Function.update_self _ _ _
            · exact Function.update_self _ _ _
          dsimp only [PostVP]
          rw [hkap_m']
          refine ⟨⟨fun x => mA.mem (c.curCompBase + x.1), hci_next⟩, fun hle2 => ?_⟩
          have hciK : CompInv H (Finset.univ.filter fun u => p0 < H.dist v u)
              (fun u => mK.mem (c.curCompBase + u.1)) rA.2 := by
            have heq : (fun u : Fin c.s => mK.mem (c.curCompBase + u.1)) =
                fun u => mA.mem (c.curCompBase + u.1) := funext fun u =>
              Function.update_of_ne (by have := c.layout_spec; omega) _ _
            rw [heq]; exact hci_next
          have hspS := componentsProg_snapshot_spec H v p0 rA.2
            (Finset.univ.filter fun u => p0 < H.dist v u) mK hle2 hciK
          set rS :=
            (Memory.spec 0).clientResult mK (iterate snapshotUStep (c, v.1, p0) c.s (0, 0, 0, 0))
          set mS :=
            (Memory.spec 0).clientState mK (iterate snapshotUStep (c, v.1, p0) c.s (0, 0, 0, 0))
          have hm'_eq : m' = ⟨Function.update
              (Function.update mS.mem (c.compSzBase + (v.1 * c.s + p0) * 2) rS.2.2.1)
              (c.compSzBase + (v.1 * c.s + p0) * 2 + 1) rS.2.2.2, mS.frontier⟩ := by
            simpa only [m', mS, rS, mK, mA, rA, hle2, ↓reduceIte] using hsweep.2
          have hlbl_eq : ∀ u : Fin c.s,
              m'.mem (c.compLblBase + (v.1 * c.s + p0) * c.s + u.1) =
                mS.mem (c.compLblBase + (v.1 * c.s + p0) * c.s + u.1) := fun u => by
            have h1 := List.mul_add_lt_sq v.2 hp2
            have h2 := Nat.mul_le_mul_right c.s h1
            rw [Nat.succ_mul] at h2
            rw [hm'_eq]
            dsimp only
            rw [Function.update_of_ne (by have := c.layout_spec; omega),
              Function.update_of_ne (by have := c.layout_spec; omega)]
          have hsz0_eq : m'.mem (c.compSzBase + (v.1 * c.s + p0) * 2) = rS.2.2.1 := by
            rw [hm'_eq]; dsimp only
            rw [Function.update_of_ne (by omega), Function.update_self]
          have hsz1_eq : m'.mem (c.compSzBase + (v.1 * c.s + p0) * 2 + 1) = rS.2.2.2 := by
            rw [hm'_eq]; dsimp only; exact Function.update_self _ _ _
          refine ⟨fun u => by rw [hlbl_eq u]; exact hspS.1 u,
            fun u => by rw [hlbl_eq u]; exact hspS.2.1 u,
            fun b hb => ?_,
            fun u hu y hy => by rw [hlbl_eq u, hlbl_eq y]; exact hspS.2.2.2.2.1 u hu y hy,
            fun h0 => by rw [hsz0_eq, hsz1_eq]; exact hspS.2.2.2.2.2.1 h0,
            fun h1 => by rw [hsz0_eq, hsz1_eq]; exact hspS.2.2.2.2.2.2.1 h1,
            fun h2 => by rw [hsz0_eq, hsz1_eq]; exact hspS.2.2.2.2.2.2.2 h2⟩
          have hfilt : (Finset.univ.filter fun u : Fin c.s =>
              m'.mem (c.compLblBase + (v.1 * c.s + p0) * c.s + u.1) = b + 1) =
              (Finset.univ.filter fun u : Fin c.s =>
                mS.mem (c.compLblBase + (v.1 * c.s + p0) * c.s + u.1) = b + 1) := by
            ext u; simp [hlbl_eq u]
          rw [hfilt]
          rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
          · rw [Nat.add_zero, hsz0_eq]; exact hspS.2.2.1
          · rw [hsz1_eq]; exact hspS.2.2.2.1
        rw [hres_eq]
        have hci_fin : CompInv H (Finset.univ.filter fun x => p0 - 1 + 1 < H.dist v x)
            (fun x => m'.mem (c.curCompBase + x.1)) rA.2 := by
          rw [show p0 - 1 + 1 = p0 by omega]
          have hfun : (fun x : Fin c.s => m'.mem (c.curCompBase + x.1)) =
              fun x => mA.mem (c.curCompBase + x.1) := funext hm'_cur
          rw [hfun]; exact hci_next
        refine ⟨by omega, by omega, hpr.2.1.trans hfr, hci_fin,
          fun a ha => (hpr.2.2.2.1 a ha).trans (hframe a ha),
          fun v' p' hp' _ hvne => ?_, fun p' hp1' hp2' => ?_⟩
        · have hc := hcell_other v' p' hp' (Or.inl hvne)
          have ho := hother v' p' hp' (Or.inl hvne) hvne
          exact ⟨hc.1.trans ho.1, fun u => (hc.2.1 u).trans (ho.2.1 u),
            fun b hb => (hc.2.2 b hb).trans (ho.2.2 b hb)⟩
        · rcases eq_or_ne p' p0 with rfl | hne
          · exact hPost_cur
          · have hc := hcell_other v p' hp2' (Or.inr hne)
            exact postVP_congr hc.1.symm (fun u => (hc.2.1 u).symm)
              (fun b hb => (hc.2.2 b hb).symm) (hdoneP p' (by omega) hp2'))
      (n := c.s - 1) (a := (c.s - 1, 0)) (s := t0)
      ⟨rfl, by have ⟨v0⟩ := hH.nonempty; have := v0.2; omega, rfl, hci0,
        fun a ha => hframe0 a (by
          rcases ha with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by have := c.layout_spec; omega)),
        fun v' p' hp' _ _ => ⟨hframe0 _ (Or.inr (by have := c.layout_spec; omega)),
          fun u => hframe0 _ (Or.inr (by have := c.layout_spec; omega)),
          fun b _ => hframe0 _ (Or.inr (by have := c.layout_spec; omega))⟩,
        fun p' h1 h2 => by omega⟩
    rw [(sweepCenterStep_eval c v.1 t).2]
    have hq0 : ((Memory.spec 0).clientResult t0
        (iterate sweepPStep (c, v.1) (c.s - 1) (c.s - 1, 0))).1 = 0 := hloopP.1
    refine ⟨hloopP.2.2.1.trans hfill.1, hloopP.2.2.2.2.1,
      fun v' p' hvne hp' => hloopP.2.2.2.2.2.1 v' p' hp' (Or.inl hvne) hvne,
      fun p hp1 hp2 => hloopP.2.2.2.2.2.2 p (by omega) hp2⟩

/-- **Full specification of Phase 2 (`componentsProg`)**: on a connected graph `H` on `Fin c.s`
whose adjacency matrix and exact all-pairs distances reside in `c.adjBase` and `c.distBase`,
`componentsProg c` leaves:
1. `kappa[v, p]` equal to the number of residual components of `H[V \ B_H(v, p)]`,
2. whenever `kappa[v, p] ≤ 2`, canonical labels `compLbl[v, p, u] ∈ {0, 1, 2}` and component
   sizes `compSz[v, p, 0..1]` for all `v : Fin c.s`, `1 ≤ p < c.s`, and
3. all cells outside `[c.curCompBase, c.reqBase)` and the frontier preserved. -/
theorem componentsProg_spec {c : PathCtx} (H : SimpleGraph (Fin c.s)) [DecidableRel H.Adj]
    (hH : H.Connected) (hdisj : c.adjBase + c.s * c.s ≤ c.wsBase) {s : Memory.State}
    (hadj : HoldsAdj H c.adjBase s.mem)
    (hdist : ∀ u v : Fin c.s, s.mem (c.distBase + u.1 * c.s + v.1) = H.dist u v) :
    let s' := (Memory.spec 0).clientState s (componentsProg c)
    s'.frontier = s.frontier ∧
      (∀ a, (a < c.curCompBase ∨ c.reqBase ≤ a) → s'.mem a = s.mem a) ∧
      ∀ (v : Fin c.s) (p : ℕ), 1 ≤ p → p < c.s →
        let A : Finset (Fin c.s) := Finset.univ.filter fun u => p < H.dist v u
        let kap := s'.mem (c.kappaBase + v.1 * c.s + p)
        (∃ f : Fin c.s → ℕ, CompInv H A f kap) ∧
        (kap ≤ 2 →
          (∀ u : Fin c.s, s'.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) ≤ 2) ∧
          (∀ u : Fin c.s,
            s'.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = 0 ↔ u ∉ A) ∧
          (∀ b < 2, s'.mem (c.compSzBase + (v.1 * c.s + p) * 2 + b) =
            (Finset.univ.filter fun u : Fin c.s =>
              s'.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = b + 1).card) ∧
          (∀ u (hu : u ∈ A) y (hy : y ∈ A),
            s'.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) =
              s'.mem (c.compLblBase + (v.1 * c.s + p) * c.s + y.1) ↔
              (H.induce (A : Set (Fin c.s))).Reachable ⟨u, hu⟩ ⟨y, hy⟩) ∧
          (kap = 0 → s'.mem (c.compSzBase + (v.1 * c.s + p) * 2) = 0 ∧
            s'.mem (c.compSzBase + (v.1 * c.s + p) * 2 + 1) = 0) ∧
          (kap = 1 → 0 < s'.mem (c.compSzBase + (v.1 * c.s + p) * 2) ∧
            s'.mem (c.compSzBase + (v.1 * c.s + p) * 2 + 1) = 0) ∧
          (kap = 2 → 0 < s'.mem (c.compSzBase + (v.1 * c.s + p) * 2) ∧
            0 < s'.mem (c.compSzBase + (v.1 * c.s + p) * 2 + 1))) := by
  have houter := iterate_invariant_of sweepCenterStep c
    (fun rem (v : ℕ) m => v + rem = c.s ∧ m.frontier = s.frontier ∧
      (∀ a, (a < c.curCompBase ∨ c.reqBase ≤ a) → m.mem a = s.mem a) ∧
      ∀ (u : Fin c.s), u.1 < v → ∀ p, 1 ≤ p → p < c.s → PostVP H m u p)
    (fun rem v m ⟨hsum, hfr, hframe, hdone⟩ => by
      have hv : v < c.s := by omega
      let vf : Fin c.s := ⟨v, hv⟩
      have hadj_m : HoldsAdj H c.adjBase m.mem := fun a b => by
        have hlt := List.mul_add_lt_sq a.2 b.2
        rw [hframe _ (Or.inl (by have := c.layout_spec; omega))]
        exact hadj a b
      have hdist_m : ∀ a b : Fin c.s, m.mem (c.distBase + a.1 * c.s + b.1) = H.dist a b :=
        fun a b => by
          have hlt := List.mul_add_lt_sq a.2 b.2
          rw [hframe _ (Or.inl (by have := c.layout_spec; omega))]
          exact hdist a b
      have hcs := componentsProg_center_spec H hH hdisj vf m hadj_m hdist_m
      have hres : (Memory.spec 0).clientResult m (sweepCenterStep (c, v)) = v + 1 :=
        (sweepCenterStep_eval c v m).1
      rw [hres]
      refine ⟨by omega, hcs.1.trans hfr, fun a ha => (hcs.2.1 a ha).trans (hframe a ha),
        fun u hu p hp1 hp2 => ?_⟩
      rcases eq_or_ne u.1 v with heq | hne
      · have huf : u = vf := Fin.ext heq; rw [huf]; exact hcs.2.2.2 p hp1 hp2
      · have hne' : u ≠ vf := fun h => hne (congrArg Fin.val h)
        have ho := hcs.2.2.1 u p hne' hp2
        exact postVP_congr ho.1.symm (fun z => (ho.2.1 z).symm)
          (fun b hb => (ho.2.2 b hb).symm) (hdone u (by omega) p hp1 hp2))
    (n := c.s) (a := 0) (s := s)
    ⟨Nat.zero_add _, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  change let s' := (Memory.spec 0).clientState s (componentsProg c); _
  rw [componentsProg_eval]
  exact ⟨houter.2.1, houter.2.2.1, fun v p hp1 hp2 => houter.2.2.2 v (by omega) p hp1 hp2⟩



end ComponentsSpec

end Papers.arxiv_2605_20526
