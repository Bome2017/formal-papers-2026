module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, John Iacono, Eva
   Rotenberg, Daniel Rutschmann, "Near-Optimal Working-Set Heaps and Dijkstra on Pointer
   Machines", arXiv:2604.24134, https://arxiv.org/abs/2604.24134. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24134.WorkingSetPush

/-!
# Working-Set Heap Global Rebuild Verification

Verifies `wsRebuildCode` (`wp_wsRebuildCode`): when `M.deficitNodes ≠ []` (so `L > 2 * n`), Pass 1
extracts the `n` live nodes of `M.chron` in oldest-to-newest order, Pass 2 resets the core in-place
via `wsInitCoreCode`, and Pass 3 re-inserts the exact same `n` data-node addresses via
`wp_wsInsertExistingCode`, restoring `L = n`, `surplus = n`, `deficit = []`, and full `WSRep` with
non-positive amortized cost `t + M'.potential ≤ M.potential` (`Δ(t + Φ) ≤ 0`), while preserving
`wsScratch[fScrTargetX]` and `wsScratch[fWsVal]` for `wsDecreaseKeyCode`.

## Main results

* `Papers.arxiv_2604_24134.wp_wsRebuildCode`: weakest-precondition specification of
  `wsRebuildCode` on full `WSRep` when `M.deficitNodes ≠ []`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine WorkingSetPM IndexTreePM IndexStructPM UFPM FibPM

section WSRebuild

variable {α : Type} [LinearOrder α]

/-- A subsequence of a strictly `R`-ordered list is strictly `R`-ordered. -/
private theorem sublist_strict_rel {R : ℕ → ℕ → Prop} :
    ∀ {l₁ l₂ : List ℕ}, l₁.Sublist l₂ →
      (∀ p q (hp : p < l₂.length) (hq : q < l₂.length), p < q → R (l₂[p]'hp) (l₂[q]'hq)) →
      ∀ p q (hp : p < l₁.length) (hq : q < l₁.length), p < q → R (l₁[p]'hp) (l₁[q]'hq)
  | _, _, .slnil, _, _, _, hp, _, _ => by simp at hp
  | _, _, .cons a hsub, hdec, p, q, hp, hq, hpq =>
    sublist_strict_rel hsub (fun p' q' hp' hq' hpq' =>
      hdec (p' + 1) (q' + 1) (by simpa using hp') (by simpa using hq') (by omega))
      p q hp hq hpq
  | _, _, .cons_cons a (l₁ := l₁') hsub, hdec, p, q, hp, hq, hpq => by
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q' =>
        have hq' : q' < l₁'.length := by simpa using hq
        have hmem_get : ∀ {xs ys : List ℕ}, xs.Sublist ys → ∀ i (hi : i < xs.length),
            ∃ j, ∃ hj : j < ys.length, ys[j]'hj = xs[i]'hi := fun h i hi =>
          List.getElem_of_mem (h.subset (List.getElem_mem hi))
        obtain ⟨j, hj, hjeq⟩ := hmem_get hsub q' hq'
        have h0 := hdec 0 (j + 1) (by simp) (by simpa using hj) (by omega)
        simpa [hjeq] using h0
    | succ p' =>
      cases q with
      | zero => omega
      | succ q' =>
        exact sublist_strict_rel hsub (fun p0 q0 hp0 hq0 hpq0 =>
          hdec (p0 + 1) (q0 + 1) (by simpa using hp0) (by simpa using hq0) (by omega))
          p' q' (by simpa using hp) (by simpa using hq) (by omega)

/-- Pass 1 loop of `wsRebuildCode`: traverses `rem` via `fChronNext`, filtering live nodes
(`heapPtr _ _ fAlive ≠ none`) and prepending them onto `acc` (reversing their order). -/
private theorem wp_wsRebuildPass1 (wsHdr : ℕ) :
    ∀ (rem acc : List ℕ) (x : State (cmpModel α) pmLayout),
      x.ptr rWsNull = none →
      x.ptr rWsHdr = some wsHdr →
      x.ptr rWsTmp0 = rem.head? →
      x.ptr rWsTmp1 = acc.head? →
      LinkedList x.heap fChronNext rem.head? rem →
      LinkedList x.heap fChronNext acc.head? acc →
      (rem ++ acc).Nodup →
      WP (Cslib.Program.Code.loopUntil (Test.ptrEq rWsTmp0 rWsNull) pm[
          rWsTmp2 ← rWsTmp0[fChronNext];
          rWsTmp3 ← rWsTmp0[fAlive];
          if rWsTmp3 ≠ rWsNull then [
            rWsTmp0[fChronNext] ← rWsTmp1;
            rWsTmp1 ← rWsTmp0 ];
          rWsTmp0 ← rWsTmp2 ]) x fun y t =>
        let res := (rem.filter fun a => (heapPtr x.heap a fAlive).isSome).reverse ++ acc
        t ≤ 9 * rem.length + 1 ∧
        y.heap.length = x.heap.length ∧
        y.ptr rWsNull = none ∧
        y.ptr rWsHdr = some wsHdr ∧
        y.ptr rWsTmp1 = res.head? ∧
        LinkedList y.heap fChronNext res.head? res ∧
        (∀ b f, f ≠ fChronNext → heapPtr y.heap b f = heapPtr x.heap b f) ∧
        (∀ b df, heapData y.heap b df = heapData x.heap b df) ∧
        (∀ b, b ∉ rem → y.heap[b]? = x.heap[b]?) := by
  intro rem
  induction rem with
  | nil =>
    intro acc x hnull hhdr htmp0 htmp1 _ hacc_ll _
    refine Cslib.Program.WP.loopUntil_exit
      (by change x.ptr rWsTmp0 = x.ptr rWsNull; rw [htmp0, hnull]; rfl) ?_
    refine ⟨by omega, rfl, hnull, hhdr, by simpa using htmp1, by simpa using hacc_ll,
      fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons a rem' ih =>
    intro acc x hnull hhdr htmp0 htmp1 hrem_ll hacc_ll hnd
    obtain ⟨_, ha_lt, hrem'_ll⟩ := hrem_ll.uncons
    have ha_next : heapPtr x.heap a fChronNext = rem'.head? := hrem'_ll.head?_eq
    have hnd_c := List.nodup_cons.mp (by simpa using hnd : (a :: (rem' ++ acc)).Nodup)
    have ha_nrem' : a ∉ rem' := fun h => hnd_c.1 (List.mem_append_left _ h)
    have ha_nacc : a ∉ acc := fun h => hnd_c.1 (List.mem_append_right _ h)
    refine Cslib.Program.WP.loopUntil_iter
      (by change x.ptr rWsTmp0 ≠ x.ptr rWsNull; rw [htmp0, hnull]; simp) ?_
    refine WP_seq_loadPtr_val (a := a) (v := rem'.head?) htmp0 ha_lt ha_next ?_
    refine WP_seq_loadPtr_val (a := a) (v := heapPtr x.heap a fAlive)
      ((ptr_setPtr_ne (by decide)).trans htmp0) (by simp [State.heap_setPtr, ha_lt])
      (by simp [State.heap_setPtr]) ?_
    set s0 := (x.setPtr rWsTmp2 rem'.head?).setPtr rWsTmp3 (heapPtr x.heap a fAlive)
    have hs0_heap : s0.heap = x.heap := rfl
    have hs0_null : s0.ptr rWsNull = none := by
      simp only [s0]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hnull
    have hs0_hdr : s0.ptr rWsHdr = some wsHdr := by
      simp only [s0]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hhdr
    have hs0_tmp0 : s0.ptr rWsTmp0 = some a := by
      simp only [s0]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact htmp0
    have hs0_tmp1 : s0.ptr rWsTmp1 = acc.head? := by
      simp only [s0]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact htmp1
    have hs0_tmp2 : s0.ptr rWsTmp2 = rem'.head? := by
      simp only [s0]; rw [ptr_setPtr_ne (by decide), ptr_setPtr_self]
    have hs0_tmp3 : s0.ptr rWsTmp3 = heapPtr x.heap a fAlive := ptr_setPtr_self
    cases hal : heapPtr x.heap a fAlive with
    | none =>
      have hbr : WP (.branch (.ptrEq rWsTmp3 rWsNull) .skip
          (pm[ rWsTmp0[fChronNext] ← rWsTmp1; rWsTmp1 ← rWsTmp0 ])) s0
          (fun s1 t1 => t1 = 1 ∧ s1 = s0) :=
        Cslib.Program.WP.branch_pos
          (by change s0.ptr rWsTmp3 = s0.ptr rWsNull; rw [hs0_tmp3, hal, hs0_null])
          (Cslib.Program.WP.skip ⟨rfl, rfl⟩)
      refine WP_seq_bind hbr ?_
      rintro s1 t1 ⟨ht1, rfl⟩
      refine WP_movePtr_val (v := rem'.head?) hs0_tmp2 ?_
      have hrem'_ll' : LinkedList x.heap fChronNext rem'.head? rem' := by
        rwa [← hrem'_ll.head?_eq]
      refine (ih acc (s0.setPtr rWsTmp0 rem'.head?)
        ((ptr_setPtr_ne (by decide)).trans hs0_null)
        ((ptr_setPtr_ne (by decide)).trans hs0_hdr)
        ptr_setPtr_self
        ((ptr_setPtr_ne (by decide)).trans hs0_tmp1)
        (by simpa [State.heap_setPtr, hs0_heap] using hrem'_ll')
        (by simpa [State.heap_setPtr, hs0_heap] using hacc_ll)
        hnd_c.2).mono ?_
      rintro y t2 ⟨ht2, hylen, hynull, hyhdr, hytmp1, hyll, hyfld, hydat, hyoth⟩
      simp only [State.heap_setPtr, hs0_heap] at hylen hytmp1 hyll hyfld hydat hyoth
      have hres_eq : ((a :: rem').filter fun b => (heapPtr x.heap b fAlive).isSome).reverse ++ acc =
          (rem'.filter fun b => (heapPtr x.heap b fAlive).isSome).reverse ++ acc := by
        simp [hal]
      refine ⟨by simp only [List.length_cons]; omega, hylen, hynull, hyhdr,
        by rw [hres_eq]; exact hytmp1, by rw [hres_eq]; exact hyll, hyfld, hydat,
        fun b hb => hyoth b (fun hm => hb (List.mem_cons_of_mem a hm))⟩
    | some al =>
      have hbr : WP (.branch (.ptrEq rWsTmp3 rWsNull) .skip
          (pm[ rWsTmp0[fChronNext] ← rWsTmp1; rWsTmp1 ← rWsTmp0 ])) s0
          (fun s1 t1 => t1 = 4 ∧
            s1 = ({ s0 with heap := setHeapPtr x.heap a fChronNext acc.head? }).setPtr
              rWsTmp1 (some a)) :=
        Cslib.Program.WP.branch_neg
          (by change s0.ptr rWsTmp3 ≠ s0.ptr rWsNull; rw [hs0_tmp3, hal, hs0_null]; simp)
          (WP_seq_storePtr_val (a := a) (v := acc.head?) hs0_tmp0 hs0_tmp1
            (WP_movePtr_val (v := some a) (by dsimp only; exact hs0_tmp0) ⟨rfl, rfl⟩))
      refine WP_seq_bind hbr ?_
      rintro s1 t1 ⟨ht1, rfl⟩
      set h1 := setHeapPtr x.heap a fChronNext acc.head?
      have hlen1 : h1.length = x.heap.length := by simp [h1]
      have h1_ne (b : ℕ) (hb : b ≠ a) : h1[b]? = x.heap[b]? := by
        simp only [h1]; exact getElem?_setHeapPtr_ne x.heap hb.symm _ _
      have h1_fld (b : ℕ) (f : Fin pmLayout.ptrFields) (hf : f ≠ fChronNext) :
          heapPtr h1 b f = heapPtr x.heap b f :=
        heapPtr_setHeapPtr_ne_field x.heap a b hf _
      refine WP_movePtr_val (v := rem'.head?)
        ((ptr_setPtr_ne (by decide)).trans (by dsimp only; exact hs0_tmp2)) ?_
      have hrem'_ll' : LinkedList h1 fChronNext rem'.head? rem' := by
        have h0 : LinkedList x.heap fChronNext rem'.head? rem' := by rwa [← hrem'_ll.head?_eq]
        exact h0.transport (fun b hb => h1_ne b (fun heq => ha_nrem' (heq ▸ hb))) (by omega)
      have hacc'_ll : LinkedList h1 fChronNext (some a) (a :: acc) := by
        refine LinkedList.cons (by omega) ?_
        rw [show heapPtr h1 a fChronNext = acc.head? from
          heapPtr_setHeapPtr_self x.heap ha_lt fChronNext acc.head?]
        exact hacc_ll.transport (fun b hb => h1_ne b (fun heq => ha_nacc (heq ▸ hb))) (by omega)
      have hnd' : (rem' ++ (a :: acc)).Nodup := by
        rw [List.nodup_append] at hnd ⊢
        refine ⟨(List.nodup_cons.mp hnd.1).2, List.nodup_cons.mpr ⟨ha_nacc, hnd.2.1⟩,
          fun b hb c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hca
        · exact fun h => ha_nrem' (h ▸ hb)
        · exact hnd.2.2 b (List.mem_cons_of_mem a hb) c hca
      refine (ih (a :: acc)
        ((({ s0 with heap := h1 }).setPtr rWsTmp1 (some a)).setPtr rWsTmp0 rem'.head?)
        ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans
          (by dsimp only; exact hs0_null)))
        ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans
          (by dsimp only; exact hs0_hdr)))
        ptr_setPtr_self
        ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self)
        (by simpa [State.heap_setPtr] using hrem'_ll')
        (by simpa [State.heap_setPtr] using hacc'_ll)
        hnd').mono ?_
      rintro y t2 ⟨ht2, hylen, hynull, hyhdr, hytmp1, hyll, hyfld, hydat, hyoth⟩
      simp only [State.heap_setPtr] at hylen hytmp1 hyll hyfld hydat hyoth
      have hfilt_eq : (rem'.filter fun b => (heapPtr h1 b fAlive).isSome) =
          (rem'.filter fun b => (heapPtr x.heap b fAlive).isSome) := by
        apply List.filter_congr
        intro b _
        rw [h1_fld b fAlive (by decide)]
      have hres_eq : ((a :: rem').filter fun b => (heapPtr x.heap b fAlive).isSome).reverse ++ acc =
          (rem'.filter fun b => (heapPtr h1 b fAlive).isSome).reverse ++ (a :: acc) := by
        simp [hal, hfilt_eq]
      refine ⟨by simp only [List.length_cons]; omega, hylen.trans hlen1, hynull, hyhdr,
        by rw [hres_eq]; exact hytmp1, by rw [hres_eq]; exact hyll,
        fun b f hf => (hyfld b f hf).trans (h1_fld b f hf),
        fun b df => (hydat b df).trans (heapData_setHeapPtr x.heap a b fChronNext acc.head? df),
        fun b hb => (hyoth b (fun hm => hb (List.mem_cons_of_mem a hm))).trans
          (h1_ne b (fun heq => hb (heq ▸ List.mem_cons_self ..)))⟩

/-- Pass 3 loop of `wsRebuildCode`: re-inserts each live node from `rem` (oldest-to-newest) into
the freshly initialized core via `wsInsertExistingCode`, prepending it onto `chron` and pushing
one surplus counter node per live element. -/
private theorem wp_wsRebuildPass3 (wsHdr wsScratch : ℕ) :
    ∀ (rem acc : List ℕ) (buckets : List (WSBucket α)) (rankNodes : List ℕ) (uf : UFModel)
      (ufRankNodes : Finset ℕ) (surplus : List ℕ) (x : State (cmpModel α) pmLayout)
      (T : PMTreeRep x.heap (buckets.map WSBucket.leafAddr)),
      x.ptr rWsNull = none →
      x.ptr rWsHdr = some wsHdr →
      x.ptr rWsScr = some wsScratch →
      x.ptr rWsX = rem.head? →
      LinkedList x.heap fChronNext rem.head? rem →
      LinkedList x.heap fChronNext (heapPtr x.heap wsHdr fWsChronHead) acc →
      LinkedList x.heap fCtrNext (heapPtr x.heap wsHdr fWsSurplus) surplus →
      heapPtr x.heap wsHdr fWsDeficit = none →
      surplus.Nodup →
      surplus.length = acc.length →
      acc = buckets.flatMap WSBucket.epochBlock →
      (acc = [] → buckets.length = 1) →
      WSCoreRep wsHdr wsScratch buckets rankNodes uf ufRankNodes T →
      Disjoint {a | a ∈ rem}
        (wsCorePool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes) →
      Disjoint {a | a ∈ rem} {a | a ∈ surplus} →
      Disjoint {a | a ∈ surplus}
        (wsCorePool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes) →
      rem.Nodup →
      (∀ a ∈ rem, heapPtr x.heap a fAlive = some a) →
      (∀ a ∈ rem, ∃ v : α, heapData x.heap a fWsVal = (v : WithTop α)) →
      WP (Cslib.Program.Code.loopUntil (Test.ptrEq rWsX rWsNull) pm[
          rWsTmp0 ← rWsX[fChronNext];
          rWsScr[fScrRevCur] ← rWsTmp0;
          rWsX[fUfPar] ← rWsX;
          rWsX[fUfRank] ← rWsNull;
          rWsTmp1 ← rWsHdr[fWsChronHead];
          rWsX[fChronNext] ← rWsTmp1;
          rWsHdr[fWsChronHead] ← rWsX;
          rWsTmp2 ← rWsHdr[fWsSurplus];
          rWsTmp1 ← new;
          rWsTmp1[fCtrNext] ← rWsTmp2;
          rWsHdr[fWsSurplus] ← rWsTmp1;
          ⟪wsInsertExistingCode (α := α)⟫;
          rWsScr ← rWsHdr[fWsScratch];
          rWsX ← rWsScr[fScrRevCur] ]) x fun y t =>
        ∃ (buckets' : List (WSBucket α)) (rankNodes' : List ℕ) (uf' : UFModel)
          (ufRankNodes' : Finset ℕ) (surplus' : List ℕ)
          (T' : PMTreeRep y.heap (buckets'.map WSBucket.leafAddr)),
          y.ptr rWsNull = none ∧
          y.ptr rWsHdr = some wsHdr ∧
          buckets'.flatMap WSBucket.epochBlock = rem.reverse ++ acc ∧
          (rem.reverse ++ acc = [] → buckets'.length = 1) ∧
          t + wsCoreFibPot buckets' + uf'.potential + wsCoreCntPot buckets' ≤
            wsCoreFibPot buckets + uf.potential + wsCoreCntPot buckets +
              477020 * rem.length + 1 ∧
          WSCoreRep wsHdr wsScratch buckets' rankNodes' uf' ufRankNodes' T' ∧
          LinkedList y.heap fChronNext (heapPtr y.heap wsHdr fWsChronHead) (rem.reverse ++ acc) ∧
          surplus'.Nodup ∧
          surplus'.length = (rem.reverse ++ acc).length ∧
          LinkedList y.heap fCtrNext (heapPtr y.heap wsHdr fWsSurplus) surplus' ∧
          heapPtr y.heap wsHdr fWsDeficit = none ∧
          Disjoint {a | a ∈ surplus'}
            (wsCorePool wsHdr wsScratch buckets' T'.nodes rankNodes' ufRankNodes') ∧
          (∀ a ∈ rem.reverse ++ acc, heapPtr y.heap a fAlive = heapPtr x.heap a fAlive) ∧
          (∀ a ∈ rem.reverse ++ acc, heapData y.heap a fWsVal = heapData x.heap a fWsVal) ∧
          heapPtr y.heap wsScratch fScrTargetX = heapPtr x.heap wsScratch fScrTargetX ∧
          heapData y.heap wsScratch fWsVal = heapData x.heap wsScratch fWsVal := by
  intro rem
  induction rem with
  | nil =>
    intro acc buckets rankNodes uf ufRankNodes surplus x T hnull hhdr _ hx_reg _ hacc_ll
      hsur_ll hdef_none hsur_nd hsur_len hacc_blk hempty hc _ _ hdisj_sp _ _ _
    refine Cslib.Program.WP.loopUntil_exit
      (by change x.ptr rWsX = x.ptr rWsNull; rw [hx_reg, hnull]; rfl) ?_
    exact ⟨buckets, rankNodes, uf, ufRankNodes, surplus, T, hnull, hhdr,
      by simpa using hacc_blk.symm, by simpa using hempty, by omega, hc,
      by simpa using hacc_ll, hsur_nd, by simpa using hsur_len, hsur_ll, hdef_none,
      hdisj_sp, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons a rem' ih =>
    intro acc buckets rankNodes uf ufRankNodes surplus x T hnull hhdr hscr hx_reg hrem_ll
      hacc_ll hsur_ll hdef_none hsur_nd hsur_len hacc_blk hempty hc hdisj_rp hdisj_rs hdisj_sp
      hrem_nd hrem_alive hrem_val
    obtain ⟨_, ha_lt, hrem'_ll⟩ := hrem_ll.uncons
    have ha_next : heapPtr x.heap a fChronNext = rem'.head? := hrem'_ll.head?_eq
    have ha_nrem' : a ∉ rem' := (List.nodup_cons.mp hrem_nd).1
    have hrem'_nd : rem'.Nodup := (List.nodup_cons.mp hrem_nd).2
    have ha_npool : a ∉ wsCorePool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes :=
      fun hm => Set.disjoint_left.mp hdisj_rp (List.mem_cons_self ..) hm
    have ha_nsur : a ∉ surplus :=
      fun hm => Set.disjoint_left.mp hdisj_rs (List.mem_cons_self ..) hm
    have ha_ne_hdr : a ≠ wsHdr := fun h => ha_npool
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h ▸ Set.mem_insert _ _)))))))
    have ha_ne_scr : a ≠ wsScratch := fun h => ha_npool
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))))))))
    have hhdr_nsur : wsHdr ∉ surplus := fun h => Set.disjoint_left.mp hdisj_sp h
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_insert _ _)))))))
    have hscr_nsur : wsScratch ∉ surplus := fun h => Set.disjoint_left.mp hdisj_sp h
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))))))
    have ha_alive : heapPtr x.heap a fAlive = some a := hrem_alive a (List.mem_cons_self ..)
    obtain ⟨va, hva⟩ := hrem_val a (List.mem_cons_self ..)
    set sNew := x.heap.length
    have hpool_lt : ∀ b ∈ wsCorePool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes,
        b < sNew := fun b hb => hc.pool_lt b hb
    have hsur_lt : ∀ b ∈ surplus, b < sNew := fun b hb => hsur_ll.mem_lt hb
    have hrem'_lt : ∀ b ∈ rem', b < sNew := fun b hb => hrem'_ll.mem_lt hb
    refine Cslib.Program.WP.loopUntil_iter
      (by change x.ptr rWsX ≠ x.ptr rWsNull; rw [hx_reg, hnull]; simp) ?_
    -- 11 straight-line pointer-machine instructions before `wsInsertExistingCode`:
    refine WP_seq_loadPtr_val (a := a) (v := rem'.head?) hx_reg ha_lt ha_next ?_
    refine WP_seq_storePtr_val (a := wsScratch) (v := rem'.head?)
      ((ptr_setPtr_ne (by decide)).trans hscr) ptr_setPtr_self ?_
    refine WP_seq_storePtr_val (a := a) (v := some a)
      (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hx_reg)
      (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hx_reg) ?_
    refine WP_seq_storePtr_val (a := a) (v := none)
      (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hx_reg)
      (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hnull) ?_
    refine WP_seq_loadPtr_val (a := wsHdr) (v := heapPtr x.heap wsHdr fWsChronHead)
      (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hhdr)
      (by simp [State.heap_setPtr, hc.wsHdr_lt])
      (by dsimp only [State.heap_setPtr]
          rw [heapPtr_setHeapPtr_ne_addr _ ha_ne_hdr.symm,
            heapPtr_setHeapPtr_ne_addr _ ha_ne_hdr.symm,
              heapPtr_setHeapPtr_ne_addr _ hc.wsHdr_ne_scratch]) ?_
    refine WP_seq_storePtr_val (a := a) (v := heapPtr x.heap wsHdr fWsChronHead)
      (by rw [ptr_setPtr_ne (by decide)]; dsimp only
          exact (ptr_setPtr_ne (by decide)).trans hx_reg)
      ptr_setPtr_self ?_
    refine WP_seq_storePtr_val (a := wsHdr) (v := some a)
      (by rw [ptr_setPtr_ne (by decide)]; dsimp only
          exact (ptr_setPtr_ne (by decide)).trans hhdr)
      (by rw [ptr_setPtr_ne (by decide)]; dsimp only
          exact (ptr_setPtr_ne (by decide)).trans hx_reg) ?_
    refine WP_seq_loadPtr_val (a := wsHdr) (v := heapPtr x.heap wsHdr fWsSurplus)
      (by rw [ptr_setPtr_ne (by decide)]; dsimp only
          exact (ptr_setPtr_ne (by decide)).trans hhdr)
      (by simp [State.heap_setPtr, hc.wsHdr_lt])
      (by dsimp only [State.heap_setPtr]
          rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
            heapPtr_setHeapPtr_ne_addr _ ha_ne_hdr.symm,
              heapPtr_setHeapPtr_ne_addr _ ha_ne_hdr.symm,
                heapPtr_setHeapPtr_ne_addr _ ha_ne_hdr.symm,
                  heapPtr_setHeapPtr_ne_addr _ hc.wsHdr_ne_scratch]) ?_
    refine WP_seq_create ?_
    refine WP_seq_storePtr_val (a := sNew) (v := heapPtr x.heap wsHdr fWsSurplus)
      (by simp [sNew, State.heap_setPtr])
      (by rw [ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self) ?_
    refine WP_seq_storePtr_val (a := wsHdr) (v := some sNew)
      (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
          dsimp only; exact (ptr_setPtr_ne (by decide)).trans hhdr)
      (by dsimp only; simp [sNew, State.heap_setPtr]) ?_
    dsimp only [State.heap_setPtr]
    set h_1 := setHeapPtr (setHeapPtr ((setHeapPtr (setHeapPtr (setHeapPtr (setHeapPtr
      (setHeapPtr x.heap wsScratch fScrRevCur rem'.head?) a fUfPar (some a))
      a fUfRank none) a fChronNext (heapPtr x.heap wsHdr fWsChronHead))
      wsHdr fWsChronHead (some a)) ++ [Record.blank]) sNew fCtrNext
      (heapPtr x.heap wsHdr fWsSurplus)) wsHdr fWsSurplus (some sNew)
    have hlen1 : h_1.length = sNew + 1 := by simp [h_1, sNew]
    have h1_ge_x : x.heap.length ≤ h_1.length := by omega
    have h1_ne (b : ℕ) (hb : b < sNew) (hba : b ≠ a) (hbh : b ≠ wsHdr) (hbs : b ≠ wsScratch) :
        h_1[b]? = x.heap[b]? := by
      simp only [h_1]
      rw [getElem?_setHeapPtr_ne _ hbh.symm _ _, getElem?_setHeapPtr_ne _ (by omega : sNew ≠ b) _ _,
        List.getElem?_append_left (by simpa [sNew] using hb),
        getElem?_setHeapPtr_ne _ hbh.symm _ _, getElem?_setHeapPtr_ne _ hba.symm _ _,
        getElem?_setHeapPtr_ne _ hba.symm _ _, getElem?_setHeapPtr_ne _ hba.symm _ _,
        getElem?_setHeapPtr_ne _ hbs.symm _ _]
    have h1_hdr_ptr (f : Fin pmLayout.ptrFields) (hf1 : f ≠ fWsChronHead) (hf2 : f ≠ fWsSurplus) :
        heapPtr h_1 wsHdr f = heapPtr x.heap wsHdr f := by
      simp only [h_1]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ hf2,
        heapPtr_setHeapPtr_ne_addr _ (ne_of_lt hc.wsHdr_lt),
          heapPtr_append_blank_lt _ (by simp [hc.wsHdr_lt]), heapPtr_setHeapPtr_ne_field _ _ _ hf1,
            heapPtr_setHeapPtr_ne_addr _ ha_ne_hdr.symm,
              heapPtr_setHeapPtr_ne_addr _ ha_ne_hdr.symm,
                heapPtr_setHeapPtr_ne_addr _ ha_ne_hdr.symm,
                  heapPtr_setHeapPtr_ne_addr _ hc.wsHdr_ne_scratch]
    have h1_hdr_chron : heapPtr h_1 wsHdr fWsChronHead = some a := by
      simp only [h_1]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
        heapPtr_setHeapPtr_ne_addr _ (ne_of_lt hc.wsHdr_lt),
          heapPtr_append_blank_lt _ (by simp [hc.wsHdr_lt])]
      exact heapPtr_setHeapPtr_self _ (by simp [hc.wsHdr_lt]) _ _
    have h1_hdr_sur : heapPtr h_1 wsHdr fWsSurplus = some sNew := by
      simp only [h_1]
      exact heapPtr_setHeapPtr_self _ (by simp; have := hc.wsHdr_lt; omega) _ _
    have h1_sNew_nxt : heapPtr h_1 sNew fCtrNext = heapPtr x.heap wsHdr fWsSurplus := by
      simp only [h_1]
      rw [heapPtr_setHeapPtr_ne_addr _ (ne_of_gt hc.wsHdr_lt)]
      exact heapPtr_setHeapPtr_self _ (by simp [sNew]) _ _
    have h1_scr_rev : heapPtr h_1 wsScratch fScrRevCur = rem'.head? := by
      simp only [h_1]
      rw [heapPtr_setHeapPtr_ne_addr _ hc.wsHdr_ne_scratch.symm,
        heapPtr_setHeapPtr_ne_addr _ (ne_of_lt hc.wsScratch_lt),
          heapPtr_append_blank_lt _ (by simp [hc.wsScratch_lt]),
            heapPtr_setHeapPtr_ne_addr _ hc.wsHdr_ne_scratch.symm,
              heapPtr_setHeapPtr_ne_addr _ ha_ne_scr.symm,
                heapPtr_setHeapPtr_ne_addr _ ha_ne_scr.symm,
                  heapPtr_setHeapPtr_ne_addr _ ha_ne_scr.symm]
      exact heapPtr_setHeapPtr_self _ hc.wsScratch_lt _ _
    have h1_scr_tx : heapPtr h_1 wsScratch fScrTargetX = heapPtr x.heap wsScratch fScrTargetX := by
      simp only [h_1]
      rw [heapPtr_setHeapPtr_ne_addr _ hc.wsHdr_ne_scratch.symm,
        heapPtr_setHeapPtr_ne_addr _ (ne_of_lt hc.wsScratch_lt),
          heapPtr_append_blank_lt _ (by simp [hc.wsScratch_lt]),
            heapPtr_setHeapPtr_ne_addr _ hc.wsHdr_ne_scratch.symm,
              heapPtr_setHeapPtr_ne_addr _ ha_ne_scr.symm,
                heapPtr_setHeapPtr_ne_addr _ ha_ne_scr.symm,
                  heapPtr_setHeapPtr_ne_addr _ ha_ne_scr.symm,
                    heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    have h1_dat_all (b : ℕ) (hb : b < sNew) : heapData h_1 b fWsVal = heapData x.heap b fWsVal := by
      simp only [h_1, heapData_setHeapPtr]
      rw [heapData_append_blank_lt _ (by simp only [length_setHeapPtr]; exact hb)]
      simp only [heapData_setHeapPtr]
    have h1_a_ufPar : heapPtr h_1 a fUfPar = some a := by
      simp only [h_1]
      rw [heapPtr_setHeapPtr_ne_addr _ ha_ne_hdr, heapPtr_setHeapPtr_ne_addr _ (ne_of_lt ha_lt),
        heapPtr_append_blank_lt _ (by simp only [length_setHeapPtr]; exact ha_lt),
          heapPtr_setHeapPtr_ne_addr _ ha_ne_hdr, heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
            heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
      exact heapPtr_setHeapPtr_self _ (by simp only [length_setHeapPtr]; exact ha_lt) _ _
    have h1_a_ufRank : heapPtr h_1 a fUfRank = none := by
      simp only [h_1]
      rw [heapPtr_setHeapPtr_ne_addr _ ha_ne_hdr, heapPtr_setHeapPtr_ne_addr _ (ne_of_lt ha_lt),
        heapPtr_append_blank_lt _ (by simp only [length_setHeapPtr]; exact ha_lt),
          heapPtr_setHeapPtr_ne_addr _ ha_ne_hdr, heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
      exact heapPtr_setHeapPtr_self _ (by simp only [length_setHeapPtr]; exact ha_lt) _ _
    have h1_a_cnext : heapPtr h_1 a fChronNext = heapPtr x.heap wsHdr fWsChronHead := by
      simp only [h_1]
      rw [heapPtr_setHeapPtr_ne_addr _ ha_ne_hdr, heapPtr_setHeapPtr_ne_addr _ (ne_of_lt ha_lt),
        heapPtr_append_blank_lt _ (by simp only [length_setHeapPtr]; exact ha_lt),
          heapPtr_setHeapPtr_ne_addr _ ha_ne_hdr]
      exact heapPtr_setHeapPtr_self _ (by simp only [length_setHeapPtr]; exact ha_lt) _ _
    have h1_a_alive : heapPtr h_1 a fAlive = some a := by
      simp only [h_1]
      rw [heapPtr_setHeapPtr_ne_addr _ ha_ne_hdr, heapPtr_setHeapPtr_ne_addr _ (ne_of_lt ha_lt),
        heapPtr_append_blank_lt _ (by simp only [length_setHeapPtr]; exact ha_lt),
          heapPtr_setHeapPtr_ne_addr _ ha_ne_hdr, heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
            heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
              heapPtr_setHeapPtr_ne_field _ _ _ (by decide), heapPtr_setHeapPtr_ne_addr _ ha_ne_scr]
      exact ha_alive
    have hlen_pre : (setHeapPtr (setHeapPtr (setHeapPtr (setHeapPtr (setHeapPtr
        x.heap wsScratch fScrRevCur rem'.head?) a fUfPar (some a))
        a fUfRank none) a fChronNext (heapPtr x.heap wsHdr fWsChronHead))
        wsHdr fWsChronHead (some a)).length = sNew := by simp [sNew]
    rw [hlen_pre]
    set st1 : State (cmpModel α) pmLayout :=
      { (((x.setPtr rWsTmp0 rem'.head?).setPtr rWsTmp1 (heapPtr x.heap wsHdr fWsChronHead)).setPtr
          rWsTmp2 (heapPtr x.heap wsHdr fWsSurplus)).setPtr rWsTmp1 (some sNew) with heap := h_1 }
    have hst1_heap : st1.heap = h_1 := rfl
    have hst1_null : st1.ptr rWsNull = none := by
      simp only [st1]
      rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
        ptr_setPtr_ne (by decide)]
      exact hnull
    have hst1_hdr : st1.ptr rWsHdr = some wsHdr := by
      simp only [st1]
      rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
        ptr_setPtr_ne (by decide)]
      exact hhdr
    have hst1_x : st1.ptr rWsX = some a := by
      simp only [st1]
      rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
        ptr_setPtr_ne (by decide)]
      exact hx_reg
    -- Transport `WSCoreRep` from `x.heap` to `h_1` via `transport_outside_hdr_scr`.
    have hc1 : WSCoreRep wsHdr wsScratch buckets rankNodes uf ufRankNodes
        (T.transport_exact h1_ge_x fun u hu =>
          h1_ne u (T.nodes_lt u hu)
            (fun h => ha_npool (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h ▸ hu)))))))
            (fun h => Set.disjoint_left.mp hc.disj_m_idx (Set.mem_insert _ _) (h ▸ hu))
            (fun h => Set.disjoint_left.mp hc.disj_m_idx
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hu))) :=
      hc.transport_outside_hdr_scr h1_ge_x
        (fun f hf1 hf2 _ => h1_hdr_ptr f hf1 hf2)
        (h1_dat_all wsHdr hc.wsHdr_lt)
        (fun b hb hbh hbs =>
          h1_ne b (hpool_lt b hb) (fun h => ha_npool (h ▸ hb)) hbh hbs)
    -- Call `wp_wsInsertExistingCode`:
    change WP (pm[ ⟪wsInsertExistingCode (α := α)⟫;
      rWsScr ← rWsHdr[fWsScratch]; rWsX ← rWsScr[fScrRevCur] ]) st1 _
    refine WP_seq_bind (wp_wsInsertExistingCode (x0 := st1) (v := va) hc1
      (fun h => hempty (hacc_blk.trans h)) hst1_null hst1_hdr hst1_x
      (by rw [hst1_heap]; omega) ha_npool
      (by rw [hst1_heap, h1_dat_all a ha_lt]; exact hva)
      (by rw [hst1_heap]; exact h1_a_alive)
      (by rw [hst1_heap]; exact h1_a_ufPar)
      (by rw [hst1_heap]; exact h1_a_ufRank)) ?_
    rintro s2 t2 ⟨buckets2, rankNodes2, uf2, ufRankNodes2, T2, hs2_null, hs2_hdr, hblk2, ht2,
      hc2, hs2_hdrf, hs2_scrf, hs2_scrv, hs2_datf, hs2_datv, hpool2, hs2_ext⟩
    simp only [hst1_heap] at hs2_hdrf hs2_scrf hs2_scrv hs2_datf hs2_datv hpool2 hs2_ext
    have h2_ge_1 : h_1.length ≤ s2.heap.length := hs2_ext.1
    have h2_ge_x : x.heap.length ≤ s2.heap.length := le_trans h1_ge_x h2_ge_1
    have hs2_hdr_scr : heapPtr s2.heap wsHdr fWsScratch = some wsScratch :=
      (hs2_hdrf fWsScratch (by decide) (by decide) (by decide) (by decide)).trans
        ((h1_hdr_ptr fWsScratch (by decide) (by decide)).trans hc.wsHdr_scratch_ptr)
    have hs2_scr_rev : heapPtr s2.heap wsScratch fScrRevCur = rem'.head? :=
      (hs2_scrf fScrRevCur (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans h1_scr_rev
    have hs2_scr_tx :
        heapPtr s2.heap wsScratch fScrTargetX = heapPtr x.heap wsScratch fScrTargetX :=
      (hs2_scrf fScrTargetX (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans h1_scr_tx
    have hs2_scr_val : heapData s2.heap wsScratch fWsVal = heapData x.heap wsScratch fWsVal :=
      hs2_scrv.trans (h1_dat_all wsScratch hc.wsScratch_lt)
    refine WP_seq_loadPtr_val (a := wsHdr) (v := some wsScratch) hs2_hdr hc2.wsHdr_lt
      hs2_hdr_scr ?_
    refine WP_loadPtr_val (a := wsScratch) (v := rem'.head?) ptr_setPtr_self
      (by simp [State.heap_setPtr, hc2.wsScratch_lt])
      (by simp only [State.heap_setPtr]; exact hs2_scr_rev) ?_
    have hrem'_eq2 (b : ℕ) (hb : b ∈ rem') : s2.heap[b]? = x.heap[b]? := by
      have hb_npool : b ∉ wsCorePool wsHdr wsScratch buckets T.nodes rankNodes ufRankNodes :=
        fun hm => Set.disjoint_left.mp hdisj_rp (List.mem_cons_of_mem a hb) hm
      have hb_na : b ≠ a := fun h => ha_nrem' (h ▸ hb)
      have hb_nh : b ≠ wsHdr := fun h => hb_npool
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h ▸ Set.mem_insert _ _)))))))
      have hb_ns : b ≠ wsScratch := fun h => hb_npool
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))))))))
      exact (hs2_ext.2 b (by have := hrem'_lt b hb; omega) (by
        rintro (h0 | rfl)
        · exact hb_npool h0
        · exact hb_na rfl)).trans (h1_ne b (hrem'_lt b hb) hb_na hb_nh hb_ns)
    have hsur2_disj : Disjoint {b | b ∈ sNew :: surplus}
        (wsCorePool wsHdr wsScratch buckets2 T2.nodes rankNodes2 ufRankNodes2) :=
      Set.disjoint_left.mpr fun b hb hp2 => by
        rcases List.mem_cons.mp hb with rfl | hbs
        · rcases hpool2 sNew hp2 with h0 | hEq | hge
          · exact Nat.lt_irrefl sNew (hpool_lt sNew h0)
          · exact Nat.lt_irrefl sNew (hEq ▸ ha_lt)
          · omega
        · rcases hpool2 b hp2 with h0 | rfl | hge
          · exact Set.disjoint_left.mp hdisj_sp hbs h0
          · exact ha_nsur hbs
          · exact Nat.not_lt_of_ge hge (by have := hsur_lt b hbs; omega)
    have hrem'_disj_pool2 : Disjoint {b | b ∈ rem'}
        (wsCorePool wsHdr wsScratch buckets2 T2.nodes rankNodes2 ufRankNodes2) :=
      Set.disjoint_left.mpr fun b hb hp2 => by
        rcases hpool2 b hp2 with h0 | rfl | hge
        · exact Set.disjoint_left.mp hdisj_rp (List.mem_cons_of_mem a hb) h0
        · exact ha_nrem' hb
        · exact Nat.not_lt_of_ge hge (by have := hrem'_lt b hb; omega)
    have hrem'_disj_sur2 : Disjoint {b | b ∈ rem'} {b | b ∈ sNew :: surplus} :=
      Set.disjoint_left.mpr fun b hb hs => by
        rcases List.mem_cons.mp hs with rfl | hbs
        · exact Nat.lt_irrefl sNew (hrem'_lt sNew hb)
        · exact Set.disjoint_left.mp hdisj_rs (List.mem_cons_of_mem a hb) hbs
    have hacc2_ll :
        LinkedList s2.heap fChronNext (heapPtr s2.heap wsHdr fWsChronHead) (a :: acc) := by
      rw [hs2_hdrf fWsChronHead (by decide) (by decide) (by decide) (by decide), h1_hdr_chron]
      refine LinkedList.cons (lt_of_lt_of_le ha_lt h2_ge_x) ?_
      rw [hs2_datf a (List.mem_cons_self ..) fChronNext (Or.inl rfl), h1_a_cnext]
      exact hacc_ll.transport_field h2_ge_x fun b hb => by
        have hbc : b ∈ buckets.flatMap WSBucket.epochBlock := hacc_blk ▸ hb
        have hlt : b < sNew := hacc_ll.mem_lt hb
        have hba : b ≠ a := fun h => ha_npool (Or.inl (Or.inr (h ▸ hbc)))
        have hbh : b ≠ wsHdr := fun h => Set.disjoint_left.mp hc.disj_m_dat
          (Set.mem_insert _ _) (h ▸ hbc)
        have hbs : b ≠ wsScratch := fun h => Set.disjoint_left.mp hc.disj_m_dat
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hbc)
        rw [hs2_datf b (List.mem_cons_of_mem a hbc) fChronNext (Or.inl rfl),
          heapPtr_congr (h1_ne b hlt hba hbh hbs)]
    have hsur2_ll : LinkedList s2.heap fCtrNext (heapPtr s2.heap wsHdr fWsSurplus)
        (sNew :: surplus) := by
      rw [hs2_hdrf fWsSurplus (by decide) (by decide) (by decide) (by decide), h1_hdr_sur]
      have hsNew_eq2 : s2.heap[sNew]? = h_1[sNew]? :=
        hs2_ext.2 sNew (by omega) (by
          rintro (h0 | hEq)
          · exact Nat.lt_irrefl sNew (hpool_lt sNew h0)
          · exact Nat.lt_irrefl sNew (hEq ▸ ha_lt))
      refine LinkedList.cons (by omega) ?_
      rw [heapPtr_congr hsNew_eq2, h1_sNew_nxt]
      exact hsur_ll.transport (fun b hb =>
        (hs2_ext.2 b (by have := hsur_lt b hb; omega) (by
          rintro (h0 | rfl)
          · exact Set.disjoint_left.mp hdisj_sp hb h0
          · exact ha_nsur hb)).trans
          (h1_ne b (hsur_lt b hb) (fun h => ha_nsur (h ▸ hb))
            (fun h => hhdr_nsur (h ▸ hb)) (fun h => hscr_nsur (h ▸ hb)))) h2_ge_x
    have hdef2_none : heapPtr s2.heap wsHdr fWsDeficit = none :=
      (hs2_hdrf fWsDeficit (by decide) (by decide) (by decide) (by decide)).trans
        ((h1_hdr_ptr fWsDeficit (by decide) (by decide)).trans hdef_none)
    have hrem'_ll2 : LinkedList s2.heap fChronNext rem'.head? rem' := by
      have h0 : LinkedList x.heap fChronNext rem'.head? rem' := by rwa [← hrem'_ll.head?_eq]
      exact h0.transport hrem'_eq2 h2_ge_x
    have hsur2_nd : (sNew :: surplus).Nodup :=
      List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl sNew (hsur_lt sNew h), hsur_nd⟩
    refine (ih (a :: acc) buckets2 rankNodes2 uf2 ufRankNodes2 (sNew :: surplus)
      ((s2.setPtr rWsScr (some wsScratch)).setPtr rWsX rem'.head?) T2
      ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hs2_null))
      ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hs2_hdr))
      ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self)
      ptr_setPtr_self
      (by simpa [State.heap_setPtr] using hrem'_ll2)
      (by simpa [State.heap_setPtr] using hacc2_ll)
      (by simpa [State.heap_setPtr] using hsur2_ll)
      (by simpa [State.heap_setPtr] using hdef2_none)
      hsur2_nd (by simp [hsur_len])
      (by rw [hblk2, hacc_blk]) (fun h => by cases h)
      hc2 hrem'_disj_pool2 hrem'_disj_sur2 hsur2_disj hrem'_nd
      (fun b hb => by simp only [State.heap_setPtr, heapPtr_congr (hrem'_eq2 b hb)]
                      exact hrem_alive b (List.mem_cons_of_mem a hb))
      (fun b hb => by simp only [State.heap_setPtr, heapData_congr (hrem'_eq2 b hb)]
                      exact hrem_val b (List.mem_cons_of_mem a hb))).mono ?_
    rintro y t3 ⟨buckets', rankNodes', uf', ufRankNodes', surplus', T', hy_null, hy_hdr,
      hblk', hempty', ht3, hc', hy_chron, hsur'_nd, hsur'_len, hy_sur, hy_def, hdisj_sp',
      hy_alive, hy_val, hy_tx, hy_scrv⟩
    simp only [State.heap_setPtr] at hy_alive hy_val hy_tx hy_scrv
    have hrev_eq : (a :: rem').reverse ++ acc = rem'.reverse ++ (a :: acc) := by simp
    refine ⟨buckets', rankNodes', uf', ufRankNodes', surplus', T', hy_null, hy_hdr,
      by rw [hrev_eq]; exact hblk', by rw [hrev_eq]; exact hempty',
      by simp only [List.length_cons]; omega, hc',
      by rw [hrev_eq]; exact hy_chron, hsur'_nd, by rw [hrev_eq]; exact hsur'_len,
      hy_sur, hy_def, hdisj_sp', ?_, ?_, hy_tx.trans hs2_scr_tx, hy_scrv.trans hs2_scr_val⟩
    · intro b hb
      rw [hrev_eq] at hb
      rw [hy_alive b hb]
      rcases List.mem_append.mp hb with hbr | hba
      · exact heapPtr_congr (hrem'_eq2 b (List.mem_reverse.mp hbr))
      · rcases List.mem_cons.mp hba with rfl | hbacc
        · rw [hs2_datf b (List.mem_cons_self ..) fAlive (Or.inr rfl), h1_a_alive, ha_alive]
        · have hbc : b ∈ buckets.flatMap WSBucket.epochBlock := hacc_blk ▸ hbacc
          have hlt : b < sNew := hacc_ll.mem_lt hbacc
          have hba' : b ≠ a := fun h => ha_npool (Or.inl (Or.inr (h ▸ hbc)))
          have hbh : b ≠ wsHdr := fun h => Set.disjoint_left.mp hc.disj_m_dat
            (Set.mem_insert _ _) (h ▸ hbc)
          have hbs : b ≠ wsScratch := fun h => Set.disjoint_left.mp hc.disj_m_dat
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hbc)
          rw [hs2_datf b (List.mem_cons_of_mem a hbc) fAlive (Or.inr rfl),
            heapPtr_congr (h1_ne b hlt hba' hbh hbs)]
    · intro b hb
      rw [hrev_eq] at hb
      rw [hy_val b hb]
      rcases List.mem_append.mp hb with hbr | hba
      · exact heapData_congr (hrem'_eq2 b (List.mem_reverse.mp hbr))
      · rcases List.mem_cons.mp hba with rfl | hbacc
        · rw [hs2_datv b (List.mem_cons_self ..)]; exact h1_dat_all b ha_lt
        · have hbc : b ∈ buckets.flatMap WSBucket.epochBlock := hacc_blk ▸ hbacc
          rw [hs2_datv b (List.mem_cons_of_mem a hbc)]
          exact h1_dat_all b (hacc_ll.mem_lt hbacc)

/-- Full chronological rebuild (invoked inside `wsDecreaseKeyCode` when `hDeficit ≠ none`, i.e.,
`L > 2 * n`): extracts all `n` live nodes in oldest-to-newest order, re-initializes the core
structures in-place inside `rWsHdr`, and re-inserts the exact same data-node addresses via
`wsInsertExistingCode`, restoring `L = n`, `surplus = n`, `deficit = 0`. -/
@[expose] def wsRebuildCode : Code (cmpModel α) pmLayout := pm[
  rWsTmp0 ← rWsHdr[fWsChronHead];
  rWsTmp1 ← null;
  while rWsTmp0 ≠ rWsNull do [
    rWsTmp2 ← rWsTmp0[fChronNext];
    rWsTmp3 ← rWsTmp0[fAlive];
    if rWsTmp3 ≠ rWsNull then [
      rWsTmp0[fChronNext] ← rWsTmp1;
      rWsTmp1 ← rWsTmp0 ];
    rWsTmp0 ← rWsTmp2 ];
  rWsScr ← rWsHdr[fWsScratch];
  rWsScr[fScrRevCur] ← rWsTmp1;
  ⟪wsInitCoreCode (α := α)⟫;
  rWsScr ← rWsHdr[fWsScratch];
  rWsX ← rWsScr[fScrRevCur];
  while rWsX ≠ rWsNull do [
    rWsTmp0 ← rWsX[fChronNext];
    rWsScr[fScrRevCur] ← rWsTmp0;
    rWsX[fUfPar] ← rWsX;
    rWsX[fUfRank] ← rWsNull;
    rWsTmp1 ← rWsHdr[fWsChronHead];
    rWsX[fChronNext] ← rWsTmp1;
    rWsHdr[fWsChronHead] ← rWsX;
    rWsTmp2 ← rWsHdr[fWsSurplus];
    rWsTmp1 ← new;
    rWsTmp1[fCtrNext] ← rWsTmp2;
    rWsHdr[fWsSurplus] ← rWsTmp1;
    ⟪wsInsertExistingCode (α := α)⟫;
    rWsScr ← rWsHdr[fWsScratch];
    rWsX ← rWsScr[fScrRevCur] ] ]

/-- `wsRebuildCode` restores a compact `WSRep` with `M'.chron.length = H.size`, `M'.deficitNodes =
[]`, and non-positive amortized cost `t + M'.potential ≤ M.potential` whenever `M.deficitNodes ≠
[]`, while preserving `wsScratch[fScrTargetX]` and `wsScratch[fWsVal]`. -/
theorem wp_wsRebuildCode {H : AbstractHeap α} {M : WSModel α} {handles : List Pointer}
    {x0 : State (cmpModel α) pmLayout}
    (hr : WSRep H M handles x0.heap)
    (hdef_ne : M.deficitNodes ≠ [])
    (hnull : x0.ptr rWsNull = none)
    (hhdr : x0.ptr rWsHdr = some M.wsHdr) :
    WP (wsRebuildCode (α := α)) x0 fun y t =>
      ∃ M' : WSModel α,
        y.ptr rWsNull = none ∧
        y.ptr rWsHdr = some M.wsHdr ∧
        M'.wsHdr = M.wsHdr ∧
        M'.wsScratch = M.wsScratch ∧
        M'.deficitNodes = [] ∧
        M'.chron.length = H.size ∧
        (M'.chron = [] → M'.buckets.length = 1) ∧
        t + M'.potential ≤ M.potential ∧
        heapPtr y.heap M.wsScratch fScrTargetX = heapPtr x0.heap M.wsScratch fScrTargetX ∧
        heapData y.heap M.wsScratch fWsVal = heapData x0.heap M.wsScratch fWsVal ∧
        WSRep H M' handles y.heap := by
  obtain ⟨T, hc0, hdisj_ctr0⟩ := hr.toCoreRep
  have hhdr_nchron : M.wsHdr ∉ M.chron := fun h =>
    Set.disjoint_left.mp hc0.disj_m_dat (Set.mem_insert _ _) (hr.chron_eq_blocks ▸ h)
  have hscr_nchron : M.wsScratch ∉ M.chron := fun h =>
    Set.disjoint_left.mp hc0.disj_m_dat
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (hr.chron_eq_blocks ▸ h)
  -- Live filtered chronological list and its key properties:
  set liveChron := M.chron.filter fun a => (heapPtr x0.heap a fAlive).isSome
  set revLive := liveChron.reverse
  have hlive_sub : liveChron.Sublist M.chron := List.filter_sublist
  have hlive_nd : liveChron.Nodup := hr.chron_nodup.filter _
  have hrev_nd : revLive.Nodup := List.nodup_reverse.mpr hlive_nd
  have hlive_iff : ∀ a, a ∈ liveChron ↔ ∃ j ∈ H.live, handles[j]? = some (some a) := fun a => by
    constructor
    · intro ha
      obtain ⟨hac, hal_some⟩ := List.mem_filter.mp ha
      rcases hr.alive_spec a hac with ⟨_, j, hj, hget⟩ | ⟨hnone, _⟩
      · exact ⟨j, hj, hget⟩
      · simp [hnone] at hal_some
    · rintro ⟨j, hj, hget⟩
      obtain ⟨b, hb_get, hb_mem⟩ := hr.live_handle j hj
      have hab : a = b := Option.some.inj (Option.some.inj (hget.symm.trans hb_get))
      subst hab
      refine List.mem_filter.mpr ⟨hb_mem, ?_⟩
      rcases hr.alive_spec a hb_mem with ⟨hsome, _⟩ | ⟨_, hno⟩
      · simp [hsome]
      · exact absurd hget (hno j hj)
  have hlive_alive : ∀ a ∈ liveChron, heapPtr x0.heap a fAlive = some a := fun a ha => by
    obtain ⟨hac, hal_some⟩ := List.mem_filter.mp ha
    rcases hr.alive_spec a hac with ⟨hsome, _⟩ | ⟨hnone, _⟩
    · exact hsome
    · simp [hnone] at hal_some
  have hlive_val : ∀ a ∈ liveChron, ∃ v : α, heapData x0.heap a fWsVal = (v : WithTop α) :=
    fun a ha => by
      obtain ⟨j, hj, hget⟩ := (hlive_iff a).mp ha
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((H.key_isSome_iff j).mpr hj)
      exact ⟨v, hr.live_key_eq j hj a hget v hv⟩
  have hlive_len : liveChron.length = H.size := by
    rw [← List.toFinset_card_of_nodup hlive_nd, AbstractHeap.size_eq_card]
    symm
    refine Finset.card_bij (fun j _ => (handles[j]?.join).getD 0) ?_ ?_ ?_
    · intro j hj
      obtain ⟨a, ha_get, _⟩ := hr.live_handle j hj
      have heq : (handles[j]?.join).getD 0 = a := by simp [ha_get]
      rw [heq, List.mem_toFinset]
      exact (hlive_iff a).mpr ⟨j, hj, ha_get⟩
    · intro j₁ hj₁ j₂ hj₂ hEq
      obtain ⟨a₁, h1_get, _⟩ := hr.live_handle j₁ hj₁
      obtain ⟨a₂, h2_get, _⟩ := hr.live_handle j₂ hj₂
      have heq1 : (handles[j₁]?.join).getD 0 = a₁ := by simp [h1_get]
      have heq2 : (handles[j₂]?.join).getD 0 = a₂ := by simp [h2_get]
      rw [heq1, heq2] at hEq; subst hEq
      exact hr.live_inj j₁ hj₁ j₂ hj₂ a₁ h1_get h2_get
    · intro a ha
      obtain ⟨j, hj, hget⟩ := (hlive_iff a).mp (List.mem_toFinset.mp ha)
      exact ⟨j, hj, by simp [hget]⟩
  have hsur_nil : M.surplusNodes = [] :=
    hr.counter_disj_empty.elim id (fun h => absurd h hdef_ne)
  have hchron_ge : 2 * H.size + 1 ≤ M.chron.length := by
    have hbal := hr.counter_balance
    have hdef_pos : 1 ≤ M.deficitNodes.length := by
      cases h : M.deficitNodes with
      | nil => exact absurd h hdef_ne
      | cons _ _ => simp
    rw [hsur_nil, List.length_nil, Nat.zero_add] at hbal
    omega
  -- Step 1: Pass 1 extracts `revLive` into `wsScratch[fScrRevCur]`.
  unfold wsRebuildCode
  refine WP_seq_loadPtr_val (a := M.wsHdr) (v := M.chron.head?) hhdr hr.wsHdr_lt
    hr.chron_ll.head?_eq ?_
  refine WP_seq_null ?_
  have hchron_ll0 : LinkedList x0.heap fChronNext M.chron.head? M.chron := by
    have h0 := hr.chron_ll; rwa [h0.head?_eq] at h0
  refine WP_seq_bind (wp_wsRebuildPass1 M.wsHdr M.chron []
    ((x0.setPtr rWsTmp0 M.chron.head?).setPtr rWsTmp1 none)
    ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hnull))
    ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hhdr))
    ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self)
    ptr_setPtr_self
    (by simpa [State.heap_setPtr] using hchron_ll0)
    (LinkedList.nil_none _ _)
    (by simpa using hr.chron_nodup)) ?_
  rintro s1 t1 ⟨ht1, hs1_len, hs1_null, hs1_hdr, hs1_tmp1, hs1_ll, hs1_fld, hs1_dat, hs1_oth⟩
  simp only [State.heap_setPtr, List.append_nil] at hs1_len hs1_tmp1 hs1_ll hs1_fld hs1_dat hs1_oth
  have hs1_hdr_eq : s1.heap[M.wsHdr]? = x0.heap[M.wsHdr]? := hs1_oth M.wsHdr hhdr_nchron
  have hs1_scr_eq : s1.heap[M.wsScratch]? = x0.heap[M.wsScratch]? := hs1_oth M.wsScratch hscr_nchron
  refine WP_seq_loadPtr_val (a := M.wsHdr) (v := some M.wsScratch) hs1_hdr
    (by rw [hs1_len]; exact hr.wsHdr_lt)
    (by rw [heapPtr_congr hs1_hdr_eq]; exact hr.wsHdr_scratch_ptr) ?_
  refine WP_seq_storePtr_val (a := M.wsScratch) (v := revLive.head?) ptr_setPtr_self
    ((ptr_setPtr_ne (by decide)).trans hs1_tmp1) ?_
  dsimp only [State.heap_setPtr]
  set h_1 := setHeapPtr s1.heap M.wsScratch fScrRevCur revLive.head?
  have hlen_1 : h_1.length = x0.heap.length := by simp [h_1, hs1_len]
  have h1_ne_scr (b : ℕ) (hb : b ≠ M.wsScratch) : h_1[b]? = s1.heap[b]? := by
    simp only [h_1]; exact getElem?_setHeapPtr_ne s1.heap hb.symm _ _
  -- Step 2: Pass 2 resets core structures inside `M.wsHdr` via `wsInitCoreCode`.
  refine WP_seq_bind (wp_wsInitCoreCode
    (x0 := { s1.setPtr rWsScr (some M.wsScratch) with heap := h_1 })
    (wsHdr := M.wsHdr) (wsScratch := M.wsScratch)
    (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hs1_null)
    (by dsimp only; exact (ptr_setPtr_ne (by decide)).trans hs1_hdr)
    (by dsimp only; rw [hlen_1]; exact hr.wsHdr_lt)
    (by dsimp only; rw [hlen_1]; exact hr.wsScratch_lt)
    hr.wsHdr_ne_scratch
    (by dsimp only; rw [heapPtr_congr ((h1_ne_scr M.wsHdr hr.wsHdr_ne_scratch).trans hs1_hdr_eq)]
        exact hr.wsHdr_scratch_ptr)
    (by dsimp only; rw [heapData_congr ((h1_ne_scr M.wsHdr hr.wsHdr_ne_scratch).trans hs1_hdr_eq)]
        exact hr.wsHdr_val_top)) ?_
  rintro s2 t2 ⟨M0, ht2, hM0_hdr, hM0_scr, hM0_chron, hM0_blen, hM0_ufrk, hM0_sur, hM0_def,
    hM0_pot, hs2_null, hs2_hdr, hrep0, hM0_bkt_ge, hM0_leaf_ge, hM0_rk_ge, hM0_T_ge, hs2_ext⟩
  dsimp only at hM0_bkt_ge hM0_leaf_ge hM0_rk_ge hM0_T_ge hs2_ext
  rw [hlen_1] at hM0_bkt_ge hM0_leaf_ge hM0_rk_ge hM0_T_ge
  obtain ⟨T0, hc2_0, _⟩ := hrep0.toCoreRep
  rw [hM0_hdr, hM0_scr] at hc2_0
  have h2_ge_x0 : x0.heap.length ≤ s2.heap.length := by rw [← hlen_1]; exact hs2_ext.1
  have hs2_scr_eq : s2.heap[M.wsScratch]? = h_1[M.wsScratch]? :=
    hs2_ext.2 M.wsScratch (by rw [hlen_1]; exact hr.wsScratch_lt)
      (by simp [hr.wsHdr_ne_scratch.symm])
  have hs2_rev_eq (a : ℕ) (ha : a ∈ revLive) : s2.heap[a]? = s1.heap[a]? := by
    have hac : a ∈ M.chron := hlive_sub.subset (List.mem_reverse.mp ha)
    have halt : a < x0.heap.length := hr.chron_ll.mem_lt hac
    have hanh : a ≠ M.wsHdr := fun h => hhdr_nchron (h ▸ hac)
    have hans : a ≠ M.wsScratch := fun h => hscr_nchron (h ▸ hac)
    exact (hs2_ext.2 a (by rw [hlen_1]; exact halt) (by simpa using hanh)).trans
      (h1_ne_scr a hans)
  have hs2_scr_rev : heapPtr s2.heap M.wsScratch fScrRevCur = revLive.head? := by
    rw [heapPtr_congr hs2_scr_eq]
    exact heapPtr_setHeapPtr_self s1.heap (by rw [hs1_len]; exact hr.wsScratch_lt) _ _
  have hs2_scr_tx : heapPtr s2.heap M.wsScratch fScrTargetX =
      heapPtr x0.heap M.wsScratch fScrTargetX := by
    rw [heapPtr_congr hs2_scr_eq]
    rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide), heapPtr_congr hs1_scr_eq]
  have hs2_scr_val : heapData s2.heap M.wsScratch fWsVal = heapData x0.heap M.wsScratch fWsVal := by
    rw [heapData_congr hs2_scr_eq]; simp only [h_1, heapData_setHeapPtr]
    exact heapData_congr hs1_scr_eq
  have hM0_blocks_nil : M0.buckets.flatMap WSBucket.epochBlock = [] :=
    hrep0.chron_eq_blocks.symm.trans hM0_chron
  have hM0_fib_empty : (⋃ B ∈ M0.buckets, B.fibMeta) = ∅ := by
    ext a; simp only [Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false, iff_false, not_exists]
    rintro B ⟨hB, haB⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
    have hsp := hrep0.bucket_spec i hi
    cases hocc : (M0.buckets[i]'hi).occupant with
    | none => simp [WSBucket.fibMeta_eq_elim, hocc] at haB
    | some val =>
      rcases val with ⟨_, _, _, _, blk⟩
      simp only [hocc] at hsp
      have hsub : blk = [] := by
        have hnil := List.flatMap_eq_nil_iff.mp hM0_blocks_nil (M0.buckets[i]'hi)
          (List.getElem_mem hi)
        simpa [WSBucket.epochBlock_eq_elim, hocc] using hnil
      have hlen_pos : 0 < blk.length := by rw [hsp.2.2.1]; exact Nat.two_pow_pos _
      rw [hsub] at hlen_pos; simp at hlen_pos
  have hT0_ge : ∀ u ∈ T0.nodes, x0.heap.length ≤ u :=
    hM0_T_ge T0 (by simpa [hM0_hdr] using hc2_0.hdr_idxRoot)
  have hdisj_rev_pool : Disjoint {a | a ∈ revLive}
      (wsCorePool M.wsHdr M.wsScratch M0.buckets T0.nodes M0.rankNodes M0.ufRankNodes) :=
    Set.disjoint_left.mpr fun a ha hp => by
      have hac : a ∈ M.chron := hlive_sub.subset (List.mem_reverse.mp ha)
      have halt : a < x0.heap.length := hr.chron_ll.mem_lt hac
      simp only [mem_wsCorePool_iff, Set.mem_union, Set.mem_ofPred_eq, hM0_ufrk, hM0_blocks_nil,
        hM0_fib_empty, Finset.notMem_empty, List.not_mem_nil, Set.mem_empty_iff_false,
          or_false] at hp
      rcases hp with (((hm | hb) | hiT) | hrk)
      · rcases hm with rfl | rfl
        · exact hhdr_nchron hac
        · exact hscr_nchron hac
      · exact Nat.not_lt_of_ge (hM0_bkt_ge a hb) halt
      · exact Nat.not_lt_of_ge (hT0_ge a hiT) halt
      · exact Nat.not_lt_of_ge (hM0_rk_ge a hrk) halt
  have hM0_pot_zero : wsCoreFibPot M0.buckets + M0.uf.potential + wsCoreCntPot M0.buckets = 0 := by
    have h0 := hM0_pot
    rw [WSModel.potential_eq_sum, hM0_chron, List.length_nil, Nat.mul_zero, Nat.add_zero] at h0
    change wsCoreFibPot M0.buckets + M0.uf.potential + wsCoreCntPot M0.buckets = 0
    exact h0
  -- Step 3: load `revLive.head?` and run Pass 3 loop (`wp_wsRebuildPass3`).
  refine WP_seq_loadPtr_val (a := M.wsHdr) (v := some M.wsScratch) hs2_hdr hc2_0.wsHdr_lt
    hc2_0.wsHdr_scratch_ptr ?_
  refine WP_seq_loadPtr_val (a := M.wsScratch) (v := revLive.head?) ptr_setPtr_self
    (by simp [State.heap_setPtr, hc2_0.wsScratch_lt])
    (by simp only [State.heap_setPtr]; exact hs2_scr_rev) ?_
  refine (wp_wsRebuildPass3 M.wsHdr M.wsScratch revLive [] M0.buckets M0.rankNodes M0.uf
    M0.ufRankNodes [] ((s2.setPtr rWsScr (some M.wsScratch)).setPtr rWsX revLive.head?) T0
    ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hs2_null))
    ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans hs2_hdr))
    ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self)
    ptr_setPtr_self
    (by simp only [State.heap_setPtr]
        exact hs1_ll.transport hs2_rev_eq (by rw [hs1_len]; exact h2_ge_x0))
    (by simp only [State.heap_setPtr]
        have := hrep0.chron_ll; simpa [hM0_hdr, hM0_chron] using this)
    (by simp only [State.heap_setPtr]
        have := hrep0.surplus_ll; simpa [hM0_hdr, hM0_sur] using this)
    (by simp only [State.heap_setPtr]
        have := hrep0.deficit_ll.head?_eq; simpa [hM0_hdr, hM0_def] using this)
    List.nodup_nil rfl hM0_blocks_nil.symm (fun _ => hM0_blen) hc2_0 hdisj_rev_pool
    (by simp) (by simp) hrev_nd
    (fun a ha => by
      simp only [State.heap_setPtr]
      rw [heapPtr_congr (hs2_rev_eq a ha), hs1_fld a fAlive (by decide)]
      exact hlive_alive a (List.mem_reverse.mp ha))
    (fun a ha => by
      simp only [State.heap_setPtr]
      rw [heapData_congr (hs2_rev_eq a ha), hs1_dat a fWsVal]
      exact hlive_val a (List.mem_reverse.mp ha))).mono ?_
  rintro y t3 ⟨buckets', rankNodes', uf', ufRankNodes', surplus', T', hy_null, hy_hdr,
    hblk', hempty', ht3, hc', hy_chron, hsur'_nd, hsur'_len, hy_sur, hy_def, hdisj_sp',
    hy_alive, hy_val, hy_tx, hy_scrv⟩
  simp only [revLive, List.reverse_reverse, List.append_nil] at hblk' hempty' ht3 hy_chron hsur'_len
  simp only [State.heap_setPtr, revLive, List.reverse_reverse, List.append_nil] at hy_alive hy_val
  simp only [State.heap_setPtr] at hy_tx hy_scrv
  let M' : WSModel α := {
    wsHdr := M.wsHdr
    wsScratch := M.wsScratch
    buckets := buckets'
    rankNodes := rankNodes'
    uf := uf'
    ufRankNodes := ufRankNodes'
    chron := liveChron
    surplusNodes := surplus'
    deficitNodes := [] }
  have hpot_le : (t3 + 1 + 1 + t2 + 1 + 1 + t1 + 1 + 1) + M'.potential ≤ M.potential := by
    have hM'_pot : M'.potential = wsCoreFibPot buckets' + uf'.potential +
        wsCoreCntPot buckets' + cWsReb * H.size := by
      simp only [WSModel.potential_eq_sum, M', hlive_len]; rfl
    have hM_pot_ge : cWsReb * M.chron.length ≤ M.potential := by
      simp only [WSModel.potential_eq_sum]; omega
    have hrev_len : liveChron.reverse.length = H.size := by simp [hlive_len]
    rw [hrev_len, hM0_pot_zero] at ht3
    have hcr : cWsReb = 1200000 := rfl
    rw [hcr] at hM'_pot hM_pot_ge
    omega
  refine ⟨M', hy_null, hy_hdr, rfl, rfl, rfl, hlive_len, hempty', hpot_le,
    hy_tx.trans hs2_scr_tx, hy_scrv.trans hs2_scr_val, ?_⟩
  -- Birth-order preservation along `liveChron` and age bound via `strict_dec_birth_age_bound`.
  let birthOf (a : ℕ) : ℕ :=
    if h : ∃ j ∈ H.live, handles[j]? = some (some a) then H.birth (Classical.choose h) else 0
  have hbirthOf_eq : ∀ j ∈ H.live, ∀ a, handles[j]? = some (some a) → birthOf a = H.birth j := by
    intro j hj a hget
    have hex : ∃ j' ∈ H.live, handles[j']? = some (some a) := ⟨j, hj, hget⟩
    simp only [birthOf, hex, ↓reduceDIte]
    obtain ⟨hj', hget'⟩ := Classical.choose_spec hex
    exact congrArg H.birth (hr.live_inj _ hj' j hj a hget' hget)
  have hchron_birth_strict : ∀ p q (hp : p < liveChron.length) (hq : q < liveChron.length),
      p < q → ∀ j₁ ∈ H.live, ∀ j₂ ∈ H.live,
      handles[j₁]? = some (some (liveChron[p]'hp)) →
      handles[j₂]? = some (some (liveChron[q]'hq)) → H.birth j₂ < H.birth j₁ := by
    have hdec_M : ∀ p q (hp : p < M.chron.length) (hq : q < M.chron.length), p < q →
        (∀ j₁ ∈ H.live, handles[j₁]? = some (some (M.chron[p]'hp)) →
          ∀ j₂ ∈ H.live, handles[j₂]? = some (some (M.chron[q]'hq)) → H.birth j₂ < H.birth j₁) :=
      fun p q hp hq hpq j₁ hj₁ h1 j₂ hj₂ h2 =>
        hr.chron_birth_strict p q hp hq hpq j₁ hj₁ j₂ hj₂ h1 h2
    have hdec_L := sublist_strict_rel
      (R := fun a b => ∀ j₁ ∈ H.live, handles[j₁]? = some (some a) →
        ∀ j₂ ∈ H.live, handles[j₂]? = some (some b) → H.birth j₂ < H.birth j₁)
      hlive_sub hdec_M
    exact fun p q hp hq hpq j₁ hj₁ j₂ hj₂ h1 h2 => hdec_L p q hp hq hpq j₁ hj₁ h1 j₂ hj₂ h2
  refine hc'.toWSRep (H := H) (M := M') (handles := handles)
    hr.handles_len
    (fun j hj => by
      obtain ⟨a, ha_get, _⟩ := hr.live_handle j hj
      exact ⟨a, ha_get, (hlive_iff a).mpr ⟨j, hj, ha_get⟩⟩)
    hr.live_inj
    hblk'.symm
    hy_chron
    hchron_birth_strict
    (fun p hp j hj hget => by
      have hbound := strict_dec_birth_age_bound (birth := birthOf) (pushCount := H.pushCount)
        (xs := liveChron)
        (fun a ha => by
          obtain ⟨j', hj', hget'⟩ := (hlive_iff a).mp ha
          rw [hbirthOf_eq j' hj' a hget']; exact (H.birth_bounds j' hj').2)
        (fun p' q' hp' hq' hpq' => by
          obtain ⟨j₁, hj₁, h1⟩ := (hlive_iff (liveChron[p']'hp')).mp (List.getElem_mem hp')
          obtain ⟨j₂, hj₂, h2⟩ := (hlive_iff (liveChron[q']'hq')).mp (List.getElem_mem hq')
          rw [hbirthOf_eq j₁ hj₁ _ h1, hbirthOf_eq j₂ hj₂ _ h2]
          exact hchron_birth_strict p' q' hp' hq' hpq' j₁ hj₁ j₂ hj₂ h1 h2)
        p hp
      rw [hbirthOf_eq j hj _ hget] at hbound
      rw [H.age_of_mem hj]; omega)
    (fun a ha => by
      obtain ⟨j, hj, hget⟩ := (hlive_iff a).mp ha
      refine Or.inl ⟨?_, j, hj, hget⟩
      rw [hy_alive a ha, heapPtr_congr (hs2_rev_eq a (List.mem_reverse.mpr ha)),
        hs1_fld a fAlive (by decide)]
      exact hlive_alive a ha)
    (fun j hj a hget v hv => by
      have ha : a ∈ liveChron := (hlive_iff a).mpr ⟨j, hj, hget⟩
      rw [hy_val a ha, heapData_congr (hs2_rev_eq a (List.mem_reverse.mpr ha)), hs1_dat a fWsVal]
      exact hr.live_key_eq j hj a hget v hv)
    hsur'_nd List.nodup_nil hy_sur
    (by rw [hy_def]; exact LinkedList.nil_none _ _)
    (Or.inr rfl)
    (by simp only [M', hsur'_len, hlive_len, List.length_nil]; omega)
    (by simpa [M'] using hdisj_sp'.symm)

end WSRebuild

end Papers.arxiv_2604_24134
