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

public import Papers.arxiv_2606_27120.SierpinskiBounds

/-!
# Sierpiński Graph Clique-Exit Loop and Small-Base Cases

Shared Runner clique-exit machinery and small-base cases (`p ≤ 2` and `p = 3, k ≥ 2`) for
Theorem `\label{thm:sierpinski}` in Subsection 5.2 of Jakovac,
Klavžar, Mikalački, and Taranenko, *Maker-Breaker Sabotage Game* (`arXiv:2606.27120`), proved
under standard Lean axioms:

* **Clique exit & loop lemmas**: `complete_clique_blockerVal_ge_sub_two` and
  `sierpinski_clique_exit_runner_loop`.
* **Small base (`p ≤ 2`)**: `sabotageNumber_sierpinskiGraph_completeGraph_le_two`.
* **Base `p = 3`, `k ≥ 2`**: `sabotageNumber_sierpinskiGraph_three` proving
  $\mathrm{sab}(S_3^k) = 3$, together with the counterexample witness
  `sabotageNumber_sierpinskiGraph_three_three_ne_four` showing $\mathrm{sab}(S_3^3) \ne 4$.
-/

public section

namespace Papers.arxiv_2606_27120

open SimpleGraph

section SierpinskiLoop

private lemma sym2_ne_of_notMem {α : Type*} {x y a b : α}
    (hx : x ≠ a ∧ x ≠ b) : s(x, y) ≠ s(a, b) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hx.1 h1
  · exact hx.2 h1

/-! #### Clique Lower Bound via `sabotageNumber_top` -/

/-- Inside a clique `C` of size `m ≥ 4` with `v ∈ C`, `C ∩ vis = {v}`, and all edges of `C`
present in `rem`, Runner guarantees at least `(m - 2) + (vis \ C).card` visited vertices
starting from Blocker's turn at `v`. This follows directly from `sabotageNumber_top` on a
subclique of size `m - 1` avoiding Blocker's first deletion. -/
theorem complete_clique_blockerVal_ge_sub_two {W : Type*} [Fintype W] [DecidableEq W]
    {C : Finset W} {v : W} {vis : Finset W} {rem : Finset (Sym2 W)}
    (hm : 4 ≤ C.card) (hvC : v ∈ C) (hinter : C ∩ vis = {v})
    (hrem : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → s(x, y) ∈ rem) :
    (C.card - 2) + (vis \ C).card ≤ sabotageBlockerVal v vis rem := by
  classical
  have hCe_card : (C.erase v).card = C.card - 1 := Finset.card_erase_of_mem hvC
  obtain ⟨w₀, hw₀_er⟩ := Finset.card_pos.mp (by omega : 0 < (C.erase v).card)
  obtain ⟨hw₀_ne, hw₀_C⟩ := Finset.mem_erase.mp hw₀_er
  rw [le_sabotageBlockerVal_iff ⟨s(v, w₀), hrem v hvC w₀ hw₀_C hw₀_ne.symm⟩]
  intro e _
  -- Pick `z ∈ C.erase v` so that `e` has no edge inside `C' = C.erase z`
  have hex_z : ∃ z ∈ C.erase v, ∀ x ∈ C.erase z, ∀ y ∈ C.erase z, x ≠ y → s(x, y) ≠ e := by
    by_cases he_in : ∃ z ∈ C.erase v, z ∈ e
    · obtain ⟨z, hz_er, hze⟩ := he_in
      refine ⟨z, hz_er, fun x hx y hy _ heq ↦ ?_⟩
      rcases Sym2.mem_iff.mp (heq ▸ hze) with rfl | rfl
      · exact (Finset.mem_erase.mp hx).1 rfl
      · exact (Finset.mem_erase.mp hy).1 rfl
    · push Not at he_in
      refine ⟨w₀, hw₀_er, fun x hx y hy hxy heq ↦ ?_⟩
      have hxC := Finset.mem_of_mem_erase hx
      have hyC := Finset.mem_of_mem_erase hy
      by_cases hxv : x = v
      · exact he_in y (Finset.mem_erase.mpr ⟨fun hyv ↦ hxy (hxv.trans hyv.symm), hyC⟩)
          (heq ▸ Sym2.mem_mk_right x y)
      · exact he_in x (Finset.mem_erase.mpr ⟨hxv, hxC⟩) (heq ▸ Sym2.mem_mk_left x y)
  obtain ⟨z, hz_er, hC'_ne_e⟩ := hex_z
  obtain ⟨hzv, hzC⟩ := Finset.mem_erase.mp hz_er
  let C' := C.erase z
  have hC'_card : C'.card = C.card - 1 := Finset.card_erase_of_mem hzC
  have hvC' : v ∈ C' := Finset.mem_erase.mpr ⟨hzv.symm, hvC⟩
  have hC'_er_card : (C'.erase v).card = C.card - 2 := by
    rw [Finset.card_erase_of_mem hvC', hC'_card]; omega
  obtain ⟨w, hw_er⟩ := Finset.card_pos.mp (by omega : 0 < (C'.erase v).card)
  obtain ⟨hwv, hwC'⟩ := Finset.mem_erase.mp hw_er
  have hwC : w ∈ C := Finset.mem_of_mem_erase hwC'
  have hvw_mem : s(v, w) ∈ rem.erase e := Finset.mem_erase.mpr
    ⟨hC'_ne_e v hvC' w hwC' hwv.symm, hrem v hvC w hwC hwv.symm⟩
  refine le_trans ?_ (le_sabotageRunnerVal_of_mem hwv hvw_mem)
  -- Restrict to `C'` (size `C.card - 1 ≥ 3`) where `C' ∩ insert w vis = {v, w}` and
  -- `(insert w vis) \ C' = vis \ C`
  let rem₁ := (rem.erase e).erase s(v, w)
  let remC' := rem₁.filter fun f ↦ ∀ u ∈ f, u ∈ C'
  have hmono : sabotageBlockerVal w (insert w vis) remC' ≤
      sabotageBlockerVal w (insert w vis) rem₁ :=
    sabotageBlockerVal_mono_rem (Finset.filter_subset _ _)
  have hclosed : ∀ x ∈ C', ∀ y ∉ C', s(x, y) ∉ remC' := fun _ _ y hy hm ↦
    hy ((Finset.mem_filter.mp hm).2 y (Sym2.mem_mk_right _ _))
  have hfilt_idem : (remC'.filter fun f ↦ ∀ u ∈ f, u ∈ C') = remC' :=
    Finset.filter_eq_self.mpr fun _ hf ↦ (Finset.mem_filter.mp hf).2
  have hv_vis : v ∈ vis := (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self v)).2
  have hinter' : insert w vis ∩ C' = {v, w} := by
    ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hu_ins, huC'⟩ ↦ hu_ins.elim Or.inr fun hu_vis ↦
        Or.inl (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr
          ⟨Finset.mem_of_mem_erase huC', hu_vis⟩)),
      fun h ↦ h.elim (fun huv ↦ ⟨Or.inr (huv ▸ hv_vis), huv ▸ hvC'⟩)
        (fun huw ↦ ⟨Or.inl huw, huw ▸ hwC'⟩)⟩
  have hsdiff' : insert w vis \ C' = vis \ C := by
    ext u; simp only [Finset.mem_sdiff, Finset.mem_insert]
    refine ⟨fun ⟨hu_ins, hu_notC'⟩ ↦ ?_,
      fun ⟨hu_vis, hu_notC⟩ ↦ ⟨Or.inr hu_vis, fun h ↦ hu_notC (Finset.mem_of_mem_erase h)⟩⟩
    have hu_vis : u ∈ vis := hu_ins.resolve_left fun h ↦ hu_notC' (h ▸ hwC')
    refine ⟨hu_vis, fun huC ↦ hu_notC' (Finset.mem_erase.mpr ⟨fun huz ↦ hzv ?_, huC⟩)⟩
    exact huz.symm.trans (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨huC, hu_vis⟩))
  rw [sabotageBlockerVal_closed_eq hwC' hclosed, hfilt_idem, hinter', hsdiff'] at hmono
  refine le_trans ?_ hmono
  refine Nat.add_le_add_right ?_ _
  -- Transport `sabotageNumber (⊤ : SimpleGraph C') = C'.card - 1 = C.card - 2` into `W`
  have hcardC' : Fintype.card C' = C.card - 1 := by rw [Fintype.card_coe, hC'_card]
  have hsab : sabotageNumber (⊤ : SimpleGraph C') = C.card - 2 := by
    rw [sabotageNumber_top (by omega : 3 ≤ Fintype.card C'), hcardC']; omega
  have hne_top : (⊤ : SimpleGraph C').edgeSet.Nonempty := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card C')
    exact ⟨s(a, b), (⊤ : SimpleGraph C').mem_edgeSet.mpr hab⟩
  obtain ⟨u₀, v₀, hadj₀, hval₀⟩ := exists_adj_sabotageBlockerVal_eq hne_top
  rw [hsab] at hval₀
  let v' : C' := ⟨v, hvC'⟩
  let w' : C' := ⟨w, hwC'⟩
  have hvw' : v' ≠ w' := fun h ↦ hwv (congrArg Subtype.val h).symm
  -- Build a bijection `σ : C' ≃ C'` mapping `u₀ ↦ v'` and `v₀ ↦ w'`
  let σ₁ : C' ≃ C' := Equiv.swap v₀ w'
  let σ : C' ≃ C' := σ₁.trans (Equiv.swap (σ₁ u₀) v')
  have hσ_v₀ : σ v₀ = w' := by
    simp only [σ, Equiv.trans_apply, σ₁, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne ?_ hvw'.symm
    intro h
    have : σ₁ u₀ = σ₁ v₀ := h.symm.trans (Equiv.swap_apply_left v₀ w').symm
    exact hadj₀.ne (σ₁.injective this)
  have hσ_u₀ : σ u₀ = v' := by
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left]
  let g : C' → W := fun x ↦ (σ x).1
  have hg_inj : Function.Injective g := Subtype.val_injective.comp σ.injective
  have himg_vis : ({u₀, v₀} : Finset C').image g = {v, w} := by
    ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, rfl | rfl, rfl⟩
      · left; simp [g, hσ_u₀, v']
      · right; simp [g, hσ_v₀, w']
    · rintro (rfl | rfl)
      · exact ⟨u₀, Or.inl rfl, by simp [g, hσ_u₀, v']⟩
      · exact ⟨v₀, Or.inr rfl, by simp [g, hσ_v₀, w']⟩
  have himg_rem :
      ((⊤ : SimpleGraph C').edgeFinset.erase s(u₀, v₀)).image (Sym2.map g) ⊆ remC' := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨f', hf', rfl⟩
    induction f' using Sym2.ind with
    | _ a b =>
      obtain ⟨hne_uv, hf'_mem⟩ := Finset.mem_erase.mp hf'
      have hab : a ≠ b := (⊤ : SimpleGraph C').mem_edgeSet.mp (mem_edgeFinset.mp hf'_mem)
      have hgab : g a ≠ g b := fun h ↦ hab (hg_inj h)
      have hgaC' : g a ∈ C' := (σ a).2
      have hgbC' : g b ∈ C' := (σ b).2
      change s(g a, g b) ∈ remC'
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun heq ↦ hne_uv ?_,
        Finset.mem_erase.mpr ⟨hC'_ne_e (g a) hgaC' (g b) hgbC' hgab,
          hrem (g a) (Finset.mem_of_mem_erase hgaC') (g b) (Finset.mem_of_mem_erase hgbC') hgab⟩⟩,
        fun u hu ↦ by rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption⟩
      have hgu₀ : g u₀ = v := by simp [g, hσ_u₀, v']
      have hgv₀ : g v₀ = w := by simp [g, hσ_v₀, w']
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [hg_inj (ha.trans hgu₀.symm), hg_inj (hb.trans hgv₀.symm)]
      · rw [hg_inj (ha.trans hgv₀.symm), hg_inj (hb.trans hgu₀.symm), Sym2.eq_swap]
  have himg_eq := sabotageBlockerVal_image hg_inj v₀ {u₀, v₀}
    ((⊤ : SimpleGraph C').edgeFinset.erase s(u₀, v₀))
  have hgv₀ : g v₀ = w := by simp [g, hσ_v₀, w']
  rw [hval₀, hgv₀, himg_vis] at himg_eq
  exact himg_eq.symm.le.trans (sabotageBlockerVal_mono_rem himg_rem)

/-! #### Small Base Cases ($p \le 2$ and $p = 3, k \ge 2$) -/

theorem sabotageNumber_sierpinskiGraph_completeGraph_le_two {k p : ℕ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    sabotageNumber ((completeGraph (Fin p)).sierpinskiGraph k) = p := by
  classical
  rcases eq_or_lt_of_le hp with rfl | hlt
  · have hcard : Fintype.card (Fin k → Fin 1) = 1 := by simp
    exact le_antisymm ((sabotageNumber_le_card _).trans_eq hcard) (one_le_sabotageNumber _)
  · have hp_eq : p = 2 := by omega
    subst hp_eq
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    let H := (completeGraph (Fin 2)).sierpinskiGraph (r + 1)
    apply le_antisymm
    · refine sabotageNumber_le_two_of_forall_degree_le_two fun x ↦ ?_
      rw [← card_neighborFinset_eq_degree]
      let twin : Fin (r + 1) → Fin 2 := Function.update x (Fin.last r) (x (Fin.last r) + 1)
      have hsame_twin : ∀ z, H.Adj x z → sameSierpinskiCopy r x z → z = twin := by
        intro z hadj hsame
        have hne := (sierpinskiGraph_succ_adj_of_sameCopy hsame).mp hadj
        have hx2 := (x (Fin.last r)).isLt
        have hz2 := (z (Fin.last r)).isLt
        have hne' : x (Fin.last r) ≠ z (Fin.last r) := by simpa using hne
        have hval : (x (Fin.last r)).1 ≠ (z (Fin.last r)).1 := Fin.val_ne_of_ne hne'
        exact funext fun i ↦ by
          rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hi
          · ext; simp [twin, Fin.val_add]; omega
          · simp [twin, ne_of_lt hi, ((sameSierpinskiCopy_def _ _ _).mp hsame i hi).symm]
      by_cases hlink : ∃ y, H.Adj x y ∧ ¬ sameSierpinskiCopy r x y
      · obtain ⟨y₀, hadj₀, hdiff₀⟩ := hlink
        have hsub : H.neighborFinset x ⊆ {twin, y₀} := by
          intro z hz
          have hadj := (mem_neighborFinset H x z).mp hz
          by_cases hsame : sameSierpinskiCopy r x z
          · simp [hsame_twin z hadj hsame]
          · simp [sierpinski_linking_unique hadj hsame hadj₀ hdiff₀]
        exact (Finset.card_le_card hsub).trans (by simpa using Finset.card_insert_le twin {y₀})
      · push Not at hlink
        have hsub : H.neighborFinset x ⊆ {twin} := by
          intro z hz
          have hadj := (mem_neighborFinset H x z).mp hz
          simp [hsame_twin z hadj (hlink z hadj)]
        exact (Finset.card_le_card hsub).trans (by simp)
    · have hconn : H.Connected := (connected_top (V := Fin 2)).sierpinskiGraph (r + 1)
      have hcard : 1 < Fintype.card (Fin (r + 1) → Fin 2) := by simp
      obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card hcard
      obtain ⟨p⟩ := hconn.preconnected u v
      cases p with
      | nil => exact absurd rfl huv
      | cons hadj _ => exact two_le_sabotageNumber_of_adj hadj

private lemma sabotageNumber_sierpinskiGraph_three_le {r : ℕ} :
    sabotageNumber ((completeGraph (Fin 3)).sierpinskiGraph (r + 2)) ≤ 3 := by
  classical
  have hne : ((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).edgeSet.Nonempty := by
    let u := Function.const (Fin (r + 2)) (0 : Fin 3)
    let v := Function.update u (Fin.last (r + 1)) (1 : Fin 3)
    have hadj : ((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).Adj u v :=
      (sierpinskiGraph_succ_adj_of_sameCopy
        ((sameSierpinskiCopy_def _ _ _).mpr fun i hi ↦ by simp [u, v, ne_of_lt hi])).mpr
        (by simp [u, v])
    exact ⟨s(u, v), ((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).mem_edgeSet.mpr hadj⟩
  rw [sabotageNumber_le_iff_of_edgeSet_nonempty hne]
  intro u v huv
  by_cases hsame : sameSierpinskiCopy (r + 1) u v
  · let C := sierpinskiCopyFinset (Fin 3) (r + 1) (Fin.init v)
    have hsdiff : ({u, v} \ C).card = 0 := Finset.card_eq_zero.mpr
      (Finset.sdiff_eq_empty_iff_subset.mpr fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with hxu | hxv
        · exact hxu ▸ mem_sierpinskiCopyFinset_init_iff.mpr hsame.symm
        · rw [Finset.mem_singleton.mp hxv]; exact mem_sierpinskiCopyFinset_self v)
    exact (sabotageBlockerVal_sierpinski_copy_trap (Finset.erase_subset _ _)).trans
      (by rw [hsdiff]; simp)
  · generalize hrem₀ :
        ((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).edgeFinset.erase s(u, v) = rem₀
    have hrem₀_sub : rem₀ ⊆ ((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).edgeFinset :=
      hrem₀ ▸ Finset.erase_subset _ _
    let C := sierpinskiCopyFinset (Fin 3) (r + 1) (Fin.init v)
    have hvC : v ∈ C := mem_sierpinskiCopyFinset_self v
    have hu_notC : u ∉ C := fun huC ↦ hsame ((mem_sierpinskiCopyFinset_init_iff.mp huC).symm)
    have hcard_er : (C.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hvC, card_sierpinskiCopyFinset, Fintype.card_fin]
    obtain ⟨a, b, hab, hCab⟩ := Finset.card_eq_two.mp hcard_er
    have haC : a ∈ C := Finset.mem_of_mem_erase (hCab ▸ Finset.mem_insert_self a {b})
    have hbC : b ∈ C :=
      Finset.mem_of_mem_erase (hCab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hab_mem₀ : s(a, b) ∈ rem₀ := by
      rw [← hrem₀]
      refine Finset.mem_erase.mpr ⟨sym2_ne_of_notMem ⟨fun h ↦ hu_notC (h ▸ haC), fun h ↦
        (Finset.mem_erase.mp (hCab ▸ Finset.mem_insert_self a {b})).1 h⟩,
        mem_edgeFinset.mpr (((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).mem_edgeSet.mpr
          (completeGraph_sierpinskiCopy_adj haC hbC hab))⟩
    rw [sabotageBlockerVal_le_iff ⟨_, hab_mem₀⟩]
    refine ⟨s(a, b), hab_mem₀, sabotageRunnerVal_le_iff.mpr
      ⟨(Finset.card_pair huv.ne).le.trans (by omega), fun x hxv hx_mem ↦ ?_⟩⟩
    have hadj_vx : ((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).Adj v x :=
      ((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).mem_edgeSet.mp
        (mem_edgeFinset.mp (hrem₀_sub (Finset.mem_of_mem_erase hx_mem)))
    have hxC : x ∈ C := by
      by_contra hx_notC
      have hxu := sierpinski_linking_unique hadj_vx
        (fun h ↦ hx_notC (mem_sierpinskiCopyFinset_init_iff.mpr h)) huv.symm fun h ↦ hsame h.symm
      have hmem₀ : s(v, x) ∈ rem₀ := Finset.mem_of_mem_erase hx_mem
      rw [← hrem₀] at hmem₀
      exact (Finset.mem_erase.mp hmem₀).1 (by rw [hxu, Sym2.eq_swap])
    have hx_ab : x = a ∨ x = b := by
      have hx_er : x ∈ C.erase v := Finset.mem_erase.mpr ⟨hxv, hxC⟩
      rw [hCab] at hx_er; simpa using hx_er
    let y := if x = a then b else a
    have hy_not_rem₂ : s(x, y) ∉ rem₀.erase s(a, b) := by
      intro hm
      have hne_ab := (Finset.mem_erase.mp hm).1
      rcases hx_ab with hxa | hxb
      · simp [y, hxa] at hne_ab
      · simp [y, hxb, hab.symm, Sym2.eq_swap] at hne_ab
    have hcard3 : (insert x ({u, v} : Finset (Fin (r + 2) → Fin 3))).card ≤ 3 :=
      (Finset.card_insert_le x {u, v}).trans (by rw [Finset.card_pair huv.ne])
    generalize hrem₂ : (rem₀.erase s(a, b)).erase s(v, x) = rem₂
    have hno_C_move : ∀ w, w ≠ x → w ∈ C → s(x, w) ∉ rem₂ := by
      intro w hwx hwC hw_rem₂
      rw [← hrem₂] at hw_rem₂
      have hw_er : w ∈ C.erase v := Finset.mem_erase.mpr ⟨fun hwv ↦ by
        rw [hwv] at hw_rem₂
        exact (Finset.mem_erase.mp hw_rem₂).1 Sym2.eq_swap, hwC⟩
      rw [hCab] at hw_er
      have hw_eq_y : w = y := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_er
        rcases hx_ab with hxa | hxb <;> rcases hw_er with hwa | hwb
        · exact absurd (hwa.trans hxa.symm) hwx
        · simp [y, hxa, hwb]
        · simp [y, hxb, hab.symm, hwa]
        · exact absurd (hwb.trans hxb.symm) hwx
      rw [hw_eq_y] at hw_rem₂
      exact hy_not_rem₂ (Finset.mem_of_mem_erase hw_rem₂)
    rcases rem₂.eq_empty_or_nonempty with hempty₂ | ⟨e₂, he₂⟩
    · rw [hempty₂, sabotageBlockerVal_empty]; exact hcard3
    · rw [sabotageBlockerVal_le_iff ⟨_, he₂⟩]
      by_cases hex_link : ∃ z, z ∉ C ∧ s(x, z) ∈ rem₂
      · obtain ⟨z₀, hz₀_notC, hz₀_mem⟩ := hex_link
        refine ⟨s(x, z₀), hz₀_mem, ?_⟩
        rw [sabotageRunnerVal_eq_card_of_forall]
        · exact hcard3
        · intro w hwx hw_mem
          have hw_rem₂ := Finset.mem_of_mem_erase hw_mem
          by_cases hwC : w ∈ C
          · exact hno_C_move w hwx hwC hw_rem₂
          · have hw_rem₂' := hw_rem₂
            have hz₀_mem' := hz₀_mem
            rw [← hrem₂] at hw_rem₂' hz₀_mem'
            have hsame_x : ∀ z, z ∈ C ↔ sameSierpinskiCopy (r + 1) x z := fun z ↦ by
              rw [show C = sierpinskiCopyFinset (Fin 3) (r + 1) (Fin.init x) from
                sierpinskiCopyFinset_eq_of_mem hxC, mem_sierpinskiCopyFinset_init_iff]
            have hadj_xw : ((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).Adj x w :=
              ((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).mem_edgeSet.mp
                (mem_edgeFinset.mp (hrem₀_sub (Finset.mem_of_mem_erase
                  (Finset.mem_of_mem_erase hw_rem₂'))))
            have hadj_xz₀ : ((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).Adj x z₀ :=
              ((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).mem_edgeSet.mp
                (mem_edgeFinset.mp (hrem₀_sub (Finset.mem_of_mem_erase
                  (Finset.mem_of_mem_erase hz₀_mem'))))
            have hwz₀ := sierpinski_linking_unique hadj_xw ((hsame_x w).not.mp hwC)
              hadj_xz₀ ((hsame_x z₀).not.mp hz₀_notC)
            exact (Finset.mem_erase.mp hw_mem).1 (congrArg (fun q ↦ s(x, q)) hwz₀)
      · push Not at hex_link
        refine ⟨e₂, he₂, ?_⟩
        rw [sabotageRunnerVal_eq_card_of_forall]
        · exact hcard3
        · intro w hwx hw_mem
          have hw_rem₂ := Finset.mem_of_mem_erase hw_mem
          by_cases hwC : w ∈ C
          · exact hno_C_move w hwx hwC hw_rem₂
          · exact hex_link w hwC hw_rem₂

private lemma three_le_sabotageNumber_sierpinskiGraph_three {r : ℕ} :
    3 ≤ sabotageNumber ((completeGraph (Fin 3)).sierpinskiGraph (r + 2)) := by
  classical
  let s₀ : Fin (r + 1) → Fin 3 := Fin.snoc (fun _ ↦ 0) 0
  let v₀ : Fin (r + 2) → Fin 3 := Fin.snoc (Fin.snoc (fun _ ↦ 0) 1) 0
  let v₁ : Fin (r + 2) → Fin 3 := Fin.snoc s₀ 1
  have hadj01 : ((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).Adj v₀ v₁ := by
    refine sierpinskiGraph_adj_iff.mpr ⟨(Fin.last r).castSucc, fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr
        (ne_of_lt (lt_trans hi (Fin.castSucc_lt_last _)))
      obtain ⟨q, rfl⟩ := Fin.exists_castSucc_eq.mpr
        (ne_of_lt (Fin.castSucc_lt_castSucc_iff.mp hi))
      simp [v₀, v₁, s₀]
    · simp [v₀, v₁, s₀]
    · have hi_last : i = Fin.last (r + 1) := by
        ext; have hi1 := i.isLt
        have hi2 : r < i.1 := by simpa [Fin.lt_def] using hi
        simp; omega
      subst hi_last
      simp [v₀, v₁, s₀]
  have hv₁_ne : v₀ ≠ v₁ := hadj01.ne
  let w₁ : Fin (r + 2) → Fin 3 := Fin.snoc s₀ 0
  let w₂ : Fin (r + 2) → Fin 3 := Fin.snoc s₀ 2
  have hadj1 : ((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).Adj v₁ w₁ := by
    simpa [v₁, w₁, sierpinskiCopyEmb_apply] using
      ((sierpinskiCopyEmb (completeGraph (Fin 3)) (r + 1) s₀).map_rel_iff (a := (1 : Fin 3))
        (b := (0 : Fin 3))).mpr (by decide)
  have hadj2 : ((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).Adj v₁ w₂ := by
    simpa [v₁, w₂, sierpinskiCopyEmb_apply] using
      ((sierpinskiCopyEmb (completeGraph (Fin 3)) (r + 1) s₀).map_rel_iff (a := (1 : Fin 3))
        (b := (2 : Fin 3))).mpr (by decide)
  have hv₀_ne_s₀ : ∀ a : Fin 3, v₀ ≠ Fin.snoc s₀ a := fun a h ↦ by
    have := congrFun h (Fin.last r).castSucc
    simp [v₀, s₀] at this
  have hm1 : s(v₁, w₁) ∈ ((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).edgeFinset.erase
      s(v₀, v₁) :=
    Finset.mem_erase.mpr ⟨fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hv₁_ne h1.symm
      · exact (hv₀_ne_s₀ 0).symm h2,
      mem_edgeFinset.mpr (((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).mem_edgeSet.mpr hadj1)⟩
  have hm2 : s(v₁, w₂) ∈ ((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).edgeFinset.erase
      s(v₀, v₁) :=
    Finset.mem_erase.mpr ⟨fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hv₁_ne h1.symm
      · exact (hv₀_ne_s₀ 2).symm h2,
      mem_edgeFinset.mpr (((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).mem_edgeSet.mpr hadj2)⟩
  refine le_trans ?_ (le_sabotageNumber_of_adj hadj01)
  rw [le_sabotageBlockerVal_iff ⟨_, hm1⟩]
  intro e _
  have hstep : ∀ w, w ≠ v₁ → w ≠ v₀ →
      s(v₁, w) ∈
        (((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).edgeFinset.erase s(v₀, v₁)).erase e →
      3 ≤ sabotageRunnerVal v₁ {v₀, v₁}
        ((((completeGraph (Fin 3)).sierpinskiGraph (r + 2)).edgeFinset.erase
          s(v₀, v₁)).erase e) := by
    intro w hw1 hw0 hmem
    have hcard : (insert w ({v₀, v₁} : Finset (Fin (r + 2) → Fin 3))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hw0, hw1]), Finset.card_pair hv₁_ne]
    exact (hcard ▸ card_le_sabotageBlockerVal w _ _).trans
      (le_sabotageRunnerVal_of_mem hw1 hmem)
  by_cases he : e = s(v₁, w₁)
  · refine hstep w₂ (fun h ↦ by have := congrFun h (Fin.last (r + 1)); simp [w₂, v₁] at this)
      (hv₀_ne_s₀ 2).symm (Finset.mem_erase.mpr ⟨?_, hm2⟩)
    rw [he]; intro h12
    rcases Sym2.eq_iff.mp h12 with ⟨_, h⟩ | ⟨h, _⟩
    · have := congrFun h (Fin.last (r + 1)); simp [w₁, w₂] at this
    · have := congrFun h (Fin.last (r + 1)); simp [v₁, w₁] at this
  · exact hstep w₁ (fun h ↦ by have := congrFun h (Fin.last (r + 1)); simp [w₁, v₁] at this)
      (hv₀_ne_s₀ 0).symm (Finset.mem_erase.mpr ⟨Ne.symm he, hm1⟩)

/-- Exact sabotage number of `S_3^k` for all `k ≥ 2`:
`sabotageNumber ((completeGraph (Fin 3)).sierpinskiGraph k) = 3`. -/
theorem sabotageNumber_sierpinskiGraph_three {k : ℕ} (hk : 2 ≤ k) :
    sabotageNumber ((completeGraph (Fin 3)).sierpinskiGraph k) = 3 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  exact le_antisymm sabotageNumber_sierpinskiGraph_three_le
    three_le_sabotageNumber_sierpinskiGraph_three

/-- Counterexample witness for the erratum to Theorem `\label{thm:sierpinski}`: on $S_3^3$,
`sabotageNumber ((completeGraph (Fin 3)).sierpinskiGraph 3) = 3 ≠ 3 + 1`. -/
theorem sabotageNumber_sierpinskiGraph_three_three_ne_four :
    sabotageNumber ((completeGraph (Fin 3)).sierpinskiGraph 3) ≠ 3 + 1 := by
  rw [sabotageNumber_sierpinskiGraph_three (by omega)]
  omega

/-! #### Unified Clique-Exit Runner Loop (for both $S_p^2$ and $S_p^k$, $k \ge 3, p \ge 4$) -/

/-- Runner strategy on a clique `K` of size `m ≥ 3` whose unvisited vertices `u ∈ K \ vis` each
have an exit edge `s(u, y u)` into pairwise disjoint `p`-cliques `C u` (`p ≥ 4`, `m ≤ p`) disjoint
from `K`: starting from Runner's turn at `v ∈ K ∩ vis` with `(vis \ K).card = 1`, Runner guarantees
`m + 1` visited vertices whenever `U = K \ vis` has size `k ≥ 2`, every `C u` (`u ∈ U`) is disjoint
from `vis`, and at most one edge (recorded in `B` with `B.card ≤ 1`) is missing from the active
edges of `K` and `⋃_{u ∈ U} ({s(u, y u)} ∪ E(C u))`, with the base guard that when `k = 2` the
single edge inside `U` is not in `B`. -/
theorem sierpinski_clique_exit_runner_loop {W : Type*} [Fintype W] [DecidableEq W]
    {m p : ℕ} (hp : 4 ≤ p) (hmp : m ≤ p) {K : Finset W} (hK_card : K.card = m)
    {y : W → W} {C : W → Finset W}
    (hC_card : ∀ x ∈ K, (C x).card = p)
    (hyC : ∀ x ∈ K, y x ∈ C x)
    (hCK_disj : ∀ x ∈ K, Disjoint (C x) K)
    (hCC_disj : ∀ x₁ ∈ K, ∀ x₂ ∈ K, x₁ ≠ x₂ → Disjoint (C x₁) (C x₂)) :
    ∀ k : ℕ, 2 ≤ k →
      ∀ (v : W) (vis : Finset W) (rem : Finset (Sym2 W)) (B : Finset (Sym2 W)),
        v ∈ K →
        v ∈ vis →
        (K \ vis).card = k →
        (vis \ K).card = 1 →
        (∀ u ∈ K \ vis, Disjoint vis (C u)) →
        (∀ x ∈ K, ∀ z ∈ K, x ≠ z → s(x, z) ∉ B → (x ∈ K \ vis ∨ z ∈ K \ vis) → s(x, z) ∈ rem) →
        (∀ u ∈ K \ vis, s(u, y u) ∉ B → s(u, y u) ∈ rem) →
        (∀ u ∈ K \ vis, ∀ a ∈ C u, ∀ b ∈ C u, a ≠ b → s(a, b) ∉ B → s(a, b) ∈ rem) →
        B.card ≤ 1 →
        (k = 2 → ∀ a ∈ K \ vis, ∀ b ∈ K \ vis, a ≠ b → s(a, b) ∉ B) →
        m + 1 ≤ sabotageRunnerVal v vis rem
  | 0, hk, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, hk, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 2, _, v, vis, rem, B, hvK, hv_vis, hU_card, hout_card, hvis_disj, hrem_K, hrem_L, _, hB_card,
      hB_noU => by
      classical
      have : Nonempty (Sym2 W) := ⟨s(v, v)⟩
      have hm2 : 2 ≤ m := by
        have := Finset.card_le_card (Finset.sdiff_subset (s := K) (t := vis)); omega
      have hvis_card : vis.card = m - 1 := by
        have h1 := Finset.card_sdiff_add_card_inter K vis
        have h2 := Finset.card_sdiff_add_card_inter vis K
        rw [Finset.inter_comm] at h2
        omega
      obtain ⟨a, b, hab, hU_eq⟩ := Finset.card_eq_two.mp hU_card
      have haU : a ∈ K \ vis := by rw [hU_eq]; simp
      have hbU : b ∈ K \ vis := by rw [hU_eq]; simp
      have haK : a ∈ K := (Finset.mem_sdiff.mp haU).1
      have hbK : b ∈ K := (Finset.mem_sdiff.mp hbU).1
      have ha_vis : a ∉ vis := (Finset.mem_sdiff.mp haU).2
      have hb_vis : b ∉ vis := (Finset.mem_sdiff.mp hbU).2
      have hva : v ≠ a := fun h ↦ ha_vis (h ▸ hv_vis)
      have hvb : v ≠ b := fun h ↦ hb_vis (h ▸ hv_vis)
      have hab_notB : s(a, b) ∉ B := hB_noU rfl a haU b hbU hab
      have hpair_ne : ∀ (e : Sym2 W),
          (e ≠ s(v, a) ∧ e ≠ s(a, y a)) ∨ (e ≠ s(v, b) ∧ e ≠ s(b, y b)) := by
        intro e
        by_cases h1 : e = s(v, a) ∨ e = s(a, y a)
        · right
          rcases h1 with rfl | rfl
          · refine ⟨fun h ↦ hab (by
              rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h2, _⟩
              · exact h2
              · exact absurd h2 hvb),
              fun h ↦ (Finset.disjoint_left.mp (hCK_disj b hbK) (hyC b hbK)) ?_⟩
            rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2.symm ▸ haK
            · exact h1.symm ▸ hvK
          · refine ⟨fun h ↦ (Finset.disjoint_left.mp (hCK_disj a haK) (hyC a haK)) ?_,
              fun h ↦ (Finset.disjoint_left.mp (hCC_disj a haK b hbK hab) (hyC a haK)) ?_⟩
            · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact h2 ▸ hbK
              · exact h2 ▸ hvK
            · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact h2 ▸ hyC b hbK
              · exact (Finset.disjoint_left.mp (hCK_disj a haK) (hyC a haK) (h2 ▸ hbK)).elim
        · push Not at h1; exact Or.inl h1
      have hgood : (s(v, a) ∉ B ∧ s(a, y a) ∉ B) ∨ (s(v, b) ∉ B ∧ s(b, y b) ∉ B) := by
        rcases Finset.card_le_one_iff_subset_singleton.mp hB_card with ⟨e₀, he₀⟩
        rcases hpair_ne e₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨fun hm ↦ h1 (Finset.mem_singleton.mp (he₀ hm)).symm,
            fun hm ↦ h2 (Finset.mem_singleton.mp (he₀ hm)).symm⟩
        · exact Or.inr ⟨fun hm ↦ h1 (Finset.mem_singleton.mp (he₀ hm)).symm,
            fun hm ↦ h2 (Finset.mem_singleton.mp (he₀ hm)).symm⟩
      have hwin_two : ∀ x z : W, x ∈ K \ vis → z ∈ K \ vis → x ≠ z →
          s(v, x) ∉ B → s(x, y x) ∉ B → s(x, z) ∉ B →
          m + 1 ≤ sabotageRunnerVal v vis rem := by
        intro x z hxU hzU hxz hvx_nB hxy_nB hxz_nB
        have hxK := (Finset.mem_sdiff.mp hxU).1
        have hzK := (Finset.mem_sdiff.mp hzU).1
        have hx_vis := (Finset.mem_sdiff.mp hxU).2
        have hz_vis := (Finset.mem_sdiff.mp hzU).2
        have hvx : v ≠ x := fun h ↦ hx_vis (h ▸ hv_vis)
        have hxy_ne : x ≠ y x := fun h ↦
          Finset.disjoint_left.mp (hCK_disj x hxK) (hyC x hxK) (h ▸ hxK)
        have hyx_vis : y x ∉ vis := fun h ↦
          Finset.disjoint_left.mp (hvis_disj x hxU) h (hyC x hxK)
        have hvx_mem : s(v, x) ∈ rem := hrem_K v hvK x hxK hvx hvx_nB (Or.inr hxU)
        have hxz_mem : s(x, z) ∈ rem.erase s(v, x) := Finset.mem_erase.mpr ⟨fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hvx h1.symm
          · exact hz_vis (h2 ▸ hv_vis),
          hrem_K x hxK z hzK hxz hxz_nB (Or.inl hxU)⟩
        have hxy_mem : s(x, y x) ∈ rem.erase s(v, x) := Finset.mem_erase.mpr ⟨fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hvx h1.symm
          · exact Finset.disjoint_left.mp (hCK_disj x hxK) (hyC x hxK) (h2 ▸ hvK),
          hrem_L x hxU hxy_nB⟩
        refine le_trans ?_ (le_sabotageRunnerVal_of_mem hvx.symm hvx_mem)
        rw [le_sabotageBlockerVal_iff ⟨_, hxz_mem⟩]
        intro e _
        have hxz_ne_xy : s(x, z) ≠ s(x, y x) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Finset.disjoint_left.mp (hCK_disj x hxK) (hyC x hxK) (h2 ▸ hzK)
          · exact hxz h2.symm
        by_cases he : e = s(x, z)
        · have hmem' : s(x, y x) ∈ (rem.erase s(v, x)).erase e :=
            Finset.mem_erase.mpr ⟨fun h ↦ hxz_ne_xy (he ▸ h.symm), hxy_mem⟩
          have hcard' : (insert (y x) (insert x vis)).card = m + 1 := by
            rw [Finset.card_insert_of_notMem (by simp [hxy_ne.symm, hyx_vis]),
              Finset.card_insert_of_notMem hx_vis, hvis_card]; omega
          exact (hcard' ▸ card_le_sabotageBlockerVal (y x) _ _).trans
            (le_sabotageRunnerVal_of_mem hxy_ne.symm hmem')
        · have hmem' : s(x, z) ∈ (rem.erase s(v, x)).erase e :=
            Finset.mem_erase.mpr ⟨Ne.symm he, hxz_mem⟩
          have hcard' : (insert z (insert x vis)).card = m + 1 := by
            rw [Finset.card_insert_of_notMem (by simp [hxz.symm, hz_vis]),
              Finset.card_insert_of_notMem hx_vis, hvis_card]; omega
          exact (hcard' ▸ card_le_sabotageBlockerVal z _ _).trans
            (le_sabotageRunnerVal_of_mem hxz.symm hmem')
      rcases hgood with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hwin_two a b haU hbU hab h1 h2 hab_notB
      · exact hwin_two b a hbU haU hab.symm h1 h2 (by rwa [Sym2.eq_swap])
  | k + 3, _, v, vis, rem, B, hvK, hv_vis, hU_card, hout_card, hvis_disj, hrem_K, hrem_L, hrem_C,
      hB_card, _ => by
      classical
      have : Nonempty (Sym2 W) := ⟨s(v, v)⟩
      let U := K \ vis
      have hU_card' : U.card = k + 3 := hU_card
      have hvis_ge2 : 2 ≤ vis.card := by
        have h1 : 1 ≤ (vis ∩ K).card := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv_vis, hvK⟩⟩
        rw [← Finset.card_sdiff_add_card_inter vis K]; omega
      have hstep_to : ∀ u ∈ U, s(v, u) ∉ B → s(u, y u) ∉ B →
          (∀ a ∈ C u, ∀ b ∈ C u, a ≠ b → s(a, b) ∉ B) →
          (k = 0 → ∀ a ∈ U.erase u, ∀ b ∈ U.erase u, a ≠ b → s(a, b) ∉ B) →
          m + 1 ≤ sabotageRunnerVal v vis rem := by
        intro u huU hvu_nB huy_nB hCu_nB hU'_noB
        have huK := (Finset.mem_sdiff.mp huU).1
        have hu_vis := (Finset.mem_sdiff.mp huU).2
        have hvu : v ≠ u := fun h ↦ hu_vis (h ▸ hv_vis)
        have huy_ne : u ≠ y u := fun h ↦
          Finset.disjoint_left.mp (hCK_disj u huK) (hyC u huK) (h ▸ huK)
        have hvu_mem : s(v, u) ∈ rem := hrem_K v hvK u huK hvu hvu_nB (Or.inr huU)
        have huy_mem : s(u, y u) ∈ rem.erase s(v, u) := Finset.mem_erase.mpr ⟨fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hvu h1.symm
          · exact Finset.disjoint_left.mp (hCK_disj u huK) (hyC u huK) (h2 ▸ hvK),
          hrem_L u huU huy_nB⟩
        refine le_trans ?_ (le_sabotageRunnerVal_of_mem hvu.symm hvu_mem)
        rw [le_sabotageBlockerVal_iff ⟨_, huy_mem⟩]
        intro e _
        let vis₁ := insert u vis
        let rem₁ := (rem.erase s(v, u)).erase e
        have hvis₁_ge3 : 3 ≤ vis₁.card := by
          rw [Finset.card_insert_of_notMem hu_vis]; omega
        by_cases he_exit : e = s(u, y u) ∨ ∃ a ∈ C u, ∃ b ∈ C u, a ≠ b ∧ e = s(a, b)
        · have he_not_K : ∀ x ∈ K, ∀ z ∈ K, x ≠ z → s(x, z) ≠ e := by
            intro x hx z hz _ heq
            rcases he_exit with rfl | ⟨a, ha, b, hb, _, rfl⟩
            · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h2, _⟩
              · exact Finset.disjoint_left.mp (hCK_disj u huK) (hyC u huK) (h2 ▸ hz)
              · exact Finset.disjoint_left.mp (hCK_disj u huK) (hyC u huK) (h2 ▸ hx)
            · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Finset.disjoint_left.mp (hCK_disj u huK) ha (h1 ▸ hx)
              · exact Finset.disjoint_left.mp (hCK_disj u huK) ha (h2 ▸ hz)
          have he_not_L : ∀ u' ∈ U.erase u, s(u', y u') ≠ e := by
            intro u' hu' heq
            obtain ⟨hu'u, hu'U⟩ := Finset.mem_erase.mp hu'
            have hu'K := (Finset.mem_sdiff.mp hu'U).1
            rcases he_exit with rfl | ⟨a, ha, b, hb, _, rfl⟩
            · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hu'u h1
              · exact Finset.disjoint_left.mp (hCK_disj u huK) (hyC u huK) (h1 ▸ hu'K)
            · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Finset.disjoint_left.mp (hCK_disj u huK) ha (h1 ▸ hu'K)
              · exact Finset.disjoint_left.mp (hCC_disj u huK u' hu'K hu'u.symm)
                  ha (h2 ▸ hyC u' hu'K)
          have he_not_C : ∀ u' ∈ U.erase u, ∀ a ∈ C u', ∀ b ∈ C u', a ≠ b → s(a, b) ≠ e := by
            intro u' hu' a ha b hb _ heq
            obtain ⟨hu'u, hu'U⟩ := Finset.mem_erase.mp hu'
            have hu'K := (Finset.mem_sdiff.mp hu'U).1
            rcases he_exit with rfl | ⟨c, hc, d, hd, _, rfl⟩
            · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Finset.disjoint_left.mp (hCK_disj u' hu'K) ha (h1 ▸ huK)
              · exact Finset.disjoint_left.mp (hCK_disj u' hu'K) hb (h2 ▸ huK)
            · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Finset.disjoint_left.mp (hCC_disj u huK u' hu'K hu'u.symm) hc (h1 ▸ ha)
              · exact Finset.disjoint_left.mp (hCC_disj u huK u' hu'K hu'u.symm) hc (h2 ▸ hb)
          have hU₁_eq : K \ vis₁ = U.erase u := by
            ext w
            simp only [vis₁, U, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
            tauto
          have hU₁_card : (K \ vis₁).card = k + 2 := by
            rw [hU₁_eq, Finset.card_erase_of_mem huU, hU_card']; omega
          have hout₁ : (vis₁ \ K).card = 1 := by
            rw [show vis₁ \ K = vis \ K from Finset.insert_sdiff_of_mem vis huK, hout_card]
          refine sierpinski_clique_exit_runner_loop hp hmp hK_card hC_card hyC hCK_disj hCC_disj
            (k + 2) (by omega) u vis₁ rem₁ B huK (Finset.mem_insert_self u vis)
            hU₁_card hout₁ ?_ ?_ ?_ ?_ hB_card ?_
          · intro u' hu'
            rw [hU₁_eq] at hu'
            obtain ⟨_, hu'U⟩ := Finset.mem_erase.mp hu'
            have hu'K := (Finset.mem_sdiff.mp hu'U).1
            exact Finset.disjoint_insert_left.mpr
              ⟨fun hm ↦ Finset.disjoint_left.mp (hCK_disj u' hu'K) hm huK, hvis_disj u' hu'U⟩
          · intro x hx z hz hxz hnB hxzU₁
            rw [hU₁_eq] at hxzU₁
            have hxzU : x ∈ U ∨ z ∈ U := hxzU₁.imp Finset.mem_of_mem_erase Finset.mem_of_mem_erase
            refine Finset.mem_erase.mpr ⟨he_not_K x hx z hz hxz, Finset.mem_erase.mpr ⟨fun h ↦ ?_,
              hrem_K x hx z hz hxz hnB hxzU⟩⟩
            rcases hxzU₁ with hxU₁ | hzU₁
            · obtain ⟨hxu, hxU⟩ := Finset.mem_erase.mp hxU₁
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact (Finset.mem_sdiff.mp hxU).2 (h1 ▸ hv_vis)
              · exact hxu h1
            · obtain ⟨hzu, hzU⟩ := Finset.mem_erase.mp hzU₁
              rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact hzu h2
              · exact (Finset.mem_sdiff.mp hzU).2 (h2 ▸ hv_vis)
          · intro u' hu' hnB
            rw [hU₁_eq] at hu'
            obtain ⟨hu'u, hu'U⟩ := Finset.mem_erase.mp hu'
            refine Finset.mem_erase.mpr ⟨he_not_L u' hu', Finset.mem_erase.mpr ⟨fun h ↦ ?_,
              hrem_L u' hu'U hnB⟩⟩
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (Finset.mem_sdiff.mp hu'U).2 (h1 ▸ hv_vis)
            · exact hu'u h1
          · intro u' hu' a ha b hb hab hnB
            rw [hU₁_eq] at hu'
            obtain ⟨_, hu'U⟩ := Finset.mem_erase.mp hu'
            have hu'K := (Finset.mem_sdiff.mp hu'U).1
            refine Finset.mem_erase.mpr ⟨he_not_C u' hu' a ha b hb hab,
              Finset.mem_erase.mpr ⟨fun h ↦ ?_, hrem_C u' hu'U a ha b hb hab hnB⟩⟩
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Finset.disjoint_left.mp (hCK_disj u' hu'K) ha (h1 ▸ hvK)
            · exact Finset.disjoint_left.mp (hCK_disj u' hu'K) hb (h2 ▸ hvK)
          · intro hk2 a ha b hb hab
            rw [hU₁_eq] at ha hb
            exact hU'_noB (by omega) a ha b hb hab
        · push Not at he_exit
          obtain ⟨he_ne_uy, he_not_Cu⟩ := he_exit
          have huy_mem₁ : s(u, y u) ∈ rem₁ := Finset.mem_erase.mpr ⟨Ne.symm he_ne_uy, huy_mem⟩
          refine le_trans ?_ (le_sabotageRunnerVal_of_mem huy_ne.symm huy_mem₁)
          have hCu_disj_vis₁ : Disjoint vis₁ (C u) := Finset.disjoint_insert_left.mpr
            ⟨fun hm ↦ Finset.disjoint_left.mp (hCK_disj u huK) hm huK, hvis_disj u huU⟩
          have hinter_Cu : C u ∩ insert (y u) vis₁ = {y u} := by
            ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun ⟨hwC, hw⟩ ↦ hw.elim id fun hw_v ↦
              (Finset.disjoint_left.mp hCu_disj_vis₁ hw_v hwC).elim,
              fun h ↦ ⟨h ▸ hyC u huK, Or.inl h⟩⟩
          have hsdiff_Cu : insert (y u) vis₁ \ C u = vis₁ := by
            ext w; simp only [Finset.mem_sdiff, Finset.mem_insert]
            refine ⟨fun ⟨hw, hwC⟩ ↦ hw.resolve_left fun h ↦ hwC (h ▸ hyC u huK),
              fun hw ↦ ⟨Or.inr hw, fun hwC ↦ Finset.disjoint_left.mp hCu_disj_vis₁ hw hwC⟩⟩
          have hrem_Cu : ∀ a ∈ C u, ∀ b ∈ C u, a ≠ b → s(a, b) ∈ rem₁.erase s(u, y u) := by
            intro a ha b hb hab
            refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_erase.mpr ⟨fun h ↦
              he_not_Cu a ha b hb hab h.symm, Finset.mem_erase.mpr ⟨fun h ↦ ?_,
                hrem_C u huU a ha b hb hab (hCu_nB a ha b hb hab)⟩⟩⟩
            · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Finset.disjoint_left.mp (hCK_disj u huK) ha (h1 ▸ huK)
              · exact Finset.disjoint_left.mp (hCK_disj u huK) hb (h2 ▸ huK)
            · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Finset.disjoint_left.mp (hCK_disj u huK) ha (h1 ▸ hvK)
              · exact Finset.disjoint_left.mp (hCK_disj u huK) hb (h2 ▸ hvK)
          have hclq := complete_clique_blockerVal_ge_sub_two (by rw [hC_card u huK]; omega)
            (hyC u huK) hinter_Cu hrem_Cu
          rw [hC_card u huK, hsdiff_Cu] at hclq
          exact (by omega : m + 1 ≤ (p - 2) + vis₁.card).trans hclq
      rcases Finset.card_le_one_iff_subset_singleton.mp hB_card with ⟨e₀, he₀⟩
      by_cases he₀_inU : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ e₀ = s(a, b)
      · obtain ⟨a, haU, b, hbU, hab, rfl⟩ := he₀_inU
        have haK := (Finset.mem_sdiff.mp haU).1
        have hbK := (Finset.mem_sdiff.mp hbU).1
        refine hstep_to a haU ?_ ?_ ?_ ?_
        · intro hB; have heq := Finset.mem_singleton.mp (he₀ hB)
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (Finset.mem_sdiff.mp haU).2 (h1 ▸ hv_vis)
          · exact (Finset.mem_sdiff.mp hbU).2 (h1 ▸ hv_vis)
        · intro hB; have heq := Finset.mem_singleton.mp (he₀ hB)
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Finset.disjoint_left.mp (hCK_disj a haK) (hyC a haK) (h2 ▸ hbK)
          · exact Finset.disjoint_left.mp (hCK_disj a haK) (hyC a haK) (h2.symm ▸ haK)
        · intro x hx z hz _ hB; have heq := Finset.mem_singleton.mp (he₀ hB)
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Finset.disjoint_left.mp (hCK_disj a haK) hx (h1 ▸ haK)
          · exact Finset.disjoint_left.mp (hCK_disj a haK) hz (h2 ▸ haK)
        · intro _ x hx z hz _ hB; have heq := Finset.mem_singleton.mp (he₀ hB)
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (Finset.mem_erase.mp hx).1 h1
          · exact (Finset.mem_erase.mp hz).1 h2
      · push Not at he₀_inU
        let badU := U.filter fun u ↦ e₀ = s(v, u) ∨ e₀ = s(u, y u) ∨
          ∃ a ∈ C u, ∃ b ∈ C u, a ≠ b ∧ e₀ = s(a, b)
        have hbadU_le : badU.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
          by_contra hne
          obtain ⟨hu₁U, h1⟩ := Finset.mem_filter.mp hu₁
          obtain ⟨hu₂U, h2⟩ := Finset.mem_filter.mp hu₂
          have hu₁K := (Finset.mem_sdiff.mp hu₁U).1
          have hu₂K := (Finset.mem_sdiff.mp hu₂U).1
          have hv_notU : v ∉ U := fun hm ↦ (Finset.mem_sdiff.mp hm).2 hv_vis
          rcases h1 with rfl | rfl | ⟨a₁, ha₁, b₁, hb₁, _, rfl⟩
          · rcases h2 with h | h | ⟨a₂, ha₂, _, _, _, h⟩
            · rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
              · exact hne h'
              · exact hv_notU (h' ▸ hu₂U)
            · rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
              · exact Finset.disjoint_left.mp (hCK_disj u₂ hu₂K) (hyC u₂ hu₂K) (h' ▸ hu₁K)
              · exact Finset.disjoint_left.mp (hCK_disj u₂ hu₂K) (hyC u₂ hu₂K) (h' ▸ hvK)
            · rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
              · exact Finset.disjoint_left.mp (hCK_disj u₂ hu₂K) ha₂ (h' ▸ hvK)
              · exact Finset.disjoint_left.mp (hCK_disj u₂ hu₂K) ha₂ (h' ▸ hu₁K)
          · rcases h2 with h | h | ⟨a₂, ha₂, _, _, _, h⟩
            · rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
              · exact Finset.disjoint_left.mp (hCK_disj u₁ hu₁K) (hyC u₁ hu₁K) (h' ▸ hu₂K)
              · exact Finset.disjoint_left.mp (hCK_disj u₁ hu₁K) (hyC u₁ hu₁K) (h' ▸ hvK)
            · rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
              · exact hne h'
              · exact Finset.disjoint_left.mp (hCK_disj u₂ hu₂K) (hyC u₂ hu₂K) (h' ▸ hu₁K)
            · rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
              · exact Finset.disjoint_left.mp (hCK_disj u₂ hu₂K) ha₂ (h' ▸ hu₁K)
              · exact Finset.disjoint_left.mp (hCC_disj u₁ hu₁K u₂ hu₂K hne)
                  (hyC u₁ hu₁K) (h' ▸ ha₂)
          · rcases h2 with h | h | ⟨a₂, ha₂, _, _, _, h⟩
            · rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
              · exact Finset.disjoint_left.mp (hCK_disj u₁ hu₁K) ha₁ (h' ▸ hvK)
              · exact Finset.disjoint_left.mp (hCK_disj u₁ hu₁K) hb₁ (h' ▸ hvK)
            · rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
              · exact Finset.disjoint_left.mp (hCK_disj u₁ hu₁K) ha₁ (h' ▸ hu₂K)
              · exact Finset.disjoint_left.mp (hCK_disj u₁ hu₁K) hb₁ (h' ▸ hu₂K)
            · rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
              · exact Finset.disjoint_left.mp (hCC_disj u₁ hu₁K u₂ hu₂K hne) ha₁ (h' ▸ ha₂)
              · exact Finset.disjoint_left.mp (hCC_disj u₁ hu₁K u₂ hu₂K hne) hb₁ (h' ▸ ha₂)
        obtain ⟨u, huU, hu_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show badU.card < U.card by omega)
        have hu_ok : e₀ ≠ s(v, u) ∧ e₀ ≠ s(u, y u) ∧
            ∀ a ∈ C u, ∀ b ∈ C u, a ≠ b → e₀ ≠ s(a, b) := by
          have := mt (fun h ↦ Finset.mem_filter.mpr ⟨huU, h⟩) hu_not_bad
          push Not at this; exact this
        refine hstep_to u huU ?_ ?_ ?_ ?_
        · exact fun hB ↦ hu_ok.1 (Finset.mem_singleton.mp (he₀ hB)).symm
        · exact fun hB ↦ hu_ok.2.1 (Finset.mem_singleton.mp (he₀ hB)).symm
        · exact fun a ha b hb hab hB ↦
            hu_ok.2.2 a ha b hb hab (Finset.mem_singleton.mp (he₀ hB)).symm
        · exact fun _ a ha b hb hab hB ↦ he₀_inU a (Finset.mem_of_mem_erase ha)
            b (Finset.mem_of_mem_erase hb) hab (Finset.mem_singleton.mp (he₀ hB)).symm


end SierpinskiLoop

end Papers.arxiv_2606_27120
