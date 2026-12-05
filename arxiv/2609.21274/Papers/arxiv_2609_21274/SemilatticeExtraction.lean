module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, "Scott topologies on
   meet-continuous domains", arXiv:2609.21274v1, https://arxiv.org/abs/2609.21274v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21274.Basic

/-!
# Extraction in Meet-Semilattice DCPOs

This module formalizes Section 6 of `arXiv:2609.21274`, extending the
meet-coordinate isolation lemma and the directed punctured-interval extraction proposition to
countable meet-continuous directed-complete posets admitting binary meets (without requiring
binary joins or global completeness).

## Main declarations

- `Papers.arxiv_2609_21274.semilattice_isolation`: given an ascending sequence `(p_n)` with
  supremum `r` in a countable meet-continuous meet-semilattice dcpo and any nonempty
  `S ⊆ Set.Iic r`, there exist `t ∈ S` and `m ∈ ℕ` isolating `{t}` at coordinate `p m`.
- `Papers.arxiv_2609_21274.semilattice_puncture`: every nonprincipal ideal `J` in a countable
  meet-continuous meet-semilattice dcpo admits `s < t ≤ ⋁ J` such that `Set.Ico s t` is nonempty
  and directed, `lowerClosure (Set.Ico s t) ⊆ J`, `IsLUB (Set.Ico s t) t`, and `t ∉ J`.

## Source correspondence

- `Scott_topologies_on_meet_continuous_domains.tex`
  (`arXiv:2609.21274`):
  - `\label{lem:semilattice-isolation}`, `\label{eq:semilattice-isolate}`:
    `Papers.arxiv_2609_21274.semilattice_isolation`
  - `\label{prop:semilattice-puncture}`, `\label{eq:semilattice-puncture}`:
    `Papers.arxiv_2609_21274.semilattice_puncture`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21274

open Set

/-! ### Section 6: Extraction in Meet-Semilattice DCPOs -/

/-- Meet-coordinate isolation lemma: for any ascending sequence `p : ℕ → P` with supremum `r` in
a countable meet-continuous dcpo with binary meets and any nonempty `S ⊆ Set.Iic r`, there exist
`t ∈ S` and `m : ℕ` such that `{y ∈ S | y ⊓ p m = t ⊓ p m} = {t}`. -/
theorem semilattice_isolation {P : Type*} [SemilatticeInf P] [Order.IsDirectedComplete P]
    [Order.IsMeetContinuousDcpo P] [Countable P] {p : ℕ → P} (hp : Monotone p) {r : P}
    (hpr : IsLUB (range p) r) {S : Set P} (hSne : S.Nonempty) (hSr : S ⊆ Iic r) :
    ∃ t ∈ S, ∃ m : ℕ, {y ∈ S | y ⊓ p m = t ⊓ p m} = {t} := by
  classical
  by_contra hfail
  push Not at hfail
  have hmc : ∀ ⦃x : P⦄, x ≤ r → IsLUB ((fun d ↦ x ⊓ d) '' range p) x := by
    intro x hxr
    have hdir : DirectedOn (· ≤ ·) (range p) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨p (max i j), mem_range_self _, hp (le_max_left i j), hp (le_max_right i j)⟩
    have hinf := (isMeetContinuous_iff_isLUB_inf_image.mp ‹Order.IsMeetContinuousDcpo P›)
      x (range_nonempty p) hdir hpr
    simpa [inf_eq_left.mpr hxr] using hinf
  have hdiff : ∀ ⦃x y : P⦄, x ≤ r → y ≤ r → x ≠ y → ∃ k : ℕ, x ⊓ p k ≠ y ⊓ p k := by
    intro x y hxr hyr hne
    by_contra heq
    push Not at heq
    have himg : (fun d ↦ x ⊓ d) '' range p = (fun d ↦ y ⊓ d) '' range p := by
      ext z
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨p k, mem_range_self k, (heq k).symm⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨p k, mem_range_self k, heq k⟩
    have hx := hmc hxr
    rw [himg] at hx
    exact hne ((hmc hyr).unique hx).symm
  have hIic_ne : Nonempty (Iic r) := ⟨⟨r, le_rfl⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Iic r)
  have hstep : ∀ (n : ℕ) (m : ℕ) (b : P) (hfib : ∃ y ∈ S, y ⊓ p m = b),
      ∃ m' : ℕ, ∃ b' : P, m < m' ∧ (∃ y ∈ S, y ⊓ p m' = b') ∧
        b' ⊓ p m = b ∧ b' ≠ (enum n).1 ⊓ p m' := by
    intro n m b ⟨t, htS, htb⟩
    have hneq := hfail t htS m
    have hsub : {t} ⊆ {y ∈ S | y ⊓ p m = t ⊓ p m} := singleton_subset_iff.mpr ⟨htS, rfl⟩
    have hssub : {t} ⊂ {y ∈ S | y ⊓ p m = t ⊓ p m} := ssubset_iff_subset_ne.mpr ⟨hsub, hneq.symm⟩
    obtain ⟨t', ⟨ht'S, ht'eq⟩, ht'ne⟩ := exists_of_ssubset hssub
    have ht'_fib : t' ⊓ p m = b := ht'eq.trans htb
    have hchoose : ∃ y ∈ S, y ⊓ p m = b ∧ y ≠ (enum n).1 := by
      by_cases ht_eq : t = (enum n).1
      · refine ⟨t', ht'S, ht'_fib, ?_⟩
        rw [← ht_eq]
        exact ht'ne
      · exact ⟨t, htS, htb, ht_eq⟩
    obtain ⟨y, hyS, hyb, hyne⟩ := hchoose
    obtain ⟨k, hk⟩ := hdiff (hSr hyS) (enum n).2 hyne
    let m' := max (m + 1) k
    have hm'gt : m < m' := Nat.lt_of_succ_le (le_max_left _ _)
    have hkm' : k ≤ m' := le_max_right _ _
    have hmm' : m ≤ m' := hm'gt.le
    refine ⟨m', y ⊓ p m', hm'gt, ⟨y, hyS, rfl⟩, ?_, ?_⟩
    · calc (y ⊓ p m') ⊓ p m = y ⊓ (p m' ⊓ p m) := inf_assoc _ _ _
        _ = y ⊓ p m := by rw [inf_eq_right.mpr (hp hmm')]
        _ = b := hyb
    · intro heq
      apply hk
      calc y ⊓ p k = (y ⊓ p m') ⊓ p k := by
            rw [inf_assoc, inf_eq_right.mpr (hp hkm')]
        _ = ((enum n).1 ⊓ p m') ⊓ p k := by rw [heq]
        _ = (enum n).1 ⊓ p k := by rw [inf_assoc, inf_eq_right.mpr (hp hkm')]
  let w := hSne.some
  have hwS : w ∈ S := hSne.some_mem
  let seq : (n : ℕ) → { st : ℕ × P // ∃ y ∈ S, y ⊓ p st.1 = st.2 } :=
    Nat.rec ⟨(0, w ⊓ p 0), ⟨w, hwS, rfl⟩⟩ fun n prev ↦
      let h := hstep n prev.1.1 prev.1.2 prev.2
      ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
        (Classical.choose_spec (Classical.choose_spec h)).2.1⟩
  let m : ℕ → ℕ := fun n ↦ (seq n).1.1
  let b : ℕ → P := fun n ↦ (seq n).1.2
  have hm_lt : ∀ n, m n < m (n + 1) := fun n ↦ by
    let prev := seq n
    let h := hstep n prev.1.1 prev.1.2 prev.2
    exact (Classical.choose_spec (Classical.choose_spec h)).1
  have hm_mono : Monotone m := monotone_nat_of_le_succ fun n ↦ (hm_lt n).le
  have hb_step : ∀ n, b (n + 1) ⊓ p (m n) = b n := fun n ↦ by
    let prev := seq n
    let h := hstep n prev.1.1 prev.1.2 prev.2
    exact (Classical.choose_spec (Classical.choose_spec h)).2.2.1
  have hb_ne : ∀ n, b (n + 1) ≠ (enum n).1 ⊓ p (m (n + 1)) := fun n ↦ by
    let prev := seq n
    let h := hstep n prev.1.1 prev.1.2 prev.2
    exact (Classical.choose_spec (Classical.choose_spec h)).2.2.2
  have hb_le_succ : ∀ n, b n ≤ b (n + 1) := fun n ↦ by
    calc b n = b (n + 1) ⊓ p (m n) := (hb_step n).symm
      _ ≤ b (n + 1) := inf_le_left
  have hb_mono : Monotone b := monotone_nat_of_le_succ hb_le_succ
  have hb_le_r : ∀ n, b n ≤ r := fun n ↦ by
    obtain ⟨y, hyS, hyb⟩ := (seq n).2
    calc b n = y ⊓ p (m n) := hyb.symm
      _ ≤ y := inf_le_left
      _ ≤ r := hSr hyS
  have hb_compat : ∀ {n k : ℕ}, n ≤ k → b k ⊓ p (m n) = b n := by
    intro n k hnk
    induction hnk with
    | refl =>
      obtain ⟨y, _, hyb⟩ := (seq n).2
      change y ⊓ p (m n) = b n at hyb
      calc b n ⊓ p (m n) = (y ⊓ p (m n)) ⊓ p (m n) := by rw [← hyb]
        _ = y ⊓ p (m n) := by rw [inf_assoc, inf_idem]
        _ = b n := hyb
    | @step k hnk ih =>
      calc b (k + 1) ⊓ p (m n)
          = (b (k + 1) ⊓ p (m k)) ⊓ p (m n) := by
            rw [inf_assoc, inf_eq_right.mpr (hp (hm_mono hnk))]
        _ = b k ⊓ p (m n) := by rw [hb_step k]
        _ = b n := ih
  have hb_dir : DirectedOn (· ≤ ·) (range b) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨b (max i j), mem_range_self _, hb_mono (le_max_left i j), hb_mono (le_max_right i j)⟩
  let blim : P := Order.directedSup (range b) (range_nonempty b) hb_dir
  have hblim_lub : IsLUB (range b) blim := Order.isLUB_directedSup (range_nonempty b) hb_dir
  have hblim_le_r : blim ≤ r := hblim_lub.2 <| by rintro _ ⟨k, rfl⟩; exact hb_le_r k
  have hblim_coord : ∀ n, blim ⊓ p (m n) = b n := fun n ↦ by
    have hinf_lub : IsLUB ((fun d ↦ p (m n) ⊓ d) '' range b) (p (m n) ⊓ blim) :=
      (isMeetContinuous_iff_isLUB_inf_image.mp ‹Order.IsMeetContinuousDcpo P›)
        (p (m n)) (range_nonempty b) hb_dir hblim_lub
    have hbn_lub : IsLUB ((fun d ↦ p (m n) ⊓ d) '' range b) (b n) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        dsimp only
        rw [inf_comm]
        rcases le_total n k with hnk | hkn
        · exact (hb_compat hnk).le
        · exact inf_le_left.trans (hb_mono hkn)
      · intro c hc
        have hmem : p (m n) ⊓ b n ∈ (fun d ↦ p (m n) ⊓ d) '' range b :=
          ⟨b n, mem_range_self n, rfl⟩
        have hcle := hc hmem
        rw [inf_comm, hb_compat le_rfl] at hcle
        exact hcle
    rw [inf_comm] at hinf_lub
    exact hinf_lub.unique hbn_lub
  obtain ⟨k, hk⟩ := henum ⟨blim, hblim_le_r⟩
  have hcontr : b (k + 1) = (enum k).1 ⊓ p (m (k + 1)) := by
    have h1 : (enum k).1 = blim := congrArg Subtype.val hk
    rw [h1, hblim_coord (k + 1)]
  exact hb_ne k hcontr

/-- Directed punctured-interval extraction: every nonprincipal ideal `J` in a countable
meet-continuous dcpo with binary meets admits `s < t ≤ ⋁ J` such that `Set.Ico s t` is nonempty
and directed, `(lowerClosure (Set.Ico s t) : Set P) ⊆ J`, `IsLUB (Set.Ico s t) t`, and
`t ∉ J`. -/
theorem semilattice_puncture {P : Type*} [SemilatticeInf P] [Order.IsDirectedComplete P]
    [Order.IsMeetContinuousDcpo P] [Countable P] (J : Order.Ideal P)
    (hnp : ∀ x : P, (J : Set P) ≠ Iic x) :
    ∃ s t : P, s ∈ J ∧ s < t ∧
      t ≤ Order.directedSup (J : Set P) J.nonempty J.directed ∧
      (Ico s t).Nonempty ∧ DirectedOn (· ≤ ·) (Ico s t) ∧
      (lowerClosure (Ico s t) : Set P) ⊆ J ∧ IsLUB (Ico s t) t ∧ t ∉ J := by
  let r : P := Order.directedSup (J : Set P) J.nonempty J.directed
  have hr_lub : IsLUB (J : Set P) r := Order.isLUB_directedSup J.nonempty J.directed
  have hr_nmem : r ∉ J := by
    intro hrJ
    apply hnp r
    ext x
    exact ⟨fun hxJ ↦ hr_lub.1 hxJ, fun hxr ↦ J.lower hxr hrJ⟩
  have hno_top : ∀ d ∈ (J : Set P), ∃ e ∈ (J : Set P), ¬ e ≤ d := by
    intro d hdJ
    by_contra hall
    push Not at hall
    apply hnp d
    ext x
    exact ⟨fun hxJ ↦ hall x hxJ, fun hxd ↦ J.lower hxd hdJ⟩
  obtain ⟨p, hp_lt, hp_mem, hp_cof⟩ :=
    strictly_ascending_cofinal_seq_of_no_top J.nonempty J.directed (to_countable _) hno_top
  have hp_mono : Monotone p := monotone_nat_of_le_succ fun n ↦ (hp_lt n).le
  have hp_lub : IsLUB (range p) r := by
    refine (isLUB_iff_of_cofinal (range_subset_iff.mpr hp_mem) ?_ r).mpr hr_lub
    intro d hdJ
    obtain ⟨n, hdn⟩ := hp_cof d hdJ
    exact ⟨p n, mem_range_self n, hdn⟩
  let S : Set P := Iic r \ (J : Set P)
  have hSne : S.Nonempty := ⟨r, le_rfl, hr_nmem⟩
  obtain ⟨t, htS, m, hiso⟩ :=
    semilattice_isolation hp_mono hp_lub hSne sdiff_subset
  have htr : t ≤ r := htS.1
  have htJ : t ∉ J := htS.2
  let s : P := t ⊓ p m
  have hsJ : s ∈ J := J.lower inf_le_right (hp_mem m)
  have hst : s < t := lt_of_le_of_ne inf_le_left fun heq ↦ htJ (heq ▸ hsJ)
  have hIco_sub : Ico s t ⊆ J := by
    intro x ⟨hsx, hxt⟩
    by_contra hxJ
    have hxS : x ∈ S := ⟨hxt.le.trans htr, hxJ⟩
    have hx_eq : x ⊓ p m = t ⊓ p m := by
      apply le_antisymm
      · exact inf_le_inf_right (p m) hxt.le
      · exact le_inf hsx inf_le_right
    have hx_singleton : x ∈ ({t} : Set P) := by
      rw [← hiso]
      exact ⟨hxS, hx_eq⟩
    exact hxt.ne (mem_singleton_iff.mp hx_singleton)
  have hIco_dir : DirectedOn (· ≤ ·) (Ico s t) := by
    intro x hx y hy
    obtain ⟨j, hjJ, hxj, hyj⟩ := J.directed x (hIco_sub hx) y (hIco_sub hy)
    refine ⟨t ⊓ j, ⟨le_inf (hx.1.trans hx.2.le) (hx.1.trans hxj), ?_⟩,
      le_inf hx.2.le hxj, le_inf hy.2.le hyj⟩
    refine lt_of_le_of_ne inf_le_left fun heq ↦ htJ ?_
    have htj : t ≤ j := heq.symm.trans_le inf_le_right
    exact J.lower htj hjJ
  have hIco_lub : IsLUB (Ico s t) t := by
    refine ⟨fun x hx ↦ hx.2.le, fun b hb ↦ ?_⟩
    have hdir_p : DirectedOn (· ≤ ·) (range p) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨p (max i j), mem_range_self _, hp_mono (le_max_left i j),
        hp_mono (le_max_right i j)⟩
    have hinf_lub := (isMeetContinuous_iff_isLUB_inf_image.mp ‹Order.IsMeetContinuousDcpo P›)
      t (range_nonempty p) hdir_p hp_lub
    rw [inf_eq_left.mpr htr] at hinf_lub
    refine hinf_lub.2 ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rcases le_or_gt m n with hmn | hnm
    · have hmem : t ⊓ p n ∈ Ico s t := by
        refine ⟨le_inf inf_le_left ((inf_le_right).trans (hp_mono hmn)), ?_⟩
        refine lt_of_le_of_ne inf_le_left fun heq ↦ htJ ?_
        have htp : t ≤ p n := heq.symm.trans_le inf_le_right
        exact J.lower htp (hp_mem n)
      exact hb hmem
    · have hs_mem : s ∈ Ico s t := ⟨le_rfl, hst⟩
      exact (inf_le_inf_left t (hp_mono hnm.le)).trans (hb hs_mem)
  refine ⟨s, t, hsJ, hst, htr, ⟨s, le_rfl, hst⟩, hIco_dir, ?_, hIco_lub, htJ⟩
  intro x ⟨y, hy, hxy⟩
  exact J.lower hxy (hIco_sub hy)

end Papers.arxiv_2609_21274
