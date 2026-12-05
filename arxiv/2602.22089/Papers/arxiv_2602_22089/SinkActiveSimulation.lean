module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Brignall, Michal Opler, Vincent
   Vatter, "Linear clique-width and modular decomposition", arXiv:2602.22089,
   https://arxiv.org/abs/2602.22089. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22089.SinkSimulation

/-!
# Sink-Augmented Prefix Simulation for Linear Clique-Width

This module establishes the sink-augmented prefix simulation reduction used in Section 2 of
Robert Brignall, Michal Opler, and Vincent Vatter,
*Linear clique-width and modular decomposition* (`arXiv:2602.22089v1`):

* `hasSinkLcw_of_active_bound`: if a vertex subset `B` introduced within `[s₀.size, limit)` is
  disjoint from a monotone taint set `T` (`T sz ⊆ [0, sz)`), no vertex in `T limit` is adjacent to
  any vertex in `B` at the end of `ops`, and at every point of `takeUntilSize limit s₀ ops` at
  most `k - 1` active labels of `B` appear outside `T s.size`, then `inducedStateGraph s_final hs B`
  satisfies `HasSinkLcw` with `k` labels.

## Main declarations

* `Papers.arxiv_2602_22089.hasSinkLcw_of_active_bound`

## Source correspondence

* `lcw-mod-decomp.tex` (`arXiv:2602.22089v1`):
  Section 2, unboundedness of linear clique-width on quasi-threshold graphs.

## Formalization Notes

None.
-/

@[expose] public section

open Function SimpleGraph

namespace Papers.arxiv_2602_22089

/-! ### Tainted and untainted active label sets -/

private noncomputable def taintedLabels {m : ℕ} (s : LcwState m) (T : ℕ → Finset ℕ) :
    Finset (Fin m) := by
  classical exact Finset.univ.filter fun c ↦ ∃ t ∈ T s.size, t < s.size ∧ s.label t = some c

private theorem mem_taintedLabels {m : ℕ} {s : LcwState m} {T : ℕ → Finset ℕ} {c : Fin m} :
    c ∈ taintedLabels s T ↔ ∃ t ∈ T s.size, t < s.size ∧ s.label t = some c := by
  classical simp [taintedLabels]

private noncomputable def untaintedActive {m : ℕ} (s : LcwState m) (B : Finset ℕ)
    (T : ℕ → Finset ℕ) : Finset (Fin m) :=
  (activeLabels s B).filter fun c ↦ c ∉ taintedLabels s T

private theorem mem_untaintedActive {m : ℕ} {s : LcwState m} {B : Finset ℕ}
    {T : ℕ → Finset ℕ} {c : Fin m} :
    c ∈ untaintedActive s B T ↔ c ∈ activeLabels s B ∧ c ∉ taintedLabels s T := by
  classical simp [untaintedActive]

private theorem activeLabels_step_intro_notMem' {m : ℕ} {s : LcwState m} (l : Fin m)
    {S : Finset ℕ} (hsz : s.size ∉ S) :
    activeLabels (s.step (.intro l)) S = activeLabels s S := by
  classical
  ext c
  simp only [mem_activeLabels, LcwState.step_intro, Function.update_apply]
  constructor
  · rintro ⟨u, huS, hult, hlu⟩
    have hne : u ≠ s.size := fun h ↦ hsz (h ▸ huS)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hlu
    exact ⟨u, huS, by omega, hlu⟩
  · rintro ⟨u, huS, hult, hlu⟩
    have hne : u ≠ s.size := by omega
    exact ⟨u, huS, by omega, by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; exact hlu⟩

private theorem activeLabels_step_relabel_of_notMem' {m : ℕ} {s : LcwState m} {a b : Fin m}
    (hne : a ≠ b) {S : Finset ℕ} (ha : a ∉ activeLabels s S) :
    activeLabels (s.step (.relabel a b hne)) S = activeLabels s S := by
  classical
  ext c
  simp only [mem_activeLabels, LcwState.step_relabel] at ha ⊢
  constructor
  · rintro ⟨u, huS, hult, hlu⟩
    have hnea : s.label u ≠ some a := fun h ↦ ha ⟨u, huS, hult, h⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnea)] at hlu
    exact ⟨u, huS, hult, hlu⟩
  · rintro ⟨u, huS, hult, hlu⟩
    have hnea : s.label u ≠ some a := fun h ↦ ha ⟨u, huS, hult, h⟩
    exact ⟨u, huS, hult, by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnea)]; exact hlu⟩

private theorem activeLabels_step_relabel_of_mem' {m : ℕ} {s : LcwState m} {a b : Fin m}
    (hne : a ≠ b) {S : Finset ℕ} (ha : a ∈ activeLabels s S) :
    activeLabels (s.step (.relabel a b hne)) S = insert b ((activeLabels s S).erase a) := by
  classical
  ext c
  simp only [mem_activeLabels, LcwState.step_relabel, Finset.mem_insert, Finset.mem_erase] at ha ⊢
  constructor
  · rintro ⟨u, huS, hult, hlu⟩
    split_ifs at hlu with hua
    · exact Or.inl (Option.some.inj hlu).symm
    · refine Or.inr ⟨?_, u, huS, hult, hlu⟩
      rintro rfl; exact hua hlu
  · rintro (rfl | ⟨hca, u, huS, hult, hlu⟩)
    · obtain ⟨u, huS, hult, hua⟩ := ha
      exact ⟨u, huS, hult, by simp [hua]⟩
    · have hua : s.label u ≠ some a := fun h ↦ hca (Option.some.inj (hlu.symm.trans h))
      exact ⟨u, huS, hult, by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hua)]; exact hlu⟩

private theorem taintedLabels_step_intro_subset {m : ℕ} (s : LcwState m) (l : Fin m)
    (T : ℕ → Finset ℕ) (hT_mono : ∀ sz₁ sz₂, sz₁ ≤ sz₂ → T sz₁ ⊆ T sz₂) :
    taintedLabels s T ⊆ taintedLabels (s.step (.intro l)) T := by
  intro c hc
  rw [mem_taintedLabels] at hc ⊢
  obtain ⟨t, htT, htlt, htl⟩ := hc
  have htne : t ≠ s.size := by omega
  refine ⟨t, hT_mono s.size (s.step (.intro l)).size (by simp) htT, by simp; omega, ?_⟩
  simp [LcwState.step_intro, Function.update_of_ne htne, htl]

private theorem taintedLabels_step_join {m : ℕ} (s : LcwState m) (a b : Fin m) (hne : a ≠ b)
    (T : ℕ → Finset ℕ) : taintedLabels (s.step (.join a b hne)) T = taintedLabels s T := by
  classical ext c; simp [mem_taintedLabels, LcwState.step_join]

private theorem untaintedActive_step_join {m : ℕ} (s : LcwState m) (a b : Fin m) (hne : a ≠ b)
    (B : Finset ℕ) (T : ℕ → Finset ℕ) :
    untaintedActive (s.step (.join a b hne)) B T = untaintedActive s B T := by
  classical
  ext c
  simp only [mem_untaintedActive, mem_activeLabels, taintedLabels_step_join]
  simp [LcwState.step_join]

private theorem taintedLabels_step_relabel_of_notMem {m : ℕ} (s : LcwState m) (a b : Fin m)
    (hne : a ≠ b) (T : ℕ → Finset ℕ) (ha : a ∉ taintedLabels s T) :
    taintedLabels (s.step (.relabel a b hne)) T = taintedLabels s T := by
  classical
  ext c
  simp only [mem_taintedLabels, LcwState.step_relabel] at ha ⊢
  constructor
  · rintro ⟨t, htT, htlt, htl⟩
    have hnea : s.label t ≠ some a := fun h ↦ ha ⟨t, htT, htlt, h⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnea)] at htl
    exact ⟨t, htT, htlt, htl⟩
  · rintro ⟨t, htT, htlt, htl⟩
    have hnea : s.label t ≠ some a := fun h ↦ ha ⟨t, htT, htlt, h⟩
    exact ⟨t, htT, htlt, by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnea)]; exact htl⟩

private theorem taintedLabels_step_relabel_of_mem {m : ℕ} (s : LcwState m) (a b : Fin m)
    (hne : a ≠ b) (T : ℕ → Finset ℕ) (ha : a ∈ taintedLabels s T) :
    taintedLabels (s.step (.relabel a b hne)) T = insert b ((taintedLabels s T).erase a) := by
  classical
  ext c
  simp only [mem_taintedLabels, LcwState.step_relabel, Finset.mem_insert, Finset.mem_erase] at ha ⊢
  constructor
  · rintro ⟨t, htT, htlt, htl⟩
    split_ifs at htl with hta
    · exact Or.inl (Option.some.inj htl).symm
    · refine Or.inr ⟨?_, t, htT, htlt, htl⟩
      rintro rfl; exact hta htl
  · rintro (rfl | ⟨hca, t, htT, htlt, htl⟩)
    · obtain ⟨t, htT, htlt, hta⟩ := ha
      exact ⟨t, htT, htlt, by simp [hta]⟩
    · have hta : s.label t ≠ some a := fun h ↦ hca (Option.some.inj (htl.symm.trans h))
      exact ⟨t, htT, htlt, by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hta)]; exact htl⟩

/-! ### Helper for relabeling newly tainted labels into the sink label `0` -/

private def killTaintedOps {m k : ℕ} [NeZero k] (g : Fin m → Fin k)
    (toKill : Finset (Fin m)) (hne0 : ∀ c ∈ toKill, g c ≠ 0) : List (LcwOp k) :=
  (List.finRange m).filterMap fun c ↦
    if h : c ∈ toKill then some (.relabel (g c) 0 (hne0 c h)) else none

private theorem foldl_killTaintedOps {m k : ℕ} [NeZero k] (g : Fin m → Fin k)
    (toKill : Finset (Fin m)) (hne0 : ∀ c ∈ toKill, g c ≠ 0) (s_sim : LcwState k) :
    let r := (killTaintedOps g toKill hne0).foldl LcwState.step s_sim
    r.size = s_sim.size ∧
    (∀ u v, r.adj u v ↔ s_sim.adj u v) ∧
    (∀ u, s_sim.label u = some 0 → r.label u = some 0) ∧
    (∀ u c, c ∈ toKill → s_sim.label u = some (g c) → r.label u = some 0) ∧
    (∀ u d, d ≠ 0 → (∀ c ∈ toKill, d ≠ g c) → s_sim.label u = some d → r.label u = some d) := by
  have hgen : ∀ (L : List (Fin m)) (st : LcwState k),
      let opsL := L.filterMap fun c ↦
        if h : c ∈ toKill then some (LcwOp.relabel (g c) 0 (hne0 c h)) else none
      let r := opsL.foldl LcwState.step st
      r.size = st.size ∧
      (∀ u v, r.adj u v ↔ st.adj u v) ∧
      (∀ u, st.label u = some 0 → r.label u = some 0) ∧
      (∀ u, ∀ c ∈ L, c ∈ toKill → st.label u = some (g c) → r.label u = some 0) ∧
      (∀ u d, d ≠ 0 → (∀ c ∈ L, c ∈ toKill → d ≠ g c) →
        st.label u = some d → r.label u = some d) := by
    intro L
    induction L with
    | nil =>
        exact fun _ ↦ ⟨rfl, fun _ _ ↦ Iff.rfl, fun _ h ↦ h,
          fun _ _ h ↦ by simp at h, fun _ _ _ _ h ↦ h⟩
    | cons a rest ih =>
        intro st
        by_cases ha : a ∈ toKill
        · simp only [List.filterMap_cons, dite_eq_left ha, List.foldl_cons]
          let st1 := st.step (.relabel (g a) 0 (hne0 a ha))
          obtain ⟨hsz, hadj, h0, hkill, hkeep⟩ := ih st1
          refine ⟨hsz, hadj, fun u hu ↦ ?_, fun u c hc hck hcu ↦ ?_, fun u d hd0 hd hdu ↦ ?_⟩
          · have hst1u : st1.label u = some 0 := by
              simp only [st1, LcwState.step_relabel, hu, Option.some.injEq]
              exact ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (hne0 a ha))
            exact h0 u hst1u
          · simp only [List.mem_cons] at hc
            rcases hc with rfl | hcrest
            · have hst1u : st1.label u = some 0 := by simp [st1, LcwState.step_relabel, hcu]
              exact h0 u hst1u
            · by_cases hgca : g c = g a
              · have hst1u : st1.label u = some 0 := by
                  simp [st1, LcwState.step_relabel, hcu, hgca]
                exact h0 u hst1u
              · have hst1u : st1.label u = some (g c) := by
                  simp only [st1, LcwState.step_relabel, hcu, Option.some.injEq]
                  exact ite_eq_right_iff.mpr (fun h ↦ absurd h hgca)
                exact hkill u c hcrest hck hst1u
          · have hda : d ≠ g a := hd a List.mem_cons_self ha
            have hst1u : st1.label u = some d := by
              simp only [st1, LcwState.step_relabel, hdu, Option.some.injEq]
              exact ite_eq_right_iff.mpr (fun h ↦ absurd h hda)
            exact hkeep u d hd0 (fun c hc hck ↦ hd c (List.mem_cons_of_mem _ hc) hck) hst1u
        · simp only [List.filterMap_cons, dite_eq_right ha]
          obtain ⟨hsz, hadj, h0, hkill, hkeep⟩ := ih st
          refine ⟨hsz, hadj, h0, fun u c hc hck hcu ↦ ?_, fun u d hd0 hd hdu ↦ ?_⟩
          · simp only [List.mem_cons] at hc
            rcases hc with rfl | hcrest
            · exact (ha hck).elim
            · exact hkill u c hcrest hck hcu
          · exact hkeep u d hd0 (fun c hc hck ↦ hd c (List.mem_cons_of_mem _ hc) hck) hdu
  obtain ⟨h1, h2, h3, h4, h5⟩ := hgen (List.finRange m) s_sim
  exact ⟨h1, h2, h3, fun u c ↦ h4 u c (List.mem_finRange c),
    fun u d hd0 hd ↦ h5 u d hd0 (fun c _ ↦ hd c)⟩

/-! ### Simulation 2: sink-augmented simulation with monotone taint set -/

private structure SinkSimInv {m k : ℕ} [NeZero k] (s₀ : LcwState m) (T : ℕ → Finset ℕ)
    (B : Finset ℕ) (s : LcwState m) (s_sim : LcwState k) (φ : ℕ → ℕ) (g : Fin m → Fin k) :
    Prop where
  wf : s.IsWellFormed
  lbl_some : ∀ u < s.size, (s.label u).isSome
  wf_sim : s_sim.IsWellFormed
  sz_ge : s₀.size ≤ s.size
  sz_sim_pos : 1 ≤ s_sim.size
  lbl_sim_0 : s_sim.label 0 = some 0
  no_adj_0 : ∀ v, ¬ s_sim.adj 0 v ∧ ¬ s_sim.adj v 0
  sim_pos : ∀ b ∈ B, b < s.size → 1 ≤ φ b ∧ φ b < s_sim.size
  sim_inj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ < s.size → b₂ < s.size → φ b₁ = φ b₂ → b₁ = b₂
  sim_surj : ∀ v, 1 ≤ v → v < s_sim.size → ∃ b ∈ B, b < s.size ∧ φ b = v
  lbl_map : ∀ b ∈ B, b < s.size → ∀ c : Fin m,
    s.label b = some c → s_sim.label (φ b) = some (if c ∈ taintedLabels s T then 0 else g c)
  g_ne0 : ∀ c ∈ untaintedActive s B T, g c ≠ 0
  g_inj : ∀ c₁ ∈ untaintedActive s B T, ∀ c₂ ∈ untaintedActive s B T, g c₁ = g c₂ → c₁ = c₂
  adj_iff : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ < s.size → b₂ < s.size →
    (s_sim.adj (φ b₁) (φ b₂) ↔ s.adj b₁ b₂)

private lemma foldl_append_singleton {α β : Type*} (f : α → β → α) (a : α) (L : List β) (x : β) :
    (L ++ [x]).foldl f a = f (L.foldl f a) x := by
  rw [List.foldl_append]; rfl

private theorem sinkSim_step {m k : ℕ} [NeZero k] {s₀ : LcwState m}
    (T : ℕ → Finset ℕ) {B : Finset ℕ} {s : LcwState m} (op : LcwOp m)
    (hT_mono : ∀ sz₁ sz₂, sz₁ ≤ sz₂ → T sz₁ ⊆ T sz₂)
    (hno_tb_cur : ∀ t ∈ T s.size, ∀ u ∈ B, t < s.size → u < s.size → ¬ (s.step op).adj t u)
    (hcard : (untaintedActive (s.step op) B T).card ≤ k - 1)
    {s_sim : LcwState k} {φ : ℕ → ℕ} {g : Fin m → Fin k}
    (inv : SinkSimInv s₀ T B s s_sim φ g) :
    ∃ (stepOps : List (LcwOp k)) (φ' : ℕ → ℕ) (g' : Fin m → Fin k),
      SinkSimInv s₀ T B (s.step op) (stepOps.foldl LcwState.step s_sim) φ' g' ∧
      ∀ b ∈ B, b < s.size → φ' b = φ b := by
  classical
  cases op with
  | intro l =>
      have hwf' : (s.step (.intro l)).IsWellFormed := inv.wf.step _
      have hlbl' : ∀ u < (s.step (.intro l)).size, ((s.step (.intro l)).label u).isSome :=
        label_isSome_step inv.lbl_some _
      have hsz_step : (s.step (.intro l)).size = s.size + 1 := by simp [LcwState.step_intro]
      have hlbl_step : (s.step (.intro l)).label = Function.update s.label s.size (some l) := by
        simp [LcwState.step_intro]
      have hadj_step : (s.step (.intro l)).adj = s.adj := by simp [LcwState.step_intro]
      generalize hs'_def : s.step (.intro l) = s' at hcard hwf' hlbl' hsz_step hlbl_step hadj_step
      let toKill : Finset (Fin m) :=
        (untaintedActive s B T).filter fun c ↦ c ∈ taintedLabels s' T
      have hkill_ne0 : ∀ c ∈ toKill, g c ≠ 0 := fun c hc ↦
        inv.g_ne0 c (Finset.mem_filter.mp hc).1
      let pKill := killTaintedOps g toKill hkill_ne0
      have hwf_mid : (pKill.foldl LcwState.step s_sim).IsWellFormed :=
        LcwState.isWellFormed_foldl inv.wf_sim pKill
      obtain ⟨hksz, hkadj, hk0, hkkill, hkkeep⟩ := foldl_killTaintedOps g toKill hkill_ne0 s_sim
      generalize hs_mid_def : pKill.foldl LcwState.step s_sim = s_mid
        at hwf_mid hksz hkadj hk0 hkkill hkkeep
      have hmid_0 : s_mid.label 0 = some 0 := hk0 0 inv.lbl_sim_0
      have hmid_noadj0 : ∀ v, ¬ s_mid.adj 0 v ∧ ¬ s_mid.adj v 0 := fun v ↦
        ⟨fun h ↦ (inv.no_adj_0 v).1 ((hkadj 0 v).mp h),
         fun h ↦ (inv.no_adj_0 v).2 ((hkadj v 0).mp h)⟩
      have hmid_lbl : ∀ b ∈ B, b < s.size → ∀ c : Fin m,
          s.label b = some c →
          s_mid.label (φ b) = some (if c ∈ taintedLabels s' T then 0 else g c) := by
        intro b hb hblt c hlc
        have hsim_b := inv.lbl_map b hb hblt c hlc
        by_cases hct_old : c ∈ taintedLabels s T
        · have hct_new : c ∈ taintedLabels s' T :=
            hs'_def ▸ taintedLabels_step_intro_subset s l T hT_mono hct_old
          simp only [hct_old, ↓reduceIte] at hsim_b
          simp only [hct_new, ↓reduceIte]
          exact hk0 (φ b) hsim_b
        · have hcu : c ∈ untaintedActive s B T :=
            mem_untaintedActive.mpr ⟨mem_activeLabels.mpr ⟨b, hb, hblt, hlc⟩, hct_old⟩
          simp only [hct_old, ↓reduceIte] at hsim_b
          by_cases hct_new : c ∈ taintedLabels s' T
          · simp only [hct_new, ↓reduceIte]
            exact hkkill (φ b) c (Finset.mem_filter.mpr ⟨hcu, hct_new⟩) hsim_b
          · simp only [hct_new, ↓reduceIte]
            refine hkkeep (φ b) (g c) (inv.g_ne0 c hcu) (fun c' hc' heq ↦ ?_) hsim_b
            have hc'_u : c' ∈ untaintedActive s B T := (Finset.mem_filter.mp hc').1
            have hc'_t : c' ∈ taintedLabels s' T := (Finset.mem_filter.mp hc').2
            exact hct_new ((inv.g_inj c hcu c' hc'_u heq) ▸ hc'_t)
      have hunt_old_sub : ∀ c ∈ untaintedActive s' B T, c ≠ l →
          c ∈ untaintedActive s B T ∧ c ∉ toKill := by
        intro c hc hcl
        rw [mem_untaintedActive, mem_activeLabels, hsz_step, hlbl_step] at hc
        simp only [Function.update_apply] at hc
        obtain ⟨⟨u, huB, hult, hlu⟩, hct_new⟩ := hc
        have hune : u ≠ s.size := by
          intro heq; subst heq; simp at hlu; exact hcl hlu.symm
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hune)] at hlu
        have hct_old : c ∉ taintedLabels s T := fun h ↦
          hct_new (hs'_def ▸ taintedLabels_step_intro_subset s l T hT_mono h)
        have hcu : c ∈ untaintedActive s B T :=
          mem_untaintedActive.mpr ⟨mem_activeLabels.mpr ⟨u, huB, by omega, hlu⟩, hct_old⟩
        exact ⟨hcu, fun hkill ↦ hct_new (Finset.mem_filter.mp hkill).2⟩
      by_cases hszB : s.size ∈ B
      · by_cases hlt_new : l ∈ taintedLabels s' T
        · refine ⟨pKill ++ [.intro 0], Function.update φ s.size s_mid.size, g, ?_,
            fun b hb hblt ↦ by simp [show b ≠ s.size by omega]⟩
          rw [foldl_append_singleton, hs_mid_def]
          refine ⟨hwf', hlbl', hwf_mid.step _,
            by have := inv.sz_ge; omega, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [LcwState.step_intro, Function.update_apply]
            rw [ite_eq_right_iff.mpr (fun h ↦ by have := inv.sz_sim_pos; omega)]
            exact hmid_0
          · intro v; simp only [LcwState.step_intro]; exact hmid_noadj0 v
          · intro b hb hblt
            simp only [LcwState.step_intro, Function.update_apply] at hblt ⊢
            split_ifs with hbsz
            · have := inv.sz_sim_pos; omega
            · have hp := inv.sim_pos b hb (by omega); omega
          · intro b₁ hb₁ b₂ hb₂ h1 h2 heq
            simp only [Function.update_apply] at h1 h2 heq
            split_ifs at heq with h1s h2s h2s
            · exact h1s.trans h2s.symm
            · have := (inv.sim_pos b₂ hb₂ (by omega)).2; omega
            · have := (inv.sim_pos b₁ hb₁ (by omega)).2; omega
            · exact inv.sim_inj b₁ hb₁ b₂ hb₂ (by omega) (by omega) heq
          · intro v hv1 hv2
            simp only [LcwState.step_intro] at hv2
            rcases Nat.lt_succ_iff_lt_or_eq.mp hv2 with hvlt | rfl
            · obtain ⟨b, hb, hblt, rfl⟩ := inv.sim_surj v hv1 (hksz ▸ hvlt)
              exact ⟨b, hb, by omega, by simp [show b ≠ s.size by omega]⟩
            · exact ⟨s.size, hszB, by omega, by simp⟩
          · intro b hb hblt c hlc
            simp only [LcwState.step_intro, Function.update_apply] at hblt hlc ⊢
            rw [hlbl_step, Function.update_apply] at hlc
            split_ifs at hlc with hbsz
            · cases hlc; simp [hbsz, hlt_new]
            · have hφne : φ b ≠ s_mid.size := by
                have := (inv.sim_pos b hb (by omega)).2; omega
              simp only [hbsz, ↓reduceIte]
              rw [ite_eq_right_iff.mpr (fun h ↦ (hφne h).elim)]
              exact hmid_lbl b hb (by omega) c hlc
          · intro c hc
            have hcl : c ≠ l := fun h ↦ (mem_untaintedActive.mp hc).2 (h ▸ hlt_new)
            exact inv.g_ne0 c (hunt_old_sub c hc hcl).1
          · intro c₁ hc₁ c₂ hc₂ heq
            have hc1l : c₁ ≠ l := fun h ↦ (mem_untaintedActive.mp hc₁).2 (h ▸ hlt_new)
            have hc2l : c₂ ≠ l := fun h ↦ (mem_untaintedActive.mp hc₂).2 (h ▸ hlt_new)
            exact inv.g_inj c₁ (hunt_old_sub c₁ hc₁ hc1l).1 c₂ (hunt_old_sub c₂ hc₂ hc2l).1 heq
          · intro b₁ hb₁ b₂ hb₂ h1 h2
            simp only [LcwState.step_intro, Function.update_apply, hadj_step] at h1 h2 ⊢
            split_ifs with h1s h2s h2s
            · subst h1s; subst h2s
              exact ⟨fun h ↦ (hwf_mid.2.1.irrefl _ h).elim, fun h ↦ (inv.wf.2.1.irrefl _ h).elim⟩
            · subst h1s
              exact ⟨fun h ↦ (Nat.lt_irrefl _ (hwf_mid.2.2.2 _ _ h).1).elim,
                fun h ↦ (Nat.lt_irrefl _ (inv.wf.2.2.2 _ _ h).1).elim⟩
            · subst h2s
              exact ⟨fun h ↦ (Nat.lt_irrefl _ (hwf_mid.2.2.2 _ _ h).2).elim,
                fun h ↦ (Nat.lt_irrefl _ (inv.wf.2.2.2 _ _ h).2).elim⟩
            · rw [hkadj]; exact inv.adj_iff b₁ hb₁ b₂ hb₂ (by omega) (by omega)
        · have hl_unt' : l ∈ untaintedActive s' B T :=
            mem_untaintedActive.mpr ⟨mem_activeLabels.mpr
              ⟨s.size, hszB, by omega, by simp [hlbl_step]⟩, hlt_new⟩
          by_cases hl_old : l ∈ untaintedActive s B T
          · refine ⟨pKill ++ [.intro (g l)], Function.update φ s.size s_mid.size, g, ?_,
              fun b hb hblt ↦ by simp [show b ≠ s.size by omega]⟩
            rw [foldl_append_singleton, hs_mid_def]
            refine ⟨hwf', hlbl', hwf_mid.step _,
              by have := inv.sz_ge; omega, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [LcwState.step_intro, Function.update_apply]
              rw [ite_eq_right_iff.mpr (fun h ↦ by have := inv.sz_sim_pos; omega)]
              exact hmid_0
            · intro v; simp only [LcwState.step_intro]; exact hmid_noadj0 v
            · intro b hb hblt
              simp only [LcwState.step_intro, Function.update_apply] at hblt ⊢
              split_ifs with hbsz
              · have := inv.sz_sim_pos; omega
              · have hp := inv.sim_pos b hb (by omega); omega
            · intro b₁ hb₁ b₂ hb₂ h1 h2 heq
              simp only [Function.update_apply] at h1 h2 heq
              split_ifs at heq with h1s h2s h2s
              · exact h1s.trans h2s.symm
              · have := (inv.sim_pos b₂ hb₂ (by omega)).2; omega
              · have := (inv.sim_pos b₁ hb₁ (by omega)).2; omega
              · exact inv.sim_inj b₁ hb₁ b₂ hb₂ (by omega) (by omega) heq
            · intro v hv1 hv2
              simp only [LcwState.step_intro] at hv2
              rcases Nat.lt_succ_iff_lt_or_eq.mp hv2 with hvlt | rfl
              · obtain ⟨b, hb, hblt, rfl⟩ := inv.sim_surj v hv1 (hksz ▸ hvlt)
                exact ⟨b, hb, by omega, by simp [show b ≠ s.size by omega]⟩
              · exact ⟨s.size, hszB, by omega, by simp⟩
            · intro b hb hblt c hlc
              simp only [LcwState.step_intro, Function.update_apply] at hblt hlc ⊢
              rw [hlbl_step, Function.update_apply] at hlc
              split_ifs at hlc with hbsz
              · cases hlc; simp [hbsz, hlt_new]
              · have hφne : φ b ≠ s_mid.size := by
                  have := (inv.sim_pos b hb (by omega)).2; omega
                simp only [hbsz, ↓reduceIte]
                rw [ite_eq_right_iff.mpr (fun h ↦ (hφne h).elim)]
                exact hmid_lbl b hb (by omega) c hlc
            · intro c hc
              by_cases hcl : c = l
              · subst hcl; exact inv.g_ne0 c hl_old
              · exact inv.g_ne0 c (hunt_old_sub c hc hcl).1
            · intro c₁ hc₁ c₂ hc₂ heq
              have h1 : c₁ ∈ untaintedActive s B T := by
                by_cases h : c₁ = l
                · subst h; exact hl_old
                · exact (hunt_old_sub c₁ hc₁ h).1
              have h2 : c₂ ∈ untaintedActive s B T := by
                by_cases h : c₂ = l
                · subst h; exact hl_old
                · exact (hunt_old_sub c₂ hc₂ h).1
              exact inv.g_inj c₁ h1 c₂ h2 heq
            · intro b₁ hb₁ b₂ hb₂ h1 h2
              simp only [LcwState.step_intro, Function.update_apply, hadj_step] at h1 h2 ⊢
              split_ifs with h1s h2s h2s
              · subst h1s; subst h2s
                exact ⟨fun h ↦ (hwf_mid.2.1.irrefl _ h).elim, fun h ↦ (inv.wf.2.1.irrefl _ h).elim⟩
              · subst h1s
                exact ⟨fun h ↦ (Nat.lt_irrefl _ (hwf_mid.2.2.2 _ _ h).1).elim,
                  fun h ↦ (Nat.lt_irrefl _ (inv.wf.2.2.2 _ _ h).1).elim⟩
              · subst h2s
                exact ⟨fun h ↦ (Nat.lt_irrefl _ (hwf_mid.2.2.2 _ _ h).2).elim,
                  fun h ↦ (Nat.lt_irrefl _ (inv.wf.2.2.2 _ _ h).2).elim⟩
              · rw [hkadj]; exact inv.adj_iff b₁ hb₁ b₂ hb₂ (by omega) (by omega)
          · let restU := (untaintedActive s' B T).erase l
            have hrest_sub : ∀ c ∈ restU, c ∈ untaintedActive s B T := fun c hc ↦
              (hunt_old_sub c (Finset.mem_erase.mp hc).2 (Finset.mem_erase.mp hc).1).1
            have hrest_lt : restU.card < k - 1 := by
              have h1 : restU.card < (untaintedActive s' B T).card :=
                Finset.card_erase_lt_of_mem hl_unt'
              omega
            let avoid : Finset (Fin k) := insert 0 (restU.image g)
            have havoid_lt : avoid.card < Fintype.card (Fin k) := by
              rw [Fintype.card_fin]
              have h1 : avoid.card ≤ (restU.image g).card + 1 := Finset.card_insert_le _ _
              have h2 : (restU.image g).card ≤ restU.card := Finset.card_image_le
              omega
            obtain ⟨d, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card havoid_lt
            have hd_ne0 : d ≠ 0 := fun h ↦ hd.2 (Finset.mem_insert.mpr (Or.inl h))
            have hd_fresh : ∀ c ∈ restU, g c ≠ d := fun c hc heq ↦
              hd.2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨c, hc, heq⟩)))
            let g' := Function.update g l d
            refine ⟨pKill ++ [.intro d], Function.update φ s.size s_mid.size, g', ?_,
              fun b hb hblt ↦ by simp [show b ≠ s.size by omega]⟩
            rw [foldl_append_singleton, hs_mid_def]
            refine ⟨hwf', hlbl', hwf_mid.step _,
              by have := inv.sz_ge; omega, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [LcwState.step_intro, Function.update_apply]
              rw [ite_eq_right_iff.mpr (fun h ↦ by have := inv.sz_sim_pos; omega)]
              exact hmid_0
            · intro v; simp only [LcwState.step_intro]; exact hmid_noadj0 v
            · intro b hb hblt
              simp only [LcwState.step_intro, Function.update_apply] at hblt ⊢
              split_ifs with hbsz
              · have := inv.sz_sim_pos; omega
              · have hp := inv.sim_pos b hb (by omega); omega
            · intro b₁ hb₁ b₂ hb₂ h1 h2 heq
              simp only [Function.update_apply] at h1 h2 heq
              split_ifs at heq with h1s h2s h2s
              · exact h1s.trans h2s.symm
              · have := (inv.sim_pos b₂ hb₂ (by omega)).2; omega
              · have := (inv.sim_pos b₁ hb₁ (by omega)).2; omega
              · exact inv.sim_inj b₁ hb₁ b₂ hb₂ (by omega) (by omega) heq
            · intro v hv1 hv2
              simp only [LcwState.step_intro] at hv2
              rcases Nat.lt_succ_iff_lt_or_eq.mp hv2 with hvlt | rfl
              · obtain ⟨b, hb, hblt, rfl⟩ := inv.sim_surj v hv1 (hksz ▸ hvlt)
                exact ⟨b, hb, by omega, by simp [show b ≠ s.size by omega]⟩
              · exact ⟨s.size, hszB, by omega, by simp⟩
            · intro b hb hblt c hlc
              simp only [LcwState.step_intro, Function.update_apply] at hblt hlc ⊢
              rw [hlbl_step, Function.update_apply] at hlc
              split_ifs at hlc with hbsz
              · cases hlc; simp [hbsz, hlt_new, g']
              · have hφne : φ b ≠ s_mid.size := by
                  have := (inv.sim_pos b hb (by omega)).2; omega
                simp only [hbsz, ↓reduceIte]
                rw [ite_eq_right_iff.mpr (fun h ↦ (hφne h).elim)]
                rw [hmid_lbl b hb (by omega) c hlc]
                by_cases hct : c ∈ taintedLabels s' T
                · simp [hct]
                · have hcl : c ≠ l := fun h ↦ by
                    subst h
                    have hct_old : c ∉ taintedLabels s T := fun ht ↦
                      hct (hs'_def ▸ taintedLabels_step_intro_subset s c T hT_mono ht)
                    exact hl_old (mem_untaintedActive.mpr
                      ⟨mem_activeLabels.mpr ⟨b, hb, by omega, hlc⟩, hct_old⟩)
                  simp [hct, g', Function.update_of_ne hcl]
            · intro c hc
              by_cases hcl : c = l
              · subst hcl; simp [g', hd_ne0]
              · have hcr : c ∈ restU := Finset.mem_erase.mpr ⟨hcl, hc⟩
                simp [g', Function.update_of_ne hcl, inv.g_ne0 c (hrest_sub c hcr)]
            · intro c₁ hc₁ c₂ hc₂ heq
              by_cases h1 : c₁ = l <;> by_cases h2 : c₂ = l
              · exact h1.trans h2.symm
              · subst h1
                have h2r : c₂ ∈ restU := Finset.mem_erase.mpr ⟨h2, hc₂⟩
                simp only [g', Function.update_self, Function.update_of_ne h2] at heq
                exact absurd heq.symm (hd_fresh c₂ h2r)
              · subst h2
                have h1r : c₁ ∈ restU := Finset.mem_erase.mpr ⟨h1, hc₁⟩
                simp only [g', Function.update_self, Function.update_of_ne h1] at heq
                exact absurd heq (hd_fresh c₁ h1r)
              · have h1r : c₁ ∈ restU := Finset.mem_erase.mpr ⟨h1, hc₁⟩
                have h2r : c₂ ∈ restU := Finset.mem_erase.mpr ⟨h2, hc₂⟩
                simp only [g', Function.update_of_ne h1, Function.update_of_ne h2] at heq
                exact inv.g_inj c₁ (hrest_sub c₁ h1r) c₂ (hrest_sub c₂ h2r) heq
            · intro b₁ hb₁ b₂ hb₂ h1 h2
              simp only [LcwState.step_intro, Function.update_apply, hadj_step] at h1 h2 ⊢
              split_ifs with h1s h2s h2s
              · subst h1s; subst h2s
                exact ⟨fun h ↦ (hwf_mid.2.1.irrefl _ h).elim, fun h ↦ (inv.wf.2.1.irrefl _ h).elim⟩
              · subst h1s
                exact ⟨fun h ↦ (Nat.lt_irrefl _ (hwf_mid.2.2.2 _ _ h).1).elim,
                  fun h ↦ (Nat.lt_irrefl _ (inv.wf.2.2.2 _ _ h).1).elim⟩
              · subst h2s
                exact ⟨fun h ↦ (Nat.lt_irrefl _ (hwf_mid.2.2.2 _ _ h).2).elim,
                  fun h ↦ (Nat.lt_irrefl _ (inv.wf.2.2.2 _ _ h).2).elim⟩
              · rw [hkadj]; exact inv.adj_iff b₁ hb₁ b₂ hb₂ (by omega) (by omega)
      · have hlt_iff : ∀ b ∈ B, b < s'.size ↔ b < s.size := fun b hb ↦ by
          have hne : b ≠ s.size := fun h ↦ hszB (h ▸ hb)
          omega
        have hunt_sub : untaintedActive s' B T ⊆ untaintedActive s B T := by
          intro c hc
          rw [mem_untaintedActive] at hc ⊢
          have hc_act : c ∈ activeLabels s B := by
            have h1 := hc.1
            rw [← hs'_def, activeLabels_step_intro_notMem' l hszB] at h1
            exact h1
          exact ⟨hc_act, fun ht ↦ hc.2 (hs'_def ▸ taintedLabels_step_intro_subset s l T hT_mono ht)⟩
        refine ⟨pKill, φ, g, ?_, fun _ _ _ ↦ rfl⟩
        rw [hs_mid_def]
        refine ⟨hwf', hlbl', hwf_mid,
          by have := inv.sz_ge; omega, hksz ▸ inv.sz_sim_pos, hmid_0, hmid_noadj0,
          fun b hb hblt ↦ hksz ▸ inv.sim_pos b hb ((hlt_iff b hb).mp hblt),
          fun b₁ hb₁ b₂ hb₂ h1 h2 ↦
            inv.sim_inj b₁ hb₁ b₂ hb₂ ((hlt_iff b₁ hb₁).mp h1) ((hlt_iff b₂ hb₂).mp h2),
          fun v hv1 hv2 ↦ let ⟨b, hb, hblt, hbv⟩ := inv.sim_surj v hv1 (hksz ▸ hv2)
            ⟨b, hb, (hlt_iff b hb).mpr hblt, hbv⟩,
          ?_, fun c hc ↦ inv.g_ne0 c (hunt_sub hc),
          fun c₁ hc₁ c₂ hc₂ ↦ inv.g_inj c₁ (hunt_sub hc₁) c₂ (hunt_sub hc₂),
          fun b₁ hb₁ b₂ hb₂ h1 h2 ↦ by
            rw [hadj_step]
            exact (hkadj _ _).trans
              (inv.adj_iff b₁ hb₁ b₂ hb₂ ((hlt_iff b₁ hb₁).mp h1) ((hlt_iff b₂ hb₂).mp h2))⟩
        intro b hb hblt c hlc
        have hblt' : b < s.size := (hlt_iff b hb).mp hblt
        have hne : b ≠ s.size := by omega
        rw [hlbl_step, Function.update_of_ne hne] at hlc
        exact hmid_lbl b hb hblt' c hlc
  | join a b hne =>
      let s' := s.step (.join a b hne)
      have ht_eq : taintedLabels s' T = taintedLabels s T := taintedLabels_step_join s a b hne T
      have hu_eq : untaintedActive s' B T = untaintedActive s B T :=
        untaintedActive_step_join s a b hne B T
      by_cases hab : a ∈ untaintedActive s B T ∧ b ∈ untaintedActive s B T
      · have hgab : g a ≠ g b := fun h ↦ hne (inv.g_inj a hab.1 b hab.2 h)
        have hga0 : g a ≠ 0 := inv.g_ne0 a hab.1
        have hgb0 : g b ≠ 0 := inv.g_ne0 b hab.2
        refine ⟨[.join (g a) (g b) hgab], φ, g, ?_, fun _ _ _ ↦ rfl⟩
        refine ⟨inv.wf.step _, label_isSome_step inv.lbl_some _,
          by simpa using inv.wf_sim.step (.join (g a) (g b) hgab), inv.sz_ge,
          inv.sz_sim_pos, inv.lbl_sim_0, ?_, inv.sim_pos, inv.sim_inj, inv.sim_surj,
          ?_, ?_, ?_, ?_⟩
        · intro v
          simp only [List.foldl_cons, List.foldl_nil, LcwState.step_join, inv.lbl_sim_0,
            Option.some.injEq, hga0.symm, hgb0.symm, false_and, and_false, or_false]
          exact inv.no_adj_0 v
        · intro b₀ hb₀ hblt c hlc
          simp only [List.foldl_cons, List.foldl_nil, LcwState.step_join]
          exact inv.lbl_map b₀ hb₀ hblt c hlc
        · rw [hu_eq]; exact inv.g_ne0
        · rw [hu_eq]; exact inv.g_inj
        · intro b₁ hb₁ b₂ hb₂ h1 h2
          simp only [List.foldl_cons, List.foldl_nil, LcwState.step_join,
            inv.adj_iff b₁ hb₁ b₂ hb₂ h1 h2]
          obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp (inv.lbl_some b₁ h1)
          obtain ⟨c₂, hc₂⟩ := Option.isSome_iff_exists.mp (inv.lbl_some b₂ h2)
          have hc₁A : c₁ ∈ activeLabels s B := mem_activeLabels.mpr ⟨b₁, hb₁, h1, hc₁⟩
          have hc₂A : c₂ ∈ activeLabels s B := mem_activeLabels.mpr ⟨b₂, hb₂, h2, hc₂⟩
          have hsim₁ := inv.lbl_map b₁ hb₁ h1 c₁ hc₁
          have hsim₂ := inv.lbl_map b₂ hb₂ h2 c₂ hc₂
          simp only [hc₁, hc₂, hsim₁, hsim₂, Option.some.injEq]
          constructor
          · rintro (h | ⟨h1a, h2b⟩ | ⟨h1b, h2a⟩)
            · exact Or.inl h
            · have hc1t : c₁ ∉ taintedLabels s T := fun ht ↦ by
                simp only [ht, ↓reduceIte] at h1a; exact hga0 h1a.symm
              have hc2t : c₂ ∉ taintedLabels s T := fun ht ↦ by
                simp only [ht, ↓reduceIte] at h2b; exact hgb0 h2b.symm
              simp only [hc1t, ↓reduceIte] at h1a
              simp only [hc2t, ↓reduceIte] at h2b
              exact Or.inr (Or.inl ⟨inv.g_inj c₁ (mem_untaintedActive.mpr ⟨hc₁A, hc1t⟩) a hab.1 h1a,
                inv.g_inj c₂ (mem_untaintedActive.mpr ⟨hc₂A, hc2t⟩) b hab.2 h2b⟩)
            · have hc1t : c₁ ∉ taintedLabels s T := fun ht ↦ by
                simp only [ht, ↓reduceIte] at h1b; exact hgb0 h1b.symm
              have hc2t : c₂ ∉ taintedLabels s T := fun ht ↦ by
                simp only [ht, ↓reduceIte] at h2a; exact hga0 h2a.symm
              simp only [hc1t, ↓reduceIte] at h1b
              simp only [hc2t, ↓reduceIte] at h2a
              exact Or.inr (Or.inr ⟨inv.g_inj c₁ (mem_untaintedActive.mpr ⟨hc₁A, hc1t⟩) b hab.2 h1b,
                inv.g_inj c₂ (mem_untaintedActive.mpr ⟨hc₂A, hc2t⟩) a hab.1 h2a⟩)
          · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact Or.inl h
            · have hat := (mem_untaintedActive.mp hab.1).2
              have hbt := (mem_untaintedActive.mp hab.2).2
              exact Or.inr (Or.inl ⟨by simp [hat], by simp [hbt]⟩)
            · have hat := (mem_untaintedActive.mp hab.1).2
              have hbt := (mem_untaintedActive.mp hab.2).2
              exact Or.inr (Or.inr ⟨by simp [hbt], by simp [hat]⟩)
      · refine ⟨[], φ, g, ?_, fun _ _ _ ↦ rfl⟩
        refine ⟨inv.wf.step _, label_isSome_step inv.lbl_some _, inv.wf_sim, inv.sz_ge,
          inv.sz_sim_pos, inv.lbl_sim_0, inv.no_adj_0, inv.sim_pos, inv.sim_inj, inv.sim_surj,
          ?_, ?_, ?_, ?_⟩
        · intro b₀ hb₀ hblt c hlc
          simp only [List.foldl_nil]
          exact inv.lbl_map b₀ hb₀ hblt c hlc
        · rw [hu_eq]; exact inv.g_ne0
        · rw [hu_eq]; exact inv.g_inj
        · intro b₁ hb₁ b₂ hb₂ h1 h2
          simp only [List.foldl_nil, LcwState.step_join, inv.adj_iff b₁ hb₁ b₂ hb₂ h1 h2]
          refine ⟨fun h ↦ Or.inl h, ?_⟩
          rintro (h | ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩)
          · exact h
          · have haA : a ∈ activeLabels s B := mem_activeLabels.mpr ⟨b₁, hb₁, h1, hl1⟩
            have hbA : b ∈ activeLabels s B := mem_activeLabels.mpr ⟨b₂, hb₂, h2, hl2⟩
            by_cases hat : a ∈ taintedLabels s T
            · obtain ⟨t, htT, htlt, htl⟩ := mem_taintedLabels.mp hat
              exact False.elim
                (hno_tb_cur t htT b₂ hb₂ htlt h2 (by simp [LcwState.step_join, htl, hl2]))
            · have haU : a ∈ untaintedActive s B T := mem_untaintedActive.mpr ⟨haA, hat⟩
              have hbt : b ∈ taintedLabels s T := by
                by_contra hbt; exact hab ⟨haU, mem_untaintedActive.mpr ⟨hbA, hbt⟩⟩
              obtain ⟨t, htT, htlt, htl⟩ := mem_taintedLabels.mp hbt
              exact False.elim
                (hno_tb_cur t htT b₁ hb₁ htlt h1 (by simp [LcwState.step_join, htl, hl1]))
          · have haA : a ∈ activeLabels s B := mem_activeLabels.mpr ⟨b₂, hb₂, h2, hl2⟩
            have hbA : b ∈ activeLabels s B := mem_activeLabels.mpr ⟨b₁, hb₁, h1, hl1⟩
            by_cases hat : a ∈ taintedLabels s T
            · obtain ⟨t, htT, htlt, htl⟩ := mem_taintedLabels.mp hat
              exact False.elim
                (hno_tb_cur t htT b₁ hb₁ htlt h1 (by simp [LcwState.step_join, htl, hl1]))
            · have haU : a ∈ untaintedActive s B T := mem_untaintedActive.mpr ⟨haA, hat⟩
              have hbt : b ∈ taintedLabels s T := by
                by_contra hbt; exact hab ⟨haU, mem_untaintedActive.mpr ⟨hbA, hbt⟩⟩
              obtain ⟨t, htT, htlt, htl⟩ := mem_taintedLabels.mp hbt
              exact False.elim
                (hno_tb_cur t htT b₂ hb₂ htlt h2 (by simp [LcwState.step_join, htl, hl2]))
  | relabel a b hne =>
      let s' := s.step (.relabel a b hne)
      by_cases ha : a ∈ untaintedActive s B T
      · have hat_not : a ∉ taintedLabels s T := (mem_untaintedActive.mp ha).2
        have ht_eq : taintedLabels s' T = taintedLabels s T :=
          taintedLabels_step_relabel_of_notMem s a b hne T hat_not
        by_cases hb : b ∈ untaintedActive s B T
        · have hgab : g a ≠ g b := fun h ↦ hne (inv.g_inj a ha b hb h)
          have hga0 : g a ≠ 0 := inv.g_ne0 a ha
          have hunt_sub : untaintedActive s' B T ⊆ untaintedActive s B T := by
            intro c hc
            rw [mem_untaintedActive, ht_eq,
              activeLabels_step_relabel_of_mem' hne (mem_untaintedActive.mp ha).1,
              Finset.mem_insert, Finset.mem_erase] at hc
            rcases hc with ⟨rfl | ⟨_, hcA⟩, hct⟩
            · exact hb
            · exact mem_untaintedActive.mpr ⟨hcA, hct⟩
          refine ⟨[.relabel (g a) (g b) hgab], φ, g, ?_, fun _ _ _ ↦ rfl⟩
          refine ⟨inv.wf.step _, label_isSome_step inv.lbl_some _,
            by simpa using inv.wf_sim.step (.relabel (g a) (g b) hgab), inv.sz_ge,
            inv.sz_sim_pos, ?_, inv.no_adj_0, inv.sim_pos, inv.sim_inj, inv.sim_surj,
            ?_, fun c hc ↦ inv.g_ne0 c (hunt_sub hc),
            fun c₁ hc₁ c₂ hc₂ ↦ inv.g_inj c₁ (hunt_sub hc₁) c₂ (hunt_sub hc₂), inv.adj_iff⟩
          · simp only [List.foldl_cons, List.foldl_nil, LcwState.step_relabel, inv.lbl_sim_0,
              Option.some.injEq]
            exact ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hga0)
          · intro u hu hult c hlc
            change (s_sim.step (.relabel (g a) (g b) hgab)).label (φ u) =
              some (if c ∈ taintedLabels s' T then 0 else g c)
            rw [ht_eq]
            simp only [LcwState.step_relabel] at hlc ⊢
            obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (inv.lbl_some u hult)
            have hsim₀ := inv.lbl_map u hu hult c₀ hc₀
            rw [hc₀] at hlc
            by_cases hc₀a : c₀ = a
            · subst hc₀a; simp only [↓reduceIte, Option.some.injEq] at hlc; subst hlc
              simp [hat_not, (mem_untaintedActive.mp hb).2, hsim₀]
            · simp only [Option.some.injEq] at hlc
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc₀a)] at hlc
              cases hlc
              by_cases hct : c ∈ taintedLabels s T
              · simp [hct, hsim₀, hga0.symm]
              · have hcU : c ∈ untaintedActive s B T :=
                  mem_untaintedActive.mpr ⟨mem_activeLabels.mpr ⟨u, hu, hult, hc₀⟩, hct⟩
                have hgc : g c ≠ g a := fun h ↦ hc₀a (inv.g_inj c hcU a ha h)
                simp [hct, hsim₀, hgc]
        · by_cases hbt : b ∈ taintedLabels s T
          · have hga0 : g a ≠ 0 := inv.g_ne0 a ha
            have hunt_sub : untaintedActive s' B T ⊆ untaintedActive s B T := by
              intro c hc
              rw [mem_untaintedActive, ht_eq,
                activeLabels_step_relabel_of_mem' hne (mem_untaintedActive.mp ha).1,
                Finset.mem_insert, Finset.mem_erase] at hc
              rcases hc with ⟨rfl | ⟨_, hcA⟩, hct⟩
              · exact (hct hbt).elim
              · exact mem_untaintedActive.mpr ⟨hcA, hct⟩
            refine ⟨[.relabel (g a) 0 hga0], φ, g, ?_, fun _ _ _ ↦ rfl⟩
            refine ⟨inv.wf.step _, label_isSome_step inv.lbl_some _,
              by simpa using inv.wf_sim.step (.relabel (g a) 0 hga0), inv.sz_ge,
              inv.sz_sim_pos, ?_, inv.no_adj_0, inv.sim_pos, inv.sim_inj, inv.sim_surj,
              ?_, fun c hc ↦ inv.g_ne0 c (hunt_sub hc),
              fun c₁ hc₁ c₂ hc₂ ↦ inv.g_inj c₁ (hunt_sub hc₁) c₂ (hunt_sub hc₂), inv.adj_iff⟩
            · simp only [List.foldl_cons, List.foldl_nil, LcwState.step_relabel, inv.lbl_sim_0,
                Option.some.injEq]
              exact ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hga0)
            · intro u hu hult c hlc
              change (s_sim.step (.relabel (g a) 0 hga0)).label (φ u) =
                some (if c ∈ taintedLabels s' T then 0 else g c)
              rw [ht_eq]
              simp only [LcwState.step_relabel] at hlc ⊢
              obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (inv.lbl_some u hult)
              have hsim₀ := inv.lbl_map u hu hult c₀ hc₀
              rw [hc₀] at hlc
              by_cases hc₀a : c₀ = a
              · subst hc₀a; simp only [↓reduceIte, Option.some.injEq] at hlc; subst hlc
                simp [hat_not, hbt, hsim₀]
              · simp only [Option.some.injEq] at hlc
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc₀a)] at hlc
                cases hlc
                by_cases hct : c ∈ taintedLabels s T
                · simp [hct, hsim₀, hga0.symm]
                · have hcU : c ∈ untaintedActive s B T :=
                    mem_untaintedActive.mpr ⟨mem_activeLabels.mpr ⟨u, hu, hult, hc₀⟩, hct⟩
                  have hgc : g c ≠ g a := fun h ↦ hc₀a (inv.g_inj c hcU a ha h)
                  simp [hct, hsim₀, hgc]
          · have hbA_not : b ∉ activeLabels s B := fun h ↦ hb (mem_untaintedActive.mpr ⟨h, hbt⟩)
            let g' := Function.update g b (g a)
            have hunt_sub : ∀ c ∈ untaintedActive s' B T,
                c = b ∨ (c ≠ b ∧ c ∈ untaintedActive s B T) := by
              intro c hc
              rw [mem_untaintedActive, ht_eq,
                activeLabels_step_relabel_of_mem' hne (mem_untaintedActive.mp ha).1,
                Finset.mem_insert, Finset.mem_erase] at hc
              rcases hc with ⟨rfl | ⟨_, hcA⟩, hct⟩
              · exact Or.inl rfl
              · have hcb : c ≠ b := fun h ↦ hbA_not (h ▸ hcA)
                exact Or.inr ⟨hcb, mem_untaintedActive.mpr ⟨hcA, hct⟩⟩
            refine ⟨[], φ, g', ?_, fun _ _ _ ↦ rfl⟩
            refine ⟨inv.wf.step _, label_isSome_step inv.lbl_some _, inv.wf_sim, inv.sz_ge,
              inv.sz_sim_pos, inv.lbl_sim_0, inv.no_adj_0, inv.sim_pos, inv.sim_inj, inv.sim_surj,
              ?_, ?_, ?_, inv.adj_iff⟩
            · intro u hu hult c hlc
              change s_sim.label (φ u) = some (if c ∈ taintedLabels s' T then 0 else g' c)
              rw [ht_eq]
              simp only [LcwState.step_relabel] at hlc
              obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (inv.lbl_some u hult)
              have hsim₀ := inv.lbl_map u hu hult c₀ hc₀
              rw [hc₀] at hlc
              by_cases hc₀a : c₀ = a
              · subst hc₀a; simp only [↓reduceIte, Option.some.injEq] at hlc; subst hlc
                simp [hat_not, hbt, hsim₀, g']
              · simp only [Option.some.injEq] at hlc
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc₀a)] at hlc
                cases hlc
                have hc₀b : c ≠ b := fun h ↦ hbA_not (h ▸ mem_activeLabels.mpr ⟨u, hu, hult, hc₀⟩)
                rw [hsim₀]
                by_cases hct : c ∈ taintedLabels s T
                · simp [hct]
                · simp [hct, g', Function.update_of_ne hc₀b]
            · intro c hc
              rcases hunt_sub c hc with rfl | ⟨hcb, hcU⟩
              · simp [g', inv.g_ne0 a ha]
              · simp [g', Function.update_of_ne hcb, inv.g_ne0 c hcU]
            · intro c₁ hc₁ c₂ hc₂ heq
              rcases hunt_sub c₁ hc₁ with rfl | ⟨hc1b, hc1U⟩ <;>
                rcases hunt_sub c₂ hc₂ with rfl | ⟨hc2b, hc2U⟩
              · rfl
              · simp only [g', Function.update_self, Function.update_of_ne hc2b] at heq
                have : a = c₂ := inv.g_inj a ha c₂ hc2U heq
                exact absurd this.symm (by
                  rw [mem_untaintedActive, ht_eq,
                    activeLabels_step_relabel_of_mem' hne (mem_untaintedActive.mp ha).1,
                    Finset.mem_insert, Finset.mem_erase] at hc₂
                  rcases hc₂ with ⟨h | ⟨hca, _⟩, _⟩
                  · exact absurd h hc2b
                  · exact hca)
              · simp only [g', Function.update_self, Function.update_of_ne hc1b] at heq
                have : c₁ = a := inv.g_inj c₁ hc1U a ha heq
                exact absurd this (by
                  rw [mem_untaintedActive, ht_eq,
                    activeLabels_step_relabel_of_mem' hne (mem_untaintedActive.mp ha).1,
                    Finset.mem_insert, Finset.mem_erase] at hc₁
                  rcases hc₁ with ⟨h | ⟨hca, _⟩, _⟩
                  · exact absurd h hc1b
                  · exact hca)
              · simp only [g', Function.update_of_ne hc1b, Function.update_of_ne hc2b] at heq
                exact inv.g_inj c₁ hc1U c₂ hc2U heq
      · by_cases hcase3a : a ∈ taintedLabels s T ∧ b ∈ untaintedActive s B T
        · have hgb0 : g b ≠ 0 := inv.g_ne0 b hcase3a.2
          have ht_new : taintedLabels s' T = insert b ((taintedLabels s T).erase a) :=
            taintedLabels_step_relabel_of_mem s a b hne T hcase3a.1
          have hunt_sub : untaintedActive s' B T ⊆ (untaintedActive s B T).erase b := by
            intro c hc
            rw [mem_untaintedActive, ht_new, Finset.mem_insert, Finset.mem_erase] at hc
            have hcb : c ≠ b := fun h ↦ hc.2 (Or.inl h)
            have hca : c ≠ a := by
              rintro rfl
              rw [mem_activeLabels] at hc
              dsimp only [s'] at hc
              rw [LcwState.step_relabel] at hc
              obtain ⟨u, _, _, hlu⟩ := hc.1
              dsimp only at hlu
              split_ifs at hlu with hua
              · exact hne (Option.some.inj hlu).symm
              · exact hua hlu
            have hct : c ∉ taintedLabels s T := fun ht ↦ hc.2 (Or.inr ⟨hca, ht⟩)
            have hcA : c ∈ activeLabels s B := by
              rw [mem_activeLabels] at hc
              dsimp only [s'] at hc
              rw [LcwState.step_relabel] at hc
              obtain ⟨u, hu, hult, hlu⟩ := hc.1
              dsimp only at hlu
              split_ifs at hlu with hua
              · cases hlu; exact (hcb rfl).elim
              · exact mem_activeLabels.mpr ⟨u, hu, hult, hlu⟩
            exact Finset.mem_erase.mpr ⟨hcb, mem_untaintedActive.mpr ⟨hcA, hct⟩⟩
          refine ⟨[.relabel (g b) 0 hgb0], φ, g, ?_, fun _ _ _ ↦ rfl⟩
          refine ⟨inv.wf.step _, label_isSome_step inv.lbl_some _,
            by simpa using inv.wf_sim.step (.relabel (g b) 0 hgb0), inv.sz_ge,
            inv.sz_sim_pos, ?_, inv.no_adj_0, inv.sim_pos, inv.sim_inj, inv.sim_surj,
            ?_, fun c hc ↦ inv.g_ne0 c (Finset.mem_of_mem_erase (hunt_sub hc)),
            fun c₁ hc₁ c₂ hc₂ ↦ inv.g_inj c₁ (Finset.mem_of_mem_erase (hunt_sub hc₁))
              c₂ (Finset.mem_of_mem_erase (hunt_sub hc₂)), inv.adj_iff⟩
          · simp only [List.foldl_cons, List.foldl_nil, LcwState.step_relabel, inv.lbl_sim_0,
              Option.some.injEq]
            exact ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hgb0)
          · intro u hu hult c hlc
            change (s_sim.step (.relabel (g b) 0 hgb0)).label (φ u) =
              some (if c ∈ taintedLabels s' T then 0 else g c)
            rw [ht_new]
            simp only [LcwState.step_relabel] at hlc ⊢
            obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (inv.lbl_some u hult)
            have hsim₀ := inv.lbl_map u hu hult c₀ hc₀
            rw [hc₀] at hlc
            by_cases hc₀a : c₀ = a
            · subst hc₀a; simp only [↓reduceIte, Option.some.injEq] at hlc; subst hlc
              simp [hcase3a.1, hsim₀]
            · simp only [Option.some.injEq] at hlc
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc₀a)] at hlc
              cases hlc
              by_cases hc₀b : c = b
              · subst hc₀b
                simp [(mem_untaintedActive.mp hcase3a.2).2, hsim₀]
              · by_cases hct : c ∈ taintedLabels s T
                · simp [hc₀b, hc₀a, hct, hsim₀, hgb0.symm]
                · have hcU : c ∈ untaintedActive s B T :=
                    mem_untaintedActive.mpr ⟨mem_activeLabels.mpr ⟨u, hu, hult, hc₀⟩, hct⟩
                  have hgc : g c ≠ g b := fun h ↦ hc₀b (inv.g_inj c hcU b hcase3a.2 h)
                  simp [hc₀b, hct, hsim₀, hgc]
        · refine ⟨[], φ, g, ?_, fun _ _ _ ↦ rfl⟩
          by_cases hat : a ∈ taintedLabels s T
          · have hb_notU : b ∉ untaintedActive s B T := fun hbU ↦ hcase3a ⟨hat, hbU⟩
            have ht_new : taintedLabels s' T = insert b ((taintedLabels s T).erase a) :=
              taintedLabels_step_relabel_of_mem s a b hne T hat
            have hunt_sub : untaintedActive s' B T ⊆ untaintedActive s B T := by
              intro c hc
              rw [mem_untaintedActive, ht_new, Finset.mem_insert, Finset.mem_erase] at hc
              have hcb : c ≠ b := fun h ↦ hc.2 (Or.inl h)
              have hcA : c ∈ activeLabels s B := by
                rw [mem_activeLabels] at hc
                dsimp only [s'] at hc
                rw [LcwState.step_relabel] at hc
                obtain ⟨u, hu, hult, hlu⟩ := hc.1
                dsimp only at hlu
                split_ifs at hlu with hua
                · cases hlu; exact (hcb rfl).elim
                · exact mem_activeLabels.mpr ⟨u, hu, hult, hlu⟩
              have hca : c ≠ a := by
                rintro rfl
                rw [mem_activeLabels] at hc
                dsimp only [s'] at hc
                rw [LcwState.step_relabel] at hc
                obtain ⟨v, _, _, hlv⟩ := hc.1
                dsimp only at hlv
                split_ifs at hlv with hua
                · exact hne (Option.some.inj hlv).symm
                · exact hua hlv
              exact mem_untaintedActive.mpr ⟨hcA, fun ht ↦ hc.2 (Or.inr ⟨hca, ht⟩)⟩
            refine ⟨inv.wf.step _, label_isSome_step inv.lbl_some _, inv.wf_sim, inv.sz_ge,
              inv.sz_sim_pos, inv.lbl_sim_0, inv.no_adj_0, inv.sim_pos, inv.sim_inj, inv.sim_surj,
              ?_, fun c hc ↦ inv.g_ne0 c (hunt_sub hc),
              fun c₁ hc₁ c₂ hc₂ ↦ inv.g_inj c₁ (hunt_sub hc₁) c₂ (hunt_sub hc₂), inv.adj_iff⟩
            intro u hu hult c hlc
            change s_sim.label (φ u) = some (if c ∈ taintedLabels s' T then 0 else g c)
            rw [ht_new]
            simp only [LcwState.step_relabel] at hlc
            obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (inv.lbl_some u hult)
            have hsim₀ := inv.lbl_map u hu hult c₀ hc₀
            rw [hc₀] at hlc
            by_cases hc₀a : c₀ = a
            · subst hc₀a; simp only [↓reduceIte, Option.some.injEq] at hlc; subst hlc
              simp [hat, hsim₀]
            · simp only [Option.some.injEq] at hlc
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc₀a)] at hlc
              cases hlc
              by_cases hc₀b : c = b
              · subst hc₀b
                have hbt : c ∈ taintedLabels s T := by
                  by_contra hbt
                  exact hb_notU
                    (mem_untaintedActive.mpr ⟨mem_activeLabels.mpr ⟨u, hu, hult, hc₀⟩, hbt⟩)
                simp [hbt, hsim₀]
              · rw [hsim₀]
                by_cases hct : c ∈ taintedLabels s T
                · simp [hc₀b, hc₀a, hct]
                · simp [hc₀b, hct]
          · have haA_not : a ∉ activeLabels s B := fun h ↦ ha (mem_untaintedActive.mpr ⟨h, hat⟩)
            have ht_eq : taintedLabels s' T = taintedLabels s T :=
              taintedLabels_step_relabel_of_notMem s a b hne T hat
            have ha_eq : activeLabels s' B = activeLabels s B :=
              activeLabels_step_relabel_of_notMem' hne haA_not
            have hu_eq : untaintedActive s' B T = untaintedActive s B T := by
              ext c; simp [mem_untaintedActive, ha_eq, ht_eq]
            refine ⟨inv.wf.step _, label_isSome_step inv.lbl_some _, inv.wf_sim, inv.sz_ge,
              inv.sz_sim_pos, inv.lbl_sim_0, inv.no_adj_0, inv.sim_pos, inv.sim_inj, inv.sim_surj,
              ?_, ?_, ?_, inv.adj_iff⟩
            · intro u hu hult c hlc
              change s_sim.label (φ u) = some (if c ∈ taintedLabels s' T then 0 else g c)
              rw [ht_eq]
              simp only [LcwState.step_relabel] at hlc
              have hnea : s.label u ≠ some a := fun h ↦
                haA_not (mem_activeLabels.mpr ⟨u, hu, hult, h⟩)
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnea)] at hlc
              exact inv.lbl_map u hu hult c hlc
            · rw [hu_eq]; exact inv.g_ne0
            · rw [hu_eq]; exact inv.g_inj

private theorem sinkSim_foldl {m k : ℕ} [NeZero k] {s₀ : LcwState m}
    (limit : ℕ) (T : ℕ → Finset ℕ) (B : Finset ℕ) (ops_all : List (LcwOp m))
    (hT_mono : ∀ sz₁ sz₂, sz₁ ≤ sz₂ → T sz₁ ⊆ T sz₂)
    (hno_tb : ∀ t ∈ T limit, ∀ b ∈ B, ¬ (ops_all.foldl LcwState.step s₀).adj t b) :
    ∀ (L : List (LcwOp m)) (sfx : List (LcwOp m)) {s : LcwState m} {s_sim : LcwState k}
      {φ : ℕ → ℕ} {g : Fin m → Fin k},
      (L ++ sfx).foldl LcwState.step s = ops_all.foldl LcwState.step s₀ →
      (L.foldl LcwState.step s).size ≤ limit →
      (∀ pfx' sfx', L = pfx' ++ sfx' →
        (untaintedActive (pfx'.foldl LcwState.step s) B T).card ≤ k - 1) →
      SinkSimInv s₀ T B s s_sim φ g →
      ∃ (simOps : List (LcwOp k)) (φ' : ℕ → ℕ) (g' : Fin m → Fin k),
        SinkSimInv s₀ T B (L.foldl LcwState.step s) (simOps.foldl LcwState.step s_sim) φ' g' ∧
        ∀ b ∈ B, b < s.size → φ' b = φ b := by
  intro L
  induction L with
  | nil => exact fun _ _ _ _ _ _ _ _ inv ↦ ⟨[], _, _, inv, fun _ _ _ ↦ rfl⟩
  | cons op rest ih =>
      intro sfx s s_sim φ g htot hlim hcard inv
      have hsz_op_lim : (s.step op).size ≤ limit :=
        le_trans (size_le_foldl (s.step op) rest) hlim
      have hcard_op : (untaintedActive (s.step op) B T).card ≤ k - 1 :=
        hcard [op] rest rfl
      have hno_tb_cur :
          ∀ t ∈ T s.size, ∀ u ∈ B, t < s.size → u < s.size → ¬ (s.step op).adj t u := by
        intro t ht u hu _ _ hadj_step
        have ht_lim : t ∈ T limit :=
          hT_mono s.size limit (le_trans (size_le_step s op) hsz_op_lim) ht
        have hadj_fin : (ops_all.foldl LcwState.step s₀).adj t u := by
          rw [← htot, List.cons_append, List.foldl_cons]
          exact adj_of_foldl (s.step op) (rest ++ sfx) hadj_step
        exact hno_tb t ht_lim u hu hadj_fin
      obtain ⟨stepOps, φ₁, g₁, inv₁, hφ₁⟩ :=
        sinkSim_step T op hT_mono hno_tb_cur hcard_op inv
      have hcard_rest : ∀ pfx' sfx', rest = pfx' ++ sfx' →
          (untaintedActive (pfx'.foldl LcwState.step (s.step op)) B T).card ≤ k - 1 :=
        fun pfx' sfx' h ↦ hcard (op :: pfx') sfx' (by simp [h])
      have htot' :
          (rest ++ sfx).foldl LcwState.step (s.step op) = ops_all.foldl LcwState.step s₀ := by
        simpa only [List.cons_append, List.foldl_cons] using htot
      obtain ⟨restOps, φ₂, g₂, inv₂, hφ₂⟩ := ih sfx htot' hlim hcard_rest inv₁
      refine ⟨stepOps ++ restOps, φ₂, g₂, ?_, fun b hb hblt ↦ ?_⟩
      · simpa only [List.foldl_cons, List.foldl_append] using inv₂
      · exact (hφ₂ b hb (by cases op <;> simp <;> omega)).trans (hφ₁ b hb hblt)

/-- **Sink-augmented active-label simulation**: if a vertex subset `B` introduced in
`[s₀.size, limit)` avoids a monotone taint set `T` (`T sz₁ ⊆ T sz₂`), no vertex in `T limit`
is adjacent to any vertex in `B` at the end of `ops`, and at every point of
`takeUntilSize limit s₀ ops` at most `k - 1` active labels of `B` appear outside `T s.size`,
then `inducedStateGraph s_final hs B` satisfies `HasSinkLcw` with `k` labels. -/
theorem hasSinkLcw_of_active_bound {m k : ℕ} [NeZero k]
    {s₀ : LcwState m} (hs₀ : s₀.IsWellFormed) (hs₀_lbl : ∀ u < s₀.size, (s₀.label u).isSome)
    (limit : ℕ) (hsz₀ : s₀.size ≤ limit)
    (ops : List (LcwOp m)) (hfin_sz : limit ≤ (ops.foldl LcwState.step s₀).size)
    (B : Finset ℕ) (hB : ∀ b ∈ B, s₀.size ≤ b ∧ b < limit)
    (T : ℕ → Finset ℕ) (hT_mono : ∀ sz₁ sz₂, sz₁ ≤ sz₂ → T sz₁ ⊆ T sz₂)
    (hno_tb : ∀ t ∈ T limit, ∀ b ∈ B, ¬ (ops.foldl LcwState.step s₀).adj t b)
    (hcard : ∀ pfx' sfx', takeUntilSize limit s₀ ops = pfx' ++ sfx' →
      let s := pfx'.foldl LcwState.step s₀
      ((activeLabels s B).filter fun c ↦
        ¬ ∃ t ∈ T s.size, t < s.size ∧ s.label t = some c).card ≤ k - 1) :
    HasSinkLcw (inducedStateGraph (ops.foldl LcwState.step s₀)
      (LcwState.isWellFormed_foldl hs₀ ops) B) k := by
  classical
  let s_final := ops.foldl LcwState.step s₀
  have hs_fin : s_final.IsWellFormed := LcwState.isWellFormed_foldl hs₀ ops
  let pfx := takeUntilSize limit s₀ ops
  let sfx := dropUntilSize limit s₀ ops
  let st := pfx.foldl LcwState.step s₀
  have hst_sz : st.size = limit := size_foldl_takeUntilSize limit s₀ ops hsz₀ hfin_sz
  have hst_wf : st.IsWellFormed := LcwState.isWellFormed_foldl hs₀ pfx
  have hst_lbl : ∀ u < st.size, (st.label u).isSome := label_isSome_foldl_lt hs₀_lbl pfx
  have hsfx : sfx.foldl LcwState.step st = s_final := by
    dsimp only [s_final, st, pfx, sfx]
    rw [← List.foldl_append, takeUntilSize_append_dropUntilSize]
  have inv₀ : SinkSimInv s₀ T B s₀ (sinkState k) id (fun _ ↦ 0) :=
    ⟨hs₀, hs₀_lbl, isWellFormed_sinkState k, le_rfl, le_rfl, sinkState_label_zero k,
      fun _ ↦ ⟨id, id⟩,
      fun b hb hblt ↦ absurd hblt (not_lt.mpr (hB b hb).1),
      fun b₁ hb₁ _ _ h1 ↦ absurd h1 (not_lt.mpr (hB b₁ hb₁).1),
      fun _ hv1 hv2 ↦ by simp at hv2; omega,
      fun b hb hblt ↦ absurd hblt (not_lt.mpr (hB b hb).1),
      fun c hc ↦ by
        obtain ⟨b, hb, hblt, _⟩ := mem_activeLabels.mp (mem_untaintedActive.mp hc).1
        exact absurd hblt (not_lt.mpr (hB b hb).1),
      fun c₁ hc₁ ↦ by
        obtain ⟨b, hb, hblt, _⟩ := mem_activeLabels.mp (mem_untaintedActive.mp hc₁).1
        exact absurd hblt (not_lt.mpr (hB b hb).1),
      fun b₁ hb₁ _ _ h1 ↦ absurd h1 (not_lt.mpr (hB b₁ hb₁).1)⟩
  have hcard' : ∀ pfx' sfx', pfx = pfx' ++ sfx' →
      (untaintedActive (pfx'.foldl LcwState.step s₀) B T).card ≤ k - 1 := by
    intro pfx' sfx' h
    simpa [untaintedActive, taintedLabels] using hcard pfx' sfx' h
  obtain ⟨simOps, φ, g, inv_st, _⟩ :=
    sinkSim_foldl limit T B ops hT_mono hno_tb pfx sfx
      (by dsimp only [pfx, sfx]; rw [takeUntilSize_append_dropUntilSize])
      (by rw [hst_sz]) hcard' inv₀
  let st_sim := simOps.foldl LcwState.step (sinkState k)
  let B_sim : Finset ℕ := (Finset.range st_sim.size).erase 0
  let R : ℕ → ℕ → Prop := fun x y ↦
    ∀ b₁ ∈ B, ∀ b₂ ∈ B, φ b₁ = x → φ b₂ = y → s_final.adj b₁ b₂
  have hRsym : ∀ x y, R x y → R y x := fun x y hxy b₂ hb₂ b₁ hb₁ h2 h1 ↦
    hs_fin.1.symm _ _ (hxy b₁ hb₁ b₂ hb₂ h1 h2)
  have hst_sim_R : ∀ x ∈ B_sim, ∀ y ∈ B_sim, st_sim.adj x y → R x y := by
    intro x _ y _ hadj b₁ hb₁ b₂ hb₂ h1 h2
    have h1lt : b₁ < st.size := hst_sz ▸ (hB b₁ hb₁).2
    have h2lt : b₂ < st.size := hst_sz ▸ (hB b₂ hb₂).2
    rw [← h1, ← h2] at hadj
    have hst_adj : st.adj b₁ b₂ := (inv_st.adj_iff b₁ hb₁ b₂ hb₂ h1lt h2lt).mp hadj
    rw [← hsfx]
    exact adj_of_foldl st sfx hst_adj
  let tailOps := completeJoins R B_sim st_sim {0}
  let allOps := simOps ++ tailOps
  let fin_sim := allOps.foldl LcwState.step (sinkState k)
  have hfin_sim_eq : fin_sim = tailOps.foldl LcwState.step st_sim := List.foldl_append
  obtain ⟨hForb0, hJoins⟩ := completeJoins_spec R hRsym B_sim st_sim {0} hst_sim_R
  have htail_sz : fin_sim.size = st_sim.size := by
    rw [hfin_sim_eq]
    refine le_antisymm ?_ (size_le_foldl st_sim tailOps)
    have h2 : ∀ (L : List (LcwOp k)) (s : LcwState k),
        (∀ op ∈ L, ∃ a b hne, op = LcwOp.join a b hne) →
        (L.foldl LcwState.step s).size ≤ s.size := by
      intro L; induction L with
      | nil => intro _ _; exact le_rfl
      | cons op rest ih =>
          intro s hL; obtain ⟨a, b, hne, rfl⟩ := hL op List.mem_cons_self
          exact ih _ (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))
    exact h2 tailOps st_sim (fun _ hop ↦ completeJoins_is_join _ _ _ _ hop)
  have hfin_0 : ∀ v, ¬ fin_sim.adj 0 v ∧ ¬ fin_sim.adj v 0 := by
    intro v
    have h0 := hForb0 0 ⟨0, Finset.mem_singleton_self 0, inv_st.lbl_sim_0⟩ v
    rw [hfin_sim_eq, h0.1, h0.2]
    exact inv_st.no_adj_0 v
  let invMap : (i : Fin fin_sim.size) → 1 ≤ i.1 → ↥B := fun i hi1 ↦
    have hi_st : i.1 < st_sim.size := htail_sz ▸ i.2
    have hex : ∃ b ∈ B, b < st.size ∧ φ b = i.1 := inv_st.sim_surj i.1 hi1 hi_st
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  have hinvMap_spec : ∀ (i : Fin fin_sim.size) (hi1 : 1 ≤ i.1),
      (invMap i hi1).1 < st.size ∧ φ (invMap i hi1).1 = i.1 := fun i hi1 ↦ by
    have hi_st : i.1 < st_sim.size := htail_sz ▸ i.2
    have hex : ∃ b ∈ B, b < st.size ∧ φ b = i.1 := inv_st.sim_surj i.1 hi1 hi_st
    exact (Classical.choose_spec hex).2
  have hsim_pos_fin : ∀ b ∈ B, 1 ≤ φ b ∧ φ b < fin_sim.size := fun b hb ↦ by
    rw [htail_sz]
    exact inv_st.sim_pos b hb (hst_sz ▸ (hB b hb).2)
  let eqV : Fin fin_sim.size ≃ Unit ⊕ ↥B :=
    { toFun := fun i ↦ if hi0 : i.1 = 0 then .inl () else .inr (invMap i (by omega))
      invFun := Sum.elim
        (fun _ ↦ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (htail_sz ▸ inv_st.sz_sim_pos)⟩)
        (fun b ↦ ⟨φ b.1, (hsim_pos_fin b.1 b.2).2⟩)
      left_inv := fun i ↦ by
        dsimp only
        split_ifs with hi0
        · exact Fin.ext hi0.symm
        · exact Fin.ext (hinvMap_spec i (by omega)).2
      right_inv := fun x ↦ by
        rcases x with ⟨⟩ | b
        · simp
        · have hb1 : (φ b.1) ≠ 0 := by have := (hsim_pos_fin b.1 b.2).1; omega
          dsimp only
          split_ifs with h0
          · exact (hb1 h0).elim
          · congr 1
            let idx : Fin fin_sim.size := ⟨φ b.1, (hsim_pos_fin b.1 b.2).2⟩
            have hidx_pos : 1 ≤ idx.1 := (hsim_pos_fin b.1 b.2).1
            have hspec := hinvMap_spec idx hidx_pos
            exact Subtype.ext (inv_st.sim_inj _ (invMap idx hidx_pos).2 b.1 b.2
              hspec.1 (hst_sz ▸ (hB b.1 b.2).2) hspec.2) }
  have heq0 : eqV ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (size_le_foldl (sinkState k) allOps)⟩ =
      .inl () := by
    simp [eqV]
  let gIso : lcwFromSinkGraph allOps ≃g
      ((⊥ : SimpleGraph Unit) ⊕g inducedStateGraph s_final hs_fin B) :=
    { toEquiv := eqV
      map_rel_iff' := fun {i j} ↦ by
        change (((⊥ : SimpleGraph Unit) ⊕g inducedStateGraph s_final hs_fin B).Adj
          (eqV i) (eqV j)) ↔ fin_sim.adj i.1 j.1
        dsimp only [eqV, Equiv.coe_fn_mk]
        split_ifs with hi0 hj0 hj0
        · rw [hi0, hj0]; simp [(hfin_0 0).1]
        · simp [(hfin_0 j.1).1, hi0]
        · simp [(hfin_0 i.1).2, hj0]
        · simp only [sum_adj_inr, inducedStateGraph_adj]
          let u := invMap i (by omega)
          let v := invMap j (by omega)
          have hu_lt : u.1 < st.size := (hinvMap_spec i (by omega)).1
          have hv_lt : v.1 < st.size := (hinvMap_spec j (by omega)).1
          have hφu : φ u.1 = i.1 := (hinvMap_spec i (by omega)).2
          have hφv : φ v.1 = j.1 := (hinvMap_spec j (by omega)).2
          have hφu_mem : φ u.1 ∈ B_sim := by
            have hp := inv_st.sim_pos u.1 u.2 hu_lt
            exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hp.2⟩
          have hφv_mem : φ v.1 ∈ B_sim := by
            have hp := inv_st.sim_pos v.1 v.2 hv_lt
            exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hp.2⟩
          change s_final.adj u.1 v.1 ↔ fin_sim.adj i.1 j.1
          rw [hfin_sim_eq, ← hφu, ← hφv, hJoins (φ u.1) hφu_mem (φ v.1) hφv_mem]
          constructor
          · intro hadj
            by_cases hst_adj : st.adj u.1 v.1
            · exact Or.inl ((inv_st.adj_iff u.1 u.2 v.1 v.2 hu_lt hv_lt).mpr hst_adj)
            · right
              obtain ⟨cu, hcu⟩ := Option.isSome_iff_exists.mp (hst_lbl u.1 hu_lt)
              obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp (hst_lbl v.1 hv_lt)
              have hcuA : cu ∈ activeLabels st B := mem_activeLabels.mpr ⟨u.1, u.2, hu_lt, hcu⟩
              have hcvA : cv ∈ activeLabels st B := mem_activeLabels.mpr ⟨v.1, v.2, hv_lt, hcv⟩
              have hadj_sfx : (sfx.foldl LcwState.step st).adj u.1 v.1 := by rwa [hsfx]
              have hsfx_symm : (sfx.foldl LcwState.step st).adj v.1 u.1 :=
                (LcwState.isWellFormed_foldl hst_wf sfx).1.symm _ _ hadj_sfx
              have hst_adj' : ¬ st.adj v.1 u.1 := fun h ↦ hst_adj (hst_wf.1.symm _ _ h)
              have hcut : cu ∉ taintedLabels st T := by
                intro ht
                obtain ⟨t, htT, htlt, htl⟩ := mem_taintedLabels.mp ht
                have ht_lim : t ∈ T limit := hst_sz ▸ htT
                have htv : s_final.adj t v.1 := by
                  rw [← hsfx]
                  by_cases hst_tv : st.adj t v.1
                  · exact adj_of_foldl st sfx hst_tv
                  · exact adj_foldl_of_same_labels hst_wf sfx hst_adj hadj_sfx hcu htl hcv hcv
                exact hno_tb t ht_lim v.1 v.2 htv
              have hcvt : cv ∉ taintedLabels st T := by
                intro ht
                obtain ⟨t, htT, htlt, htl⟩ := mem_taintedLabels.mp ht
                have ht_lim : t ∈ T limit := hst_sz ▸ htT
                have htu : s_final.adj t u.1 := by
                  rw [← hsfx]
                  by_cases hst_tu : st.adj t u.1
                  · exact adj_of_foldl st sfx hst_tu
                  · exact adj_foldl_of_same_labels hst_wf sfx hst_adj' hsfx_symm hcv htl hcu hcu
                exact hno_tb t ht_lim u.1 u.2 htu
              have hcuU : cu ∈ untaintedActive st B T := mem_untaintedActive.mpr ⟨hcuA, hcut⟩
              have hcvU : cv ∈ untaintedActive st B T := mem_untaintedActive.mpr ⟨hcvA, hcvt⟩
              have hc_ne : cu ≠ cv := fun heq ↦
                label_ne_of_foldl_adj hst_wf sfx hst_adj hadj_sfx hcu (heq ▸ hcv)
              have hgc_ne : g cu ≠ g cv := fun h ↦ hc_ne (inv_st.g_inj cu hcuU cv hcvU h)
              have hgu_ne0 : g cu ≠ 0 := inv_st.g_ne0 cu hcuU
              have hgv_ne0 : g cv ≠ 0 := inv_st.g_ne0 cv hcvU
              have hsim_u : st_sim.label (φ u.1) = some (g cu) := by
                change (simOps.foldl LcwState.step (sinkState k)).label (φ u.1) = some (g cu)
                rw [inv_st.lbl_map u.1 u.2 hu_lt cu hcu,
                  ite_eq_right_iff.mpr (fun h ↦ (hcut h).elim)]
              have hsim_v : st_sim.label (φ v.1) = some (g cv) := by
                change (simOps.foldl LcwState.step (sinkState k)).label (φ v.1) = some (g cv)
                rw [inv_st.lbl_map v.1 v.2 hv_lt cv hcv,
                  ite_eq_right_iff.mpr (fun h ↦ (hcvt h).elim)]
              refine ⟨g cu, g cv, hgc_ne,
                Finset.notMem_singleton.mpr hgu_ne0, Finset.notMem_singleton.mpr hgv_ne0,
                hsim_u, hsim_v, ?_⟩
              intro x' hx' y' hy' hx'l hy'l b₁' hb₁' b₂' hb₂' hφ1 hφ2
              have hb₁'_lt : b₁' < st.size := hst_sz ▸ (hB b₁' hb₁').2
              have hb₂'_lt : b₂' < st.size := hst_sz ▸ (hB b₂' hb₂').2
              obtain ⟨c₁', hc₁'⟩ := Option.isSome_iff_exists.mp (hst_lbl b₁' hb₁'_lt)
              obtain ⟨c₂', hc₂'⟩ := Option.isSome_iff_exists.mp (hst_lbl b₂' hb₂'_lt)
              have hsim1 : st_sim.label (φ b₁') =
                  some (if c₁' ∈ taintedLabels st T then 0 else g c₁') :=
                inv_st.lbl_map b₁' hb₁' hb₁'_lt c₁' hc₁'
              have hsim2 : st_sim.label (φ b₂') =
                  some (if c₂' ∈ taintedLabels st T then 0 else g c₂') :=
                inv_st.lbl_map b₂' hb₂' hb₂'_lt c₂' hc₂'
              rw [hφ1, hx'l, Option.some.injEq] at hsim1
              rw [hφ2, hy'l, Option.some.injEq] at hsim2
              have hc1't : c₁' ∉ taintedLabels st T := by
                split_ifs at hsim1 with ht
                · exact (hgu_ne0 hsim1).elim
                · exact ht
              have hc2't : c₂' ∉ taintedLabels st T := by
                split_ifs at hsim2 with ht
                · exact (hgv_ne0 hsim2).elim
                · exact ht
              rw [ite_eq_right_iff.mpr (fun h ↦ (hc1't h).elim)] at hsim1
              rw [ite_eq_right_iff.mpr (fun h ↦ (hc2't h).elim)] at hsim2
              have hc₁'U : c₁' ∈ untaintedActive st B T :=
                mem_untaintedActive.mpr ⟨mem_activeLabels.mpr ⟨b₁', hb₁', hb₁'_lt, hc₁'⟩, hc1't⟩
              have hc₂'U : c₂' ∈ untaintedActive st B T :=
                mem_untaintedActive.mpr ⟨mem_activeLabels.mpr ⟨b₂', hb₂', hb₂'_lt, hc₂'⟩, hc2't⟩
              have eq1 : c₁' = cu := inv_st.g_inj c₁' hc₁'U cu hcuU hsim1.symm
              have eq2 : c₂' = cv := inv_st.g_inj c₂' hc₂'U cv hcvU hsim2.symm
              rw [← hsfx]
              exact adj_foldl_of_same_labels hst_wf sfx hst_adj hadj_sfx hcu
                (eq1 ▸ hc₁') hcv (eq2 ▸ hc₂')
          · rintro (hadj | ⟨a, b, _, _, _, hxa, hyb, hR⟩)
            · rw [← hsfx]
              exact adj_of_foldl st sfx ((inv_st.adj_iff u.1 u.2 v.1 v.2 hu_lt hv_lt).mp hadj)
            · exact hR (φ u.1) hφu_mem (φ v.1) hφv_mem hxa hyb u.1 u.2 v.1 v.2 rfl rfl }
  exact ⟨allOps, gIso, heq0⟩

end Papers.arxiv_2602_22089
