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

public import Papers.arxiv_2602_22089.SinkCliqueWidth

/-!
# Prefix Simulation Bounds for Linear Clique-Width

This module establishes the prefix simulation reductions used in Section 2 of
Robert Brignall, Michal Opler, and Vincent Vatter, *Linear clique-width and modular decomposition*
(`arXiv:2602.22089v1`):

1. **Induced state graphs (`inducedStateGraph`)**:
   - `inducedStateGraph s hs B`: the simple graph on `↥B` induced by a well-formed evaluation
     state `s : LcwState m`.
2. **No-sink prefix simulation (`hasLinearCliqueWidth_of_prefix_avoiding`)**:
   - If a vertex subset `B` introduced within `[s₀.size, limit)` uses at most `k` active labels at
     every point of `takeUntilSize limit s₀ ops`, then `inducedStateGraph s_final hs B` has
     `HasLinearCliqueWidth` at most `k`.

## Main declarations

* `Papers.arxiv_2602_22089.inducedStateGraph`
* `Papers.arxiv_2602_22089.hasLinearCliqueWidth_of_prefix_avoiding`

## Source correspondence

* `lcw-mod-decomp.tex` (`arXiv:2602.22089v1`):
  Section 2, unboundedness of linear clique-width on quasi-threshold graphs.

## Formalization Notes

None.
-/

@[expose] public section

open Function SimpleGraph

namespace Papers.arxiv_2602_22089

/-! ### Induced subgraphs of an evaluation state -/

/-- Simple graph on `↥B` induced by a well-formed evaluation state `s : LcwState m`. -/
def inducedStateGraph {m : ℕ} (s : LcwState m) (hs : s.IsWellFormed) (B : Finset ℕ) :
    SimpleGraph ↥B where
  Adj u v := s.adj u.1 v.1
  symm := ⟨fun u v h ↦ hs.1.symm u.1 v.1 h⟩
  loopless := ⟨fun u h ↦ hs.2.1.irrefl u.1 h⟩

@[simp] theorem inducedStateGraph_adj {m : ℕ} (s : LcwState m) (hs : s.IsWellFormed)
    (B : Finset ℕ) (u v : ↥B) :
    (inducedStateGraph s hs B).Adj u v ↔ s.adj u.1 v.1 := Iff.rfl

theorem label_isSome_step {m : ℕ} {s : LcwState m}
    (hs_lbl : ∀ u < s.size, (s.label u).isSome) (op : LcwOp m) :
    ∀ u < (s.step op).size, ((s.step op).label u).isSome := by
  intro u hu
  cases op with
  | intro l =>
      simp only [LcwState.step_intro, Function.update_apply] at hu ⊢
      rcases eq_or_ne u s.size with rfl | hne
      · simp
      · simp [hne, hs_lbl u (by omega)]
  | join => exact hs_lbl u hu
  | relabel a b =>
      simp only [LcwState.step_relabel] at hu ⊢
      split_ifs <;> simp [hs_lbl u hu]

theorem label_isSome_foldl_lt {m : ℕ} {s : LcwState m}
    (hs_lbl : ∀ u < s.size, (s.label u).isSome) (ops : List (LcwOp m)) :
    ∀ u < (ops.foldl LcwState.step s).size, ((ops.foldl LcwState.step s).label u).isSome := by
  induction ops generalizing s with
  | nil => exact hs_lbl
  | cons op ops ih => exact ih (label_isSome_step hs_lbl op)

private theorem prefix_split_of_cons {m : ℕ} {op : LcwOp m} {rest pfx' sfx' : List (LcwOp m)}
    (h : rest = pfx' ++ sfx') : op :: rest = (op :: pfx') ++ sfx' := by
  simp [h]

private theorem activeLabels_step_join {m : ℕ} (s : LcwState m) (a b : Fin m) (hne : a ≠ b)
    (S : Finset ℕ) : activeLabels (s.step (.join a b hne)) S = activeLabels s S := by
  classical ext c; simp [mem_activeLabels]

private theorem activeLabels_step_relabel_of_notMem {m : ℕ} {s : LcwState m} {a b : Fin m}
    (hne : a ≠ b) {S : Finset ℕ} (ha : a ∉ activeLabels s S) :
    activeLabels (s.step (.relabel a b hne)) S = activeLabels s S := by
  classical
  ext c
  simp only [mem_activeLabels, LcwState.step_relabel] at ha ⊢
  constructor
  · rintro ⟨u, huS, hult, hlu⟩
    have hne_a : s.label u ≠ some a := fun h ↦ ha ⟨u, huS, hult, h⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_a)] at hlu
    exact ⟨u, huS, hult, hlu⟩
  · rintro ⟨u, huS, hult, hlu⟩
    have hne_a : s.label u ≠ some a := fun h ↦ ha ⟨u, huS, hult, h⟩
    exact ⟨u, huS, hult, by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_a)]; exact hlu⟩

private theorem activeLabels_step_relabel_of_mem {m : ℕ} {s : LcwState m} {a b : Fin m}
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

private theorem activeLabels_step_intro_notMem {m : ℕ} {s : LcwState m} (l : Fin m)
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

private theorem activeLabels_step_intro_mem {m : ℕ} {s : LcwState m} (l : Fin m)
    {S : Finset ℕ} (hsz : s.size ∈ S) :
    activeLabels (s.step (.intro l)) S = insert l (activeLabels s S) := by
  classical
  ext c
  simp only [mem_activeLabels, LcwState.step_intro, Function.update_apply, Finset.mem_insert]
  constructor
  · rintro ⟨u, huS, hult, hlu⟩
    split_ifs at hlu with husz
    · exact Or.inl (Option.some.inj hlu).symm
    · exact Or.inr ⟨u, huS, by omega, hlu⟩
  · rintro (rfl | ⟨u, huS, hult, hlu⟩)
    · exact ⟨s.size, hsz, by omega, by simp⟩
    · have husz : u ≠ s.size := by omega
      exact ⟨u, huS, by omega, by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h husz)]; exact hlu⟩

/-! ### Simulation 1: no-sink prefix avoidance -/

private structure NoSinkInv {m k : ℕ} (s₀ s : LcwState m) (B : Finset ℕ)
    (s_sim : LcwState k) (φ : ℕ → ℕ) (g : Fin m → Fin k) : Prop where
  wf : s.IsWellFormed
  lbl_some : ∀ u < s.size, (s.label u).isSome
  wf_sim : s_sim.IsWellFormed
  sz_ge : s₀.size ≤ s.size
  sim_lt : ∀ b ∈ B, b < s.size → φ b < s_sim.size
  sim_inj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ < s.size → b₂ < s.size → φ b₁ = φ b₂ → b₁ = b₂
  sim_surj : ∀ v < s_sim.size, ∃ b ∈ B, b < s.size ∧ φ b = v
  lbl_map : ∀ b ∈ B, b < s.size → ∀ c : Fin m,
    s.label b = some c → s_sim.label (φ b) = some (g c)
  g_inj : ∀ c₁ ∈ activeLabels s B, ∀ c₂ ∈ activeLabels s B, g c₁ = g c₂ → c₁ = c₂
  adj_iff : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ < s.size → b₂ < s.size →
    (s_sim.adj (φ b₁) (φ b₂) ↔ s.adj b₁ b₂)

private theorem noSink_step_sim {m k : ℕ} {s₀ s : LcwState m}
    (B : Finset ℕ) (op : LcwOp m) (hcard : (activeLabels (s.step op) B).card ≤ k)
    {s_sim : LcwState k} {φ : ℕ → ℕ} {g : Fin m → Fin k}
    (inv : NoSinkInv s₀ s B s_sim φ g) :
    ∃ (stepOps : List (LcwOp k)) (φ' : ℕ → ℕ) (g' : Fin m → Fin k),
      NoSinkInv s₀ (s.step op) B (stepOps.foldl LcwState.step s_sim) φ' g' ∧
      ∀ b ∈ B, b < s.size → φ' b = φ b := by
  classical
  have hsz_ge := inv.sz_ge
  cases op with
  | intro l =>
      by_cases hszB : s.size ∈ B
      · have hact' : activeLabels (s.step (.intro l)) B = insert l (activeLabels s B) :=
          activeLabels_step_intro_mem l hszB
        by_cases hl : l ∈ activeLabels s B
        · refine ⟨[.intro (g l)], Function.update φ s.size s_sim.size, g, ?_, ?_⟩
          · refine ⟨inv.wf.step _, label_isSome_step inv.lbl_some _,
              by simpa using inv.wf_sim.step (.intro (g l)), by simp; omega,
              ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro b hb hblt
              simp only [LcwState.step_intro, List.foldl_cons, List.foldl_nil,
                Function.update_apply] at hblt ⊢
              split_ifs with hbsz
              · omega
              · exact Nat.lt_succ_of_lt (inv.sim_lt b hb (by omega))
            · intro b₁ hb₁ b₂ hb₂ hb₁lt hb₂lt heq
              simp only [LcwState.step_intro, Function.update_apply] at hb₁lt hb₂lt heq
              split_ifs at heq with h1 h2 h2
              · exact h1.trans h2.symm
              · exact absurd heq (Nat.ne_of_gt (inv.sim_lt b₂ hb₂ (by omega)))
              · exact absurd heq (Nat.ne_of_lt (inv.sim_lt b₁ hb₁ (by omega)))
              · exact inv.sim_inj b₁ hb₁ b₂ hb₂ (by omega) (by omega) heq
            · intro v hv
              simp only [LcwState.step_intro, List.foldl_cons, List.foldl_nil] at hv
              rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvlt | rfl
              · obtain ⟨b, hb, hblt, rfl⟩ := inv.sim_surj v hvlt
                have hbsz : b ≠ s.size := by omega
                exact ⟨b, hb, by simp [LcwState.step_intro]; omega, by simp [hbsz]⟩
              · exact ⟨s.size, hszB, by simp [LcwState.step_intro], by simp⟩
            · intro b hb hblt c hlc
              simp only [LcwState.step_intro, List.foldl_cons, List.foldl_nil,
                Function.update_apply] at hblt hlc ⊢
              split_ifs at hlc with hbsz
              · cases hlc
                simp [hbsz]
              · have hφne : φ b ≠ s_sim.size := Nat.ne_of_lt (inv.sim_lt b hb (by omega))
                simp only [hbsz, ↓reduceIte, hφne]
                exact inv.lbl_map b hb (by omega) c hlc
            · intro c₁ hc₁ c₂ hc₂ heq
              rw [hact', Finset.insert_eq_of_mem hl] at hc₁ hc₂
              exact inv.g_inj c₁ hc₁ c₂ hc₂ heq
            · intro b₁ hb₁ b₂ hb₂ hb₁lt hb₂lt
              simp only [LcwState.step_intro, List.foldl_cons, List.foldl_nil,
                Function.update_apply] at hb₁lt hb₂lt ⊢
              split_ifs with h1 h2 h2
              · subst h1; subst h2
                exact ⟨fun h ↦ (inv.wf_sim.2.1.irrefl s_sim.size h).elim,
                  fun h ↦ (inv.wf.2.1.irrefl s.size h).elim⟩
              · subst h1
                have hno : ¬ s_sim.adj s_sim.size (φ b₂) := fun h ↦
                  Nat.lt_irrefl _ (inv.wf_sim.2.2.2 _ _ h).1
                have hno' : ¬ s.adj s.size b₂ := fun h ↦
                  Nat.lt_irrefl _ (inv.wf.2.2.2 _ _ h).1
                exact ⟨fun h ↦ (hno h).elim, fun h ↦ (hno' h).elim⟩
              · subst h2
                have hno : ¬ s_sim.adj (φ b₁) s_sim.size := fun h ↦
                  Nat.lt_irrefl _ (inv.wf_sim.2.2.2 _ _ h).2
                have hno' : ¬ s.adj b₁ s.size := fun h ↦
                  Nat.lt_irrefl _ (inv.wf.2.2.2 _ _ h).2
                exact ⟨fun h ↦ (hno h).elim, fun h ↦ (hno' h).elim⟩
              · exact inv.adj_iff b₁ hb₁ b₂ hb₂ (by omega) (by omega)
          · intro b hb hblt; simp [show b ≠ s.size by omega]
        · have hlt_k : (activeLabels s B).card < k := by
            rw [hact', Finset.card_insert_of_notMem hl] at hcard; omega
          have himg_lt : ((activeLabels s B).image g).card < Fintype.card (Fin k) := by
            rw [Fintype.card_fin]
            exact lt_of_le_of_lt Finset.card_image_le hlt_k
          obtain ⟨d, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
          have hd_fresh : ∀ c ∈ activeLabels s B, g c ≠ d := fun c hc heq ↦
            hd.2 (Finset.mem_image.mpr ⟨c, hc, heq⟩)
          let g' := Function.update g l d
          refine ⟨[.intro d], Function.update φ s.size s_sim.size, g', ?_, ?_⟩
          · refine ⟨inv.wf.step _, label_isSome_step inv.lbl_some _,
              by simpa using inv.wf_sim.step (.intro d), by simp; omega,
              ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro b hb hblt
              simp only [LcwState.step_intro, List.foldl_cons, List.foldl_nil,
                Function.update_apply] at hblt ⊢
              split_ifs with hbsz
              · omega
              · exact Nat.lt_succ_of_lt (inv.sim_lt b hb (by omega))
            · intro b₁ hb₁ b₂ hb₂ hb₁lt hb₂lt heq
              simp only [LcwState.step_intro, Function.update_apply] at hb₁lt hb₂lt heq
              split_ifs at heq with h1 h2 h2
              · exact h1.trans h2.symm
              · exact absurd heq (Nat.ne_of_gt (inv.sim_lt b₂ hb₂ (by omega)))
              · exact absurd heq (Nat.ne_of_lt (inv.sim_lt b₁ hb₁ (by omega)))
              · exact inv.sim_inj b₁ hb₁ b₂ hb₂ (by omega) (by omega) heq
            · intro v hv
              simp only [LcwState.step_intro, List.foldl_cons, List.foldl_nil] at hv
              rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvlt | rfl
              · obtain ⟨b, hb, hblt, rfl⟩ := inv.sim_surj v hvlt
                have hbsz : b ≠ s.size := by omega
                exact ⟨b, hb, by simp [LcwState.step_intro]; omega, by simp [hbsz]⟩
              · exact ⟨s.size, hszB, by simp [LcwState.step_intro], by simp⟩
            · intro b hb hblt c hlc
              simp only [LcwState.step_intro, List.foldl_cons, List.foldl_nil,
                Function.update_apply] at hblt hlc ⊢
              split_ifs at hlc with hbsz
              · cases hlc
                simp [hbsz, g']
              · have hφne : φ b ≠ s_sim.size := Nat.ne_of_lt (inv.sim_lt b hb (by omega))
                have hcA : c ∈ activeLabels s B := mem_activeLabels.mpr ⟨b, hb, by omega, hlc⟩
                have hcl : c ≠ l := fun h ↦ hl (h ▸ hcA)
                simp only [hbsz, ↓reduceIte, hφne, g', Function.update_of_ne hcl]
                exact inv.lbl_map b hb (by omega) c hlc
            · intro c₁ hc₁ c₂ hc₂ heq
              rw [hact', Finset.mem_insert] at hc₁ hc₂
              rcases hc₁ with hc1eq | hc₁ <;> rcases hc₂ with hc2eq | hc₂
              · exact hc1eq.trans hc2eq.symm
              · have hc₂l : c₂ ≠ l := fun h ↦ hl (h ▸ hc₂)
                simp only [g', hc1eq, Function.update_self, Function.update_of_ne hc₂l] at heq
                exact absurd heq.symm (hd_fresh c₂ hc₂)
              · have hc₁l : c₁ ≠ l := fun h ↦ hl (h ▸ hc₁)
                simp only [g', hc2eq, Function.update_self, Function.update_of_ne hc₁l] at heq
                exact absurd heq (hd_fresh c₁ hc₁)
              · have hc₁l : c₁ ≠ l := fun h ↦ hl (h ▸ hc₁)
                have hc₂l : c₂ ≠ l := fun h ↦ hl (h ▸ hc₂)
                simp only [g', Function.update_of_ne hc₁l, Function.update_of_ne hc₂l] at heq
                exact inv.g_inj c₁ hc₁ c₂ hc₂ heq
            · intro b₁ hb₁ b₂ hb₂ hb₁lt hb₂lt
              simp only [LcwState.step_intro, List.foldl_cons, List.foldl_nil,
                Function.update_apply] at hb₁lt hb₂lt ⊢
              split_ifs with h1 h2 h2
              · subst h1; subst h2
                exact ⟨fun h ↦ (inv.wf_sim.2.1.irrefl s_sim.size h).elim,
                  fun h ↦ (inv.wf.2.1.irrefl s.size h).elim⟩
              · subst h1
                have hno : ¬ s_sim.adj s_sim.size (φ b₂) := fun h ↦
                  Nat.lt_irrefl _ (inv.wf_sim.2.2.2 _ _ h).1
                have hno' : ¬ s.adj s.size b₂ := fun h ↦
                  Nat.lt_irrefl _ (inv.wf.2.2.2 _ _ h).1
                exact ⟨fun h ↦ (hno h).elim, fun h ↦ (hno' h).elim⟩
              · subst h2
                have hno : ¬ s_sim.adj (φ b₁) s_sim.size := fun h ↦
                  Nat.lt_irrefl _ (inv.wf_sim.2.2.2 _ _ h).2
                have hno' : ¬ s.adj b₁ s.size := fun h ↦
                  Nat.lt_irrefl _ (inv.wf.2.2.2 _ _ h).2
                exact ⟨fun h ↦ (hno h).elim, fun h ↦ (hno' h).elim⟩
              · exact inv.adj_iff b₁ hb₁ b₂ hb₂ (by omega) (by omega)
          · intro b hb hblt; simp [show b ≠ s.size by omega]
      · refine ⟨[], φ, g, ?_, fun _ _ _ ↦ rfl⟩
        have hlt_iff : ∀ b ∈ B, b < (s.step (.intro l)).size ↔ b < s.size := fun b hb ↦ by
          simp only [LcwState.step_intro]
          have hne : b ≠ s.size := fun h ↦ hszB (h ▸ hb)
          omega
        refine ⟨inv.wf.step _, label_isSome_step inv.lbl_some _, inv.wf_sim, by simp; omega,
          fun b hb hblt ↦ inv.sim_lt b hb ((hlt_iff b hb).mp hblt),
          fun b₁ hb₁ b₂ hb₂ h1 h2 ↦
            inv.sim_inj b₁ hb₁ b₂ hb₂ ((hlt_iff b₁ hb₁).mp h1) ((hlt_iff b₂ hb₂).mp h2),
          fun v hv ↦ let ⟨b, hb, hblt, hbv⟩ := inv.sim_surj v hv
            ⟨b, hb, (hlt_iff b hb).mpr hblt, hbv⟩,
          ?_, ?_, ?_⟩
        · intro b hb hblt c hlc
          have hblt' : b < s.size := (hlt_iff b hb).mp hblt
          have hne : b ≠ s.size := by omega
          simp only [LcwState.step_intro, Function.update_of_ne hne] at hlc
          exact inv.lbl_map b hb hblt' c hlc
        · rw [activeLabels_step_intro_notMem l hszB]; exact inv.g_inj
        · intro b₁ hb₁ b₂ hb₂ h1 h2
          exact inv.adj_iff b₁ hb₁ b₂ hb₂ ((hlt_iff b₁ hb₁).mp h1) ((hlt_iff b₂ hb₂).mp h2)
  | join a b hne =>
      by_cases hab : a ∈ activeLabels s B ∧ b ∈ activeLabels s B
      · have hgab : g a ≠ g b := fun h ↦ hne (inv.g_inj a hab.1 b hab.2 h)
        refine ⟨[.join (g a) (g b) hgab], φ, g, ?_, fun _ _ _ ↦ rfl⟩
        refine ⟨inv.wf.step _, label_isSome_step inv.lbl_some _,
          by simpa using inv.wf_sim.step (.join (g a) (g b) hgab), inv.sz_ge,
          inv.sim_lt, inv.sim_inj, inv.sim_surj, inv.lbl_map, ?_, ?_⟩
        · rw [activeLabels_step_join]; exact inv.g_inj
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
            · exact Or.inr (Or.inl ⟨inv.g_inj c₁ hc₁A a hab.1 h1a, inv.g_inj c₂ hc₂A b hab.2 h2b⟩)
            · exact Or.inr (Or.inr ⟨inv.g_inj c₁ hc₁A b hab.2 h1b, inv.g_inj c₂ hc₂A a hab.1 h2a⟩)
          · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · refine ⟨[], φ, g, ?_, fun _ _ _ ↦ rfl⟩
        refine ⟨inv.wf.step _, label_isSome_step inv.lbl_some _, inv.wf_sim, inv.sz_ge,
          inv.sim_lt, inv.sim_inj, inv.sim_surj, inv.lbl_map, ?_, ?_⟩
        · rw [activeLabels_step_join]; exact inv.g_inj
        · intro b₁ hb₁ b₂ hb₂ h1 h2
          simp only [List.foldl_nil, LcwState.step_join, inv.adj_iff b₁ hb₁ b₂ hb₂ h1 h2]
          refine ⟨fun h ↦ Or.inl h, ?_⟩
          rintro (h | ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩)
          · exact h
          · exact (hab ⟨mem_activeLabels.mpr ⟨b₁, hb₁, h1, hl1⟩,
              mem_activeLabels.mpr ⟨b₂, hb₂, h2, hl2⟩⟩).elim
          · exact (hab ⟨mem_activeLabels.mpr ⟨b₂, hb₂, h2, hl2⟩,
              mem_activeLabels.mpr ⟨b₁, hb₁, h1, hl1⟩⟩).elim
  | relabel a b hne =>
      by_cases ha : a ∈ activeLabels s B
      · by_cases hb : b ∈ activeLabels s B
        · have hgab : g a ≠ g b := fun h ↦ hne (inv.g_inj a ha b hb h)
          refine ⟨[.relabel (g a) (g b) hgab], φ, g, ?_, fun _ _ _ ↦ rfl⟩
          refine ⟨inv.wf.step _, label_isSome_step inv.lbl_some _,
            by simpa using inv.wf_sim.step (.relabel (g a) (g b) hgab), inv.sz_ge,
            inv.sim_lt, inv.sim_inj, inv.sim_surj, ?_, ?_, inv.adj_iff⟩
          · intro u hu hult c hlc
            simp only [List.foldl_cons, List.foldl_nil, LcwState.step_relabel] at hlc ⊢
            obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (inv.lbl_some u hult)
            have hc₀A : c₀ ∈ activeLabels s B := mem_activeLabels.mpr ⟨u, hu, hult, hc₀⟩
            have hsim₀ := inv.lbl_map u hu hult c₀ hc₀
            rw [hc₀] at hlc
            rw [hsim₀]
            by_cases hc₀a : c₀ = a
            · subst hc₀a; simp only [↓reduceIte, Option.some.injEq] at hlc; subst hlc; simp
            · have hgc₀ : g c₀ ≠ g a := fun h ↦ hc₀a (inv.g_inj c₀ hc₀A a ha h)
              simp only [Option.some.injEq] at hlc
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc₀a)] at hlc
              cases hlc; simp [hgc₀]
          · rw [activeLabels_step_relabel_of_mem hne ha]
            intro c₁ hc₁ c₂ hc₂ heq
            simp only [Finset.mem_insert, Finset.mem_erase] at hc₁ hc₂
            have h1 : c₁ ∈ activeLabels s B := by
              rcases hc₁ with rfl | ⟨_, h⟩ <;> assumption
            have h2 : c₂ ∈ activeLabels s B := by
              rcases hc₂ with rfl | ⟨_, h⟩ <;> assumption
            exact inv.g_inj c₁ h1 c₂ h2 heq
        · let g' := Function.update g b (g a)
          refine ⟨[], φ, g', ?_, fun _ _ _ ↦ rfl⟩
          refine ⟨inv.wf.step _, label_isSome_step inv.lbl_some _, inv.wf_sim, inv.sz_ge,
            inv.sim_lt, inv.sim_inj, inv.sim_surj, ?_, ?_, inv.adj_iff⟩
          · intro u hu hult c hlc
            simp only [List.foldl_nil, LcwState.step_relabel] at hlc ⊢
            obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (inv.lbl_some u hult)
            have hc₀A : c₀ ∈ activeLabels s B := mem_activeLabels.mpr ⟨u, hu, hult, hc₀⟩
            have hsim₀ := inv.lbl_map u hu hult c₀ hc₀
            rw [hc₀] at hlc
            by_cases hc₀a : c₀ = a
            · subst hc₀a; simp only [↓reduceIte, Option.some.injEq] at hlc
              subst hlc; simp [g', hsim₀]
            · simp only [Option.some.injEq] at hlc
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc₀a)] at hlc
              cases hlc
              have hcb : c ≠ b := fun h ↦ hb (h ▸ hc₀A)
              simp [g', Function.update_of_ne hcb, hsim₀]
          · rw [activeLabels_step_relabel_of_mem hne ha]
            intro c₁ hc₁ c₂ hc₂ heq
            simp only [Finset.mem_insert, Finset.mem_erase] at hc₁ hc₂
            rcases hc₁ with hc1eq | ⟨hc₁a, hc₁A⟩ <;> rcases hc₂ with hc2eq | ⟨hc₂a, hc₂A⟩
            · exact hc1eq.trans hc2eq.symm
            · have hc₂b : c₂ ≠ b := fun h ↦ hb (h ▸ hc₂A)
              simp only [g', hc1eq, Function.update_self, Function.update_of_ne hc₂b] at heq
              exact absurd (inv.g_inj a ha c₂ hc₂A heq) (Ne.symm hc₂a)
            · have hc₁b : c₁ ≠ b := fun h ↦ hb (h ▸ hc₁A)
              simp only [g', hc2eq, Function.update_self, Function.update_of_ne hc₁b] at heq
              exact absurd (inv.g_inj c₁ hc₁A a ha heq) hc₁a
            · have hc₁b : c₁ ≠ b := fun h ↦ hb (h ▸ hc₁A)
              have hc₂b : c₂ ≠ b := fun h ↦ hb (h ▸ hc₂A)
              simp only [g', Function.update_of_ne hc₁b, Function.update_of_ne hc₂b] at heq
              exact inv.g_inj c₁ hc₁A c₂ hc₂A heq
      · refine ⟨[], φ, g, ?_, fun _ _ _ ↦ rfl⟩
        refine ⟨inv.wf.step _, label_isSome_step inv.lbl_some _, inv.wf_sim, inv.sz_ge,
          inv.sim_lt, inv.sim_inj, inv.sim_surj, ?_, ?_, inv.adj_iff⟩
        · intro u hu hult c hlc
          simp only [List.foldl_nil, LcwState.step_relabel] at hlc ⊢
          have hne_a : s.label u ≠ some a := fun h ↦ ha (mem_activeLabels.mpr ⟨u, hu, hult, h⟩)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_a)] at hlc
          exact inv.lbl_map u hu hult c hlc
        · rw [activeLabels_step_relabel_of_notMem hne ha]; exact inv.g_inj

private theorem noSink_foldl_sim {m k : ℕ} {s₀ : LcwState m} (B : Finset ℕ) :
    ∀ (L : List (LcwOp m)) {s : LcwState m} {s_sim : LcwState k}
      {φ : ℕ → ℕ} {g : Fin m → Fin k},
      (∀ pfx' sfx', L = pfx' ++ sfx' → (activeLabels (pfx'.foldl LcwState.step s) B).card ≤ k) →
      NoSinkInv s₀ s B s_sim φ g →
      ∃ (simOps : List (LcwOp k)) (φ' : ℕ → ℕ) (g' : Fin m → Fin k),
        NoSinkInv s₀ (L.foldl LcwState.step s) B (simOps.foldl LcwState.step s_sim) φ' g' ∧
        ∀ b ∈ B, b < s.size → φ' b = φ b := by
  intro L
  induction L with
  | nil => exact fun _ inv ↦ ⟨[], _, _, inv, fun _ _ _ ↦ rfl⟩
  | cons op rest ih =>
      intro s s_sim φ g hcard inv
      have hcard_op : (activeLabels (s.step op) B).card ≤ k :=
        hcard [op] rest rfl
      obtain ⟨stepOps, φ₁, g₁, inv₁, hφ₁⟩ := noSink_step_sim B op hcard_op inv
      have hcard_rest : ∀ pfx' sfx', rest = pfx' ++ sfx' →
          (activeLabels (pfx'.foldl LcwState.step (s.step op)) B).card ≤ k := fun pfx' sfx' h ↦
        hcard (op :: pfx') sfx' (prefix_split_of_cons h)
      obtain ⟨restOps, φ₂, g₂, inv₂, hφ₂⟩ := ih hcard_rest inv₁
      refine ⟨stepOps ++ restOps, φ₂, g₂, ?_, fun b hb hblt ↦ ?_⟩
      · simpa only [List.foldl_cons, List.foldl_append] using inv₂
      · exact (hφ₂ b hb (by cases op <;> simp <;> omega)).trans (hφ₁ b hb hblt)

/-- **Prefix-avoiding simulation**: if a vertex subset `B` introduced in `[s₀.size, limit)` uses
at most `k` active labels at every point of `takeUntilSize limit s₀ ops`, then the subgraph
induced on `B` at the end of `ops` has `HasLinearCliqueWidth` at most `k`. -/
theorem hasLinearCliqueWidth_of_prefix_avoiding {m k : ℕ}
    {s₀ : LcwState m} (hs₀ : s₀.IsWellFormed) (hs₀_lbl : ∀ u < s₀.size, (s₀.label u).isSome)
    (limit : ℕ) (hsz₀ : s₀.size ≤ limit)
    (ops : List (LcwOp m)) (hfin_sz : limit ≤ (ops.foldl LcwState.step s₀).size)
    (B : Finset ℕ) (hB : ∀ b ∈ B, s₀.size ≤ b ∧ b < limit)
    (hcard : ∀ pfx' sfx', takeUntilSize limit s₀ ops = pfx' ++ sfx' →
      (activeLabels (pfx'.foldl LcwState.step s₀) B).card ≤ k) :
    (inducedStateGraph (ops.foldl LcwState.step s₀)
      (LcwState.isWellFormed_foldl hs₀ ops) B).HasLinearCliqueWidth k := by
  classical
  let s_final := ops.foldl LcwState.step s₀
  have hs_fin : s_final.IsWellFormed := LcwState.isWellFormed_foldl hs₀ ops
  by_cases hBe : B = ∅
  · subst hBe
    refine ⟨[], ⟨{ toEquiv := ?_, map_rel_iff' := fun {a} ↦ Fin.elim0 a }⟩⟩
    exact
      { toFun := fun a ↦ Fin.elim0 a
        invFun := fun x ↦ False.elim (Finset.notMem_empty _ x.2)
        left_inv := fun a ↦ Fin.elim0 a
        right_inv := fun x ↦ False.elim (Finset.notMem_empty _ x.2) }
  · obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hBe
    let pfx := takeUntilSize limit s₀ ops
    let sfx := dropUntilSize limit s₀ ops
    let st := pfx.foldl LcwState.step s₀
    have hst_sz : st.size = limit := size_foldl_takeUntilSize limit s₀ ops hsz₀ hfin_sz
    have hst_wf : st.IsWellFormed := LcwState.isWellFormed_foldl hs₀ pfx
    have hst_lbl : ∀ u < st.size, (st.label u).isSome := label_isSome_foldl_lt hs₀_lbl pfx
    have hk_pos : 0 < k := by
      have hb₀_lt : b₀ < st.size := hst_sz ▸ (hB b₀ hb₀).2
      obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (hst_lbl b₀ hb₀_lt)
      have hc₀A : c₀ ∈ activeLabels st B := mem_activeLabels.mpr ⟨b₀, hb₀, hb₀_lt, hc₀⟩
      have h1 : 1 ≤ (activeLabels st B).card := Finset.one_le_card.mpr ⟨c₀, hc₀A⟩
      have h2 := hcard pfx [] (List.append_nil pfx).symm
      change (activeLabels st B).card ≤ k at h2
      omega
    have inv₀ : NoSinkInv s₀ s₀ B (LcwState.empty k) id (fun _ ↦ ⟨0, hk_pos⟩) :=
      ⟨hs₀, hs₀_lbl, LcwState.isWellFormed_empty k, le_rfl,
        fun b hb hblt ↦ absurd hblt (not_lt.mpr (hB b hb).1),
        fun b₁ hb₁ _ _ h1 ↦ absurd h1 (not_lt.mpr (hB b₁ hb₁).1),
        fun _ hv ↦ by simp at hv,
        fun b hb hblt ↦ absurd hblt (not_lt.mpr (hB b hb).1),
        fun c₁ hc₁ ↦ by
          obtain ⟨b, hb, hblt, _⟩ := mem_activeLabels.mp hc₁
          exact absurd hblt (not_lt.mpr (hB b hb).1),
        fun b₁ hb₁ _ _ h1 ↦ absurd h1 (not_lt.mpr (hB b₁ hb₁).1)⟩
    obtain ⟨simOps, φ, g, inv_st, _⟩ := noSink_foldl_sim B pfx hcard inv₀
    let st_sim := simOps.foldl LcwState.step (LcwState.empty k)
    let B_sim : Finset ℕ := Finset.range st_sim.size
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
      have hsfx : sfx.foldl LcwState.step st = s_final := by
        dsimp only [s_final, st, pfx, sfx]
        rw [← List.foldl_append, takeUntilSize_append_dropUntilSize]
      rw [← hsfx]
      exact adj_of_foldl st sfx hst_adj
    let tailOps := completeJoins R B_sim st_sim ∅
    let allOps := simOps ++ tailOps
    let fin_sim := LcwState.run allOps
    have hfin_sim_eq : fin_sim = tailOps.foldl LcwState.step st_sim :=
      List.foldl_append
    obtain ⟨_, hJoins⟩ := completeJoins_spec R hRsym B_sim st_sim ∅ hst_sim_R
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
    let invMap : Fin fin_sim.size → ↥B := fun i ↦
      have hi_st : i.1 < st_sim.size := htail_sz ▸ i.2
      have hex : ∃ b ∈ B, b < st.size ∧ φ b = i.1 :=
        inv_st.sim_surj i.1 hi_st
      ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
    have hinvMap_spec : ∀ i : Fin fin_sim.size,
        (invMap i).1 < st.size ∧ φ (invMap i).1 = i.1 := fun i ↦ by
      have hi_st : i.1 < st_sim.size := htail_sz ▸ i.2
      have hex : ∃ b ∈ B, b < st.size ∧ φ b = i.1 :=
        inv_st.sim_surj i.1 hi_st
      exact (Classical.choose_spec hex).2
    have hsim_lt_fin : ∀ b ∈ B, φ b < fin_sim.size := fun b hb ↦ by
      rw [htail_sz]
      exact inv_st.sim_lt b hb (hst_sz ▸ (hB b hb).2)
    let eqV : Fin fin_sim.size ≃ ↥B :=
      { toFun := invMap
        invFun := fun b ↦ ⟨φ b.1, hsim_lt_fin b.1 b.2⟩
        left_inv := fun i ↦ Fin.ext (hinvMap_spec i).2
        right_inv := fun b ↦ by
          apply Subtype.ext
          have h1 := (hinvMap_spec ⟨φ b.1, hsim_lt_fin b.1 b.2⟩).1
          have h2 : (invMap ⟨φ b.1, hsim_lt_fin b.1 b.2⟩).1 <
              (pfx.foldl LcwState.step s₀).size := h1
          have h3 : b.1 < (pfx.foldl LcwState.step s₀).size :=
            hst_sz ▸ (hB b.1 b.2).2
          exact inv_st.sim_inj _ (invMap ⟨φ b.1, hsim_lt_fin b.1 b.2⟩).2 b.1 b.2
            h2 h3 (hinvMap_spec ⟨φ b.1, hsim_lt_fin b.1 b.2⟩).2 }
    have hsfx : sfx.foldl LcwState.step st = s_final := by
      dsimp only [s_final, st, pfx, sfx]
      rw [← List.foldl_append, takeUntilSize_append_dropUntilSize]
    refine ⟨allOps, ⟨{ toEquiv := eqV, map_rel_iff' := fun {i j} ↦ ?_ }⟩⟩
    change (inducedStateGraph s_final hs_fin B).Adj (eqV i) (eqV j) ↔
      (lcwGraph allOps).Adj i j
    simp only [lcwGraph_adj, inducedStateGraph_adj]
    let u := invMap i
    let v := invMap j
    have hu_lt : u.1 < st.size := (hinvMap_spec i).1
    have hv_lt : v.1 < st.size := (hinvMap_spec j).1
    have hφu : φ u.1 = i.1 := (hinvMap_spec i).2
    have hφv : φ v.1 = j.1 := (hinvMap_spec j).2
    have hφu_mem : φ u.1 ∈ B_sim := Finset.mem_range.mpr (inv_st.sim_lt u.1 u.2 hu_lt)
    have hφv_mem : φ v.1 ∈ B_sim := Finset.mem_range.mpr (inv_st.sim_lt v.1 v.2 hv_lt)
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
        have hc_ne : cu ≠ cv := fun heq ↦
          label_ne_of_foldl_adj hst_wf sfx hst_adj hadj_sfx hcu (heq ▸ hcv)
        have hgc_ne : g cu ≠ g cv := fun h ↦ hc_ne (inv_st.g_inj cu hcuA cv hcvA h)
        refine ⟨g cu, g cv, hgc_ne, Finset.notMem_empty _, Finset.notMem_empty _,
          inv_st.lbl_map u.1 u.2 hu_lt cu hcu, inv_st.lbl_map v.1 v.2 hv_lt cv hcv, ?_⟩
        intro x' hx' y' hy' hx'l hy'l b₁' hb₁' b₂' hb₂' hφ1 hφ2
        have hb₁'_lt : b₁' < st.size := hst_sz ▸ (hB b₁' hb₁').2
        have hb₂'_lt : b₂' < st.size := hst_sz ▸ (hB b₂' hb₂').2
        obtain ⟨c₁', hc₁'⟩ := Option.isSome_iff_exists.mp (hst_lbl b₁' hb₁'_lt)
        obtain ⟨c₂', hc₂'⟩ := Option.isSome_iff_exists.mp (hst_lbl b₂' hb₂'_lt)
        have hc₁'A : c₁' ∈ activeLabels st B := mem_activeLabels.mpr ⟨b₁', hb₁', hb₁'_lt, hc₁'⟩
        have hc₂'A : c₂' ∈ activeLabels st B := mem_activeLabels.mpr ⟨b₂', hb₂', hb₂'_lt, hc₂'⟩
        have hsim1 := inv_st.lbl_map b₁' hb₁' hb₁'_lt c₁' hc₁'
        have hsim2 := inv_st.lbl_map b₂' hb₂' hb₂'_lt c₂' hc₂'
        rw [hφ1, hx'l, Option.some.injEq] at hsim1
        rw [hφ2, hy'l, Option.some.injEq] at hsim2
        have eq1 : c₁' = cu := inv_st.g_inj c₁' hc₁'A cu hcuA hsim1.symm
        have eq2 : c₂' = cv := inv_st.g_inj c₂' hc₂'A cv hcvA hsim2.symm
        rw [← hsfx]
        exact adj_foldl_of_same_labels hst_wf sfx hst_adj hadj_sfx hcu
          (eq1 ▸ hc₁') hcv (eq2 ▸ hc₂')
    · rintro (hadj | ⟨a, b, _, _, _, hxa, hyb, hR⟩)
      · rw [← hsfx]
        exact adj_of_foldl st sfx ((inv_st.adj_iff u.1 u.2 v.1 v.2 hu_lt hv_lt).mp hadj)
      · exact hR (φ u.1) hφu_mem (φ v.1) hφv_mem hxa hyb u.1 u.2 v.1 v.2 rfl rfl

end Papers.arxiv_2602_22089
