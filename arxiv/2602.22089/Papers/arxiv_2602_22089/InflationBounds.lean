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

public import PaperLib.Combinatorics.StructuralDecomposition.CliqueWidth
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

/-!
# Linear Clique-Width Under Modular Inflations and Vertex Reordering

This module formalizes the modular decomposition bounds for linear clique-width in Section 3 of
Robert Brignall, Michal Opler, and Vincent Vatter,
*Linear clique-width and modular decomposition* (`arXiv:2602.22089v1`):

1. **General inflation bound**:
   - `hasLinearCliqueWidth_subst`: if `H` has linear clique-width at most `kH` and every fiber
     `Gs i` has linear clique-width at most `kM`, then `H.subst Gs` has linear clique-width at
     most `kH + kM`.
   - `prop_lcw_inflation`: `(H.subst Gs).linearCliqueWidth ≤ H.linearCliqueWidth +
     Finset.univ.sup (fun i ↦ (Gs i).linearCliqueWidth)`.
2. **Complete and anti-complete inflation bound**:
   - `prop_lcw_inflation_comp`: if `H = ⊤ ∨ H = ⊥`, then `(H.subst Gs).linearCliqueWidth ≤
     1 + Finset.univ.sup (fun i ↦ (Gs i).linearCliqueWidth)`.
3. **Vertex-initial reordering**:
   - `prop_lcw_reorder`: for any graph `G` of linear clique-width at most `k` and any `v : V`,
     there is a linear `(k + 1)`-expression for `G` beginning by introducing `v` at index `0`.
4. **Two-large-modules dichotomy**:
   - `prop_lcw_two_modules`: if `G = H[G_v : v ∈ V(H)]` with `2 ≤ Fintype.card I`, then either
     `∃ x, (Gs x).linearCliqueWidth = (H.subst Gs).linearCliqueWidth` or there exist distinct
     `x ≠ y` with `(H.subst Gs).linearCliqueWidth - H.linearCliqueWidth - 1 ≤
     (Gs x).linearCliqueWidth` and `(Gs y).linearCliqueWidth`.

## Main declarations

* `Papers.arxiv_2602_22089.hasLinearCliqueWidth_subst`
* `Papers.arxiv_2602_22089.prop_lcw_inflation`
* `Papers.arxiv_2602_22089.prop_lcw_inflation_comp`
* `Papers.arxiv_2602_22089.prop_lcw_reorder`
* `Papers.arxiv_2602_22089.prop_lcw_two_modules`

## Source correspondence

* `lcw-mod-decomp.tex` (`arXiv:2602.22089v1`):
  Section 3, Propositions `\label{prop:lcw:inflation}`, and `\label{prop:lcw:two:modules}`.

## Formalization Notes

None.
-/

@[expose] public section

open Function SimpleGraph

namespace Papers.arxiv_2602_22089

/-! ### Disjoint-alphabet module embedding helpers -/

private theorem mapLabels_intro' {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) (hf : Injective f)
    (l : Fin k₁) : LcwOp.mapLabels f hf (.intro l) = .intro (f l) := rfl

private theorem mapLabels_join' {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) (hf : Injective f)
    (s d : Fin k₁) (hne : s ≠ d) :
    LcwOp.mapLabels f hf (.join s d hne) = .join (f s) (f d) (hf.ne hne) := rfl

private theorem mapLabels_relabel' {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) (hf : Injective f)
    (s d : Fin k₁) (hne : s ≠ d) :
    LcwOp.mapLabels f hf (.relabel s d hne) = .relabel (f s) (f d) (hf.ne hne) := rfl

private theorem label_isSome_step' {k : ℕ} {s : LcwState k}
    (hs : ∀ u < s.size, (s.label u).isSome) (op : LcwOp k) :
    ∀ v < (s.step op).size, ((s.step op).label v).isSome := by
  intro v hv
  cases op with
  | intro l =>
      simp only [LcwState.step_intro, Function.update_apply] at hv ⊢
      rcases eq_or_ne v s.size with rfl | hne
      · simp
      · simp [hne, hs v (by omega)]
  | join => exact hs v hv
  | relabel =>
      simp only [LcwState.step_relabel] at hv ⊢
      split_ifs <;> simp [hs v hv]

private theorem label_isSome_run {k : ℕ} (ops : List (LcwOp k)) :
    ∀ u < (LcwState.run ops).size, ((LcwState.run ops).label u).isSome := by
  have hgen : ∀ (L : List (LcwOp k)) (s : LcwState k),
      (∀ u < s.size, (s.label u).isSome) →
      ∀ u < (L.foldl LcwState.step s).size, ((L.foldl LcwState.step s).label u).isSome := by
    intro L; induction L with
    | nil => exact fun _ hs ↦ hs
    | cons op rest ih => exact fun s hs ↦ ih (s.step op) (label_isSome_step' hs op)
  exact hgen ops (LcwState.empty k) (fun _ h ↦ by simp at h)

private theorem foldl_mapLabels_append {kM kAll : ℕ} (emb : Fin kM → Fin kAll)
    (hemb : Injective emb) (opsM : List (LcwOp kM)) (s₀ : LcwState kAll)
    (hs₀_wf : s₀.IsWellFormed)
    (hs₀_disj : ∀ u < s₀.size, ∀ c : Fin kM, s₀.label u ≠ some (emb c)) :
    let sM := LcwState.run opsM
    let s' := (opsM.map (LcwOp.mapLabels emb hemb)).foldl LcwState.step s₀
    s'.size = s₀.size + sM.size ∧
    (∀ u < s₀.size, s'.label u = s₀.label u) ∧
    (∀ j < sM.size, s'.label (s₀.size + j) = (sM.label j).map emb) ∧
    (∀ u < s₀.size, ∀ v < s₀.size, s'.adj u v ↔ s₀.adj u v) ∧
    (∀ u < s₀.size, ∀ j < sM.size, ¬ s'.adj u (s₀.size + j) ∧ ¬ s'.adj (s₀.size + j) u) ∧
    (∀ j₁ < sM.size, ∀ j₂ < sM.size, s'.adj (s₀.size + j₁) (s₀.size + j₂) ↔ sM.adj j₁ j₂) := by
  have hgen : ∀ (s₁ : LcwState kM) (s₂ : LcwState kAll),
      s₁.IsWellFormed → s₂.IsWellFormed →
      s₂.size = s₀.size + s₁.size →
      (∀ u < s₀.size, s₂.label u = s₀.label u) →
      (∀ j < s₁.size, s₂.label (s₀.size + j) = (s₁.label j).map emb) →
      (∀ u < s₀.size, ∀ v < s₀.size, s₂.adj u v ↔ s₀.adj u v) →
      (∀ u < s₀.size, ∀ j < s₁.size, ¬ s₂.adj u (s₀.size + j) ∧ ¬ s₂.adj (s₀.size + j) u) →
      (∀ j₁ < s₁.size, ∀ j₂ < s₁.size, s₂.adj (s₀.size + j₁) (s₀.size + j₂) ↔ s₁.adj j₁ j₂) →
      let r₁ := opsM.foldl LcwState.step s₁
      let r₂ := (opsM.map (LcwOp.mapLabels emb hemb)).foldl LcwState.step s₂
      r₂.size = s₀.size + r₁.size ∧
      (∀ u < s₀.size, r₂.label u = s₀.label u) ∧
      (∀ j < r₁.size, r₂.label (s₀.size + j) = (r₁.label j).map emb) ∧
      (∀ u < s₀.size, ∀ v < s₀.size, r₂.adj u v ↔ s₀.adj u v) ∧
      (∀ u < s₀.size, ∀ j < r₁.size, ¬ r₂.adj u (s₀.size + j) ∧ ¬ r₂.adj (s₀.size + j) u) ∧
      (∀ j₁ < r₁.size, ∀ j₂ < r₁.size, r₂.adj (s₀.size + j₁) (s₀.size + j₂) ↔ r₁.adj j₁ j₂) := by
    induction opsM with
    | nil => exact fun _ _ _ _ h1 h2 h3 h4 h5 h6 ↦ ⟨h1, h2, h3, h4, h5, h6⟩
    | cons op rest ih =>
        intro s₁ s₂ hw1 hw2 hsz hlbl₀ hlblM hadj₀ hadjCross hadjM
        refine ih (s₁.step op) (s₂.step (op.mapLabels emb hemb))
          (hw1.step op) (hw2.step _) ?_ ?_ ?_ ?_ ?_ ?_
        · cases op with
          | intro l => rw [mapLabels_intro']; simp [hsz]; omega
          | join => rw [mapLabels_join']; exact hsz
          | relabel => rw [mapLabels_relabel']; exact hsz
        · intro u hu
          cases op with
          | intro l =>
              rw [mapLabels_intro']
              simp only [LcwState.step_intro, Function.update_apply]
              rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
              exact hlbl₀ u hu
          | join => exact hlbl₀ u hu
          | relabel a b =>
              rw [mapLabels_relabel']
              simp only [LcwState.step_relabel, hlbl₀ u hu]
              exact ite_eq_right_iff.mpr (fun h ↦ (hs₀_disj u hu a h).elim)
        · intro j hj
          cases op with
          | intro l =>
              rw [mapLabels_intro']
              simp only [LcwState.step_intro, hsz, Function.update_apply] at hj ⊢
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
              · have h2 : j ≠ s₁.size := by omega
                simp [h2, hlblM j hjlt]
              · simp
          | join => exact hlblM j hj
          | relabel a b =>
              rw [mapLabels_relabel']
              simp only [LcwState.step_relabel, hlblM j hj]
              rcases s₁.label j with _ | c
              · simp
              · simp only [Option.map_some, Option.some.injEq, hemb.eq_iff]
                split_ifs <;> rfl
        · intro u hu v hv
          cases op with
          | intro => exact hadj₀ u hu v hv
          | relabel => exact hadj₀ u hu v hv
          | join a b =>
              rw [mapLabels_join']
              simp only [LcwState.step_join, hlbl₀ u hu, hlbl₀ v hv]
              refine ⟨?_, fun h ↦ Or.inl ((hadj₀ u hu v hv).mpr h)⟩
              rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
              · exact (hadj₀ u hu v hv).mp h
              · exact absurd h1 (hs₀_disj u hu a)
              · exact absurd h1 (hs₀_disj u hu b)
        · intro u hu j hj
          cases op with
          | intro l =>
              rw [mapLabels_intro']
              simp only [LcwState.step_intro] at hj ⊢
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
              · exact hadjCross u hu j hjlt
              · rw [← hsz]
                exact ⟨fun h ↦ Nat.lt_irrefl _ (hw2.2.2.2 _ _ h).2,
                  fun h ↦ Nat.lt_irrefl _ (hw2.2.2.2 _ _ h).1⟩
          | relabel => exact hadjCross u hu j hj
          | join a b =>
              rw [mapLabels_join']
              simp only [LcwState.step_join, hlbl₀ u hu]
              refine ⟨?_, ?_⟩
              · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
                · exact (hadjCross u hu j hj).1 h
                · exact absurd h1 (hs₀_disj u hu a)
                · exact absurd h1 (hs₀_disj u hu b)
              · rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
                · exact (hadjCross u hu j hj).2 h
                · exact absurd h2 (hs₀_disj u hu b)
                · exact absurd h2 (hs₀_disj u hu a)
        · intro j₁ hj₁ j₂ hj₂
          cases op with
          | intro l =>
              rw [mapLabels_intro']
              simp only [LcwState.step_intro] at hj₁ hj₂ ⊢
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁ with h1lt | rfl <;>
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj₂ with h2lt | rfl
              · exact hadjM j₁ h1lt j₂ h2lt
              · have h1' : s₀.size + j₁ < s₂.size := by omega
                have h2' : j₁ < s₁.size := h1lt
                exact ⟨fun h ↦ absurd (hw2.2.2.2 _ _ h).2 (by omega),
                  fun h ↦ absurd (hw1.2.2.2 _ _ h).2 (by omega)⟩
              · have h1' : s₀.size + j₂ < s₂.size := by omega
                have h2' : j₂ < s₁.size := h2lt
                exact ⟨fun h ↦ absurd (hw2.2.2.2 _ _ h).1 (by omega),
                  fun h ↦ absurd (hw1.2.2.2 _ _ h).1 (by omega)⟩
              · exact ⟨fun h ↦ (hw2.2.1.irrefl _ h).elim, fun h ↦ (hw1.2.1.irrefl _ h).elim⟩
          | relabel => exact hadjM j₁ hj₁ j₂ hj₂
          | join a b =>
              rw [mapLabels_join']
              simp only [LcwState.step_join, hadjM j₁ hj₁ j₂ hj₂, hlblM j₁ hj₁, hlblM j₂ hj₂,
                Option.map_eq_some_iff, hemb.eq_iff]
              aesop
  exact hgen (LcwState.empty kM) s₀ (LcwState.isWellFormed_empty kM) hs₀_wf
    rfl (fun _ _ ↦ rfl) (fun _ hj ↦ by simp at hj)
    (fun _ _ _ _ ↦ Iff.rfl) (fun _ _ _ hj ↦ by simp at hj)
    (fun _ hj ↦ by simp at hj)

private def relabelAllTo {kAll kM : ℕ} (emb : Fin kM → Fin kAll) (target : Fin kAll) :
    List (LcwOp kAll) :=
  (List.finRange kM).filterMap fun c ↦
    if h : emb c = target then none else some (.relabel (emb c) target h)

private theorem foldl_relabelAllTo {kAll kM : ℕ} (emb : Fin kM → Fin kAll)
    (hemb : Injective emb) (target : Fin kAll) (s : LcwState kAll) :
    let r := (relabelAllTo emb target).foldl LcwState.step s
    r.size = s.size ∧
    (∀ u v, r.adj u v ↔ s.adj u v) ∧
    (∀ u, (∀ c : Fin kM, s.label u ≠ some (emb c)) → r.label u = s.label u) ∧
    (∀ u c, s.label u = some (emb c) → r.label u = some target) := by
  have hgen : ∀ (L : List (Fin kM)) (st : LcwState kAll), L.Nodup →
      let opsL := L.filterMap fun c ↦
        if h : emb c = target then none else some (LcwOp.relabel (emb c) target h)
      let r := opsL.foldl LcwState.step st
      r.size = st.size ∧
      (∀ u v, r.adj u v ↔ st.adj u v) ∧
      (∀ u, st.label u = some target → r.label u = some target) ∧
      (∀ u, (∀ c ∈ L, st.label u ≠ some (emb c)) → r.label u = st.label u) ∧
      (∀ u, ∀ c ∈ L, st.label u = some (emb c) → r.label u = some target) := by
    intro L
    induction L with
    | nil =>
        exact fun _ _ ↦ ⟨rfl, fun _ _ ↦ Iff.rfl, fun _ h ↦ h, fun _ _ ↦ rfl,
          fun _ _ h ↦ by simp at h⟩
    | cons a rest ih =>
        intro st hnodup
        rw [List.nodup_cons] at hnodup
        by_cases ha : emb a = target
        · simp only [List.filterMap_cons, ha, ↓reduceDIte]
          obtain ⟨hsz, hadj, htgt, hkeep, hhit⟩ := ih st hnodup.2
          refine ⟨hsz, hadj, htgt,
            fun u hu ↦ hkeep u (fun c hc ↦ hu c (List.mem_cons_of_mem _ hc)), ?_⟩
          intro u c hc hcu
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hcrest
          · exact htgt u (ha ▸ hcu)
          · exact hhit u c hcrest hcu
        · simp only [List.filterMap_cons, ha, ↓reduceDIte, List.foldl_cons]
          let st1 := st.step (.relabel (emb a) target ha)
          obtain ⟨hsz, hadj, htgt, hkeep, hhit⟩ := ih st1 hnodup.2
          have hst1_tgt : ∀ u, st.label u = some target → st1.label u = some target := by
            intro u htu
            simp only [st1, LcwState.step_relabel, htu, Option.some.injEq]
            exact ite_eq_right_iff.mpr (fun h ↦ absurd h.symm ha)
          refine ⟨hsz, hadj, fun u htu ↦ htgt u (hst1_tgt u htu), fun u hu ↦ ?_,
            fun u c hc hcu ↦ ?_⟩
          · have hne_a : st.label u ≠ some (emb a) := hu a List.mem_cons_self
            have hst1u : st1.label u = st.label u := by
              simp only [st1, LcwState.step_relabel]
              exact ite_eq_right_iff.mpr (fun h ↦ absurd h hne_a)
            rw [hkeep u (fun c hc ↦ by rw [hst1u]; exact hu c (List.mem_cons_of_mem _ hc)), hst1u]
          · simp only [List.mem_cons] at hc
            rcases hc with rfl | hcrest
            · have hst1u : st1.label u = some target := by simp [st1, LcwState.step_relabel, hcu]
              exact htgt u hst1u
            · have hca : c ≠ a := fun h ↦ hnodup.1 (h ▸ hcrest)
              have hne_a : st.label u ≠ some (emb a) := by
                rw [hcu]; simp [hemb.ne hca]
              have hst1u : st1.label u = some (emb c) := by
                simp only [st1, LcwState.step_relabel]
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_a), hcu]
              exact hhit u c hcrest hst1u
  obtain ⟨h1, h2, _, h3, h4⟩ := hgen (List.finRange kM) s (List.nodup_finRange kM)
  exact ⟨h1, h2, fun u hu ↦ h3 u (fun c _ ↦ hu c), fun u c ↦ h4 u c (List.mem_finRange c)⟩

private def joinAllTo {kAll kM : ℕ} (emb : Fin kM → Fin kAll) (target : Fin kAll)
    (hdisj : ∀ c : Fin kM, emb c ≠ target) : List (LcwOp kAll) :=
  (List.finRange kM).map fun c ↦ .join (emb c) target (hdisj c)

private theorem foldl_joinAllTo {kAll kM : ℕ} (emb : Fin kM → Fin kAll)
    (target : Fin kAll) (hdisj : ∀ c : Fin kM, emb c ≠ target) (s : LcwState kAll) :
    let r := (joinAllTo emb target hdisj).foldl LcwState.step s
    r.size = s.size ∧
    (∀ u, r.label u = s.label u) ∧
    (∀ u v, r.adj u v ↔ s.adj u v ∨
      ((∃ c : Fin kM, s.label u = some (emb c)) ∧ s.label v = some target) ∨
      (s.label u = some target ∧ ∃ c : Fin kM, s.label v = some (emb c))) := by
  have hgen : ∀ (L : List (Fin kM)) (st : LcwState kAll),
      let r := (L.map fun c ↦ LcwOp.join (emb c) target (hdisj c)).foldl LcwState.step st
      r.size = st.size ∧
      (∀ u, r.label u = st.label u) ∧
      (∀ u v, r.adj u v ↔ st.adj u v ∨
        ((∃ c ∈ L, st.label u = some (emb c)) ∧ st.label v = some target) ∨
        (st.label u = some target ∧ ∃ c ∈ L, st.label v = some (emb c))) := by
    intro L
    induction L with
    | nil => exact fun _ ↦ ⟨rfl, fun _ ↦ rfl, fun _ _ ↦ by simp⟩
    | cons a rest ih =>
        intro st
        let st1 := st.step (.join (emb a) target (hdisj a))
        obtain ⟨hsz, hlbl, hadj⟩ := ih st1
        refine ⟨hsz, hlbl, fun u v ↦ ?_⟩
        change (List.foldl LcwState.step st1
          (List.map (fun c ↦ LcwOp.join (emb c) target (hdisj c)) rest)).adj u v ↔ _
        rw [hadj u v]
        simp only [st1, LcwState.step_join, List.mem_cons]
        aesop
  obtain ⟨h1, h2, h3⟩ := hgen (List.finRange kM) s
  refine ⟨h1, h2, fun u v ↦ ?_⟩
  change (List.foldl LcwState.step s
    (List.map (fun c ↦ LcwOp.join (emb c) target (hdisj c)) (List.finRange kM))).adj u v ↔ _
  simpa [List.mem_finRange] using h3 u v

/-! ### Proposition 3.2: General inflation bound (`prop:lcw:inflation`) -/

private def substOffset (sz : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => substOffset sz n + sz n

private theorem substOffset_mono (sz : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    substOffset sz a ≤ substOffset sz b := by
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]
  | succ m ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (by omega)) (by simp [substOffset])

private theorem substOffset_lt_of_lt {sz : ℕ → ℕ} {e₁ e₂ j : ℕ} (he : e₁ < e₂) (hj : j < sz e₁) :
    substOffset sz e₁ + j < substOffset sz e₂ :=
  lt_of_lt_of_le (by simp [substOffset]; omega) (substOffset_mono sz he)

private structure SubstBuildInv {kH kAll : ℕ} (embH : Fin kH → Fin kAll)
    (szM : ℕ → ℕ) (adjM : ℕ → ℕ → ℕ → Prop)
    (sH : LcwState kH) (s : LcwState kAll) (bucket localIdx : ℕ → ℕ) : Prop where
  wfH : sH.IsWellFormed
  wf : s.IsWellFormed
  sz_eq : s.size = substOffset szM sH.size
  loc_spec : ∀ e < sH.size, ∀ j < szM e,
    let u := substOffset szM e + j
    bucket u = e ∧ localIdx u = j
  rev_spec : ∀ u < s.size,
    bucket u < sH.size ∧ localIdx u < szM (bucket u) ∧
    u = substOffset szM (bucket u) + localIdx u
  lbl_eq : ∀ u < s.size, s.label u = (sH.label (bucket u)).map embH
  adj_iff : ∀ u < s.size, ∀ v < s.size,
    s.adj u v ↔
      (bucket u = bucket v ∧ adjM (bucket u) (localIdx u) (localIdx v)) ∨
      (bucket u ≠ bucket v ∧ sH.adj (bucket u) (bucket v))

private theorem subst_build_step {kH kAll : ℕ} (embH : Fin kH → Fin kAll)
    (hembH : Injective embH) (szM : ℕ → ℕ) (adjM : ℕ → ℕ → ℕ → Prop)
    (op : LcwOp kH) {sH : LcwState kH} {s : LcwState kAll}
    {bucket localIdx : ℕ → ℕ} (inv : SubstBuildInv embH szM adjM sH s bucket localIdx)
    (hstep_mod : ∀ l : Fin kH, op = .intro l →
      ∃ (kC : ℕ) (embC : Fin kC → Fin kAll), Injective embC ∧ ∃ (opsC : List (LcwOp kC)),
        (∀ u < s.size, ∀ c : Fin kC, s.label u ≠ some (embC c)) ∧
        (LcwState.run opsC).size = szM sH.size ∧
        ∀ j₁ < szM sH.size, ∀ j₂ < szM sH.size,
          (LcwState.run opsC).adj j₁ j₂ ↔ adjM sH.size j₁ j₂) :
    ∃ (stepOps : List (LcwOp kAll)) (bucket' localIdx' : ℕ → ℕ),
      SubstBuildInv embH szM adjM (sH.step op)
        (stepOps.foldl LcwState.step s) bucket' localIdx' := by
  cases op with
  | intro l =>
      obtain ⟨kC, embC, hembC, opsC, hdisj_cast, hszC, hadjC⟩ := hstep_mod l rfl
      let p1 := opsC.map (LcwOp.mapLabels embC hembC)
      let p2 := relabelAllTo embC (embH l)
      obtain ⟨h1sz, h1lbl0, h1lblM, h1adj0, h1cross, h1adjM⟩ :=
        foldl_mapLabels_append embC hembC opsC s inv.wf hdisj_cast
      let s1 := p1.foldl LcwState.step s
      obtain ⟨h2sz, h2adj, h2keep, h2hit⟩ := foldl_relabelAllTo embC hembC (embH l) s1
      let bucket' : ℕ → ℕ := fun u ↦ if s.size ≤ u then sH.size else bucket u
      let localIdx' : ℕ → ℕ := fun u ↦ if s.size ≤ u then u - s.size else localIdx u
      refine ⟨p1 ++ p2, bucket', localIdx', ?_⟩
      rw [List.foldl_append]
      refine ⟨inv.wfH.step _,
        LcwState.isWellFormed_foldl (LcwState.isWellFormed_foldl inv.wf p1) p2,
        ?_, ?_, ?_, ?_, ?_⟩
      · change (p2.foldl LcwState.step s1).size = substOffset szM (sH.size + 1)
        rw [h2sz, h1sz, hszC, inv.sz_eq]; rfl
      · intro e he j hj
        simp only [LcwState.step_intro] at he
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with helt | rfl
        · have hult : substOffset szM e + j < s.size := by
            rw [inv.sz_eq]; exact substOffset_lt_of_lt helt hj
          have hge : ¬ s.size ≤ substOffset szM e + j := by omega
          refine ⟨?_, ?_⟩
          · dsimp only [bucket']
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hge)]
            exact (inv.loc_spec e helt j hj).1
          · dsimp only [localIdx']
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hge)]
            exact (inv.loc_spec e helt j hj).2
        · have hge : s.size ≤ substOffset szM sH.size + j := by rw [inv.sz_eq]; omega
          refine ⟨by dsimp only [bucket']; exact ite_eq_left_iff.mpr (fun h ↦ absurd hge h), ?_⟩
          dsimp only [localIdx']
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hge h), inv.sz_eq]
          omega
      · intro u hu
        change u < (p2.foldl LcwState.step s1).size at hu
        rw [h2sz, h1sz, hszC] at hu
        by_cases hge : s.size ≤ u
        · have hjlt : u - s.size < szM sH.size := by omega
          have hbu : bucket' u = sH.size := by
            dsimp only [bucket']; exact ite_eq_left_iff.mpr (fun h ↦ absurd hge h)
          have hlu : localIdx' u = u - s.size := by
            dsimp only [localIdx']; exact ite_eq_left_iff.mpr (fun h ↦ absurd hge h)
          rw [hbu, hlu]
          refine ⟨by simp, hjlt, ?_⟩
          rw [← inv.sz_eq]; omega
        · obtain ⟨hb, hl, hu_eq⟩ := inv.rev_spec u (by omega)
          have hbu : bucket' u = bucket u := by
            dsimp only [bucket']; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hge)
          have hlu : localIdx' u = localIdx u := by
            dsimp only [localIdx']; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hge)
          rw [hbu, hlu]
          exact ⟨by simp; omega, hl, hu_eq⟩
      · intro u hu
        change u < (p2.foldl LcwState.step s1).size at hu
        rw [h2sz, h1sz, hszC] at hu
        by_cases hge : s.size ≤ u
        · have hjlt : u - s.size < (LcwState.run opsC).size := by omega
          have heq_u : s.size + (u - s.size) = u := by omega
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (label_isSome_run opsC _ hjlt)
          have hs1u : s1.label u = some (embC c) := by
            rw [← heq_u, h1lblM (u - s.size) hjlt, hc]; rfl
          rw [h2hit u c hs1u]
          simp [bucket', hge]
        · have hult : u < s.size := by omega
          have hne_b : bucket u ≠ sH.size := Nat.ne_of_lt (inv.rev_spec u hult).1
          rw [h2keep u (fun c h ↦ by rw [h1lbl0 u hult] at h; exact hdisj_cast u hult c h),
            h1lbl0 u hult, inv.lbl_eq u hult]
          simp [bucket', hge, hne_b]
      · intro u hu v hv
        change u < (p2.foldl LcwState.step s1).size at hu
        change v < (p2.foldl LcwState.step s1).size at hv
        rw [h2sz, h1sz, hszC] at hu hv
        rw [h2adj u v]
        by_cases hge_u : s.size ≤ u <;> by_cases hge_v : s.size ≤ v
        · have hj1 : u - s.size < szM sH.size := by omega
          have hj2 : v - s.size < szM sH.size := by omega
          have hu_eq : s.size + (u - s.size) = u := by omega
          have hv_eq : s.size + (v - s.size) = v := by omega
          have hadj1 : s1.adj u v ↔ adjM sH.size (u - s.size) (v - s.size) := by
            have h1 := h1adjM (u - s.size) (hszC.symm ▸ hj1) (v - s.size) (hszC.symm ▸ hj2)
            rw [hu_eq, hv_eq] at h1
            exact h1.trans (hadjC (u - s.size) hj1 (v - s.size) hj2)
          rw [hadj1]
          simp [bucket', localIdx', hge_u, hge_v]
        · have hj1 : u - s.size < (LcwState.run opsC).size := by omega
          have hu_eq : s.size + (u - s.size) = u := by omega
          have hno : ¬ s1.adj u v := by
            rw [← hu_eq]; exact (h1cross v (by omega) (u - s.size) hj1).2
          have hb_ne : bucket' u ≠ bucket' v := by
            have := (inv.rev_spec v (by omega)).1
            simp [bucket', hge_u, hge_v]; omega
          have hnoH : ¬ sH.adj (bucket' u) (bucket' v) := by
            simp only [bucket', hge_u, hge_v, ↓reduceIte]
            exact fun h ↦ Nat.lt_irrefl _ (inv.wfH.2.2.2 _ _ h).1
          simp [hno, hb_ne, hnoH]
        · have hj2 : v - s.size < (LcwState.run opsC).size := by omega
          have hv_eq : s.size + (v - s.size) = v := by omega
          have hno : ¬ s1.adj u v := by
            rw [← hv_eq]; exact (h1cross u (by omega) (v - s.size) hj2).1
          have hb_ne : bucket' u ≠ bucket' v := by
            have := (inv.rev_spec u (by omega)).1
            simp [bucket', hge_u, hge_v]; omega
          have hnoH : ¬ sH.adj (bucket' u) (bucket' v) := by
            simp only [bucket', hge_u, hge_v, ↓reduceIte]
            exact fun h ↦ Nat.lt_irrefl _ (inv.wfH.2.2.2 _ _ h).2
          simp [hno, hb_ne, hnoH]
        · rw [h1adj0 u (by omega) v (by omega), inv.adj_iff u (by omega) v (by omega)]
          simp [bucket', localIdx', hge_u, hge_v]
  | join a b hne =>
      refine ⟨[.join (embH a) (embH b) (hembH.ne hne)], bucket, localIdx, ?_⟩
      refine ⟨inv.wfH.step _, by simpa using inv.wf.step (.join (embH a) (embH b) (hembH.ne hne)),
        inv.sz_eq, inv.loc_spec, inv.rev_spec, inv.lbl_eq, ?_⟩
      intro u hu v hv
      simp only [List.foldl_cons, List.foldl_nil, LcwState.step_join, inv.adj_iff u hu v hv,
        inv.lbl_eq u hu, inv.lbl_eq v hv, Option.map_eq_some_iff, hembH.eq_iff]
      constructor
      · rintro ((h | ⟨hb_ne, h⟩) | ⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩⟩ |
          ⟨⟨b', hb', rfl⟩, ⟨a', ha', rfl⟩⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hb_ne, Or.inl h⟩
        · have hne_b : bucket u ≠ bucket v := fun heq ↦ by
            rw [heq, hb'] at ha'; cases ha'; exact hne rfl
          exact Or.inr ⟨hne_b, Or.inr (Or.inl ⟨ha', hb'⟩)⟩
        · have hne_b : bucket u ≠ bucket v := fun heq ↦ by
            rw [heq, ha'] at hb'; cases hb'; exact hne rfl
          exact Or.inr ⟨hne_b, Or.inr (Or.inr ⟨hb', ha'⟩)⟩
      · rintro (h | ⟨hb_ne, h | ⟨ha', hb'⟩ | ⟨hb', ha'⟩⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨hb_ne, h⟩)
        · exact Or.inr (Or.inl ⟨⟨a, ha', rfl⟩, ⟨b, hb', rfl⟩⟩)
        · exact Or.inr (Or.inr ⟨⟨b, hb', rfl⟩, ⟨a, ha', rfl⟩⟩)
  | relabel a b hne =>
      refine ⟨[.relabel (embH a) (embH b) (hembH.ne hne)], bucket, localIdx, ?_⟩
      refine ⟨inv.wfH.step _,
        by simpa using inv.wf.step (.relabel (embH a) (embH b) (hembH.ne hne)),
        inv.sz_eq, inv.loc_spec, inv.rev_spec, ?_, inv.adj_iff⟩
      intro u hu
      simp only [List.foldl_cons, List.foldl_nil, LcwState.step_relabel, inv.lbl_eq u hu]
      rcases sH.label (bucket u) with _ | c
      · simp
      · simp only [Option.map_some, Option.some.injEq, hembH.eq_iff]
        split_ifs <;> rfl

private theorem subst_build_foldl {kH kAll : ℕ} (embH : Fin kH → Fin kAll)
    (hembH : Injective embH) (szM : ℕ → ℕ) (adjM : ℕ → ℕ → ℕ → Prop)
    (hmod : ∀ (e : ℕ) (s : LcwState kAll),
      s.size = substOffset szM e →
      (∀ u < s.size, ∃ a : Fin kH, s.label u = some (embH a)) →
      ∃ (kC : ℕ) (embC : Fin kC → Fin kAll), Injective embC ∧ ∃ (opsC : List (LcwOp kC)),
        (∀ u < s.size, ∀ c : Fin kC, s.label u ≠ some (embC c)) ∧
        (LcwState.run opsC).size = szM e ∧
        ∀ j₁ < szM e, ∀ j₂ < szM e,
          (LcwState.run opsC).adj j₁ j₂ ↔ adjM e j₁ j₂) :
    ∀ (opsH : List (LcwOp kH)) {sH : LcwState kH} {s : LcwState kAll}
      {bucket localIdx : ℕ → ℕ},
      (∀ e < sH.size, (sH.label e).isSome) →
      SubstBuildInv embH szM adjM sH s bucket localIdx →
      ∃ (allOps : List (LcwOp kAll)) (bucket' localIdx' : ℕ → ℕ),
        SubstBuildInv embH szM adjM (opsH.foldl LcwState.step sH)
          (allOps.foldl LcwState.step s) bucket' localIdx' := by
  intro opsH
  induction opsH with
  | nil => exact fun _ inv ↦ ⟨[], _, _, inv⟩
  | cons op rest ih =>
      intro sH s bucket localIdx hsH_lbl inv
      have hstep_mod : ∀ l : Fin kH, op = .intro l →
          ∃ (kC : ℕ) (embC : Fin kC → Fin kAll), Injective embC ∧ ∃ (opsC : List (LcwOp kC)),
            (∀ u < s.size, ∀ c : Fin kC, s.label u ≠ some (embC c)) ∧
            (LcwState.run opsC).size = szM sH.size ∧
            ∀ j₁ < szM sH.size, ∀ j₂ < szM sH.size,
              (LcwState.run opsC).adj j₁ j₂ ↔ adjM sH.size j₁ j₂ := by
        intro _ _
        refine hmod sH.size s inv.sz_eq (fun u hu ↦ ?_)
        have hb_lt := (inv.rev_spec u hu).1
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hsH_lbl (bucket u) hb_lt)
        exact ⟨a, by rw [inv.lbl_eq u hu, ha]; rfl⟩
      obtain ⟨stepOps, b₁, l₁, inv₁⟩ :=
        subst_build_step embH hembH szM adjM op inv hstep_mod
      obtain ⟨restOps, b₂, l₂, inv₂⟩ := ih (label_isSome_step' hsH_lbl op) inv₁
      refine ⟨stepOps ++ restOps, b₂, l₂, ?_⟩
      simpa only [List.foldl_cons, List.foldl_append] using inv₂

private theorem subst_iso_of_buildInv {I : Type*} {W : I → Type*}
    {H : SimpleGraph I} {Gs : ∀ i, SimpleGraph (W i)}
    {kH kAll : ℕ} {embH : Fin kH → Fin kAll}
    {szM : ℕ → ℕ} {adjM : ℕ → ℕ → ℕ → Prop}
    (hadjM_symm : ∀ e j₁ j₂, adjM e j₁ j₂ → adjM e j₂ j₁)
    (hadjM_irrefl : ∀ e j, ¬ adjM e j j)
    {opsH : List (LcwOp kH)} (isoH : lcwGraph opsH ≃g H)
    (isoM : ∀ e : Fin (LcwState.run opsH).size,
      ({ Adj := fun j₁ j₂ : Fin (szM e.1) ↦ adjM e.1 j₁.1 j₂.1
         symm := ⟨fun _ _ h ↦ hadjM_symm e.1 _ _ h⟩
         loopless := ⟨fun j h ↦ hadjM_irrefl e.1 j.1 h⟩ } : SimpleGraph (Fin (szM e.1))) ≃g
      Gs (isoH e))
    {allOps : List (LcwOp kAll)} {bucket localIdx : ℕ → ℕ}
    (inv : SubstBuildInv embH szM adjM (LcwState.run opsH) (LcwState.run allOps) bucket localIdx) :
    Nonempty (lcwGraph allOps ≃g H.subst Gs) := by
  let sH := LcwState.run opsH
  let s := LcwState.run allOps
  let toFun : Fin s.size → Σ i : I, W i := fun u ↦
    have hrev := inv.rev_spec u.1 u.2
    let e : Fin sH.size := ⟨bucket u.1, hrev.1⟩
    ⟨isoH e, isoM e ⟨localIdx u.1, hrev.2.1⟩⟩
  have hinj : Injective toFun := by
    intro u v huv
    have hrev_u := inv.rev_spec u.1 u.2
    have hrev_v := inv.rev_spec v.1 v.2
    have heq1 : isoH ⟨bucket u.1, hrev_u.1⟩ = isoH ⟨bucket v.1, hrev_v.1⟩ :=
      congrArg Sigma.fst huv
    have he_eq : (⟨bucket u.1, hrev_u.1⟩ : Fin sH.size) = ⟨bucket v.1, hrev_v.1⟩ :=
      isoH.injective heq1
    have hbuck_eq : bucket u.1 = bucket v.1 := congrArg Fin.val he_eq
    have hgen : ∀ (ev : Fin sH.size) (hev : (⟨bucket u.1, hrev_u.1⟩ : Fin sH.size) = ev)
        (jv : Fin (szM ev.1)),
        HEq ((isoM ⟨bucket u.1, hrev_u.1⟩) ⟨localIdx u.1, hrev_u.2.1⟩) ((isoM ev) jv) →
        localIdx u.1 = jv.1 := by
      rintro _ rfl jv hheq
      exact congrArg Fin.val ((isoM _).injective (eq_of_heq hheq))
    have hloc_eq : localIdx u.1 = localIdx v.1 :=
      hgen ⟨bucket v.1, hrev_v.1⟩ he_eq ⟨localIdx v.1, hrev_v.2.1⟩
        ((Sigma.mk.inj_iff.mp huv).2)
    exact Fin.ext (hrev_u.2.2.trans (by rw [hbuck_eq, hloc_eq]; exact hrev_v.2.2.symm))
  have hsurj : Surjective toFun := by
    rintro ⟨i, w⟩
    let e := isoH.symm i
    let j := (isoM e).symm (by simpa [e] using w)
    let u : Fin s.size := ⟨substOffset szM e.1 + j.1, inv.sz_eq ▸ substOffset_lt_of_lt e.2 j.2⟩
    refine ⟨u, ?_⟩
    have hloc := inv.loc_spec e.1 e.2 j.1 j.2
    have hbuck : (⟨bucket u.1, (inv.rev_spec u.1 u.2).1⟩ : Fin sH.size) = e :=
      Fin.ext hloc.1
    have hgen : ∀ (eu : Fin sH.size) (heu : eu = e) (ju : Fin (szM eu.1)),
        ju.1 = j.1 → (⟨isoH eu, (isoM eu) ju⟩ : Σ i : I, W i) = ⟨i, w⟩ := by
      rintro _ rfl ju hj_eq
      have hj : ju = j := Fin.ext hj_eq
      subst hj
      simp [e, j]
    exact hgen _ hbuck _ hloc.2
  let eqV : Fin s.size ≃ Σ i : I, W i := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
  refine ⟨{ toEquiv := eqV, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  change (H.subst Gs).Adj (toFun u) (toFun v) ↔ (lcwGraph allOps).Adj u v
  rw [lcwGraph_adj, inv.adj_iff u.1 u.2 v.1 v.2]
  dsimp only [toFun]
  have hrev_u := inv.rev_spec u.1 u.2
  have hrev_v := inv.rev_spec v.1 v.2
  by_cases hbuck : bucket u.1 = bucket v.1
  · have hgen : ∀ (ev : Fin sH.size) (hev : (⟨bucket u.1, hrev_u.1⟩ : Fin sH.size) = ev)
        (jv : Fin (szM ev.1)),
        jv.1 = localIdx v.1 →
        ((H.subst Gs).Adj ⟨isoH ⟨bucket u.1, hrev_u.1⟩,
            (isoM ⟨bucket u.1, hrev_u.1⟩) ⟨localIdx u.1, hrev_u.2.1⟩⟩
          ⟨isoH ev, (isoM ev) jv⟩ ↔
          adjM (bucket u.1) (localIdx u.1) jv.1) := by
      rintro _ rfl jv _
      rw [subst_adj_mk_same]
      exact (isoM _).map_rel_iff
    rw [hgen ⟨bucket v.1, hrev_v.1⟩ (Fin.ext hbuck) ⟨localIdx v.1, hrev_v.2.1⟩ rfl]
    simp [hbuck]
  · have hi_ne : isoH ⟨bucket u.1, hrev_u.1⟩ ≠ isoH ⟨bucket v.1, hrev_v.1⟩ :=
      fun h ↦ hbuck (congrArg Fin.val (isoH.injective h))
    have hadj_isoH : H.Adj (isoH ⟨bucket u.1, hrev_u.1⟩) (isoH ⟨bucket v.1, hrev_v.1⟩) ↔
        (LcwState.run opsH).adj (bucket u.1) (bucket v.1) := isoH.map_rel_iff
    rw [subst_adj_mk_of_ne hi_ne, hadj_isoH]
    simp [hbuck]

/-- **General inflation bound (`HasLinearCliqueWidth` form)**: inflating `H` (`kH` labels) by
modules `Gs i` (`kM` labels each) yields a graph of linear clique-width at most `kH + kM`. -/
theorem hasLinearCliqueWidth_subst {I : Type*} {W : I → Type*}
    {H : SimpleGraph I} {Gs : ∀ i, SimpleGraph (W i)} {kH kM : ℕ}
    (hH : H.HasLinearCliqueWidth kH) (hGs : ∀ i, (Gs i).HasLinearCliqueWidth kM) :
    (H.subst Gs).HasLinearCliqueWidth (kH + kM) := by
  classical
  obtain ⟨opsH, ⟨isoH⟩⟩ := hH
  let nH := (LcwState.run opsH).size
  have hexM : ∀ e : Fin nH, ∃ ops : List (LcwOp kM), Nonempty (lcwGraph ops ≃g Gs (isoH e)) :=
    fun e ↦ hGs (isoH e)
  let opsM_idx : ℕ → List (LcwOp kM) := fun u ↦
    if hu : u < nH then Classical.choose (hexM ⟨u, hu⟩) else []
  have isoM : ∀ e : Fin nH, lcwGraph (opsM_idx e.1) ≃g Gs (isoH e) := fun e ↦ by
    have h1 : opsM_idx e.1 = Classical.choose (hexM e) := by
      simp only [opsM_idx, e.2, ↓reduceDIte]
    exact h1 ▸ Classical.choice (Classical.choose_spec (hexM e))
  let szM : ℕ → ℕ := fun e ↦ (LcwState.run (opsM_idx e)).size
  let adjM : ℕ → ℕ → ℕ → Prop := fun e j₁ j₂ ↦ (LcwState.run (opsM_idx e)).adj j₁ j₂
  have hadjM_symm : ∀ e j₁ j₂, adjM e j₁ j₂ → adjM e j₂ j₁ := fun e ↦
    (LcwState.isWellFormed_run (opsM_idx e)).1.symm
  have hadjM_irrefl : ∀ e j, ¬ adjM e j j := fun e ↦
    (LcwState.isWellFormed_run (opsM_idx e)).2.1.irrefl
  have inv₀ : SubstBuildInv (Fin.castAdd kM) szM adjM (LcwState.empty kH)
      (LcwState.empty (kH + kM)) (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨LcwState.isWellFormed_empty kH, LcwState.isWellFormed_empty (kH + kM), rfl,
      fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  have hinjHM : Injective (Fin.natAdd kH : Fin kM → Fin (kH + kM)) := fun a b h ↦ by
    ext; have := congrArg Fin.val h; simp at this; omega
  have hdisjHM : ∀ (a : Fin kH) (b : Fin kM), Fin.castAdd kM a ≠ Fin.natAdd kH b := fun a b h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  obtain ⟨allOps, _, _, inv_fin⟩ :=
    subst_build_foldl (Fin.castAdd kM) (Fin.castAdd_injective kH kM) szM adjM
      (fun e s _ hs ↦ ⟨kM, Fin.natAdd kH, hinjHM, opsM_idx e,
        fun u hu c h ↦ by
          obtain ⟨a, ha⟩ := hs u hu
          rw [ha, Option.some.injEq] at h
          exact hdisjHM a c h,
        rfl, fun _ _ _ _ ↦ Iff.rfl⟩)
      opsH (fun _ h ↦ by simp at h) inv₀
  exact ⟨allOps, subst_iso_of_buildInv hadjM_symm hadjM_irrefl isoH isoM inv_fin⟩

/-- **Proposition 3.2**: for any inflation `H.subst Gs`,
`lcw(H.subst Gs) ≤ lcw(H) + sup_i lcw(Gs i)`. -/
theorem prop_lcw_inflation {I : Type*} [Fintype I] {W : I → Type*} [∀ i, Finite (W i)]
    (H : SimpleGraph I) (Gs : ∀ i, SimpleGraph (W i)) :
    (H.subst Gs).linearCliqueWidth ≤
      H.linearCliqueWidth + Finset.univ.sup (fun i ↦ (Gs i).linearCliqueWidth) := by
  rw [linearCliqueWidth_le_iff]
  refine hasLinearCliqueWidth_subst (hasLinearCliqueWidth_linearCliqueWidth H) fun i ↦ ?_
  exact (hasLinearCliqueWidth_linearCliqueWidth (Gs i)).mono
    (Finset.le_sup (Finset.mem_univ i))

/-! ### Proposition 3.3: Complete and anti-complete inflation bound (`prop:lcw:inflation:comp`) -/

private theorem hasLinearCliqueWidth_subst_top {I : Type*} [Finite I] {W : I → Type*}
    {Gs : ∀ i, SimpleGraph (W i)} {kM : ℕ}
    (hGs : ∀ i, (Gs i).HasLinearCliqueWidth kM) :
    ((⊤ : SimpleGraph I).subst Gs).HasLinearCliqueWidth (kM + 1) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  have hexM : ∀ i : I, ∃ ops : List (LcwOp kM), Nonempty (lcwGraph ops ≃g Gs i) := hGs
  let opsM : I → List (LcwOp kM) := fun i ↦ Classical.choose (hexM i)
  have isoM : ∀ i : I, lcwGraph (opsM i) ≃g Gs i := fun i ↦
    Classical.choice (Classical.choose_spec (hexM i))
  have hsucc0 : ∀ c : Fin kM, c.succ ≠ (0 : Fin (kM + 1)) := Fin.succ_ne_zero
  have hgen : ∀ (L : List I), L.Nodup →
      ∃ (opsL : List (LcwOp (kM + 1)))
        (isoL : lcwGraph opsL ≃g
          ((⊤ : SimpleGraph I).induce {i | i ∈ L}).subst (fun x : {i | i ∈ L} ↦ Gs x.1)),
        ∀ u < (LcwState.run opsL).size, (LcwState.run opsL).label u = some 0 := by
    intro L
    induction L with
    | nil =>
        intro _
        let eq0 : Fin (LcwState.run ([] : List (LcwOp (kM + 1)))).size ≃
            Σ x : {i | i ∈ ([] : List I)}, W x.1 :=
          { toFun := fun a ↦ Fin.elim0 a
            invFun := fun x ↦ False.elim (by simpa using x.1.2)
            left_inv := fun a ↦ Fin.elim0 a
            right_inv := fun x ↦ False.elim (by simpa using x.1.2) }
        exact ⟨[], { toEquiv := eq0, map_rel_iff' := fun {a} ↦ Fin.elim0 a },
          fun _ h ↦ by simp at h⟩
    | cons i rest ih =>
        intro hnodup
        rw [List.nodup_cons] at hnodup
        obtain ⟨opsR, isoR, hlblR⟩ := ih hnodup.2
        let sR := LcwState.run opsR
        have hwfR : sR.IsWellFormed := LcwState.isWellFormed_run opsR
        have hdisjR : ∀ u < sR.size, ∀ c : Fin kM, sR.label u ≠ some c.succ := by
          intro u hu c h
          rw [hlblR u hu] at h
          exact hsucc0 c (Option.some.inj h).symm
        let p1 := (opsM i).map (LcwOp.mapLabels Fin.succ (Fin.succ_injective kM))
        let p2 := joinAllTo Fin.succ (0 : Fin (kM + 1)) hsucc0
        let p3 := relabelAllTo Fin.succ (0 : Fin (kM + 1))
        obtain ⟨h1sz, h1lbl0, h1lblM, h1adj0, h1cross, h1adjM⟩ :=
          foldl_mapLabels_append Fin.succ (Fin.succ_injective kM) (opsM i) sR hwfR hdisjR
        let s1 := p1.foldl LcwState.step sR
        let s2 := p2.foldl LcwState.step s1
        let s3 := p3.foldl LcwState.step s2
        obtain ⟨h2sz, h2lbl, h2adj⟩ := foldl_joinAllTo Fin.succ 0 hsucc0 s1
        obtain ⟨h3sz, h3adj, h3keep, h3hit⟩ :=
          foldl_relabelAllTo Fin.succ (Fin.succ_injective kM) 0 s2
        let allOps := opsR ++ p1 ++ p2 ++ p3
        have hall_eq : LcwState.run allOps = s3 := by
          change (opsR ++ p1 ++ p2 ++ p3).foldl LcwState.step (LcwState.empty (kM + 1)) = s3
          simp only [s3, s2, s1, List.foldl_append]
          rfl
        have hsz3 : (LcwState.run allOps).size = sR.size + (LcwState.run (opsM i)).size := by
          rw [hall_eq, h3sz, h2sz, h1sz]
        refine ⟨allOps, ?_, ?_⟩
        · let toSum : Fin (LcwState.run allOps).size →
              Fin sR.size ⊕ Fin (LcwState.run (opsM i)).size := fun u ↦
            if hu : u.1 < sR.size then .inl ⟨u.1, hu⟩
            else .inr ⟨u.1 - sR.size, by
              have hlt : u.1 < sR.size + (LcwState.run (opsM i)).size := hsz3 ▸ u.2
              omega⟩
          let fromSum : Fin sR.size ⊕ Fin (LcwState.run (opsM i)).size →
              Fin (LcwState.run allOps).size :=
            Sum.elim (fun u ↦ ⟨u.1, by rw [hsz3]; omega⟩)
              (fun j ↦ ⟨sR.size + j.1, by rw [hsz3]; omega⟩)
          let eqSum : Fin (LcwState.run allOps).size ≃
              Fin sR.size ⊕ Fin (LcwState.run (opsM i)).size :=
            { toFun := toSum
              invFun := fromSum
              left_inv := fun u ↦ by
                dsimp only [toSum, fromSum]
                split_ifs with hu
                · rfl
                · ext; simp; omega
              right_inv := fun x ↦ by
                rcases x with u | j
                · simp [toSum, fromSum, u.2]
                · simp [toSum, fromSum] }
          let eqTarget : (Σ x : {x | x ∈ rest}, W x.1) ⊕ W i ≃
              Σ x : {x | x ∈ i :: rest}, W x.1 :=
            { toFun := Sum.elim
                (fun p ↦ ⟨⟨p.1.1, List.mem_cons_of_mem _ p.1.2⟩, p.2⟩)
                (fun w ↦ ⟨⟨i, List.mem_cons_self⟩, w⟩)
              invFun := fun p ↦
                if h : p.1.1 = i then .inr (h ▸ p.2)
                else .inl ⟨⟨p.1.1, (List.mem_cons.mp p.1.2).resolve_left h⟩, p.2⟩
              left_inv := fun x ↦ by
                rcases x with ⟨⟨x, hx⟩, w⟩ | w
                · have hne : x ≠ i := fun h ↦ hnodup.1 (h ▸ hx)
                  simp [hne]
                · simp
              right_inv := fun p ↦ by
                rcases p with ⟨⟨x, hx⟩, w⟩
                by_cases hxi : x = i
                · subst hxi; simp
                · simp [hxi] }
          let eqAll : Fin (LcwState.run allOps).size ≃ Σ x : {x | x ∈ i :: rest}, W x.1 :=
            eqSum.trans ((isoR.toEquiv.sumCongr (isoM i).toEquiv).trans eqTarget)
          refine { toEquiv := eqAll, map_rel_iff' := fun {a b} ↦ ?_ }
          change (((⊤ : SimpleGraph I).induce {x | x ∈ i :: rest}).subst
              (fun x : {x | x ∈ i :: rest} ↦ Gs x.1)).Adj (eqAll a) (eqAll b) ↔
            (lcwGraph allOps).Adj a b
          have hall_adj : (lcwGraph allOps).Adj a b ↔ s2.adj a.1 b.1 := by
            rw [lcwGraph_adj]
            exact (congrArg (fun st ↦ st.adj a.1 b.1) hall_eq).to_iff.trans (h3adj a.1 b.1)
          rw [hall_adj]
          symm
          rcases ha_eq : eqSum a with u₁ | j₁ <;> rcases hb_eq : eqSum b with u₂ | j₂
          · have ha : a = eqSum.symm (.inl u₁) := eqSum.injective (by simp [ha_eq])
            have hb : b = eqSum.symm (.inl u₂) := eqSum.injective (by simp [hb_eq])
            subst ha; subst hb
            have hsu : s1.label u₁.1 = some 0 := (h1lbl0 u₁.1 u₁.2).trans (hlblR u₁.1 u₁.2)
            have hsv : s1.label u₂.1 = some 0 := (h1lbl0 u₂.1 u₂.2).trans (hlblR u₂.1 u₂.2)
            have h2u : s2.adj u₁.1 u₂.1 ↔ sR.adj u₁.1 u₂.1 := by
              change (p2.foldl LcwState.step s1).adj u₁.1 u₂.1 ↔ _
              rw [h2adj u₁.1 u₂.1]
              simp only [hsu, hsv, Option.some.injEq, (hsucc0 _).symm, exists_false,
                false_and, and_false, or_false]
              exact h1adj0 u₁.1 u₁.2 u₂.1 u₂.2
            change s2.adj u₁.1 u₂.1 ↔ _
            rw [h2u]
            have hadjR : (lcwGraph opsR).Adj u₁ u₂ ↔
                (((⊤ : SimpleGraph I).induce {x | x ∈ rest}).subst
                  (fun x : {x | x ∈ rest} ↦ Gs x.1)).Adj (isoR u₁) (isoR u₂) :=
              isoR.map_rel_iff.symm
            rw [lcwGraph_adj] at hadjR
            rw [hadjR]
            simp only [eqAll, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
              Sum.map_inl, eqTarget, Equiv.coe_fn_mk, Sum.elim_inl]
            rcases isoR u₁ with ⟨⟨x₁, hx₁⟩, w₁⟩
            rcases isoR u₂ with ⟨⟨x₂, hx₂⟩, w₂⟩
            by_cases hx12 : x₁ = x₂
            · subst hx12
              simp [subst_adj_mk_same]
            · have hne1 : (⟨x₁, hx₁⟩ : {x | x ∈ rest}) ≠ ⟨x₂, hx₂⟩ :=
                fun h ↦ hx12 (congrArg Subtype.val h)
              have hne2 : (⟨x₁, List.mem_cons_of_mem _ hx₁⟩ : {x | x ∈ i :: rest}) ≠
                  ⟨x₂, List.mem_cons_of_mem _ hx₂⟩ := fun h ↦ hx12 (congrArg Subtype.val h)
              simp [subst_adj_mk_of_ne hne1, subst_adj_mk_of_ne hne2, hx12]
          · have ha : a = eqSum.symm (.inl u₁) := eqSum.injective (by simp [ha_eq])
            have hb : b = eqSum.symm (.inr j₂) := eqSum.injective (by simp [hb_eq])
            subst ha; subst hb
            obtain ⟨c₂, hc₂⟩ := Option.isSome_iff_exists.mp (label_isSome_run (opsM i) j₂.1 j₂.2)
            have hsu : s1.label u₁.1 = some 0 := (h1lbl0 u₁.1 u₁.2).trans (hlblR u₁.1 u₁.2)
            have hsv : s1.label (sR.size + j₂.1) = some c₂.succ := by
              rw [h1lblM j₂.1 j₂.2, hc₂]; rfl
            have h2u : s2.adj u₁.1 (sR.size + j₂.1) :=
              (h2adj u₁.1 (sR.size + j₂.1)).mpr (Or.inr (Or.inr ⟨hsu, c₂, hsv⟩))
            change s2.adj u₁.1 (sR.size + j₂.1) ↔ _
            simp only [h2u, true_iff, eqAll, Equiv.trans_apply, Equiv.apply_symm_apply,
              Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, eqTarget, Equiv.coe_fn_mk,
              Sum.elim_inl, Sum.elim_inr]
            rcases isoR u₁ with ⟨⟨x₁, hx₁⟩, w₁⟩
            have hne1 : x₁ ≠ i := fun h ↦ hnodup.1 (h ▸ hx₁)
            have hne2 : (⟨x₁, List.mem_cons_of_mem _ hx₁⟩ : {x | x ∈ i :: rest}) ≠
                ⟨i, List.mem_cons_self⟩ := fun h ↦ hne1 (congrArg Subtype.val h)
            simp [subst_adj_mk_of_ne hne2, hne1]
          · have ha : a = eqSum.symm (.inr j₁) := eqSum.injective (by simp [ha_eq])
            have hb : b = eqSum.symm (.inl u₂) := eqSum.injective (by simp [hb_eq])
            subst ha; subst hb
            obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp (label_isSome_run (opsM i) j₁.1 j₁.2)
            have hsu : s1.label (sR.size + j₁.1) = some c₁.succ := by
              rw [h1lblM j₁.1 j₁.2, hc₁]; rfl
            have hsv : s1.label u₂.1 = some 0 := (h1lbl0 u₂.1 u₂.2).trans (hlblR u₂.1 u₂.2)
            have h2u : s2.adj (sR.size + j₁.1) u₂.1 :=
              (h2adj (sR.size + j₁.1) u₂.1).mpr (Or.inr (Or.inl ⟨⟨c₁, hsu⟩, hsv⟩))
            change s2.adj (sR.size + j₁.1) u₂.1 ↔ _
            simp only [h2u, true_iff, eqAll, Equiv.trans_apply, Equiv.apply_symm_apply,
              Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, eqTarget, Equiv.coe_fn_mk,
              Sum.elim_inl, Sum.elim_inr]
            rcases isoR u₂ with ⟨⟨x₂, hx₂⟩, w₂⟩
            have hne2 : i ≠ x₂ := fun h ↦ hnodup.1 (h.symm ▸ hx₂)
            have hne1 : (⟨i, List.mem_cons_self⟩ : {x | x ∈ i :: rest}) ≠
                ⟨x₂, List.mem_cons_of_mem _ hx₂⟩ := fun h ↦ hne2 (congrArg Subtype.val h)
            simp [subst_adj_mk_of_ne hne1, hne2]
          · have ha : a = eqSum.symm (.inr j₁) := eqSum.injective (by simp [ha_eq])
            have hb : b = eqSum.symm (.inr j₂) := eqSum.injective (by simp [hb_eq])
            subst ha; subst hb
            obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp (label_isSome_run (opsM i) j₁.1 j₁.2)
            obtain ⟨c₂, hc₂⟩ := Option.isSome_iff_exists.mp (label_isSome_run (opsM i) j₂.1 j₂.2)
            have hsu : s1.label (sR.size + j₁.1) = some c₁.succ := by
              rw [h1lblM j₁.1 j₁.2, hc₁]; rfl
            have hsv : s1.label (sR.size + j₂.1) = some c₂.succ := by
              rw [h1lblM j₂.1 j₂.2, hc₂]; rfl
            have h2u : s2.adj (sR.size + j₁.1) (sR.size + j₂.1) ↔
                (LcwState.run (opsM i)).adj j₁.1 j₂.1 := by
              change (p2.foldl LcwState.step s1).adj (sR.size + j₁.1) (sR.size + j₂.1) ↔ _
              rw [h2adj (sR.size + j₁.1) (sR.size + j₂.1)]
              simp only [hsu, hsv, Option.some.injEq, hsucc0, and_false, false_and, or_false]
              exact h1adjM j₁.1 j₁.2 j₂.1 j₂.2
            change s2.adj (sR.size + j₁.1) (sR.size + j₂.1) ↔ _
            rw [h2u]
            simp only [eqAll, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
              Sum.map_inr, eqTarget, Equiv.coe_fn_mk, Sum.elim_inr, subst_adj_mk_same]
            have hadjM : (lcwGraph (opsM i)).Adj j₁ j₂ ↔ (Gs i).Adj (isoM i j₁) (isoM i j₂) :=
              (isoM i).map_rel_iff.symm
            rw [lcwGraph_adj] at hadjM
            exact hadjM
        · intro u hu
          rw [hall_eq] at hu ⊢
          rw [h3sz, h2sz, h1sz] at hu
          by_cases hlt : u < sR.size
          · have hs2u : s2.label u = some 0 :=
              (h2lbl u).trans ((h1lbl0 u hlt).trans (hlblR u hlt))
            exact (h3keep u (fun c h ↦ by
              rw [hs2u] at h; exact hsucc0 c (Option.some.inj h).symm)).trans hs2u
          · have hj : u - sR.size < (LcwState.run (opsM i)).size := by omega
            have heq : sR.size + (u - sR.size) = u := by omega
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (label_isSome_run (opsM i) _ hj)
            have hs2u : s2.label u = some c.succ := by
              rw [h2lbl u, ← heq, h1lblM (u - sR.size) hj, hc]; rfl
            exact h3hit u c hs2u
  obtain ⟨opsAll, isoAll, _⟩ := hgen Finset.univ.toList (Finset.nodup_toList Finset.univ)
  have hall : ∀ x : I, x ∈ Finset.univ.toList :=
    fun x ↦ Finset.mem_toList.mpr (Finset.mem_univ x)
  let eqAll : (Σ x : {i | i ∈ Finset.univ.toList}, W x.1) ≃ Σ i : I, W i :=
    { toFun := fun p ↦ ⟨p.1.1, p.2⟩
      invFun := fun p ↦ ⟨⟨p.1, hall p.1⟩, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨opsAll, ⟨isoAll.trans { toEquiv := eqAll, map_rel_iff' := fun {a b} ↦ ?_ }⟩⟩
  rcases a with ⟨⟨x₁, hx₁⟩, w₁⟩
  rcases b with ⟨⟨x₂, hx₂⟩, w₂⟩
  by_cases hx12 : x₁ = x₂
  · subst hx12
    simp [eqAll, subst_adj_mk_same]
  · have hsub : (⟨x₁, hx₁⟩ : {i | i ∈ Finset.univ.toList}) ≠ ⟨x₂, hx₂⟩ :=
      fun h ↦ hx12 (congrArg Subtype.val h)
    simp [eqAll, subst_adj_mk_of_ne hsub, subst_adj_mk_of_ne hx12, hx12]

/-- **Proposition 3.3**: if `H` is complete or anti-complete,
then `lcw(H.subst Gs) ≤ 1 + sup_i lcw(Gs i)`. -/
theorem prop_lcw_inflation_comp {I : Type*} [Fintype I] {W : I → Type*} [∀ i, Finite (W i)]
    (H : SimpleGraph I) (hH : H = ⊤ ∨ H = ⊥) (Gs : ∀ i, SimpleGraph (W i)) :
    (H.subst Gs).linearCliqueWidth ≤
      1 + Finset.univ.sup (fun i ↦ (Gs i).linearCliqueWidth) := by
  let kM := Finset.univ.sup (fun i ↦ (Gs i).linearCliqueWidth)
  have hGs : ∀ i, (Gs i).HasLinearCliqueWidth kM := fun i ↦
    (hasLinearCliqueWidth_linearCliqueWidth (Gs i)).mono (Finset.le_sup (Finset.mem_univ i))
  rw [linearCliqueWidth_le_iff]
  rcases hH with rfl | rfl
  · rw [Nat.add_comm 1 kM]
    exact hasLinearCliqueWidth_subst_top hGs
  · have hbot : (⊥ : SimpleGraph I).HasLinearCliqueWidth 1 := by
      rw [← linearCliqueWidth_le_iff]
      exact linearCliqueWidth_bot_le
    exact hasLinearCliqueWidth_subst hbot hGs

/-! ### Proposition 3.4: Vertex-initial reordering (`prop:lcw:reorder`) -/

private def reorderPos (idx u : ℕ) : ℕ :=
  if u = idx then 0 else if u < idx then u + 1 else u

private theorem reorderPos_injective (idx : ℕ) : Injective (reorderPos idx) := by
  intro a b h
  dsimp only [reorderPos] at h
  split_ifs at h with ha1 ha2 hb1 hb2 hb1 hb2 <;> omega

private theorem reorderPos_ne_zero {idx u : ℕ} (hu : u ≠ idx) : reorderPos idx u ≠ 0 := by
  dsimp only [reorderPos]; split_ifs <;> omega

private theorem reorderPos_lt_succ {idx u n : ℕ} (hu : u < n) : reorderPos idx u < n + 1 := by
  dsimp only [reorderPos]; split_ifs <;> omega

private theorem reorderPos_lt_of_lt {idx u n : ℕ} (hidx : idx < n) (hu : u < n) :
    reorderPos idx u < n := by
  dsimp only [reorderPos]; split_ifs <;> omega

private structure ReorderInv {k : ℕ} (idx : ℕ) (s₀ : LcwState k) (s : LcwState (k + 1)) :
    Prop where
  wf₀ : s₀.IsWellFormed
  wf : s.IsWellFormed
  sz_eq : s.size = if idx < s₀.size then s₀.size else s₀.size + 1
  lbl0 : s.label 0 = some (Fin.last k)
  lbl_eq : ∀ u < s₀.size, u ≠ idx → s.label (reorderPos idx u) = (s₀.label u).map Fin.castSucc
  adj_iff : ∀ u < s₀.size, ∀ w < s₀.size,
    s.adj (reorderPos idx u) (reorderPos idx w) ↔ s₀.adj u w
  iso0_before : s₀.size ≤ idx → ∀ u, ¬ s.adj u 0 ∧ ¬ s.adj 0 u

private def reorderJoinOps {k : ℕ} (s₀ : LcwState k) (idx : ℕ)
    (a b : Fin k) (hne : a ≠ b) : List (LcwOp (k + 1)) :=
  let j0 := LcwOp.join (Fin.castSucc a) (Fin.castSucc b) ((Fin.castSucc_injective k).ne hne)
  if s₀.label idx = some a then
    [j0, LcwOp.join (Fin.last k) (Fin.castSucc b) (Fin.castSucc_ne_last b).symm]
  else if s₀.label idx = some b then
    [j0, LcwOp.join (Fin.last k) (Fin.castSucc a) (Fin.castSucc_ne_last a).symm]
  else
    [j0]

private theorem foldl_reorderJoinOps_size {k : ℕ} (s₀ : LcwState k) (idx : ℕ)
    (a b : Fin k) (hne : a ≠ b) (s : LcwState (k + 1)) :
    ((reorderJoinOps s₀ idx a b hne).foldl LcwState.step s).size = s.size := by
  dsimp only [reorderJoinOps]
  split_ifs <;> rfl

private theorem foldl_reorderJoinOps_label {k : ℕ} (s₀ : LcwState k) (idx : ℕ)
    (a b : Fin k) (hne : a ≠ b) (s : LcwState (k + 1)) (u : ℕ) :
    ((reorderJoinOps s₀ idx a b hne).foldl LcwState.step s).label u = s.label u := by
  dsimp only [reorderJoinOps]
  split_ifs <;> rfl

private theorem foldl_reorderJoinOps_adj {k : ℕ} (s₀ : LcwState k) (idx : ℕ)
    (a b : Fin k) (hne : a ≠ b) (s : LcwState (k + 1)) (u w : ℕ) :
    ((reorderJoinOps s₀ idx a b hne).foldl LcwState.step s).adj u w ↔
      s.adj u w ∨
      (s.label u = some (Fin.castSucc a) ∧ s.label w = some (Fin.castSucc b)) ∨
      (s.label u = some (Fin.castSucc b) ∧ s.label w = some (Fin.castSucc a)) ∨
      (s₀.label idx = some a ∧
        ((s.label u = some (Fin.last k) ∧ s.label w = some (Fin.castSucc b)) ∨
         (s.label u = some (Fin.castSucc b) ∧ s.label w = some (Fin.last k)))) ∨
      (s₀.label idx = some b ∧
        ((s.label u = some (Fin.last k) ∧ s.label w = some (Fin.castSucc a)) ∨
         (s.label u = some (Fin.castSucc a) ∧ s.label w = some (Fin.last k)))) := by
  dsimp only [reorderJoinOps]
  split_ifs with h1 h2
  · have hnab : some a ≠ some b := by simp [hne]
    simp only [List.foldl_cons, List.foldl_nil, LcwState.step_join, h1, hnab,
      true_and, false_and, or_false]
    tauto
  · have hnba : some b ≠ some a := by simp [hne.symm]
    simp only [List.foldl_cons, List.foldl_nil, LcwState.step_join, h2, hnba,
      true_and, false_and, false_or]
    tauto
  · simp only [List.foldl_cons, List.foldl_nil, LcwState.step_join, h1, h2,
      false_and, or_false]

private theorem reorder_step {k : ℕ} (idx : ℕ) (op : LcwOp k)
    {s₀ : LcwState k} {s : LcwState (k + 1)} (inv : ReorderInv idx s₀ s) :
    ∃ stepOps : List (LcwOp (k + 1)),
      ReorderInv idx (s₀.step op) (stepOps.foldl LcwState.step s) := by
  cases op with
  | intro l =>
      have hs₀_sz : (s₀.step (.intro l)).size = s₀.size + 1 := rfl
      have hs₀_adj : ∀ u w, (s₀.step (.intro l)).adj u w ↔ s₀.adj u w := fun _ _ ↦ Iff.rfl
      by_cases heq : s₀.size = idx
      · refine ⟨[], ?_⟩
        simp only [List.foldl_nil]
        refine ⟨inv.wf₀.step _, inv.wf, ?_, inv.lbl0, ?_, ?_, ?_⟩
        · rw [hs₀_sz, inv.sz_eq]
          split_ifs with c1 c2 c2 <;> omega
        · intro u hu hne
          rw [hs₀_sz] at hu
          have hult : u < s₀.size := by omega
          have hne' : u ≠ s₀.size := by omega
          simp only [LcwState.step_intro, Function.update_apply, hne', ↓reduceIte]
          exact inv.lbl_eq u hult hne
        · intro u hu w hw_lt
          rw [hs₀_sz] at hu hw_lt
          rw [hs₀_adj]
          have hiso0 := inv.iso0_before (by omega)
          rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hult | rfl <;>
            rcases Nat.lt_succ_iff_lt_or_eq.mp hw_lt with hwlt | rfl
          · exact inv.adj_iff u hult w hwlt
          · have h0 : reorderPos idx s₀.size = 0 := by simp [reorderPos, heq]
            rw [h0]
            exact ⟨fun h ↦ ((hiso0 _).1 h).elim,
              fun h ↦ (Nat.lt_irrefl _ (inv.wf₀.2.2.2 _ _ h).2).elim⟩
          · have h0 : reorderPos idx s₀.size = 0 := by simp [reorderPos, heq]
            rw [h0]
            exact ⟨fun h ↦ ((hiso0 _).2 h).elim,
              fun h ↦ (Nat.lt_irrefl _ (inv.wf₀.2.2.2 _ _ h).1).elim⟩
          · exact ⟨fun h ↦ (inv.wf.2.1.irrefl _ h).elim,
              fun h ↦ (inv.wf₀.2.1.irrefl _ h).elim⟩
        · intro hle
          rw [hs₀_sz] at hle
          omega
      · let s' := s.step (.intro (Fin.castSucc l))
        have hs'_sz : s'.size = s.size + 1 := rfl
        have hs'_adj : ∀ u w, s'.adj u w ↔ s.adj u w := fun _ _ ↦ Iff.rfl
        have hs_pos : reorderPos idx s₀.size = s.size := by
          dsimp only [reorderPos]
          rw [inv.sz_eq]
          split_ifs <;> omega
        refine ⟨[.intro (Fin.castSucc l)], ?_⟩
        simp only [List.foldl_cons, List.foldl_nil]
        refine ⟨inv.wf₀.step _, inv.wf.step _, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hs'_sz, hs₀_sz, inv.sz_eq]
          split_ifs <;> omega
        · have h0ne : (0 : ℕ) ≠ s.size := by rw [inv.sz_eq]; split_ifs <;> omega
          simp only [LcwState.step_intro, Function.update_apply, h0ne, ↓reduceIte]
          exact inv.lbl0
        · intro u hu hne
          rw [hs₀_sz] at hu
          rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hult | rfl
          · have hne1 : reorderPos idx u ≠ s.size := by
              rw [← hs_pos]; exact (reorderPos_injective idx).ne (by omega)
            have hne2 : u ≠ s₀.size := by omega
            simp only [LcwState.step_intro, Function.update_apply, hne1, hne2, ↓reduceIte]
            exact inv.lbl_eq u hult hne
          · rw [hs_pos]; simp
        · intro u hu w hw_lt
          rw [hs₀_sz] at hu hw_lt
          rw [hs'_adj, hs₀_adj]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hult | rfl <;>
            rcases Nat.lt_succ_iff_lt_or_eq.mp hw_lt with hwlt | rfl
          · exact inv.adj_iff u hult w hwlt
          · rw [hs_pos]
            exact ⟨fun h ↦ (Nat.lt_irrefl _ (inv.wf.2.2.2 _ _ h).2).elim,
              fun h ↦ (Nat.lt_irrefl _ (inv.wf₀.2.2.2 _ _ h).2).elim⟩
          · rw [hs_pos]
            exact ⟨fun h ↦ (Nat.lt_irrefl _ (inv.wf.2.2.2 _ _ h).1).elim,
              fun h ↦ (Nat.lt_irrefl _ (inv.wf₀.2.2.2 _ _ h).1).elim⟩
          · exact ⟨fun h ↦ (inv.wf.2.1.irrefl _ h).elim,
              fun h ↦ (inv.wf₀.2.1.irrefl _ h).elim⟩
        · intro hle u
          rw [hs₀_sz] at hle
          exact inv.iso0_before (by omega) u
  | join a b hne =>
      let stepOps := reorderJoinOps s₀ idx a b hne
      let s' := stepOps.foldl LcwState.step s
      have hs'_sz := foldl_reorderJoinOps_size s₀ idx a b hne s
      have hs'_lbl := foldl_reorderJoinOps_label s₀ idx a b hne s
      have hs'_adj := foldl_reorderJoinOps_adj s₀ idx a b hne s
      refine ⟨stepOps, inv.wf₀.step _, LcwState.isWellFormed_foldl inv.wf stepOps,
        hs'_sz.trans inv.sz_eq, (hs'_lbl 0).trans inv.lbl0,
        fun u hu hne_u ↦ (hs'_lbl _).trans (inv.lbl_eq u hu hne_u), ?_, ?_⟩
      · intro u hu w hw_lt
        change s'.adj (reorderPos idx u) (reorderPos idx w) ↔ _
        rw [hs'_adj, inv.adj_iff u hu w hw_lt]
        simp only [LcwState.step_join]
        by_cases hui : u = idx <;> by_cases hwi : w = idx
        · rw [hui, hwi]
          have hir₀ : ¬ s₀.adj idx idx := inv.wf₀.2.1.irrefl idx
          have hpos0 : reorderPos idx idx = 0 := by simp [reorderPos]
          rw [hpos0]
          simp only [hir₀, inv.lbl0, Option.some.injEq, (Fin.castSucc_ne_last _).symm,
            false_and, and_false, or_false, false_or]
          exact ⟨False.elim, fun h ↦ by
            rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
              exact hne (Option.some.inj (h1.symm.trans h2))⟩
        · subst hui
          have hpos0 : reorderPos u u = 0 := by simp [reorderPos]
          have hw_lbl := inv.lbl_eq w hw_lt hwi
          rw [hpos0, inv.lbl0, hw_lbl]
          rcases s₀.label w with _ | cw
          · simp [(Fin.castSucc_ne_last _).symm]
          · simp [Option.map_some, (Fin.castSucc_injective k).eq_iff,
              (Fin.castSucc_ne_last _).symm, Fin.castSucc_ne_last]
        · subst hwi
          have hpos0 : reorderPos w w = 0 := by simp [reorderPos]
          have hu_lbl := inv.lbl_eq u hu hui
          rw [hpos0, inv.lbl0, hu_lbl]
          rcases s₀.label u with _ | cu
          · simp [(Fin.castSucc_ne_last _).symm]
          · simp [Option.map_some, (Fin.castSucc_injective k).eq_iff,
              (Fin.castSucc_ne_last _).symm, Fin.castSucc_ne_last]
            tauto
        · rw [inv.lbl_eq u hu hui, inv.lbl_eq w hw_lt hwi]
          rcases s₀.label u with _ | cu <;> rcases s₀.label w with _ | cw
          · simp
          · simp [Fin.castSucc_ne_last]
          · simp [Fin.castSucc_ne_last]
          · simp only [Option.map_some, Option.some.injEq, (Fin.castSucc_injective k).eq_iff,
              Fin.castSucc_ne_last, false_and, and_false, or_false]
      · intro hle u
        have hnone : s₀.label idx = none := inv.wf₀.2.2.1 idx hle
        have hiso0 := inv.iso0_before hle u
        change ¬ s'.adj u 0 ∧ ¬ s'.adj 0 u
        rw [hs'_adj u 0, hs'_adj 0 u]
        simp [hnone, inv.lbl0, (Fin.castSucc_ne_last _).symm, hiso0.1, hiso0.2]
  | relabel a b hne =>
      let rOp := LcwOp.relabel (Fin.castSucc a) (Fin.castSucc b)
        ((Fin.castSucc_injective k).ne hne)
      refine ⟨[rOp], ?_⟩
      simp only [List.foldl_cons, List.foldl_nil]
      refine ⟨inv.wf₀.step _, inv.wf.step _, inv.sz_eq, ?_, ?_, inv.adj_iff, inv.iso0_before⟩
      · simp only [rOp, LcwState.step_relabel, inv.lbl0, Option.some.injEq,
          (Fin.castSucc_ne_last a).symm, ↓reduceIte]
      · intro u hu hne_u
        simp only [rOp, LcwState.step_relabel, inv.lbl_eq u hu hne_u]
        rcases s₀.label u with _ | c
        · simp
        · simp only [Option.map_some, Option.some.injEq, (Fin.castSucc_injective k).eq_iff]
          split_ifs <;> rfl

private lemma reorder_unpos {idx w : ℕ} (hneq : idx ≠ w) :
    (if reorderPos idx w = 0 then idx
     else if reorderPos idx w ≤ idx then reorderPos idx w - 1
     else reorderPos idx w) = w := by
  by_cases hw_lt : w < idx
  · have hpos : reorderPos idx w = w + 1 := by simp [reorderPos, hneq.symm, hw_lt]
    rw [hpos]
    have h2 : w + 1 ≤ idx := by omega
    simp [h2]
  · have hpos : reorderPos idx w = w := by simp [reorderPos, hneq.symm, hw_lt]
    rw [hpos]
    have h1 : w ≠ 0 := by omega
    have h2 : ¬ w ≤ idx := by omega
    simp [h1, h2]

private lemma reorder_unpos_all (idx w : ℕ) :
    (if reorderPos idx w = 0 then idx
     else if reorderPos idx w ≤ idx then reorderPos idx w - 1
     else reorderPos idx w) = w := by
  by_cases h : idx = w
  · subst h; simp [reorderPos]
  · exact reorder_unpos h

private lemma reorderPos_unpos_of_lt {idx u : ℕ} :
    reorderPos idx (if u = 0 then idx else if u ≤ idx then u - 1 else u) = u := by
  by_cases hu0 : u = 0
  · subst hu0; simp [reorderPos]
  · by_cases hule : u ≤ idx
    · have h1 : (if u = 0 then idx else if u ≤ idx then u - 1 else u) = u - 1 := by
        simp [hu0, hule]
      rw [h1]
      dsimp only [reorderPos]
      split_ifs <;> omega
    · have h1 : (if u = 0 then idx else if u ≤ idx then u - 1 else u) = u := by
        simp [hu0, hule]
      rw [h1]
      dsimp only [reorderPos]
      split_ifs <;> omega

/-- **Proposition 3.4**: for every graph `G` with a linear
`k`-expression and every vertex `v : V`, there is a linear `(k + 1)`-expression for `G`
starting with an `.intro` operation placing `v` at index `0`. -/
theorem prop_lcw_reorder {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hG : G.HasLinearCliqueWidth k) (v : V) :
    ∃ (ops : List (LcwOp (k + 1))) (iso : lcwGraph ops ≃g G),
      (∃ l : Fin (k + 1), ops.head? = some (.intro l)) ∧
      (∀ h : 0 < (LcwState.run ops).size, iso ⟨0, h⟩ = v) := by
  obtain ⟨ops₀, ⟨iso₀⟩⟩ := hG
  let idx := (iso₀.symm v).1
  have hidx_lt : idx < (LcwState.run ops₀).size := (iso₀.symm v).2
  let sInit : LcwState (k + 1) := (LcwState.empty (k + 1)).step (.intro (Fin.last k))
  have hgen : ∀ (L : List (LcwOp k)) {s₀ : LcwState k} {s : LcwState (k + 1)},
      ReorderInv idx s₀ s →
      ∃ rest : List (LcwOp (k + 1)),
        ReorderInv idx (L.foldl LcwState.step s₀) (rest.foldl LcwState.step s) := by
    intro L
    induction L with
    | nil => exact fun inv ↦ ⟨[], inv⟩
    | cons op rest ih =>
        intro s₀ s inv
        obtain ⟨stepOps, inv₁⟩ := reorder_step idx op inv
        obtain ⟨rest', inv₂⟩ := ih inv₁
        refine ⟨stepOps ++ rest', ?_⟩
        simpa only [List.foldl_cons, List.foldl_append] using inv₂
  have inv₀ : ReorderInv idx (LcwState.empty k) sInit :=
    ⟨LcwState.isWellFormed_empty k, (LcwState.isWellFormed_empty (k + 1)).step _,
      rfl, rfl, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
      fun _ _ ↦ ⟨fun h ↦ h, fun h ↦ h⟩⟩
  obtain ⟨rest, inv_fin⟩ := hgen ops₀ inv₀
  let allOps := .intro (Fin.last k) :: rest
  have hrun_all : LcwState.run allOps = rest.foldl LcwState.step sInit := rfl
  have hrun₀ : LcwState.run ops₀ = ops₀.foldl LcwState.step (LcwState.empty k) := rfl
  have hsz_all : (LcwState.run allOps).size = (LcwState.run ops₀).size := by
    rw [hrun_all, inv_fin.sz_eq, ← hrun₀]
    exact ite_eq_left_iff.mpr (fun h ↦ absurd hidx_lt h)
  let unposFun : Fin (LcwState.run allOps).size → Fin (LcwState.run ops₀).size :=
    fun u ↦ ⟨if u.1 = 0 then idx else if u.1 ≤ idx then u.1 - 1 else u.1, by
      have hu_lt : u.1 < (LcwState.run ops₀).size := hsz_all ▸ u.2
      have hidx_lt' : idx < (LcwState.run ops₀).size := hidx_lt
      split_ifs <;> omega⟩
  let eqIdx : Fin (LcwState.run allOps).size ≃ Fin (LcwState.run ops₀).size :=
    Equiv.ofBijective unposFun
      ⟨fun u v huv ↦ by
        have h := congrArg (reorderPos idx ∘ Fin.val) huv
        dsimp only [Function.comp_apply, unposFun] at h
        rw [reorderPos_unpos_of_lt, reorderPos_unpos_of_lt] at h
        exact Fin.ext h,
       fun w ↦
        ⟨⟨reorderPos idx w.1, hsz_all.symm ▸ reorderPos_lt_of_lt hidx_lt w.2⟩,
          Fin.ext (reorder_unpos_all idx w.1)⟩⟩
  have heqIdx_val : ∀ u : Fin (LcwState.run allOps).size, (eqIdx u).1 = (unposFun u).1 :=
    fun _ ↦ rfl
  have heqIdx_0 : ∀ h : 0 < (LcwState.run allOps).size, eqIdx ⟨0, h⟩ = iso₀.symm v := fun _ ↦ by
    ext; simp [eqIdx, unposFun, idx]
  let gIso : lcwGraph allOps ≃g lcwGraph ops₀ :=
    { toEquiv := eqIdx
      map_rel_iff' := fun {a b} ↦ by
        have ha : a.1 = reorderPos idx (eqIdx a).1 := by
          rw [heqIdx_val]
          exact reorderPos_unpos_of_lt.symm
        have hb : b.1 = reorderPos idx (eqIdx b).1 := by
          rw [heqIdx_val]
          exact reorderPos_unpos_of_lt.symm
        change (LcwState.run ops₀).adj (eqIdx a).1 (eqIdx b).1 ↔
          (rest.foldl LcwState.step sInit).adj a.1 b.1
        rw [ha, hb]
        exact (inv_fin.adj_iff (eqIdx a).1 (eqIdx a).2 (eqIdx b).1 (eqIdx b).2).symm }
  refine ⟨allOps, gIso.trans iso₀, ⟨Fin.last k, rfl⟩, fun h ↦ ?_⟩
  simp [gIso, heqIdx_0 h]

/-! ### Proposition 3.5: Two-large-modules dichotomy (`prop:lcw:two:modules`) -/

/-- **Proposition 3.5**: if `G = H[G_v : v ∈ V(H)]` where `H`
has at least two vertices, then either some module `G_x` satisfies `lcw(G_x) = lcw(G)` or there
are distinct vertices `x ≠ y` with `lcw(G_x), lcw(G_y) ≥ lcw(G) - lcw(H) - 1`. -/
theorem prop_lcw_two_modules {I : Type*} [Fintype I] {W : I → Type*} [∀ i, Finite (W i)]
    {H : SimpleGraph I} (hI : 2 ≤ Fintype.card I) (Gs : ∀ i, SimpleGraph (W i)) :
    (∃ x : I, (Gs x).linearCliqueWidth = (H.subst Gs).linearCliqueWidth) ∨
    (∃ x y : I, x ≠ y ∧
      (H.subst Gs).linearCliqueWidth - H.linearCliqueWidth - 1 ≤ (Gs x).linearCliqueWidth ∧
      (H.subst Gs).linearCliqueWidth - H.linearCliqueWidth - 1 ≤ (Gs y).linearCliqueWidth) := by
  classical
  have huniv_ne : (Finset.univ : Finset I).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ]; omega
  obtain ⟨x, _, hx_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ (Gs i).linearCliqueWidth) huniv_ne
  by_cases hxeq : (Gs x).linearCliqueWidth = (H.subst Gs).linearCliqueWidth
  · exact Or.inl ⟨x, hxeq⟩
  · have hx_le : (Gs x).linearCliqueWidth ≤ (H.subst Gs).linearCliqueWidth :=
      (SimpleGraph.Embedding.substFiber H Gs x).linearCliqueWidth_le
    have herase_ne : (Finset.univ.erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      omega
    obtain ⟨y, hy_mem, hy_max⟩ :=
      Finset.exists_max_image (Finset.univ.erase x) (fun i ↦ (Gs i).linearCliqueWidth) herase_ne
    have hyx : y ≠ x := (Finset.mem_erase.mp hy_mem).1
    let kH := H.linearCliqueWidth
    let kX := (Gs x).linearCliqueWidth
    let kY := (Gs y).linearCliqueWidth
    let M := max kX (1 + kH + kY)
    have hM : (H.subst Gs).HasLinearCliqueWidth M := by
      obtain ⟨opsH, isoH, ⟨l₀, hhead⟩, hiso0⟩ :=
        prop_lcw_reorder (hasLinearCliqueWidth_linearCliqueWidth H) x
      cases opsH with
      | nil => simp at hhead
      | cons op₀ restH =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          let opsH' := LcwOp.intro l₀ :: restH
          let nH := (LcwState.run opsH').size
          have hnH_pos : 0 < nH := by
            have hcard : Fintype.card (Fin nH) = Fintype.card I := Fintype.card_congr isoH.toEquiv
            rw [Fintype.card_fin] at hcard
            omega
          have hx0 : isoH ⟨0, hnH_pos⟩ = x := hiso0 hnH_pos
          obtain ⟨opsX, ⟨isoX⟩⟩ := hasLinearCliqueWidth_linearCliqueWidth (Gs x)
          have hexY : ∀ e : Fin nH, e.1 ≠ 0 →
              ∃ ops : List (LcwOp kY), Nonempty (lcwGraph ops ≃g Gs (isoH e)) := by
            intro e he0
            have hne_x : isoH e ≠ x :=
              fun h ↦ he0 (congrArg Fin.val (isoH.injective (h.trans hx0.symm)))
            have hmem : isoH e ∈ Finset.univ.erase x :=
              Finset.mem_erase.mpr ⟨hne_x, Finset.mem_univ _⟩
            exact (hasLinearCliqueWidth_linearCliqueWidth (Gs (isoH e))).mono (hy_max _ hmem)
          let opsY_idx : ℕ → List (LcwOp kY) := fun e ↦
            if he : e < nH ∧ e ≠ 0 then Classical.choose (hexY ⟨e, he.1⟩ he.2) else []
          have isoY : ∀ e : Fin nH, e.1 ≠ 0 →
              lcwGraph (opsY_idx e.1) ≃g Gs (isoH e) := fun e he0 ↦ by
            have h1 : opsY_idx e.1 = Classical.choose (hexY e he0) :=
              dite_eq_left_of_eq_true (eq_true ⟨e.2, he0⟩)
            exact h1 ▸ Classical.choice (Classical.choose_spec (hexY e he0))
          let szM : ℕ → ℕ := fun e ↦
            if e = 0 then (LcwState.run opsX).size else (LcwState.run (opsY_idx e)).size
          let adjM : ℕ → ℕ → ℕ → Prop := fun e j₁ j₂ ↦
            if e = 0 then (LcwState.run opsX).adj j₁ j₂
            else (LcwState.run (opsY_idx e)).adj j₁ j₂
          have hadjM_symm : ∀ e j₁ j₂, adjM e j₁ j₂ → adjM e j₂ j₁ := fun e j₁ j₂ h ↦ by
            dsimp only [adjM] at h ⊢
            split_ifs at h ⊢
            · exact (LcwState.isWellFormed_run opsX).1.symm j₁ j₂ h
            · exact (LcwState.isWellFormed_run (opsY_idx e)).1.symm j₁ j₂ h
          have hadjM_irrefl : ∀ e j, ¬ adjM e j j := fun e j h ↦ by
            dsimp only [adjM] at h
            split_ifs at h
            · exact (LcwState.isWellFormed_run opsX).2.1.irrefl j h
            · exact (LcwState.isWellFormed_run (opsY_idx e)).2.1.irrefl j h
          let embH : Fin (kH + 1) → Fin M := Fin.castLE (by omega)
          let embX : Fin kX → Fin M := Fin.castLE (by omega)
          let embY : Fin kY → Fin M := fun c ↦ ⟨(kH + 1) + c.1, by omega⟩
          have hembY : Injective embY := fun a b h ↦ by
            have := congrArg Fin.val h; dsimp only [embY] at this; exact Fin.ext (by omega)
          have hdisjHY : ∀ (a : Fin (kH + 1)) (c : Fin kY), embH a ≠ embY c := fun a c h ↦ by
            have := congrArg Fin.val h; dsimp only [embH, embY, Fin.castLE] at this; omega
          have inv₀ : SubstBuildInv embH szM adjM (LcwState.empty (kH + 1))
              (LcwState.empty M) (fun _ ↦ 0) (fun _ ↦ 0) :=
            ⟨LcwState.isWellFormed_empty _, LcwState.isWellFormed_empty M, rfl,
              fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
              fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
          obtain ⟨allOps, _, _, inv_fin⟩ :=
            subst_build_foldl embH (Fin.castLE_injective _) szM adjM
              (fun e s hsz hs ↦ by
                rcases eq_or_ne e 0 with rfl | he0
                · refine ⟨kX, embX, Fin.castLE_injective _, opsX, fun u hu _ _ ↦ ?_,
                    by simp [szM], fun j₁ _ j₂ _ ↦ by simp [adjM]⟩
                  have h0 : s.size = 0 := hsz
                  omega
                · exact ⟨kY, embY, hembY, opsY_idx e,
                    fun u hu c h ↦ by
                      obtain ⟨a, ha⟩ := hs u hu
                      rw [ha, Option.some.injEq] at h
                      exact hdisjHY a c h,
                    by simp [szM, he0], fun j₁ _ j₂ _ ↦ by simp [adjM, he0]⟩)
              opsH' (fun _ h ↦ by simp at h) inv₀
          refine ⟨allOps, subst_iso_of_buildInv hadjM_symm hadjM_irrefl isoH (fun e ↦ ?_) inv_fin⟩
          by_cases he0 : e.1 = 0
          · have he_eq : e = ⟨0, hnH_pos⟩ := Fin.ext he0
            subst he_eq
            have h1 : szM 0 = (LcwState.run opsX).size := rfl
            let eq0 : Fin (szM 0) ≃ Fin (LcwState.run opsX).size := (Fin.castOrderIso h1).toEquiv
            have hiso_e : isoH ⟨0, hnH_pos⟩ = x := hx0
            let g0 : ({ Adj := fun j₁ j₂ : Fin (szM 0) ↦ adjM 0 j₁.1 j₂.1
                        symm := ⟨fun _ _ h ↦ hadjM_symm 0 _ _ h⟩
                        loopless := ⟨fun j h ↦ hadjM_irrefl 0 j.1 h⟩ } :
                SimpleGraph (Fin (szM 0))) ≃g lcwGraph opsX :=
              ⟨eq0, fun {a b} ↦ Iff.rfl⟩
            exact g0.trans (hiso_e ▸ isoX)
          · have h1 : szM e.1 = (LcwState.run (opsY_idx e.1)).size :=
              ite_eq_right_iff.mpr (fun h ↦ absurd h he0)
            let eqY : Fin (szM e.1) ≃ Fin (LcwState.run (opsY_idx e.1)).size :=
              (Fin.castOrderIso h1).toEquiv
            let gY : ({ Adj := fun j₁ j₂ : Fin (szM e.1) ↦ adjM e.1 j₁.1 j₂.1
                        symm := ⟨fun _ _ h ↦ hadjM_symm e.1 _ _ h⟩
                        loopless := ⟨fun j h ↦ hadjM_irrefl e.1 j.1 h⟩ } :
                SimpleGraph (Fin (szM e.1))) ≃g lcwGraph (opsY_idx e.1) :=
              ⟨eqY, fun {a b} ↦ by simp [adjM, he0]; rfl⟩
            exact gY.trans (isoY e he0)
    have hM_le : (H.subst Gs).linearCliqueWidth ≤ M := linearCliqueWidth_le_iff.mpr hM
    have hlt_x : kX < (H.subst Gs).linearCliqueWidth := by
      dsimp only [kX]; omega
    have hle_sum : (H.subst Gs).linearCliqueWidth ≤ 1 + kH + kY := by
      dsimp only [M] at hM_le
      rcases le_max_iff.mp hM_le with h1 | h2
      · omega
      · exact h2
    have hky_le_kx : kY ≤ kX := hx_max y (Finset.mem_univ y)
    refine Or.inr ⟨x, y, hyx.symm, ?_, ?_⟩ <;>
      dsimp only [kH, kX, kY] at hle_sum hky_le_kx ⊢ <;> omega

end Papers.arxiv_2602_22089
