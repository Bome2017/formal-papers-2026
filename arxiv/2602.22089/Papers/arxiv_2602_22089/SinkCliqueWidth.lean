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

/-!
# Linear Clique-Width with an Inert Sink and Prefix Simulation Bounds

This module develops the sink-augmented linear clique-width predicate `HasSinkLcw` and prefix
simulation reductions used to prove that linear clique-width is unbounded on quasi-threshold
graphs in Section 2 of Robert Brignall, Michal Opler, and Vincent Vatter,
*Linear clique-width and modular decomposition* (`arXiv:2602.22089v1`):

1. **Sink-augmented linear clique-width (`HasSinkLcw`)**:
   - `sinkState`: initial `LcwState m` containing a single isolated sink vertex `0` labeled `0`.
   - `HasSinkLcw G m`: `G` admits a linear `m`-expression starting from `sinkState m` whose
     evaluation is isomorphic to `(⊥ : SimpleGraph Unit) ⊕g G` sending `0` to `.inl ()`.
   - `HasLinearCliqueWidth.hasSinkLcw_succ`: every graph of linear clique-width `≤ k` satisfies
     `HasSinkLcw G (k + 1)`.
   - `not_hasSinkLcw_top_fin2`: `K_2` does not satisfy `HasSinkLcw (⊤ : SimpleGraph (Fin 2)) 2`.
2. **Prefix simulation reductions**:
   - `takeUntilSize`: prefix of a linear expression stopping just before size exceeds `limit`.
   - `hasLinearCliqueWidth_of_prefix_avoiding`: if an active subset `B` uses at most `k` labels
     throughout the prefix up to `limit`, then the induced graph on `B` has `HasLinearCliqueWidth`
     at most `k`.
   - `hasSinkLcw_of_active_bound`: if an active subset `B` avoids an external monotone taint set `T`
     with at most `k - 1` untainted labels throughout the prefix up to `limit`, then the induced
     graph on `B` satisfies `HasSinkLcw` with `k` labels.

## Main declarations

* `Papers.arxiv_2602_22089.sinkState`, `Papers.arxiv_2602_22089.lcwFromSinkGraph`,
  `Papers.arxiv_2602_22089.HasSinkLcw`
* `Papers.arxiv_2602_22089.HasLinearCliqueWidth.hasSinkLcw_succ`,
  `Papers.arxiv_2602_22089.not_hasSinkLcw_top_fin2`
* `Papers.arxiv_2602_22089.takeUntilSize`, `Papers.arxiv_2602_22089.activeLabels`,
  `Papers.arxiv_2602_22089.hasLinearCliqueWidth_of_prefix_avoiding`,
  `Papers.arxiv_2602_22089.hasSinkLcw_of_active_bound`

## Source correspondence

* `lcw-mod-decomp.tex` (`arXiv:2602.22089v1`):
  Section 2, unboundedness of linear clique-width on quasi-threshold graphs.

## Formalization Notes

None.
-/

@[expose] public section

open Function SimpleGraph

namespace Papers.arxiv_2602_22089

/-! ### Sink-augmented linear clique-width -/

/-- Initial evaluation state containing a single isolated sink vertex `0` with label `0`. -/
def sinkState (m : ℕ) [NeZero m] : LcwState m where
  size := 1
  adj _ _ := False
  label u := if u = 0 then some 0 else none

@[simp] theorem sinkState_size (m : ℕ) [NeZero m] : (sinkState m).size = 1 := rfl
@[simp] theorem sinkState_adj (m : ℕ) [NeZero m] (u v : ℕ) :
    (sinkState m).adj u v ↔ False := Iff.rfl
@[simp] theorem sinkState_label_zero (m : ℕ) [NeZero m] :
    (sinkState m).label 0 = some 0 := rfl

theorem sinkState_label_ne (m : ℕ) [NeZero m] {u : ℕ} (hu : u ≠ 0) :
    (sinkState m).label u = none := by simp [sinkState, hu]

theorem isWellFormed_sinkState (m : ℕ) [NeZero m] : (sinkState m).IsWellFormed :=
  ⟨⟨fun _ _ h ↦ h⟩, ⟨fun _ h ↦ h⟩,
    fun u hu ↦ by simp [sinkState, show u ≠ 0 by intro h; subst h; cases hu],
    fun _ _ h ↦ h.elim⟩

/-- Executing any operation preserves monotonicity of `size`. -/
theorem size_le_step {m : ℕ} (s : LcwState m) (op : LcwOp m) : s.size ≤ (s.step op).size := by
  cases op <;> simp

/-- Executing a list of operations preserves monotonicity of `size`. -/
theorem size_le_foldl {m : ℕ} (s : LcwState m) (ops : List (LcwOp m)) :
    s.size ≤ (ops.foldl LcwState.step s).size := by
  induction ops generalizing s with
  | nil => exact le_rfl
  | cons op ops ih => exact (size_le_step s op).trans (ih _)

/-- Executing a list of operations preserves monotonicity of adjacency. -/
theorem adj_of_foldl {m : ℕ} (s : LcwState m) (ops : List (LcwOp m)) {u v : ℕ}
    (h : s.adj u v) : (ops.foldl LcwState.step s).adj u v := by
  induction ops generalizing s with
  | nil => exact h
  | cons op ops ih =>
      refine ih (s.step op) ?_
      cases op with
      | intro => exact h
      | join => exact Or.inl h
      | relabel => exact h

/-- Executing a list of operations preserves `isSome` on labels of already-introduced vertices. -/
theorem label_isSome_foldl {m : ℕ} (s : LcwState m) (ops : List (LcwOp m)) {u : ℕ}
    (h : (s.label u).isSome) : ((ops.foldl LcwState.step s).label u).isSome := by
  induction ops generalizing s with
  | nil => exact h
  | cons op ops ih =>
      refine ih (s.step op) ?_
      cases op with
      | intro l =>
          simp only [LcwState.step_intro, Function.update_apply]
          split_ifs <;> simp [h]
      | join => exact h
      | relabel a b =>
          simp only [LcwState.step_relabel]
          split_ifs <;> simp [h]

/-- If two vertices share a label in a well-formed state `s`, they share a label after any
operations. -/
theorem label_eq_foldl_of_some {m : ℕ} {s : LcwState m} (hs : s.IsWellFormed)
    (ops : List (LcwOp m)) {u v : ℕ} {c : Fin m}
    (hu : s.label u = some c) (hv : s.label v = some c) :
    ∃ c' : Fin m, (ops.foldl LcwState.step s).label u = some c' ∧
      (ops.foldl LcwState.step s).label v = some c' := by
  induction ops generalizing s c with
  | nil => exact ⟨c, hu, hv⟩
  | cons op ops ih =>
      cases op with
      | intro l =>
          have hne_u : u ≠ s.size := fun h ↦ by
            rw [h, hs.2.2.1 s.size le_rfl] at hu; cases hu
          have hne_v : v ≠ s.size := fun h ↦ by
            rw [h, hs.2.2.1 s.size le_rfl] at hv; cases hv
          exact ih (hs.step _) (c := c)
            (by simp [Function.update_of_ne hne_u, hu])
            (by simp [Function.update_of_ne hne_v, hv])
      | join a b hne => exact ih (hs.step _) hu hv
      | relabel a b hne =>
          refine ih (hs.step _) (c := if c = a then b else c) ?_ ?_ <;>
            · simp only [LcwState.step_relabel]; by_cases hca : c = a <;> simp [hu, hv, hca]

/-- If `s.label u = some c` in a well-formed state `s` and `(ops.foldl step s).adj u v` holds
while `¬ s.adj u v`, then `v` cannot have `s.label v = some c` in `s`. -/
theorem label_ne_of_foldl_adj {m : ℕ} {s : LcwState m} (hs : s.IsWellFormed)
    (ops : List (LcwOp m)) {u v : ℕ} {c : Fin m} (hno : ¬ s.adj u v)
    (hfin : (ops.foldl LcwState.step s).adj u v) (hu : s.label u = some c) :
    s.label v ≠ some c := by
  intro hv
  induction ops generalizing s c with
  | nil => exact hno hfin
  | cons op ops ih =>
      cases op with
      | intro l =>
          have hne_u : u ≠ s.size := fun h ↦ by
            rw [h, hs.2.2.1 s.size le_rfl] at hu; cases hu
          have hne_v : v ≠ s.size := fun h ↦ by
            rw [h, hs.2.2.1 s.size le_rfl] at hv; cases hv
          exact ih (hs.step (.intro l)) (c := c) (show ¬ (s.step (.intro l)).adj u v from hno) hfin
            (by simp [Function.update_of_ne hne_u, hu])
            (by simp [Function.update_of_ne hne_v, hv])
      | join a b hne =>
          have hno' : ¬ (s.step (.join a b hne)).adj u v := by
            simp only [LcwState.step_join, hu, hv, Option.some.injEq]
            rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hno h
            · exact hne rfl
            · exact hne rfl
          exact ih (hs.step _) (c := c) hno' hfin hu hv
      | relabel a b hne =>
          refine ih (hs.step (.relabel a b hne)) (c := if c = a then b else c)
            (show ¬ (s.step (.relabel a b hne)).adj u v from hno) hfin ?_ ?_ <;>
            · simp only [LcwState.step_relabel]; by_cases hca : c = a <;> simp [hu, hv, hca]

/-- Simple graph evaluated from `sinkState m` under `ops : List (LcwOp m)`. -/
def lcwFromSinkGraph {m : ℕ} [NeZero m] (ops : List (LcwOp m)) :
    SimpleGraph (Fin (ops.foldl LcwState.step (sinkState m)).size) :=
  (ops.foldl LcwState.step (sinkState m)).toSimpleGraph
    (LcwState.isWellFormed_foldl (isWellFormed_sinkState m) ops)

@[simp] theorem lcwFromSinkGraph_adj {m : ℕ} [NeZero m] (ops : List (LcwOp m))
    (u v : Fin (ops.foldl LcwState.step (sinkState m)).size) :
    (lcwFromSinkGraph ops).Adj u v ↔ (ops.foldl LcwState.step (sinkState m)).adj u.1 v.1 := Iff.rfl

/-- `HasSinkLcw G m` holds if `G` can be built using `m` labels with an inert pre-existing
isolated sink vertex `0`. -/
def HasSinkLcw {V : Type*} (G : SimpleGraph V) (m : ℕ) [NeZero m] : Prop :=
  ∃ (ops : List (LcwOp m)) (iso : lcwFromSinkGraph ops ≃g ((⊥ : SimpleGraph Unit) ⊕g G)),
    iso ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (size_le_foldl (sinkState m) ops)⟩ = .inl ()

theorem Iso.hasSinkLcw_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (m : ℕ) [NeZero m] : HasSinkLcw G m ↔ HasSinkLcw H m := by
  constructor
  · rintro ⟨ops, iso, h0⟩
    refine ⟨ops, iso.trans (SimpleGraph.Iso.sumCongr (RelIso.refl _) e), ?_⟩
    simp [h0]
  · rintro ⟨ops, iso, h0⟩
    refine ⟨ops, iso.trans (SimpleGraph.Iso.sumCongr (RelIso.refl _) e.symm), ?_⟩
    simp [h0]

private theorem mapLabels_intro {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) (hf : Injective f)
    (l : Fin k₁) : LcwOp.mapLabels f hf (.intro l) = .intro (f l) := rfl

private theorem mapLabels_join {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) (hf : Injective f)
    (s d : Fin k₁) (hne : s ≠ d) :
    LcwOp.mapLabels f hf (.join s d hne) = .join (f s) (f d) (hf.ne hne) := rfl

private theorem mapLabels_relabel {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) (hf : Injective f)
    (s d : Fin k₁) (hne : s ≠ d) :
    LcwOp.mapLabels f hf (.relabel s d hne) = .relabel (f s) (f d) (hf.ne hne) := rfl

private theorem foldl_mapLabels_succ_sink {k : ℕ} (ops : List (LcwOp k)) :
    let s₁ := LcwState.run ops
    let s₂ := (ops.map (LcwOp.mapLabels Fin.succ (Fin.succ_injective k))).foldl
      LcwState.step (sinkState (k + 1))
    s₂.size = s₁.size + 1 ∧
    s₂.label 0 = some 0 ∧
    (∀ u, s₂.label (u + 1) = (s₁.label u).map Fin.succ) ∧
    (∀ u, ¬ s₂.adj 0 u ∧ ¬ s₂.adj u 0) ∧
    (∀ u v, s₂.adj (u + 1) (v + 1) ↔ s₁.adj u v) := by
  have hgen : ∀ (s₁ : LcwState k) (s₂ : LcwState (k + 1)),
      s₂.size = s₁.size + 1 →
      s₂.label 0 = some 0 →
      (∀ u, s₂.label (u + 1) = (s₁.label u).map Fin.succ) →
      (∀ u, ¬ s₂.adj 0 u ∧ ¬ s₂.adj u 0) →
      (∀ u v, s₂.adj (u + 1) (v + 1) ↔ s₁.adj u v) →
      let r₁ := ops.foldl LcwState.step s₁
      let r₂ := (ops.map (LcwOp.mapLabels Fin.succ (Fin.succ_injective k))).foldl
        LcwState.step s₂
      r₂.size = r₁.size + 1 ∧
      r₂.label 0 = some 0 ∧
      (∀ u, r₂.label (u + 1) = (r₁.label u).map Fin.succ) ∧
      (∀ u, ¬ r₂.adj 0 u ∧ ¬ r₂.adj u 0) ∧
      (∀ u v, r₂.adj (u + 1) (v + 1) ↔ r₁.adj u v) := by
    induction ops with
    | nil => exact fun _ _ hsz hl0 hl h0 hadj ↦ ⟨hsz, hl0, hl, h0, hadj⟩
    | cons op ops ih =>
        intro s₁ s₂ hsz hl0 hl h0 hadj
        refine ih (s₁.step op) (s₂.step (op.mapLabels Fin.succ (Fin.succ_injective k)))
          ?_ ?_ ?_ ?_ ?_
        · cases op with
          | intro l => rw [mapLabels_intro]; simp [hsz]
          | join => rw [mapLabels_join]; exact hsz
          | relabel => rw [mapLabels_relabel]; exact hsz
        · cases op with
          | intro l =>
              rw [mapLabels_intro]
              simp [Function.update_of_ne (by omega : 0 ≠ s₂.size), hl0]
          | join => exact hl0
          | relabel a b =>
              rw [mapLabels_relabel]
              simp only [LcwState.step_relabel, hl0, Option.some.injEq]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Fin.succ_ne_zero a))]
        · intro u
          cases op with
          | intro l =>
              rw [mapLabels_intro]
              simp only [LcwState.step_intro, hsz, Function.update_apply]
              rcases eq_or_ne u s₁.size with rfl | hu
              · simp
              · simp [hu, hl u]
          | join => exact hl u
          | relabel a b =>
              rw [mapLabels_relabel]
              simp only [LcwState.step_relabel, hl u]
              rcases s₁.label u with _ | c
              · simp
              · simp only [Option.map_some, Option.some.injEq, (Fin.succ_injective k).eq_iff]
                split_ifs <;> rfl
        · intro u
          cases op with
          | intro => exact h0 u
          | relabel => exact h0 u
          | join a b =>
              rw [mapLabels_join]
              simp only [LcwState.step_join]
              have ha0 : s₂.label 0 ≠ some a.succ := fun h ↦
                Fin.succ_ne_zero a (Option.some.inj (hl0.symm.trans h)).symm
              have hb0 : s₂.label 0 ≠ some b.succ := fun h ↦
                Fin.succ_ne_zero b (Option.some.inj (hl0.symm.trans h)).symm
              cases u with
              | zero =>
                  refine ⟨?_, ?_⟩
                  · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
                    · exact (h0 0).1 h
                    · exact ha0 h1
                    · exact hb0 h1
                  · rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
                    · exact (h0 0).2 h
                    · exact hb0 h2
                    · exact ha0 h2
              | succ u' =>
                  refine ⟨?_, ?_⟩
                  · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
                    · exact (h0 (u' + 1)).1 h
                    · exact ha0 h1
                    · exact hb0 h1
                  · rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
                    · exact (h0 (u' + 1)).2 h
                    · exact hb0 h2
                    · exact ha0 h2
        · intro u v
          cases op with
          | intro => exact hadj u v
          | relabel => exact hadj u v
          | join a b =>
              rw [mapLabels_join]
              simp only [LcwState.step_join, hadj u v, hl u, hl v,
                Option.map_eq_some_iff, (Fin.succ_injective k).eq_iff]
              aesop
  refine hgen (LcwState.empty k) (sinkState (k + 1)) rfl rfl (fun u ↦ ?_)
    (fun u ↦ ⟨id, id⟩) (fun _ _ ↦ Iff.rfl)
  simp [sinkState_label_ne _ (by omega : u + 1 ≠ 0)]

/-- Every graph with linear clique-width at most `k` admits a sink-augmented linear
`(k + 1)`-expression. -/
theorem HasLinearCliqueWidth.hasSinkLcw_succ {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hG : G.HasLinearCliqueWidth k) : HasSinkLcw G (k + 1) := by
  obtain ⟨ops, ⟨iso⟩⟩ := hG
  let ops' := ops.map (LcwOp.mapLabels Fin.succ (Fin.succ_injective k))
  obtain ⟨hsz, _, _, h0, hadj⟩ := foldl_mapLabels_succ_sink ops
  let n := (LcwState.run ops).size
  let toU : Fin (ops'.foldl LcwState.step (sinkState (k + 1))).size → Unit ⊕ Fin n := fun i ↦
    match i with
    | ⟨0, _⟩ => .inl ()
    | ⟨u + 1, hu⟩ => .inr ⟨u, by have hu' := hu; rw [hsz] at hu'; exact Nat.lt_of_succ_lt_succ hu'⟩
  let eqV : Fin (ops'.foldl LcwState.step (sinkState (k + 1))).size ≃ Unit ⊕ Fin n :=
    { toFun := toU
      invFun := Sum.elim (fun _ ↦ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (size_le_foldl (sinkState (k + 1)) ops')⟩)
        (fun u ↦ ⟨u.1 + 1, by rw [hsz]; exact Nat.add_lt_add_right u.isLt 1⟩)
      left_inv := fun i ↦ by rcases i with ⟨_ | u, hu⟩ <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨⟩ | u <;> rfl }
  have hiso0 : eqV ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one
      (size_le_foldl (sinkState (k + 1)) ops')⟩ = .inl () := rfl
  let gIso : lcwFromSinkGraph ops' ≃g ((⊥ : SimpleGraph Unit) ⊕g lcwGraph ops) :=
    { toEquiv := eqV
      map_rel_iff' := fun {a b} ↦ by
        rcases a with ⟨_ | u, hu⟩ <;> rcases b with ⟨_ | v, hv⟩
        · exact ⟨fun h ↦ by simp at h, fun h ↦ ((h0 0).1 h).elim⟩
        · exact ⟨fun h ↦ by simp [eqV, toU] at h, fun h ↦ ((h0 (v + 1)).1 h).elim⟩
        · exact ⟨fun h ↦ by simp [eqV, toU] at h, fun h ↦ ((h0 (u + 1)).2 h).elim⟩
        · simp only [eqV, toU, Equiv.coe_fn_mk, sum_adj_inr,
            lcwGraph_adj, lcwFromSinkGraph_adj]
          exact (hadj u v).symm }
  exact ⟨ops', gIso.trans (SimpleGraph.Iso.sumCongr (RelIso.refl _) iso), by simp [gIso, hiso0]⟩

/-- Monotonicity of `HasSinkLcw` in the label budget. -/
theorem HasSinkLcw.mono {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    [NeZero k₁] [NeZero k₂] (hk : k₁ ≤ k₂) (h : HasSinkLcw G k₁) : HasSinkLcw G k₂ := by
  obtain ⟨ops, iso, hiso0⟩ := h
  let f : Fin k₁ → Fin k₂ := Fin.castLE hk
  let ops' := ops.map (LcwOp.mapLabels f (Fin.castLE_injective hk))
  have hgen : ∀ (ops0 : List (LcwOp k₁)) (s₁ : LcwState k₁) (s₂ : LcwState k₂),
      s₂.size = s₁.size →
      (∀ u, s₂.label u = (s₁.label u).map f) →
      (∀ u v, s₂.adj u v ↔ s₁.adj u v) →
      let r₁ := ops0.foldl LcwState.step s₁
      let r₂ := (ops0.map (LcwOp.mapLabels f (Fin.castLE_injective hk))).foldl
        LcwState.step s₂
      r₂.size = r₁.size ∧
      (∀ u, r₂.label u = (r₁.label u).map f) ∧
      (∀ u v, r₂.adj u v ↔ r₁.adj u v) := by
    intro ops0
    induction ops0 with
    | nil => exact fun _ _ hsz hl hadj ↦ ⟨hsz, hl, hadj⟩
    | cons op rest ih =>
        intro s₁ s₂ hsz hl hadj
        refine ih (s₁.step op) (s₂.step (op.mapLabels f (Fin.castLE_injective hk))) ?_ ?_ ?_
        · cases op with
          | intro l => rw [mapLabels_intro]; simp [hsz]
          | join => rw [mapLabels_join]; exact hsz
          | relabel => rw [mapLabels_relabel]; exact hsz
        · intro u
          cases op with
          | intro l =>
              rw [mapLabels_intro]
              simp only [LcwState.step_intro, hsz, Function.update_apply]
              rcases eq_or_ne u s₁.size with rfl | hu
              · simp
              · simp [hu, hl u]
          | join => exact hl u
          | relabel a b =>
              rw [mapLabels_relabel]
              simp only [LcwState.step_relabel, hl u]
              rcases s₁.label u with _ | c
              · simp
              · simp only [Option.map_some, Option.some.injEq]
                by_cases hca : c = a
                · simp [hca]
                · split_ifs with hfc
                  · exact absurd ((Fin.castLE_injective hk) hfc) hca
                  · simp
        · intro u v
          cases op with
          | intro => exact hadj u v
          | relabel => exact hadj u v
          | join a b =>
              rw [mapLabels_join]
              simp only [LcwState.step_join, hadj u v, hl u, hl v, Option.map_eq_some_iff]
              aesop
  obtain ⟨hsz, _, hadj⟩ := hgen ops (sinkState k₁) (sinkState k₂) rfl
    (fun u ↦ by by_cases hu : u = 0 <;> simp [sinkState, hu, f]; rfl) (fun _ _ ↦ Iff.rfl)
  let eqV : Fin (ops'.foldl LcwState.step (sinkState k₂)).size ≃
      Fin (ops.foldl LcwState.step (sinkState k₁)).size :=
    (Fin.castOrderIso hsz).toEquiv
  let gIso : lcwFromSinkGraph ops' ≃g lcwFromSinkGraph ops :=
    ⟨eqV, fun {a b} ↦ (hadj a.1 b.1).symm⟩
  refine ⟨ops', gIso.trans iso, ?_⟩
  change iso ⟨0, _⟩ = .inl ()
  convert hiso0

/-- Base case: `K_2` does not satisfy `HasSinkLcw (⊤ : SimpleGraph (Fin 2)) 2`. -/
theorem not_hasSinkLcw_top_fin2 : ¬ HasSinkLcw (⊤ : SimpleGraph (Fin 2)) 2 := by
  rintro ⟨ops, iso, hiso0⟩
  let v₀ := iso.symm (.inr 0)
  let v₁ := iso.symm (.inr 1)
  have hv₀_ne0 : v₀.1 ≠ 0 := by
    intro h
    have h0 : v₀ = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (size_le_foldl (sinkState 2) ops)⟩ :=
      Fin.ext h
    have := congrArg iso h0
    simp [v₀, hiso0] at this
  have hv₁_ne0 : v₁.1 ≠ 0 := by
    intro h
    have h0 : v₁ = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (size_le_foldl (sinkState 2) ops)⟩ :=
      Fin.ext h
    have := congrArg iso h0
    simp [v₁, hiso0] at this
  let s_fin := ops.foldl LcwState.step (sinkState 2)
  have hadj01 : s_fin.adj v₀.1 v₁.1 :=
    iso.symm.map_rel_iff.mpr (show ((⊥ : SimpleGraph Unit) ⊕g
        (⊤ : SimpleGraph (Fin 2))).Adj (.inr 0) (.inr 1) by simp)
  have hno0 : ¬ s_fin.adj 0 v₀.1 := by
    intro h
    have h1 : (lcwFromSinkGraph ops).Adj
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (size_le_foldl (sinkState 2) ops)⟩ v₀ := h
    rw [← iso.map_rel_iff, hiso0] at h1
    simp [v₀] at h1
  have hno1 : ¬ s_fin.adj 0 v₁.1 := by
    intro h
    have h1 : (lcwFromSinkGraph ops).Adj
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (size_le_foldl (sinkState 2) ops)⟩ v₁ := h
    rw [← iso.map_rel_iff, hiso0] at h1
    simp [v₁] at h1
  have hgen : ∀ (ops' : List (LcwOp 2)) (s : LcwState 2),
      s.IsWellFormed → (∃ c : Fin 2, s.label 0 = some c) →
      ¬ s.adj v₀.1 v₁.1 →
      ¬ (ops'.foldl LcwState.step s).adj 0 v₀.1 →
      ¬ (ops'.foldl LcwState.step s).adj 0 v₁.1 →
      ¬ (ops'.foldl LcwState.step s).adj v₀.1 v₁.1 := by
    intro ops'
    induction ops' with
    | nil => exact fun _ _ _ h _ _ ↦ h
    | cons op rest ih =>
        intro s hs ⟨c0, hc0⟩ hnov hf0 hf1
        cases op with
        | intro l =>
            have h0ne : s.size ≠ 0 := by
              intro h
              have := hs.2.2.1 0 (by omega)
              rw [this] at hc0
              cases hc0
            refine ih (s.step (.intro l)) (hs.step _)
              ⟨c0, by rw [LcwState.step_intro]
                      exact (Function.update_of_ne h0ne.symm ..).trans hc0⟩
              hnov hf0 hf1
        | relabel a b _ =>
            refine ih (s.step (.relabel a b _)) (hs.step _)
              ⟨if c0 = a then b else c0, ?_⟩ hnov hf0 hf1
            rw [LcwState.step_relabel]
            dsimp only
            by_cases hca : c0 = a <;> simp [hc0, hca]
        | join a b hne =>
            refine ih (s.step (.join a b hne)) (hs.step _) ⟨c0, hc0⟩ ?_ hf0 hf1
            intro hadj
            simp only [LcwState.step_join] at hadj
            rcases hadj with h | ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact hnov h
            · have hca : c0 = a ∨ c0 = b := by
                fin_cases c0 <;> fin_cases a <;> fin_cases b <;>
                  first | exact (hne rfl).elim | exact Or.inl rfl | exact Or.inr rfl
              rcases hca with rfl | rfl
              · exact hf1 (adj_of_foldl _ rest (Or.inr (Or.inl ⟨hc0, hv⟩)))
              · exact hf0 (adj_of_foldl _ rest (Or.inr (Or.inr ⟨hc0, hu⟩)))
            · have hca : c0 = a ∨ c0 = b := by
                fin_cases c0 <;> fin_cases a <;> fin_cases b <;>
                  first | exact (hne rfl).elim | exact Or.inl rfl | exact Or.inr rfl
              rcases hca with rfl | rfl
              · exact hf0 (adj_of_foldl _ rest (Or.inr (Or.inl ⟨hc0, hu⟩)))
              · exact hf1 (adj_of_foldl _ rest (Or.inr (Or.inr ⟨hc0, hv⟩)))
  exact hgen ops (sinkState 2) (isWellFormed_sinkState 2) ⟨0, rfl⟩
    (fun h ↦ h) hno0 hno1 hadj01

/-! ### Prefix splitting and post-prefix label propagation -/

/-- Longest prefix of `ops` from `s` whose intermediate state sizes never exceed `limit`. -/
def takeUntilSize {m : ℕ} (limit : ℕ) : LcwState m → List (LcwOp m) → List (LcwOp m)
  | _, [] => []
  | s, op :: ops =>
      if (s.step op).size ≤ limit then
        op :: takeUntilSize limit (s.step op) ops
      else
        []

/-- Complementary suffix dropped after `takeUntilSize limit s ops`. -/
def dropUntilSize {m : ℕ} (limit : ℕ) : LcwState m → List (LcwOp m) → List (LcwOp m)
  | _, [] => []
  | s, op :: ops =>
      if (s.step op).size ≤ limit then
        dropUntilSize limit (s.step op) ops
      else
        op :: ops

theorem takeUntilSize_append_dropUntilSize {m : ℕ} (limit : ℕ) (s : LcwState m)
    (ops : List (LcwOp m)) :
    takeUntilSize limit s ops ++ dropUntilSize limit s ops = ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
      simp only [takeUntilSize, dropUntilSize]
      split_ifs with h
      · simpa using ih (s.step op)
      · rfl

theorem size_foldl_takeUntilSize {m : ℕ} (limit : ℕ) (s : LcwState m)
    (ops : List (LcwOp m)) (hs : s.size ≤ limit)
    (hfin : limit ≤ (ops.foldl LcwState.step s).size) :
    ((takeUntilSize limit s ops).foldl LcwState.step s).size = limit := by
  induction ops generalizing s with
  | nil => exact le_antisymm hs hfin
  | cons op ops ih =>
      simp only [takeUntilSize]
      split_ifs with h
      · exact ih (s.step op) h hfin
      · have hstep : (s.step op).size ≤ s.size + 1 := by
          cases op <;>
            simp only [LcwState.step_intro, LcwState.step_join, LcwState.step_relabel] <;> omega
        simp only [List.foldl_nil]
        omega

/-- Set of labels currently appearing on vertices of `S` introduced strictly before `s.size`. -/
noncomputable def activeLabels {m : ℕ} (s : LcwState m) (S : Finset ℕ) : Finset (Fin m) :=
  by classical exact Finset.univ.filter fun c ↦ ∃ u ∈ S, u < s.size ∧ s.label u = some c

theorem mem_activeLabels {m : ℕ} {s : LcwState m} {S : Finset ℕ} {c : Fin m} :
    c ∈ activeLabels s S ↔ ∃ u ∈ S, u < s.size ∧ s.label u = some c := by
  classical simp [activeLabels]

/-- If `u, u'` share a label and `v, v'` share a label in a well-formed state `s`, and `ops` adds
the edge `(u, v)`, then `ops` also yields an edge `(u', v')`. -/
theorem adj_foldl_of_same_labels {m : ℕ} {s : LcwState m} (hs : s.IsWellFormed)
    (ops : List (LcwOp m)) {u u' v v' : ℕ} {cu cv : Fin m}
    (hno : ¬ s.adj u v) (hfin : (ops.foldl LcwState.step s).adj u v)
    (hu : s.label u = some cu) (hu' : s.label u' = some cu)
    (hv : s.label v = some cv) (hv' : s.label v' = some cv) :
    (ops.foldl LcwState.step s).adj u' v' := by
  induction ops generalizing s cu cv with
  | nil => exact (hno hfin).elim
  | cons op rest ih =>
      cases op with
      | intro l =>
          have hneu : u ≠ s.size := fun h ↦ by rw [h, hs.2.2.1 s.size le_rfl] at hu; cases hu
          have hneu' : u' ≠ s.size := fun h ↦ by rw [h, hs.2.2.1 s.size le_rfl] at hu'; cases hu'
          have hnev : v ≠ s.size := fun h ↦ by rw [h, hs.2.2.1 s.size le_rfl] at hv; cases hv
          have hnev' : v' ≠ s.size := fun h ↦ by rw [h, hs.2.2.1 s.size le_rfl] at hv'; cases hv'
          exact ih (hs.step _) (cu := cu) (cv := cv)
            (show ¬ (s.step (.intro l)).adj u v from hno) hfin
            (by simp [Function.update_of_ne hneu, hu])
            (by simp [Function.update_of_ne hneu', hu'])
            (by simp [Function.update_of_ne hnev, hv])
            (by simp [Function.update_of_ne hnev', hv'])
      | relabel a b hne =>
          refine ih (hs.step (.relabel a b hne)) (cu := if cu = a then b else cu)
            (cv := if cv = a then b else cv) (show ¬ (s.step (.relabel a b hne)).adj u v from hno)
            hfin ?_ ?_ ?_ ?_ <;>
            · simp only [LcwState.step_relabel]
              first
              | (by_cases h : cu = a <;> simp [hu, hu', h])
              | (by_cases h : cv = a <;> simp [hv, hv', h])
      | join a b hne =>
          by_cases hstep : (s.step (.join a b hne)).adj u v
          · simp only [LcwState.step_join, hu, hv, Option.some.injEq] at hstep
            rcases hstep with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hno h).elim
            · exact adj_of_foldl _ rest (by simp [LcwState.step_join, hu', hv'])
            · exact adj_of_foldl _ rest (by simp [LcwState.step_join, hu', hv'])
          · exact ih (hs.step _) hstep hfin hu hu' hv hv'

/-- Ordered list of `.join` operations connecting every pair `(a, b)` (`a < b`) in `Fin k`
outside `forbidden` whose active `B_sim`-fibers are completely `R`-related. -/
noncomputable def completeJoins {k : ℕ} (R : ℕ → ℕ → Prop) (B_sim : Finset ℕ)
    (st_sim : LcwState k) (forbidden : Finset (Fin k)) : List (LcwOp k) :=
  by
    classical
    let pred : Fin k × Fin k → Prop := fun p ↦
      p.1 < p.2 ∧ p.1 ∉ forbidden ∧ p.2 ∉ forbidden ∧
        ∀ x ∈ B_sim, ∀ y ∈ B_sim, st_sim.label x = some p.1 → st_sim.label y = some p.2 → R x y
    let S : Finset (Fin k × Fin k) := (Finset.univ.product Finset.univ).filter pred
    exact S.toList.attach.map fun q ↦
      .join q.1.1 q.1.2 (ne_of_lt (Finset.mem_filter.mp (Finset.mem_toList.mp q.2)).2.1)

private theorem completeJoins_aux {k : ℕ} (R : ℕ → ℕ → Prop) (hRsym : ∀ x y, R x y → R y x)
    (B_sim : Finset ℕ) (st_sim : LcwState k) (forbidden : Finset (Fin k))
    (hs : ∀ x ∈ B_sim, ∀ y ∈ B_sim, st_sim.adj x y → R x y) :
    let res := (completeJoins R B_sim st_sim forbidden).foldl LcwState.step st_sim
    (∀ u, res.label u = st_sim.label u) ∧
    (∀ u, (∃ c ∈ forbidden, st_sim.label u = some c) →
      ∀ v, (res.adj u v ↔ st_sim.adj u v) ∧ (res.adj v u ↔ st_sim.adj v u)) ∧
    (∀ x ∈ B_sim, ∀ y ∈ B_sim,
      res.adj x y ↔ st_sim.adj x y ∨
        ∃ a b : Fin k, a ≠ b ∧ a ∉ forbidden ∧ b ∉ forbidden ∧
          st_sim.label x = some a ∧ st_sim.label y = some b ∧
          ∀ x' ∈ B_sim, ∀ y' ∈ B_sim,
            st_sim.label x' = some a → st_sim.label y' = some b → R x' y') := by
  classical
  let pred : Fin k × Fin k → Prop := fun p ↦
    p.1 < p.2 ∧ p.1 ∉ forbidden ∧ p.2 ∉ forbidden ∧
      ∀ x ∈ B_sim, ∀ y ∈ B_sim, st_sim.label x = some p.1 → st_sim.label y = some p.2 → R x y
  let pairs : Finset (Fin k × Fin k) := (Finset.univ.product Finset.univ).filter pred
  have hfold : ∀ (L : List { p : Fin k × Fin k // pred p }) (s : LcwState k),
      (∀ u, s.label u = st_sim.label u) →
      (∀ x ∈ B_sim, ∀ y ∈ B_sim, s.adj x y → R x y) →
      let r := (L.map fun q ↦ LcwOp.join q.1.1 q.1.2 (ne_of_lt q.2.1)).foldl LcwState.step s
      (∀ u, r.label u = st_sim.label u) ∧
      (∀ u, (∃ c ∈ forbidden, st_sim.label u = some c) →
        ∀ v, (r.adj u v ↔ s.adj u v) ∧ (r.adj v u ↔ s.adj v u)) ∧
      (∀ x ∈ B_sim, ∀ y ∈ B_sim, r.adj x y ↔ s.adj x y ∨
        ∃ q ∈ L, (st_sim.label x = some q.1.1 ∧ st_sim.label y = some q.1.2) ∨
                 (st_sim.label x = some q.1.2 ∧ st_sim.label y = some q.1.1)) := by
    intro L
    induction L with
    | nil =>
        intro s hl _
        exact ⟨hl, fun _ _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩, fun x hx y hy ↦ by simp⟩
    | cons q rest ih =>
        intro s hl hRs
        have hp : pred q.1 := q.2
        let s1 := s.step (.join q.1.1 q.1.2 (ne_of_lt hp.1))
        have hl1 : ∀ u, s1.label u = st_sim.label u := fun u ↦ hl u
        have hRs1 : ∀ x ∈ B_sim, ∀ y ∈ B_sim, s1.adj x y → R x y := by
          intro x hx y hy hadj
          simp only [s1, LcwState.step_join, hl x, hl y] at hadj
          rcases hadj with h | ⟨hx1, hy2⟩ | ⟨hx2, hy1⟩
          · exact hRs x hx y hy h
          · exact hp.2.2.2 x hx y hy hx1 hy2
          · exact hRsym _ _ (hp.2.2.2 y hy x hx hy1 hx2)
        obtain ⟨ihL, ihForb, ihAdj⟩ := ih s1 hl1 hRs1
        refine ⟨ihL, fun u ⟨c, hc, hcu⟩ v ↦ ?_, fun x hx y hy ↦ ?_⟩
        · have hc1 : c ≠ q.1.1 := fun heq ↦ hp.2.1 (heq ▸ hc)
          have hc2 : c ≠ q.1.2 := fun heq ↦ hp.2.2.1 (heq ▸ hc)
          have hnu1 : s.label u ≠ some q.1.1 := by rw [hl u, hcu]; simp [hc1]
          have hnu2 : s.label u ≠ some q.1.2 := by rw [hl u, hcu]; simp [hc2]
          have h1 : s1.adj u v ↔ s.adj u v := by simp [s1, LcwState.step_join, hnu1, hnu2]
          have h2 : s1.adj v u ↔ s.adj v u := by simp [s1, LcwState.step_join, hnu1, hnu2]
          exact ⟨(ihForb u ⟨c, hc, hcu⟩ v).1.trans h1, (ihForb u ⟨c, hc, hcu⟩ v).2.trans h2⟩
        · change (List.foldl LcwState.step s1
              (List.map (fun q ↦ LcwOp.join q.1.1 q.1.2 (ne_of_lt q.2.1)) rest)).adj x y ↔ _
          rw [ihAdj x hx y hy]
          simp only [s1, LcwState.step_join, hl x, hl y, List.mem_cons]
          constructor
          · rintro ((h | ⟨hx1, hy2⟩ | ⟨hx2, hy1⟩) | ⟨r, hr, hrr⟩)
            · exact Or.inl h
            · exact Or.inr ⟨q, Or.inl rfl, Or.inl ⟨hx1, hy2⟩⟩
            · exact Or.inr ⟨q, Or.inl rfl, Or.inr ⟨hx2, hy1⟩⟩
            · exact Or.inr ⟨r, Or.inr hr, hrr⟩
          · rintro (h | ⟨r, rfl | hr, hrr⟩)
            · exact Or.inl (Or.inl h)
            · rcases hrr with hrr | hrr
              · exact Or.inl (Or.inr (Or.inl hrr))
              · exact Or.inl (Or.inr (Or.inr hrr))
            · exact Or.inr ⟨r, hr, hrr⟩
  let L : List { p : Fin k × Fin k // pred p } :=
    pairs.toList.attach.map fun q ↦ ⟨q.1, (Finset.mem_filter.mp (Finset.mem_toList.mp q.2)).2⟩
  have hmap : L.map (fun q ↦ LcwOp.join q.1.1 q.1.2 (ne_of_lt q.2.1)) =
      completeJoins R B_sim st_sim forbidden := by
    simp [L, completeJoins, pairs, pred, List.map_map, Function.comp]
  obtain ⟨hl, hForb, hAdj⟩ := hfold L st_sim (fun _ ↦ rfl) hs
  rw [hmap] at hl hForb hAdj
  refine ⟨hl, hForb, fun x hx y hy ↦ ?_⟩
  rw [hAdj x hx y hy]
  constructor
  · rintro (h | ⟨⟨⟨a, b⟩, hp'⟩, _, hab | hab⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, b, ne_of_lt hp'.1, hp'.2.1, hp'.2.2.1, hab.1, hab.2, hp'.2.2.2⟩
    · refine Or.inr ⟨b, a, (ne_of_lt hp'.1).symm, hp'.2.2.1, hp'.2.1, hab.1, hab.2,
        fun x' hx' y' hy' hxb hya ↦ hRsym _ _ (hp'.2.2.2 y' hy' x' hx' hya hxb)⟩
  · rintro (h | ⟨a, b, hne, ha, hb, hxa, hyb, hR⟩)
    · exact Or.inl h
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpab : (a, b) ∈ pairs := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, ha, hb, hR⟩
        refine Or.inr ⟨⟨(a, b), (Finset.mem_filter.mp hpab).2⟩, ?_, Or.inl ⟨hxa, hyb⟩⟩
        exact List.mem_map.mpr ⟨⟨(a, b), Finset.mem_toList.mpr hpab⟩, List.mem_attach _ _, rfl⟩
      · have hpba : (b, a) ∈ pairs := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hgt, hb, ha,
            fun x' hx' y' hy' hxb hya ↦ hRsym _ _ (hR y' hy' x' hx' hya hxb)⟩
        refine Or.inr ⟨⟨(b, a), (Finset.mem_filter.mp hpba).2⟩, ?_, Or.inr ⟨hxa, hyb⟩⟩
        exact List.mem_map.mpr ⟨⟨(b, a), Finset.mem_toList.mpr hpba⟩, List.mem_attach _ _, rfl⟩

theorem completeJoins_spec {k : ℕ} (R : ℕ → ℕ → Prop) (hRsym : ∀ x y, R x y → R y x)
    (B_sim : Finset ℕ) (st_sim : LcwState k) (forbidden : Finset (Fin k))
    (hs : ∀ x ∈ B_sim, ∀ y ∈ B_sim, st_sim.adj x y → R x y) :
    let res := (completeJoins R B_sim st_sim forbidden).foldl LcwState.step st_sim
    (∀ u, (∃ c ∈ forbidden, st_sim.label u = some c) →
      ∀ v, (res.adj u v ↔ st_sim.adj u v) ∧ (res.adj v u ↔ st_sim.adj v u)) ∧
    (∀ x ∈ B_sim, ∀ y ∈ B_sim,
      res.adj x y ↔ st_sim.adj x y ∨
        ∃ a b : Fin k, a ≠ b ∧ a ∉ forbidden ∧ b ∉ forbidden ∧
          st_sim.label x = some a ∧ st_sim.label y = some b ∧
          ∀ x' ∈ B_sim, ∀ y' ∈ B_sim,
            st_sim.label x' = some a → st_sim.label y' = some b → R x' y') :=
  ⟨(completeJoins_aux R hRsym B_sim st_sim forbidden hs).2.1,
   (completeJoins_aux R hRsym B_sim st_sim forbidden hs).2.2⟩

theorem completeJoins_is_join {k : ℕ} (R : ℕ → ℕ → Prop) (B_sim : Finset ℕ)
    (st_sim : LcwState k) (forbidden : Finset (Fin k))
    {op : LcwOp k} (hop : op ∈ completeJoins R B_sim st_sim forbidden) :
    ∃ a b hne, op = LcwOp.join a b hne := by
  classical
  simp only [completeJoins, List.mem_map] at hop
  obtain ⟨q, _, rfl⟩ := hop
  exact ⟨q.1.1, q.1.2, _, rfl⟩

end Papers.arxiv_2602_22089
