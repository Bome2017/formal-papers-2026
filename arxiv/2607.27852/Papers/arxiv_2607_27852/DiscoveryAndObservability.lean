module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanhao Zhao, "On the Strong Structural
   Controllability of Matrix-Weighted Networks", arXiv:2607.27852 (v1),
   https://arxiv.org/abs/2607.27852. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.MetricGirth
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2607_27852.NetworkDynamics

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Multi-Layer WL Discovery, Invariant Attributes, and Strong Structural Observability

Formalizes Sections 3.5 and 3.6 of `arXiv:2607.27852v1` (*On the Strong Structural Controllability
of Matrix-Weighted Networks* by Lanhao Zhao), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2607.27852».wlSameColor`, `WLColor`, `wlColorStep`, `wlColorIter`,
  `wlClassCount`, `IsStructuralEquitable`, `wlQuotient`, `wl_discovery_theorem`: lossless
  multi-layer WL refinement and Theorem 6 (convergence in `≤ |V| - 1` steps to the unique coarsest
  structural equitable partition refining `{leaders, leadersᶜ}`).
* `Papers.«arxiv-2607.27852».macroEdist`, `bfsDist`, `wlStep4Shortcuts_eq_empty`,
  `IsShortcutEdge`, `backboneShortcuts`: BFS distance analysis for Algorithm 1 Step 4 and
  repaired shortcut predicates.
* `Papers.«arxiv-2607.27852».IsInvariantControllableSubspace`, `invariantUncontrollableSubspace`,
  `finrank_sscsSubspace_lt`, `exists_nonzero_uncontrollable_state`: Definition 5 and Theorem 7.
* `Papers.«arxiv-2607.27852».observabilityMatrix_transpose_eq_controllabilityMatrix`,
  `observabilityRank_transpose_eq`, `isObservable_transpose_iff_isControllable`: Lemma 3.
* `Papers.«arxiv-2607.27852».dualAdj`, `exists_quotientMatrix_systemMatrix_transpose`,
  `observabilityRank_le_of_dual_equitable`, `ssoSubspace`, `ssoMinDim`: Theorem 8.

## Source correspondence & errata

* `0729djhf.tex`, Sections 3.5--3.6 (`0729djhf.tex:238-313`).
* **Algorithm 1 Step 4** (`0729djhf.tex:268-276`): BFS levels `l` from `leaders` satisfy
  `l(v) ≤ l(u) + 1` along any arc `(u, v)` with `u` reachable (`wlStep4Shortcuts = ∅`).
* **Theorem 8** (`0729djhf.tex:310-313`): `IsMatrixEquitable π (dualAdj G)` alone does not make
  `im(P_π)` invariant under `G.systemMatrixᵀ` without cellwise constant `G.inDegree`.
-/

@[expose] public section

open scoped Kronecker Matrix InnerProductSpace

namespace Papers.arxiv_2607_27852

section MultiLayerWL

universe u
variable {V β κ : Type*} {α : Type u}

/-- Color-equivalence relation at iteration `t` of multi-layer WL refinement
(`Algorithm 1` Steps 1--3, `0729djhf.tex:248-266`). -/
noncomputable def wlSameColor (leaders : Set V) (D : Digraph V) (pat : V → V → α) :
    ℕ → V → V → Prop
  | 0, u, v => u ∈ leaders ↔ v ∈ leaders
  | t + 1, u, v => wlSameColor leaders D pat t u v ∧ ∀ c : V, ∀ a : α,
      ({w : V | D.Adj w u ∧ pat u w = a ∧ wlSameColor leaders D pat t w c}).ncard =
        ({w : V | D.Adj w v ∧ pat v w = a ∧ wlSameColor leaders D pat t w c}).ncard

@[simp] theorem wlSameColor_zero (leaders : Set V) (D : Digraph V) (pat : V → V → α)
    (u v : V) : wlSameColor leaders D pat 0 u v ↔ (u ∈ leaders ↔ v ∈ leaders) := Iff.rfl

@[simp] theorem wlSameColor_succ (leaders : Set V) (D : Digraph V) (pat : V → V → α)
    (t : ℕ) (u v : V) :
    wlSameColor leaders D pat (t + 1) u v ↔ wlSameColor leaders D pat t u v ∧ ∀ c : V, ∀ a : α,
      ({w : V | D.Adj w u ∧ pat u w = a ∧ wlSameColor leaders D pat t w c}).ncard =
        ({w : V | D.Adj w v ∧ pat v w = a ∧ wlSameColor leaders D pat t w c}).ncard := Iff.rfl

theorem wlSameColor_equivalence (leaders : Set V) (D : Digraph V) (pat : V → V → α) (t : ℕ) :
    Equivalence (wlSameColor leaders D pat t) := by
  induction t with
  | zero => exact ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  | succ t ih =>
    exact ⟨fun _ ↦ ⟨ih.refl _, fun _ _ ↦ rfl⟩,
      fun ⟨h1, h2⟩ ↦ ⟨ih.symm h1, fun c a ↦ (h2 c a).symm⟩,
      fun ⟨h12, h2⟩ ⟨h23, h3⟩ ↦ ⟨ih.trans h12 h23, fun c a ↦ (h2 c a).trans (h3 c a)⟩⟩

/-- Setoid on `V` induced by `wlSameColor` at iteration `t`. -/
noncomputable def wlSetoid (leaders : Set V) (D : Digraph V) (pat : V → V → α) (t : ℕ) :
    Setoid V := ⟨wlSameColor leaders D pat t, wlSameColor_equivalence leaders D pat t⟩

theorem wlSameColor_antitone_step {leaders : Set V} {D : Digraph V} {pat : V → V → α}
    {t : ℕ} {u v : V} (h : wlSameColor leaders D pat (t + 1) u v) :
    wlSameColor leaders D pat t u v := h.1

theorem wlSameColor_of_le {leaders : Set V} {D : Digraph V} {pat : V → V → α}
    {s t : ℕ} (hst : s ≤ t) {u v : V} (h : wlSameColor leaders D pat t u v) :
    wlSameColor leaders D pat s u v := by
  induction hst with | refl => exact h | step _ ih => exact ih h.1

theorem wlSameColor_refines_leaders {leaders : Set V} {D : Digraph V} {pat : V → V → α}
    {t : ℕ} {u v : V} (h : wlSameColor leaders D pat t u v) : u ∈ leaders ↔ v ∈ leaders :=
  wlSameColor_of_le (Nat.zero_le t) h

/-- Canonical lossless multi-layer WL color signature type at iteration `t`. -/
def WLColor (α : Type u) : ℕ → Type u
  | 0 => ULift.{u} Bool
  | t + 1 => WLColor α t × Multiset (α × WLColor α t)

/-- Decidable equality on `WLColor α t` whenever `α` has decidable equality. -/
instance instDecidableEqWLColor {α : Type u} [DecidableEq α] :
    (t : ℕ) → DecidableEq (WLColor α t)
  | 0 => fun a b ↦ decidable_of_iff (a.down = b.down) ULift.ext_iff.symm
  | t + 1 => @instDecidableEqProd _ _ (instDecidableEqWLColor t)
      (@Multiset.decidableEq _ (@instDecidableEqProd _ _ inferInstance
        (instDecidableEqWLColor t)))

/-- Single lossless color-refinement step (`Algorithm 1` line 261) on coloring `c`. -/
def wlColorStep [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (pat : V → V → α)
    (c : V → β) (u : V) : β × Multiset (α × β) :=
  (c u, (Finset.univ.filter fun w ↦ D.Adj w u).val.map fun w ↦ (pat u w, c w))

theorem wlColorStep_def [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (pat : V → V → α)
    (c : V → β) (u : V) : wlColorStep D pat c u =
      (c u, (Finset.univ.filter fun w ↦ D.Adj w u).val.map fun w ↦ (pat u w, c w)) := rfl

/-- Iterated lossless WL coloring `c_i^{(t)}` initialized by leader indicator. -/
def wlColorIter [Fintype V] [DecidableEq V] (leaders : Finset V) (D : Digraph V)
    [DecidableRel D.Adj] (pat : V → V → α) : (t : ℕ) → V → WLColor α t
  | 0, v => ULift.up (decide (v ∈ leaders))
  | t + 1, v => wlColorStep D pat (wlColorIter leaders D pat t) v

@[simp] theorem wlColorIter_zero [Fintype V] [DecidableEq V] (leaders : Finset V) (D : Digraph V)
    [DecidableRel D.Adj] (pat : V → V → α) (v : V) :
    wlColorIter leaders D pat 0 v = ULift.up (decide (v ∈ leaders)) := rfl

@[simp] theorem wlColorIter_succ [Fintype V] [DecidableEq V] (leaders : Finset V) (D : Digraph V)
    [DecidableRel D.Adj] (pat : V → V → α) (t : ℕ) (v : V) :
    wlColorIter leaders D pat (t + 1) v = wlColorStep D pat (wlColorIter leaders D pat t) v := rfl

/-- Finite set `C^{(t)}` of distinct WL colors present at iteration `t`. -/
def wlColorSet [Fintype V] [DecidableEq V] [DecidableEq α] (leaders : Finset V) (D : Digraph V)
    [DecidableRel D.Adj] (pat : V → V → α) (t : ℕ) : Finset (WLColor α t) :=
  Finset.univ.image (wlColorIter leaders D pat t)

/-- Number of distinct WL color classes `|C^{(t)}|` at iteration `t`. -/
def wlClassCount [Fintype V] [DecidableEq V] [DecidableEq α] (leaders : Finset V)
    (D : Digraph V) [DecidableRel D.Adj] (pat : V → V → α) (t : ℕ) : ℕ :=
  (wlColorSet leaders D pat t).card

private theorem multiset_count_map_finset {γ δ : Type*} [DecidableEq δ]
    (s : Finset γ) (f : γ → δ) (y : δ) :
    (s.val.map f).count y = (s.filter fun x ↦ f x = y).card := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.insert_val_of_notMem hx, Multiset.map_cons, Multiset.count_cons, ih,
      Finset.filter_insert]
    by_cases hfx : f x = y
    · simp [hfx, Finset.card_insert_of_notMem (fun hm ↦ hx (Finset.mem_filter.mp hm).1)]
    · simp [hfx, Ne.symm hfx]

/-- Exact equivalence between lossless WL color equality and `wlSameColor`. -/
theorem wlColorIter_eq_iff_wlSameColor [Fintype V] [DecidableEq V]
    (leaders : Finset V) (D : Digraph V) [DecidableRel D.Adj] (pat : V → V → α) :
    ∀ (t : ℕ) (u v : V), wlColorIter leaders D pat t u = wlColorIter leaders D pat t v ↔
      wlSameColor (leaders : Set V) D pat t u v := by
  classical intro t; induction t with
  | zero =>
    intro u v; refine ⟨fun h ↦ by simpa [wlSameColor_zero] using congrArg ULift.down h, fun h ↦ ?_⟩
    simp only [wlSameColor_zero] at h; exact congrArg ULift.up (decide_eq_decide.mpr h)
  | succ t ih =>
    intro u v
    have hfilt : ∀ x c : V, ∀ a : α,
        ({w : V | D.Adj w x ∧ pat x w = a ∧ wlSameColor (leaders : Set V) D pat t w c}).ncard =
          ((Finset.univ.filter fun w ↦ D.Adj w x).filter fun w ↦ (pat x w,
            wlColorIter leaders D pat t w) = (a, wlColorIter leaders D pat t c)).card :=
      fun x c a ↦ by rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [Prod.mk.injEq, ih w c]
    change wlColorStep D pat (wlColorIter leaders D pat t) u =
      wlColorStep D pat (wlColorIter leaders D pat t) v ↔ _
    rw [wlColorStep_def, wlColorStep_def, Prod.mk.injEq, wlSameColor_succ, ih u v, Multiset.ext]
    refine and_congr_right fun _ ↦ ⟨fun h c a ↦ ?_, fun h ⟨a, col⟩ ↦ ?_⟩
    · have hc := h (a, wlColorIter leaders D pat t c)
      rw [multiset_count_map_finset, multiset_count_map_finset] at hc
      rwa [hfilt u c a, hfilt v c a]
    · rw [multiset_count_map_finset, multiset_count_map_finset]
      by_cases hex : ∃ c : V, wlColorIter leaders D pat t c = col
      · obtain ⟨c, rfl⟩ := hex; have hc := h c a; rwa [hfilt u c a, hfilt v c a] at hc
      · have h0 : ∀ x : V, ((Finset.univ.filter fun w ↦ D.Adj w x).filter fun w ↦
            (pat x w, wlColorIter leaders D pat t w) = (a, col)).card = 0 := fun x ↦ by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun w _ hw ↦ hex ⟨w, (Prod.mk.injEq .. |>.mp hw).2⟩
        rw [h0 u, h0 v]

/-- Stabilization predicate at step `T`: no further pairs split at `T + 1`. -/
def wlStabilized (leaders : Set V) (D : Digraph V) (pat : V → V → α) (T : ℕ) : Prop :=
  ∀ u v : V, wlSameColor leaders D pat T u v → wlSameColor leaders D pat (T + 1) u v

theorem wlSameColor_eq_of_stabilized {leaders : Set V} {D : Digraph V} {pat : V → V → α}
    {T : ℕ} (hT : wlStabilized leaders D pat T) : ∀ {t : ℕ}, T ≤ t → ∀ u v : V,
      wlSameColor leaders D pat t u v ↔ wlSameColor leaders D pat T u v := by
  intro t ht; induction ht with
  | refl => intro _ _; exact Iff.rfl
  | @step m _ ih =>
    intro u v; refine ⟨fun h ↦ (ih u v).mp h.1, fun h ↦ ?_⟩
    have hm1 := hT u v h; rw [wlSameColor_succ] at hm1 ⊢
    refine ⟨(ih u v).mpr h, fun c a ↦ ?_⟩
    have hset : ∀ x : V, {w : V | D.Adj w x ∧ pat x w = a ∧ wlSameColor leaders D pat m w c} =
        {w : V | D.Adj w x ∧ pat x w = a ∧ wlSameColor leaders D pat T w c} :=
      fun x ↦ by ext w; simp [ih w c]
    rw [hset u, hset v]; exact hm1.2 c a

/-- Number of WL color equivalence classes at step `t`. -/
noncomputable def wlNumClasses [Fintype V] (leaders : Set V) (D : Digraph V)
    (pat : V → V → α) (t : ℕ) : ℕ := by
  classical exact Fintype.card (Quotient (wlSetoid leaders D pat t))

theorem wlNumClasses_le_card [Fintype V] (leaders : Set V) (D : Digraph V) (pat : V → V → α)
    (t : ℕ) : wlNumClasses leaders D pat t ≤ Fintype.card V := by
  classical exact Fintype.card_le_of_surjective _ Quotient.mk_surjective

theorem wlNumClasses_mono_step [Fintype V] (leaders : Set V) (D : Digraph V) (pat : V → V → α)
    (t : ℕ) : wlNumClasses leaders D pat t ≤ wlNumClasses leaders D pat (t + 1) := by
  classical
  let q : Quotient (wlSetoid leaders D pat (t + 1)) → Quotient (wlSetoid leaders D pat t) :=
    Quotient.lift (Quotient.mk (wlSetoid leaders D pat t)) (fun _ _ h ↦ Quotient.sound h.1)
  exact Fintype.card_le_of_surjective q
    fun x ↦ let ⟨v, hv⟩ := Quotient.exists_rep x; ⟨Quotient.mk _ v, hv ▸ rfl⟩

theorem wlNumClasses_eq_iff_wlStabilized [Fintype V] (leaders : Set V) (D : Digraph V)
    (pat : V → V → α) (t : ℕ) :
    wlNumClasses leaders D pat (t + 1) = wlNumClasses leaders D pat t ↔
      wlStabilized leaders D pat t := by
  classical
  let q : Quotient (wlSetoid leaders D pat (t + 1)) → Quotient (wlSetoid leaders D pat t) :=
    Quotient.lift (Quotient.mk (wlSetoid leaders D pat t)) (fun _ _ h ↦ Quotient.sound h.1)
  have hsurj : Function.Surjective q := fun x ↦
    let ⟨v, hv⟩ := Quotient.exists_rep x; ⟨Quotient.mk _ v, hv ▸ rfl⟩
  refine ⟨fun hc u v huv ↦ Quotient.exact
      (((Fintype.bijective_iff_surjective_and_card q).mpr ⟨hsurj, hc⟩).1 (Quotient.sound huv)),
    fun hs ↦ Fintype.card_of_bijective ⟨fun x y hxy ↦ ?_, hsurj⟩⟩
  obtain ⟨u, rfl⟩ := Quotient.exists_rep x; obtain ⟨v, rfl⟩ := Quotient.exists_rep y
  exact Quotient.sound (hs u v (Quotient.exact hxy))

theorem wlClassCount_eq_wlNumClasses [Fintype V] [DecidableEq V] [DecidableEq α]
    (leaders : Finset V) (D : Digraph V) [DecidableRel D.Adj] (pat : V → V → α) (t : ℕ) :
    wlClassCount leaders D pat t = wlNumClasses (leaders : Set V) D pat t := by
  classical
  let f : Quotient (wlSetoid (leaders : Set V) D pat t) → wlColorSet leaders D pat t :=
    Quotient.lift (fun v ↦ ⟨wlColorIter leaders D pat t v, Finset.mem_image_of_mem _
      (Finset.mem_univ v)⟩)
      (fun u v huv ↦ Subtype.ext ((wlColorIter_eq_iff_wlSameColor leaders D pat t u v).mpr huv))
  have hbij : Function.Bijective f := ⟨fun x y hxy ↦ by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep x; obtain ⟨v, rfl⟩ := Quotient.exists_rep y
    exact Quotient.sound ((wlColorIter_eq_iff_wlSameColor leaders D pat t u v).mp
      (congrArg Subtype.val hxy)),
    fun y ↦ let ⟨v, _, hv⟩ := Finset.mem_image.mp y.2; ⟨Quotient.mk _ v, Subtype.ext hv⟩⟩
  simpa [wlClassCount, wlNumClasses] using (Fintype.card_of_bijective hbij).symm

private theorem exists_eq_succ_of_mono_bounded : ∀ (k : ℕ) (f : ℕ → ℕ),
    (∀ t, f t ≤ f (t + 1)) → (∀ t, f t ≤ f 0 + k) → ∃ T ≤ k, f (T + 1) = f T
  | 0, f, hmono, hbd => ⟨0, le_rfl, le_antisymm (hbd 1) (hmono 0)⟩
  | k + 1, f, hmono, hbd => by
    by_cases h0 : f 1 = f 0
    · exact ⟨0, Nat.zero_le _, h0⟩
    · have hlt : f 0 < f 1 := lt_of_le_of_ne (hmono 0) (Ne.symm h0)
      obtain ⟨T, hTk, hTeq⟩ := exists_eq_succ_of_mono_bounded k (fun t ↦ f (t + 1))
        (fun t ↦ hmono (t + 1)) fun t ↦ by have hb := hbd (t + 1); dsimp; omega
      exact ⟨T + 1, Nat.succ_le_succ hTk, hTeq⟩

/-- **Theorem 6 (Convergence bound)** (`0729djhf.tex:281-284`): WL stabilizes in `≤ |V| - 1`
steps. -/
theorem exists_wlStabilized_le_card_sub_one [Fintype V] (leaders : Set V) (D : Digraph V)
    (pat : V → V → α) : ∃ T ≤ Fintype.card V - 1, wlStabilized leaders D pat T := by
  have hk : Fintype.card V - wlNumClasses leaders D pat 0 ≤ Fintype.card V - 1 := by
    rcases isEmpty_or_nonempty V with hE | hNE
    · simp [Fintype.card_eq_zero]
    · have hpos : 1 ≤ wlNumClasses leaders D pat 0 := by
        classical exact @Fintype.card_pos _ _ ⟨Quotient.mk _ hNE.some⟩
      omega
  obtain ⟨T, hTk, hTeq⟩ := exists_eq_succ_of_mono_bounded
    (Fintype.card V - wlNumClasses leaders D pat 0) (wlNumClasses leaders D pat)
    (wlNumClasses_mono_step leaders D pat) fun t ↦ by
      have ht := wlNumClasses_le_card leaders D pat t
      have h0 := wlNumClasses_le_card leaders D pat 0; omega
  exact ⟨T, hTk.trans hk, (wlNumClasses_eq_iff_wlStabilized leaders D pat T).mp hTeq⟩

theorem exists_wlClassCount_eq_le_card_sub_one [Fintype V] [DecidableEq V] [DecidableEq α]
    (leaders : Finset V) (D : Digraph V) [DecidableRel D.Adj] (pat : V → V → α) :
    ∃ T ≤ Fintype.card V - 1,
      wlClassCount leaders D pat (T + 1) = wlClassCount leaders D pat T := by
  obtain ⟨T, hTle, hstab⟩ := exists_wlStabilized_le_card_sub_one (leaders : Set V) D pat
  refine ⟨T, hTle, ?_⟩; rw [wlClassCount_eq_wlNumClasses, wlClassCount_eq_wlNumClasses]
  exact (wlNumClasses_eq_iff_wlStabilized (leaders : Set V) D pat T).mpr hstab

/-- Structural equitable partition: same-cell vertices have equal in-neighbor counts per `(c, a)`.
-/
def IsStructuralEquitable (π : V → κ) (D : Digraph V) (pat : V → V → α) : Prop :=
  ∀ r s : V, π r = π s → ∀ c : κ, ∀ a : α,
    ({w : V | D.Adj w r ∧ pat r w = a ∧ π w = c}).ncard =
      ({w : V | D.Adj w s ∧ pat s w = a ∧ π w = c}).ncard

/-- Bridge from `IsStructuralEquitable` to `IsMatrixEquitable` (Definition 1). -/
theorem IsStructuralEquitable.isMatrixEquitable {ι : Type*} [Fintype V] [DecidableEq κ]
    {π : V → κ} {D : Digraph V} {pat : V → V → α} (hπ : IsStructuralEquitable π D pat)
    (adj : V → V → Matrix ι ι ℝ) (M : α → Matrix ι ι ℝ)
    (hact : ∀ u w : V, D.Adj w u → adj u w = M (pat u w))
    (hzero : ∀ u w : V, ¬ D.Adj w u → adj u w = 0) : IsMatrixEquitable π adj := by
  classical
  intro r s hrs c
  let pats : Finset α := Finset.univ.image (pat r) ∪ Finset.univ.image (pat s)
  have hsum : ∀ x : V, Finset.univ.image (pat x) ⊆ pats →
      ∑ t ∈ Finset.univ.filter (fun t ↦ π t = c), adj x t =
        ∑ a ∈ pats, (({w : V | D.Adj w x ∧ pat x w = a ∧ π w = c}).ncard : ℝ) • M a := by
    intro x hxsub
    have hsplit : ∑ t ∈ Finset.univ.filter (fun t ↦ π t = c), adj x t =
        ∑ t ∈ Finset.univ.filter (fun t ↦ π t = c ∧ D.Adj t x), M (pat x t) := by
      have hite : ∀ t : V, adj x t = if D.Adj t x then M (pat x t) else 0 :=
        fun t ↦ by by_cases ht : D.Adj t x <;> simp [ht, hact, hzero]
      simp_rw [hite, ← Finset.sum_filter]; exact Finset.sum_congr (by ext t; simp) fun _ _ ↦ rfl
    rw [hsplit, ← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun t ↦ π t = c ∧ D.Adj t x)) (t := pats) (g := pat x)
      (fun t _ ↦ hxsub (Finset.mem_image_of_mem _ (Finset.mem_univ t))) (fun t ↦ M (pat x t))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hconst : ∑ t ∈ (Finset.univ.filter (fun t ↦ π t = c ∧ D.Adj t x)).filter
          (fun t ↦ pat x t = a), M (pat x t) =
        ∑ _t ∈ (Finset.univ.filter (fun t ↦ π t = c ∧ D.Adj t x)).filter
          (fun t ↦ pat x t = a), M a :=
      Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
    have hset : ({w : V | D.Adj w x ∧ pat x w = a ∧ π w = c} : Set V) =
        (((Finset.univ.filter (fun t ↦ π t = c ∧ D.Adj t x)).filter
          (fun t ↦ pat x t = a) : Finset V) : Set V) := by
      ext w; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and]; tauto
    rw [hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hset, Set.ncard_coe_finset]
  rw [hsum r Finset.subset_union_left, hsum s Finset.subset_union_right]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hπ r s hrs c a]

/-- Quotient partition map induced by WL refinement at iteration `T`. -/
noncomputable def wlQuotient (leaders : Set V) (D : Digraph V) (pat : V → V → α) (T : ℕ) :
    V → Quotient (wlSetoid leaders D pat T) := Quotient.mk (wlSetoid leaders D pat T)

@[simp] theorem wlQuotient_eq_iff (leaders : Set V) (D : Digraph V) (pat : V → V → α)
    (T : ℕ) (u v : V) : wlQuotient leaders D pat T u = wlQuotient leaders D pat T v ↔
      wlSameColor leaders D pat T u v := Quotient.eq

/-- **Theorem 6 (Equitability)** (`0729djhf.tex:281-284`). -/
theorem wlQuotient_isStructuralEquitable_of_stabilized {leaders : Set V} {D : Digraph V}
    {pat : V → V → α} {T : ℕ} (hT : wlStabilized leaders D pat T) :
    IsStructuralEquitable (wlQuotient leaders D pat T) D pat := by
  intro r s hrs c a; obtain ⟨z, rfl⟩ := Quotient.exists_rep c
  have h1 := hT r s ((wlQuotient_eq_iff _ _ _ _ _ _).mp hrs)
  change ({w : V | D.Adj w r ∧ pat r w = a ∧
      wlQuotient leaders D pat T w = wlQuotient leaders D pat T z}).ncard =
    ({w : V | D.Adj w s ∧ pat s w = a ∧
      wlQuotient leaders D pat T w = wlQuotient leaders D pat T z}).ncard
  simp_rw [wlQuotient_eq_iff]; exact h1.2 z a

/-- **Theorem 6 (Coarseness / Maximality)**: any structural equitable partition `π'` refining
`{leaders, leadersᶜ}` refines `wlSameColor` at every step `t`. -/
theorem wlSameColor_of_isStructuralEquitable [Finite V] {leaders : Set V} {D : Digraph V}
    {pat : V → V → α} {π' : V → κ} (hlead : ∀ u v : V, π' u = π' v → (u ∈ leaders ↔ v ∈ leaders))
    (hπ' : IsStructuralEquitable π' D pat) :
    ∀ (t : ℕ) {u v : V}, π' u = π' v → wlSameColor leaders D pat t u v := by
  classical
  have := Fintype.ofFinite V
  intro t; induction t with
  | zero => exact fun huv ↦ hlead _ _ huv
  | succ t ih =>
    intro u v huv; refine ⟨ih huv, fun c a ↦ ?_⟩
    let K : Finset κ :=
      (Finset.univ.image π').filter fun k ↦ ∃ w : V, π' w = k ∧ wlSameColor leaders D pat t w c
    have hsum : ∀ x : V, ({w : V | D.Adj w x ∧ pat x w = a ∧
          wlSameColor leaders D pat t w c}).ncard =
          ∑ k ∈ K, ({w : V | D.Adj w x ∧ pat x w = a ∧ π' w = k}).ncard := fun x ↦ by
      let Sx : Finset V :=
        Finset.univ.filter fun w ↦ D.Adj w x ∧ pat x w = a ∧ wlSameColor leaders D pat t w c
      have hSx : ({w : V | D.Adj w x ∧ pat x w = a ∧ wlSameColor leaders D pat t w c} : Set V) =
          (Sx : Set V) := by ext w; simp [Sx]
      rw [hSx, Set.ncard_coe_finset, Finset.card_eq_sum_card_fiberwise (f := π') (t := K)
        fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ w), w, rfl,
          (Finset.mem_filter.mp hw).2.2.2⟩]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hfib : (Sx.filter fun w ↦ π' w = k) =
          Finset.univ.filter fun w ↦ D.Adj w x ∧ pat x w = a ∧ π' w = k := by
        ext w; simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨⟨ha, hp, _⟩, hpw⟩ ↦ ⟨ha, hp, hpw⟩, fun ⟨ha, hp, hpw⟩ ↦ ?_⟩
        obtain ⟨w₀, hpw₀, hw₀c⟩ := (Finset.mem_filter.mp hk).2
        exact ⟨⟨ha, hp, (wlSameColor_equivalence leaders D pat t).trans
          (ih (hpw.trans hpw₀.symm)) hw₀c⟩, hpw⟩
      rw [hfib, ← Set.ncard_coe_finset]; congr 1; ext w; simp
    rw [hsum u, hsum v]; exact Finset.sum_congr rfl fun k _ ↦ hπ' u v huv k a

theorem wlQuotient_coarsest [Finite V] {leaders : Set V} {D : Digraph V} {pat : V → V → α}
    {π' : V → κ} (hlead : ∀ u v : V, π' u = π' v → (u ∈ leaders ↔ v ∈ leaders))
    (hπ' : IsStructuralEquitable π' D pat) (T : ℕ) {u v : V} (huv : π' u = π' v) :
    wlQuotient leaders D pat T u = wlQuotient leaders D pat T v :=
  (wlQuotient_eq_iff _ _ _ _ _ _).mpr (wlSameColor_of_isStructuralEquitable hlead hπ' T huv)

theorem wlQuotient_unique [Finite V] {leaders : Set V} {D : Digraph V} {pat : V → V → α}
    {T₁ T₂ : ℕ} (h1 : wlStabilized leaders D pat T₁) (h2 : wlStabilized leaders D pat T₂)
    (u v : V) : wlQuotient leaders D pat T₁ u = wlQuotient leaders D pat T₁ v ↔
      wlQuotient leaders D pat T₂ u = wlQuotient leaders D pat T₂ v :=
  ⟨fun huv ↦ wlQuotient_coarsest (fun _ _ hxy ↦ wlSameColor_refines_leaders
      ((wlQuotient_eq_iff _ _ _ _ _ _).mp hxy))
      (wlQuotient_isStructuralEquitable_of_stabilized h1) T₂ huv,
   fun huv ↦ wlQuotient_coarsest (fun _ _ hxy ↦ wlSameColor_refines_leaders
      ((wlQuotient_eq_iff _ _ _ _ _ _).mp hxy))
      (wlQuotient_isStructuralEquitable_of_stabilized h2) T₁ huv⟩

/-- **Theorem 6 (WL Automated Discovery)** (`0729djhf.tex:281-284`). -/
theorem wl_discovery_theorem [Fintype V] (leaders : Set V) (D : Digraph V) (pat : V → V → α) :
    ∃ T ≤ Fintype.card V - 1, let π := wlQuotient leaders D pat T
      wlStabilized leaders D pat T ∧ (∀ u v : V, π u = π v → (u ∈ leaders ↔ v ∈ leaders)) ∧
      IsStructuralEquitable π D pat ∧
      ∀ {κ' : Type*} (π' : V → κ'), (∀ u v : V, π' u = π' v → (u ∈ leaders ↔ v ∈ leaders)) →
        IsStructuralEquitable π' D pat → ∀ u v : V, π' u = π' v → π u = π v := by
  obtain ⟨T, hTle, hstab⟩ := exists_wlStabilized_le_card_sub_one leaders D pat
  exact ⟨T, hTle, hstab,
    fun _ _ h ↦ wlSameColor_refines_leaders ((wlQuotient_eq_iff _ _ _ _ _ _).mp h),
    wlQuotient_isStructuralEquitable_of_stabilized hstab,
    fun π' hlead hπ' u v huv ↦ wlQuotient_coarsest hlead hπ' T huv⟩

/-- Macroscopic extended directed distance from `leaders` to `v` in `D`. -/
noncomputable def macroEdist (leaders : Set V) (D : Digraph V) (v : V) : ℕ∞ :=
  ⨅ l ∈ leaders, D.edist l v

/-- Macroscopic `ℕ`-valued BFS shortest-path level `l(v)` from `leaders` in `D`. -/
noncomputable def macroDist (leaders : Set V) (D : Digraph V) (v : V) : ℕ :=
  (macroEdist leaders D v).toNat

/-- Vertices reachable from `leaders` in at most `k` directed steps along `D`. -/
def reachableWithin [Fintype V] [DecidableEq V] (leaders : Finset V) (D : Digraph V)
    [DecidableRel D.Adj] : ℕ → Finset V
  | 0 => leaders
  | k + 1 => reachableWithin leaders D k ∪
      Finset.univ.filter (fun v ↦ ∃ u ∈ reachableWithin leaders D k, D.Adj u v)

/-- Computable `Option ℕ` BFS shortest-path distance from `leaders` to `v` in `D`. -/
def bfsEDist [Fintype V] [DecidableEq V] (leaders : Finset V) (D : Digraph V)
    [DecidableRel D.Adj] (v : V) : Option ℕ :=
  let s := (Finset.range (Fintype.card V)).filter (fun k ↦ v ∈ reachableWithin leaders D k)
  if h : s.Nonempty then some (s.min' h) else none

/-- Computable `ℕ`-valued BFS shortest-path level `l(v)` from `leaders` in `D`. -/
def bfsDist [Fintype V] [DecidableEq V] (leaders : Finset V) (D : Digraph V)
    [DecidableRel D.Adj] (v : V) : ℕ := (bfsEDist leaders D v).getD 0

theorem reachableWithin_iff_exists_edist_le [Fintype V] [DecidableEq V] (leaders : Finset V)
    (D : Digraph V) [DecidableRel D.Adj] :
    ∀ (k : ℕ) (v : V), v ∈ reachableWithin leaders D k ↔ ∃ l ∈ leaders, D.edist l v ≤ k := by
  intro k; induction k with
  | zero => intro v; simp [reachableWithin, Digraph.edist_eq_zero_iff]
  | succ k ih =>
    intro v; simp only [reachableWithin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, ih]
    refine ⟨?_, fun ⟨l, hl, hle⟩ ↦ ?_⟩
    · rintro (⟨l, hl, hle⟩ | ⟨u, ⟨l, hl, hle⟩, hadj⟩)
      · exact ⟨l, hl, hle.trans (by simp)⟩
      · exact ⟨l, hl, (D.edist_triangle l u v).trans
          (add_le_add hle (Digraph.edist_le_of_adj hadj))⟩
    · obtain ⟨p, hp⟩ := Digraph.edist_le_iff_exists_arrowWalk.mp hle
      let _ : Quiver V := ⟨D.AdjHom⟩
      cases p with
      | nil => exact Or.inl ⟨v, hl, by simp⟩
      | @cons u _ q e =>
        have hql : q.length ≤ k := by have : q.length + 1 ≤ k + 1 := hp; omega
        exact Or.inr ⟨u, ⟨l, hl, (Digraph.edist_le_length q).trans (Nat.cast_le.mpr hql)⟩, e.down⟩

private theorem edist_lt_card_of_ne_top [Fintype V] {D : Digraph V} {u v : V}
    (h : D.edist u v ≠ ⊤) : D.edist u v < Fintype.card V := by
  obtain ⟨p, hp, hlen⟩ :=
    Digraph.exists_isPath_length_eq_of_edist_eq_coe (ENat.natCast_toNat h).symm
  have hvlen : p.vertices.length = p.length + 1 := by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
      TauCeti.ArrowWalk.length_arrows]
  have hle := ((TauCeti.ArrowWalk.isPath_def p).mp hp).length_le_card
  rw [← ENat.natCast_toNat h, Nat.cast_lt, ← hlen]; omega

private theorem exists_edist_le_of_macroEdist_eq {leaders : Set V} {D : Digraph V} {v : V}
    {k : ℕ} (heq : macroEdist leaders D v = k) : ∃ l ∈ leaders, D.edist l v ≤ k := by
  by_contra hno; push Not at hno
  have hge : (k : ℕ∞) + 1 ≤ macroEdist leaders D v :=
    le_iInf₂ fun l hl ↦ Order.add_one_le_of_lt (hno l hl)
  rw [heq] at hge; exact absurd hge (not_le.mpr (by exact_mod_cast Nat.lt_succ_self k))

theorem bfsEDist_eq_some_iff_macroEdist [Fintype V] [DecidableEq V] (leaders : Finset V)
    (D : Digraph V) [DecidableRel D.Adj] (v : V) (k : ℕ) :
    bfsEDist leaders D v = some k ↔ macroEdist (leaders : Set V) D v = k := by
  dsimp only [bfsEDist]
  have hmem : ∀ {m : ℕ}, macroEdist (leaders : Set V) D v = m →
      m ∈ (Finset.range (Fintype.card V)).filter (fun n ↦ v ∈ reachableWithin leaders D n) := by
    intro m heq; obtain ⟨l, hl, hle⟩ := exists_edist_le_of_macroEdist_eq heq
    have hm_eq : D.edist l v = m := le_antisymm hle (heq ▸ iInf₂_le l hl)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.cast_lt.mp
      (hm_eq ▸ edist_lt_card_of_ne_top (hm_eq ▸ ENat.natCast_ne_top m))),
      (reachableWithin_iff_exists_edist_le leaders D m v).mpr ⟨l, hl, hle⟩⟩
  split_ifs with hs
  · simp only [Option.some.injEq]
    refine ⟨?_, fun heq ↦ le_antisymm (Finset.min'_le _ _ (hmem heq)) ?_⟩
    · rintro rfl
      obtain ⟨l, hl, hle⟩ := (reachableWithin_iff_exists_edist_le leaders D _ v).mp
        (Finset.mem_filter.mp (Finset.min'_mem _ hs)).2
      refine le_antisymm (iInf₂_le_of_le l hl hle) (le_iInf₂ fun l' hl' ↦ ?_)
      by_contra hlt; rw [not_le] at hlt
      have hne : D.edist l' v ≠ ⊤ :=
        ne_top_of_lt (hlt.trans (ENat.natCast_lt_top (Finset.min' _ hs)))
      have hcoe : (D.edist l' v).toNat < Finset.min' _ hs := by
        rw [← Nat.cast_lt (α := ℕ∞), ENat.natCast_toNat hne]; exact hlt
      exact absurd (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (hcoe.trans (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hs)).1)),
        (reachableWithin_iff_exists_edist_le leaders D _ v).mpr
          ⟨l', hl', (ENat.natCast_toNat hne).symm.le⟩⟩)) (not_le.mpr hcoe)
    · obtain ⟨l', hl', hmle⟩ := (reachableWithin_iff_exists_edist_le leaders D _ v).mp
        (Finset.mem_filter.mp (Finset.min'_mem _ hs)).2
      exact Nat.cast_le.mp ((heq.symm.trans_le (iInf₂_le l' hl')).trans hmle)
  · exact ⟨(by cases ·), fun heq ↦ absurd ⟨k, hmem heq⟩ hs⟩

theorem bfsEDist_eq_none_iff_macroEdist [Fintype V] [DecidableEq V] (leaders : Finset V)
    (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    bfsEDist leaders D v = none ↔ macroEdist (leaders : Set V) D v = ⊤ := by
  rw [Option.eq_none_iff_forall_ne_some]; simp_rw [ne_eq, bfsEDist_eq_some_iff_macroEdist]
  exact ⟨fun h ↦ by_contra fun hne ↦ h _ (ENat.natCast_toNat hne).symm,
    fun htop k hk ↦ absurd (htop ▸ hk) (ENat.natCast_ne_top k).symm⟩

theorem bfsDist_eq_macroDist [Fintype V] [DecidableEq V] (leaders : Finset V) (D : Digraph V)
    [DecidableRel D.Adj] (v : V) : bfsDist leaders D v = macroDist (leaders : Set V) D v := by
  rw [bfsDist, macroDist]; cases h : bfsEDist leaders D v with
  | none => rw [(bfsEDist_eq_none_iff_macroEdist leaders D v).mp h]; simp
  | some k => rw [(bfsEDist_eq_some_iff_macroEdist leaders D v k).mp h]; simp

/-- Shortest-path monotonicity along any arc `(u, v)`: `macroEdist D v ≤ macroEdist D u + 1`. -/
theorem macroEdist_le_add_one_of_adj (leaders : Set V) {D : Digraph V} {u v : V}
    (hadj : D.Adj u v) : macroEdist leaders D v ≤ macroEdist leaders D u + 1 := by
  rcases eq_or_ne (macroEdist leaders D u) ⊤ with htop | hne
  · simp [htop]
  · obtain ⟨l, hl, hle⟩ := exists_edist_le_of_macroEdist_eq (ENat.natCast_toNat hne).symm
    calc macroEdist leaders D v ≤ D.edist l v := iInf₂_le l hl
      _ ≤ D.edist l u + D.edist u v := D.edist_triangle l u v
      _ ≤ ((macroEdist leaders D u).toNat : ℕ∞) + 1 :=
        add_le_add hle (Digraph.edist_le_of_adj hadj)
      _ = macroEdist leaders D u + 1 := by rw [ENat.natCast_toNat hne]

private theorem macroDist_le_add_one_of_ne_top {leaders : Set V} {D : Digraph V} {u v : V}
    (hadj : D.Adj u v) (hne : macroEdist leaders D u ≠ ⊤) :
    macroDist leaders D v ≤ macroDist leaders D u + 1 := by
  have hle : macroEdist leaders D v ≤ ((macroDist leaders D u + 1 : ℕ) : ℕ∞) := calc
    macroEdist leaders D v ≤ macroEdist leaders D u + 1 := macroEdist_le_add_one_of_adj _ hadj
    _ = ((macroDist leaders D u + 1 : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_one, macroDist, ENat.natCast_toNat hne]
  have hv_ne : macroEdist leaders D v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  rw [← Nat.cast_le (α := ℕ∞), macroDist, ENat.natCast_toNat hv_ne]; exact hle

theorem macroDist_le_add_one_of_adj (leaders : Set V) {D : Digraph V} {u v : V}
    (hadj : D.Adj u v) (hreach : ∃ l ∈ leaders, Relation.ReflTransGen D.Adj l u) :
    macroDist leaders D v ≤ macroDist leaders D u + 1 :=
  let ⟨l, hl, hrt⟩ := hreach
  macroDist_le_add_one_of_ne_top hadj
    (ne_top_of_le_ne_top (Digraph.edist_ne_top_iff_reflTransGen.mpr hrt) (iInf₂_le l hl))

theorem bfsDist_le_add_one_of_adj [Fintype V] [DecidableEq V] (leaders : Finset V) (D : Digraph V)
    [DecidableRel D.Adj] {u v : V} (hadj : D.Adj u v)
    (hreach : ∃ l ∈ leaders, Relation.ReflTransGen D.Adj l u) :
    bfsDist leaders D v ≤ bfsDist leaders D u + 1 := by
  simpa [bfsDist_eq_macroDist] using macroDist_le_add_one_of_adj (leaders : Set V) hadj hreach

/-- Literal Step 4 shortcut set (`Algorithm 1` line 272) and proof that it is empty. -/
def wlStep4Shortcuts (leaders : Set V) (D : Digraph V) : Set (V × V) :=
  {e : V × V | D.Adj e.1 e.2 ∧ macroEdist leaders D e.1 ≠ ⊤ ∧
    macroDist leaders D e.2 > macroDist leaders D e.1 + 1}

theorem wlStep4Shortcuts_eq_empty (leaders : Set V) (D : Digraph V) :
    wlStep4Shortcuts leaders D = ∅ := by
  ext ⟨u, v⟩; simp only [wlStep4Shortcuts, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_and, not_lt]; exact fun hadj hne ↦ macroDist_le_add_one_of_ne_top hadj hne

theorem wlStep4Shortcuts_raw_eq_empty_of_reachable [Fintype V] [DecidableEq V]
    (leaders : Finset V) (D : Digraph V) [DecidableRel D.Adj]
    (hreach : ∀ v : V, ∃ l ∈ leaders, Relation.ReflTransGen D.Adj l v) :
    {e : V × V | D.Adj e.1 e.2 ∧ bfsDist leaders D e.2 > bfsDist leaders D e.1 + 1} = ∅ := by
  ext ⟨u, v⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
  exact fun hadj ↦ bfsDist_le_add_one_of_adj leaders D hadj (hreach u)

/-- Repaired deletion-based shortcut predicate: deleting `(u, v)` raises `v`'s level past
`l(u) + 1`. -/
def IsShortcutEdge (leaders : Set V) (D : Digraph V) (u v : V) : Prop :=
  D.Adj u v ∧ macroEdist leaders D u + 1 < macroEdist leaders (D \ ⟨fun x y ↦ x = u ∧ y = v⟩) v

/-- Repaired backbone-relative shortcut set: arcs `(u, v)` jumping `> 1` BFS level in `T`. -/
def backboneShortcuts (leaders : Set V) (T D : Digraph V) : Set (V × V) :=
  {e : V × V | D.Adj e.1 e.2 ∧ macroEdist leaders T e.1 + 1 < macroEdist leaders T e.2}

end MultiLayerWL

section InvariantAndObservability

variable {V ι κ : Type*}

/-- **Definition 5** (`0729djhf.tex:288`): `S` is structurally invariant controllable for `adm`.
-/
def IsInvariantControllableSubspace [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (adm : Set (MatrixWeightedNetwork V ι)) (S : Submodule ℝ (V × ι → ℝ)) : Prop :=
  ∀ G ∈ adm, S ≤ G.controllableSubspace

@[simp] theorem isInvariantControllableSubspace_iff_le_sscsSubspace [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (adm : Set (MatrixWeightedNetwork V ι))
    (S : Submodule ℝ (V × ι → ℝ)) : IsInvariantControllableSubspace adm S ↔ S ≤ sscsSubspace adm :=
  by simp [IsInvariantControllableSubspace, sscsSubspace_def]

theorem sscsSubspace_isInvariantControllableSubspace [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] (adm : Set (MatrixWeightedNetwork V ι)) :
    IsInvariantControllableSubspace adm (sscsSubspace adm) := fun _ hG ↦ sscsSubspace_le_of_mem hG

/-- Canonical embedding of `W : Submodule ℝ (V × ι → ℝ)` into `EuclideanSpace ℝ (V × ι)`. -/
noncomputable def toEuclideanSubspace
    (W : Submodule ℝ (V × ι → ℝ)) : Submodule ℝ (EuclideanSpace ℝ (V × ι)) :=
  W.comap (EuclideanSpace.equiv (V × ι) ℝ).toLinearMap

@[simp] theorem mem_toEuclideanSubspace_iff (W : Submodule ℝ (V × ι → ℝ))
    (x : EuclideanSpace ℝ (V × ι)) :
    x ∈ toEuclideanSubspace W ↔ EuclideanSpace.equiv (V × ι) ℝ x ∈ W := Iff.rfl

theorem finrank_toEuclideanSubspace (W : Submodule ℝ (V × ι → ℝ)) :
    Module.finrank ℝ (toEuclideanSubspace W) = Module.finrank ℝ W := by
  let e := (EuclideanSpace.equiv (V × ι) ℝ).toLinearEquiv
  exact LinearEquiv.finrank_eq
    { toFun := fun x ↦ ⟨e x.1, x.2⟩, invFun := fun y ↦ ⟨e.symm y.1, e.apply_symm_apply y.1 ▸ y.2⟩,
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1),
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1),
      map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1),
      map_smul' := fun c x ↦ Subtype.ext (e.map_smul c x.1) }

theorem toEuclideanSubspace_mono {W₁ W₂ : Submodule ℝ (V × ι → ℝ)} (h : W₁ ≤ W₂) :
    toEuclideanSubspace W₁ ≤ toEuclideanSubspace W₂ := Submodule.comap_mono h

/-- Euclidean orthogonal complement `Wᗮ` inside `EuclideanSpace ℝ (V × ι)`. -/
noncomputable def invariantUncontrollableSubspace [Fintype V] [Fintype ι]
    (W : Submodule ℝ (V × ι → ℝ)) : Submodule ℝ (EuclideanSpace ℝ (V × ι)) :=
  (toEuclideanSubspace W)ᗮ

@[simp] theorem mem_invariantUncontrollableSubspace_iff [Fintype V] [Fintype ι]
    (W : Submodule ℝ (V × ι → ℝ)) (x : EuclideanSpace ℝ (V × ι)) :
    x ∈ invariantUncontrollableSubspace W ↔
      ∀ y : EuclideanSpace ℝ (V × ι), EuclideanSpace.equiv (V × ι) ℝ y ∈ W → ⟪y, x⟫_ℝ = 0 :=
  Iff.rfl

theorem mem_invariantUncontrollableSubspace_iff_dotProduct [Fintype V] [Fintype ι]
    (W : Submodule ℝ (V × ι → ℝ)) (x : EuclideanSpace ℝ (V × ι)) :
    x ∈ invariantUncontrollableSubspace W ↔
      ∀ y ∈ W, dotProduct (EuclideanSpace.equiv (V × ι) ℝ x) y = 0 := by
  rw [mem_invariantUncontrollableSubspace_iff]; refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have hm : (EuclideanSpace.equiv (V × ι) ℝ) ((EuclideanSpace.equiv (V × ι) ℝ).symm y) ∈ W := by
      rw [ContinuousLinearEquiv.apply_symm_apply]; exact hy
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using
      h ((EuclideanSpace.equiv (V × ι) ℝ).symm y) hm
  · simpa [PiLp.inner_apply, dotProduct, mul_comm] using h (EuclideanSpace.equiv (V × ι) ℝ y) hy

theorem finrank_invariantUncontrollableSubspace [Fintype V] [Fintype ι]
    (W : Submodule ℝ (V × ι → ℝ)) : Module.finrank ℝ (invariantUncontrollableSubspace W) =
      Fintype.card V * Fintype.card ι - Module.finrank ℝ W := by
  have hadd := Submodule.finrank_add_finrank_orthogonal (toEuclideanSubspace W)
  have htot : Module.finrank ℝ (EuclideanSpace ℝ (V × ι)) = Fintype.card V * Fintype.card ι := by
    rw [(EuclideanSpace.equiv (V × ι) ℝ).toLinearEquiv.finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_prod]
  rw [finrank_toEuclideanSubspace, htot] at hadd
  change Module.finrank ℝ W + Module.finrank ℝ (invariantUncontrollableSubspace W) =
    Fintype.card V * Fintype.card ι at hadd; omega

/-- **Theorem 7 (Strict SSCS dimension deficit & orthogonal complement bounds)**
(`0729djhf.tex:290-296`). -/
theorem finrank_sscsSubspace_lt [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype κ] [DecidableEq κ] (adm : Set (MatrixWeightedNetwork V ι))
    {G_jm : MatrixWeightedNetwork V ι} (hG : G_jm ∈ adm) {π : V → κ}
    (hπ : IsMatrixEquitable π G_jm.adj)
    (hsingle : ∀ l ∈ G_jm.leaders, ∀ u : V, π u = π l → u = l)
    (hlt : Fintype.card κ < Fintype.card V) :
    Module.finrank ℝ (sscsSubspace adm) < Fintype.card V * Fintype.card ι :=
  (finrank_sscsSubspace_le adm hG hπ hsingle).trans_lt
    (Nat.mul_lt_mul_of_pos_right hlt Fintype.card_pos)

theorem le_finrank_invariantUncontrollableSubspace_sscs [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (adm : Set (MatrixWeightedNetwork V ι))
    {G_jm : MatrixWeightedNetwork V ι} (hG : G_jm ∈ adm) {π : V → κ}
    (hπ : IsMatrixEquitable π G_jm.adj)
    (hsingle : ∀ l ∈ G_jm.leaders, ∀ u : V, π u = π l → u = l) :
    Fintype.card V * Fintype.card ι - Fintype.card κ * Fintype.card ι ≤
      Module.finrank ℝ (invariantUncontrollableSubspace (sscsSubspace adm)) := by
  rw [finrank_invariantUncontrollableSubspace]
  have hle := finrank_sscsSubspace_le adm hG hπ hsingle; omega

theorem invariantUncontrollableSubspace_sscs_ne_bot [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    (adm : Set (MatrixWeightedNetwork V ι)) {G_jm : MatrixWeightedNetwork V ι} (hG : G_jm ∈ adm)
    {π : V → κ} (hπ : IsMatrixEquitable π G_jm.adj)
    (hsingle : ∀ l ∈ G_jm.leaders, ∀ u : V, π u = π l → u = l)
    (hlt : Fintype.card κ < Fintype.card V) :
    0 < Module.finrank ℝ (invariantUncontrollableSubspace (sscsSubspace adm)) ∧
      invariantUncontrollableSubspace (sscsSubspace adm) ≠ ⊥ := by
  have hlt_mul := Nat.mul_lt_mul_of_pos_right hlt (Fintype.card_pos (α := ι))
  have hle := le_finrank_invariantUncontrollableSubspace_sscs adm hG hπ hsingle
  refine ⟨by omega, fun hbot ↦ ?_⟩; rw [hbot, finrank_bot] at hle; omega

/-- **Theorem 7 (Isolated uncontrollable state)** (`0729djhf.tex:290-296`): there exists a
nonzero state `x ∈ (sscsSubspace adm)ᗮ` outside `sscsSubspace adm`. -/
theorem exists_nonzero_uncontrollable_state [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    (adm : Set (MatrixWeightedNetwork V ι)) {G_jm : MatrixWeightedNetwork V ι} (hG : G_jm ∈ adm)
    {π : V → κ} (hπ : IsMatrixEquitable π G_jm.adj)
    (hsingle : ∀ l ∈ G_jm.leaders, ∀ u : V, π u = π l → u = l)
    (hlt : Fintype.card κ < Fintype.card V) :
    ∃ x : EuclideanSpace ℝ (V × ι), x ≠ 0 ∧
      x ∈ invariantUncontrollableSubspace (sscsSubspace adm) ∧
      EuclideanSpace.equiv (V × ι) ℝ x ∉ sscsSubspace adm := by
  obtain ⟨x, hxmem, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (invariantUncontrollableSubspace_sscs_ne_bot adm hG hπ hsingle hlt).2
  refine ⟨x, hxne, hxmem, fun hmem ↦ ?_⟩
  have hxinf : x ∈ toEuclideanSubspace (sscsSubspace adm) ⊓
      invariantUncontrollableSubspace (sscsSubspace adm) := ⟨hmem, hxmem⟩
  rw [invariantUncontrollableSubspace,
    (toEuclideanSubspace (sscsSubspace adm)).inf_orthogonal_eq_bot, Submodule.mem_bot] at hxinf
  exact hxne hxinf

/-- **Theorem 7 (Uniform invariant uncontrollable subspace across a symmetric family)**. -/
theorem invariantUncontrollableSubspace_uniform [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    (adm : Set (MatrixWeightedNetwork V ι)) {π : V → κ}
    (hπ : ∀ G ∈ adm, IsMatrixEquitable π G.adj)
    (hsingle : ∀ G ∈ adm, ∀ l ∈ G.leaders, ∀ u : V, π u = π l → u = l)
    (hlt : Fintype.card κ < Fintype.card V) :
    invariantUncontrollableSubspace (LinearMap.range (charMatrix π ι).mulVecLin) ≤
        (⨅ G ∈ adm, invariantUncontrollableSubspace G.controllableSubspace) ∧
      Fintype.card V * Fintype.card ι - Fintype.card κ * Fintype.card ι ≤
        Module.finrank ℝ ((⨅ G ∈ adm, invariantUncontrollableSubspace G.controllableSubspace) :
          Submodule ℝ (EuclideanSpace ℝ (V × ι))) ∧
      (⨅ G ∈ adm, invariantUncontrollableSubspace G.controllableSubspace) ≠ ⊥ := by
  have hle_iInf : invariantUncontrollableSubspace (LinearMap.range (charMatrix π ι).mulVecLin) ≤
      ⨅ G ∈ adm, invariantUncontrollableSubspace G.controllableSubspace :=
    le_iInf₂ fun G hG ↦ Submodule.orthogonal_le (toEuclideanSubspace_mono
      (controllableSubspace_le_range_charMatrix G (hπ G hG) (hsingle G hG)))
  have hchar_dim : Fintype.card V * Fintype.card ι - Fintype.card κ * Fintype.card ι ≤
      Module.finrank ℝ (invariantUncontrollableSubspace
        (LinearMap.range (charMatrix π ι).mulVecLin)) := by
    rw [finrank_invariantUncontrollableSubspace]
    have hfr := finrank_range_charMatrix_le (ι := ι) π; omega
  have hdim_iInf := hchar_dim.trans (Submodule.finrank_mono hle_iInf)
  refine ⟨hle_iInf, hdim_iInf, fun hbot ↦ ?_⟩
  have hlt_mul := Nat.mul_lt_mul_of_pos_right hlt (Fintype.card_pos (α := ι))
  rw [hbot, finrank_bot] at hdim_iInf; omega

/-- **Lemma 3 (Duality matrix, subspace, rank, and observability identities)**
(`0729djhf.tex:302-308`). -/
theorem observabilityMatrix_transpose_eq_controllabilityMatrix {m k R : Type*} [Fintype m]
    [DecidableEq m] [CommRing R] (L : Matrix m m R) (M : Matrix m k R) :
    Matrix.observabilityMatrix L Mᵀ = (Matrix.controllabilityMatrix Lᵀ M)ᵀ := by
  ext p j; rw [Matrix.observabilityMatrix_apply, Matrix.transpose_apply,
    Matrix.controllabilityMatrix_apply]
  have h := congrFun (congrFun ((Mᵀ * L ^ (p.1 : ℕ)).transpose_transpose) p.2) j
  rw [Matrix.transpose_mul, Matrix.transpose_pow, Matrix.transpose_transpose] at h; exact h.symm

theorem observabilitySubspace_transpose_eq {m k R : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    [CommRing R] (L : Matrix m m R) (M : Matrix m k R) :
    Matrix.observabilitySubspace L Mᵀ = Matrix.controllabilitySubspace Lᵀ M := by
  rw [Matrix.observabilitySubspace_def, Matrix.controllabilitySubspace_def,
    observabilityMatrix_transpose_eq_controllabilityMatrix, Matrix.transpose_transpose]

theorem observabilityRank_transpose_eq {m k R : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    [CommRing R] (L : Matrix m m R) (M : Matrix m k R) :
    Matrix.observabilityRank L Mᵀ = Matrix.controllabilityRank Lᵀ M := by
  rw [Matrix.observabilityRank_def, Matrix.controllabilityRank_def,
    observabilitySubspace_transpose_eq]

theorem isObservable_transpose_iff_isControllable {m k K : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [Field K] (L : Matrix m m K) (M : Matrix m k K) :
    Matrix.IsObservable L Mᵀ ↔ Matrix.IsControllable Lᵀ M := by
  rw [← Matrix.observabilityRank_eq_card_iff_isObservable,
    ← Matrix.controllabilityRank_eq_card_iff_isControllable, observabilityRank_transpose_eq]

theorem observabilityRank_network_dual [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (G : MatrixWeightedNetwork V ι) (sensors : Finset V) :
    Matrix.observabilityRank G.systemMatrix (leaderInputMatrix sensors ι ℝ)ᵀ =
      Matrix.controllabilityRank G.systemMatrixᵀ (leaderInputMatrix sensors ι ℝ) :=
  observabilityRank_transpose_eq G.systemMatrix (leaderInputMatrix sensors ι ℝ)

theorem isObservable_network_dual_iff [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (G : MatrixWeightedNetwork V ι) (sensors : Finset V) :
    Matrix.IsObservable G.systemMatrix (leaderInputMatrix sensors ι ℝ)ᵀ ↔
      Matrix.IsControllable G.systemMatrixᵀ (leaderInputMatrix sensors ι ℝ) :=
  isObservable_transpose_iff_isControllable G.systemMatrix (leaderInputMatrix sensors ι ℝ)

/-- Transposed adjacency blocks `dualAdj G i j = (G.adj j i)ᵀ` (`Theorem 8`, `0729djhf.tex:312`).
-/
def dualAdj (G : MatrixWeightedNetwork V ι) (i j : V) : Matrix ι ι ℝ := (G.adj j i)ᵀ

@[simp] theorem dualAdj_apply (G : MatrixWeightedNetwork V ι) (i j : V) (a b : ι) :
    dualAdj G i j a b = G.adj j i b a := rfl

private theorem systemMatrix_transpose_mul_charMatrix_apply [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [DecidableEq κ] (G : MatrixWeightedNetwork V ι) (π : V → κ)
    (r : V) (a : ι) (j : κ) (b : ι) :
    (G.systemMatrixᵀ * charMatrix π ι) (r, a) (j, b) =
      if π r = j then G.dynᵀ a b - (G.inDegree r)ᵀ a b +
        (∑ t ∈ Finset.univ.filter (fun t ↦ π t = j), dualAdj G r t) a b
      else (∑ t ∈ Finset.univ.filter (fun t ↦ π t = j), dualAdj G r t) a b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ t : V, ∑ k : ι, G.systemMatrixᵀ (r, a) (t, k) * charMatrix π ι (t, k) (j, b) =
      if π t = j then G.systemMatrix (t, b) (r, a) else 0 :=
    fun t ↦ by by_cases hpt : π t = j <;> simp [hpt]
  simp_rw [hinner, ← Finset.sum_filter]
  by_cases hpr : π r = j
  · simp only [hpr, ↓reduceIte]
    have hsplit : ∑ t ∈ Finset.univ.filter (fun t ↦ π t = j), G.systemMatrix (t, b) (r, a) =
        G.systemMatrix (r, b) (r, a) + ∑ t ∈ (Finset.univ.filter (fun t ↦ π t = j)).erase r,
          G.systemMatrix (t, b) (r, a) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpr⟩)]
    have h1 : ∑ t ∈ (Finset.univ.filter (fun t ↦ π t = j)).erase r,
        G.systemMatrix (t, b) (r, a) =
        ∑ t ∈ (Finset.univ.filter (fun t ↦ π t = j)).erase r, dualAdj G r t a b :=
      Finset.sum_congr rfl fun t ht ↦ by simp [(Finset.mem_erase.mp ht).1]
    have hoff : ∑ t ∈ (Finset.univ.filter (fun t ↦ π t = j)).erase r,
        G.systemMatrix (t, b) (r, a) =
        (∑ t ∈ Finset.univ.filter (fun t ↦ π t = j), dualAdj G r t) a b := by
      rw [h1, Matrix.sum_apply, ← Finset.add_sum_erase _ _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpr⟩)]; simp [G.adj_diag r]
    rw [hsplit, G.systemMatrix_apply r r b a, hoff]
    simp only [↓reduceIte, Matrix.sub_apply, Matrix.transpose_apply]
  · simp only [hpr, ↓reduceIte, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun t ht ↦ by
      have htr : t ≠ r := fun h ↦ hpr (h ▸ (Finset.mem_filter.mp ht).2); simp [htr]

/-- Quotient matrix intertwiner for `G.systemMatrixᵀ`: when `π` is equitable for `dualAdj G` and
`G.inDegree` is constant on every cell of `π`, `G.systemMatrixᵀ * P_π = P_π * L_π`. -/
theorem exists_quotientMatrix_systemMatrix_transpose [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (G : MatrixWeightedNetwork V ι) {π : V → κ}
    (hπ : IsMatrixEquitable π (dualAdj G))
    (hdeg : ∀ r s : V, π r = π s → G.inDegree r = G.inDegree s) :
    ∃ L_π : Matrix (κ × ι) (κ × ι) ℝ,
      G.systemMatrixᵀ * charMatrix π ι = charMatrix π ι * L_π := by
  classical
  let L_π : Matrix (κ × ι) (κ × ι) ℝ := Matrix.of fun p q ↦ if h : ∃ v : V, π v = p.1 then
    (G.systemMatrixᵀ * charMatrix π ι) (Classical.choose h, p.2) (q.1, q.2) else 0
  refine ⟨L_π, ?_⟩; ext ⟨r, a⟩ ⟨j, b⟩
  have hcol : ∑ c : κ, ∑ k : ι, charMatrix π ι (r, a) (c, k) * L_π (c, k) (j, b) =
      L_π (π r, a) (j, b) := by
    rw [Finset.sum_eq_single (π r)]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [Ne.symm hka]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro c _ hcr; simp [Ne.symm hcr]
    · intro hpr; exact absurd (Finset.mem_univ (π r)) hpr
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, hcol]
  dsimp only [L_π, Matrix.of_apply]; split_ifs with hex
  · set r₀ := Classical.choose hex; have hpr₀ : π r₀ = π r := Classical.choose_spec hex
    rw [← Fintype.sum_prod_type (f := fun p : V × ι ↦
          G.systemMatrixᵀ (r, a) p * charMatrix π ι p (j, b)),
      ← Matrix.mul_apply, systemMatrix_transpose_mul_charMatrix_apply,
      systemMatrix_transpose_mul_charMatrix_apply, hpr₀]
    by_cases hpr : π r = j
    · simp only [hpr, ↓reduceIte]; rw [hπ r r₀ hpr₀.symm j, hdeg r r₀ hpr₀.symm]
    · simp only [hpr, ↓reduceIte]; rw [hπ r r₀ hpr₀.symm j]
  · exact absurd ⟨r, rfl⟩ hex

/-- Observability subspace bound whenever `G.systemMatrixᵀ` intertwines `charMatrix π ι`. -/
theorem observabilitySubspace_le_range_charMatrix_of_dual_intertwines [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (G : MatrixWeightedNetwork V ι)
    (sensors : Finset V) {π : V → κ}
    (hL : ∃ L_π : Matrix (κ × ι) (κ × ι) ℝ,
      G.systemMatrixᵀ * charMatrix π ι = charMatrix π ι * L_π)
    (hsingle : ∀ l ∈ sensors, ∀ u : V, π u = π l → u = l) :
    Matrix.observabilitySubspace G.systemMatrix (leaderInputMatrix sensors ι ℝ)ᵀ ≤
      LinearMap.range (charMatrix π ι).mulVecLin := by
  obtain ⟨L_π, hL_eq⟩ := hL
  rw [observabilitySubspace_transpose_eq, Matrix.controllabilitySubspace_eq_reachableSubmodule,
    Matrix.reachableSubmodule_def]
  refine iSup_le fun k ↦ ?_; induction k with
  | zero => simpa using range_leaderInputMatrix_le_range_charMatrix sensors hsingle
  | succ k ih =>
    rintro x ⟨u, rfl⟩; obtain ⟨y, hy⟩ := ih ⟨u, rfl⟩; refine ⟨L_π *ᵥ y, ?_⟩
    calc (charMatrix π ι).mulVecLin (L_π *ᵥ y) = (charMatrix π ι * L_π) *ᵥ y := by
          simp [Matrix.mulVec_mulVec]
      _ = (G.systemMatrixᵀ * charMatrix π ι) *ᵥ y := by rw [← hL_eq]
      _ = G.systemMatrixᵀ *ᵥ ((charMatrix π ι).mulVecLin y) := by simp [Matrix.mulVec_mulVec]
      _ = (G.systemMatrixᵀ ^ (k + 1) * leaderInputMatrix sensors ι ℝ) *ᵥ u := by
          rw [hy]; simp [pow_succ', Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- **Theorem 8 (Strong Structural Observability Subspace & Rank Bounds)** (`0729djhf.tex`). -/
theorem observabilitySubspace_le_range_charMatrix_of_dual_equitable [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (G : MatrixWeightedNetwork V ι)
    (sensors : Finset V) {π : V → κ} (hπ : IsMatrixEquitable π (dualAdj G))
    (hdeg : ∀ r s : V, π r = π s → G.inDegree r = G.inDegree s)
    (hsingle : ∀ l ∈ sensors, ∀ u : V, π u = π l → u = l) :
    Matrix.observabilitySubspace G.systemMatrix (leaderInputMatrix sensors ι ℝ)ᵀ ≤
      LinearMap.range (charMatrix π ι).mulVecLin :=
  observabilitySubspace_le_range_charMatrix_of_dual_intertwines G sensors
    (exists_quotientMatrix_systemMatrix_transpose G hπ hdeg) hsingle

theorem observabilityRank_le_of_dual_equitable [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (G : MatrixWeightedNetwork V ι)
    (sensors : Finset V) {π : V → κ} (hπ : IsMatrixEquitable π (dualAdj G))
    (hdeg : ∀ r s : V, π r = π s → G.inDegree r = G.inDegree s)
    (hsingle : ∀ l ∈ sensors, ∀ u : V, π u = π l → u = l) :
    Matrix.observabilityRank G.systemMatrix (leaderInputMatrix sensors ι ℝ)ᵀ ≤
      Fintype.card κ * Fintype.card ι := by
  rw [Matrix.observabilityRank_def]
  exact (Submodule.finrank_mono
    (observabilitySubspace_le_range_charMatrix_of_dual_equitable G sensors hπ hdeg hsingle)).trans
    (finrank_range_charMatrix_le π)

/-- Strong structural observable subspace (SSOS) across an admissible family `adm`. -/
noncomputable def ssoSubspace [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (adm : Set (MatrixWeightedNetwork V ι)) (sensors : Finset V) : Submodule ℝ (V × ι → ℝ) :=
  ⨅ G ∈ adm, Matrix.observabilitySubspace G.systemMatrix (leaderInputMatrix sensors ι ℝ)ᵀ

/-- Minimum observability rank across an admissible family `adm` with sensor set `sensors`. -/
noncomputable def ssoMinDim [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (adm : Set (MatrixWeightedNetwork V ι)) (sensors : Finset V) : ℕ :=
  sInf ((fun G ↦ Matrix.observabilityRank G.systemMatrix (leaderInputMatrix sensors ι ℝ)ᵀ) '' adm)

/-- **Theorem 8 (SSOS dimension and minimum rank bounds across `adm`)** (`0729djhf.tex`). -/
theorem finrank_ssoSubspace_le_of_dual_equitable [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (adm : Set (MatrixWeightedNetwork V ι))
    (sensors : Finset V) {G_dual : MatrixWeightedNetwork V ι} (hG : G_dual ∈ adm) {π : V → κ}
    (hπ : IsMatrixEquitable π (dualAdj G_dual))
    (hdeg : ∀ r s : V, π r = π s → G_dual.inDegree r = G_dual.inDegree s)
    (hsingle : ∀ l ∈ sensors, ∀ u : V, π u = π l → u = l) :
    Module.finrank ℝ (ssoSubspace adm sensors) ≤ Fintype.card κ * Fintype.card ι :=
  (Submodule.finrank_mono ((iInf₂_le G_dual hG).trans
    (observabilitySubspace_le_range_charMatrix_of_dual_equitable G_dual sensors hπ hdeg
      hsingle))).trans (finrank_range_charMatrix_le π)

theorem ssoMinDim_le_of_dual_equitable [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (adm : Set (MatrixWeightedNetwork V ι)) (sensors : Finset V)
    {G_dual : MatrixWeightedNetwork V ι} (hG : G_dual ∈ adm) {π : V → κ}
    (hπ : IsMatrixEquitable π (dualAdj G_dual))
    (hdeg : ∀ r s : V, π r = π s → G_dual.inDegree r = G_dual.inDegree s)
    (hsingle : ∀ l ∈ sensors, ∀ u : V, π u = π l → u = l) :
    ssoMinDim adm sensors ≤ Fintype.card κ * Fintype.card ι := by
  have hmem : Matrix.observabilityRank G_dual.systemMatrix (leaderInputMatrix sensors ι ℝ)ᵀ ∈
      (fun G ↦ Matrix.observabilityRank G.systemMatrix (leaderInputMatrix sensors ι ℝ)ᵀ) ''
        adm := ⟨G_dual, hG, rfl⟩
  exact (Nat.sInf_le hmem).trans
    (observabilityRank_le_of_dual_equitable G_dual sensors hπ hdeg hsingle)

end InvariantAndObservability

end Papers.arxiv_2607_27852
