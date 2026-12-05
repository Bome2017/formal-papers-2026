module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Grätz, "A Denotational Semantics for
   Synchronized Regular Expressions (extended version)", arXiv:2608.18007,
   https://arxiv.org/abs/2608.18007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18007.Defs
import Papers.arxiv_2608_18007.Concretizations
import Papers.arxiv_2608_18007.PartialConcretizations
import Papers.arxiv_2608_18007.Pumping
import Mathlib.Tactic.Linarith

/-!
# Closure and Non-Closure Properties of Pure and Full Synchronized Languages

This file formalizes Section 6 (`main.tex:763-816`) of `arXiv:2608.18007`:
- Closure of pure and full synchronized languages under union (`isPureSynchronized_union`,
  `isFullSynchronized_union`, `main.tex:769-775`);
- Closure of pure and full synchronized languages under concatenation (`isPureSynchronized_mul`,
  `isFullSynchronized_mul`, `main.tex:777-783`);
- Closure of pure synchronized languages under Kleene star (`isPureSynchronized_kstar`,
  `main.tex:791-799`; the full-sregex Kleene star closure `isFullSynchronized_kstar` lives in
  `FullStarClosure.lean`);
- Non-closure of pure synchronized languages under intersection
  (`not_closed_inter_pureSynchronized`, `main.tex:803-812`) and complement
  (`not_closed_compl_pureSynchronized`, `main.tex:814-816`).
-/

namespace Papers.arxiv_2608_18007

public section

universe u v w

/-! ### Label-Allocation Helpers over Infinite Label Sets -/

section LabelHelpers

variable {L : Type v}

/-- Over an infinite label type, any finite list of labels omits some label. -/
private theorem exists_fresh_label [Infinite L] (ls : List L) : ∃ l : L, l ∉ ls := by
  classical
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset ls.toFinset
  exact ⟨l, by simpa using hl⟩

/-- Over an infinite label type, there exists a permutation of `L` mapping every label in `ls₂`
outside `ls₁`. -/
private theorem exists_perm_disjoint [Infinite L] (ls₁ ls₂ : List L) :
    ∃ e : Equiv.Perm L, ∀ l ∈ ls₂, e l ∉ ls₁ := by
  classical
  induction ls₂ with
  | nil => exact ⟨Equiv.refl L, fun _ h => by cases h⟩
  | cons a as ih =>
    obtain ⟨e₀, he₀⟩ := ih
    obtain ⟨b, hb⟩ := exists_fresh_label (ls₁ ++ (a :: as).map e₀)
    have hb₁ : b ∉ ls₁ := fun h => hb (List.mem_append_left _ h)
    have hb₂ : b ∉ (a :: as).map e₀ := fun h => hb (List.mem_append_right _ h)
    refine ⟨e₀.trans (Equiv.swap (e₀ a) b), fun l hl => ?_⟩
    simp only [Equiv.trans_apply]
    rcases List.mem_cons.mp hl with rfl | hmem
    · simp only [Equiv.swap_apply_left]
      exact hb₁
    · by_cases heq : e₀ l = e₀ a
      · rw [heq, Equiv.swap_apply_left]
        exact hb₁
      · have hneb : e₀ l ≠ b := fun h =>
          hb₂ (h ▸ List.mem_map_of_mem (List.mem_cons_of_mem a hmem))
        rw [Equiv.swap_apply_of_ne_of_ne heq hneb]
        exact he₀ l hmem

/-- Subset-restricted homomorphism invariance for `evalFull`. -/
private theorem evalFull_hom_on {I₁ I₂ : Type*} {α : Type u}
    (C₁ : Concretization I₁ L) (hfull₁ : C₁.IsFull)
    (C₂ : Concretization I₂ L) (hfull₂ : C₂.IsFull)
    (P : I₁ → Prop) (π : I₁ → I₂) (s : FullSRegex α L)
    (hP_par : ∀ i, P i → P (C₁.parent hfull₁ i))
    (hP_star : ∀ l ∈ s.labelsList, ∀ i, P i → ∀ j ∈ C₁.star l i, P j)
    (halt : ∀ l ∈ s.labelsList, ∀ i, P i → C₁.alt l i = C₂.alt l (π i))
    (hstar : ∀ l ∈ s.labelsList, ∀ i, P i → (C₁.star l i).map π = C₂.star l (π i))
    (hpar : ∀ i, P i → π (C₁.parent hfull₁ i) = C₂.parent hfull₂ (π i)) :
    ∀ i, P i → C₁.evalFull hfull₁ s i = C₂.evalFull hfull₂ s (π i) := by
  induction s with
  | empty => intro _ _; simp
  | epsilon => intro _ _; simp
  | char _ => intro _ _; simp
  | concat r t ihr iht =>
    intro i hi
    have hr := ihr (fun l hl => hP_star l (by simp [hl]))
      (fun l hl => halt l (by simp [hl]))
      (fun l hl => hstar l (by simp [hl])) i hi
    have ht := iht (fun l hl => hP_star l (by simp [hl]))
      (fun l hl => halt l (by simp [hl]))
      (fun l hl => hstar l (by simp [hl])) i hi
    cases h1 : C₁.evalFull hfull₁ (r.concat t) i with
    | some w =>
      obtain ⟨w₁, w₂, hw₁, hw₂, rfl⟩ :=
        (Concretization.evalFull_concat_eq_some C₁ hfull₁ r t i w).mp h1
      rw [hr] at hw₁; rw [ht] at hw₂
      exact ((Concretization.evalFull_concat_eq_some C₂ hfull₂ r t (π i) _).mpr
        ⟨w₁, w₂, hw₁, hw₂, rfl⟩).symm
    | none =>
      cases h2 : C₂.evalFull hfull₂ (r.concat t) (π i) with
      | none => rfl
      | some w =>
        obtain ⟨w₁, w₂, hw₁, hw₂, rfl⟩ :=
          (Concretization.evalFull_concat_eq_some C₂ hfull₂ r t (π i) w).mp h2
        rw [← hr] at hw₁; rw [← ht] at hw₂
        have := (Concretization.evalFull_concat_eq_some C₁ hfull₁ r t i _).mpr
          ⟨w₁, w₂, hw₁, hw₂, rfl⟩
        rw [h1] at this; cases this
  | alt l r t ihr iht =>
    intro i hi
    rw [Concretization.evalFull_alt_eq, Concretization.evalFull_alt_eq]
    rw [halt l (by simp) i hi]
    cases C₂.alt l (π i)
    · exact ihr (fun l' hl' => hP_star l' (by simp [hl']))
        (fun l' hl' => halt l' (by simp [hl']))
        (fun l' hl' => hstar l' (by simp [hl'])) i hi
    · exact iht (fun l' hl' => hP_star l' (by simp [hl']))
        (fun l' hl' => halt l' (by simp [hl']))
        (fun l' hl' => hstar l' (by simp [hl'])) i hi
  | star l r ihr =>
    intro i hi
    have hst := hstar l (by simp) i hi
    have hmap : (C₁.star l i).mapM (C₁.evalFull hfull₁ r) =
        (C₂.star l (π i)).mapM (C₂.evalFull hfull₂ r) := by
      rw [← hst]
      have hmem : ∀ j ∈ C₁.star l i, C₁.evalFull hfull₁ r j = C₂.evalFull hfull₂ r (π j) :=
        fun j hj => ihr (fun l' hl' => hP_star l' (by simp [hl']))
          (fun l' hl' => halt l' (by simp [hl']))
          (fun l' hl' => hstar l' (by simp [hl']))
          j (hP_star l (by simp) i hi j hj)
      generalize C₁.star l i = js at hmem ⊢
      induction js with
      | nil => rfl
      | cons j js ihjs =>
        rw [List.map_cons, List.mapM_cons, List.mapM_cons, hmem j (List.mem_cons_self ..),
          ihjs (fun z hz => hmem z (List.mem_cons_of_mem _ hz))]
    cases h1 : C₁.evalFull hfull₁ (.star l r) i with
    | some w =>
      obtain ⟨ws, hws, rfl⟩ := (Concretization.evalFull_star_eq_some C₁ hfull₁ l r i w).mp h1
      rw [hmap] at hws
      exact ((Concretization.evalFull_star_eq_some C₂ hfull₂ l r (π i) _).mpr ⟨ws, hws, rfl⟩).symm
    | none =>
      cases h2 : C₂.evalFull hfull₂ (.star l r) (π i) with
      | none => rfl
      | some w =>
        obtain ⟨ws, hws, rfl⟩ :=
          (Concretization.evalFull_star_eq_some C₂ hfull₂ l r (π i) w).mp h2
        rw [← hmap] at hws
        have := (Concretization.evalFull_star_eq_some C₁ hfull₁ l r i _).mpr ⟨ws, hws, rfl⟩
        rw [h1] at this; cases this
  | up r ihr =>
    intro i hi
    rw [Concretization.evalFull_up, Concretization.evalFull_up, ← hpar i hi]
    exact ihr hP_star halt hstar (C₁.parent hfull₁ i) (hP_par i hi)

end LabelHelpers

/-! ### Closure under Union (`main.tex:769-775`) -/

section UnionClosure

variable {α : Type u} {L : Type v}

/-- **Section 6, Proposition 1 (`main.tex:769-775`, pure case)**: pure synchronized languages over
an infinite label set are closed under union `M₁ + M₂` (`M₁ ∪ M₂`). -/
theorem isPureSynchronized_union [Infinite L] {M₁ M₂ : Language α}
    (h₁ : IsPureSynchronized L M₁) (h₂ : IsPureSynchronized L M₂) :
    IsPureSynchronized L (M₁ + M₂) := by
  rw [isPureSynchronized_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨s₁, rfl⟩
  rcases h₂ with ⟨s₂, rfl⟩
  obtain ⟨l, hl⟩ := exists_fresh_label (s₁.labelsList ++ s₂.labelsList)
  refine ⟨.alt l s₁ s₂, PureSRegex.lang_alt_of_fresh l s₁ s₂
    (fun h => hl (List.mem_append_left _ h)) (fun h => hl (List.mem_append_right _ h))⟩

/-- Alternation of two full sregexes with a fresh label generates the union of their languages. -/
theorem FullSRegex.lang_alt_of_fresh (l : L) (r s : FullSRegex α L)
    (hlr : l ∉ r.labelsList) (hls : l ∉ s.labelsList) :
    (FullSRegex.alt l r s).lang = r.lang + s.lang := by
  classical
  ext word
  rw [FullSRegex.mem_lang_iff, Language.mem_add, FullSRegex.mem_lang_iff, FullSRegex.mem_lang_iff]
  constructor
  · rintro ⟨I, C, hfull, hinj, hC⟩
    rw [Concretization.evalFull_alt_eq] at hC
    cases hch : C.alt l C.init with
    | left =>
      simp only [hch, Choice.apply_left] at hC
      exact Or.inl ⟨I, C, hfull, hinj, hC⟩
    | right =>
      simp only [hch, Choice.apply_right] at hC
      exact Or.inr ⟨I, C, hfull, hinj, hC⟩
  · rintro (⟨I, C, hfull, hinj, hC⟩ | ⟨I, C, hfull, hinj, hC⟩)
    · let C' : Concretization I L :=
        { init := C.init
          alt := fun l' i => if l' = l then .left else C.alt l' i
          star := C.star }
      have hedge_iff : ∀ a b, C'.Edge a b ↔ C.Edge a b := fun a b => by
        rw [Concretization.edge_iff, Concretization.edge_iff]
      have hfull' : C'.IsFull :=
        (Concretization.isFull_iff C').mpr fun b => by
          obtain ⟨a, ha⟩ := (Concretization.isFull_iff C).mp hfull b
          exact ⟨a, (hedge_iff a b).mpr ha⟩
      have hinj' : C'.IsInjective :=
        (Concretization.isInjective_iff C').mpr fun a₁ a₂ b h₁ h₂ =>
          (Concretization.isInjective_iff C).mp hinj
            ((hedge_iff a₁ b).mp h₁) ((hedge_iff a₂ b).mp h₂)
      refine ⟨I, C', hfull', hinj', ?_⟩
      rw [Concretization.evalFull_alt_eq]
      have halt : C'.alt l C'.init = .left := by simp [C']
      rw [halt]
      simp only [Choice.apply_left]
      have heq : C'.evalFull hfull' r C'.init = C.evalFull hfull r C.init := by
        apply Concretization.evalFull_hom C' hfull' C hfull id r
        · intro l' hl' i
          have hne : l' ≠ l := fun h => hlr (h ▸ hl')
          simp [C', hne]
        · intro _ _ _; simp [C']
        · intro i
          exact (C.parent_eq_of_edge hfull hinj ((hedge_iff _ i).mp (C'.edge_parent hfull' i))).symm
      exact heq.trans hC
    · let C' : Concretization I L :=
        { init := C.init
          alt := fun l' i => if l' = l then .right else C.alt l' i
          star := C.star }
      have hedge_iff : ∀ a b, C'.Edge a b ↔ C.Edge a b := fun a b => by
        rw [Concretization.edge_iff, Concretization.edge_iff]
      have hfull' : C'.IsFull :=
        (Concretization.isFull_iff C').mpr fun b => by
          obtain ⟨a, ha⟩ := (Concretization.isFull_iff C).mp hfull b
          exact ⟨a, (hedge_iff a b).mpr ha⟩
      have hinj' : C'.IsInjective :=
        (Concretization.isInjective_iff C').mpr fun a₁ a₂ b h₁ h₂ =>
          (Concretization.isInjective_iff C).mp hinj
            ((hedge_iff a₁ b).mp h₁) ((hedge_iff a₂ b).mp h₂)
      refine ⟨I, C', hfull', hinj', ?_⟩
      rw [Concretization.evalFull_alt_eq]
      have halt : C'.alt l C'.init = .right := by simp [C']
      rw [halt]
      simp only [Choice.apply_right]
      have heq : C'.evalFull hfull' s C'.init = C.evalFull hfull s C.init := by
        apply Concretization.evalFull_hom C' hfull' C hfull id s
        · intro l' hl' i
          have hne : l' ≠ l := fun h => hls (h ▸ hl')
          simp [C', hne]
        · intro _ _ _; simp [C']
        · intro i
          exact (C.parent_eq_of_edge hfull hinj ((hedge_iff _ i).mp (C'.edge_parent hfull' i))).symm
      exact heq.trans hC

/-- **Section 6, Proposition 1 (`main.tex:769-775`, full case)**: full synchronized languages over
an infinite label set are closed under union `M₁ + M₂` (`M₁ ∪ M₂`). -/
theorem isFullSynchronized_union [Infinite L] {M₁ M₂ : Language α}
    (h₁ : IsFullSynchronized L M₁) (h₂ : IsFullSynchronized L M₂) :
    IsFullSynchronized L (M₁ + M₂) := by
  rw [isFullSynchronized_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨s₁, rfl⟩
  rcases h₂ with ⟨s₂, rfl⟩
  obtain ⟨l, hl⟩ := exists_fresh_label (s₁.labelsList ++ s₂.labelsList)
  refine ⟨.alt l s₁ s₂, FullSRegex.lang_alt_of_fresh l s₁ s₂
    (fun h => hl (List.mem_append_left _ h)) (fun h => hl (List.mem_append_right _ h))⟩

end UnionClosure

/-! ### Closure under Concatenation and Pure Star (`main.tex:777-799`) -/

section ConcatAndPureStar

variable {α : Type u} {L : Type v}

/-- **Section 6, Proposition 2 (`main.tex:777-783`, pure case)**: pure synchronized languages over
an infinite label set are closed under concatenation `M₁ * M₂`. -/
theorem isPureSynchronized_mul [Infinite L] {M₁ M₂ : Language α}
    (h₁ : IsPureSynchronized L M₁) (h₂ : IsPureSynchronized L M₂) :
    IsPureSynchronized L (M₁ * M₂) := by
  rw [isPureSynchronized_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨s₁, rfl⟩
  rcases h₂ with ⟨s₂, rfl⟩
  obtain ⟨e, he⟩ := exists_perm_disjoint s₁.labelsList s₂.labelsList
  let s₂' := s₂.relabel e
  have hdisj : ∀ l ∈ s₁.labelsList, l ∉ s₂'.labelsList := by
    intro l hl₁ hl₂
    rw [PureSRegex.labelsList_relabel, List.mem_map] at hl₂
    rcases hl₂ with ⟨l', hl', rfl⟩
    exact he l' hl' hl₁
  refine ⟨.concat s₁ s₂', ?_⟩
  rw [PureSRegex.lang_concat_of_disjoint s₁ s₂' hdisj,
    PureSRegex.lang_relabel_of_injective e.injective s₂]

/-- **Section 6, Proposition 3 (`main.tex:791-799`, pure case)**: pure synchronized languages over
a nonempty label set are closed under Kleene star `KStar.kstar M`. -/
theorem isPureSynchronized_kstar [Nonempty L] {M : Language α}
    (h : IsPureSynchronized L M) : IsPureSynchronized L (KStar.kstar M) := by
  rw [isPureSynchronized_iff] at h ⊢
  rcases h with ⟨s, rfl⟩
  obtain ⟨l⟩ := ‹Nonempty L›
  exact ⟨.star l s, PureSRegex.lang_star l s⟩

/-- World type gluing two detached-spine concretizations onto one shared backward spine. -/
private inductive GluedSpineWorld {I₁ I₂ : Type*}
    (C₁ : Concretization I₁ L) (hfull₁ : C₁.IsFull)
    (C₂ : Concretization I₂ L) (hfull₂ : C₂.IsFull)
    (ls₁ ls₂ : List L) where
  | spine (n : ℕ)
  | left {i : I₁} (d : DetachedNode C₁ hfull₁ ls₁ i)
  | right {j : I₂} (d : DetachedNode C₂ hfull₂ ls₂ j)

private def GluedSpineWorld.parentDirect {I₁ I₂ : Type*}
    {C₁ : Concretization I₁ L} {hfull₁ : C₁.IsFull}
    {C₂ : Concretization I₂ L} {hfull₂ : C₂.IsFull}
    {ls₁ ls₂ : List L} :
    GluedSpineWorld C₁ hfull₁ C₂ hfull₂ ls₁ ls₂ →
    GluedSpineWorld C₁ hfull₁ C₂ hfull₂ ls₁ ls₂
  | .spine n => .spine (n + 1)
  | .left (.first n _ _ _) => .spine n
  | .left (.step p _ _ _) => .left p
  | .right (.first n _ _ _) => .spine n
  | .right (.step p _ _ _) => .right p

private noncomputable def gluedSpineConc {I₁ I₂ : Type*}
    (C₁ : Concretization I₁ L) (hfull₁ : C₁.IsFull)
    (C₂ : Concretization I₂ L) (hfull₂ : C₂.IsFull)
    (ls₁ ls₂ : List L) (l_spine : L) :
    Concretization (GluedSpineWorld C₁ hfull₁ C₂ hfull₂ ls₁ ls₂) L where
  init := .spine 0
  alt l w :=
    let _ : DecidableEq L := Classical.decEq L
    match w with
    | .spine n =>
        if l ∈ ls₁ then C₁.alt l (spineAnc C₁ hfull₁ n)
        else C₂.alt l (spineAnc C₂ hfull₂ n)
    | .left (i := i) _ => C₁.alt l i
    | .right (j := j) _ => C₂.alt l j
  star l w :=
    let _ : DecidableEq L := Classical.decEq L
    match w with
    | .spine 0 =>
        if h₁ : l ∈ ls₁ then
          (List.finRange (C₁.star l (spineAnc C₁ hfull₁ 0)).length).map fun idx =>
            .left (.first 0 l h₁ idx)
        else if h₂ : l ∈ ls₂ then
          (List.finRange (C₂.star l (spineAnc C₂ hfull₂ 0)).length).map fun idx =>
            .right (.first 0 l h₂ idx)
        else []
    | .spine (m + 1) =>
        if l = l_spine then [.spine m]
        else if h₁ : l ∈ ls₁ then
          (List.finRange (C₁.star l (spineAnc C₁ hfull₁ (m + 1))).length).map fun idx =>
            .left (.first (m + 1) l h₁ idx)
        else if h₂ : l ∈ ls₂ then
          (List.finRange (C₂.star l (spineAnc C₂ hfull₂ (m + 1))).length).map fun idx =>
            .right (.first (m + 1) l h₂ idx)
        else []
    | .left (i := i) d =>
        if h₁ : l ∈ ls₁ then
          (List.finRange (C₁.star l i).length).map fun idx => .left (.step d l h₁ idx)
        else []
    | .right (j := j) d =>
        if h₂ : l ∈ ls₂ then
          (List.finRange (C₂.star l j).length).map fun idx => .right (.step d l h₂ idx)
        else []

/-- Concatenation of two full sregexes with disjoint label lists generates the language product. -/
theorem FullSRegex.lang_concat_of_disjoint [Infinite L] (r s : FullSRegex α L)
    (hdisj : ∀ l ∈ r.labelsList, l ∉ s.labelsList) :
    (FullSRegex.concat r s).lang = r.lang * s.lang := by
  classical
  ext word
  rw [FullSRegex.mem_lang_iff, Language.mem_mul]
  constructor
  · rintro ⟨I, C, hfull, hinj, hC⟩
    obtain ⟨w₁, w₂, h₁, h₂, rfl⟩ :=
      (Concretization.evalFull_concat_eq_some C hfull r s C.init word).mp hC
    exact ⟨w₁, (r.mem_lang_iff w₁).mpr ⟨I, C, hfull, hinj, h₁⟩,
      w₂, (s.mem_lang_iff w₂).mpr ⟨I, C, hfull, hinj, h₂⟩, rfl⟩
  · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    obtain ⟨I₁, C₁, hfull₁, hinj₁, hC₁⟩ := (r.mem_lang_iff w₁).mp hw₁
    obtain ⟨I₂, C₂, hfull₂, hinj₂, hC₂⟩ := (s.mem_lang_iff w₂).mp hw₂
    obtain ⟨l_spine, hl_sp⟩ := exists_fresh_label (r.labelsList ++ s.labelsList)
    have hl_sp₁ : l_spine ∉ r.labelsList := fun h => hl_sp (List.mem_append_left _ h)
    have hl_sp₂ : l_spine ∉ s.labelsList := fun h => hl_sp (List.mem_append_right _ h)
    let G := gluedSpineConc C₁ hfull₁ C₂ hfull₂ r.labelsList s.labelsList l_spine
    have hedge_par : ∀ {x y}, G.Edge x y → x = y.parentDirect := by
      intro x y h
      rw [Concretization.edge_iff] at h
      rcases h with ⟨l, hl⟩
      cases x with
      | spine n =>
        cases n with
        | zero =>
          simp only [G, gluedSpineConc] at hl
          split_ifs at hl
          · rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; rfl
          · rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; rfl
          · cases hl
        | succ m =>
          simp only [G, gluedSpineConc] at hl
          split_ifs at hl
          · simp only [List.mem_singleton] at hl; subst hl; rfl
          · rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; rfl
          · rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; rfl
          · cases hl
      | left d =>
        simp only [G, gluedSpineConc] at hl
        split_ifs at hl
        · rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; rfl
        · cases hl
      | right d =>
        simp only [G, gluedSpineConc] at hl
        split_ifs at hl
        · rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; rfl
        · cases hl
    have hpar_edge : ∀ y, G.Edge y.parentDirect y := by
      intro y
      rw [Concretization.edge_iff]
      cases y with
      | spine m =>
        exact ⟨l_spine, by simp [G, gluedSpineConc, GluedSpineWorld.parentDirect]⟩
      | left d =>
        cases d with
        | first n l hl idx =>
          have hne : l ≠ l_spine := fun h => hl_sp₁ (h ▸ hl)
          cases n with
          | zero =>
            refine ⟨l, ?_⟩
            simp only [G, gluedSpineConc, GluedSpineWorld.parentDirect, hl, ↓reduceDIte,
              List.mem_map]
            exact ⟨idx, List.mem_finRange _, rfl⟩
          | succ m =>
            refine ⟨l, ?_⟩
            simp only [G, gluedSpineConc, GluedSpineWorld.parentDirect, hne, ↓reduceIte, hl,
              ↓reduceDIte, List.mem_map]
            exact ⟨idx, List.mem_finRange _, rfl⟩
        | step p l hl idx =>
          refine ⟨l, ?_⟩
          simp only [G, gluedSpineConc, GluedSpineWorld.parentDirect, hl, ↓reduceDIte,
            List.mem_map]
          exact ⟨idx, List.mem_finRange _, rfl⟩
      | right d =>
        cases d with
        | first n l hl idx =>
          have hne : l ≠ l_spine := fun h => hl_sp₂ (h ▸ hl)
          have hnot1 : l ∉ r.labelsList := fun h => hdisj l h hl
          cases n with
          | zero =>
            refine ⟨l, ?_⟩
            simp only [G, gluedSpineConc, GluedSpineWorld.parentDirect, hnot1, ↓reduceDIte, hl,
              List.mem_map]
            exact ⟨idx, List.mem_finRange _, rfl⟩
          | succ m =>
            refine ⟨l, ?_⟩
            simp only [G, gluedSpineConc, GluedSpineWorld.parentDirect, hne, ↓reduceIte, hnot1,
              ↓reduceDIte, hl, List.mem_map]
            exact ⟨idx, List.mem_finRange _, rfl⟩
        | step p l hl idx =>
          refine ⟨l, ?_⟩
          simp only [G, gluedSpineConc, GluedSpineWorld.parentDirect, hl, ↓reduceDIte,
            List.mem_map]
          exact ⟨idx, List.mem_finRange _, rfl⟩
    have hfullG : G.IsFull :=
      (Concretization.isFull_iff G).mpr fun y => ⟨y.parentDirect, hpar_edge y⟩
    have hinjG : G.IsInjective := (Concretization.isInjective_iff G).mpr
      fun _ _ _ h₁ h₂ => (hedge_par h₁).trans (hedge_par h₂).symm
    have hparG : ∀ y, G.parent hfullG y = y.parentDirect :=
      fun y => G.parent_eq_of_edge hfullG hinjG (hpar_edge y)
    let P₁ : GluedSpineWorld C₁ hfull₁ C₂ hfull₂ r.labelsList s.labelsList → Prop
      | .spine _ => True
      | .left _ => True
      | .right _ => False
    let π₁ : GluedSpineWorld C₁ hfull₁ C₂ hfull₂ r.labelsList s.labelsList → I₁
      | .spine n => spineAnc C₁ hfull₁ n
      | .left (i := i) _ => i
      | .right _ => C₁.init
    have hev₁ : G.evalFull hfullG r G.init = some w₁ := by
      have hhom := evalFull_hom_on G hfullG C₁ hfull₁ P₁ π₁ r
        (fun x hx => by
          rw [hparG]
          cases x with
          | spine _ => trivial
          | left d => cases d <;> trivial
          | right _ => exact False.elim hx)
        (fun l hl x hx j hj => by
          cases x with
          | spine n =>
            cases n with
            | zero =>
              simp only [G, gluedSpineConc, hl, ↓reduceDIte, List.mem_map] at hj
              rcases hj with ⟨_, _, rfl⟩; trivial
            | succ m =>
              have hne : l ≠ l_spine := fun h => hl_sp₁ (h ▸ hl)
              simp only [G, gluedSpineConc, hne, ↓reduceIte, hl, ↓reduceDIte, List.mem_map] at hj
              rcases hj with ⟨_, _, rfl⟩; trivial
          | left d =>
            simp only [G, gluedSpineConc, hl, ↓reduceDIte, List.mem_map] at hj
            rcases hj with ⟨_, _, rfl⟩; trivial
          | right _ => exact False.elim hx)
        (fun l hl x hx => by
          cases x with
          | spine n => simp [G, gluedSpineConc, π₁, hl]
          | left d => rfl
          | right _ => exact False.elim hx)
        (fun l hl x hx => by
          cases x with
          | spine n =>
            cases n with
            | zero =>
              simp only [G, gluedSpineConc, hl, ↓reduceDIte, List.map_map, Function.comp_def, π₁]
              exact List.map_getElem_finRange _
            | succ m =>
              have hne : l ≠ l_spine := fun h => hl_sp₁ (h ▸ hl)
              simp only [G, gluedSpineConc, hne, ↓reduceIte, hl, ↓reduceDIte, List.map_map,
                Function.comp_def, π₁]
              exact List.map_getElem_finRange _
          | left d =>
            simp only [G, gluedSpineConc, hl, ↓reduceDIte, List.map_map, Function.comp_def, π₁]
            exact List.map_getElem_finRange _
          | right _ => exact False.elim hx)
        (fun x hx => by
          rw [hparG]
          cases x with
          | spine n => exact spineAnc_succ C₁ hfull₁ n
          | left d =>
            cases d with
            | first n l hl idx =>
              exact (C₁.parent_eq_of_edge hfull₁ hinj₁
                ((C₁.edge_iff _ _).mpr ⟨l, List.getElem_mem idx.isLt⟩)).symm
            | step p l hl idx =>
              exact (C₁.parent_eq_of_edge hfull₁ hinj₁
                ((C₁.edge_iff _ _).mpr ⟨l, List.getElem_mem idx.isLt⟩)).symm
          | right _ => exact False.elim hx)
        G.init trivial
      exact hhom.trans hC₁
    let P₂ : GluedSpineWorld C₁ hfull₁ C₂ hfull₂ r.labelsList s.labelsList → Prop
      | .spine _ => True
      | .left _ => False
      | .right _ => True
    let π₂ : GluedSpineWorld C₁ hfull₁ C₂ hfull₂ r.labelsList s.labelsList → I₂
      | .spine n => spineAnc C₂ hfull₂ n
      | .left _ => C₂.init
      | .right (j := j) _ => j
    have hev₂ : G.evalFull hfullG s G.init = some w₂ := by
      have hhom := evalFull_hom_on G hfullG C₂ hfull₂ P₂ π₂ s
        (fun x hx => by
          rw [hparG]
          cases x with
          | spine _ => trivial
          | left _ => exact False.elim hx
          | right d => cases d <;> trivial)
        (fun l hl x hx j hj => by
          have hnot1 : l ∉ r.labelsList := fun h => hdisj l h hl
          cases x with
          | spine n =>
            cases n with
            | zero =>
              simp only [G, gluedSpineConc, hnot1, ↓reduceDIte, hl, List.mem_map] at hj
              rcases hj with ⟨_, _, rfl⟩; trivial
            | succ m =>
              have hne : l ≠ l_spine := fun h => hl_sp₂ (h ▸ hl)
              simp only [G, gluedSpineConc, hne, ↓reduceIte, hnot1, ↓reduceDIte, hl,
                List.mem_map] at hj
              rcases hj with ⟨_, _, rfl⟩; trivial
          | left _ => exact False.elim hx
          | right d =>
            simp only [G, gluedSpineConc, hl, ↓reduceDIte, List.mem_map] at hj
            rcases hj with ⟨_, _, rfl⟩; trivial)
        (fun l hl x hx => by
          have hnot1 : l ∉ r.labelsList := fun h => hdisj l h hl
          cases x with
          | spine n => simp [G, gluedSpineConc, π₂, hnot1]
          | left _ => exact False.elim hx
          | right d => rfl)
        (fun l hl x hx => by
          have hnot1 : l ∉ r.labelsList := fun h => hdisj l h hl
          cases x with
          | spine n =>
            cases n with
            | zero =>
              simp only [G, gluedSpineConc, hnot1, ↓reduceDIte, hl, List.map_map,
                Function.comp_def, π₂]
              exact List.map_getElem_finRange _
            | succ m =>
              have hne : l ≠ l_spine := fun h => hl_sp₂ (h ▸ hl)
              simp only [G, gluedSpineConc, hne, ↓reduceIte, hnot1, ↓reduceDIte, hl, List.map_map,
                Function.comp_def, π₂]
              exact List.map_getElem_finRange _
          | left _ => exact False.elim hx
          | right d =>
            simp only [G, gluedSpineConc, hl, ↓reduceDIte, List.map_map, Function.comp_def, π₂]
            exact List.map_getElem_finRange _)
        (fun x hx => by
          rw [hparG]
          cases x with
          | spine n => exact spineAnc_succ C₂ hfull₂ n
          | left _ => exact False.elim hx
          | right d =>
            cases d with
            | first n l hl idx =>
              exact (C₂.parent_eq_of_edge hfull₂ hinj₂
                ((C₂.edge_iff _ _).mpr ⟨l, List.getElem_mem idx.isLt⟩)).symm
            | step p l hl idx =>
              exact (C₂.parent_eq_of_edge hfull₂ hinj₂
                ((C₂.edge_iff _ _).mpr ⟨l, List.getElem_mem idx.isLt⟩)).symm)
        G.init trivial
      exact hhom.trans hC₂
    have hcat : G.evalFull hfullG (r.concat s) G.init = some (w₁ ++ w₂) :=
      (Concretization.evalFull_concat_eq_some G hfullG r s G.init (w₁ ++ w₂)).mpr
        ⟨w₁, w₂, hev₁, hev₂, rfl⟩
    exact (FullSRegex.mem_lang_iff (r.concat s) (w₁ ++ w₂)).mp
      (evalFull_mem_lang G hfullG hinjG (r.concat s) hcat)

/-- **Section 6, Proposition 2 (`main.tex:777-783`, full case)**: full synchronized languages over
an infinite label set are closed under concatenation `M₁ * M₂`. -/
theorem isFullSynchronized_mul [Infinite L] {M₁ M₂ : Language α}
    (h₁ : IsFullSynchronized L M₁) (h₂ : IsFullSynchronized L M₂) :
    IsFullSynchronized L (M₁ * M₂) := by
  rw [isFullSynchronized_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨s₁, rfl⟩
  rcases h₂ with ⟨s₂, rfl⟩
  obtain ⟨e, he⟩ := exists_perm_disjoint s₁.labelsList s₂.labelsList
  let s₂' := s₂.relabel e
  have hdisj : ∀ l ∈ s₁.labelsList, l ∉ s₂'.labelsList := by
    intro l hl₁ hl₂
    rw [FullSRegex.labelsList_relabel, List.mem_map] at hl₂
    rcases hl₂ with ⟨l', hl', rfl⟩
    exact he l' hl' hl₁
  refine ⟨.concat s₁ s₂', ?_⟩
  rw [FullSRegex.lang_concat_of_disjoint s₁ s₂' hdisj, FullSRegex.lang_relabel_equiv e s₂]

end ConcatAndPureStar

/-! ### Non-Closure under Intersection and Complement (`main.tex:801-816`) -/

section NonClosure

variable {α : Type u}

/-- First witness regex `((a^{*_1} b a^{*_1} b)^{*_2} a^{*_3} b)` from `main.tex:808`. -/
@[expose] def interWitnessRegex₁ (a b : α) : PureSRegex α ℕ :=
  .concat
    (.star 2 (.concat (.star 1 (.char a))
      (.concat (.char b) (.concat (.star 1 (.char a)) (.char b)))))
    (.concat (.star 3 (.char a)) (.char b))

/-- Second witness regex `(a^{*_1} b (a^{*_2} b a^{*_2} b)^{*_3})` from `main.tex:809`. -/
@[expose] def interWitnessRegex₂ (a b : α) : PureSRegex α ℕ :=
  .concat
    (.concat (.star 1 (.char a)) (.char b))
    (.star 3 (.concat (.star 2 (.char a))
      (.concat (.char b) (.concat (.star 2 (.char a)) (.char b)))))

/-- Encodes a sequence of `a`-run lengths `[n₀, n₁, …]` as `a^{n₀} b a^{n₁} b ⋯`. -/
private def abBlocks (a b : α) (ns : List ℕ) : List α :=
  (ns.map fun n => List.replicate n a ++ [b]).flatten

private theorem abBlocks_injective {a b : α} (hab : a ≠ b) :
    Function.Injective (abBlocks a b) := by
  intro ns₁ ns₂ h
  induction ns₁ generalizing ns₂ with
  | nil =>
    cases ns₂ with
    | nil => rfl
    | cons m ms =>
      have : ([] : List α).length = (abBlocks a b (m :: ms)).length := congrArg List.length h
      simp [abBlocks] at this
  | cons n ns ih =>
    cases ns₂ with
    | nil =>
      have : (abBlocks a b (n :: ns)).length = ([] : List α).length := congrArg List.length h
      simp [abBlocks] at this
    | cons m ms =>
      simp only [abBlocks, List.map_cons, List.flatten_cons, List.append_assoc] at h
      let tail₁ := (ns.map fun k => List.replicate k a ++ [b]).flatten
      let tail₂ := (ms.map fun k => List.replicate k a ++ [b]).flatten
      have h' : List.replicate n a ++ (b :: tail₁) = List.replicate m a ++ (b :: tail₂) := h
      have hnm : n = m := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hidx1 : n < (List.replicate n a ++ (b :: tail₁)).length := by simp
          have hidx2 : n < (List.replicate m a ++ (b :: tail₂)).length := by simp; omega
          have hget : (List.replicate n a ++ (b :: tail₁))[n]'hidx1 =
              (List.replicate m a ++ (b :: tail₂))[n]'hidx2 := by simp [h']
          rw [List.getElem_append_right (by simp),
            List.getElem_append_left (by simp; omega)] at hget
          simp only [List.length_replicate, Nat.sub_self, List.getElem_cons_zero,
            List.getElem_replicate] at hget
          exact hab hget.symm
        · have hidx1 : m < (List.replicate n a ++ (b :: tail₁)).length := by simp; omega
          have hidx2 : m < (List.replicate m a ++ (b :: tail₂)).length := by simp
          have hget : (List.replicate n a ++ (b :: tail₁))[m]'hidx1 =
              (List.replicate m a ++ (b :: tail₂))[m]'hidx2 := by simp [h']
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp)] at hget
          simp only [List.length_replicate, Nat.sub_self, List.getElem_cons_zero,
            List.getElem_replicate] at hget
          exact hab hget
      subst hnm
      have htail : tail₁ = tail₂ := (List.cons.inj (List.append_cancel_left h')).2
      exact congrArg (n :: ·) (ih htail)

private def dupPairs : List ℕ → List ℕ
  | [] => []
  | n :: ns => n :: n :: dupPairs ns

private theorem flatten_dupPairs (a b : α) (ns : List ℕ) :
    (ns.map fun n => abBlocks a b [n, n]).flatten = abBlocks a b (dupPairs ns) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [List.map_cons, List.flatten_cons, ih]
    simp [dupPairs, abBlocks, List.append_assoc]

private theorem evalPure_pair_block {I : Type*} (C : Concretization I ℕ) (l : ℕ) (a b : α) (j : I) :
    C.evalPure (.concat (.star l (.char a))
      (.concat (.char b) (.concat (.star l (.char a)) (.char b)))) j =
      some (abBlocks a b [(C.star l j).length, (C.star l j).length]) := by
  rw [Concretization.evalPure_concat_eq_some]
  refine ⟨List.replicate (C.star l j).length a,
    [b] ++ (List.replicate (C.star l j).length a ++ [b]),
    evalPure_star_char C l a j, ?_, by simp [abBlocks, List.append_assoc]⟩
  rw [Concretization.evalPure_concat_eq_some]
  refine ⟨[b], List.replicate (C.star l j).length a ++ [b], rfl, ?_, rfl⟩
  rw [Concretization.evalPure_concat_eq_some]
  exact ⟨List.replicate (C.star l j).length a, [b], evalPure_star_char C l a j, rfl, rfl⟩

private theorem mapM_pair_block_eq_some {I : Type*} (C : Concretization I ℕ) (l : ℕ) (a b : α)
    (js : List I) :
    js.mapM (C.evalPure (.concat (.star l (.char a))
      (.concat (.char b) (.concat (.star l (.char a)) (.char b))))) =
      some (js.map fun j => abBlocks a b [(C.star l j).length, (C.star l j).length]) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.mapM_cons, evalPure_pair_block, ih]
    rfl

private theorem mem_interWitnessRegex₁_lang (a b : α) (w : List α) :
    w ∈ (interWitnessRegex₁ a b).lang ↔
      ∃ (ps : List ℕ) (last : ℕ), w = abBlocks a b (dupPairs ps ++ [last]) := by
  rw [PureSRegex.mem_lang_iff]
  constructor
  · rintro ⟨I, C, hC⟩
    rw [interWitnessRegex₁, Concretization.evalPure_concat_eq_some] at hC
    rcases hC with ⟨w₁, w₂, h₁, h₂, rfl⟩
    rw [Concretization.evalPure_star_eq_some] at h₁
    rcases h₁ with ⟨ws, hmap, rfl⟩
    rw [Concretization.evalPure_concat_eq_some] at h₂
    rcases h₂ with ⟨w₂a, w₂b, h₂a, h₂b, rfl⟩
    rw [evalPure_star_char] at h₂a; cases h₂a
    have h₂b' : w₂b = [b] := by simpa using h₂b.symm
    subst h₂b'
    rw [mapM_pair_block_eq_some] at hmap
    cases hmap
    refine ⟨(C.star 2 C.init).map (fun j => (C.star 1 j).length), (C.star 3 C.init).length, ?_⟩
    have hflat : ((C.star 2 C.init).map fun j =>
        abBlocks a b [(C.star 1 j).length, (C.star 1 j).length]).flatten =
        abBlocks a b (dupPairs ((C.star 2 C.init).map fun j => (C.star 1 j).length)) := by
      rw [← flatten_dupPairs]
      simp [List.map_map, Function.comp_def]
    rw [hflat]
    simp [abBlocks]
  · rintro ⟨ps, last, rfl⟩
    let C : Concretization (Option (Fin ps.length)) ℕ :=
      { init := none
        alt := fun _ _ => .left
        star := fun l i =>
          if l = 2 then (List.finRange ps.length).map some
          else if l = 3 then List.replicate last none
          else if l = 1 then
            match i with
            | none => []
            | some k => List.replicate (ps[k.val]'k.isLt) none
          else [] }
    refine ⟨Option (Fin ps.length), C, ?_⟩
    rw [interWitnessRegex₁, Concretization.evalPure_concat_eq_some]
    refine ⟨abBlocks a b (dupPairs ps), List.replicate last a ++ [b], ?_, ?_, by simp [abBlocks]⟩
    · rw [Concretization.evalPure_star_eq_some]
      refine ⟨ps.map (fun n => abBlocks a b [n, n]), ?_, (flatten_dupPairs a b ps).symm⟩
      have hst : C.star 2 C.init = (List.finRange ps.length).map some := by simp [C]
      rw [hst, mapM_pair_block_eq_some]
      congr 1
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => by simp [C]
    · rw [Concretization.evalPure_concat_eq_some]
      exact ⟨List.replicate last a, [b], by simpa [C] using evalPure_star_char C 3 a none, rfl, rfl⟩

private theorem mem_interWitnessRegex₂_lang (a b : α) (w : List α) :
    w ∈ (interWitnessRegex₂ a b).lang ↔
      ∃ (first : ℕ) (ps : List ℕ), w = abBlocks a b (first :: dupPairs ps) := by
  rw [PureSRegex.mem_lang_iff]
  constructor
  · rintro ⟨I, C, hC⟩
    rw [interWitnessRegex₂, Concretization.evalPure_concat_eq_some] at hC
    rcases hC with ⟨w₁, w₂, h₁, h₂, rfl⟩
    rw [Concretization.evalPure_concat_eq_some] at h₁
    rcases h₁ with ⟨w₁a, w₁b, h₁a, h₁b, rfl⟩
    rw [evalPure_star_char] at h₁a; cases h₁a
    have h₁b' : w₁b = [b] := by simpa using h₁b.symm
    subst h₁b'
    rw [Concretization.evalPure_star_eq_some] at h₂
    rcases h₂ with ⟨ws, hmap, rfl⟩
    rw [mapM_pair_block_eq_some] at hmap
    cases hmap
    refine ⟨(C.star 1 C.init).length, (C.star 3 C.init).map (fun j => (C.star 2 j).length), ?_⟩
    have hflat : ((C.star 3 C.init).map fun j =>
        abBlocks a b [(C.star 2 j).length, (C.star 2 j).length]).flatten =
        abBlocks a b (dupPairs ((C.star 3 C.init).map fun j => (C.star 2 j).length)) := by
      rw [← flatten_dupPairs]
      simp [List.map_map, Function.comp_def]
    rw [hflat]
    simp [abBlocks]
  · rintro ⟨first, ps, rfl⟩
    let C : Concretization (Option (Fin ps.length)) ℕ :=
      { init := none
        alt := fun _ _ => .left
        star := fun l i =>
          if l = 1 then List.replicate first none
          else if l = 3 then (List.finRange ps.length).map some
          else if l = 2 then
            match i with
            | none => []
            | some k => List.replicate (ps[k.val]'k.isLt) none
          else [] }
    refine ⟨Option (Fin ps.length), C, ?_⟩
    rw [interWitnessRegex₂, Concretization.evalPure_concat_eq_some]
    refine ⟨List.replicate first a ++ [b], abBlocks a b (dupPairs ps), ?_, ?_, by simp [abBlocks]⟩
    · rw [Concretization.evalPure_concat_eq_some]
      exact ⟨List.replicate first a, [b],
        by simpa [C] using evalPure_star_char C 1 a none, rfl, rfl⟩
    · rw [Concretization.evalPure_star_eq_some]
      refine ⟨ps.map (fun n => abBlocks a b [n, n]), ?_, (flatten_dupPairs a b ps).symm⟩
      have hst : C.star 3 C.init = (List.finRange ps.length).map some := by simp [C]
      rw [hst, mapM_pair_block_eq_some]
      congr 1
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => by simp [C]

private theorem dupPairs_eq_chain : ∀ (ps₁ ps₂ : List ℕ) (first last : ℕ),
    dupPairs ps₁ ++ [last] = first :: dupPairs ps₂ →
    dupPairs ps₁ ++ [last] = List.replicate (2 * ps₁.length + 1) first := by
  intro ps₁
  induction ps₁ with
  | nil =>
    intro ps₂ first last h
    cases ps₂ with
    | nil =>
      simp only [dupPairs, List.nil_append, List.cons.injEq] at h
      simp [dupPairs, h.1]
    | cons y ys =>
      have hlen := congrArg List.length h
      simp [dupPairs] at hlen
  | cons x xs ih =>
    intro ps₂ first last h
    cases ps₂ with
    | nil =>
      have hlen := congrArg List.length h
      simp [dupPairs] at hlen
    | cons y ys =>
      simp only [dupPairs, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl, htail⟩
      have hrec := ih ys x last (by simp [htail])
      simp only [dupPairs, List.cons_append, hrec, List.length_cons]
      rw [show 2 * (xs.length + 1) + 1 = (2 * xs.length + 1) + 1 + 1 by omega]
      simp [List.replicate_succ]

/-- Exact characterization of the intersection `Set.inter (interWitnessRegex₁ a b).lang
(interWitnessRegex₂ a b).lang = {(a^n b)^{2m+1} | n, m ∈ ℕ}` (`main.tex:806-810`). -/
theorem interWitness_lang_inter {a b : α} (hab : a ≠ b) :
    (Set.inter (interWitnessRegex₁ a b).lang (interWitnessRegex₂ a b).lang : Language α) =
      { w | ∃ n m : ℕ, w = (List.replicate (2 * m + 1) (List.replicate n a ++ [b])).flatten } := by
  ext w
  change (w ∈ (interWitnessRegex₁ a b).lang ∧ w ∈ (interWitnessRegex₂ a b).lang) ↔
    ∃ n m : ℕ, w = (List.replicate (2 * m + 1) (List.replicate n a ++ [b])).flatten
  rw [mem_interWitnessRegex₁_lang, mem_interWitnessRegex₂_lang]
  constructor
  · rintro ⟨⟨ps₁, last, rfl⟩, ⟨first, ps₂, heq⟩⟩
    have hlist : dupPairs ps₁ ++ [last] = first :: dupPairs ps₂ := abBlocks_injective hab heq
    have hrep := dupPairs_eq_chain ps₁ ps₂ first last hlist
    refine ⟨first, ps₁.length, ?_⟩
    rw [hrep]
    simp [abBlocks, List.map_replicate]
  · rintro ⟨n, m, rfl⟩
    have hdup : ∀ k : ℕ, dupPairs (List.replicate k n) = List.replicate (2 * k) n := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, dupPairs, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
          List.replicate_succ, List.replicate_succ]
    refine ⟨⟨List.replicate m n, n, ?_⟩, ⟨n, List.replicate m n, ?_⟩⟩
    · rw [hdup, show List.replicate (2 * m) n ++ [n] = List.replicate (2 * m + 1) n by
        simp [List.replicate_succ']]
      simp [abBlocks, List.map_replicate]
    · rw [hdup, ← List.replicate_succ]
      simp [abBlocks, List.map_replicate]

/-- **Section 6, Proposition 4 (`main.tex:803-812`)**: pure synchronized languages are NOT closed
under intersection (for any alphabet with two distinct symbols `a ≠ b` and any infinite label type
`L`). -/
theorem not_closed_inter_pureSynchronized {L : Type v} [Infinite L] {a b : α} (hab : a ≠ b) :
    ∃ M₁ M₂ : Language α,
      IsPureSynchronized L M₁ ∧ IsPureSynchronized L M₂ ∧
      ¬ IsPureSynchronized L (Set.inter M₁ M₂ : Language α) := by
  classical
  let emb : ℕ ↪ L := Infinite.natEmbedding L
  let M₁ : Language α := (interWitnessRegex₁ a b).lang
  let M₂ : Language α := (interWitnessRegex₂ a b).lang
  have hM₁ : IsPureSynchronized L M₁ := by
    rw [isPureSynchronized_iff]
    exact ⟨(interWitnessRegex₁ a b).relabel emb,
      PureSRegex.lang_relabel_of_injective emb.injective _⟩
  have hM₂ : IsPureSynchronized L M₂ := by
    rw [isPureSynchronized_iff]
    exact ⟨(interWitnessRegex₂ a b).relabel emb,
      PureSRegex.lang_relabel_of_injective emb.injective _⟩
  refine ⟨M₁, M₂, hM₁, hM₂, ?_⟩
  change ¬ IsPureSynchronized L
    (Set.inter (interWitnessRegex₁ a b).lang (interWitnessRegex₂ a b).lang : Language α)
  rw [interWitness_lang_inter hab]
  intro hL
  obtain ⟨p, q, hpump⟩ := pumping_lemma_pure hL
  have hcount : ∀ n k : ℕ,
      ((List.replicate k (List.replicate n a ++ [b])).flatten).count a = k * n ∧
      ((List.replicate k (List.replicate n a ++ [b])).flatten).count b = k := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.count_append, List.count_replicate,
        List.count_singleton, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hab, hab.symm,
        ih.1, ih.2, Nat.succ_mul]
      omega
  let w : List α := (List.replicate (2 * (p + 1) + 1) (List.replicate (p + 1) a ++ [b])).flatten
  have hw_mem : w ∈ ({ w | ∃ n m : ℕ,
      w = (List.replicate (2 * m + 1) (List.replicate n a ++ [b])).flatten } : Language α) :=
    ⟨p + 1, p + 1, rfl⟩
  have hw_len : p < w.length := by
    have hlen : w.length = (2 * (p + 1) + 1) * (p + 2) := by
      simp [w, List.length_replicate]
    nlinarith
  obtain ⟨x₀, y, x, hpw1, hpos, hle_p, hpk⟩ := hpump w hw_mem hw_len
  have hdiv : ∀ k : ℕ, (pumpWord x₀ y x k).count b ∣ (pumpWord x₀ y x k).count a := by
    intro k
    rcases hpk k with ⟨nk, mk, hk⟩
    rw [hk, (hcount nk (2 * mk + 1)).1, (hcount nk (2 * mk + 1)).2]
    exact dvd_mul_right (2 * mk + 1) nk
  have hwb : (pumpWord x₀ y x 1).count b = 2 * (p + 1) + 1 := by
    rw [hpw1]; exact (hcount (p + 1) (2 * (p + 1) + 1)).2
  have hwa : (pumpWord x₀ y x 1).count a = (2 * (p + 1) + 1) * (p + 1) := by
    rw [hpw1]; exact (hcount (p + 1) (2 * (p + 1) + 1)).1
  have hy_all : ∀ c ∈ pumpFactors y, c = a ∨ c = b := by
    intro c hc
    have hmem_w : c ∈ w := by
      rw [← hpw1]
      have hc_pos : 0 < (pumpFactors y).count c := List.count_pos_iff.mpr hc
      have hcnt := pumpWord_count x₀ y x 1 c
      exact List.count_pos_iff.mp (by omega)
    simp only [w, List.mem_flatten, List.mem_replicate] at hmem_w
    rcases hmem_w with ⟨u, ⟨_, rfl⟩, hcu⟩
    rcases List.mem_append.mp hcu with hca | hcb
    · exact Or.inl (List.eq_of_mem_replicate hca)
    · exact Or.inr (List.mem_singleton.mp hcb)
  have hy_sum : (pumpFactors y).count a + (pumpFactors y).count b = (pumpFactors y).length := by
    have hgo : ∀ l : List α, (∀ c ∈ l, c = a ∨ c = b) → l.count a + l.count b = l.length := by
      intro l hl
      induction l with
      | nil => rfl
      | cons c cs ihcs =>
        have hih := ihcs (fun z hz => hl z (List.mem_cons_of_mem _ hz))
        rcases hl c (List.mem_cons_self ..) with rfl | rfl
        · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hab,
            List.length_cons]
          omega
        · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hab.symm,
            List.length_cons]
          omega
    exact hgo _ hy_all
  set B₀ := (pumpWord x₀ y x 0).count b
  set dB := (pumpFactors y).count b
  set A₀ := (pumpWord x₀ y x 0).count a
  set dA := (pumpFactors y).count a
  have hB1 : B₀ + dB = 2 * (p + 1) + 1 := by
    have := pumpWord_count x₀ y x 1 b; omega
  have hA1 : A₀ + dA = (2 * (p + 1) + 1) * (p + 1) := by
    have := pumpWord_count x₀ y x 1 a; omega
  by_cases hdB : dB = 0
  · have hdA_pos : 1 ≤ dA := by omega
    have hdA_le : dA ≤ p := by omega
    have hdvd2 := hdiv 2
    rw [pumpWord_count x₀ y x 2 b, pumpWord_count x₀ y x 2 a] at hdvd2
    have hB2 : B₀ + 2 * dB = 2 * (p + 1) + 1 := by omega
    have hA2 : A₀ + 2 * dA = (2 * (p + 1) + 1) * (p + 1) + dA := by omega
    rw [hB2, hA2] at hdvd2
    have hdvd_dA : (2 * (p + 1) + 1) ∣ dA :=
      (Nat.dvd_add_right (dvd_mul_right (2 * (p + 1) + 1) (p + 1))).mp hdvd2
    have hle := Nat.le_of_dvd (by omega) hdvd_dA
    omega
  · have hdB_pos : 1 ≤ dB := by omega
    have hdA_lt : dA < p + 1 := by omega
    have hcross : ∀ k : ℕ,
        ((B₀ + k * dB : ℕ) : ℤ) ∣ ((dB : ℤ) * (A₀ : ℤ) - (B₀ : ℤ) * (dA : ℤ)) := by
      intro k
      have hk := hdiv k
      rw [pumpWord_count x₀ y x k b, pumpWord_count x₀ y x k a] at hk
      rcases hk with ⟨m, hm⟩
      refine ⟨(dB : ℤ) * (m : ℤ) - (dA : ℤ), ?_⟩
      have hmZ : (A₀ : ℤ) + (k : ℤ) * (dA : ℤ) = ((B₀ : ℤ) + (k : ℤ) * (dB : ℤ)) * (m : ℤ) := by
        exact_mod_cast hm
      push_cast
      nlinarith
    have hdet0 : (dB : ℤ) * (A₀ : ℤ) - (B₀ : ℤ) * (dA : ℤ) = 0 := by
      by_contra hne
      let M : ℕ := ((dB : ℤ) * (A₀ : ℤ) - (B₀ : ℤ) * (dA : ℤ)).natAbs
      have hM_pos : 0 < M := Int.natAbs_pos.mpr hne
      have hdvdM : (B₀ + (M + 1) * dB) ∣ M :=
        Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr (hcross (M + 1)))
      have hleM := Nat.le_of_dvd hM_pos hdvdM
      have hgtM : M < B₀ + (M + 1) * dB := by nlinarith
      omega
    have hmul_eq : dB * ((2 * (p + 1) + 1) * (p + 1)) = (2 * (p + 1) + 1) * dA := by
      have hZ : (dB : ℤ) * (((2 * (p + 1) + 1) * (p + 1) : ℕ) : ℤ) =
          ((2 * (p + 1) + 1 : ℕ) : ℤ) * (dA : ℤ) := by
        have hB1Z : (B₀ : ℤ) + (dB : ℤ) = ((2 * (p + 1) + 1 : ℕ) : ℤ) := by exact_mod_cast hB1
        have hA1Z : (A₀ : ℤ) + (dA : ℤ) = (((2 * (p + 1) + 1) * (p + 1) : ℕ) : ℤ) := by
          exact_mod_cast hA1
        nlinarith
      exact_mod_cast hZ
    have hcancel : dB * (p + 1) = dA := by nlinarith
    nlinarith

/-- **Section 6, Corollary (`main.tex:814-816`)**: pure synchronized languages are NOT closed under
complement (for any alphabet with two distinct symbols `a ≠ b` and any infinite label type `L`). -/
theorem not_closed_compl_pureSynchronized {L : Type v} [Infinite L] {a b : α} (hab : a ≠ b) :
    ¬ ∀ M : Language α, IsPureSynchronized L M →
        IsPureSynchronized L ((Set.compl M : Set (List α)) : Language α) := by
  intro hcompl
  obtain ⟨M₁, M₂, h₁, h₂, hnot⟩ := not_closed_inter_pureSynchronized (L := L) hab
  let C₁ : Language α := Set.compl M₁
  let C₂ : Language α := Set.compl M₂
  have h1c : IsPureSynchronized L C₁ := hcompl M₁ h₁
  have h2c : IsPureSynchronized L C₂ := hcompl M₂ h₂
  have hunion : IsPureSynchronized L (C₁ + C₂) :=
    isPureSynchronized_union h1c h2c
  have hdem : (Set.compl (C₁ + C₂) : Language α) = (Set.inter M₁ M₂ : Language α) := by
    ext w
    change ¬ (w ∉ M₁ ∨ w ∉ M₂) ↔ w ∈ M₁ ∧ w ∈ M₂
    tauto
  have hinter : IsPureSynchronized L (Set.inter M₁ M₂ : Language α) := by
    rw [← hdem]
    exact hcompl (C₁ + C₂) hunion
  exact hnot hinter

end NonClosure

end

end Papers.arxiv_2608_18007
