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

public import Mathlib.Basic.Countable.Basic
public import Papers.arxiv_2608_18007.Defs
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-!
# Concretization Constructions, Spine Unrolling, and Adequacy

This module formalizes the core concretization constructions and adequacy theorems from Sections 3
and 4 of Lukas Grätz, *A Denotational Semantics for Synchronized Regular Expressions (extended
version)* (`arXiv:2608.18007`):

* Concrete examples from Section 3 (`example_emptyundef`, `example_alt_star`, `example_anbncn`).
* **Lemma `lem:acyc`** (`exists_acyclic_concretization`): acyclic concretizations on `I × ℕ`.
* **Lemma `lem:injfull`** (`exists_acyclic_injective_full_concretization`): acyclic, strongly
  injective, full concretizations (`FullWorld`), plus `PureSRegex.lang_eq_ofPure_lang`.
* **Spine-tree unrolling** (`SpineWorld`, `exists_acyclic_full_injective_of_full_injective`) and
  **detached-spine unrolling** (`DetachedSpineWorld`, `Concretization.toDetachedSpine`) for full,
  injective concretizations.
* **Theorem `prop:adequacy`** (`lang_eq_matches'_of_nodup_labels` and
  `exists_pureSRegex_of_regularExpression`) and **Corollary `ex:starstar`** (`corollary_starstar`).
-/

public section

namespace Papers.arxiv_2608_18007

universe u v w

/-! ### Concrete Examples from Section 3 (`ex:emptyundef`, `ex:alt_star`, `{a^n b^n c^n}`) -/

section Examples

/-- **Example `ex:emptyundef` (`main.tex:363-365`)**: evaluating `a ∨_1 ∅` gives `a` when
`‖∨_1‖_(î) = left` and `none` (`undef`) when `‖∨_1‖_(î) = right`. -/
theorem example_emptyundef {α : Type u} (a : α) :
    let s : PureSRegex α ℕ := .alt 1 (.char a) .empty
    let C₁ : Concretization Unit ℕ := ⟨(), fun _ _ => .left, fun _ _ => []⟩
    let C₂ : Concretization Unit ℕ := ⟨(), fun _ _ => .right, fun _ _ => []⟩
    C₁.evalPure s C₁.init = some [a] ∧ C₂.evalPure s C₂.init = none :=
  ⟨rfl, rfl⟩

/-- **Example `ex:alt_star` (`main.tex:372-382`)**: evaluating `(a^{*_2} ∨_3 b)^{*_1} c` under the
two-world concretization with `‖*_1‖_(i₀) = (i₀, i₁, i₀)`, `‖*_2‖_(i₀) = (i₀)`,
`‖∨_3‖_(i₀) = left`, `‖∨_3‖_(i₁) = right` yields `abac`. -/
theorem example_alt_star {α : Type u} (a b c : α) :
    let s : PureSRegex α ℕ :=
      .concat (.star 1 (.alt 3 (.star 2 (.char a)) (.char b))) (.char c)
    let C : Concretization Bool ℕ :=
      { init := false
        alt := fun _ i => if i then .right else .left
        star := fun l _ => if l = 1 then [false, true, false] else if l = 2 then [false] else [] }
    C.evalPure s C.init = some [a, b, a, c] :=
  rfl

/-- **Section 3.2 Example (`main.tex:501-503`)**: the pure sregex `a^{*_1} b^{*_1} c^{*_1}`
generates the non-context-free language `{a^n b^n c^n | n ∈ ℕ}`. -/
theorem example_anbncn {α : Type u} (a b c : α) :
    (PureSRegex.concat (PureSRegex.concat (.star 1 (.char a)) (.star 1 (.char b)))
        (.star 1 (.char c))).lang =
      { w | ∃ n : ℕ, w = List.replicate n a ++ List.replicate n b ++ List.replicate n c } := by
  ext w
  rw [PureSRegex.mem_lang_iff]
  constructor
  · rintro ⟨I, C, hC⟩
    rw [Concretization.evalPure_concat_eq_some] at hC
    rcases hC with ⟨w₁₂, w₃, h₁₂, h₃, rfl⟩
    rw [Concretization.evalPure_concat_eq_some] at h₁₂
    rcases h₁₂ with ⟨w₁, w₂, h₁, h₂, rfl⟩
    rw [evalPure_star_char] at h₁ h₂ h₃
    cases h₁; cases h₂; cases h₃
    exact ⟨(C.star 1 C.init).length, rfl⟩
  · rintro ⟨n, rfl⟩
    let C : Concretization Unit ℕ := ⟨(), fun _ _ => .left, fun _ _ => List.replicate n ()⟩
    refine ⟨Unit, C, ?_⟩
    rw [Concretization.evalPure_concat_eq_some]
    refine ⟨List.replicate n a ++ List.replicate n b, List.replicate n c, ?_, ?_, rfl⟩
    · rw [Concretization.evalPure_concat_eq_some]
      exact ⟨_, _, by simpa [C] using evalPure_star_char C 1 a (),
        by simpa [C] using evalPure_star_char C 1 b (), rfl⟩
    · simpa [C] using evalPure_star_char C 1 c ()

end Examples

/-! ### Lemma `lem:acyc`: Acyclic Concretizations (`main.tex:400-414`) -/

section Acyclic

variable {I : Type w} {L : Type v} {α : Type u}

/-- The acyclic concretization `C'` on `I × ℕ` constructed in Lemma `lem:acyc`
(`main.tex:405-413`). -/
def Concretization.toAcyclic (C : Concretization I L) : Concretization (I × ℕ) L where
  init := (C.init, 0)
  alt l p := C.alt l p.1
  star l p := (C.star l p.1).map fun j => (j, p.2 + 1)

/-- Every edge of `C.toAcyclic` strictly increments the depth counter. -/
theorem Concretization.toAcyclic_edge_snd {C : Concretization I L} {p q : I × ℕ}
    (h : C.toAcyclic.Edge p q) : q.2 = p.2 + 1 := by
  rw [Concretization.edge_iff] at h
  rcases h with ⟨l, hl⟩
  simp only [toAcyclic, List.mem_map] at hl
  rcases hl with ⟨j, _, hq⟩
  rw [← hq]

/-- `C.toAcyclic` is acyclic. -/
theorem Concretization.isAcyclic_toAcyclic (C : Concretization I L) : C.toAcyclic.IsAcyclic := by
  rw [Concretization.isAcyclic_iff]
  have hlt : ∀ {p q : I × ℕ}, Relation.TransGen C.toAcyclic.Edge p q → p.2 < q.2 := by
    intro p q h
    induction h with
    | single h₁ =>
      have := toAcyclic_edge_snd h₁
      omega
    | tail _ h₂ ih =>
      have := toAcyclic_edge_snd h₂
      omega
  intro p hp
  exact lt_irrefl p.2 (hlt hp)

/-- `C.toAcyclic` preserves `evalPure` at every depth `k : ℕ`. -/
theorem Concretization.evalPure_toAcyclic (C : Concretization I L) (s : PureSRegex α L) (i : I)
    (k : ℕ) : C.toAcyclic.evalPure s (i, k) = C.evalPure s i := by
  refine evalPure_hom C.toAcyclic C Prod.fst s (fun _ _ _ => rfl) (fun l _ p => ?_) (i, k)
  simp [toAcyclic, List.map_map, Function.comp_def]

/-- **Lemma `lem:acyc` (`main.tex:400-414`)**: every concretization `C` yields an acyclic
concretization `C'` with an embedding `emb : I ↪ I × ℕ` (`emb C.init = C'.init`) preserving `‖s‖_i`
for all pure sregexes `s` and all worlds `i ∈ I`, and preserving countability. -/
theorem exists_acyclic_concretization (C : Concretization I L) :
    ∃ (C' : Concretization (I × ℕ) L) (emb : I ↪ I × ℕ),
      C'.IsAcyclic ∧ emb C.init = C'.init ∧
      (∀ (α : Type u) (s : PureSRegex α L) (i : I), C'.evalPure s (emb i) = C.evalPure s i) ∧
      (Countable I → Countable (I × ℕ)) := by
  refine ⟨C.toAcyclic, ⟨fun i => (i, 0), fun _ _ h => (Prod.mk.inj h).1⟩,
    C.isAcyclic_toAcyclic, rfl, fun _ s i => C.evalPure_toAcyclic s i 0, fun _ => inferInstance⟩

end Acyclic

/-! ### Lemma `lem:injfull`: Acyclic, Injective, Full Concretizations (`main.tex:422-434`) -/

section InjectiveFull

variable {I : Type w} {L : Type v} {α : Type u}

/-- Downward tree nodes rooted at any original world `i : I` of a concretization `C`.
Each step records the parent node, star label `l`, and exact list position `idx`, ensuring strong
tree injectivity. -/
inductive DownNode (C : Concretization I L) : I → Type (max w v) where
  /-- Root node representing world `i`. -/
  | root (i : I) : DownNode C i
  /-- Child at index `idx` of `C.star l i` under parent node `p`. -/
  | step {i : I} (p : DownNode C i) (l : L) (idx : Fin (C.star l i).length) :
      DownNode C ((C.star l i)[idx])

/-- Depth of a `DownNode` from its root. -/
def DownNode.depth {C : Concretization I L} : {i : I} → DownNode C i → ℕ
  | _, .root _ => 0
  | _, .step p _ _ => p.depth + 1

/-- World type for the acyclic, injective, full unrolling of a concretization `C`:
either a downward tree node `down d` or an infinite backward spine `spine i k` above `root i`. -/
inductive FullWorld (C : Concretization I L) : Type (max w v) where
  /-- Backward spine node `k + 1` steps above `root i`. -/
  | spine (i : I) (k : ℕ) : FullWorld C
  /-- Downward tree node at underlying world `i`. -/
  | down {i : I} (d : DownNode C i) : FullWorld C

/-- Integer rank of a `FullWorld`, strictly incremented by `1` along every transition edge. -/
def FullWorld.rank {C : Concretization I L} : FullWorld C → ℤ
  | .spine _ k => -((k : ℤ) + 1)
  | .down d => (d.depth : ℤ)

/-- The acyclic, strongly injective, full concretization built from `C` (using any label `l₀ : L`
for backward spine transitions). -/
@[expose] def Concretization.toFullInjective (C : Concretization I L) (_l₀ : L) :
    Concretization (FullWorld C) L where
  init := .down (.root C.init)
  alt l w :=
    match w with
    | .spine _ _ => .left
    | .down (i := i) _ => C.alt l i
  star l w :=
    match w with
    | .spine i 0 => [.down (.root i)]
    | .spine i (k + 1) => [.spine i k]
    | .down (i := i) d =>
        (List.finRange (C.star l i).length).map fun idx => .down (.step d l idx)

@[simp] theorem Concretization.toFullInjective_init (C : Concretization I L) (l₀ : L) :
    (C.toFullInjective l₀).init = .down (.root C.init) := rfl

@[simp] theorem Concretization.toFullInjective_star_down_length
    (C : Concretization I L) (l₀ l : L) {i : I} (d : DownNode C i) :
    ((C.toFullInjective l₀).star l (.down d)).length =
      (C.star l i).length := by
  simp [toFullInjective]

/-- Every edge of `C.toFullInjective l₀` strictly increases `FullWorld.rank` by `1`. -/
theorem Concretization.toFullInjective_edge_rank {C : Concretization I L} {l₀ : L}
    {x y : FullWorld C} (h : (C.toFullInjective l₀).Edge x y) : y.rank = x.rank + 1 := by
  rw [Concretization.edge_iff] at h
  rcases h with ⟨l, hl⟩
  cases x with
  | spine i k =>
    cases k with
    | zero =>
      simp only [toFullInjective, List.mem_singleton] at hl
      subst hl
      simp [FullWorld.rank, DownNode.depth]
    | succ k =>
      simp only [toFullInjective, List.mem_singleton] at hl
      subst hl
      simp [FullWorld.rank]
      omega
  | down d =>
    simp only [toFullInjective, List.mem_map] at hl
    rcases hl with ⟨idx, _, rfl⟩
    simp [FullWorld.rank, DownNode.depth]

/-- `C.toFullInjective l₀` is acyclic. -/
theorem Concretization.isAcyclic_toFullInjective (C : Concretization I L) (l₀ : L) :
    (C.toFullInjective l₀).IsAcyclic := by
  rw [Concretization.isAcyclic_iff]
  have hlt : ∀ {x y : FullWorld C},
      Relation.TransGen (C.toFullInjective l₀).Edge x y → x.rank < y.rank := by
    intro x y h
    induction h with
    | single h₁ =>
      have := toFullInjective_edge_rank h₁
      omega
    | tail _ h₂ ih =>
      have := toFullInjective_edge_rank h₂
      omega
  intro x hx
  exact lt_irrefl x.rank (hlt hx)

/-- `C.toFullInjective l₀` is full (surjective transition graph). -/
theorem Concretization.isFull_toFullInjective (C : Concretization I L) (l₀ : L) :
    (C.toFullInjective l₀).IsFull := by
  rw [Concretization.isFull_iff]
  rintro (⟨i, k⟩ | ⟨d⟩)
  · refine ⟨.spine i (k + 1), ?_⟩
    rw [Concretization.edge_iff]
    exact ⟨l₀, by simp [toFullInjective]⟩
  · cases d with
    | root =>
      rename_i i
      refine ⟨.spine i 0, ?_⟩
      rw [Concretization.edge_iff]
      exact ⟨l₀, by simp [toFullInjective]⟩
    | step p l idx =>
      refine ⟨.down p, ?_⟩
      rw [Concretization.edge_iff]
      refine ⟨l, ?_⟩
      simp only [toFullInjective, List.mem_map]
      exact ⟨idx, List.mem_finRange idx, rfl⟩

/-- `C.toFullInjective l₀` is injective (every world has a unique predecessor). -/
theorem Concretization.isInjective_toFullInjective (C : Concretization I L) (l₀ : L) :
    (C.toFullInjective l₀).IsInjective := by
  rw [Concretization.isInjective_iff]
  have hpred : ∀ {x y : FullWorld C}, (C.toFullInjective l₀).Edge x y →
      match y with
      | .spine i k => x = .spine i (k + 1)
      | .down (.root i) => x = .spine i 0
      | .down (.step p _ _) => x = .down p := by
    intro x y h
    rw [Concretization.edge_iff] at h
    rcases h with ⟨l, hl⟩
    cases x with
    | spine i k =>
      cases k with
      | zero =>
        simp only [toFullInjective, List.mem_singleton] at hl
        subst hl; rfl
      | succ k =>
        simp only [toFullInjective, List.mem_singleton] at hl
        subst hl; rfl
    | down d =>
      simp only [toFullInjective, List.mem_map] at hl
      rcases hl with ⟨idx, _, rfl⟩
      rfl
  intro x₁ x₂ y h₁ h₂
  have p₁ := hpred h₁
  have p₂ := hpred h₂
  cases y with
  | spine i k => exact p₁.trans p₂.symm
  | down d =>
    cases d with
    | root i => exact p₁.trans p₂.symm
    | step p l idx => exact p₁.trans p₂.symm

/-- `C.toFullInjective l₀` preserves `evalPure` on every downward node `down d`. -/
theorem Concretization.evalPure_toFullInjective (C : Concretization I L) (l₀ : L)
    (s : PureSRegex α L) {i : I} (d : DownNode C i) :
    (C.toFullInjective l₀).evalPure s (.down d) = C.evalPure s i := by
  induction s generalizing i d with
  | empty | epsilon | char => rfl
  | concat r t ihr iht => simp [evalPure, ihr, iht]
  | alt l r t ihr iht =>
    rw [evalPure_alt_eq, evalPure_alt_eq]
    change (C.alt l i).apply _ _ = _
    cases C.alt l i <;> simp [ihr, iht]
  | star l r ihr =>
    have hmap : ∀ (xs : List (Fin (C.star l i).length)),
        (xs.map fun idx => FullWorld.down (.step d l idx)).mapM
            ((C.toFullInjective l₀).evalPure r) =
          (xs.map fun idx => (C.star l i)[idx]).mapM (C.evalPure r) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons idx xs ihxs => simp [List.mapM_cons, ihr (.step d l idx), ihxs]
    have hfin : (List.finRange (C.star l i).length).map (fun idx => (C.star l i)[idx]) =
        C.star l i := List.map_getElem_finRange (C.star l i)
    change (((List.finRange (C.star l i).length).map fun idx =>
        FullWorld.down (.step d l idx)).mapM ((C.toFullInjective l₀).evalPure r)).bind
      (fun ws => some ws.flatten) =
      ((C.star l i).mapM (C.evalPure r)).bind (fun ws => some ws.flatten)
    rw [hmap, hfin]

/-- **Lemma `lem:injfull` (`main.tex:422-434`)**: for any concretization `C` (over a nonempty
label set `L`), we construct an acyclic, injective, and full concretization `C'` with an
embedding `emb : I ↪ FullWorld C` preserving `‖s‖_i` for all pure sregexes `s` and all `i ∈ I`.
This strictly generalizes the source statement by dropping the countability requirement on `I`. -/
theorem exists_acyclic_injective_full_concretization [Nonempty L] (C : Concretization I L) :
    ∃ (I' : Type (max w v)) (C' : Concretization I' L) (emb : I ↪ I'),
      C'.IsAcyclic ∧ C'.IsInjective ∧ C'.IsFull ∧ emb C.init = C'.init ∧
      ∀ (α : Type u) (s : PureSRegex α L) (i : I), C'.evalPure s (emb i) = C.evalPure s i := by
  let l₀ : L := Classical.arbitrary L
  refine ⟨FullWorld C, C.toFullInjective l₀,
    ⟨fun i => .down (.root i), fun i₁ i₂ h => by cases h; rfl⟩,
    C.isAcyclic_toFullInjective l₀, C.isInjective_toFullInjective l₀,
    C.isFull_toFullInjective l₀, rfl, fun _ s i => C.evalPure_toFullInjective l₀ s (.root i)⟩

/-- Every pure sregex generates the same language whether interpreted as a pure or full sregex
(when `L` is nonempty). -/
theorem PureSRegex.lang_eq_ofPure_lang [Nonempty L] (s : PureSRegex α L) :
    (FullSRegex.ofPure s).lang = s.lang := by
  classical
  ext w
  rw [FullSRegex.mem_lang_iff, PureSRegex.mem_lang_iff]
  constructor
  · rintro ⟨I, C, hfull, _, hC⟩
    rw [C.evalFull_ofPure hfull s C.init] at hC
    exact ⟨I, C, hC⟩
  · rintro ⟨I, C, hC⟩
    let l₀ : L := Classical.arbitrary L
    let ls : List L := (l₀ :: s.labelsList).dedup
    have hnodup : ls.Nodup := List.nodup_dedup _
    have hlen : 0 < ls.length :=
      List.length_pos_of_mem (List.mem_dedup.mpr List.mem_cons_self)
    let tagIdx (l : L) : Fin ls.length :=
      if h : l ∈ ls then ⟨ls.idxOf l, List.idxOf_lt_length_iff.mpr h⟩ else ⟨0, hlen⟩
    have htag_get : ∀ k : Fin ls.length, tagIdx ls[k] = k := by
      intro k
      have hmem : ls[k] ∈ ls := List.getElem_mem k.isLt
      apply Fin.ext
      simp only [tagIdx, hmem, ↓reduceDIte]
      exact List.Nodup.idxOf_getElem hnodup k.val k.isLt
    let C_fin : Concretization I (Fin ls.length) :=
      { init := C.init
        alt := fun k i => C.alt ls[k] i
        star := fun k i => C.star ls[k] i }
    let C_full := C_fin.toFullInjective ⟨0, hlen⟩
    let C_L : Concretization (FullWorld C_fin) L := C_full.pullLabels tagIdx
    have hEdge : C_L.Edge = C_full.Edge := by
      ext x y
      rw [Concretization.edge_iff, Concretization.edge_iff]
      constructor
      · rintro ⟨l, hl⟩
        exact ⟨tagIdx l, hl⟩
      · rintro ⟨k, hk⟩
        refine ⟨ls[k], ?_⟩
        change y ∈ C_full.star (tagIdx ls[k]) x
        rwa [htag_get k]
    have hfull : C_L.IsFull := by
      rw [Concretization.isFull_iff, hEdge]
      exact (Concretization.isFull_iff _).mp (C_fin.isFull_toFullInjective ⟨0, hlen⟩)
    have hinj : C_L.IsInjective := by
      rw [Concretization.isInjective_iff, hEdge]
      exact (Concretization.isInjective_iff _).mp (C_fin.isInjective_toFullInjective ⟨0, hlen⟩)
    refine ⟨FullWorld C_fin, C_L, hfull, hinj, ?_⟩
    rw [C_L.evalFull_ofPure hfull s C_L.init]
    have hagree : C_L.evalPure s C_L.init =
        C_full.evalPure (s.relabel tagIdx) (.down (.root C.init)) :=
      (C_full.evalPure_relabel tagIdx s (.down (.root C.init))).symm
    rw [hagree, C_fin.evalPure_toFullInjective ⟨0, hlen⟩ (s.relabel tagIdx) (.root C.init)]
    rw [C_fin.evalPure_relabel tagIdx s C.init]
    have hcongr : (C_fin.pullLabels tagIdx).evalPure s C.init = C.evalPure s C.init := by
      apply Concretization.evalPure_congr_labels
      · intro l hl i
        have hmem : l ∈ ls := List.mem_dedup.mpr (List.mem_cons_of_mem l₀ hl)
        simp [C_fin, tagIdx, hmem]
      · intro l hl i
        have hmem : l ∈ ls := List.mem_dedup.mpr (List.mem_cons_of_mem l₀ hl)
        simp [C_fin, tagIdx, hmem]
    rw [hcongr, hC]

/-- Every pure synchronized language is full synchronized (when `L` is nonempty). -/
theorem IsPureSynchronized.isFullSynchronized [Nonempty L] {M : Language α}
    (h : IsPureSynchronized L M) : IsFullSynchronized L M := by
  rw [isPureSynchronized_iff] at h
  rw [isFullSynchronized_iff]
  rcases h with ⟨s, rfl⟩
  exact ⟨FullSRegex.ofPure s, PureSRegex.lang_eq_ofPure_lang s⟩

end InjectiveFull

/-! ### Spine-Tree Unrolling of Full, Injective Concretizations -/

section SpineUnroll

variable {I : Type w} {L : Type v} {α : Type u}

/-- The `n`-th ancestor of `C.init` along `C.parent hfull`. -/
@[expose] noncomputable def spineAnc (C : Concretization I L) (hfull : C.IsFull) (n : ℕ) : I :=
  (C.parent hfull)^[n] C.init

/-- `spineAnc C hfull (n + 1) = C.parent hfull (spineAnc C hfull n)`. -/
theorem spineAnc_succ (C : Concretization I L) (hfull : C.IsFull) (n : ℕ) :
    spineAnc C hfull (n + 1) = C.parent hfull (spineAnc C hfull n) :=
  Function.iterate_succ_apply' (C.parent hfull) n C.init

private theorem exists_label_spineAnc (C : Concretization I L) (hfull : C.IsFull) (n : ℕ) :
    ∃ l, spineAnc C hfull n ∈ C.star l (spineAnc C hfull (n + 1)) := by
  rw [← Concretization.edge_iff, spineAnc_succ]
  exact C.edge_parent hfull (spineAnc C hfull n)

/-- Witness label for the spine edge `spineAnc (n + 1) → spineAnc n`. -/
noncomputable def spineLabel (C : Concretization I L) (hfull : C.IsFull) (n : ℕ) : L :=
  (exists_label_spineAnc C hfull n).choose

/-- Membership of `spineAnc n` in `C.star (spineLabel n) (spineAnc (n + 1))`. -/
theorem mem_star_spineLabel (C : Concretization I L) (hfull : C.IsFull) (n : ℕ) :
    spineAnc C hfull n ∈ C.star (spineLabel C hfull n) (spineAnc C hfull (n + 1)) :=
  (exists_label_spineAnc C hfull n).choose_spec

/-- Witness list index of `spineAnc n` in `C.star (spineLabel n) (spineAnc (n + 1))`. -/
noncomputable def spineIdx (C : Concretization I L) (hfull : C.IsFull) (n : ℕ) :
    Fin (C.star (spineLabel C hfull n) (spineAnc C hfull (n + 1))).length :=
  let h := List.getElem_of_mem (mem_star_spineLabel C hfull n)
  ⟨h.choose, h.choose_spec.choose⟩

/-- Retrieving `spineIdx n` recovers `spineAnc n`. -/
theorem getElem_spineIdx (C : Concretization I L) (hfull : C.IsFull) (n : ℕ) :
    (C.star (spineLabel C hfull n) (spineAnc C hfull (n + 1)))[spineIdx C hfull n] =
      spineAnc C hfull n :=
  (List.getElem_of_mem (mem_star_spineLabel C hfull n)).choose_spec.choose_spec

/-- Non-spine downward tree nodes branching off `spineAnc C hfull n` at a transition `(l, idx)`
distinct from the designated spine edge `(spineLabel m, spineIdx m)` when `n = m + 1`. -/
inductive SpineDown (C : Concretization I L) (hfull : C.IsFull) : I → Type (max w v) where
  /-- First off-spine step leaving spine level `n`. -/
  | first (n : ℕ) (l : L) (idx : Fin (C.star l (spineAnc C hfull n)).length)
      (h : ∀ m, n = m + 1 →
        ¬ (l = spineLabel C hfull m ∧ idx.val = (spineIdx C hfull m).val)) :
      SpineDown C hfull ((C.star l (spineAnc C hfull n))[idx])
  /-- Further downward tree step below an off-spine node. -/
  | step {i : I} (p : SpineDown C hfull i) (l : L) (idx : Fin (C.star l i).length) :
      SpineDown C hfull ((C.star l i)[idx])

/-- World type for the acyclic, full, injective spine+tree unrolling of a full, injective
concretization `C`. -/
inductive SpineWorld (C : Concretization I L) (hfull : C.IsFull) : Type (max w v) where
  /-- The `n`-th ancestor world on the spine (`spine 0` is the initial world). -/
  | spine (n : ℕ) : SpineWorld C hfull
  /-- An off-spine downward tree node at underlying world `i`. -/
  | down {i : I} (d : SpineDown C hfull i) : SpineWorld C hfull

/-- Projection of a `SpineWorld` back to its underlying original world in `I`. -/
@[expose] noncomputable def SpineWorld.val {C : Concretization I L} {hfull : C.IsFull} :
    SpineWorld C hfull → I
  | .spine n => spineAnc C hfull n
  | .down (i := i) _ => i

/-- Integer rank of a `SpineDown` node. -/
def SpineDown.rank {C : Concretization I L} {hfull : C.IsFull} :
    {i : I} → SpineDown C hfull i → ℤ
  | _, .first n _ _ _ => -(n : ℤ) + 1
  | _, .step p _ _ => p.rank + 1

/-- Integer rank of a `SpineWorld`, incremented by `1` along every transition edge. -/
def SpineWorld.rank {C : Concretization I L} {hfull : C.IsFull} :
    SpineWorld C hfull → ℤ
  | .spine n => -(n : ℤ)
  | .down d => d.rank

/-- Direct structural parent of a `SpineWorld`. -/
@[expose] def SpineWorld.parentDirect {C : Concretization I L} {hfull : C.IsFull} :
    SpineWorld C hfull → SpineWorld C hfull
  | .spine n => .spine (n + 1)
  | .down (.first n _ _ _) => .spine n
  | .down (.step p _ _) => .down p

@[simp] theorem SpineWorld.parentDirect_spine {C : Concretization I L} {hfull : C.IsFull} (n : ℕ) :
    (SpineWorld.spine (C := C) (hfull := hfull) n).parentDirect = .spine (n + 1) := rfl

@[simp] theorem SpineWorld.parentDirect_down_first {C : Concretization I L} {hfull : C.IsFull}
    (n : ℕ) (l : L) (idx : Fin (C.star l (spineAnc C hfull n)).length)
    (h : ∀ m, n = m + 1 → ¬ (l = spineLabel C hfull m ∧ idx.val = (spineIdx C hfull m).val)) :
    (SpineWorld.down (SpineDown.first n l idx h)).parentDirect = .spine n := rfl

@[simp] theorem SpineWorld.parentDirect_down_step {C : Concretization I L} {hfull : C.IsFull}
    {i : I} (p : SpineDown C hfull i) (l : L) (idx : Fin (C.star l i).length) :
    (SpineWorld.down (SpineDown.step p l idx)).parentDirect = .down p := rfl

/-- The unrolled acyclic, full, injective spine+tree concretization of `C`. -/
noncomputable def Concretization.toSpineTree (C : Concretization I L) (hfull : C.IsFull) :
    Concretization (SpineWorld C hfull) L where
  init := .spine 0
  alt l w := C.alt l w.val
  star l w :=
    match w with
    | .spine 0 =>
        (List.finRange (C.star l (spineAnc C hfull 0)).length).map fun idx =>
          .down (.first 0 l idx (fun _ hm => by omega))
    | .spine (m + 1) =>
        let _ : DecidableEq L := Classical.decEq L
        (List.finRange (C.star l (spineAnc C hfull (m + 1))).length).map fun idx =>
          if h : l = spineLabel C hfull m ∧ idx.val = (spineIdx C hfull m).val then
            .spine m
          else
            .down (.first (m + 1) l idx (fun m' hm' => by
              have hmeq : m = m' := Nat.succ.inj hm'
              subst hmeq
              exact h))
    | .down d =>
        (List.finRange (C.star l _).length).map fun idx => .down (.step d l idx)

/-- Every star child list in `C.toSpineTree hfull` has no duplicate worlds. -/
theorem Concretization.nodup_star_toSpineTree (C : Concretization I L) (hfull : C.IsFull)
    (l : L) (w : SpineWorld C hfull) : ((C.toSpineTree hfull).star l w).Nodup := by
  classical
  let idxOf : SpineWorld C hfull → ℕ
    | .spine _ => 0
    | .down (.first _ _ idx _) => idx.val
    | .down (.step _ _ idx) => idx.val
  cases w with
  | spine n =>
    cases n with
    | zero =>
      refine (List.nodup_finRange _).map fun idx₁ idx₂ h => Fin.ext ?_
      exact congrArg idxOf h
    | succ m =>
      let isSpine : SpineWorld C hfull → Bool
        | .spine _ => true
        | .down _ => false
      refine (List.nodup_finRange _).map fun idx₁ idx₂ h => Fin.ext ?_
      by_cases h₁ : l = spineLabel C hfull m ∧ idx₁.val = (spineIdx C hfull m).val
      · by_cases h₂ : l = spineLabel C hfull m ∧ idx₂.val = (spineIdx C hfull m).val
        · exact h₁.2.trans h₂.2.symm
        · rw [dite_eq_left_of_eq_true (eq_true h₁),
            dite_eq_right_of_eq_false (eq_false h₂)] at h
          exact absurd (congrArg isSpine h) Bool.false_ne_true.symm
      · by_cases h₂ : l = spineLabel C hfull m ∧ idx₂.val = (spineIdx C hfull m).val
        · rw [dite_eq_right_of_eq_false (eq_false h₁),
            dite_eq_left_of_eq_true (eq_true h₂)] at h
          exact absurd (congrArg isSpine h) Bool.false_ne_true
        · rw [dite_eq_right_of_eq_false (eq_false h₁),
            dite_eq_right_of_eq_false (eq_false h₂)] at h
          exact congrArg idxOf h
  | down d =>
    refine (List.nodup_finRange _).map fun idx₁ idx₂ h => Fin.ext ?_
    exact congrArg idxOf h

/-- Every edge in `C.toSpineTree hfull` goes from `y.parentDirect` to `y`. -/
theorem Concretization.toSpineTree_edge_eq_parentDirect {C : Concretization I L}
    {hfull : C.IsFull} {x y : SpineWorld C hfull}
    (h : (C.toSpineTree hfull).Edge x y) : x = y.parentDirect := by
  classical
  rw [Concretization.edge_iff] at h
  rcases h with ⟨l, hl⟩
  cases x with
  | spine n =>
    cases n with
    | zero =>
      simp only [toSpineTree, List.mem_map] at hl
      rcases hl with ⟨idx, _, rfl⟩
      rfl
    | succ m =>
      simp only [toSpineTree, List.mem_map] at hl
      rcases hl with ⟨idx, _, hy⟩
      split_ifs at hy with hc
      · subst hy; rfl
      · subst hy; rfl
  | down d =>
    simp only [toSpineTree, List.mem_map] at hl
    rcases hl with ⟨idx, _, rfl⟩
    rfl

/-- Every `y : SpineWorld C hfull` has an edge from `y.parentDirect`. -/
theorem Concretization.toSpineTree_edge_parentDirect (C : Concretization I L) (hfull : C.IsFull)
    (y : SpineWorld C hfull) : (C.toSpineTree hfull).Edge y.parentDirect y := by
  classical
  rw [Concretization.edge_iff]
  cases y with
  | spine m =>
    refine ⟨spineLabel C hfull m, ?_⟩
    simp only [SpineWorld.parentDirect, toSpineTree, List.mem_map]
    refine ⟨spineIdx C hfull m, List.mem_finRange _, ?_⟩
    simp
  | down d =>
    cases d with
    | first n l idx h =>
      cases n with
      | zero =>
        refine ⟨l, ?_⟩
        simp only [SpineWorld.parentDirect, toSpineTree, List.mem_map]
        exact ⟨idx, List.mem_finRange _, rfl⟩
      | succ m =>
        refine ⟨l, ?_⟩
        simp only [SpineWorld.parentDirect, toSpineTree, List.mem_map]
        refine ⟨idx, List.mem_finRange _, ?_⟩
        have hnot := h m rfl
        simp only [hnot, ↓reduceDIte]
    | step p l idx =>
      refine ⟨l, ?_⟩
      simp only [SpineWorld.parentDirect, toSpineTree, List.mem_map]
      exact ⟨idx, List.mem_finRange _, rfl⟩

/-- `C.toSpineTree hfull` is full. -/
theorem Concretization.isFull_toSpineTree (C : Concretization I L) (hfull : C.IsFull) :
    (C.toSpineTree hfull).IsFull := by
  rw [Concretization.isFull_iff]
  exact fun y => ⟨y.parentDirect, C.toSpineTree_edge_parentDirect hfull y⟩

/-- `C.toSpineTree hfull` is injective. -/
theorem Concretization.isInjective_toSpineTree (C : Concretization I L) (hfull : C.IsFull) :
    (C.toSpineTree hfull).IsInjective := by
  rw [Concretization.isInjective_iff]
  exact fun _ _ _ h₁ h₂ =>
    (toSpineTree_edge_eq_parentDirect h₁).trans (toSpineTree_edge_eq_parentDirect h₂).symm

/-- `parent` in `C.toSpineTree hfull` coincides with `SpineWorld.parentDirect`. -/
theorem Concretization.parent_toSpineTree (C : Concretization I L) (hfull : C.IsFull)
    (y : SpineWorld C hfull) :
    (C.toSpineTree hfull).parent (C.isFull_toSpineTree hfull) y = y.parentDirect :=
  (C.toSpineTree hfull).parent_eq_of_edge (C.isFull_toSpineTree hfull)
    (C.isInjective_toSpineTree hfull) (C.toSpineTree_edge_parentDirect hfull y)

/-- Every edge of `C.toSpineTree hfull` increases `SpineWorld.rank` by `1`. -/
theorem Concretization.toSpineTree_edge_rank {C : Concretization I L} {hfull : C.IsFull}
    {x y : SpineWorld C hfull} (h : (C.toSpineTree hfull).Edge x y) : y.rank = x.rank + 1 := by
  have hx := toSpineTree_edge_eq_parentDirect h
  subst hx
  cases y with
  | spine m =>
    simp [SpineWorld.parentDirect, SpineWorld.rank]
    omega
  | down d =>
    cases d with
    | first n l idx hc => simp [SpineWorld.parentDirect, SpineWorld.rank, SpineDown.rank]
    | step p l idx => simp [SpineWorld.parentDirect, SpineWorld.rank, SpineDown.rank]

/-- `C.toSpineTree hfull` is acyclic. -/
theorem Concretization.isAcyclic_toSpineTree (C : Concretization I L) (hfull : C.IsFull) :
    (C.toSpineTree hfull).IsAcyclic := by
  rw [Concretization.isAcyclic_iff]
  have hlt : ∀ {x y : SpineWorld C hfull},
      Relation.TransGen (C.toSpineTree hfull).Edge x y → x.rank < y.rank := by
    intro x y h
    induction h with
    | single h₁ =>
      have := toSpineTree_edge_rank h₁
      omega
    | tail _ h₂ ih =>
      have := toSpineTree_edge_rank h₂
      omega
  intro x hx
  exact lt_irrefl x.rank (hlt hx)

/-- `SpineWorld.val` is a concretization homomorphism preserving `star`, `parent`, and
`evalFull`. -/
theorem Concretization.evalFull_toSpineTree (C : Concretization I L) (hfull : C.IsFull)
    (hinj : C.IsInjective) (s : FullSRegex α L) (w : SpineWorld C hfull) :
    (C.toSpineTree hfull).evalFull (C.isFull_toSpineTree hfull) s w =
      C.evalFull hfull s w.val := by
  classical
  apply evalFull_hom (C.toSpineTree hfull) (C.isFull_toSpineTree hfull) C hfull SpineWorld.val s
  · intro _ _ _; rfl
  · intro l _ x
    cases x with
    | spine n =>
      cases n with
      | zero =>
        simp only [toSpineTree, List.map_map]
        exact List.map_getElem_finRange (C.star l (spineAnc C hfull 0))
      | succ m =>
        simp only [toSpineTree, List.map_map, Function.comp_def]
        have hfn : (fun idx : Fin (C.star l (spineAnc C hfull (m + 1))).length =>
            SpineWorld.val (if h : l = spineLabel C hfull m ∧ idx.val = (spineIdx C hfull m).val
              then SpineWorld.spine m
              else SpineWorld.down (.first (m + 1) l idx (fun m' hm' => by
                have hmeq : m = m' := Nat.succ.inj hm'
                subst hmeq
                exact h)))) =
            fun idx => (C.star l (spineAnc C hfull (m + 1)))[idx] := by
          funext idx
          split_ifs with hc
          · rcases hc with ⟨rfl, hval⟩
            have hidx : idx = spineIdx C hfull m := Fin.ext hval
            subst hidx
            exact (getElem_spineIdx C hfull m).symm
          · rfl
        rw [hfn]
        exact List.map_getElem_finRange (C.star l (spineAnc C hfull (m + 1)))
    | down d =>
      simp only [toSpineTree, List.map_map, Function.comp_def]
      exact List.map_getElem_finRange (C.star l _)
  · intro x
    rw [C.parent_toSpineTree hfull x]
    cases x with
    | spine m =>
      change spineAnc C hfull (m + 1) = C.parent hfull (spineAnc C hfull m)
      exact spineAnc_succ C hfull m
    | down d =>
      cases d with
      | first n l idx _ =>
        exact (C.parent_eq_of_edge hfull hinj
          ((C.edge_iff _ _).mpr ⟨l, List.getElem_mem idx.isLt⟩)).symm
      | step p l idx =>
        exact (C.parent_eq_of_edge hfull hinj
          ((C.edge_iff _ _).mpr ⟨l, List.getElem_mem idx.isLt⟩)).symm

/-- Every full, injective concretization (even cyclic) can be unrolled into an acyclic, full,
injective concretization preserving `evalFull` at the initial world. -/
theorem exists_acyclic_full_injective_of_full_injective (C : Concretization I L)
    (hfull : C.IsFull) (hinj : C.IsInjective) :
    ∃ (I' : Type (max w v)) (C' : Concretization I' L) (hfull' : C'.IsFull),
      C'.IsAcyclic ∧ C'.IsInjective ∧
      ∀ (α : Type u) (s : FullSRegex α L),
        C'.evalFull hfull' s C'.init = C.evalFull hfull s C.init :=
  ⟨SpineWorld C hfull, C.toSpineTree hfull, C.isFull_toSpineTree hfull,
    C.isAcyclic_toSpineTree hfull, C.isInjective_toSpineTree hfull,
    fun _ s => C.evalFull_toSpineTree hfull hinj s (.spine 0)⟩

/-- Off-spine downward nodes for a detached-spine concretization over active label list `ls`. -/
inductive DetachedNode (C : Concretization I L) (hfull : C.IsFull) (ls : List L) :
    I → Type (max w v) where
  /-- First off-spine step from spine level `n` via an active label `l ∈ ls`. -/
  | first (n : ℕ) (l : L) (hl : l ∈ ls) (idx : Fin (C.star l (spineAnc C hfull n)).length) :
      DetachedNode C hfull ls ((C.star l (spineAnc C hfull n))[idx])
  /-- Further downward step via an active label `l ∈ ls`. -/
  | step {i : I} (p : DetachedNode C hfull ls i) (l : L) (hl : l ∈ ls)
      (idx : Fin (C.star l i).length) : DetachedNode C hfull ls ((C.star l i)[idx])

/-- World type for a detached-spine concretization over active label list `ls`. -/
inductive DetachedSpineWorld (C : Concretization I L) (hfull : C.IsFull) (ls : List L) :
    Type (max w v) where
  /-- Spine node `n` steps above `init`. -/
  | spine (n : ℕ) : DetachedSpineWorld C hfull ls
  /-- Strictly off-spine downward tree node at underlying world `i`. -/
  | down {i : I} (d : DetachedNode C hfull ls i) : DetachedSpineWorld C hfull ls

/-- Underlying original world in `I` of a `DetachedSpineWorld`. -/
noncomputable def DetachedSpineWorld.val {C : Concretization I L} {hfull : C.IsFull}
    {ls : List L} : DetachedSpineWorld C hfull ls → I
  | .spine n => spineAnc C hfull n
  | .down (i := i) _ => i

/-- Integer rank of a `DetachedNode`. -/
def DetachedNode.rank {C : Concretization I L} {hfull : C.IsFull} {ls : List L} :
    {i : I} → DetachedNode C hfull ls i → ℤ
  | _, .first n _ _ _ => -(n : ℤ) + 1
  | _, .step p _ _ _ => p.rank + 1

/-- Integer rank of a `DetachedSpineWorld`. -/
def DetachedSpineWorld.rank {C : Concretization I L} {hfull : C.IsFull} {ls : List L} :
    DetachedSpineWorld C hfull ls → ℤ
  | .spine n => -(n : ℤ)
  | .down d => d.rank

/-- Direct structural parent of a `DetachedSpineWorld`. -/
def DetachedSpineWorld.parentDirect {C : Concretization I L} {hfull : C.IsFull} {ls : List L} :
    DetachedSpineWorld C hfull ls → DetachedSpineWorld C hfull ls
  | .spine n => .spine (n + 1)
  | .down (.first n _ _ _) => .spine n
  | .down (.step p _ _ _) => .down p

/-- Build the detached-spine concretization for active label list `ls` and fresh spine label
`l_spine ∉ ls`. -/
noncomputable def Concretization.toDetachedSpine (C : Concretization I L) (hfull : C.IsFull)
    (ls : List L) (l_spine : L) : Concretization (DetachedSpineWorld C hfull ls) L where
  init := .spine 0
  alt l w := C.alt l w.val
  star l w :=
    let _ : DecidableEq L := Classical.decEq L
    match w with
    | .spine 0 =>
        if hl : l ∈ ls then
          (List.finRange (C.star l (spineAnc C hfull 0)).length).map fun idx =>
            .down (.first 0 l hl idx)
        else []
    | .spine (m + 1) =>
        if l = l_spine then [.spine m]
        else if hl : l ∈ ls then
          (List.finRange (C.star l (spineAnc C hfull (m + 1))).length).map fun idx =>
            .down (.first (m + 1) l hl idx)
        else []
    | .down d =>
        if hl : l ∈ ls then
          (List.finRange (C.star l _).length).map fun idx => .down (.step d l hl idx)
        else []

/-- Every edge in `C.toDetachedSpine hfull ls l_spine` has source equal to `y.parentDirect`. -/
theorem Concretization.toDetachedSpine_edge_eq_parentDirect {C : Concretization I L}
    {hfull : C.IsFull} {ls : List L} {l_spine : L}
    {x y : DetachedSpineWorld C hfull ls}
    (h : (C.toDetachedSpine hfull ls l_spine).Edge x y) : x = y.parentDirect := by
  classical
  rw [Concretization.edge_iff] at h
  rcases h with ⟨l, hl⟩
  cases x with
  | spine n =>
    cases n with
    | zero =>
      simp only [toDetachedSpine] at hl
      split_ifs at hl with hmem
      · rw [List.mem_map] at hl
        rcases hl with ⟨idx, _, rfl⟩
        rfl
      · simp at hl
    | succ m =>
      simp only [toDetachedSpine] at hl
      split_ifs at hl with hls hmem
      · simp only [List.mem_singleton] at hl
        subst hl; rfl
      · rw [List.mem_map] at hl
        rcases hl with ⟨idx, _, rfl⟩
        rfl
      · simp at hl
  | down d =>
    simp only [toDetachedSpine] at hl
    split_ifs at hl with hmem
    · rw [List.mem_map] at hl
      rcases hl with ⟨idx, _, rfl⟩
      rfl
    · simp at hl

/-- Every `y : DetachedSpineWorld C hfull ls` has an edge from `y.parentDirect` whenever
`l_spine ∉ ls`. -/
theorem Concretization.toDetachedSpine_edge_parentDirect (C : Concretization I L) (hfull : C.IsFull)
    {ls : List L} {l_spine : L} (hfresh : l_spine ∉ ls) (y : DetachedSpineWorld C hfull ls) :
    (C.toDetachedSpine hfull ls l_spine).Edge y.parentDirect y := by
  classical
  rw [Concretization.edge_iff]
  cases y with
  | spine m =>
    exact ⟨l_spine, by simp [DetachedSpineWorld.parentDirect, toDetachedSpine]⟩
  | down d =>
    cases d with
    | first n l hl idx =>
      have hne : l ≠ l_spine := fun heq => hfresh (heq ▸ hl)
      cases n with
      | zero =>
        refine ⟨l, ?_⟩
        simp only [DetachedSpineWorld.parentDirect, toDetachedSpine, hl, ↓reduceDIte,
          List.mem_map]
        exact ⟨idx, List.mem_finRange _, rfl⟩
      | succ m =>
        refine ⟨l, ?_⟩
        simp only [DetachedSpineWorld.parentDirect, toDetachedSpine, hne, ↓reduceIte, hl,
          ↓reduceDIte, List.mem_map]
        exact ⟨idx, List.mem_finRange _, rfl⟩
    | step p l hl idx =>
      refine ⟨l, ?_⟩
      simp only [DetachedSpineWorld.parentDirect, toDetachedSpine, hl, ↓reduceDIte, List.mem_map]
      exact ⟨idx, List.mem_finRange _, rfl⟩

/-- `C.toDetachedSpine hfull ls l_spine` is full when `l_spine ∉ ls`. -/
theorem Concretization.isFull_toDetachedSpine (C : Concretization I L) (hfull : C.IsFull)
    {ls : List L} {l_spine : L} (hfresh : l_spine ∉ ls) :
    (C.toDetachedSpine hfull ls l_spine).IsFull := by
  rw [Concretization.isFull_iff]
  exact fun y => ⟨y.parentDirect, C.toDetachedSpine_edge_parentDirect hfull hfresh y⟩

/-- `C.toDetachedSpine hfull ls l_spine` is injective. -/
theorem Concretization.isInjective_toDetachedSpine (C : Concretization I L) (hfull : C.IsFull)
    (ls : List L) (l_spine : L) :
    (C.toDetachedSpine hfull ls l_spine).IsInjective := by
  rw [Concretization.isInjective_iff]
  exact fun _ _ _ h₁ h₂ =>
    (toDetachedSpine_edge_eq_parentDirect h₁).trans (toDetachedSpine_edge_eq_parentDirect h₂).symm

/-- `C.toDetachedSpine hfull ls l_spine` is acyclic. -/
theorem Concretization.isAcyclic_toDetachedSpine (C : Concretization I L) (hfull : C.IsFull)
    (ls : List L) (l_spine : L) :
    (C.toDetachedSpine hfull ls l_spine).IsAcyclic := by
  rw [Concretization.isAcyclic_iff]
  have hrank : ∀ {x y : DetachedSpineWorld C hfull ls},
      (C.toDetachedSpine hfull ls l_spine).Edge x y → y.rank = x.rank + 1 := by
    intro x y h
    rw [toDetachedSpine_edge_eq_parentDirect h]
    cases y with
    | spine m => simp [DetachedSpineWorld.parentDirect, DetachedSpineWorld.rank]; omega
    | down d =>
      cases d with
      | first n l hl idx =>
        simp [DetachedSpineWorld.parentDirect, DetachedSpineWorld.rank, DetachedNode.rank]
      | step p l hl idx =>
        simp [DetachedSpineWorld.parentDirect, DetachedSpineWorld.rank, DetachedNode.rank]
  have hlt : ∀ {x y : DetachedSpineWorld C hfull ls},
      Relation.TransGen (C.toDetachedSpine hfull ls l_spine).Edge x y → x.rank < y.rank := by
    intro x y h
    induction h with
    | single h₁ => have := hrank h₁; omega
    | tail _ h₂ ih => have := hrank h₂; omega
  intro x hx
  exact lt_irrefl x.rank (hlt hx)

/-- `parent` in `C.toDetachedSpine` coincides with `DetachedSpineWorld.parentDirect`. -/
theorem Concretization.parent_toDetachedSpine (C : Concretization I L) (hfull : C.IsFull)
    {ls : List L} {l_spine : L} (hfresh : l_spine ∉ ls) (x : DetachedSpineWorld C hfull ls) :
    (C.toDetachedSpine hfull ls l_spine).parent (C.isFull_toDetachedSpine hfull hfresh) x =
      x.parentDirect :=
  (C.toDetachedSpine hfull ls l_spine).parent_eq_of_edge
    (C.isFull_toDetachedSpine hfull hfresh) (C.isInjective_toDetachedSpine hfull ls l_spine)
    (C.toDetachedSpine_edge_parentDirect hfull hfresh x)

/-- `C.toDetachedSpine hfull ls l_spine` preserves `evalFull` for every full sregex whose labels
all lie in `ls`. -/
theorem Concretization.evalFull_toDetachedSpine (C : Concretization I L) (hfull : C.IsFull)
    (hinj : C.IsInjective) {ls : List L} {l_spine : L} (hfresh : l_spine ∉ ls)
    (s : FullSRegex α L) (hsub : ∀ l ∈ s.labelsList, l ∈ ls)
    (w : DetachedSpineWorld C hfull ls) :
    (C.toDetachedSpine hfull ls l_spine).evalFull
        (C.isFull_toDetachedSpine hfull hfresh) s w = C.evalFull hfull s w.val := by
  classical
  apply evalFull_hom (C.toDetachedSpine hfull ls l_spine)
    (C.isFull_toDetachedSpine hfull hfresh) C hfull DetachedSpineWorld.val s
  · intro _ _ _; rfl
  · intro l hl x
    have hmem : l ∈ ls := hsub l hl
    have hne : l ≠ l_spine := fun heq => hfresh (heq ▸ hmem)
    cases x with
    | spine n =>
      cases n with
      | zero =>
        simp only [toDetachedSpine, hmem, ↓reduceDIte, List.map_map]
        exact List.map_getElem_finRange (C.star l (spineAnc C hfull 0))
      | succ m =>
        simp only [toDetachedSpine, hne, ↓reduceIte, hmem, ↓reduceDIte, List.map_map]
        exact List.map_getElem_finRange (C.star l (spineAnc C hfull (m + 1)))
    | down d =>
      simp only [toDetachedSpine, hmem, ↓reduceDIte, List.map_map]
      exact List.map_getElem_finRange (C.star l _)
  · intro x
    rw [C.parent_toDetachedSpine hfull hfresh x]
    cases x with
    | spine m =>
      change spineAnc C hfull (m + 1) = C.parent hfull (spineAnc C hfull m)
      exact spineAnc_succ C hfull m
    | down d =>
      cases d with
      | first n l hl idx =>
        exact (C.parent_eq_of_edge hfull hinj
          ((C.edge_iff _ _).mpr ⟨l, List.getElem_mem idx.isLt⟩)).symm
      | step p l hl idx =>
        exact (C.parent_eq_of_edge hfull hinj
          ((C.edge_iff _ _).mpr ⟨l, List.getElem_mem idx.isLt⟩)).symm

end SpineUnroll

/-! ### Theorem `prop:adequacy`: Adequacy with Regular Expressions (`main.tex:450-496`) -/

section Adequacy

open scoped Language

variable {α : Type u} {L : Type v}

/-- Combine two concretizations over disjoint label subsets via a product world space `I₁ × I₂`. -/
noncomputable def Concretization.combineDisjoint {I₁ I₂ : Type*} (C₁ : Concretization I₁ L)
    (C₂ : Concretization I₂ L) (L₁ : List L) : Concretization (I₁ × I₂) L where
  init := (C₁.init, C₂.init)
  alt l p :=
    let _ : DecidableEq L := Classical.decEq L
    if l ∈ L₁ then C₁.alt l p.1 else C₂.alt l p.2
  star l p :=
    let _ : DecidableEq L := Classical.decEq L
    if l ∈ L₁ then (C₁.star l p.1).map (·, p.2) else (C₂.star l p.2).map (p.1, ·)

/-- `combineDisjoint` preserves `evalPure` on any pure sregex whose labels lie in `L₁`. -/
theorem Concretization.evalPure_combineDisjoint_left {I₁ I₂ : Type*} (C₁ : Concretization I₁ L)
    (C₂ : Concretization I₂ L) (L₁ : List L) (r : PureSRegex α L)
    (hsub : ∀ l ∈ r.labelsList, l ∈ L₁) (p : I₁ × I₂) :
    (C₁.combineDisjoint C₂ L₁).evalPure r p = C₁.evalPure r p.1 := by
  classical
  apply evalPure_hom (C₁.combineDisjoint C₂ L₁) C₁ Prod.fst r
  · intro l hl q; simp [combineDisjoint, hsub l hl]
  · intro l hl q; simp [combineDisjoint, hsub l hl, List.map_map, Function.comp_def]

/-- `combineDisjoint` preserves `evalPure` on any pure sregex whose labels are disjoint from
`L₁`. -/
theorem Concretization.evalPure_combineDisjoint_right {I₁ I₂ : Type*} (C₁ : Concretization I₁ L)
    (C₂ : Concretization I₂ L) (L₁ : List L) (s : PureSRegex α L)
    (hdisj : ∀ l ∈ s.labelsList, l ∉ L₁) (p : I₁ × I₂) :
    (C₁.combineDisjoint C₂ L₁).evalPure s p = C₂.evalPure s p.2 := by
  classical
  apply evalPure_hom (C₁.combineDisjoint C₂ L₁) C₂ Prod.snd s
  · intro l hl q; simp [combineDisjoint, hdisj l hl]
  · intro l hl q; simp [combineDisjoint, hdisj l hl, List.map_map, Function.comp_def]

/-- Pure concatenation of label-disjoint pure sregexes equals language concatenation. -/
theorem PureSRegex.lang_concat_of_disjoint (r s : PureSRegex α L)
    (hdisj : ∀ l ∈ r.labelsList, l ∉ s.labelsList) :
    (r.concat s).lang = r.lang * s.lang := by
  ext w
  rw [PureSRegex.mem_lang_iff, Language.mem_mul]
  constructor
  · rintro ⟨I, C, hC⟩
    rw [Concretization.evalPure_concat_eq_some] at hC
    rcases hC with ⟨w₁, w₂, h₁, h₂, rfl⟩
    exact ⟨w₁, (PureSRegex.mem_lang_iff r w₁).mpr ⟨I, C, h₁⟩,
      w₂, (PureSRegex.mem_lang_iff s w₂).mpr ⟨I, C, h₂⟩, rfl⟩
  · rintro ⟨w₁, h₁, w₂, h₂, rfl⟩
    rw [PureSRegex.mem_lang_iff] at h₁ h₂
    rcases h₁ with ⟨I₁, C₁, h₁⟩
    rcases h₂ with ⟨I₂, C₂, h₂⟩
    refine ⟨I₁ × I₂, C₁.combineDisjoint C₂ r.labelsList, ?_⟩
    rw [Concretization.evalPure_concat_eq_some]
    refine ⟨w₁, w₂, ?_, ?_, rfl⟩
    · rw [C₁.evalPure_combineDisjoint_left C₂ r.labelsList r (fun _ h => h)]
      exact h₁
    · rw [C₁.evalPure_combineDisjoint_right C₂ r.labelsList s (fun l hl hr => hdisj l hr hl)]
      exact h₂

/-- Pure alternation with a fresh label equals language union. -/
theorem PureSRegex.lang_alt_of_fresh (l : L) (r s : PureSRegex α L)
    (hr : l ∉ r.labelsList) (hs : l ∉ s.labelsList) :
    (PureSRegex.alt l r s).lang = r.lang + s.lang := by
  classical
  ext w
  rw [PureSRegex.mem_lang_iff, Language.mem_add, PureSRegex.mem_lang_iff, PureSRegex.mem_lang_iff]
  constructor
  · rintro ⟨I, C, hC⟩
    rw [Concretization.evalPure_alt_eq] at hC
    cases hch : C.alt l C.init
    · exact Or.inl ⟨I, C, by simpa [hch] using hC⟩
    · exact Or.inr ⟨I, C, by simpa [hch] using hC⟩
  · rintro (⟨I, C, hC⟩ | ⟨I, C, hC⟩)
    · let C' : Concretization I L :=
        { C with alt := fun l' i => if l' = l then .left else C.alt l' i }
      refine ⟨I, C', ?_⟩
      rw [Concretization.evalPure_alt_eq]
      have hleft : C'.alt l C'.init = .left := by simp [C']
      rw [hleft, Choice.apply_left]
      have heq : C'.evalPure r C'.init = C.evalPure r C.init :=
        Concretization.evalPure_congr_labels C' C r
          (fun l' hl' i => by
            have hne : l' ≠ l := fun h => hr (h ▸ hl')
            simp [C', hne])
          (fun _ _ _ => rfl) C.init
      exact heq.trans hC
    · let C' : Concretization I L :=
        { C with alt := fun l' i => if l' = l then .right else C.alt l' i }
      refine ⟨I, C', ?_⟩
      rw [Concretization.evalPure_alt_eq]
      have hright : C'.alt l C'.init = .right := by simp [C']
      rw [hright, Choice.apply_right]
      have heq : C'.evalPure s C'.init = C.evalPure s C.init :=
        Concretization.evalPure_congr_labels C' C s
          (fun l' hl' i => by
            have hne : l' ≠ l := fun h => hs (h ▸ hl')
            simp [C', hne])
          (fun _ _ _ => rfl) C.init
      exact heq.trans hC

/-- Pure Kleene star always equals language Kleene star (even if `l` occurs inside `r`, because
the outer star at the initial world transitions to fresh sub-worlds). -/
theorem PureSRegex.lang_star (l : L) (r : PureSRegex α L) :
    (PureSRegex.star l r).lang = KStar.kstar r.lang := by
  classical
  ext w
  rw [PureSRegex.mem_lang_iff, Language.mem_kstar]
  constructor
  · rintro ⟨I, C, hC⟩
    rw [Concretization.evalPure_star_eq_some] at hC
    rcases hC with ⟨ws, hws, rfl⟩
    refine ⟨ws, rfl, fun u hu => ?_⟩
    rw [PureSRegex.mem_lang_iff]
    rw [Concretization.list_mapM_option_eq_some] at hws
    rcases hws with ⟨hlen, hget⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    have hk' : k < (C.star l C.init).length := hlen.symm ▸ hk
    let j := (C.star l C.init)[k]
    refine ⟨I, C.withInit j, ?_⟩
    have hcongr : (C.withInit j).evalPure r (C.withInit j).init = C.evalPure r j :=
      Concretization.evalPure_congr_labels (C.withInit j) C r
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) j
    exact hcongr.trans (hget k hk')
  · rintro ⟨ws, rfl, hws⟩
    have hex : ∀ k : Fin ws.length,
        ∃ C : Concretization ℕ L, C.evalPure r C.init = some ws[k.val] :=
      fun k => (mem_lang_iff_exists_nat r ws[k.val]).mp (hws ws[k.val] (List.getElem_mem k.isLt))
    let Cs : Fin ws.length → Concretization ℕ L := fun k => (hex k).choose
    have hCs : ∀ k : Fin ws.length, (Cs k).evalPure r (Cs k).init = some ws[k.val] :=
      fun k => (hex k).choose_spec
    let C : Concretization (Option (Fin ws.length × ℕ)) L :=
      { init := none
        alt := fun l' x =>
          match x with
          | none => .left
          | some (k, n) => (Cs k).alt l' n
        star := fun l' x =>
          match x with
          | none =>
              if l' = l then (List.finRange ws.length).map fun k => some (k, (Cs k).init)
              else []
          | some (k, n) => ((Cs k).star l' n).map fun n' => some (k, n') }
    have heval : ∀ (t : PureSRegex α L) (k : Fin ws.length) (n : ℕ),
        C.evalPure t (some (k, n)) = (Cs k).evalPure t n := by
      intro t
      induction t with
      | empty | epsilon | char => intro _ _; rfl
      | concat r₁ r₂ ih₁ ih₂ => intro k n; simp [Concretization.evalPure_concat, ih₁, ih₂]
      | alt l' r₁ r₂ ih₁ ih₂ =>
        intro k n
        cases h : (Cs k).alt l' n <;> simp [Concretization.evalPure_alt_eq, C, h, ih₁, ih₂]
      | star l' r₁ ih₁ =>
        intro k n
        have hmap : ∀ ns : List ℕ,
            (ns.map fun n' => some (k, n')).mapM (C.evalPure r₁) =
              ns.mapM ((Cs k).evalPure r₁) := by
          intro ns
          induction ns with
          | nil => rfl
          | cons m ms ihms => simp [List.mapM_cons, ih₁ k m, ihms]
        change ((((Cs k).star l' n).map fun n' => some (k, n')).mapM (C.evalPure r₁)).bind
          (fun ws => some ws.flatten) =
          (((Cs k).star l' n).mapM ((Cs k).evalPure r₁)).bind (fun ws => some ws.flatten)
        rw [hmap]
    refine ⟨Option (Fin ws.length × ℕ), C, ?_⟩
    rw [Concretization.evalPure_star_eq_some]
    refine ⟨ws, ?_, rfl⟩
    rw [Concretization.list_mapM_option_eq_some]
    have hst : C.star l C.init = (List.finRange ws.length).map fun k => some (k, (Cs k).init) := by
      simp [C]
    rw [hst]
    refine ⟨by simp, fun idx hidx => ?_⟩
    simp only [List.length_map, List.length_finRange] at hidx
    simp only [List.getElem_map, List.getElem_finRange]
    exact (heval r ⟨idx, hidx⟩ (Cs ⟨idx, hidx⟩).init).trans (hCs ⟨idx, hidx⟩)

/-- **Theorem `prop:adequacy` (`main.tex:450-496`)**: if every operator (`alt` and `star`) in a
pure sregex `s` carries a unique label (`s.labelsList.Nodup`), then `s` generates the exact same
language as its underlying classical regular expression `s.eraseLabels`. -/
theorem lang_eq_matches'_of_nodup_labels (s : PureSRegex α L) (hnd : s.labelsList.Nodup) :
    s.lang = s.eraseLabels.matches' := by
  induction s with
  | empty => simp
  | epsilon => simp
  | char a => simp
  | concat r t ihr iht =>
    simp only [PureSRegex.labelsList_concat, List.nodup_append] at hnd
    rcases hnd with ⟨hndr, hndt, hdisj⟩
    rw [PureSRegex.lang_concat_of_disjoint r t (fun l hl₁ hl₂ => hdisj l hl₁ l hl₂ rfl),
      ihr hndr, iht hndt]
    simp
  | alt l r t ihr iht =>
    simp only [PureSRegex.labelsList_alt, List.nodup_cons, List.mem_append, not_or,
      List.nodup_append] at hnd
    rcases hnd with ⟨⟨hlr, hlt⟩, hndr, hndt, _⟩
    rw [PureSRegex.lang_alt_of_fresh l r t hlr hlt, ihr hndr, iht hndt]
    simp
  | star l r ihr =>
    simp only [PureSRegex.labelsList_star, List.nodup_cons] at hnd
    rw [PureSRegex.lang_star l r, ihr hnd.2]
    exact (RegularExpression.matches'_star r.eraseLabels).symm

/-- Assign distinct consecutive `ℕ` labels starting at `n` to every operator of a classical
`RegularExpression α`, returning the labeled `PureSRegex α ℕ` and the next unused label. -/
def labelRegularExpression : RegularExpression α → ℕ → PureSRegex α ℕ × ℕ
  | .zero, n => (.empty, n)
  | .epsilon, n => (.epsilon, n)
  | .char a, n => (.char a, n)
  | .plus r s, n =>
      let p₁ := labelRegularExpression r (n + 1)
      let p₂ := labelRegularExpression s p₁.2
      (.alt n p₁.1 p₂.1, p₂.2)
  | .comp r s, n =>
      let p₁ := labelRegularExpression r n
      let p₂ := labelRegularExpression s p₁.2
      (.concat p₁.1 p₂.1, p₂.2)
  | .star r, n =>
      let p₁ := labelRegularExpression r (n + 1)
      (.star n p₁.1, p₁.2)

private theorem labelRegularExpression_spec (e : RegularExpression α) (n : ℕ) :
    let p := labelRegularExpression e n
    p.1.eraseLabels = e ∧ n ≤ p.2 ∧
      (∀ l ∈ p.1.labelsList, n ≤ l ∧ l < p.2) ∧ p.1.labelsList.Nodup := by
  induction e generalizing n with
  | zero => simp [labelRegularExpression]
  | epsilon => simp [labelRegularExpression]
  | char a => simp [labelRegularExpression]
  | plus r s ihr ihs =>
    rcases ihr (n + 1) with ⟨hr_er, hr_le, hr_rng, hr_nd⟩
    rcases ihs (labelRegularExpression r (n + 1)).2 with ⟨hs_er, hs_le, hs_rng, hs_nd⟩
    dsimp only [labelRegularExpression]
    refine ⟨?_, by omega, ?_, ?_⟩
    · simp [hr_er, hs_er]
    · intro l hl
      simp only [PureSRegex.labelsList_alt, List.mem_cons, List.mem_append] at hl
      rcases hl with rfl | hl₁ | hl₂
      · omega
      · have := hr_rng l hl₁; omega
      · have := hs_rng l hl₂; omega
    · simp only [PureSRegex.labelsList_alt, List.nodup_cons, List.mem_append, not_or,
        List.nodup_append]
      refine ⟨⟨fun h => by have := hr_rng n h; omega, fun h => by have := hs_rng n h; omega⟩,
        hr_nd, hs_nd, fun a ha b hb hab => by
          subst hab
          have := hr_rng a ha; have := hs_rng a hb; omega⟩
  | comp r s ihr ihs =>
    rcases ihr n with ⟨hr_er, hr_le, hr_rng, hr_nd⟩
    rcases ihs (labelRegularExpression r n).2 with ⟨hs_er, hs_le, hs_rng, hs_nd⟩
    dsimp only [labelRegularExpression]
    refine ⟨?_, by omega, ?_, ?_⟩
    · simp [hr_er, hs_er]
    · intro l hl
      simp only [PureSRegex.labelsList_concat, List.mem_append] at hl
      rcases hl with hl₁ | hl₂
      · have := hr_rng l hl₁; omega
      · have := hs_rng l hl₂; omega
    · simp only [PureSRegex.labelsList_concat, List.nodup_append]
      exact ⟨hr_nd, hs_nd, fun a ha b hb hab => by
        subst hab
        have := hr_rng a ha; have := hs_rng a hb; omega⟩
  | star r ihr =>
    rcases ihr (n + 1) with ⟨hr_er, hr_le, hr_rng, hr_nd⟩
    dsimp only [labelRegularExpression]
    refine ⟨?_, by omega, ?_, ?_⟩
    · simp [hr_er]
    · intro l hl
      simp only [PureSRegex.labelsList_star, List.mem_cons] at hl
      rcases hl with rfl | hl₁
      · omega
      · have := hr_rng l hl₁; omega
    · simp only [PureSRegex.labelsList_star, List.nodup_cons]
      exact ⟨fun h => by have := hr_rng n h; omega, hr_nd⟩

/-- Every classical regular expression can be uniquely labeled into an equivalent pure sregex
(when `L` is infinite). -/
theorem exists_pureSRegex_of_regularExpression [Infinite L] (e : RegularExpression α) :
    ∃ s : PureSRegex α L, s.eraseLabels = e ∧ s.labelsList.Nodup ∧ s.lang = e.matches' := by
  let f : ℕ ↪ L := Infinite.natEmbedding L
  let p := labelRegularExpression e 0
  have hspec := labelRegularExpression_spec e 0
  let s : PureSRegex α L := p.1.relabel f
  have hnd : s.labelsList.Nodup := by
    rw [PureSRegex.labelsList_relabel]
    exact hspec.2.2.2.map f.injective
  have her : s.eraseLabels = e := by
    have hre : ∀ t : PureSRegex α ℕ, (t.relabel f).eraseLabels = t.eraseLabels := by
      intro t
      induction t <;> simp [*]
    rw [hre, hspec.1]
  refine ⟨s, her, hnd, ?_⟩
  rw [lang_eq_matches'_of_nodup_labels s hnd, her]

/-- **Corollary `ex:starstar` (`main.tex:507-509`)**:
`L((a^{*_1})^{*_1}) = L((a^{*_2})^{*_1}) = L((a^*)^*) = L(a^*)`. -/
theorem corollary_starstar (a : α) :
    (PureSRegex.star (1 : ℕ) (.star 1 (.char a))).lang =
        (PureSRegex.star (1 : ℕ) (.star 2 (.char a))).lang ∧
      (PureSRegex.star (1 : ℕ) (.star 2 (.char a))).lang =
        (RegularExpression.star (.star (.char a))).matches' ∧
      (RegularExpression.star (.star (.char a))).matches' =
        (RegularExpression.star (.char a)).matches' := by
  have h1 : (PureSRegex.star (1 : ℕ) (.star 1 (.char a))).lang =
      KStar.kstar (KStar.kstar ({[a]} : Language α)) := by
    rw [PureSRegex.lang_star, PureSRegex.lang_star, PureSRegex.lang_char]
  have h2 : (PureSRegex.star (1 : ℕ) (.star 2 (.char a))).lang =
      KStar.kstar (KStar.kstar ({[a]} : Language α)) := by
    rw [PureSRegex.lang_star, PureSRegex.lang_star, PureSRegex.lang_char]
  have h3 : (RegularExpression.star (.star (.char a))).matches' =
      KStar.kstar (KStar.kstar ({[a]} : Language α)) := by
    rw [RegularExpression.matches'_star, RegularExpression.matches'_star,
      RegularExpression.matches'_char]
  have h4 : (RegularExpression.star (.char a)).matches' = KStar.kstar ({[a]} : Language α) := by
    rw [RegularExpression.matches'_star, RegularExpression.matches'_char]
  refine ⟨h1.trans h2.symm, h2.trans h3.symm, ?_⟩
  rw [h3, h4]
  ext w
  rw [Language.mem_kstar, Language.mem_kstar]
  constructor
  · rintro ⟨ws, rfl, hws⟩
    have hex : ∀ u ∈ ws, ∃ us : List (List α),
        u = us.flatten ∧ ∀ x ∈ us, x ∈ ({[a]} : Language α) :=
      fun u hu => (Language.mem_kstar.mp (hws u hu))
    induction ws with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons u ws ih =>
      obtain ⟨us, hu_eq, hus⟩ := hex u List.mem_cons_self
      obtain ⟨vs, hflat, hvs⟩ :=
        ih (fun v hv => hws v (List.mem_cons_of_mem u hv))
          (fun v hv => hex v (List.mem_cons_of_mem u hv))
      refine ⟨us ++ vs, by simp [hu_eq, hflat], fun x hx => ?_⟩
      rcases List.mem_append.mp hx with h | h
      · exact hus x h
      · exact hvs x h
  · rintro ⟨ws, rfl, hws⟩
    exact ⟨[ws.flatten], by simp, fun u hu => by
      simp only [List.mem_singleton] at hu
      subst hu
      exact Language.mem_kstar.mpr ⟨ws, rfl, hws⟩⟩

end Adequacy

end Papers.arxiv_2608_18007
