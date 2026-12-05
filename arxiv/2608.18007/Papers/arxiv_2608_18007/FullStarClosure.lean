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
import Mathlib.Data.Nat.Pairing

/-!
# Kleene Star Closure for Full Synchronized Languages

This file formalizes the full-sregex Kleene star closure proposition from Section 6
(`main.tex:791-799`) of `arXiv:2608.18007`:
- `FullSRegex.elimTopUp`: removes top-level escaping uptransitions while preserving synchronization
  via tagged labels `(k, l)`;
- `FullSRegex.exists_upDepth_zero_equiv`: every full sregex over an infinite label set is equivalent
  to one with `upDepth = 0`;
- `FullSRegex.lang_star_of_upDepth_zero`: for any full sregex `t` with `t.upDepth = 0` and fresh
  label `l₀ ∉ t.labelsList`, `(FullSRegex.star l₀ t).lang = KStar.kstar t.lang`;
- `isFullSynchronized_kstar`: full synchronized languages are closed under Kleene star.
-/

namespace Papers.arxiv_2608_18007

public section

universe u v

variable {α : Type u} {L : Type v}

private theorem exists_fresh_label_star [Infinite L] (ls : List L) : ∃ l : L, l ∉ ls := by
  classical
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset ls.toFinset
  exact ⟨l, by simpa using hl⟩

/-- Eliminates all top-level escaping uptransitions from a full sregex `s` by tracking `(k, d)`:
spine ancestor index `k` and current star-nesting depth `d` below `.spine k`, renaming every
operator label `l` to `tag k l` and dropping any `up` occurring at `d = 0` (`main.tex:798`). -/
def FullSRegex.elimTopUp (tag : ℕ → L → L) (k d : ℕ) : FullSRegex α L → FullSRegex α L
  | .empty => .empty
  | .epsilon => .epsilon
  | .char a => .char a
  | .concat r₁ r₂ => .concat (elimTopUp tag k d r₁) (elimTopUp tag k d r₂)
  | .alt l r₁ r₂ => .alt (tag k l) (elimTopUp tag k d r₁) (elimTopUp tag k d r₂)
  | .star l r => .star (tag k l) (elimTopUp tag k (d + 1) r)
  | .up r =>
      match d with
      | 0 => elimTopUp tag (k + 1) 0 r
      | d' + 1 => .up (elimTopUp tag k d' r)

/-- `elimTopUp tag k d t` has `upDepth ≤ d`; in particular `(elimTopUp tag 0 0 s).upDepth = 0`. -/
theorem FullSRegex.upDepth_elimTopUp_le (tag : ℕ → L → L) (t : FullSRegex α L) :
    ∀ k d : ℕ, (t.elimTopUp tag k d).upDepth ≤ d := by
  induction t with
  | empty | epsilon | char => intro _ _; simp [elimTopUp]
  | concat r₁ r₂ ih₁ ih₂ =>
    intro k d
    simp only [elimTopUp, upDepth]
    exact max_le (ih₁ k d) (ih₂ k d)
  | alt l r₁ r₂ ih₁ ih₂ =>
    intro k d
    simp only [elimTopUp, upDepth]
    exact max_le (ih₁ k d) (ih₂ k d)
  | star l r ih =>
    intro k d
    simp only [elimTopUp, upDepth]
    have := ih k (d + 1)
    omega
  | up r ih =>
    intro k d
    cases d with
    | zero => exact ih (k + 1) 0
    | succ d' =>
      simp only [elimTopUp, upDepth]
      have := ih k d'
      omega

/-- Downward tree nodes rooted at spine ancestor `spineAnc C hfull k` (parameter `k : ℕ`). -/
private inductive CollapseNode {I : Type*} (C : Concretization I L) (hfull : C.IsFull)
    (ls : List L) (k : ℕ) : I → Type _ where
  | first (l : L) (hl : l ∈ ls) (idx : Fin (C.star l (spineAnc C hfull k)).length) :
      CollapseNode C hfull ls k ((C.star l (spineAnc C hfull k))[idx])
  | step {i : I} (p : CollapseNode C hfull ls k i) (l : L) (hl : l ∈ ls)
      (idx : Fin (C.star l i).length) :
      CollapseNode C hfull ls k ((C.star l i)[idx])

private def CollapseNode.depth {I : Type*} {C : Concretization I L} {hfull : C.IsFull}
    {ls : List L} {k : ℕ} : {i : I} → CollapseNode C hfull ls k i → ℕ
  | _, .first _ _ _ => 1
  | _, .step p _ _ _ => p.depth + 1

private inductive CollapseWorld {I : Type*} (C : Concretization I L) (hfull : C.IsFull)
    (ls : List L) where
  | spine (m : ℕ)
  | down (k : ℕ) {i : I} (d : CollapseNode C hfull ls k i)

private def CollapseWorld.parentDirect {I : Type*} {C : Concretization I L} {hfull : C.IsFull}
    {ls : List L} : CollapseWorld C hfull ls → CollapseWorld C hfull ls
  | .spine m => .spine (m + 1)
  | .down _ (.first _ _ _) => .spine 0
  | .down k (.step p _ _ _) => .down k p

/-- Downward tree nodes rooted at `E.init` under tagged labels `tag k l` (parameter `k : ℕ`). -/
private inductive UncollapseNode {I : Type*} (E : Concretization I L) (ls : List L)
    (tag : ℕ → L → L) (k : ℕ) : I → Type _ where
  | first (l : L) (hl : l ∈ ls) (idx : Fin (E.star (tag k l) E.init).length) :
      UncollapseNode E ls tag k ((E.star (tag k l) E.init)[idx])
  | step {i : I} (p : UncollapseNode E ls tag k i) (l : L) (hl : l ∈ ls)
      (idx : Fin (E.star (tag k l) i).length) :
      UncollapseNode E ls tag k ((E.star (tag k l) i)[idx])

private def UncollapseNode.depth {I : Type*} {E : Concretization I L} {ls : List L}
    {tag : ℕ → L → L} {k : ℕ} : {i : I} → UncollapseNode E ls tag k i → ℕ
  | _, .first _ _ _ => 1
  | _, .step p _ _ _ => p.depth + 1

private inductive UncollapseWorld {I : Type*} (E : Concretization I L) (ls : List L)
    (tag : ℕ → L → L) where
  | spine (k : ℕ)
  | down (k : ℕ) {i : I} (d : UncollapseNode E ls tag k i)

private def UncollapseWorld.parentDirect {I : Type*} {E : Concretization I L} {ls : List L}
    {tag : ℕ → L → L} : UncollapseWorld E ls tag → UncollapseWorld E ls tag
  | .spine k => .spine (k + 1)
  | .down k (.first _ _ _) => .spine k
  | .down k (.step p _ _ _) => .down k p

/-- Every full sregex `s` over an infinite label set has an equivalent full sregex `s'` with
`s'.upDepth = 0`. -/
theorem FullSRegex.exists_upDepth_zero_equiv [Infinite L] (s : FullSRegex α L) :
    ∃ s' : FullSRegex α L, s'.upDepth = 0 ∧ s'.lang = s.lang := by
  classical
  let ls : List L := s.labelsList.dedup
  have hls_mem : ∀ l, l ∈ ls ↔ l ∈ s.labelsList := fun l => List.mem_dedup
  let emb : ℕ ↪ L := Infinite.natEmbedding L
  let l_spine : L := emb 0
  let tag : ℕ → L → L := fun k l => emb (Nat.pair k (ls.idxOf l) + 2)
  let decodeTag : L → Option (ℕ × { l : L // l ∈ ls }) := fun l' =>
    if h : ∃ n : ℕ, emb (n + 2) = l' then
      let p := Nat.unpair h.choose
      if hj : p.2 < ls.length then some (p.1, ⟨ls[p.2]'hj, List.getElem_mem hj⟩) else none
    else none
  have hdec_tag : ∀ (k : ℕ) (l : L) (hl : l ∈ ls), decodeTag (tag k l) = some (k, ⟨l, hl⟩) := by
    intro k l hl
    have hex : ∃ n : ℕ, emb (n + 2) = tag k l := ⟨Nat.pair k (ls.idxOf l), rfl⟩
    simp only [decodeTag, hex, ↓reduceDIte]
    have hch : hex.choose = Nat.pair k (ls.idxOf l) := by
      have h1 := emb.injective hex.choose_spec
      omega
    have hidx_lt : ls.idxOf l < ls.length := List.idxOf_lt_length_of_mem hl
    have hlt : (Nat.unpair hex.choose).2 < ls.length := by
      rw [hch, Nat.unpair_pair]; exact hidx_lt
    simp only [hlt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq]
    refine ⟨by rw [hch, Nat.unpair_pair], ?_⟩
    have h2 : (Nat.unpair hex.choose).2 = ls.idxOf l := by rw [hch, Nat.unpair_pair]
    simp only [h2]
    exact List.getElem_idxOf hidx_lt
  let s' := s.elimTopUp tag 0 0
  have hup0 : s'.upDepth = 0 := Nat.eq_zero_of_le_zero (s.upDepth_elimTopUp_le tag 0 0)
  refine ⟨s', hup0, ?_⟩
  ext word
  rw [FullSRegex.mem_lang_iff, FullSRegex.mem_lang_iff]
  constructor
  · -- Backward direction: `s'.lang ⊆ s.lang`
    rintro ⟨I, E, hfullE, hinjE, hE⟩
    obtain ⟨l_spU, hl_spU⟩ := exists_fresh_label_star ls
    let U : Concretization (UncollapseWorld E ls tag) L :=
      { init := .spine 0
        alt := fun l w =>
          match w with
          | .spine k => E.alt (tag k l) E.init
          | .down k (i := i) _ => E.alt (tag k l) i
        star := fun l w =>
          match w with
          | .spine 0 =>
              if hl : l ∈ ls then
                (List.finRange (E.star (tag 0 l) E.init).length).map fun idx =>
                  .down 0 (.first l hl idx)
              else []
          | .spine (k + 1) =>
              if l = l_spU then [.spine k]
              else if hl : l ∈ ls then
                (List.finRange (E.star (tag (k + 1) l) E.init).length).map fun idx =>
                  .down (k + 1) (.first l hl idx)
              else []
          | .down k (i := i) d =>
              if hl : l ∈ ls then
                (List.finRange (E.star (tag k l) i).length).map fun idx =>
                  .down k (.step d l hl idx)
              else [] }
    have hedge_par : ∀ {x y}, U.Edge x y → x = y.parentDirect := by
      intro x y h
      rw [Concretization.edge_iff] at h
      rcases h with ⟨l, hl⟩
      cases x with
      | spine k =>
        cases k with
        | zero =>
          simp only [U] at hl
          split_ifs at hl
          · rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; rfl
          · cases hl
        | succ k =>
          simp only [U] at hl
          split_ifs at hl
          · simp only [List.mem_singleton] at hl; subst hl; rfl
          · rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; rfl
          · cases hl
      | down k d =>
        simp only [U] at hl
        split_ifs at hl
        · rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; rfl
        · cases hl
    have hpar_edge : ∀ y, U.Edge y.parentDirect y := by
      intro y
      rw [Concretization.edge_iff]
      cases y with
      | spine k => exact ⟨l_spU, by simp [U, UncollapseWorld.parentDirect]⟩
      | down k d =>
        cases d with
        | first l hl idx =>
          have hne : l ≠ l_spU := fun h => hl_spU (h ▸ hl)
          cases k with
          | zero =>
            refine ⟨l, ?_⟩
            simp only [U, UncollapseWorld.parentDirect, hl, ↓reduceDIte, List.mem_map]
            exact ⟨idx, List.mem_finRange _, rfl⟩
          | succ k =>
            refine ⟨l, ?_⟩
            simp only [U, UncollapseWorld.parentDirect, hne, ↓reduceIte, hl, ↓reduceDIte,
              List.mem_map]
            exact ⟨idx, List.mem_finRange _, rfl⟩
        | step p l hl idx =>
          refine ⟨l, ?_⟩
          simp only [U, UncollapseWorld.parentDirect, hl, ↓reduceDIte, List.mem_map]
          exact ⟨idx, List.mem_finRange _, rfl⟩
    have hfullU : U.IsFull :=
      (Concretization.isFull_iff U).mpr fun y => ⟨y.parentDirect, hpar_edge y⟩
    have hinjU : U.IsInjective := (Concretization.isInjective_iff U).mpr
      fun _ _ _ h₁ h₂ => (hedge_par h₁).trans (hedge_par h₂).symm
    have hparU : ∀ y, U.parent hfullU y = y.parentDirect :=
      fun y => U.parent_eq_of_edge hfullU hinjU (hpar_edge y)
    let evalW : UncollapseWorld E ls tag → I
      | .spine _ => E.init
      | .down _ (i := i) _ => i
    let AtKD (k d : ℕ) : UncollapseWorld E ls tag → Prop
      | .spine k' => d = 0 ∧ k' = k
      | .down k' node => node.depth = d ∧ k' = k
    have hev : ∀ (t : FullSRegex α L), (∀ l ∈ t.labelsList, l ∈ ls) →
        ∀ (k d : ℕ) (w : UncollapseWorld E ls tag), AtKD k d w →
          U.evalFull hfullU t w = E.evalFull hfullE (t.elimTopUp tag k d) (evalW w) := by
      intro t
      induction t with
      | empty => intro _ _ _ _ _; simp [FullSRegex.elimTopUp]
      | epsilon => intro _ _ _ _ _; simp [FullSRegex.elimTopUp]
      | char _ => intro _ _ _ _ _; simp [FullSRegex.elimTopUp]
      | concat r₁ r₂ ih₁ ih₂ =>
        intro hsub k d w hw
        have h1 := ih₁ (fun l hl => hsub l (by simp [hl])) k d w hw
        have h2 := ih₂ (fun l hl => hsub l (by simp [hl])) k d w hw
        simp only [FullSRegex.elimTopUp]
        cases hL : U.evalFull hfullU (r₁.concat r₂) w with
        | some u =>
          obtain ⟨u₁, u₂, hu₁, hu₂, rfl⟩ :=
            (Concretization.evalFull_concat_eq_some U hfullU r₁ r₂ w u).mp hL
          rw [h1] at hu₁; rw [h2] at hu₂
          exact ((Concretization.evalFull_concat_eq_some E hfullE _ _ (evalW w) _).mpr
            ⟨u₁, u₂, hu₁, hu₂, rfl⟩).symm
        | none =>
          cases hR : E.evalFull hfullE _ (evalW w) with
          | none => rfl
          | some u =>
            obtain ⟨u₁, u₂, hu₁, hu₂, rfl⟩ :=
              (Concretization.evalFull_concat_eq_some E hfullE _ _ (evalW w) u).mp hR
            rw [← h1] at hu₁; rw [← h2] at hu₂
            have := (Concretization.evalFull_concat_eq_some U hfullU r₁ r₂ w _).mpr
              ⟨u₁, u₂, hu₁, hu₂, rfl⟩
            rw [hL] at this; cases this
      | alt l r₁ r₂ ih₁ ih₂ =>
        intro hsub k d w hw
        simp only [FullSRegex.elimTopUp]
        rw [Concretization.evalFull_alt_eq, Concretization.evalFull_alt_eq]
        have halt : U.alt l w = E.alt (tag k l) (evalW w) := by
          cases w with
          | spine k' => rcases hw with ⟨_, rfl⟩; rfl
          | down k' node => rcases hw with ⟨_, rfl⟩; rfl
        rw [halt]
        cases E.alt (tag k l) (evalW w)
        · exact ih₁ (fun l' hl' => hsub l' (by simp [hl'])) k d w hw
        · exact ih₂ (fun l' hl' => hsub l' (by simp [hl'])) k d w hw
      | star l r ih =>
        intro hsub k d w hw
        have hl : l ∈ ls := hsub l (by simp)
        have hne : l ≠ l_spU := fun h => hl_spU (h ▸ hl)
        simp only [FullSRegex.elimTopUp]
        have hstar_map : (U.star l w).map evalW = E.star (tag k l) (evalW w) := by
          cases w with
          | spine k' =>
            rcases hw with ⟨_, rfl⟩
            cases k' with
            | zero =>
              simp only [U, hl, ↓reduceDIte, List.map_map, Function.comp_def, evalW]
              exact List.map_getElem_finRange _
            | succ k' =>
              simp only [U, hne, ↓reduceIte, hl, ↓reduceDIte, List.map_map, Function.comp_def,
                evalW]
              exact List.map_getElem_finRange _
          | down k' node =>
            rcases hw with ⟨_, rfl⟩
            simp only [U, hl, ↓reduceDIte, List.map_map, Function.comp_def, evalW]
            exact List.map_getElem_finRange _
        have hchild_at : ∀ z ∈ U.star l w, AtKD k (d + 1) z := by
          intro z hz
          cases w with
          | spine k' =>
            rcases hw with ⟨rfl, rfl⟩
            cases k' with
            | zero =>
              simp only [U, hl, ↓reduceDIte, List.mem_map] at hz
              rcases hz with ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩
            | succ k' =>
              simp only [U, hne, ↓reduceIte, hl, ↓reduceDIte, List.mem_map] at hz
              rcases hz with ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩
          | down k' node =>
            rcases hw with ⟨rfl, rfl⟩
            simp only [U, hl, ↓reduceDIte, List.mem_map] at hz
            rcases hz with ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩
        have hmap : (U.star l w).mapM (U.evalFull hfullU r) =
            (E.star (tag k l) (evalW w)).mapM (E.evalFull hfullE (r.elimTopUp tag k (d + 1))) := by
          rw [← hstar_map]
          have hmem : ∀ z ∈ U.star l w,
              U.evalFull hfullU r z = E.evalFull hfullE (r.elimTopUp tag k (d + 1)) (evalW z) :=
            fun z hz => ih (fun l' hl' => hsub l' (by simp [hl']))
              k (d + 1) z (hchild_at z hz)
          generalize U.star l w = zs at hmem ⊢
          induction zs with
          | nil => rfl
          | cons z zs ihzs =>
            rw [List.map_cons, List.mapM_cons, List.mapM_cons, hmem z (List.mem_cons_self ..),
              ihzs (fun u hu => hmem u (List.mem_cons_of_mem _ hu))]
        cases hL : U.evalFull hfullU (.star l r) w with
        | some u =>
          obtain ⟨ws, hws, rfl⟩ := (Concretization.evalFull_star_eq_some U hfullU l r w u).mp hL
          rw [hmap] at hws
          exact ((Concretization.evalFull_star_eq_some E hfullE _ _ (evalW w) _).mpr
            ⟨ws, hws, rfl⟩).symm
        | none =>
          cases hR : E.evalFull hfullE _ (evalW w) with
          | none => rfl
          | some u =>
            obtain ⟨ws, hws, rfl⟩ :=
              (Concretization.evalFull_star_eq_some E hfullE _ _ (evalW w) u).mp hR
            rw [← hmap] at hws
            have := (Concretization.evalFull_star_eq_some U hfullU l r w _).mpr ⟨ws, hws, rfl⟩
            rw [hL] at this; cases this
      | up r ih =>
        intro hsub k d w hw
        cases d with
        | zero =>
          cases w with
          | spine k' =>
            rcases hw with ⟨_, rfl⟩
            simp only [FullSRegex.elimTopUp, Concretization.evalFull_up, hparU,
              UncollapseWorld.parentDirect]
            exact ih hsub (k' + 1) 0 (.spine (k' + 1)) ⟨rfl, rfl⟩
          | down k' node =>
            rcases hw with ⟨hdep, _⟩
            cases node <;> simp [UncollapseNode.depth] at hdep
        | succ d' =>
          cases w with
          | spine k' => rcases hw with ⟨h0, _⟩; omega
          | down k' node =>
            rcases hw with ⟨hdep, rfl⟩
            simp only [FullSRegex.elimTopUp, Concretization.evalFull_up, hparU]
            cases node with
            | first l hl idx =>
              simp only [UncollapseNode.depth] at hdep
              have hd'0 : d' = 0 := by omega
              subst hd'0
              have hparE : E.parent hfullE ((E.star (tag k' l) E.init)[idx]) = E.init :=
                E.parent_eq_of_edge hfullE hinjE
                  ((E.edge_iff _ _).mpr ⟨tag k' l, List.getElem_mem idx.isLt⟩)
              simp only [UncollapseWorld.parentDirect, evalW, hparE]
              exact ih hsub k' 0 (.spine k') ⟨rfl, rfl⟩
            | step p l hl idx =>
              simp only [UncollapseNode.depth] at hdep
              have hparE : E.parent hfullE ((E.star (tag k' l) _)[idx]) = _ :=
                E.parent_eq_of_edge hfullE hinjE
                  ((E.edge_iff _ _).mpr ⟨tag k' l, List.getElem_mem idx.isLt⟩)
              simp only [UncollapseWorld.parentDirect, evalW, hparE]
              exact ih hsub k' d' (.down k' p) ⟨by omega, rfl⟩
    have hUeval : U.evalFull hfullU s U.init = some word :=
      (hev s (fun l hl => (hls_mem l).mpr hl) 0 0 (.spine 0) ⟨rfl, rfl⟩).trans hE
    exact (s.mem_lang_iff word).mp (evalFull_mem_lang U hfullU hinjU s hUeval)
  · -- Forward direction: `s.lang ⊆ s'.lang`
    rintro ⟨I, C, hfullC, hinjC, hC⟩
    let E : Concretization (CollapseWorld C hfullC ls) L :=
      { init := .spine 0
        alt := fun l' w =>
          match decodeTag l' with
          | none => .left
          | some (k, ⟨l, _⟩) =>
              match w with
              | .spine _ => C.alt l (spineAnc C hfullC k)
              | .down _ (i := i) _ => C.alt l i
        star := fun l' w =>
          match w with
          | .spine 0 =>
              match decodeTag l' with
              | none => []
              | some (k, ⟨l, hl⟩) =>
                  (List.finRange (C.star l (spineAnc C hfullC k)).length).map fun idx =>
                    .down k (.first l hl idx)
          | .spine (m + 1) =>
              if l' = l_spine then [.spine m] else []
          | .down k₀ (i := i) d =>
              match decodeTag l' with
              | none => []
              | some (k, ⟨l, hl⟩) =>
                  if k = k₀ then
                    (List.finRange (C.star l i).length).map fun idx => .down k₀ (.step d l hl idx)
                  else [] }
    have hedge_par : ∀ {x y}, E.Edge x y → x = y.parentDirect := by
      intro x y h
      rw [Concretization.edge_iff] at h
      rcases h with ⟨l', hl'⟩
      cases x with
      | spine m =>
        cases m with
        | zero =>
          simp only [E] at hl'
          cases hd : decodeTag l' with
          | none => simp [hd] at hl'
          | some p =>
            rcases p with ⟨k, ⟨l, hl⟩⟩
            simp only [hd, List.mem_map] at hl'
            rcases hl' with ⟨_, _, rfl⟩; rfl
        | succ m =>
          simp only [E] at hl'
          split_ifs at hl'
          · simp only [List.mem_singleton] at hl'; subst hl'; rfl
          · cases hl'
      | down k₀ d =>
        simp only [E] at hl'
        cases hd : decodeTag l' with
        | none => simp [hd] at hl'
        | some p =>
          rcases p with ⟨k, ⟨l, hl⟩⟩
          simp only [hd] at hl'
          split_ifs at hl'
          · rcases List.mem_map.mp hl' with ⟨_, _, rfl⟩; rfl
          · cases hl'
    have hpar_edge : ∀ y, E.Edge y.parentDirect y := by
      intro y
      rw [Concretization.edge_iff]
      cases y with
      | spine m => exact ⟨l_spine, by simp [E, CollapseWorld.parentDirect]⟩
      | down k d =>
        cases d with
        | first l hl idx =>
          refine ⟨tag k l, ?_⟩
          simp only [E, CollapseWorld.parentDirect, hdec_tag k l hl, List.mem_map]
          exact ⟨idx, List.mem_finRange _, rfl⟩
        | step p l hl idx =>
          refine ⟨tag k l, ?_⟩
          simp only [E, CollapseWorld.parentDirect, hdec_tag k l hl, ↓reduceIte, List.mem_map]
          exact ⟨idx, List.mem_finRange _, rfl⟩
    have hfullE : E.IsFull :=
      (Concretization.isFull_iff E).mpr fun y => ⟨y.parentDirect, hpar_edge y⟩
    have hinjE : E.IsInjective := (Concretization.isInjective_iff E).mpr
      fun _ _ _ h₁ h₂ => (hedge_par h₁).trans (hedge_par h₂).symm
    have hparE : ∀ y, E.parent hfullE y = y.parentDirect :=
      fun y => E.parent_eq_of_edge hfullE hinjE (hpar_edge y)
    let evalC (k : ℕ) : CollapseWorld C hfullC ls → I
      | .spine _ => spineAnc C hfullC k
      | .down _ (i := i) _ => i
    let AtKD (k d : ℕ) : CollapseWorld C hfullC ls → Prop
      | .spine m => d = 0 ∧ m = 0
      | .down k' node => node.depth = d ∧ k' = k
    have hev : ∀ (t : FullSRegex α L), (∀ l ∈ t.labelsList, l ∈ ls) →
        ∀ (k d : ℕ) (w : CollapseWorld C hfullC ls), AtKD k d w →
          E.evalFull hfullE (t.elimTopUp tag k d) w = C.evalFull hfullC t (evalC k w) := by
      intro t
      induction t with
      | empty => intro _ _ _ _ _; simp [FullSRegex.elimTopUp]
      | epsilon => intro _ _ _ _ _; simp [FullSRegex.elimTopUp]
      | char _ => intro _ _ _ _ _; simp [FullSRegex.elimTopUp]
      | concat r₁ r₂ ih₁ ih₂ =>
        intro hsub k d w hw
        have h1 := ih₁ (fun l hl => hsub l (by simp [hl])) k d w hw
        have h2 := ih₂ (fun l hl => hsub l (by simp [hl])) k d w hw
        simp only [FullSRegex.elimTopUp]
        cases hL : E.evalFull hfullE _ w with
        | some u =>
          obtain ⟨u₁, u₂, hu₁, hu₂, rfl⟩ :=
            (Concretization.evalFull_concat_eq_some E hfullE _ _ w u).mp hL
          rw [h1] at hu₁; rw [h2] at hu₂
          exact ((Concretization.evalFull_concat_eq_some C hfullC r₁ r₂ (evalC k w) _).mpr
            ⟨u₁, u₂, hu₁, hu₂, rfl⟩).symm
        | none =>
          cases hR : C.evalFull hfullC (r₁.concat r₂) (evalC k w) with
          | none => rfl
          | some u =>
            obtain ⟨u₁, u₂, hu₁, hu₂, rfl⟩ :=
              (Concretization.evalFull_concat_eq_some C hfullC r₁ r₂ (evalC k w) u).mp hR
            rw [← h1] at hu₁; rw [← h2] at hu₂
            have := (Concretization.evalFull_concat_eq_some E hfullE _ _ w _).mpr
              ⟨u₁, u₂, hu₁, hu₂, rfl⟩
            rw [hL] at this; cases this
      | alt l r₁ r₂ ih₁ ih₂ =>
        intro hsub k d w hw
        have hl : l ∈ ls := hsub l (by simp)
        simp only [FullSRegex.elimTopUp]
        rw [Concretization.evalFull_alt_eq, Concretization.evalFull_alt_eq]
        have halt : E.alt (tag k l) w = C.alt l (evalC k w) := by
          cases w with
          | spine m => simp [E, hdec_tag k l hl, evalC]
          | down k' node => simp [E, hdec_tag k l hl, evalC]
        rw [halt]
        cases C.alt l (evalC k w)
        · exact ih₁ (fun l' hl' => hsub l' (by simp [hl'])) k d w hw
        · exact ih₂ (fun l' hl' => hsub l' (by simp [hl'])) k d w hw
      | star l r ih =>
        intro hsub k d w hw
        have hl : l ∈ ls := hsub l (by simp)
        simp only [FullSRegex.elimTopUp]
        have hstar_map : (E.star (tag k l) w).map (evalC k) = C.star l (evalC k w) := by
          cases w with
          | spine m =>
            rcases hw with ⟨_, rfl⟩
            simp only [E, hdec_tag k l hl, List.map_map, Function.comp_def, evalC]
            exact List.map_getElem_finRange _
          | down k' node =>
            rcases hw with ⟨_, rfl⟩
            simp only [E, hdec_tag k' l hl, ↓reduceIte, List.map_map, Function.comp_def, evalC]
            exact List.map_getElem_finRange _
        have hchild_at : ∀ z ∈ E.star (tag k l) w, AtKD k (d + 1) z := by
          intro z hz
          cases w with
          | spine m =>
            rcases hw with ⟨rfl, rfl⟩
            simp only [E, hdec_tag k l hl, List.mem_map] at hz
            rcases hz with ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩
          | down k' node =>
            rcases hw with ⟨rfl, rfl⟩
            simp only [E, hdec_tag k' l hl, ↓reduceIte, List.mem_map] at hz
            rcases hz with ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩
        have hmap : (E.star (tag k l) w).mapM (E.evalFull hfullE (r.elimTopUp tag k (d + 1))) =
            (C.star l (evalC k w)).mapM (C.evalFull hfullC r) := by
          rw [← hstar_map]
          have hmem : ∀ z ∈ E.star (tag k l) w,
              E.evalFull hfullE (r.elimTopUp tag k (d + 1)) z = C.evalFull hfullC r (evalC k z) :=
            fun z hz => ih (fun l' hl' => hsub l' (by simp [hl']))
              k (d + 1) z (hchild_at z hz)
          generalize E.star (tag k l) w = zs at hmem ⊢
          induction zs with
          | nil => rfl
          | cons z zs ihzs =>
            rw [List.map_cons, List.mapM_cons, List.mapM_cons, hmem z (List.mem_cons_self ..),
              ihzs (fun u hu => hmem u (List.mem_cons_of_mem _ hu))]
        cases hL : E.evalFull hfullE _ w with
        | some u =>
          obtain ⟨ws, hws, rfl⟩ := (Concretization.evalFull_star_eq_some E hfullE _ _ w u).mp hL
          rw [hmap] at hws
          exact ((Concretization.evalFull_star_eq_some C hfullC l r (evalC k w) _).mpr
            ⟨ws, hws, rfl⟩).symm
        | none =>
          cases hR : C.evalFull hfullC (.star l r) (evalC k w) with
          | none => rfl
          | some u =>
            obtain ⟨ws, hws, rfl⟩ :=
              (Concretization.evalFull_star_eq_some C hfullC l r (evalC k w) u).mp hR
            rw [← hmap] at hws
            have := (Concretization.evalFull_star_eq_some E hfullE _ _ w _).mpr ⟨ws, hws, rfl⟩
            rw [hL] at this; cases this
      | up r ih =>
        intro hsub k d w hw
        cases d with
        | zero =>
          cases w with
          | spine m =>
            rcases hw with ⟨_, rfl⟩
            simp only [FullSRegex.elimTopUp, Concretization.evalFull_up, evalC]
            rw [← spineAnc_succ C hfullC k]
            exact ih hsub (k + 1) 0 (.spine 0) ⟨rfl, rfl⟩
          | down k' node =>
            rcases hw with ⟨hdep, _⟩
            cases node <;> simp [CollapseNode.depth] at hdep
        | succ d' =>
          cases w with
          | spine m => rcases hw with ⟨h0, _⟩; omega
          | down k' node =>
            rcases hw with ⟨hdep, rfl⟩
            simp only [FullSRegex.elimTopUp, Concretization.evalFull_up, hparE]
            cases node with
            | first l hl idx =>
              simp only [CollapseNode.depth] at hdep
              have hd'0 : d' = 0 := by omega
              subst hd'0
              have hparC : C.parent hfullC ((C.star l (spineAnc C hfullC k'))[idx]) =
                  spineAnc C hfullC k' :=
                C.parent_eq_of_edge hfullC hinjC
                  ((C.edge_iff _ _).mpr ⟨l, List.getElem_mem idx.isLt⟩)
              simp only [CollapseWorld.parentDirect, evalC, hparC]
              exact ih hsub k' 0 (.spine 0) ⟨rfl, rfl⟩
            | step p l hl idx =>
              simp only [CollapseNode.depth] at hdep
              have hparC : C.parent hfullC ((C.star l _)[idx]) = _ :=
                C.parent_eq_of_edge hfullC hinjC
                  ((C.edge_iff _ _).mpr ⟨l, List.getElem_mem idx.isLt⟩)
              simp only [CollapseWorld.parentDirect, evalC, hparC]
              exact ih hsub k' d' (.down k' p) ⟨by omega, rfl⟩
    have hEeval : E.evalFull hfullE s' E.init = some word :=
      (hev s (fun l hl => (hls_mem l).mpr hl) 0 0 (.spine 0) ⟨rfl, rfl⟩).trans hC
    exact (s'.mem_lang_iff word).mp (evalFull_mem_lang E hfullE hinjE s' hEeval)

/-- Downward-only rooted tree nodes for `upDepth = 0` star gluing. -/
private inductive RootedDownNode {I : Type*} (C : Concretization I L) (ls : List L) :
    I → Type _ where
  | first (l : L) (hl : l ∈ ls) (idx : Fin (C.star l C.init).length) :
      RootedDownNode C ls ((C.star l C.init)[idx])
  | step {i : I} (p : RootedDownNode C ls i) (l : L) (hl : l ∈ ls)
      (idx : Fin (C.star l i).length) :
      RootedDownNode C ls ((C.star l i)[idx])

private def RootedDownNode.depth {I : Type*} {C : Concretization I L} {ls : List L} :
    {i : I} → RootedDownNode C ls i → ℕ
  | _, .first _ _ _ => 1
  | _, .step p _ _ _ => p.depth + 1

/-- World type gluing `n` independent `upDepth = 0` trees under a single root `.spine 0` via a
fresh star label `l₀`. -/
private inductive StarBundleWorld {n : ℕ} {Is : Fin n → Type}
    (Cs : ∀ r : Fin n, Concretization (Is r) L) (ls : List L) where
  | spine (m : ℕ)
  | childRoot (r : Fin n)
  | childDown (r : Fin n) (i : Is r) (d : RootedDownNode (Cs r) ls i)

private def StarBundleWorld.parentDirect {n : ℕ} {Is : Fin n → Type}
    {Cs : ∀ r : Fin n, Concretization (Is r) L} {ls : List L} :
    StarBundleWorld Cs ls → StarBundleWorld Cs ls
  | .spine m => .spine (m + 1)
  | .childRoot _ => .spine 0
  | .childDown r _ (.first _ _ _) => .childRoot r
  | .childDown r _ (.step (i := i₀) p _ _ _) => .childDown r i₀ p

/-- For any full sregex `t` with `t.upDepth = 0` and any label `l₀ : L`,
`(FullSRegex.star l₀ t).lang = KStar.kstar t.lang`. -/
theorem FullSRegex.lang_star_of_upDepth_zero [Infinite L] (l₀ : L) (t : FullSRegex α L)
    (hup : t.upDepth = 0) :
    (FullSRegex.star l₀ t).lang = KStar.kstar t.lang := by
  classical
  ext word
  rw [FullSRegex.mem_lang_iff, Language.mem_kstar]
  constructor
  · rintro ⟨I, C, hfull, hinj, hC⟩
    obtain ⟨ws, hmap, rfl⟩ := (Concretization.evalFull_star_eq_some C hfull l₀ t C.init word).mp hC
    refine ⟨ws, rfl, fun u hu => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
    have ⟨hlen, hget⟩ := (Concretization.list_mapM_option_eq_some _ _ _).mp hmap
    have hj := hget idx (by omega)
    let j₀ : I := (C.star l₀ C.init)[idx]'(by omega)
    let Cj : Concretization I L := C.withInit j₀
    have hfullj : Cj.IsFull := C.isFull_withInit hfull j₀
    have hinjj : Cj.IsInjective := C.isInjective_withInit hinj j₀
    have hevalj : Cj.evalFull hfullj t Cj.init = some (ws[idx]'hidx) := by
      have heq : Cj.evalFull hfullj t Cj.init = C.evalFull hfull t Cj.init := by
        apply Concretization.evalFull_hom Cj hfullj C hfull id t
        · intro _ _ _; rfl
        · intro _ _ _; simp [Cj]
        · intro x
          have he : C.Edge (Cj.parent hfullj x) x := by
            have := Cj.edge_parent hfullj x
            rwa [C.edge_withInit j₀] at this
          exact (C.parent_eq_of_edge hfull hinj he).symm
      exact heq.trans hj
    exact (t.mem_lang_iff _).mpr ⟨I, Cj, hfullj, hinjj, hevalj⟩
  · rintro ⟨ws, rfl, hws⟩
    obtain ⟨l_sp, hl_sp⟩ := exists_fresh_label_star (l₀ :: t.labelsList)
    have hex : ∀ r : Fin ws.length,
        ∃ (I : Type) (C : Concretization I L) (hfull : C.IsFull),
          C.IsInjective ∧ C.evalFull hfull t C.init = some (ws[r.val]'r.isLt) :=
      fun r => (t.mem_lang_iff _).mp (hws _ (List.getElem_mem r.isLt))
    let Is : Fin ws.length → Type := fun r => (hex r).choose
    let Cs : ∀ r, Concretization (Is r) L := fun r => (hex r).choose_spec.choose
    have hfulls : ∀ r, (Cs r).IsFull := fun r => (hex r).choose_spec.choose_spec.choose
    have hinjs : ∀ r, (Cs r).IsInjective :=
      fun r => (hex r).choose_spec.choose_spec.choose_spec.1
    have hevals : ∀ r, (Cs r).evalFull (hfulls r) t (Cs r).init = some (ws[r.val]'r.isLt) :=
      fun r => (hex r).choose_spec.choose_spec.choose_spec.2
    let ls := t.labelsList
    let B : Concretization (StarBundleWorld Cs ls) L :=
      { init := .spine 0
        alt := fun l w =>
          match w with
          | .spine _ => .left
          | .childRoot r => (Cs r).alt l (Cs r).init
          | .childDown r i _ => (Cs r).alt l i
        star := fun l w =>
          match w with
          | .spine 0 =>
              if l = l₀ then (List.finRange ws.length).map StarBundleWorld.childRoot else []
          | .spine (m + 1) =>
              if l = l_sp then [.spine m] else []
          | .childRoot r =>
              if hl : l ∈ ls then
                (List.finRange ((Cs r).star l (Cs r).init).length).map fun idx =>
                  .childDown r _ (.first l hl idx)
              else []
          | .childDown r i d =>
              if hl : l ∈ ls then
                (List.finRange ((Cs r).star l i).length).map fun idx =>
                  .childDown r _ (.step d l hl idx)
              else [] }
    have hedge_par : ∀ {x y}, B.Edge x y → x = y.parentDirect := by
      intro x y h
      rw [Concretization.edge_iff] at h
      rcases h with ⟨l, hl⟩
      cases x with
      | spine m =>
        cases m with
        | zero =>
          simp only [B] at hl
          split_ifs at hl
          · rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; rfl
          · cases hl
        | succ m =>
          simp only [B] at hl
          split_ifs at hl
          · simp only [List.mem_singleton] at hl; subst hl; rfl
          · cases hl
      | childRoot r =>
        simp only [B] at hl
        split_ifs at hl
        · rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; rfl
        · cases hl
      | childDown r i d =>
        simp only [B] at hl
        split_ifs at hl
        · rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; rfl
        · cases hl
    have hpar_edge : ∀ y, B.Edge y.parentDirect y := by
      intro y
      rw [Concretization.edge_iff]
      cases y with
      | spine m => exact ⟨l_sp, by simp [B, StarBundleWorld.parentDirect]⟩
      | childRoot r =>
        refine ⟨l₀, ?_⟩
        simp only [B, StarBundleWorld.parentDirect, ↓reduceIte, List.mem_map]
        exact ⟨r, List.mem_finRange _, rfl⟩
      | childDown r i d =>
        cases d with
        | first l hl idx =>
          refine ⟨l, ?_⟩
          simp only [B, StarBundleWorld.parentDirect, hl, ↓reduceDIte, List.mem_map]
          exact ⟨idx, List.mem_finRange _, rfl⟩
        | step p l hl idx =>
          refine ⟨l, ?_⟩
          simp only [B, StarBundleWorld.parentDirect, hl, ↓reduceDIte, List.mem_map]
          exact ⟨idx, List.mem_finRange _, rfl⟩
    have hfullB : B.IsFull :=
      (Concretization.isFull_iff B).mpr fun y => ⟨y.parentDirect, hpar_edge y⟩
    have hinjB : B.IsInjective := (Concretization.isInjective_iff B).mpr
      fun _ _ _ h₁ h₂ => (hedge_par h₁).trans (hedge_par h₂).symm
    have hparB : ∀ y, B.parent hfullB y = y.parentDirect :=
      fun y => B.parent_eq_of_edge hfullB hinjB (hpar_edge y)
    have hchild_eval : ∀ (r : Fin ws.length) (s₀ : FullSRegex α L),
        (∀ l ∈ s₀.labelsList, l ∈ ls) →
        ∀ (w : StarBundleWorld Cs ls) (i : Is r) (d : ℕ),
          s₀.upDepth ≤ d →
          ((d = 0 ∧ w = .childRoot r ∧ i = (Cs r).init) ∨
            (∃ (node : RootedDownNode (Cs r) ls i), node.depth = d ∧ w = .childDown r i node)) →
          B.evalFull hfullB s₀ w = (Cs r).evalFull (hfulls r) s₀ i := by
      intro r s₀
      induction s₀ with
      | empty => intro _ _ _ _ _ _; simp
      | epsilon => intro _ _ _ _ _ _; simp
      | char _ => intro _ _ _ _ _ _; simp
      | concat r₁ r₂ ih₁ ih₂ =>
        intro hsub w i d hup' hw
        simp only [FullSRegex.upDepth_concat, max_le_iff] at hup'
        have h1 := ih₁ (fun l hl => hsub l (by simp [hl])) w i d hup'.1 hw
        have h2 := ih₂ (fun l hl => hsub l (by simp [hl])) w i d hup'.2 hw
        cases hL : B.evalFull hfullB (r₁.concat r₂) w with
        | some u =>
          obtain ⟨u₁, u₂, hu₁, hu₂, rfl⟩ :=
            (Concretization.evalFull_concat_eq_some B hfullB r₁ r₂ w u).mp hL
          rw [h1] at hu₁; rw [h2] at hu₂
          exact ((Concretization.evalFull_concat_eq_some (Cs r) (hfulls r) r₁ r₂ i _).mpr
            ⟨u₁, u₂, hu₁, hu₂, rfl⟩).symm
        | none =>
          cases hR : (Cs r).evalFull (hfulls r) (r₁.concat r₂) i with
          | none => rfl
          | some u =>
            obtain ⟨u₁, u₂, hu₁, hu₂, rfl⟩ :=
              (Concretization.evalFull_concat_eq_some (Cs r) (hfulls r) r₁ r₂ i u).mp hR
            rw [← h1] at hu₁; rw [← h2] at hu₂
            have := (Concretization.evalFull_concat_eq_some B hfullB r₁ r₂ w _).mpr
              ⟨u₁, u₂, hu₁, hu₂, rfl⟩
            rw [hL] at this; cases this
      | alt l r₁ r₂ ih₁ ih₂ =>
        intro hsub w i d hup' hw
        simp only [FullSRegex.upDepth_alt, max_le_iff] at hup'
        rw [Concretization.evalFull_alt_eq, Concretization.evalFull_alt_eq]
        have halt : B.alt l w = (Cs r).alt l i := by
          rcases hw with ⟨_, rfl, rfl⟩ | ⟨node, _, rfl⟩ <;> rfl
        rw [halt]
        cases (Cs r).alt l i
        · exact ih₁ (fun l' hl' => hsub l' (by simp [hl'])) w i d hup'.1 hw
        · exact ih₂ (fun l' hl' => hsub l' (by simp [hl'])) w i d hup'.2 hw
      | star l r₁ ih =>
        intro hsub w i d hup' hw
        have hl : l ∈ ls := hsub l (by simp)
        simp only [FullSRegex.upDepth_star] at hup'
        have hup1 : r₁.upDepth ≤ d + 1 := by omega
        have hmap : (B.star l w).mapM (B.evalFull hfullB r₁) =
            ((Cs r).star l i).mapM ((Cs r).evalFull (hfulls r) r₁) := by
          rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨node, rfl, rfl⟩
          · simp only [B, hl, ↓reduceDIte]
            have hgo : ∀ idxs : List (Fin ((Cs r).star l (Cs r).init).length),
                (idxs.map fun idx => (StarBundleWorld.childDown r _ (.first l hl idx) :
                  StarBundleWorld Cs ls)).mapM (B.evalFull hfullB r₁) =
                (idxs.map fun idx => ((Cs r).star l (Cs r).init)[idx]).mapM
                  ((Cs r).evalFull (hfulls r) r₁) := by
              intro idxs
              induction idxs with
              | nil => rfl
              | cons idx idxs ihidxs =>
                rw [List.map_cons, List.map_cons, List.mapM_cons, List.mapM_cons]
                rw [ih (fun l' hl' => hsub l' (by simp [hl']))
                  _ _ 1 hup1 (Or.inr ⟨.first l hl idx, rfl, rfl⟩), ihidxs]
            rw [hgo (List.finRange _)]
            congr 1
            exact List.map_getElem_finRange _
          · simp only [B, hl, ↓reduceDIte]
            have hgo : ∀ idxs : List (Fin ((Cs r).star l i).length),
                (idxs.map fun idx => (StarBundleWorld.childDown r _ (.step node l hl idx) :
                  StarBundleWorld Cs ls)).mapM (B.evalFull hfullB r₁) =
                (idxs.map fun idx => ((Cs r).star l i)[idx]).mapM
                  ((Cs r).evalFull (hfulls r) r₁) := by
              intro idxs
              induction idxs with
              | nil => rfl
              | cons idx idxs ihidxs =>
                rw [List.map_cons, List.map_cons, List.mapM_cons, List.mapM_cons]
                rw [ih (fun l' hl' => hsub l' (by simp [hl']))
                  _ _ (node.depth + 1) hup1 (Or.inr ⟨.step node l hl idx, rfl, rfl⟩), ihidxs]
            rw [hgo (List.finRange _)]
            congr 1
            exact List.map_getElem_finRange _
        cases hL : B.evalFull hfullB (.star l r₁) w with
        | some u =>
          obtain ⟨ws', hws', rfl⟩ := (Concretization.evalFull_star_eq_some B hfullB l r₁ w u).mp hL
          rw [hmap] at hws'
          exact ((Concretization.evalFull_star_eq_some (Cs r) (hfulls r) l r₁ i _).mpr
            ⟨ws', hws', rfl⟩).symm
        | none =>
          cases hR : (Cs r).evalFull (hfulls r) (.star l r₁) i with
          | none => rfl
          | some u =>
            obtain ⟨ws', hws', rfl⟩ :=
              (Concretization.evalFull_star_eq_some (Cs r) (hfulls r) l r₁ i u).mp hR
            rw [← hmap] at hws'
            have := (Concretization.evalFull_star_eq_some B hfullB l r₁ w _).mpr ⟨ws', hws', rfl⟩
            rw [hL] at this; cases this
      | up r₁ ih =>
        intro hsub w i d hup' hw
        simp only [FullSRegex.upDepth_up] at hup'
        rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨node, rfl, rfl⟩
        · omega
        · rw [Concretization.evalFull_up, Concretization.evalFull_up, hparB]
          cases node with
          | first l hl idx =>
            have hparC : (Cs r).parent (hfulls r) (((Cs r).star l (Cs r).init)[idx]) =
                (Cs r).init :=
              (Cs r).parent_eq_of_edge (hfulls r) (hinjs r)
                (((Cs r).edge_iff _ _).mpr ⟨l, List.getElem_mem idx.isLt⟩)
            rw [hparC]
            simp only [StarBundleWorld.parentDirect]
            exact ih hsub (.childRoot r) (Cs r).init 0
              (by simp [RootedDownNode.depth] at hup'; omega) (Or.inl ⟨rfl, rfl, rfl⟩)
          | step p l hl idx =>
            have hparC : (Cs r).parent (hfulls r) (((Cs r).star l _)[idx]) = _ :=
              (Cs r).parent_eq_of_edge (hfulls r) (hinjs r)
                (((Cs r).edge_iff _ _).mpr ⟨l, List.getElem_mem idx.isLt⟩)
            rw [hparC]
            simp only [StarBundleWorld.parentDirect]
            exact ih hsub (.childDown r _ p) _ p.depth
              (by simp [RootedDownNode.depth] at hup'; omega) (Or.inr ⟨p, rfl, rfl⟩)
    have hBeval : B.evalFull hfullB (.star l₀ t) B.init = some ws.flatten := by
      rw [Concretization.evalFull_star_eq_some]
      refine ⟨ws, ?_, rfl⟩
      rw [Concretization.list_mapM_option_eq_some]
      have hst : B.star l₀ B.init = (List.finRange ws.length).map StarBundleWorld.childRoot := by
        simp [B]
      rw [hst]
      refine ⟨by simp, fun idx hidx => ?_⟩
      simp only [List.length_map, List.length_finRange] at hidx
      simp only [List.getElem_map, List.getElem_finRange]
      exact (hchild_eval ⟨idx, hidx⟩ t (fun _ h => h) (.childRoot ⟨idx, hidx⟩)
        (Cs ⟨idx, hidx⟩).init 0 (by omega) (Or.inl ⟨rfl, rfl, rfl⟩)).trans (hevals ⟨idx, hidx⟩)
    exact (FullSRegex.mem_lang_iff (.star l₀ t) ws.flatten).mp
      (evalFull_mem_lang B hfullB hinjB (.star l₀ t) hBeval)

/-- **Section 6, Proposition 3 (`main.tex:791-799`, full case)**: full synchronized languages over
an infinite label set are closed under Kleene star `KStar.kstar M`. -/
theorem isFullSynchronized_kstar [Infinite L] {M : Language α}
    (h : IsFullSynchronized L M) : IsFullSynchronized L (KStar.kstar M) := by
  rw [isFullSynchronized_iff] at h ⊢
  rcases h with ⟨s, rfl⟩
  obtain ⟨s', hup0, hlang⟩ := s.exists_upDepth_zero_equiv
  obtain ⟨l₀, _⟩ := exists_fresh_label_star s'.labelsList
  refine ⟨.star l₀ s', ?_⟩
  rw [FullSRegex.lang_star_of_upDepth_zero l₀ s' hup0, hlang]

end

end Papers.arxiv_2608_18007
