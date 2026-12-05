module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heitor Melo de Lucas Brandão, Hebert Coelho
   da Silva, Julliano Rosa Nascimento, "Greedy approaches for Gold Grabbing on subclasses of
   split graphs", arXiv:2608.12053, https://arxiv.org/abs/2608.12053. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12053.Defs
public import Papers.arxiv_2608_12053.CompleteAndStar

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

/-!
# Complete Split Graphs `CS_{(2,n)}`: Structural Lemmas, Main Theorem, and Corollary

This module formalizes Sections 3.3.1 and 3.3.3 of Brandão, Coelho da Silva, and Nascimento,
*Greedy approaches for Gold Grabbing on subclasses of split graphs* (`arXiv:2608.12053`).

## Main results

- `completeSplitTwo_connected`: `CS_{(2,n)}` is connected for every `n : ℕ`.
- `completeSplitTwo_isFeasibleMove`, `completeSplitTwo_not_isCutVertex`: Lemma `lema:cs_viavel`
  (Initial Feasibility: every vertex of `CS_{(2,n)}` is feasible in the first round).
- `deleteVertCompleteSplitTwoCenterIso`, `deleteVertCompleteSplitTwoIndepIso`: Lemma `lema:cs_sub`
  (Subgames of `CS_{(2,n)}`: deleting a center yields `K_{1,n}`, and deleting an independent
  vertex yields `CS_{(2,n-1)}`).
- `isGreedyOptimal_completeSplitTwo`: Theorem `teo:cs_gulosa` (Optimality of the Greedy Strategy
  on `CS_{(2,n)}` for every `n : ℕ`, in particular every `n ≥ 1`).
- `gameVal_completeSplitTwo_nonneg_of_even`, `playValue_greedy_completeSplitTwo_nonneg_of_even`:
  the Corollary showing that when `|V(CS_{(2,n)})| = n + 2` is even, `val(CS_{(2,n)}) ≥ 0` and
  Alice does not lose with the greedy strategy.
-/

public section

namespace Papers.arxiv_2608_12053

open SimpleGraph SimpleGraph.CoreOps

section StructuralLemmas

/-- The opposite center in the 2-vertex clique `Fin 2`. -/
def otherCenter (a : Fin 2) : Fin 2 :=
  ⟨1 - a.1, by omega⟩

/-- `otherCenter a ≠ a`. -/
theorem otherCenter_ne (a : Fin 2) : otherCenter a ≠ a := by
  intro h
  have := congrArg Fin.val h
  simp only [otherCenter] at this
  omega

/-- `otherCenter 0 = 1`. -/
@[simp]
theorem otherCenter_zero : otherCenter 0 = 1 := by
  rfl

/-- `otherCenter 1 = 0`. -/
@[simp]
theorem otherCenter_one : otherCenter 1 = 0 := by
  rfl

/-- `otherCenter` is an involution on `Fin 2`. -/
@[simp]
theorem otherCenter_otherCenter (a : Fin 2) : otherCenter (otherCenter a) = a := by
  ext
  simp only [otherCenter]
  omega

/-- Every `b : Fin 2` is either `a` or `otherCenter a`. -/
theorem eq_or_eq_otherCenter (a b : Fin 2) : b = a ∨ b = otherCenter a := by
  by_cases h : b = a
  · exact Or.inl h
  · right
    ext
    simp only [otherCenter]
    have hne : b.1 ≠ a.1 := fun heq ↦ h (Fin.ext heq)
    omega

/-- Equivalence `{j : Fin (m + 1) // j ≠ k} ≃ Fin m` via `Fin.succAbove`. -/
private def finEraseEquiv {m : ℕ} (k : Fin (m + 1)) :
    {j : Fin (m + 1) // j ≠ k} ≃ Fin m where
  toFun := fun j ↦
    if h : j.1.1 < k.1 then
      ⟨j.1.1, by omega⟩
    else
      ⟨j.1.1 - 1, by
        have hne : j.1.1 ≠ k.1 := fun heq ↦ j.2 (Fin.ext heq)
        omega⟩
  invFun := fun i ↦ ⟨k.succAbove i, Fin.succAbove_ne k i⟩
  left_inv := fun j ↦ by
    apply Subtype.ext
    have hne : j.1.1 ≠ k.1 := fun heq ↦ j.2 (Fin.ext heq)
    by_cases h : j.1.1 < k.1
    · simp only [h, ↓reduceDIte]
      rw [Fin.succAbove_of_castSucc_lt]
      · ext; simp
      · simp [Fin.lt_def, h]
    · simp only [h, ↓reduceDIte]
      rw [Fin.succAbove_of_le_castSucc]
      · ext; simp; omega
      · simp [Fin.le_def]; omega
  right_inv := fun i ↦ by
    by_cases h : (k.succAbove i).1 < k.1
    · simp only [h, ↓reduceDIte]
      have hlt : i.castSucc < k := by
        by_contra hge
        push Not at hge
        have heq := Fin.succAbove_of_le_castSucc k i hge
        have hval : (k.succAbove i).1 = i.1 + 1 := by rw [heq]; rfl
        have hk : k.1 ≤ i.1 := hge
        omega
      have heq := Fin.succAbove_of_castSucc_lt k i hlt
      apply Fin.ext
      simpa using congrArg Fin.val heq
    · simp only [h, ↓reduceDIte]
      have hge : k ≤ i.castSucc := by
        by_contra hlt
        push Not at hlt
        have heq := Fin.succAbove_of_castSucc_lt k i hlt
        have hval : (k.succAbove i).1 = i.1 := by rw [heq]; rfl
        have hk : i.1 < k.1 := hlt
        omega
      have heq := Fin.succAbove_of_le_castSucc k i hge
      apply Fin.ext
      have hval : (k.succAbove i).1 = i.1 + 1 := by rw [heq]; rfl
      simp [hval]

/-- `CS_{(2,n)}` is connected for every `n : ℕ`. -/
theorem completeSplitTwo_connected (n : ℕ) : (completeSplitTwo n).Connected := by
  have : Nonempty (Fin 2 ⊕ Fin n) := ⟨Sum.inl 0⟩
  refine ⟨fun x y ↦ ?_⟩
  have hto0 : ∀ z : Fin 2 ⊕ Fin n, (completeSplitTwo n).Reachable (.inl 0) z := by
    intro z
    cases z with
    | inl a =>
      by_cases ha : a = 0
      · subst ha; exact SimpleGraph.Reachable.refl _
      · exact ((completeSplitGraph_adj_inl_inl 0 a).mpr (Ne.symm ha)).reachable
    | inr i =>
      exact (completeSplitGraph_adj_inl_inr 0 i).reachable
  exact (hto0 x).symm.trans (hto0 y)

/-- `CS_{(2,0)}` is the complete graph `K_2` on `Fin 2 ⊕ Fin 0`. -/
theorem completeSplitTwo_zero_eq_top :
    completeSplitTwo 0 = (⊤ : SimpleGraph (Fin 2 ⊕ Fin 0)) := by
  ext x y
  cases x with
  | inl a =>
    cases y with
    | inl b => simp
    | inr j => exact Fin.elim0 j
  | inr i => exact Fin.elim0 i

/-- `CS_{(2,1)}` is the complete graph `K_3` on `Fin 2 ⊕ Fin 1`. -/
theorem completeSplitTwo_one_eq_top :
    completeSplitTwo 1 = (⊤ : SimpleGraph (Fin 2 ⊕ Fin 1)) := by
  ext x y
  cases x with
  | inl a =>
    cases y with
    | inl b => simp
    | inr j => simp
  | inr i =>
    cases y with
    | inl b => simp
    | inr j =>
      have hij : i = j := Subsingleton.elim i j
      subst hij
      simp

/-- Deleting center `Sum.inl a` from `CS_{(2,n)}` equals the star graph centered at the other
center `Sum.inl (otherCenter a)`. -/
theorem deleteVert_completeSplitTwo_center_eq_starGraph (n : ℕ) (a : Fin 2) :
    deleteVert (completeSplitTwo n) (.inl a) =
      starGraph (⟨.inl (otherCenter a),
        fun h ↦ otherCenter_ne a (Sum.inl.inj h)⟩ : {x : Fin 2 ⊕ Fin n // x ≠ .inl a}) := by
  ext x y
  rw [deleteVert_adj, starGraph_adj]
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  cases x with
  | inl c₁ =>
    have hc₁ : c₁ = otherCenter a := by
      rcases eq_or_eq_otherCenter a c₁ with rfl | h
      · exact absurd rfl hx
      · exact h
    subst hc₁
    cases y with
    | inl c₂ =>
      have hc₂ : c₂ = otherCenter a := by
        rcases eq_or_eq_otherCenter a c₂ with rfl | h
        · exact absurd rfl hy
        · exact h
      subst hc₂
      simp
    | inr j =>
      simp
  | inr i =>
    cases y with
    | inl c₂ =>
      have hc₂ : c₂ = otherCenter a := by
        rcases eq_or_eq_otherCenter a c₂ with rfl | h
        · exact absurd rfl hy
        · exact h
      subst hc₂
      simp
    | inr j =>
      simp

/-- **Lemma `lema:cs_sub` (center removal)**: deleting a center `Sum.inl a` from `CS_{(2,n)}`
yields a graph isomorphic to the star `K_{1,n}` (`starGraphN n`). -/
def deleteVertCompleteSplitTwoCenterIso (n : ℕ) (a : Fin 2) :
    deleteVert (completeSplitTwo n) (.inl a) ≃g starGraphN n where
  toEquiv :=
    { toFun := fun x ↦
        match x.1 with
        | .inl _ => .inl ()
        | .inr k => .inr k
      invFun := fun y ↦
        match y with
        | .inl () => ⟨.inl (otherCenter a), fun h ↦ otherCenter_ne a (Sum.inl.inj h)⟩
        | .inr k => ⟨.inr k, Sum.inr_ne_inl⟩
      left_inv := fun x ↦ by
        rcases x with ⟨x, hx⟩
        cases x with
        | inl c =>
          apply Subtype.ext
          rcases eq_or_eq_otherCenter a c with rfl | h
          · exact absurd rfl hx
          · simp [h]
        | inr k => rfl
      right_inv := fun y ↦ by
        cases y with
        | inl u => cases u; rfl
        | inr k => rfl }
  map_rel_iff' := by
    intro x y
    rw [deleteVert_completeSplitTwo_center_eq_starGraph]
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    cases x with
    | inl c₁ =>
      have hc₁ : c₁ = otherCenter a :=
        (eq_or_eq_otherCenter a c₁).resolve_left (fun h ↦ hx (congrArg Sum.inl h))
      subst hc₁
      cases y with
      | inl c₂ =>
        have hc₂ : c₂ = otherCenter a :=
          (eq_or_eq_otherCenter a c₂).resolve_left (fun h ↦ hy (congrArg Sum.inl h))
        subst hc₂
        simp
      | inr j => simp [starGraph_adj]
    | inr i =>
      cases y with
      | inl c₂ =>
        have hc₂ : c₂ = otherCenter a :=
          (eq_or_eq_otherCenter a c₂).resolve_left (fun h ↦ hy (congrArg Sum.inl h))
        subst hc₂
        simp
      | inr j => simp [starGraph_adj]

/-- **Lemma `lema:cs_sub` (independent-vertex removal)**: deleting an independent vertex
`Sum.inr k` from `CS_{(2, m + 1)}` yields a graph isomorphic to `CS_{(2, m)}`. -/
def deleteVertCompleteSplitTwoIndepIso (m : ℕ) (k : Fin (m + 1)) :
    deleteVert (completeSplitTwo (m + 1)) (.inr k) ≃g completeSplitTwo m where
  toEquiv :=
    { toFun := fun x ↦
        match h : x.1 with
        | .inl a => .inl a
        | .inr j => .inr (finEraseEquiv k ⟨j, fun heq ↦ x.2 (h.trans (congrArg Sum.inr heq))⟩)
      invFun := fun y ↦
        match y with
        | .inl a => ⟨.inl a, Sum.inl_ne_inr⟩
        | .inr i => ⟨.inr ((finEraseEquiv k).symm i).1,
            fun h ↦ ((finEraseEquiv k).symm i).2 (Sum.inr.inj h)⟩
      left_inv := fun x ↦ by
        rcases x with ⟨x, hx⟩
        cases x with
        | inl a => rfl
        | inr j =>
          apply Subtype.ext
          simp only
          have := (finEraseEquiv k).symm_apply_apply ⟨j, fun heq ↦ hx (congrArg Sum.inr heq)⟩
          exact congrArg Sum.inr (congrArg Subtype.val this)
      right_inv := fun y ↦ by
        cases y with
        | inl a => rfl
        | inr i =>
          simp only
          exact congrArg Sum.inr ((finEraseEquiv k).apply_symm_apply i) }
  map_rel_iff' := by
    intro x y
    rw [deleteVert_adj]
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    cases x with
    | inl a =>
      cases y with
      | inl b => simp
      | inr j => simp
    | inr i =>
      cases y with
      | inl b => simp
      | inr j => simp

/-- **Lemma `lema:cs_viavel`** (Initial Feasibility): in `CS_{(2,n)}`, every vertex is feasible
in the first round. -/
theorem completeSplitTwo_isFeasibleMove (n : ℕ) (v : Fin 2 ⊕ Fin n) :
    IsFeasibleMove (completeSplitTwo n) (univFinset (Fin 2 ⊕ Fin n)) v := by
  rw [isFeasibleMove_univ_iff_preconnected_deleteVert]
  cases v with
  | inl a =>
    rw [deleteVert_completeSplitTwo_center_eq_starGraph]
    exact (connected_starGraph _).preconnected
  | inr k =>
    cases n with
    | zero => exact Fin.elim0 k
    | succ m =>
      let e := deleteVertCompleteSplitTwoIndepIso m k
      intro x y
      obtain ⟨p⟩ := (completeSplitTwo_connected m).preconnected (e x) (e y)
      exact ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply x) (e.symm_apply_apply y)⟩

/-- **Lemma `lema:cs_viavel`** (cut-vertex form): `CS_{(2,n)}` has no cut vertices. -/
theorem completeSplitTwo_not_isCutVertex (n : ℕ) (v : Fin 2 ⊕ Fin n) :
    ¬ (completeSplitTwo n).IsCutVertex v :=
  (isFeasibleMove_univ_iff_not_isCutVertex (completeSplitTwo_connected n) v).mp
    (completeSplitTwo_isFeasibleMove n v)

end StructuralLemmas

section MainTheorem

/-- Transporting `gameVal` of `deleteVert G v` across a graph isomorphism `e : G ≃g H`. -/
private theorem gameVal_deleteVert_congr {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (w : V → ℤ) (v : V) :
    gameVal (deleteVert G v) (fun x ↦ w x.1) =
      gameVal (deleteVert H (e v)) (fun y ↦ w (e.symm y.1)) :=
  gameVal_congr_iso (deleteVertCongr e v) (fun x ↦ by
    have h : (deleteVertCongr e v x).1 = e x.1 := deleteVertCongr_apply e v x
    rw [h, e.symm_apply_apply])

/-- Commutativity of deleting two distinct vertices from any finite graph `G` with respect to
`gameVal`. -/
private theorem gameVal_deleteVert_comm {V : Type*} [Finite V] (G : SimpleGraph V) (w : V → ℤ)
    {u v : V} (huv : u ≠ v) :
    gameVal (deleteVert (deleteVert G u) ⟨v, huv.symm⟩) (fun x ↦ w x.1.1) =
      gameVal (deleteVert (deleteVert G v) ⟨u, huv⟩) (fun x ↦ w x.1.1) := by
  let e : deleteVert (deleteVert G u) ⟨v, huv.symm⟩ ≃g
      deleteVert (deleteVert G v) ⟨u, huv⟩ :=
    { toFun := fun x ↦
        ⟨⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩, fun h ↦ x.1.2 (congrArg Subtype.val h)⟩
      invFun := fun y ↦
        ⟨⟨y.1.1, fun h ↦ y.2 (Subtype.ext h)⟩, fun h ↦ y.1.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro x y
        simp only [deleteVert_adj]
        rfl }
  exact gameVal_congr_iso e (fun _ ↦ rfl)

/-- Lower bound from a single feasible move `u` in a finite graph `G` in terms of `gameVal` and
`deleteVert`. -/
private theorem le_gameVal_of_isFeasibleMove {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : V → ℤ} {u : V} (hu : IsFeasibleMove G (univFinset V) u) :
    w u - gameVal (deleteVert G u) (fun x ↦ w x.1) ≤ gameVal G w := by
  rw [← ggVal_eraseVert_univ_eq_gameVal_deleteVert, gameVal_eq_ggVal]
  exact le_ggVal_of_isFeasibleMove hu

/-- Difference between the game values of two stars sharing the same nonempty set of leaf weights
is bounded by the difference of their center weights. -/
private theorem starValFormula_sub_le_abs_sub {wc₁ wc₂ : ℤ} {L : List ℤ} (hL : L ≠ []) :
    starValFormula wc₁ L - starValFormula wc₂ L ≤ |wc₁ - wc₂| := by
  rw [starValFormula_eq_altSum wc₁ hL, starValFormula_eq_altSum wc₂ hL]
  set l := L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hL) Nat.one_pos)
  have htri : abs (|l - wc₁| - |l - wc₂|) ≤ |wc₁ - wc₂| := by
    have h1 := abs_abs_sub_abs_le_abs_sub (l - wc₁) (l - wc₂)
    have h2 : (l - wc₁) - (l - wc₂) = wc₂ - wc₁ := by omega
    rw [h2, abs_sub_comm wc₂ wc₁] at h1
    exact h1
  rcases Nat.even_or_odd (L.length - 1) with heven | hodd
  · rw [heven.neg_one_pow, one_mul, one_mul]
    have := le_abs_self (|l - wc₁| - |l - wc₂|)
    linarith
  · rw [hodd.neg_one_pow]
    have := neg_le_abs (|l - wc₁| - |l - wc₂|)
    linarith

/-- Two stars on `deleteVert (completeSplitTwo n) (.inl a)` and
`deleteVert (completeSplitTwo n) (.inl (otherCenter a))` have identical leaf lists, so the
difference of their game values is at most `|w (.inl a) - w (.inl (otherCenter a))|` for `n ≥ 1`.
-/
private theorem completeSplitTwo_star_diff_le {n : ℕ} (hn : 1 ≤ n) (a : Fin 2)
    (w : Fin 2 ⊕ Fin n → ℤ) :
    gameVal (deleteVert (completeSplitTwo n) (.inl a)) (fun x ↦ w x.1) -
        gameVal (deleteVert (completeSplitTwo n) (.inl (otherCenter a))) (fun x ↦ w x.1) ≤
      |w (.inl (otherCenter a)) - w (.inl a)| := by
  rw [deleteVert_completeSplitTwo_center_eq_starGraph n a,
    deleteVert_completeSplitTwo_center_eq_starGraph n (otherCenter a),
    gameVal_starGraph_eq, gameVal_starGraph_eq]
  let c₁ : {x : Fin 2 ⊕ Fin n // x ≠ .inl a} :=
    ⟨.inl (otherCenter a), fun h ↦ otherCenter_ne a (Sum.inl.inj h)⟩
  let c₂ : {x : Fin 2 ⊕ Fin n // x ≠ .inl (otherCenter a)} :=
    ⟨.inl a, fun h ↦ (otherCenter_ne a).symm (Sum.inl.inj h)⟩
  have hleaves_eq :
      sortedWeights (eraseVert (univFinset {x : Fin 2 ⊕ Fin n // x ≠ .inl a}) c₁) (fun x ↦ w x.1) =
      sortedWeights (eraseVert (univFinset {x : Fin 2 ⊕ Fin n // x ≠ .inl (otherCenter a)})
        ⟨.inl (otherCenter (otherCenter a)),
          fun h ↦ otherCenter_ne (otherCenter a) (Sum.inl.inj h)⟩) (fun x ↦ w x.1) := by
    let e : ↑(eraseVert (univFinset {x : Fin 2 ⊕ Fin n // x ≠ .inl a}) c₁ :
          Set {x : Fin 2 ⊕ Fin n // x ≠ .inl a}) ≃
        ↑(eraseVert (univFinset {x : Fin 2 ⊕ Fin n // x ≠ .inl (otherCenter a)})
          ⟨.inl (otherCenter (otherCenter a)),
            fun h ↦ otherCenter_ne (otherCenter a) (Sum.inl.inj h)⟩ :
          Set {x : Fin 2 ⊕ Fin n // x ≠ .inl (otherCenter a)}) :=
      { toFun := fun x ↦
          match hx : x.1.1 with
          | .inl b =>
            False.elim (by
              rcases eq_or_eq_otherCenter a b with rfl | rfl
              · exact x.1.2 hx
              · exact (mem_eraseVert.mp x.2).1 (Subtype.ext hx))
          | .inr k =>
            ⟨⟨.inr k, Sum.inr_ne_inl⟩, mem_eraseVert.mpr
              ⟨fun h ↦ Sum.inr_ne_inl (congrArg Subtype.val h), mem_univFinset _⟩⟩
        invFun := fun y ↦
          match hy : y.1.1 with
          | .inl b =>
            False.elim (by
              rcases eq_or_eq_otherCenter a b with rfl | rfl
              · exact (mem_eraseVert.mp y.2).1 (Subtype.ext (by simpa using hy))
              · exact y.1.2 hy)
          | .inr k =>
            ⟨⟨.inr k, Sum.inr_ne_inl⟩, mem_eraseVert.mpr
              ⟨fun h ↦ Sum.inr_ne_inl (congrArg Subtype.val h), mem_univFinset _⟩⟩
        left_inv := fun x ↦ by
          rcases x with ⟨⟨x, hx1⟩, hx2⟩
          cases x with
          | inl b =>
            exfalso
            rcases eq_or_eq_otherCenter a b with rfl | rfl
            · exact hx1 rfl
            · exact (mem_eraseVert.mp hx2).1 rfl
          | inr k => rfl
        right_inv := fun y ↦ by
          rcases y with ⟨⟨y, hy1⟩, hy2⟩
          cases y with
          | inl b =>
            exfalso
            rcases eq_or_eq_otherCenter a b with rfl | rfl
            · exact (mem_eraseVert.mp hy2).1 (Subtype.ext (by simp))
            · exact hy1 rfl
          | inr k => rfl }
    refine sortedWeights_congr_equiv e fun x ↦ ?_
    rcases x with ⟨⟨x, hx1⟩, hx2⟩
    cases x with
    | inl b =>
      exfalso
      rcases eq_or_eq_otherCenter a b with rfl | rfl
      · exact hx1 rfl
      · exact (mem_eraseVert.mp hx2).1 rfl
    | inr k => rfl
  rw [← hleaves_eq]
  have hne : sortedWeights (eraseVert (univFinset {x : Fin 2 ⊕ Fin n // x ≠ .inl a}) c₁)
      (fun x ↦ w x.1) ≠ [] := by
    intro hnil
    have hmem : (⟨.inr ⟨0, hn⟩, Sum.inr_ne_inl⟩ : {x : Fin 2 ⊕ Fin n // x ≠ .inl a}) ∈
        eraseVert (univFinset {x : Fin 2 ⊕ Fin n // x ≠ .inl a}) c₁ :=
      mem_eraseVert.mpr ⟨fun h ↦ Sum.inr_ne_inl (congrArg Subtype.val h), mem_univFinset _⟩
    have := mem_sortedWeights (w := fun x : {x : Fin 2 ⊕ Fin n // x ≠ .inl a} ↦ w x.1) |>.mpr
      ⟨_, hmem, rfl⟩
    rw [hnil] at this
    exact List.not_mem_nil this
  have hwc : w (.inl (otherCenter (otherCenter a))) = w (.inl a) := by
    rw [otherCenter_otherCenter]
  simpa [hwc] using starValFormula_sub_le_abs_sub
    (wc₁ := w (.inl (otherCenter a))) (wc₂ := w (.inl a)) hne

/-- Mutual induction engine proving simultaneously for every `n : ℕ`:
1. `IsGreedyOptimal (completeSplitTwo n) w` (Theorem `teo:cs_gulosa`), and
2. for every independent vertex `u : Fin n` and global upper bound `M ≥ w`, the sharp pair-sum
   sandwich `w (.inr u) ≤ val(CS_{(2,n)}) + val(CS_{(2,n)} - u) ≤ 2 M - w (.inr u)` used to
   close Case 1 of the main theorem unconditionally. -/
private theorem completeSplitTwo_greedy_and_bounds :
    ∀ n : ℕ,
      (∀ w : Fin 2 ⊕ Fin n → ℤ, IsGreedyOptimal (completeSplitTwo n) w) ∧
      (∀ (w : Fin 2 ⊕ Fin n → ℤ) (u : Fin n) (M : ℤ), (∀ v, w v ≤ M) →
        w (.inr u) ≤ gameVal (completeSplitTwo n) w +
          gameVal (deleteVert (completeSplitTwo n) (.inr u)) (fun x ↦ w x.1) ∧
        gameVal (completeSplitTwo n) w +
          gameVal (deleteVert (completeSplitTwo n) (.inr u)) (fun x ↦ w x.1) ≤
            2 * M - w (.inr u)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun w ↦ ?_, fun _ u _ _ ↦ Fin.elim0 u⟩
    rw [completeSplitTwo_zero_eq_top]
    exact isGreedyOptimal_completeGraph w
  | succ n ih =>
    obtain ⟨ih_opt, ih_bounds⟩ := ih
    -- Step 1: Prove `IsGreedyOptimal (completeSplitTwo (n + 1)) w` for all `w`.
    have hopt_succ : ∀ w : Fin 2 ⊕ Fin (n + 1) → ℤ,
        IsGreedyOptimal (completeSplitTwo (n + 1)) w := by
      intro w
      cases n with
      | zero =>
        rw [completeSplitTwo_one_eq_top]
        exact isGreedyOptimal_completeGraph w
      | succ m =>
        refine isGreedyOptimal_of_first_move (fun v hv ↦ ?_) (fun v _ ↦ ?_)
        · -- Every greedy first move `v` is optimal
          have hvmax : ∀ x, w x ≤ w v := fun x ↦
            hv.le_of_isFeasibleMove (completeSplitTwo_isFeasibleMove (m + 2) x)
          rw [isOptimalMove_iff_forall_le hv.isFeasibleMove]
          intro u _
          rw [ggVal_eraseVert_univ_eq_gameVal_deleteVert,
            ggVal_eraseVert_univ_eq_gameVal_deleteVert]
          by_cases huv : u = v
          · subst huv; exact le_rfl
          cases v with
          | inr i =>
            cases u with
            | inr j =>
              -- Case 1: both `v = .inr i` and `u = .inr j` are independent vertices
              have hij : i ≠ j := fun h ↦ huv (congrArg Sum.inr h.symm)
              let e_u := deleteVertCompleteSplitTwoIndepIso (m + 1) j
              let e_v := deleteVertCompleteSplitTwoIndepIso (m + 1) i
              have hv_in_u : IsFeasibleMove (deleteVert (completeSplitTwo (m + 2)) (.inr j))
                  (univFinset _) ⟨.inr i, fun h ↦ hij (Sum.inr.inj h)⟩ := by
                rw [isFeasibleMove_univ_iff_not_isCutVertex]
                · rw [← e_u.isCutVertex_iff]
                  exact completeSplitTwo_not_isCutVertex (m + 1) _
                · have : Nonempty {x : Fin 2 ⊕ Fin (m + 2) // x ≠ .inr j} :=
                    ⟨⟨.inl 0, Sum.inl_ne_inr⟩⟩
                  refine ⟨fun x y ↦ ?_⟩
                  obtain ⟨p⟩ := (completeSplitTwo_connected (m + 1)).preconnected (e_u x) (e_u y)
                  exact ⟨(p.map e_u.symm.toHom).copy (e_u.symm_apply_apply x)
                    (e_u.symm_apply_apply y)⟩
              have hlow_u := le_gameVal_of_isFeasibleMove (w := fun x ↦ w x.1) hv_in_u
              -- Transport `ih_bounds` to `deleteVert G (.inr i)` with independent vertex `j`
              let j' : Fin (m + 1) := finEraseEquiv i ⟨j, hij.symm⟩
              have hev_j : e_v ⟨.inr j, fun h ↦ hij.symm (Sum.inr.inj h)⟩ = .inr j' := rfl
              let w_v : Fin 2 ⊕ Fin (m + 1) → ℤ := fun x ↦ w (e_v.symm x).1
              have hw_v_le : ∀ x, w_v x ≤ w (.inr i) := fun x ↦ hvmax (e_v.symm x).1
              have hbound_v := (ih_bounds w_v j' (w (.inr i)) hw_v_le).2
              have hval_v : gameVal (deleteVert (completeSplitTwo (m + 2)) (.inr i))
                  (fun x ↦ w x.1) = gameVal (completeSplitTwo (m + 1)) w_v :=
                gameVal_congr_iso e_v (fun x ↦ by simp [w_v])
              have hval_vj :
                  gameVal (deleteVert (deleteVert (completeSplitTwo (m + 2)) (.inr i))
                    ⟨.inr j, fun h ↦ hij.symm (Sum.inr.inj h)⟩) (fun x ↦ w x.1.1) =
                  gameVal (deleteVert (completeSplitTwo (m + 1)) (.inr j')) (fun x ↦ w_v x.1) :=
                gameVal_deleteVert_congr e_v (fun x ↦ w x.1)
                  ⟨.inr j, fun h ↦ hij.symm (Sum.inr.inj h)⟩
              have hw_vj' : w_v (.inr j') = w (.inr j) := by
                change w (e_v.symm (e_v ⟨.inr j, fun h ↦ hij.symm (Sum.inr.inj h)⟩)).1 = w (.inr j)
                rw [e_v.symm_apply_apply]
              have hcomm := gameVal_deleteVert_comm (completeSplitTwo (m + 2)) w
                (u := .inr j) (v := .inr i) (fun h ↦ hij (Sum.inr.inj h.symm))
              rw [hcomm, hval_vj] at hlow_u
              rw [hw_vj'] at hbound_v
              rw [hval_v]
              linarith
            | inl a =>
              -- Case 4: `v = .inr i` (independent) and `u = .inl a` (center)
              let c' := otherCenter a
              let G := completeSplitTwo (m + 2)
              -- In `G - u` (a star with center `c'`), `v = .inr i` is a feasible leaf
              have hv_in_u : IsFeasibleMove (deleteVert G (.inl a)) (univFinset _)
                  ⟨.inr i, Sum.inr_ne_inl⟩ := by
                rw [deleteVert_completeSplitTwo_center_eq_starGraph]
                exact isFeasibleMove_starGraph_leaf (mem_univFinset _) (mem_univFinset _)
                  (fun h ↦ Sum.inr_ne_inl (congrArg Subtype.val h))
              have hlow_u := le_gameVal_of_isFeasibleMove (w := fun x ↦ w x.1) hv_in_u
              -- Now analyze Bob's optimal move `z` in `G - v` (`≃g CS_{(2, m + 1)}`)
              let e_v := deleteVertCompleteSplitTwoIndepIso (m + 1) i
              have hconn_v : (deleteVert G (.inr i)).Connected := by
                have : Nonempty {x : Fin 2 ⊕ Fin (m + 2) // x ≠ .inr i} :=
                  ⟨⟨.inl 0, Sum.inl_ne_inr⟩⟩
                refine ⟨fun x y ↦ ?_⟩
                obtain ⟨p⟩ := (completeSplitTwo_connected (m + 1)).preconnected (e_v x) (e_v y)
                exact ⟨(p.map e_v.symm.toHom).copy (e_v.symm_apply_apply x)
                  (e_v.symm_apply_apply y)⟩
              have hne_v : (feasibleFinset (deleteVert G (.inr i)) (univFinset _)).Nonempty := by
                refine ⟨⟨.inl a, Sum.inl_ne_inr⟩, mem_feasibleFinset.mpr ?_⟩
                rw [isFeasibleMove_univ_iff_not_isCutVertex hconn_v, ← e_v.isCutVertex_iff]
                exact completeSplitTwo_not_isCutVertex (m + 1) _
              obtain ⟨z, hz_feas, hz_eq⟩ := exists_isFeasibleMove_eq_ggVal
                (w := fun x : {x : Fin 2 ⊕ Fin (m + 2) // x ≠ .inr i} ↦ w x.1) hne_v
              rw [← gameVal_eq_ggVal, ggVal_eraseVert_univ_eq_gameVal_deleteVert] at hz_eq
              rcases z with ⟨zv, hzv⟩
              cases zv with
              | inl b =>
                rcases eq_or_eq_otherCenter a b with hba | hbc
                · -- Subcase 4a: Bob takes `u = .inl a`
                  subst b
                  have hcomm := gameVal_deleteVert_comm G w (u := .inl a) (v := .inr i)
                    Sum.inl_ne_inr
                  have hwa_le : w (.inl a) ≤ w (.inr i) := hvmax (.inl a)
                  linarith
                · -- Subcase 4b: Bob takes `c' = .inl (otherCenter a)`
                  subst b
                  -- Compare the two stars `G - u - v` (center `c'`) and `G - v - c'` (center `u`)
                  -- via `e_v : G - v ≃g CS_{(2, m + 1)}`
                  let w_v : Fin 2 ⊕ Fin (m + 1) → ℤ := fun x ↦ w (e_v.symm x).1
                  have hstar_a :
                      gameVal (deleteVert (deleteVert G (.inr i)) ⟨.inl a, Sum.inl_ne_inr⟩)
                        (fun x ↦ w x.1.1) =
                      gameVal (deleteVert (completeSplitTwo (m + 1)) (.inl a))
                        (fun x ↦ w_v x.1) :=
                    gameVal_deleteVert_congr e_v (fun x ↦ w x.1) ⟨.inl a, Sum.inl_ne_inr⟩
                  have hstar_c' :
                      gameVal (deleteVert (deleteVert G (.inr i))
                        ⟨.inl (otherCenter a), Sum.inl_ne_inr⟩) (fun x ↦ w x.1.1) =
                      gameVal (deleteVert (completeSplitTwo (m + 1)) (.inl (otherCenter a)))
                        (fun x ↦ w_v x.1) :=
                    gameVal_deleteVert_congr e_v (fun x ↦ w x.1)
                      ⟨.inl (otherCenter a), Sum.inl_ne_inr⟩
                  have hdiff := completeSplitTwo_star_diff_le (n := m + 1) (Nat.succ_pos m) a w_v
                  have hw_va : w_v (.inl a) = w (.inl a) := rfl
                  have hw_vc : w_v (.inl (otherCenter a)) = w (.inl (otherCenter a)) := rfl
                  have hcomm := gameVal_deleteVert_comm G w (u := .inl a) (v := .inr i)
                    Sum.inl_ne_inr
                  have hle_a : w (.inl a) ≤ w (.inr i) := hvmax (.inl a)
                  have hle_c : w (.inl (otherCenter a)) ≤ w (.inr i) := hvmax (.inl (otherCenter a))
                  rw [hw_va, hw_vc] at hdiff
                  rcases le_total (w (.inl a)) (w (.inl (otherCenter a))) with hac | hca
                  · rw [abs_of_nonneg (by linarith)] at hdiff
                    linarith
                  · rw [abs_of_nonpos (by linarith)] at hdiff
                    linarith
              | inr j =>
                -- Subcase 4c: Bob takes an independent vertex `p_j = .inr j` (`j ≠ i`)
                have hji : j ≠ i := fun h ↦ hzv (congrArg Sum.inr h)
                let j' : Fin (m + 1) := finEraseEquiv i ⟨j, hji⟩
                let w_v : Fin 2 ⊕ Fin (m + 1) → ℤ := fun x ↦ w (e_v.symm x).1
                -- In `G - v - p_j` (`≃g CS_{(2, m)}`), `u = .inl a` is feasible
                let e_vj : deleteVert (deleteVert G (.inr i)) ⟨.inr j, hzv⟩ ≃g
                    completeSplitTwo m :=
                  (deleteVertCongr e_v ⟨.inr j, hzv⟩).trans
                    (deleteVertCompleteSplitTwoIndepIso m j')
                have hu_in_vj : IsFeasibleMove
                    (deleteVert (deleteVert G (.inr i)) ⟨.inr j, hzv⟩) (univFinset _)
                    ⟨⟨.inl a, Sum.inl_ne_inr⟩,
                      fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h)⟩ := by
                  rw [isFeasibleMove_univ_iff_not_isCutVertex]
                  · rw [← e_vj.isCutVertex_iff]
                    exact completeSplitTwo_not_isCutVertex m _
                  · have : Nonempty {x : {x : Fin 2 ⊕ Fin (m + 2) // x ≠ .inr i} //
                        x ≠ ⟨.inr j, hzv⟩} :=
                      ⟨⟨⟨.inl a, Sum.inl_ne_inr⟩,
                        fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h)⟩⟩
                    refine ⟨fun x y ↦ ?_⟩
                    obtain ⟨p⟩ :=
                      (completeSplitTwo_connected m).preconnected (e_vj x) (e_vj y)
                    exact ⟨(p.map e_vj.symm.toHom).copy (e_vj.symm_apply_apply x)
                      (e_vj.symm_apply_apply y)⟩
                have hlow_vj := le_gameVal_of_isFeasibleMove (w := fun x ↦ w x.1.1) hu_in_vj
                -- Now apply Lemma `lema:desig` to the star `G - u - v` (`= starGraph c'`)
                -- with leaf `p_j` and upper bound `w (.inr i)`!
                have hstar_uv : deleteVert (deleteVert G (.inl a)) ⟨.inr i, Sum.inr_ne_inl⟩ =
                    starGraph (⟨⟨.inl c', fun h ↦ otherCenter_ne a (Sum.inl.inj h)⟩,
                      fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h)⟩ :
                      {x : {x : Fin 2 ⊕ Fin (m + 2) // x ≠ .inl a} //
                        x ≠ ⟨.inr i, Sum.inr_ne_inl⟩}) := by
                  ext x y
                  rw [deleteVert_adj, deleteVert_completeSplitTwo_center_eq_starGraph,
                    starGraph_adj, starGraph_adj]
                  simp only [ne_eq, Subtype.ext_iff]
                  rfl
                have hdesig := gameVal_starGraph_add_deleteVert_le
                  (⟨⟨.inl c', fun h ↦ otherCenter_ne a (Sum.inl.inj h)⟩,
                    fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h)⟩ :
                    {x : {x : Fin 2 ⊕ Fin (m + 2) // x ≠ .inl a} //
                      x ≠ ⟨.inr i, Sum.inr_ne_inl⟩})
                  (fun x ↦ w x.1.1) (wa := w (.inr i)) (fun x ↦ hvmax x.1.1)
                  (l := ⟨⟨.inr j, Sum.inr_ne_inl⟩,
                    fun h ↦ hji (Sum.inr.inj (congrArg Subtype.val h))⟩)
                  (fun h ↦ Sum.inr_ne_inl (congrArg (fun t ↦ t.1.1) h))
                rw [← hstar_uv] at hdesig
                -- Match the triple-deleted graphs `G - u - v - p_j ≃g G - v - p_j - u`
                let e_triple :
                    deleteVert (deleteVert (deleteVert G (.inl a)) ⟨.inr i, Sum.inr_ne_inl⟩)
                      ⟨⟨.inr j, Sum.inr_ne_inl⟩,
                        fun h ↦ hji (Sum.inr.inj (congrArg Subtype.val h))⟩ ≃g
                    deleteVert (deleteVert (deleteVert G (.inr i)) ⟨.inr j, hzv⟩)
                      ⟨⟨.inl a, Sum.inl_ne_inr⟩,
                        fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h)⟩ :=
                  { toFun := fun x ↦
                      ⟨⟨⟨x.1.1.1, fun h ↦ x.1.2 (Subtype.ext h)⟩,
                        by
                          intro h
                          have hv : x.1.1.1 = .inr j := congrArg Subtype.val h
                          exact x.2 (Subtype.ext (Subtype.ext hv))⟩,
                       by
                         intro h
                         have hv : x.1.1.1 = .inl a := congrArg (fun t ↦ t.1.1) h
                         exact x.1.1.2 hv⟩
                    invFun := fun y ↦
                      ⟨⟨⟨y.1.1.1, by
                          intro h
                          exact y.2 (Subtype.ext (Subtype.ext h))⟩,
                        by
                          intro h
                          have hv : y.1.1.1 = .inr i := congrArg Subtype.val h
                          exact y.1.1.2 hv⟩,
                       by
                         intro h
                         have hv : y.1.1.1 = .inr j := congrArg (fun t ↦ t.1.1) h
                         exact y.1.2 (Subtype.ext hv)⟩
                    left_inv := fun _ ↦ rfl
                    right_inv := fun _ ↦ rfl
                    map_rel_iff' := by
                      intro x y
                      simp only [deleteVert_adj]
                      rfl }
                have htriple := gameVal_congr_iso e_triple
                  (w := fun x ↦ w x.1.1.1) (w' := fun y ↦ w y.1.1.1) (fun _ ↦ rfl)
                rw [htriple] at hdesig
                linarith
          | inl a =>
            cases u with
            | inl b =>
              -- Case 2: both `v = .inl a` and `u = .inl b` are centers (`b = otherCenter a`)
              have hba : b = otherCenter a :=
                (eq_or_eq_otherCenter a b).resolve_left (fun h ↦ huv (congrArg Sum.inl h))
              subst hba
              have hdiff := completeSplitTwo_star_diff_le (n := m + 2) (by omega) a w
              have hle : w (.inl (otherCenter a)) ≤ w (.inl a) := hvmax (.inl (otherCenter a))
              rw [abs_of_nonpos (by linarith)] at hdiff
              linarith
            | inr j =>
              -- Case 3: `v = .inl a` (center) and `u = .inr j` (independent)
              let c' := otherCenter a
              let G := completeSplitTwo (m + 2)
              let e_u := deleteVertCompleteSplitTwoIndepIso (m + 1) j
              -- In `G - u`, `v = .inl a` is feasible, giving `val(G - u) ≥ w v - val(G - u - v)`
              have hv_in_u : IsFeasibleMove (deleteVert G (.inr j)) (univFinset _)
                  ⟨.inl a, Sum.inl_ne_inr⟩ := by
                rw [isFeasibleMove_univ_iff_not_isCutVertex]
                · rw [← e_u.isCutVertex_iff]
                  exact completeSplitTwo_not_isCutVertex (m + 1) _
                · have : Nonempty {x : Fin 2 ⊕ Fin (m + 2) // x ≠ .inr j} :=
                    ⟨⟨.inl a, Sum.inl_ne_inr⟩⟩
                  refine ⟨fun x y ↦ ?_⟩
                  obtain ⟨p⟩ := (completeSplitTwo_connected (m + 1)).preconnected (e_u x) (e_u y)
                  exact ⟨(p.map e_u.symm.toHom).copy (e_u.symm_apply_apply x)
                    (e_u.symm_apply_apply y)⟩
              have hlow_u := le_gameVal_of_isFeasibleMove (w := fun x ↦ w x.1) hv_in_u
              -- Apply Lemma `lema:desig` to the star `G - v` (`= starGraph c'`) with leaf `u`
              have hdesig := gameVal_starGraph_add_deleteVert_le
                (⟨.inl c', fun h ↦ otherCenter_ne a (Sum.inl.inj h)⟩ :
                  {x : Fin 2 ⊕ Fin (m + 2) // x ≠ .inl a})
                (fun x ↦ w x.1) (wa := w (.inl a)) (fun x ↦ hvmax x.1)
                (l := ⟨.inr j, Sum.inr_ne_inl⟩)
                (fun h ↦ Sum.inr_ne_inl (congrArg Subtype.val h))
              rw [← deleteVert_completeSplitTwo_center_eq_starGraph] at hdesig
              have hcomm := gameVal_deleteVert_comm G w (u := .inr j) (v := .inl a) Sum.inr_ne_inl
              linarith
        · -- Subgame after greedy first move `v` is either a star or `CS_{(2, m + 1)}`
          cases v with
          | inl a =>
            rw [deleteVert_completeSplitTwo_center_eq_starGraph]
            exact isGreedyOptimal_starGraph _ _
          | inr k =>
            let e := deleteVertCompleteSplitTwoIndepIso (m + 1) k
            exact (isGreedyOptimal_congr_iso e
              (w' := fun y ↦ w (e.symm y).1) (fun x ↦ by simp)).mpr (ih_opt _)
    -- Step 2: Prove the pair-sum sandwich bounds for `n + 1` using `hopt_succ` and `ih`.
    refine ⟨hopt_succ, fun w u M hM ↦ ?_⟩
    let G := completeSplitTwo (n + 1)
    have huniv_ne : (univFinset (Fin 2 ⊕ Fin (n + 1))).Nonempty := ⟨.inl 0, mem_univFinset _⟩
    obtain ⟨z, -, hzmax⟩ := Finset.exists_max_image (univFinset (Fin 2 ⊕ Fin (n + 1))) w huniv_ne
    have hz_all : ∀ x, w x ≤ w z := fun x ↦ hzmax x (mem_univFinset x)
    have hz_greedy : IsGreedyMove G w (univFinset _) z :=
      IsGreedyMove.mk (completeSplitTwo_isFeasibleMove (n + 1) z) (fun x _ ↦ hz_all x)
    have hval_G : gameVal G w = w z - gameVal (deleteVert G z) (fun x ↦ w x.1) :=
      (hopt_succ w).gameVal_eq_of_isGreedyMove hz_greedy
    by_cases hzu : z = .inr u
    · -- Case A: `z = .inr u`
      subst hzu
      have huM : w (.inr u) ≤ M := hM (.inr u)
      constructor <;> linarith
    · -- `z ≠ .inr u`: so `z` is also a greedy first move in `G - u` (`≃g CS_{(2, n)}`)
      let e_u := deleteVertCompleteSplitTwoIndepIso n u
      have hopt_Gu : IsGreedyOptimal (deleteVert G (.inr u)) (fun x ↦ w x.1) :=
        (isGreedyOptimal_congr_iso e_u (w' := fun y ↦ w (e_u.symm y).1)
          (fun x ↦ by simp)).mpr (ih_opt _)
      have hz_in_Gu : IsFeasibleMove (deleteVert G (.inr u)) (univFinset _) ⟨z, hzu⟩ := by
        rw [isFeasibleMove_univ_iff_not_isCutVertex]
        · rw [← e_u.isCutVertex_iff]
          exact completeSplitTwo_not_isCutVertex n _
        · have : Nonempty {x : Fin 2 ⊕ Fin (n + 1) // x ≠ .inr u} := ⟨⟨.inl 0, Sum.inl_ne_inr⟩⟩
          refine ⟨fun x y ↦ ?_⟩
          obtain ⟨p⟩ := (completeSplitTwo_connected n).preconnected (e_u x) (e_u y)
          exact ⟨(p.map e_u.symm.toHom).copy (e_u.symm_apply_apply x) (e_u.symm_apply_apply y)⟩
      have hz_greedy_Gu : IsGreedyMove (deleteVert G (.inr u)) (fun x ↦ w x.1)
          (univFinset _) ⟨z, hzu⟩ :=
        IsGreedyMove.mk hz_in_Gu (fun x _ ↦ hz_all x.1)
      have hval_Gu : gameVal (deleteVert G (.inr u)) (fun x ↦ w x.1) =
          w z - gameVal (deleteVert (deleteVert G (.inr u)) ⟨z, hzu⟩) (fun x ↦ w x.1.1) :=
        hopt_Gu.gameVal_eq_of_isGreedyMove hz_greedy_Gu
      have hcomm := gameVal_deleteVert_comm G w (u := .inr u) (v := z) (Ne.symm hzu)
      have hzM : w z ≤ M := hM z
      cases z with
      | inl a =>
        -- Case B: `z = .inl a` is a center; `G - z` is a star
        let c' := otherCenter a
        have hdesig := gameVal_starGraph_add_deleteVert_le
          (⟨.inl c', fun h ↦ otherCenter_ne a (Sum.inl.inj h)⟩ :
            {x : Fin 2 ⊕ Fin (n + 1) // x ≠ .inl a})
          (fun x ↦ w x.1) (wa := w (.inl a)) (fun x ↦ hz_all x.1)
          (l := ⟨.inr u, Sum.inr_ne_inl⟩)
          (fun h ↦ Sum.inr_ne_inl (congrArg Subtype.val h))
        have hdual := le_gameVal_starGraph_add_deleteVert
          (⟨.inl c', fun h ↦ otherCenter_ne a (Sum.inl.inj h)⟩ :
            {x : Fin 2 ⊕ Fin (n + 1) // x ≠ .inl a})
          (fun x ↦ w x.1) (l := ⟨.inr u, Sum.inr_ne_inl⟩)
          (fun h ↦ Sum.inr_ne_inl (congrArg Subtype.val h))
        rw [← deleteVert_completeSplitTwo_center_eq_starGraph] at hdesig hdual
        constructor <;> linarith
      | inr j =>
        -- Case C: `z = .inr j` (`j ≠ u`) is another independent vertex; apply `ih_bounds`
        have hju : j ≠ u := fun h ↦ hzu (congrArg Sum.inr h)
        let e_z := deleteVertCompleteSplitTwoIndepIso n j
        let u' : Fin n := finEraseEquiv j ⟨u, hju.symm⟩
        let w_z : Fin 2 ⊕ Fin n → ℤ := fun x ↦ w (e_z.symm x).1
        have hw_z_le : ∀ x, w_z x ≤ w (.inr j) := fun x ↦ hz_all (e_z.symm x).1
        have ⟨hlo, hhi⟩ := ih_bounds w_z u' (w (.inr j)) hw_z_le
        have hval_Gz : gameVal (deleteVert G (.inr j)) (fun x ↦ w x.1) =
            gameVal (completeSplitTwo n) w_z :=
          gameVal_congr_iso e_z (fun x ↦ by simp [w_z])
        have hval_Gzu :
            gameVal (deleteVert (deleteVert G (.inr j))
              ⟨.inr u, fun h ↦ hju.symm (Sum.inr.inj h)⟩) (fun x ↦ w x.1.1) =
            gameVal (deleteVert (completeSplitTwo n) (.inr u')) (fun x ↦ w_z x.1) :=
          gameVal_deleteVert_congr e_z (fun x ↦ w x.1)
            ⟨.inr u, fun h ↦ hju.symm (Sum.inr.inj h)⟩
        have hw_zu' : w_z (.inr u') = w (.inr u) := by
          change w (e_z.symm (e_z ⟨.inr u, fun h ↦ hju.symm (Sum.inr.inj h)⟩)).1 = w (.inr u)
          rw [e_z.symm_apply_apply]
        rw [hw_zu', ← hval_Gz, ← hval_Gzu] at hlo hhi
        constructor <;> linarith

/-- **Theorem `teo:cs_gulosa`** (Optimality of the Greedy Strategy on `CS_{(2,n)}`):
for every `n : ℕ` (in particular every `n ≥ 1`), the greedy strategy is optimal on `CS_{(2,n)}`
in the Gold Grabbing game. -/
theorem isGreedyOptimal_completeSplitTwo (n : ℕ) (w : Fin 2 ⊕ Fin n → ℤ) :
    IsGreedyOptimal (completeSplitTwo n) w :=
  (completeSplitTwo_greedy_and_bounds n).1 w

/-- Pair-sum sandwich bounds for `CS_{(2,n)}`: for any independent vertex `u : Fin n` and any
global upper bound `M ≥ w`,
`w (.inr u) ≤ val(CS_{(2,n)}) + val(CS_{(2,n)} - u) ≤ 2 M - w (.inr u)`. -/
theorem completeSplitTwo_add_deleteVert_bounds (n : ℕ) (w : Fin 2 ⊕ Fin n → ℤ) (u : Fin n)
    {M : ℤ} (hM : ∀ v, w v ≤ M) :
    w (.inr u) ≤ gameVal (completeSplitTwo n) w +
        gameVal (deleteVert (completeSplitTwo n) (.inr u)) (fun x ↦ w x.1) ∧
      gameVal (completeSplitTwo n) w +
        gameVal (deleteVert (completeSplitTwo n) (.inr u)) (fun x ↦ w x.1) ≤
          2 * M - w (.inr u) :=
  (completeSplitTwo_greedy_and_bounds n).2 w u M hM

end MainTheorem

section CorollaryEvenOrder

/-- On a star with an odd number of leaves (even total vertices), `starValFormula ≥ 0`. -/
private theorem starValFormula_nonneg_of_odd {L : List ℤ} (hL : L.Pairwise (· ≥ ·))
    (hodd : Odd L.length) (wc : ℤ) :
    0 ≤ starValFormula wc L := by
  have hne : L ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hodd
    obtain ⟨r, hr⟩ := hodd
    omega
  rw [starValFormula_eq_altSum wc hne]
  have heven : Even (L.length - 1) := by
    obtain ⟨r, hr⟩ := hodd
    exact ⟨r, by omega⟩
  rw [heven.neg_one_pow, one_mul]
  have h0 := altSum_nonneg_of_even hL heven (Nat.sub_le _ _)
  have habs := abs_nonneg (L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)
    - wc)
  linarith

/-- On a star with an even number of leaves (odd total vertices) and all weights bounded by `M`,
`starValFormula wc L ≤ M`. -/
private theorem starValFormula_le_of_even {L : List ℤ} (hL : L.Pairwise (· ≥ ·))
    (heven : Even L.length) {wc M : ℤ} (hL_le : ∀ x ∈ L, x ≤ M) (hc_le : wc ≤ M) :
    starValFormula wc L ≤ M := by
  cases L with
  | nil =>
    simpa using hc_le
  | cons l₁ rest =>
    have hne : l₁ :: rest ≠ [] := List.cons_ne_nil l₁ rest
    rw [starValFormula_eq_altSum wc hne]
    have hodd : Odd ((l₁ :: rest).length - 1) := by
      obtain ⟨r, hr⟩ := heven
      simp only [List.length_cons] at hr ⊢
      exact ⟨r - 1, by omega⟩
    rw [hodd.neg_one_pow]
    have hle := altSum_le_head_of_odd hL hodd (Nat.sub_le _ _)
    have hl₁ : l₁ ≤ M := hL_le l₁ (List.mem_cons_self ..)
    have habs := abs_nonneg ((l₁ :: rest)[(l₁ :: rest).length - 1]'(by simp) - wc)
    linarith

/-- Auxiliary induction: for every `r : ℕ`, `0 ≤ gameVal (completeSplitTwo (2 * r)) w`. -/
private theorem gameVal_completeSplitTwo_two_mul_nonneg :
    ∀ (r : ℕ) (w : Fin 2 ⊕ Fin (2 * r) → ℤ), 0 ≤ gameVal (completeSplitTwo (2 * r)) w := by
  intro r
  induction r with
  | zero =>
    intro w
    rw [completeSplitTwo_zero_eq_top, gameVal_top_eq_altSum]
    have hcard : (univFinset (Fin 2 ⊕ Fin 0)).card = 2 := by
      rw [univFinset_eq_univ]
      decide
    rw [hcard]
    have hlen : 2 ≤ (sortedWeights (univFinset (Fin 2 ⊕ Fin 0)) w).length := by
      rw [sortedWeights_length, hcard]
    exact altSum_nonneg_of_even (sortedWeights_pairwise _ _) ⟨1, rfl⟩ hlen
  | succ r ih =>
    intro w
    let n := 2 * (r + 1)
    let G := completeSplitTwo n
    have huniv_ne : (univFinset (Fin 2 ⊕ Fin n)).Nonempty := ⟨.inl 0, mem_univFinset _⟩
    obtain ⟨v₁, -, hv₁max⟩ := Finset.exists_max_image (univFinset (Fin 2 ⊕ Fin n)) w huniv_ne
    have hv₁_all : ∀ x, w x ≤ w v₁ := fun x ↦ hv₁max x (mem_univFinset x)
    have hv₁_greedy : IsGreedyMove G w (univFinset _) v₁ :=
      IsGreedyMove.mk (completeSplitTwo_isFeasibleMove n v₁) (fun x _ ↦ hv₁_all x)
    have hval1 : gameVal G w = w v₁ - gameVal (deleteVert G v₁) (fun x ↦ w x.1) :=
      (isGreedyOptimal_completeSplitTwo n w).gameVal_eq_of_isGreedyMove hv₁_greedy
    cases v₁ with
    | inl a =>
      -- Alice takes center `a`: remaining graph is a star with `2 * (r + 1)` (even) leaves
      rw [hval1, deleteVert_completeSplitTwo_center_eq_starGraph, gameVal_starGraph_eq]
      set L := sortedWeights
        (eraseVert (univFinset {x : Fin 2 ⊕ Fin n // x ≠ .inl a})
          ⟨.inl (otherCenter a), fun h ↦ otherCenter_ne a (Sum.inl.inj h)⟩) (fun x ↦ w x.1)
      have hlen : L.length = n := by
        rw [sortedWeights_length, card_eraseVert_of_mem (mem_univFinset _)]
        have hcard : (univFinset {x : Fin 2 ⊕ Fin n // x ≠ .inl a}).card = n + 1 := by
          classical
          rw [univFinset_eq_univ, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_sum,
            Fintype.card_fin, Fintype.card_fin, Fintype.card_unique]
          omega
        omega
      have heven : Even L.length := ⟨r + 1, by omega⟩
      have hle := starValFormula_le_of_even (sortedWeights_pairwise _ _) heven
        (M := w (.inl a)) (fun x hx ↦ by
          obtain ⟨y, -, rfl⟩ := mem_sortedWeights.mp hx
          exact hv₁_all y.1)
        (hv₁_all (.inl (otherCenter a)))
      linarith
    | inr i =>
      -- Alice takes independent vertex `i`: remaining graph `≃g CS_{(2, 2r + 1)}`
      have hn_eq : n = (2 * r + 1) + 1 := by omega
      let e₁ := deleteVertCompleteSplitTwoIndepIso (2 * r + 1) (Fin.cast hn_eq i)
      let w₁ : Fin 2 ⊕ Fin (2 * r + 1) → ℤ := fun x ↦
        w (Sum.map id (Fin.cast hn_eq.symm) (e₁.symm x).1)
      -- Transfer to `completeSplitTwo (2 * r + 1)` via `Fin.cast`
      let ecast : completeSplitTwo n ≃g completeSplitTwo ((2 * r + 1) + 1) :=
        { toEquiv := Equiv.sumCongr (Equiv.refl (Fin 2)) (finCongr hn_eq)
          map_rel_iff' := by
            intro x y
            cases x <;> cases y <;> simp }
      let e_sub : deleteVert G (.inr i) ≃g completeSplitTwo (2 * r + 1) :=
        (deleteVertCongr ecast (.inr i)).trans e₁
      let w' : Fin 2 ⊕ Fin (2 * r + 1) → ℤ := fun x ↦ w (e_sub.symm x).1
      have hval_sub : gameVal (deleteVert G (.inr i)) (fun x ↦ w x.1) =
          gameVal (completeSplitTwo (2 * r + 1)) w' :=
        gameVal_congr_iso e_sub (fun x ↦ by simp [w'])
      have hw'_le : ∀ x, w' x ≤ w (.inr i) := fun x ↦ hv₁_all (e_sub.symm x).1
      -- Pick Bob's greedy move `v₂` in `completeSplitTwo (2 * r + 1)`
      have huniv2_ne : (univFinset (Fin 2 ⊕ Fin (2 * r + 1))).Nonempty := ⟨.inl 0, mem_univFinset _⟩
      obtain ⟨v₂, -, hv₂max⟩ := Finset.exists_max_image (univFinset (Fin 2 ⊕ Fin (2 * r + 1))) w'
        huniv2_ne
      have hv₂_all : ∀ x, w' x ≤ w' v₂ := fun x ↦ hv₂max x (mem_univFinset x)
      have hv₂_greedy : IsGreedyMove (completeSplitTwo (2 * r + 1)) w' (univFinset _) v₂ :=
        IsGreedyMove.mk (completeSplitTwo_isFeasibleMove (2 * r + 1) v₂) (fun x _ ↦ hv₂_all x)
      have hval2 : gameVal (completeSplitTwo (2 * r + 1)) w' =
          w' v₂ - gameVal (deleteVert (completeSplitTwo (2 * r + 1)) v₂) (fun x ↦ w' x.1) :=
        (isGreedyOptimal_completeSplitTwo (2 * r + 1) w').gameVal_eq_of_isGreedyMove hv₂_greedy
      have hv₂_le_v₁ : w' v₂ ≤ w (.inr i) := hw'_le v₂
      rw [hval1, hval_sub, hval2]
      cases v₂ with
      | inl a =>
        -- Bob takes center `a`: remaining star has `2 * r + 1` (odd) leaves, hence `val ≥ 0`
        rw [deleteVert_completeSplitTwo_center_eq_starGraph, gameVal_starGraph_eq]
        set L := sortedWeights
          (eraseVert (univFinset {x : Fin 2 ⊕ Fin (2 * r + 1) // x ≠ .inl a})
            ⟨.inl (otherCenter a), fun h ↦ otherCenter_ne a (Sum.inl.inj h)⟩) (fun x ↦ w' x.1)
        have hlen : L.length = 2 * r + 1 := by
          rw [sortedWeights_length, card_eraseVert_of_mem (mem_univFinset _)]
          have hcard : (univFinset {x : Fin 2 ⊕ Fin (2 * r + 1) // x ≠ .inl a}).card =
              (2 * r + 1) + 1 := by
            classical
            rw [univFinset_eq_univ, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_sum,
              Fintype.card_fin, Fintype.card_fin, Fintype.card_unique]
            omega
          omega
        have hnonneg := starValFormula_nonneg_of_odd (sortedWeights_pairwise _ _) ⟨r, hlen⟩
          (w' (.inl (otherCenter a)))
        linarith
      | inr j =>
        -- Bob takes independent vertex `j`: remaining graph `≃g CS_{(2, 2r)}`, apply IH
        let e₂ := deleteVertCompleteSplitTwoIndepIso (2 * r) j
        have hval_rest :
            gameVal (deleteVert (completeSplitTwo (2 * r + 1)) (.inr j)) (fun x ↦ w' x.1) =
            gameVal (completeSplitTwo (2 * r)) (fun x ↦ w' (e₂.symm x).1) :=
          gameVal_congr_iso e₂ (fun x ↦ by simp)
        have hih := ih (fun x ↦ w' (e₂.symm x).1)
        linarith

/-- **Corollary** (Section 3.3.3): if `|V(CS_{(2,n)})| = n + 2` is even, then
`val(CS_{(2,n)}) ≥ 0`. -/
theorem gameVal_completeSplitTwo_nonneg_of_even (n : ℕ)
    (heven : Even (Fintype.card (Fin 2 ⊕ Fin n))) (w : Fin 2 ⊕ Fin n → ℤ) :
    0 ≤ gameVal (completeSplitTwo n) w := by
  have hcard : Fintype.card (Fin 2 ⊕ Fin n) = 2 + n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨k, hk⟩ := heven
  have hn : n = 2 * (k - 1) := by omega
  subst hn
  exact gameVal_completeSplitTwo_two_mul_nonneg (k - 1) w

/-- **Corollary** (greedy payoff form): if `|V(CS_{(2,n)})| = n + 2` is even, then every greedy
play sequence yields a nonnegative payoff for Alice (`playValue w seq ≥ 0`), so Alice does not
lose with the greedy strategy. -/
theorem playValue_greedy_completeSplitTwo_nonneg_of_even (n : ℕ)
    (heven : Even (Fintype.card (Fin 2 ⊕ Fin n))) (w : Fin 2 ⊕ Fin n → ℤ)
    {seq : List (Fin 2 ⊕ Fin n)}
    (hseq : IsGreedyPlay (completeSplitTwo n) w (univFinset _) seq) :
    0 ≤ playValue w seq := by
  rw [(isGreedyOptimal_completeSplitTwo n w).playValue_eq hseq]
  exact gameVal_completeSplitTwo_nonneg_of_even n heven w

end CorollaryEvenOrder

end Papers.arxiv_2608_12053
