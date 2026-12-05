module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illia E. Rohozhkin, "Invariants of the
   Colored Braid Groupoid", arXiv:2606.20473, https://arxiv.org/abs/2606.20473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20473.LocalPatchHomotopy

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Caterpillar Patch Embeddings and Coloring Equivariance

This module proves that initial (`embInit`) and shifted (`embShift`) contiguous segments of the
standard caterpillar triangulation `stdBaseFlipTriangulation n` satisfy the chord-isolated patch
invariant `IsPatchState`, and establishes permutation equivariance (`IsPatchState.mapPerm`) under
strand colorings.
-/

public section

namespace Papers.arxiv_2606_20473

open CategoryTheory EuclideanGeometry

private lemma mk_congr {V : Type*} {a₁ b₁ c₁ a₂ b₂ c₂ : V}
    {h1 : a₁ ≠ b₁} {h2 : b₁ ≠ c₁} {h3 : c₁ ≠ a₁}
    {h1' : a₂ ≠ b₂} {h2' : b₂ ≠ c₂} {h3' : c₂ ≠ a₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    OrientedTriangle.mk a₁ b₁ c₁ h1 h2 h3 = OrientedTriangle.mk a₂ b₂ c₂ h1' h2' h3' := by
  subst ha hb hc; rfl

/-! ### 3. Initial and Shifted Caterpillar Patch Embeddings -/

/-- Underlying map of the initial `k`-strand patch embedding `Fin (k + 3) ↪ Fin (n + 3)`. -/
@[expose] def embInitFun (n k : ℕ) (hk : k ≤ n) (x : Fin (k + 3)) : Fin (n + 3) :=
  if x.1 = 0 then 0
  else if x.1 = 1 then 1
  else if x.1 = 2 then vChain n ⟨k, by omega⟩
  else vChain n ⟨x.1 - 3, by omega⟩

theorem embInitFun_def (n k : ℕ) (hk : k ≤ n) (x : Fin (k + 3)) :
    embInitFun n k hk x =
      if x.1 = 0 then 0
      else if x.1 = 1 then 1
      else if x.1 = 2 then vChain n ⟨k, by omega⟩
      else vChain n ⟨x.1 - 3, by omega⟩ := rfl

theorem embInitFun_injective (n k : ℕ) (hk : k ≤ n) :
    Function.Injective (embInitFun n k hk) := by
  intro x y hxy
  unfold embInitFun at hxy
  split_ifs at hxy with hx0 hx1 hx2 hy0 hy1 hy2 hy0 hy1 hy2 hy0 hy1 hy2 hy0 hy1 hy2
  · exact Fin.ext (by omega)
  · exact absurd hxy (zero_ne_one_fin n)
  · exact absurd hxy.symm (vChain_ne_zero n _)
  · exact absurd hxy.symm (vChain_ne_zero n _)
  · exact absurd hxy.symm (zero_ne_one_fin n)
  · exact Fin.ext (by omega)
  · exact absurd hxy.symm (vChain_ne_one n _)
  · exact absurd hxy.symm (vChain_ne_one n _)
  · exact absurd hxy (vChain_ne_zero n _)
  · exact absurd hxy (vChain_ne_one n _)
  · exact Fin.ext (by omega)
  · have hi := congrArg Fin.val (vChain_injective n hxy); dsimp at hi; omega
  · exact absurd hxy (vChain_ne_zero n _)
  · exact absurd hxy (vChain_ne_one n _)
  · have hi := congrArg Fin.val (vChain_injective n hxy); dsimp at hi; omega
  · have hi := congrArg Fin.val (vChain_injective n hxy); dsimp at hi; exact Fin.ext (by omega)

/-- Initial `k`-strand patch embedding `Fin (k + 3) ↪ Fin (n + 3)` (`k ≤ n`). -/
@[expose] def embInit (n k : ℕ) (hk : k ≤ n) : Fin (k + 3) ↪ Fin (n + 3) :=
  ⟨embInitFun n k hk, embInitFun_injective n k hk⟩

@[simp] theorem embInit_zero (n k : ℕ) (hk : k ≤ n) : embInit n k hk 0 = 0 := rfl

@[simp] theorem embInit_one (n k : ℕ) (hk : k ≤ n) : embInit n k hk 1 = 1 := by
  change embInitFun n k hk 1 = 1
  unfold embInitFun; simp

theorem embInit_vChain (n k : ℕ) (hk : k ≤ n) (j : Fin (k + 1)) :
    embInit n k hk (vChain k j) = vChain n ⟨j.1, by omega⟩ := by
  change embInitFun n k hk (vChain k j) = _
  dsimp only [embInitFun, vChain_def]
  by_cases hj : j.1 < k
  · simp only [hj, ↓reduceDIte]
    have h0 : j.1 + 3 ≠ 0 := by omega
    have h1 : j.1 + 3 ≠ 1 := by omega
    have h2 : j.1 + 3 ≠ 2 := by omega
    simp only [h0, h1, h2, ↓reduceIte]
    have hjn : j.1 < n := by omega
    have hsub : j.1 + 3 - 3 < n := by omega
    simp only [hsub, hjn, ↓reduceDIte, Fin.ext_iff]
    omega
  · have hjeq : j.1 = k := by omega
    simp only [hj, ↓reduceDIte]
    simp [hjeq]

/-- Forbidden boundary chords of `embInit`: `(0, 1), (0, 2), (1, 2)`. -/
@[expose] def forbInit (k : ℕ) : List (Fin (k + 3) × Fin (k + 3)) :=
  [(0, 1), (0, ⟨2, by omega⟩), (1, ⟨2, by omega⟩)]

/-- Local initial patch triangles on `Fin (k + 3)` (`2k + 1` triangles). -/
@[expose] def initPatchTris (k : ℕ) : List (PatchTri (k + 3)) :=
  normTri 0 1 (vChain k 0) ::
    (List.finRange k).flatMap fun j ↦
      [normTri 0 (vChain k j.castSucc) (vChain k j.succ),
       normTri 1 (vChain k j.succ) (vChain k j.castSucc)]

/-- Boolean membership predicate for complement triangles outside `embInit n k hk`. -/
@[expose] def initRestPred (n k : ℕ) : StdTriIdx n → Bool
  | .inl () => false
  | .inr (.inl j) => decide (k ≤ j.1)
  | .inr (.inr j) => decide (k ≤ j.1)

theorem initRestPred_inl (n k : ℕ) : initRestPred n k (.inl ()) = false := rfl
theorem initRestPred_inr_inl (n k : ℕ) (j : Fin n) :
    initRestPred n k (.inr (.inl j)) = decide (k ≤ j.1) := rfl
theorem initRestPred_inr_inr (n k : ℕ) (j : Fin n) :
    initRestPred n k (.inr (.inr j)) = decide (k ≤ j.1) := rfl

/-- Complement triangle set outside `embInit n k hk` inside `stdBaseFlipTriangulation n`. -/
@[expose] def initRestTris (n k : ℕ) : Finset (OrientedTriangle (Fin (n + 3))) :=
  ((Finset.univ : Finset (StdTriIdx n)).filter
    fun idx ↦ initRestPred n k idx = true).map ⟨stdBaseTriAt n, stdBaseTriAt_injective n⟩

theorem initRestTris_def (n k : ℕ) :
    initRestTris n k =
      ((Finset.univ : Finset (StdTriIdx n)).filter
        fun idx ↦ initRestPred n k idx = true).map ⟨stdBaseTriAt n, stdBaseTriAt_injective n⟩ := rfl

private lemma liftNormTri_initPatchTris_iff (n k : ℕ) (hk : k ≤ n)
    (t : OrientedTriangle (Fin (n + 3))) :
    (∃ p ∈ initPatchTris k, liftNormTri (embInit n k hk) p = some t) ↔
      ∃ idx : StdTriIdx n,
        (match idx with
          | .inl () => true
          | .inr (.inl j) => decide (j.1 < k)
          | .inr (.inr j) => decide (j.1 < k)) = true ∧
        stdBaseTriAt n idx = t := by
  have hl0 : liftNormTri (embInit n k hk) (normTri 0 1 (vChain k 0)) =
      some (stdBaseTriAt n (.inl ())) := by
    rw [liftNormTri_normTri _ (zero_ne_one_fin k) (vChain_ne_one k 0).symm (vChain_ne_zero k 0)]
    congr 1
    simp only [embInit_zero, embInit_one, stdBaseTriAt_inl]
    have hv := embInit_vChain n k hk 0
    have h0 : (⟨(0 : Fin (k + 1)).1, by omega⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0] at hv
    exact mk_congr rfl rfl hv
  have hlj1 : ∀ j : Fin k,
      liftNormTri (embInit n k hk) (normTri 0 (vChain k j.castSucc) (vChain k j.succ)) =
        some (stdBaseTriAt n (.inr (.inl ⟨j.1, by omega⟩))) := fun j ↦ by
    rw [liftNormTri_normTri _ (vChain_ne_zero k _).symm
      ((vChain_injective k).ne (fin_castSucc_ne_succ j)) (vChain_ne_zero k _)]
    congr 1
    have hv1 := embInit_vChain n k hk j.castSucc
    have hv2 := embInit_vChain n k hk j.succ
    simp only [embInit_zero, stdBaseTriAt_inr_inl]
    exact mk_congr rfl hv1 hv2
  have hlj2 : ∀ j : Fin k,
      liftNormTri (embInit n k hk) (normTri 1 (vChain k j.succ) (vChain k j.castSucc)) =
        some (stdBaseTriAt n (.inr (.inr ⟨j.1, by omega⟩))) := fun j ↦ by
    rw [liftNormTri_normTri _ (vChain_ne_one k _).symm
      ((vChain_injective k).ne (fin_castSucc_ne_succ j).symm) (vChain_ne_one k _)]
    congr 1
    have hv1 := embInit_vChain n k hk j.succ
    have hv2 := embInit_vChain n k hk j.castSucc
    simp only [embInit_one, stdBaseTriAt_inr_inr]
    exact mk_congr rfl hv1 hv2
  constructor
  · rintro ⟨p, hp, hlp⟩
    simp only [initPatchTris, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hp
    rcases hp with rfl | ⟨j, rfl | rfl | hnil⟩
    · exact ⟨.inl (), rfl, Option.some.inj (hl0.symm.trans hlp)⟩
    · exact ⟨.inr (.inl ⟨j.1, by omega⟩), decide_eq_true j.2,
        Option.some.inj ((hlj1 j).symm.trans hlp)⟩
    · exact ⟨.inr (.inr ⟨j.1, by omega⟩), decide_eq_true j.2,
        Option.some.inj ((hlj2 j).symm.trans hlp)⟩
    · nomatch hnil
  · rintro ⟨idx, hlt, rfl⟩
    rcases idx with ⟨⟩ | j | j
    · exact ⟨_, List.mem_cons_self, hl0⟩
    · simp only [decide_eq_true_eq] at hlt
      let jk : Fin k := ⟨j.1, hlt⟩
      refine ⟨normTri 0 (vChain k jk.castSucc) (vChain k jk.succ),
        List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨jk, List.mem_finRange jk, List.Mem.head _⟩), ?_⟩
      exact hlj1 jk
    · simp only [decide_eq_true_eq] at hlt
      let jk : Fin k := ⟨j.1, hlt⟩
      refine ⟨normTri 1 (vChain k jk.succ) (vChain k jk.castSucc),
        List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨jk, List.mem_finRange jk, List.Mem.tail _ (List.Mem.head _)⟩), ?_⟩
      exact hlj2 jk

private lemma forbHas_symm {m : ℕ} {a b : Fin m} {forb : List (Fin m × Fin m)}
    (h : forbHas a b forb = true) : forbHas b a forb = true := by
  have heq : forbHas a b forb = forbHas b a forb := by
    rw [forbHas_def, forbHas_def]; congr 1; funext e; exact Bool.or_comm _ _
  rwa [← heq]

private lemma patchTriHasEdge_symm {m : ℕ} {p : PatchTri m} {a b : Fin m} :
    patchTriHasEdge p a b = true → patchTriHasEdge p b a = true := by
  simp only [patchTriHasEdge_def, Bool.or_eq_true, Bool.and_eq_true]
  rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨h2, h1⟩))
  · exact Or.inl (Or.inl (Or.inl ⟨h2, h1⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨h2, h1⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨h2, h1⟩))
  · exact Or.inr (Or.inr ⟨h2, h1⟩)
  · exact Or.inr (Or.inl ⟨h2, h1⟩)

/-- `embInit n k hk` satisfies `IsPatchState` on `stdBaseFlipTriangulation n`. -/
theorem embInit_isPatchState (n k : ℕ) (hk : k ≤ n) :
    IsPatchState (embInit n k hk) (forbInit k) (initRestTris n k)
      (initPatchTris k) (stdBaseFlipTriangulation n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [initPatchTris, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hp
    rcases hp with rfl | ⟨j, rfl | rfl | hnil⟩
    · exact isNormTri_normTri (zero_ne_one_fin k) (vChain_ne_one k 0).symm (vChain_ne_zero k 0)
    · exact isNormTri_normTri (vChain_ne_zero k _).symm
        ((vChain_injective k).ne (fin_castSucc_ne_succ j)) (vChain_ne_zero k _)
    · exact isNormTri_normTri (vChain_ne_one k _).symm
        ((vChain_injective k).ne (fin_castSucc_ne_succ j).symm) (vChain_ne_one k _)
    · nomatch hnil
  · intro t
    rw [liftNormTri_initPatchTris_iff]
    simp only [stdBaseFlipTriangulation_tri, stdBaseStrictTriangulation_tris, initRestTris,
      Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨idx, rfl⟩
      rcases idx with ⟨⟩ | j | j
      · exact Or.inr ⟨.inl (), rfl, rfl⟩
      · by_cases hj : k ≤ j.1
        · exact Or.inl ⟨.inr (.inl j), decide_eq_true hj, rfl⟩
        · exact Or.inr ⟨.inr (.inl j), decide_eq_true (by omega), rfl⟩
      · by_cases hj : k ≤ j.1
        · exact Or.inl ⟨.inr (.inr j), decide_eq_true hj, rfl⟩
        · exact Or.inr ⟨.inr (.inr j), decide_eq_true (by omega), rfl⟩
    · rintro (⟨idx, _, rfl⟩ | ⟨idx, _, rfl⟩) <;> exact ⟨idx, rfl⟩
  · intro t hr p hp hlp
    have hex : ∃ p' ∈ initPatchTris k, liftNormTri (embInit n k hk) p' = some t := ⟨p, hp, hlp⟩
    obtain ⟨idx₂, hlt, heq₂⟩ := (liftNormTri_initPatchTris_iff n k hk t).mp hex
    simp only [initRestTris, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hr
    obtain ⟨idx₁, hge, heq₁⟩ := hr
    have hidx := stdBaseTriAt_injective n (heq₁.trans heq₂.symm)
    subst hidx
    rcases idx₁ with ⟨⟩ | j | j <;> simp only [initRestPred, decide_eq_true_eq] at hge hlt
    · nomatch hge
    · omega
    · omega
  · intro x y hxy he
    simp only [stdBaseFlipTriangulation_tri, stdBaseStrictTriangulation_edges, Finset.mem_map,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at he
    obtain ⟨eidx, heq⟩ := he
    have from_vChain : ∀ {z : Fin (k + 3)} {r : Fin (n + 1)},
        embInit n k hk z = vChain n r →
          ∃ r₀ : Fin (k + 1), r.1 = r₀.1 ∧ z = vChain k r₀ := by
      intro z r hzr
      change embInitFun n k hk z = vChain n r at hzr
      unfold embInitFun at hzr
      split_ifs at hzr with hz0 hz1 hz2
      · exact absurd hzr.symm (vChain_ne_zero n r)
      · exact absurd hzr.symm (vChain_ne_one n r)
      · have hr_eq := congrArg Fin.val (vChain_injective n hzr.symm)
        dsimp only at hr_eq
        refine ⟨Fin.last k, hr_eq, ?_⟩
        rw [vChain_last]; exact Fin.ext hz2
      · have hr_eq := congrArg Fin.val (vChain_injective n hzr.symm)
        dsimp only at hr_eq
        refine ⟨⟨z.1 - 3, by omega⟩, hr_eq, ?_⟩
        rw [vChain_def]
        have hlt : z.1 - 3 < k := by omega
        simp only [hlt, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)
    have sym_pair : ∀ {a b : Fin (k + 3)},
        (forbHas a b (forbInit k) = true ∨
          ∃ p ∈ initPatchTris k, patchTriHasEdge p a b = true) →
        (forbHas b a (forbInit k) = true ∨
          ∃ p ∈ initPatchTris k, patchTriHasEdge p b a = true) :=
      fun h ↦ h.elim (Or.inl ∘ forbHas_symm)
        (fun ⟨p, hp, he⟩ ↦ Or.inr ⟨p, hp, patchTriHasEdge_symm he⟩)
    rcases eidx with ⟨⟩ | r | r | j
    · rw [stdBaseEdgeAt_inl] at heq
      rcases Sym2.eq_iff.mp heq.symm with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have rx := (embInit n k hk).injective (hx.trans (embInit_zero n k hk).symm)
        have ry := (embInit n k hk).injective (hy.trans (embInit_one n k hk).symm)
        subst rx ry; left; simp [forbInit, forbHas_def]
      · have rx := (embInit n k hk).injective (hx.trans (embInit_one n k hk).symm)
        have ry := (embInit n k hk).injective (hy.trans (embInit_zero n k hk).symm)
        subst rx ry; left; simp [forbInit, forbHas_def]
    · dsimp only [stdBaseEdgeAt_inr_inl] at heq
      suffices hdir : ∀ a b : Fin (k + 3),
          embInit n k hk a = 0 → embInit n k hk b = vChain n r →
          forbHas a b (forbInit k) = true ∨
            ∃ p ∈ initPatchTris k, patchTriHasEdge p a b = true by
        rcases Sym2.eq_iff.mp heq.symm with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hdir x y hx hy
        · exact sym_pair (hdir y x hy hx)
      intro a b ha hb
      have ra := (embInit n k hk).injective (ha.trans (embInit_zero n k hk).symm)
      subst ra
      obtain ⟨r₀, _, rfl⟩ := from_vChain hb
      by_cases hrk : r₀.1 = k
      · have hr_last : r₀ = Fin.last k := Fin.ext hrk
        rw [hr_last, vChain_last]; left; simp [forbInit, forbHas_def]
      · right
        let jk : Fin k := ⟨r₀.1, by omega⟩
        have hr_cs : r₀ = jk.castSucc := Fin.ext rfl
        rw [hr_cs]
        refine ⟨normTri 0 (vChain k jk.castSucc) (vChain k jk.succ),
          List.mem_cons_of_mem _ (List.mem_flatMap.mpr
            ⟨jk, List.mem_finRange jk, List.Mem.head _⟩), ?_⟩
        rw [patchTriHasEdge_normTri (embInit n k hk) (vChain_ne_zero k _).symm
          ((vChain_injective k).ne (fin_castSucc_ne_succ jk)) (vChain_ne_zero k _)]
        exact Or.inl rfl
    · dsimp only [stdBaseEdgeAt_inr_inr_inl] at heq
      suffices hdir : ∀ a b : Fin (k + 3),
          embInit n k hk a = 1 → embInit n k hk b = vChain n r →
          forbHas a b (forbInit k) = true ∨
            ∃ p ∈ initPatchTris k, patchTriHasEdge p a b = true by
        rcases Sym2.eq_iff.mp heq.symm with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hdir x y hx hy
        · exact sym_pair (hdir y x hy hx)
      intro a b ha hb
      have ra := (embInit n k hk).injective (ha.trans (embInit_one n k hk).symm)
      subst ra
      obtain ⟨r₀, _, rfl⟩ := from_vChain hb
      by_cases hrk : r₀.1 = k
      · have hr_last : r₀ = Fin.last k := Fin.ext hrk
        rw [hr_last, vChain_last]; left; simp [forbInit, forbHas_def]
      · right
        let jk : Fin k := ⟨r₀.1, by omega⟩
        have hr_cs : r₀ = jk.castSucc := Fin.ext rfl
        rw [hr_cs]
        refine ⟨normTri 1 (vChain k jk.succ) (vChain k jk.castSucc),
          List.mem_cons_of_mem _ (List.mem_flatMap.mpr
            ⟨jk, List.mem_finRange jk, List.Mem.tail _ (List.Mem.head _)⟩), ?_⟩
        rw [patchTriHasEdge_normTri (embInit n k hk) (vChain_ne_one k _).symm
          ((vChain_injective k).ne (fin_castSucc_ne_succ jk).symm) (vChain_ne_one k _)]
        exact Or.inr (Or.inr Sym2.eq_swap)
    · dsimp only [stdBaseEdgeAt_inr_inr_inr] at heq
      suffices hdir : ∀ a b : Fin (k + 3),
          embInit n k hk a = vChain n j.castSucc → embInit n k hk b = vChain n j.succ →
          forbHas a b (forbInit k) = true ∨
            ∃ p ∈ initPatchTris k, patchTriHasEdge p a b = true by
        rcases Sym2.eq_iff.mp heq.symm with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hdir x y hx hy
        · exact sym_pair (hdir y x hy hx)
      intro a b ha hb
      obtain ⟨r₀, hr₀, rfl⟩ := from_vChain ha
      obtain ⟨r₁, hr₁, rfl⟩ := from_vChain hb
      simp only [Fin.val_castSucc, Fin.val_succ] at hr₀ hr₁
      let jk : Fin k := ⟨j.1, by omega⟩
      have he0 : r₀ = jk.castSucc := Fin.ext hr₀.symm
      have he1 : r₁ = jk.succ := Fin.ext hr₁.symm
      rw [he0, he1]; right
      refine ⟨normTri 0 (vChain k jk.castSucc) (vChain k jk.succ),
        List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨jk, List.mem_finRange jk, List.Mem.head _⟩), ?_⟩
      rw [patchTriHasEdge_normTri (embInit n k hk) (vChain_ne_zero k _).symm
        ((vChain_injective k).ne (fin_castSucc_ne_succ jk)) (vChain_ne_zero k _)]
      exact Or.inr (Or.inl rfl)

/-- Underlying map of the shifted `k`-strand patch embedding `Fin (k + 4) ↪ Fin (n + 3)`. -/
@[expose] def embShiftFun (n r k : ℕ) (hr : 1 ≤ r) (hrk : r + k ≤ n)
    (x : Fin (k + 4)) : Fin (n + 3) :=
  if x.1 = 0 then 0
  else if x.1 = 1 then 1
  else if x.1 = 2 then vChain n ⟨r + k, by omega⟩
  else vChain n ⟨r - 1 + (x.1 - 3), by omega⟩

theorem embShiftFun_def (n r k : ℕ) (hr : 1 ≤ r) (hrk : r + k ≤ n)
    (x : Fin (k + 4)) :
    embShiftFun n r k hr hrk x =
      if x.1 = 0 then 0
      else if x.1 = 1 then 1
      else if x.1 = 2 then vChain n ⟨r + k, by omega⟩
      else vChain n ⟨r - 1 + (x.1 - 3), by omega⟩ := rfl

theorem embShiftFun_injective (n r k : ℕ) (hr : 1 ≤ r) (hrk : r + k ≤ n) :
    Function.Injective (embShiftFun n r k hr hrk) := by
  intro x y hxy
  unfold embShiftFun at hxy
  split_ifs at hxy with hx0 hx1 hx2 hy0 hy1 hy2 hy0 hy1 hy2 hy0 hy1 hy2 hy0 hy1 hy2
  · exact Fin.ext (by omega)
  · exact absurd hxy (zero_ne_one_fin n)
  · exact absurd hxy.symm (vChain_ne_zero n _)
  · exact absurd hxy.symm (vChain_ne_zero n _)
  · exact absurd hxy.symm (zero_ne_one_fin n)
  · exact Fin.ext (by omega)
  · exact absurd hxy.symm (vChain_ne_one n _)
  · exact absurd hxy.symm (vChain_ne_one n _)
  · exact absurd hxy (vChain_ne_zero n _)
  · exact absurd hxy (vChain_ne_one n _)
  · exact Fin.ext (by omega)
  · have hi := congrArg Fin.val (vChain_injective n hxy); dsimp at hi; omega
  · exact absurd hxy (vChain_ne_zero n _)
  · exact absurd hxy (vChain_ne_one n _)
  · have hi := congrArg Fin.val (vChain_injective n hxy); dsimp at hi; omega
  · have hi := congrArg Fin.val (vChain_injective n hxy); dsimp at hi; exact Fin.ext (by omega)

/-- Shifted `k`-strand patch embedding `Fin (k + 4) ↪ Fin (n + 3)` (`1 ≤ r`, `r + k ≤ n`). -/
@[expose] def embShift (n r k : ℕ) (hr : 1 ≤ r) (hrk : r + k ≤ n) :
    Fin (k + 4) ↪ Fin (n + 3) :=
  ⟨embShiftFun n r k hr hrk, embShiftFun_injective n r k hr hrk⟩

@[simp] theorem embShift_zero (n r k : ℕ) (hr : 1 ≤ r) (hrk : r + k ≤ n) :
    embShift n r k hr hrk 0 = 0 := rfl

@[simp] theorem embShift_one (n r k : ℕ) (hr : 1 ≤ r) (hrk : r + k ≤ n) :
    embShift n r k hr hrk 1 = 1 := by
  change embShiftFun n r k hr hrk 1 = 1
  unfold embShiftFun; simp

theorem embShift_vChain (n r k : ℕ) (hr : 1 ≤ r) (hrk : r + k ≤ n) (s : Fin (k + 2)) :
    embShift n r k hr hrk (vChain (k + 1) s) = vChain n ⟨r - 1 + s.1, by omega⟩ := by
  change embShiftFun n r k hr hrk (vChain (k + 1) s) = _
  dsimp only [embShiftFun, vChain_def]
  by_cases hs : s.1 < k + 1
  · simp only [hs, ↓reduceDIte]
    have h0 : s.1 + 3 ≠ 0 := by omega
    have h1 : s.1 + 3 ≠ 1 := by omega
    have h2 : s.1 + 3 ≠ 2 := by omega
    simp only [h0, h1, h2, ↓reduceIte]
    have ha : r - 1 + (s.1 + 3 - 3) < n := by omega
    have hb : r - 1 + s.1 < n := by omega
    simp only [ha, hb, ↓reduceDIte, Fin.ext_iff]
    omega
  · have hseq : s.1 = k + 1 := by omega
    simp only [hs, ↓reduceDIte]
    simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have hrk_eq : r - 1 + s.1 = r + k := by omega
    simp [hrk_eq]

/-- Forbidden boundary chords of `embShift`: `(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)`. -/
@[expose] def forbShift (k : ℕ) : List (Fin (k + 4) × Fin (k + 4)) :=
  [(0, 1), (0, ⟨2, by omega⟩), (1, ⟨2, by omega⟩),
   (0, ⟨3, by omega⟩), (1, ⟨3, by omega⟩)]

/-- Local shifted patch triangles on `Fin (k + 4)` (`2k + 2` triangles, without cap `(0, 1, 3)`). -/
@[expose] def shiftPatchTris (k : ℕ) : List (PatchTri (k + 4)) :=
  (List.finRange (k + 1)).flatMap fun s ↦
    [normTri 0 (vChain (k + 1) s.castSucc) (vChain (k + 1) s.succ),
     normTri 1 (vChain (k + 1) s.succ) (vChain (k + 1) s.castSucc)]

/-- Boolean membership predicate for complement triangles outside `embShift n r k hr hrk`. -/
@[expose] def shiftRestPred (n r k : ℕ) : StdTriIdx n → Bool
  | .inl () => true
  | .inr (.inl j) => decide (j.1 < r - 1 ∨ r + k ≤ j.1)
  | .inr (.inr j) => decide (j.1 < r - 1 ∨ r + k ≤ j.1)

theorem shiftRestPred_inl (n r k : ℕ) : shiftRestPred n r k (.inl ()) = true := rfl
theorem shiftRestPred_inr_inl (n r k : ℕ) (j : Fin n) :
    shiftRestPred n r k (.inr (.inl j)) = decide (j.1 < r - 1 ∨ r + k ≤ j.1) := rfl
theorem shiftRestPred_inr_inr (n r k : ℕ) (j : Fin n) :
    shiftRestPred n r k (.inr (.inr j)) = decide (j.1 < r - 1 ∨ r + k ≤ j.1) := rfl

/-- Complement triangle set outside `embShift n r k hr hrk` inside `stdBaseFlipTriangulation n`. -/
@[expose] def shiftRestTris (n r k : ℕ) : Finset (OrientedTriangle (Fin (n + 3))) :=
  ((Finset.univ : Finset (StdTriIdx n)).filter
    fun idx ↦ shiftRestPred n r k idx = true).map
      ⟨stdBaseTriAt n, stdBaseTriAt_injective n⟩

theorem shiftRestTris_def (n r k : ℕ) :
    shiftRestTris n r k =
      ((Finset.univ : Finset (StdTriIdx n)).filter
        fun idx ↦ shiftRestPred n r k idx = true).map
          ⟨stdBaseTriAt n, stdBaseTriAt_injective n⟩ := rfl

private lemma liftNormTri_shiftPatchTris_iff (n r k : ℕ) (hr : 1 ≤ r) (hrk : r + k ≤ n)
    (t : OrientedTriangle (Fin (n + 3))) :
    (∃ p ∈ shiftPatchTris k, liftNormTri (embShift n r k hr hrk) p = some t) ↔
      ∃ idx : StdTriIdx n,
        (match idx with
          | .inl () => false
          | .inr (.inl j) => decide (r - 1 ≤ j.1 ∧ j.1 < r + k)
          | .inr (.inr j) => decide (r - 1 ≤ j.1 ∧ j.1 < r + k)) = true ∧
        stdBaseTriAt n idx = t := by
  have hls1 : ∀ s : Fin (k + 1),
      liftNormTri (embShift n r k hr hrk)
        (normTri 0 (vChain (k + 1) s.castSucc) (vChain (k + 1) s.succ)) =
        some (stdBaseTriAt n (.inr (.inl ⟨r - 1 + s.1, by omega⟩))) := fun s ↦ by
    rw [liftNormTri_normTri _ (vChain_ne_zero (k + 1) _).symm
      ((vChain_injective (k + 1)).ne (fin_castSucc_ne_succ s)) (vChain_ne_zero (k + 1) _)]
    congr 1
    have hv1 := embShift_vChain n r k hr hrk s.castSucc
    have hv2 := embShift_vChain n r k hr hrk s.succ
    have he2 : (⟨r - 1 + s.succ.1, by omega⟩ : Fin (n + 1)) =
        (⟨r - 1 + s.1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
    rw [he2] at hv2
    simp only [embShift_zero, stdBaseTriAt_inr_inl]
    exact mk_congr rfl hv1 hv2
  have hls2 : ∀ s : Fin (k + 1),
      liftNormTri (embShift n r k hr hrk)
        (normTri 1 (vChain (k + 1) s.succ) (vChain (k + 1) s.castSucc)) =
        some (stdBaseTriAt n (.inr (.inr ⟨r - 1 + s.1, by omega⟩))) := fun s ↦ by
    rw [liftNormTri_normTri _ (vChain_ne_one (k + 1) _).symm
      ((vChain_injective (k + 1)).ne (fin_castSucc_ne_succ s).symm) (vChain_ne_one (k + 1) _)]
    congr 1
    have hv1 := embShift_vChain n r k hr hrk s.succ
    have hv2 := embShift_vChain n r k hr hrk s.castSucc
    have he1 : (⟨r - 1 + s.succ.1, by omega⟩ : Fin (n + 1)) =
        (⟨r - 1 + s.1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
    rw [he1] at hv1
    simp only [embShift_one, stdBaseTriAt_inr_inr]
    exact mk_congr rfl hv1 hv2
  constructor
  · rintro ⟨p, hp, hlp⟩
    simp only [shiftPatchTris, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons] at hp
    obtain ⟨s, rfl | rfl | hnil⟩ := hp
    · exact ⟨.inr (.inl ⟨r - 1 + s.1, by omega⟩),
        by dsimp only; exact decide_eq_true ⟨by omega, by omega⟩,
        Option.some.inj ((hls1 s).symm.trans hlp)⟩
    · exact ⟨.inr (.inr ⟨r - 1 + s.1, by omega⟩),
        by dsimp only; exact decide_eq_true ⟨by omega, by omega⟩,
        Option.some.inj ((hls2 s).symm.trans hlp)⟩
    · nomatch hnil
  · rintro ⟨idx, hcond, rfl⟩
    rcases idx with ⟨⟩ | j | j
    · nomatch hcond
    · simp only [decide_eq_true_eq] at hcond
      let s : Fin (k + 1) := ⟨j.1 - (r - 1), by omega⟩
      have hjs : (⟨r - 1 + s.1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [s]; omega)
      refine ⟨_, List.mem_flatMap.mpr ⟨s, List.mem_finRange s, List.Mem.head _⟩, ?_⟩
      rw [hls1 s, hjs]
    · simp only [decide_eq_true_eq] at hcond
      let s : Fin (k + 1) := ⟨j.1 - (r - 1), by omega⟩
      have hjs : (⟨r - 1 + s.1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [s]; omega)
      refine ⟨_, List.mem_flatMap.mpr
        ⟨s, List.mem_finRange s, List.Mem.tail _ (List.Mem.head _)⟩, ?_⟩
      rw [hls2 s, hjs]

/-- `embShift n r k hr hrk` satisfies `IsPatchState` on `stdBaseFlipTriangulation n`. -/
theorem embShift_isPatchState (n r k : ℕ) (hr : 1 ≤ r) (hrk : r + k ≤ n) :
    IsPatchState (embShift n r k hr hrk) (forbShift k) (shiftRestTris n r k)
      (shiftPatchTris k) (stdBaseFlipTriangulation n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [shiftPatchTris, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons] at hp
    obtain ⟨s, rfl | rfl | hnil⟩ := hp
    · exact isNormTri_normTri (vChain_ne_zero (k + 1) _).symm
        ((vChain_injective (k + 1)).ne (fin_castSucc_ne_succ s)) (vChain_ne_zero (k + 1) _)
    · exact isNormTri_normTri (vChain_ne_one (k + 1) _).symm
        ((vChain_injective (k + 1)).ne (fin_castSucc_ne_succ s).symm) (vChain_ne_one (k + 1) _)
    · nomatch hnil
  · intro t
    rw [liftNormTri_shiftPatchTris_iff]
    simp only [stdBaseFlipTriangulation_tri, stdBaseStrictTriangulation_tris, shiftRestTris,
      Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨idx, rfl⟩
      rcases idx with ⟨⟩ | j | j
      · exact Or.inl ⟨.inl (), rfl, rfl⟩
      · by_cases hj : r - 1 ≤ j.1 ∧ j.1 < r + k
        · exact Or.inr ⟨.inr (.inl j), decide_eq_true hj, rfl⟩
        · exact Or.inl ⟨.inr (.inl j), decide_eq_true (by omega), rfl⟩
      · by_cases hj : r - 1 ≤ j.1 ∧ j.1 < r + k
        · exact Or.inr ⟨.inr (.inr j), decide_eq_true hj, rfl⟩
        · exact Or.inl ⟨.inr (.inr j), decide_eq_true (by omega), rfl⟩
    · rintro (⟨idx, _, rfl⟩ | ⟨idx, _, rfl⟩) <;> exact ⟨idx, rfl⟩
  · intro t hmemR p hp hlp
    obtain ⟨idx₂, hlt, heq₂⟩ :=
      (liftNormTri_shiftPatchTris_iff n r k hr hrk t).mp ⟨p, hp, hlp⟩
    simp only [shiftRestTris, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hmemR
    obtain ⟨idx₁, hout, heq₁⟩ := hmemR
    have hidx := stdBaseTriAt_injective n (heq₁.trans heq₂.symm)
    subst hidx
    rcases idx₁ with ⟨⟩ | j | j <;> simp only [shiftRestPred, decide_eq_true_eq] at hout hlt
    · nomatch hlt
    · omega
    · omega
  · intro x y hxy he
    simp only [stdBaseFlipTriangulation_tri, stdBaseStrictTriangulation_edges, Finset.mem_map,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at he
    obtain ⟨eidx, heq⟩ := he
    have from_vChain : ∀ {z : Fin (k + 4)} {m : Fin (n + 1)},
        embShift n r k hr hrk z = vChain n m →
          ∃ s₀ : Fin (k + 2), m.1 = r - 1 + s₀.1 ∧ z = vChain (k + 1) s₀ := by
      intro z m hzm
      change embShiftFun n r k hr hrk z = vChain n m at hzm
      unfold embShiftFun at hzm
      split_ifs at hzm with hz0 hz1 hz2
      · exact absurd hzm.symm (vChain_ne_zero n m)
      · exact absurd hzm.symm (vChain_ne_one n m)
      · have hm_eq := congrArg Fin.val (vChain_injective n hzm.symm)
        dsimp only at hm_eq
        refine ⟨Fin.last (k + 1), by simp; omega, ?_⟩
        rw [vChain_last]; exact Fin.ext hz2
      · have hm_eq := congrArg Fin.val (vChain_injective n hzm.symm)
        dsimp only at hm_eq
        refine ⟨⟨z.1 - 3, by omega⟩, hm_eq, ?_⟩
        rw [vChain_def]
        have hlt : z.1 - 3 < k + 1 := by omega
        simp only [hlt, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)
    have sym_pair : ∀ {a b : Fin (k + 4)},
        (forbHas a b (forbShift k) = true ∨
          ∃ p ∈ shiftPatchTris k, patchTriHasEdge p a b = true) →
        (forbHas b a (forbShift k) = true ∨
          ∃ p ∈ shiftPatchTris k, patchTriHasEdge p b a = true) :=
      fun h ↦ h.elim (Or.inl ∘ forbHas_symm)
        (fun ⟨p, hp, he⟩ ↦ Or.inr ⟨p, hp, patchTriHasEdge_symm he⟩)
    rcases eidx with ⟨⟩ | m | m | j
    · rw [stdBaseEdgeAt_inl] at heq
      rcases Sym2.eq_iff.mp heq.symm with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have rx := (embShift n r k hr hrk).injective
          (hx.trans (embShift_zero n r k hr hrk).symm)
        have ry := (embShift n r k hr hrk).injective
          (hy.trans (embShift_one n r k hr hrk).symm)
        subst rx ry; left; simp [forbShift, forbHas_def]
      · have rx := (embShift n r k hr hrk).injective
          (hx.trans (embShift_one n r k hr hrk).symm)
        have ry := (embShift n r k hr hrk).injective
          (hy.trans (embShift_zero n r k hr hrk).symm)
        subst rx ry; left; simp [forbShift, forbHas_def]
    · dsimp only [stdBaseEdgeAt_inr_inl] at heq
      suffices hdir : ∀ a b : Fin (k + 4),
          embShift n r k hr hrk a = 0 → embShift n r k hr hrk b = vChain n m →
          forbHas a b (forbShift k) = true ∨
            ∃ p ∈ shiftPatchTris k, patchTriHasEdge p a b = true by
        rcases Sym2.eq_iff.mp heq.symm with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hdir x y hx hy
        · exact sym_pair (hdir y x hy hx)
      intro a b ha hb
      have ra := (embShift n r k hr hrk).injective (ha.trans (embShift_zero n r k hr hrk).symm)
      subst ra
      obtain ⟨s₀, _, rfl⟩ := from_vChain hb
      by_cases hsk : s₀.1 = k + 1
      · have hs_last : s₀ = Fin.last (k + 1) := Fin.ext hsk
        rw [hs_last, vChain_last]; left; simp [forbShift, forbHas_def]
      · right
        let sk : Fin (k + 1) := ⟨s₀.1, by omega⟩
        have hs_cs : s₀ = sk.castSucc := Fin.ext rfl
        rw [hs_cs]
        refine ⟨normTri 0 (vChain (k + 1) sk.castSucc) (vChain (k + 1) sk.succ),
          List.mem_flatMap.mpr ⟨sk, List.mem_finRange sk, List.Mem.head _⟩, ?_⟩
        rw [patchTriHasEdge_normTri (embShift n r k hr hrk) (vChain_ne_zero (k + 1) _).symm
          ((vChain_injective (k + 1)).ne (fin_castSucc_ne_succ sk)) (vChain_ne_zero (k + 1) _)]
        exact Or.inl rfl
    · dsimp only [stdBaseEdgeAt_inr_inr_inl] at heq
      suffices hdir : ∀ a b : Fin (k + 4),
          embShift n r k hr hrk a = 1 → embShift n r k hr hrk b = vChain n m →
          forbHas a b (forbShift k) = true ∨
            ∃ p ∈ shiftPatchTris k, patchTriHasEdge p a b = true by
        rcases Sym2.eq_iff.mp heq.symm with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hdir x y hx hy
        · exact sym_pair (hdir y x hy hx)
      intro a b ha hb
      have ra := (embShift n r k hr hrk).injective (ha.trans (embShift_one n r k hr hrk).symm)
      subst ra
      obtain ⟨s₀, _, rfl⟩ := from_vChain hb
      by_cases hsk : s₀.1 = k + 1
      · have hs_last : s₀ = Fin.last (k + 1) := Fin.ext hsk
        rw [hs_last, vChain_last]; left; simp [forbShift, forbHas_def]
      · right
        let sk : Fin (k + 1) := ⟨s₀.1, by omega⟩
        have hs_cs : s₀ = sk.castSucc := Fin.ext rfl
        rw [hs_cs]
        refine ⟨normTri 1 (vChain (k + 1) sk.succ) (vChain (k + 1) sk.castSucc),
          List.mem_flatMap.mpr
            ⟨sk, List.mem_finRange sk, List.Mem.tail _ (List.Mem.head _)⟩, ?_⟩
        rw [patchTriHasEdge_normTri (embShift n r k hr hrk) (vChain_ne_one (k + 1) _).symm
          ((vChain_injective (k + 1)).ne (fin_castSucc_ne_succ sk).symm)
          (vChain_ne_one (k + 1) _)]
        exact Or.inr (Or.inr Sym2.eq_swap)
    · dsimp only [stdBaseEdgeAt_inr_inr_inr] at heq
      suffices hdir : ∀ a b : Fin (k + 4),
          embShift n r k hr hrk a = vChain n j.castSucc →
          embShift n r k hr hrk b = vChain n j.succ →
          forbHas a b (forbShift k) = true ∨
            ∃ p ∈ shiftPatchTris k, patchTriHasEdge p a b = true by
        rcases Sym2.eq_iff.mp heq.symm with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hdir x y hx hy
        · exact sym_pair (hdir y x hy hx)
      intro a b ha hb
      obtain ⟨s₀, hs₀, rfl⟩ := from_vChain ha
      obtain ⟨s₁, hs₁, rfl⟩ := from_vChain hb
      simp only [Fin.val_castSucc, Fin.val_succ] at hs₀ hs₁
      let sk : Fin (k + 1) := ⟨s₀.1, by omega⟩
      have he0 : s₀ = sk.castSucc := Fin.ext rfl
      have he1 : s₁ = sk.succ := Fin.ext (by simp [sk]; omega)
      rw [he0, he1]; right
      refine ⟨normTri 0 (vChain (k + 1) sk.castSucc) (vChain (k + 1) sk.succ),
        List.mem_flatMap.mpr ⟨sk, List.mem_finRange sk, List.Mem.head _⟩, ?_⟩
      rw [patchTriHasEdge_normTri (embShift n r k hr hrk) (vChain_ne_zero (k + 1) _).symm
        ((vChain_injective (k + 1)).ne (fin_castSucc_ne_succ sk)) (vChain_ne_zero (k + 1) _)]
      exact Or.inr (Or.inl rfl)

/-- Action of a local permutation `π : Equiv.Perm (Fin m)` on `List (PatchTri m)`. -/
@[expose] def mapPermPatch {m : ℕ} (π : Equiv.Perm (Fin m)) (P : List (PatchTri m)) :
    List (PatchTri m) :=
  P.map fun p ↦ normTri (π p.1) (π p.2.1) (π p.2.2)

private lemma mem_edges_iff_outer_or_tris {V : Type*} [Fintype V] [DecidableEq V]
    (T : StrictTriangulation V) {e : Sym2 V} :
    e ∈ T.edges ↔ e ∈ T.outerTriangle.edges ∨ ∃ t ∈ T.tris, e ∈ t.edges := by
  refine ⟨fun he ↦ ?_,
    fun h ↦ h.elim (fun hm ↦ T.outer_edges_subset (T.outerTriangle_def ▸ hm))
      (fun ⟨t, ht, het⟩ ↦ T.tri_edges_subset t ht het)⟩
  by_cases hout : e ∈ T.outerTriangle.edges
  · exact Or.inl hout
  · rcases e with ⟨u, v⟩
    have hout' : s(u, v) ∉ (OrientedTriangle.ofVec T.outer T.outer_inj).edges :=
      T.outerTriangle_def ▸ hout
    obtain ⟨t, ht⟩ := Finset.card_pos.mp
      (by rw [((T.interior_edge_count s(u, v) he hout').2 u v rfl).1]; exact Nat.one_pos)
    rcases Finset.mem_filter.mp ht with ⟨ht_tris, hdir⟩
    exact Or.inr ⟨t, ht_tris, (t.mk_mem_edges_iff u v).mpr (Or.inl hdir)⟩

private lemma mapStrictTriangulation_edges {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (φ : V₁ ≃ V₂) (T : StrictTriangulation V₁) :
    (mapStrictTriangulation φ T).edges =
      T.edges.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩ := by
  have hofVec_congr : ∀ {f g : Fin 3 → V₂} (hfg : f = g)
      (hf : Function.Injective f) (hg : Function.Injective g),
      OrientedTriangle.ofVec f hf = OrientedTriangle.ofVec g hg := by
    rintro _ _ rfl _ _; rfl
  have hout : (mapStrictTriangulation φ T).outerTriangle =
      mapOrientedTriangle φ T.outerTriangle := by
    rw [StrictTriangulation.outerTriangle_def, StrictTriangulation.outerTriangle_def,
      hofVec_congr (mapStrictTriangulation_outer φ T) _ (φ.injective.comp T.outer_inj),
      mapOrientedTriangle_ofVec]
  ext e
  rw [mem_edges_iff_outer_or_tris, hout, edges_mapOrientedTriangle, mapStrictTriangulation_tris]
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, mapOrientedTriangleEquiv_apply,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro (⟨e₀, he₀, rfl⟩ | ⟨_, ⟨t₀, ht₀, rfl⟩, het⟩)
    · exact ⟨e₀, (mem_edges_iff_outer_or_tris T).mpr (Or.inl he₀), rfl⟩
    · rw [edges_mapOrientedTriangle, Finset.mem_map] at het
      rcases het with ⟨e₀, he₀, rfl⟩
      exact ⟨e₀, (mem_edges_iff_outer_or_tris T).mpr (Or.inr ⟨t₀, ht₀, he₀⟩), rfl⟩
  · rintro ⟨e₀, he₀, rfl⟩
    rcases (mem_edges_iff_outer_or_tris T).mp he₀ with hm | ⟨t₀, ht₀, het⟩
    · exact Or.inl ⟨e₀, hm, rfl⟩
    · refine Or.inr ⟨mapOrientedTriangle φ t₀, ⟨t₀, ht₀, rfl⟩, ?_⟩
      rw [edges_mapOrientedTriangle]
      exact Finset.mem_map_of_mem _ het

/-- Equivariance of `IsPatchState` under compatible global `coloringPerm n σ` and local `π`. -/
theorem IsPatchState.mapPerm {m n : ℕ}
    {emb : Fin m ↪ Fin (n + 3)} {forb : List (Fin m × Fin m)}
    {R : Finset (OrientedTriangle (Fin (n + 3)))}
    {P : List (PatchTri m)} {H : FlipTriangulation n (stdOuter n)}
    (hs : IsPatchState emb forb R P H)
    (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin m))
    (hemb : ∀ x, coloringPerm n σ (emb x) = emb (π x))
    (hforb : ∀ x y, forbHas (π.symm x) (π.symm y) forb = true → forbHas x y forb = true)
    (hR : ∀ t, t ∈ R ↔ mapOrientedTriangle (coloringPerm n σ).symm t ∈ R) :
    IsPatchState emb forb R (mapPermPatch π P) (mapPermFlipTriangulation σ H) := by
  have hlift_map : ∀ {p : PatchTri m} (hn : isNormTri p = true) {t₀},
      liftNormTri emb p = some t₀ →
      liftNormTri emb (normTri (π p.1) (π p.2.1) (π p.2.2)) =
        some (mapOrientedTriangle (coloringPerm n σ) t₀) := by
    intro ⟨a, b, c⟩ hn t₀ hlp
    simp only [isNormTri_def, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hn
    have h1 : a ≠ b := hn.1.1.ne; have h3 : c ≠ a := hn.1.2.ne'
    dsimp only [liftNormTri_def] at hlp
    split_ifs at hlp
    cases hlp
    rw [liftNormTri_normTri emb (π.injective.ne h1) (π.injective.ne hn.2) (π.injective.ne h3),
      mapOrientedTriangle_mk]
    exact congrArg some (mk_congr (hemb a).symm (hemb b).symm (hemb c).symm)
  obtain ⟨hnorm, htris, hdisjR, hchords⟩ := hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p' hp'
    simp only [mapPermPatch, List.mem_map] at hp'
    obtain ⟨⟨a, b, c⟩, hp, rfl⟩ := hp'
    have hn := hnorm (a, b, c) hp
    simp only [isNormTri_def, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hn
    exact isNormTri_normTri (π.injective.ne hn.1.1.ne) (π.injective.ne hn.2)
      (π.injective.ne hn.1.2.ne')
  · intro t
    simp only [mapPermFlipTriangulation_tri, mapStrictTriangulation_tris, Finset.mem_map,
      Equiv.toEmbedding_apply, mapOrientedTriangleEquiv_apply, mapPermPatch,
      List.mem_map]
    constructor
    · rintro ⟨t₀, ht₀, rfl⟩
      rcases (htris t₀).mp ht₀ with hr₀ | ⟨p, hp, hlp⟩
      · left; rw [hR]
        have hinv : mapOrientedTriangle (coloringPerm n σ).symm
            (mapOrientedTriangle (coloringPerm n σ) t₀) = t₀ :=
          (mapOrientedTriangleEquiv (coloringPerm n σ)).left_inv t₀
        rwa [hinv]
      · right
        exact ⟨_, ⟨p, hp, rfl⟩, hlift_map (hnorm p hp) hlp⟩
    · rintro (hr | ⟨_, ⟨p, hp, rfl⟩, hlp'⟩)
      · refine ⟨mapOrientedTriangle (coloringPerm n σ).symm t,
          (htris _).mpr (Or.inl ((hR t).mp hr)), ?_⟩
        exact (mapOrientedTriangleEquiv (coloringPerm n σ)).right_inv t
      · have hn := hnorm p hp
        rcases p with ⟨a, b, c⟩
        rcases hlp : liftNormTri emb (a, b, c) with _ | t₀
        · simp only [isNormTri_def, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hn
          dsimp only [liftNormTri_def] at hlp
          rw [dite_eq_left hn.1.1.ne, dite_eq_left hn.2, dite_eq_left hn.1.2.ne'] at hlp
          nomatch hlp
        · have hm := Option.some.inj ((hlift_map hn hlp).symm.trans hlp')
          exact ⟨t₀, (htris t₀).mpr (Or.inr ⟨(a, b, c), hp, hlp⟩), hm⟩
  · intro t hr p' hp' hlp'
    simp only [mapPermPatch, List.mem_map] at hp'
    obtain ⟨⟨a, b, c⟩, hp, rfl⟩ := hp'
    have hn := hnorm (a, b, c) hp
    rcases hlp : liftNormTri emb (a, b, c) with _ | t₀
    · simp only [isNormTri_def, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hn
      dsimp only [liftNormTri_def] at hlp
      rw [dite_eq_left hn.1.1.ne, dite_eq_left hn.2, dite_eq_left hn.1.2.ne'] at hlp
      nomatch hlp
    · have hm := Option.some.inj ((hlift_map hn hlp).symm.trans hlp')
      subst hm
      have ht0_R : t₀ ∈ R := by
        have hr' := (hR (mapOrientedTriangle (coloringPerm n σ) t₀)).mp hr
        have hinv : mapOrientedTriangle (coloringPerm n σ).symm
            (mapOrientedTriangle (coloringPerm n σ) t₀) = t₀ :=
          (mapOrientedTriangleEquiv (coloringPerm n σ)).left_inv t₀
        rwa [hinv] at hr'
      exact hdisjR t₀ ht0_R (a, b, c) hp hlp
  · intro x y hxy he
    simp only [mapPermFlipTriangulation_tri, mapStrictTriangulation_edges, Finset.mem_map,
      Function.Embedding.coeFn_mk] at he
    obtain ⟨e₀, he₀, heq⟩ := he
    have he_pre : s(emb (π.symm x), emb (π.symm y)) ∈ H.tri.edges := by
      have hmap_eq : Sym2.map (coloringPerm n σ) s(emb (π.symm x), emb (π.symm y)) =
          s(emb x, emb y) := by
        rw [Sym2.map_mk, hemb, hemb, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have := Sym2.map.injective (coloringPerm n σ).injective (heq.trans hmap_eq.symm)
      rwa [← this]
    rcases hchords (π.symm x) (π.symm y) (π.symm.injective.ne hxy) he_pre with
      hf | ⟨⟨a, b, c⟩, hp, hpe⟩
    · exact Or.inl (hforb x y hf)
    · right
      have hn := hnorm (a, b, c) hp
      simp only [isNormTri_def, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hn
      refine ⟨normTri (π a) (π b) (π c), List.mem_map.mpr ⟨(a, b, c), hp, rfl⟩, ?_⟩
      rw [patchTriHasEdge_normTri emb (π.injective.ne hn.1.1.ne) (π.injective.ne hn.2)
        (π.injective.ne hn.1.2.ne')]
      rcases hlp : liftNormTri emb (a, b, c) with _ | t₀
      · dsimp only [liftNormTri_def] at hlp
        rw [dite_eq_left hn.1.1.ne, dite_eq_left hn.2, dite_eq_left hn.1.2.ne'] at hlp
        nomatch hlp
      · rw [patchTriHasEdge_iff_lift emb hlp] at hpe
        dsimp only [liftNormTri_def] at hlp
        split_ifs at hlp
        cases hlp
        simp only [OrientedTriangle.mk_mem_edges_iff, OrientedTriangle.hasDirectedEdge_mk,
          emb.injective.eq_iff, Equiv.symm_apply_eq] at hpe
        rcases hpe with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr Sym2.eq_swap)

end Papers.arxiv_2606_20473

end
