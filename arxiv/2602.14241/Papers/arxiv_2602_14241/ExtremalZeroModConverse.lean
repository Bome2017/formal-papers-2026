module

/- Source paper attribution (adapted work):
Title: On the maximum sigma-irregularity of trees with given order and maximum degree
Authors: Milan Bašić
Source: arXiv:2602.14241 (v1), https://arxiv.org/abs/2602.14241
Copyright: Copyright (c) 2026 Milan Bašić
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2602_14241.ExtremalZeroMod

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Converse Characterizations for `n ≡ 0 [MOD Δ]` (`TT⁰_opt(k)`)

Formalization of the sharp repaired converse characterizations of Lemma `\label{lem:TT0opt}` from
Subsection 4.1 of Milan Bašić, *On the maximum $\sigma$-irregularity of trees with given order and
maximum degree* (`main.tex`, `arXiv:2602.14241v1`):
- every `ttZeroOptPaper Δ k r` (`4 ≤ Δ`, `2 ≤ k`) is a caterpillar;
- unrestricted isomorphism-level uniqueness for `k = 1` (`n = 2Δ`, balanced double star
  `doubleStar (Δ - 1) (Δ - 1)`) and `k = 2` (`n = 3Δ`, unique tree `ttZeroOptPaper Δ 2 0`);
- repaired caterpillar converse characterizing `TT⁰_opt(k)` for all `k ≥ 2`;
- non-caterpillar verification for the `k = 3, Δ = 4, n = 16` counterexample
  `ttZeroOptPendantSubdivExample`.

## Main declarations

- **Caterpillar property of `TT⁰_opt(k)`**: `isCaterpillar_ttZeroOptPaper`.
- **Unrestricted `k = 1` (`n = 2Δ`) double-star uniqueness**:
  `treePenalty_eq_sigmaDualSlack_self_iff_iso_doubleStar`,
  `sigmaIndex_eq_zeroMod_bound_iff_iso_doubleStar`.
- **Repaired caterpillar converse for all `k ≥ 2`**:
  `treePenalty_eq_sigmaDualSlack_self_and_isCaterpillar_iff`,
  `sigmaIndex_eq_zeroMod_bound_iff_exists_iso_of_isCaterpillar`.
- **Unrestricted `k = 2` (`n = 3Δ`) uniqueness and `k = 3` non-caterpillar counterexample**:
  `treePenalty_eq_sigmaDualSlack_self_iff_iso_of_eq_two`,
  `sigmaIndex_eq_ttZeroOptPaper_iff_iso_of_eq_two`,
  `not_isCaterpillar_ttZeroOptPendantSubdivExample`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2602.14241v1`), Subsection 4.1
(lines 1512–1584):
- `\label{lem:TT0opt}` converse characterizations for `k = 1`, `k = 2`, and caterpillar trees for
  all `k ≥ 2` (`isCaterpillar_ttZeroOptPaper`,
  `treePenalty_eq_sigmaDualSlack_self_iff_iso_doubleStar`,
  `sigmaIndex_eq_zeroMod_bound_iff_iso_doubleStar`,
  `treePenalty_eq_sigmaDualSlack_self_and_isCaterpillar_iff`,
  `sigmaIndex_eq_zeroMod_bound_iff_exists_iso_of_isCaterpillar`,
  `treePenalty_eq_sigmaDualSlack_self_iff_iso_of_eq_two`,
  `sigmaIndex_eq_ttZeroOptPaper_iff_iso_of_eq_two`), together with the non-caterpillar obstruction
  at `k = 3, Δ = 4, n = 16` (`not_isCaterpillar_ttZeroOptPendantSubdivExample`).
-/

public section

namespace Papers.arxiv_2602_14241

open SimpleGraph
open scoped Finset

/-! ### 1. Spine Structure and Caterpillar Property of `TT⁰_opt(k)` -/

section TtZeroOptSpine

private lemma ttZeroOptPaper_spine_adj {Δ k : ℕ} (r : Fin (k - 1)) :
    (ttOneOpt Δ k).Adj
      (.inl ⟨2 * (r.1 + 1), by have := r.2; omega⟩)
      (.inl ⟨2 * (r.1 + 1) + 1, by have := r.2; omega⟩) := by
  have hr := r.2
  rw [ttOneOpt_adj_inl_inl, pathGraph_adj]
  dsimp
  omega

private lemma mem_compl_leafSet_ttZeroOptPaper_iff {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 2 ≤ k)
    (r : Fin (k - 1)) (x : TtZeroOptPaperVert Δ k) :
    x ∈ (ttZeroOptPaper Δ k r).leafSetᶜ ↔
      x = .inr none ∨ ∃ i : Fin (2 * k + 1), x = .inl (.inl i) ∧ 0 < i.1 ∧ i.1 < 2 * k := by
  have hr := r.2
  have hab := ttZeroOptPaper_spine_adj (Δ := Δ) r
  rw [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one]
  rcases x with (i | p) | (_ | l)
  · have hdeg : (ttZeroOptPaper Δ k r).degree (.inl (.inl i)) = (ttOneOpt Δ k).degree (.inl i) :=
      degree_subdivideEdgeAttachLeaves_inl (ttOneOpt Δ k) hab (Δ - 2) (.inl i)
    rw [hdeg]
    have hi_lt := i.2
    constructor
    · intro hne
      right
      refine ⟨i, rfl, ?_, ?_⟩
      · by_contra h0
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hne (hi0 ▸ degree_ttOneOpt_inl_zero (by omega) Δ)
      · by_contra h2k
        have hi2k : i = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hne (hi2k ▸ degree_ttOneOpt_inl_last (by omega) Δ)
    · rintro (h | ⟨j, hxj, hj0, hjk⟩)
      · cases h
      · rcases Sum.inl.inj (Sum.inl.inj hxj) with rfl
        by_cases hodd : i.1 % 2 = 1
        · rw [degree_ttOneOpt_inl_odd (by omega) k i hodd]
          omega
        · rw [degree_ttOneOpt_inl_even_internal Δ k i hj0 hjk (by omega)]
          omega
  · have hdeg : (ttZeroOptPaper Δ k r).degree (.inl (.inr p)) = 1 :=
      (degree_subdivideEdgeAttachLeaves_inl (ttOneOpt Δ k) hab (Δ - 2) (.inr p)).trans
        (degree_ttOneOpt_inr Δ k p)
    simp [hdeg]
  · have hdeg : (ttZeroOptPaper Δ k r).degree (.inr none) = Δ - 2 + 2 :=
      degree_subdivideEdgeAttachLeaves_inr_none (ttOneOpt Δ k) hab.ne (Δ - 2)
    constructor
    · intro _; left; rfl
    · intro _; omega
  · have hdeg : (ttZeroOptPaper Δ k r).degree (.inr (some l)) = 1 :=
      degree_subdivideEdgeAttachLeaves_inr_some (ttOneOpt Δ k) _ _ (Δ - 2) l
    simp [hdeg]

private def ttZeroOptSpine {Δ k : ℕ} (r : Fin (k - 1)) (m : Fin (2 * k)) :
    TtZeroOptPaperVert Δ k :=
  if hlt : m.1 < 2 * (r.1 + 1) then
    .inl (.inl ⟨m.1 + 1, by have := m.2; omega⟩)
  else if heq : m.1 = 2 * (r.1 + 1) then
    .inr none
  else
    .inl (.inl ⟨m.1, by have := m.2; omega⟩)

private lemma ttZeroOptSpine_mem_compl_leafSet {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 2 ≤ k)
    (r : Fin (k - 1)) (m : Fin (2 * k)) :
    ttZeroOptSpine (Δ := Δ) r m ∈ (ttZeroOptPaper Δ k r).leafSetᶜ := by
  have hm := m.2
  have hr := r.2
  rw [mem_compl_leafSet_ttZeroOptPaper_iff hΔ hk r]
  dsimp only [ttZeroOptSpine]
  split_ifs with hlt heq
  · right
    exact ⟨⟨m.1 + 1, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
  · left; rfl
  · right
    exact ⟨⟨m.1, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩

private lemma ttZeroOptSpine_degree {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 2 ≤ k) (r : Fin (k - 1))
    (m : Fin (2 * k)) :
    (ttZeroOptPaper Δ k r).degree (ttZeroOptSpine (Δ := Δ) r m) =
      if m.1 < 2 * (r.1 + 1) then (if m.1 % 2 = 0 then Δ else 2)
      else if m.1 = 2 * (r.1 + 1) then Δ
      else (if m.1 % 2 = 1 then Δ else 2) := by
  have hm := m.2
  have hr := r.2
  have hab := ttZeroOptPaper_spine_adj (Δ := Δ) r
  by_cases hlt : m.1 < 2 * (r.1 + 1)
  · have hsp : ttZeroOptSpine (Δ := Δ) r m = .inl (.inl ⟨m.1 + 1, by omega⟩) :=
      dite_eq_left hlt
    have hdeg := congrArg (fun v ↦ (ttZeroOptPaper Δ k r).degree v) hsp
    have hdu : (ttZeroOptPaper Δ k r).degree (.inl (.inl ⟨m.1 + 1, by omega⟩)) =
        (ttOneOpt Δ k).degree (.inl ⟨m.1 + 1, by omega⟩) :=
      degree_subdivideEdgeAttachLeaves_inl (ttOneOpt Δ k) hab (Δ - 2) _
    rw [hdeg, hdu]
    simp only [hlt, ↓reduceIte]
    by_cases hev : m.1 % 2 = 0
    · simp only [hev, ↓reduceIte]
      exact degree_ttOneOpt_inl_odd (by omega) k ⟨m.1 + 1, by omega⟩ (by dsimp; omega)
    · simp only [hev, ↓reduceIte]
      exact degree_ttOneOpt_inl_even_internal Δ k ⟨m.1 + 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  · by_cases heq : m.1 = 2 * (r.1 + 1)
    · have hsp : ttZeroOptSpine (Δ := Δ) r m = .inr none := by
        dsimp only [ttZeroOptSpine]
        rw [dite_eq_right hlt, dite_eq_left heq]
      have hdeg := congrArg (fun v ↦ (ttZeroOptPaper Δ k r).degree v) hsp
      rw [hdeg]
      simp only [hlt, ↓reduceIte]
      simp only [heq, ↓reduceIte]
      have hds : (ttZeroOptPaper Δ k r).degree (.inr none) = Δ - 2 + 2 :=
        degree_subdivideEdgeAttachLeaves_inr_none (ttOneOpt Δ k) hab.ne (Δ - 2)
      omega
    · have hsp : ttZeroOptSpine (Δ := Δ) r m = .inl (.inl ⟨m.1, by omega⟩) := by
        dsimp only [ttZeroOptSpine]
        rw [dite_eq_right hlt, dite_eq_right heq]
      have hdeg := congrArg (fun v ↦ (ttZeroOptPaper Δ k r).degree v) hsp
      have hdu : (ttZeroOptPaper Δ k r).degree (.inl (.inl ⟨m.1, by omega⟩)) =
          (ttOneOpt Δ k).degree (.inl ⟨m.1, by omega⟩) :=
        degree_subdivideEdgeAttachLeaves_inl (ttOneOpt Δ k) hab (Δ - 2) _
      rw [hdeg, hdu]
      simp only [hlt, ↓reduceIte]
      simp only [heq, ↓reduceIte]
      by_cases hodd : m.1 % 2 = 1
      · simp only [hodd, ↓reduceIte]
        exact degree_ttOneOpt_inl_odd (by omega) k ⟨m.1, by omega⟩ (by dsimp; omega)
      · simp only [hodd, ↓reduceIte]
        exact degree_ttOneOpt_inl_even_internal Δ k ⟨m.1, by omega⟩
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)

private lemma ttZeroOptSpine_adj_iff {Δ k : ℕ} (r : Fin (k - 1)) (m₁ m₂ : Fin (2 * k)) :
    (ttZeroOptPaper Δ k r).Adj (ttZeroOptSpine (Δ := Δ) r m₁) (ttZeroOptSpine (Δ := Δ) r m₂) ↔
      (pathGraph (2 * k)).Adj m₁ m₂ := by
  have hm₁ := m₁.2
  have hm₂ := m₂.2
  have hr := r.2
  dsimp only [ttZeroOptSpine]
  split_ifs with h1lt h2lt h2eq h1eq h2lt' h2eq' h2lt'' h2eq''
  · simp only [ttZeroOptPaper_adj_inl_inl, ttOneOpt_adj_inl_inl, pathGraph_adj,
      ne_eq, Sym2.eq_iff, Sum.inl.injEq, Fin.ext_iff]
    omega
  · simp only [ttZeroOptPaper_adj_inl_inr_none, pathGraph_adj, Sum.inl.injEq,
      Fin.ext_iff]
    omega
  · simp only [ttZeroOptPaper_adj_inl_inl, ttOneOpt_adj_inl_inl, pathGraph_adj,
      ne_eq, Sym2.eq_iff, Sum.inl.injEq, Fin.ext_iff]
    omega
  · simp only [ttZeroOptPaper_adj_inr_none_inl, pathGraph_adj, Sum.inl.injEq,
      Fin.ext_iff]
    omega
  · simp only [ttZeroOptPaper_adj_inr_none_inr_none, pathGraph_adj, false_iff]
    omega
  · simp only [ttZeroOptPaper_adj_inr_none_inl, pathGraph_adj, Sum.inl.injEq,
      Fin.ext_iff]
    omega
  · simp only [ttZeroOptPaper_adj_inl_inl, ttOneOpt_adj_inl_inl, pathGraph_adj,
      ne_eq, Sym2.eq_iff, Sum.inl.injEq, Fin.ext_iff]
    omega
  · simp only [ttZeroOptPaper_adj_inl_inr_none, pathGraph_adj, Sum.inl.injEq,
      Fin.ext_iff]
    omega
  · simp only [ttZeroOptPaper_adj_inl_inl, ttOneOpt_adj_inl_inl, pathGraph_adj,
      ne_eq, Sym2.eq_iff, Sum.inl.injEq, Fin.ext_iff]
    omega

private def ttZeroOptSpineInv {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 2 ≤ k) (r : Fin (k - 1))
    (x : ((ttZeroOptPaper Δ k r).leafSetᶜ : Set (TtZeroOptPaperVert Δ k))) : Fin (2 * k) :=
  match hx : x.1 with
  | .inr none => ⟨2 * (r.1 + 1), by have := r.2; omega⟩
  | .inl (.inl i) =>
    if hle : i.1 ≤ 2 * (r.1 + 1) then
      ⟨i.1 - 1, by have := r.2; have := i.2; omega⟩
    else
      ⟨i.1, by
        have hmem := (mem_compl_leafSet_ttZeroOptPaper_iff hΔ hk r _).mp (hx ▸ x.2)
        rcases hmem with h | ⟨j, hj, _, hjk⟩
        · cases h
        · have hij := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj hj))
          omega⟩
  | .inl (.inr _) => False.elim (by
      have hmem := (mem_compl_leafSet_ttZeroOptPaper_iff hΔ hk r _).mp (hx ▸ x.2)
      rcases hmem with h | ⟨_, h, _, _⟩ <;> cases h)
  | .inr (some _) => False.elim (by
      have hmem := (mem_compl_leafSet_ttZeroOptPaper_iff hΔ hk r _).mp (hx ▸ x.2)
      rcases hmem with h | ⟨_, h, _, _⟩ <;> cases h)

private def ttZeroOptSpineIso {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 2 ≤ k) (r : Fin (k - 1)) :
    pathGraph (2 * k) ≃g (ttZeroOptPaper Δ k r).induce (ttZeroOptPaper Δ k r).leafSetᶜ where
  toFun m := ⟨ttZeroOptSpine (Δ := Δ) r m, ttZeroOptSpine_mem_compl_leafSet hΔ hk r m⟩
  invFun := ttZeroOptSpineInv hΔ hk r
  left_inv m := by
    have hm := m.2
    have hr := r.2
    have haux : ∀ x : ((ttZeroOptPaper Δ k r).leafSetᶜ : Set (TtZeroOptPaperVert Δ k)),
        x.1 = ttZeroOptSpine (Δ := Δ) r m → ttZeroOptSpineInv hΔ hk r x = m := by
      rintro ⟨(i | p) | (_ | l), hmem⟩ hval
      · dsimp only [ttZeroOptSpine] at hval
        ext
        dsimp only [ttZeroOptSpineInv]
        split_ifs at hval with hlt heq
        · have hi := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj hval))
          dsimp only at hi
          have hle : i.1 ≤ 2 * (r.1 + 1) := by omega
          simp only [hle, ↓reduceDIte]
          omega
        · have hi := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj hval))
          dsimp only at hi
          have hnotle : ¬ i.1 ≤ 2 * (r.1 + 1) := by omega
          simp only [hnotle, ↓reduceDIte]
          omega
      · rcases (mem_compl_leafSet_ttZeroOptPaper_iff hΔ hk r _).mp hmem with h | ⟨_, h, _, _⟩ <;>
          cases h
      · dsimp only [ttZeroOptSpine] at hval
        ext
        dsimp only [ttZeroOptSpineInv]
        split_ifs at hval with hlt heq
        omega
      · rcases (mem_compl_leafSet_ttZeroOptPaper_iff hΔ hk r _).mp hmem with h | ⟨_, h, _, _⟩ <;>
          cases h
    exact haux _ rfl
  right_inv x := by
    have hr := r.2
    rcases x with ⟨(i | p) | (_ | l), hx⟩
    · have hmem := (mem_compl_leafSet_ttZeroOptPaper_iff hΔ hk r _).mp hx
      rcases hmem with h | ⟨j, hj, hj0, hjk⟩
      · cases h
      · have hij := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj hj))
        ext
        dsimp only [ttZeroOptSpine, ttZeroOptSpineInv]
        split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    · rcases (mem_compl_leafSet_ttZeroOptPaper_iff hΔ hk r _).mp hx with h | ⟨_, h, _, _⟩ <;>
        cases h
    · ext
      dsimp only [ttZeroOptSpine, ttZeroOptSpineInv]
      simp
    · rcases (mem_compl_leafSet_ttZeroOptPaper_iff hΔ hk r _).mp hx with h | ⟨_, h, _, _⟩ <;>
        cases h
  map_rel_iff' := by
    intro m₁ m₂
    exact ttZeroOptSpine_adj_iff r m₁ m₂

/-- Every member `ttZeroOptPaper Δ k r` (`4 ≤ Δ`, `2 ≤ k`) of `TT⁰_opt(k)` is a caterpillar. -/
theorem isCaterpillar_ttZeroOptPaper {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 2 ≤ k) (r : Fin (k - 1)) :
    (ttZeroOptPaper Δ k r).IsCaterpillar := by
  rw [isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet]
  refine ⟨isTree_ttZeroOptPaper Δ k r, ?_⟩
  let e := ttZeroOptSpineIso hΔ hk r
  have hncard : (ttZeroOptPaper Δ k r).leafSetᶜ.ncard = 2 * k := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [hncard]
  exact ⟨e.symm⟩

end TtZeroOptSpine

/-! ### 2. Unrestricted `k = 1` (`n = 2Δ`) Double-Star Uniqueness -/

section DoubleStarUniqueness

/-- Unrestricted `k = 1` (`n = 2Δ`) converse of `\label{lem:TT0opt}`: a tree `T` of order `2 * Δ`
and maximum degree `Δ ≥ 4` attains `treePenalty Δ T = sigmaDualSlack Δ Δ Δ` if and only if it is
isomorphic to the balanced double star `doubleStar (Δ - 1) (Δ - 1)`. -/
theorem treePenalty_eq_sigmaDualSlack_self_iff_iso_doubleStar {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree)
    (hcard : Fintype.card V = 2 * Δ) (hmax : T.maxDegree = Δ) :
    treePenalty Δ T = sigmaDualSlack Δ Δ Δ ↔ Nonempty (T ≃g doubleStar (Δ - 1) (Δ - 1)) := by
  classical
  constructor
  · intro hpen
    have hdvd : Δ ∣ Fintype.card V := ⟨2, by omega⟩
    have hdiv : Fintype.card V / Δ = 2 := by
      rw [hcard]
      exact Nat.mul_div_left 2 (by omega)
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hnΔ : T.degreeCount Δ = 2 := by
      rw [degreeCount_max_of_treePenalty_eq hΔ hT hmax hdvd hpen, hdiv]
    have hn2 : T.degreeCount 2 = 0 := by
      rw [degreeCount_two_of_treePenalty_eq hΔ hT hmax hdvd hpen, hdiv]
    have hn1 : T.degreeCount 1 = 2 * Δ - 2 := by
      rw [degreeCount_one_of_treePenalty_eq hΔ hT hmax hdvd hpen, hdiv]
      omega
    have hnl_eq : {u : V | T.IsNonLeaf u} = {u : V | T.degree u = Δ} := by
      ext u
      simp only [Set.mem_ofPred_eq, isNonLeaf_iff_two_le_degree]
      constructor
      · intro hu2
        have hle : T.degree u ≤ Δ := (T.degree_le_maxDegree u).trans hmax.le
        by_contra hne
        have hpos : 0 < T.degreeCount (T.degree u) :=
          (T.degreeCount_pos_iff_mem_degreeSet _).mpr ((T.mem_degreeSet_iff _).mpr ⟨u, rfl⟩)
        by_cases h2 : T.degree u = 2
        · rw [h2] at hpos; omega
        · have hzero := degreeCount_eq_zero_of_treePenalty_eq hΔ hT hmax hdvd hpen
            (i := T.degree u) (by omega) (by omega)
          omega
      · intro huΔ
        omega
    have hnl_card : {u : V | T.IsNonLeaf u}.ncard = 2 := by
      rw [hnl_eq, Set.ncard_eq_toFinset_card']
      have hfilt : ({u : V | T.degree u = Δ} : Set V).toFinset =
          Finset.univ.filter fun u : V ↦ T.degree u = Δ := by
        ext u; simp
      rw [hfilt]
      exact hnΔ
    obtain ⟨u₁, u₂, _, _, _, hsum_leaf, ⟨e⟩⟩ :=
      hT.exists_iso_doubleStar_of_ncard_isNonLeaf_eq_two hnl_card
    set a := (T.leafNeighbors u₁).ncard
    set b := (T.leafNeighbors u₂).ncard
    have hleaf_card : T.leafSet.ncard = 2 * Δ - 2 := by
      rw [Set.ncard_eq_toFinset_card']
      have hfilt : (T.leafSet : Set V).toFinset =
          Finset.univ.filter fun u : V ↦ T.degree u = 1 := by
        ext u
        simp only [Set.mem_toFinset, mem_leafSet_iff, isLeaf_iff_degree_eq_one,
          Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfilt]
      exact hn1
    have ha_le : a + 1 ≤ Δ := by
      have hdeg := e.symm.degree_eq (.inl none)
      rw [degree_doubleStar_inl_none] at hdeg
      have hle := (T.degree_le_maxDegree (e.symm (.inl none))).trans hmax.le
      omega
    have hb_le : b + 1 ≤ Δ := by
      have hdeg := e.symm.degree_eq (.inr none)
      rw [degree_doubleStar_inr_none] at hdeg
      have hle := (T.degree_le_maxDegree (e.symm (.inr none))).trans hmax.le
      omega
    have ha_eq : a = Δ - 1 := by omega
    have hb_eq : b = Δ - 1 := by omega
    rw [ha_eq, hb_eq] at e
    exact ⟨e⟩
  · rintro ⟨e⟩
    exact Iso.treePenalty_eq e Δ ▸ (doubleStar_treePenalty_eq_sigmaDualSlack_self hΔ).2.2.2.2.1

/-- Unrestricted `k = 1` (`n = 2Δ`) $\sigma$-extremal uniqueness: a tree `T` of order `2 * Δ` and
maximum degree `Δ ≥ 4` attains the zero-mod $\sigma$-bound if and only if it is isomorphic to
`doubleStar (Δ - 1) (Δ - 1)`. -/
theorem sigmaIndex_eq_zeroMod_bound_iff_iso_doubleStar {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree)
    (hcard : Fintype.card V = 2 * Δ) (hmax : T.maxDegree = Δ) :
    T.sigmaIndex =
        ((Δ * (1 + 1) : ℕ) : ℝ) * sigmaDualLambda Δ +
          ((Δ * (1 + 1) - 1 : ℕ) : ℝ) * sigmaDualMu Δ - sigmaDualSlack Δ Δ Δ ↔
      Nonempty (T ≃g doubleStar (Δ - 1) (Δ - 1)) := by
  have hcard' : Fintype.card V = Δ * (1 + 1) := by omega
  rw [sigmaIndex_eq_zeroMod_bound_iff_treePenalty_eq hΔ le_rfl hT hcard' hmax,
    treePenalty_eq_sigmaDualSlack_self_iff_iso_doubleStar hΔ hT hcard hmax]

end DoubleStarUniqueness

/-! ### 3. General Caterpillar Isomorphism from Matching Spine Degrees -/

section CaterpillarIso

private def leafNFinset {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (v : W) : Finset W :=
  (G.neighborFinset v).filter fun w ↦ G.degree w = 1

private lemma mem_leafNFinset {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (v w : W) : w ∈ leafNFinset G v ↔ G.Adj v w ∧ G.degree w = 1 := by
  simp [leafNFinset]

private lemma card_leafNFinset_add_path_degree {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {L : ℕ} (f : pathGraph L ≃g G.induce G.leafSetᶜ) (m : Fin L) :
    (leafNFinset G (f m).1).card + (pathGraph L).degree m = G.degree (f m).1 := by
  classical
  have hsplit : G.neighborFinset (f m).1 =
      leafNFinset G (f m).1 ∪
        ((G.neighborFinset (f m).1).filter fun w ↦ ¬ G.degree w = 1) := by
    ext w
    simp only [mem_leafNFinset, Finset.mem_union, Finset.mem_filter, mem_neighborFinset]
    tauto
  have hdisj : Disjoint (leafNFinset G (f m).1)
      ((G.neighborFinset (f m).1).filter fun w ↦ ¬ G.degree w = 1) :=
    Finset.disjoint_left.mpr fun _ hw1 hw2 ↦
      (Finset.mem_filter.mp hw2).2 ((mem_leafNFinset _ _ _).mp hw1).2
  have hnonleaf_card :
      ((G.neighborFinset (f m).1).filter fun w ↦ ¬ G.degree w = 1).card =
        (pathGraph L).degree m := by
    rw [← f.degree_eq m, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw ↦ ⟨w, by
        rw [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one]
        exact (Finset.mem_filter.mp hw).2⟩) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset]
      exact (G.mem_neighborFinset _ w).mp (Finset.mem_filter.mp hw).1
    · intro w₁ _ w₂ _ h
      exact congrArg Subtype.val h
    · intro x hx
      refine ⟨x.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ x.1).mpr
        (((G.induce G.leafSetᶜ).mem_neighborFinset (f m) x).mp hx), ?_⟩, rfl⟩
      have hx' := x.2
      rwa [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one] at hx'
  have hsum := congrArg Finset.card hsplit
  rw [card_neighborFinset_eq_degree, Finset.card_union_of_disjoint hdisj, hnonleaf_card] at hsum
  exact hsum.symm

private lemma existsUnique_spine_parent {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsTree) (h3 : 3 ≤ Fintype.card W) {L : ℕ}
    (f : pathGraph L ≃g G.induce G.leafSetᶜ) {w : W} (hw1 : G.degree w = 1) :
    ∃ m : Fin L, w ∈ leafNFinset G (f m).1 ∧ ∀ m', w ∈ leafNFinset G (f m').1 → m' = m := by
  have hw_leaf : G.IsLeaf w := isLeaf_iff_degree_eq_one.mpr hw1
  obtain ⟨v, hvw⟩ := (G.degree_pos_iff_exists_adj w).mp (by omega)
  have h3' : 3 ≤ Nat.card W := by rwa [Nat.card_eq_fintype_card]
  have hv_nl : G.IsNonLeaf v := hG.connected.isNonLeaf_of_adj_isLeaf h3' hvw.symm hw_leaf
  obtain ⟨m₀, hm₀⟩ := f.surjective ⟨v, hv_nl.not_isLeaf⟩
  have hm₀_val : (f m₀).1 = v := congrArg Subtype.val hm₀
  refine ⟨m₀, (mem_leafNFinset G _ w).mpr ⟨hm₀_val ▸ hvw.symm, hw1⟩, fun m hm ↦ ?_⟩
  have hadj : G.Adj (f m).1 w := ((mem_leafNFinset G _ w).mp hm).1
  have heq : (f m).1 = (f m₀).1 := (hw_leaf.eq_of_adj hadj.symm hvw).trans hm₀_val.symm
  exact f.injective (Subtype.ext heq)

private noncomputable def catToFun {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    (hG₁ : G₁.IsTree) (h3₁ : 3 ≤ Fintype.card W₁) {L : ℕ}
    (f₁ : pathGraph L ≃g G₁.induce G₁.leafSetᶜ) (f₂ : pathGraph L ≃g G₂.induce G₂.leafSetᶜ)
    (le : ∀ m : Fin L,
      {w : W₁ // w ∈ leafNFinset G₁ (f₁ m).1} ≃ {w : W₂ // w ∈ leafNFinset G₂ (f₂ m).1})
    (w : W₁) : W₂ :=
  if hw1 : G₁.degree w = 1 then
    let hex := existsUnique_spine_parent hG₁ h3₁ f₁ hw1
    (le (Classical.choose hex) ⟨w, (Classical.choose_spec hex).1⟩).1
  else
    (f₂ (f₁.symm ⟨w, by rwa [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one]⟩)).1

private lemma catToFun_of_deg_eq_one {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    (hG₁ : G₁.IsTree) (h3₁ : 3 ≤ Fintype.card W₁) {L : ℕ}
    (f₁ : pathGraph L ≃g G₁.induce G₁.leafSetᶜ) (f₂ : pathGraph L ≃g G₂.induce G₂.leafSetᶜ)
    (le : ∀ m : Fin L,
      {w : W₁ // w ∈ leafNFinset G₁ (f₁ m).1} ≃ {w : W₂ // w ∈ leafNFinset G₂ (f₂ m).1})
    {w : W₁} (hw1 : G₁.degree w = 1) :
    catToFun hG₁ h3₁ f₁ f₂ le w =
      (le (Classical.choose (existsUnique_spine_parent hG₁ h3₁ f₁ hw1))
        ⟨w, (Classical.choose_spec (existsUnique_spine_parent hG₁ h3₁ f₁ hw1)).1⟩).1 :=
  dite_eq_left hw1

private lemma catToFun_of_deg_ne_one {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    (hG₁ : G₁.IsTree) (h3₁ : 3 ≤ Fintype.card W₁) {L : ℕ}
    (f₁ : pathGraph L ≃g G₁.induce G₁.leafSetᶜ) (f₂ : pathGraph L ≃g G₂.induce G₂.leafSetᶜ)
    (le : ∀ m : Fin L,
      {w : W₁ // w ∈ leafNFinset G₁ (f₁ m).1} ≃ {w : W₂ // w ∈ leafNFinset G₂ (f₂ m).1})
    {w : W₁} (hw1 : G₁.degree w ≠ 1) :
    catToFun hG₁ h3₁ f₁ f₂ le w =
      (f₂ (f₁.symm ⟨w, by
        rwa [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one]⟩)).1 :=
  dite_eq_right hw1

private lemma catLeafEquiv_congr {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    {L : ℕ} (f₁ : pathGraph L ≃g G₁.induce G₁.leafSetᶜ) (f₂ : pathGraph L ≃g G₂.induce G₂.leafSetᶜ)
    (le : ∀ m : Fin L,
      {w : W₁ // w ∈ leafNFinset G₁ (f₁ m).1} ≃ {w : W₂ // w ∈ leafNFinset G₂ (f₂ m).1})
    {m₁ m₂ : Fin L} (hm : m₁ = m₂) (w : W₁)
    (hw₁ : w ∈ leafNFinset G₁ (f₁ m₁).1) (hw₂ : w ∈ leafNFinset G₁ (f₁ m₂).1) :
    (le m₁ ⟨w, hw₁⟩).1 = (le m₂ ⟨w, hw₂⟩).1 := by
  subst hm
  rfl

private lemma catToFun_deg_eq_one {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    (hG₁ : G₁.IsTree) (h3₁ : 3 ≤ Fintype.card W₁) {L : ℕ}
    (f₁ : pathGraph L ≃g G₁.induce G₁.leafSetᶜ) (f₂ : pathGraph L ≃g G₂.induce G₂.leafSetᶜ)
    (le : ∀ m : Fin L,
      {w : W₁ // w ∈ leafNFinset G₁ (f₁ m).1} ≃ {w : W₂ // w ∈ leafNFinset G₂ (f₂ m).1})
    {w : W₁} (hw1 : G₁.degree w = 1) :
    G₂.degree (catToFun hG₁ h3₁ f₁ f₂ le w) = 1 := by
  rw [catToFun_of_deg_eq_one hG₁ h3₁ f₁ f₂ le hw1]
  exact ((mem_leafNFinset G₂ _ _).mp
    (le (Classical.choose (existsUnique_spine_parent hG₁ h3₁ f₁ hw1))
      ⟨w, (Classical.choose_spec (existsUnique_spine_parent hG₁ h3₁ f₁ hw1)).1⟩).2).2

private lemma catToFun_deg_ne_one {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    (hG₁ : G₁.IsTree) (h3₁ : 3 ≤ Fintype.card W₁) {L : ℕ}
    (f₁ : pathGraph L ≃g G₁.induce G₁.leafSetᶜ) (f₂ : pathGraph L ≃g G₂.induce G₂.leafSetᶜ)
    (le : ∀ m : Fin L,
      {w : W₁ // w ∈ leafNFinset G₁ (f₁ m).1} ≃ {w : W₂ // w ∈ leafNFinset G₂ (f₂ m).1})
    {w : W₁} (hw1 : G₁.degree w ≠ 1) :
    G₂.degree (catToFun hG₁ h3₁ f₁ f₂ le w) ≠ 1 := by
  rw [catToFun_of_deg_ne_one hG₁ h3₁ f₁ f₂ le hw1]
  have hmem := (f₂ (f₁.symm ⟨w, by
    rwa [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one]⟩)).2
  rwa [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one] at hmem

private lemma catToFun_left_inv {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) (h3₁ : 3 ≤ Fintype.card W₁) (h3₂ : 3 ≤ Fintype.card W₂)
    {L : ℕ} (f₁ : pathGraph L ≃g G₁.induce G₁.leafSetᶜ) (f₂ : pathGraph L ≃g G₂.induce G₂.leafSetᶜ)
    (le : ∀ m : Fin L,
      {w : W₁ // w ∈ leafNFinset G₁ (f₁ m).1} ≃ {w : W₂ // w ∈ leafNFinset G₂ (f₂ m).1})
    (w : W₁) :
    catToFun hG₂ h3₂ f₂ f₁ (fun m ↦ (le m).symm) (catToFun hG₁ h3₁ f₁ f₂ le w) = w := by
  by_cases hw1 : G₁.degree w = 1
  · have hdeg2 := catToFun_deg_eq_one hG₁ h3₁ f₁ f₂ le hw1
    set hex1 := existsUnique_spine_parent hG₁ h3₁ f₁ hw1
    set m := Classical.choose hex1
    set hm := (Classical.choose_spec hex1).1
    have hval : catToFun hG₁ h3₁ f₁ f₂ le w = (le m ⟨w, hm⟩).1 :=
      catToFun_of_deg_eq_one hG₁ h3₁ f₁ f₂ le hw1
    have hmem2 : catToFun hG₁ h3₁ f₁ f₂ le w ∈ leafNFinset G₂ (f₂ m).1 :=
      hval ▸ (le m ⟨w, hm⟩).2
    have hm_eq : Classical.choose (existsUnique_spine_parent hG₂ h3₂ f₂ hdeg2) = m :=
      ((Classical.choose_spec (existsUnique_spine_parent hG₂ h3₂ f₂ hdeg2)).2 m hmem2).symm
    rw [catToFun_of_deg_eq_one hG₂ h3₂ f₂ f₁ (fun m ↦ (le m).symm) hdeg2,
      catLeafEquiv_congr f₂ f₁ (fun m ↦ (le m).symm) hm_eq _ _ hmem2]
    have hsub :
        (⟨catToFun hG₁ h3₁ f₁ f₂ le w, hmem2⟩ : {x // x ∈ leafNFinset G₂ (f₂ m).1}) =
          le m ⟨w, hm⟩ := Subtype.ext hval
    rw [hsub]
    exact congrArg Subtype.val ((le m).symm_apply_apply ⟨w, hm⟩)
  · have hdeg2 := catToFun_deg_ne_one hG₁ h3₁ f₁ f₂ le hw1
    rw [catToFun_of_deg_ne_one hG₂ h3₂ f₂ f₁ (fun m ↦ (le m).symm) hdeg2]
    have hsub :
        (⟨catToFun hG₁ h3₁ f₁ f₂ le w, by
            rwa [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one]⟩ :
            (G₂.leafSetᶜ : Set W₂)) =
          f₂ (f₁.symm ⟨w, by
            rwa [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one]⟩) :=
      Subtype.ext (catToFun_of_deg_ne_one hG₁ h3₁ f₁ f₂ le hw1)
    rw [hsub, f₂.symm_apply_apply, f₁.apply_symm_apply]

private lemma catToFun_map_adj {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    (hG₁ : G₁.IsTree) (h3₁ : 3 ≤ Fintype.card W₁) {L : ℕ}
    (f₁ : pathGraph L ≃g G₁.induce G₁.leafSetᶜ) (f₂ : pathGraph L ≃g G₂.induce G₂.leafSetᶜ)
    (le : ∀ m : Fin L,
      {w : W₁ // w ∈ leafNFinset G₁ (f₁ m).1} ≃ {w : W₂ // w ∈ leafNFinset G₂ (f₂ m).1})
    {x y : W₁} (hxy : G₁.Adj x y) :
    G₂.Adj (catToFun hG₁ h3₁ f₁ f₂ le x) (catToFun hG₁ h3₁ f₁ f₂ le y) := by
  have h3₁' : 3 ≤ Nat.card W₁ := by rwa [Nat.card_eq_fintype_card]
  by_cases hx1 : G₁.degree x = 1
  · have hy1 : G₁.degree y ≠ 1 := fun hy1' ↦
      hG₁.connected.not_adj_of_isLeaf_of_isLeaf h3₁'
        (isLeaf_iff_degree_eq_one.mpr hx1) (isLeaf_iff_degree_eq_one.mpr hy1') hxy
    rw [catToFun_of_deg_eq_one hG₁ h3₁ f₁ f₂ le hx1,
      catToFun_of_deg_ne_one hG₁ h3₁ f₁ f₂ le hy1]
    set my : Fin L := f₁.symm ⟨y, by
      rwa [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one]⟩
    have hmy : (f₁ my).1 = y := congrArg Subtype.val (f₁.apply_symm_apply _)
    have hx_mem : x ∈ leafNFinset G₁ (f₁ my).1 :=
      (mem_leafNFinset G₁ _ x).mpr ⟨hmy ▸ hxy.symm, hx1⟩
    have hm_eq : Classical.choose (existsUnique_spine_parent hG₁ h3₁ f₁ hx1) = my :=
      ((Classical.choose_spec (existsUnique_spine_parent hG₁ h3₁ f₁ hx1)).2 my hx_mem).symm
    rw [catLeafEquiv_congr f₁ f₂ le hm_eq x _ hx_mem]
    exact ((mem_leafNFinset G₂ _ _).mp (le my ⟨x, hx_mem⟩).2).1.symm
  · by_cases hy1 : G₁.degree y = 1
    · rw [catToFun_of_deg_ne_one hG₁ h3₁ f₁ f₂ le hx1,
        catToFun_of_deg_eq_one hG₁ h3₁ f₁ f₂ le hy1]
      set mx : Fin L := f₁.symm ⟨x, by
        rwa [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one]⟩
      have hmx : (f₁ mx).1 = x := congrArg Subtype.val (f₁.apply_symm_apply _)
      have hy_mem : y ∈ leafNFinset G₁ (f₁ mx).1 :=
        (mem_leafNFinset G₁ _ y).mpr ⟨hmx ▸ hxy, hy1⟩
      have hm_eq : Classical.choose (existsUnique_spine_parent hG₁ h3₁ f₁ hy1) = mx :=
        ((Classical.choose_spec (existsUnique_spine_parent hG₁ h3₁ f₁ hy1)).2 mx hy_mem).symm
      rw [catLeafEquiv_congr f₁ f₂ le hm_eq y _ hy_mem]
      exact ((mem_leafNFinset G₂ _ _).mp (le mx ⟨y, hy_mem⟩).2).1
    · rw [catToFun_of_deg_ne_one hG₁ h3₁ f₁ f₂ le hx1,
        catToFun_of_deg_ne_one hG₁ h3₁ f₁ f₂ le hy1]
      have hadj_ind : (G₁.induce G₁.leafSetᶜ).Adj
          ⟨x, by rwa [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one]⟩
          ⟨y, by rwa [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one]⟩ := hxy
      exact (f₂.map_adj_iff.mpr (f₁.symm.map_adj_iff.mpr hadj_ind) :
        (G₂.induce G₂.leafSetᶜ).Adj _ _)

private noncomputable def caterpillarIsoOfSpineDegreeEq {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph W₂} [DecidableRel G₂.Adj]
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) (h3₁ : 3 ≤ Fintype.card W₁) (h3₂ : 3 ≤ Fintype.card W₂)
    {L : ℕ} (f₁ : pathGraph L ≃g G₁.induce G₁.leafSetᶜ) (f₂ : pathGraph L ≃g G₂.induce G₂.leafSetᶜ)
    (hdeg : ∀ m : Fin L, G₁.degree (f₁ m).1 = G₂.degree (f₂ m).1) :
    G₁ ≃g G₂ :=
  let le : ∀ m : Fin L,
      {w : W₁ // w ∈ leafNFinset G₁ (f₁ m).1} ≃ {w : W₂ // w ∈ leafNFinset G₂ (f₂ m).1} :=
    fun m ↦ Fintype.equivOfCardEq (by
      simp only [Fintype.card_coe]
      have h1 := card_leafNFinset_add_path_degree f₁ m
      have h2 := card_leafNFinset_add_path_degree f₂ m
      have hd := hdeg m
      omega)
  { toFun := catToFun hG₁ h3₁ f₁ f₂ le
    invFun := catToFun hG₂ h3₂ f₂ f₁ (fun m ↦ (le m).symm)
    left_inv := catToFun_left_inv hG₁ hG₂ h3₁ h3₂ f₁ f₂ le
    right_inv := catToFun_left_inv hG₂ hG₁ h3₂ h3₁ f₂ f₁ (fun m ↦ (le m).symm)
    map_rel_iff' := by
      intro x y
      refine ⟨fun h ↦ ?_, catToFun_map_adj hG₁ h3₁ f₁ f₂ le⟩
      change G₂.Adj (catToFun hG₁ h3₁ f₁ f₂ le x) (catToFun hG₁ h3₁ f₁ f₂ le y) at h
      have h' := catToFun_map_adj hG₂ h3₂ f₂ f₁ (fun m ↦ (le m).symm) h
      rwa [catToFun_left_inv hG₁ hG₂ h3₁ h3₂ f₁ f₂ le x,
        catToFun_left_inv hG₁ hG₂ h3₁ h3₂ f₁ f₂ le y] at h' }

end CaterpillarIso

/-! ### 4. Repaired Caterpillar Converse (`k ≥ 2`) and Unrestricted `k = 2` Uniqueness -/

section ZeroModConverse

private lemma zeroMod_equality_structure {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 2 ≤ k) (hT : T.IsTree)
    (hcard : Fintype.card V = Δ * (k + 1)) (hmax : T.maxDegree = Δ)
    (hpen : treePenalty Δ T = sigmaDualSlack Δ Δ Δ) :
    T.edgeDegreePairCount Δ Δ = 1 ∧
      T.degreeCount Δ = k + 1 ∧
      T.degreeCount 2 = k - 1 ∧
      T.leafSetᶜ.ncard = 2 * k ∧
      (∀ v : V, T.degree v = 1 ∨ T.degree v = 2 ∨ T.degree v = Δ) ∧
      (∀ u v : V, T.Adj u v →
        (T.degree u = 1 ∧ T.degree v = Δ) ∨
        (T.degree u = Δ ∧ T.degree v = 1) ∨
        (T.degree u = 2 ∧ T.degree v = Δ) ∨
        (T.degree u = Δ ∧ T.degree v = 2) ∨
        (T.degree u = Δ ∧ T.degree v = Δ)) := by
  classical
  have hdvd : Δ ∣ Fintype.card V := ⟨k + 1, hcard⟩
  have hdiv : Fintype.card V / Δ = k + 1 := by
    rw [hcard]
    exact Nat.mul_div_right (k + 1) (by omega)
  have hnt : Nontrivial V := by
    have : 4 * 3 ≤ Fintype.card V := by
      rw [hcard]
      exact Nat.mul_le_mul hΔ (by omega)
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨hmΔ, hsupp⟩ := (treePenalty_eq_sigmaDualSlack_self_iff hΔ hT hmax hdvd).mp hpen
  have hnΔ : T.degreeCount Δ = k + 1 := by
    rw [degreeCount_max_of_treePenalty_eq hΔ hT hmax hdvd hpen, hdiv]
  have hn2 : T.degreeCount 2 = k - 1 := by
    rw [degreeCount_two_of_treePenalty_eq hΔ hT hmax hdvd hpen, hdiv]
    omega
  have hdeg : ∀ v : V, T.degree v = 1 ∨ T.degree v = 2 ∨ T.degree v = Δ := by
    intro v
    by_contra hnot
    push Not at hnot
    have hpos : 0 < T.degreeCount (T.degree v) :=
      (T.degreeCount_pos_iff_mem_degreeSet _).mpr ((T.mem_degreeSet_iff _).mpr ⟨v, rfl⟩)
    have hle : T.degree v ≤ Δ := (T.degree_le_maxDegree v).trans hmax.le
    rcases Nat.eq_zero_or_pos (T.degree v) with h0 | hgt0
    · have := degreeCount_eq_zero_of_lt_one_of_isTree hT
      rw [h0] at hpos
      omega
    · have := degreeCount_eq_zero_of_treePenalty_eq hΔ hT hmax hdvd hpen
        (i := T.degree v) (by omega) (by omega)
      omega
  have hadj : ∀ u v : V, T.Adj u v →
      (T.degree u = 1 ∧ T.degree v = Δ) ∨
      (T.degree u = Δ ∧ T.degree v = 1) ∨
      (T.degree u = 2 ∧ T.degree v = Δ) ∨
      (T.degree u = Δ ∧ T.degree v = 2) ∨
      (T.degree u = Δ ∧ T.degree v = Δ) := by
    intro u v huv
    have hno : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ Δ →
        ¬ (a = 1 ∧ b = Δ) → ¬ (a = 2 ∧ b = Δ) → ¬ (a = Δ ∧ b = Δ) →
        ¬ (T.degree u = a ∧ T.degree v = b) := by
      intro a b ha hab hb h1 h2 h3
      have hc := hsupp a (Finset.mem_Icc.mpr ⟨ha, hab.trans hb⟩) b
        (Finset.mem_Icc.mpr ⟨hab, hb⟩) h1 h2 h3
      exact (T.edgeDegreePairCount_eq_zero_iff a b).mp hc u v huv
    rcases hdeg u with hu1 | hu2 | huΔ <;> rcases hdeg v with hv1 | hv2 | hvΔ
    · exact False.elim (hno 1 1 le_rfl le_rfl (by omega) (by omega) (by omega) (by omega) ⟨hu1,
      hv1⟩)
    · exact False.elim (hno 1 2 le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
        ⟨hu1, hv2⟩)
    · exact Or.inl ⟨hu1, hvΔ⟩
    · have hc := hsupp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) 2
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) (by omega) (by omega)
      exact False.elim ((T.edgeDegreePairCount_eq_zero_iff 1 2).mp hc v u huv.symm ⟨hv1, hu2⟩)
    · exact False.elim (hno 2 2 (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
        ⟨hu2, hv2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hu2, hvΔ⟩))
    · exact Or.inr (Or.inl ⟨huΔ, hv1⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨huΔ, hv2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨huΔ, hvΔ⟩)))
  have hnl_card : T.leafSetᶜ.ncard = 2 * k := by
    have hset : (T.leafSetᶜ : Set V).toFinset =
        (Finset.univ.filter fun v : V ↦ T.degree v = 2) ∪
          (Finset.univ.filter fun v : V ↦ T.degree v = Δ) := by
      ext v
      simp only [Set.mem_toFinset, Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one,
        Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hdeg v with h1 | h2 | hΔ' <;> omega
    have hdisj : Disjoint (Finset.univ.filter fun v : V ↦ T.degree v = 2)
        (Finset.univ.filter fun v : V ↦ T.degree v = Δ) :=
      Finset.disjoint_filter.mpr fun _ _ h2 hΔ' ↦ by omega
    rw [Set.ncard_eq_toFinset_card', hset, Finset.card_union_of_disjoint hdisj]
    change T.degreeCount 2 + T.degreeCount Δ = 2 * k
    omega
  exact ⟨hmΔ, hnΔ, hn2, hnl_card, hdeg, hadj⟩

private lemma degree_pathGraph_zero {L : ℕ} (hL : 2 ≤ L) :
    (pathGraph L).degree ⟨0, by omega⟩ = 1 := by
  classical
  have hfilt : (pathGraph L).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext j
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [← card_neighborFinset_eq_degree, hfilt, Finset.card_singleton]

private lemma spine_degree_pattern_of_zeroMod {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 2 ≤ k)
    (hmΔ : T.edgeDegreePairCount Δ Δ = 1)
    (hdeg : ∀ v : V, T.degree v = 1 ∨ T.degree v = 2 ∨ T.degree v = Δ)
    (hadj : ∀ u v : V, T.Adj u v →
      (T.degree u = 1 ∧ T.degree v = Δ) ∨
      (T.degree u = Δ ∧ T.degree v = 1) ∨
      (T.degree u = 2 ∧ T.degree v = Δ) ∨
      (T.degree u = Δ ∧ T.degree v = 2) ∨
      (T.degree u = Δ ∧ T.degree v = Δ))
    (f : pathGraph (2 * k) ≃g T.induce T.leafSetᶜ) :
    ∃ p : ℕ, p + 1 < 2 * k ∧ p % 2 = 0 ∧
      ∀ m : Fin (2 * k),
        T.degree (f m).1 =
          if m.1 < p then (if m.1 % 2 = 0 then Δ else 2)
          else if m.1 = p then Δ
          else (if m.1 % 2 = 1 then Δ else 2) := by
  classical
  have hs_deg2_or_Δ : ∀ m : Fin (2 * k), T.degree (f m).1 = 2 ∨ T.degree (f m).1 = Δ := by
    intro m
    have hnl := (f m).2
    rw [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one] at hnl
    rcases hdeg (f m).1 with h1 | h2 | hΔ' <;> omega
  have hs_adj : ∀ m₁ m₂ : Fin (2 * k),
      T.Adj (f m₁).1 (f m₂).1 ↔ (pathGraph (2 * k)).Adj m₁ m₂ := fun m₁ m₂ ↦ by
    change (T.induce T.leafSetᶜ).Adj (f m₁) (f m₂) ↔ _
    exact f.map_adj_iff
  have hs0 : T.degree (f ⟨0, by omega⟩).1 = Δ := by
    rcases hs_deg2_or_Δ ⟨0, by omega⟩ with h2 | hΔ'
    · exfalso
      have hleaf0 : (leafNFinset T (f ⟨0, by omega⟩).1).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨hadj0, hw1⟩ := (mem_leafNFinset T _ w).mp hw
        rcases hadj _ _ hadj0 with ⟨h1, _⟩ | ⟨hΔ', _⟩ | ⟨_, hΔ'⟩ | ⟨hΔ', _⟩ | ⟨hΔ', _⟩ <;> omega
      have hsum := card_leafNFinset_add_path_degree f ⟨0, by omega⟩
      rw [hleaf0, degree_pathGraph_zero (by omega), h2] at hsum
      omega
    · exact hΔ'
  have hex_edge : ∃ p : ℕ, ∃ hp : p + 1 < 2 * k,
      T.degree (f ⟨p, by omega⟩).1 = Δ ∧ T.degree (f ⟨p + 1, hp⟩).1 = Δ := by
    have hpos : 0 < (T.edgeFinset.filter fun e ↦
        Sym2.map (fun v ↦ T.degree v) e = s(Δ, Δ)).card := by
      rw [← edgeDegreePairCount_def, hmΔ]
      omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_filter, mem_edgeFinset] at he
      obtain ⟨huv, hmap⟩ := he
      have hduv : T.degree u = Δ ∧ T.degree v = Δ := by
        have hs : s(T.degree u, T.degree v) = s(Δ, Δ) := hmap
        rcases Sym2.eq_iff.mp hs with h | h <;> exact h
      obtain ⟨a, ha⟩ := f.surjective ⟨u, by
        rw [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one]; omega⟩
      obtain ⟨b, hb⟩ := f.surjective ⟨v, by
        rw [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one]; omega⟩
      have ha_val : (f a).1 = u := congrArg Subtype.val ha
      have hb_val : (f b).1 = v := congrArg Subtype.val hb
      have hab : (pathGraph (2 * k)).Adj a b := (hs_adj a b).mp (by rw [ha_val, hb_val]; exact huv)
      rw [pathGraph_adj] at hab
      rcases hab with hlt | hgt
      · refine ⟨a.1, by omega, ?_, ?_⟩
        · convert hduv.1 using 2
        · have hb_eq : (⟨a.1 + 1, by omega⟩ : Fin (2 * k)) = b := Fin.ext hlt
          rw [hb_eq, hb_val]
          exact hduv.2
      · refine ⟨b.1, by omega, ?_, ?_⟩
        · convert hduv.2 using 2
        · have ha_eq : (⟨b.1 + 1, by omega⟩ : Fin (2 * k)) = a := Fin.ext hgt
          rw [ha_eq, ha_val]
          exact hduv.1
  obtain ⟨p, hp, hdp, hdp1⟩ := hex_edge
  have hp_uniq : ∀ q : ℕ, (hq : q + 1 < 2 * k) →
      T.degree (f ⟨q, by omega⟩).1 = Δ → T.degree (f ⟨q + 1, hq⟩).1 = Δ → q = p := by
    intro q hq hdq hdq1
    have hcard_le : (T.edgeFinset.filter fun e ↦
        Sym2.map (fun v ↦ T.degree v) e = s(Δ, Δ)).card ≤ 1 := by
      rw [← edgeDegreePairCount_def, hmΔ]
    have hp_mem : s((f ⟨p, by omega⟩).1, (f ⟨p + 1, hp⟩).1) ∈
        T.edgeFinset.filter fun e ↦ Sym2.map (fun v ↦ T.degree v) e = s(Δ, Δ) := by
      rw [Finset.mem_filter, mem_edgeFinset]
      refine ⟨(hs_adj _ _).mpr (by rw [pathGraph_adj]; dsimp; omega), ?_⟩
      change s(T.degree (f ⟨p, by omega⟩).1, T.degree (f ⟨p + 1, hp⟩).1) = s(Δ, Δ)
      rw [hdp, hdp1]
    have hq_mem : s((f ⟨q, by omega⟩).1, (f ⟨q + 1, hq⟩).1) ∈
        T.edgeFinset.filter fun e ↦ Sym2.map (fun v ↦ T.degree v) e = s(Δ, Δ) := by
      rw [Finset.mem_filter, mem_edgeFinset]
      refine ⟨(hs_adj _ _).mpr (by rw [pathGraph_adj]; dsimp; omega), ?_⟩
      change s(T.degree (f ⟨q, by omega⟩).1, T.degree (f ⟨q + 1, hq⟩).1) = s(Δ, Δ)
      rw [hdq, hdq1]
    have heq := Finset.card_le_one.mp hcard_le _ hq_mem _ hp_mem
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have := congrArg Fin.val (f.injective (Subtype.ext h1))
      dsimp at this
      exact this
    · have h1' := congrArg Fin.val (f.injective (Subtype.ext h1))
      have h2' := congrArg Fin.val (f.injective (Subtype.ext h2))
      dsimp at h1' h2'
      omega
  have hle_p : ∀ m : ℕ, (hm : m ≤ p) →
      T.degree (f ⟨m, by omega⟩).1 = if m % 2 = 0 then Δ else 2 := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa using hs0
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hadj_m : T.Adj (f ⟨m, by omega⟩).1 (f ⟨m + 1, by omega⟩).1 :=
        (hs_adj _ _).mpr (by rw [pathGraph_adj]; dsimp; omega)
      by_cases hmev : m % 2 = 0
      · simp only [hmev, ↓reduceIte] at hprev
        have hsucc_odd : (m + 1) % 2 ≠ 0 := by omega
        simp only [hsucc_odd, ↓reduceIte]
        rcases hs_deg2_or_Δ ⟨m + 1, by omega⟩ with h2 | hΔ'
        · exact h2
        · exfalso
          have := hp_uniq m (by omega) hprev hΔ'
          omega
      · simp only [hmev, ↓reduceIte] at hprev
        have hsucc_ev : (m + 1) % 2 = 0 := by omega
        simp only [hsucc_ev, ↓reduceIte]
        rcases hadj _ _ hadj_m with ⟨h1, _⟩ | ⟨hΔ', _⟩ | ⟨_, hΔ'⟩ | ⟨hΔ', _⟩ | ⟨hΔ', _⟩ <;> omega
  have hp_even : p % 2 = 0 := by
    have h := hle_p p le_rfl
    split_ifs at h with hev
    · exact hev
    · omega
  have hgt_p : ∀ d : ℕ, (hd : p + 1 + d < 2 * k) →
      T.degree (f ⟨p + 1 + d, hd⟩).1 = if d % 2 = 0 then Δ else 2 := by
    intro d
    induction d with
    | zero =>
      intro hd
      simpa using hdp1
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hadj_d : T.Adj (f ⟨p + 1 + d, by omega⟩).1 (f ⟨p + 1 + (d + 1), hd⟩).1 :=
        (hs_adj _ _).mpr (by rw [pathGraph_adj]; dsimp; omega)
      by_cases hdev : d % 2 = 0
      · simp only [hdev, ↓reduceIte] at hprev
        have hsucc_odd : (d + 1) % 2 ≠ 0 := by omega
        simp only [hsucc_odd, ↓reduceIte]
        rcases hs_deg2_or_Δ ⟨p + 1 + (d + 1), hd⟩ with h2 | hΔ'
        · exact h2
        · exfalso
          have := hp_uniq (p + 1 + d) (by omega) hprev hΔ'
          omega
      · simp only [hdev, ↓reduceIte] at hprev
        have hsucc_ev : (d + 1) % 2 = 0 := by omega
        simp only [hsucc_ev, ↓reduceIte]
        rcases hadj _ _ hadj_d with ⟨h1, _⟩ | ⟨hΔ', _⟩ | ⟨_, hΔ'⟩ | ⟨hΔ', _⟩ | ⟨hΔ', _⟩ <;> omega
  refine ⟨p, hp, hp_even, fun m ↦ ?_⟩
  have hm := m.2
  by_cases hlt : m.1 < p
  · simp only [hlt, ↓reduceIte]
    have hm_eq : (⟨m.1, by omega⟩ : Fin (2 * k)) = m := Fin.ext rfl
    have hstep := hle_p m.1 (by omega)
    rwa [hm_eq] at hstep
  · by_cases heq : m.1 = p
    · simp only [hlt, ↓reduceIte]
      simp only [heq, ↓reduceIte]
      have hm_eq : m = ⟨p, by omega⟩ := Fin.ext heq
      rw [hm_eq]
      exact hdp
    · simp only [hlt, heq, ↓reduceIte]
      have hstep := hgt_p (m.1 - (p + 1)) (by omega)
      have hm_eq : (⟨p + 1 + (m.1 - (p + 1)), by omega⟩ : Fin (2 * k)) = m :=
        Fin.ext (by dsimp; omega)
      rw [hm_eq] at hstep
      rw [hstep]
      have hpar : ((m.1 - (p + 1)) % 2 = 0) ↔ m.1 % 2 = 1 := by omega
      simp only [hpar]

/-- Repaired caterpillar converse of Lemma `\label{lem:TT0opt}` for all `k ≥ 2`: for `4 ≤ Δ`,
`2 ≤ k`, `T.IsTree`, `Fintype.card V = Δ * (k + 1)`, and `T.maxDegree = Δ`, the pair
`treePenalty Δ T = sigmaDualSlack Δ Δ Δ ∧ T.IsCaterpillar` holds if and only if `T` is isomorphic
to `ttZeroOptPaper Δ k r` for some `r : Fin (k - 1)`. -/
theorem treePenalty_eq_sigmaDualSlack_self_and_isCaterpillar_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 2 ≤ k)
    (hT : T.IsTree) (hcard : Fintype.card V = Δ * (k + 1)) (hmax : T.maxDegree = Δ) :
    treePenalty Δ T = sigmaDualSlack Δ Δ Δ ∧ T.IsCaterpillar ↔
      ∃ r : Fin (k - 1), Nonempty (T ≃g ttZeroOptPaper Δ k r) := by
  classical
  constructor
  · rintro ⟨hpen, hcat⟩
    obtain ⟨hmΔ, _, _, hnl_card, hdeg, hadj⟩ :=
      zeroMod_equality_structure hΔ hk hT hcard hmax hpen
    obtain ⟨_, ⟨f0⟩⟩ :=
      (isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet T).mp hcat
    have f : pathGraph (2 * k) ≃g T.induce T.leafSetᶜ := (hnl_card ▸ f0).symm
    obtain ⟨p, hp, hp_even, hpat⟩ := spine_degree_pattern_of_zeroMod hΔ hk hmΔ hdeg hadj f
    have h3T : 3 ≤ Fintype.card V := by
      have : 4 * 3 ≤ Δ * (k + 1) := Nat.mul_le_mul hΔ (by omega)
      omega
    have h3Opt : 3 ≤ Fintype.card (TtZeroOptPaperVert Δ k) := by
      rw [card_ttZeroOptPaper (by omega) k]
      have : 4 * 3 ≤ Δ * (k + 1) := Nat.mul_le_mul hΔ (by omega)
      omega
    by_cases hp0 : p = 0
    · let r : Fin (k - 1) := ⟨k - 2, by omega⟩
      let fRev : pathGraph (2 * k) ≃g T.induce T.leafSetᶜ :=
        (TauCeti.pathGraphRevIso (2 * k)).trans f
      refine ⟨r, ⟨caterpillarIsoOfSpineDegreeEq hT (isTree_ttZeroOptPaper Δ k r) h3T h3Opt
        fRev (ttZeroOptSpineIso hΔ hk r) fun m ↦ ?_⟩⟩
      change T.degree (f (TauCeti.pathGraphRevIso (2 * k) m)).1 =
        (ttZeroOptPaper Δ k r).degree (ttZeroOptSpine (Δ := Δ) r m)
      rw [TauCeti.pathGraphRevIso_apply, hpat m.rev, ttZeroOptSpine_degree hΔ hk r m]
      have hm := m.2
      have hrev : m.rev.1 = 2 * k - (m.1 + 1) := Fin.val_rev m
      have hr_val : 2 * (r.1 + 1) = 2 * k - 2 := by dsimp [r]; omega
      simp only [hp0, hr_val, hrev]
      split_ifs <;> omega
    · let r : Fin (k - 1) := ⟨p / 2 - 1, by omega⟩
      refine ⟨r, ⟨caterpillarIsoOfSpineDegreeEq hT (isTree_ttZeroOptPaper Δ k r) h3T h3Opt
        f (ttZeroOptSpineIso hΔ hk r) fun m ↦ ?_⟩⟩
      change T.degree (f m).1 = (ttZeroOptPaper Δ k r).degree (ttZeroOptSpine (Δ := Δ) r m)
      rw [hpat m, ttZeroOptSpine_degree hΔ hk r m]
      have hr_val : 2 * (r.1 + 1) = p := by dsimp [r]; omega
      simp only [hr_val]
  · rintro ⟨r, ⟨e⟩⟩
    exact ⟨Iso.treePenalty_eq e Δ ▸ treePenalty_ttZeroOptPaper hΔ hk r,
      e.isCaterpillar_iff.mpr (isCaterpillar_ttZeroOptPaper hΔ hk r)⟩

/-- Caterpillar $\sigma$-extremal characterization for `n = Δ * (k + 1)` (`4 ≤ Δ`, `2 ≤ k`): a
caterpillar tree `T` of order `Δ * (k + 1)` and maximum degree `Δ` attains the zero-mod
$\sigma$-bound if and only if `T ≃g ttZeroOptPaper Δ k r` for some `r : Fin (k - 1)`. -/
theorem sigmaIndex_eq_zeroMod_bound_iff_exists_iso_of_isCaterpillar {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Δ k : ℕ} (hΔ : 4 ≤ Δ) (hk : 2 ≤ k)
    (hcat : T.IsCaterpillar) (hcard : Fintype.card V = Δ * (k + 1)) (hmax : T.maxDegree = Δ) :
    T.sigmaIndex =
        ((Δ * (k + 1) : ℕ) : ℝ) * sigmaDualLambda Δ +
          ((Δ * (k + 1) - 1 : ℕ) : ℝ) * sigmaDualMu Δ - sigmaDualSlack Δ Δ Δ ↔
      ∃ r : Fin (k - 1), Nonempty (T ≃g ttZeroOptPaper Δ k r) := by
  rw [sigmaIndex_eq_zeroMod_bound_iff_treePenalty_eq hΔ (by omega) hcat.isTree hcard hmax,
    ← treePenalty_eq_sigmaDualSlack_self_and_isCaterpillar_iff hΔ hk hcat.isTree hcard hmax]
  exact ⟨fun h ↦ ⟨h, hcat⟩, fun h ↦ h.1⟩

/-- Unrestricted `k = 2` (`n = 3 * Δ`) converse of `\label{lem:TT0opt}`: every tree `T` of order
`3 * Δ` and maximum degree `Δ ≥ 4` with `treePenalty Δ T = sigmaDualSlack Δ Δ Δ` is automatically
a caterpillar, hence isomorphic to the unique tree `ttZeroOptPaper Δ 2 0`. -/
theorem treePenalty_eq_sigmaDualSlack_self_iff_iso_of_eq_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree)
    (hcard : Fintype.card V = Δ * (2 + 1)) (hmax : T.maxDegree = Δ) :
    treePenalty Δ T = sigmaDualSlack Δ Δ Δ ↔
      Nonempty (T ≃g ttZeroOptPaper Δ 2 ⟨0, by decide⟩) := by
  classical
  constructor
  · intro hpen
    obtain ⟨_, _, hn2, hnl_card, _, hadj⟩ :=
      zeroMod_equality_structure hΔ le_rfl hT hcard hmax hpen
    have h3V : 3 ≤ Nat.card V := by
      rw [Nat.card_eq_fintype_card, hcard]
      omega
    let S := T.induce T.leafSetᶜ
    have hS_tree : S.IsTree := hT.isTree_induce_compl_leafSet h3V
    have hS_card : Fintype.card (T.leafSetᶜ : Set V) = 4 := by
      have h1 : (T.leafSetᶜ : Set V).ncard = Fintype.card (T.leafSetᶜ : Set V) := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      omega
    have hS_nt : Nontrivial (T.leafSetᶜ : Set V) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hS_sum : ∑ x : (T.leafSetᶜ : Set V), S.degree x = 6 := by
      have h1 := S.sum_degrees_eq_twice_card_edges
      have h2 := hS_tree.card_edgeFinset
      omega
    have hS_pos : ∀ x : (T.leafSetᶜ : Set V), 1 ≤ S.degree x := by
      intro x
      obtain ⟨y, hy⟩ := exists_ne x
      obtain ⟨w⟩ := hS_tree.connected x y
      cases w with
      | nil => exact absurd rfl hy
      | cons hadj_w _ => exact (S.degree_pos_iff_exists_adj x).mpr ⟨_, hadj_w⟩
    obtain ⟨v₀, hv₀⟩ : ∃ v : V, T.degree v = 2 := by
      have hmem : 2 ∈ T.degreeSet := (T.degreeCount_pos_iff_mem_degreeSet 2).mp (by omega)
      exact (T.mem_degreeSet_iff 2).mp hmem
    let u₀ : (T.leafSetᶜ : Set V) := ⟨v₀, by
      rw [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one]; omega⟩
    have hS_deg_u₀ : S.degree u₀ = 2 := by
      rw [← card_neighborFinset_eq_degree, ← hv₀, ← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
      · intro y hy
        exact (T.mem_neighborFinset v₀ y.1).mpr ((S.mem_neighborFinset u₀ y).mp hy)
      · intro y₁ _ y₂ _ h
        exact Subtype.ext h
      · intro w hw
        have hvw : T.Adj v₀ w := (T.mem_neighborFinset v₀ w).mp hw
        have hwΔ : T.degree w = Δ := by
          rcases hadj v₀ w hvw with ⟨h1, _⟩ | ⟨hΔ', _⟩ | ⟨_, hΔ'⟩ | ⟨hΔ', _⟩ | ⟨hΔ', _⟩ <;> omega
        have hw_nl : w ∈ T.leafSetᶜ := by
          rw [Set.mem_compl_iff, mem_leafSet_iff, isLeaf_iff_degree_eq_one]; omega
        exact ⟨⟨w, hw_nl⟩, (S.mem_neighborFinset u₀ ⟨w, hw_nl⟩).mpr hvw, rfl⟩
    have hS_deg_le : ∀ x : (T.leafSetᶜ : Set V), S.degree x ≤ 2 := by
      intro x
      by_contra hgt
      have hx3 : 3 ≤ S.degree x := by omega
      have hne : x ≠ u₀ := fun h ↦ by rw [h] at hx3; omega
      let rest : Finset (T.leafSetᶜ : Set V) := Finset.univ \ {x, u₀}
      have hsub_pair : ({x, u₀} : Finset (T.leafSetᶜ : Set V)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hsum_split :
          ∑ y : (T.leafSetᶜ : Set V), S.degree y =
            (∑ y ∈ ({x, u₀} : Finset _), S.degree y) + ∑ y ∈ rest, S.degree y := by
        dsimp only [rest]
        rw [add_comm, Finset.sum_sdiff hsub_pair]
      rw [Finset.sum_pair hne] at hsum_split
      have hrest_ge : rest.card ≤ ∑ y ∈ rest, S.degree y := by
        calc rest.card = ∑ _y ∈ rest, 1 := by simp
          _ ≤ ∑ y ∈ rest, S.degree y := Finset.sum_le_sum fun y _ ↦ hS_pos y
      have hrest_card : rest.card = 2 := by
        dsimp only [rest]
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS_card, Finset.card_pair hne]
      omega
    obtain ⟨eSpine⟩ := hS_tree.nonempty_iso_pathGraph_of_degree_le_two hS_deg_le
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card'] at eSpine
    have hcat : T.IsCaterpillar :=
      (isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet T).mpr ⟨hT, ⟨eSpine⟩⟩
    obtain ⟨r, ⟨e⟩⟩ :=
      (treePenalty_eq_sigmaDualSlack_self_and_isCaterpillar_iff hΔ le_rfl hT hcard hmax).mp
        ⟨hpen, hcat⟩
    have hr0 : r = ⟨0, by decide⟩ := Fin.ext (by have := r.2; omega)
    subst hr0
    exact ⟨e⟩
  · rintro ⟨e⟩
    exact Iso.treePenalty_eq e Δ ▸ treePenalty_ttZeroOptPaper hΔ le_rfl ⟨0, by decide⟩

/-- Unrestricted `k = 2` (`n = 3 * Δ`) $\sigma$-extremal uniqueness: a tree `T` of order `3 * Δ`
and maximum degree `Δ ≥ 4` attains `(ttZeroOptPaper Δ 2 0).sigmaIndex` if and only if
`T ≃g ttZeroOptPaper Δ 2 0`. -/
theorem sigmaIndex_eq_ttZeroOptPaper_iff_iso_of_eq_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Δ : ℕ} (hΔ : 4 ≤ Δ) (hT : T.IsTree)
    (hcard : Fintype.card V = Δ * (2 + 1)) (hmax : T.maxDegree = Δ) :
    T.sigmaIndex = (ttZeroOptPaper Δ 2 ⟨0, by decide⟩).sigmaIndex ↔
      Nonempty (T ≃g ttZeroOptPaper Δ 2 ⟨0, by decide⟩) := by
  rw [sigmaIndex_eq_ttZeroOptPaper_iff_treePenalty_eq hΔ le_rfl hT hcard hmax ⟨0, by decide⟩,
    treePenalty_eq_sigmaDualSlack_self_iff_iso_of_eq_two hΔ hT hcard hmax]

/-- The 16-vertex counterexample `ttZeroOptPendantSubdivExample` (`k = 3, Δ = 4, n = 16`) is not a
caterpillar: its degree-`4` vertex `.inl (.inl 3)` has three distinct non-leaf neighbors
`.inl (.inl 2)`, `.inl (.inl 4)`, and `.inr none`. -/
theorem not_isCaterpillar_ttZeroOptPendantSubdivExample :
    ¬ ttZeroOptPendantSubdivExample.IsCaterpillar := by
  intro hcat
  have hfor :=
    ((isCaterpillarForest_iff ttZeroOptPendantSubdivExample).mp hcat.isCaterpillarForest).2
      (.inl (.inl ⟨3, by decide⟩))
      (.inl (.inl ⟨2, by decide⟩))
      (.inl (.inl ⟨4, by decide⟩))
      (.inr none)
      (by decide) (by decide) (by decide)
      ⟨.inl (.inl ⟨3, by decide⟩), by decide, .inl (.inl ⟨1, by decide⟩), by decide, by decide⟩
      ⟨.inl (.inl ⟨3, by decide⟩), by decide, .inl (.inl ⟨5, by decide⟩), by decide, by decide⟩
      ⟨.inl (.inl ⟨3, by decide⟩), by decide, .inr (some ⟨0, by decide⟩), by decide, by decide⟩
  rcases hfor with h1 | h2 | h3
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · exact absurd h3 (by decide)

end ZeroModConverse

end Papers.arxiv_2602_14241
