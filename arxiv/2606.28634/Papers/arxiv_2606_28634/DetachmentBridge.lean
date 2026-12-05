module

/- Source paper attribution (adapted work):
Authors: Amin Bahmanian, Anna Johnsen-Yu.
Title: "The Andersen-Hoffman Theorem for Equitable Rectangles",
arXiv:2606.28634v1 (arXiv:2606.28634, v1), https://arxiv.org/abs/2606.28634.
Copyright © 2026 Amin Bahmanian, Anna Johnsen-Yu.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode.
Disclaimer of warranties: provided without warranties per CC BY 4.0 Section 5.
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original authors is implied. -/

public import PaperLib.Combinatorics.EdgeColoring.Detachment
public import Papers.arxiv_2606_28634.Defs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Necessity of Admissibility and Looped-Multigraph Detachment Bridges

Necessity of equitable $(\boldsymbol{\rho}, \boldsymbol{d})$-admissibility
(`\eqref{ncond0}`--`\eqref{ncond3}`) and the Section 3 graph-coloring and vertex-detachment
reductions (`\eqref{AHFconditions}`, Claim 1 `\eqref{degeqG}`, and Claim 2
`\eqref{AHThetaconditions}`) from *The Andersen-Hoffman Theorem for Equitable Rectangles*
(`arXiv:2606.28634v1`).

## Main declarations

All declarations in this file live in `namespace Papers.arxiv_2606_28634`:

- `completeLoopedDiff`, `completeLoopedDiff_def`, `completeLoopedDiff_verts`,
  `mk_mem_completeLoopedDiff_edges`: the looped clique-complement
  $F = \mathbb{K}_n \setminus \mathbb{K}_r$ on `Fin n`.
- `isEquitablyAdmissible_of_extends`: necessity of `IsEquitablyAdmissible` for any top-left
  extension to an equitable $\boldsymbol{\rho}$-Latin square symmetric off $M$ with diagonal tail
  $\boldsymbol{d}$.
- `IsDiffCompletionColoring`, `isDiffCompletionColoring_def`, `isDiffCompletionColoring_iff`,
  `exists_extends_iff_diffCompletionColoring`: equivalence between matrix extensions and
  edge-colorings of $F = \mathbb{K}_n \setminus \mathbb{K}_r$ (`completeLoopedDiff n r`).
- `amalgCompleteLoopedDiff`, `amalgCompleteLoopedDiff_def`,
  `amalgCompleteLoopedDiff_loopOneMult_inr`, `amalgCompleteLoopedDiff_edgeMult_inl_inr`,
  `amalgCompleteLoopedDiff_loopTwoMult_inr`, `IsAmalgCompletionColoring`,
  `isAmalgCompletionColoring_def`, `isAmalgCompletionColoring_iff`,
  `exists_diffCompletionColoring_iff_amalgCompletionColoring`: Claim 1 equivalence with
  edge-colorings of the amalgamated looped multigraph $G$.
- `exists_amalgCompletionColoring_iff_thetaMatrix`: Claim 2 equivalence between amalgamated
  completion colorings of $G$ and multiplicity matrices
  $\Theta : \mathrm{Matrix}\,(\mathrm{Fin}\,r)\,(\mathrm{Fin}\,k)\,\mathbb{N}$.

## Source correspondence

`arXiv_The_Andersen_Hoffman_Theorem_for_Equitable_Rectangles.tex`
(`arXiv:2606.28634v1`):
- Section 1 (`\eqref{ncond0}`--`\eqref{ncond3}`, lines 153--180):
  `isEquitablyAdmissible_of_extends`.
- Section 3 (`\eqref{AHFconditions}`, lines 250--271): `completeLoopedDiff`,
  `IsDiffCompletionColoring`, `exists_extends_iff_diffCompletionColoring`.
- Section 3, Claim 1 (`\eqref{degeqG}`, lines 255--291): `amalgCompleteLoopedDiff`,
  `IsAmalgCompletionColoring`, `exists_diffCompletionColoring_iff_amalgCompletionColoring`.
- Section 3, Claim 2 (`\eqref{AHThetaconditions}`, lines 303--424):
  `exists_amalgCompletionColoring_iff_thetaMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_28634

open Matrix

/-! ### 1. Counting Bridge on $F = \mathbb{K}_n \setminus \mathbb{K}_r$ and Patched Matrices -/

section DiffGraphHelpers

private lemma card_fin_filter_lt {n r : ℕ} (hr : r ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ i.1 < r).card = r := by
  refine (Finset.card_bij (fun (i : Fin r) _ ↦ Fin.castLE hr i)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ _ _ h ↦ (Fin.castLE_injective hr) h)
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm.trans
    (by simp)

private lemma card_fin_filter_ge (n r : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ r ≤ i.1).card = n - r := by
  by_cases hr : r ≤ n
  · have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ i.1 < r)
    have hnot : ((Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ ¬ i.1 < r) =
        (Finset.univ.filter fun i : Fin n ↦ r ≤ i.1) := by ext i; simp
    rw [Finset.card_univ, Fintype.card_fin, card_fin_filter_lt hr, hnot] at hpart; omega
  · have hemp : ((Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ r ≤ i.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _; omega
    rw [hemp, Finset.card_empty]; omega

/-- The looped clique-complement $F = \mathbb{K}_n \setminus \mathbb{K}_r$ on `Fin n` obtained by
deleting all $1$-loops and links inside `{i : Fin n | i.1 < r}`. -/
noncomputable def completeLoopedDiff (n r : ℕ) : LoopedMultigraph (Fin n) (Sym2 (Fin n)) :=
  LoopedMultigraph.completeLoopedSdiff Finset.univ (Finset.univ.filter fun i : Fin n ↦ i.1 < r)
/-- Definitional unfolding of `completeLoopedDiff`. -/
lemma completeLoopedDiff_def (n r : ℕ) : completeLoopedDiff n r =
    LoopedMultigraph.completeLoopedSdiff Finset.univ
      (Finset.univ.filter fun i : Fin n ↦ i.1 < r) := rfl
@[simp, grind =] lemma completeLoopedDiff_verts (n r : ℕ) :
    (completeLoopedDiff n r).verts = Finset.univ := rfl
@[simp, grind =] lemma mk_mem_completeLoopedDiff_edges {n r : ℕ} {i j : Fin n} :
    s(i, j) ∈ (completeLoopedDiff n r).edges ↔ r ≤ i.1 ∨ r ≤ j.1 := by
  simp [completeLoopedDiff_def]
private lemma completeLoopedDiff_endpts_of_mem {n r : ℕ} {z : Sym2 (Fin n)}
    (hz : z ∈ (completeLoopedDiff n r).edges) :
    (completeLoopedDiff n r).endpts z = z.toFinset.val :=
  LoopedMultigraph.completeLoopedSdiff_endpts_of_mem hz
private lemma completeLoopedDiff_count_of_mem {n r : ℕ} {z : Sym2 (Fin n)}
    (hz : z ∈ (completeLoopedDiff n r).edges) (i : Fin n) :
    ((completeLoopedDiff n r).endpts z).count i = if i ∈ z then 1 else 0 := by
  rw [completeLoopedDiff_endpts_of_mem hz, Multiset.count_eq_of_nodup z.toFinset.nodup]; simp
private lemma completeLoopedDiff_loopTwoMult (n r : ℕ) (i : Fin n) :
    (completeLoopedDiff n r).loopTwoMult i = 0 :=
  LoopedMultigraph.completeLoopedSdiff_loopTwoMult _ _ i
private lemma completeLoopedDiff_loopOneMult_of_lt {n r : ℕ} {i : Fin n} (hi : i.1 < r) :
    (completeLoopedDiff n r).loopOneMult i = 0 :=
  LoopedMultigraph.completeLoopedSdiff_loopOneMult_of_mem_right
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
private lemma completeLoopedDiff_loopOneMult_of_le {n r : ℕ} {i : Fin n} (hi : r ≤ i.1) :
    (completeLoopedDiff n r).loopOneMult i = 1 :=
  LoopedMultigraph.completeLoopedSdiff_loopOneMult_of_notMem (Finset.mem_univ _) (by simp; omega)
private lemma completeLoopedDiff_edgeMult_of_ne {n r : ℕ} {i j : Fin n} (hne : i ≠ j) :
    (completeLoopedDiff n r).edgeMult i j = if r ≤ i.1 ∨ r ≤ j.1 then 1 else 0 := by
  simpa [completeLoopedDiff_def] using
    LoopedMultigraph.completeLoopedSdiff_edgeMult_of_ne (Finset.mem_univ i)
      (Finset.mem_univ j) (T := Finset.univ.filter fun x : Fin n ↦ x.1 < r) hne
private lemma completeLoopedDiff_degree_of_lt {n r : ℕ} {i : Fin n} (hi : i.1 < r) :
    (completeLoopedDiff n r).degree i = n - r := by
  rw [completeLoopedDiff_def, LoopedMultigraph.completeLoopedSdiff_degree_of_mem
    (Finset.mem_univ i) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)]
  have hs : (Finset.univ : Finset (Fin n)) \ (Finset.univ.filter fun x : Fin n ↦ x.1 < r) =
      Finset.univ.filter fun x : Fin n ↦ r ≤ x.1 := by ext x; simp
  rw [hs, card_fin_filter_ge]

private lemma colorSubgraph_completeLoopedDiff_degree {n r : ℕ} {α : Type*} [DecidableEq α]
    (c : Sym2 (Fin n) → α) (i : Fin n) (ℓ : α) :
    (((completeLoopedDiff n r).colorSubgraph c ℓ).degree i) =
      (Finset.univ.filter fun j : Fin n ↦ (r ≤ i.1 ∨ r ≤ j.1) ∧ c s(i, j) = ℓ).card := by
  rw [LoopedMultigraph.colorSubgraph_degree_eq]
  have hcnt : ∀ z ∈ (completeLoopedDiff n r).edges.filter (fun e ↦ c e = ℓ),
      ((completeLoopedDiff n r).endpts z).count i = if i ∈ z then 1 else 0 :=
    fun z hz ↦ completeLoopedDiff_count_of_mem (Finset.mem_filter.mp hz).1 i
  rw [Finset.sum_congr rfl hcnt, ← Finset.card_filter, Finset.filter_filter]
  refine Finset.card_bij (fun z hz ↦ Sym2.Mem.other' (Finset.mem_filter.mp hz).2.2) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hzE, hcz, hiz⟩ := Finset.mem_filter.mp hz
    have hzj : s(i, Sym2.Mem.other' hiz) = z := Sym2.other_spec' hiz
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, mk_mem_completeLoopedDiff_edges.mp (hzj.symm ▸ hzE), hzj.symm ▸ hcz⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    rw [← Sym2.other_spec' (Finset.mem_filter.mp hz₁).2.2,
      ← Sym2.other_spec' (Finset.mem_filter.mp hz₂).2.2, heq]
  · intro j hj
    obtain ⟨_, hij, hcj⟩ := Finset.mem_filter.mp hj
    have his : i ∈ s(i, j) := Sym2.mem_mk_left i j
    refine ⟨s(i, j), Finset.mem_filter.mpr
      ⟨mk_mem_completeLoopedDiff_edges.mpr hij, hcj, his⟩, ?_⟩
    rcases Sym2.eq_iff.mp (Sym2.other_spec' his) with ⟨_, h⟩ | ⟨h₁, h₂⟩
    · exact h
    · exact h₂.trans h₁

private lemma colorSubgraph_completeLoopedDiff_degree_of_lt {n r : ℕ} {α : Type*} [DecidableEq α]
    (c : Sym2 (Fin n) → α) {i : Fin n} (hi : i.1 < r) (ℓ : α) :
    (((completeLoopedDiff n r).colorSubgraph c ℓ).degree i) =
      (Finset.univ.filter fun j : Fin n ↦ r ≤ j.1 ∧ c s(i, j) = ℓ).card := by
  rw [colorSubgraph_completeLoopedDiff_degree]; congr 1; ext j; simp [show ¬ r ≤ i.1 by omega]

private lemma colorSubgraph_completeLoopedDiff_degree_of_le {n r : ℕ} {α : Type*} [DecidableEq α]
    (c : Sym2 (Fin n) → α) {i : Fin n} (hi : r ≤ i.1) (ℓ : α) :
    (((completeLoopedDiff n r).colorSubgraph c ℓ).degree i) =
      (Finset.univ.filter fun j : Fin n ↦ c s(i, j) = ℓ).card := by
  rw [colorSubgraph_completeLoopedDiff_degree]; congr 1; ext j; simp [hi]

private lemma colorSubgraph_completeLoopedDiff_loopOneMult {n r : ℕ} {α : Type*} [DecidableEq α]
    (c : Sym2 (Fin n) → α) (i : Fin n) (ℓ : α) :
    ((completeLoopedDiff n r).colorSubgraph c ℓ).loopOneMult i =
      if r ≤ i.1 ∧ c s(i, i) = ℓ then 1 else 0 := by
  rw [LoopedMultigraph.loopOneMult_eq_card_filter, LoopedMultigraph.colorSubgraph_edges]
  have hsingle : ∀ z : Sym2 (Fin n), z.toFinset.val = {i} ↔ z = s(i, i) := fun z ↦ by
    induction z with | h x y =>
      rw [Sym2.toFinset_mk_eq]; refine ⟨fun hval ↦ ?_, fun h ↦ ?_⟩
      · have hfin : ({x, y} : Finset (Fin n)) = {i} := Finset.val_inj.mp hval
        have hx : x = i := Finset.mem_singleton.mp (hfin ▸ Finset.mem_insert_self x {y})
        have hy : y = i := Finset.mem_singleton.mp
          (hfin ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        rw [hx, hy]
      · rcases (by simpa [Sym2.eq_iff] using h : x = i ∧ y = i) with ⟨rfl, rfl⟩; simp
  by_cases h : r ≤ i.1 ∧ c s(i, i) = ℓ
  · have hfilt : (((completeLoopedDiff n r).edges.filter fun z ↦ c z = ℓ).filter
        fun z ↦ ((completeLoopedDiff n r).colorSubgraph c ℓ).endpts z = {i}) = {s(i, i)} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨⟨hzE, hcz⟩, hend⟩ ↦ (hsingle z).mp
        ((LoopedMultigraph.colorSubgraph_endpts_of_eq hcz).symm.trans hend |>.symm.trans
          (completeLoopedDiff_endpts_of_mem hzE) |>.symm), ?_⟩
      rintro rfl
      have hzE : s(i, i) ∈ (completeLoopedDiff n r).edges :=
        mk_mem_completeLoopedDiff_edges.mpr (Or.inl h.1)
      exact ⟨⟨hzE, h.2⟩, (LoopedMultigraph.colorSubgraph_endpts_of_eq h.2).trans
        ((completeLoopedDiff_endpts_of_mem hzE).trans ((hsingle s(i, i)).mpr rfl))⟩
    rw [hfilt, Finset.card_singleton]; simp [h]
  · have hemp : (((completeLoopedDiff n r).edges.filter fun z ↦ c z = ℓ).filter
        fun z ↦ ((completeLoopedDiff n r).colorSubgraph c ℓ).endpts z = {i}) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro z hz hend
      obtain ⟨hzE, hcz⟩ := Finset.mem_filter.mp hz
      rw [LoopedMultigraph.colorSubgraph_endpts_of_eq hcz,
        completeLoopedDiff_endpts_of_mem hzE] at hend
      obtain rfl : z = s(i, i) := (hsingle z).mp hend
      exact h ⟨by simpa using mk_mem_completeLoopedDiff_edges.mp hzE, hcz⟩
    rw [hemp, Finset.card_empty]; simp [h]

private def patchMatrix {r n : ℕ} (_hr : r ≤ n) {α : Type*} (M : Matrix (Fin r) (Fin r) α)
    (c : Sym2 (Fin n) → α) : Matrix (Fin n) (Fin n) α :=
  of fun i j ↦ if h : i.1 < r ∧ j.1 < r then M ⟨i.1, h.1⟩ ⟨j.1, h.2⟩ else c s(i, j)
private lemma patchMatrix_extendsTopLeft {r n : ℕ} (hr : r ≤ n) {α : Type*}
    (M : Matrix (Fin r) (Fin r) α) (c : Sym2 (Fin n) → α) :
    ExtendsTopLeft hr M (patchMatrix hr M c) := by
  rw [extendsTopLeft_iff]; intro i j; simp [patchMatrix, i.2, j.2]
private lemma patchMatrix_isSymmetricOff {r n : ℕ} (hr : r ≤ n) {α : Type*}
    (M : Matrix (Fin r) (Fin r) α) (c : Sym2 (Fin n) → α) :
    (IsSymmetricOff r (patchMatrix hr M c)) := by
  rw [isSymmetricOff_iff]; intro i j hij
  simp [patchMatrix, show ¬ (i.1 < r ∧ j.1 < r) by omega,
    show ¬ (j.1 < r ∧ i.1 < r) by omega, Sym2.eq_swap]

private def coloringOfOffSymm (r : ℕ) {n : ℕ} {α : Type*} (N : Matrix (Fin n) (Fin n) α)
    (hoff : (IsSymmetricOff r N)) : Sym2 (Fin n) → α :=
  Sym2.lift
    ⟨fun i j ↦ if i.1 < r ∧ j.1 < r then N (min i j) (max i j) else N i j, fun i j ↦ by
      by_cases h : i.1 < r ∧ j.1 < r
      · simp [h, min_comm, max_comm]
      · simp [h, show ¬ (j.1 < r ∧ i.1 < r) by omega,
          (isSymmetricOff_iff r N).mp hoff i j (by omega)]⟩

private lemma patchMatrix_coloringOfOffSymm {r n : ℕ} (hr : r ≤ n) {α : Type*}
    {M : Matrix (Fin r) (Fin r) α} {N : Matrix (Fin n) (Fin n) α}
    (hext : ExtendsTopLeft hr M N) (hoff : (IsSymmetricOff r N)) :
    patchMatrix hr M (coloringOfOffSymm r N hoff) = N := by
  ext i j; simp only [patchMatrix, of_apply]; split_ifs with h
  · rw [← (extendsTopLeft_iff hr M N).mp hext ⟨i.1, h.1⟩ ⟨j.1, h.2⟩,
      show Fin.castLE hr ⟨i.1, h.1⟩ = i from Fin.ext rfl,
      show Fin.castLE hr ⟨j.1, h.2⟩ = j from Fin.ext rfl]
  · change (if i.1 < r ∧ j.1 < r then N (min i j) (max i j) else N i j) = N i j; simp [h]

private lemma sum_fin_eq_sum_filter_lt {n r : ℕ} (hr : r ≤ n) (f : Fin n → ℕ) :
    ∑ i : Fin r, f (Fin.castLE hr i) =
      ∑ x ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < r), f x :=
  Finset.sum_bij (fun (i : Fin r) _ ↦ Fin.castLE hr i)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ _ _ h ↦ (Fin.castLE_injective hr) h)
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma patchMatrix_rowSymbolCount_of_lt {r n : ℕ} (hr : r ≤ n) {α : Type*}
    (M : Matrix (Fin r) (Fin r) α) (c : Sym2 (Fin n) → α) (i : Fin r) (ℓ : α) :
    (rowSymbolCount (patchMatrix hr M c)) (Fin.castLE hr i) ℓ =
      (rowSymbolCount M) i ℓ +
        ((completeLoopedDiff n r).colorSubgraph c ℓ).degree (Fin.castLE hr i) := by
  classical
  rw [rowSymbolCount_def, rowSymbolCount_def, colorSubgraph_completeLoopedDiff_degree_of_lt c i.2 ℓ]
  let S := Finset.univ.filter fun j : Fin n ↦ (patchMatrix hr M c) (Fin.castLE hr i) j = ℓ
  have hpart :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun j : Fin n ↦ j.1 < r)).symm
  change S.card = _; rw [hpart]; congr 1
  · refine Finset.card_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin r))
      (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j₀ hj₀ ↦ ⟨Fin.castLE hr j₀, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE, j₀.2,
          and_true, patchMatrix, of_apply, i.2, ↓reduceDIte]
        exact (Finset.mem_filter.mp hj₀).2, Fin.ext rfl⟩)
    obtain ⟨hjS, hjlt⟩ := Finset.mem_filter.mp hj
    have hval := (Finset.mem_filter.mp hjS).2
    simp only [patchMatrix, of_apply, Fin.val_castLE, i.2, hjlt, and_self, ↓reduceDIte] at hval
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩
  · congr 1; ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, patchMatrix, of_apply,
      Fin.val_castLE, i.2, true_and]
    by_cases hjlt : j.1 < r
    · simp [hjlt, show ¬ r ≤ j.1 by omega]
    · simp [hjlt, show r ≤ j.1 by omega, and_comm]

private lemma patchMatrix_rowSymbolCount_of_le {r n : ℕ} (hr : r ≤ n) {α : Type*}
    (M : Matrix (Fin r) (Fin r) α) (c : Sym2 (Fin n) → α) {i : Fin n} (hi : r ≤ i.1) (ℓ : α) :
    (rowSymbolCount (patchMatrix hr M c)) i ℓ =
      ((completeLoopedDiff n r).colorSubgraph c ℓ).degree i := by
  classical
  rw [rowSymbolCount_def, colorSubgraph_completeLoopedDiff_degree_of_le c hi ℓ]
  congr 1; ext j; simp [patchMatrix, show ¬ i.1 < r by omega]

private lemma patchMatrix_symbolCount {r n : ℕ} (hr : r ≤ n) {α : Type*}
    (M : Matrix (Fin r) (Fin r) α) (c : Sym2 (Fin n) → α) (ℓ : α) :
    (symbolCount (patchMatrix hr M c)) ℓ =
      (symbolCount M) ℓ +
        ((completeLoopedDiff n r).colorSubgraph c ℓ).oneLoops.card +
        2 * ((completeLoopedDiff n r).colorSubgraph c ℓ).twoEdges.card := by
  have hhand := ((completeLoopedDiff n r).colorSubgraph c ℓ
    ).sum_degree_eq_card_oneLoops_add_two_mul_card_twoEdges
  rw [LoopedMultigraph.colorSubgraph_verts, completeLoopedDiff_verts] at hhand
  rw [add_assoc, ← hhand, ← (sum_rowSymbolCount_eq_symbolCount (patchMatrix hr M c)) ℓ,
    ← (sum_rowSymbolCount_eq_symbolCount M) ℓ,
    ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin n ↦ i.1 < r),
    ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin n ↦ i.1 < r)
      (f := fun i ↦ ((completeLoopedDiff n r).colorSubgraph c ℓ).degree i),
    ← add_assoc]
  congr 1
  · rw [← sum_fin_eq_sum_filter_lt hr, ← sum_fin_eq_sum_filter_lt hr, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ patchMatrix_rowSymbolCount_of_lt hr M c i ℓ
  · exact Finset.sum_congr rfl fun i hi ↦
      patchMatrix_rowSymbolCount_of_le hr M c (Nat.le_of_not_lt (Finset.mem_filter.mp hi).2) ℓ

private lemma patchMatrix_diagTailCount {r n : ℕ} (hr : r ≤ n) {α : Type*}
    (M : Matrix (Fin r) (Fin r) α) (c : Sym2 (Fin n) → α) (ℓ : α) :
    (diagTailCount r (patchMatrix hr M c)) ℓ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1),
        ((completeLoopedDiff n r).colorSubgraph c ℓ).loopOneMult i := by
  classical
  rw [diagTailCount_def]; simp_rw [colorSubgraph_completeLoopedDiff_loopOneMult]
  rw [← Finset.card_filter, Finset.filter_filter]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, patchMatrix, of_apply]
  by_cases hi : r ≤ i.1 <;> [simp [hi, show ¬ i.1 < r by omega]; simp [hi]]

private lemma colorSubgraph_completeLoopedDiff_oneLoops_card (n r : ℕ) {α : Type*}
    (c : Sym2 (Fin n) → α) (ℓ : α) :
    ((completeLoopedDiff n r).colorSubgraph c ℓ).oneLoops.card =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1),
        ((completeLoopedDiff n r).colorSubgraph c ℓ).loopOneMult i := by
  classical
  rw [LoopedMultigraph.card_oneLoops_eq_sum_loopOneMult,
    LoopedMultigraph.colorSubgraph_verts, completeLoopedDiff_verts]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
  rw [colorSubgraph_completeLoopedDiff_loopOneMult]; simp [show ¬ r ≤ i.1 by simpa using hi]

end DiffGraphHelpers

/-! ### 2. Necessity of Equitable $(\boldsymbol{\rho}, \boldsymbol{d})$-Admissibility -/

section NecessityOfAdmissibility

private lemma diff_loopOne_add_head_le_tail (n r : ℕ) {α : Type*} (c : Sym2 (Fin n) → α) (ℓ : α) :
    let F := completeLoopedDiff n r
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1), (F.colorSubgraph c ℓ).loopOneMult i) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < r), (F.colorSubgraph c ℓ).degree i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1), (F.colorSubgraph c ℓ).degree i := by
  classical
  intro F
  let tailVerts := (Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ r ≤ i.1
  let headVerts := (Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ i.1 < r
  dsimp only [F]
  simp_rw [colorSubgraph_completeLoopedDiff_loopOneMult, LoopedMultigraph.colorSubgraph_degree_eq]
  let Ec := (completeLoopedDiff n r).edges.filter fun e ↦ c e = ℓ
  have h1 : (∑ i ∈ tailVerts, if r ≤ i.1 ∧ c s(i, i) = ℓ then 1 else 0) =
      ∑ z ∈ Ec, if z.IsDiag then 1 else 0 := by
    rw [← Finset.card_filter, ← Finset.card_filter]
    refine Finset.card_bij (fun i _ ↦ s(i, i))
      (fun i hi ↦ by
        obtain ⟨hi1, _, hc⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨mk_mem_completeLoopedDiff_edges.mpr
            (Or.inl (Finset.mem_filter.mp hi1).2), hc⟩, Sym2.mk_isDiag_iff.mpr rfl⟩)
      (fun _ _ _ _ h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1)
      (fun z hz ↦ ?_)
    obtain ⟨hzEc, hdiag⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzE, hcz⟩ := Finset.mem_filter.mp hzEc
    induction z with | h x y =>
      obtain rfl : x = y := Sym2.mk_isDiag_iff.mp hdiag
      have hxr : r ≤ x.1 := by simpa using mk_mem_completeLoopedDiff_edges.mp hzE
      exact ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxr⟩, hxr, hcz⟩, rfl⟩
  rw [h1, Finset.sum_comm (s := headVerts), Finset.sum_comm (s := tailVerts),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  have hzE := (Finset.mem_filter.mp hz).1
  simp_rw [completeLoopedDiff_count_of_mem hzE, ← Finset.card_filter]
  induction z with | h x y =>
    have hxy_r := mk_mem_completeLoopedDiff_edges.mp hzE
    by_cases hxy : x = y
    · subst hxy; have hxr : r ≤ x.1 := by omega
      have hflt0 : (headVerts.filter fun i ↦ i ∈ s(x, x)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i hi hm ↦ by
          have := (Finset.mem_filter.mp hi).2; obtain rfl : i = x := by simpa using hm
          omega
      rw [hflt0, Finset.card_empty, add_zero]; simp only [Sym2.mk_isDiag_iff, ↓reduceIte]
      exact Finset.one_le_card.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxr⟩, by simp⟩⟩
    · simp only [Sym2.mk_isDiag_iff, hxy, ↓reduceIte, zero_add]
      have hle1 : (headVerts.filter fun i ↦ i ∈ s(x, y)).card ≤ 1 := Finset.card_le_one.mpr
        fun a ha b hb ↦ by
          have hax := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          have hbx := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
          rcases Sym2.mem_iff.mp (Finset.mem_filter.mp ha).2 with rfl | rfl <;>
            rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hb).2 with rfl | rfl <;> omega
      have hge1 : 1 ≤ (tailVerts.filter fun i ↦ i ∈ s(x, y)).card := by
        rcases hxy_r with hxr | hyr
        · exact Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxr⟩, Sym2.mem_mk_left x y⟩⟩
        · exact Finset.one_le_card.mpr ⟨y, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyr⟩, Sym2.mem_mk_right x y⟩⟩
      omega

/-- If an `r × r` array `M` extends in the top-left corner to an `n × n` equitable `ρ`-Latin square
`N` (`1 ≤ n`, `r ≤ n`, `IsSymbolBudget n ρ`) that is symmetric off `M` and has diagonal tail `d`,
then `M` is equitably `(ρ, d)`-admissible (`NCond0`--`NCond3`). -/
theorem isEquitablyAdmissible_of_extends {n r k : ℕ} (hn : 1 ≤ n) (hr : r ≤ n)
    {ρ d : Fin k → ℕ} (hρ : IsSymbolBudget n ρ)
    {M : Matrix (Fin r) (Fin r) (Fin k)} {N : Matrix (Fin n) (Fin n) (Fin k)}
    (hext : ExtendsTopLeft hr M N) (hoff : (IsSymmetricOff r N))
    (hN : (IsEquitableRhoLatinSquare ρ N)) (htail : (HasDiagonalTail r d N)) :
    (IsEquitablyAdmissible n ρ d M) := by
  obtain ⟨hbud_pos, hbud_sum⟩ := (isSymbolBudget_iff n ρ).mp hρ
  obtain ⟨hN_tot, hN_row, _⟩ := (isEquitableRhoLatinSquare_iff ρ N).mp hN
  have hd_le := (hasDiagonalTail_iff r d N).mp htail
  let c := coloringOfOffSymm r N hoff
  have hN_eq : patchMatrix hr M c = N := patchMatrix_coloringOfOffSymm hr hext hoff
  let F := completeLoopedDiff n r
  have hsym_decomp : ∀ ℓ : Fin k,
      ρ ℓ = (symbolCount M) ℓ + (diagTailCount r N) ℓ +
        2 * (F.colorSubgraph c ℓ).twoEdges.card := fun ℓ ↦ by
    have h1 := patchMatrix_symbolCount hr M c ℓ; have h2 := patchMatrix_diagTailCount hr M c ℓ
    have h3 := colorSubgraph_completeLoopedDiff_oneLoops_card n r c ℓ
    rw [hN_eq, hN_tot ℓ] at h1; rw [hN_eq] at h2; dsimp only [F]; omega
  rw [isEquitablyAdmissible_iff]
  refine ⟨(nCond0_iff ρ d M).mpr fun ℓ ↦ ?_, (nCond1_iff n ρ d M).mpr fun ℓ ↦ ?_,
    (nCond2_iff n ρ d M).mpr ?_, nCond3_of_sum_eq_sq hbud_sum M⟩
  · have := hsym_decomp ℓ; have := hd_le ℓ; omega
  · let tailVerts := (Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ r ≤ i.1
    let headVerts := (Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ i.1 < r
    have hcard_tail : tailVerts.card = n - r := card_fin_filter_ge n r
    have htsum : ∑ i ∈ tailVerts, (rowSymbolCount N) i ℓ =
        ∑ i ∈ tailVerts, (F.colorSubgraph c ℓ).degree i :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [← hN_eq]; exact patchMatrix_rowSymbolCount_of_le hr M c (Finset.mem_filter.mp hi).2 ℓ
    have hsum_F : ∑ i ∈ headVerts, (F.colorSubgraph c ℓ).degree i +
        ∑ i ∈ tailVerts, (rowSymbolCount N) i ℓ = ρ ℓ - (symbolCount M) ℓ := by
      have hhand := (F.colorSubgraph c ℓ).sum_degree_eq_card_oneLoops_add_two_mul_card_twoEdges
      rw [LoopedMultigraph.colorSubgraph_verts, completeLoopedDiff_verts] at hhand
      have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n ↦ i.1 < r) (f := fun i ↦ (F.colorSubgraph c ℓ).degree i)).symm
      have hnot : ((Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ ¬ i.1 < r) =
          tailVerts := by ext i; simp [tailVerts]
      rw [hnot] at hsplit
      rw [htsum, ← hsplit, hhand, colorSubgraph_completeLoopedDiff_oneLoops_card n r c ℓ,
        ← patchMatrix_diagTailCount hr M c ℓ, hN_eq]
      have := hsym_decomp ℓ; omega
    have hlo : ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ ≤ (ρ ℓ : ℤ) - (symbolCount M) ℓ := by
      have hsum_lo : ∑ _i ∈ tailVerts, ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ ≤
          ∑ i ∈ tailVerts, ((rowSymbolCount N) i ℓ : ℤ) :=
        Finset.sum_le_sum fun i _ ↦ (hN_row i ℓ).1
      rw [Finset.sum_const, hcard_tail, nsmul_eq_mul, Nat.cast_sub hr, ← Nat.cast_sum] at hsum_lo
      have hdec := hsym_decomp ℓ
      have hsub_cast : ((ρ ℓ - (symbolCount M) ℓ : ℕ) : ℤ) = (ρ ℓ : ℤ) - (symbolCount M) ℓ :=
        Nat.cast_sub (by omega)
      exact hsum_lo.trans (hsub_cast ▸ Int.ofNat_le.mpr (by omega))
    have hhead_le_tail : (diagTailCount r N) ℓ + ∑ i ∈ headVerts, (F.colorSubgraph c ℓ).degree i ≤
        ∑ i ∈ tailVerts, (rowSymbolCount N) i ℓ := by
      rw [htsum, ← hN_eq, patchMatrix_diagTailCount hr M c ℓ]
      exact diff_loopOne_add_head_le_tail n r c ℓ
    have hceil_pos : 0 < ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ :=
      Int.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr (hbud_pos ℓ)) (Nat.cast_pos.mpr hn))
    let u : ℕ := ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉.toNat
    have hu_cast : (u : ℤ) = ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ := Int.toNat_of_nonneg hceil_pos.le
    have htail_le_u : ∑ i ∈ tailVerts, (rowSymbolCount N) i ℓ ≤ (n - r) * u := by
      calc
        ∑ i ∈ tailVerts, (rowSymbolCount N) i ℓ ≤ ∑ _i ∈ tailVerts, u :=
          Finset.sum_le_sum fun i _ ↦ Int.ofNat_le.mp (hu_cast ▸ (hN_row i ℓ).2)
        _ = (n - r) * u := by rw [Finset.sum_const, hcard_tail, smul_eq_mul]
    have hhi_nat : (ρ ℓ - (symbolCount M) ℓ) + d ℓ ≤ 2 * ((n - r) * u) := by
      have := hd_le ℓ; omega
    have hdec := hsym_decomp ℓ
    have hcast : (((ρ ℓ - (symbolCount M) ℓ) + d ℓ : ℕ) : ℤ) ≤
        ((2 * ((n - r) * u) : ℕ) : ℤ) := Int.ofNat_le.mpr hhi_nat
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hr, hu_cast] at hcast
    push_cast at hcast; exact ⟨hlo, by linarith⟩
  · classical
    have hpt : ∀ ℓ : Fin k,
        d ℓ + (if ℓ ∈ (oddSlackSymbols ρ d M) then 1 else 0) ≤ (diagTailCount r N) ℓ := fun ℓ ↦ by
      have hdl := hd_le ℓ; have hdec := hsym_decomp ℓ
      by_cases hodd : ℓ ∈ (oddSlackSymbols ρ d M)
      · simp only [hodd, ↓reduceIte]
        have hndvd := (mem_oddSlackSymbols_iff ρ d M ℓ).mp hodd
        have hne : d ℓ ≠ (diagTailCount r N) ℓ := fun heq ↦
          hndvd ⟨(F.colorSubgraph c ℓ).twoEdges.card, by omega⟩
        omega
      · simp only [hodd, ↓reduceIte, add_zero]; exact hdl
    have h1 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦ hpt ℓ
    rw [Finset.sum_add_distrib, ← Finset.card_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, (sum_diagTailCount r N)] at h1
    have hcast := Int.ofNat_le.mpr h1
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sub hr] at hcast; linarith

end NecessityOfAdmissibility

/-! ### 3. Section 3 Equivalence with Edge-Colorings of $F = \mathbb{K}_n \setminus \mathbb{K}_r$ -/

section DiffCompletionColoring

/-- An edge-coloring `c : Sym2 (Fin n) → Fin k` of $F = \mathbb{K}_n \setminus \mathbb{K}_r$
(`completeLoopedDiff n r`) is a completion edge-coloring for `(ρ, d, M)` when vertex color degrees
extend `M` almost regularly to `(ρ ℓ : ℚ) / n`, looped edge weights complete `symbolCount M ℓ` to
`ρ ℓ`, and at least `d ℓ` tail $1$-loops receive color `ℓ`. -/
def IsDiffCompletionColoring (n : ℕ) {r k : ℕ} (hr : r ≤ n) (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (c : Sym2 (Fin n) → Fin k) : Prop :=
  (∀ (i : Fin r) (ℓ : Fin k), FloorRing.ApproxEq
    ((((rowSymbolCount M) i ℓ + ((completeLoopedDiff n r).colorSubgraph c ℓ).degree
      (Fin.castLE hr i) : ℕ) : ℤ) : ℚ) ((ρ ℓ : ℚ) / (n : ℚ))) ∧
  (∀ i : Fin n, r ≤ i.1 → ∀ ℓ : Fin k, FloorRing.ApproxEq
    ((((completeLoopedDiff n r).colorSubgraph c ℓ).degree i : ℤ) : ℚ)
    ((ρ ℓ : ℚ) / (n : ℚ))) ∧
  (∀ ℓ : Fin k, (symbolCount M) ℓ +
    ((completeLoopedDiff n r).colorSubgraph c ℓ).oneLoops.card +
    2 * ((completeLoopedDiff n r).colorSubgraph c ℓ).twoEdges.card = ρ ℓ) ∧
  ∀ ℓ : Fin k, d ℓ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1),
    ((completeLoopedDiff n r).colorSubgraph c ℓ).loopOneMult i

/-- Definitional unfolding of `IsDiffCompletionColoring`. -/
lemma isDiffCompletionColoring_def (n : ℕ) {r k : ℕ} (hr : r ≤ n) (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (c : Sym2 (Fin n) → Fin k) :
    (IsDiffCompletionColoring n hr ρ d M) c ↔
      (∀ (i : Fin r) (ℓ : Fin k), FloorRing.ApproxEq
        ((((rowSymbolCount M) i ℓ +
          ((completeLoopedDiff n r).colorSubgraph c ℓ).degree
            (Fin.castLE hr i) : ℕ) : ℤ) : ℚ) ((ρ ℓ : ℚ) / (n : ℚ))) ∧
      (∀ i : Fin n, r ≤ i.1 → ∀ ℓ : Fin k, FloorRing.ApproxEq
        ((((completeLoopedDiff n r).colorSubgraph c ℓ).degree i : ℤ) : ℚ)
        ((ρ ℓ : ℚ) / (n : ℚ))) ∧
      (∀ ℓ : Fin k, (symbolCount M) ℓ +
        ((completeLoopedDiff n r).colorSubgraph c ℓ).oneLoops.card +
        2 * ((completeLoopedDiff n r).colorSubgraph c ℓ).twoEdges.card = ρ ℓ) ∧
      ∀ ℓ : Fin k, d ℓ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1),
        ((completeLoopedDiff n r).colorSubgraph c ℓ).loopOneMult i := Iff.rfl

/-- Characterization of `IsDiffCompletionColoring`. -/
@[simp, grind =] lemma isDiffCompletionColoring_iff (n : ℕ) {r k : ℕ} (hr : r ≤ n) (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (c : Sym2 (Fin n) → Fin k) :
    (IsDiffCompletionColoring n hr ρ d M) c ↔
      (∀ (i : Fin r) (ℓ : Fin k), FloorRing.ApproxEq
        ((((rowSymbolCount M) i ℓ +
          ((completeLoopedDiff n r).colorSubgraph c ℓ).degree
            (Fin.castLE hr i) : ℕ) : ℤ) : ℚ) ((ρ ℓ : ℚ) / (n : ℚ))) ∧
      (∀ i : Fin n, r ≤ i.1 → ∀ ℓ : Fin k, FloorRing.ApproxEq
        ((((completeLoopedDiff n r).colorSubgraph c ℓ).degree i : ℤ) : ℚ)
        ((ρ ℓ : ℚ) / (n : ℚ))) ∧
      (∀ ℓ : Fin k, (symbolCount M) ℓ +
        ((completeLoopedDiff n r).colorSubgraph c ℓ).oneLoops.card +
        2 * ((completeLoopedDiff n r).colorSubgraph c ℓ).twoEdges.card = ρ ℓ) ∧
      ∀ ℓ : Fin k, d ℓ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1),
        ((completeLoopedDiff n r).colorSubgraph c ℓ).loopOneMult i := Iff.rfl

/-- An externally symmetric `r × r` array `M` (`r ≤ n`) extends in the top-left corner to an
`n × n` equitable `ρ`-Latin square symmetric off `M` with diagonal tail `d` if and only if
$F = \mathbb{K}_n \setminus \mathbb{K}_r$ admits a completion edge-coloring satisfying
`IsDiffCompletionColoring`. -/
theorem exists_extends_iff_diffCompletionColoring {n r k : ℕ} (hr : r ≤ n)
    {ρ d : Fin k → ℕ} {M : Matrix (Fin r) (Fin r) (Fin k)}
    (hM_symm : (IsExternallySymmetric M)) :
    (∃ N : Matrix (Fin n) (Fin n) (Fin k),
      ExtendsTopLeft hr M N ∧ (IsSymmetricOff r N) ∧
        (IsEquitableRhoLatinSquare ρ N) ∧ (HasDiagonalTail r d N)) ↔
      ∃ c : Sym2 (Fin n) → Fin k, (IsDiffCompletionColoring n hr ρ d M) c := by
  constructor
  · rintro ⟨N, hext, hoff, hN, htail⟩
    let c := coloringOfOffSymm r N hoff
    have hN_eq : patchMatrix hr M c = N := patchMatrix_coloringOfOffSymm hr hext hoff
    obtain ⟨hN_tot, hN_row, _⟩ := (isEquitableRhoLatinSquare_iff ρ N).mp hN
    refine ⟨c, (isDiffCompletionColoring_iff n hr ρ d M c).mpr ⟨fun i ℓ ↦ ?_, fun i hir ℓ ↦ ?_,
      fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩⟩
    · rw [← patchMatrix_rowSymbolCount_of_lt hr M c i ℓ, hN_eq, FloorRing.intCast_approxEq_iff]
      exact hN_row (Fin.castLE hr i) ℓ
    · rw [← patchMatrix_rowSymbolCount_of_le hr M c hir ℓ, hN_eq, FloorRing.intCast_approxEq_iff]
      exact hN_row i ℓ
    · rw [← patchMatrix_symbolCount hr M c ℓ, hN_eq]; exact hN_tot ℓ
    · rw [← patchMatrix_diagTailCount hr M c ℓ, hN_eq]
      exact (hasDiagonalTail_iff r d N).mp htail ℓ
  · rintro ⟨c, hc⟩
    obtain ⟨hhead, htail_deg, htot, hloop⟩ := (isDiffCompletionColoring_iff n hr ρ d M c).mp hc
    let N := patchMatrix hr M c
    have hext : ExtendsTopLeft hr M N := patchMatrix_extendsTopLeft hr M c
    have hoff : (IsSymmetricOff r N) := patchMatrix_isSymmetricOff hr M c
    have hN_ext := hM_symm.isExternallySymmetric_of_extendsTopLeft_isSymmetricOff hext hoff
    have hrow : ∀ (i : Fin n) (ℓ : Fin k),
        ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ ≤ ((rowSymbolCount N) i ℓ : ℤ) ∧
          ((rowSymbolCount N) i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ := fun i ℓ ↦ by
      by_cases hi : i.1 < r
      · rw [← show Fin.castLE hr ⟨i.1, hi⟩ = i from Fin.ext rfl,
          patchMatrix_rowSymbolCount_of_lt hr M c ⟨i.1, hi⟩ ℓ, ← FloorRing.intCast_approxEq_iff]
        exact hhead ⟨i.1, hi⟩ ℓ
      · rw [patchMatrix_rowSymbolCount_of_le hr M c (Nat.le_of_not_lt hi) ℓ,
          ← FloorRing.intCast_approxEq_iff]
        exact htail_deg i (Nat.le_of_not_lt hi) ℓ
    exact ⟨N, hext, hoff, (isEquitableRhoLatinSquare_iff ρ N).mpr
      ⟨fun ℓ ↦ (patchMatrix_symbolCount hr M c ℓ).trans (htot ℓ), hrow,
        fun j ℓ ↦ (isExternallySymmetric_iff N).mp hN_ext j ℓ ▸ hrow j ℓ⟩,
      (hasDiagonalTail_iff r d N).mpr fun ℓ ↦ (patchMatrix_diagTailCount hr M c ℓ).symm ▸ hloop ℓ⟩
end DiffCompletionColoring

/-! ### 4. Claim 1: Amalgamated Graph $G$ and Detachment Equivalence -/

section AmalgCompletionColoring

/-- The amalgamated looped multigraph $G$ on `Fin r ⊕ Unit` obtained from `completeLoopedDiff n r`
by fixing `{0, ..., r - 1}` as `Sum.inl` and amalgamating all tail vertices `{i : Fin n | r ≤ i.1}`
into `Sum.inr ()`. -/
noncomputable def amalgCompleteLoopedDiff (n r : ℕ) :
    LoopedMultigraph (Fin r ⊕ Unit) (Sym2 (Fin n)) :=
  (completeLoopedDiff n r).mapVerts
    (fun i : Fin n ↦ if h : i.1 < r then .inl ⟨i.1, h⟩ else .inr ())
    Finset.univ (fun _ _ ↦ Finset.mem_univ _)

/-- Definitional unfolding of `amalgCompleteLoopedDiff`. -/
lemma amalgCompleteLoopedDiff_def (n r : ℕ) :
    amalgCompleteLoopedDiff n r =
      (completeLoopedDiff n r).mapVerts
        (fun i : Fin n ↦ if h : i.1 < r then .inl ⟨i.1, h⟩ else .inr ())
        Finset.univ (fun _ _ ↦ Finset.mem_univ _) := rfl

@[simp, grind =] lemma amalgCompleteLoopedDiff_verts (n r : ℕ) :
    (amalgCompleteLoopedDiff n r).verts = Finset.univ := rfl
@[simp, grind =] lemma amalgCompleteLoopedDiff_edges (n r : ℕ) :
    (amalgCompleteLoopedDiff n r).edges = (completeLoopedDiff n r).edges := rfl
@[simp, grind =] lemma amalgCompleteLoopedDiff_oneLoops (n r : ℕ) :
    (amalgCompleteLoopedDiff n r).oneLoops = (completeLoopedDiff n r).oneLoops := by
  rw [amalgCompleteLoopedDiff_def, LoopedMultigraph.mapVerts_oneLoops]
@[simp, grind =] lemma amalgCompleteLoopedDiff_twoEdges (n r : ℕ) :
    (amalgCompleteLoopedDiff n r).twoEdges = (completeLoopedDiff n r).twoEdges := by
  rw [amalgCompleteLoopedDiff_def, LoopedMultigraph.mapVerts_twoEdges]

private lemma filter_amalg_inr (n r : ℕ) :
    (Finset.univ : Finset (Fin n)).filter
      (fun i : Fin n ↦ (if h : i.1 < r then (.inl ⟨i.1, h⟩ : Fin r ⊕ Unit) else .inr ()) =
        .inr ()) = Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h <;> [simp [show ¬ r ≤ i.1 by omega]; simp [Nat.le_of_not_lt h]]

private lemma filter_amalg_inl {n r : ℕ} (hr : r ≤ n) (i : Fin r) :
    (Finset.univ : Finset (Fin n)).filter
      (fun x : Fin n ↦ (if h : x.1 < r then (.inl ⟨x.1, h⟩ : Fin r ⊕ Unit) else .inr ()) =
        .inl i) = {Fin.castLE hr i} := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  split_ifs with h
  · simp only [Sum.inl.injEq]; exact ⟨fun hx ↦ Fin.ext (by simpa using congrArg Fin.val hx),
      fun hx ↦ Fin.ext (by simpa using congrArg Fin.val hx)⟩
  · simp [show x ≠ Fin.castLE hr i from fun hx ↦ h (hx ▸ i.2)]

/-- In the amalgamated graph $G$, the amalgamated tail vertex `.inr ()` carries `n - r` $1$-loops.
-/
@[simp] theorem amalgCompleteLoopedDiff_loopOneMult_inr (n r : ℕ) :
    (amalgCompleteLoopedDiff n r).loopOneMult (.inr ()) = n - r := by
  rw [amalgCompleteLoopedDiff_def, LoopedMultigraph.mapVerts_loopOneMult,
    completeLoopedDiff_verts, filter_amalg_inr]
  have h1 : ∀ x ∈ (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ r ≤ i.1),
      (completeLoopedDiff n r).loopOneMult x = 1 :=
    fun _ hx ↦ completeLoopedDiff_loopOneMult_of_le (Finset.mem_filter.mp hx).2
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, card_fin_filter_ge]

/-- In the amalgamated graph $G$, each top-left vertex `.inl i` is joined to `.inr ()` by `n - r`
parallel links. -/
@[simp] theorem amalgCompleteLoopedDiff_edgeMult_inl_inr (n r : ℕ) (i : Fin r) :
    (amalgCompleteLoopedDiff n r).edgeMult (.inl i) (.inr ()) = n - r := by
  by_cases hr : r ≤ n
  · rw [amalgCompleteLoopedDiff_def]
    have hmap := (completeLoopedDiff n r).mapVerts_edgeMult_singleton_left
      (fun x : Fin n ↦ if h : x.1 < r then (.inl ⟨x.1, h⟩ : Fin r ⊕ Unit) else .inr ())
      Finset.univ (fun _ _ ↦ Finset.mem_univ _) (u := Fin.castLE hr i) (u' := .inl i)
      (w' := .inr ()) (Finset.mem_univ _) (by simp [i.2])
      (fun x _ hx ↦ by
        have hm : x ∈ (Finset.univ : Finset (Fin n)).filter
            (fun y : Fin n ↦ (if h : y.1 < r then (.inl ⟨y.1, h⟩ : Fin r ⊕ Unit) else .inr ()) =
              .inl i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        rwa [filter_amalg_inl hr i, Finset.mem_singleton] at hm) (by simp)
    rw [hmap, completeLoopedDiff_verts, filter_amalg_inr]
    have h1 : ∀ x ∈ (Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ r ≤ j.1),
        (completeLoopedDiff n r).edgeMult (Fin.castLE hr i) x = 1 := fun x hx ↦ by
      have hxr := (Finset.mem_filter.mp hx).2
      have hne : Fin.castLE hr i ≠ x := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; have := i.2; omega
      rw [completeLoopedDiff_edgeMult_of_ne hne]
      exact ite_eq_left_iff.mpr fun hn ↦ (hn (Or.inr hxr)).elim
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, card_fin_filter_ge]
  · rw [LoopedMultigraph.edgeMult_eq_card_filter]
    have hemp : ((amalgCompleteLoopedDiff n r).edges.filter
        fun e ↦ (amalgCompleteLoopedDiff n r).endpts e = {.inl i, .inr ()}) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro e _ hend
      have hmem : (.inr () : Fin r ⊕ Unit) ∈ (amalgCompleteLoopedDiff n r).endpts e := by
        rw [hend]; simp
      rw [amalgCompleteLoopedDiff_def, LoopedMultigraph.mapVerts_endpts] at hmem
      obtain ⟨x, _, hφx⟩ := Multiset.mem_map.mp hmem; simp [show x.1 < r by omega] at hφx
    rw [hemp, Finset.card_empty]; omega

private lemma two_mul_choose_two_nat (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases k with | zero => simp | succ k' => simp only [Nat.add_sub_cancel] at ih ⊢; ring

/-- In the amalgamated graph $G$, the amalgamated tail vertex `.inr ()` carries `(n - r).choose 2`
$2$-loops. -/
@[simp] theorem amalgCompleteLoopedDiff_loopTwoMult_inr (n r : ℕ) :
    (amalgCompleteLoopedDiff n r).loopTwoMult (.inr ()) = (n - r).choose 2 := by
  have h2 := (completeLoopedDiff n r).two_mul_mapVerts_loopTwoMult
    (fun i : Fin n ↦ if h : i.1 < r then (.inl ⟨i.1, h⟩ : Fin r ⊕ Unit) else .inr ())
    Finset.univ (fun _ _ ↦ Finset.mem_univ _) (.inr ())
  rw [← amalgCompleteLoopedDiff_def, completeLoopedDiff_verts,
    filter_amalg_inr] at h2
  simp only [completeLoopedDiff_loopTwoMult, Finset.sum_const_zero, mul_zero,
    zero_add] at h2
  let A := (Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦ r ≤ i.1
  have hA_card : A.card = n - r := card_fin_filter_ge n r
  have hinner : ∀ x ∈ A,
      ∑ y ∈ A.erase x, (completeLoopedDiff n r).edgeMult x y = (n - r) - 1 :=
    fun x hx ↦ by
      have h1 : ∀ y ∈ A.erase x, (completeLoopedDiff n r).edgeMult x y = 1 :=
        fun y hy ↦ by
          rw [completeLoopedDiff_edgeMult_of_ne (Finset.mem_erase.mp hy).1.symm]
          exact ite_eq_left_iff.mpr fun hn ↦ (hn (Or.inl (Finset.mem_filter.mp hx).2)).elim
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem hx, hA_card]
  change 2 * (amalgCompleteLoopedDiff n r).loopTwoMult (.inr ()) =
    ∑ x ∈ A, ∑ y ∈ A.erase x, (completeLoopedDiff n r).edgeMult x y at h2
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, hA_card, smul_eq_mul,
    ← two_mul_choose_two_nat (n - r)] at h2; omega

/-- An edge-coloring `c : Sym2 (Fin n) → Fin k` of the amalgamated graph $G$
(`amalgCompleteLoopedDiff n r`) is an amalgamated completion edge-coloring for `(ρ, d, M)` when
top-left degrees extend `M` almost regularly to `(ρ ℓ : ℚ) / n`, the average color-`ℓ` degree
`(deg_G(ℓ)(.inr ()) : ℚ) / (n - r)` is nearly equal to `(ρ ℓ : ℚ) / n`, looped edge weights
complete `symbolCount M ℓ` to `ρ ℓ`, and at least `d ℓ` $1$-loops at `.inr ()` have color `ℓ`. -/
def IsAmalgCompletionColoring (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (c : Sym2 (Fin n) → Fin k) : Prop :=
  (∀ (i : Fin r) (ℓ : Fin k), FloorRing.ApproxEq
    ((((rowSymbolCount M) i ℓ +
      ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).degree (.inl i) : ℕ) : ℤ) : ℚ)
    ((ρ ℓ : ℚ) / (n : ℚ))) ∧
  (∀ ℓ : Fin k, FloorRing.ApproxEq
    ((((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).degree (.inr ()) : ℚ) / ((n - r : ℕ) : ℚ))
    ((ρ ℓ : ℚ) / (n : ℚ))) ∧
  (∀ ℓ : Fin k, (symbolCount M) ℓ +
    ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).oneLoops.card +
    2 * ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).twoEdges.card = ρ ℓ) ∧
  ∀ ℓ : Fin k, d ℓ ≤ ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).loopOneMult (.inr ())

/-- Definitional unfolding of `IsAmalgCompletionColoring`. -/
lemma isAmalgCompletionColoring_def (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (c : Sym2 (Fin n) → Fin k) :
    (IsAmalgCompletionColoring n ρ d M) c ↔
      (∀ (i : Fin r) (ℓ : Fin k), FloorRing.ApproxEq
        ((((rowSymbolCount M) i ℓ +
          ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).degree (.inl i) : ℕ) : ℤ) : ℚ)
        ((ρ ℓ : ℚ) / (n : ℚ))) ∧
      (∀ ℓ : Fin k, FloorRing.ApproxEq
        ((((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).degree (.inr ()) : ℚ) /
          ((n - r : ℕ) : ℚ)) ((ρ ℓ : ℚ) / (n : ℚ))) ∧
      (∀ ℓ : Fin k, (symbolCount M) ℓ +
        ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).oneLoops.card +
        2 * ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).twoEdges.card = ρ ℓ) ∧
      ∀ ℓ : Fin k,
        d ℓ ≤ ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).loopOneMult (.inr ()) := Iff.rfl

/-- Characterization of `IsAmalgCompletionColoring`. -/
@[simp, grind =] lemma isAmalgCompletionColoring_iff (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (c : Sym2 (Fin n) → Fin k) :
    (IsAmalgCompletionColoring n ρ d M) c ↔
      (∀ (i : Fin r) (ℓ : Fin k), FloorRing.ApproxEq
        ((((rowSymbolCount M) i ℓ +
          ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).degree (.inl i) : ℕ) : ℤ) : ℚ)
        ((ρ ℓ : ℚ) / (n : ℚ))) ∧
      (∀ ℓ : Fin k, FloorRing.ApproxEq
        ((((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).degree (.inr ()) : ℚ) /
          ((n - r : ℕ) : ℚ)) ((ρ ℓ : ℚ) / (n : ℚ))) ∧
      (∀ ℓ : Fin k, (symbolCount M) ℓ +
        ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).oneLoops.card +
        2 * ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).twoEdges.card = ρ ℓ) ∧
      ∀ ℓ : Fin k,
        d ℓ ≤ ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).loopOneMult (.inr ()) := Iff.rfl

private lemma sym2_eq_of_toFinset_val_eq {n : ℕ} {z₁ z₂ : Sym2 (Fin n)}
    (h : z₁.toFinset.val = z₂.toFinset.val) : z₁ = z₂ := by
  have hfin : z₁.toFinset = z₂.toFinset := Finset.val_inj.mp h
  induction z₁ with
  | h a b => induction z₂ with | h x y =>
    have hab : ∀ u, u ∈ s(a, b) ↔ u ∈ s(x, y) := fun u ↦ by
      simpa only [Sym2.mem_toFinset] using Finset.ext_iff.mp hfin u
    have ha := Sym2.mem_iff.mp ((hab a).mp (Sym2.mem_mk_left a b))
    have hb := Sym2.mem_iff.mp ((hab b).mp (Sym2.mem_mk_right a b))
    have hx := Sym2.mem_iff.mp ((hab x).mpr (Sym2.mem_mk_left x y))
    have hy := Sym2.mem_iff.mp ((hab y).mpr (Sym2.mem_mk_right x y))
    rw [Sym2.eq_iff]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rcases hy with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases hx with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩

private lemma exists_diff_edge_bijection {n r k : ℕ} (hrlt : r < n) (c : Sym2 (Fin n) → Fin k) :
    ∃ (F' : LoopedMultigraph
        ({u : Fin r ⊕ Unit // u ∈ (amalgCompleteLoopedDiff n r).verts ∧ u ≠ .inr ()} ⊕ Fin (n - r))
        (Sym2 (Fin n)))
      (ψ : {u : Fin r ⊕ Unit // u ∈ (amalgCompleteLoopedDiff n r).verts ∧ u ≠ .inr ()} ⊕
        Fin (n - r) → Fin n)
      (σ : Sym2 (Fin n) → Sym2 (Fin n)),
      (amalgCompleteLoopedDiff n r).IsDetachmentAt (.inr ()) (n - r) F' ∧
      Function.Injective ψ ∧
      (∀ i : Fin r, ψ (.inl ⟨.inl i, ⟨Finset.mem_univ _, by simp⟩⟩) = Fin.castLE hrlt.le i) ∧
      (∀ u : Fin (n - r), ψ (.inr u) = ⟨r + u.1, by omega⟩) ∧
      (∀ (u : Fin (n - r)) (ℓ : Fin k),
        FloorRing.ApproxEq (((F'.colorSubgraph c ℓ).degree (.inr u) : ℤ) : ℚ)
          ((((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).degree (.inr ()) : ℚ) /
            ((n - r : ℕ) : ℚ))) ∧
      Set.InjOn σ (completeLoopedDiff n r).edges ∧
      (completeLoopedDiff n r).edges.image σ =
        (F'.mapVerts ψ Finset.univ (fun _ _ ↦ Finset.mem_univ _)).edges ∧
      ∀ z ∈ (completeLoopedDiff n r).edges,
        σ z ∈ (F'.mapVerts ψ Finset.univ (fun _ _ ↦ Finset.mem_univ _)).edges ∧
          (F'.mapVerts ψ Finset.univ (fun _ _ ↦ Finset.mem_univ _)).endpts (σ z) =
            (completeLoopedDiff n r).endpts z := by
  classical
  set p : ℕ := n - r
  obtain ⟨F', hdet, _, hdeg_inr, hl1_inr, he_cross, he_pair⟩ :=
    LoopedMultigraph.exists_detachment_approxEq (amalgCompleteLoopedDiff n r)
      (Finset.mem_univ (.inr ())) c (p := p) (by omega)
  let Rest := {u : Fin r ⊕ Unit // u ∈ (amalgCompleteLoopedDiff n r).verts ∧ u ≠ .inr ()}
  let ψ : Rest ⊕ Fin p → Fin n := fun w ↦
    match w with
    | .inl ⟨.inl i, _⟩ => Fin.castLE hrlt.le i
    | .inl ⟨.inr (), hu⟩ => (hu.2 rfl).elim
    | .inr u => ⟨r + u.1, by omega⟩
  have hψ_inj : Function.Injective ψ := by
    intro w₁ w₂ heq
    rcases w₁ with ⟨i₁ | ⟨⟩, hw₁⟩ | u₁ <;> rcases w₂ with ⟨i₂ | ⟨⟩, hw₂⟩ | u₂
    · have hij := (Fin.castLE_injective hrlt.le) heq; subst hij; rfl
    · exact (hw₂.2 rfl).elim
    · have hv := congrArg Fin.val heq; dsimp [ψ] at hv; have := i₁.2; omega
    · exact (hw₁.2 rfl).elim
    · exact (hw₁.2 rfl).elim
    · exact (hw₁.2 rfl).elim
    · have hv := congrArg Fin.val heq; dsimp [ψ] at hv; have := i₂.2; omega
    · exact (hw₂.2 rfl).elim
    · exact congrArg Sum.inr (Fin.ext (by have hv := congrArg Fin.val heq; dsimp [ψ] at hv; omega))
  let F'' := F'.mapVerts ψ Finset.univ (fun _ _ ↦ Finset.mem_univ _)
  let hinl_sub : Fin r → Rest := fun i ↦ ⟨.inl i, ⟨Finset.mem_univ _, by simp⟩⟩
  have hF''_l1_ge : ∀ x : Fin n, r ≤ x.1 → F''.loopOneMult x = 1 := fun x hxr ↦ by
    let u : Fin p := ⟨x.1 - r, by omega⟩
    have hψu : ψ (.inr u) = x := Fin.ext (by dsimp [ψ, u]; omega)
    rw [← hψu]
    have hm := F'.mapVerts_loopOneMult_of_injOn (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ hψ_inj h) (hdet.1 (.inr u))
    change F''.loopOneMult (ψ (.inr u)) = F'.loopOneMult (.inr u) at hm
    rw [hm]
    have hl1 := hl1_inr u
    have hdiv : (((amalgCompleteLoopedDiff n r).loopOneMult (.inr ()) : ℚ) / (p : ℕ)) =
        ((1 : ℤ) : ℚ) := by
      rw [amalgCompleteLoopedDiff_loopOneMult_inr n r,
        div_self (Nat.cast_ne_zero.mpr (by omega))]; norm_num
    rw [hdiv, FloorRing.intCast_approxEq_intCast_iff] at hl1; omega
  have hF''_e_cross : ∀ (i : Fin r) (x : Fin n), r ≤ x.1 →
      F''.edgeMult (Fin.castLE hrlt.le i) x = 1 := fun i x hxr ↦ by
    let u : Fin p := ⟨x.1 - r, by omega⟩
    have hψu : ψ (.inr u) = x := Fin.ext (by dsimp [ψ, u]; omega)
    have hψi : ψ (.inl (hinl_sub i)) = Fin.castLE hrlt.le i := rfl
    rw [← hψi, ← hψu]
    have hm := F'.mapVerts_edgeMult_of_injOn (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ hψ_inj h) (hdet.1 (.inl (hinl_sub i))) (hdet.1 (.inr u))
      (fun h ↦ Sum.inl_ne_inr h)
    change F''.edgeMult _ _ = _ at hm
    rw [hm, F'.edgeMult_comm]
    have he := he_cross u (hinl_sub i)
    have hdiv : (((amalgCompleteLoopedDiff n r).edgeMult (.inr ()) (.inl i) : ℚ) / (p : ℕ)) =
        ((1 : ℤ) : ℚ) := by
      rw [(amalgCompleteLoopedDiff n r).edgeMult_comm, amalgCompleteLoopedDiff_edgeMult_inl_inr,
        div_self (Nat.cast_ne_zero.mpr (by omega))]; norm_num
    rw [hdiv, FloorRing.intCast_approxEq_intCast_iff] at he; omega
  have hF''_e_tail : ∀ x y : Fin n, r ≤ x.1 → r ≤ y.1 → x ≠ y → F''.edgeMult x y = 1 := by
    intro x y hxr hyr hxy
    let u : Fin p := ⟨x.1 - r, by omega⟩
    let v : Fin p := ⟨y.1 - r, by omega⟩
    have hψu : ψ (.inr u) = x := Fin.ext (by dsimp [ψ, u]; omega)
    have hψv : ψ (.inr v) = y := Fin.ext (by dsimp [ψ, v]; omega)
    have huv : u ≠ v := fun h ↦ hxy (hψu ▸ hψv ▸ congrArg (ψ ∘ Sum.inr) h)
    have hp2 : 2 ≤ p := by
      have := u.2; have := v.2; have : u.1 ≠ v.1 := Fin.val_ne_of_ne huv; omega
    have hch_ne : p.choose 2 ≠ 0 := by
      have h2c := two_mul_choose_two_nat p
      have hmul : 2 * 1 ≤ p * (p - 1) := Nat.mul_le_mul hp2 (by omega)
      omega
    rw [← hψu, ← hψv]
    have hm := F'.mapVerts_edgeMult_of_injOn (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ hψ_inj h) (hdet.1 (.inr u)) (hdet.1 (.inr v))
      (fun h ↦ huv (Sum.inr.inj h))
    change F''.edgeMult _ _ = _ at hm
    rw [hm]
    have he := he_pair u v huv
    have hdiv : (((amalgCompleteLoopedDiff n r).loopTwoMult (.inr ()) : ℚ) / (p.choose 2 : ℕ)) =
        ((1 : ℤ) : ℚ) := by
      have hg : (amalgCompleteLoopedDiff n r).loopTwoMult (.inr ()) = p.choose 2 :=
        amalgCompleteLoopedDiff_loopTwoMult_inr n r
      rw [hg, div_self (Nat.cast_ne_zero.mpr hch_ne)]; norm_num
    rw [hdiv, FloorRing.intCast_approxEq_intCast_iff] at he; omega
  have hcard_one : ∀ z ∈ (completeLoopedDiff n r).edges,
      (F''.edges.filter fun e ↦ F''.endpts e =
        (completeLoopedDiff n r).endpts z).card = 1 := by
    intro z hz; rw [completeLoopedDiff_endpts_of_mem hz]
    induction z with
    | h x y =>
      have hxy_r := mk_mem_completeLoopedDiff_edges.mp hz
      by_cases hxy : x = y
      · subst hxy
        have hval : (s(x, x)).toFinset.val = ({x} : Multiset (Fin n)) := by
          rw [Sym2.toFinset_mk_eq]; simp
        rw [hval, ← LoopedMultigraph.loopOneMult_eq_card_filter]; exact hF''_l1_ge x (by omega)
      · have hval : (s(x, y)).toFinset.val = ({x, y} : Multiset (Fin n)) := by
          rw [Sym2.toFinset_mk_eq, Finset.insert_val_of_notMem (by simpa using hxy),
            Finset.singleton_val, Multiset.insert_eq_cons]
        rw [hval, ← LoopedMultigraph.edgeMult_eq_card_filter]
        by_cases hxr : r ≤ x.1
        · by_cases hyr : r ≤ y.1
          · exact hF''_e_tail x y hxr hyr hxy
          · let j₀ : Fin r := ⟨y.1, Nat.lt_of_not_ge hyr⟩
            rw [F''.edgeMult_comm, ← show Fin.castLE hrlt.le j₀ = y from Fin.ext rfl]
            exact hF''_e_cross j₀ x hxr
        · let i₀ : Fin r := ⟨x.1, Nat.lt_of_not_ge hxr⟩
          rw [← show Fin.castLE hrlt.le i₀ = x from Fin.ext rfl]
          exact hF''_e_cross i₀ y (hxy_r.resolve_left hxr)
  have hexists_e : ∀ z : Sym2 (Fin n), ∃ e : Sym2 (Fin n),
      z ∈ (completeLoopedDiff n r).edges →
        e ∈ F''.edges ∧ F''.endpts e = (completeLoopedDiff n r).endpts z := by
    intro z
    by_cases hz : z ∈ (completeLoopedDiff n r).edges
    · obtain ⟨e, he⟩ := Finset.card_eq_one.mp (hcard_one z hz)
      have hmem : e ∈ F''.edges.filter
          (fun e' ↦ F''.endpts e' = (completeLoopedDiff n r).endpts z) := by
        rw [he]; simp
      exact ⟨e, fun _ ↦ Finset.mem_filter.mp hmem⟩
    · exact ⟨z, fun h ↦ (hz h).elim⟩
  choose σ hσ using hexists_e
  have hσ_inj : Set.InjOn σ (completeLoopedDiff n r).edges :=
    fun z₁ hz₁ z₂ hz₂ heq ↦ by
      have h1 := (hσ z₁ hz₁).2; have h2 := (hσ z₂ hz₂).2
      rw [heq, h2, completeLoopedDiff_endpts_of_mem hz₁,
        completeLoopedDiff_endpts_of_mem hz₂] at h1
      exact sym2_eq_of_toFinset_val_eq h1.symm
  have hσ_img : (completeLoopedDiff n r).edges.image σ = F''.edges :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun z hz ↦ (hσ z hz).1)
      (by rw [Finset.card_image_of_injOn hσ_inj,
        show F''.edges = (completeLoopedDiff n r).edges from hdet.edges_eq])
  exact ⟨F', ψ, σ, hdet, hψ_inj, fun _ ↦ rfl, fun _ ↦ rfl, hdeg_inr, hσ_inj, hσ_img, hσ⟩

/-- For `r < n`, $F = \mathbb{K}_n \setminus \mathbb{K}_r$ admits a completion edge-coloring
(`IsDiffCompletionColoring`) iff its tail amalgamation $G$ (`amalgCompleteLoopedDiff n r`) admits
an amalgamated completion edge-coloring (`IsAmalgCompletionColoring`). -/
theorem exists_diffCompletionColoring_iff_amalgCompletionColoring {n r k : ℕ}
    (hrlt : r < n) {ρ d : Fin k → ℕ} (M : Matrix (Fin r) (Fin r) (Fin k)) :
    (∃ c : Sym2 (Fin n) → Fin k, (IsDiffCompletionColoring n hrlt.le ρ d M) c) ↔
      ∃ c : Sym2 (Fin n) → Fin k, (IsAmalgCompletionColoring n ρ d M) c := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨hhead, htail, htot, hloop⟩ := (isDiffCompletionColoring_iff n hrlt.le ρ d M c).mp hc
    refine ⟨c, (isAmalgCompletionColoring_iff n ρ d M c).mpr ⟨fun i ℓ ↦ ?_, fun ℓ ↦ ?_,
      fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩⟩
    · rw [amalgCompleteLoopedDiff_def, LoopedMultigraph.mapVerts_colorSubgraph,
        LoopedMultigraph.mapVerts_degree, LoopedMultigraph.colorSubgraph_verts,
        completeLoopedDiff_verts, filter_amalg_inl hrlt.le i,
        Finset.sum_singleton]
      exact hhead i ℓ
    · rw [amalgCompleteLoopedDiff_def, LoopedMultigraph.mapVerts_colorSubgraph,
        LoopedMultigraph.mapVerts_degree, LoopedMultigraph.colorSubgraph_verts,
        completeLoopedDiff_verts, filter_amalg_inr]
      let tailVerts := (Finset.univ : Finset (Fin n)).filter fun j : Fin n ↦ r ≤ j.1
      have hcard : tailVerts.card = n - r := card_fin_filter_ge n r
      have hpos : (0 : ℚ) < ((n - r : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      rw [FloorRing.approxEq_def, le_div_iff₀ hpos, div_le_iff₀ hpos]
      have hlo : ∑ _j ∈ tailVerts, (⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ : ℚ) ≤
          ∑ j ∈ tailVerts,
            ((((completeLoopedDiff n r).colorSubgraph c ℓ).degree j : ℕ) : ℚ) :=
        Finset.sum_le_sum fun j hj ↦ by
          simpa using (FloorRing.approxEq_def _ _).mp (htail j (Finset.mem_filter.mp hj).2 ℓ) |>.1
      have hhi : ∑ j ∈ tailVerts,
            ((((completeLoopedDiff n r).colorSubgraph c ℓ).degree j : ℕ) : ℚ) ≤
          ∑ _j ∈ tailVerts, (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ : ℚ) :=
        Finset.sum_le_sum fun j hj ↦ by
          simpa using (FloorRing.approxEq_def _ _).mp (htail j (Finset.mem_filter.mp hj).2 ℓ) |>.2
      rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm, ← Nat.cast_sum] at hlo hhi
      exact ⟨hlo, hhi⟩
    · rw [amalgCompleteLoopedDiff_def, LoopedMultigraph.mapVerts_colorSubgraph,
        LoopedMultigraph.mapVerts_oneLoops, LoopedMultigraph.mapVerts_twoEdges]
      exact htot ℓ
    · rw [amalgCompleteLoopedDiff_def, LoopedMultigraph.mapVerts_colorSubgraph,
        LoopedMultigraph.mapVerts_loopOneMult, LoopedMultigraph.colorSubgraph_verts,
        completeLoopedDiff_verts, filter_amalg_inr]
      exact hloop ℓ
  · rintro ⟨c, hc⟩
    classical
    obtain ⟨hhead, havg, htot, hloop⟩ := (isAmalgCompletionColoring_iff n ρ d M c).mp hc
    obtain ⟨F', ψ, σ, hdet, hψ_inj, hψ_inl, hψ_inr, hdeg_inr, hσ_inj, hσ_img, hσ⟩ :=
      exists_diff_edge_bijection hrlt c
    let F'' := F'.mapVerts ψ Finset.univ (fun _ _ ↦ Finset.mem_univ _)
    let c' : Sym2 (Fin n) → Fin k := fun z ↦ c (σ z)
    have hdeg_eq : ∀ (x : Fin n) (ℓ : Fin k),
        ((completeLoopedDiff n r).colorSubgraph c' ℓ).degree x =
          (F''.colorSubgraph c ℓ).degree x := fun x ℓ ↦ by
      rw [LoopedMultigraph.colorSubgraph_degree_eq, LoopedMultigraph.colorSubgraph_degree_eq]
      refine Finset.sum_bij (fun z _ ↦ σ z)
        (fun z hz ↦ Finset.mem_filter.mpr
          ⟨(hσ z (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp hz).2⟩)
        (fun z₁ hz₁ z₂ hz₂ h ↦
          hσ_inj (Finset.mem_filter.mp hz₁).1 (Finset.mem_filter.mp hz₂).1 h)
        (fun e he ↦ by
          obtain ⟨heE, hce⟩ := Finset.mem_filter.mp he
          obtain ⟨z, hzE, rfl⟩ := Finset.mem_image.mp (hσ_img.symm ▸ heE)
          exact ⟨z, Finset.mem_filter.mpr ⟨hzE, hce⟩, rfl⟩)
        (fun z hz ↦ by rw [(hσ z (Finset.mem_filter.mp hz).1).2])
    have hl1_eq : ∀ (x : Fin n) (ℓ : Fin k),
        ((completeLoopedDiff n r).colorSubgraph c' ℓ).loopOneMult x =
          (F''.colorSubgraph c ℓ).loopOneMult x := fun x ℓ ↦ by
      rw [LoopedMultigraph.loopOneMult_eq_card_filter, LoopedMultigraph.loopOneMult_eq_card_filter,
        LoopedMultigraph.colorSubgraph_edges, LoopedMultigraph.colorSubgraph_edges]
      refine Finset.card_bij (fun z _ ↦ σ z) ?_ (fun z₁ hz₁ z₂ hz₂ h ↦
        hσ_inj (Finset.mem_filter.mp (Finset.mem_filter.mp hz₁).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hz₂).1).1 h) ?_
      · intro z hz
        have h1 := Finset.mem_filter.mp hz; have h2 := Finset.mem_filter.mp h1.1
        have hcz : c (σ z) = ℓ := h2.2; have hcz' : c' z = ℓ := h2.2; have hend := h1.2
        rw [LoopedMultigraph.colorSubgraph_endpts_of_eq hcz'] at hend
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hσ z h2.1).1, hcz⟩, ?_⟩
        rw [LoopedMultigraph.colorSubgraph_endpts_of_eq hcz, (hσ z h2.1).2, hend]
      · intro e he
        have h1 := Finset.mem_filter.mp he; have h2 := Finset.mem_filter.mp h1.1; have hend := h1.2
        obtain ⟨z, hzE, hσz⟩ := Finset.mem_image.mp (hσ_img.symm ▸ h2.1)
        have hcz : c (σ z) = ℓ := hσz.symm ▸ h2.2; have hcz' : c' z = ℓ := hcz
        rw [LoopedMultigraph.colorSubgraph_endpts_of_eq h2.2, ← hσz, (hσ z hzE).2] at hend
        refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzE, hcz'⟩, ?_⟩, hσz⟩
        rw [LoopedMultigraph.colorSubgraph_endpts_of_eq hcz', hend]
    refine ⟨c', (isDiffCompletionColoring_iff n hrlt.le ρ d M c').mpr
      ⟨fun i ℓ ↦ ?_, fun x hxr ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩⟩
    · have hd_inl : ((completeLoopedDiff n r).colorSubgraph c' ℓ).degree
          (Fin.castLE hrlt.le i) =
          ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).degree (.inl i) := by
        rw [hdeg_eq, ← hψ_inl i]; dsimp only [F'']
        have hmv : (.inl ⟨.inl i, ⟨Finset.mem_univ _, by simp⟩⟩ : _ ⊕ Fin (n - r)) ∈
            (F'.colorSubgraph c ℓ).verts := hdet.1 _
        rw [LoopedMultigraph.mapVerts_colorSubgraph,
          (F'.colorSubgraph c ℓ).mapVerts_degree_of_injOn
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ hψ_inj h) hmv]
        exact (hdet.colorSubgraph c ℓ).degree_inl (Finset.mem_univ _)
          ⟨.inl i, ⟨Finset.mem_univ _, by simp⟩⟩
      rw [hd_inl]; exact hhead i ℓ
    · let u : Fin (n - r) := ⟨x.1 - r, by omega⟩
      have hψu : ψ (.inr u) = x := (hψ_inr u).trans (Fin.ext (by dsimp [u]; omega))
      have hd_inr : ((completeLoopedDiff n r).colorSubgraph c' ℓ).degree x =
          (F'.colorSubgraph c ℓ).degree (.inr u) := by
        rw [hdeg_eq, ← hψu]; dsimp only [F'']
        have hmv : (.inr u : _ ⊕ Fin (n - r)) ∈ (F'.colorSubgraph c ℓ).verts := hdet.1 _
        rw [LoopedMultigraph.mapVerts_colorSubgraph,
          (F'.colorSubgraph c ℓ).mapVerts_degree_of_injOn
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ hψ_inj h) hmv]
      rw [hd_inr]; exact (hdeg_inr u ℓ).trans (havg ℓ)
    · have hhandF := ((completeLoopedDiff n r).colorSubgraph c' ℓ
        ).sum_degree_eq_card_oneLoops_add_two_mul_card_twoEdges
      have hhandF'' := (F''.colorSubgraph c ℓ).sum_degree_eq_card_oneLoops_add_two_mul_card_twoEdges
      rw [LoopedMultigraph.colorSubgraph_verts, completeLoopedDiff_verts] at hhandF
      rw [LoopedMultigraph.colorSubgraph_verts, LoopedMultigraph.mapVerts_verts] at hhandF''
      have hsum_deg := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦ hdeg_eq x ℓ
      have h1F'' : (F''.colorSubgraph c ℓ).oneLoops =
          ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).oneLoops := by
        dsimp only [F'']
        rw [LoopedMultigraph.mapVerts_colorSubgraph, LoopedMultigraph.mapVerts_oneLoops]
        exact (hdet.colorSubgraph c ℓ).oneLoops_eq
      have h2F'' : (F''.colorSubgraph c ℓ).twoEdges =
          ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).twoEdges := by
        dsimp only [F'']
        rw [LoopedMultigraph.mapVerts_colorSubgraph, LoopedMultigraph.mapVerts_twoEdges]
        exact (hdet.colorSubgraph c ℓ).twoEdges_eq
      rw [add_assoc, ← hhandF, hsum_deg, hhandF'', h1F'', h2F'', ← add_assoc]
      exact htot ℓ
    · have hcongr : ∑ x ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1),
          ((completeLoopedDiff n r).colorSubgraph c' ℓ).loopOneMult x =
          ∑ x ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1),
            (F''.colorSubgraph c ℓ).loopOneMult x :=
        Finset.sum_congr rfl fun x _ ↦ hl1_eq x ℓ
      have htot_l1 : ∑ x : Fin n, (F''.colorSubgraph c ℓ).loopOneMult x =
          (F''.colorSubgraph c ℓ).oneLoops.card := by
        rw [(F''.colorSubgraph c ℓ).card_oneLoops_eq_sum_loopOneMult,
          LoopedMultigraph.colorSubgraph_verts, LoopedMultigraph.mapVerts_verts]
      have hsub : ∑ x ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1),
          (F''.colorSubgraph c ℓ).loopOneMult x =
          ∑ x : Fin n, (F''.colorSubgraph c ℓ).loopOneMult x := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_
        let i₀ : Fin r := ⟨x.1, by simpa using hx⟩
        have hψi : ψ (.inl ⟨.inl i₀, ⟨Finset.mem_univ _, by simp⟩⟩) = x :=
          (hψ_inl i₀).trans (Fin.ext rfl)
        rw [← hψi]; dsimp only [F'']
        have hmv : (.inl ⟨.inl i₀, ⟨Finset.mem_univ _, by simp⟩⟩ : _ ⊕ Fin (n - r)) ∈
            (F'.colorSubgraph c ℓ).verts := hdet.1 _
        rw [LoopedMultigraph.mapVerts_colorSubgraph,
          (F'.colorSubgraph c ℓ).mapVerts_loopOneMult_of_injOn
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ hψ_inj h) hmv]
        have hl_inl := (hdet.colorSubgraph c ℓ).loopOneMult_inl (Finset.mem_univ _)
          ⟨.inl i₀, ⟨Finset.mem_univ _, by simp⟩⟩
        have h0 : (amalgCompleteLoopedDiff n r).loopOneMult (.inl i₀) = 0 := by
          rw [amalgCompleteLoopedDiff_def, LoopedMultigraph.mapVerts_loopOneMult,
            completeLoopedDiff_verts, filter_amalg_inl hrlt.le i₀,
            Finset.sum_singleton]
          exact completeLoopedDiff_loopOneMult_of_lt i₀.2
        have hle : ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).loopOneMult (.inl i₀) ≤
            (amalgCompleteLoopedDiff n r).loopOneMult (.inl i₀) := by
          rw [LoopedMultigraph.loopOneMult_eq_card_filter,
            LoopedMultigraph.loopOneMult_eq_card_filter, LoopedMultigraph.colorSubgraph_edges]
          refine Finset.card_le_card fun e he ↦ ?_
          have hm := Finset.mem_filter.mp he; have hm1 := Finset.mem_filter.mp hm.1
          have hend := hm.2; rw [LoopedMultigraph.colorSubgraph_endpts_of_eq hm1.2] at hend
          exact Finset.mem_filter.mpr ⟨hm1.1, hend⟩
        exact hl_inl.trans (Nat.eq_zero_of_le_zero (h0 ▸ hle))
      have hG_l1 : ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).oneLoops.card =
          ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).loopOneMult (.inr ()) := by
        rw [amalgCompleteLoopedDiff_def, LoopedMultigraph.mapVerts_colorSubgraph,
          LoopedMultigraph.mapVerts_oneLoops, LoopedMultigraph.mapVerts_loopOneMult,
          LoopedMultigraph.colorSubgraph_verts, completeLoopedDiff_verts,
          filter_amalg_inr]
        exact colorSubgraph_completeLoopedDiff_oneLoops_card n r c ℓ
      have h1F'' : (F''.colorSubgraph c ℓ).oneLoops =
          ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).oneLoops := by
        dsimp only [F'']
        rw [LoopedMultigraph.mapVerts_colorSubgraph, LoopedMultigraph.mapVerts_oneLoops]
        exact (hdet.colorSubgraph c ℓ).oneLoops_eq
      rw [hcongr, hsub, htot_l1, h1F'', hG_l1]
      exact hloop ℓ

end AmalgCompletionColoring

/-! ### 5. Claim 2: Reduction to Multiplicity Matrices $\Theta$ -/

section ThetaMatrixBridge

private lemma inr_mem_amalgCompleteLoopedDiff_endpts {n r : ℕ} {e : Sym2 (Fin n)}
    (he : e ∈ (amalgCompleteLoopedDiff n r).edges) :
    (.inr () : Fin r ⊕ Unit) ∈ (amalgCompleteLoopedDiff n r).endpts e := by
  have heF : e ∈ (completeLoopedDiff n r).edges := he
  rw [amalgCompleteLoopedDiff_def, LoopedMultigraph.mapVerts_endpts,
    completeLoopedDiff_endpts_of_mem heF, Multiset.mem_map]
  induction e with
  | h x y =>
    rcases mk_mem_completeLoopedDiff_edges.mp heF with hxr | hyr
    · exact ⟨x, by simp, by simp [show ¬ x.1 < r by omega]⟩
    · exact ⟨y, by simp, by simp [show ¬ y.1 < r by omega]⟩

private lemma amalg_colorSubgraph_invariants (n r : ℕ) {α : Type*}
    (c : Sym2 (Fin n) → α) (ℓ : α) :
    let H := (amalgCompleteLoopedDiff n r).colorSubgraph c ℓ
    (∀ i : Fin r, H.degree (.inl i) = H.edgeMult (.inl i) (.inr ())) ∧
    H.oneLoops.card = H.loopOneMult (.inr ()) ∧
    H.degree (.inr ()) =
      H.loopOneMult (.inr ()) + 2 * H.loopTwoMult (.inr ()) +
        ∑ i : Fin r, H.edgeMult (.inl i) (.inr ()) ∧
    H.oneLoops.card + 2 * H.twoEdges.card =
      (∑ i : Fin r, H.degree (.inl i)) + H.degree (.inr ()) := by
  classical
  intro H
  have hinr : ∀ e ∈ H.edges, (.inr () : Fin r ⊕ Unit) ∈ H.endpts e := fun e he ↦ by
    obtain ⟨heG, hce⟩ := LoopedMultigraph.mem_colorSubgraph_edges.mp he
    rw [LoopedMultigraph.colorSubgraph_endpts_of_eq hce]
    exact inr_mem_amalgCompleteLoopedDiff_endpts heG
  have hl1_inl : ∀ i : Fin r, H.loopOneMult (.inl i) = 0 := fun i ↦ by
    rw [LoopedMultigraph.loopOneMult_eq_card_filter, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro e he hend; have hm := hinr e he; rw [hend] at hm; simp at hm
  have hl2_inl : ∀ i : Fin r, H.loopTwoMult (.inl i) = 0 := fun i ↦ by
    rw [LoopedMultigraph.loopTwoMult_eq_card_filter, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro e he hend; have hm := hinr e he; rw [hend] at hm; simp at hm
  have he_inl : ∀ i j : Fin r, H.edgeMult (.inl i) (.inl j) = 0 := fun i j ↦ by
    rw [LoopedMultigraph.edgeMult_eq_card_filter, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro e he hend; have hm := hinr e he; rw [hend] at hm; simp at hm
  have hdeg_inl : ∀ i : Fin r, H.degree (.inl i) = H.edgeMult (.inl i) (.inr ()) := fun i ↦ by
    rw [H.degree_eq (.inl i), hl1_inl i, hl2_inl i, mul_zero, add_zero, zero_add]
    have hv : H.verts = Finset.univ := rfl
    rw [hv, Finset.sum_eq_single (.inr ())]
    · intro w _ hne; rcases w with j | ⟨⟩ <;> [exact he_inl i j; exact (hne rfl).elim]
    · intro h; exact (h (Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩)).elim
  have hone : H.oneLoops.card = H.loopOneMult (.inr ()) := by
    rw [H.card_oneLoops_eq_sum_loopOneMult]
    have hv : H.verts = Finset.univ := rfl
    rw [hv, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]; simp [hl1_inl]
  have hdeg_inr : H.degree (.inr ()) =
      H.loopOneMult (.inr ()) + 2 * H.loopTwoMult (.inr ()) +
        ∑ i : Fin r, H.edgeMult (.inl i) (.inr ()) := by
    rw [H.degree_eq (.inr ())]
    have hv : H.verts = Finset.univ := rfl
    have her : (Finset.univ : Finset (Fin r ⊕ Unit)).erase (.inr ()) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext w; rcases w with i | ⟨⟩ <;> simp
    rw [hv, her, Finset.sum_map]; simp_rw [H.edgeMult_comm (.inr _)]; rfl
  have hhand : H.oneLoops.card + 2 * H.twoEdges.card =
      (∑ i : Fin r, H.degree (.inl i)) + H.degree (.inr ()) := by
    rw [← H.sum_degree_eq_card_oneLoops_add_two_mul_card_twoEdges]
    have hv : H.verts = Finset.univ := rfl
    rw [hv, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  exact ⟨hdeg_inl, hone, hdeg_inr, hhand⟩

private lemma exists_nat_le_sum_eq {k : ℕ} (cap : Fin k → ℕ) (target : ℕ)
    (ht : target ≤ ∑ ℓ : Fin k, cap ℓ) :
    ∃ b : Fin k → ℕ, (∀ ℓ : Fin k, b ℓ ≤ cap ℓ) ∧ ∑ ℓ : Fin k, b ℓ = target := by
  induction k generalizing target with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.le_zero] at ht
    exact ⟨Fin.elim0, fun ℓ ↦ ℓ.elim0, by simp [ht]⟩
  | succ m ih =>
    rw [Fin.sum_univ_castSucc] at ht
    let top := min target (cap (Fin.last m))
    obtain ⟨b₀, hb₀_le, hb₀_sum⟩ := ih (fun i ↦ cap i.castSucc) (target - top) (by omega)
    refine ⟨Fin.lastCases top b₀, fun ℓ ↦ ?_, ?_⟩
    · refine Fin.lastCases (by simp [top]) (fun i ↦ by simpa using hb₀_le i) ℓ
    · rw [Fin.sum_univ_castSucc]; simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; omega

private lemma exists_coloring_card_eq {α : Type*} (S : Finset α)
    {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℕ) (hw : ∑ ℓ : Fin k, w ℓ = S.card) :
    ∃ f : α → Fin k, ∀ ℓ : Fin k, (S.filter fun x ↦ f x = ℓ).card = w ℓ := by
  classical
  induction k generalizing S with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero =>
      have hw0 : w 0 = S.card := (Fin.sum_univ_one w).symm.trans hw
      refine ⟨fun _ ↦ 0, fun ℓ ↦ ?_⟩
      rw [Fin.eq_zero ℓ]; simp [hw0]
    | succ m' =>
      have hw_last : w (Fin.last (m' + 1)) ≤ S.card := by
        rw [← hw, Fin.sum_univ_castSucc]; omega
      obtain ⟨T, hTS, hT_card⟩ := Finset.exists_subset_card_eq hw_last
      have hrem_sum : ∑ i : Fin (m' + 1), w i.castSucc = (S \ T).card := by
        rw [Finset.card_sdiff_of_subset hTS]; rw [Fin.sum_univ_castSucc] at hw; omega
      obtain ⟨f₀, hf₀⟩ := ih (S \ T) (by omega) (fun i ↦ w i.castSucc) hrem_sum
      refine ⟨fun x ↦ if x ∈ T then Fin.last (m' + 1) else (f₀ x).castSucc,
        Fin.lastCases ?_ fun i ↦ ?_⟩
      · rw [show (S.filter fun x ↦
            (if x ∈ T then Fin.last (m' + 1) else (f₀ x).castSucc) = Fin.last (m' + 1)) = T by
          ext x; by_cases hxT : x ∈ T <;> [simp [hxT, hTS hxT]; simp [hxT, Fin.castSucc_ne_last]]]
        exact hT_card
      · rw [show (S.filter fun x ↦
            (if x ∈ T then Fin.last (m' + 1) else (f₀ x).castSucc) = i.castSucc) =
            (S \ T).filter (fun x ↦ f₀ x = i) by
          ext x; by_cases hxT : x ∈ T <;>
            simp [hxT, (Fin.castSucc_ne_last i).symm, Fin.castSucc_inj]]
        exact hf₀ i

private lemma colorSubgraph_endpts_filter_card {V E α : Type*} [DecidableEq V] [DecidableEq α]
    (G : LoopedMultigraph V E) (c f : E → α) (m : Multiset V) (ℓ : α)
    (hc : ∀ e ∈ G.edges.filter (fun e ↦ G.endpts e = m), c e = f e) :
    ((G.colorSubgraph c ℓ).edges.filter fun e ↦ (G.colorSubgraph c ℓ).endpts e = m).card =
      ((G.edges.filter fun e ↦ G.endpts e = m).filter fun e ↦ f e = ℓ).card := by
  rw [LoopedMultigraph.colorSubgraph_edges]
  congr 1; ext e; simp only [Finset.mem_filter]
  refine ⟨fun ⟨⟨heE, hce⟩, hend⟩ ↦ ?_, fun ⟨⟨heE, hend⟩, hfe⟩ ↦ ?_⟩
  · rw [LoopedMultigraph.colorSubgraph_endpts_of_eq hce] at hend
    exact ⟨⟨heE, hend⟩, (hc e (Finset.mem_filter.mpr ⟨heE, hend⟩)).symm.trans hce⟩
  · have hce : c e = ℓ := (hc e (Finset.mem_filter.mpr ⟨heE, hend⟩)).trans hfe
    exact ⟨⟨heE, hce⟩, (LoopedMultigraph.colorSubgraph_endpts_of_eq hce).trans hend⟩

private lemma exists_amalg_loop_weights {n r k : ℕ} (hrlt : r < n)
    {ρ d : Fin k → ℕ} (hρ_sum : ∑ ℓ : Fin k, ρ ℓ = n ^ 2) (hd : IsDiagonalTail n r d)
    {M : Matrix (Fin r) (Fin r) (Fin k)} (hadm : (IsEquitablyAdmissible n ρ d M))
    {Θ : Matrix (Fin r) (Fin k) ℕ} (hΘ_row : ∀ i : Fin r, ∑ ℓ : Fin k, Θ i ℓ = n - r)
    (hΘ_ub : ∀ ℓ : Fin k,
      (∑ i : Fin r, (Θ i ℓ : ℤ)) ≤ ⌊((ρ ℓ : ℚ) - (symbolCount M) ℓ - d ℓ) / 2⌋) :
    ∃ w_l1 w_l2 : Fin k → ℕ,
      ∑ ℓ : Fin k, w_l1 ℓ = n - r ∧
      ∑ ℓ : Fin k, w_l2 ℓ = (n - r).choose 2 ∧
      (∀ ℓ : Fin k, d ℓ ≤ w_l1 ℓ) ∧
      ∀ ℓ : Fin k,
        (symbolCount M) ℓ + w_l1 ℓ + 2 * w_l2 ℓ + 2 * (∑ i : Fin r, Θ i ℓ) = ρ ℓ := by
  classical
  have hd_sum : ∑ ℓ : Fin k, d ℓ ≤ n - r := (isDiagonalTail_iff n r d).mp hd
  obtain ⟨hc0, _, hc2, hc3⟩ := (isEquitablyAdmissible_iff n ρ d M).mp hadm
  have hc0' : ∀ ℓ : Fin k, (symbolCount M) ℓ + d ℓ ≤ ρ ℓ := (nCond0_iff ρ d M).mp hc0
  obtain ⟨hpar_ge, hpar_even⟩ := (nCond2_and_nCond3_iff n ρ d M).mp ⟨hc2, hc3⟩
  let O := (oddSlackSymbols ρ d M)
  let s : Fin k → ℕ := fun ℓ ↦ ρ ℓ - (symbolCount M) ℓ - d ℓ
  have hs_int : ∀ ℓ : Fin k, (s ℓ : ℤ) = (ρ ℓ : ℤ) - (symbolCount M) ℓ - d ℓ := fun ℓ ↦ by
    have := hc0' ℓ; dsimp [s]; omega
  have hθ_le_half : ∀ ℓ : Fin k, ∑ i : Fin r, Θ i ℓ ≤ s ℓ / 2 := fun ℓ ↦ by
    have hub := hΘ_ub ℓ
    have hQ : (s ℓ : ℚ) = (ρ ℓ : ℚ) - (symbolCount M) ℓ - d ℓ := by exact_mod_cast hs_int ℓ
    rw [show ((ρ ℓ : ℚ) - (symbolCount M) ℓ - d ℓ) / 2 = (s ℓ : ℚ) / (2 : ℕ) by rw [← hQ]; norm_num,
      floor_natCast_div_eq_ediv, ← Nat.cast_sum] at hub; omega
  have hs_mod : ∀ ℓ : Fin k, s ℓ % 2 = if ℓ ∈ O then 1 else 0 := fun ℓ ↦ by
    by_cases hmem : ℓ ∈ O <;> simp only [hmem, ↓reduceIte]
    · have hndvd := hs_int ℓ ▸ (mem_oddSlackSymbols_iff ρ d M ℓ).mp hmem
      have : ¬ 2 ∣ s ℓ := fun hdvd ↦ hndvd (Int.natCast_dvd_natCast.mpr hdvd); omega
    · have hdvd_Z : (2 : ℤ) ∣ (s ℓ : ℤ) :=
        (hs_int ℓ).symm ▸ not_not.mp ((mem_oddSlackSymbols_iff ρ d M ℓ).not.mp hmem)
      have := Int.natCast_dvd_natCast.mp hdvd_Z; omega
  let cap : Fin k → ℕ := fun ℓ ↦ s ℓ / 2 - ∑ i : Fin r, Θ i ℓ
  have hcap_eq : ∀ ℓ : Fin k,
      2 * cap ℓ + (if ℓ ∈ O then 1 else 0) + 2 * (∑ i : Fin r, Θ i ℓ) = s ℓ := fun ℓ ↦ by
    have := hθ_le_half ℓ; have hdiv := hs_mod ℓ ▸ Nat.div_add_mod (s ℓ) 2; dsimp [cap]; omega
  have hsum_Θ : ∑ ℓ : Fin k, ∑ i : Fin r, Θ i ℓ = r * (n - r) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ hΘ_row i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_s : ∑ ℓ : Fin k, s ℓ + ∑ ℓ : Fin k, (symbolCount M) ℓ + ∑ ℓ : Fin k, d ℓ = n ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← hρ_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by have := hc0' ℓ; dsimp [s]; omega
  have hO_card : ∑ ℓ : Fin k, (if ℓ ∈ O then 1 else 0) = O.card := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcap_sum_eq : 2 * (∑ ℓ : Fin k, cap ℓ) + O.card + ∑ ℓ : Fin k, d ℓ = (n - r) ^ 2 := by
    have hsum_c : ∑ ℓ : Fin k,
        (2 * cap ℓ + (if ℓ ∈ O then 1 else 0) + 2 * (∑ i : Fin r, Θ i ℓ)) =
        ∑ ℓ : Fin k, s ℓ := Finset.sum_congr rfl fun ℓ _ ↦ hcap_eq ℓ
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hO_card, hsum_Θ] at hsum_c
    have hM_sq := (sum_symbolCount_eq_sq M)
    have hnr_sq : (n - r) ^ 2 + 2 * (r * (n - r)) + r ^ 2 = n ^ 2 := by
      exact_mod_cast (by rw [Nat.cast_sub hrlt.le]; ring :
        (((n - r : ℕ) : ℤ) ^ 2 + 2 * ((r : ℤ) * ((n - r : ℕ) : ℤ)) + (r : ℤ) ^ 2) = (n : ℤ) ^ 2)
    omega
  have hrem_ge : O.card + ∑ ℓ : Fin k, d ℓ ≤ n - r := Int.ofNat_le.mp (by
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sub hrlt.le]; dsimp only [O]; linarith)
  let rem : ℕ := n - r - ∑ ℓ : Fin k, d ℓ - O.card
  have hrem_even : 2 ∣ rem := by
    obtain ⟨t, ht⟩ := hpar_even
    have hrem_Z : (rem : ℤ) = (n : ℤ) - r - (∑ ℓ : Fin k, (d ℓ : ℤ)) - (O.card : ℤ) := by
      dsimp [rem]; rw [Nat.cast_sub (by omega), Nat.cast_sub hd_sum, Nat.cast_sub hrlt.le,
        Nat.cast_sum]
    exact Int.natCast_dvd_natCast.mp ⟨t, by rw [hrem_Z, ht]; ring⟩
  let B_tot : ℕ := rem / 2
  have hB_tot_two : 2 * B_tot = rem := Nat.mul_div_cancel' hrem_even
  have hnr_le_sq : n - r ≤ (n - r) ^ 2 := sq (n - r) ▸ Nat.le_mul_of_pos_right (n - r) (by omega)
  obtain ⟨b, hb_le, hb_sum⟩ := exists_nat_le_sum_eq cap B_tot (by omega)
  let d_bar : Fin k → ℕ := fun ℓ ↦ 2 * b ℓ + if ℓ ∈ O then 1 else 0
  let w_l1 : Fin k → ℕ := fun ℓ ↦ d ℓ + d_bar ℓ
  let w_l2 : Fin k → ℕ := fun ℓ ↦ cap ℓ - b ℓ
  refine ⟨w_l1, w_l2, ?_, ?_, fun ℓ ↦ by dsimp [w_l1]; omega, fun ℓ ↦ ?_⟩
  · dsimp only [w_l1, d_bar]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hb_sum, hO_card]; omega
  · have hsum_sub : ∑ ℓ : Fin k, w_l2 ℓ + ∑ ℓ : Fin k, b ℓ = ∑ ℓ : Fin k, cap ℓ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ _ ↦ Nat.sub_add_cancel (hb_le ℓ)
    have h2ch := two_mul_choose_two_nat (n - r)
    have hsq_sub : (n - r) ^ 2 = (n - r) + (n - r) * ((n - r) - 1) := by
      cases hnr : n - r with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
    omega
  · have h1 := hcap_eq ℓ; have h2 := hb_le ℓ; have h3 := hc0' ℓ
    dsimp only [w_l1, w_l2, d_bar, s] at h1 ⊢; omega

/-- Under `1 ≤ n`, `r < n`, `IsSymbolBudget n ρ`, `IsDiagonalTail n r d`, and equitable
`(ρ, d)`-admissibility of `M`, the amalgamated graph $G$ admits a completion edge-coloring
(`IsAmalgCompletionColoring`) if and only if there exists a multiplicity matrix
`Θ : Matrix (Fin r) (Fin k) ℕ` satisfying row sums `n - r`, tail-average near-equality, slack-floor
upper bounds, and top-left row near-equality. -/
theorem exists_amalgCompletionColoring_iff_thetaMatrix {n r k : ℕ}
    (hn : 1 ≤ n) (hrlt : r < n) {ρ d : Fin k → ℕ}
    (hρ : IsSymbolBudget n ρ) (hd : IsDiagonalTail n r d)
    {M : Matrix (Fin r) (Fin r) (Fin k)} (hadm : (IsEquitablyAdmissible n ρ d M)) :
    (∃ c : Sym2 (Fin n) → Fin k, (IsAmalgCompletionColoring n ρ d M) c) ↔
      ∃ Θ : Matrix (Fin r) (Fin k) ℕ,
        (∀ i : Fin r, ∑ ℓ : Fin k, Θ i ℓ = n - r) ∧
        (∀ ℓ : Fin k, FloorRing.ApproxEq
          ((((ρ ℓ : ℤ) - (symbolCount M) ℓ - ∑ i : Fin r, (Θ i ℓ : ℤ)) : ℚ) / ((n - r : ℕ) : ℚ))
          ((ρ ℓ : ℚ) / (n : ℚ))) ∧
        (∀ ℓ : Fin k,
          (∑ i : Fin r, (Θ i ℓ : ℤ)) ≤ ⌊((ρ ℓ : ℚ) - (symbolCount M) ℓ - d ℓ) / 2⌋) ∧
        (∀ (i : Fin r) (ℓ : Fin k),
          FloorRing.ApproxEq (((Θ i ℓ + (rowSymbolCount M) i ℓ : ℕ) : ℤ) : ℚ)
            ((ρ ℓ : ℚ) / (n : ℚ))) := by
  let G := amalgCompleteLoopedDiff n r
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨hhead, havg, htot, hloop⟩ := (isAmalgCompletionColoring_iff n ρ d M c).mp hc
    let Θ : Matrix (Fin r) (Fin k) ℕ := of fun i ℓ ↦ ((G.colorSubgraph c ℓ).degree (.inl i))
    refine ⟨Θ, fun i ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun i ℓ ↦ ?_⟩
    · simp only [Θ, of_apply]; rw [G.sum_colorSubgraph_degree c (.inl i)]; dsimp only [G]
      rw [amalgCompleteLoopedDiff_def, LoopedMultigraph.mapVerts_degree,
        completeLoopedDiff_verts, filter_amalg_inl hrlt.le i, Finset.sum_singleton]
      exact completeLoopedDiff_degree_of_lt i.2
    · obtain ⟨_, _, _, hhand⟩ := amalg_colorSubgraph_invariants n r c ℓ; have htot_ℓ := htot ℓ
      have hnat : (symbolCount M) ℓ + (∑ i : Fin r, Θ i ℓ) +
          (G.colorSubgraph c ℓ).degree (.inr ()) = ρ ℓ := by
        simp only [Θ, of_apply]; dsimp only [G] at hhand ⊢; omega
      have hcZ : (((symbolCount M) ℓ + (∑ i : Fin r, Θ i ℓ) +
          (G.colorSubgraph c ℓ).degree (.inr ()) : ℕ) : ℤ) = (ρ ℓ : ℤ) := congrArg Nat.cast hnat
      push_cast at hcZ
      have hdeg_eq : (((G.colorSubgraph c ℓ).degree (.inr ()) : ℕ) : ℚ) =
          (((ρ ℓ : ℤ) - (symbolCount M) ℓ - ∑ i : Fin r, (Θ i ℓ : ℤ)) : ℚ) := by
        exact_mod_cast (by linarith : ((G.colorSubgraph c ℓ).degree (.inr ()) : ℤ) =
          (ρ ℓ : ℤ) - (symbolCount M) ℓ - ∑ i : Fin r, (Θ i ℓ : ℤ))
      simpa only [← hdeg_eq] using havg ℓ
    · obtain ⟨hdeg_inl, hone, hdeg_inr, hhand⟩ := amalg_colorSubgraph_invariants n r c ℓ
      have htot_ℓ := htot ℓ; have hloop_ℓ := hloop ℓ
      have hsum_eq : ∑ i : Fin r, ((amalgCompleteLoopedDiff n r).colorSubgraph c ℓ).edgeMult
          (.inl i) (.inr ()) = ∑ i : Fin r, Θ i ℓ :=
        Finset.sum_congr rfl fun i _ ↦ (hdeg_inl i).symm
      have hineq_nat : (symbolCount M) ℓ + d ℓ + 2 * (∑ i : Fin r, Θ i ℓ) ≤ ρ ℓ := by
        simp only [Θ, of_apply] at hsum_eq ⊢; dsimp only [G] at hsum_eq ⊢; omega
      rw [Int.le_floor]; have hcZ := Int.ofNat_le.mpr hineq_nat; push_cast at hcZ
      have hineq_rat : 2 * ((∑ i : Fin r, (Θ i ℓ : ℤ) : ℤ) : ℚ) ≤
          (ρ ℓ : ℚ) - (symbolCount M) ℓ - d ℓ := by
        exact_mod_cast (by linarith :
          2 * (∑ i : Fin r, (Θ i ℓ : ℤ)) ≤ (ρ ℓ : ℤ) - (symbolCount M) ℓ - d ℓ)
      linarith
    · simp only [Θ, of_apply, add_comm _ ((rowSymbolCount M) i ℓ)]; exact hhead i ℓ
  · rintro ⟨Θ, hΘ_row, hΘ_avg, hΘ_ub, hΘ_head⟩
    classical
    have hk : 1 ≤ k := hρ.one_le_card hn
    obtain ⟨w_l1, w_l2, hw_l1_sum, hw_l2_sum, hd_le_w1, htot_eq⟩ :=
      exists_amalg_loop_weights hrlt ((isSymbolBudget_iff n ρ).mp hρ).2 hd hadm hΘ_row hΘ_ub
    let S_l1 := G.edges.filter fun e ↦ G.endpts e = {.inr ()}
    let S_l2 := G.edges.filter fun e ↦ G.endpts e = {.inr (), .inr ()}
    let S_cr : Fin r → Finset (Sym2 (Fin n)) := fun i ↦
      G.edges.filter fun e ↦ G.endpts e = {.inl i, .inr ()}
    obtain ⟨f_l1, hf_l1⟩ := exists_coloring_card_eq S_l1 hk w_l1 (hw_l1_sum.trans
      ((amalgCompleteLoopedDiff_loopOneMult_inr n r).symm.trans
        (LoopedMultigraph.loopOneMult_eq_card_filter _ _)))
    obtain ⟨f_l2, hf_l2⟩ := exists_coloring_card_eq S_l2 hk w_l2 (hw_l2_sum.trans
      ((amalgCompleteLoopedDiff_loopTwoMult_inr n r).symm.trans
        (LoopedMultigraph.loopTwoMult_eq_card_filter _ _)))
    choose f_cr hf_cr using fun i : Fin r ↦ exists_coloring_card_eq (S_cr i) hk (fun ℓ ↦ Θ i ℓ)
      ((hΘ_row i).trans ((amalgCompleteLoopedDiff_edgeMult_inl_inr n r i).symm.trans
        (LoopedMultigraph.edgeMult_eq_card_filter _ _ _)))
    let c : Sym2 (Fin n) → Fin k := fun e ↦
      if e ∈ S_l1 then f_l1 e else if e ∈ S_l2 then f_l2 e
      else if h : ∃ i : Fin r, e ∈ S_cr i then f_cr (Classical.choose h) e else ⟨0, hk⟩
    have hc_on_l1 : ∀ e ∈ S_l1, c e = f_l1 e := fun e he ↦ by simp [c, he]
    have hc_on_l2 : ∀ e ∈ S_l2, c e = f_l2 e := fun e he ↦ by
      have hnot1 : e ∉ S_l1 := fun h1 ↦ by
        have hc := congrArg Multiset.card
          ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp he).2); simp at hc
      simp [c, hnot1, he]
    have hc_on_cr : ∀ (i : Fin r), ∀ e ∈ S_cr i, c e = f_cr i e := fun i e he ↦ by
      have eq_cr := (Finset.mem_filter.mp he).2
      have hnot1 : e ∉ S_l1 := fun h1 ↦ by
        have hc := congrArg Multiset.card ((Finset.mem_filter.mp h1).2.symm.trans eq_cr); simp at hc
      have hnot2 : e ∉ S_l2 := fun h2 ↦ by
        have hm : (.inl i : Fin r ⊕ Unit) ∈ ({.inr (), .inr ()} : Multiset _) := by
          rw [← (Finset.mem_filter.mp h2).2, eq_cr]; simp
        simp at hm
      have hex : ∃ j : Fin r, e ∈ S_cr j := ⟨i, he⟩
      have hchoose_eq : Classical.choose hex = i := by
        simpa using (show (.inl (Classical.choose hex) : Fin r ⊕ Unit) ∈ ({.inl i, .inr ()} :
          Multiset _) by rw [← eq_cr, (Finset.mem_filter.mp (Classical.choose_spec hex)).2]; simp)
      simp [c, hnot1, hnot2, hex, hchoose_eq]
    have hH_l1 (ℓ : Fin k) : (G.colorSubgraph c ℓ).loopOneMult (.inr ()) = w_l1 ℓ := by
      rw [LoopedMultigraph.loopOneMult_eq_card_filter,
        colorSubgraph_endpts_filter_card G c f_l1 _ ℓ hc_on_l1, hf_l1 ℓ]
    have hH_l2 (ℓ : Fin k) : (G.colorSubgraph c ℓ).loopTwoMult (.inr ()) = w_l2 ℓ := by
      rw [LoopedMultigraph.loopTwoMult_eq_card_filter,
        colorSubgraph_endpts_filter_card G c f_l2 _ ℓ hc_on_l2, hf_l2 ℓ]
    have hH_cr (i : Fin r) (ℓ : Fin k) :
        (G.colorSubgraph c ℓ).edgeMult (.inl i) (.inr ()) = Θ i ℓ := by
      rw [LoopedMultigraph.edgeMult_eq_card_filter,
        colorSubgraph_endpts_filter_card G c (f_cr i) _ ℓ (hc_on_cr i), hf_cr i ℓ]
    refine ⟨c, (isAmalgCompletionColoring_iff n ρ d M c).mpr ⟨fun i ℓ ↦ ?_, fun ℓ ↦ ?_,
      fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩⟩
    · obtain ⟨hdeg_inl, _, _, _⟩ := amalg_colorSubgraph_invariants n r c ℓ
      change FloorRing.ApproxEq
        ((((rowSymbolCount M) i ℓ + (G.colorSubgraph c ℓ).degree (.inl i) : ℕ) : ℤ) : ℚ) _
      rw [hdeg_inl i, hH_cr i ℓ, add_comm]; exact hΘ_head i ℓ
    · obtain ⟨_, _, hdeg_inr, _⟩ := amalg_colorSubgraph_invariants n r c ℓ
      change FloorRing.ApproxEq (((G.colorSubgraph c ℓ).degree (.inr ()) : ℚ) / _) _
      have hdeg_val : (G.colorSubgraph c ℓ).degree (.inr ()) =
          w_l1 ℓ + 2 * w_l2 ℓ + ∑ i : Fin r, Θ i ℓ := by
        rw [hdeg_inr, hH_l1 ℓ, hH_l2 ℓ, Finset.sum_congr rfl fun i _ ↦ hH_cr i ℓ]
      have htZ : (((symbolCount M) ℓ + w_l1 ℓ + 2 * w_l2 ℓ +
          2 * (∑ i : Fin r, Θ i ℓ) : ℕ) : ℤ) = (ρ ℓ : ℤ) := congrArg Nat.cast (htot_eq ℓ)
      have hdeg_Q : (((G.colorSubgraph c ℓ).degree (.inr ()) : ℕ) : ℚ) =
          (((ρ ℓ : ℤ) - (symbolCount M) ℓ - ∑ i : Fin r, (Θ i ℓ : ℤ)) : ℚ) := by
        exact_mod_cast (by rw [hdeg_val]; push_cast at htZ ⊢; linarith :
          (((G.colorSubgraph c ℓ).degree (.inr ()) : ℕ) : ℤ) =
            (ρ ℓ : ℤ) - (symbolCount M) ℓ - ∑ i : Fin r, (Θ i ℓ : ℤ))
      simpa only [hdeg_Q] using hΘ_avg ℓ
    · obtain ⟨hdeg_inl, _, hdeg_inr, hhand⟩ := amalg_colorSubgraph_invariants n r c ℓ
      change (symbolCount M) ℓ + (G.colorSubgraph c ℓ).oneLoops.card +
        2 * (G.colorSubgraph c ℓ).twoEdges.card = ρ ℓ
      have hsum_inl : ∑ i : Fin r, (G.colorSubgraph c ℓ).degree (.inl i) = ∑ i : Fin r, Θ i ℓ :=
        Finset.sum_congr rfl fun i _ ↦ (hdeg_inl i).trans (hH_cr i ℓ)
      have hsum_cr : ∑ i : Fin r, (G.colorSubgraph c ℓ).edgeMult (.inl i) (.inr ()) =
          ∑ i : Fin r, Θ i ℓ := Finset.sum_congr rfl fun i _ ↦ hH_cr i ℓ
      dsimp only [G] at hsum_inl hsum_cr ⊢
      rw [add_assoc, hhand, hsum_inl, hdeg_inr, hH_l1 ℓ, hH_l2 ℓ, hsum_cr]
      have ht := htot_eq ℓ; omega
    · change d ℓ ≤ (G.colorSubgraph c ℓ).loopOneMult (.inr ()); rw [hH_l1 ℓ]; exact hd_le_w1 ℓ
end ThetaMatrixBridge
end Papers.arxiv_2606_28634
