module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.RefinedIndex
public import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases

/-!
# Holt–Klee Admissibility and the Double Twist Orientation

This module formalizes Holt–Klee admissibility (`HasHoltKleePaths`, `IsAdmissibleUSO`) and the
$2 \times 3$ double twist orientation $\mathrm{DT}$ (`doubleTwist` on `dtSubgrid`) from
Section 1 (lines 85–92) of Sandro M. Roch, *Signotopes
Induce Unique Sink Orientations on Grids* (`arXiv:2604.04097v1`).

## Main declarations

* `Papers.arxiv_2604_04097.DirPath`, `Papers.arxiv_2604_04097.DirPath.InternallyDisjoint`:
  simple directed paths in a subgrid and internal vertex-disjointness.
* `Papers.arxiv_2604_04097.HasHoltKleePaths`, `Papers.arxiv_2604_04097.IsAdmissibleUSO`:
  the Holt–Klee condition and admissible USOs.
* `Papers.arxiv_2604_04097.dtSubgrid`, `Papers.arxiv_2604_04097.doubleTwist`: the $2 \times 3$
  double twist orientation $\mathrm{DT}$, proved acyclic (`isAcyclicIn_doubleTwist`), a USO
  (`isUSO_doubleTwist`), and not admissible (`not_isAdmissibleUSO_doubleTwist`).

## Source correspondence

* Section 1, lines 85–92 and Figure 2: `DirPath`,
  `HasHoltKleePaths`, `IsAdmissibleUSO`, `dtSubgrid`, `doubleTwist`,
  `isAcyclicIn_doubleTwist`, `isUSO_doubleTwist`, `not_isAdmissibleUSO_doubleTwist`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open scoped Finset

/-! ### 5. Admissibility (Holt–Klee condition) and the double twist $\mathrm{DT}$ -/

section Admissibility

variable {r : ℕ}

/-- A simple directed path in $(O, S)$ from $s$ to $t$. -/
@[ext]
structure DirPath (O : GridOrientation r) (S : Subgrid r) (s t : Fin r → ℕ) where
  /-- The sequence of vertices visited along the directed path. -/
  support : List (Fin r → ℕ)
  /-- The vertex sequence is duplicate-free. -/
  nodup : support.Nodup
  /-- The path starts at $s$. -/
  head? : support.head? = some s
  /-- The path ends at $t$. -/
  getLast? : support.getLast? = some t
  /-- All visited vertices lie in $S$. -/
  subset_verts : ∀ v ∈ support, v ∈ S.verts
  /-- Consecutive vertices are joined by directed edges in $O$. -/
  isChain : support.IsChain O.arc

/-- Two directed paths from $s$ to $t$ are internally disjoint if any common vertex is one of the
endpoints $s$ or $t$. -/
def DirPath.InternallyDisjoint {O : GridOrientation r} {S : Subgrid r} {s t : Fin r → ℕ}
    (p q : DirPath O S s t) : Prop :=
  ∀ v ∈ p.support, v ∈ q.support → v = s ∨ v = t

theorem DirPath.internallyDisjoint_def {O : GridOrientation r} {S : Subgrid r} {s t : Fin r → ℕ}
    (p q : DirPath O S s t) :
    p.InternallyDisjoint q ↔ ∀ v ∈ p.support, v ∈ q.support → v = s ∨ v = t := Iff.rfl

/-- Internal disjointness of directed paths is symmetric. -/
theorem DirPath.InternallyDisjoint.symm {O : GridOrientation r} {S : Subgrid r} {s t : Fin r → ℕ}
    {p q : DirPath O S s t} (h : p.InternallyDisjoint q) : q.InternallyDisjoint p :=
  fun v hq hp ↦ h v hp hq

/-- A subgrid $S$ satisfies the Holt–Klee path condition for $O$ if there exist a source $s$ and a
sink $t$ in $S$ connected by $\mathrm{polytopeDim}(S)$ many distinct, pairwise internally disjoint
directed paths in $(O, S)$. -/
def HasHoltKleePaths (O : GridOrientation r) (S : Subgrid r) : Prop :=
  ∃ s t, IsSourceIn O S s ∧ IsSinkIn O S t ∧
    ∃ P : Fin S.polytopeDim → DirPath O S s t,
      Function.Injective P ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)

theorem hasHoltKleePaths_def (O : GridOrientation r) (S : Subgrid r) :
    HasHoltKleePaths O S ↔
      ∃ s t, IsSourceIn O S s ∧ IsSinkIn O S t ∧
        ∃ P : Fin S.polytopeDim → DirPath O S s t,
          Function.Injective P ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := Iff.rfl

/-- A unique sink orientation $O$ on $S_0$ is admissible if every subgrid $S \le S_0$ satisfies
the Holt–Klee path condition. -/
def IsAdmissibleUSO (O : GridOrientation r) (S₀ : Subgrid r) : Prop :=
  IsUSO O S₀ ∧ ∀ S ≤ S₀, HasHoltKleePaths O S

theorem isAdmissibleUSO_def (O : GridOrientation r) (S₀ : Subgrid r) :
    IsAdmissibleUSO O S₀ ↔ IsUSO O S₀ ∧ ∀ S ≤ S₀, HasHoltKleePaths O S := Iff.rfl

/-- Every admissible USO is a unique sink orientation. -/
theorem IsAdmissibleUSO.isUSO {O : GridOrientation r} {S₀ : Subgrid r}
    (h : IsAdmissibleUSO O S₀) : IsUSO O S₀ := h.1

/-- Admissibility of a unique sink orientation is inherited by all subgrids. -/
theorem IsAdmissibleUSO.mono {O : GridOrientation r} {S₁ S₀ : Subgrid r}
    (hS : S₁ ≤ S₀) (h : IsAdmissibleUSO O S₀) : IsAdmissibleUSO O S₁ :=
  ⟨h.1.mono hS, fun S hSS₁ ↦ h.2 S (hSS₁.trans hS)⟩

end Admissibility

section DoubleTwist

/-- The $2 \times 3$ subgrid $\{0, 1\} \times \{0, 1, 2\}$ supporting the double twist
$\mathrm{DT}$. -/
def dtSubgrid : Subgrid 2 where
  blocks := ![{0, 1}, {0, 1, 2}]
  nonempty i := by fin_cases i <;> decide

@[simp]
theorem dtSubgrid_blocks_zero : dtSubgrid.blocks 0 = {0, 1} := rfl

@[simp]
theorem dtSubgrid_blocks_one : dtSubgrid.blocks 1 = {0, 1, 2} := rfl

@[simp]
theorem dtSubgrid_gridDim : dtSubgrid.gridDim = 2 := by decide

@[simp]
theorem dtSubgrid_polytopeDim : dtSubgrid.polytopeDim = 3 := by decide

/-- Directed edge relation of the double twist $\mathrm{DT}$:
in each row (dimension $1$), edges are oriented $0 \to 1 \to 2$ and $0 \to 2$; in the columns
(dimension $0$), edges are oriented $(0, 0) \to (1, 0)$, $(1, 1) \to (0, 1)$, and
$(0, 2) \to (1, 2)$. -/
def doubleTwistArc (u v : Fin 2 → ℕ) : Prop :=
  (AdjInDim 1 u v ∧ u 1 < v 1) ∨
    (AdjInDim 0 u v ∧ if u 1 = 1 then v 0 < u 0 else u 0 < v 0)

/-- The double twist grid orientation $\mathrm{DT}$. -/
def doubleTwist : GridOrientation 2 where
  arc := doubleTwistArc
  arc_gridAdj := by rintro u v (⟨h, _⟩ | ⟨h, _⟩) <;> exact h.gridAdj
  arc_asymm := by
    rintro u v (⟨h₁, hlt₁⟩ | ⟨h₀, hlt₀⟩) (⟨h₁', hlt₁'⟩ | ⟨h₀', hlt₀'⟩)
    · exact lt_asymm hlt₁ hlt₁'
    · exact absurd (h₁.eq_of_adjInDim h₀'.symm) (by decide)
    · exact absurd (h₀.eq_of_adjInDim h₁'.symm) (by decide)
    · rw [← h₀.2 1 (by decide)] at hlt₀'
      split_ifs at hlt₀ hlt₀' <;> exact lt_asymm hlt₀ hlt₀'
  arc_total := by
    rintro u v ⟨i, hi⟩
    fin_cases i <;> dsimp at hi
    · have hu1 : u 1 = v 1 := hi.2 1 (by decide)
      by_cases hc : u 1 = 1 <;> rcases lt_or_gt_of_ne hi.1 with hlt | hgt
      · exact Or.inr (Or.inr ⟨hi.symm, by simp only [← hu1, hc, ↓reduceIte]; exact hlt⟩)
      · exact Or.inl (Or.inr ⟨hi, by simp only [hc, ↓reduceIte]; exact hgt⟩)
      · exact Or.inl (Or.inr ⟨hi, by simp only [hc, ↓reduceIte]; exact hlt⟩)
      · exact Or.inr (Or.inr ⟨hi.symm, by simp only [← hu1, hc, ↓reduceIte]; exact hgt⟩)
    · rcases lt_or_gt_of_ne hi.1 with hlt | hgt
      · exact Or.inl (Or.inl ⟨hi, hlt⟩)
      · exact Or.inr (Or.inl ⟨hi.symm, hgt⟩)

private def dtRank (u : Fin 2 → ℕ) : ℕ := 2 * u 1 + if u 1 = 1 then 1 - u 0 else u 0

private lemma mem_dtSubgrid_verts_iff {u : Fin 2 → ℕ} :
    u ∈ dtSubgrid.verts ↔ (u 0 = 0 ∨ u 0 = 1) ∧ (u 1 = 0 ∨ u 1 = 1 ∨ u 1 = 2) := by
  rw [Subgrid.mem_verts, Fin.forall_fin_two]; simp [dtSubgrid]

private lemma dtRank_lt_of_arc {u v : Fin 2 → ℕ}
    (hu : u ∈ dtSubgrid.verts) (hv : v ∈ dtSubgrid.verts) (harc : doubleTwist.arc u v) :
    dtRank u < dtRank v := by
  have hu0 : u 0 ≤ 1 := by rcases (mem_dtSubgrid_verts_iff.mp hu).1 with h | h <;> omega
  have hv0 : v 0 ≤ 1 := by rcases (mem_dtSubgrid_verts_iff.mp hv).1 with h | h <;> omega
  rcases harc with ⟨_, hlt₁⟩ | ⟨h₀, hlt₀⟩
  · dsimp [dtRank]; split_ifs <;> omega
  · have hu1 : u 1 = v 1 := h₀.2 1 (by decide)
    dsimp [dtRank]; rw [← hu1]
    split_ifs with hc
    · rw [hc] at hlt₀; simp only [↓reduceIte] at hlt₀; omega
    · simp only [hc, ↓reduceIte] at hlt₀; omega

private lemma dtRank_lt_of_transGen {u v : Fin 2 → ℕ}
    (h : Relation.TransGen
      (fun x y ↦ x ∈ dtSubgrid.verts ∧ y ∈ dtSubgrid.verts ∧ doubleTwist.arc x y) u v) :
    dtRank u < dtRank v := by
  induction h with
  | single h₁ => exact dtRank_lt_of_arc h₁.1 h₁.2.1 h₁.2.2
  | tail _ h₂ ih => exact lt_trans ih (dtRank_lt_of_arc h₂.1 h₂.2.1 h₂.2.2)

/-- The double twist orientation $\mathrm{DT}$ is acyclic on `dtSubgrid`. -/
theorem isAcyclicIn_doubleTwist : IsAcyclicIn doubleTwist dtSubgrid :=
  fun _ _ hcyc ↦ lt_irrefl _ (dtRank_lt_of_transGen hcyc)

private lemma doubleTwist_sink_unique (S : Subgrid 2) {u v : Fin 2 → ℕ}
    (hu : IsSinkIn doubleTwist S u) (hv : IsSinkIn doubleTwist S v) : u = v := by
  have hnot_lt : ∀ {x y : Fin 2 → ℕ}, IsSinkIn doubleTwist S x → y ∈ S.verts → ¬x 1 < y 1 := by
    intro x y hx hy hlt
    let w : Fin 2 → ℕ := Function.update x 1 (y 1)
    have hwS : w ∈ S.verts := Subgrid.mem_verts.mpr fun i ↦ by
      fin_cases i
      · simpa [w] using Subgrid.mem_verts.mp hx.1 0
      · simpa [w] using Subgrid.mem_verts.mp hy 1
    exact (isSinkIn_iff_forall_not_arc.mp hx).2 w hwS
      (Or.inl ⟨adjInDim_update_right (ne_of_lt hlt), by simpa [w] using hlt⟩)
  have hu1 : u 1 = v 1 :=
    le_antisymm (not_lt.mp (hnot_lt hv hu.1)) (not_lt.mp (hnot_lt hu hv.1))
  have hu0 : u 0 = v 0 := by
    by_contra hne
    have hadj : AdjInDim 0 u v := ⟨hne, fun j hj ↦ by
      fin_cases j; · exact False.elim (hj rfl)
      · exact hu1⟩
    exact doubleTwist.arc_asymm (hu.2 v hv.1 hadj.gridAdj) (hv.2 u hu.1 hadj.symm.gridAdj)
  ext i; fin_cases i
  · exact hu0
  · exact hu1

/-- The double twist orientation $\mathrm{DT}$ is a unique sink orientation on `dtSubgrid`. -/
theorem isUSO_doubleTwist : IsUSO doubleTwist dtSubgrid :=
  isUSO_of_isAcyclicIn_of_subsingleton_sink isAcyclicIn_doubleTwist
    fun S _ _ _ hu hv ↦ doubleTwist_sink_unique S hu hv

private lemma isSourceIn_doubleTwist : IsSourceIn doubleTwist dtSubgrid ![0, 0] := by
  rw [isSourceIn_iff_forall_not_arc]
  have hs : (![0, 0] : Fin 2 → ℕ) ∈ dtSubgrid.verts := by rw [mem_dtSubgrid_verts_iff]; simp
  refine ⟨hs, fun w hw harc ↦ ?_⟩
  have hlt := dtRank_lt_of_arc hw hs harc; change dtRank w < 0 at hlt; omega

private lemma isSinkIn_doubleTwist : IsSinkIn doubleTwist dtSubgrid ![1, 2] := by
  rw [isSinkIn_iff_forall_not_arc]
  have ht : (![1, 2] : Fin 2 → ℕ) ∈ dtSubgrid.verts := by rw [mem_dtSubgrid_verts_iff]; simp
  refine ⟨ht, fun w hw harc ↦ ?_⟩
  have hlt := dtRank_lt_of_arc ht hw harc
  have hw_le : dtRank w ≤ 5 := by
    rcases mem_dtSubgrid_verts_iff.mp hw with ⟨h0 | h0, h1 | h1 | h1⟩ <;> simp [dtRank, h0, h1]
  change 5 < dtRank w at hlt; omega

private lemma vec2_ext {u v : Fin 2 → ℕ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma doubleTwist_arc_zero_zero {v : Fin 2 → ℕ}
    (hv : v ∈ dtSubgrid.verts) (harc : doubleTwist.arc ![0, 0] v) :
    v = ![1, 0] ∨ v = ![0, 1] ∨ v = ![0, 2] := by
  rcases mem_dtSubgrid_verts_iff.mp hv with ⟨h0, h1⟩
  rcases harc with ⟨hadj1, hlt1⟩ | ⟨hadj0, _⟩
  · have hv0 : v 0 = 0 := (hadj1.2 0 (by decide)).symm
    have hgt : 0 < v 1 := hlt1
    rcases h1 with hv1 | hv1 | hv1
    · omega
    · exact Or.inr (Or.inl (vec2_ext (by simp [hv0]) (by simp [hv1])))
    · exact Or.inr (Or.inr (vec2_ext (by simp [hv0]) (by simp [hv1])))
  · have hv1 : v 1 = 0 := (hadj0.2 1 (by decide)).symm
    have hne0 : 0 ≠ v 0 := hadj0.1
    rcases h0 with hv0 | hv0
    · omega
    · exact Or.inl (vec2_ext (by simp [hv0]) (by simp [hv1]))

private lemma doubleTwist_arc_zero_one {v : Fin 2 → ℕ}
    (hv : v ∈ dtSubgrid.verts) (harc : doubleTwist.arc ![0, 1] v) : v = ![0, 2] := by
  rcases mem_dtSubgrid_verts_iff.mp hv with ⟨_, h1⟩
  rcases harc with ⟨hadj1, hlt1⟩ | ⟨_, hlt0⟩
  · have hv0 : v 0 = 0 := (hadj1.2 0 (by decide)).symm
    have hgt : 1 < v 1 := hlt1
    rcases h1 with hv1 | hv1 | hv1
    · omega
    · omega
    · exact vec2_ext (by simp [hv0]) (by simp [hv1])
  · change (if (1 : ℕ) = 1 then v 0 < 0 else 0 < v 0) at hlt0; simp at hlt0

private lemma dirPath_doubleTwist_mem_cut
    (p : DirPath doubleTwist dtSubgrid ![0, 0] ![1, 2]) :
    (![1, 0] : Fin 2 → ℕ) ∈ p.support ∨ (![0, 2] : Fin 2 → ℕ) ∈ p.support := by
  rcases p with ⟨L, _, hhead, hlast, hverts, hchain⟩
  dsimp only
  rcases L with _ | ⟨v₀, L₁⟩
  · simp at hhead
  · simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rcases L₁ with _ | ⟨v₁, L₂⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      have h0 := congrFun hlast 0; simp at h0
    · rw [List.isChain_cons_cons] at hchain
      rcases hchain with ⟨harc₁, hchain₁⟩
      rcases doubleTwist_arc_zero_zero (hverts v₁ (by simp)) harc₁ with rfl | rfl | rfl
      · left; simp
      · rcases L₂ with _ | ⟨v₂, L₃⟩
        · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
          have h0 := congrFun hlast 0; simp at h0
        · rw [List.isChain_cons_cons] at hchain₁
          have hv₂_eq := doubleTwist_arc_zero_one (hverts v₂ (by simp)) hchain₁.1
          subst hv₂_eq; right; simp
      · right; simp

/-- The double twist orientation $\mathrm{DT}$ is not an admissible unique sink orientation on
`dtSubgrid` (Section 1, lines 85–92 and `\label{fig:pla2uso:double_twist}`). -/
theorem not_isAdmissibleUSO_doubleTwist : ¬IsAdmissibleUSO doubleTwist dtSubgrid := by
  rintro ⟨_, hHK⟩
  rcases hHK dtSubgrid le_rfl with ⟨s, t, hs, ht, P, _, hdisj⟩
  rcases isUSO_doubleTwist.existsUnique_isSourceIn (S := dtSubgrid) le_rfl with ⟨_, _, huniq_s⟩
  rcases isUSO_doubleTwist dtSubgrid le_rfl with ⟨_, _, huniq_t⟩
  have hs_eq : s = ![0, 0] := (huniq_s s hs).trans (huniq_s ![0, 0] isSourceIn_doubleTwist).symm
  have ht_eq : t = ![1, 2] := (huniq_t t ht).trans (huniq_t ![1, 2] isSinkIn_doubleTwist).symm
  subst hs_eq; subst ht_eq
  let i₀ : Fin dtSubgrid.polytopeDim := ⟨0, by decide⟩
  let i₁ : Fin dtSubgrid.polytopeDim := ⟨1, by decide⟩
  let i₂ : Fin dtSubgrid.polytopeDim := ⟨2, by decide⟩
  have hnotA : ∀ {i j : Fin dtSubgrid.polytopeDim}, i ≠ j →
      (![1, 0] : Fin 2 → ℕ) ∈ (P i).support →
        (![1, 0] : Fin 2 → ℕ) ∈ (P j).support → False := fun hij hi hj ↦ by
    rcases hdisj hij ![1, 0] hi hj with hEq | hEq
    · have h0 := congrFun hEq 0; simp at h0
    · have h1 := congrFun hEq 1; simp at h1
  have hnotB : ∀ {i j : Fin dtSubgrid.polytopeDim}, i ≠ j →
      (![0, 2] : Fin 2 → ℕ) ∈ (P i).support →
        (![0, 2] : Fin 2 → ℕ) ∈ (P j).support → False := fun hij hi hj ↦ by
    rcases hdisj hij ![0, 2] hi hj with hEq | hEq
    · have h1 := congrFun hEq 1; simp at h1
    · have h0 := congrFun hEq 0; simp at h0
  have h01 : i₀ ≠ i₁ := by decide
  have h02 : i₀ ≠ i₂ := by decide
  have h12 : i₁ ≠ i₂ := by decide
  rcases dirPath_doubleTwist_mem_cut (P i₀) with hA0 | hB0 <;>
    rcases dirPath_doubleTwist_mem_cut (P i₁) with hA1 | hB1 <;>
    rcases dirPath_doubleTwist_mem_cut (P i₂) with hA2 | hB2
  · exact hnotA h01 hA0 hA1
  · exact hnotA h01 hA0 hA1
  · exact hnotA h02 hA0 hA2
  · exact hnotB h12 hB1 hB2
  · exact hnotA h12 hA1 hA2
  · exact hnotB h02 hB0 hB2
  · exact hnotB h01 hB0 hB1
  · exact hnotB h01 hB0 hB1

end DoubleTwist

end Papers.arxiv_2604_04097
