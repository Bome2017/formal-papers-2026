module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Nickel, Justo Puerto, Simon Ramoser,
   Alberto Torrejon, "Revisiting transportation problems under Monge costs with applications to
   the Discrete Ordered Median Problem", arXiv:2602.15151 (v1), https://arxiv.org/abs/2602.15151.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15151.StaircasePath
public import PaperLib.Combinatorics.Enumerative.MonotoneMaps

/-!
# Staircase Boundary Indices, Prefix-Sum Extrema, and Galois Duality

This module formalizes the row-start and column-end boundary indices `j_i` and `i_j` of the
northwest-corner staircase path `nwPath s d`, their Galois connection and interval
characterizations, Corollary 2.7, and the bridge to `OrderHom.pointedZeroFinEquiv` from
Section 2 of Stefan Nickel, Justo Puerto, Simon Ramoser, and Alberto Torrejon, *Revisiting
transportation problems under Monge costs with applications to the Discrete Ordered Median Problem*
(`arXiv:2602.15151` (`v1`)).

## Main declarations

- `Papers.arxiv_2602_15151.nwRowStart`, `nwRowStart_def`, `nwRowStart_apply`,
  `isLeast_nwRowStart`, `nwRowStart_mem_nwPath`, `nwRowStart_le_of_mem_nwPath`, `nwRowStart_zero`,
  `nwRowStart_monotone`, `exists_step_nwRowStart`, `nwRowStart_prev_mem_nwPath`: row-start
  boundary index `j_i` and step properties.
- `Papers.arxiv_2602_15151.nwColEnd`, `nwColEnd_def`, `nwColEnd_apply`, `isGreatest_nwColEnd`,
  `nwColEnd_mem_nwPath`, `le_nwColEnd_of_mem_nwPath`, `nwColEnd_last`, `nwColEnd_monotone`,
  `exists_step_nwColEnd`, `nwColEnd_succ_mem_nwPath`: column-end boundary index `i_j` and step
  properties.
- `Papers.arxiv_2602_15151.nwRowStart_le_iff_le_nwColEnd`,
  `galoisConnection_nwRowStart_nwColEnd`, `mem_nwPath_iff_row_bounds`,
  `mem_nwPath_iff_col_bounds`: Galois connection and interval characterizations.
- `Papers.arxiv_2602_15151.nwRowStart_eq_min_prefixSum`, `nwRowStart_le_iff_prefixSum_le`,
  `le_nwColEnd_iff_prefixSum_le`, `nwColEnd_eq_max_prefixSum`: prefix-sum extrema
  (Corollary 2.7).
- `Papers.arxiv_2602_15151.nwRowStartOrderHom`, `coe_nwRowStartOrderHom_apply`,
  `nwColEndOrderHom`, `coe_nwColEndOrderHom_apply`,
  `pointedZeroFinEquiv_nwRowStartOrderHom_eq`, `symm_pointedZeroFinEquiv_nwColEndOrderHom_eq`:
  duality bridge via `OrderHom.pointedZeroFinEquiv`.

## Source correspondence

Corresponds to `main.tex`, Section 2 (`lines 300–351`): definitions
of `j_i` (`line 300`) and `i_j` (`line 315`), Corollary 2.7 (`\label{corollary_get_indices}`,
`lines 328–351`), and the Galois duality matching `OrderHom.pointedZeroFinEquiv`. All proofs rely
solely on standard Lean axioms. Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2602_15151

/-! ### 1. Row-start boundary index `nwRowStart` (`j_i`) -/

/-- Row-start boundary index `j_i = min {j : Fin q | (i, j) ∈ nwPath s d}` of row `i`. -/
noncomputable def nwRowStart {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ)
    (hq : 0 < q) (i : Fin p) : Fin q :=
  let S :=
    @Finset.filter (Fin q) (fun j ↦ (i, j) ∈ nwPath s d) (Classical.decPred _) Finset.univ
  if h : S.Nonempty then S.min' h else ⟨0, hq⟩

/-- Unapplied definitional equation for `nwRowStart`. -/
lemma nwRowStart_def {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) (hq : 0 < q) :
    nwRowStart s d hq = fun i ↦
      let S := @Finset.filter (Fin q) (fun j ↦ (i, j) ∈ nwPath s d)
        (Classical.decPred _) Finset.univ
      if h : S.Nonempty then S.min' h else ⟨0, hq⟩ := by rfl

/-- Pointwise evaluation of `nwRowStart`. -/
@[grind =]
lemma nwRowStart_apply {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) (hq : 0 < q) (i : Fin p) :
    nwRowStart s d hq i =
      let S := @Finset.filter (Fin q) (fun j ↦ (i, j) ∈ nwPath s d)
        (Classical.decPred _) Finset.univ
      if h : S.Nonempty then S.min' h else ⟨0, hq⟩ := by rfl

/-- `nwRowStart s d hq i` is the least column index `j` with `(i, j) ∈ nwPath s d`. -/
theorem isLeast_nwRowStart {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hq : 0 < q) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l)
    (i : Fin p) :
    IsLeast {j : Fin q | (i, j) ∈ nwPath s d} (nwRowStart s d hq i) := by
  classical
  obtain ⟨j₀, hj₀⟩ := exists_mem_nwPath_row hq hs hd hmass i
  set S := Finset.univ.filter (fun j : Fin q ↦ (i, j) ∈ nwPath s d)
  have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have heq : nwRowStart s d hq i = S.min' hS := by
    rw [nwRowStart_apply]; dsimp only; split_ifs with hne <;> [rfl; exact absurd hS hne]
  rw [heq]
  refine ⟨(Finset.mem_filter.mp (Finset.min'_mem S hS)).2, fun j hj ↦ ?_⟩
  exact Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Every `(i, nwRowStart s d hq i)` belongs to `nwPath s d`. -/
theorem nwRowStart_mem_nwPath {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hq : 0 < q) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l)
    (i : Fin p) :
    (i, nwRowStart s d hq i) ∈ nwPath s d :=
  (isLeast_nwRowStart hq hs hd hmass i).1

/-- Any cell `(i, j) ∈ nwPath s d` satisfies `nwRowStart s d hq i ≤ j`. -/
theorem nwRowStart_le_of_mem_nwPath {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hq : 0 < q) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l)
    {i : Fin p} {j : Fin q} (h : (i, j) ∈ nwPath s d) :
    nwRowStart s d hq i ≤ j :=
  (isLeast_nwRowStart hq hs hd hmass i).2 h

/-- For row `0`, `nwRowStart s d hq ⟨0, hp⟩ = ⟨0, hq⟩`. -/
@[simp]
theorem nwRowStart_zero {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) (hp : 0 < p) (hq : 0 < q) :
    nwRowStart s d hq ⟨0, hp⟩ = ⟨0, hq⟩ := by
  classical
  set S := Finset.univ.filter (fun j : Fin q ↦ (⟨0, hp⟩, j) ∈ nwPath s d)
  have h0 : ⟨0, hq⟩ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_mem_nwPath s d hp hq⟩
  have hS : S.Nonempty := ⟨⟨0, hq⟩, h0⟩
  have heq : nwRowStart s d hq ⟨0, hp⟩ = S.min' hS := by
    rw [nwRowStart_apply]; dsimp only; split_ifs with hne <;> [rfl; exact absurd hS hne]
  rw [heq]
  exact le_antisymm (Finset.min'_le S ⟨0, hq⟩ h0) (Fin.le_def.mpr (Nat.zero_le _))

/-- `nwRowStart s d hq` is monotone in the row index `i`. -/
theorem nwRowStart_monotone {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hq : 0 < q) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l) :
    Monotone (nwRowStart s d hq) := by
  intro i₁ i₂ hi
  rcases eq_or_lt_of_le hi with rfl | hilt
  · exact le_rfl
  · have hp : 0 < p := i₁.pos
    have hm₁ := nwRowStart_mem_nwPath hq hs hd hmass i₁
    have hm₂ := nwRowStart_mem_nwPath hq hs hd hmass i₂
    rw [nwPath_eq_range s d hp hq, Set.mem_range] at hm₁ hm₂
    obtain ⟨t₁, ht₁⟩ := hm₁
    obtain ⟨t₂, ht₂⟩ := hm₂
    have htlt : t₁ < t₂ := by
      by_contra hge
      push Not at hge
      have := nwCell_fst_monotone hp hq hs hd hmass hge
      dsimp only at this
      rw [ht₁, ht₂] at this
      exact not_lt_of_ge this hilt
    have := nwCell_snd_monotone hp hq hs hd hmass htlt.le
    dsimp only at this
    rwa [ht₁, ht₂] at this

/-- For `0 < i.val`, the cell `(i, nwRowStart s d hq i)` is entered via a `.down` step from
`(i - 1, nwRowStart s d hq i) ∈ nwPath s d`. -/
theorem exists_step_nwRowStart {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l)
    (hmass : ∑ k, s k = ∑ l, d l) {i : Fin p} (hi : 0 < i.val) :
    ∃ t : Fin (p + q - 2),
      nwCell s d hp hq ⟨t.val, by omega⟩ = (⟨i.val - 1, by omega⟩, nwRowStart s d hq i) ∧
        nwCell s d hp hq ⟨t.val + 1, by omega⟩ = (i, nwRowStart s d hq i) ∧
        nwMove s d t = .down := by
  set j₀ := nwRowStart s d hq i
  have hcell := (mem_nwPath_iff_nwCell_add hp hq hs hd hmass i j₀).mp
    (nwRowStart_mem_nwPath hq hs hd hmass i)
  set t : Fin (p + q - 2) := ⟨i.val + j₀.val - 1, by omega⟩
  have htsucc : (⟨t.val + 1, by omega⟩ : Fin (p + q - 1)) = ⟨i.val + j₀.val, by omega⟩ :=
    Fin.ext (by dsimp [t]; omega)
  rw [← htsucc] at hcell
  rcases hdir : nwMove s d t with _ | _
  · have hdown := nwCell_succ_of_down hp hq hs hd hmass hdir
    rw [hcell] at hdown
    have hprev1 : (nwCell s d hp hq ⟨t.val, by omega⟩).1 = ⟨i.val - 1, by omega⟩ := by
      have := congrArg (fun x ↦ x.1.val) hdown
      dsimp at this; ext; dsimp; omega
    have hprev2 : (nwCell s d hp hq ⟨t.val, by omega⟩).2 = j₀ := (congrArg Prod.snd hdown).symm
    exact ⟨t, Prod.ext hprev1 hprev2, hcell, hdir⟩
  · have hright := nwCell_succ_of_right hp hq hs hd hmass hdir
    rw [hcell] at hright
    have hprev1 : (nwCell s d hp hq ⟨t.val, by omega⟩).1 = i := (congrArg Prod.fst hright).symm
    have hprev2 : (nwCell s d hp hq ⟨t.val, by omega⟩).2.val + 1 = j₀.val :=
      (congrArg (fun x ↦ x.2.val) hright).symm
    have hprevMem : (i, (nwCell s d hp hq ⟨t.val, by omega⟩).2) ∈ nwPath s d := by
      rw [nwPath_eq_range s d hp hq, Set.mem_range]
      exact ⟨⟨t.val, by omega⟩, Prod.ext hprev1 rfl⟩
    have hle := nwRowStart_le_of_mem_nwPath hq hs hd hmass hprevMem
    rw [Fin.le_def] at hle; omega

/-- For `0 < i.val`, `(i - 1, nwRowStart s d hq i)` belongs to `nwPath s d`. -/
theorem nwRowStart_prev_mem_nwPath {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hq : 0 < q) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l)
    {i : Fin p} (hi : 0 < i.val) :
    (⟨i.val - 1, by omega⟩, nwRowStart s d hq i) ∈ nwPath s d := by
  obtain ⟨t, ht, _, _⟩ := exists_step_nwRowStart i.pos hq hs hd hmass hi
  rw [← ht]
  exact nwCell_mem_nwPath s d i.pos hq _

/-! ### 2. Column-end boundary index `nwColEnd` (`i_j`) -/

/-- Column-end boundary index `i_j = max {i : Fin p | (i, j) ∈ nwPath s d}` of column `j`. -/
noncomputable def nwColEnd {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ)
    (hp : 0 < p) (j : Fin q) : Fin p :=
  let S :=
    @Finset.filter (Fin p) (fun i ↦ (i, j) ∈ nwPath s d) (Classical.decPred _) Finset.univ
  if h : S.Nonempty then S.max' h else ⟨0, hp⟩

/-- Unapplied definitional equation for `nwColEnd`. -/
lemma nwColEnd_def {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) (hp : 0 < p) :
    nwColEnd s d hp = fun j ↦
      let S := @Finset.filter (Fin p) (fun i ↦ (i, j) ∈ nwPath s d)
        (Classical.decPred _) Finset.univ
      if h : S.Nonempty then S.max' h else ⟨0, hp⟩ := by rfl

/-- Pointwise evaluation of `nwColEnd`. -/
@[grind =]
lemma nwColEnd_apply {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) (hp : 0 < p) (j : Fin q) :
    nwColEnd s d hp j =
      let S := @Finset.filter (Fin p) (fun i ↦ (i, j) ∈ nwPath s d)
        (Classical.decPred _) Finset.univ
      if h : S.Nonempty then S.max' h else ⟨0, hp⟩ := by rfl

/-- `nwColEnd s d hp j` is the greatest row index `i` with `(i, j) ∈ nwPath s d`. -/
theorem isGreatest_nwColEnd {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l)
    (j : Fin q) :
    IsGreatest {i : Fin p | (i, j) ∈ nwPath s d} (nwColEnd s d hp j) := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_mem_nwPath_col hp hs hd hmass j
  set S := Finset.univ.filter (fun i : Fin p ↦ (i, j) ∈ nwPath s d)
  have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have heq : nwColEnd s d hp j = S.max' hS := by
    rw [nwColEnd_apply]; dsimp only; split_ifs with hne <;> [rfl; exact absurd hS hne]
  rw [heq]
  refine ⟨(Finset.mem_filter.mp (Finset.max'_mem S hS)).2, fun i hi ↦ ?_⟩
  exact Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Every `(nwColEnd s d hp j, j)` belongs to `nwPath s d`. -/
theorem nwColEnd_mem_nwPath {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l)
    (j : Fin q) :
    (nwColEnd s d hp j, j) ∈ nwPath s d :=
  (isGreatest_nwColEnd hp hs hd hmass j).1

/-- Any cell `(i, j) ∈ nwPath s d` satisfies `i ≤ nwColEnd s d hp j`. -/
theorem le_nwColEnd_of_mem_nwPath {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l)
    {i : Fin p} {j : Fin q} (h : (i, j) ∈ nwPath s d) :
    i ≤ nwColEnd s d hp j :=
  (isGreatest_nwColEnd hp hs hd hmass j).2 h

/-- In the final column `q - 1`, `nwColEnd` equals `p - 1`. -/
theorem nwColEnd_last {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l)
    (hmass : ∑ k, s k = ∑ l, d l) :
    nwColEnd s d hp ⟨q - 1, by omega⟩ = ⟨p - 1, by omega⟩ := by
  have hle := le_nwColEnd_of_mem_nwPath hp hs hd hmass (last_mem_nwPath hp hq hs hd hmass)
  have hlt := (nwColEnd s d hp ⟨q - 1, by omega⟩).isLt
  ext; rw [Fin.le_def] at hle; dsimp at hle ⊢; omega

/-- `nwColEnd s d hp` is monotone in the column index `j`. -/
theorem nwColEnd_monotone {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l) :
    Monotone (nwColEnd s d hp) := by
  intro j₁ j₂ hj
  rcases eq_or_lt_of_le hj with rfl | hjlt
  · exact le_rfl
  · have hq : 0 < q := j₁.pos
    have hm₁ := nwColEnd_mem_nwPath hp hs hd hmass j₁
    have hm₂ := nwColEnd_mem_nwPath hp hs hd hmass j₂
    rw [nwPath_eq_range s d hp hq, Set.mem_range] at hm₁ hm₂
    obtain ⟨t₁, ht₁⟩ := hm₁
    obtain ⟨t₂, ht₂⟩ := hm₂
    have htlt : t₁ < t₂ := by
      by_contra hge
      push Not at hge
      have := nwCell_snd_monotone hp hq hs hd hmass hge
      dsimp only at this
      rw [ht₁, ht₂] at this
      exact not_lt_of_ge this hjlt
    have := nwCell_fst_monotone hp hq hs hd hmass htlt.le
    dsimp only at this
    rwa [ht₁, ht₂] at this

/-- For `j.val + 1 < q`, the cell `(nwColEnd s d hp j, j)` exits column `j` via a `.right` step to
`(nwColEnd s d hp j, j + 1) ∈ nwPath s d`. -/
theorem exists_step_nwColEnd {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l)
    (hmass : ∑ k, s k = ∑ l, d l) {j : Fin q} (hj : j.val + 1 < q) :
    ∃ t : Fin (p + q - 2),
      nwCell s d hp hq ⟨t.val, by omega⟩ = (nwColEnd s d hp j, j) ∧
        nwCell s d hp hq ⟨t.val + 1, by omega⟩ = (nwColEnd s d hp j, ⟨j.val + 1, hj⟩) ∧
        nwMove s d t = .right := by
  set i₀ := nwColEnd s d hp j
  have hcell := (mem_nwPath_iff_nwCell_add hp hq hs hd hmass i₀ j).mp
    (nwColEnd_mem_nwPath hp hs hd hmass j)
  set t : Fin (p + q - 2) := ⟨i₀.val + j.val, by omega⟩
  have htlt : t.val < p + q - 2 := t.isLt
  have hteq : (⟨t.val, by omega⟩ : Fin (p + q - 1)) = ⟨i₀.val + j.val, by omega⟩ := rfl
  rw [← hteq] at hcell
  rcases hdir : nwMove s d t with _ | _
  · have hdown := nwCell_succ_of_down hp hq hs hd hmass hdir
    have hi₀lt : i₀.val + 1 < p := by
      have := nwCell_fst_lt_of_down hp hq hs hd hmass hdir
      rwa [hcell] at this
    have hnextMem : (⟨i₀.val + 1, hi₀lt⟩, j) ∈ nwPath s d := by
      rw [nwPath_eq_range s d hp hq, Set.mem_range]
      refine ⟨⟨t.val + 1, by omega⟩, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · have h1 := congrArg (fun x ↦ x.1.val) hdown
        have hc1 := congrArg (fun x ↦ x.1.val) hcell
        dsimp at h1 hc1 ⊢; omega
      · have h2 := congrArg (fun x ↦ x.2.val) hdown
        have hc2 := congrArg (fun x ↦ x.2.val) hcell
        dsimp at h2 hc2 ⊢; omega
    have hle := le_nwColEnd_of_mem_nwPath hp hs hd hmass hnextMem
    rw [Fin.le_def] at hle; dsimp [i₀] at hle; omega
  · have hright := nwCell_succ_of_right hp hq hs hd hmass hdir
    have hnext : nwCell s d hp hq ⟨t.val + 1, by omega⟩ = (i₀, ⟨j.val + 1, hj⟩) := by
      rw [hright]; ext <;> simp [hcell]
    exact ⟨t, hcell, hnext, hdir⟩

/-- For `j.val + 1 < q`, `(nwColEnd s d hp j, j + 1)` belongs to `nwPath s d`. -/
theorem nwColEnd_succ_mem_nwPath {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l)
    {j : Fin q} (hj : j.val + 1 < q) :
    (nwColEnd s d hp j, ⟨j.val + 1, hj⟩) ∈ nwPath s d := by
  obtain ⟨t, _, ht1, _⟩ := exists_step_nwColEnd hp j.pos hs hd hmass hj
  rw [← ht1]
  exact nwCell_mem_nwPath s d hp j.pos _

/-! ### 3. Galois connection and interval characterizations -/

/-- Galois connection `nwRowStart s d hq i ≤ j ↔ i ≤ nwColEnd s d hp j` between row-start and
column-end staircase boundary indices. -/
theorem nwRowStart_le_iff_le_nwColEnd {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l)
    (hmass : ∑ k, s k = ∑ l, d l) (i : Fin p) (j : Fin q) :
    nwRowStart s d hq i ≤ j ↔ i ≤ nwColEnd s d hp j := by
  constructor
  · intro hij
    exact (le_nwColEnd_of_mem_nwPath hp hs hd hmass
      (nwRowStart_mem_nwPath hq hs hd hmass i)).trans (nwColEnd_monotone hp hs hd hmass hij)
  · intro hij
    exact (nwRowStart_monotone hq hs hd hmass hij).trans
      (nwRowStart_le_of_mem_nwPath hq hs hd hmass (nwColEnd_mem_nwPath hp hs hd hmass j))

/-- `GaloisConnection` packaging of `nwRowStart_le_iff_le_nwColEnd`. -/
theorem galoisConnection_nwRowStart_nwColEnd {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l)
    (hmass : ∑ k, s k = ∑ l, d l) :
    GaloisConnection (nwRowStart s d hq) (nwColEnd s d hp) :=
  nwRowStart_le_iff_le_nwColEnd hp hq hs hd hmass

/-- Row-interval characterization of `nwPath s d` in terms of `nwRowStart`. -/
theorem mem_nwPath_iff_row_bounds {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hq : 0 < q) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l)
    (i : Fin p) (j : Fin q) :
    (i, j) ∈ nwPath s d ↔
      nwRowStart s d hq i ≤ j ∧
        ∀ (hi : i.val + 1 < p), j ≤ nwRowStart s d hq ⟨i.val + 1, hi⟩ := by
  have hp : 0 < p := i.pos
  constructor
  · intro hmem
    refine ⟨nwRowStart_le_of_mem_nwPath hq hs hd hmass hmem, fun hi ↦ ?_⟩
    have hmem' := nwRowStart_mem_nwPath hq hs hd hmass ⟨i.val + 1, hi⟩
    rw [nwPath_eq_range s d hp hq, Set.mem_range] at hmem hmem'
    obtain ⟨t₁, ht₁⟩ := hmem
    obtain ⟨t₂, ht₂⟩ := hmem'
    have htlt : t₁ < t₂ := by
      by_contra hge
      push Not at hge
      have := nwCell_fst_monotone hp hq hs hd hmass hge
      dsimp only at this
      rw [ht₁, ht₂] at this
      rw [Fin.le_def] at this; dsimp at this; omega
    have := nwCell_snd_monotone hp hq hs hd hmass htlt.le
    dsimp only at this
    rwa [ht₁, ht₂] at this
  · rintro ⟨hjge, hjle⟩
    rw [mem_nwPath_iff_nwCell_add hp hq hs hd hmass]
    set t₀ : Fin (p + q - 1) := ⟨i.val + j.val, by omega⟩
    have ht₀ : t₀.val = i.val + j.val := rfl
    have hsum₀ := nwCell_add_eq hp hq hs hd hmass t₀
    have hmin_mem := (mem_nwPath_iff_nwCell_add hp hq hs hd hmass i (nwRowStart s d hq i)).mp
      (nwRowStart_mem_nwPath hq hs hd hmass i)
    set t₁ : Fin (p + q - 1) := ⟨i.val + (nwRowStart s d hq i).val, by omega⟩
    have ht₁₀ : t₁ ≤ t₀ := by rw [Fin.le_def] at hjge ⊢; dsimp [t₁, t₀]; omega
    have hi_ge : i ≤ (nwCell s d hp hq t₀).1 := by
      have := nwCell_fst_monotone hp hq hs hd hmass ht₁₀
      dsimp only at this
      rwa [hmin_mem] at this
    have hi_le : (nwCell s d hp hq t₀).1 ≤ i := by
      by_cases hi : i.val + 1 < p
      · have hmax_mem : (i, nwRowStart s d hq ⟨i.val + 1, hi⟩) ∈ nwPath s d := by
          simpa using nwRowStart_prev_mem_nwPath hq hs hd hmass
            (i := ⟨i.val + 1, hi⟩) (by dsimp; omega)
        rw [mem_nwPath_iff_nwCell_add hp hq hs hd hmass] at hmax_mem
        set t₂ : Fin (p + q - 1) := ⟨i.val + (nwRowStart s d hq ⟨i.val + 1, hi⟩).val, by omega⟩
        have ht₀₂ : t₀ ≤ t₂ := by
          have h2 := hjle hi
          rw [Fin.le_def] at h2 ⊢; dsimp [t₀, t₂]; omega
        have := nwCell_fst_monotone hp hq hs hd hmass ht₀₂
        dsimp only at this
        rwa [hmax_mem] at this
      · rw [Fin.le_def]; have := (nwCell s d hp hq t₀).1.isLt; omega
    have hieq : (nwCell s d hp hq t₀).1 = i := le_antisymm hi_le hi_ge
    refine Prod.ext hieq (Fin.ext ?_)
    dsimp only at hsum₀ ⊢
    rw [ht₀, congrArg Fin.val hieq] at hsum₀
    omega

/-- Column-interval characterization of `nwPath s d` in terms of `nwColEnd`. -/
theorem mem_nwPath_iff_col_bounds {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l)
    (i : Fin p) (j : Fin q) :
    (i, j) ∈ nwPath s d ↔
      (∀ (hj : 0 < j.val), nwColEnd s d hp ⟨j.val - 1, by omega⟩ ≤ i) ∧
        i ≤ nwColEnd s d hp j := by
  have hq : 0 < q := j.pos
  rw [mem_nwPath_iff_row_bounds hq hs hd hmass]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun hj ↦ ?_, (nwRowStart_le_iff_le_nwColEnd hp hq hs hd hmass i j).mp h1⟩
    by_contra hlt
    push Not at hlt
    have hi1 : i.val + 1 < p := by
      have := (nwColEnd s d hp ⟨j.val - 1, by omega⟩).isLt
      rw [Fin.lt_def] at hlt; omega
    have hle : ⟨i.val + 1, hi1⟩ ≤ nwColEnd s d hp ⟨j.val - 1, by omega⟩ := by
      rw [Fin.lt_def] at hlt; rw [Fin.le_def]; dsimp; omega
    have hrow := (nwRowStart_le_iff_le_nwColEnd hp hq hs hd hmass _ _).mpr hle
    have hcontra := (h2 hi1).trans hrow
    rw [Fin.le_def] at hcontra; dsimp at hcontra; omega
  · rintro ⟨h1, h2⟩
    refine ⟨(nwRowStart_le_iff_le_nwColEnd hp hq hs hd hmass i j).mpr h2, fun hi ↦ ?_⟩
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · by_contra hlt
      push Not at hlt
      rw [Fin.lt_def] at hlt; omega
    · by_contra hlt
      push Not at hlt
      have hle : nwRowStart s d hq ⟨i.val + 1, hi⟩ ≤ ⟨j.val - 1, by omega⟩ := by
        rw [Fin.lt_def] at hlt; rw [Fin.le_def]; dsimp; omega
      have hcol := (nwRowStart_le_iff_le_nwColEnd hp hq hs hd hmass _ _).mp hle
      have hcontra := (h1 hjpos).trans' hcol
      rw [Fin.le_def] at hcontra; dsimp at hcontra; omega

/-! ### 4. Prefix-sum extremal characterizations (Corollary 2.7) -/

/-- Prefix-sum extremal characterization of `nwRowStart`: `nwRowStart s d hq i` is the least
`j : Fin q` satisfying `TauCeti.prefixSum i.val s ≤ TauCeti.prefixSum (j.val + 1) d`. -/
theorem nwRowStart_eq_min_prefixSum {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hq : 0 < q) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l)
    (i : Fin p) :
    IsLeast {j : Fin q | TauCeti.prefixSum i.val s ≤ TauCeti.prefixSum (j.val + 1) d}
      (nwRowStart s d hq i) := by
  classical
  have hp : 0 < p := i.pos
  have hmem_i : TauCeti.prefixSum i.val s ≤
      TauCeti.prefixSum ((nwRowStart s d hq i).val + 1) d := by
    have hchar := (mem_nwPath_iff_char hp hq hs hd hmass i (nwRowStart s d hq i)).mp
      (nwRowStart_mem_nwPath hq hs hd hmass i)
    rcases hchar.1 with hle | hi0
    · exact hle
    · rw [hi0, TauCeti.prefixSum_zero]
      exact TauCeti.prefixSum_zero d ▸
        TauCeti.monotone_prefixSum (x := d) hd (Nat.zero_le _)
  refine ⟨hmem_i, ?_⟩
  set S := Finset.univ.filter
    (fun j : Fin q ↦ TauCeti.prefixSum i.val s ≤ TauCeti.prefixSum (j.val + 1) d)
  have hS : S.Nonempty := ⟨nwRowStart s d hq i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_i⟩⟩
  set j₀ := S.min' hS
  have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hS
  have hj₀_le : TauCeti.prefixSum i.val s ≤ TauCeti.prefixSum (j₀.val + 1) d :=
    (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_path : (i, j₀) ∈ nwPath s d := by
    rw [mem_nwPath_iff_char hp hq hs hd hmass]
    refine ⟨Or.inl hj₀_le, ?_⟩
    rcases Nat.eq_zero_or_pos j₀.val with hj0 | hjpos
    · exact Or.inr (Or.inr hj0)
    · left
      set j' : Fin q := ⟨j₀.val - 1, by omega⟩
      have hj'lt : j' < j₀ := by rw [Fin.lt_def]; dsimp [j']; omega
      have hj'not : j' ∉ S := fun hm ↦ not_le_of_gt hj'lt (Finset.min'_le S j' hm)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj'not
      dsimp [j'] at hj'not
      rw [show j₀.val - 1 + 1 = j₀.val by omega] at hj'not
      exact hj'not.trans_le (TauCeti.monotone_prefixSum (x := s) hs (Nat.le_succ i.val))
  have hstart_le : nwRowStart s d hq i ≤ j₀ :=
    nwRowStart_le_of_mem_nwPath hq hs hd hmass hj₀_path
  intro j hj
  exact hstart_le.trans (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))

/-- Equivalence `nwRowStart s d hq i ≤ j` iff
`TauCeti.prefixSum i.val s ≤ TauCeti.prefixSum (j.val + 1) d`. -/
theorem nwRowStart_le_iff_prefixSum_le {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hq : 0 < q) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l)
    (i : Fin p) (j : Fin q) :
    nwRowStart s d hq i ≤ j ↔
      TauCeti.prefixSum i.val s ≤ TauCeti.prefixSum (j.val + 1) d := by
  have hleast := nwRowStart_eq_min_prefixSum hq hs hd hmass i
  refine ⟨fun hle ↦ hleast.1.trans ?_, fun hj ↦ hleast.2 hj⟩
  exact TauCeti.monotone_prefixSum (x := d) hd (by rw [Fin.le_def] at hle; omega)

/-- Equivalence `i ≤ nwColEnd s d hp j` iff
`TauCeti.prefixSum i.val s ≤ TauCeti.prefixSum (j.val + 1) d`. -/
theorem le_nwColEnd_iff_prefixSum_le {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l)
    (i : Fin p) (j : Fin q) :
    i ≤ nwColEnd s d hp j ↔
      TauCeti.prefixSum i.val s ≤ TauCeti.prefixSum (j.val + 1) d := by
  rw [← nwRowStart_le_iff_le_nwColEnd hp j.pos hs hd hmass,
    nwRowStart_le_iff_prefixSum_le j.pos hs hd hmass]

/-- Prefix-sum extremal characterization of `nwColEnd`: `nwColEnd s d hp j` is the greatest
`i : Fin p` satisfying `TauCeti.prefixSum i.val s ≤ TauCeti.prefixSum (j.val + 1) d`. -/
theorem nwColEnd_eq_max_prefixSum {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l)
    (j : Fin q) :
    IsGreatest {i : Fin p | TauCeti.prefixSum i.val s ≤ TauCeti.prefixSum (j.val + 1) d}
      (nwColEnd s d hp j) :=
  ⟨(le_nwColEnd_iff_prefixSum_le hp hs hd hmass _ j).mp le_rfl,
   fun i hi ↦ (le_nwColEnd_iff_prefixSum_le hp hs hd hmass i j).mpr hi⟩

/-! ### 5. Bridge to `OrderHom.pointedZeroFinEquiv` -/

/-- Bundled basepoint-zero monotone map `Fin p →o Fin (g + 1)` given by `nwRowStart`. -/
noncomputable def nwRowStartOrderHom {p g : ℕ} (s : Fin p → ℝ) (d : Fin (g + 1) → ℝ)
    (hp : 0 < p) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l) :
    {f : Fin p →o Fin (g + 1) // f ⟨0, hp⟩ = 0} :=
  ⟨{ toFun := nwRowStart s d (Nat.succ_pos g)
     monotone' := nwRowStart_monotone (Nat.succ_pos g) hs hd hmass },
   nwRowStart_zero s d hp (Nat.succ_pos g)⟩

/-- Coordinate evaluation of `nwRowStartOrderHom`. -/
@[simp, grind =]
theorem coe_nwRowStartOrderHom_apply {p g : ℕ} (s : Fin p → ℝ) (d : Fin (g + 1) → ℝ)
    (hp : 0 < p) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l)
    (i : Fin p) :
    (nwRowStartOrderHom s d hp hs hd hmass).1 i = nwRowStart s d (Nat.succ_pos g) i := by rfl

/-- Bundled monotone map `Fin g →o Fin p` given by `fun h ↦ nwColEnd s d hp h.castSucc`. -/
noncomputable def nwColEndOrderHom {p g : ℕ} (s : Fin p → ℝ) (d : Fin (g + 1) → ℝ)
    (hp : 0 < p) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l) :
    Fin g →o Fin p where
  toFun h := nwColEnd s d hp h.castSucc
  monotone' _ _ hh := nwColEnd_monotone hp hs hd hmass (Fin.castSucc_le_castSucc_iff.mpr hh)

/-- Coordinate evaluation of `nwColEndOrderHom`. -/
@[simp, grind =]
theorem coe_nwColEndOrderHom_apply {p g : ℕ} (s : Fin p → ℝ) (d : Fin (g + 1) → ℝ)
    (hp : 0 < p) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l)
    (h : Fin g) :
    nwColEndOrderHom s d hp hs hd hmass h = nwColEnd s d hp h.castSucc := by rfl

/-- Under `OrderHom.pointedZeroFinEquiv`, the row-start monotone map `nwRowStartOrderHom` maps
precisely to the column-end monotone map `nwColEndOrderHom`. -/
theorem pointedZeroFinEquiv_nwRowStartOrderHom_eq {p g : ℕ} (s : Fin p → ℝ)
    (d : Fin (g + 1) → ℝ) (hp : 0 < p) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l)
    (hmass : ∑ k, s k = ∑ l, d l) :
    OrderHom.pointedZeroFinEquiv p g hp (nwRowStartOrderHom s d hp hs hd hmass) =
      nwColEndOrderHom s d hp hs hd hmass := by
  refine DFunLike.ext _ _ fun h ↦ le_antisymm ?_ ?_
  · exact (nwRowStart_le_iff_le_nwColEnd hp (Nat.succ_pos g) hs hd hmass _ h.castSucc).mp
      ((OrderHom.pointedZeroFinEquiv_le_iff hp (nwRowStartOrderHom s d hp hs hd hmass) _ h).mpr
        le_rfl)
  · exact (OrderHom.pointedZeroFinEquiv_le_iff hp (nwRowStartOrderHom s d hp hs hd hmass) _ h).mp
      ((nwRowStart_le_iff_le_nwColEnd hp (Nat.succ_pos g) hs hd hmass _ h.castSucc).mpr le_rfl)

/-- Under `(OrderHom.pointedZeroFinEquiv).symm`, `nwColEndOrderHom` maps back to
`nwRowStartOrderHom`. -/
theorem symm_pointedZeroFinEquiv_nwColEndOrderHom_eq {p g : ℕ} (s : Fin p → ℝ)
    (d : Fin (g + 1) → ℝ) (hp : 0 < p) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l)
    (hmass : ∑ k, s k = ∑ l, d l) :
    (OrderHom.pointedZeroFinEquiv p g hp).symm (nwColEndOrderHom s d hp hs hd hmass) =
      nwRowStartOrderHom s d hp hs hd hmass :=
  (Equiv.symm_apply_eq (OrderHom.pointedZeroFinEquiv p g hp)).mpr
    (pointedZeroFinEquiv_nwRowStartOrderHom_eq s d hp hs hd hmass).symm

end Papers.arxiv_2602_15151
