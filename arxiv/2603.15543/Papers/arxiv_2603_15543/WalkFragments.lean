module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Mendes Araújo, Faustino Maciala, Pedro
   Patrício, "Drazin Inverses and Walk Structure of Oriented Dutch Windmill Graphs",
   arXiv:2603.15543v1, https://arxiv.org/abs/2603.15543v1, DOI:
   https://doi.org/10.1515/ms-2025-1060. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15543.Cycles

/-!
# Oriented Dutch Windmill Digraphs: Canonical Walk Fragments and Center-Split Normal Form

This module defines the canonical directed walk building blocks and center-split normal form in
`Papers.arxiv_2603_15543.orientedDutchWindmill m n`, formalizing the walk-decomposition
constructions from Section 2 (`lines 384--554`) of C. Mendes Araújo, Faustino Maciala, and Pedro
Patrício, *Drazin inverses and walk structure of oriented Dutch windmill graphs*,
`arXiv:2603.15543v1` (`Oriented_Duch_Windmill.tex`).

Specifically, we construct forward intra-petal segments
`Papers.arxiv_2603_15543.petalSegmentWalk`, petal-to-center walks
`Papers.arxiv_2603_15543.petalToCenter`, petal-cycle concatenations
`Papers.arxiv_2603_15543.windmillCycleChain`, shortest center-bridging walks
`Papers.arxiv_2603_15543.toCenterWalk` and `Papers.arxiv_2603_15543.fromCenterWalk`, and the
composite center-split walk `Papers.arxiv_2603_15543.centerSplitWalk`, together with their
unfolding equations, lengths, and vertex-membership characterizations.

## Main declarations

- **Intra-petal segments & petal-to-center walks**:
  `Papers.arxiv_2603_15543.petalSegmentWalk`,
  `Papers.arxiv_2603_15543.petalSegmentWalk_def`,
  `Papers.arxiv_2603_15543.petalSegmentWalk_self`,
  `Papers.arxiv_2603_15543.petalSegmentWalk_succ`,
  `Papers.arxiv_2603_15543.length_petalSegmentWalk`,
  `Papers.arxiv_2603_15543.mem_vertices_petalSegmentWalk_iff`,
  `Papers.arxiv_2603_15543.windmillCenter_notMem_vertices_petalSegmentWalk`,
  `Papers.arxiv_2603_15543.petalToCenter`,
  `Papers.arxiv_2603_15543.petalToCenter_def`,
  `Papers.arxiv_2603_15543.length_petalToCenter`,
  `Papers.arxiv_2603_15543.mem_vertices_petalToCenter_iff`.
- **Cycle chains & center-bridging walks**:
  `Papers.arxiv_2603_15543.windmillCycleChain`,
  `Papers.arxiv_2603_15543.windmillCycleChain_zero`,
  `Papers.arxiv_2603_15543.windmillCycleChain_succ`,
  `Papers.arxiv_2603_15543.windmillCycleChain_one`,
  `Papers.arxiv_2603_15543.windmillCycleChain_snoc`,
  `Papers.arxiv_2603_15543.length_windmillCycleChain`,
  `Papers.arxiv_2603_15543.toCenterWalk`,
  `Papers.arxiv_2603_15543.toCenterWalk_def`,
  `Papers.arxiv_2603_15543.toCenterWalk_center`,
  `Papers.arxiv_2603_15543.toCenterWalk_petalVertex`,
  `Papers.arxiv_2603_15543.length_toCenterWalk_center`,
  `Papers.arxiv_2603_15543.length_toCenterWalk_petalVertex`,
  `Papers.arxiv_2603_15543.length_toCenterWalk_le`,
  `Papers.arxiv_2603_15543.fromCenterWalk`,
  `Papers.arxiv_2603_15543.fromCenterWalk_def`,
  `Papers.arxiv_2603_15543.fromCenterWalk_center`,
  `Papers.arxiv_2603_15543.fromCenterWalk_petalVertex`,
  `Papers.arxiv_2603_15543.length_fromCenterWalk_center`,
  `Papers.arxiv_2603_15543.length_fromCenterWalk_petalVertex`,
  `Papers.arxiv_2603_15543.length_fromCenterWalk_le`.
- **Center-split normal-form walks**:
  `Papers.arxiv_2603_15543.centerSplitWalk`,
  `Papers.arxiv_2603_15543.centerSplitWalk_def`,
  `Papers.arxiv_2603_15543.length_centerSplitWalk`,
  `Papers.arxiv_2603_15543.windmillCenter_mem_vertices_centerSplitWalk`,
  `Papers.arxiv_2603_15543.vertices_centerSplitWalk_center_petalEnd`,
  `Papers.arxiv_2603_15543.vertices_centerSplitWalk_petalStart_center`,
  `Papers.arxiv_2603_15543.vertices_centerSplitWalk_petalVertex_petalVertex`.

## Source correspondence

- `Oriented_Duch_Windmill.tex` (`arXiv:2603.15543v1`):
  - Section 2 (`lines 400--434`, proof of `\label{walksn-1}`): shortest intra-petal segments
    $P_{ij}$ (`Papers.arxiv_2603_15543.petalSegmentWalk`), petal-to-center walks $Q_{i1}$
    (`Papers.arxiv_2603_15543.petalToCenter`), center-to-petal walks $Q_{1i}$
    (`Papers.arxiv_2603_15543.fromCenterWalk`), cycle concatenations
    $C^{r_s} \circ \cdots \circ C^{r_1}$ (`Papers.arxiv_2603_15543.windmillCycleChain`), and
    center-split walks $Q_{1j} \circ C^{r_s} \circ \cdots \circ C^{r_1} \circ Q_{i1}$
    (`Papers.arxiv_2603_15543.centerSplitWalk`).
  - Section 2 (`lines 447--545`, `\label{walksn-1a}` through `\label{walks2n-2}`): vertex-list
    and length specializations of `Papers.arxiv_2603_15543.centerSplitWalk` used across the
    walk classification and counting theorems.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_15543

open Digraph Finset Function

/-! ### Canonical Walk Fragments -/

section WalkFragments

private def petalSegmentRec (m n : ℕ) (k : Fin m) (j₁ : Fin (n - 1)) :
    ∀ (d : ℕ) (j₂ : Fin (n - 1)), j₂.1 = j₁.1 + d →
      TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
        (windmillPetalVertex m n k j₁) (windmillPetalVertex m n k j₂) :=
  Nat.rec
    (motive := fun d ↦ ∀ j₂ : Fin (n - 1), j₂.1 = j₁.1 + d →
      TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
        (windmillPetalVertex m n k j₁) (windmillPetalVertex m n k j₂))
    (fun j₂ hd ↦ (Fin.ext hd.symm : j₁ = j₂) ▸
      (TauCeti.ArrowWalk.nil (windmillPetalVertex m n k j₁) :
        TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom _ _))
    (fun d ih j₂ hd ↦
      let j' : Fin (n - 1) := ⟨j₁.1 + d, Nat.lt_of_le_of_lt (by omega) j₂.isLt⟩
      (ih j' rfl).cons ⟨(orientedDutchWindmill_adj_petalVertex_iff m n k k j' j₂).mpr ⟨rfl, hd⟩⟩)

/-- Canonical forward walk along petal `k` from `windmillPetalVertex m n k j₁` to
`windmillPetalVertex m n k j₂` (when `j₁.1 ≤ j₂.1`), avoiding
`Papers.arxiv_2603_15543.windmillCenter m n`. -/
@[expose] def petalSegmentWalk (m n : ℕ) (k : Fin m) (j₁ j₂ : Fin (n - 1)) (h : j₁.1 ≤ j₂.1) :
    TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
      (windmillPetalVertex m n k j₁) (windmillPetalVertex m n k j₂) :=
  Nat.rec (motive := fun d ↦ ∀ j₂ : Fin (n - 1), j₂.1 = j₁.1 + d →
      TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
        (windmillPetalVertex m n k j₁) (windmillPetalVertex m n k j₂))
    (fun j₂ hd ↦ (Fin.ext hd.symm : j₁ = j₂) ▸
      (TauCeti.ArrowWalk.nil (windmillPetalVertex m n k j₁) :
        TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom _ _))
    (fun d ih j₂ hd ↦ let j' : Fin (n - 1) := ⟨j₁.1 + d, Nat.lt_of_le_of_lt (by omega) j₂.isLt⟩
      (ih j' rfl).cons ⟨(orientedDutchWindmill_adj_petalVertex_iff m n k k j' j₂).mpr ⟨rfl, hd⟩⟩)
    (j₂.1 - j₁.1) j₂ (Nat.add_sub_of_le h).symm

/-- Definitional unfolding of `Papers.arxiv_2603_15543.petalSegmentWalk`. -/
theorem petalSegmentWalk_def (m n : ℕ) (k : Fin m) (j₁ j₂ : Fin (n - 1)) (h : j₁.1 ≤ j₂.1) :
    petalSegmentWalk m n k j₁ j₂ h = Nat.rec (motive := fun d ↦ ∀ j₂ : Fin (n - 1),
        j₂.1 = j₁.1 + d → TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
          (windmillPetalVertex m n k j₁) (windmillPetalVertex m n k j₂))
      (fun j₂ hd ↦ (Fin.ext hd.symm : j₁ = j₂) ▸
        (TauCeti.ArrowWalk.nil (windmillPetalVertex m n k j₁) :
          TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom _ _))
      (fun d ih j₂ hd ↦ let j' : Fin (n - 1) := ⟨j₁.1 + d, Nat.lt_of_le_of_lt (by omega) j₂.isLt⟩
        (ih j' rfl).cons ⟨(orientedDutchWindmill_adj_petalVertex_iff m n k k j' j₂).mpr ⟨rfl, hd⟩⟩)
      (j₂.1 - j₁.1) j₂ (Nat.add_sub_of_le h).symm := rfl

private lemma petalSegmentRec_eq (m n : ℕ) (k : Fin m) (j₁ j₂ : Fin (n - 1)) (h : j₁.1 ≤ j₂.1) :
    petalSegmentWalk m n k j₁ j₂ h =
      petalSegmentRec m n k j₁ (j₂.1 - j₁.1) j₂ (Nat.add_sub_of_le h).symm := rfl

private lemma petalSegmentRec_irrel (m n : ℕ) (k : Fin m) (j₁ : Fin (n - 1)) :
    ∀ (d₁ d₂ : ℕ), d₁ = d₂ → ∀ (j₂ : Fin (n - 1))
      (h₁ : j₂.1 = j₁.1 + d₁) (h₂ : j₂.1 = j₁.1 + d₂),
      petalSegmentRec m n k j₁ d₁ j₂ h₁ = petalSegmentRec m n k j₁ d₂ j₂ h₂ := by
  rintro d₁ d₂ rfl j₂ h₁ h₂
  rfl

/-- When `j₁ = j`, `Papers.arxiv_2603_15543.petalSegmentWalk m n k j j h` is the trivial nil
walk. -/
@[simp] theorem petalSegmentWalk_self (m n : ℕ) (k : Fin m) (j : Fin (n - 1))
    (h : j.1 ≤ j.1) :
    petalSegmentWalk m n k j j h = TauCeti.ArrowWalk.nil (windmillPetalVertex m n k j) := by
  rw [petalSegmentRec_eq]
  exact petalSegmentRec_irrel m n k j (j.1 - j.1) 0 (Nat.sub_self _) j _ rfl

private lemma petalSegmentRec_heq (m n : ℕ) (k : Fin m) (j₁ : Fin (n - 1)) (d : ℕ) :
    ∀ (j₂ j₂' : Fin (n - 1)), j₂ = j₂' →
      ∀ (h₁ : j₂.1 = j₁.1 + d) (h₂ : j₂'.1 = j₁.1 + d),
      petalSegmentRec m n k j₁ d j₂ h₁ ≍ petalSegmentRec m n k j₁ d j₂' h₂ := by
  rintro j₂ j₂' rfl h₁ h₂
  rfl

/-- Step relation for `Papers.arxiv_2603_15543.petalSegmentWalk` when `j₂.1 = j'.1 + 1`. -/
theorem petalSegmentWalk_succ {m n : ℕ} {k : Fin m} {j₁ j' j₂ : Fin (n - 1)}
    (h' : j₁.1 ≤ j'.1) (hstep : j₂.1 = j'.1 + 1) (h : j₁.1 ≤ j₂.1) :
    petalSegmentWalk m n k j₁ j₂ h =
      (petalSegmentWalk m n k j₁ j' h').cons
        ⟨(orientedDutchWindmill_adj_petalVertex_iff m n k k j' j₂).mpr ⟨rfl, hstep⟩⟩ := by
  have hd : j₂.1 - j₁.1 = (j'.1 - j₁.1) + 1 := by omega
  rw [petalSegmentRec_eq, petalSegmentRec_eq]
  rw [petalSegmentRec_irrel m n k j₁ (j₂.1 - j₁.1) ((j'.1 - j₁.1) + 1) hd j₂ _ (by omega)]
  change (petalSegmentRec m n k j₁ (j'.1 - j₁.1) ⟨j₁.1 + (j'.1 - j₁.1), _⟩ rfl).cons _ = _
  have hj'eq : (⟨j₁.1 + (j'.1 - j₁.1),
      Nat.lt_of_le_of_lt (by omega) j₂.isLt⟩ : Fin (n - 1)) = j' := Fin.ext (by dsimp only; omega)
  apply TauCeti.ArrowWalk.vertices_injective
  rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons]
  congr 1
  congr 1
  · exact congrArg (windmillPetalVertex m n k) hj'eq
  · exact petalSegmentRec_heq m n k j₁ (j'.1 - j₁.1) _ j' hj'eq _ _

private lemma length_petalSegmentRec (m n : ℕ) (k : Fin m) (j₁ : Fin (n - 1)) :
    ∀ (d : ℕ) (j₂ : Fin (n - 1)) (hd : j₂.1 = j₁.1 + d),
      (petalSegmentRec m n k j₁ d j₂ hd).length = d
  | 0, j₂, hd => by
    have heq : j₁ = j₂ := Fin.ext hd.symm
    subst heq; rfl
  | d + 1, j₂, hd => by
    let j' : Fin (n - 1) := ⟨j₁.1 + d, Nat.lt_of_le_of_lt (by omega) j₂.isLt⟩
    change (petalSegmentRec m n k j₁ d j' rfl).length + 1 = d + 1
    rw [length_petalSegmentRec m n k j₁ d j' rfl]

/-- The length of `Papers.arxiv_2603_15543.petalSegmentWalk m n k j₁ j₂ h` is
`j₂.1 - j₁.1`. -/
@[simp] theorem length_petalSegmentWalk (m n : ℕ) (k : Fin m) (j₁ j₂ : Fin (n - 1))
    (h : j₁.1 ≤ j₂.1) :
    (petalSegmentWalk m n k j₁ j₂ h).length = j₂.1 - j₁.1 :=
  length_petalSegmentRec m n k j₁ (j₂.1 - j₁.1) j₂ (Nat.add_sub_of_le h).symm

/-- Vertex membership along `Papers.arxiv_2603_15543.petalSegmentWalk m n k j₁ j₂ h`. -/
theorem mem_vertices_petalSegmentWalk_iff (m n : ℕ) (k : Fin m) (j₁ j₂ : Fin (n - 1))
    (h : j₁.1 ≤ j₂.1) (v : Fin (m * (n - 1) + 1)) :
    v ∈ (petalSegmentWalk m n k j₁ j₂ h).vertices ↔
      ∃ j : Fin (n - 1), j₁.1 ≤ j.1 ∧ j.1 ≤ j₂.1 ∧ v = windmillPetalVertex m n k j := by
  induction hd : j₂.1 - j₁.1 generalizing j₂ with
  | zero =>
    have heq : j₁ = j₂ := Fin.ext (by omega)
    subst heq
    rw [petalSegmentWalk_self, TauCeti.ArrowWalk.vertices_nil, List.mem_singleton]
    refine ⟨fun hv ↦ ⟨j₁, le_rfl, le_rfl, hv⟩, ?_⟩
    rintro ⟨j, hj1, hj2, hv⟩
    exact hv.trans (congrArg (windmillPetalVertex m n k) (Fin.ext (by omega)))
  | succ d ih =>
    have hjlt : j₂.1 - 1 < n - 1 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₂.isLt
    let j' : Fin (n - 1) := ⟨j₂.1 - 1, hjlt⟩
    rw [petalSegmentWalk_succ (j' := j') (by dsimp only [j']; omega)
        (by dsimp only [j']; omega) h,
      TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton,
      ih j' (by dsimp only [j']; omega) (by dsimp only [j']; omega)]
    refine ⟨?_, ?_⟩
    · rintro (⟨j, hj1, hj2, hv⟩ | hv)
      · exact ⟨j, hj1, by dsimp only [j'] at hj2; omega, hv⟩
      · exact ⟨j₂, h, le_rfl, hv⟩
    · rintro ⟨j, hj1, hj2, hv⟩
      rcases Nat.eq_or_lt_of_le hj2 with hjeq | hjlt2
      · exact Or.inr (hv.trans (congrArg (windmillPetalVertex m n k) (Fin.ext hjeq)))
      · exact Or.inl ⟨j, hj1, by dsimp only [j']; omega, hv⟩

/-- `Papers.arxiv_2603_15543.petalSegmentWalk` never visits
`Papers.arxiv_2603_15543.windmillCenter m n`. -/
@[simp] theorem windmillCenter_notMem_vertices_petalSegmentWalk (m n : ℕ) (k : Fin m)
    (j₁ j₂ : Fin (n - 1)) (h : j₁.1 ≤ j₂.1) :
    windmillCenter m n ∉ (petalSegmentWalk m n k j₁ j₂ h).vertices := by
  rw [mem_vertices_petalSegmentWalk_iff]
  rintro ⟨j, _, _, h0⟩
  exact center_ne_windmillPetalVertex m n k j h0

/-- Canonical walk from `windmillPetalVertex m n k j` to
`Papers.arxiv_2603_15543.windmillCenter m n`, hitting the center only at its target. -/
@[expose] def petalToCenter (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) (j : Fin (n - 1)) :
    TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
      (windmillPetalVertex m n k j) (windmillCenter m n) :=
  (petalSegmentWalk m n k j ⟨n - 2, by omega⟩ (by dsimp only; omega)).cons
    ⟨(orientedDutchWindmill_adj_petalVertex_center_iff m n k _).mpr (by dsimp only; omega)⟩

/-- Definitional unfolding of `Papers.arxiv_2603_15543.petalToCenter`. -/
theorem petalToCenter_def (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) (j : Fin (n - 1)) :
    petalToCenter m n hn k j =
      (petalSegmentWalk m n k j ⟨n - 2, by omega⟩ (by dsimp only; omega)).cons
        ⟨(orientedDutchWindmill_adj_petalVertex_center_iff m n k _).mpr
          (by dsimp only; omega)⟩ := rfl

/-- The length of `Papers.arxiv_2603_15543.petalToCenter m n hn k j` is `(n - 1) - j.1`. -/
@[simp] theorem length_petalToCenter (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) (j : Fin (n - 1)) :
    (petalToCenter m n hn k j).length = (n - 1) - j.1 := by
  rw [petalToCenter_def]
  change (petalSegmentWalk m n k j ⟨n - 2, _⟩ _).length + 1 = (n - 1) - j.1
  rw [length_petalSegmentWalk]; dsimp only; have := j.isLt; omega

/-- Vertex membership along `Papers.arxiv_2603_15543.petalToCenter m n hn k j`. -/
theorem mem_vertices_petalToCenter_iff (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) (j : Fin (n - 1))
    (v : Fin (m * (n - 1) + 1)) :
    v ∈ (petalToCenter m n hn k j).vertices ↔
      v = windmillCenter m n ∨
        ∃ j' : Fin (n - 1), j.1 ≤ j'.1 ∧ v = windmillPetalVertex m n k j' := by
  rw [petalToCenter_def, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
    List.mem_singleton, mem_vertices_petalSegmentWalk_iff, or_comm]
  exact or_congr_right ⟨fun ⟨j', hj1, _, hv⟩ ↦ ⟨j', hj1, hv⟩,
    fun ⟨j', hj1, hv⟩ ↦ ⟨j', hj1, by dsimp only; have := j'.isLt; omega, hv⟩⟩

/-- Concatenation of `s` petal cycles `Papers.arxiv_2603_15543.windmillCycle m n hn (r i)` in
sequence order `0, 1, ..., s - 1`, starting and ending at
`Papers.arxiv_2603_15543.windmillCenter m n`. -/
@[expose] def windmillCycleChain (m n : ℕ) (hn : 2 ≤ n) :
    ∀ {s : ℕ}, (Fin s → Fin m) →
      TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
        (windmillCenter m n) (windmillCenter m n)
  | 0, _ => TauCeti.ArrowWalk.nil (windmillCenter m n)
  | s + 1, r => (windmillCycleChain m n hn (fun i ↦ r i.castSucc)).comp
      (windmillCycle m n hn (r (Fin.last s)))

/-- Base case `s = 0` unfolding for `Papers.arxiv_2603_15543.windmillCycleChain`. -/
theorem windmillCycleChain_zero (m n : ℕ) (hn : 2 ≤ n) (r : Fin 0 → Fin m) :
    windmillCycleChain m n hn r = TauCeti.ArrowWalk.nil (windmillCenter m n) := rfl

/-- Inductive step `s + 1` unfolding for `Papers.arxiv_2603_15543.windmillCycleChain`. -/
theorem windmillCycleChain_succ (m n : ℕ) (hn : 2 ≤ n) {s : ℕ} (r : Fin (s + 1) → Fin m) :
    windmillCycleChain m n hn r = (windmillCycleChain m n hn (fun i ↦ r i.castSucc)).comp
      (windmillCycle m n hn (r (Fin.last s))) := rfl

/-- Single-cycle case `s = 1` for `Papers.arxiv_2603_15543.windmillCycleChain`. -/
theorem windmillCycleChain_one (m n : ℕ) (hn : 2 ≤ n) (r : Fin 1 → Fin m) :
    windmillCycleChain m n hn r = windmillCycle m n hn (r 0) := by
  rw [windmillCycleChain_succ, windmillCycleChain_zero]; simp only [Quiver.Path.nil_comp]; rfl

/-- Appending one petal cycle to `Papers.arxiv_2603_15543.windmillCycleChain` corresponds to
`Fin.snoc`. -/
theorem windmillCycleChain_snoc (m n : ℕ) (hn : 2 ≤ n) {s : ℕ} (r : Fin s → Fin m)
    (k : Fin m) :
    windmillCycleChain m n hn (Fin.snoc r k) =
      (windmillCycleChain m n hn r).comp (windmillCycle m n hn k) := by
  rw [windmillCycleChain_succ, Fin.snoc_last]; congr 2; funext i
  exact Fin.snoc_castSucc (α := fun _ ↦ Fin m) k r i

/-- The length of `Papers.arxiv_2603_15543.windmillCycleChain m n hn r` is `s * n`. -/
@[simp] theorem length_windmillCycleChain (m n : ℕ) (hn : 2 ≤ n) {s : ℕ}
    (r : Fin s → Fin m) :
    (windmillCycleChain m n hn r).length = s * n := by
  induction s with
  | zero => simp [windmillCycleChain_zero]
  | succ s ih => rw [windmillCycleChain_succ]
                 simp only [Quiver.Path.length_comp, ih, length_windmillCycle, Nat.succ_mul]

/-- Shortest direct walk from any vertex `u` to `Papers.arxiv_2603_15543.windmillCenter m n`:
the nil walk at `windmillCenter m n`, or `Papers.arxiv_2603_15543.petalToCenter m n hn k j` at a
petal vertex. -/
@[expose] def toCenterWalk (m n : ℕ) (hn : 2 ≤ n) (u : Fin (m * (n - 1) + 1)) :
    TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom u (windmillCenter m n) :=
  match hu : windmillVertexEquiv m n u with
  | none => (windmillVertexEquiv_apply_eq_none_iff.mp hu) ▸
      (TauCeti.ArrowWalk.nil (windmillCenter m n) :
        TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom _ _)
  | some (k, j) => (windmillVertexEquiv_apply_eq_some_iff.mp hu) ▸ petalToCenter m n hn k j

/-- Definitional unfolding of `Papers.arxiv_2603_15543.toCenterWalk`. -/
theorem toCenterWalk_def (m n : ℕ) (hn : 2 ≤ n) (u : Fin (m * (n - 1) + 1)) :
    toCenterWalk m n hn u = match hu : windmillVertexEquiv m n u with
      | none => (windmillVertexEquiv_apply_eq_none_iff.mp hu) ▸
          (TauCeti.ArrowWalk.nil (windmillCenter m n) :
            TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom _ _)
      | some (k, j) => (windmillVertexEquiv_apply_eq_some_iff.mp hu) ▸
          petalToCenter m n hn k j := rfl

/-- `Papers.arxiv_2603_15543.toCenterWalk` at `windmillCenter m n` is the nil walk. -/
@[simp] theorem toCenterWalk_center (m n : ℕ) (hn : 2 ≤ n) :
    toCenterWalk m n hn (windmillCenter m n) = TauCeti.ArrowWalk.nil (windmillCenter m n) := by
  rw [toCenterWalk_def]; split
  · rfl
  · rename_i k j hu; rw [windmillVertexEquiv_apply_center] at hu; cases hu

/-- `Papers.arxiv_2603_15543.toCenterWalk` at a petal vertex reduces to `petalToCenter`. -/
@[simp] theorem toCenterWalk_petalVertex (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) (j : Fin (n - 1)) :
    toCenterWalk m n hn (windmillPetalVertex m n k j) = petalToCenter m n hn k j := by
  rw [toCenterWalk_def]; split
  · rename_i hu; rw [windmillVertexEquiv_apply_petalVertex] at hu; cases hu
  · rename_i k' j' hu; rw [windmillVertexEquiv_apply_petalVertex] at hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hu); rfl

/-- The length of `Papers.arxiv_2603_15543.toCenterWalk` at `windmillCenter` is `0`. -/
theorem length_toCenterWalk_center (m n : ℕ) (hn : 2 ≤ n) :
    (toCenterWalk m n hn (windmillCenter m n)).length = 0 := by simp

/-- The length of `Papers.arxiv_2603_15543.toCenterWalk` at `windmillPetalVertex m n k j` is
`(n - 1) - j.1`. -/
theorem length_toCenterWalk_petalVertex (m n : ℕ) (hn : 2 ≤ n) (k : Fin m)
    (j : Fin (n - 1)) :
    (toCenterWalk m n hn (windmillPetalVertex m n k j)).length = (n - 1) - j.1 := by simp

/-- For every vertex `u`, `(toCenterWalk m n hn u).length ≤ n - 1`. -/
theorem length_toCenterWalk_le (m n : ℕ) (hn : 2 ≤ n) (u : Fin (m * (n - 1) + 1)) :
    (toCenterWalk m n hn u).length ≤ n - 1 := by
  rcases eq_windmillCenter_or_exists_windmillPetalVertex m n u with rfl | ⟨k, j, rfl⟩ <;> simp

/-- Shortest direct walk from `Papers.arxiv_2603_15543.windmillCenter m n` to any vertex `v`:
the nil walk at `windmillCenter m n`, or
`Papers.arxiv_2603_15543.windmillCyclePrefix m n hn k j.1 j.isLt` at a petal vertex. -/
@[expose] def fromCenterWalk (m n : ℕ) (hn : 2 ≤ n) (v : Fin (m * (n - 1) + 1)) :
    TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom (windmillCenter m n) v :=
  match hv : windmillVertexEquiv m n v with
  | none => (windmillVertexEquiv_apply_eq_none_iff.mp hv) ▸
      (TauCeti.ArrowWalk.nil (windmillCenter m n) :
        TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom _ _)
  | some (k, j) => (windmillVertexEquiv_apply_eq_some_iff.mp hv) ▸
      windmillCyclePrefix m n hn k j.1 j.isLt

/-- Definitional unfolding of `Papers.arxiv_2603_15543.fromCenterWalk`. -/
theorem fromCenterWalk_def (m n : ℕ) (hn : 2 ≤ n) (v : Fin (m * (n - 1) + 1)) :
    fromCenterWalk m n hn v = match hv : windmillVertexEquiv m n v with
      | none => (windmillVertexEquiv_apply_eq_none_iff.mp hv) ▸
          (TauCeti.ArrowWalk.nil (windmillCenter m n) :
            TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom _ _)
      | some (k, j) => (windmillVertexEquiv_apply_eq_some_iff.mp hv) ▸
          windmillCyclePrefix m n hn k j.1 j.isLt := rfl

/-- `Papers.arxiv_2603_15543.fromCenterWalk` at `windmillCenter m n` is the nil walk. -/
@[simp] theorem fromCenterWalk_center (m n : ℕ) (hn : 2 ≤ n) :
    fromCenterWalk m n hn (windmillCenter m n) = TauCeti.ArrowWalk.nil (windmillCenter m n) := by
  rw [fromCenterWalk_def]; split
  · rfl
  · rename_i k j hv; rw [windmillVertexEquiv_apply_center] at hv; cases hv

/-- `Papers.arxiv_2603_15543.fromCenterWalk` at a petal vertex reduces to
`windmillCyclePrefix`. -/
@[simp] theorem fromCenterWalk_petalVertex (m n : ℕ) (hn : 2 ≤ n) (k : Fin m)
    (j : Fin (n - 1)) :
    fromCenterWalk m n hn (windmillPetalVertex m n k j) =
      windmillCyclePrefix m n hn k j.1 j.isLt := by
  rw [fromCenterWalk_def]; split
  · rename_i hv; rw [windmillVertexEquiv_apply_petalVertex] at hv; cases hv
  · rename_i k' j' hv; rw [windmillVertexEquiv_apply_petalVertex] at hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv); rfl

/-- The length of `Papers.arxiv_2603_15543.fromCenterWalk` at `windmillCenter` is `0`. -/
theorem length_fromCenterWalk_center (m n : ℕ) (hn : 2 ≤ n) :
    (fromCenterWalk m n hn (windmillCenter m n)).length = 0 := by simp

/-- The length of `Papers.arxiv_2603_15543.fromCenterWalk` at `windmillPetalVertex m n k j` is
`j.1 + 1`. -/
theorem length_fromCenterWalk_petalVertex (m n : ℕ) (hn : 2 ≤ n) (k : Fin m)
    (j : Fin (n - 1)) :
    (fromCenterWalk m n hn (windmillPetalVertex m n k j)).length = j.1 + 1 := by simp

/-- For every vertex `v`, `(fromCenterWalk m n hn v).length ≤ n - 1`. -/
theorem length_fromCenterWalk_le (m n : ℕ) (hn : 2 ≤ n) (v : Fin (m * (n - 1) + 1)) :
    (fromCenterWalk m n hn v).length ≤ n - 1 := by
  rcases eq_windmillCenter_or_exists_windmillPetalVertex m n v with rfl | ⟨k, j, rfl⟩
  · simp
  · simp only [fromCenterWalk_petalVertex, length_windmillCyclePrefix]; have := j.isLt; omega

/-- Canonical center-split walk from `u` to `v` traversing the cycle sequence `r : Fin s → Fin m`
between `Papers.arxiv_2603_15543.toCenterWalk m n hn u` and
`Papers.arxiv_2603_15543.fromCenterWalk m n hn v`. -/
@[expose] def centerSplitWalk (m n : ℕ) (hn : 2 ≤ n) (u v : Fin (m * (n - 1) + 1))
    {s : ℕ} (r : Fin s → Fin m) :
    TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom u v :=
  ((toCenterWalk m n hn u).comp (windmillCycleChain m n hn r)).comp (fromCenterWalk m n hn v)

/-- Definitional unfolding of `Papers.arxiv_2603_15543.centerSplitWalk`. -/
theorem centerSplitWalk_def (m n : ℕ) (hn : 2 ≤ n) (u v : Fin (m * (n - 1) + 1))
    {s : ℕ} (r : Fin s → Fin m) :
    centerSplitWalk m n hn u v r =
      ((toCenterWalk m n hn u).comp (windmillCycleChain m n hn r)).comp
        (fromCenterWalk m n hn v) := rfl

/-- Length of `Papers.arxiv_2603_15543.centerSplitWalk m n hn u v r`. -/
@[simp] theorem length_centerSplitWalk (m n : ℕ) (hn : 2 ≤ n) (u v : Fin (m * (n - 1) + 1))
    {s : ℕ} (r : Fin s → Fin m) :
    (centerSplitWalk m n hn u v r).length =
      (toCenterWalk m n hn u).length + s * n + (fromCenterWalk m n hn v).length := by
  rw [centerSplitWalk_def]
  simp only [Quiver.Path.length_comp, length_windmillCycleChain]

/-- Every `Papers.arxiv_2603_15543.centerSplitWalk` passes through
`Papers.arxiv_2603_15543.windmillCenter m n`. -/
theorem windmillCenter_mem_vertices_centerSplitWalk (m n : ℕ) (hn : 2 ≤ n)
    (u v : Fin (m * (n - 1) + 1)) {s : ℕ} (r : Fin s → Fin m) :
    windmillCenter m n ∈ (centerSplitWalk m n hn u v r).vertices := by
  rw [centerSplitWalk_def, TauCeti.ArrowWalk.vertices_comp, List.mem_append]
  exact Or.inr (@Quiver.Path.start_mem_vertices _ ⟨(orientedDutchWindmill m n).AdjHom⟩ _ _
    (fromCenterWalk m n hn v))

/-- Explicit vertex sequence of `Papers.arxiv_2603_15543.centerSplitWalk` from `windmillCenter`
to `petalEnd`. -/
theorem vertices_centerSplitWalk_center_petalEnd (m n : ℕ) (hn : 2 ≤ n) (k : Fin m)
    {s : ℕ} (r : Fin s → Fin m) :
    (centerSplitWalk m n hn (windmillCenter m n) (petalEnd m n hn k) r).vertices =
      ((windmillCycleChain m n hn r).comp
        (windmillCyclePrefix m n hn k (n - 2)
          (Nat.sub_lt_self Nat.zero_lt_one (Nat.sub_pos_of_lt hn)))).vertices := by
  rw [centerSplitWalk_def, toCenterWalk_center, petalEnd_def, fromCenterWalk_petalVertex]
  simp only [Quiver.Path.nil_comp]

/-- Explicit vertex sequence of `Papers.arxiv_2603_15543.centerSplitWalk` from `petalStart`
to `windmillCenter`. -/
theorem vertices_centerSplitWalk_petalStart_center (m n : ℕ) (hn : 2 ≤ n) (k : Fin m)
    {s : ℕ} (r : Fin s → Fin m) :
    (centerSplitWalk m n hn (petalStart m n hn k) (windmillCenter m n) r).vertices =
      ((petalToCenter m n hn k ⟨0, Nat.sub_pos_of_lt hn⟩).comp
        (windmillCycleChain m n hn r)).vertices := by
  rw [centerSplitWalk_def, petalStart_def, toCenterWalk_petalVertex, fromCenterWalk_center]
  simp only [Quiver.Path.comp_nil]

/-- Explicit vertex sequence of `Papers.arxiv_2603_15543.centerSplitWalk` between two petal
vertices. -/
theorem vertices_centerSplitWalk_petalVertex_petalVertex (m n : ℕ) (hn : 2 ≤ n) (k₁ k₂ : Fin m)
    (j₁ j₂ : Fin (n - 1)) {s : ℕ} (r : Fin s → Fin m) :
    (centerSplitWalk m n hn (windmillPetalVertex m n k₁ j₁)
        (windmillPetalVertex m n k₂ j₂) r).vertices =
      (((petalToCenter m n hn k₁ j₁).comp (windmillCycleChain m n hn r)).comp
        (windmillCyclePrefix m n hn k₂ j₂.1 j₂.isLt)).vertices := by
  rw [centerSplitWalk_def, toCenterWalk_petalVertex, fromCenterWalk_petalVertex]

end WalkFragments

end Papers.arxiv_2603_15543
