module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Blanco, Robert Dougherty-Bliss,
   Natalya Ter-Saakov, Doron Zeilberger, "In How Many Ways can a Rectangle be Rectangled?",
   arXiv:2606.05439, https://arxiv.org/abs/2606.05439. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Data.Fintype.BigOperators

/-!
# Cross-Section Grammar, Finite Automaton Alphabet, and Matrix Power Series Resolvent

This module formalizes, under standard Lean axioms, the deductive regular-grammar and finite
automaton framework for rectangular tilings of an `m × n` grid from Blanco, Dougherty-Bliss,
Ter-Saakov, and Zeilberger, *In How Many Ways can a Rectangle be Rectangled?* (`arXiv:2606.05439`).

Each column slice `[0, m] × [j - 1, j)` of a tiling determines a subset of the cross-section edge
set `S(m)` consisting of `m` vertical unit segments `{[i, 0], [i + 1, 0]}` (`0 ≤ i < m`) and
`m + 1` horizontal unit segments `{[y, 0], [y, 1]}` (`0 ≤ y ≤ m`). Decomposing each letter as
`L = [V, H]`, we formalize starting letters, maximal contiguous vertical wall runs, the deductive
follower relation, the Figure 1 worked example for `m = 3`, one-step stabilization of the reachable
alphabet of size `2 · 3 ^ (m - 1)`, legal `n`-letter grammar words, and the formal power series
resolvent identity `(1 - X • A)⁻¹ = ∑_{k ≥ 0} A ^ k X ^ k` for square matrices over any commutative
ring.

## Main declarations

* `Papers.arxiv_2606_05439.crossSectionEdges`: the `2m + 1` grid edges of `S(m)`.
* `Papers.arxiv_2606_05439.Letter`: cross-section letters `L = [V, H]`, equipped with
  `Letter.toEdgeSet` and `letterEquivCrossSectionPowerset`.
* `Papers.arxiv_2606_05439.startingLetters`: the `2 ^ (m - 1)` valid leftmost column letters.
* `Papers.arxiv_2606_05439.IsMaximalVertRun`, `Papers.arxiv_2606_05439.InVertWall`,
  `Papers.arxiv_2606_05439.IsLegalFollower`, `Papers.arxiv_2606_05439.followers`: the deductive
  transition rule and local vertex characterization `isLegalFollower_iff_local`.
* `Papers.arxiv_2606_05439.fig1StartLetter`, `Papers.arxiv_2606_05439.fig1Followers`,
  `Papers.arxiv_2606_05439.followers_fig1StartLetter`: worked `m = 3` transition example.
* `Papers.arxiv_2606_05439.alefBet`, `Papers.arxiv_2606_05439.mem_alefBet_iff`,
  `Papers.arxiv_2606_05439.biUnion_followers_alefBet_eq`,
  `Papers.arxiv_2606_05439.card_alefBet`: one-step stabilization and size `2 · 3 ^ (m - 1)`.
* `Papers.arxiv_2606_05439.IsGrammarWord`, `Papers.arxiv_2606_05439.grammarWords`: legal
  `n`-letter words in the cross-section automaton.
* `Papers.arxiv_2606_05439.matrixGeomSeries`,
  `Papers.arxiv_2606_05439.inv_one_sub_X_smul_map_C`,
  `Papers.arxiv_2606_05439.coeff_inv_one_sub_X_smul_map_C`: matrix power series resolvent.

## Source correspondence

* Cross-section edge set `S(m)` and `2 ^ (2m + 1)` subsets (`recto3.tex`, lines 280–286):
  `crossSectionEdges`, `card_crossSectionEdges`, `card_powerset_crossSectionEdges`, `Letter`,
  `letterEquivCrossSectionPowerset`.
* Walk generating function via `(I - x A)⁻¹` (`recto3.tex`, lines 215, 316–320, 545–550):
  `matrixGeomSeries`, `isUnit_one_sub_X_smul_map_C`, `inv_one_sub_X_smul_map_C`,
  `coeff_inv_one_sub_X_smul_map_C`.
* Deductive starting letters and count `2 ^ (m - 1)` (`recto3.tex`, lines 340–355):
  `startingLetters`, `card_startingLetters`.
* Deductive `Followers(L)` rule and dependence only on `H` (`recto3.tex`, lines 356–368):
  `IsMaximalVertRun`, `InVertWall`, `IsLegalFollower`, `followers`, `followers_eq_of_horiz_eq`,
  `isLegalFollower_iff_local`.
* Worked `m = 3` grammar example (`recto3.tex`, , lines 371–503):
  `fig1StartLetter`, `fig1Followers`, `fig1StartLetter_mem_startingLetters`,
  `followers_fig1StartLetter`, `card_followers_fig1StartLetter`.
* Deductive alphabet `AlefBet(m)` and immediate one-step stabilization (`recto3.tex`,
  lines 505–508): `alefBet`, `alefBet_eq_biUnion_startingLetters`, `followers_subset_alefBet`,
  `biUnion_followers_alefBet_eq`, `card_alefBet`, `grammarWords`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2606_05439

/-! ### Cross-Section Edge Set `S(m)` and Letters -/

/-- The cross-section edge set `S(m)` of the strip `[0, m] × [0, 1)`, consisting of the `m`
vertical unit segments `{(i, 0), (i + 1, 0)}` (`0 ≤ i < m`) and the `m + 1` horizontal unit
segments `{(i, 0), (i, 1)}` (`0 ≤ i ≤ m`). -/
def crossSectionEdges (m : ℕ) : Finset (Sym2 (ℤ × ℤ)) :=
  (Finset.Ico 0 (m : ℤ)).image (fun i ↦ s((i, 0), (i + 1, 0))) ∪
    (Finset.Icc 0 (m : ℤ)).image (fun i ↦ s((i, 0), (i, 1)))

/-- Unfolding lemma for `crossSectionEdges`. -/
theorem crossSectionEdges_def (m : ℕ) :
    crossSectionEdges m =
      (Finset.Ico 0 (m : ℤ)).image (fun i ↦ s((i, 0), (i + 1, 0))) ∪
        (Finset.Icc 0 (m : ℤ)).image (fun i ↦ s((i, 0), (i, 1))) := rfl

private lemma vertEdge_injective :
    Function.Injective (fun i : ℤ ↦ (s((i, (0 : ℤ)), (i + 1, (0 : ℤ))) : Sym2 (ℤ × ℤ))) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact congrArg Prod.fst h1
  · have := congrArg Prod.fst h1; have := congrArg Prod.fst h2; omega

private lemma horizEdge_injective :
    Function.Injective (fun i : ℤ ↦ (s((i, (0 : ℤ)), (i, (1 : ℤ))) : Sym2 (ℤ × ℤ))) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact congrArg Prod.fst h1
  · simp at h1

private lemma vertEdge_ne_horizEdge (i j : ℤ) :
    (s((i, (0 : ℤ)), (i + 1, (0 : ℤ))) : Sym2 (ℤ × ℤ)) ≠ s((j, (0 : ℤ)), (j, (1 : ℤ))) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp at *

/-- The cross-section edge set `S(m)` has cardinality `2m + 1`. -/
@[simp]
theorem card_crossSectionEdges (m : ℕ) : #(crossSectionEdges m) = 2 * m + 1 := by
  rw [crossSectionEdges_def, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ vertEdge_injective,
      Finset.card_image_of_injective _ horizEdge_injective, Int.card_Ico, Int.card_Icc]
    omega
  · rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨j, _, hj⟩
    exact vertEdge_ne_horizEdge i j hj.symm

/-- The power set of `S(m)` has cardinality `2 ^ (2m + 1)`. -/
theorem card_powerset_crossSectionEdges (m : ℕ) :
    #(crossSectionEdges m).powerset = 2 ^ (2 * m + 1) := by
  rw [Finset.card_powerset, card_crossSectionEdges]

/-- A letter `L = [V, H]` in the cross-section alphabet for grid height `m`, consisting of a
subset `vert` of the `m` vertical segments and a subset `horiz` of the `m + 1` horizontal
segments. -/
@[ext]
structure Letter (m : ℕ) where
  /-- Subset of vertical segments `{[i, 0], [i + 1, 0]}` for `0 ≤ i < m`. -/
  vert : Finset (Fin m)
  /-- Subset of horizontal segments `{[y, 0], [y, 1]}` for `0 ≤ y ≤ m`. -/
  horiz : Finset (Fin (m + 1))
  deriving DecidableEq

/-- Canonical equivalence between `Letter m` and pairs of vertical and horizontal edge subsets. -/
def letterEquivProd (m : ℕ) : Letter m ≃ Finset (Fin m) × Finset (Fin (m + 1)) where
  toFun L := (L.vert, L.horiz)
  invFun p := ⟨p.1, p.2⟩
  left_inv L := by cases L; rfl
  right_inv p := by cases p; rfl

/-- Finite type structure on `Letter m`. -/
instance instFintypeLetter (m : ℕ) : Fintype (Letter m) :=
  Fintype.ofEquiv (Finset (Fin m) × Finset (Fin (m + 1))) (letterEquivProd m).symm

/-- There are `2 ^ (2m + 1)` unrestricted cross-section letters of height `m`. -/
@[simp]
theorem card_letter (m : ℕ) : Fintype.card (Letter m) = 2 ^ (2 * m + 1) := by
  rw [Fintype.card_congr (letterEquivProd m), Fintype.card_prod, Fintype.card_finset,
    Fintype.card_finset, Fintype.card_fin, Fintype.card_fin, ← pow_add]
  ring_nf

/-- Maps a cross-section letter `L = [V, H]` to its corresponding subset of edges in `S(m)`. -/
def Letter.toEdgeSet {m : ℕ} (L : Letter m) : Finset (Sym2 (ℤ × ℤ)) :=
  L.vert.image (fun i : Fin m ↦ s((((i : ℕ) : ℤ), (0 : ℤ)), (((i : ℕ) : ℤ) + 1, (0 : ℤ)))) ∪
    L.horiz.image (fun y : Fin (m + 1) ↦ s((((y : ℕ) : ℤ), (0 : ℤ)), (((y : ℕ) : ℤ), (1 : ℤ))))

/-- Unfolding lemma for `Letter.toEdgeSet`. -/
theorem Letter.toEdgeSet_def {m : ℕ} (L : Letter m) :
    L.toEdgeSet =
      L.vert.image (fun i : Fin m ↦ s((((i : ℕ) : ℤ), (0 : ℤ)), (((i : ℕ) : ℤ) + 1, (0 : ℤ)))) ∪
        L.horiz.image
          (fun y : Fin (m + 1) ↦ s((((y : ℕ) : ℤ), (0 : ℤ)), (((y : ℕ) : ℤ), (1 : ℤ)))) := rfl

private lemma finVertEdge_injective (m : ℕ) :
    Function.Injective
      (fun i : Fin m ↦ (s((((i : ℕ) : ℤ), (0 : ℤ)), (((i : ℕ) : ℤ) + 1, (0 : ℤ))) :
        Sym2 (ℤ × ℤ))) :=
  fun _ _ h ↦ Fin.ext (Int.ofNat.inj (vertEdge_injective h))

private lemma finHorizEdge_injective (m : ℕ) :
    Function.Injective
      (fun y : Fin (m + 1) ↦ (s((((y : ℕ) : ℤ), (0 : ℤ)), (((y : ℕ) : ℤ), (1 : ℤ))) :
        Sym2 (ℤ × ℤ))) :=
  fun _ _ h ↦ Fin.ext (Int.ofNat.inj (horizEdge_injective h))

@[simp]
theorem Letter.mem_toEdgeSet_vert_iff {m : ℕ} (L : Letter m) (i : Fin m) :
    s((((i : ℕ) : ℤ), (0 : ℤ)), (((i : ℕ) : ℤ) + 1, (0 : ℤ))) ∈ L.toEdgeSet ↔ i ∈ L.vert := by
  rw [Letter.toEdgeSet_def, Finset.mem_union]
  refine ⟨?_, fun hi ↦ Or.inl (Finset.mem_image_of_mem _ hi)⟩
  rintro (h | h)
  · rcases Finset.mem_image.mp h with ⟨j, hj, hjeq⟩
    exact finVertEdge_injective m hjeq ▸ hj
  · rcases Finset.mem_image.mp h with ⟨y, _, hyeq⟩
    exact absurd hyeq.symm (vertEdge_ne_horizEdge _ _)

@[simp]
theorem Letter.mem_toEdgeSet_horiz_iff {m : ℕ} (L : Letter m) (y : Fin (m + 1)) :
    s((((y : ℕ) : ℤ), (0 : ℤ)), (((y : ℕ) : ℤ), (1 : ℤ))) ∈ L.toEdgeSet ↔ y ∈ L.horiz := by
  rw [Letter.toEdgeSet_def, Finset.mem_union]
  refine ⟨?_, fun hy ↦ Or.inr (Finset.mem_image_of_mem _ hy)⟩
  rintro (h | h)
  · rcases Finset.mem_image.mp h with ⟨i, _, hieq⟩
    exact absurd hieq (vertEdge_ne_horizEdge _ _)
  · rcases Finset.mem_image.mp h with ⟨z, hz, hzeq⟩
    exact finHorizEdge_injective m hzeq ▸ hz

/-- The number of grid edges in `L.toEdgeSet` equals `#L.vert + #L.horiz`. -/
@[simp]
theorem Letter.card_toEdgeSet {m : ℕ} (L : Letter m) :
    #L.toEdgeSet = #L.vert + #L.horiz := by
  rw [Letter.toEdgeSet_def, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (finVertEdge_injective m),
      Finset.card_image_of_injective _ (finHorizEdge_injective m)]
  · rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨y, _, hy⟩
    exact vertEdge_ne_horizEdge _ _ hy.symm

/-- Every letter's edge set is contained in `crossSectionEdges m`. -/
theorem Letter.toEdgeSet_subset_crossSectionEdges {m : ℕ} (L : Letter m) :
    L.toEdgeSet ⊆ crossSectionEdges m := by
  intro e he
  rw [Letter.toEdgeSet_def, Finset.mem_union] at he
  rw [crossSectionEdges_def, Finset.mem_union]
  rcases he with he | he
  · rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact Or.inl (Finset.mem_image.mpr
      ⟨(i : ℕ), Finset.mem_Ico.mpr ⟨Int.natCast_nonneg i, Int.ofNat_lt.mpr i.isLt⟩, rfl⟩)
  · rcases Finset.mem_image.mp he with ⟨y, _, rfl⟩
    exact Or.inr (Finset.mem_image.mpr ⟨(y : ℕ),
      Finset.mem_Icc.mpr ⟨Int.natCast_nonneg y, Int.ofNat_le.mpr (Nat.le_of_lt_succ y.isLt)⟩, rfl⟩)

/-- `Letter.toEdgeSet` is injective. -/
theorem Letter.toEdgeSet_injective (m : ℕ) :
    Function.Injective (Letter.toEdgeSet (m := m)) := by
  intro L₁ L₂ h; ext i
  · rw [← L₁.mem_toEdgeSet_vert_iff, h, L₂.mem_toEdgeSet_vert_iff]
  · rw [← L₁.mem_toEdgeSet_horiz_iff, h, L₂.mem_toEdgeSet_horiz_iff]

/-- Equivalence between `Letter m` and the power set `(crossSectionEdges m).powerset`. -/
def letterEquivCrossSectionPowerset (m : ℕ) :
    Letter m ≃ (crossSectionEdges m).powerset where
  toFun L := ⟨L.toEdgeSet, Finset.mem_powerset.mpr L.toEdgeSet_subset_crossSectionEdges⟩
  invFun S :=
    ⟨Finset.univ.filter fun i : Fin m ↦
        s((((i : ℕ) : ℤ), (0 : ℤ)), (((i : ℕ) : ℤ) + 1, (0 : ℤ))) ∈ S.1,
      Finset.univ.filter fun y : Fin (m + 1) ↦
        s((((y : ℕ) : ℤ), (0 : ℤ)), (((y : ℕ) : ℤ), (1 : ℤ))) ∈ S.1⟩
  left_inv L := by ext <;> simp
  right_inv := by
    rintro ⟨S, hS⟩; ext e
    simp only [Letter.toEdgeSet_def, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨by rintro (⟨i, hi, rfl⟩ | ⟨y, hy, rfl⟩) <;> assumption, fun heS ↦ ?_⟩
    have heCross := Finset.mem_powerset.mp hS heS
    rcases Finset.mem_union.mp (crossSectionEdges_def m ▸ heCross) with heCross | heCross
    · rcases Finset.mem_image.mp heCross with ⟨i, hi, rfl⟩
      rw [Finset.mem_Ico] at hi
      have hi_cast : (((⟨i.toNat, by omega⟩ : Fin m) : ℕ) : ℤ) = i := Int.toNat_of_nonneg hi.1
      exact Or.inl ⟨⟨i.toNat, by omega⟩, by rw [hi_cast]; exact heS, by rw [hi_cast]⟩
    · rcases Finset.mem_image.mp heCross with ⟨y, hy, rfl⟩
      rw [Finset.mem_Icc] at hy
      have hy_cast : (((⟨y.toNat, by omega⟩ : Fin (m + 1)) : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy.1
      exact Or.inr ⟨⟨y.toNat, by omega⟩, by rw [hy_cast]; exact heS, by rw [hy_cast]⟩

@[simp]
theorem letterEquivCrossSectionPowerset_apply_coe {m : ℕ} (L : Letter m) :
    ((letterEquivCrossSectionPowerset m L : (crossSectionEdges m).powerset) :
      Finset (Sym2 (ℤ × ℤ))) = L.toEdgeSet := rfl

/-! ### Starting Letters and Deductive `Followers` Rule -/

/-- The finite set of starting letters for grid height `m`: all `m` leftmost vertical boundary
edges must be present, together with the top and bottom horizontal boundary edges `0` and
`Fin.last m` and any subset of interior horizontal edges. -/
def startingLetters (m : ℕ) : Finset (Letter m) :=
  Finset.univ.filter fun L : Letter m ↦
    L.vert = Finset.univ ∧ (0 : Fin (m + 1)) ∈ L.horiz ∧ Fin.last m ∈ L.horiz

@[simp, grind =]
theorem mem_startingLetters_iff {m : ℕ} {L : Letter m} :
    L ∈ startingLetters m ↔
      L.vert = Finset.univ ∧ (0 : Fin (m + 1)) ∈ L.horiz ∧ Fin.last m ∈ L.horiz := by
  simp [startingLetters]

/-- For `1 ≤ m`, there are `2 ^ (m - 1)` starting letters of height `m`. -/
theorem card_startingLetters {m : ℕ} (hm : 1 ≤ m) :
    #(startingLetters m) = 2 ^ (m - 1) := by
  let border : Finset (Fin (m + 1)) := {0, Fin.last m}
  let interior : Finset (Fin (m + 1)) := Finset.univ \ border
  have hne : (0 : Fin (m + 1)) ≠ Fin.last m := by
    intro h; have hval := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at hval; omega
  have hcard_interior : #interior = m - 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hne]
    omega
  have hbij : #(startingLetters m) = #interior.powerset := by
    refine Finset.card_bij (fun L _ ↦ L.horiz \ border) ?_ ?_ ?_
    · exact fun L _ ↦ Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl)
    · intro L₁ hL₁ L₂ hL₂ heq
      rw [mem_startingLetters_iff] at hL₁ hL₂
      ext x
      · rw [hL₁.1, hL₂.1]
      · have hs₁ : border ⊆ L₁.horiz :=
          Finset.insert_subset_iff.mpr ⟨hL₁.2.1, Finset.singleton_subset_iff.mpr hL₁.2.2⟩
        have hs₂ : border ⊆ L₂.horiz :=
          Finset.insert_subset_iff.mpr ⟨hL₂.2.1, Finset.singleton_subset_iff.mpr hL₂.2.2⟩
        rw [← Finset.sdiff_union_of_subset hs₁, ← Finset.sdiff_union_of_subset hs₂, heq]
    · intro S hS
      refine ⟨⟨Finset.univ, S ∪ border⟩, mem_startingLetters_iff.mpr ⟨rfl,
        Finset.mem_union_right _ (Finset.mem_insert_self _ _),
        Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩,
        Finset.union_sdiff_cancel_right
          (Disjoint.mono_left (Finset.mem_powerset.mp hS) Finset.sdiff_disjoint)⟩
  rw [hbij, Finset.card_powerset, hcard_interior]

/-- `IsMaximalVertRun V a b` states that `[a, b]` (`0 ≤ a < b ≤ m`) is a maximal contiguous run
of vertical edges in `V`: every edge between `a` and `b` lies in `V`, while no edge of `V` lies
immediately above `a` or immediately below `b`. -/
def IsMaximalVertRun {m : ℕ} (V : Finset (Fin m)) (a b : Fin (m + 1)) : Prop :=
  a < b ∧
    (∀ i : Fin m, a.val ≤ i.val ∧ i.val < b.val → i ∈ V) ∧
    (∀ h : 0 < a.val, (⟨a.val - 1, by omega⟩ : Fin m) ∉ V) ∧
    (∀ h : b.val < m, (⟨b.val, h⟩ : Fin m) ∉ V)

/-- Unfolding lemma for `IsMaximalVertRun`. -/
theorem isMaximalVertRun_def {m : ℕ} (V : Finset (Fin m)) (a b : Fin (m + 1)) :
    IsMaximalVertRun V a b ↔
      a < b ∧
        (∀ i : Fin m, a.val ≤ i.val ∧ i.val < b.val → i ∈ V) ∧
        (∀ h : 0 < a.val, (⟨a.val - 1, by omega⟩ : Fin m) ∉ V) ∧
        (∀ h : b.val < m, (⟨b.val, h⟩ : Fin m) ∉ V) := Iff.rfl

/-- Decidability of `IsMaximalVertRun`. -/
instance instDecidableIsMaximalVertRun {m : ℕ} (V : Finset (Fin m)) (a b : Fin (m + 1)) :
    Decidable (IsMaximalVertRun V a b) :=
  decidable_of_iff
    (a < b ∧ (∀ i : Fin m, a.val ≤ i.val ∧ i.val < b.val → i ∈ V) ∧
      (∀ i : Fin m, i.val + 1 = a.val → i ∉ V) ∧ (∀ i : Fin m, i.val = b.val → i ∉ V))
    (by
      rw [isMaximalVertRun_def]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
      · refine ⟨fun h ha ↦ h ⟨a.val - 1, by omega⟩ (by simp; omega), fun h i hi ↦ ?_⟩
        have ha : 0 < a.val := by omega
        have hi' : i = ⟨a.val - 1, by omega⟩ := by ext; simp; omega
        exact hi' ▸ h ha
      · refine ⟨fun h hb ↦ h ⟨b.val, hb⟩ rfl, fun h i hi ↦ ?_⟩
        have hb : b.val < m := hi ▸ i.isLt
        have hi' : i = ⟨b.val, hb⟩ := by ext; exact hi
        exact hi' ▸ h hb)

/-- Every vertical edge `i₀ ∈ V` belongs to a maximal contiguous vertical run of `V`. -/
theorem exists_maximalVertRun_of_mem {m : ℕ} {V : Finset (Fin m)} {i₀ : Fin m} (hi₀ : i₀ ∈ V) :
    ∃ a b : Fin (m + 1), IsMaximalVertRun V a b ∧ a.val ≤ i₀.val ∧ i₀.val + 1 ≤ b.val := by
  let A := Finset.univ.filter fun a : Fin (m + 1) ↦
    a.val ≤ i₀.val ∧ ∀ j : Fin m, a.val ≤ j.val ∧ j.val ≤ i₀.val → j ∈ V
  let B := Finset.univ.filter fun b : Fin (m + 1) ↦
    i₀.val + 1 ≤ b.val ∧ ∀ j : Fin m, i₀.val ≤ j.val ∧ j.val < b.val → j ∈ V
  have hA : A.Nonempty := ⟨⟨i₀.val, by omega⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_rfl, fun j hj ↦ by
      have hj' : j = i₀ := by ext; dsimp at hj; omega
      exact hj' ▸ hi₀⟩⟩
  have hB : B.Nonempty := ⟨⟨i₀.val + 1, by omega⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_rfl, fun j hj ↦ by
      have hj' : j = i₀ := by ext; dsimp at hj; omega
      exact hj' ▸ hi₀⟩⟩
  let a := A.min' hA
  let b := B.max' hB
  rcases (Finset.mem_filter.mp (Finset.min'_mem A hA)).2 with ⟨ha_le, ha_run⟩
  rcases (Finset.mem_filter.mp (Finset.max'_mem B hB)).2 with ⟨hb_ge, hb_run⟩
  refine ⟨a, b, ⟨Fin.lt_def.mpr (by omega), fun j hj ↦ ?_, fun ha_pos hprev ↦ ?_,
    fun hb_lt hnext ↦ ?_⟩, ha_le, hb_ge⟩
  · exact if hji : j.val ≤ i₀.val then ha_run j ⟨hj.1, hji⟩ else hb_run j ⟨by omega, hj.2⟩
  · let a' : Fin (m + 1) := ⟨a.val - 1, by omega⟩
    have ha'_mem : a' ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by dsimp [a']; omega, fun j hj ↦ by
        dsimp [a'] at hj
        by_cases hja : j.val = a.val - 1
        · have hj' : j = ⟨a.val - 1, by omega⟩ := Fin.ext hja
          exact hj' ▸ hprev
        · exact ha_run j ⟨by omega, hj.2⟩⟩
    have hmin := Fin.le_def.mp (Finset.min'_le A a' ha'_mem)
    dsimp [a'] at hmin; omega
  · let b' : Fin (m + 1) := ⟨b.val + 1, by omega⟩
    have hb'_mem : b' ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by dsimp [b']; omega, fun j hj ↦ by
        dsimp [b'] at hj
        by_cases hjb : j.val = b.val
        · have hj' : j = ⟨b.val, hb_lt⟩ := Fin.ext hjb
          exact hj' ▸ hnext
        · exact hb_run j ⟨hj.1, by omega⟩⟩
    have hmax := Fin.le_def.mp (Finset.le_max' B b' hb'_mem)
    dsimp [b'] at hmax; omega

/-- Two maximal vertical runs of `V` that share a vertex are equal. -/
theorem IsMaximalVertRun.eq_of_mem_both {m : ℕ} {V : Finset (Fin m)} {a₁ b₁ a₂ b₂ y : Fin (m + 1)}
    (h₁ : IsMaximalVertRun V a₁ b₁) (h₂ : IsMaximalVertRun V a₂ b₂)
    (hy₁ : a₁ ≤ y ∧ y ≤ b₁) (hy₂ : a₂ ≤ y ∧ y ≤ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  rcases h₁ with ⟨_, hrun₁, habove₁, hbelow₁⟩
  rcases h₂ with ⟨_, hrun₂, habove₂, hbelow₂⟩
  rw [Fin.le_def, Fin.le_def] at hy₁ hy₂
  constructor <;> ext <;> by_contra hne <;> rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact habove₂ (by omega) (hrun₁ ⟨a₂.val - 1, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩)
  · exact habove₁ (by omega) (hrun₂ ⟨a₁.val - 1, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩)
  · exact hbelow₁ (by omega) (hrun₂ ⟨b₁.val, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩)
  · exact hbelow₂ (by omega) (hrun₁ ⟨b₂.val, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩)

/-- For `1 ≤ m`, the full vertical edge set `Finset.univ` has `[0, Fin.last m]` as its unique
maximal vertical run. -/
theorem isMaximalVertRun_univ_iff {m : ℕ} (hm : 1 ≤ m) {a b : Fin (m + 1)} :
    IsMaximalVertRun (Finset.univ : Finset (Fin m)) a b ↔ a = 0 ∧ b = Fin.last m := by
  constructor
  · rintro ⟨_, _, habove, hbelow⟩
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩
    · by_contra ha; exact habove (Nat.pos_of_ne_zero ha) (Finset.mem_univ _)
    · by_contra hb
      have hblt : b.val < m := by simp only [Fin.val_last] at hb; omega
      exact hbelow hblt (Finset.mem_univ _)
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, fun _ _ ↦ Finset.mem_univ _, fun h ↦ by simp at h, fun h ↦ by simp at h⟩
    rw [Fin.lt_def]; simp only [Fin.val_zero, Fin.val_last]; omega

/-- `InVertWall V y` holds when grid vertex `y` lies in some maximal contiguous vertical run of
`V` (so `y` belongs to a vertical wall section rather than a gap between wall sections). -/
def InVertWall {m : ℕ} (V : Finset (Fin m)) (y : Fin (m + 1)) : Prop :=
  ∃ a b : Fin (m + 1), IsMaximalVertRun V a b ∧ a ≤ y ∧ y ≤ b

/-- Unfolding lemma for `InVertWall`. -/
theorem inVertWall_def {m : ℕ} (V : Finset (Fin m)) (y : Fin (m + 1)) :
    InVertWall V y ↔ ∃ a b : Fin (m + 1), IsMaximalVertRun V a b ∧ a ≤ y ∧ y ≤ b := Iff.rfl

/-- Decidability of `InVertWall`. -/
instance instDecidableInVertWall {m : ℕ} (V : Finset (Fin m)) (y : Fin (m + 1)) :
    Decidable (InVertWall V y) :=
  inferInstanceAs (Decidable (∃ a b : Fin (m + 1), IsMaximalVertRun V a b ∧ a ≤ y ∧ y ≤ b))

/-- A vertex `y` lies in a vertical wall section of `V` if and only if `y` is incident to a
vertical segment of `V` immediately above or immediately below `y`. -/
theorem inVertWall_iff_incident {m : ℕ} {V : Finset (Fin m)} {y : Fin (m + 1)} :
    InVertWall V y ↔
      (∃ h : 0 < y.val, (⟨y.val - 1, by omega⟩ : Fin m) ∈ V) ∨
        (∃ h : y.val < m, (⟨y.val, h⟩ : Fin m) ∈ V) := by
  constructor
  · rintro ⟨a, b, ⟨hab, hrun, _, _⟩, hay, hyb⟩
    rw [Fin.lt_def] at hab; rw [Fin.le_def] at hay hyb
    by_cases hyb_lt : y.val < b.val
    · have hym : y.val < m := by omega
      exact Or.inr ⟨hym, hrun ⟨y.val, hym⟩ ⟨hay, hyb_lt⟩⟩
    · have hy_pos : 0 < y.val := by omega
      exact Or.inl ⟨hy_pos, hrun ⟨y.val - 1, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩⟩
  · rintro (⟨hy_pos, hmem⟩ | ⟨hy_lt, hmem⟩) <;>
      · rcases exists_maximalVertRun_of_mem hmem with ⟨a, b, hrun, ha, hb⟩
        dsimp at ha hb
        exact ⟨a, b, hrun, Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩

@[simp]
theorem not_inVertWall_empty {m : ℕ} (y : Fin (m + 1)) :
    ¬ InVertWall (∅ : Finset (Fin m)) y := by
  rw [inVertWall_iff_incident]; simp

/-- For `1 ≤ m`, every vertex lies in the vertical wall of `Finset.univ`. -/
theorem inVertWall_univ {m : ℕ} (hm : 1 ≤ m) (y : Fin (m + 1)) :
    InVertWall (Finset.univ : Finset (Fin m)) y :=
  ⟨0, Fin.last m, (isMaximalVertRun_univ_iff hm).mpr ⟨rfl, rfl⟩, Fin.zero_le y, Fin.le_last y⟩

private lemma endpoint_maximalVertRun_iff {m : ℕ} {V : Finset (Fin m)} {y : Fin (m + 1)} :
    ((∃ b : Fin (m + 1), IsMaximalVertRun V y b) ∨
        (∃ a : Fin (m + 1), IsMaximalVertRun V a y)) ↔
      ¬ ((∃ h : 0 < y.val, (⟨y.val - 1, by omega⟩ : Fin m) ∈ V) ↔
        (∃ h : y.val < m, (⟨y.val, h⟩ : Fin m) ∈ V)) := by
  constructor
  · rintro (⟨b, hyb, hrun, habove, _⟩ | ⟨a, hay, hrun, _, hbelow⟩)
    · rw [Fin.lt_def] at hyb
      have hym : y.val < m := by omega
      have hbel : ∃ h : y.val < m, (⟨y.val, h⟩ : Fin m) ∈ V :=
        ⟨hym, hrun ⟨y.val, hym⟩ ⟨le_rfl, hyb⟩⟩
      have habv : ¬ ∃ h : 0 < y.val, (⟨y.val - 1, by omega⟩ : Fin m) ∈ V :=
        fun ⟨hy_pos, hmem⟩ ↦ habove hy_pos hmem
      tauto
    · rw [Fin.lt_def] at hay
      have hy_pos : 0 < y.val := by omega
      have habv : ∃ h : 0 < y.val, (⟨y.val - 1, by omega⟩ : Fin m) ∈ V :=
        ⟨hy_pos, hrun ⟨y.val - 1, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩⟩
      have hbel : ¬ ∃ h : y.val < m, (⟨y.val, h⟩ : Fin m) ∈ V :=
        fun ⟨hym, hmem⟩ ↦ hbelow hym hmem
      tauto
  · intro hne
    by_cases habv : ∃ h : 0 < y.val, (⟨y.val - 1, by omega⟩ : Fin m) ∈ V
    · have hbel : ¬ ∃ h : y.val < m, (⟨y.val, h⟩ : Fin m) ∈ V := by tauto
      rcases habv with ⟨hy_pos, hmem⟩
      rcases exists_maximalVertRun_of_mem hmem with ⟨a, b, hrun, ha, hb⟩
      dsimp at ha hb
      have hby : b = y := Fin.ext (by
        by_contra hne_b
        exact hbel ⟨by omega, hrun.2.1 ⟨y.val, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩⟩)
      exact Or.inr ⟨a, hby ▸ hrun⟩
    · have hbel : ∃ h : y.val < m, (⟨y.val, h⟩ : Fin m) ∈ V := by tauto
      rcases hbel with ⟨hym, hmem⟩
      rcases exists_maximalVertRun_of_mem hmem with ⟨a, b, hrun, ha, hb⟩
      dsimp at ha hb
      have hay : a = y := Fin.ext (by
        by_contra hne_a
        exact habv ⟨by omega, hrun.2.1 ⟨y.val - 1, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩⟩)
      exact Or.inl ⟨b, hay ▸ hrun⟩

/-- Deductive transition predicate `IsLegalFollower L L'`: a letter `L' = [V', H']` can legally
follow `L = [V, H]` when every maximal vertical run `[a, b]` of `V'` starts and ends in `H`,
includes its mandatory top and bottom horizontal edges in `H'`, and agrees with `H` at every gap
vertex outside the vertical wall of `V'`. -/
def IsLegalFollower {m : ℕ} (L L' : Letter m) : Prop :=
  (∀ a b : Fin (m + 1), IsMaximalVertRun L'.vert a b → a ∈ L.horiz ∧ b ∈ L.horiz) ∧
    (∀ a b : Fin (m + 1), IsMaximalVertRun L'.vert a b → a ∈ L'.horiz ∧ b ∈ L'.horiz) ∧
    (∀ y : Fin (m + 1), ¬ InVertWall L'.vert y → (y ∈ L'.horiz ↔ y ∈ L.horiz))

/-- Unfolding lemma for `IsLegalFollower`. -/
theorem isLegalFollower_def {m : ℕ} (L L' : Letter m) :
    IsLegalFollower L L' ↔
      (∀ a b : Fin (m + 1), IsMaximalVertRun L'.vert a b → a ∈ L.horiz ∧ b ∈ L.horiz) ∧
        (∀ a b : Fin (m + 1), IsMaximalVertRun L'.vert a b → a ∈ L'.horiz ∧ b ∈ L'.horiz) ∧
        (∀ y : Fin (m + 1), ¬ InVertWall L'.vert y → (y ∈ L'.horiz ↔ y ∈ L.horiz)) := Iff.rfl

/-- Decidability of `IsLegalFollower`. -/
instance instDecidableIsLegalFollower {m : ℕ} (L L' : Letter m) :
    Decidable (IsLegalFollower L L') :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Local vertex-by-vertex characterization of `IsLegalFollower L L'`: at each vertex `y`, if `y`
is incident to a `V'`-edge on one side only, then `y` belongs to both `L.horiz` and `L'.horiz`; if
`y` is incident to no `V'`-edge, then `y` belongs to `L'.horiz` iff it belongs to `L.horiz`. -/
theorem isLegalFollower_iff_local {m : ℕ} {L L' : Letter m} :
    IsLegalFollower L L' ↔
      ∀ y : Fin (m + 1),
        let above := ∃ h : 0 < y.val, (⟨y.val - 1, by omega⟩ : Fin m) ∈ L'.vert
        let below := ∃ h : y.val < m, (⟨y.val, h⟩ : Fin m) ∈ L'.vert
        (¬ (above ↔ below) → y ∈ L.horiz ∧ y ∈ L'.horiz) ∧
          (¬ above ∧ ¬ below → (y ∈ L'.horiz ↔ y ∈ L.horiz)) := by
  constructor
  · rintro ⟨hL, hL', hgap⟩ y
    dsimp only
    refine ⟨fun hne ↦ ?_, fun ⟨hnab, hnbel⟩ ↦ ?_⟩
    · rcases endpoint_maximalVertRun_iff.mpr hne with ⟨b, hrun⟩ | ⟨a, hrun⟩
      · exact ⟨(hL y b hrun).1, (hL' y b hrun).1⟩
      · exact ⟨(hL a y hrun).2, (hL' a y hrun).2⟩
    · apply hgap y; rw [inVertWall_iff_incident]; tauto
  · intro hloc
    refine ⟨fun a b hrun ↦ ?_, fun a b hrun ↦ ?_, fun y hy ↦ ?_⟩
    · have ha := endpoint_maximalVertRun_iff.mp (Or.inl ⟨b, hrun⟩)
      have hb := endpoint_maximalVertRun_iff.mp (Or.inr ⟨a, hrun⟩)
      exact ⟨((hloc a).1 ha).1, ((hloc b).1 hb).1⟩
    · have ha := endpoint_maximalVertRun_iff.mp (Or.inl ⟨b, hrun⟩)
      have hb := endpoint_maximalVertRun_iff.mp (Or.inr ⟨a, hrun⟩)
      exact ⟨((hloc a).1 ha).2, ((hloc b).1 hb).2⟩
    · rw [inVertWall_iff_incident, not_or] at hy
      exact (hloc y).2 hy

/-- The finite set of all legal follower letters of `L` in the deductive grammar. -/
def followers {m : ℕ} (L : Letter m) : Finset (Letter m) :=
  Finset.univ.filter (IsLegalFollower L)

@[simp, grind =]
theorem mem_followers_iff {m : ℕ} {L L' : Letter m} :
    L' ∈ followers L ↔ IsLegalFollower L L' := by
  simp [followers]

/-- Whether `L'` can legally follow `L` depends only on `L.horiz`. -/
theorem isLegalFollower_iff_of_horiz_eq {m : ℕ} {L₁ L₂ L' : Letter m}
    (h : L₁.horiz = L₂.horiz) :
    IsLegalFollower L₁ L' ↔ IsLegalFollower L₂ L' := by
  simp only [IsLegalFollower, h]

/-- The set of legal followers of `L = [V, H]` depends only on its horizontal edge set `H`. -/
theorem followers_eq_of_horiz_eq {m : ℕ} {L₁ L₂ : Letter m} (h : L₁.horiz = L₂.horiz) :
    followers L₁ = followers L₂ := by
  ext L'; simp only [mem_followers_iff, isLegalFollower_iff_of_horiz_eq h]

/-- Extending all current horizontal edges across a column with no vertical walls is always a legal
follower transition. -/
theorem empty_vert_mem_followers {m : ℕ} (L : Letter m) :
    (⟨∅, L.horiz⟩ : Letter m) ∈ followers L := by
  rw [mem_followers_iff, isLegalFollower_iff_local]; intro y; simp

/-- Every letter has at least one legal follower. -/
theorem followers_nonempty {m : ℕ} (L : Letter m) : (followers L).Nonempty :=
  ⟨⟨∅, L.horiz⟩, empty_vert_mem_followers L⟩

/-! ### Worked `m = 3` Transition Example (Figure 1) -/

/-- The example starting letter for a `3 × n` grid depicted on the left of Figure 1, having all
three vertical segments `{0, 1, 2}` and horizontal segments `{0, 2, 3}`. -/
def fig1StartLetter : Letter 3 := ⟨{0, 1, 2}, {0, 2, 3}⟩

/-- The eight follower letters depicted on the right of Figure 1 for `fig1StartLetter`. -/
def fig1Followers : Finset (Letter 3) :=
  {⟨{0, 1, 2}, {0, 3}⟩, ⟨{0, 1, 2}, {0, 2, 3}⟩, ⟨{0, 1, 2}, {0, 1, 3}⟩, ⟨{0, 1, 2}, {0, 1, 2, 3}⟩,
   ⟨{0, 1}, {0, 2, 3}⟩, ⟨{0, 1}, {0, 1, 2, 3}⟩, ⟨{2}, {0, 2, 3}⟩, ⟨∅, {0, 2, 3}⟩}

/-- `fig1StartLetter` is a valid starting letter for `m = 3`. -/
theorem fig1StartLetter_mem_startingLetters : fig1StartLetter ∈ startingLetters 3 := by decide

/-- The deductive `followers` of `fig1StartLetter` equal the exact eight letters in Figure 1. -/
theorem followers_fig1StartLetter : followers fig1StartLetter = fig1Followers := by decide

/-- `fig1StartLetter` has exactly `8` legal followers. -/
theorem card_followers_fig1StartLetter : #(followers fig1StartLetter) = 8 := by
  rw [followers_fig1StartLetter]; decide

/-! ### Deductive Alphabet `alefBet`, One-Step Stabilization, and Legal Grammar Words -/

/-- The deductive alphabet `alefBet m`, formed by the starting letters together with their
one-step followers. -/
def alefBet (m : ℕ) : Finset (Letter m) :=
  startingLetters m ∪ (startingLetters m).biUnion followers

/-- Unfolding lemma for `alefBet`. -/
theorem alefBet_def (m : ℕ) :
    alefBet m = startingLetters m ∪ (startingLetters m).biUnion followers := rfl

/-- Every starting letter belongs to `alefBet m`. -/
theorem startingLetters_subset_alefBet (m : ℕ) : startingLetters m ⊆ alefBet m :=
  Finset.subset_union_left

/-- For `1 ≤ m`, every starting letter is a legal follower of itself. -/
theorem self_mem_followers_of_mem_startingLetters {m : ℕ} (hm : 1 ≤ m) {L : Letter m}
    (hL : L ∈ startingLetters m) :
    L ∈ followers L := by
  rcases mem_startingLetters_iff.mp hL with ⟨hvert, h0, hlast⟩
  rw [mem_followers_iff]
  refine ⟨?_, ?_, fun _ _ ↦ Iff.rfl⟩ <;>
    · intro a b hrun
      rw [hvert, isMaximalVertRun_univ_iff hm] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      exact ⟨h0, hlast⟩

/-- For `1 ≤ m`, `alefBet m` already equals the one-step followers of `startingLetters m`. -/
theorem alefBet_eq_biUnion_startingLetters {m : ℕ} (hm : 1 ≤ m) :
    alefBet m = (startingLetters m).biUnion followers := by
  rw [alefBet_def, Finset.union_eq_right]
  exact fun L hL ↦ Finset.mem_biUnion.mpr ⟨L, hL, self_mem_followers_of_mem_startingLetters hm hL⟩

private lemma border_and_endpoints_of_isLegalFollower {m : ℕ} {L₀ L : Letter m}
    (h0 : (0 : Fin (m + 1)) ∈ L₀.horiz) (hlast : Fin.last m ∈ L₀.horiz)
    (hfol : IsLegalFollower L₀ L) :
    (0 : Fin (m + 1)) ∈ L.horiz ∧ Fin.last m ∈ L.horiz ∧
      ∀ y : Fin (m + 1),
        ¬ ((∃ h : 0 < y.val, (⟨y.val - 1, by omega⟩ : Fin m) ∈ L.vert) ↔
          (∃ h : y.val < m, (⟨y.val, h⟩ : Fin m) ∈ L.vert)) →
        y ∈ L.horiz := by
  rw [isLegalFollower_iff_local] at hfol
  refine ⟨?_, ?_, fun y hy ↦ ((hfol y).1 hy).2⟩
  · have hloc0 := hfol 0
    dsimp only at hloc0
    have hnabv0 : ¬ ∃ h : 0 < (0 : Fin (m + 1)).val,
        (⟨(0 : Fin (m + 1)).val - 1, by omega⟩ : Fin m) ∈ L.vert := by simp
    by_cases hbel0 : ∃ h : (0 : Fin (m + 1)).val < m,
        (⟨(0 : Fin (m + 1)).val, h⟩ : Fin m) ∈ L.vert
    · exact (hloc0.1 fun hiff ↦ hnabv0 (hiff.mpr hbel0)).2
    · exact (hloc0.2 ⟨hnabv0, hbel0⟩).mpr h0
  · have hlocm := hfol (Fin.last m)
    dsimp only at hlocm
    have hnbelm : ¬ ∃ h : (Fin.last m).val < m,
        (⟨(Fin.last m).val, h⟩ : Fin m) ∈ L.vert := by simp
    by_cases habvm : ∃ h : 0 < (Fin.last m).val,
        (⟨(Fin.last m).val - 1, by omega⟩ : Fin m) ∈ L.vert
    · exact (hlocm.1 fun hiff ↦ hnbelm (hiff.mp habvm)).2
    · exact (hlocm.2 ⟨habvm, hnbelm⟩).mpr hlast

/-- Structural characterization of `alefBet m` (`1 ≤ m`): a letter `L = [V, H]` belongs to
`alefBet m` if and only if `H` contains the top and bottom boundary segments `0` and `Fin.last m`
and every endpoint of a maximal vertical run of `V` lies in `H`. -/
theorem mem_alefBet_iff {m : ℕ} (hm : 1 ≤ m) {L : Letter m} :
    L ∈ alefBet m ↔
      (0 : Fin (m + 1)) ∈ L.horiz ∧ Fin.last m ∈ L.horiz ∧
        ∀ y : Fin (m + 1),
          ¬ ((∃ h : 0 < y.val, (⟨y.val - 1, by omega⟩ : Fin m) ∈ L.vert) ↔
            (∃ h : y.val < m, (⟨y.val, h⟩ : Fin m) ∈ L.vert)) →
          y ∈ L.horiz := by
  rw [alefBet_eq_biUnion_startingLetters hm, Finset.mem_biUnion]
  constructor
  · rintro ⟨L₀, hL₀, hfol⟩
    rcases mem_startingLetters_iff.mp hL₀ with ⟨_, h0, hlast⟩
    exact border_and_endpoints_of_isLegalFollower h0 hlast (mem_followers_iff.mp hfol)
  · rintro ⟨h0, hlast, hend⟩
    refine ⟨⟨Finset.univ, L.horiz⟩, mem_startingLetters_iff.mpr ⟨rfl, h0, hlast⟩, ?_⟩
    rw [mem_followers_iff, isLegalFollower_iff_local]
    exact fun y ↦ ⟨fun hy ↦ ⟨hend y hy, hend y hy⟩, fun _ ↦ Iff.rfl⟩

/-- One-step closure: for `1 ≤ m`, every legal follower of a letter in `alefBet m` also lies in
`alefBet m`. -/
theorem followers_subset_alefBet {m : ℕ} (hm : 1 ≤ m) {L : Letter m} (hL : L ∈ alefBet m) :
    followers L ⊆ alefBet m := by
  intro L' hL'
  rcases (mem_alefBet_iff hm).mp hL with ⟨h0, hlast, _⟩
  exact (mem_alefBet_iff hm).mpr
    (border_and_endpoints_of_isLegalFollower h0 hlast (mem_followers_iff.mp hL'))

/-- Exact fixed-point stabilization of `alefBet m` under `followers` for `1 ≤ m`. -/
theorem biUnion_followers_alefBet_eq {m : ℕ} (hm : 1 ≤ m) :
    (alefBet m).biUnion followers = alefBet m := by
  apply Finset.Subset.antisymm
  · rw [Finset.biUnion_subset]
    exact fun _ hL ↦ followers_subset_alefBet hm hL
  · intro L hL
    rw [alefBet_eq_biUnion_startingLetters hm, Finset.mem_biUnion] at hL
    rcases hL with ⟨L₀, hL₀, hfol⟩
    exact Finset.mem_biUnion.mpr ⟨L₀, startingLetters_subset_alefBet m hL₀, hfol⟩

private def decodeVertBool {m : ℕ} (b₀ : Bool) (f : Fin (m - 1) → Fin 3) :
    (i : ℕ) → i < m → Bool
  | 0, _ => b₀
  | i + 1, _ =>
      if f ⟨i, by omega⟩ = 0 then !(decodeVertBool b₀ f i (by omega))
      else decodeVertBool b₀ f i (by omega)

private lemma decodeVertBool_succ_eq_iff {m : ℕ} (b₀ : Bool) (f : Fin (m - 1) → Fin 3)
    (j : Fin (m - 1)) (hj₀ : j.val < m) (hj₁ : j.val + 1 < m) :
    (decodeVertBool b₀ f j.val hj₀ = decodeVertBool b₀ f (j.val + 1) hj₁) ↔ f j ≠ 0 := by
  simp only [decodeVertBool]
  have hfin : (⟨j.val, by omega⟩ : Fin (m - 1)) = j := Fin.ext rfl
  rw [hfin]
  split_ifs with hfj <;> [cases decodeVertBool b₀ f j.val hj₀ <;> simp [hfj]; simp [hfj]]

private def decodeAlefBet {m : ℕ} (_hm : 1 ≤ m) (p : Bool × (Fin (m - 1) → Fin 3)) : Letter m where
  vert := Finset.univ.filter fun i : Fin m ↦ decodeVertBool p.1 p.2 i.val i.isLt = true
  horiz := Finset.univ.filter fun y : Fin (m + 1) ↦
    y = 0 ∨ y = Fin.last m ∨ ∃ hy : 0 < y.val ∧ y.val < m, p.2 ⟨y.val - 1, by omega⟩ ≠ 2

private lemma decodeAlefBet_mem {m : ℕ} (hm : 1 ≤ m) (p : Bool × (Fin (m - 1) → Fin 3)) :
    decodeAlefBet hm p ∈ alefBet m := by
  rw [mem_alefBet_iff hm]
  refine ⟨by simp [decodeAlefBet], by simp [decodeAlefBet], fun y hy ↦ ?_⟩
  simp only [decodeAlefBet, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  by_cases hy0 : y = 0
  · exact Or.inl hy0
  · by_cases hym : y = Fin.last m
    · exact Or.inr (Or.inl hym)
    · have hy_pos : 0 < y.val := Nat.pos_of_ne_zero fun h ↦ hy0 (Fin.ext h)
      have hy_lt : y.val < m := by have hne : y.val ≠ m := fun h ↦ hym (Fin.ext h); omega
      refine Or.inr (Or.inr ⟨⟨hy_pos, hy_lt⟩, ?_⟩)
      let j : Fin (m - 1) := ⟨y.val - 1, by omega⟩
      have hj_eq : j.val + 1 = y.val := by dsimp [j]; omega
      have h_iff :
          ((∃ h : 0 < y.val,
              decodeVertBool p.1 p.2 (⟨y.val - 1, by omega⟩ : Fin m).val
                (⟨y.val - 1, by omega⟩ : Fin m).isLt = true) ↔
            (∃ h : y.val < m,
              decodeVertBool p.1 p.2 (⟨y.val, h⟩ : Fin m).val
                (⟨y.val, h⟩ : Fin m).isLt = true)) ↔
          (decodeVertBool p.1 p.2 j.val (by omega) =
            decodeVertBool p.1 p.2 (j.val + 1) (by omega)) := by
        simp only [hy_pos, hy_lt, exists_true_left, Bool.coe_iff_coe]
        have h2 : decodeVertBool p.1 p.2 y.val hy_lt =
            decodeVertBool p.1 p.2 (j.val + 1) (by omega) := by congr 1; exact hj_eq.symm
        rw [h2]
      rw [h_iff, decodeVertBool_succ_eq_iff, Classical.not_not] at hy
      rw [hy]; decide

private def encodeAlefBet {m : ℕ} (hm : 1 ≤ m) (L : Letter m) : Bool × (Fin (m - 1) → Fin 3) :=
  (decide ((⟨0, hm⟩ : Fin m) ∈ L.vert), fun j : Fin (m - 1) ↦
    if (decide ((⟨j.val, by omega⟩ : Fin m) ∈ L.vert) !=
        decide ((⟨j.val + 1, by omega⟩ : Fin m) ∈ L.vert)) then 0
    else if (⟨j.val + 1, by omega⟩ : Fin (m + 1)) ∈ L.horiz then 1 else 2)

private lemma encodeAlefBet_snd_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) (L : Letter m)
    (j : Fin (m - 1)) :
    (encodeAlefBet hm L).2 j = 0 ↔
      (decide ((⟨j.val, by omega⟩ : Fin m) ∈ L.vert) !=
        decide ((⟨j.val + 1, by omega⟩ : Fin m) ∈ L.vert)) = true := by
  dsimp only [encodeAlefBet]; split_ifs with h1 <;> simp [h1]

private lemma encodeAlefBet_decodeAlefBet {m : ℕ} (hm : 1 ≤ m) (p : Bool × (Fin (m - 1) → Fin 3)) :
    encodeAlefBet hm (decodeAlefBet hm p) = p := by
  rcases p with ⟨b₀, f⟩
  refine Prod.ext (by simp [encodeAlefBet, decodeAlefBet, decodeVertBool]) (funext fun j ↦ ?_)
  have hj_lt : j.val < m - 1 := j.isLt
  have hj₀ : j.val < m := by omega
  have hj₁ : j.val + 1 < m := by omega
  have hstep := decodeVertBool_succ_eq_iff b₀ f j hj₀ hj₁
  have hnot0 : j.val + 1 ≠ 0 := Nat.succ_ne_zero j.val
  have hnotlast : j.val + 1 ≠ m := by omega
  apply Fin.ext
  simp only [encodeAlefBet, decodeAlefBet, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.ext_iff, Fin.val_zero, Fin.val_last, hnot0, false_or, hnotlast, hj₁, Nat.add_sub_cancel,
    Fin.eta]
  rcases hfj : f j with ⟨v, hv⟩
  have hstep' :
      (decodeVertBool b₀ f j.val hj₀ = decodeVertBool b₀ f (j.val + 1) hj₁) ↔ v ≠ 0 := by
    simpa [hfj, Fin.ext_iff] using hstep
  match v with
  | 0 => simp [hstep']
  | 1 => simp [hstep']
  | 2 => simp [hstep']
  | v + 3 => exact absurd hv (by omega)

private lemma decodeVertBool_encodeAlefBet {m : ℕ} (hm : 1 ≤ m) (L : Letter m) :
    ∀ (i : ℕ) (hi : i < m),
      decodeVertBool (encodeAlefBet hm L).1 (encodeAlefBet hm L).2 i hi =
        decide ((⟨i, hi⟩ : Fin m) ∈ L.vert)
  | 0, _ => rfl
  | i + 1, hi => by
      rw [decodeVertBool, decodeVertBool_encodeAlefBet hm L i (by omega)]
      split_ifs with hz
      · have hd := (encodeAlefBet_snd_eq_zero_iff hm L ⟨i, by omega⟩).mp hz
        dsimp only at hd
        cases hb1 : decide ((⟨i, by omega⟩ : Fin m) ∈ L.vert) <;>
          cases hb2 : decide ((⟨i + 1, hi⟩ : Fin m) ∈ L.vert) <;> simp_all
      · have hd := mt (encodeAlefBet_snd_eq_zero_iff hm L ⟨i, by omega⟩).mpr hz
        dsimp only at hd; rwa [Bool.not_eq_true, bne_eq_false_iff_eq] at hd

private lemma decodeAlefBet_encodeAlefBet {m : ℕ} (hm : 1 ≤ m) {L : Letter m}
    (hL : L ∈ alefBet m) :
    decodeAlefBet hm (encodeAlefBet hm L) = L := by
  rcases (mem_alefBet_iff hm).mp hL with ⟨h0, hlast, hend⟩
  ext x
  · simp [decodeAlefBet, decodeVertBool_encodeAlefBet hm L x.val x.isLt]
  · simp only [decodeAlefBet, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx0 : x = 0
    · subst hx0; simp [h0]
    · by_cases hxm : x = Fin.last m
      · subst hxm; simp [hlast]
      · have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx0 (Fin.ext h)
        have hx_lt : x.val < m := by have hne : x.val ≠ m := fun h ↦ hxm (Fin.ext h); omega
        simp only [hx0, hxm, false_or]
        have hfin1 : (⟨x.val - 1 + 1, by omega⟩ : Fin m) = ⟨x.val, hx_lt⟩ := by ext; dsimp; omega
        have hfin2 : (⟨x.val - 1 + 1, by omega⟩ : Fin (m + 1)) = x := by ext; dsimp; omega
        constructor
        · rintro ⟨_, hf2⟩
          dsimp only [encodeAlefBet] at hf2; rw [hfin1, hfin2] at hf2
          split_ifs at hf2 with hdiff hxmem
          · rw [bne_iff_ne, Ne, decide_eq_decide] at hdiff
            exact hend x fun hiff ↦ hdiff ⟨fun hm1 ↦ (hiff.mp ⟨hx_pos, hm1⟩).2,
              fun hm2 ↦ (hiff.mpr ⟨hx_lt, hm2⟩).2⟩
          · exact hxmem
          · exact absurd rfl hf2
        · intro hxmem
          refine ⟨⟨hx_pos, hx_lt⟩, ?_⟩
          dsimp only [encodeAlefBet]; rw [hfin2]; split_ifs <;> decide

/-- For `1 ≤ m`, the deductive alphabet `alefBet m` has cardinality `2 * 3 ^ (m - 1)`. -/
theorem card_alefBet {m : ℕ} (hm : 1 ≤ m) : #(alefBet m) = 2 * 3 ^ (m - 1) := by
  have hbij : #(alefBet m) = #(Finset.univ : Finset (Bool × (Fin (m - 1) → Fin 3))) := by
    refine Finset.card_bij (fun L _ ↦ encodeAlefBet hm L) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro L₁ hL₁ L₂ hL₂ heq
      rw [← decodeAlefBet_encodeAlefBet hm hL₁, ← decodeAlefBet_encodeAlefBet hm hL₂, heq]
    · exact fun p _ ↦ ⟨decodeAlefBet hm p, decodeAlefBet_mem hm p, encodeAlefBet_decodeAlefBet hm p⟩
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- A sequence `w : Fin n → Letter m` of length `n` is a legal grammar word if its initial letter
(when `0 < n`) belongs to `startingLetters m` and each subsequent letter belongs to `followers` of
its predecessor. -/
def IsGrammarWord {m n : ℕ} (w : Fin n → Letter m) : Prop :=
  (∀ h : 0 < n, w ⟨0, h⟩ ∈ startingLetters m) ∧
    ∀ k : Fin n, ∀ hk : k.val + 1 < n, w ⟨k.val + 1, hk⟩ ∈ followers (w k)

/-- Unfolding lemma for `IsGrammarWord`. -/
theorem isGrammarWord_def {m n : ℕ} (w : Fin n → Letter m) :
    IsGrammarWord w ↔ (∀ h : 0 < n, w ⟨0, h⟩ ∈ startingLetters m) ∧
      ∀ k : Fin n, ∀ hk : k.val + 1 < n, w ⟨k.val + 1, hk⟩ ∈ followers (w k) := Iff.rfl

/-- Decidability of `IsGrammarWord`. -/
instance instDecidableIsGrammarWord {m n : ℕ} (w : Fin n → Letter m) :
    Decidable (IsGrammarWord w) :=
  decidable_of_iff
    ((∀ k : Fin n, k.val = 0 → w k ∈ startingLetters m) ∧
      ∀ k j : Fin n, j.val = k.val + 1 → w j ∈ followers (w k))
    (by
      rw [isGrammarWord_def]; refine and_congr ?_ ?_
      · refine ⟨fun h hn ↦ h ⟨0, hn⟩ rfl, fun h k hk ↦ ?_⟩
        have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
        have hk' : k = ⟨0, hn⟩ := Fin.ext hk; exact hk' ▸ h hn
      · refine ⟨fun h k hk ↦ h k ⟨k.val + 1, hk⟩ rfl, fun h k j hj ↦ ?_⟩
        have hk : k.val + 1 < n := hj ▸ j.isLt
        have hj' : j = ⟨k.val + 1, hk⟩ := Fin.ext hj; exact hj' ▸ h k hk)

/-- The finite set of all legal grammar words of length `n` for grid height `m`. -/
def grammarWords (m n : ℕ) : Finset (Fin n → Letter m) := Finset.univ.filter IsGrammarWord

@[simp, grind =]
theorem mem_grammarWords_iff {m n : ℕ} {w : Fin n → Letter m} :
    w ∈ grammarWords m n ↔ IsGrammarWord w := by simp [grammarWords]

private lemma mem_alefBet_of_isGrammarWord_aux {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m}
    (hw : IsGrammarWord w) : ∀ (i : ℕ) (hi : i < n), w ⟨i, hi⟩ ∈ alefBet m
  | 0, hi => startingLetters_subset_alefBet m (hw.1 hi)
  | i + 1, hi => followers_subset_alefBet hm
      (mem_alefBet_of_isGrammarWord_aux hm hw i (Nat.lt_of_succ_lt hi))
      (hw.2 ⟨i, Nat.lt_of_succ_lt hi⟩ hi)

/-- For `1 ≤ m`, every letter of any legal grammar word `w ∈ grammarWords m n` lies in
`alefBet m`. -/
theorem mem_alefBet_of_mem_grammarWords {m n : ℕ} (hm : 1 ≤ m) {w : Fin n → Letter m}
    (hw : w ∈ grammarWords m n) (k : Fin n) : w k ∈ alefBet m :=
  mem_alefBet_of_isGrammarWord_aux hm (mem_grammarWords_iff.mp hw) k.val k.isLt

/-- There is a unique legal grammar word of length `0` (the empty word). -/
@[simp]
theorem card_grammarWords_zero (m : ℕ) : #(grammarWords m 0) = 1 := by
  have heq : grammarWords m 0 = Finset.univ := by
    ext w; simp only [mem_grammarWords_iff, Finset.mem_univ, iff_true, IsGrammarWord]
    exact ⟨fun h ↦ absurd h (Nat.not_lt_zero 0), fun k ↦ Fin.elim0 k⟩
  rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]

/-- For `1 ≤ m`, there are `2 ^ (m - 1)` legal grammar words of length `1`. -/
theorem card_grammarWords_one {m : ℕ} (hm : 1 ≤ m) : #(grammarWords m 1) = 2 ^ (m - 1) := by
  have hbij : #(grammarWords m 1) = #(startingLetters m) := by
    refine Finset.card_bij (fun w _ ↦ w ⟨0, Nat.zero_lt_one⟩)
      (fun w hw ↦ (mem_grammarWords_iff.mp hw).1 Nat.zero_lt_one) ?_ ?_
    · intro w₁ _ w₂ _ heq; funext k
      have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega); exact hk ▸ heq
    · exact fun L hL ↦ ⟨fun _ ↦ L,
        mem_grammarWords_iff.mpr ⟨fun _ ↦ hL, fun k hk ↦ absurd hk (by omega)⟩, rfl⟩
  rw [hbij, card_startingLetters hm]

/-! ### Matrix Power Series Resolvent `(I - X • A)⁻¹` -/

section MatrixResolvent

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The formal geometric matrix power series `∑_{k ≥ 0} A ^ k X ^ k`, defined entrywise by having
`(A ^ k) i j` as the `k`-th coefficient at `(i, j)`. -/
def matrixGeomSeries (A : Matrix ι ι R) : Matrix ι ι (PowerSeries R) :=
  fun i j ↦ PowerSeries.mk fun k ↦ (A ^ k) i j

@[simp]
theorem coeff_matrixGeomSeries (A : Matrix ι ι R) (i j : ι) (k : ℕ) :
    PowerSeries.coeff k (matrixGeomSeries A i j) = (A ^ k) i j := PowerSeries.coeff_mk k _

/-- Right geometric series identity `(1 - X • A.map C) * matrixGeomSeries A = 1`. -/
theorem one_sub_X_smul_map_C_mul_matrixGeomSeries (A : Matrix ι ι R) :
    (1 - (PowerSeries.X : PowerSeries R) • A.map PowerSeries.C) * matrixGeomSeries A = 1 := by
  rw [sub_mul, one_mul]
  refine Matrix.ext fun i j ↦ PowerSeries.ext fun k ↦ ?_
  rw [Matrix.sub_apply, map_sub, coeff_matrixGeomSeries, Matrix.mul_apply, map_sum]
  cases k with
  | zero =>
      have hzero : ∑ x : ι, PowerSeries.coeff 0
          (((PowerSeries.X : PowerSeries R) • A.map PowerSeries.C) i x *
            matrixGeomSeries A x j) = 0 := Finset.sum_eq_zero fun x _ ↦ by
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_assoc,
          PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
      rw [hzero, sub_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  | succ n =>
      have hsucc : ∑ x : ι, PowerSeries.coeff (n + 1)
          (((PowerSeries.X : PowerSeries R) • A.map PowerSeries.C) i x *
            matrixGeomSeries A x j) = (A ^ (n + 1)) i j := by
        rw [pow_succ', Matrix.mul_apply]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_assoc,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, coeff_matrixGeomSeries]
      rw [hsucc, sub_self, Matrix.one_apply]; split_ifs <;> simp

/-- Left geometric series identity `matrixGeomSeries A * (1 - X • A.map C) = 1`. -/
theorem matrixGeomSeries_mul_one_sub_X_smul_map_C (A : Matrix ι ι R) :
    matrixGeomSeries A * (1 - (PowerSeries.X : PowerSeries R) • A.map PowerSeries.C) = 1 :=
  mul_eq_one_comm.mp (one_sub_X_smul_map_C_mul_matrixGeomSeries A)

/-- `1 - X • A.map C` is a unit in the matrix ring `Matrix ι ι (PowerSeries R)`. -/
theorem isUnit_one_sub_X_smul_map_C (A : Matrix ι ι R) :
    IsUnit (1 - (PowerSeries.X : PowerSeries R) • A.map PowerSeries.C) :=
  ⟨⟨1 - (PowerSeries.X : PowerSeries R) • A.map PowerSeries.C, matrixGeomSeries A,
      one_sub_X_smul_map_C_mul_matrixGeomSeries A,
      matrixGeomSeries_mul_one_sub_X_smul_map_C A⟩, rfl⟩

/-- The nonsingular inverse `(1 - X • A.map C)⁻¹` equals the formal geometric series
`matrixGeomSeries A`. -/
theorem inv_one_sub_X_smul_map_C (A : Matrix ι ι R) :
    (1 - (PowerSeries.X : PowerSeries R) • A.map PowerSeries.C)⁻¹ = matrixGeomSeries A :=
  Matrix.inv_eq_right_inv (one_sub_X_smul_map_C_mul_matrixGeomSeries A)

@[simp]
theorem coeff_inv_one_sub_X_smul_map_C (A : Matrix ι ι R) (i j : ι) (k : ℕ) :
    PowerSeries.coeff k
      (((1 - (PowerSeries.X : PowerSeries R) • A.map PowerSeries.C)⁻¹) i j) = (A ^ k) i j := by
  rw [inv_one_sub_X_smul_map_C, coeff_matrixGeomSeries]

end MatrixResolvent

end Papers.arxiv_2606_05439
