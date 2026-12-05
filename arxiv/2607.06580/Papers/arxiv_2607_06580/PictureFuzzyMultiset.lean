module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiwo O. Sangodapo, "Picture Fuzzy
   Multigroups", arXiv:2607.06580 (v1), https://arxiv.org/abs/2607.06580. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Picture Fuzzy Multisets and Set-Theoretic Operations

This module formalizes Section 3 (Definitions 3.1–3.2 and Theorem 3.1) of Taiwo O. Sangodapo,
*Picture Fuzzy Multigroups* (`arXiv:2607.06580v1`, `PFMG.tex`),
under standard Lean axioms:

1. **Picture fuzzy multiset carrier (`PictureFuzzyMultiset`)**: models a picture fuzzy multiset
   `D ∈ PFMS(C)` over a universe `C` via finite count membership sequences `pos` (`PCM_D`),
   `neu` (`NeCM_D`), and `neg` (`NCM_D`) in `unitInterval` of uniform length `countLen D g`
   (`L(g; D)`) bounded uniformly by `bound : ℕ`, together with zero-padded count functions
   `posCount`, `neuCount`, `negCount`, the unit-simplex sum predicate `IsUnitSumBounded`,
   zero-padded count equivalence `CountEq`, and the inclusion preorder `Subset`.
2. **Operations (`inv`, `union`, `iUnion`, `inter`, `iInter`, `comp`)**: formalizes the group
   inverse `D⁻¹` (Definition 3.1), binary and finite indexed union and intersection, and
   group composition `D ∘ E` (Definition 3.2) via complete-lattice suprema and infima over `ℝ`.
3. **Algebraic identities (Theorem 3.1 (i)–(vi))**: proves involutivity `(D⁻¹)⁻¹ = D`,
   monotonicity `D ≤ E → D⁻¹ ≤ E⁻¹`, commutation of inverse with finite indexed unions and
   intersections, the anti-homomorphism identity `(D ∘ E)⁻¹ = E⁻¹ ∘ D⁻¹`, and the left/right
   single-variable representations of `PCM_{D ∘ E}`, `NeCM_{D ∘ E}`, and `NCM_{D ∘ E}`.

## Main declarations

- `Papers.«arxiv-2607.06580».PictureFuzzyMultiset`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.countLen`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.posCount`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.neuCount`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.negCount`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.IsUnitSumBounded`.
- `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.CountEq`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.Subset`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.instPreorder`.
- `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.inv`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.union`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.iUnion`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.inter`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.iInter`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.comp`.
- `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.inv_inv`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.inv_mono`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.inv_iUnion`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.inv_iInter`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.inv_comp`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.posCount_comp_left`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.posCount_comp_right`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.neuCount_comp_left`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.neuCount_comp_right`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.negCount_comp_left`,
  `Papers.«arxiv-2607.06580».PictureFuzzyMultiset.negCount_comp_right`.

## Source correspondence

All references are to `PFMG.tex` (`arXiv:2607.06580v1`):

- Section 3 (`PFMG.tex:163–165`): `PictureFuzzyMultiset`, `countLen`, `posCount`, `neuCount`,
  `negCount`, `IsUnitSumBounded`, `CountEq`, `Subset`, `instPreorder`.
- Definition 3.1 (`PFMG.tex:166–168`): `PictureFuzzyMultiset.inv`.
- Definition 3.2 (`PFMG.tex:169–172`): `PictureFuzzyMultiset.comp`.
- Theorem 3.1(i)–(vi) (`PFMG.tex:174–198`, proof at `PFMG.tex:200–305`): `inv_inv`, `inv_mono`,
  `inv_iUnion`, `inv_iInter`, `inv_comp`, `posCount_comp_left`, `posCount_comp_right`,
  `neuCount_comp_left`, `neuCount_comp_right`, `negCount_comp_left`, `negCount_comp_right`.
-/

public section

namespace Papers.arxiv_2607_06580

/-- A picture fuzzy multiset over a universe `C`, assigning to each element `g : C` finite
positive (`PCM`), neutral (`NeCM`), and negative (`NCM`) count membership sequences in `[0, 1]`
of equal length `L(g; D) ≤ bound`. -/
@[ext]
structure PictureFuzzyMultiset (C : Type*) where
  /-- The positive count membership sequence `PCM_D(g)` in `[0, 1]`. -/
  pos : C → List unitInterval
  /-- The neutral count membership sequence `NeCM_D(g)` in `[0, 1]`. -/
  neu : C → List unitInterval
  /-- The negative count membership sequence `NCM_D(g)` in `[0, 1]`. -/
  neg : C → List unitInterval
  /-- Positive and neutral count sequences have equal length at every element. -/
  pos_length_eq : ∀ g, (pos g).length = (neu g).length
  /-- Negative and neutral count sequences have equal length at every element. -/
  neg_length_eq : ∀ g, (neg g).length = (neu g).length
  /-- A uniform upper bound on the count sequence lengths across `C`. -/
  bound : ℕ
  /-- Every count sequence length is bounded above by `bound`. -/
  neu_length_le : ∀ g, (neu g).length ≤ bound

namespace PictureFuzzyMultiset

variable {C : Type*}

/-- The common count length `L(g; D) = |PCM_D(g)| = |NeCM_D(g)| = |NCM_D(g)|`. -/
def countLen (D : PictureFuzzyMultiset C) (g : C) : ℕ :=
  (D.neu g).length

/-- Definitional unfolding of `countLen`. -/
theorem countLen_def (D : PictureFuzzyMultiset C) (g : C) :
    D.countLen g = (D.neu g).length := by
  rw [countLen]

/-- The `k`-th zero-padded positive count membership grade `σ_D^k(g) ∈ [0, 1]`. -/
def posCount (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) : ℝ :=
  if hk : k < (D.pos g).length then ((D.pos g)[k] : ℝ) else 0

/-- The `k`-th zero-padded neutral count membership grade `τ_D^k(g) ∈ [0, 1]`. -/
def neuCount (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) : ℝ :=
  if hk : k < (D.neu g).length then ((D.neu g)[k] : ℝ) else 0

/-- The `k`-th zero-padded negative count membership grade `η_D^k(g) ∈ [0, 1]`. -/
def negCount (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) : ℝ :=
  if hk : k < (D.neg g).length then ((D.neg g)[k] : ℝ) else 0

/-- Definitional unfolding of `posCount`. -/
theorem posCount_def (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    D.posCount g k = if hk : k < (D.pos g).length then ((D.pos g)[k] : ℝ) else 0 := by
  rw [posCount]

/-- Definitional unfolding of `neuCount`. -/
theorem neuCount_def (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    D.neuCount g k = if hk : k < (D.neu g).length then ((D.neu g)[k] : ℝ) else 0 := by
  rw [neuCount]

/-- Definitional unfolding of `negCount`. -/
theorem negCount_def (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    D.negCount g k = if hk : k < (D.neg g).length then ((D.neg g)[k] : ℝ) else 0 := by
  rw [negCount]

theorem posCount_nonneg (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    0 ≤ D.posCount g k := by
  rw [posCount_def]
  split_ifs with hk
  · exact ((D.pos g)[k]).2.1
  · exact le_rfl

theorem posCount_le_one (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    D.posCount g k ≤ 1 := by
  rw [posCount_def]
  split_ifs with hk
  · exact ((D.pos g)[k]).2.2
  · exact zero_le_one

theorem posCount_mem_Icc (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    D.posCount g k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨D.posCount_nonneg g k, D.posCount_le_one g k⟩

theorem neuCount_nonneg (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    0 ≤ D.neuCount g k := by
  rw [neuCount_def]
  split_ifs with hk
  · exact ((D.neu g)[k]).2.1
  · exact le_rfl

theorem neuCount_le_one (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    D.neuCount g k ≤ 1 := by
  rw [neuCount_def]
  split_ifs with hk
  · exact ((D.neu g)[k]).2.2
  · exact zero_le_one

theorem neuCount_mem_Icc (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    D.neuCount g k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨D.neuCount_nonneg g k, D.neuCount_le_one g k⟩

theorem negCount_nonneg (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    0 ≤ D.negCount g k := by
  rw [negCount_def]
  split_ifs with hk
  · exact ((D.neg g)[k]).2.1
  · exact le_rfl

theorem negCount_le_one (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    D.negCount g k ≤ 1 := by
  rw [negCount_def]
  split_ifs with hk
  · exact ((D.neg g)[k]).2.2
  · exact zero_le_one

theorem negCount_mem_Icc (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    D.negCount g k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨D.negCount_nonneg g k, D.negCount_le_one g k⟩

/-- Bundled `unitInterval` element for `D.posCount g k`. -/
private def posUnit (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) : unitInterval :=
  ⟨D.posCount g k, D.posCount_mem_Icc g k⟩

/-- Bundled `unitInterval` element for `D.neuCount g k`. -/
private def neuUnit (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) : unitInterval :=
  ⟨D.neuCount g k, D.neuCount_mem_Icc g k⟩

/-- Bundled `unitInterval` element for `D.negCount g k`. -/
private def negUnit (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) : unitInterval :=
  ⟨D.negCount g k, D.negCount_mem_Icc g k⟩

theorem posCount_eq_zero_of_countLen_le (D : PictureFuzzyMultiset C) {g : C} {k : ℕ}
    (hk : D.countLen g ≤ k) : D.posCount g k = 0 := by
  rw [countLen_def] at hk
  rw [posCount_def]
  split_ifs with hlt
  · rw [D.pos_length_eq g] at hlt
    omega
  · rfl

theorem neuCount_eq_zero_of_countLen_le (D : PictureFuzzyMultiset C) {g : C} {k : ℕ}
    (hk : D.countLen g ≤ k) : D.neuCount g k = 0 := by
  rw [countLen_def] at hk
  rw [neuCount_def]
  split_ifs with hlt
  · omega
  · rfl

theorem negCount_eq_zero_of_countLen_le (D : PictureFuzzyMultiset C) {g : C} {k : ℕ}
    (hk : D.countLen g ≤ k) : D.negCount g k = 0 := by
  rw [countLen_def] at hk
  rw [negCount_def]
  split_ifs with hlt
  · rw [D.neg_length_eq g] at hlt
    omega
  · rfl

theorem posCount_eq_zero_of_bound_le (D : PictureFuzzyMultiset C) (g : C) {k : ℕ}
    (hk : D.bound ≤ k) : D.posCount g k = 0 :=
  D.posCount_eq_zero_of_countLen_le ((D.neu_length_le g).trans hk)

theorem neuCount_eq_zero_of_bound_le (D : PictureFuzzyMultiset C) (g : C) {k : ℕ}
    (hk : D.bound ≤ k) : D.neuCount g k = 0 :=
  D.neuCount_eq_zero_of_countLen_le ((D.neu_length_le g).trans hk)

theorem negCount_eq_zero_of_bound_le (D : PictureFuzzyMultiset C) (g : C) {k : ℕ}
    (hk : D.bound ≤ k) : D.negCount g k = 0 :=
  D.negCount_eq_zero_of_countLen_le ((D.neu_length_le g).trans hk)

/-- The picture fuzzy unit-simplex condition `σ_D^k(g) + τ_D^k(g) + η_D^k(g) ≤ 1` for all `g, k`. -/
def IsUnitSumBounded (D : PictureFuzzyMultiset C) : Prop :=
  ∀ g k, D.posCount g k + D.neuCount g k + D.negCount g k ≤ 1

/-- Definitional characterization of `IsUnitSumBounded`. -/
theorem isUnitSumBounded_iff (D : PictureFuzzyMultiset C) :
    D.IsUnitSumBounded ↔ ∀ g k, D.posCount g k + D.neuCount g k + D.negCount g k ≤ 1 :=
  Iff.rfl

/-- Zero-padded count equivalence of picture fuzzy multisets. -/
def CountEq (D E : PictureFuzzyMultiset C) : Prop :=
  ∀ g k, D.posCount g k = E.posCount g k ∧ D.neuCount g k = E.neuCount g k ∧
    D.negCount g k = E.negCount g k

/-- Definitional characterization of `CountEq`. -/
theorem countEq_iff (D E : PictureFuzzyMultiset C) :
    D.CountEq E ↔ ∀ g k, D.posCount g k = E.posCount g k ∧
      D.neuCount g k = E.neuCount g k ∧ D.negCount g k = E.negCount g k :=
  Iff.rfl

theorem CountEq.refl (D : PictureFuzzyMultiset C) : D.CountEq D :=
  fun _ _ ↦ ⟨rfl, rfl, rfl⟩

theorem CountEq.symm {D E : PictureFuzzyMultiset C} (h : D.CountEq E) : E.CountEq D :=
  fun g k ↦ ⟨(h g k).1.symm, (h g k).2.1.symm, (h g k).2.2.symm⟩

theorem CountEq.trans {D E F : PictureFuzzyMultiset C} (hDE : D.CountEq E)
    (hEF : E.CountEq F) : D.CountEq F :=
  fun g k ↦ ⟨(hDE g k).1.trans (hEF g k).1, (hDE g k).2.1.trans (hEF g k).2.1,
    (hDE g k).2.2.trans (hEF g k).2.2⟩

theorem CountEq.of_eq {D E : PictureFuzzyMultiset C} (h : D = E) : D.CountEq E :=
  h ▸ CountEq.refl D

/-- Zero-padded inclusion `D ⊆ E` of picture fuzzy multisets (`PFMG.tex:114, 222–229`). -/
def Subset (D E : PictureFuzzyMultiset C) : Prop :=
  ∀ g k, D.posCount g k ≤ E.posCount g k ∧ D.neuCount g k ≤ E.neuCount g k ∧
    E.negCount g k ≤ D.negCount g k

/-- Definitional characterization of `Subset`. -/
theorem subset_iff (D E : PictureFuzzyMultiset C) :
    D.Subset E ↔ ∀ g k, D.posCount g k ≤ E.posCount g k ∧
      D.neuCount g k ≤ E.neuCount g k ∧ E.negCount g k ≤ D.negCount g k :=
  Iff.rfl

theorem Subset.refl (D : PictureFuzzyMultiset C) : D.Subset D :=
  fun _ _ ↦ ⟨le_rfl, le_rfl, le_rfl⟩

theorem Subset.trans {D E F : PictureFuzzyMultiset C} (hDE : D.Subset E)
    (hEF : E.Subset F) : D.Subset F :=
  fun g k ↦ ⟨(hDE g k).1.trans (hEF g k).1, (hDE g k).2.1.trans (hEF g k).2.1,
    (hEF g k).2.2.trans (hDE g k).2.2⟩

instance instPreorder : Preorder (PictureFuzzyMultiset C) where
  le := Subset
  le_refl := Subset.refl
  le_trans _ _ _ := Subset.trans

/-- Characterization of `D ≤ E` on `PictureFuzzyMultiset C`. -/
theorem le_iff (D E : PictureFuzzyMultiset C) :
    D ≤ E ↔ ∀ g k, D.posCount g k ≤ E.posCount g k ∧ D.neuCount g k ≤ E.neuCount g k ∧
      E.negCount g k ≤ D.negCount g k :=
  Iff.rfl

theorem le_antisymm_iff_countEq (D E : PictureFuzzyMultiset C) :
    D ≤ E ∧ E ≤ D ↔ D.CountEq E := by
  constructor
  · rintro ⟨hDE, hED⟩ g k
    exact ⟨le_antisymm (hDE g k).1 (hED g k).1, le_antisymm (hDE g k).2.1 (hED g k).2.1,
      le_antisymm (hED g k).2.2 (hDE g k).2.2⟩
  · intro h
    refine ⟨fun g k ↦ ?_, fun g k ↦ ?_⟩
    · exact ⟨(h g k).1.le, (h g k).2.1.le, (h g k).2.2.ge⟩
    · exact ⟨(h g k).1.ge, (h g k).2.1.ge, (h g k).2.2.le⟩

instance instInhabited : Inhabited (PictureFuzzyMultiset C) where
  default :=
    { pos := fun _ ↦ []
      neu := fun _ ↦ []
      neg := fun _ ↦ []
      pos_length_eq := fun _ ↦ rfl
      neg_length_eq := fun _ ↦ rfl
      bound := 0
      neu_length_le := fun _ ↦ le_rfl }

/-- The inverse `D⁻¹` of a picture fuzzy multiset over a group `C`
(Definition 3.1, `PFMG.tex:166–168`). -/
def inv [Group C] (D : PictureFuzzyMultiset C) : PictureFuzzyMultiset C where
  pos g := D.pos g⁻¹
  neu g := D.neu g⁻¹
  neg g := D.neg g⁻¹
  pos_length_eq g := D.pos_length_eq g⁻¹
  neg_length_eq g := D.neg_length_eq g⁻¹
  bound := D.bound
  neu_length_le g := D.neu_length_le g⁻¹

@[simp]
theorem countLen_inv [Group C] (D : PictureFuzzyMultiset C) (g : C) :
    D.inv.countLen g = D.countLen g⁻¹ := by
  rw [countLen_def, countLen_def, inv]

@[simp]
theorem posCount_inv [Group C] (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    D.inv.posCount g k = D.posCount g⁻¹ k := by
  rw [posCount_def, posCount_def, inv]

@[simp]
theorem neuCount_inv [Group C] (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    D.inv.neuCount g k = D.neuCount g⁻¹ k := by
  rw [neuCount_def, neuCount_def, inv]

@[simp]
theorem negCount_inv [Group C] (D : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    D.inv.negCount g k = D.negCount g⁻¹ k := by
  rw [negCount_def, negCount_def, inv]

theorem IsUnitSumBounded.inv [Group C] {D : PictureFuzzyMultiset C}
    (hD : D.IsUnitSumBounded) : D.inv.IsUnitSumBounded :=
  fun g k ↦ hD g⁻¹ k

private theorem list_ofFn_unit_get (m : ℕ) (f : Fin m → unitInterval) (k : ℕ) :
    (if hk : k < (List.ofFn f).length then ((List.ofFn f)[k] : ℝ) else 0) =
      if hk : k < m then (f ⟨k, hk⟩ : ℝ) else 0 := by
  by_cases hk : k < m
  · have hk' : k < (List.ofFn f).length := by simpa using hk
    rw [dite_eq_left_of_eq_true (eq_true hk'), dite_eq_left_of_eq_true (eq_true hk)]
    simp
  · have hk' : ¬ k < (List.ofFn f).length := by simpa using hk
    rw [dite_eq_right_of_eq_false (eq_false hk'), dite_eq_right_of_eq_false (eq_false hk)]

/-- Binary union `D ∪ E` of picture fuzzy multisets (`PFMG.tex:233, 240`). -/
def union (D E : PictureFuzzyMultiset C) : PictureFuzzyMultiset C where
  pos g := List.ofFn fun k : Fin (max (D.countLen g) (E.countLen g)) ↦
    max (D.posUnit g k) (E.posUnit g k)
  neu g := List.ofFn fun k : Fin (max (D.countLen g) (E.countLen g)) ↦
    max (D.neuUnit g k) (E.neuUnit g k)
  neg g := List.ofFn fun k : Fin (max (D.countLen g) (E.countLen g)) ↦
    min (D.negUnit g k) (E.negUnit g k)
  pos_length_eq _ := by simp
  neg_length_eq _ := by simp
  bound := max D.bound E.bound
  neu_length_le g := by
    simp only [List.length_ofFn]
    exact max_le_max (D.neu_length_le g) (E.neu_length_le g)

@[simp]
theorem posCount_union (D E : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    (D.union E).posCount g k = max (D.posCount g k) (E.posCount g k) := by
  rw [posCount_def, union, list_ofFn_unit_get]
  split_ifs with hk
  · rfl
  · have hle : max (D.countLen g) (E.countLen g) ≤ k := Nat.not_lt.mp hk
    rw [D.posCount_eq_zero_of_countLen_le ((le_max_left _ _).trans hle),
      E.posCount_eq_zero_of_countLen_le ((le_max_right _ _).trans hle), max_self]

@[simp]
theorem neuCount_union (D E : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    (D.union E).neuCount g k = max (D.neuCount g k) (E.neuCount g k) := by
  rw [neuCount_def, union, list_ofFn_unit_get]
  split_ifs with hk
  · rfl
  · have hle : max (D.countLen g) (E.countLen g) ≤ k := Nat.not_lt.mp hk
    rw [D.neuCount_eq_zero_of_countLen_le ((le_max_left _ _).trans hle),
      E.neuCount_eq_zero_of_countLen_le ((le_max_right _ _).trans hle), max_self]

@[simp]
theorem negCount_union (D E : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    (D.union E).negCount g k = min (D.negCount g k) (E.negCount g k) := by
  rw [negCount_def, union, list_ofFn_unit_get]
  split_ifs with hk
  · rfl
  · have hle : max (D.countLen g) (E.countLen g) ≤ k := Nat.not_lt.mp hk
    rw [D.negCount_eq_zero_of_countLen_le ((le_max_left _ _).trans hle),
      E.negCount_eq_zero_of_countLen_le ((le_max_right _ _).trans hle), min_self]

/-- Finite indexed union `⋃_{i=1}^n D_i` of picture fuzzy multisets (`PFMG.tex:179`). -/
def iUnion {n : ℕ} (D : Fin n → PictureFuzzyMultiset C) : PictureFuzzyMultiset C where
  pos g := List.ofFn fun k : Fin (Finset.univ.sup fun i ↦ (D i).countLen g) ↦
    Finset.univ.sup fun i ↦ (D i).posUnit g k
  neu g := List.ofFn fun k : Fin (Finset.univ.sup fun i ↦ (D i).countLen g) ↦
    Finset.univ.sup fun i ↦ (D i).neuUnit g k
  neg g := List.ofFn fun k : Fin (Finset.univ.sup fun i ↦ (D i).countLen g) ↦
    Finset.univ.inf fun i ↦ (D i).negUnit g k
  pos_length_eq _ := by simp
  neg_length_eq _ := by simp
  bound := Finset.univ.sup fun i ↦ (D i).bound
  neu_length_le g := by
    simp only [List.length_ofFn]
    exact Finset.sup_mono_fun fun i _ ↦ (D i).neu_length_le g

/-- Binary intersection `D ∩ E` of picture fuzzy multisets (`PFMG.tex:117`). -/
def inter (D E : PictureFuzzyMultiset C) : PictureFuzzyMultiset C where
  pos g := List.ofFn fun k : Fin (max (D.countLen g) (E.countLen g)) ↦
    min (D.posUnit g k) (E.posUnit g k)
  neu g := List.ofFn fun k : Fin (max (D.countLen g) (E.countLen g)) ↦
    min (D.neuUnit g k) (E.neuUnit g k)
  neg g := List.ofFn fun k : Fin (max (D.countLen g) (E.countLen g)) ↦
    max (D.negUnit g k) (E.negUnit g k)
  pos_length_eq _ := by simp
  neg_length_eq _ := by simp
  bound := max D.bound E.bound
  neu_length_le g := by
    simp only [List.length_ofFn]
    exact max_le_max (D.neu_length_le g) (E.neu_length_le g)

@[simp]
theorem posCount_inter (D E : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    (D.inter E).posCount g k = min (D.posCount g k) (E.posCount g k) := by
  rw [posCount_def, inter, list_ofFn_unit_get]
  split_ifs with hk
  · rfl
  · have hle : max (D.countLen g) (E.countLen g) ≤ k := Nat.not_lt.mp hk
    rw [D.posCount_eq_zero_of_countLen_le ((le_max_left _ _).trans hle),
      E.posCount_eq_zero_of_countLen_le ((le_max_right _ _).trans hle), min_self]

@[simp]
theorem neuCount_inter (D E : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    (D.inter E).neuCount g k = min (D.neuCount g k) (E.neuCount g k) := by
  rw [neuCount_def, inter, list_ofFn_unit_get]
  split_ifs with hk
  · rfl
  · have hle : max (D.countLen g) (E.countLen g) ≤ k := Nat.not_lt.mp hk
    rw [D.neuCount_eq_zero_of_countLen_le ((le_max_left _ _).trans hle),
      E.neuCount_eq_zero_of_countLen_le ((le_max_right _ _).trans hle), min_self]

@[simp]
theorem negCount_inter (D E : PictureFuzzyMultiset C) (g : C) (k : ℕ) :
    (D.inter E).negCount g k = max (D.negCount g k) (E.negCount g k) := by
  rw [negCount_def, inter, list_ofFn_unit_get]
  split_ifs with hk
  · rfl
  · have hle : max (D.countLen g) (E.countLen g) ≤ k := Nat.not_lt.mp hk
    rw [D.negCount_eq_zero_of_countLen_le ((le_max_left _ _).trans hle),
      E.negCount_eq_zero_of_countLen_le ((le_max_right _ _).trans hle), max_self]

/-- Finite indexed intersection `⋂_{i=1}^n D_i` of picture fuzzy multisets (`PFMG.tex:180`). -/
def iInter {n : ℕ} (D : Fin n → PictureFuzzyMultiset C) : PictureFuzzyMultiset C where
  pos g := List.ofFn fun k : Fin (Finset.univ.sup fun i ↦ (D i).countLen g) ↦
    Finset.univ.inf fun i ↦ (D i).posUnit g k
  neu g := List.ofFn fun k : Fin (Finset.univ.sup fun i ↦ (D i).countLen g) ↦
    Finset.univ.inf fun i ↦ (D i).neuUnit g k
  neg g := List.ofFn fun k : Fin (Finset.univ.sup fun i ↦ (D i).countLen g) ↦
    Finset.univ.sup fun i ↦ (D i).negUnit g k
  pos_length_eq _ := by simp
  neg_length_eq _ := by simp
  bound := Finset.univ.sup fun i ↦ (D i).bound
  neu_length_le g := by
    simp only [List.length_ofFn]
    exact Finset.sup_mono_fun fun i _ ↦ (D i).neu_length_le g

/-- Raw positive composition value `⋁_{g₂ g₃ = g₁} (PCM_D(g₂) ∧ PCM_E(g₃))` at index `k`. -/
private noncomputable def compPosVal [Group C] (D E : PictureFuzzyMultiset C) (g₁ : C)
    (k : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ g₂ g₃ : C, g₂ * g₃ = g₁ ∧ r = min (D.posCount g₂ k) (E.posCount g₃ k)}

/-- Raw neutral composition value `⋁_{g₂ g₃ = g₁} (NeCM_D(g₂) ∧ NeCM_E(g₃))` at index `k`. -/
private noncomputable def compNeuVal [Group C] (D E : PictureFuzzyMultiset C) (g₁ : C)
    (k : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ g₂ g₃ : C, g₂ * g₃ = g₁ ∧ r = min (D.neuCount g₂ k) (E.neuCount g₃ k)}

/-- Raw negative composition value `⋀_{g₂ g₃ = g₁} (NCM_D(g₂) ∨ NCM_E(g₃))` at index `k`. -/
private noncomputable def compNegVal [Group C] (D E : PictureFuzzyMultiset C) (g₁ : C)
    (k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ g₂ g₃ : C, g₂ * g₃ = g₁ ∧ r = max (D.negCount g₂ k) (E.negCount g₃ k)}

private theorem compPosVal_mem_Icc [Group C] (D E : PictureFuzzyMultiset C) (g₁ : C) (k : ℕ) :
    compPosVal D E g₁ k ∈ Set.Icc (0 : ℝ) 1 := by
  set S : Set ℝ :=
    {r : ℝ | ∃ g₂ g₃ : C, g₂ * g₃ = g₁ ∧ r = min (D.posCount g₂ k) (E.posCount g₃ k)}
  have hmem0 : min (D.posCount 1 k) (E.posCount g₁ k) ∈ S := ⟨1, g₁, one_mul g₁, rfl⟩
  have hne : S.Nonempty := ⟨_, hmem0⟩
  have hbdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro r ⟨g₂, g₃, _, rfl⟩
    exact (min_le_left _ _).trans (D.posCount_le_one g₂ k)
  refine ⟨le_trans (le_min (D.posCount_nonneg 1 k) (E.posCount_nonneg g₁ k))
    (le_csSup hbdd hmem0), csSup_le hne ?_⟩
  rintro r ⟨g₂, g₃, _, rfl⟩
  exact (min_le_left _ _).trans (D.posCount_le_one g₂ k)

private theorem compNeuVal_mem_Icc [Group C] (D E : PictureFuzzyMultiset C) (g₁ : C) (k : ℕ) :
    compNeuVal D E g₁ k ∈ Set.Icc (0 : ℝ) 1 := by
  set S : Set ℝ :=
    {r : ℝ | ∃ g₂ g₃ : C, g₂ * g₃ = g₁ ∧ r = min (D.neuCount g₂ k) (E.neuCount g₃ k)}
  have hmem0 : min (D.neuCount 1 k) (E.neuCount g₁ k) ∈ S := ⟨1, g₁, one_mul g₁, rfl⟩
  have hne : S.Nonempty := ⟨_, hmem0⟩
  have hbdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro r ⟨g₂, g₃, _, rfl⟩
    exact (min_le_left _ _).trans (D.neuCount_le_one g₂ k)
  refine ⟨le_trans (le_min (D.neuCount_nonneg 1 k) (E.neuCount_nonneg g₁ k))
    (le_csSup hbdd hmem0), csSup_le hne ?_⟩
  rintro r ⟨g₂, g₃, _, rfl⟩
  exact (min_le_left _ _).trans (D.neuCount_le_one g₂ k)

private theorem compNegVal_mem_Icc [Group C] (D E : PictureFuzzyMultiset C) (g₁ : C) (k : ℕ) :
    compNegVal D E g₁ k ∈ Set.Icc (0 : ℝ) 1 := by
  set S : Set ℝ :=
    {r : ℝ | ∃ g₂ g₃ : C, g₂ * g₃ = g₁ ∧ r = max (D.negCount g₂ k) (E.negCount g₃ k)}
  have hmem0 : max (D.negCount 1 k) (E.negCount g₁ k) ∈ S := ⟨1, g₁, one_mul g₁, rfl⟩
  have hne : S.Nonempty := ⟨_, hmem0⟩
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨g₂, g₃, _, rfl⟩
    exact (D.negCount_nonneg g₂ k).trans (le_max_left _ _)
  refine ⟨le_csInf hne ?_, le_trans (csInf_le hbdd hmem0)
    (max_le (D.negCount_le_one 1 k) (E.negCount_le_one g₁ k))⟩
  rintro r ⟨g₂, g₃, _, rfl⟩
  exact (D.negCount_nonneg g₂ k).trans (le_max_left _ _)

/-- The composite `D ∘ E` of two picture fuzzy multisets over a group `C`
(Definition 3.2, `PFMG.tex:169–172`). -/
noncomputable def comp [Group C] (D E : PictureFuzzyMultiset C) : PictureFuzzyMultiset C where
  pos g₁ := List.ofFn fun k : Fin (max D.bound E.bound) ↦
    ⟨compPosVal D E g₁ k, compPosVal_mem_Icc D E g₁ k⟩
  neu g₁ := List.ofFn fun k : Fin (max D.bound E.bound) ↦
    ⟨compNeuVal D E g₁ k, compNeuVal_mem_Icc D E g₁ k⟩
  neg g₁ := List.ofFn fun k : Fin (max D.bound E.bound) ↦
    ⟨compNegVal D E g₁ k, compNegVal_mem_Icc D E g₁ k⟩
  pos_length_eq _ := by simp
  neg_length_eq _ := by simp
  bound := max D.bound E.bound
  neu_length_le _ := by simp

theorem posCount_comp [Group C] (D E : PictureFuzzyMultiset C) (g₁ : C) (k : ℕ) :
    (D.comp E).posCount g₁ k =
      sSup {r : ℝ | ∃ g₂ g₃ : C, g₂ * g₃ = g₁ ∧ r = min (D.posCount g₂ k) (E.posCount g₃ k)} := by
  rw [posCount_def, comp, list_ofFn_unit_get]
  split_ifs with hk
  · rfl
  · have hle : max D.bound E.bound ≤ k := Nat.not_lt.mp hk
    have hset :
        {r : ℝ | ∃ g₂ g₃ : C, g₂ * g₃ = g₁ ∧ r = min (D.posCount g₂ k) (E.posCount g₃ k)} =
          {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨g₂, g₃, _, rfl⟩
        rw [D.posCount_eq_zero_of_bound_le g₂ ((le_max_left _ _).trans hle),
          E.posCount_eq_zero_of_bound_le g₃ ((le_max_right _ _).trans hle), min_self]
      · rintro rfl
        refine ⟨1, g₁, one_mul g₁, ?_⟩
        rw [D.posCount_eq_zero_of_bound_le 1 ((le_max_left _ _).trans hle),
          E.posCount_eq_zero_of_bound_le g₁ ((le_max_right _ _).trans hle), min_self]
    rw [hset, csSup_singleton]

theorem neuCount_comp [Group C] (D E : PictureFuzzyMultiset C) (g₁ : C) (k : ℕ) :
    (D.comp E).neuCount g₁ k =
      sSup {r : ℝ | ∃ g₂ g₃ : C, g₂ * g₃ = g₁ ∧ r = min (D.neuCount g₂ k) (E.neuCount g₃ k)} := by
  rw [neuCount_def, comp, list_ofFn_unit_get]
  split_ifs with hk
  · rfl
  · have hle : max D.bound E.bound ≤ k := Nat.not_lt.mp hk
    have hset :
        {r : ℝ | ∃ g₂ g₃ : C, g₂ * g₃ = g₁ ∧ r = min (D.neuCount g₂ k) (E.neuCount g₃ k)} =
          {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨g₂, g₃, _, rfl⟩
        rw [D.neuCount_eq_zero_of_bound_le g₂ ((le_max_left _ _).trans hle),
          E.neuCount_eq_zero_of_bound_le g₃ ((le_max_right _ _).trans hle), min_self]
      · rintro rfl
        refine ⟨1, g₁, one_mul g₁, ?_⟩
        rw [D.neuCount_eq_zero_of_bound_le 1 ((le_max_left _ _).trans hle),
          E.neuCount_eq_zero_of_bound_le g₁ ((le_max_right _ _).trans hle), min_self]
    rw [hset, csSup_singleton]

theorem negCount_comp [Group C] (D E : PictureFuzzyMultiset C) (g₁ : C) (k : ℕ) :
    (D.comp E).negCount g₁ k =
      sInf {r : ℝ | ∃ g₂ g₃ : C, g₂ * g₃ = g₁ ∧ r = max (D.negCount g₂ k) (E.negCount g₃ k)} := by
  rw [negCount_def, comp, list_ofFn_unit_get]
  split_ifs with hk
  · rfl
  · have hle : max D.bound E.bound ≤ k := Nat.not_lt.mp hk
    have hset :
        {r : ℝ | ∃ g₂ g₃ : C, g₂ * g₃ = g₁ ∧ r = max (D.negCount g₂ k) (E.negCount g₃ k)} =
          {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨g₂, g₃, _, rfl⟩
        rw [D.negCount_eq_zero_of_bound_le g₂ ((le_max_left _ _).trans hle),
          E.negCount_eq_zero_of_bound_le g₃ ((le_max_right _ _).trans hle), max_self]
      · rintro rfl
        refine ⟨1, g₁, one_mul g₁, ?_⟩
        rw [D.negCount_eq_zero_of_bound_le 1 ((le_max_left _ _).trans hle),
          E.negCount_eq_zero_of_bound_le g₁ ((le_max_right _ _).trans hle), max_self]
    rw [hset, csInf_singleton]

/-- **Theorem 3.1(i)** (`PFMG.tex:177`): `(D⁻¹)⁻¹ = D`. -/
theorem inv_inv [Group C] (D : PictureFuzzyMultiset C) : D.inv.inv = D := by
  ext g <;> simp [inv]

/-- **Theorem 3.1(ii)** (`PFMG.tex:178`): `D ⊆ E → D⁻¹ ⊆ E⁻¹`. -/
theorem inv_mono [Group C] {D E : PictureFuzzyMultiset C} (h : D ≤ E) : D.inv ≤ E.inv :=
  fun g k ↦ h g⁻¹ k

/-- **Theorem 3.1(iii)** (`PFMG.tex:179`): `(⋃_{i=1}^n D_i)⁻¹ = ⋃_{i=1}^n D_i⁻¹`. -/
theorem inv_iUnion [Group C] {n : ℕ} (D : Fin n → PictureFuzzyMultiset C) :
    (iUnion D).inv = iUnion (fun i ↦ (D i).inv) := by
  ext g <;> rfl

/-- Binary union specialization of Theorem 3.1(iii): `(D ∪ E)⁻¹ = D⁻¹ ∪ E⁻¹`. -/
theorem inv_union [Group C] (D E : PictureFuzzyMultiset C) :
    (D.union E).inv = D.inv.union E.inv := by
  ext g <;> rfl

/-- **Theorem 3.1(iv)** (`PFMG.tex:180`): `(⋂_{i=1}^n D_i)⁻¹ = ⋂_{i=1}^n D_i⁻¹`. -/
theorem inv_iInter [Group C] {n : ℕ} (D : Fin n → PictureFuzzyMultiset C) :
    (iInter D).inv = iInter (fun i ↦ (D i).inv) := by
  ext g <;> rfl

/-- Binary intersection specialization of Theorem 3.1(iv): `(D ∩ E)⁻¹ = D⁻¹ ∩ E⁻¹`. -/
theorem inv_inter [Group C] (D E : PictureFuzzyMultiset C) :
    (D.inter E).inv = D.inv.inter E.inv := by
  ext g <;> rfl

private theorem compPosVal_inv [Group C] (D E : PictureFuzzyMultiset C) (g₁ : C) (k : ℕ) :
    compPosVal D E g₁⁻¹ k = compPosVal E.inv D.inv g₁ k := by
  dsimp only [compPosVal]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, posCount_inv]
  constructor
  · rintro ⟨g₂, g₃, hmul, rfl⟩
    refine ⟨g₃⁻¹, g₂⁻¹, ?_, by simp [min_comm]⟩
    rw [← mul_inv_rev, hmul, _root_.inv_inv]
  · rintro ⟨g₂, g₃, hmul, rfl⟩
    refine ⟨g₃⁻¹, g₂⁻¹, ?_, min_comm _ _⟩
    rw [← mul_inv_rev, hmul]

private theorem compNeuVal_inv [Group C] (D E : PictureFuzzyMultiset C) (g₁ : C) (k : ℕ) :
    compNeuVal D E g₁⁻¹ k = compNeuVal E.inv D.inv g₁ k := by
  dsimp only [compNeuVal]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, neuCount_inv]
  constructor
  · rintro ⟨g₂, g₃, hmul, rfl⟩
    refine ⟨g₃⁻¹, g₂⁻¹, ?_, by simp [min_comm]⟩
    rw [← mul_inv_rev, hmul, _root_.inv_inv]
  · rintro ⟨g₂, g₃, hmul, rfl⟩
    refine ⟨g₃⁻¹, g₂⁻¹, ?_, min_comm _ _⟩
    rw [← mul_inv_rev, hmul]

private theorem compNegVal_inv [Group C] (D E : PictureFuzzyMultiset C) (g₁ : C) (k : ℕ) :
    compNegVal D E g₁⁻¹ k = compNegVal E.inv D.inv g₁ k := by
  dsimp only [compNegVal]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, negCount_inv]
  constructor
  · rintro ⟨g₂, g₃, hmul, rfl⟩
    refine ⟨g₃⁻¹, g₂⁻¹, ?_, by simp [max_comm]⟩
    rw [← mul_inv_rev, hmul, _root_.inv_inv]
  · rintro ⟨g₂, g₃, hmul, rfl⟩
    refine ⟨g₃⁻¹, g₂⁻¹, ?_, max_comm _ _⟩
    rw [← mul_inv_rev, hmul]

/-- **Theorem 3.1(v)** (`PFMG.tex:181, 256–284`, repaired): `(D ∘ E)⁻¹ = E⁻¹ ∘ D⁻¹`. -/
theorem inv_comp [Group C] (D E : PictureFuzzyMultiset C) :
    (D.comp E).inv = E.inv.comp D.inv := by
  refine PictureFuzzyMultiset.ext ?_ ?_ ?_ (Nat.max_comm D.bound E.bound)
  · funext g₁
    apply List.ext_getElem (by simp [inv, comp, Nat.max_comm])
    intro k hk₁ _
    simp only [inv, comp, List.getElem_ofFn]
    ext
    exact compPosVal_inv D E g₁ k
  · funext g₁
    apply List.ext_getElem (by simp [inv, comp, Nat.max_comm])
    intro k hk₁ _
    simp only [inv, comp, List.getElem_ofFn]
    ext
    exact compNeuVal_inv D E g₁ k
  · funext g₁
    apply List.ext_getElem (by simp [inv, comp, Nat.max_comm])
    intro k hk₁ _
    simp only [inv, comp, List.getElem_ofFn]
    ext
    exact compNegVal_inv D E g₁ k

private theorem compSet_eq_range_left [Group C] (f : C → C → ℝ) (g₁ : C) :
    {r : ℝ | ∃ g₂ g₃ : C, g₂ * g₃ = g₁ ∧ r = f g₂ g₃} =
      Set.range (fun g₂ : C ↦ f g₂ (g₂⁻¹ * g₁)) := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨g₂, g₃, hmul, rfl⟩
    refine ⟨g₂, ?_⟩
    rw [← eq_inv_mul_of_mul_eq hmul]
  · rintro ⟨g₂, rfl⟩
    exact ⟨g₂, g₂⁻¹ * g₁, mul_inv_cancel_left g₂ g₁, rfl⟩

private theorem compSet_eq_range_right [Group C] (f : C → C → ℝ) (g₁ : C) :
    {r : ℝ | ∃ g₂ g₃ : C, g₂ * g₃ = g₁ ∧ r = f g₂ g₃} =
      Set.range (fun g₂ : C ↦ f (g₁ * g₂⁻¹) g₂) := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨g₂, g₃, hmul, rfl⟩
    refine ⟨g₃, ?_⟩
    rw [← eq_mul_inv_of_mul_eq hmul]
  · rintro ⟨g₂, rfl⟩
    exact ⟨g₁ * g₂⁻¹, g₂, inv_mul_cancel_right g₁ g₂, rfl⟩

/-- **Theorem 3.1(vi), positive left form** (`PFMG.tex:184`):
`PCM_{D ∘ E}(g₁) = ⋁_{g₂ ∈ C} (PCM_D(g₂) ∧ PCM_E(g₂⁻¹ g₁))`. -/
theorem posCount_comp_left [Group C] (D E : PictureFuzzyMultiset C) (g₁ : C) (k : ℕ) :
    (D.comp E).posCount g₁ k = ⨆ g₂ : C, min (D.posCount g₂ k) (E.posCount (g₂⁻¹ * g₁) k) := by
  rw [posCount_comp, compSet_eq_range_left, iSup]

/-- **Theorem 3.1(vi), positive right form** (`PFMG.tex:185`):
`PCM_{D ∘ E}(g₁) = ⋁_{g₂ ∈ C} (PCM_D(g₁ g₂⁻¹) ∧ PCM_E(g₂))`. -/
theorem posCount_comp_right [Group C] (D E : PictureFuzzyMultiset C) (g₁ : C) (k : ℕ) :
    (D.comp E).posCount g₁ k = ⨆ g₂ : C, min (D.posCount (g₁ * g₂⁻¹) k) (E.posCount g₂ k) := by
  rw [posCount_comp, compSet_eq_range_right, iSup]

/-- **Theorem 3.1(vi), neutral left form** (`PFMG.tex:189`):
`NeCM_{D ∘ E}(g₁) = ⋁_{g₂ ∈ C} (NeCM_D(g₂) ∧ NeCM_E(g₂⁻¹ g₁))`. -/
theorem neuCount_comp_left [Group C] (D E : PictureFuzzyMultiset C) (g₁ : C) (k : ℕ) :
    (D.comp E).neuCount g₁ k = ⨆ g₂ : C, min (D.neuCount g₂ k) (E.neuCount (g₂⁻¹ * g₁) k) := by
  rw [neuCount_comp, compSet_eq_range_left, iSup]

/-- **Theorem 3.1(vi), neutral right form** (`PFMG.tex:190`):
`NeCM_{D ∘ E}(g₁) = ⋁_{g₂ ∈ C} (NeCM_D(g₁ g₂⁻¹) ∧ NeCM_E(g₂))`. -/
theorem neuCount_comp_right [Group C] (D E : PictureFuzzyMultiset C) (g₁ : C) (k : ℕ) :
    (D.comp E).neuCount g₁ k = ⨆ g₂ : C, min (D.neuCount (g₁ * g₂⁻¹) k) (E.neuCount g₂ k) := by
  rw [neuCount_comp, compSet_eq_range_right, iSup]

/-- **Theorem 3.1(vi), negative left form** (`PFMG.tex:194, 290`):
`NCM_{D ∘ E}(g₁) = ⋀_{g₂ ∈ C} (NCM_D(g₂) ∨ NCM_E(g₂⁻¹ g₁))`. -/
theorem negCount_comp_left [Group C] (D E : PictureFuzzyMultiset C) (g₁ : C) (k : ℕ) :
    (D.comp E).negCount g₁ k = ⨅ g₂ : C, max (D.negCount g₂ k) (E.negCount (g₂⁻¹ * g₁) k) := by
  rw [negCount_comp, compSet_eq_range_left, iInf]

/-- **Theorem 3.1(vi), negative right form** (`PFMG.tex:195`):
`NCM_{D ∘ E}(g₁) = ⋀_{g₂ ∈ C} (NCM_D(g₁ g₂⁻¹) ∨ NCM_E(g₂))`. -/
theorem negCount_comp_right [Group C] (D E : PictureFuzzyMultiset C) (g₁ : C) (k : ℕ) :
    (D.comp E).negCount g₁ k = ⨅ g₂ : C, max (D.negCount (g₁ * g₂⁻¹) k) (E.negCount g₂ k) := by
  rw [negCount_comp, compSet_eq_range_right, iInf]

end PictureFuzzyMultiset

end Papers.arxiv_2607_06580
