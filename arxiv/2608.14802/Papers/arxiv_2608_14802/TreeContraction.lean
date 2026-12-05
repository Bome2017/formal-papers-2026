module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Bergmann, Christof Külske, and
Niklas Schubert, "Dynamical Gibbs-non-Gibbs transitions for finite-alphabet models on trees",
arXiv:2608.14802 (v1), https://arxiv.org/abs/2608.14802v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Metric `s`-Tree Contractions and Depth-`n` Tree Compositions

This module formalizes metric `s`-tree contractions on `(U, d)` and depth-`n` inhomogeneous `s`-ary
tree compositions:

1. **Maximum tuple distance (`Papers.arxiv_2608_14802.maxTupleDist`)**: the supremum coordinate
   distance `max_{i ∈ Fin s} d(x_i, y_i)` on `Fin s → U` (returning `0` when `s = 0`), together
   with its pseudometric properties, upper-bound characterization, agreement with `Finset.sup'`
   when `0 < s`, and transport along bijections onto finite types and finsets.
2. **Global and subset-restricted `s`-tree contractions
   (`Papers.arxiv_2608_14802.IsTreeContractionWith`,
   `Papers.arxiv_2608_14802.IsTreeContraction`,
   `Papers.arxiv_2608_14802.IsTreeContractionOnWith`,
   `Papers.arxiv_2608_14802.IsTreeContractionOn`)**: contraction inequalities
   `d(G(x), G(y)) ≤ λ max_i d(x_i, y_i)` with `0 ≤ λ < 1` globally on `U` and on subsets `U₀ ⊆ U`,
   monotonicity in `λ` and subset antitonicity, equivalence with global contraction on the subtype
   `U₀` via `Papers.arxiv_2608_14802.restrictTreeMap`, and transport along `Fin s ≃ α` (and
   finite sets) via `Papers.arxiv_2608_14802.reindexTreeMap`.
3. **Depth-`n` inhomogeneous `s`-ary tree compositions
   (`Papers.arxiv_2608_14802.treeCompChildIdx`, `Papers.arxiv_2608_14802.treeCompLevel`,
   `Papers.arxiv_2608_14802.treeCompOutput`)**: 0-indexed child addressing `(j, r) ↦ j * s + r`
   and recursive bottom-up evaluation of tree-indexed map families
   `G^{(i)}_j : (Fin s → U) → U` from depth-`n` boundary data `u : Fin (s ^ n) → U`.

## Main declarations

- `Papers.arxiv_2608_14802.maxTupleDist`, `Papers.arxiv_2608_14802.maxTupleDist_le_iff`,
  `Papers.arxiv_2608_14802.dist_le_maxTupleDist`, `Papers.arxiv_2608_14802.maxTupleDist_eq_sup'`
- `Papers.arxiv_2608_14802.IsTreeContractionWith`, `Papers.arxiv_2608_14802.IsTreeContraction`,
  `Papers.arxiv_2608_14802.IsTreeContractionOnWith`,
  `Papers.arxiv_2608_14802.IsTreeContractionOn`
- `Papers.arxiv_2608_14802.IsTreeContractionWith.mono`,
  `Papers.arxiv_2608_14802.IsTreeContractionOnWith.mono`,
  `Papers.arxiv_2608_14802.restrictTreeMap`,
  `Papers.arxiv_2608_14802.isTreeContractionWith_restrictTreeMap_iff`,
  `Papers.arxiv_2608_14802.reindexTreeMap`,
  `Papers.arxiv_2608_14802.isTreeContractionOnWith_reindexTreeMap_iff`,
  `Papers.arxiv_2608_14802.IsTreeContractionOnWith.dist_finset_le`
- `Papers.arxiv_2608_14802.treeCompChildIdx`, `Papers.arxiv_2608_14802.treeCompLevel`,
  `Papers.arxiv_2608_14802.treeCompLevel_self`, `Papers.arxiv_2608_14802.treeCompLevel_of_lt`,
  `Papers.arxiv_2608_14802.treeCompOutput`

## Source correspondence

Corresponds to `arXiv:2608.14802v1`:
- `\label{def: s-tree contractions}` (eq. `\label{eq: tree contraction estimate}`):
  `Papers.arxiv_2608_14802.maxTupleDist`, `Papers.arxiv_2608_14802.IsTreeContractionWith`,
  `Papers.arxiv_2608_14802.IsTreeContraction`,
  `Papers.arxiv_2608_14802.IsTreeContractionOnWith`,
  `Papers.arxiv_2608_14802.IsTreeContractionOn`,
  `Papers.arxiv_2608_14802.isTreeContractionWith_restrictTreeMap_iff`.
- `\label{eq: Depth-n tree composition}`: `Papers.arxiv_2608_14802.treeCompChildIdx`,
  `Papers.arxiv_2608_14802.treeCompLevel`, `Papers.arxiv_2608_14802.treeCompLevel_self`,
  `Papers.arxiv_2608_14802.treeCompLevel_of_lt`, `Papers.arxiv_2608_14802.treeCompOutput`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_14802

/-! ### Maximum Tuple Distance -/

section MaxTupleDist

variable {U : Type*} [PseudoMetricSpace U] {s : ℕ}

/-- Maximum coordinatewise distance `max_{i ∈ Fin s} d(x_i, y_i)` between two `s`-tuples in `U`
(equal to `0` when `s = 0`). -/
noncomputable def maxTupleDist (x y : Fin s → U) : ℝ :=
  (((Finset.univ : Finset (Fin s)).sup
    (fun i ↦ (⟨dist (x i) (y i), dist_nonneg⟩ : NNReal)) : NNReal) : ℝ)

/-- Defining formula for `maxTupleDist`. -/
theorem maxTupleDist_def (x y : Fin s → U) :
    maxTupleDist x y =
      (((Finset.univ : Finset (Fin s)).sup
        (fun i ↦ (⟨dist (x i) (y i), dist_nonneg⟩ : NNReal)) : NNReal) : ℝ) :=
  rfl

/-- The maximum tuple distance is nonnegative. -/
theorem maxTupleDist_nonneg (x y : Fin s → U) : 0 ≤ maxTupleDist x y :=
  NNReal.coe_nonneg _

/-- Symmetry of `maxTupleDist`. -/
theorem maxTupleDist_comm (x y : Fin s → U) : maxTupleDist x y = maxTupleDist y x := by
  simp only [maxTupleDist_def, dist_comm]

/-- Each coordinate distance `dist (x i) (y i)` is bounded above by `maxTupleDist x y`. -/
theorem dist_le_maxTupleDist (x y : Fin s → U) (i : Fin s) :
    dist (x i) (y i) ≤ maxTupleDist x y := by
  let f : Fin s → NNReal := fun j ↦ ⟨dist (x j) (y j), dist_nonneg⟩
  have hle : f i ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ i)
  exact NNReal.coe_le_coe.mpr hle

/-- For `0 ≤ C`, `maxTupleDist x y ≤ C` holds if and only if every coordinate satisfies
`dist (x i) (y i) ≤ C`. -/
theorem maxTupleDist_le_iff {x y : Fin s → U} {C : ℝ} (hC : 0 ≤ C) :
    maxTupleDist x y ≤ C ↔ ∀ i, dist (x i) (y i) ≤ C := by
  let C' : NNReal := ⟨C, hC⟩
  let f : Fin s → NNReal := fun i ↦ ⟨dist (x i) (y i), dist_nonneg⟩
  change ((Finset.univ.sup f : NNReal) : ℝ) ≤ (C' : ℝ) ↔ _
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_true_left]
  exact Iff.rfl

@[simp, grind =]
theorem maxTupleDist_self (x : Fin s → U) : maxTupleDist x x = 0 :=
  le_antisymm ((maxTupleDist_le_iff le_rfl).mpr fun i ↦ by simp) (maxTupleDist_nonneg x x)

@[simp, grind =]
theorem maxTupleDist_zero (x y : Fin 0 → U) : maxTupleDist x y = 0 :=
  le_antisymm ((maxTupleDist_le_iff le_rfl).mpr fun i ↦ Fin.elim0 i) (maxTupleDist_nonneg x y)

/-- Triangle inequality for `maxTupleDist`. -/
theorem maxTupleDist_triangle (x y z : Fin s → U) :
    maxTupleDist x z ≤ maxTupleDist x y + maxTupleDist y z := by
  rw [maxTupleDist_le_iff (add_nonneg (maxTupleDist_nonneg x y) (maxTupleDist_nonneg y z))]
  intro i
  exact (dist_triangle (x i) (y i) (z i)).trans
    (add_le_add (dist_le_maxTupleDist x y i) (dist_le_maxTupleDist y z i))

/-- When `0 < s`, `maxTupleDist x y` coincides with `Finset.univ.sup'` of coordinate distances. -/
theorem maxTupleDist_eq_sup'_of_pos (hs : 0 < s) (x y : Fin s → U) :
    maxTupleDist x y =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hs⟩⟩) (fun i ↦ dist (x i) (y i)) := by
  let hne : (Finset.univ : Finset (Fin s)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hs⟩⟩
  have h0 : 0 ≤ Finset.univ.sup' hne (fun i ↦ dist (x i) (y i)) :=
    dist_nonneg.trans (Finset.le_sup' (fun i ↦ dist (x i) (y i)) (Finset.mem_univ ⟨0, hs⟩))
  refine le_antisymm ?_ (Finset.sup'_le hne _ fun i _ ↦ dist_le_maxTupleDist x y i)
  exact (maxTupleDist_le_iff h0).mpr fun i ↦
    Finset.le_sup' (fun j ↦ dist (x j) (y j)) (Finset.mem_univ i)

/-- Under `[NeZero s]`, `maxTupleDist x y` equals
`Finset.univ.sup' Finset.univ_nonempty (fun i ↦ dist (x i) (y i))`. -/
theorem maxTupleDist_eq_sup' [NeZero s] (x y : Fin s → U) :
    maxTupleDist x y = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ dist (x i) (y i)) :=
  maxTupleDist_eq_sup'_of_pos (NeZero.pos s) x y

@[simp]
theorem maxTupleDist_coe_subtype {U₀ : Set U} (x y : Fin s → U₀) :
    maxTupleDist (fun i ↦ (x i : U)) (fun i ↦ (y i : U)) = maxTupleDist x y :=
  rfl

@[simp]
theorem maxTupleDist_mk_subtype {U₀ : Set U} (x y : Fin s → U)
    (hx : ∀ i, x i ∈ U₀) (hy : ∀ i, y i ∈ U₀) :
    maxTupleDist (fun i ↦ (⟨x i, hx i⟩ : U₀)) (fun i ↦ (⟨y i, hy i⟩ : U₀)) = maxTupleDist x y :=
  rfl

/-- Transport of `maxTupleDist` along a bijection `e : Fin s ≃ α` into a finite type `α`. -/
theorem maxTupleDist_comp_equiv_eq_sup {α : Type*} [Fintype α] (e : Fin s ≃ α) (x y : α → U) :
    maxTupleDist (x ∘ e) (y ∘ e) =
      (((Finset.univ : Finset α).sup
        (fun a ↦ (⟨dist (x a) (y a), dist_nonneg⟩ : NNReal)) : NNReal) : ℝ) := by
  let f : α → NNReal := fun a ↦ ⟨dist (x a) (y a), dist_nonneg⟩
  refine congrArg NNReal.toReal (le_antisymm ?_ ?_)
  · exact Finset.sup_le fun i _ ↦ Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun a _ ↦ ?_
    change f a ≤ Finset.univ.sup (f ∘ e)
    have ha : f a = (f ∘ e) (e.symm a) := by simp
    rw [ha]
    exact Finset.le_sup (f := f ∘ e) (Finset.mem_univ (e.symm a))

/-- Transport of `maxTupleDist` along a bijection `e : Fin s ≃ S` onto a finite set
`S : Finset β`. -/
theorem maxTupleDist_comp_finsetEquiv {β : Type*} {S : Finset β} (e : Fin s ≃ S)
    (m₁ m₂ : β → U) :
    maxTupleDist (fun i ↦ m₁ (e i).1) (fun i ↦ m₂ (e i).1) =
      ((S.sup (fun c ↦ (⟨dist (m₁ c) (m₂ c), dist_nonneg⟩ : NNReal)) : NNReal) : ℝ) := by
  let f : β → NNReal := fun c ↦ ⟨dist (m₁ c) (m₂ c), dist_nonneg⟩
  refine congrArg NNReal.toReal (le_antisymm ?_ ?_)
  · exact Finset.sup_le fun i _ ↦ Finset.le_sup (f := f) (e i).2
  · refine Finset.sup_le fun c hc ↦ ?_
    change f c ≤ Finset.univ.sup (fun i ↦ f (e i).1)
    have hc_eq : (e (e.symm ⟨c, hc⟩)).1 = c :=
      congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)
    have hf_eq : f c = (fun i ↦ f (e i).1) (e.symm ⟨c, hc⟩) := congrArg f hc_eq.symm
    rw [hf_eq]
    exact Finset.le_sup (f := fun i ↦ f (e i).1) (Finset.mem_univ (e.symm ⟨c, hc⟩))

end MaxTupleDist

/-! ### Global and Subset-Restricted `s`-Tree Contractions -/

section TreeContraction

variable {U : Type*} [MetricSpace U]

/-- On a metric space `U`, `maxTupleDist x y = 0` holds if and only if `x = y`. -/
theorem maxTupleDist_eq_zero_iff {s : ℕ} {x y : Fin s → U} :
    maxTupleDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hle : ∀ i, dist (x i) (y i) ≤ 0 := (maxTupleDist_le_iff le_rfl).mp h.le
    funext i
    exact dist_le_zero.mp (hle i)
  · rintro rfl
    exact maxTupleDist_self x

/-- A map `G : (Fin s → U) → U` on a metric space `U` is an `s`-tree contraction with contraction
constant `lam` if `0 ≤ lam < 1` and `dist (G x) (G y) ≤ lam * maxTupleDist x y` for all `x, y`. -/
def IsTreeContractionWith (s : ℕ) (lam : ℝ) (G : (Fin s → U) → U) : Prop :=
  0 ≤ lam ∧ lam < 1 ∧ ∀ x y : Fin s → U, dist (G x) (G y) ≤ lam * maxTupleDist x y

/-- A map `G : (Fin s → U) → U` on a metric space `U` is an `s`-tree contraction if it admits a
contraction constant `lam ∈ [0, 1)`. -/
def IsTreeContraction (s : ℕ) (G : (Fin s → U) → U) : Prop :=
  ∃ lam : ℝ, IsTreeContractionWith s lam G

/-- Subset-restricted `s`-tree contraction on `U₀ ⊆ U` with contraction constant `lam`:
`0 ≤ lam < 1` and `dist (G x) (G y) ≤ lam * maxTupleDist x y` whenever all coordinates of `x` and
`y` lie in `U₀`. -/
def IsTreeContractionOnWith (s : ℕ) (U₀ : Set U) (lam : ℝ) (G : (Fin s → U) → U) : Prop :=
  0 ≤ lam ∧ lam < 1 ∧ ∀ x y : Fin s → U,
    (∀ i, x i ∈ U₀) → (∀ i, y i ∈ U₀) → dist (G x) (G y) ≤ lam * maxTupleDist x y

/-- Subset-restricted `s`-tree contraction on `U₀ ⊆ U`: existence of `lam ∈ [0, 1)` satisfying
`IsTreeContractionOnWith s U₀ lam G`. -/
def IsTreeContractionOn (s : ℕ) (U₀ : Set U) (G : (Fin s → U) → U) : Prop :=
  ∃ lam : ℝ, IsTreeContractionOnWith s U₀ lam G

/-- Defining equivalence for `IsTreeContractionWith`. -/
theorem isTreeContractionWith_def (s : ℕ) (lam : ℝ) (G : (Fin s → U) → U) :
    IsTreeContractionWith s lam G ↔
      0 ≤ lam ∧ lam < 1 ∧ ∀ x y : Fin s → U, dist (G x) (G y) ≤ lam * maxTupleDist x y :=
  Iff.rfl

@[simp, grind =]
theorem isTreeContractionWith_iff {s : ℕ} {lam : ℝ} {G : (Fin s → U) → U} :
    IsTreeContractionWith s lam G ↔
      0 ≤ lam ∧ lam < 1 ∧ ∀ x y : Fin s → U, dist (G x) (G y) ≤ lam * maxTupleDist x y :=
  Iff.rfl

/-- Defining equivalence for `IsTreeContraction`. -/
theorem isTreeContraction_def (s : ℕ) (G : (Fin s → U) → U) :
    IsTreeContraction s G ↔ ∃ lam : ℝ, IsTreeContractionWith s lam G :=
  Iff.rfl

@[simp, grind =]
theorem isTreeContraction_iff {s : ℕ} {G : (Fin s → U) → U} :
    IsTreeContraction s G ↔ ∃ lam : ℝ, IsTreeContractionWith s lam G :=
  Iff.rfl

/-- Defining equivalence for `IsTreeContractionOnWith`. -/
theorem isTreeContractionOnWith_def (s : ℕ) (U₀ : Set U) (lam : ℝ) (G : (Fin s → U) → U) :
    IsTreeContractionOnWith s U₀ lam G ↔
      0 ≤ lam ∧ lam < 1 ∧ ∀ x y : Fin s → U,
        (∀ i, x i ∈ U₀) → (∀ i, y i ∈ U₀) → dist (G x) (G y) ≤ lam * maxTupleDist x y :=
  Iff.rfl

@[simp, grind =]
theorem isTreeContractionOnWith_iff {s : ℕ} {U₀ : Set U} {lam : ℝ} {G : (Fin s → U) → U} :
    IsTreeContractionOnWith s U₀ lam G ↔
      0 ≤ lam ∧ lam < 1 ∧ ∀ x y : Fin s → U,
        (∀ i, x i ∈ U₀) → (∀ i, y i ∈ U₀) → dist (G x) (G y) ≤ lam * maxTupleDist x y :=
  Iff.rfl

/-- Defining equivalence for `IsTreeContractionOn`. -/
theorem isTreeContractionOn_def (s : ℕ) (U₀ : Set U) (G : (Fin s → U) → U) :
    IsTreeContractionOn s U₀ G ↔ ∃ lam : ℝ, IsTreeContractionOnWith s U₀ lam G :=
  Iff.rfl

@[simp, grind =]
theorem isTreeContractionOn_iff {s : ℕ} {U₀ : Set U} {G : (Fin s → U) → U} :
    IsTreeContractionOn s U₀ G ↔ ∃ lam : ℝ, IsTreeContractionOnWith s U₀ lam G :=
  Iff.rfl

/-- Nonnegativity of the contraction constant in `IsTreeContractionWith`. -/
theorem IsTreeContractionWith.nonneg {s : ℕ} {lam : ℝ} {G : (Fin s → U) → U}
    (h : IsTreeContractionWith s lam G) : 0 ≤ lam :=
  h.1

/-- Strict sub-unit bound `lam < 1` in `IsTreeContractionWith`. -/
theorem IsTreeContractionWith.lt_one {s : ℕ} {lam : ℝ} {G : (Fin s → U) → U}
    (h : IsTreeContractionWith s lam G) : lam < 1 :=
  h.2.1

/-- Coordinatewise maximum-distance contraction estimate from `IsTreeContractionWith`. -/
theorem IsTreeContractionWith.dist_le {s : ℕ} {lam : ℝ} {G : (Fin s → U) → U}
    (h : IsTreeContractionWith s lam G) (x y : Fin s → U) :
    dist (G x) (G y) ≤ lam * maxTupleDist x y :=
  h.2.2 x y

/-- Every `IsTreeContractionWith s lam G` witnesses `IsTreeContraction s G`. -/
theorem IsTreeContractionWith.isTreeContraction {s : ℕ} {lam : ℝ} {G : (Fin s → U) → U}
    (h : IsTreeContractionWith s lam G) : IsTreeContraction s G :=
  ⟨lam, h⟩

/-- Every global `s`-tree contraction with constant `lam` is an `s`-tree contraction on any subset
`U₀` with the same constant `lam`. -/
theorem IsTreeContractionWith.isTreeContractionOnWith {s : ℕ} {lam : ℝ} {G : (Fin s → U) → U}
    (h : IsTreeContractionWith s lam G) (U₀ : Set U) :
    IsTreeContractionOnWith s U₀ lam G :=
  ⟨h.1, h.2.1, fun x y _ _ ↦ h.2.2 x y⟩

/-- Nonnegativity of the contraction constant in `IsTreeContractionOnWith`. -/
theorem IsTreeContractionOnWith.nonneg {s : ℕ} {U₀ : Set U} {lam : ℝ} {G : (Fin s → U) → U}
    (h : IsTreeContractionOnWith s U₀ lam G) : 0 ≤ lam :=
  h.1

/-- Strict sub-unit bound `lam < 1` in `IsTreeContractionOnWith`. -/
theorem IsTreeContractionOnWith.lt_one {s : ℕ} {U₀ : Set U} {lam : ℝ} {G : (Fin s → U) → U}
    (h : IsTreeContractionOnWith s U₀ lam G) : lam < 1 :=
  h.2.1

/-- Contraction estimate on tuples in `U₀` from `IsTreeContractionOnWith`. -/
theorem IsTreeContractionOnWith.dist_le {s : ℕ} {U₀ : Set U} {lam : ℝ} {G : (Fin s → U) → U}
    (h : IsTreeContractionOnWith s U₀ lam G) {x y : Fin s → U}
    (hx : ∀ i, x i ∈ U₀) (hy : ∀ i, y i ∈ U₀) :
    dist (G x) (G y) ≤ lam * maxTupleDist x y :=
  h.2.2 x y hx hy

/-- Every `IsTreeContractionOnWith s U₀ lam G` witnesses `IsTreeContractionOn s U₀ G`. -/
theorem IsTreeContractionOnWith.isTreeContractionOn {s : ℕ} {U₀ : Set U} {lam : ℝ}
    {G : (Fin s → U) → U} (h : IsTreeContractionOnWith s U₀ lam G) :
    IsTreeContractionOn s U₀ G :=
  ⟨lam, h⟩

/-- Monotonicity of `IsTreeContractionWith` in the contraction constant when `lam ≤ lam' < 1`. -/
theorem IsTreeContractionWith.mono {s : ℕ} {lam lam' : ℝ} {G : (Fin s → U) → U}
    (h : IsTreeContractionWith s lam G) (hle : lam ≤ lam') (hlt : lam' < 1) :
    IsTreeContractionWith s lam' G :=
  ⟨h.1.trans hle, hlt, fun x y ↦
    (h.2.2 x y).trans (mul_le_mul_of_nonneg_right hle (maxTupleDist_nonneg x y))⟩

/-- Monotonicity of `IsTreeContractionOnWith` in the contraction constant when `lam ≤ lam' < 1`. -/
theorem IsTreeContractionOnWith.mono {s : ℕ} {U₀ : Set U} {lam lam' : ℝ} {G : (Fin s → U) → U}
    (h : IsTreeContractionOnWith s U₀ lam G) (hle : lam ≤ lam') (hlt : lam' < 1) :
    IsTreeContractionOnWith s U₀ lam' G :=
  ⟨h.1.trans hle, hlt, fun x y hx hy ↦
    (h.2.2 x y hx hy).trans (mul_le_mul_of_nonneg_right hle (maxTupleDist_nonneg x y))⟩

/-- Antitonicity of `IsTreeContractionOnWith` with respect to subset inclusion `U₁ ⊆ U₀`. -/
theorem IsTreeContractionOnWith.subset {s : ℕ} {U₀ U₁ : Set U} {lam : ℝ} {G : (Fin s → U) → U}
    (h : IsTreeContractionOnWith s U₀ lam G) (hsub : U₁ ⊆ U₀) :
    IsTreeContractionOnWith s U₁ lam G :=
  ⟨h.1, h.2.1, fun x y hx hy ↦ h.2.2 x y (fun i ↦ hsub (hx i)) (fun i ↦ hsub (hy i))⟩

/-- Restriction on `Set.univ` recovers global `IsTreeContractionWith`. -/
theorem isTreeContractionOnWith_univ {s : ℕ} {lam : ℝ} {G : (Fin s → U) → U} :
    IsTreeContractionOnWith s Set.univ lam G ↔ IsTreeContractionWith s lam G := by
  simp

/-- Restriction of a map `G : (Fin s → V) → V` preserving `U₀` to the subtype `U₀`. -/
def restrictTreeMap {V : Type*} {s : ℕ} {U₀ : Set V} (G : (Fin s → V) → V)
    (hG : ∀ x : Fin s → V, (∀ i, x i ∈ U₀) → G x ∈ U₀) (x : Fin s → U₀) : U₀ :=
  ⟨G (fun i ↦ (x i).1), hG (fun i ↦ (x i).1) (fun i ↦ (x i).2)⟩

/-- Defining formula for `restrictTreeMap`. -/
theorem restrictTreeMap_def {V : Type*} {s : ℕ} {U₀ : Set V} (G : (Fin s → V) → V)
    (hG : ∀ x : Fin s → V, (∀ i, x i ∈ U₀) → G x ∈ U₀) (x : Fin s → U₀) :
    restrictTreeMap G hG x = ⟨G (fun i ↦ (x i).1), hG (fun i ↦ (x i).1) (fun i ↦ (x i).2)⟩ :=
  rfl

@[simp, grind =]
theorem coe_restrictTreeMap {V : Type*} {s : ℕ} {U₀ : Set V} (G : (Fin s → V) → V)
    (hG : ∀ x : Fin s → V, (∀ i, x i ∈ U₀) → G x ∈ U₀) (x : Fin s → U₀) :
    (restrictTreeMap G hG x : V) = G (fun i ↦ (x i).1) :=
  rfl

/-- When `G` maps `U₀^s` into `U₀`, `G` is an `s`-tree contraction on `U₀` with constant `lam` if
and only if its subtype restriction `restrictTreeMap G hG` is a global `s`-tree contraction on the
metric subtype `U₀` with constant `lam`. -/
theorem isTreeContractionWith_restrictTreeMap_iff {s : ℕ} {U₀ : Set U} {lam : ℝ}
    {G : (Fin s → U) → U} (hG : ∀ x : Fin s → U, (∀ i, x i ∈ U₀) → G x ∈ U₀) :
    IsTreeContractionWith s lam (restrictTreeMap G hG) ↔ IsTreeContractionOnWith s U₀ lam G := by
  rw [isTreeContractionWith_def, isTreeContractionOnWith_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h x y hx hy
    have hxy := h (fun i ↦ ⟨x i, hx i⟩) (fun i ↦ ⟨y i, hy i⟩)
    simpa [Subtype.dist_eq] using hxy
  · intro h x y
    have hxy := h (fun i ↦ (x i).1) (fun i ↦ (y i).1) (fun i ↦ (x i).2) (fun i ↦ (y i).2)
    simpa [Subtype.dist_eq] using hxy

/-- Existential counterpart of `isTreeContractionWith_restrictTreeMap_iff`. -/
theorem isTreeContraction_restrictTreeMap_iff {s : ℕ} {U₀ : Set U} {G : (Fin s → U) → U}
    (hG : ∀ x : Fin s → U, (∀ i, x i ∈ U₀) → G x ∈ U₀) :
    IsTreeContraction s (restrictTreeMap G hG) ↔ IsTreeContractionOn s U₀ G :=
  exists_congr fun _ ↦ isTreeContractionWith_restrictTreeMap_iff hG

/-- Transport of an `α`-indexed tuple map `F : (α → V) → V` to `(Fin s → V) → V` along a bijection
`e : Fin s ≃ α`. -/
def reindexTreeMap {V α : Type*} {s : ℕ} (e : Fin s ≃ α) (F : (α → V) → V)
    (x : Fin s → V) : V :=
  F (fun a ↦ x (e.symm a))

/-- Defining formula for `reindexTreeMap`. -/
theorem reindexTreeMap_def {V α : Type*} {s : ℕ} (e : Fin s ≃ α) (F : (α → V) → V)
    (x : Fin s → V) :
    reindexTreeMap e F x = F (fun a ↦ x (e.symm a)) :=
  rfl

@[simp, grind =]
theorem reindexTreeMap_apply {V α : Type*} {s : ℕ} (e : Fin s ≃ α) (F : (α → V) → V)
    (x : Fin s → V) :
    reindexTreeMap e F x = F (fun a ↦ x (e.symm a)) :=
  rfl

/-- Characterization of `IsTreeContractionWith` for a reindexed map `F : (α → U) → U` along
`e : Fin s ≃ α`. -/
theorem isTreeContractionWith_reindexTreeMap_iff {α : Type*} {s : ℕ} (e : Fin s ≃ α)
    {lam : ℝ} {F : (α → U) → U} :
    IsTreeContractionWith s lam (reindexTreeMap e F) ↔
      0 ≤ lam ∧ lam < 1 ∧
        ∀ x y : α → U, dist (F x) (F y) ≤ lam * maxTupleDist (x ∘ e) (y ∘ e) := by
  rw [isTreeContractionWith_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h x y
    have hx : (fun a ↦ (x ∘ e) (e.symm a)) = x := by
      funext a
      simp
    have hy : (fun a ↦ (y ∘ e) (e.symm a)) = y := by
      funext a
      simp
    simpa [reindexTreeMap_def, hx, hy] using h (x ∘ e) (y ∘ e)
  · intro h x y
    have hx : (fun a ↦ x (e.symm a)) ∘ e = x := by
      funext i
      simp
    have hy : (fun a ↦ y (e.symm a)) ∘ e = y := by
      funext i
      simp
    simpa [reindexTreeMap_def, hx, hy] using h (fun a ↦ x (e.symm a)) (fun a ↦ y (e.symm a))

/-- Characterization of `IsTreeContractionOnWith` for a reindexed map `F : (α → U) → U` along
`e : Fin s ≃ α`. -/
theorem isTreeContractionOnWith_reindexTreeMap_iff {α : Type*} {s : ℕ} (e : Fin s ≃ α)
    {U₀ : Set U} {lam : ℝ} {F : (α → U) → U} :
    IsTreeContractionOnWith s U₀ lam (reindexTreeMap e F) ↔
      0 ≤ lam ∧ lam < 1 ∧
        ∀ x y : α → U, (∀ a, x a ∈ U₀) → (∀ a, y a ∈ U₀) →
          dist (F x) (F y) ≤ lam * maxTupleDist (x ∘ e) (y ∘ e) := by
  rw [isTreeContractionOnWith_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h x y hx hy
    have hxe : (fun a ↦ (x ∘ e) (e.symm a)) = x := by
      funext a
      simp
    have hye : (fun a ↦ (y ∘ e) (e.symm a)) = y := by
      funext a
      simp
    simpa [reindexTreeMap_def, hxe, hye] using
      h (x ∘ e) (y ∘ e) (fun i ↦ hx (e i)) (fun i ↦ hy (e i))
  · intro h x y hx hy
    have hxe : (fun a ↦ x (e.symm a)) ∘ e = x := by
      funext i
      simp
    have hye : (fun a ↦ y (e.symm a)) ∘ e = y := by
      funext i
      simp
    simpa [reindexTreeMap_def, hxe, hye] using
      h (fun a ↦ x (e.symm a)) (fun a ↦ y (e.symm a))
        (fun a ↦ hx (e.symm a)) (fun a ↦ hy (e.symm a))

/-- Finset-indexed contraction bound obtained by transporting `IsTreeContractionOnWith` along a
bijection `e : Fin s ≃ S` onto `S : Finset β`. -/
theorem IsTreeContractionOnWith.dist_finset_le {β : Type*} {S : Finset β} {s : ℕ}
    (e : Fin s ≃ S) {U₀ : Set U} {lam : ℝ} {F : (S → U) → U}
    (h : IsTreeContractionOnWith s U₀ lam (reindexTreeMap e F))
    {m₁ m₂ : β → U} (hm₁ : ∀ c ∈ S, m₁ c ∈ U₀) (hm₂ : ∀ c ∈ S, m₂ c ∈ U₀) :
    dist (F (fun c ↦ m₁ c.1)) (F (fun c ↦ m₂ c.1)) ≤
      lam * ((S.sup (fun c ↦ (⟨dist (m₁ c) (m₂ c), dist_nonneg⟩ : NNReal)) : NNReal) : ℝ) := by
  have hbound :=
    ((isTreeContractionOnWith_reindexTreeMap_iff e).mp h).2.2
      (fun c ↦ m₁ c.1) (fun c ↦ m₂ c.1) (fun c ↦ hm₁ c.1 c.2) (fun c ↦ hm₂ c.1 c.2)
  rwa [← maxTupleDist_comp_finsetEquiv e m₁ m₂]

end TreeContraction

/-! ### Depth-`n` Inhomogeneous Tree Composition -/

section TreeComposition

/-- Zero-indexed child address `(j, r) ↦ j * s + r` mapping the `r$-th` child of vertex
`j ∈ Fin (s ^ i)` at level `i` to its index in `Fin (s ^ (i + 1))` at level `i + 1`. -/
def treeCompChildIdx {s i : ℕ} (j : Fin (s ^ i)) (r : Fin s) : Fin (s ^ (i + 1)) :=
  ⟨j.val * s + r.val, by
    calc
      j.val * s + r.val < j.val * s + s := Nat.add_lt_add_left r.isLt _
      _ = (j.val + 1) * s := (Nat.succ_mul j.val s).symm
      _ ≤ s ^ i * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt j.isLt)
      _ = s ^ (i + 1) := (pow_succ s i).symm⟩

/-- Defining formula for `treeCompChildIdx`. -/
theorem treeCompChildIdx_def {s i : ℕ} (j : Fin (s ^ i)) (r : Fin s) :
    (treeCompChildIdx j r).val = j.val * s + r.val :=
  rfl

@[simp, grind =]
theorem val_treeCompChildIdx {s i : ℕ} (j : Fin (s ^ i)) (r : Fin s) :
    (treeCompChildIdx j r).val = j.val * s + r.val :=
  rfl

/-- Depth-`n` recursive tree evaluation `X^{(n, i)}` at level `i ≤ n` of a tree-indexed family of
maps `Gseq : ∀ i : ℕ, Fin (s ^ i) → ((Fin s → U) → U)` starting from boundary data
`u : Fin (s ^ n) → U` at depth `n`. -/
def treeCompLevel {U : Type*} {s : ℕ}
    (Gseq : ∀ i : ℕ, Fin (s ^ i) → ((Fin s → U) → U))
    (n : ℕ) (u : Fin (s ^ n) → U) (i : ℕ) (hi : i ≤ n) (j : Fin (s ^ i)) : U :=
  if h : i = n then
    u (h ▸ j)
  else
    Gseq i j (fun r : Fin s ↦
      treeCompLevel Gseq n u (i + 1) (Nat.lt_of_le_of_ne hi h) (treeCompChildIdx j r))
termination_by n - i
decreasing_by omega

/-- Boundary condition `X^{(n, n)}_j = u_j` for `treeCompLevel` at terminal depth `n`. -/
@[simp, grind =]
theorem treeCompLevel_self {U : Type*} {s : ℕ}
    (Gseq : ∀ i : ℕ, Fin (s ^ i) → ((Fin s → U) → U))
    (n : ℕ) (u : Fin (s ^ n) → U) (hi : n ≤ n) (j : Fin (s ^ n)) :
    treeCompLevel Gseq n u n hi j = u j := by
  rw [treeCompLevel]
  simp

/-- Recursive step for `treeCompLevel` at any strict interior depth `i < n`:
vertex `j` at level `i` applies `Gseq i j` to its `s` children at level `i + 1`. -/
theorem treeCompLevel_of_lt {U : Type*} {s : ℕ}
    (Gseq : ∀ i : ℕ, Fin (s ^ i) → ((Fin s → U) → U))
    (n : ℕ) (u : Fin (s ^ n) → U) {i : ℕ} (hi : i < n) (j : Fin (s ^ i)) :
    treeCompLevel Gseq n u i hi.le j =
      Gseq i j (fun r : Fin s ↦ treeCompLevel Gseq n u (i + 1) hi (treeCompChildIdx j r)) := by
  rw [treeCompLevel]
  simp [Nat.ne_of_lt hi]

/-- Root output `x_n := X^{(n, 0)}_0` of the depth-`n` inhomogeneous tree composition with boundary
data `u : Fin (s ^ n) → U` (well-defined for all `s : ℕ` since `s ^ 0 = 1`). -/
def treeCompOutput {U : Type*} {s : ℕ}
    (Gseq : ∀ i : ℕ, Fin (s ^ i) → ((Fin s → U) → U))
    (n : ℕ) (u : Fin (s ^ n) → U) : U :=
  treeCompLevel Gseq n u 0 (Nat.zero_le n) ⟨0, Nat.zero_lt_one⟩

/-- Defining formula for `treeCompOutput`. -/
theorem treeCompOutput_def {U : Type*} {s : ℕ}
    (Gseq : ∀ i : ℕ, Fin (s ^ i) → ((Fin s → U) → U))
    (n : ℕ) (u : Fin (s ^ n) → U) :
    treeCompOutput Gseq n u =
      treeCompLevel Gseq n u 0 (Nat.zero_le n) ⟨0, Nat.zero_lt_one⟩ :=
  rfl

@[simp, grind =]
theorem treeCompOutput_zero {U : Type*} {s : ℕ}
    (Gseq : ∀ i : ℕ, Fin (s ^ i) → ((Fin s → U) → U))
    (u : Fin (s ^ 0) → U) :
    treeCompOutput Gseq 0 u = u ⟨0, Nat.zero_lt_one⟩ := by
  rw [treeCompOutput_def]
  exact treeCompLevel_self Gseq 0 u (Nat.zero_le 0) ⟨0, Nat.zero_lt_one⟩

end TreeComposition

end Papers.arxiv_2608_14802
