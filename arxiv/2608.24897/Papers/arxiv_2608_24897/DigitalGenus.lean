module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristiano G. Sabiu, "Exact topology of
   conservative multiplicative cascades: An ultrametric transfer-operator genus",
   arXiv:2608.24897 (v1), https://arxiv.org/abs/2608.24897. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.EulerCharacteristic
public import PaperLib.Combinatorics.Grid.EulerComplex
public import Papers.arxiv_2608_24897.GridUltrametric
public import Papers.arxiv_2608_24897.Model
public import Papers.arxiv_2608_24897.PrefixExpectations
public import Papers.arxiv_2608_24897.TransferOperator

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Exact Digital Genus of 2D Conservative Multiplicative Cascades

Formalizes Sections III and IV (, , and
) of `arXiv:2608.24897v1` under standard Lean axioms:

1. Cubical Euler identity and `2 × 2` window additivity (`cubicalEuler_eq_one`,
   `sum_localWindowEuler_eq_cubicalEuler`).
2. Excursion set, `x`–`y` symmetry (`horizPairProb_eq_vertPairProb`), `(N - 1)/N` finite-grid
   boundary expansion with `4 / b^j` convergence bound (`integral_cubicalEuler_excursionSet_div`,
   `tendsto_integral_cubicalEuler_excursionSet_sub_eulerDensity`).
3. Density-space closure (`eulerDensity_eq_density`) and Result 1 (`exact_digital_genus`).
4. Atom-free step-function flatness (`excursionSet_eq_of_disjoint_logLaw_support`,
   `eulerDensity_eq_of_disjoint_logLaw_support`) and the Fig. 3 benchmark (`digitalBenchWeights`).

## Source correspondence

- `paper1_letter.tex`:
  - Sec. III.A (, `\eqref{eq:cubchi}`): `cubicalEuler`, `cubicalEuler_eq_one`,
    `localWindowEuler`, `sum_localWindowEuler_eq_cubicalEuler`, `eulerDensity`.
  - Sec. III.B & Result 1: `horizPairProb_eq_vertPairProb`,
    `integral_cubicalEuler_excursionSet_div`,
    `tendsto_integral_cubicalEuler_excursionSet_sub_eulerDensity`, `exact_digital_genus`.
  - Sec. IV:
    `excursionSet_eq_of_disjoint_logLaw_support`, `eulerDensity_eq_of_disjoint_logLaw_support`,
    `digitalBenchWeights`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24897

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Topology

section CubicalEuler

/-- Signed cubical Euler characteristic `V - E_H - E_V + F` on `Fin (M + 1) × Fin (N + 1)`. -/
def cubicalEuler {M N : ℕ} (A : Finset (Fin (M + 1) × Fin (N + 1))) : ℤ :=
  (A.card : ℤ) - ((Combinatorics.Grid.gridHorizAdj A).card : ℤ) -
    ((Combinatorics.Grid.gridVertAdj A).card : ℤ) + ((Combinatorics.Grid.gridSquares A).card : ℤ)

lemma cubicalEuler_def {M N : ℕ} (A : Finset (Fin (M + 1) × Fin (N + 1))) :
    cubicalEuler A = (A.card : ℤ) - ((Combinatorics.Grid.gridHorizAdj A).card : ℤ) -
      ((Combinatorics.Grid.gridVertAdj A).card : ℤ) +
      ((Combinatorics.Grid.gridSquares A).card : ℤ) := by unfold cubicalEuler; rfl

/-- Connection to `Combinatorics.Grid.intCast_grid_euler_characteristic`: `cubicalEuler A = 1`
for any nonempty four-connected interior digital set `A` with four-connected complement. -/
theorem cubicalEuler_eq_one {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {A : Finset (Fin (M + 1) × Fin (N + 1))} {p₀ : Fin (M + 1) × Fin (N + 1)} (hp₀ : p₀ ∈ A)
    (hBorder : ∀ p ∈ A, 0 < p.1.1 ∧ p.1.1 < M ∧ 0 < p.2.1 ∧ p.2.1 < N)
    (hConn : ∀ p ∈ A, Relation.ReflTransGen
      (fun u v ↦ u ∈ A ∧ v ∈ A ∧ Combinatorics.Grid.IsGridAdj4 u v) p₀ p)
    (hConnCompl : ∀ p ∉ A, Relation.ReflTransGen
      (fun u v ↦ u ∉ A ∧ v ∉ A ∧ Combinatorics.Grid.IsGridAdj4 u v) (0, 0) p) :
    cubicalEuler A = 1 := by
  have h := Combinatorics.Grid.intCast_grid_euler_characteristic
    hM hN hp₀ hBorder hConn hConnCompl
  rw [cubicalEuler_def]; omega

/-- Local `2 × 2` pixel-window Euler contribution at `q : Fin M × Fin N`. -/
def localWindowEuler {M N : ℕ} (A : Finset (Fin (M + 1) × Fin (N + 1)))
    (q : Fin M × Fin N) : ℝ :=
  (1 / 4 : ℝ) * ((if (q.1.castSucc, q.2.castSucc) ∈ A then 1 else 0) +
      (if (q.1.succ, q.2.castSucc) ∈ A then 1 else 0) +
      (if (q.1.castSucc, q.2.succ) ∈ A then 1 else 0) +
      (if (q.1.succ, q.2.succ) ∈ A then 1 else 0)) -
    (1 / 2 : ℝ) * ((if (q.1, q.2.castSucc) ∈ Combinatorics.Grid.gridHorizAdj A then 1 else 0) +
      (if (q.1, q.2.succ) ∈ Combinatorics.Grid.gridHorizAdj A then 1 else 0)) -
    (1 / 2 : ℝ) * ((if (q.1.castSucc, q.2) ∈ Combinatorics.Grid.gridVertAdj A then 1 else 0) +
      (if (q.1.succ, q.2) ∈ Combinatorics.Grid.gridVertAdj A then 1 else 0)) +
    (if q ∈ Combinatorics.Grid.gridSquares A then 1 else 0)

lemma localWindowEuler_def {M N : ℕ} (A : Finset (Fin (M + 1) × Fin (N + 1)))
    (q : Fin M × Fin N) :
    localWindowEuler A q =
      (1 / 4 : ℝ) * ((if (q.1.castSucc, q.2.castSucc) ∈ A then 1 else 0) +
          (if (q.1.succ, q.2.castSucc) ∈ A then 1 else 0) +
          (if (q.1.castSucc, q.2.succ) ∈ A then 1 else 0) +
          (if (q.1.succ, q.2.succ) ∈ A then 1 else 0)) -
        (1 / 2 : ℝ) * ((if (q.1, q.2.castSucc) ∈ Combinatorics.Grid.gridHorizAdj A then 1 else 0)
          + (if (q.1, q.2.succ) ∈ Combinatorics.Grid.gridHorizAdj A then 1 else 0)) -
        (1 / 2 : ℝ) * ((if (q.1.castSucc, q.2) ∈ Combinatorics.Grid.gridVertAdj A then 1 else 0) +
          (if (q.1.succ, q.2) ∈ Combinatorics.Grid.gridVertAdj A then 1 else 0)) +
        (if q ∈ Combinatorics.Grid.gridSquares A then 1 else 0) := by unfold localWindowEuler; rfl

private lemma sum_prod_boole_lift {M₁ M₂ N₁ N₂ : ℕ}
    (s : Finset (Fin M₂ × Fin N₂)) (sx : Fin M₁ → Fin M₂) (sy : Fin N₁ → Fin N₂)
    (hsx : ∀ g : Fin M₂ → ℝ, (∀ x, (∀ y, (x, y) ∉ s) → g x = 0) →
      ∑ i : Fin M₁, g (sx i) = ∑ x : Fin M₂, g x)
    (hsy : ∀ x : Fin M₂, ∑ j : Fin N₁, (if (x, sy j) ∈ s then (1 : ℝ) else 0) =
      ∑ y : Fin N₂, if (x, y) ∈ s then 1 else 0) :
    (∑ q : Fin M₁ × Fin N₁, if (sx q.1, sy q.2) ∈ s then (1 : ℝ) else 0) = (s.card : ℝ) := by
  classical
  rw [Fintype.sum_prod_type]; simp_rw [hsy]
  rw [hsx _ fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hx y),
    ← Fintype.sum_prod_type (f := fun p : Fin M₂ × Fin N₂ ↦ if p ∈ s then (1 : ℝ) else 0),
    Finset.sum_boole, Finset.filter_univ_mem]

/-- Exact `2 × 2` pixel-window additivity on interior digital sets. -/
theorem sum_localWindowEuler_eq_cubicalEuler {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))}
    (hBorder : ∀ p ∈ A, 0 < p.1.1 ∧ p.1.1 < M ∧ 0 < p.2.1 ∧ p.2.1 < N) :
    ∑ q : Fin M × Fin N, localWindowEuler A q = (cubicalEuler A : ℝ) := by
  have hx0 (y) : ((0 : Fin (M + 1)), y) ∉ A := fun h ↦ Nat.lt_irrefl 0 (hBorder _ h).1
  have hxM (y) : (Fin.last M, y) ∉ A := fun h ↦ Nat.lt_irrefl M (hBorder _ h).2.1
  have hy0 (x) : (x, (0 : Fin (N + 1))) ∉ A := fun h ↦ Nat.lt_irrefl 0 (hBorder _ h).2.2.1
  have hyN (x) : (x, Fin.last N) ∉ A := fun h ↦ Nat.lt_irrefl N (hBorder _ h).2.2.2
  have hcs {K : ℕ} (g : Fin (K + 1) → ℝ) (h : g (Fin.last K) = 0) :
      ∑ i : Fin K, g i.castSucc = ∑ x : Fin (K + 1), g x := by rw [Fin.sum_univ_castSucc, h]; simp
  have hsu {K : ℕ} (g : Fin (K + 1) → ℝ) (h : g 0 = 0) :
      ∑ i : Fin K, g i.succ = ∑ x : Fin (K + 1), g x := by rw [Fin.sum_univ_succ, h]; simp
  have hcsy (x) : ∑ j : Fin N, (if (x, j.castSucc) ∈ A then (1 : ℝ) else 0) =
      ∑ y : Fin (N + 1), if (x, y) ∈ A then 1 else 0 :=
    hcs (fun y ↦ if (x, y) ∈ A then 1 else 0) (ite_eq_right_iff.mpr fun h ↦ absurd h (hyN x))
  have hsy (x) : ∑ j : Fin N, (if (x, j.succ) ∈ A then (1 : ℝ) else 0) =
      ∑ y : Fin (N + 1), if (x, y) ∈ A then 1 else 0 :=
    hsu (fun y ↦ if (x, y) ∈ A then 1 else 0) (ite_eq_right_iff.mpr fun h ↦ absurd h (hy0 x))
  have hA00 := sum_prod_boole_lift A Fin.castSucc Fin.castSucc (fun g h ↦ hcs g (h _ hxM)) hcsy
  have hA10 := sum_prod_boole_lift A Fin.succ Fin.castSucc (fun g h ↦ hsu g (h _ hx0)) hcsy
  have hA01 := sum_prod_boole_lift A Fin.castSucc Fin.succ (fun g h ↦ hcs g (h _ hxM)) hsy
  have hA11 := sum_prod_boole_lift A Fin.succ Fin.succ (fun g h ↦ hsu g (h _ hx0)) hsy
  have hH0 := sum_prod_boole_lift (Combinatorics.Grid.gridHorizAdj A) id Fin.castSucc
    (fun _ _ ↦ rfl) fun i ↦ hcs (fun y ↦ if (i, y) ∈ Combinatorics.Grid.gridHorizAdj A then 1
      else 0) (ite_eq_right_iff.mpr fun h ↦
        absurd (Combinatorics.Grid.mem_gridHorizAdj.mp h).1 (hyN i.castSucc))
  have hH1 := sum_prod_boole_lift (Combinatorics.Grid.gridHorizAdj A) id Fin.succ
    (fun _ _ ↦ rfl) fun i ↦ hsu (fun y ↦ if (i, y) ∈ Combinatorics.Grid.gridHorizAdj A then 1
      else 0) (ite_eq_right_iff.mpr fun h ↦
        absurd (Combinatorics.Grid.mem_gridHorizAdj.mp h).1 (hy0 i.castSucc))
  have hV0 := sum_prod_boole_lift (Combinatorics.Grid.gridVertAdj A) Fin.castSucc id
    (fun g h ↦ hcs g (h _ fun j h' ↦ hxM _ (Combinatorics.Grid.mem_gridVertAdj.mp h').1))
    (fun _ ↦ rfl)
  have hV1 := sum_prod_boole_lift (Combinatorics.Grid.gridVertAdj A) Fin.succ id
    (fun g h ↦ hsu g (h _ fun j h' ↦ hx0 _ (Combinatorics.Grid.mem_gridVertAdj.mp h').1))
    (fun _ ↦ rfl)
  simp only [localWindowEuler_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  dsimp only [id_eq] at hH0 hH1 hV0 hV1
  rw [hA00, hA10, hA01, hA11, hH0, hH1, hV0, hV1, Finset.sum_boole, Finset.filter_univ_mem,
    cubicalEuler_def]; push_cast; ring

end CubicalEuler

section ExcursionAndResult1

/-- Canonical identification `Fin ((b ^ j - 1) + 1) ≃ Fin (b ^ j)` for `b ≠ 0`. -/
def gridFinEquiv (b j : ℕ) [NeZero b] : Fin ((b ^ j - 1) + 1) ≃ Fin (b ^ j) :=
  finCongr (Nat.sub_add_cancel (Nat.one_le_pow j b (NeZero.pos b)))

@[simp]
lemma val_gridFinEquiv {b j : ℕ} [NeZero b] (x : Fin ((b ^ j - 1) + 1)) :
    (gridFinEquiv b j x).1 = x.1 := by unfold gridFinEquiv; rfl

@[simp]
lemma val_gridFinEquiv_symm {b j : ℕ} [NeZero b] (x : Fin (b ^ j)) :
    ((gridFinEquiv b j).symm x).1 = x.1 := by unfold gridFinEquiv; rfl

/-- Normalized level-`j` cell density at grid coordinate `q : Fin (b ^ j) × Fin (b ^ j)`. -/
def cellDensity2D {b : ℕ} [NeZero b] (p : Fin b × Fin b → ℝ) (j : ℕ)
    (q : Fin (b ^ j) × Fin (b ^ j))
    (ω : List (Fin b × Fin b) → Equiv.Perm (Fin b × Fin b)) : ℝ :=
  cascadeDensity p j (grid2DWordEquiv b j q) ω

lemma cellDensity2D_def {b : ℕ} [NeZero b] (p : Fin b × Fin b → ℝ) (j : ℕ)
    (q : Fin (b ^ j) × Fin (b ^ j))
    (ω : List (Fin b × Fin b) → Equiv.Perm (Fin b × Fin b)) :
    cellDensity2D p j q ω = cascadeDensity p j (grid2DWordEquiv b j q) ω := by
  unfold cellDensity2D; rfl

/-- Level-`j` excursion set `{q : ρ(q) > ν}` on the `b ^ j × b ^ j` grid. -/
def excursionSet (b : ℕ) [NeZero b] (p : Fin b × Fin b → ℝ) (j : ℕ) (ν : ℝ)
    (ω : List (Fin b × Fin b) → Equiv.Perm (Fin b × Fin b)) :
    Finset (Fin ((b ^ j - 1) + 1) × Fin ((b ^ j - 1) + 1)) :=
  Finset.univ.filter fun q ↦ ν < cellDensity2D p j (gridFinEquiv b j q.1, gridFinEquiv b j q.2) ω

lemma excursionSet_def (b : ℕ) [NeZero b] (p : Fin b × Fin b → ℝ) (j : ℕ) (ν : ℝ)
    (ω : List (Fin b × Fin b) → Equiv.Perm (Fin b × Fin b)) :
    excursionSet b p j ν ω = Finset.univ.filter fun q ↦
      ν < cellDensity2D p j (gridFinEquiv b j q.1, gridFinEquiv b j q.2) ω := by
  unfold excursionSet; rfl

@[simp]
lemma mem_excursionSet {b : ℕ} [NeZero b] {p : Fin b × Fin b → ℝ} {j : ℕ} {ν : ℝ}
    {ω : List (Fin b × Fin b) → Equiv.Perm (Fin b × Fin b)}
    {q : Fin ((b ^ j - 1) + 1) × Fin ((b ^ j - 1) + 1)} :
    q ∈ excursionSet b p j ν ω ↔
      ν < cellDensity2D p j (gridFinEquiv b j q.1, gridFinEquiv b j q.2) ω := by
  simp [excursionSet_def]

/-- Expected single-cell exceedance probability `p_1(ν)`. -/
def oneCellProb (b : ℕ) [NeZero b] [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (j : ℕ) (ν : ℝ) : ℝ :=
  ((b ^ j * b ^ j : ℕ) : ℝ)⁻¹ *
    ∫ ω, ((excursionSet b p j ν ω).card : ℝ) ∂(cascadePermMeasure (Fin b × Fin b))

/-- Expected horizontal adjacent-pair exceedance probability `p_{Eh}(ν)`. -/
def horizPairProb (b : ℕ) [NeZero b] [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (j : ℕ) (ν : ℝ) : ℝ :=
  (((b ^ j - 1) * b ^ j : ℕ) : ℝ)⁻¹ *
    ∫ ω, ((Combinatorics.Grid.gridHorizAdj (excursionSet b p j ν ω)).card : ℝ)
      ∂(cascadePermMeasure (Fin b × Fin b))

/-- Expected vertical adjacent-pair exceedance probability `p_{Ev}(ν)`. -/
def vertPairProb (b : ℕ) [NeZero b] [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (j : ℕ) (ν : ℝ) : ℝ :=
  ((b ^ j * (b ^ j - 1) : ℕ) : ℝ)⁻¹ *
    ∫ ω, ((Combinatorics.Grid.gridVertAdj (excursionSet b p j ν ω)).card : ℝ)
      ∂(cascadePermMeasure (Fin b × Fin b))

/-- Expected `2 × 2` plaquette exceedance probability `p_F(ν)`. -/
def plaquetteProb (b : ℕ) [NeZero b] [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (j : ℕ) (ν : ℝ) : ℝ :=
  (((b ^ j - 1) * (b ^ j - 1) : ℕ) : ℝ)⁻¹ *
    ∫ ω, ((Combinatorics.Grid.gridSquares (excursionSet b p j ν ω)).card : ℝ)
      ∂(cascadePermMeasure (Fin b × Fin b))

/-- Bulk cubical Euler density `χ_j(ν) / A = p_1 - p_{Eh} - p_{Ev} + p_F`. -/
def eulerDensity (b : ℕ) [NeZero b] [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (j : ℕ) (ν : ℝ) : ℝ :=
  oneCellProb b p j ν - horizPairProb b p j ν - vertPairProb b p j ν + plaquetteProb b p j ν

lemma eulerDensity_def (b : ℕ) [NeZero b] [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (j : ℕ) (ν : ℝ) :
    eulerDensity b p j ν =
      oneCellProb b p j ν - horizPairProb b p j ν - vertPairProb b p j ν +
        plaquetteProb b p j ν := by
  unfold eulerDensity; rfl

private def prefixExcursionSet (b : ℕ) [NeZero b] (p : Fin b × Fin b → ℝ) (j : ℕ) (ν : ℝ)
    (τ : PrefixIdx (Fin b × Fin b) j → Equiv.Perm (Fin b × Fin b)) :
    Finset (Fin ((b ^ j - 1) + 1) × Fin ((b ^ j - 1) + 1)) :=
  Finset.univ.filter fun q ↦
    ν < prefixDensity p j (grid2DWordEquiv b j (gridFinEquiv b j q.1, gridFinEquiv b j q.2)) τ

private lemma excursionSet_eq_prefixExcursionSet (b : ℕ) [NeZero b] (p : Fin b × Fin b → ℝ)
    (j : ℕ) (ν : ℝ) (ω : List (Fin b × Fin b) → Equiv.Perm (Fin b × Fin b)) :
    excursionSet b p j ν ω = prefixExcursionSet b p j ν (prefixProj j ω) := by
  ext q
  simp only [mem_excursionSet, prefixExcursionSet, Finset.mem_filter, Finset.mem_univ,
    true_and, cellDensity2D_def, cascadeDensity_eq_prefixDensity]

private lemma card_finset_eq_sum_test {α ι : Type*} [Fintype ι]
    (s : Finset α) (e : α ≃ ι) (g : ι → ℝ)
    (hg : ∀ x : ι, (e.symm x ∈ s → g x = 1) ∧ (e.symm x ∉ s → g x = 0)) :
    (s.card : ℝ) = ∑ x : ι, g x := by
  classical
  have hs : (s.card : ℝ) = (Finset.filter (fun x : ι ↦ e.symm x ∈ s) Finset.univ).card :=
    congrArg Nat.cast (Finset.card_bij (fun a _ ↦ e a)
      (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      fun b hb ↦ ⟨e.symm b, (Finset.mem_filter.mp hb).2, e.apply_symm_apply b⟩)
  rw [hs, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : e.symm x ∈ s
  · simp [hx, (hg x).1 hx]
  · simp [hx, (hg x).2 hx]

private lemma card_excursionSet_eq_sum {b : ℕ} [NeZero b] (p : Fin b × Fin b → ℝ) (j : ℕ)
    (ν : ℝ) (ω : List (Fin b × Fin b) → Equiv.Perm (Fin b × Fin b)) :
    ((excursionSet b p j ν ω).card : ℝ) =
      ∑ q : Fin (b ^ j) × Fin (b ^ j), densityThresholdTest ν (cellDensity2D p j q ω) :=
  card_finset_eq_sum_test _ (Equiv.prodCongr (gridFinEquiv b j) (gridFinEquiv b j)) _ fun q ↦ by
    have hm : (Equiv.prodCongr (gridFinEquiv b j) (gridFinEquiv b j)).symm q ∈
        excursionSet b p j ν ω ↔ ν < cellDensity2D p j q ω := by simp [mem_excursionSet]
    rw [hm, densityThresholdTest_def]
    exact ⟨fun h ↦ ite_eq_left_iff.mpr fun nh ↦ absurd h nh,
      fun h ↦ ite_eq_right_iff.mpr fun ph ↦ absurd ph h⟩

private lemma card_gridHorizAdj_excursionSet_eq_sum {b : ℕ} [NeZero b] (p : Fin b × Fin b → ℝ)
    (j : ℕ) (ν : ℝ) (ω : List (Fin b × Fin b) → Equiv.Perm (Fin b × Fin b)) :
    ((Combinatorics.Grid.gridHorizAdj (excursionSet b p j ν ω)).card : ℝ) =
      ∑ e : Fin (b ^ j - 1) × Fin (b ^ j),
        densityThresholdTest ν (cellDensity2D p j (adjLeft b j e.1, e.2) ω) *
          densityThresholdTest ν (cellDensity2D p j (adjRight b j e.1, e.2) ω) :=
  card_finset_eq_sum_test _ (Equiv.prodCongr (Equiv.refl _) (gridFinEquiv b j)) _ fun e ↦ by
    have hl : gridFinEquiv b j e.1.castSucc = adjLeft b j e.1 := Fin.ext (by simp)
    have hr : gridFinEquiv b j e.1.succ = adjRight b j e.1 := Fin.ext (by simp)
    have hm : (Equiv.prodCongr (Equiv.refl _) (gridFinEquiv b j)).symm e ∈
        Combinatorics.Grid.gridHorizAdj (excursionSet b p j ν ω) ↔
        ν < cellDensity2D p j (adjLeft b j e.1, e.2) ω ∧
          ν < cellDensity2D p j (adjRight b j e.1, e.2) ω := by
      simp [Combinatorics.Grid.mem_gridHorizAdj, hl, hr]
    rw [hm, densityThresholdTest_def, densityThresholdTest_def]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ by
        rw [ite_eq_left_iff.mpr fun nh ↦ absurd h₁ nh,
          ite_eq_left_iff.mpr fun nh ↦ absurd h₂ nh, mul_one],
      fun h ↦ by rcases not_and_or.mp h with h | h <;> simp [h]⟩

private lemma card_gridVertAdj_excursionSet_eq_sum {b : ℕ} [NeZero b] (p : Fin b × Fin b → ℝ)
    (j : ℕ) (ν : ℝ) (ω : List (Fin b × Fin b) → Equiv.Perm (Fin b × Fin b)) :
    ((Combinatorics.Grid.gridVertAdj (excursionSet b p j ν ω)).card : ℝ) =
      ∑ e : Fin (b ^ j) × Fin (b ^ j - 1),
        densityThresholdTest ν (cellDensity2D p j (e.1, adjLeft b j e.2) ω) *
          densityThresholdTest ν (cellDensity2D p j (e.1, adjRight b j e.2) ω) :=
  card_finset_eq_sum_test _ (Equiv.prodCongr (gridFinEquiv b j) (Equiv.refl _)) _ fun e ↦ by
    have hl : gridFinEquiv b j e.2.castSucc = adjLeft b j e.2 := Fin.ext (by simp)
    have hr : gridFinEquiv b j e.2.succ = adjRight b j e.2 := Fin.ext (by simp)
    have hm : (Equiv.prodCongr (gridFinEquiv b j) (Equiv.refl _)).symm e ∈
        Combinatorics.Grid.gridVertAdj (excursionSet b p j ν ω) ↔
        ν < cellDensity2D p j (e.1, adjLeft b j e.2) ω ∧
          ν < cellDensity2D p j (e.1, adjRight b j e.2) ω := by
      simp [Combinatorics.Grid.mem_gridVertAdj, hl, hr]
    rw [hm, densityThresholdTest_def, densityThresholdTest_def]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ by
        rw [ite_eq_left_iff.mpr fun nh ↦ absurd h₁ nh,
          ite_eq_left_iff.mpr fun nh ↦ absurd h₂ nh, mul_one],
      fun h ↦ by rcases not_and_or.mp h with h | h <;> simp [h]⟩

private lemma card_gridSquares_excursionSet_eq_sum {b : ℕ} [NeZero b] (p : Fin b × Fin b → ℝ)
    (j : ℕ) (ν : ℝ) (ω : List (Fin b × Fin b) → Equiv.Perm (Fin b × Fin b)) :
    ((Combinatorics.Grid.gridSquares (excursionSet b p j ν ω)).card : ℝ) =
      ∑ c : Fin (b ^ j - 1) × Fin (b ^ j - 1), ∏ δ : Fin 2 × Fin 2,
        densityThresholdTest ν (cellDensity2D p j (plaquetteCell b j c δ) ω) :=
  card_finset_eq_sum_test _ (Equiv.refl _) _ fun c ↦ by
    have h00 : (gridFinEquiv b j c.1.castSucc, gridFinEquiv b j c.2.castSucc) =
        plaquetteCell b j c (0, 0) := Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
    have h10 : (gridFinEquiv b j c.1.succ, gridFinEquiv b j c.2.castSucc) =
        plaquetteCell b j c (1, 0) := Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
    have h01 : (gridFinEquiv b j c.1.castSucc, gridFinEquiv b j c.2.succ) =
        plaquetteCell b j c (0, 1) := Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
    have h11 : (gridFinEquiv b j c.1.succ, gridFinEquiv b j c.2.succ) =
        plaquetteCell b j c (1, 1) := Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
    have hm : (Equiv.refl _).symm c ∈ Combinatorics.Grid.gridSquares (excursionSet b p j ν ω) ↔
        ∀ δ : Fin 2 × Fin 2, ν < cellDensity2D p j (plaquetteCell b j c δ) ω := by
      simp only [Equiv.refl_symm, Equiv.refl_apply, Combinatorics.Grid.mem_gridSquares,
        mem_excursionSet]
      rw [h00, h10, h01, h11]
      exact ⟨fun ⟨ha, hb, hc, hd⟩ ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> assumption,
        fun h ↦ ⟨h (0, 0), h (1, 0), h (0, 1), h (1, 1)⟩⟩
    rw [hm]
    refine ⟨fun h ↦ Finset.prod_eq_one fun δ _ ↦ by simp [densityThresholdTest_def, h δ],
      fun h ↦ ?_⟩
    rcases not_forall.mp h with ⟨δ₀, hδ₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ δ₀) (by simp [densityThresholdTest_def, hδ₀])

private lemma integrable_cellProdThreshold {b : ℕ} [NeZero b]
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (j : ℕ) (ν : ℝ) {γ : Type*} [Fintype γ]
    (q : γ → Fin (b ^ j) × Fin (b ^ j)) :
    Integrable (fun ω ↦ ∏ δ : γ, densityThresholdTest ν (cellDensity2D p j (q δ) ω))
      (cascadePermMeasure (Fin b × Fin b)) := by
  simp_rw [cellDensity2D_def, cascadeDensity_eq_prefixDensity]
  exact integrable_comp_prefixProj (β := Fin b × Fin b) j fun τ ↦
    ∏ δ : γ, densityThresholdTest ν (prefixDensity p j (grid2DWordEquiv b j (q δ)) τ)

private lemma horizPairProb_eq_avg {b : ℕ} [NeZero b]
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (j : ℕ) (ν : ℝ) :
    horizPairProb b p j ν = (((b ^ j - 1) * b ^ j : ℕ) : ℝ)⁻¹ *
      ∑ e : Fin (b ^ j - 1) × Fin (b ^ j),
        ∫ ω, densityThresholdTest ν (cellDensity2D p j (adjLeft b j e.1, e.2) ω) *
          densityThresholdTest ν (cellDensity2D p j (adjRight b j e.1, e.2) ω)
          ∂(cascadePermMeasure (Fin b × Fin b)) := by
  rw [horizPairProb]; simp_rw [card_gridHorizAdj_excursionSet_eq_sum]
  exact congrArg (_ * ·) (integral_finsetSum _ fun e _ ↦ by
    simpa [Fin.prod_univ_two] using
      integrable_cellProdThreshold p j ν ![ (adjLeft b j e.1, e.2), (adjRight b j e.1, e.2) ])

private lemma vertPairProb_eq_avg {b : ℕ} [NeZero b]
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (j : ℕ) (ν : ℝ) :
    vertPairProb b p j ν = ((b ^ j * (b ^ j - 1) : ℕ) : ℝ)⁻¹ *
      ∑ e : Fin (b ^ j) × Fin (b ^ j - 1),
        ∫ ω, densityThresholdTest ν (cellDensity2D p j (e.1, adjLeft b j e.2) ω) *
          densityThresholdTest ν (cellDensity2D p j (e.1, adjRight b j e.2) ω)
          ∂(cascadePermMeasure (Fin b × Fin b)) := by
  rw [vertPairProb]; simp_rw [card_gridVertAdj_excursionSet_eq_sum]
  exact congrArg (_ * ·) (integral_finsetSum _ fun e _ ↦ by
    simpa [Fin.prod_univ_two] using
      integrable_cellProdThreshold p j ν ![ (e.1, adjLeft b j e.2), (e.1, adjRight b j e.2) ])

/-- Exact `x`–`y` cascade symmetry `p_{Eh}(ν) = p_{Ev}(ν)` for EVERY weight vector `p`. -/
theorem horizPairProb_eq_vertPairProb (b : ℕ) [NeZero b]
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (j : ℕ) (ν : ℝ) :
    horizPairProb b p j ν = vertPairProb b p j ν := by
  let β := Fin b × Fin b
  let swapE : Equiv.Perm β := Equiv.prodComm (Fin b) (Fin b)
  have hss : swapBranch (b := b) ∘ swapBranch = id := funext swapBranch_swapBranch
  have hse : swapE * swapE = 1 := Equiv.ext fun _ ↦ rfl
  let Φ : (PrefixIdx β j → Equiv.Perm β) ≃ (PrefixIdx β j → Equiv.Perm β) :=
    { toFun := fun τ ⟨r, g⟩ ↦ τ ⟨r, swapBranch ∘ g⟩ * swapE
      invFun := fun τ ⟨r, g⟩ ↦ τ ⟨r, swapBranch ∘ g⟩ * swapE
      left_inv := fun _ ↦ funext fun ⟨_, _⟩ ↦ by
        dsimp; rw [mul_assoc, hse, mul_one, ← Function.comp_assoc, hss, Function.id_comp]
      right_inv := fun _ ↦ funext fun ⟨_, _⟩ ↦ by
        dsimp; rw [mul_assoc, hse, mul_one, ← Function.comp_assoc, hss, Function.id_comp] }
  have hswap_dens (x y : Fin (b ^ j)) (τ : PrefixIdx β j → Equiv.Perm β) :
      prefixDensity p j (grid2DWordEquiv b j (y, x)) (Φ τ) =
        prefixDensity p j (grid2DWordEquiv b j (x, y)) τ := by
    rw [prefixDensity_def, prefixDensity_def]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun r _ ↦ ?_)
    have hcomp : (swapBranch ∘ fun l : Fin r.1 ↦
        (gridWordEquiv b j y ⟨l.1, l.2.trans r.2⟩, gridWordEquiv b j x ⟨l.1, l.2.trans r.2⟩)) =
        fun l : Fin r.1 ↦
          (gridWordEquiv b j x ⟨l.1, l.2.trans r.2⟩, gridWordEquiv b j y ⟨l.1, l.2.trans r.2⟩) :=
      rfl
    simp only [Φ, Equiv.coe_fn_mk, grid2DWordEquiv_apply, cascadePermWeight_apply,
      Equiv.Perm.mul_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, swapE]
    rw [hcomp]
  rw [horizPairProb_eq_avg, vertPairProb_eq_avg, mul_comm (b ^ j) (b ^ j - 1),
    ← (Equiv.prodComm (Fin (b ^ j - 1)) (Fin (b ^ j))).sum_comp]
  congr 1; refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, cellDensity2D_def,
    cascadeDensity_eq_prefixDensity]
  rw [integral_prefixProj (β := Fin b × Fin b) j (fun τ ↦ densityThresholdTest ν
        (prefixDensity p j (grid2DWordEquiv b j (adjLeft b j x, y)) τ) *
      densityThresholdTest ν (prefixDensity p j (grid2DWordEquiv b j (adjRight b j x, y)) τ)),
    integral_prefixProj (β := Fin b × Fin b) j (fun τ ↦ densityThresholdTest ν
        (prefixDensity p j (grid2DWordEquiv b j (y, adjLeft b j x)) τ) *
      densityThresholdTest ν (prefixDensity p j (grid2DWordEquiv b j (y, adjRight b j x)) τ))]
  congr 1; rw [← Φ.sum_comp]
  exact Finset.sum_congr rfl fun τ _ ↦ by rw [hswap_dens, hswap_dens]

private lemma integrable_excursionCard {b : ℕ} [NeZero b]
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    {ι : Type*} (p : Fin b × Fin b → ℝ) (j : ℕ) (ν : ℝ)
    (F : Finset (Fin ((b ^ j - 1) + 1) × Fin ((b ^ j - 1) + 1)) → Finset ι) :
    Integrable (fun ω ↦ ((F (excursionSet b p j ν ω)).card : ℝ))
      (cascadePermMeasure (Fin b × Fin b)) := by
  simp_rw [excursionSet_eq_prefixExcursionSet]
  exact integrable_comp_prefixProj j fun τ ↦ ((F (prefixExcursionSet b p j ν τ)).card : ℝ)

/-- Finite-grid raw cubical Euler expectation on the `N × N` (`N = b ^ j`, `2 ≤ b`, `1 ≤ j`)
lattice, exhibiting the `(N - 1) / N` and `((N - 1) / N) ^ 2` boundary correction factors. -/
theorem integral_cubicalEuler_excursionSet_div {b j : ℕ} [NeZero b] (hb : 2 ≤ b) (hj : 1 ≤ j)
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (ν : ℝ) :
    ((b ^ j * b ^ j : ℕ) : ℝ)⁻¹ *
        ∫ ω, (cubicalEuler (excursionSet b p j ν ω) : ℝ)
          ∂(cascadePermMeasure (Fin b × Fin b)) =
      oneCellProb b p j ν - (((b ^ j : ℝ) - 1) / (b ^ j : ℝ)) * horizPairProb b p j ν -
        (((b ^ j : ℝ) - 1) / (b ^ j : ℝ)) * vertPairProb b p j ν +
        (((b ^ j : ℝ) - 1) / (b ^ j : ℝ)) ^ 2 * plaquetteProb b p j ν := by
  have hpow2 : 2 ≤ b ^ j := le_trans hb (Nat.le_self_pow (by omega) b)
  have hpow1 : 1 ≤ b ^ j := by omega
  have hN0 : (b : ℝ) ^ j ≠ 0 := pow_ne_zero j (by positivity)
  have hm1 : ((b ^ j : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (b : ℝ) ^ j := by exact_mod_cast hpow2
    linarith
  let V ω := ((excursionSet b p j ν ω).card : ℝ)
  let H ω := ((Combinatorics.Grid.gridHorizAdj (excursionSet b p j ν ω)).card : ℝ)
  let W ω := ((Combinatorics.Grid.gridVertAdj (excursionSet b p j ν ω)).card : ℝ)
  let Q ω := ((Combinatorics.Grid.gridSquares (excursionSet b p j ν ω)).card : ℝ)
  have hV := integrable_excursionCard p j ν id
  have hH := integrable_excursionCard p j ν Combinatorics.Grid.gridHorizAdj
  have hW := integrable_excursionCard p j ν Combinatorics.Grid.gridVertAdj
  have hQ := integrable_excursionCard p j ν Combinatorics.Grid.gridSquares
  have hrew : (fun ω ↦ (cubicalEuler (excursionSet b p j ν ω) : ℝ)) =
      fun ω ↦ ((V ω - H ω) - W ω) + Q ω := by
    ext ω; dsimp [V, H, W, Q]; rw [cubicalEuler_def]; push_cast; ring
  rw [hrew, integral_add ((hV.sub hH).sub hW) hQ (f := fun ω ↦ (V ω - H ω) - W ω) (g := Q),
    integral_sub (hV.sub hH) hW (f := fun ω ↦ V ω - H ω) (g := W),
    integral_sub hV hH (f := V) (g := H), oneCellProb, horizPairProb, vertPairProb, plaquetteProb]
  change ((b ^ j * b ^ j : ℕ) : ℝ)⁻¹ * (∫ ω, V ω ∂_ - ∫ ω, H ω ∂_ - ∫ ω, W ω ∂_ + ∫ ω, Q ω ∂_) = _
  push_cast [Nat.cast_sub hpow1]; field_simp [hN0, hm1]; ring

private lemma prob_bounds_of_finset {b : ℕ} [NeZero b]
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (j : ℕ) (ν : ℝ) {ι : Type*} [Fintype ι]
    (hK : 0 < Fintype.card ι)
    (F : Finset (Fin ((b ^ j - 1) + 1) × Fin ((b ^ j - 1) + 1)) → Finset ι) :
    0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∫ ω, ((F (excursionSet b p j ν ω)).card : ℝ)
        ∂(cascadePermMeasure (Fin b × Fin b)) ∧
      (Fintype.card ι : ℝ)⁻¹ * ∫ ω, ((F (excursionSet b p j ν ω)).card : ℝ)
        ∂(cascadePermMeasure (Fin b × Fin b)) ≤ 1 := by
  have hKpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hK
  refine ⟨mul_nonneg (inv_nonneg.mpr hKpos.le) (integral_nonneg fun _ ↦ Nat.cast_nonneg _), ?_⟩
  have hint : ∫ ω, ((F (excursionSet b p j ν ω)).card : ℝ)
      ∂(cascadePermMeasure (Fin b × Fin b)) ≤ (Fintype.card ι : ℝ) := by
    simpa [probReal_univ] using integral_mono (integrable_excursionCard p j ν F)
      (integrable_const (Fintype.card ι : ℝ)) fun ω ↦ by exact_mod_cast Finset.card_le_univ _
  calc (Fintype.card ι : ℝ)⁻¹ * ∫ ω, ((F (excursionSet b p j ν ω)).card : ℝ)
        ∂(cascadePermMeasure (Fin b × Fin b))
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ) := by gcongr
    _ = 1 := inv_mul_cancel₀ hKpos.ne'

/-- Uniform `O(b ^ (-j))` convergence bound `|raw - eulerDensity| ≤ 4 / (b : ℝ) ^ j`. -/
theorem abs_integral_cubicalEuler_excursionSet_sub_eulerDensity_le {b j : ℕ} [NeZero b]
    (hb : 2 ≤ b) (hj : 1 ≤ j)
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (ν : ℝ) :
    |((b ^ j * b ^ j : ℕ) : ℝ)⁻¹ *
        ∫ ω, (cubicalEuler (excursionSet b p j ν ω) : ℝ)
          ∂(cascadePermMeasure (Fin b × Fin b)) - eulerDensity b p j ν| ≤
      4 / (b : ℝ) ^ j := by
  have hpow2 : 2 ≤ b ^ j := le_trans hb (Nat.le_self_pow (by omega) b)
  have hpow1 : 1 ≤ b ^ j := by omega
  have hN1 : (1 : ℝ) ≤ (b : ℝ) ^ j := by exact_mod_cast hpow1
  have hN0 : (0 : ℝ) < (b : ℝ) ^ j := by linarith
  have hH_bnd : 0 ≤ horizPairProb b p j ν ∧ horizPairProb b p j ν ≤ 1 := by
    simpa [horizPairProb, Fintype.card_prod, Nat.sub_add_cancel hpow1] using
      prob_bounds_of_finset p j ν (ι := Fin (b ^ j - 1) × Fin ((b ^ j - 1) + 1))
        (by simp [Fintype.card_prod]; omega) Combinatorics.Grid.gridHorizAdj
  have hV_bnd : 0 ≤ vertPairProb b p j ν ∧ vertPairProb b p j ν ≤ 1 := by
    simpa [vertPairProb, Fintype.card_prod, Nat.sub_add_cancel hpow1] using
      prob_bounds_of_finset p j ν (ι := Fin ((b ^ j - 1) + 1) × Fin (b ^ j - 1))
        (by simp [Fintype.card_prod]; omega) Combinatorics.Grid.gridVertAdj
  have hQ_bnd : 0 ≤ plaquetteProb b p j ν ∧ plaquetteProb b p j ν ≤ 1 := by
    simpa [plaquetteProb, Fintype.card_prod] using
      prob_bounds_of_finset p j ν (ι := Fin (b ^ j - 1) × Fin (b ^ j - 1))
        (by simp [Fintype.card_prod]; omega) Combinatorics.Grid.gridSquares
  let r : ℝ := ((b : ℝ) ^ j - 1) / (b : ℝ) ^ j
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hN0.le
  have hr1 : r ≤ 1 := (div_le_one hN0).mpr (by linarith)
  have h1r : 1 - r = 1 / (b : ℝ) ^ j := by dsimp [r]; field_simp [hN0.ne']; ring
  have h1r2 : 1 - r ^ 2 = (1 / (b : ℝ) ^ j) * (1 + r) := by
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, h1r]
  rw [integral_cubicalEuler_excursionSet_div hb hj, eulerDensity_def]
  have hdiff :
      (oneCellProb b p j ν - r * horizPairProb b p j ν - r * vertPairProb b p j ν +
          r ^ 2 * plaquetteProb b p j ν) -
        (oneCellProb b p j ν - horizPairProb b p j ν - vertPairProb b p j ν +
          plaquetteProb b p j ν) =
        (1 - r) * horizPairProb b p j ν + (1 - r) * vertPairProb b p j ν -
          (1 - r ^ 2) * plaquetteProb b p j ν := by ring
  rw [hdiff]
  have hb1 := mul_le_mul_of_nonneg_left hH_bnd.2 (show 0 ≤ 1 / (b : ℝ) ^ j by positivity)
  have hb2 := mul_le_mul_of_nonneg_left hV_bnd.2 (show 0 ≤ 1 / (b : ℝ) ^ j by positivity)
  have hb3 : ((1 / (b : ℝ) ^ j) * (1 + r)) * plaquetteProb b p j ν ≤
      ((1 / (b : ℝ) ^ j) * 2) * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hQ_bnd.2
      hQ_bnd.1 (by positivity)
  calc |(1 - r) * horizPairProb b p j ν + (1 - r) * vertPairProb b p j ν -
          (1 - r ^ 2) * plaquetteProb b p j ν|
    _ ≤ |(1 - r) * horizPairProb b p j ν + (1 - r) * vertPairProb b p j ν| +
          |(1 - r ^ 2) * plaquetteProb b p j ν| := abs_sub _ _
    _ ≤ |(1 - r) * horizPairProb b p j ν| + |(1 - r) * vertPairProb b p j ν| +
          |(1 - r ^ 2) * plaquetteProb b p j ν| := by gcongr; exact abs_add_le _ _
    _ = (1 / (b : ℝ) ^ j) * horizPairProb b p j ν + (1 / (b : ℝ) ^ j) * vertPairProb b p j ν +
          ((1 / (b : ℝ) ^ j) * (1 + r)) * plaquetteProb b p j ν := by
        rw [h1r, h1r2, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hH_bnd.1,
          abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hV_bnd.1,
          abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hQ_bnd.1]
    _ ≤ (1 / (b : ℝ) ^ j) * 1 + (1 / (b : ℝ) ^ j) * 1 + ((1 / (b : ℝ) ^ j) * 2) * 1 := by
        linarith
    _ = 4 / (b : ℝ) ^ j := by ring

/-- As `j → ∞`, the finite-grid raw cubical Euler expectation converges to `eulerDensity`. -/
theorem tendsto_integral_cubicalEuler_excursionSet_sub_eulerDensity {b : ℕ} [NeZero b]
    (hb : 2 ≤ b) [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (ν : ℝ) :
    Tendsto (fun j ↦ ((b ^ j * b ^ j : ℕ) : ℝ)⁻¹ *
        ∫ ω, (cubicalEuler (excursionSet b p j ν ω) : ℝ)
          ∂(cascadePermMeasure (Fin b × Fin b)) - eulerDensity b p j ν)
      atTop (nhds 0) := by
  have hbound : Tendsto (fun j : ℕ ↦ 4 / (b : ℝ) ^ j) atTop (nhds 0) := by
    have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
    simpa [div_eq_mul_inv, ← inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity))
        (inv_lt_one_of_one_lt₀ hb1)).const_mul 4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hbound.neg) hbound
    (eventually_atTop.2 ⟨1, fun j hj ↦ (abs_le.mp
      (abs_integral_cubicalEuler_excursionSet_sub_eulerDensity_le hb hj p ν)).1⟩)
    (eventually_atTop.2 ⟨1, fun j hj ↦ (abs_le.mp
      (abs_integral_cubicalEuler_excursionSet_sub_eulerDensity_le hb hj p ν)).2⟩)

/-- Density-space 1-cell exceedance formula (valid with zero weights). -/
theorem oneCellProb_eq_densityLaw (b : ℕ) [NeZero b]
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (j : ℕ) (ν : ℝ) :
    oneCellProb b p j ν =
      pairAvg (densityLaw (fun i ↦ (Fintype.card (Fin b × Fin b) : ℝ) * p i) j)
        (densityThresholdTest ν) := by
  rw [oneCellProb]; simp_rw [card_excursionSet_eq_sum]
  rw [integral_finsetSum _ fun q _ ↦ by
    simpa only [cellDensity2D_def] using
      integrable_comp_cascadeDensity p j (grid2DWordEquiv b j q) (densityThresholdTest ν)]
  have hconst (q : Fin (b ^ j) × Fin (b ^ j)) :
      ∫ ω, densityThresholdTest ν (cellDensity2D p j q ω) ∂(cascadePermMeasure (Fin b × Fin b)) =
        pairAvg (densityLaw (fun i ↦ (Fintype.card (Fin b × Fin b) : ℝ) * p i) j)
          (densityThresholdTest ν) := by
    simp_rw [cellDensity2D_def]
    exact integral_cascadeDensity_comp p j (grid2DWordEquiv b j q) (densityThresholdTest ν)
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero j (NeZero.ne b))
    (pow_ne_zero j (NeZero.ne b)))), one_mul]

/-- Density-space horizontal adjacent-pair formula for general base `2 ≤ b`. -/
theorem horizPairProb_eq_densityPairFunctional {b : ℕ} [NeZero b] (hb : 2 ≤ b)
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (j : ℕ) (ν : ℝ) :
    horizPairProb b p j ν =
      densityPairFunctional b (fun i ↦ (Fintype.card (Fin b × Fin b) : ℝ) * p i) j
        (densityThresholdTest ν) := by
  rw [horizPairProb_eq_avg]
  simpa only [cellDensity2D_def] using
    avg_grid2D_horiz_cascadeDensity_pair hb p (densityThresholdTest ν)

/-- Density-space vertical adjacent-pair formula for general base `2 ≤ b`. -/
theorem vertPairProb_eq_densityPairFunctional {b : ℕ} [NeZero b] (hb : 2 ≤ b)
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    (p : Fin b × Fin b → ℝ) (j : ℕ) (ν : ℝ) :
    vertPairProb b p j ν =
      densityPairFunctional b (fun i ↦ (Fintype.card (Fin b × Fin b) : ℝ) * p i) j
        (densityThresholdTest ν) := by
  rw [← horizPairProb_eq_vertPairProb]; exact horizPairProb_eq_densityPairFunctional hb p j ν

/-- Density-space `2 × 2` dyadic plaquette formula for `b = 2` and `1 ≤ j`. -/
theorem plaquetteProb_eq_densityPlaquetteFunctional {j : ℕ} (hj : 1 ≤ j)
    (p : Fin 2 × Fin 2 → ℝ) (ν : ℝ) :
    plaquetteProb 2 p j ν =
      densityPlaquetteFunctional (fun i ↦ (Fintype.card (Fin 2 × Fin 2) : ℝ) * p i) j
        (densityThresholdTest ν) := by
  rw [plaquetteProb]; simp_rw [card_gridSquares_excursionSet_eq_sum]
  rw [integral_finsetSum _ fun c _ ↦ integrable_cellProdThreshold p j ν (plaquetteCell 2 j c)]
  simpa only [cellDensity2D_def] using
    avg_grid2D_plaquette_cascadeDensity hj p (densityThresholdTest ν)

/-- Density-space Result 1 (valid even with zero weights, e.g. Sierpinski). -/
theorem eulerDensity_eq_density {j : ℕ} (hj : 1 ≤ j) (p : Fin 2 × Fin 2 → ℝ) (ν : ℝ) :
    eulerDensity 2 p j ν =
      pairAvg (densityLaw (fun i ↦ (Fintype.card (Fin 2 × Fin 2) : ℝ) * p i) j)
          (densityThresholdTest ν) -
        2 * densityPairFunctional 2 (fun i ↦ (Fintype.card (Fin 2 × Fin 2) : ℝ) * p i) j
          (densityThresholdTest ν) +
        densityPlaquetteFunctional (fun i ↦ (Fintype.card (Fin 2 × Fin 2) : ℝ) * p i) j
          (densityThresholdTest ν) := by
  rw [eulerDensity_def, oneCellProb_eq_densityLaw,
    horizPairProb_eq_densityPairFunctional (by norm_num),
    vertPairProb_eq_densityPairFunctional (by norm_num),
    plaquetteProb_eq_densityPlaquetteFunctional hj]; ring

private lemma exp_log_card_mul_eq {b : ℕ} [NeZero b] {p : Fin b × Fin b → ℝ}
    (hp : ∀ i, 0 < p i) :
    (fun i : Fin b × Fin b ↦ Real.exp (Real.log ((b : ℝ) ^ 2 * p i))) =
      fun i ↦ (Fintype.card (Fin b × Fin b) : ℝ) * p i := by
  ext i
  rw [Real.exp_log (mul_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) 2) (hp i)),
    Fintype.card_prod, Fintype.card_fin]
  push_cast; ring

/-- Log-density transfer-operator 1-cell exceedance formula `p_1(ν) = ⟨P_j, ψ⟩`. -/
theorem oneCellProb_eq_logLaw (b : ℕ) [NeZero b]
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    {p : Fin b × Fin b → ℝ} (hp : ∀ i, 0 < p i) (j : ℕ) {ν : ℝ} (hν : 0 < ν) :
    oneCellProb b p j ν =
      pairAvg (logLaw (fun i ↦ Real.log ((b : ℝ) ^ 2 * p i)) j) (thresholdTest ν) := by
  rw [oneCellProb_eq_densityLaw, ← exp_log_card_mul_eq hp, pairAvg_densityLaw_exp_eq]
  congr 1; ext x; exact densityThresholdTest_exp hν

/-- Tail-measure exceedance formula `p_1(ν) = ∫_{ln ν}^∞ P_j` for `logLaw`. -/
theorem oneCellProb_eq_toMeasure_Ioi (b : ℕ) [NeZero b]
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    {p : Fin b × Fin b → ℝ} (hp : ∀ i, 0 < p i) (j : ℕ) {ν : ℝ} (hν : 0 < ν) :
    oneCellProb b p j ν =
      ((logLaw (fun i ↦ Real.log ((b : ℝ) ^ 2 * p i)) j).toMeasure
        (Set.Ioi (Real.log ν))).toReal := by
  rw [oneCellProb_eq_logLaw b hp j hν, toMeasure_Ioi_eq_pairAvg (finite_support_logLaw _ j) ν]

/-- Log-density horizontal adjacent-pair formula `p_{Eh}(ν) = G_j[ψ]` for `2 ≤ b`. -/
theorem horizPairProb_eq_pairFunctional {b : ℕ} [NeZero b] (hb : 2 ≤ b)
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    {p : Fin b × Fin b → ℝ} (hp : ∀ i, 0 < p i) (j : ℕ) {ν : ℝ} (hν : 0 < ν) :
    horizPairProb b p j ν =
      pairFunctional b (fun i ↦ Real.log ((b : ℝ) ^ 2 * p i)) j (thresholdTest ν) := by
  rw [horizPairProb_eq_densityPairFunctional hb, ← exp_log_card_mul_eq hp,
    densityPairFunctional_exp_eq]
  congr 1; ext x; exact densityThresholdTest_exp hν

/-- Log-density vertical adjacent-pair formula `p_{Ev}(ν) = G_j[ψ]` for `2 ≤ b`. -/
theorem vertPairProb_eq_pairFunctional {b : ℕ} [NeZero b] (hb : 2 ≤ b)
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    [MeasurableSingletonClass (Equiv.Perm (Fin b × Fin b))]
    {p : Fin b × Fin b → ℝ} (hp : ∀ i, 0 < p i) (j : ℕ) {ν : ℝ} (hν : 0 < ν) :
    vertPairProb b p j ν =
      pairFunctional b (fun i ↦ Real.log ((b : ℝ) ^ 2 * p i)) j (thresholdTest ν) := by
  rw [← horizPairProb_eq_vertPairProb]; exact horizPairProb_eq_pairFunctional hb hp j hν

/-- Log-density dyadic `2 × 2` plaquette formula `p_F(ν) = F_j[ψ]`. -/
theorem plaquetteProb_eq_plaquetteFunctional {j : ℕ} (hj : 1 ≤ j)
    {p : Fin 2 × Fin 2 → ℝ} (hp : ∀ i, 0 < p i) {ν : ℝ} (hν : 0 < ν) :
    plaquetteProb 2 p j ν =
      plaquetteFunctional (fun i ↦ Real.log (4 * p i)) j (thresholdTest ν) := by
  have hexp : (fun i : Fin 2 × Fin 2 ↦ Real.exp (Real.log (4 * p i))) =
      fun i ↦ (Fintype.card (Fin 2 × Fin 2) : ℝ) * p i := by
    ext i; rw [Real.exp_log (mul_pos (by norm_num) (hp i))]; norm_num
  rw [plaquetteProb_eq_densityPlaquetteFunctional hj, ← hexp, densityPlaquetteFunctional_exp_eq]
  congr 1; ext x; exact densityThresholdTest_exp hν

/-- **Result 1**: Exact digital Euler density of the 2D conservative dyadic
(`b = 2`, `n = 4`) random-permutation cascade at level `j ≥ 1` and threshold `ν > 0`. -/
theorem exact_digital_genus {j : ℕ} (hj : 1 ≤ j)
    {p : Fin 2 × Fin 2 → ℝ} (hp : ∀ i, 0 < p i) {ν : ℝ} (hν : 0 < ν) :
    eulerDensity 2 p j ν =
      pairAvg (logLaw (fun i ↦ Real.log (4 * p i)) j) (thresholdTest ν) -
        2 * pairFunctional 2 (fun i ↦ Real.log (4 * p i)) j (thresholdTest ν) +
        plaquetteFunctional (fun i ↦ Real.log (4 * p i)) j (thresholdTest ν) := by
  have hlog : (fun i : Fin 2 × Fin 2 ↦ Real.log (((2 : ℕ) : ℝ) ^ 2 * p i)) =
      fun i ↦ Real.log (4 * p i) := by ext i; norm_num
  rw [eulerDensity_def, oneCellProb_eq_logLaw 2 hp j hν,
    horizPairProb_eq_pairFunctional (by norm_num) hp j hν,
    vertPairProb_eq_pairFunctional (by norm_num) hp j hν,
    plaquetteProb_eq_plaquetteFunctional hj hp hν, hlog]; ring

end ExcursionAndResult1

section ValidationAndWitness

private lemma cascadeLogDensity_mem_logLaw_support {b : ℕ} [NeZero b]
    {p : Fin b × Fin b → ℝ} (j : ℕ) (u : Fin j → Fin b × Fin b)
    (ω : List (Fin b × Fin b) → Equiv.Perm (Fin b × Fin b)) :
    cascadeLogDensity p j u ω ∈ (logLaw (fun i ↦ Real.log ((b : ℝ) ^ 2 * p i)) j).support := by
  let c : Fin b × Fin b → ℝ := fun i ↦ Real.log ((b : ℝ) ^ 2 * p i)
  let v : Fin j → Fin b × Fin b := fun r ↦
    ω (List.ofFn (fun k : Fin r.1 ↦ u ⟨k.1, k.2.trans r.2⟩)) (u r)
  have hsum : cascadeLogDensity p j u ω = ∑ r : Fin j, c (v r) := by
    rw [cascadeLogDensity_def]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [cascadePermWeight_apply, Fintype.card_prod, Fintype.card_fin]; push_cast; simp [c, v, sq]
  rw [hsum, logLaw_eq_map_sum, PMF.support_map, support_uniformBranchPMF, Set.image_univ]
  exact ⟨v, rfl⟩

/-- Atomic step-function flatness: on any atom-free threshold interval
`(Real.log ν₁, Real.log ν₂]`, `excursionSet b p j ν₁ ω = excursionSet b p j ν₂ ω` identically on
every cascade realization `ω`. -/
theorem excursionSet_eq_of_disjoint_logLaw_support {b : ℕ} [NeZero b]
    {p : Fin b × Fin b → ℝ} (hp : ∀ i, 0 < p i) (j : ℕ) {ν₁ ν₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₁₂ : ν₁ ≤ ν₂)
    (hgap : Disjoint (logLaw (fun i ↦ Real.log ((b : ℝ) ^ 2 * p i)) j).support
      (Set.Ioc (Real.log ν₁) (Real.log ν₂)))
    (ω : List (Fin b × Fin b) → Equiv.Perm (Fin b × Fin b)) :
    excursionSet b p j ν₁ ω = excursionSet b p j ν₂ ω := by
  have hlog_le : Real.log ν₁ ≤ Real.log ν₂ := Real.log_le_log hν₁ hν₁₂
  ext q
  simp only [mem_excursionSet, cellDensity2D_def,
    cascadeDensity_eq_exp_cascadeLogDensity hp j (grid2DWordEquiv b j _) ω]
  set x := cascadeLogDensity p j
    (grid2DWordEquiv b j (gridFinEquiv b j q.1, gridFinEquiv b j q.2)) ω
  have hx_not : x ∉ Set.Ioc (Real.log ν₁) (Real.log ν₂) :=
    Set.disjoint_left.mp hgap (cascadeLogDensity_mem_logLaw_support j _ ω)
  have hlog_iff : Real.log ν₁ < x ↔ Real.log ν₂ < x := by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx_not
    constructor <;> intro h
    · rcases hx_not with h1 | h2
      · exact absurd h (not_lt.mpr h1)
      · exact h2
    · exact lt_of_le_of_lt hlog_le h
  rw [← Real.exp_log hν₁, ← Real.exp_log (lt_of_lt_of_le hν₁ hν₁₂)]
  conv_lhs => rw [Real.exp_lt_exp]
  conv_rhs => rw [Real.exp_lt_exp]
  exact hlog_iff

/-- Exact flatness of `eulerDensity b p j` on atom-free intervals `(Real.log ν₁, Real.log ν₂]`.
-/
theorem eulerDensity_eq_of_disjoint_logLaw_support (b : ℕ) [NeZero b]
    [MeasurableSpace (Equiv.Perm (Fin b × Fin b))]
    {p : Fin b × Fin b → ℝ} (hp : ∀ i, 0 < p i) (j : ℕ) {ν₁ ν₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₁₂ : ν₁ ≤ ν₂)
    (hgap : Disjoint (logLaw (fun i ↦ Real.log ((b : ℝ) ^ 2 * p i)) j).support
      (Set.Ioc (Real.log ν₁) (Real.log ν₂))) :
    eulerDensity b p j ν₁ = eulerDensity b p j ν₂ := by
  rw [eulerDensity_def, eulerDensity_def, oneCellProb, oneCellProb, horizPairProb, horizPairProb,
    vertPairProb, vertPairProb, plaquetteProb, plaquetteProb]
  simp_rw [fun ω ↦ excursionSet_eq_of_disjoint_logLaw_support hp j hν₁ hν₁₂ hgap ω]

/-- Intended-domain Fig. 3 benchmark weights `[0.42, 0.30, 0.20, 0.08]`. -/
def digitalBenchWeights : Fin 2 × Fin 2 → ℝ
  | (0, 0) => 42 / 100
  | (0, 1) => 30 / 100
  | (1, 0) => 20 / 100
  | (1, 1) => 8 / 100

lemma digitalBenchWeights_pos (i : Fin 2 × Fin 2) : 0 < digitalBenchWeights i := by
  rcases i with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> norm_num [digitalBenchWeights]

lemma sum_digitalBenchWeights_eq_one : ∑ i : Fin 2 × Fin 2, digitalBenchWeights i = 1 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num [digitalBenchWeights]

lemma exists_ne_digitalBenchWeights :
    ∃ i₁ i₂ : Fin 2 × Fin 2, digitalBenchWeights i₁ ≠ digitalBenchWeights i₂ :=
  ⟨(0, 0), (1, 1), by norm_num [digitalBenchWeights]⟩

end ValidationAndWitness

end

end Papers.arxiv_2608_24897

end
