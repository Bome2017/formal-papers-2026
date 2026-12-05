module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka, "Fast
   Nearest Neighbor Search for $\ell_p$ Metrics", arXiv:2603.21148 (v1),
   https://arxiv.org/abs/2603.21148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21148.Defs
public import Papers.arxiv_2603_21148.DataStructure

/-!
# Shifted-Grid Base $(3 d^2, r)$-ANN Data Structure for $\ell_p^d$

This module constructs a self-contained randomized $(3 d^2, r)$-Approximate Near Neighbor (ANN)
data structure for finite subsets of $\ell_p^d$ ($p \ge 1$, $d \ge 1$, $r > 0$) on the concrete
`ConcreteANN.gridTable` representation under standard Lean axioms, using randomly shifted grids
of side length $3 d r$.

## Main declarations

* `Papers.arxiv_2603_21148.GridShiftSpace`: discrete shift sample space
  $\mathrm{Fin}\ d \to \mathrm{Fin}\ (3 d)$.
* `Papers.arxiv_2603_21148.gridShiftMeasure`: uniform probability measure on
  `GridShiftSpace d`.
* `Papers.arxiv_2603_21148.isProbabilityMeasure_gridShiftMeasure`: proof that
  `gridShiftMeasure d` is a probability measure for $d \ge 1$.
* `Papers.arxiv_2603_21148.gridCellKey`: shifted grid cell key of a point $x \in \mathbb{R}^d$.
* `Papers.arxiv_2603_21148.buildGridANN`: concrete shifted-grid ANN builder on
  `ConcreteANN.gridTable`.
* `Papers.arxiv_2603_21148.isMeasurableRandomizedANN_buildGridANN`: proof that `buildGridANN`
  is a measurable randomized $(3 d^2, r)$-ANN scheme with success probability at least $2/3$.
* `Papers.arxiv_2603_21148.space_buildGridANN_le`,
  `Papers.arxiv_2603_21148.queryTime_buildGridANN_le`,
  `Papers.arxiv_2603_21148.preprocTime_buildGridANN_le`: deterministic worst-case space,
  query time, and preprocessing time upper bounds.

## Source correspondence

* Initial $\mathrm{poly}(d)$-ANN data structure (`ANN.tex:149-150`, `ANN.tex:213-214`,
  `Overviews.tex:10-12`): `buildGridANN`, `isMeasurableRandomizedANN_buildGridANN`,
  `space_buildGridANN_le`, `queryTime_buildGridANN_le`, `preprocTime_buildGridANN_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_21148

open scoped ENNReal NNReal BigOperators
open MeasureTheory Finset

/-! ### 1. Shift Sample Space and Uniform Measure -/

/-- Discrete shift sample space $\mathrm{Fin}\ d \to \mathrm{Fin}\ (3 d)$ indexing random grid
offsets along each of the $d$ coordinates. -/
abbrev GridShiftSpace (d : ℕ) : Type :=
  Fin d → Fin (3 * d)

/-- The uniform probability measure on the finite grid-shift space `GridShiftSpace d`. -/
noncomputable def gridShiftMeasure (d : ℕ) : Measure (GridShiftSpace d) :=
  Measure.uniformOfFinset Finset.univ

theorem gridShiftMeasure_def (d : ℕ) :
    gridShiftMeasure d = Measure.uniformOfFinset Finset.univ := by
  rfl

/-- For $d \ge 1$, the shift space `GridShiftSpace d` is nonempty. -/
theorem nonempty_gridShiftSpace {d : ℕ} (hd : 1 ≤ d) : Nonempty (GridShiftSpace d) :=
  ⟨fun _ ↦ ⟨0, by omega⟩⟩

/-- For $d \ge 1$, `gridShiftMeasure d` is a probability measure on `GridShiftSpace d`. -/
theorem isProbabilityMeasure_gridShiftMeasure {d : ℕ} (hd : 1 ≤ d) :
    IsProbabilityMeasure (gridShiftMeasure d) := by
  have : Nonempty (GridShiftSpace d) := nonempty_gridShiftSpace hd
  rw [gridShiftMeasure_def]
  exact isProbabilityMeasure_uniformOfFinset_univ

/-! ### 2. Shifted Grid Cell Key and Concrete Builder -/

/-- The lexicographically ordered integer cell key of $x \in \mathbb{R}^d$ under shift $s$ and
scale $r$, with cell side length $3 d r$. -/
noncomputable def gridCellKey {d : ℕ} (r : ℝ) (s : GridShiftSpace d) (x : Fin d → ℝ) :
    Lex (Fin d → ℤ) :=
  toLex fun i ↦ Int.floor ((x i + ((s i).val : ℝ) * r) / (3 * (d : ℝ) * r))

theorem gridCellKey_def {d : ℕ} (r : ℝ) (s : GridShiftSpace d) (x : Fin d → ℝ) :
    gridCellKey r s x =
      toLex fun i ↦ Int.floor ((x i + ((s i).val : ℝ) * r) / (3 * (d : ℝ) * r)) := by
  rfl

@[simp]
theorem gridCellKey_apply {d : ℕ} (r : ℝ) (s : GridShiftSpace d) (x : Fin d → ℝ) (i : Fin d) :
    gridCellKey r s x i =
      Int.floor ((x i + ((s i).val : ℝ) * r) / (3 * (d : ℝ) * r)) := by
  rfl

private noncomputable def gridCellKeys {p : ℝ} {d : ℕ} (X : Finset (LpSpace p d)) (r : ℝ)
    (s : GridShiftSpace d) : Finset (Lex (Fin d → ℤ)) :=
  X.image (fun x ↦ gridCellKey r s (WithLp.ofLp x))

private noncomputable def gridCellRep {p : ℝ} {d : ℕ} (X : Finset (LpSpace p d)) (hX : X.Nonempty)
    (r : ℝ) (s : GridShiftSpace d) (k : Lex (Fin d → ℤ)) : Fin d → ℝ :=
  have := Classical.propDecidable
  if h : ∃ x ∈ X, gridCellKey r s (WithLp.ofLp x) = k then
    WithLp.ofLp (Classical.choose h)
  else
    WithLp.ofLp hX.choose

private noncomputable def gridCellTable {p : ℝ} {d : ℕ} (X : Finset (LpSpace p d))
    (hX : X.Nonempty) (r : ℝ) (s : GridShiftSpace d) :
    KeyTree (Lex (Fin d → ℤ)) (Fin d → ℝ) :=
  KeyTree.ofFinset (gridCellKeys X r s) (gridCellRep X hX r s)

/-- Concrete shifted-grid $(3 d^2, r)$-ANN data structure built on `ConcreteANN.gridTable` for a
nonempty finite dataset $X \subseteq \ell_p^d$, radius $r$, and shift $s$. -/
noncomputable def buildGridANN {p : ℝ} {d : ℕ} (X : Finset (LpSpace p d)) (hX : X.Nonempty)
    (r : ℝ) (s : GridShiftSpace d) : ConcreteANN d :=
  let defaultPt : Fin d → ℝ := WithLp.ofLp hX.choose
  let keys : Finset (Lex (Fin d → ℤ)) := X.image (fun x ↦ gridCellKey r s (WithLp.ofLp x))
  let repFn : Lex (Fin d → ℤ) → Fin d → ℝ := fun k ↦
    have := Classical.propDecidable
    if h : ∃ x ∈ X, gridCellKey r s (WithLp.ofLp x) = k then
      WithLp.ofLp (Classical.choose h)
    else
      defaultPt
  let table : KeyTree (Lex (Fin d → ℤ)) (Fin d → ℝ) := KeyTree.ofFinset keys repFn
  ConcreteANN.gridTable (fun i ↦ (s i).val) r (3 * (d : ℝ) * r) defaultPt table

theorem buildGridANN_def {p : ℝ} {d : ℕ} (X : Finset (LpSpace p d)) (hX : X.Nonempty)
    (r : ℝ) (s : GridShiftSpace d) :
    buildGridANN X hX r s =
      let defaultPt : Fin d → ℝ := WithLp.ofLp hX.choose
      let keys : Finset (Lex (Fin d → ℤ)) := X.image (fun x ↦ gridCellKey r s (WithLp.ofLp x))
      let repFn : Lex (Fin d → ℤ) → Fin d → ℝ := fun k ↦
        have := Classical.propDecidable
        if h : ∃ x ∈ X, gridCellKey r s (WithLp.ofLp x) = k then
          WithLp.ofLp (Classical.choose h)
        else
          defaultPt
      let table : KeyTree (Lex (Fin d → ℤ)) (Fin d → ℝ) := KeyTree.ofFinset keys repFn
      ConcreteANN.gridTable (fun i ↦ (s i).val) r (3 * (d : ℝ) * r) defaultPt table := by
  rfl

private theorem buildGridANN_eq_gridTable {p : ℝ} {d : ℕ} (X : Finset (LpSpace p d))
    (hX : X.Nonempty) (r : ℝ) (s : GridShiftSpace d) :
    buildGridANN X hX r s =
      ConcreteANN.gridTable (fun i ↦ (s i).val) r (3 * (d : ℝ) * r) (WithLp.ofLp hX.choose)
        (gridCellTable X hX r s) := by
  rfl

private theorem evalLp_buildGridANN_eq {p : ℝ} {d : ℕ} (X : Finset (LpSpace p d))
    (hX : X.Nonempty) (r : ℝ) (s : GridShiftSpace d) (q : LpSpace p d) :
    (buildGridANN X hX r s).evalLp p q =
      WithLp.toLp (ENNReal.ofReal p)
        (((gridCellTable X hX r s).lookup (gridCellKey r s (WithLp.ofLp q))).getD
          (WithLp.ofLp hX.choose)) := by
  rw [ConcreteANN.evalLp_def, buildGridANN_eq_gridTable, ConcreteANN.eval_gridTable]
  rfl

private theorem gridCellRep_spec {p : ℝ} {d : ℕ} (X : Finset (LpSpace p d)) (hX : X.Nonempty)
    (r : ℝ) (s : GridShiftSpace d) {k : Lex (Fin d → ℤ)}
    (hex : ∃ x ∈ X, gridCellKey r s (WithLp.ofLp x) = k) :
    WithLp.toLp (ENNReal.ofReal p) (gridCellRep X hX r s k) ∈ X ∧
      gridCellKey r s (gridCellRep X hX r s k) = k := by
  have hrep : gridCellRep X hX r s k = WithLp.ofLp (Classical.choose hex) := by
    dsimp only [gridCellRep]
    split_ifs
    rfl
  rw [hrep]
  exact Classical.choose_spec hex

/-- Every evaluation of `buildGridANN` returns a point belonging to the dataset `X`. -/
theorem evalLp_buildGridANN_mem {p : ℝ} {d : ℕ} (X : Finset (LpSpace p d)) (hX : X.Nonempty)
    (r : ℝ) (s : GridShiftSpace d) (q : LpSpace p d) :
    (buildGridANN X hX r s).evalLp p q ∈ X := by
  classical
  rw [evalLp_buildGridANN_eq]
  set k : Lex (Fin d → ℤ) := gridCellKey r s (WithLp.ofLp q)
  by_cases hk : k ∈ gridCellKeys X r s
  · rw [gridCellTable, KeyTree.lookup_ofFinset_of_mem _ hk, Option.getD_some]
    have hex : ∃ x ∈ X, gridCellKey r s (WithLp.ofLp x) = k := Finset.mem_image.mp hk
    exact (gridCellRep_spec X hX r s hex).1
  · rw [gridCellTable, KeyTree.lookup_ofFinset_of_not_mem _ hk, Option.getD_none]
    exact hX.choose_spec

/-- If some point $x^* \in X$ falls in the same shifted grid cell as the query $q$, then
`buildGridANN` returns a point $x \in X$ lying in that same grid cell. -/
theorem evalLp_buildGridANN_same_cell {p : ℝ} {d : ℕ} (X : Finset (LpSpace p d)) (hX : X.Nonempty)
    (r : ℝ) (s : GridShiftSpace d) (q : LpSpace p d) {xStar : LpSpace p d} (hxStar : xStar ∈ X)
    (hkey : gridCellKey r s (WithLp.ofLp xStar) = gridCellKey r s (WithLp.ofLp q)) :
    (buildGridANN X hX r s).evalLp p q ∈ X ∧
      gridCellKey r s (WithLp.ofLp ((buildGridANN X hX r s).evalLp p q)) =
        gridCellKey r s (WithLp.ofLp q) := by
  classical
  rw [evalLp_buildGridANN_eq]
  set k : Lex (Fin d → ℤ) := gridCellKey r s (WithLp.ofLp q)
  have hex : ∃ x ∈ X, gridCellKey r s (WithLp.ofLp x) = k := ⟨xStar, hxStar, hkey⟩
  have hk : k ∈ gridCellKeys X r s := Finset.mem_image.mpr hex
  rw [gridCellTable, KeyTree.lookup_ofFinset_of_mem _ hk, Option.getD_some]
  exact gridCellRep_spec X hX r s hex

/-! ### 3. Boundary-Crossing and Distance Bounds -/

private theorem int_floor_div_natCast_eq (x : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    Int.floor (x / (m : ℝ)) = Int.floor x / (m : ℤ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr (by omega)
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hmR]
    have hmul : (Int.floor x / (m : ℤ)) * (m : ℤ) ≤ Int.floor x := by
      have hdiv := Int.mul_ediv_add_emod (Int.floor x) (m : ℤ)
      have hmod := Int.emod_nonneg (Int.floor x) hmZ.ne'
      nlinarith
    have hmulR : ((Int.floor x / (m : ℤ) : ℤ) : ℝ) * (m : ℝ) ≤ (Int.floor x : ℝ) := by
      exact_mod_cast hmul
    exact hmulR.trans (Int.floor_le x)
  · rw [div_lt_iff₀ hmR]
    have hlt : Int.floor x + 1 ≤ (Int.floor x / (m : ℤ) + 1) * (m : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod (Int.floor x) (m : ℤ)
      have hmod := Int.emod_lt_of_pos (Int.floor x) hmZ
      nlinarith
    have hltR : (Int.floor x : ℝ) + 1 ≤ (((Int.floor x / (m : ℤ) : ℤ) : ℝ) + 1) * (m : ℝ) := by
      exact_mod_cast hlt
    exact (Int.lt_floor_add_one x).trans_le hltR

private theorem boundary_crossing_unique_of_le {a b r : ℝ} (hr : 0 < r) (hab : a ≤ b)
    (hdiff : b ≤ a + r) {m : ℕ} (hm : 1 ≤ m) {k₁ k₂ : Fin m}
    (h₁ : Int.floor ((a + (k₁.val : ℝ) * r) / ((m : ℝ) * r)) ≠
      Int.floor ((b + (k₁.val : ℝ) * r) / ((m : ℝ) * r)))
    (h₂ : Int.floor ((a + (k₂.val : ℝ) * r) / ((m : ℝ) * r)) ≠
      Int.floor ((b + (k₂.val : ℝ) * r) / ((m : ℝ) * r))) :
    k₁ = k₂ := by
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr (by omega)
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let u : ℝ := a / r
  let v : ℝ := b / r
  have huv : u ≤ v := div_le_div_of_nonneg_right hab hr.le
  have huv1 : v ≤ u + 1 := by
    have h1 : b / r ≤ (a + r) / r := div_le_div_of_nonneg_right hdiff hr.le
    simpa [u, v, add_div, div_self hr.ne'] using h1
  have hmod : ∀ k : Fin m,
      Int.floor ((a + (k.val : ℝ) * r) / ((m : ℝ) * r)) ≠
        Int.floor ((b + (k.val : ℝ) * r) / ((m : ℝ) * r)) →
      (Int.floor u + (k.val : ℤ) + 1) % (m : ℤ) = 0 := by
    intro k hk
    have haEq : (a + (k.val : ℝ) * r) / ((m : ℝ) * r) = (u + (k.val : ℝ)) / (m : ℝ) := by
      dsimp only [u]
      field_simp [hr.ne', hmR]
    have hbEq : (b + (k.val : ℝ) * r) / ((m : ℝ) * r) = (v + (k.val : ℝ)) / (m : ℝ) := by
      dsimp only [v]
      field_simp [hr.ne', hmR]
    rw [haEq, hbEq, int_floor_div_natCast_eq _ hm, int_floor_div_natCast_eq _ hm] at hk
    have hfu : Int.floor (u + (k.val : ℝ)) = Int.floor u + (k.val : ℤ) :=
      Int.floor_add_natCast u k.val
    have hfv_ge : Int.floor (u + (k.val : ℝ)) ≤ Int.floor (v + (k.val : ℝ)) :=
      Int.floor_mono (by linarith)
    have hfv_le : Int.floor (v + (k.val : ℝ)) ≤ Int.floor (u + (k.val : ℝ)) + 1 := by
      have hle : v + (k.val : ℝ) ≤ (u + (k.val : ℝ)) + 1 := by linarith
      calc
        Int.floor (v + (k.val : ℝ)) ≤ Int.floor ((u + (k.val : ℝ)) + 1) := Int.floor_mono hle
        _ = Int.floor (u + (k.val : ℝ)) + 1 := Int.floor_add_one _
    rw [hfu] at hk hfv_ge hfv_le
    set z : ℤ := Int.floor u + (k.val : ℤ)
    have hfv_eq : Int.floor (v + (k.val : ℝ)) = z + 1 := by
      by_contra hne
      have heq : Int.floor (v + (k.val : ℝ)) = z := by omega
      exact hk (by rw [heq])
    rw [hfv_eq] at hk
    have hdiv1 := Int.mul_ediv_add_emod z (m : ℤ)
    have hrem1_ge := Int.emod_nonneg z hmZ.ne'
    have hrem1_lt := Int.emod_lt_of_pos z hmZ
    by_contra hrem_ne
    have hlt_rem : z % (m : ℤ) < (m : ℤ) - 1 := by
      by_contra hge
      have hlast : z % (m : ℤ) = (m : ℤ) - 1 := by omega
      have hmul : z + 1 = (m : ℤ) * (z / (m : ℤ) + 1) := by linarith
      rw [hmul, Int.mul_emod_right] at hrem_ne
      exact hrem_ne rfl
    have heq_div : (z + 1) / (m : ℤ) = z / (m : ℤ) := by
      have hz1 : z + 1 = (m : ℤ) * (z / (m : ℤ)) + (z % (m : ℤ) + 1) := by linarith
      have hzero : (z % (m : ℤ) + 1) / (m : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      rw [hz1, Int.mul_add_ediv_left _ _ hmZ.ne', hzero, add_zero]
    exact hk heq_div.symm
  have hm1 := hmod k₁ h₁
  have hm2 := hmod k₂ h₂
  have hdvd1 : (m : ℤ) ∣ Int.floor u + (k₁.val : ℤ) + 1 := Int.dvd_of_emod_eq_zero hm1
  have hdvd2 : (m : ℤ) ∣ Int.floor u + (k₂.val : ℤ) + 1 := Int.dvd_of_emod_eq_zero hm2
  have hdvdSub : (m : ℤ) ∣ (k₁.val : ℤ) - (k₂.val : ℤ) := by
    have hsub := dvd_sub hdvd1 hdvd2
    have heq :
        (Int.floor u + (k₁.val : ℤ) + 1) - (Int.floor u + (k₂.val : ℤ) + 1) =
          (k₁.val : ℤ) - (k₂.val : ℤ) := by ring
    rwa [heq] at hsub
  obtain ⟨c, hc⟩ := hdvdSub
  have hk1_lt : (k₁.val : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr k₁.isLt
  have hk2_lt : (k₂.val : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr k₂.isLt
  have hc0 : c = 0 := by nlinarith
  have hval : (k₁.val : ℤ) = (k₂.val : ℤ) := by
    rw [hc0, mul_zero] at hc
    omega
  exact Fin.ext (Int.ofNat.inj hval)

/-- For any two real values $a, b$ with $|a - b| \le r$ ($r > 0$) and grid modulus $m \ge 1$,
at most one shift $k \in \mathrm{Fin}\ m$ separates $a$ and $b$ across a grid boundary of width
$m r$. -/
private theorem card_boundary_crossing_le_one {a b r : ℝ} (hr : 0 < r) (hab : |a - b| ≤ r)
    {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter fun k : Fin m ↦
      Int.floor ((a + (k.val : ℝ) * r) / ((m : ℝ) * r)) ≠
        Int.floor ((b + (k.val : ℝ) * r) / ((m : ℝ) * r))).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro k₁ hk₁ k₂ hk₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
  rcases le_total a b with hle | hle
  · have hdiff : b ≤ a + r := by
      have h1 : b - a ≤ r := by
        rw [abs_sub_comm] at hab
        exact (le_abs_self (b - a)).trans hab
      linarith
    exact boundary_crossing_unique_of_le hr hle hdiff hm hk₁ hk₂
  · have hdiff : a ≤ b + r := by
      have h1 : a - b ≤ r := (le_abs_self (a - b)).trans hab
      linarith
    exact boundary_crossing_unique_of_le hr hle hdiff hm (Ne.symm hk₁) (Ne.symm hk₂)

private theorem abs_sub_le_lpSpace_dist {p : ℝ} {d : ℕ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (x y : LpSpace p d) (i : Fin d) :
    |WithLp.ofLp x i - WithLp.ofLp y i| ≤ dist x y := by
  have hpPos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hterm : |WithLp.ofLp x i - WithLp.ofLp y i| ^ p ≤ dist x y ^ p := by
    rw [lpSpace_dist_rpow hpPos]
    exact Finset.single_le_sum (f := fun j ↦ |WithLp.ofLp x j - WithLp.ofLp y j| ^ p)
      (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i)
  have hnonneg : 0 ≤ |WithLp.ofLp x i - WithLp.ofLp y i| := abs_nonneg _
  calc
    |WithLp.ofLp x i - WithLp.ofLp y i|
        = (|WithLp.ofLp x i - WithLp.ofLp y i| ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul hnonneg, mul_one_div_cancel hpPos.ne', Real.rpow_one]
    _ ≤ (dist x y ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hnonneg p) hterm (by positivity)
    _ = dist x y := by
          rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hpPos.ne', Real.rpow_one]

private theorem uniformProb_same_cell_ge_two_thirds {p : ℝ} {d : ℕ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {xStar q : LpSpace p d} (hdist : dist xStar q ≤ r) :
    (2 / 3 : ℝ) ≤
      uniformProb (fun s : GridShiftSpace d ↦
        gridCellKey r s (WithLp.ofLp xStar) = gridCellKey r s (WithLp.ofLp q)) := by
  classical
  have : Nonempty (GridShiftSpace d) := nonempty_gridShiftSpace hd
  let badCoord : Fin d → Finset (Fin (3 * d)) := fun i ↦
    Finset.univ.filter fun k : Fin (3 * d) ↦
      Int.floor ((WithLp.ofLp xStar i + (k.val : ℝ) * r) / (((3 * d : ℕ) : ℝ) * r)) ≠
        Int.floor ((WithLp.ofLp q i + (k.val : ℝ) * r) / (((3 * d : ℕ) : ℝ) * r))
  have hbadCoord_le : ∀ i : Fin d, (badCoord i).card ≤ 1 := by
    intro i
    have hcoord : |WithLp.ofLp xStar i - WithLp.ofLp q i| ≤ r :=
      (abs_sub_le_lpSpace_dist hp xStar q i).trans hdist
    exact card_boundary_crossing_le_one hr hcoord (by omega)
  let badSlice : Fin d → Finset (GridShiftSpace d) := fun i ↦
    Fintype.piFinset fun j : Fin d ↦ if j = i then badCoord i else Finset.univ
  have hbadSlice_le : ∀ i : Fin d, (badSlice i).card ≤ (3 * d) ^ (d - 1) := by
    intro i
    rw [Fintype.card_piFinset]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hprod :
        ∏ j ∈ Finset.univ.erase i,
            (if j = i then badCoord i else (Finset.univ : Finset (Fin (3 * d)))).card =
          (3 * d) ^ (d - 1) := by
      have hcongr :
          ∏ j ∈ Finset.univ.erase i,
              (if j = i then badCoord i else (Finset.univ : Finset (Fin (3 * d)))).card =
            ∏ _j ∈ Finset.univ.erase i, (3 * d) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hne]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    calc
      (badCoord i).card * (3 * d) ^ (d - 1) ≤ 1 * (3 * d) ^ (d - 1) :=
        Nat.mul_le_mul_right _ (hbadCoord_le i)
      _ = (3 * d) ^ (d - 1) := one_mul _
  let badSet : Finset (GridShiftSpace d) :=
    @Finset.filter (GridShiftSpace d)
      (fun s : GridShiftSpace d ↦
        gridCellKey r s (WithLp.ofLp xStar) ≠ gridCellKey r s (WithLp.ofLp q))
      (Classical.decPred _) Finset.univ
  have hsub : badSet ⊆ Finset.univ.biUnion badSlice := by
    intro s hs
    have hne : gridCellKey r s (WithLp.ofLp xStar) ≠ gridCellKey r s (WithLp.ofLp q) := by
      simpa [badSet] using hs
    have hex : ∃ i : Fin d,
        ofLex (gridCellKey r s (WithLp.ofLp xStar)) i ≠
          ofLex (gridCellKey r s (WithLp.ofLp q)) i := by
      by_contra hall
      push Not at hall
      apply hne
      apply Equiv.injective ofLex
      funext i
      exact hall i
    obtain ⟨i, hi⟩ := hex
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    rw [Fintype.mem_piFinset]
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, badCoord, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [gridCellKey_apply, Nat.cast_mul, Nat.cast_ofNat] using hi
    · simp [hji]
  have hbad_card : badSet.card ≤ d * (3 * d) ^ (d - 1) := by
    calc
      badSet.card ≤ (Finset.univ.biUnion badSlice).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin d, (badSlice i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin d, (3 * d) ^ (d - 1) := Finset.sum_le_sum fun i _ ↦ hbadSlice_le i
      _ = d * (3 * d) ^ (d - 1) := by simp
  have hcard_total : Fintype.card (GridShiftSpace d) = (3 * d) ^ d := by
    simp [GridShiftSpace, Fintype.card_fin]
  have h3bad : 3 * badSet.card ≤ Fintype.card (GridShiftSpace d) := by
    rw [hcard_total]
    have hpow : 3 * (d * (3 * d) ^ (d - 1)) = (3 * d) ^ d := by
      calc
        3 * (d * (3 * d) ^ (d - 1)) = (3 * d) * (3 * d) ^ (d - 1) := by ring
        _ = (3 * d) ^ (d - 1 + 1) := by rw [pow_succ']
        _ = (3 * d) ^ d := by congr 1; omega
    calc
      3 * badSet.card ≤ 3 * (d * (3 * d) ^ (d - 1)) := Nat.mul_le_mul_left 3 hbad_card
      _ = (3 * d) ^ d := hpow
  have hprob_bad :
      uniformProb (fun s : GridShiftSpace d ↦
        gridCellKey r s (WithLp.ofLp xStar) ≠ gridCellKey r s (WithLp.ofLp q)) ≤ 1 / 3 := by
    rw [uniformProb_def]
    have hpos : (0 : ℝ) < (Fintype.card (GridShiftSpace d) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_iff₀ hpos]
    have h3badR : (3 : ℝ) * (badSet.card : ℝ) ≤ (Fintype.card (GridShiftSpace d) : ℝ) := by
      exact_mod_cast h3bad
    change (badSet.card : ℝ) ≤ 1 / 3 * (Fintype.card (GridShiftSpace d) : ℝ)
    linarith
  have hnot :=
    uniformProb_not (fun s : GridShiftSpace d ↦
      gridCellKey r s (WithLp.ofLp xStar) = gridCellKey r s (WithLp.ofLp q))
  linarith

private theorem dist_le_of_same_gridCellKey {p : ℝ} {d : ℕ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    (s : GridShiftSpace d) {x q : LpSpace p d}
    (hkey : gridCellKey r s (WithLp.ofLp x) = gridCellKey r s (WithLp.ofLp q)) :
    dist q x ≤ 3 * (d : ℝ) ^ 2 * r := by
  have hpPos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hdPos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let L : ℝ := 3 * (d : ℝ) * r
  have hL : 0 < L := by dsimp only [L]; positivity
  have hcoord : ∀ i : Fin d, |WithLp.ofLp q i - WithLp.ofLp x i| ≤ L := by
    intro i
    have hi : gridCellKey r s (WithLp.ofLp x) i =
        gridCellKey r s (WithLp.ofLp q) i := congrFun (congrArg ofLex hkey) i
    simp only [gridCellKey_apply] at hi
    set z : ℤ := Int.floor ((WithLp.ofLp x i + ((s i).val : ℝ) * r) / L)
    have hx_ge : (z : ℝ) ≤ (WithLp.ofLp x i + ((s i).val : ℝ) * r) / L := Int.floor_le _
    have hx_lt : (WithLp.ofLp x i + ((s i).val : ℝ) * r) / L < (z : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hq_ge : (z : ℝ) ≤ (WithLp.ofLp q i + ((s i).val : ℝ) * r) / L := by
      rw [hi]
      exact Int.floor_le _
    have hq_lt : (WithLp.ofLp q i + ((s i).val : ℝ) * r) / L < (z : ℝ) + 1 := by
      rw [hi]
      exact Int.lt_floor_add_one _
    have habs_div :
        |(WithLp.ofLp q i - WithLp.ofLp x i) / L| ≤ 1 := by
      have hsub :
          (WithLp.ofLp q i - WithLp.ofLp x i) / L =
            (WithLp.ofLp q i + ((s i).val : ℝ) * r) / L -
              (WithLp.ofLp x i + ((s i).val : ℝ) * r) / L := by ring
      rw [hsub, abs_le]
      constructor <;> linarith
    rw [abs_div, abs_of_pos hL, div_le_one hL] at habs_div
    exact habs_div
  have hrpow : dist q x ^ p ≤ (3 * (d : ℝ) ^ 2 * r) ^ p := by
    rw [lpSpace_dist_rpow hpPos]
    have hsum :
        ∑ i : Fin d, |WithLp.ofLp q i - WithLp.ofLp x i| ^ p ≤ (d : ℝ) * L ^ p := by
      calc
        ∑ i : Fin d, |WithLp.ofLp q i - WithLp.ofLp x i| ^ p
            ≤ ∑ _i : Fin d, L ^ p :=
              Finset.sum_le_sum fun i _ ↦
                Real.rpow_le_rpow (abs_nonneg _) (hcoord i) hpPos.le
        _ = (d : ℝ) * L ^ p := by simp
    have hd_le : (d : ℝ) ≤ (d : ℝ) ^ p := by
      calc
        (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (d : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le hd1 hp
    have hprod : (d : ℝ) ^ p * L ^ p = (3 * (d : ℝ) ^ 2 * r) ^ p := by
      rw [← Real.mul_rpow hdPos.le hL.le]
      congr 1
      dsimp only [L]
      ring
    calc
      ∑ i : Fin d, |WithLp.ofLp q i - WithLp.ofLp x i| ^ p
          ≤ (d : ℝ) * L ^ p := hsum
      _ ≤ (d : ℝ) ^ p * L ^ p :=
            mul_le_mul_of_nonneg_right hd_le (Real.rpow_nonneg hL.le p)
      _ = (3 * (d : ℝ) ^ 2 * r) ^ p := hprod
  have hRHS_nonneg : 0 ≤ 3 * (d : ℝ) ^ 2 * r := by positivity
  calc
    dist q x = (dist q x ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hpPos.ne', Real.rpow_one]
    _ ≤ ((3 * (d : ℝ) ^ 2 * r) ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg p) hrpow (by positivity)
    _ = 3 * (d : ℝ) ^ 2 * r := by
      rw [← Real.rpow_mul hRHS_nonneg, mul_one_div_cancel hpPos.ne', Real.rpow_one]

/-! ### 4. Main Correctness Theorem -/

/-- The shifted-grid builder `buildGridANN` is a measurable randomized $(3 d^2, r)$-ANN data
structure on `LpSpace p d` with success probability at least $2/3$. -/
theorem isMeasurableRandomizedANN_buildGridANN {p : ℝ} {d : ℕ}
    (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (hd : 1 ≤ d)
    (X : Finset (LpSpace p d)) (hX : X.Nonempty) {r : ℝ} (hr : 0 < r) :
    IsMeasurableRandomizedANN (gridShiftMeasure d) X (3 * (d : ℝ) ^ 2) r
      (buildGridANN X hX r) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [isMeasurableRandomizedANN_iff, isMeasurableRandomizedANNWithProb_iff]
  refine ⟨by nlinarith, hr, fun s q ↦ evalLp_buildGridANN_mem X hX r s q, ?_, ?_⟩
  · intro q x
    exact (Set.toFinite _).measurableSet
  · intro q hq
    obtain ⟨xStar, hxStar, hdist⟩ := (hasNearNeighborIn_iff X q r).mp hq
    rw [gridShiftMeasure_def, measureReal_uniformOfFintype_eq_uniformProb]
    refine (uniformProb_same_cell_ge_two_thirds hp hd hr hdist).trans ?_
    refine uniformProb_mono fun s hs ↦ ?_
    obtain ⟨hmem, hsame⟩ := evalLp_buildGridANN_same_cell X hX r s q hxStar hs
    exact ⟨hmem, dist_le_of_same_gridCellKey hp hd hr s hsame⟩

/-! ### 5. Deterministic Worst-Case Complexity Bounds -/

private theorem size_gridCellTable_le {p : ℝ} {d : ℕ} (X : Finset (LpSpace p d))
    (hX : X.Nonempty) (r : ℝ) (s : GridShiftSpace d) :
    (gridCellTable X hX r s).size ≤ X.card := by
  rw [gridCellTable, KeyTree.size_ofFinset]
  exact Finset.card_image_le

private theorem height_gridCellTable_le {p : ℝ} {d : ℕ} (X : Finset (LpSpace p d))
    (hX : X.Nonempty) (r : ℝ) (s : GridShiftSpace d) :
    (gridCellTable X hX r s).height ≤ Nat.log 2 X.card + 1 := by
  rw [gridCellTable]
  have hht := KeyTree.height_ofFinset_le (gridCellKeys X r s) (gridCellRep X hX r s)
  have hlog : Nat.log 2 (gridCellKeys X r s).card ≤ Nat.log 2 X.card :=
    Nat.log_mono_right Finset.card_image_le
  omega

/-- Worst-case space upper bound for `buildGridANN`: at most $2 d |X| + 2 d$ words. -/
theorem space_buildGridANN_le {p : ℝ} {d : ℕ} (X : Finset (LpSpace p d)) (hX : X.Nonempty)
    (r : ℝ) (s : GridShiftSpace d) :
    (buildGridANN X hX r s).space ≤ 2 * d * X.card + 2 * d := by
  rw [buildGridANN_eq_gridTable, ConcreteANN.space_gridTable]
  have hmul : (gridCellTable X hX r s).size * (2 * d) ≤ X.card * (2 * d) :=
    Nat.mul_le_mul_right (2 * d) (size_gridCellTable_le X hX r s)
  have hcomm : X.card * (2 * d) = 2 * d * X.card := by ring
  omega

/-- Worst-case query time upper bound for `buildGridANN`: at most
$d (\lfloor \log_2 |X| \rfloor + 3)$ operations. -/
theorem queryTime_buildGridANN_le {p : ℝ} {d : ℕ} (X : Finset (LpSpace p d)) (hX : X.Nonempty)
    (r : ℝ) (s : GridShiftSpace d) :
    (buildGridANN X hX r s).queryTime ≤ d * (Nat.log 2 X.card + 3) := by
  rw [buildGridANN_eq_gridTable, ConcreteANN.queryTime_gridTable]
  have hht : (gridCellTable X hX r s).height + 1 ≤ Nat.log 2 X.card + 2 := by
    have := height_gridCellTable_le X hX r s
    omega
  calc
    d + d * ((gridCellTable X hX r s).height + 1)
        ≤ d + d * (Nat.log 2 X.card + 2) := Nat.add_le_add_left (Nat.mul_le_mul_left d hht) d
    _ = d * (Nat.log 2 X.card + 3) := by ring

/-- Worst-case preprocessing time upper bound for `buildGridANN`: at most
$|X| d (\lfloor \log_2 |X| \rfloor + 3) + d$ operations. -/
theorem preprocTime_buildGridANN_le {p : ℝ} {d : ℕ} (X : Finset (LpSpace p d)) (hX : X.Nonempty)
    (r : ℝ) (s : GridShiftSpace d) :
    (buildGridANN X hX r s).preprocTime ≤ X.card * d * (Nat.log 2 X.card + 3) + d := by
  have hq := queryTime_buildGridANN_le X hX r s
  rw [buildGridANN_eq_gridTable, ConcreteANN.queryTime_gridTable] at hq
  rw [buildGridANN_eq_gridTable, ConcreteANN.preprocTime_gridTable]
  calc
    (gridCellTable X hX r s).size * (d + d * ((gridCellTable X hX r s).height + 1)) + d
        ≤ X.card * (d * (Nat.log 2 X.card + 3)) + d :=
          Nat.add_le_add_right (Nat.mul_le_mul (size_gridCellTable_le X hX r s) hq) d
    _ = X.card * d * (Nat.log 2 X.card + 3) + d := by ring

end Papers.arxiv_2603_21148
